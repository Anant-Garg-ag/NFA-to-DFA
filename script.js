function formatStateLabel(state) {
  // If not a DFA set, return as is
  if (!state.startsWith("{")) return state;

  const items = state.slice(1, -1).split(",");

  // Break into lines of 2 elements each
  const lines = [];
  for (let i = 0; i < items.length; i += 2) {
    lines.push(items.slice(i, i + 2).join(", "));
  }

  return "{" + lines.join("\n") + "}";
}

// ─── STEP 1: Regex → Postfix ───────────────────────────────────────────

// Operator precedence: * > . > |
const PRECEDENCE = { "|": 1, ".": 2, "*": 3 };

/**
 * Inserts explicit concatenation operator '.' where needed.
 * e.g. "ab" → "a.b",  "a(b|c)" → "a.(b|c)",  "a*b" → "a*.b"
 */
function addConcatOp(regex) {
  let result = "";
  const isBinaryOp = (c) => c === "|"; // ops that take left + right
  const isUnaryOp = (c) => c === "*"; // ops that take only left

  for (let i = 0; i < regex.length; i++) {
    const curr = regex[i];
    const next = regex[i + 1];
    result += curr;

    if (next === undefined) continue;

    // Insert '.' between curr and next if:
    // curr is a literal, unary op, or ')'  AND
    // next is a literal or '('
    const currEndsAtom = !isBinaryOp(curr) && curr !== "(";
    const nextStartsAtom =
      !isBinaryOp(next) && !isUnaryOp(next) && next !== ")";

    if (currEndsAtom && nextStartsAtom) {
      result += ".";
    }
  }
  return result;
}

/**
 * Converts an infix regex (with explicit '.') to postfix using Shunting-Yard.
 * e.g. "a.(b|c)*" → "abc|*."
 */
function toPostfix(regex) {
  const withConcat = addConcatOp(regex);
  let output = "";
  const opStack = [];

  for (const ch of withConcat) {
    if (ch === "(") {
      opStack.push(ch);
    } else if (ch === ")") {
      // Pop until matching '('
      while (opStack.length && opStack.at(-1) !== "(") {
        output += opStack.pop();
      }
      opStack.pop(); // discard '('
    } else if (PRECEDENCE[ch] !== undefined) {
      // It's an operator: pop higher/equal precedence ops first
      while (
        opStack.length &&
        opStack.at(-1) !== "(" &&
        PRECEDENCE[opStack.at(-1)] >= PRECEDENCE[ch]
      ) {
        output += opStack.pop();
      }
      opStack.push(ch);
    } else {
      // It's a literal character (a–z, 0–9, etc.)
      output += ch;
    }
  }

  // Drain remaining operators
  while (opStack.length) {
    output += opStack.pop();
  }

  return output;
}

// ─── STEP 2: Thompson's Construction (Postfix → NFA) ───────────────────

let stateCount = 0;
function newState() {
  return "q" + stateCount++;
}

/**
 * Each NFA fragment has: start, accept, and a shared transitions array.
 * We build fragments bottom-up from the postfix expression.
 */
function thompson(postfix) {
  stateCount = 0; // reset for clean state names
  const stack = []; // stack of NFA fragments
  const transitions = []; // all transitions live here (shared)

  const addEdge = (from, to, symbol) => transitions.push({ from, to, symbol });

  for (const ch of postfix) {
    if (ch === ".") {
      // ── Concatenation ──
      // Pop two fragments: B is on top, A is below
      const B = stack.pop();
      const A = stack.pop();
      // Connect A's accept → B's start via ε
      addEdge(A.accept, B.start, "ε");
      stack.push({ start: A.start, accept: B.accept });
    } else if (ch === "|") {
      // ── Union ──
      const B = stack.pop();
      const A = stack.pop();
      const s = newState(); // new start
      const e = newState(); // new accept
      addEdge(s, A.start, "ε");
      addEdge(s, B.start, "ε");
      addEdge(A.accept, e, "ε");
      addEdge(B.accept, e, "ε");
      stack.push({ start: s, accept: e });
    } else if (ch === "*") {
      // ── Kleene Star ──
      const A = stack.pop();
      const s = newState(); // new start
      const e = newState(); // new accept
      addEdge(s, A.start, "ε"); // enter loop
      addEdge(s, e, "ε"); // skip entirely
      addEdge(A.accept, A.start, "ε"); // loop back
      addEdge(A.accept, e, "ε"); // exit loop
      stack.push({ start: s, accept: e });
    } else {
      // ── Literal character ──
      const s = newState();
      const e = newState();
      addEdge(s, e, ch);
      stack.push({ start: s, accept: e });
    }
  }

  // The one remaining fragment is the full NFA
  const nfa = stack.pop();

  // Collect all unique state names from transitions
  const stateSet = new Set();
  transitions.forEach((t) => {
    stateSet.add(t.from);
    stateSet.add(t.to);
  });
  // Ensure start/accept are included even if no transitions touch them
  stateSet.add(nfa.start);
  stateSet.add(nfa.accept);

  return {
    states: [...stateSet],
    transitions,
    start: nfa.start,
    accept: nfa.accept,
  };
}

// ─── STEP 3: NFA → DFA (Subset Construction) ───────────────────────────

/**
 * Compute epsilon-closure of a set of states.
 * Returns all states reachable from 'states' via ε-transitions only.
 */
function epsilonClosure(states, transitions) {
  const closure = new Set(states);
  const stack = [...states];

  while (stack.length) {
    const curr = stack.pop();
    transitions
      .filter((t) => t.from === curr && t.symbol === "ε")
      .forEach((t) => {
        if (!closure.has(t.to)) {
          closure.add(t.to);
          stack.push(t.to);
        }
      });
  }
  return closure;
}

/**
 * Compute move(states, symbol):
 * All NFA states reachable from 'states' via exactly one 'symbol' transition.
 */
function move(states, symbol, transitions) {
  const result = new Set();
  states.forEach((state) => {
    transitions
      .filter((t) => t.from === state && t.symbol === symbol)
      .forEach((t) => result.add(t.to));
  });
  return result;
}

/**
 * Get all input symbols used in NFA (excluding ε).
 */
function getAlphabet(transitions) {
  return [
    ...new Set(transitions.map((t) => t.symbol).filter((s) => s !== "ε")),
  ];
}

/**
 * Convert NFA to DFA using subset construction.
 * Each DFA state = a frozenset of NFA states (stringified).
 */
function nfaToDfa(nfa) {
  const { transitions, start, accept } = nfa;
  const alphabet = getAlphabet(transitions);
  const DEAD = "∅";

  const setId = (stateSet) => "{" + [...stateSet].sort().join(",") + "}";

  const dfaTransitions = [];
  const dfaAccepts = [];
  const visited = new Set();
  const queue = [];

  const startClosure = epsilonClosure([start], transitions);
  const startId = setId(startClosure);

  queue.push(startClosure);
  visited.add(startId);

  let deadUsed = false;

  while (queue.length) {
    const current = queue.shift();
    const currentId = setId(current);

    if ([...current].some((s) => s === accept)) {
      dfaAccepts.push(currentId);
    }

    for (const symbol of alphabet) {
      const moved = move(current, symbol, transitions);

      let closureId;

      if (moved.size === 0) {
        closureId = DEAD;
        deadUsed = true;
      } else {
        const closure = epsilonClosure([...moved], transitions);
        closureId = setId(closure);

        if (!visited.has(closureId)) {
          visited.add(closureId);
          queue.push(closure);
        }
      }

      dfaTransitions.push({ from: currentId, to: closureId, symbol });
    }
  }

  // Add dead state only if needed
  if (deadUsed) {
    visited.add(DEAD);

    for (const symbol of alphabet) {
      dfaTransitions.push({ from: DEAD, to: DEAD, symbol });
    }
  }

  return {
    states: [...visited],
    transitions: dfaTransitions,
    start: startId,
    accept: dfaAccepts,
  };
}

// ─── STEP 4: DFA Simulation ────────────────────────────────────────────

/**
 * Simulates the DFA on an input string.
 * Returns each step taken + whether the string is accepted.
 */
function simulateDfa(dfa, input) {
  let current = dfa.start;
  const steps = [];

  for (const ch of input) {
    const transition = dfa.transitions.find(
      (t) => t.from === current && t.symbol === ch,
    );

    if (!transition) {
      return {
        steps,
        accepted: false,
        reason: `No transition from ${current} on '${ch}'`,
      };
    }

    // Store full transition
    steps.push(`${current} --${ch}--> ${transition.to}`);
    current = transition.to;
  }

  const accepted = dfa.accept.includes(current);

  return {
    steps,
    accepted,
    reason: accepted ? "Ended in accept state" : "Ended in non-accept state",
  };
}

function renderAutomaton(containerId, automaton) {
  const elements = [];

  const accepts = Array.isArray(automaton.accept)
    ? automaton.accept
    : [automaton.accept];

  // --- Combine multiple edges between same nodes ---
  const edgeMap = {};

  automaton.transitions.forEach((t) => {
    const key = `${t.from}->${t.to}`;
    if (!edgeMap[key]) {
      edgeMap[key] = new Set();
    }
    edgeMap[key].add(t.symbol);
  });

  // --- Nodes ---
  automaton.states.forEach((s) => {
    elements.push({
      data: { id: s, label: formatStateLabel(s) },
      classes:
        (accepts.includes(s) ? "accept " : "") +
        (s === automaton.start ? "start" : ""),
    });
  });

  // --- Edges with merged labels ---
  Object.keys(edgeMap).forEach((key) => {
    const [from, to] = key.split("->");
    const label = [...edgeMap[key]].join(",");

    elements.push({
      data: {
        id: from + to + label,
        source: from,
        target: to,
        label: label,
      },
    });
  });

  cytoscape({
    container: document.getElementById(containerId),

    elements: elements,

    style: [
      // --- Nodes ---
      {
        selector: "node",
        style: {
          label: "data(label)",
          "text-valign": "center",
          "text-halign": "center",
          "background-color": "#3498db",
          color: "#000",
          "font-size": 10,
          "text-wrap": "wrap",
          "text-max-width": 60,
          width: 60,
          height: 60,
          "border-width": 2,
          "border-color": "#000",
        },
      },

      // --- Accept state (double circle effect) ---
      {
        selector: "node.accept",
        style: {
          "background-color": "#2ecc71",
          "border-width": 4,
        },
      },

      // --- Start state ---
      {
        selector: "node.start",
        style: {
          "background-color": "#e67e22",
        },
      },

      // --- Edges ---
      {
        selector: "edge",
        style: {
          "curve-style": "bezier",
          "target-arrow-shape": "triangle", // 🔥 arrows
          "arrow-scale": 1.5,
          "line-color": "#555",
          "target-arrow-color": "#555",

          label: "data(label)", // 🔥 transition labels
          "font-size": 12,
          "text-background-color": "#fff",
          "text-background-opacity": 1,
          "text-background-padding": 2,

          "text-rotation": "autorotate",
        },
      },
    ],

    layout: {
      name: "cose", // 🔥 MUCH better than circle
      animate: true,
      fit: true,
      padding: 30,
    },
  });
}
function generate() {
  alert("Hook your regex → NFA → DFA here");
  const regex = document.getElementById("regex").value;
  const postfix = toPostfix(regex);
  const nfa = thompson(postfix);
  const dfa = nfaToDfa(nfa);

  document.getElementById("result").innerText =
    `Postfix: ${postfix} | NFA states: ${nfa.states.length} | DFA states: ${dfa.states.length}`;

  renderAutomaton("nfa", nfa);
  renderAutomaton("dfa", dfa); // dfa.accept is array, renderAutomaton needs small tweak below
}

function testString() {
  const input = document.getElementById("inputStr").value;
  const regex = document.getElementById("regex").value;

  // Guard: need a regex first
  if (!regex) {
    document.getElementById("result").innerText =
      "Please generate automata first.";
    return;
  }

  // Rebuild DFA from current regex
  const dfa = nfaToDfa(thompson(toPostfix(regex)));

  // Run simulation
  const { steps, accepted, reason } = simulateDfa(dfa, input);

  // Display result
  const stepStr = steps.join(" → ");
  const verdict = accepted ? "✅ ACCEPTED" : "❌ REJECTED";

  document.getElementById("result").innerHTML = `<strong>${verdict}</strong><br>
     Path: ${stepStr}<br>
     Reason: ${reason}`;
}

function loadExample() {
  document.getElementById("regex").value = "a|b*";
  document.getElementById("inputStr").value = "bb";
}
