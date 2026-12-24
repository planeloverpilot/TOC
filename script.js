const BLANK = 'B';
const DELIMITER = '#';
const INITIAL_STATE = 'q0';

const PREFERRED_MARKERS = {
  a: 'X',
  b: 'Y',
  c: 'Z'
};

const MARKER_POOL = [
  'X', 'Y', 'Z', 'W', 'V', 'U', 'T', 'S', 'R', 'Q', 'P', 'O', 'N',
  'M', 'L', 'K', 'J', 'I', 'H', 'G', 'F', 'E', 'D', 'C', 'A',
  'α', 'β', 'γ', 'δ', 'ε', 'ζ', 'η', 'θ', 'ι', 'κ', 'λ', 'μ',
  'ν', 'ξ', 'π', 'ρ', 'σ', 'τ', 'υ', 'φ', 'χ', 'ψ', 'ω',
  '0', '1', '2', '3', '4', '5', '6', '7', '8', '9',
  'a', 'b', 'c', 'd', 'e', 'f', 'g', 'h', 'i', 'j', 'k', 'l', 'm',
  'n', 'o', 'p', 'q', 'r', 's', 't', 'u', 'v', 'w', 'x', 'y', 'z'
];

let delta = {};
let finalStates = new Set();
let sigmaSymbols = [];
let activeMarkers = [];

let tape = [];
let head = 0;
let currentState = INITIAL_STATE;
let moveCount = 0;
let halted = false;
let rejected = false;
let lastTransitionKey = null;
let timer = null;

const alphabetInput = document.getElementById('alphabetInput');
const applyAlphabetBtn = document.getElementById('applyAlphabetBtn');
const matchInputBtn = document.getElementById('matchInputBtn');
const alphabetFeedback = document.getElementById('alphabetFeedback');

const tapeInput = document.getElementById('tapeInput');
const inputLabel = document.querySelector('label[for="tapeInput"]');
const loadBtn = document.getElementById('loadBtn');
const stepBtn = document.getElementById('stepBtn');
const runBtn = document.getElementById('runBtn');
const pauseBtn = document.getElementById('pauseBtn');
const resetBtn = document.getElementById('resetBtn');
const speedRange = document.getElementById('speedRange');

const stateDisplay = document.getElementById('stateDisplay');
const stepDisplay = document.getElementById('stepDisplay');
const statusDisplay = document.getElementById('statusDisplay');
const outputDisplay = document.getElementById('outputDisplay');
const tapeContainer = document.getElementById('tapeContainer');
const logBody = document.getElementById('logBody');

const defQ = document.getElementById('defQ');
const defSigma = document.getElementById('defSigma');
const defGamma = document.getElementById('defGamma');
const defQ0 = document.getElementById('defQ0');
const defBlank = document.getElementById('defBlank');
const defF = document.getElementById('defF');
const defDeltaCount = document.getElementById('defDeltaCount');
const transitionTable = document.getElementById('transitionTable');

const presetAbBtn = document.getElementById('presetAbBtn');
const presetAbcBtn = document.getElementById('presetAbcBtn');
const presetBinBtn = document.getElementById('presetBinBtn');
const ruleForm = document.getElementById('ruleForm');
const ruleState = document.getElementById('ruleState');
const ruleRead = document.getElementById('ruleRead');
const ruleNext = document.getElementById('ruleNext');
const ruleWrite = document.getElementById('ruleWrite');
const ruleDir = document.getElementById('ruleDir');
const deleteRuleBtn = document.getElementById('deleteRuleBtn');
const ruleFeedback = document.getElementById('ruleFeedback');

function assignMarkers(symbols) {
  const forbidden = new Set([BLANK, DELIMITER, ',', ...symbols]);
  const used = new Set();
  const markers = new Array(symbols.length);

  // First pass: keep textbook X/Y/Z for a/b/c when available
  symbols.forEach((sym, index) => {
    const preferred = PREFERRED_MARKERS[sym];
    if (preferred && !forbidden.has(preferred) && !used.has(preferred)) {
      markers[index] = preferred;
      used.add(preferred);
    }
  });

  // Second pass: allocate remaining markers from pool, then fallback Unicode block
  let poolIdx = 0;
  let fallbackCode = 0x0100;
  for (let i = 0; i < symbols.length; i++) {
    if (markers[i]) continue;

    let chosen = null;
    while (poolIdx < MARKER_POOL.length) {
      const candidate = MARKER_POOL[poolIdx++];
      if (!forbidden.has(candidate) && !used.has(candidate)) {
        chosen = candidate;
        break;
      }
    }

    while (!chosen) {
      const candidate = String.fromCharCode(fallbackCode++);
      if (!forbidden.has(candidate) && !used.has(candidate) && candidate.trim().length === 1) {
        chosen = candidate;
      }
    }

    markers[i] = chosen;
    used.add(chosen);
  }

  return markers;
}

function buildReversalMachine(symbols) {
  const markers = assignMarkers(symbols);
  const k = symbols.length;
  const returnState = `q${k + 2}`;
  const cleanupState = `q${k + 3}`;
  const finalState = `q${k + 4}`;
  const generatedDelta = {};

  // q0: scan right to end of input, write delimiter #, move left to q1
  symbols.forEach((sym) => {
    generatedDelta[`q0,${sym}`] = ['q0', sym, 'R'];
  });
  generatedDelta[`q0,${BLANK}`] = ['q1', DELIMITER, 'L'];

  // q1: skip already marked symbols, branch on next unmarked symbol, or finish on Blank
  markers.forEach((marker) => {
    generatedDelta[`q1,${marker}`] = ['q1', marker, 'L'];
  });
  symbols.forEach((sym, i) => {
    const carryState = `q${i + 2}`;
    generatedDelta[`q1,${sym}`] = [carryState, markers[i], 'R'];
  });
  generatedDelta[`q1,${BLANK}`] = [cleanupState, BLANK, 'R'];

  // q2 .. q(k+1): carry symbol s_i right past markers, #, and copied symbols, write at Blank
  symbols.forEach((sym, i) => {
    const carryState = `q${i + 2}`;
    markers.forEach((marker) => {
      generatedDelta[`${carryState},${marker}`] = [carryState, marker, 'R'];
    });
    generatedDelta[`${carryState},${DELIMITER}`] = [carryState, DELIMITER, 'R'];
    symbols.forEach((innerSym) => {
      generatedDelta[`${carryState},${innerSym}`] = [carryState, innerSym, 'R'];
    });
    generatedDelta[`${carryState},${BLANK}`] = [returnState, sym, 'L'];
  });

  // returnState: scan left over copied output symbols back to #
  symbols.forEach((sym) => {
    generatedDelta[`${returnState},${sym}`] = [returnState, sym, 'L'];
  });
  generatedDelta[`${returnState},${DELIMITER}`] = ['q1', DELIMITER, 'L'];

  // cleanupState: erase markers and # before entering finalState
  markers.forEach((marker) => {
    generatedDelta[`${cleanupState},${marker}`] = [cleanupState, BLANK, 'R'];
  });
  generatedDelta[`${cleanupState},${DELIMITER}`] = [finalState, BLANK, 'R'];

  return {
    sigma: [...symbols],
    markers,
    finalStates: [finalState],
    delta: generatedDelta
  };
}

function parseAlphabetInput(raw) {
  const trimmed = raw.trim();
  if (!trimmed) {
    return { error: 'Enter at least one symbol for Σ (for example: a, b or abcd).' };
  }

  const tokens = /[,\s]/.test(trimmed)
    ? trimmed.split(/[,\s]+/).filter(Boolean)
    : [...trimmed];

  const unique = [];
  const seen = new Set();

  for (const token of tokens) {
    if (token.length !== 1) {
      return { error: `Symbol "${token}" must be a single character.` };
    }
    if (token === BLANK || token === DELIMITER || token === ',') {
      return { error: `'${BLANK}' (Blank), '${DELIMITER}' (delimiter), and ',' are reserved symbols.` };
    }
    if (!seen.has(token)) {
      seen.add(token);
      unique.push(token);
    }
  }

  if (unique.length === 0) {
    return { error: 'Enter at least one valid symbol for Σ.' };
  }

  return { symbols: unique };
}

function setFeedback(el, message, type) {
  if (!el) return;
  el.textContent = message;
  el.className = el.id === 'alphabetFeedback'
    ? `rule-feedback compact-feedback${type ? ` ${type}` : ''}`
    : (type ? `rule-feedback ${type}` : 'rule-feedback');
}

function setRuleFeedback(message, type) {
  setFeedback(ruleFeedback, message, type);
}

function setAlphabetFeedback(message, type) {
  setFeedback(alphabetFeedback, message, type);
}

function applyAlphabet(symbols, sampleInput = null) {
  const machine = buildReversalMachine(symbols);
  delta = machine.delta;
  finalStates = new Set(machine.finalStates);
  sigmaSymbols = machine.sigma;
  activeMarkers = machine.markers;

  if (alphabetInput) {
    alphabetInput.value = sigmaSymbols.join(', ');
  }
  if (sampleInput !== null) {
    tapeInput.value = sampleInput;
  }

  setAlphabetFeedback(
    `Built ${sigmaSymbols.length}-letter reversal TM (|Q| = ${sigmaSymbols.length + 5}, |δ| = ${Object.keys(delta).length}).`,
    'success'
  );
  setRuleFeedback('', '');
  loadTape();
}

function handleApplyAlphabet() {
  const parsed = parseAlphabetInput(alphabetInput.value);
  if (parsed.error) {
    setAlphabetFeedback(parsed.error, 'error');
    return;
  }
  applyAlphabet(parsed.symbols);
}

function handleMatchInputAlphabet() {
  const raw = tapeInput.value.trim();
  if (!raw) {
    setAlphabetFeedback('Type an input string first, then click "Use Input Letters".', 'error');
    return;
  }
  const parsed = parseAlphabetInput([...new Set([...raw])].join(','));
  if (parsed.error) {
    setAlphabetFeedback(parsed.error, 'error');
    return;
  }
  applyAlphabet(parsed.symbols);
}

function compareStates(a, b) {
  return a.localeCompare(b, undefined, { numeric: true, sensitivity: 'base' });
}

function compareSymbols(a, b) {
  if (a === BLANK && b !== BLANK) return 1;
  if (b === BLANK && a !== BLANK) return -1;

  const sigmaIdxA = sigmaSymbols.indexOf(a);
  const sigmaIdxB = sigmaSymbols.indexOf(b);
  if (sigmaIdxA !== -1 && sigmaIdxB !== -1) return sigmaIdxA - sigmaIdxB;
  if (sigmaIdxA !== -1) return -1;
  if (sigmaIdxB !== -1) return 1;

  const markerIdxA = activeMarkers.indexOf(a);
  const markerIdxB = activeMarkers.indexOf(b);
  if (markerIdxA !== -1 && markerIdxB !== -1) return markerIdxA - markerIdxB;
  if (markerIdxA !== -1) return -1;
  if (markerIdxB !== -1) return 1;

  if (a === DELIMITER && b !== DELIMITER) return -1;
  if (b === DELIMITER && a !== DELIMITER) return 1;

  return a.localeCompare(b);
}

function deriveTuple() {
  const statesSet = new Set([INITIAL_STATE, ...finalStates]);
  const gammaSet = new Set([BLANK, ...sigmaSymbols]);

  for (const [key, action] of Object.entries(delta)) {
    const commaIdx = key.indexOf(',');
    const fromState = key.slice(0, commaIdx);
    const readSym = key.slice(commaIdx + 1);
    const [nextState, writeSym] = action;

    statesSet.add(fromState);
    statesSet.add(nextState);
    gammaSet.add(readSym);
    gammaSet.add(writeSym);
  }

  return {
    states: [...statesSet].sort(compareStates),
    gamma: [...gammaSet].sort(compareSymbols),
    finals: [...finalStates].sort(compareStates)
  };
}

function renderFormalDefinition() {
  const { states, gamma, finals } = deriveTuple();
  if (defQ) defQ.textContent = `{${states.join(', ')}}`;
  if (defSigma) defSigma.textContent = `{${sigmaSymbols.join(', ')}}`;
  if (defGamma) defGamma.textContent = `{${gamma.join(', ')}}`;
  if (defQ0) defQ0.textContent = INITIAL_STATE;
  if (defBlank) defBlank.textContent = `${BLANK} (Blank Symbol)`;
  if (defF) defF.textContent = finals.length ? `{${finals.join(', ')}}` : '∅';
  if (defDeltaCount) defDeltaCount.textContent = String(Object.keys(delta).length);
  if (inputLabel) {
    inputLabel.textContent = `Input String w ∈ {${sigmaSymbols.join(', ')}}*:`;
  }
}

function populateRuleEditor(state, readSym) {
  ruleState.value = state;
  ruleRead.value = readSym;
  const existing = delta[`${state},${readSym}`];
  if (existing) {
    ruleNext.value = existing[0];
    ruleWrite.value = existing[1];
    ruleDir.value = existing[2];
    setRuleFeedback(`Loaded δ(${state}, ${readSym}) into editor.`, '');
  } else {
    ruleNext.value = state;
    ruleWrite.value = readSym;
    ruleDir.value = 'R';
    setRuleFeedback(`Ready to define δ(${state}, ${readSym}).`, '');
  }
}

function toggleFinalState(state) {
  if (finalStates.has(state)) {
    finalStates.delete(state);
    setRuleFeedback(`Removed ${state} from accepting states (F).`, 'success');
  } else {
    finalStates.add(state);
    setRuleFeedback(`Marked ${state} as an accepting state (F).`, 'success');
  }
  renderFormalDefinition();
  renderTransitionTable();
}

function renderTransitionTable() {
  const { states, gamma } = deriveTuple();
  const nextKey = !halted && head >= 0 && head < tape.length
    ? `${currentState},${tape[head]}`
    : null;

  transitionTable.innerHTML = '';

  const thead = document.createElement('thead');
  const headRow = document.createElement('tr');
  const corner = document.createElement('th');
  corner.textContent = 'δ(q, X)';
  headRow.appendChild(corner);

  gamma.forEach((sym) => {
    const th = document.createElement('th');
    th.textContent = sym;
    headRow.appendChild(th);
  });
  thead.appendChild(headRow);
  transitionTable.appendChild(thead);

  const tbody = document.createElement('tbody');
  states.forEach((state) => {
    const row = document.createElement('tr');
    if (state === currentState) {
      row.classList.add('active-state-row');
    }

    const stateTh = document.createElement('th');
    stateTh.className = 'state-cell';
    const toggleBtn = document.createElement('button');
    toggleBtn.type = 'button';
    toggleBtn.className = 'state-toggle';
    toggleBtn.title = `Click to toggle ${state} as final state`;
    toggleBtn.textContent = state === INITIAL_STATE ? `→ ${state}` : state;

    if (finalStates.has(state)) {
      const pill = document.createElement('span');
      pill.className = 'final-pill';
      pill.textContent = 'Final';
      toggleBtn.appendChild(pill);
    }

    toggleBtn.addEventListener('click', () => toggleFinalState(state));
    stateTh.appendChild(toggleBtn);
    row.appendChild(stateTh);

    gamma.forEach((sym) => {
      const key = `${state},${sym}`;
      const action = delta[key];
      const td = document.createElement('td');
      td.className = 'delta-cell';

      if (action) {
        td.textContent = `(${action[0]}, ${action[1]}, ${action[2]})`;
      } else {
        td.textContent = '—';
        td.classList.add('empty');
      }

      if (key === lastTransitionKey) {
        td.classList.add(rejected ? 'rejected-transition-cell' : 'last-transition-cell');
      }
      if (key === nextKey) {
        td.classList.add('next-transition-cell');
      }

      td.addEventListener('click', () => populateRuleEditor(state, sym));
      row.appendChild(td);
    });

    tbody.appendChild(row);
  });

  transitionTable.appendChild(tbody);
}

function handleSaveRule(event) {
  event.preventDefault();
  stopAutoRun();

  const state = ruleState.value.trim();
  const readSym = ruleRead.value;
  const nextState = ruleNext.value.trim();
  const writeSym = ruleWrite.value;
  const dir = ruleDir.value;

  if (!state || !nextState || state.includes(',') || nextState.includes(',')) {
    setRuleFeedback('State and Next State must be non-empty and cannot contain commas.', 'error');
    return;
  }
  if (readSym.length !== 1 || writeSym.length !== 1 || readSym === ',' || writeSym === ',') {
    setRuleFeedback('Read and Write must each be a single non-comma character.', 'error');
    return;
  }

  delta[`${state},${readSym}`] = [nextState, writeSym, dir];
  if (
    readSym !== BLANK &&
    readSym !== DELIMITER &&
    !activeMarkers.includes(readSym) &&
    !sigmaSymbols.includes(readSym)
  ) {
    sigmaSymbols.push(readSym);
    if (alphabetInput) {
      alphabetInput.value = sigmaSymbols.join(', ');
    }
  }

  setRuleFeedback(`Saved δ(${state}, ${readSym}) = (${nextState}, ${writeSym}, ${dir}).`, 'success');
  renderFormalDefinition();
  renderTransitionTable();
}

function handleDeleteRule() {
  stopAutoRun();
  const state = ruleState.value.trim();
  const readSym = ruleRead.value;
  const key = `${state},${readSym}`;

  if (!delta[key]) {
    setRuleFeedback(`No rule defined for δ(${state || '?'}, ${readSym || '?'}).`, 'error');
    return;
  }

  delete delta[key];
  setRuleFeedback(`Deleted rule δ(${state}, ${readSym}).`, 'success');
  renderFormalDefinition();
  renderTransitionTable();
}

function getInstantaneousDescription() {
  let first = head;
  let last = head;

  for (let i = 0; i < tape.length; i++) {
    if (tape[i] !== BLANK) {
      first = Math.min(first, i);
      last = Math.max(last, i);
    }
  }

  const leftPart = tape.slice(first, head).join('');
  const rightPart = tape.slice(head, last + 1).join('');
  return `${leftPart} ${currentState} ${rightPart}`.trim();
}

function loadTape() {
  stopAutoRun();
  const raw = tapeInput.value.trim();
  tape = [BLANK, ...raw.split(''), BLANK, BLANK, BLANK, BLANK];
  head = 1;
  currentState = INITIAL_STATE;
  moveCount = 0;
  halted = false;
  rejected = false;
  lastTransitionKey = null;
  logBody.innerHTML = '';
  outputDisplay.textContent = '-';
  setStatus('Ready', 'ready');
  appendLog(0, 'Initial ID', getInstantaneousDescription());
  renderFormalDefinition();
  render();
}

function setStatus(text, className) {
  statusDisplay.textContent = text;
  statusDisplay.className = `stat-value badge ${className}`;
}

function render() {
  stateDisplay.textContent = currentState;
  stepDisplay.textContent = moveCount;
  tapeContainer.innerHTML = '';

  tape.forEach((symbol, index) => {
    const cell = document.createElement('div');
    cell.className = 'tape-cell' + (index === head ? ' active' : '');
    cell.textContent = symbol;
    tapeContainer.appendChild(cell);
  });

  const activeCell = tapeContainer.querySelector('.tape-cell.active');
  if (activeCell) {
    activeCell.scrollIntoView({ behavior: 'smooth', inline: 'center', block: 'nearest' });
  }

  renderTransitionTable();
}

function appendLog(move, transitionText, idText) {
  const row = document.createElement('tr');
  row.innerHTML = `
    <td>${move}</td>
    <td>${transitionText}</td>
    <td>${idText}</td>
  `;
  logBody.prepend(row);
}

function stepMachine() {
  if (halted) {
    stopAutoRun();
    return;
  }

  if (head < 0) {
    tape.unshift(BLANK);
    head = 0;
  } else if (head >= tape.length) {
    tape.push(BLANK);
  }

  const readSymbol = tape[head];
  const key = `${currentState},${readSymbol}`;
  const action = delta[key];
  lastTransitionKey = key;

  if (!action) {
    halted = true;
    rejected = true;
    moveCount++;
    appendLog(moveCount, `δ(${currentState}, ${readSymbol}) = Undefined`, 'Halt (Rejected)');
    setStatus('Rejected', 'rejected');
    outputDisplay.textContent = 'Invalid String';
    stopAutoRun();
    render();
    return;
  }

  const [nextState, writeSymbol, direction] = action;
  const prevState = currentState;

  tape[head] = writeSymbol;
  currentState = nextState;
  if (direction === 'R') {
    head += 1;
  } else if (direction === 'L') {
    head -= 1;
  }
  moveCount++;

  if (head < 0) {
    tape.unshift(BLANK);
    head = 0;
  } else if (head >= tape.length) {
    tape.push(BLANK);
  }

  const transitionStr = `δ(${prevState}, ${readSymbol}) = (${nextState}, ${writeSymbol}, ${direction})`;
  appendLog(moveCount, transitionStr, getInstantaneousDescription());

  if (finalStates.has(currentState)) {
    halted = true;
    rejected = false;
    const cleaned = tape.filter((cell) => cell !== BLANK).join('');
    outputDisplay.textContent = cleaned === '' ? 'ε' : cleaned;
    setStatus('Accepted', 'accepted');
    stopAutoRun();
  } else {
    setStatus('Running', 'running');
  }

  render();
}

function startAutoRun() {
  if (halted) return;
  runBtn.disabled = true;
  pauseBtn.disabled = false;
  stepBtn.disabled = true;
  const delay = 1050 - Number(speedRange.value);
  timer = setInterval(stepMachine, delay);
}

function stopAutoRun() {
  if (timer) {
    clearInterval(timer);
    timer = null;
  }
  runBtn.disabled = false;
  pauseBtn.disabled = true;
  stepBtn.disabled = false;
}

loadBtn.addEventListener('click', loadTape);
tapeInput.addEventListener('keydown', (event) => {
  if (event.key === 'Enter') {
    loadTape();
  }
});
if (applyAlphabetBtn) {
  applyAlphabetBtn.addEventListener('click', handleApplyAlphabet);
}
if (matchInputBtn) {
  matchInputBtn.addEventListener('click', handleMatchInputAlphabet);
}
if (alphabetInput) {
  alphabetInput.addEventListener('keydown', (event) => {
    if (event.key === 'Enter') {
      handleApplyAlphabet();
    }
  });
}

stepBtn.addEventListener('click', stepMachine);
runBtn.addEventListener('click', startAutoRun);
pauseBtn.addEventListener('click', stopAutoRun);
resetBtn.addEventListener('click', loadTape);

speedRange.addEventListener('input', () => {
  if (timer) {
    stopAutoRun();
    startAutoRun();
  }
});

if (presetAbBtn) {
  presetAbBtn.addEventListener('click', () => applyAlphabet(['a', 'b'], 'aab'));
}
if (presetAbcBtn) {
  presetAbcBtn.addEventListener('click', () => applyAlphabet(['a', 'b', 'c'], 'abc'));
}
if (presetBinBtn) {
  presetBinBtn.addEventListener('click', () => applyAlphabet(['0', '1'], '1011'));
}

ruleForm.addEventListener('submit', handleSaveRule);
deleteRuleBtn.addEventListener('click', handleDeleteRule);

applyAlphabet(['a', 'b'], 'aab');
