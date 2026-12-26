'use strict';

const assert = require('node:assert/strict');
const path = require('node:path');

const action = require(path.resolve(__dirname, '../../dist/index.js'));
const { input, splitArgs, annotate, summary } = action;

function withEnv(vars, fn) {
  const previous = {};
  for (const key of Object.keys(vars)) {
    previous[key] = process.env[key];
    if (vars[key] === undefined) delete process.env[key];
    else process.env[key] = vars[key];
  }
  try {
    fn();
  } finally {
    for (const key of Object.keys(vars)) {
      if (previous[key] === undefined) delete process.env[key];
      else process.env[key] = previous[key];
    }
  }
}

// Exports
assert.equal(typeof input, 'function');
assert.equal(typeof splitArgs, 'function');
assert.equal(typeof annotate, 'function');
assert.equal(typeof summary, 'function');

// Hyphenated inputs are preserved by GitHub Actions (only spaces become '_').
withEnv(
  {
    'INPUT_AS-OF': ' 1700000000 ',
    'INPUT_MAX-AGE': '42',
    'INPUT_CACHE-DIR': ' /tmp/cache ',
    INPUT_AS_OF: undefined,
    INPUT_MAX_AGE: undefined,
    INPUT_CACHE_DIR: undefined,
  },
  () => {
    assert.equal(input('as-of'), '1700000000');
    assert.equal(input('max-age'), '42');
    assert.equal(input('cache-dir'), '/tmp/cache');
  },
);

// Exact hyphenated names win over underscore-normalized fallbacks.
withEnv(
  {
    'INPUT_AS-OF': 'hyphen',
    INPUT_AS_OF: 'underscore',
  },
  () => {
    assert.equal(input('as-of'), 'hyphen');
  },
);

// Underscore fallback remains supported for callers/tests that normalize names.
withEnv(
  {
    'INPUT_AS-OF': undefined,
    'INPUT_MAX-AGE': undefined,
    'INPUT_CACHE-DIR': undefined,
    INPUT_AS_OF: 'fallback-as-of',
    INPUT_MAX_AGE: 'fallback-max-age',
    INPUT_CACHE_DIR: 'fallback-cache-dir',
  },
  () => {
    assert.equal(input('as-of'), 'fallback-as-of');
    assert.equal(input('max-age'), 'fallback-max-age');
    assert.equal(input('cache-dir'), 'fallback-cache-dir');
  },
);

// Missing inputs and input names containing spaces become underscores.
withEnv(
  {
    INPUT_MISSING: undefined,
    INPUT_SOME_NAME: 'spaced',
  },
  () => {
    assert.equal(input('missing'), '');
    assert.equal(input('some name'), 'spaced');
  },
);

// splitArgs handles whitespace, quotes, and escapes without dropping spaces.
assert.deepEqual(splitArgs(''), []);
assert.deepEqual(splitArgs('   \t  '), []);
assert.deepEqual(splitArgs('--format json --strict'), ['--format', 'json', '--strict']);
assert.deepEqual(
  splitArgs('--policy "policies/strict model.json" --baseline \'base line.json\''),
  ['--policy', 'policies/strict model.json', '--baseline', 'base line.json'],
);
assert.deepEqual(splitArgs('foo\\ bar "escaped \\"quote\\"" --empty ""'), [
  'foo bar',
  'escaped "quote"',
  '--empty',
  '',
]);
assert.deepEqual(splitArgs('a"b c"d'), ['ab cd']);
assert.deepEqual(splitArgs('--flag=\'single quoted value\''), ['--flag=single quoted value']);

// annotate emits GitHub workflow error commands for every report category.
const originalLog = console.log;
const logged = [];
console.log = (line) => logged.push(line);
try {
  annotate({
    validationProblems: ['bad validation'],
    policyViolations: ['bad policy'],
    problems: ['bad trade problem'],
    issues: ['bad runtime issue'],
  });
} finally {
  console.log = originalLog;
}
assert.equal(logged.length, 4);
assert.match(logged[0], /^::error title=architecture validation::"bad validation"$/);
assert.match(logged[1], /^::error title=architecture policy::"bad policy"$/);
assert.match(logged[2], /^::error title=trade-study problem::"bad trade problem"$/);
assert.match(logged[3], /^::error title=runtime reconciliation::"bad runtime issue"$/);

logged.length = 0;
console.log = (line) => logged.push(line);
try {
  annotate({ validationProblems: ['line1\nline2 100%'] });
  annotate(null);
} finally {
  console.log = originalLog;
}
assert.equal(logged.length, 1);
assert.ok(logged[0].includes('line1\\nline2 100%25'));

// summary reports acceptance status and category counts.
assert.equal(
  summary({
    toolVersion: '1.0.0',
    accepted: true,
    validationProblems: [],
    policyViolations: [],
    diagnosticIssues: [],
    issues: [],
    problems: [],
  }),
  'architecture-check 1.0.0: ACCEPTED (validation=0, policy=0, diagnostics=0, issues=0, problems=0)',
);
assert.equal(
  summary({
    clean: true,
    validationProblems: ['v'],
    policyViolations: ['p1', 'p2'],
    diagnosticIssues: ['d'],
    issues: [],
    problems: ['pr'],
  }),
  'architecture-check : ACCEPTED (validation=1, policy=2, diagnostics=1, issues=0, problems=1)',
);
assert.equal(
  summary({
    toolVersion: '2.0.0',
    accepted: false,
    validationProblems: ['v'],
    policyViolations: [],
    diagnosticIssues: ['d1', 'd2'],
    issues: ['i'],
    problems: [],
  }),
  'architecture-check 2.0.0: REJECTED (validation=1, policy=0, diagnostics=2, issues=1, problems=0)',
);

console.log('test_action.cjs: all assertions passed');
