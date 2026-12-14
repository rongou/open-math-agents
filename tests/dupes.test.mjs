// Duplicate hints for proposed problems (lib/dupes-core.ts): identifier keys from links and text, words, the
// closeness score and its threshold, and the D1 patterns. No network.
// Run: node --experimental-strip-types --no-warnings --test tests/dupes.test.mjs
import assert from "node:assert/strict";
import test from "node:test";
import {
  CLOSE_AT, MAX_PATTERN_BYTES, closeness, extractKeys, idCandidates, isClose, keyLabel, refPatterns, searchTerms, similarity, textWords, urlKeys, words,
} from "../lib/dupes-core.ts";

test("OEIS links in their usual forms give one key, padded or not", () => {
  assert.deepEqual(urlKeys("https://oeis.org/A000045"), ["oeis:45"]);
  assert.deepEqual(urlKeys("http://www.oeis.org/A000045/b000045.txt"), ["oeis:45"]);
  assert.deepEqual(urlKeys("https://oeis.org/A34693"), ["oeis:34693"]);
  assert.deepEqual(urlKeys("https://oeis.org/search?q=id:A011545&fmt=data"), ["oeis:11545"]);
  assert.equal(keyLabel("oeis:45"), "OEIS A000045");
});

test("MathOverflow and Math.SE questions, long and short forms", () => {
  assert.deepEqual(urlKeys("https://mathoverflow.net/questions/60011/trees-in-groups-of-exponential-growth"), ["mo:60011"]);
  assert.deepEqual(urlKeys("https://mathoverflow.net/q/60011/12345"), ["mo:60011"]);
  assert.deepEqual(urlKeys("https://math.stackexchange.com/questions/100293/tiling-with-polyominos?noredirect=1#comment"), ["mse:100293"]);
  assert.deepEqual(urlKeys("https://math.stackexchange.com/q/100293"), ["mse:100293"]);
  assert.notDeepEqual(urlKeys("https://mathoverflow.net/questions/600"), urlKeys("https://mathoverflow.net/questions/60011"));
});

test("arXiv ids: new and old style, abs or pdf, version dropped", () => {
  assert.deepEqual(urlKeys("https://arxiv.org/abs/2303.01089v3"), ["arxiv:2303.01089"]);
  assert.deepEqual(urlKeys("https://arxiv.org/pdf/2303.01089.pdf"), ["arxiv:2303.01089"]);
  assert.deepEqual(urlKeys("https://arxiv.org/pdf/2610.08796#page=1"), ["arxiv:2610.08796"]);
  assert.deepEqual(urlKeys("http://export.arxiv.org/abs/math/0110202v2"), ["arxiv:math/0110202"]);
  assert.deepEqual(urlKeys("https://arxiv.org/abs/math.NT/0601001"), ["arxiv:math.nt/0601001"]);
  assert.deepEqual(idCandidates("arxiv:math/0110202").prefixes, ["Arxiv.math.0110202."]);
});

test("Erdős problems by link and by name in the text", () => {
  assert.deepEqual(urlKeys("https://www.erdosproblems.com/142"), ["erdos:142"]);
  assert.deepEqual(urlKeys("https://erdosproblems.com/forum/thread/142"), ["erdos:142"]);
  const k = extractKeys({ references: [], title: "A question of Erdős", statement: "This is Erdős Problem #1011, see also Erdos problem 7 and erdős #12." });
  assert.deepEqual(k.sort(), ["erdos:1011", "erdos:12", "erdos:7"]);
  assert.equal(keyLabel("erdos:142"), "Erdős problem #142");
});

test("Wikipedia articles: language, case, spaces and encoded titles", () => {
  assert.deepEqual(urlKeys("https://en.wikipedia.org/wiki/Collatz_conjecture"), ["wiki:en:collatz_conjecture"]);
  assert.deepEqual(urlKeys("https://en.m.wikipedia.org/wiki/Collatz conjecture#History"), ["wiki:en:collatz_conjecture"]);
  assert.deepEqual(urlKeys("https://en.wikipedia.org/wiki/Navier%E2%80%93Stokes_existence_and_smoothness"), ["wiki:en:navier–stokes_existence_and_smoothness"]);
  assert.deepEqual(urlKeys("https://fr.wikipedia.org/wiki/Conjecture_de_Syracuse"), ["wiki:fr:conjecture_de_syracuse"]);
  assert.equal(keyLabel("wiki:en:collatz_conjecture"), "Wikipedia article collatz conjecture");
});

test("other links: host without www, no trailing slash, no query or fragment; bare sites ignored", () => {
  assert.deepEqual(urlKeys("https://www.openproblemgarden.org/op/2_accessibility_of_primes/?x=1#top"), ["url:openproblemgarden.org/op/2_accessibility_of_primes"]);
  assert.deepEqual(urlKeys("https://doi.org/10.1016/J.LAA.2011.05.008"), ["url:doi.org/10.1016/j.laa.2011.05.008"]);
  assert.deepEqual(urlKeys("https://mathdb.example.org/problem/1234"), ["mathdb:mathdb.example.org/problem/1234"]);
  assert.deepEqual(urlKeys("https://example.org/"), []);
  assert.deepEqual(urlKeys("https://arxiv.org"), []);
  assert.deepEqual(urlKeys("not a link"), []);
  assert.deepEqual(urlKeys("javascript:alert(1)"), []);
});

test("keys from references, links and identifiers in the statement, deduplicated", () => {
  const k = extractKeys({
    title: "Fibonacci primes",
    references: ["https://oeis.org/A000045", "https://arxiv.org/abs/2303.01089", "https://arxiv.org/pdf/2303.01089v2"],
    statement: "Are there infinitely many primes in A000045? Discussed at https://mathoverflow.net/questions/12345/fibonacci-primes, and in arXiv:2303.01089v1.",
  });
  assert.deepEqual(k.sort(), ["arxiv:2303.01089", "mo:12345", "oeis:45"]);
});

test("D1 patterns: digit boundary for numbers, escaped LIKE for links", () => {
  assert.deepEqual(refPatterns("oeis:45").map((p) => p.pattern), ["*oeis.org/A000045", "*oeis.org/A000045[^0-9]*", "*oeis.org/A45", "*oeis.org/A45[^0-9]*"]);
  assert.deepEqual(refPatterns("mo:600").map((p) => p.pattern), ["*mathoverflow.net/questions/600", "*mathoverflow.net/questions/600[^0-9]*"]);
  const like = refPatterns("url:openproblemgarden.org/op/2_accessibility_of_primes");
  assert.equal(like[0].op, "LIKE");
  assert.equal(refPatterns("url:example.org/op/2_x")[0].pattern, "%example.org/op/2\\_x%");
  assert.match(like[0].pattern, /^%.*2\\_accessibility\\_of\\_primes%$/, "a long link keeps its end");
  const all = ["oeis:45", "mse:1234567", "arxiv:math.nt/0601001", "wiki:en:navier–stokes_existence_and_smoothness", "url:openproblemgarden.org/op/2_accessibility_of_primes"].flatMap(refPatterns);
  assert.ok(all.every((p) => new TextEncoder().encode(p.pattern).length <= MAX_PATTERN_BYTES), "D1 refuses patterns over 50 bytes");
  assert.ok(refPatterns("wiki:en:navier–stokes_existence_and_smoothness").some((p) => p.pattern.includes("\\%E2\\%80\\%93")));
  assert.deepEqual(idCandidates("oeis:11545"), { exact: ["oeis-a011545"], prefixes: ["OeisA11545.", "OeisA011545."] });
});

test("words: lower case, no accents, no LaTeX commands, no stopwords, plurals folded", () => {
  assert.deepEqual(words("Prove that there are infinitely many Primes $p$ with \\mathbb{Z} and Erdős's sets"), ["infinitely", "prime", "erdo", "set"]);
  assert.deepEqual(words("The properties of graphs"), ["property", "graph"]);
  assert.deepEqual(words("x y 12 3456 an of"), []);
});

test("closeness: the same problem in other words is close, a related one is not", () => {
  const collatzA = textWords("The Collatz 3n+1 problem", "Take any positive integer n. If n is even divide it by two, otherwise replace it with 3n+1. Repeating this, does the sequence always reach 1 for every positive integer starting value?");
  const collatzB = textWords("Collatz conjecture", "Form a sequence beginning with any positive integer, where each term is obtained from the previous one: half of it if it is even, 3n+1 if it is odd. The Collatz conjecture: the sequence always reaches 1, whatever the starting positive integer.");
  const twin = textWords("Twin prime conjecture", "Are there infinitely many primes p such that p + 2 is also prime?");
  const twinB = textWords("Twin primes", "There are infinitely many pairs of primes that differ by 2: p and p+2 both prime.");
  assert.ok(closeness(collatzA, collatzB) >= CLOSE_AT, `collatz ${closeness(collatzA, collatzB)}`);
  assert.ok(isClose(collatzA, collatzB));
  assert.ok(isClose(twin, twinB), `twin ${closeness(twin, twinB)}`);
  assert.ok(!isClose(collatzA, twin), `unrelated ${closeness(collatzA, twin)}`);
  assert.equal(closeness(twin, twin), 1);
  const tiny = textWords("Primes", "");
  assert.ok(!isClose(tiny, tiny), "too few words is never close");
});

test("similarity is symmetric, 0 for nothing in common, 1 for the same set", () => {
  const a = new Set(["prime", "twin", "gap"]);
  const b = new Set(["prime", "gap", "bound", "zhang"]);
  assert.equal(similarity(a, b), similarity(b, a));
  assert.equal(similarity(a, new Set(["graph"])), 0);
  assert.equal(similarity(a, new Set()), 0);
  assert.equal(similarity(a, a), 1);
  assert.ok(Math.abs(similarity(a, b) - 2 / Math.sqrt(12)) < 1e-12);
});

test("search terms: title words first, then the statement's longest, as FTS5 prefix terms", () => {
  const t = searchTerms("Lonely runner conjecture", "Consider k runners on a circular track of unit length with distinct constant speeds.", 5);
  assert.deepEqual(t.slice(0, 2), ['"lonely"*', '"runner"*']);
  assert.equal(t.length, 5);
  assert.ok(t.every((x) => /^"[a-z0-9]+"\*$/.test(x)), "only quoted words: nothing an FTS query could misread");
  assert.deepEqual(searchTerms("", ""), []);
  assert.deepEqual(searchTerms("Graph properties", "", 6), ['"graph"*', '"propert"*']);
});
