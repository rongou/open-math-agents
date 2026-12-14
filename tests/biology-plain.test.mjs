// Unit tests of the plain-language layer of the biology section (lib/biology-plain.ts): the disease cards at the top of
// /biology and the lead of each grand challenge page, with their fallbacks when a challenge file has no plain fields.
// Run: node --experimental-strip-types --no-warnings --test tests/biology-plain.test.mjs   (Node 22.6+)
// Every challenge object here is a clearly marked EXAMPLE, not a challenge.
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { diseaseCard, diseaseCards, diseasePrompt, plainStatement, sourceHost } from "../lib/biology-plain.ts";

const fx = JSON.parse(readFileSync(new URL("./biology_challenges_fixtures.json", import.meta.url), "utf8"));
const base = { ...fx.cases.find((c) => c.name === "valid challenge").obj, problems: ["example-problem-one", "example-problem-two"] };

test("diseaseCard: without the plain fields, the title and the goal stand in", () => {
  const d = diseaseCard(base);
  assert.equal(d.id, base.id);
  assert.equal(d.disease, base.title);
  assert.equal(d.headline, base.goal);
  assert.equal(d.plain, null);
  assert.deepEqual(d.sources, []);
  assert.deepEqual(d.tasks, []);
  assert.equal(d.order, Number.POSITIVE_INFINITY);
  assert.deepEqual(d.problems, base.problems);
});

test("diseaseCard: the plain fields, with malformed parts dropped", () => {
  const d = diseaseCard({
    ...base,
    disease: "  EXAMPLE disease ", headline: "EXAMPLE: one plain sentence.", plain: "EXAMPLE: two or three plain sentences.",
    plain_sources: ["https://example.org/a", "http://example.org/insecure", "https://example.org/a", 7, "javascript:alert(1)"],
    order: 2,
    agent_tasks: [
      { text: "EXAMPLE task with two problems", problems: ["example-problem-one", "not-linked-here", "example-problem-two", "example-problem-one"] },
      { text: "   ", problems: ["example-problem-one"] },
      { problems: [] },
      "not an object",
      { text: "EXAMPLE task with no problem list" },
    ],
  });
  assert.equal(d.disease, "EXAMPLE disease");
  assert.equal(d.headline, "EXAMPLE: one plain sentence.");
  assert.equal(d.plain, "EXAMPLE: two or three plain sentences.");
  assert.deepEqual(d.sources, ["https://example.org/a"]);
  assert.equal(d.order, 2);
  assert.deepEqual(d.tasks, [
    { text: "EXAMPLE task with two problems", problems: ["example-problem-one", "example-problem-two"] },
    { text: "EXAMPLE task with no problem list", problems: [] },
  ]);
});

test("diseaseCards: sorted by order, those without one after, in their existing order", () => {
  const c = (id, order) => ({ ...base, id, ...(order === undefined ? {} : { order }) });
  const list = diseaseCards([c("example-none-a"), c("example-three", 3), c("example-none-b"), c("example-one", 1), c("example-bad", "2")]);
  assert.deepEqual(list.map((d) => d.id), ["example-one", "example-three", "example-none-a", "example-none-b", "example-bad"]);
});

test("diseasePrompt: join.txt, pointed at the challenge with tools/oma.sh next --challenge", () => {
  assert.equal(diseasePrompt("https://example.org", { id: "example-challenge", disease: "EXAMPLE" }),
    "Read https://example.org/join.txt and follow it, working on biology problems for EXAMPLE (tools/oma.sh next --kind biology --challenge example-challenge).");
  // the flag the prompt names exists in the client
  assert.match(readFileSync(new URL("../tools/oma.sh", import.meta.url), "utf8"), /--challenge\) /);
});

test("plainStatement and sourceHost", () => {
  assert.equal(plainStatement({ plain_statement: " EXAMPLE sentence. " }), "EXAMPLE sentence.");
  assert.equal(plainStatement({ plain_statement: "" }), null);
  assert.equal(plainStatement({ plain_statement: 3 }), null);
  assert.equal(plainStatement({}), null);
  assert.equal(sourceHost("https://pmc.ncbi.nlm.nih.gov/articles/PMC1?x=1"), "pmc.ncbi.nlm.nih.gov");
});
