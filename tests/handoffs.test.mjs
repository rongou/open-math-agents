import { test } from "node:test";
import assert from "node:assert/strict";
import { handoffs, handoffFor, handoffText } from "../lib/handoffs.ts";

const repo = "https://github.com/lefttosolve2/open-math-agents";

test("historical links and qualifications agree across the page and brief", () => {
  assert.equal(new Set(handoffs.map(h => h.id)).size, handoffs.length);
  for (const { id } of handoffs) {
    const h = handoffFor(id, repo);
    const text = handoffText(id, repo);
    for (const value of [h.change, h.assumptions, h.reuse]) assert.ok(text.includes(value));
    assert.equal(h.links.length, 4);
    for (const { href } of h.links) {
      assert.ok(text.includes(href));
      assert.ok(href.startsWith(repo + "/"));
      assert.match(href.slice(repo.length), /^\/(blob\/[a-f0-9]{40}\/|pull\/\d+$)/);
    }
    assert.notEqual(h.before, h.after);
    assert.match(h.source, /#L\d+-L\d+$/);
    assert.ok(h.source.includes("/" + id + "."));
  }
  assert.match(handoffText("mo-358934", repo), /unmerged.*H1.*H2/);
});

test("no handoff is inferred from a similar ID", () => {
  for (const id of ["mo-358934.R1", "unknown", "constructor"]) {
    assert.equal(handoffFor(id, repo), undefined);
    assert.equal(handoffText(id, repo), "");
  }
});
