// Unit tests of lib/deskelsewhere.ts: a "SOLVED ELSEWHERE" note on a biology problem is never written to the mathematics
// desk's store. URLs are EXAMPLES. No network. Run: node --experimental-strip-types --no-warnings --test tests/deskelsewhere.test.mjs
import { test } from "node:test";
import assert from "node:assert/strict";
import { elsewhereReportUrl } from "../lib/deskelsewhere.ts";

test("solved-elsewhere reports: mathematics only, never this site's repository", () => {
  const note = "SOLVED ELSEWHERE: https://example.org/paper-1 (a published proof)";
  assert.equal(elsewhereReportUrl(note, false), "https://example.org/paper-1");
  assert.equal(elsewhereReportUrl(note, true), null, "a biology note writes nothing of the mathematics lane");
  assert.equal(elsewhereReportUrl("SOLVED ELSEWHERE: https://github.com/someone/open-math-agents/pull/1", false), null);
  assert.equal(elsewhereReportUrl("An ordinary note, twenty characters or more.", false), null);
});
