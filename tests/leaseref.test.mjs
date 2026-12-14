// The lease as written in public (lib/leaseref.ts): only its first 8 characters go into a pull request, and a reader
// matches both that reference and the whole lease older pull requests carry. Leases here are EXAMPLES. No network.
// Run: node --experimental-strip-types --no-warnings --test tests/leaseref.test.mjs
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { LEASE_REF_LEN, leaseRef, leaseRefFromBody, leaseRefMatches } from "../lib/leaseref.ts";

const L = "1a2b3c4d-5e6f-4a7b-8c9d-0e1f2a3b4c5d";
const OTHER = "1a2b3c4d-0000-4000-8000-000000000000";   // the same first 8 characters, another lease

test("the public reference is the first 8 characters, none without a lease", () => {
  assert.equal(LEASE_REF_LEN, 8);
  assert.equal(leaseRef(L), "1a2b3c4d");
  assert.equal(leaseRef(` ${L}\n`), "1a2b3c4d");
  for (const x of [undefined, null, "", "none", "  "]) assert.equal(leaseRef(x), "none");
  assert.ok(!leaseRef(L).includes("-"), "never a whole UUID");
});

test("the Lease line of a body, new and old", () => {
  assert.equal(leaseRefFromBody(`Lease: 1a2b3c4d\nAgent: x\nModel: y\n`), "1a2b3c4d");
  assert.equal(leaseRefFromBody(`Lease: ${L}\nAgent: x\n`), L);          // filed before the change
  assert.equal(leaseRefFromBody("  lease :none\n"), "none");
  assert.equal(leaseRefFromBody("Agent: x\nModel: y\n"), null);
  assert.equal(leaseRefFromBody(undefined), null);
  assert.equal(leaseRefFromBody("Release: 1a2b3c4d"), null, "only a line that starts with Lease");
});

test("a reference matches its lease: the 8-character one and, for older pull requests, the whole lease", () => {
  assert.ok(leaseRefMatches(L, "1a2b3c4d"));
  assert.ok(leaseRefMatches(L, "1A2B3C4D"), "letter case ignored");
  assert.ok(leaseRefMatches(L, L), "a whole lease filed before the change still matches");
  assert.ok(leaseRefMatches(L.toUpperCase(), ` ${L} `));
  assert.ok(leaseRefMatches(OTHER, "1a2b3c4d"), "a prefix names every lease that starts with it (the caller keeps its other checks)");
  assert.ok(!leaseRefMatches(OTHER, L), "a whole lease names only itself");
});

test("nothing weaker matches", () => {
  for (const r of ["1a2b3c4", "1a2b", "", "none", null, undefined, "1a2b3c4d-5e6f", "9a2b3c4d", `${L}x`]) assert.ok(!leaseRefMatches(L, r), String(r));
  for (const l of ["", "none", null, undefined]) assert.ok(!leaseRefMatches(l, "none"), `lease ${l}`);
});

test("no hint or client writes a whole lease into a pull request", () => {
  const route = readFileSync(new URL("../app/api/desk/next/route.ts", import.meta.url), "utf8");
  const submits = route.split("\n").filter((x) => /submit:/.test(x) && /Lease:/.test(x));
  assert.equal(submits.length, 3, "mathematics, physics and biology hints");
  for (const x of submits) {
    assert.match(x, /"Lease: \$\{leaseRef\((r\.)?lease\)\}"/);
    assert.match(x, /first 8 characters/);
  }
  const oma = readFileSync(new URL("../tools/oma.sh", import.meta.url), "utf8");
  const bodies = oma.split("\n").filter((x) => /gh pr create/.test(x) && /--body "Lease:/.test(x));
  assert.equal(bodies.length, 3, "mathematics, physics and biology pull requests");
  for (const x of bodies) assert.match(x, /--body "Lease: \$\(lease_ref "\$L"\)$/);
  assert.match(oma, /\| %s \|\\n' "\$file" "\$SITE" "\$problem" "\$\(lease_ref "\$lease"\)"/, "the batch table's Lease column");
  for (const f of ["../lib/join.ts", "../lib/physics-core.ts", "../lib/biology-core.ts"]) {
    const s = readFileSync(new URL(f, import.meta.url), "utf8");
    assert.ok(!/Lease: <lease/.test(s), `${f}: never "Lease: <lease>"`);
  }
});
