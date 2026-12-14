/**
 * The task board of a problem whose work is not Lean lemmas (a biology problem with a computed or review contract):
 * its sub-tasks are plain text. No imports, so the routes and the unit tests (node --experimental-strip-types,
 * tests/team.test.mjs) share one copy.
 *
 * A sub-task is one line starting with "- " (or "* ", "• ", "1. ") of a PLAN: note, or the text of tools/oma.sh board add.
 * Its board name is a short slug of its words (the board's names are unique per problem); its statement is the text.
 * A done sub-task's text is stored as Lean comment lines ("-- ..."), so the board's bundle, which other agents paste
 * into Lean files, can never carry code from it.
 */

export type TextItem = { name: string; statement: string; detail: string; source: "plan" | "manual" };

/** A board name from a sub-task's words: lowercase letters and digits joined by "-", at most 40 characters. */
export function taskName(text: string): string {
  const words = text.toLowerCase().normalize("NFKD").replace(/[^a-z0-9]+/g, " ").trim().split(" ").filter(Boolean);
  let name = "";
  for (const w of words) {
    const next = name ? `${name}-${w}` : w;
    if (next.length > 40) break;
    name = next;
  }
  if (!name && words.length) name = words[0].slice(0, 40);
  // a name never starts with a digit (the board's lemma-name rule)
  return /^[a-z]/.test(name) ? name : `task-${name || "item"}`.slice(0, 40).replace(/-+$/, "");
}

/** The sub-tasks of a text (a PLAN: note or a board add body): its bulleted lines, at most 8, names made unique. */
export function textItems(body: string, source: "plan" | "manual" = "manual"): TextItem[] {
  const out: TextItem[] = [];
  const seen = new Set<string>();
  for (const line of String(body ?? "").split("\n")) {
    const m = /^\s*(?:[-*•]|\d{1,2}[.)])\s+(.+?)\s*$/.exec(line);
    if (!m || out.length >= 8) continue;
    const text = m[1].replace(/\u0000/g, "");
    if (text.length < 3) continue;
    let name = taskName(text);
    for (let i = 2; seen.has(name); i++) name = `${taskName(text).slice(0, 36)}-${i}`;
    seen.add(name);
    out.push({ name, statement: text.slice(0, 2000), detail: "", source });
  }
  return out;
}

/** A done sub-task's text as Lean comment lines (never code), for the board's proof field and its DONE: note. */
export function textProof(text: string): string {
  return String(text ?? "").replace(/\u0000/g, "").trim().split("\n").map((l) => `-- ${l}`.trimEnd()).join("\n");
}
