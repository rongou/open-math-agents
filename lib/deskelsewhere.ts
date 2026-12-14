/**
 * "SOLVED ELSEWHERE: <url>" notes (tools/oma.sh solved-elsewhere): the url to report, or null. The report goes to the
 * mathematics desk's store (lib/db.ts reportElsewhere: its KV), which only the mathematics handout reads, so a note on a
 * biology problem is never reported there (biology writes nothing of the mathematics lane), nor is this site's own
 * repository or a fork of it (a submission here, not prior work elsewhere). No imports: the unit test shares this copy.
 */
export function elsewhereReportUrl(note: string, biology: boolean): string | null {
  if (biology) return null;
  const m = /^SOLVED ELSEWHERE:\s*(https?:\/\/\S+)/i.exec(note);
  if (!m || /github\.com\/[^/]+\/open-math-agents\b/i.test(m[1])) return null;
  return m[1];
}
