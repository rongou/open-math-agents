/**
 * GET /api/solved as a stream (12 Dec 2026). The list is every solution of record (61k rows, 25 MB of JSON on 12 Dec,
 * growing with every step): built as one array of objects, then one string, then one array of bytes, it held about
 * 90 MB at once on top of the solved list and the steps the isolate already keeps, and the route answered Error 1102
 * (Worker exceeded resource limits) on every try. The same bytes are now written a few hundred rows at a time, only
 * when the client reads them: one chunk is alive at once. Client-safe: no server imports.
 */

/** The JSON text of `{ ...head, [key]: rows.map(entry) }`, in pieces of `every` rows. `key` must be the last key. */
export function* jsonListChunks<T>(head: Record<string, unknown>, key: string, rows: readonly T[], entry: (row: T) => unknown, every = 500): Generator<string> {
  const open = JSON.stringify({ ...head, [key]: [] });
  // JSON.stringify keeps insertion order, so the list is the last thing written: "...,"key":[]}" without its "]}"
  yield open.slice(0, -2);
  let buf: string[] = [];
  for (let i = 0; i < rows.length; i++) {
    const s = JSON.stringify(entry(rows[i]));
    // as JSON.stringify writes an array element that has no JSON form
    buf.push((i ? "," : "") + (s === undefined ? "null" : s));
    if (buf.length >= every) {
      yield buf.join("");
      buf = [];
    }
  }
  yield buf.join("") + "]}";
}

/** A Response whose body is those pieces, made one at a time as the client reads (UTF-8). */
export function streamJson(chunks: Iterator<string>, headers: Record<string, string>): Response {
  const enc = new TextEncoder();
  const body = new ReadableStream<Uint8Array>({
    pull(controller) {
      const next = chunks.next();
      if (next.done) controller.close();
      else controller.enqueue(enc.encode(next.value));
    },
    cancel() {
      chunks.return?.(undefined);
    },
  });
  return new Response(body, { headers: { "Content-Type": "application/json; charset=utf-8", ...headers } });
}
