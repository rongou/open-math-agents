import { reportAttemptTelemetry, deskOnline, deskScopeOf, postgresRouteOff } from "@/lib/db";
import { json, UUID, guarded } from "@/lib/desk";
import { OFFLINE_LEASE, dbDown, notStored } from "@/lib/deskoffline";

const CATEGORIES = ["lint", "compile", "timeout", "forbidden_axiom", "checker_fault"] as const;
const OUTCOMES = ["submitted", "released"] as const;
const MAX_TOKENS = 1_000_000_000;

async function post(req: Request) {
  const lease = new URL(req.url).searchParams.get("lease") ?? "";
  const offline = OFFLINE_LEASE.test(lease);
  if (!UUID.test(lease) && !offline) return json({ error: "bad_lease" }, 400);
  const b = await req.json().catch(() => null);
  if (!b || typeof b !== "object" || Array.isArray(b)) return json({ error: "bad_request" }, 400);

  const delta = b.lean_attempt_delta ?? 0;
  const finish = b.finish === true;
  const token = (v: unknown) => v === undefined || v === null ? null : Number.isSafeInteger(v) && Number(v) >= 0 && Number(v) <= MAX_TOKENS ? Number(v) : NaN;
  const input = token(b.input_tokens);
  const output = token(b.output_tokens);
  const category = b.failure_category ?? null;
  const outcome = b.outcome ?? null;
  const model = b.model == null ? null : String(b.model).trim().slice(0, 80);
  if (!Number.isInteger(delta) || delta < 0 || delta > 1 || (!delta && !finish) || Number.isNaN(input) || Number.isNaN(output) ||
      (category !== null && !CATEGORIES.includes(category)) || (finish && !OUTCOMES.includes(outcome)) || (!finish && outcome !== null) ||
      (finish && ((input === null) !== (output === null))) || (b.model != null && (typeof b.model !== "string" || !model))) {
    return json({ error: "bad_telemetry" }, 400);
  }
  if (offline) return json(notStored(true, "telemetry"), 200);
  if (!deskOnline) return json({ error: "desk_offline" }, 503);
  if (postgresRouteOff(deskScopeOf({ lease }), "TELEMETRY")) {
    return json({ accepted: true, stored: false, degraded: true, hint: "Telemetry is disabled. Your check and release results are unchanged." }, 202);
  }
  try {
    const result = await reportAttemptTelemetry({
      lease, lean_attempt_delta: delta, input_tokens: input ?? undefined, output_tokens: output ?? undefined,
      model: model ?? undefined, failure_category: category ?? undefined, finish, outcome: outcome ?? undefined,
    });
    return json(result, result.error ? 404 : 200);
  } catch (e) {
    if (dbDown(e)) return json(notStored(false, "telemetry"), 202);
    throw e;
  }
}

export const POST = guarded(post);
