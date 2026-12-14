import { getGraveyard } from "@/lib/db";
import { returnsResponse } from "@/lib/research-returns";

// Share the graveyard's existing cached read. The exporter only receives aggregate counts.
export async function GET(req: Request) {
  return returnsResponse(req, async () => (await getGraveyard()).byProblem);
}
