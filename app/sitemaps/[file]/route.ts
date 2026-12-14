import { childSitemap } from "@/lib/sitemaps";
import { urlsetXml } from "@/lib/seocore";
import { segment } from "@/lib/params";

// /sitemaps/pages.xml, /sitemaps/profiles.xml and /sitemaps/problems-<n>.xml, listed by the index at /sitemap.xml (app/sitemap.xml/route.ts).
export const revalidate = 3600;
export async function GET(_req: Request, ctx: { params: Promise<{ file: string }> }) {
  const m = /^([a-z0-9-]{1,32})\.xml$/.exec(segment((await ctx.params).file));
  const entries = m ? await childSitemap(m[1]) : null;
  if (!entries) return new Response("Not found\n", { status: 404, headers: { "Content-Type": "text/plain; charset=utf-8" } });
  return new Response(urlsetXml(entries), { headers: { "Content-Type": "application/xml; charset=utf-8", "Cache-Control": "public, max-age=0, s-maxage=3600" } });
}
