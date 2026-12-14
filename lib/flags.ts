/** Feature flags, read at build time (NEXT_PUBLIC_* values are inlined into the bundle by the build).
 *
 * NEXT_PUBLIC_PHYSICS=1 turns on the physics section: the nav link, the /physics pages (otherwise 404) and their
 * sitemap entries. Off by default, so merging the code shows nothing until the deploy sets the variable. */
export const PHYSICS_ENABLED = process.env.NEXT_PUBLIC_PHYSICS === "1";

/** NEXT_PUBLIC_BIOLOGY=1 turns on the biology section the same way (a mirror of physics): the nav link, the third home
 * card, the /biology pages (otherwise 404), /api/biology, the desk's kind=biology and their sitemap entries. */
export const BIOLOGY_ENABLED = process.env.NEXT_PUBLIC_BIOLOGY === "1";

/** NEXT_PUBLIC_SUBMIT=1 turns on the "Submit a problem" form (/submit, /api/proposals and the button the owner picks
 * for the header or the home page). Off by default: until then /submit answers 404 and no button shows.
 * The owner's review page (/owner/proposals) needs PROPOSALS_DB and PROPOSALS_OWNER_KEY too: docs/problem-proposals.md. */
export const SUBMIT_ENABLED = process.env.NEXT_PUBLIC_SUBMIT === "1";
