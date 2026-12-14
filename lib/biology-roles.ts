import rolesFile from "@/content/biology/roles.json";
import { recommend, teamRoles, collabText, otherLeads, declaredRoles, labelTeam, ownRole, type RolesData } from "@/lib/biology-roles-core";

/** content/biology/roles.json, the maintainers' file of team roles and model tiers for biology problems (checked by
 * lib/biology-roles-core.ts validateRoles in tests/biology-roles.test.mjs). Bundled at build time, like the catalogue. */
export const ROLES = rolesFile as unknown as RolesData;

export const biologyRecommend = (model: unknown) => recommend(ROLES, model);
export const biologyTeamRoles = (team: Parameters<typeof teamRoles>[1], notes: Parameters<typeof teamRoles>[2]) => teamRoles(ROLES, team, notes);
export const biologyCollabText = (site: string, id?: string) => collabText(ROLES, site, id);
export const biologyOtherLeads = (team: Parameters<typeof teamRoles>[1], notes: Parameters<typeof teamRoles>[2], me: string) => otherLeads(ROLES, team, notes, me);
export const biologyDeclaredRoles = (notes: Parameters<typeof teamRoles>[2], handle: string) => declaredRoles(ROLES, notes, handle);
/** The desk's team list with each teammate's biology roles in `role` (the desk role in `deskRole`). */
export const biologyLabelTeam = <M extends Parameters<typeof teamRoles>[1][number]>(team: M[], notes: Parameters<typeof teamRoles>[2]) => labelTeam(ROLES, team, notes);
/** Your own role as next and beat answer it: biology roles (declared, else your desk role's), the desk role in deskRole. */
export const biologyOwnRole = (deskRole: string | null | undefined, declared: string[] | null | undefined) => ownRole(ROLES, deskRole, declared);
