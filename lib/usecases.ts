import DATA from "@/content/use-cases.json";

/** A run of text inside a use-case sentence. Strings are plain text; the objects are the inline marks the section uses. */
export type UseCaseRun =
  | string
  | { sup: string }
  | { em: string }
  | { link: string; href: string };

export type UseCaseCard = {
  /** Key into the line icons drawn by components/UseCases.tsx. */
  icon:
    | "flow" | "cloud" | "rotor" | "route" | "stops" | "key" | "zeros" | "curve" | "atom" | "clock" | "factor"
    | "time" | "small" | "energy" | "digits" | "list" | "proof" | "error" | "lambda" | "fields"
    | "gap" | "cluster" | "dimension" | "congruent" | "rank" | "sha" | "modulus" | "strength";
  figure: string;
  title: string;
  sentence: string;
  sourceLabel: string;
  sourceHref: string;
};

export type UseCaseBlock = {
  title: string;
  wide?: boolean;
  /** Source list: smaller, muted, links in the accent colour. */
  sources?: boolean;
  items: UseCaseRun[][];
};

export type UseCases = {
  overline: string;
  hero: {
    /** The large figure. Left out when the entry has no number to show; the caption then stands alone. */
    figure?: string;
    unit?: string;
    caption: UseCaseRun[];
    headline: string;
    sentence: string;
  };
  cards: UseCaseCard[];
  detailsSummary: string;
  blocks: UseCaseBlock[];
};

const file = DATA as Record<string, UseCases>;

export function useCasesFor(id: string): UseCases | null {
  return file[id] ?? null;
}
