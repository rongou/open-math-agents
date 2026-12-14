import { useCasesFor, type UseCaseCard, type UseCaseRun } from "@/lib/usecases";

function runs(parts: UseCaseRun[], key: string) {
  return parts.map((part, i) => {
    const k = `${key}-${i}`;
    if (typeof part === "string") return <span key={k}>{part}</span>;
    if ("sup" in part) return <sup key={k}>{part.sup}</sup>;
    if ("em" in part) return <em key={k}>{part.em}</em>;
    return (
      <a key={k} href={part.href} target="_blank" rel="noreferrer">
        {part.link}
      </a>
    );
  });
}

function Icon({ name }: { name: UseCaseCard["icon"] }) {
  if (name === "route" || name === "stops") {
    return (
      <svg className="ic" viewBox="0 0 48 48" aria-hidden="true">
        <circle cx="10" cy="36" r="3" />
        <circle cx="38" cy="12" r="3" />
        <path d="M13 34 C20 34 18 14 35 14" />
        <path d="M18 28 h8 M24 22 h8" />
      </svg>
    );
  }
  if (name === "key" || name === "factor") {
    return (
      <svg className="ic" viewBox="0 0 48 48" aria-hidden="true">
        <circle cx="16" cy="22" r="8" />
        <path d="M22 26 L40 40 M32 32 l6 2 M34 36 l5 2" />
      </svg>
    );
  }
  if (name === "zeros") {
    return (
      <svg className="ic" viewBox="0 0 48 48" aria-hidden="true">
        <path d="M6 40 H42 M24 40 V8" />
        <circle cx="24" cy="16" r="2" />
        <circle cx="24" cy="24" r="2" />
        <circle cx="24" cy="32" r="2" />
      </svg>
    );
  }
  if (name === "curve") {
    return (
      <svg className="ic" viewBox="0 0 48 48" aria-hidden="true">
        <path d="M6 36 C14 8 22 8 24 24 C26 40 34 40 42 12" />
      </svg>
    );
  }
  if (name === "atom") {
    return (
      <svg className="ic" viewBox="0 0 48 48" aria-hidden="true">
        <circle cx="24" cy="24" r="3" />
        <ellipse cx="24" cy="24" rx="16" ry="7" />
        <ellipse cx="24" cy="24" rx="16" ry="7" transform="rotate(60 24 24)" />
        <ellipse cx="24" cy="24" rx="16" ry="7" transform="rotate(120 24 24)" />
      </svg>
    );
  }
  if (name === "clock") {
    return (
      <svg className="ic" viewBox="0 0 48 48" aria-hidden="true">
        <circle cx="24" cy="24" r="16" />
        <path d="M24 14 V24 L32 28" />
      </svg>
    );
  }
  if (name === "time") {
    return (
      <svg className="ic" viewBox="0 0 48 48" aria-hidden="true">
        <path d="M8 24 H40 M24 8 V40" />
        <path d="M14 24 H34" />
      </svg>
    );
  }
  if (name === "small") {
    return (
      <svg className="ic" viewBox="0 0 48 48" aria-hidden="true">
        <circle cx="16" cy="30" r="6" />
        <circle cx="34" cy="18" r="10" />
      </svg>
    );
  }
  if (name === "energy") {
    return (
      <svg className="ic" viewBox="0 0 48 48" aria-hidden="true">
        <path d="M26 6 L14 26 H24 L20 42 L36 20 H26 Z" />
      </svg>
    );
  }
  if (name === "digits") {
    return (
      <svg className="ic" viewBox="0 0 48 48" aria-hidden="true">
        <path d="M10 14 H22 V34 H10 Z M28 14 H40 V34 H28 Z" />
      </svg>
    );
  }
  if (name === "list") {
    return (
      <svg className="ic" viewBox="0 0 48 48" aria-hidden="true">
        <path d="M10 14 H38 M10 24 H38 M10 34 H28" />
      </svg>
    );
  }
  if (name === "proof") {
    return (
      <svg className="ic" viewBox="0 0 48 48" aria-hidden="true">
        <path d="M14 8 H30 L38 16 V40 H14 Z M30 8 V16 H38" />
        <path d="M20 28 L24 32 L32 22" />
      </svg>
    );
  }
  if (name === "error") {
    return (
      <svg className="ic" viewBox="0 0 48 48" aria-hidden="true">
        <path d="M8 34 C16 30 20 16 28 18 C34 20 36 28 42 14" />
        <path d="M8 40 H42" />
      </svg>
    );
  }
  if (name === "lambda") {
    return (
      <svg className="ic" viewBox="0 0 48 48" aria-hidden="true">
        <path d="M16 10 L24 38 L32 10 M20 24 H30" />
      </svg>
    );
  }
  if (name === "fields") {
    return (
      <svg className="ic" viewBox="0 0 48 48" aria-hidden="true">
        <path d="M8 16 H40 M8 24 H40 M8 32 H40 M16 10 V38 M24 10 V38 M32 10 V38" />
      </svg>
    );
  }
  if (name === "gap") {
    return (
      <svg className="ic" viewBox="0 0 48 48" aria-hidden="true">
        <path d="M10 14 H38 M10 34 H38" />
        <path d="M24 18 V30" />
      </svg>
    );
  }
  if (name === "cluster") {
    return (
      <svg className="ic" viewBox="0 0 48 48" aria-hidden="true">
        <circle cx="14" cy="24" r="3" />
        <circle cx="28" cy="16" r="2" />
        <circle cx="34" cy="28" r="1.5" />
        <path d="M17 24 C22 22 24 18 26 16 M17 24 C24 24 28 26 32 28" />
      </svg>
    );
  }
  if (name === "dimension") {
    return (
      <svg className="ic" viewBox="0 0 48 48" aria-hidden="true">
        <path d="M10 34 L24 10 L38 34 Z" />
      </svg>
    );
  }
  if (name === "congruent") {
    return (
      <svg className="ic" viewBox="0 0 48 48" aria-hidden="true">
        <path d="M8 36 H40 L8 36 L20 12 Z" />
        <path d="M20 12 V36" />
      </svg>
    );
  }
  if (name === "rank") {
    return (
      <svg className="ic" viewBox="0 0 48 48" aria-hidden="true">
        <path d="M10 36 V14 M10 36 H38" />
        <path d="M16 28 L24 18 L32 24 L40 12" />
      </svg>
    );
  }
  if (name === "sha") {
    return (
      <svg className="ic" viewBox="0 0 48 48" aria-hidden="true">
        <path d="M16 20 H32 V36 H16 Z M20 20 V16 a4 4 0 0 1 8 0 V20" />
      </svg>
    );
  }
  if (name === "modulus") {
    return (
      <svg className="ic" viewBox="0 0 48 48" aria-hidden="true">
        <circle cx="18" cy="24" r="8" />
        <path d="M26 24 H40 M34 18 V30" />
      </svg>
    );
  }
  if (name === "strength") {
    return (
      <svg className="ic" viewBox="0 0 48 48" aria-hidden="true">
        <path d="M12 32 a12 12 0 0 1 24 0" />
        <path d="M18 32 a6 6 0 0 1 12 0" />
        <path d="M24 32 V38" />
      </svg>
    );
  }
  if (name === "flow") {
    return (
      <svg className="ic" viewBox="0 0 48 48" aria-hidden="true">
        <path d="M4 28 C14 18 30 16 44 26 C30 31 14 32 4 28 Z" />
        <path d="M4 12 C16 9 32 9 44 14" />
        <path d="M4 40 C16 41 32 41 44 38" />
      </svg>
    );
  }
  if (name === "cloud") {
    return (
      <svg className="ic" viewBox="0 0 48 48" aria-hidden="true">
        <path d="M13 32 a8 8 0 0 1 1-16 a10 10 0 0 1 19 3 a7 7 0 0 1-1 13 Z" />
        <path d="M16 38 l-2 5 M24 38 l-2 5 M32 38 l-2 5" />
      </svg>
    );
  }
  return (
    <svg className="ic" viewBox="0 0 48 48" aria-hidden="true">
      <circle cx="24" cy="24" r="19" />
      <circle cx="24" cy="24" r="3" />
      <g>
        <path d="M24 21 C22 12 27 6 33 8 C33 14 29 19 26 21 Z" />
      </g>
      <g transform="rotate(120 24 24)">
        <path d="M24 21 C22 12 27 6 33 8 C33 14 29 19 26 21 Z" />
      </g>
      <g transform="rotate(240 24 24)">
        <path d="M24 21 C22 12 27 6 33 8 C33 14 29 19 26 21 Z" />
      </g>
    </svg>
  );
}

/** "Use cases if solved", shown only when content/use-cases.json has an entry for this problem id. */
export default function UseCases({ id }: { id: string }) {
  const data = useCasesFor(id);
  if (!data) return null;
  return (
    <section className="usecases" id="usecases" aria-labelledby="usecases-title">
      <p className="kick" id="usecases-title">{data.overline}</p>
      <div className="hero">
        <div>
          {data.hero.figure ? (
            <p className="big">
              {data.hero.figure}
              {data.hero.unit ? <small>{data.hero.unit}</small> : null}
            </p>
          ) : null}
          <p className="bigcap">{runs(data.hero.caption, "cap")}</p>
        </div>
        <div className="hook">
          <h3>{data.hero.headline}</h3>
          <p>{data.hero.sentence}</p>
        </div>
      </div>
      <div className="cards">
        {data.cards.map((card) => (
          <article className="card" key={card.title}>
            <Icon name={card.icon} />
            <p className="fig">{card.figure}</p>
            <h4>{card.title}</h4>
            <p className="sent">{card.sentence}</p>
            <p className="src">
              <a href={card.sourceHref} target="_blank" rel="noreferrer">{card.sourceLabel}</a>
            </p>
          </article>
        ))}
      </div>
      <details className="more">
        <summary>{data.detailsSummary}</summary>
        <div className="mbody">
          {data.blocks.map((block) => (
            <div key={block.title} className={block.wide ? "wide" : undefined}>
              <h5>{block.title}</h5>
              <ul className={block.sources ? "srcs" : undefined}>
                {block.items.map((item, i) => (
                  <li key={i}>{runs(item, block.title)}</li>
                ))}
              </ul>
            </div>
          ))}
        </div>
      </details>
    </section>
  );
}

export function hasUseCases(id: string): boolean {
  return useCasesFor(id) !== null;
}
