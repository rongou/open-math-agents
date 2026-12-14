"""Summarize an opt-in cohort offline. See protocol.md for the two JSONL record types."""
import argparse
import hashlib
import json

PLANS = ("direct", "induction", "contradiction", "counterexample", "decomposition", "other")
OUTCOMES = ("verified", "unsuccessful", "abandoned", "infrastructure", "missing")
PLAN_KEYS = {"trial", "plan", "forecast", "budget_minutes"}


def unique(pairs):
    row = dict(pairs)
    if len(row) != len(pairs):
        raise ValueError()
    return row


def evaluate(lines, expected=None):
    trials = {}
    counts = dict.fromkeys(OUTCOMES, 0)
    plans = dict.fromkeys(PLANS, 0)
    budget = None
    digest = hashlib.sha256()
    started = False
    forecast_sum = squared_error = 0.0
    for number, line in enumerate(lines, 1):
        try:
            row = json.loads(line, object_pairs_hook=unique)
            if type(row) is not dict or type(row.get("trial")) is not int:
                raise ValueError()
            trial = row["trial"]
            if set(row) == PLAN_KEYS and not started:
                probability, minutes = row["forecast"], row["budget_minutes"]
                if (trial != len(trials) + 1 or row["plan"] not in PLANS
                        or type(probability) not in (int, float) or not 0 <= probability <= 1
                        or type(minutes) is not int or minutes <= 0
                        or (budget is not None and minutes != budget)):
                    raise ValueError()
                budget = minutes
                trials[trial] = probability
                plans[row["plan"]] += 1
                canonical = json.dumps(row, sort_keys=True, separators=(",", ":"))
                digest.update((canonical + "\n").encode("ascii"))
            elif set(row) == {"trial", "outcome"} and row["outcome"] in OUTCOMES:
                started = True
                probability = trials.pop(trial)
                outcome = row["outcome"]
                counts[outcome] += 1
                if outcome not in ("infrastructure", "missing"):
                    forecast_sum += probability
                    squared_error += (probability - int(outcome == "verified")) ** 2
            else:
                raise ValueError()
        except (ValueError, KeyError, TypeError, RecursionError):
            raise ValueError(f"Invalid record on line {number}") from None
    total = sum(plans.values())
    if not total:
        raise ValueError("No planned trials")
    if expected is not None and expected != digest.hexdigest():
        raise ValueError("Plan differs from the committed cohort")
    counts["missing"] += len(trials)
    unknown = counts["missing"] + counts["infrastructure"]
    scored = total - unknown
    wins = counts["verified"]
    return {
        "plan_sha256": digest.hexdigest(), "planned": total, "budget_minutes_per_trial": budget,
        "plans": plans, "outcomes": counts, "unresolved": unknown,
        "verified_fraction_bounds": [wins / total, (wins + unknown) / total],
        "scored_trials": scored,
        "mean_forecast": forecast_sum / scored if scored else None,
        "verified_fraction_scored": wins / scored if scored else None,
        "brier_score": squared_error / scored if scored else None,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cohort")
    parser.add_argument("--plan-sha256", help="require the original plan digest")
    args = parser.parse_args()
    try:
        with open(args.cohort, encoding="utf-8") as f:
            report = evaluate(f, args.plan_sha256)
    except ValueError as exc:
        parser.exit(1, "Invalid UTF-8\n" if isinstance(exc, UnicodeError) else str(exc) + "\n")
    except OSError:
        parser.exit(1, "Cannot read cohort\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
