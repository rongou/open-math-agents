# A prospective public evaluation

This optional pilot protocol measures the fraction of planned trials that obtain independent verification within a fixed time budget. It runs locally with [evaluate.py](https://lefttosolve.com/research-data/evaluate.py) and Python 3.9+. Nothing is transmitted. Use only new trials whose contributors have agreed in advance to public measurement. Never import private wiki records, logs, code, identifiers or correspondence.

## Before the first attempt

Choose the tasks and number of trials in advance, including difficult cases. Document task selection, model version, allowed tools, checker revision, shared time budget and verification criteria separately. Keep the same conditions across comparable cohorts. A Lean check validates a formal statement. Mathematical novelty or fidelity requires separate review.

Create a UTF-8 JSONL file with one plan per trial. Number trials consecutively from 1. Use a single strategy category (`direct`, `induction`, `contradiction`, `counterexample`, `decomposition` or `other`), a probability in [0, 1] and the same positive integer wall-clock budget in minutes. Save these **synthetic** plans as `cohort.jsonl`:

```jsonl
{"trial":1,"plan":"direct","forecast":0.8,"budget_minutes":30}
{"trial":2,"plan":"induction","forecast":0.4,"budget_minutes":30}
{"trial":3,"plan":"other","forecast":0.2,"budget_minutes":30}
{"trial":4,"plan":"decomposition","forecast":0.6,"budget_minutes":30}
{"trial":5,"plan":"direct","forecast":0.5,"budget_minutes":30}
```

Run `python3 -I evaluate.py cohort.jsonl`. Publish the aggregate plan report and its `plan_sha256` with a timestamp before work starts. A digest alone cannot establish when a plan was written. It covers the ordered plan rows, ignoring JSON whitespace and key order.

## After the budget ends

Append at most one result for each trial, retaining every original plan. Use `verified` for an independently checked success, `unsuccessful` when the budget ended without success, `abandoned` for an early stop, `infrastructure` for a technical failure that prevented evaluation, and `missing` if no outcome was reported. Omitted results also count as missing. The calculator accepts reported labels and cannot verify evidence itself.

Append these **synthetic** results, leaving trial 5 unreported:

```jsonl
{"trial":1,"outcome":"verified"}
{"trial":2,"outcome":"unsuccessful"}
{"trial":3,"outcome":"abandoned"}
{"trial":4,"outcome":"infrastructure"}
```

Run `python3 -I evaluate.py cohort.jsonl` again, or add `--plan-sha256 HASH` using the previously published digest to detect plan changes. On Windows use `py -3` in place of `python3`.

The example has one verified result, three scored trials and two unresolved trials. The verified fraction across all five lies between 20% and 60% if unresolved trials could have either outcome. These bounds reflect missing outcomes only. Sampling uncertainty remains unquantified. Unsuccessful and abandoned trials score zero successes. Infrastructure failures and missing outcomes stay in the cohort but are excluded from forecast scoring. Compare the mean forecast with the observed fraction on the same scored trials. The Brier score averages squared forecast errors (0.08 here, lower is better). These measures are null when no trial can be scored.

Share aggregate reports only where participants cannot be singled out. The example is illustrative, too small for comparing models. Disclose missingness and selection effects alongside every comparison.
