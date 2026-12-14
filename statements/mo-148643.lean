import Mathlib

namespace OMA.S_mo_148643

/-- For any `k`-CNF formula on `n` variables and `m` clauses in which every clause has `k`
distinct variables and shares a variable with at most `d` other clauses, if `4 * (d + 1) ≤ 2 ^ k`
(i.e. dependency bounded by `2 ^ (k - 2) - 1`, corresponding to constant `c = 2`), then there
exists a satisfying truth assignment. -/
theorem main : ∀ (n m k d : ℕ) (clauses : Fin m → Finset (Fin n × Bool)),
    (∀ i, (clauses i).card = k) →
    (∀ i, ((clauses i).image Prod.fst).card = k) →
    (∀ i, ((Finset.univ.erase i).filter
      (fun j => ¬ Disjoint ((clauses i).image Prod.fst) ((clauses j).image Prod.fst))).card ≤ d) →
    4 * (d + 1) ≤ 2 ^ k →
    ∃ v : Fin n → Bool, ∀ i : Fin m, ∃ l ∈ clauses i, v l.1 = l.2 := by
  sorry

end OMA.S_mo_148643
