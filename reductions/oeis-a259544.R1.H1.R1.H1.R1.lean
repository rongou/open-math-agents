import OMAReductions.R_oeis_a259544_R1_H1_R1
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Data.Finset.Sort

/-!
Kernel certificates exclude sets of sizes 1, 2, 3, and 5 below the proposed
lower bounds. The remaining finite search is split by the size of the sets.
-/

namespace OMA.R_oeis_a259544_R1_H1_R1_H1_R1

open OMA.S_oeis_a259544
open scoped BigOperators

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4cc9f8ec0aa65558a50cafca7d553beac4cbff4f/reductions/oeis-a259544.R1.H1.R1.lean#L16-L28 (via LTS Wiki)
theorem means_on_powerset {s : Finset ℕ} :
    hasDistinctMeans s ↔
      ∀ u ∈ s.powerset.filter (fun t => t.Nonempty),
        ∀ v ∈ s.powerset.filter (fun t => t.Nonempty),
          (∑ x ∈ u, x) * v.card = (∑ x ∈ v, x) * u.card → u = v := by
  constructor
  · intro h u hu v hv heq
    exact h u v (by simpa using (Finset.mem_filter.mp hu).1)
      (by simpa using (Finset.mem_filter.mp hv).1)
      (by simpa using (Finset.mem_filter.mp hu).2)
      (by simpa using (Finset.mem_filter.mp hv).2) heq
  · intro h u v hu hv hu0 hv0 heq
    exact h u (by simp [hu, hu0]) v (by simp [hv, hv0]) heq

private theorem lower_of_exhaustion {n bound : ℕ} (witness : Finset ℕ)
    (hcard : witness.card = n) (hpos : ∀ x ∈ witness, 0 < x)
    (hdistinct : hasDistinctMeans witness)
    (excluded : ∀ s ∈ (Finset.Icc 1 (bound - 1)).powersetCard n,
      ¬ hasDistinctMeans s) : bound ≤ a n := by
  apply le_csInf
  · refine ⟨witness.sup id, witness, hcard, ?_, hdistinct⟩
    intro x hx
    exact ⟨hpos x hx, Finset.le_sup (f := id) hx⟩
  · intro m hm
    obtain ⟨s, hs, hbound, hdistinct⟩ := hm
    by_contra! hlt
    refine excluded s (Finset.mem_powersetCard.mpr ⟨?_, hs⟩) hdistinct
    intro x hx
    obtain ⟨hxpos, hxle⟩ := hbound x hx
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

private theorem base_one : 1 ≤ a 1 := by
  apply lower_of_exhaustion {1} (by decide) (by decide)
  · rw [means_on_powerset]
    decide +kernel
  · simp

private theorem base_two : 2 ≤ a 2 := by
  apply lower_of_exhaustion {1, 2} (by decide) (by decide)
  · rw [means_on_powerset]
    decide +kernel
  · intro s hs
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hs
    have hle := Finset.card_le_card hsub
    have heval : (Finset.Icc 1 (2 - 1) : Finset ℕ).card = 1 := by decide
    omega

private theorem base_three : 4 ≤ a 3 := by
  apply lower_of_exhaustion {1, 2, 4} (by decide) (by decide)
  · rw [means_on_powerset]
    decide +kernel
  · intro s hs
    rw [means_on_powerset]
    revert s
    decide +kernel

/- The list records pairs of subsets of the five sorted positions.
Every increasing tuple of positive differences through fourteen hits a pair. -/
set_option maxHeartbeats 4000000 in
private theorem finite_collision :
    ∀ p ∈ Finset.Icc 1 14, ∀ q ∈ Finset.Icc (p + 1) 14,
      ∀ r ∈ Finset.Icc (q + 1) 14, ∀ t ∈ Finset.Icc (r + 1) 14,
      let z : Fin 5 → ℕ := fun i =>
        if i = 0 then 0 else if i = 1 then p else if i = 2 then q else if i = 3 then r else t
      ∃ uv ∈ ([
      ({1}, {0, 2}),
      ({3}, {2, 4}),
      ({2}, {1, 3}),
      ({0, 3}, {1, 2}),
      ({0, 4}, {1, 3}),
      ({1, 4}, {2, 3}),
      ({2}, {0, 4}),
      ({2}, {0, 3}),
      ({2}, {1, 4}),
      ({0, 4}, {1, 2}),
      ({0, 4}, {2, 3}),
      ({1}, {0, 3}),
      ({3}, {1, 4}),
      ({0, 3}, {0, 1, 2, 4}),
      ({1, 4}, {0, 2, 3, 4}),
      ({1, 3}, {0, 1, 2, 4}),
      ({1, 3}, {0, 2, 3, 4}),
      ({1}, {0, 4}),
      ({3}, {0, 4}),
      ({0, 4}, {1, 2, 3}),
      ({0, 4}, {0, 1, 2, 3}),
      ({0, 4}, {1, 2, 3, 4}),
      ({1, 2}, {0, 1, 3, 4}),
      ({2, 3}, {0, 1, 3, 4}),
      ({2}, {0, 1, 4}),
      ({2}, {0, 3, 4}),
      ({1, 3}, {0, 2, 4}),
      ({1}, {0, 2, 4}),
      ({3}, {0, 2, 4})
      ] : List (Finset (Fin 5) × Finset (Fin 5))),
        uv.1.Nonempty ∧ uv.2.Nonempty ∧ uv.1 ≠ uv.2 ∧
          (∑ i ∈ uv.1, z i) * uv.2.card = (∑ i ∈ uv.2, z i) * uv.1.card := by
  decide +kernel

private theorem five_excluded :
    ∀ s ∈ (Finset.Icc 1 15).powersetCard 5, ¬ hasDistinctMeans s := by
  intro s hs hmeans
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hs
  let e := s.orderEmbOfFin hcard
  let v : Fin 5 → ℕ := e
  have hmem (i : Fin 5) : v i ∈ s := s.orderEmbOfFin_mem hcard i
  have h01 : v 0 < v 1 := e.strictMono (by decide)
  have h12 : v 1 < v 2 := e.strictMono (by decide)
  have h23 : v 2 < v 3 := e.strictMono (by decide)
  have h34 : v 3 < v 4 := e.strictMono (by decide)
  have hlo := (Finset.mem_Icc.mp (hsub (hmem 0))).1
  have hhi := (Finset.mem_Icc.mp (hsub (hmem 4))).2
  let p := v 1 - v 0
  let q := v 2 - v 0
  let r := v 3 - v 0
  let t := v 4 - v 0
  have bounds : p ∈ Finset.Icc 1 14 ∧ q ∈ Finset.Icc (p + 1) 14 ∧
      r ∈ Finset.Icc (q + 1) 14 ∧ t ∈ Finset.Icc (r + 1) 14 := by
    simp only [Finset.mem_Icc, p, q, r, t]
    omega
  obtain ⟨⟨u, w⟩, _, hu, hw, hne, heq⟩ :=
    finite_collision p bounds.1 q bounds.2.1 r bounds.2.2.1 t bounds.2.2.2
  let z : Fin 5 → ℕ := fun i =>
    if i = 0 then 0 else if i = 1 then p else if i = 2 then q else if i = 3 then r else t
  change (∑ i ∈ u, z i) * w.card = (∑ i ∈ w, z i) * u.card at heq
  have hz (i : Fin 5) : v i = v 0 + z i := by
    fin_cases i <;> simp [z, p, q, r, t] <;> omega
  have hset (a : Finset (Fin 5)) : a.map e.toEmbedding ⊆ s := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact hmem i
  have hsum (a : Finset (Fin 5)) :
      (∑ x ∈ a.map e.toEmbedding, x) = a.card * v 0 + ∑ i ∈ a, z i := by
    rw [Finset.sum_map]
    change (∑ i ∈ a, v i) = _
    calc
      _ = ∑ i ∈ a, (v 0 + z i) := Finset.sum_congr rfl (fun i _ => hz i)
      _ = _ := by simp [Finset.sum_add_distrib, nsmul_eq_mul]
  apply hne
  apply Finset.map_injective e.toEmbedding
  apply hmeans (u.map e.toEmbedding) (w.map e.toEmbedding) (hset u) (hset w)
    (Finset.map_nonempty.mpr hu) (Finset.map_nonempty.mpr hw)
  rw [hsum, hsum, Finset.card_map, Finset.card_map, Nat.add_mul, Nat.add_mul, heq]
  have hbase : u.card * v 0 * w.card = w.card * v 0 * u.card := by ac_rfl
  rw [hbase]

private theorem base_five : 16 ≤ a 5 := by
  apply lower_of_exhaustion {1, 2, 4, 8, 16} (by decide) (by decide)
  · rw [means_on_powerset]
    decide +kernel
  · exact five_excluded

/-- The remaining lower bounds for sets of sizes six through ten. -/
def H1 : Prop := ∀ n : ℕ, 6 ≤ n → n ≤ 10 → 2 ^ (n - 1) ≤ a n

/-- The remaining lower bounds for sets of sizes eleven through sixteen. -/
def H2 : Prop := ∀ n : ℕ, 11 ≤ n → n ≤ 16 → 2 ^ (n - 1) ≤ a n

theorem main : H1 → H2 → OMA.R_oeis_a259544_R1_H1_R1.H1 := by
  intro low high n hn hne hmax
  by_cases hsmall : n ≤ 5
  · interval_cases n
    · exact base_one
    · exact base_two
    · exact base_three
    · exact False.elim (hne rfl)
    · exact base_five
  · by_cases hmid : n ≤ 10
    · exact low n (by omega) hmid
    · exact high n (by omega) hmax

end OMA.R_oeis_a259544_R1_H1_R1_H1_R1
