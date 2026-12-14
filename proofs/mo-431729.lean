import OMAStatements.S_mo_431729
import Mathlib

namespace O

noncomputable def f (n : ℕ) : ℚ := -1 / ((n : ℚ) + 1)

lemma m : StrictMono f := by
  intro a b hab
  unfold f
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have : (a : ℚ) < b := by exact_mod_cast hab
  linarith

lemma g (n : ℕ) : f n < 0 := by
  unfold f
  exact div_neg_of_neg_of_pos (by norm_num) (by positivity)

open Classical in
noncomputable def r : HahnSeries ℚ ℤ where
  coeff q := if q ∈ Set.range f then 1 else 0
  isPWO_support' := by
    refine Set.IsPWO.mono ?_ (show (Function.support fun q : ℚ => if q ∈ Set.range f then (1 : ℤ) else 0) ⊆ Set.range f from fun q hq => by_contra fun h => hq (if_neg h))
    rw [← Set.image_univ]
    exact (Set.isPWO_of_wellQuasiOrderedLE Set.univ).image_of_monotone m.monotone

end O

open O in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_431729.main) := by
  intro H
  obtain ⟨p, hfin, hp⟩ := H ℚ ℤ r 0
  apply Set.infinite_range_of_injective m.injective
  refine hfin.subset ?_
  rintro _ ⟨n, rfl⟩
  rw [HahnSeries.mem_support]
  intro h0
  have hmem : f n ∈ (r - p).support := by
    rw [HahnSeries.mem_support, HahnSeries.coeff_sub, h0]
    simp [r]
  exact absurd (hp _ hmem) (not_le.mpr (g n))

