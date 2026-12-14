import OMAReductions.R_wp_kusner_conjecture_R2

/-!
Fix an anchor point and omit coordinate i. Use two features (the constant and a base
distance function), plus one difference of distance functions for each non-anchor level
of every other coordinate. In a linear dependence, choose a point a of minimum i-coordinate
on the support. There the absolute value in coordinate i has a fixed sign, so the distance
from a is a linear combination of the features on the support. Its weighted sum is zero.
Equilaterality makes the same sum equal to the negative of the common distance times
the coefficient of a, contradicting the choice of a.
-/

open OMA.S_wp_kusner_conjecture

theorem OMA.solution : OMA.R_wp_kusner_conjecture_R2.H1 := by
  classical
  intro d S ⟨r, hr⟩ i
  by_cases hs : S.card ≤ 1
  · omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hpos : 0 < r := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp huv
    rw [← hr u hu v hv huv]
    exact Finset.sum_pos' (fun k _ ↦ abs_nonneg _) ⟨j, Finset.mem_univ _, abs_pos.mpr (sub_ne_zero.mpr hj)⟩
  let J := Finset.univ.erase i
  let levels (j : Fin d) := (S.image (fun x ↦ x j)).erase (u j)
  let K := (j : J) × ↥(levels j)
  let base (y : S) := y.val i + ∑ j ∈ J, |u j - y.val j|
  let diff (j : Fin d) (t : ℝ) (y : S) := |t - y.val j| - |u j - y.val j|
  let F (y : S) : Option (Option K) → ℝ
    | none => 1
    | some none => base y
    | some (some ⟨j, t⟩) => diff j t y
  have hind : LinearIndependent ℝ F := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc z
    by_contra hz
    let T := Finset.univ.filter fun b ↦ c b ≠ 0
    have hT : T.Nonempty := ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩
    obtain ⟨a, ha, hmin⟩ := T.exists_min_image (fun b : S ↦ b.val i) hT
    have hca : c a ≠ 0 := (Finset.mem_filter.mp ha).2
    have heval (k : Option (Option K)) : ∑ b, c b * F b k = 0 := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        using congrFun hc k
    have hsum : ∑ b, c b = 0 := by simpa [F] using heval none
    have hbase : ∑ b, c b * base b = 0 := heval (some none)
    have hdiff (j : Fin d) (hj : j ∈ J) : ∑ b, c b * diff j (a.val j) b = 0 := by
      by_cases h : a.val j = u j
      · simp [diff, h]
      · have ht : a.val j ∈ levels j :=
          Finset.mem_erase.mpr ⟨h, Finset.mem_image.mpr ⟨a.val, a.property, rfl⟩⟩
        exact heval (some (some ⟨⟨j, hj⟩, ⟨a.val j, ht⟩⟩))
    have hrow (b : S) : c b * l1dist a.val b.val =
        c b * base b - c b * a.val i + ∑ j ∈ J, c b * diff j (a.val j) b := by
      by_cases hb : c b = 0
      · simp [hb]
      have hab := hmin b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
      have he := Finset.sum_erase_add (s := Finset.univ)
        (fun j ↦ |a.val j - b.val j|) (Finset.mem_univ i)
      dsimp only [l1dist, base, diff]
      rw [← he, abs_of_nonpos (sub_nonpos.mpr hab)]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      change _ = _ + c b * ((∑ j ∈ J, |a.val j - b.val j|) - _)
      dsimp only [J]
      ring
    have hzero : ∑ b, c b * l1dist a.val b.val = 0 := by
      simp_rw [hrow]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hbase, ← Finset.sum_mul, hsum,
        Finset.sum_comm]
      simp only [zero_mul, sub_zero, zero_add]
      exact Finset.sum_eq_zero hdiff
    have hdist (b : S) : c b * l1dist a.val b.val =
        c b * r - (if b = a then c a * r else 0) := by
      by_cases h : b = a
      · subst b
        simp [l1dist]
      · rw [hr a.val a.property b.val b.property (fun e ↦ h (Subtype.ext e.symm))]
        simp [h]
    simp_rw [hdist] at hzero
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum] at hzero
    simp at hzero
    exact hca (hzero.resolve_right hpos.ne')
  have hcard := hind.fintype_card_le_finrank
  have hlev (j : Fin d) : (levels j).card = (S.image (fun x ↦ x j)).card - 1 :=
    Finset.card_erase_of_mem (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
  simp only [Module.finrank_pi, Fintype.card_option, K, Fintype.card_sigma, Fintype.card_coe,
    hlev] at hcard
  rw [Finset.sum_coe_sort J (fun j ↦ (S.image (fun x ↦ x j)).card - 1)] at hcard
  dsimp only [J] at hcard
  omega
