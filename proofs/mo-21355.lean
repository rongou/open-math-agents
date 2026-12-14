import OMAStatements.S_mo_21355
import Mathlib

open Polynomial in
theorem OMA.mo21355_mem (p : Polynomial (Polynomial ℤ)) :
    p ∈ OMA.S_mo_21355.lineRing ↔ ∃ c : ℤ, p.coeff 0 = C c := by
  simp only [OMA.S_mo_21355.lineRing, Subring.mem_comap, RingHom.mem_range,
    Polynomial.constantCoeff_apply]
  constructor <;> rintro ⟨c, hc⟩ <;> exact ⟨c, hc.symm⟩

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_21355.main := by
  refine ⟨fun p => ?_, ?_⟩
  · rw [OMA.mo21355_mem]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨|(c : ℝ)|, fun x => ?_⟩
      rw [hc]
      simp
    · rintro ⟨M, hM⟩
      have hdeg : ((p.coeff 0).map (Int.castRingHom ℝ)).degree ≤ 0 := by
        by_contra hd
        push Not at hd
        have := (Polynomial.abs_tendsto_atTop (P := (p.coeff 0).map (Int.castRingHom ℝ)) hd).eventually
          (Filter.eventually_gt_atTop M)
        obtain ⟨x, hx⟩ := this.exists
        linarith [hM x]
      rw [degree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℝ))] at hdeg
      exact ⟨_, eq_C_of_degree_le_zero hdeg⟩
  · rintro ⟨t, ht⟩
    set N := t.sup (fun p => (p.coeff 1).natDegree) with hN
    let S : Subring (Polynomial (Polynomial ℤ)) :=
      { carrier := {p | (∃ c : ℤ, p.coeff 0 = C c) ∧ (p.coeff 1).natDegree ≤ N}
        mul_mem' := by
          rintro p q ⟨⟨a, ha⟩, hp⟩ ⟨⟨b, hb⟩, hq⟩
          refine ⟨⟨a * b, by rw [mul_coeff_zero, ha, hb, C_mul]⟩, ?_⟩
          rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => p.coeff i * q.coeff j), Finset.sum_range_succ, Finset.sum_range_one]
          rw [ha, hb]
          refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
          · exact (natDegree_C_mul_le _ _).trans hq
          · exact (natDegree_mul_C_le _ _).trans hp
        one_mem' := ⟨⟨1, by simp⟩, by rw [Polynomial.coeff_one]; simp⟩
        add_mem' := by
          rintro p q ⟨⟨a, ha⟩, hp⟩ ⟨⟨b, hb⟩, hq⟩
          refine ⟨⟨a + b, by rw [coeff_add, ha, hb, C_add]⟩, ?_⟩
          rw [coeff_add]
          exact (natDegree_add_le _ _).trans (max_le hp hq)
        zero_mem' := ⟨⟨0, by simp⟩, by simp⟩
        neg_mem' := by
          rintro p ⟨⟨a, ha⟩, hp⟩
          refine ⟨⟨-a, by rw [coeff_neg, ha, C_neg]⟩, ?_⟩
          rw [coeff_neg, natDegree_neg]
          exact hp }
    have hle : Subring.closure (t : Set (Polynomial (Polynomial ℤ))) ≤ S := by
      rw [Subring.closure_le]
      intro p hp
      refine ⟨(OMA.mo21355_mem p).mp ?_, Finset.le_sup (f := fun p => (p.coeff 1).natDegree) hp⟩
      rw [← ht]
      exact Subring.subset_closure hp
    have he : (X * C (X ^ (N + 1)) : Polynomial (Polynomial ℤ)) ∈ OMA.S_mo_21355.lineRing := by
      rw [OMA.mo21355_mem]
      exact ⟨0, by simp⟩
    rw [← ht] at he
    have := (hle he).2
    simp only [coeff_X_mul, coeff_C_zero, natDegree_X_pow] at this
    omega
