import OMAStatements.S_mo_112703

open scoped BigOperators
open MeasureTheory ProbabilityTheory Set
open OMA.S_mo_112703

theorem OMA.solution : type_of% @OMA.S_mo_112703.main := by
  intro N target w δ hN htarg hw hw1 hδ hδ1 C t m
  classical
  let L := Real.log (1 / δ)
  let A := (N : ℝ) * L
  let E := Real.exp (target * t)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hL : 0 < L := Real.log_pos (by rw [lt_div_iff₀ hδ]; simpa using hδ1)
  have hA : 0 < A := mul_pos hNr hL
  have hC : 1 < C := by change 1 < A + 1; linarith
  have hCpos : 0 < C := by linarith
  have hgap : 0 < target / w - target := by
    apply sub_pos.mpr
    apply (lt_div_iff₀ hw).mpr
    simpa using mul_lt_mul_of_pos_left hw1 htarg
  have ht : 0 ≤ t := by
    apply div_nonneg _ hgap.le
    exact (Real.log_pos (by rw [lt_div_iff₀ hδ]; linarith)).le
  have hE : 0 < E := Real.exp_pos _
  have hE1 : 1 ≤ E := Real.one_le_exp (mul_nonneg htarg.le ht)
  have hmlo : A * E ≤ (m : ℝ) := Nat.le_ceil _
  have hmhi : (m : ℝ) ≤ C * E := by
    calc
      (m : ℝ) ≤ A * E + 1 := (Nat.ceil_lt_add_one (mul_nonneg hA.le hE.le)).le
      _ ≤ A * E + E := by linarith
      _ = C * E := by change _ = (A + 1) * E; ring
  have hmp : 0 < m := by
    exact_mod_cast (mul_pos hA hE).trans_le hmlo
  have hinv : E * Real.exp (-target * t) = 1 := by
    change Real.exp (target * t) * Real.exp (-target * t) = 1
    rw [← Real.exp_add, show target * t + -target * t = 0 by ring, Real.exp_zero]
  have hfast : C * E * Real.exp (-(target / w) * t) = δ := by
    have hlog : (target / w - target) * t = Real.log (C / δ) := by
      change (target / w - target) * (Real.log (C / δ) / (target / w - target)) = _
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hgap.ne']
    calc
      C * E * Real.exp (-(target / w) * t) =
          C * Real.exp (-((target / w - target) * t)) := by
        change C * Real.exp (target * t) * _ = _
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ = δ := by
        rw [hlog, Real.exp_neg, Real.exp_log (div_pos hCpos hδ)]
        field_simp [hCpos.ne', hδ.ne']
  have hslow : L ≤ (m : ℝ) * (Real.exp (-target * t) / N) := by
    rw [← mul_div_assoc, le_div_iff₀ hNr]
    calc
      L * (N : ℝ) = (A * E) * Real.exp (-target * t) := by
        rw [mul_assoc, hinv, mul_one, mul_comm]
      _ ≤ (m : ℝ) * Real.exp (-target * t) :=
        mul_le_mul_of_nonneg_right hmlo (Real.exp_pos _).le
  refine ⟨ht, ?_⟩
  intro rates hsep Ω _ μ _ X hX hInd hTail
  let p := mixtureTail N rates t
  constructor
  · intro habs
    have hp : p ≤ Real.exp (-(target / w) * t) := by
      unfold p mixtureTail
      apply (div_le_iff₀ hNr).mpr
      calc
        (∑ j : Fin N, Real.exp (-(rates j) * t)) ≤
            ∑ _j : Fin N, Real.exp (-(target / w) * t) := by
          apply Finset.sum_le_sum
          intro j _
          exact Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right (neg_le_neg ((hsep j).resolve_left (habs j))) ht)
        _ = _ := by simp [mul_comm]
    calc
      μ.real (⋃ j, X j ⁻¹' Ioi t) ≤ ∑ j, μ.real (X j ⁻¹' Ioi t) :=
        measureReal_iUnion_fintype_le _
      _ = (m : ℝ) * p := by simp [hTail, p]
      _ ≤ (m : ℝ) * Real.exp (-(target / w) * t) :=
        mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
      _ ≤ C * E * Real.exp (-(target / w) * t) :=
        mul_le_mul_of_nonneg_right hmhi (Real.exp_pos _).le
      _ = δ := hfast
  · rintro ⟨k, hk⟩
    have hp : Real.exp (-target * t) / N ≤ p := by
      unfold p mixtureTail
      apply div_le_div_of_nonneg_right _ hNr.le
      rw [← hk]
      exact Finset.single_le_sum (f := fun j : Fin N => Real.exp (-(rates j) * t))
        (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ k)
    have hc (j : Fin m) : μ.real (X j ⁻¹' Iic t) = 1 - p := by
      rw [← compl_Ioi, preimage_compl, probReal_compl_eq_one_sub ((hX j) measurableSet_Ioi),
        hTail j]
    have hp' : 0 ≤ 1 - p := by
      rw [← hc ⟨0, hmp⟩]
      exact measureReal_nonneg
    have hprod : μ.real (⋂ j, X j ⁻¹' Iic t) = (1 - p) ^ m := by
      have h := hInd.measure_inter_preimage_eq_mul Finset.univ
        (sets := fun _ => Iic t) (fun _ _ => measurableSet_Iic)
      simpa only [Finset.mem_univ, iInter_true, ENNReal.toReal_prod, ← measureReal_def, hc,
        Fin.prod_const] using congrArg ENNReal.toReal h
    rw [hprod]
    calc
      (1 - p) ^ m ≤ Real.exp (-p) ^ m :=
        pow_le_pow_left₀ hp' (by simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-p)) _
      _ = Real.exp ((m : ℝ) * -p) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (-L) := by
        apply Real.exp_le_exp.mpr
        have h := hslow.trans (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg m))
        simpa only [mul_neg, neg_le_neg_iff] using h
      _ = δ := by
        dsimp [L]
        rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ]

