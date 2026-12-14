import OMAStatements.S_mo_173396
import Mathlib
open OMA.S_mo_173396 Filter
open scoped Topology
private lemma total_iff {p : ℕ} (hp : 0 < p) (A : Mat) : A ∈ total p ↔ A.det = (p : ℤ)^2 ∧ normSq A < 3*(p : ℤ)^2 := by
  change (_ ∧ _ ) ↔ _
  apply and_congr_right
  intro hd
  change (act A 1).trace / 2 < Real.cosh _ ↔ _
  rw [Real.cosh_arcosh (by norm_num : (1:ℝ) ≤ 3/2)]
  simp [act, hd, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply, Matrix.diag, abs_of_nonneg, sq_nonneg, Matrix.transpose_apply, normSq, Matrix.map_apply]
  have hpos : (0:ℝ) < (p:ℝ)^2 := by positivity
  push_cast
  rw [show ((p:ℝ)^2)⁻¹ * ((A 0 0:ℝ)*(A 0 0:ℝ) + (A 0 1:ℝ)*(A 0 1:ℝ)) + ((p:ℝ)^2)⁻¹ * ((A 1 0:ℝ)*(A 1 0:ℝ) + (A 1 1:ℝ)*(A 1 1:ℝ)) = ((A 0 0:ℝ)^2+(A 0 1:ℝ)^2+(A 1 0:ℝ)^2+(A 1 1:ℝ)^2)/((p:ℝ)^2) by ring]
  rw [div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ)<2), div_lt_iff₀ hpos]
  norm_cast
private lemma bounded (p : ℕ) (hp : 0 < p) : (total p).Finite := by
  let b : ℤ := 3 * (p : ℤ)^2 + 1
  apply (Set.Finite.pi' (fun _ : Fin 2 => Set.Finite.pi' (fun _ : Fin 2 => Set.finite_Icc (-b) b))).subset
  intro A h i j
  have hh := ((total_iff hp A).mp h).2
  dsimp [normSq] at hh
  change -b ≤ A i j ∧ A i j ≤ b
  dsimp [b]
  fin_cases i <;> fin_cases j <;> constructor <;> dsimp <;> nlinarith [sq_nonneg (A 0 0), sq_nonneg (A 1 0), sq_nonneg (A 0 1), sq_nonneg (A 1 1), sq_nonneg (A 0 0 - 1), sq_nonneg (A 1 0 - 1), sq_nonneg (A 0 1 - 1), sq_nonneg (A 1 1 - 1), sq_nonneg (A 0 0 + 1), sq_nonneg (A 1 0 + 1), sq_nonneg (A 0 1 + 1), sq_nonneg (A 1 1 + 1)]
private lemma upper (p : ℕ) (hp : 0 < p) : (scalarClass p).ncard ≤ (total 1).ncard := by
  apply le_trans (Set.ncard_le_ncard (t := (fun B : Mat => (p : ℤ) • B) '' total 1) ?_ ((bounded 1 (by decide)).image _))
  · exact Set.ncard_image_le (bounded 1 (by decide))
  · rintro A ⟨h,hc⟩
    obtain ⟨U,hU,V,hV,rfl⟩ := DoubleCoset.mem_doubleCoset.mp hc
    simp only [Matrix.mul_smul, Matrix.smul_mul, mul_one] at h ⊢
    let B := U * V
    have hB : B.det = 1 := by rw [Matrix.det_mul, (show U.det = 1 from hU), (show V.det = 1 from hV), one_mul]
    refine ⟨B, (total_iff (by decide : 0 < 1) B).mpr ⟨by simpa using hB, ?_⟩, rfl⟩
    have hh := ((total_iff hp ((p : ℤ) • B)).mp h).2

    have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp)
    have he : normSq ((p : ℤ) • B) = (p : ℤ)^2 * normSq B := by simp [normSq]; ring
    rw [he, mul_comm 3] at hh
    simpa using (lt_of_mul_lt_mul_left hh (by positivity : (0 : ℤ) ≤ (p : ℤ)^2))
private lemma lower (p : ℕ) (hp : 0 < p) : p ≤ (total p).ncard := by
  let f : ℕ → Mat := fun k => !![(p : ℤ), (k : ℤ); 0, (p : ℤ)]
  have inj : Function.Injective f := by
    intro a b h
    have := congrArg (fun A : Mat => A 0 1) h
    change (a : ℤ) = (b : ℤ) at this
    exact_mod_cast this
  have hc : (f '' (↑(Finset.range p) : Set ℕ)).ncard = p := by rw [Set.ncard_image_of_injective _ inj]; simp
  calc
    p = _ := hc.symm
    _ ≤ _ := ?_ 
  apply Set.ncard_le_ncard _ (bounded p hp)
  rintro A ⟨k,hk,rfl⟩
  have h : (k : ℤ) < p := by exact_mod_cast (Finset.mem_range.mp hk)
  apply (total_iff hp _).mpr
  constructor
  · simp [f, Matrix.det_fin_two, pow_two]
  · simp [f, normSq]; nlinarith [sq_lt_sq' (by omega : -(p : ℤ) < k) h]
theorem OMA.solution : type_of% @OMA.S_mo_173396.main := by
  intro h
  have ev := h.eventually (lt_mem_nhds (by norm_num : (1/2 : ℝ) < 1))
  rw [eventually_inf_principal, eventually_atTop] at ev
  obtain ⟨N,hN⟩ := ev
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (max N (4*(total 1).ncard+1))
  have hh := hN p (le_trans (le_max_left ..) hp) hprime
  have hu : ((scalarClass p).ncard : ℝ) ≤ (total 1).ncard := by exact_mod_cast upper p hprime.pos
  have hl : (4 : ℝ)*(total 1).ncard+1 ≤ (total p).ncard := by exact_mod_cast (le_trans (le_max_right ..) (hp.trans (lower p hprime.pos)))
  change (1/2 : ℝ) < _ / _ at hh
  have := (lt_div_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) (total 1).ncard] : 0 < ((total p).ncard : ℝ)/2)).mp hh
  linarith
