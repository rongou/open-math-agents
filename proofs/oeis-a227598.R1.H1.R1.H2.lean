import OMAReductions.R_oeis_a227598_R1_H1_R1

/-!
Proof of `oeis-a227598.R1.H1.R1.H2`.

We evaluate the constant coefficient of `W * B^n` in `AddMonoidAlgebra ℂ (Fin 6 → ℤ)` by:
1. Representing `U i = single (eVec i) 1` and `V i = single (-eVec i) 1`, where
   `∑ i : Fin 7, a i • eVec i = 0` together with `∑ i, a i = 0` forces `a = 0`.
2. Expanding `D U * D V = det (vandermonde U) * det (vandermonde V)` and `S^(7n)` via the
   multinomial theorem (`Finset.sum_pow_eq_sum_piAntidiag`).
3. Collapsing the constant-coefficient sum to `7! * (7n)! * det M`, where
   `M i j = if j ≤ n + i then ((n + i - j)! : ℂ)⁻¹ else 0`.
4. Multiplying row `i` of `M` by `(n + i)!` to obtain the falling-factorial matrix
   `A i j = ∏ r ∈ range j, (n + i - r) = (vandermonde (n + ·) * U_fall) i j` with `U_fall`
   upper-triangular unipotent, so `det A = det (vandermonde (n + ·)) = ∏ j < 7, j!`.
-/

open Finset

private abbrev Alg := AddMonoidAlgebra ℂ (Fin 6 → ℤ)

private def eVec : Fin 7 → (Fin 6 → ℤ) :=
  Fin.cases 0 (fun i => Pi.single i (1 : ℤ))

private lemma eVec_eval (a : Fin 7 → ℤ) (j : Fin 6) :
    (∑ i : Fin 7, a i • eVec i) j = a j.succ := by
  rw [Finset.sum_apply, Fin.sum_univ_succ]
  simp only [eVec, Fin.cases_zero, Pi.zero_apply, Fin.cases_succ,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp [Pi.single_eq_same]
  · intro k _ hkj
    simp [Pi.single_eq_of_ne hkj.symm]
  · intro h; exact absurd (Finset.mem_univ j) h

private lemma sum_zsmul_eVec_eq_zero_iff (a : Fin 7 → ℤ) (hsum : ∑ i : Fin 7, a i = 0) :
    (∑ i : Fin 7, a i • eVec i = 0) ↔ ∀ i : Fin 7, a i = 0 := by
  constructor
  · intro h
    have hsucc : ∀ j : Fin 6, a j.succ = 0 := by
      intro j
      rw [← eVec_eval a j, h]
      rfl
    have h0 : a 0 = 0 := by
      rw [Fin.sum_univ_succ] at hsum
      have hrest : ∑ j : Fin 6, a j.succ = 0 := Finset.sum_eq_zero (fun j _ => hsucc j)
      linarith
    intro i
    refine Fin.cases h0 hsucc i
  · intro h
    exact Finset.sum_eq_zero (fun i _ => by simp [h i])

private lemma single_one_pow (g : Fin 6 → ℤ) (k : ℕ) :
    (AddMonoidAlgebra.single g (1 : ℂ)) ^ k = AddMonoidAlgebra.single ((k : ℤ) • g) 1 := by
  induction k with
  | zero =>
    simp [AddMonoidAlgebra.one_def]
  | succ k ih =>
    rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, one_mul]
    congr 1
    push_cast
    rw [add_smul, one_smul]

private lemma prod_single_one {ι : Type*} (s : Finset ι) (g : ι → (Fin 6 → ℤ)) :
    (∏ i ∈ s, AddMonoidAlgebra.single (g i) (1 : ℂ)) =
      AddMonoidAlgebra.single (∑ i ∈ s, g i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [AddMonoidAlgebra.one_def]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, ih, AddMonoidAlgebra.single_mul_single, one_mul,
      Finset.sum_insert ha]

private lemma coeff_zero_sum {ι : Type*} (s : Finset ι) (f : ι → Alg) :
    (∑ i ∈ s, f i).coeff 0 = ∑ i ∈ s, (f i).coeff 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, ih]

private lemma prod_lt_eq_neg_det_vandermonde {A : Type*} [CommRing A] (v : Fin 7 → A) :
    (∏ i : Fin 7, ∏ j : Fin 7, if i < j then v i - v j else 1) =
      -(Matrix.vandermonde v).det := by
  rw [Matrix.det_vandermonde]
  have hinner : ∀ i : Fin 7,
      (∏ j : Fin 7, if i < j then v i - v j else 1) =
        (-1 : A) ^ (Finset.Ioi i).card * ∏ j ∈ Finset.Ioi i, (v j - v i) := by
    intro i
    have hfilt : (∏ j : Fin 7, if i < j then v i - v j else 1) =
        ∏ j ∈ Finset.Ioi i, (v i - v j) := by
      rw [← Finset.prod_filter]
      congr 1
      ext j
      simp [Finset.mem_Ioi]
    rw [hfilt]
    have hneg : (∏ j ∈ Finset.Ioi i, (v i - v j)) =
        ∏ j ∈ Finset.Ioi i, ((-1 : A) * (v j - v i)) := by
      refine Finset.prod_congr rfl (fun j _ => by ring)
    rw [hneg, Finset.prod_mul_distrib, Finset.prod_const]
  simp_rw [hinner]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hcard : (∑ i : Fin 7, (Finset.Ioi i).card) = 21 := by decide
  rw [hcard]
  norm_num

private lemma det_vandermonde_single (f : Fin 7 → (Fin 6 → ℤ)) :
    (Matrix.vandermonde (fun i => AddMonoidAlgebra.single (f i) (1 : ℂ))).det =
      ∑ σ : Equiv.Perm (Fin 7),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) •
          AddMonoidAlgebra.single (∑ i : Fin 7, ((σ i : ℕ) : ℤ) • f i) 1 := by
  rw [Matrix.det_apply, ← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin 7)))]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  change Equiv.Perm.sign σ⁻¹ •
      (∏ i : Fin 7, Matrix.vandermonde (fun k => AddMonoidAlgebra.single (f k) (1 : ℂ)) (σ⁻¹ i) i) =
    ((Equiv.Perm.sign σ : ℤ) : ℂ) •
      AddMonoidAlgebra.single (∑ i : Fin 7, ((σ i : ℕ) : ℤ) • f i) 1
  have hprod : (∏ i : Fin 7, Matrix.vandermonde
      (fun k => AddMonoidAlgebra.single (f k) (1 : ℂ)) (σ⁻¹ i) i) =
      AddMonoidAlgebra.single (∑ i : Fin 7, ((σ i : ℕ) : ℤ) • f i) 1 := by
    simp_rw [Matrix.vandermonde_apply, single_one_pow]
    rw [prod_single_one]
    congr 1
    rw [← Equiv.sum_comp σ (fun i => ((i : ℕ) : ℤ) • f (σ⁻¹ i))]
    refine Finset.sum_congr rfl (fun i _ => by simp)
  have hinv : (Equiv.Perm.sign σ)⁻¹ = Equiv.Perm.sign σ := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hprod, map_inv, hinv, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ]

private lemma multinomial_sum_single (m : ℕ) :
    (∑ i : Fin 7, AddMonoidAlgebra.single (eVec i) (1 : ℂ)) ^ m =
      ∑ k ∈ (Finset.univ : Finset (Fin 7)).piAntidiag m,
        (Nat.multinomial Finset.univ k : ℂ) •
          AddMonoidAlgebra.single (∑ i : Fin 7, ((k i : ℕ) : ℤ) • eVec i) 1 := by
  rw [Finset.sum_pow_eq_sum_piAntidiag]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hprod : (∏ i : Fin 7, AddMonoidAlgebra.single (eVec i) (1 : ℂ) ^ k i) =
      AddMonoidAlgebra.single (∑ i : Fin 7, ((k i : ℕ) : ℤ) • eVec i) 1 := by
    simp_rw [single_one_pow]
    exact prod_single_one Finset.univ (fun i => ((k i : ℕ) : ℤ) • eVec i)
  rw [hprod, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℂ]

private noncomputable def invFactMat (n : ℕ) : Matrix (Fin 7) (Fin 7) ℂ :=
  fun i j => if (j : ℕ) ≤ n + (i : ℕ) then (((n + (i : ℕ) - (j : ℕ)).factorial : ℂ)⁻¹) else 0

private lemma inner_piAntidiag_sum (n : ℕ) (σ τ : Equiv.Perm (Fin 7)) :
    (∑ k ∈ (Finset.univ : Finset (Fin 7)).piAntidiag (7 * n),
      if (∑ i : Fin 7, (((σ i : ℕ) : ℤ) - ((τ i : ℕ) : ℤ) + ((k i : ℕ) : ℤ) - (n : ℤ)) • eVec i) = 0
      then (Nat.multinomial Finset.univ k : ℂ)
      else 0) =
      ((7 * n).factorial : ℂ) * ∏ i : Fin 7, invFactMat n (τ i) (σ i) := by
  have hperm_sum : (∑ i : Fin 7, ((σ i : ℕ) : ℤ)) = ∑ i : Fin 7, ((τ i : ℕ) : ℤ) := by
    rw [Equiv.sum_comp σ (fun x : Fin 7 => ((x : ℕ) : ℤ)),
      Equiv.sum_comp τ (fun x : Fin 7 => ((x : ℕ) : ℤ))]
  have hcond_iff : ∀ k ∈ (Finset.univ : Finset (Fin 7)).piAntidiag (7 * n),
      ((∑ i : Fin 7, (((σ i : ℕ) : ℤ) - ((τ i : ℕ) : ℤ) + ((k i : ℕ) : ℤ) - (n : ℤ)) • eVec i) = 0) ↔
        ∀ i : Fin 7, ((k i : ℕ) : ℤ) = (n : ℤ) + ((τ i : ℕ) : ℤ) - ((σ i : ℕ) : ℤ) := by
    intro k hk
    have hk_sum : ∑ i : Fin 7, k i = 7 * n := (Finset.mem_piAntidiag.mp hk).1
    have ha_sum : ∑ i : Fin 7, (((σ i : ℕ) : ℤ) - ((τ i : ℕ) : ℤ) + ((k i : ℕ) : ℤ) - (n : ℤ)) = 0 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hk_sum_z : (∑ i : Fin 7, ((k i : ℕ) : ℤ)) = 7 * (n : ℤ) := by
        exact_mod_cast hk_sum
      norm_num
      linarith
    rw [sum_zsmul_eVec_eq_zero_iff _ ha_sum]
    constructor <;> intro h i <;> linarith [h i]
  by_cases hle : ∀ i : Fin 7, (σ i : ℕ) ≤ n + (τ i : ℕ)
  · let k₀ : Fin 7 → ℕ := fun i => n + (τ i : ℕ) - (σ i : ℕ)
    have hk₀_z : ∀ i : Fin 7, ((k₀ i : ℕ) : ℤ) = (n : ℤ) + ((τ i : ℕ) : ℤ) - ((σ i : ℕ) : ℤ) := by
      intro i
      dsimp [k₀]
      have hi := hle i
      omega
    have hk₀_sum : ∑ i : Fin 7, k₀ i = 7 * n := by
      have hz : ((∑ i : Fin 7, k₀ i : ℕ) : ℤ) = ((7 * n : ℕ) : ℤ) := by
        push_cast
        rw [Finset.sum_congr rfl (fun i _ => hk₀_z i)]
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
        linarith
      exact Int.ofNat.inj hz
    have hk₀_mem : k₀ ∈ (Finset.univ : Finset (Fin 7)).piAntidiag (7 * n) :=
      Finset.mem_piAntidiag.mpr ⟨hk₀_sum, fun i _ => Finset.mem_univ i⟩
    rw [Finset.sum_eq_single k₀]
    · rw [if_pos ((hcond_iff k₀ hk₀_mem).mpr hk₀_z)]
      have hspec : (∏ i : Fin 7, (k₀ i).factorial) * Nat.multinomial Finset.univ k₀ = (7 * n).factorial := by
        rw [Nat.multinomial_spec, hk₀_sum]
      have hspec_c : (∏ i : Fin 7, ((k₀ i).factorial : ℂ)) * (Nat.multinomial Finset.univ k₀ : ℂ) =
          ((7 * n).factorial : ℂ) := by
        exact_mod_cast hspec
      have hprod_ne : (∏ i : Fin 7, ((k₀ i).factorial : ℂ)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr (fun i _ => ?_)
        exact_mod_cast Nat.factorial_ne_zero (k₀ i)
      have hmat : (∏ i : Fin 7, invFactMat n (τ i) (σ i)) =
          (∏ i : Fin 7, ((k₀ i).factorial : ℂ))⁻¹ := by
        rw [← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl (fun i _ => ?_)
        simp [invFactMat, hle i, k₀]
      rw [hmat]
      apply mul_left_cancel₀ hprod_ne
      rw [hspec_c, mul_comm ((7 * n).factorial : ℂ), ← mul_assoc, mul_inv_cancel₀ hprod_ne, one_mul]
    · intro k hk hne
      refine if_neg (fun h => hne ?_)
      have hkz := (hcond_iff k hk).mp h
      funext i
      have hi := hkz i
      have hi0 := hk₀_z i
      omega
    · intro h; exact absurd hk₀_mem h
  · push Not at hle
    obtain ⟨i₀, hi₀⟩ := hle
    have hlhs : (∑ k ∈ (Finset.univ : Finset (Fin 7)).piAntidiag (7 * n),
        if (∑ i : Fin 7, (((σ i : ℕ) : ℤ) - ((τ i : ℕ) : ℤ) + ((k i : ℕ) : ℤ) - (n : ℤ)) • eVec i) = 0
        then (Nat.multinomial Finset.univ k : ℂ)
        else 0) = 0 := by
      refine Finset.sum_eq_zero (fun k hk => ?_)
      refine if_neg (fun h => ?_)
      have hi := (hcond_iff k hk).mp h i₀
      omega
    have hrhs : (∏ i : Fin 7, invFactMat n (τ i) (σ i)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      simp [invFactMat, Nat.not_le.mpr hi₀]
    rw [hlhs, hrhs, mul_zero]

private lemma sum_perm_perm_eq_factorial_mul_det (M : Matrix (Fin 7) (Fin 7) ℂ) :
    (∑ σ : Equiv.Perm (Fin 7), ∑ τ : Equiv.Perm (Fin 7),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        ∏ i : Fin 7, M (τ i) (σ i)) =
      (Nat.factorial 7 : ℂ) * M.det := by
  rw [Finset.sum_comm]
  have hinner : ∀ τ : Equiv.Perm (Fin 7),
      (∑ σ : Equiv.Perm (Fin 7),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          ∏ i : Fin 7, M (τ i) (σ i)) = M.det := by
    intro τ
    rw [← Equiv.sum_comp ((Equiv.inv (Equiv.Perm (Fin 7))).trans (Equiv.mulRight τ))]
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl (fun π _ => ?_)
    change ((Equiv.Perm.sign (π⁻¹ * τ) : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        (∏ i : Fin 7, M (τ i) ((π⁻¹ * τ) i)) =
      Equiv.Perm.sign π • ∏ i : Fin 7, M (π i) i
    have hinv : (Equiv.Perm.sign π)⁻¹ = Equiv.Perm.sign π := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
    have hsign : ((Equiv.Perm.sign (π⁻¹ * τ) : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) =
        ((Equiv.Perm.sign π : ℤ) : ℂ) := by
      rw [map_mul, map_inv, hinv, Units.val_mul, Int.cast_mul]
      have hsq : ((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
      linear_combination ((Equiv.Perm.sign π : ℤ) : ℂ) * hsq
    have hprod : (∏ i : Fin 7, M (τ i) ((π⁻¹ * τ) i)) = ∏ i : Fin 7, M (π i) i := by
      have h1 : (∏ i : Fin 7, M (τ i) ((π⁻¹ * τ) i)) = ∏ i : Fin 7, M i (π⁻¹ i) :=
        Equiv.prod_comp τ (fun x => M x (π⁻¹ x))
      rw [h1, ← Equiv.prod_comp π (fun x => M x (π⁻¹ x))]
      refine Finset.prod_congr rfl (fun i _ => by simp)
    rw [hsign, hprod, Units.smul_def, zsmul_eq_mul]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

private noncomputable def fallingPoly : ℕ → Polynomial ℂ
  | 0 => 1
  | j + 1 => fallingPoly j * (Polynomial.X - Polynomial.C (j : ℂ))

private lemma fallingPoly_monic (j : ℕ) : (fallingPoly j).Monic := by
  induction j with
  | zero => exact Polynomial.monic_one
  | succ j ih => exact ih.mul (Polynomial.monic_X_sub_C _)

private lemma fallingPoly_natDegree (j : ℕ) : (fallingPoly j).natDegree = j := by
  induction j with
  | zero => simp [fallingPoly]
  | succ j ih =>
    rw [fallingPoly, (fallingPoly_monic j).natDegree_mul (Polynomial.monic_X_sub_C _), ih,
      Polynomial.natDegree_X_sub_C]

private lemma fallingPoly_eval (j : ℕ) (z : ℂ) :
    (fallingPoly j).eval z = ∏ r ∈ Finset.range j, (z - (r : ℂ)) := by
  induction j with
  | zero => simp [fallingPoly]
  | succ j ih =>
    rw [fallingPoly, Polynomial.eval_mul, ih, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Finset.prod_range_succ]

private lemma factorial_mul_invFactMat (n : ℕ) (i j : Fin 7) :
    ((n + (i : ℕ)).factorial : ℂ) * invFactMat n i j =
      (fallingPoly j).eval ((n + (i : ℕ) : ℕ) : ℂ) := by
  rw [fallingPoly_eval]
  by_cases hle : (j : ℕ) ≤ n + (i : ℕ)
  · simp only [invFactMat, if_pos hle]
    have hprod_fact : ∀ (m k : ℕ), k ≤ m →
        ((m - k).factorial : ℂ) * (∏ r ∈ Finset.range k, ((m : ℂ) - (r : ℂ))) = (m.factorial : ℂ) := by
      intro m k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [Finset.prod_range_succ, ← mul_assoc]
        have hstep : ((m - (k + 1)).factorial : ℂ) * ((m : ℂ) - (k : ℂ)) = ((m - k).factorial : ℂ) := by
          have hm : m - k = (m - (k + 1)) + 1 := by omega
          rw [hm, Nat.factorial_succ]
          push_cast
          have hsub : ((m - (k + 1) : ℕ) : ℂ) + 1 = (m : ℂ) - (k : ℂ) := by
            have : (m - (k + 1)) + 1 + k = m := by omega
            have hcast : (((m - (k + 1)) + 1 + k : ℕ) : ℂ) = (m : ℂ) := by exact_mod_cast this
            push_cast at hcast
            linear_combination hcast
          rw [hsub]; ring
        calc
          ((m - (k + 1)).factorial : ℂ) * (∏ r ∈ Finset.range k, ((m : ℂ) - (r : ℂ))) * ((m : ℂ) - (k : ℂ))
              = (((m - (k + 1)).factorial : ℂ) * ((m : ℂ) - (k : ℂ))) *
                  (∏ r ∈ Finset.range k, ((m : ℂ) - (r : ℂ))) := by ring
          _ = ((m - k).factorial : ℂ) * (∏ r ∈ Finset.range k, ((m : ℂ) - (r : ℂ))) := by rw [hstep]
          _ = (m.factorial : ℂ) := ih (by omega)
    have hne : (((n + (i : ℕ) - (j : ℕ)).factorial : ℂ)) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero _
    have hpf := hprod_fact (n + (i : ℕ)) (j : ℕ) hle
    apply mul_left_cancel₀ hne
    rw [hpf, mul_comm ((n + (i : ℕ)).factorial : ℂ), ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  · simp only [invFactMat, if_neg hle, mul_zero]
    symm
    refine Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_of_not_ge hle)) ?_
    simp

private lemma det_invFactMat (n : ℕ) :
    (∏ i ∈ Finset.range 7, ((n + i).factorial : ℂ)) * (invFactMat n).det =
      ∏ j ∈ Finset.range 7, (j.factorial : ℂ) := by
  let d : Fin 7 → ℂ := fun i => ((n + (i : ℕ)).factorial : ℂ)
  let x : Fin 7 → ℂ := fun i => ((n + (i : ℕ) : ℕ) : ℂ)
  let U : Matrix (Fin 7) (Fin 7) ℂ := fun k j => (fallingPoly j).coeff k
  have hprod_mat : Matrix.diagonal d * invFactMat n = Matrix.vandermonde x * U := by
    ext i j
    rw [Matrix.diagonal_mul, factorial_mul_invFactMat n i j, Matrix.mul_apply]
    simp_rw [Matrix.vandermonde_apply, U]
    rw [Polynomial.eval_eq_sum_range' (n := 7) (by rw [fallingPoly_natDegree]; exact j.isLt)]
    rw [Fin.sum_univ_eq_sum_range (fun k => x i ^ k * (fallingPoly j).coeff k) 7]
    refine Finset.sum_congr rfl (fun k _ => mul_comm _ _)
  have hU_tri : U.BlockTriangular id := by
    intro k j hkj
    dsimp [U]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [fallingPoly_natDegree]; exact hkj)
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    refine Finset.prod_eq_one (fun j _ => ?_)
    dsimp [U]
    have hcoeff : (fallingPoly j).coeff j = (fallingPoly j).leadingCoeff := by
      rw [Polynomial.leadingCoeff, fallingPoly_natDegree]
    rw [hcoeff]
    exact (fallingPoly_monic j).leadingCoeff
  have hdet_eq : (∏ i : Fin 7, d i) * (invFactMat n).det = (Matrix.vandermonde x).det := by
    have h1 := congr_arg Matrix.det hprod_mat
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, hU_det, mul_one] at h1
    exact h1
  have hd_eq : (∏ i : Fin 7, d i) = ∏ i ∈ Finset.range 7, ((n + i).factorial : ℂ) := by
    exact Fin.prod_univ_eq_prod_range (fun i => ((n + i).factorial : ℂ)) 7
  have hvand : (Matrix.vandermonde x).det = ∏ j ∈ Finset.range 7, (j.factorial : ℂ) := by
    rw [Matrix.det_vandermonde]
    have hnat : (∏ i : Fin 7, ∏ j ∈ Finset.Ioi i, ((j : ℕ) - (i : ℕ))) =
        ∏ j ∈ Finset.range 7, j.factorial := by decide
    have hcast : (∏ i : Fin 7, ∏ j ∈ Finset.Ioi i, (x j - x i)) =
        ((∏ i : Fin 7, ∏ j ∈ Finset.Ioi i, ((j : ℕ) - (i : ℕ)) : ℕ) : ℂ) := by
      push_cast
      refine Finset.prod_congr rfl (fun i _ => Finset.prod_congr rfl (fun j hj => ?_))
      have hlt : (i : ℕ) < (j : ℕ) := Fin.lt_def.mp (Finset.mem_Ioi.mp hj)
      rw [Nat.cast_sub (le_of_lt hlt)]
      dsimp [x]
      push_cast
      ring
    rw [hcast, hnat]
    push_cast
    rfl
  rw [← hd_eq, hdet_eq, hvand]

private lemma coeff_zero_four_sums {α β γ : Type*}
    (sa : Finset α) (sb : Finset β) (sc : Finset γ)
    (ca : α → ℂ) (cb : β → ℂ) (cc : γ → ℂ)
    (ga : α → Fin 6 → ℤ) (gb : β → Fin 6 → ℤ) (gc : γ → Fin 6 → ℤ) (gd : Fin 6 → ℤ) :
    (((∑ a ∈ sa, ca a • AddMonoidAlgebra.single (ga a) (1 : ℂ)) *
      (∑ b ∈ sb, cb b • AddMonoidAlgebra.single (gb b) (1 : ℂ))) *
     ((∑ c ∈ sc, cc c • AddMonoidAlgebra.single (gc c) (1 : ℂ)) *
      AddMonoidAlgebra.single gd (1 : ℂ))).coeff 0 =
    ∑ a ∈ sa, ∑ b ∈ sb, ∑ c ∈ sc,
      ca a * cb b * cc c * (AddMonoidAlgebra.single (ga a + gb b + (gc c + gd)) (1 : ℂ)).coeff 0 := by
  have hsingle : ∀ a b c,
      ((ca a • AddMonoidAlgebra.single (ga a) (1 : ℂ)) *
        (cb b • AddMonoidAlgebra.single (gb b) (1 : ℂ))) *
      ((cc c • AddMonoidAlgebra.single (gc c) (1 : ℂ)) *
        AddMonoidAlgebra.single gd (1 : ℂ)) =
      (ca a * cb b * cc c) • AddMonoidAlgebra.single (ga a + gb b + (gc c + gd)) (1 : ℂ) := by
    intro a b c
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, AddMonoidAlgebra.single_mul_single, one_mul]
    congr 1
    ring
  have hab : (∑ a ∈ sa, ca a • AddMonoidAlgebra.single (ga a) (1 : ℂ)) *
      (∑ b ∈ sb, cb b • AddMonoidAlgebra.single (gb b) (1 : ℂ)) =
      ∑ a ∈ sa, ∑ b ∈ sb,
        (ca a • AddMonoidAlgebra.single (ga a) (1 : ℂ)) *
          (cb b • AddMonoidAlgebra.single (gb b) (1 : ℂ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a _ => Finset.mul_sum _ _ _)
  have hcd : (∑ c ∈ sc, cc c • AddMonoidAlgebra.single (gc c) (1 : ℂ)) *
      AddMonoidAlgebra.single gd (1 : ℂ) =
      ∑ c ∈ sc, (cc c • AddMonoidAlgebra.single (gc c) (1 : ℂ)) *
        AddMonoidAlgebra.single gd (1 : ℂ) := Finset.sum_mul _ _ _
  rw [hab, hcd, Finset.sum_mul, coeff_zero_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_mul, coeff_zero_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.mul_sum, coeff_zero_sum]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [hsingle a b c, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]

theorem OMA.solution : OMA.R_oeis_a227598_R1_H1_R1.H2 := by
  intro n hn
  let U : Fin 7 → Alg := Fin.cases 1 (fun i => AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) 1)
  let V : Fin 7 → Alg := Fin.cases 1 (fun i => AddMonoidAlgebra.single (Pi.single i (-1 : ℤ)) 1)
  let D (v : Fin 7 → Alg) : Alg := ∏ i, ∏ j, if i < j then v i - v j else 1
  let W : Alg := D U * D V
  let S : Alg := ∑ i, U i
  let T : Alg := ∏ i, V i
  let B : Alg := (((7 : ℂ)⁻¹) • S) ^ 7 * T
  change (((7 * n).factorial : ℝ) * (∏ j ∈ Finset.range 7, (j.factorial : ℝ)) /
      ∏ j ∈ Finset.range 7, ((n + j).factorial : ℝ)) =
    7 ^ (7 * n) * ((W * (B * B ^ (n - 1))).coeff 0).re / ((Nat.factorial 7 : ℝ))
  have hU_eq : U = fun i => AddMonoidAlgebra.single (eVec i) 1 := by
    funext i
    refine Fin.cases ?_ (fun j => rfl) i
    simp [U, eVec, AddMonoidAlgebra.one_def]
  have hV_eq : V = fun i => AddMonoidAlgebra.single (-eVec i) 1 := by
    funext i
    refine Fin.cases ?_ ?_ i
    · simp [V, eVec, AddMonoidAlgebra.one_def]
    · intro j
      simp [V, eVec, Pi.single_neg]
  have hBpow : B * B ^ (n - 1) = (((7 : ℂ)⁻¹) ^ (7 * n)) • (S ^ (7 * n) * T ^ n) := by
    have h1 : B * B ^ (n - 1) = B ^ n := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    rw [h1]
    dsimp [B]
    rw [mul_pow, smul_pow, smul_pow, ← pow_mul, ← pow_mul, smul_mul_assoc]
  have hW_eq : W = (Matrix.vandermonde U).det * (Matrix.vandermonde V).det := by
    dsimp [W, D]
    rw [prod_lt_eq_neg_det_vandermonde U, prod_lt_eq_neg_det_vandermonde V, neg_mul_neg]
  have hTn : T ^ n = AddMonoidAlgebra.single (∑ i : Fin 7, -(n : ℤ) • eVec i) 1 := by
    dsimp [T]
    rw [hV_eq, prod_single_one, single_one_pow]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [smul_neg, neg_smul]
  have hcoeff_c : ((7 : ℂ) ^ (7 * n)) * (W * (B * B ^ (n - 1))).coeff 0 =
      (Nat.factorial 7 : ℂ) * ((7 * n).factorial : ℂ) * (invFactMat n).det := by
    rw [hBpow, mul_smul_comm, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
    have h7cancel : (7 : ℂ) ^ (7 * n) * ((7 : ℂ)⁻¹ ^ (7 * n) * (W * (S ^ (7 * n) * T ^ n)).coeff 0) =
        (W * (S ^ (7 * n) * T ^ n)).coeff 0 := by
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num : (7 : ℂ) ≠ 0), one_pow, one_mul]
    rw [h7cancel, hW_eq, hU_eq, hV_eq]
    have hS : S ^ (7 * n) = ∑ k ∈ (Finset.univ : Finset (Fin 7)).piAntidiag (7 * n),
        (Nat.multinomial Finset.univ k : ℂ) •
          AddMonoidAlgebra.single (∑ i : Fin 7, ((k i : ℕ) : ℤ) • eVec i) 1 := by
      dsimp [S]; rw [hU_eq]; exact multinomial_sum_single (7 * n)
    have hexp : ∀ (σ τ : Equiv.Perm (Fin 7)) (k : Fin 7 → ℕ),
        (∑ i : Fin 7, ((σ i : ℕ) : ℤ) • eVec i) + (∑ i : Fin 7, ((τ i : ℕ) : ℤ) • -eVec i) +
          ((∑ i : Fin 7, ((k i : ℕ) : ℤ) • eVec i) + (∑ i : Fin 7, -(n : ℤ) • eVec i)) =
          ∑ i : Fin 7, (((σ i : ℕ) : ℤ) - ((τ i : ℕ) : ℤ) + ((k i : ℕ) : ℤ) - (n : ℤ)) • eVec i := by
      intro σ τ k
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [smul_neg, sub_eq_add_neg, add_smul, neg_smul]
      abel
    rw [det_vandermonde_single, det_vandermonde_single, hS, hTn, coeff_zero_four_sums]
    have hterm : ∀ (σ τ : Equiv.Perm (Fin 7)),
        (∑ k ∈ (Finset.univ : Finset (Fin 7)).piAntidiag (7 * n),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
            (Nat.multinomial Finset.univ k : ℂ) *
              (AddMonoidAlgebra.single
                ((∑ i : Fin 7, ((σ i : ℕ) : ℤ) • eVec i) +
                  (∑ i : Fin 7, ((τ i : ℕ) : ℤ) • -eVec i) +
                  ((∑ i : Fin 7, ((k i : ℕ) : ℤ) • eVec i) +
                    (∑ i : Fin 7, -(n : ℤ) • eVec i))) 1).coeff 0) =
        ((7 * n).factorial : ℂ) *
          (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
            ∏ i : Fin 7, invFactMat n (τ i) (σ i)) := by
      intro σ τ
      have hpull : (∑ k ∈ (Finset.univ : Finset (Fin 7)).piAntidiag (7 * n),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
            (Nat.multinomial Finset.univ k : ℂ) *
              (AddMonoidAlgebra.single
                ((∑ i : Fin 7, ((σ i : ℕ) : ℤ) • eVec i) +
                  (∑ i : Fin 7, ((τ i : ℕ) : ℤ) • -eVec i) +
                  ((∑ i : Fin 7, ((k i : ℕ) : ℤ) • eVec i) +
                    (∑ i : Fin 7, -(n : ℤ) • eVec i))) 1).coeff 0) =
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
            ∑ k ∈ (Finset.univ : Finset (Fin 7)).piAntidiag (7 * n),
              if (∑ i : Fin 7, (((σ i : ℕ) : ℤ) - ((τ i : ℕ) : ℤ) + ((k i : ℕ) : ℤ) - (n : ℤ)) • eVec i) = 0
              then (Nat.multinomial Finset.univ k : ℂ)
              else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [hexp σ τ k, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        split_ifs <;> ring
      rw [hpull, inner_piAntidiag_sum]
      ring
    trans (∑ σ : Equiv.Perm (Fin 7), ∑ τ : Equiv.Perm (Fin 7),
      ((7 * n).factorial : ℂ) *
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          ∏ i : Fin 7, invFactMat n (τ i) (σ i)))
    · exact Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun τ _ => hterm σ τ))
    · simp_rw [← Finset.mul_sum]
      rw [sum_perm_perm_eq_factorial_mul_det]
      ring
  have hdenom_ne_c : (∏ j ∈ Finset.range 7, ((n + j).factorial : ℂ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr (fun j _ => ?_)
    exact_mod_cast Nat.factorial_ne_zero (n + j)
  have hdet_div : (invFactMat n).det =
      (∏ j ∈ Finset.range 7, (j.factorial : ℂ)) / ∏ j ∈ Finset.range 7, ((n + j).factorial : ℂ) := by
    rw [eq_div_iff hdenom_ne_c, mul_comm]
    exact det_invFactMat n
  rw [hdet_div] at hcoeff_c
  have hreal_rhs : (Nat.factorial 7 : ℂ) * ((7 * n).factorial : ℂ) *
      ((∏ j ∈ Finset.range 7, (j.factorial : ℂ)) / ∏ j ∈ Finset.range 7, ((n + j).factorial : ℂ)) =
      (((Nat.factorial 7 : ℝ) * ((7 * n).factorial : ℝ) *
        ((∏ j ∈ Finset.range 7, (j.factorial : ℝ)) /
          ∏ j ∈ Finset.range 7, ((n + j).factorial : ℝ)) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hreal_rhs] at hcoeff_c
  have hre := congr_arg Complex.re hcoeff_c
  rw [Complex.ofReal_re] at hre
  have hlhs_re : ((7 : ℂ) ^ (7 * n) * (W * (B * B ^ (n - 1))).coeff 0).re =
      (7 : ℝ) ^ (7 * n) * ((W * (B * B ^ (n - 1))).coeff 0).re := by
    have h7 : ((7 : ℂ) ^ (7 * n)) = (((7 : ℝ) ^ (7 * n) : ℝ) : ℂ) := by push_cast; rfl
    rw [h7, Complex.re_ofReal_mul]
  rw [hlhs_re] at hre
  have h7f_ne : (Nat.factorial 7 : ℝ) ≠ 0 := by norm_num
  rw [eq_div_iff h7f_ne, mul_comm, hre]
  ring
