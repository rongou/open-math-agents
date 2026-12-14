import OMAStatements.S_mo_108732
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing

open OMA.S_mo_108732

private lemma even_card_fixed_point_free_involution {S : Type*} [DecidableEq S]
    (σ : S → S) (hσ : ∀ i, σ (σ i) = i) :
    ∀ k : ℕ, ∀ T : Finset S, T.card = k →
      (∀ i ∈ T, σ i ∈ T) → (∀ i ∈ T, σ i ≠ i) → Even T.card := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro T hcard hclosed hne
      rcases Finset.eq_empty_or_nonempty T with rfl | ⟨a, ha⟩
      · simp
      · have hsa : σ a ∈ T := hclosed a ha
        have hne_a : σ a ≠ a := hne a ha
        let T' : Finset S := (T.erase a).erase (σ a)
        have hmem_erase : σ a ∈ T.erase a := Finset.mem_erase.mpr ⟨hne_a, hsa⟩
        have hcard' : T'.card + 2 = T.card := by
          have h1 : (T.erase a).card + 1 = T.card := Finset.card_erase_add_one ha
          have h2 : T'.card + 1 = (T.erase a).card := Finset.card_erase_add_one hmem_erase
          omega
        have hlt : T'.card < k := by omega
        have hclosed' : ∀ i ∈ T', σ i ∈ T' := by
          intro i hi
          have hi1 : i ≠ σ a ∧ i ∈ T.erase a := Finset.mem_erase.mp hi
          have hi2 : i ≠ a ∧ i ∈ T := Finset.mem_erase.mp hi1.2
          have hsiT : σ i ∈ T := hclosed i hi2.2
          have hsi_ne_a : σ i ≠ a := by
            intro heq
            apply hi1.1
            have := congr_arg σ heq
            rwa [hσ] at this
          have hsi_ne_sa : σ i ≠ σ a := by
            intro heq
            apply hi2.1
            have := congr_arg σ heq
            rwa [hσ, hσ] at this
          exact Finset.mem_erase.mpr ⟨hsi_ne_sa, Finset.mem_erase.mpr ⟨hsi_ne_a, hsiT⟩⟩
        have hne' : ∀ i ∈ T', σ i ≠ i := by
          intro i hi
          exact hne i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
        have heven' : Even T'.card := ih T'.card hlt T' rfl hclosed' hne'
        rw [← hcard']
        exact heven'.add even_two

private lemma signedPermMat_sq {K S : Type*} [Ring K] [Fintype S] [DecidableEq S]
    (σ : S → S) (hσ : ∀ i, σ (σ i) = i) :
    signedPermMat K σ * signedPermMat K σ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, signedPermMat, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ i)]
  · simp only [↓reduceIte]
    by_cases hij : i = j
    · subst hij
      rw [hσ, if_pos rfl, if_pos rfl, neg_mul_neg, one_mul]
    · have hne : j ≠ σ (σ i) := by rw [hσ]; exact Ne.symm hij
      rw [if_neg hne, if_neg hij, mul_zero]
  · intro k _ hk
    rw [if_neg hk, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ (σ i)) h

private lemma signedPermMat_trace {K S : Type*} [CommRing K] [Fintype S] [DecidableEq S]
    (σ : S → S) :
    (signedPermMat K σ).trace = -((Finset.univ.filter fun i : S => σ i = i).card : K) := by
  simp only [Matrix.trace, Matrix.diag, signedPermMat]
  rw [Finset.card_filter, Nat.cast_sum]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : σ i = i
  · rw [if_pos hi, if_pos hi.symm]
    simp
  · have hi' : i ≠ σ i := fun h => hi h.symm
    rw [if_neg hi, if_neg hi']
    simp

private lemma trace_slJordan_eq_zero {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 2 ≤ n)
    (X Y : Matrix (Fin n) (Fin n) K) :
    isTraceless (slJordan X Y) := by
  simp only [isTraceless, slJordan, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  rw [Matrix.trace_mul_comm Y X]
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0]
  ring

private lemma slJordan_two_eq_zero {K : Type*} [Field K] [CharZero K]
    (X Y : Matrix (Fin 2) (Fin 2) K) (hX : isTraceless X) (hY : isTraceless Y) :
    slJordan X Y = 0 := by
  have hX' : X 0 0 + X 1 1 = 0 := by
    simpa [isTraceless, Matrix.trace, Fin.sum_univ_two] using hX
  have hY' : Y 0 0 + Y 1 1 = 0 := by
    simpa [isTraceless, Matrix.trace, Fin.sum_univ_two] using hY
  have hX1 : X 1 1 = -X 0 0 := eq_neg_of_add_eq_zero_right hX'
  have hY1 : Y 1 1 = -Y 0 0 := eq_neg_of_add_eq_zero_right hY'
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [slJordan, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.zero_apply, Matrix.trace, Matrix.diag, Fin.sum_univ_two,
      smul_eq_mul, Fin.isValue, Nat.cast_ofNat, hX1, hY1, ↓reduceIte, Fin.zero_eta, Fin.mk_one,
      Fin.reduceEq]
     field_simp [h2]
     ring)

theorem OMA.solution : type_of% @OMA.S_mo_108732.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: General orthogonal involution splitting on End_K(V)
    intro K A L _ _ _ _ _ _ τ ρ hττ hτmul hτρ
    have hcomm : ∀ (x : L) (a : A), τ (ρ x * a - a * ρ x) = ρ x * τ a - τ a * ρ x := by
      intro x a
      rw [map_sub, hτmul, hτmul, hτρ]
      simp [sub_eq_add_neg, add_comm]
    have h2 : (2 : K) ≠ 0 := two_ne_zero
    have hcompl : IsCompl (LinearMap.ker (τ - 1)) (LinearMap.ker (τ + 1)) := by
      rw [isCompl_iff, disjoint_iff, codisjoint_iff]
      constructor
      · rw [eq_bot_iff]
        intro a ⟨h1, h2'⟩
        have h1' : a ∈ LinearMap.ker (τ - 1) := h1
        have h2'' : a ∈ LinearMap.ker (τ + 1) := h2'
        rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at h1'
        rw [LinearMap.mem_ker, LinearMap.add_apply, Module.End.one_apply] at h2''
        rw [h1'] at h2''
        have h2a : (2 : K) • a = 0 := by
          rw [two_smul]
          exact h2''
        exact (Submodule.mem_bot K).mpr ((smul_eq_zero.mp h2a).resolve_left h2)
      · rw [eq_top_iff]
        intro a _
        let aPlus : A := (2 : K)⁻¹ • (a + τ a)
        let aMinus : A := (2 : K)⁻¹ • (a - τ a)
        have hp : aPlus ∈ LinearMap.ker (τ - 1) := by
          rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
          simp only [aPlus, map_smul, map_add, hττ, add_comm]
        have hm : aMinus ∈ LinearMap.ker (τ + 1) := by
          rw [LinearMap.mem_ker, LinearMap.add_apply, Module.End.one_apply]
          simp only [aMinus, map_smul, map_sub, hττ, ← smul_add]
          rw [sub_add_sub_cancel, sub_self, smul_zero]
        have hsum : aPlus + aMinus = a := by
          simp only [aPlus, aMinus, ← smul_add]
          have : (a + τ a) + (a - τ a) = (2 : K) • a := by
            rw [two_smul, ← add_sub_assoc, add_assoc, add_comm (τ a) a, ← add_assoc, add_sub_cancel_right]
          rw [this, smul_smul, inv_mul_cancel₀ h2, one_smul]
        rw [← hsum]
        exact Submodule.add_mem_sup hp hm
    refine ⟨hcomm, hcompl, ?_⟩
    intro φ
    let φ1 : L →ₗ[K] A := (2 : K)⁻¹ • (φ + τ.comp φ)
    let φ2 : L →ₗ[K] A := (2 : K)⁻¹ • (φ - τ.comp φ)
    refine ⟨(φ1, φ2), ⟨?_, ?_, ?_⟩, ?_⟩
    · intro x
      simp only [φ1, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply,
        map_smul, map_add, hττ, add_comm]
    · intro x
      simp only [φ2, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        map_smul, map_sub, hττ, ← smul_neg, neg_sub]
    · intro x
      simp only [φ1, φ2, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.comp_apply, ← smul_add]
      have : (φ x + τ (φ x)) + (φ x - τ (φ x)) = (2 : K) • φ x := by
        rw [two_smul, ← add_sub_assoc, add_assoc, add_comm (τ (φ x)) (φ x), ← add_assoc, add_sub_cancel_right]
      rw [this, smul_smul, inv_mul_cancel₀ h2, one_smul]
    · rintro ⟨ψ1, ψ2⟩ ⟨hψ1, hψ2, hψsum⟩
      apply Prod.ext
      · ext x
        have h1 := hψsum x
        have h2x := congr_arg τ (hψsum x)
        rw [map_add, hψ1 x, hψ2 x] at h2x
        have hadd : φ x + τ (φ x) = (2 : K) • ψ1 x := by
          rw [h2x, h1, two_smul, add_add_add_comm, add_neg_cancel, add_zero]
        simp only [φ1, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply, hadd,
          smul_smul, inv_mul_cancel₀ h2, one_smul]
      · ext x
        have h1 := hψsum x
        have h2x := congr_arg τ (hψsum x)
        rw [map_add, hψ1 x, hψ2 x] at h2x
        have hsub : φ x - τ (φ x) = (2 : K) • ψ2 x := by
          rw [h2x, h1, two_smul, add_sub_add_comm, sub_self, zero_add, sub_neg_eq_add]
        simp only [φ2, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply, hsub,
          smul_smul, inv_mul_cancel₀ h2, one_smul]
  · -- Part 2: Exact Dynkin-involution multiplicity formulae
    intro K S _ _ _ _ σ hσ
    dsimp only
    set M := signedPermMat K σ
    set Palt := (2 : K)⁻¹ • ((1 : Matrix S S K) - M)
    set Psym := (2 : K)⁻¹ • ((1 : Matrix S S K) + M)
    set nFix := (Finset.univ.filter fun i : S => σ i = i).card
    set nMov := (Finset.univ.filter fun i : S => σ i ≠ i).card
    have hM2 : M * M = 1 := signedPermMat_sq σ hσ
    have h2 : (2 : K) ≠ 0 := two_ne_zero
    have hPalt2 : Palt * Palt = Palt := by
      simp only [Palt, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hmul : ((1 : Matrix S S K) - M) * ((1 : Matrix S S K) - M) =
          (2 : K) • ((1 : Matrix S S K) - M) := by
        rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hM2, two_smul]
        simp [sub_eq_add_neg, add_comm, add_left_comm]
      rw [hmul, smul_smul]
      congr 1
      rw [mul_assoc, inv_mul_cancel₀ h2, mul_one]
    have hPsym2 : Psym * Psym = Psym := by
      simp only [Psym, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hmul : ((1 : Matrix S S K) + M) * ((1 : Matrix S S K) + M) =
          (2 : K) • ((1 : Matrix S S K) + M) := by
        rw [add_mul, mul_add, mul_add, one_mul, mul_one, hM2, two_smul]
        simp [add_comm, add_left_comm]
      rw [hmul, smul_smul]
      congr 1
      rw [mul_assoc, inv_mul_cancel₀ h2, mul_one]
    have hPaltPsym : Palt * Psym = 0 := by
      simp only [Palt, Psym, Matrix.smul_mul, Matrix.mul_smul]
      have hmul : ((1 : Matrix S S K) - M) * ((1 : Matrix S S K) + M) = 0 := by
        rw [sub_mul, mul_add, mul_add, one_mul, mul_one, one_mul, hM2, add_comm M (1 : Matrix S S K),
          sub_self]
      rw [hmul, smul_zero, smul_zero]
    have hPsymPalt : Psym * Palt = 0 := by
      simp only [Palt, Psym, Matrix.smul_mul, Matrix.mul_smul]
      have hmul : ((1 : Matrix S S K) + M) * ((1 : Matrix S S K) - M) = 0 := by
        rw [add_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hM2, sub_add_sub_cancel', sub_self]
      rw [hmul, smul_zero, smul_zero]
    have hsum1 : Palt + Psym = 1 := by
      simp only [Palt, Psym, ← smul_add]
      have hadd : ((1 : Matrix S S K) - M) + ((1 : Matrix S S K) + M) =
          (2 : K) • (1 : Matrix S S K) := by
        rw [two_smul, sub_add_add_cancel]
      rw [hadd, smul_smul, inv_mul_cancel₀ h2, one_smul]
    have hMovEven : Even nMov := by
      apply even_card_fixed_point_free_involution σ hσ nMov _ rfl
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        intro h
        apply hi
        rw [hσ] at h
        exact h.symm
      · intro i hi
        exact (Finset.mem_filter.mp hi).2
    have hcardSum : nFix + nMov = Fintype.card S := by
      simpa [nFix, nMov] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset S)) (p := fun i : S => σ i = i)
    obtain ⟨m, hm⟩ := hMovEven
    have hmdiv : nMov / 2 = m := by omega
    have hMtr : M.trace = -(nFix : K) := signedPermMat_trace σ
    have hPaltTr : Palt.trace = ((nFix + nMov / 2 : ℕ) : K) := by
      simp only [Palt, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, hMtr, smul_eq_mul]
      have hcardK : (Fintype.card S : K) = (nFix : K) + (2 * m : K) := by
        have : Fintype.card S = nFix + 2 * m := by omega
        exact_mod_cast this
      rw [hcardK, hmdiv]
      push_cast
      field_simp [h2]
      ring
    have hPsymTr : Psym.trace = ((nMov / 2 : ℕ) : K) := by
      simp only [Psym, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, hMtr, smul_eq_mul]
      have hcardK : (Fintype.card S : K) = (nFix : K) + (2 * m : K) := by
        have : Fintype.card S = nFix + 2 * m := by omega
        exact_mod_cast this
      rw [hcardK, hmdiv]
      field_simp [h2]
      ring
    have hiff1 : Psym = 0 ↔ ∀ i : S, σ i = i := by
      constructor
      · intro h0 i
        have hdiag := congr_fun (congr_fun h0 i) i
        simp only [Psym, M, signedPermMat, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
          Matrix.zero_apply, ↓reduceIte, smul_eq_mul] at hdiag
        by_contra hne
        have hne' : i ≠ σ i := fun h => hne h.symm
        rw [if_neg hne', add_zero, mul_one] at hdiag
        exact inv_ne_zero h2 hdiag
      · intro hfix
        ext i j
        simp only [Psym, M, signedPermMat, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
          Matrix.zero_apply, hfix i, smul_eq_mul]
        by_cases hij : i = j
        · subst hij; simp
        · have hji : j ≠ i := Ne.symm hij
          rw [if_neg hij, if_neg hji, add_zero, mul_zero]
    have hiff2 : nMov / 2 = 0 ↔ ∀ i : S, σ i = i := by
      constructor
      · intro h0 i
        have hMov0 : nMov = 0 := by omega
        have hempty : (Finset.univ.filter fun j : S => σ j ≠ j) = ∅ :=
          Finset.card_eq_zero.mp hMov0
        by_contra hne
        have : i ∈ Finset.univ.filter fun j : S => σ j ≠ j :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
        rw [hempty] at this
        exact Finset.notMem_empty i this
      · intro hfix
        have hempty : (Finset.univ.filter fun j : S => σ j ≠ j) = ∅ := by
          ext j
          simp [hfix j]
        have hMov0 : nMov = 0 := by simp [nMov, hempty]
        omega
    exact ⟨hM2, hPalt2, hPsym2, hPaltPsym, hPsymPalt, hsum1, ⟨m, hm⟩, hPaltTr, hPsymTr,
      by omega, hiff1, hiff2⟩
  · -- Part 3: Explicit adjoint realization for sl_n(K) for every n ≥ 2
    intro K _ _ n hn
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro X Y Z
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [isTraceless, slBracket, Matrix.trace_sub, Matrix.trace_mul_comm X Y]
      · exact trace_slJordan_eq_zero hn X Y
      · simp [slBracket]
      · simp [slJordan, add_comm, Matrix.trace_mul_comm Y X]
      · simp only [slBracket]
        noncomm_ring
      · simp only [slBracket, slJordan]
        have htr1 : ((Z * X - X * Z) * Y).trace + (X * (Z * Y - Y * Z)).trace = 0 := by
          have h1 : (Z * X - X * Z) * Y + X * (Z * Y - Y * Z) = Z * (X * Y) - (X * Y) * Z := by
            noncomm_ring
          rw [← Matrix.trace_add, h1, Matrix.trace_sub, Matrix.trace_mul_comm Z (X * Y), sub_self]
        have hcomm1 : Z * ((2 / (n : K)) • (X * Y).trace • (1 : Matrix (Fin n) (Fin n) K)) -
            ((2 / (n : K)) • (X * Y).trace • (1 : Matrix (Fin n) (Fin n) K)) * Z = 0 := by
          simp
        have hsum :
            Z * (X * Y + Y * X - (2 / (n : K)) • (X * Y).trace • 1) -
            (X * Y + Y * X - (2 / (n : K)) • (X * Y).trace • 1) * Z =
            Z * (X * Y + Y * X) - (X * Y + Y * X) * Z := by
          rw [mul_sub, sub_mul, sub_sub_sub_comm, hcomm1, sub_zero]
        rw [hsum]
        have hcomb :
            ((Z * X - X * Z) * Y + Y * (Z * X - X * Z) -
              (2 / (n : K)) • ((Z * X - X * Z) * Y).trace • 1) +
            (X * (Z * Y - Y * Z) + (Z * Y - Y * Z) * X -
              (2 / (n : K)) • (X * (Z * Y - Y * Z)).trace • 1) =
            ((Z * X - X * Z) * Y + Y * (Z * X - X * Z) +
              (X * (Z * Y - Y * Z) + (Z * Y - Y * Z) * X)) -
            (2 / (n : K)) • (((Z * X - X * Z) * Y).trace +
              (X * (Z * Y - Y * Z)).trace) • 1 := by
          rw [sub_add_sub_comm, ← smul_add, ← add_smul]
        rw [hcomb, htr1, zero_smul, smul_zero, sub_zero]
        noncomm_ring
      · simp only [slBracket, sub_mul, mul_sub, Matrix.trace_sub]
        have h1 : (X * Y * Z).trace = (Y * (Z * X)).trace := by
          rw [Matrix.mul_assoc, Matrix.trace_mul_comm X (Y * Z), Matrix.mul_assoc]
        have h2 : (Y * X * Z).trace = (Y * (X * Z)).trace := by
          rw [Matrix.mul_assoc]
        rw [h1, h2]
        ring
      · intro hY hZ
        simp only [isTraceless] at hY hZ
        simp only [slJordan, sub_mul, add_mul, mul_sub, mul_add, Matrix.trace_sub,
          Matrix.trace_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, one_mul, mul_one,
          smul_eq_mul, hY, hZ, mul_zero, sub_zero]
        have h1 : (X * Y * Z).trace = (Y * (Z * X)).trace := by
          rw [Matrix.mul_assoc, Matrix.trace_mul_comm X (Y * Z), Matrix.mul_assoc]
        have h2 : (Y * X * Z).trace = (Y * (X * Z)).trace := by
          rw [Matrix.mul_assoc]
        rw [h1, h2]
        ring
    · -- Nonzero slBracket for every n ≥ 2
      let i0 : Fin n := ⟨0, by omega⟩
      let i1 : Fin n := ⟨1, by omega⟩
      have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
      refine ⟨Matrix.single i0 i1 1, Matrix.single i1 i0 1, ?_, ?_, ?_⟩
      · simp [isTraceless, Matrix.trace, h01]
      · simp [isTraceless, Matrix.trace, h01.symm]
      · intro h0
        have h00 := congr_fun (congr_fun h0 i0) i0
        simp [slBracket, h01.symm] at h00
    · exact slJordan_two_eq_zero
    · -- Nonzero slJordan for every n ≥ 3
      intro hn3
      let i0 : Fin n := ⟨0, by omega⟩
      let i1 : Fin n := ⟨1, by omega⟩
      let i2 : Fin n := ⟨2, by omega⟩
      have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
      have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
      have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
      let H : Matrix (Fin n) (Fin n) K := Matrix.single i0 i0 1 - Matrix.single i1 i1 1
      refine ⟨H, ?_, ?_⟩
      · simp [H, isTraceless, Matrix.trace, Matrix.single_apply]
      · intro h0
        have h22 := congr_fun (congr_fun h0 i2) i2
        have hHH : H * H = Matrix.single i0 i0 1 + Matrix.single i1 i1 1 := by
          have hm1 : Matrix.single i0 i0 (1 : K) * Matrix.single i1 i1 1 = 0 :=
            Matrix.single_mul_single_of_ne _ _ _ _ h01 _
          have hm2 : Matrix.single i1 i1 (1 : K) * Matrix.single i0 i0 1 = 0 :=
            Matrix.single_mul_single_of_ne _ _ _ _ h01.symm _
          simp only [H, sub_mul, mul_sub, Matrix.single_mul_single_same, hm1, hm2,
            mul_one, sub_zero, zero_sub, sub_neg_eq_add]
        have htrHH : (H * H).trace = 2 := by
          rw [hHH, Matrix.trace_add]
          simp [Matrix.trace, one_add_one_eq_two]
        rw [slJordan, htrHH, hHH] at h22
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply, Matrix.zero_apply, Matrix.single_apply, smul_eq_mul, ↓reduceIte,
          h02, h12, and_self, add_zero, zero_sub, neg_eq_zero] at h22
        have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have h4 : (2 / (n : K)) * (2 * 1) ≠ 0 := by
          apply mul_ne_zero
          · exact div_ne_zero two_ne_zero hn0
          · simp
        exact h4 h22
