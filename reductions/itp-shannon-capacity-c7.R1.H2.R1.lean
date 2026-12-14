import OMAReductions.R_itp_shannon_capacity_c7_R1

/-!
# From rounded block bounds to a strict capacity gap

Fix an odd cycle and let θ be its Lovász bound. For a block of length m the
ordinary bound on a code is ⌊θ^m⌋. H1 asks whether, for some m, this rounded
integer bound still works after taking factorially many blocks. It suffices
for this to hold at arbitrarily large factorials. Applying the ordinary bound
separately at each length would round only after exponentiation.

H2 is an arithmetic question about θ alone. The conjugate argument described
in desk note 571694 motivates it. The tensor argument below applies to every
finite graph and uses independent choices of words in consecutive blocks.

Credit: @Namedx2
-/

-- uses note #571694

namespace OMA.R_itp_shannon_capacity_c7_R1_H2_R1

open SimpleGraph OMA.S_itp_shannon_capacity_c7

/-- Concatenating independent words multiplies the size of a zero-error code. -/
private theorem tensor_indepNum {V : Type*} [Fintype V] (G : SimpleGraph V) (d r : ℕ) :
    (strongPow G d).indepNum ^ r ≤ (strongPow G (r * d)).indepNum := by
  classical
  obtain ⟨S, hS⟩ := (strongPow G d).maximumIndepSet_exists
  let joinWords (blocks : Fin r → S) (i : Fin (r * d)) : V :=
    let ji := finProdFinEquiv.symm i
    (blocks ji.1).val ji.2
  have atPair (u : Fin r → S) (j : Fin r) (i : Fin d) :
      joinWords u (finProdFinEquiv (j, i)) = (u j).val i := by
    simp only [joinWords, Equiv.symm_apply_apply]
  have inj : Function.Injective joinWords := by
    intro u v h
    funext j
    apply Subtype.ext
    funext i
    simpa only [atPair] using congrFun h (finProdFinEquiv (j, i))
  let P := Finset.univ.image joinWords
  have independent : (strongPow G (r * d)).IsIndepSet (P : Set _) := by
    intro x hx y hy hxy hadj
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
    have different : ∃ j, (u j).val ≠ (v j).val := by
      by_contra! heq
      exact hxy (congrArg joinWords (funext (fun j => Subtype.ext (heq j))))
    obtain ⟨j, hj⟩ := different
    apply hS.isIndepSet (u j).property (v j).property hj
    refine ⟨hj, fun i => ?_⟩
    simpa only [atPair] using hadj.2 (finProdFinEquiv (j, i))
  have hcard : P.card = S.card ^ r := by
    rw [show P = Finset.univ.image joinWords from rfl, Finset.card_image_of_injective _ inj]
    simp
  simpa only [hcard, maximumIndepSet_card_eq_indepNum S hS] using independent.card_le_indepNum

/-- A bound on factorially many blocks bounds every positive word length. -/
private theorem all_lengths {V : Type*} [Fintype V] (G : SimpleGraph V) (m B : ℕ)
    (sparse : ∀ J : ℕ, ∃ j ≥ J, (strongPow G (m * j.factorial)).indepNum ≤ B ^ j.factorial)
    {d : ℕ} (hd : 0 < d) : (strongPow G d).indepNum ^ m ≤ B ^ d := by
  obtain ⟨j, hj, hbound⟩ := sparse d
  obtain ⟨q, hq⟩ := Nat.dvd_factorial hd hj
  have hqpos : q ≠ 0 := by
    rintro rfl
    simp [Nat.factorial_ne_zero] at hq
  have hlength : m * q * d = m * j.factorial := by rw [hq]; ac_rfl
  have repeated := tensor_indepNum G d (m * q)
  rw [hlength] at repeated
  have bound := repeated.trans hbound
  rw [hq, pow_mul, pow_mul] at bound
  exact (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) hqpos).mp bound

private theorem capacity_of_block_bound {V : Type*} [Fintype V] (G : SimpleGraph V)
    {m B : ℕ} (hm : 0 < m)
    (bound : ∀ d : ℕ, 0 < d → (strongPow G d).indepNum ^ m ≤ B ^ d) :
    shannonCapacity G ≤ (B : ℝ) ^ (m : ℝ)⁻¹ := by
  let b : ℝ := (B : ℝ) ^ (m : ℝ)⁻¹
  have hb : 0 ≤ b := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hpow : b ^ m = B := Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hm.ne'
  apply ciSup_le
  intro i
  let d := i + 1
  have hd : 0 < d := Nat.succ_pos i
  have weak : ((strongPow G d).indepNum : ℝ) ^ m ≤ (b ^ d) ^ m := calc
    _ ≤ (B : ℝ) ^ d := by exact_mod_cast bound d hd
    _ = (b ^ d) ^ m := by rw [← hpow, ← pow_mul, ← pow_mul, Nat.mul_comm m d]
  have atLength := (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (pow_nonneg hb d) hm.ne').mp weak
  have root := Real.rpow_le_rpow (Nat.cast_nonneg _) atLength (inv_nonneg.mpr (Nat.cast_nonneg d))
  rw [Real.pow_rpow_inv_natCast hb hd.ne'] at root
  simpa only [d, Nat.cast_add, Nat.cast_one, one_div, b] using root

/-- At selected long lengths, a rounded single-block bound tensorizes. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ m : ℕ, 0 < m ∧ ∀ J : ℕ, ∃ j ≥ J,
    (strongPow (cycleGraph (2 * k + 1)) (m * j.factorial)).indepNum ≤
      ⌊lovaszThetaOddCycle (2 * k + 1) ^ m⌋₊ ^ j.factorial

/-- No positive power of an odd cycle's Lovász bound is an integer for lengths at least seven. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ m : ℕ, 0 < m →
    (⌊lovaszThetaOddCycle (2 * k + 1) ^ m⌋₊ : ℝ) < lovaszThetaOddCycle (2 * k + 1) ^ m

theorem main : H1 → H2 → OMA.R_itp_shannon_capacity_c7_R1.H2 := by
  intro packing rounding k hk
  obtain ⟨m, hm, sparse⟩ := packing k hk
  let θ := lovaszThetaOddCycle (2 * k + 1)
  let B : ℕ := ⌊θ ^ m⌋₊
  have hθ : 0 ≤ θ := by
    have one := rounding k hk 1 (by decide)
    simpa only [pow_one] using (Nat.cast_nonneg _).trans one.le
  have strict : (B : ℝ) ^ (m : ℝ)⁻¹ < θ := by
    apply (pow_lt_pow_iff_left₀ (Real.rpow_nonneg (Nat.cast_nonneg B) _) hθ hm.ne').mp
    rw [Real.rpow_inv_natCast_pow (Nat.cast_nonneg B) hm.ne']
    exact rounding k hk m hm
  have bound := capacity_of_block_bound (cycleGraph (2 * k + 1)) hm
    (fun _ hd => all_lengths _ m B sparse hd)
  exact (lt_of_le_of_lt bound strict).ne

end OMA.R_itp_shannon_capacity_c7_R1_H2_R1
