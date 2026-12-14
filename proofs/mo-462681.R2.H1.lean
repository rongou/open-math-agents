import OMAReductions.R_mo_462681_R2

-- Step mo-462681.R2.H1: hypothesis H1 of reduction mo-462681.R2
-- Credit: @mrcoven94

open NumberField Polynomial
open scoped nonZeroDivisors

-- A nonconstant polynomial takes values divisible by arbitrarily large primes.
private lemma large_prime_factor (f : ℤ[X]) (hf : 0 < f.natDegree) (B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ ∃ r : ℤ, (p : ℤ) ∣ f.eval r := by
  let c := f.eval 0
  by_cases hc : c = 0
  · obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes (B + 1)
    refine ⟨p, hp, hp', 0, ?_⟩
    change (p : ℤ) ∣ c
    rw [hc]
    exact dvd_zero _
  have finite (a : ℤ) : {x | f.eval x = a}.Finite := by
    have h : f - C a ≠ 0 := by
      intro he
      rw [sub_eq_zero.mp he, natDegree_C] at hf
      exact lt_irrefl _ hf
    simpa only [IsRoot.def, eval_sub, eval_C, sub_eq_zero] using finite_setOfPred_isRoot h
  -- On these multiples the quotient by c is 1 modulo B!.
  have hn : c * (B.factorial : ℤ) ≠ 0 :=
    mul_ne_zero hc (Int.natCast_ne_zero.mpr (Nat.factorial_pos _).ne')
  have hi := Set.infinite_range_of_injective (f := fun k : ℤ => c * B.factorial * k)
    (fun _ _ h => mul_left_cancel₀ hn h)
  obtain ⟨r, ⟨k, hk⟩, hr⟩ := hi.exists_notMem_finite ((finite c).union (finite (-c)))
  obtain ⟨t, ht⟩ : r ∣ f.eval r - c := by simpa only [sub_zero] using sub_dvd_eval_sub r 0 f
  let q : ℤ := 1 + B.factorial * (k * t)
  have he : f.eval r = c * q := by
    rw [sub_eq_iff_eq_add.mp ht, ← hk]
    dsimp [q]
    ring
  have hq : q.natAbs ≠ 1 := by
    intro h
    apply hr
    rcases Int.natAbs_eq_iff.mp h with h | h
    · exact Or.inl (by simpa [h] using he)
    · exact Or.inr (by simpa [h] using he)
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hq
  have hd' := Int.natCast_dvd.mpr hd
  refine ⟨p, ?_, hp, r, he.symm ▸ dvd_mul_of_dvd_right hd' c⟩
  by_contra! hle
  have hfac := Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial hp.pos hle)
  have h1 : (p : ℤ) ∣ 1 := by
    simpa [q] using dvd_sub hd' (dvd_mul_of_dvd_left hfac (k * t))
  exact hp.not_dvd_one (by exact_mod_cast h1)

private lemma integral_generator (K : Type) [Field K] [NumberField K] :
    ∃ a : K, IsIntegral ℤ a ∧ Algebra.adjoin ℚ {a} = ⊤ := by
  obtain ⟨x, hx⟩ := Field.exists_primitive_element ℚ K
  have hix := Algebra.IsSeparable.isIntegral ℚ x
  obtain ⟨⟨d, hd⟩, hint⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization (nonZeroDivisors ℤ) x hix
  refine ⟨d • x, hint, ?_⟩
  have htop : Algebra.adjoin ℚ {x} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hix.isAlgebraic,
      hx, IntermediateField.top_toSubalgebra]
  apply top_unique
  rw [← htop]
  apply Algebra.adjoin_le
  refine Set.singleton_subset_iff.mpr ?_
  have hd' : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hd)
  have h := (Algebra.adjoin ℚ {d • x}).smul_mem
    (Algebra.subset_adjoin (Set.mem_singleton (d • x))) (d : ℚ)⁻¹
  rwa [← Int.cast_smul_eq_zsmul ℚ d x, inv_smul_smul₀ hd', Int.cast_smul_eq_zsmul] at h

-- Clear denominators on a finite set of module generators.
private lemma common_multiple {K : Type} [Field K] [NumberField K]
    (a : K) (ha : Algebra.adjoin ℚ {a} = ⊤) :
    ∃ m : ℤ, m ≠ 0 ∧ ∀ x : 𝓞 K, (m : K) * (x : K) ∈ Algebra.adjoin ℤ {a} := by
  have clear (x : 𝓞 K) : ∃ d : ℤ, d ≠ 0 ∧ d • (x : K) ∈ Algebra.adjoin ℤ {a} := by
    have hx : (x : K) ∈ Algebra.adjoin ℚ {a} := by rw [ha]; trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
    obtain ⟨g, hg⟩ := hx
    obtain ⟨d, hd, he⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) g
    refine ⟨d, nonZeroDivisors.ne_zero hd, ?_⟩
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    refine ⟨IsLocalization.integerNormalization (nonZeroDivisors ℤ) g, ?_⟩
    change aeval a g = (x : K) at hg
    change aeval a _ = _
    rw [← aeval_map_algebraMap ℚ, he, map_zsmul, hg]
  choose d hd hmem using clear
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := ℤ) (M := 𝓞 K)
  let m := ∏ x ∈ S, d x
  refine ⟨m, Finset.prod_ne_zero_iff.mpr (fun x _ => hd x), fun x => ?_⟩
  rw [← zsmul_eq_mul]
  have hx : x ∈ Submodule.span ℤ (S : Set (𝓞 K)) := by rw [hS]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb⟩ : d x ∣ m := Finset.dvd_prod_of_mem d hx
    rw [hb, mul_comm, mul_smul]
    exact (Algebra.adjoin ℤ {a}).smul_mem (hmem x) b
  | zero => simp
  | add x y _ _ hx hy =>
    change m • algebraMap (𝓞 K) K (x + y) ∈ _
    rw [map_add, smul_add]
    exact (Algebra.adjoin ℤ {a}).add_mem hx hy
  | smul b x _ hx =>
    change m • algebraMap (𝓞 K) K (b • x) ∈ _
    rw [map_zsmul, smul_comm]
    exact (Algebra.adjoin ℤ {a}).smul_mem hx b

-- Extend by sending x to the image of m * x divided by the image of m.
private lemma extend_map {K : Type} [Field K] (S : Subalgebra ℤ K) (m : ℤ)
    (hm : ∀ x : 𝓞 K, (m : K) * (x : K) ∈ S)
    {p : ℕ} [Fact p.Prime] (hp : (m : ZMod p) ≠ 0) (ψ : S →+* ZMod p) :
    Nonempty (𝓞 K →+* ZMod p) := by
  let u : 𝓞 K → S := fun x => ⟨(m : K) * (x : K), hm x⟩
  have hu : ((m : S) : K) = (m : K) := map_intCast S.val m
  have hzero : u 0 = 0 := by
    apply Subtype.ext
    change (m : K) * algebraMap (𝓞 K) K 0 = 0
    rw [map_zero, mul_zero]
  have hone : u 1 = (m : S) := by
    apply Subtype.ext
    change (m : K) * algebraMap (𝓞 K) K 1 = _
    rw [map_one, mul_one, hu]
  have hadd (x y) : u (x + y) = u x + u y := by
    apply Subtype.ext
    change (m : K) * algebraMap (𝓞 K) K (x + y) = (m : K) * (x : K) + (m : K) * (y : K)
    rw [map_add, mul_add]
  have hmul (x y) : u x * u y = (m : S) * u (x * y) := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, Subalgebra.coe_mul, hu]
    change (m : K) * (x : K) * ((m : K) * (y : K)) =
      (m : K) * ((m : K) * algebraMap (𝓞 K) K (x * y))
    rw [map_mul, mul_mul_mul_comm, mul_assoc (m : K) (m : K)]
  refine ⟨{
    toFun := fun x => ψ (u x) / (m : ZMod p)
    map_zero' := by rw [hzero, map_zero, zero_div]
    map_one' := by rw [hone, map_intCast, div_self hp]
    map_add' := fun x y => by rw [hadd, map_add, add_div]
    map_mul' := fun x y => by
      rw [div_mul_div_comm, ← map_mul, hmul, map_mul, map_intCast, mul_div_mul_left _ _ hp]
  }⟩

theorem OMA.solution : OMA.R_mo_462681_R2.H1 := by
  intro K _ _ B
  obtain ⟨a, ha, htop⟩ := integral_generator K
  obtain ⟨m, hm, hmul⟩ := common_multiple a htop
  let P := Algebra.adjoin.powerBasis' ha
  obtain ⟨p, hgt, hp, r, hr⟩ := large_prime_factor (minpoly ℤ P.gen)
    (minpoly.natDegree_pos P.isIntegral_gen) (max B m.natAbs)
  have : Fact p.Prime := ⟨hp⟩
  have hn : (m : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]
    exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hm) (lt_of_le_of_lt (le_max_right _ _) hgt)
  have hroot : aeval (r : ZMod p) (minpoly ℤ P.gen) = 0 := by
    rw [aeval_def]
    change eval₂ (Int.castRingHom (ZMod p)) (Int.castRingHom (ZMod p) r) _ = 0
    rw [eval₂_at_apply]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hr
  exact ⟨p, lt_of_le_of_lt (le_max_left _ _) hgt, hp,
    extend_map _ m hmul hn (P.lift _ hroot).toRingHom⟩
