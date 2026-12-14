import OMAReductions.R_ERH_extended_riemann_hypothesis_R2

/-!
# Abelian cases of the extended Riemann hypothesis

Credit: @deepqntm. Every quadratic field has a nontrivial primitive quadratic character whose
L-function, together with Riemann zeta, accounts for its Dedekind zeros in the positive
half-plane away from 1.

The prime-ideal Euler product, the rational-field ideal count and the finite root-product
identity are adapted from the merged results credited below.
-/

/- Prime-ideal Euler product, adapted from the merged proof of
`Erdos436.erdos_436.variants.ge_four.R1.H2` in this repository. The original authors
credit Chris Birkbeck, Riccardo Brasca and the contributors to chebotarev-density
(commit a00054a0e6bbc394b0e81de750db0cd2efc8bd88) and flt-regular-bernoulli,
under Apache-2.0. We retain the convergence statement before passing to the product. -/
open Finset Ideal

noncomputable section

open NumberField
open scoped Topology nonZeroDivisors

namespace Chebotarev

section NumberFieldEulerProduct

variable (L : Type*) [Field L] [NumberField L]

abbrev z2 : Type _ := {I : Ideal (𝓞 L) // I ≠ ⊥}

noncomputable def z3 (n : ℕ) : ℕ :=
  Nat.card {I : z2 L // absNorm I.1 = n}

lemma z25 : z3 L 0 = 0 := by
  unfold z3
  rw [Nat.card_eq_zero]
  exact Or.inl ⟨fun ⟨⟨I, hI⟩, hnorm⟩ ↦ hI (absNorm_eq_zero_iff.mp hnorm)⟩

lemma z21 {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta L s =
      ∑' n : ℕ, (z3 L n : ℂ) * (n : ℂ) ^ (-s) := by
  unfold NumberField.dedekindZeta LSeries
  refine tsum_congr fun n ↦ ?_
  unfold LSeries.term
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
    simp [z25, Complex.zero_cpow (neg_ne_zero.mpr hs0)]
  · simp only [hn.ne', ↓reduceIte]
    rw [Complex.cpow_neg, div_eq_mul_inv]
    congr 1
    unfold z3
    have hequiv : {I : Ideal (𝓞 L) // absNorm I = n} ≃
        {I : z2 L // absNorm I.1 = n} := by
      refine {
        toFun := fun ⟨I, hI⟩ ↦ ⟨⟨I, ?_⟩, hI⟩
        invFun := fun ⟨⟨I, _⟩, hI⟩ ↦ ⟨I, hI⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
      intro h
      rw [h, absNorm_bot] at hI
      lia
    exact_mod_cast Nat.card_congr hequiv

lemma sum_idealNormMultiplicity_isBigO :
    (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (z3 L k : ℝ))
      =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ)) := by
  classical
  have h_finite : ∀ (b : ℕ), {I : z2 L | absNorm I.1 = b}.Finite := fun b ↦
    Set.Finite.preimage (f := fun I : z2 L ↦ I.1) (fun _ _ _ _ ↦ Subtype.ext)
      (finite_setOfPred_absNorm_eq (S := 𝓞 L) b)
  have h_sum_card : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, z3 L k =
      Nat.card {I : z2 L // absNorm I.1 ≤ n} := fun n ↦ by
    have key := card_preimage_eq_sum_card_image_eq (f := fun I : z2 L ↦
      absNorm I.1) (s := Finset.Icc 1 n) (fun b _ ↦ h_finite b)
    rw [show ((fun I : z2 L ↦ absNorm I.1) ⁻¹' ↑(Finset.Icc 1 n)) =
        {I : z2 L | absNorm I.1 ≤ n} by
      ext ⟨I, hI⟩
      simp only [Set.mem_preimage, Finset.coe_Icc, Set.mem_Icc, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.2, fun h ↦
        ⟨Nat.one_le_iff_ne_zero.mpr (mt absNorm_eq_zero_iff.mp hI), h⟩⟩] at key
    exact key.symm
  have h_card_bridge : ∀ n : ℕ,
      Nat.card {I : z2 L // absNorm I.1 ≤ n} =
      Nat.card {I : (Ideal (𝓞 L))⁰ // ((absNorm I.1 : ℕ) : ℝ) ≤ (n : ℝ)} :=
    fun n ↦ Nat.card_congr
      { toFun := fun ⟨⟨I, hI⟩, hn⟩ ↦
          ⟨⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩, by exact_mod_cast hn⟩
        invFun := fun ⟨⟨I, hI⟩, hn⟩ ↦
          ⟨⟨I, mem_nonZeroDivisors_iff_ne_zero.mp hI⟩, by exact_mod_cast hn⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  refine Asymptotics.isBigO_atTop_natCast_rpow_of_tendsto_div_rpow
    (((NumberField.Ideal.tendsto_norm_le_div_atTop₀ L).comp
      tendsto_natCast_atTop_atTop).congr' ?_)
  filter_upwards with n
  simp only [Function.comp_apply, Real.rpow_one]
  rw [← Nat.cast_sum, h_sum_card n, h_card_bridge n]
  push_cast
  rfl

lemma z18 {s : ℂ} (hs : 1 < s.re) :
    Summable fun n : ℕ ↦ ‖(z3 L n : ℂ) * (n : ℂ) ^ (-s)‖ := by
  classical
  have h_lss : LSeriesSummable (fun n : ℕ ↦ ((z3 L n : ℝ) : ℂ)) s :=
    LSeriesSummable_of_sum_norm_bigO_and_nonneg
      (f := fun n ↦ (z3 L n : ℝ))
      (sum_idealNormMultiplicity_isBigO L) (fun _ ↦ Nat.cast_nonneg _) zero_le_one
      (by exact_mod_cast hs)
  have h_term_eq : LSeries.term (fun n : ℕ ↦ ((z3 L n : ℝ) : ℂ)) s =
      fun n ↦ (z3 L n : ℂ) * (n : ℂ) ^ (-s) := by
    funext n
    simp only [LSeries.term]
    split_ifs with hn
    · subst hn
      simp [z25]
    · simp [Complex.cpow_neg, div_eq_mul_inv]
  exact (h_term_eq ▸ h_lss :
    Summable fun n ↦ (z3 L n : ℂ) * (n : ℂ) ^ (-s)).norm

private noncomputable def z11 {ι : Type*} [DecidableEq ι] (a : ι) (s : Finset ι)
    (ha : a ∉ s) : ({i // i ∈ insert a s} → ℕ) ≃ ℕ × ({i // i ∈ s} → ℕ) :=
  ((subtypeInsertEquivOption ha).arrowCongr (Equiv.refl ℕ)).trans Equiv.piOptionEquivProd

@[simp] private lemma insertPiEquiv_fst {ι : Type*} [DecidableEq ι] (a : ι) (s : Finset ι)
    (ha : a ∉ s) (e : {i // i ∈ insert a s} → ℕ) :
    (z11 a s ha e).1 = e ⟨a, Finset.mem_insert_self a s⟩ := rfl

@[simp] private lemma insertPiEquiv_snd {ι : Type*} [DecidableEq ι] (a : ι) (s : Finset ι)
    (ha : a ∉ s) (e : {i // i ∈ insert a s} → ℕ) (i : {i // i ∈ s}) :
    (z11 a s ha e).2 i = e ⟨i.1, Finset.mem_insert_of_mem i.2⟩ := rfl

private lemma prodInsertAttach {ι : Type*} [DecidableEq ι] (g : ι → ℂ) (a : ι) (s : Finset ι)
    (ha : a ∉ s) (e : {i // i ∈ insert a s} → ℕ) :
    ∏ i ∈ (insert a s).attach, g i.1 ^ e i =
      g a ^ (z11 a s ha e).1 *
        ∏ i ∈ s.attach, g i.1 ^ (z11 a s ha e).2 i := by
  rw [insertPiEquiv_fst]
  conv_rhs => rw [show (∏ i ∈ s.attach, g i.1 ^ (z11 a s ha e).2 i)
    = ∏ i ∈ s.attach, g i.1 ^ e ⟨i.1, Finset.mem_insert_of_mem i.2⟩ from
    prod_congr rfl fun i _ ↦ by rw [insertPiEquiv_snd]]
  rw [attach_insert, prod_insert, prod_image]
  · exact fun x _ y _ h ↦ Subtype.ext (Subtype.mk.inj h)
  · simpa only [Finset.mem_image, mem_attach, Subtype.mk.injEq, true_and,
      Subtype.exists, exists_prop, exists_eq_right] using ha

private lemma z22 {ι : Type*} (g : ι → ℂ)
    (hg : ∀ i, ‖g i‖ < 1) (s : Finset ι) :
    (Summable fun e : {i // i ∈ s} → ℕ ↦ ‖∏ i ∈ s.attach, g i.1 ^ e i‖) ∧
      HasSum (fun e : {i // i ∈ s} → ℕ ↦ ∏ i ∈ s.attach, g i.1 ^ e i)
        (∏ i ∈ s, (1 - g i)⁻¹) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty]
    refine ⟨?_, ?_⟩
    · have h1 : (fun e : {i // i ∈ (∅ : Finset ι)} → ℕ ↦ ‖∏ i ∈ attach ∅, g i.1 ^ e i‖)
          = fun _ ↦ (1 : ℝ) := by
        funext e
        simp [attach_empty]
      rw [h1]
      exact (hasSum_unique (fun _ : {i // i ∈ (∅ : Finset ι)} → ℕ ↦ (1 : ℝ))).summable
    · have h1 : (fun e : {i // i ∈ (∅ : Finset ι)} → ℕ ↦ ∏ i ∈ attach ∅, g i.1 ^ e i)
          = fun _ ↦ (1 : ℂ) := by
        funext e
        simp [attach_empty]
      rw [h1]
      exact hasSum_unique (fun _ : {i // i ∈ (∅ : Finset ι)} → ℕ ↦ (1 : ℂ))
  | insert a s ha ih =>
    obtain ⟨ihsum, ihhas⟩ := ih
    rw [prod_insert ha]
    have hgeo : HasSum (fun n : ℕ ↦ g a ^ n) (1 - g a)⁻¹ :=
      hasSum_geometric_of_norm_lt_one (hg a)
    have hgeosum : Summable (fun n : ℕ ↦ ‖g a ^ n‖) := by
      simp_rw [norm_pow]
      exact summable_geometric_of_lt_one (norm_nonneg _) (hg a)
    have hprodsum : Summable (fun x : ℕ × ({i // i ∈ s} → ℕ) ↦
        g a ^ x.1 * ∏ i ∈ s.attach, g i.1 ^ x.2 i) :=
      summable_mul_of_summable_norm (f := fun n : ℕ ↦ g a ^ n)
        (g := fun e : {i // i ∈ s} → ℕ ↦ ∏ i ∈ s.attach, g i.1 ^ e i) hgeosum ihsum
    have hHsum : Summable (fun x : ℕ × ({i // i ∈ s} → ℕ) ↦
        ‖g a ^ x.1 * ∏ i ∈ s.attach, g i.1 ^ x.2 i‖) :=
      Summable.mul_norm (f := fun n : ℕ ↦ g a ^ n)
        (g := fun e : {i // i ∈ s} → ℕ ↦ ∏ i ∈ s.attach, g i.1 ^ e i) hgeosum ihsum
    have hHhas : HasSum (fun x : ℕ × ({i // i ∈ s} → ℕ) ↦
        g a ^ x.1 * ∏ i ∈ s.attach, g i.1 ^ x.2 i) ((1 - g a)⁻¹ * ∏ i ∈ s, (1 - g i)⁻¹) :=
      HasSum.mul (f := fun n : ℕ ↦ g a ^ n)
        (g := fun e : {i // i ∈ s} → ℕ ↦ ∏ i ∈ s.attach, g i.1 ^ e i) hgeo ihhas hprodsum
    refine ⟨?_, ?_⟩
    · have heq : (fun e : {i // i ∈ insert a s} → ℕ ↦ ‖∏ i ∈ (insert a s).attach, g i.1 ^ e i‖)
          = (fun x : ℕ × ({i // i ∈ s} → ℕ) ↦
              ‖g a ^ x.1 * ∏ i ∈ s.attach, g i.1 ^ x.2 i‖) ∘ z11 a s ha := by
        funext e
        rw [Function.comp_apply, prodInsertAttach g a s ha e]
      rw [heq]
      exact (z11 a s ha).summable_iff.mpr hHsum
    · have heq : (fun e : {i // i ∈ insert a s} → ℕ ↦ ∏ i ∈ (insert a s).attach, g i.1 ^ e i)
          = (fun x : ℕ × ({i // i ∈ s} → ℕ) ↦
              g a ^ x.1 * ∏ i ∈ s.attach, g i.1 ^ x.2 i) ∘ z11 a s ha := by
        funext e
        rw [Function.comp_apply, prodInsertAttach g a s ha e]
      rw [heq]
      exact (z11 a s ha).hasSum_iff.mpr hHhas

private lemma prod_natCast_cpow {ι : Type*} (S : Finset ι) (m : ι → ℕ) (z : ℂ) :
    (∏ i ∈ S, (m i : ℂ) ^ z) = ((∏ i ∈ S, m i : ℕ) : ℂ) ^ z := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, ih, Nat.cast_mul,
      Complex.natCast_mul_natCast_cpow]

lemma norm_absNorm_cpow_neg_lt_one {s : ℂ} (hs : 1 < s.re)
    (𝔭 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) :
    ‖(absNorm 𝔭.1 : ℂ) ^ (-s)‖ < 1 := by
  have hne0 : absNorm 𝔭.1 ≠ 0 := fun h ↦ 𝔭.2.2 (absNorm_eq_zero_iff.mp h)
  have hne1 : absNorm 𝔭.1 ≠ 1 := fun h ↦ 𝔭.2.1.ne_top (absNorm_eq_one_iff.mp h)
  have h2 : 2 ≤ absNorm 𝔭.1 := by lia
  rw [Complex.norm_natCast_cpow_of_pos (by lia), Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast h2.trans_lt' one_lt_two) (by linarith)

theorem absNorm_prod_pow_of_primeIdeal
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (e : S → ℕ) :
    absNorm (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭) =
      ∏ 𝔭 ∈ S.attach, absNorm 𝔭.1.1 ^ e 𝔭 := by
  rw [map_prod]
  exact prod_congr rfl fun 𝔭 _ ↦ map_pow absNorm 𝔭.1.1 (e 𝔭)

theorem z20 {s : ℂ}
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (e : S → ℕ) :
    (∏ 𝔭 ∈ S.attach, (absNorm 𝔭.1.1 : ℂ) ^ (-(e 𝔭 : ℂ) * s)) =
      (absNorm (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭) : ℂ) ^ (-s) := by
  have hinner : ∀ 𝔭 ∈ S.attach,
      (absNorm 𝔭.1.1 : ℂ) ^ (-(e 𝔭 : ℂ) * s) =
        ((absNorm 𝔭.1.1 ^ e 𝔭 : ℕ) : ℂ) ^ (-s) := fun 𝔭 _ ↦ by
    rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul]
    ring_nf
  rw [prod_congr rfl hinner, prod_natCast_cpow, absNorm_prod_pow_of_primeIdeal]

private instance instFiniteAbsNormFiber (n : ℕ) :
    Finite {I : z2 L // absNorm I.1 = n} :=
  Set.Finite.to_subtype <| Set.Finite.of_finite_image (f := fun I : z2 L ↦ I.1)
    ((finite_setOfPred_absNorm_eq (S := 𝓞 L) n).subset (by rintro _ ⟨⟨I, _⟩, rfl, rfl⟩; rfl))
    (fun _ _ _ _ ↦ Subtype.ext)

private lemma tsum_absNormFiber {M : Type*} [AddCommGroup M] [TopologicalSpace M] [T2Space M]
    [IsTopologicalAddGroup M] (n : ℕ) (g : ℕ → M) :
    (∑' y : {I : z2 L // absNorm I.1 = n}, g (absNorm y.1.1))
      = z3 L n • g n :=
  (tsum_congr fun y : {I : z2 L // absNorm I.1 = n} ↦ by rw [y.2]).trans
    (tsum_const (g n))

theorem z17 {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun I : z2 L ↦ (absNorm I.1 : ℂ) ^ (-s))
      (NumberField.dedekindZeta L s) := by
  classical
  set e := Equiv.sigmaFiberEquiv (fun I : z2 L ↦ absNorm I.1)
  have hval : ∀ n : ℕ, (∑' y : {I : z2 L // absNorm I.1 = n},
      (absNorm (y.1).1 : ℂ) ^ (-s)) = (z3 L n : ℂ) * (n : ℂ) ^ (-s) :=
    fun n ↦ by rw [tsum_absNormFiber L n fun k ↦ (k : ℂ) ^ (-s), nsmul_eq_mul]
  have hnorm : ∀ n : ℕ, (∑' y : {I : z2 L // absNorm I.1 = n},
      ‖(absNorm (y.1).1 : ℂ) ^ (-s)‖) = ‖(z3 L n : ℂ) * (n : ℂ) ^ (-s)‖ :=
    fun n ↦ by
      rw [tsum_absNormFiber L n fun k ↦ ‖(k : ℂ) ^ (-s)‖, nsmul_eq_mul, norm_mul,
        Complex.norm_natCast]
  have hsummable : Summable fun I : z2 L ↦ ‖(absNorm I.1 : ℂ) ^ (-s)‖ := by
    rw [← e.summable_iff]
    refine (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨fun _ ↦ Summable.of_finite, ?_⟩
    exact (z18 L hs).congr fun n ↦ (hnorm n).symm
  have hsummable_sigma : Summable fun p : Σ n, {I : z2 L // absNorm I.1 = n} ↦
      (absNorm (e p).1 : ℂ) ^ (-s) :=
    (e.summable_iff (f := fun I : z2 L ↦ (absNorm I.1 : ℂ) ^ (-s))).mpr
      hsummable.of_norm
  have hval_sum : (∑' I : z2 L, (absNorm I.1 : ℂ) ^ (-s))
      = NumberField.dedekindZeta L s := by
    rw [z21 L hs,
      ← e.tsum_eq (fun I ↦ (absNorm I.1 : ℂ) ^ (-s)), hsummable_sigma.tsum_sigma]
    exact tsum_congr hval
  exact hval_sum ▸ hsummable.of_norm.hasSum

open UniqueFactorizationMonoid in

private theorem factorization_primePow_apply
    (𝔭 𝔮 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (n : ℕ) :
    factorization (𝔭.1 ^ n) 𝔮.1 = if 𝔮 = 𝔭 then n else 0 := by
  rw [factorization_pow, Finsupp.smul_apply, smul_eq_mul, factorization_eq_count,
    normalizedFactors_irreducible (prime_of_isPrime 𝔭.2.2 𝔭.2.1).irreducible,
    normalize_eq, Multiset.count_singleton]
  split_ifs <;> simp_all [Subtype.ext_iff]

open UniqueFactorizationMonoid in

private theorem factorization_prod_primePow_apply
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})
    (e : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} → ℕ)
    (𝔮 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) :
    factorization (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭.1) 𝔮.1 =
      ∑ 𝔭 ∈ S.attach, factorization (𝔭.1.1 ^ e 𝔭.1) 𝔮.1 := by
  classical
  induction S using Finset.induction with
  | empty => rw [attach_empty, Finset.prod_empty, sum_empty, factorization_one,
      Finsupp.coe_zero, Pi.zero_apply]
  | insert a s ha ih =>
    rw [attach_insert, prod_insert, sum_insert,
      factorization_mul (pow_ne_zero _ a.2.2)
        (prod_ne_zero_iff.mpr (fun 𝔭 _ ↦ pow_ne_zero _ 𝔭.1.2.2)), Finsupp.add_apply,
      prod_image (fun x _ y _ h ↦ Subtype.ext (by simpa using h)),
      sum_image (fun x _ y _ h ↦ Subtype.ext (by simpa using h)), ih] <;>
    · rw [Finset.mem_image]
      rintro ⟨x, -, hx⟩
      exact ha ((Subtype.mk.inj hx) ▸ x.2)

open UniqueFactorizationMonoid in

private theorem factorization_prod_primePow_eq
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})
    (e : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} → ℕ)
    (𝔮 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) :
    factorization (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭.1) 𝔮.1 = if 𝔮 ∈ S then e 𝔮 else 0 := by
  classical
  rw [factorization_prod_primePow_apply L S e 𝔮]
  simp_rw [factorization_primePow_apply L]
  by_cases h𝔮 : 𝔮 ∈ S
  · rw [if_pos h𝔮, sum_eq_single (⟨𝔮, h𝔮⟩ : {x // x ∈ S})]
    · rw [if_pos rfl]
    · rintro b _ hb
      rw [if_neg (fun h ↦ hb (Subtype.ext h.symm))]
    · exact fun h ↦ absurd (mem_attach S _) h
  · rw [if_neg h𝔮, sum_eq_zero]
    rintro ⟨b, hb⟩ -
    rw [if_neg (fun h : 𝔮 = b ↦ h𝔮 (h.symm ▸ hb))]

open UniqueFactorizationMonoid in

private noncomputable def primeFactorsOf (𝔞 : z2 L) :
    Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} :=
  (normalizedFactors 𝔞.1).toFinset.attach.map
    (⟨fun p : {x // x ∈ (normalizedFactors 𝔞.1).toFinset} ↦ (⟨p.1, by
        have hp := p.2
        rw [Multiset.mem_toFinset] at hp
        exact ⟨isPrime_of_prime (prime_of_normalized_factor p.1 hp),
          (prime_of_normalized_factor p.1 hp).ne_zero⟩⟩ :
        {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}),
      fun a b h ↦ Subtype.ext (congrArg
        (fun x : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦ (x : Ideal (𝓞 L))) h)⟩ :
      {x // x ∈ (normalizedFactors 𝔞.1).toFinset} ↪ {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})

open UniqueFactorizationMonoid in

private theorem mem_primeFactorsOf (𝔞 : z2 L) (p : Ideal (𝓞 L))
    (hp : p ∈ normalizedFactors 𝔞.1) :
    ∃ 𝔭 ∈ primeFactorsOf L 𝔞, 𝔭.1 = p := by
  refine ⟨⟨p, ⟨isPrime_of_prime (prime_of_normalized_factor p hp),
      (prime_of_normalized_factor p hp).ne_zero⟩⟩, ?_, rfl⟩
  rw [primeFactorsOf, Finset.mem_map]
  exact ⟨⟨p, by rwa [Multiset.mem_toFinset]⟩, mem_attach _ _, rfl⟩

open UniqueFactorizationMonoid in
private theorem z23
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (f : S →₀ ℕ) (𝔮 : S) :
    factorization (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ f 𝔭) 𝔮.1.1 = f 𝔮 := by
  classical
  have hprod : (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ (fun q ↦ if h : q ∈ S then f ⟨q, h⟩ else 0) 𝔭.1)
      = ∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ f 𝔭 :=
    prod_congr rfl fun 𝔭 _ ↦ by simp only [dif_pos 𝔭.2]
  rw [← hprod, factorization_prod_primePow_eq L S
    (fun q ↦ if h : q ∈ S then f ⟨q, h⟩ else 0) 𝔮.1, if_pos 𝔮.2, dif_pos 𝔮.2]

open UniqueFactorizationMonoid in
private theorem prod_primePow_count_eq (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})
    (𝔞 : z2 L) (hsupp : ∀ p ∈ normalizedFactors 𝔞.1, ∃ 𝔭 ∈ S, 𝔭.1 = p) :
    (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ (normalizedFactors 𝔞.1).count 𝔭.1.1) = 𝔞.1 := by
  classical
  rw [show (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ (normalizedFactors 𝔞.1).count 𝔭.1.1)
      = ∏ p ∈ S.image (fun 𝔭 ↦ 𝔭.1), p ^ (normalizedFactors 𝔞.1).count p by
    rw [prod_image (fun x _ y _ h ↦ Subtype.ext h), ← prod_attach S
      (fun p ↦ p.1 ^ (normalizedFactors 𝔞.1).count p.1)]]
  rw [← Finset.prod_subset (s₁ := (normalizedFactors 𝔞.1).toFinset)
    (s₂ := S.image (fun 𝔭 ↦ 𝔭.1))
    (fun p hp ↦ by
      rw [Multiset.mem_toFinset] at hp
      obtain ⟨𝔭, h𝔭S, rfl⟩ := hsupp p hp
      exact Finset.mem_image.mpr ⟨𝔭, h𝔭S, rfl⟩)
    (fun p _ hp ↦ by
      rw [Multiset.mem_toFinset] at hp
      rw [Multiset.count_eq_zero_of_notMem hp, pow_zero])]
  conv_rhs => rw [← finprod_pow_count_eq_of_subsingleton_units 𝔞.2]
  exact (finprod_eq_finsetProd_of_mulSupport_subset _ (by
    intro p hp
    simp only [Function.mem_mulSupport] at hp
    rw [Finset.mem_coe, Multiset.mem_toFinset]
    by_contra hc
    rw [Multiset.count_eq_zero_of_notMem hc, pow_zero] at hp
    exact hp rfl)).symm

omit [NumberField L] in

private theorem weight_prod_primePow (w : Ideal (𝓞 L) → ℂ) (hw_one : w ⊤ = 1)
    (hw_mul : ∀ {𝔞 𝔟 : Ideal (𝓞 L)}, 𝔞 ≠ ⊥ → 𝔟 ≠ ⊥ → w (𝔞 * 𝔟) = w 𝔞 * w 𝔟)
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (e : S → ℕ) :
    w (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭) = ∏ 𝔭 ∈ S.attach, (w 𝔭.1.1) ^ e 𝔭 := by
  classical
  have wpow : ∀ (𝔭 : Ideal (𝓞 L)) (_ : 𝔭 ≠ ⊥) (k : ℕ), w (𝔭 ^ k) = (w 𝔭) ^ k := by
    intro 𝔭 h𝔭 k
    induction k with
    | zero => simpa using hw_one
    | succ n ih => rw [pow_succ, hw_mul (pow_ne_zero _ h𝔭) h𝔭, ih, pow_succ]
  have key : ∀ T : Finset S, w (∏ 𝔭 ∈ T, 𝔭.1.1 ^ e 𝔭) = ∏ 𝔭 ∈ T, (w 𝔭.1.1) ^ e 𝔭 := by
    intro T
    induction T using Finset.induction with
    | empty => simpa using hw_one
    | insert a t ha ih =>
      rw [prod_insert ha, prod_insert ha,
        hw_mul (pow_ne_zero _ a.1.2.2)
          (prod_ne_zero_iff.mpr (fun 𝔭 _ ↦ pow_ne_zero _ 𝔭.1.2.2)),
        wpow a.1.1 a.1.2.2, ih]
  exact key S.attach

private theorem z29 {s : ℂ} (hs : 1 < s.re)
    (w : Ideal (𝓞 L) → ℂ) (hw_one : w ⊤ = 1)
    (hw_mul : ∀ {𝔞 𝔟 : Ideal (𝓞 L)}, 𝔞 ≠ ⊥ → 𝔟 ≠ ⊥ → w (𝔞 * 𝔟) = w 𝔞 * w 𝔟)
    (hw_norm : ∀ 𝔞, ‖w 𝔞‖ ≤ 1)
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})
    (idealOfExp : (S →₀ ℕ) → z2 L)
    (hidealOfExp : ∀ e : S →₀ ℕ,
      (idealOfExp e).1 = ∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭)
    (hinj : Function.Injective idealOfExp) :
    (∏ 𝔭 ∈ S, (1 - w 𝔭.1 * (absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹)
      = ∑' 𝔞 : Set.range idealOfExp,
          w 𝔞.1.1 * (absNorm 𝔞.1.1 : ℂ) ^ (-s) := by
  classical
  have hg : ∀ 𝔭 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      ‖w 𝔭.1 * (absNorm 𝔭.1 : ℂ) ^ (-s)‖ < 1 := fun 𝔭 ↦
    ((norm_mul_le_of_le (hw_norm _) le_rfl).trans_eq (one_mul _)).trans_lt
      (norm_absNorm_cpow_neg_lt_one L hs 𝔭)
  have hHS := (z22
    (fun 𝔭 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
      w 𝔭.1 * (absNorm 𝔭.1 : ℂ) ^ (-s)) hg S).2
  have hsummand : ∀ e : S →₀ ℕ,
      (∏ 𝔭 ∈ S.attach, (w 𝔭.1.1 * (absNorm 𝔭.1.1 : ℂ) ^ (-s)) ^ e 𝔭)
        = w (idealOfExp e).1 * (absNorm (idealOfExp e).1 : ℂ) ^ (-s) := fun e ↦ by
    simp_rw [mul_pow]
    rw [prod_mul_distrib,
      show (∏ 𝔭 ∈ S.attach, ((absNorm 𝔭.1.1 : ℂ) ^ (-s)) ^ e 𝔭)
        = ∏ 𝔭 ∈ S.attach, (absNorm 𝔭.1.1 : ℂ) ^ (-(e 𝔭 : ℂ) * s) from
      prod_congr rfl fun 𝔭 _ ↦ by
        rw [← Complex.cpow_nat_mul]
        ring_nf,
      z20 L S (fun 𝔭 ↦ e 𝔭),
      ← weight_prod_primePow L w hw_one hw_mul S (fun 𝔭 ↦ e 𝔭), hidealOfExp e]
  have hHS' : HasSum
      (fun e : S →₀ ℕ ↦ w (idealOfExp e).1 * (absNorm (idealOfExp e).1 : ℂ) ^ (-s))
      (∏ 𝔭 ∈ S, (1 - w 𝔭.1 * (absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹) := by
    have hbase := (Finsupp.equivFunOnFinite (α := S) (M := ℕ)).hasSum_iff.mpr hHS
    refine hbase.congr_fun fun e ↦ ?_
    simp only [Function.comp_apply, Finsupp.equivFunOnFinite_apply]
    exact (hsummand e).symm
  rw [← hHS'.tsum_eq]
  exact (tsum_range
    (fun 𝔞 : z2 L ↦ w 𝔞.1 * (absNorm 𝔞.1 : ℂ) ^ (-s)) hinj).symm

open UniqueFactorizationMonoid in

theorem weighted_eulerProduct_hasProd {s : ℂ} (hs : 1 < s.re)
    (w : Ideal (𝓞 L) → ℂ) (hw_one : w ⊤ = 1)
    (hw_mul : ∀ {𝔞 𝔟 : Ideal (𝓞 L)}, 𝔞 ≠ ⊥ → 𝔟 ≠ ⊥ → w (𝔞 * 𝔟) = w 𝔞 * w 𝔟)
    (hw_norm : ∀ 𝔞, ‖w 𝔞‖ ≤ 1) :
    HasProd (fun 𝔭 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
        (1 - w 𝔭.1 * (absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹)
      (∑' 𝔞 : z2 L, w 𝔞.1 * (absNorm 𝔞.1 : ℂ) ^ (-s)) := by
  classical
  set P := {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}
  set Dw : z2 L → ℂ := fun 𝔞 ↦ w 𝔞.1 * (absNorm 𝔞.1 : ℂ) ^ (-s) with hDw
  set idealOfExp : (S : Finset P) → (S →₀ ℕ) → z2 L :=
    fun S e ↦ ⟨∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭,
      prod_ne_zero_iff.mpr (fun 𝔭 _ ↦ pow_ne_zero _ 𝔭.1.2.2)⟩ with hidealOfExp
  have hnormD : Summable fun 𝔞 : z2 L ↦ ‖Dw 𝔞‖ := by
    refine ((z17 L hs).summable.norm).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun 𝔞 ↦ ?_)
    rw [hDw]
    exact (norm_mul_le_of_le (hw_norm _) le_rfl).trans_eq (one_mul _)
  have hinj : ∀ S : Finset P, Function.Injective (idealOfExp S) := by
    intro S e e' h
    rw [hidealOfExp, Subtype.mk.injEq] at h
    ext 𝔮
    rw [← z23 L S e 𝔮, ← z23 L S e' 𝔮, h]
  have hmem : ∀ (S : Finset P) (𝔞 : z2 L),
      (∀ p ∈ normalizedFactors 𝔞.1, ∃ 𝔭 ∈ S, 𝔭.1 = p) →
      𝔞 ∈ Set.range (idealOfExp S) := by
    intro S 𝔞 hsupp
    refine ⟨Finsupp.onFinset S.attach
      (fun 𝔭 ↦ (normalizedFactors 𝔞.1).count 𝔭.1.1) (by simp), ?_⟩
    rw [hidealOfExp, Subtype.ext_iff]
    simpa only [Finsupp.onFinset_apply] using prod_primePow_count_eq L S 𝔞 hsupp
  have hpartial : ∀ S : Finset P,
      (∏ 𝔭 ∈ S, (1 - w 𝔭.1 * (absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹)
        = ∑' 𝔞 : Set.range (idealOfExp S), Dw 𝔞.1 := by
    intro S
    exact z29 L hs w hw_one hw_mul hw_norm S (idealOfExp S)
      (fun e ↦ rfl) (hinj S)
  rw [HasProd, SummationFilter.unconditional, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨F, hF⟩ := ((tendsto_tsum_compl_atTop_zero (fun 𝔞 ↦ ‖Dw 𝔞‖)).eventually
    (gt_mem_nhds hε)).exists
  refine ⟨F.biUnion (primeFactorsOf L), fun S hS ↦ ?_⟩
  have hF_sub : ∀ 𝔞 ∈ F, 𝔞 ∈ Set.range (idealOfExp S) := by
    intro 𝔞 h𝔞F
    refine hmem S 𝔞 fun p hp ↦ ?_
    obtain ⟨𝔭, h𝔭, rfl⟩ := mem_primeFactorsOf L 𝔞 p hp
    exact ⟨𝔭, hS (Finset.mem_biUnion.mpr ⟨𝔞, h𝔞F, h𝔭⟩), rfl⟩
  rw [dist_eq_norm, hpartial S]
  have hsplit : ∑' 𝔞 : z2 L, Dw 𝔞 =
      (∑' 𝔞 : Set.range (idealOfExp S), Dw 𝔞.1) +
        ∑' 𝔞 : ↥(Set.range (idealOfExp S))ᶜ, Dw 𝔞.1 :=
    (hnormD.of_norm.tsum_subtype_add_tsum_subtype_compl _).symm
  rw [hsplit, sub_add_cancel_left, norm_neg]
  refine (norm_tsum_le_tsum_norm (hnormD.subtype _)).trans_lt ?_
  refine lt_of_le_of_lt ?_ hF
  refine (hnormD.subtype _).tsum_le_tsum_of_inj
    (fun 𝔞 : ↥(Set.range (idealOfExp S))ᶜ ↦
      (⟨𝔞.1, fun h ↦ 𝔞.2 (hF_sub 𝔞.1 h)⟩ : {x // x ∉ F}))
    (fun x y h ↦ Subtype.ext (congrArg (fun z : {x // x ∉ F} ↦ (z : z2 L)) h))
    (fun _ _ ↦ norm_nonneg _) (fun _ ↦ le_rfl) (hnormD.subtype _)

open UniqueFactorizationMonoid in

theorem dedekindZeta_hasProd_primeIdeal {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun P : {I : Ideal (𝓞 L) // I.IsPrime ∧ I ≠ ⊥} ↦
      (1 - (absNorm P.1 : ℂ) ^ (-s))⁻¹) (NumberField.dedekindZeta L s) := by
  simpa only [one_mul, (z17 L hs).tsum_eq] using
    weighted_eulerProduct_hasProd L hs (fun _ ↦ 1) (by simp) (by simp) (by simp)

end NumberFieldEulerProduct
end Chebotarev
end

/- Analytic continuation and transfer of critical-strip zeros to primitive characters. -/

namespace OMA.AbelianERH

open Complex Filter Set NumberField
open scoped Topology NumberField

/-- The extra Euler factors of an induced character have no zeros on the open right half-plane. -/
theorem z16 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    1 - χ p * (p : ℂ) ^ (-s) ≠ 0 := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hpow : ‖(p : ℂ) ^ (-s)‖ < 1 := by
    change ‖((p : ℝ) : ℂ) ^ (-s)‖ < 1
    rw [norm_cpow_eq_rpow_re_of_pos hp']
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by simpa)
  have hlt : ‖χ p * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one p)).trans_lt hpow
  intro h
  rw [← sub_eq_zero.mp h, norm_one] at hlt
  exact hlt.false

theorem z31 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    [NeZero χ.conductor] {s : ℂ} (hpos : 0 < s.re) (hs : s ≠ 1) :
    χ.LFunction s = 0 ↔ χ.primitiveCharacter.LFunction s = 0 := by
  have h := DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter
    (s := s) (Or.inr hs)
  rw [χ.changeLevel_primitiveCharacter] at h
  rw [h, mul_eq_zero]
  exact or_iff_left (prod_ne_zero_iff.mpr fun p hp =>
    z16 χ.primitiveCharacter (Nat.prime_of_mem_primeFactors hp) hpos)

/-- Agreement on the half-plane of convergence determines both functions off the pole. -/
theorem z24 {Z W : ℂ → ℂ}
    (hZ : DifferentiableOn ℂ Z ({1}ᶜ : Set ℂ)) (hW : DifferentiableOn ℂ W ({1}ᶜ : Set ℂ))
    (heq : ∀ s : ℂ, 1 < s.re → Z s = W s) : EqOn Z W ({1}ᶜ : Set ℂ) := by
  apply (hZ.analyticOnNhd isOpen_compl_singleton).eqOn_of_preconnected_of_eventuallyEq
    (hW.analyticOnNhd isOpen_compl_singleton)
    (isConnected_compl_singleton_of_one_lt_rank
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) _).isPreconnected
    (show (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) by norm_num)
  have hneigh : ∀ᶠ z : ℂ in 𝓝 2, 1 < z.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  exact hneigh.mono heq

/-- Two Dedekind continuations agree away from their possible pole. -/
theorem continuation_unique {K : Type*} [Field K] [NumberField K] {Z W : ℂ → ℂ}
    (hZ : ERH.IsDedekindZeta K Z) (hW : ERH.IsDedekindZeta K W) :
    EqOn Z W ({1}ᶜ : Set ℂ) :=
  z24 hZ.1 hW.1 fun z hz => (hZ.2 z hz).trans (hW.2 z hz).symm

end OMA.AbelianERH

namespace OMA.AbelianERH

end OMA.AbelianERH

/- The Euler product over rational primes, with one finite factor for the prime ideals above each. -/

namespace OMA.AbelianERH

open NumberField
open scoped NumberField

noncomputable abbrev z5 (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) :=
  IsDedekindDomain.primesOverFinset (span {(p.val : ℤ)}) (𝓞 K)

private theorem above_spec {K : Type*} [Field K] [NumberField K] (p : Nat.Primes)
    {P : Ideal (𝓞 K)} : P ∈ z5 K p ↔
      P.IsPrime ∧ P.LiesOver (span {(p.val : ℤ)}) := by
  let : Fact p.val.Prime := ⟨p.property⟩
  let := Int.ideal_span_isMaximal_of_prime p.val
  exact IsDedekindDomain.mem_primesOverFinset_iff (by simp [p.property.ne_zero]) _

private def fromAbove (K : Type*) [Field K] [NumberField K]
    (x : Σ p : Nat.Primes, z5 K p) :
    {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} := by
  refine ⟨x.2.val, ?_⟩
  obtain ⟨hP, hLie⟩ := (above_spec x.1).mp x.2.property
  exact ⟨hP, ne_bot_of_liesOver_of_ne_bot
    (p := span {(x.1.val : ℤ)}) (by simp [x.1.property.ne_zero]) x.2.val⟩

private theorem under_absNorm {K : Type*} [Field K] [NumberField K] (p : Nat.Primes)
    (P : z5 K p) : (P.val.under ℤ).absNorm = p.val := by
  have := ((above_spec p).mp P.property).2
  rw [← P.val.over_def (span {(p.val : ℤ)})]
  simp

private noncomputable def primesAboveEquiv (K : Type*) [Field K] [NumberField K] :
    (Σ p : Nat.Primes, z5 K p) ≃ {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} :=
  Equiv.ofBijective (fromAbove K) <| by
    constructor
    · rintro ⟨p, P⟩ ⟨q, Q⟩ h
      have hPQ : P.val = Q.val := congrArg Subtype.val h
      have hpq : p = q := Subtype.ext <| (under_absNorm p P).symm.trans <|
        (congrArg (fun I : Ideal (𝓞 K) => (I.under ℤ).absNorm) hPQ).trans (under_absNorm q Q)
      subst q
      exact congrArg (Sigma.mk p) (Subtype.ext hPQ)
    · rintro ⟨P, hP, hne⟩
      let : P.IsPrime := hP
      let : NeZero P := ⟨hne⟩
      let p : Nat.Primes := ⟨(P.under ℤ).absNorm, Nat.absNorm_under_prime P⟩
      exact ⟨⟨p, ⟨P, (above_spec p).mpr ⟨hP, Int.liesOver_span_absNorm P⟩⟩⟩, rfl⟩

noncomputable def z1 (K : Type*) [Field K] [NumberField K] (p : Nat.Primes)
    (s : ℂ) : ℂ := ∏ P ∈ z5 K p, (1 - (P.absNorm : ℂ) ^ (-s))

private theorem one_lt_ideal_norm {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}
    {P : Ideal (𝓞 K)} (hP : P ∈ z5 K p) : 1 < P.absNorm := by
  obtain ⟨hprime, hlies⟩ := (above_spec p).mp hP
  have hne := ne_bot_of_liesOver_of_ne_bot (p := span {(p.val : ℤ)})
    (by simp [p.property.ne_zero]) P
  have hz := mt absNorm_eq_zero_iff.mp hne
  have ho := mt absNorm_eq_one_iff.mp hprime.ne_top
  omega

theorem z7 (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) :
    Differentiable ℂ (z1 K p) := by
  apply Differentiable.fun_finsetProd
  intro P hP
  have hn : 0 < P.absNorm := lt_trans zero_lt_one (one_lt_ideal_norm hP)
  let : NeZero (P.absNorm : ℂ) := ⟨Nat.cast_ne_zero.mpr hn.ne'⟩
  fun_prop

theorem z10 (K : Type*) [Field K] [NumberField K] (p : Nat.Primes)
    {s : ℂ} (hs : 0 < s.re) : z1 K p s ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro P hP hzero
  have hn : 1 < (P.absNorm : ℝ) := by exact_mod_cast one_lt_ideal_norm hP
  have hn' : ‖(P.absNorm : ℂ) ^ (-s)‖ < 1 := by
    change ‖((P.absNorm : ℝ) : ℂ) ^ (-s)‖ < 1
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    exact Real.rpow_lt_one_of_one_lt_of_neg hn (by simpa)
  rw [← sub_eq_zero.mp hzero, norm_one] at hn'
  exact hn'.false

theorem z14 (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => (z1 K p s)⁻¹) (dedekindZeta K s) := by
  classical
  have h := (primesAboveEquiv K).hasProd_iff.mpr
    (Chebotarev.dedekindZeta_hasProd_primeIdeal K hs)
  refine h.sigma fun p => ?_
  change HasProd (fun P : z5 K p => (1 - (P.val.absNorm : ℂ) ^ (-s))⁻¹) _
  rw [z1, ← prod_inv_distrib, ← prod_attach,
    ← prod_coe_sort_eq_attach]
  exact hasProd_fintype _

/-- When all primes above a rational prime have degree `f`, their common norm is `p ^ f`. -/
theorem z28 {K : Type*} [Field K] [NumberField K]
    (p : Nat.Primes) {f : ℕ}
    (hf : ∀ (P : Ideal (𝓞 K)) [P.IsPrime] [P.LiesOver (span {(p.val : ℤ)})],
      P.inertiaDeg ℤ = f) (s : ℂ) :
    z1 K p s = (1 - ((p.val : ℂ) ^ (-s)) ^ f) ^ (z5 K p).card := by
  classical
  unfold z1
  rw [← prod_const]
  apply prod_congr rfl
  intro P hP
  obtain ⟨hprime, hlies⟩ := (above_spec p).mp hP
  rw [← pow_inertiaDeg p.val P, hf P, Nat.cast_pow,
    ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]

end OMA.AbelianERH

/- Splitting of rational primes in cyclotomic fields, including the ramified prime of ℚ(i). -/

namespace OMA.AbelianERH

open NumberField
open scoped NumberField

theorem card_primeIdealsAbove (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) :
    (z5 K p).card = (primesOver (span {(p.val : ℤ)}) (𝓞 K)).ncard := by
  let : Fact p.val.Prime := ⟨p.property⟩
  let := Int.ideal_span_isMaximal_of_prime p.val
  rw [← IsDedekindDomain.coe_primesOverFinset (p := span {(p.val : ℤ)})
    (by simp [p.property.ne_zero]) (𝓞 K), Set.ncard_coe_finset]

theorem cyclotomic_unramified_count (n : ℕ) [NeZero n] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {n} ℚ K] (p : Nat.Primes) (hp : ¬ p.val ∣ n) :
    (z5 K p).card * orderOf (p.val : ZMod n) = n.totient := by
  let : Fact p.val.Prime := ⟨p.property⟩
  let := Int.ideal_span_isMaximal_of_prime p.val
  let : IsGalois ℚ K := IsCyclotomicExtension.isGalois {n} ℚ K
  have h := ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    (span {(p.val : ℤ)}) (𝓞 K) Gal(K/ℚ)
  rwa [← card_primeIdealsAbove K p,
    IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd p.val K hp, one_mul,
    IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd p.val K hp,
    IsGaloisGroup.card_eq_finrank Gal(K/ℚ) ℚ K, IsCyclotomicExtension.Rat.finrank n K] at h

theorem cyclotomic_unramified_polynomial (n : ℕ) [NeZero n] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {n} ℚ K] (p : Nat.Primes) (hp : ¬ p.val ∣ n) (s : ℂ) :
    z1 K p s = (1 - ((p.val : ℂ) ^ (-s)) ^ orderOf (p.val : ZMod n)) ^
      (z5 K p).card := by
  let : Fact p.val.Prime := ⟨p.property⟩
  exact z28 p
    (fun P _ _ => IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd p.val K P hp) s

end OMA.AbelianERH

/- Grouping the Euler factors of all Dirichlet characters according to their values
at one unit. The finite root-product identity is from the merged RegularPrimes
R3.H2.R1.H1 proof, adapted there from Riccardo Brasca et al., KummerCriterion, Apache-2.0. -/

namespace OMA.AbelianERH

lemma prod_nthRootsFinset_one_sub_mul (d : ℕ) (hd : 0 < d) (T : ℂ) :
    ∏ ζ ∈ Polynomial.nthRootsFinset d (1 : ℂ), (1 - ζ * T) = 1 - T ^ d := by
  by_cases hT : T = 0
  · subst hT
    simp [zero_pow hd.ne']
  · have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / d)) d :=
      Complex.isPrimitiveRoot_exp d hd.ne'
    have hcard : (Polynomial.nthRootsFinset d (1 : ℂ)).card = d := hζ.card_nthRootsFinset
    have hpoly : Polynomial.X ^ d - 1 = ∏ ζ ∈ Polynomial.nthRootsFinset d (1 : ℂ),
        (Polynomial.X - Polynomial.C ζ) := Polynomial.X_pow_sub_one_eq_prod hd hζ
    have heval := congrArg (Polynomial.eval T⁻¹) hpoly
    simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_prod, Polynomial.eval_C] at heval
    have key : ∀ ζ : ℂ, (1 - ζ * T) = T * (T⁻¹ - ζ) := fun ζ => by field_simp
    rw [prod_congr rfl (fun ζ _ => key ζ), prod_mul_distrib,
      prod_const, hcard, ← heval]
    have hTT : T ^ d * T⁻¹ ^ d = 1 := by rw [← mul_pow, mul_inv_cancel₀ hT, one_pow]
    linear_combination hTT

private noncomputable def characterEval {n : ℕ} (u : (ZMod n)ˣ) :
    DirichletCharacter ℂ n →* rootsOfUnity (orderOf u) ℂ where
  toFun χ := ⟨χ.toUnitHom u, by
    rw [mem_rootsOfUnity, ← map_pow, pow_orderOf_eq_one, map_one]⟩
  map_one' := Subtype.ext <| Units.ext (MulChar.one_apply u.isUnit)
  map_mul' χ ψ := Subtype.ext <| Units.ext (MulChar.mul_apply χ ψ u)

private theorem characterEval_surjective {n : ℕ} [NeZero n] (u : (ZMod n)ˣ) :
    Function.Surjective (characterEval u) := by
  classical
  let : NeZero (orderOf u) := ⟨(orderOf_pos u).ne'⟩
  let e := characterEval u
  apply MonoidHom.range_eq_top.mp
  apply e.range.eq_top_of_card_eq
  apply le_antisymm (Nat.card_le_card_of_injective _ Subtype.val_injective)
  rw [Complex.card_rootsOfUnity]
  apply Nat.le_of_dvd Nat.card_pos
  apply orderOf_dvd_of_pow_eq_one
  apply Units.ext
  by_contra hn
  obtain ⟨χ, hχ⟩ := DirichletCharacter.exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ hn
  have h : (⟨e χ, ⟨χ, rfl⟩⟩ : e.range) ^ Nat.card e.range = 1 := pow_card_eq_one'
  apply hχ
  change χ ((u : ZMod n) ^ Nat.card e.range) = 1
  rw [map_pow]
  exact congrArg (fun z : e.range => (((z.val.val : ℂˣ) : ℂ))) h

private theorem roots_product (d : ℕ) [NeZero d] [Fintype (rootsOfUnity d ℂ)] (T : ℂ) :
    (∏ z : rootsOfUnity d ℂ, (1 - ((z.val : ℂˣ) : ℂ) * T)) = 1 - T ^ d := by
  classical
  let e : rootsOfUnity d ℂ ≃ ↥(Polynomial.nthRootsFinset d (1 : ℂ)) :=
    (rootsOfUnityEquivNthRoots ℂ d).trans (Equiv.subtypeEquivRight fun _ =>
      Multiset.mem_toFinset.symm)
  calc
    _ = ∏ z : ↥(Polynomial.nthRootsFinset d (1 : ℂ)), (1 - z.val * T) :=
      Fintype.prod_equiv e _ _ (fun _ => rfl)
    _ = _ := by
      rw [prod_coe_sort_eq_attach, prod_attach _ (fun z : ℂ => 1 - z * T),
        prod_nthRootsFinset_one_sub_mul d (NeZero.pos d)]

/-- Every root of unity of order dividing the order of a unit occurs equally often
among the values of all Dirichlet characters at that unit. -/
theorem character_product_at_unit {n : ℕ} [NeZero n] (u : (ZMod n)ˣ) (T : ℂ) :
    (∏ χ : DirichletCharacter ℂ n, (1 - χ u * T)) =
      (1 - T ^ orderOf u) ^ (n.totient / orderOf u) := by
  classical
  let : NeZero (orderOf u) := ⟨(orderOf_pos u).ne'⟩
  let e := characterEval u
  let := Fintype.ofFinite (rootsOfUnity (orderOf u) ℂ)
  have hsur : Function.Surjective e := characterEval_surjective u
  have hc : Nat.card e.ker = n.totient / orderOf u := by
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup e.ker
    rw [DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective e hsur).toEquiv,
      Complex.card_rootsOfUnity] at h
    rw [h, Nat.mul_div_cancel_left _ (orderOf_pos u)]
  let a (z : rootsOfUnity (orderOf u) ℂ) := 1 - ((z.val : ℂˣ) : ℂ) * T
  change (∏ χ, a (e χ)) = _
  rw [← Fintype.prod_fiberwise' e a]
  have hf (z : rootsOfUnity (orderOf u) ℂ) :
      Fintype.card {χ // e χ = z} = Nat.card e.ker := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (MonoidHom.fiberEquivKerOfSurjective hsur z)
  simp only [prod_const, card_univ, hf, hc]
  rw [prod_pow, show ∏ z, a z = 1 - T ^ orderOf u from roots_product _ T]

end OMA.AbelianERH

/- Dedekind zeros of cyclotomic fields and Dirichlet zeros at arbitrary conductor. -/

namespace OMA.AbelianERH

open NumberField Complex Set
open scoped NumberField

noncomputable def z19 (n : ℕ) (p : Nat.Primes) (s : ℂ) : ℂ :=
  ∏ χ : DirichletCharacter ℂ n, (1 - χ p.val * (p.val : ℂ) ^ (-s))

private theorem characterPolynomial_of_dvd (n : ℕ) [NeZero n] (p : Nat.Primes) (hp : p.val ∣ n)
    (s : ℂ) : z19 n p s = 1 := by
  have hu : ¬ IsUnit (p.val : ZMod n) := by
    rwa [ZMod.isUnit_iff_coprime, p.property.coprime_iff_not_dvd, not_not]
  exact prod_eq_one fun χ _ => by rw [χ.map_nonunit hu, zero_mul, sub_zero]

theorem cyclotomic_good_localPolynomial (n : ℕ) [NeZero n] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {n} ℚ K] (p : Nat.Primes) (hp : ¬ p.val ∣ n) (s : ℂ) :
    z1 K p s = z19 n p s := by
  let u := ZMod.unitOfCoprime p.val (p.property.coprime_iff_not_dvd.mpr hp)
  have ho : orderOf (p.val : ZMod n) = orderOf u :=
    orderOf_injective (Units.coeHom (ZMod n)) Units.coeHom_injective u
  have hcount := cyclotomic_unramified_count n K p hp
  rw [ho] at hcount
  rw [cyclotomic_unramified_polynomial n K p hp s, ho]
  change _ = ∏ χ : DirichletCharacter ℂ n, (1 - χ u * (p.val : ℂ) ^ (-s))
  rw [character_product_at_unit, ← hcount, Nat.mul_div_cancel _ (orderOf_pos u)]

noncomputable def z15 (n : ℕ) : Finset Nat.Primes := n.primeFactors.subtype Nat.Prime

noncomputable def z12 (n : ℕ) (K : Type*) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  ∏ p ∈ z15 n, z1 K p s

theorem ramifiedFactors_ne_zero (n : ℕ) (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs : 0 < s.re) : z12 n K s ≠ 0 :=
  prod_ne_zero_iff.mpr fun p _ => z10 K p hs

theorem ramifiedFactors_differentiable (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    Differentiable ℂ (z12 n K) :=
  Differentiable.fun_finsetProd fun p _ => z7 K p

/-- The product of all characters of level n omits exactly the primes over the divisors of n. -/
theorem cyclotomic_LProduct (n : ℕ) [NeZero n] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {n} ℚ K] {s : ℂ} (hs : 1 < s.re) :
    (∏ χ : DirichletCharacter ℂ n, χ.LFunction s) =
      dedekindZeta K s * z12 n K s := by
  classical
  have hchar : HasProd (fun p => (z19 n p s)⁻¹)
      (∏ χ : DirichletCharacter ℂ n, χ.LFunction s) := by
    simp only [DirichletCharacter.LFunction_eq_LSeries _ hs, z19, ← prod_inv_distrib]
    exact hasProd_prod fun χ _ => χ.LSeries_eulerProduct_hasProd hs
  let c (p : Nat.Primes) := if p ∈ z15 n then z1 K p s else 1
  have hcorr : HasProd c (z12 n K s) := by
    have h : HasProd c (∏ p ∈ z15 n, c p) :=
      hasProd_prod_of_ne_finset_one (s := z15 n) (f := c)
      (fun p hp => if_neg hp)
    convert h using 1
    exact prod_congr rfl fun p hp => (if_pos hp).symm
  apply hchar.unique
  apply ((z14 K hs).mul hcorr).congr_fun
  intro p
  have hmem : p ∈ z15 n ↔ p.val ∣ n := by
    have he : p ∈ z15 n ↔ p.val ∈ n.primeFactors := mem_subtype
    rw [he, Nat.mem_primeFactors]
    simp [p.property, NeZero.ne n]
  by_cases hp : p.val ∣ n
  · simp [c, hmem.mpr hp, characterPolynomial_of_dvd n p hp,
      z10 K p (lt_trans zero_lt_one hs)]
  · simp [c, mt hmem.mp hp, cyclotomic_good_localPolynomial n K p hp]

/-- The cross-multiplied identity continues across the critical strip, including fields
whose conductor has several ramified primes. -/
theorem cyclotomic_continuation_product (n : ℕ) [NeZero n] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {n} ℚ K] {Z : ℂ → ℂ} (hZ : ERH.IsDedekindZeta K Z)
    {s : ℂ} (hs : s ≠ 1) :
    (∏ χ : DirichletCharacter ℂ n, χ.LFunction s) = Z s * z12 n K s := by
  refine z24 (Z := fun w => ∏ χ : DirichletCharacter ℂ n, χ.LFunction w)
    (W := fun w => Z w * z12 n K w) ?_ ?_ ?_ hs
  · exact DifferentiableOn.fun_finsetProd fun χ _ w hw =>
      (χ.differentiableAt_LFunction w (Or.inl hw)).differentiableWithinAt
  · exact hZ.1.mul (ramifiedFactors_differentiable n K).differentiableOn
  · intro w hw
    rw [hZ.2 w hw, cyclotomic_LProduct n K hw]

/-- In the positive half-plane off the pole, Dedekind zeros are exactly the zeros of
primitive characters induced by level-n characters. -/
theorem cyclotomic_zero_iff (n : ℕ) [NeZero n] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {n} ℚ K] {Z : ℂ → ℂ} (hZ : ERH.IsDedekindZeta K Z)
    {s : ℂ} (hpos : 0 < s.re) (hs : s ≠ 1) :
    Z s = 0 ↔ ∃ χ : DirichletCharacter ℂ n,
      letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
      χ.primitiveCharacter.LFunction s = 0 := by
  classical
  have hmul : Z s * z12 n K s = 0 ↔ Z s = 0 :=
    mul_eq_zero.trans (or_iff_left (ramifiedFactors_ne_zero n K hpos))
  rw [← hmul,
    ← cyclotomic_continuation_product n K hZ hs, prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and]
  apply exists_congr
  intro χ
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  exact z31 χ hpos hs

end OMA.AbelianERH

/- Exact Gaussian and rational factorizations. The ideal count over ℚ and invariance under
field isomorphism are from the merged ERH reductions R1 and R1.H1.R1. -/

namespace OMA.AbelianERH

open NumberField Complex Set
open scoped NumberField

theorem dedekindZeta_eq_of_ringEquiv {K L : Type*} [Field K] [Field L] [NumberField K]
    [NumberField L] (e : K ≃+* L) : dedekindZeta K = dedekindZeta L := by
  let r : 𝓞 K ≃+* 𝓞 L := RingOfIntegers.mapRingEquiv e
  let i : Ideal (𝓞 K) ≃ Ideal (𝓞 L) := (relIsoOfBijective r.toRingHom r.bijective).symm.toEquiv
  have hnorm (I : Ideal (𝓞 K)) : absNorm I = absNorm (i I) :=
    Nat.card_congr (quotientEquiv I (i I) r rfl).toEquiv
  have hcard (n : ℕ) : Nat.card {I : Ideal (𝓞 K) // absNorm I = n} =
      Nat.card {J : Ideal (𝓞 L) // absNorm J = n} :=
    Nat.card_congr (i.subtypeEquiv fun I => by rw [hnorm I])
  funext z
  simp only [dedekindZeta, hcard]


theorem int_ideal_of_norm (I : Ideal ℤ) : I = span {(absNorm I : ℤ)} := by
  obtain ⟨a, rfl⟩ := (inferInstance : I.IsPrincipal).principal
  rw [absNorm_span_singleton, Algebra.norm_self, MonoidHom.id_apply, Int.span_natAbs]

theorem int_ideals_of_norm_card (n : ℕ) :
    Nat.card {I : Ideal ℤ // absNorm I = n} = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨span {(n : ℤ)}, by simp⟩, ?_⟩
  intro J
  apply Subtype.ext
  simpa only [J.property] using int_ideal_of_norm J.val

theorem rational_ideals_of_norm_card (n : ℕ) :
    Nat.card {I : Ideal (𝓞 ℚ) // absNorm I = n} = 1 := by
  let e := Rat.ringOfIntegersEquiv
  let i : Ideal (𝓞 ℚ) ≃ Ideal ℤ := (relIsoOfBijective e.toRingHom e.bijective).symm.toEquiv
  have hi (J : Ideal (𝓞 ℚ)) : absNorm J = absNorm (i J) :=
    Nat.card_congr (quotientEquiv J (i J) e rfl).toEquiv
  exact (Nat.card_congr (i.subtypeEquiv (p := fun J => absNorm J = n)
    (q := fun J => absNorm J = n) (fun J => by rw [hi J]))).trans (int_ideals_of_norm_card n)

theorem zeta_eq_in_half_plane {z : ℂ} (hz : 1 < z.re) : dedekindZeta ℚ z = riemannZeta z := by
  calc dedekindZeta ℚ z = LSeries (1 : ℕ → ℂ) z := by
         apply LSeries_congr
         intro n _
         simp [rational_ideals_of_norm_card]
       _ = riemannZeta z := LSeries_one_eq_riemannZeta hz

theorem degree_one_factorization (K : Type*) [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 1) {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s = riemannZeta s := by
  let e : ℚ ≃+* K := RingEquiv.ofBijective (algebraMap ℚ K)
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hd)
  exact (congrFun (dedekindZeta_eq_of_ringEquiv e) s).symm.trans (zeta_eq_in_half_plane hs)

end OMA.AbelianERH

/- A Dirichlet character recording the splitting of x² − D away from 2D. -/

namespace OMA.AbelianERH

private theorem odd_val_of_unit {D : ℤ} (hD : D ≠ 0) {u : ZMod (4 * D.natAbs)} (hu : IsUnit u) :
    Odd u.val := by
  let : NeZero (4 * D.natAbs) := ⟨Nat.mul_ne_zero (by decide) (Int.natAbs_ne_zero.mpr hD)⟩
  have hcop := (ZMod.isUnit_iff_coprime u.val (4 * D.natAbs)).mp (by simpa using hu)
  exact Nat.coprime_two_right.mp (hcop.coprime_dvd_right (by omega : 2 ∣ 4 * D.natAbs))

noncomputable def z8 (D : ℤ) (hD : D ≠ 0) : DirichletCharacter ℂ (4 * D.natAbs) := by
  classical
  let : NeZero (4 * D.natAbs) := ⟨Nat.mul_ne_zero (by decide) (Int.natAbs_ne_zero.mpr hD)⟩
  have hN : 1 < 4 * D.natAbs := by
    have := Int.natAbs_pos.mpr hD
    omega
  refine { toFun := fun z => if IsUnit z then (jacobiSym D z.val : ℂ) else 0
           map_one' := ?_, map_mul' := ?_, map_nonunit' := ?_ }
  · simp [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hN]
  · intro x y
    by_cases hx : IsUnit x <;> by_cases hy : IsUnit y <;> simp only [IsUnit.mul_iff, hx, hy,
      and_self, false_and, and_false, if_true, if_false, zero_mul, mul_zero]
    have hxo := odd_val_of_unit hD hx
    have hyo := odd_val_of_unit hD hy
    rw [ZMod.val_mul, ← jacobiSym.mod_right D (hxo.mul hyo),
      jacobiSym.mul_right' D hxo.pos.ne' hyo.pos.ne', Int.cast_mul]
  · intro z hz
    exact if_neg hz

theorem discriminantChar_prime {D : ℤ} (hD : D ≠ 0) (p : Nat.Primes) [Fact p.val.Prime]
    (hp : ¬ p.val ∣ 4 * D.natAbs) :
    z8 D hD p.val = (legendreSym p.val D : ℂ) := by
  let : NeZero (4 * D.natAbs) := ⟨Nat.mul_ne_zero (by decide) (Int.natAbs_ne_zero.mpr hD)⟩
  have hu := (ZMod.isUnit_iff_coprime p.val (4 * D.natAbs)).mpr
    (p.property.coprime_iff_not_dvd.mpr hp)
  have hodd : Odd p.val := Nat.coprime_two_right.mp <|
    (p.property.coprime_iff_not_dvd.mpr hp).coprime_dvd_right (by omega : 2 ∣ 4 * D.natAbs)
  simp only [z8, MulChar.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, hu, if_true,
    ZMod.val_natCast, ← jacobiSym.mod_right D hodd, jacobiSym.legendreSym.to_jacobiSym]

theorem discriminantChar_isQuadratic (D : ℤ) (hD : D ≠ 0) :
    (z8 D hD).IsQuadratic := by
  intro u
  by_cases hu : IsUnit u
  · simp only [z8, MulChar.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, hu, if_true]
    rcases jacobiSym.trichotomy D u.val with h | h | h <;> simp [h]
  · exact Or.inl ((z8 D hD).map_nonunit hu)

theorem primitiveCharacter_isQuadratic {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    (hχ : χ.IsQuadratic) : χ.primitiveCharacter.IsQuadratic := by
  apply MulChar.isQuadratic_iff_sq_eq_one.mpr
  apply DirichletCharacter.changeLevel_injective χ.conductor_dvd_level
  rw [map_pow, map_one, χ.changeLevel_primitiveCharacter, hχ.sq_eq_one]

end OMA.AbelianERH

/- A square-root generator for any quadratic number field and the finite exceptional index. -/

namespace OMA.AbelianERH

open NumberField Polynomial IntermediateField
open scoped NumberField IntermediateField

theorem generator_exponent_ne_zero {K : Type*} [Field K] [NumberField K] (θ : 𝓞 K)
    (hdeg : (minpoly ℤ θ).natDegree = Module.finrank ℚ K) : RingOfIntegers.exponent θ ≠ 0 := by
  let A := Algebra.adjoin ℤ ({θ} : Set (𝓞 K))
  let M := A.toSubmodule
  have heq : Module.finrank ℤ M = Module.finrank ℤ (𝓞 K) := by
    change Module.finrank ℤ A = _
    rw [(Algebra.adjoin.powerBasis' θ.isIntegral).finrank, Algebra.adjoin.powerBasis'_dim,
      RingOfIntegers.rank, hdeg]
  let := M.finiteQuotientOfFreeOfRankEq heq
  let m := Nat.card ((𝓞 K) ⧸ M)
  have hm : 0 < m := Nat.card_pos
  have hmem : (m : ℤ) ∈ (under ℤ (conductor ℤ θ)) := by
    apply mem_conductor_iff.mpr
    intro x
    simp only [map_natCast]
    change (m : 𝓞 K) * x ∈ M
    have hq : M.mkQ (m • x) = 0 := by rw [map_nsmul]; exact card_nsmul_eq_zero'
    simpa only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, nsmul_eq_mul] using hq
  intro hzero
  have ht : under ℤ (conductor ℤ θ) = ⊥ := absNorm_eq_zero_iff.mp hzero
  rw [ht, Ideal.mem_bot] at hmem
  exact hm.ne' (by exact_mod_cast hmem)

theorem quadratic_generator (K : Type*) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2) :
    ∃ (D : ℤ) (θ : 𝓞 K), D ≠ 0 ∧ minpoly ℤ θ = X ^ 2 - C D ∧
      RingOfIntegers.exponent θ ≠ 0 := by
  let : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  have hroots : (primitiveRoots (Module.finrank ℚ K) ℚ).Nonempty := by
    rw [hK]
    exact ⟨-1, (mem_primitiveRoots (by decide)).mpr (IsPrimitiveRoot.neg_one 0 (by decide))⟩
  obtain ⟨α, ⟨a, ha⟩, hα⟩ := exists_root_adjoin_eq_top_of_isCyclic ℚ K hroots
  rw [hK] at ha
  let x : K := a.den * α
  let D : ℤ := a.num * a.den
  have hd : (a.den : K) ≠ 0 := Nat.cast_ne_zero.mpr a.den_ne_zero
  have hnum : (a : K) * (a.den : K) = a.num := by
    have hrat := (div_eq_iff (Nat.cast_ne_zero.mpr a.den_ne_zero : (a.den : ℚ) ≠ 0)).mp a.num_div_den
    exact_mod_cast hrat.symm
  have hx2 : x ^ 2 = (D : K) := by
    dsimp [x, D]
    push_cast
    rw [mul_pow, ← ha]
    change (a.den : K) ^ 2 * (a : K) = _
    linear_combination (a.den : K) * hnum
  have hxgen : ℚ⟮x⟯ = ⊤ := by
    apply top_unique
    rw [← hα, adjoin_simple_le_iff]
    have hxmem := mem_adjoin_simple_self ℚ x
    have he : α = x / (a.den : K) := (eq_div_iff hd).mpr (mul_comm _ _)
    rw [he]
    exact div_mem hxmem (_root_.natCast_mem _ _)
  have hD : D ≠ 0 := by
    intro hz
    rw [hz, Int.cast_zero, sq_eq_zero_iff] at hx2
    have hb : Module.finrank ℚ (⊥ : IntermediateField ℚ K) = Module.finrank ℚ (⊤ : IntermediateField ℚ K) :=
      congrArg (fun M : IntermediateField ℚ K => Module.finrank ℚ M) (by simpa [hx2] using hxgen)
    simp [hK] at hb
  have hmonic := monic_X_pow_sub_C D (by decide : (2 : ℕ) ≠ 0)
  have hroot : aeval x (X ^ 2 - C D) = 0 := by simp [hx2]
  let θ : 𝓞 K := ⟨x, ⟨_, hmonic, hroot⟩⟩
  have hirr : Irreducible (X ^ 2 - C (D : ℚ)) := by
    have hpow : x ^ Module.finrank ℚ K = algebraMap ℚ K (D : ℚ) := by simpa [hK] using hx2
    simpa [hK] using irreducible_X_pow_sub_C_of_root_adjoin_eq_top hpow hxgen
  have hminQ : minpoly ℚ x = X ^ 2 - C (D : ℚ) :=
    (minpoly.eq_of_irreducible_of_monic hirr (by simp [hx2]) (monic_X_pow_sub_C _ (by decide))).symm
  have hminZ : minpoly ℤ θ = X ^ 2 - C D := by
    apply Polynomial.map_injective (algebraMap ℤ ℚ) (FaithfulSMul.algebraMap_injective _ _)
    rw [← RingOfIntegers.minpoly_coe θ,
      ← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ θ.isIntegral_coe]
    change minpoly ℚ x = _
    simpa using hminQ
  exact ⟨D, θ, hD, hminZ, generator_exponent_ne_zero θ (by rw [hminZ, natDegree_X_pow_sub_C, hK])⟩

end OMA.AbelianERH

/- The local Euler factors of an integral square-root generator at good primes. -/

namespace OMA.AbelianERH

open NumberField Polynomial RingOfIntegers UniqueFactorizationMonoid
open scoped NumberField

theorem localPolynomial_kummerDedekind {K : Type*} [Field K] [NumberField K]
    (θ : 𝓞 K) (p : Nat.Primes) [Fact p.val.Prime] (hp : ¬ p.val ∣ exponent θ) (s : ℂ) :
    z1 K p s = ∏ Q ∈ monicFactorsMod θ p.val,
      (1 - ((p.val : ℂ) ^ (-s)) ^ Q.natDegree) := by
  classical
  let := Int.ideal_span_isMaximal_of_prime p.val
  have hp₀ : (span {(p.val : ℤ)} : Ideal ℤ) ≠ ⊥ := by simp [p.property.ne_zero]
  let e₁ : ↥(z5 K p) ≃ (span {(p.val : ℤ)}).primesOver (𝓞 K) :=
    Equiv.subtypeEquivRight fun _ => IsDedekindDomain.mem_primesOverFinset_iff hp₀ _
  let e₂ := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hp
  let F (P : Ideal (𝓞 K)) := 1 - (P.absNorm : ℂ) ^ (-s)
  let G (Q : (ZMod p.val)[X]) := 1 - ((p.val : ℂ) ^ (-s)) ^ Q.natDegree
  have hq (Q : monicFactorsMod θ p.val) : F (e₂.symm Q).val = G Q := by
    let P := (e₂.symm Q).val
    have hP : P.IsPrime := (e₂.symm Q).property.1
    have hL : P.LiesOver (span {(p.val : ℤ)}) := (e₂.symm Q).property.2
    have hf : P.inertiaDeg ℤ = Q.val.natDegree :=
      NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply' hp Q.property
    change 1 - (P.absNorm : ℂ) ^ (-s) = _
    rw [← pow_inertiaDeg p.val P, hf, Nat.cast_pow,
      ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
  calc
    z1 K p s = ∏ P : z5 K p, F P.val := by
      rw [prod_coe_sort_eq_attach, prod_attach _ F]
      rfl
    _ = ∏ Q : monicFactorsMod θ p.val, G Q.val := by
      apply Fintype.prod_equiv (e₁.trans e₂)
      intro P
      simpa [e₁] using hq (e₂ (e₁ P))
    _ = _ := by rw [prod_coe_sort_eq_attach, prod_attach _ G]

theorem squareRoot_localPolynomial {K : Type*} [Field K] [NumberField K]
    {D : ℤ} (hD : D ≠ 0) (θ : 𝓞 K) (hθ : minpoly ℤ θ = X ^ 2 - C D)
    (p : Nat.Primes) (hp : ¬ p.val ∣ 4 * D.natAbs) (hindex : ¬ p.val ∣ exponent θ) (s : ℂ) :
    z1 K p s = (1 - (p.val : ℂ) ^ (-s)) *
      (1 - z8 D hD p.val * (p.val : ℂ) ^ (-s)) := by
  classical
  let : Fact p.val.Prime := ⟨p.property⟩
  let x := (p.val : ℂ) ^ (-s)
  have hdisc : (D : ZMod p.val) ≠ 0 := by
    intro h
    have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd D p.val).mp h
    have hdvd' : p.val ∣ D.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hdvd
    exact hp (dvd_mul_of_dvd_right hdvd' _)
  have htwo : (2 : ZMod p.val) ≠ 0 := by
    intro h
    have h2 : p.val ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p.val).mp (by simpa using h)
    exact hp (h2.trans (by omega))
  rw [localPolynomial_kummerDedekind θ p hindex, discriminantChar_prime hD p hp]
  have hm : (minpoly ℤ θ).map (Int.castRingHom (ZMod p.val)) = X ^ 2 - C (D : ZMod p.val) := by
    simp [hθ]
  unfold monicFactorsMod
  rw [hm]
  by_cases hsq : IsSquare (D : ZMod p.val)
  · rw [(legendreSym.eq_one_iff p.val hdisc).mpr hsq, Int.cast_one, one_mul]
    obtain ⟨r, hr⟩ := hsq
    have hr0 : r ≠ 0 := fun h => hdisc (by simp [hr, h])
    have hneg : r ≠ -r := by
      intro h
      apply (mul_ne_zero htwo hr0)
      linear_combination sub_eq_zero.mpr h
    have hpoly : (X ^ 2 - C (D : ZMod p.val)) =
        (X - C r) * (X - C (-r)) := by rw [hr, C_neg, C_mul]; ring
    have hdiff : (X - C r : (ZMod p.val)[X]) ≠ X - C (-r) := by
      intro he
      exact hneg (C_injective (sub_right_inj.mp he))
    rw [hpoly, normalizedFactors_mul (X_sub_C_ne_zero r) (X_sub_C_ne_zero (-r)),
      normalizedFactors_irreducible (irreducible_X_sub_C r),
      normalizedFactors_irreducible (irreducible_X_sub_C (-r)),
      (monic_X_sub_C r).normalize_eq_self, (monic_X_sub_C (-r)).normalize_eq_self]
    have hmem : (X - C r : (ZMod p.val)[X]) ∉ ({X - C (-r)} : Finset _) :=
      fun h => hdiff (Finset.mem_singleton.mp h)
    simp only [Multiset.toFinset_add, Multiset.toFinset_singleton, Finset.singleton_union,
      prod_insert hmem, Finset.prod_singleton, natDegree_X_sub_C, pow_one]
  · have hi : Irreducible (X ^ 2 - C (D : ZMod p.val)) :=
      X_pow_sub_C_irreducible_iff_of_prime Nat.prime_two |>.mpr fun r hr =>
        hsq ⟨r, by simpa [sq] using hr.symm⟩
    rw [(legendreSym.eq_neg_one_iff p.val).mpr hsq, normalizedFactors_irreducible hi,
      (monic_X_pow_sub_C _ (by decide : 2 ≠ 0)).normalize_eq_self]
    simp only [Multiset.toFinset_singleton, Finset.prod_singleton, natDegree_X_pow_sub_C,
      Int.cast_neg, Int.cast_one, neg_one_mul]
    ring

end OMA.AbelianERH

namespace OMA.AbelianERH

open NumberField Complex Filter Set
open scoped Topology

/-- The class number formula forces a simple pole along the real axis. A square of the
Riemann zeta function with a nonvanishing correction would have a double pole. -/
theorem dedekind_no_double_riemann_pole (K : Type*) [Field K] [NumberField K]
    {A B : ℂ → ℂ} (hA : ContinuousAt A 1) (hB : ContinuousAt B 1) (hB₁ : B 1 ≠ 0)
    (heq : ∀ s : ℂ, 1 < s.re → dedekindZeta K s * A s =
      (riemannZeta s * riemannZeta s) * B s) : False := by
  have hembed : Tendsto ofReal (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) := by
    simpa using (continuous_ofReal.continuousAt (x := (1 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 1))
  have hpunct : Tendsto ofReal (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr ⟨hembed, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact fun h => (ne_of_gt hx) (by exact_mod_cast (show (x : ℂ) = 1 from h))
  have hz : Tendsto (fun x : ℝ => ((x : ℂ) - 1) * riemannZeta x) (𝓝[>] 1) (𝓝 1) :=
    riemannZeta_residue_one.comp hpunct
  have hd : Tendsto (fun x : ℝ => ((x : ℂ) - 1) * dedekindZeta K x)
      (𝓝[>] 1) (𝓝 ((dedekindZeta_residue K : ℝ) : ℂ)) := by
    simpa only [ofReal_sub, ofReal_one] using tendsto_sub_one_mul_dedekindZeta_nhdsGT K
  have hx : Tendsto (fun x : ℝ => (x : ℂ) - 1) (𝓝[>] 1) (𝓝 (0 : ℂ)) := by
    simpa using hembed.sub (tendsto_const_nhds (x := (1 : ℂ)))
  have hleft := (hx.mul hd).mul (hA.tendsto.comp hembed)
  have hright := (hz.mul hz).mul (hB.tendsto.comp hembed)
  have hlim : Tendsto (fun x : ℝ => (((x : ℂ) - 1) * riemannZeta x) *
        (((x : ℂ) - 1) * riemannZeta x) * B x) (𝓝[>] 1) (𝓝 0) := by
    simp only [zero_mul] at hleft
    apply hleft.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx'
    simpa only [Function.comp_apply, mul_assoc, mul_left_comm, mul_comm] using
      congrArg (fun z => ((x : ℂ) - 1) * (((x : ℂ) - 1) * z)) (heq x hx')
  apply hB₁
  simpa only [one_mul] using tendsto_nhds_unique hright hlim

end OMA.AbelianERH

/- Euler comparison with finitely many omitted rational primes. Their local factors never
vanish in the positive half-plane. -/

namespace OMA.AbelianERH

open NumberField Complex Set
open scoped NumberField

private theorem omit_euler_factors {ι : Type*} [DecidableEq ι] {F : ι → ℂ} {a : ℂ}
    (h : HasProd (fun p => (F p)⁻¹) a) (B : Finset ι) (hne : ∀ p ∈ B, F p ≠ 0) :
    HasProd (fun p => if p ∈ B then 1 else (F p)⁻¹) (a * ∏ p ∈ B, F p) := by
  let g (p : ι) := if p ∈ B then F p else 1
  have hg' : HasProd g (∏ p ∈ B, g p) :=
    hasProd_prod_of_ne_finset_one fun p hp => if_neg hp
  have hg : HasProd g (∏ p ∈ B, F p) := by
    rwa [prod_congr rfl (fun p hp => (show g p = F p from if_pos hp))] at hg'
  apply (h.mul hg).congr_fun
  intro p
  by_cases hp : p ∈ B <;> simp [hp, g, hne]

private noncomputable def z4 {q : ℕ} (χ : DirichletCharacter ℂ q)
    (p : Nat.Primes) (s : ℂ) : ℂ :=
  (1 - (p.val : ℂ) ^ (-s)) * (1 - χ p.val * (p.val : ℂ) ^ (-s))

private theorem z13 {q : ℕ} (χ : DirichletCharacter ℂ q)
    (p : Nat.Primes) : Differentiable ℂ (z4 χ p) := by
  let : NeZero (p.val : ℂ) := ⟨Nat.cast_ne_zero.mpr p.property.ne_zero⟩
  unfold z4
  fun_prop

private theorem z9 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (p : Nat.Primes) {s : ℂ} (hpos : 0 < s.re) : z4 χ p s ≠ 0 := by
  apply mul_ne_zero _ (z16 χ p.property hpos)
  have h := z16 (1 : DirichletCharacter ℂ 1) p.property hpos
  simpa [Subsingleton.elim (p.val : ZMod 1) 1] using h

/-- Removing the finitely many unmatched local factors makes the Euler products agree on
the half-plane of convergence. -/
theorem z6 {K : Type*} [Field K] [NumberField K]
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (B : Finset Nat.Primes)
    (hgood : ∀ p ∉ B, ∀ w : ℂ, 1 < w.re → z1 K p w =
      (1 - (p.val : ℂ) ^ (-w)) * (1 - χ p.val * (p.val : ℂ) ^ (-w)))
    {w : ℂ} (hw : 1 < w.re) :
    dedekindZeta K w * (∏ p ∈ B, z1 K p w) =
      (riemannZeta w * χ.LFunction w) * ∏ p ∈ B,
        ((1 - (p.val : ℂ) ^ (-w)) * (1 - χ p.val * (p.val : ℂ) ^ (-w))) := by
  classical
  have hpos := lt_trans zero_lt_one hw
  have hchar : HasProd (fun p => (z4 χ p w)⁻¹)
      (riemannZeta w * χ.LFunction w) := by
    rw [χ.LFunction_eq_LSeries hw]
    apply ((riemannZeta_eulerProduct_hasProd hw).mul (χ.LSeries_eulerProduct_hasProd hw)).congr_fun
    intro p
    simp [z4, mul_comm]
  apply (omit_euler_factors (z14 K hw) B
    (fun p _ => z10 K p hpos)).unique
  apply (omit_euler_factors hchar B (fun p _ => z9 χ p hpos)).congr_fun
  intro p
  by_cases hp : p ∈ B
  · simp [hp]
  · simp [hp, hgood p hp w hw, z4]

theorem z26 {K : Type*} [Field K] [NumberField K]
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (B : Finset Nat.Primes)
    (hgood : ∀ p ∉ B, ∀ w : ℂ, 1 < w.re → z1 K p w =
      (1 - (p.val : ℂ) ^ (-w)) * (1 - χ p.val * (p.val : ℂ) ^ (-w)))
    {Z : ℂ → ℂ} (hZ : ERH.IsDedekindZeta K Z) {s : ℂ} (hs : s ≠ 1) :
    Z s * (∏ p ∈ B, z1 K p s) =
      (riemannZeta s * χ.LFunction s) * ∏ p ∈ B,
        ((1 - (p.val : ℂ) ^ (-s)) * (1 - χ p.val * (p.val : ℂ) ^ (-s))) := by
  classical
  apply z24 (Z := fun w => Z w * ∏ p ∈ B, z1 K p w)
    (W := fun w => (riemannZeta w * χ.LFunction w) * ∏ p ∈ B, z4 χ p w) _ _ _ hs
  · exact hZ.1.mul (DifferentiableOn.fun_finsetProd fun p _ =>
      (z7 K p).differentiableOn)
  · exact (analyticOn_riemannZeta.differentiableOn.mul (fun w hw =>
      (χ.differentiableAt_LFunction w (Or.inl hw)).differentiableWithinAt)).mul
        (DifferentiableOn.fun_finsetProd fun p _ => (z13 χ p).differentiableOn)
  · intro w hw
    rw [hZ.2 w hw]
    exact z6 χ B hgood hw

theorem z30 {K : Type*} [Field K] [NumberField K]
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (B : Finset Nat.Primes)
    (hgood : ∀ p ∉ B, ∀ w : ℂ, 1 < w.re → z1 K p w =
      (1 - (p.val : ℂ) ^ (-w)) * (1 - χ p.val * (p.val : ℂ) ^ (-w)))
    {Z : ℂ → ℂ} (hZ : ERH.IsDedekindZeta K Z) {s : ℂ} (hpos : 0 < s.re) (hs : s ≠ 1) :
    Z s = 0 ↔ riemannZeta s = 0 ∨ χ.LFunction s = 0 := by
  have heq := z26 χ B hgood hZ hs
  have hleft : (∏ p ∈ B, z1 K p s) ≠ 0 :=
    prod_ne_zero_iff.mpr fun p _ => z10 K p hpos
  have hright : (∏ p ∈ B, z4 χ p s) ≠ 0 :=
    prod_ne_zero_iff.mpr fun p _ => z9 χ p hpos
  calc
    Z s = 0 ↔ Z s * (∏ p ∈ B, z1 K p s) = 0 :=
      (mul_eq_zero.trans (or_iff_left hleft)).symm
    _ ↔ (riemannZeta s * χ.LFunction s) * (∏ p ∈ B, z4 χ p s) = 0 := by
      rw [heq]
      rfl
    _ ↔ _ := (mul_eq_zero.trans (or_iff_left hright)).trans mul_eq_zero

private theorem primitive_ne_one_of_good_factors {K : Type*} [Field K] [NumberField K]
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (B : Finset Nat.Primes)
    (hgood : ∀ p ∉ B, ∀ s : ℂ, z1 K p s =
      (1 - (p.val : ℂ) ^ (-s)) * (1 - χ p.val * (p.val : ℂ) ^ (-s))) : χ ≠ 1 := by
  rintro rfl
  have hq : q = 1 := ((DirichletCharacter.isPrimitive_def _).mp hχ).symm.trans
    (DirichletCharacter.conductor_one (R := ℂ) (n := q))
  subst q
  let χ : DirichletCharacter ℂ 1 := 1
  apply dedekind_no_double_riemann_pole K
    (A := fun s => ∏ p ∈ B, z1 K p s)
    (B := fun s => ∏ p ∈ B, z4 χ p s)
  · exact (Differentiable.fun_finsetProd fun p _ => z7 K p).continuous.continuousAt
  · exact (Differentiable.fun_finsetProd fun p _ => z13 χ p).continuous.continuousAt
  · exact prod_ne_zero_iff.mpr fun p _ => z9 χ p (by norm_num)
  · intro s hs
    simpa only [DirichletCharacter.LFunction_modOne_eq, z4, χ] using
      (z6 χ B (fun p hp w _ => hgood p hp w) hs)

/-- The primitive quadratic character agrees with the splitting law at every prime outside a
finite set. The construction uses a square-root generator and its finite order index. -/
theorem quadratic_good_local_factors (K : Type*) [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 2) :
    ∃ (q : ℕ) (_ : NeZero q) (χ : DirichletCharacter ℂ q), χ.IsPrimitive ∧ χ.IsQuadratic ∧ χ ≠ 1 ∧
      ∃ B : Finset Nat.Primes, ∀ p ∉ B, ∀ s : ℂ, z1 K p s =
        (1 - (p.val : ℂ) ^ (-s)) * (1 - χ p.val * (p.val : ℂ) ^ (-s)) := by
  classical
  obtain ⟨D, θ, hD, hθ, hindex⟩ := quadratic_generator K hd
  let m := 4 * D.natAbs
  let : NeZero m := ⟨Nat.mul_ne_zero (by decide) (Int.natAbs_ne_zero.mpr hD)⟩
  let χ : DirichletCharacter ℂ m := z8 D hD
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  let B := z15 (m * RingOfIntegers.exponent θ)
  have hgood (p : Nat.Primes) (hp : p ∉ B) (w : ℂ) : z1 K p w =
      (1 - (p.val : ℂ) ^ (-w)) * (1 - χ.primitiveCharacter p.val * (p.val : ℂ) ^ (-w)) := by
    have hp' : ¬ p.val ∣ m * RingOfIntegers.exponent θ := by
      intro h
      apply hp
      exact mem_subtype.mpr (Nat.mem_primeFactors.mpr ⟨p.property, h,
        Nat.mul_ne_zero (NeZero.ne m) hindex⟩)
    have hm : ¬ p.val ∣ m := fun h => hp' (dvd_mul_of_dvd_left h _)
    have hcop := p.property.coprime_iff_not_dvd.mpr hm
    have hval : χ.primitiveCharacter p.val = χ p.val := by
      simpa using χ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr hcop)
    rw [hval]
    exact squareRoot_localPolynomial hD θ hθ p hm (fun h => hp' (dvd_mul_of_dvd_right h _)) w
  exact ⟨χ.conductor, inferInstance, χ.primitiveCharacter, χ.primitiveCharacter_isPrimitive,
    primitiveCharacter_isQuadratic χ (discriminantChar_isQuadratic D hD),
    primitive_ne_one_of_good_factors χ.primitiveCharacter χ.primitiveCharacter_isPrimitive B hgood,
    B, hgood⟩

/-- Every quadratic number field has one primitive quadratic character whose zeros, together
with the Riemann zeros, are precisely the Dedekind zeros in the positive half-plane off 1. -/
theorem z27 (K : Type*) [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 2) :
    ∃ (q : ℕ) (_ : NeZero q) (χ : DirichletCharacter ℂ q), χ.IsPrimitive ∧ χ.IsQuadratic ∧ χ ≠ 1 ∧
      ∀ Z : ℂ → ℂ, ERH.IsDedekindZeta K Z → ∀ s : ℂ, 0 < s.re → s ≠ 1 →
        (Z s = 0 ↔ riemannZeta s = 0 ∨ χ.LFunction s = 0) := by
  obtain ⟨q, hq, χ, hχ, hquad, hnon, B, hgood⟩ := quadratic_good_local_factors K hd
  exact ⟨q, hq, χ, hχ, hquad, hnon, fun _ hZ _ hpos hs =>
    z30 χ B (fun p hp s _ => hgood p hp s) hZ hpos hs⟩

end OMA.AbelianERH

/- Transfer to a primitive Dirichlet zero for the union of the field families. -/

namespace OMA.AbelianERH

open NumberField

theorem degree_one_continuation (K : Type*) [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 1) : ERH.IsDedekindZeta K riemannZeta :=
  ⟨analyticOn_riemannZeta.differentiableOn, fun _ hs => (degree_one_factorization K hd hs).symm⟩

/-- Each zero in the positive half-plane away from the pole for a number field of degree at
most two or a full cyclotomic field is a zero of a primitive Dirichlet L-function. -/
theorem covered_field_zero_transfer (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K ≤ 2 ∨ ∃ n : ℕ, 0 < n ∧ IsCyclotomicExtension {n} ℚ K)
    (Z : ℂ → ℂ) (hZ : ERH.IsDedekindZeta K Z) (s : ℂ)
    (hpos : 0 < s.re) (hs : s ≠ 1) (hz : Z s = 0) :
    ∃ (q : ℕ) (_ : NeZero q) (χ : DirichletCharacter ℂ q), χ.IsPrimitive ∧ χ.LFunction s = 0 := by
  have hr (h : riemannZeta s = 0) :
      ∃ (q : ℕ) (_ : NeZero q) (χ : DirichletCharacter ℂ q), χ.IsPrimitive ∧ χ.LFunction s = 0 :=
    ⟨1, inferInstance, 1, DirichletCharacter.isPrimitive_one_level_one, by simpa using h⟩
  rcases hK with hdeg | ⟨n, hn, hcyc⟩
  · have hposdeg : 0 < Module.finrank ℚ K := Module.finrank_pos
    rcases (show Module.finrank ℚ K = 1 ∨ Module.finrank ℚ K = 2 by omega) with hd | hd
    · exact hr ((continuation_unique hZ (degree_one_continuation K hd) hs).symm.trans hz)
    · obtain ⟨q, hq, χ, hχ, _, _, hcrit⟩ := z27 K hd
      rcases (hcrit Z hZ s hpos hs).mp hz with h | h
      · exact hr h
      · exact ⟨q, hq, χ, hχ, h⟩
  · let : NeZero n := ⟨hn.ne'⟩
    obtain ⟨χ, hχ⟩ := (cyclotomic_zero_iff n K hZ hpos hs).mp hz
    exact ⟨χ.conductor, ⟨χ.conductor_ne_zero⟩, χ.primitiveCharacter, χ.primitiveCharacter_isPrimitive, hχ⟩

end OMA.AbelianERH

theorem OMA.solution : OMA.R_ERH_extended_riemann_hypothesis_R2.H1 := by
  intro K _ _ hK Z hZ s hpos hs hz
  exact OMA.AbelianERH.covered_field_zero_transfer K hK Z hZ s hpos hs hz
