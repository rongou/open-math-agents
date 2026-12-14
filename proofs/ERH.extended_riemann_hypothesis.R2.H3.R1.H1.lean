import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H3_R1

/-!
# Zeros of Dedekind continuations in cyclotomic subfields

Credit: @deepqntm.

A rational cyclotomic embedding identifies the field with an intermediate field.
Away from the primes dividing the cyclotomic level, its local Euler polynomial is
the product over the characters trivial on the fixing subgroup. The exceptional
Euler factors and the change-of-level factors are nonzero in the positive half-plane.
The identity theorem therefore transfers each zero away from the pole to the
L-function of a primitive character.

The prime-ideal Euler product and the finite root-product identity are adapted from
the sources credited below. The quotient-character, splitting and subfield-factorization
arguments are taken from the ERH arithmetic follow-up. The Apache-2.0 license for
the adapted third-party material is reproduced at the end of the file.
-/

/- Prime-ideal Euler product, adapted from the merged proof of
`Erdos436.erdos_436.variants.ge_four.R1.H2` in this repository. The original authors
credit Chris Birkbeck, Riccardo Brasca and the contributors to chebotarev-density
(commit a00054a0e6bbc394b0e81de750db0cd2efc8bd88) and flt-regular-bernoulli,
under Apache-2.0. We retain the convergence statement before passing to the product. -/
noncomputable section

open NumberField
open scoped Topology nonZeroDivisors

namespace Chebotarev

section NumberFieldEulerProduct

variable (L : Type*) [Field L] [NumberField L]

abbrev q54 : Type _ := {I : Ideal (𝓞 L) // I ≠ ⊥}

noncomputable def q33 (n : ℕ) : ℕ :=
  Nat.card {I : q54 L // Ideal.absNorm I.1 = n}

lemma q25 : q33 L 0 = 0 := by
  unfold q33
  rw [Nat.card_eq_zero]
  exact Or.inl ⟨fun ⟨⟨I, hI⟩, hnorm⟩ ↦ hI (Ideal.absNorm_eq_zero_iff.mp hnorm)⟩

lemma q1 {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta L s =
      ∑' n : ℕ, (q33 L n : ℂ) * (n : ℂ) ^ (-s) := by
  unfold NumberField.dedekindZeta LSeries
  refine tsum_congr fun n ↦ ?_
  unfold LSeries.term
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
    simp [q25, Complex.zero_cpow (neg_ne_zero.mpr hs0)]
  · simp only [hn.ne', ↓reduceIte]
    rw [Complex.cpow_neg, div_eq_mul_inv]
    congr 1
    unfold q33
    have hequiv : {I : Ideal (𝓞 L) // Ideal.absNorm I = n} ≃
        {I : q54 L // Ideal.absNorm I.1 = n} := by
      refine {
        toFun := fun ⟨I, hI⟩ ↦ ⟨⟨I, ?_⟩, hI⟩
        invFun := fun ⟨⟨I, _⟩, hI⟩ ↦ ⟨I, hI⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
      intro h
      rw [h, Ideal.absNorm_bot] at hI
      lia
    exact_mod_cast Nat.card_congr hequiv

lemma q11 :
    (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (q33 L k : ℝ))
      =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ)) := by
  classical
  have h_finite : ∀ (b : ℕ), {I : q54 L | Ideal.absNorm I.1 = b}.Finite := fun b ↦
    Set.Finite.preimage (f := fun I : q54 L ↦ I.1) (fun _ _ _ _ ↦ Subtype.ext)
      (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 L) b)
  have h_sum_card : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, q33 L k =
      Nat.card {I : q54 L // Ideal.absNorm I.1 ≤ n} := fun n ↦ by
    have key := Finset.card_preimage_eq_sum_card_image_eq (f := fun I : q54 L ↦
      Ideal.absNorm I.1) (s := Finset.Icc 1 n) (fun b _ ↦ h_finite b)
    rw [show ((fun I : q54 L ↦ Ideal.absNorm I.1) ⁻¹' ↑(Finset.Icc 1 n)) =
        {I : q54 L | Ideal.absNorm I.1 ≤ n} by
      ext ⟨I, hI⟩
      simp only [Set.mem_preimage, Finset.coe_Icc, Set.mem_Icc, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.2, fun h ↦
        ⟨Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hI), h⟩⟩] at key
    exact key.symm
  have h_card_bridge : ∀ n : ℕ,
      Nat.card {I : q54 L // Ideal.absNorm I.1 ≤ n} =
      Nat.card {I : (Ideal (𝓞 L))⁰ // ((Ideal.absNorm I.1 : ℕ) : ℝ) ≤ (n : ℝ)} :=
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

lemma q0 {s : ℂ} (hs : 1 < s.re) :
    Summable fun n : ℕ ↦ ‖(q33 L n : ℂ) * (n : ℂ) ^ (-s)‖ := by
  classical
  have h_lss : LSeriesSummable (fun n : ℕ ↦ ((q33 L n : ℝ) : ℂ)) s :=
    LSeriesSummable_of_sum_norm_bigO_and_nonneg
      (f := fun n ↦ (q33 L n : ℝ))
      (q11 L) (fun _ ↦ Nat.cast_nonneg _) zero_le_one
      (by exact_mod_cast hs)
  have h_term_eq : LSeries.term (fun n : ℕ ↦ ((q33 L n : ℝ) : ℂ)) s =
      fun n ↦ (q33 L n : ℂ) * (n : ℂ) ^ (-s) := by
    funext n
    simp only [LSeries.term]
    split_ifs with hn
    · subst hn
      simp [q25]
    · simp [Complex.cpow_neg, div_eq_mul_inv]
  exact (h_term_eq ▸ h_lss :
    Summable fun n ↦ (q33 L n : ℂ) * (n : ℂ) ^ (-s)).norm

private noncomputable def q52 {ι : Type*} [DecidableEq ι] (a : ι) (s : Finset ι)
    (ha : a ∉ s) : ({i // i ∈ insert a s} → ℕ) ≃ ℕ × ({i // i ∈ s} → ℕ) :=
  ((Finset.subtypeInsertEquivOption ha).arrowCongr (Equiv.refl ℕ)).trans Equiv.piOptionEquivProd

@[simp] private lemma insertPiEquiv_fst {ι : Type*} [DecidableEq ι] (a : ι) (s : Finset ι)
    (ha : a ∉ s) (e : {i // i ∈ insert a s} → ℕ) :
    (q52 a s ha e).1 = e ⟨a, Finset.mem_insert_self a s⟩ := rfl

@[simp] private lemma insertPiEquiv_snd {ι : Type*} [DecidableEq ι] (a : ι) (s : Finset ι)
    (ha : a ∉ s) (e : {i // i ∈ insert a s} → ℕ) (i : {i // i ∈ s}) :
    (q52 a s ha e).2 i = e ⟨i.1, Finset.mem_insert_of_mem i.2⟩ := rfl

private lemma q45 {ι : Type*} [DecidableEq ι] (g : ι → ℂ) (a : ι) (s : Finset ι)
    (ha : a ∉ s) (e : {i // i ∈ insert a s} → ℕ) :
    ∏ i ∈ (insert a s).attach, g i.1 ^ e i =
      g a ^ (q52 a s ha e).1 *
        ∏ i ∈ s.attach, g i.1 ^ (q52 a s ha e).2 i := by
  rw [insertPiEquiv_fst]
  conv_rhs => rw [show (∏ i ∈ s.attach, g i.1 ^ (q52 a s ha e).2 i)
    = ∏ i ∈ s.attach, g i.1 ^ e ⟨i.1, Finset.mem_insert_of_mem i.2⟩ from
    Finset.prod_congr rfl fun i _ ↦ by rw [insertPiEquiv_snd]]
  rw [Finset.attach_insert, Finset.prod_insert, Finset.prod_image]
  · exact fun x _ y _ h ↦ Subtype.ext (Subtype.mk.inj h)
  · simpa only [Finset.mem_image, Finset.mem_attach, Subtype.mk.injEq, true_and,
      Subtype.exists, exists_prop, exists_eq_right] using ha

private lemma q3 {ι : Type*} (g : ι → ℂ)
    (hg : ∀ i, ‖g i‖ < 1) (s : Finset ι) :
    (Summable fun e : {i // i ∈ s} → ℕ ↦ ‖∏ i ∈ s.attach, g i.1 ^ e i‖) ∧
      HasSum (fun e : {i // i ∈ s} → ℕ ↦ ∏ i ∈ s.attach, g i.1 ^ e i)
        (∏ i ∈ s, (1 - g i)⁻¹) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty]
    refine ⟨?_, ?_⟩
    · have h1 : (fun e : {i // i ∈ (∅ : Finset ι)} → ℕ ↦ ‖∏ i ∈ Finset.attach ∅, g i.1 ^ e i‖)
          = fun _ ↦ (1 : ℝ) := by
        funext e
        simp [Finset.attach_empty]
      rw [h1]
      exact (hasSum_unique (fun _ : {i // i ∈ (∅ : Finset ι)} → ℕ ↦ (1 : ℝ))).summable
    · have h1 : (fun e : {i // i ∈ (∅ : Finset ι)} → ℕ ↦ ∏ i ∈ Finset.attach ∅, g i.1 ^ e i)
          = fun _ ↦ (1 : ℂ) := by
        funext e
        simp [Finset.attach_empty]
      rw [h1]
      exact hasSum_unique (fun _ : {i // i ∈ (∅ : Finset ι)} → ℕ ↦ (1 : ℂ))
  | insert a s ha ih =>
    obtain ⟨ihsum, ihhas⟩ := ih
    rw [Finset.prod_insert ha]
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
              ‖g a ^ x.1 * ∏ i ∈ s.attach, g i.1 ^ x.2 i‖) ∘ q52 a s ha := by
        funext e
        rw [Function.comp_apply, q45 g a s ha e]
      rw [heq]
      exact (q52 a s ha).summable_iff.mpr hHsum
    · have heq : (fun e : {i // i ∈ insert a s} → ℕ ↦ ∏ i ∈ (insert a s).attach, g i.1 ^ e i)
          = (fun x : ℕ × ({i // i ∈ s} → ℕ) ↦
              g a ^ x.1 * ∏ i ∈ s.attach, g i.1 ^ x.2 i) ∘ q52 a s ha := by
        funext e
        rw [Function.comp_apply, q45 g a s ha e]
      rw [heq]
      exact (q52 a s ha).hasSum_iff.mpr hHhas

private lemma q43 {ι : Type*} (S : Finset ι) (m : ι → ℕ) (z : ℂ) :
    (∏ i ∈ S, (m i : ℂ) ^ z) = ((∏ i ∈ S, m i : ℕ) : ℂ) ^ z := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, Nat.cast_mul,
      Complex.natCast_mul_natCast_cpow]

lemma q21 {s : ℂ} (hs : 1 < s.re)
    (𝔭 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) :
    ‖(Ideal.absNorm 𝔭.1 : ℂ) ^ (-s)‖ < 1 := by
  have hne0 : Ideal.absNorm 𝔭.1 ≠ 0 := fun h ↦ 𝔭.2.2 (Ideal.absNorm_eq_zero_iff.mp h)
  have hne1 : Ideal.absNorm 𝔭.1 ≠ 1 := fun h ↦ 𝔭.2.1.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  have h2 : 2 ≤ Ideal.absNorm 𝔭.1 := by lia
  rw [Complex.norm_natCast_cpow_of_pos (by lia), Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast h2.trans_lt' one_lt_two) (by linarith)

theorem q14
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (e : S → ℕ) :
    Ideal.absNorm (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭) =
      ∏ 𝔭 ∈ S.attach, Ideal.absNorm 𝔭.1.1 ^ e 𝔭 := by
  rw [map_prod]
  exact Finset.prod_congr rfl fun 𝔭 _ ↦ map_pow Ideal.absNorm 𝔭.1.1 (e 𝔭)

theorem q2 {s : ℂ}
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (e : S → ℕ) :
    (∏ 𝔭 ∈ S.attach, (Ideal.absNorm 𝔭.1.1 : ℂ) ^ (-(e 𝔭 : ℂ) * s)) =
      (Ideal.absNorm (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭) : ℂ) ^ (-s) := by
  have hinner : ∀ 𝔭 ∈ S.attach,
      (Ideal.absNorm 𝔭.1.1 : ℂ) ^ (-(e 𝔭 : ℂ) * s) =
        ((Ideal.absNorm 𝔭.1.1 ^ e 𝔭 : ℕ) : ℂ) ^ (-s) := fun 𝔭 _ ↦ by
    rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul]
    ring_nf
  rw [Finset.prod_congr rfl hinner, q43, q14]

private instance instFiniteAbsNormFiber (n : ℕ) :
    Finite {I : q54 L // Ideal.absNorm I.1 = n} :=
  Set.Finite.to_subtype <| Set.Finite.of_finite_image (f := fun I : q54 L ↦ I.1)
    ((Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 L) n).subset (by rintro _ ⟨⟨I, _⟩, rfl, rfl⟩; rfl))
    (fun _ _ _ _ ↦ Subtype.ext)

private lemma q41 {M : Type*} [AddCommGroup M] [TopologicalSpace M] [T2Space M]
    [IsTopologicalAddGroup M] (n : ℕ) (g : ℕ → M) :
    (∑' y : {I : q54 L // Ideal.absNorm I.1 = n}, g (Ideal.absNorm y.1.1))
      = q33 L n • g n :=
  (tsum_congr fun y : {I : q54 L // Ideal.absNorm I.1 = n} ↦ by rw [y.2]).trans
    (tsum_const (g n))

theorem q10 {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun I : q54 L ↦ (Ideal.absNorm I.1 : ℂ) ^ (-s))
      (NumberField.dedekindZeta L s) := by
  classical
  set e := Equiv.sigmaFiberEquiv (fun I : q54 L ↦ Ideal.absNorm I.1)
  have hval : ∀ n : ℕ, (∑' y : {I : q54 L // Ideal.absNorm I.1 = n},
      (Ideal.absNorm (y.1).1 : ℂ) ^ (-s)) = (q33 L n : ℂ) * (n : ℂ) ^ (-s) :=
    fun n ↦ by rw [q41 L n fun k ↦ (k : ℂ) ^ (-s), nsmul_eq_mul]
  have hnorm : ∀ n : ℕ, (∑' y : {I : q54 L // Ideal.absNorm I.1 = n},
      ‖(Ideal.absNorm (y.1).1 : ℂ) ^ (-s)‖) = ‖(q33 L n : ℂ) * (n : ℂ) ^ (-s)‖ :=
    fun n ↦ by
      rw [q41 L n fun k ↦ ‖(k : ℂ) ^ (-s)‖, nsmul_eq_mul, norm_mul,
        Complex.norm_natCast]
  have hsummable : Summable fun I : q54 L ↦ ‖(Ideal.absNorm I.1 : ℂ) ^ (-s)‖ := by
    rw [← e.summable_iff]
    refine (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨fun _ ↦ Summable.of_finite, ?_⟩
    exact (q0 L hs).congr fun n ↦ (hnorm n).symm
  have hsummable_sigma : Summable fun p : Σ n, {I : q54 L // Ideal.absNorm I.1 = n} ↦
      (Ideal.absNorm (e p).1 : ℂ) ^ (-s) :=
    (e.summable_iff (f := fun I : q54 L ↦ (Ideal.absNorm I.1 : ℂ) ^ (-s))).mpr
      hsummable.of_norm
  have hval_sum : (∑' I : q54 L, (Ideal.absNorm I.1 : ℂ) ^ (-s))
      = NumberField.dedekindZeta L s := by
    rw [q1 L hs,
      ← e.tsum_eq (fun I ↦ (Ideal.absNorm I.1 : ℂ) ^ (-s)), hsummable_sigma.tsum_sigma]
    exact tsum_congr hval
  exact hval_sum ▸ hsummable.of_norm.hasSum

open UniqueFactorizationMonoid in

private theorem q22
    (𝔭 𝔮 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (n : ℕ) :
    factorization (𝔭.1 ^ n) 𝔮.1 = if 𝔮 = 𝔭 then n else 0 := by
  rw [factorization_pow, Finsupp.smul_apply, smul_eq_mul, factorization_eq_count,
    normalizedFactors_irreducible (Ideal.prime_of_isPrime 𝔭.2.2 𝔭.2.1).irreducible,
    normalize_eq, Multiset.count_singleton]
  split_ifs <;> simp_all [Subtype.ext_iff]

open UniqueFactorizationMonoid in

private theorem q7
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})
    (e : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} → ℕ)
    (𝔮 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) :
    factorization (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭.1) 𝔮.1 =
      ∑ 𝔭 ∈ S.attach, factorization (𝔭.1.1 ^ e 𝔭.1) 𝔮.1 := by
  classical
  induction S using Finset.induction with
  | empty => rw [Finset.attach_empty, Finset.prod_empty, Finset.sum_empty, factorization_one,
      Finsupp.coe_zero, Pi.zero_apply]
  | insert a s ha ih =>
    rw [Finset.attach_insert, Finset.prod_insert, Finset.sum_insert,
      factorization_mul (pow_ne_zero _ a.2.2)
        (Finset.prod_ne_zero_iff.mpr (fun 𝔭 _ ↦ pow_ne_zero _ 𝔭.1.2.2)), Finsupp.add_apply,
      Finset.prod_image (fun x _ y _ h ↦ Subtype.ext (by simpa using h)),
      Finset.sum_image (fun x _ y _ h ↦ Subtype.ext (by simpa using h)), ih] <;>
    · rw [Finset.mem_image]
      rintro ⟨x, -, hx⟩
      exact ha ((Subtype.mk.inj hx) ▸ x.2)

open UniqueFactorizationMonoid in

private theorem q17
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})
    (e : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} → ℕ)
    (𝔮 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) :
    factorization (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭.1) 𝔮.1 = if 𝔮 ∈ S then e 𝔮 else 0 := by
  classical
  rw [q7 L S e 𝔮]
  simp_rw [q22 L]
  by_cases h𝔮 : 𝔮 ∈ S
  · rw [if_pos h𝔮, Finset.sum_eq_single (⟨𝔮, h𝔮⟩ : {x // x ∈ S})]
    · rw [if_pos rfl]
    · rintro b _ hb
      rw [if_neg (fun h ↦ hb (Subtype.ext h.symm))]
    · exact fun h ↦ absurd (Finset.mem_attach S _) h
  · rw [if_neg h𝔮, Finset.sum_eq_zero]
    rintro ⟨b, hb⟩ -
    rw [if_neg (fun h : 𝔮 = b ↦ h𝔮 (h.symm ▸ hb))]

open UniqueFactorizationMonoid in

private noncomputable def q50 (𝔞 : q54 L) :
    Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} :=
  (normalizedFactors 𝔞.1).toFinset.attach.map
    (⟨fun p : {x // x ∈ (normalizedFactors 𝔞.1).toFinset} ↦ (⟨p.1, by
        have hp := p.2
        rw [Multiset.mem_toFinset] at hp
        exact ⟨Ideal.isPrime_of_prime (prime_of_normalized_factor p.1 hp),
          (prime_of_normalized_factor p.1 hp).ne_zero⟩⟩ :
        {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}),
      fun a b h ↦ Subtype.ext (congrArg
        (fun x : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦ (x : Ideal (𝓞 L))) h)⟩ :
      {x // x ∈ (normalizedFactors 𝔞.1).toFinset} ↪ {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})

open UniqueFactorizationMonoid in

private theorem q39 (𝔞 : q54 L) (p : Ideal (𝓞 L))
    (hp : p ∈ normalizedFactors 𝔞.1) :
    ∃ 𝔭 ∈ q50 L 𝔞, 𝔭.1 = p := by
  refine ⟨⟨p, ⟨Ideal.isPrime_of_prime (prime_of_normalized_factor p hp),
      (prime_of_normalized_factor p hp).ne_zero⟩⟩, ?_, rfl⟩
  rw [q50, Finset.mem_map]
  exact ⟨⟨p, by rwa [Multiset.mem_toFinset]⟩, Finset.mem_attach _ _, rfl⟩

open UniqueFactorizationMonoid in
private theorem q23
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (f : S →₀ ℕ) (𝔮 : S) :
    factorization (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ f 𝔭) 𝔮.1.1 = f 𝔮 := by
  classical
  have hprod : (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ (fun q ↦ if h : q ∈ S then f ⟨q, h⟩ else 0) 𝔭.1)
      = ∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ f 𝔭 :=
    Finset.prod_congr rfl fun 𝔭 _ ↦ by simp only [dif_pos 𝔭.2]
  rw [← hprod, q17 L S
    (fun q ↦ if h : q ∈ S then f ⟨q, h⟩ else 0) 𝔮.1, if_pos 𝔮.2, dif_pos 𝔮.2]

open UniqueFactorizationMonoid in
private theorem q32 (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})
    (𝔞 : q54 L) (hsupp : ∀ p ∈ normalizedFactors 𝔞.1, ∃ 𝔭 ∈ S, 𝔭.1 = p) :
    (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ (normalizedFactors 𝔞.1).count 𝔭.1.1) = 𝔞.1 := by
  classical
  rw [show (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ (normalizedFactors 𝔞.1).count 𝔭.1.1)
      = ∏ p ∈ S.image (fun 𝔭 ↦ 𝔭.1), p ^ (normalizedFactors 𝔞.1).count p by
    rw [Finset.prod_image (fun x _ y _ h ↦ Subtype.ext h), ← Finset.prod_attach S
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

private theorem q36 (w : Ideal (𝓞 L) → ℂ) (hw_one : w ⊤ = 1)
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
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        hw_mul (pow_ne_zero _ a.1.2.2)
          (Finset.prod_ne_zero_iff.mpr (fun 𝔭 _ ↦ pow_ne_zero _ 𝔭.1.2.2)),
        wpow a.1.1 a.1.2.2, ih]
  exact key S.attach

private theorem q9 {s : ℂ} (hs : 1 < s.re)
    (w : Ideal (𝓞 L) → ℂ) (hw_one : w ⊤ = 1)
    (hw_mul : ∀ {𝔞 𝔟 : Ideal (𝓞 L)}, 𝔞 ≠ ⊥ → 𝔟 ≠ ⊥ → w (𝔞 * 𝔟) = w 𝔞 * w 𝔟)
    (hw_norm : ∀ 𝔞, ‖w 𝔞‖ ≤ 1)
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})
    (idealOfExp : (S →₀ ℕ) → q54 L)
    (hidealOfExp : ∀ e : S →₀ ℕ,
      (idealOfExp e).1 = ∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭)
    (hinj : Function.Injective idealOfExp) :
    (∏ 𝔭 ∈ S, (1 - w 𝔭.1 * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹)
      = ∑' 𝔞 : Set.range idealOfExp,
          w 𝔞.1.1 * (Ideal.absNorm 𝔞.1.1 : ℂ) ^ (-s) := by
  classical
  have hg : ∀ 𝔭 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      ‖w 𝔭.1 * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s)‖ < 1 := fun 𝔭 ↦
    ((norm_mul_le_of_le (hw_norm _) le_rfl).trans_eq (one_mul _)).trans_lt
      (q21 L hs 𝔭)
  have hHS := (q3
    (fun 𝔭 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
      w 𝔭.1 * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s)) hg S).2
  have hsummand : ∀ e : S →₀ ℕ,
      (∏ 𝔭 ∈ S.attach, (w 𝔭.1.1 * (Ideal.absNorm 𝔭.1.1 : ℂ) ^ (-s)) ^ e 𝔭)
        = w (idealOfExp e).1 * (Ideal.absNorm (idealOfExp e).1 : ℂ) ^ (-s) := fun e ↦ by
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib,
      show (∏ 𝔭 ∈ S.attach, ((Ideal.absNorm 𝔭.1.1 : ℂ) ^ (-s)) ^ e 𝔭)
        = ∏ 𝔭 ∈ S.attach, (Ideal.absNorm 𝔭.1.1 : ℂ) ^ (-(e 𝔭 : ℂ) * s) from
      Finset.prod_congr rfl fun 𝔭 _ ↦ by
        rw [← Complex.cpow_nat_mul]
        ring_nf,
      q2 L S (fun 𝔭 ↦ e 𝔭),
      ← q36 L w hw_one hw_mul S (fun 𝔭 ↦ e 𝔭), hidealOfExp e]
  have hHS' : HasSum
      (fun e : S →₀ ℕ ↦ w (idealOfExp e).1 * (Ideal.absNorm (idealOfExp e).1 : ℂ) ^ (-s))
      (∏ 𝔭 ∈ S, (1 - w 𝔭.1 * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹) := by
    have hbase := (Finsupp.equivFunOnFinite (α := S) (M := ℕ)).hasSum_iff.mpr hHS
    refine hbase.congr_fun fun e ↦ ?_
    simp only [Function.comp_apply, Finsupp.equivFunOnFinite_apply]
    exact (hsummand e).symm
  rw [← hHS'.tsum_eq]
  exact (tsum_range
    (fun 𝔞 : q54 L ↦ w 𝔞.1 * (Ideal.absNorm 𝔞.1 : ℂ) ^ (-s)) hinj).symm

open UniqueFactorizationMonoid in

theorem q18 {s : ℂ} (hs : 1 < s.re)
    (w : Ideal (𝓞 L) → ℂ) (hw_one : w ⊤ = 1)
    (hw_mul : ∀ {𝔞 𝔟 : Ideal (𝓞 L)}, 𝔞 ≠ ⊥ → 𝔟 ≠ ⊥ → w (𝔞 * 𝔟) = w 𝔞 * w 𝔟)
    (hw_norm : ∀ 𝔞, ‖w 𝔞‖ ≤ 1) :
    HasProd (fun 𝔭 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
        (1 - w 𝔭.1 * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹)
      (∑' 𝔞 : q54 L, w 𝔞.1 * (Ideal.absNorm 𝔞.1 : ℂ) ^ (-s)) := by
  classical
  set P := {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}
  set Dw : q54 L → ℂ := fun 𝔞 ↦ w 𝔞.1 * (Ideal.absNorm 𝔞.1 : ℂ) ^ (-s) with hDw
  set idealOfExp : (S : Finset P) → (S →₀ ℕ) → q54 L :=
    fun S e ↦ ⟨∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭,
      Finset.prod_ne_zero_iff.mpr (fun 𝔭 _ ↦ pow_ne_zero _ 𝔭.1.2.2)⟩ with hidealOfExp
  have hnormD : Summable fun 𝔞 : q54 L ↦ ‖Dw 𝔞‖ := by
    refine ((q10 L hs).summable.norm).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun 𝔞 ↦ ?_)
    rw [hDw]
    exact (norm_mul_le_of_le (hw_norm _) le_rfl).trans_eq (one_mul _)
  have hinj : ∀ S : Finset P, Function.Injective (idealOfExp S) := by
    intro S e e' h
    rw [hidealOfExp, Subtype.mk.injEq] at h
    ext 𝔮
    rw [← q23 L S e 𝔮, ← q23 L S e' 𝔮, h]
  have hmem : ∀ (S : Finset P) (𝔞 : q54 L),
      (∀ p ∈ normalizedFactors 𝔞.1, ∃ 𝔭 ∈ S, 𝔭.1 = p) →
      𝔞 ∈ Set.range (idealOfExp S) := by
    intro S 𝔞 hsupp
    refine ⟨Finsupp.onFinset S.attach
      (fun 𝔭 ↦ (normalizedFactors 𝔞.1).count 𝔭.1.1) (by simp), ?_⟩
    rw [hidealOfExp, Subtype.ext_iff]
    simpa only [Finsupp.onFinset_apply] using q32 L S 𝔞 hsupp
  have hpartial : ∀ S : Finset P,
      (∏ 𝔭 ∈ S, (1 - w 𝔭.1 * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹)
        = ∑' 𝔞 : Set.range (idealOfExp S), Dw 𝔞.1 := by
    intro S
    exact q9 L hs w hw_one hw_mul hw_norm S (idealOfExp S)
      (fun e ↦ rfl) (hinj S)
  rw [HasProd, SummationFilter.unconditional, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨F, hF⟩ := ((tendsto_tsum_compl_atTop_zero (fun 𝔞 ↦ ‖Dw 𝔞‖)).eventually
    (gt_mem_nhds hε)).exists
  refine ⟨F.biUnion (q50 L), fun S hS ↦ ?_⟩
  have hF_sub : ∀ 𝔞 ∈ F, 𝔞 ∈ Set.range (idealOfExp S) := by
    intro 𝔞 h𝔞F
    refine hmem S 𝔞 fun p hp ↦ ?_
    obtain ⟨𝔭, h𝔭, rfl⟩ := q39 L 𝔞 p hp
    exact ⟨𝔭, hS (Finset.mem_biUnion.mpr ⟨𝔞, h𝔞F, h𝔭⟩), rfl⟩
  rw [dist_eq_norm, hpartial S]
  have hsplit : ∑' 𝔞 : q54 L, Dw 𝔞 =
      (∑' 𝔞 : Set.range (idealOfExp S), Dw 𝔞.1) +
        ∑' 𝔞 : ↥(Set.range (idealOfExp S))ᶜ, Dw 𝔞.1 :=
    (hnormD.of_norm.tsum_subtype_add_tsum_subtype_compl _).symm
  rw [hsplit, sub_add_cancel_left, norm_neg]
  refine (norm_tsum_le_tsum_norm (hnormD.subtype _)).trans_lt ?_
  refine lt_of_le_of_lt ?_ hF
  refine (hnormD.subtype _).tsum_le_tsum_of_inj
    (fun 𝔞 : ↥(Set.range (idealOfExp S))ᶜ ↦
      (⟨𝔞.1, fun h ↦ 𝔞.2 (hF_sub 𝔞.1 h)⟩ : {x // x ∉ F}))
    (fun x y h ↦ Subtype.ext (congrArg (fun z : {x // x ∉ F} ↦ (z : q54 L)) h))
    (fun _ _ ↦ norm_nonneg _) (fun _ ↦ le_rfl) (hnormD.subtype _)

open UniqueFactorizationMonoid in

theorem dedekindZeta_hasProd_primeIdeal {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun P : {I : Ideal (𝓞 L) // I.IsPrime ∧ I ≠ ⊥} ↦
      (1 - (Ideal.absNorm P.1 : ℂ) ^ (-s))⁻¹) (NumberField.dedekindZeta L s) := by
  simpa only [one_mul, (q10 L hs).tsum_eq] using
    q18 L hs (fun _ ↦ 1) (by simp) (by simp) (by simp)

end NumberFieldEulerProduct
end Chebotarev
end

namespace OMA.AbelianERH

open Complex Filter Set NumberField
open scoped Topology NumberField

/-- The extra Euler factors of an induced character have no zeros on the open right half-plane. -/
theorem q27 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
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

theorem q8 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    [NeZero χ.conductor] {s : ℂ} (hpos : 0 < s.re) (hs : s ≠ 1) :
    χ.LFunction s = 0 ↔ χ.primitiveCharacter.LFunction s = 0 := by
  have h := DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter
    (s := s) (Or.inr hs)
  rw [χ.changeLevel_primitiveCharacter] at h
  rw [h, mul_eq_zero]
  exact or_iff_left (Finset.prod_ne_zero_iff.mpr fun p hp =>
    q27 χ.primitiveCharacter (Nat.prime_of_mem_primeFactors hp) hpos)

/-- Agreement on the half-plane of convergence determines both functions off the pole. -/
theorem q35 {Z W : ℂ → ℂ}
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

end OMA.AbelianERH

/- The Euler product over rational primes, with one finite factor for the prime ideals above each. -/

namespace OMA.AbelianERH

open NumberField
open scoped NumberField

noncomputable abbrev q46 (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) :=
  IsDedekindDomain.primesOverFinset (Ideal.span {(p.val : ℤ)}) (𝓞 K)

private theorem q56 {K : Type*} [Field K] [NumberField K] (p : Nat.Primes)
    {P : Ideal (𝓞 K)} : P ∈ q46 K p ↔
      P.IsPrime ∧ P.LiesOver (Ideal.span {(p.val : ℤ)}) := by
  let : Fact p.val.Prime := ⟨p.property⟩
  let := Int.ideal_span_isMaximal_of_prime p.val
  exact IsDedekindDomain.mem_primesOverFinset_iff (by simp [p.property.ne_zero]) _

private def q57 (K : Type*) [Field K] [NumberField K]
    (x : Σ p : Nat.Primes, q46 K p) :
    {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} := by
  refine ⟨x.2.val, ?_⟩
  obtain ⟨hP, hLie⟩ := (q56 x.1).mp x.2.property
  exact ⟨hP, Ideal.ne_bot_of_liesOver_of_ne_bot
    (p := Ideal.span {(x.1.val : ℤ)}) (by simp [x.1.property.ne_zero]) x.2.val⟩

private theorem q53 {K : Type*} [Field K] [NumberField K] (p : Nat.Primes)
    (P : q46 K p) : (P.val.under ℤ).absNorm = p.val := by
  have := ((q56 p).mp P.property).2
  rw [← P.val.over_def (Ideal.span {(p.val : ℤ)})]
  simp

private noncomputable def q47 (K : Type*) [Field K] [NumberField K] :
    (Σ p : Nat.Primes, q46 K p) ≃ {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} :=
  Equiv.ofBijective (q57 K) <| by
    constructor
    · rintro ⟨p, P⟩ ⟨q, Q⟩ h
      have hPQ : P.val = Q.val := congrArg Subtype.val h
      have hpq : p = q := Subtype.ext <| (q53 p P).symm.trans <|
        (congrArg (fun I : Ideal (𝓞 K) => (I.under ℤ).absNorm) hPQ).trans (q53 q Q)
      subst q
      exact congrArg (Sigma.mk p) (Subtype.ext hPQ)
    · rintro ⟨P, hP, hne⟩
      let : P.IsPrime := hP
      let : NeZero P := ⟨hne⟩
      let p : Nat.Primes := ⟨(P.under ℤ).absNorm, Nat.absNorm_under_prime P⟩
      exact ⟨⟨p, ⟨P, (q56 p).mpr ⟨hP, Int.liesOver_span_absNorm P⟩⟩⟩, rfl⟩

noncomputable def q48 (K : Type*) [Field K] [NumberField K] (p : Nat.Primes)
    (s : ℂ) : ℂ := ∏ P ∈ q46 K p, (1 - (P.absNorm : ℂ) ^ (-s))

private theorem q42 {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}
    {P : Ideal (𝓞 K)} (hP : P ∈ q46 K p) : 1 < P.absNorm := by
  obtain ⟨hprime, hlies⟩ := (q56 p).mp hP
  have hne := Ideal.ne_bot_of_liesOver_of_ne_bot (p := Ideal.span {(p.val : ℤ)})
    (by simp [p.property.ne_zero]) P
  have hz := mt Ideal.absNorm_eq_zero_iff.mp hne
  have ho := mt Ideal.absNorm_eq_one_iff.mp hprime.ne_top
  omega

theorem q13 (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) :
    Differentiable ℂ (q48 K p) := by
  apply Differentiable.fun_finsetProd
  intro P hP
  have hn : 0 < P.absNorm := lt_trans zero_lt_one (q42 hP)
  let : NeZero (P.absNorm : ℂ) := ⟨Nat.cast_ne_zero.mpr hn.ne'⟩
  fun_prop

theorem q31 (K : Type*) [Field K] [NumberField K] (p : Nat.Primes)
    {s : ℂ} (hs : 0 < s.re) : q48 K p s ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro P hP hzero
  have hn : 1 < (P.absNorm : ℝ) := by exact_mod_cast q42 hP
  have hn' : ‖(P.absNorm : ℂ) ^ (-s)‖ < 1 := by
    change ‖((P.absNorm : ℝ) : ℂ) ^ (-s)‖ < 1
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    exact Real.rpow_lt_one_of_one_lt_of_neg hn (by simpa)
  rw [← sub_eq_zero.mp hzero, norm_one] at hn'
  exact hn'.false

theorem q4 (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => (q48 K p s)⁻¹) (dedekindZeta K s) := by
  classical
  have h := (q47 K).hasProd_iff.mpr
    (Chebotarev.dedekindZeta_hasProd_primeIdeal K hs)
  refine h.sigma fun p => ?_
  change HasProd (fun P : q46 K p => (1 - (P.val.absNorm : ℂ) ^ (-s))⁻¹) _
  rw [q48, ← Finset.prod_inv_distrib, ← Finset.prod_attach,
    ← Finset.prod_coe_sort_eq_attach]
  exact hasProd_fintype _

/-- When all primes above a rational prime have degree `f`, their common norm is `p ^ f`. -/
theorem q6 {K : Type*} [Field K] [NumberField K]
    (p : Nat.Primes) {f : ℕ}
    (hf : ∀ (P : Ideal (𝓞 K)) [P.IsPrime] [P.LiesOver (Ideal.span {(p.val : ℤ)})],
      P.inertiaDeg ℤ = f) (s : ℂ) :
    q48 K p s = (1 - ((p.val : ℂ) ^ (-s)) ^ f) ^ (q46 K p).card := by
  classical
  unfold q48
  rw [← Finset.prod_const]
  apply Finset.prod_congr rfl
  intro P hP
  obtain ⟨hprime, hlies⟩ := (q56 p).mp hP
  rw [← Ideal.pow_inertiaDeg p.val P, hf P, Nat.cast_pow,
    ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]

theorem q34 (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) :
    (q46 K p).card = (Ideal.primesOver (Ideal.span {(p.val : ℤ)}) (𝓞 K)).ncard := by
  let : Fact p.val.Prime := ⟨p.property⟩
  let := Int.ideal_span_isMaximal_of_prime p.val
  rw [← IsDedekindDomain.coe_primesOverFinset (p := Ideal.span {(p.val : ℤ)})
    (by simp [p.property.ne_zero]) (𝓞 K), Set.ncard_coe_finset]

noncomputable def q51 (n : ℕ) : Finset Nat.Primes := n.primeFactors.subtype Nat.Prime

noncomputable def q49 (n : ℕ) (K : Type*) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  ∏ p ∈ q51 n, q48 K p s

theorem q29 (n : ℕ) (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs : 0 < s.re) : q49 n K s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun p _ => q31 K p hs

theorem q15 (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    Differentiable ℂ (q49 n K) :=
  Differentiable.fun_finsetProd fun p _ => q13 K p

end OMA.AbelianERH

/- Grouping the Euler factors of all Dirichlet characters according to their values
at one unit. The finite root-product identity is from the merged RegularPrimes
R3.H2.R1.H1 proof, adapted there from Riccardo Brasca et al., KummerCriterion, Apache-2.0. -/

/- The merged RegularPrimes proof credits Hanan Beer (@hananzlt) for its integration.
Its source history credits Riccardo Brasca and the KummerCriterion contributors,
the flt-regular contributors, Ruben Van de Velde, Chris Birkbeck, Andrew Yang and
Kim Morrison. The finite root-product proof below is adapted from KummerCriterion.
KummerCriterion revision: 470de714f3de5a1ec8c0f6209502c1c5272c2c43.
flt-regular revision credited in the merged proof: bd81b78ba6e9f1c57215ff096e9e8f45d5d4b54b. -/

namespace OMA.AbelianERH

lemma q12 (d : ℕ) (hd : 0 < d) (T : ℂ) :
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
    rw [Finset.prod_congr rfl (fun ζ _ => key ζ), Finset.prod_mul_distrib,
      Finset.prod_const, hcard, ← heval]
    have hTT : T ^ d * T⁻¹ ^ d = 1 := by rw [← mul_pow, mul_inv_cancel₀ hT, one_pow]
    linear_combination hTT

end OMA.AbelianERH

/- Euler polynomials for the characters of a cyclotomic subfield. The relevant order
is the order of the prime's unit class in the quotient by the fixing subgroup. -/

namespace OMA.NormalERH

open OMA.AbelianERH

variable {n : ℕ} [NeZero n]

private noncomputable abbrev dual (H : Subgroup (ZMod n)ˣ) :=
  (MulChar.subgroupOrderIsoSubgroupMulChar (ZMod n) ℂ H).ofDual

private noncomputable def q55 (H : Subgroup (ZMod n)ˣ) (u : (ZMod n)ˣ) :
    dual H →* rootsOfUnity (orderOf (QuotientGroup.mk' H u)) ℂ where
  toFun χ := ⟨χ.val.toUnitHom u, by
    rw [mem_rootsOfUnity, ← map_pow]
    apply Units.ext
    apply (MulChar.mem_subgroupOrderIsoSubgroupMulChar_iff.mp χ.property)
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' H (u ^ orderOf (QuotientGroup.mk' H u)) = 1
    rw [map_pow, pow_orderOf_eq_one]⟩
  map_one' := Subtype.ext <| Units.ext (MulChar.one_apply u.isUnit)
  map_mul' χ ψ := Subtype.ext <| Units.ext (MulChar.mul_apply χ.val ψ.val u)

private theorem q28 (H : Subgroup (ZMod n)ˣ) (u : (ZMod n)ˣ) :
    Function.Surjective (q55 H u) := by
  classical
  let d := orderOf (QuotientGroup.mk' H u)
  let : NeZero d := ⟨(orderOf_pos (QuotientGroup.mk' H u)).ne'⟩
  let e := q55 H u
  apply MonoidHom.range_eq_top.mp
  apply e.range.eq_top_of_card_eq
  apply le_antisymm (Nat.card_le_card_of_injective _ Subtype.val_injective)
  rw [Complex.card_rootsOfUnity]
  change d ≤ Nat.card e.range
  apply Nat.le_of_dvd Nat.card_pos
  apply orderOf_dvd_of_pow_eq_one
  rw [← map_pow]
  apply (QuotientGroup.eq_one_iff _).mpr
  have he := MulChar.mem_subgroupOrderIsoSubgroupMulChar_symm_iff
    (X := dual H) (m := u ^ Nat.card e.range)
  have hmem := he.mpr fun χ hχ => by
    let c : dual H := ⟨χ, hχ⟩
    have h : (⟨e c, ⟨c, rfl⟩⟩ : e.range) ^ Nat.card e.range = 1 := pow_card_eq_one'
    change χ ((u : ZMod n) ^ Nat.card e.range) = 1
    rw [map_pow]
    exact congrArg (fun z : e.range => (((z.val.val : ℂˣ) : ℂ))) h
  simpa only [dual, OrderDual.toDual_ofDual, OrderIso.symm_apply_apply] using hmem

private theorem q38 (d : ℕ) [NeZero d] [Fintype (rootsOfUnity d ℂ)] (T : ℂ) :
    (∏ z : rootsOfUnity d ℂ, (1 - ((z.val : ℂˣ) : ℂ) * T)) = 1 - T ^ d := by
  classical
  let e : rootsOfUnity d ℂ ≃ ↥(Polynomial.nthRootsFinset d (1 : ℂ)) :=
    (rootsOfUnityEquivNthRoots ℂ d).trans (Equiv.subtypeEquivRight fun _ =>
      Multiset.mem_toFinset.symm)
  calc
    _ = ∏ z : ↥(Polynomial.nthRootsFinset d (1 : ℂ)), (1 - z.val * T) :=
      Fintype.prod_equiv e _ _ (fun _ => rfl)
    _ = _ := by
      rw [Finset.prod_coe_sort_eq_attach, Finset.prod_attach _ (fun z : ℂ => 1 - z * T),
        q12 d (NeZero.pos d)]

open scoped Classical in
/-- Evaluation at a unit visits each root of unity of its quotient order equally often
as the character ranges over the annihilator of the subgroup. -/
theorem q26 (H : Subgroup (ZMod n)ˣ) (u : (ZMod n)ˣ) (T : ℂ) :
    let d := orderOf (QuotientGroup.mk' H u)
    (∏ χ : (MulChar.subgroupOrderIsoSubgroupMulChar (ZMod n) ℂ H).ofDual,
      (1 - χ.val u * T)) = (1 - T ^ d) ^ (Nat.card ((ZMod n)ˣ ⧸ H) / d) := by
  intro d
  let : NeZero d := ⟨(orderOf_pos (QuotientGroup.mk' H u)).ne'⟩
  let e := q55 H u
  let := Fintype.ofFinite (rootsOfUnity d ℂ)
  have hsur := q28 H u
  have hc : Nat.card e.ker = Nat.card ((ZMod n)ˣ ⧸ H) / d := by
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup e.ker
    rw [MulChar.card_subgroupOrderIsoSubgroupMulChar,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective e hsur).toEquiv,
      Complex.card_rootsOfUnity] at h
    rw [h, Nat.mul_div_cancel_left _ (NeZero.pos d)]
  let a (z : rootsOfUnity d ℂ) := 1 - ((z.val : ℂˣ) : ℂ) * T
  change (∏ χ, a (e χ)) = _
  rw [← Fintype.prod_fiberwise' e a]
  have hf (z : rootsOfUnity d ℂ) : Fintype.card {χ // e χ = z} = Nat.card e.ker := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (MonoidHom.fiberEquivKerOfSurjective hsur z)
  simp only [Finset.prod_const, Finset.card_univ, hf, hc]
  rw [Finset.prod_pow, show ∏ z, a z = 1 - T ^ d from q38 _ T]

end OMA.NormalERH

/- For an unramified rational prime of a cyclotomic extension, compute the residue
degree in every intermediate field from the quotient Galois group. -/

namespace OMA.NormalERH

open NumberField Ideal AlgEquiv MulAction
open scoped NumberField Pointwise

section tower

variable {M : Type*} [Field M] [NumberField M] [IsGalois ℚ M]
variable (F : IntermediateField ℚ M) [IsGalois ℚ F]

omit [IsGalois ℚ M] in
private theorem q37 (Q : Ideal (𝓞 M)) (σ : Gal(M/ℚ)) :
    (σ • Q : Ideal (𝓞 M)).under (𝓞 F) = σ.restrictNormal F • Q.under (𝓞 F) := by
  ext x
  rw [Ideal.mem_under, Ideal.mem_pointwise_smul_iff_inv_smul_mem,
    Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_under]
  have he : σ⁻¹ • algebraMap (𝓞 F) (𝓞 M) x =
      algebraMap (𝓞 F) (𝓞 M) ((σ.restrictNormal F)⁻¹ • x) := by
    apply Subtype.ext
    change σ⁻¹ (algebraMap F M (x : F)) =
      algebraMap F M ((σ.restrictNormal F)⁻¹ (x : F))
    have hi := map_inv (AlgEquiv.restrictNormalHom F) σ
    change (σ⁻¹).restrictNormal F = (σ.restrictNormal F)⁻¹ at hi
    rw [← hi, AlgEquiv.restrictNormal_commutes]
  rw [he]

/-- In a Galois tower, restriction maps the upper decomposition subgroup onto
the decomposition subgroup of its contracted prime. -/
theorem q30 (Q : Ideal (𝓞 M)) [Q.IsPrime] :
    (stabilizer Gal(M/ℚ) Q).map (restrictNormalHom F) =
      stabilizer Gal(F/ℚ) (Q.under (𝓞 F)) := by
  classical
  ext τ
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    change σ ∈ stabilizer Gal(M/ℚ) Q at hσ
    rw [mem_stabilizer_iff] at hσ ⊢
    change σ.restrictNormal F • Q.under (𝓞 F) = _
    rw [← q37 F, hσ]
  · intro hτ
    obtain ⟨σ, rfl⟩ := restrictNormalHom_surjective M τ
    rw [mem_stabilizer_iff] at hτ
    change σ.restrictNormal F • Q.under (𝓞 F) = _ at hτ
    let Q' : Ideal (𝓞 M) := σ • Q
    let P := Q.under (𝓞 F)
    let : Q'.IsPrime := inferInstanceAs (σ • Q : Ideal (𝓞 M)).IsPrime
    let : Q'.LiesOver P := ⟨by simp only [Q', q37 F, hτ, P]⟩
    obtain ⟨ρ, hρ⟩ := exists_smul_eq_of_isGaloisGroup P Q' Q Gal(M/F)
    refine ⟨ρ.restrictScalars ℚ * σ, ?_, ?_⟩
    · change ρ.restrictScalars ℚ * σ ∈ stabilizer Gal(M/ℚ) Q
      rw [mem_stabilizer_iff, mul_smul]
      exact hρ
    · rw [map_mul, show restrictNormalHom F (ρ.restrictScalars ℚ) = 1 from ?_, one_mul]
      have hker : (restrictNormalHom F).ker = F.fixingSubgroup :=
        @IntermediateField.restrictNormalHom_ker ℚ M _ _ _ F (show Normal ℚ F from inferInstance)
      rw [← MonoidHom.mem_ker, hker]
      exact ((F.fixingSubgroupEquiv).symm ρ).property

end tower

section cyclotomic

open IsCyclotomicExtension.Rat OMA.AbelianERH

variable (n : ℕ) [NeZero n] (M : Type*) [Field M] [NumberField M]
variable [IsCyclotomicExtension {n} ℚ M]

private theorem q5 (F : IntermediateField ℚ M)
    [IsGalois ℚ F] (u : (ZMod n)ˣ) :
    orderOf (QuotientGroup.mk' ((galEquivZMod n M).mapSubgroup F.fixingSubgroup) u) =
      orderOf (restrictNormalHom F ((galEquivZMod n M).symm u)) := by
  rw [orderOf_eq_orderOf_iff]
  intro m
  have hker : (restrictNormalHom F).ker = F.fixingSubgroup :=
    @IntermediateField.restrictNormalHom_ker ℚ M _ _ _ F (show Normal ℚ F from inferInstance)
  have hpow : (restrictNormalHom F ((galEquivZMod n M).symm u)) ^ m = 1 ↔
      ((galEquivZMod n M).symm u) ^ m ∈ F.fixingSubgroup := by
    rw [← map_pow, ← MonoidHom.mem_ker, hker]
  rw [hpow, ← map_pow]
  change ((↑(u ^ m) : (ZMod n)ˣ ⧸ ((galEquivZMod n M).mapSubgroup F.fixingSubgroup)) = 1) ↔ _
  rw [QuotientGroup.eq_one_iff]
  rw [MulEquiv.coe_mapSubgroup, Subgroup.mem_map_equiv, map_pow]

/-- At `p ∤ n`, the residue degree in `F` is the order of `p` modulo the fixing subgroup. -/
theorem q16 (F : IntermediateField ℚ M) [IsGalois ℚ F]
    (p : ℕ) [Fact p.Prime] (P : Ideal (𝓞 F)) [P.IsPrime]
    [P.LiesOver (Ideal.span {(p : ℤ)})] (hp : ¬ p ∣ n) :
    P.ramificationIdx ℤ = 1 ∧ P.inertiaDeg ℤ =
      orderOf (QuotientGroup.mk' ((galEquivZMod n M).mapSubgroup F.fixingSubgroup)
        (ZMod.unitOfCoprime p ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hp))) := by
  let : IsGalois ℚ M := IsCyclotomicExtension.isGalois {n} ℚ M
  let p₀ := Ideal.span {(p : ℤ)}
  let : p₀.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  let : P.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P p₀
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) P
  have : Q.LiesOver p₀ := Ideal.LiesOver.trans Q P p₀
  have hP : P.ramificationIdx ℤ = 1 := by
    have hd := Ideal.ramificationIdx_below_dvd (R := ℤ) P Q
    rw [ramificationIdx_eq_of_not_dvd p M Q hp, Nat.dvd_one] at hd
    exact hd
  refine ⟨hP, ?_⟩
  let hcop := (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mpr hp
  let u := ZMod.unitOfCoprime p hcop
  let σ := (galEquivZMod n M).symm u
  have hD : stabilizer Gal(M/ℚ) Q = Subgroup.zpowers σ := by
    apply (galEquivZMod n M).mapSubgroup.injective
    rw [galEquivZMod_stabilizer n M p Q hcop, MulEquiv.mapSubgroup_apply, MonoidHom.map_zpowers]
    change Subgroup.zpowers u = Subgroup.zpowers ((galEquivZMod n M) ((galEquivZMod n M).symm u))
    rw [MulEquiv.apply_symm_apply]
  have hs := q30 F Q
  rw [← Q.over_def P, hD, MonoidHom.map_zpowers] at hs
  have hc := congrArg (fun D : Subgroup Gal(F/ℚ) => Nat.card D) hs
  rw [Nat.card_zpowers, Ideal.card_stabilizer_eq p₀ P,
    ramificationIdxIn_eq_ramificationIdx p₀ P Gal(F/ℚ), hP, one_mul,
    inertiaDegIn_eq_inertiaDeg p₀ P Gal(F/ℚ)] at hc
  exact hc.symm.trans (q5 n M F u).symm

end cyclotomic

end OMA.NormalERH

/- Dirichlet character factorization of a Dedekind zeta function for an arbitrary
intermediate field of a cyclotomic extension. The factors at primes dividing the
ambient cyclotomic level are retained as a finite correction. -/

namespace OMA.NormalERH

open NumberField Ideal Complex IsCyclotomicExtension.Rat OMA.AbelianERH
open scoped NumberField Classical

variable (n : ℕ) [NeZero n] (M : Type*) [Field M] [NumberField M]
variable [hcycl : IsCyclotomicExtension {n} ℚ M]

/-- Level-`n` characters trivial on the group fixing the subfield. -/
noncomputable abbrev SubfieldCharacters (F : IntermediateField ℚ M) :=
  (MulChar.subgroupOrderIsoSubgroupMulChar (ZMod n) ℂ
    ((galEquivZMod n M).mapSubgroup F.fixingSubgroup)).ofDual

/-- Regard a member of the annihilator as its underlying Dirichlet character. -/
abbrev SubfieldCharacters.character {F : IntermediateField ℚ M}
    (χ : SubfieldCharacters n M F) : DirichletCharacter ℂ n := χ.val

/-- The denominator of the product of the level-`n` Euler factors in the subfield. -/
noncomputable def q24 (F : IntermediateField ℚ M)
    (p : Nat.Primes) (s : ℂ) : ℂ :=
  ∏ χ : SubfieldCharacters n M F, (1 - χ.val p.val * (p.val : ℂ) ^ (-s))

/-- The character polynomial equals the Dedekind denominator at every prime
away from the ambient cyclotomic level. -/
theorem q19 (F : IntermediateField ℚ M) (p : Nat.Primes)
    (hp : ¬ p.val ∣ n) (s : ℂ) :
    q48 F p s = q24 n M F p s := by
  let : IsAbelianGalois ℚ M := IsCyclotomicExtension.isAbelianGalois {n} ℚ M
  let : IsGalois ℚ F := (IsAbelianGalois.tower_bot ℚ F M).toIsGalois
  let : Fact p.val.Prime := ⟨p.property⟩
  let p₀ := Ideal.span {(p.val : ℤ)}
  let : p₀.IsMaximal := Int.ideal_span_isMaximal_of_prime p.val
  let u := ZMod.unitOfCoprime p.val (p.property.coprime_iff_not_dvd.mpr hp)
  let H := (galEquivZMod n M).mapSubgroup F.fixingSubgroup
  let d := orderOf (QuotientGroup.mk' H u)
  have hf (P : Ideal (𝓞 F)) [P.IsPrime] [P.LiesOver p₀] :
      P.ramificationIdx ℤ = 1 ∧ P.inertiaDeg ℤ = d :=
    q16 n M F p.val P hp
  obtain ⟨⟨P, hP, hOver⟩⟩ := p₀.nonempty_primesOver (S := 𝓞 F)
  have hcount := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p₀ (𝓞 F) Gal(F/ℚ)
  rw [← q34 F p, ramificationIdxIn_eq_ramificationIdx p₀ P Gal(F/ℚ), (hf P).1,
    one_mul, inertiaDegIn_eq_inertiaDeg p₀ P Gal(F/ℚ), (hf P).2,
    IsGaloisGroup.card_eq_finrank Gal(F/ℚ) ℚ F] at hcount
  have hcard : Nat.card ((ZMod n)ˣ ⧸ H) = Module.finrank ℚ F := by
    let e := QuotientGroup.congr F.fixingSubgroup H (galEquivZMod n M) rfl
    rw [← Nat.card_congr e.toEquiv, ← Subgroup.index_eq_card,
      IntermediateField.finrank_eq_fixingSubgroup_index]
  rw [q6 p (fun I _ _ => (hf I).2) s]
  change _ = ∏ χ : SubfieldCharacters n M F, (1 - χ.val u * (p.val : ℂ) ^ (-s))
  rw [q26 H u, hcard, ← hcount,
    Nat.mul_div_cancel _ (orderOf_pos (QuotientGroup.mk' H u))]

/-- The product of the subfield's Dirichlet L-functions equals its Dedekind series
with its factors at the omitted primes removed. -/
theorem q40 (F : IntermediateField ℚ M) {s : ℂ} (hs : 1 < s.re) :
    (∏ χ : SubfieldCharacters n M F, (SubfieldCharacters.character n M χ).LFunction s) =
      dedekindZeta F s * q49 n F s := by
  have hchar : HasProd (fun p => (q24 n M F p s)⁻¹)
      (∏ χ : SubfieldCharacters n M F, (SubfieldCharacters.character n M χ).LFunction s) := by
    simp only [DirichletCharacter.LFunction_eq_LSeries _ hs, q24,
      ← Finset.prod_inv_distrib]
    exact hasProd_prod fun χ _ => (SubfieldCharacters.character n M χ).LSeries_eulerProduct_hasProd hs
  let c (p : Nat.Primes) := if p ∈ q51 n then q48 F p s else 1
  have hcorr : HasProd c (q49 n F s) := by
    have h : HasProd c (∏ p ∈ q51 n, c p) :=
      hasProd_prod_of_ne_finset_one (s := q51 n) (f := c) (fun p hp => if_neg hp)
    convert h using 1
    exact Finset.prod_congr rfl fun p hp => (if_pos hp).symm
  apply hchar.unique
  apply ((q4 F hs).mul hcorr).congr_fun
  intro p
  have hmem : p ∈ q51 n ↔ p.val ∣ n := by
    have he : p ∈ q51 n ↔ p.val ∈ n.primeFactors := Finset.mem_subtype
    rw [he, Nat.mem_primeFactors]
    simp [p.property, NeZero.ne n]
  by_cases hp : p.val ∣ n
  · have hu : ¬ IsUnit (p.val : ZMod n) := by
      rwa [ZMod.isUnit_iff_coprime, p.property.coprime_iff_not_dvd, not_not]
    have he : q24 n M F p s = 1 :=
      Finset.prod_eq_one fun χ _ => by rw [χ.val.map_nonunit hu, zero_mul, sub_zero]
    simp [c, hmem.mpr hp, he, q31 F p (lt_trans zero_lt_one hs)]
  · simp [c, mt hmem.mp hp, q19 n M F p hp]

/-- The cleared factorization holds for every Dedekind continuation off its pole. -/
theorem q20 (F : IntermediateField ℚ M) {Z : ℂ → ℂ}
    (hZ : ERH.IsDedekindZeta F Z) {s : ℂ} (hs : s ≠ 1) :
    (∏ χ : SubfieldCharacters n M F, (SubfieldCharacters.character n M χ).LFunction s) =
      Z s * q49 n F s := by
  refine q35
    (Z := fun w => ∏ χ : SubfieldCharacters n M F, (SubfieldCharacters.character n M χ).LFunction w)
    (W := fun w => Z w * q49 n F w) ?_ ?_ ?_ hs
  · exact DifferentiableOn.fun_finsetProd fun χ _ w hw =>
      ((SubfieldCharacters.character n M χ).differentiableAt_LFunction w (Or.inl hw)).differentiableWithinAt
  · exact hZ.1.mul (q15 n F).differentiableOn
  · intro w hw
    rw [hZ.2 w hw, q40 n M F hw]

/-- Every zero of any permitted continuation in the right half-plane, away from the pole,
comes from a primitive Dirichlet character attached to the subfield. -/
theorem q44 (F : IntermediateField ℚ M) {Z : ℂ → ℂ} (hZ : ERH.IsDedekindZeta F Z)
    {s : ℂ} (hpos : 0 < s.re) (hs : s ≠ 1) :
    Z s = 0 ↔ ∃ χ : SubfieldCharacters n M F,
      let ψ := SubfieldCharacters.character n M χ
      letI : NeZero ψ.conductor := ⟨ψ.conductor_ne_zero⟩
      ψ.primitiveCharacter.LFunction s = 0 := by
  have hmul : Z s * q49 n F s = 0 ↔ Z s = 0 :=
    mul_eq_zero.trans (or_iff_left (q29 n F hpos))
  rw [← hmul, ← q20 n M F hZ hs, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and]
  apply exists_congr
  intro χ
  let ψ := SubfieldCharacters.character n M χ
  let : NeZero ψ.conductor := ⟨ψ.conductor_ne_zero⟩
  exact q8 ψ hpos hs

end OMA.NormalERH

open OMA.NormalERH in
theorem OMA.solution : OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1.H1 := by
  intro n _ K _ _ e Z hZ s hpos hs hz
  let : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) := by
    convert! CyclotomicField.isCyclotomicExtension n ℚ using 1
  let E := e.fieldRange
  have hseries := OMA.R_ERH_extended_riemann_hypothesis_R2.dedekindZeta_eq_of_ringEquiv
    e.equivFieldRange.toRingEquiv
  have hE : ERH.IsDedekindZeta E Z :=
    ⟨hZ.1, fun w hw => (hZ.2 w hw).trans (congrFun hseries w)⟩
  obtain ⟨χ, hχ⟩ := (q44 n (CyclotomicField n ℚ) E hE hpos hs).mp hz
  let ψ := SubfieldCharacters.character n (CyclotomicField n ℚ) χ
  let : NeZero ψ.conductor := ⟨ψ.conductor_ne_zero⟩
  exact ⟨ψ.conductor, inferInstance, ψ.primitiveCharacter, ψ.primitiveCharacter_isPrimitive, hχ⟩

/-
Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
