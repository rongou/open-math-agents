import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R2

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R4.H3.R2.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R4.H3.R2.H2
-- Credit: @Eloitor

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R2_H2_R1

open WeierstrassCurve
open scoped Classical

/-
For a finite dyadic layer, a failure of the doubling bound forces at least
fourfold growth at every earlier transition. Thus a single strict estimate
on a splitting field suffices. We descend it with a loss of just the 2-adic
valuation d of a kernel annihilator. Indeed, writing s and t for the two
counts, we show s(d+m) ≤ t(m) s(d). Thus t(m) < 4^m bounds every ratio
s(n+1)/s(n) for n ≥ d+m-1 when the layers are finite.
-/

-- Restriction to an extension of number fields, with bounded kernel exponent.
-- The proof of sha_descent by @ancientastronauttheorist in
-- WeierstrassCurve.Affine.NumberField.weakBSD.R1.H2.R3 supplies this input.
def H1 : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ (f : E.tateShafarevich →+ WeierstrassCurve.Affine.tateShafarevich (E⁄L)) (a : ℕ),
      0 < a ∧ ∀ x, f x = 0 → a • x = 0

-- One finite descent estimate. We may assume the 2-division cubic splits
-- and that -1 and all three root differences are squares.
-- Positivity rules out the value of Nat.card on infinite types.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    (∃ i : K, i ^ 2 = -1) →
    (∃ e₁ e₂ e₃ u v w : K,
      u ^ 2 = e₁ - e₂ ∧ v ^ 2 = e₁ - e₃ ∧ w ^ 2 = e₂ - e₃ ∧ ∀ x : K,
      4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆ = 4 * (x - e₁) * (x - e₂) * (x - e₃)) →
    ∃ m : ℕ, 0 < Nat.card {x : E.tateShafarevich // (2 ^ m : ℕ) • x = 0} ∧
      Nat.card {x : E.tateShafarevich // (2 ^ m : ℕ) • x = 0} < 4 ^ m

-- Adapted from the layer computation of @ancientastronauttheorist.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R1.H2.R3.lean#L350-L443 (via LTS Wiki)
lemma layer_profile {A : Type*} [AddCommGroup A]
    (hfin : Finite {x : A // (2 : ℕ) • x = 0}) :
    let s (n : ℕ) := Nat.card {x : A // (2 ^ n : ℕ) • x = 0}
    ∃ q : ℕ → ℕ, Antitone q ∧ (∀ n, q n ≤ 2 ∨ 4 ≤ q n) ∧
      (∀ n, 0 < s n) ∧ ∀ n, s (n + 1) = q n * s n := by
  dsimp only
  let K (n : ℕ) := (nsmulAddMonoidHom (α := A) (2 ^ n)).ker
  let f (n : ℕ) := (nsmulAddMonoidHom (α := A) (2 ^ n)).comp (K (n+1)).subtype
  have hstep (n : ℕ) : K n ≤ K (n+1) := by
    intro x hx
    change 2 ^ n • x = 0 at hx
    change 2 ^ (n+1) • x = 0
    rw [pow_succ', mul_smul, hx, smul_zero]
  have htwo (n : ℕ) (x : (f n).range) : (2 : ℕ) • x.val = 0 := by
    obtain ⟨y, hy⟩ := x.property
    rw [← hy]
    change 2 • (2 ^ n • (y : A)) = 0
    rw [← mul_smul, ← pow_succ']
    exact y.property
  have hfinite (n : ℕ) : Finite (f n).range :=
    Finite.of_injective (fun x : (f n).range => (⟨x.val, htwo n x⟩ : {a : A // (2 : ℕ) • a = 0}))
      (fun _ _ h => Subtype.ext (congrArg (fun y : {a : A // (2 : ℕ) • a = 0} => (y : A)) h))
  have hdown (n : ℕ) : (f (n+1)).range ≤ (f n).range := by
    rintro x ⟨y, rfl⟩
    refine ⟨⟨2 • (y : A), ?_⟩, ?_⟩
    · change (2 ^ (n+1) : ℕ) • (2 • (y : A)) = 0
      rw [← mul_smul, ← pow_succ]
      exact y.property
    · change (2 ^ n : ℕ) • (2 • (y : A)) = (2 ^ (n+1) : ℕ) • (y : A)
      rw [← mul_smul, ← pow_succ]
  let size (n : ℕ) := Nat.card (f n).range
  have hanti : Antitone size := antitone_nat_of_succ_le fun n =>
    Nat.card_le_card_of_injective (Set.inclusion (hdown n)) (Set.inclusion_injective _)
  have hrec (n : ℕ) : Nat.card (K (n+1)) = size n * Nat.card (K n) := by
    have hk : (f n).ker = (K n).addSubgroupOf (K (n+1)) := rfl
    have he := AddSubgroup.addSubgroupOfEquivOfLe (hstep n)
    have hcard : Nat.card (f n).ker = Nat.card (K n) := hk ▸ Nat.card_congr he.toEquiv
    have hh := (f n).ker.card_mul_index
    rw [AddSubgroup.index_ker, hcard, mul_comm] at hh
    exact hh.symm
  have hpos (n : ℕ) : Nat.card (K n) ≠ 0 := by
    induction n with
    | zero =>
      have : Subsingleton (K 0) := ⟨fun x y => by
        have hx := x.property
        have hy := y.property
        change (2 ^ 0 : ℕ) • (x : A) = 0 at hx
        change (2 ^ 0 : ℕ) • (y : A) = 0 at hy
        apply Subtype.ext
        simpa using (hx.trans hy.symm)⟩
      simp
    | succ n ih =>
      rw [hrec]
      exact Nat.mul_ne_zero (Nat.card_pos (α := (f n).range)).ne' ih
  refine ⟨size, hanti, ?_, fun n ↦ Nat.pos_of_ne_zero (hpos n), hrec⟩
  intro n
  have hgroup : IsPGroup 2 (Multiplicative (f n).range) := by
    intro x
    refine ⟨1, ?_⟩
    change (2 ^ 1 : ℕ) • x.toAdd = 0
    apply Subtype.ext
    simpa using htwo n x.toAdd
  obtain ⟨r, hr⟩ := hgroup.exists_card_eq
  change size n = 2 ^ r at hr
  rw [hr]
  rcases le_or_gt 2 r with h | h
  · exact Or.inr (Nat.pow_le_pow_right (by decide : 0 < 2) h)
  · exact Or.inl (Nat.pow_le_pow_right (by decide : 0 < 2) (show r ≤ 1 by omega))

-- A large factor at n persists backwards through any interval ending at n.
lemma fourfold {s q : ℕ → ℕ} (hanti : Antitone q)
    (hrec : ∀ i, s (i + 1) = q i * s i) {n : ℕ} (hn : 4 ≤ q n)
    (d k : ℕ) (hk : d + k ≤ n + 1) : 4 ^ k * s d ≤ s (d + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc d k 1, hrec (d + k), pow_succ', mul_assoc]
    exact Nat.mul_le_mul (hn.trans (hanti (by omega))) (ih (by omega))

-- Compare the image of the (d + m)-th layer with that of the d-th layer.
-- Multiplication by 2^m takes the first image into the second, and the
-- restriction kernels agree because each kernel element has order dividing both a and a power of 2.
lemma restriction_bound {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (a : ℕ) (ha : 0 < a) (hf : ∀ x, f x = 0 → a • x = 0) (m : ℕ)
    (hA : 0 < Nat.card {x : A // (2 ^ padicValNat 2 a : ℕ) • x = 0})
    (hB : 0 < Nat.card {x : B // (2 ^ m : ℕ) • x = 0}) :
    Nat.card {x : A // (2 ^ (padicValNat 2 a + m) : ℕ) • x = 0} ≤
      Nat.card {x : B // (2 ^ m : ℕ) • x = 0} *
      Nat.card {x : A // (2 ^ padicValNat 2 a : ℕ) • x = 0} := by
  let d := padicValNat 2 a
  let K (j : ℕ) := (nsmulAddMonoidHom (α := A) (2 ^ j)).ker
  let L := (nsmulAddMonoidHom (α := B) (2 ^ m)).ker
  let g (j : ℕ) := f.comp (K j).subtype
  let h := (nsmulAddMonoidHom (α := B) (2 ^ m)).comp (g (d + m)).range.subtype
  have : Finite (K d) := Nat.finite_of_card_ne_zero hA.ne'
  have : Finite L := Nat.finite_of_card_ne_zero hB.ne'
  have hcount (i : ℕ) : Nat.card (K i) = Nat.card (g i).range * Nat.card (g i).ker := by
    rw [mul_comm, ← AddSubgroup.index_ker, AddSubgroup.card_mul_index]
  have hrpos : Nat.card (g d).range ≠ 0 := by
    intro he
    have hzero := hcount d
    rw [he, zero_mul] at hzero
    exact hA.ne' hzero
  have : Finite (g d).range := Nat.finite_of_card_ne_zero hrpos
  have hk : Nat.card (g (d + m)).ker ≤ Nat.card (g d).ker := by
    have hmem (x : (g (d + m)).ker) : x.val.val ∈ K d := by
      have hpow : 2 ^ (d + m) • x.val.val = 0 := x.val.property
      obtain ⟨k, -, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
        (addOrderOf_dvd_of_nsmul_eq_zero hpow)
      have hdvd := addOrderOf_dvd_of_nsmul_eq_zero (hf x.val.val x.property)
      change 2 ^ d • x.val.val = 0
      rw [← addOrderOf_dvd_iff_nsmul_eq_zero, he]
      rw [he] at hdvd
      exact pow_dvd_pow 2 ((padicValNat_dvd_iff_le ha.ne').mp hdvd)
    let j : (g (d + m)).ker → (g d).ker :=
      fun x ↦ ⟨⟨x.val.val, hmem x⟩, x.property⟩
    exact Nat.card_le_card_of_injective j fun _ _ he ↦
      Subtype.ext (Subtype.ext (congrArg (fun y : (g d).ker ↦ y.val.val) he))
  have hsub : h.range ≤ (g d).range := by
    rintro _ ⟨⟨_, x, rfl⟩, rfl⟩
    refine ⟨⟨2 ^ m • (x : A), ?_⟩, ?_⟩
    · change 2 ^ d • 2 ^ m • (x : A) = 0
      rw [← mul_smul, ← pow_add]
      exact x.property
    · exact map_nsmul f (2 ^ m) (x : A)
  have hc : Nat.card h.ker ≤ Nat.card L := by
    let j : h.ker → L := fun x ↦ ⟨x.val.val, x.property⟩
    exact Nat.card_le_card_of_injective j fun _ _ he ↦
      Subtype.ext (Subtype.ext (congrArg (fun y : L ↦ y.val) he))
  have hr : Nat.card h.range ≤ Nat.card (g d).range :=
    Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective _)
  have heq := h.ker.card_mul_index
  rw [AddSubgroup.index_ker] at heq
  change Nat.card (K (d + m)) ≤ Nat.card L * Nat.card (K d)
  rw [hcount (d + m), hcount d, ← heq, ← mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul hc hr) hk

lemma finite_two_of_layer {A : Type*} [AddCommGroup A] {n : ℕ} (hn : 0 < n)
    (h : 0 < Nat.card {x : A // (2 ^ n : ℕ) • x = 0}) :
    Finite {x : A // (2 : ℕ) • x = 0} := by
  have := Nat.finite_of_card_ne_zero h.ne'
  let j : {x : A // (2 : ℕ) • x = 0} → {x : A // (2 ^ n : ℕ) • x = 0} :=
    fun x ↦ ⟨x.val, by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [pow_succ, mul_smul, x.property, smul_zero]⟩
  exact Finite.of_injective j fun _ _ hxy ↦
    Subtype.ext (congrArg (fun y : {x : A // (2 ^ n : ℕ) • x = 0} ↦ y.val) hxy)

lemma descend_test {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (a : ℕ) (ha : 0 < a) (hf : ∀ x, f x = 0 → a • x = 0)
    (m : ℕ) (hpos : 0 < Nat.card {x : B // (2 ^ m : ℕ) • x = 0})
    (htest : Nat.card {x : B // (2 ^ m : ℕ) • x = 0} < 4 ^ m) :
    ∀ n ≥ padicValNat 2 a + m - 1,
      Nat.card {x : A // (2 ^ (n + 1) : ℕ) • x = 0} ≤
        2 * Nat.card {x : A // (2 ^ n : ℕ) • x = 0} := by
  intro n hn
  by_cases hfin : Finite {x : A // (2 : ℕ) • x = 0}
  · let d := padicValNat 2 a
    let s (i : ℕ) := Nat.card {x : A // (2 ^ i : ℕ) • x = 0}
    obtain ⟨q, hq, hg, hs, hrec⟩ := layer_profile hfin
    have hsmall : q n ≤ 2 := by
      refine (hg n).resolve_right fun hbad ↦ ?_
      have hlow : 4 ^ m * s d ≤ s (d + m) :=
        fourfold hq hrec hbad d m (by change d + m - 1 ≤ n at hn; omega)
      have hhigh := restriction_bound f a ha hf m (hs d) hpos
      exact (Nat.mul_lt_mul_of_pos_right htest (hs d)).not_ge (hlow.trans hhigh)
    exact (hrec n).le.trans (Nat.mul_le_mul_right _ hsmall)
  · apply le_of_not_gt
    intro h
    exact hfin (finite_two_of_layer (Nat.succ_pos n) (lt_of_le_of_lt (Nat.zero_le _) h))

-- Splitting field construction adapted from @ancientastronauttheorist.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R1.H2.R3.lean#L725-L739 (via LTS Wiki)
theorem split2_cubic (K : Type) [Field K] (b c d : K) (h4 : (4 : K) ≠ 0) :
    ∃ x y z : AlgebraicClosure K, ∀ t : AlgebraicClosure K,
      4 * t ^ 3 + algebraMap K (AlgebraicClosure K) b * t ^ 2 +
        algebraMap K (AlgebraicClosure K) c * t + algebraMap K (AlgebraicClosure K) d =
          4 * (t - x) * (t - y) * (t - z) := by
  let P : Cubic K := ⟨4, b, c, d⟩
  have ha : P.a ≠ 0 := h4
  obtain ⟨x, y, z, h3⟩ := (Cubic.splits_iff_roots_eq_three
    (φ := algebraMap K (AlgebraicClosure K)) ha).mp (IsAlgClosed.splits _)
  have hP := Cubic.eq_prod_three_roots ha h3
  refine ⟨x, y, z, fun t ↦ ?_⟩
  have h := congrArg (Polynomial.eval t) hP
  simp [P, Cubic.toPoly, Cubic.map] at h
  rw [map_ofNat] at h
  linear_combination h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R1.H2.R3.lean#L741-L771 (via LTS Wiki)
theorem exists_split_field (K : Type) [Field K] [NumberField K]
    (E : WeierstrassCurve.Affine K) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L),
      (∃ i : L, i ^ 2 = -1) ∧
      ∃ e₁ e₂ e₃ u v w : L,
        u ^ 2 = e₁ - e₂ ∧ v ^ 2 = e₁ - e₃ ∧ w ^ 2 = e₂ - e₃ ∧ ∀ x : L,
        4 * x ^ 3 + (E⁄L).b₂ * x ^ 2 + 2 * (E⁄L).b₄ * x + (E⁄L).b₆ =
          4 * (x - e₁) * (x - e₂) * (x - e₃) := by
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (k := AlgebraicClosure K) (-1) (n := 2)
    (by norm_num)
  obtain ⟨x, y, z, hxyz⟩ := split2_cubic K E.b₂ (2 * E.b₄) E.b₆ (by norm_num)
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (x - y) (n := 2) (by norm_num)
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (x - z) (n := 2) (by norm_num)
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (y - z) (n := 2) (by norm_num)
  let L := IntermediateField.adjoin K ({i, x, y, z, u, v, w} : Set (AlgebraicClosure K))
  have hfd : FiniteDimensional K L :=
    IntermediateField.finiteDimensional_adjoin fun a _ ↦ Algebra.IsIntegral.isIntegral a
  have hnf : NumberField L := NumberField.of_module_finite K L
  have hmem : ∀ a ∈ ({i, x, y, z, u, v, w} : Set (AlgebraicClosure K)), a ∈ L :=
    fun a ha ↦ IntermediateField.subset_adjoin K _ ha
  refine ⟨L, inferInstance, hnf, inferInstance, ⟨⟨i, hmem i (by simp)⟩, ?_⟩,
    ⟨x, hmem x (by simp)⟩, ⟨y, hmem y (by simp)⟩, ⟨z, hmem z (by simp)⟩,
    ⟨u, hmem u (by simp)⟩, ⟨v, hmem v (by simp)⟩, ⟨w, hmem w (by simp)⟩,
    ?_, ?_, ?_, fun t ↦ ?_⟩
  · apply (algebraMap L (AlgebraicClosure K)).injective
    rw [map_pow, map_neg, map_one]
    exact hi
  · apply (algebraMap L (AlgebraicClosure K)).injective
    rw [map_pow, map_sub]
    exact hu
  · apply (algebraMap L (AlgebraicClosure K)).injective
    rw [map_pow, map_sub]
    exact hv
  · apply (algebraMap L (AlgebraicClosure K)).injective
    rw [map_pow, map_sub]
    exact hw
  · have h := hxyz t.1
    rw [map_mul, map_ofNat] at h
    have e2 : (E⁄L).b₂ = algebraMap K L E.b₂ := WeierstrassCurve.map_b₂ _ _
    have e4 : (E⁄L).b₄ = algebraMap K L E.b₄ := WeierstrassCurve.map_b₄ _ _
    have e6 : (E⁄L).b₆ = algebraMap K L E.b₆ := WeierstrassCurve.map_b₆ _ _
    apply (algebraMap L (AlgebraicClosure K)).injective
    rw [e2, e4, e6]
    simp only [map_add, map_mul, map_pow, map_sub, map_ofNat,
      ← IsScalarTower.algebraMap_apply]
    exact h

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R2.H2 := by
  intro hres htest K _ _ _ E _
  obtain ⟨L, _, _, _, hi, he⟩ := exists_split_field K E
  have : (E⁄L).IsElliptic :=
    (inferInstance : (WeierstrassCurve.map E (algebraMap K L)).IsElliptic)
  obtain ⟨f, a, ha, hf⟩ := hres K L E
  obtain ⟨m, hm, hb⟩ := htest L (E⁄L) hi he
  exact ⟨padicValNat 2 a + m - 1, descend_test f a ha hf m hm hb⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R2_H2_R1
