import OMAStatements.S_mo_167606
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic

/-!
# Proof of MathOverflow 167606: Simple Sheaves Need Not Be Smooth Points of the Quot Scheme

Complete proof over any field `k` for `C = V(I_C) ⊂ P^4_k`, the union of the four
coordinate lines through `(0 : 0 : 0 : 0 : 1)`:
1. Monomial characterization and radicality of `I_C`.
2. Exact Hilbert function `dim_k (R_C)_m = 4m + 1`.
3. Affine open cover `D_+(w) ∪ D_+(u) = C` and Cech global sections `H^0(C, O_C) ≅ k`.
4. Exact Quot tangent space dimension `dim_k Hom_S(I_C, R_C)_0 = 24`.
5. Flatness of the explicit first-order deformation `J_1` over `k[ε]/(ε^2)`.
6. Second-order flatness obstruction: no flat lift `J_2` of `J_1` over `k[ε]/(ε^3)`.
-/

namespace OMA.S_mo_167606

open MvPolynomial

section MonomialStructure

variable {k : Type*} [Field k]

lemma castSucc_ne_four (i : Fin 4) : i.castSucc ≠ (4 : Fin 5) :=
  Fin.castSucc_ne_last i

lemma four_ne_castSucc (i : Fin 4) : (4 : Fin 5) ≠ i.castSucc :=
  (Fin.castSucc_ne_last i).symm

/-- An exponent vector `d : Fin 5 →₀ ℕ` is bad if it involves at least two distinct
variables among `x_0, x_1, x_2, x_3`. -/
def isBad (d : Fin 5 →₀ ℕ) : Prop :=
  ∃ (i j : Fin 4), i < j ∧ 0 < d i.castSucc ∧ 0 < d j.castSucc

instance (d : Fin 5 →₀ ℕ) : Decidable (isBad d) := by
  unfold isBad; infer_instance

lemma isBad_mono {a b : Fin 5 →₀ ℕ} (h : a ≤ b) (ha : isBad a) : isBad b := by
  rcases ha with ⟨i, j, hij, hi, hj⟩
  exact ⟨i, j, hij, lt_of_lt_of_le hi (h i.castSucc), lt_of_lt_of_le hj (h j.castSucc)⟩

lemma single_add_single_isBad {i j : Fin 4} (hij : i < j) :
    isBad (Finsupp.single i.castSucc 1 + Finsupp.single j.castSucc 1) := by
  refine ⟨i, j, hij, ?_, ?_⟩
  · simp [Fin.castSucc_inj, ne_of_lt hij]
  · simp [Fin.castSucc_inj, ne_of_gt hij]

lemma X_mul_X_mem_fourLinesIdeal {i j : Fin 4} (hij : i < j) :
    (X i.castSucc : MvPolynomial (Fin 5) k) * X j.castSucc ∈ fourLinesIdeal k := by
  apply Ideal.subset_span
  fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def]

lemma X_mul_X_mem_fourLinesIdeal_of_ne {i j : Fin 4} (hij : i ≠ j) :
    (X i.castSucc : MvPolynomial (Fin 5) k) * X j.castSucc ∈ fourLinesIdeal k := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact X_mul_X_mem_fourLinesIdeal h
  · rw [mul_comm]
    exact X_mul_X_mem_fourLinesIdeal h

/-- Exact monomial characterization of `fourLinesIdeal k`: a polynomial lies in `I_C`
iff every good monomial (involving at most one of `x_0, x_1, x_2, x_3`) has coefficient `0`. -/
lemma mem_fourLinesIdeal_iff {p : MvPolynomial (Fin 5) k} :
    p ∈ fourLinesIdeal k ↔ ∀ d : Fin 5 →₀ ℕ, ¬ isBad d → coeff d p = 0 := by
  constructor
  · intro hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · intro g hg d hd
      have hgen : ∃ (i j : Fin 4), i < j ∧ g = X i.castSucc * X j.castSucc := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, 1, by decide, rfl⟩
        · exact ⟨0, 2, by decide, rfl⟩
        · exact ⟨0, 3, by decide, rfl⟩
        · exact ⟨1, 2, by decide, rfl⟩
        · exact ⟨1, 3, by decide, rfl⟩
        · exact ⟨2, 3, by decide, rfl⟩
      rcases hgen with ⟨i, j, hij, rfl⟩
      have hX : (X i.castSucc : MvPolynomial (Fin 5) k) * X j.castSucc =
          monomial (Finsupp.single i.castSucc 1 + Finsupp.single j.castSucc 1) 1 := by
        rw [X, X, monomial_mul, one_mul]
      rw [hX, coeff_monomial, if_neg]
      intro heq
      exact hd (heq ▸ single_add_single_isBad hij)
    · intro d _; simp
    · intro x y _ _ hx hy d hd
      rw [coeff_add, hx d hd, hy d hd, add_zero]
    · intro r x _ hx d hd
      rw [smul_eq_mul, coeff_mul]
      apply Finset.sum_eq_zero
      intro ab hab
      rw [Finset.mem_antidiagonal] at hab
      have hnb : ¬ isBad ab.2 := fun hb => hd (isBad_mono (hab ▸ le_add_self) hb)
      rw [hx ab.2 hnb, mul_zero]
  · intro hp
    rw [p.as_sum]
    apply Ideal.sum_mem
    intro d hd
    have hbad : isBad d := by
      by_contra hnb
      exact (mem_support_iff.mp hd) (hp d hnb)
    rcases hbad with ⟨i, j, hij, hi, hj⟩
    let e : Fin 5 →₀ ℕ := Finsupp.single i.castSucc 1 + Finsupp.single j.castSucc 1
    have hle : e ≤ d := by
      intro t
      simp only [e, Finsupp.add_apply, Finsupp.single_apply]
      by_cases h1 : i.castSucc = t
      · subst h1
        have hne : j.castSucc ≠ i.castSucc := fun heq => (ne_of_gt hij) (Fin.castSucc_inj.mp heq)
        simp only [ite_true, if_neg hne, add_zero]
        exact hi
      · by_cases h2 : j.castSucc = t
        · subst h2
          simp only [if_neg h1, ite_true, zero_add]
          exact hj
        · simp only [if_neg h1, if_neg h2, add_zero]
          exact Nat.zero_le _
    have hmon : monomial d (coeff d p) =
        monomial (d - e) (coeff d p) * (X i.castSucc * X j.castSucc) := by
      rw [X, X, monomial_mul, monomial_mul, one_mul, mul_one, tsub_add_cancel_of_le hle]
    rw [hmon]
    exact Ideal.mul_mem_left _ _ (X_mul_X_mem_fourLinesIdeal hij)

/-- Evaluation onto the `i`-th coordinate line `L_i ≅ P^1_k`:
sends `x_i ↦ X_0`, `w ↦ X_1`, and `x_j ↦ 0` for `j ≠ i`. -/
noncomputable def evalLine (k : Type*) [Field k] (i : Fin 4) :
    MvPolynomial (Fin 5) k →+* MvPolynomial (Fin 2) k :=
  eval₂Hom C (fun t : Fin 5 =>
    if t = i.castSucc then X 0 else if t = 4 then X 1 else 0)

lemma evalLine_eq_zero_of_mem {p : MvPolynomial (Fin 5) k} (hp : p ∈ fourLinesIdeal k)
    (i : Fin 4) : evalLine k i p = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
  · intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      fin_cases i <;> simp [evalLine]
  · simp
  · intro x y _ _ hx hy; simp [hx, hy]
  · intro r x _ hx; simp [hx]

lemma evalLine_monomial (i : Fin 4) (d : Fin 5 →₀ ℕ) (c : k) :
    evalLine k i (monomial d c) =
      if ∀ t : Fin 5, t ≠ i.castSucc → t ≠ 4 → d t = 0 then
        monomial (Finsupp.single (0 : Fin 2) (d i.castSucc) + Finsupp.single 1 (d 4)) c
      else 0 := by
  rw [evalLine, eval₂Hom_monomial, Finsupp.prod]
  split_ifs with hall
  · have hsub : d.support ⊆ {i.castSucc, 4} := by
      intro t ht
      rw [Finset.mem_insert, Finset.mem_singleton]
      by_contra hne
      push Not at hne
      exact (Finsupp.mem_support_iff.mp ht) (hall t hne.1 hne.2)
    rw [Finset.prod_subset hsub (fun t _ ht => by simp [Finsupp.notMem_support_iff.mp ht])]
    rw [Finset.prod_pair (castSucc_ne_four i)]
    simp [four_ne_castSucc i, X, monomial_pow, monomial_mul, Finsupp.smul_single, C_mul_monomial]
  · push Not at hall
    rcases hall with ⟨t, hti, ht4, hdt⟩
    have hzero : (∏ x ∈ d.support,
        (if x = i.castSucc then (X 0 : MvPolynomial (Fin 2) k) else if x = 4 then X 1 else 0) ^
          d x) = 0 := by
      apply Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hdt)
      simp [hti, ht4, hdt]
    rw [hzero, mul_zero]

lemma coeff_evalLine_single (i : Fin 4) (a b : ℕ) (p : MvPolynomial (Fin 5) k) :
    coeff (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b) (evalLine k i p) =
      coeff (Finsupp.single i.castSucc a + Finsupp.single 4 b) p := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [evalLine_monomial]
    split_ifs with hall
    · rw [coeff_monomial, coeff_monomial]
      have hiff : (Finsupp.single (0 : Fin 2) (d i.castSucc) + Finsupp.single 1 (d 4) =
            Finsupp.single 0 a + Finsupp.single 1 b) ↔
          (d = Finsupp.single i.castSucc a + Finsupp.single 4 b) := by
        constructor
        · intro heq
          have h0 : d i.castSucc = a := by
            have := congr_arg (fun f => f 0) heq; simpa using this
          have h1 : d 4 = b := by
            have := congr_arg (fun f => f 1) heq; simpa using this
          ext t
          by_cases ht1 : t = i.castSucc
          · subst ht1
            simp [h0, four_ne_castSucc i]
          · by_cases ht2 : t = 4
            · subst ht2
              simp [h1, castSucc_ne_four i]
            · simp [hall t ht1 ht2, Ne.symm ht1, Ne.symm ht2]
        · intro heq
          subst heq
          simp [castSucc_ne_four i, four_ne_castSucc i]
      by_cases h1 : d = Finsupp.single i.castSucc a + Finsupp.single 4 b
      · rw [if_pos (hiff.mpr h1), if_pos h1]
      · rw [if_neg (mt hiff.mp h1), if_neg h1]
    · rw [coeff_zero, coeff_monomial, if_neg]
      intro heq
      apply hall
      intro t hti ht4
      subst heq
      simp [Ne.symm hti, Ne.symm ht4]
  | add p q hp hq =>
    simp [map_add, coeff_add, hp, hq]

lemma good_monom_decomp {d : Fin 5 →₀ ℕ} (hd : ¬ isBad d) :
    d = Finsupp.single 4 (d 4) ∨
      ∃ i : Fin 4, 0 < d i.castSucc ∧
        d = Finsupp.single i.castSucc (d i.castSucc) + Finsupp.single 4 (d 4) := by
  by_cases hzero : ∀ i : Fin 4, d i.castSucc = 0
  · left
    ext t
    fin_cases t
    · simpa using hzero 0
    · simpa using hzero 1
    · simpa using hzero 2
    · simpa using hzero 3
    · simp
  · push Not at hzero
    rcases hzero with ⟨i, hi⟩
    right
    refine ⟨i, Nat.pos_of_ne_zero hi, ?_⟩
    ext t
    by_cases ht4 : t = 4
    · subst ht4
      simp [castSucc_ne_four i]
    · have htlt : t.1 < 4 := by omega
      let j : Fin 4 := ⟨t.1, htlt⟩
      have htj : t = j.castSucc := by ext; rfl
      rw [htj]
      by_cases hij : j = i
      · subst hij
        simp [four_ne_castSucc j]
      · have hdj : d j.castSucc = 0 := by
          by_contra hne
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · exact hd ⟨j, i, hlt, Nat.pos_of_ne_zero hne, Nat.pos_of_ne_zero hi⟩
          · exact hd ⟨i, j, hgt, Nat.pos_of_ne_zero hi, Nat.pos_of_ne_zero hne⟩
        simp [hdj, Fin.castSucc_inj, Ne.symm hij, four_ne_castSucc j]

lemma mem_fourLinesIdeal_iff_evalLine {p : MvPolynomial (Fin 5) k} :
    p ∈ fourLinesIdeal k ↔ ∀ i : Fin 4, evalLine k i p = 0 := by
  constructor
  · exact evalLine_eq_zero_of_mem
  · intro hall
    rw [mem_fourLinesIdeal_iff]
    intro d hd
    rcases good_monom_decomp hd with h | ⟨i, _, h⟩
    · have h0 := coeff_evalLine_single (0 : Fin 4) 0 (d 4) p
      rw [hall 0, coeff_zero] at h0
      rw [h]
      simpa using h0.symm
    · have h0 := coeff_evalLine_single i (d i.castSucc) (d 4) p
      rw [hall i, coeff_zero] at h0
      rw [h]
      exact h0.symm

/-- Conjunct 1: `fourLinesIdeal k` is a radical ideal. -/
theorem isRadical_fourLinesIdeal (k : Type*) [Field k] : (fourLinesIdeal k).IsRadical := by
  intro p hp
  rcases hp with ⟨n, hn⟩
  rw [mem_fourLinesIdeal_iff_evalLine] at hn ⊢
  intro i
  have hpow : (evalLine k i p) ^ n = 0 := by
    rw [← map_pow]
    exact hn i
  exact eq_zero_of_pow_eq_zero hpow

end MonomialStructure

section HilbertFunction

variable {k : Type*} [Field k]

/-- Index type for the `4m + 1` good monomials of total degree `m`:
`Sum.inl ()` indexes `w^m`, and `Sum.inr (i, a)` indexes `x_i^(a+1) w^(m - a - 1)`. -/
abbrev GoodIdx (m : ℕ) : Type := Unit ⊕ (Fin 4 × Fin m)

/-- Exponent vector of the good monomial indexed by `idx : GoodIdx m`. -/
noncomputable def goodMonom (m : ℕ) : GoodIdx m → (Fin 5 →₀ ℕ)
  | Sum.inl () => Finsupp.single 4 m
  | Sum.inr (i, a) => Finsupp.single i.castSucc (a.1 + 1) + Finsupp.single 4 (m - (a.1 + 1))

lemma goodMonom_not_isBad (m : ℕ) (idx : GoodIdx m) : ¬ isBad (goodMonom m idx) := by
  cases idx with
  | inl u =>
    rintro ⟨i, j, _, hi, _⟩
    simp [goodMonom, four_ne_castSucc i] at hi
  | inr ia =>
    rcases ia with ⟨i, a⟩
    rintro ⟨r, s, hrs, hr, hs⟩
    simp only [goodMonom, Finsupp.add_apply, Finsupp.single_apply, Fin.castSucc_inj,
      if_neg (four_ne_castSucc r), if_neg (four_ne_castSucc s), add_zero] at hr hs
    have hri : i = r := by by_contra hne; simp [hne] at hr
    have hsi : i = s := by by_contra hne; simp [hne] at hs
    exact (ne_of_lt hrs) (hri.symm.trans hsi)

lemma goodMonom_injective (m : ℕ) : Function.Injective (goodMonom m) := by
  intro x y hxy
  cases x with
  | inl u =>
    cases y with
    | inl v => rfl
    | inr jb =>
      rcases jb with ⟨j, b⟩
      have h := congr_arg (fun f => f j.castSucc) hxy
      simp [goodMonom, four_ne_castSucc j] at h
  | inr ia =>
    rcases ia with ⟨i, a⟩
    cases y with
    | inl v =>
      have h := congr_arg (fun f => f i.castSucc) hxy
      simp [goodMonom, four_ne_castSucc i] at h
    | inr jb =>
      rcases jb with ⟨j, b⟩
      have hi := congr_arg (fun f => f i.castSucc) hxy
      simp only [goodMonom, Finsupp.add_apply, Finsupp.single_apply, Fin.castSucc_inj,
        if_neg (four_ne_castSucc i), add_zero, ite_true] at hi
      have hij : j = i := by by_contra hne; simp [hne] at hi
      subst hij
      simp only [ite_true] at hi
      have hab : a = b := by ext; omega
      subst hab
      rfl

private lemma degree_eq_of_isHomogeneous {p : MvPolynomial (Fin 5) k} {m : ℕ}
    (hp : p.IsHomogeneous m) {d : Fin 5 →₀ ℕ} (hd : coeff d p ≠ 0) :
    Finsupp.degree d = m := by
  rw [Finsupp.degree_eq_weight_one]
  exact hp hd

lemma goodMonom_deg (m : ℕ) (idx : GoodIdx m) :
    Finsupp.degree (goodMonom m idx) = m := by
  cases idx with
  | inl u => simp [goodMonom]
  | inr ia =>
    rcases ia with ⟨i, a⟩
    have hle : a.1 + 1 ≤ m := a.2
    rw [goodMonom, map_add, Finsupp.degree_single, Finsupp.degree_single]
    omega

lemma goodMonom_mem_homogeneous (m : ℕ) (idx : GoodIdx m) (c : k) :
    monomial (goodMonom m idx) c ∈ homogeneousSubmodule (Fin 5) k m := by
  rw [mem_homogeneousSubmodule]
  exact isHomogeneous_monomial c (goodMonom_deg m idx)

lemma goodMonom_surj {m : ℕ} {d : Fin 5 →₀ ℕ} (hd : ¬ isBad d)
    (hdeg : Finsupp.degree d = m) :
    ∃ idx : GoodIdx m, goodMonom m idx = d := by
  rcases good_monom_decomp hd with h | ⟨i, hi, h⟩
  · refine ⟨Sum.inl (), ?_⟩
    have h4 : d 4 = m := by
      rw [h, Finsupp.degree_single] at hdeg
      exact hdeg
    rw [h, h4]; rfl
  · have hsum : d i.castSucc + d 4 = m := by
      rw [h, map_add, Finsupp.degree_single, Finsupp.degree_single] at hdeg
      exact hdeg
    have hlt : d i.castSucc - 1 < m := by omega
    refine ⟨Sum.inr (i, ⟨d i.castSucc - 1, hlt⟩), ?_⟩
    simp only [goodMonom]
    have h1 : d i.castSucc - 1 + 1 = d i.castSucc := Nat.sub_add_cancel hi
    have h2 : m - d i.castSucc = d 4 := by omega
    rw [h1, h2, ← h]

/-- Inverse linear map reconstructing a degree-`m` element of `R_C` from its `4m + 1`
good-monomial coefficients. -/
noncomputable def funToGradedPart (k : Type*) [Field k] (m : ℕ) :
    (GoodIdx m → k) →ₗ[k] gradedPart k m where
  toFun v :=
    ⟨Ideal.Quotient.mk (fourLinesIdeal k) (∑ idx : GoodIdx m, monomial (goodMonom m idx) (v idx)),
      ⟨∑ idx : GoodIdx m, monomial (goodMonom m idx) (v idx),
        Submodule.sum_mem _ (fun idx _ => goodMonom_mem_homogeneous m idx (v idx)), rfl⟩⟩
  map_add' v w := by
    ext
    simp only [Submodule.coe_add, Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c v := by
    ext
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    change (Ideal.Quotient.mkₐ k (fourLinesIdeal k)) _ =
      c • (Ideal.Quotient.mkₐ k (fourLinesIdeal k)) _
    rw [← map_smul, Finset.smul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro idx _
    rw [smul_monomial, smul_eq_mul]

/-- Linear equivalence `(GoodIdx m → k) ≃ₗ[k] (R_C)_m`. -/
noncomputable def gradedPartEquiv (k : Type*) [Field k] (m : ℕ) :
    (GoodIdx m → k) ≃ₗ[k] gradedPart k m :=
  LinearEquiv.ofBijective (funToGradedPart k m) (by
    constructor
    · intro v w hvw
      have hmk : Ideal.Quotient.mk (fourLinesIdeal k)
          (∑ idx : GoodIdx m, monomial (goodMonom m idx) (v idx)) =
          Ideal.Quotient.mk (fourLinesIdeal k)
          (∑ idx : GoodIdx m, monomial (goodMonom m idx) (w idx)) :=
        congr_arg Subtype.val hvw
      rw [Ideal.Quotient.eq, mem_fourLinesIdeal_iff] at hmk
      ext idx
      have h0 := hmk (goodMonom m idx) (goodMonom_not_isBad m idx)
      rw [coeff_sub, coeff_sum, coeff_sum, sub_eq_zero] at h0
      have hv : ∑ j : GoodIdx m, coeff (goodMonom m idx) (monomial (goodMonom m j) (v j)) = v idx := by
        rw [Finset.sum_eq_single idx]
        · simp
        · intro j _ hji; rw [coeff_monomial, if_neg (fun h => hji (goodMonom_injective m h))]
        · intro h; exact (h (Finset.mem_univ idx)).elim
      have hw : ∑ j : GoodIdx m, coeff (goodMonom m idx) (monomial (goodMonom m j) (w j)) = w idx := by
        rw [Finset.sum_eq_single idx]
        · simp
        · intro j _ hji; rw [coeff_monomial, if_neg (fun h => hji (goodMonom_injective m h))]
        · intro h; exact (h (Finset.mem_univ idx)).elim
      rwa [hv, hw] at h0
    · rintro ⟨x, p, hp, rfl⟩
      refine ⟨fun idx => coeff (goodMonom m idx) p, ?_⟩
      ext
      change Ideal.Quotient.mk (fourLinesIdeal k) _ = Ideal.Quotient.mk (fourLinesIdeal k) p
      rw [Ideal.Quotient.eq, mem_fourLinesIdeal_iff]
      intro d hd
      rw [coeff_sub, coeff_sum]
      by_cases hdeg : Finsupp.degree d = m
      · rcases goodMonom_surj hd hdeg with ⟨idx, hidx⟩
        rw [Finset.sum_eq_single idx]
        · dsimp only; rw [hidx, coeff_monomial, if_pos rfl, sub_self]
        · intro j _ hji
          rw [coeff_monomial, if_neg (fun heq => hji (goodMonom_injective m (heq.trans hidx.symm)))]
        · intro h; exact (h (Finset.mem_univ idx)).elim
      · have h0 : coeff d p = 0 := by
          have hhom := (mem_homogeneousSubmodule (n := m) (p := p)).mp hp
          by_contra hne
          exact hdeg (degree_eq_of_isHomogeneous hhom hne)
        rw [h0, sub_zero]
        apply Finset.sum_eq_zero
        intro j _
        rw [coeff_monomial, if_neg]
        intro heq
        exact hdeg (heq ▸ goodMonom_deg m j))

/-- Conjunct 2: exact Hilbert function `dim_k (R_C)_m = 4m + 1`. -/
theorem finrank_gradedPart (k : Type*) [Field k] (m : ℕ) :
    Module.finrank k (gradedPart k m) = 4 * m + 1 := by
  rw [← (gradedPartEquiv k m).finrank_eq, Module.finrank_pi, Fintype.card_sum,
    Fintype.card_unit, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  omega

end HilbertFunction

section AffineCoverAndSimplicity

variable {k : Type*} [Field k]

/-- Conjunct 3: `D_+(w) ∪ D_+(x_0 + x_1 + x_2 + x_3)` covers `C = Proj R_C`. -/
theorem cover_sq_mem (k : Type*) [Field k] (i : Fin 5) :
    (X i : MvPolynomial (Fin 5) k) ^ 2 ∈
      Ideal.span {X (4 : Fin 5), X 0 + X 1 + X 2 + X 3} ⊔ fourLinesIdeal k := by
  set Iu : Ideal (MvPolynomial (Fin 5) k) := Ideal.span {X (4 : Fin 5), X 0 + X 1 + X 2 + X 3}
  have hw : (X (4 : Fin 5) : MvPolynomial (Fin 5) k) ∈ Iu := Ideal.subset_span (by simp)
  have hu : (X (0 : Fin 5) + X 1 + X 2 + X 3 : MvPolynomial (Fin 5) k) ∈ Iu :=
    Ideal.subset_span (by simp)
  have hmem_l : ∀ p ∈ Iu, p ∈ Iu ⊔ fourLinesIdeal k := fun p hp => Ideal.mem_sup_left hp
  have hmem_r : ∀ p ∈ fourLinesIdeal k, p ∈ Iu ⊔ fourLinesIdeal k := fun p hp => Ideal.mem_sup_right hp
  fin_cases i
  · change (X (0 : Fin 5) : MvPolynomial (Fin 5) k) ^ 2 ∈ _
    have h : (X (0 : Fin 5) : MvPolynomial (Fin 5) k) ^ 2 =
        X 0 * (X 0 + X 1 + X 2 + X 3) - (X 0 * X 1 + X 0 * X 2 + X 0 * X 3) := by ring
    rw [h]
    exact Ideal.sub_mem _ (hmem_l _ (Ideal.mul_mem_left _ _ hu))
      (hmem_r _ (Ideal.add_mem _ (Ideal.add_mem _
        (X_mul_X_mem_fourLinesIdeal (i := 0) (j := 1) (by decide))
        (X_mul_X_mem_fourLinesIdeal (i := 0) (j := 2) (by decide)))
        (X_mul_X_mem_fourLinesIdeal (i := 0) (j := 3) (by decide))))
  · change (X (1 : Fin 5) : MvPolynomial (Fin 5) k) ^ 2 ∈ _
    have h : (X (1 : Fin 5) : MvPolynomial (Fin 5) k) ^ 2 =
        X 1 * (X 0 + X 1 + X 2 + X 3) - (X 0 * X 1 + X 1 * X 2 + X 1 * X 3) := by ring
    rw [h]
    exact Ideal.sub_mem _ (hmem_l _ (Ideal.mul_mem_left _ _ hu))
      (hmem_r _ (Ideal.add_mem _ (Ideal.add_mem _
        (X_mul_X_mem_fourLinesIdeal (i := 0) (j := 1) (by decide))
        (X_mul_X_mem_fourLinesIdeal (i := 1) (j := 2) (by decide)))
        (X_mul_X_mem_fourLinesIdeal (i := 1) (j := 3) (by decide))))
  · change (X (2 : Fin 5) : MvPolynomial (Fin 5) k) ^ 2 ∈ _
    have h : (X (2 : Fin 5) : MvPolynomial (Fin 5) k) ^ 2 =
        X 2 * (X 0 + X 1 + X 2 + X 3) - (X 0 * X 2 + X 1 * X 2 + X 2 * X 3) := by ring
    rw [h]
    exact Ideal.sub_mem _ (hmem_l _ (Ideal.mul_mem_left _ _ hu))
      (hmem_r _ (Ideal.add_mem _ (Ideal.add_mem _
        (X_mul_X_mem_fourLinesIdeal (i := 0) (j := 2) (by decide))
        (X_mul_X_mem_fourLinesIdeal (i := 1) (j := 2) (by decide)))
        (X_mul_X_mem_fourLinesIdeal (i := 2) (j := 3) (by decide))))
  · change (X (3 : Fin 5) : MvPolynomial (Fin 5) k) ^ 2 ∈ _
    have h : (X (3 : Fin 5) : MvPolynomial (Fin 5) k) ^ 2 =
        X 3 * (X 0 + X 1 + X 2 + X 3) - (X 0 * X 3 + X 1 * X 3 + X 2 * X 3) := by ring
    rw [h]
    exact Ideal.sub_mem _ (hmem_l _ (Ideal.mul_mem_left _ _ hu))
      (hmem_r _ (Ideal.add_mem _ (Ideal.add_mem _
        (X_mul_X_mem_fourLinesIdeal (i := 0) (j := 3) (by decide))
        (X_mul_X_mem_fourLinesIdeal (i := 1) (j := 3) (by decide)))
        (X_mul_X_mem_fourLinesIdeal (i := 2) (j := 3) (by decide))))
  · change (X (4 : Fin 5) : MvPolynomial (Fin 5) k) ^ 2 ∈ _
    rw [sq]
    exact hmem_l _ (Ideal.mul_mem_left _ _ hw)

/-- Dehomogenization homomorphism `R_C →+* k[T]` along the `i`-th line (`x_i ↦ T`, `w ↦ 1`,
`x_j ↦ 0` for `j ≠ i`). -/
noncomputable def rho (k : Type*) [Field k] (i : Fin 4) : FourLinesRing k →+* Polynomial k :=
  Ideal.Quotient.lift (fourLinesIdeal k)
    (eval₂Hom Polynomial.C (fun t : Fin 5 =>
      if t = i.castSucc then Polynomial.X else if t = 4 then 1 else 0))
    (by
      intro p hp
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
      · intro g hg
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
          fin_cases i <;> simp
      · simp
      · intro x y _ _ hx hy; simp [map_add, hx, hy]
      · intro r x _ hx; simp [smul_eq_mul, map_mul, hx])

lemma rho_wBar (i : Fin 4) : rho k i (wBar k) = 1 := by
  simp [rho, wBar, four_ne_castSucc i]

lemma rho_uBar (i : Fin 4) : rho k i (uBar k) = Polynomial.X := by
  fin_cases i <;> simp [rho, uBar]

lemma rho_algebraMap (i : Fin 4) (c : k) :
    rho k i (algebraMap k (FourLinesRing k) c) = Polynomial.C c := by
  change rho k i (Ideal.Quotient.mk (fourLinesIdeal k) (C c)) = Polynomial.C c
  simp [rho]

lemma rho_monomial (i : Fin 4) (d : Fin 5 →₀ ℕ) (c : k) :
    rho k i (Ideal.Quotient.mk (fourLinesIdeal k) (monomial d c)) =
      if ∀ t : Fin 5, t ≠ i.castSucc → t ≠ 4 → d t = 0 then
        Polynomial.C c * Polynomial.X ^ (d i.castSucc)
      else 0 := by
  simp only [rho, Ideal.Quotient.lift_mk, eval₂Hom_monomial, Finsupp.prod]
  split_ifs with hall
  · congr 1
    have hsub : d.support ⊆ {i.castSucc, 4} := by
      intro t ht
      rw [Finset.mem_insert, Finset.mem_singleton]
      by_contra hne
      push Not at hne
      exact (Finsupp.mem_support_iff.mp ht) (hall t hne.1 hne.2)
    rw [Finset.prod_subset hsub (fun t _ ht => by simp [Finsupp.notMem_support_iff.mp ht])]
    rw [Finset.prod_pair (castSucc_ne_four i)]
    simp [four_ne_castSucc i]
  · push Not at hall
    rcases hall with ⟨t, hti, ht4, hdt⟩
    have hzero : (∏ x ∈ d.support,
        (if x = i.castSucc then (Polynomial.X : Polynomial k) else if x = 4 then 1 else 0) ^
          d x) = 0 := by
      apply Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hdt)
      simp [hti, ht4, hdt]
    rw [hzero, mul_zero]

lemma rho_coeff_of_homogeneous {n : ℕ} {p : MvPolynomial (Fin 5) k}
    (hp : p ∈ homogeneousSubmodule (Fin 5) k n) (i : Fin 4) (a : ℕ) :
    (rho k i (Ideal.Quotient.mk (fourLinesIdeal k) p)).coeff a =
      if a ≤ n then
        coeff (Finsupp.single i.castSucc a + Finsupp.single 4 (n - a)) p
      else 0 := by
  have hhom := (mem_homogeneousSubmodule (n := n) (p := p)).mp hp
  conv_lhs => rw [p.as_sum]
  rw [map_sum, map_sum, Polynomial.finsetSum_coeff]
  split_ifs with hle
  · conv_rhs => rw [p.as_sum]
    rw [coeff_sum]
    apply Finset.sum_congr rfl
    intro d hd
    have hdeg : Finsupp.degree d = n := degree_eq_of_isHomogeneous hhom (mem_support_iff.mp hd)
    rw [rho_monomial, coeff_monomial]
    split_ifs with hall hdeq hdeq2
    · subst hdeq
      simp [four_ne_castSucc i]
    · rw [Polynomial.coeff_C_mul_X_pow]
      by_cases hda : a = d i.castSucc
      · exfalso
        apply hdeq
        ext t
        by_cases ht1 : t = i.castSucc
        · subst ht1
          simp [hda, four_ne_castSucc i]
        · by_cases ht2 : t = 4
          · subst ht2
            have hsub : d.support ⊆ {i.castSucc, 4} := by
              intro s hs
              rw [Finset.mem_insert, Finset.mem_singleton]
              by_contra hne; push Not at hne
              exact (Finsupp.mem_support_iff.mp hs) (hall s hne.1 hne.2)
            have hsum : d i.castSucc + d 4 = n := by
              rw [← hdeg, Finsupp.degree_apply]
              rw [Finset.sum_subset hsub (fun s _ hs => Finsupp.notMem_support_iff.mp hs)]
              rw [Finset.sum_pair (castSucc_ne_four i)]
            simp only [Finsupp.add_apply, Finsupp.single_apply, if_neg (castSucc_ne_four i),
              ite_true, zero_add]
            omega
          · simp [hall t ht1 ht2, Ne.symm ht1, Ne.symm ht2]
      · rw [if_neg hda]
    · exfalso
      apply hall
      intro t hti ht4
      subst hdeq2
      simp [Ne.symm hti, Ne.symm ht4]
    · simp
  · apply Finset.sum_eq_zero
    intro d hd
    have hdeg : Finsupp.degree d = n := degree_eq_of_isHomogeneous hhom (mem_support_iff.mp hd)
    rw [rho_monomial]
    split_ifs with hall
    · rw [Polynomial.coeff_C_mul_X_pow, if_neg]
      intro hda
      have hle_d : d i.castSucc ≤ n := by
        rw [← hdeg, Finsupp.degree_apply]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finsupp.mem_support_iff.mpr (by omega))
      omega
    · simp

lemma rho_eq_imp_eq_of_mem_gradedPart {n : ℕ} {x y : FourLinesRing k}
    (hx : x ∈ gradedPart k n) (hy : y ∈ gradedPart k n)
    (h : ∀ i : Fin 4, rho k i x = rho k i y) : x = y := by
  rcases hx with ⟨p, hp, rfl⟩
  rcases hy with ⟨q, hq, rfl⟩
  change Ideal.Quotient.mk (fourLinesIdeal k) p = Ideal.Quotient.mk (fourLinesIdeal k) q
  rw [Ideal.Quotient.eq, mem_fourLinesIdeal_iff]
  intro d hd
  rw [coeff_sub, sub_eq_zero]
  by_cases hdeg : Finsupp.degree d = n
  · rcases goodMonom_surj hd hdeg with ⟨idx, rfl⟩
    cases idx with
    | inl u =>
      have h0 := congr_arg (fun f : Polynomial k => f.coeff 0) (h 0)
      change (rho k 0 (Ideal.Quotient.mk (fourLinesIdeal k) p)).coeff 0 =
        (rho k 0 (Ideal.Quotient.mk (fourLinesIdeal k) q)).coeff 0 at h0
      rw [rho_coeff_of_homogeneous hp 0 0, rho_coeff_of_homogeneous hq 0 0] at h0
      simpa [goodMonom] using h0
    | inr ia =>
      rcases ia with ⟨i, a⟩
      have h0 := congr_arg (fun f : Polynomial k => f.coeff (a.1 + 1)) (h i)
      change (rho k i (Ideal.Quotient.mk (fourLinesIdeal k) p)).coeff (a.1 + 1) =
        (rho k i (Ideal.Quotient.mk (fourLinesIdeal k) q)).coeff (a.1 + 1) at h0
      rw [rho_coeff_of_homogeneous hp i (a.1 + 1), rho_coeff_of_homogeneous hq i (a.1 + 1)] at h0
      have hle : a.1 + 1 ≤ n := a.2
      simpa [goodMonom, hle] using h0
  · have hp0 : coeff d p = 0 := by
      by_contra hne
      exact hdeg (degree_eq_of_isHomogeneous ((mem_homogeneousSubmodule (n := n) (p := p)).mp hp) hne)
    have hq0 : coeff d q = 0 := by
      by_contra hne
      exact hdeg (degree_eq_of_isHomogeneous ((mem_homogeneousSubmodule (n := n) (p := q)).mp hq) hne)
    rw [hp0, hq0]

lemma wBar_pow_mem_gradedPart (n : ℕ) : wBar k ^ n ∈ gradedPart k n := by
  refine ⟨X 4 ^ n, ?_, by simp [wBar]⟩
  change X 4 ^ n ∈ homogeneousSubmodule (Fin 5) k n
  rw [mem_homogeneousSubmodule]
  simpa using (isHomogeneous_X k (4 : Fin 5)).pow n

lemma uBar_pow_mem_gradedPart (n : ℕ) : uBar k ^ n ∈ gradedPart k n := by
  refine ⟨(X 0 + X 1 + X 2 + X 3) ^ n, ?_, by simp [uBar]⟩
  change (X 0 + X 1 + X 2 + X 3) ^ n ∈ homogeneousSubmodule (Fin 5) k n
  rw [mem_homogeneousSubmodule]
  have h1 : (X (0 : Fin 5) + X 1 + X 2 + X 3 : MvPolynomial (Fin 5) k).IsHomogeneous 1 :=
    (((isHomogeneous_X k 0).add (isHomogeneous_X k 1)).add (isHomogeneous_X k 2)).add
      (isHomogeneous_X k 3)
  simpa using h1.pow n

lemma loc_mk_mul_cancel {R : Type*} [CommRing R] {S : Submonoid R} (a : R) (s : S) :
    Localization.mk (a * s.1) s = algebraMap R (Localization S) a := by
  rw [← Localization.mk_one_eq_algebraMap, Localization.mk_eq_mk_iff]
  exact Localization.r_of_eq (by simp [mul_comm])

/-- Conjunct 4: Every compatible Cech global section `(z₁, z₂) ∈ O_C(D_+(w)) × O_C(D_+(u))`
is a constant in `k`, establishing `H^0(C, O_C) ≅ k` (simplicity of `O_C`). -/
theorem cech_global_sections (k : Type*) [Field k]
    (z₁ : Localization.Away (wBar k)) (z₂ : Localization.Away (uBar k))
    (hz₁ : z₁ ∈ degZeroLoc k (wBar k)) (hz₂ : z₂ ∈ degZeroLoc k (uBar k))
    (hglue : resW k z₁ = resU k z₂) :
    ∃ c : k,
      z₁ = algebraMap (FourLinesRing k) (Localization.Away (wBar k))
        (algebraMap k (FourLinesRing k) c) ∧
      z₂ = algebraMap (FourLinesRing k) (Localization.Away (uBar k))
        (algebraMap k (FourLinesRing k) c) := by
  rcases hz₁ with ⟨n₁, x₁, hx₁, rfl⟩
  rcases hz₂ with ⟨n₂, x₂, hx₂, rfl⟩
  have hresW : resW k (Localization.mk x₁ (⟨wBar k ^ n₁, ⟨n₁, rfl⟩⟩ : Submonoid.powers (wBar k))) *
      algebraMap (FourLinesRing k) (Localization.Away (wBar k * uBar k)) (wBar k ^ n₁) =
      algebraMap (FourLinesRing k) (Localization.Away (wBar k * uBar k)) x₁ := by
    have hmul : Localization.mk x₁ (⟨wBar k ^ n₁, ⟨n₁, rfl⟩⟩ : Submonoid.powers (wBar k)) *
        algebraMap (FourLinesRing k) (Localization.Away (wBar k)) (wBar k ^ n₁) =
        algebraMap (FourLinesRing k) (Localization.Away (wBar k)) x₁ := by
      rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, mul_one]
      exact loc_mk_mul_cancel x₁ (⟨wBar k ^ n₁, ⟨n₁, rfl⟩⟩ : Submonoid.powers (wBar k))
    have := congr_arg (resW k) hmul
    simp only [map_mul, resW, IsLocalization.Away.lift_eq] at this
    exact this
  have hresU : resU k (Localization.mk x₂ (⟨uBar k ^ n₂, ⟨n₂, rfl⟩⟩ : Submonoid.powers (uBar k))) *
      algebraMap (FourLinesRing k) (Localization.Away (wBar k * uBar k)) (uBar k ^ n₂) =
      algebraMap (FourLinesRing k) (Localization.Away (wBar k * uBar k)) x₂ := by
    have hmul : Localization.mk x₂ (⟨uBar k ^ n₂, ⟨n₂, rfl⟩⟩ : Submonoid.powers (uBar k)) *
        algebraMap (FourLinesRing k) (Localization.Away (uBar k)) (uBar k ^ n₂) =
        algebraMap (FourLinesRing k) (Localization.Away (uBar k)) x₂ := by
      rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, mul_one]
      exact loc_mk_mul_cancel x₂ (⟨uBar k ^ n₂, ⟨n₂, rfl⟩⟩ : Submonoid.powers (uBar k))
    have := congr_arg (resU k) hmul
    simp only [map_mul, resU, IsLocalization.Away.lift_eq] at this
    exact this
  have heq_alg : algebraMap (FourLinesRing k) (Localization.Away (wBar k * uBar k))
      (x₁ * uBar k ^ n₂) =
      algebraMap (FourLinesRing k) (Localization.Away (wBar k * uBar k))
      (x₂ * wBar k ^ n₁) := by
    rw [map_mul, map_mul, ← hresW, ← hresU, hglue]
    ring
  rcases (IsLocalization.eq_iff_exists (Submonoid.powers (wBar k * uBar k))
      (Localization.Away (wBar k * uBar k))).mp heq_alg with ⟨⟨s, m, rfl⟩, hs⟩
  have hrho : ∀ i : Fin 4, rho k i x₁ * Polynomial.X ^ n₂ = rho k i x₂ := by
    intro i
    have h := congr_arg (rho k i) hs
    simp only [map_mul, map_pow, rho_wBar, rho_uBar, one_mul, one_pow, mul_one] at h
    have hne : (Polynomial.X : Polynomial k) ^ m ≠ 0 := pow_ne_zero m Polynomial.X_ne_zero
    exact mul_left_cancel₀ hne h
  rcases hx₁ with ⟨p₁, hp₁, hxp₁⟩
  rcases hx₂ with ⟨p₂, hp₂, hxp₂⟩
  have hxp₁' : Ideal.Quotient.mk (fourLinesIdeal k) p₁ = x₁ := hxp₁
  have hxp₂' : Ideal.Quotient.mk (fourLinesIdeal k) p₂ = x₂ := hxp₂
  subst hxp₁' hxp₂'
  set c : k := coeff (Finsupp.single 4 n₁) p₁
  have hrho1 : ∀ i : Fin 4,
      rho k i (Ideal.Quotient.mk (fourLinesIdeal k) p₁) = Polynomial.C c := by
    intro i
    ext a
    cases a with
    | zero =>
      rw [rho_coeff_of_homogeneous hp₁ i 0]
      simp [c]
    | succ a =>
      rw [Polynomial.coeff_C, if_neg (Nat.succ_ne_zero a)]
      have hcoeff := congr_arg (fun f : Polynomial k => f.coeff (a + 1 + n₂)) (hrho i)
      rw [Polynomial.coeff_mul_X_pow] at hcoeff
      have hgt : ¬ a + 1 + n₂ ≤ n₂ := by omega
      have h0 : (rho k i (Ideal.Quotient.mk (fourLinesIdeal k) p₂)).coeff (a + 1 + n₂) = 0 := by
        rw [rho_coeff_of_homogeneous hp₂ i (a + 1 + n₂), if_neg hgt]
      simpa [h0] using hcoeff
  have hrho2 : ∀ i : Fin 4,
      rho k i (Ideal.Quotient.mk (fourLinesIdeal k) p₂) = Polynomial.C c * Polynomial.X ^ n₂ := by
    intro i
    rw [← hrho i, hrho1 i]
  have hx1_eq : Ideal.Quotient.mk (fourLinesIdeal k) p₁ =
      algebraMap k (FourLinesRing k) c * wBar k ^ n₁ := by
    apply rho_eq_imp_eq_of_mem_gradedPart ⟨p₁, hp₁, rfl⟩
      (by
        have hsm := Submodule.smul_mem (gradedPart k n₁) c (wBar_pow_mem_gradedPart n₁)
        exact (Algebra.smul_def c (wBar k ^ n₁)) ▸ hsm)
    intro i
    change rho k i (Ideal.Quotient.mk (fourLinesIdeal k) p₁) = _
    rw [hrho1 i, map_mul, map_pow, rho_algebraMap, rho_wBar, one_pow, mul_one]
  have hx2_eq : Ideal.Quotient.mk (fourLinesIdeal k) p₂ =
      algebraMap k (FourLinesRing k) c * uBar k ^ n₂ := by
    apply rho_eq_imp_eq_of_mem_gradedPart ⟨p₂, hp₂, rfl⟩
      (by
        have hsm := Submodule.smul_mem (gradedPart k n₂) c (uBar_pow_mem_gradedPart n₂)
        exact (Algebra.smul_def c (uBar k ^ n₂)) ▸ hsm)
    intro i
    change rho k i (Ideal.Quotient.mk (fourLinesIdeal k) p₂) = _
    rw [hrho2 i, map_mul, map_pow, rho_algebraMap, rho_uBar]
  refine ⟨c, ?_, ?_⟩
  · rw [hx1_eq]
    exact loc_mk_mul_cancel (algebraMap k (FourLinesRing k) c)
      (⟨wBar k ^ n₁, ⟨n₁, rfl⟩⟩ : Submonoid.powers (wBar k))
  · rw [hx2_eq]
    exact loc_mk_mul_cancel (algebraMap k (FourLinesRing k) c)
      (⟨uBar k ^ n₂, ⟨n₂, rfl⟩⟩ : Submonoid.powers (uBar k))

/-- Conjunct 5: `k → O_C(D_+(w))` is injective. -/
theorem algebraMap_locW_injective (k : Type*) [Field k] :
    Function.Injective
      ((algebraMap (FourLinesRing k) (Localization.Away (wBar k))).comp
        (algebraMap k (FourLinesRing k))) := by
  let lift0 : Localization.Away (wBar k) →+* Polynomial k :=
    IsLocalization.Away.lift (wBar k) (g := rho k 0) (by rw [rho_wBar]; exact isUnit_one)
  intro a b hab
  have h := congr_arg lift0 hab
  simp only [RingHom.comp_apply, lift0, IsLocalization.Away.lift_eq, rho_algebraMap] at h
  exact Polynomial.C_injective h

end AffineCoverAndSimplicity

section QuotTangentSpace

variable {k : Type*} [Field k]

/-- The 6 ordered pairs `(i, j)` with `0 ≤ i < j ≤ 3`. -/
def pairOfFin6 : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (1, 2)
  | 4 => (1, 3)
  | 5 => (2, 3)

lemma pairOfFin6_lt (p : Fin 6) : (pairOfFin6 p).1 < (pairOfFin6 p).2 := by
  fin_cases p <;> decide

/-- The `p`-th quadric generator `x_i x_j` of `fourLinesIdeal k`. -/
noncomputable def genOfFin6 (k : Type*) [Field k] (p : Fin 6) : fourLinesIdeal k :=
  ⟨X (pairOfFin6 p).1.castSucc * X (pairOfFin6 p).2.castSucc,
    X_mul_X_mem_fourLinesIdeal (pairOfFin6_lt p)⟩

lemma genOfFin6_mem_homog (p : Fin 6) :
    (genOfFin6 k p).1 ∈ homogeneousSubmodule (Fin 5) k 2 := by
  rw [mem_homogeneousSubmodule]
  exact (isHomogeneous_X k (pairOfFin6 p).1.castSucc).mul
    (isHomogeneous_X k (pairOfFin6 p).2.castSucc)

/-- The 4 basis degree-2 monomials allowed in the image of `x_i x_j`:
`x_i w`, `x_i^2`, `x_j w`, `x_j^2`. -/
noncomputable def tangentMonom (p : Fin 6) : Fin 4 → (Fin 5 →₀ ℕ)
  | 0 => Finsupp.single (pairOfFin6 p).1.castSucc 1 + Finsupp.single 4 1
  | 1 => Finsupp.single (pairOfFin6 p).1.castSucc 2
  | 2 => Finsupp.single (pairOfFin6 p).2.castSucc 1 + Finsupp.single 4 1
  | 3 => Finsupp.single (pairOfFin6 p).2.castSucc 2

lemma tangentMonom_not_isBad (p : Fin 6) (q : Fin 4) : ¬ isBad (tangentMonom p q) := by
  rintro ⟨r, s, hrs, hr, hs⟩
  fin_cases q
  · simp only [tangentMonom, Finsupp.add_apply, Finsupp.single_apply, Fin.castSucc_inj,
      if_neg (four_ne_castSucc r), if_neg (four_ne_castSucc s), add_zero] at hr hs
    have h1 : (pairOfFin6 p).1 = r := by by_contra h; simp [h] at hr
    have h2 : (pairOfFin6 p).1 = s := by by_contra h; simp [h] at hs
    exact (ne_of_lt hrs) (h1.symm.trans h2)
  · simp only [tangentMonom, Finsupp.single_apply, Fin.castSucc_inj] at hr hs
    have h1 : (pairOfFin6 p).1 = r := by by_contra h; simp [h] at hr
    have h2 : (pairOfFin6 p).1 = s := by by_contra h; simp [h] at hs
    exact (ne_of_lt hrs) (h1.symm.trans h2)
  · simp only [tangentMonom, Finsupp.add_apply, Finsupp.single_apply, Fin.castSucc_inj,
      if_neg (four_ne_castSucc r), if_neg (four_ne_castSucc s), add_zero] at hr hs
    have h1 : (pairOfFin6 p).2 = r := by by_contra h; simp [h] at hr
    have h2 : (pairOfFin6 p).2 = s := by by_contra h; simp [h] at hs
    exact (ne_of_lt hrs) (h1.symm.trans h2)
  · simp only [tangentMonom, Finsupp.single_apply, Fin.castSucc_inj] at hr hs
    have h1 : (pairOfFin6 p).2 = r := by by_contra h; simp [h] at hr
    have h2 : (pairOfFin6 p).2 = s := by by_contra h; simp [h] at hs
    exact (ne_of_lt hrs) (h1.symm.trans h2)

lemma tangentMonom_deg (p : Fin 6) (q : Fin 4) :
    Finsupp.degree (tangentMonom p q) = 2 := by
  fin_cases q <;>
    simp [tangentMonom, map_add, Finsupp.degree_single]

lemma tangentMonom_injective (p : Fin 6) : Function.Injective (tangentMonom p) := by
  have hne : (pairOfFin6 p).1 ≠ (pairOfFin6 p).2 := ne_of_lt (pairOfFin6_lt p)
  have hne' : (pairOfFin6 p).1.castSucc ≠ (pairOfFin6 p).2.castSucc := Fin.castSucc_inj.ne.mpr hne
  intro q₁ q₂ heq
  fin_cases q₁ <;> fin_cases q₂
  · rfl
  · exfalso; have := congr_arg (fun f => f 4) heq
    simp [tangentMonom, castSucc_ne_four] at this
  · exfalso; have := congr_arg (fun f => f (pairOfFin6 p).1.castSucc) heq
    simp [tangentMonom, hne'.symm, four_ne_castSucc] at this
  · exfalso; have := congr_arg (fun f => f 4) heq
    simp [tangentMonom, castSucc_ne_four] at this
  · exfalso; have := congr_arg (fun f => f 4) heq
    simp [tangentMonom, castSucc_ne_four] at this
  · rfl
  · exfalso; have := congr_arg (fun f => f 4) heq
    simp [tangentMonom, castSucc_ne_four] at this
  · exfalso; have := congr_arg (fun f => f (pairOfFin6 p).1.castSucc) heq
    simp [tangentMonom, hne'.symm] at this
  · exfalso; have := congr_arg (fun f => f (pairOfFin6 p).1.castSucc) heq
    simp [tangentMonom, hne'.symm, four_ne_castSucc] at this
  · exfalso; have := congr_arg (fun f => f 4) heq
    simp [tangentMonom, castSucc_ne_four] at this
  · rfl
  · exfalso; have := congr_arg (fun f => f 4) heq
    simp [tangentMonom, castSucc_ne_four] at this
  · exfalso; have := congr_arg (fun f => f 4) heq
    simp [tangentMonom, castSucc_ne_four] at this
  · exfalso; have := congr_arg (fun f => f (pairOfFin6 p).1.castSucc) heq
    simp [tangentMonom, hne'.symm] at this
  · exfalso; have := congr_arg (fun f => f 4) heq
    simp [tangentMonom, castSucc_ne_four] at this
  · rfl

/-- Degree-2 polynomial associated to the 4 parameters for generator `p : Fin 6`. -/
noncomputable def paramPoly (k : Type*) [Field k] (v : Fin 6 × Fin 4 → k) (p : Fin 6) :
    MvPolynomial (Fin 5) k :=
  ∑ q : Fin 4, monomial (tangentMonom p q) (v (p, q))

lemma paramPoly_mem_homog (v : Fin 6 × Fin 4 → k) (p : Fin 6) :
    paramPoly k v p ∈ homogeneousSubmodule (Fin 5) k 2 := by
  apply Submodule.sum_mem
  intro q _
  rw [mem_homogeneousSubmodule]
  exact isHomogeneous_monomial (v (p, q)) (tangentMonom_deg p q)

lemma X_mul_paramPoly_mem_ideal (v : Fin 6 × Fin 4 → k) (p : Fin 6) (r : Fin 4)
    (hr1 : r ≠ (pairOfFin6 p).1) (hr2 : r ≠ (pairOfFin6 p).2) :
    X r.castSucc * paramPoly k v p ∈ fourLinesIdeal k := by
  rw [paramPoly, Finset.mul_sum]
  apply Ideal.sum_mem
  intro q _
  have h1 := X_mul_X_mem_fourLinesIdeal_of_ne (k := k) hr1
  have h2 := X_mul_X_mem_fourLinesIdeal_of_ne (k := k) hr2
  fin_cases q
  · change X r.castSucc * monomial (tangentMonom p 0) (v (p, 0)) ∈ fourLinesIdeal k
    have h : X r.castSucc * monomial (tangentMonom p 0) (v (p, 0)) =
        (C (v (p, 0)) * X 4) * (X r.castSucc * X (pairOfFin6 p).1.castSucc) := by
      simp only [tangentMonom, X, C_apply, monomial_mul, one_mul, mul_one]
      congr 1; abel
    rw [h]; exact Ideal.mul_mem_left _ _ h1
  · change X r.castSucc * monomial (tangentMonom p 1) (v (p, 1)) ∈ fourLinesIdeal k
    have h : X r.castSucc * monomial (tangentMonom p 1) (v (p, 1)) =
        (C (v (p, 1)) * X (pairOfFin6 p).1.castSucc) * (X r.castSucc * X (pairOfFin6 p).1.castSucc) := by
      simp only [tangentMonom, X, C_apply, monomial_mul, one_mul, mul_one]
      congr 2
      ext t
      simp only [zero_add, Finsupp.add_apply, Finsupp.single_apply]
      split_ifs <;> omega
    rw [h]; exact Ideal.mul_mem_left _ _ h1
  · change X r.castSucc * monomial (tangentMonom p 2) (v (p, 2)) ∈ fourLinesIdeal k
    have h : X r.castSucc * monomial (tangentMonom p 2) (v (p, 2)) =
        (C (v (p, 2)) * X 4) * (X r.castSucc * X (pairOfFin6 p).2.castSucc) := by
      simp only [tangentMonom, X, C_apply, monomial_mul, one_mul, mul_one]
      congr 1; abel
    rw [h]; exact Ideal.mul_mem_left _ _ h2
  · change X r.castSucc * monomial (tangentMonom p 3) (v (p, 3)) ∈ fourLinesIdeal k
    have h : X r.castSucc * monomial (tangentMonom p 3) (v (p, 3)) =
        (C (v (p, 3)) * X (pairOfFin6 p).2.castSucc) * (X r.castSucc * X (pairOfFin6 p).2.castSucc) := by
      simp only [tangentMonom, X, C_apply, monomial_mul, one_mul, mul_one]
      congr 2
      ext t
      simp only [zero_add, Finsupp.add_apply, Finsupp.single_apply]
      split_ifs <;> omega
    rw [h]; exact Ideal.mul_mem_left _ _ h2

/-- Predicate that `d` has exact `x`-support equal to `{ (pairOfFin6 p).1, (pairOfFin6 p).2 }`. -/
def hasExactPair (d : Fin 5 →₀ ℕ) (p : Fin 6) : Prop :=
  0 < d (pairOfFin6 p).1.castSucc ∧
  0 < d (pairOfFin6 p).2.castSucc ∧
  ∀ r : Fin 4, r ≠ (pairOfFin6 p).1 → r ≠ (pairOfFin6 p).2 → d r.castSucc = 0

instance (d : Fin 5 →₀ ℕ) (p : Fin 6) : Decidable (hasExactPair d p) := by
  unfold hasExactPair; infer_instance

lemma hasExactPair_unique {d : Fin 5 →₀ ℕ} {p₁ p₂ : Fin 6}
    (h1 : hasExactPair d p₁) (h2 : hasExactPair d p₂) : p₁ = p₂ := by
  have h1a : (pairOfFin6 p₂).1 = (pairOfFin6 p₁).1 ∨ (pairOfFin6 p₂).1 = (pairOfFin6 p₁).2 := by
    by_contra h; push Not at h
    exact absurd (h1.2.2 _ h.1 h.2) (Nat.ne_of_gt h2.1)
  have h1b : (pairOfFin6 p₂).2 = (pairOfFin6 p₁).1 ∨ (pairOfFin6 p₂).2 = (pairOfFin6 p₁).2 := by
    by_contra h; push Not at h
    exact absurd (h1.2.2 _ h.1 h.2) (Nat.ne_of_gt h2.2.1)
  have hlt1 := pairOfFin6_lt p₁
  have hlt2 := pairOfFin6_lt p₂
  have heq : pairOfFin6 p₁ = pairOfFin6 p₂ := by
    rcases h1a with ha | ha <;> rcases h1b with hb | hb
    · exfalso; rw [ha, hb] at hlt2; exact lt_irrefl _ hlt2
    · exact Prod.ext ha.symm hb.symm
    · exfalso; rw [ha, hb] at hlt2; exact lt_asymm hlt1 hlt2
    · exfalso; rw [ha, hb] at hlt2; exact lt_irrefl _ hlt2
  fin_cases p₁ <;> fin_cases p₂ <;> simp_all [pairOfFin6]

/-- Action on a single monomial `d` of the deformation map parameterized by `v : Fin 6 × Fin 4 → k`. -/
noncomputable def psiOnMonom (k : Type*) [Field k] (v : Fin 6 × Fin 4 → k) (d : Fin 5 →₀ ℕ) :
    FourLinesRing k :=
  ∑ p : Fin 6,
    if hasExactPair d p then
      Ideal.Quotient.mk (fourLinesIdeal k)
        (monomial (d - Finsupp.single (pairOfFin6 p).1.castSucc 1 -
          Finsupp.single (pairOfFin6 p).2.castSucc 1) 1 * paramPoly k v p)
    else 0

lemma psiOnMonom_eq_zero_of_not_isBad (v : Fin 6 × Fin 4 → k) {d : Fin 5 →₀ ℕ} (hd : ¬ isBad d) :
    psiOnMonom k v d = 0 := by
  apply Finset.sum_eq_zero
  intro p _
  rw [if_neg]
  intro hp
  exact hd ⟨(pairOfFin6 p).1, (pairOfFin6 p).2, pairOfFin6_lt p, hp.1, hp.2.1⟩

lemma psiOnMonom_add_single (v : Fin 6 × Fin 4 → k) {d : Fin 5 →₀ ℕ} (hd : isBad d) (t : Fin 5) :
    psiOnMonom k v (d + Finsupp.single t 1) =
      Ideal.Quotient.mk (fourLinesIdeal k) (X t) * psiOnMonom k v d := by
  by_cases hex : ∃ p₀ : Fin 6, hasExactPair d p₀
  · rcases hex with ⟨p₀, hp₀⟩
    have hrhs : psiOnMonom k v d =
        Ideal.Quotient.mk (fourLinesIdeal k)
          (monomial (d - Finsupp.single (pairOfFin6 p₀).1.castSucc 1 -
            Finsupp.single (pairOfFin6 p₀).2.castSucc 1) 1 * paramPoly k v p₀) := by
      unfold psiOnMonom
      rw [Finset.sum_eq_single p₀]
      · rw [if_pos hp₀]
      · intro p _ hne
        rw [if_neg (fun hp => hne (hasExactPair_unique hp hp₀))]
      · intro h; exact (h (Finset.mem_univ p₀)).elim
    rw [hrhs, ← map_mul]
    by_cases ht_in : t = (pairOfFin6 p₀).1.castSucc ∨ t = (pairOfFin6 p₀).2.castSucc ∨ t = 4
    · have hp₀' : hasExactPair (d + Finsupp.single t 1) p₀ := by
        refine ⟨?_, ?_, ?_⟩
        · simp only [Finsupp.add_apply]; have := hp₀.1; omega
        · simp only [Finsupp.add_apply]; have := hp₀.2.1; omega
        · intro r hr1 hr2
          simp only [Finsupp.add_apply, hp₀.2.2 r hr1 hr2, zero_add, Finsupp.single_apply]
          rw [if_neg]
          rcases ht_in with rfl | rfl | rfl
          · exact fun h => hr1 (Fin.castSucc_inj.mp h).symm
          · exact fun h => hr2 (Fin.castSucc_inj.mp h).symm
          · exact four_ne_castSucc r
      have hlhs : psiOnMonom k v (d + Finsupp.single t 1) =
          Ideal.Quotient.mk (fourLinesIdeal k)
            (monomial (d + Finsupp.single t 1 - Finsupp.single (pairOfFin6 p₀).1.castSucc 1 -
              Finsupp.single (pairOfFin6 p₀).2.castSucc 1) 1 * paramPoly k v p₀) := by
        unfold psiOnMonom
        rw [Finset.sum_eq_single p₀]
        · rw [if_pos hp₀']
        · intro p _ hne
          rw [if_neg (fun hp => hne (hasExactPair_unique hp hp₀'))]
        · intro h; exact (h (Finset.mem_univ p₀)).elim
      rw [hlhs]
      congr 1
      have hsub : d + Finsupp.single t 1 - Finsupp.single (pairOfFin6 p₀).1.castSucc 1 -
          Finsupp.single (pairOfFin6 p₀).2.castSucc 1 =
          Finsupp.single t 1 + (d - Finsupp.single (pairOfFin6 p₀).1.castSucc 1 -
            Finsupp.single (pairOfFin6 p₀).2.castSucc 1) := by
        ext s
        have h1 := hp₀.1
        have h2 := hp₀.2.1
        have hne : (pairOfFin6 p₀).1.castSucc ≠ (pairOfFin6 p₀).2.castSucc :=
          Fin.castSucc_inj.ne.mpr (ne_of_lt (pairOfFin6_lt p₀))
        simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
        by_cases hs1 : (pairOfFin6 p₀).1.castSucc = s
        · subst hs1
          simp only [ite_true, if_neg hne.symm, Nat.sub_zero]
          split_ifs <;> omega
        · by_cases hs2 : (pairOfFin6 p₀).2.castSucc = s
          · subst hs2
            simp only [if_neg hs1, ite_true, Nat.sub_zero]
            split_ifs <;> omega
          · simp only [if_neg hs1, if_neg hs2, Nat.sub_zero]
            split_ifs <;> omega
      rw [hsub, ← mul_assoc, X, monomial_mul, one_mul]
    · push Not at ht_in
      have htlt : t.1 < 4 := by
        have ht4 : t.1 ≠ 4 := fun h => ht_in.2.2 (Fin.ext h)
        omega
      let r : Fin 4 := ⟨t.1, htlt⟩
      have htr : t = r.castSucc := by ext; rfl
      rw [htr]
      have hr1 : r ≠ (pairOfFin6 p₀).1 := fun h => ht_in.1 (by rw [htr, h])
      have hr2 : r ≠ (pairOfFin6 p₀).2 := fun h => ht_in.2.1 (by rw [htr, h])
      have hlhs : psiOnMonom k v (d + Finsupp.single r.castSucc 1) = 0 := by
        apply Finset.sum_eq_zero
        intro p _
        rw [if_neg]
        intro hp
        have hne1 : 0 < (d + Finsupp.single r.castSucc (1 : ℕ)) (pairOfFin6 p₀).1.castSucc := by
          simp only [Finsupp.add_apply]; have := hp₀.1; omega
        have hne2 : 0 < (d + Finsupp.single r.castSucc (1 : ℕ)) (pairOfFin6 p₀).2.castSucc := by
          simp only [Finsupp.add_apply]; have := hp₀.2.1; omega
        have hne3 : 0 < (d + Finsupp.single r.castSucc (1 : ℕ)) r.castSucc := by
          simp only [Finsupp.add_apply, Finsupp.single_eq_same]; omega
        by_cases h1 : (pairOfFin6 p₀).1 ≠ (pairOfFin6 p).1 ∧ (pairOfFin6 p₀).1 ≠ (pairOfFin6 p).2
        · exact absurd (hp.2.2 _ h1.1 h1.2) (Nat.ne_of_gt hne1)
        · by_cases h2 : (pairOfFin6 p₀).2 ≠ (pairOfFin6 p).1 ∧ (pairOfFin6 p₀).2 ≠ (pairOfFin6 p).2
          · exact absurd (hp.2.2 _ h2.1 h2.2) (Nat.ne_of_gt hne2)
          · push Not at h1 h2
            have hp_eq : p = p₀ := by
              have hlt0 := pairOfFin6_lt p₀
              have hltp := pairOfFin6_lt p
              fin_cases p₀ <;> fin_cases p <;> simp_all [pairOfFin6]
            subst hp_eq
            exact absurd (hp.2.2 r hr1 hr2) (Nat.ne_of_gt hne3)
      rw [hlhs]
      symm
      rw [Ideal.Quotient.eq_zero_iff_mem]
      have hrearr : X r.castSucc *
          (monomial (d - Finsupp.single (pairOfFin6 p₀).1.castSucc 1 -
            Finsupp.single (pairOfFin6 p₀).2.castSucc 1) 1 * paramPoly k v p₀) =
          monomial (d - Finsupp.single (pairOfFin6 p₀).1.castSucc 1 -
            Finsupp.single (pairOfFin6 p₀).2.castSucc 1) 1 *
            (X r.castSucc * paramPoly k v p₀) := by ring
      rw [hrearr]
      exact Ideal.mul_mem_left _ _ (X_mul_paramPoly_mem_ideal v p₀ r hr1 hr2)
  · push Not at hex
    have hrhs : psiOnMonom k v d = 0 := by
      apply Finset.sum_eq_zero
      intro p _
      rw [if_neg (hex p)]
    have hlhs : psiOnMonom k v (d + Finsupp.single t 1) = 0 := by
      apply Finset.sum_eq_zero
      intro p _
      rw [if_neg]
      intro hp
      rcases hd with ⟨i, j, hij, hi, hj⟩
      have hi' : 0 < (d + Finsupp.single t (1 : ℕ)) i.castSucc := by simp only [Finsupp.add_apply]; omega
      have hj' : 0 < (d + Finsupp.single t (1 : ℕ)) j.castSucc := by simp only [Finsupp.add_apply]; omega
      have hp_ij : (pairOfFin6 p).1 = i ∧ (pairOfFin6 p).2 = j := by
        have hltp := pairOfFin6_lt p
        have h1 : i = (pairOfFin6 p).1 ∨ i = (pairOfFin6 p).2 := by
          by_contra h; push Not at h
          exact absurd (hp.2.2 i h.1 h.2) (Nat.ne_of_gt hi')
        have h2 : j = (pairOfFin6 p).1 ∨ j = (pairOfFin6 p).2 := by
          by_contra h; push Not at h
          exact absurd (hp.2.2 j h.1 h.2) (Nat.ne_of_gt hj')
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · exact absurd hij (lt_irrefl _)
        · exact ⟨rfl, rfl⟩
        · exact absurd hltp (lt_asymm hij)
        · exact absurd hij (lt_irrefl _)
      apply hex p
      refine ⟨hp_ij.1 ▸ hi, hp_ij.2 ▸ hj, ?_⟩
      intro r hr1 hr2
      have h0 := hp.2.2 r hr1 hr2
      simp only [Finsupp.add_apply] at h0
      omega
    rw [hlhs, hrhs, mul_zero]

/-- `k`-linear extension of `psiOnMonom k v` to all of `MvPolynomial (Fin 5) k`. -/
noncomputable def psiFull (k : Type*) [Field k] (v : Fin 6 × Fin 4 → k) :
    MvPolynomial (Fin 5) k →ₗ[k] FourLinesRing k where
  toFun p := ∑ d ∈ p.support, coeff d p • psiOnMonom k v d
  map_add' p q := by
    have hsub1 : p.support ⊆ p.support ∪ q.support := Finset.subset_union_left
    have hsub2 : q.support ⊆ p.support ∪ q.support := Finset.subset_union_right
    have hsub3 : (p + q).support ⊆ p.support ∪ q.support := support_add
    rw [Finset.sum_subset hsub3 (fun d _ hd => by simp [notMem_support_iff.mp hd]),
      Finset.sum_subset hsub1 (fun d _ hd => by simp [notMem_support_iff.mp hd]),
      Finset.sum_subset hsub2 (fun d _ hd => by simp [notMem_support_iff.mp hd]),
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    rw [coeff_add, add_smul]
  map_smul' c p := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    have hsub : (c • p).support ⊆ p.support := by
      intro d hd
      rw [mem_support_iff, coeff_smul, smul_eq_mul] at hd
      exact mem_support_iff.mpr (right_ne_zero_of_mul hd)
    rw [Finset.sum_subset hsub (fun d _ hd => by simp [notMem_support_iff.mp hd])]
    apply Finset.sum_congr rfl
    intro d _
    rw [coeff_smul, smul_eq_mul, mul_smul]

lemma psiFull_monomial (v : Fin 6 × Fin 4 → k) (d : Fin 5 →₀ ℕ) (c : k) :
    psiFull k v (monomial d c) = c • psiOnMonom k v d := by
  classical
  change ∑ e ∈ (monomial d c).support, coeff e (monomial d c) • psiOnMonom k v e = _
  by_cases hc : c = 0
  · subst hc; simp
  · rw [support_monomial, if_neg hc, Finset.sum_singleton, coeff_monomial, if_pos rfl]

lemma psiFull_mul_of_mem_ideal (v : Fin 6 × Fin 4 → k) (r : MvPolynomial (Fin 5) k)
    {p : MvPolynomial (Fin 5) k} (hp : p ∈ fourLinesIdeal k) :
    psiFull k v (r * p) = Ideal.Quotient.mk (fourLinesIdeal k) r * psiFull k v p := by
  induction r using MvPolynomial.induction_on with
  | C a =>
    rw [← smul_eq_C_mul, map_smul]
    exact Algebra.smul_def a (psiFull k v p)
  | add r₁ r₂ hr₁ hr₂ =>
    rw [add_mul, map_add, hr₁, hr₂, map_add, add_mul]
  | mul_X r t hr =>
    have hrp : r * p ∈ fourLinesIdeal k := Ideal.mul_mem_left _ _ hp
    have hcomm : r * X t * p = X t * (r * p) := by ring
    rw [hcomm, map_mul (Ideal.Quotient.mk (fourLinesIdeal k)), mul_comm (Ideal.Quotient.mk (fourLinesIdeal k) r) (Ideal.Quotient.mk (fourLinesIdeal k) (X t)), mul_assoc, ← hr]
    conv_lhs => rw [(r * p).as_sum, Finset.mul_sum, map_sum]
    conv_rhs => rw [(r * p).as_sum, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    have hbad : isBad d := by
      by_contra hnb
      exact (mem_support_iff.mp hd) (mem_fourLinesIdeal_iff.mp hrp d hnb)
    rw [X, monomial_mul, one_mul, psiFull_monomial, psiFull_monomial, add_comm,
      psiOnMonom_add_single v hbad t, mul_smul_comm]
    rfl

/-- `S`-linear map `fourLinesIdeal k →ₗ[S] FourLinesRing k` associated to `v : Fin 6 × Fin 4 → k`. -/
noncomputable def psiOfParams (k : Type*) [Field k] (v : Fin 6 × Fin 4 → k) :
    fourLinesIdeal k →ₗ[MvPolynomial (Fin 5) k] FourLinesRing k where
  toFun x := psiFull k v x.1
  map_add' x y := (psiFull k v).map_add x.1 y.1
  map_smul' r x := by
    change psiFull k v (r * x.1) = Ideal.Quotient.mk (fourLinesIdeal k) r * psiFull k v x.1
    exact psiFull_mul_of_mem_ideal v r x.2

lemma psiOfParams_gen (v : Fin 6 × Fin 4 → k) (p : Fin 6) :
    psiOfParams k v (genOfFin6 k p) = Ideal.Quotient.mk (fourLinesIdeal k) (paramPoly k v p) := by
  change psiFull k v (X (pairOfFin6 p).1.castSucc * X (pairOfFin6 p).2.castSucc) = _
  rw [X, X, monomial_mul, one_mul, psiFull_monomial, one_smul]
  unfold psiOnMonom
  have hp : hasExactPair (Finsupp.single (pairOfFin6 p).1.castSucc 1 +
      Finsupp.single (pairOfFin6 p).2.castSucc 1) p := by
    have hne : (pairOfFin6 p).1 ≠ (pairOfFin6 p).2 := ne_of_lt (pairOfFin6_lt p)
    refine ⟨?_, ?_, ?_⟩
    · simp [Fin.castSucc_inj, hne]
    · simp [Fin.castSucc_inj, hne.symm]
    · intro r hr1 hr2
      simp [Fin.castSucc_inj, hr1.symm, hr2.symm]
  rw [Finset.sum_eq_single p]
  · rw [if_pos hp]
    have hzero : Finsupp.single (pairOfFin6 p).1.castSucc 1 +
        Finsupp.single (pairOfFin6 p).2.castSucc 1 -
        Finsupp.single (pairOfFin6 p).1.castSucc 1 -
        Finsupp.single (pairOfFin6 p).2.castSucc 1 = 0 := by
      ext t; simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply, Finsupp.zero_apply]; split_ifs <;> omega
    rw [hzero, monomial_zero', map_one, one_mul]
  · intro q _ hqp
    rw [if_neg (fun hq => hqp (hasExactPair_unique hq hp))]
  · intro h; exact (h (Finset.mem_univ p)).elim

lemma psiOfParams_mem_tangent (v : Fin 6 × Fin 4 → k) :
    psiOfParams k v ∈ QuotTangentSpace k := by
  intro m x hx
  change psiFull k v x.1 ∈ gradedPart k m
  have hhom := (mem_homogeneousSubmodule (n := m) (p := x.1)).mp hx
  rw [x.1.as_sum, map_sum]
  apply Submodule.sum_mem
  intro d hd
  rw [psiFull_monomial]
  apply Submodule.smul_mem
  unfold psiOnMonom
  apply Submodule.sum_mem
  intro p _
  split_ifs with hp
  · have hdeg : Finsupp.degree d = m := degree_eq_of_isHomogeneous hhom (mem_support_iff.mp hd)
    have hne : (pairOfFin6 p).1.castSucc ≠ (pairOfFin6 p).2.castSucc :=
      Fin.castSucc_inj.ne.mpr (ne_of_lt (pairOfFin6_lt p))
    have hdeg_sub : Finsupp.degree (d - Finsupp.single (pairOfFin6 p).1.castSucc 1 -
        Finsupp.single (pairOfFin6 p).2.castSucc 1) = m - 2 := by
      have hadd : (d - Finsupp.single (pairOfFin6 p).1.castSucc 1 -
          Finsupp.single (pairOfFin6 p).2.castSucc 1) +
          (Finsupp.single (pairOfFin6 p).1.castSucc 1 +
           Finsupp.single (pairOfFin6 p).2.castSucc 1) = d := by
        ext t
        have h1 := hp.1; have h2 := hp.2.1
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases ht1 : (pairOfFin6 p).1.castSucc = t
        · subst ht1
          have hne_sym : (pairOfFin6 p).2 ≠ (pairOfFin6 p).1 := ne_of_gt (pairOfFin6_lt p)
          simp [hne_sym]; omega
        · by_cases ht2 : (pairOfFin6 p).2.castSucc = t
          · subst ht2; simp [ht1]; omega
          · simp [ht1, ht2]
      have hsum := congr_arg (fun f : Fin 5 →₀ ℕ => Finsupp.degree f) hadd
      simp only [map_add, Finsupp.degree_single] at hsum
      rw [hdeg] at hsum
      omega
    have hm2 : 2 ≤ m := by
      have h1 : (pairOfFin6 p).1.castSucc ∈ d.support :=
        Finsupp.mem_support_iff.mpr (Nat.ne_of_gt hp.1)
      have h2 : (pairOfFin6 p).2.castSucc ∈ d.support :=
        Finsupp.mem_support_iff.mpr (Nat.ne_of_gt hp.2.1)
      have hle : d (pairOfFin6 p).1.castSucc + d (pairOfFin6 p).2.castSucc ≤ m := by
        rw [← hdeg, Finsupp.degree_apply]
        calc d (pairOfFin6 p).1.castSucc + d (pairOfFin6 p).2.castSucc
            = ∑ t ∈ {(pairOfFin6 p).1.castSucc, (pairOfFin6 p).2.castSucc}, d t := by
              rw [Finset.sum_pair hne]
          _ ≤ ∑ t ∈ d.support, d t := Finset.sum_le_sum_of_subset (by
              intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
              rcases ht with rfl | rfl <;> assumption)
      have := hp.1; have := hp.2.1; omega
    refine ⟨monomial (d - Finsupp.single (pairOfFin6 p).1.castSucc 1 -
        Finsupp.single (pairOfFin6 p).2.castSucc 1) 1 * paramPoly k v p, ?_, rfl⟩
    change _ ∈ homogeneousSubmodule (Fin 5) k m
    rw [mem_homogeneousSubmodule]
    have hmul := (isHomogeneous_monomial (1 : k) hdeg_sub).mul
      ((mem_homogeneousSubmodule (n := 2) (p := paramPoly k v p)).mp (paramPoly_mem_homog v p))
    rwa [Nat.sub_add_cancel hm2] at hmul
  · exact Submodule.zero_mem _

/-- Every `φ ∈ QuotTangentSpace k` maps `genOfFin6 k p` into the 4-dimensional subspace
spanned by `x_i w, x_i^2, x_j w, x_j^2`. -/
lemma tangent_gen_form (φ : QuotTangentSpace k) (p : Fin 6) :
    ∃ (c : Fin 4 → k),
      φ.1 (genOfFin6 k p) =
        Ideal.Quotient.mk (fourLinesIdeal k)
          (∑ q : Fin 4, monomial (tangentMonom p q) (c q)) := by
  have hmem : φ.1 (genOfFin6 k p) ∈ gradedPart k 2 :=
    φ.2 2 (genOfFin6 k p) (genOfFin6_mem_homog p)
  rcases hmem with ⟨f, hf, hfeq⟩
  have hkill : ∀ r : Fin 4, r ≠ (pairOfFin6 p).1 → r ≠ (pairOfFin6 p).2 →
      coeff (Finsupp.single 4 2) f = 0 ∧
      coeff (Finsupp.single r.castSucc 1 + Finsupp.single 4 1) f = 0 ∧
      coeff (Finsupp.single r.castSucc 2) f = 0 := by
    intro r hr1 hr2
    let g_ir : fourLinesIdeal k :=
      ⟨X (pairOfFin6 p).1.castSucc * X r.castSucc, X_mul_X_mem_fourLinesIdeal_of_ne hr1.symm⟩
    have hsyz : (X r.castSucc : MvPolynomial (Fin 5) k) • genOfFin6 k p =
        (X (pairOfFin6 p).2.castSucc : MvPolynomial (Fin 5) k) • g_ir := by
      ext; simp only [SetLike.val_smul, smul_eq_mul, genOfFin6, g_ir]; ring
    have hmap := congr_arg φ.1 hsyz
    simp only [LinearMap.map_smul] at hmap
    rcases φ.2 2 g_ir (by
      rw [mem_homogeneousSubmodule]
      exact (isHomogeneous_X k (pairOfFin6 p).1.castSucc).mul (isHomogeneous_X k r.castSucc))
      with ⟨g, _, hgeq⟩
    change Ideal.Quotient.mk (fourLinesIdeal k) (X r.castSucc) * φ.1 (genOfFin6 k p) =
      Ideal.Quotient.mk (fourLinesIdeal k) (X (pairOfFin6 p).2.castSucc) * φ.1 g_ir at hmap
    rw [← hfeq, ← hgeq] at hmap
    change Ideal.Quotient.mk (fourLinesIdeal k) (X r.castSucc) *
        Ideal.Quotient.mk (fourLinesIdeal k) f =
      Ideal.Quotient.mk (fourLinesIdeal k) (X (pairOfFin6 p).2.castSucc) *
        Ideal.Quotient.mk (fourLinesIdeal k) g at hmap
    rw [← map_mul, ← map_mul, Ideal.Quotient.eq, mem_fourLinesIdeal_iff] at hmap
    have hcoeff_X_mul : ∀ (s : Fin 5) (e : Fin 5 →₀ ℕ) (q : MvPolynomial (Fin 5) k),
        coeff (e + Finsupp.single s 1) (X s * q) = coeff e q := by
      intro s e q
      rw [X, coeff_monomial_mul', if_pos le_add_self, add_tsub_cancel_right, one_mul]
    have hcoeff_X_other : ∀ (s : Fin 4) (e : Fin 5 →₀ ℕ)
        (hs : e s.castSucc = 0) (q : MvPolynomial (Fin 5) k),
        coeff e (X s.castSucc * q) = 0 := by
      intro s e hs q
      rw [X, coeff_monomial_mul', if_neg]
      intro hle
      have h1 := hle s.castSucc
      simp [hs] at h1
    have hnb1 : ¬ isBad (Finsupp.single 4 2 + Finsupp.single r.castSucc 1) := by
      rintro ⟨a, b, hab, ha, hb⟩
      simp only [Finsupp.add_apply, Finsupp.single_apply, if_neg (four_ne_castSucc a),
        if_neg (four_ne_castSucc b), zero_add, Fin.castSucc_inj] at ha hb
      have har : r = a := by by_contra h; simp [h] at ha
      have hbr : r = b := by by_contra h; simp [h] at hb
      exact (ne_of_lt hab) (har.symm.trans hbr)
    have hnb2 : ¬ isBad ((Finsupp.single r.castSucc 1 + Finsupp.single 4 1) +
        Finsupp.single r.castSucc 1) := by
      rintro ⟨a, b, hab, ha, hb⟩
      simp only [Finsupp.add_apply, Finsupp.single_apply, if_neg (four_ne_castSucc a),
        if_neg (four_ne_castSucc b), add_zero, Fin.castSucc_inj] at ha hb
      have har : r = a := by by_contra h; simp [h] at ha
      have hbr : r = b := by by_contra h; simp [h] at hb
      exact (ne_of_lt hab) (har.symm.trans hbr)
    have hnb3 : ¬ isBad (Finsupp.single r.castSucc 2 + Finsupp.single r.castSucc 1) := by
      rintro ⟨a, b, hab, ha, hb⟩
      simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.castSucc_inj] at ha hb
      have har : r = a := by by_contra h; simp [h] at ha
      have hbr : r = b := by by_contra h; simp [h] at hb
      exact (ne_of_lt hab) (har.symm.trans hbr)
    refine ⟨?_, ?_, ?_⟩
    · have h0 := hmap _ hnb1
      rw [coeff_sub, hcoeff_X_mul, hcoeff_X_other (pairOfFin6 p).2 _ (by
        simp [Fin.castSucc_inj, hr2, four_ne_castSucc]), sub_zero] at h0
      exact h0
    · have h0 := hmap _ hnb2
      rw [coeff_sub, hcoeff_X_mul, hcoeff_X_other (pairOfFin6 p).2 _ (by
        simp [Fin.castSucc_inj, hr2, four_ne_castSucc]), sub_zero] at h0
      exact h0
    · have h0 := hmap _ hnb3
      rw [coeff_sub, hcoeff_X_mul, hcoeff_X_other (pairOfFin6 p).2 _ (by
        simp [Fin.castSucc_inj, hr2]), sub_zero] at h0
      exact h0
  refine ⟨fun q => coeff (tangentMonom p q) f, ?_⟩
  rw [← hfeq]
  change Ideal.Quotient.mk (fourLinesIdeal k) f =
    Ideal.Quotient.mk (fourLinesIdeal k)
      (∑ q : Fin 4, monomial (tangentMonom p q) (coeff (tangentMonom p q) f))
  rw [Ideal.Quotient.eq, mem_fourLinesIdeal_iff]
  intro d hd
  rw [coeff_sub, coeff_sum]
  by_cases hdeg : Finsupp.degree d = 2
  · rcases goodMonom_surj hd hdeg with ⟨idx, rfl⟩
    cases idx with
    | inl u =>
      have hexr : ∃ r : Fin 4, r ≠ (pairOfFin6 p).1 ∧ r ≠ (pairOfFin6 p).2 := by
        fin_cases p <;> first
          | exact ⟨2, by decide, by decide⟩
          | exact ⟨1, by decide, by decide⟩
          | exact ⟨0, by decide, by decide⟩
      rcases hexr with ⟨r, hr1, hr2⟩
      have hfw : coeff (goodMonom 2 (Sum.inl ())) f = 0 := (hkill r hr1 hr2).1
      rw [hfw, zero_sub, neg_eq_zero]
      apply Finset.sum_eq_zero
      intro q _
      rw [coeff_monomial, if_neg]
      intro heq
      have h4 := congr_arg (fun g => g 4) heq
      fin_cases q <;> simp [tangentMonom, goodMonom, castSucc_ne_four] at h4
    | inr ia =>
      rcases ia with ⟨r, a⟩
      by_cases hr1 : r = (pairOfFin6 p).1
      · subst hr1
        fin_cases a
        · rw [Finset.sum_eq_single (0 : Fin 4)]
          · simp [tangentMonom, goodMonom]
          · intro q _ hq0
            rw [coeff_monomial, if_neg]
            intro heq
            exact hq0 (tangentMonom_injective p (by simpa [tangentMonom, goodMonom] using heq))
          · intro h; exact (h (Finset.mem_univ 0)).elim
        · rw [Finset.sum_eq_single (1 : Fin 4)]
          · simp [tangentMonom, goodMonom]
          · intro q _ hq1
            rw [coeff_monomial, if_neg]
            intro heq
            exact hq1 (tangentMonom_injective p (by simpa [tangentMonom, goodMonom] using heq))
          · intro h; exact (h (Finset.mem_univ 1)).elim
      · by_cases hr2 : r = (pairOfFin6 p).2
        · subst hr2
          fin_cases a
          · rw [Finset.sum_eq_single (2 : Fin 4)]
            · simp [tangentMonom, goodMonom]
            · intro q _ hq2
              rw [coeff_monomial, if_neg]
              intro heq
              exact hq2 (tangentMonom_injective p (by simpa [tangentMonom, goodMonom] using heq))
            · intro h; exact (h (Finset.mem_univ 2)).elim
          · rw [Finset.sum_eq_single (3 : Fin 4)]
            · simp [tangentMonom, goodMonom]
            · intro q _ hq3
              rw [coeff_monomial, if_neg]
              intro heq
              exact hq3 (tangentMonom_injective p (by simpa [tangentMonom, goodMonom] using heq))
            · intro h; exact (h (Finset.mem_univ 3)).elim
        · have hfr : coeff (goodMonom 2 (Sum.inr (r, a))) f = 0 := by
            fin_cases a
            · simpa [goodMonom] using (hkill r hr1 hr2).2.1
            · simpa [goodMonom] using (hkill r hr1 hr2).2.2
          rw [hfr, zero_sub, neg_eq_zero]
          apply Finset.sum_eq_zero
          intro q _
          rw [coeff_monomial, if_neg]
          intro heq
          have h := congr_arg (fun g => g r.castSucc) heq
          have hr1' : (pairOfFin6 p).1.castSucc ≠ r.castSucc := fun h => hr1 (Fin.castSucc_inj.mp h).symm
          have hr2' : (pairOfFin6 p).2.castSucc ≠ r.castSucc := fun h => hr2 (Fin.castSucc_inj.mp h).symm
          fin_cases q <;>
            simp [tangentMonom, goodMonom, hr1', hr2', four_ne_castSucc r] at h
  · have hf0 : coeff d f = 0 := by
      by_contra hne
      exact hdeg (degree_eq_of_isHomogeneous ((mem_homogeneousSubmodule (n := 2) (p := f)).mp hf) hne)
    rw [hf0, zero_sub, neg_eq_zero]
    apply Finset.sum_eq_zero
    intro q _
    rw [coeff_monomial, if_neg]
    intro heq
    exact hdeg (heq ▸ tangentMonom_deg p q)

lemma paramPoly_add (v w : Fin 6 × Fin 4 → k) (p : Fin 6) :
    paramPoly k (v + w) p = paramPoly k v p + paramPoly k w p := by
  simp only [paramPoly, Pi.add_apply, map_add, Finset.sum_add_distrib]

lemma paramPoly_smul (c : k) (v : Fin 6 × Fin 4 → k) (p : Fin 6) :
    paramPoly k (c • v) p = c • paramPoly k v p := by
  simp only [paramPoly, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_monomial]

lemma psiOnMonom_add (v w : Fin 6 × Fin 4 → k) (d : Fin 5 →₀ ℕ) :
    psiOnMonom k (v + w) d = psiOnMonom k v d + psiOnMonom k w d := by
  simp only [psiOnMonom, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs
  · rw [paramPoly_add, mul_add, map_add]
  · simp

lemma psiOnMonom_smul (c : k) (v : Fin 6 × Fin 4 → k) (d : Fin 5 →₀ ℕ) :
    psiOnMonom k (c • v) d = c • psiOnMonom k v d := by
  simp only [psiOnMonom, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs
  · rw [paramPoly_smul, mul_smul_comm]
    exact map_smul (Ideal.Quotient.mkₐ k (fourLinesIdeal k)) c _
  · simp

lemma psiOfParams_add (v w : Fin 6 × Fin 4 → k) :
    psiOfParams k (v + w) = psiOfParams k v + psiOfParams k w := by
  ext ⟨x, hx⟩
  change psiFull k (v + w) x = psiFull k v x + psiFull k w x
  rw [x.as_sum, map_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  rw [psiFull_monomial, psiFull_monomial, psiFull_monomial, psiOnMonom_add, smul_add]

lemma psiOfParams_smul (c : k) (v : Fin 6 × Fin 4 → k) :
    psiOfParams k (c • v) = c • psiOfParams k v := by
  ext ⟨x, hx⟩
  change psiFull k (c • v) x = c • psiFull k v x
  rw [x.as_sum, map_sum, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [psiFull_monomial, psiFull_monomial, psiOnMonom_smul, smul_comm]

/-- `k`-linear map `(Fin 6 × Fin 4 → k) →ₗ[k] QuotTangentSpace k`. -/
noncomputable def quotTangentMap (k : Type*) [Field k] :
    (Fin 6 × Fin 4 → k) →ₗ[k] QuotTangentSpace k where
  toFun v := ⟨psiOfParams k v, psiOfParams_mem_tangent v⟩
  map_add' v w := Subtype.ext (psiOfParams_add v w)
  map_smul' c v := Subtype.ext (psiOfParams_smul c v)

/-- Linear equivalence `(Fin 6 × Fin 4 → k) ≃ₗ[k] QuotTangentSpace k`. -/
noncomputable def quotTangentEquiv (k : Type*) [Field k] :
    (Fin 6 × Fin 4 → k) ≃ₗ[k] QuotTangentSpace k :=
  LinearEquiv.ofBijective (quotTangentMap k)
    (by
      constructor
      · intro v w hvw
        ext ⟨p, q⟩
        have hgen : psiOfParams k v (genOfFin6 k p) = psiOfParams k w (genOfFin6 k p) :=
          congr_arg (fun φ : QuotTangentSpace k => φ.1 (genOfFin6 k p)) hvw
        rw [psiOfParams_gen, psiOfParams_gen, Ideal.Quotient.eq, mem_fourLinesIdeal_iff] at hgen
        have h0 := hgen (tangentMonom p q) (tangentMonom_not_isBad p q)
        rw [coeff_sub, sub_eq_zero] at h0
        have hcoeff : ∀ u : Fin 6 × Fin 4 → k,
            coeff (tangentMonom p q) (paramPoly k u p) = u (p, q) := by
          intro u
          rw [paramPoly, coeff_sum, Finset.sum_eq_single q]
          · simp
          · intro q' _ hq'
            rw [coeff_monomial, if_neg (fun heq => hq' (tangentMonom_injective p heq))]
          · intro h; exact (h (Finset.mem_univ q)).elim
        rwa [hcoeff v, hcoeff w] at h0
      · intro φ
        have hform : ∀ p : Fin 6, ∃ c : Fin 4 → k,
            φ.1 (genOfFin6 k p) = Ideal.Quotient.mk (fourLinesIdeal k)
              (∑ q : Fin 4, monomial (tangentMonom p q) (c q)) :=
          fun p => tangent_gen_form φ p
        choose c hc using hform
        refine ⟨fun pq => c pq.1 pq.2, ?_⟩
        ext ⟨x, hx⟩
        change psiOfParams k (fun pq => c pq.1 pq.2) ⟨x, hx⟩ = φ.1 ⟨x, hx⟩
        refine Submodule.span_induction
          (p := fun a ha => psiOfParams k (fun pq => c pq.1 pq.2) ⟨a, ha⟩ = φ.1 ⟨a, ha⟩)
          ?_ ?_ ?_ ?_ hx
        · intro g hg
          have hgen : ∃ p : Fin 6, g = (genOfFin6 k p).1 := by
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
            rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩
            · exact ⟨3, rfl⟩
            · exact ⟨4, rfl⟩
            · exact ⟨5, rfl⟩
          rcases hgen with ⟨p, rfl⟩
          rw [psiOfParams_gen, hc p]
          simp [paramPoly]
        · change psiOfParams k (fun pq => c pq.1 pq.2) 0 = φ.1 0
          rw [map_zero, map_zero]
        · intro a b ha hb hfa hfb
          change psiOfParams k (fun pq => c pq.1 pq.2) (⟨a, ha⟩ + ⟨b, hb⟩) =
            φ.1 (⟨a, ha⟩ + ⟨b, hb⟩)
          rw [map_add, map_add, hfa, hfb]
        · intro r a ha hfa
          change psiOfParams k (fun pq => c pq.1 pq.2) (r • ⟨a, ha⟩) =
            φ.1 (r • ⟨a, ha⟩)
          rw [map_smul, map_smul, hfa])

/-- Conjunct 6: exact Quot tangent space dimension `dim_k Hom_S(I_C, R_C)_0 = 24`. -/
theorem finrank_quotTangentSpace (k : Type*) [Field k] :
    Module.finrank k (QuotTangentSpace k) = 24 := by
  rw [← (quotTangentEquiv k).finrank_eq, Module.finrank_pi, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

end QuotTangentSpace

section FirstOrderFlatness

variable {k : Type*} [Field k]

/-- Dual number generator `ε ∈ k[ε]/(ε^2)`. -/
noncomputable def eps2 (k : Type*) [Field k] : DualNumbers k :=
  AdjoinRoot.root ((Polynomial.X : Polynomial k) ^ 2)

lemma eps2_sq : eps2 k ^ 2 = 0 := by
  have h := AdjoinRoot.eval₂_root ((Polynomial.X : Polynomial k) ^ 2)
  rwa [Polynomial.eval₂_X_pow] at h

lemma eps2_mul_self : eps2 k * eps2 k = 0 := by
  simpa [sq] using eps2_sq (k := k)

lemma dualToBase_of (c : k) : dualToBase k (AdjoinRoot.of _ c) = c := by
  simp [dualToBase]

lemma dualToBase_eps2 : dualToBase k (eps2 k) = 0 := by
  simp [dualToBase, eps2]

/-- Conjunct 7: `obstructedFirstOrderIdeal k` reduces modulo `ε` to `fourLinesIdeal k`. -/
theorem map_pi21_obstructed (k : Type*) [Field k] :
    Ideal.map (pi21 k) (obstructedFirstOrderIdeal k) = fourLinesIdeal k := by
  rw [obstructedFirstOrderIdeal, fourLinesIdeal, Ideal.map_span]
  congr 1
  ext p
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨q, rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩
    · exact Or.inl (by simp [pi21, dualToBase])
    · exact Or.inr (Or.inl (by simp [pi21, dualToBase]))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by simp [pi21, dualToBase]))))
    · exact Or.inr (Or.inr (Or.inl (by simp [pi21])))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [pi21])))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp [pi21])))))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨X 0 * X 1 + C (eps2 k) * (X 0 * X 4), Or.inl rfl, by simp [pi21, eps2, dualToBase]⟩
    · exact ⟨X 0 * X 2 + C (eps2 k) * (X 2 * X 4), Or.inr (Or.inl rfl), by simp [pi21, eps2, dualToBase]⟩
    · exact ⟨X 0 * X 3, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by simp [pi21]⟩
    · exact ⟨X 1 * X 2 + C (eps2 k) * (X 1 * X 4), Or.inr (Or.inr (Or.inl rfl)), by simp [pi21, eps2, dualToBase]⟩
    · exact ⟨X 1 * X 3, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by simp [pi21]⟩
    · exact ⟨X 2 * X 3, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), by simp [pi21]⟩

/-- Power basis of `DualNumbers k = AdjoinRoot (X^2)`. -/
noncomputable def pb2 (k : Type*) [Field k] : PowerBasis k (DualNumbers k) :=
  AdjoinRoot.powerBasis (pow_ne_zero 2 (Polynomial.X_ne_zero (R := k)))

lemma pb2_dim : (pb2 k).dim = 2 := by
  simp [pb2, AdjoinRoot.powerBasis_dim]

lemma pb2_gen : (pb2 k).gen = eps2 k := rfl

/-- `ε`-coefficient extraction on `DualNumbers k` via the power basis `{1, ε}`. -/
noncomputable def dualCoeff1 (k : Type*) [Field k] : DualNumbers k →ₗ[k] k :=
  (Finsupp.lapply (⟨1, by rw [pb2_dim]; omega⟩ : Fin (pb2 k).dim)).comp (pb2 k).basis.repr.toLinearMap

lemma dualCoeff1_of (c : k) : dualCoeff1 k (AdjoinRoot.of _ c) = 0 := by
  have h1 : AdjoinRoot.of ((Polynomial.X : Polynomial k) ^ 2) c =
      c • (pb2 k).basis ⟨0, by rw [pb2_dim]; omega⟩ := by
    simp only [PowerBasis.coe_basis, pow_zero, Algebra.smul_def, mul_one]
    rfl
  rw [h1, map_smul, dualCoeff1, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Module.Basis.repr_self, Finsupp.lapply_apply, Finsupp.single_eq_of_ne]
  · simp
  · intro h; simp [Fin.ext_iff] at h

lemma dualCoeff1_eps2 : dualCoeff1 k (eps2 k) = 1 := by
  have h1 : eps2 k = (pb2 k).basis ⟨1, by rw [pb2_dim]; omega⟩ := by
    simp only [PowerBasis.coe_basis, pow_one, pb2_gen]
  rw [h1, dualCoeff1, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Module.Basis.repr_self, Finsupp.lapply_apply, Finsupp.single_eq_same]

lemma dual_decomp (a : DualNumbers k) :
    a = AdjoinRoot.of _ (dualToBase k a) + AdjoinRoot.of _ (dualCoeff1 k a) * eps2 k := by
  have hsum := ((pb2 k).basis.sum_repr a).symm
  let i0 : Fin (pb2 k).dim := ⟨0, by rw [pb2_dim]; omega⟩
  let i1 : Fin (pb2 k).dim := ⟨1, by rw [pb2_dim]; omega⟩
  have huniv : (Finset.univ : Finset (Fin (pb2 k).dim)) = {i0, i1} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hi : i.1 < 2 := by simpa [pb2_dim] using i.2
    have hcases : i.1 = 0 ∨ i.1 = 1 := by omega
    rcases hcases with h | h
    · left; exact Fin.ext h
    · right; exact Fin.ext h
  have hne : i0 ≠ i1 := by intro h; simp [i0, i1, Fin.ext_iff] at h
  rw [huniv, Finset.sum_pair hne] at hsum
  simp only [PowerBasis.coe_basis, pb2_gen] at hsum
  have hi0 : (i0 : ℕ) = 0 := rfl
  have hi1 : (i1 : ℕ) = 1 := rfl
  rw [hi0, hi1, pow_zero, pow_one] at hsum
  have ha : a = AdjoinRoot.of _ ((pb2 k).basis.repr a i0) +
      AdjoinRoot.of _ ((pb2 k).basis.repr a i1) * eps2 k := by
    simpa [Algebra.smul_def] using hsum
  have h0 : dualToBase k a = (pb2 k).basis.repr a i0 := by
    conv_lhs => rw [ha]
    simp [dualToBase_of, dualToBase_eps2]
  have h1 : dualCoeff1 k a = (pb2 k).basis.repr a i1 := rfl
  rwa [← h0, ← h1] at ha

/-- Lift `MvPolynomial (Fin 5) k →+* MvPolynomial (Fin 5) (DualNumbers k)` via `AdjoinRoot.of`. -/
noncomputable def liftToDual (k : Type*) [Field k] :
    MvPolynomial (Fin 5) k →+* MvPolynomial (Fin 5) (DualNumbers k) :=
  MvPolynomial.map (AdjoinRoot.of ((Polynomial.X : Polynomial k) ^ 2))

/-- `ε`-coefficient polynomial of `P ∈ MvPolynomial (Fin 5) (DualNumbers k)`. -/
noncomputable def polyDualCoeff1 (k : Type*) [Field k] :
    MvPolynomial (Fin 5) (DualNumbers k) →ₗ[k] MvPolynomial (Fin 5) k where
  toFun P := ∑ d ∈ P.support, monomial d (dualCoeff1 k (coeff d P))
  map_add' P Q := by
    have hsub1 : P.support ⊆ P.support ∪ Q.support := Finset.subset_union_left
    have hsub2 : Q.support ⊆ P.support ∪ Q.support := Finset.subset_union_right
    have hsub3 : (P + Q).support ⊆ P.support ∪ Q.support := support_add
    rw [Finset.sum_subset hsub3 (fun d _ hd => by simp [notMem_support_iff.mp hd]),
      Finset.sum_subset hsub1 (fun d _ hd => by simp [notMem_support_iff.mp hd]),
      Finset.sum_subset hsub2 (fun d _ hd => by simp [notMem_support_iff.mp hd]),
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    rw [coeff_add, map_add, map_add]
  map_smul' c P := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    have hsub : (c • P).support ⊆ P.support := by
      intro d hd
      rw [mem_support_iff, coeff_smul] at hd
      exact mem_support_iff.mpr (fun h => hd (by simp [h]))
    rw [Finset.sum_subset hsub (fun d _ hd => by simp [notMem_support_iff.mp hd])]
    apply Finset.sum_congr rfl
    intro d _
    rw [coeff_smul, map_smul, smul_monomial]

lemma coeff_polyDualCoeff1 (P : MvPolynomial (Fin 5) (DualNumbers k)) (d : Fin 5 →₀ ℕ) :
    coeff d (polyDualCoeff1 k P) = dualCoeff1 k (coeff d P) := by
  change coeff d (∑ e ∈ P.support, monomial e (dualCoeff1 k (coeff e P))) = _
  rw [coeff_sum]
  by_cases hd : d ∈ P.support
  · rw [Finset.sum_eq_single d]
    · simp
    · intro e _ hed; rw [coeff_monomial, if_neg hed]
    · intro h; exact (h hd).elim
  · rw [notMem_support_iff.mp hd, map_zero]
    apply Finset.sum_eq_zero
    intro e he
    rw [coeff_monomial, if_neg (fun h => hd (by rwa [← h]))]

lemma polyDualCoeff1_lift (p : MvPolynomial (Fin 5) k) :
    polyDualCoeff1 k (liftToDual k p) = 0 := by
  ext d
  rw [coeff_polyDualCoeff1, liftToDual, coeff_map, dualCoeff1_of, coeff_zero]

lemma polyDualCoeff1_eps2_mul_lift (p : MvPolynomial (Fin 5) k) :
    polyDualCoeff1 k (C (eps2 k) * liftToDual k p) = p := by
  ext d
  rw [coeff_polyDualCoeff1, coeff_C_mul, liftToDual, coeff_map]
  have hsm : eps2 k * AdjoinRoot.of ((Polynomial.X : Polynomial k) ^ 2) (coeff d p) =
      coeff d p • eps2 k := by
    rw [mul_comm, Algebra.smul_def]; rfl
  rw [hsm, map_smul, dualCoeff1_eps2, smul_eq_mul, mul_one]

lemma poly_dual_decomp (P : MvPolynomial (Fin 5) (DualNumbers k)) :
    P = liftToDual k (pi21 k P) + C (eps2 k) * liftToDual k (polyDualCoeff1 k P) := by
  ext d
  rw [coeff_add, coeff_C_mul, liftToDual, coeff_map, coeff_map, pi21, coeff_map,
    coeff_polyDualCoeff1, mul_comm (eps2 k)]
  exact dual_decomp (coeff d P)

/-- Good-monomial index type `{ d : Fin 5 →₀ ℕ // ¬ isBad d }`. -/
abbrev GoodMonom : Type := { d : Fin 5 →₀ ℕ // ¬ isBad d }

/-- Projection of `p : MvPolynomial (Fin 5) k` onto its good-monomial coefficients. -/
noncomputable def projGood (k : Type*) [Field k] :
    MvPolynomial (Fin 5) k →ₗ[k] (GoodMonom →₀ k) where
  toFun p := ∑ d ∈ p.support,
    if h : ¬ isBad d then Finsupp.single ⟨d, h⟩ (coeff d p) else 0
  map_add' p q := by
    have hsub1 : p.support ⊆ p.support ∪ q.support := Finset.subset_union_left
    have hsub2 : q.support ⊆ p.support ∪ q.support := Finset.subset_union_right
    have hsub3 : (p + q).support ⊆ p.support ∪ q.support := support_add
    rw [Finset.sum_subset hsub3 (fun d _ hd => by simp [notMem_support_iff.mp hd]),
      Finset.sum_subset hsub1 (fun d _ hd => by simp [notMem_support_iff.mp hd]),
      Finset.sum_subset hsub2 (fun d _ hd => by simp [notMem_support_iff.mp hd]),
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    by_cases h : ¬ isBad d
    · simp [dif_pos h, coeff_add, Finsupp.single_add]
    · simp [dif_neg h]
  map_smul' c p := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    have hsub : (c • p).support ⊆ p.support := by
      intro d hd
      rw [mem_support_iff, coeff_smul, smul_eq_mul] at hd
      exact mem_support_iff.mpr (right_ne_zero_of_mul hd)
    rw [Finset.sum_subset hsub (fun d _ hd => by simp [notMem_support_iff.mp hd])]
    apply Finset.sum_congr rfl
    intro d _
    by_cases h : ¬ isBad d
    · simp [dif_pos h, coeff_smul, Finsupp.smul_single]
    · simp [dif_neg h]

lemma projGood_apply (p : MvPolynomial (Fin 5) k) (d : GoodMonom) :
    projGood k p d = coeff d.1 p := by
  change (∑ e ∈ p.support, if h : ¬ isBad e then Finsupp.single ⟨e, h⟩ (coeff e p) else 0) d = _
  rw [Finsupp.finsetSum_apply]
  by_cases hd : d.1 ∈ p.support
  · rw [Finset.sum_eq_single d.1]
    · rw [dif_pos d.2, Finsupp.single_eq_same]
    · intro e _ hed
      by_cases he : ¬ isBad e
      · rw [dif_pos he, Finsupp.single_eq_of_ne (fun h => hed (congr_arg Subtype.val h).symm)]
      · rw [dif_neg he]; rfl
    · intro h; exact (h hd).elim
  · rw [notMem_support_iff.mp hd]
    apply Finset.sum_eq_zero
    intro e he
    by_cases hne : ¬ isBad e
    · have hne' : (⟨e, hne⟩ : GoodMonom) ≠ d := by
        intro h
        have hval : e = d.1 := congr_arg Subtype.val h
        rw [hval] at he
        exact hd he
      rw [dif_pos hne, Finsupp.single_eq_of_ne hne'.symm]
    · rw [dif_neg hne]; rfl

lemma projGood_eq_zero_iff {p : MvPolynomial (Fin 5) k} :
    projGood k p = 0 ↔ p ∈ fourLinesIdeal k := by
  rw [mem_fourLinesIdeal_iff, Finsupp.ext_iff]
  constructor
  · intro h d hd; simpa [projGood_apply] using h ⟨d, hd⟩
  · intro h ⟨d, hd⟩; simpa [projGood_apply] using h d hd

/-- Well-defined `k`-linear projection `FourLinesRing k →ₗ[k] (GoodMonom →₀ k)`. -/
noncomputable def ringProjGood (k : Type*) [Field k] :
    FourLinesRing k →ₗ[k] (GoodMonom →₀ k) :=
  Submodule.liftQ ((fourLinesIdeal k).restrictScalars k) (projGood k) (by
    intro p hp
    exact projGood_eq_zero_iff.mpr hp)

lemma ringProjGood_mk (p : MvPolynomial (Fin 5) k) :
    ringProjGood k (Ideal.Quotient.mk (fourLinesIdeal k) p) = projGood k p := rfl

/-- The 24-parameter vector for our explicit obstructed deformation:
`g_{01} = x_0 w`, `g_{02} = x_2 w`, `g_{12} = x_1 w`, `g_{03} = g_{13} = g_{23} = 0`. -/
def obstrParams (k : Type*) [Field k] : Fin 6 × Fin 4 → k
  | (0, 0) => 1
  | (1, 2) => 1
  | (3, 0) => 1
  | _ => 0

lemma paramPoly_obstr (p : Fin 6) :
    paramPoly k (obstrParams k) p =
      match p with
      | 0 => X 0 * X 4
      | 1 => X 2 * X 4
      | 3 => X 1 * X 4
      | _ => 0 := by
  fin_cases p <;>
    simp [paramPoly, obstrParams, Fin.sum_univ_four, tangentMonom, pairOfFin6, X, monomial_mul]

/-- The `A_2`-linear map `Θ : S_2 →ₗ[A_2] (GoodMonom →₀ A_2)` whose kernel is exactly
`obstructedFirstOrderIdeal k` and which is surjective. -/
noncomputable def flatIsoMap (k : Type*) [Field k] :
    MvPolynomial (Fin 5) (DualNumbers k) →ₗ[DualNumbers k] (GoodMonom →₀ DualNumbers k) where
  toFun P :=
    Finsupp.mapRange (AdjoinRoot.of ((Polynomial.X : Polynomial k) ^ 2)) (map_zero _)
      (projGood k (pi21 k P)) +
    eps2 k • Finsupp.mapRange (AdjoinRoot.of ((Polynomial.X : Polynomial k) ^ 2)) (map_zero _)
      (projGood k (polyDualCoeff1 k P) - ringProjGood k (psiFull k (obstrParams k) (pi21 k P)))
  map_add' P Q := by
    ext d
    simp only [map_add, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.mapRange_apply,
      Finsupp.sub_apply, smul_eq_mul, map_sub]
    ring
  map_smul' a P := by
    have ha := dual_decomp a
    set a₀ := dualToBase k a
    set a₁ := dualCoeff1 k a
    have hsmul : a • P = C a * P := by
      ext d; simp [coeff_C_mul]
    have hpi : pi21 k (a • P) = a₀ • pi21 k P := by
      ext d
      simp [hsmul, pi21, coeff_map, coeff_C_mul, a₀]
    have hc1 : polyDualCoeff1 k (a • P) = a₀ • polyDualCoeff1 k P + a₁ • pi21 k P := by
      ext d
      rw [hsmul, coeff_polyDualCoeff1, coeff_C_mul, coeff_add, coeff_smul, coeff_smul,
        smul_eq_mul, smul_eq_mul, coeff_polyDualCoeff1, pi21, coeff_map]
      have hprod : a * coeff d P =
          AdjoinRoot.of _ (a₀ * dualToBase k (coeff d P)) +
          AdjoinRoot.of _ (a₀ * dualCoeff1 k (coeff d P) + a₁ * dualToBase k (coeff d P)) *
            eps2 k := by
        conv_lhs => rw [ha, dual_decomp (coeff d P)]
        simp only [map_add, map_mul]
        calc (AdjoinRoot.of _ a₀ + AdjoinRoot.of _ a₁ * eps2 k) *
              (AdjoinRoot.of _ (dualToBase k (coeff d P)) +
               AdjoinRoot.of _ (dualCoeff1 k (coeff d P)) * eps2 k)
            = AdjoinRoot.of _ a₀ * AdjoinRoot.of _ (dualToBase k (coeff d P)) +
              (AdjoinRoot.of _ a₀ * AdjoinRoot.of _ (dualCoeff1 k (coeff d P)) +
               AdjoinRoot.of _ a₁ * AdjoinRoot.of _ (dualToBase k (coeff d P))) * eps2 k +
              AdjoinRoot.of _ a₁ * AdjoinRoot.of _ (dualCoeff1 k (coeff d P)) * (eps2 k * eps2 k) := by
                ring
          _ = _ := by rw [eps2_mul_self, mul_zero, add_zero]
      rw [hprod, map_add, dualCoeff1_of, zero_add]
      have hsm : AdjoinRoot.of ((Polynomial.X : Polynomial k) ^ 2)
          (a₀ * dualCoeff1 k (coeff d P) + a₁ * dualToBase k (coeff d P)) * eps2 k =
          (a₀ * dualCoeff1 k (coeff d P) + a₁ * dualToBase k (coeff d P)) • eps2 k := by
        rw [Algebra.smul_def]; rfl
      rw [hsm, map_smul, dualCoeff1_eps2, smul_eq_mul, mul_one]
    ext d
    simp only [hpi, hc1, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.mapRange_apply, Finsupp.sub_apply, smul_eq_mul, RingHom.id_apply]
    conv_rhs => rw [ha]
    simp only [map_add, map_sub, map_mul]
    calc AdjoinRoot.of _ a₀ * AdjoinRoot.of _ (projGood k (pi21 k P) d) +
          eps2 k * (AdjoinRoot.of _ a₀ * AdjoinRoot.of _ (projGood k (polyDualCoeff1 k P) d) +
            AdjoinRoot.of _ a₁ * AdjoinRoot.of _ (projGood k (pi21 k P) d) -
            AdjoinRoot.of _ a₀ * AdjoinRoot.of _ (ringProjGood k (psiFull k (obstrParams k) (pi21 k P)) d))
        = (AdjoinRoot.of _ a₀ + AdjoinRoot.of _ a₁ * eps2 k) *
            (AdjoinRoot.of _ (projGood k (pi21 k P) d) +
              eps2 k * (AdjoinRoot.of _ (projGood k (polyDualCoeff1 k P) d) -
                AdjoinRoot.of _ (ringProjGood k (psiFull k (obstrParams k) (pi21 k P)) d))) -
          AdjoinRoot.of _ a₁ *
            (AdjoinRoot.of _ (projGood k (polyDualCoeff1 k P) d) -
              AdjoinRoot.of _ (ringProjGood k (psiFull k (obstrParams k) (pi21 k P)) d)) *
            (eps2 k * eps2 k) := by ring
      _ = _ := by rw [eps2_mul_self, mul_zero, sub_zero]

lemma flatIsoMap_eq_zero_iff (P : MvPolynomial (Fin 5) (DualNumbers k)) :
    flatIsoMap k P = 0 ↔
      pi21 k P ∈ fourLinesIdeal k ∧
      Ideal.Quotient.mk (fourLinesIdeal k) (polyDualCoeff1 k P) =
        psiFull k (obstrParams k) (pi21 k P) := by
  have hcoord : ∀ u v : GoodMonom →₀ k,
      Finsupp.mapRange (AdjoinRoot.of ((Polynomial.X : Polynomial k) ^ 2)) (map_zero _) u +
        eps2 k • Finsupp.mapRange (AdjoinRoot.of ((Polynomial.X : Polynomial k) ^ 2)) (map_zero _) v = 0 ↔
      u = 0 ∧ v = 0 := by
    intro u v
    constructor
    · intro h
      have h0 : ∀ d, u d = 0 := by
        intro d
        have hd := congr_arg (fun f => dualToBase k (f d)) h
        simp [dualToBase_of, dualToBase_eps2] at hd
        exact hd
      have h1 : ∀ d, v d = 0 := by
        intro d
        have hd := congr_arg (fun f => dualCoeff1 k (f d)) h
        have hsm : eps2 k * AdjoinRoot.of ((Polynomial.X : Polynomial k) ^ 2) (v d) = v d • eps2 k := by
          rw [mul_comm, Algebra.smul_def]; rfl
        simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul,
          Finsupp.zero_apply, map_add, map_zero, dualCoeff1_of, zero_add, hsm, map_smul,
          dualCoeff1_eps2, mul_one] at hd
        exact hd
      exact ⟨Finsupp.ext h0, Finsupp.ext h1⟩
    · rintro ⟨rfl, rfl⟩; simp
  rw [flatIsoMap, LinearMap.coe_mk, AddHom.coe_mk, hcoord, projGood_eq_zero_iff, sub_eq_zero]
  constructor
  · rintro ⟨hp, hq⟩
    refine ⟨hp, ?_⟩
    rw [← ringProjGood_mk] at hq
    have hdiff : Ideal.Quotient.mk (fourLinesIdeal k) (polyDualCoeff1 k P) -
        psiFull k (obstrParams k) (pi21 k P) = 0 := by
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective
        (Ideal.Quotient.mk (fourLinesIdeal k) (polyDualCoeff1 k P) -
          psiFull k (obstrParams k) (pi21 k P))
      rw [← hr, Ideal.Quotient.eq_zero_iff_mem, ← projGood_eq_zero_iff, ← ringProjGood_mk, hr,
        map_sub, hq, sub_self]
    exact sub_eq_zero.mp hdiff
  · rintro ⟨hp, hq⟩
    exact ⟨hp, by rw [← ringProjGood_mk, hq]⟩

lemma ker_flatIsoMap_eq_obstructed :
    LinearMap.ker (flatIsoMap k) =
      (obstructedFirstOrderIdeal k).restrictScalars (DualNumbers k) := by
  ext P
  rw [LinearMap.mem_ker, flatIsoMap_eq_zero_iff]
  change _ ↔ P ∈ obstructedFirstOrderIdeal k
  constructor
  · rintro ⟨hp0, hp1⟩
    rw [poly_dual_decomp P]
    set p0 := pi21 k P
    set p1 := polyDualCoeff1 k P
    have hstep : ∀ q ∈ fourLinesIdeal k,
        ∃ r : MvPolynomial (Fin 5) k,
          Ideal.Quotient.mk (fourLinesIdeal k) r = psiFull k (obstrParams k) q ∧
          liftToDual k q + C (eps2 k) * liftToDual k r ∈ obstructedFirstOrderIdeal k := by
      intro q hq
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
      · intro g hg
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
        · refine ⟨X 0 * X 4, ?_, ?_⟩
          · have h := (psiOfParams_gen (k := k) (obstrParams k) 0).symm
            rw [paramPoly_obstr] at h
            exact h
          · exact Ideal.subset_span (by simp [liftToDual, eps2])
        · refine ⟨X 2 * X 4, ?_, ?_⟩
          · have h := (psiOfParams_gen (k := k) (obstrParams k) 1).symm
            rw [paramPoly_obstr] at h
            exact h
          · exact Ideal.subset_span (by simp [liftToDual, eps2])
        · refine ⟨0, ?_, ?_⟩
          · have h := (psiOfParams_gen (k := k) (obstrParams k) 2).symm
            rw [paramPoly_obstr] at h
            exact h
          · simp only [map_zero, mul_zero, add_zero]
            exact Ideal.subset_span (by simp [liftToDual])
        · refine ⟨X 1 * X 4, ?_, ?_⟩
          · have h := (psiOfParams_gen (k := k) (obstrParams k) 3).symm
            rw [paramPoly_obstr] at h
            exact h
          · exact Ideal.subset_span (by simp [liftToDual, eps2])
        · refine ⟨0, ?_, ?_⟩
          · have h := (psiOfParams_gen (k := k) (obstrParams k) 4).symm
            rw [paramPoly_obstr] at h
            exact h
          · simp only [map_zero, mul_zero, add_zero]
            exact Ideal.subset_span (by simp [liftToDual])
        · refine ⟨0, ?_, ?_⟩
          · have h := (psiOfParams_gen (k := k) (obstrParams k) 5).symm
            rw [paramPoly_obstr] at h
            exact h
          · simp only [map_zero, mul_zero, add_zero]
            exact Ideal.subset_span (by simp [liftToDual])
      · exact ⟨0, by simp, by simp⟩
      · intro a b _ _ ⟨ra, hra, hma⟩ ⟨rb, hrb, hmb⟩
        refine ⟨ra + rb, by simp [hra, hrb], ?_⟩
        have h : liftToDual k (a + b) + C (eps2 k) * liftToDual k (ra + rb) =
            (liftToDual k a + C (eps2 k) * liftToDual k ra) +
            (liftToDual k b + C (eps2 k) * liftToDual k rb) := by
          simp only [map_add]; ring
        rw [h]
        exact Ideal.add_mem _ hma hmb
      · intro s a ha ⟨ra, hra, hma⟩
        refine ⟨s * ra, ?_, ?_⟩
        · rw [smul_eq_mul, psiFull_mul_of_mem_ideal (obstrParams k) s ha, map_mul, hra]
        · have h : liftToDual k (s • a) + C (eps2 k) * liftToDual k (s * ra) =
              liftToDual k s * (liftToDual k a + C (eps2 k) * liftToDual k ra) := by
            simp only [smul_eq_mul, map_mul]; ring
          rw [h]
          exact Ideal.mul_mem_left _ _ hma
    rcases hstep p0 hp0 with ⟨r, hr, hmem⟩
    have hdiff_mem : p1 - r ∈ fourLinesIdeal k := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hp1, hr, sub_self]
    rcases hstep (p1 - r) hdiff_mem with ⟨r', _, hmem'⟩
    have heps_mem : C (eps2 k) * liftToDual k (p1 - r) ∈ obstructedFirstOrderIdeal k := by
      have hmul := Ideal.mul_mem_left _ (C (eps2 k)) hmem'
      have hsimp : C (eps2 k) * (liftToDual k (p1 - r) + C (eps2 k) * liftToDual k r') =
          C (eps2 k) * liftToDual k (p1 - r) := by
        rw [mul_add, ← mul_assoc, ← map_mul, eps2_mul_self, map_zero, zero_mul, add_zero]
      rwa [hsimp] at hmul
    have htotal : liftToDual k p0 + C (eps2 k) * liftToDual k p1 =
        (liftToDual k p0 + C (eps2 k) * liftToDual k r) +
        C (eps2 k) * liftToDual k (p1 - r) := by
      simp only [map_sub]; ring
    rw [htotal]
    exact Ideal.add_mem _ hmem heps_mem
  · intro hP
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
    · intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
      · refine ⟨by simp [pi21, dualToBase]; exact X_mul_X_mem_fourLinesIdeal (i := 0) (j := 1) (by decide), ?_⟩
        have h1 : pi21 k (X (0 : Fin 5) * X 1 + C (eps2 k) * (X 0 * X 4)) = X 0 * X 1 := by
          simp [pi21, eps2, dualToBase]
        have h2 : polyDualCoeff1 k (X (0 : Fin 5) * X 1 + C (eps2 k) * (X 0 * X 4)) = X 0 * X 4 := by
          have hlift : (X (0 : Fin 5) * X 1 : MvPolynomial (Fin 5) (DualNumbers k)) =
              liftToDual k (X 0 * X 1) := by simp [liftToDual]
          have hlift2 : (X (0 : Fin 5) * X 4 : MvPolynomial (Fin 5) (DualNumbers k)) =
              liftToDual k (X 0 * X 4) := by simp [liftToDual]
          rw [hlift, hlift2, map_add, polyDualCoeff1_lift, polyDualCoeff1_eps2_mul_lift, zero_add]
        change Ideal.Quotient.mk (fourLinesIdeal k)
            (polyDualCoeff1 k (X (0 : Fin 5) * X 1 + C (eps2 k) * (X 0 * X 4))) =
          psiFull k (obstrParams k) (pi21 k (X (0 : Fin 5) * X 1 + C (eps2 k) * (X 0 * X 4)))
        rw [h1, h2]
        have h := (psiOfParams_gen (k := k) (obstrParams k) 0).symm
        rw [paramPoly_obstr] at h
        exact h
      · refine ⟨by simp [pi21, dualToBase]; exact X_mul_X_mem_fourLinesIdeal (i := 0) (j := 2) (by decide), ?_⟩
        have h1 : pi21 k (X (0 : Fin 5) * X 2 + C (eps2 k) * (X 2 * X 4)) = X 0 * X 2 := by
          simp [pi21, eps2, dualToBase]
        have h2 : polyDualCoeff1 k (X (0 : Fin 5) * X 2 + C (eps2 k) * (X 2 * X 4)) = X 2 * X 4 := by
          have hlift : (X (0 : Fin 5) * X 2 : MvPolynomial (Fin 5) (DualNumbers k)) =
              liftToDual k (X 0 * X 2) := by simp [liftToDual]
          have hlift2 : (X (2 : Fin 5) * X 4 : MvPolynomial (Fin 5) (DualNumbers k)) =
              liftToDual k (X 2 * X 4) := by simp [liftToDual]
          rw [hlift, hlift2, map_add, polyDualCoeff1_lift, polyDualCoeff1_eps2_mul_lift, zero_add]
        change Ideal.Quotient.mk (fourLinesIdeal k)
            (polyDualCoeff1 k (X (0 : Fin 5) * X 2 + C (eps2 k) * (X 2 * X 4))) =
          psiFull k (obstrParams k) (pi21 k (X (0 : Fin 5) * X 2 + C (eps2 k) * (X 2 * X 4)))
        rw [h1, h2]
        have h := (psiOfParams_gen (k := k) (obstrParams k) 1).symm
        rw [paramPoly_obstr] at h
        exact h
      · refine ⟨by simp [pi21, dualToBase]; exact X_mul_X_mem_fourLinesIdeal (i := 1) (j := 2) (by decide), ?_⟩
        have h1 : pi21 k (X (1 : Fin 5) * X 2 + C (eps2 k) * (X 1 * X 4)) = X 1 * X 2 := by
          simp [pi21, eps2, dualToBase]
        have h2 : polyDualCoeff1 k (X (1 : Fin 5) * X 2 + C (eps2 k) * (X 1 * X 4)) = X 1 * X 4 := by
          have hlift : (X (1 : Fin 5) * X 2 : MvPolynomial (Fin 5) (DualNumbers k)) =
              liftToDual k (X 1 * X 2) := by simp [liftToDual]
          have hlift2 : (X (1 : Fin 5) * X 4 : MvPolynomial (Fin 5) (DualNumbers k)) =
              liftToDual k (X 1 * X 4) := by simp [liftToDual]
          rw [hlift, hlift2, map_add, polyDualCoeff1_lift, polyDualCoeff1_eps2_mul_lift, zero_add]
        change Ideal.Quotient.mk (fourLinesIdeal k)
            (polyDualCoeff1 k (X (1 : Fin 5) * X 2 + C (eps2 k) * (X 1 * X 4))) =
          psiFull k (obstrParams k) (pi21 k (X (1 : Fin 5) * X 2 + C (eps2 k) * (X 1 * X 4)))
        rw [h1, h2]
        have h := (psiOfParams_gen (k := k) (obstrParams k) 3).symm
        rw [paramPoly_obstr] at h
        exact h
      · refine ⟨by simp [pi21]; exact X_mul_X_mem_fourLinesIdeal (i := 0) (j := 3) (by decide), ?_⟩
        have h1 : pi21 k (X (0 : Fin 5) * X 3) = X 0 * X 3 := by simp [pi21]
        have h2 : polyDualCoeff1 k (X (0 : Fin 5) * X 3) = 0 := by
          have hlift : (X (0 : Fin 5) * X 3 : MvPolynomial (Fin 5) (DualNumbers k)) =
              liftToDual k (X 0 * X 3) := by simp [liftToDual]
          rw [hlift, polyDualCoeff1_lift]
        rw [h1, h2, map_zero]
        have h := (psiOfParams_gen (k := k) (obstrParams k) 2).symm
        rw [paramPoly_obstr] at h
        exact h
      · refine ⟨by simp [pi21]; exact X_mul_X_mem_fourLinesIdeal (i := 1) (j := 3) (by decide), ?_⟩
        have h1 : pi21 k (X (1 : Fin 5) * X 3) = X 1 * X 3 := by simp [pi21]
        have h2 : polyDualCoeff1 k (X (1 : Fin 5) * X 3) = 0 := by
          have hlift : (X (1 : Fin 5) * X 3 : MvPolynomial (Fin 5) (DualNumbers k)) =
              liftToDual k (X 1 * X 3) := by simp [liftToDual]
          rw [hlift, polyDualCoeff1_lift]
        rw [h1, h2, map_zero]
        have h := (psiOfParams_gen (k := k) (obstrParams k) 4).symm
        rw [paramPoly_obstr] at h
        exact h
      · refine ⟨by simp [pi21]; exact X_mul_X_mem_fourLinesIdeal (i := 2) (j := 3) (by decide), ?_⟩
        have h1 : pi21 k (X (2 : Fin 5) * X 3) = X 2 * X 3 := by simp [pi21]
        have h2 : polyDualCoeff1 k (X (2 : Fin 5) * X 3) = 0 := by
          have hlift : (X (2 : Fin 5) * X 3 : MvPolynomial (Fin 5) (DualNumbers k)) =
              liftToDual k (X 2 * X 3) := by simp [liftToDual]
          rw [hlift, polyDualCoeff1_lift]
        rw [h1, h2, map_zero]
        have h := (psiOfParams_gen (k := k) (obstrParams k) 5).symm
        rw [paramPoly_obstr] at h
        exact h
    · exact ⟨by simp, by simp⟩
    · intro A B _ _ ⟨hA0, hA1⟩ ⟨hB0, hB1⟩
      exact ⟨by rw [map_add]; exact Ideal.add_mem _ hA0 hB0, by simp [hA1, hB1]⟩
    · intro R A _ ⟨hA0, hA1⟩
      have hmul : R * A = liftToDual k (pi21 k R * pi21 k A) +
          C (eps2 k) * liftToDual k (pi21 k R * polyDualCoeff1 k A + polyDualCoeff1 k R * pi21 k A) := by
        conv_lhs => rw [poly_dual_decomp R, poly_dual_decomp A]
        simp only [map_add, map_mul]
        calc (liftToDual k (pi21 k R) + C (eps2 k) * liftToDual k (polyDualCoeff1 k R)) *
              (liftToDual k (pi21 k A) + C (eps2 k) * liftToDual k (polyDualCoeff1 k A))
            = liftToDual k (pi21 k R) * liftToDual k (pi21 k A) +
              C (eps2 k) * (liftToDual k (pi21 k R) * liftToDual k (polyDualCoeff1 k A) +
                liftToDual k (polyDualCoeff1 k R) * liftToDual k (pi21 k A)) +
              (C (eps2 k) * C (eps2 k)) *
                (liftToDual k (polyDualCoeff1 k R) * liftToDual k (polyDualCoeff1 k A)) := by ring
          _ = _ := by rw [← C_mul, eps2_mul_self, map_zero, zero_mul, add_zero]
      have hpi_mul : pi21 k (R * A) = pi21 k R * pi21 k A := map_mul _ _ _
      have hc1_mul : polyDualCoeff1 k (R * A) =
          pi21 k R * polyDualCoeff1 k A + polyDualCoeff1 k R * pi21 k A := by
        rw [hmul, map_add, polyDualCoeff1_lift, polyDualCoeff1_eps2_mul_lift, zero_add]
      refine ⟨by rw [smul_eq_mul, hpi_mul]; exact Ideal.mul_mem_left _ _ hA0, ?_⟩
      rw [smul_eq_mul, hpi_mul, hc1_mul, map_add, map_mul, map_mul,
        psiFull_mul_of_mem_ideal (obstrParams k) (pi21 k R) hA0, hA1,
        (Ideal.Quotient.eq_zero_iff_mem.mpr hA0), mul_zero, add_zero]

lemma flatIsoMap_surjective : Function.Surjective (flatIsoMap k) := by
  intro v
  refine ⟨∑ d ∈ v.support, C (v d) * monomial d.1 1, ?_⟩
  have hpi : pi21 k (∑ d ∈ v.support, C (v d) * monomial d.1 1) =
      ∑ d ∈ v.support, monomial d.1 (dualToBase k (v d)) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro d _
    simp [pi21, C_mul_monomial]
  have hc1 : polyDualCoeff1 k (∑ d ∈ v.support, C (v d) * monomial d.1 1) =
      ∑ d ∈ v.support, monomial d.1 (dualCoeff1 k (v d)) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro d _
    ext e
    rw [coeff_polyDualCoeff1, coeff_C_mul, coeff_monomial, coeff_monomial]
    split_ifs <;> simp
  have hpsi : psiFull k (obstrParams k) (pi21 k (∑ d ∈ v.support, C (v d) * monomial d.1 1)) = 0 := by
    rw [hpi, map_sum]
    apply Finset.sum_eq_zero
    intro d _
    rw [psiFull_monomial, psiOnMonom_eq_zero_of_not_isBad _ d.2, smul_zero]
  ext d
  simp only [flatIsoMap, LinearMap.coe_mk, AddHom.coe_mk, hpsi, map_zero, sub_zero,
    Finsupp.add_apply, Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
  have hp0 : projGood k (pi21 k (∑ e ∈ v.support, C (v e) * monomial e.1 1)) d =
      dualToBase k (v d) := by
    rw [projGood_apply, hpi, coeff_sum]
    by_cases hd : d ∈ v.support
    · rw [Finset.sum_eq_single d]
      · simp
      · intro e _ hed; rw [coeff_monomial, if_neg (fun h => hed (Subtype.ext h))]
      · intro h; exact (h hd).elim
    · rw [Finsupp.notMem_support_iff.mp hd, map_zero]
      apply Finset.sum_eq_zero
      intro e he
      rw [coeff_monomial, if_neg (fun h => hd (by rwa [← Subtype.ext h]))]
  have hp1 : projGood k (polyDualCoeff1 k (∑ e ∈ v.support, C (v e) * monomial e.1 1)) d =
      dualCoeff1 k (v d) := by
    rw [projGood_apply, hc1, coeff_sum]
    by_cases hd : d ∈ v.support
    · rw [Finset.sum_eq_single d]
      · simp
      · intro e _ hed; rw [coeff_monomial, if_neg (fun h => hed (Subtype.ext h))]
      · intro h; exact (h hd).elim
    · rw [Finsupp.notMem_support_iff.mp hd, map_zero]
      apply Finset.sum_eq_zero
      intro e he
      rw [coeff_monomial, if_neg (fun h => hd (by rwa [← Subtype.ext h]))]
  rw [hp0, hp1, mul_comm (eps2 k)]
  exact (dual_decomp (v d)).symm

/-- Conjunct 8: `S_2 ⧸ obstructedFirstOrderIdeal k` is free, hence flat, over `DualNumbers k`. -/
theorem flat_firstOrder (k : Type*) [Field k] :
    Module.Flat (DualNumbers k)
      (MvPolynomial (Fin 5) (DualNumbers k) ⧸ obstructedFirstOrderIdeal k) := by
  have hequiv :
      (MvPolynomial (Fin 5) (DualNumbers k) ⧸ obstructedFirstOrderIdeal k) ≃ₗ[DualNumbers k]
        (GoodMonom →₀ DualNumbers k) :=
    (Submodule.quotEquivOfEq _ _ (ker_flatIsoMap_eq_obstructed (k := k)).symm).trans
      (LinearMap.quotKerEquivOfSurjective (flatIsoMap k) (flatIsoMap_surjective (k := k)))
  have : Module.Free (DualNumbers k)
      (MvPolynomial (Fin 5) (DualNumbers k) ⧸ obstructedFirstOrderIdeal k) :=
    Module.Free.of_equiv hequiv.symm
  exact Module.Flat.of_free

end FirstOrderFlatness

section SecondOrderObstruction

variable {k : Type*} [Field k]

/-- Second-order generator `ε_3 ∈ k[ε]/(ε^3)`. -/
noncomputable def eps3 (k : Type*) [Field k] : SecondOrderRing k :=
  AdjoinRoot.root ((Polynomial.X : Polynomial k) ^ 3)

lemma eps3_cube : eps3 k ^ 3 = 0 := by
  have h := AdjoinRoot.eval₂_root ((Polynomial.X : Polynomial k) ^ 3)
  rwa [Polynomial.eval₂_X_pow] at h

/-- Reduction `A_3 →+* k` sending `ε_3 ↦ 0`. -/
noncomputable def secondToBase (k : Type*) [Field k] : SecondOrderRing k →+* k :=
  (dualToBase k).comp (secondToDual k)

lemma secondToBase_of (c : k) : secondToBase k (AdjoinRoot.of _ c) = c := by
  simp [secondToBase, secondToDual, dualToBase]

lemma secondToBase_eps3 : secondToBase k (eps3 k) = 0 := by
  simp [secondToBase, secondToDual, dualToBase, eps3]

/-- Power basis of `SecondOrderRing k = AdjoinRoot (X^3)`. -/
noncomputable def pb3 (k : Type*) [Field k] : PowerBasis k (SecondOrderRing k) :=
  AdjoinRoot.powerBasis (pow_ne_zero 3 (Polynomial.X_ne_zero (R := k)))

lemma pb3_dim : (pb3 k).dim = 3 := by
  simp [pb3, AdjoinRoot.powerBasis_dim]

lemma pb3_gen : (pb3 k).gen = eps3 k := rfl

/-- Coefficient extractions `c_1, c_2` for `c_0 + c_1 ε_3 + c_2 ε_3^2 ∈ SecondOrderRing k`. -/
noncomputable def secCoeff1 (k : Type*) [Field k] : SecondOrderRing k →ₗ[k] k :=
  (Finsupp.lapply (⟨1, by rw [pb3_dim]; omega⟩ : Fin (pb3 k).dim)).comp (pb3 k).basis.repr.toLinearMap

noncomputable def secCoeff2 (k : Type*) [Field k] : SecondOrderRing k →ₗ[k] k :=
  (Finsupp.lapply (⟨2, by rw [pb3_dim]; omega⟩ : Fin (pb3 k).dim)).comp (pb3 k).basis.repr.toLinearMap

lemma secCoeff2_of_mul_eps3_sq (c : k) :
    secCoeff2 k (AdjoinRoot.of _ c * eps3 k ^ 2) = c := by
  have h1 : AdjoinRoot.of ((Polynomial.X : Polynomial k) ^ 3) c * eps3 k ^ 2 =
      c • (pb3 k).basis ⟨2, by rw [pb3_dim]; omega⟩ := by
    rw [PowerBasis.coe_basis, pb3_gen, Algebra.smul_def]; rfl
  rw [h1, map_smul, secCoeff2, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Module.Basis.repr_self, Finsupp.lapply_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]

lemma sec_decomp (a : SecondOrderRing k) :
    a = AdjoinRoot.of _ (secondToBase k a) +
        AdjoinRoot.of _ (secCoeff1 k a) * eps3 k +
        AdjoinRoot.of _ (secCoeff2 k a) * eps3 k ^ 2 := by
  have hsum := ((pb3 k).basis.sum_repr a).symm
  let i0 : Fin (pb3 k).dim := ⟨0, by rw [pb3_dim]; omega⟩
  let i1 : Fin (pb3 k).dim := ⟨1, by rw [pb3_dim]; omega⟩
  let i2 : Fin (pb3 k).dim := ⟨2, by rw [pb3_dim]; omega⟩
  have huniv : (Finset.univ : Finset (Fin (pb3 k).dim)) = {i0, i1, i2} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hi : i.1 < 3 := by simpa [pb3_dim] using i.2
    have hcases : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 := by omega
    rcases hcases with h | h | h
    · left; exact Fin.ext h
    · right; left; exact Fin.ext h
    · right; right; exact Fin.ext h
  have h01 : i0 ≠ i1 := by intro h; simp [i0, i1, Fin.ext_iff] at h
  have h02 : i0 ≠ i2 := by intro h; simp [i0, i2, Fin.ext_iff] at h
  have h12 : i1 ≠ i2 := by intro h; simp [i1, i2, Fin.ext_iff] at h
  rw [huniv, Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12] at hsum
  simp only [PowerBasis.coe_basis, pb3_gen] at hsum
  have hi0 : (i0 : ℕ) = 0 := rfl
  have hi1 : (i1 : ℕ) = 1 := rfl
  have hi2 : (i2 : ℕ) = 2 := rfl
  rw [hi0, hi1, hi2, pow_zero, pow_one] at hsum
  have ha : a = AdjoinRoot.of _ ((pb3 k).basis.repr a i0) +
      AdjoinRoot.of _ ((pb3 k).basis.repr a i1) * eps3 k +
      AdjoinRoot.of _ ((pb3 k).basis.repr a i2) * eps3 k ^ 2 := by
    have h' : a = AdjoinRoot.of _ ((pb3 k).basis.repr a i0) +
        (AdjoinRoot.of _ ((pb3 k).basis.repr a i1) * eps3 k +
         AdjoinRoot.of _ ((pb3 k).basis.repr a i2) * eps3 k ^ 2) := by
      simpa [Algebra.smul_def] using hsum
    conv_lhs => rw [h']
    ring
  have h0 : secondToBase k a = (pb3 k).basis.repr a i0 := by
    conv_lhs => rw [ha]
    simp [secondToBase_of, secondToBase_eps3]
  have h1 : secCoeff1 k a = (pb3 k).basis.repr a i1 := rfl
  have h2 : secCoeff2 k a = (pb3 k).basis.repr a i2 := rfl
  rwa [← h0, ← h1, ← h2] at ha

/-- Lift `MvPolynomial (Fin 5) k →+* MvPolynomial (Fin 5) (SecondOrderRing k)`. -/
noncomputable def liftToSec (k : Type*) [Field k] :
    MvPolynomial (Fin 5) k →+* MvPolynomial (Fin 5) (SecondOrderRing k) :=
  MvPolynomial.map (AdjoinRoot.of ((Polynomial.X : Polynomial k) ^ 3))

/-- Reduction `S_3 →+* S` modulo `ε_3`. -/
noncomputable def pi31 (k : Type*) [Field k] :
    MvPolynomial (Fin 5) (SecondOrderRing k) →+* MvPolynomial (Fin 5) k :=
  (pi21 k).comp (pi32 k)

lemma pi31_eq_map : pi31 k = MvPolynomial.map (secondToBase k) := by
  apply RingHom.ext
  intro p
  simp [pi31, pi21, pi32, MvPolynomial.map_map]
  rfl

lemma pi31_liftToSec (p : MvPolynomial (Fin 5) k) : pi31 k (liftToSec k p) = p := by
  rw [pi31_eq_map, liftToSec, MvPolynomial.map_map]
  have h : (secondToBase k).comp (AdjoinRoot.of ((Polynomial.X : Polynomial k) ^ 3)) =
      RingHom.id k := by
    ext c; exact secondToBase_of c
  rw [h, MvPolynomial.map_id]

lemma secondToDual_surjective : Function.Surjective (secondToDual k) := by
  intro a
  refine ⟨AdjoinRoot.of _ (dualToBase k a) + AdjoinRoot.of _ (dualCoeff1 k a) * eps3 k, ?_⟩
  rw [map_add, map_mul]
  simp only [secondToDual, eps3, AdjoinRoot.lift_of, AdjoinRoot.lift_root]
  exact (dual_decomp a).symm

lemma pi32_surjective : Function.Surjective (pi32 k) :=
  MvPolynomial.map_surjective (secondToDual k) secondToDual_surjective

/-- Decompose a lift `F ∈ S_3` whose image under `pi32 k` equals
`liftToDual k p₀ + C (eps2 k) * liftToDual k p₁` as
`liftToSec k p₀ + C (eps3 k) * liftToSec k p₁ + C (eps3 k ^ 2) * liftToSec k h`. -/
lemma lift_sec_decomp (F : MvPolynomial (Fin 5) (SecondOrderRing k))
    (p₀ p₁ : MvPolynomial (Fin 5) k)
    (hF : pi32 k F = liftToDual k p₀ + C (eps2 k) * liftToDual k p₁) :
    ∃ h : MvPolynomial (Fin 5) k,
      F = liftToSec k p₀ + C (eps3 k) * liftToSec k p₁ + C (eps3 k ^ 2) * liftToSec k h := by
  let h : MvPolynomial (Fin 5) k := ∑ d ∈ F.support, monomial d (secCoeff2 k (coeff d F))
  have hh : ∀ d, coeff d h = secCoeff2 k (coeff d F) := by
    intro d
    change coeff d (∑ e ∈ F.support, monomial e (secCoeff2 k (coeff e F))) = _
    rw [coeff_sum]
    by_cases hd : d ∈ F.support
    · rw [Finset.sum_eq_single d]
      · simp
      · intro e _ hed; rw [coeff_monomial, if_neg hed]
      · intro h'; exact (h' hd).elim
    · rw [notMem_support_iff.mp hd, map_zero]
      apply Finset.sum_eq_zero
      intro e he
      rw [coeff_monomial, if_neg (fun h' => hd (by rwa [← h']))]
  refine ⟨h, ?_⟩
  ext d
  have hd := congr_arg (coeff d) hF
  simp only [pi32, coeff_map, coeff_add, coeff_C_mul, liftToDual] at hd
  have h0 : secondToBase k (coeff d F) = coeff d p₀ := by
    have := congr_arg (dualToBase k) hd
    simp only [map_add, map_mul, dualToBase_of, dualToBase_eps2, zero_mul, add_zero] at this
    exact this
  have h1 : secCoeff1 k (coeff d F) = coeff d p₁ := by
    have hsd : secondToDual k (coeff d F) =
        AdjoinRoot.of _ (secondToBase k (coeff d F)) +
        AdjoinRoot.of _ (secCoeff1 k (coeff d F)) * eps2 k := by
      conv_lhs => rw [sec_decomp (coeff d F)]
      simp only [map_add, map_mul, map_pow, secondToDual, eps3, AdjoinRoot.lift_of,
        AdjoinRoot.lift_root]
      change _ + _ * eps2 k + _ * (eps2 k ^ 2) = _
      rw [eps2_sq, mul_zero, add_zero]
    rw [hsd] at hd
    have hc := congr_arg (dualCoeff1 k) hd
    have hsm1 : AdjoinRoot.of ((Polynomial.X : Polynomial k) ^ 2) (secCoeff1 k (coeff d F)) * eps2 k =
        (secCoeff1 k (coeff d F)) • eps2 k := by rw [Algebra.smul_def]; rfl
    have hsm2 : eps2 k * AdjoinRoot.of ((Polynomial.X : Polynomial k) ^ 2) (coeff d p₁) =
        (coeff d p₁) • eps2 k := by rw [mul_comm, Algebra.smul_def]; rfl
    simp only [map_add, dualCoeff1_of, zero_add, hsm1, hsm2, map_smul, dualCoeff1_eps2,
      smul_eq_mul, mul_one] at hc
    exact hc
  rw [coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, liftToSec, coeff_map, coeff_map, coeff_map,
    hh d, ← h0, ← h1, mul_comm (eps3 k), mul_comm (eps3 k ^ 2)]
  exact sec_decomp (coeff d F)

/-- Key flatness consequence over `A_3 = k[ε]/(ε^3)`: if `S_3 ⧸ J₂` is flat over `A_3`
and `J₂` reduces modulo `ε^2` to `J_1`, then `ε_3^2 * liftToSec p ∈ J₂ → p ∈ I_C`. -/
lemma flat_secondOrder_kill_eps2
    (J₂ : Ideal (MvPolynomial (Fin 5) (SecondOrderRing k)))
    (hmap : Ideal.map (pi32 k) J₂ = obstructedFirstOrderIdeal k)
    (hflat : Module.Flat (SecondOrderRing k) (MvPolynomial (Fin 5) (SecondOrderRing k) ⧸ J₂))
    {p : MvPolynomial (Fin 5) k}
    (hp : C (eps3 k ^ 2) * liftToSec k p ∈ J₂) :
    p ∈ fourLinesIdeal k := by
  let _ : Algebra (SecondOrderRing k) k := (secondToBase k).toAlgebra
  let _ : Module (SecondOrderRing k) k := Algebra.toModule
  let ι : k →ₗ[SecondOrderRing k] SecondOrderRing k :=
    { toFun := fun c => AdjoinRoot.of _ c * eps3 k ^ 2
      map_add' := fun a b => by rw [map_add, add_mul]
      map_smul' := fun r c => by
        change AdjoinRoot.of _ (secondToBase k r * c) * eps3 k ^ 2 =
          r * (AdjoinRoot.of _ c * eps3 k ^ 2)
        conv_rhs => rw [sec_decomp r]
        rw [map_mul]
        have h3 : eps3 k * eps3 k ^ 2 = 0 := by rw [← pow_succ', eps3_cube]
        have h4 : eps3 k ^ 2 * eps3 k ^ 2 = 0 := by
          calc eps3 k ^ 2 * eps3 k ^ 2 = eps3 k ^ 3 * eps3 k := by ring
            _ = 0 := by rw [eps3_cube, zero_mul]
        calc AdjoinRoot.of _ (secondToBase k r) * AdjoinRoot.of _ c * eps3 k ^ 2
            = AdjoinRoot.of _ (secondToBase k r) * (AdjoinRoot.of _ c * eps3 k ^ 2) +
              AdjoinRoot.of _ (secCoeff1 k r) * AdjoinRoot.of _ c * (eps3 k * eps3 k ^ 2) +
              AdjoinRoot.of _ (secCoeff2 k r) * AdjoinRoot.of _ c * (eps3 k ^ 2 * eps3 k ^ 2) := by
                rw [h3, h4]; ring
          _ = _ := by ring }
  have hι_inj : Function.Injective ι := by
    intro a b hab
    have h := congr_arg (secCoeff2 k) hab
    simpa [ι, secCoeff2_of_mul_eps3_sq] using h
  set M := MvPolynomial (Fin 5) (SecondOrderRing k) ⧸ J₂
  have hlt_inj : Function.Injective (LinearMap.lTensor M ι) :=
    Module.Flat.lTensor_preserves_injective_linearMap ι hι_inj
  have hzero_img :
      LinearMap.lTensor M ι
        (Ideal.Quotient.mk J₂ (liftToSec k p) ⊗ₜ[SecondOrderRing k] (1 : k)) = 0 := by
    simp only [LinearMap.lTensor_tmul, ι, LinearMap.coe_mk, AddHom.coe_mk, map_one, one_mul]
    have htm1 : Ideal.Quotient.mk J₂ (liftToSec k p) ⊗ₜ[SecondOrderRing k]
        (eps3 k ^ 2 : SecondOrderRing k) =
        (eps3 k ^ 2) • (Ideal.Quotient.mk J₂ (liftToSec k p) ⊗ₜ[SecondOrderRing k]
          (1 : SecondOrderRing k)) := by
      have h := (TensorProduct.mk (SecondOrderRing k) M (SecondOrderRing k)
        (Ideal.Quotient.mk J₂ (liftToSec k p))).map_smul (eps3 k ^ 2) (1 : SecondOrderRing k)
      simpa [TensorProduct.mk_apply, smul_eq_mul, mul_one] using h
    rw [htm1, TensorProduct.smul_tmul']
    have hmk0 : (eps3 k ^ 2) • Ideal.Quotient.mk J₂ (liftToSec k p) = 0 := by
      have h1 : (eps3 k ^ 2) • Ideal.Quotient.mk J₂ (liftToSec k p) =
          Ideal.Quotient.mk J₂ (C (eps3 k ^ 2) * liftToSec k p) := by
        rw [← smul_eq_C_mul]
        rfl
      rw [h1]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hp
    rw [hmk0, TensorProduct.zero_tmul]
  have htmul0 : Ideal.Quotient.mk J₂ (liftToSec k p) ⊗ₜ[SecondOrderRing k] (1 : k) = 0 :=
    hlt_inj (hzero_img.trans (map_zero _).symm)
  let _ : Algebra (SecondOrderRing k) (FourLinesRing k) :=
    ((algebraMap k (FourLinesRing k)).comp (secondToBase k)).toAlgebra
  let _ : Module (SecondOrderRing k) (FourLinesRing k) := Algebra.toModule
  have hJ₂_ker : ∀ Q ∈ J₂, Ideal.Quotient.mk (fourLinesIdeal k) (pi31 k Q) = 0 := by
    intro Q hQ
    rw [Ideal.Quotient.eq_zero_iff_mem, pi31, RingHom.comp_apply]
    have h1 : pi32 k Q ∈ obstructedFirstOrderIdeal k := by
      rw [← hmap]
      exact Ideal.mem_map_of_mem (pi32 k) hQ
    rw [← map_pi21_obstructed k]
    exact Ideal.mem_map_of_mem (pi21 k) h1
  let redM : M →ₗ[SecondOrderRing k] FourLinesRing k :=
    Submodule.liftQ (J₂.restrictScalars (SecondOrderRing k))
      { toFun := fun Q => Ideal.Quotient.mk (fourLinesIdeal k) (pi31 k Q)
        map_add' := fun Q₁ Q₂ => by simp
        map_smul' := fun r Q => by
          simp only [RingHom.id_apply]
          have h1 : r • Q = C r * Q := by ext d; simp [coeff_C_mul]
          rw [h1, map_mul, map_mul, pi31_eq_map, MvPolynomial.map_C]
          rfl }
      (fun Q hQ => hJ₂_ker Q hQ)
  let evalTensor : TensorProduct (SecondOrderRing k) M k →ₗ[SecondOrderRing k] FourLinesRing k :=
    TensorProduct.lift
      { toFun := fun m =>
          { toFun := fun c => algebraMap k (FourLinesRing k) c * redM m
            map_add' := fun a b => by rw [map_add, add_mul]
            map_smul' := fun r c => by
              change algebraMap k (FourLinesRing k) (secondToBase k r * c) * redM m =
                algebraMap k (FourLinesRing k) (secondToBase k r) *
                  (algebraMap k (FourLinesRing k) c * redM m)
              rw [map_mul, mul_assoc] }
        map_add' := fun m₁ m₂ => by ext c; simp [mul_add]
        map_smul' := fun r m => by
          ext c
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply]
          rw [redM.map_smul]
          change algebraMap k (FourLinesRing k) c *
              (algebraMap k (FourLinesRing k) (secondToBase k r) * redM m) =
            algebraMap k (FourLinesRing k) (secondToBase k r) *
              (algebraMap k (FourLinesRing k) c * redM m)
          exact mul_left_comm _ _ _ }
  have hfinal := congr_arg evalTensor htmul0
  simp only [map_zero, evalTensor, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
    map_one, one_mul, redM] at hfinal
  change Ideal.Quotient.mk (fourLinesIdeal k) (pi31 k (liftToSec k p)) = 0 at hfinal
  rw [pi31_liftToSec] at hfinal
  exact Ideal.Quotient.eq_zero_iff_mem.mp hfinal

private lemma ring_id_syz1 {R : Type*} [CommRing R] (Y0 Y1 Y3 Y4 E E2 H01 H03 : R) :
    Y3 * (Y0 * Y1 + E * (Y0 * Y4) + E2 * H01) - Y1 * (Y0 * Y3 + E2 * H03) -
      E * Y4 * (Y0 * Y3 + E2 * H03) =
    E2 * (Y3 * H01 - Y1 * H03) - (E * E2) * (Y4 * H03) := by ring

private lemma ring_id_syz2 {R : Type*} [CommRing R] (Y0 Y1 Y2 Y4 E E2 H01 H02 H12 : R) :
    Y2 * (Y0 * Y1 + E * (Y0 * Y4) + E2 * H01) -
      Y1 * (Y0 * Y2 + E * (Y2 * Y4) + E2 * H02) -
      E * Y4 * (Y0 * Y2 + E * (Y2 * Y4) + E2 * H02) +
      E * Y4 * (Y1 * Y2 + E * (Y1 * Y4) + E2 * H12) =
    E2 * (Y2 * H01 - Y1 * H02) + (E * E) * (- Y2 * Y4 ^ 2 + Y1 * Y4 ^ 2) +
      (E * E2) * (Y4 * H12 - Y4 * H02) := by ring

private lemma ring_id_syz2_fin {R : Type*} [CommRing R] (Y1 Y2 Y4 H01 H02 : R) :
    (Y2 * H01 - Y1 * H02) + (- Y2 * Y4 ^ 2 + Y1 * Y4 ^ 2) =
    Y2 * H01 - Y1 * H02 - Y2 * Y4 ^ 2 + Y1 * Y4 ^ 2 := by ring

/-- Conjunct 9: NO flat second-order lift `J₂` of `obstructedFirstOrderIdeal k` exists over `A_3`. -/
theorem no_flat_secondOrder_lift (k : Type*) [Field k] :
    ¬ ∃ J₂ : Ideal (MvPolynomial (Fin 5) (SecondOrderRing k)),
      Ideal.map (pi32 k) J₂ = obstructedFirstOrderIdeal k ∧
      Module.Flat (SecondOrderRing k) (MvPolynomial (Fin 5) (SecondOrderRing k) ⧸ J₂) := by
  rintro ⟨J₂, hmap, hflat⟩
  have hmem_map : ∀ q ∈ obstructedFirstOrderIdeal k, ∃ F ∈ J₂, pi32 k F = q := by
    intro q hq
    rw [← hmap, Ideal.mem_map_iff_of_surjective (pi32 k) pi32_surjective] at hq
    exact hq
  rcases hmem_map (X 0 * X 1 + C (eps2 k) * (X 0 * X 4))
    (Ideal.subset_span (by simp [eps2])) with ⟨F01, hF01_mem, hF01_pi⟩
  rcases hmem_map (X 0 * X 2 + C (eps2 k) * (X 2 * X 4))
    (Ideal.subset_span (by simp [eps2])) with ⟨F02, hF02_mem, hF02_pi⟩
  rcases hmem_map (X 1 * X 2 + C (eps2 k) * (X 1 * X 4))
    (Ideal.subset_span (by simp [eps2])) with ⟨F12, hF12_mem, hF12_pi⟩
  rcases hmem_map (X 0 * X 3)
    (Ideal.subset_span (by simp)) with ⟨F03, hF03_mem, hF03_pi⟩
  rcases lift_sec_decomp F01 (X 0 * X 1) (X 0 * X 4) (by simpa [liftToDual] using hF01_pi) with
    ⟨h01, hF01_eq⟩
  rcases lift_sec_decomp F02 (X 0 * X 2) (X 2 * X 4) (by simpa [liftToDual] using hF02_pi) with
    ⟨h02, hF02_eq⟩
  rcases lift_sec_decomp F12 (X 1 * X 2) (X 1 * X 4) (by simpa [liftToDual] using hF12_pi) with
    ⟨h12, hF12_eq⟩
  rcases lift_sec_decomp F03 (X 0 * X 3) 0 (by simpa [liftToDual] using hF03_pi) with
    ⟨h03, hF03_eq⟩
  have heps3 : (C (eps3 k) : MvPolynomial (Fin 5) (SecondOrderRing k)) * C (eps3 k ^ 2) = 0 := by
    rw [← map_mul, ← pow_succ', eps3_cube, map_zero]
  have hsyz1_mem : X (3 : Fin 5) * F01 - X 1 * F03 - C (eps3 k) * X 4 * F03 ∈ J₂ :=
    Ideal.sub_mem _ (Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hF01_mem)
      (Ideal.mul_mem_left _ _ hF03_mem)) (Ideal.mul_mem_left _ _ hF03_mem)
  have hsyz1_eq : X (3 : Fin 5) * F01 - X 1 * F03 - C (eps3 k) * X 4 * F03 =
      C (eps3 k ^ 2) * liftToSec k (X 3 * h01 - X 1 * h03) := by
    rw [hF01_eq, hF03_eq]
    simp only [map_sub, map_mul, liftToSec, MvPolynomial.map_X, map_zero, mul_zero, add_zero]
    set E : MvPolynomial (Fin 5) (SecondOrderRing k) := C (eps3 k)
    set E2 : MvPolynomial (Fin 5) (SecondOrderRing k) := C (eps3 k ^ 2)
    set H01 := MvPolynomial.map (AdjoinRoot.of ((Polynomial.X : Polynomial k) ^ 3)) h01
    set H03 := MvPolynomial.map (AdjoinRoot.of ((Polynomial.X : Polynomial k) ^ 3)) h03
    set Y0 : MvPolynomial (Fin 5) (SecondOrderRing k) := X 0
    set Y1 : MvPolynomial (Fin 5) (SecondOrderRing k) := X 1
    set Y3 : MvPolynomial (Fin 5) (SecondOrderRing k) := X 3
    set Y4 : MvPolynomial (Fin 5) (SecondOrderRing k) := X 4
    rw [ring_id_syz1, heps3, zero_mul, sub_zero]
  have hobs1 : X (3 : Fin 5) * h01 - X 1 * h03 ∈ fourLinesIdeal k :=
    flat_secondOrder_kill_eps2 J₂ hmap hflat (hsyz1_eq ▸ hsyz1_mem)
  have hsyz2_mem : X (2 : Fin 5) * F01 - X 1 * F02 - C (eps3 k) * X 4 * F02 +
      C (eps3 k) * X 4 * F12 ∈ J₂ :=
    Ideal.add_mem _ (Ideal.sub_mem _ (Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hF01_mem)
      (Ideal.mul_mem_left _ _ hF02_mem)) (Ideal.mul_mem_left _ _ hF02_mem))
      (Ideal.mul_mem_left _ _ hF12_mem)
  have hsyz2_eq : X (2 : Fin 5) * F01 - X 1 * F02 - C (eps3 k) * X 4 * F02 +
      C (eps3 k) * X 4 * F12 =
      C (eps3 k ^ 2) * liftToSec k (X 2 * h01 - X 1 * h02 - X 2 * X 4 ^ 2 + X 1 * X 4 ^ 2) := by
    rw [hF01_eq, hF02_eq, hF12_eq]
    simp only [map_add, map_sub, map_mul, map_pow, liftToSec, MvPolynomial.map_X]
    set E : MvPolynomial (Fin 5) (SecondOrderRing k) := C (eps3 k)
    have hcube : E * E ^ 2 = 0 := by
      rw [← pow_succ', ← map_pow, eps3_cube, map_zero]
    have hsq : E * E = E ^ 2 := (sq E).symm
    set H01 := MvPolynomial.map (AdjoinRoot.of ((Polynomial.X : Polynomial k) ^ 3)) h01
    set H02 := MvPolynomial.map (AdjoinRoot.of ((Polynomial.X : Polynomial k) ^ 3)) h02
    set H12 := MvPolynomial.map (AdjoinRoot.of ((Polynomial.X : Polynomial k) ^ 3)) h12
    set Y0 : MvPolynomial (Fin 5) (SecondOrderRing k) := X 0
    set Y1 : MvPolynomial (Fin 5) (SecondOrderRing k) := X 1
    set Y2 : MvPolynomial (Fin 5) (SecondOrderRing k) := X 2
    set Y4 : MvPolynomial (Fin 5) (SecondOrderRing k) := X 4
    rw [ring_id_syz2, hcube, zero_mul, add_zero, hsq, ← mul_add]
    exact congr_arg (E ^ 2 * ·) (ring_id_syz2_fin Y1 Y2 Y4 H01 H02)
  have hobs2 : X (2 : Fin 5) * h01 - X 1 * h02 - X 2 * X 4 ^ 2 + X 1 * X 4 ^ 2 ∈ fourLinesIdeal k :=
    flat_secondOrder_kill_eps2 J₂ hmap hflat (hsyz2_eq ▸ hsyz2_mem)
  have hnb3 : ¬ isBad (Finsupp.single (4 : Fin 5) 2 + Finsupp.single 3 1) := by
    rintro ⟨a, b, hab, ha, hb⟩
    have h1 : a = 3 := by
      by_contra h
      have h' : (3 : Fin 5) ≠ a.castSucc := fun heq => h (Fin.castSucc_inj.mp heq.symm)
      simp [four_ne_castSucc a, h'] at ha
    have h2 : b = 3 := by
      by_contra h
      have h' : (3 : Fin 5) ≠ b.castSucc := fun heq => h (Fin.castSucc_inj.mp heq.symm)
      simp [four_ne_castSucc b, h'] at hb
    exact (ne_of_lt hab) (h1.trans h2.symm)
  have hc0 : coeff (Finsupp.single (4 : Fin 5) 2) h01 = 0 := by
    have h0 := (mem_fourLinesIdeal_iff.mp hobs1) _ hnb3
    rw [coeff_sub, X, coeff_monomial_mul', if_pos le_add_self, add_tsub_cancel_right, one_mul] at h0
    have h1 : coeff (Finsupp.single (4 : Fin 5) 2 + Finsupp.single 3 1) (X 1 * h03) = 0 := by
      rw [X, coeff_monomial_mul', if_neg]
      intro hle; have := hle 1; simp at this
    rwa [h1, sub_zero] at h0
  have hnb2 : ¬ isBad (Finsupp.single (4 : Fin 5) 2 + Finsupp.single 2 1) := by
    rintro ⟨a, b, hab, ha, hb⟩
    have h1 : a = 2 := by
      by_contra h
      have h' : (2 : Fin 5) ≠ a.castSucc := fun heq => h (Fin.castSucc_inj.mp heq.symm)
      simp [four_ne_castSucc a, h'] at ha
    have h2 : b = 2 := by
      by_contra h
      have h' : (2 : Fin 5) ≠ b.castSucc := fun heq => h (Fin.castSucc_inj.mp heq.symm)
      simp [four_ne_castSucc b, h'] at hb
    exact (ne_of_lt hab) (h1.trans h2.symm)
  have hc1 : coeff (Finsupp.single (4 : Fin 5) 2) h01 - 1 = 0 := by
    have h0 := (mem_fourLinesIdeal_iff.mp hobs2) _ hnb2
    have hfirst : coeff (Finsupp.single (4 : Fin 5) 2 + Finsupp.single 2 1)
        (X (2 : Fin 5) * h01) = coeff (Finsupp.single (4 : Fin 5) 2) h01 := by
      rw [X, coeff_monomial_mul', if_pos le_add_self, add_tsub_cancel_right, one_mul]
    have h1 : coeff (Finsupp.single (4 : Fin 5) 2 + Finsupp.single 2 1) (X 1 * h02) = 0 := by
      rw [X, coeff_monomial_mul', if_neg]
      intro hle; have := hle 1; simp at this
    have h2 : coeff (Finsupp.single (4 : Fin 5) 2 + Finsupp.single 2 1)
        ((X (2 : Fin 5) : MvPolynomial (Fin 5) k) * X 4 ^ 2) = 1 := by
      have hm : (X (2 : Fin 5) : MvPolynomial (Fin 5) k) * X 4 ^ 2 =
          monomial (Finsupp.single 4 2 + Finsupp.single 2 1) 1 := by
        rw [X, X, monomial_pow, monomial_mul, one_pow, one_mul, Finsupp.smul_single, smul_eq_mul,
          mul_one, add_comm]
      rw [hm, coeff_monomial, if_pos rfl]
    have h3 : coeff (Finsupp.single (4 : Fin 5) 2 + Finsupp.single 2 1)
        ((X (1 : Fin 5) : MvPolynomial (Fin 5) k) * X 4 ^ 2) = 0 := by
      rw [X, coeff_monomial_mul', if_neg]
      intro hle; have := hle 1; simp at this
    rw [coeff_add, coeff_sub, coeff_sub, hfirst, h1, h2, h3, sub_zero, add_zero] at h0
    exact h0
  rw [hc0, zero_sub, neg_eq_zero] at hc1
  exact one_ne_zero hc1

end SecondOrderObstruction

end OMA.S_mo_167606

theorem OMA.solution : type_of% @OMA.S_mo_167606.main :=
  fun k _ =>
    ⟨OMA.S_mo_167606.isRadical_fourLinesIdeal k,
     OMA.S_mo_167606.finrank_gradedPart k,
     OMA.S_mo_167606.cover_sq_mem k,
     OMA.S_mo_167606.cech_global_sections k,
     OMA.S_mo_167606.algebraMap_locW_injective k,
     OMA.S_mo_167606.finrank_quotTangentSpace k,
     OMA.S_mo_167606.map_pi21_obstructed k,
     OMA.S_mo_167606.flat_firstOrder k,
     OMA.S_mo_167606.no_flat_secondOrder_lift k⟩
