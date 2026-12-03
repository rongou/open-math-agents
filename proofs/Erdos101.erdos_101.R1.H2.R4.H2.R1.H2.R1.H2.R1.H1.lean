import OMAReductions.R_Erdos101_erdos_101_R1_H2_R4_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Plane Bézout Bound for `Erdos101.erdos_101.R1.H2.R4.H2.R1.H2.R1.H2.R1.H1`

Proves that any finite set of common real zeros of an absolutely irreducible real bivariate
polynomial `G` of total degree at least `4` and a nonzero real bivariate polynomial `Q` of
total degree at most `3` has cardinality at most `3 * G.totalDegree`, via exact Koszul-syzygy
dimension counting on bounded-degree bivariate polynomials.
-/

namespace OMA.Erdos101Bezout

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

/-- Real polynomial `P` whose complexification is a unit is already a unit in `ℝ[X, Y]`. -/
private lemma isUnit_of_map_complex {P : MvPolynomial (Fin 2) ℝ}
    (hU : IsUnit (P.map (algebraMap ℝ ℂ))) : IsUnit P := by
  obtain ⟨u, hu⟩ := hU
  have hmul : P.map (algebraMap ℝ ℂ) * u.inv = 1 := by
    rw [← hu]
    exact u.val_inv
  have hP0 : P.map (algebraMap ℝ ℂ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hmul
    exact zero_ne_one hmul
  have hu0 : u.inv ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    exact zero_ne_one hmul
  have hdeg : (P.map (algebraMap ℝ ℂ)).totalDegree = 0 := by
    have h := MvPolynomial.totalDegree_mul_of_isDomain hP0 hu0
    rw [hmul, MvPolynomial.totalDegree_one] at h
    omega
  have hC : P.map (algebraMap ℝ ℂ) = MvPolynomial.C (MvPolynomial.coeff 0 (P.map (algebraMap ℝ ℂ))) :=
    (MvPolynomial.totalDegree_eq_zero_iff_eq_C).mp hdeg
  have hPeq : P = MvPolynomial.C (MvPolynomial.coeff 0 P) := by
    ext s
    by_cases hs : s = 0
    · subst hs; simp
    · have hc : MvPolynomial.coeff s (P.map (algebraMap ℝ ℂ)) = 0 := by
        rw [hC, MvPolynomial.coeff_C, if_neg (Ne.symm hs)]
      rw [MvPolynomial.coeff_map] at hc
      have h0 : MvPolynomial.coeff s P = 0 := by
        exact (map_eq_zero_iff (algebraMap ℝ ℂ) Complex.ofReal_injective).mp hc
      rw [h0, MvPolynomial.coeff_C, if_neg (Ne.symm hs)]
  have hc0 : MvPolynomial.coeff 0 P ≠ 0 := by
    intro h0
    apply hP0
    rw [hPeq, h0, map_zero, map_zero]
  rw [hPeq]
  exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C

/-- An absolutely irreducible real bivariate polynomial is prime in `ℝ[X, Y]`. -/
private lemma prime_of_irreducible_complex {G : MvPolynomial (Fin 2) ℝ}
    (hir : Irreducible (G.map (algebraMap ℝ ℂ))) : Prime G := by
  have hirR : Irreducible G := by
    refine ⟨fun hU => hir.not_isUnit (hU.map (MvPolynomial.map (algebraMap ℝ ℂ))), ?_⟩
    intro a b hab
    have hmap : G.map (algebraMap ℝ ℂ) = a.map (algebraMap ℝ ℂ) * b.map (algebraMap ℝ ℂ) := by
      rw [hab, map_mul]
    rcases hir.isUnit_or_isUnit hmap with ha | hb
    · exact Or.inl (isUnit_of_map_complex ha)
    · exact Or.inr (isUnit_of_map_complex hb)
  exact UniqueFactorizationMonoid.irreducible_iff_prime.mp hirR

/-- Submodule of bivariate real polynomials of total degree at most `m`. -/
private def degLe (m : ℕ) : Submodule ℝ (MvPolynomial (Fin 2) ℝ) where
  carrier := {p | p.totalDegree ≤ m}
  add_mem' ha hb := le_trans (MvPolynomial.totalDegree_add _ _) (max_le ha hb)
  zero_mem' := by simp
  smul_mem' c p hp := by
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simpa using hp)

/-- Index set of exponent pairs `(a, b)` with `a + b ≤ m`. -/
private def degIdx (m : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (m + 1)) ×ˢ (Finset.range (m + 1))).filter (fun ab => ab.1 + ab.2 ≤ m)

private lemma mem_degIdx {m : ℕ} {ab : ℕ × ℕ} : ab ∈ degIdx m ↔ ab.1 + ab.2 ≤ m := by
  simp only [degIdx, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨⟨by omega, by omega⟩, h⟩

private lemma two_mul_card_degIdx (m : ℕ) : 2 * (degIdx m).card = (m + 1) * (m + 2) := by
  induction m with
  | zero =>
    have h0 : degIdx 0 = {(0, 0)} := by
      ext ⟨a, b⟩
      simp only [mem_degIdx, Finset.mem_singleton, Prod.mk.injEq]
      omega
    rw [h0]
    simp
  | succ m ih =>
    let diag : Finset (ℕ × ℕ) := (Finset.range (m + 2)).image (fun a => (a, m + 1 - a))
    have hsplit : degIdx (m + 1) = degIdx m ∪ diag := by
      ext ⟨a, b⟩
      simp only [mem_degIdx, Finset.mem_union, diag, Finset.mem_image, Finset.mem_range]
      constructor
      · intro h
        by_cases hle : a + b ≤ m
        · exact Or.inl hle
        · right
          exact ⟨a, by omega, Prod.ext rfl (by omega)⟩
      · rintro (h | ⟨k, hk, hpair⟩)
        · omega
        · have ha : k = a := congrArg Prod.fst hpair
          have hb : m + 1 - k = b := congrArg Prod.snd hpair
          omega
    have hdisj : Disjoint (degIdx m) diag := by
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ hm hd
      rw [mem_degIdx] at hm
      simp only [diag, Finset.mem_image, Finset.mem_range] at hd
      rcases hd with ⟨k, hk, hpair⟩
      have ha : k = a := congrArg Prod.fst hpair
      have hb : m + 1 - k = b := congrArg Prod.snd hpair
      omega
    have hdiag : diag.card = m + 2 := by
      rw [Finset.card_image_of_injOn]
      · exact Finset.card_range (m + 2)
      · intro x _ y _ hxy
        exact congrArg Prod.fst hxy
    rw [hsplit, Finset.card_union_of_disjoint hdisj, hdiag]
    nlinarith

/-- Convert an exponent pair `(a, b)` to a `Fin 2 →₀ ℕ` multi-index. -/
private noncomputable def exp2 (ab : ℕ × ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 ab.1 + Finsupp.single 1 ab.2

private lemma exp2_apply_zero (ab : ℕ × ℕ) : exp2 ab 0 = ab.1 := by
  simp [exp2]

private lemma exp2_apply_one (ab : ℕ × ℕ) : exp2 ab 1 = ab.2 := by
  simp [exp2]

private lemma exp2_injective : Function.Injective exp2 := by
  intro a b hab
  ext
  · simpa [exp2_apply_zero] using congrArg (fun f : Fin 2 →₀ ℕ => f 0) hab
  · simpa [exp2_apply_one] using congrArg (fun f : Fin 2 →₀ ℕ => f 1) hab

private lemma exp2_eta (s : Fin 2 →₀ ℕ) : exp2 (s 0, s 1) = s := by
  ext i
  fin_cases i
  · exact exp2_apply_zero (s 0, s 1)
  · exact exp2_apply_one (s 0, s 1)

private lemma sum_finsupp_fin2 (s : Fin 2 →₀ ℕ) : s.sum (fun _ n => n) = s 0 + s 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

private lemma coeff_eq_zero_of_deg_gt {m : ℕ} {p : MvPolynomial (Fin 2) ℝ}
    (hp : p.totalDegree ≤ m) {s : Fin 2 →₀ ℕ} (hs : m < s 0 + s 1) :
    MvPolynomial.coeff s p = 0 := by
  by_contra hne
  have hmem : s ∈ p.support := MvPolynomial.mem_support_iff.mpr hne
  have hle : s.sum (fun _ n => n) ≤ p.totalDegree := MvPolynomial.le_totalDegree hmem
  rw [sum_finsupp_fin2] at hle
  omega

private lemma totalDegree_monomial_exp2_le (ab : ℕ × ℕ) (c : ℝ) :
    (MvPolynomial.monomial (exp2 ab) c).totalDegree ≤ ab.1 + ab.2 := by
  refine le_trans (MvPolynomial.totalDegree_monomial_le (exp2 ab) c) ?_
  change (exp2 ab).sum (fun _ n => n) ≤ ab.1 + ab.2
  rw [sum_finsupp_fin2, exp2_apply_zero, exp2_apply_one]

/-- Explicit linear equivalence between `degLe m` and `degIdx m → ℝ`. -/
private noncomputable def degLeEquiv (m : ℕ) : degLe m ≃ₗ[ℝ] (degIdx m → ℝ) where
  toFun p x := MvPolynomial.coeff (exp2 x.1) p.1
  map_add' p q := by ext x; simp
  map_smul' c p := by ext x; simp
  invFun f := ⟨∑ x : degIdx m, MvPolynomial.monomial (exp2 x.1) (f x), by
    change (∑ x : degIdx m, MvPolynomial.monomial (exp2 x.1) (f x)).totalDegree ≤ m
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
    rw [Finset.sup_le_iff]
    intro x _
    exact le_trans (totalDegree_monomial_exp2_le x.1 (f x)) (mem_degIdx.mp x.2)⟩
  left_inv p := by
    apply Subtype.ext
    ext s
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    by_cases hmem : (s 0, s 1) ∈ degIdx m
    · rw [Finset.sum_eq_single ⟨(s 0, s 1), hmem⟩]
      · simp [exp2_eta]
      · intro x _ hne
        rw [if_neg]
        intro heq
        apply hne
        apply Subtype.ext
        exact exp2_injective (heq.trans (exp2_eta s).symm)
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · have hgt : m < s 0 + s 1 := by
        rw [mem_degIdx] at hmem
        omega
      rw [coeff_eq_zero_of_deg_gt p.2 hgt]
      apply Finset.sum_eq_zero
      intro x _
      rw [if_neg]
      intro heq
      have h1 : x.1 = (s 0, s 1) := exp2_injective (heq.trans (exp2_eta s).symm)
      exact hmem (h1 ▸ x.2)
  right_inv f := by
    ext x
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hne
      rw [if_neg]
      intro heq
      exact hne (Subtype.ext (exp2_injective heq))
    · intro hnot; exact absurd (Finset.mem_univ _) hnot

private lemma finiteDimensional_degLe (m : ℕ) : FiniteDimensional ℝ (degLe m) :=
  (degLeEquiv m).symm.finiteDimensional

private lemma two_mul_finrank_degLe (m : ℕ) :
    2 * Module.finrank ℝ (degLe m) = (m + 1) * (m + 2) := by
  rw [(degLeEquiv m).finrank_eq, Module.finrank_pi, Fintype.card_coe]
  exact two_mul_card_degIdx m

/-- Separation linear factor vanishing at `q` and nonzero at `p` (for `p ≠ q`). -/
private noncomputable def sepFactor (p q : ℝ²) : MvPolynomial (Fin 2) ℝ :=
  if q 0 ≠ p 0 then MvPolynomial.X 0 - MvPolynomial.C (q 0)
  else MvPolynomial.X 1 - MvPolynomial.C (q 1)

private lemma totalDegree_sepFactor_le (p q : ℝ²) : (sepFactor p q).totalDegree ≤ 1 := by
  unfold sepFactor
  split_ifs
  · refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
    · simp [MvPolynomial.totalDegree_X]
    · simp
  · refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
    · simp [MvPolynomial.totalDegree_X]
    · simp

private lemma eval_sepFactor_right (p q : ℝ²) :
    MvPolynomial.eval (fun i => q i) (sepFactor p q) = 0 := by
  unfold sepFactor
  split_ifs <;> simp

private lemma eval_sepFactor_left_ne_zero {p q : ℝ²} (hne : p ≠ q) :
    MvPolynomial.eval (fun i => p i) (sepFactor p q) ≠ 0 := by
  unfold sepFactor
  split_ifs with h0
  · simp [sub_eq_zero, Ne.symm h0]
  · push Not at h0
    have h1 : p 1 ≠ q 1 := by
      intro heq
      apply hne
      ext i
      fin_cases i
      · exact h0.symm
      · exact heq
    simp [sub_eq_zero, h1]

/-- Lagrange basis polynomial at `p ∈ V`: nonzero at `p`, zero at every other point of `V`,
    of total degree at most `V.card`. -/
private noncomputable def lagrangePoly (V : Finset ℝ²) (p : ℝ²) : MvPolynomial (Fin 2) ℝ :=
  ∏ q ∈ V.erase p, sepFactor p q

private lemma totalDegree_lagrangePoly_le (V : Finset ℝ²) (p : ℝ²) :
    (lagrangePoly V p).totalDegree ≤ V.card := by
  unfold lagrangePoly
  refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
  calc ∑ q ∈ V.erase p, (sepFactor p q).totalDegree
      ≤ ∑ _q ∈ V.erase p, 1 := Finset.sum_le_sum (fun q _ => totalDegree_sepFactor_le p q)
    _ = (V.erase p).card := by simp
    _ ≤ V.card := Finset.card_erase_le

private lemma eval_lagrangePoly_self_ne_zero (V : Finset ℝ²) (p : ℝ²) :
    MvPolynomial.eval (fun i => p i) (lagrangePoly V p) ≠ 0 := by
  unfold lagrangePoly
  rw [map_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro q hq
  exact eval_sepFactor_left_ne_zero (Finset.ne_of_mem_erase hq).symm

private lemma eval_lagrangePoly_other (V : Finset ℝ²) {p q : ℝ²} (hq : q ∈ V) (hne : q ≠ p) :
    MvPolynomial.eval (fun i => q i) (lagrangePoly V p) = 0 := by
  unfold lagrangePoly
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hq⟩) (eval_sepFactor_right p q)

/-- Evaluation map from `degLe N` to functions on `V`. -/
private noncomputable def evalMap (N : ℕ) (V : Finset ℝ²) : degLe N →ₗ[ℝ] (V → ℝ) where
  toFun P p := MvPolynomial.eval (fun i => p.1 i) P.1
  map_add' P Q := by ext p; simp
  map_smul' c P := by ext p; simp [Algebra.smul_def, MvPolynomial.algebraMap_eq]

private lemma evalMap_surjective (V : Finset ℝ²) {N : ℕ} (hVN : V.card ≤ N) :
    Function.Surjective (evalMap N V) := by
  intro f
  let F : MvPolynomial (Fin 2) ℝ :=
    ∑ p ∈ V.attach,
      MvPolynomial.C (f p / MvPolynomial.eval (fun i => p.1 i) (lagrangePoly V p.1)) *
        lagrangePoly V p.1
  have hFdeg : F.totalDegree ≤ N := by
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
    rw [Finset.sup_le_iff]
    intro p _
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact le_trans (totalDegree_lagrangePoly_le V p.1) hVN
  refine ⟨⟨F, hFdeg⟩, ?_⟩
  ext q
  simp only [evalMap, LinearMap.coe_mk, AddHom.coe_mk, F, map_sum, map_mul, MvPolynomial.eval_C]
  rw [Finset.sum_eq_single q]
  · have hne := eval_lagrangePoly_self_ne_zero V q.1
    exact div_mul_cancel₀ (f q) hne
  · intro p _ hpq
    have hne : q.1 ≠ p.1 := fun h => hpq (Subtype.ext h.symm)
    rw [eval_lagrangePoly_other V q.2 hne, mul_zero]
  · intro hnot; exact absurd (Finset.mem_attach V q) hnot

/-- Exact Koszul-syzygy dimension identity in `2 * finrank` form. -/
private lemma bezout_card_le {G Q : MvPolynomial (Fin 2) ℝ}
    (hGp : Prime G) (hG0 : G ≠ 0) (hndvd : ¬ G ∣ Q)
    (V : Finset ℝ²)
    (hVG : ∀ p ∈ V, MvPolynomial.eval (fun i => p i) G = 0)
    (hVQ : ∀ p ∈ V, MvPolynomial.eval (fun i => p i) Q = 0) :
    V.card ≤ G.totalDegree * Q.totalDegree := by
  set d := G.totalDegree with hd
  set e := Q.totalDegree with he
  set N := d + e + V.card with hN
  have : FiniteDimensional ℝ (degLe N) := finiteDimensional_degLe N
  have : FiniteDimensional ℝ (degLe (N - d)) := finiteDimensional_degLe (N - d)
  have : FiniteDimensional ℝ (degLe (N - e)) := finiteDimensional_degLe (N - e)
  have : FiniteDimensional ℝ (degLe (N - d - e)) := finiteDimensional_degLe (N - d - e)
  -- The ideal linear map Φ : degLe (N - d) × degLe (N - e) → degLe N, (A, B) ↦ A * G + B * Q.
  let Φ : degLe (N - d) × degLe (N - e) →ₗ[ℝ] degLe N :=
    { toFun := fun AB => ⟨AB.1.1 * G + AB.2.1 * Q, by
        change (AB.1.1 * G + AB.2.1 * Q).totalDegree ≤ N
        refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
        · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
          have h1 : AB.1.1.totalDegree ≤ N - d := AB.1.2
          omega
        · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
          have h2 : AB.2.1.totalDegree ≤ N - e := AB.2.2
          omega⟩
      map_add' := fun x y => by apply Subtype.ext; dsimp; ring
      map_smul' := fun c x => by
        apply Subtype.ext
        dsimp
        simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq]
        ring }
  -- The syzygy parameterization ψ : degLe (N - d - e) → ker Φ, C ↦ (-C * Q, C * G).
  let ψ : degLe (N - d - e) →ₗ[ℝ] LinearMap.ker Φ :=
    { toFun := fun C =>
        ⟨(⟨-(C.1 * Q), by
            change (-(C.1 * Q)).totalDegree ≤ N - d
            rw [MvPolynomial.totalDegree_neg]
            refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
            have hC : C.1.totalDegree ≤ N - d - e := C.2
            omega⟩,
          ⟨C.1 * G, by
            change (C.1 * G).totalDegree ≤ N - e
            refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
            have hC : C.1.totalDegree ≤ N - d - e := C.2
            omega⟩), by
          rw [LinearMap.mem_ker]
          apply Subtype.ext
          change -(C.1 * Q) * G + (C.1 * G) * Q = 0
          ring⟩
      map_add' := fun C₁ C₂ => by
        apply Subtype.ext
        apply Prod.ext <;> apply Subtype.ext <;> dsimp <;> ring
      map_smul' := fun c C => by
        apply Subtype.ext
        apply Prod.ext <;> apply Subtype.ext <;> dsimp <;>
          simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq] <;> ring }
  have hψ_inj : Function.Injective ψ := by
    intro C₁ C₂ hEq
    have h2 : C₁.1 * G = C₂.1 * G := by
      have := congrArg (fun z : LinearMap.ker Φ => z.1.2.1) hEq
      simpa [ψ] using this
    apply Subtype.ext
    exact mul_right_cancel₀ hG0 h2
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨⟨⟨A, hA⟩, ⟨B, hB⟩⟩, hker⟩
    have hzero : A * G + B * Q = 0 := by
      have := congrArg Subtype.val hker
      simpa [Φ] using this
    have hdvdBQ : G ∣ B * Q := ⟨-A, by linear_combination hzero⟩
    have hdvdB : G ∣ B := (hGp.dvd_or_dvd hdvdBQ).resolve_right hndvd
    obtain ⟨C, hBC⟩ := hdvdB
    have hBC' : B = C * G := by rw [hBC, mul_comm]
    have hACQ : A = -(C * Q) := by
      have hmul0 : (A + C * Q) * G = 0 := by linear_combination hzero - hBC' * Q
      have hsum0 : A + C * Q = 0 := (mul_eq_zero.mp hmul0).resolve_right hG0
      linear_combination hsum0
    have hCdeg : C.totalDegree ≤ N - d - e := by
      by_cases hC0 : C = 0
      · simp [hC0]
      · have hCG := MvPolynomial.totalDegree_mul_of_isDomain hC0 hG0
        rw [← hBC'] at hCG
        change B.totalDegree ≤ N - e at hB
        omega
    refine ⟨⟨C, hCdeg⟩, ?_⟩
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext
    · simpa [ψ] using hACQ.symm
    · simpa [ψ] using hBC'.symm
  have hker_dim : Module.finrank ℝ (LinearMap.ker Φ) = Module.finrank ℝ (degLe (N - d - e)) :=
    (LinearEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩).symm.finrank_eq
  have hΦ_rn : Module.finrank ℝ (LinearMap.range Φ) + Module.finrank ℝ (degLe (N - d - e)) =
      Module.finrank ℝ (degLe (N - d)) + Module.finrank ℝ (degLe (N - e)) := by
    have h := LinearMap.finrank_range_add_finrank_ker Φ
    rw [hker_dim, Module.finrank_prod] at h
    exact h
  -- Evaluation map evV : degLe N → (V → ℝ)
  let evV := evalMap N V
  have hsub : LinearMap.range Φ ≤ LinearMap.ker evV := by
    rintro _ ⟨⟨A, B⟩, rfl⟩
    rw [LinearMap.mem_ker]
    ext p
    simp only [evV, evalMap, Φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
      map_add, map_mul, hVG p.1 p.2, hVQ p.1 p.2, mul_zero, add_zero]
  have hrange_le : Module.finrank ℝ (LinearMap.range Φ) ≤ Module.finrank ℝ (LinearMap.ker evV) :=
    Submodule.finrank_mono hsub
  have hev_surj : Function.Surjective evV := evalMap_surjective V (by omega)
  have hev_range : Module.finrank ℝ (LinearMap.range evV) = V.card := by
    rw [LinearMap.range_eq_top.mpr hev_surj, finrank_top, Module.finrank_pi, Fintype.card_coe]
  have hev_rn : V.card + Module.finrank ℝ (LinearMap.ker evV) = Module.finrank ℝ (degLe N) := by
    have h := LinearMap.finrank_range_add_finrank_ker evV
    rwa [hev_range] at h
  -- Combine exact quadratic dimension formulas (multiplied by 2 to stay in ℕ)
  have hdimN := two_mul_finrank_degLe N
  have hdimNd := two_mul_finrank_degLe (N - d)
  have hdimNe := two_mul_finrank_degLe (N - e)
  have hdimNde := two_mul_finrank_degLe (N - d - e)
  have halg : (N + 1) * (N + 2) + (N - d - e + 1) * (N - d - e + 2) =
      (N - d + 1) * (N - d + 2) + (N - e + 1) * (N - e + 2) + 2 * (d * e) := by
    zify [show d ≤ N by omega, show e ≤ N by omega, show e ≤ N - d by omega]
    ring
  omega

end OMA.Erdos101Bezout

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R1_H2_R1_H2_R1.H1 := by
  intro G Q hir hGdeg hQ0 hQdeg V hVG hVQ
  have hG0 : G ≠ 0 := by
    rintro rfl
    simp at hGdeg
  have hGp : Prime G := OMA.Erdos101Bezout.prime_of_irreducible_complex hir
  have hndvd : ¬ G ∣ Q := by
    intro hdvd
    have hle := MvPolynomial.totalDegree_le_of_dvd_of_isDomain hdvd hQ0
    omega
  have hcard := OMA.Erdos101Bezout.bezout_card_le hGp hG0 hndvd V hVG hVQ
  calc V.card ≤ G.totalDegree * Q.totalDegree := hcard
    _ ≤ G.totalDegree * 3 := Nat.mul_le_mul_left _ hQdeg
    _ = 3 * G.totalDegree := Nat.mul_comm _ _
