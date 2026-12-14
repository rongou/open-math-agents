import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1
import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.NumberTheory.LSeries.Convolution

/-!
Exact Hasse bound for elliptic curves over prime fields via Manin's (1956) elementary proof
using the quadratic twist over `F(X)`, and the resulting bound `‖E.LFunction n‖ ≤ d(n) * √n` over `ℚ`.
-/

namespace OMA_ExactHasse

open Finset
open WeierstrassCurve (Affine Δ b₂ b₄ b₆ b₈)

section ManinHasse

open Polynomial FiniteField
open Affine (Point)
open RatFunc (algebraMap_X algebraMap_C algebraMap_ne_zero algebraMap_injective
  num_div_denom denom_ne_zero isCoprime_num_denom)

variable {F : Type*} [Field F]

lemma cast_ne0 {p : ℕ} (n : ℕ) [CharP F p] (h0 : 0 < n) (hl : n < p) : (n : F) ≠ 0 :=
  fun h ↦ by have := Nat.le_of_dvd h0 ((CharP.cast_eq_zero_iff F p n).mp h); omega

lemma deg_cubic (A B : F) : (X ^ 3 + C A * X + C B : F[X]).natDegree = 3 := by compute_degree!

lemma disc_eq0 {R : Type*} [CommRing R] {A B x : R} (hf : x ^ 3 + A * x + B = 0) (hd : 3 * x ^ 2 + A = 0) :
    4 * A ^ 3 + 27 * B ^ 2 = 0 := by
  have hA : A = -3 * x ^ 2 := by linear_combination hd
  have hB : B = 2 * x ^ 3 := by rw [hA] at hf; linear_combination hf
  rw [hA, hB]; ring

lemma shortW_card [Fintype F] [DecidableEq F] {p : ℕ} [CharP F p] (hp5 : 5 ≤ p)
    (W : Affine F) [W.IsElliptic] : ∃ A B : F, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 ∧
      Nat.card W.Point = 1 + (univ.filter (fun q : F × F ↦ q.2 ^ 2 = q.1 ^ 3 + A * q.1 + B)).card := by
  have h2 : (2 : F) ≠ 0 := cast_ne0 2 (by decide) (by omega)
  have h3 : (3 : F) ≠ 0 := cast_ne0 3 (by decide) (by omega)
  let r : F := -W.b₂ / (2 ^ 2 * 3); let A : F := W.b₄ / 2 - W.b₂ ^ 2 / (2 ^ 4 * 3)
  let B : F := W.b₆ / 2 ^ 2 - W.b₂ * W.b₄ / (2 ^ 3 * 3) + W.b₂ ^ 3 / (2 ^ 5 * 3 ^ 3)
  let t (x : F) := (W.a₁ * x + W.a₃) / 2
  refine ⟨A, B, ?_, ?_⟩
  · intro h0; apply W.coe_Δ' ▸ W.Δ'.ne_zero
    rw [show W.Δ = -16 * (4 * A ^ 3 + 27 * B ^ 2) by dsimp only [A, B, Δ, b₂, b₄, b₆, b₈]; field_simp [h2, h3]; ring, h0, mul_zero]
  · have he (x y : F) : W.Equation (x + r) (y - t (x + r)) ↔ y ^ 2 = x ^ 3 + A * x + B := by
      rw [W.equation_iff]; set x' := x + r; set y' := y - t x'
      have hd : y' ^ 2 + W.a₁ * x' * y' + W.a₃ * y' - (x' ^ 3 + W.a₂ * x' ^ 2 + W.a₄ * x' + W.a₆) =
          y ^ 2 - (x ^ 3 + A * x + B) := by dsimp only [x', y', r, A, B, t, b₂, b₄, b₆]; field_simp [h2, h3]; ring
      exact ⟨fun h ↦ by linear_combination h - hd, fun h ↦ by linear_combination h + hd⟩
    let S := univ.filter (fun q : F × F ↦ q.2 ^ 2 = q.1 ^ 3 + A * q.1 + B)
    let e : W.Point ≃ Option S :=
      { toFun := fun P ↦ match P with
          | .zero => none
          | .some x y h => some ⟨(x - r, y + t x), mem_filter.mpr ⟨mem_univ _, (he _ _).mp (by rw [sub_add_cancel, add_sub_cancel_right]; exact h.1)⟩⟩
        invFun := fun o ↦ match o with
          | none => .zero
          | some ⟨(x, y), h⟩ => .some (x + r) (y - t (x + r)) (W.equation_iff_nonsingular.mp ((he x y).mpr (mem_filter.mp h).2))
        left_inv := fun P ↦ by cases P with | zero => rfl | some _ _ _ => dsimp only; congr 1 <;> ring
        right_inv := fun o ↦ by rcases o with _ | ⟨⟨_, _⟩, _⟩; rfl; exact congrArg some (Subtype.ext (Prod.ext (by ring) (by ring))) }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_coe, add_comm]

noncomputable abbrev rf (p : F[X]) : RatFunc F := algebraMap F[X] (RatFunc F) p

lemma rdeg_cop {a b : F[X]} (hb : b ≠ 0) (hc : IsCoprime a b) :
    let x : RatFunc F := rf a / rf b
    max x.num.natDegree x.denom.natDegree = max a.natDegree b.natDegree := by
  intro x; have hd := denom_ne_zero x
  have hcr : a * x.denom = x.num * b := algebraMap_injective F <| by
    rw [map_mul, map_mul]; have hx : rf a / rf b = rf x.num / rf x.denom := (num_div_denom x).symm
    field_simp [algebraMap_ne_zero hb, algebraMap_ne_zero hd] at hx; linear_combination hx
  obtain ⟨u, hu⟩ := associated_of_dvd_dvd (hc.symm.dvd_of_dvd_mul_left ⟨x.num, by linear_combination hcr⟩)
    ((isCoprime_num_denom x).symm.dvd_of_dvd_mul_left ⟨a, by linear_combination -hcr⟩)
  have hu0 := natDegree_eq_zero_of_isUnit u.isUnit
  have ha : a * (u : F[X]) = x.num := mul_right_cancel₀ hd (by rw [mul_right_comm, hcr, ← hu]; ring)
  rw [show x.denom.natDegree = b.natDegree by rw [← hu, natDegree_mul hb u.ne_zero, hu0, add_zero],
    show x.num.natDegree = a.natDegree by by_cases h : a = 0 <;> simp [← ha, h, natDegree_mul, u.ne_zero, hu0]]

lemma deg_mul3 (a₁ b₁ a₂ b₂ : F[X]) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    max (b₁ * b₂).natDegree (max (a₁ * b₂ + a₂ * b₁).natDegree (a₁ * a₂).natDegree) =
      max a₁.natDegree b₁.natDegree + max a₂.natDegree b₂.natDegree := by
  refine le_antisymm (max_le (natDegree_mul_le.trans (by omega))
    (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega))))
      (natDegree_mul_le.trans (by omega)))) ?_
  have aux (p₁ q₁ p₂ q₂ : F[X]) (hq1 : q₁ ≠ 0) (h1 : p₁.natDegree ≤ q₁.natDegree) (h2 : q₂.natDegree < p₂.natDegree) :
      q₁.natDegree + p₂.natDegree ≤ max (q₁ * q₂).natDegree (max (p₁ * q₂ + p₂ * q₁).natDegree (p₁ * p₂).natDegree) := by
    have hp2 : p₂ ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at h2; omega
    by_cases he : p₁ ≠ 0 ∧ p₁.natDegree = q₁.natDegree
    · rw [← he.2, ← natDegree_mul he.1 hp2]; omega
    · have hlt : (p₁ * q₂).natDegree < (p₂ * q₁).natDegree := by
        rw [natDegree_mul hp2 hq1]; by_cases h : p₁ = 0
        · simp [h]; omega
        · exact natDegree_mul_le.trans_lt (by omega)
      rw [add_comm, ← natDegree_mul hp2 hq1, ← natDegree_add_eq_right_of_natDegree_lt hlt]; omega
  by_cases h1 : a₁.natDegree ≤ b₁.natDegree <;> by_cases h2 : a₂.natDegree ≤ b₂.natDegree
  · rw [max_eq_right h1, max_eq_right h2, ← natDegree_mul hb₁ hb₂]; omega
  · rw [max_eq_right h1, max_eq_left (by omega)]; exact aux a₁ b₁ a₂ b₂ hb₁ h1 (by omega)
  · rw [max_eq_left (by omega), max_eq_right h2, add_comm]
    simpa [add_comm, mul_comm] using aux a₂ b₂ a₁ b₁ hb₂ h2 (by omega)
  · rw [max_eq_left (by omega), max_eq_left (by omega),
      ← natDegree_mul (fun h0 ↦ by rw [h0, natDegree_zero] at h1; omega) (fun h0 ↦ by rw [h0, natDegree_zero] at h2; omega)]; omega

lemma dst_cop {A B : F} (h2 : (2 : F) ≠ 0) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (a b : F[X]) (hc : IsCoprime a b) (π : F[X]) (hπ : Irreducible π) :
    ¬ (π ∣ (a - X * b) ^ 2 ∧
       π ∣ 2 * ((a + X * b) * (a * X + C A * b) + C (2 * B) * b ^ 2) ∧
       π ∣ (a * X - C A * b) ^ 2 - C (4 * B) * b * (a + X * b)) := by
  rintro ⟨hD, hS, hT⟩
  have : (Ideal.span {π}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hπ
  let K := F[X] ⧸ Ideal.span {π}; let _ : Field K := Ideal.Quotient.field _; let φ : F[X] →+* K := Ideal.Quotient.mk _
  have hk (q : F[X]) (h : π ∣ q) : φ q = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h)
  have hn (c : F) (hc0 : c ≠ 0) : φ (C c) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (φ ∘ C) (mul_inv_cancel₀ hc0)
    simp only [Function.comp_apply, map_mul, map_one, h0, zero_mul] at h1; exact zero_ne_one h1
  let a' := φ a; let b' := φ b; let x' := φ X; let A' := φ (C A); let B' := φ (C B)
  have hab : a' = x' * b' := sub_eq_zero.mp (by simpa [a', b', x'] using hk _ hD)
  have hb0 : b' ≠ 0 := fun h0 ↦ by
    obtain ⟨u, v, huv⟩ := hc; have h1 := congrArg φ huv
    simp only [map_add, map_mul, map_one, show φ a = 0 by change a' = 0; rw [hab, h0, mul_zero],
      show φ b = 0 from h0, mul_zero, add_zero] at h1; exact zero_ne_one h1
  have h2' : (2 : K) ≠ 0 := by have := hn 2 h2; rwa [map_ofNat] at this
  have hf : x' ^ 3 + A' * x' + B' = 0 := by
    have h := hk _ hS; simp only [map_mul, map_add, map_pow, map_ofNat] at h
    change 2 * ((a' + x' * b') * (a' * x' + A' * b') + 2 * B' * b' ^ 2) = 0 at h
    exact (mul_eq_zero.mp (show (2 * 2) * b' ^ 2 * (x' ^ 3 + A' * x' + B') = 0 by rw [hab] at h; linear_combination h)).resolve_left
      (mul_ne_zero (mul_ne_zero h2' h2') (pow_ne_zero 2 hb0))
  have hd : 3 * x' ^ 2 + A' = 0 := by
    have h := hk _ hT; simp only [map_sub, map_mul, map_add, map_pow, map_ofNat] at h
    change (a' * x' - A' * b') ^ 2 - 4 * B' * b' * (a' + x' * b') = 0 at h
    have h1 := (mul_eq_zero.mp (show b' ^ 2 * ((x' ^ 2 - A') ^ 2 - 8 * B' * x') = 0 by rw [hab] at h; linear_combination h)).resolve_left
      (pow_ne_zero 2 hb0)
    exact eq_zero_of_pow_eq_zero (show (3 * x' ^ 2 + A') ^ 2 = 0 by linear_combination h1 + 8 * x' * hf)
  exact hn (4 * A ^ 3 + 27 * B ^ 2) hΔ (by simpa [A', B', map_add, map_mul, map_pow, map_ofNat] using disc_eq0 hf hd)

lemma dst_deg (A B : F) (a b : F[X]) (hb : b ≠ 0) :
    let D := (a - X * b) ^ 2
    let S := 2 * ((a + X * b) * (a * X + C A * b) + C (2 * B) * b ^ 2)
    let T := (a * X - C A * b) ^ 2 - C (4 * B) * b * (a + X * b)
    max D.natDegree (max S.natDegree T.natDegree) = 2 * max a.natDegree b.natDegree + 2 := by
  intro D S T; let d := max a.natDegree b.natDegree
  have hl {p q : F[X]} {k : ℕ} (hp : p.natDegree ≤ k) (hq : q.natDegree ≤ k) : (p + q).natDegree ≤ k := (natDegree_add_le _ _).trans (max_le hp hq)
  have hs {p q : F[X]} {k : ℕ} (hp : p.natDegree ≤ k) (hq : q.natDegree ≤ k) : (p - q).natDegree ≤ k := (natDegree_sub_le _ _).trans (max_le hp hq)
  have hb' : (X * b).natDegree = b.natDegree + 1 := by rw [natDegree_mul X_ne_zero hb, natDegree_X, add_comm]
  have ha' : (a * X).natDegree ≤ d + 1 := natDegree_mul_le.trans (by rw [natDegree_X]; omega)
  have hA := natDegree_C_mul_le A b; have hB := natDegree_C_mul_le (4 * B) b
  have hp : (a + X * b).natDegree ≤ d + 1 := hl (by omega) (by omega)
  refine le_antisymm (max_le (by rw [show D = _ from rfl, natDegree_pow]; have := hs (p := a) (q := X * b) (k := d + 1) (by omega) (by omega); omega)
    (max_le (natDegree_mul_le.trans (by
        rw [show (2 : F[X]) = C 2 from rfl, natDegree_C, zero_add]
        exact hl (natDegree_mul_le.trans (by have := hl ha' (q := C A * b) (k := d + 1) (by omega); omega))
          ((natDegree_C_mul_le _ _).trans (by rw [natDegree_pow]; omega))))
      (hs (by rw [natDegree_pow]; have := hs ha' (q := C A * b) (k := d + 1) (by omega); omega) (natDegree_mul_le.trans (by omega))))) ?_
  by_cases hlt : b.natDegree < a.natDegree
  · have hax : (a * X).natDegree = a.natDegree + 1 := by
      rw [natDegree_mul (fun h0 ↦ by rw [h0, natDegree_zero] at hlt; omega) X_ne_zero, natDegree_X]
    have h1 : ((a * X - C A * b) ^ 2).natDegree = 2 * a.natDegree + 2 := by
      rw [natDegree_pow, sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_neg]; omega), hax]; omega
    have hT : T.natDegree = 2 * a.natDegree + 2 := by
      have h2 : (C (4 * B) * b * (a + X * b)).natDegree < ((a * X - C A * b) ^ 2).natDegree :=
        natDegree_mul_le.trans_lt (by have := hl (p := a) (q := X * b) (k := a.natDegree) le_rfl (by omega); omega)
      rw [show T = (a * X - C A * b) ^ 2 + -(C (4 * B) * b * (a + X * b)) by ring, natDegree_add_eq_left_of_natDegree_lt (by rwa [natDegree_neg]), h1]
    have : d = a.natDegree := max_eq_left hlt.le; omega
  · have hD : D.natDegree = 2 * b.natDegree + 2 := by
      rw [show D = (a - X * b) ^ 2 from rfl, natDegree_pow, sub_eq_add_neg,
        natDegree_add_eq_right_of_natDegree_lt (by rw [natDegree_neg, hb']; omega), natDegree_neg, hb']; omega
    have : d = b.natDegree := max_eq_right (by omega); omega

lemma cop3 {a₁ b₁ a₂ b₂ : F[X]} (h1 : IsCoprime a₁ b₁) (h2 : IsCoprime a₂ b₂) (π : F[X]) (hπ : Irreducible π) :
    ¬ (π ∣ b₁ * b₂ ∧ π ∣ a₁ * b₂ + a₂ * b₁ ∧ π ∣ a₁ * a₂) := by
  have aux (u₁ v₁ u₂ v₂ : F[X]) (h1 : IsCoprime u₁ v₁) (h2 : IsCoprime u₂ v₂)
      (hv : π ∣ v₁) (hs : π ∣ u₁ * v₂ + u₂ * v₁) (ha : π ∣ u₁ * u₂) : False := by
    have n1 : ¬ π ∣ u₁ := fun h' ↦ hπ.not_isUnit (h1.isUnit_of_dvd' h' hv)
    have n2 : ¬ π ∣ v₂ := fun h' ↦ hπ.not_isUnit (h2.isUnit_of_dvd' ((hπ.prime.dvd_or_dvd ha).resolve_left n1) h')
    exact (hπ.prime.dvd_or_dvd (by simpa using dvd_sub hs (dvd_mul_of_dvd_right hv u₂))).elim n1 n2
  rintro ⟨hb, hs, ha⟩
  exact (hπ.prime.dvd_or_dvd hb).elim (fun h ↦ aux _ _ _ _ h1 h2 h hs ha)
    (fun h ↦ aux _ _ _ _ h2 h1 h (by rwa [add_comm]) (by rwa [mul_comm]))

lemma unit_no_dvd {d : F[X]} (hd : d ≠ 0) (h : ∀ π : F[X], Irreducible π → ¬ π ∣ d) : IsUnit d := by
  by_contra hnu; obtain ⟨π, hπ, hπd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hd; exact h π hπ hπd

lemma cop_no_dvd {a b : F[X]} (hb : b ≠ 0) (h : ∀ π : F[X], Irreducible π → ¬ (π ∣ a ∧ π ∣ b)) : IsCoprime a b := by
  classical
  exact EuclideanDomain.gcd_isUnit_iff.mp (unit_no_dvd
    (fun h0 ↦ hb (eq_zero_of_zero_dvd (by rw [← h0]; exact EuclideanDomain.gcd_dvd_right a b)))
    fun π hπ hg ↦ h π hπ ⟨hg.trans (EuclideanDomain.gcd_dvd_left _ _), hg.trans (EuclideanDomain.gcd_dvd_right _ _)⟩)

noncomputable abbrev mf (A B : F) : RatFunc F := rf (X ^ 3 + C A * X + C B)
noncomputable abbrev ME (A B : F) : Affine (RatFunc F) := ⟨0, 0, 0, RatFunc.C A * mf A B ^ 2, RatFunc.C B * mf A B ^ 3⟩
noncomputable def rdeg (x : RatFunc F) : ℕ := max x.num.natDegree x.denom.natDegree
noncomputable def pdeg {A B : F} : (ME A B).Point → ℕ | .zero => 0 | .some x _ _ => rdeg (x / mf A B)

lemma mf_eq (A B : F) : mf A B = RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B := by
  simp only [mf, rf, map_add, map_mul, map_pow, algebraMap_X, algebraMap_C]

lemma mf_ne0 (A B : F) : mf A B ≠ 0 :=
  algebraMap_ne_zero fun h0 ↦ by have := deg_cubic A B; rw [h0, natDegree_zero] at this; omega

lemma rfC_ne0 {c : F} (hc : c ≠ 0) : (RatFunc.C c : RatFunc F) ≠ 0 :=
  fun h0 ↦ hc (C_eq_zero.mp (algebraMap_injective F (by simpa [algebraMap_C] using h0)))

lemma ME_eq (A B : F) (x y : RatFunc F) :
    (ME A B).Equation x y ↔ y ^ 2 = x ^ 3 + RatFunc.C A * mf A B ^ 2 * x + RatFunc.C B * mf A B ^ 3 := by
  rw [Affine.equation_iff]; simp

lemma ME_Δ_ne0 {A B : F} (h2 : (2 : F) ≠ 0) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) : (ME A B).Δ ≠ 0 := by
  rw [show (ME A B).Δ = RatFunc.C (-16 * (4 * A ^ 3 + 27 * B ^ 2)) * mf A B ^ 6 by
    simp only [Δ, b₂, b₄, b₆, b₈, map_mul, map_add, map_pow, map_neg, map_ofNat]; ring]
  exact mul_ne_zero (rfC_ne0 (mul_ne_zero (by rw [show (-16 : F) = -(2 ^ 4) by norm_num]; exact neg_ne_zero.mpr (pow_ne_zero 4 h2)) hΔ))
    (pow_ne_zero 6 (mf_ne0 A B))

lemma mI_ns {A B : F} (h2 : (2 : F) ≠ 0) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    (ME A B).Nonsingular (mf A B * RatFunc.X) (mf A B ^ 2) :=
  ((ME A B).equation_iff_nonsingular_of_Δ_ne_zero (ME_Δ_ne0 h2 hΔ)).mp (by rw [ME_eq, mf_eq]; ring)

noncomputable def mI {A B : F} (h2 : (2 : F) ≠ 0) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) : (ME A B).Point :=
  .some (mf A B * RatFunc.X) (mf A B ^ 2) (mI_ns h2 hΔ)

lemma para {A B : F} [DecidableEq (RatFunc F)] (h2 : (2 : F) ≠ 0) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (P : (ME A B).Point) : pdeg (P + mI h2 hΔ) + pdeg (P - mI h2 hΔ) = 2 * pdeg P + 2 := by
  classical
  have hneg (Q : (ME A B).Point) : pdeg (-Q) = pdeg Q := by cases Q <;> rfl
  let I := mI h2 hΔ; let u := mf A B; have hu0 : u ≠ 0 := mf_ne0 A B
  let X' : RatFunc F := RatFunc.X; let A' := RatFunc.C A; let B' := RatFunc.C B
  have hI1 : pdeg I = 1 := by
    change rdeg (u * X' / u) = 1; rw [mul_div_cancel_left₀ _ hu0]
    dsimp only [rdeg]; rw [show X' = rf X / rf 1 by simp [X', rf, algebraMap_X], rdeg_cop one_ne_zero isCoprime_one_right]; simp
  have hI2 : pdeg (I + I) = 4 := by
    have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
    have h2r : (2 : RatFunc F) ≠ 0 := by have := rfC_ne0 h2; rwa [map_ofNat] at this
    have h4r : (4 : RatFunc F) ≠ 0 := by rw [show (4 : RatFunc F) = 2 * 2 by norm_num]; exact mul_ne_zero h2r h2r
    have hne : ¬ (u * X' = u * X' ∧ u ^ 2 = (ME A B).negY (u * X') (u ^ 2)) := fun ⟨_, hy⟩ ↦ by
      simp only [Affine.negY, zero_mul, sub_zero] at hy; exact mul_ne_zero h2r (pow_ne_zero 2 hu0) (by linear_combination hy)
    dsimp only [I, mI]; rw [Point.add_some hne]
    let f : F[X] := X ^ 3 + C A * X + C B; let n2 : F[X] := (X ^ 2 - C A) ^ 2 - C (8 * B) * X; let d2 : F[X] := C 4 * f
    have hd0 : d2 ≠ 0 := mul_ne_zero (C_ne_zero.mpr h4) fun h0 ↦ by
      have := deg_cubic A B; change f.natDegree = 3 at this; rw [h0, natDegree_zero] at this; omega
    have hsl : (ME A B).slope (u * X') (u * X') (u ^ 2) (u ^ 2) = (3 * X' ^ 2 + A') / 2 := by
      rw [Affine.slope, if_pos rfl, if_neg (fun hy ↦ hne ⟨rfl, hy⟩)]; simp only [Affine.negY]
      change (3 * (u * X') ^ 2 + 2 * 0 * (u * X') + A' * u ^ 2 - 0 * u ^ 2) / (u ^ 2 - (-u ^ 2 - 0 * (u * X') - 0)) = _
      rw [show u ^ 2 - (-u ^ 2 - 0 * (u * X') - 0) = 2 * u ^ 2 by ring]; field_simp [h2r, hu0]; ring
    have hx : (ME A B).addX (u * X') (u * X') ((ME A B).slope (u * X') (u * X') (u ^ 2) (u ^ 2)) / u = rf n2 / rf d2 := by
      rw [hsl, Affine.addX]; simp only [n2, d2, f, rf, map_sub, map_add, map_mul, map_pow, map_ofNat, algebraMap_X, algebraMap_C]
      have hu' : u = X' ^ 3 + A' * X' + B' := mf_eq A B
      dsimp only [X', A', B'] at hu' ⊢; rw [← hu']; field_simp [h2r, h4r, hu0]; rw [hu']; ring
    have hc2 : IsCoprime n2 d2 := cop_no_dvd hd0 fun π hπ ⟨hn, ⟨k, hk⟩⟩ ↦ by
      have hf : π ∣ f := ⟨C (4 : F)⁻¹ * k, by
        rw [← mul_assoc, mul_comm π, mul_assoc, ← hk, show d2 = C 4 * f from rfl, ← mul_assoc, ← map_mul, inv_mul_cancel₀ h4, map_one, one_mul]⟩
      exact dst_cop h2 hΔ X 1 isCoprime_one_right π hπ ⟨by simp,
        by rw [show 2 * ((X + X * 1) * (X * X + C A * 1) + C (2 * B) * 1 ^ 2) = 4 * f by simp [f, map_ofNat]; ring]; exact dvd_mul_of_dvd_right hf _,
        by rw [show (X * X - C A * 1) ^ 2 - C (4 * B) * 1 * (X + X * 1) = n2 by simp [n2, map_ofNat]; ring]; exact hn⟩
    change rdeg _ = 4; dsimp only [rdeg]; rw [hx, rdeg_cop hd0 hc2,
      show n2.natDegree = 4 by dsimp only [n2]; compute_degree!,
      show d2.natDegree = 3 by rw [show d2 = C 4 * f from rfl, natDegree_C_mul h4, deg_cubic]]; decide
  cases P with
  | zero => rw [← Point.zero_def, zero_add, zero_sub, hneg, hI1]; rfl
  | some X₀ Y₀ h₁ =>
    by_cases hxI : X₀ = u * X'
    · rcases (Point.X_eq_iff (h₁ := h₁) (h₂ := mI_ns h2 hΔ)).mp hxI with h | h
      · rw [show Point.some X₀ Y₀ h₁ = I from h, sub_self]; change pdeg (I + I) + 0 = 2 * pdeg I + 2; rw [hI2, hI1]
      · rw [show Point.some X₀ Y₀ h₁ = -I from h, neg_add_cancel, sub_eq_add_neg, ← neg_add, hneg, hneg]
        change 0 + pdeg (I + I) = 2 * pdeg I + 2; rw [hI2, hI1]
    · dsimp only [mI]; rw [Point.add_some (fun h ↦ hxI h.1), sub_eq_add_neg, Point.neg_some, Point.add_some (fun h ↦ hxI h.1)]
      let x := X₀ / u; let j := Y₀ / u ^ 2
      let u3 := (ME A B).addX X₀ (u * X') ((ME A B).slope X₀ (u * X') Y₀ (u ^ 2)) / u
      let u4 := (ME A B).addX X₀ (u * X') ((ME A B).slope X₀ (u * X') Y₀ ((ME A B).negY (u * X') (u ^ 2))) / u
      change rdeg u3 + rdeg u4 = 2 * rdeg x + 2
      have hX : X₀ = u * x := (mul_div_cancel₀ X₀ hu0).symm
      have hY : Y₀ = u ^ 2 * j := (mul_div_cancel₀ Y₀ (pow_ne_zero 2 hu0)).symm
      have hd : x - X' ≠ 0 := sub_ne_zero.mpr fun h ↦ hxI (by rw [hX, h])
      have hj : u * j ^ 2 = x ^ 3 + A' * x + B' := by
        have he := (ME_eq A B X₀ Y₀).mp h₁.1; rw [hX, hY] at he
        exact mul_left_cancel₀ (pow_ne_zero 3 hu0) (by linear_combination he)
      have h3 : u3 = u * ((j - 1) / (x - X')) ^ 2 - x - X' := by
        dsimp only [u3]; rw [Affine.addX, Affine.slope, if_neg hxI, hX, hY]; field_simp [hu0, hd]; ring
      have h4 : u4 = u * ((j + 1) / (x - X')) ^ 2 - x - X' := by
        dsimp only [u4]; rw [Affine.addX, Affine.slope, if_neg hxI]; simp only [Affine.negY]; rw [hX, hY]; field_simp [hu0, hd]; ring
      have hu : u = X' ^ 3 + A' * X' + B' := mf_eq A B
      have hs : (x - X') ^ 2 * (u3 + u4) = 2 * ((x + X') * (x * X' + A') + 2 * B') := by
        rw [h3, h4]; field_simp [hd]; linear_combination 2 * hj + 2 * hu
      have hp : (x - X') ^ 2 * (u3 * u4) = (x * X' - A') ^ 2 - 4 * B' * (x + X') := by
        rw [h3, h4]; field_simp [hd]
        have hq : (u * j ^ 2 + u - (x + X') * (x - X') ^ 2) ^ 2 - 4 * u * (u * j ^ 2) =
            (x - X') ^ 2 * ((x * X' - A') ^ 2 - 4 * B' * (x + X')) := by rw [hj, hu]; ring
        linear_combination hq
      let a := x.num; let b := x.denom; let a3 := u3.num; let b3 := u3.denom; let a4 := u4.num; let b4 := u4.denom
      let D := (a - X * b) ^ 2; let S := 2 * ((a + X * b) * (a * X + C A * b) + C (2 * B) * b ^ 2)
      let T := (a * X - C A * b) ^ 2 - C (4 * B) * b * (a + X * b)
      have hb := denom_ne_zero x; have h30 := denom_ne_zero u3; have h40 := denom_ne_zero u4
      have hD0 : D ≠ 0 := pow_ne_zero 2 fun h0 ↦ sub_ne_zero.mp hd <| by
        rw [← num_div_denom x, div_eq_iff (algebraMap_ne_zero hb)]
        simpa [a, b, X', algebraMap_X, mul_comm] using congrArg rf (sub_eq_zero.mp h0)
      have hn (z : RatFunc F) : algebraMap F[X] (RatFunc F) z.num = z * algebraMap F[X] (RatFunc F) z.denom :=
        (div_eq_iff (algebraMap_ne_zero (denom_ne_zero z))).mp (num_div_denom z)
      have hS' : D * (a3 * b4 + a4 * b3) = S * (b3 * b4) := algebraMap_injective F <| by
        simp only [D, S, map_mul, map_add, map_sub, map_pow, map_ofNat, algebraMap_X, algebraMap_C]
        rw [hn x, hn u3, hn u4]; linear_combination rf b ^ 2 * rf b3 * rf b4 * hs
      have hT' : D * (a3 * a4) = T * (b3 * b4) := algebraMap_injective F <| by
        simp only [D, T, map_mul, map_add, map_sub, map_pow, map_ofNat, algebraMap_X, algebraMap_C]
        rw [hn x, hn u3, hn u4]; linear_combination rf b ^ 2 * rf b3 * rf b4 * hp
      let g := EuclideanDomain.gcd D (b3 * b4)
      obtain ⟨d₁, hd₁⟩ := EuclideanDomain.gcd_dvd_left D (b3 * b4)
      obtain ⟨d₂, hd₂⟩ := EuclideanDomain.gcd_dvd_right D (b3 * b4)
      have hg : g ≠ 0 := fun h0 ↦ hD0 (by rw [hd₁, show EuclideanDomain.gcd D (b3 * b4) = 0 from h0, zero_mul])
      have hcd : IsCoprime d₁ d₂ := cop_no_dvd (fun h0 ↦ mul_ne_zero h30 h40 (by rw [hd₂, h0, mul_zero]))
        fun π hπ ⟨h1, h2⟩ ↦ by
          obtain ⟨k, hk⟩ := EuclideanDomain.dvd_gcd (hd₁ ▸ mul_dvd_mul_left g h1) (hd₂ ▸ mul_dvd_mul_left g h2)
          exact hπ.not_isUnit (isUnit_of_dvd_one ⟨k, (mul_left_cancel₀ hg (by rw [← mul_assoc, ← hk, mul_one])).symm⟩)
      have hS : d₁ * (a3 * b4 + a4 * b3) = S * d₂ := mul_left_cancel₀ hg (by rw [← mul_assoc, ← hd₁, hS', hd₂]; ring)
      have hT : d₁ * (a3 * a4) = T * d₂ := mul_left_cancel₀ hg (by rw [← mul_assoc, ← hd₁, hT', hd₂]; ring)
      have hu₁ : IsUnit d₁ := unit_no_dvd (fun h0 ↦ hD0 (by rw [hd₁, h0, mul_zero])) fun π hπ h ↦
        dst_cop h2 hΔ a b (isCoprime_num_denom x) π hπ
          ⟨by change π ∣ D; rw [hd₁]; exact dvd_mul_of_dvd_right h g,
           h.trans (hcd.dvd_of_dvd_mul_right ⟨_, hS.symm⟩), h.trans (hcd.dvd_of_dvd_mul_right ⟨_, hT.symm⟩)⟩
      have hu₂ : IsUnit d₂ := unit_no_dvd (fun h0 ↦ mul_ne_zero h30 h40 (by rw [hd₂, h0, mul_zero])) fun π hπ h ↦
        cop3 (isCoprime_num_denom u3) (isCoprime_num_denom u4) π hπ
          ⟨hd₂ ▸ dvd_mul_of_dvd_right h g,
           h.trans (hcd.symm.dvd_of_dvd_mul_left ⟨_, by rw [hS, mul_comm]⟩),
           h.trans (hcd.symm.dvd_of_dvd_mul_left ⟨_, by rw [hT, mul_comm]⟩)⟩
      have hdq {p q : F[X]} (h : d₁ * p = q * d₂) : q.natDegree = p.natDegree := by
        have hdu (w r : F[X]) (hw : IsUnit w) : (w * r).natDegree = r.natDegree := by
          by_cases hr : r = 0 <;> simp [hr, natDegree_mul, hw.ne_zero, natDegree_eq_zero_of_isUnit hw]
        rw [← hdu d₂ _ hu₂, mul_comm d₂, ← h, hdu d₁ _ hu₁]
      dsimp only [rdeg]
      rw [← deg_mul3 a3 b3 a4 b4 h30 h40,
        ← hdq (show d₁ * (b3 * b4) = D * d₂ by rw [show b3 * b4 = g * d₂ from hd₂, show D = g * d₁ from hd₁]; ring),
        ← hdq hS, ← hdq hT]
      exact dst_deg A B a b hb

lemma short_hasse [Fintype F] [DecidableEq F] {p : ℕ} [CharP F p]
    (hp : p.Prime) (hc : Fintype.card F = p) (hp5 : 5 ≤ p) (A B : F) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    let N : ℕ := 1 + (univ.filter (fun q : F × F ↦ q.2 ^ 2 = q.1 ^ 3 + A * q.1 + B)).card
    ((p : ℤ) + 1 - (N : ℤ)) ^ 2 ≤ 4 * (p : ℤ) := by
  classical
  intro N; have : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : F) ≠ 0 := cast_ne0 2 (by decide) (by omega)
  let f : F[X] := X ^ 3 + C A * X + C B; let u := mf A B; have hu0 : u ≠ 0 := mf_ne0 A B
  let h : ℕ := (p - 1) / 2
  have h2h : 2 * h = p - 1 := by obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega); dsimp only [h]; omega
  have hff : f ^ p = X ^ (3 * p) + C A * X ^ p + C B := by
    dsimp only [f]; rw [add_pow_char, add_pow_char, mul_pow, ← pow_mul, ← map_pow, ← map_pow,
      show A ^ p = A from hc ▸ pow_card A, show B ^ p = B from hc ▸ pow_card B]
  let I : (ME A B).Point := mI h2 hΔ
  let Φ : (ME A B).Point := .some (u * RatFunc.X ^ p) (u ^ (h + 2))
    (((ME A B).equation_iff_nonsingular_of_Δ_ne_zero (ME_Δ_ne0 h2 hΔ)).mp (by
      rw [ME_eq, ← pow_mul, show (h + 2) * 2 = 3 + p by omega, pow_add]
      have hup : u ^ p = RatFunc.X ^ (3 * p) + RatFunc.C A * RatFunc.X ^ p + RatFunc.C B := by
        change rf f ^ p = _; rw [← map_pow, hff]; simp only [map_add, map_mul, map_pow, algebraMap_X, algebraMap_C]
      rw [hup, show (RatFunc.X : RatFunc F) ^ (3 * p) = (RatFunc.X ^ p) ^ 3 by rw [← pow_mul, mul_comm]]; ring))
  have hpΦ : pdeg Φ = p := by
    change rdeg (u * RatFunc.X ^ p / u) = p; rw [mul_div_cancel_left₀ _ hu0]
    dsimp only [rdeg]; rw [show (RatFunc.X : RatFunc F) ^ p = rf (X ^ p) / rf 1 by simp [rf, algebraMap_X],
      rdeg_cop one_ne_zero isCoprime_one_right]; simp
  have hpΦI : pdeg (Φ - I) = N := by
    have hX : (RatFunc.X : RatFunc F) ^ p ≠ RatFunc.X := fun h0 ↦ by
      have := congrArg natDegree (algebraMap_injective F (by simpa [rf, algebraMap_X] using h0 : rf (X ^ p) = rf X))
      rw [natDegree_X_pow, natDegree_X] at this; omega
    dsimp only [Φ, I, mI]; rw [sub_eq_add_neg, Point.neg_some, Point.add_some (fun hh ↦ hX (mul_left_cancel₀ hu0 hh.1))]
    let U : F[X] := f * (f ^ h + 1) ^ 2 - (X ^ p + X) * (X ^ p - X) ^ 2; let V : F[X] := (X ^ p - X) ^ 2
    have hUV : (ME A B).addX (u * RatFunc.X ^ p) (u * RatFunc.X)
        ((ME A B).slope (u * RatFunc.X ^ p) (u * RatFunc.X) (u ^ (h + 2)) ((ME A B).negY (u * RatFunc.X) (u ^ 2))) / u =
        rf U / rf V := by
      rw [Affine.addX, Affine.slope, if_neg (fun hh ↦ hX (mul_left_cancel₀ hu0 hh))]
      simp only [Affine.negY, U, V, map_sub, map_add, map_mul, map_pow, map_one, algebraMap_X]
      rw [show algebraMap F[X] (RatFunc F) f = u from rfl, pow_add u h 2]; field_simp [hu0, sub_ne_zero.mpr hX]; ring
    have hUd : U.natDegree = 2 * p + 1 := by
      rw [show U = X ^ (2 * p + 1) + (2 * f ^ (h + 1) + X ^ (p + 2) + C A * X ^ p + C A * X + C (2 * B)) by
          dsimp only [U]
          rw [show f * (f ^ h + 1) ^ 2 = f ^ (2 * h + 1) + 2 * f ^ (h + 1) + f by
              rw [pow_succ f (2 * h), mul_comm 2, pow_mul, pow_succ f h]; ring,
            h2h, Nat.sub_add_cancel (by omega), hff,
            show (X ^ p + X : F[X]) * (X ^ p - X) ^ 2 = X ^ (3 * p) - X ^ (2 * p + 1) - X ^ (p + 2) + X ^ 3 by
              rw [show X ^ (3 * p) = (X ^ p : F[X]) ^ 3 by rw [mul_comm, pow_mul],
                show X ^ (2 * p + 1) = (X ^ p : F[X]) ^ 2 * X by rw [pow_succ, mul_comm 2, pow_mul], pow_add]; ring]
          dsimp only [f]; rw [map_mul, map_ofNat]; ring,
        natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]; rw [natDegree_X_pow]
      have l {a b : F[X]} (ha : a.natDegree < 2 * p + 1) (hb : b.natDegree < 2 * p + 1) : (a + b).natDegree < 2 * p + 1 :=
        (natDegree_add_le _ _).trans_lt (max_lt ha hb)
      exact l (l (l (l (natDegree_mul_le.trans_lt (by rw [show (2 : F[X]) = C 2 from rfl, natDegree_C, zero_add, natDegree_pow, deg_cubic]; omega))
        (by rw [natDegree_X_pow]; omega)) ((natDegree_C_mul_le _ _).trans_lt (by rw [natDegree_X_pow]; omega)))
        ((natDegree_C_mul_le _ _).trans_lt (by rw [natDegree_X]; omega))) (by rw [natDegree_C]; omega)
    have hVd : V.natDegree = 2 * p := by dsimp only [V]; rw [natDegree_pow, X_pow_card_sub_X_natDegree_eq F (by omega)]
    have hXp : (X ^ p - X : F[X]) = ∏ x : F, (X - C x) := by
      have hr : (X ^ p - X : F[X]).roots = univ.val := by rw [← hc]; exact roots_X_pow_card_sub_X F
      simpa [hr] using (prod_multiset_X_sub_C_of_monic_of_roots_card_eq
        (Monic.sub_of_left (monic_X_pow p) (by rw [degree_X, degree_X_pow]; exact_mod_cast (by omega : 1 < p)) : (X ^ p - X : F[X]).Monic)
        (by rw [hr, ← Finset.card_def, card_univ, hc, X_pow_card_sub_X_natDegree_eq F (by omega)])).symm
    let m (x : F) : ℕ := if f.eval x = 0 then 1 else if f.eval x ^ h = -1 then 2 else 0
    have hm (x : F) : m x ≤ 2 := by dsimp [m]; split_ifs <;> omega
    let G : F[X] := ∏ x : F, (X - C x) ^ m x; let H : F[X] := ∏ x : F, (X - C x) ^ (2 - m x)
    have hM (k : F → ℕ) : (∏ x : F, (X - C x) ^ k x).Monic := monic_prod_of_monic _ _ fun x _ ↦ (monic_X_sub_C x).pow _
    have hGm : G.Monic := hM m; have hHm : H.Monic := hM (2 - m ·)
    have hVe : V = G * H := by
      dsimp only [V, G, H]; rw [hXp, ← prod_pow, ← prod_mul_distrib]
      exact prod_congr rfl fun x _ ↦ by rw [← pow_add, Nat.add_sub_of_le (hm x)]
    have hl (x : F) : (X - C x) ^ 2 ∣ V := by
      dsimp only [V]; rw [hXp, ← prod_pow]; exact dvd_prod_of_mem (fun z : F ↦ (X - C z) ^ 2) (mem_univ x)
    obtain ⟨U', hU'⟩ : G ∣ U := by
      refine prod_dvd_of_coprime (fun x _ y _ hxy ↦ (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hxy).isUnit).pow) fun x _ ↦ ?_
      refine dvd_sub ?_ ((pow_dvd_pow _ (hm x)).trans ((hl x).trans (dvd_mul_left _ _)))
      dsimp only [m]; split_ifs with hf0 hfm1
      · rw [pow_one]; exact (dvd_iff_isRoot.mpr hf0).trans (dvd_mul_right _ _)
      · exact (pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr (by simp [IsRoot, hfm1])) 2).trans (dvd_mul_left _ _)
      · rw [pow_zero]; exact one_dvd _
    have hcU : IsCoprime U' H := IsCoprime.prod_right fun x _ ↦ by
      by_cases h2m : 2 - m x = 0
      · rw [h2m, pow_zero]; exact isCoprime_one_right
      · refine IsCoprime.pow_right ((irreducible_X_sub_C x).coprime_iff_not_dvd.mpr fun hxd ↦ ?_).symm
        have h1 : (X - C x) ^ (m x + 1) ∣ f * (f ^ h + 1) ^ 2 := by
          have hpU : (X - C x) ^ (m x + 1) ∣ U := by
            rw [hU', pow_succ]; exact mul_dvd_mul (dvd_prod_of_mem (fun z : F ↦ (X - C z) ^ m z) (mem_univ x)) hxd
          convert dvd_add hpU ((pow_dvd_pow _ (by omega)).trans ((hl x).trans (dvd_mul_left V (X ^ p + X)))) using 1
          dsimp only [U, V]; ring
        by_cases hf0 : f.eval x = 0
        · rw [show m x = 1 from if_pos hf0] at h1
          obtain ⟨q, hq⟩ := (IsCoprime.pow ((irreducible_X_sub_C x).coprime_iff_not_dvd.mpr fun hd ↦ one_ne_zero <|
            (show (f ^ h + 1).eval x = 1 by simp [eval_add, eval_pow, hf0, zero_pow (by omega : h ≠ 0)]).symm.trans
              (dvd_iff_isRoot.mp hd))).dvd_of_dvd_mul_right h1
          have hd0 : f.derivative.eval x = 0 := by
            have := congrArg derivative hq; rw [derivative_mul, derivative_pow, derivative_X_sub_C, mul_one] at this; simpa using congrArg (eval x) this
          exact hΔ (disc_eq0 (by simpa [f] using hf0)
            (by simpa [show f.derivative = 3 * X ^ 2 + C A by simp [f, derivative_pow, derivative_X, derivative_C, map_ofNat]] using hd0))
        · have hfm : f.eval x ^ h ≠ -1 := fun hn ↦ h2m (by dsimp [m]; rw [if_neg hf0, if_pos hn])
          rw [show m x = 0 by dsimp [m]; rw [if_neg hf0, if_neg hfm], zero_add, pow_one] at h1
          have he := dvd_iff_isRoot.mp h1; simp only [IsRoot, eval_mul, eval_pow, eval_add, eval_one] at he
          exact (mul_eq_zero.mp he).elim hf0 (fun h2' ↦ hfm (eq_neg_of_add_eq_zero_left (eq_zero_of_pow_eq_zero h2')))
    change rdeg _ = N; dsimp only [rdeg]
    rw [hUV, show rf U / rf V = rf U' / rf H by
        rw [hU', hVe]; simp only [rf, map_mul]; exact mul_div_mul_left _ _ (algebraMap_ne_zero hGm.ne_zero),
      rdeg_cop hHm.ne_zero hcU]
    have hU'd : G.natDegree + U'.natDegree = 2 * p + 1 := by
      rw [← natDegree_mul hGm.ne_zero (fun h0 ↦ by rw [show U = 0 by rw [hU', h0, mul_zero], natDegree_zero] at hUd; omega), ← hU', hUd]
    have hHd : G.natDegree + H.natDegree = 2 * p := by rw [← natDegree_mul hGm.ne_zero hHm.ne_zero, ← hVe, hVd]
    have hGd : G.natDegree = ∑ x : F, m x := by
      rw [natDegree_prod_of_monic _ _ (fun x _ ↦ (monic_X_sub_C x).pow _)]; simp [natDegree_pow]
    have hsq (v : F) : (univ.filter (fun y : F ↦ y ^ 2 = v)).card = 2 - (if v = 0 then 1 else if v ^ h = -1 then 2 else 0) := by
      have hrc : ringChar F ≠ 2 := by rw [ringChar.eq F p]; omega
      have hdv : Fintype.card F / 2 = h := by rw [hc]; dsimp only [h]; omega
      by_cases hv : v = 0
      · subst hv; simp [filter_eq']
      · rcases sq_eq_one_iff.mp (show (v ^ h) ^ 2 = 1 by rw [← pow_mul, mul_comm h 2, h2h, ← hc]; exact pow_card_sub_one_eq_one v hv) with h1 | hm1
        · rw [if_neg hv, if_neg (fun hn ↦ h2 (by linear_combination hn - h1)), Nat.sub_zero]
          obtain ⟨y, rfl⟩ := (isSquare_iff hrc hv).mpr (by rwa [hdv])
          rw [show univ.filter (fun z : F ↦ z ^ 2 = y * y) = {y, -y} by
              ext z; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, ← sq, sq_eq_sq_iff_eq_or_eq_neg],
            card_pair fun heq ↦ (mul_eq_zero.mp (show (2 : F) * y = 0 by linear_combination heq)).elim h2 (fun h0 ↦ hv (by simp [h0]))]
        · rw [if_neg hv, if_pos hm1, Nat.sub_self, card_eq_zero, filter_eq_empty_iff]
          intro y _ hy; exact h2 (by linear_combination hm1 - (by have := (isSquare_iff hrc hv).mp ⟨y, by rw [← sq, hy]⟩; rwa [hdv] at this : v ^ h = 1))
    have hNs : (univ.filter (fun q : F × F ↦ q.2 ^ 2 = q.1 ^ 3 + A * q.1 + B)).card = ∑ x : F, (2 - m x) := by
      rw [card_filter, Fintype.sum_prod_type]
      exact sum_congr rfl fun x _ ↦ by rw [← card_filter, ← hsq (f.eval x)]; simp [f]
    have hs2 : (∑ x : F, (2 - m x)) + ∑ x : F, m x = 2 * p := by
      rw [← sum_add_distrib, sum_congr rfl fun x _ ↦ Nat.sub_add_cancel (hm x), sum_const, card_univ, hc, smul_eq_mul, mul_comm]
    dsimp only [N]; rw [hNs]; omega
  let c : ℤ := (p : ℤ) + 1 - (N : ℤ); let Q (n : ℤ) : ℤ := (pdeg (Φ + n • I) : ℤ) - (n ^ 2 + c * n + (p : ℤ))
  have hQr (n : ℤ) : Q (n + 1) + Q (n - 1) = 2 * Q n := by
    have h1 : (pdeg (Φ + n • I + I) : ℤ) + (pdeg (Φ + n • I - I) : ℤ) = 2 * (pdeg (Φ + n • I) : ℤ) + 2 := by
      exact_mod_cast para h2 hΔ (Φ + n • I)
    dsimp only [Q]
    rw [show Φ + (n + 1) • I = Φ + n • I + I by rw [add_zsmul, one_zsmul, add_assoc],
      show Φ + (n - 1) • I = Φ + n • I - I by rw [sub_zsmul, one_zsmul]; abel]; linarith
  have hQz (n : ℤ) : Q n = 0 ∧ Q (n - 1) = 0 := by
    induction n using Int.induction_on with
    | zero => exact ⟨by simp [Q, hpΦ], by dsimp only [Q, c]; rw [show (0 : ℤ) - 1 = -1 by rfl, neg_one_zsmul, ← sub_eq_add_neg, hpΦI]; ring⟩
    | succ k ih => exact ⟨by linarith [hQr k], by simpa using ih.1⟩
    | pred k ih => exact ⟨ih.2, by have h2 := hQr (-(k : ℤ) - 1); rw [show (-(k : ℤ) - 1) + 1 = -(k : ℤ) by ring] at h2; linarith [ih.1, ih.2]⟩
  let q := c / 2
  have hnq : 0 ≤ (-q) ^ 2 + c * (-q) + (p : ℤ) := by
    have := (hQz (-q)).1; dsimp only [Q] at this; linarith [Nat.cast_nonneg (α := ℤ) (pdeg (Φ + (-q) • I))]
  change c ^ 2 ≤ 4 * (p : ℤ)
  rcases (by omega : c = 2 * q ∨ c = 2 * q + 1) with hc0 | hc1
  · rw [hc0] at hnq ⊢; nlinarith
  · have hle : c ^ 2 ≤ 4 * (p : ℤ) + 1 := by rw [hc1] at hnq ⊢; nlinarith
    by_contra hgt
    have hpq : (p : ℤ) = q * (q + 1) := by
      have hsq : c ^ 2 = 4 * (p : ℤ) + 1 := by omega
      rw [hc1] at hsq; nlinarith
    have := (hp.eq_one_or_self_of_dvd 2 (Int.ofNat_dvd.mp (by
      rcases Int.even_or_odd q with ⟨k, hq⟩ | ⟨k, hq⟩ <;>
        [exact ⟨k * (2 * k + 1), by rw [hpq, hq]; ring⟩; exact ⟨(2 * k + 1) * (k + 1), by rw [hpq, hq]; ring⟩] : (2 : ℤ) ∣ p))).resolve_left (by decide)
    omega

end ManinHasse

section PrimeBoundAll

open Polynomial

lemma card_le_2q {F : Type*} [Field F] [Finite F] (W : Affine F) :
    1 ≤ Nat.card W.Point ∧ Nat.card W.Point ≤ 2 * Nat.card F + 1 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F; let N := univ.filter (fun p : F × F ↦ W.Nonsingular p.1 p.2)
  let e : W.Point ≃ Option N :=
    { toFun := fun | .zero => none | .some x y h => some ⟨(x, y), mem_filter.mpr ⟨mem_univ _, h⟩⟩
      invFun := fun | none => .zero | some ⟨(x, y), h⟩ => .some x y (mem_filter.mp h).2
      left_inv := fun | .zero => rfl | .some _ _ _ => rfl
      right_inv := fun | none => rfl | some ⟨⟨_, _⟩, _⟩ => rfl }
  have hc : Nat.card W.Point = 1 + N.card := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_coe, add_comm]
  suffices N.card ≤ 2 * Fintype.card F by rw [hc, Nat.card_eq_fintype_card]; omega
  rw [show N.card = ∑ x : F, (univ.filter (fun y : F ↦ W.Nonsingular x y)).card by
    rw [card_filter, Fintype.sum_prod_type]; simp_rw [← card_filter]]
  refine (sum_le_sum fun x _ ↦ ?_).trans (by rw [sum_const, card_univ, smul_eq_mul, mul_comm])
  let q : F[X] := X ^ 2 + C (W.a₁ * x + W.a₃) * X - C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
  have hqd : q.natDegree = 2 := by dsimp only [q]; compute_degree!
  exact (card_le_card fun y hy ↦ by
    rw [Multiset.mem_toFinset, mem_roots (fun h0 ↦ by rw [h0, natDegree_zero] at hqd; omega), IsRoot]
    have he := (W.equation_iff x y).mp (mem_filter.mp hy).2.1
    simp only [q, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C]; linear_combination he).trans
    ((Multiset.toFinset_card_le _).trans ((card_roots' q).trans hqd.le))

lemma hasse_p {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p : ℕ}
    (hp : p.Prime) (hc : Fintype.card F = p) (W : Affine F) [W.IsElliptic] :
    |(((p : ℤ) + 1 - Nat.card W.Point : ℤ) : ℝ)| ≤ 2 * √(p : ℝ) := by
  suffices hsq : ((p : ℤ) + 1 - (Nat.card W.Point : ℤ)) ^ 2 ≤ 4 * (p : ℤ) by
    have hR : (((p : ℤ) + 1 - (Nat.card W.Point : ℤ) : ℤ) : ℝ) ^ 2 ≤ (2 * √(p : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]; norm_num; exact_mod_cast hsq
    rw [abs_le]; constructor <;> nlinarith [Real.sqrt_nonneg p]
  by_cases hp5 : 5 ≤ p
  · have : CharP F p := by
      have hp0 : (p : F) = 0 := by rw [← hc, ← nsmul_one]; exact card_nsmul_eq_zero
      refine ⟨fun n ↦ ⟨fun hn ↦ by_contra fun hnd ↦ ?_, fun ⟨k, hk⟩ ↦ by rw [hk, Nat.cast_mul, hp0, zero_mul]⟩⟩
      have hb := Nat.gcd_eq_gcd_ab p n; rw [(hp.coprime_iff_not_dvd.mpr hnd).gcd_eq_one] at hb
      simpa [hp0, hn] using congrArg (Int.cast (R := F)) hb
    obtain ⟨A, B, hΔ, hN⟩ := shortW_card hp5 W; rw [hN]; exact short_hasse hp hc hp5 A B hΔ
  · have hpt := card_le_2q W; rw [Nat.card_eq_fintype_card (α := F), hc] at hpt
    have h1 : (1 : ℤ) ≤ Nat.card W.Point := by exact_mod_cast hpt.1
    have h2 : (Nat.card W.Point : ℤ) ≤ 2 * p + 1 := by exact_mod_cast hpt.2
    have := hp.two_le
    rcases (by omega : p = 2 ∨ p = 3 ∨ p = 4) with rfl | rfl | rfl <;> [skip; skip; exact absurd hp (by decide)]
    all_goals (norm_num at h2 ⊢; nlinarith)

end PrimeBoundAll

section LocalPowerSeriesBound

open PowerSeries

lemma inv_bound (a b : ℤ) (R : ℝ)
    (hroots : ∃ α β : ℂ, α + β = (a : ℂ) ∧ α * β = (b : ℂ) ∧ ‖α‖ ≤ R ∧ ‖β‖ ≤ R) :
    let P : Polynomial ℤ := 1 - Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2
    let g : PowerSeries ℤ := invOfUnit (P : PowerSeries ℤ) 1
    g.constantCoeff = 1 ∧ ∀ k : ℕ, |(g.coeff k : ℝ)| ≤ ((k + 1 : ℕ) : ℝ) * R ^ k := by
  intro P g; let P' : PowerSeries ℤ := P
  have hP0 : constantCoeff P' = 1 := by simp [P', P]
  have hmul : P' * g = 1 := mul_invOfUnit P' 1 hP0
  obtain ⟨α, β, hs, hp, hα, hβ⟩ := hroots; have hR : 0 ≤ R := (norm_nonneg α).trans hα
  let fC := Int.castRingHom ℂ; let G (c : ℂ) : PowerSeries ℂ := PowerSeries.mk (c ^ ·)
  have h1 (c : ℂ) : (1 - C c * X) * G c = 1 := by
    ext k; rcases k with _ | k
    · simp [G, sub_mul]
    · rw [sub_mul, one_mul, mul_assoc, map_sub, coeff_mk, coeff_C_mul, coeff_succ_X_mul, coeff_mk, coeff_one]; simp [pow_succ']
  have hPm : map fC P' = (1 - C α * X) * (1 - C β * X) := by
    rw [show P' = 1 - C a * X + C b * X ^ 2 by
      simp only [P', P, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
        Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X],
      map_add, map_sub, map_one, map_mul, map_mul, map_pow, map_C, map_C, map_X]
    change 1 - C (a : ℂ) * X + C (b : ℂ) * X ^ 2 = _; rw [← hs, ← hp, map_add, map_mul]; ring
  have hG : map fC g = G α * G β := by
    rw [← one_mul (map fC g), ← show map fC P' * (G α * G β) = 1 by
        rw [hPm, show (1 - C α * X) * (1 - C β * X) * (G α * G β) = ((1 - C α * X) * G α) * ((1 - C β * X) * G β) by ring, h1, h1, mul_one],
      mul_comm (map fC _), mul_assoc, ← map_mul, hmul, map_one, mul_one]
  refine ⟨by have h := congrArg constantCoeff hmul; rwa [map_mul, hP0, one_mul, map_one] at h, fun k ↦ ?_⟩
  rw [show |(g.coeff k : ℝ)| = ‖(g.coeff k : ℂ)‖ from (Complex.norm_intCast _).symm,
    show (g.coeff k : ℂ) = (map fC g).coeff k by rw [coeff_map]; rfl, hG, coeff_mul]
  let A := HasAntidiagonal.antidiagonal k
  refine (norm_sum_le A _).trans ((sum_le_sum fun x hx ↦ ?_).trans (by rw [sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]))
  simp only [G, coeff_mk, norm_mul, norm_pow]; rw [← HasAntidiagonal.mem_antidiagonal.mp hx, pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hα _) (pow_le_pow_left₀ (norm_nonneg _) hβ _) (by positivity) (by positivity)

lemma hasse_roots (a : ℤ) (p : ℕ) (ha : |(a : ℝ)| ≤ 2 * √(p : ℝ)) :
    ∃ α β : ℂ, α + β = (a : ℂ) ∧ α * β = ((p : ℤ) : ℂ) ∧ ‖α‖ ≤ √(p : ℝ) ∧ ‖β‖ ≤ √(p : ℝ) := by
  have hD : 0 ≤ 4 * (p : ℝ) - (a : ℝ) ^ 2 := by
    have := sq_le_sq' (by linarith [abs_nonneg (a : ℝ), Real.sqrt_nonneg p]) ha
    rw [sq_abs, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)] at this; linarith
  let z : ℂ := ⟨(a : ℝ) / 2, √(4 * (p : ℝ) - (a : ℝ) ^ 2) / 2⟩
  have hn : Complex.normSq z = (p : ℝ) := by rw [Complex.normSq_mk]; nlinarith [Real.mul_self_sqrt hD]
  have hz : ‖z‖ = √(p : ℝ) := by rw [Complex.norm_def, hn]
  exact ⟨z, starRingEnd ℂ z, by rw [Complex.add_conj]; simp [z]; ring, by rw [Complex.mul_conj, hn]; simp,
    hz.le, by rw [Complex.norm_conj]; exact hz.le⟩

end LocalPowerSeriesBound

section RatLFunction

open NumberField IsDedekindDomain HeightOneSpectrum ArithmeticFunction
open IsLocalRing (ResidueField residue residue_surjective residue_eq_zero_iff mem_maximalIdeal)
open WeierstrassCurve (LFunction localEulerFactor localPowerSeries localPolynomial
  hasGoodReduction_iff_isElliptic_reduction)
open adicCompletionIntegers (isUnit_iff_valued_eq_one)
open Ideal (absNorm span mem_span_singleton absNorm_apply)
open Ideal.Quotient (eq_zero_iff_mem)
open Nat (divisors primeFactors mem_primeFactors card_congr card_eq_fintype_card)

abbrev Pℚ := HeightOneSpectrum (𝓞 ℚ)

lemma res_card (v : Pℚ) : Nat.card (ResidueField (v.adicCompletionIntegers ℚ)) = absNorm v.asIdeal := by
  let Kv := v.adicCompletion ℚ; let Ov := v.adicCompletionIntegers ℚ
  let iO := algebraMap (𝓞 ℚ) ℚ; let iK := algebraMap ℚ Kv
  have hK (k : ℚ) : Valued.v (iK k) = v.valuation ℚ k := v.valuedAdicCompletion_eq_valuation' k
  let f := (residue Ov).comp (algebraMap (𝓞 ℚ) Ov)
  have hk : RingHom.ker f = v.asIdeal := by
    ext r; simp only [RingHom.mem_ker, f, RingHom.coe_comp, Function.comp_apply, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff]
    rw [isUnit_iff_valued_eq_one, algebraMap_adicCompletionIntegers_apply]
    change Valued.v (iK (iO r)) ≠ 1 ↔ _; rw [hK, valuation_of_algebraMap, ← intValuation_lt_one_iff_mem]
    exact ⟨fun h ↦ lt_of_le_of_ne (v.intValuation_le_one r) h, ne_of_lt⟩
  have hs : Function.Surjective f := fun y ↦ by
    obtain ⟨x, rfl⟩ := residue_surjective y
    obtain ⟨z, hz⟩ := (denseRange_algebraMap ℚ v).exists_mem_open
      (by convert (Valued.isOpen_ball (R := Kv) 1).preimage (continuous_sub_right x.1); ext; simp; rfl :
        IsOpen {u : Kv | Valued.v (u - x.1) < 1}) ⟨x.1, by simp [Kv]⟩
    have hz : Valued.v (iK z - x.1) < 1 := hz
    obtain ⟨a, b, hb, hq⟩ : z ∈ v.valuationSubringAtPrime ℚ := by
      rw [valuationSubringAtPrime_eq_valuationSubring]; change v.valuation ℚ z ≤ 1
      rw [← hK, show iK z = (iK z - x.1) + x.1 by ring]; exact (map_add_le_max Valued.v _ _).trans (max_le hz.le x.2)
    have : v.asIdeal.IsMaximal := v.isMaximal; let _ : Field (𝓞 ℚ ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    obtain ⟨b', hb'⟩ := Ideal.Quotient.mk_surjective (Ideal.Quotient.mk v.asIdeal b)⁻¹
    refine ⟨a * b', ?_⟩
    change residue _ (algebraMap (𝓞 ℚ) Ov (a * b')) = residue _ x
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_valued_eq_one]
    apply ne_of_lt; change Valued.v (iK (iO (a * b')) - x.1) < 1
    rw [show iK (iO (a * b')) - x.1 = iK (iO (a * b') - z) + (iK z - x.1) by rw [map_sub]; ring]
    refine (map_add_le_max Valued.v _ _).trans_lt (max_lt ?_ hz)
    rw [hK]
    have hb0 : iO b ≠ 0 := fun h ↦ hb (by have : b = 0 := FaithfulSMul.algebraMap_injective (𝓞 ℚ) ℚ (by simpa [iO] using h); rw [this]; exact v.asIdeal.zero_mem)
    rw [show iO (a * b') - z = iO (a * (b * b' - 1)) / iO b by
        rw [show z = iO a / iO b by simpa [iO, div_eq_mul_inv] using hq, map_mul, map_mul, map_sub, map_mul, map_one]; field_simp [hb0],
      map_div₀, valuation_of_algebraMap, valuation_of_algebraMap, v.intValuation_eq_one_iff.mpr hb, div_one, intValuation_lt_one_iff_mem]
    exact v.asIdeal.mul_mem_left a (by rw [← eq_zero_iff_mem, map_sub, map_mul, map_one, hb', mul_inv_cancel₀ (by rwa [ne_eq, eq_zero_iff_mem]), sub_self])
  rw [← card_congr (RingHom.quotientKerEquivOfSurjective hs).toEquiv, hk, absNorm_apply, Submodule.cardQuot_apply]

lemma norm_prime_inj : (∀ v : Pℚ, (absNorm v.asIdeal).Prime) ∧ Function.Injective (fun v : Pℚ ↦ absNorm v.asIdeal) := by
  let e := Rat.ringOfIntegersEquiv
  have hv (v : Pℚ) : (absNorm v.asIdeal).Prime ∧ v.asIdeal = span {(absNorm v.asIdeal : 𝓞 ℚ)} := by
    let I := v.asIdeal.map e.toRingHom
    have hM (x : 𝓞 ℚ) : x ∈ v.asIdeal ↔ e x ∈ I := by
      simp only [I, Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
      exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, h⟩ ↦ e.injective h ▸ hy⟩
    have hIc : I = v.asIdeal.comap e.symm.toRingHom := by
      ext z; rw [Ideal.mem_comap]; change z ∈ I ↔ e.symm z ∈ v.asIdeal; rw [hM, e.apply_symm_apply]
    obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal I; change I = span {g} at hg
    have hg0 : g ≠ 0 := fun h0 ↦ v.ne_bot <| eq_bot_iff.mpr fun x hx ↦ by
      have h1 : e x ∈ span {(0 : ℤ)} := h0 ▸ hg ▸ (hM x).mp hx
      rw [Ideal.span_singleton_zero, Ideal.mem_bot] at h1; exact Ideal.mem_bot.mpr (e.injective (by simpa using h1))
    have hp : g.natAbs.Prime := Int.prime_iff_natAbs_prime.mp ((Ideal.span_singleton_prime hg0).mp (hg ▸ hIc ▸ v.isPrime.comap e.symm.toRingHom))
    have hI : I = span {(g.natAbs : ℤ)} := by rcases Int.natAbs_eq g with h | h <;> rw [hg, h] <;> simp
    have hc : absNorm v.asIdeal = g.natAbs := by
      rw [absNorm_apply, Submodule.cardQuot_apply, card_congr (Ideal.quotientEquiv v.asIdeal I e rfl).toEquiv, hI,
        card_congr (Int.quotientSpanNatEquivZMod g.natAbs).toEquiv, Nat.card_zmod]
    refine ⟨hc ▸ hp, ?_⟩
    ext x; rw [hM, hI, hc, mem_span_singleton, mem_span_singleton]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨e.symm k, e.injective (by simpa using hk)⟩, fun ⟨k, hk⟩ ↦ ⟨e k, by simpa using congrArg e hk⟩⟩
  exact ⟨fun v ↦ (hv v).1, fun v₁ v₂ h ↦ by dsimp only at h; exact HeightOneSpectrum.ext (by rw [(hv v₁).2, (hv v₂).2, h])⟩

lemma prod_abs_le {ι : Type*} (S : Finset ι) (f : ι → ArithmeticFunction ℤ) (g : ι → ArithmeticFunction ℝ)
    (hfg : ∀ i n, |(f i n : ℝ)| ≤ g i n) : ∀ n, |((∏ i ∈ S, f i) n : ℝ)| ≤ (∏ i ∈ S, g i) n := by
  classical
  induction S using Finset.induction_on with
  | empty => intro n; simp only [prod_empty, one_apply]; split_ifs <;> simp
  | @insert a T ha ih =>
    intro n; rw [prod_insert ha, prod_insert ha, mul_apply, mul_apply, Int.cast_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ ↦ ?_)
    rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (hfg a x.1) (ih x.2) (abs_nonneg _) ((abs_nonneg _).trans (hfg a x.1))

lemma sqrt_pow (x : ℝ) (hx : 0 ≤ x) (k : ℕ) : √(x ^ k) = (√x) ^ k := by
  induction k with | zero => simp | succ k ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hx k), ih, pow_succ]

theorem lfunction_le_divisors_sqrt
    (E : Affine ℚ) [E.IsElliptic] (n : ℕ) (hn : n ≠ 0) :
    ‖(E.LFunction n : ℂ)‖ ≤ ((divisors n).card : ℝ) * √(n : ℝ) := by
  classical
  let q (v : Pℚ) := absNorm v.asIdeal
  let ps (v : Pℚ) := (E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)
  let ef (v : Pℚ) := ofPowerSeries (q v) (ps v)
  have hqp := norm_prime_inj.1; have hqi := norm_prime_inj.2
  have hps (v : Pℚ) : (ps v).constantCoeff = 1 ∧ ∀ k : ℕ, |((ps v).coeff k : ℝ)| ≤ ((k + 1 : ℕ) : ℝ) * (√(q v : ℝ)) ^ k := by
    let Ov := v.adicCompletionIntegers ℚ; let RF := ResidueField Ov
    have hc := res_card v; have hp := hqp v
    have h1 : (1 : ℝ) ≤ √(q v : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hp.one_lt.le)
    have hb (c : ℤ) (h : |(c : ℝ)| ≤ √(q v : ℝ)) :=
      inv_bound c 0 (√(q v : ℝ)) ⟨c, 0, by simp, by simp, by simpa using h, by simp [Real.sqrt_nonneg]⟩
    dsimp only [ps, localPowerSeries, localPolynomial]
    split_ifs with hg hsp hm
    · let W' := (E.baseChange (v.adicCompletion ℚ)).minimal Ov
      have : W'.IsMinimal Ov := hg.toIsMinimal
      have : (W'.reduction Ov).IsElliptic := (hasGoodReduction_iff_isElliptic_reduction (R := Ov) (W := W')).mp hg
      have : Finite RF := Nat.finite_of_card_ne_zero (by rw [hc]; exact hp.ne_zero)
      let _ : Fintype RF := Fintype.ofFinite RF
      rw [show (Nat.card RF : ℤ) = (q v : ℤ) by exact_mod_cast hc]
      exact inv_bound _ (q v : ℤ) (√(q v : ℝ))
        (hasse_roots _ (q v) (hasse_p hp (by rwa [← card_eq_fintype_card]) (W'.reduction Ov).toAffine))
    · simpa using hb 1 (by simpa using h1)
    · simpa [sub_neg_eq_add] using hb (-1) (by simpa using h1)
    · simpa using hb 0 (by simp [Real.sqrt_nonneg])
  have : Northcott q :=
    ⟨fun B ↦ Set.Finite.of_finite_image ((Ideal.finite_setOfPred_absNorm_le B).subset fun _ ⟨_, hv, hI⟩ ↦ hI ▸ hv)
      fun _ _ _ _ h ↦ HeightOneSpectrum.ext h⟩
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp (tendsTo_eulerProduct_ofPowerSeries q ps (fun v ↦ (hps v).1) n)
  let M (v : Pℚ) : ArithmeticFunction ℝ := ofPowerSeries (q v) (PowerSeries.mk fun k ↦ ((k + 1 : ℕ) : ℝ) * (√(q v : ℝ)) ^ k)
  let D (m : ℕ) : ℝ := ((divisors m).card : ℝ) * √(m : ℝ)
  have hMb (v : Pℚ) (m : ℕ) : |(ef v m : ℝ)| ≤ M v m := by
    set p := q v; have hp1 : 1 < p := (hqp v).one_lt
    dsimp only [ef, M]; rw [ofPowerSeries_apply hp1, ofPowerSeries_apply hp1]
    by_cases hm : ∃ k, p ^ k = m
    · obtain ⟨k, rfl⟩ := hm; simpa [(Nat.pow_right_injective hp1).extend_apply] using (hps v).2 k
    · simp [Function.extend_apply' _ _ _ hm]
  have hMp (T : Finset Pℚ) (m : ℕ) : (∏ v ∈ T, M v) m = if primeFactors m ⊆ T.image q then D m else 0 := by
    induction T using Finset.induction_on generalizing m with
    | empty => rw [prod_empty, one_apply]; by_cases hm : m = 0 <;> by_cases h1 : m = 1 <;> simp [D, hm, h1, Nat.primeFactors_eq_empty]
    | @insert v₀ T hv₀ ih =>
      rw [prod_insert hv₀, mul_apply]; set p₀ := q v₀; have hp₀ : p₀.Prime := hqp v₀
      have hnt : p₀ ∉ T.image q := fun hm ↦ by obtain ⟨v, hv, hqv⟩ := mem_image.mp hm; exact hv₀ (hqi hqv ▸ hv)
      by_cases hm0 : m = 0
      · subst hm0; simp [D]
      · let k := m.factorization p₀; let a := p₀ ^ k; let b := m / a
        have hab : a * b = m := Nat.mul_div_cancel' (Nat.ordProj_dvd m p₀)
        have hnd : ¬ p₀ ∣ b := fun hpb ↦ by
          have := (hp₀.pow_dvd_iff_le_factorization hm0).mp (by rw [← hab, pow_succ]; exact mul_dvd_mul_left a hpb); omega
        have hc : Nat.Coprime a b := (hp₀.coprime_iff_not_dvd.mpr hnd).pow_left k
        rw [Finset.sum_eq_single (a, b) (fun x hx hne ↦ by
          rw [ih x.2]; split_ifs with hx2
          · dsimp only [M]; rw [ofPowerSeries_apply hp₀.one_lt]
            by_cases hex : ∃ j, p₀ ^ j = x.1
            · exfalso; obtain ⟨j, hj⟩ := hex; have hm' := (Nat.mem_divisorsAntidiagonal.mp hx).1
              have h20 : x.2 ≠ 0 := fun h0 ↦ hm0 (by rw [← hm', h0, mul_zero])
              have hjk : j = k := by
                have h1 := congrArg (·.factorization p₀) hm'
                rw [Nat.factorization_mul (hj ▸ pow_ne_zero j hp₀.ne_zero) h20, Finsupp.add_apply, ← hj,
                  hp₀.factorization_pow, Finsupp.single_eq_same,
                  Nat.factorization_eq_zero_of_not_dvd (fun h ↦ hnt (hx2 (mem_primeFactors.mpr ⟨hp₀, h, h20⟩))), add_zero] at h1
                exact h1
              exact hne (Prod.ext (by rw [← hj, hjk]) (mul_left_cancel₀ (pow_ne_zero k hp₀.ne_zero) (by rw [hab, ← hm', ← hj, hjk])))
            · simp [Function.extend_apply' _ _ _ hex]
          · rw [mul_zero]) (fun h ↦ (h (Nat.mem_divisorsAntidiagonal.mpr ⟨hab, hm0⟩)).elim), ih b]
        have hif : primeFactors b ⊆ T.image q ↔ primeFactors m ⊆ (insert v₀ T).image q := by
          rw [← hab, hc.primeFactors_mul, image_insert, union_subset_iff]
          exact ⟨fun h ↦ ⟨by by_cases hk : k = 0 <;> [simp [a, hk]; simp [a, Nat.primeFactors_prime_pow hk hp₀, p₀]], h.trans (subset_insert _ _)⟩,
            fun ⟨_, hb⟩ p hp ↦ (mem_insert.mp (hb hp)).resolve_left fun h ↦ hnd (by change q v₀ ∣ b; rw [← h]; exact (mem_primeFactors.mp hp).2.1)⟩
        split_ifs with h1 h2 h2
        · dsimp only [M, D]
          rw [ofPowerSeries_apply_pow hp₀.one_lt, PowerSeries.coeff_mk, ← hab, hc.card_divisors_mul,
            Nat.divisors_prime_pow hp₀, card_map, card_range, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
            Real.sqrt_mul (by positivity), sqrt_pow _ (Nat.cast_nonneg _) k]; ring
        · exact (h2 (hif.mp h1)).elim
        · exact (h1 (hif.mpr h2)).elim
        · rw [mul_zero]
  rw [show ‖(E.LFunction n : ℂ)‖ = |(E.LFunction n : ℝ)| from Complex.norm_intCast _,
    show E.LFunction n = (∏ v ∈ S, ef v) n by
      rw [show E.LFunction = eulerProduct ef by dsimp only [LFunction, localEulerFactor, ef, q, ps]; congr 1; ext v; rw [res_card v]]
      exact (hS S le_rfl).symm]
  refine (prod_abs_le S ef M hMb n).trans ?_
  rw [hMp S n]; split_ifs
  · rfl
  · positivity

end RatLFunction

end OMA_ExactHasse

namespace OMA_HWAnalytic

theorem analyticOnNhd_LSeries (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    AnalyticOnNhd ℂ E.LSeries {s : ℂ | (3 / 2 : ℝ) < s.re} := by
  have hab : LSeries.abscissaOfAbsConv (Int.cast ∘ ⇑E.LFunction) ≤ ((3 / 2 : ℝ) : EReal) := by
    refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy => ?_
    have hz : LSeriesSummable (fun _ => (1 : ℂ)) (((y - 1 / 2 : ℝ) : ℂ)) :=
      LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun _ _ => by simp) (by simp; linarith)
    have hconv := hz.convolution hz
    refine Summable.of_norm_bounded hconv.norm fun n => ?_
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq]; split_ifs with hn
    · rfl
    · have hbn : ‖(E.LFunction n : ℂ)‖ ≤ ((Nat.divisors n).card : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
        simpa [Real.sqrt_eq_rpow] using OMA_ExactHasse.lfunction_le_divisors_sqrt E.toAffine n hn
      have hc : LSeries.convolution (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ)) n = ((Nat.divisors n).card : ℂ) := by
        simp [LSeries.convolution_def, Nat.sum_divisorsAntidiagonal (f := fun _ _ => (1 : ℂ))]
      rw [hc, Complex.norm_natCast, Complex.ofReal_re, Complex.ofReal_re]
      have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc ‖((Int.cast ∘ ⇑E.LFunction) n : ℂ)‖ * (n : ℝ) ^ (y - 1 / 2)
          ≤ (((Nat.divisors n).card : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) * (n : ℝ) ^ (y - 1 / 2) :=
            mul_le_mul_of_nonneg_right hbn (by positivity)
        _ = ((Nat.divisors n).card : ℝ) * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (y - 1 / 2)) := by ring
        _ = ((Nat.divisors n).card : ℝ) * (n : ℝ) ^ y := by rw [← Real.rpow_add hn0]; ring_nf
  exact (LSeries_analyticOnNhd _).mono fun s hs => lt_of_le_of_lt hab (EReal.coe_lt_coe_iff.mpr hs)

end OMA_HWAnalytic

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1.H2 :=
  fun E _ => OMA_HWAnalytic.analyticOnNhd_LSeries E
