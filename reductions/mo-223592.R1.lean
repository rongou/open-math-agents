import OMAStatements.S_mo_223592

/-!
# Top-level reduction for MathOverflow 223592 (Commutation preserving operators)

We decompose `OMA.S_mo_223592.main` into three independent, classical theorems on unital
`C*`-algebras:

* `H1`: Arens regularity of unital `C*`-algebras (Civin–Yood 1961 / Sherman–Takeda): the first
  Arens product `arensMul Φ Ψ` coincides with the second Arens product
  `f ↦ Ψ (b ↦ Φ (a ↦ f (a * b)))`.
* `H2`: Zero-Lie-product cyclic identity on unital `C*`-algebras
  (Alaminos–Brešar–Extremera–Villena 2017/2019): every continuous bilinear functional
  `φ : A →L[ℂ] StrongDual ℂ A` vanishing on commuting pairs satisfies
  `φ (a * b) c + φ (b * c) a + φ (c * a) b = 0`.
* `H3`: Weak amenability of unital `C*`-algebras (Haagerup 1983): every continuous derivation
  `D : A →L[ℂ] StrongDual ℂ A` into the dual bimodule is inner, i.e.
  `D a b = ω (b * a) - ω (a * b)` for some `ω : StrongDual ℂ A`.

From `H2` and `H3`, every continuous bilinear functional vanishing on commuting pairs factors as
`φ a b = τ (a * b) - τ (b * a)` for some `τ : StrongDual ℂ A`. Applying this to
`φ a b = f (T a * T b) - f (T b * T a)` for each `f : StrongDual ℂ B` and passing to the bidual
via `H1` on both `A` and `B` yields
`arensMul (bidualMap T Φ) (bidualMap T Ψ) f - arensMul (bidualMap T Ψ) (bidualMap T Φ) f =
 arensMul Φ Ψ τ - arensMul Ψ Φ τ`,
which vanishes whenever `arensMul Φ Ψ = arensMul Ψ Φ`.
-/

namespace OMA.R_mo_223592_R1

open OMA.S_mo_223592

/-- Arens regularity of unital `C*`-algebras (Civin–Yood / Sherman–Takeda):
the first Arens product `arensMul Φ Ψ` coincides with the second Arens product
`f ↦ Ψ (b ↦ Φ (a ↦ f (a * b)))`. -/
def H1 : Prop :=
  ∀ (A : Type) [CStarAlgebra A] (Φ Ψ : Bidual A) (f g : StrongDual ℂ A),
    (∀ b : A, g b = Φ (f.comp ((ContinuousLinearMap.mul ℂ A).flip b))) →
    arensMul Φ Ψ f = Ψ g

/-- Zero-Lie-product cyclic identity on unital `C*`-algebras
(Alaminos–Brešar–Extremera–Villena): every continuous bilinear functional
`φ : A →L[ℂ] StrongDual ℂ A` vanishing on commuting pairs satisfies
`φ (a * b) c + φ (b * c) a + φ (c * a) b = 0`. -/
def H2 : Prop :=
  ∀ (A : Type) [CStarAlgebra A] (φ : A →L[ℂ] StrongDual ℂ A),
    (∀ a b : A, a * b = b * a → φ a b = 0) →
    ∀ a b c : A, φ (a * b) c + φ (b * c) a + φ (c * a) b = 0

/-- Weak amenability of unital `C*`-algebras (Haagerup 1983): every continuous
derivation `D : A →L[ℂ] StrongDual ℂ A` into the dual bimodule is inner. -/
def H3 : Prop :=
  ∀ (A : Type) [CStarAlgebra A] (D : A →L[ℂ] StrongDual ℂ A),
    (∀ a b c : A, D (a * b) c = D a (b * c) + D b (c * a)) →
    ∃ ω : StrongDual ℂ A, ∀ a b : A, D a b = ω (b * a) - ω (a * b)

lemma skew_of_comm_zero {A : Type} [CStarAlgebra A]
    (φ : A →L[ℂ] StrongDual ℂ A)
    (hcomm : ∀ a b : A, a * b = b * a → φ a b = 0) :
    ∀ a b : A, φ b a = -φ a b := by
  intro a b
  have hdiag : ∀ x : A, φ x x = 0 := fun x => hcomm x x rfl
  have hsum : φ (a + b) (a + b) = 0 := hdiag (a + b)
  simp only [map_add, add_apply, hdiag, zero_add, add_zero] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

lemma exists_commutator_functional (h2 : H2) (h3 : H3)
    {A : Type} [CStarAlgebra A] (φ : A →L[ℂ] StrongDual ℂ A)
    (hcomm : ∀ a b : A, a * b = b * a → φ a b = 0) :
    ∃ τ : StrongDual ℂ A, ∀ a b : A, φ a b = τ (a * b) - τ (b * a) := by
  have hskew := skew_of_comm_zero φ hcomm
  have hcyc := h2 A φ hcomm
  have hderiv : ∀ a b c : A, φ (a * b) c = φ a (b * c) + φ b (c * a) := by
    intro a b c
    have h := hcyc a b c
    rw [hskew a (b * c), hskew b (c * a)] at h
    linear_combination h
  obtain ⟨ω, hω⟩ := h3 A φ hderiv
  refine ⟨-ω, fun a b => ?_⟩
  simp only [neg_apply, hω a b]
  ring

lemma dualMap_apply {A B : Type}
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    (T : A →L[ℂ] B) (f : StrongDual ℂ B) (a : A) :
    dualMap T f a = f (T a) :=
  rfl

lemma bidualMap_apply {A B : Type}
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    (T : A →L[ℂ] B) (Φ : Bidual A) (f : StrongDual ℂ B) :
    bidualMap T Φ f = Φ (dualMap T f) :=
  rfl

lemma rightActionBidual_apply {A : Type} [CStarAlgebra A]
    (Ψ : Bidual A) (f : StrongDual ℂ A) (a : A) :
    rightActionBidual Ψ f a = Ψ (f.comp (ContinuousLinearMap.mul ℂ A a)) :=
  rfl

lemma arensMul_apply {A : Type} [CStarAlgebra A]
    (Φ Ψ : Bidual A) (f : StrongDual ℂ A) :
    arensMul Φ Ψ f = Φ (rightActionBidual Ψ f) :=
  rfl

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_223592.main := by
  intro h1 h2 h3 A _ B _ T _hbij hcomm Φ Ψ hΦΨ
  ext f
  let L₁ : B →L[ℂ] StrongDual ℂ B :=
    ((ContinuousLinearMap.compL ℂ B (B →L[ℂ] B) (StrongDual ℂ B)).flip
      (ContinuousLinearMap.mul ℂ B)) ((ContinuousLinearMap.compL ℂ B B ℂ) f)
  let L₂ : B →L[ℂ] StrongDual ℂ B :=
    ((ContinuousLinearMap.compL ℂ B (B →L[ℂ] B) (StrongDual ℂ B)).flip
      (ContinuousLinearMap.mul ℂ B).flip) ((ContinuousLinearMap.compL ℂ B B ℂ) f)
  let φ : A →L[ℂ] StrongDual ℂ A :=
    ((dualMap T).comp L₁).comp T - ((dualMap T).comp L₂).comp T
  have hφ_apply : ∀ a b : A, φ a b = f (T a * T b) - f (T b * T a) := by
    intro a b
    rfl
  have hφ_comm : ∀ a b : A, a * b = b * a → φ a b = 0 := by
    intro a b hab
    rw [hφ_apply a b, hcomm a b hab, sub_self]
  obtain ⟨τ, hτ⟩ := exists_commutator_functional h2 h3 φ hφ_comm
  let g1 : StrongDual ℂ A := dualMap T (rightActionBidual (bidualMap T Ψ) f)
  let g2B : StrongDual ℂ B := (bidualMap T Ψ).comp L₂
  let g2 : StrongDual ℂ A := dualMap T g2B
  let g3 : StrongDual ℂ A := rightActionBidual Ψ τ
  let g4 : StrongDual ℂ A :=
    Ψ.comp
      ((((ContinuousLinearMap.compL ℂ A (A →L[ℂ] A) (StrongDual ℂ A)).flip
        (ContinuousLinearMap.mul ℂ A).flip).comp
        (ContinuousLinearMap.compL ℂ A A ℂ)) τ)
  have hg_eq : g1 - g2 = g3 - g4 := by
    ext a
    simp only [sub_apply, g1, g2, g2B, g3, g4, L₂,
      dualMap_apply, rightActionBidual_apply, bidualMap_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.flip_apply]
    rw [← map_sub Ψ, ← map_sub Ψ]
    congr 1
    ext b
    simp only [sub_apply, dualMap_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
      ContinuousLinearMap.flip_apply]
    have h := hτ a b
    rw [hφ_apply a b] at h
    exact h
  have hΦ_eq : Φ g1 - Φ g2 = Φ g3 - Φ g4 := by
    rw [← map_sub Φ, ← map_sub Φ, hg_eq]
  have hterm1 : Φ g1 = arensMul (bidualMap T Φ) (bidualMap T Ψ) f := rfl
  have hterm2 : Φ g2 = arensMul (bidualMap T Ψ) (bidualMap T Φ) f := by
    have hstep : Φ g2 = (bidualMap T Φ) g2B := rfl
    rw [hstep]
    exact (h1 B (bidualMap T Ψ) (bidualMap T Φ) f g2B (fun _ => rfl)).symm
  have hterm3 : Φ g3 = arensMul Φ Ψ τ := rfl
  have hterm4 : Φ g4 = arensMul Ψ Φ τ :=
    (h1 A Ψ Φ τ g4 (fun _ => rfl)).symm
  rw [hterm1, hterm2, hterm3, hterm4, hΦΨ, sub_self] at hΦ_eq
  exact sub_eq_zero.mp hΦ_eq

end OMA.R_mo_223592_R1
