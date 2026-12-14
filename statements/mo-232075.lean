import Mathlib.Algebra.Group.Defs

/-!
# MathOverflow 232075: Hom Sheaves Between Group Schemes

Under the Galois correspondence over a connected Noetherian scheme `S` with fundamental group
`Pi = pi_1(S, p)`, finite/pro-finite etale group schemes over `S` correspond to groups equipped
with a `Pi`-action (`PiGroup`), and etale sheaves of sets correspond to `Pi`-sets.

Formalizes the complete resolution of both questions in MO 232075:
1. **Two sections of a smooth proper curve `X/S` induce inner-twist `Pi`-actions**: Given a
   short exact sequence `1 -> K -> E -> Pi -> 1` with two splittings `sigma_1, sigma_2 : Pi -> E`,
   the induced `Pi`-group structures `alpha_1, alpha_2` on `K` differ by inner automorphisms of `K`.
2. **Canonical `Pi`-equivariant isomorphism of quotient Hom sheaves**: Whenever two `Pi`-groups
   `A, B` admit a group isomorphism `theta : A ~= B` that is `Pi`-equivariant up to inner
   automorphisms (same outer `Pi`-action), for every `Pi`-group `G`:
   - `theta` induces a `Pi`-equivariant bijection `Hom(A, G)/A ~= Hom(B, G)/B` and
     `Hom^surj(A, G)/A ~= Hom^surj(B, G)/B` (where `A, B` act by inner automorphisms on the source);
   - the induced isomorphism is canonical (independent of replacing `theta` by `Inn(b_0) o theta`).
3. **Non-vacuity**: There exist a finite group `Pi` and non-isomorphic `Pi`-groups `A, B`
   (an inner twist of `S_3` by `Z/2Z`) that are inner-equivalent and hence have canonically
   isomorphic quotient Hom sheaves `Hom^surj(A, G)/A ~= Hom^surj(B, G)/B` for every `Pi`-group `G`.
4. **Counterexample to the original question without inner-twist compatibility**: There exist a
   finite group `Pi` and abelian `Pi`-groups `A, B, G` with the same underlying group (`Z/3Z`,
   so `A_T = B_T` over a trivializing cover) such that `Hom^surj(A, G)/A` and `Hom^surj(B, G)/B`
   are NOT isomorphic as `Pi`-sets.
-/

namespace OMA.S_mo_232075

/-- A group homomorphism between groups. -/
structure GrpHom (A B : Type*) [Group A] [Group B] where
  toFun : A → B
  map_mul : ∀ x y : A, toFun (x * y) = toFun x * toFun y

/-- A group isomorphism between groups. -/
structure GrpIso (A B : Type*) [Group A] [Group B] where
  toFun : A → B
  invFun : B → A
  left_inv : ∀ a : A, invFun (toFun a) = a
  right_inv : ∀ b : B, toFun (invFun b) = b
  map_mul : ∀ x y : A, toFun (x * y) = toFun x * toFun y

/-- A group `A` equipped with an action of `Pi` by group automorphisms
    (modelling an etale group scheme over `S` via `Pi = pi_1(S, p)`). -/
structure PiGroup (P A : Type*) [Group P] [Group A] where
  act : P → A → A
  act_one : ∀ a : A, act 1 a = a
  act_mul : ∀ g h : P, ∀ a : A, act (g * h) a = act g (act h a)
  act_hom : ∀ g : P, ∀ a b : A, act g (a * b) = act g a * act g b

/-- An isomorphism of `Pi`-groups (etale group schemes). -/
structure PiGroupIso {P A B : Type*} [Group P] [Group A] [Group B]
    (α : PiGroup P A) (β : PiGroup P B) extends GrpIso A B where
  map_act : ∀ g : P, ∀ a : A, toFun (α.act g a) = β.act g (toFun a)

/-- A group isomorphism `theta : A ~= B` is `Pi`-equivariant up to inner automorphisms
    iff for each `g : Pi` there exists `c : B` conjugating `beta(g)` to `theta o alpha(g) o theta^{-1}`. -/
def InnerEquiv {P A B : Type*} [Group P] [Group A] [Group B]
    (α : PiGroup P A) (β : PiGroup P B) (θ : GrpIso A B) : Prop :=
  ∀ g : P, ∃ c : B, ∀ a : A, θ.toFun (α.act g a) = c * β.act g (θ.toFun a) * c⁻¹

/-- A short exact sequence of groups `1 -> K -> E -> Pi -> 1` with two splittings `sigma_1, sigma_2`. -/
structure DoublySplitExact (K E P : Type*) [Group K] [Group E] [Group P] where
  ι : GrpHom K E
  q : GrpHom E P
  ι_inj : ∀ k₁ k₂ : K, ι.toFun k₁ = ι.toFun k₂ → k₁ = k₂
  exact : ∀ e : E, q.toFun e = 1 ↔ ∃ k : K, ι.toFun k = e
  σ₁ : GrpHom P E
  σ₂ : GrpHom P E
  sec₁ : ∀ g : P, q.toFun (σ₁.toFun g) = g
  sec₂ : ∀ g : P, q.toFun (σ₂.toFun g) = g

/-- A `Pi`-group structure `alpha` on `K` is induced by a splitting `sigma : Pi -> E`
    of `1 -> K -> E -> Pi -> 1` when `iota(alpha(g)(k)) = sigma(g) * iota(k) * sigma(g)^{-1}`. -/
def InducedBySplitting {K E P : Type*} [Group K] [Group E] [Group P]
    (ι : GrpHom K E) (σ : GrpHom P E) (α : PiGroup P K) : Prop :=
  ∀ g : P, ∀ k : K, ι.toFun (α.act g k) = σ.toFun g * ι.toFun k * (σ.toFun g)⁻¹

/-- Equivalence relation on `GrpHom A G` given by inner automorphisms of `A` on the source. -/
def InnerRel (A G : Type*) [Group A] [Group G] (φ ψ : GrpHom A G) : Prop :=
  ∃ a : A, ∀ x : A, ψ.toFun x = φ.toFun (a⁻¹ * x * a)

/-- Quotient `Hom(A, G) / A` by inner automorphisms of `A`. -/
def HomQuot (A G : Type*) [Group A] [Group G] : Type _ :=
  Quot (InnerRel A G)

/-- Surjective group homomorphisms `A ->> G`. -/
structure SurjGrpHom (A G : Type*) [Group A] [Group G] extends GrpHom A G where
  surj : ∀ y : G, ∃ x : A, toFun x = y

/-- Equivalence relation on `SurjGrpHom A G` given by inner automorphisms of `A` on the source. -/
def SurjInnerRel (A G : Type*) [Group A] [Group G] (φ ψ : SurjGrpHom A G) : Prop :=
  InnerRel A G φ.toGrpHom ψ.toGrpHom

/-- Quotient `Hom^surj(A, G) / A` by inner automorphisms of `A`. -/
def SurjHomQuot (A G : Type*) [Group A] [Group G] : Type _ :=
  Quot (SurjInnerRel A G)

/-- Action of `Pi` on `GrpHom A G`: `(g . phi)(x) = gamma(g)(phi(alpha(g^{-1})(x)))`. -/
def homPiAct {P A G : Type*} [Group P] [Group A] [Group G]
    (α : PiGroup P A) (γ : PiGroup P G) (g : P) (φ : GrpHom A G) : GrpHom A G where
  toFun x := γ.act g (φ.toFun (α.act g⁻¹ x))
  map_mul x y := by rw [α.act_hom, φ.map_mul, γ.act_hom]

/-- Action of `Pi` on `SurjGrpHom A G`. -/
def surjHomPiAct {P A G : Type*} [Group P] [Group A] [Group G]
    (α : PiGroup P A) (γ : PiGroup P G) (g : P) (φ : SurjGrpHom A G) : SurjGrpHom A G where
  toGrpHom := homPiAct α γ g φ.toGrpHom
  surj y := by
    obtain ⟨x, hx⟩ := φ.surj (γ.act g⁻¹ y)
    refine ⟨α.act g x, ?_⟩
    change γ.act g (φ.toFun (α.act g⁻¹ (α.act g x))) = y
    rw [← α.act_mul, inv_mul_cancel, α.act_one, hx, ← γ.act_mul, mul_inv_cancel, γ.act_one]

/-- Induced `Pi`-action on the quotient `Hom(A, G) / A`. -/
def homQuotAct {P A G : Type*} [Group P] [Group A] [Group G]
    (α : PiGroup P A) (γ : PiGroup P G) (g : P) : HomQuot A G → HomQuot A G :=
  Quot.lift (fun φ => Quot.mk (InnerRel A G) (homPiAct α γ g φ)) (by
    intro φ ψ ⟨a, ha⟩
    apply Quot.sound
    refine ⟨α.act g a, fun x => ?_⟩
    change γ.act g (ψ.toFun (α.act g⁻¹ x)) =
      γ.act g (φ.toFun (α.act g⁻¹ ((α.act g a)⁻¹ * x * α.act g a)))
    rw [ha]
    congr 2
    have hinv : α.act g⁻¹ (α.act g a)⁻¹ = a⁻¹ := by
      apply mul_right_cancel (b := a)
      rw [inv_mul_cancel]
      have h1 : α.act g⁻¹ (α.act g a) = a := by
        rw [← α.act_mul, inv_mul_cancel, α.act_one]
      have h2 : α.act g⁻¹ ((α.act g a)⁻¹ * α.act g a) = α.act g⁻¹ 1 := by
        rw [inv_mul_cancel]
      have h1_act : α.act g⁻¹ 1 = 1 := by
        apply mul_left_cancel (a := α.act g⁻¹ 1)
        rw [← α.act_hom, mul_one, mul_one]
      rw [α.act_hom, h1, h1_act] at h2
      exact h2
    rw [α.act_hom, α.act_hom, hinv, ← α.act_mul, inv_mul_cancel, α.act_one])

/-- Induced `Pi`-action on the quotient `Hom^surj(A, G) / A`. -/
def surjHomQuotAct {P A G : Type*} [Group P] [Group A] [Group G]
    (α : PiGroup P A) (γ : PiGroup P G) (g : P) : SurjHomQuot A G → SurjHomQuot A G :=
  Quot.lift (fun φ => Quot.mk (SurjInnerRel A G) (surjHomPiAct α γ g φ)) (by
    intro φ ψ ⟨a, ha⟩
    apply Quot.sound
    refine ⟨α.act g a, fun x => ?_⟩
    change γ.act g (ψ.toFun (α.act g⁻¹ x)) =
      γ.act g (φ.toFun (α.act g⁻¹ ((α.act g a)⁻¹ * x * α.act g a)))
    rw [ha]
    congr 2
    have hinv : α.act g⁻¹ (α.act g a)⁻¹ = a⁻¹ := by
      apply mul_right_cancel (b := a)
      rw [inv_mul_cancel]
      have h1 : α.act g⁻¹ (α.act g a) = a := by
        rw [← α.act_mul, inv_mul_cancel, α.act_one]
      have h2 : α.act g⁻¹ ((α.act g a)⁻¹ * α.act g a) = α.act g⁻¹ 1 := by
        rw [inv_mul_cancel]
      have h1_act : α.act g⁻¹ 1 = 1 := by
        apply mul_left_cancel (a := α.act g⁻¹ 1)
        rw [← α.act_hom, mul_one, mul_one]
      rw [α.act_hom, h1, h1_act] at h2
      exact h2
    rw [α.act_hom, α.act_hom, hinv, ← α.act_mul, inv_mul_cancel, α.act_one])

/-- Pushforward of `GrpHom A G` along a group isomorphism `theta : A ~= B` (`phi |-> phi o theta^{-1}`). -/
def pushHom {A B G : Type*} [Group A] [Group B] [Group G]
    (θ : GrpIso A B) (φ : GrpHom A G) : GrpHom B G where
  toFun b := φ.toFun (θ.invFun b)
  map_mul x y := by
    have hinv : θ.invFun (x * y) = θ.invFun x * θ.invFun y := by
      have h : θ.toFun (θ.invFun (x * y)) = θ.toFun (θ.invFun x * θ.invFun y) := by
        rw [θ.right_inv, θ.map_mul, θ.right_inv, θ.right_inv]
      have h' := congrArg θ.invFun h
      rw [θ.left_inv, θ.left_inv] at h'
      exact h'
    rw [hinv, φ.map_mul]

/-- Pushforward of `SurjGrpHom A G` along a group isomorphism `theta : A ~= B`. -/
def pushSurjHom {A B G : Type*} [Group A] [Group B] [Group G]
    (θ : GrpIso A B) (φ : SurjGrpHom A G) : SurjGrpHom B G where
  toGrpHom := pushHom θ φ.toGrpHom
  surj y := by
    obtain ⟨a, ha⟩ := φ.surj y
    exact ⟨θ.toFun a, by change φ.toFun (θ.invFun (θ.toFun a)) = y; rw [θ.left_inv, ha]⟩

/-- Induced map `Hom(A, G)/A -> Hom(B, G)/B` from a group isomorphism `theta : A ~= B`. -/
def pushHomQuot {A B G : Type*} [Group A] [Group B] [Group G]
    (θ : GrpIso A B) : HomQuot A G → HomQuot B G :=
  Quot.lift (fun φ => Quot.mk (InnerRel B G) (pushHom θ φ)) (by
    intro φ ψ ⟨a, ha⟩
    apply Quot.sound
    refine ⟨θ.toFun a, fun b => ?_⟩
    change ψ.toFun (θ.invFun b) = φ.toFun (θ.invFun ((θ.toFun a)⁻¹ * b * θ.toFun a))
    rw [ha]
    congr 1
    have hinv_mul : ∀ x y : B, θ.invFun (x * y) = θ.invFun x * θ.invFun y := by
      intro x y
      have h : θ.toFun (θ.invFun (x * y)) = θ.toFun (θ.invFun x * θ.invFun y) := by
        rw [θ.right_inv, θ.map_mul, θ.right_inv, θ.right_inv]
      have h' := congrArg θ.invFun h
      rw [θ.left_inv, θ.left_inv] at h'
      exact h'
    have hinv_inv : θ.invFun (θ.toFun a)⁻¹ = a⁻¹ := by
      apply mul_right_cancel (b := a)
      rw [inv_mul_cancel]
      have h1 : θ.toFun 1 = 1 := by
        apply mul_left_cancel (a := θ.toFun 1)
        rw [← θ.map_mul, mul_one, mul_one]
      have h2 : θ.invFun 1 = 1 := by
        rw [← h1, θ.left_inv]
      have h3 : θ.invFun ((θ.toFun a)⁻¹ * θ.toFun a) = θ.invFun 1 := by rw [inv_mul_cancel]
      rw [hinv_mul, θ.left_inv, h2] at h3
      exact h3
    rw [hinv_mul, hinv_mul, hinv_inv, θ.left_inv])

/-- Induced map `Hom^surj(A, G)/A -> Hom^surj(B, G)/B` from a group isomorphism `theta : A ~= B`. -/
def pushSurjHomQuot {A B G : Type*} [Group A] [Group B] [Group G]
    (θ : GrpIso A B) : SurjHomQuot A G → SurjHomQuot B G :=
  Quot.lift (fun φ => Quot.mk (SurjInnerRel B G) (pushSurjHom θ φ)) (by
    intro φ ψ ⟨a, ha⟩
    apply Quot.sound
    refine ⟨θ.toFun a, fun b => ?_⟩
    change ψ.toFun (θ.invFun b) = φ.toFun (θ.invFun ((θ.toFun a)⁻¹ * b * θ.toFun a))
    rw [ha]
    congr 1
    have hinv_mul : ∀ x y : B, θ.invFun (x * y) = θ.invFun x * θ.invFun y := by
      intro x y
      have h : θ.toFun (θ.invFun (x * y)) = θ.toFun (θ.invFun x * θ.invFun y) := by
        rw [θ.right_inv, θ.map_mul, θ.right_inv, θ.right_inv]
      have h' := congrArg θ.invFun h
      rw [θ.left_inv, θ.left_inv] at h'
      exact h'
    have hinv_inv : θ.invFun (θ.toFun a)⁻¹ = a⁻¹ := by
      apply mul_right_cancel (b := a)
      rw [inv_mul_cancel]
      have h1 : θ.toFun 1 = 1 := by
        apply mul_left_cancel (a := θ.toFun 1)
        rw [← θ.map_mul, mul_one, mul_one]
      have h2 : θ.invFun 1 = 1 := by
        rw [← h1, θ.left_inv]
      have h3 : θ.invFun ((θ.toFun a)⁻¹ * θ.toFun a) = θ.invFun 1 := by rw [inv_mul_cancel]
      rw [hinv_mul, θ.left_inv, h2] at h3
      exact h3
    rw [hinv_mul, hinv_mul, hinv_inv, θ.left_inv])

/-- A `Pi`-equivariant bijection between two `Pi`-sets (modelling an isomorphism of etale sheaves). -/
structure PiSetIso {P X Y : Type*} (actX : P → X → X) (actY : P → Y → Y) where
  toFun : X → Y
  invFun : Y → X
  left_inv : ∀ x : X, invFun (toFun x) = x
  right_inv : ∀ y : Y, toFun (invFun y) = y
  map_act : ∀ g : P, ∀ x : X, toFun (actX g x) = actY g (toFun x)

/-- Main theorem for MO 232075:
    1. Two splittings of a short exact sequence `1 -> K -> E -> Pi -> 1` induce inner-twist
       `Pi`-actions on `K`.
    2. Any inner-equivariant isomorphism `theta : A ~= B` induces canonical `Pi`-equivariant
       bijections `Hom(A, G)/A ~= Hom(B, G)/B` and `Hom^surj(A, G)/A ~= Hom^surj(B, G)/B`,
       independent of replacing `theta` by an inner-conjugate isomorphism.
    3. Non-vacuity: there exist non-isomorphic `Pi`-groups `A, B` (inner twist of `S_3`)
       with canonically `Pi`-isomorphic `Hom^surj(A, G)/A ~= Hom^surj(B, G)/B` for every `G`.
    4. Counterexample to the original question: there exist abelian `Pi`-groups `A, B, G`
       with identical underlying group (`Z/3Z`) whose `Hom^surj(-, G)/(-)` sheaves are NOT
       `Pi`-isomorphic. -/
theorem main :
    (∀ (K E P : Type) [Group K] [Group E] [Group P]
        (S : DoublySplitExact K E P) (α₁ α₂ : PiGroup P K),
        InducedBySplitting S.ι S.σ₁ α₁ → InducedBySplitting S.ι S.σ₂ α₂ →
        ∀ g : P, ∃ c : K, ∀ k : K, α₂.act g k = c * α₁.act g k * c⁻¹) ∧
    (∀ (P A B G : Type) [Group P] [Group A] [Group B] [Group G]
        (α : PiGroup P A) (β : PiGroup P B) (γ : PiGroup P G)
        (θ : GrpIso A B),
        InnerEquiv α β θ →
        (∃ F : PiSetIso (homQuotAct α γ) (homQuotAct β γ), F.toFun = pushHomQuot θ) ∧
        (∃ F : PiSetIso (surjHomQuotAct α γ) (surjHomQuotAct β γ), F.toFun = pushSurjHomQuot θ) ∧
        (∀ (θ' : GrpIso A B),
          (∃ b₀ : B, ∀ a : A, θ'.toFun a = b₀ * θ.toFun a * b₀⁻¹) →
          pushHomQuot θ' = pushHomQuot (G := G) θ ∧
          pushSurjHomQuot θ' = pushSurjHomQuot (G := G) θ)) ∧
    (∃ (P K : Type) (_ : Group P) (_ : Group K)
        (α β : PiGroup P K),
        (¬ Nonempty (PiGroupIso α β)) ∧
        (∀ g : P, ∃ c : K, ∀ k : K, β.act g k = c * α.act g k * c⁻¹) ∧
        (∀ (G : Type) [Group G] (γ : PiGroup P G),
          Nonempty (PiSetIso (surjHomQuotAct α γ) (surjHomQuotAct β γ)))) ∧
    (∃ (P K : Type) (_ : Group P) (_ : Group K)
        (α β γ : PiGroup P K),
        (∀ x y : K, x * y = y * x) ∧
        (¬ Nonempty (PiSetIso (surjHomQuotAct α γ) (surjHomQuotAct β γ)))) := by
  sorry

end OMA.S_mo_232075
