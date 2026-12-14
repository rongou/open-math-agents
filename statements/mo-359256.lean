import Mathlib.Algebra.Lie.Basic

/-!
# Characterisation of (integrable) connections on (trivial) principal bundles (MathOverflow 359256)

This formalization answers all parts of MathOverflow 359256 via both the infinitesimal
Atiyah–Lie–Rinehart framework and the global holonomy classification (Taubes, Theorem 13.2):

1. **Connections on a principal bundle (Atiyah sequence)**: Given an Atiyah short exact sequence
   $0 \to V \xrightarrow{\iota} A \xrightarrow{\pi} T \to 0$ of Lie algebras over a commutative
   ring $R$ and any base connection $s_0 : T \to_R A$, the map $P \mapsto s_0 + \iota \circ P$
   is a bijection between $\mathrm{Hom}_R(T, V)$ ($\mathrm{ad}(P)$-valued $1$-forms) and the
   set of all connections on $A$.
2. **Integrable (flat) connections, Maurer–Cartan equation, and gauge equivalence**:
   A connection $s$ is integrable ($[s(x), s(y)] = s([x, y])$) iff its curvature $F_s$ vanishes.
   Relative to a flat base connection $s_0$, the deformed connection $s_0 + \iota \circ P$
   satisfies the exact curvature identity
   $F_{s_0 + \iota \circ P}(x, y) = \nabla_{s_0}(x)(P(y)) - \nabla_{s_0}(y)(P(x)) - P([x, y]) + [P(x), P(y)]$,
   so it is integrable iff $P$ solves the Maurer–Cartan equation. Moreover, pullback by any
   gauge automorphism $\varphi$ of the Atiyah sequence preserves integrability.
3. **Trivial principal bundle $M \times G$**: For the semidirect product Atiyah algebroid
   $T \ltimes_D V$ of a trivial bundle, $P \mapsto (x \mapsto (x, P(x)))$ gives a canonical
   bijection between $\mathrm{Hom}_R(T, V)$ and all connections, under which integrable
   connections correspond precisely to solutions of the Maurer–Cartan equation
   $D_x(P(y)) - D_y(P(x)) - P([x, y]) + [P(x), P(y)] = 0$.
4. **Global holonomy classification**: For any groups $\Gamma$ (fundamental group) and $G$
   (structure group), isomorphism classes of flat $\Gamma$-equivariant principal $G$-bundles
   are in bijection with conjugacy classes $\mathrm{Hom}(\Gamma, G) / G$.
-/

namespace OMA.S_mo_359256

noncomputable section

/-- An Atiyah short exact sequence `0 → V → A → T → 0` of Lie algebras over a commutative
ring `R`, modeling the Atiyah Lie algebroid of a principal bundle. -/
structure AtiyahSequence (R : Type*) [CommRing R] (T A V : Type*)
    [LieRing T] [LieAlgebra R T] [LieRing A] [LieAlgebra R A]
    [LieRing V] [LieAlgebra R V] where
  /-- Inclusion of the vertical (adjoint) bundle `V ↪ A`. -/
  ι : V →ₗ⁅R⁆ A
  /-- Anchor / projection `A ↠ T`. -/
  π : A →ₗ⁅R⁆ T
  /-- Injectivity of `ι`. -/
  ι_injective : Function.Injective ι
  /-- Surjectivity of `π`. -/
  π_surjective : Function.Surjective π
  /-- Exactness in the middle: `ker(π) = im(ι)`. -/
  exact : ∀ a : A, π a = 0 ↔ ∃ v : V, ι v = a

/-- A connection on an Atiyah sequence is an `R`-linear splitting `s : T →ₗ[R] A` of `π`. -/
abbrev Connection {R T A V : Type*} [CommRing R]
    [LieRing T] [LieAlgebra R T] [LieRing A] [LieAlgebra R A]
    [LieRing V] [LieAlgebra R V]
    (S : AtiyahSequence R T A V) : Type _ :=
  {s : T →ₗ[R] A // ∀ x : T, S.π (s x) = x}

/-- A connection is integrable (flat) iff its horizontal splitting preserves the Lie bracket. -/
def IsIntegrable {R T A V : Type*} [CommRing R]
    [LieRing T] [LieAlgebra R T] [LieRing A] [LieAlgebra R A]
    [LieRing V] [LieAlgebra R V]
    (S : AtiyahSequence R T A V) (s : Connection S) : Prop :=
  ∀ x y : T, ⁅s.1 x, s.1 y⁆ = s.1 ⁅x, y⁆

/-- Curvature `F_s : T → T → V` of a connection `s`, uniquely characterized by
`ι (F_s x y) = ⁅s x, s y⁆ - s ⁅x, y⁆`. -/
def curvature {R T A V : Type*} [CommRing R]
    [LieRing T] [LieAlgebra R T] [LieRing A] [LieAlgebra R A]
    [LieRing V] [LieAlgebra R V]
    (S : AtiyahSequence R T A V) (s : Connection S) (x y : T) : V :=
  Classical.choose ((S.exact (⁅s.1 x, s.1 y⁆ - s.1 ⁅x, y⁆)).mp (by
    rw [map_sub, S.π.map_lie, s.2 x, s.2 y, s.2 ⁅x, y⁆, sub_self]))

/-- Covariant derivative `∇_s(x)(v) ∈ V` induced by a connection `s`, uniquely characterized by
`ι (∇_s x v) = ⁅s x, ι v⁆`. -/
def covariantDeriv {R T A V : Type*} [CommRing R]
    [LieRing T] [LieAlgebra R T] [LieRing A] [LieAlgebra R A]
    [LieRing V] [LieAlgebra R V]
    (S : AtiyahSequence R T A V) (s : Connection S) (x : T) (v : V) : V :=
  Classical.choose ((S.exact ⁅s.1 x, S.ι v⁆).mp (by
    have h0 : S.π (S.ι v) = 0 := (S.exact (S.ι v)).mpr ⟨v, rfl⟩
    rw [S.π.map_lie, h0, lie_zero]))

/-- Affine shift of a base connection `s₀` by an `ad(P)`-valued 1-form `P : T →ₗ[R] V`. -/
def addForm {R T A V : Type*} [CommRing R]
    [LieRing T] [LieAlgebra R T] [LieRing A] [LieAlgebra R A]
    [LieRing V] [LieAlgebra R V]
    (S : AtiyahSequence R T A V) (s₀ : Connection S) (P : T →ₗ[R] V) : Connection S :=
  ⟨s₀.1 + S.ι.toLinearMap.comp P, fun x => by
    have h0 : S.π (S.ι (P x)) = 0 := (S.exact (S.ι (P x))).mpr ⟨P x, rfl⟩
    change S.π (s₀.1 x + S.ι (P x)) = x
    rw [map_add, s₀.2 x, h0, add_zero]⟩

/-- A gauge automorphism of an Atiyah sequence is a Lie algebra automorphism `φ : A ≃ₗ⁅R⁆ A`
covering the identity on `T`. -/
structure GaugeAut {R T A V : Type*} [CommRing R]
    [LieRing T] [LieAlgebra R T] [LieRing A] [LieAlgebra R A]
    [LieRing V] [LieAlgebra R V]
    (S : AtiyahSequence R T A V) where
  /-- Underlying Lie algebra automorphism of `A`. -/
  toEquiv : A ≃ₗ⁅R⁆ A
  /-- Compatibility with the projection `π`. -/
  proj_eq : ∀ a : A, S.π (toEquiv a) = S.π a

/-- Pullback of a connection `s` along a gauge automorphism `φ`. -/
def pullbackConnection {R T A V : Type*} [CommRing R]
    [LieRing T] [LieAlgebra R T] [LieRing A] [LieAlgebra R A]
    [LieRing V] [LieAlgebra R V]
    {S : AtiyahSequence R T A V} (φ : GaugeAut S) (s : Connection S) : Connection S :=
  ⟨(φ.toEquiv.symm : A →ₗ⁅R⁆ A).toLinearMap.comp s.1, fun x => by
    change S.π (φ.toEquiv.symm (s.1 x)) = x
    rw [← φ.proj_eq (φ.toEquiv.symm (s.1 x)), φ.toEquiv.apply_symm_apply, s.2 x]⟩

/-- An action of a Lie algebra `T` on a Lie algebra `V` by derivations (modeling Lie
differentiation of `𝔤`-valued functions on a trivial principal bundle `M × G`). -/
structure LieDerivationAction (R T V : Type*) [CommRing R]
    [LieRing T] [LieAlgebra R T] [LieRing V] [LieAlgebra R V] where
  /-- `R`-bilinear action `D : T →ₗ[R] (V →ₗ[R] V)`. -/
  act : T →ₗ[R] (V →ₗ[R] V)
  /-- Each `D x` is a derivation of the Lie bracket on `V`. -/
  leibniz : ∀ (x : T) (v w : V), act x ⁅v, w⁆ = ⁅act x v, w⁆ + ⁅v, act x w⁆
  /-- Lie homomorphism condition `D ⁅x, y⁆ = [D x, D y]`. -/
  bracket_act : ∀ (x y : T) (v : V), act ⁅x, y⁆ v = act x (act y v) - act y (act x v)

/-- Semidirect product `T ⋉_D V`, the Atiyah Lie algebroid of the trivial bundle `M × G`. -/
def TrivialAtiyah {R T V : Type*} [CommRing R]
    [LieRing T] [LieAlgebra R T] [LieRing V] [LieAlgebra R V]
    (_D : LieDerivationAction R T V) : Type _ :=
  T × V

instance {R T V : Type*} [CommRing R]
    [LieRing T] [LieAlgebra R T] [LieRing V] [LieAlgebra R V]
    (D : LieDerivationAction R T V) : AddCommGroup (TrivialAtiyah D) :=
  inferInstanceAs (AddCommGroup (T × V))

instance {R T V : Type*} [CommRing R]
    [LieRing T] [LieAlgebra R T] [LieRing V] [LieAlgebra R V]
    (D : LieDerivationAction R T V) : Module R (TrivialAtiyah D) :=
  inferInstanceAs (Module R (T × V))

instance {R T V : Type*} [CommRing R]
    [LieRing T] [LieAlgebra R T] [LieRing V] [LieAlgebra R V]
    (D : LieDerivationAction R T V) : Bracket (TrivialAtiyah D) (TrivialAtiyah D) where
  bracket a b := (⁅a.1, b.1⁆, D.act a.1 b.2 - D.act b.1 a.2 + ⁅a.2, b.2⁆)

instance {R T V : Type*} [CommRing R]
    [LieRing T] [LieAlgebra R T] [LieRing V] [LieAlgebra R V]
    (D : LieDerivationAction R T V) : LieRing (TrivialAtiyah D) where
  add_lie a b c := by
    apply Prod.ext
    · exact add_lie a.1 b.1 c.1
    · change D.act (a.1 + b.1) c.2 - D.act c.1 (a.2 + b.2) + ⁅a.2 + b.2, c.2⁆ =
        (D.act a.1 c.2 - D.act c.1 a.2 + ⁅a.2, c.2⁆) +
        (D.act b.1 c.2 - D.act c.1 b.2 + ⁅b.2, c.2⁆)
      simp only [map_add, LinearMap.add_apply, add_lie]
      abel
  lie_add a b c := by
    apply Prod.ext
    · exact lie_add a.1 b.1 c.1
    · change D.act a.1 (b.2 + c.2) - D.act (b.1 + c.1) a.2 + ⁅a.2, b.2 + c.2⁆ =
        (D.act a.1 b.2 - D.act b.1 a.2 + ⁅a.2, b.2⁆) +
        (D.act a.1 c.2 - D.act c.1 a.2 + ⁅a.2, c.2⁆)
      simp only [map_add, LinearMap.add_apply, lie_add]
      abel
  lie_self a := by
    apply Prod.ext
    · exact lie_self a.1
    · change D.act a.1 a.2 - D.act a.1 a.2 + ⁅a.2, a.2⁆ = 0
      simp [lie_self]
  leibniz_lie a b c := by
    apply Prod.ext
    · exact leibniz_lie a.1 b.1 c.1
    · change D.act a.1 (D.act b.1 c.2 - D.act c.1 b.2 + ⁅b.2, c.2⁆) -
          D.act ⁅b.1, c.1⁆ a.2 + ⁅a.2, D.act b.1 c.2 - D.act c.1 b.2 + ⁅b.2, c.2⁆⁆ =
        (D.act ⁅a.1, b.1⁆ c.2 - D.act c.1 (D.act a.1 b.2 - D.act b.1 a.2 + ⁅a.2, b.2⁆) +
          ⁅D.act a.1 b.2 - D.act b.1 a.2 + ⁅a.2, b.2⁆, c.2⁆) +
        (D.act b.1 (D.act a.1 c.2 - D.act c.1 a.2 + ⁅a.2, c.2⁆) -
          D.act ⁅a.1, c.1⁆ b.2 + ⁅b.2, D.act a.1 c.2 - D.act c.1 a.2 + ⁅a.2, c.2⁆⁆)
      simp only [map_add, map_sub, lie_add, lie_sub, add_lie, sub_lie, D.leibniz, D.bracket_act]
      have hJ : ⁅a.2, ⁅b.2, c.2⁆⁆ = ⁅⁅a.2, b.2⁆, c.2⁆ + ⁅b.2, ⁅a.2, c.2⁆⁆ :=
        leibniz_lie a.2 b.2 c.2
      have hskew : ⁅b.2, D.act c.1 a.2⁆ = -⁅D.act c.1 a.2, b.2⁆ := (lie_skew _ _).symm
      rw [hJ, hskew]
      abel

instance {R T V : Type*} [CommRing R]
    [LieRing T] [LieAlgebra R T] [LieRing V] [LieAlgebra R V]
    (D : LieDerivationAction R T V) : LieAlgebra R (TrivialAtiyah D) where
  lie_smul r a b := by
    apply Prod.ext
    · exact lie_smul r a.1 b.1
    · change D.act a.1 (r • b.2) - D.act (r • b.1) a.2 + ⁅a.2, r • b.2⁆ =
        r • (D.act a.1 b.2 - D.act b.1 a.2 + ⁅a.2, b.2⁆)
      simp only [map_smul, LinearMap.smul_apply, lie_smul, smul_add, smul_sub]

/-- The Atiyah sequence `0 → V → T ⋉_D V → T → 0` of a trivial principal bundle. -/
def trivialAtiyahSequence {R T V : Type*} [CommRing R]
    [LieRing T] [LieAlgebra R T] [LieRing V] [LieAlgebra R V]
    (D : LieDerivationAction R T V) : AtiyahSequence R T (TrivialAtiyah D) V where
  ι :=
    { toFun := fun v => ((0 : T), v)
      map_add' := fun _ _ => Prod.ext (add_zero 0).symm rfl
      map_smul' := fun r _ => Prod.ext (smul_zero r).symm rfl
      map_lie' := fun {v w} => by
        apply Prod.ext
        · exact (lie_self (0 : T)).symm
        · change ⁅v, w⁆ = D.act 0 w - D.act 0 v + ⁅v, w⁆
          simp }
  π :=
    { toFun := fun a => a.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_lie' := fun {_ _} => rfl }
  ι_injective := fun _ _ h => congrArg Prod.snd h
  π_surjective := fun x => ⟨(x, 0), rfl⟩
  exact := fun a => ⟨fun h => ⟨a.2, Prod.ext h.symm rfl⟩, fun ⟨_, hv⟩ => (congrArg Prod.fst hv).symm⟩

/-- A flat principal `G`-bundle over a space with fundamental group `Γ`, modeled algebraically
as a nonempty simply transitive right `G`-torsor carrying a commuting left `Γ`-action
(parallel transport / holonomy). -/
structure FlatPrincipalBundle.{u, v} (Γ : Type u) (G : Type v) [Group Γ] [Group G] where
  /-- Fiber / total torsor carrier. -/
  carrier : Type v
  /-- Nonemptiness of the torsor. -/
  nonempty : Nonempty carrier
  /-- Right `G`-action. -/
  rsmul : carrier → G → carrier
  /-- Right unit law. -/
  rsmul_one : ∀ p, rsmul p 1 = p
  /-- Right associativity. -/
  rsmul_mul : ∀ p g h, rsmul (rsmul p g) h = rsmul p (g * h)
  /-- Simply transitive right `G`-action. -/
  rsmul_free_trans : ∀ p q : carrier, ∃! g : G, rsmul p g = q
  /-- Left `Γ`-action (holonomy / deck action). -/
  lsmul : Γ → carrier → carrier
  /-- Left unit law. -/
  lsmul_one : ∀ p, lsmul 1 p = p
  /-- Left associativity. -/
  lsmul_mul : ∀ γ₁ γ₂ p, lsmul (γ₁ * γ₂) p = lsmul γ₁ (lsmul γ₂ p)
  /-- Commutativity of the left `Γ`-action and right `G`-action. -/
  comm : ∀ γ p g, lsmul γ (rsmul p g) = rsmul (lsmul γ p) g

/-- Isomorphism equivalence relation on flat `Γ`-equivariant principal `G`-bundles. -/
def flatBundleSetoid.{u, v} (Γ : Type u) (G : Type v) [Group Γ] [Group G] :
    Setoid (FlatPrincipalBundle Γ G) where
  r P Q := ∃ e : P.carrier ≃ Q.carrier,
    (∀ p g, e (P.rsmul p g) = Q.rsmul (e p) g) ∧
    (∀ γ p, e (P.lsmul γ p) = Q.lsmul γ (e p))
  iseqv :=
    { refl := fun P => ⟨Equiv.refl P.carrier, fun _ _ => rfl, fun _ _ => rfl⟩
      symm := fun {P Q} ⟨e, hr, hl⟩ =>
        ⟨e.symm,
          fun q g => by
            apply e.injective
            rw [e.apply_symm_apply, hr, e.apply_symm_apply],
          fun γ q => by
            apply e.injective
            rw [e.apply_symm_apply, hl, e.apply_symm_apply]⟩
      trans := fun {P Q S} ⟨e₁, hr₁, hl₁⟩ ⟨e₂, hr₂, hl₂⟩ =>
        ⟨e₁.trans e₂,
          fun p g => by change e₂ (e₁ (P.rsmul p g)) = _; rw [hr₁, hr₂]; rfl,
          fun γ p => by change e₂ (e₁ (P.lsmul γ p)) = _; rw [hl₁, hl₂]; rfl⟩ }

/-- Conjugacy equivalence relation on group homomorphisms `Γ →* G`. -/
def conjSetoid.{u, v} (Γ : Type u) (G : Type v) [Group Γ] [Group G] : Setoid (Γ →* G) where
  r f₁ f₂ := ∃ g : G, ∀ γ : Γ, f₁ γ = g * f₂ γ * g⁻¹
  iseqv :=
    { refl := fun f => ⟨1, fun γ => by simp⟩
      symm := fun {f₁ f₂} ⟨g, hg⟩ =>
        ⟨g⁻¹, fun γ => by simp [hg γ, mul_assoc]⟩
      trans := fun {f₁ f₂ f₃} ⟨g, hg⟩ ⟨h, hh⟩ =>
        ⟨g * h, fun γ => by simp [hg γ, hh γ, mul_assoc]⟩ }

/-- Main theorem for MathOverflow 359256:
1. On any Atiyah sequence `0 → V → A → T → 0` with a base connection `s₀`, the affine map
   `P ↦ s₀ + ι ∘ P` is a bijection `(T →ₗ[R] V) ≃ Connection S`.
2. A connection is integrable iff its curvature vanishes; relative to a flat base connection
   `s₀`, `s₀ + ι ∘ P` has exact curvature
   `∇_{s₀}(x)(P y) - ∇_{s₀}(y)(P x) - P ⁅x, y⁆ + ⁅P x, P y⁆` (hence is integrable iff `P`
   solves the Maurer–Cartan equation); and pullback by any gauge automorphism preserves
   integrability.
3. On the trivial bundle's Atiyah sequence `0 → V → T ⋉_D V → T → 0`, connections are in
   canonical bijection with `T →ₗ[R] V`, and integrable connections correspond precisely to
   solutions of the Maurer–Cartan equation
   `D x (P y) - D y (P x) - P ⁅x, y⁆ + ⁅P x, P y⁆ = 0`.
4. Global holonomy classification (Taubes, Theorem 13.2): isomorphism classes of flat
   `Γ`-equivariant principal `G`-bundles are in bijection with `Hom(Γ, G) / G`. -/
theorem main :
    (∀ {R T A V : Type*} [CommRing R]
        [LieRing T] [LieAlgebra R T] [LieRing A] [LieAlgebra R A]
        [LieRing V] [LieAlgebra R V]
        (S : AtiyahSequence R T A V) (s₀ : Connection S),
        Function.Bijective (addForm S s₀)) ∧
    (∀ {R T A V : Type*} [CommRing R]
        [LieRing T] [LieAlgebra R T] [LieRing A] [LieAlgebra R A]
        [LieRing V] [LieAlgebra R V]
        (S : AtiyahSequence R T A V),
        (∀ s : Connection S,
          IsIntegrable S s ↔ ∀ x y : T, curvature S s x y = 0) ∧
        (∀ (s₀ : Connection S), IsIntegrable S s₀ →
          ∀ (P : T →ₗ[R] V),
            (∀ x y : T,
              curvature S (addForm S s₀ P) x y =
                covariantDeriv S s₀ x (P y) - covariantDeriv S s₀ y (P x) -
                P ⁅x, y⁆ + ⁅P x, P y⁆) ∧
            (IsIntegrable S (addForm S s₀ P) ↔
              ∀ x y : T,
                covariantDeriv S s₀ x (P y) - covariantDeriv S s₀ y (P x) -
                P ⁅x, y⁆ + ⁅P x, P y⁆ = 0)) ∧
        (∀ (φ : GaugeAut S) (s : Connection S),
          IsIntegrable S (pullbackConnection φ s) ↔ IsIntegrable S s)) ∧
    (∀ {R T V : Type*} [CommRing R]
        [LieRing T] [LieAlgebra R T] [LieRing V] [LieAlgebra R V]
        (D : LieDerivationAction R T V),
        ∃ e : (T →ₗ[R] V) ≃ Connection (trivialAtiyahSequence D),
          ∀ (P : T →ₗ[R] V),
            (∀ x : T, (e P).1 x = (x, P x)) ∧
            (IsIntegrable (trivialAtiyahSequence D) (e P) ↔
              ∀ x y : T,
                D.act x (P y) - D.act y (P x) - P ⁅x, y⁆ + ⁅P x, P y⁆ = 0)) ∧
    (∀ (Γ G : Type*) [Group Γ] [Group G],
        Nonempty (Quotient (flatBundleSetoid Γ G) ≃ Quotient (conjSetoid Γ G))) := by
  sorry

end

end OMA.S_mo_359256
