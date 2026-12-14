import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Galois action on the based root datum of a reductive group

Formalization of MathOverflow 270941:
Given a connected reductive group G (identified with its separable-closure points) with a Galois
group Γ acting by group automorphisms, a Borel subgroup B and maximal torus T with B ∩ N_G(T) = T
and G-conjugacy of all Γ-translates (γ(B), γ(T)), the multiplicative group A = k_s^x with its
Γ-action, and the adjoint representation on V = Lie(G) with Γ-semilinear action and Borel Lie
subalgebra V_B:
1. Buzzard's map μ_G(γ)(χ) = γ⁻¹ ∘ χ ∘ Int(g) ∘ γ on X(T) = Hom(T, A) is well-defined (independent
   of the choice of g conjugating (γ(B), γ(T)) to (B, T)), unique, and is an anti-homomorphism
   Γ → Aut(X(T)).
2. The inverse-twist map ν_G(γ)(χ) = γ ∘ χ ∘ Int(g') ∘ γ⁻¹ (equivalently μ_G(γ⁻¹) = μ_G(γ)⁻¹) is a
   group homomorphism Γ →* Aut(X(T)), while the dual cocharacter action
   μ_G^∨(γ)(λ) = Int(g) ∘ γ ∘ λ ∘ γ⁻¹ is a group homomorphism Γ →* Aut(X_*(T)) that is the exact
   transpose of μ_G(γ) with respect to the algebraic character-cocharacter pairing.
3. Via the Γ-semilinear adjoint action on weight spaces V_α ⊆ V, both μ_G(γ) and ν_G(γ) preserve
   roots Φ, positive roots Φ^+, and simple roots Δ, and μ_G^∨(γ) preserves coroots Φ^∨ and simple
   coroots Δ^∨, so ν_G and μ_G^∨ induce genuine homomorphisms Γ →* Aut(ψ_0(G)).
-/

namespace OMA.S_mo_270941

/-- Algebraic data of a reductive group G with Galois action Γ, Borel pair (B, T),
multiplicative group A = k_s^x, and Γ-semilinear adjoint representation on V = Lie(G). -/
structure ReductiveGaloisData
    (G Γ A V : Type) [Group G] [Group Γ] [CommGroup A] [AddCommGroup V] where
  /-- Left action of Γ on G by group automorphisms. -/
  actG : Γ →* MulAut G
  /-- Left action of Γ on A = k_s^x by group automorphisms. -/
  actA : Γ →* MulAut A
  /-- Borel subgroup B ≤ G and maximal torus T ≤ G. -/
  B : Subgroup G
  T : Subgroup G
  /-- T is abelian (maximal torus). -/
  T_comm : ∀ x y : T, x * y = y * x
  /-- Normalizer property N_G(B) ∩ N_G(T) = T (combining N_G(B) = B and B ∩ N_G(T) = T). -/
  N_B_inter_N_T_eq_T : ∀ h : G,
    (∀ b : G, b ∈ B ↔ h * b * h⁻¹ ∈ B) →
    (∀ t : G, t ∈ T ↔ h * t * h⁻¹ ∈ T) → h ∈ T
  /-- Conjugacy of Borel pairs: every Γ-translate (γ(B), γ(T)) is G-conjugate to (B, T). -/
  borel_torus_conj : ∀ γ : Γ, ∃ g : G,
    (∀ x : G, x ∈ B ↔ g * actG γ x * g⁻¹ ∈ B) ∧
    (∀ x : G, x ∈ T ↔ g * actG γ x * g⁻¹ ∈ T)
  /-- Action of A = k_s^x by scalar multiplication on V = Lie(G). -/
  smulV : A → V → V
  /-- Adjoint representation Ad : G → Aut_+(V) by A-linear automorphisms. -/
  ad : G → (V ≃+ V)
  ad_one : ∀ v : V, ad 1 v = v
  ad_mul : ∀ g₁ g₂ : G, ∀ v : V, ad (g₁ * g₂) v = ad g₁ (ad g₂ v)
  ad_smul : ∀ (g : G) (a : A) (v : V), ad g (smulV a v) = smulV a (ad g v)
  /-- Γ-semilinear action on V = Lie(G), equivariant with Ad. -/
  actV : Γ → (V ≃+ V)
  actV_one : ∀ v : V, actV 1 v = v
  actV_mul : ∀ γ₁ γ₂ : Γ, ∀ v : V, actV (γ₁ * γ₂) v = actV γ₁ (actV γ₂ v)
  actV_smul : ∀ (γ : Γ) (a : A) (v : V), actV γ (smulV a v) = smulV (actA γ a) (actV γ v)
  actV_ad : ∀ (γ : Γ) (g : G) (v : V), actV γ (ad g v) = ad (actG γ g) (actV γ v)
  /-- Borel Lie subalgebra V_B ⊆ V, stabilized by Ad(g) ∘ γ whenever Int(g)(γ(B)) = B. -/
  VB : V → Prop
  VB_preserved : ∀ (γ : Γ) (g : G),
    (∀ x : G, x ∈ B ↔ g * actG γ x * g⁻¹ ∈ B) →
    ∀ v : V, VB v ↔ VB (ad g (actV γ v))

section Definitions

variable {G Γ A V : Type} [Group G] [Group Γ] [CommGroup A] [AddCommGroup V]

/-- g ∈ G conjugates the Γ-translate (γ(B), γ(T)) back to (B, T). -/
def IsConjPair (D : ReductiveGaloisData G Γ A V) (γ : Γ) (g : G) : Prop :=
  (∀ x : G, x ∈ D.B ↔ g * D.actG γ x * g⁻¹ ∈ D.B) ∧
  (∀ x : G, x ∈ D.T ↔ g * D.actG γ x * g⁻¹ ∈ D.T)

/-- Character group X(T) = Hom(T, A). -/
abbrev CharGroup (D : ReductiveGaloisData G Γ A V) : Type := D.T →* A

/-- Cocharacter group X_*(T) = Hom(A, T). -/
structure CocharGroup (D : ReductiveGaloisData G Γ A V) : Type where
  toHom : A →* D.T

instance (D : ReductiveGaloisData G Γ A V) : Mul (CocharGroup D) where
  mul lam₁ lam₂ :=
    ⟨{ toFun := fun a => lam₁.toHom a * lam₂.toHom a
       map_one' := by simp
       map_mul' := fun a b => by
         simp only [map_mul]
         calc lam₁.toHom a * lam₁.toHom b * (lam₂.toHom a * lam₂.toHom b)
             = lam₁.toHom a * (lam₁.toHom b * lam₂.toHom a) * lam₂.toHom b := by
                 simp only [mul_assoc]
           _ = lam₁.toHom a * (lam₂.toHom a * lam₁.toHom b) * lam₂.toHom b := by
                 rw [D.T_comm (lam₁.toHom b) (lam₂.toHom a)]
           _ = lam₁.toHom a * lam₂.toHom a * (lam₁.toHom b * lam₂.toHom b) := by
                 simp only [mul_assoc] }⟩

/-- A vector v ∈ V is a weight vector of weight α ∈ X(T) for the adjoint action of T. -/
def IsWeightVec (D : ReductiveGaloisData G Γ A V) (α : CharGroup D) (v : V) : Prop :=
  ∀ t : D.T, D.ad t.1 v = D.smulV (α t) v

/-- α ∈ X(T) is a root of (G, T) if α ≠ 1 and its weight space V_α is nonzero. -/
def IsRoot (D : ReductiveGaloisData G Γ A V) (α : CharGroup D) : Prop :=
  α ≠ 1 ∧ ∃ v : V, v ≠ 0 ∧ IsWeightVec D α v

/-- α ∈ X(T) is a positive root (with respect to B) if it is a root with V_α ∩ V_B ≠ 0. -/
def IsPosRoot (D : ReductiveGaloisData G Γ A V) (α : CharGroup D) : Prop :=
  IsRoot D α ∧ ∃ v : V, v ≠ 0 ∧ D.VB v ∧ IsWeightVec D α v

/-- α ∈ X(T) is a simple root (in the base Δ determined by B) if it is an indecomposable
positive root. -/
def IsSimpleRoot (D : ReductiveGaloisData G Γ A V) (α : CharGroup D) : Prop :=
  IsPosRoot D α ∧ ∀ β δ : CharGroup D, IsPosRoot D β → IsPosRoot D δ → α ≠ β * δ

/-- Algebraic pairing ⟨χ, λ⟩ = n ∈ ℤ: χ(λ(a)) = a^n for all a ∈ A = k_s^x. -/
def HasPairing (D : ReductiveGaloisData G Γ A V)
    (χ : CharGroup D) (lam : CocharGroup D) (n : ℤ) : Prop :=
  ∀ a : A, χ (lam.toHom a) = a ^ n

/-- αv ∈ X_*(T) is a coroot associated to the root α ∈ Φ if ⟨α, αv⟩ = 2 and the reflection
s_{α, αv}(β) = β * α^(-⟨β, αv⟩) preserves the root system Φ. -/
def IsCorootOf (D : ReductiveGaloisData G Γ A V)
    (α : CharGroup D) (αv : CocharGroup D) : Prop :=
  IsRoot D α ∧
  HasPairing D α αv 2 ∧
  ∀ β : CharGroup D, IsRoot D β → ∀ n : ℤ, HasPairing D β αv n → IsRoot D (β * α ^ (-n))

/-- αv ∈ X_*(T) is a simple coroot (in Δ^∨) if it is a coroot of some simple root α ∈ Δ. -/
def IsSimpleCoroot (D : ReductiveGaloisData G Γ A V) (αv : CocharGroup D) : Prop :=
  ∃ α : CharGroup D, IsSimpleRoot D α ∧ IsCorootOf D α αv

end Definitions

/-- Main theorem for MO 270941:
For any reductive group G with Galois action Γ, Borel pair (B, T), and Γ-semilinear adjoint
representation on V = Lie(G), there exist unique maps
  μ : Γ → Aut(X(T)),   ν : Γ →* Aut(X(T)),   μv : Γ →* Aut(X_*(T))
satisfying:
1. Well-definedness (independence of g) and explicit formulas for μ, ν, μv, plus uniqueness of μ.
2. μ is an anti-homomorphism (μ(γ₂ γ₁) = μ(γ₁) ∘ μ(γ₂)), while ν(γ) = μ(γ⁻¹) = μ(γ)⁻¹ and the
   cocharacter action μv are genuine group homomorphisms, with μv the exact transpose of μ under
   the algebraic pairing ⟨χ, λ⟩ ∈ ℤ.
3. μ(γ), ν(γ), and μv(γ) preserve roots Φ, positive roots Φ^+, simple roots Δ, coroots Φ^∨, and
   simple coroots Δ^∨, hence define automorphisms of the based root datum ψ_0(G). -/
theorem main :
    ∀ {G Γ A V : Type} [Group G] [Group Γ] [CommGroup A] [AddCommGroup V]
      (D : ReductiveGaloisData G Γ A V),
      ∃ (μ : Γ → MulAut (CharGroup D))
        (ν : Γ →* MulAut (CharGroup D))
        (μv : Γ →* MulAut (CocharGroup D)),
        -- Part 1: Explicit formulas (independent of g) and uniqueness
        ((∀ (γ : Γ) (g : G) (hg : IsConjPair D γ g) (χ : CharGroup D) (t : D.T),
            μ γ χ t = (D.actA γ)⁻¹ (χ ⟨g * D.actG γ t.1 * g⁻¹, (hg.2 t.1).mp t.2⟩)) ∧
         (∀ (γ : Γ) (g' : G) (hg' : IsConjPair D γ⁻¹ g') (χ : CharGroup D) (t : D.T),
            ν γ χ t = D.actA γ (χ ⟨g' * D.actG γ⁻¹ t.1 * g'⁻¹, (hg'.2 t.1).mp t.2⟩)) ∧
         (∀ (γ : Γ) (g : G) (hg : IsConjPair D γ g) (lam : CocharGroup D) (a : A),
            ((μv γ lam).toHom a).1 =
              g * D.actG γ (lam.toHom ((D.actA γ)⁻¹ a)).1 * g⁻¹) ∧
         (∀ μ' : Γ → MulAut (CharGroup D),
            (∀ (γ : Γ) (g : G) (hg : IsConjPair D γ g) (χ : CharGroup D) (t : D.T),
              μ' γ χ t = (D.actA γ)⁻¹ (χ ⟨g * D.actG γ t.1 * g⁻¹, (hg.2 t.1).mp t.2⟩)) →
            μ' = μ)) ∧
        -- Part 2: Anti-homomorphism vs. homomorphism and transpose duality
        ((μ 1 = 1 ∧ ∀ γ₁ γ₂ : Γ, μ (γ₂ * γ₁) = μ γ₁ * μ γ₂) ∧
         (∀ γ : Γ, ν γ = μ γ⁻¹ ∧ ν γ = (μ γ)⁻¹) ∧
         (∀ (γ : Γ) (χ : CharGroup D) (lam : CocharGroup D) (n : ℤ),
            HasPairing D (μ γ χ) lam n ↔ HasPairing D χ (μv γ lam) n) ∧
         (∀ (γ : Γ) (χ : CharGroup D) (lam : CocharGroup D) (n : ℤ),
            HasPairing D (ν γ χ) (μv γ lam) n ↔ HasPairing D χ lam n)) ∧
        -- Part 3: Automorphism of the based root datum (roots, positive/simple roots, coroots)
        (∀ γ : Γ,
          (∀ α : CharGroup D, IsRoot D (μ γ α) ↔ IsRoot D α) ∧
          (∀ α : CharGroup D, IsRoot D (ν γ α) ↔ IsRoot D α) ∧
          (∀ α : CharGroup D, IsPosRoot D (μ γ α) ↔ IsPosRoot D α) ∧
          (∀ α : CharGroup D, IsPosRoot D (ν γ α) ↔ IsPosRoot D α) ∧
          (∀ α : CharGroup D, IsSimpleRoot D (μ γ α) ↔ IsSimpleRoot D α) ∧
          (∀ α : CharGroup D, IsSimpleRoot D (ν γ α) ↔ IsSimpleRoot D α) ∧
          (∀ (α : CharGroup D) (αv : CocharGroup D),
            IsCorootOf D α αv ↔ IsCorootOf D (ν γ α) (μv γ αv)) ∧
          (∀ (α : CharGroup D) (αv : CocharGroup D),
            IsCorootOf D α αv ↔ IsCorootOf D (μ γ α) ((μv γ)⁻¹ αv)) ∧
          (∀ αv : CocharGroup D, IsSimpleCoroot D (μv γ αv) ↔ IsSimpleCoroot D αv)) := by
  sorry

end OMA.S_mo_270941
