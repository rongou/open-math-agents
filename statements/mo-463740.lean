import Mathlib.Algebra.Group.Defs

/-!
# Cocycle Datum for Principal G-Bundles over a Delta-Set

Formalization of MathOverflow 463740:
Given a Delta-set (semi-simplicial set) `X` and a group `G`, we model the bar
construction `BG` as the Delta-set with `n`-simplices `Fin n → G` and face maps
`barFace`, and the pullback of the universal principal `G`-bundle `EG → BG`
along a 1-skeleton cocycle `c : X 1 → G` as the Delta-set `X n × G` with face
maps `pullbackFace d c`.

We prove:
1. `BG` is a valid Delta-set.
2. A 1-skeleton assignment `c : X 1 → G` extends to a Delta-set classifying map
   `f : X → BG` if and only if `c` satisfies the 2-simplex cocycle condition
   `c (d 2 τ) * c (d 0 τ) = c (d 1 τ)`, and any such extension is unique.
3. For every 1-cocycle `c`, the pullback bundle `f_c^* EG` is a valid Delta-set
   (handling edges with distinct vertices and loop edges uniformly).
4. Two 1-cocycles yield isomorphic principal `G`-bundles over `X` if and only if
   they are cohomologous via a vertex gauge transformation `α : X 0 → G`, and
   cohomology preserves the 1-cocycle condition.
5. When `X` has a single vertex (so every 1-simplex is a loop/circle), bundle
   isomorphism reduces to simultaneous conjugacy in `G`.
-/

namespace OMA.S_mo_463740

/-- Semi-simplicial (Delta-set) face identities `d_i ∘ d_j = d_{j-1} ∘ d_i` for `i < j`. -/
def IsDeltaSet {X : ℕ → Type*}
    (d : ∀ {n : ℕ}, Fin (n + 2) → X (n + 1) → X n) : Prop :=
  ∀ (n : ℕ) (i : Fin (n + 2)) (j : Fin (n + 3)),
    (i : ℕ) < (j : ℕ) →
    ∀ x : X (n + 2),
      d i (d j x) = d ⟨(j : ℕ) - 1, by omega⟩ (d ⟨(i : ℕ), by omega⟩ x)

/-- A morphism of Delta-sets commutes with all face maps in every dimension. -/
def IsDeltaMap {X Y : ℕ → Type*}
    (dX : ∀ {n : ℕ}, Fin (n + 2) → X (n + 1) → X n)
    (dY : ∀ {n : ℕ}, Fin (n + 2) → Y (n + 1) → Y n)
    (f : ∀ n : ℕ, X n → Y n) : Prop :=
  ∀ (n : ℕ) (i : Fin (n + 2)) (x : X (n + 1)),
    f n (dX i x) = dY i (f (n + 1) x)

/-- Face maps of the bar construction Delta-set `BG`, whose `n`-simplices are `Fin n → G`. -/
def barFace {G : Type*} [Group G] {n : ℕ} (i : Fin (n + 2))
    (g : Fin (n + 1) → G) : Fin n → G :=
  fun k =>
    if _ : (k : ℕ) + 1 < (i : ℕ) then
      g ⟨(k : ℕ), by omega⟩
    else if _ : (k : ℕ) + 1 = (i : ℕ) then
      g ⟨(k : ℕ), by omega⟩ * g ⟨(k : ℕ) + 1, by omega⟩
    else
      g ⟨(k : ℕ) + 1, by omega⟩

/-- The 2-simplex cocycle condition on a 1-skeleton assignment `c : X 1 → G`. -/
def IsOneCocycle {X : ℕ → Type*} {G : Type*} [Group G]
    (d : ∀ {n : ℕ}, Fin (n + 2) → X (n + 1) → X n)
    (c : X 1 → G) : Prop :=
  ∀ τ : X 2, c (d ⟨2, by omega⟩ τ) * c (d ⟨0, by omega⟩ τ) = c (d ⟨1, by omega⟩ τ)

/-- Vertex gauge equivalence (cohomology) between two 1-skeleton assignments. -/
def AreCohomologous {X : ℕ → Type*} {G : Type*} [Group G]
    (d : ∀ {n : ℕ}, Fin (n + 2) → X (n + 1) → X n)
    (c₁ c₂ : X 1 → G) : Prop :=
  ∃ α : X 0 → G, ∀ e : X 1,
    c₂ e = (α (d ⟨1, by omega⟩ e))⁻¹ * c₁ e * α (d ⟨0, by omega⟩ e)

/-- The `k`-th consecutive spine edge (connecting vertices `k` and `k + 1`) of an `n`-simplex. -/
def spineEdge {X : ℕ → Type*}
    (d : ∀ {n : ℕ}, Fin (n + 2) → X (n + 1) → X n) :
    ∀ {n : ℕ}, X n → Fin n → X 1
  | 0, _, k => Fin.elim0 k
  | 1, e, _ => e
  | n + 2, σ, k =>
      if _ : (k : ℕ) = 0 then
        spineEdge d (d ⟨n + 2, by omega⟩ σ) ⟨0, by omega⟩
      else
        spineEdge d (d ⟨0, by omega⟩ σ) ⟨(k : ℕ) - 1, by omega⟩

/-- Face maps on the pullback `f_c^* EG` of the universal principal `G`-bundle `EG → BG`
    with `n`-simplices `X n × G`. -/
def pullbackFace {X : ℕ → Type*} {G : Type*} [Group G]
    (d : ∀ {n : ℕ}, Fin (n + 2) → X (n + 1) → X n)
    (c : X 1 → G) {n : ℕ} (i : Fin (n + 2)) (p : X (n + 1) × G) : X n × G :=
  if (i : ℕ) = 0 then
    (d i p.1, p.2 * c (spineEdge d p.1 ⟨0, by omega⟩))
  else
    (d i p.1, p.2)

/-- A principal `G`-bundle isomorphism over `id_X` between the pullbacks `f_{c₁}^* EG`
    and `f_{c₂}^* EG`: a left `G`-equivariant, base-preserving Delta-set isomorphism. -/
def IsPrincipalBundleIso {X : ℕ → Type*} {G : Type*} [Group G]
    (d : ∀ {n : ℕ}, Fin (n + 2) → X (n + 1) → X n)
    (c₁ c₂ : X 1 → G)
    (Φ : ∀ n : ℕ, X n × G → X n × G) : Prop :=
  IsDeltaMap (X := fun n => X n × G) (Y := fun n => X n × G) (pullbackFace d c₁) (pullbackFace d c₂) Φ ∧
  (∀ (n : ℕ) (σ : X n) (h : G), (Φ n (σ, h)).1 = σ) ∧
  (∀ (n : ℕ) (σ : X n) (g h : G),
    Φ n (σ, g * h) = ((Φ n (σ, h)).1, g * (Φ n (σ, h)).2)) ∧
  ∃ Ψ : ∀ n : ℕ, X n × G → X n × G,
    IsDeltaMap (X := fun n => X n × G) (Y := fun n => X n × G) (pullbackFace d c₂) (pullbackFace d c₁) Ψ ∧
    (∀ (n : ℕ) (σ : X n) (h : G), (Ψ n (σ, h)).1 = σ) ∧
    (∀ (n : ℕ) (σ : X n) (g h : G),
      Ψ n (σ, g * h) = ((Ψ n (σ, h)).1, g * (Ψ n (σ, h)).2)) ∧
    (∀ (n : ℕ) (p : X n × G), Ψ n (Φ n p) = p) ∧
    (∀ (n : ℕ) (p : X n × G), Φ n (Ψ n p) = p)

theorem main :
    ∀ {X : ℕ → Type} {G : Type} [Group G]
      (d : ∀ {n : ℕ}, Fin (n + 2) → X (n + 1) → X n),
      IsDeltaSet d →
    IsDeltaSet (X := fun n => Fin n → G) (@barFace G _) ∧
    (∀ c : X 1 → G,
      IsOneCocycle d c ↔
        ∃ f : ∀ n : ℕ, X n → (Fin n → G),
          IsDeltaMap (Y := fun n => Fin n → G) d barFace f ∧ ∀ e : X 1, f 1 e ⟨0, by omega⟩ = c e) ∧
    (∀ f₁ f₂ : ∀ n : ℕ, X n → (Fin n → G),
      IsDeltaMap (Y := fun n => Fin n → G) d barFace f₁ →
      IsDeltaMap (Y := fun n => Fin n → G) d barFace f₂ →
      (∀ e : X 1, f₁ 1 e ⟨0, by omega⟩ = f₂ 1 e ⟨0, by omega⟩) →
      ∀ (n : ℕ) (σ : X n), f₁ n σ = f₂ n σ) ∧
    (∀ c : X 1 → G, IsOneCocycle d c → IsDeltaSet (X := fun n => X n × G) (pullbackFace d c)) ∧
    (∀ c₁ c₂ : X 1 → G, IsOneCocycle d c₁ → IsOneCocycle d c₂ →
      (AreCohomologous d c₁ c₂ ↔ ∃ Φ, IsPrincipalBundleIso d c₁ c₂ Φ)) ∧
    (∀ c₁ c₂ : X 1 → G, IsOneCocycle d c₁ → AreCohomologous d c₁ c₂ → IsOneCocycle d c₂) ∧
    (∀ (_ : X 0), (∀ u v : X 0, u = v) →
      ∀ c₁ c₂ : X 1 → G, IsOneCocycle d c₁ → IsOneCocycle d c₂ →
        ((∃ Φ, IsPrincipalBundleIso d c₁ c₂ Φ) ↔
          ∃ g : G, ∀ e : X 1, c₂ e = g⁻¹ * c₁ e * g)) := by
  sorry

end OMA.S_mo_463740
