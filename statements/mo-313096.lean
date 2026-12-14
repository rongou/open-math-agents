import Mathlib.Algebra.Field.Basic

/-!
# Invariant Lattices of Group Representations over a p-adic Field (MathOverflow 313096)

This file formalizes the structure, Bruhat-Tits geometry, and exact enumeration
of `G`-invariant lattices `X_V^G` (modulo scaling) and their mod-`π` reduction
representations `Y_V` for finite group representations over a discrete valuation
field `(O, K, k, π)` (MathOverflow 313096; Ribet; Feit 1998):

1. **Irreducible reduction rigidity**: In any dimension `d`, if a `G`-invariant
   lattice `L₀` has irreducible mod-`π` reduction `ρ_{L₀}`, then every
   `G`-invariant lattice `L` is homothetic to `L₀`, so `#X_V^G = 1` and `#Y_V = 1`.
2. **Dimension-2 Bruhat-Tits tree structure and Ribet's lemma**:
   - **Neighbor-submodule bijection**: For any `G`-invariant lattice `L` in `K²`,
     neighbors of `[L]` in `X_V^G` (`π L ⊊ L' ⊊ L`) correspond bijectively to
     `1`-dimensional `G`-invariant `k`-subspaces of `ρ_L = L / π L`.
   - **Geodesic convexity**: For any two `G`-invariant lattices `L₁ ⊆ L₂` with
     `L₁ ⊈ π L₂` and distance `d` (`π^d L₂ ⊆ L₁`, `π^(d-1) L₂ ⊈ L₁`), every
     intermediate lattice `M_j = L₁ + π^j L₂` (`0 ≤ j ≤ d`) on the Bruhat-Tits
     geodesic is `G`-invariant and satisfies `π M_j ⊊ M_{j+1} ⊊ M_j`.
   - **Shape trichotomy (full-neighborhood dichotomy)**: If `[L] ∈ X_V^G` has at
     least `3` distinct neighbors in `X_V^G`, then `G` acts by scalars on `ρ_L`
     and every Bruhat-Tits neighbor of `[L]` in `X_V` lies in `X_V^G`.
   - **Ribet's lemma**: At any leaf `[L]` of `X_V^G` (having a unique neighbor in
     `X_V^G`), the reduction `ρ_L` is reducible and non-semisimple (has a unique
     `1`-dimensional `G`-invariant subspace and admits no `G`-invariant complement).
3. **Feit's exact classification for `S_n` on the `(n-1)`-dimensional reflection
   representation `V_n = {x ∈ K^n | ∑ x_i = 0}`**: For every `n ≥ 3` and any DVR
   with `v_π(n) = e`, every `S_n`-invariant lattice in `V_n` is homothetic to a
   unique lattice `L_j = L_root + π^j L_wt` (`0 ≤ j ≤ e`), giving `#X_{V_n}^{S_n} = e + 1`.
4. **Exact `S_3` benchmark computation (`#X_{V_3}^{S_3}` and `#Y_{V_3}`)**:
   - When `v_π(3) = 0`, `#X_{V_3}^{S_3} = 1` and `#Y_{V_3} = 1` (irreducible reduction).
   - When `v_π(3) = 1`, `#X_{V_3}^{S_3} = 2` (precisely `[L_root]` and `[L_wt]`),
     both reductions `ρ_{L_root}` and `ρ_{L_wt}` are reducible and non-semisimple,
     and `ρ_{L_root} ≇ ρ_{L_wt}` as `k[S_3]`-representations, giving `#Y_{V_3} = 2`.
-/

namespace OMA.S_mo_313096

/-- A discrete valuation ring `O` embedded in its fraction field `K` with
    uniformizer `π` and residue field `k = O / (π)`. -/
structure DVR (O K k : Type) [CommRing O] [Field K] [Field k] where
  emb : O → K
  emb_zero : emb 0 = 0
  emb_one : emb 1 = 1
  emb_add : ∀ a b, emb (a + b) = emb a + emb b
  emb_mul : ∀ a b, emb (a * b) = emb a * emb b
  emb_inj : Function.Injective emb
  pi : O
  pi_ne_zero : emb pi ≠ 0
  red : O → k
  red_zero : red 0 = 0
  red_one : red 1 = 1
  red_add : ∀ a b, red (a + b) = red a + red b
  red_mul : ∀ a b, red (a * b) = red a * red b
  red_surj : Function.Surjective red
  ker_red : ∀ a : O, red a = 0 ↔ ∃ b : O, a = pi * b
  val_decomp : ∀ x : K, x ≠ 0 → ∃ (n : Int) (u : O),
    red u ≠ 0 ∧ x = (emb pi) ^ n * emb u

/-- Scalar multiplication of a vector `v : Fin d → K` by `c : K`. -/
def vSmul {K : Type} [Field K] {d : Nat} (c : K) (v : Fin d → K) : Fin d → K :=
  fun i => c * v i

/-- Pointwise addition of vectors in `Fin d → K`. -/
def vAdd {K : Type} [Field K] {d : Nat} (u v : Fin d → K) : Fin d → K :=
  fun i => u i + v i

/-- Pointwise negation of a vector in `Fin d → K`. -/
def vNeg {K : Type} [Field K] {d : Nat} (v : Fin d → K) : Fin d → K :=
  fun i => -(v i)

/-- The zero vector in `Fin d → K`. -/
def vZero {K : Type} [Field K] {d : Nat} : Fin d → K :=
  fun _ => 0

/-- A `K`-linear representation of a group `G` on `Fin d → K`. -/
structure LinRep (G K : Type) [Group G] [Field K] (d : Nat) where
  act : G → (Fin d → K) → (Fin d → K)
  act_one : ∀ v, act 1 v = v
  act_mul : ∀ g h v, act (g * h) v = act g (act h v)
  act_add : ∀ g u v, act g (vAdd u v) = vAdd (act g u) (act g v)
  act_smul : ∀ g c v, act g (vSmul c v) = vSmul c (act g v)

/-- A full `O`-lattice in `K^d`: an `O`-submodule bounded between `π^{m₁} O^d`
    and `π^{m₂} O^d`. -/
structure Lattice {O K k : Type} [CommRing O] [Field K] [Field k]
    (D : DVR O K k) (d : Nat) where
  mem : (Fin d → K) → Prop
  zero_mem : mem vZero
  add_mem : ∀ {u v}, mem u → mem v → mem (vAdd u v)
  smul_mem : ∀ (a : O) {v}, mem v → mem (vSmul (D.emb a) v)
  bounded : ∃ m₁ m₂ : Int,
    (∀ v, (∀ i, ∃ a : O, v i = (D.emb D.pi) ^ m₁ * D.emb a) → mem v) ∧
    (∀ v, mem v → ∀ i, ∃ a : O, v i = (D.emb D.pi) ^ m₂ * D.emb a)

/-- `G`-invariance of a lattice `L` under a representation `ρ`. -/
def IsGInvariant {O K k G : Type} [CommRing O] [Field K] [Field k] [Group G]
    {D : DVR O K k} {d : Nat} (ρ : LinRep G K d) (L : Lattice D d) : Prop :=
  ∀ g v, L.mem v → L.mem (ρ.act g v)

/-- Scaling a lattice `L` by `π^m`: `v ∈ π^m L ↔ π^{-m} v ∈ L`. -/
def scaleLattice {O K k : Type} [CommRing O] [Field K] [Field k]
    {D : DVR O K k} {d : Nat} (m : Int) (L : Lattice D d) : (Fin d → K) → Prop :=
  fun v => L.mem (vSmul ((D.emb D.pi) ^ (-m)) v)

/-- Homothety (equivalence modulo scaling by powers of `π`) of two lattices. -/
def Homothetic {O K k : Type} [CommRing O] [Field K] [Field k]
    {D : DVR O K k} {d : Nat} (L₁ L₂ : Lattice D d) : Prop :=
  ∃ m : Int, ∀ v, L₁.mem v ↔ scaleLattice m L₂ v

/-- Lattice inclusion `L₁ ⊆ L₂`. -/
def LatSub {O K k : Type} [CommRing O] [Field K] [Field k]
    {D : DVR O K k} {d : Nat} (L₁ L₂ : Lattice D d) : Prop :=
  ∀ v, L₁.mem v → L₂.mem v

/-- Proper Bruhat-Tits neighbor step `π L ⊊ L' ⊊ L`. -/
def IsSubNeighbor {O K k : Type} [CommRing O] [Field K] [Field k]
    {D : DVR O K k} {d : Nat} (L L' : Lattice D d) : Prop :=
  (∀ v, scaleLattice 1 L v → L'.mem v) ∧
  (∀ v, L'.mem v → L.mem v) ∧
  (∃ v, L'.mem v ∧ ¬ scaleLattice 1 L v) ∧
  (∃ v, L.mem v ∧ ¬ L'.mem v)

/-- Mod-`π` reduction subspace predicate inside `L`: a subset `W` of `K^d`
    satisfying `π L ⊆ W ⊆ L`, closed under addition and `O`-scaling. -/
structure RedSubspace {O K k : Type} [CommRing O] [Field K] [Field k]
    {D : DVR O K k} {d : Nat} (L : Lattice D d) where
  mem : (Fin d → K) → Prop
  contains_piL : ∀ v, scaleLattice 1 L v → mem v
  sub_L : ∀ v, mem v → L.mem v
  add_mem : ∀ {u v}, mem u → mem v → mem (vAdd u v)
  smul_mem : ∀ (a : O) {v}, mem v → mem (vSmul (D.emb a) v)

/-- `G`-invariance of a mod-`π` subspace `W ⊆ L / π L`. -/
def RedSubspace.IsGInvariant {O K k G : Type} [CommRing O] [Field K] [Field k] [Group G]
    {D : DVR O K k} {d : Nat} {L : Lattice D d}
    (ρ : LinRep G K d) (W : RedSubspace L) : Prop :=
  ∀ g v, W.mem v → W.mem (ρ.act g v)

/-- A mod-`π` subspace `W` is proper and nonzero (`π L ⊊ W ⊊ L`). -/
def RedSubspace.IsProperNonzero {O K k : Type} [CommRing O] [Field K] [Field k]
    {D : DVR O K k} {d : Nat} {L : Lattice D d} (W : RedSubspace L) : Prop :=
  (∃ v, W.mem v ∧ ¬ scaleLattice 1 L v) ∧ (∃ v, L.mem v ∧ ¬ W.mem v)

/-- The mod-`π` reduction `ρ_L = L / π L` is irreducible if it has no proper
    nonzero `G`-invariant subspace. -/
def RedIrreducible {O K k G : Type} [CommRing O] [Field K] [Field k] [Group G]
    {D : DVR O K k} {d : Nat} (ρ : LinRep G K d) (L : Lattice D d) : Prop :=
  ∀ W : RedSubspace L, W.IsGInvariant ρ → ¬ W.IsProperNonzero

/-- `W₁` and `W₂` are complementary mod-`π` subspaces of `L`
    (`W₁ ∩ W₂ = π L` and `W₁ + W₂ = L`). -/
def RedSubspace.IsComplement {O K k : Type} [CommRing O] [Field K] [Field k]
    {D : DVR O K k} {d : Nat} {L : Lattice D d} (W₁ W₂ : RedSubspace L) : Prop :=
  (∀ v, W₁.mem v → W₂.mem v → scaleLattice 1 L v) ∧
  (∀ v, L.mem v → ∃ u w, W₁.mem u ∧ W₂.mem w ∧ v = vAdd u w)

/-- `ρ_L` is reducible and non-semisimple: there exists a proper nonzero
    `G`-invariant subspace `W` admitting no `G`-invariant complement. -/
def RedReducibleNonSemisimple {O K k G : Type} [CommRing O] [Field K] [Field k] [Group G]
    {D : DVR O K k} {d : Nat} (ρ : LinRep G K d) (L : Lattice D d) : Prop :=
  ∃ W : RedSubspace L, W.IsGInvariant ρ ∧ W.IsProperNonzero ∧
    ∀ W' : RedSubspace L, W'.IsGInvariant ρ → ¬ W.IsComplement W'

/-- `G` acts by scalars on `ρ_L = L / π L`. -/
def RedScalarAction {O K k G : Type} [CommRing O] [Field K] [Field k] [Group G]
    {D : DVR O K k} {d : Nat} (ρ : LinRep G K d) (L : Lattice D d) : Prop :=
  ∀ g : G, ∃ a : O, ∀ v, L.mem v →
    scaleLattice 1 L (vAdd (ρ.act g v) (vNeg (vSmul (D.emb a) v)))

/-- Isomorphism of mod-`π` reduction representations `ρ_{L₁} ≅ ρ_{L₂}`:
    an `O`-linear `G`-equivariant map `L₁ → L₂` with an inverse mod `π`. -/
def RedIso {O K k G : Type} [CommRing O] [Field K] [Field k] [Group G]
    {D : DVR O K k} {d : Nat} (ρ : LinRep G K d) (L₁ L₂ : Lattice D d) : Prop :=
  ∃ (f g : (Fin d → K) → (Fin d → K)),
    (∀ v, L₁.mem v → L₂.mem (f v)) ∧
    (∀ v, L₂.mem v → L₁.mem (g v)) ∧
    (∀ u v, L₁.mem u → L₁.mem v →
      scaleLattice 1 L₂ (vAdd (f (vAdd u v)) (vNeg (vAdd (f u) (f v))))) ∧
    (∀ (a : O) v, L₁.mem v →
      scaleLattice 1 L₂ (vAdd (f (vSmul (D.emb a) v)) (vNeg (vSmul (D.emb a) (f v))))) ∧
    (∀ (x : G) v, L₁.mem v →
      scaleLattice 1 L₂ (vAdd (f (ρ.act x v)) (vNeg (ρ.act x (f v))))) ∧
    (∀ v, L₁.mem v → scaleLattice 1 L₁ (vAdd (g (f v)) (vNeg v))) ∧
    (∀ v, L₂.mem v → scaleLattice 1 L₂ (vAdd (f (g v)) (vNeg v)))

/-- Finite sum of `f : Fin n → M` by recursion on `n`. -/
def sumFin {M : Type} [AddCommMonoid M] : ∀ {n : Nat}, (Fin n → M) → M
  | 0, _ => 0
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ + sumFin (fun i : Fin n => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- Symmetric group `S_n` as bijections of `Fin n`. -/
structure Perm (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ i, invFun (toFun i) = i
  right_inv : ∀ i, toFun (invFun i) = i

/-- Group structure on `Perm n`. -/
instance instGroupPerm (n : Nat) : Group (Perm n) where
  mul σ τ :=
    { toFun := fun i => σ.toFun (τ.toFun i)
      invFun := fun i => τ.invFun (σ.invFun i)
      left_inv := fun i => by simp [σ.left_inv, τ.left_inv]
      right_inv := fun i => by simp [σ.right_inv, τ.right_inv] }
  one := ⟨id, id, fun _ => rfl, fun _ => rfl⟩
  inv σ := ⟨σ.invFun, σ.toFun, σ.right_inv, σ.left_inv⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel σ := by
    cases σ; simp only [HMul.hMul, Mul.mul, OfNat.ofNat, One.one]
    congr 1 <;> funext i <;> simp_all

/-- Permutation action of `S_n` on `K^n` by permuting coordinates. -/
def permRep (K : Type) [Field K] (n : Nat) : LinRep (Perm n) K n where
  act σ v := fun i => v (σ.invFun i)
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_add _ _ _ := rfl
  act_smul _ _ _ := rfl

/-- The `(n-1)`-dimensional reflection subspace `V_n = {x ∈ K^n | ∑ x_i = 0}`. -/
def InReflSubspace {K : Type} [Field K] {n : Nat} (v : Fin n → K) : Prop :=
  sumFin v = 0

/-- A full `O`-lattice inside the reflection subspace `V_n = {x ∈ K^n | ∑ x_i = 0}`. -/
structure ReflLattice {O K k : Type} [CommRing O] [Field K] [Field k]
    (D : DVR O K k) (n : Nat) where
  mem : (Fin n → K) → Prop
  sub_V : ∀ v, mem v → InReflSubspace v
  zero_mem : mem vZero
  add_mem : ∀ {u v}, mem u → mem v → mem (vAdd u v)
  smul_mem : ∀ (a : O) {v}, mem v → mem (vSmul (D.emb a) v)
  bounded : ∃ m₁ m₂ : Int,
    (∀ v, InReflSubspace v → (∀ i, ∃ a : O, v i = (D.emb D.pi) ^ m₁ * D.emb a) → mem v) ∧
    (∀ v, mem v → ∀ i, ∃ a : O, v i = (D.emb D.pi) ^ m₂ * D.emb a)

/-- `S_n`-invariance of a lattice in `V_n`. -/
def ReflLattice.IsSnInvariant {O K k : Type} [CommRing O] [Field K] [Field k]
    {D : DVR O K k} {n : Nat} (L : ReflLattice D n) : Prop :=
  ∀ (σ : Perm n) v, L.mem v → L.mem ((permRep K n).act σ v)

/-- Homothety of two lattices in `V_n`. -/
def ReflHomothetic {O K k : Type} [CommRing O] [Field K] [Field k]
    {D : DVR O K k} {n : Nat} (L₁ L₂ : ReflLattice D n) : Prop :=
  ∃ m : Int, ∀ v, L₁.mem v ↔ L₂.mem (vSmul ((D.emb D.pi) ^ (-m)) v)

/-- The `A_{n-1}` root lattice `L_root = {x ∈ O^n | ∑ x_i = 0}` in `V_n`. -/
def rootLatMem {O K k : Type} [CommRing O] [Field K] [Field k]
    (D : DVR O K k) (n : Nat) (v : Fin n → K) : Prop :=
  InReflSubspace v ∧ ∀ i, ∃ a : O, v i = D.emb a

/-- The `A_{n-1}` weight lattice `L_wt = {x ∈ V_n | ∀ i j, x_i - x_j ∈ O}`. -/
def weightLatMem {O K k : Type} [CommRing O] [Field K] [Field k]
    (D : DVR O K k) (n : Nat) (v : Fin n → K) : Prop :=
  InReflSubspace v ∧ ∀ i j, ∃ a : O, v i - v j = D.emb a

/-- The `j`-th Feit intermediate lattice `L_j = L_root + π^j L_wt` in `V_n`. -/
def feitLatMem {O K k : Type} [CommRing O] [Field K] [Field k]
    (D : DVR O K k) (n j : Nat) (v : Fin n → K) : Prop :=
  ∃ u w, rootLatMem D n u ∧ weightLatMem D n w ∧
    v = vAdd u (vSmul ((D.emb D.pi) ^ (j : Int)) w)

/-- Coordinate isomorphism `V_3 ≃ K²` via `(x₀, x₁, x₂) ↦ (x₀, x₁)` with inverse
    `(a, b) ↦ (a, b, -(a + b))`. -/
def refl3ToK2 {K : Type} [Field K] (v : Fin 3 → K) : Fin 2 → K
  | ⟨0, _⟩ => v ⟨0, by decide⟩
  | ⟨1, _⟩ => v ⟨1, by decide⟩

def k2ToRefl3 {K : Type} [Field K] (v : Fin 2 → K) : Fin 3 → K
  | ⟨0, _⟩ => v ⟨0, by decide⟩
  | ⟨1, _⟩ => v ⟨1, by decide⟩
  | ⟨2, _⟩ => -(v ⟨0, by decide⟩ + v ⟨1, by decide⟩)

/-- The `2`-dimensional standard representation of `S_3` on `K² ≅ V_3`. -/
def s3StdRep (K : Type) [Field K] : LinRep (Perm 3) K 2 where
  act σ v := refl3ToK2 ((permRep K 3).act σ (k2ToRefl3 v))
  act_one v := by
    funext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  act_mul σ τ v := by
    have hsum : ∀ w : Fin 2 → K, k2ToRefl3 (refl3ToK2 ((permRep K 3).act τ (k2ToRefl3 w))) =
        (permRep K 3).act τ (k2ToRefl3 w) := by
      intro w
      have hbij : Function.Injective τ.invFun :=
        fun a b h => by have := congrArg τ.toFun h; simpa [τ.right_inv] using this
      have hfin3 : ∀ x : Fin 3, x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ ∨ x = ⟨2, by decide⟩ := by
        intro ⟨n, hn⟩
        match n, hn with
        | 0, _ => exact Or.inl rfl
        | 1, _ => exact Or.inr (Or.inl rfl)
        | 2, _ => exact Or.inr (Or.inr rfl)
      have htot : k2ToRefl3 w (τ.invFun ⟨0, by decide⟩) +
          k2ToRefl3 w (τ.invFun ⟨1, by decide⟩) +
          k2ToRefl3 w (τ.invFun ⟨2, by decide⟩) = 0 := by
        have hne01 : τ.invFun ⟨0, by decide⟩ ≠ τ.invFun ⟨1, by decide⟩ :=
          fun h => by have := hbij h; cases this
        have hne02 : τ.invFun ⟨0, by decide⟩ ≠ τ.invFun ⟨2, by decide⟩ :=
          fun h => by have := hbij h; cases this
        have hne12 : τ.invFun ⟨1, by decide⟩ ≠ τ.invFun ⟨2, by decide⟩ :=
          fun h => by have := hbij h; cases this
        have hadd3 : ∀ x y : K, x + y + -(x + y) = 0 := fun x y => add_neg_cancel (x + y)
        rcases hfin3 (τ.invFun ⟨0, by decide⟩) with h0 | h0 | h0 <;>
        rcases hfin3 (τ.invFun ⟨1, by decide⟩) with h1 | h1 | h1 <;>
        rcases hfin3 (τ.invFun ⟨2, by decide⟩) with h2 | h2 | h2 <;>
        (rw [h0] at hne01 hne02 ⊢; rw [h1] at hne01 hne12 ⊢; rw [h2] at hne02 hne12 ⊢)
        all_goals first
          | exact False.elim (hne01 rfl)
          | exact False.elim (hne02 rfl)
          | exact False.elim (hne12 rfl)
          | (simp only [k2ToRefl3]; exact hadd3 _ _)
          | (simp only [k2ToRefl3]; rw [add_right_comm]; exact hadd3 _ _)
          | (simp only [k2ToRefl3]; rw [add_comm (w ⟨1, by decide⟩)]; exact hadd3 _ _)
          | (simp only [k2ToRefl3]; rw [add_right_comm, add_comm (w ⟨1, by decide⟩)]; exact hadd3 _ _)
          | (simp only [k2ToRefl3]; rw [add_assoc, add_comm (-(w ⟨0, by decide⟩ + w ⟨1, by decide⟩))]; exact hadd3 _ _)
          | (simp only [k2ToRefl3]; rw [add_assoc, add_comm (w ⟨1, by decide⟩), add_comm (-(w ⟨0, by decide⟩ + w ⟨1, by decide⟩))]; exact hadd3 _ _)
      funext i
      match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ =>
        simp only [k2ToRefl3, refl3ToK2, permRep]
        exact (eq_neg_of_add_eq_zero_right htot).symm
    rw [hsum v]; rfl
  act_add σ u v := by
    have hk2 : ∀ j : Fin 3, k2ToRefl3 (vAdd u v) j = k2ToRefl3 u j + k2ToRefl3 v j := by
      intro j
      match j with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ =>
        simp only [k2ToRefl3, vAdd]
        rw [add_add_add_comm, neg_add]
    funext i
    match i with
    | ⟨0, _⟩ => exact hk2 (σ.invFun ⟨0, by decide⟩)
    | ⟨1, _⟩ => exact hk2 (σ.invFun ⟨1, by decide⟩)
  act_smul σ c v := by
    have hk2 : ∀ j : Fin 3, k2ToRefl3 (vSmul c v) j = c * k2ToRefl3 v j := by
      intro j
      match j with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ =>
        simp only [k2ToRefl3, vSmul]
        rw [← mul_add, mul_neg]
    funext i
    match i with
    | ⟨0, _⟩ => exact hk2 (σ.invFun ⟨0, by decide⟩)
    | ⟨1, _⟩ => exact hk2 (σ.invFun ⟨1, by decide⟩)

/-- Main theorem for MathOverflow 313096:
    invariant lattices `X_V^G`, Bruhat-Tits tree geometry, Ribet's lemma,
    Feit's `S_n` classification, and the `S_3` benchmark computation. -/
theorem main :
    -- Part 1: Irreducible reduction rigidity in arbitrary dimension
    (∀ (O K k G : Type) [CommRing O] [Field K] [Field k] [Group G]
        (D : DVR O K k) (d : Nat) (ρ : LinRep G K d) (L₀ : Lattice D d),
      IsGInvariant ρ L₀ → RedIrreducible ρ L₀ →
      ∀ (L : Lattice D d), IsGInvariant ρ L → Homothetic L L₀ ∧ RedIso ρ L L₀) ∧
    -- Part 2: Dimension-2 Bruhat-Tits tree structure and Ribet's lemma
    (∀ (O K k G : Type) [CommRing O] [Field K] [Field k] [Group G]
        (D : DVR O K k) (ρ : LinRep G K 2),
      -- 2A: Neighbor-submodule correspondence
      (∀ (L : Lattice D 2), IsGInvariant ρ L →
        (∀ (L' : Lattice D 2), IsGInvariant ρ L' → IsSubNeighbor L L' →
          ∃ W : RedSubspace L, W.IsGInvariant ρ ∧ W.IsProperNonzero ∧ ∀ v, W.mem v ↔ L'.mem v) ∧
        (∀ (W : RedSubspace L), W.IsGInvariant ρ → W.IsProperNonzero →
          ∃ L' : Lattice D 2, IsGInvariant ρ L' ∧ IsSubNeighbor L L' ∧ ∀ v, L'.mem v ↔ W.mem v)) ∧
      -- 2B: Geodesic convexity in the Bruhat-Tits tree
      (∀ (L₁ L₂ : Lattice D 2), IsGInvariant ρ L₁ → IsGInvariant ρ L₂ →
        LatSub L₁ L₂ → (∃ v, L₁.mem v ∧ ¬ scaleLattice 1 L₂ v) →
        ∃ (dist : Nat) (M : Fin (dist + 1) → Lattice D 2),
          (∀ v, (M ⟨0, Nat.zero_lt_succ dist⟩).mem v ↔ L₂.mem v) ∧
          (∀ v, (M ⟨dist, Nat.lt_succ_self dist⟩).mem v ↔ L₁.mem v) ∧
          (∀ j, IsGInvariant ρ (M j)) ∧
          (∀ j : Fin dist,
            IsSubNeighbor (M ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
                          (M ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩))) ∧
      -- 2C: Shape trichotomy (≥ 3 neighbors in X_V^G implies all X_V-neighbors lie in X_V^G)
      (∀ (L : Lattice D 2), IsGInvariant ρ L →
        (∃ L₁ L₂ L₃ : Lattice D 2,
          IsGInvariant ρ L₁ ∧ IsGInvariant ρ L₂ ∧ IsGInvariant ρ L₃ ∧
          IsSubNeighbor L L₁ ∧ IsSubNeighbor L L₂ ∧ IsSubNeighbor L L₃ ∧
          (¬ ∀ v, L₁.mem v ↔ L₂.mem v) ∧
          (¬ ∀ v, L₁.mem v ↔ L₃.mem v) ∧
          (¬ ∀ v, L₂.mem v ↔ L₃.mem v)) →
        RedScalarAction ρ L ∧
        (∀ L' : Lattice D 2, IsSubNeighbor L L' → IsGInvariant ρ L')) ∧
      -- 2D: Ribet's lemma (unique neighbor in X_V^G implies reducible non-semisimple reduction)
      (∀ (L : Lattice D 2), IsGInvariant ρ L →
        (∃ L₁ : Lattice D 2, IsGInvariant ρ L₁ ∧ IsSubNeighbor L L₁ ∧
          ∀ L₂ : Lattice D 2, IsGInvariant ρ L₂ → IsSubNeighbor L L₂ →
            ∀ v, L₂.mem v ↔ L₁.mem v) →
        RedReducibleNonSemisimple ρ L)) ∧
    -- Part 3: Feit's exact classification for S_n on V_n = {x ∈ K^n | ∑ x_i = 0}
    (∀ (O K k : Type) [CommRing O] [Field K] [Field k]
        (D : DVR O K k) (n e : Nat), 3 ≤ n →
      (∃ u : O, D.red u ≠ 0 ∧ ((n : O) = D.pi ^ e * u)) →
      ∃ L_feit : Fin (e + 1) → ReflLattice D n,
        (∀ j, (L_feit j).IsSnInvariant ∧ ∀ v, (L_feit j).mem v ↔ feitLatMem D n j.val v) ∧
        (∀ j₁ j₂ : Fin (e + 1), ReflHomothetic (L_feit j₁) (L_feit j₂) → j₁ = j₂) ∧
        (∀ L : ReflLattice D n, L.IsSnInvariant →
          ∃! j : Fin (e + 1), ReflHomothetic L (L_feit j))) ∧
    -- Part 4: Exact S_3 benchmark computation (#X_{V_3}^{S_3} and #Y_{V_3})
    (∀ (O K k : Type) [CommRing O] [Field K] [Field k] (D : DVR O K k),
      -- Case v_π(3) = 0: unique invariant lattice, irreducible reduction (#X = 1, #Y = 1)
      (D.red (3 : O) ≠ 0 →
        ∃ L₀ : Lattice D 2, IsGInvariant (s3StdRep K) L₀ ∧ RedIrreducible (s3StdRep K) L₀ ∧
          ∀ L : Lattice D 2, IsGInvariant (s3StdRep K) L → Homothetic L L₀ ∧ RedIso (s3StdRep K) L L₀) ∧
      -- Case v_π(3) = 1: exactly two invariant lattices, both reducible non-semisimple
      -- and non-isomorphic mod π (#X = 2, #Y = 2)
      ((∃ u : O, D.red u ≠ 0 ∧ (3 : O) = D.pi * u) →
        ∃ L₀ L₁ : Lattice D 2,
          IsGInvariant (s3StdRep K) L₀ ∧ IsGInvariant (s3StdRep K) L₁ ∧
          ¬ Homothetic L₀ L₁ ∧
          RedReducibleNonSemisimple (s3StdRep K) L₀ ∧
          RedReducibleNonSemisimple (s3StdRep K) L₁ ∧
          ¬ RedIso (s3StdRep K) L₀ L₁ ∧
          ∀ L : Lattice D 2, IsGInvariant (s3StdRep K) L →
            Homothetic L L₀ ∨ Homothetic L L₁)) := by
  sorry

end OMA.S_mo_313096
