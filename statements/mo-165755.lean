import Mathlib.Logic.Basic

/-!
# MathOverflow 165755: A Generalized De Rham Cohomology

Given a vector space `E`, the group `G_k ⊆ GL(E^k)` of *tensorial maps* (linear automorphisms
preserving multilinearity under precomposition) embeds into `G_{k+1}` via `T ↦ T ⊕ Id_E`.
For a finite subgroup `G ⊆ G_k` and a character `φ : G → Kˣ`, the `(G, φ)`-invariant
(isotypic) subspace consists of tensors satisfying `α ∘ T = φ(T) · α`, and the normalized
Haar/Reynolds averaging projector is `P_{G,φ}(α) = |G|⁻¹ ∑_{T ∈ G} φ(T)⁻¹ · (α ∘ T)`.

We formalize the complete algebraic theory and exact cohomology criterion:
1. **Tensorial Maps & Embedding**: Tensorial maps on `E^k` are closed under composition and
   contain `Id`; the stabilization map `T ↦ T ⊕ Id_E` preserves tensoriality and composition.
2. **Isotypic Reynolds Projector `P_{G,φ}`**: For any finite group `G` (with invertible order
   `|G|` in `K`) acting on a `K`-module `M`, `P_{G,φ}` is a `K`-linear idempotent projection
   onto the `(G, φ)`-isotypic subspace satisfying `P_{G,φ}(x · g) = φ(g) · P_{G,φ}(x)`; distinct
   characters with an invertible difference `φ₁(g) - φ₂(g)` have orthogonal projectors
   `P_{G,φ₁} ∘ P_{G,φ₂} = 0`.
3. **Generalized Exterior Derivative & Exact `d² = 0` Theorem**: For a compatible tower
   `G_{k+1} ↪ G_{k+2}` and a `G_{k+1}`-equivariant derivative `D`, `P_{k+2}(D(P_{k+1}(y)))
   = P_{k+2}(D y)`. Consequently, if `D² x` is symmetric under an element `τ ∈ G_{k+2}`
   (Schwarz symmetry of mixed partials) with `φ_{k+2}(τ) = -1`, then `d_{k+1}(d_k(x)) = 0`
   (yielding a cochain complex `im d_k ⊆ ker d_{k+1}`).
4. **Explicit `S₂` Witness (Sign vs. Trivial Character)**: On 2-tensors over any ring with
   `1/2` and `1 ≠ 0`, `P_{S₂, sgn}` annihilates all symmetric 2-tensors (guaranteeing `d² = 0`),
   whereas `P_{S₂, triv}` fixes the symmetric Hessian `H(u, v) = u · v` with
   `P_{S₂, triv}(H)(1, 1) = 1 ≠ 0` (proving `d² ≠ 0` fails when `φ(τ) = +1`), and
   `α = P_{S₂, sgn}(α) + P_{S₂, triv}(α)` with `P_{S₂, sgn} ∘ P_{S₂, triv} = 0`.
-/

namespace OMA.S_mo_165755

/-- Commutative ring `K`. -/
structure CommRingData (K : Type) where
  zero : K
  one : K
  add : K → K → K
  mul : K → K → K
  neg : K → K
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- Module `(M, 0, +, -, ·)` over `K`. -/
structure ModData {K : Type} (R : CommRingData K) (M : Type) where
  zero : M
  add : M → M → M
  neg : M → M
  smul : K → M → M
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_neg : ∀ x, add x (neg x) = zero
  smul_one : ∀ x, smul R.one x = x
  smul_mul : ∀ a b x, smul (R.mul a b) x = smul a (smul b x)
  smul_add : ∀ a x y, smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ a b x, smul (R.add a b) x = add (smul a x) (smul b x)

/-- Finite group of order `n` encoded on `Fin n`. -/
structure FinGrp (n : Nat) where
  one : Fin n
  mul : Fin n → Fin n → Fin n
  inv : Fin n → Fin n
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

/-- Character `φ : G → Kˣ` of a finite group `G` into the units of `K`. -/
structure CharData {K : Type} (R : CommRingData K) {n : Nat} (G : FinGrp n) where
  val : Fin n → K
  val_one : val G.one = R.one
  val_mul : ∀ g h, val (G.mul g h) = R.mul (val g) (val h)

/-- Right `K`-linear action of a finite group `G` on a `K`-module `M`. -/
structure RightModAction {K M : Type} {R : CommRingData K} (Mod : ModData R M)
    {n : Nat} (G : FinGrp n) where
  act : M → Fin n → M
  act_one : ∀ x, act x G.one = x
  act_mul : ∀ x g h, act (act x g) h = act x (G.mul g h)
  act_add : ∀ x y g, act (Mod.add x y) g = Mod.add (act x g) (act y g)
  act_smul : ∀ a x g, act (Mod.smul a x) g = Mod.smul a (act x g)

/-- Finite sum in a `K`-module over `Fin n`. -/
def msum {K M : Type} {R : CommRingData K} (Mod : ModData R M) : {n : Nat} → (Fin n → M) → M
  | 0, _ => Mod.zero
  | _ + 1, f => Mod.add (msum Mod (fun i => f i.castSucc)) (f (Fin.last _))

/-- Natural scalar `m · 1_K` in `K`. -/
def natK {K : Type} (R : CommRingData K) : Nat → K
  | 0 => R.zero
  | m + 1 => R.add (natK R m) R.one

/-- `(G, φ)`-invariance predicate: `x · g = φ(g) · x` for all `g ∈ G`. -/
def IsCharInv {K M : Type} {R : CommRingData K} {Mod : ModData R M}
    {n : Nat} {G : FinGrp n} (A : RightModAction Mod G) (φ : CharData R G) (x : M) : Prop :=
  ∀ g : Fin n, A.act x g = Mod.smul (φ.val g) x

/-- Normalized Haar / Reynolds isotypic projector:
`P_{G, φ}(x) = invN · ∑_{g ∈ G} φ(g⁻¹) · (x · g)`. -/
def reynolds {K M : Type} {R : CommRingData K} (Mod : ModData R M)
    {n : Nat} (G : FinGrp n) (A : RightModAction Mod G) (φ : CharData R G)
    (invN : K) (x : M) : M :=
  Mod.smul invN (msum Mod (fun g => Mod.smul (φ.val (G.inv g)) (A.act x g)))

/-- `k`-multilinearity of a function `α : (Fin k → E) → K` on a `K`-module `E`. -/
def IsMultilinear {K E : Type} {R : CommRingData K} (ModE : ModData R E)
    (k : Nat) (α : (Fin k → E) → K) : Prop :=
  (∀ (v : Fin k → E) (i : Fin k) (x y : E),
    α (fun j => if j = i then ModE.add x y else v j) =
      R.add (α (fun j => if j = i then x else v j))
            (α (fun j => if j = i then y else v j))) ∧
  (∀ (v : Fin k → E) (i : Fin k) (a : K) (x : E),
    α (fun j => if j = i then ModE.smul a x else v j) =
      R.mul a (α (fun j => if j = i then x else v j)))

/-- Tensorial map on `E^k`: precomposition preserves `k`-multilinearity. -/
def IsTensorial {K E : Type} {R : CommRingData K} (ModE : ModData R E)
    (k : Nat) (T : (Fin k → E) → (Fin k → E)) : Prop :=
  ∀ α : (Fin k → E) → K, IsMultilinear ModE k α → IsMultilinear ModE k (fun v => α (T v))

/-- Stabilization embedding `T ↦ T ⊕ Id_E` from `(Fin k → E) → (Fin k → E)` to
`(Fin (k + 1) → E) → (Fin (k + 1) → E)`. -/
def stabMap {E : Type} {k : Nat} (T : (Fin k → E) → (Fin k → E)) :
    (Fin (k + 1) → E) → (Fin (k + 1) → E) :=
  fun v => Fin.lastCases (v (Fin.last k)) (fun i => T (fun j => v j.castSucc) i)

/-- The 2-element symmetric group `S₂` on `Fin 2`. -/
def s2Grp : FinGrp 2 where
  one := ⟨0, by omega⟩
  mul := fun a b => ⟨(a.val + b.val) % 2, Nat.mod_lt _ (by omega)⟩
  inv := fun a => a
  mul_assoc := fun a b c => by
    apply Fin.ext; dsimp; omega
  one_mul := fun a => by
    apply Fin.ext; dsimp; omega
  mul_one := fun a => by
    apply Fin.ext; dsimp; omega
  inv_mul := fun a => by
    apply Fin.ext; dsimp; omega
  mul_inv := fun a => by
    apply Fin.ext; dsimp; omega

/-- Sign character `sgn : S₂ → Kˣ`. -/
def s2Sgn {K : Type} (R : CommRingData K) : CharData R s2Grp where
  val := fun g => if g.val = 0 then R.one else R.neg R.one
  val_one := rfl
  val_mul := fun a b => by
    have hneg1 : R.mul (R.neg R.one) (R.neg R.one) = R.one := by
      have hm1 : ∀ x, R.mul x R.one = x := fun x => by rw [R.mul_comm, R.one_mul]
      have hz : ∀ x, R.mul x R.zero = R.zero := fun x => by
        have h := R.left_distrib x R.zero R.zero
        rw [R.zero_add] at h
        have h1 := congrArg (R.add (R.neg (R.mul x R.zero))) h
        rw [R.add_comm (R.neg _) (R.mul x R.zero), R.add_neg,
            ← R.add_assoc, R.add_comm (R.neg _) (R.mul x R.zero), R.add_neg, R.zero_add] at h1
        exact h1.symm
      have hmn : ∀ x y, R.mul x (R.neg y) = R.neg (R.mul x y) := fun x y => by
        have h := R.left_distrib x y (R.neg y)
        rw [R.add_neg, hz] at h
        have h1 := congrArg (R.add (R.neg (R.mul x y))) h
        rw [← R.add_assoc, R.add_comm (R.neg _) (R.mul x y), R.add_neg, R.zero_add,
            R.add_comm _ R.zero, R.zero_add] at h1
        exact h1.symm
      have hnn : ∀ x, R.neg (R.neg x) = x := fun x => by
        have h1 := R.add_neg (R.neg x)
        have h2 := congrArg (R.add x) h1
        rw [← R.add_assoc, R.add_neg, R.zero_add, R.add_comm x R.zero, R.zero_add] at h2
        exact h2
      rw [hmn, R.mul_comm, hmn, hm1, hnn]
    match a, b with
    | ⟨0, _⟩, ⟨0, _⟩ => dsimp [s2Grp]; rw [R.one_mul]
    | ⟨0, _⟩, ⟨1, _⟩ => dsimp [s2Grp]; rw [R.one_mul]
    | ⟨1, _⟩, ⟨0, _⟩ => dsimp [s2Grp]; rw [R.mul_comm, R.one_mul]
    | ⟨1, _⟩, ⟨1, _⟩ => simp only [s2Grp, ite_true]; exact hneg1.symm

/-- Trivial character `1 : S₂ → Kˣ`. -/
def s2Triv {K : Type} (R : CommRingData K) : CharData R s2Grp where
  val := fun _ => R.one
  val_one := rfl
  val_mul := fun _ _ => (R.one_mul R.one).symm

/-- Module of 2-tensors `K × K → K` with pointwise operations. -/
def tensor2Mod {K : Type} (R : CommRingData K) : ModData R (K → K → K) where
  zero := fun _ _ => R.zero
  add := fun α β u v => R.add (α u v) (β u v)
  neg := fun α u v => R.neg (α u v)
  smul := fun c α u v => R.mul c (α u v)
  add_assoc := fun _ _ _ => funext fun _ => funext fun _ => R.add_assoc _ _ _
  zero_add := fun _ => funext fun _ => funext fun _ => R.zero_add _
  add_comm := fun _ _ => funext fun _ => funext fun _ => R.add_comm _ _
  add_neg := fun _ => funext fun _ => funext fun _ => R.add_neg _
  smul_one := fun _ => funext fun _ => funext fun _ => R.one_mul _
  smul_mul := fun _ _ _ => funext fun _ => funext fun _ => R.mul_assoc _ _ _
  smul_add := fun _ _ _ => funext fun _ => funext fun _ => R.left_distrib _ _ _
  add_smul := fun a b α => funext fun u => funext fun v => by
    rw [R.mul_comm, R.left_distrib, R.mul_comm _ a, R.mul_comm _ b]

/-- Standard `S₂` right action on 2-tensors by swapping the two arguments. -/
def tensor2Action {K : Type} (R : CommRingData K) : RightModAction (tensor2Mod R) s2Grp where
  act := fun α g => if g.val = 0 then α else fun u v => α v u
  act_one := fun _ => rfl
  act_mul := fun α a b => by
    match a, b with
    | ⟨0, _⟩, ⟨0, _⟩ => dsimp [s2Grp]
    | ⟨0, _⟩, ⟨1, _⟩ => dsimp [s2Grp]
    | ⟨1, _⟩, ⟨0, _⟩ => dsimp [s2Grp]
    | ⟨1, _⟩, ⟨1, _⟩ => simp [s2Grp]
  act_add := fun α β g => by
    match g with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  act_smul := fun c α g => by
    match g with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl

/-- Main theorem resolving MathOverflow 165755. -/
theorem main :
    -- Part 1: Tensorial maps form a monoid and stabilization T ↦ T ⊕ Id_E preserves tensoriality
    (∀ (K E : Type) (R : CommRingData K) (ModE : ModData R E) (k : Nat),
      IsTensorial ModE k id ∧
      (∀ T₁ T₂, IsTensorial ModE k T₁ → IsTensorial ModE k T₂ →
        IsTensorial ModE k (fun v => T₁ (T₂ v))) ∧
      (∀ T, IsTensorial ModE k T → IsTensorial ModE (k + 1) (stabMap T)) ∧
      (∀ (T₁ T₂ : (Fin k → E) → (Fin k → E)) (v : Fin (k + 1) → E), stabMap (fun w => T₁ (T₂ w)) v = stabMap T₁ (stabMap T₂ v))) ∧
    -- Part 2: Isotypic Reynolds projector P_{G, φ} properties and character orthogonality
    (∀ (K M : Type) (R : CommRingData K) (Mod : ModData R M)
      (n : Nat) (G : FinGrp n) (A : RightModAction Mod G)
      (φ : CharData R G) (invN : K),
      R.mul invN (natK R n) = R.one →
      (∀ x, IsCharInv A φ (reynolds Mod G A φ invN x)) ∧
      (∀ x, IsCharInv A φ x → reynolds Mod G A φ invN x = x) ∧
      (∀ x, reynolds Mod G A φ invN (reynolds Mod G A φ invN x) = reynolds Mod G A φ invN x) ∧
      (∀ x y, reynolds Mod G A φ invN (Mod.add x y) =
        Mod.add (reynolds Mod G A φ invN x) (reynolds Mod G A φ invN y)) ∧
      (∀ c x, reynolds Mod G A φ invN (Mod.smul c x) =
        Mod.smul c (reynolds Mod G A φ invN x)) ∧
      (∀ x g, reynolds Mod G A φ invN (A.act x g) =
        Mod.smul (φ.val g) (reynolds Mod G A φ invN x)) ∧
      -- Orthogonality of distinct characters
      (∀ (ψ : CharData R G) (g₀ : Fin n) (dinv : K),
        R.mul dinv (R.add (φ.val g₀) (R.neg (ψ.val g₀))) = R.one →
        ∀ x, reynolds Mod G A φ invN (reynolds Mod G A ψ invN x) = Mod.zero)) ∧
    -- Part 3: Generalized exterior derivative d = P ∘ D and exact nilpotency theorem d² = 0
    (∀ (K M₁ M₂ M₃ : Type) (R : CommRingData K)
      (Mod₂ : ModData R M₂) (Mod₃ : ModData R M₃)
      (n₂ n₃ : Nat) (G₂ : FinGrp n₂) (G₃ : FinGrp n₃)
      (A₂ : RightModAction Mod₂ G₂) (A₃ : RightModAction Mod₃ G₃)
      (φ₂ : CharData R G₂) (φ₃ : CharData R G₃)
      (inv₂ inv₃ half : K)
      (ι : Fin n₂ → Fin n₃)
      (D₁ : M₁ → M₂) (D₂ : M₂ → M₃),
      R.mul inv₂ (natK R n₂) = R.one →
      R.mul inv₃ (natK R n₃) = R.one →
      R.mul (R.add R.one R.one) half = R.one →
      (∀ x y, D₂ (Mod₂.add x y) = Mod₃.add (D₂ x) (D₂ y)) →
      (∀ c x, D₂ (Mod₂.smul c x) = Mod₃.smul c (D₂ x)) →
      (∀ g, φ₃.val (ι g) = φ₂.val g) →
      (∀ y g, D₂ (A₂.act y g) = A₃.act (D₂ y) (ι g)) →
      -- (3a) Absorption: P₃(D₂(P₂(y))) = P₃(D₂(y))
      (∀ y, reynolds Mod₃ G₃ A₃ φ₃ inv₃ (D₂ (reynolds Mod₂ G₂ A₂ φ₂ inv₂ y)) =
        reynolds Mod₃ G₃ A₃ φ₃ inv₃ (D₂ y)) ∧
      -- (3b) Nilpotency d² = 0 under Schwarz symmetry τ with φ₃(τ) = -1
      (∀ (τ : Fin n₃), φ₃.val τ = R.neg R.one →
        ∀ x : M₁, A₃.act (D₂ (D₁ x)) τ = D₂ (D₁ x) →
          reynolds Mod₃ G₃ A₃ φ₃ inv₃ (D₂ (reynolds Mod₂ G₂ A₂ φ₂ inv₂ (D₁ x))) = Mod₃.zero)) ∧
    -- Part 4: Explicit S₂ witness (sign vs trivial character on 2-tensors)
    (∀ (K : Type) (R : CommRingData K) (half : K),
      R.mul half (R.add R.one R.one) = R.one →
      R.one ≠ R.zero →
      let P_sgn := reynolds (tensor2Mod R) s2Grp (tensor2Action R) (s2Sgn R) half
      let P_triv := reynolds (tensor2Mod R) s2Grp (tensor2Action R) (s2Triv R) half
      let hess : K → K → K := fun u v => R.mul u v
      -- (4a) Sign projector annihilates the symmetric Hessian (d² = 0 succeeds)
      P_sgn hess = (tensor2Mod R).zero ∧
      -- (4b) Trivial projector fixes the symmetric Hessian and is nonzero (d² ≠ 0 fails)
      P_triv hess = hess ∧
      P_triv hess R.one R.one ≠ R.zero ∧
      -- (4c) Orthogonal direct-sum decomposition of all 2-tensors
      (∀ α, P_sgn (P_triv α) = (tensor2Mod R).zero) ∧
      (∀ α, (tensor2Mod R).add (P_sgn α) (P_triv α) = α)) := by
  sorry

end OMA.S_mo_165755
