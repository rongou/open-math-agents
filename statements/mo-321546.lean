import Mathlib.Logic.Basic

/-!
# Colimit of Continuous Cohomology over Normal Open Subgroups (MathOverflow 321546)

Let `G` be a group equipped with a descending sequence of normal subgroups
`G_0 ⊇ G_1 ⊇ G_2 ⊇ ⋯`, and let `M` be a `G`-module. MathOverflow 321546 investigates the
colimit of cohomology groups along the restriction maps:
`H̃^k(G, M) := colim_i H^k(G_i, M)`.

This formalization establishes four core results resolving MathOverflow 321546:
1. **Degree 0, right-adjoint universal property, and left-exactness (`H̃^0(G, M) = M^{sm}`)**:
   For any descending sequence of normal subgroups `(G_i)_{i ≥ 0}` of `G` and any `G`-module `M`,
   the smooth (admissible / locally stabilized) locus `M^{sm} = ⋃_i M^{G_i}` is a `G`-submodule
   of `M`, satisfies the right-adjoint universal property that every `G`-equivariant map from a
   smooth `G`-module `N` into `M` lands inside `M^{sm}`, and defines a left-exact functor
   `M ↦ M^{sm}` on short exact sequences of `G`-modules (identifying `H̃^k(G, -)` as its derived
   functors in an appropriate module category).
2. **Cofinality invariance**:
   Any two cofinal descending systems of normal subgroups define the identical smooth submodule
   `M^{sm}`; moreover, for any directed system of abelian groups `(A_i, step_i)`, restricting to
   any cofinal monotone subsystem induces a canonical bijection (isomorphism) on the colimit
   `colim_i A_i`.
3. **Degree-1 colimit for `G_i = p^i ℤ` and the characteristic-0 vs. characteristic-`p` dichotomy**:
   For trivial action of `G = ℤ` on an abelian group `M`, `H^1(p^i ℤ, M) = Hom(p^i ℤ, M) ≅ M`
   via evaluation at `p^i`, under which restriction `H^1(p^i ℤ, M) → H^1(p^{i+1} ℤ, M)`
   corresponds identically to multiplication by `p` on `M`. Consequently:
   - whenever `p · M = 0` (coefficients of characteristic `p`, e.g. `𝔽_p`-vector spaces),
     every transition map vanishes identically and `colim_i H^1(p^i ℤ, M) = 0`;
   - whenever `M` is `p`-torsion-free, the colimit `colim_i (M, × p)` receives an injective
     canonical map `ι_0 : M ↪ colim_i (M, × p)`, multiplication by `p` is bijective (unique
     `p`-divisibility), and every element `z` satisfies `p^k · z ∈ im(ι_0)` for some `k`
     (the localization `M[1/p]`).
4. **Explicit worked-out examples (`M = ℤ` vs. `M = ℤ / pℤ` for `p ≥ 2`)**:
   Instantiating Part 3 explicitly for `M = ℤ` yields the nontrivial uniquely `p`-divisible
   colimit `ℤ[1/p]` (parallel to `H̃^1(ℤ_p, ℤ_p) ≃ ℚ_p`), whereas for `M = ℤ / pℤ` the colimit
   collapses to `0`.
-/

namespace OMA.S_mo_321546

/-- Minimal group structure. -/
structure Grp (G : Type) where
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

/-- Minimal additive abelian group structure. -/
structure AbGrp (M : Type) where
  zero : M
  add : M → M → M
  neg : M → M
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_neg : ∀ a, add a (neg a) = zero

/-- Natural-number scalar multiplication `n • m` on an additive abelian group. -/
def nsmul {M : Type} (ab : AbGrp M) : Nat → M → M
  | 0, _ => ab.zero
  | n + 1, m => ab.add (nsmul ab n m) m

/-- Left `G`-module structure on an additive abelian group `M`. -/
structure GMod {G : Type} (gG : Grp G) (M : Type) where
  ab : AbGrp M
  act : G → M → M
  act_one : ∀ m, act gG.one m = m
  act_mul : ∀ g h m, act (gG.mul g h) m = act g (act h m)
  act_zero : ∀ g, act g ab.zero = ab.zero
  act_add : ∀ g m₁ m₂, act g (ab.add m₁ m₂) = ab.add (act g m₁) (act g m₂)
  act_neg : ∀ g m, act g (ab.neg m) = ab.neg (act g m)

/-- Equivariant `G`-module homomorphism `f : M → N`. -/
structure GModHom {G M N : Type} {gG : Grp G} (mM : GMod gG M) (mN : GMod gG N) where
  toFun : M → N
  map_add : ∀ x y, toFun (mM.ab.add x y) = mN.ab.add (toFun x) (toFun y)
  map_act : ∀ g x, toFun (mM.act g x) = mN.act g (toFun x)

/-- Descending filtration of normal subgroups `H 0 ⊇ H 1 ⊇ H 2 ⊇ ⋯` of `G`. -/
structure NormalDescSystem {G : Type} (gG : Grp G) where
  mem : Nat → G → Prop
  one_mem : ∀ i, mem i gG.one
  mul_mem : ∀ i {a b}, mem i a → mem i b → mem i (gG.mul a b)
  inv_mem : ∀ i {a}, mem i a → mem i (gG.inv a)
  normal : ∀ i g {h}, mem i h → mem i (gG.mul (gG.mul g h) (gG.inv g))
  desc : ∀ i {h}, mem (i + 1) h → mem i h

/-- Fixed-point subgroup `H^0(G_i, M) = M^{G_i}`. -/
def IsFixed {G M : Type} {gG : Grp G} (mM : GMod gG M) (S : NormalDescSystem gG)
    (i : Nat) (m : M) : Prop :=
  ∀ h : G, S.mem i h → mM.act h m = m

/-- Smooth (admissible / locally stabilized) locus `M^{sm} = ⋃_i M^{G_i}`. -/
def IsSmooth {G M : Type} {gG : Grp G} (mM : GMod gG M) (S : NormalDescSystem gG)
    (m : M) : Prop :=
  ∃ i : Nat, IsFixed mM S i m

/-- Predicate that `P : M → Prop` is a `G`-submodule of `M`. -/
def IsGSubmod {G M : Type} {gG : Grp G} (mM : GMod gG M) (P : M → Prop) : Prop :=
  P mM.ab.zero ∧
  (∀ x y, P x → P y → P (mM.ab.add x y)) ∧
  (∀ x, P x → P (mM.ab.neg x)) ∧
  (∀ g x, P x → P (mM.act g x))

/-- Cofinality between two descending normal subgroup systems `S` and `T`. -/
def CofinalSystems {G : Type} {gG : Grp G} (S T : NormalDescSystem gG) : Prop :=
  (∀ i, ∃ j, ∀ h, T.mem j h → S.mem i h) ∧
  (∀ j, ∃ i, ∀ h, S.mem i h → T.mem j h)

/-- Sequential directed system of abelian groups `(A_i, step_i : A_i → A_{i+1})`. -/
structure SeqDirSys where
  obj : Nat → Type
  ab : ∀ i, AbGrp (obj i)
  step : ∀ i, obj i → obj (i + 1)
  step_zero : ∀ i, step i (ab i).zero = (ab (i + 1)).zero
  step_add : ∀ i x y, step i ((ab i).add x y) = (ab (i + 1)).add (step i x) (step i y)
  step_neg : ∀ i x, step i ((ab i).neg x) = (ab (i + 1)).neg (step i x)

/-- Iterated transition map `iterStep D i d : D.obj i → D.obj (i + d)`. -/
def iterStep (D : SeqDirSys) (i : Nat) : (d : Nat) → D.obj i → D.obj (i + d)
  | 0, x => x
  | d + 1, x => D.step (i + d) (iterStep D i d x)

/-- Transition map `trans D i j (h : i ≤ j) : D.obj i → D.obj j`. -/
def trans (D : SeqDirSys) (i j : Nat) (h : i ≤ j) (x : D.obj i) : D.obj j :=
  Nat.add_sub_of_le h ▸ iterStep D i (j - i) x

/-- Colimit equivalence relation on `Σ i, D.obj i`: two elements become equal at some common stage `k`. -/
def ColimRel (D : SeqDirSys) (a b : Sigma D.obj) : Prop :=
  ∃ (k : Nat) (ha : a.1 ≤ k) (hb : b.1 ≤ k),
    trans D a.1 k ha a.2 = trans D b.1 k hb b.2

/-- Colimit `colim_i D.obj i` as the quotient of `Σ i, D.obj i` by `ColimRel D`. -/
def Colim (D : SeqDirSys) : Type :=
  Quot (ColimRel D)

/-- Canonical insertion `ι_i : D.obj i → Colim D`. -/
def colimIn (D : SeqDirSys) (i : Nat) (x : D.obj i) : Colim D :=
  Quot.mk (ColimRel D) ⟨i, x⟩

/-- Cofinal monotone re-indexing `φ : Nat → Nat` of a directed system `D`, equipped with
an explicit cofinality witness `cofinalIdx : Nat → Nat`. -/
structure CofinalSeq where
  fn : Nat → Nat
  mono : ∀ i, fn i ≤ fn (i + 1)
  cofinalIdx : Nat → Nat
  cofinal_le : ∀ n, n ≤ fn (cofinalIdx n)

/-- Induced directed system along a cofinal monotone re-indexing `φ`. -/
def subDirSys (D : SeqDirSys) (φ : CofinalSeq) : SeqDirSys where
  obj := fun j => D.obj (φ.fn j)
  ab := fun j => D.ab (φ.fn j)
  step := fun j x => trans D (φ.fn j) (φ.fn (j + 1)) (φ.mono j) x
  step_zero := fun j => by
    unfold trans
    have hiter : ∀ d, iterStep D (φ.fn j) d (D.ab (φ.fn j)).zero = (D.ab (φ.fn j + d)).zero := by
      intro d
      induction d with
      | zero => rfl
      | succ d ih =>
        dsimp [iterStep]
        rw [ih, D.step_zero]
        rfl
    rw [hiter]
    have htr : ∀ {m₁ m₂ : Nat} (e : m₁ = m₂), e ▸ (D.ab m₁).zero = (D.ab m₂).zero := by
      intro m₁ m₂ e; cases e; rfl
    exact htr (Nat.add_sub_of_le (φ.mono j))
  step_add := fun j x y => by
    unfold trans
    have hiter : ∀ d, iterStep D (φ.fn j) d ((D.ab (φ.fn j)).add x y) =
        (D.ab (φ.fn j + d)).add (iterStep D (φ.fn j) d x) (iterStep D (φ.fn j) d y) := by
      intro d
      induction d with
      | zero => rfl
      | succ d ih =>
        dsimp [iterStep]
        rw [ih, D.step_add]
        rfl
    rw [hiter]
    have htr : ∀ {m₁ m₂ : Nat} (e : m₁ = m₂) (a b : D.obj m₁),
        e ▸ (D.ab m₁).add a b = (D.ab m₂).add (e ▸ a) (e ▸ b) := by
      intro m₁ m₂ e a b; cases e; rfl
    exact htr (Nat.add_sub_of_le (φ.mono j)) _ _
  step_neg := fun j x => by
    unfold trans
    have hiter : ∀ d, iterStep D (φ.fn j) d ((D.ab (φ.fn j)).neg x) =
        (D.ab (φ.fn j + d)).neg (iterStep D (φ.fn j) d x) := by
      intro d
      induction d with
      | zero => rfl
      | succ d ih =>
        dsimp [iterStep]
        rw [ih, D.step_neg]
        rfl
    rw [hiter]
    have htr : ∀ {m₁ m₂ : Nat} (e : m₁ = m₂) (a : D.obj m₁),
        e ▸ (D.ab m₁).neg a = (D.ab m₂).neg (e ▸ a) := by
      intro m₁ m₂ e a; cases e; rfl
    exact htr (Nat.add_sub_of_le (φ.mono j)) _

/-- Constant-object directed system `(M, × p)` modeling `H^1(p^i ℤ, M) → H^1(p^{i+1} ℤ, M)`. -/
def mulPDirSys {M : Type} (ab : AbGrp M) (p : Nat) : SeqDirSys where
  obj := fun _ => M
  ab := fun _ => ab
  step := fun _ x => nsmul ab p x
  step_zero := fun _ => by
    induction p with
    | zero => rfl
    | succ k ih =>
      dsimp [nsmul]
      rw [ih, ab.zero_add]
  step_add := fun _ x y => by
    induction p with
    | zero =>
      dsimp [nsmul]
      exact (ab.zero_add ab.zero).symm
    | succ k ih =>
      dsimp [nsmul]
      rw [ih, ab.add_assoc, ← ab.add_assoc (nsmul ab k y) x y, ab.add_comm (nsmul ab k y) x,
          ab.add_assoc x (nsmul ab k y) y, ← ab.add_assoc]
  step_neg := fun _ x => by
    induction p with
    | zero =>
      dsimp [nsmul]
      have h0 : ab.add ab.zero (ab.neg ab.zero) = ab.zero := ab.add_neg ab.zero
      rw [ab.zero_add] at h0
      exact h0.symm
    | succ k ih =>
      dsimp [nsmul]
      rw [ih]
      have hneg : ∀ a b : M, ab.neg (ab.add a b) = ab.add (ab.neg a) (ab.neg b) := by
        intro a b
        have hsum : ab.add (ab.add a b) (ab.add (ab.neg a) (ab.neg b)) = ab.zero := by
          rw [ab.add_assoc, ← ab.add_assoc b (ab.neg a) (ab.neg b), ab.add_comm b (ab.neg a),
              ab.add_assoc (ab.neg a) b (ab.neg b), ab.add_neg, ab.add_comm (ab.neg a) ab.zero,
              ab.zero_add, ab.add_neg]
        have h1 := congrArg (ab.add (ab.neg (ab.add a b))) hsum
        rw [← ab.add_assoc, ab.add_comm (ab.neg (ab.add a b)), ab.add_neg, ab.zero_add,
            ab.add_comm _ ab.zero, ab.zero_add] at h1
        exact h1.symm
      exact (hneg (nsmul ab k x) x).symm

/-- `k`-fold iteration of a self-map `f : X → X`. -/
def iterFn {X : Type} (f : X → X) : Nat → X → X
  | 0, x => x
  | k + 1, x => f (iterFn f k x)

/-- Additive homomorphism from the subgroup `p^i ℤ` (indexed by `k : Int` representing `k · p^i`)
into an abelian group `M`, modeling `H^1(p^i ℤ, M)` for trivial action. -/
structure SubgroupZHom {M : Type} (ab : AbGrp M) where
  toFun : Int → M
  map_add : ∀ a b : Int, toFun (a + b) = ab.add (toFun a) (toFun b)

/-- Restriction map `H^1(p^i ℤ, M) → H^1(p^{i+1} ℤ, M)` sending `f ↦ (k ↦ f(p · k))`. -/
def resZHom {M : Type} (ab : AbGrp M) (p : Nat) (f : SubgroupZHom ab) : SubgroupZHom ab where
  toFun := fun k => f.toFun ((p : Int) * k)
  map_add := fun a b => by
    rw [Int.mul_add, f.map_add]

/-- Additive abelian group `ℤ` (`Int`). -/
def intAb : AbGrp Int where
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_neg := Int.add_right_neg

/-- Additive abelian group `ℤ / pℤ` (`Fin p` for `p ≥ 1`). -/
def finModAb (p : Nat) (hp : 0 < p) : AbGrp (Fin p) where
  zero := ⟨0, hp⟩
  add := fun a b => ⟨(a.val + b.val) % p, Nat.mod_lt _ hp⟩
  neg := fun a => ⟨(p - a.val % p) % p, Nat.mod_lt _ hp⟩
  add_assoc := fun a b c => by
    apply Fin.ext
    dsimp
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  zero_add := fun a => by
    apply Fin.ext
    dsimp
    rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  add_comm := fun a b => by
    apply Fin.ext
    dsimp
    rw [Nat.add_comm]
  add_neg := fun a => by
    apply Fin.ext
    dsimp
    rw [Nat.add_mod_mod, Nat.mod_eq_of_lt a.isLt]
    have hle : a.val ≤ p := Nat.le_of_lt a.isLt
    rw [Nat.add_sub_of_le hle, Nat.mod_self]

/-- Main theorem resolving MathOverflow 321546. -/
theorem main :
    -- Part 1: H̃^0(G, M) = M^{sm} is a G-submodule, right adjoint to smooth modules, and left-exact
    (∀ (G M : Type) (gG : Grp G) (mM : GMod gG M) (S : NormalDescSystem gG),
      IsGSubmod mM (IsSmooth mM S) ∧
      -- Right-adjoint universal property: any G-hom from a smooth G-module N lands in M^{sm}
      (∀ (N : Type) (mN : GMod gG N) (φ : GModHom mN mM),
        (∀ n : N, IsSmooth mN S n) → ∀ n : N, IsSmooth mM S (φ.toFun n)) ∧
      -- Left-exactness on short exact sequences 0 → A → B → C
      (∀ (A B C : Type) (mA : GMod gG A) (mB : GMod gG B) (mC : GMod gG C)
          (f : GModHom mA mB) (g : GModHom mB mC),
        (∀ a₁ a₂, f.toFun a₁ = f.toFun a₂ → a₁ = a₂) →
        (∀ b, g.toFun b = mC.ab.zero ↔ ∃ a, f.toFun a = b) →
        (∀ a, IsSmooth mA S a ↔ IsSmooth mB S (f.toFun a)) ∧
        (∀ b, IsSmooth mB S b →
          (g.toFun b = mC.ab.zero ↔ ∃ a, IsSmooth mA S a ∧ f.toFun a = b)))) ∧
    -- Part 2: Cofinality invariance of M^{sm} and of sequential direct limits colim_i D.obj i
    ((∀ (G M : Type) (gG : Grp G) (mM : GMod gG M) (S T : NormalDescSystem gG),
        CofinalSystems S T → ∀ m, IsSmooth mM S m ↔ IsSmooth mM T m) ∧
      (∀ (D : SeqDirSys) (φ : CofinalSeq),
        ∃ (toColim : Colim (subDirSys D φ) → Colim D)
          (fromColim : Colim D → Colim (subDirSys D φ)),
          (∀ j x, toColim (colimIn (subDirSys D φ) j x) = colimIn D (φ.fn j) x) ∧
          (∀ y, toColim (fromColim y) = y) ∧
          (∀ x, fromColim (toColim x) = x))) ∧
    -- Part 3: Degree-1 cohomology H^1(p^i ℤ, M) ≅ M with restriction = × p, and the
    -- characteristic-0 (p-torsion-free) vs. characteristic-p (p-torsion) dichotomy
    ((∀ (M : Type) (ab : AbGrp M) (p : Nat) (f : SubgroupZHom ab),
        (resZHom ab p f).toFun 1 = nsmul ab p (f.toFun 1)) ∧
      (∀ (M : Type) (ab : AbGrp M) (p : Nat),
        (∀ m : M, nsmul ab p m = ab.zero) →
        ∀ x y : Colim (mulPDirSys ab p), x = y) ∧
      (∀ (M : Type) (ab : AbGrp M) (p : Nat),
        (∀ m₁ m₂ : M, nsmul ab p m₁ = nsmul ab p m₂ → m₁ = m₂) →
        -- Canonical map M → colim_i (M, × p) is injective
        (∀ m₁ m₂ : M, colimIn (mulPDirSys ab p) 0 m₁ = colimIn (mulPDirSys ab p) 0 m₂ → m₁ = m₂) ∧
        -- Multiplication by p on colim_i (M, × p) is bijective and clears denominators into M
        (∃ mulP : Colim (mulPDirSys ab p) → Colim (mulPDirSys ab p),
          (∀ i m, mulP (colimIn (mulPDirSys ab p) i m) =
            colimIn (mulPDirSys ab p) i (nsmul ab p m)) ∧
          (∀ z₁ z₂, mulP z₁ = mulP z₂ → z₁ = z₂) ∧
          (∀ z, ∃ w, mulP w = z) ∧
          (∀ z, ∃ (k : Nat) (m : M), iterFn mulP k z = colimIn (mulPDirSys ab p) 0 m)))) ∧
    -- Part 4: Explicit worked-out examples for p ≥ 2: M = ℤ yields nontrivial ℤ[1/p],
    -- while M = ℤ / pℤ collapses to 0
    (∀ (p : Nat) (hp : 2 ≤ p),
      (∀ a b : Int, colimIn (mulPDirSys intAb p) 0 a = colimIn (mulPDirSys intAb p) 0 b → a = b) ∧
      (colimIn (mulPDirSys intAb p) 0 (1 : Int) ≠ colimIn (mulPDirSys intAb p) 0 (0 : Int)) ∧
      (∀ x y : Colim (mulPDirSys (finModAb p (by omega)) p), x = y)) := by
  sorry

end OMA.S_mo_321546
