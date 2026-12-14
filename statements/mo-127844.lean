import Mathlib.Logic.Basic

/-!
# Bisections in Kan Complexes (MathOverflow 127844)

This file formalizes the generalization of the group of bisections of a groupoid
to Kan complexes (weak $\infty$-groupoids):

1. Classical group of bisections $\mathrm{Bis}(\mathcal{G})$ of a groupoid
   $\mathcal{G} \rightrightarrows M$ under the convolution product
   $(b_1 \star b_2)(m) = b_1(d_0(b_2(m))) * b_2(m)$ with unit $s_0$.
2. Simplicial sets, horns $\Lambda^{n+1}_k$, Kan complexes, Kan bisections,
   $\Lambda^2_1$-composition (`IsComposite`), and 2-simplex homotopy (`BisHomotopic`).
3. Weak / homotopy group structure on $\pi_0(\mathrm{Bis}(X)) = \mathrm{Quot}(\mathrm{BisHomotopic})$
   for any Kan complex $X$, proving that composition is well-defined up to homotopy,
   independent of horn-filler choices, associative/unital/invertible up to homotopy,
   and yields a group homomorphism to $\mathrm{Aut}(X_0)$.
4. Faithful recovery of the classical groupoid bisection group via the simplicial nerve
   $N(\mathcal{G})$: $N(\mathcal{G})$ is a Kan complex in all dimensions, homotopy collapses
   to strict equality, composition collapses to $\star$, and
   $\mathrm{Bis}(\mathcal{G}) \cong \pi_0(\mathrm{Bis}(N(\mathcal{G})))$.
5. Strictness obstruction: there exists a Kan complex $K$ and bisections $\sigma_1, \sigma_2$
   admitting two distinct $\Lambda^2_1$-composites $\tau_1 \neq \tau_2$, demonstrating why
   the strict associative product must be replaced by horn-filling up to homotopy.
-/

namespace OMA.S_mo_127844

/-! ### 1. Constructive Bijections and Group Structures -/

/-- A constructive bijection between two types. -/
structure Bijection (α β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y

/-- A group structure on a type `α`. -/
structure GroupStruct (α : Type) where
  mul : α → α → α
  one : α
  inv : α → α
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_left_inv : ∀ a, mul (inv a) a = one
  mul_right_inv : ∀ a, mul a (inv a) = one

/-- A group homomorphism between two `GroupStruct`s. -/
structure GroupHom {α β : Type} (GA : GroupStruct α) (GB : GroupStruct β) where
  toFun : α → β
  map_mul : ∀ x y, toFun (GA.mul x y) = GB.mul (toFun x) (toFun y)
  map_one : toFun GA.one = GB.one

/-- A group isomorphism between two `GroupStruct`s. -/
structure GroupIso {α β : Type} (GA : GroupStruct α) (GB : GroupStruct β) where
  toHom : GroupHom GA GB
  invHom : GroupHom GB GA
  left_inv : ∀ x, invHom.toFun (toHom.toFun x) = x
  right_inv : ∀ y, toHom.toFun (invHom.toFun y) = y

/-- The group of bijections (automorphisms) of a type `α` under composition. -/
def autGroupStruct (α : Type) : GroupStruct (Bijection α α) where
  mul f g :=
    { toFun := fun x => f.toFun (g.toFun x)
      invFun := fun y => g.invFun (f.invFun y)
      left_inv := fun x => by rw [f.left_inv, g.left_inv]
      right_inv := fun y => by rw [g.right_inv, f.right_inv] }
  one :=
    { toFun := id
      invFun := id
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  inv f :=
    { toFun := f.invFun
      invFun := f.toFun
      left_inv := f.right_inv
      right_inv := f.left_inv }
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  mul_left_inv f := by
    cases f with
    | mk toF invF li ri =>
      have h1 : (fun x => invF (toF x)) = id := funext li
      congr
  mul_right_inv f := by
    cases f with
    | mk toF invF li ri =>
      have h1 : (fun x => toF (invF x)) = id := funext ri
      congr

/-! ### 2. Groupoids and Their Classical Group of Bisections -/

/-- A small groupoid `G ⇉ M` with target `tgt` ($d_0$), source `src` ($d_1$),
units `unit` ($s_0$), partial product `comp`, and inverses `inv`. -/
structure Groupoid where
  Obj : Type
  Arr : Type
  tgt : Arr → Obj
  src : Arr → Obj
  unit : Obj → Arr
  comp : (g f : Arr) → src g = tgt f → Arr
  inv : Arr → Arr
  tgt_unit : ∀ m, tgt (unit m) = m
  src_unit : ∀ m, src (unit m) = m
  tgt_comp : ∀ g f (h : src g = tgt f), tgt (comp g f h) = tgt g
  src_comp : ∀ g f (h : src g = tgt f), src (comp g f h) = src f
  tgt_inv : ∀ f, tgt (inv f) = src f
  src_inv : ∀ f, src (inv f) = tgt f
  comp_assoc : ∀ h g f (h1 : src h = tgt g) (h2 : src g = tgt f),
    comp (comp h g h1) f ((src_comp h g h1).trans h2) =
    comp h (comp g f h2) (h1.trans (tgt_comp g f h2).symm)
  comp_unit_right : ∀ f, comp f (unit (src f)) (tgt_unit (src f)).symm = f
  comp_unit_left : ∀ f, comp (unit (tgt f)) f (src_unit (tgt f)) = f
  comp_inv_left : ∀ f, comp (inv f) f (src_inv f) = unit (src f)
  comp_inv_right : ∀ f, comp f (inv f) (tgt_inv f).symm = unit (tgt f)

/-- A bisection of a groupoid `G`: a section `σ : Obj → Arr` of `src` ($d_1$)
such that `tgt ∘ σ : Obj → Obj` is a bijection. -/
structure GroupoidBisection (G : Groupoid) where
  sectionMap : G.Obj → G.Arr
  src_eq : ∀ m, G.src (sectionMap m) = m
  tgtBijection : Bijection G.Obj G.Obj
  tgt_eq : ∀ m, G.tgt (sectionMap m) = tgtBijection.toFun m

/-- The convolution product `(b₁ ⋆ b₂)(m) = b₁(d₀(b₂(m))) * b₂(m)` of groupoid bisections. -/
def groupoidBisMul (G : Groupoid) (b₁ b₂ : GroupoidBisection G) : GroupoidBisection G where
  sectionMap m :=
    G.comp (b₁.sectionMap (b₂.tgtBijection.toFun m)) (b₂.sectionMap m)
      ((b₁.src_eq (b₂.tgtBijection.toFun m)).trans (b₂.tgt_eq m).symm)
  src_eq m := (G.src_comp _ _ _).trans (b₂.src_eq m)
  tgtBijection := (autGroupStruct G.Obj).mul b₁.tgtBijection b₂.tgtBijection
  tgt_eq m := (G.tgt_comp _ _ _).trans (b₁.tgt_eq (b₂.tgtBijection.toFun m))

/-- The unit bisection `s₀` of a groupoid `G`. -/
def groupoidBisOne (G : Groupoid) : GroupoidBisection G where
  sectionMap := G.unit
  src_eq := G.src_unit
  tgtBijection := (autGroupStruct G.Obj).one
  tgt_eq := G.tgt_unit

/-- The inverse of a groupoid bisection. -/
def groupoidBisInv (G : Groupoid) (b : GroupoidBisection G) : GroupoidBisection G where
  sectionMap m := G.inv (b.sectionMap (b.tgtBijection.invFun m))
  src_eq m := (G.src_inv _).trans ((b.tgt_eq _).trans (b.tgtBijection.right_inv m))
  tgtBijection := (autGroupStruct G.Obj).inv b.tgtBijection
  tgt_eq m := (G.tgt_inv _).trans (b.src_eq (b.tgtBijection.invFun m))

/-! ### 3. Simplicial Sets, Horns, Kan Complexes, and Kan Bisections -/

/-- A simplicial set with all face maps `d_i` and degeneracy maps `s_i`
satisfying the standard simplicial identities. -/
structure SimplicialSet where
  obj : Nat → Type
  face : (n : Nat) → Fin (n + 2) → obj (n + 1) → obj n
  degen : (n : Nat) → Fin (n + 1) → obj n → obj (n + 1)
  face_face : ∀ (n : Nat) (i j : Fin (n + 2)), i.val ≤ j.val → ∀ x,
    face n i (face (n + 1) j.succ x) = face n j (face (n + 1) i.castSucc x)
  degen_degen : ∀ (n : Nat) (i j : Fin (n + 1)), i.val ≤ j.val → ∀ x,
    degen (n + 1) i.castSucc (degen n j x) = degen (n + 1) j.succ (degen n i x)
  face_degen_lt : ∀ (n : Nat) (i j : Fin (n + 1)), i.val ≤ j.val → ∀ x,
    face (n + 1) i.castSucc.castSucc (degen (n + 1) j.succ x) =
    degen n j (face n i.castSucc x)
  face_degen_eq_left : ∀ (n : Nat) (i : Fin (n + 1)) (x : obj n),
    face n i.castSucc (degen n i x) = x
  face_degen_eq_right : ∀ (n : Nat) (i : Fin (n + 1)) (x : obj n),
    face n i.succ (degen n i x) = x
  face_degen_gt : ∀ (n : Nat) (i j : Fin (n + 1)), j.val ≤ i.val → ∀ x,
    face (n + 1) i.succ.succ (degen (n + 1) j.castSucc x) =
    degen n j (face n i.succ x)

/-- Compatibility condition for a $\Lambda^{n+1}_k$-horn in a simplicial set `X`. -/
def HornCompat (X : SimplicialSet) : (n : Nat) → (k : Fin (n + 2)) →
    ((i : Fin (n + 2)) → i ≠ k → X.obj n) → Prop
  | 0, _, _ => True
  | m + 1, k, faceVal =>
    ∀ (i j : Fin (m + 2)), i.val ≤ j.val →
      ∀ (hi : i.castSucc ≠ k) (hj : j.succ ≠ k),
        X.face m i (faceVal j.succ hj) = X.face m j (faceVal i.castSucc hi)

/-- A $\Lambda^{n+1}_k$-horn in a simplicial set `X`. -/
structure Horn (X : SimplicialSet) (n : Nat) (k : Fin (n + 2)) where
  faceVal : (i : Fin (n + 2)) → i ≠ k → X.obj n
  compat : HornCompat X n k faceVal

/-- A filler of a $\Lambda^{n+1}_k$-horn in `X`. -/
structure HornFiller (X : SimplicialSet) (n : Nat) (k : Fin (n + 2)) (h : Horn X n k) where
  simplex : X.obj (n + 1)
  fills : ∀ (i : Fin (n + 2)) (hi : i ≠ k), X.face n i simplex = h.faceVal i hi

/-- A Kan complex: a simplicial set equipped with fillers for all horns $\Lambda^{n+1}_k$. -/
structure KanComplex extends SimplicialSet where
  fill : ∀ (n : Nat) (k : Fin (n + 2)) (h : Horn toSimplicialSet n k),
    HornFiller toSimplicialSet n k h

/-- A bisection of a simplicial set / Kan complex `X`:
a map $\sigma : X_0 \to X_1$ with $d_1(\sigma(x)) = x$ and $d_0 \circ \sigma$ bijective. -/
structure KanBisection (X : SimplicialSet) where
  sectionMap : X.obj 0 → X.obj 1
  src_eq : ∀ x, X.face 0 ⟨1, by omega⟩ (sectionMap x) = x
  tgtBijection : Bijection (X.obj 0) (X.obj 0)
  tgt_eq : ∀ x, X.face 0 ⟨0, by omega⟩ (sectionMap x) = tgtBijection.toFun x

/-- The degenerate unit bisection $s_0 : X_0 \to X_1$ of any simplicial set `X`. -/
def kanBisOne (X : SimplicialSet) : KanBisection X where
  sectionMap x := X.degen 0 ⟨0, by omega⟩ x
  src_eq x := X.face_degen_eq_right 0 ⟨0, by omega⟩ x
  tgtBijection := (autGroupStruct (X.obj 0)).one
  tgt_eq x := X.face_degen_eq_left 0 ⟨0, by omega⟩ x

/-- The $\Lambda^2_1$-composition relation for bisections of a simplicial set `X`:
`τ` is a composite of `σ₁` and `σ₂` if for every vertex `x` there is a 2-simplex `γ`
with $d_2 \gamma = \sigma_2(x)$, $d_0 \gamma = \sigma_1(d_0(\sigma_2(x)))$, and $d_1 \gamma = \tau(x)$. -/
def IsComposite (X : SimplicialSet) (σ₁ σ₂ τ : KanBisection X) : Prop :=
  ∀ x : X.obj 0, ∃ γ : X.obj 2,
    X.face 1 ⟨2, by omega⟩ γ = σ₂.sectionMap x ∧
    X.face 1 ⟨0, by omega⟩ γ = σ₁.sectionMap (σ₂.tgtBijection.toFun x) ∧
    X.face 1 ⟨1, by omega⟩ γ = τ.sectionMap x

/-- The 2-simplex homotopy relation between two bisections of a simplicial set `X`:
for every vertex `x` there is a 2-simplex `α` with $d_2 \alpha = s_0(x)$,
$d_1 \alpha = \sigma(x)$, and $d_0 \alpha = \tau(x)$. -/
def BisHomotopic (X : SimplicialSet) (σ τ : KanBisection X) : Prop :=
  ∀ x : X.obj 0, ∃ α : X.obj 2,
    X.face 1 ⟨2, by omega⟩ α = X.degen 0 ⟨0, by omega⟩ x ∧
    X.face 1 ⟨1, by omega⟩ α = σ.sectionMap x ∧
    X.face 1 ⟨0, by omega⟩ α = τ.sectionMap x

/-- The set of homotopy classes of bisections $\pi_0(\mathrm{Bis}(X))$. -/
def BisGroup (X : KanComplex) : Type :=
  Quot (BisHomotopic X.toSimplicialSet)

/-! ### 4. The Simplicial Nerve of a Groupoid -/

/-- Cosimplicial face map $\delta_r : \mathrm{Fin}(n+1) \to \mathrm{Fin}(n+2)$. -/
def cosimpFace (n : Nat) (r : Fin (n + 2)) (i : Fin (n + 1)) : Fin (n + 2) :=
  if i.val < r.val then i.castSucc else i.succ

/-- Cosimplicial degeneracy map $\sigma_r : \mathrm{Fin}(n+2) \to \mathrm{Fin}(n+1)$. -/
def cosimpDegen (n : Nat) (r : Fin (n + 1)) (i : Fin (n + 2)) : Fin (n + 1) :=
  if h : i.val ≤ r.val then ⟨i.val, by omega⟩ else ⟨i.val - 1, by omega⟩

/-- An $n$-simplex of the nerve $N(\mathcal{G})$ of a groupoid $\mathcal{G}$:
a functor $[n] \to \mathcal{G}$. -/
structure NerveSimplex (G : Groupoid) (n : Nat) where
  vert : Fin (n + 1) → G.Obj
  edge : ∀ (i j : Fin (n + 1)), i.val ≤ j.val → G.Arr
  src_edge : ∀ i j (h : i.val ≤ j.val), G.src (edge i j h) = vert i
  tgt_edge : ∀ i j (h : i.val ≤ j.val), G.tgt (edge i j h) = vert j
  edge_refl : ∀ i, edge i i (Nat.le_refl _) = G.unit (vert i)
  edge_comp : ∀ i j l (hij : i.val ≤ j.val) (hjl : j.val ≤ l.val),
    G.comp (edge j l hjl) (edge i j hij) ((src_edge j l hjl).trans (tgt_edge i j hij).symm) =
    edge i l (Nat.le_trans hij hjl)

/-- Face map $d_r$ on nerve simplices via precomposition with `cosimpFace`. -/
def nerveFace (G : Groupoid) (n : Nat) (r : Fin (n + 2))
    (s : NerveSimplex G (n + 1)) : NerveSimplex G n where
  vert i := s.vert (cosimpFace n r i)
  edge i j hij := s.edge (cosimpFace n r i) (cosimpFace n r j) (by
    unfold cosimpFace; split <;> split <;> simp_all <;> omega)
  src_edge _ _ _ := s.src_edge _ _ _
  tgt_edge _ _ _ := s.tgt_edge _ _ _
  edge_refl _ := s.edge_refl _
  edge_comp _ _ _ _ _ := s.edge_comp _ _ _ _ _

/-- Degeneracy map $s_r$ on nerve simplices via precomposition with `cosimpDegen`. -/
def nerveDegen (G : Groupoid) (n : Nat) (r : Fin (n + 1))
    (s : NerveSimplex G n) : NerveSimplex G (n + 1) where
  vert i := s.vert (cosimpDegen n r i)
  edge i j hij := s.edge (cosimpDegen n r i) (cosimpDegen n r j) (by
    unfold cosimpDegen; split <;> split <;> simp_all <;> omega)
  src_edge _ _ _ := s.src_edge _ _ _
  tgt_edge _ _ _ := s.tgt_edge _ _ _
  edge_refl _ := s.edge_refl _
  edge_comp _ _ _ _ _ := s.edge_comp _ _ _ _ _

/-- A simplicial set `X` is the simplicial nerve of a groupoid `G` if its `n`-simplices
are `NerveSimplex G n` with face and degeneracy maps `nerveFace` and `nerveDegen`
in every dimension `n`. -/
def IsGroupoidNerve (G : Groupoid) (X : SimplicialSet) : Prop :=
  ∃ hobj : ∀ n, X.obj n = NerveSimplex G n,
    (∀ (n : Nat) (r : Fin (n + 2)) (s : NerveSimplex G (n + 1)),
      cast (hobj n) (X.face n r (cast (hobj (n + 1)).symm s)) = nerveFace G n r s) ∧
    (∀ (n : Nat) (r : Fin (n + 1)) (s : NerveSimplex G n),
      cast (hobj (n + 1)) (X.degen n r (cast (hobj n).symm s)) = nerveDegen G n r s)

/-! ### 5. Main Theorem Statement -/

/-- **Main Theorem (Bisections in Kan Complexes — MO 127844)**:

1. **Classical groupoid bisections**: For every groupoid `G`, the set `GroupoidBisection G`
   forms a group under `groupoidBisMul`, `groupoidBisOne`, `groupoidBisInv`.
2. **Homotopy bisection group of a Kan complex**: For every Kan complex `X`:
   - `BisHomotopic X.toSimplicialSet` is an equivalence relation on `KanBisection X.toSimplicialSet`
     that preserves the induced bijection on `X.obj 0`;
   - `IsComposite` is total (every pair of bisections admits a composite) and well-defined
     up to `BisHomotopic` (independent of horn fillers);
   - `BisGroup X` carries a group structure `GX` whose multiplication is realized by `IsComposite`,
     whose identity is the class of `kanBisOne X.toSimplicialSet`, and which admits a canonical
     group homomorphism `GX → autGroupStruct (X.obj 0)` sending `[σ]` to `σ.tgtBijection`.
3. **Faithful recovery of the classical groupoid case**: For every groupoid `G`, there exists
   a Kan complex `NG` realizing the simplicial nerve of `G` (`IsGroupoidNerve G NG.toSimplicialSet`),
   in which `BisHomotopic` collapses to equality (`σ.sectionMap = τ.sectionMap`), and whose
   homotopy bisection group `BisGroup NG` is canonically isomorphic as a group to
   `GroupoidBisection G`.
4. **Strictness obstruction in higher Kan complexes**: There exists a Kan complex `K` and
   bisections `σ₁, σ₂, τ₁, τ₂` of `K` such that both `τ₁` and `τ₂` are $\Lambda^2_1$-composites
   of `σ₁` and `σ₂`, yet `τ₁.sectionMap ≠ τ₂.sectionMap`.
-/
theorem main :
    -- Part 1: Classical group of bisections of any groupoid
    (∀ G : Groupoid, ∃ GG : GroupStruct (GroupoidBisection G),
      GG.mul = groupoidBisMul G ∧
      GG.one = groupoidBisOne G ∧
      GG.inv = groupoidBisInv G) ∧
    -- Part 2: Weak / homotopy group structure on bisections of any Kan complex
    (∀ X : KanComplex,
      (∀ σ : KanBisection X.toSimplicialSet, BisHomotopic X.toSimplicialSet σ σ) ∧
      (∀ σ τ : KanBisection X.toSimplicialSet,
        BisHomotopic X.toSimplicialSet σ τ → BisHomotopic X.toSimplicialSet τ σ) ∧
      (∀ σ τ ρ : KanBisection X.toSimplicialSet,
        BisHomotopic X.toSimplicialSet σ τ → BisHomotopic X.toSimplicialSet τ ρ →
        BisHomotopic X.toSimplicialSet σ ρ) ∧
      (∀ σ τ : KanBisection X.toSimplicialSet,
        BisHomotopic X.toSimplicialSet σ τ → σ.tgtBijection = τ.tgtBijection) ∧
      (∀ σ₁ σ₂ : KanBisection X.toSimplicialSet,
        ∃ τ : KanBisection X.toSimplicialSet, IsComposite X.toSimplicialSet σ₁ σ₂ τ) ∧
      (∀ σ₁ σ₁' σ₂ σ₂' τ τ' : KanBisection X.toSimplicialSet,
        BisHomotopic X.toSimplicialSet σ₁ σ₁' →
        BisHomotopic X.toSimplicialSet σ₂ σ₂' →
        IsComposite X.toSimplicialSet σ₁ σ₂ τ →
        IsComposite X.toSimplicialSet σ₁' σ₂' τ' →
        BisHomotopic X.toSimplicialSet τ τ') ∧
      (∃ (GX : GroupStruct (BisGroup X)) (Φ : GroupHom GX (autGroupStruct (X.obj 0))),
        GX.one = Quot.mk _ (kanBisOne X.toSimplicialSet) ∧
        (∀ σ₁ σ₂ τ : KanBisection X.toSimplicialSet,
          IsComposite X.toSimplicialSet σ₁ σ₂ τ →
          GX.mul (Quot.mk _ σ₁) (Quot.mk _ σ₂) = Quot.mk _ τ) ∧
        (∀ σ : KanBisection X.toSimplicialSet,
          Φ.toFun (Quot.mk _ σ) = σ.tgtBijection))) ∧
    -- Part 3: Faithful recovery of the classical groupoid case via the nerve
    (∀ G : Groupoid, ∃ (NG : KanComplex) (GG : GroupStruct (GroupoidBisection G))
        (GNG : GroupStruct (BisGroup NG)),
      IsGroupoidNerve G NG.toSimplicialSet ∧
      GG.mul = groupoidBisMul G ∧
      GG.one = groupoidBisOne G ∧
      GG.inv = groupoidBisInv G ∧
      (∀ σ τ : KanBisection NG.toSimplicialSet,
        BisHomotopic NG.toSimplicialSet σ τ ↔ σ.sectionMap = τ.sectionMap) ∧
      (∀ σ₁ σ₂ τ : KanBisection NG.toSimplicialSet,
        IsComposite NG.toSimplicialSet σ₁ σ₂ τ →
        GNG.mul (Quot.mk _ σ₁) (Quot.mk _ σ₂) = Quot.mk _ τ) ∧
      Nonempty (GroupIso GG GNG)) ∧
    -- Part 4: Strictness obstruction in genuine higher Kan complexes
    (∃ (K : KanComplex) (σ₁ σ₂ τ₁ τ₂ : KanBisection K.toSimplicialSet),
      IsComposite K.toSimplicialSet σ₁ σ₂ τ₁ ∧
      IsComposite K.toSimplicialSet σ₁ σ₂ τ₂ ∧
      τ₁.sectionMap ≠ τ₂.sectionMap) := by
  sorry

end OMA.S_mo_127844
