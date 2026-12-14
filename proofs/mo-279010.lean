import OMAStatements.S_mo_279010

-- Crux: For every universe u, every L : LoopRepresentative (bar H₂.{u}),
-- and every f : pullback (L.adjoint twisting) (bundleProj A₂) ⟶ asGroups A₂,
--   edgeValue (f.app (deg 1)
--     ((pullbackInclusion A₂ (L.adjoint twisting)).app (deg 1) edgeOne)) = 0.
-- H₂ is constant C₂, A₂ is its simplicial nerve, and twisting is the product
-- of the three ordered edge labels in the iterated bar. The normalized
-- potential of edgeOne takes values 0 and 1 on the two positions.

namespace OMA.Mo279010

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open OMA.S_mo_279010

universe u

abbrev F₂ := ULift.{u} (ZMod 2)
abbrev C₂ := Multiplicative F₂.{u}

abbrev ord (n : ℕ) := SimplexCategory.mk n
abbrev deg (n : ℕ) := op (ord n)

abbrev H₂ : SGrp.{u} := (Functor.const _).obj (GrpCat.of C₂.{u})

def potentials (n : SimplexCategory) : Subgroup (Fin (n.len + 1) → C₂.{u}) where
  carrier := {x | x 0 = 1}
  one_mem' := rfl
  mul_mem' := by
    intro x y hx hy
    change x 0 * y 0 = 1
    rw [show x 0 = 1 from hx, show y 0 = 1 from hy, mul_one]
  inv_mem' := by
    intro x hx
    change (x 0)⁻¹ = 1
    rw [show x 0 = 1 from hx, inv_one]

def potentialRestrict {m n : SimplexCategory} (f : m ⟶ n) :
    potentials n →* potentials m where
  toFun x := ⟨fun i => (x.val (f.toOrderHom 0))⁻¹ * x.val (f.toOrderHom i),
    inv_mul_cancel _⟩
  map_one' := by
    apply Subtype.ext
    funext i
    exact inv_mul_cancel (1 : C₂)
  map_mul' x y := by
    apply Subtype.ext
    funext i
    change (_ * _ : C₂)⁻¹ * (_ * _) = (_⁻¹ * _) * (_⁻¹ * _)
    rw [mul_inv, mul_mul_mul_comm]

abbrev A₂ : SAb.{u} where
  obj n := CommGrpCat.of (potentials n.unop)
  map f := CommGrpCat.ofHom (potentialRestrict f.unop)
  map_id n := by
    apply CommGrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply Subtype.ext
    funext i
    change (x.val ((𝟙 n.unop : n.unop ⟶ n.unop).toOrderHom 0))⁻¹ *
      x.val ((𝟙 n.unop : n.unop ⟶ n.unop).toOrderHom i) = x.val i
    simp [SimplexCategory.id_toOrderHom, show x.val 0 = 1 from x.property]
  map_comp f g := by
    apply CommGrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply Subtype.ext
    funext i
    change (_ : C₂)⁻¹ * _ = (_ * _)⁻¹ * (_ * _)
    simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
    rfl

def value {n : SimplexCategory} (x : potentials n) (i : Fin (n.len + 1)) : F₂ :=
  Multiplicative.toAdd (x.val i)

@[simp] lemma value_zero {n : SimplexCategory} (x : potentials n) : value x 0 = 0 :=
  congrArg Multiplicative.toAdd x.property

@[simp] lemma value_mul {n : SimplexCategory} (x y : potentials n) (i : Fin (n.len + 1)) :
    value (x * y) i = value x i + value y i := rfl

@[simp] lemma value_inv {n : SimplexCategory} (x : potentials n) (i : Fin (n.len + 1)) :
    value x⁻¹ i = -value x i := rfl

@[simp] lemma value_one {n : SimplexCategory} (i : Fin (n.len + 1)) :
    value (1 : potentials n) i = 0 := rfl

lemma value_restrict {m n : SimplexCategory} (f : m ⟶ n) (x : potentials n)
    (i : Fin (m.len + 1)) :
    value (potentialRestrict f x) i =
      -value x (f.toOrderHom 0) + value x (f.toOrderHom i) := rfl

def mkPotential {n : SimplexCategory} (v : Fin (n.len + 1) → F₂.{u})
    (hv : v 0 = 0) : potentials n :=
  ⟨fun i => Multiplicative.ofAdd (v i), congrArg Multiplicative.ofAdd hv⟩

lemma potential_ext {n : SimplexCategory} {x y : potentials n}
    (h : ∀ i, value x i = value y i) : x = y :=
  Subtype.ext (funext h)

def edgeValue (x : potentials (ord 1)) : F₂ :=
  value x 1

def edgeOne : potentials (ord 1) :=
  mkPotential (Fin.cases 0 (fun _ => 1)) rfl

@[simp] lemma edgeOne_value : edgeValue edgeOne = 1 := rfl

lemma potential_at_zero (x : potentials.{u} (ord 0)) : x = 1 := by
  apply potential_ext
  intro i
  fin_cases i
  exact value_zero x

def pairMap {n : SimplexCategory} (a b : Fin (n.len + 1)) (h : a ≤ b) :
    ord 1 ⟶ n :=
  SimplexCategory.Hom.mk ⟨Fin.cases a (fun _ => b), by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact h
    · exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) hij)
    · exact le_rfl⟩

def edgeAt {n : SimplexCategory} (x : BarSimplex H₂.{u} n)
    (a b : Fin (n.len + 1)) (h : a ≤ b) : F₂.{u} :=
  Multiplicative.toAdd (x.val (ord 0) ⟨SimplexCategory.const _ _ b, a, b, h, le_rfl⟩)

lemma edge_at_tail {n p : SimplexCategory} (x : BarSimplex H₂.{u} n)
    (α : p ⟶ n) (a b : Fin (n.len + 1)) (h : a ≤ b) (hb : b ≤ α.toOrderHom 0) :
    Multiplicative.toAdd (x.val p ⟨α, a, b, h, hb⟩) = edgeAt x a b h := by
  have ht := x.property.naturality (SimplexCategory.const (ord 0) p 0) α a b h hb
  have h0 := x.property.naturality (SimplexCategory.const (ord 0) (ord 1) 0)
    (pairMap b (α.toOrderHom 0) hb) a b h (by exact le_rfl)
  have h1 := x.property.naturality (SimplexCategory.const (ord 0) (ord 1) 1)
    (pairMap b (α.toOrderHom 0) hb) a b h (by exact le_rfl)
  change x.val p _ = x.val (ord 0) _ at ht
  change x.val (ord 1) _ = x.val (ord 0) _ at h0 h1
  exact congrArg Multiplicative.toAdd (ht.trans (h1.symm.trans h0))

@[simp] lemma edgeAt_diag {n : SimplexCategory} (x : BarSimplex H₂.{u} n)
    (a : Fin (n.len + 1)) : edgeAt x a a le_rfl = 0 :=
  congrArg Multiplicative.toAdd (x.property.identity _ _ _ _)

lemma edgeAt_add {n : SimplexCategory} (x : BarSimplex H₂.{u} n)
    (a b c : Fin (n.len + 1)) (hab : a ≤ b) (hbc : b ≤ c) :
    edgeAt x a b hab + edgeAt x b c hbc = edgeAt x a c (hab.trans hbc) := by
  let α := SimplexCategory.const (ord 0) n c
  have h₁ := edge_at_tail x α a b hab hbc
  have h₂ := edge_at_tail x α b c hbc le_rfl
  have h₃ := edge_at_tail x α a c (hab.trans hbc) le_rfl
  rw [← h₁, ← h₂, ← h₃]
  exact congrArg Multiplicative.toAdd (x.property.composition (ord 0) α a b c hab hbc le_rfl)

lemma edgeAt_restrict {m n : SimplexCategory} (f : m ⟶ n)
    (x : BarSimplex H₂.{u} n) (a b : Fin (m.len + 1)) (hab : a ≤ b) :
    edgeAt (barRestrict f x) a b hab =
      edgeAt x (f.toOrderHom a) (f.toOrderHom b) (f.toOrderHom.monotone hab) :=
  edge_at_tail x _ _ _ _ _

def word {n : SimplexCategory} (v : Fin (n.len + 1) → F₂.{u}) :
    BarSimplex H₂.{u} n :=
  ⟨fun _ i => Multiplicative.ofAdd (-v i.left + v i.right),
    ⟨fun _ _ a _ => neg_add_cancel (v a),
      fun _ _ a b c _ _ _ => by
        change (-v a + v b) + (-v b + v c) = -v a + v c
        abel,
      fun _ _ _ _ _ _ => rfl⟩⟩

def alternating (n : ℕ) : BarSimplex H₂.{u} (ord n) :=
  word (fun i => (i.val : F₂))

-- The product of three edge labels defines the twisting map.
def innerTwist {n p q : SimplexCategory} (x : BarSimplex H₂.{u} n)
    (i : EdgeIndex n p) (j : EdgeIndex p q) : potentials.{u} q :=
  mkPotential (fun k => edgeAt x i.left i.right i.ordered *
    edgeAt x (i.tail.toOrderHom j.left) (i.tail.toOrderHom j.right)
      (i.tail.toOrderHom.monotone j.ordered) *
    edgeAt x (i.tail.toOrderHom (j.tail.toOrderHom 0))
      (i.tail.toOrderHom (j.tail.toOrderHom k))
      (i.tail.toOrderHom.monotone (j.tail.toOrderHom.monotone (Fin.zero_le _))))
    (by rw [edgeAt_diag, mul_zero])

lemma innerTwist_nat {n p q r : SimplexCategory} (x : BarSimplex H₂.{u} n)
    (i : EdgeIndex n p) (j : EdgeIndex p q) (f : r ⟶ q) :
    potentialRestrict f (innerTwist x i j) =
      innerTwist x i ⟨f ≫ j.tail, j.left, j.right, j.ordered,
        j.beforeTail.trans (j.tail.toOrderHom.monotone (Fin.zero_le _))⟩ := by
  apply potential_ext
  intro k
  rw [value_restrict]
  let s (k : Fin (q.len + 1)) := i.tail.toOrderHom (j.tail.toOrderHom k)
  let v := edgeAt x i.left i.right i.ordered *
    edgeAt x (i.tail.toOrderHom j.left) (i.tail.toOrderHom j.right)
      (i.tail.toOrderHom.monotone j.ordered)
  change -(v * edgeAt x (s 0) (s (f.toOrderHom 0)) _) +
    v * edgeAt x (s 0) (s (f.toOrderHom k)) _ =
    v * edgeAt x (s (f.toOrderHom 0)) (s (f.toOrderHom k)) _
  have hh := edgeAt_add x (s 0) (s (f.toOrderHom 0)) (s (f.toOrderHom k))
    (i.tail.toOrderHom.monotone (j.tail.toOrderHom.monotone (Fin.zero_le _)))
    (i.tail.toOrderHom.monotone (j.tail.toOrderHom.monotone
      (f.toOrderHom.monotone (Fin.zero_le _))))
  rw [← hh]
  ring

def middleTwist {n p : SimplexCategory} (x : BarSimplex H₂.{u} n)
    (i : EdgeIndex n p) : barSubgroup A₂.{u} p :=
  ⟨fun q j => innerTwist x i j,
    ⟨by
      intro q α a ha
      apply potential_ext
      intro k
      change _ = 0
      dsimp [innerTwist, value, mkPotential]
      rw [edgeAt_diag, mul_zero, zero_mul],
    by
      intro q α a b c hab hbc hc
      apply potential_ext
      intro k
      rw [value_mul]
      dsimp [innerTwist, value, mkPotential]
      rw [← edgeAt_add x _ _ _ (i.tail.toOrderHom.monotone hab)
        (i.tail.toOrderHom.monotone hbc)]
      ring,
    fun θ α a b hab hb => innerTwist_nat x i ⟨α, a, b, hab, hb⟩ θ⟩⟩

def twistingAt {n : SimplexCategory} (x : BarSimplex H₂.{u} n) :
    BarSimplex (asGroups (barAb A₂)) n :=
  ⟨fun p i => middleTwist x i,
    ⟨by
      intro p α a ha
      apply Subtype.ext
      funext q j
      apply potential_ext
      intro k
      change _ = 0
      dsimp [middleTwist, innerTwist, value, mkPotential]
      rw [edgeAt_diag, zero_mul, zero_mul],
    by
      intro p α a b c hab hbc hc
      apply Subtype.ext
      funext q j
      apply potential_ext
      intro k
      change value (_ * _) k = _
      rw [value_mul]
      dsimp [middleTwist, innerTwist, value, mkPotential]
      rw [← edgeAt_add x a b c hab hbc]
      ring,
    by
      intros
      rfl⟩⟩

def twisting : bar H₂.{u} ⟶ bar (asGroups (barAb A₂)) where
  app _ := ↾twistingAt
  naturality := by
    intro n m f
    apply ConcreteCategory.hom_ext
    intro x
    change BarSimplex H₂ n.unop at x
    apply Subtype.ext
    funext p i
    apply Subtype.ext
    funext q j
    apply potential_ext
    intro k
    change value (innerTwist (barRestrict f.unop x) i j) k =
      value (innerTwist x (i.map f.unop) j) k
    dsimp [innerTwist, mkPotential, value, EdgeIndex.map, SimplexCategory.comp_toOrderHom]
    have h₀ := edgeAt_restrict f.unop x i.left i.right i.ordered
    have h₁ := edgeAt_restrict f.unop x (i.tail.toOrderHom j.left)
      (i.tail.toOrderHom j.right) (i.tail.toOrderHom.monotone j.ordered)
    have h₂ := edgeAt_restrict f.unop x (i.tail.toOrderHom (j.tail.toOrderHom 0))
      (i.tail.toOrderHom (j.tail.toOrderHom k))
      (i.tail.toOrderHom.monotone (j.tail.toOrderHom.monotone (Fin.zero_le _)))
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) h₀ h₁) h₂

lemma map_app_natural {F G : SGrp.{u}} (f : F ⟶ G) {m n : SimplexCategoryᵒᵖ}
    (d : m ⟶ n) (x : F.obj m) :
    f.app n (F.map d x) = G.map d (f.app m x) :=
  ConcreteCategory.congr_hom (f.naturality d) x

def τIndex (n : ℕ) : EdgeIndex (ord (n + 1)) (ord n) :=
  ⟨SimplexCategory.δ 0, 0, 1, by exact Fin.zero_le _, by exact le_rfl⟩

def unitAt (L : LoopRepresentative (bar H₂.{u})) {n : SimplexCategory}
    (x : BarSimplex H₂.{u} n) : BarSimplex L.group n :=
  L.unit.app (op n) x

lemma unitAt_restrict (L : LoopRepresentative (bar H₂.{u}))
    {m n : SimplexCategory} (f : m ⟶ n) (x : BarSimplex H₂.{u} n) :
    unitAt L (barRestrict f x) = barRestrict f (unitAt L x) :=
  ConcreteCategory.congr_hom (L.unit.naturality f.op) x

def τ (L : LoopRepresentative (bar H₂.{u})) {n : ℕ}
    (x : BarSimplex H₂.{u} (ord (n + 1))) : L.group.obj (deg n) :=
  (unitAt L x).val (ord n) (τIndex n)

noncomputable abbrev adj (L : LoopRepresentative (bar H₂.{u})) := L.adjoint twisting

lemma adj_τ (L : LoopRepresentative (bar H₂.{u})) {n : ℕ}
    (x : BarSimplex H₂.{u} (ord (n + 1))) :
    (adj L).app (deg n) (τ L x) = middleTwist x (τIndex n) := by
  have h : L.unit ≫ barMap (adj L) = twisting :=
    Classical.choose_spec (L.universal _ twisting).exists
  exact congrArg (fun z : BarSimplex (asGroups (barAb A₂)) (ord (n + 1)) =>
    z.val _ (τIndex n)) (ConcreteCategory.congr_hom (NatTrans.congr_app h (deg (n + 1))) x)

-- The degreewise section normalizes the vertex label at zero.
def liftBar {n : SimplexCategory} (x : barSubgroup A₂.{u} n) : bundleSubgroup A₂ n :=
  ⟨fun p i => x.val p ⟨i.tail, 0, i.vertex, Fin.zero_le _, i.beforeTail⟩,
    fun θ α a ha => x.property.naturality θ α 0 a (Fin.zero_le _) ha⟩

@[simp] lemma liftBar_inv {n : SimplexCategory} (x : barSubgroup A₂.{u} n) :
    liftBar x⁻¹ = (liftBar x)⁻¹ := rfl

lemma bundleEdges_liftBar {n : SimplexCategory} (x : barSubgroup A₂.{u} n) :
    bundleEdges (liftBar x) = x := by
  apply Subtype.ext
  funext p i
  change (x.val p ⟨i.tail, 0, i.left, _, _⟩ : potentials p)⁻¹ *
    x.val p ⟨i.tail, 0, i.right, _, _⟩ = x.val p i
  apply inv_mul_eq_iff_eq_mul.mpr
  exact (x.property.composition p i.tail 0 i.left i.right
    (Fin.zero_le _) i.ordered i.beforeTail).symm

def bundleConst {n : SimplexCategory} (a : potentials.{u} n) :
    bundleSubgroup A₂ n := (bundleInclusion A₂).app (op n) a

lemma bundleConst_one {n : SimplexCategory} : bundleConst (1 : potentials.{u} n) = 1 :=
  ((bundleInclusion A₂).app (op n)).hom.map_one

lemma liftBar_restrict {m n : SimplexCategory} (f : m ⟶ n) (x : barSubgroup A₂.{u} n) :
    bundleRestrict f (liftBar x) =
      bundleConst (x.val m ⟨f, 0, f.toOrderHom 0, Fin.zero_le _, le_rfl⟩) *
      liftBar (barAbRestrict A₂ f x) := by
  apply Subtype.ext
  funext p i
  change x.val p ⟨i.tail ≫ f, 0, f.toOrderHom i.vertex, _, _⟩ =
    potentialRestrict i.tail (x.val m ⟨f, 0, f.toOrderHom 0, _, _⟩) *
      x.val p ⟨i.tail ≫ f, f.toOrderHom 0, f.toOrderHom i.vertex, _, _⟩
  have h := x.property.naturality i.tail f 0 (f.toOrderHom 0) (Fin.zero_le _) le_rfl
  change potentialRestrict i.tail _ = _ at h
  rw [h]
  exact (x.property.composition p (i.tail ≫ f) 0 (f.toOrderHom 0) (f.toOrderHom i.vertex)
    (Fin.zero_le _) (f.toOrderHom.monotone (Fin.zero_le _))
    (f.toOrderHom.monotone i.beforeTail)).symm

lemma edges_congr {n p : SimplexCategory} {i j : EdgeIndex n p}
    (ht : i.tail = j.tail) (ha : i.left = j.left) (hb : i.right = j.right) : i = j := by
  cases i
  cases j
  cases ht
  cases ha
  cases hb
  rfl

lemma liftBar_restrict_fixed {m n : SimplexCategory} (f : m ⟶ n)
    (hf : f.toOrderHom 0 = 0) (x : barSubgroup A₂.{u} n) :
    bundleRestrict f (liftBar x) = liftBar (barAbRestrict A₂ f x) := by
  rw [liftBar_restrict]
  have h : x.val m ⟨f, 0, f.toOrderHom 0, Fin.zero_le _, le_rfl⟩ = 1 := by
    have he : (⟨f, 0, f.toOrderHom 0, Fin.zero_le _, le_rfl⟩ : EdgeIndex n m) =
        ⟨f, 0, 0, le_rfl, Fin.zero_le _⟩ := by
      exact edges_congr rfl rfl hf
    rw [he]
    exact x.property.identity _ _ _ _
  rw [h, bundleConst_one, one_mul]

noncomputable def pbIso {F G T : SGrp.{u}} (f : F ⟶ T) (g : G ⟶ T)
    (n : SimplexCategoryᵒᵖ) :
    (forget GrpCat).obj ((pullback f g).obj n) ≅
      Types.PullbackObj ((forget GrpCat).map (f.app n)) ((forget GrpCat).map (g.app n)) :=
  (forget GrpCat).mapIso (pullbackObjIso f g n) ≪≫
    PreservesPullback.iso (forget GrpCat) (f.app n) (g.app n) ≪≫
    Types.pullbackIsoPullback _ _

lemma pbIso_fst {F G T : SGrp.{u}} (f : F ⟶ T) (g : G ⟶ T)
    (n : SimplexCategoryᵒᵖ) (x : (pullback f g).obj n) :
    ((pbIso f g n).hom x).val.1 = (pullback.fst f g).app n x := by
  let α := (forget GrpCat).mapIso (pullbackObjIso f g n)
  let β := PreservesPullback.iso (forget GrpCat) (f.app n) (g.app n)
  change ((Types.pullbackIsoPullback _ _).hom (β.hom (α.hom x))).val.1 = _
  rw [Types.pullbackIsoPullback_hom_fst]
  have h := ConcreteCategory.congr_hom (PreservesPullback.iso_hom_fst
    (forget GrpCat) (f.app n) (g.app n)) (α.hom x)
  refine h.trans ?_
  exact ConcreteCategory.congr_hom (pullbackObjIso_hom_comp_fst f g n) x

lemma pbIso_snd {F G T : SGrp.{u}} (f : F ⟶ T) (g : G ⟶ T)
    (n : SimplexCategoryᵒᵖ) (x : (pullback f g).obj n) :
    ((pbIso f g n).hom x).val.2 = (pullback.snd f g).app n x := by
  let α := (forget GrpCat).mapIso (pullbackObjIso f g n)
  let β := PreservesPullback.iso (forget GrpCat) (f.app n) (g.app n)
  change ((Types.pullbackIsoPullback _ _).hom (β.hom (α.hom x))).val.2 = _
  rw [Types.pullbackIsoPullback_hom_snd]
  have h := ConcreteCategory.congr_hom (PreservesPullback.iso_hom_snd
    (forget GrpCat) (f.app n) (g.app n)) (α.hom x)
  refine h.trans ?_
  exact ConcreteCategory.congr_hom (pullbackObjIso_hom_comp_snd f g n) x

noncomputable abbrev P (L : LoopRepresentative (bar H₂.{u})) := pullback (adj L) (bundleProj A₂)

noncomputable abbrev pr₁ (L : LoopRepresentative (bar H₂.{u})) := pullback.fst (adj L) (bundleProj A₂)
noncomputable abbrev pr₂ (L : LoopRepresentative (bar H₂.{u})) := pullback.snd (adj L) (bundleProj A₂)
noncomputable abbrev inc (L : LoopRepresentative (bar H₂.{u})) := pullbackInclusion A₂ (adj L)

lemma pbExt (L : LoopRepresentative (bar H₂.{u})) {n : SimplexCategoryᵒᵖ}
    {x y : (P L).obj n} (h₁ : (pr₁ L).app n x = (pr₁ L).app n y)
    (h₂ : (pr₂ L).app n x = (pr₂ L).app n y) : x = y := by
  apply (ConcreteCategory.bijective_of_isIso (pbIso (adj L) (bundleProj A₂) n).hom).injective
  apply Subtype.ext
  exact Prod.ext (by rwa [pbIso_fst, pbIso_fst]) (by rwa [pbIso_snd, pbIso_snd])

noncomputable def liftAt (L : LoopRepresentative (bar H₂.{u})) {n : SimplexCategoryᵒᵖ}
    (x : L.group.obj n) : (P L).obj n :=
  (pbIso (adj L) (bundleProj A₂) n).inv
    ⟨(x, liftBar ((adj L).app n x)), (bundleEdges_liftBar _).symm⟩

@[simp] lemma liftAt_fst (L : LoopRepresentative (bar H₂.{u})) {n : SimplexCategoryᵒᵖ}
    (x : L.group.obj n) : (pr₁ L).app n (liftAt L x) = x := by
  rw [← pbIso_fst]
  exact congrArg (fun z => z.val.1)
    (ConcreteCategory.congr_hom (pbIso (adj L) (bundleProj A₂) n).inv_hom_id _)

@[simp] lemma liftAt_snd (L : LoopRepresentative (bar H₂.{u})) {n : SimplexCategoryᵒᵖ}
    (x : L.group.obj n) : (pr₂ L).app n (liftAt L x) = liftBar ((adj L).app n x) := by
  rw [← pbIso_snd]
  exact congrArg (fun z => z.val.2)
    (ConcreteCategory.congr_hom (pbIso (adj L) (bundleProj A₂) n).inv_hom_id _)

@[simp] lemma inc_fst (L : LoopRepresentative (bar H₂.{u})) {n : SimplexCategoryᵒᵖ}
    (x : (asGroups A₂).obj n) : (pr₁ L).app n ((inc L).app n x) = 1 :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _ _) n) x

@[simp] lemma inc_snd (L : LoopRepresentative (bar H₂.{u})) {n : SimplexCategoryᵒᵖ}
    (x : (asGroups A₂).obj n) :
    (pr₂ L).app n ((inc L).app n x) = (bundleInclusion A₂).app n x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd _ _ _) n) x

lemma liftAt_inv (L : LoopRepresentative (bar H₂.{u})) {n : SimplexCategoryᵒᵖ}
    (x : L.group.obj n) : liftAt L x⁻¹ = (liftAt L x)⁻¹ := by
  apply pbExt L
  · simp
  · let y : barSubgroup A₂ n.unop := (adj L).app n x
    have hy : (adj L).app n x⁻¹ = y⁻¹ := ((adj L).app n).hom.map_inv x
    have hl : (pr₂ L).app n (liftAt L x⁻¹) = (liftBar y)⁻¹ :=
      (liftAt_snd L x⁻¹).trans
        ((congrArg (liftBar (n := n.unop)) hy).trans (liftBar_inv y))
    have hr : (pr₂ L).app n ((liftAt L x)⁻¹) = (liftBar y)⁻¹ :=
      (((pr₂ L).app n).hom.map_inv (liftAt L x)).trans
        (congrArg (fun z : (bundleTotal A₂).obj n => z⁻¹) (liftAt_snd L x))
    exact hl.trans hr.symm

lemma liftAt_restrict (L : LoopRepresentative (bar H₂.{u})) {m n : SimplexCategory}
    (f : m ⟶ n) (x : L.group.obj (op n)) :
    (P L).map f.op (liftAt L x) =
      (inc L).app (op m)
        (((adj L).app (op n) x).val m ⟨f, 0, f.toOrderHom 0, Fin.zero_le _, le_rfl⟩) *
      liftAt L (L.group.map f.op x) := by
  apply pbExt L
  · rw [map_app_natural, map_mul, liftAt_fst, inc_fst, liftAt_fst, one_mul]
  · rw [map_app_natural, map_mul, liftAt_snd, inc_snd, liftAt_snd, map_app_natural]
    exact liftBar_restrict f _

lemma liftAt_restrict_fixed (L : LoopRepresentative (bar H₂.{u})) {m n : SimplexCategory}
    (f : m ⟶ n) (hf : f.toOrderHom 0 = 0) (x : L.group.obj (op n)) :
    (P L).map f.op (liftAt L x) = liftAt L (L.group.map f.op x) := by
  apply pbExt L
  · rw [map_app_natural, liftAt_fst, liftAt_fst]
  · rw [map_app_natural, liftAt_snd, liftAt_snd, map_app_natural]
    exact liftBar_restrict_fixed f hf _

abbrev face (n : ℕ) (i : Fin (n + 2)) : ord n ⟶ ord (n + 1) := SimplexCategory.δ i
abbrev degen (n : ℕ) (i : Fin (n + 1)) : ord (n + 1) ⟶ ord n := SimplexCategory.σ i

lemma word_restrict_ext {m n : SimplexCategory} (d : m ⟶ n)
    (v : Fin (n.len + 1) → F₂.{u}) (w : Fin (m.len + 1) → F₂.{u})
    (h : ∀ a b, -v (d.toOrderHom a) + v (d.toOrderHom b) = -w a + w b) :
    barRestrict d (word v) = word w := by
  apply Subtype.ext
  funext p i
  exact h i.left i.right

lemma alt_face_zero : barRestrict (face 2 0) (alternating.{u} 3) = alternating 2 := by
  apply word_restrict_ext
  intro a b
  fin_cases a <;> fin_cases b <;> decide

lemma alt_face_one : barRestrict (face 2 1) (alternating.{u} 3) =
    barRestrict (degen 1 0) (alternating 1) := by
  apply Subtype.ext
  funext p e
  have hh (a b : Fin 3) :
      -((face 2 1).toOrderHom a).val + (((face 2 1).toOrderHom b).val : F₂.{u}) =
      -((degen 1 0).toOrderHom a).val + (((degen 1 0).toOrderHom b).val : F₂.{u}) := by
    fin_cases a <;> fin_cases b <;> decide
  exact hh e.left e.right

lemma alt_face_two : barRestrict (face 2 2) (alternating.{u} 3) =
    barRestrict (degen 1 1) (alternating 1) := by
  apply Subtype.ext
  funext p e
  have hh (a b : Fin 3) :
      -((face 2 2).toOrderHom a).val + (((face 2 2).toOrderHom b).val : F₂.{u}) =
      -((degen 1 1).toOrderHom a).val + (((degen 1 1).toOrderHom b).val : F₂.{u}) := by
    fin_cases a <;> fin_cases b <;> decide
  exact hh e.left e.right

lemma alt_face_three : barRestrict (face 2 3) (alternating.{u} 3) = alternating 2 := by
  apply word_restrict_ext
  intro a b
  fin_cases a <;> fin_cases b <;> decide

lemma τ_restrict (L : LoopRepresentative (bar H₂.{u})) {m n : ℕ}
    (d : ord (m + 1) ⟶ ord n) (x : BarSimplex H₂.{u} (ord n)) :
    τ L (barRestrict d x) = (unitAt L x).val (ord m) ((τIndex m).map d) :=
  congrArg (fun s : BarSimplex L.group (ord (m + 1)) => s.val _ (τIndex m))
    (unitAt_restrict L d x)

lemma τ_degen_zero (L : LoopRepresentative (bar H₂.{u})) :
    τ L (barRestrict (degen 1 0) (alternating 1)) = 1 := by
  rw [τ_restrict]
  exact (unitAt L (alternating 1)).property.identity _ _ _ _

lemma τ_degen_one (L : LoopRepresentative (bar H₂.{u})) :
    τ L (barRestrict (degen 1 1) (alternating 1)) =
      L.group.map (degen 0 0).op (τ L (alternating 1)) := by
  rw [τ_restrict]
  have h := (unitAt L (alternating 1)).property.naturality
    (degen 0 0) (face 0 0) 0 1 (Fin.zero_le _) le_rfl
  change L.group.map (degen 0 0).op (τ L (alternating 1)) = _ at h
  rw [h]
  apply congrArg ((unitAt L (alternating 1)).val (ord 1))
  apply edges_congr
  · apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    fin_cases i <;> rfl
  · rfl
  · rfl

lemma τ_face_zero (L : LoopRepresentative (bar H₂.{u})) :
    L.group.map (face 1 0).op (τ L (alternating 3)) = (τ L (alternating 2))⁻¹ := by
  let U := unitAt L (alternating 3)
  let t : ord 1 ⟶ ord 3 := face 1 0 ≫ face 2 0
  have ht₀ : t = face 1 0 ≫ face 2 1 := by
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    fin_cases i <;> rfl
  have h := U.property.naturality (face 1 0) (face 2 0) 0 1 (Fin.zero_le _) le_rfl
  have hc := U.property.composition (ord 1) t 0 1 2
    (by decide) (by decide) (by decide)
  have hv := τ_restrict L (face 2 0) (alternating 3)
  rw [alt_face_zero] at hv
  have hw := τ_restrict L (face 2 1) (alternating 3)
  rw [alt_face_one, τ_degen_zero] at hw
  have hv' : U.val (ord 1) ⟨t, 1, 2, by decide, by decide⟩ = τ L (alternating 2) := hv.symm
  have hw' : U.val (ord 1) ⟨t, 0, 2, by decide, by decide⟩ = 1 := by
    rw [hw]
    apply congrArg (U.val (ord 1))
    exact edges_congr ht₀ rfl rfl
  change L.group.map (face 1 0).op (τ L (alternating 3)) =
    U.val (ord 1) ⟨t, 0, 1, by decide, by decide⟩ at h
  rw [h]
  apply eq_inv_of_mul_eq_one_left
  rw [← hv']
  exact hc.trans hw'

lemma τ_face_positive (L : LoopRepresentative (bar H₂.{u})) (i : Fin 2) :
    L.group.map (face 1 i.succ).op (τ L (alternating 3)) =
      τ L (barRestrict (face 2 i.succ.succ) (alternating 3)) := by
  rw [τ_restrict]
  have h := (unitAt L (alternating 3)).property.naturality
    (face 1 i.succ) (face 2 0) 0 1 (Fin.zero_le _) le_rfl
  change L.group.map (face 1 i.succ).op (τ L (alternating 3)) = _ at h
  rw [h]
  apply congrArg ((unitAt L (alternating 3)).val (ord 1))
  apply edges_congr
  · apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext j
    fin_cases i <;> fin_cases j <;> rfl
  · fin_cases i <;> rfl
  · fin_cases i <;> rfl

lemma twist_edge_one :
    (middleTwist (alternating.{u} 3) (τIndex 2)).val (ord 1) (τIndex 1) =
      edgeOne := by
  apply potential_ext
  intro j
  fin_cases j
  · simp
  · decide

lemma lift_face_zero (L : LoopRepresentative (bar H₂.{u})) :
    (P L).map (face 1 0).op (liftAt L (τ L (alternating 3))) =
      (inc L).app (deg 1) edgeOne * (liftAt L (τ L (alternating 2)))⁻¹ := by
  rw [liftAt_restrict, τ_face_zero, liftAt_inv, adj_τ]
  exact congrArg (fun x => (inc L).app (deg 1) x * (liftAt L (τ L (alternating 2)))⁻¹)
    twist_edge_one

lemma lift_face_one (L : LoopRepresentative (bar H₂.{u})) :
    (P L).map (face 1 1).op (liftAt L (τ L (alternating 3))) =
      (P L).map (degen 0 0).op (liftAt L (τ L (alternating 1))) := by
  have h := τ_face_positive L 0
  change L.group.map (face 1 1).op (τ L (alternating 3)) =
    τ L (barRestrict (face 2 2) (alternating 3)) at h
  rw [liftAt_restrict_fixed L _ (by rfl), liftAt_restrict_fixed L _ (by rfl),
    h, alt_face_two, τ_degen_one]

lemma lift_face_two (L : LoopRepresentative (bar H₂.{u})) :
    (P L).map (face 1 2).op (liftAt L (τ L (alternating 3))) =
      liftAt L (τ L (alternating 2)) := by
  have h := τ_face_positive L 1
  change L.group.map (face 1 2).op (τ L (alternating 3)) =
    τ L (barRestrict (face 2 3) (alternating 3)) at h
  rw [liftAt_restrict_fixed L _ (by rfl), h, alt_face_three]

lemma face_sum (x : potentials (ord 2)) :
    edgeValue (potentialRestrict (face 1 0) x) +
      edgeValue (potentialRestrict (face 1 2) x) =
        edgeValue (potentialRestrict (face 1 1) x) := by
  change (-value x 1 + value x 2) + (-value x 0 + value x 1) = -value x 0 + value x 2
  abel

lemma edge_obstruction (L : LoopRepresentative (bar H₂.{u})) (f : P L ⟶ asGroups A₂) :
    edgeValue (f.app (deg 1) ((inc L).app (deg 1) edgeOne)) = 0 := by
  have h := face_sum (f.app (deg 2) (liftAt L (τ L (alternating 3))))
  change edgeValue ((asGroups A₂).map (face 1 0).op _) +
    edgeValue ((asGroups A₂).map (face 1 2).op _) =
      edgeValue ((asGroups A₂).map (face 1 1).op _) at h
  rw [← map_app_natural, ← map_app_natural, ← map_app_natural,
    lift_face_zero, lift_face_one, lift_face_two, map_mul, map_inv,
    map_app_natural, potential_at_zero (f.app (deg 0) _), map_one] at h
  let a := edgeValue (f.app (deg 1) ((inc L).app (deg 1) edgeOne))
  let b := edgeValue (f.app (deg 1) (liftAt L (τ L (alternating 2))))
  change a + -b + b = 0 at h
  rw [add_assoc, neg_add_cancel, add_zero] at h
  exact h

-- A strict central extension over a constant group splits in this example.
lemma ker_at_zero {E : SGrp.{u}} {i : asGroups A₂.{u} ⟶ E} {p : E ⟶ H₂}
    (hc : degreewiseCentral i p) :
    Function.Bijective (p.app (deg 0)) := by
  refine ⟨?_, (hc _).2.1⟩
  intro x y h
  have hk : x * y⁻¹ ∈ (p.app (deg 0)).hom.ker := by
    change p.app (deg 0) (x * y⁻¹) = 1
    rw [map_mul, map_inv, h, mul_inv_cancel]
  rw [← (hc _).2.2.1] at hk
  obtain ⟨a, ha⟩ := hk
  change i.app (deg 0) a = x * y⁻¹ at ha
  rw [potential_at_zero a, map_one] at ha
  exact mul_inv_eq_one.mp ha.symm

def zeroArrow (n : SimplexCategory) : n ⟶ ord 0 := SimplexCategory.const _ _ 0

lemma to_zero_unique {n : SimplexCategory} (f g : n ⟶ ord 0) : f = g := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext j
  exact @Subsingleton.elim (Fin 1) inferInstance _ _

noncomputable def splitSection {E : SGrp.{u}} {i : asGroups A₂.{u} ⟶ E} {p : E ⟶ H₂}
    (hc : degreewiseCentral i p) : H₂ ⟶ E where
  app n := GrpCat.ofHom ((E.map (zeroArrow n.unop).op).hom.comp
    (MulEquiv.ofBijective (p.app (deg 0)).hom (ker_at_zero hc)).symm.toMonoidHom)
  naturality := by
    intro m n f
    apply ConcreteCategory.hom_ext
    intro x
    let y := (MulEquiv.ofBijective (p.app (deg 0)).hom (ker_at_zero hc)).symm x
    change E.map (zeroArrow n.unop).op y = E.map f (E.map (zeroArrow m.unop).op y)
    rw [← GrpCat.comp_apply, ← E.map_comp]
    have he : (zeroArrow n.unop).op = (zeroArrow m.unop).op ≫ f := by
      apply Quiver.Hom.unop_inj
      exact to_zero_unique _ _
    rw [he]

lemma splitSection_spec {E : SGrp.{u}} {i : asGroups A₂.{u} ⟶ E} {p : E ⟶ H₂}
    (hc : degreewiseCentral i p) (n : SimplexCategoryᵒᵖ) (x : H₂.obj n) :
    p.app n ((splitSection hc).app n x) = x := by
  let e := MulEquiv.ofBijective (p.app (deg 0)).hom (ker_at_zero hc)
  change p.app n (E.map (zeroArrow n.unop).op (e.symm x)) = x
  rw [map_app_natural]
  exact e.apply_symm_apply x

def kerPart {E : SGrp.{u}} (p : E ⟶ H₂) (s : H₂ ⟶ E)
    {n : SimplexCategoryᵒᵖ} (x : E.obj n) : E.obj n :=
  x * (s.app n (p.app n x))⁻¹

lemma kerPart_range {E : SGrp.{u}} {i : asGroups A₂.{u} ⟶ E} {p : E ⟶ H₂}
    (hc : degreewiseCentral i p) {n : SimplexCategoryᵒᵖ} (x : E.obj n) :
    kerPart p (splitSection hc) x ∈ (i.app n).hom.range := by
  rw [(hc n).2.2.1]
  change p.app n (x * ((splitSection hc).app n (p.app n x))⁻¹) = 1
  rw [map_mul, map_inv, splitSection_spec hc, mul_inv_cancel]

noncomputable def retractionAt {E : SGrp.{u}} {i : asGroups A₂.{u} ⟶ E} {p : E ⟶ H₂}
    (hc : degreewiseCentral i p) {n : SimplexCategoryᵒᵖ} (x : E.obj n) :
    (asGroups A₂).obj n :=
  Classical.choose (kerPart_range hc x)

lemma retractionAt_spec {E : SGrp.{u}} {i : asGroups A₂.{u} ⟶ E} {p : E ⟶ H₂}
    (hc : degreewiseCentral i p) {n : SimplexCategoryᵒᵖ} (x : E.obj n) :
    i.app n (retractionAt hc x) = kerPart p (splitSection hc) x :=
  Classical.choose_spec (kerPart_range hc x)

noncomputable def retraction {E : SGrp.{u}} {i : asGroups A₂.{u} ⟶ E} {p : E ⟶ H₂}
    (hc : degreewiseCentral i p) : E ⟶ asGroups A₂ where
  app n := GrpCat.ofHom
    { toFun := retractionAt hc
      map_one' := by
        apply (hc n).1
        rw [retractionAt_spec, map_one]
        change (1 : E.obj n) * (((splitSection hc).app n).hom ((p.app n).hom 1))⁻¹ = 1
        rw [(p.app n).hom.map_one, ((splitSection hc).app n).hom.map_one, inv_one, mul_one]
      map_mul' x y := by
        apply (hc n).1
        rw [map_mul, retractionAt_spec, retractionAt_spec, retractionAt_spec]
        let s := splitSection hc
        have h : kerPart p s y ∈ Subgroup.center (E.obj n) :=
          (hc n).2.2.2 (kerPart_range hc y)
        let b := (s.app n (p.app n x))⁻¹
        have hb : kerPart p s y * b = b * kerPart p s y :=
          (Subgroup.mem_center_iff.mp h b).symm
        change (x * y) * (s.app n (p.app n (x * y)))⁻¹ = (x * b) * kerPart p s y
        rw [map_mul, map_mul, mul_inv_rev, mul_assoc, ← mul_assoc y]
        change x * (kerPart p s y * b) = (x * b) * kerPart p s y
        rw [hb, mul_assoc] }
  naturality := by
    intro m n f
    apply ConcreteCategory.hom_ext
    intro x
    change retractionAt hc (E.map f x) = (asGroups A₂).map f (retractionAt hc x)
    apply (hc n).1
    rw [retractionAt_spec, map_app_natural, retractionAt_spec]
    unfold kerPart
    rw [map_mul, map_inv, ← map_app_natural, ← map_app_natural]

lemma retraction_spec {E : SGrp.{u}} {i : asGroups A₂.{u} ⟶ E} {p : E ⟶ H₂}
    (hc : degreewiseCentral i p) : i ≫ retraction hc = 𝟙 _ := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  change retractionAt hc (i.app n x) = x
  apply (hc n).1
  rw [retractionAt_spec]
  have h : p.app n (i.app n x) = 1 := by
    change i.app n x ∈ (p.app n).hom.ker
    rw [← (hc n).2.2.1]
    exact ⟨x, rfl⟩
  change (p.app n).hom (i.app n x) = 1 at h
  change (i.app n x) * (((splitSection hc).app n).hom ((p.app n).hom (i.app n x)))⁻¹ =
    i.app n x
  rw [h, ((splitSection hc).app n).hom.map_one, inv_one, mul_one]

open MonoidalCategory

abbrev I : SSet.{u} := SSet.stdSimplex.obj (ord 1)

structure Cylinder {X Y : SSet.{u}} (f g : X ⟶ Y) where
  h : X ⊗ I ⟶ Y
  left : SSet.ι₀ ≫ h = f
  right : SSet.ι₁ ≫ h = g

def Cylinder.ofHomotopy {X Y : SSet.{u}} {f g : X ⟶ Y} (h : SSet.Homotopy f g) :
    Cylinder f g :=
  ⟨h.h, h.h₀, h.h₁⟩

lemma endpoint_natural {X Y : SSet.{u}} (k : X ⟶ Y) :
    SSet.ι₀ ≫ (k ▷ I) = k ≫ SSet.ι₀ ∧ SSet.ι₁ ≫ (k ▷ I) = k ≫ SSet.ι₁ := by
  constructor <;> apply NatTrans.ext <;> funext n <;> rfl

def Cylinder.pre {X Y Z : SSet.{u}} {f g : Y ⟶ Z} (h : Cylinder f g) (k : X ⟶ Y) :
    Cylinder (k ≫ f) (k ≫ g) where
  h := (k ▷ I) ≫ h.h
  left := by rw [← Category.assoc, (endpoint_natural k).1, Category.assoc, h.left]
  right := by rw [← Category.assoc, (endpoint_natural k).2, Category.assoc, h.right]

def Cylinder.post {X Y Z : SSet.{u}} {f g : X ⟶ Y} (h : Cylinder f g) (k : Y ⟶ Z) :
    Cylinder (f ≫ k) (g ≫ k) where
  h := h.h ≫ k
  left := by rw [← Category.assoc, h.left]
  right := by rw [← Category.assoc, h.right]

abbrev nerveA : SSet.{u} := underlying (asGroups A₂)

-- Maps into the nerve up to cylinder homotopy detect the fiber edge.
def mapsToA (X : SSet.{u}) :=
  Quot (fun f g : X ⟶ nerveA => Nonempty (Cylinder f g))

def onMaps {X Y : SSet.{u}} (f : X ⟶ Y) : mapsToA Y → mapsToA X :=
  Quot.lift (fun h => Quot.mk _ (f ≫ h))
    (fun _ _ ⟨e⟩ => Quot.sound ⟨e.pre f⟩)

def detect : SGrp.{u} ⥤ (Type u)ᵒᵖ where
  obj X := op (mapsToA (underlying X))
  map f := (↾onMaps (Functor.whiskerRight f (forget GrpCat))).op
  map_id X := by
    apply Quiver.Hom.unop_inj
    apply ConcreteCategory.hom_ext
    intro x
    induction x using Quot.ind with
    | mk g => exact congrArg (Quot.mk _) (Category.id_comp g)
  map_comp f g := by
    apply Quiver.Hom.unop_inj
    apply ConcreteCategory.hom_ext
    intro x
    induction x using Quot.ind with
    | mk k =>
      let F := (Functor.whiskeringRight SimplexCategoryᵒᵖ GrpCat.{u} (Type u)).obj (forget GrpCat)
      change Quot.mk _ (F.map (f ≫ g) ≫ k) = Quot.mk _ (F.map f ≫ F.map g ≫ k)
      rw [F.map_comp, Category.assoc]

lemma detect_inverts : weakEquivalences.IsInvertedBy (detect.{u}) := by
  intro X Y f hf
  obtain ⟨v, ⟨h₀⟩, ⟨h₁⟩⟩ := hf
  apply (isIso_op_iff _).2
  let g := Functor.whiskerRight f (forget GrpCat)
  let inv : mapsToA (underlying X) ⟶ mapsToA (underlying Y) := ↾onMaps v
  have hi : (↾onMaps g : mapsToA (underlying Y) ⟶ mapsToA (underlying X)) ≫ inv = 𝟙 _ := by
    apply ConcreteCategory.hom_ext
    intro x
    induction x using Quot.ind with
    | mk k =>
      change Quot.mk _ (v ≫ g ≫ k) = Quot.mk _ k
      rw [← Category.assoc, ← Category.id_comp k]
      exact Quot.sound ⟨(Cylinder.ofHomotopy h₁).post k⟩
  have hj : inv ≫ (↾onMaps g : mapsToA (underlying Y) ⟶ mapsToA (underlying X)) = 𝟙 _ := by
    apply ConcreteCategory.hom_ext
    intro x
    induction x using Quot.ind with
    | mk k =>
      change Quot.mk _ (g ≫ v ≫ k) = Quot.mk _ k
      rw [← Category.assoc, ← Category.id_comp k]
      exact Quot.sound ⟨(Cylinder.ofHomotopy h₀).post k⟩
  let e : mapsToA (underlying Y) ≅ mapsToA (underlying X) := ⟨↾onMaps g, inv, hi, hj⟩
  exact e.isIso_hom

lemma detect_eq {X Y : SGrp.{u}} {f g : X ⟶ Y}
    (h : weakEquivalences.Q.map f = weakEquivalences.Q.map g) :
    detect.map f = detect.map g := by
  let F := Localization.lift detect detect_inverts weakEquivalences.Q
  let η := Localization.fac detect detect_inverts weakEquivalences.Q
  apply (cancel_epi (η.hom.app X)).mp
  rw [← η.hom.naturality f, ← η.hom.naturality g]
  exact congrArg (fun k => F.map k ≫ η.hom.app Y) h

def intervalSimplex {n : ℕ} (f : ord n ⟶ ord 1) : I.obj (deg n) :=
  SSet.stdSimplex.objEquiv.symm f

lemma interval_eq {n : ℕ} (a b : I.{u}.obj (deg n))
    (h : ∀ i, (SSet.stdSimplex.objEquiv a).toOrderHom i =
      (SSet.stdSimplex.objEquiv b).toOrderHom i) : a = b := by
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  exact OrderHom.ext _ _ (funext h)

lemma square_eval {f g : nerveA.{u} ⟶ nerveA} (h : Cylinder f g) :
    edgeValue (f.app (deg 1) edgeOne) = edgeValue (g.app (deg 1) edgeOne) := by
  let t₀ : (nerveA.{u} ⊗ I.{u}).obj (deg 2) :=
    (potentialRestrict (degen 1 1) edgeOne, intervalSimplex (degen 1 0))
  let t₁ : (nerveA.{u} ⊗ I.{u}).obj (deg 2) :=
    (potentialRestrict (degen 1 0) edgeOne, intervalSimplex (degen 1 1))
  have bottom : (nerveA.{u} ⊗ I.{u}).map (face 1 2).op t₀ = SSet.ι₀.app (deg 1) edgeOne := by
    apply Prod.ext
    · apply potential_ext
      intro i
      fin_cases i <;> decide
    · apply interval_eq
      intro i
      fin_cases i <;> rfl
  have top : (nerveA.{u} ⊗ I.{u}).map (face 1 0).op t₁ = SSet.ι₁.app (deg 1) edgeOne := by
    apply Prod.ext
    · apply potential_ext
      intro i
      fin_cases i <;> decide
    · apply interval_eq
      intro i
      fin_cases i <;> rfl
  have diag : (nerveA.{u} ⊗ I.{u}).map (face 1 1).op t₀ =
      (nerveA.{u} ⊗ I.{u}).map (face 1 1).op t₁ := by
    apply Prod.ext
    · apply potential_ext
      intro i
      fin_cases i <;> decide
    · apply interval_eq
      intro i
      fin_cases i <;> rfl
  have side : (nerveA.{u} ⊗ I.{u}).map (face 1 0).op t₀ =
      (nerveA.{u} ⊗ I.{u}).map (face 1 2).op t₁ := by
    apply Prod.ext
    · apply potential_ext
      intro i
      fin_cases i <;> decide
    · apply interval_eq
      intro i
      fin_cases i <;> rfl
  have h₀ := face_sum (h.h.app (deg 2) t₀)
  have h₁ := face_sum (h.h.app (deg 2) t₁)
  change edgeValue (nerveA.map (face 1 0).op _) + edgeValue (nerveA.map (face 1 2).op _) =
    edgeValue (nerveA.map (face 1 1).op _) at h₀ h₁
  simp only [← NatTrans.naturality_apply, bottom, top, side, diag] at h₀ h₁
  have hl := ConcreteCategory.congr_hom (NatTrans.congr_app h.left (deg 1)) edgeOne
  have hr := ConcreteCategory.congr_hom (NatTrans.congr_app h.right (deg 1)) edgeOne
  change h.h.app (deg 1) (SSet.ι₀.app (deg 1) edgeOne) = f.app (deg 1) edgeOne at hl
  change h.h.app (deg 1) (SSet.ι₁.app (deg 1) edgeOne) = g.app (deg 1) edgeOne at hr
  rw [hl] at h₀
  rw [hr] at h₁
  rw [add_comm] at h₁
  exact add_left_cancel (h₀.trans h₁.symm)

def evalClass : mapsToA nerveA.{u} → F₂.{u} :=
  Quot.lift (fun f => edgeValue (f.app (deg 1) edgeOne)) (fun _ _ ⟨h⟩ => square_eval h)

lemma localized_edge {f g : asGroups A₂.{u} ⟶ asGroups A₂}
    (h : weakEquivalences.Q.map f = weakEquivalences.Q.map g) :
    edgeValue (f.app (deg 1) edgeOne) = edgeValue (g.app (deg 1) edgeOne) := by
  let x : mapsToA nerveA.{u} := Quot.mk _ (𝟙 nerveA)
  have hh := congrArg evalClass
    (ConcreteCategory.congr_hom (congrArg Quiver.Hom.unop (detect_eq h)) x)
  change edgeValue ((Functor.whiskerRight f (forget GrpCat) ≫ 𝟙 nerveA).app (deg 1) edgeOne) =
    edgeValue ((Functor.whiskerRight g (forget GrpCat) ≫ 𝟙 nerveA).app (deg 1) edgeOne) at hh
  rw [Category.comp_id, Category.comp_id] at hh
  exact hh

end OMA.Mo279010

open OMA.Mo279010 OMA.S_mo_279010 CategoryTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_279010.main) := by
  intro claim
  obtain ⟨L, E, i, p, r, e, hc, _, he, _⟩ := claim A₂ H₂ twisting
  let f := e ≫ retraction hc
  have hq : weakEquivalences.Q.map (inc L ≫ f) =
      weakEquivalences.Q.map (𝟙 (asGroups A₂)) := by
    change weakEquivalences.Q.map (inc L ≫ e ≫ retraction hc) = _
    rw [← retraction_spec hc, ← Category.assoc, Functor.map_comp _ (inc L ≫ e),
      Functor.map_comp _ i, he]
  have h := localized_edge hq
  change edgeValue (f.app (deg 1) ((inc L).app (deg 1) edgeOne)) = 1 at h
  rw [edge_obstruction L f] at h
  exact zero_ne_one h
