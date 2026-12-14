import OMAStatements.S_mo_266480

/- Crux. In the 16-dimensional double over F₃, let e i be the PBW
   basis vector at index i, with bits ordered d, a, c, b from most to
   least significant. Write Δ for its coproduct and let πᵢ be the linear
   coordinate functional with πᵢ(e j) = 1 if i = j and 0 otherwise.
   For every i j : Fin 16 such that j ≤ i,
     (id ⊗ πᵢ)(Δ(e j)) = if j = i then e (i.val % 4) else 0.
   Hence for every i : Fin 16 and every x in the double, if πⱼ(x) = 0
   for every j : Fin 16 with i < j, then
     (id ⊗ πᵢ)(Δ(x)) = πᵢ(x) • e (i.val % 4).
   The same slice finds a grouplike in every nonzero subcoalgebra and
   restricts every grouplike to one of the four basis vertices. -/

section SweedlerDouble
open scoped TensorProduct
open OMA.S_mo_266480
open LinearMap
noncomputable section

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

universe u v

private abbrev F := ZMod 3
-- The pinned theorem quantifies over independent universes for the field and algebra.
private abbrev K := ULift.{u} F
private abbrev I := Fin 16
private def V := I → ULift.{v} F

private def scalar : K.{u} ≃+* ULift.{v} F :=
  ULift.ringEquiv.trans ULift.ringEquiv.symm

private def liftCoeff : F →+* K.{u} :=
  ULift.ringEquiv.symm.toRingHom

local instance doubleAdd : AddCommGroup V.{v} :=
  inferInstanceAs (AddCommGroup (I → ULift.{v} F))

local instance doubleModule : Module K.{u} V.{v} :=
  Module.compHom (I → ULift.{v} F) (scalar.{u,v}).toRingHom

private def get (x : V.{v}) (i : I) : K.{u} :=
  (scalar.{u,v}).symm (x i)

-- Sparse lists may repeat an index. Equality is tested on the sum of its coefficients.
private abbrev Sparse (α : Type) := List (F × α)

private def interp {α : Type} {M : Type*} [AddCommMonoid M] [Module K.{u} M]
    (l : Sparse α) (f : α → M) : M :=
  (l.map fun (c, a) => liftCoeff.{u} c • f a).sum

private theorem interp_nil {α : Type} {M : Type*} [AddCommMonoid M] [Module K.{u} M]
    (f : α → M) : interp.{u,_} [] f = 0 := rfl

private theorem interp_cons {α : Type} {M : Type*} [AddCommMonoid M] [Module K.{u} M]
    (c : F) (a : α) (l : Sparse α) (f : α → M) :
    interp.{u,_} ((c,a) :: l) f = liftCoeff.{u} c • f a + interp.{u,_} l f := rfl

private theorem interp_append {α : Type} {M : Type*} [AddCommMonoid M] [Module K.{u} M]
    (l t : Sparse α) (f : α → M) :
    interp.{u,_} (l ++ t) f = interp.{u,_} l f + interp.{u,_} t f := by
  simp [interp, List.sum_append]

private theorem interp_linear {α : Type} {M : Type*} {N : Type*} [AddCommMonoid M] [Module K.{u} M]
    [AddCommMonoid N] [Module K.{u} N] (F : M →ₗ[K.{u}] N) (l : Sparse α) (f : α → M) :
    F (interp.{u,_} l f) = interp.{u,_} l (fun i => F (f i)) := by
  induction l with
  | nil => simp [interp_nil]
  | cons a l ih =>
    obtain ⟨c,a⟩ := a
    simp only [interp_cons, map_add, map_smul, ih]

private def subst {α β : Type} (l : Sparse α) (f : α → Sparse β) : Sparse β :=
  l.flatMap fun (c, a) => (f a).map fun (d,b) => (c * d,b)

private theorem interp_scaled {α : Type} {M : Type*} [AddCommMonoid M] [Module K.{u} M]
    (c : F) (t : Sparse α) (f : α → M) :
    interp.{u,_} (t.map fun (d,b) => (c * d,b)) f = liftCoeff.{u} c • interp.{u,_} t f := by
  induction t with
  | nil => simp [interp_nil]
  | cons a t ih =>
    obtain ⟨d,b⟩ := a
    simp only [List.map_cons, interp_cons, ih, smul_add, map_mul, mul_smul]

private theorem interp_subst {α β : Type} {M : Type*} [AddCommMonoid M] [Module K.{u} M]
    (l : Sparse α) (f : α → Sparse β) (g : β → M) :
    interp.{u,_} (subst l f) g = interp.{u,_} l (fun a => interp.{u,_} (f a) g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨c,a⟩ := a
    change interp.{u,_} (((f a).map fun (d,b) => (c*d,b)) ++ subst l f) g = _
    rw [interp_append, interp_scaled, ih, interp_cons]

private def relabel {α β : Type} (l : Sparse α) (f : α → β) : Sparse β :=
  l.map fun (c,a) => (c,f a)

private theorem interp_relabel {α β : Type} {M : Type*} [AddCommMonoid M] [Module K.{u} M]
    (l : Sparse α) (f : α → β) (g : β → M) :
    interp.{u,_} (relabel l f) g = interp.{u,_} l (fun a => g (f a)) := by
  simp [relabel, interp, List.map_map, Function.comp_def]

private def coeff {α : Type} [DecidableEq α] (l : Sparse α) (i : α) : F :=
  (l.map fun (c,j) => if i = j then c else 0).sum

private theorem coeff_cons {α : Type} [DecidableEq α] (c : F) (a i : α) (l : Sparse α) :
    coeff ((c,a) :: l) i = (if i = a then c else 0) + coeff l i := rfl

private theorem liftCoeff_one : liftCoeff.{u} 1 = 1 := map_one _
private theorem liftCoeff_zero : liftCoeff.{u} 0 = 0 := map_zero _

private def same {α : Type} [DecidableEq α] (l t : Sparse α) : Bool :=
  (l ++ t).all fun (_,a) => decide (coeff l a = coeff t a)

private theorem coeff_zero_of_missing {α : Type} [DecidableEq α] (l : Sparse α)
    (a : α) (h : ∀ b ∈ l, b.2 ≠ a) : coeff l a = 0 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    obtain ⟨c,b⟩ := b
    have hab : a ≠ b := Ne.symm (h (c,b) (by simp))
    have hl : ∀ b ∈ l, b.2 ≠ a := fun b hb => h b (by simp [hb])
    simp [coeff_cons, hab, ih hl]

private theorem coeff_eq_of_same {α : Type} [DecidableEq α] (l t : Sparse α)
    (h : same l t = true) (a : α) : coeff l a = coeff t a := by
  rw [same, List.all_eq_true] at h
  by_cases ha : ∃ b ∈ l ++ t, (b : F × α).2 = a
  · obtain ⟨⟨c,b⟩, hb, rfl⟩ := ha
    exact of_decide_eq_true (h (c,b) hb)
  · have hl : ∀ b ∈ l, b.2 ≠ a := fun b hb he => ha ⟨b, by simp [hb], he⟩
    have ht : ∀ b ∈ t, b.2 ≠ a := fun b hb he => ha ⟨b, by simp [hb], he⟩
    rw [coeff_zero_of_missing l a hl, coeff_zero_of_missing t a ht]

private theorem interp_eq_sum {α : Type} {M : Type*} [Fintype α] [DecidableEq α]
    [AddCommMonoid M] [Module K.{u} M] (l : Sparse α) (f : α → M) :
    interp.{u,_} l f = ∑ a, liftCoeff.{u} (coeff l a) • f a := by
  induction l with
  | nil => simp [coeff, interp_nil, liftCoeff_zero]
  | cons b l ih =>
    obtain ⟨c,b⟩ := b
    simp only [coeff_cons, interp_cons, map_add, add_smul, apply_ite (f := liftCoeff.{u}),
      liftCoeff_zero, ite_smul, zero_smul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    exact congrArg (liftCoeff.{u} c • f b + ·) ih

private theorem interp_of_same {α : Type} {M : Type*} [Fintype α] [DecidableEq α]
    [AddCommMonoid M] [Module K.{u} M] {l t : Sparse α} (h : same l t = true) (f : α → M) :
    interp.{u,_} l f = interp.{u,_} t f := by
  simp only [interp_eq_sum, coeff_eq_of_same l t h]

private def pair {α β γ : Type} (l : Sparse α) (t : Sparse β)
    (f : α → β → Sparse γ) : Sparse γ :=
  subst l fun a => subst t fun b => f a b

private theorem interp_bilinear {α β γ : Type} {M : Type*} {N : Type*} {P : Type*}
    [AddCommMonoid M] [Module K.{u} M] [AddCommMonoid N] [Module K.{u} N]
    [AddCommMonoid P] [Module K.{u} P] (F : M →ₗ[K.{u}] N →ₗ[K.{u}] P)
    (l : Sparse α) (t : Sparse β) (a : α → M) (b : β → N)
    (f : α → β → Sparse γ) (c : γ → P)
    (h : ∀ i j, F (a i) (b j) = interp.{u,_} (f i j) c) :
    F (interp.{u,_} l a) (interp.{u,_} t b) = interp.{u,_} (pair l t f) c := by
  calc
    F (interp.{u,_} l a) (interp.{u,_} t b) =
        interp.{u,_} l (fun i => F (a i) (interp.{u,_} t b)) :=
      interp_linear (F.flip (interp.{u,_} t b)) l a
    _ = _ := by simp only [pair, interp_subst, interp_linear, h]

private def fromCoords : (I → K.{u}) ≃ₗ[K.{u}] V.{v} where
  toFun x := fun i => scalar.{u,v} (x i)
  invFun x := fun i => get.{u,v} x i
  left_inv x := by funext i; exact (scalar.{u,v}).symm_apply_apply (x i)
  right_inv x := by funext i; exact (scalar.{u,v}).apply_symm_apply (x i)
  map_add' x y := by funext i; exact (scalar.{u,v}).map_add (x i) (y i)
  map_smul' c x := by funext i; exact (scalar.{u,v}).map_mul c (x i)

private def B : Module.Basis I K.{u} V.{v} :=
  (Pi.basisFun K.{u} I).map fromCoords

private def e (i : I) : V.{v} :=
  fun j => if j = i then 1 else 0

private theorem get_e (i j : I) : get.{u,v} (e i) j = if j = i then 1 else 0 := by
  change (scalar.{u,v}).symm (if j = i then (1 : ULift.{v} F) else 0) = _
  split <;> simp

private theorem B_e (i : I) : B.{u,v} i = e i := by
  change fromCoords ((Pi.basisFun K.{u} I) i) = e i
  rw [Pi.basisFun_apply]
  funext j
  change scalar.{u,v} ((Pi.single i 1 : I → K.{u}) j) = _
  rw [Pi.single_apply]
  by_cases h : j = i <;> simp [h, e]

private def E (p : I × I) : V.{v} ⊗[K.{u}] V.{v} := e p.1 ⊗ₜ[K.{u}] e p.2
private def T (p : I × I × I) : V.{v} ⊗[K.{u}] (V.{v} ⊗[K.{u}] V.{v}) :=
  e p.1 ⊗ₜ[K.{u}] E.{u,v} p.2

private theorem sum_e (x : V.{v}) : ∑ i : I, get.{u,v} x i • e i = x := by
  have h := (B.{u,v}).sum_repr x
  simp only [B_e] at h
  convert h using 2
  funext i
  simp only [B, Module.Basis.map_repr]
  rfl

private theorem ext_e {M : Type*} [AddCommMonoid M] [Module K.{u} M]
    {f g : V.{v} →ₗ[K.{u}] M} (h : ∀ i, f (e i) = g (e i)) : f = g :=
  (B.{u,v}).ext (fun i => by simpa only [B_e] using h i)

/- Multiplication, coproduct, antipode, and R use the presentation
   in arXiv:2012.15277, equations (2.1), (2.2), and (3.11).
   Each identity involving the tables is verified over F₃ below. -/
private def m (i j : I) : Sparse I :=
  (([
    [[(1, 0)], [(1, 1)], [(1, 2)], [(1, 3)], [(1, 4)], [(1, 5)], [(1, 6)], [(1, 7)], [(1, 8)], [(1, 9)], [(1, 10)], [(1, 11)], [(1, 12)], [(1, 13)], [(1, 14)], [(1, 15)]],
    [[(1, 1)], [(1, 0)], [(1, 3)], [(1, 2)], [(2, 5)], [(2, 4)], [(2, 7)], [(2, 6)], [(1, 9)], [(1, 8)], [(1, 11)], [(1, 10)], [(2, 13)], [(2, 12)], [(2, 15)], [(2, 14)]],
    [[(1, 2)], [(1, 3)], [(1, 0)], [(1, 1)], [(2, 6)], [(2, 7)], [(2, 4)], [(2, 5)], [(1, 10)], [(1, 11)], [(1, 8)], [(1, 9)], [(2, 14)], [(2, 15)], [(2, 12)], [(2, 13)]],
    [[(1, 3)], [(1, 2)], [(1, 1)], [(1, 0)], [(1, 7)], [(1, 6)], [(1, 5)], [(1, 4)], [(1, 11)], [(1, 10)], [(1, 9)], [(1, 8)], [(1, 15)], [(1, 14)], [(1, 13)], [(1, 12)]],
    [[(1, 4)], [(1, 5)], [(1, 6)], [(1, 7)], [], [], [], [], [(1, 12)], [(1, 13)], [(1, 14)], [(1, 15)], [], [], [], []],
    [[(1, 5)], [(1, 4)], [(1, 7)], [(1, 6)], [], [], [], [], [(1, 13)], [(1, 12)], [(1, 15)], [(1, 14)], [], [], [], []],
    [[(1, 6)], [(1, 7)], [(1, 4)], [(1, 5)], [], [], [], [], [(1, 14)], [(1, 15)], [(1, 12)], [(1, 13)], [], [], [], []],
    [[(1, 7)], [(1, 6)], [(1, 5)], [(1, 4)], [], [], [], [], [(1, 15)], [(1, 14)], [(1, 13)], [(1, 12)], [], [], [], []],
    [[(1, 8)], [(2, 9)], [(2, 10)], [(1, 11)], [(1, 0), (2, 3), (2, 12)], [(1, 1), (2, 2), (1, 13)], [(2, 1), (1, 2), (1, 14)], [(2, 0), (1, 3), (2, 15)], [], [], [], [], [(1, 8), (2, 11)], [(1, 9), (2, 10)], [(2, 9), (1, 10)], [(2, 8), (1, 11)]],
    [[(1, 9)], [(2, 8)], [(2, 11)], [(1, 10)], [(1, 1), (2, 2), (1, 13)], [(1, 0), (2, 3), (2, 12)], [(2, 0), (1, 3), (2, 15)], [(2, 1), (1, 2), (1, 14)], [], [], [], [], [(1, 9), (2, 10)], [(1, 8), (2, 11)], [(2, 8), (1, 11)], [(2, 9), (1, 10)]],
    [[(1, 10)], [(2, 11)], [(2, 8)], [(1, 9)], [(2, 1), (1, 2), (1, 14)], [(2, 0), (1, 3), (2, 15)], [(1, 0), (2, 3), (2, 12)], [(1, 1), (2, 2), (1, 13)], [], [], [], [], [(2, 9), (1, 10)], [(2, 8), (1, 11)], [(1, 8), (2, 11)], [(1, 9), (2, 10)]],
    [[(1, 11)], [(2, 10)], [(2, 9)], [(1, 8)], [(2, 0), (1, 3), (2, 15)], [(2, 1), (1, 2), (1, 14)], [(1, 1), (2, 2), (1, 13)], [(1, 0), (2, 3), (2, 12)], [], [], [], [], [(2, 8), (1, 11)], [(2, 9), (1, 10)], [(1, 9), (2, 10)], [(1, 8), (2, 11)]],
    [[(1, 12)], [(2, 13)], [(2, 14)], [(1, 15)], [(1, 4), (2, 7)], [(1, 5), (2, 6)], [(2, 5), (1, 6)], [(2, 4), (1, 7)], [], [], [], [], [(1, 12), (2, 15)], [(1, 13), (2, 14)], [(2, 13), (1, 14)], [(2, 12), (1, 15)]],
    [[(1, 13)], [(2, 12)], [(2, 15)], [(1, 14)], [(1, 5), (2, 6)], [(1, 4), (2, 7)], [(2, 4), (1, 7)], [(2, 5), (1, 6)], [], [], [], [], [(1, 13), (2, 14)], [(1, 12), (2, 15)], [(2, 12), (1, 15)], [(2, 13), (1, 14)]],
    [[(1, 14)], [(2, 15)], [(2, 12)], [(1, 13)], [(2, 5), (1, 6)], [(2, 4), (1, 7)], [(1, 4), (2, 7)], [(1, 5), (2, 6)], [], [], [], [], [(2, 13), (1, 14)], [(2, 12), (1, 15)], [(1, 12), (2, 15)], [(1, 13), (2, 14)]],
    [[(1, 15)], [(2, 14)], [(2, 13)], [(1, 12)], [(2, 4), (1, 7)], [(2, 5), (1, 6)], [(1, 5), (2, 6)], [(1, 4), (2, 7)], [], [], [], [], [(2, 12), (1, 15)], [(2, 13), (1, 14)], [(1, 13), (2, 14)], [(1, 12), (2, 15)]]
  ] : List (List (Sparse I))).getD i.val []).getD j.val []

private def d (i : I) : Sparse (I × I) :=
  ([
    [(1, (0, 0))],
    [(1, (1, 1))],
    [(1, (2, 2))],
    [(1, (3, 3))],
    [(1, (0, 4)), (1, (4, 1))],
    [(1, (1, 5)), (1, (5, 0))],
    [(1, (2, 6)), (1, (6, 3))],
    [(1, (3, 7)), (1, (7, 2))],
    [(1, (0, 8)), (1, (8, 2))],
    [(1, (1, 9)), (1, (9, 3))],
    [(1, (2, 10)), (1, (10, 0))],
    [(1, (3, 11)), (1, (11, 1))],
    [(1, (0, 12)), (1, (4, 9)), (1, (8, 6)), (1, (12, 3))],
    [(1, (1, 13)), (1, (5, 8)), (1, (9, 7)), (1, (13, 2))],
    [(1, (2, 14)), (1, (6, 11)), (1, (10, 4)), (1, (14, 1))],
    [(1, (3, 15)), (1, (7, 10)), (1, (11, 5)), (1, (15, 0))]
  ] : List (Sparse (I × I))).getD i.val []

private def s (i : I) : Sparse I :=
  ([
    [(1, 0)],
    [(1, 1)],
    [(1, 2)],
    [(1, 3)],
    [(2, 5)],
    [(1, 4)],
    [(1, 7)],
    [(2, 6)],
    [(1, 10)],
    [(2, 11)],
    [(2, 8)],
    [(1, 9)],
    [(1, 0), (2, 3), (1, 15)],
    [(2, 1), (1, 2), (1, 14)],
    [(1, 1), (2, 2), (1, 13)],
    [(2, 0), (1, 3), (1, 12)]
  ] : List (Sparse I)).getD i.val []

private def r : Sparse (I × I) := [(2, (0, 0)), (2, (0, 2)), (2, (4, 8)), (2, (4, 10)), (2, (1, 0)), (1, (1, 2)), (2, (5, 8)), (1, (5, 10))]
private def rinv : Sparse (I × I) := [(2, (0, 0)), (2, (0, 2)), (2, (4, 8)), (1, (4, 10)), (2, (1, 0)), (1, (1, 2)), (1, (5, 8)), (1, (5, 10))]
private def uData : Sparse I := [(1, 0), (2, 1), (2, 2), (2, 3), (2, 12), (2, 13), (2, 14), (1, 15)]

private def eps (i : I) : F := if i.val < 4 then 1 else 0

private def mulL : V.{v} →ₗ[K.{v}] V.{v} →ₗ[K.{v}] V.{v} :=
  (B.{v,v}).constr K.{v} fun i => (B.{v,v}).constr K.{v} fun j => interp.{v,v} (m i j) e

private theorem mulL_e (i j : I) : mulL (e i) (e j) = interp.{v,v} (m i j) e := by
  rw [← B_e.{v,v} i, ← B_e.{v,v} j]
  simp only [mulL, Module.Basis.constr_basis]

private def assocTest (i j k : I) : Bool :=
  same (subst (m i j) fun p => m p k) (subst (m j k) fun p => m i p)

set_option maxHeartbeats 500000 in
set_option maxRecDepth 4096 in
private theorem assocTest_true (i j k : I) : assocTest i j k = true := by
  revert i j k
  decide

private theorem interp_linear_subst {α β : Type} {M : Type*} {N : Type*} [AddCommMonoid M]
    [Module K.{u} M] [AddCommMonoid N] [Module K.{u} N] (F : M →ₗ[K.{u}] N)
    (l : Sparse α) (a : α → M) (f : α → Sparse β) (b : β → N)
    (h : ∀ i, F (a i) = interp.{u,_} (f i) b) :
    F (interp.{u,_} l a) = interp.{u,_} (subst l f) b := by
  simp only [interp_linear, interp_subst, h]

private theorem interp_linear_relabel {α β : Type} {M : Type*} {N : Type*} [AddCommMonoid M]
    [Module K.{u} M] [AddCommMonoid N] [Module K.{u} N] (F : M →ₗ[K.{u}] N)
    (l : Sparse α) (a : α → M) (f : α → β) (b : β → N)
    (h : ∀ i, F (a i) = b (f i)) :
    F (interp.{u,_} l a) = interp.{u,_} (relabel l f) b := by
  simp only [interp_linear, interp_relabel, h]

private theorem mulL_assoc_e (i j k : I) :
    mulL (mulL (e.{v} i) (e j)) (e k) = mulL (e i) (mulL (e j) (e k)) := by
  rw [mulL_e i j, mulL_e j k]
  calc
    _ = interp.{v,v} (subst (m i j) fun p => m p k) e :=
      interp_linear_subst (mulL.flip (e k)) _ e _ e (fun p => mulL_e p k)
    _ = interp.{v,v} (subst (m j k) fun p => m i p) e :=
      interp_of_same.{v,v} (assocTest_true i j k) e
    _ = _ := (interp_linear_subst (mulL (e i)) _ e _ e (mulL_e i)).symm

private theorem mulL_assoc (x y z : V.{v}) :
    mulL (mulL x y) z = mulL x (mulL y z) := by
  have hz (i j : I) : ∀ z, mulL (mulL (e i) (e j)) z = mulL (e i) (mulL (e j) z) :=
    DFunLike.congr_fun
      (ext_e (f := mulL (mulL (e i) (e j))) (g := (mulL (e i)).comp (mulL (e j)))
        (mulL_assoc_e i j))
  have hy (i : I) (z : V.{v}) : ∀ y, mulL (mulL (e i) y) z = mulL (e i) (mulL y z) :=
    DFunLike.congr_fun
      (ext_e (f := (mulL.flip z).comp (mulL (e i)))
        (g := (mulL (e i)).comp (mulL.flip z)) (fun j => hz i j z))
  exact DFunLike.congr_fun
    (ext_e (f := (mulL.flip z).comp (mulL.flip y)) (g := mulL.flip (mulL y z))
      (fun i => hy i z y)) x

private theorem m_unit (i : I) : m 0 i = [(1,i)] ∧ m i 0 = [(1,i)] := by
  revert i
  decide

private theorem mulL_one_left (x : V.{v}) : mulL (e 0) x = x :=
  DFunLike.congr_fun (ext_e (g := LinearMap.id) fun i => by
    rw [mulL_e, (m_unit i).1]
    simp [interp_cons, interp_nil, liftCoeff_one]) x

private theorem mulL_one_right (x : V.{v}) : mulL x (e 0) = x :=
  DFunLike.congr_fun (ext_e (f := mulL.flip (e 0)) (g := LinearMap.id) fun i => by
    change mulL (e i) (e 0) = _
    rw [mulL_e, (m_unit i).2]
    simp [interp_cons, interp_nil, liftCoeff_one]) x

local instance doubleRing : Ring V.{v} where
  __ := (inferInstance : AddCommGroup V.{v})
  mul := fun x y => mulL x y
  one := e 0
  mul_assoc := mulL_assoc
  one_mul := mulL_one_left
  mul_one := mulL_one_right
  zero_mul := fun x => congrArg (fun f : V.{v} →ₗ[K.{v}] V.{v} => f x) (map_zero mulL)
  mul_zero := fun x => map_zero (mulL x)
  left_distrib := fun x y z => map_add (mulL x) y z
  right_distrib := fun x y z => congrArg (fun f : V.{v} →ₗ[K.{v}] V.{v} => f z) (map_add mulL x y)

private theorem smul_through_mul (c : K.{u}) (x y : V.{v}) :
    (c • x) * y = c • (x * y) := by
  change mulL (ULift.up c.down • x) y = ULift.up c.down • mulL x y
  exact (mulL.flip y).map_smul (ULift.up c.down : K.{v}) x

private theorem mul_through_smul (c : K.{u}) (x y : V.{v}) :
    x * (c • y) = c • (x * y) := by
  change mulL x (ULift.up c.down • y) = ULift.up c.down • mulL x y
  exact (mulL x).map_smul (ULift.up c.down : K.{v}) y

local instance doubleAlg : Algebra K.{u} V.{v} :=
  Algebra.ofModule smul_through_mul mul_through_smul

local instance tensorSemiring : Semiring (V.{v} ⊗[K.{u}] V.{v}) :=
  @Algebra.TensorProduct.instSemiring K.{u} V.{v} V.{v} _ _ doubleAlg _ doubleAlg

local instance tensorAlgebra : Algebra K.{u} (V.{v} ⊗[K.{u}] V.{v}) :=
  Algebra.TensorProduct.leftAlgebra (R := K.{u}) (S := K.{u}) (A := V.{v}) (B := V.{v})

local instance tensor3Semiring : Semiring (V.{v} ⊗[K.{u}] (V.{v} ⊗[K.{u}] V.{v})) :=
  @Algebra.TensorProduct.instSemiring K.{u} V.{v} (V.{v} ⊗[K.{u}] V.{v}) _ _
    doubleAlg _ tensorAlgebra

local instance tensor3Algebra : Algebra K.{u} (V.{v} ⊗[K.{u}] (V.{v} ⊗[K.{u}] V.{v})) :=
  Algebra.TensorProduct.leftAlgebra (R := K.{u}) (S := K.{u}) (A := V.{v})
    (B := V.{v} ⊗[K.{u}] V.{v})

private theorem mul_e (i j : I) : e i * e j = interp.{u,v} (m i j) e := by
  exact mulL_e i j

private theorem one_e : (1 : V.{v}) = e 0 := rfl

private def prodSparse {α β : Type} (l : Sparse α) (t : Sparse β) : Sparse (α × β) :=
  pair l t fun i j => [(1,(i,j))]

private theorem tmul_interp {α β : Type} {M : Type*} {N : Type*} [AddCommMonoid M] [Module K.{u} M]
    [AddCommMonoid N] [Module K.{u} N] (l : Sparse α) (t : Sparse β)
    (a : α → M) (b : β → N) :
    interp.{u,_} l a ⊗ₜ[K.{u}] interp.{u,_} t b = interp.{u,_} (prodSparse l t) (fun p => a p.1 ⊗ₜ[K.{u}] b p.2) :=
  interp_bilinear (TensorProduct.mk K.{u} M N) l t a b _ _
    (by intro i j; simp [interp_cons, interp_nil, liftCoeff_one])

private def m₂ (p q : I × I) : Sparse (I × I) :=
  prodSparse (m p.1 q.1) (m p.2 q.2)

private theorem mul_E (p q : I × I) : E.{u,v} p * E.{u,v} q = interp.{u,_} (m₂ p q) E.{u,v} := by
  unfold E
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_e.{u,v}, mul_e.{u,v}]
  exact tmul_interp _ _ e e

private def m₃ (p q : I × I × I) : Sparse (I × I × I) :=
  prodSparse (m p.1 q.1) (m₂ p.2 q.2)

private theorem mul_T (p q : I × I × I) : T.{u,v} p * T.{u,v} q = interp.{u,_} (m₃ p q) T.{u,v} := by
  calc
    _ = (e p.1 * e q.1) ⊗ₜ[K.{u}] (E.{u,v} p.2 * E.{u,v} q.2) :=
      Algebra.TensorProduct.tmul_mul_tmul (R := K.{u}) (A := V.{v})
        (B := V.{v} ⊗[K.{u}] V.{v}) (e p.1) (e q.1) (E.{u,v} p.2) (E.{u,v} q.2)
    _ = _ := by
      rw [mul_e.{u,v}, mul_E.{u,v}]
      exact tmul_interp _ _ e E.{u,v}

private def D : V.{v} →ₗ[K.{u}] V.{v} ⊗[K.{u}] V.{v} := (B.{u,v}).constr K.{u} (fun i => interp.{u,_} (d i) E.{u,v})
private def ε : V.{v} →ₗ[K.{u}] K.{u} := (B.{u,v}).constr K.{u} (fun i => liftCoeff.{u} (eps i))
private def S : V.{v} →ₗ[K.{u}] V.{v} := (B.{u,v}).constr K.{u} (fun i => interp.{u,_} (s i) e)

private theorem D_e (i : I) : D.{u,v} (e i) = interp.{u,_} (d i) E.{u,v} := by
  rw [← B_e.{u,v}, D, (B.{u,v}).constr_basis]
private theorem ε_e (i : I) : ε.{u,v} (e i) = liftCoeff.{u} (eps i) := by
  rw [← B_e.{u,v}, ε, (B.{u,v}).constr_basis]
private theorem S_e (i : I) : S.{u,v} (e i) = interp.{u,_} (s i) e := by
  rw [← B_e.{u,v}, S, (B.{u,v}).constr_basis]

private def dLeft (p : I × I) : Sparse (I × I × I) :=
  relabel (d p.1) fun q => (q.1,q.2,p.2)

private def dRight (p : I × I) : Sparse (I × I × I) :=
  relabel (d p.2) fun q => (p.1,q)

private theorem dLeft_E (p : I × I) :
    (TensorProduct.assoc K.{u} V.{v} V.{v} V.{v} : ((V.{v} ⊗[K.{u}] V.{v}) ⊗[K.{u}] V.{v}) →ₗ[K.{u}] _)
      ((D.{u,v}).rTensor V.{v} (E.{u,v} p)) = interp.{u,_} (dLeft p) T.{u,v} := by
  rw [E, rTensor_tmul, D_e]
  let F : V.{v} ⊗[K.{u}] V.{v} →ₗ[K.{u}] V.{v} ⊗[K.{u}] (V.{v} ⊗[K.{u}] V.{v}) :=
    (TensorProduct.assoc K.{u} V.{v} V.{v} V.{v}).toLinearMap.comp ((TensorProduct.mk K.{u} _ V.{v}).flip (e p.2))
  change F (interp.{u,_} (d p.1) E.{u,v}) = _
  exact interp_linear_relabel F _ E.{u,v} _ T.{u,v} (fun q => by
    simp [F, E, T])

private theorem dRight_E (p : I × I) :
    (D.{u,v}).lTensor V.{v} (E.{u,v} p) = interp.{u,_} (dRight p) T.{u,v} := by
  rw [E, lTensor_tmul, D_e]
  exact interp_linear_relabel (TensorProduct.mk K.{u} _ _ (e p.1)) (d p.2) E.{u,v}
    (fun q => (p.1,q)) T.{u,v} (fun _ => rfl)

private theorem D_coassoc_test (i : I) :
    same (subst (d i) dLeft) (subst (d i) dRight) = true := by
  revert i
  decide

private theorem D_coassoc :
    (TensorProduct.assoc K.{u} V.{v} V.{v} V.{v}).toLinearMap ∘ₗ (D.{u,v}).rTensor V.{v} ∘ₗ D.{u,v} =
    (D.{u,v}).lTensor V.{v} ∘ₗ D.{u,v} := by
  apply ext_e
  intro i
  simp only [comp_apply, D_e]
  calc
    _ = interp.{u,_} (subst (d i) dLeft) T.{u,v} :=
      interp_linear_subst ((TensorProduct.assoc K.{u} V.{v} V.{v} V.{v}).toLinearMap.comp ((D.{u,v}).rTensor V.{v}))
        _ E.{u,v} _ T.{u,v} dLeft_E
    _ = interp.{u,_} (subst (d i) dRight) T.{u,v} := interp_of_same.{u,_} (D_coassoc_test i) T.{u,v}
    _ = _ := (interp_linear_subst ((D.{u,v}).lTensor V.{v}) _ E.{u,v} _ T.{u,v} dRight_E).symm

private def cLeft (p : I × I) : Sparse I := [(eps p.1,p.2)]
private def cRight (p : I × I) : Sparse I := [(eps p.2,p.1)]

private theorem cLeft_E (p : I × I) :
    (TensorProduct.lid K.{u} V.{v}).toLinearMap ((ε.{u,v}).rTensor V.{v} (E.{u,v} p)) =
      interp.{u,_} (cLeft p) e := by
  simp [E, rTensor_tmul, ε_e, cLeft, interp_cons, interp_nil]

private theorem cRight_E (p : I × I) :
    (TensorProduct.rid K.{u} V.{v}).toLinearMap ((ε.{u,v}).lTensor V.{v} (E.{u,v} p)) =
      interp.{u,_} (cRight p) e := by
  simp [E, lTensor_tmul, ε_e, cRight, interp_cons, interp_nil]

private theorem counit_test (i : I) :
    same (subst (d i) cLeft) [(1,i)] = true ∧
    same (subst (d i) cRight) [(1,i)] = true := by
  revert i
  decide

private theorem D_counit_left :
    (ε.{u,v}).rTensor V.{v} ∘ₗ D.{u,v} = TensorProduct.mk K.{u} _ _ 1 := by
  apply ext_e
  intro i
  apply (TensorProduct.lid K.{u} V.{v}).injective
  simp only [comp_apply, D_e]
  change (TensorProduct.lid K.{u} V.{v}).toLinearMap ((ε.{u,v}).rTensor V.{v} (interp.{u,_} (d i) E.{u,v})) = _
  calc
    _ = interp.{u,_} (subst (d i) cLeft) e :=
      interp_linear_subst ((TensorProduct.lid K.{u} V.{v}).toLinearMap.comp ((ε.{u,v}).rTensor V.{v}))
        _ E.{u,v} _ e cLeft_E
    _ = interp.{u,_} [(1,i)] e := interp_of_same.{u,_} (counit_test i).1 e
    _ = _ := by simp [interp_cons, interp_nil, liftCoeff_one]

private theorem D_counit_right :
    (ε.{u,v}).lTensor V.{v} ∘ₗ D.{u,v} = (TensorProduct.mk K.{u} _ _).flip 1 := by
  apply ext_e
  intro i
  apply (TensorProduct.rid K.{u} V.{v}).injective
  simp only [comp_apply, D_e]
  change (TensorProduct.rid K.{u} V.{v}).toLinearMap ((ε.{u,v}).lTensor V.{v} (interp.{u,_} (d i) E.{u,v})) = _
  calc
    _ = interp.{u,_} (subst (d i) cRight) e :=
      interp_linear_subst ((TensorProduct.rid K.{u} V.{v}).toLinearMap.comp ((ε.{u,v}).lTensor V.{v}))
        _ E.{u,v} _ e cRight_E
    _ = interp.{u,_} [(1,i)] e := interp_of_same.{u,_} (counit_test i).2 e
    _ = _ := by simp [interp_cons, interp_nil, liftCoeff_one]

local instance doubleCoalgebra : Coalgebra K.{u} V.{v} where
  comul := D.{u,v}
  counit := ε.{u,v}
  coassoc := D_coassoc
  rTensor_counit_comp_comul := D_counit_left
  lTensor_counit_comp_comul := D_counit_right

private theorem comb_mul {α : Type} {M : Type*} [Semiring M] [Algebra K.{u} M]
    (l t : Sparse α) (f : α → M) (table : α → α → Sparse α)
    (h : ∀ i j, f i * f j = interp.{u,_} (table i j) f) :
    interp.{u,_} l f * interp.{u,_} t f = interp.{u,_} (pair l t table) f :=
  interp_bilinear (LinearMap.mul K.{u} M) l t f f table f h

private theorem comb_mul_E (l t : Sparse (I × I)) :
    interp.{u,_} l E.{u,v} * interp.{u,_} t E.{u,v} =
      interp.{u,_} (pair l t m₂) E.{u,v} :=
  @comb_mul.{u,_} _ _ tensorSemiring tensorAlgebra l t E.{u,v} m₂ mul_E.{u,v}

private theorem comb_mul_T (l t : Sparse (I × I × I)) :
    interp.{u,_} l T.{u,v} * interp.{u,_} t T.{u,v} =
      interp.{u,_} (pair l t m₃) T.{u,v} :=
  @comb_mul.{u,_} _ _ tensor3Semiring tensor3Algebra l t T.{u,v} m₃ mul_T.{u,v}

private theorem ε_test (i j : I) : interp.{u,_} (m i j) (fun p => liftCoeff.{u} (eps p)) = liftCoeff.{u} (eps i) * liftCoeff.{u} (eps j) := by
  revert i j
  decide

set_option maxHeartbeats 500000 in
set_option maxRecDepth 4096 in
private theorem D_mul_test (i j : I) :
    same (subst (m i j) d) (pair (d i) (d j) m₂) = true := by
  revert i j
  decide

private theorem D_mul_e (i j : I) :
    D.{u,v} (e i * e j) = D.{u,v} (e i) * D.{u,v} (e j) := by
  rw [mul_e.{u,v}, D_e i, D_e j, interp_linear_subst D.{u,v} _ e d E.{u,v} D_e, comb_mul_E.{u,v}]
  exact interp_of_same.{u,_} (D_mul_test i j) E.{u,v}

local instance doubleBialgebra : Bialgebra K.{u} V.{v} where
  __ := doubleAlg
  __ := doubleCoalgebra
  counit_one := by change ε.{u,v} (e 0) = 1; rw [ε_e]; decide
  comul_one := by
    change D.{u,v} (e 0) = 1
    rw [D_e]
    change interp.{u,_} [(1,((0 : I),(0 : I)))] E.{u,v} = 1
    simp only [interp_cons, interp_nil, liftCoeff_one, one_smul, add_zero]
    exact Algebra.TensorProduct.one_def.symm
  mul_compr₂_counit := by
    apply ext_e
    intro i
    apply ext_e
    intro j
    change ε.{u,v} (e i * e j) = ε.{u,v} (e i) * ε.{u,v} (e j)
    rw [mul_e.{u,v}, interp_linear]
    simp only [ε_e]
    exact ε_test i j
  mul_compr₂_comul := by
    apply ext_e
    intro i
    apply ext_e
    exact D_mul_e i

private def sLeft (p : I × I) : Sparse I := subst (s p.1) fun i => m i p.2
private def sRight (p : I × I) : Sparse I := subst (s p.2) fun j => m p.1 j

private theorem sLeft_E (p : I × I) :
    LinearMap.mul' K.{u} V.{v} ((S.{u,v}).rTensor V.{v} (E.{u,v} p)) = interp.{u,_} (sLeft p) e := by
  rw [E, rTensor_tmul, LinearMap.mul'_apply, S_e]
  exact interp_linear_subst ((LinearMap.mul K.{u} V.{v}).flip (e p.2)) _ e _ e (fun i => mul_e.{u,v} i p.2)

private theorem sRight_E (p : I × I) :
    LinearMap.mul' K.{u} V.{v} ((S.{u,v}).lTensor V.{v} (E.{u,v} p)) = interp.{u,_} (sRight p) e := by
  rw [E, lTensor_tmul, LinearMap.mul'_apply, S_e]
  exact interp_linear_subst (LinearMap.mul K.{u} V.{v} (e p.1)) _ e _ e (fun j => mul_e.{u,v} p.1 j)

private theorem S_test (i : I) :
    same (subst (d i) sLeft) [(eps i,0)] = true ∧
    same (subst (d i) sRight) [(eps i,0)] = true := by
  revert i
  decide

local instance doubleHopf : HopfAlgebra K.{u} V.{v} where
  __ := doubleBialgebra
  antipode := S.{u,v}
  mul_antipode_rTensor_comul := by
    apply ext_e
    intro i
    change LinearMap.mul' K.{u} V.{v} ((S.{u,v}).rTensor V.{v} (D.{u,v} (e i))) = algebraMap K.{u} V.{v} (ε.{u,v} (e i))
    rw [D_e, ε_e]
    calc
      _ = interp.{u,_} (subst (d i) sLeft) e :=
        interp_linear_subst ((LinearMap.mul' K.{u} V.{v}).comp ((S.{u,v}).rTensor V.{v})) _ E.{u,v} _ e sLeft_E
      _ = interp.{u,_} [(eps i,0)] e := interp_of_same.{u,_} (S_test i).1 e
      _ = _ := by rw [Algebra.algebraMap_eq_smul_one, one_e]; simp [interp_cons, interp_nil]
  mul_antipode_lTensor_comul := by
    apply ext_e
    intro i
    change LinearMap.mul' K.{u} V.{v} ((S.{u,v}).lTensor V.{v} (D.{u,v} (e i))) = algebraMap K.{u} V.{v} (ε.{u,v} (e i))
    rw [D_e, ε_e]
    calc
      _ = interp.{u,_} (subst (d i) sRight) e :=
        interp_linear_subst ((LinearMap.mul' K.{u} V.{v}).comp ((S.{u,v}).lTensor V.{v})) _ E.{u,v} _ e sRight_E
      _ = interp.{u,_} [(eps i,0)] e := interp_of_same.{u,_} (S_test i).2 e
      _ = _ := by rw [Algebra.algebraMap_eq_smul_one, one_e]; simp [interp_cons, interp_nil]

private def vertex (i : I) : I := ⟨i.val % 4, by omega⟩

private def coord (i : I) : V.{v} →ₗ[K.{u}] K.{u} :=
  (LinearMap.proj i).comp fromCoords.symm.toLinearMap

private def rightCoeff (i : I) : V.{v} ⊗[K.{u}] V.{v} →ₗ[K.{u}] V.{v} :=
  (TensorProduct.rid K.{u} V.{v}).toLinearMap.comp ((coord.{u,v} i).lTensor V.{v})

private theorem rightCoeff_tmul (i : I) (x y : V.{v}) :
    rightCoeff.{u,v} i (x ⊗ₜ[K.{u}] y) = get.{u,v} y i • x := by
  change TensorProduct.rid K.{u} V.{v} ((coord.{u,v} i).lTensor V.{v} (x ⊗ₜ[K.{u}] y)) = _
  rw [lTensor_tmul, TensorProduct.rid_tmul]
  rfl

private def cut (i : I) (p : I × I) : Sparse I :=
  if i = p.2 then [(1,p.1)] else []

private theorem rightCoeff_E (i : I) (p : I × I) :
    rightCoeff.{u,v} i (E.{u,v} p) = interp.{u,_} (cut i p) e := by
  rw [E, rightCoeff_tmul, get_e]
  by_cases h : i = p.2 <;> simp [cut, h, interp_cons, interp_nil, liftCoeff_one]

private theorem cut_test (i j : I) (hij : j ≤ i) :
    subst (d j) (cut i) = if j = i then [(1, vertex i)] else [] := by
  revert i j
  decide

private theorem rightCoeff_e (i j : I) (hij : j ≤ i) :
    rightCoeff.{u,v} i (D.{u,v} (e j)) = if j = i then e (vertex i) else 0 := by
  rw [D_e, interp_linear_subst (rightCoeff.{u,v} i) _ E.{u,v} (cut i) e (rightCoeff_E i),
    cut_test i j hij]
  split <;> simp [interp_cons, interp_nil, liftCoeff_one]

private theorem rightCoeff_top (i : I) (x : V.{v}) (hx : ∀ j, i < j → get.{u,v} x j = 0) :
    rightCoeff.{u,v} i (D.{u,v} x) = get.{u,v} x i • e (vertex i) := by
  calc
    rightCoeff.{u,v} i (D.{u,v} x) = ∑ j : I, get.{u,v} x j • rightCoeff.{u,v} i (D.{u,v} (e j)) := by
      conv_lhs => rw [← sum_e.{u,v} x]
      simp only [map_sum, map_smulₛₗ, RingHom.id_apply]
    _ = get.{u,v} x i • e (vertex i) := by
      rw [Finset.sum_eq_single i]
      · simp [rightCoeff_e]
      · intro j _ hji
        by_cases h : j ≤ i
        · simp [rightCoeff_e i j h, hji]
        · simp [hx j (lt_of_not_ge h)]
      · simp

private theorem top_index (x : V.{v}) (hx : x ≠ 0) :
    ∃ i : I, get.{u,v} x i ≠ 0 ∧ ∀ j : I, i < j → get.{u,v} x j = 0 := by
  classical
  let t := Finset.univ.filter fun i : I => get.{u,v} x i ≠ 0
  have ht : t.Nonempty := by
    obtain ⟨i, hi⟩ : ∃ i : I, get.{u,v} x i ≠ 0 := by
      by_contra! h
      apply hx
      funext i
      exact congrArg (fun z : K.{u} => (ULift.up z.down : ULift.{v} F)) (h i)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  refine ⟨t.max' ht, (Finset.mem_filter.mp (Finset.max'_mem t ht)).2, ?_⟩
  intro j hj
  by_contra h
  have hjt : j ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  exact (not_lt_of_ge (Finset.le_max' t j hjt)) hj

private theorem rightCoeff_mem (C : Submodule K.{u} V.{v}) (i : I) (z : V.{v} ⊗[K.{u}] V.{v})
    (hz : z ∈ LinearMap.range (TensorProduct.map C.subtype C.subtype)) :
    rightCoeff.{u,v} i z ∈ C := by
  obtain ⟨w, rfl⟩ := hz
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simpa only [TensorProduct.map_tmul, rightCoeff_tmul, Submodule.subtype_apply] using
      C.smul_mem (get.{u,v} b.val i) a.property
  | add a b ha hb => simpa only [map_add] using C.add_mem ha hb

private theorem vertex_test (i : I) :
    eps (vertex i) = 1 ∧
      d (vertex i) = [(1,(vertex i,vertex i))] ∧
      m (vertex i) (vertex i) = [(1,0)] := by
  revert i
  decide

private def vertexGroupLike (i : I) : GroupLike K.{u} V.{v} where
  val := e (vertex i)
  isGroupLikeElem_val := by
    constructor
    · change ε.{u,v} (e (vertex i)) = 1
      rw [ε_e, (vertex_test i).1, liftCoeff_one]
    · change D.{u,v} (e (vertex i)) = E.{u,v} (vertex i,vertex i)
      rw [D_e, (vertex_test i).2.1]
      simp [interp_cons, interp_nil, liftCoeff_one]

private theorem doublePointed : IsPointed K.{u} V.{v} := by
  intro C hC hD
  obtain ⟨x, hxC, hx⟩ : ∃ x ∈ C, x ≠ 0 := by
    by_contra! h
    apply hC
    exact le_antisymm (fun x hx => by simpa using h x hx) bot_le
  obtain ⟨i, hi, htop⟩ := top_index.{u,v} x hx
  have h := rightCoeff_mem C i (D.{u,v} x) (hD x hxC)
  rw [rightCoeff_top.{u,v} i x htop] at h
  refine ⟨vertexGroupLike i, ?_⟩
  change e (vertex i) ∈ C
  simpa [smul_smul, inv_mul_cancel₀ hi] using C.smul_mem (get.{u,v} x i)⁻¹ h

private theorem classify_grouplike (g : GroupLike K.{u} V.{v}) :
    ∃ i : I, g.val = e (vertex i) := by
  obtain ⟨i, hi, htop⟩ := top_index.{u,v} g.val g.isGroupLikeElem_val.ne_zero
  have h := rightCoeff_top.{u,v} i g.val htop
  have hg : D.{u,v} g.val = g.val ⊗ₜ[K.{u}] g.val := g.isGroupLikeElem_val.comul_eq_tmul_self
  rw [hg, rightCoeff_tmul] at h
  refine ⟨i, ?_⟩
  simpa [smul_smul, inv_mul_cancel₀ hi] using congrArg ((get.{u,v} g.val i)⁻¹ • ·) h

private theorem vertex_mul_comm_test (i j : I) :
    m (vertex i) (vertex j) = m (vertex j) (vertex i) := by
  revert i j
  decide

local instance groupLikeMul : Mul (GroupLike K.{u} V.{v}) :=
  @GroupLike.instMul K.{u} V.{v} _ _ doubleBialgebra

private theorem doubleGroupComm (g h : GroupLike K.{u} V.{v}) : g * h = h * g := by
  obtain ⟨i, hi⟩ := classify_grouplike.{u,v} g
  obtain ⟨j, hj⟩ := classify_grouplike.{u,v} h
  apply GroupLike.ext
  change g.val * h.val = h.val * g.val
  rw [hi, hj, mul_e.{u,v}, mul_e.{u,v}, vertex_mul_comm_test]

private theorem group_square (g : GroupLike K.{u} V.{v}) : g.val ^ 2 = 1 := by
  obtain ⟨i, hi⟩ := classify_grouplike.{u,v} g
  rw [hi, pow_two, mul_e.{u,v}, (vertex_test i).2.2, one_e]
  simp [interp_cons, interp_nil, liftCoeff_one]

private theorem one_E : (1 : V.{v} ⊗[K.{u}] V.{v}) = E.{u,v} (0,0) :=
  Algebra.TensorProduct.one_def

private theorem R_inv_test :
    same (pair r rinv m₂) [(1,(0,0))] = true ∧
    same (pair rinv r m₂) [(1,(0,0))] = true := by decide

private def R : (V.{v} ⊗[K.{u}] V.{v})ˣ where
  val := interp.{u,_} r E.{u,v}
  inv := interp.{u,_} rinv E.{u,v}
  val_inv := by
    calc
      _ = interp.{u,_} (pair r rinv m₂) E.{u,v} := comb_mul_E.{u,v} r rinv
      _ = interp.{u,_} [(1,(0,0))] E.{u,v} := interp_of_same.{u,_} R_inv_test.1 E.{u,v}
      _ = E.{u,v} (0,0) := by simp [interp_cons, interp_nil, liftCoeff_one]
      _ = _ := one_E.symm
  inv_val := by
    calc
      _ = interp.{u,_} (pair rinv r m₂) E.{u,v} := comb_mul_E.{u,v} rinv r
      _ = interp.{u,_} [(1,(0,0))] E.{u,v} := interp_of_same.{u,_} R_inv_test.2 E.{u,v}
      _ = E.{u,v} (0,0) := by simp [interp_cons, interp_nil, liftCoeff_one]
      _ = _ := one_E.symm

private theorem R_comm_test (i : I) :
    same (pair r (d i) m₂) (pair (relabel (d i) Prod.swap) r m₂) = true := by
  revert i
  decide

private theorem R_comm_e (i : I) :
    interp.{u,_} r E.{u,v} * D.{u,v} (e i) =
      TensorProduct.comm K.{u} V.{v} V.{v} (D.{u,v} (e i)) * interp.{u,_} r E.{u,v} := by
  rw [D_e, comb_mul_E.{u,v}]
  have h : TensorProduct.comm K.{u} V.{v} V.{v} (interp.{u,_} (d i) E.{u,v}) = interp.{u,_} (relabel (d i) Prod.swap) E.{u,v} :=
    interp_linear_relabel (TensorProduct.comm K.{u} V.{v} V.{v}).toLinearMap _ E.{u,v} Prod.swap E.{u,v}
      (fun p => by simp [E])
  rw [h, comb_mul_E.{u,v}]
  exact interp_of_same.{u,_} (R_comm_test i) E.{u,v}

private theorem R_comm (x : V.{v}) :
    interp.{u,_} r E.{u,v} * D.{u,v} x = TensorProduct.comm K.{u} V.{v} V.{v} (D.{u,v} x) * interp.{u,_} r E.{u,v} :=
  DFunLike.congr_fun
    (ext_e (f := (LinearMap.mul K.{u} _ (interp.{u,_} r E.{u,v})).comp D.{u,v})
      (g := ((LinearMap.mul K.{u} _).flip (interp.{u,_} r E.{u,v})).comp
        ((TensorProduct.comm K.{u} V.{v} V.{v}).toLinearMap.comp D.{u,v})) R_comm_e) x

private def r12Data : Sparse (I × I × I) := relabel r fun p => (p.1,p.2,0)
private def r13Data : Sparse (I × I × I) := relabel r fun p => (p.1,0,p.2)
private def r23Data : Sparse (I × I × I) := relabel r fun p => (0,p)

private theorem r12_eval :
    TensorProduct.assoc K.{u} V.{v} V.{v} V.{v} (interp.{u,_} r E.{u,v} ⊗ₜ[K.{u}] (1 : V.{v})) = interp.{u,_} r12Data T.{u,v} := by
  let F := (TensorProduct.assoc K.{u} V.{v} V.{v} V.{v}).toLinearMap.comp
    ((TensorProduct.mk K.{u} (V.{v} ⊗[K.{u}] V.{v}) V.{v}).flip (1 : V.{v}))
  exact interp_linear_relabel F r E.{u,v} (fun p => (p.1,p.2,0)) T.{u,v} (fun p => by simp [F, E, T, one_e])

private def map13 : (V.{v} ⊗[K.{u}] V.{v}) →ₗ[K.{u}]
    V.{v} ⊗[K.{u}] (V.{v} ⊗[K.{u}] V.{v}) :=
  TensorProduct.map LinearMap.id (TensorProduct.mk K.{u} V.{v} V.{v} (e 0))

private theorem r13_eval : map13.{u,v} (interp.{u,_} r E.{u,v}) =
    interp.{u,_} r13Data T.{u,v} := by
  apply interp_linear_relabel _ _ E.{u,v} _ T.{u,v}
  intro p
  simp only [map13, E, TensorProduct.map_tmul, LinearMap.id_apply]
  rfl

private theorem r23_eval : (1 : V.{v}) ⊗ₜ[K.{u}] interp.{u,_} r E.{u,v} = interp.{u,_} r23Data T.{u,v} :=
  interp_linear_relabel (TensorProduct.mk K.{u} V.{v} (V.{v} ⊗[K.{u}] V.{v}) 1) _ E.{u,v} _ T.{u,v} (fun _ => rfl)

set_option maxHeartbeats 500000 in
set_option maxRecDepth 4096 in
private theorem R_legs_test :
    same (subst r dLeft) (pair r13Data r23Data m₃) = true ∧
    same (subst r dRight) (pair r13Data r12Data m₃) = true := by decide

private theorem R_first :
    TensorProduct.assoc K.{u} V.{v} V.{v} V.{v} ((D.{u,v}).rTensor V.{v} (interp.{u,_} r E.{u,v})) =
      map13.{u,v} (interp.{u,_} r E.{u,v}) * ((1 : V.{v}) ⊗ₜ[K.{u}] interp.{u,_} r E.{u,v}) := by
  rw [r13_eval, r23_eval, comb_mul_T.{u,v}]
  calc
    _ = interp.{u,_} (subst r dLeft) T.{u,v} :=
      interp_linear_subst ((TensorProduct.assoc K.{u} V.{v} V.{v} V.{v}).toLinearMap.comp ((D.{u,v}).rTensor V.{v}))
        _ E.{u,v} _ T.{u,v} dLeft_E
    _ = _ := interp_of_same.{u,_} R_legs_test.1 T.{u,v}

private theorem R_second :
    (D.{u,v}).lTensor V.{v} (interp.{u,_} r E.{u,v}) =
      map13.{u,v} (interp.{u,_} r E.{u,v}) *
        TensorProduct.assoc K.{u} V.{v} V.{v} V.{v} (interp.{u,_} r E.{u,v} ⊗ₜ[K.{u}] (1 : V.{v})) := by
  rw [r13_eval, r12_eval, comb_mul_T.{u,v}]
  calc
    _ = interp.{u,_} (subst r dRight) T.{u,v} :=
      interp_linear_subst ((D.{u,v}).lTensor V.{v}) _ E.{u,v} _ T.{u,v} dRight_E
    _ = _ := interp_of_same.{u,_} R_legs_test.2 T.{u,v}

private theorem R_isUniversal : IsUniversalRMatrix (k := K.{u}) R.{u,v} :=
  ⟨R_comm.{u,v}, R_first.{u,v}, R_second.{u,v}⟩

private theorem interp_coord (l : Sparse I) (i : I) :
    get.{u,v} (interp.{u,v} l e) i = liftCoeff.{u} (coeff l i) := by
  change coord.{u,v} i (interp.{u,_} l e) = _
  rw [interp_eq_sum, map_sum]
  simp only [map_smul]
  change (∑ j : I, liftCoeff.{u} (coeff l j) • get.{u,v} (e j) i) = _
  simp only [get_e, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

private theorem drinfeld_R : drinfeldElement (k := K.{u}) (R.{u,v}).val = interp.{u,_} uData e := by
  let F : V.{v} ⊗[K.{u}] V.{v} →ₗ[K.{u}] V.{v} := (LinearMap.mul' K.{u} V.{v}).comp
    (((S.{u,v}).rTensor V.{v}).comp (TensorProduct.comm K.{u} V.{v} V.{v}).toLinearMap)
  change F (interp.{u,_} r E.{u,v}) = _
  calc
    _ = interp.{u,_} (subst r fun p => sLeft p.swap) e :=
      interp_linear_subst F _ E.{u,v} _ e (fun p => by
        change LinearMap.mul' K.{u} V.{v} ((S.{u,v}).rTensor V.{v} (TensorProduct.comm K.{u} V.{v} V.{v} (E.{u,v} p))) = _
        simpa [E] using sLeft_E p.swap)
    _ = _ := interp_of_same.{u,_} (by decide) e

private theorem drinfeld_ne_antipode :
    drinfeldElement (k := K.{u}) (R.{u,v}).val ≠ HopfAlgebra.antipode K.{u} (drinfeldElement (k := K.{u}) (R.{u,v}).val) := by
  rw [drinfeld_R]
  change interp.{u,_} uData e ≠ S.{u,v} (interp.{u,_} uData e)
  rw [interp_linear_subst S.{u,v} _ e s e S_e]
  intro h
  have hh := congrArg (fun x : V.{v} => get.{u,v} x 0) h
  rw [interp_coord, interp_coord] at hh
  exact (show coeff uData 0 ≠ coeff (subst uData s) 0 by decide) (congrArg ULift.down hh)

local instance doubleFinite : FiniteDimensional K.{u} V.{v} :=
  (B.{u,v}).finiteDimensional_of_finite

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_266480.main) := by
  intro h
  obtain ⟨v, g, hv, hg⟩ := @h K V _ doubleRing doubleHopf doubleFinite R R_isUniversal doublePointed doubleGroupComm
  have he := (group_square g).symm.trans hg
  have hu := (congrArg (fun x => x * v.val) he).symm
  exact drinfeld_ne_antipode <| (by simpa [mul_assoc] using hu : _ = v.val).trans hv

end
end SweedlerDouble
