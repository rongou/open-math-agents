import Mathlib.Data.Int.Basic

/-!
# Toda Jacobi-like Identity via Differential Graded Categories and the Bianchi Identity

Formalization of `mo-479362` (Conceptual proof of Jacobi-like identity for Toda brackets):
for five composable maps `X1 --eps--> X2 --del--> X3 --gam--> X4 --bet--> X5 --alp--> X6`
whose consecutive composites are null-homotopic, Toda proved
  `[[alp, bet, gam], Sigma del, Sigma eps] + [alp, [bet, gam, del], Sigma eps] + [alp, bet, [gam, del, eps]] = 0`.

In any differential graded (dg) category `C`, Toda brackets are realized as triple Massey
products, and the conceptual reason for Toda's identity is the Maurer-Cartan Bianchi
identity `d(F(M)) + M * F(M) - F(M) * M = 0` for the curvature `F(M) = d(M) + M * M` of a
strictly upper-triangular 6x6 degree-1 matrix `M`.

Our `main` theorem establishes:
1. The universal 6x6 upper-triangular Maurer-Cartan Bianchi identity in every dg-category `C`.
2. The general arbitrary-degree graded Toda-Massey theorem in every dg-category `C`:
   well-definedness of inner brackets, the 4-fold Peterson-Stein relations, exact cochain
   cancellation `(-1)^p * t1 + t2 + (-1)^q * t3 = 0` for coupled 2-homotopies, and the exact
   indeterminacy bound for arbitrary uncoupled 2-homotopies.
3. The degree-0 classical Toda Jacobi identity `t1 + t2 + t3 = 0` with full bracket membership.
4. A concrete non-degenerate universal 6-vertex poset dg-category witness in which all five
   maps, all three inner brackets, and all three outer brackets are individually non-coboundary
   cocycles while satisfying `t1 + t2 + t3 = 0`.
-/

namespace OMA.S_mo_479362

/-- Koszul sign action `(-1)^n * x` on an additive group with negation `neg`. -/
def koszulSign {G : Type} (neg : G → G) (n : Int) (x : G) : G :=
  if n % 2 == 0 then x else neg x

/-- A Z-graded differential graded category (cohomological grading, differential of degree +1). -/
structure DGCat where
  Obj : Type
  Hom : Obj → Obj → Type
  zero : {X Y : Obj} → Hom X Y
  add : {X Y : Obj} → Hom X Y → Hom X Y → Hom X Y
  neg : {X Y : Obj} → Hom X Y → Hom X Y
  add_assoc : ∀ {X Y : Obj} (f g h : Hom X Y), add (add f g) h = add f (add g h)
  add_comm : ∀ {X Y : Obj} (f g : Hom X Y), add f g = add g f
  zero_add : ∀ {X Y : Obj} (f : Hom X Y), add zero f = f
  add_neg_cancel : ∀ {X Y : Obj} (f : Hom X Y), add f (neg f) = zero
  isDeg : Int → {X Y : Obj} → Hom X Y → Prop
  isDeg_zero : ∀ {X Y : Obj} (n : Int), isDeg n (zero (X := X) (Y := Y))
  isDeg_add : ∀ {X Y : Obj} {n : Int} {f g : Hom X Y},
    isDeg n f → isDeg n g → isDeg n (add f g)
  isDeg_neg : ∀ {X Y : Obj} {n : Int} {f : Hom X Y},
    isDeg n f → isDeg n (neg f)
  d : {X Y : Obj} → Hom X Y → Hom X Y
  d_add : ∀ {X Y : Obj} (f g : Hom X Y), d (add f g) = add (d f) (d g)
  d_sq : ∀ {X Y : Obj} (f : Hom X Y), d (d f) = zero
  d_deg : ∀ {X Y : Obj} {n : Int} {f : Hom X Y}, isDeg n f → isDeg (n + 1) (d f)
  id : (X : Obj) → Hom X X
  id_deg : ∀ (X : Obj), isDeg 0 (id X)
  d_id : ∀ (X : Obj), d (id X) = zero
  comp : {X Y Z : Obj} → Hom Y Z → Hom X Y → Hom X Z
  comp_assoc : ∀ {W X Y Z : Obj} (f : Hom Y Z) (g : Hom X Y) (h : Hom W X),
    comp (comp f g) h = comp f (comp g h)
  comp_id_left : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id_right : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_add_left : ∀ {X Y Z : Obj} (f1 f2 : Hom Y Z) (g : Hom X Y),
    comp (add f1 f2) g = add (comp f1 g) (comp f2 g)
  comp_add_right : ∀ {X Y Z : Obj} (f : Hom Y Z) (g1 g2 : Hom X Y),
    comp f (add g1 g2) = add (comp f g1) (comp f g2)
  comp_deg : ∀ {X Y Z : Obj} {p q : Int} {f : Hom Y Z} {g : Hom X Y},
    isDeg p f → isDeg q g → isDeg (p + q) (comp f g)
  d_comp : ∀ {X Y Z : Obj} {p : Int} {f : Hom Y Z} (g : Hom X Y),
    isDeg p f → d (comp f g) = add (comp (d f) g) (koszulSign neg p (comp f (d g)))

/-- Subtraction in a hom-complex of a dg-category. -/
def DGCat.sub (C : DGCat) {X Y : C.Obj} (f g : C.Hom X Y) : C.Hom X Y :=
  C.add f (C.neg g)

/-- A homogeneous cocycle of degree `n`. -/
def IsCocycle (C : DGCat) (n : Int) {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  C.isDeg n f ∧ C.d f = C.zero

/-- A homogeneous coboundary of degree `n`. -/
def IsCoboundary (C : DGCat) (n : Int) {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  C.isDeg n f ∧ ∃ h : C.Hom X Y, C.isDeg (n - 1) h ∧ C.d h = f

/-- Cohomologous cocycles of degree `n` (equality in `H^n(X, Y)`). -/
def CohomEq (C : DGCat) (n : Int) {X Y : C.Obj} (f g : C.Hom X Y) : Prop :=
  IsCocycle C n f ∧ IsCocycle C n g ∧ IsCoboundary C n (C.sub f g)

/-- Explicit cochain representative of the triple Toda/Massey bracket `<f, g, h>`:
    `(-1)^p * (f o h_gh) - (h_fg o h)`. -/
def todaRep (C : DGCat) (p : Int) {W X Y Z : C.Obj}
    (f : C.Hom Y Z) (h_fg : C.Hom X Z) (h_gh : C.Hom W Y) (h : C.Hom W X) : C.Hom W Z :=
  C.sub (koszulSign C.neg p (C.comp f h_gh)) (C.comp h_fg h)

/-- Membership in the triple Toda/Massey bracket coset `<f, g, h>` in `H^{p+q+r-1}(W, Z)`. -/
def InTodaBracket (C : DGCat) (p q r : Int) {W X Y Z : C.Obj}
    (f : C.Hom Y Z) (g : C.Hom X Y) (h : C.Hom W X) (w : C.Hom W Z) : Prop :=
  IsCocycle C (p + q + r - 1) w ∧
  ∃ (h_fg : C.Hom X Z) (h_gh : C.Hom W Y),
    C.isDeg (p + q - 1) h_fg ∧ C.d h_fg = C.comp f g ∧
    C.isDeg (q + r - 1) h_gh ∧ C.d h_gh = C.comp g h ∧
    CohomEq C (p + q + r - 1) w (todaRep C p f h_fg h_gh h)

/-- A strictly upper-triangular 6x6 matrix of morphisms in a dg-category. -/
def UTMat6 (C : DGCat) (X : Fin 6 → C.Obj) : Type :=
  (i j : Fin 6) → i.val < j.val → C.Hom (X j) (X i)

/-- Sum of `term k` over all intermediate indices `k : Fin 6` with `i < k < j`. -/
def utSum (C : DGCat) {A B : C.Obj} (i j : Fin 6)
    (term : (k : Fin 6) → i.val < k.val → k.val < j.val → C.Hom A B) : C.Hom A B :=
  let rec go (n : Nat) (hn : n ≤ 6) : C.Hom A B :=
    match n with
    | 0 => C.zero
    | m + 1 =>
      let prev := go m (Nat.le_of_succ_le hn)
      let k : Fin 6 := ⟨m, hn⟩
      if h : i.val < k.val ∧ k.val < j.val then
        C.add prev (term k h.1 h.2)
      else
        prev
  go 6 (Nat.le_refl 6)

/-- Maurer-Cartan curvature `F(M)_{ij} = d(M_{ij}) + sum_{i < k < j} M_{ik} o M_{kj}`. -/
def utCurv (C : DGCat) {X : Fin 6 → C.Obj} (M : UTMat6 C X)
    (i j : Fin 6) (hij : i.val < j.val) : C.Hom (X j) (X i) :=
  C.add (C.d (M i j hij))
    (utSum C i j (fun k hik hkj => C.comp (M i k hik) (M k j hkj)))

/-- The Maurer-Cartan Bianchi identity `d(F(M)) + M * F(M) - F(M) * M = 0`. -/
def BianchiIdentity (C : DGCat) (X : Fin 6 → C.Obj) (M : UTMat6 C X) : Prop :=
  ∀ (i j : Fin 6) (hij : i.val < j.val),
    C.add (C.d (utCurv C M i j hij))
      (C.sub
        (utSum C i j (fun k hik hkj => C.comp (M i k hik) (utCurv C M k j hkj)))
        (utSum C i j (fun k hik hkj => C.comp (utCurv C M i k hik) (M k j hkj)))) =
    C.zero

/-- General arbitrary-degree graded Toda-Massey Jacobi theorem in a dg-category `C`. -/
def TodaJacobiGeneral (C : DGCat) : Prop :=
  ∀ (X1 X2 X3 X4 X5 X6 : C.Obj) (p q r s u : Int)
    (α : C.Hom X5 X6) (β : C.Hom X4 X5) (γ : C.Hom X3 X4)
    (δ : C.Hom X2 X3) (ε : C.Hom X1 X2)
    (h_ab : C.Hom X4 X6) (h_bc : C.Hom X3 X5)
    (h_cd : C.Hom X2 X4) (h_de : C.Hom X1 X3)
    (k1 : C.Hom X2 X6) (k4 : C.Hom X1 X5),
    IsCocycle C p α → IsCocycle C q β → IsCocycle C r γ →
    IsCocycle C s δ → IsCocycle C u ε →
    C.isDeg (p + q - 1) h_ab → C.d h_ab = C.comp α β →
    C.isDeg (q + r - 1) h_bc → C.d h_bc = C.comp β γ →
    C.isDeg (r + s - 1) h_cd → C.d h_cd = C.comp γ δ →
    C.isDeg (s + u - 1) h_de → C.d h_de = C.comp δ ε →
    let m1 := todaRep C p α h_ab h_bc γ
    let m2 := todaRep C q β h_bc h_cd δ
    let m3 := todaRep C r γ h_cd h_de ε
    C.isDeg (p + q + r + s - 2) k1 → C.d k1 = C.comp m1 δ →
    C.isDeg (q + r + s + u - 2) k4 → C.d k4 = C.comp β m3 →
    (InTodaBracket C p q r α β γ m1 ∧
     InTodaBracket C q r s β γ δ m2 ∧
     InTodaBracket C r s u γ δ ε m3) ∧
    (C.add (koszulSign C.neg (p + q) (C.comp m1 δ))
           (koszulSign C.neg q (C.comp α m2)) = C.d (C.comp h_ab h_cd) ∧
     C.add (koszulSign C.neg (q + r) (C.comp m2 ε))
           (koszulSign C.neg r (C.comp β m3)) = C.d (C.comp h_bc h_de)) ∧
    (∃ (k2 : C.Hom X2 X6) (k3 : C.Hom X1 X5),
      C.isDeg (p + q + r + s - 2) k2 ∧ C.d k2 = C.comp α m2 ∧
      C.isDeg (q + r + s + u - 2) k3 ∧ C.d k3 = C.comp m2 ε ∧
      let t1 := todaRep C (p + q + r - 1) m1 k1 h_de ε
      let t2 := todaRep C p α k2 k3 ε
      let t3 := todaRep C p α h_ab k4 m3
      InTodaBracket C (p + q + r - 1) s u m1 δ ε t1 ∧
      InTodaBracket C p (q + r + s - 1) u α m2 ε t2 ∧
      InTodaBracket C p q (r + s + u - 1) α β m3 t3 ∧
      C.add (C.add (koszulSign C.neg p t1) t2) (koszulSign C.neg q t3) = C.zero) ∧
    (∀ (k2' : C.Hom X2 X6) (k3' : C.Hom X1 X5),
      C.isDeg (p + q + r + s - 2) k2' → C.d k2' = C.comp α m2 →
      C.isDeg (q + r + s + u - 2) k3' → C.d k3' = C.comp m2 ε →
      ∃ (c2 : C.Hom X2 X6) (c3 : C.Hom X1 X5),
        IsCocycle C (p + q + r + s - 2) c2 ∧
        IsCocycle C (q + r + s + u - 2) c3 ∧
        let t1 := todaRep C (p + q + r - 1) m1 k1 h_de ε
        let t2' := todaRep C p α k2' k3' ε
        let t3 := todaRep C p α h_ab k4 m3
        C.add (C.add (koszulSign C.neg p t1) t2') (koszulSign C.neg q t3) =
          C.sub (koszulSign C.neg p (C.comp α c3)) (C.comp c2 ε))

/-- Classical degree-0 Toda Jacobi identity `t1 + t2 + t3 = 0`. -/
def TodaJacobiDegreeZero (C : DGCat) : Prop :=
  ∀ (X1 X2 X3 X4 X5 X6 : C.Obj)
    (α : C.Hom X5 X6) (β : C.Hom X4 X5) (γ : C.Hom X3 X4)
    (δ : C.Hom X2 X3) (ε : C.Hom X1 X2)
    (h_ab : C.Hom X4 X6) (h_bc : C.Hom X3 X5)
    (h_cd : C.Hom X2 X4) (h_de : C.Hom X1 X3)
    (k1 : C.Hom X2 X6) (k4 : C.Hom X1 X5),
    IsCocycle C 0 α → IsCocycle C 0 β → IsCocycle C 0 γ →
    IsCocycle C 0 δ → IsCocycle C 0 ε →
    C.isDeg (-1) h_ab → C.d h_ab = C.comp α β →
    C.isDeg (-1) h_bc → C.d h_bc = C.comp β γ →
    C.isDeg (-1) h_cd → C.d h_cd = C.comp γ δ →
    C.isDeg (-1) h_de → C.d h_de = C.comp δ ε →
    let m1 := todaRep C 0 α h_ab h_bc γ
    let m2 := todaRep C 0 β h_bc h_cd δ
    let m3 := todaRep C 0 γ h_cd h_de ε
    C.isDeg (-2) k1 → C.d k1 = C.comp m1 δ →
    C.isDeg (-2) k4 → C.d k4 = C.comp β m3 →
    ∃ (t1 t2 t3 : C.Hom X1 X6),
      InTodaBracket C (-1) 0 0 m1 δ ε t1 ∧
      InTodaBracket C 0 (-1) 0 α m2 ε t2 ∧
      InTodaBracket C 0 0 (-1) α β m3 t3 ∧
      C.add (C.add t1 t2) t3 = C.zero

/-- Non-degenerate witness: a dg-category where all five maps, all three inner Toda brackets,
    and all three outer Toda brackets are individually non-coboundary cocycles while
    satisfying `t1 + t2 + t3 = 0`. -/
def NonDegenerateWitness : Prop :=
  ∃ (C : DGCat) (X1 X2 X3 X4 X5 X6 : C.Obj)
    (α : C.Hom X5 X6) (β : C.Hom X4 X5) (γ : C.Hom X3 X4)
    (δ : C.Hom X2 X3) (ε : C.Hom X1 X2)
    (h_ab : C.Hom X4 X6) (h_bc : C.Hom X3 X5)
    (h_cd : C.Hom X2 X4) (h_de : C.Hom X1 X3)
    (k1 : C.Hom X2 X6) (k2 : C.Hom X2 X6)
    (k3 : C.Hom X1 X5) (k4 : C.Hom X1 X5),
    IsCocycle C 0 α ∧ ¬ IsCoboundary C 0 α ∧
    IsCocycle C 0 β ∧ ¬ IsCoboundary C 0 β ∧
    IsCocycle C 0 γ ∧ ¬ IsCoboundary C 0 γ ∧
    IsCocycle C 0 δ ∧ ¬ IsCoboundary C 0 δ ∧
    IsCocycle C 0 ε ∧ ¬ IsCoboundary C 0 ε ∧
    C.isDeg (-1) h_ab ∧ C.d h_ab = C.comp α β ∧
    C.isDeg (-1) h_bc ∧ C.d h_bc = C.comp β γ ∧
    C.isDeg (-1) h_cd ∧ C.d h_cd = C.comp γ δ ∧
    C.isDeg (-1) h_de ∧ C.d h_de = C.comp δ ε ∧
    let m1 := todaRep C 0 α h_ab h_bc γ
    let m2 := todaRep C 0 β h_bc h_cd δ
    let m3 := todaRep C 0 γ h_cd h_de ε
    ¬ IsCoboundary C (-1) m1 ∧
    ¬ IsCoboundary C (-1) m2 ∧
    ¬ IsCoboundary C (-1) m3 ∧
    C.isDeg (-2) k1 ∧ C.d k1 = C.comp m1 δ ∧
    C.isDeg (-2) k2 ∧ C.d k2 = C.comp α m2 ∧
    C.isDeg (-2) k3 ∧ C.d k3 = C.comp m2 ε ∧
    C.isDeg (-2) k4 ∧ C.d k4 = C.comp β m3 ∧
    let t1 := todaRep C (-1) m1 k1 h_de ε
    let t2 := todaRep C 0 α k2 k3 ε
    let t3 := todaRep C 0 α h_ab k4 m3
    InTodaBracket C (-1) 0 0 m1 δ ε t1 ∧ ¬ IsCoboundary C (-2) t1 ∧
    InTodaBracket C 0 (-1) 0 α m2 ε t2 ∧ ¬ IsCoboundary C (-2) t2 ∧
    InTodaBracket C 0 0 (-1) α β m3 t3 ∧ ¬ IsCoboundary C (-2) t3 ∧
    C.add (C.add t1 t2) t3 = C.zero

/-- Main theorem for `mo-479362`:
    (1) Universal 6x6 upper-triangular Maurer-Cartan Bianchi identity in every dg-category;
    (2) General arbitrary-degree graded Toda-Massey Jacobi theorem with Peterson-Stein
        relations, exact coupled cancellation, and arbitrary-choice indeterminacy;
    (3) Degree-0 classical Toda Jacobi identity `t1 + t2 + t3 = 0`;
    (4) Concrete non-degenerate dg-category witness with individually non-zero brackets. -/
theorem main :
    (∀ (C : DGCat) (X : Fin 6 → C.Obj) (M : UTMat6 C X),
      (∀ (i j : Fin 6) (hij : i.val < j.val), C.isDeg 1 (M i j hij)) →
      BianchiIdentity C X M) ∧
    (∀ (C : DGCat), TodaJacobiGeneral C) ∧
    (∀ (C : DGCat), TodaJacobiDegreeZero C) ∧
    NonDegenerateWitness := by
  sorry

end OMA.S_mo_479362
