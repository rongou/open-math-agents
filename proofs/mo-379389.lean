import OMAStatements.S_mo_379389

namespace OMA.S_mo_379389

universe u v

/-! ## Section 1: Core Algebra for `Lin`, `LinEq`, `signInt`, and `linSumFin` -/

private lemma linEq_refl {a : Type u} (u : Lin a) : LinEq u u :=
  fun _ => rfl

private lemma linEq_symm {a : Type u} {u v : Lin a} (h : LinEq u v) : LinEq v u :=
  fun f => (h f).symm

private lemma linEq_trans {a : Type u} {u v w : Lin a} (h1 : LinEq u v) (h2 : LinEq v w) :
    LinEq u w :=
  fun f => (h1 f).trans (h2 f)

private lemma eval_zero {a : Type u} (f : a → Int) : Lin.eval f Lin.zero = 0 := rfl

private lemma eval_single {a : Type u} (f : a → Int) (x : a) :
    Lin.eval f (Lin.single x) = f x := by
  simp [Lin.single, Lin.eval]

private lemma eval_add {a : Type u} (f : a → Int) (u v : Lin a) :
    Lin.eval f (Lin.add u v) = Lin.eval f u + Lin.eval f v := by
  induction u with
  | nil => simp [Lin.add, Lin.eval]
  | cons p rest ih =>
    simp only [Lin.add, List.cons_append, Lin.eval]
    rw [← Lin.add, ih, Int.add_assoc]

private lemma eval_smul {a : Type u} (f : a → Int) (c : Int) (u : Lin a) :
    Lin.eval f (Lin.smul c u) = c * Lin.eval f u := by
  induction u with
  | nil => simp [Lin.smul, Lin.eval]
  | cons p rest ih =>
    simp only [Lin.smul, List.map, Lin.eval]
    rw [← Lin.smul, ih, Int.mul_add, Int.mul_assoc]

private lemma eval_neg {a : Type u} (f : a → Int) (u : Lin a) :
    Lin.eval f (Lin.neg u) = -Lin.eval f u := by
  simp [Lin.neg, eval_smul]

private lemma eval_sub {a : Type u} (f : a → Int) (u v : Lin a) :
    Lin.eval f (Lin.sub u v) = Lin.eval f u - Lin.eval f v := by
  rw [Lin.sub, eval_add, eval_neg, Int.sub_eq_add_neg]

private lemma eval_map {a : Type u} {b : Type v} (f : b → Int) (g : a → b) (u : Lin a) :
    Lin.eval f (Lin.map g u) = Lin.eval (fun x => f (g x)) u := by
  induction u with
  | nil => rfl
  | cons p rest ih =>
    simp only [Lin.map, List.map, Lin.eval]
    rw [← Lin.map, ih]

private lemma eval_lift {a : Type u} {b : Type v} (f : b → Int) (g : a → Lin b) (u : Lin a) :
    Lin.eval f (Lin.lift g u) = Lin.eval (fun x => Lin.eval f (g x)) u := by
  induction u with
  | nil => rfl
  | cons p rest ih =>
    simp only [Lin.lift, List.map_cons, List.flatten_cons, Lin.eval]
    rw [← Lin.add, eval_add, eval_smul]
    exact congrArg (p.1 * Lin.eval f (g p.2) + ·) ih

private lemma eval_tprod {a : Type u} {b : Type v} (f : a × b → Int) (u : Lin a) (v : Lin b) :
    Lin.eval f (Lin.tprod u v) =
      Lin.eval (fun x => Lin.eval (fun y => f (x, y)) v) u := by
  unfold Lin.tprod
  rw [eval_lift]
  have hfn : (fun x => Lin.eval f (Lin.lift (fun y => Lin.single (x, y)) v)) =
      (fun x => Lin.eval (fun y => f (x, y)) v) := by
    funext x
    rw [eval_lift]
    congr 1
    funext y
    exact eval_single f (x, y)
  rw [hfn]

private lemma eval_grpRingMul {G : Grp.{u}} (f : G.Carrier → Int) (u v : Lin G.Carrier) :
    Lin.eval f (grpRingMul G u v) =
      Lin.eval (fun g => Lin.eval (fun h => f (G.mul g h)) v) u := by
  unfold grpRingMul
  rw [eval_lift]
  congr 1
  funext g
  rw [eval_lift]
  congr 1
  funext h
  exact eval_single f (G.mul g h)

private lemma eval_fn_add {a : Type u} (g1 g2 : a → Int) (u : Lin a) :
    Lin.eval (fun x => g1 x + g2 x) u = Lin.eval g1 u + Lin.eval g2 u := by
  induction u with
  | nil => rfl
  | cons p rest ih =>
    simp only [Lin.eval]
    rw [ih, Int.mul_add]
    omega

private lemma eval_fn_mul {a : Type u} (c : Int) (g : a → Int) (u : Lin a) :
    Lin.eval (fun x => c * g x) u = c * Lin.eval g u := by
  induction u with
  | nil => simp [Lin.eval]
  | cons p rest ih =>
    simp only [Lin.eval]
    rw [ih, Int.mul_add, ← Int.mul_assoc, Int.mul_comm p.1 c, Int.mul_assoc]

private lemma eval_fn_zero {a : Type u} (u : Lin a) :
    Lin.eval (fun _ : a => (0 : Int)) u = 0 := by
  induction u with
  | nil => rfl
  | cons p rest ih => simp [Lin.eval, ih]

private lemma linEq_lift_congr {a : Type u} {b : Type v} (g : a → Lin b) {u v : Lin a}
    (h : LinEq u v) : LinEq (Lin.lift g u) (Lin.lift g v) := by
  intro f
  rw [eval_lift, eval_lift]
  exact h (fun x => Lin.eval f (g x))

private lemma linEq_lift_congr_fn {a : Type u} {b : Type v} {g1 g2 : a → Lin b}
    (h : ∀ x, LinEq (g1 x) (g2 x)) (u : Lin a) : LinEq (Lin.lift g1 u) (Lin.lift g2 u) := by
  intro f
  rw [eval_lift, eval_lift]
  have hfn : (fun x => Lin.eval f (g1 x)) = (fun x => Lin.eval f (g2 x)) := by
    funext x; exact h x f
  rw [hfn]

private def intSumFin : ∀ (m : Nat), (Fin m → Int) → Int
  | 0, _ => 0
  | m + 1, g => intSumFin m (fun i => g ⟨i.1, by omega⟩) + g ⟨m, by omega⟩

private lemma eval_linSumFin_eq {a : Type u} (f : a → Int) :
    ∀ (m : Nat) (g : Fin m → Lin a),
      Lin.eval f (linSumFin m g) = intSumFin m (fun i => Lin.eval f (g i)) := by
  intro m
  induction m with
  | zero => intro g; rfl
  | succ m ih =>
    intro g
    simp only [linSumFin, intSumFin, eval_add]
    rw [ih]

private lemma intSumFin_congr {m : Nat} {g1 g2 : Fin m → Int} (h : ∀ i, g1 i = g2 i) :
    intSumFin m g1 = intSumFin m g2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [intSumFin]
    rw [ih (fun i => h ⟨i.1, by omega⟩), h ⟨m, by omega⟩]

private lemma intSumFin_zero {m : Nat} : intSumFin m (fun _ => (0 : Int)) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [intSumFin, ih]

private lemma intSumFin_add {m : Nat} (g1 g2 : Fin m → Int) :
    intSumFin m (fun i => g1 i + g2 i) = intSumFin m g1 + intSumFin m g2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [intSumFin]
    rw [ih]
    omega

private lemma intSumFin_mul_left {m : Nat} (c : Int) (g : Fin m → Int) :
    intSumFin m (fun i => c * g i) = c * intSumFin m g := by
  induction m with
  | zero => simp [intSumFin]
  | succ m ih =>
    simp only [intSumFin]
    rw [ih, Int.mul_add]

private lemma intSumFin_succ_first {m : Nat} (g : Fin (m + 1) → Int) :
    intSumFin (m + 1) g = g ⟨0, by omega⟩ + intSumFin m (fun i => g ⟨i.1 + 1, by omega⟩) := by
  induction m with
  | zero => simp [intSumFin]
  | succ m ih =>
    rw [intSumFin, ih (fun i => g ⟨i.1, by omega⟩), intSumFin]
    dsimp only
    omega

private lemma intSumFin_split (p q : Nat) (g : Fin (p + q) → Int) :
    intSumFin (p + q) g =
      intSumFin p (fun i => g ⟨i.1, by omega⟩) +
      intSumFin q (fun j => g ⟨p + j.1, by omega⟩) := by
  induction q with
  | zero => simp [intSumFin]
  | succ q ih =>
    have hstep : intSumFin (p + (q + 1)) g =
        intSumFin (p + q) (fun i => g ⟨i.1, by have := i.2; omega⟩) + g ⟨p + q, by omega⟩ := rfl
    rw [hstep, ih, intSumFin]
    dsimp only
    omega

private lemma signInt_0 : signInt 0 = 1 := rfl
private lemma signInt_1 : signInt 1 = -1 := rfl
private lemma signInt_2 : signInt 2 = 1 := rfl

private lemma signInt_succ (i : Nat) : signInt (i + 1) = -signInt i := by
  unfold signInt
  by_cases hi : i % 2 = 0
  · have h1 : (i + 1) % 2 ≠ 0 := by omega
    simp [hi, h1]
  · have h1 : (i + 1) % 2 = 0 := by omega
    simp [hi, h1]

private lemma signInt_add (a b : Nat) : signInt (a + b) = signInt a * signInt b := by
  induction b with
  | zero => simp [signInt]
  | succ b ih =>
    rw [← Nat.add_assoc, signInt_succ, signInt_succ, ih]
    simp [Int.mul_neg]

private lemma eval_boundaryBasis (K : SimplicialSet.{u}) (n : Nat)
    (f : K.simplex n → Int) (x : K.simplex (n + 1)) :
    Lin.eval f (boundaryBasis K n x) =
      intSumFin (n + 2) (fun i => signInt i.1 * f (K.face i x)) := by
  unfold boundaryBasis
  rw [eval_linSumFin_eq]
  apply intSumFin_congr
  intro i
  rw [eval_smul, eval_single]

/-! ## Section 2: Alexander-Whitney DG-Coalgebra and Maurer-Cartan Equivalence (Pillar 1) -/

/-- Double sum of an antisymmetric triangular matrix vanishes:
    if `F i j + F (j-1) i = 0` for `i < j`, then `sum_j sum_i F i j = 0`. -/
private lemma intSumFin_simplicial_cancel :
    ∀ (m : Nat) (F : Fin (m + 1) → Fin (m + 2) → Int),
      (∀ (i : Fin (m + 1)) (j : Fin (m + 2)), i.1 < j.1 →
        F i j + F ⟨j.1 - 1, by have := j.2; omega⟩ ⟨i.1, by have := i.2; omega⟩ = 0) →
      intSumFin (m + 2) (fun j => intSumFin (m + 1) (fun i => F i j)) = 0 := by
  intro m
  induction m with
  | zero =>
    intro F hF
    simp only [intSumFin]
    have h01 := hF ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide)
    have hidx : (⟨1 - 1, by omega⟩ : Fin 1) = ⟨0, by omega⟩ := rfl
    rw [hidx] at h01
    dsimp only at h01 ⊢
    omega
  | succ m ih =>
    intro F hF
    have houter :
        intSumFin (m + 3) (fun j => intSumFin (m + 2) (fun i => F i j)) =
        intSumFin (m + 2) (fun j => intSumFin (m + 2) (fun i => F i ⟨j.1, by have := j.2; omega⟩)) +
        intSumFin (m + 2) (fun i => F i ⟨m + 2, by omega⟩) := rfl
    rw [houter]
    have hinner :
        intSumFin (m + 2) (fun j => intSumFin (m + 2) (fun i => F i ⟨j.1, by have := j.2; omega⟩)) =
        intSumFin (m + 2) (fun j =>
          intSumFin (m + 1) (fun i => F ⟨i.1, by have := i.2; omega⟩ ⟨j.1, by have := j.2; omega⟩) +
          F ⟨m + 1, by omega⟩ ⟨j.1, by have := j.2; omega⟩) := by
      apply intSumFin_congr; intro j; rfl
    rw [hinner, intSumFin_add]
    have hsub : intSumFin (m + 2) (fun j =>
        intSumFin (m + 1) (fun i => F ⟨i.1, by have := i.2; omega⟩ ⟨j.1, by have := j.2; omega⟩)) = 0 := by
      apply ih
      intro i j hij
      exact hF ⟨i.1, by have := i.2; omega⟩ ⟨j.1, by have := j.2; omega⟩ hij
    rw [hsub, Int.zero_add]
    rw [← intSumFin_add]
    have hall0 :
        intSumFin (m + 2) (fun i => F ⟨m + 1, by omega⟩ ⟨i.1, by have := i.2; omega⟩ + F i ⟨m + 2, by omega⟩) =
        intSumFin (m + 2) (fun _ => 0) := by
      apply intSumFin_congr
      intro i
      have h := hF i ⟨m + 2, by omega⟩ (by have := i.2; omega)
      have hidx : (⟨m + 2 - 1, by omega⟩ : Fin (m + 2)) = ⟨m + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hidx] at h
      omega
    rw [hall0, intSumFin_zero]

private lemma simplicialDiff_sq_zero (K : SimplicialSet.{u}) (n : Nat)
    (u : Lin (K.simplex (n + 2))) :
    LinEq (simplicialDiff K n (simplicialDiff K (n + 1) u)) Lin.zero := by
  intro f
  rw [eval_zero]
  unfold simplicialDiff
  rw [eval_lift, eval_lift]
  have hfn : ∀ x : K.simplex (n + 2),
      Lin.eval (fun y => Lin.eval f (boundaryBasis K n y)) (boundaryBasis K (n + 1) x) = 0 := by
    intro x
    rw [eval_boundaryBasis]
    have h1 : intSumFin (n + 3) (fun j => signInt j.1 * Lin.eval f (boundaryBasis K n (K.face j x))) =
        intSumFin (n + 3) (fun j => intSumFin (n + 2) (fun i =>
          signInt j.1 * signInt i.1 * f (K.face i (K.face j x)))) := by
      apply intSumFin_congr
      intro j
      rw [eval_boundaryBasis, ← intSumFin_mul_left]
      apply intSumFin_congr
      intro i
      rw [Int.mul_assoc]
    rw [h1]
    apply intSumFin_simplicial_cancel
    intro i j hij
    rw [K.face_face i j hij x]
    have hj1 : j.1 = (j.1 - 1) + 1 := by omega
    have hs : signInt j.1 = -signInt (j.1 - 1) := by
      rw [← signInt_succ, ← hj1]
    rw [hs]
    have hmul : (-signInt (j.1 - 1)) * signInt i.1 = -(signInt i.1 * signInt (j.1 - 1)) := by
      rw [Int.neg_mul, Int.mul_comm]
    rw [hmul, Int.neg_mul]
    dsimp only
    omega
  have hfun : (fun x => Lin.eval (fun y => Lin.eval f (boundaryBasis K n y)) (boundaryBasis K (n + 1) x)) =
      (fun _ => (0 : Int)) := funext hfn
  rw [hfun]
  exact eval_fn_zero u

/-! ### Front and Back Face Lemmas for Alexander-Whitney -/

private lemma cast_cast {F : Nat → Type u} {a b c : Nat} (h1 : a = b) (h2 : b = c) (x : F a) :
    h2 ▸ (h1 ▸ x) = (h1.trans h2) ▸ x := by
  subst h1; subst h2; rfl

private lemma face_cast (K : SimplicialSet.{u}) {a b : Nat} (hab : a = b)
    (i : Fin (a + 2)) (x : K.simplex (a + 1)) :
    (hab ▸ K.face i x) =
      K.face ⟨i.1, by have := i.2; omega⟩ ((congrArg (· + 1) hab) ▸ x) := by
  subst hab; rfl

private lemma face_cast_symm (K : SimplicialSet.{u}) {a b : Nat} (hab : a = b)
    (i : Fin (b + 2)) (x : K.simplex (a + 1)) :
    K.face i ((congrArg (· + 1) hab) ▸ x) =
      hab ▸ K.face ⟨i.1, by have := i.2; omega⟩ x := by
  subst hab; rfl

private lemma frontFace_frontFace (K : SimplicialSet.{u}) (p q r : Nat)
    (x : K.simplex (p + q + r)) :
    frontFace K p q (frontFace K (p + q) r x) =
      frontFace K p (q + r) ((by omega : p + q + r = p + (q + r)) ▸ x) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hstep1 : frontFace K (p + q) (r + 1) x = frontFace K (p + q) r (K.face ⟨p + q + r + 1, by omega⟩ x) := rfl
    have hstep2 : frontFace K p (q + (r + 1)) ((by omega : p + q + (r + 1) = p + (q + (r + 1))) ▸ x) =
        frontFace K p (q + r) (K.face ⟨p + (q + r) + 1, by omega⟩ ((by omega : p + q + (r + 1) = p + (q + (r + 1))) ▸ x)) := rfl
    rw [hstep1, ih, hstep2]
    congr 1
    rw [face_cast K (a := p + q + r) (b := p + (q + r)) (by omega)]
    congr 1
    exact Fin.ext (by dsimp only; omega)

private lemma backFace_backFace (K : SimplicialSet.{u}) (r q p : Nat)
    (x : K.simplex (r + q + p)) :
    backFace K r q (backFace K (r + q) p x) =
      backFace K r (q + p) ((by omega : r + q + p = r + (q + p)) ▸ x) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    have hstep1 : backFace K (r + q) (p + 1) x = backFace K (r + q) p (K.face ⟨0, by omega⟩ x) := rfl
    have hstep2 : backFace K r (q + (p + 1)) ((by omega : r + q + (p + 1) = r + (q + (p + 1))) ▸ x) =
        backFace K r (q + p) (K.face ⟨0, by omega⟩ ((by omega : r + q + (p + 1) = r + (q + (p + 1))) ▸ x)) := rfl
    rw [hstep1, ih, hstep2]
    congr 1
    rw [face_cast K (a := r + q + p) (b := r + (q + p)) (by omega)]

private lemma backFace_face_last (K : SimplicialSet.{u}) (m p : Nat)
    (y : K.simplex ((m + 1) + p)) :
    K.face ⟨m + 1, by omega⟩ (backFace K (m + 1) p y) =
      backFace K m p ((by omega : m + p = m + p) ▸
        K.face ⟨m + p + 1, by omega⟩ ((by omega : (m + 1) + p = (m + p) + 1) ▸ y)) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    have h1 : backFace K (m + 1) (p + 1) y = backFace K (m + 1) p (K.face ⟨0, by omega⟩ y) := rfl
    rw [h1, ih]
    have h2 : backFace K m (p + 1) (K.face ⟨m + (p + 1) + 1, by omega⟩ ((by omega : (m + 1) + (p + 1) = (m + (p + 1)) + 1) ▸ y)) =
        backFace K m p (K.face ⟨0, by omega⟩ (K.face ⟨m + (p + 1) + 1, by omega⟩ ((by omega : (m + 1) + (p + 1) = (m + (p + 1)) + 1) ▸ y))) := rfl
    rw [h2]
    congr 1
    have hff := K.face_face (n := m + p) ⟨0, by omega⟩ ⟨m + (p + 1) + 1, by omega⟩ (by dsimp only; omega)
      ((by omega : (m + 1) + (p + 1) = (m + (p + 1)) + 1) ▸ y)
    rw [hff]
    have hc := face_cast K (a := (m + 1) + p) (b := m + p + 1) (by omega) ⟨0, by omega⟩ y
    rw [← hc]
    dsimp only
    congr 1

private lemma backFace_frontFace (K : SimplicialSet.{u}) (p q r : Nat)
    (x : K.simplex (p + q + r)) :
    backFace K q p ((by omega : p + q = q + p) ▸ frontFace K (p + q) r x) =
      frontFace K q r (backFace K (q + r) p ((by omega : p + q + r = (q + r) + p) ▸ x)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have h1 : frontFace K (p + q) (r + 1) x = frontFace K (p + q) r (K.face ⟨p + q + r + 1, by omega⟩ x) := rfl
    have h2 : frontFace K q (r + 1) (backFace K (q + (r + 1)) p ((by omega : p + q + (r + 1) = (q + (r + 1)) + p) ▸ x)) =
        frontFace K q r (K.face ⟨q + r + 1, by omega⟩ (backFace K (q + (r + 1)) p ((by omega : p + q + (r + 1) = (q + (r + 1)) + p) ▸ x))) := rfl
    rw [h1, ih, h2]
    congr 1
    have hbl := backFace_face_last K (q + r) p ((by omega : p + q + (r + 1) = (q + r + 1) + p) ▸ x)
    have hgoal : backFace K (q + r) p ((by omega : p + q + r = (q + r) + p) ▸ K.face ⟨p + q + r + 1, by omega⟩ x) =
        K.face ⟨q + r + 1, by omega⟩ (backFace K (q + r + 1) p ((by omega : p + q + (r + 1) = (q + r + 1) + p) ▸ x)) := by
      rw [hbl]
      congr 1
      rw [cast_cast]
      rw [face_cast K (a := p + q + r) (b := (q + r) + p) (by omega)]
      congr 1
      exact Fin.ext (by dsimp only; omega)
    exact hgoal

private lemma face_frontFace_le (K : SimplicialSet.{u}) (p q : Nat)
    (i : Fin (p + 2)) (x : K.simplex ((p + 1) + q)) :
    K.face i (frontFace K (p + 1) q x) =
      frontFace K p q (K.face ⟨i.1, by have := i.2; omega⟩ ((by omega : (p + 1) + q = (p + q) + 1) ▸ x)) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have h1 : frontFace K (p + 1) (q + 1) x = frontFace K (p + 1) q (K.face ⟨(p + 1) + q + 1, by omega⟩ x) := rfl
    have h2 : frontFace K p (q + 1) (K.face ⟨i.1, by have := i.2; omega⟩ ((by omega : (p + 1) + (q + 1) = (p + (q + 1)) + 1) ▸ x)) =
        frontFace K p q (K.face ⟨p + q + 1, by omega⟩ (K.face ⟨i.1, by have := i.2; omega⟩ ((by omega : (p + 1) + (q + 1) = (p + (q + 1)) + 1) ▸ x))) := rfl
    rw [h1, ih, h2]
    congr 1
    have hff := K.face_face (n := p + q) ⟨i.1, by have := i.2; omega⟩ ⟨p + q + 2, by omega⟩ (by dsimp only; have := i.2; omega)
      ((by omega : (p + 1) + (q + 1) = (p + (q + 1)) + 1) ▸ x)
    have hidx : (⟨p + q + 2 - 1, by omega⟩ : Fin (p + q + 2)) = ⟨p + q + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [← hidx, ← hff]
    rw [face_cast K (a := (p + 1) + q) (b := (p + q) + 1) (by omega)]
    congr 2
    exact Fin.ext (by dsimp only; omega)

private lemma frontFace_face_gt (K : SimplicialSet.{u}) (p q : Nat)
    (i : Fin (p + q + 2)) (hi : p < i.1) (x : K.simplex (p + (q + 1))) :
    frontFace K p q (K.face i x) = frontFace K p (q + 1) x := by
  induction q with
  | zero =>
    have hi1 : i = ⟨p + 1, by omega⟩ := Fin.ext (by dsimp only; have := i.2; omega)
    rw [hi1]; rfl
  | succ q ih =>
    by_cases hlast : i.1 = p + (q + 1) + 1
    · have hi1 : i = ⟨p + (q + 1) + 1, by omega⟩ := Fin.ext hlast
      rw [hi1]; rfl
    · have h1 : frontFace K p (q + 1) (K.face i x) =
          frontFace K p q (K.face ⟨p + q + 1, by omega⟩ (K.face i x)) := rfl
      have h2 : frontFace K p (q + 2) x =
          frontFace K p (q + 1) (K.face ⟨p + (q + 1) + 1, by omega⟩ x) := rfl
      rw [h1, h2]
      have hlt : i.1 < p + (q + 1) + 1 := by have := i.2; omega
      have hff := K.face_face (n := p + q) ⟨i.1, by omega⟩ ⟨p + (q + 1) + 1, by omega⟩ (by dsimp only; omega) x
      have hidx : (⟨p + (q + 1) + 1 - 1, by omega⟩ : Fin (p + q + 2)) = ⟨p + q + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hi_eq : (⟨i.1, by omega⟩ : Fin (p + (q + 1) + 2)) = i := Fin.ext rfl
      rw [hidx, hi_eq] at hff
      rw [← hff]
      exact ih ⟨i.1, by omega⟩ hi (K.face ⟨p + (q + 1) + 1, by omega⟩ x)

private lemma backFace_face_lt (K : SimplicialSet.{u}) (q p : Nat)
    (i : Fin (q + p + 2)) (hi : i.1 ≤ p) (x : K.simplex (q + (p + 1))) :
    backFace K q p (K.face i x) = backFace K q (p + 1) x := by
  induction p with
  | zero =>
    have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hi0]; rfl
  | succ p ih =>
    by_cases h0 : i.1 = 0
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
      rw [hi0]; rfl
    · have h1 : backFace K q (p + 1) (K.face i x) =
          backFace K q p (K.face ⟨0, by omega⟩ (K.face i x)) := rfl
      have h2 : backFace K q (p + 2) x =
          backFace K q (p + 1) (K.face ⟨0, by omega⟩ x) := rfl
      rw [h1, h2]
      have hff := K.face_face (n := q + p) ⟨0, by omega⟩ i (by dsimp only; omega) x
      rw [hff]
      exact ih ⟨i.1 - 1, by have := i.2; omega⟩ (by dsimp only; omega) (K.face ⟨0, by omega⟩ x)

private lemma face_backFace_ge (K : SimplicialSet.{u}) (q p : Nat)
    (j : Fin (q + 2)) (x : K.simplex ((q + 1) + p)) :
    K.face j (backFace K (q + 1) p x) =
      backFace K q p (K.face ⟨p + j.1, by have := j.2; omega⟩ ((by omega : (q + 1) + p = (q + p) + 1) ▸ x)) := by
  induction p with
  | zero =>
    simp only [backFace, Nat.zero_add]
  | succ p ih =>
    have h1 : backFace K (q + 1) (p + 1) x = backFace K (q + 1) p (K.face ⟨0, by omega⟩ x) := rfl
    have h2 : backFace K q (p + 1) (K.face ⟨(p + 1) + j.1, by have := j.2; omega⟩ ((by omega : (q + 1) + (p + 1) = (q + (p + 1)) + 1) ▸ x)) =
        backFace K q p (K.face ⟨0, by omega⟩ (K.face ⟨(p + 1) + j.1, by have := j.2; omega⟩ ((by omega : (q + 1) + (p + 1) = (q + (p + 1)) + 1) ▸ x))) := rfl
    rw [h1, ih, h2]
    congr 1
    have hff := K.face_face (n := q + p) ⟨0, by omega⟩ ⟨(p + 1) + j.1, by have := j.2; omega⟩ (by dsimp only; omega)
      ((by omega : (q + 1) + (p + 1) = (q + (p + 1)) + 1) ▸ x)
    rw [hff]
    have hc := face_cast K (a := (q + 1) + p) (b := q + p + 1) (by omega) ⟨0, by omega⟩ x
    rw [← hc]
    congr 1
    exact Fin.ext (by dsimp only; omega)

private lemma frontFace_cast_q (K : SimplicialSet.{u}) (p : Nat) {q1 q2 : Nat} (hq : q1 = q2)
    (x : K.simplex (p + q1)) :
    frontFace K p q1 x = frontFace K p q2 ((congrArg (p + ·) hq) ▸ x) := by
  subst hq; rfl

private lemma backFace_cast_p (K : SimplicialSet.{u}) (q : Nat) {p1 p2 : Nat} (hp : p1 = p2)
    (x : K.simplex (q + p1)) :
    backFace K q p1 x = backFace K q p2 ((congrArg (q + ·) hp) ▸ x) := by
  subst hp; rfl

private lemma backFace_cast_q (K : SimplicialSet.{u}) {q1 q2 : Nat} (hq : q1 = q2) (p : Nat)
    (x : K.simplex (q1 + p)) :
    (hq ▸ backFace K q1 p x) = backFace K q2 p ((congrArg (· + p) hq) ▸ x) := by
  subst hq; rfl

private lemma frontEdge_face_gt (K : SimplicialSet.{u}) (n : Nat)
    (i : Fin (n + 3)) (hi : 1 < i.1) (x : K.simplex (n + 2)) :
    frontEdge K n (K.face i x) = frontEdge K (n + 1) x := by
  unfold frontEdge
  rw [face_cast K (a := n + 1) (b := 1 + n) (by omega) i x]
  exact frontFace_face_gt K 1 n ⟨i.1, by have := i.2; omega⟩ hi ((by omega : n + 2 = 1 + (n + 1)) ▸ x)

private lemma frontEdge_eq_face2_front2 (K : SimplicialSet.{u}) (n : Nat)
    (x : K.simplex (n + 2)) :
    frontEdge K (n + 1) x =
      K.face ⟨2, by omega⟩ (frontFace K 2 n ((by omega : n + 2 = 2 + n) ▸ x)) := by
  unfold frontEdge
  have h := frontFace_frontFace K 1 1 n ((by omega : n + 2 = 1 + 1 + n) ▸ x)
  have h1 : frontFace K 1 1 (frontFace K 2 n ((by omega : n + 2 = 2 + n) ▸ x)) =
      K.face ⟨2, by omega⟩ (frontFace K 2 n ((by omega : n + 2 = 2 + n) ▸ x)) := rfl
  rw [← h1, h, cast_cast]
  exact (frontFace_cast_q K 1 (q1 := n + 1) (q2 := 1 + n) (by omega)
    ((by omega : n + 2 = 1 + (n + 1)) ▸ x)).trans (by rw [cast_cast])

private lemma frontEdge_face_le1 (K : SimplicialSet.{u}) (n : Nat)
    (i : Fin 3) (x : K.simplex (n + 2)) :
    frontEdge K n (K.face ⟨i.1, by have := i.2; omega⟩ x) =
      K.face i (frontFace K 2 n ((by omega : n + 2 = 2 + n) ▸ x)) := by
  unfold frontEdge
  rw [face_frontFace_le K 1 n i ((by omega : n + 2 = 2 + n) ▸ x)]
  congr 1
  rw [cast_cast]
  rw [face_cast K (a := n + 1) (b := 1 + n) (by omega)]

private lemma awComponent_coassoc (K : SimplicialSet.{u}) (p q r : Nat)
    (u : Lin (K.simplex (p + q + r))) :
    LinEq
      (Lin.lift (fun pr =>
        Lin.tprod (awComponent K p q (Lin.single pr.1)) (Lin.single pr.2))
        (awComponent K (p + q) r u))
      (Lin.lift (fun pr =>
        Lin.map (fun t => ((t.1, t.2.1), t.2.2))
          (Lin.tprod (Lin.single pr.1) (awComponent K q r (Lin.single pr.2))))
        (awComponent K p (q + r) ((by omega : p + q + r = p + (q + r)) ▸ u))) := by
  intro f
  unfold awComponent
  rw [eval_lift, eval_lift, eval_lift, eval_lift]
  have hcast_u : ∀ (m1 m2 : Nat) (hm : m1 = m2) (v : Lin (K.simplex m1))
      (g1 : K.simplex m1 → Int) (g2 : K.simplex m2 → Int),
      (∀ x, g1 x = g2 (hm ▸ x)) →
      Lin.eval g1 v = Lin.eval g2 (hm ▸ v) := by
    intro m1 m2 hm; subst hm; intro v g1 g2 hg
    have : g1 = g2 := funext hg
    rw [this]
  apply hcast_u (p + q + r) (p + (q + r)) (by omega) u
  intro x
  simp only [eval_single, eval_tprod, eval_lift, eval_map]
  congr 1
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · exact frontFace_frontFace K p q r x
  · rw [backFace_frontFace K p q r x, cast_cast]
  · have h := backFace_backFace K r q p ((by omega : p + q + r = r + q + p) ▸ x)
    have hlhs : backFace K r (p + q) ((by omega : p + q + r = r + (p + q)) ▸ x) =
        backFace K r (q + p) ((by omega : r + q + p = r + (q + p)) ▸ ((by omega : p + q + r = r + q + p) ▸ x)) := by
      rw [backFace_cast_p K r (p1 := p + q) (p2 := q + p) (by omega), cast_cast, cast_cast]
    have hq := backFace_cast_q K (q1 := q + r) (q2 := r + q) (by omega) p
      ((by omega : p + (q + r) = (q + r) + p) ▸ ((by omega : p + q + r = p + (q + r)) ▸ x))
    rw [hlhs, ← h, hq, cast_cast, cast_cast]

private lemma awComponent_diff (K : SimplicialSet.{u}) (p q : Nat)
    (u : Lin (K.simplex (p + q + 1))) :
    LinEq
      (awComponent K p q (simplicialDiff K (p + q) u))
      (Lin.add
        (Lin.lift (fun pr => Lin.tprod (boundaryBasis K p pr.1) (Lin.single pr.2))
          (awComponent K (p + 1) q ((by omega : p + q + 1 = (p + 1) + q) ▸ u)))
        (Lin.smul (signInt p)
          (Lin.lift (fun pr => Lin.tprod (Lin.single pr.1) (boundaryBasis K q pr.2))
            (awComponent K p (q + 1) u)))) := by
  intro f
  unfold awComponent simplicialDiff
  rw [eval_add, eval_smul, eval_lift, eval_lift, eval_lift, eval_lift, eval_lift, eval_lift]
  have hcast_eval : ∀ (m1 m2 : Nat) (hm : m1 = m2) (v : Lin (K.simplex m1)) (g : K.simplex m2 → Int),
      Lin.eval g (hm ▸ v) = Lin.eval (fun x => g (hm ▸ x)) v := by
    intro m1 m2 hm; subst hm; intro v g; rfl
  rw [hcast_eval (p + q + 1) ((p + 1) + q) (by omega) u]
  rw [← eval_fn_mul, ← eval_fn_add]
  congr 1
  funext x
  simp only [eval_single, eval_tprod, eval_boundaryBasis]
  rw [← intSumFin_mul_left]
  -- Split LHS sum over Fin (p + q + 2) into (p + 1) + (q + 1)
  have hconv : ∀ (a b : Nat) (hab : a = b) (g : Fin a → Int),
      intSumFin a g = intSumFin b (fun i => g ⟨i.1, by have := i.2; omega⟩) := by
    intro a b hab; subst hab; intro g; rfl
  rw [hconv (p + q + 2) ((p + 1) + (q + 1)) (by omega)]
  rw [intSumFin_split (p + 1) (q + 1)]
  -- Split RHS first sum at i = p + 1 and second sum at j = 0
  have hrhs1 :
      intSumFin (p + 2) (fun i =>
        signInt i.1 * f (K.face i (frontFace K (p + 1) q ((by omega : p + q + 1 = (p + 1) + q) ▸ x)),
          backFace K q (p + 1) ((by omega : (p + 1) + q = q + (p + 1)) ▸ ((by omega : p + q + 1 = (p + 1) + q) ▸ x)))) =
      intSumFin (p + 1) (fun i =>
        signInt i.1 * f (K.face ⟨i.1, by have := i.2; omega⟩ (frontFace K (p + 1) q ((by omega : p + q + 1 = (p + 1) + q) ▸ x)),
          backFace K q (p + 1) ((by omega : (p + 1) + q = q + (p + 1)) ▸ ((by omega : p + q + 1 = (p + 1) + q) ▸ x)))) +
      signInt (p + 1) * f (K.face ⟨p + 1, by omega⟩ (frontFace K (p + 1) q ((by omega : p + q + 1 = (p + 1) + q) ▸ x)),
        backFace K q (p + 1) ((by omega : (p + 1) + q = q + (p + 1)) ▸ ((by omega : p + q + 1 = (p + 1) + q) ▸ x))) := rfl
  rw [hrhs1]
  rw [intSumFin_succ_first (m := q + 1) (fun j =>
    signInt p * (signInt j.1 * f (frontFace K p (q + 1) x,
      K.face j (backFace K (q + 1) p ((by omega : p + (q + 1) = (q + 1) + p) ▸ x)))))]
  -- First sums match
  have hmatch1 :
      intSumFin (p + 1) (fun i =>
        signInt i.1 * f (frontFace K p q (K.face ⟨i.1, by have := i.2; omega⟩ x),
          backFace K q p ((by omega : p + q = q + p) ▸ K.face ⟨i.1, by have := i.2; omega⟩ x))) =
      intSumFin (p + 1) (fun i =>
        signInt i.1 * f (K.face ⟨i.1, by have := i.2; omega⟩ (frontFace K (p + 1) q ((by omega : p + q + 1 = (p + 1) + q) ▸ x)),
          backFace K q (p + 1) ((by omega : (p + 1) + q = q + (p + 1)) ▸ ((by omega : p + q + 1 = (p + 1) + q) ▸ x)))) := by
    apply intSumFin_congr
    intro i
    congr 2
    refine Prod.ext ?_ ?_
    · rw [face_frontFace_le, cast_cast]
    · rw [face_cast K (a := p + q) (b := q + p) (by omega)]
      rw [backFace_face_lt K q p ⟨i.1, by have := i.2; omega⟩ (by dsimp only; have := i.2; omega)]
      rw [cast_cast]
  -- Second sums match
  have hmatch2 :
      intSumFin (q + 1) (fun j =>
        signInt (p + 1 + j.1) * f (frontFace K p q (K.face ⟨p + 1 + j.1, by have := j.2; omega⟩ x),
          backFace K q p ((by omega : p + q = q + p) ▸ K.face ⟨p + 1 + j.1, by have := j.2; omega⟩ x))) =
      intSumFin (q + 1) (fun j =>
        signInt p * (signInt (j.1 + 1) * f (frontFace K p (q + 1) x,
          K.face ⟨j.1 + 1, by have := j.2; omega⟩ (backFace K (q + 1) p ((by omega : p + (q + 1) = (q + 1) + p) ▸ x))))) := by
    apply intSumFin_congr
    intro j
    have hsign : signInt (p + 1 + j.1) = signInt p * signInt (j.1 + 1) := by
      rw [← signInt_add]; congr 1; omega
    rw [hsign, Int.mul_assoc]
    congr 1
    congr 1
    congr 1
    refine Prod.ext ?_ ?_
    · exact frontFace_face_gt K p q ⟨p + 1 + j.1, by have := j.2; omega⟩ (by dsimp only; omega) x
    · dsimp only
      rw [face_backFace_ge, cast_cast]
      rw [face_cast K (a := p + q) (b := q + p) (by omega)]
      congr 1
      congr 1
      exact Fin.ext (by dsimp only; omega)
  -- Extra boundary terms cancel
  have hcancel :
      signInt (p + 1) * f (K.face ⟨p + 1, by omega⟩ (frontFace K (p + 1) q ((by omega : p + q + 1 = (p + 1) + q) ▸ x)),
        backFace K q (p + 1) ((by omega : (p + 1) + q = q + (p + 1)) ▸ ((by omega : p + q + 1 = (p + 1) + q) ▸ x))) +
      signInt p * (signInt 0 * f (frontFace K p (q + 1) x,
        K.face ⟨0, by omega⟩ (backFace K (q + 1) p ((by omega : p + (q + 1) = (q + 1) + p) ▸ x)))) = 0 := by
    have hpair_eq :
        (K.face ⟨p + 1, by omega⟩ (frontFace K (p + 1) q ((by omega : p + q + 1 = (p + 1) + q) ▸ x)),
          backFace K q (p + 1) ((by omega : (p + 1) + q = q + (p + 1)) ▸ ((by omega : p + q + 1 = (p + 1) + q) ▸ x))) =
        (frontFace K p (q + 1) x,
          K.face ⟨0, by omega⟩ (backFace K (q + 1) p ((by omega : p + (q + 1) = (q + 1) + p) ▸ x))) := by
      refine Prod.ext ?_ ?_
      · rw [face_frontFace_le, cast_cast]
        exact frontFace_face_gt K p q ⟨p + 1, by omega⟩ (by dsimp only; omega) x
      · rw [face_backFace_ge, cast_cast, cast_cast]
        exact (backFace_face_lt K q p ⟨p, by omega⟩ (by dsimp only; omega) _).symm
    rw [hpair_eq, signInt_succ, signInt_0, Int.one_mul, Int.neg_mul]
    omega
  rw [hmatch1, hmatch2]
  dsimp only at hcancel ⊢
  omega

/-! ### Maurer-Cartan Equivalence (`d_tau^2 = 0 <-> IsMaurerCartan`) -/

private lemma twistedDiff_sq_basis (K : SimplicialSet.{u}) (G : Grp.{v})
    (tau : K.simplex 1 → Lin G.Carrier) (n : Nat)
    (x : K.simplex (n + 2)) (g : G.Carrier) :
    LinEq
      (twistedDiff K G tau n (twistedDiffBasis K G tau (n + 1) (x, g)))
      (Lin.tprod
        (Lin.single (K.face ⟨0, by omega⟩ (K.face ⟨0, by omega⟩ x)))
        (grpRingMul G (Lin.single g)
          (Lin.add
            (Lin.lift tau (boundaryBasis K 1 (frontFace K 2 n ((by omega : n + 2 = 2 + n) ▸ x))))
            (twistCup K G tau (frontFace K 2 n ((by omega : n + 2 = 2 + n) ▸ x)))))) := by
  intro f
  unfold twistedDiff
  rw [eval_lift]
  have hstep :
      Lin.eval (fun y => Lin.eval f (twistedDiffBasis K G tau n y))
        (twistedDiffBasis K G tau (n + 1) (x, g)) =
      Lin.eval (fun y => Lin.eval f (twistedDiffBasis K G tau n y))
        (Lin.tprod (boundaryBasis K (n + 1) x) (Lin.single g)) +
      Lin.eval (fun y => Lin.eval f (twistedDiffBasis K G tau n y))
        (Lin.tprod (Lin.single (K.face ⟨0, by omega⟩ x))
          (grpRingMul G (Lin.single g) (tau (frontEdge K (n + 1) x)))) := by
    unfold twistedDiffBasis
    rw [eval_add]
  rw [hstep]
  -- Evaluate Term 1 + Term 2
  have hT12 :
      Lin.eval (fun y => Lin.eval f (twistedDiffBasis K G tau n y))
        (Lin.tprod (boundaryBasis K (n + 1) x) (Lin.single g)) =
      intSumFin (n + 3) (fun i =>
        signInt i.1 * Lin.eval (fun h => f (K.face ⟨0, by omega⟩ (K.face i x), G.mul g h))
          (tau (frontEdge K n (K.face i x)))) := by
    rw [eval_tprod]
    simp only [eval_single, twistedDiffBasis, eval_add, eval_tprod, eval_grpRingMul]
    rw [eval_boundaryBasis]
    have hsplit :
        intSumFin (n + 3) (fun i =>
          signInt i.1 * (Lin.eval (fun y => f (y, g)) (boundaryBasis K n (K.face i x)) +
            Lin.eval (fun h => f (K.face ⟨0, by omega⟩ (K.face i x), G.mul g h))
              (tau (frontEdge K n (K.face i x))))) =
        intSumFin (n + 3) (fun i => signInt i.1 * Lin.eval (fun y => f (y, g)) (boundaryBasis K n (K.face i x))) +
        intSumFin (n + 3) (fun i => signInt i.1 * Lin.eval (fun h => f (K.face ⟨0, by omega⟩ (K.face i x), G.mul g h))
          (tau (frontEdge K n (K.face i x)))) := by
      rw [← intSumFin_add]
      apply intSumFin_congr
      intro i; rw [Int.mul_add]
    rw [hsplit]
    have hd2 : intSumFin (n + 3) (fun i => signInt i.1 * Lin.eval (fun y => f (y, g)) (boundaryBasis K n (K.face i x))) = 0 := by
      have h := simplicialDiff_sq_zero K n (Lin.single x) (fun y => f (y, g))
      unfold simplicialDiff at h
      rw [eval_lift, eval_lift, eval_single, eval_zero, eval_boundaryBasis] at h
      exact h
    rw [hd2, Int.zero_add]
  -- Evaluate Term 3 + Term 4
  have hT34 :
      Lin.eval (fun y => Lin.eval f (twistedDiffBasis K G tau n y))
        (Lin.tprod (Lin.single (K.face ⟨0, by omega⟩ x))
          (grpRingMul G (Lin.single g) (tau (frontEdge K (n + 1) x)))) =
      intSumFin (n + 2) (fun j =>
        signInt j.1 * Lin.eval (fun h => f (K.face j (K.face ⟨0, by omega⟩ x), G.mul g h))
          (tau (frontEdge K (n + 1) x))) +
      Lin.eval (fun h => f (K.face ⟨0, by omega⟩ (K.face ⟨0, by omega⟩ x), G.mul g h))
        (grpRingMul G (tau (frontEdge K (n + 1) x)) (tau (frontEdge K n (K.face ⟨0, by omega⟩ x)))) := by
    rw [eval_tprod, eval_single, eval_grpRingMul, eval_single]
    have heq : (fun h => Lin.eval f (twistedDiffBasis K G tau n (K.face ⟨0, by omega⟩ x, G.mul g h))) =
        (fun h => Lin.eval (fun y => f (y, G.mul g h)) (boundaryBasis K n (K.face ⟨0, by omega⟩ x)) +
          Lin.eval (fun k => f (K.face ⟨0, by omega⟩ (K.face ⟨0, by omega⟩ x), G.mul (G.mul g h) k))
            (tau (frontEdge K n (K.face ⟨0, by omega⟩ x)))) := by
      funext h
      unfold twistedDiffBasis
      simp only [eval_add, eval_tprod, eval_single, eval_grpRingMul]
    rw [heq, eval_fn_add]
    congr 1
    · have hswap : ∀ (m : Nat) (F : Fin m → G.Carrier → Int) (v : Lin G.Carrier),
          Lin.eval (fun h => intSumFin m (fun j => F j h)) v =
          intSumFin m (fun j => Lin.eval (fun h => F j h) v) := by
        intro m F v
        induction m with
        | zero => simp only [intSumFin]; exact eval_fn_zero v
        | succ m ihm => simp only [intSumFin]; rw [eval_fn_add, ihm]
      have heq1 : (fun h => Lin.eval (fun y => f (y, G.mul g h)) (boundaryBasis K n (K.face ⟨0, by omega⟩ x))) =
          (fun h => intSumFin (n + 2) (fun j => signInt j.1 * f (K.face j (K.face ⟨0, by omega⟩ x), G.mul g h))) := by
        funext h; exact eval_boundaryBasis K n _ _
      rw [heq1, hswap]
      apply intSumFin_congr
      intro j
      exact eval_fn_mul (signInt j.1) _ _
    · rw [eval_grpRingMul]
      congr 1; funext h; congr 1; funext k
      rw [G.mul_assoc]
  rw [hT12, hT34]
  -- Split i = 0, 1 vs i ≥ 2 and j = 0 vs j ≥ 1
  rw [intSumFin_succ_first (m := n + 2), intSumFin_succ_first (m := n + 1)]
  rw [intSumFin_succ_first (m := n + 1) (fun j =>
    signInt j.1 * Lin.eval (fun h => f (K.face j (K.face ⟨0, by omega⟩ x), G.mul g h))
      (tau (frontEdge K (n + 1) x)))]
  have htail :
      intSumFin (n + 1) (fun k =>
        signInt (k.1 + 1 + 1) * Lin.eval (fun h => f (K.face ⟨0, by omega⟩ (K.face ⟨k.1 + 1 + 1, by omega⟩ x), G.mul g h))
          (tau (frontEdge K n (K.face ⟨k.1 + 1 + 1, by omega⟩ x)))) +
      intSumFin (n + 1) (fun k =>
        signInt (k.1 + 1) * Lin.eval (fun h => f (K.face ⟨k.1 + 1, by omega⟩ (K.face ⟨0, by omega⟩ x), G.mul g h))
          (tau (frontEdge K (n + 1) x))) = 0 := by
    rw [← intSumFin_add]
    have h0 : intSumFin (n + 1) (fun k =>
        signInt (k.1 + 1 + 1) * Lin.eval (fun h => f (K.face ⟨0, by omega⟩ (K.face ⟨k.1 + 1 + 1, by omega⟩ x), G.mul g h))
          (tau (frontEdge K n (K.face ⟨k.1 + 1 + 1, by omega⟩ x))) +
        signInt (k.1 + 1) * Lin.eval (fun h => f (K.face ⟨k.1 + 1, by omega⟩ (K.face ⟨0, by omega⟩ x), G.mul g h))
          (tau (frontEdge K (n + 1) x))) = intSumFin (n + 1) (fun _ => 0) := by
      apply intSumFin_congr
      intro k
      have hff := K.face_face ⟨0, by omega⟩ ⟨k.1 + 1 + 1, by omega⟩ (by dsimp only; omega) x
      have hidx : (⟨k.1 + 1 + 1 - 1, by omega⟩ : Fin (n + 2)) = ⟨k.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hfe := frontEdge_face_gt K n ⟨k.1 + 1 + 1, by omega⟩ (by dsimp only; omega) x
      rw [hff, hidx, hfe, signInt_succ (k.1 + 1), Int.neg_mul]
      dsimp only
      omega
    rw [h0, intSumFin_zero]
  -- Simplify RHS
  have hrhs_eval : Lin.eval f (Lin.tprod (Lin.single (K.face ⟨0, by omega⟩ (K.face ⟨0, by omega⟩ x)))
      (grpRingMul G (Lin.single g)
        (Lin.add (Lin.lift tau (boundaryBasis K 1 (frontFace K 2 n ((by omega : n + 2 = 2 + n) ▸ x))))
          (twistCup K G tau (frontFace K 2 n ((by omega : n + 2 = 2 + n) ▸ x)))))) =
      Lin.eval (fun h => f (K.face ⟨0, by omega⟩ (K.face ⟨0, by omega⟩ x), G.mul g h))
        (Lin.add (Lin.lift tau (boundaryBasis K 1 (frontFace K 2 n ((by omega : n + 2 = 2 + n) ▸ x))))
          (twistCup K G tau (frontFace K 2 n ((by omega : n + 2 = 2 + n) ▸ x)))) := by
    rw [eval_tprod, eval_single, eval_grpRingMul, eval_single]
  rw [hrhs_eval, eval_add, eval_lift, eval_boundaryBasis]
  unfold twistCup
  simp only [intSumFin]
  rw [signInt_0, signInt_1, signInt_2]
  rw [← frontEdge_eq_face2_front2 K n x,
      ← frontEdge_face_le1 K n ⟨0, by omega⟩ x,
      ← frontEdge_face_le1 K n ⟨1, by omega⟩ x]
  have hd01 : K.face ⟨0, by omega⟩ (K.face ⟨1, by omega⟩ x) = K.face ⟨0, by omega⟩ (K.face ⟨0, by omega⟩ x) :=
    K.face_face ⟨0, by omega⟩ ⟨1, by omega⟩ (by dsimp only; omega) x
  dsimp only at htail ⊢
  have h01 : (⟨0 + 1, by omega⟩ : Fin (n + 3)) = ⟨1, by omega⟩ := rfl
  rw [h01, hd01]
  have htail' :
      ((intSumFin n fun i =>
          signInt (i.1 + 1 + 1) *
            Lin.eval (fun h => f (K.face ⟨0, by omega⟩ (K.face ⟨i.1 + 1 + 1, by omega⟩ x), G.mul g h))
              (tau (frontEdge K n (K.face ⟨i.1 + 1 + 1, by omega⟩ x)))) +
        signInt (n + 1 + 1) *
          Lin.eval (fun h => f (K.face ⟨0, by omega⟩ (K.face ⟨n + 1 + 1, by omega⟩ x), G.mul g h))
            (tau (frontEdge K n (K.face ⟨n + 1 + 1, by omega⟩ x)))) +
      ((intSumFin n fun i =>
          signInt (i.1 + 1) *
            Lin.eval (fun h => f (K.face ⟨i.1 + 1, by omega⟩ (K.face ⟨0, by omega⟩ x), G.mul g h))
              (tau (frontEdge K (n + 1) x))) +
        signInt (n + 1) *
          Lin.eval (fun h => f (K.face ⟨n + 1, by omega⟩ (K.face ⟨0, by omega⟩ x), G.mul g h))
            (tau (frontEdge K (n + 1) x))) = 0 := htail
  omega

private lemma twistedDiff_sq_iff_mc (K : ReducedSimplicialSet.{u}) (G : Grp.{v})
    (tau : K.simplex 1 → Lin G.Carrier) :
    (∀ (n : Nat) (u : Lin (K.simplex (n + 2) × G.Carrier)),
      LinEq (twistedDiff K.toSimplicialSet G tau n
        (twistedDiff K.toSimplicialSet G tau (n + 1) u)) Lin.zero) ↔
    IsMaurerCartan K.toSimplicialSet G tau := by
  constructor
  · intro hsq sigma f
    have h0 := hsq 0 (Lin.single (sigma, G.one)) (fun p => f p.2)
    have hbas := twistedDiff_sq_basis K.toSimplicialSet G tau 0 sigma G.one (fun p => f p.2)
    have hcomp : Lin.eval (fun p => f p.2)
        (twistedDiff K.toSimplicialSet G tau 0 (twistedDiff K.toSimplicialSet G tau 1 (Lin.single (sigma, G.one)))) =
        Lin.eval (fun p => f p.2)
        (twistedDiff K.toSimplicialSet G tau 0 (twistedDiffBasis K.toSimplicialSet G tau 1 (sigma, G.one))) := by
      unfold twistedDiff
      rw [eval_lift, eval_lift, eval_single, eval_lift]
    rw [hcomp, hbas] at h0
    rw [eval_tprod, eval_single, eval_grpRingMul, eval_single, eval_zero] at h0
    have h1 : (fun h => f (G.mul G.one h)) = f := by funext h; rw [G.one_mul]
    rw [h1] at h0
    rw [eval_zero]
    exact h0
  · intro hmc n u f
    rw [eval_zero]
    unfold twistedDiff
    rw [eval_lift, eval_lift]
    have hpt : ∀ p : K.simplex (n + 2) × G.Carrier,
        Lin.eval (fun y => Lin.eval f (twistedDiffBasis K.toSimplicialSet G tau n y))
          (twistedDiffBasis K.toSimplicialSet G tau (n + 1) p) = 0 := by
      intro p
      have hbas := twistedDiff_sq_basis K.toSimplicialSet G tau n p.1 p.2 f
      unfold twistedDiff at hbas
      rw [eval_lift] at hbas
      rw [hbas, eval_tprod, eval_single, eval_grpRingMul, eval_single]
      have h0 := hmc (frontFace K.toSimplicialSet 2 n ((by omega : n + 2 = 2 + n) ▸ p.1))
        (fun h => f (K.face ⟨0, by omega⟩ (K.face ⟨0, by omega⟩ p.1), G.mul p.2 h))
      rw [eval_zero] at h0
      exact h0
    have hfun : (fun p => Lin.eval (fun y => Lin.eval f (twistedDiffBasis K.toSimplicialSet G tau n y))
        (twistedDiffBasis K.toSimplicialSet G tau (n + 1) p)) = (fun _ => 0) := funext hpt
    rw [hfun]
    exact eval_fn_zero u

private lemma canonicalTwist_mc_iff (K : ReducedSimplicialSet.{u}) (G : Grp.{v})
    (gamma : K.simplex 1 → G.Carrier) :
    IsMaurerCartan K.toSimplicialSet G (canonicalTwist K.toSimplicialSet G gamma) ↔
    (∀ sigma : K.simplex 2,
      G.mul (gamma (K.face ⟨2, by omega⟩ sigma)) (gamma (K.face ⟨0, by omega⟩ sigma)) =
        gamma (K.face ⟨1, by omega⟩ sigma)) := by
  have heq_mc : ∀ (sigma : K.simplex 2) (f : G.Carrier → Int),
      Lin.eval f (Lin.add
        (Lin.lift (canonicalTwist K.toSimplicialSet G gamma) (boundaryBasis K.toSimplicialSet 1 sigma))
        (twistCup K.toSimplicialSet G (canonicalTwist K.toSimplicialSet G gamma) sigma)) =
      f (G.mul (gamma (K.face ⟨2, by omega⟩ sigma)) (gamma (K.face ⟨0, by omega⟩ sigma))) -
      f (gamma (K.face ⟨1, by omega⟩ sigma)) := by
    intro sigma f
    rw [eval_add, eval_lift, eval_boundaryBasis]
    unfold twistCup canonicalTwist
    simp only [intSumFin, eval_sub, eval_single, eval_grpRingMul]
    rw [signInt_0, signInt_1, signInt_2, G.one_mul, G.mul_one, G.one_mul]
    omega
  constructor
  · intro hmc sigma
    by_contra hne
    let f : G.Carrier → Int := fun g =>
      @ite Int (g = gamma (K.face ⟨1, by omega⟩ sigma)) (Classical.propDecidable _) 1 0
    have h0 := hmc sigma f
    rw [heq_mc, eval_zero] at h0
    simp only [f, if_neg hne, if_pos rfl] at h0
    omega
  · intro hcoc sigma f
    rw [heq_mc, hcoc sigma, eval_zero]
    omega

private theorem pillar1 : AlexanderWhitneyAndMaurerCartanTheorem.{u, v} :=
  ⟨simplicialDiff_sq_zero,
   awComponent_coassoc,
   awComponent_diff,
   twistedDiff_sq_iff_mc,
   canonicalTwist_mc_iff⟩


/-! ## Section 3: Universal Cover `K x_gamma G`, Canonical `pi_1(K)`, and Chain Isomorphism (Pillar 2) -/

private lemma frontEdge_degen_0 (K : ReducedSimplicialSet.{u}) :
    ∀ (n : Nat) (x : K.simplex n),
      frontEdge K.toSimplicialSet n (K.degen ⟨0, by omega⟩ x) =
        K.degen ⟨0, by omega⟩ K.pt := by
  intro n
  induction n with
  | zero =>
    intro x
    unfold frontEdge frontFace
    rw [K.reduced x]
  | succ n ih =>
    intro x
    unfold frontEdge
    have hstep : frontFace K.toSimplicialSet 1 (n + 1)
        ((by omega : n + 1 + 1 = 1 + (n + 1)) ▸ K.degen ⟨0, by omega⟩ x) =
        frontFace K.toSimplicialSet 1 n
          (K.face ⟨1 + n + 1, by omega⟩ ((by omega : n + 1 + 1 = 1 + (n + 1)) ▸ K.degen ⟨0, by omega⟩ x)) := rfl
    rw [hstep]
    have hfc := face_cast_symm K.toSimplicialSet (a := n + 1) (b := 1 + n) (by omega)
      ⟨1 + n + 1, by omega⟩ (K.degen ⟨0, by omega⟩ x)
    rw [hfc]
    have hdg := K.face_degen_gt ⟨1 + n + 1, by omega⟩ ⟨0, by omega⟩ (by dsimp only; omega) x
    rw [hdg]
    exact ih (K.face ⟨1 + n + 1 - 1, by omega⟩ x)

private lemma frontEdge_degen_gt (K : SimplicialSet.{u}) :
    ∀ (n : Nat) (j : Fin (n + 2)), 0 < j.1 →
      ∀ (x : K.simplex (n + 1)),
        frontEdge K (n + 1) (K.degen j x) = frontEdge K n x := by
  intro n
  induction n with
  | zero =>
    intro j hj x
    have hj1 : j = ⟨1, by omega⟩ := Fin.ext (by have := j.2; dsimp only; omega)
    rw [hj1]
    unfold frontEdge frontFace
    exact K.face_degen_succ ⟨1, by omega⟩ x
  | succ n ih =>
    intro j hj x
    unfold frontEdge
    have hstep : frontFace K 1 (n + 2) ((by omega : n + 2 + 1 = 1 + (n + 2)) ▸ K.degen j x) =
        frontFace K 1 (n + 1) (K.face ⟨1 + (n + 1) + 1, by omega⟩ ((by omega : n + 2 + 1 = 1 + (n + 2)) ▸ K.degen j x)) := rfl
    rw [hstep]
    have hfc := face_cast_symm K (a := n + 2) (b := 1 + (n + 1)) (by omega)
      ⟨1 + (n + 1) + 1, by omega⟩ (K.degen j x)
    rw [hfc]
    by_cases hlast : j.1 = n + 2
    · have hj_eq : j = ⟨n + 2, by omega⟩ := Fin.ext hlast
      rw [hj_eq]
      have hidx : (⟨1 + (n + 1) + 1, by omega⟩ : Fin (n + 4)) = ⟨(⟨n + 2, by omega⟩ : Fin (n + 3)).1 + 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hidx, K.face_degen_succ]
    · have hgt : j.1 + 1 < 1 + (n + 1) + 1 := by have := j.2; omega
      have hdg := K.face_degen_gt ⟨1 + (n + 1) + 1, by omega⟩ j (by dsimp only; omega) x
      rw [hdg]
      have h1 := ih ⟨j.1, by have := j.2; omega⟩ hj (K.face ⟨1 + (n + 1) + 1 - 1, by omega⟩ x)
      unfold frontEdge at h1
      rw [h1]
      have h2 : frontFace K 1 (n + 1) ((by omega : n + 1 + 1 = 1 + (n + 1)) ▸ x) =
          frontFace K 1 n (K.face ⟨1 + n + 1, by omega⟩ ((by omega : n + 1 + 1 = 1 + (n + 1)) ▸ x)) := rfl
      rw [h2]
      congr 1
      rw [face_cast K (a := n + 1) (b := 1 + n) (by omega)]
      congr 1

private lemma cover_simplicialIdentities (K : ReducedSimplicialSet.{u}) (G : Grp.{v})
    (gamma : K.simplex 1 → G.Carrier) (hgam : IsTwistingFn K G gamma) :
    IsSimplicialIdentities (fun n => K.simplex n × G.Carrier)
      (coverFace K.toSimplicialSet G gamma) (coverDegen K.toSimplicialSet G) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- face_face
    intro n i j hij p
    unfold coverFace
    by_cases hi0 : i.1 = 0
    · have hj0 : j.1 ≠ 0 := by omega
      by_cases hj1 : j.1 = 1
      · have hjm1 : j.1 - 1 = 0 := by omega
        simp only [hi0, hj0, hjm1, ↓reduceIte]
        refine Prod.ext ?_ ?_
        · rw [K.face_face i j hij p.1]
          have hfa : (⟨j.1 - 1, by have := j.2; omega⟩ : Fin (n + 2)) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hfb : (⟨i.1, by have := i.2; omega⟩ : Fin (n + 3)) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hfa, hfb]
        · dsimp only
          rw [G.mul_assoc]
          congr 1
          have hj_eq : j = ⟨1, by omega⟩ := Fin.ext hj1
          rw [hj_eq]
          rw [frontEdge_face_le1 K.toSimplicialSet n ⟨1, by omega⟩ p.1,
              frontEdge_eq_face2_front2 K.toSimplicialSet n p.1,
              frontEdge_face_le1 K.toSimplicialSet n ⟨0, by omega⟩ p.1]
          exact (hgam.2 (frontFace K.toSimplicialSet 2 n ((by omega : n + 2 = 2 + n) ▸ p.1))).symm
      · have hjm1 : j.1 - 1 ≠ 0 := by omega
        simp only [hi0, hj0, hjm1, ↓reduceIte]
        refine Prod.ext ?_ ?_
        · rw [K.face_face i j hij p.1]
          have hfb : (⟨i.1, by have := i.2; omega⟩ : Fin (n + 3)) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hfb]
        · dsimp only
          congr 2
          exact frontEdge_face_gt K.toSimplicialSet n j (by omega) p.1
    · have hj0 : j.1 ≠ 0 := by omega
      have hjm1 : j.1 - 1 ≠ 0 := by omega
      simp only [hi0, hj0, hjm1, ↓reduceIte]
      exact Prod.ext (K.face_face i j hij p.1) rfl
  · -- degen_degen
    intro n i j hij p
    unfold coverDegen
    exact Prod.ext (K.degen_degen i j hij p.1) rfl
  · -- face_degen_lt
    intro n i j hij p
    unfold coverFace coverDegen
    by_cases hi0 : i.1 = 0
    · simp only [hi0, ↓reduceIte]
      refine Prod.ext ?_ ?_
      · rw [K.face_degen_lt i j hij p.1]
        have hfb : (⟨i.1, by have := i.2; omega⟩ : Fin (n + 2)) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hfb]
      · dsimp only
        congr 2
        exact frontEdge_degen_gt K.toSimplicialSet n j (by omega) p.1
    · simp only [hi0, ↓reduceIte]
      exact Prod.ext (K.face_degen_lt i j hij p.1) rfl
  · -- face_degen_eq
    intro n j p
    unfold coverFace coverDegen
    by_cases hj0 : j.1 = 0
    · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hj_eq]
      simp only [↓reduceIte]
      refine Prod.ext (K.face_degen_eq ⟨0, by omega⟩ p.1) ?_
      rw [frontEdge_degen_0 K n p.1, hgam.1, G.mul_one]
    · simp only [hj0, ↓reduceIte]
      exact Prod.ext (K.face_degen_eq j p.1) rfl
  · -- face_degen_succ
    intro n j p
    unfold coverFace coverDegen
    have hne : (⟨j.1 + 1, by have := j.2; omega⟩ : Fin (n + 2)).1 ≠ 0 := by dsimp only; omega
    simp only [hne, ↓reduceIte]
    exact Prod.ext (K.face_degen_succ j p.1) rfl
  · -- face_degen_gt
    intro n i j hij p
    unfold coverFace coverDegen
    have hi0 : i.1 ≠ 0 := by omega
    have him1 : (⟨i.1 - 1, by have := i.2; omega⟩ : Fin (n + 2)).1 ≠ 0 := by dsimp only; omega
    simp only [hi0, him1, ↓reduceIte]
    exact Prod.ext (K.face_degen_gt i j hij p.1) rfl

private lemma twistedDiff_eq_coverDiff (K : SimplicialSet.{u}) (G : Grp.{v})
    (gamma : K.simplex 1 → G.Carrier) (n : Nat)
    (u : Lin (K.simplex (n + 1) × G.Carrier)) :
    LinEq (twistedDiff K G (canonicalTwist K G gamma) n u)
          (coverDiff K G gamma n u) := by
  apply linEq_lift_congr_fn
  intro p f
  unfold twistedDiffBasis coverDiffBasis canonicalTwist
  rw [eval_add, eval_tprod, eval_tprod, eval_boundaryBasis, eval_linSumFin_eq]
  simp only [eval_single, eval_grpRingMul, eval_sub]
  rw [G.mul_one]
  rw [intSumFin_succ_first (m := n + 1), intSumFin_succ_first (m := n + 1)]
  have htail :
      intSumFin (n + 1) (fun i => signInt (i.1 + 1) * f (K.face ⟨i.1 + 1, by have := i.2; omega⟩ p.1, p.2)) =
      intSumFin (n + 1) (fun i => Lin.eval f (Lin.smul (signInt (i.1 + 1)) (Lin.single (coverFace K G gamma ⟨i.1 + 1, by have := i.2; omega⟩ p)))) := by
    apply intSumFin_congr
    intro i
    rw [eval_smul, eval_single]
    unfold coverFace
    have hne : (⟨i.1 + 1, by have := i.2; omega⟩ : Fin (n + 2)).1 ≠ 0 := by dsimp only; omega
    simp only [hne, ↓reduceIte]
  dsimp only
  rw [htail, eval_smul, eval_single]
  unfold coverFace
  simp only [↓reduceIte, signInt_0]
  omega

private lemma twistedDiff_leftAct (K : SimplicialSet.{u}) (G : Grp.{v})
    (tau : K.simplex 1 → Lin G.Carrier) (n : Nat) (h : G.Carrier)
    (u : Lin (K.simplex (n + 1) × G.Carrier)) :
    LinEq (twistedDiff K G tau n (leftAct G h u))
          (leftAct G h (twistedDiff K G tau n u)) := by
  intro f
  unfold twistedDiff leftAct
  rw [eval_lift, eval_map, eval_map, eval_lift]
  congr 1
  funext p
  unfold twistedDiffBasis
  rw [eval_add, eval_add, eval_tprod, eval_tprod, eval_tprod, eval_tprod]
  simp only [eval_single, eval_grpRingMul]
  congr 1
  congr 1
  funext k
  rw [G.mul_assoc]

/-! ### Construction and Universal Property of `pi_1(K)` -/

private lemma pi1Rel_append_left {K : ReducedSimplicialSet.{u}} (w : EdgeWord K)
    {u v : EdgeWord K} (h : Pi1Rel K u v) : Pi1Rel K (w ++ u) (w ++ v) := by
  cases h with
  | mul_inv e pre suf =>
    have h1 : w ++ (pre ++ [Sum.inl e, Sum.inr e] ++ suf) = (w ++ pre) ++ [Sum.inl e, Sum.inr e] ++ suf := by
      simp [List.append_assoc]
    have h2 : w ++ (pre ++ suf) = (w ++ pre) ++ suf := by simp [List.append_assoc]
    rw [h1, h2]; exact Pi1Rel.mul_inv e (w ++ pre) suf
  | inv_mul e pre suf =>
    have h1 : w ++ (pre ++ [Sum.inr e, Sum.inl e] ++ suf) = (w ++ pre) ++ [Sum.inr e, Sum.inl e] ++ suf := by
      simp [List.append_assoc]
    have h2 : w ++ (pre ++ suf) = (w ++ pre) ++ suf := by simp [List.append_assoc]
    rw [h1, h2]; exact Pi1Rel.inv_mul e (w ++ pre) suf
  | degen pre suf =>
    have h1 : w ++ (pre ++ [Sum.inl (K.degen ⟨0, by omega⟩ K.pt)] ++ suf) =
        (w ++ pre) ++ [Sum.inl (K.degen ⟨0, by omega⟩ K.pt)] ++ suf := by simp [List.append_assoc]
    have h2 : w ++ (pre ++ suf) = (w ++ pre) ++ suf := by simp [List.append_assoc]
    rw [h1, h2]; exact Pi1Rel.degen (w ++ pre) suf
  | face2 sigma pre suf =>
    have h1 : w ++ (pre ++ [Sum.inl (K.face ⟨2, by omega⟩ sigma), Sum.inl (K.face ⟨0, by omega⟩ sigma)] ++ suf) =
        (w ++ pre) ++ [Sum.inl (K.face ⟨2, by omega⟩ sigma), Sum.inl (K.face ⟨0, by omega⟩ sigma)] ++ suf := by
      simp [List.append_assoc]
    have h2 : w ++ (pre ++ [Sum.inl (K.face ⟨1, by omega⟩ sigma)] ++ suf) =
        (w ++ pre) ++ [Sum.inl (K.face ⟨1, by omega⟩ sigma)] ++ suf := by
      simp [List.append_assoc]
    rw [h1, h2]; exact Pi1Rel.face2 sigma (w ++ pre) suf

private lemma pi1Rel_append_right {K : ReducedSimplicialSet.{u}} (w : EdgeWord K)
    {u v : EdgeWord K} (h : Pi1Rel K u v) : Pi1Rel K (u ++ w) (v ++ w) := by
  cases h with
  | mul_inv e pre suf =>
    have h1 : (pre ++ [Sum.inl e, Sum.inr e] ++ suf) ++ w = pre ++ [Sum.inl e, Sum.inr e] ++ (suf ++ w) := by
      simp [List.append_assoc]
    have h2 : (pre ++ suf) ++ w = pre ++ (suf ++ w) := by simp [List.append_assoc]
    rw [h1, h2]; exact Pi1Rel.mul_inv e pre (suf ++ w)
  | inv_mul e pre suf =>
    have h1 : (pre ++ [Sum.inr e, Sum.inl e] ++ suf) ++ w = pre ++ [Sum.inr e, Sum.inl e] ++ (suf ++ w) := by
      simp [List.append_assoc]
    have h2 : (pre ++ suf) ++ w = pre ++ (suf ++ w) := by simp [List.append_assoc]
    rw [h1, h2]; exact Pi1Rel.inv_mul e pre (suf ++ w)
  | degen pre suf =>
    have h1 : (pre ++ [Sum.inl (K.degen ⟨0, by omega⟩ K.pt)] ++ suf) ++ w =
        pre ++ [Sum.inl (K.degen ⟨0, by omega⟩ K.pt)] ++ (suf ++ w) := by simp [List.append_assoc]
    have h2 : (pre ++ suf) ++ w = pre ++ (suf ++ w) := by simp [List.append_assoc]
    rw [h1, h2]; exact Pi1Rel.degen pre (suf ++ w)
  | face2 sigma pre suf =>
    have h1 : (pre ++ [Sum.inl (K.face ⟨2, by omega⟩ sigma), Sum.inl (K.face ⟨0, by omega⟩ sigma)] ++ suf) ++ w =
        pre ++ [Sum.inl (K.face ⟨2, by omega⟩ sigma), Sum.inl (K.face ⟨0, by omega⟩ sigma)] ++ (suf ++ w) := by
      simp [List.append_assoc]
    have h2 : (pre ++ [Sum.inl (K.face ⟨1, by omega⟩ sigma)] ++ suf) ++ w =
        pre ++ [Sum.inl (K.face ⟨1, by omega⟩ sigma)] ++ (suf ++ w) := by
      simp [List.append_assoc]
    rw [h1, h2]; exact Pi1Rel.face2 sigma pre (suf ++ w)

private def pi1MulAux (K : ReducedSimplicialSet.{u}) : Pi1Carrier K → Pi1Carrier K → Pi1Carrier K :=
  Quot.lift₂ (fun u v => Quot.mk (Pi1Rel K) (u ++ v))
    (fun u _ _ h => Quot.sound (pi1Rel_append_left u h))
    (fun _ _ v h => Quot.sound (pi1Rel_append_right v h))

private lemma pi1MulAux_assoc (K : ReducedSimplicialSet.{u}) (a b c : Pi1Carrier K) :
    pi1MulAux K (pi1MulAux K a b) c = pi1MulAux K a (pi1MulAux K b c) := by
  induction a using Quot.ind with
  | _ u =>
    induction b using Quot.ind with
    | _ v =>
      induction c using Quot.ind with
      | _ w =>
        exact congrArg (Quot.mk (Pi1Rel K)) (List.append_assoc u v w)

private lemma pi1MulAux_one_mul (K : ReducedSimplicialSet.{u}) (a : Pi1Carrier K) :
    pi1MulAux K (Quot.mk (Pi1Rel K) []) a = a := by
  induction a using Quot.ind with
  | _ u =>
    exact congrArg (Quot.mk (Pi1Rel K)) (List.nil_append u)

private lemma pi1MulAux_mul_one (K : ReducedSimplicialSet.{u}) (a : Pi1Carrier K) :
    pi1MulAux K a (Quot.mk (Pi1Rel K) []) = a := by
  induction a using Quot.ind with
  | _ u =>
    exact congrArg (Quot.mk (Pi1Rel K)) (List.append_nil u)

private lemma edgeWordInv_append {K : ReducedSimplicialSet.{u}} (u v : EdgeWord K) :
    edgeWordInv (u ++ v) = edgeWordInv v ++ edgeWordInv u := by
  induction u with
  | nil => simp [edgeWordInv]
  | cons x rest ih =>
    cases x with
    | inl e => simp [edgeWordInv, ih, List.append_assoc]
    | inr e => simp [edgeWordInv, ih, List.append_assoc]

private lemma pi1_mul_inv_word (K : ReducedSimplicialSet.{u}) (u : EdgeWord K) :
    pi1MulAux K (Quot.mk (Pi1Rel K) u) (Quot.mk (Pi1Rel K) (edgeWordInv u)) =
      Quot.mk (Pi1Rel K) [] := by
  induction u with
  | nil => rfl
  | cons x rest ih =>
    cases x with
    | inl e =>
      have heq : pi1MulAux K (Quot.mk (Pi1Rel K) (Sum.inl e :: rest))
            (Quot.mk (Pi1Rel K) (edgeWordInv (Sum.inl e :: rest))) =
          pi1MulAux K (Quot.mk (Pi1Rel K) [Sum.inl e])
            (pi1MulAux K (pi1MulAux K (Quot.mk (Pi1Rel K) rest) (Quot.mk (Pi1Rel K) (edgeWordInv rest)))
              (Quot.mk (Pi1Rel K) [Sum.inr e])) :=
        congrArg (Quot.mk (Pi1Rel K)) (by simp [edgeWordInv, List.append_assoc])
      rw [heq, ih]
      erw [pi1MulAux_one_mul]
      exact Quot.sound (Pi1Rel.mul_inv e [] [])
    | inr e =>
      have heq : pi1MulAux K (Quot.mk (Pi1Rel K) (Sum.inr e :: rest))
            (Quot.mk (Pi1Rel K) (edgeWordInv (Sum.inr e :: rest))) =
          pi1MulAux K (Quot.mk (Pi1Rel K) [Sum.inr e])
            (pi1MulAux K (pi1MulAux K (Quot.mk (Pi1Rel K) rest) (Quot.mk (Pi1Rel K) (edgeWordInv rest)))
              (Quot.mk (Pi1Rel K) [Sum.inl e])) :=
        congrArg (Quot.mk (Pi1Rel K)) (by simp [edgeWordInv, List.append_assoc])
      rw [heq, ih]
      erw [pi1MulAux_one_mul]
      exact Quot.sound (Pi1Rel.inv_mul e [] [])

private lemma pi1_inv_mul_word (K : ReducedSimplicialSet.{u}) (u : EdgeWord K) :
    pi1MulAux K (Quot.mk (Pi1Rel K) (edgeWordInv u)) (Quot.mk (Pi1Rel K) u) =
      Quot.mk (Pi1Rel K) [] := by
  induction u with
  | nil => rfl
  | cons x rest ih =>
    cases x with
    | inl e =>
      have heq : pi1MulAux K (Quot.mk (Pi1Rel K) (edgeWordInv (Sum.inl e :: rest)))
            (Quot.mk (Pi1Rel K) (Sum.inl e :: rest)) =
          pi1MulAux K (Quot.mk (Pi1Rel K) (edgeWordInv rest))
            (pi1MulAux K (Quot.mk (Pi1Rel K) [Sum.inr e, Sum.inl e]) (Quot.mk (Pi1Rel K) rest)) :=
        congrArg (Quot.mk (Pi1Rel K)) (by simp [edgeWordInv, List.append_assoc])
      rw [heq]
      have hcan : Quot.mk (Pi1Rel K) [Sum.inr e, Sum.inl e] = Quot.mk (Pi1Rel K) [] :=
        Quot.sound (Pi1Rel.inv_mul e [] [])
      rw [hcan]
      erw [pi1MulAux_one_mul]
      exact ih
    | inr e =>
      have heq : pi1MulAux K (Quot.mk (Pi1Rel K) (edgeWordInv (Sum.inr e :: rest)))
            (Quot.mk (Pi1Rel K) (Sum.inr e :: rest)) =
          pi1MulAux K (Quot.mk (Pi1Rel K) (edgeWordInv rest))
            (pi1MulAux K (Quot.mk (Pi1Rel K) [Sum.inl e, Sum.inr e]) (Quot.mk (Pi1Rel K) rest)) :=
        congrArg (Quot.mk (Pi1Rel K)) (by simp [edgeWordInv, List.append_assoc])
      rw [heq]
      have hcan : Quot.mk (Pi1Rel K) [Sum.inl e, Sum.inr e] = Quot.mk (Pi1Rel K) [] :=
        Quot.sound (Pi1Rel.mul_inv e [] [])
      rw [hcan]
      erw [pi1MulAux_one_mul]
      exact ih

private lemma pi1_inv_respects (K : ReducedSimplicialSet.{u}) {u v : EdgeWord K} (h : Pi1Rel K u v) :
    Quot.mk (Pi1Rel K) (edgeWordInv u) = Quot.mk (Pi1Rel K) (edgeWordInv v) := by
  have huv : Quot.mk (Pi1Rel K) u = Quot.mk (Pi1Rel K) v := Quot.sound h
  have h1 : (Quot.mk (Pi1Rel K) (edgeWordInv u) : Pi1Carrier K) =
      pi1MulAux K (Quot.mk (Pi1Rel K) (edgeWordInv u)) (Quot.mk (Pi1Rel K) []) :=
    (pi1MulAux_mul_one K _).symm
  rw [h1, ← pi1_mul_inv_word K v, ← huv]
  erw [← pi1MulAux_assoc]
  rw [pi1_inv_mul_word K u]
  erw [pi1MulAux_one_mul]

private def mkPi1GrpData (K : ReducedSimplicialSet.{u}) : Pi1GrpData K where
  mul := pi1MulAux K
  inv := Quot.lift (fun u => Quot.mk (Pi1Rel K) (edgeWordInv u)) (fun _ _ h => pi1_inv_respects K h)
  mul_mk := fun _ _ => rfl
  inv_mk := fun _ => rfl
  mul_assoc := pi1MulAux_assoc K
  one_mul := pi1MulAux_one_mul K
  mul_one := pi1MulAux_mul_one K
  inv_mul := fun a => by induction a using Quot.ind with | _ u => exact pi1_inv_mul_word K u
  mul_inv := fun a => by induction a using Quot.ind with | _ u => exact pi1_mul_inv_word K u

private lemma evalEdgeWord_append {K : ReducedSimplicialSet.{u}} (H : Grp.{v})
    (gamma : K.simplex 1 → H.Carrier) (u v : EdgeWord K) :
    evalEdgeWord H gamma (u ++ v) = H.mul (evalEdgeWord H gamma u) (evalEdgeWord H gamma v) := by
  induction u with
  | nil => simp [evalEdgeWord, H.one_mul]
  | cons x rest ih =>
    cases x with
    | inl e => simp only [List.cons_append, evalEdgeWord]; rw [ih, H.mul_assoc]
    | inr e => simp only [List.cons_append, evalEdgeWord]; rw [ih, H.mul_assoc]

private lemma evalEdgeWord_respects {K : ReducedSimplicialSet.{u}} (H : Grp.{v})
    (gamma : K.simplex 1 → H.Carrier) (hgam : IsTwistingFn K H gamma)
    {u v : EdgeWord K} (h : Pi1Rel K u v) :
    evalEdgeWord H gamma u = evalEdgeWord H gamma v := by
  cases h with
  | mul_inv e pre suf =>
    simp only [evalEdgeWord_append, evalEdgeWord]
    rw [H.mul_one, H.mul_inv, H.mul_one]
  | inv_mul e pre suf =>
    simp only [evalEdgeWord_append, evalEdgeWord]
    rw [H.mul_one, H.inv_mul, H.mul_one]
  | degen pre suf =>
    rw [evalEdgeWord_append, evalEdgeWord_append, evalEdgeWord_append]
    simp only [evalEdgeWord, hgam.1, H.mul_one]
  | face2 sigma pre suf =>
    simp only [evalEdgeWord_append, evalEdgeWord]
    rw [H.mul_one, H.mul_one, hgam.2 sigma]

private lemma pi1_universal_for_data {K : ReducedSimplicialSet.{u}} (D : Pi1GrpData K)
    (H : Grp.{v}) (gamma : K.simplex 1 → H.Carrier) (hgam : IsTwistingFn K H gamma) :
    ∃ (phi : GrpHom D.toGrp H),
      (∀ w : EdgeWord K, phi.toFun (Quot.mk (Pi1Rel K) w) = evalEdgeWord H gamma w) ∧
      (∀ e : K.simplex 1, phi.toFun (pi1CanonEdge K e) = gamma e) ∧
      (∀ psi : GrpHom D.toGrp H, (∀ e, psi.toFun (pi1CanonEdge K e) = gamma e) →
        ∀ x, psi.toFun x = phi.toFun x) := by
  let f : Pi1Carrier K → H.Carrier :=
    Quot.lift (evalEdgeWord H gamma) (fun _ _ h => evalEdgeWord_respects H gamma hgam h)
  let phi : GrpHom D.toGrp H :=
    { toFun := f
      map_one := rfl
      map_mul := fun a b => by
        induction a using Quot.ind with
        | _ u =>
          induction b using Quot.ind with
          | _ v =>
            change f (D.mul (Quot.mk (Pi1Rel K) u) (Quot.mk (Pi1Rel K) v)) =
              H.mul (evalEdgeWord H gamma u) (evalEdgeWord H gamma v)
            rw [D.mul_mk]
            exact evalEdgeWord_append H gamma u v }
  refine ⟨phi, fun _ => rfl, fun e => H.mul_one (gamma e), ?_⟩
  intro psi hpsi x
  induction x using Quot.ind with
  | _ w =>
  induction w with
  | nil => exact psi.map_one
  | cons a rest ih =>
    have hsplit : Quot.mk (Pi1Rel K) (a :: rest) =
        D.mul (Quot.mk (Pi1Rel K) [a]) (Quot.mk (Pi1Rel K) rest) := (D.mul_mk [a] rest).symm
    change psi.toFun (Quot.mk (Pi1Rel K) (a :: rest)) = evalEdgeWord H gamma (a :: rest)
    rw [hsplit]
    erw [psi.map_mul]
    rw [ih]
    cases a with
    | inl e =>
      simp only [evalEdgeWord]
      congr 1
      exact hpsi e
    | inr e =>
      simp only [evalEdgeWord]
      congr 1
      -- psi([inr e]) = (gamma e)^-1 since [inr e] * [inl e] = 1
      have hcan : D.mul (Quot.mk (Pi1Rel K) [Sum.inr e]) (pi1CanonEdge K e) = Quot.mk (Pi1Rel K) [] := by
        rw [pi1CanonEdge, D.mul_mk]
        exact Quot.sound (Pi1Rel.inv_mul e [] [])
      have hmul1 : H.mul (psi.toFun (Quot.mk (Pi1Rel K) [Sum.inr e])) (gamma e) = H.one := by
        rw [← hpsi e]
        have hm := psi.map_mul (Quot.mk (Pi1Rel K) [Sum.inr e]) (pi1CanonEdge K e)
        rw [← hm]
        change psi.toFun (D.mul (Quot.mk (Pi1Rel K) [Sum.inr e]) (pi1CanonEdge K e)) = H.one
        rw [hcan]
        exact psi.map_one
      calc psi.toFun (Quot.mk (Pi1Rel K) [Sum.inr e])
          = H.mul (psi.toFun (Quot.mk (Pi1Rel K) [Sum.inr e])) H.one := (H.mul_one _).symm
        _ = H.mul (psi.toFun (Quot.mk (Pi1Rel K) [Sum.inr e])) (H.mul (gamma e) (H.inv (gamma e))) := by
            rw [H.mul_inv]
        _ = H.mul (H.mul (psi.toFun (Quot.mk (Pi1Rel K) [Sum.inr e])) (gamma e)) (H.inv (gamma e)) :=
            (H.mul_assoc _ _ _).symm
        _ = H.mul H.one (H.inv (gamma e)) := by rw [hmul1]
        _ = H.inv (gamma e) := H.one_mul _

private lemma pi1_isTwistingFn {K : ReducedSimplicialSet.{u}} (D : Pi1GrpData K) :
    IsTwistingFn K D.toGrp (pi1CanonEdge K) := by
  constructor
  · exact Quot.sound (Pi1Rel.degen [] [])
  · intro sigma
    change D.mul (Quot.mk (Pi1Rel K) [Sum.inl (K.face ⟨2, by omega⟩ sigma)])
      (Quot.mk (Pi1Rel K) [Sum.inl (K.face ⟨0, by omega⟩ sigma)]) =
      Quot.mk (Pi1Rel K) [Sum.inl (K.face ⟨1, by omega⟩ sigma)]
    rw [D.mul_mk]
    exact Quot.sound (Pi1Rel.face2 sigma [] [])

private theorem pillar2 : UniversalCoverTwistedModelTheorem.{u, v} := by
  refine ⟨?_, ?_⟩
  · intro K G gamma hgam
    exact ⟨cover_simplicialIdentities K G gamma hgam,
           twistedDiff_eq_coverDiff K.toSimplicialSet G gamma,
           twistedDiff_leftAct K.toSimplicialSet G (canonicalTwist K.toSimplicialSet G gamma)⟩
  · intro K
    let D := mkPi1GrpData K
    exact ⟨D, pi1_isTwistingFn D, fun H gamma hgam => pi1_universal_for_data D H gamma hgam⟩

/-! ## Section 4: Strict Functoriality / Naturality (Pillar 3) -/

private lemma frontFace_map {K L : ReducedSimplicialSet.{u}} (f : ReducedSimplicialMap K L)
    (p q : Nat) (x : K.simplex (p + q)) :
    f.map p (frontFace K.toSimplicialSet p q x) =
      frontFace L.toSimplicialSet p q (f.map (p + q) x) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    change f.map p (frontFace K.toSimplicialSet p q (K.face ⟨p + q + 1, by omega⟩ x)) =
      frontFace L.toSimplicialSet p q (L.face ⟨p + q + 1, by omega⟩ (f.map (p + (q + 1)) x))
    rw [ih, f.map_face]
    rfl

private lemma frontEdge_map {K L : ReducedSimplicialSet.{u}} (f : ReducedSimplicialMap K L)
    (n : Nat) (x : K.simplex (n + 1)) :
    f.map 1 (frontEdge K.toSimplicialSet n x) =
      frontEdge L.toSimplicialSet n (f.map (n + 1) x) := by
  unfold frontEdge
  rw [frontFace_map]
  congr 1
  have hcast : ∀ (a b : Nat) (hab : a = b) (z : K.simplex a),
      f.map b (hab ▸ z) = hab ▸ f.map a z := by
    intro a b hab; subst hab; intro z; rfl
  exact hcast (n + 1) (1 + n) (by omega) x

private theorem pillar3 : FunctorialityTheorem.{u} := by
  intro K L f DK DL
  have hgam_f : IsTwistingFn K DL.toGrp (fun e => pi1CanonEdge L (f.map 1 e)) := by
    constructor
    · dsimp only
      have hd : f.map 1 (K.degen ⟨0, by omega⟩ K.pt) = L.degen ⟨0, by omega⟩ L.pt := by
        rw [f.map_degen, L.reduced (f.map 0 K.pt)]
      erw [hd]
      exact (pi1_isTwistingFn DL).1
    · intro sigma
      dsimp only
      have hf2 : f.map 1 (K.face ⟨2, by omega⟩ sigma) = L.face ⟨2, by omega⟩ (f.map 2 sigma) := f.map_face _ _
      have hf0 : f.map 1 (K.face ⟨0, by omega⟩ sigma) = L.face ⟨0, by omega⟩ (f.map 2 sigma) := f.map_face _ _
      have hf1 : f.map 1 (K.face ⟨1, by omega⟩ sigma) = L.face ⟨1, by omega⟩ (f.map 2 sigma) := f.map_face _ _
      erw [hf2, hf0, hf1]
      exact (pi1_isTwistingFn DL).2 (f.map 2 sigma)
  rcases pi1_universal_for_data DK DL.toGrp (fun e => pi1CanonEdge L (f.map 1 e)) hgam_f with
    ⟨pi1f, _, hgen, _⟩
  refine ⟨pi1f, hgen, ?_, ?_, ?_⟩
  · -- (3b) Naturality of canonicalTwist
    intro e g
    unfold canonicalTwist
    erw [eval_map, eval_sub, eval_sub, eval_single, eval_single, eval_single, eval_single]
    erw [hgen e, pi1f.map_one]
  · -- (3c) Strict chain map for twistedDiff
    have h3c : ∀ (G H : Grp.{u}) (phi : GrpHom G H)
        (gK : K.simplex 1 → G.Carrier) (gL : L.simplex 1 → H.Carrier)
        (hgh : ∀ e, phi.toFun (gK e) = gL (f.map 1 e))
        (n : Nat) (u : Lin (K.simplex (n + 1) × G.Carrier)),
        LinEq
          (Lin.map (fun p => (f.map n p.1, phi.toFun p.2))
            (twistedDiff K.toSimplicialSet G (canonicalTwist K.toSimplicialSet G gK) n u))
          (twistedDiff L.toSimplicialSet H (canonicalTwist L.toSimplicialSet H gL) n
            (Lin.map (fun p => (f.map (n + 1) p.1, phi.toFun p.2)) u)) := by
      intro G H phi gK gL hgh n u g
      unfold twistedDiff
      rw [eval_map, eval_lift, eval_lift, eval_map]
      congr 1
      funext p
      unfold twistedDiffBasis canonicalTwist
      rw [eval_add, eval_add, eval_tprod, eval_tprod, eval_tprod, eval_tprod]
      simp only [eval_single, eval_grpRingMul, eval_sub, eval_boundaryBasis]
      congr 1
      · apply intSumFin_congr
        intro i
        rw [f.map_face]
      · rw [f.map_face, phi.map_mul, phi.map_mul, phi.map_one, hgh, frontEdge_map]
    exact h3c DK.toGrp DL.toGrp pi1f (pi1CanonEdge K) (pi1CanonEdge L) hgen
  · -- (3d) Strict chain map for coverDiff
    intro n u g
    dsimp only [Pi1GrpData.toGrp] at g ⊢
    unfold coverDiff
    rw [eval_map, eval_lift, eval_lift, eval_map]
    congr 1
    funext p
    unfold coverDiffBasis
    rw [eval_linSumFin_eq, eval_linSumFin_eq]
    apply intSumFin_congr
    intro i
    rw [eval_smul, eval_smul, eval_single, eval_single]
    unfold coverFace
    by_cases hi0 : i.1 = 0
    · simp only [hi0, ↓reduceIte]
      erw [f.map_face, pi1f.map_mul, hgen, frontEdge_map]
      rfl
    · simp only [hi0, ↓reduceIte]
      rw [f.map_face]

/-! ## Section 5: Concrete Non-Degenerate Positive and Contrast Witnesses (Pillar 4) -/

private lemma bg_face_face (G : Grp.{0}) :
    ∀ {n : Nat} (i : Fin (n + 2)) (j : Fin (n + 3)), i.1 < j.1 →
      ∀ x : bgSimplex G (n + 2),
        bgFace G i (bgFace G j x) =
          bgFace G ⟨j.1 - 1, by have := j.2; omega⟩ (bgFace G ⟨i.1, by have := i.2; omega⟩ x) := by
  intro n
  induction n with
  | zero =>
    intro i j hij x
    rfl
  | succ n ih =>
    intro i j hij x
    rcases x with ⟨g1, g2, rest⟩
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    dsimp only at hij ⊢
    match i, j with
    | 0, 1 => rfl
    | 0, 2 =>
      rcases rest with ⟨g3, rest'⟩
      rfl
    | 0, k + 3 =>
      rcases rest with ⟨g3, rest'⟩
      rfl
    | 1, 2 =>
      rcases rest with ⟨g3, rest'⟩
      simp only [bgFace]
      exact Prod.ext (G.mul_assoc g1 g2 g3).symm rfl
    | 1, k + 3 =>
      rcases rest with ⟨g3, rest'⟩
      simp only [bgFace]
      rfl
    | i' + 2, j' + 3 =>
      simp only [bgFace]
      have hstep := ih ⟨i' + 1, by omega⟩ ⟨j' + 2, by omega⟩ (by dsimp only; omega) (g2, rest)
      exact Prod.ext rfl hstep

private lemma bg_degen_degen (G : Grp.{0}) :
    ∀ {n : Nat} (i : Fin (n + 1)) (j : Fin (n + 1)), i.1 ≤ j.1 →
      ∀ x : bgSimplex G n,
        bgDegen G ⟨i.1, by have := i.2; omega⟩ (bgDegen G j x) =
          bgDegen G ⟨j.1 + 1, by have := j.2; omega⟩ (bgDegen G i x) := by
  intro n
  induction n with
  | zero =>
    intro i j hij x
    have hi0 : i.1 = 0 := by have := i.2; omega
    have hj0 : j.1 = 0 := by have := j.2; omega
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    subst hi0; subst hj0
    rfl
  | succ n ih =>
    intro i j hij x
    rcases x with ⟨g1, rest⟩
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    dsimp only at hij ⊢
    match i, j with
    | 0, 0 => rfl
    | 0, k + 1 => rfl
    | i' + 1, j' + 1 =>
      simp only [bgDegen]
      exact Prod.ext rfl (ih ⟨i', by omega⟩ ⟨j', by omega⟩ (by dsimp only; omega) rest)

private lemma bg_face_degen_lt (G : Grp.{0}) :
    ∀ {n : Nat} (i : Fin (n + 3)) (j : Fin (n + 2)), (hij : i.1 < j.1) →
      ∀ x : bgSimplex G (n + 1),
        bgFace G i (bgDegen G j x) =
          bgDegen G ⟨j.1 - 1, by have := j.2; omega⟩ (bgFace G ⟨i.1, by have := j.2; omega⟩ x) := by
  intro n
  induction n with
  | zero =>
    intro i j hij x
    rcases x with ⟨g1, u⟩
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    dsimp only at hij ⊢
    have hi0 : i = 0 := by omega
    have hj1 : j = 1 := by omega
    subst hi0; subst hj1; rfl
  | succ n ih =>
    intro i j hij x
    rcases x with ⟨g1, g2, rest⟩
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    dsimp only at hij ⊢
    match i, j with
    | 0, 1 => rfl
    | 0, k + 2 => rfl
    | 1, 2 =>
      simp only [bgFace, bgDegen]
      rfl
    | 1, k + 3 =>
      simp only [bgFace, bgDegen]
      rfl
    | i' + 2, j' + 3 =>
      simp only [bgFace, bgDegen]
      exact Prod.ext rfl (ih ⟨i' + 1, by omega⟩ ⟨j' + 2, by omega⟩ (by dsimp only; omega) (g2, rest))

private lemma bg_face_degen_eq (G : Grp.{0}) :
    ∀ {n : Nat} (j : Fin (n + 1)) (x : bgSimplex G n),
      bgFace G ⟨j.1, by have := j.2; omega⟩ (bgDegen G j x) = x := by
  intro n
  induction n with
  | zero =>
    intro j x
    rcases x with ⟨⟩; rfl
  | succ n ih =>
    intro j x
    rcases x with ⟨g1, rest⟩
    rcases j with ⟨j, hj⟩
    match j with
    | 0 => rfl
    | 1 =>
      simp only [bgDegen]
      cases n with
      | zero =>
        rcases rest with ⟨⟩
        exact Prod.ext (G.mul_one g1) rfl
      | succ m =>
        rcases rest with ⟨g2, rest'⟩
        exact Prod.ext (G.mul_one g1) rfl
    | k + 2 =>
      simp only [bgFace, bgDegen]
      exact Prod.ext rfl (ih ⟨k + 1, by omega⟩ rest)

private lemma bg_face_degen_succ (G : Grp.{0}) :
    ∀ {n : Nat} (j : Fin (n + 1)) (x : bgSimplex G n),
      bgFace G ⟨j.1 + 1, by have := j.2; omega⟩ (bgDegen G j x) = x := by
  intro n
  induction n with
  | zero =>
    intro j x
    rcases x with ⟨⟩; rfl
  | succ n ih =>
    intro j x
    rcases x with ⟨g1, rest⟩
    rcases j with ⟨j, hj⟩
    match j with
    | 0 =>
      simp only [bgFace, bgDegen]
      exact Prod.ext (G.one_mul g1) rfl
    | k + 1 =>
      simp only [bgFace, bgDegen]
      exact Prod.ext rfl (ih ⟨k, by omega⟩ rest)

private lemma bg_face_degen_gt (G : Grp.{0}) :
    ∀ {n : Nat} (i : Fin (n + 3)) (j : Fin (n + 2)), (hij : j.1 + 1 < i.1) →
      ∀ x : bgSimplex G (n + 1),
        bgFace G i (bgDegen G j x) =
          bgDegen G ⟨j.1, by have := i.2; omega⟩ (bgFace G ⟨i.1 - 1, by have := i.2; omega⟩ x) := by
  intro n
  induction n with
  | zero =>
    intro i j hij x
    rcases x with ⟨g1, u⟩
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    dsimp only at hij ⊢
    have hi2 : i = 2 := by omega
    have hj0 : j = 0 := by omega
    subst hi2; subst hj0; rfl
  | succ n ih =>
    intro i j hij x
    rcases x with ⟨g1, g2, rest⟩
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    dsimp only at hij ⊢
    match i, j with
    | 2, 0 => rfl
    | k + 3, 0 => rfl
    | 3, 1 =>
      simp only [bgFace, bgDegen]
      exact Prod.ext rfl (by
        cases n with
        | zero => rfl
        | succ m => rfl)
    | k + 4, 1 =>
      have hidx : (⟨k + 4 - 1, by omega⟩ : Fin (n + 3)) = ⟨k + 3, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hidx]
      simp only [bgFace, bgDegen]
      cases n <;> rfl
    | i' + 3, j' + 2 =>
      simp only [bgFace, bgDegen]
      exact Prod.ext rfl (ih ⟨i' + 2, by omega⟩ ⟨j' + 1, by omega⟩ (by dsimp only; omega) (g2, rest))

private lemma bg_simplicialIdentities (G : Grp.{0}) :
    IsSimplicialIdentities (bgSimplex G) (bgFace G) (bgDegen G) :=
  ⟨bg_face_face G, bg_degen_degen G, bg_face_degen_lt G,
   bg_face_degen_eq G, bg_face_degen_succ G, bg_face_degen_gt G⟩

private lemma bg_isTwistingFn (G : Grp.{0}) :
    IsTwistingFn (mkBG G (bg_simplicialIdentities G)) G (bgGamma G) :=
  ⟨rfl, fun _ => rfl⟩

private lemma bg_frontEdge (G : Grp.{0}) :
    ∀ (n : Nat) (g : G.Carrier) (rest : bgSimplex G n),
      frontEdge (mkBG G (bg_simplicialIdentities G)).toSimplicialSet n (g, rest) = (g, PUnit.unit) := by
  intro n
  induction n with
  | zero =>
    intro g rest
    rcases rest with ⟨⟩
    rfl
  | succ n ih =>
    intro g rest
    unfold frontEdge
    have hstep : frontFace (mkBG G (bg_simplicialIdentities G)).toSimplicialSet 1 (n + 1)
        ((by omega : n + 1 + 1 = 1 + (n + 1)) ▸ (g, rest)) =
        frontFace (mkBG G (bg_simplicialIdentities G)).toSimplicialSet 1 n
          ((mkBG G (bg_simplicialIdentities G)).face ⟨1 + n + 1, by omega⟩
            ((by omega : n + 1 + 1 = 1 + (n + 1)) ▸ (g, rest))) := rfl
    rw [hstep]
    have hfc := face_cast_symm (mkBG G (bg_simplicialIdentities G)).toSimplicialSet
      (a := n + 1) (b := 1 + n) (by omega) ⟨1 + n + 1, by omega⟩ (g, rest)
    rw [hfc]
    have hbg : bgFace G (n := n + 1) ⟨1 + n + 1, by omega⟩ (g, rest) =
        (g, bgFace G (n := n) ⟨n + 1, by omega⟩ rest) := by
      cases n with
      | zero => rfl
      | succ m =>
        rcases rest with ⟨g2, rest'⟩
        have hidx : (⟨1 + (m + 1) + 1, by omega⟩ : Fin (m + 4)) = ⟨m + 1 + 1 + 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hidx]; rfl
    change frontFace (mkBG G (bg_simplicialIdentities G)).toSimplicialSet 1 n
      ((by omega : n + 1 = 1 + n) ▸ bgFace G (n := n + 1) ⟨1 + n + 1, by omega⟩ (g, rest)) = _
    rw [hbg]
    exact ih g (bgFace G (n := n) ⟨n + 1, by omega⟩ rest)

private lemma bg_contractingHomotopy (G : Grp.{0}) (n : Nat)
    (u : Lin (bgSimplex G (n + 1) × G.Carrier)) :
    LinEq
      (Lin.add
        (twistedDiff (mkBG G (bg_simplicialIdentities G)).toSimplicialSet G
          (canonicalTwist (mkBG G (bg_simplicialIdentities G)).toSimplicialSet G (bgGamma G)) (n + 1)
          (bgContractingHomotopy G (n + 1) u))
        (bgContractingHomotopy G n
          (twistedDiff (mkBG G (bg_simplicialIdentities G)).toSimplicialSet G
            (canonicalTwist (mkBG G (bg_simplicialIdentities G)).toSimplicialSet G (bgGamma G)) n u)))
      u := by
  let BG := (mkBG G (bg_simplicialIdentities G)).toSimplicialSet
  intro f
  erw [eval_add]
  erw [twistedDiff_eq_coverDiff BG G (bgGamma G) (n + 1) _ f]
  have h2 : Lin.eval f (bgContractingHomotopy G n
      (twistedDiff BG G (canonicalTwist BG G (bgGamma G)) n u)) =
      Lin.eval f (bgContractingHomotopy G n (coverDiff BG G (bgGamma G) n u)) :=
    linEq_lift_congr _ (twistedDiff_eq_coverDiff BG G (bgGamma G) n u) f
  rw [h2]
  unfold coverDiff bgContractingHomotopy
  erw [eval_lift, eval_lift, eval_lift, eval_lift]
  erw [← eval_fn_add]
  have hpt : ∀ p : bgSimplex G (n + 1) × G.Carrier,
      Lin.eval (fun y => Lin.eval f (coverDiffBasis BG G (bgGamma G) (n + 1) y))
        (Lin.single ((p.2, p.1), G.one)) +
      Lin.eval (fun y => Lin.eval f (Lin.single ((y.2, y.1), G.one)))
        (coverDiffBasis BG G (bgGamma G) n p) = f p := by
    intro p
    rcases p with ⟨⟨g1, rest⟩, g⟩
    rw [eval_single]
    unfold coverDiffBasis
    rw [eval_linSumFin_eq, eval_linSumFin_eq]
    rw [intSumFin_succ_first (m := n + 2)]
    have h0 : Lin.eval f (Lin.smul (signInt 0)
        (Lin.single (coverFace BG G (bgGamma G) ⟨0, by omega⟩ ((g, (g1, rest)), G.one)))) =
        f ((g1, rest), g) := by
      rw [eval_smul, eval_single, signInt_0, Int.one_mul]
      unfold coverFace bgGamma
      simp only [↓reduceIte]
      rw [bg_frontEdge G (n + 1) g (g1, rest), G.one_mul]
      rfl
    have htail :
        intSumFin (n + 2) (fun i =>
          Lin.eval f (Lin.smul (signInt (i.1 + 1))
            (Lin.single (coverFace BG G (bgGamma G) ⟨i.1 + 1, by have := i.2; omega⟩ ((g, (g1, rest)), G.one))))) +
        intSumFin (n + 2) (fun i =>
          Lin.eval (fun y => Lin.eval f (Lin.single ((y.2, y.1), G.one)))
            (Lin.smul (signInt i.1)
              (Lin.single (coverFace BG G (bgGamma G) i ((g1, rest), g))))) = 0 := by
      rw [← intSumFin_add]
      have hall0 :
          intSumFin (n + 2) (fun i =>
            Lin.eval f (Lin.smul (signInt (i.1 + 1))
              (Lin.single (coverFace BG G (bgGamma G) ⟨i.1 + 1, by have := i.2; omega⟩ ((g, (g1, rest)), G.one)))) +
            Lin.eval (fun y => Lin.eval f (Lin.single ((y.2, y.1), G.one)))
              (Lin.smul (signInt i.1)
                (Lin.single (coverFace BG G (bgGamma G) i ((g1, rest), g))))) =
          intSumFin (n + 2) (fun _ => 0) := by
        apply intSumFin_congr
        intro i
        rw [eval_smul, eval_single, eval_smul, eval_single, eval_single, signInt_succ, Int.neg_mul]
        have hface_eq :
            coverFace BG G (bgGamma G) (n := n + 1) ⟨i.1 + 1, by have := i.2; omega⟩ ((g, (g1, rest)), G.one) =
            (((coverFace BG G (bgGamma G) (n := n) i ((g1, rest), g)).2,
             (coverFace BG G (bgGamma G) (n := n) i ((g1, rest), g)).1), G.one) := by
          unfold coverFace bgGamma
          have hne : (⟨i.1 + 1, by have := i.2; omega⟩ : Fin (n + 3)).1 ≠ 0 := by dsimp only; omega
          simp only [hne, ↓reduceIte]
          by_cases hi0 : i.1 = 0
          · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
            rw [hi_eq]
            simp only [↓reduceIte]
            rw [bg_frontEdge G n g1 rest]
            cases n <;> rfl
          · simp only [hi0, ↓reduceIte]
            rcases i with ⟨i, hi⟩
            match i with
            | 0 => contradiction
            | k + 1 =>
              change ((g, bgFace G (n := n) ⟨k + 1, by omega⟩ (g1, rest)), G.one) = _
              rfl
        rw [hface_eq]
        exact Int.add_left_neg _
      rw [hall0, intSumFin_zero]
    dsimp only at h0 htail ⊢
    erw [h0, Int.add_assoc, htail, Int.add_zero]
    rfl
  have hfun : (fun p =>
      Lin.eval (fun y => Lin.eval f (coverDiffBasis BG G (bgGamma G) (n + 1) y))
        (Lin.single ((p.2, p.1), G.one)) +
      Lin.eval (fun y => Lin.eval f (Lin.single ((y.2, y.1), G.one)))
        (coverDiffBasis BG G (bgGamma G) n p)) = f := funext hpt
  erw [hfun]
  rfl

private theorem pillar4 : ConcreteTwistedWitnesses := by
  refine ⟨?_, ?_⟩
  · -- (4a) B Z (circle S^1)
    refine ⟨bg_simplicialIdentities intGrp, bg_isTwistingFn intGrp, ?_, ?_, ?_, ?_, ?_⟩
    · -- tau(1) != 0
      intro h
      let f1 : Int → Int := fun g => if g = (1 : Int) then 1 else 0
      have h1 := h f1
      have hne : Lin.eval f1
          (canonicalTwist (mkBG intGrp (bg_simplicialIdentities intGrp)).toSimplicialSet intGrp (bgGamma intGrp) ((1 : Int), PUnit.unit)) ≠
          Lin.eval f1 Lin.zero := by decide
      exact hne h1
    · -- d_tau(e (x) 0) != 0
      intro h
      let f0 : bgSimplex intGrp 0 × Int → Int := fun p => if p.2 = (1 : Int) then 1 else 0
      have h1 := h f0
      have hne : Lin.eval f0
          (twistedDiff (mkBG intGrp (bg_simplicialIdentities intGrp)).toSimplicialSet intGrp
            (canonicalTwist (mkBG intGrp (bg_simplicialIdentities intGrp)).toSimplicialSet intGrp (bgGamma intGrp)) 0
            (Lin.single (((1 : Int), PUnit.unit), (0 : Int)))) ≠
          Lin.eval f0 Lin.zero := by decide
      exact hne h1
    · -- Explicit contracting homotopy in all degrees n >= 1
      exact bg_contractingHomotopy intGrp
    · -- Contrast 1a: d_0(e (x) 0) = 0
      intro f
      unfold twistedDiff twistedDiffBasis boundaryBasis
      rw [eval_lift, eval_single, eval_add, eval_tprod, eval_tprod, eval_linSumFin_eq]
      simp only [intSumFin, eval_smul, eval_grpRingMul, eval_zero, signInt_0, signInt_1, mkBG, bgFace]
      erw [eval_single, eval_single, eval_zero]
      omega
    · -- Contrast 1b: e (x) 0 is NOT a boundary in untwisted C_*(B Z) (x)_0 Z[Z]
      intro v hv
      let phi : bgSimplex intGrp 1 × Int → Int := fun p => p.1.1
      have h1 := hv phi
      have hzero : Lin.eval phi (twistedDiff (mkBG intGrp (bg_simplicialIdentities intGrp)).toSimplicialSet intGrp
          (fun _ => Lin.zero) 1 v) = 0 := by
        unfold twistedDiff
        erw [eval_lift]
        have hpt : ∀ p : bgSimplex intGrp 2 × Int,
            Lin.eval phi (twistedDiffBasis (mkBG intGrp (bg_simplicialIdentities intGrp)).toSimplicialSet intGrp
              (fun _ => Lin.zero) 1 p) = 0 := by
          intro p
          rcases p with ⟨⟨m1, m2, u⟩, g⟩
          unfold twistedDiffBasis boundaryBasis
          erw [eval_add, eval_tprod, eval_tprod, eval_linSumFin_eq]
          simp only [intSumFin, eval_smul, signInt_0, signInt_1, signInt_2, phi, mkBG, bgFace]
          erw [eval_single, eval_single, eval_single, eval_single, eval_single, eval_single, eval_single]
          let a : Int := m1
          let b : Int := m2
          change (0 : Int) + 1 * b + -1 * (a + b) + 1 * a + 0 = 0
          omega
        have hfn : (fun p => Lin.eval phi (twistedDiffBasis (mkBG intGrp (bg_simplicialIdentities intGrp)).toSimplicialSet intGrp
            (fun _ => Lin.zero) 1 p)) = (fun _ => 0) := funext hpt
        erw [hfn]
        exact eval_fn_zero v
      erw [hzero, eval_single] at h1
      exact absurd h1 (by decide)
  · -- (4b) Non-abelian B S_3
    refine ⟨bg_simplicialIdentities s3Grp, bg_isTwistingFn s3Grp, ?_, ?_, ?_⟩
    · -- tau(a) * tau(b) != tau(b) * tau(a)
      dsimp only
      intro h
      let a : Fin 6 := ⟨1, by decide⟩
      let b : Fin 6 := ⟨2, by decide⟩
      let f4 : Fin 6 → Int := fun g => if g = (⟨4, by decide⟩ : Fin 6) then 1 else 0
      have h1 := h f4
      have hne : Lin.eval f4
          (grpRingMul s3Grp
            (canonicalTwist (mkBG s3Grp (bg_simplicialIdentities s3Grp)).toSimplicialSet s3Grp (bgGamma s3Grp) (a, PUnit.unit))
            (canonicalTwist (mkBG s3Grp (bg_simplicialIdentities s3Grp)).toSimplicialSet s3Grp (bgGamma s3Grp) (b, PUnit.unit))) ≠
          Lin.eval f4
          (grpRingMul s3Grp
            (canonicalTwist (mkBG s3Grp (bg_simplicialIdentities s3Grp)).toSimplicialSet s3Grp (bgGamma s3Grp) (b, PUnit.unit))
            (canonicalTwist (mkBG s3Grp (bg_simplicialIdentities s3Grp)).toSimplicialSet s3Grp (bgGamma s3Grp) (a, PUnit.unit))) := by
        decide
      exact hne h1
    · -- Contrast 2a: gammaBad(g) = g^-1 violates Maurer-Cartan
      intro hmc
      let a : Fin 6 := ⟨1, by decide⟩
      let b : Fin 6 := ⟨2, by decide⟩
      let f5 : Fin 6 → Int := fun g => if g = (⟨5, by decide⟩ : Fin 6) then 1 else 0
      have h1 := hmc (a, (b, PUnit.unit)) f5
      have hne : Lin.eval f5
          (Lin.add
            (Lin.lift (canonicalTwist (mkBG s3Grp (bg_simplicialIdentities s3Grp)).toSimplicialSet s3Grp (fun e => s3Inv e.1))
              (boundaryBasis (mkBG s3Grp (bg_simplicialIdentities s3Grp)).toSimplicialSet 1 (a, (b, PUnit.unit))))
            (twistCup (mkBG s3Grp (bg_simplicialIdentities s3Grp)).toSimplicialSet s3Grp
              (canonicalTwist (mkBG s3Grp (bg_simplicialIdentities s3Grp)).toSimplicialSet s3Grp (fun e => s3Inv e.1))
              (a, (b, PUnit.unit)))) ≠
          Lin.eval f5 Lin.zero := by decide
      exact hne h1
    · -- Contrast 2b: gammaBad violates d_tau^2 = 0
      let a : Fin 6 := ⟨1, by decide⟩
      let b : Fin 6 := ⟨2, by decide⟩
      refine ⟨Lin.single ((a, (b, PUnit.unit)), ⟨0, by decide⟩), ?_⟩
      intro h
      let f5 : bgSimplex s3Grp 0 × Fin 6 → Int := fun p => if p.2 = (⟨5, by decide⟩ : Fin 6) then 1 else 0
      have h1 := h f5
      have hne : Lin.eval f5
          (twistedDiff (mkBG s3Grp (bg_simplicialIdentities s3Grp)).toSimplicialSet s3Grp
            (canonicalTwist (mkBG s3Grp (bg_simplicialIdentities s3Grp)).toSimplicialSet s3Grp (fun e => s3Inv e.1)) 0
            (twistedDiff (mkBG s3Grp (bg_simplicialIdentities s3Grp)).toSimplicialSet s3Grp
              (canonicalTwist (mkBG s3Grp (bg_simplicialIdentities s3Grp)).toSimplicialSet s3Grp (fun e => s3Inv e.1)) 1
              (Lin.single ((a, (b, PUnit.unit)), ⟨0, by decide⟩)))) ≠
          Lin.eval f5 Lin.zero := by decide
      exact hne h1

end OMA.S_mo_379389

theorem OMA.solution : type_of% @OMA.S_mo_379389.main :=
  ⟨OMA.S_mo_379389.pillar1,
   OMA.S_mo_379389.pillar2,
   OMA.S_mo_379389.pillar3,
   OMA.S_mo_379389.pillar4⟩
