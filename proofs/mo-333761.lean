import OMAStatements.S_mo_333761

/- The crux is that for every field k : Type u with CharP k 2 and every k-algebra
   isomorphism AuslanderAlgebra (A₁ k) ≃ₐ[k] AuslanderAlgebra (A₂ k),
   there exists a k-algebra isomorphism A₁ k ≃ₐ[k] A₂ k.
   A faithful regular-module projection is transported by the isomorphism.
   The two simple modules detect a regular-module summand in its image. -/

namespace OMA.Mo333761
open S_mo_333761
open scoped DirectSum BigOperators
universe u

noncomputable section

private theorem idealLeCon {R S : Type*} [Ring R] [Ring S]
    (I : TwoSidedIdeal R) (f : R →+* S) (h : I ≤ TwoSidedIdeal.ker f) :
    I.ringCon ≤ RingCon.ker f := by
  intro x y hxy
  change f x = f y
  have hh : x - y ∈ I := (I.rel_iff x y).1 hxy
  simpa [sub_eq_zero] using (TwoSidedIdeal.mem_ker (f := f)).1 (h hh)

private def liftQ {k R S : Type*} [CommRing k] [Ring R] [Ring S]
    [Algebra k R] [Algebra k S] (I : TwoSidedIdeal R) (f : R →ₐ[k] S)
    (h : I ≤ TwoSidedIdeal.ker f) : I.ringCon.Quotient →ₐ[k] S :=
  I.ringCon.liftₐ f (idealLeCon I f.toRingHom h)

@[simp] private theorem liftQ_mk {k R S : Type*} [CommRing k] [Ring R] [Ring S]
    [Algebra k R] [Algebra k S] (I : TwoSidedIdeal R) (f : R →ₐ[k] S)
    (h : I ≤ TwoSidedIdeal.ker f) (x : R) :
    liftQ I f h (I.ringCon.mk' x) = f x := rfl

private theorem kill {R : Type*} [Ring R] (I : TwoSidedIdeal R)
    {x : R} (hx : x ∈ I) : I.ringCon.mk' x = 0 :=
  (Quotient.sound ((I.mem_iff x).mp hx))

private def J (k : Type u) [Field k] (d : Bool) : TwoSidedIdeal (PathAlgebra k) :=
  if d then I₂ k else I₁ k

private abbrev Q (k : Type u) [Field k] (d : Bool) := (J k d).ringCon.Quotient

section Presentation
variable {k : Type u} [Field k] {d : Bool}

private def mkQ : FreeAlgebra k Generator →ₐ[k] Q k d :=
  ((J k d).ringCon.mkₐ k).comp ((incidence k).ringCon.mkₐ k)

private theorem mkQ_surj : Function.Surjective (mkQ (k := k) (d := d)) :=
  (J k d).ringCon.mk'_surjective.comp (incidence k).ringCon.mk'_surjective

private def gen (g : Generator) : Q k d := mkQ (freeGenerator k g)
private abbrev qE {k : Type u} [Field k] {d : Bool} : Q k d := gen .e₂
private abbrev qA {k : Type u} [Field k] {d : Bool} : Q k d := gen .a
private abbrev qB {k : Type u} [Field k] {d : Bool} : Q k d := gen .b
private abbrev qC {k : Type u} [Field k] {d : Bool} : Q k d := gen .c
private abbrev qF {k : Type u} [Field k] {d : Bool} : Q k d := 1 - qE


private theorem inc_zero {x : FreeAlgebra k Generator} (hx : x ∈ incidence k) :
    mkQ (d := d) x = 0 := by
  change (J k d).ringCon.mk' ((incidence k).ringCon.mk' x) = 0
  rw [kill _ hx, map_zero]

@[simp] private theorem ee : qE (k := k) (d := d) * qE = qE := by
  have h := inc_zero (d := d) (x := freeGenerator k .e₂ ^ 2 - freeGenerator k .e₂)
    (TwoSidedIdeal.subset_span (by simp [incidence]))
  simpa [gen, pow_two, sub_eq_zero] using h

@[simp] private theorem ea : qE (k := k) (d := d) * qA = qA := by
  have h := inc_zero (d := d) (x := freeGenerator k .e₂ * freeGenerator k .a - freeGenerator k .a)
    (TwoSidedIdeal.subset_span (by simp [incidence]))
  simpa [gen, sub_eq_zero] using h

@[simp] private theorem ae : qA (k := k) (d := d) * qE = 0 := by
  have h := inc_zero (d := d) (x := freeGenerator k .a * freeGenerator k .e₂)
    (TwoSidedIdeal.subset_span (by simp [incidence]))
  simpa [gen] using h

@[simp] private theorem eb : qE (k := k) (d := d) * qB = 0 := by
  have h := inc_zero (d := d) (x := freeGenerator k .e₂ * freeGenerator k .b)
    (TwoSidedIdeal.subset_span (by simp [incidence]))
  simpa [gen] using h

@[simp] private theorem be : qB (k := k) (d := d) * qE = qB := by
  have h := inc_zero (d := d) (x := freeGenerator k .b * freeGenerator k .e₂ - freeGenerator k .b)
    (TwoSidedIdeal.subset_span (by simp [incidence]))
  simpa [gen, sub_eq_zero] using h

@[simp] private theorem ec : qE (k := k) (d := d) * qC = qC := by
  have h := inc_zero (d := d) (x := freeGenerator k .e₂ * freeGenerator k .c - freeGenerator k .c)
    (TwoSidedIdeal.subset_span (by simp [incidence]))
  simpa [gen, sub_eq_zero] using h

@[simp] private theorem ce : qC (k := k) (d := d) * qE = qC := by
  have h := inc_zero (d := d) (x := freeGenerator k .c * freeGenerator k .e₂ - freeGenerator k .c)
    (TwoSidedIdeal.subset_span (by simp [incidence]))
  simpa [gen, sub_eq_zero] using h

@[simp] private theorem aa : qA (k := k) (d := d) * qA = 0 := by
  calc qA * qA = qA * (qE * qA) := by rw [ea]
       _ = 0 := by rw [← mul_assoc, ae, zero_mul]

@[simp] private theorem bb : qB (k := k) (d := d) * qB = 0 := by
  calc qB * qB = (qB * qE) * qB := by rw [be]
       _ = 0 := by rw [mul_assoc, eb, mul_zero]

@[simp] private theorem ac : qA (k := k) (d := d) * qC = 0 := by
  calc qA * qC = qA * (qE * qC) := by rw [ec]
       _ = 0 := by rw [← mul_assoc, ae, zero_mul]

@[simp] private theorem cb : qC (k := k) (d := d) * qB = 0 := by
  calc qC * qB = (qC * qE) * qB := by rw [ce]
       _ = 0 := by rw [mul_assoc, eb, mul_zero]

@[simp] private theorem ab : qA (k := k) (d := d) * qB = qC ^ 2 := by
  have hm : arrow k .a * arrow k .b - arrow k .c ^ 2 ∈ J k d := by
    cases d <;> exact TwoSidedIdeal.subset_span (by simp [I₁, I₂])
  have h := kill _ hm
  change (J k d).ringCon.mk' (arrow k .a) * (J k d).ringCon.mk' (arrow k .b) = (J k d).ringCon.mk' (arrow k .c) ^ 2
  simpa only [map_sub, map_mul, map_pow, sub_eq_zero] using h

private theorem baFalse : gen (k := k) (d := false) .b * gen .a = 0 := by
  have hm : arrow k .b * arrow k .a ∈ J k false :=
    TwoSidedIdeal.subset_span (by simp [I₁])
  change (J k false).ringCon.mk' (arrow k .b) * (J k false).ringCon.mk' (arrow k .a) = 0
  simpa only [map_mul] using kill _ hm

private theorem baTrue : gen (k := k) (d := true) .b * gen .a = gen .b * gen .c * gen .a := by
  have hm : arrow k .b * arrow k .a - arrow k .b * arrow k .c * arrow k .a ∈ J k true :=
    TwoSidedIdeal.subset_span (by simp [I₂])
  have h := kill _ hm
  change (J k true).ringCon.mk' (arrow k .b) * (J k true).ringCon.mk' (arrow k .a) =
    (J k true).ringCon.mk' (arrow k .b) * (J k true).ringCon.mk' (arrow k .c) *
      (J k true).ringCon.mk' (arrow k .a)
  simpa only [map_sub, map_mul, sub_eq_zero] using h

@[simp] private theorem c4 : qC (k := k) (d := d) ^ 4 = 0 := by
  cases d
  · calc
      _ = (qC ^ 2) * (qC ^ 2) := by rw [← pow_add]
      _ = (qA * qB) * (qA * qB) := by rw [ab]
      _ = 0 := by rw [mul_assoc qA qB (qA * qB), ← mul_assoc qB qA qB, baFalse, zero_mul, mul_zero]
  · have hm : arrow k .c ^ 4 ∈ J k true := TwoSidedIdeal.subset_span (by simp [I₂])
    change (J k true).ringCon.mk' (arrow k .c) ^ 4 = 0
    simpa only [map_pow] using kill _ hm

@[simp] private theorem c2a : qC (k := k) (d := d) ^ 2 * qA = 0 := by
  cases d
  · rw [← ab (k := k) (d := false), mul_assoc, baFalse, mul_zero]
  · let a := qA (k := k) (d := true)
    let b := qB (k := k) (d := true)
    let c := qC (k := k) (d := true)
    change c ^ 2 * a = 0
    have h₁ : a * b = c ^ 2 := ab
    have h₂ : b * a = b * c * a := baTrue
    have h : c ^ 2 * a = c * (c ^ 2 * a) := by
      calc
        _ = a * (b * a) := by rw [← h₁, mul_assoc]
        _ = (a * b) * c * a := by rw [h₂]; simp only [mul_assoc]
        _ = _ := by rw [h₁, ← mul_assoc c, ← pow_succ', ← pow_succ]
    calc
      _ = c * (c * (c ^ 2 * a)) := h.trans (congrArg (c * ·) h)
      _ = 0 := by
        rw [← mul_assoc c (c ^ 2) a, ← pow_succ', ← mul_assoc c (c ^ 3) a,
          ← pow_succ', show c ^ 4 = 0 from c4, zero_mul]

@[simp] private theorem bc2 : qB (k := k) (d := d) * qC ^ 2 = 0 := by
  cases d
  · rw [← ab (k := k) (d := false), ← mul_assoc, baFalse, zero_mul]
  · let a := qA (k := k) (d := true)
    let b := qB (k := k) (d := true)
    let c := qC (k := k) (d := true)
    change b * c ^ 2 = 0
    have h₁ : a * b = c ^ 2 := ab
    have h₂ : b * a = b * c * a := baTrue
    have h : b * c ^ 2 = (b * c ^ 2) * c := by
      calc
        _ = (b * a) * b := by rw [← h₁, ← mul_assoc]
        _ = _ := by rw [h₂, mul_assoc (b * c), h₁, mul_assoc, ← pow_succ',
          pow_succ c 2, ← mul_assoc]
    calc
      _ = ((b * c ^ 2) * c) * c := h.trans (congrArg (· * c) h)
      _ = 0 := by rw [mul_assoc b, ← pow_succ, mul_assoc b, ← pow_succ,
        show c ^ 4 = 0 from c4, mul_zero]

end Presentation
private structure Relations {R : Type*} [Ring R] (g : Generator → R) (d : Bool) : Prop where
  ee : g .e₂ ^ 2 = g .e₂
  ea : g .e₂ * g .a = g .a
  ae : g .a * g .e₂ = 0
  eb : g .e₂ * g .b = 0
  be : g .b * g .e₂ = g .b
  ec : g .e₂ * g .c = g .c
  ce : g .c * g .e₂ = g .c
  ab : g .a * g .b = g .c ^ 2
  ba : g .b * g .a = if d then g .b * g .c * g .a else 0
  c4 : g .c ^ 4 = 0

section Evaluation
variable {k : Type u} [Field k] {d : Bool} {R : Type*} [Ring R] [Algebra k R]
variable (g : Generator → R) (h : Relations g d)

private def evalPath : PathAlgebra k →ₐ[k] R :=
  liftQ (incidence k) (FreeAlgebra.lift k g) (by
    simp [incidence, TwoSidedIdeal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff,
      TwoSidedIdeal.mem_ker, h.ee, h.ea, h.ae, h.eb, h.be, h.ec, h.ce])

@[simp] private theorem evalPath_arrow (x : Generator) : evalPath g h (arrow k x) = g x := by
  change FreeAlgebra.lift k g (freeGenerator k x) = g x
  exact FreeAlgebra.lift_ι_apply g x

private def evalQ : Q k d →ₐ[k] R :=
  liftQ (J k d) (evalPath g h) (by
    cases d <;> simp [J, I₁, I₂, TwoSidedIdeal.span_le, Set.insert_subset_iff,
      Set.singleton_subset_iff, TwoSidedIdeal.mem_ker, h.ab, h.ba, h.c4])

@[simp] private theorem evalQ_gen (x : Generator) : evalQ (k := k) g h (gen x) = g x := by
  change evalPath (k := k) g h (arrow k x) = g x
  exact evalPath_arrow g h x

end Evaluation

private def gChar {k : Type u} [Field k] (v : Bool) : Generator → k
  | .e₂ => if v then 1 else 0
  | _ => 0

private theorem charRel {k : Type u} [Field k] (v d : Bool) : Relations (gChar (k := k) v) d := by
  cases v <;> cases d <;> constructor <;> simp [gChar]

private def character {k : Type u} [Field k] (d v : Bool) : Q k d →ₐ[k] k :=
  evalQ (gChar v) (charRel v d)

@[simp] private theorem character_gen {k : Type u} [Field k] {d : Bool}
    (v : Bool) (g : Generator) : character (k := k) d v (gen g) = gChar v g :=
  evalQ_gen _ _ _

private def matCols (d : Bool) : Generator → Fin 10 → Option (Fin 10)
  | .e₂ => ![none, some 1, some 2, none, some 4, some 5, none, some 7, some 8, none]
  | .a => ![some 2, none, none, some 7, none, none, some 8, none, none, none]
  | .b => if d then ![none, some 3, some 9, none, some 6, some 9, none, none, none, none] else ![none, some 3, none, none, some 6, some 9, none, none, none, none]
  | .c => ![none, some 4, some 5, none, some 7, none, none, some 8, none, none]

private def gMat (d : Bool) (g : Generator) : Matrix (Fin 10) (Fin 10) (ZMod 2) :=
  Matrix.of fun i j => if matCols d g j = some i then 1 else 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem matRel (d : Bool) : Relations (gMat d) d := by
  cases d <;> constructor <;> decide

private def matCast (k : Type u) [Field k] [CharP k 2] :
    Matrix (Fin 10) (Fin 10) (ZMod 2) →+* Matrix (Fin 10) (Fin 10) k :=
  let f := ZMod.castHom (dvd_refl 2) k
  { toFun := fun M => M.map f
    map_one' := Matrix.map_one _ (map_zero f) (map_one f)
    map_zero' := by ext; exact map_zero f
    map_add' := fun _ _ => by ext; exact map_add f _ _
    map_mul' := fun _ _ => Matrix.map_mul }

private def model {k : Type u} [Field k] [CharP k 2] (d : Bool) :
    Q k d →ₐ[k] Matrix (Fin 10) (Fin 10) k :=
  evalQ (matCast k ∘ gMat d) (by
    cases d <;> constructor <;>
      simp only [Function.comp_apply, if_false, if_true, ← map_mul, ← map_pow, ← map_zero (matCast k)] <;>
      first | rw [(matRel _).ee] | rw [(matRel _).ea] | rw [(matRel _).ae] |
        rw [(matRel _).eb] | rw [(matRel _).be] | rw [(matRel _).ec] | rw [(matRel _).ce] |
        rw [(matRel _).ab] | rw [(matRel _).ba]; rfl | rw [(matRel _).c4])

private def words {R : Type*} [Ring R] (g : Generator → R) : Fin 10 → R :=
  ![1 - g .e₂, g .e₂, g .a, g .b, g .c, g .c * g .a, g .b * g .c,
    g .c ^ 2, g .c ^ 3, g .b * g .c * g .a]

private abbrev word {k : Type u} [Field k] {d : Bool} : Fin 10 → Q k d := words gen

private theorem map_words {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (g : Generator → R) (i : Fin 10) : f (words g i) = words (f ∘ g) i := by
  fin_cases i <;> simp [words, Matrix.cons_val, Function.comp_apply, map_pow]

private theorem model_word {k : Type u} [Field k] [CharP k 2] (d : Bool) (i : Fin 10) :
    model (k := k) d (word i) = matCast k (words (gMat d) i) := by
  change (model (k := k) d).toRingHom (words gen i) = _
  rw [map_words, map_words (matCast k)]
  congr 1
  funext g
  exact evalQ_gen _ _ _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem coordinates_mat (d : Bool) : ∀ (i j : Fin 10),
    words (gMat d) j i 0 + words (gMat d) j i 1 = if i = j then 1 else 0 := by
  cases d <;> decide

private def coordinate {k : Type u} [Field k] [CharP k 2] {d : Bool}
    (i : Fin 10) : Q k d →ₗ[k] k where
  toFun x := model d x i 0 + model d x i 1
  map_add' x y := by simp [Matrix.add_apply]; ac_rfl
  map_smul' a x := by simp [Matrix.smul_apply, mul_add]

@[simp] private theorem coordinate_word {k : Type u} [Field k] [CharP k 2] {d : Bool}
    (i j : Fin 10) : coordinate (k := k) (d := d) i (word j) = if i = j then 1 else 0 := by
  let f := ZMod.castHom (dvd_refl 2) k
  change model (k := k) d (word j) i 0 + model (k := k) d (word j) i 1 = _
  rw [model_word]
  change f (words (gMat d) j i 0) + f (words (gMat d) j i 1) = _
  rw [← map_add, coordinates_mat]
  split <;> simp_all

section Span
variable {k : Type u} [Field k] {d : Bool}

private theorem cpow_e (n : ℕ) : qC (k := k) (d := d) ^ (n + 1) * qE =
    qC ^ (n + 1) := by rw [pow_succ, mul_assoc, ce]

private theorem cpow_b (n : ℕ) : qC (k := k) (d := d) ^ (n + 1) * qB = 0 := by
  rw [pow_succ, mul_assoc, cb, mul_zero]

private theorem cpow_a (n : ℕ) : qC (k := k) (d := d) ^ (n + 2) * qA = 0 := by
  rw [pow_add, mul_assoc, c2a, mul_zero]

private theorem b_cpow (n : ℕ) : qB (k := k) (d := d) * qC ^ (2 + n) = 0 := by
  rw [pow_add, ← mul_assoc, bc2, zero_mul]

private theorem c_c (x : Q k d) : x * x = x ^ 2 := (pow_two x).symm

private theorem c2_c : qC (k := k) (d := d) ^ 2 * qC = qC ^ 3 := (pow_succ _ 2).symm

private theorem c_c2 : qC (k := k) (d := d) * qC ^ 2 = qC ^ 3 := (pow_succ' _ 2).symm

private theorem c3_c : qC (k := k) (d := d) ^ 3 * qC = 0 := (pow_succ _ 3).symm.trans c4

private def rightWord (d : Bool) : Generator → Fin 10 → Option (Fin 10)
  | .e₂ => ![none, some 1, none, some 3, some 4, none, some 6, some 7, some 8, none]
  | .a => if d then ![none, some 2, none, some 9, some 5, none, some 9, none, none, none] else ![none, some 2, none, none, some 5, none, some 9, none, none, none]
  | .b => ![some 3, none, some 7, none, none, some 8, none, none, none, none]
  | .c => ![none, some 4, none, some 6, some 7, none, none, some 8, none, none]

private theorem mul_word_gen (g : Generator) (i : Fin 10) :
    word (k := k) (d := d) i * gen g =
      ((rightWord d g i).map (word (k := k) (d := d))).getD 0 := by
  fin_cases i <;> cases g <;> cases d <;>
    simp [words, rightWord, mul_assoc, sub_mul, baFalse, baTrue, cpow_e, cpow_b,
      cpow_a, b_cpow, c_c2, c2_c, c3_c] <;>
    first | rfl | rw [← pow_two, bc2] | rw [← pow_two] | rw [baTrue, ac, mul_zero] |
      rw [baTrue, aa, mul_zero] | rw [show (3 : ℕ) = 2 + 1 from rfl, b_cpow] |
      rw [show (3 : ℕ) = 1 + 2 from rfl, cpow_a] | rw [show (2 : ℕ) = 1 + 1 from rfl, cpow_b] |
      rw [show (3 : ℕ) = 2 + 1 from rfl, cpow_b] |
      rw [show (2 : ℕ) = 1 + 1 from rfl, cpow_e] |
      rw [show (3 : ℕ) = 2 + 1 from rfl, cpow_e]

private theorem word_span (x : Q k d) : x ∈ Submodule.span k (Set.range word) := by
  let S : Submodule k (Q k d) := Submodule.span k (Set.range word)
  have hw (i : Fin 10) : word (k := k) (d := d) i ∈ S := Submodule.subset_span ⟨i, rfl⟩
  have h1 : (1 : Q k d) ∈ S := by
    have h := S.add_mem (hw 0) (hw 1)
    change (1 - qE) + qE ∈ S at h
    simpa using h
  obtain ⟨x, rfl⟩ := mkQ_surj x
  suffices hh : ∀ y ∈ S, y * mkQ (d := d) x ∈ S by simpa using hh 1 h1
  induction x using FreeAlgebra.induction with
  | grade0 r =>
    intro y hy
    rw [(mkQ (k := k) (d := d)).commutes, ← Algebra.commutes, ← Algebra.smul_def]
    exact S.smul_mem r hy
  | grade1 g =>
    intro y hy
    change y * gen g ∈ S
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [mul_word_gen]
      cases rightWord d g i with
      | none => exact S.zero_mem
      | some j => exact hw j
    | zero => simp
    | add x y hx hy ihx ihy => simpa only [add_mul] using S.add_mem ihx ihy
    | smul a x hx ih => simpa only [smul_mul_assoc] using S.smul_mem a ih
  | mul x y ihx ihy =>
    intro z hz
    rw [map_mul, ← mul_assoc]
    exact ihy _ (ihx _ hz)
  | add x y ihx ihy =>
    intro z hz
    rw [map_add, mul_add]
    exact S.add_mem (ihx _ hz) (ihy _ hz)

private theorem word_surj : Function.Surjective (Fintype.linearCombination k (word (k := k) (d := d))) := by
  rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]
  exact top_unique (fun x _ => word_span x)

private theorem character_word (v : Bool) (i : Fin 10) :
    character (k := k) d v (word i) = if i = (if v then 1 else 0) then 1 else 0 := by
  cases v <;> fin_cases i <;> simp [words, gChar]

variable [CharP k 2]

private theorem coordinate_combination (f : Fin 10 → k) (i : Fin 10) :
    coordinate (d := d) i (Fintype.linearCombination k word f) = f i := by
  simp [Fintype.linearCombination_apply, map_sum, eq_comm, Finset.sum_ite_eq']

private theorem character_combination (v : Bool) (f : Fin 10 → k) :
    character (k := k) d v (Fintype.linearCombination k word f) = f (if v then 1 else 0) := by
  simp [Fintype.linearCombination_apply, character_word, map_sum, Finset.sum_ite_eq']

private def wordEquiv : (Fin 10 → k) ≃ₗ[k] Q k d :=
  LinearEquiv.ofBijective (Fintype.linearCombination k word) ⟨fun f g e => by
    funext i
    simpa only [coordinate_combination] using congrArg (coordinate (d := d) i) e,
    word_surj⟩

private theorem model_inj : Function.Injective (model (k := k) d) := by
  intro x y h
  obtain ⟨f, rfl⟩ := word_surj x
  obtain ⟨g, rfl⟩ := word_surj y
  congr 1
  funext i
  rw [← coordinate_combination (k := k) (d := d) f i, ← coordinate_combination (k := k) (d := d) g i]
  change model (k := k) d _ i 0 + model (k := k) d _ i 1 = model (k := k) d _ i 0 + model (k := k) d _ i 1
  rw [h]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem mat_strict (d : Bool) :
    ∀ (i j l : Fin 10), 2 ≤ l → i ≤ j → words (gMat d) l i j = 0 := by
  cases d <;> decide

private theorem model_strict (x : Q k d) (h0 : character d false x = 0)
    (h1 : character d true x = 0) (i j : Fin 10) (hij : i ≤ j) : model d x i j = 0 := by
  obtain ⟨f, rfl⟩ := word_surj x
  simp only [character_combination, Bool.false_eq_true, ↓reduceIte] at h0
  simp only [character_combination, ↓reduceIte] at h1
  simp only [Fintype.linearCombination_apply, map_sum, map_smul,
    Matrix.sum_apply, Matrix.smul_apply, model_word]
  apply Finset.sum_eq_zero
  intro l hl
  by_cases h : 2 ≤ l
  · change f l * (ZMod.castHom (dvd_refl 2) k) (words (gMat d) l i j) = 0
    rw [mat_strict _ _ _ _ h hij, map_zero, mul_zero]
  · have : l = 0 ∨ l = 1 := by omega
    rcases this with rfl | rfl <;> simp [h0, h1]

private theorem strict_pow (M : Matrix (Fin 10) (Fin 10) k)
    (h : ∀ i j, i ≤ j → M i j = 0) (n : ℕ) (i j : Fin 10)
    (hij : i.val < j.val + n) : (M ^ n) i j = 0 := by
  induction n generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply_ne]
    intro e
    subst j
    omega
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l hl
    by_cases hsplit : i.val < l.val + n
    · rw [ih _ _ hsplit, zero_mul]
    · rw [h _ _ (by omega), mul_zero]

private theorem nil_of_chars (x : Q k d) (h0 : character d false x = 0)
    (h1 : character d true x = 0) : IsNilpotent x := by
  refine ⟨10, model_inj (d := d) ?_⟩
  rw [map_pow, map_zero]
  ext i j
  exact strict_pow _ (model_strict x h0 h1) 10 i j (by omega)

private def vertex (v : Bool) : Q k d := if v then qE else qF

@[simp] private theorem vertex_char (v w : Bool) :
    character (k := k) d v (vertex w) = if v = w then 1 else 0 := by
  cases v <;> cases w <;> simp [vertex, gChar]

@[simp] private theorem vertex_idem (v : Bool) :
    vertex (k := k) (d := d) v * vertex v = vertex v := by
  cases v <;> simp [vertex, sub_mul, mul_sub]

private theorem unit_of_chars (x : Q k d) (h0 : character d false x ≠ 0)
    (h1 : character d true x ≠ 0) : IsUnit x := by
  let a := character d false x
  let b := character d true x
  let y := a⁻¹ • vertex (k := k) (d := d) false + b⁻¹ • vertex true
  have hy : IsUnit (y * x) := by
    have hn : IsNilpotent (y * x - 1) := by
      apply nil_of_chars <;> simp [y, a, b, h0, h1]
    simpa only [sub_add_cancel] using hn.isUnit_add_one
  have hy' : IsUnit (x * y) := by
    have hn : IsNilpotent (x * y - 1) := by
      apply nil_of_chars <;> simp [y, a, b, h0, h1]
    simpa only [sub_add_cancel] using hn.isUnit_add_one
  obtain ⟨u, hu⟩ := hy
  obtain ⟨v, hv⟩ := hy'
  have hl : ((↑u⁻¹ : Q k d) * y) * x = 1 := by rw [mul_assoc, ← hu]; exact u.inv_mul
  have hr : x * (y * (↑v⁻¹ : Q k d)) = 1 := by rw [← mul_assoc, ← hv]; exact v.mul_inv
  have heq : (↑u⁻¹ : Q k d) * y = y * (↑v⁻¹ : Q k d) := by
    calc
      _ = ((↑u⁻¹ : Q k d) * y) * (x * (y * (↑v⁻¹ : Q k d))) := by rw [hr, mul_one]
      _ = _ := by rw [← mul_assoc, hl, one_mul]
  exact ⟨⟨x, _, hr, by rw [← heq, hl]⟩, rfl⟩

end Span

section Obstruction
variable {k : Type u} [Field k] [CharP k 2] {d : Bool}

private def sourceVertex : Fin 10 → Bool :=
  ![false, true, true, false, true, true, false, true, true, false]
private def targetVertex : Fin 10 → Bool :=
  ![false, true, false, true, true, false, true, true, true, false]

private theorem e_cpow (n : ℕ) : qE (k := k) (d := d) * qC ^ (n + 1) =
    qC ^ (n + 1) := by rw [pow_succ', ← mul_assoc, ec]

private theorem vertex_mul_word (v : Bool) (i : Fin 10) :
    vertex (k := k) (d := d) v * word i = if v = sourceVertex i then word i else 0 := by
  fin_cases i <;> cases v <;>
    simp [vertex, sourceVertex, words, sub_mul, mul_sub, ← mul_assoc] <;>
    simp only [e_cpow 1, e_cpow 2, sub_self]

private theorem word_mul_vertex (v : Bool) (i : Fin 10) :
    word (k := k) (d := d) i * vertex v = if v = targetVertex i then word i else 0 := by
  fin_cases i <;> cases v <;>
    simp [vertex, targetVertex, words, sub_mul, mul_sub, mul_assoc] <;>
    simp only [cpow_e 1, cpow_e 2, sub_self]

private theorem cut_expansion (v w : Bool) (f : Fin 10 → k) :
    vertex (k := k) (d := d) v * Fintype.linearCombination k (word (k := k) (d := d)) f * vertex w =
      ∑ i : Fin 10, if v = sourceVertex i ∧ w = targetVertex i then f i • word i else 0 := by
  simp only [Fintype.linearCombination_apply, Finset.mul_sum, Finset.sum_mul,
    mul_smul_comm, smul_mul_assoc, vertex_mul_word]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : v = sourceVertex i <;> by_cases hw : w = targetVertex i <;>
    simp [h, hw, word_mul_vertex]

private theorem cut_a (x : Q k d) (hx : vertex true * x * vertex false = x) :
    ∃ a b : k, x = a • qA + b • (qC * qA) := by
  obtain ⟨f, rfl⟩ := word_surj x
  refine ⟨f 2, f 5, ?_⟩
  rw [← hx, cut_expansion]
  simp [Fin.sum_univ_succ, sourceVertex, targetVertex, words]

private theorem cut_b (x : Q k d) (hx : vertex false * x * vertex true = x) :
    ∃ a b : k, x = a • qB + b • (qB * qC) := by
  obtain ⟨f, rfl⟩ := word_surj x
  refine ⟨f 3, f 6, ?_⟩
  rw [← hx, cut_expansion]
  simp [Fin.sum_univ_succ, sourceVertex, targetVertex, words]

private theorem cut_c (x : Q k d) (hx : vertex true * x * vertex true = x)
    (hc : character d true x = 0) :
    ∃ a b c : k, x = a • qC + b • qC ^ 2 + c • qC ^ 3 := by
  obtain ⟨f, rfl⟩ := word_surj x
  refine ⟨f 4, f 7, f 8, ?_⟩
  rw [← hx, cut_expansion]
  simp [character_combination] at hc
  simp [Fin.sum_univ_succ, sourceVertex, targetVertex, words, hc, add_assoc]
  exact zero_smul k (qE (k := k) (d := d))

private theorem cut_socle (x : Q k d) (hx : vertex false * x * vertex false = x)
    (hc : character d false x = 0) :
    ∃ a : k, x = a • (qB * qC * qA) := by
  obtain ⟨f, rfl⟩ := word_surj x
  refine ⟨f 9, ?_⟩
  rw [← hx, cut_expansion]
  simp [character_combination] at hc
  simp [Fin.sum_univ_succ, sourceVertex, targetVertex, words, hc]
  exact zero_smul k (qF (k := k) (d := d))

private theorem c2_ne : qC (k := k) (d := d) ^ 2 ≠ 0 := by
  intro h
  have hh : word (k := k) (d := d) 7 = 0 := h
  have hz := congrArg (coordinate (k := k) (d := d) 7) hh
  simpa using hz

private theorem qE_ne : qE (k := k) (d := d) ≠ 0 := by
  intro h
  have hz := congrArg (character (k := k) d true) h
  simpa [gChar] using hz

private theorem qF_ne : qF (k := k) (d := d) ≠ 0 := by
  intro h
  have hz := congrArg (character (k := k) d false) h
  simpa [gChar] using hz

private theorem idem_compl {R : Type*} [Ring R] {p : R} (hp : p * p = p) :
    (1 - p) * (1 - p) = 1 - p := by
  simp only [mul_sub, sub_mul, one_mul, mul_one, hp, sub_self, sub_zero]

set_option maxHeartbeats 600000 in
private theorem conj_vertex (p : Q k d) (hp : p * p = p) (h0 : p ≠ 0) (h1 : 1 - p ≠ 0) :
    ∃ (v : Bool) (u : (Q k d)ˣ), (↑u⁻¹ : Q k d) * p * (↑u : Q k d) = vertex v := by
  have split (v : Bool) : character d v p = 0 ∨ character d v p = 1 := by
    have h := congrArg (character d v) hp
    have hh : character d v p * (character d v p - 1) = 0 := by
      simpa only [map_mul, mul_sub, mul_one, sub_eq_zero] using h
    rcases mul_eq_zero.mp hh with hz | ho
    · exact Or.inl hz
    · exact Or.inr (sub_eq_zero.mp ho)
  have hc : ∃ v : Bool, ∀ w, character d w p = character d w (vertex (k := k) (d := d) v) := by
    rcases split false with h00 | h01 <;> rcases split true with h10 | h11
    · exact (h0 ((nil_of_chars p h00 h10).eq_zero_of_isIdempotentElem hp)).elim
    · exact ⟨true, fun w => by cases w <;> simp [h00, h11]⟩
    · exact ⟨false, fun w => by cases w <;> simp [h01, h10]⟩
    · have hn : IsNilpotent (1 - p) := nil_of_chars _ (by simp [h01]) (by simp [h11])
      exact (h1 (hn.eq_zero_of_isIdempotentElem (idem_compl hp))).elim
  obtain ⟨v, hv⟩ := hc
  let e := vertex (k := k) (d := d) v
  have he : e * e = e := vertex_idem v
  let z := p * e + (1 - p) * (1 - e)
  have hz (w : Bool) : character d w z = 1 := by
    simp only [z, map_add, map_mul, map_sub, map_one]
    change _ * character d w (vertex v) + (1 - character d w p) *
      (1 - character d w (vertex v)) = 1
    rw [hv w, vertex_char]
    by_cases h : w = v <;> simp [h]
  obtain ⟨u, hu⟩ := unit_of_chars z (by rw [hz]; exact one_ne_zero) (by rw [hz]; exact one_ne_zero)
  have hze : p * z = z * e := by
    simp only [z, mul_add, add_mul, ← mul_assoc p p e, hp]
    have hpe : p * (1 - p) = 0 := by rw [mul_sub, mul_one, hp, sub_self]
    have hee : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he, sub_self]
    rw [← mul_assoc p (1 - p), hpe, zero_mul, add_zero, mul_assoc (1 - p) (1 - e) e, hee, mul_zero, add_zero]
    rw [mul_assoc, he]
  refine ⟨v, u, ?_⟩
  rw [mul_assoc, hu, hze, ← hu, ← mul_assoc, u.inv_mul, one_mul]

private def algebraConj {R : Type*} [Ring R] [Algebra k R] (u : Rˣ) : R ≃ₐ[k] R where
  toFun x := (↑u⁻¹ : R) * x * u
  invFun x := (u : R) * x * (↑u⁻¹ : R)
  left_inv x := by simp only [mul_assoc, Units.mul_inv, mul_one]; rw [← mul_assoc, u.mul_inv, one_mul]
  right_inv x := by simp only [mul_assoc, Units.inv_mul, mul_one]; rw [← mul_assoc, u.inv_mul, one_mul]
  map_mul' x y := by
    simp only [mul_assoc]
    congr 1
    rw [← mul_assoc (u : R), u.mul_inv, one_mul]
  map_add' x y := by simp [mul_add, add_mul]
  commutes' a := by
    rw [← (Algebra.commutes a (↑u⁻¹ : R)), mul_assoc, u.inv_mul, mul_one]

private theorem big_cpow (n : ℕ) (hn : 4 ≤ n) : qC (k := k) (d := d) ^ n = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pow_add, c4, zero_mul]

private theorem bc_c : (qB (k := k) (d := d) * qC) * qC = 0 := by
  rw [mul_assoc, ← pow_two, bc2]

private theorem ca_b : (qC (k := k) (d := d) * qA) * qB = qC ^ 3 := by
  rw [mul_assoc, ab, c_c2]

private theorem a_bc : qA (k := k) (d := d) * (qB * qC) = qC ^ 3 := by
  rw [← mul_assoc, ab, c2_c]

private theorem ca_bc : (qC (k := k) (d := d) * qA) * (qB * qC) = 0 := by
  rw [← mul_assoc, ca_b, c3_c]

private theorem bc_ca : (qB (k := k) (d := d) * qC) * (qC * qA) = 0 := by
  rw [← mul_assoc, bc_c, zero_mul]

private theorem socle_square : (qB (k := k) (d := d) * qC * qA) ^ 2 = 0 := by
  rw [pow_two]
  calc
    _ = ((qB * qC) * (qA * (qB * qC))) * qA := by simp only [mul_assoc]
    _ = 0 := by rw [a_bc, mul_assoc qB qC (qC ^ 3), ← pow_succ' qC 3, c4, mul_zero, zero_mul]

private theorem mul_scaled (a b : k) (x y : Q k d) :
    (a • x) * (b • y) = (a * b) • (x * y) := by
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]

private theorem square_c (a b c : k) :
    (a • qC (k := k) (d := d) + b • qC ^ 2 + c • qC ^ 3) ^ 2 = (a * a) • qC ^ 2 := by
  let x : Q k d := qC
  have h13 : x * x ^ 3 = 0 := by rw [← pow_succ', show x ^ 4 = 0 from c4]
  have h22 : x ^ 2 * x ^ 2 = 0 := by rw [← pow_add]; exact c4
  have h23 : x ^ 2 * x ^ 3 = 0 := by rw [← pow_add]; exact big_cpow 5 (by decide)
  have h32 : x ^ 3 * x ^ 2 = 0 := by rw [← pow_add]; exact big_cpow 5 (by decide)
  have h33 : x ^ 3 * x ^ 3 = 0 := by rw [← pow_add]; exact big_cpow 6 (by decide)
  have hcross : (a * b) • x ^ 3 + (a * b) • x ^ 3 = 0 := by
    calc
      _ = (a * b + a * b) • x ^ 3 := (add_smul (a * b) (a * b) (x ^ 3)).symm
      _ = 0 := by
        rw [CharTwo.add_self_eq_zero]
        exact zero_smul k (x ^ 3)
  change (a • x + b • x ^ 2 + c • x ^ 3) ^ 2 = _
  rw [pow_two]
  simp only [add_mul, mul_add, mul_scaled, show x * x = x ^ 2 from (pow_two x).symm,
    show x * x ^ 2 = x ^ 3 from c_c2, show x ^ 2 * x = x ^ 3 from c2_c,
    show x ^ 3 * x = 0 from c3_c, h13, h22, h23, h32, h33,
    smul_zero, add_zero, zero_add, add_assoc]
  rw [mul_comm b a, hcross, add_zero]

private theorem product_ab (a b c e : k) :
    (a • qA (k := k) (d := true) + b • (qC * qA)) *
      (c • qB + e • (qB * qC)) =
      (a * c) • qC ^ 2 + (a * e + b * c) • qC ^ 3 := by
  simp only [add_mul, mul_add, mul_scaled,
    ab, a_bc, ca_b, ca_bc, smul_zero, add_zero, add_assoc]
  rw [← add_smul (b * c) (a * e) (qC (k := k) (d := true) ^ 3), add_comm (b * c)]

private theorem product_ba (a b c e : k) :
    (c • qB (k := k) (d := true) + e • (qB * qC)) *
      (a • qA + b • (qC * qA)) =
      (c * a + c * b + e * a) • (qB * qC * qA) := by
  simp only [add_mul, mul_add, mul_scaled, baTrue,
    ← mul_assoc qB qC qA, bc_ca, smul_zero, add_zero, add_assoc]
  let t : Q k true := qB * qC * qA
  change (c * a) • t + ((e * a) • t + (c * b) • t) = (c * a + (c * b + e * a)) • t
  rw [← add_smul (e * a) (c * b) t, ← add_smul (c * a) (e * a + c * b) t,
    add_comm (e * a)]

set_option maxHeartbeats 1000000 in
private theorem no_base_iso : ¬ Nonempty (Q k false ≃ₐ[k] Q k true) := by
  rintro ⟨f⟩
  let p := f (qE (k := k) (d := false))
  have hp : p * p = p := by rw [← map_mul, ee]
  have h0 : p ≠ 0 := fun h => qE_ne (f.injective (h.trans (map_zero f).symm))
  have h1 : 1 - p ≠ 0 := by
    have hh : 1 - p = f (qF (k := k) (d := false)) := by simp only [p, map_sub, map_one]
    rw [hh]
    exact fun h => qF_ne (f.injective (h.trans (map_zero f).symm))
  obtain ⟨v, u, hu⟩ := conj_vertex p hp h0 h1
  let g := f.trans (algebraConj u)
  have ge : g qE = vertex v := hu
  have gc (w : Bool) : character true w (g qC) = 0 := by
    apply eq_zero_of_pow_eq_zero (n := 4)
    rw [← map_pow, ← map_pow, c4, map_zero, map_zero]
  have gcs : vertex v * g qC * vertex v = g qC := by rw [← ge, ← map_mul, ec, ← map_mul, ce]
  have gcs2 : (g qC) ^ 2 ≠ 0 := by
    rw [← map_pow]
    exact fun h => c2_ne (g.injective (h.trans (map_zero g).symm))
  cases v
  · obtain ⟨l, hl⟩ := cut_socle (g qC) gcs (gc false)
    apply gcs2
    rw [hl, smul_pow, socle_square, smul_zero]
  · have gf : g qF = vertex false := by simp [vertex, ge]
    have hqa : qE (k := k) (d := false) * qA * qF = qA := by rw [ea, mul_sub, mul_one, ae, sub_zero]
    obtain ⟨a, b, ha⟩ := cut_a (g qA) (by simpa only [map_mul, ge, gf] using congrArg g hqa)
    have hqb : qF (k := k) (d := false) * qB * qE = qB := by rw [sub_mul, one_mul, eb, sub_zero, be]
    obtain ⟨c, e, hb⟩ := cut_b (g qB) (by simpa only [map_mul, ge, gf] using congrArg g hqb)
    obtain ⟨l, m, n, hc⟩ := cut_c (g qC) gcs (gc true)
    have eq1 : g qA * g qB = (g qC) ^ 2 := by rw [← map_mul, ab, map_pow]
    have eq2 : g qB * g qA = 0 := by rw [← map_mul, baFalse, map_zero]
    rw [ha, hb, hc, product_ab, square_c] at eq1
    rw [ha, hb, product_ba] at eq2
    have hce : a * e + b * c = 0 := by
      have h := congrArg (coordinate (k := k) (d := true) 8) eq1
      change coordinate 8 ((a * c) • word 7 + (a * e + b * c) • word 8) =
        coordinate 8 ((l * l) • word 7) at h
      simpa using h
    have hca : c * a = 0 := by
      have h := congrArg (coordinate (k := k) (d := true) 9) eq2
      change coordinate 9 ((c * a + c * b + e * a) • word 9) = coordinate 9 0 at h
      simpa [add_assoc, mul_comm c b, mul_comm e a, add_comm (b * c) (a * e), hce] using h
    have hl : l * l = 0 := by
      have h := congrArg (coordinate (k := k) (d := true) 7) eq1
      change coordinate 7 ((a * c) • word 7 + (a * e + b * c) • word 8) =
        coordinate 7 ((l * l) • word 7) at h
      simpa [mul_comm a c, hca, eq_comm] using h
    apply gcs2
    rw [hc, square_c, hl]
    exact zero_smul k (qC (k := k) (d := true) ^ 2)

end Obstruction

open CategoryTheory CategoryTheory.Limits

section Recovery
variable {k : Type u} [Field k]

private theorem indecomp_of_idempotents {R M : Type u} [Ring R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Nontrivial M]
    (h : ∀ f : Module.End R M, f * f = f → f = 0 ∨ f = 1) :
    Indecomposable (FGModuleCat.of R M).obj := by
  let X := (FGModuleCat.of R M).obj
  constructor
  · intro hz
    have he := (IsZero.iff_id_eq_zero X).mp hz
    obtain ⟨x, y, hxy⟩ := exists_pair_ne M
    exact hxy ((congrArg (fun f : X ⟶ X => f.hom x) he).trans
      (congrArg (fun f : X ⟶ X => f.hom y) he).symm)
  · intro Y Z a
    let p : ModuleCat.of R M ⟶ Y := a.hom ≫ biprod.fst
    let i : Y ⟶ ModuleCat.of R M := biprod.inl ≫ a.inv
    have hip : i ≫ p = 𝟙 Y := by simp [i, p, Category.assoc]
    obtain hzero | hone := h (p ≫ i).hom (by
      change ((p ≫ i) ≫ (p ≫ i)).hom = (p ≫ i).hom
      rw [Category.assoc p i, ← Category.assoc i, hip, Category.id_comp])
    · left
      rw [IsZero.iff_id_eq_zero]
      have hz : p ≫ i = 0 := ModuleCat.hom_ext hzero
      calc
        𝟙 Y = (i ≫ p) ≫ (i ≫ p) := by simp [hip]
        _ = i ≫ (p ≫ i) ≫ p := by simp only [Category.assoc]
        _ = 0 := by rw [hz]; simp
    · right
      rw [IsZero.iff_id_eq_zero]
      have he : p ≫ i = 𝟙 _ := ModuleCat.hom_ext hone
      have hzero' : a.hom ≫ biprod.snd = 0 := by
        calc
          _ = (p ≫ i) ≫ a.hom ≫ biprod.snd := by rw [he, Category.id_comp]
          _ = 0 := by simp [p, i, Category.assoc]
      calc
        𝟙 Z = (biprod.inr ≫ a.inv) ≫ (a.hom ≫ biprod.snd) := by simp
        _ = 0 := by rw [hzero', comp_zero]

private theorem split_indec {R M : Type u} [Ring R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] (h : Indecomposable (FGModuleCat.of R M).obj) :
    ∃ (s : M →ₗ[R] AuslanderModule R) (r : AuslanderModule R →ₗ[R] M),
      r.comp s = LinearMap.id := by
  classical
  let i : Quotient (indecomposableSetoid R) := Quotient.mk _ ⟨FGModuleCat.of R M, h⟩
  obtain ⟨e⟩ : Nonempty (representative R i ≃ₗ[R] M) :=
    Quotient.exact (Quotient.out_eq i)
  let s := (DirectSum.lof R _ (fun j => ↥(representative R j)) i).comp e.symm.toLinearMap
  let r := e.toLinearMap.comp (DirectSum.component R _ (fun j => ↥(representative R j)) i)
  refine ⟨s, r, ?_⟩
  apply LinearMap.ext
  intro x
  simp only [s, r, LinearMap.comp_apply, LinearEquiv.coe_coe, DirectSum.component.lof_self, LinearEquiv.apply_symm_apply, LinearMap.id_apply]

private abbrev projModule {R : Type u} [Ring R] (e : R) :=
  LinearMap.range (LinearMap.mulRight R e)

private theorem proj_eq {R : Type u} [Ring R] {e : R} (he : e * e = e)
    (x : projModule e) : (x : R) * e = x := by
  obtain ⟨y, hy⟩ := x.property
  change y * e = (x : R) at hy
  rw [← hy, mul_assoc, he]

private theorem proj_indec {R : Type u} [Ring R] {e : R} (he : e * e = e) (hne : e ≠ 0)
    (hn : ∀ x : R, e * x = x → x * e = x → x * x = x → x = 0 ∨ x = e) :
    Indecomposable (FGModuleCat.of R (projModule e)).obj := by
  let ee : projModule e := ⟨e, ⟨1, one_mul e⟩⟩
  letI : Nontrivial (projModule e) := ⟨⟨ee, 0, fun h => hne (congrArg Subtype.val h)⟩⟩
  apply indecomp_of_idempotents
  intro f hf
  let y := (f ee : R)
  have hfe (x : projModule e) : (f x : R) = (x : R) * y := by
    have heq : (x : R) • ee = x := Subtype.ext (proj_eq he x)
    conv_lhs => rw [← heq, map_smul]
    rfl
  have hy1 : e * y = y := (hfe ee).symm
  have hy2 : y * e = y := proj_eq he (f ee)
  have hy3 : y * y = y := by
    rw [← hfe (f ee)]
    exact congrArg (fun g : Module.End R (projModule e) => (g ee : R)) hf
  obtain hy | hy := hn y hy1 hy2 hy3
  · left
    ext x
    exact (hfe x).trans (by simp [hy])
  · right
    ext x
    rw [hfe, hy]
    exact proj_eq he x

private theorem simple_section {R : Type u} [Ring R] [Algebra k R] (χ : R →ₐ[k] k) :
    letI := Module.compHom k χ.toRingHom
    ∃ s : k →ₗ[R] AuslanderModule R, Function.Injective s := by
  letI := Module.compHom k χ.toRingHom
  let p : R →ₗ[R] k :=
    { toFun := χ
      map_add' := map_add χ
      map_smul' := fun a x => map_mul χ a x }
  have hp : Function.Surjective p := fun x => ⟨algebraMap k R x, χ.commutes x⟩
  letI : Module.Finite R k := Module.Finite.of_surjective p hp
  have hi : Indecomposable (FGModuleCat.of R k).obj := by
    apply indecomp_of_idempotents
    intro f hf
    have hfx (x : k) : f x = x * f 1 := by
      have hsm (y : k) : (algebraMap k R x) • y = x * y := by
        change χ (algebraMap k R x) * y = _
        rw [χ.commutes]
        rfl
      rw [← hsm, ← map_smul, hsm, mul_one]
    have hf1 : f 1 * f 1 = f 1 := by
      rw [← hfx (f 1)]
      exact congrArg (fun g : Module.End R k => g 1) hf
    obtain hz | ho := mul_eq_zero.mp (show f 1 * (f 1 - 1) = 0 by rw [mul_sub, hf1, mul_one, sub_self])
    · exact Or.inl (LinearMap.ext fun x => by rw [hfx x, hz, mul_zero]; rfl)
    · exact Or.inr (LinearMap.ext fun x => by rw [hfx x, sub_eq_zero.mp ho, mul_one]; rfl)
  obtain ⟨s, r, h⟩ := split_indec hi
  refine ⟨s, fun x y hxy => ?_⟩
  have hr (z : k) : r (s z) = z := congrArg (fun f : k →ₗ[R] k => f z) h
  rw [← hr x, ← hr y, hxy]

private def FaithfulIdem {B : Type*} [Ring B] (f : B) : Prop :=
  ∀ x : B, (∀ y : B, x * y * f = 0) → x = 0

private structure SplitReg (R : Type u) [Ring R] where
  s : R →ₗ[R] AuslanderModule R
  r : AuslanderModule R →ₗ[R] R
  split : ∀ x, r (s x) = x

private def SplitReg.idem {R : Type u} [Ring R] (p : SplitReg R) : AuslanderAlgebra R :=
  p.s.comp p.r

private theorem SplitReg.faithful {R : Type u} [Ring R] (p : SplitReg R) :
    FaithfulIdem p.idem := by
  intro z hz
  apply LinearMap.ext
  intro x
  let y := (LinearMap.toSpanSingleton R (AuslanderModule R) x).comp p.r
  have h := congrArg (fun a : AuslanderAlgebra R => a (p.s 1)) (hz y)
  simpa [SplitReg.idem, Module.End.mul_apply, y, p.split] using h

private theorem FaithfulIdem.map {B D : Type*} [Ring B] [Ring D] (e : B ≃+* D) {f : B}
    (h : FaithfulIdem f) : FaithfulIdem (e f) := by
  intro x hx
  apply e.symm.injective
  rw [map_zero]
  apply h
  intro y
  apply e.injective
  simpa using hx (e y)

set_option maxHeartbeats 600000 in
private theorem split_faithful {R : Type u} [Ring R] [Algebra k R]
    (p : SplitReg R) (χ : Bool → R →ₐ[k] k) (e : Bool → R)
    (he : ∀ v w, χ v (e w) = if v = w then 1 else 0)
    (hu : ∀ x : R, χ false x ≠ 0 → χ true x ≠ 0 → IsUnit x)
    (f : AuslanderAlgebra R) (hf : f * f = f) (hF : FaithfulIdem f) :
    ∃ q : SplitReg R, (∀ x, f (q.s x) = q.s x) ∧ (∀ x, q.r (f x) = q.r x) := by
  classical
  have detect (v : Bool) : ∃ (g : AuslanderAlgebra R) (x : AuslanderModule R),
      χ v (p.r (g (f x))) ≠ 0 := by
    letI := Module.compHom k (χ v).toRingHom
    obtain ⟨s, hs⟩ := simple_section (χ v)
    let t : R →ₗ[R] k := ⟨⟨χ v, map_add _⟩, fun a b => map_mul (χ v) a b⟩
    let z : AuslanderAlgebra R := s.comp (t.comp p.r)
    by_contra! hh
    have hz : z = 0 := hF z fun g => by
      apply LinearMap.ext
      intro x
      change s (χ v (p.r (g (f x)))) = 0
      rw [hh, map_zero]
    have bad := congrArg (fun a : AuslanderAlgebra R => a (p.s 1)) hz
    change s (χ v (p.r (p.s 1))) = 0 at bad
    have hb : s 1 = s 0 := by simpa only [p.split, map_one, map_zero] using bad
    exact one_ne_zero (hs hb)
  obtain ⟨g0, x0, h0⟩ := detect false
  obtain ⟨g1, x1, h1⟩ := detect true
  let s := LinearMap.toSpanSingleton R (AuslanderModule R) (e false • f x0 + e true • f x1)
  let r : AuslanderModule R →ₗ[R] R :=
    (LinearMap.mulRight R (e false)).comp (p.r.comp (g0.comp f)) +
    (LinearMap.mulRight R (e true)).comp (p.r.comp (g1.comp f))
  have f_id (x) : f (f x) = f x := congrArg (fun a : AuslanderAlgebra R => a x) hf
  have hs (x) : f (s x) = s x := by simp [s, f_id]
  have hr (x) : r (f x) = r x := by simp [r, f_id]
  have hc0 : χ false (r (s 1)) ≠ 0 := by
    simpa [r, s, map_add, map_smul, map_mul, he, f_id] using h0
  have hc1 : χ true (r (s 1)) ≠ 0 := by
    simpa [r, s, map_add, map_smul, map_mul, he, f_id] using h1
  obtain ⟨u, hu'⟩ := hu _ hc0 hc1
  let r' := (LinearMap.mulRight R (↑u⁻¹ : R)).comp r
  have hsplit (x : R) : r' (s x) = x := by
    have hxs : r (s x) = x * r (s 1) := by
      have h : s x = x • s 1 := by rw [← s.map_smul, smul_eq_mul, mul_one]
      rw [h, map_smul]
      rfl
    change r (s x) * (↑u⁻¹ : R) = x
    rw [hxs, ← hu', mul_assoc, u.mul_inv, mul_one]
  exact ⟨⟨s, r', hsplit⟩, hs, fun x => by simp only [r', LinearMap.comp_apply, hr]⟩

end Recovery

section RegularSummand
variable {k : Type u} [Field k] [CharP k 2] {d : Bool}

set_option maxHeartbeats 600000 in
private theorem projective_splits (v : Bool) :
    ∃ (s : projModule (vertex (k := k) (d := d) v) →ₗ[Q k d] AuslanderModule (Q k d))
      (r : AuslanderModule (Q k d) →ₗ[Q k d] projModule (vertex v)), r.comp s = LinearMap.id := by
  apply split_indec
  apply proj_indec (vertex_idem v)
  · intro h
    have h' := congrArg (character (k := k) d v) h
    simpa using h'
  · intro x hleft hright hx
    have hz : character d (!v) x = 0 := by
      have he := congrArg (character (k := k) d (!v)) hleft
      cases v <;> simpa only [map_mul, vertex_char, Bool.not_true, Bool.not_false,
        Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, zero_mul] using he.symm
    have hc : character d v x = 0 ∨ character d v x = 1 := by
      have he := congrArg (character (k := k) d v) hx
      have hh : character d v x * (character d v x - 1) = 0 := by
        rwa [mul_sub, mul_one, ← map_mul, sub_eq_zero]
      exact (mul_eq_zero.mp hh).imp id sub_eq_zero.mp
    rcases hc with h | h
    · left
      have hn : IsNilpotent x := by
        cases v
        · exact nil_of_chars x h hz
        · exact nil_of_chars x hz h
      exact hn.eq_zero_of_isIdempotentElem hx
    · right
      have hself : character d v (vertex v - x) = 0 := by
        rw [map_sub, vertex_char, if_pos rfl, h, sub_self]
      have hother : character d (!v) (vertex v - x) = 0 := by
        have hne : (!v) ≠ v := by cases v <;> decide
        rw [map_sub, vertex_char, if_neg hne, hz, sub_self]
      have hn : IsNilpotent (vertex v - x) := by
        cases v
        · exact nil_of_chars _ hself hother
        · exact nil_of_chars _ hother hself
      have hsub : (vertex v - x) * (vertex v - x) = vertex v - x := by
        simp only [mul_sub, sub_mul, vertex_idem, hleft, hright, hx, sub_self, sub_zero]
      exact (sub_eq_zero.mp (hn.eq_zero_of_isIdempotentElem hsub)).symm

set_option maxHeartbeats 1000000 in
private theorem regular_splits : Nonempty (SplitReg (Q k d)) := by
  let R := Q k d
  let v0 : R := vertex false
  let v1 : R := vertex true
  obtain ⟨s0, r0, h0⟩ := projective_splits (k := k) (d := d) false
  obtain ⟨s1, r1, h1⟩ := projective_splits (k := k) (d := d) true
  let e0 : projModule v0 := ⟨v0, ⟨1, one_mul v0⟩⟩
  let e1 : projModule v1 := ⟨v1, ⟨1, one_mul v1⟩⟩
  let x0 := s0 e0
  let x1 := s1 e1
  let p0 : AuslanderModule R →ₗ[R] R := (projModule v0).subtype.comp r0
  let p1 : AuslanderModule R →ₗ[R] R := (projModule v1).subtype.comp r1
  have hx0 : v0 • x0 = x0 := by
    rw [← s0.map_smul]
    exact congrArg s0 (Subtype.ext (vertex_idem false))
  have hx1 : v1 • x1 = x1 := by
    rw [← s1.map_smul]
    exact congrArg s1 (Subtype.ext (vertex_idem true))
  have h00 : p0 x0 = v0 :=
    congrArg (fun f : projModule v0 →ₗ[R] projModule v0 => (f e0 : R)) h0
  have h11 : p1 x1 = v1 :=
    congrArg (fun f : projModule v1 →ₗ[R] projModule v1 => (f e1 : R)) h1
  have h0all (x : AuslanderModule R) : character d true (p0 x) = 0 := by
    have h := congrArg (character (k := k) d true) (proj_eq (vertex_idem false) (r0 x))
    change character d true (↑(r0 x) : R) = 0
    simpa only [map_mul, vertex_char, Bool.true_eq_false, ↓reduceIte, mul_zero] using h.symm
  have h1all (x : AuslanderModule R) : character d false (p1 x) = 0 := by
    have h := congrArg (character (k := k) d false) (proj_eq (vertex_idem true) (r1 x))
    change character d false (↑(r1 x) : R) = 0
    simpa only [map_mul, vertex_char, Bool.false_eq_true, ↓reduceIte, mul_zero] using h.symm
  have h01 : character d false (p0 x1) = 0 := by
    have h := congrArg (fun x => character d false (p0 x)) hx1
    simpa only [map_smul, smul_eq_mul, map_mul, vertex_char, v1, Bool.false_eq_true, ↓reduceIte, zero_mul] using h.symm
  have h10 : character d true (p1 x0) = 0 := by
    have h := congrArg (fun x => character d true (p1 x)) hx0
    simpa only [map_smul, smul_eq_mul, map_mul, vertex_char, v0, Bool.true_eq_false, ↓reduceIte, zero_mul] using h.symm
  let x := x0 + x1
  let p := p0 + p1
  have hval0 : character d false (p x) = 1 := by
    simp only [p, x, LinearMap.add_apply, map_add, h1all, add_zero, h00, h01, v0, vertex_char, ↓reduceIte]
  have hval1 : character d true (p x) = 1 := by
    simp only [p, x, LinearMap.add_apply, map_add, h0all, zero_add, h11, h10, v1, vertex_char, ↓reduceIte]
  obtain ⟨u, hu⟩ := unit_of_chars (p x) (fun hz => one_ne_zero (hval0.symm.trans hz)) (fun hz => one_ne_zero (hval1.symm.trans hz))
  refine ⟨⟨LinearMap.toSpanSingleton R _ x, (LinearMap.mulRight R (↑u⁻¹ : R)).comp p, ?_⟩⟩
  intro y
  change p (y • x) * (↑u⁻¹ : R) = y
  rw [map_smul, smul_eq_mul, ← hu, mul_assoc, u.mul_inv, mul_one]

end RegularSummand

section RingRecovery
variable {R S : Type u} [Ring R] [Ring S] {k : Type u} [Field k] [Algebra k R] [Algebra k S]

private def SplitReg.lift (p : SplitReg R) (x : R) : AuslanderAlgebra R :=
  p.s.comp ((LinearMap.mulRight R x).comp p.r)

private def SplitReg.eval (p : SplitReg R) (g : AuslanderAlgebra R) : R := p.r (g (p.s 1))

@[simp] private theorem SplitReg.lift_apply (p : SplitReg R) (x : R) (y : AuslanderModule R) :
    p.lift x y = p.s (p.r y * x) := rfl

private theorem SplitReg.eval_lift (p : SplitReg R) (x : R) : p.eval (p.lift x) = x := by
  simp only [SplitReg.eval, SplitReg.lift_apply, p.split, one_mul]

private theorem SplitReg.lift_eval (p : SplitReg R) (g : AuslanderAlgebra R)
    (h : p.idem * g * p.idem = g) : p.lift (p.eval g) = g := by
  apply LinearMap.ext
  intro x
  have hs (y : R) : p.s y = y • p.s 1 := by
    rw [← p.s.map_smul, smul_eq_mul, mul_one]
  rw [← congrArg (fun f : AuslanderAlgebra R => f x) h]
  change p.s (p.r x * p.r (g (p.s 1))) = p.s (p.r (g (p.s (p.r x))))
  rw [hs (p.r x), map_smul, map_smul, smul_eq_mul]

private theorem SplitReg.lift_mul (p : SplitReg R) (x y : R) : p.lift (x * y) = p.lift y * p.lift x := by
  apply LinearMap.ext
  intro z
  simp only [Module.End.mul_apply, SplitReg.lift_apply, p.split, mul_assoc]

private theorem SplitReg.lift_add (p : SplitReg R) (x y : R) : p.lift (x + y) = p.lift x + p.lift y := by
  apply LinearMap.ext
  intro z
  simp only [SplitReg.lift_apply, LinearMap.add_apply, mul_add, map_add]

private theorem aus_smul_apply (a : k) (f : AuslanderAlgebra R) (x : AuslanderModule R) :
    (a • f) x = (algebraMap k R a) • f x := rfl

private theorem SplitReg.lift_smul (p : SplitReg R) (a : k) (x : R) : p.lift (a • x) = a • p.lift x := by
  apply LinearMap.ext
  intro z
  rw [aus_smul_apply]
  change p.s (p.r z * (a • x)) = (algebraMap k R a) • p.s (p.r z * x)
  rw [mul_smul_comm, Algebra.smul_def]
  exact p.s.map_smul (algebraMap k R a) (p.r z * x)

private theorem SplitReg.idem_square (p : SplitReg R) : p.idem * p.idem = p.idem := by
  apply LinearMap.ext
  intro z
  simp only [SplitReg.idem, Module.End.mul_apply, LinearMap.comp_apply, p.split]

private theorem SplitReg.lift_supported (q : SplitReg S) (f : AuslanderAlgebra S)
    (hs : ∀ x, f (q.s x) = q.s x) (hr : ∀ x, q.r (f x) = q.r x) (x : S) :
    f * q.lift x * f = q.lift x := by
  apply LinearMap.ext
  intro z
  simp only [Module.End.mul_apply, SplitReg.lift_apply, hs, hr]

private def transferLinear (p : SplitReg R) (q : SplitReg S)
    (φ : AuslanderAlgebra R ≃ₐ[k] AuslanderAlgebra S) : S →ₗ[k] R where
  toFun x := p.eval (φ.symm (q.lift x))
  map_add' x y := by
    simp only [SplitReg.lift_add, map_add, SplitReg.eval, LinearMap.add_apply]
  map_smul' a x := by
    change p.eval (φ.symm (q.lift (a • x))) = a • p.eval (φ.symm (q.lift x))
    rw [q.lift_smul, map_smul]
    change p.r ((a • φ.symm (q.lift x)) (p.s 1)) = _
    rw [aus_smul_apply, p.r.map_smul]
    exact (Algebra.smul_def a _).symm

private theorem transfer_lift (p : SplitReg R) (q : SplitReg S)
    (φ : AuslanderAlgebra R ≃ₐ[k] AuslanderAlgebra S)
    (hs : ∀ x, φ p.idem (q.s x) = q.s x)
    (hr : ∀ x, q.r (φ p.idem x) = q.r x) (x : S) :
    p.lift (transferLinear p q φ x) = φ.symm (q.lift x) := by
  apply p.lift_eval
  apply φ.injective
  simp only [map_mul, AlgEquiv.apply_symm_apply]
  exact q.lift_supported _ hs hr x

private theorem transfer_inj (p : SplitReg R) (q : SplitReg S)
    (φ : AuslanderAlgebra R ≃ₐ[k] AuslanderAlgebra S)
    (hs : ∀ x, φ p.idem (q.s x) = q.s x)
    (hr : ∀ x, q.r (φ p.idem x) = q.r x) :
    Function.Injective (transferLinear p q φ) := by
  intro x y h
  have hh := congrArg p.lift h
  rw [transfer_lift _ _ _ hs hr, transfer_lift _ _ _ hs hr] at hh
  have he := congrArg q.eval (φ.symm.injective hh)
  simpa only [q.eval_lift] using he

private theorem transfer_mul (p : SplitReg R) (q : SplitReg S)
    (φ : AuslanderAlgebra R ≃ₐ[k] AuslanderAlgebra S)
    (hs : ∀ x, φ p.idem (q.s x) = q.s x)
    (hr : ∀ x, q.r (φ p.idem x) = q.r x) (x y : S) :
    transferLinear p q φ (x * y) = transferLinear p q φ x * transferLinear p q φ y := by
  apply Function.LeftInverse.injective p.eval_lift
  rw [p.lift_mul, transfer_lift _ _ _ hs hr, transfer_lift _ _ _ hs hr, transfer_lift _ _ _ hs hr,
    q.lift_mul, map_mul]

end RingRecovery

private theorem recover {k : Type u} [Field k] [CharP k 2]
    (φ : AuslanderAlgebra (Q k false) ≃ₐ[k] AuslanderAlgebra (Q k true)) :
    Nonempty (Q k false ≃ₐ[k] Q k true) := by
  obtain ⟨p⟩ := regular_splits (k := k) (d := false)
  obtain ⟨q⟩ := regular_splits (k := k) (d := true)
  obtain ⟨r, hs, hr⟩ := split_faithful q (character true) vertex vertex_char unit_of_chars
    (φ p.idem) (by rw [← map_mul, p.idem_square]) (p.faithful.map φ.toRingEquiv)
  let f := transferLinear p r φ
  have hinj := transfer_inj p r φ hs hr
  have hm := transfer_mul p r φ hs hr
  letI : Module.Finite k (Q k false) := Module.Finite.of_surjective
    (wordEquiv (k := k) (d := false)).toLinearMap (wordEquiv (k := k) (d := false)).surjective
  have hdim : Module.finrank k (Q k true) = Module.finrank k (Q k false) :=
    (LinearEquiv.finrank_eq (wordEquiv (k := k) (d := true))).symm.trans
      (LinearEquiv.finrank_eq (wordEquiv (k := k) (d := false)))
  let e := LinearEquiv.ofInjectiveOfFinrankEq f hinj hdim
  have he_mul (x y : Q k true) : e (x * y) = e x * e y := hm x y
  have he_one : e 1 = 1 := by
    obtain ⟨x, hx⟩ := e.surjective 1
    simpa only [one_mul, hx, mul_one] using (he_mul 1 x).symm
  exact ⟨(AlgEquiv.ofLinearEquiv e he_one he_mul).symm⟩

end
end OMA.Mo333761

theorem OMA.solution : type_of% @OMA.S_mo_333761.main := by
  intro k _ _ h
  obtain ⟨φ⟩ := h
  exact OMA.Mo333761.no_base_iso (OMA.Mo333761.recover φ)
