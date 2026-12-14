import OMAStatements.S_mo_72739

/-!
Crux (the colon propagation step).
For every infinite field K, n : ℕ, S K n-module M with additive grading
G : ℤ → AddSubgroup M and a direct sum decomposition, assume that for each
d : ℕ, e : ℤ, p : S K n and x : M, if p is homogeneous of degree d and x
belongs to G e, then p • x belongs to G ((d : ℤ) + e).
For every m : ℤ with BoundedPresentation G m, every j : ℕ and every
h : Fin j → S K n such that
* each h i is homogeneous of degree one,
* each y : M in G (m + 1) is a sum ∑ i, h i • u i for some u : Fin j → G m,
* for each i : Fin j and y : M in G (m + 1), membership of h i • y in
  PreviousMultiples h i implies membership of y in PreviousMultiples h i,
then for each i : Fin j, each q : ℤ with m + 1 ≤ q, and each x : M in G q,
membership of h i • x in PreviousMultiples h i implies membership of x
in PreviousMultiples h i.

The induction runs backwards through the prefixes. Its invariant includes
exactness of the coordinate Koszul differential on the quotient in every
coefficient degree greater than m, simultaneously in all chain degrees.
The one-step argument below uses the presentation only through exactness
in chain degrees zero and one.
-/

open OMA.S_mo_72739
open scoped BigOperators DirectSum

namespace OMA.MO72739

variable {R : Type*} [CommRing R]
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
  [Module R A] [Module R B]

private def ModEq (U : Submodule R A) (x y : A) : Prop := x - y ∈ U

private theorem mod_refl (U : Submodule R A) (x : A) : ModEq U x x := by
  simp [ModEq]

private theorem mod_zero {U : Submodule R A} {x : A} : ModEq U x 0 ↔ x ∈ U := by
  simp [ModEq]

private theorem mod_symm {U : Submodule R A} {x y : A} (h : ModEq U x y) :
    ModEq U y x := by
  change y - x ∈ U
  rw [← neg_sub]
  exact U.neg_mem h

private theorem mod_trans {U : Submodule R A} {x y z : A}
    (h : ModEq U x y) (g : ModEq U y z) : ModEq U x z := by
  change x - z ∈ U
  rw [← sub_add_sub_cancel x y z]
  exact U.add_mem h g

private theorem mod_map {U : Submodule R A} {V : Submodule R B}
    (f : A →ₗ[R] B) (hf : ∀ v ∈ U, f v ∈ V) {x y : A}
    (h : ModEq U x y) : ModEq V (f x) (f y) := by
  simpa only [ModEq, map_sub] using hf (x - y) h

private theorem mod_smul {U : Submodule R A} (r : R) {x y : A}
    (h : ModEq U x y) : ModEq U (r • x) (r • y) := by
  simpa only [ModEq, smul_sub] using U.smul_mem r h

private theorem mod_add {U : Submodule R A} {a b c d : A}
    (h : ModEq U a b) (g : ModEq U c d) : ModEq U (a + c) (b + d) := by
  change (a + c) - (b + d) ∈ U
  convert U.add_mem h g using 1 <;> abel

private theorem mod_substitute {U : Submodule R A} {x y z : A}
    (h : ModEq U (x - y) z) : ModEq U x (y + z) := by
  change x - (y + z) ∈ U
  simpa only [ModEq, sub_sub] using h

-- Exactness is measured in the coefficient grading, uniformly over the exterior degrees.
private def ExactAbove (H : ℤ → AddSubgroup B) (m : ℤ) (D : B →ₗ[R] B)
    (U : Submodule R B) : Prop :=
  ∀ q : ℤ, m < q → ∀ x ∈ H q, D x ∈ U →
    ∃ y ∈ H (q - 1), ModEq U x (D y)

-- Descend from the quotient by the next form, using the degree-zero and degree-one boundary lifts.
private theorem koszul_step
    (G : ℤ → AddSubgroup A) (H : ℤ → AddSubgroup B) (m : ℤ)
    (L : Submodule R A) (P Q : Submodule R B) (h : R)
    (D E : B →ₗ[R] B) (ι : A →ₗ[R] B) (first : Set B)
    (hD : ∀ q : ℤ, ∀ x ∈ H q, D x ∈ H (q + 1))
    (hE : ∀ q : ℤ, ∀ x ∈ H q, E x ∈ H q)
    (hDD : ∀ x, D (D x) = 0)
    (hDE : ∀ x, D (E x) + E (D x) = h • x)
    (hDP : ∀ x ∈ P, D x ∈ P) (hEP : ∀ x ∈ P, E x ∈ P)
    (hPQ : P ≤ Q) (hhQ : ∀ y, h • y ∈ Q)
    (hdivide : ∀ q : ℤ, ∀ x ∈ H q, x ∈ Q →
      ∃ y ∈ H (q - 1), ModEq P x (h • y))
    (hι : ∀ x, ι x ∈ P ↔ x ∈ L)
    (hpointwise : ∀ q : ℤ,
      (∀ x ∈ G q, h • x ∈ L → x ∈ L) →
      ∀ y ∈ H q, h • y ∈ P → y ∈ P)
    (hzero : ∀ q : ℤ, m < q → ∀ x ∈ G q,
      ∃ y ∈ H (q - 1), y ∈ first ∧ ModEq P (D y) (ι x))
    (hfirst : ∀ q : ℤ, m < q → ∀ y ∈ H q, y ∈ first → D y ∈ P →
      ∃ z ∈ H (q - 1), ModEq P (D z) y)
    (hsmul : ∀ q : ℤ, ∀ y ∈ H q, h • y ∈ H (q + 1))
    (hsmulFirst : ∀ y ∈ first, h • y ∈ first)
    (hbase : ∀ x ∈ G (m + 1), h • x ∈ L → x ∈ L)
    (hquot : ExactAbove H m D Q) :
    (∀ q : ℤ, m < q → ∀ x ∈ G q, h • x ∈ L → x ∈ L) ∧
      ExactAbove H m D P := by
  have hinj : ∀ a : ℕ, ∀ x ∈ G (m + 1 + a), h • x ∈ L → x ∈ L := by
    intro a
    induction a with
    | zero => simpa using hbase
    | succ a ih =>
      let q : ℤ := m + 1 + a
      have ha : m + 1 + (↑(a + 1) : ℤ) = q + 1 := by
        simp [q, Nat.cast_add, add_assoc]
      rw [ha]
      intro x hx hhx
      obtain ⟨y, hy, hyfirst, hyD⟩ := hzero (q + 1) (by dsimp [q]; omega) x hx
      have hyq : y ∈ H q := by simpa using hy
      have hcycle : D (h • y) ∈ P := by
        apply mod_zero.mp
        have hh := mod_smul h hyD
        rw [← map_smul, ← map_smul] at hh
        exact mod_trans hh (mod_zero.mpr ((hι _).mpr hhx))
      obtain ⟨z, hz, hzD⟩ := hfirst (q + 1) (by dsimp [q]; omega)
        (h • y) (hsmul q y hyq) (hsmulFirst y hyfirst) hcycle
      have hzq : z ∈ H q := by simpa using hz
      have hzcycle : D z ∈ Q := by
        have hh := Q.add_mem (hPQ hzD) (hhQ y)
        simpa only [sub_add_cancel] using hh
      obtain ⟨v, hv, hvD⟩ := hquot q (by dsimp [q]; omega) z hzq hzcycle
      obtain ⟨w, hw, hwD⟩ := hdivide q (z - D v)
        ((H q).sub_mem hzq (by simpa using hD (q - 1) v hv)) hvD
      have hzmod : ModEq P z (D v + h • w) := mod_substitute hwD
      have hzDmod : ModEq P (D z) (h • D w) := by
        simpa only [map_add, map_smul, hDD, zero_add] using mod_map D hDP hzmod
      have hyw : ModEq P (h • y) (h • D w) := mod_trans (mod_symm hzD) hzDmod
      have hyw' : h • (y - D w) ∈ P := by simpa only [ModEq, smul_sub] using hyw
      have hyw0 : y - D w ∈ P := hpointwise q ih (y - D w)
        ((H q).sub_mem hyq (by simpa using hD (q - 1) w hw)) hyw'
      have hyP : D y ∈ P := by
        have hh := mod_map D hDP (show ModEq P y (D w) from hyw0)
        simpa only [hDD, mod_zero] using hh
      exact (hι x).mp (mod_zero.mp (mod_trans (mod_symm hyD) (mod_zero.mpr hyP)))
  have hall : ∀ q : ℤ, m < q → ∀ x ∈ G q, h • x ∈ L → x ∈ L := by
    intro q hq
    have he : m + 1 + ↑(q - (m + 1)).toNat = q := by omega
    simpa only [he] using hinj (q - (m + 1)).toNat
  refine ⟨hall, ?_⟩
  intro q hq x hx hxD
  obtain ⟨y, hy, hyD⟩ := hquot q hq x hx (hPQ hxD)
  obtain ⟨z, hz, hzmod⟩ := hdivide q (x - D y)
    ((H q).sub_mem hx (by simpa using hD (q - 1) y hy)) hyD
  have hxmod := mod_substitute hzmod
  have hDz : h • D z ∈ P := by
    have hh := mod_map D hDP hxmod
    rw [map_add, hDD, zero_add, map_smul] at hh
    exact mod_zero.mp (mod_trans (mod_symm hh) (mod_zero.mpr hxD))
  have hDzP : D z ∈ P := hpointwise q (hall q hq) (D z)
    (by simpa using hD (q - 1) z hz) hDz
  have hzE : ModEq P (h • z) (D (E z)) := by
    rw [← hDE]
    simpa only [ModEq, add_sub_cancel_left] using hEP (D z) hDzP
  refine ⟨y + E z, (H _).add_mem hy (hE _ _ hz), ?_⟩
  rw [map_add]
  exact mod_trans hxmod (mod_add (mod_refl P (D y)) hzE)

-- A Boolean mask indexes a wedge of coordinate basis vectors in the total Koszul module.
private abbrev Cell (r : ℕ) (A : Type*) := (Fin r → Bool) → A

private def branch {r : ℕ} (b : Bool) : Cell (r + 1) A →ₗ[R] Cell r A where
  toFun z := fun s => z (Fin.cons b s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def join {r : ℕ} : Cell r A × Cell r A →ₗ[R] Cell (r + 1) A where
  toFun z := fun s => if s 0 then z.2 (Fin.tail s) else z.1 (Fin.tail s)
  map_add' z w := by
    funext s
    cases h : s 0 <;> simp [h]
  map_smul' a z := by
    funext s
    cases h : s 0 <;> simp [h]

@[simp] private theorem branch_join_false {r : ℕ} (a b : Cell r A) :
    branch (R := R) false (join (R := R) (a,b)) = a := by
  funext s
  simp [branch, join]

@[simp] private theorem branch_join_true {r : ℕ} (a b : Cell r A) :
    branch (R := R) true (join (R := R) (a,b)) = b := by
  funext s
  simp [branch, join]

private theorem cell_ext {r : ℕ} {a b : Cell (r + 1) A}
    (hf : branch (R := R) false a = branch (R := R) false b)
    (ht : branch (R := R) true a = branch (R := R) true b) : a = b := by
  funext s
  have he := Fin.cons_self_tail s
  cases hs : s 0
  · rw [hs] at he
    rw [← he]
    exact congrFun hf _
  · rw [hs] at he
    rw [← he]
    exact congrFun ht _

private def differential : (r : ℕ) → (Fin r → R) → Cell r A →ₗ[R] Cell r A
  | 0, _ => 0
  | r + 1, x =>
    let d := differential r (Fin.tail x)
    join.comp (((d.comp (branch (R := R) false)) + x 0 • branch (R := R) true).prod
      (-(d.comp (branch (R := R) true))))

private theorem diff_succ {r : ℕ} (x : Fin (r + 1) → R) (z : Cell (r + 1) A) :
    differential (r + 1) x z =
      join (R := R) (differential r (Fin.tail x) (branch (R := R) false z) + x 0 • branch (R := R) true z,
        -differential r (Fin.tail x) (branch (R := R) true z)) := rfl

private def wedge : (r : ℕ) → Fin r → Cell r A →ₗ[R] Cell r A
  | 0, i => Fin.elim0 i
  | r + 1, i => Fin.cases
      (join.comp ((0 : Cell (r + 1) A →ₗ[R] Cell r A).prod (branch (R := R) false)))
      (fun j => join.comp (((wedge r j).comp (branch (R := R) false)).prod
        (-(wedge r j).comp (branch (R := R) true)))) i

private theorem wedge_zero {r : ℕ} (z : Cell (r + 1) A) :
    wedge (R := R) (r + 1) 0 z = join (R := R) (0, branch (R := R) false z) := rfl

private theorem wedge_succ {r : ℕ} (i : Fin r) (z : Cell (r + 1) A) :
    wedge (R := R) (r + 1) i.succ z =
      join (R := R) (wedge (R := R) r i (branch (R := R) false z),
        -wedge (R := R) r i (branch (R := R) true z)) := rfl

private theorem diff_sq (r : ℕ) (x : Fin r → R) (z : Cell r A) :
    differential r x (differential r x z) = 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    apply cell_ext (R := R)
    · simp only [diff_succ, branch_join_false, branch_join_true, map_add, map_smul,
        smul_neg, ih, zero_add, add_neg_cancel, map_zero]
    · simp only [diff_succ, branch_join_true, map_neg, ih, neg_zero, map_zero]

private theorem diff_wedge (r : ℕ) (x : Fin r → R) (i : Fin r) (z : Cell r A) :
    differential r x (wedge (R := R) r i z) +
      wedge (R := R) r i (differential r x z) = x i • z := by
  induction r with
  | zero => exact Fin.elim0 i
  | succ r ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · apply cell_ext (R := R)
      · simp only [map_add, map_smul, diff_succ, wedge_zero, branch_join_false,
          branch_join_true, map_zero, zero_add, add_zero]
      · simp only [map_add, map_smul, diff_succ, wedge_zero, branch_join_false,
          branch_join_true, neg_add_cancel_left]
    · apply cell_ext (R := R)
      · simp only [map_add, map_smul, diff_succ, wedge_succ, branch_join_false,
          branch_join_true, smul_neg, ← ih (Fin.tail x) i (branch (R := R) false z)]
        convert ih (Fin.tail x) i (branch (R := R) false z) using 1 <;> abel
      · simp only [map_add, map_smul, diff_succ, wedge_succ, branch_join_false,
          branch_join_true, map_neg, neg_neg, ← ih (Fin.tail x) i (branch (R := R) true z)]
        exact ih (Fin.tail x) i (branch (R := R) true z)

private def cellZero : (r : ℕ) → A →ₗ[R] Cell r A
  | 0 => LinearMap.pi (fun _ => LinearMap.id)
  | r + 1 => join.comp ((cellZero r).prod (0 : A →ₗ[R] Cell r A))

private def tailLin (r : ℕ) : (Fin (r + 1) → A) →ₗ[R] (Fin r → A) where
  toFun := Fin.tail
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def cellFirst : (r : ℕ) → (Fin r → A) →ₗ[R] Cell r A
  | 0 => 0
  | r + 1 => join.comp (((cellFirst r).comp (tailLin r)).prod
      ((cellZero r).comp (LinearMap.proj 0)))

private theorem cellZero_succ {r : ℕ} (a : A) :
    cellZero (R := R) (r + 1) a = join (R := R) (cellZero (R := R) r a, 0) := rfl

private theorem cellFirst_succ {r : ℕ} (a : Fin (r + 1) → A) :
    cellFirst (R := R) (r + 1) a =
      join (R := R) (cellFirst (R := R) r (Fin.tail a), cellZero (R := R) r (a 0)) := rfl

private theorem eval_cellZero (r : ℕ) (a : A) :
    cellZero (R := R) r a (fun _ => false) = a := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change cellZero (R := R) r a (fun _ => false) = a
    exact ih

private theorem diff_cellZero (r : ℕ) (x : Fin r → R) (a : A) :
    differential r x (cellZero (R := R) r a) = 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    apply cell_ext (R := R)
    · simp only [diff_succ, cellZero_succ, branch_join_false, branch_join_true,
        map_zero, smul_zero, add_zero, ih]
    · simp only [diff_succ, cellZero_succ, branch_join_true, map_zero, neg_zero]

private theorem diff_cellFirst (r : ℕ) (x : Fin r → R) (a : Fin r → A) :
    differential r x (cellFirst (R := R) r a) =
      cellZero (R := R) r (∑ i, x i • a i) := by
  induction r with
  | zero => simp [differential, cellZero]
  | succ r ih =>
    apply cell_ext (R := R)
    · simp only [diff_succ, cellFirst_succ, cellZero_succ, branch_join_false,
        branch_join_true, ih, Fin.sum_univ_succ, map_add, map_smul]
      exact add_comm _ _
    · simp only [diff_succ, cellFirst_succ, cellZero_succ, branch_join_true,
        diff_cellZero, neg_zero]

private theorem cellZero_mem (r : ℕ) (U : AddSubgroup A) {a : A} (ha : a ∈ U) :
    ∀ s, cellZero (R := R) r a s ∈ U := by
  induction r with
  | zero => exact fun _ => ha
  | succ r ih =>
    intro s
    rw [cellZero_succ]
    change (if s 0 then 0 else cellZero (R := R) r a (Fin.tail s)) ∈ U
    split
    · exact U.zero_mem
    · exact ih _


private theorem cellFirst_mem (r : ℕ) (U : AddSubgroup A) {a : Fin r → A}
    (ha : ∀ i, a i ∈ U) : ∀ s, cellFirst (R := R) r a s ∈ U := by
  induction r with
  | zero => exact fun _ => U.zero_mem
  | succ r ih =>
    intro s
    rw [cellFirst_succ]
    change (if s 0 then cellZero (R := R) r (a 0) (Fin.tail s)
      else cellFirst (R := R) r (Fin.tail a) (Fin.tail s)) ∈ U
    cases hs : s 0
    · simp only [hs, Bool.false_eq_true, if_false]
      exact ih (a := Fin.tail a) (fun i => ha i.succ) (Fin.tail s)
    · simpa only [hs, if_true] using cellZero_mem (R := R) r U (ha 0) (Fin.tail s)

private theorem diff_mem (r : ℕ) (x : Fin r → R) (U V : AddSubgroup A)
    (h : ∀ i, ∀ a ∈ U, x i • a ∈ V)
    (z : Cell r A) (hz : ∀ s, z s ∈ U) :
    ∀ s, differential r x z s ∈ V := by
  induction r with
  | zero => exact fun _ => V.zero_mem
  | succ r ih =>
    intro s
    rw [diff_succ]
    change (if s 0 then -differential r (Fin.tail x) (branch (R := R) true z) (Fin.tail s)
      else differential r (Fin.tail x) (branch (R := R) false z) (Fin.tail s) +
        x 0 • z (Fin.cons true (Fin.tail s))) ∈ V
    cases hs : s 0
    · simp only [hs, Bool.false_eq_true, if_false]
      exact V.add_mem (ih _ (fun i => h i.succ) _ (fun a => hz _) _) (h 0 _ (hz _))
    · simp only [hs, if_true]
      exact V.neg_mem (ih _ (fun i => h i.succ) _ (fun a => hz _) _)

private theorem wedge_mem (r : ℕ) (i : Fin r) (U : AddSubgroup A)
    (z : Cell r A) (hz : ∀ s, z s ∈ U) : ∀ s, wedge (R := R) r i z s ∈ U := by
  induction r with
  | zero => exact Fin.elim0 i
  | succ r ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · intro s
      rw [wedge_zero]
      change (if s 0 then z (Fin.cons false (Fin.tail s)) else 0) ∈ U
      split
      · exact hz _
      · exact U.zero_mem
    · intro s
      rw [wedge_succ]
      change (if s 0 then -wedge (R := R) r i (branch (R := R) true z) (Fin.tail s)
        else wedge (R := R) r i (branch (R := R) false z) (Fin.tail s)) ∈ U
      split
      · exact U.neg_mem (ih i _ (fun _ => hz _) _)
      · exact ih i _ (fun _ => hz _) _

private theorem diff_map (r : ℕ) (x : Fin r → R) (f g : A →+ B)
    (hfg : ∀ i a, g (x i • a) = x i • f a) (z : Cell r A) (s : Fin r → Bool) :
    g (differential r x z s) = differential r x (fun t => f (z t)) s := by
  induction r with
  | zero => exact g.map_zero
  | succ r ih =>
    rw [diff_succ, diff_succ]
    cases hs : s 0
    · change g ((if s 0 then _ else _) : A) = (if s 0 then _ else _)
      simp only [hs, Bool.false_eq_true, if_false, Pi.add_apply, Pi.smul_apply,
        map_add, hfg]
      congr 1
      exact ih (Fin.tail x) (fun i => hfg i.succ) (branch (R := R) false z) (Fin.tail s)
    · change g ((if s 0 then _ else _) : A) = (if s 0 then _ else _)
      simp only [hs, if_true, Pi.neg_apply, map_neg]
      congr 1
      exact ih (Fin.tail x) (fun i => hfg i.succ) (branch (R := R) true z) (Fin.tail s)

private theorem zero_map (r : ℕ) (f : A →+ B) (a : A) (s : Fin r → Bool) :
    f (cellZero (R := R) r a s) = cellZero (R := R) r (f a) s := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [cellZero_succ, cellZero_succ]
    change f ((if s 0 then 0 else _) : A) = if s 0 then 0 else _
    cases hs : s 0
    · simpa only [hs, Bool.false_eq_true, if_false] using ih (Fin.tail s)
    · simp only [hs, if_true, map_zero]

private theorem first_map (r : ℕ) (f : A →+ B) (a : Fin r → A) (s : Fin r → Bool) :
    f (cellFirst (R := R) r a s) = cellFirst (R := R) r (fun i => f (a i)) s := by
  induction r with
  | zero => exact f.map_zero
  | succ r ih =>
    rw [cellFirst_succ, cellFirst_succ]
    change f ((if s 0 then _ else _) : A) = if s 0 then _ else _
    cases hs : s 0
    · simp only [hs, Bool.false_eq_true, if_false]
      exact ih (Fin.tail a) (Fin.tail s)
    · simp only [hs, if_true]
      exact zero_map (R := R) r f (a 0) (Fin.tail s)

private noncomputable def killVar {σ K : Type*} [DecidableEq σ] [Field K] (i : σ) :
    MvPolynomial σ K →+* MvPolynomial σ K :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun j => if j = i then 0 else MvPolynomial.X j)

private theorem killVar_X {σ K : Type*} [DecidableEq σ] [Field K]
    {i j : σ} (hij : j ≠ i) :
    killVar (K := K) i (MvPolynomial.X j) = MvPolynomial.X j := by
  simp [killVar, hij]

private theorem dvd_sub_killVar {σ K : Type*} [DecidableEq σ] [Field K]
    (i : σ) (f : MvPolynomial σ K) : MvPolynomial.X i ∣ f - killVar i f := by
  let I := Ideal.span ({MvPolynomial.X i} : Set (MvPolynomial σ K))
  let q := Ideal.Quotient.mk I
  have hq : q.comp (killVar i) = q := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [q, killVar]
    · intro j
      by_cases he : j = i
      · subst j
        have hmem : (MvPolynomial.X i : MvPolynomial σ K) ∈ I := Ideal.mem_span_singleton_self _
        simp [q, killVar, Ideal.Quotient.eq_zero_iff_mem.mpr hmem]
      · simp [q, killVar, he]
  apply Ideal.mem_span_singleton.mp
  change f - killVar i f ∈ I
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q (f - killVar i f) = 0
  rw [map_sub, show q (killVar i f) = q f from DFunLike.congr_fun hq f, sub_self]

-- Reduce a coordinate syzygy modulo the first variable, and lift the remaining syzygy by induction.
private theorem free_syzygy {σ K : Type*} [DecidableEq σ] [Field K]
    (r : ℕ) (i : Fin r ↪ σ) (a : Fin r → MvPolynomial σ K)
    (ha : ∑ j, MvPolynomial.X (i j) * a j = 0) :
    ∃ u : Cell r (MvPolynomial σ K),
      differential r (fun j => (MvPolynomial.X (i j) : MvPolynomial σ K)) u =
        cellFirst (R := MvPolynomial σ K) r a := by
  let R := MvPolynomial σ K
  induction r with
  | zero => exact ⟨0, rfl⟩
  | succ r ih =>
    let x : Fin (r + 1) → R := fun j => MvPolynomial.X (i j)
    let f := killVar (K := K) (i 0)
    let ij : Fin r ↪ σ := ⟨fun j => i j.succ, i.injective.comp (Fin.succ_injective r)⟩
    have hx (j : Fin r) : f (x j.succ) = x j.succ :=
      killVar_X (fun he => Fin.succ_ne_zero j (i.injective he))
    have hf : ∑ j : Fin r, MvPolynomial.X (ij j) * f (a j.succ) = 0 := by
      have hz := congrArg f ha
      rw [map_zero, Fin.sum_univ_succ, map_add, map_mul, map_sum] at hz
      have h0 : f (x 0) = 0 := by simp [f, x, killVar]
      change f (x 0) * f (a 0) + ∑ j : Fin r, f (x j.succ * a j.succ) = 0 at hz
      change (∑ j : Fin r, x j.succ * f (a j.succ)) = 0
      simpa only [h0, zero_mul, zero_add, map_mul, hx] using hz
    obtain ⟨u, hu⟩ := ih ij (fun j => f (a j.succ)) hf
    let d : Cell r R →ₗ[R] Cell r R := differential r (Fin.tail x)
    let b : Cell r R := cellFirst (R := R) r (Fin.tail a)
    let c : Cell r R := cellZero (R := R) r (a 0)
    have hb : d b + x 0 • c = 0 := by
      have hz : differential (r + 1) x (cellFirst (R := R) (r + 1) a) = 0 := by
        rw [diff_cellFirst]
        change cellZero (R := R) (r + 1) (∑ j, MvPolynomial.X (i j) * a j) = 0
        rw [ha, map_zero]
      have hb := congrArg (branch (R := R) false) hz
      simpa only [diff_succ, cellFirst_succ, branch_join_true, branch_join_false, map_zero] using hb
    choose v hv using fun s => dvd_sub_killVar (i 0) (b s)
    have hb' : b = d u + x 0 • v := by
      funext s
      have hs : d u s = f (b s) := by
        exact (congrFun hu s).trans (first_map (R := R) r f.toAddMonoidHom (Fin.tail a) s).symm
      change b s = d u s + x 0 * v s
      rw [hs, ← hv s]
      abel
    have hv' : -d v = c := by
      have hz : x 0 • (d v + c) = 0 := by
        rw [smul_add, ← map_smul, ← hb, hb', map_add]
        have hd : d (d u) = 0 := diff_sq r _ u
        rw [hd, zero_add]
      have hc : d v + c = 0 := by
        funext s
        have hs : x 0 * (d v + c) s = 0 := congrFun hz s
        exact (mul_eq_zero.mp hs).resolve_left (MvPolynomial.X_ne_zero _)
      exact neg_eq_iff_add_eq_zero.mpr hc
    refine ⟨join (R := R) (u,v), ?_⟩
    rw [diff_succ, branch_join_false, branch_join_true, cellFirst_succ]
    change join (R := R) (d u + x 0 • v, -d v) = join (R := R) (b,c)
    rw [← hb', hv']


variable {K : Type*} [Field K] {n : ℕ} {M : Type*}
  [AddCommGroup M] [Module (S K n) M]

private abbrev Compatible (G : ℤ → AddSubgroup M) : Prop :=
  ∀ (d : ℕ) (e : ℤ) (p : S K n) (x : M),
    p.IsHomogeneous d → x ∈ G e → p • x ∈ G ((d : ℤ) + e)

private noncomputable def proj (G : ℤ → AddSubgroup M) [DirectSum.Decomposition G]
    (q : ℤ) : M →+ M :=
  (G q).subtype.comp ((DFinsupp.evalAddMonoidHom q).comp
    (DirectSum.decomposeAddEquiv G).toAddMonoidHom)

private theorem proj_mem (G : ℤ → AddSubgroup M) [DirectSum.Decomposition G]
    (q : ℤ) (x : M) : proj G q x ∈ G q :=
  (DirectSum.decompose G x q).property

private theorem proj_self (G : ℤ → AddSubgroup M) [DirectSum.Decomposition G]
    {q : ℤ} {x : M} (hx : x ∈ G q) : proj G q x = x :=
  DirectSum.decompose_of_mem_same G hx

private theorem proj_other (G : ℤ → AddSubgroup M) [DirectSum.Decomposition G]
    {q e : ℤ} {x : M} (hx : x ∈ G e) (he : e ≠ q) : proj G q x = 0 :=
  DirectSum.decompose_of_mem_ne G hx he

private theorem proj_smul (G : ℤ → AddSubgroup M) [DirectSum.Decomposition G]
    (hg : Compatible (K := K) (n := n) G)
    {d : ℕ} {p : S K n} (hp : p.IsHomogeneous d) (q : ℤ) (x : M) :
    proj G ((d : ℤ) + q) (p • x) = p • proj G q x := by
  classical
  let c := DirectSum.decompose G x
  have hx : (∑ e ∈ c.support, (c e : M)) = x := DirectSum.sum_support_decompose G x
  rw [← hx, Finset.smul_sum, map_sum, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro e _
  have hce := (c e).property
  have hc := hg d e p (c e) hp hce
  by_cases he : e = q
  · subst e
    rw [proj_self G hc, proj_self G hce]
  · rw [proj_other G hc (by omega), proj_other G hce he, smul_zero]

private theorem linear_mem_coords {I : Ideal (S K n)} {h : S K n}
    (hh : h.IsHomogeneous 1) (hX : ∀ i, coord (K := K) i ∈ I) : h ∈ I := by
  classical
  rw [MvPolynomial.as_sum h]
  apply I.sum_mem
  intro v hv
  have hv' : MvPolynomial.coeff v h ≠ 0 := MvPolynomial.mem_support_iff.mp hv
  have hd : v.sum (fun _ x => x) = 1 := by
    have he := hh hv'
    change (Finsupp.weight (fun _ : Fin (n + 1) => (1 : ℕ))) v = 1 at he
    rw [← Finsupp.degree_eq_weight_one] at he
    exact he
  obtain ⟨i, rfl⟩ := (Finsupp.sum_eq_one_iff v).mp hd
  have he : MvPolynomial.monomial (Finsupp.single i 1) (MvPolynomial.coeff
      (Finsupp.single i 1) h) = MvPolynomial.C (MvPolynomial.coeff
      (Finsupp.single i 1) h) * coord (K := K) i := by
    change _ = MvPolynomial.C _ * MvPolynomial.monomial (Finsupp.single i 1) 1
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [he]
  exact I.mul_mem_left _ (hX i)

private theorem exists_power_mem {I : Ideal (S K n)} {h : S K n}
    (hh : h.IsHomogeneous 1)
    (hI : ∀ i, ∃ t : ℕ, (coord (K := K) i) ^ t ∈ I) :
    ∃ t : ℕ, h ^ t ∈ I := by
  exact Ideal.mem_radical_iff.mp
    (linear_mem_coords (I := I.radical) hh (fun i => Ideal.mem_radical_iff.mpr (hI i)))

private theorem homogeneous_divide (G : ℤ → AddSubgroup M)
    [DirectSum.Decomposition G] (hg : Compatible (K := K) (n := n) G)
    {h : S K n} (hh : h.IsHomogeneous 1) {q : ℤ} {x : M}
    (hx : x ∈ G q) (hdiv : x ∈ LinearMap.range (LinearMap.lsmul (S K n) M h)) :
    ∃ y ∈ G (q - 1), h • y = x := by
  obtain ⟨y, hy⟩ := hdiv
  change h • y = x at hy
  refine ⟨proj G (q - 1) y, proj_mem G _ _, ?_⟩
  rw [← proj_smul G hg hh, hy]
  have he : (↑(1 : ℕ) : ℤ) + (q - 1) = q := by omega
  rw [he, proj_self G hx]

private theorem linear_pow {h : S K n} (hh : h.IsHomogeneous 1) (t : ℕ) :
    (h ^ t).IsHomogeneous t := by
  simpa only [one_mul] using hh.pow t

private theorem coord_smul_mem (G : ℤ → AddSubgroup M)
    (hg : Compatible (K := K) (n := n) G) (i : Fin (n + 1)) (t : ℕ)
    {q : ℤ} {x : M} (hx : x ∈ G q) :
    (coord (K := K) i ^ t : S K n) • x ∈ G (q + t) := by
  rw [add_comm]
  exact hg t q _ x (linear_pow (MvPolynomial.isHomogeneous_X _ _) t) hx

-- Enlarge the common denominator so the overlaps hold as equalities in the original module.
private theorem finite_overlap (G : ℤ → AddSubgroup M)
    (hg : Compatible (K := K) (n := n) G) {k : ℤ}
    (s : GlobalSections (K := K) (n := n) G k) :
    ∃ t : ℕ, ∃ u : Fin (n + 1) → G (k + t),
      (∀ i, s.val i = LocalizedModule.mk (u i : M) (coordPower (K := K) i t)) ∧
      ∀ i j, (coord (K := K) j ^ t : S K n) • (u i : M) =
        (coord (K := K) i ^ t : S K n) • (u j : M) := by
  classical
  obtain ⟨t, u, hu, ho⟩ := s.property
  choose r hr using ho
  let b := Finset.univ.sup (fun ij : Fin (n + 1) × Fin (n + 1) => r ij.1 ij.2)
  have hb (i j) : r i j ≤ b := Finset.le_sup
    (f := fun ij : Fin (n + 1) × Fin (n + 1) => r ij.1 ij.2)
    (Finset.mem_univ (i, j))
  let v (i : Fin (n + 1)) : G (k + ↑(t + b)) :=
    ⟨(coord (K := K) i ^ b : S K n) • (u i : M), by
      simpa only [Nat.cast_add, add_assoc] using coord_smul_mem G hg i b (u i).property⟩
  refine ⟨t + b, v, ?_, ?_⟩
  · intro i
    rw [hu i, LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    change (1 : S K n) • ((coord (K := K) i ^ (t + b) : S K n) • (u i : M)) =
      (1 : S K n) • ((coord (K := K) i ^ t : S K n) •
        ((coord (K := K) i ^ b : S K n) • (u i : M)))
    rw [pow_add, mul_smul]
  · intro i j
    have h := congrArg (fun x : M => ((coord (K := K) i * coord j) ^ (b - r i j) :
      S K n) • x) (hr i j)
    simp only [← mul_smul, ← pow_add, Nat.sub_add_cancel (hb i j)] at h
    change (coord (K := K) j ^ (t + b) : S K n) •
      ((coord (K := K) i ^ b : S K n) • (u i : M)) =
      (coord (K := K) i ^ (t + b) : S K n) •
        ((coord (K := K) j ^ b : S K n) • (u j : M))
    simp only [pow_add, ← mul_smul]
    have h1 : (coord (K := K) j ^ t * coord (K := K) j ^ b) * coord (K := K) i ^ b =
        (coord (K := K) i * coord (K := K) j) ^ b * coord (K := K) j ^ t := by
      rw [mul_pow]
      ring
    have h2 : (coord (K := K) i ^ t * coord (K := K) i ^ b) * coord (K := K) j ^ b =
        (coord (K := K) i * coord (K := K) j) ^ b * coord (K := K) i ^ t := by
      rw [mul_pow]
      ring
    rw [h1, h2]
    simpa only [← mul_smul, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (hb i j)] using h

private theorem zero_case (G : ℤ → AddSubgroup M) {k : ℤ}
    (hz : ∀ q : ℤ, k ≤ q → ∀ x ∈ G q, x = 0) :
    Function.Bijective (toGlobalSections (K := K) (n := n) G k) := by
  refine ⟨?_, ?_⟩
  · intro x y _
    exact Subtype.ext ((hz k le_rfl x x.property).trans (hz k le_rfl y y.property).symm)
  · intro s
    obtain ⟨t, u, hu, _⟩ := s.property
    refine ⟨⟨0, (G k).zero_mem⟩, Subtype.ext (funext fun i => ?_)⟩
    rw [hu i, hz (k + t) (by omega) (u i) (u i).property]
    change LocalizedModule.mk (0 : M) (coordPower (K := K) i 0) =
      LocalizedModule.mk 0 (coordPower (K := K) i t)
    exact LocalizedModule.mk_eq.mpr ⟨1, by simp⟩

-- Use a power of the first form to clear the chart denominators, then cancel it one factor at a time.
private theorem glue (G : ℤ → AddSubgroup M) [DirectSum.Decomposition G]
    (hg : Compatible (K := K) (n := n) G) {k : ℤ} {h : S K n}
    (hh : h.IsHomogeneous 1)
    (hinj : ∀ q : ℤ, k ≤ q → ∀ x ∈ G q, h • x = 0 → x = 0)
    (hsat : ∀ q : ℤ, k < q → ∀ x ∈ G q,
      (∀ i, ∃ t : ℕ, (coord (K := K) i ^ t : S K n) • x ∈
        LinearMap.range (LinearMap.lsmul (S K n) M h)) →
      x ∈ LinearMap.range (LinearMap.lsmul (S K n) M h)) :
    Function.Bijective (toGlobalSections (K := K) (n := n) G k) := by
  classical
  have hcancel : ∀ q : ℤ, k ≤ q → ∀ x y, x ∈ G q → y ∈ G q →
      h • x = h • y → x = y := by
    intro q hq x y hx hy he
    exact sub_eq_zero.mp (hinj q hq (x - y) ((G q).sub_mem hx hy) (by rw [smul_sub, he, sub_self]))
  constructor
  · intro x y he
    let I : Ideal (S K n) := (LinearMap.toSpanSingleton (S K n) M ((x : M) - (y : M))).ker
    have hp : ∀ i, ∃ t : ℕ, (coord (K := K) i) ^ t ∈ I := by
      intro i
      have he' := congrFun (congrArg Subtype.val he) i
      change LocalizedModule.mk (x : M) (coordPower (K := K) i 0) =
        LocalizedModule.mk (y : M) (coordPower (K := K) i 0) at he'
      obtain ⟨⟨u, t, ht⟩, hu⟩ := LocalizedModule.mk_eq.mp he'
      subst u
      refine ⟨t, ?_⟩
      change (coord (K := K) i ^ t : S K n) • ((x : M) - (y : M)) = 0
      change (coord (K := K) i ^ t : S K n) • ((coord (K := K) i ^ 0 : S K n) • (x : M)) =
        (coord (K := K) i ^ t : S K n) • ((coord (K := K) i ^ 0 : S K n) • (y : M)) at hu
      simpa only [smul_sub, sub_eq_zero, pow_zero, one_smul] using hu
    obtain ⟨T, hT⟩ := exists_power_mem hh hp
    have hpow : ∀ T : ℕ, (h ^ T : S K n) • ((x : M) - (y : M)) = 0 →
        (x : M) - (y : M) = 0 := by
      intro T
      induction T with
      | zero => simpa
      | succ T ih =>
        intro hT
        apply ih
        apply hinj (k + T) (by omega)
        · rw [add_comm]
          exact hg T k _ _ (linear_pow hh T) ((G k).sub_mem x.property y.property)
        · simpa only [pow_succ', mul_smul] using hT
    exact Subtype.ext (sub_eq_zero.mp (hpow T hT))
  · intro s
    obtain ⟨t, u, hu, huv⟩ := finite_overlap G hg s
    let I : Ideal (S K n) := Ideal.span (Set.range (fun i : Fin (n + 1) => coord (K := K) i ^ t))
    obtain ⟨T, hT⟩ := exists_power_mem hh (I := I) (fun i => ⟨t, Ideal.subset_span ⟨i, rfl⟩⟩)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (S K n)).mp hT
    let w := ∑ j, c j • (u j : M)
    have hw (i : Fin (n + 1)) :
        (coord (K := K) i ^ t : S K n) • w = h ^ T • (u i : M) := by
      dsimp only [w]
      rw [Finset.smul_sum, ← hc, Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro j _
      rw [smul_comm (coord (K := K) i ^ t) (c j), ← huv i j, smul_assoc]
    have hw' (i : Fin (n + 1)) :
        (coord (K := K) i ^ t : S K n) • proj G (k + T) w = h ^ T • (u i : M) := by
      rw [← proj_smul G hg (linear_pow (MvPolynomial.isHomogeneous_X _ _) t), hw i,
        proj_self G]
      have he : (↑t : ℤ) + (k + ↑T) = ↑T + (k + ↑t) := by omega
      rw [he]
      exact hg T (k + t) (h ^ T) (u i) (linear_pow hh T) (u i).property
    have descend : ∀ T : ℕ, ∀ w ∈ G (k + T),
        (∀ i, (coord (K := K) i ^ t : S K n) • w = h ^ T • (u i : M)) →
        ∃ x ∈ G k, ∀ i, (coord (K := K) i ^ t : S K n) • x = (u i : M) := by
      intro T
      induction T with
      | zero =>
        intro w hw hwu
        exact ⟨w, by simpa using hw, by simpa using hwu⟩
      | succ T ih =>
        intro w hw hwu
        have hdiv := hsat (k + ↑(T + 1)) (by omega) w hw (fun i => ⟨t, by
          rw [hwu i, pow_succ', mul_smul]
          exact ⟨h ^ T • (u i : M), rfl⟩⟩)
        obtain ⟨v, hv, hvw⟩ := homogeneous_divide G hg hh hw hdiv
        have hv' : v ∈ G (k + T) := by
          have he : k + (↑(T + 1) : ℤ) - 1 = k + ↑T := by omega
          rwa [he] at hv
        refine ih v hv' (fun i => ?_)
        apply hcancel (k + T + t) (by omega)
        · exact coord_smul_mem G hg i t hv'
        · have he : k + (↑T : ℤ) + ↑t = ↑T + (k + ↑t) := by omega
          rw [he]
          exact hg T (k + t) (h ^ T) (u i) (linear_pow hh T) (u i).property
        · rw [smul_comm h, hvw, hwu i, pow_succ', mul_smul]
    obtain ⟨x, hx, hxu⟩ := descend T (proj G (k + T) w) (proj_mem G _ _) hw'
    refine ⟨⟨x, hx⟩, Subtype.ext (funext fun i => ?_)⟩
    rw [hu i]
    change LocalizedModule.mk x (coordPower (K := K) i 0) =
      LocalizedModule.mk (u i : M) (coordPower (K := K) i t)
    exact LocalizedModule.mk_eq.mpr ⟨coordPower (K := K) i 0, by
      change (coord (K := K) i ^ 0 : S K n) • ((coord (K := K) i ^ t : S K n) • x) =
        (coord (K := K) i ^ 0 : S K n) • ((coord (K := K) i ^ 0 : S K n) • (u i : M))
      simp only [pow_zero, one_smul, hxu i]⟩


private noncomputable def polyProj (w : ℤ) : S K n →+ S K n :=
  if 0 ≤ w then (MvPolynomial.homogeneousComponent w.toNat).toAddMonoidHom else 0

private theorem coeff_polyProj (w : ℤ) (p : S K n) (v : Fin (n + 1) →₀ ℕ) :
    MvPolynomial.coeff v (polyProj w p) =
      if (v.degree : ℤ) = w then MvPolynomial.coeff v p else 0 := by
  by_cases h : 0 ≤ w
  · rw [polyProj, if_pos h]
    change MvPolynomial.coeff v (MvPolynomial.homogeneousComponent w.toNat p) = _
    rw [MvPolynomial.coeff_homogeneousComponent]
    split_ifs <;> first | rfl | omega
  · rw [polyProj, if_neg h, AddMonoidHom.zero_apply, MvPolynomial.coeff_zero,
      if_neg (by omega)]

private theorem polyProj_mul (w e : ℤ) (p a : S K n)
    (ha : ∀ v : Fin (n + 1) →₀ ℕ, MvPolynomial.coeff v a ≠ 0 → (v.degree : ℤ) = e) :
    polyProj (w + e) (p * a) = polyProj w p * a := by
  classical
  ext v
  rw [coeff_polyProj, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  have he (xy : (Fin (n + 1) →₀ ℕ) × (Fin (n + 1) →₀ ℕ))
      (hxy : xy ∈ Finset.HasAntidiagonal.antidiagonal v) :
      (if (v.degree : ℤ) = w + e then MvPolynomial.coeff xy.1 p * MvPolynomial.coeff xy.2 a else 0) =
        MvPolynomial.coeff xy.1 (polyProj w p) * MvPolynomial.coeff xy.2 a := by
    by_cases h0 : MvPolynomial.coeff xy.2 a = 0
    · simp [h0]
    · have hd := ha xy.2 h0
      have hv := congrArg (fun z : Fin (n + 1) →₀ ℕ => (z.degree : ℤ))
        (Finset.HasAntidiagonal.mem_antidiagonal.mp hxy)
      simp only [map_add, Nat.cast_add] at hv
      rw [coeff_polyProj]
      split_ifs <;> first | rfl | omega | simp
  split_ifs with hv
  · exact Finset.sum_congr rfl (fun xy hxy => by simpa only [hv, if_true] using he xy hxy)
  · symm
    apply Finset.sum_eq_zero
    intro xy hxy
    simpa only [hv, if_false] using (he xy hxy).symm

private theorem proj_poly_smul (G : ℤ → AddSubgroup M) [DirectSum.Decomposition G]
    (hg : Compatible (K := K) (n := n) G) (q e : ℤ) (a : M) (ha : a ∈ G e)
    (p : S K n) : proj G q (p • a) = polyProj (q - e) p • a := by
  classical
  have he (v : Fin (n + 1) →₀ ℕ) :
      MvPolynomial.monomial v (MvPolynomial.coeff v p) • a ∈ G ((v.degree : ℤ) + e) :=
    hg v.degree e _ a (MvPolynomial.isHomogeneous_monomial _ rfl) ha
  conv_lhs => rw [MvPolynomial.as_sum p, Finset.sum_smul, map_sum]
  by_cases hq : 0 ≤ q - e
  · rw [polyProj, if_pos hq, LinearMap.toAddMonoidHom_coe,
      MvPolynomial.homogeneousComponent_apply,
      Finset.sum_smul, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    split_ifs with hv
    · have het : (v.degree : ℤ) + e = q := by omega
      exact proj_self G (het ▸ he v)
    · refine proj_other G (he v) ?_
      omega
  · rw [polyProj, if_neg hq]
    change _ = (0 : S K n) • a
    rw [zero_smul]
    apply Finset.sum_eq_zero
    intro v _
    exact proj_other G (he v) (by omega)

private theorem positive_span (w : ℤ) (hw : 0 < w) (p : S K n) :
    polyProj w p ∈ Submodule.span (S K n) (Set.range (coord (K := K) (n := n))) := by
  classical
  let I : Ideal (S K n) := Ideal.span (Set.range (coord (K := K) (n := n)))
  change polyProj w p ∈ I
  set p' := polyProj w p with hp'
  rw [MvPolynomial.as_sum p']
  apply I.sum_mem
  intro v hv
  have hne := MvPolynomial.mem_support_iff.mp hv
  have hd : (v.degree : ℤ) = w := by
    by_contra h
    apply hne
    rw [hp', coeff_polyProj, if_neg h]
  have hv0 : v ≠ 0 := by
    intro h
    rw [h, map_zero, Nat.cast_zero] at hd
    omega
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv0 (Finsupp.ext h)
  obtain ⟨c, hc⟩ := MvPolynomial.X_dvd_monomial.mpr
    (Or.inr hi : MvPolynomial.coeff v p' = 0 ∨ v i ≠ 0)
  rw [hc, mul_comm]
  exact I.mul_mem_left _ (Ideal.subset_span ⟨i, rfl⟩)

private theorem free_sum {a : ℕ} (f : Fin a → S K n) :
    (∑ i, f i • Pi.single i 1) = f := by
  classical
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij, Ne.symm hij]
  · simp

private theorem presentation_proj (G : ℤ → AddSubgroup M) [DirectSum.Decomposition G]
    (hg : Compatible (K := K) (n := n) G) {a : ℕ} (e : Fin a → ℤ)
    (p : (Fin a → S K n) →ₗ[S K n] M)
    (he : ∀ i, p (Pi.single i 1) ∈ G (e i)) (q : ℤ) (f : Fin a → S K n) :
    p (fun i => polyProj (q - e i) (f i)) = proj G q (p f) := by
  conv_rhs => rw [← free_sum f, map_sum, map_sum]
  conv_lhs => rw [← free_sum (fun i => polyProj (q - e i) (f i)), map_sum]
  simp only [map_smul, proj_poly_smul G hg _ _ _ (he _)]

private theorem presentation_generates (G : ℤ → AddSubgroup M) [DirectSum.Decomposition G]
    (hg : Compatible (K := K) (n := n) G) {a : ℕ} {e : Fin a → ℤ} {m : ℤ}
    (p : (Fin a → S K n) →ₗ[S K n] M) (hp : Function.Surjective p)
    (he : ∀ i, e i ≤ m ∧ p (Pi.single i 1) ∈ G (e i))
    {q : ℤ} (hq : m < q) {x : M} (hx : x ∈ G q) :
    ∃ u : Fin (n + 1) → M, (∀ i, u i ∈ G (q - 1)) ∧
      ∑ i, coord (K := K) i • u i = x := by
  classical
  obtain ⟨f, hf⟩ := hp x
  have hxp : p (fun i => polyProj (q - e i) (f i)) = x := by
    rw [presentation_proj G hg e p (fun i => (he i).2), hf, proj_self G hx]
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun (S K n)).mp
    (positive_span (q - e i) (by have := (he i).1; omega) (f i))
  have hsum : (∑ j : Fin (n + 1), (coord (K := K) j : S K n) •
      p (fun i => c i j)) = x := by
    simp_rw [← map_smul]
    rw [← map_sum, ← hxp]
    congr 1
    funext i
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hc i
  refine ⟨fun i => proj G (q - 1) (p (fun j => c j i)), fun _ => proj_mem G _ _, ?_⟩
  have hq' : (↑(1 : ℕ) : ℤ) + (q - 1) = q := by omega
  simp_rw [← proj_smul G hg (MvPolynomial.isHomogeneous_X _ _), hq']
  rw [← map_sum, hsum, proj_self G hx]

-- Subtract lifts of the homogeneous relations with positive-degree coefficients.
private theorem presentation_relations (G : ℤ → AddSubgroup M) [DirectSum.Decomposition G]
    (hg : Compatible (K := K) (n := n) G)
    {a : ℕ} {e : Fin a → ℤ} {m : ℤ}
    (p : (Fin a → S K n) →ₗ[S K n] M) (hp : Function.Surjective p)
    (he : ∀ i, p (Pi.single i 1) ∈ G (e i))
    (P : Submodule (S K n) M)
    {ι : Type*} [Fintype ι] (d : ι → ℤ) (r : ι → Fin a → S K n)
    (hr : ∀ l, d l ≤ m + 1 ∧ ∀ i (v : Fin (n + 1) →₀ ℕ),
      MvPolynomial.coeff v (r l i) ≠ 0 → (v.degree : ℤ) + e i = d l)
    (hker : P.comap p = Submodule.span (S K n) (Set.range r))
    {q : ℤ} (hq : m < q) (y : Fin (n + 1) → M) (hy : ∀ i, y i ∈ G q)
    (hy0 : ∑ j, coord (K := K) j • y j ∈ P) :
    ∃ f : Fin (n + 1) → Fin a → S K n,
      (∀ j, p (f j) - y j ∈ P) ∧
        ∑ j, (coord (K := K) j : S K n) • f j = 0 := by
  classical
  choose u hu using fun j => hp (y j)
  let v (j : Fin (n + 1)) (i : Fin a) := polyProj (q - e i) (u j i)
  have hv (j) : p (v j) = y j := by
    change p (fun i => polyProj (q - e i) (u j i)) = y j
    rw [presentation_proj G hg e p he, hu j, proj_self G (hy j)]
  let z := ∑ j, (coord (K := K) j : S K n) • v j
  have hz : z ∈ Submodule.span (S K n) (Set.range r) := by
    rw [← hker]
    change p z ∈ P
    simpa only [z, map_sum, map_smul, hv] using hy0
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (S K n)).mp hz
  have hz' : (∑ l, polyProj (q + 1 - d l) (c l) • r l) = z := by
    let projF (f : Fin a → S K n) (i : Fin a) := polyProj (q + 1 - e i) (f i)
    have hproj : projF z = z := by
      funext i
      change polyProj (q + 1 - e i) ((∑ j, (coord (K := K) j : S K n) • v j) i) =
        ((∑ j, (coord (K := K) j : S K n) • v j) i)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_comm (coord (K := K) j), show q + 1 - e i = (q - e i) + 1 by omega]
      rw [polyProj_mul _ _ _ _ (fun v hv => by
        have hh := (MvPolynomial.isHomogeneous_X K j) hv
        change (Finsupp.weight (fun _ : Fin (n + 1) => (1 : ℕ))) v = 1 at hh
        rw [← Finsupp.degree_eq_weight_one] at hh
        exact_mod_cast hh)]
      have hid : polyProj (q - e i) (v j i) = v j i := by
        ext w
        simp only [v, coeff_polyProj]
        split_ifs <;> rfl
      rw [hid, mul_comm]
    rw [← hproj, ← hc]
    funext i
    change _ = polyProj (q + 1 - e i) ((∑ l, c l • r l) i)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [show q + 1 - e i = (q + 1 - d l) + (d l - e i) by omega]
    rw [polyProj_mul _ _ _ _ (fun w hw => by have := (hr l).2 i w hw; omega)]
  choose b hb using fun l => (Submodule.mem_span_range_iff_exists_fun (S K n)).mp
    (positive_span (q + 1 - d l) (by have := (hr l).1; omega) (c l))
  let f (j : Fin (n + 1)) := ∑ l, b l j • r l
  have hf (j) : p (f j) ∈ P := by
    change f j ∈ P.comap p
    rw [hker]
    exact Submodule.sum_mem _ (fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩))
  have hzf : ∑ j, (coord (K := K) j : S K n) • f j = z := by
    rw [← hz']
    simp only [f, Finset.smul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    rw [← hb l, Finset.sum_smul]
    simp only [smul_smul, smul_eq_mul, mul_comm]
  refine ⟨fun j => v j - f j, fun j => ?_, ?_⟩
  · rw [map_sub, hv]
    convert P.neg_mem (hf j) using 1 <;> abel
  · rw [show (∑ j, (coord (K := K) j : S K n) • (v j - f j)) =
        z - ∑ j, (coord (K := K) j : S K n) • f j by
        simp only [smul_sub, Finset.sum_sub_distrib, z], hzf, sub_self]

private noncomputable abbrev multiple (h : S K n) : Submodule (S K n) M :=
  LinearMap.range (LinearMap.lsmul (S K n) M h)

private noncomputable def spanEarlier {j : ℕ} (h : Fin j → S K n) (a : ℕ) :
    Submodule (S K n) M :=
  ⨆ i : {i : Fin j // i.val < a}, multiple (M := M) (h i)

private theorem prefix_zero {j : ℕ} (h : Fin j → S K n) :
    spanEarlier (M := M) h 0 = ⊥ := by
  apply le_antisymm _ bot_le
  exact iSup_le fun i => (Nat.not_lt_zero _ i.property).elim

private theorem prefix_succ {j : ℕ} (h : Fin j → S K n) (a : Fin j) :
    spanEarlier (M := M) h (a.val + 1) = spanEarlier h a.val ⊔ multiple (h a) := by
  apply le_antisymm
  · apply iSup_le
    intro i
    by_cases hi : i.val.val < a.val
    · exact le_trans (le_iSup (fun i : {i : Fin j // i.val < a.val} =>
        multiple (M := M) (h i)) ⟨i, hi⟩) le_sup_left
    · have he : i.val = a := Fin.ext (by have := i.property; omega)
      simpa only [he] using (le_sup_right :
        multiple (M := M) (h a) ≤ spanEarlier h a.val ⊔ multiple (h a))
  · apply sup_le
    · apply iSup_le
      intro i
      exact le_iSup (fun i : {i : Fin j // i.val < a.val + 1} =>
        multiple (M := M) (h i)) ⟨i, by have := i.property; omega⟩
    · exact le_iSup (fun i : {i : Fin j // i.val < a.val + 1} =>
        multiple (M := M) (h i)) ⟨a, by omega⟩

private theorem prefix_project (G : ℤ → AddSubgroup M) [DirectSum.Decomposition G]
    (hg : Compatible (K := K) (n := n) G) {j : ℕ} {h : Fin j → S K n}
    (hh : ∀ i, (h i).IsHomogeneous 1) (a : ℕ) (q : ℤ) {x : M}
    (hx : x ∈ spanEarlier h a) : proj G q x ∈ spanEarlier h a := by
  refine Submodule.iSup_induction _ (motive := fun y => proj G q y ∈ spanEarlier h a)
    hx ?_ ?_ ?_
  · intro i y hy
    obtain ⟨v, rfl⟩ := hy
    apply Submodule.mem_iSup_of_mem i
    refine ⟨proj G (q - 1) v, ?_⟩
    change h i • proj G (q - 1) v = proj G q (h i • v)
    have he : (↑(1 : ℕ) : ℤ) + (q - 1) = q := by omega
    simpa only [he] using (proj_smul G hg (hh i) (q - 1) v).symm
  · simpa only [map_zero] using (spanEarlier (M := M) h a).zero_mem
  · intro u v hu hv
    rw [map_add]
    exact (spanEarlier h a).add_mem hu hv

private theorem prefix_top (G : ℤ → AddSubgroup M) [DirectSum.Decomposition G]
    (hg : Compatible (K := K) (n := n) G) {m : ℤ} {j : ℕ} {h : Fin j → S K n}
    (hgen : ∀ y ∈ G (m + 1), ∃ u : Fin j → G m, y = ∑ i, h i • (u i : M))
    (hstep : ∀ q : ℤ, m < q → ∀ x ∈ G q, ∃ u : Fin (n + 1) → M,
      (∀ i, u i ∈ G (q - 1)) ∧ ∑ i, coord (K := K) i • u i = x) :
    ∀ q : ℤ, m < q → ∀ x ∈ G q, x ∈ spanEarlier h j := by
  have haux : ∀ a : ℕ, ∀ x ∈ G (m + 1 + a), x ∈ spanEarlier h j := by
    intro a
    induction a with
    | zero =>
      intro x hx
      obtain ⟨u, rfl⟩ := hgen x (by simpa using hx)
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.mem_iSup_of_mem ⟨i, i.isLt⟩ ⟨u i, rfl⟩
    | succ a ih =>
      intro x hx
      obtain ⟨u, hu, rfl⟩ := hstep _ (by omega) x hx
      exact Submodule.sum_mem _ fun i _ =>
        (spanEarlier h j).smul_mem _ (ih (u i) (by
          have he : m + 1 + (↑(a + 1) : ℤ) - 1 = m + 1 + ↑a := by omega
          simpa only [he] using hu i))
  intro q hq
  have he : m + 1 + (↑(q - (m + 1)).toNat : ℤ) = q := by omega
  simpa only [he] using haux (q - (m + 1)).toNat

-- Present the quotient by adjoining the earlier forms times the original free generators.
private theorem prefix_kernel {m : ℤ} {a b j : ℕ} {e : Fin a → ℤ} {d : Fin b → ℤ}
    (p : (Fin a → S K n) →ₗ[S K n] M) (hp : Function.Surjective p)
    (he : ∀ i, e i ≤ m)
    (r : Fin b → Fin a → S K n)
    (hr : ∀ l, d l ≤ m + 1 ∧ ∀ i (v : Fin (n + 1) →₀ ℕ),
      MvPolynomial.coeff v (r l i) ≠ 0 → (v.degree : ℤ) + e i = d l)
    (hker : LinearMap.ker p = Submodule.span (S K n) (Set.range r))
    (h : Fin j → S K n) (hh : ∀ i, (h i).IsHomogeneous 1) (c : ℕ) :
    ∃ (d' : Fin b ⊕ ({i : Fin j // i.val < c} × Fin a) → ℤ)
      (r' : Fin b ⊕ ({i : Fin j // i.val < c} × Fin a) → Fin a → S K n),
      (∀ l, d' l ≤ m + 1 ∧ ∀ i (v : Fin (n + 1) →₀ ℕ),
        MvPolynomial.coeff v (r' l i) ≠ 0 → (v.degree : ℤ) + e i = d' l) ∧
      (spanEarlier h c).comap p = Submodule.span (S K n) (Set.range r') := by
  classical
  let d' : Fin b ⊕ ({i : Fin j // i.val < c} × Fin a) → ℤ :=
    Sum.elim d (fun li => e li.2 + 1)
  let r' : Fin b ⊕ ({i : Fin j // i.val < c} × Fin a) → Fin a → S K n :=
    Sum.elim r (fun li => h li.1 • Pi.single li.2 1)
  let U : Submodule (S K n) (Fin a → S K n) :=
    Submodule.span (S K n) (Set.range r')
  have hu (l) : r' l ∈ U := Submodule.subset_span ⟨l, rfl⟩
  have hkerU : p.ker ≤ U := by
    rw [hker, Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    exact hu (Sum.inl l)
  refine ⟨d', r', ?_, ?_⟩
  · intro l
    cases l with
    | inl l => exact hr l
    | inr li =>
      refine ⟨by have := he li.2; change e li.2 + 1 ≤ m + 1; omega, ?_⟩
      intro i v hv
      change MvPolynomial.coeff v ((h li.1 • (Pi.single li.2 (1 : S K n) : Fin a → S K n)) i) ≠ 0 at hv
      rw [Pi.smul_apply] at hv
      have hi : i = li.2 := by
        by_contra hi
        simp [Pi.single_apply, hi, Ne.symm hi] at hv
      subst i
      simp only [Pi.single_eq_same, smul_eq_mul, mul_one] at hv
      have hd := hh li.1 hv
      change (Finsupp.weight (fun _ : Fin (n + 1) => (1 : ℕ))) v = 1 at hd
      rw [← Finsupp.degree_eq_weight_one] at hd
      change (v.degree : ℤ) + e li.2 = e li.2 + 1
      omega
  · apply le_antisymm
    · have hmap : spanEarlier h c ≤ U.map p := by
        apply iSup_le
        rintro i _ ⟨x, rfl⟩
        obtain ⟨f, rfl⟩ := hp x
        refine ⟨h i • f, ?_, by simp⟩
        rw [← free_sum f, Finset.smul_sum]
        apply U.sum_mem
        intro l _
        have hs := U.smul_mem (f l) (hu (Sum.inr (i,l)))
        change f l • (h i • Pi.single l 1) ∈ U at hs
        simpa only [smul_comm (f l) (h i)] using hs
      intro f hf
      obtain ⟨g, hg, hgf⟩ := hmap hf
      have hfg : f - g ∈ p.ker := by
        change p (f - g) = 0
        rw [map_sub, hgf, sub_self]
      have hf' := U.add_mem (hkerU hfg) hg
      simpa only [sub_add_cancel] using hf'
    · rw [Submodule.span_le]
      rintro _ ⟨l, rfl⟩
      cases l with
      | inl l =>
        have hm : r l ∈ p.ker := by
          rw [hker]
          exact Submodule.subset_span ⟨l, rfl⟩
        change p (r l) ∈ spanEarlier h c
        rw [LinearMap.mem_ker.mp hm]
        exact (spanEarlier h c).zero_mem
      | inr li =>
        change p (h li.1 • Pi.single li.2 1) ∈ spanEarlier h c
        rw [map_smul]
        exact Submodule.mem_iSup_of_mem li.1 ⟨_, rfl⟩

private theorem constant_coeffs {h : S K n} (hh : h.IsHomogeneous 1) :
    ∃ a : Fin (n + 1) → K, ∑ i, MvPolynomial.C (a i) * coord (K := K) i = h := by
  classical
  have hmem : h ∈ Submodule.span K (Set.range (coord (K := K) (n := n))) := by
    rw [MvPolynomial.as_sum h]
    apply Submodule.sum_mem
    intro v hv
    have hd := hh (MvPolynomial.mem_support_iff.mp hv)
    change (Finsupp.weight (fun _ : Fin (n + 1) => (1 : ℕ))) v = 1 at hd
    rw [← Finsupp.degree_eq_weight_one] at hd
    obtain ⟨i, rfl⟩ := (Finsupp.sum_eq_one_iff v).mp hd
    have hm := Submodule.smul_mem (Submodule.span K (Set.range (coord (K := K) (n := n))))
      (MvPolynomial.coeff (Finsupp.single i 1) h) (Submodule.subset_span ⟨i, rfl⟩)
    simpa only [MvPolynomial.smul_eq_C_mul, MvPolynomial.C_mul_X_eq_monomial] using hm
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hmem
  exact ⟨a, by simpa only [MvPolynomial.smul_eq_C_mul] using ha⟩

private def pointGrade (G : ℤ → AddSubgroup M) (q : ℤ) : AddSubgroup (Cell (n + 1) M) where
  carrier := {x | ∀ s, x s ∈ G q}
  zero_mem' := fun _ => (G q).zero_mem
  add_mem' hx hy := fun s => (G q).add_mem (hx s) (hy s)
  neg_mem' hx := fun s => (G q).neg_mem (hx s)

private def pointSub (P : Submodule (S K n) M) : Submodule (S K n) (Cell (n + 1) M) where
  carrier := {x | ∀ s, x s ∈ P}
  zero_mem' := fun _ => P.zero_mem
  add_mem' hx hy := fun s => P.add_mem (hx s) (hy s)
  smul_mem' c _ hx := fun s => P.smul_mem c (hx s)

private noncomputable abbrev coordDiff : Cell (n + 1) M →ₗ[S K n] Cell (n + 1) M :=
  differential (n + 1) (coord (K := K))

private noncomputable abbrev coordFirst : (Fin (n + 1) → M) →ₗ[S K n] Cell (n + 1) M :=
  cellFirst (n + 1)

private theorem coordDiff_grade (G : ℤ → AddSubgroup M)
    (hg : Compatible (K := K) (n := n) G) (q : ℤ)
    (x : Cell (n + 1) M) (hx : x ∈ pointGrade G q) :
    coordDiff (K := K) x ∈ pointGrade G (q + 1) := by
  apply diff_mem _ _ (G q) (G (q + 1)) _ x hx
  intro i a ha
  rw [add_comm]
  exact hg 1 q _ a (MvPolynomial.isHomogeneous_X _ _) ha

private theorem coordDiff_sub (P : Submodule (S K n) M) (x : Cell (n + 1) M)
    (hx : x ∈ pointSub P) : coordDiff (K := K) x ∈ pointSub P :=
  diff_mem _ _ P.toAddSubgroup P.toAddSubgroup (fun i a ha => P.smul_mem _ ha) x hx

private theorem homotopy (G : ℤ → AddSubgroup M)
    (hg : Compatible (K := K) (n := n) G) {h : S K n}
    (hh : h.IsHomogeneous 1) (P : Submodule (S K n) M) :
    ∃ E : Cell (n + 1) M →ₗ[S K n] Cell (n + 1) M,
      (∀ q : ℤ, ∀ x ∈ pointGrade G q, E x ∈ pointGrade G q) ∧
      (∀ x ∈ pointSub P, E x ∈ pointSub P) ∧
      (∀ x, coordDiff (K := K) (E x) + E (coordDiff (K := K) x) = h • x) := by
  classical
  obtain ⟨a, ha⟩ := constant_coeffs hh
  let E : Cell (n + 1) M →ₗ[S K n] Cell (n + 1) M :=
    ∑ i, (MvPolynomial.C (a i) : S K n) • wedge (R := S K n) (A := M) (n + 1) i
  refine ⟨E, ?_, ?_, ?_⟩
  · intro q x hx s
    simp only [E, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply]
    exact (G q).sum_mem fun i _ => by
      have he := hg 0 q (MvPolynomial.C (a i)) _ (MvPolynomial.isHomogeneous_C _ (a i))
        (wedge_mem (R := S K n) _ i (G q) x hx s)
      simpa only [Nat.cast_zero, zero_add] using he
  · intro x hx s
    simp only [E, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply]
    exact P.sum_mem fun i _ => P.smul_mem _ (wedge_mem (R := S K n) _ i P.toAddSubgroup x hx s)
  · intro x
    simp only [E, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    rw [← Finset.sum_add_distrib, ← ha, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro i _
    rw [← smul_add, diff_wedge, smul_smul]

private def singleMask : (r : ℕ) → Fin r → (Fin r → Bool)
  | 0, i => Fin.elim0 i
  | r + 1, i => Fin.cases (Fin.cons true (fun _ => false))
      (fun j => Fin.cons false (singleMask r j)) i

private theorem eval_cellFirst (r : ℕ) (a : Fin r → A) (i : Fin r) :
    cellFirst (R := R) r a (singleMask r i) = a i := by
  induction r with
  | zero => exact Fin.elim0 i
  | succ r ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change branch (R := R) true (cellFirst (R := R) (r + 1) a) (fun _ => false) = a 0
      rw [cellFirst_succ, branch_join_true, eval_cellZero]
    · change branch (R := R) false (cellFirst (R := R) (r + 1) a) (singleMask r j) = a j.succ
      rw [cellFirst_succ, branch_join_false]
      exact ih (Fin.tail a) j

-- Lift each free coordinate of the syzygy and project its image to the required coefficient degree.
private theorem lift_first (G : ℤ → AddSubgroup M) [DirectSum.Decomposition G]
    (hg : Compatible (K := K) (n := n) G)
    {a : ℕ} (p : (Fin a → S K n) →ₗ[S K n] M)
    (P : Submodule (S K n) M)
    (hproj : ∀ q : ℤ, ∀ x ∈ P, proj G q x ∈ P)
    {q : ℤ} (u : Fin (n + 1) → M) (hu : ∀ i, u i ∈ G q)
    (f : Fin (n + 1) → Fin a → S K n)
    (hf : ∀ i, p (f i) - u i ∈ P)
    (hf0 : ∑ i, (coord (K := K) i : S K n) • f i = 0) :
    ∃ z ∈ pointGrade G (q - 1), ModEq (pointSub P) (coordDiff (K := K) z) (coordFirst (K := K) u) := by
  classical
  have hval (l : Fin a) : (∑ i : Fin (n + 1), coord (K := K) i * f i l) = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hf0 l
  choose z hz using fun l => free_syzygy (n + 1) (Function.Embedding.refl _) (fun i => f i l) (hval l)
  let w : Cell (n + 1) (Fin a → S K n) := fun s l => z l s
  have hw : coordDiff (K := K) w = coordFirst (K := K) f := by
    funext s l
    let ev : (Fin a → S K n) →ₗ[S K n] S K n := LinearMap.proj l
    exact (diff_map _ _ ev.toAddMonoidHom ev.toAddMonoidHom (fun i x => ev.map_smul _ _) w s).trans
      ((congrFun (hz l) s).trans (first_map _ ev.toAddMonoidHom f s).symm)
  let v : Cell (n + 1) M := fun s => p (w s)
  have hv : coordDiff (K := K) v = coordFirst (K := K) (fun i => p (f i)) := by
    funext s
    exact (diff_map _ _ p.toAddMonoidHom p.toAddMonoidHom (fun i x => p.map_smul _ _) w s).symm.trans
      ((congrArg (fun x : Cell (n + 1) (Fin a → S K n) => p (x s)) hw).trans
        (first_map _ p.toAddMonoidHom f s))
  have hmem : coordDiff (K := K) v - coordFirst (K := K) u ∈ pointSub P := by
    rw [hv, ← map_sub]
    exact cellFirst_mem _ P.toAddSubgroup hf
  refine ⟨fun s => proj G (q - 1) (v s), fun s => proj_mem G _ _, ?_⟩
  intro s
  have hp := hproj q ((coordDiff (K := K) v - coordFirst (K := K) u) s) (hmem s)
  have he : (↑(1 : ℕ) : ℤ) + (q - 1) = q := by omega
  change proj G q (coordDiff (K := K) v s - coordFirst (K := K) u s) ∈ P at hp
  have hcomm (i : Fin (n + 1)) (x : M) :
      proj G q ((coord (K := K) i : S K n) • x) =
        coord (K := K) i • proj G (q - 1) x := by
    simpa only [he] using (proj_smul G hg (MvPolynomial.isHomogeneous_X K i) (q - 1) x)
  have hu' : (fun i => proj G q (u i)) = u := funext fun i => proj_self G (hu i)
  rw [map_sub, diff_map _ _ _ _ hcomm, first_map, hu'] at hp
  exact hp

private theorem finish (G : ℤ → AddSubgroup M) [DirectSum.Decomposition G]
    (hg : Compatible (K := K) (n := n) G) {m k : ℤ} (hk : m + 1 ≤ k)
    {j : ℕ} (h : Fin j → S K n) (hh : ∀ i, (h i).IsHomogeneous 1)
    (htop : ∀ q : ℤ, m < q → ∀ x ∈ G q, x ∈ spanEarlier h j)
    (hinj : ∀ (i : Fin j) (q : ℤ), m < q → ∀ x ∈ G q,
      h i • x ∈ spanEarlier h i.val → x ∈ spanEarlier h i.val) :
    Function.Bijective (toGlobalSections (K := K) (n := n) G k) := by
  classical
  by_cases hj : j = 0
  · subst j
    apply zero_case G
    intro q hq x hx
    have hp := htop q (by omega) x hx
    rwa [prefix_zero, Submodule.mem_bot] at hp
  let i : Fin j := ⟨0, by omega⟩
  have h0 : spanEarlier (M := M) h i.val = ⊥ := prefix_zero h
  have h1 : spanEarlier (M := M) h (i.val + 1) = multiple (h i) := by
    rw [prefix_succ, h0, bot_sup_eq]
  apply glue G hg (hh i)
  · intro q hq x hx he
    have hp : h i • x ∈ spanEarlier (M := M) h i.val := by
      rw [he]
      exact (spanEarlier h i.val).zero_mem
    have hx' := hinj i q (by omega) x hx hp
    rwa [h0, Submodule.mem_bot] at hx'
  · intro q hq x hx hxpow
    by_cases hj1 : j = 1
    · have hp := htop q (by omega) x hx
      have he : spanEarlier (M := M) h j = spanEarlier h (i.val + 1) :=
        congrArg (spanEarlier (M := M) h) hj1
      rwa [he, h1] at hp
    let l : Fin j := ⟨1, by omega⟩
    let I : Ideal (S K n) := (multiple (h i)).comap (LinearMap.toSpanSingleton (S K n) M x)
    obtain ⟨t, ht⟩ := exists_power_mem (hh l) (I := I) hxpow
    have hremove : ∀ t : ℕ, h l ^ t • x ∈ multiple (h i) → x ∈ multiple (h i) := by
      intro t
      induction t with
      | zero =>
        intro ht
        simpa only [pow_zero, one_smul] using ht
      | succ t ih =>
        intro ht
        apply ih
        rw [← h1]
        apply hinj l ((↑t : ℤ) + q) (by omega)
        · exact hg t q _ x (linear_pow (hh l) t) hx
        · change h l • (h l ^ t • x) ∈ spanEarlier h (i.val + 1)
          rw [h1, ← mul_smul, ← pow_succ']
          exact ht
    exact hremove t ht

-- Induct on the number of forms still to remove from the prefix.
private theorem propagate (G : ℤ → AddSubgroup M) [DirectSum.Decomposition G]
    (hg : Compatible (K := K) (n := n) G)
    {m : ℤ} {a b j : ℕ} {e : Fin a → ℤ} {d : Fin b → ℤ}
    (p : (Fin a → S K n) →ₗ[S K n] M) (hp : Function.Surjective p)
    (he : ∀ i, e i ≤ m ∧ p (Pi.single i 1) ∈ G (e i))
    (r : Fin b → Fin a → S K n)
    (hr : ∀ l, d l ≤ m + 1 ∧ ∀ i (v : Fin (n + 1) →₀ ℕ),
      MvPolynomial.coeff v (r l i) ≠ 0 → (v.degree : ℤ) + e i = d l)
    (hker : LinearMap.ker p = Submodule.span (S K n) (Set.range r))
    (h : Fin j → S K n) (hh : ∀ i, (h i).IsHomogeneous 1)
    (htop : ∀ q : ℤ, m < q → ∀ x ∈ G q, x ∈ spanEarlier h j)
    (hbase : ∀ (i : Fin j) (x : M), x ∈ G (m + 1) →
      h i • x ∈ PreviousMultiples h i → x ∈ PreviousMultiples h i) :
    ∀ (i : Fin j) (q : ℤ), m < q → ∀ x ∈ G q,
      h i • x ∈ spanEarlier h i.val → x ∈ spanEarlier h i.val := by
  classical
  let H := pointGrade (n := n) G
  let D : Cell (n + 1) M →ₗ[S K n] Cell (n + 1) M := coordDiff (K := K)
  let zer : M →ₗ[S K n] Cell (n + 1) M := cellZero (n + 1)
  let first := Set.range (coordFirst (K := K) (n := n) (M := M))
  have hzero (c : ℕ) (q : ℤ) (hq : m < q) (x : M) (hx : x ∈ G q) :
      ∃ y ∈ H (q - 1), y ∈ first ∧ ModEq (pointSub (spanEarlier h c)) (D y) (zer x) := by
    obtain ⟨u, hu, hux⟩ := presentation_generates G hg p hp he hq hx
    refine ⟨coordFirst (K := K) u, cellFirst_mem _ (G (q - 1)) hu, ⟨u, rfl⟩, ?_⟩
    change ModEq _ (differential _ _ (cellFirst _ u)) (zer x)
    rw [diff_cellFirst, hux]
    exact mod_refl _ _
  have hfirst (c : ℕ) (q : ℤ) (hq : m < q) (y : Cell (n + 1) M)
      (hy : y ∈ H q) (hy1 : y ∈ first) (hyD : D y ∈ pointSub (spanEarlier h c)) :
      ∃ z ∈ H (q - 1), ModEq (pointSub (spanEarlier h c)) (D z) y := by
    obtain ⟨u, rfl⟩ := hy1
    have hu (i : Fin (n + 1)) : u i ∈ G q := by
      have hm := hy (singleMask (n + 1) i)
      rw [show coordFirst (K := K) u (singleMask (n + 1) i) = u i from eval_cellFirst _ _ _] at hm
      exact hm
    have hu0 : ∑ i, coord (K := K) i • u i ∈ spanEarlier h c := by
      have hm := hyD (fun _ => false)
      change differential _ _ (cellFirst _ u) (fun _ => false) ∈ spanEarlier h c at hm
      rw [diff_cellFirst, eval_cellZero] at hm
      exact hm
    obtain ⟨d', r', hr', hker'⟩ := prefix_kernel p hp (fun i => (he i).1) r hr hker h hh c
    obtain ⟨f, hf, hf0⟩ := presentation_relations G hg p hp (fun i => (he i).2)
      (spanEarlier h c) d' r' hr' hker' hq u hu hu0
    exact lift_first G hg p (spanEarlier h c) (prefix_project G hg hh c) u hu f hf hf0
  have haux : ∀ s c : ℕ, c + s = j →
      ExactAbove H m D (pointSub (spanEarlier h c)) ∧
      ∀ i : Fin j, c ≤ i.val → ∀ q : ℤ, m < q → ∀ x ∈ G q,
        h i • x ∈ spanEarlier h i.val → x ∈ spanEarlier h i.val := by
    intro s
    induction s with
    | zero =>
      intro c hc
      have hc' : c = j := by omega
      subst c
      constructor
      · intro q hq x hx _
        refine ⟨0, (H _).zero_mem, ?_⟩
        rw [map_zero, mod_zero]
        exact fun s => htop q hq _ (hx s)
      · intro i hi
        exact (by omega : False).elim
    | succ s ih =>
      intro c hc
      let i : Fin j := ⟨c, by omega⟩
      let P : Submodule (S K n) M := spanEarlier h c
      let Q : Submodule (S K n) M := spanEarlier h (c + 1)
      have hs : Q = P ⊔ multiple (h i) := prefix_succ h i
      have hpq : P ≤ Q := by rw [hs]; exact le_sup_left
      have hhq (x : M) : h i • x ∈ Q := by
        rw [hs]
        exact (le_sup_right : multiple (h i) ≤ P ⊔ multiple (h i)) (show h i • x ∈ multiple (h i) from ⟨x, rfl⟩)
      have hdivide (q : ℤ) (x : Cell (n + 1) M) (hx : x ∈ H q) (hxQ : x ∈ pointSub Q) :
          ∃ y ∈ H (q - 1), ModEq (pointSub P) x (h i • y) := by
        have hpoint (s : Fin (n + 1) → Bool) :
            ∃ y ∈ G (q - 1), x s - h i • y ∈ P := by
          have hm := hxQ s
          rw [hs, Submodule.mem_sup] at hm
          obtain ⟨a, ha, z, ⟨v, rfl⟩, haz⟩ := hm
          refine ⟨proj G (q - 1) v, proj_mem G _ _, ?_⟩
          have heq : (↑(1 : ℕ) : ℤ) + (q - 1) = q := by omega
          have he' := congrArg (proj G q) haz
          change proj G q (a + h i • v) = _ at he'
          rw [map_add, proj_self G (hx s)] at he'
          rw [← proj_smul G hg (hh i), heq, ← he', add_sub_cancel_right]
          exact prefix_project G hg hh c q ha
        choose y hy hym using hpoint
        exact ⟨y, hy, hym⟩
      obtain ⟨E, hE, hEP, hDE⟩ := homotopy G hg (hh i) P
      have hι (x : M) : zer x ∈ pointSub P ↔ x ∈ P := by
        constructor
        · intro hx
          have hm := hx (fun _ => false)
          change cellZero (R := S K n) (n + 1) x (fun _ => false) ∈ P at hm
          rwa [eval_cellZero] at hm
        · exact cellZero_mem _ P.toAddSubgroup
      have hpw (q : ℤ) (hi : ∀ x ∈ G q, h i • x ∈ P → x ∈ P)
          (y : Cell (n + 1) M) (hy : y ∈ H q) (hhy : h i • y ∈ pointSub P) :
          y ∈ pointSub P := fun s => hi _ (hy s) (hhy s)
      have hsm (q : ℤ) (y : Cell (n + 1) M) (hy : y ∈ H q) : h i • y ∈ H (q + 1) := by
        intro s
        rw [add_comm]
        exact hg 1 q _ _ (hh i) (hy s)
      have hsFirst (y : Cell (n + 1) M) (hy : y ∈ first) : h i • y ∈ first := by
        obtain ⟨u, rfl⟩ := hy
        exact ⟨h i • u, (coordFirst (K := K)).map_smul _ _⟩
      obtain ⟨hQ, hrest⟩ := ih (c + 1) (by omega)
      obtain ⟨hI, hP⟩ := koszul_step G H m P (pointSub P) (pointSub Q) (h i) D E zer first
        (coordDiff_grade G hg) hE (diff_sq _ _) hDE (coordDiff_sub P) hEP
        (fun x hx s => hpq (hx s)) (fun y s => hhq (y s)) hdivide hι hpw
        (hzero c) (hfirst c) hsm hsFirst (hbase i) hQ
      refine ⟨hP, fun l hl => ?_⟩
      by_cases he : l = i
      · subst l
        exact hI
      · have hlt : c + 1 ≤ l.val := by
          by_contra! hn
          exact he (Fin.ext (by change l.val = c; omega))
        exact hrest l hlt
  intro i
  exact (haux j 0 (by omega)).2 i (Nat.zero_le _)

end OMA.MO72739

open OMA.MO72739

theorem OMA.solution : type_of% @OMA.S_mo_72739.main := by
  intro K _ _ n M _ _ G _ hg m hp hc k hk
  obtain ⟨a, b, e, d, p, r, hp, he, hr, hker⟩ := hp
  obtain ⟨j, h, hh, hgen, hbase⟩ := hc
  have ht := prefix_top G hg (fun y hy => (hgen y).mp hy)
    (fun q hq x hx => presentation_generates G hg p hp he hq hx)
  exact finish G hg hk h hh ht (propagate G hg p hp he r hr hker h hh ht hbase)
