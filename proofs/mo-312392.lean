import OMAStatements.S_mo_312392
import Mathlib
-- Credit: @pankajarm
-- Proof of mo-312392: Lambda^k modules via Cauchy-Binet (Mathlib exterior powers), raising operators,
-- GL2(F2) = S3 classification, sl3 Steinberg module.


namespace OMA.S_mo_312392

def bZ (b : Bool) : ZMod 2 := if b then 1 else 0

theorem bZ_xor (a b : Bool) : bZ (xor a b) = bZ a + bZ b := by
  cases a <;> cases b <;> decide
theorem bZ_and (a b : Bool) : bZ (a && b) = bZ a * bZ b := by
  cases a <;> cases b <;> decide
theorem bZ_inj {a b : Bool} (h : bZ a = bZ b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
theorem bZ_true : bZ true = 1 := rfl
theorem bZ_decide (p : Prop) [Decidable p] : bZ (decide p) = if p then 1 else 0 := by
  by_cases h : p <;> simp [h, bZ]

theorem boolSumE {α : Type} (l : List α) (f : α → Bool) :
    bZ (boolSum l f) = (l.map (fun x => bZ (f x))).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [boolSum, bZ_xor, ih, List.map_cons, List.sum_cons]

theorem boolProdE {α : Type} (l : List α) (f : α → Bool) :
    bZ (boolProd l f) = (l.map (fun x => bZ (f x))).prod := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [boolProd, bZ_and, ih, List.map_cons, List.prod_cons]

def toM {n : Nat} (A : Mat2 n) : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.of fun i j => bZ (A i j)

theorem toM_mul {n : Nat} (A B : Mat2 n) : toM (mat2Mul A B) = toM A * toM B := by
  ext i j
  simp only [toM, mat2Mul, Matrix.of_apply, boolSumE, bZ_and, Matrix.mul_apply, Fin.sum_univ_def]

theorem toM_one (n : Nat) : toM (mat2One n) = 1 := by
  ext i j
  simp only [toM, mat2One, Matrix.of_apply, bZ_decide, Matrix.one_apply]

theorem toM_inj {n : Nat} {A B : Mat2 n} (h : toM A = toM B) : A = B := by
  funext i j
  exact bZ_inj (congrFun (congrFun h i) j)

theorem gl2ext {n : Nat} {A B : GL2 n} (h1 : A.mat = B.mat) (h2 : A.inv = B.inv) : A = B := by
  cases A; cases B; simp only at h1 h2; subst h1; subst h2; rfl

theorem mat2Mul_assoc {n : Nat} (A B C : Mat2 n) : mat2Mul (mat2Mul A B) C = mat2Mul A (mat2Mul B C) :=
  toM_inj (by simp only [toM_mul, mul_assoc])
theorem mat2One_mul {n : Nat} (A : Mat2 n) : mat2Mul (mat2One n) A = A :=
  toM_inj (by simp only [toM_mul, toM_one, one_mul])
theorem mat2Mul_one {n : Nat} (A : Mat2 n) : mat2Mul A (mat2One n) = A :=
  toM_inj (by simp only [toM_mul, toM_one, mul_one])

theorem utE {n : Nat} (A : GL2 n) : IsUpperUnitriangular A ↔
    (∀ i, toM A.mat i i = 1) ∧ ∀ i j : Fin n, j < i → toM A.mat i j = 0 := by
  unfold IsUpperUnitriangular
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i => by simp [toM, h1 i, bZ], fun i j h => by simp [toM, h2 i j h, bZ]⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => bZ_inj (h1 i), fun i j h => bZ_inj (h2 i j h)⟩

theorem utMulM {n : Nat} (X Y : Matrix (Fin n) (Fin n) (ZMod 2))
    (hX : ∀ i j : Fin n, j < i → X i j = 0) (hY : ∀ i j : Fin n, j < i → Y i j = 0) :
    (∀ i j : Fin n, j < i → (X * Y) i j = 0) ∧ ∀ i, (X * Y) i i = X i i * Y i i := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k < i
    · rw [hX i k hk, zero_mul]
    · rw [hY k j (lt_of_lt_of_le hij (not_lt.1 hk)), mul_zero]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with h | h
      · rw [hX i k h, zero_mul]
      · rw [hY k i h, mul_zero]
    · simp


theorem memInsertAt {α : Type} (x : α) (t p : List α) :
    p ∈ insertAt x t ↔ ∃ l1 l2, t = l1 ++ l2 ∧ p = l1 ++ x :: l2 := by
  induction t generalizing p with
  | nil =>
    simp only [insertAt, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨[], [], rfl, rfl⟩
    · rintro ⟨l1, l2, h, rfl⟩
      rw [List.nil_eq, List.append_eq_nil_iff] at h
      obtain ⟨rfl, rfl⟩ := h; rfl
  | cons a t ih =>
    simp only [insertAt, List.mem_cons, List.mem_map, ih]
    constructor
    · rintro (rfl | ⟨q, ⟨l1, l2, rfl, rfl⟩, rfl⟩)
      · exact ⟨[], a :: t, rfl, rfl⟩
      · exact ⟨a :: l1, l2, rfl, rfl⟩
    · rintro ⟨l1, l2, h, rfl⟩
      cases l1 with
      | nil => left; simp only [List.nil_append] at h ⊢; rw [h]
      | cons b l1 =>
        right
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨l1 ++ x :: l2, ⟨l1, l2, rfl, rfl⟩, rfl⟩

theorem memListPerms {α : Type} (l p : List α) : p ∈ listPerms l ↔ p.Perm l := by
  induction l generalizing p with
  | nil => simp [listPerms]
  | cons a t ih =>
    simp only [listPerms, List.mem_flatMap, memInsertAt, ih]
    constructor
    · rintro ⟨q, hq, l1, l2, rfl, rfl⟩
      exact List.perm_middle.trans (List.Perm.cons a hq)
    · intro hp
      have ha : a ∈ p := hp.symm.subset List.mem_cons_self
      obtain ⟨l1, l2, rfl⟩ := List.append_of_mem ha
      refine ⟨l1 ++ l2, ?_, l1, l2, rfl, rfl⟩
      exact (List.perm_middle.symm.trans hp).cons_inv

theorem nodupInsertAt {α : Type} (x : α) (t : List α) (hx : x ∉ t) : (insertAt x t).Nodup := by
  induction t with
  | nil => simp [insertAt]
  | cons a t ih =>
    simp only [insertAt]
    have hxa : x ≠ a := fun h => hx (h ▸ List.mem_cons_self)
    have hxt : x ∉ t := fun h => hx (List.mem_cons_of_mem _ h)
    refine List.nodup_cons.2 ⟨?_, (ih hxt).map (fun _ _ h => List.cons_injective h)⟩
    simp only [List.mem_map, not_exists, not_and]
    intro q _ h
    simp only [List.cons.injEq] at h
    exact hxa h.1.symm

theorem eraseInsert {α : Type} [DecidableEq α] (x : α) (q p : List α) (hx : x ∉ q)
    (hp : p ∈ insertAt x q) : p.erase x = q := by
  rw [memInsertAt] at hp
  obtain ⟨l1, l2, rfl, rfl⟩ := hp
  have : x ∉ l1 := fun h => hx (List.mem_append_left _ h)
  rw [List.erase_append_right _ this, List.erase_cons_head]

theorem nodupListPerms {α : Type} (l : List α) (hl : l.Nodup) : (listPerms l).Nodup := by
  classical
  induction l with
  | nil => simp [listPerms]
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    simp only [listPerms]
    rw [List.nodup_flatMap]
    refine ⟨fun q hq => nodupInsertAt a q (fun h => hl.1 (((memListPerms t q).1 hq).subset h)), ?_⟩
    refine (ih hl.2).pairwise_of_forall_ne (fun q1 h1 q2 h2 hne => ?_)
    have ha1 : a ∉ q1 := fun h => hl.1 (((memListPerms t q1).1 h1).subset h)
    have ha2 : a ∉ q2 := fun h => hl.1 (((memListPerms t q2).1 h2).subset h)
    show List.Disjoint (insertAt a q1) (insertAt a q2)
    rw [List.disjoint_left]
    intro p hp1 hp2
    exact hne ((eraseInsert a q1 p ha1 hp1).symm.trans (eraseInsert a q2 p ha2 hp2))

theorem ofFnPerm {k : Nat} (σ : Equiv.Perm (Fin k)) : (List.ofFn σ).Perm (List.finRange k) := by
  rw [List.perm_ext_iff_of_nodup]
  · intro x; simp only [List.mem_ofFn, List.mem_finRange, iff_true]; exact ⟨σ.symm x, by simp⟩
  · exact List.nodup_ofFn.2 σ.injective
  · exact List.nodup_finRange k

theorem permOfList {k : Nat} (p : List (Fin k)) (hp : p.Perm (List.finRange k)) :
    ∃ σ : Equiv.Perm (Fin k), List.ofFn σ = p := by
  have hlen : p.length = k := by rw [hp.length_eq, List.length_finRange]
  have hnd : p.Nodup := hp.nodup_iff.2 (List.nodup_finRange k)
  let f : Fin k → Fin k := fun r => p[r.val]'(by omega)
  have hf : Function.Injective f := by
    intro a b h
    have := (List.Nodup.getElem_inj_iff hnd).1 h
    exact Fin.ext this
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), ?_⟩
  apply List.ext_getElem
  · simp [hlen]
  · intro r h1 h2
    simp [f]

theorem sumListPerms {k : Nat} {M : Type} [AddCommMonoid M] (g : List (Fin k) → M) :
    ((listPerms (List.finRange k)).map g).sum = ∑ σ : Equiv.Perm (Fin k), g (List.ofFn σ) := by
  classical
  have hperm : (listPerms (List.finRange k)).Perm
      ((Finset.univ : Finset (Equiv.Perm (Fin k))).toList.map (fun σ : Equiv.Perm (Fin k) => List.ofFn (σ : Fin k → Fin k))) := by
    rw [List.perm_ext_iff_of_nodup (nodupListPerms _ (List.nodup_finRange k))]
    · intro p
      rw [memListPerms]
      simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
      constructor
      · intro hp; exact permOfList p hp
      · rintro ⟨σ, rfl⟩; exact ofFnPerm σ
    · exact (Finset.nodup_toList _).map (fun a b h => Equiv.ext (fun x => congrFun (List.ofFn_injective h) x))
  rw [(hperm.map g).sum_eq, List.map_map, Finset.sum_map_toList]
  rfl

theorem detE {k : Nat} (M : Mat2 k) : bZ (detBool M) = (toM M).det := by
  unfold detBool
  rw [boolSumE, sumListPerms, ← Matrix.det_transpose, Matrix.det_apply]
  apply Finset.sum_congr rfl
  intro σ _
  rw [boolProdE, ← Fin.prod_univ_def]
  have hs : ((Equiv.Perm.sign σ : ℤ) : ZMod 2) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> decide
  rw [Units.smul_def, zsmul_eq_mul, hs, one_mul]
  apply Finset.prod_congr rfl
  intro r _
  simp [toM]

theorem permSq {n : Nat} (σ : Equiv.Perm (Fin n)) (hσ : ∀ r, σ (σ r) = r) (P : Mat2 n)
    (hP : ∀ r c, P r c = decide (c = σ r)) : mat2Mul P P = mat2One n := by
  apply toM_inj
  rw [toM_mul, toM_one]
  ext r c
  simp only [Matrix.mul_apply, toM, Matrix.of_apply, hP, bZ_decide, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ r)]
  · simp only [if_true, one_mul, hσ]
    by_cases h : r = c
    · subst h; simp
    · simp [h, Ne.symm h]
  · intro k _ hk; simp [hk]
  · simp

theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> decide

theorem transvSq {n : Nat} (i j : Fin n) (hij : i ≠ j) :
    mat2Mul (mat2Transv i j) (mat2Transv i j) = mat2One n := by
  apply toM_inj
  have hT : toM (mat2Transv i j) = 1 + Matrix.single i j 1 := by
    ext r c
    simp only [toM, mat2Transv, Matrix.of_apply, bZ_xor, bZ_decide, Matrix.add_apply,
      Matrix.one_apply, Matrix.single_apply]
    by_cases h1 : r = i <;> by_cases h2 : c = j <;> grind
  rw [toM_mul, toM_one, hT]
  have hXX : (Matrix.single i j (1 : ZMod 2)) * Matrix.single i j 1 = 0 :=
    by apply Matrix.single_mul_single_of_ne; exact hij.symm
  have hXX2 : (Matrix.single i j (1 : ZMod 2)) + Matrix.single i j 1 = 0 := by
    ext r c; simp only [Matrix.add_apply, Matrix.zero_apply]; exact zmod2_add_self _
  calc (1 + Matrix.single i j (1 : ZMod 2)) * (1 + Matrix.single i j 1)
      = 1 + (Matrix.single i j 1 + Matrix.single i j 1) + Matrix.single i j 1 * Matrix.single i j 1 := by
        noncomm_ring
    _ = 1 := by rw [hXX, hXX2]; simp

theorem detOne {n : Nat} (A : GL2 n) : detBool A.mat = true := by
  have h : (toM A.mat).det * (toM A.inv).det = 1 := by
    rw [← Matrix.det_mul, ← toM_mul, A.mul_inv, toM_one, Matrix.det_one]
  have h2 : (toM A.mat).det = 1 := by
    have key : ∀ x y : ZMod 2, x * y = 1 → x = 1 := by decide
    exact key _ _ h
  apply bZ_inj
  rw [detE, h2]; rfl

theorem part1 : ∀ n : Nat,
      (∀ A B C : GL2 n, gl2Mul (gl2Mul A B) C = gl2Mul A (gl2Mul B C)) ∧
      (∀ A : GL2 n, gl2Mul (gl2One n) A = A ∧ gl2Mul A (gl2One n) = A) ∧
      (∀ A : GL2 n, gl2Mul (gl2Inv A) A = gl2One n ∧ gl2Mul A (gl2Inv A) = gl2One n) ∧
      (IsUpperUnitriangular (gl2One n) ∧
        (∀ A B : GL2 n, IsUpperUnitriangular A → IsUpperUnitriangular B → IsUpperUnitriangular (gl2Mul A B)) ∧
        (∀ A : GL2 n, IsUpperUnitriangular A → IsUpperUnitriangular (gl2Inv A))) ∧
      (∀ i j : Fin n, i ≠ j → ∃ E : GL2 n, E.mat = mat2Transv i j ∧ gl2Mul E E = gl2One n) ∧
      (∀ i j : Fin n, ∃ P : GL2 n, P.mat = mat2Swap i j ∧ gl2Mul P P = gl2One n) ∧
      (∀ A : GL2 n, detBool A.mat = true) := by
  intro n
  refine ⟨fun A B C => gl2ext (mat2Mul_assoc _ _ _) (mat2Mul_assoc _ _ _).symm,
    fun A => ⟨gl2ext (mat2One_mul _) (mat2Mul_one _), gl2ext (mat2Mul_one _) (mat2One_mul _)⟩,
    fun A => ⟨gl2ext A.inv_mul A.inv_mul, gl2ext A.mul_inv A.mul_inv⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [utE]
    simp only [gl2One, toM_one]
    exact ⟨fun i => by simp, fun i j h => by simp [Matrix.one_apply]; exact (ne_of_lt h).symm⟩
  · intro A B hA hB
    rw [utE] at *
    have h := utMulM _ _ hA.2 hB.2
    simp only [gl2Mul, toM_mul]
    exact ⟨fun i => by rw [h.2, hA.1, hB.1, one_mul], h.1⟩
  · intro A hA
    rw [utE] at *
    have hAB : toM A.mat * toM A.inv = 1 := by rw [← toM_mul, A.mul_inv, toM_one]
    have hBA : toM A.inv * toM A.mat = 1 := by rw [← toM_mul, A.inv_mul, toM_one]
    letI : Invertible (toM A.mat) := ⟨toM A.inv, hBA, hAB⟩
    have hinv : (toM A.mat)⁻¹ = toM A.inv := Matrix.inv_eq_right_inv hAB
    have hbt : Matrix.BlockTriangular (toM A.mat) id := fun i j h => hA.2 i j h
    have hbt' := Matrix.blockTriangular_inv_of_blockTriangular hbt
    rw [hinv] at hbt'
    have h2 : ∀ i j : Fin n, j < i → toM A.inv i j = 0 := fun i j h => hbt' h
    have h := utMulM _ _ hA.2 h2
    refine ⟨fun i => ?_, h2⟩
    have := h.2 i
    rw [hAB, hA.1, one_mul] at this
    simp only [gl2Inv]
    rw [← this]; simp
  · intro i j hij
    exact ⟨⟨_, _, transvSq i j hij, transvSq i j hij⟩, rfl, gl2ext (transvSq i j hij) (transvSq i j hij)⟩
  · intro i j
    have hP : ∀ r c, mat2Swap i j r c = decide (c = Equiv.swap i j r) := by
      intro r c
      simp only [mat2Swap, Equiv.swap_apply_def]
      split_ifs <;> simp [eq_comm]
    have h := permSq (Equiv.swap i j) (fun r => Equiv.swap_apply_self i j r) _ hP
    exact ⟨⟨_, _, h, h⟩, rfl, gl2ext h h⟩
  · exact detOne

end OMA.S_mo_312392

namespace OMA.S_mo_312392

instance kZero (K : Char2Field) : Zero K.carrier := ⟨K.zero⟩
instance kOne (K : Char2Field) : One K.carrier := ⟨K.one⟩
instance kAdd (K : Char2Field) : Add K.carrier := ⟨K.add⟩
instance kNeg (K : Char2Field) : Neg K.carrier := ⟨fun x => x⟩
instance kMul (K : Char2Field) : Mul K.carrier := ⟨K.mul⟩
instance kSub (K : Char2Field) : Sub K.carrier := ⟨K.add⟩

instance kACG (K : Char2Field) : AddCommGroup K.carrier where
  add_assoc := K.add_assoc
  zero_add := K.zero_add
  add_zero := fun a => by
    show K.add a K.zero = a
    rw [K.add_comm]; exact K.zero_add a
  add_comm := K.add_comm
  neg_add_cancel := K.add_self
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg := fun _ _ => rfl

theorem kMulZero (K : Char2Field) (a : K.carrier) : K.mul a K.zero = K.zero := by
  have h : K.mul a K.zero = K.add (K.mul a K.zero) (K.mul a K.zero) := by
    rw [← K.left_distrib, K.zero_add]
  have h2 : (K.mul a K.zero : K.carrier) + K.mul a K.zero = K.mul a K.zero + 0 := by
    show K.add _ _ = K.add _ K.zero
    rw [← h]; rw [K.add_comm]; exact (K.zero_add _).symm
  exact add_left_cancel h2

instance kCR (K : Char2Field) : CommRing K.carrier where
  mul_assoc := K.mul_assoc
  one_mul := K.one_mul
  mul_one := fun a => by
    show K.mul a K.one = a
    rw [K.mul_comm]; exact K.one_mul a
  left_distrib := K.left_distrib
  right_distrib := fun a b c => by
    show K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c)
    rw [K.mul_comm, K.left_distrib, K.mul_comm c, K.mul_comm c]
  zero_mul := fun a => by
    show K.mul K.zero a = K.zero
    rw [K.mul_comm]; exact kMulZero K a
  mul_zero := kMulZero K
  mul_comm := K.mul_comm
  npow := npowRec

theorem kM (K : Char2Field) (a b : K.carrier) : K.mul a b = a * b := rfl
theorem kA (K : Char2Field) (a b : K.carrier) : K.add a b = a + b := rfl
theorem kZ (K : Char2Field) : K.zero = 0 := rfl
theorem kO (K : Char2Field) : K.one = 1 := rfl
theorem kSelf (K : Char2Field) (a : K.carrier) : a + a = 0 := K.add_self a
theorem kNegE (K : Char2Field) (a : K.carrier) : -a = a := rfl
theorem kInv (K : Char2Field) (a : K.carrier) (h : a ≠ 0) : a * K.inv a = 1 := K.mul_inv_cancel h
theorem kNe (K : Char2Field) : (0 : K.carrier) ≠ 1 := K.zero_ne_one

theorem fieldSumE (K : Char2Field) {α : Type} (l : List α) (f : α → K.carrier) :
    fieldSum K l f = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [fieldSum, List.map_cons, List.sum_cons, ih]; rfl

theorem fieldSumFin (K : Char2Field) {n : Nat} (f : Fin n → K.carrier) :
    fieldSum K (List.finRange n) f = ∑ i, f i := by
  rw [fieldSumE, Fin.sum_univ_def]

theorem frobAdd (K : Char2Field) (r : Nat) (x y : K.carrier) :
    frobPow K r (x + y) = frobPow K r x + frobPow K r y := by
  induction r with
  | zero => rfl
  | succ r ih =>
    show (frobPow K r (x + y)) * (frobPow K r (x + y)) = frobPow K r x * frobPow K r x + frobPow K r y * frobPow K r y
    rw [ih]
    have := kSelf K (frobPow K r x * frobPow K r y)
    linear_combination this

theorem frobMul (K : Char2Field) (r : Nat) (x y : K.carrier) :
    frobPow K r (x * y) = frobPow K r x * frobPow K r y := by
  induction r with
  | zero => rfl
  | succ r ih =>
    show (frobPow K r (x * y)) * (frobPow K r (x * y)) = frobPow K r x * frobPow K r x * (frobPow K r y * frobPow K r y)
    rw [ih]; ring

theorem frobZero (K : Char2Field) (r : Nat) : frobPow K r 0 = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => show frobPow K r 0 * frobPow K r 0 = 0; rw [ih, mul_zero]

theorem frobOne (K : Char2Field) (r : Nat) : frobPow K r 1 = 1 := by
  induction r with
  | zero => rfl
  | succ r ih => show frobPow K r 1 * frobPow K r 1 = 1; rw [ih, mul_one]

theorem frobSum (K : Char2Field) (r : Nat) {n : Nat} (f : Fin n → K.carrier) :
    frobPow K r (∑ i, f i) = ∑ i, frobPow K r (f i) := by
  induction n with
  | zero => simp [frobZero]
  | succ n ih => rw [Fin.sum_univ_castSucc, frobAdd, ih, Fin.sum_univ_castSucc]

theorem frobIte (K : Char2Field) (r : Nat) (p : Prop) [Decidable p] :
    frobPow K r (if p then 1 else 0) = if p then 1 else 0 := by
  split_ifs
  · exact frobOne K r
  · exact frobZero K r

theorem frobAct (K : Char2Field) {n : Nat} (r : Nat) (g : GLK K n) (v : Fin n → K.carrier) (i : Fin n) :
    frobTwistAct K r g v i = ∑ j, frobPow K r (g.mat i j) * v j := by
  unfold frobTwistAct; rw [fieldSumFin]; rfl

def twistM (K : Char2Field) (n r : Nat) : GLKMod K n (Fin n → K.carrier) where
  zero := fun _ => K.zero
  add := fun u v i => K.add (u i) (v i)
  smul := fun c v i => K.mul c (v i)
  act := frobTwistAct K r
  add_assoc := fun u v w => funext fun i => K.add_assoc _ _ _
  add_comm := fun u v => funext fun i => K.add_comm _ _
  zero_add := fun u => funext fun i => K.zero_add _
  add_self := fun u => funext fun i => K.add_self _
  smul_add := fun c u v => funext fun i => K.left_distrib _ _ _
  add_smul := fun c d u => funext fun i => by simp only [kM, kA]; ring
  mul_smul := fun c d u => funext fun i => K.mul_assoc _ _ _
  one_smul := fun u => funext fun i => K.one_mul _
  act_one := fun g hg u => funext fun i => by
    rw [frobAct, hg]
    simp only [matKOne, kO, kZ, frobIte]
    simp
  act_mul := fun g h gh hgh u => funext fun i => by
    rw [frobAct, frobAct, hgh]
    simp only [frobAct, glkMulMat, matKMul, fieldSumFin, kM, frobSum, frobMul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl; intro k _; ring
  act_add := fun g u v => funext fun i => by
    show frobTwistAct K r g _ i = frobTwistAct K r g u i + frobTwistAct K r g v i
    simp only [frobAct, kA, mul_add, Finset.sum_add_distrib]
  act_smul := fun g c u => funext fun i => by
    show frobTwistAct K r g _ i = c * frobTwistAct K r g u i
    simp only [frobAct, kM, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; ring

end OMA.S_mo_312392
namespace OMA.S_mo_312392

theorem matKMulE (K : Char2Field) {n : Nat} (A B : MatK K n) :
    matKMul K A B = ((Matrix.of A) * (Matrix.of B) : Matrix (Fin n) (Fin n) K.carrier) := by
  funext i j
  unfold matKMul
  rw [fieldSumFin, Matrix.mul_apply]; rfl

theorem matKOneE (K : Char2Field) (n : Nat) :
    matKOne K n = ((1 : Matrix (Fin n) (Fin n) K.carrier) : Fin n → Fin n → K.carrier) := by
  funext i j
  simp only [matKOne, Matrix.one_apply]; rfl

def tMat (K : Char2Field) {n : Nat} (i j : Fin n) : MatK K n :=
  ((1 : Matrix (Fin n) (Fin n) K.carrier) + Matrix.single i j 1 : Matrix (Fin n) (Fin n) K.carrier)

theorem tMatSq (K : Char2Field) {n : Nat} (i j : Fin n) (hij : i ≠ j) :
    matKMul K (tMat K i j) (tMat K i j) = matKOne K n := by
  rw [matKMulE, matKOneE]
  have hXX : (Matrix.single i j (1 : K.carrier)) * Matrix.single i j 1 = 0 := by
    apply Matrix.single_mul_single_of_ne; exact hij.symm
  have hXX2 : (Matrix.single i j (1 : K.carrier)) + Matrix.single i j 1 = 0 := by
    ext r c; simp only [Matrix.add_apply, Matrix.zero_apply]; exact kSelf K _
  show (1 + Matrix.single i j (1 : K.carrier)) * (1 + Matrix.single i j 1) = 1
  calc (1 + Matrix.single i j (1 : K.carrier)) * (1 + Matrix.single i j 1)
      = 1 + (Matrix.single i j 1 + Matrix.single i j 1) + Matrix.single i j 1 * Matrix.single i j 1 := by
        noncomm_ring
    _ = 1 := by rw [hXX, hXX2]; simp

def tGL (K : Char2Field) {n : Nat} (i j : Fin n) (hij : i ≠ j) : GLK K n :=
  ⟨tMat K i j, tMat K i j, tMatSq K i j hij, tMatSq K i j hij⟩

theorem tAct (K : Char2Field) {n : Nat} (r : Nat) (i j : Fin n) (hij : i ≠ j) (v : Fin n → K.carrier) :
    frobTwistAct K r (tGL K i j hij) v = fun l => v l + if l = i then v j else 0 := by
  funext l
  rw [frobAct]
  simp only [tGL, tMat, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, frobAdd, frobIte, add_mul,
    Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
  by_cases h : i = l <;> simp [h, eq_comm]

def eB (K : Char2Field) {n : Nat} (l : Fin n) : Fin n → K.carrier := fun m => if m = l then 1 else 0

theorem twistSimple (K : Char2Field) (n r : Nat) (hn : 2 ≤ n) : IsSimpleModK (twistM K n r) := by
  refine ⟨⟨fun _ => 1, fun h => kNe K (congrFun h ⟨0, by omega⟩).symm⟩, fun S hS => ?_⟩
  obtain ⟨hS0, hSa, hSs, hSg⟩ := hS
  by_cases hex : ∃ v, S v ∧ v ≠ (twistM K n r).zero
  · right
    obtain ⟨v, hv, hv0⟩ := hex
    -- step A
    have stepA : ∀ w, S w → ∀ j, w j ≠ 0 → ∀ i, i ≠ j → S (eB K i) := by
      intro w hw j hj i hij
      have h1 := hSa _ _ (hSg (tGL K i j hij) w hw) hw
      have h2 := hSs (K.inv (w j)) _ h1
      convert h2 using 1
      funext l
      show eB K i l = K.inv (w j) * ((frobTwistAct K r (tGL K i j hij) w l) + w l)
      rw [tAct]
      simp only [eB]
      by_cases hl : l = i
      · simp only [hl, if_true]
        rw [show w i + w j + w i = w j by linear_combination kSelf K (w i), mul_comm, kInv K _ hj]
      · simp only [hl, if_false, add_zero, kSelf, mul_zero]
    have hvj : ∃ j, v j ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hv0 (funext hc)
    obtain ⟨j, hj⟩ := hvj
    have hall : ∀ l, S (eB K l) := by
      intro l
      by_cases hl : l = j
      · subst hl
        let i : Fin n := if l.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
        have hil : i ≠ l := by
          intro h; apply_fun Fin.val at h; simp only [i] at h; split_ifs at h <;> simp at h <;> omega
        have hei := stepA v hv l hj i hil
        exact stepA _ hei i (by simp [eB]; exact (kNe K).symm) l (Ne.symm hil)
      · exact stepA v hv j hj l hl
    intro u
    have hpart : ∀ m : Nat, S (fun l : Fin n => if l.val < m then u l else 0) := by
      intro m
      induction m with
      | zero => convert hS0 using 1; funext l; simp; rfl
      | succ m ih =>
        by_cases hm : m < n
        · have := hSa _ _ ih (hSs (u ⟨m, hm⟩) _ (hall ⟨m, hm⟩))
          convert this using 1
          funext l
          show _ = (if l.val < m then u l else 0) + u ⟨m, hm⟩ * eB K ⟨m, hm⟩ l
          simp only [eB]
          by_cases h1 : l.val < m
          · have : l ≠ ⟨m, hm⟩ := fun h => by rw [h] at h1; exact lt_irrefl _ h1
            simp [h1, this, Nat.lt_succ_of_lt h1]
          · by_cases h2 : l.val = m
            · have : l = ⟨m, hm⟩ := Fin.ext h2
              subst this; simp
            · have h3 : ¬ l.val < m + 1 := by omega
              simp [h1, h2, h3, Fin.ext_iff]
        · convert ih using 1
          funext l
          have h1 : l.val < m := by omega
          simp [h1, Nat.lt_succ_of_lt h1]
    convert hpart n using 1
    funext l; simp [l.isLt]
  · left
    intro u hu
    by_contra h
    exact hex ⟨u, hu, h⟩

theorem twistNoIso (K : Char2Field) (n : Nat) (hn : 2 ≤ n) (r₁ r₂ : Nat)
    (hα : ∃ α : K.carrier, frobPow K r₁ α ≠ frobPow K r₂ α) :
    ¬ Nonempty (ModIsoK (twistM K n r₁) (twistM K n r₂)) := by
  rintro ⟨f⟩
  obtain ⟨α, hα⟩ := hα
  have hα0 : α ≠ 0 := by
    rintro rfl; exact hα (by rw [frobZero, frobZero])
  let sc : MatK K n := fun a b => if a = b then α else 0
  let sci : MatK K n := fun a b => if a = b then K.inv α else 0
  have h1 : matKMul K sc sci = matKOne K n := by
    funext a b
    simp only [matKMul, fieldSumFin, matKOne, sc, sci, kM, ite_mul, zero_mul, mul_ite, mul_zero]
    simp [kInv K α hα0, kO, kZ]
  have h2 : matKMul K sci sc = matKOne K n := by
    funext a b
    simp only [matKMul, fieldSumFin, matKOne, sc, sci, kM, ite_mul, zero_mul, mul_ite, mul_zero]
    simp [mul_comm (K.inv α), kInv K α hα0, kO, kZ]
  let g : GLK K n := ⟨sc, sci, h1, h2⟩
  have hact : ∀ r (v : Fin n → K.carrier), frobTwistAct K r g v = fun l => frobPow K r α * v l := by
    intro r v; funext l
    rw [frobAct]
    simp only [g, sc]
    have : ∀ j, frobPow K r (if l = j then α else 0) * v j = if l = j then frobPow K r α * v l else 0 := by
      intro j; split_ifs with h
      · subst h; rfl
      · rw [frobZero, zero_mul]
    simp only [this]; simp
  have key : ∀ u, f.toFun u = (twistM K n r₂).zero := by
    intro u
    have e1 := f.map_act g u
    have e2 := f.map_smul (frobPow K r₁ α) u
    have e3 : (twistM K n r₁).act g u = (twistM K n r₁).smul (frobPow K r₁ α) u := by
      show frobTwistAct K r₁ g u = _
      rw [hact]; rfl
    rw [e3, e2] at e1
    funext l
    have := congrFun e1 l
    change frobPow K r₁ α * f.toFun u l = frobTwistAct K r₂ g (f.toFun u) l at this
    rw [hact] at this
    simp only at this
    have hne : frobPow K r₁ α - frobPow K r₂ α ≠ 0 := sub_ne_zero.2 hα
    have : (frobPow K r₁ α - frobPow K r₂ α) * f.toFun u l = 0 := by rw [sub_mul, this, sub_self]
    calc f.toFun u l = (K.inv (frobPow K r₁ α - frobPow K r₂ α) * (frobPow K r₁ α - frobPow K r₂ α)) * f.toFun u l := by
          rw [mul_comm (K.inv _), kInv K _ hne, one_mul]
      _ = K.inv (frobPow K r₁ α - frobPow K r₂ α) * ((frobPow K r₁ α - frobPow K r₂ α) * f.toFun u l) := by ring
      _ = 0 := by rw [this, mul_zero]
  have := f.left_inv (fun _ => 1)
  have h0 := f.left_inv (twistM K n r₁).zero
  rw [key] at this h0
  rw [this] at h0
  exact kNe K (congrFun h0 ⟨0, by omega⟩).symm

theorem part4 :
    (∀ (K : Char2Field) (n : Nat), 2 ≤ n →
      ∃ twistMod : Nat → GLKMod K n (Fin n → K.carrier),
        (∀ r : Nat,
          (twistMod r).add = (fun u v i => K.add (u i) (v i)) ∧
          (twistMod r).smul = (fun c v i => K.mul c (v i)) ∧
          (twistMod r).act = frobTwistAct K r ∧
          IsSimpleModK (twistMod r)) ∧
        (∀ r₁ r₂ : Nat, (∃ α : K.carrier, frobPow K r₁ α ≠ frobPow K r₂ α) →
          ¬ Nonempty (ModIsoK (twistMod r₁) (twistMod r₂)))) ∧
    ((∀ (r : Nat) (x : f2Field.carrier), frobPow f2Field r x = x) ∧
      (∃ α : f4Field.carrier, frobPow f4Field 0 α ≠ frobPow f4Field 1 α)) := by
  refine ⟨fun K n hn => ⟨twistM K n, fun r => ⟨rfl, rfl, rfl, twistSimple K n r hn⟩,
    fun r₁ r₂ h => twistNoIso K n hn r₁ r₂ h⟩, ⟨?_, ⟨(false, true), by change ((false, true) : Bool × Bool) ≠ ((true, true) : Bool × Bool); decide⟩⟩⟩
  intro r x
  induction r with
  | zero => rfl
  | succ r ih =>
    show (frobPow f2Field r x && frobPow f2Field r x) = x
    rw [ih]; cases x <;> rfl

end OMA.S_mo_312392


namespace OMA.S_mo_312392

open Classical in
noncomputable instance kField (K : Char2Field) : Field K.carrier :=
  { kCR K with
    inv := fun a => if a = 0 then 0 else K.inv a
    exists_pair_ne := ⟨0, 1, kNe K⟩
    mul_inv_cancel := fun a ha => by
      show a * (if a = 0 then 0 else K.inv a) = 1
      rw [if_neg ha]; exact kInv K a ha
    inv_zero := by
      show (if (0 : K.carrier) = 0 then 0 else K.inv 0) = 0
      rw [if_pos rfl]
    nnqsmul := _
    qsmul := _ }

instance kChar2 (K : Char2Field) : CharP K.carrier 2 :=
  CharTwo.of_one_ne_zero_of_two_eq_zero (kNe K).symm (by
    rw [← one_add_one_eq_two]; exact kSelf K 1)

noncomputable def zk (K : Char2Field) : ZMod 2 →+* K.carrier := ZMod.castHom (dvd_refl 2) K.carrier

theorem boolToKE (K : Char2Field) (b : Bool) : boolToK K b = zk K (bZ b) := by
  cases b <;> simp [boolToK, bZ] <;> rfl

/-! KSub infrastructure -/

theorem ksubSM {n k : Nat} (S : KSub n k) : StrictMono S.fn := fun a b h => S.strict a b h

def fs {n k : Nat} (S : KSub n k) : Finset (Fin n) := Finset.univ.image S.fn

theorem fsCard {n k : Nat} (S : KSub n k) : (fs S).card = k := by
  rw [fs, Finset.card_image_of_injective _ (ksubSM S).injective, Finset.card_univ, Fintype.card_fin]

theorem memFs {n k : Nat} (S : KSub n k) (x : Fin n) : x ∈ fs S ↔ ∃ a, S.fn a = x := by
  simp [fs]

theorem kext {n k : Nat} {S T : KSub n k} (h : S.fn = T.fn) : S = T := by
  cases S; cases T; simp only at h; subst h; rfl

theorem fnEq {n k : Nat} (S : KSub n k) : S.fn = (fs S).orderEmbOfFin (fsCard S) :=
  Finset.orderEmbOfFin_unique (fsCard S) (fun x => by rw [memFs]; exact ⟨x, rfl⟩) (ksubSM S)

theorem fsInj {n k : Nat} {S T : KSub n k} (h : fs S = fs T) : S = T := by
  apply kext
  rw [fnEq T]
  exact Finset.orderEmbOfFin_unique (fsCard T) (fun x => by rw [← h, memFs]; exact ⟨x, rfl⟩) (ksubSM S)

def mkS {n k : Nat} (s : Finset (Fin n)) (h : s.card = k) : KSub n k :=
  ⟨s.orderEmbOfFin h, fun _ _ hab => (s.orderEmbOfFin h).strictMono hab⟩

theorem fsMk {n k : Nat} (s : Finset (Fin n)) (h : s.card = k) : fs (mkS s h) = s := by
  simp [fs, mkS, Finset.image_orderEmbOfFin_univ]

def eKS (n k : Nat) : KSub n k ≃ Set.powersetCard (Fin n) k where
  toFun S := ⟨fs S, fsCard S⟩
  invFun s := mkS s.val s.prop
  left_inv S := fsInj (fsMk _ _)
  right_inv s := by ext1; exact fsMk _ _

noncomputable instance ksubFT (n k : Nat) : Fintype (KSub n k) :=
  Fintype.ofEquiv (Set.powersetCard (Fin n) k) (eKS n k).symm

theorem eKSemb {n k : Nat} (S : KSub n k) :
    ⇑(Set.powersetCard.ofFinEmbEquiv.symm (eKS n k S)) = S.fn := by
  rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
  exact (fnEq S).symm

/-! Cauchy-Binet via exterior powers -/

section CB
variable {R : Type} [CommRing R]

theorem extCoef {n k : Nat} (X : Matrix (Fin n) (Fin n) R) (s t : Set.powersetCard (Fin n) k) :
    ((Pi.basisFun R (Fin n)).exteriorPower k).repr
      (exteriorPower.map k (Matrix.toLin' X) (((Pi.basisFun R (Fin n)).exteriorPower k) t)) s =
    (X.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s) (Set.powersetCard.ofFinEmbEquiv.symm t)).det := by
  rw [exteriorPower.basis_repr_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    exteriorPower.map_apply_ιMulti, exteriorPower.ιMultiDual_apply_ιMulti]
  rw [← Matrix.det_transpose]
  congr 1
  ext i j
  simp [Matrix.toLin'_apply]

theorem cauchyBinet {n k : Nat} (X Y : Matrix (Fin n) (Fin n) R) (S T : KSub n k) :
    ((X * Y).submatrix S.fn T.fn).det =
      ∑ U : KSub n k, (X.submatrix S.fn U.fn).det * (Y.submatrix U.fn T.fn).det := by
  set B := (Pi.basisFun R (Fin n)).exteriorPower k
  have key : ∀ (Z : Matrix (Fin n) (Fin n) R) (S T : KSub n k), (Z.submatrix S.fn T.fn).det =
      B.repr (exteriorPower.map k (Matrix.toLin' Z) (B (eKS n k T))) (eKS n k S) := by
    intro Z S T; rw [extCoef, eKSemb, eKSemb]
  rw [key, Matrix.toLin'_mul, exteriorPower.map_comp, LinearMap.comp_apply]
  conv_lhs => rw [← B.sum_repr (exteriorPower.map k (Matrix.toLin' Y) (B (eKS n k T)))]
  rw [map_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  rw [← (eKS n k).symm.sum_comp]
  apply Finset.sum_congr rfl
  intro U _
  rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, key, key, mul_comm]
  simp

open Classical in
theorem minorOne {n k : Nat} (S T : KSub n k) :
    ((1 : Matrix (Fin n) (Fin n) R).submatrix S.fn T.fn).det = if S = T then 1 else 0 := by
  rw [← eKSemb S, ← eKSemb T, ← extCoef]
  rw [Matrix.toLin'_one, exteriorPower.map_id, LinearMap.id_apply, Module.Basis.repr_self,
    Finsupp.single_apply]
  by_cases h : S = T
  · subst h; simp
  · rw [if_neg (fun h' => h ((eKS n k).injective h'.symm)), if_neg h]

end CB

/-! list enumeration bridge -/

theorem memKSL {α : Type} : ∀ (k : Nat) (L l : List α), l ∈ kSubLists k L ↔ l.Sublist L ∧ l.length = k
  | 0, L, l => by
    simp only [kSubLists, List.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨List.nil_sublist _, rfl⟩
    · rintro ⟨_, h⟩; exact h
  | k + 1, [], l => by
    simp only [kSubLists, List.not_mem_nil, false_iff, not_and, List.sublist_nil]
    rintro rfl; simp
  | k + 1, a :: t, l => by
    simp only [kSubLists, List.mem_append, List.mem_map, memKSL k t, memKSL (k + 1) t,
      List.sublist_cons_iff]
    constructor
    · rintro (⟨s, ⟨hs, hl⟩, rfl⟩ | ⟨h1, h2⟩)
      · exact ⟨Or.inr ⟨s, rfl, hs⟩, by simp [hl]⟩
      · exact ⟨Or.inl h1, h2⟩
    · rintro ⟨h1 | ⟨r, rfl, hr⟩, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inl ⟨r, ⟨hr, by simpa using h2⟩, rfl⟩

theorem nodupKSL {α : Type} : ∀ (k : Nat) (L : List α), L.Nodup → (kSubLists k L).Nodup
  | 0, L, _ => by simp [kSubLists]
  | k + 1, [], _ => by simp [kSubLists]
  | k + 1, a :: t, h => by
    rw [List.nodup_cons] at h
    simp only [kSubLists]
    rw [List.nodup_append]
    refine ⟨(nodupKSL k t h.2).map (fun _ _ e => List.cons_injective e), nodupKSL (k + 1) t h.2, ?_⟩
    intro x hx y hy hxy
    subst hxy
    rw [List.mem_map] at hx
    obtain ⟨s, _, rfl⟩ := hx
    rw [memKSL] at hy
    exact h.1 (hy.1.subset List.mem_cons_self)

theorem listToKSubEq {n k : Nat} {l : List (Fin n)} {T : KSub n k} (h : listToKSub n k l = some T) :
    l = List.ofFn T.fn := by
  unfold listToKSub at h
  split_ifs at h with h1 h2
  cases h
  apply List.ext_getElem (by simp [h1])
  intro i hi1 hi2
  simp

theorem listToKSubOf {n k : Nat} (T : KSub n k) : listToKSub n k (List.ofFn T.fn) = some T := by
  unfold listToKSub
  rw [dif_pos (List.length_ofFn), dif_pos]
  · congr 1; apply kext; funext a; simp
  · intro a b hab; simp only [List.getElem_ofFn]; exact T.strict a b hab

theorem nodupAll (n k : Nat) : (allKSubs n k).Nodup := by
  apply List.Nodup.filterMap _ (nodupKSL k _ (List.nodup_finRange n))
  intro a a' b hb hb'
  rw [Option.mem_def] at hb hb'
  rw [listToKSubEq hb, listToKSubEq hb']

theorem memAll {n k : Nat} (T : KSub n k) : T ∈ allKSubs n k := by
  rw [allKSubs, List.mem_filterMap]
  refine ⟨List.ofFn T.fn, ?_, listToKSubOf T⟩
  rw [memKSL]
  refine ⟨?_, List.length_ofFn⟩
  have hp : (List.ofFn T.fn).Pairwise (· < ·) := by
    rw [List.pairwise_ofFn]; intro i j h; exact ksubSM T h
  apply List.sublist_of_subperm_of_pairwise _ hp (List.pairwise_lt_finRange n)
  exact List.subperm_of_subset hp.nodup (fun x _ => List.mem_finRange x)

open Classical in
theorem sumAll {n k : Nat} {M : Type} [AddCommMonoid M] (f : KSub n k → M) :
    ((allKSubs n k).map f).sum = ∑ T, f T := by
  rw [← List.sum_toFinset f (nodupAll n k)]
  congr 1
  ext T; simp [memAll T]

theorem fieldSumAll (K : Char2Field) {n k : Nat} (f : KSub n k → K.carrier) :
    fieldSum K (allKSubs n k) f = ∑ T, f T := by
  rw [fieldSumE, sumAll]

/-- minors over ZMod 2 -/
def minorZ {n k : Nat} (A : Mat2 n) (S T : KSub n k) : ZMod 2 :=
  ((toM A).submatrix S.fn T.fn).det

theorem extE (K : Char2Field) {n k : Nat} (A : GL2 n) (v : KSub n k → K.carrier) (S : KSub n k) :
    extPowAct K A v S = ∑ T, zk K (minorZ A.mat S T) * v T := by
  unfold extPowAct
  rw [fieldSumAll]
  apply Finset.sum_congr rfl
  intro T _
  rw [kM, boolToKE, detE]
  rfl

theorem minorMul {n k : Nat} (A B : Mat2 n) (S T : KSub n k) :
    minorZ (mat2Mul A B) S T = ∑ U, minorZ A S U * minorZ B U T := by
  unfold minorZ; rw [toM_mul, cauchyBinet]

open Classical in
theorem minorOneZ {n k : Nat} (S T : KSub n k) :
    minorZ (mat2One n) S T = if S = T then 1 else 0 := by
  unfold minorZ; rw [toM_one, minorOne]

/-! the exterior power module -/

open Classical in
noncomputable def extM (K : Char2Field) (n k : Nat) : GL2Mod K n (KSub n k → K.carrier) where
  zero := fun _ => K.zero
  add := fun u v S => K.add (u S) (v S)
  smul := fun c v S => K.mul c (v S)
  act := extPowAct K
  add_assoc := fun u v w => funext fun S => K.add_assoc _ _ _
  add_comm := fun u v => funext fun S => K.add_comm _ _
  zero_add := fun u => funext fun S => K.zero_add _
  add_self := fun u => funext fun S => K.add_self _
  smul_add := fun c u v => funext fun S => K.left_distrib _ _ _
  add_smul := fun c d u => funext fun S => add_mul c d (u S)
  mul_smul := fun c d u => funext fun S => K.mul_assoc _ _ _
  one_smul := fun u => funext fun S => K.one_mul _
  act_one := fun u => funext fun S => by
    rw [extE]
    show ∑ T, zk K (minorZ (mat2One n) S T) * u T = u S
    simp [minorOneZ]
  act_mul := fun g h u => funext fun S => by
    rw [extE, extE]
    show ∑ T, zk K (minorZ (mat2Mul g.mat h.mat) S T) * u T = _
    simp_rw [extE, minorMul, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro U _
    apply Finset.sum_congr rfl; intro T _
    ring
  act_add := fun g u v => funext fun S => by
    rw [extE, extE, extE]
    show ∑ T, zk K (minorZ g.mat S T) * (u T + v T) = _ + _
    simp [mul_add, Finset.sum_add_distrib]
  act_smul := fun g c u => funext fun S => by
    rw [extE, extE]
    show ∑ T, zk K (minorZ g.mat S T) * (c * u T) = c * _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro T _; ring



/-! determinant of 0/1 row-selection matrices -/

theorem signZ2 {k : Nat} (e : Equiv.Perm (Fin k)) : ((Equiv.Perm.sign e : ℤˣ) : ZMod 2) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h | h <;> rw [h] <;> decide

theorem detOneRow {n k : Nat} (g : Fin k → Fin n) (T : KSub n k) :
    ((1 : Matrix (Fin n) (Fin n) (ZMod 2)).submatrix g T.fn).det =
      if (Function.Injective g ∧ ∀ r, g r ∈ fs T) then 1 else 0 := by
  split_ifs with h
  · obtain ⟨hinj, hmem⟩ := h
    have hσ : ∀ r, ∃ c, T.fn c = g r := fun r => (memFs T _).1 (hmem r)
    choose σ hσ using hσ
    have σinj : Function.Injective σ := fun a b hab => hinj (by rw [← hσ a, ← hσ b, hab])
    let e := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 σinj)
    have hm : (1 : Matrix (Fin n) (Fin n) (ZMod 2)).submatrix g T.fn =
        (1 : Matrix (Fin k) (Fin k) (ZMod 2)).submatrix e id := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.one_apply, id, e, Equiv.ofBijective_apply, ← hσ i,
        (ksubSM T).injective.eq_iff]
    rw [hm, Matrix.det_permute, Matrix.det_one, mul_one]
    exact signZ2 e
  · by_cases hinj : Function.Injective g
    · have : ∃ r, g r ∉ fs T := by
        by_contra hc; push Not at hc; exact h ⟨hinj, hc⟩
      obtain ⟨r, hr⟩ := this
      apply Matrix.det_eq_zero_of_row_eq_zero r
      intro j
      simp only [Matrix.submatrix_apply, Matrix.one_apply]
      rw [if_neg]
      intro he; apply hr; rw [memFs]; exact ⟨j, he.symm⟩
    · simp only [Function.Injective, not_forall] at hinj
      obtain ⟨a, b, hab, hne⟩ := hinj
      apply Matrix.det_zero_of_row_eq hne
      ext j; simp only [Matrix.submatrix_apply]; rw [hab]

def sortK {n k : Nat} (g : Fin k → Fin n) (h : Function.Injective g) : KSub n k :=
  mkS (Finset.univ.image g) (by rw [Finset.card_image_of_injective _ h]; simp)

theorem fsSortK {n k : Nat} (g : Fin k → Fin n) (h : Function.Injective g) :
    fs (sortK g h) = Finset.univ.image g := fsMk _ _

theorem eqSortK {n k : Nat} (g : Fin k → Fin n) (h : Function.Injective g) (T : KSub n k) :
    (∀ r, g r ∈ fs T) ↔ T = sortK g h := by
  constructor
  · intro hm
    apply fsInj
    rw [fsSortK]
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx; rw [Finset.mem_image] at hx; obtain ⟨r, _, rfl⟩ := hx; exact hm r
    · rw [fsCard, Finset.card_image_of_injective _ h]; simp
  · rintro rfl r; rw [fsSortK]; simp

open Classical in
theorem sumRow (K : Char2Field) {n k : Nat} (g : Fin k → Fin n) (v : KSub n k → K.carrier) :
    ∑ T, zk K (((1 : Matrix (Fin n) (Fin n) (ZMod 2)).submatrix g T.fn).det) * v T =
      if h : Function.Injective g then v (sortK g h) else 0 := by
  simp_rw [detOneRow]
  split_ifs with h
  · rw [Finset.sum_eq_single (sortK g h)]
    · rw [if_pos ⟨h, (eqSortK g h _).2 rfl⟩]; simp
    · intro T _ hT; rw [if_neg]; · simp
      rintro ⟨_, hm⟩; exact hT ((eqSortK g h T).1 hm)
    · simp
  · apply Finset.sum_eq_zero; intro T _; rw [if_neg]; · simp
    rintro ⟨h', _⟩; exact h h'

/-! transvections and swaps acting on Lambda^k -/

theorem transvM {n : Nat} (i j : Fin n) : toM (mat2Transv i j) = 1 + Matrix.single i j 1 := by
  ext r c
  simp only [toM, mat2Transv, Matrix.of_apply, bZ_xor, bZ_decide, Matrix.add_apply,
    Matrix.one_apply, Matrix.single_apply]
  by_cases h1 : r = i <;> by_cases h2 : c = j <;> grind

theorem kCardPos {n k : Nat} {S : KSub n k} {a : Fin n} (h : a ∈ fs S) : 1 ≤ k := by
  rw [← fsCard S]; exact Finset.card_pos.2 ⟨a, h⟩

def repl {n k : Nat} (S : KSub n k) (a b : Fin n) : KSub n k :=
  if h : a ∈ fs S ∧ b ∉ fs S then
    mkS (insert b ((fs S).erase a)) (by
      rw [Finset.card_insert_of_notMem (fun hb => h.2 (Finset.mem_of_mem_erase hb)),
        Finset.card_erase_of_mem h.1, fsCard]
      have := kCardPos h.1; omega)
  else S

theorem fsRepl {n k : Nat} (S : KSub n k) (a b : Fin n) (ha : a ∈ fs S) (hb : b ∉ fs S) :
    fs (repl S a b) = insert b ((fs S).erase a) := by
  rw [repl, dif_pos ⟨ha, hb⟩, fsMk]

theorem imageUpdate {n k : Nat} (S : KSub n k) (r0 : Fin k) (b : Fin n) :
    Finset.univ.image (Function.update S.fn r0 b) = insert b ((fs S).erase (S.fn r0)) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase, memFs]
  constructor
  · rintro ⟨r, rfl⟩
    by_cases hr : r = r0
    · subst hr; left; simp
    · right; rw [Function.update_of_ne hr]
      exact ⟨fun h => hr ((ksubSM S).injective h), r, rfl⟩
  · rintro (rfl | ⟨hne, r, rfl⟩)
    · exact ⟨r0, by simp⟩
    · have hr : r ≠ r0 := fun h => hne (by rw [h])
      exact ⟨r, by rw [Function.update_of_ne hr]⟩

theorem transvAct (K : Char2Field) {n k : Nat} (a b : Fin n) (hab : a ≠ b) (E : GL2 n)
    (hE : E.mat = mat2Transv a b) (v : KSub n k → K.carrier) (S : KSub n k) :
    extPowAct K E v S = v S + (if a ∈ fs S ∧ b ∉ fs S then v (repl S a b) else 0) := by
  classical
  rw [extE]
  unfold minorZ
  rw [hE, transvM]
  by_cases ha : a ∈ fs S
  · obtain ⟨r0, hr0⟩ := (memFs S a).1 ha
    have hsub : ∀ T : KSub n k, (1 + Matrix.single a b (1 : ZMod 2)).submatrix S.fn T.fn =
        Matrix.updateRow ((1 : Matrix (Fin n) (Fin n) (ZMod 2)).submatrix S.fn T.fn) r0
          (((1 : Matrix (Fin n) (Fin n) (ZMod 2)).submatrix S.fn T.fn) r0 +
            ((1 : Matrix (Fin n) (Fin n) (ZMod 2)).submatrix (Function.update S.fn r0 b) T.fn) r0) := by
      intro T
      ext i j
      by_cases hi : i = r0
      · subst hi
        simp [Matrix.updateRow_self, Matrix.single_apply, Matrix.one_apply, hr0, eq_comm]
      · rw [Matrix.updateRow_ne hi]
        have : S.fn i ≠ a := fun h => hi ((ksubSM S).injective (h.trans hr0.symm))
        simp [Matrix.single_apply, Ne.symm this]
    have hdet : ∀ T : KSub n k, ((1 + Matrix.single a b (1 : ZMod 2)).submatrix S.fn T.fn).det =
        ((1 : Matrix (Fin n) (Fin n) (ZMod 2)).submatrix S.fn T.fn).det +
          ((1 : Matrix (Fin n) (Fin n) (ZMod 2)).submatrix (Function.update S.fn r0 b) T.fn).det := by
      intro T
      rw [hsub, Matrix.det_updateRow_add, Matrix.updateRow_eq_self]
      congr 1
      congr 1
      ext i j
      by_cases hi : i = r0
      · subst hi; simp
      · rw [Matrix.updateRow_ne hi]; simp only [Matrix.submatrix_apply]; rw [Function.update_of_ne hi]
    simp only [hdet, map_add, add_mul, Finset.sum_add_distrib, minorOne, sumRow]
    congr 1
    · simp
    · by_cases hb : b ∈ fs S
      · rw [dif_neg, if_neg (fun h => h.2 hb)]
        intro hinj
        obtain ⟨r1, hr1⟩ := (memFs S b).1 hb
        have hne : r1 ≠ r0 := fun h => hab (by rw [← hr0, ← hr1, h])
        have := hinj (show Function.update S.fn r0 b r1 = Function.update S.fn r0 b r0 by
          rw [Function.update_of_ne hne, Function.update_self, hr1])
        exact hne this
      · have hinj : Function.Injective (Function.update S.fn r0 b) := by
          intro x y hxy
          by_cases hx : x = r0 <;> by_cases hy : y = r0
          · rw [hx, hy]
          · subst hx; rw [Function.update_self, Function.update_of_ne hy] at hxy
            exact absurd ((memFs S b).2 ⟨y, hxy.symm⟩) hb
          · subst hy; rw [Function.update_self, Function.update_of_ne hx] at hxy
            exact absurd ((memFs S b).2 ⟨x, hxy⟩) hb
          · rw [Function.update_of_ne hx, Function.update_of_ne hy] at hxy
            exact (ksubSM S).injective hxy
        rw [dif_pos hinj, if_pos ⟨ha, hb⟩]
        congr 1
        apply fsInj
        rw [fsSortK, fsRepl S a b ha hb, imageUpdate, hr0]
  · have hsub : ∀ T : KSub n k, (1 + Matrix.single a b (1 : ZMod 2)).submatrix S.fn T.fn =
        (1 : Matrix (Fin n) (Fin n) (ZMod 2)).submatrix S.fn T.fn := by
      intro T; ext i j
      have : S.fn i ≠ a := fun h => ha ((memFs S a).2 ⟨i, h⟩)
      simp [Matrix.single_apply, Ne.symm this]
    simp_rw [hsub, minorOne]
    rw [if_neg (fun h => ha h.1)]
    simp

def permS {n k : Nat} (σ : Equiv.Perm (Fin n)) (S : KSub n k) : KSub n k :=
  mkS ((fs S).image σ) (by rw [Finset.card_image_of_injective _ σ.injective, fsCard])

theorem fsPermS {n k : Nat} (σ : Equiv.Perm (Fin n)) (S : KSub n k) :
    fs (permS σ S) = (fs S).image σ := fsMk _ _

theorem swapAct (K : Char2Field) {n k : Nat} (a b : Fin n) (P : GL2 n)
    (hP : P.mat = mat2Swap a b) (v : KSub n k → K.carrier) (S : KSub n k) :
    extPowAct K P v S = v (permS (Equiv.swap a b) S) := by
  rw [extE]
  unfold minorZ
  have hM : toM P.mat = (1 : Matrix (Fin n) (Fin n) (ZMod 2)).submatrix (Equiv.swap a b) id := by
    ext r c
    rw [hP]
    simp only [toM, Matrix.of_apply, Matrix.submatrix_apply, id, Matrix.one_apply]
    have : mat2Swap a b r c = decide (c = Equiv.swap a b r) := by
      simp only [mat2Swap, Equiv.swap_apply_def]
      split_ifs <;> simp [eq_comm]
    rw [this, bZ_decide]; exact if_congr eq_comm rfl rfl
  rw [hM]
  simp only [Matrix.submatrix_submatrix, Function.id_comp]
  rw [sumRow, dif_pos ((Equiv.injective _).comp (ksubSM S).injective)]
  congr 1
  apply fsInj
  rw [fsSortK, fsPermS, fs, Finset.image_image]

/-! simplicity of Lambda^k -/

def tE {n : Nat} (i j : Fin n) (h : i ≠ j) : GL2 n :=
  ⟨mat2Transv i j, mat2Transv i j, transvSq i j h, transvSq i j h⟩

theorem swapSq {n : Nat} (i j : Fin n) : mat2Mul (mat2Swap i j) (mat2Swap i j) = mat2One n := by
  have hP : ∀ r c, mat2Swap i j r c = decide (c = Equiv.swap i j r) := by
    intro r c
    simp only [mat2Swap, Equiv.swap_apply_def]
    split_ifs <;> simp [eq_comm]
  exact permSq (Equiv.swap i j) (fun r => Equiv.swap_apply_self i j r) _ hP

def pS {n : Nat} (i j : Fin n) : GL2 n :=
  ⟨mat2Swap i j, mat2Swap i j, swapSq i j, swapSq i j⟩

open Classical in
noncomputable def eS (K : Char2Field) {n k : Nat} (T : KSub n k) : KSub n k → K.carrier :=
  fun S => if S = T then 1 else 0

def wt {n k : Nat} (S : KSub n k) : Nat := ∑ x ∈ fs S, x.val

theorem wtRepl {n k : Nat} (S : KSub n k) (a b : Fin n) (ha : a ∈ fs S) (hb : b ∉ fs S) :
    wt (repl S a b) + a.val = wt S + b.val := by
  unfold wt
  rw [fsRepl S a b ha hb, Finset.sum_insert (fun h => hb (Finset.mem_of_mem_erase h))]
  rw [← Finset.sum_erase_add _ _ ha]
  omega

theorem memRepl {n k : Nat} (S : KSub n k) (a b : Fin n) (ha : a ∈ fs S) (hb : b ∉ fs S) (hab : a ≠ b) :
    b ∈ fs (repl S a b) ∧ a ∉ fs (repl S a b) := by
  rw [fsRepl S a b ha hb]
  refine ⟨Finset.mem_insert_self _ _, ?_⟩
  rw [Finset.mem_insert, Finset.mem_erase]
  rintro (h | ⟨h, _⟩)
  · exact hab h
  · exact h rfl

theorem replRepl {n k : Nat} (S : KSub n k) (a b : Fin n) (ha : a ∈ fs S) (hb : b ∉ fs S) (hab : a ≠ b) :
    repl (repl S a b) b a = S := by
  obtain ⟨h1, h2⟩ := memRepl S a b ha hb hab
  apply fsInj
  rw [fsRepl _ b a h1 h2, fsRepl S a b ha hb, Finset.erase_insert (fun h => hb (Finset.mem_of_mem_erase h)),
    Finset.insert_erase ha]

theorem fsInitMem {n k : Nat} (hk : k ≤ n) (x : Fin n) : x ∈ fs (initSub n k hk) ↔ x.val < k := by
  rw [memFs]
  constructor
  · rintro ⟨a, rfl⟩; exact a.isLt
  · intro h; exact ⟨⟨x.val, h⟩, rfl⟩

theorem notInit {n k : Nat} (hk : k ≤ n) (S : KSub n k) (h : S ≠ initSub n k hk) :
    (∃ j ∈ fs S, k ≤ j.val) ∧ ∃ i j : Fin n, i.val < j.val ∧ j ∈ fs S ∧ i ∉ fs S := by
  have h1 : ∃ j ∈ fs S, k ≤ j.val := by
    by_contra hc
    push Not at hc
    apply h; apply fsInj
    apply Finset.eq_of_subset_of_card_le
    · intro x hx; rw [fsInitMem]; exact hc x hx
    · rw [fsCard, fsCard]
  refine ⟨h1, ?_⟩
  obtain ⟨j, hj, hjk⟩ := h1
  have h2 : ∃ i ∈ fs (initSub n k hk), i ∉ fs S := by
    by_contra hc
    push Not at hc
    apply h; apply fsInj; symm
    apply Finset.eq_of_subset_of_card_le hc
    rw [fsCard, fsCard]
  obtain ⟨i, hi, hiS⟩ := h2
  rw [fsInitMem] at hi
  exact ⟨i, j, by omega, hj, hiS⟩

section Simp
variable (K : Char2Field) {n k : Nat}

theorem Dclosed (W : (KSub n k → K.carrier) → Prop) (hW : IsSubmodule (extM K n k) W)
    (a b : Fin n) (hab : a ≠ b) (v : KSub n k → K.carrier) (hv : W v) :
    W (fun S => if a ∈ fs S ∧ b ∉ fs S then v (repl S a b) else 0) := by
  have h := hW.2.1 _ _ (hW.2.2.2 (tE a b hab) v hv) hv
  convert h using 1
  funext S
  show _ = K.add (extPowAct K (tE a b hab) v S) (v S)
  rw [transvAct K a b hab (tE a b hab) rfl, kA, add_comm (v S), add_assoc, kSelf, add_zero]

theorem stepA (hk : k ≤ n) (W : (KSub n k → K.carrier) → Prop) (hW : IsSubmodule (extM K n k) W) :
    ∀ m (v : KSub n k → K.carrier), W v → (∃ T, v T ≠ 0) → (∀ T, v T ≠ 0 → wt T ≤ m) →
      W (eS K (initSub n k hk)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro v hv hne hsupp
  by_cases hall : ∀ T, v T ≠ 0 → T = initSub n k hk
  · obtain ⟨T, hT⟩ := hne
    have hT' := hall T hT
    subst hT'
    have h := hW.2.2.1 (v (initSub n k hk))⁻¹ v hv
    convert h using 1
    funext S
    show _ = K.mul _ _
    rw [kM]
    unfold eS
    by_cases hS : S = initSub n k hk
    · subst hS; rw [if_pos rfl, inv_mul_cancel₀ hT]
    · rw [if_neg hS]
      have : v S = 0 := by by_contra hc; exact hS (hall S hc)
      rw [this, mul_zero]
  · push Not at hall
    obtain ⟨T0, hT0, hT0i⟩ := hall
    obtain ⟨-, i, j, hij, hj, hi⟩ := notInit hk T0 hT0i
    have hijne : i ≠ j := fun h => by rw [h] at hij; exact lt_irrefl _ hij
    have hv' := Dclosed K W hW i j hijne v hv
    set S0 := repl T0 j i
    obtain ⟨hiS0, hjS0⟩ := memRepl T0 j i hj hi hijne.symm
    have hrr : repl S0 i j = T0 := replRepl T0 j i hj hi hijne.symm
    have hw0 := wtRepl T0 j i hj hi
    have hm := hsupp T0 hT0
    apply ih (m - 1) (by omega) _ hv'
    · exact ⟨S0, by rw [if_pos ⟨hiS0, hjS0⟩, hrr]; exact hT0⟩
    · intro S hS
      split_ifs at hS with hc
      · have := hsupp _ hS
        have := wtRepl S i j hc.1 hc.2
        omega
      · exact absurd rfl hS

theorem stepB (hk : k ≤ n) (W : (KSub n k → K.carrier) → Prop) (hW : IsSubmodule (extM K n k) W)
    (h0 : W (eS K (initSub n k hk))) : ∀ m (T : KSub n k), wt T ≤ m → W (eS K T) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro T hT
  by_cases hTi : T = initSub n k hk
  · subst hTi; exact h0
  obtain ⟨-, i, j, hij, hj, hi⟩ := notInit hk T hTi
  have hijne : i ≠ j := fun h => by rw [h] at hij; exact lt_irrefl _ hij
  have hw0 := wtRepl T j i hj hi
  have hT' := ih (wt (repl T j i)) (by omega) (repl T j i) le_rfl
  have h := Dclosed K W hW j i hijne.symm _ hT'
  convert h using 1
  funext S
  unfold eS
  by_cases hS : S = T
  · subst hS
    rw [if_pos rfl, if_pos ⟨hj, hi⟩, if_pos rfl]
  · rw [if_neg hS]
    split_ifs with h1 h2
    · exfalso; apply hS
      rw [← replRepl S j i h1.1 h1.2 hijne.symm, h2]
      exact replRepl T j i hj hi hijne.symm
    · rfl
    · rfl

open Classical in
theorem spanAll (W : (KSub n k → K.carrier) → Prop) (hW : IsSubmodule (extM K n k) W)
    (h : ∀ T, W (eS K T)) (u : KSub n k → K.carrier) : W u := by
  have key : ∀ s : Finset (KSub n k), W (fun S => ∑ T ∈ s, u T * eS K T S) := by
    intro s
    induction s using Finset.induction_on with
    | empty => convert hW.1 using 1; funext S; rw [Finset.sum_empty]; rfl
    | insert a s ha ih =>
      have := hW.2.1 _ _ (hW.2.2.1 (u a) _ (h a)) ih
      convert this using 1
      funext S
      rw [Finset.sum_insert ha]; rfl
  convert key Finset.univ using 1
  funext S
  unfold eS
  simp

theorem extSimple (hk : k ≤ n) : IsSimpleMod (extM K n k) := by
  classical
  refine ⟨⟨eS K (initSub n k hk), fun h => ?_⟩, fun W hW => ?_⟩
  · have := congrFun h (initSub n k hk)
    unfold eS at this
    rw [if_pos rfl] at this
    exact kNe K this.symm
  · by_cases hex : ∃ v, W v ∧ ∃ T, v T ≠ 0
    · right
      obtain ⟨v, hv, hne⟩ := hex
      have h0 := stepA K hk W hW (Finset.univ.sup wt) v hv hne
        (fun T _ => Finset.le_sup (f := wt) (Finset.mem_univ T))
      exact spanAll K W hW (fun T => stepB K hk W hW h0 _ T (Finset.le_sup (f := wt) (Finset.mem_univ T)))
    · left
      intro u hu
      funext S
      by_contra hc
      exact hex ⟨u, hu, S, hc⟩

/-! highest weight vector -/

theorem isInitE (hk : k ≤ n) (S : KSub n k) : isInitSub S = true ↔ S = initSub n k hk := by
  unfold isInitSub
  rw [List.all_eq_true]
  constructor
  · intro h
    apply kext; funext a
    have := h a (List.mem_finRange a)
    simp only [decide_eq_true_eq] at this
    exact Fin.ext this
  · rintro rfl a _
    simp [initSub]

theorem hwE (hk : k ≤ n) (S : KSub n k) :
    (if isInitSub S then K.one else K.zero) = eS K (initSub n k hk) S := by
  unfold eS
  by_cases h : S = initSub n k hk
  · rw [if_pos ((isInitE hk S).2 h), if_pos h]; rfl
  · rw [if_neg (fun h' => h ((isInitE hk S).1 h')), if_neg h]; rfl

open Classical in
theorem upperMinor (hk : k ≤ n) (U : GL2 n) (hU : IsUpperUnitriangular U) (S : KSub n k) :
    minorZ U.mat S (initSub n k hk) = if S = initSub n k hk then 1 else 0 := by
  rw [utE] at hU
  unfold minorZ
  split_ifs with h
  · subst h
    rw [Matrix.det_of_upperTriangular]
    · apply Finset.prod_eq_one; intro i _; exact hU.1 _
    · intro i j hij
      apply hU.2
      show (initSub n k hk).fn j < (initSub n k hk).fn i
      rw [Fin.lt_def]; exact hij
  · obtain ⟨⟨j, hj, hjk⟩, -⟩ := notInit hk S h
    obtain ⟨r, rfl⟩ := (memFs S j).1 hj
    apply Matrix.det_eq_zero_of_row_eq_zero r
    intro c
    apply hU.2
    rw [Fin.lt_def]
    show c.val < _
    have := c.isLt
    omega

theorem hwFixed (hk : k ≤ n) (U : GL2 n) (hU : IsUpperUnitriangular U) :
    extPowAct K U (fun S : KSub n k => if isInitSub S then K.one else K.zero) =
      (fun S : KSub n k => if isInitSub S then K.one else K.zero) := by
  classical
  funext S
  rw [extE, hwE K hk]
  simp_rw [hwE K hk]
  unfold eS
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [upperMinor hk U hU]
  split_ifs <;> simp

theorem transvUT {n : Nat} (i j : Fin n) (hij : i.val < j.val) (h : i ≠ j) :
    IsUpperUnitriangular (tE i j h) := by
  refine ⟨fun r => ?_, fun r c hrc => ?_⟩
  · show xor (decide (r = r)) (decide (r = i ∧ r = j)) = true
    have : ¬ (r = i ∧ r = j) := fun ⟨h1, h2⟩ => h (h1.symm.trans h2)
    simp [this]
  · show xor (decide (r = c)) (decide (r = i ∧ c = j)) = false
    have h1 : r ≠ c := fun e => by rw [e] at hrc; exact lt_irrefl _ hrc
    have h2 : ¬ (r = i ∧ c = j) := fun ⟨e1, e2⟩ => by subst e1; subst e2; omega
    simp [h1, h2]

theorem fixedSpace (hk : k ≤ n) (v : KSub n k → K.carrier)
    (hv : ∀ U : GL2 n, IsUpperUnitriangular U → extPowAct K U v = v) (S : KSub n k) :
    v S = K.mul (v (initSub n k hk)) (if isInitSub S then K.one else K.zero) := by
  rw [hwE K hk]
  unfold eS
  by_cases h : S = initSub n k hk
  · subst h; rw [if_pos rfl, kM, mul_one]
  · rw [if_neg h, kM, mul_zero]
    obtain ⟨-, i, j, hij, hj, hi⟩ := notInit hk S h
    have hijne : i ≠ j := fun h => by rw [h] at hij; exact lt_irrefl _ hij
    have hfix := congrFun (hv (tE i j hijne) (transvUT i j hij hijne)) (repl S j i)
    rw [transvAct K i j hijne _ rfl] at hfix
    obtain ⟨h1, h2⟩ := memRepl S j i hj hi hijne.symm
    rw [if_pos ⟨h1, h2⟩, replRepl S j i hj hi hijne.symm] at hfix
    have := congrArg (· + v (repl S j i)) hfix
    rwa [add_comm (v (repl S j i)), add_assoc, kSelf, add_zero] at this

theorem memImageSwap (a b x : Fin n) (X : Finset (Fin n)) :
    x ∈ X.image (Equiv.swap a b) ↔ Equiv.swap a b x ∈ X := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩; rwa [Equiv.swap_apply_self]
  · intro h; exact ⟨_, h, Equiv.swap_apply_self _ _ _⟩

theorem swapPattern (hk : k ≤ n) (r : Nat) (hr : r + 1 < n) (P : GL2 n)
    (hP : P.mat = mat2Swap ⟨r, Nat.lt_of_succ_lt hr⟩ ⟨r + 1, hr⟩) :
    extPowAct K P (fun S : KSub n k => if isInitSub S then K.one else K.zero) =
      (fun S : KSub n k => if isInitSub S then K.one else K.zero) ↔ r + 1 ≠ k := by
  classical
  set a : Fin n := ⟨r, Nat.lt_of_succ_lt hr⟩
  set b : Fin n := ⟨r + 1, hr⟩
  have hfun : ∀ S, extPowAct K P (fun S : KSub n k => if isInitSub S then K.one else K.zero) S =
      eS K (initSub n k hk) (permS (Equiv.swap a b) S) := by
    intro S; rw [swapAct K a b P hP, hwE K hk]
  constructor
  · intro h hrk
    have := congrFun h (initSub n k hk)
    rw [hfun, hwE K hk] at this
    unfold eS at this
    rw [if_pos rfl] at this
    by_cases hc : permS (Equiv.swap a b) (initSub n k hk) = initSub n k hk
    · have hm : b ∈ fs (permS (Equiv.swap a b) (initSub n k hk)) := by
        rw [fsPermS, memImageSwap, Equiv.swap_apply_right, fsInitMem]; show r < k; omega
      rw [hc, fsInitMem] at hm
      exact absurd hm (by show ¬ (r + 1 < k); omega)
    · rw [if_neg hc] at this; exact kNe K this
  · intro hrk
    have hinv : (fs (initSub n k hk)).image (Equiv.swap a b) = fs (initSub n k hk) := by
      ext x
      rw [memImageSwap, fsInitMem, fsInitMem, Equiv.swap_apply_def]
      split_ifs with h1 h2
      · subst h1; show r + 1 < k ↔ r < k; omega
      · subst h2; show r < k ↔ r + 1 < k; omega
      · rfl
    funext S
    rw [hfun, hwE K hk]
    unfold eS
    congr 1
    apply propext
    constructor
    · intro h; apply fsInj
      have h2 := congrArg fs h
      rw [fsPermS] at h2
      ext x
      rw [← hinv, memImageSwap, ← h2, memImageSwap, Equiv.swap_apply_self]
    · intro h; subst h; apply fsInj; rw [fsPermS, hinv]

end Simp

/-! non-isomorphism and Part 2 -/

theorem isoZero {K : Char2Field} {n : Nat} {V W : Type} {M : GL2Mod K n V} {N : GL2Mod K n W}
    (f : ModIso M N) : f.toFun M.zero = N.zero := by
  have h := f.map_add M.zero M.zero
  rw [M.add_self, N.add_self] at h
  exact h

theorem swapIff (K : Char2Field) {n k₁ k₂ : Nat} (h₁ : k₁ ≤ n) (h₂ : k₂ ≤ n)
    (f : ModIso (extM K n k₁) (extM K n k₂)) (P : GL2 n) :
    (extPowAct K P (fun S : KSub n k₁ => if isInitSub S then K.one else K.zero) =
      (fun S : KSub n k₁ => if isInitSub S then K.one else K.zero)) ↔
    (extPowAct K P (fun S : KSub n k₂ => if isInitSub S then K.one else K.zero) =
      (fun S : KSub n k₂ => if isInitSub S then K.one else K.zero)) := by
  set hw1 := (fun S : KSub n k₁ => if isInitSub S then K.one else K.zero)
  set hw2 := (fun S : KSub n k₂ => if isInitSub S then K.one else K.zero)
  set y := f.toFun hw1
  have hyfix : ∀ U : GL2 n, IsUpperUnitriangular U → extPowAct K U y = y := by
    intro U hU
    have := f.map_act U hw1
    change f.toFun (extPowAct K U hw1) = extPowAct K U (f.toFun hw1) at this
    rw [← this, hwFixed K h₁ U hU]
  have hy := fixedSpace K h₂ y hyfix
  set c := y (initSub n k₂ h₂)
  have hc : c ≠ 0 := by
    intro hc0
    have hy0 : y = (extM K n k₂).zero := by
      funext S; rw [hy S, hc0, kM, zero_mul]; rfl
    have := congrArg f.invFun hy0
    rw [f.left_inv, ← isoZero f, f.left_inv] at this
    have h1 := congrFun this (initSub n k₁ h₁)
    simp only [hw1, (isInitE h₁ _).2 rfl, if_true] at h1
    exact kNe K h1.symm
  have hys : y = (extM K n k₂).smul c hw2 := by funext S; exact hy S
  have hPy : f.toFun (extPowAct K P hw1) = (extM K n k₂).smul c (extPowAct K P hw2) := by
    have := f.map_act P hw1
    change f.toFun (extPowAct K P hw1) = extPowAct K P y at this
    rw [this, hys]
    exact (extM K n k₂).act_smul P c hw2
  constructor
  · intro h
    rw [h] at hPy
    change y = _ at hPy
    rw [hys] at hPy
    funext S
    have := congrFun hPy S
    change c * hw2 S = c * extPowAct K P hw2 S at this
    exact (mul_left_cancel₀ hc this).symm
  · intro h
    rw [h, ← hys] at hPy
    have := congrArg f.invFun hPy
    rwa [f.left_inv, f.left_inv] at this

theorem extNoIso (K : Char2Field) {n k₁ k₂ : Nat} (h₁ : k₁ < n) (h₂ : k₂ < n)
    (f : ModIso (extM K n k₁) (extM K n k₂)) : k₁ = k₂ := by
  have key : ∀ r (hr : r + 1 < n), (r + 1 ≠ k₁ ↔ r + 1 ≠ k₂) := by
    intro r hr
    rw [← swapPattern K h₁.le r hr (pS ⟨r, Nat.lt_of_succ_lt hr⟩ ⟨r + 1, hr⟩) rfl,
      ← swapPattern K h₂.le r hr (pS ⟨r, Nat.lt_of_succ_lt hr⟩ ⟨r + 1, hr⟩) rfl]
    exact swapIff K h₁.le h₂.le f _
  by_contra hne
  rcases Nat.eq_zero_or_pos k₁ with h0 | hpos
  · have := (key (k₂ - 1) (by omega)).1 (by omega)
    omega
  · have := (key (k₁ - 1) (by omega)).2 (by omega)
    omega

theorem part2 :
    ∀ (K : Char2Field) (n : Nat), 1 ≤ n →
      ∃ extMod : ∀ k : Nat, k ≤ n → GL2Mod K n (KSub n k → K.carrier),
        (∀ (k : Nat) (hk : k ≤ n),
          (extMod k hk).add = (fun u v S => K.add (u S) (v S)) ∧
          (extMod k hk).smul = (fun c v S => K.mul c (v S)) ∧
          (extMod k hk).act = extPowAct K ∧
          IsSimpleMod (extMod k hk)) ∧
        (∀ (k : Nat) (hk : k < n),
          let hk' : k ≤ n := Nat.le_of_lt hk
          let hw : KSub n k → K.carrier := fun S => if isInitSub S then K.one else K.zero
          (∀ U : GL2 n, IsUpperUnitriangular U → extPowAct K U hw = hw) ∧
          (∀ v : KSub n k → K.carrier, (∀ U : GL2 n, IsUpperUnitriangular U → extPowAct K U v = v) →
            ∀ S, v S = K.mul (v (initSub n k hk')) (hw S)) ∧
          (∀ (r : Nat) (hr : r + 1 < n) (P : GL2 n),
            P.mat = mat2Swap ⟨r, Nat.lt_of_succ_lt hr⟩ ⟨r + 1, hr⟩ →
            (extPowAct K P hw = hw ↔ r + 1 ≠ k))) ∧
        (∀ (k₁ k₂ : Nat) (h₁ : k₁ < n) (h₂ : k₂ < n),
          Nonempty (ModIso (extMod k₁ (Nat.le_of_lt h₁)) (extMod k₂ (Nat.le_of_lt h₂))) → k₁ = k₂) := by
  intro K n _
  refine ⟨fun k _ => extM K n k, fun k hk => ⟨rfl, rfl, rfl, extSimple K hk⟩, fun k hk => ?_,
    fun k₁ k₂ h₁ h₂ ⟨f⟩ => extNoIso K h₁ h₂ f⟩
  intro hk' hw
  exact ⟨fun U hU => hwFixed K hk' U hU, fun v hv S => fixedSpace K hk' v hv S,
    fun r hr P hP => swapPattern K hk' r hr P hP⟩

/-! Part 3a: GL_2(F_2) -/

theorem smulZeroM {K : Char2Field} {n : Nat} {V : Type} (M : GL2Mod K n V) (c : K.carrier) :
    M.smul c M.zero = M.zero := by
  have h : M.smul c M.zero = M.add (M.smul c M.zero) (M.smul c M.zero) := by
    rw [← M.smul_add, M.add_self]
  exact h.trans (M.add_self _)

def mACG {K : Char2Field} {n : Nat} {V : Type} (M : GL2Mod K n V) : AddCommGroup V :=
  letI : Zero V := ⟨M.zero⟩
  letI : Add V := ⟨M.add⟩
  letI : Neg V := ⟨fun x => x⟩
  letI : Sub V := ⟨M.add⟩
  { add_assoc := M.add_assoc
    zero_add := M.zero_add
    add_zero := fun a => by
      show M.add a M.zero = a
      rw [M.add_comm]; exact M.zero_add a
    add_comm := M.add_comm
    neg_add_cancel := M.add_self
    nsmul := nsmulRec
    zsmul := zsmulRec
    sub_eq_add_neg := fun _ _ => rfl }

def mMod {K : Char2Field} {n : Nat} {V : Type} (M : GL2Mod K n V) :
    @Module K.carrier V _ (mACG M).toAddCommMonoid :=
  letI := mACG M
  letI : SMul K.carrier V := ⟨M.smul⟩
  { one_smul := M.one_smul
    mul_smul := M.mul_smul
    smul_zero := fun c => smulZeroM M c
    smul_add := M.smul_add
    add_smul := M.add_smul
    zero_smul := fun u => by
      show M.smul (0 : K.carrier) u = M.zero
      have : (0 : K.carrier) = K.add 0 0 := (K.add_self 0).symm
      rw [this, M.add_smul, M.add_self] }

theorem k3K (K : Char2Field) : (3 : K.carrier) = 1 := by
  have : (3 : K.carrier) = 2 + 1 := by norm_num
  rw [this, CharTwo.two_eq_zero, zero_add]

theorem k4K (K : Char2Field) : (4 : K.carrier) = 0 := by
  have : (4 : K.carrier) = 2 * 2 := by norm_num
  rw [this, CharTwo.two_eq_zero, zero_mul]

def cM : Mat2 2 := fun i j => decide (¬(i = 0 ∧ j = 0))
def c2M : Mat2 2 := fun i j => decide (¬(i = 1 ∧ j = 1))
theorem cMul1 : mat2Mul cM c2M = mat2One 2 := by decide
theorem cMul2 : mat2Mul c2M cM = mat2One 2 := by decide

def cG : GL2 2 := ⟨cM, c2M, cMul1, cMul2⟩
def sG : GL2 2 := pS 0 1

def mk4 (a b c d : Bool) : Mat2 2 :=
  fun i j => if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)

def enumP (m i : Mat2 2) : Prop := mat2Mul m i = mat2One 2 →
    (m = mat2One 2 ∧ i = mat2One 2) ∨ (m = cM ∧ i = c2M) ∨
    (m = mat2Mul cM cM ∧ i = mat2Mul c2M c2M) ∨
    (m = mat2Swap 0 1 ∧ i = mat2Swap 0 1) ∨
    (m = mat2Mul (mat2Swap 0 1) cM ∧ i = mat2Mul c2M (mat2Swap 0 1)) ∨
    (m = mat2Mul (mat2Swap 0 1) (mat2Mul cM cM) ∧ i = mat2Mul (mat2Mul c2M c2M) (mat2Swap 0 1))

instance enumPDec (m i : Mat2 2) : Decidable (enumP m i) := by unfold enumP; infer_instance

theorem enumMat : ∀ a b c d e f g h : Bool, enumP (mk4 a b c d) (mk4 e f g h) := by decide

theorem mk4E (m : Mat2 2) : m = mk4 (m 0 0) (m 0 1) (m 1 0) (m 1 1) := by
  funext r c; fin_cases r <;> fin_cases c <;> rfl

theorem allWords (A : GL2 2) : A = gl2One 2 ∨ A = cG ∨ A = gl2Mul cG cG ∨ A = sG ∨
    A = gl2Mul sG cG ∨ A = gl2Mul sG (gl2Mul cG cG) := by
  obtain ⟨m, i, h1, h2⟩ := A
  have key := enumMat (m 0 0) (m 0 1) (m 1 0) (m 1 1) (i 0 0) (i 0 1) (i 1 0) (i 1 1)
  unfold enumP at key
  rw [← mk4E m, ← mk4E i] at key
  rcases key h1 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl (gl2ext a b)
  · exact Or.inr (Or.inl (gl2ext a b))
  · exact Or.inr (Or.inr (Or.inl (gl2ext a b)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (gl2ext a b))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (gl2ext a b)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (gl2ext a b)))))

theorem relSS : gl2Mul sG sG = gl2One 2 := gl2ext (swapSq 0 1) (swapSq 0 1)
theorem relCCC : gl2Mul (gl2Mul cG cG) cG = gl2One 2 := gl2ext (by decide) (by decide)
theorem relSC : gl2Mul sG cG = gl2Mul cG (gl2Mul cG sG) := gl2ext (by decide) (by decide)

theorem wordsClosed {K : Char2Field} {V : Type} (M : GL2Mod K 2 V) (P : V → Prop)
    (hs : ∀ u, P u → P (M.act sG u)) (hc : ∀ u, P u → P (M.act cG u)) :
    ∀ g u, P u → P (M.act g u) := by
  intro g u hu
  rcases allWords g with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [M.act_one]; exact hu
  · exact hc u hu
  · rw [M.act_mul]; exact hc _ (hc u hu)
  · exact hs u hu
  · rw [M.act_mul]; exact hs _ (hc u hu)
  · rw [M.act_mul, M.act_mul]; exact hs _ (hc _ (hc u hu))

theorem equivClosed {K : Char2Field} {V W : Type} (M : GL2Mod K 2 V) (N : GL2Mod K 2 W) (g : W → V)
    (hs : ∀ a, g (N.act sG a) = M.act sG (g a)) (hc : ∀ a, g (N.act cG a) = M.act cG (g a)) :
    ∀ A a, g (N.act A a) = M.act A (g a) := by
  intro A a
  rcases allWords A with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [M.act_one, N.act_one]
  · exact hc a
  · rw [M.act_mul, N.act_mul, hc, hc]
  · exact hs a
  · rw [M.act_mul, N.act_mul, hs, hc]
  · rw [M.act_mul, N.act_mul, N.act_mul, M.act_mul, hs, hc, hc]

noncomputable def isoOfBij {K : Char2Field} {n : Nat} {V W : Type} (M : GL2Mod K n V) (N : GL2Mod K n W)
    (g : W → V) (hg : Function.Bijective g) (hadd : ∀ a b, g (N.add a b) = M.add (g a) (g b))
    (hsm : ∀ c a, g (N.smul c a) = M.smul c (g a)) (hact : ∀ A a, g (N.act A a) = M.act A (g a)) :
    ModIso M N where
  toFun := Function.surjInv hg.surjective
  invFun := g
  left_inv u := Function.surjInv_eq hg.surjective u
  right_inv v := hg.injective (Function.surjInv_eq hg.surjective (g v))
  map_add u v := hg.injective (by
    rw [hadd, Function.surjInv_eq hg.surjective, Function.surjInv_eq hg.surjective,
      Function.surjInv_eq hg.surjective])
  map_smul c u := hg.injective (by
    rw [hsm, Function.surjInv_eq hg.surjective, Function.surjInv_eq hg.surjective])
  map_act A u := hg.injective (by
    rw [hact, Function.surjInv_eq hg.surjective, Function.surjInv_eq hg.surjective])

theorem ksub0Eq {n : Nat} (S T : KSub n 0) : S = T := kext (funext fun a => Fin.elim0 a)

theorem act0 (K : Char2Field) {n : Nat} (A : GL2 n) (v : KSub n 0 → K.carrier) (S : KSub n 0) :
    extPowAct K A v S = v S := by
  rw [extE, Fintype.sum_eq_single S (fun T h => absurd (ksub0Eq T S) h)]
  unfold minorZ
  rw [Matrix.det_isEmpty, map_one, one_mul]

def T0 : KSub 2 1 := ⟨fun _ => 0, fun a b h => by have := a.isLt; have := b.isLt; omega⟩
def T1 : KSub 2 1 := ⟨fun _ => 1, fun a b h => by have := a.isLt; have := b.isLt; omega⟩

theorem T01 (S : KSub 2 1) : S = T0 ∨ S = T1 := by
  have : S.fn 0 = 0 ∨ S.fn 0 = 1 := by
    rcases Fin.exists_fin_two.mp ⟨S.fn 0, rfl⟩ with h | h <;> [left; right] <;> exact h
  rcases this with h | h
  · left; apply kext; funext a; rw [Fin.fin_one_eq_zero a, h]; rfl
  · right; apply kext; funext a; rw [Fin.fin_one_eq_zero a, h]; rfl

theorem T0ne : T0 ≠ T1 := fun h => by
  have := congrFun (congrArg KSub.fn h) 0
  exact absurd this (by decide)

theorem act21 (K : Char2Field) (A : GL2 2) (v : KSub 2 1 → K.carrier) (S : KSub 2 1) :
    extPowAct K A v S = zk K (bZ (A.mat (S.fn 0) 0)) * v T0 + zk K (bZ (A.mat (S.fn 0) 1)) * v T1 := by
  rw [extE, Fintype.sum_eq_add T0 T1 T0ne]
  · unfold minorZ
    rw [Matrix.det_unique, Matrix.det_unique]
    rfl
  · intro x ⟨h0, h1⟩
    rcases T01 x with h | h
    · exact absurd h h0
    · exact absurd h h1

theorem eqOfAdd {V : Type} [AddCommGroup V] (h2 : ∀ u : V, u + u = 0) {x y : V} (h : x + y = 0) :
    x = y := by
  calc x = x + (y + y) := by rw [h2, add_zero]
    _ = (x + y) + y := by rw [add_assoc]
    _ = y := by rw [h, zero_add]

theorem classify2 (K : Char2Field) {V : Type} (M : GL2Mod K 2 V) (hM : IsSimpleMod M) :
    Nonempty (ModIso M (extM K 2 0)) ∨ Nonempty (ModIso M (extM K 2 1)) := by
  letI iA : AddCommGroup V := mACG M
  letI iM : Module K.carrier V := mMod M
  have aadd : ∀ g (u v : V), M.act g (u + v) = M.act g u + M.act g v := M.act_add
  have asmul : ∀ g (c : K.carrier) (u : V), M.act g (c • u) = c • M.act g u := M.act_smul
  have char2 : ∀ u : V, u + u = 0 := M.add_self
  have hs2 : ∀ u, M.act sG (M.act sG u) = u := fun u => by rw [← M.act_mul, relSS, M.act_one]
  have hc3 : ∀ u, M.act cG (M.act cG (M.act cG u)) = u := fun u => by
    rw [← M.act_mul, ← M.act_mul, relCCC, M.act_one]
  have hsc : ∀ u, M.act sG (M.act cG u) = M.act cG (M.act cG (M.act sG u)) := fun u => by
    rw [← M.act_mul, relSC, M.act_mul, M.act_mul]
  obtain ⟨u0, hu0⟩ := hM.1
  obtain ⟨w, hw0, hsw⟩ : ∃ w : V, w ≠ 0 ∧ M.act sG w = w := by
    by_cases h : M.act sG u0 + u0 = 0
    · exact ⟨u0, hu0, eqOfAdd char2 h⟩
    · refine ⟨M.act sG u0 + u0, h, ?_⟩
      rw [aadd, hs2, add_comm]
  have hscw : M.act sG (M.act cG w) = M.act cG (M.act cG w) := by rw [hsc, hsw]
  have hsccw : M.act sG (M.act cG (M.act cG w)) = M.act cG w := by
    rw [hsc, hscw, hc3]
  by_cases hz0 : w + M.act cG w + M.act cG (M.act cG w) = 0
  · -- two-dimensional case
    right
    set cw := M.act cG w with hcw
    have hccw : M.act cG cw = w + cw := by
      have : M.act cG cw = (w + cw + M.act cG cw) + (1 : K.carrier) • (w + cw) := by
        match_scalars <;> (ring_nf; try simp only [CharTwo.two_eq_zero, k3K, k4K, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul])
      rw [this, hz0, zero_add, one_smul]
    have hscw' : M.act sG cw = w + cw := by rw [hscw, hccw]
    have indep : ∀ a b : K.carrier, a • w + b • cw = 0 → a = 0 ∧ b = 0 := by
      intro a b hab
      by_cases hb : b = 0
      · subst hb
        rw [zero_smul, add_zero] at hab
        exact ⟨(smul_eq_zero.1 hab).resolve_right hw0, rfl⟩
      · exfalso
        have hcw' : cw = (b⁻¹ * a) • w := by
          have : cw = b⁻¹ • (a • w + b • cw) + (b⁻¹ * a) • w := by
            rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hb]
            match_scalars <;> (ring_nf; try simp only [CharTwo.two_eq_zero, k3K, k4K, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul])
          rw [this, hab, smul_zero, zero_add]
        have h1 := hscw'
        rw [hcw', asmul, hsw] at h1
        have : w = 0 := by
          have : w = ((b⁻¹ * a) • w) + (w + (b⁻¹ * a) • w) := by
            match_scalars <;> (ring_nf; try simp only [CharTwo.two_eq_zero, k3K, k4K, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul])
          rw [this, ← h1]; exact char2 _
        exact hw0 this
    let P : V → Prop := fun u => ∃ a b : K.carrier, u = a • w + b • cw
    have hP : IsSubmodule M P := by
      refine ⟨⟨0, 0, by simp; rfl⟩, ?_, ?_, ?_⟩
      · rintro u v ⟨a, b, rfl⟩ ⟨a', b', rfl⟩
        exact ⟨a + a', b + b', by
          show (a • w + b • cw) + (a' • w + b' • cw) = _
          match_scalars <;> ring⟩
      · rintro c u ⟨a, b, rfl⟩
        exact ⟨c * a, c * b, by
          show c • (a • w + b • cw) = _
          match_scalars <;> ring⟩
      · apply wordsClosed
        · rintro u ⟨a, b, rfl⟩
          refine ⟨a + b, b, ?_⟩
          rw [aadd, asmul, asmul, hsw, hscw']
          match_scalars <;> (ring_nf; try simp only [CharTwo.two_eq_zero, k3K, k4K, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul])
        · rintro u ⟨a, b, rfl⟩
          refine ⟨b, a + b, ?_⟩
          rw [aadd, asmul, asmul, hccw]
          match_scalars <;> (ring_nf; try simp only [CharTwo.two_eq_zero, k3K, k4K, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul])
    have hallP : ∀ u, P u := by
      rcases hM.2 P hP with h | h
      · exact absurd (h w ⟨1, 0, by simp⟩) hw0
      · exact h
    let g : (KSub 2 1 → K.carrier) → V := fun v => v T0 • cw + v T1 • (w + cw)
    have gadd : ∀ a b, g ((extM K 2 1).add a b) = M.add (g a) (g b) := by
      intro a b
      show (a T0 + b T0) • cw + (a T1 + b T1) • (w + cw) = g a + g b
      simp only [g]
      match_scalars <;> ring
    have gsm : ∀ c a, g ((extM K 2 1).smul c a) = M.smul c (g a) := by
      intro c a
      show (c * a T0) • cw + (c * a T1) • (w + cw) = c • g a
      simp only [g]
      match_scalars <;> ring
    have gact : ∀ A a, g ((extM K 2 1).act A a) = M.act A (g a) := by
      apply equivClosed
      · intro a
        show extPowAct K sG a T0 • cw + extPowAct K sG a T1 • (w + cw) = M.act sG (g a)
        simp only [g, act21]
        rw [aadd, asmul, asmul, aadd, hsw, hscw']
        have e1 : sG.mat (T0.fn 0) 0 = false := rfl
        have e2 : sG.mat (T0.fn 0) 1 = true := rfl
        have e3 : sG.mat (T1.fn 0) 0 = true := rfl
        have e4 : sG.mat (T1.fn 0) 1 = false := rfl
        rw [e1, e2, e3, e4]
        simp only [bZ, Bool.false_eq_true, if_false, if_true, map_zero, map_one, zero_mul, one_mul,
          zero_add, add_zero]
        match_scalars <;> (ring_nf; try simp only [CharTwo.two_eq_zero, k3K, k4K, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul])
      · intro a
        show extPowAct K cG a T0 • cw + extPowAct K cG a T1 • (w + cw) = M.act cG (g a)
        simp only [g, act21]
        rw [aadd, asmul, asmul, aadd, hccw]
        have e1 : cG.mat (T0.fn 0) 0 = false := rfl
        have e2 : cG.mat (T0.fn 0) 1 = true := rfl
        have e3 : cG.mat (T1.fn 0) 0 = true := rfl
        have e4 : cG.mat (T1.fn 0) 1 = true := rfl
        rw [e1, e2, e3, e4]
        simp only [bZ, Bool.false_eq_true, if_false, if_true, map_zero, map_one, zero_mul, one_mul,
          zero_add, add_zero]
        match_scalars <;> (ring_nf; try simp only [CharTwo.two_eq_zero, k3K, k4K, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul])
    have gbij : Function.Bijective g := by
      constructor
      · intro a b hab
        have h0 : (a T1 - b T1) • w + ((a T0 - b T0) + (a T1 - b T1)) • cw = 0 := by
          have : (a T1 - b T1) • w + ((a T0 - b T0) + (a T1 - b T1)) • cw = g a - g b := by
            simp only [g]; match_scalars <;> ring
          rw [this, hab, sub_self]
        obtain ⟨h1, h2⟩ := indep _ _ h0
        rw [sub_eq_zero] at h1
        rw [h1, sub_self, add_zero, sub_eq_zero] at h2
        funext S
        rcases T01 S with rfl | rfl
        · exact h2
        · exact h1
      · intro u
        obtain ⟨a, b, rfl⟩ := hallP u
        classical
        refine ⟨fun S => if S = T0 then b - a else a, ?_⟩
        show (if T0 = T0 then b - a else a) • cw + (if T1 = T0 then b - a else a) • (w + cw) = _
        rw [if_pos rfl, if_neg T0ne.symm]
        match_scalars <;> ring
    exact ⟨isoOfBij M (extM K 2 1) g gbij gadd gsm gact⟩
  · -- one-dimensional case
    left
    set z := w + M.act cG w + M.act cG (M.act cG w) with hzdef
    have hcz : M.act cG z = z := by
      rw [hzdef, aadd, aadd, hc3]
      abel
    have hsz : M.act sG z = z := by
      rw [hzdef, aadd, aadd, hsw, hscw, hsccw]
      abel
    have hfix : ∀ A, M.act A z = z := by
      intro A
      exact wordsClosed M (fun u => u = z) (fun u hu => by rw [hu, hsz]) (fun u hu => by rw [hu, hcz])
        A z rfl
    let P : V → Prop := fun u => ∃ a : K.carrier, u = a • z
    have hP : IsSubmodule M P := by
      refine ⟨⟨0, by simp; rfl⟩, ?_, ?_, ?_⟩
      · rintro u v ⟨a, rfl⟩ ⟨a', rfl⟩
        exact ⟨a + a', by show a • z + a' • z = _; rw [add_smul]⟩
      · rintro c u ⟨a, rfl⟩
        exact ⟨c * a, by show c • (a • z) = _; rw [smul_smul]⟩
      · rintro A u ⟨a, rfl⟩
        exact ⟨a, by rw [asmul, hfix]⟩
    have hallP : ∀ u, P u := by
      rcases hM.2 P hP with h | h
      · exact absurd (h z ⟨1, by simp⟩) hz0
      · exact h
    let E0 : KSub 2 0 := initSub 2 0 (by omega)
    let g : (KSub 2 0 → K.carrier) → V := fun v => v E0 • z
    have gbij : Function.Bijective g := by
      constructor
      · intro a b hab
        have : (a E0 - b E0) • z = 0 := by rw [sub_smul]; exact sub_eq_zero.2 hab
        have h1 := (smul_eq_zero.1 this).resolve_right hz0
        funext S
        rw [ksub0Eq S E0]; exact sub_eq_zero.1 h1
      · intro u
        obtain ⟨a, rfl⟩ := hallP u
        exact ⟨fun _ => a, rfl⟩
    refine ⟨isoOfBij M (extM K 2 0) g gbij ?_ ?_ ?_⟩
    · intro a b
      show (a E0 + b E0) • z = a E0 • z + b E0 • z
      rw [add_smul]
    · intro c a
      show (c * a E0) • z = c • (a E0 • z)
      rw [smul_smul]
    · intro A a
      show extPowAct K A a E0 • z = M.act A (a E0 • z)
      rw [act0, asmul, hfix]

/-! Part 3b: the Steinberg module sl_3 -/

noncomputable def emb (K : Char2Field) {n : Nat} (A : Mat2 n) : Matrix (Fin n) (Fin n) K.carrier :=
  (toM A).map (zk K)

theorem embE (K : Char2Field) {n : Nat} (A : Mat2 n) : mat2Embed K A = emb K A := by
  funext i j
  simp only [mat2Embed, emb, Matrix.map_apply, toM, Matrix.of_apply, boolToKE]

theorem embMul (K : Char2Field) {n : Nat} (A B : Mat2 n) : emb K (mat2Mul A B) = emb K A * emb K B := by
  unfold emb; rw [toM_mul, Matrix.map_mul]

theorem embOne (K : Char2Field) (n : Nat) : emb K (mat2One n) = 1 := by
  unfold emb; rw [toM_one, Matrix.map_one _ (map_zero _) (map_one _)]

theorem trE (K : Char2Field) (M : MatK K 3) : matKTrace K M = M 0 0 + M 1 1 + M 2 2 := by
  unfold matKTrace; rw [fieldSumFin, Fin.sum_univ_three]

theorem trMat (K : Char2Field) (Y : Matrix (Fin 3) (Fin 3) K.carrier) :
    matKTrace K (fun i j => Y i j) = Matrix.trace Y := by
  unfold matKTrace; rw [fieldSumFin]; rfl

theorem conjE' (K : Char2Field) (P Q : Mat2 3) (X : MatK K 3) :
    matKMul K (matKMul K (mat2Embed K P) X) (mat2Embed K Q) =
      fun i j => (emb K P * Matrix.of X * emb K Q : Matrix (Fin 3) (Fin 3) K.carrier) i j := by
  rw [matKMulE, matKMulE, embE, embE]; rfl

theorem conjE (K : Char2Field) (A : GL2 3) (X : MatK K 3) :
    matKMul K (matKMul K (mat2Embed K A.mat) X) (mat2Embed K A.inv) =
      fun i j => (emb K A.mat * Matrix.of X * emb K A.inv : Matrix (Fin 3) (Fin 3) K.carrier) i j :=
  conjE' K A.mat A.inv X

theorem conjTr (K : Char2Field) (A : GL2 3) (X : MatK K 3) (h : matKTrace K X = K.zero) :
    matKTrace K (matKMul K (matKMul K (mat2Embed K A.mat) X) (mat2Embed K A.inv)) = K.zero := by
  rw [conjE, trMat, Matrix.trace_mul_cycle, ← embMul, A.inv_mul, embOne, one_mul]
  rw [← h]; rfl

theorem trZ (K : Char2Field) (u : Sl3Carrier K) : u.val 0 0 + u.val 1 1 + u.val 2 2 = 0 := by
  rw [← trE]; exact u.2

noncomputable def st3 (K : Char2Field) : GL2Mod K 3 (Sl3Carrier K) where
  zero := ⟨fun _ _ => K.zero, by rw [trE]; show (0 : K.carrier) + 0 + 0 = 0; simp⟩
  add u v := ⟨fun i j => K.add (u.val i j) (v.val i j), by
    rw [trE]; show _ = (0 : K.carrier)
    simp only [kA]
    linear_combination trZ K u + trZ K v⟩
  smul c u := ⟨fun i j => K.mul c (u.val i j), by
    rw [trE]; show _ = (0 : K.carrier)
    simp only [kM]
    linear_combination c * trZ K u⟩
  act A M := ⟨matKMul K (matKMul K (mat2Embed K A.mat) M.val) (mat2Embed K A.inv), conjTr K A M.val M.2⟩
  add_assoc u v w := Subtype.ext (funext fun i => funext fun j => K.add_assoc _ _ _)
  add_comm u v := Subtype.ext (funext fun i => funext fun j => K.add_comm _ _)
  zero_add u := Subtype.ext (funext fun i => funext fun j => K.zero_add _)
  add_self u := Subtype.ext (funext fun i => funext fun j => K.add_self _)
  smul_add c u v := Subtype.ext (funext fun i => funext fun j => K.left_distrib _ _ _)
  add_smul c d u := Subtype.ext (funext fun i => funext fun j => add_mul c d (u.val i j))
  mul_smul c d u := Subtype.ext (funext fun i => funext fun j => K.mul_assoc _ _ _)
  one_smul u := Subtype.ext (funext fun i => funext fun j => K.one_mul _)
  act_one u := Subtype.ext (by
    show matKMul K (matKMul K (mat2Embed K (mat2One 3)) u.val) (mat2Embed K (mat2One 3)) = u.val
    rw [conjE', embOne]
    funext i j; simp)
  act_mul g h u := Subtype.ext (by
    show matKMul K (matKMul K (mat2Embed K (mat2Mul g.mat h.mat)) u.val) (mat2Embed K (mat2Mul h.inv g.inv)) =
      matKMul K (matKMul K (mat2Embed K g.mat)
        (matKMul K (matKMul K (mat2Embed K h.mat) u.val) (mat2Embed K h.inv))) (mat2Embed K g.inv)
    rw [conjE', conjE', conjE', embMul, embMul]
    have e : ∀ Y : Matrix (Fin 3) (Fin 3) K.carrier, Matrix.of (fun i j => Y i j) = Y := fun Y => rfl
    simp only [e, Matrix.mul_assoc])
  act_add g u v := Subtype.ext (by
    show matKMul K (matKMul K (mat2Embed K g.mat) (fun i j => K.add (u.val i j) (v.val i j))) (mat2Embed K g.inv) =
      fun i j => K.add (matKMul K (matKMul K (mat2Embed K g.mat) u.val) (mat2Embed K g.inv) i j)
        (matKMul K (matKMul K (mat2Embed K g.mat) v.val) (mat2Embed K g.inv) i j)
    rw [conjE, conjE, conjE]
    have : Matrix.of (fun i j => K.add (u.val i j) (v.val i j)) = Matrix.of u.val + Matrix.of v.val := by
      ext i j; rfl
    rw [this, Matrix.mul_add, Matrix.add_mul]
    rfl)
  act_smul g c u := Subtype.ext (by
    show matKMul K (matKMul K (mat2Embed K g.mat) (fun i j => K.mul c (u.val i j))) (mat2Embed K g.inv) =
      fun i j => K.mul c (matKMul K (matKMul K (mat2Embed K g.mat) u.val) (mat2Embed K g.inv) i j)
    rw [conjE, conjE]
    have : Matrix.of (fun i j => K.mul c (u.val i j)) = c • Matrix.of u.val := by
      ext i j; rfl
    rw [this, Matrix.mul_smul, Matrix.smul_mul]
    rfl)

theorem st3act (K : Char2Field) (A : GL2 3) (M : Sl3Carrier K) :
    ((st3 K).act A M).val =
      fun i j => (emb K A.mat * Matrix.of M.val * emb K A.inv : Matrix (Fin 3) (Fin 3) K.carrier) i j :=
  conjE K A M.val

def Dm (K : Char2Field) (i j : Fin 3) (Y : MatK K 3) : MatK K 3 :=
  fun r c => (if r = i then Y j c else 0) + (if c = j then Y r i else 0) + (if r = i ∧ c = j then Y j i else 0)

theorem embT (K : Char2Field) (i j : Fin 3) :
    emb K (mat2Transv i j) = 1 + Matrix.single i j 1 := by
  unfold emb; rw [transvM]
  ext r c
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, map_add]
  split_ifs <;> simp

theorem conjT (K : Char2Field) (i j : Fin 3) (h : i ≠ j) (M : Sl3Carrier K) :
    ((st3 K).act (tE i j h) M).val = fun r c => M.val r c + Dm K i j M.val r c := by
  rw [st3act]
  show (fun r c => (emb K (mat2Transv i j) * Matrix.of M.val * emb K (mat2Transv i j)) r c) = _
  rw [embT]
  have hexp : ((1 : Matrix (Fin 3) (Fin 3) K.carrier) + Matrix.single i j 1) * Matrix.of M.val *
      (1 + Matrix.single i j 1) = Matrix.of M.val + Matrix.single i j 1 * Matrix.of M.val +
        Matrix.of M.val * Matrix.single i j 1 +
        Matrix.single i j 1 * Matrix.of M.val * Matrix.single i j 1 := by noncomm_ring
  rw [hexp]
  funext r c
  simp only [Matrix.add_apply, Dm]
  by_cases hr : r = i <;> by_cases hc : c = j
  · subst hr hc; simp; try ring
  · subst hr; simp [hc]; try ring
  · subst hc; simp [hr]; try ring
  · simp [hr, hc]

theorem embS (K : Char2Field) (a b : Fin 3) (r c : Fin 3) :
    emb K (mat2Swap a b) r c = if c = Equiv.swap a b r then 1 else 0 := by
  unfold emb
  simp only [Matrix.map_apply, toM, Matrix.of_apply]
  have : mat2Swap a b r c = decide (c = Equiv.swap a b r) := by
    simp only [mat2Swap, Equiv.swap_apply_def]
    split_ifs <;> simp [eq_comm]
  rw [this, bZ_decide]
  split_ifs <;> simp

theorem conjS (K : Char2Field) (a b : Fin 3) (M : Sl3Carrier K) (r c : Fin 3) :
    ((st3 K).act (pS a b) M).val r c = M.val (Equiv.swap a b r) (Equiv.swap a b c) := by
  rw [st3act]
  show (emb K (mat2Swap a b) * Matrix.of M.val * emb K (mat2Swap a b)) r c = _
  simp only [Matrix.mul_apply, embS, Matrix.of_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_eq_single (Equiv.swap a b c)]
  · simp
  · intro l _ hl
    rw [if_neg]
    intro h; apply hl; rw [h, Equiv.swap_apply_self]
  · simp

section St3S
variable (K : Char2Field)

def Wm (W : Sl3Carrier K → Prop) (X : MatK K 3) : Prop := ∃ N, W N ∧ N.val = X

def Eu (k l : Fin 3) : MatK K 3 := fun r c => if r = k ∧ c = l then 1 else 0

theorem WmD (W : Sl3Carrier K → Prop) (hW : IsSubmodule (st3 K) W) (i j : Fin 3) (h : i ≠ j)
    (X : MatK K 3) (hX : Wm K W X) : Wm K W (Dm K i j X) := by
  obtain ⟨N, hN, rfl⟩ := hX
  refine ⟨(st3 K).add ((st3 K).act (tE i j h) N) N, hW.2.1 _ _ (hW.2.2.2 _ _ hN) hN, ?_⟩
  funext r c
  show K.add (((st3 K).act (tE i j h) N).val r c) (N.val r c) = _
  rw [conjT]
  show N.val r c + Dm K i j N.val r c + N.val r c = _
  rw [add_comm, ← add_assoc, kSelf, zero_add]

theorem WmAdd (W : Sl3Carrier K → Prop) (hW : IsSubmodule (st3 K) W) (X Y : MatK K 3)
    (hX : Wm K W X) (hY : Wm K W Y) : Wm K W (fun r c => X r c + Y r c) := by
  obtain ⟨N, hN, rfl⟩ := hX
  obtain ⟨N', hN', rfl⟩ := hY
  exact ⟨(st3 K).add N N', hW.2.1 _ _ hN hN', rfl⟩

theorem WmSmul (W : Sl3Carrier K → Prop) (hW : IsSubmodule (st3 K) W) (a : K.carrier) (X : MatK K 3)
    (hX : Wm K W X) : Wm K W (fun r c => a * X r c) := by
  obtain ⟨N, hN, rfl⟩ := hX
  exact ⟨(st3 K).smul a N, hW.2.2.1 _ _ hN, rfl⟩

theorem WmCongr (W : Sl3Carrier K → Prop) (X Y : MatK K 3) (hX : Wm K W X) (h : X = Y) : Wm K W Y :=
  h ▸ hX

theorem phi1 (X : MatK K 3) : Dm K 1 2 (Dm K 0 1 (Dm K 0 2 X)) = fun r c => X 2 0 * Eu K 0 2 r c := by
  funext r c; fin_cases r <;> fin_cases c <;> simp [Dm, Eu]

theorem phi2 (X : MatK K 3) (h20 : X 2 0 = 0) :
    Dm K 0 1 (Dm K 0 2 X) = fun r c => X 1 0 * Eu K 0 2 r c := by
  funext r c; fin_cases r <;> fin_cases c <;> simp [Dm, Eu, h20]

theorem phi3 (X : MatK K 3) (h20 : X 2 0 = 0) (h10 : X 1 0 = 0) :
    Dm K 1 2 (Dm K 0 2 X) = fun r c => X 2 1 * Eu K 0 2 r c := by
  funext r c; fin_cases r <;> fin_cases c <;> simp [Dm, Eu, h20, h10]

theorem phi4 (X : MatK K 3) (h20 : X 2 0 = 0) (h10 : X 1 0 = 0) (h21 : X 2 1 = 0) :
    Dm K 0 2 X = fun r c => (X 0 0 + X 2 2) * Eu K 0 2 r c := by
  funext r c; fin_cases r <;> fin_cases c <;> simp [Dm, Eu, h20, h10, h21] <;> ring

theorem phi5 (X : MatK K 3) (h20 : X 2 0 = 0) (h10 : X 1 0 = 0) (h21 : X 2 1 = 0) :
    Dm K 1 2 (Dm K 0 1 X) = fun r c => (X 0 0 + X 1 1) * Eu K 0 2 r c := by
  funext r c; fin_cases r <;> fin_cases c <;> simp [Dm, Eu, h20, h10, h21] <;> ring

theorem phi6 (X : MatK K 3) (h20 : X 2 0 = 0) (h10 : X 1 0 = 0) (h21 : X 2 1 = 0)
    (h00 : X 0 0 = 0) (h11 : X 1 1 = 0) (h22 : X 2 2 = 0) :
    Dm K 1 2 X = fun r c => X 0 1 * Eu K 0 2 r c := by
  funext r c; fin_cases r <;> fin_cases c <;> simp [Dm, Eu, h20, h10, h21, h00, h11, h22]

theorem phi7 (X : MatK K 3) (h20 : X 2 0 = 0) (h10 : X 1 0 = 0) (h21 : X 2 1 = 0)
    (h00 : X 0 0 = 0) (h11 : X 1 1 = 0) (h22 : X 2 2 = 0) (h01 : X 0 1 = 0) :
    Dm K 0 1 X = fun r c => X 1 2 * Eu K 0 2 r c := by
  funext r c; fin_cases r <;> fin_cases c <;> simp [Dm, Eu, h20, h10, h21, h00, h11, h22, h01]

theorem phi8 (X : MatK K 3) (h20 : X 2 0 = 0) (h10 : X 1 0 = 0) (h21 : X 2 1 = 0)
    (h00 : X 0 0 = 0) (h11 : X 1 1 = 0) (h22 : X 2 2 = 0) (h01 : X 0 1 = 0) (h12 : X 1 2 = 0) :
    X = fun r c => X 0 2 * Eu K 0 2 r c := by
  funext r c; fin_cases r <;> fin_cases c <;> simp [Eu, h20, h10, h21, h00, h11, h22, h01, h12]

theorem diagEq (a b c : K.carrier) (h : a + b + c = 0) : b = a + c := by
  have : b = (a + b + c) + (a + c) := by
    ring_nf; simp only [CharTwo.two_eq_zero, mul_zero, zero_mul, add_zero, zero_add]
  rw [this, h, zero_add]

theorem getE02 (W : Sl3Carrier K → Prop) (hW : IsSubmodule (st3 K) W) (N : Sl3Carrier K) (hN : W N)
    (hne : N ≠ (st3 K).zero) : Wm K W (Eu K 0 2) := by
  have hX : Wm K W N.val := ⟨N, hN, rfl⟩
  set X := N.val with hXdef
  have fin : ∀ (a : K.carrier) (Y : MatK K 3), a ≠ 0 → Wm K W Y → Y = (fun r c => a * Eu K 0 2 r c) →
      Wm K W (Eu K 0 2) := by
    intro a Y ha hY hYe
    have := WmSmul K W hW a⁻¹ Y hY
    apply WmCongr K W _ _ this
    rw [hYe]; funext r c; rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  have htr : X 0 0 + X 1 1 + X 2 2 = 0 := trZ K N
  by_cases h20 : X 2 0 = 0
  swap
  · exact fin _ _ h20 (WmD K W hW 1 2 (by decide) _ (WmD K W hW 0 1 (by decide) _ (WmD K W hW 0 2 (by decide) _ hX)))
      (phi1 K X)
  by_cases h10 : X 1 0 = 0
  swap
  · exact fin _ _ h10 (WmD K W hW 0 1 (by decide) _ (WmD K W hW 0 2 (by decide) _ hX)) (phi2 K X h20)
  by_cases h21 : X 2 1 = 0
  swap
  · exact fin _ _ h21 (WmD K W hW 1 2 (by decide) _ (WmD K W hW 0 2 (by decide) _ hX)) (phi3 K X h20 h10)
  by_cases h02 : X 0 0 + X 2 2 = 0
  swap
  · exact fin _ _ h02 (WmD K W hW 0 2 (by decide) _ hX) (phi4 K X h20 h10 h21)
  have h11 : X 1 1 = 0 := by rw [diagEq K _ _ _ htr, h02]
  by_cases h00 : X 0 0 = 0
  swap
  · refine fin _ _ h00 (WmD K W hW 1 2 (by decide) _ (WmD K W hW 0 1 (by decide) _ hX)) ?_
    rw [phi5 K X h20 h10 h21, h11, add_zero]
  have h22 : X 2 2 = 0 := by rw [h00, zero_add] at h02; exact h02
  by_cases h01 : X 0 1 = 0
  swap
  · exact fin _ _ h01 (WmD K W hW 1 2 (by decide) _ hX) (phi6 K X h20 h10 h21 h00 h11 h22)
  by_cases h12 : X 1 2 = 0
  swap
  · exact fin _ _ h12 (WmD K W hW 0 1 (by decide) _ hX) (phi7 K X h20 h10 h21 h00 h11 h22 h01)
  have hX02 : X 0 2 ≠ 0 := by
    intro h
    apply hne
    apply Subtype.ext
    rw [← hXdef, phi8 K X h20 h10 h21 h00 h11 h22 h01 h12, h]
    funext r c; simp; rfl
  exact fin _ _ hX02 hX (phi8 K X h20 h10 h21 h00 h11 h22 h01 h12)

theorem spanSt (W : Sl3Carrier K → Prop) (hW : IsSubmodule (st3 K) W) (h02 : Wm K W (Eu K 0 2)) :
    ∀ N, W N := by
  have d : ∀ i j : Fin 3, i ≠ j → ∀ X, Wm K W X → Wm K W (Dm K i j X) := fun i j h X hX => WmD K W hW i j h X hX
  have h12 : Wm K W (Eu K 1 2) := WmCongr K W _ _ (d 1 0 (by decide) _ h02)
    (by funext r c; fin_cases r <;> fin_cases c <;> simp [Dm, Eu])
  have h01 : Wm K W (Eu K 0 1) := WmCongr K W _ _ (d 2 1 (by decide) _ h02)
    (by funext r c; fin_cases r <;> fin_cases c <;> simp [Dm, Eu])
  have h21 : Wm K W (Eu K 2 1) := WmCongr K W _ _ (d 2 0 (by decide) _ h01)
    (by funext r c; fin_cases r <;> fin_cases c <;> simp [Dm, Eu])
  have h20 : Wm K W (Eu K 2 0) := WmCongr K W _ _ (d 1 0 (by decide) _ h21)
    (by funext r c; fin_cases r <;> fin_cases c <;> simp [Dm, Eu])
  have h10 : Wm K W (Eu K 1 0) := WmCongr K W _ _ (d 1 2 (by decide) _ h20)
    (by funext r c; fin_cases r <;> fin_cases c <;> simp [Dm, Eu])
  have hd1 : Wm K W (fun r c => Eu K 0 0 r c + Eu K 1 1 r c) :=
    WmCongr K W _ _ (WmAdd K W hW _ _ (d 1 0 (by decide) _ h01) h10)
      (by funext r c; fin_cases r <;> fin_cases c <;> simp [Dm, Eu, kSelf])
  have hd2 : Wm K W (fun r c => Eu K 1 1 r c + Eu K 2 2 r c) :=
    WmCongr K W _ _ (WmAdd K W hW _ _ (d 2 1 (by decide) _ h12) h21)
      (by funext r c; fin_cases r <;> fin_cases c <;> simp [Dm, Eu, kSelf])
  intro N
  have htr := diagEq K _ _ _ (trZ K N)
  have hall : Wm K W N.val := by
    have s := WmAdd K W hW _ _ (WmAdd K W hW _ _ (WmAdd K W hW _ _ (WmAdd K W hW _ _
      (WmAdd K W hW _ _ (WmAdd K W hW _ _ (WmAdd K W hW _ _
        (WmSmul K W hW (N.val 0 1) _ h01) (WmSmul K W hW (N.val 0 2) _ h02))
        (WmSmul K W hW (N.val 1 0) _ h10)) (WmSmul K W hW (N.val 1 2) _ h12))
        (WmSmul K W hW (N.val 2 0) _ h20)) (WmSmul K W hW (N.val 2 1) _ h21))
        (WmSmul K W hW (N.val 0 0) _ hd1)) (WmSmul K W hW (N.val 2 2) _ hd2)
    apply WmCongr K W _ _ s
    funext r c; fin_cases r <;> fin_cases c <;> simp [Eu, htr]
  obtain ⟨N', hN', e⟩ := hall
  rwa [Subtype.ext e] at hN'

theorem st3Simple : IsSimpleMod (st3 K) := by
  refine ⟨⟨⟨Eu K 0 2, by rw [trE]; simp [Eu]; rfl⟩, fun h => ?_⟩, fun W hW => ?_⟩
  · have := congrFun (congrFun (congrArg Subtype.val h) 0) 2
    simp [Eu] at this
    exact kNe K this.symm
  · by_cases hex : ∃ N, W N ∧ N ≠ (st3 K).zero
    · right
      obtain ⟨N, hN, hne⟩ := hex
      exact spanSt K W hW (getE02 K W hW N hN hne)
    · left
      intro u hu
      by_contra hc
      exact hex ⟨u, hu, hc⟩

theorem stFixed (Y : Sl3Carrier K) (h1 : (st3 K).act (tE 0 1 (by decide)) Y = Y)
    (h2 : (st3 K).act (tE 1 2 (by decide)) Y = Y) :
    Y.val 0 1 = 0 ∧ Y.val 1 2 = 0 ∧ (Y.val 0 2 = 0 → Y = (st3 K).zero) := by
  have d1 : ∀ r c, Dm K 0 1 Y.val r c = 0 := by
    intro r c
    have := congrFun (congrFun (congrArg Subtype.val h1) r) c
    rw [conjT] at this
    have := congrArg (· + Y.val r c) this
    simp only at this
    rwa [add_comm (Y.val r c), add_assoc, kSelf, add_zero] at this
  have d2 : ∀ r c, Dm K 1 2 Y.val r c = 0 := by
    intro r c
    have := congrFun (congrFun (congrArg Subtype.val h2) r) c
    rw [conjT] at this
    have := congrArg (· + Y.val r c) this
    simp only at this
    rwa [add_comm (Y.val r c), add_assoc, kSelf, add_zero] at this
  have e10 := d1 1 1; have e20 := d1 2 1; have e12 := d1 0 2; have e01 := d2 0 2
  have e21 := d2 2 2; have e0011 := d1 0 1; have e1122 := d2 1 2
  simp [Dm] at e10 e20 e12 e01 e21 e0011 e1122
  rw [e10, add_zero] at e0011
  rw [e21, add_zero] at e1122
  have htr := trZ K Y
  have q1 : Y.val 1 1 = Y.val 0 0 := eqOfAdd (fun u => kSelf K u) e0011
  have q2 : Y.val 2 2 = Y.val 1 1 := eqOfAdd (fun u => kSelf K u) e1122
  have q0 : Y.val 0 0 = 0 := by
    rw [q2, q1] at htr
    have : Y.val 0 0 = Y.val 0 0 + Y.val 0 0 + Y.val 0 0 := by rw [kSelf, zero_add]
    rw [this, htr]
  refine ⟨e01, e12, fun h02 => Subtype.ext ?_⟩
  funext r c
  show _ = K.zero
  fin_cases r <;> fin_cases c <;> simp [e10, e20, e12, e01, e21, q0, q1, q2, h02] <;> rfl

end St3S

theorem noIsoSt (K : Char2Field) {k : Nat} (hk : k < 3) (f : ModIso (extM K 3 k) (st3 K)) : False := by
  set hw := (fun S : KSub 3 k => if isInitSub S then K.one else K.zero)
  set y := f.toFun hw
  have hfix : ∀ i j (h : i ≠ j), i.val < j.val → (st3 K).act (tE i j h) y = y := by
    intro i j h hij
    have := f.map_act (tE i j h) hw
    change f.toFun (extPowAct K (tE i j h) hw) = _ at this
    rw [hwFixed K hk.le _ (transvUT i j hij h)] at this
    exact this.symm
  obtain ⟨y01, y12, yz⟩ := stFixed K y (hfix 0 1 _ (by decide)) (hfix 1 2 _ (by decide))
  have hy02 : y.val 0 2 ≠ 0 := by
    intro h
    have h0 := yz h
    have := congrArg f.invFun h0
    rw [f.left_inv, ← isoZero f, f.left_inv] at this
    have h1 := congrFun this (initSub 3 k hk.le)
    simp only [hw, (isInitE hk.le _).2 rfl, if_true] at h1
    exact kNe K h1.symm
  have key : ∀ r (hr : r + 1 < 3), r + 1 ≠ k →
      (st3 K).act (pS ⟨r, Nat.lt_of_succ_lt hr⟩ ⟨r + 1, hr⟩) y = y := by
    intro r hr hrk
    have h1 := (swapPattern K hk.le r hr (pS ⟨r, Nat.lt_of_succ_lt hr⟩ ⟨r + 1, hr⟩) rfl).2 hrk
    have := f.map_act (pS ⟨r, Nat.lt_of_succ_lt hr⟩ ⟨r + 1, hr⟩) hw
    change f.toFun (extPowAct K _ hw) = _ at this
    rw [h1] at this
    exact this.symm
  by_cases hk2 : k = 2
  · have hr : 0 + 1 < 3 := by omega
    have h := key 0 hr (by omega)
    have := congrFun (congrFun (congrArg Subtype.val h) 0) 2
    rw [conjS] at this
    have e1 : Equiv.swap (⟨0, Nat.lt_of_succ_lt hr⟩ : Fin 3) ⟨0 + 1, hr⟩ 0 = 1 := by simp
    have e2 : Equiv.swap (⟨0, Nat.lt_of_succ_lt hr⟩ : Fin 3) ⟨0 + 1, hr⟩ 2 = 2 := by simp [Equiv.swap_apply_def]
    rw [e1, e2, y12] at this
    exact hy02 this.symm
  · have hr : 1 + 1 < 3 := by omega
    have h := key 1 hr (by omega)
    have := congrFun (congrFun (congrArg Subtype.val h) 0) 2
    rw [conjS] at this
    have e1 : Equiv.swap (⟨1, Nat.lt_of_succ_lt hr⟩ : Fin 3) ⟨1 + 1, hr⟩ 0 = 0 := by simp [Equiv.swap_apply_def]
    have e2 : Equiv.swap (⟨1, Nat.lt_of_succ_lt hr⟩ : Fin 3) ⟨1 + 1, hr⟩ 2 = 1 := by simp
    rw [e1, e2, y01] at this
    exact hy02 this.symm

theorem part3 :
    ∀ K : Char2Field,
      (∃ (L0 : GL2Mod K 2 (KSub 2 0 → K.carrier)) (L1 : GL2Mod K 2 (KSub 2 1 → K.carrier)),
        L0.act = extPowAct K ∧ L1.act = extPowAct K ∧
        IsSimpleMod L0 ∧ IsSimpleMod L1 ∧ ¬ Nonempty (ModIso L0 L1) ∧
        ∀ (V : Type) (M : GL2Mod K 2 V), IsSimpleMod M →
          Nonempty (ModIso M L0) ∨ Nonempty (ModIso M L1)) ∧
      (∃ (L00 : GL2Mod K 3 (KSub 3 0 → K.carrier))
         (L10 : GL2Mod K 3 (KSub 3 1 → K.carrier))
         (L01 : GL2Mod K 3 (KSub 3 2 → K.carrier))
         (St3 : GL2Mod K 3 (Sl3Carrier K)),
        L00.act = extPowAct K ∧ L10.act = extPowAct K ∧ L01.act = extPowAct K ∧
        (∀ u v, (St3.add u v).val = fun i j => K.add (u.val i j) (v.val i j)) ∧
        (∀ c u, (St3.smul c u).val = fun i j => K.mul c (u.val i j)) ∧
        (∀ A M, (St3.act A M).val = matKMul K (matKMul K (mat2Embed K A.mat) M.val) (mat2Embed K A.inv)) ∧
        IsSimpleMod L00 ∧ IsSimpleMod L10 ∧ IsSimpleMod L01 ∧ IsSimpleMod St3 ∧
        ¬ Nonempty (ModIso L00 L10) ∧ ¬ Nonempty (ModIso L00 L01) ∧ ¬ Nonempty (ModIso L00 St3) ∧
        ¬ Nonempty (ModIso L10 L01) ∧ ¬ Nonempty (ModIso L10 St3) ∧ ¬ Nonempty (ModIso L01 St3)) := by
  intro K
  refine ⟨⟨extM K 2 0, extM K 2 1, rfl, rfl, extSimple K (by omega), extSimple K (by omega),
    fun ⟨f⟩ => absurd (extNoIso K (by omega) (by omega) f) (by omega),
    fun V M hM => classify2 K M hM⟩,
    ⟨extM K 3 0, extM K 3 1, extM K 3 2, st3 K, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ => rfl, extSimple K (by omega), extSimple K (by omega), extSimple K (by omega),
      st3Simple K, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro ⟨f⟩; exact absurd (extNoIso K (by omega) (by omega) f) (by omega)
  · rintro ⟨f⟩; exact absurd (extNoIso K (by omega) (by omega) f) (by omega)
  · rintro ⟨f⟩; exact noIsoSt K (by omega) f
  · rintro ⟨f⟩; exact absurd (extNoIso K (by omega) (by omega) f) (by omega)
  · rintro ⟨f⟩; exact noIsoSt K (by omega) f
  · rintro ⟨f⟩; exact noIsoSt K (by omega) f

end OMA.S_mo_312392

theorem OMA.solution : type_of% @OMA.S_mo_312392.main :=
  ⟨OMA.S_mo_312392.part1, OMA.S_mo_312392.part2, OMA.S_mo_312392.part3, OMA.S_mo_312392.part4⟩
