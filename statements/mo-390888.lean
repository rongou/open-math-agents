import Mathlib.Tactic.Ring

/-!
# MathOverflow 390888: Hidden grading on kS_n

Source: https://mathoverflow.net/questions/390888
Title: Hidden grading on kS_n

Formalizes commutative rings, associative algebras, internal Z-gradings, graded algebra
isomorphisms, finite groups, symmetric groups S_2 and S_3 (as genuine bijections of Fin 2
and Fin 3), group algebras R[G] with convolution product, and the 6-dimensional KLR /
Brauer-tree quiver algebra F_3(0 <-> 1)/(aba, bab):
1. Explicit Brundan-Kleshchev Z-grading on F_2[S_2]: nontrivial grading with deg(1) = 0,
   deg(1 + (12)) = 2, and the transposition (12) is not homogeneous.
2. Explicit Brundan-Kleshchev Z-grading on F_2[S_3]: nontrivial grading with central
   idempotent 1 + (123) + (132) in degree 0, the all-permutations sum in degree 2, and
   the transposition (12) not homogeneous.
3. Explicit non-commutative Brundan-Kleshchev / KLR grading on F_3[S_3]: graded algebra
   isomorphism F_3[S_3] ~= F_3(0 <-> 1)/(aba, bab) with nonzero homogeneous elements in
   degrees 0, 1, 2 (including (12) in degree 0 and the all-permutations sum in degree 2),
   while (23) is not homogeneous.
4. Contrast with the semisimple (Maschke) case F_3[S_2] (p = 3 does not divide 2!):
   every Z-grading on F_3[S_2] is trivial (concentrated in degree 0).
-/

namespace OMA.S_mo_390888

/-- A commutative unital ring. -/
structure CommRingData where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier -> Carrier -> Carrier
  neg : Carrier -> Carrier
  mul : Carrier -> Carrier -> Carrier
  add_assoc : ∀ a b c : Carrier, add (add a b) c = add a (add b c)
  zero_add : ∀ a : Carrier, add zero a = a
  add_comm : ∀ a b : Carrier, add a b = add b a
  add_left_neg : ∀ a : Carrier, add (neg a) a = zero
  mul_assoc : ∀ a b c : Carrier, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : Carrier, mul one a = a
  mul_comm : ∀ a b : Carrier, mul a b = mul b a
  left_distrib : ∀ a b c : Carrier, mul a (add b c) = add (mul a b) (mul a c)

/-- The finite field `F_2` represented by `Bool`. -/
def f2Ring : CommRingData where
  Carrier := Bool
  zero := false
  one := true
  add a b := xor a b
  neg a := a
  mul a b := and a b
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  add_left_neg a := by cases a <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl

/-- The finite field `F_3` represented by `Fin 3`. -/
def f3Ring : CommRingData where
  Carrier := Fin 3
  zero := ⟨0, by omega⟩
  one := ⟨1, by omega⟩
  add a b := ⟨(a.val + b.val) % 3, by omega⟩
  neg a := ⟨(3 - a.val) % 3, by omega⟩
  mul a b := ⟨(a.val * b.val) % 3, by omega⟩
  add_assoc := by decide
  zero_add := by decide
  add_comm := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_comm := by decide
  left_distrib := by decide

/-- An associative unital algebra over a commutative ring `R`. -/
structure AlgData (R : CommRingData) where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier -> Carrier -> Carrier
  neg : Carrier -> Carrier
  mul : Carrier -> Carrier -> Carrier
  smul : R.Carrier -> Carrier -> Carrier
  add_assoc : ∀ a b c : Carrier, add (add a b) c = add a (add b c)
  zero_add : ∀ a : Carrier, add zero a = a
  add_comm : ∀ a b : Carrier, add a b = add b a
  add_left_neg : ∀ a : Carrier, add (neg a) a = zero
  mul_assoc : ∀ a b c : Carrier, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : Carrier, mul one a = a
  mul_one : ∀ a : Carrier, mul a one = a
  left_distrib : ∀ a b c : Carrier, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c : Carrier, mul (add a b) c = add (mul a c) (mul b c)
  smul_add : ∀ (r : R.Carrier) (a b : Carrier), smul r (add a b) = add (smul r a) (smul r b)
  add_smul : ∀ (r s : R.Carrier) (a : Carrier), smul (R.add r s) a = add (smul r a) (smul s a)
  mul_smul : ∀ (r s : R.Carrier) (a : Carrier), smul (R.mul r s) a = smul r (smul s a)
  one_smul : ∀ a : Carrier, smul R.one a = a
  smul_mul_assoc : ∀ (r : R.Carrier) (a b : Carrier), mul (smul r a) b = smul r (mul a b)
  mul_smul_comm : ∀ (r : R.Carrier) (a b : Carrier), mul a (smul r b) = smul r (mul a b)

/-- Sum of a list of elements in an algebra. -/
def algListSum {R : CommRingData} (A : AlgData R) : List A.Carrier -> A.Carrier
  | [] => A.zero
  | x :: xs => A.add x (algListSum A xs)

/-- An internal `Int`-grading on an `R`-algebra `A`: a direct sum decomposition
`A = bigoplus_{d : Int} A_d` with `1 in A_0` and `A_d * A_e <= A_{d+e}`. -/
structure ZGrading {R : CommRingData} (A : AlgData R) where
  isHomog : Int -> A.Carrier -> Prop
  zero_mem : ∀ d : Int, isHomog d A.zero
  add_mem : ∀ (d : Int) (x y : A.Carrier), isHomog d x -> isHomog d y -> isHomog d (A.add x y)
  smul_mem : ∀ (d : Int) (r : R.Carrier) (x : A.Carrier), isHomog d x -> isHomog d (A.smul r x)
  one_mem : isHomog 0 A.one
  mul_mem : ∀ (d e : Int) (x y : A.Carrier),
    isHomog d x -> isHomog e y -> isHomog (d + e) (A.mul x y)
  decomp : A.Carrier -> Int -> A.Carrier
  support : A.Carrier -> List Int
  decomp_mem : ∀ (x : A.Carrier) (d : Int), isHomog d (decomp x d)
  decomp_sum : ∀ x : A.Carrier, algListSum A ((support x).map (decomp x)) = x
  decomp_homog_eq : ∀ (d : Int) (x : A.Carrier), isHomog d x -> decomp x d = x
  decomp_homog_ne : ∀ (d e : Int) (x : A.Carrier), isHomog d x -> e ≠ d -> decomp x e = A.zero

/-- An element `x` is homogeneous if it belongs to `A_d` for some degree `d : Int`. -/
def IsHomogeneous {R : CommRingData} {A : AlgData R} (G : ZGrading A) (x : A.Carrier) : Prop :=
  ∃ d : Int, G.isHomog d x

/-- A `Z`-grading is nontrivial if it has a nonzero homogeneous element of nonzero degree. -/
def IsNontrivialGrading {R : CommRingData} {A : AlgData R} (G : ZGrading A) : Prop :=
  ∃ (d : Int) (x : A.Carrier), d ≠ 0 ∧ G.isHomog d x ∧ x ≠ A.zero

/-- An isomorphism of `Z`-graded `R`-algebras. -/
structure GradedAlgIso {R : CommRingData}
    (A : AlgData R) (GA : ZGrading A) (B : AlgData R) (GB : ZGrading B) where
  toFun : A.Carrier -> B.Carrier
  invFun : B.Carrier -> A.Carrier
  left_inv : ∀ x : A.Carrier, invFun (toFun x) = x
  right_inv : ∀ y : B.Carrier, toFun (invFun y) = y
  map_one : toFun A.one = B.one
  map_add : ∀ x y : A.Carrier, toFun (A.add x y) = B.add (toFun x) (toFun y)
  map_mul : ∀ x y : A.Carrier, toFun (A.mul x y) = B.mul (toFun x) (toFun y)
  map_smul : ∀ (r : R.Carrier) (x : A.Carrier), toFun (A.smul r x) = B.smul r (toFun x)
  map_homog : ∀ (d : Int) (x : A.Carrier), GA.isHomog d x ↔ GB.isHomog d (toFun x)

/-- A finite group equipped with a duplicate-free enumeration of its elements. -/
structure FinGroup where
  Elem : Type
  elems : List Elem
  one : Elem
  mul : Elem -> Elem -> Elem
  inv : Elem -> Elem
  decEq : DecidableEq Elem
  mul_assoc : ∀ a b c : Elem, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : Elem, mul one a = a
  mul_one : ∀ a : Elem, mul a one = a
  mul_left_inv : ∀ a : Elem, mul (inv a) a = one
  mul_right_inv : ∀ a : Elem, mul a (inv a) = one
  elems_complete : ∀ a : Elem, a ∈ elems
  elems_nodup : elems.Nodup

/-- Genuine permutations (bijections) of `Fin n`. -/
structure Perm (n : Nat) where
  toFun : Fin n -> Fin n
  invFun : Fin n -> Fin n
  left_inv : ∀ i : Fin n, invFun (toFun i) = i
  right_inv : ∀ i : Fin n, toFun (invFun i) = i

/-- Identity permutation of `Fin n`. -/
def Perm.id (n : Nat) : Perm n where
  toFun i := i
  invFun i := i
  left_inv _ := rfl
  right_inv _ := rfl

/-- Composition of permutations of `Fin n`. -/
def Perm.comp {n : Nat} (p q : Perm n) : Perm n where
  toFun i := p.toFun (q.toFun i)
  invFun i := q.invFun (p.invFun i)
  left_inv i := by rw [p.left_inv, q.left_inv]
  right_inv i := by rw [q.right_inv, p.right_inv]

/-- Inverse of a permutation of `Fin n`. -/
def Perm.inv {n : Nat} (p : Perm n) : Perm n where
  toFun := p.invFun
  invFun := p.toFun
  left_inv := p.right_inv
  right_inv := p.left_inv

/-- Decidable equality on `Perm n`. -/
def Perm.decEq (n : Nat) : DecidableEq (Perm n) :=
  let permExt : ∀ {p q : Perm n}, (∀ i : Fin n, p.toFun i = q.toFun i) -> p = q := by
    intro p q h
    have h1 : p.toFun = q.toFun := funext h
    have h2 : p.invFun = q.invFun := by
      funext i
      have hq := q.right_inv i
      have hp := p.left_inv (q.invFun i)
      rw [h1, hq] at hp
      exact hp
    cases p; cases q
    simp only at h1 h2
    subst h1; subst h2
    rfl
  fun p q =>
    if h : ∀ i : Fin n, p.toFun i = q.toFun i then
      isTrue (permExt h)
    else
      isFalse (fun hpq => h (fun i => by rw [hpq]))

/-- Identity in `S_2`. -/
def sym2Id : Perm 2 := Perm.id 2

/-- Transposition `(12)` in `S_2`. -/
def sym2Swap : Perm 2 where
  toFun
    | ⟨0, _⟩ => ⟨1, by omega⟩
    | ⟨1, _⟩ => ⟨0, by omega⟩
  invFun
    | ⟨0, _⟩ => ⟨1, by omega⟩
    | ⟨1, _⟩ => ⟨0, by omega⟩
  left_inv := by decide
  right_inv := by decide

/-- The symmetric group `S_2` on `Fin 2`. -/
def sym2Group : FinGroup :=
  let permExt : ∀ {p q : Perm 2}, (∀ i : Fin 2, p.toFun i = q.toFun i) -> p = q := by
    intro p q h
    have h1 : p.toFun = q.toFun := funext h
    have h2 : p.invFun = q.invFun := by
      funext i
      have hq := q.right_inv i
      have hp := p.left_inv (q.invFun i)
      rw [h1, hq] at hp
      exact hp
    cases p; cases q
    simp only at h1 h2
    subst h1; subst h2
    rfl
  {
    Elem := Perm 2
    elems := [sym2Id, sym2Swap]
    one := sym2Id
    mul := Perm.comp
    inv := Perm.inv
    decEq := Perm.decEq 2
    mul_assoc _ _ _ := permExt (fun _ => rfl)
    one_mul _ := permExt (fun _ => rfl)
    mul_one _ := permExt (fun _ => rfl)
    mul_left_inv p := permExt (fun i => p.left_inv i)
    mul_right_inv p := permExt (fun i => p.right_inv i)
    elems_complete p := by
      have hne : p.toFun ⟨0, by omega⟩ ≠ p.toFun ⟨1, by omega⟩ := by
        intro heq
        have h := congrArg p.invFun heq
        rw [p.left_inv, p.left_inv] at h
        cases h
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      match h0 : p.toFun ⟨0, by omega⟩, h1 : p.toFun ⟨1, by omega⟩ with
      | ⟨0, _⟩, ⟨0, _⟩ => rw [h0, h1] at hne; exact False.elim (hne rfl)
      | ⟨0, _⟩, ⟨1, _⟩ =>
        left; apply permExt; intro i
        match i with
        | ⟨0, _⟩ => exact h0
        | ⟨1, _⟩ => exact h1
      | ⟨1, _⟩, ⟨0, _⟩ =>
        right; apply permExt; intro i
        match i with
        | ⟨0, _⟩ => exact h0
        | ⟨1, _⟩ => exact h1
      | ⟨1, _⟩, ⟨1, _⟩ => rw [h0, h1] at hne; exact False.elim (hne rfl)
    elems_nodup := by
      refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
      intro hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      have h := congrArg (fun p => p.toFun ⟨0, by omega⟩) hmem
      cases h
  }

/-- Identity in `S_3`. -/
def sym3Id : Perm 3 := Perm.id 3

/-- Adjacent transposition `s_1 = (12)` in `S_3`. -/
def sym3S1 : Perm 3 where
  toFun
    | ⟨0, _⟩ => ⟨1, by omega⟩
    | ⟨1, _⟩ => ⟨0, by omega⟩
    | ⟨2, _⟩ => ⟨2, by omega⟩
  invFun
    | ⟨0, _⟩ => ⟨1, by omega⟩
    | ⟨1, _⟩ => ⟨0, by omega⟩
    | ⟨2, _⟩ => ⟨2, by omega⟩
  left_inv := by decide
  right_inv := by decide

/-- Adjacent transposition `s_2 = (23)` in `S_3`. -/
def sym3S2 : Perm 3 where
  toFun
    | ⟨0, _⟩ => ⟨0, by omega⟩
    | ⟨1, _⟩ => ⟨2, by omega⟩
    | ⟨2, _⟩ => ⟨1, by omega⟩
  invFun
    | ⟨0, _⟩ => ⟨0, by omega⟩
    | ⟨1, _⟩ => ⟨2, by omega⟩
    | ⟨2, _⟩ => ⟨1, by omega⟩
  left_inv := by decide
  right_inv := by decide

/-- 3-cycle `c = s_1 * s_2 = (123)` in `S_3`. -/
def sym3C : Perm 3 := Perm.comp sym3S1 sym3S2

/-- 3-cycle `c^2 = s_2 * s_1 = (132)` in `S_3`. -/
def sym3C2 : Perm 3 := Perm.comp sym3S2 sym3S1

/-- Transposition `s_1 * s_2 * s_1 = (13)` in `S_3`. -/
def sym3S3 : Perm 3 := Perm.comp sym3S1 (Perm.comp sym3S2 sym3S1)

/-- The symmetric group `S_3` on `Fin 3`. -/
def sym3Group : FinGroup :=
  let permExt : ∀ {p q : Perm 3}, (∀ i : Fin 3, p.toFun i = q.toFun i) -> p = q := by
    intro p q h
    have h1 : p.toFun = q.toFun := funext h
    have h2 : p.invFun = q.invFun := by
      funext i
      have hq := q.right_inv i
      have hp := p.left_inv (q.invFun i)
      rw [h1, hq] at hp
      exact hp
    cases p; cases q
    simp only at h1 h2
    subst h1; subst h2
    rfl
  {
    Elem := Perm 3
    elems := [sym3Id, sym3S1, sym3S2, sym3C, sym3C2, sym3S3]
    one := sym3Id
    mul := Perm.comp
    inv := Perm.inv
    decEq := Perm.decEq 3
    mul_assoc _ _ _ := permExt (fun _ => rfl)
    one_mul _ := permExt (fun _ => rfl)
    mul_one _ := permExt (fun _ => rfl)
    mul_left_inv p := permExt (fun i => p.left_inv i)
    mul_right_inv p := permExt (fun i => p.right_inv i)
    elems_complete p := by
      have hinj : ∀ i j : Fin 3, p.toFun i = p.toFun j -> i = j := by
        intro i j heq
        have h := congrArg p.invFun heq
        rw [p.left_inv, p.left_inv] at h
        exact h
      have h01 : p.toFun ⟨0, by omega⟩ ≠ p.toFun ⟨1, by omega⟩ := fun h => by
        have := hinj _ _ h; cases this
      have h02 : p.toFun ⟨0, by omega⟩ ≠ p.toFun ⟨2, by omega⟩ := fun h => by
        have := hinj _ _ h; cases this
      have h12 : p.toFun ⟨1, by omega⟩ ≠ p.toFun ⟨2, by omega⟩ := fun h => by
        have := hinj _ _ h; cases this
      have hfin3 : ∀ x : Fin 3, x = ⟨0, by omega⟩ ∨ x = ⟨1, by omega⟩ ∨ x = ⟨2, by omega⟩ := by
        intro ⟨v, hv⟩
        by_cases hv0 : v = 0
        · left; exact Fin.ext hv0
        · by_cases hv1 : v = 1
          · right; left; exact Fin.ext hv1
          · right; right; exact Fin.ext (by dsimp; omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases hfin3 (p.toFun ⟨0, by omega⟩) with h0 | h0 | h0 <;>
      rcases hfin3 (p.toFun ⟨1, by omega⟩) with h1 | h1 | h1 <;>
      rcases hfin3 (p.toFun ⟨2, by omega⟩) with h2 | h2 | h2
      all_goals first
        | (rw [h0, h1] at h01; exact False.elim (h01 rfl))
        | (rw [h0, h2] at h02; exact False.elim (h02 rfl))
        | (rw [h1, h2] at h12; exact False.elim (h12 rfl))
        | (left; apply permExt; intro i; match i with | ⟨0, _⟩ => exact h0 | ⟨1, _⟩ => exact h1 | ⟨2, _⟩ => exact h2)
        | (right; left; apply permExt; intro i; match i with | ⟨0, _⟩ => exact h0 | ⟨1, _⟩ => exact h1 | ⟨2, _⟩ => exact h2)
        | (right; right; left; apply permExt; intro i; match i with | ⟨0, _⟩ => exact h0 | ⟨1, _⟩ => exact h1 | ⟨2, _⟩ => exact h2)
        | (right; right; right; left; apply permExt; intro i; match i with | ⟨0, _⟩ => exact h0 | ⟨1, _⟩ => exact h1 | ⟨2, _⟩ => exact h2)
        | (right; right; right; right; left; apply permExt; intro i; match i with | ⟨0, _⟩ => exact h0 | ⟨1, _⟩ => exact h1 | ⟨2, _⟩ => exact h2)
        | (right; right; right; right; right; apply permExt; intro i; match i with | ⟨0, _⟩ => exact h0 | ⟨1, _⟩ => exact h1 | ⟨2, _⟩ => exact h2)
    elems_nodup := by
      have hneq : ∀ {p q : Perm 3}, (p.toFun ⟨0, by omega⟩ ≠ q.toFun ⟨0, by omega⟩ ∨
          p.toFun ⟨1, by omega⟩ ≠ q.toFun ⟨1, by omega⟩) -> p ≠ q := by
        intro p q hor heq
        rcases hor with h | h
        · exact h (congrArg (fun r => r.toFun ⟨0, by omega⟩) heq)
        · exact h (congrArg (fun r => r.toFun ⟨1, by omega⟩) heq)
      refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
        List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
          List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩⟩⟩⟩⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro (h | h | h | h | h)
        · exact hneq (Or.inl (by decide)) h
        · exact hneq (Or.inr (by decide)) h
        · exact hneq (Or.inl (by decide)) h
        · exact hneq (Or.inl (by decide)) h
        · exact hneq (Or.inl (by decide)) h
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro (h | h | h | h)
        · exact hneq (Or.inl (by decide)) h
        · exact hneq (Or.inr (by decide)) h
        · exact hneq (Or.inl (by decide)) h
        · exact hneq (Or.inl (by decide)) h
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro (h | h | h)
        · exact hneq (Or.inl (by decide)) h
        · exact hneq (Or.inl (by decide)) h
        · exact hneq (Or.inl (by decide)) h
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro (h | h)
        · exact hneq (Or.inl (by decide)) h
        · exact hneq (Or.inl (by decide)) h
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        intro h
        exact hneq (Or.inr (by decide)) h
  }

/-- Sum of a list of elements in a commutative ring. -/
def ringListSum (R : CommRingData) : List R.Carrier -> R.Carrier
  | [] => R.zero
  | x :: xs => R.add x (ringListSum R xs)

/-- The group algebra `R[G]` with convolution multiplication. -/
def groupAlg (R : CommRingData) (G : FinGroup) : AlgData R :=
  let nodup_map {α β : Type} {f : α -> β} (hf : ∀ x y, f x = f y -> x = y)
      {l : List α} (hl : l.Nodup) : (l.map f).Nodup := by
    induction l with
    | nil => exact List.nodup_nil
    | cons a as ih =>
      rcases List.nodup_cons.mp hl with ⟨ha, has⟩
      refine List.nodup_cons.mpr ⟨?_, ih has⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨x, hx, hfx⟩
      exact ha ((hf x a hfx) ▸ hx)

  let ringListSum_mul_left (R : CommRingData) (r : R.Carrier) (l : List R.Carrier) :
      R.mul r (ringListSum R l) = ringListSum R (l.map (R.mul r)) := by
    induction l with
    | nil =>
      show R.mul r R.zero = R.zero
      have h1 : R.add (R.mul r R.zero) (R.mul r R.zero) = R.mul r R.zero := by
        rw [← R.left_distrib, R.zero_add]
      calc R.mul r R.zero = R.add R.zero (R.mul r R.zero) := (R.zero_add _).symm
        _ = R.add (R.add (R.neg (R.mul r R.zero)) (R.mul r R.zero)) (R.mul r R.zero) := by
            rw [R.add_left_neg]
        _ = R.add (R.neg (R.mul r R.zero)) (R.add (R.mul r R.zero) (R.mul r R.zero)) :=
            R.add_assoc _ _ _
        _ = R.add (R.neg (R.mul r R.zero)) (R.mul r R.zero) := by rw [h1]
        _ = R.zero := R.add_left_neg _
    | cons x xs ih =>
      show R.mul r (R.add x (ringListSum R xs)) = R.add (R.mul r x) (ringListSum R (xs.map (R.mul r)))
      rw [R.left_distrib, ih]

  let ringListSum_add {α : Type} (R : CommRingData) (l : List α) (f g : α -> R.Carrier) :
      ringListSum R (l.map (fun a => R.add (f a) (g a))) =
      R.add (ringListSum R (l.map f)) (ringListSum R (l.map g)) := by
    induction l with
    | nil => exact (R.zero_add R.zero).symm
    | cons x xs ih =>
      show R.add (R.add (f x) (g x)) (ringListSum R (xs.map (fun a => R.add (f a) (g a)))) =
        R.add (R.add (f x) (ringListSum R (xs.map f))) (R.add (g x) (ringListSum R (xs.map g)))
      rw [ih]
      rw [R.add_assoc, R.add_assoc, ← R.add_assoc (g x), R.add_comm (g x) (ringListSum R (xs.map f)),
        R.add_assoc (ringListSum R (xs.map f))]

  let ringListSum_zero {α : Type} (R : CommRingData) (l : List α)
      (f : α -> R.Carrier) (hf : ∀ a, a ∈ l -> f a = R.zero) :
      ringListSum R (l.map f) = R.zero := by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      show R.add (f x) (ringListSum R (xs.map f)) = R.zero
      rw [hf x (List.mem_cons_self ..), ih (fun a ha => hf a (List.mem_cons_of_mem x ha)), R.zero_add]

  let ringListSum_swap {α β : Type} (R : CommRingData)
      (l1 : List α) (l2 : List β) (f : α -> β -> R.Carrier) :
      ringListSum R (l1.map (fun a => ringListSum R (l2.map (fun b => f a b)))) =
      ringListSum R (l2.map (fun b => ringListSum R (l1.map (fun a => f a b)))) := by
    induction l1 with
    | nil =>
      exact (ringListSum_zero R l2 (fun _ => R.zero) (fun _ _ => rfl)).symm
    | cons a as ih =>
      show R.add (ringListSum R (l2.map (fun b => f a b)))
        (ringListSum R (as.map (fun a' => ringListSum R (l2.map (fun b => f a' b))))) =
        ringListSum R (l2.map (fun b => R.add (f a b) (ringListSum R (as.map (fun a' => f a' b)))))
      rw [ih, ringListSum_add]

  let ringListSum_erase {α : Type} [DecidableEq α] (R : CommRingData)
      (l : List α) (a : α) (ha : a ∈ l) (f : α -> R.Carrier) :
      ringListSum R (l.map f) = R.add (f a) (ringListSum R ((l.erase a).map f)) := by
    induction l with
    | nil => cases ha
    | cons x xs ih =>
      by_cases hxa : x = a
      · subst hxa
        simp [List.erase_cons_head]
        rfl
      · have hmem : a ∈ xs := by
          rcases List.mem_cons.mp ha with rfl | h
          · exact False.elim (hxa rfl)
          · exact h
        have hne : (x == a) = false := beq_false_of_ne hxa
        rw [List.erase_cons_tail (by simp [hne])]
        show R.add (f x) (ringListSum R (xs.map f)) =
          R.add (f a) (R.add (f x) (ringListSum R ((xs.erase a).map f)))
        rw [ih hmem, ← R.add_assoc, R.add_comm (f x) (f a), R.add_assoc]

  let ringListSum_of_nodup_equiv {α : Type} [DecidableEq α] (R : CommRingData)
      (l1 l2 : List α) (h1 : l1.Nodup) (h2 : l2.Nodup) (heq : ∀ a, a ∈ l1 ↔ a ∈ l2)
      (f : α -> R.Carrier) :
      ringListSum R (l1.map f) = ringListSum R (l2.map f) := by
    induction l1 generalizing l2 with
    | nil =>
      cases l2 with
      | nil => rfl
      | cons y ys =>
        have := (heq y).mpr (List.mem_cons_self ..)
        cases this
    | cons x xs ih =>
      have hx2 : x ∈ l2 := (heq x).mp (List.mem_cons_self ..)
      have hnd : x ∉ xs ∧ xs.Nodup := List.nodup_cons.mp h1
      rw [ringListSum_erase R l2 x hx2 f]
      show R.add (f x) (ringListSum R (xs.map f)) =
        R.add (f x) (ringListSum R ((l2.erase x).map f))
      congr 1
      apply ih (l2.erase x) hnd.2 (h2.erase x)
      intro a
      constructor
      · intro ha
        have hax : a ≠ x := fun h => hnd.1 (h ▸ ha)
        exact (List.mem_erase_of_ne hax).mpr ((heq a).mp (List.mem_cons_of_mem x ha))
      · intro ha
        have hax : a ≠ x := by
          intro h
          subst h
          exact h2.not_mem_erase ha
        have ha2 : a ∈ l2 := List.mem_of_mem_erase ha
        rcases List.mem_cons.mp ((heq a).mpr ha2) with rfl | h
        · exact False.elim (hax rfl)
        · exact h
  {
    Carrier := G.Elem -> R.Carrier
    zero _ := R.zero
    one g := @ite _ (g = G.one) (G.decEq g G.one) R.one R.zero
    add x y g := R.add (x g) (y g)
    neg x g := R.neg (x g)
    mul x y g :=
      ringListSum R (G.elems.map (fun h => R.mul (x h) (y (G.mul (G.inv h) g))))
    smul r x g := R.mul r (x g)
    add_assoc a b c := funext (fun g => R.add_assoc (a g) (b g) (c g))
    zero_add a := funext (fun g => R.zero_add (a g))
    add_comm a b := funext (fun g => R.add_comm (a g) (b g))
    add_left_neg a := funext (fun g => R.add_left_neg (a g))
    mul_assoc a b c := by
      funext g
      let _ : DecidableEq G.Elem := G.decEq
      have hmul_r : ∀ (r : R.Carrier) (l : List R.Carrier),
          R.mul (ringListSum R l) r = ringListSum R (l.map (fun t => R.mul t r)) := by
        intro r l
        rw [R.mul_comm, ringListSum_mul_left]
        congr 1
        induction l with
        | nil => rfl
        | cons u us ih =>
          show R.mul r u :: us.map (R.mul r) = R.mul u r :: us.map (fun t => R.mul t r)
          rw [R.mul_comm r u, ih]
      show ringListSum R (G.elems.map (fun h1 =>
          R.mul (ringListSum R (G.elems.map (fun h2 => R.mul (a h2) (b (G.mul (G.inv h2) h1)))))
            (c (G.mul (G.inv h1) g)))) =
        ringListSum R (G.elems.map (fun h2 =>
          R.mul (a h2)
            (ringListSum R (G.elems.map (fun k => R.mul (b k) (c (G.mul (G.inv k) (G.mul (G.inv h2) g))))))))
      have hL : ringListSum R (G.elems.map (fun h1 =>
          R.mul (ringListSum R (G.elems.map (fun h2 => R.mul (a h2) (b (G.mul (G.inv h2) h1)))))
            (c (G.mul (G.inv h1) g)))) =
        ringListSum R (G.elems.map (fun h1 =>
          ringListSum R (G.elems.map (fun h2 =>
            R.mul (R.mul (a h2) (b (G.mul (G.inv h2) h1))) (c (G.mul (G.inv h1) g)))))) := by
        congr 1
        apply List.map_congr_left
        intro h1 _
        rw [hmul_r, List.map_map]
        rfl
      have hR : ringListSum R (G.elems.map (fun h2 =>
          R.mul (a h2)
            (ringListSum R (G.elems.map (fun k => R.mul (b k) (c (G.mul (G.inv k) (G.mul (G.inv h2) g)))))))) =
        ringListSum R (G.elems.map (fun h2 =>
          ringListSum R (G.elems.map (fun k =>
            R.mul (a h2) (R.mul (b k) (c (G.mul (G.inv k) (G.mul (G.inv h2) g)))))))) := by
        congr 1
        apply List.map_congr_left
        intro h2 _
        rw [ringListSum_mul_left, List.map_map]
        rfl
      rw [hL, hR, ringListSum_swap]
      congr 1
      apply List.map_congr_left
      intro h2 _
      have hbij : ringListSum R (G.elems.map (fun h1 =>
          R.mul (R.mul (a h2) (b (G.mul (G.inv h2) h1))) (c (G.mul (G.inv h1) g)))) =
        ringListSum R ((G.elems.map (fun k => G.mul h2 k)).map (fun h1 =>
          R.mul (R.mul (a h2) (b (G.mul (G.inv h2) h1))) (c (G.mul (G.inv h1) g)))) := by
        apply ringListSum_of_nodup_equiv R G.elems (G.elems.map (fun k => G.mul h2 k)) G.elems_nodup
        · apply nodup_map _ G.elems_nodup
          intro x y hxy
          have h := congrArg (G.mul (G.inv h2)) hxy
          rw [← G.mul_assoc, ← G.mul_assoc, G.mul_left_inv, G.one_mul, G.one_mul] at h
          exact h
        · intro h1
          constructor
          · intro _
            exact List.mem_map.mpr ⟨G.mul (G.inv h2) h1, G.elems_complete _,
              by rw [← G.mul_assoc, G.mul_right_inv, G.one_mul]⟩
          · intro _
            exact G.elems_complete h1
      rw [hbij, List.map_map]
      congr 1
      apply List.map_congr_left
      intro k _
      have hinv1 : G.mul (G.inv h2) (G.mul h2 k) = k := by
        rw [← G.mul_assoc, G.mul_left_inv, G.one_mul]
      have hinv2 : G.inv (G.mul h2 k) = G.mul (G.inv k) (G.inv h2) := by
        have h1 : G.mul (G.mul (G.inv k) (G.inv h2)) (G.mul h2 k) = G.one := by
          rw [G.mul_assoc, ← G.mul_assoc (G.inv h2), G.mul_left_inv, G.one_mul, G.mul_left_inv]
        calc G.inv (G.mul h2 k) = G.mul G.one (G.inv (G.mul h2 k)) := (G.one_mul _).symm
          _ = G.mul (G.mul (G.mul (G.inv k) (G.inv h2)) (G.mul h2 k)) (G.inv (G.mul h2 k)) := by rw [h1]
          _ = G.mul (G.mul (G.inv k) (G.inv h2)) (G.mul (G.mul h2 k) (G.inv (G.mul h2 k))) := G.mul_assoc _ _ _
          _ = G.mul (G.mul (G.inv k) (G.inv h2)) G.one := by rw [G.mul_right_inv]
          _ = G.mul (G.inv k) (G.inv h2) := G.mul_one _
      have hinv3 : G.mul (G.inv (G.mul h2 k)) g = G.mul (G.inv k) (G.mul (G.inv h2) g) := by
        rw [hinv2, G.mul_assoc]
      show R.mul (R.mul (a h2) (b (G.mul (G.inv h2) (G.mul h2 k)))) (c (G.mul (G.inv (G.mul h2 k)) g)) =
        R.mul (a h2) (R.mul (b k) (c (G.mul (G.inv k) (G.mul (G.inv h2) g))))
      rw [hinv1, hinv3, R.mul_assoc]
    one_mul a := by
      funext g
      let _ : DecidableEq G.Elem := G.decEq
      have hzero : ∀ r : R.Carrier, R.mul R.zero r = R.zero := fun r => by
        rw [R.mul_comm]
        exact ringListSum_mul_left R r []
      have h1 := ringListSum_erase R G.elems G.one (G.elems_complete G.one)
        (fun h => R.mul (@ite _ (h = G.one) (G.decEq h G.one) R.one R.zero) (a (G.mul (G.inv h) g)))
      show ringListSum R (G.elems.map (fun h =>
          R.mul (@ite _ (h = G.one) (G.decEq h G.one) R.one R.zero) (a (G.mul (G.inv h) g)))) = a g
      rw [h1]
      have hrest : ringListSum R ((G.elems.erase G.one).map (fun h =>
          R.mul (@ite _ (h = G.one) (G.decEq h G.one) R.one R.zero) (a (G.mul (G.inv h) g)))) = R.zero := by
        apply ringListSum_zero
        intro h hh
        have hne : h ≠ G.one := fun heq => by
          subst heq; exact G.elems_nodup.not_mem_erase hh
        simp [hne, hzero]
      have hinv1 : G.inv G.one = G.one := by
        calc G.inv G.one = G.mul (G.inv G.one) G.one := (G.mul_one _).symm
          _ = G.one := G.mul_left_inv G.one
      rw [hrest, R.add_comm, R.zero_add]
      simp [hinv1, G.one_mul, R.one_mul]
    mul_one a := by
      funext g
      let _ : DecidableEq G.Elem := G.decEq
      have hzero : ∀ r : R.Carrier, R.mul r R.zero = R.zero := fun r =>
        ringListSum_mul_left R r []
      have h1 := ringListSum_erase R G.elems g (G.elems_complete g)
        (fun h => R.mul (a h) (@ite _ (G.mul (G.inv h) g = G.one) (G.decEq _ G.one) R.one R.zero))
      show ringListSum R (G.elems.map (fun h =>
          R.mul (a h) (@ite _ (G.mul (G.inv h) g = G.one) (G.decEq _ G.one) R.one R.zero))) = a g
      rw [h1]
      have hrest : ringListSum R ((G.elems.erase g).map (fun h =>
          R.mul (a h) (@ite _ (G.mul (G.inv h) g = G.one) (G.decEq _ G.one) R.one R.zero))) = R.zero := by
        apply ringListSum_zero
        intro h hh
        have hne : G.mul (G.inv h) g ≠ G.one := by
          intro heq
          have h2 : g = h := by
            calc g = G.mul G.one g := (G.one_mul g).symm
              _ = G.mul (G.mul h (G.inv h)) g := by rw [G.mul_right_inv]
              _ = G.mul h (G.mul (G.inv h) g) := G.mul_assoc _ _ _
              _ = G.mul h G.one := by rw [heq]
              _ = h := G.mul_one h
          subst h2
          exact G.elems_nodup.not_mem_erase hh
        simp [hne, hzero]
      rw [hrest, R.add_comm, R.zero_add]
      simp [G.mul_left_inv, R.mul_comm (a g) R.one, R.one_mul]
    left_distrib a b c := by
      funext g
      show ringListSum R (G.elems.map (fun h => R.mul (a h) (R.add (b (G.mul (G.inv h) g)) (c (G.mul (G.inv h) g))))) =
        R.add (ringListSum R (G.elems.map (fun h => R.mul (a h) (b (G.mul (G.inv h) g)))))
          (ringListSum R (G.elems.map (fun h => R.mul (a h) (c (G.mul (G.inv h) g)))))
      rw [← ringListSum_add]
      congr 1
      apply List.map_congr_left
      intro h _
      exact R.left_distrib _ _ _
    right_distrib a b c := by
      funext g
      show ringListSum R (G.elems.map (fun h => R.mul (R.add (a h) (b h)) (c (G.mul (G.inv h) g)))) =
        R.add (ringListSum R (G.elems.map (fun h => R.mul (a h) (c (G.mul (G.inv h) g)))))
          (ringListSum R (G.elems.map (fun h => R.mul (b h) (c (G.mul (G.inv h) g)))))
      rw [← ringListSum_add]
      congr 1
      apply List.map_congr_left
      intro h _
      rw [R.mul_comm, R.left_distrib, R.mul_comm (c _), R.mul_comm (c _)]
    smul_add r a b := funext (fun g => R.left_distrib r (a g) (b g))
    add_smul r s a := funext (fun g => by rw [R.mul_comm, R.left_distrib, R.mul_comm (a g), R.mul_comm (a g)])
    mul_smul r s a := funext (fun g => R.mul_assoc r s (a g))
    one_smul a := funext (fun g => R.one_mul (a g))
    smul_mul_assoc r a b := by
      funext g
      show ringListSum R (G.elems.map (fun h => R.mul (R.mul r (a h)) (b (G.mul (G.inv h) g)))) =
        R.mul r (ringListSum R (G.elems.map (fun h => R.mul (a h) (b (G.mul (G.inv h) g)))))
      rw [ringListSum_mul_left, List.map_map]
      congr 1
      apply List.map_congr_left
      intro h _
      exact R.mul_assoc r (a h) (b (G.mul (G.inv h) g))
    mul_smul_comm r a b := by
      funext g
      show ringListSum R (G.elems.map (fun h => R.mul (a h) (R.mul r (b (G.mul (G.inv h) g))))) =
        R.mul r (ringListSum R (G.elems.map (fun h => R.mul (a h) (b (G.mul (G.inv h) g)))))
      rw [ringListSum_mul_left, List.map_map]
      congr 1
      apply List.map_congr_left
      intro h _
      show R.mul (a h) (R.mul r (b (G.mul (G.inv h) g))) = R.mul r (R.mul (a h) (b (G.mul (G.inv h) g)))
      rw [← R.mul_assoc, R.mul_comm (a h) r, R.mul_assoc]
  }

/-- Canonical group basis element `g in R[G]`. -/
def groupBasis (R : CommRingData) (G : FinGroup) (g : G.Elem) : (groupAlg R G).Carrier :=
  fun h => @ite _ (h = g) (G.decEq h g) R.one R.zero

/-- Sum of all group elements `sum_{g in G} g in R[G]`. -/
def groupSumAll (R : CommRingData) (G : FinGroup) : (groupAlg R G).Carrier :=
  fun _ => R.one

/-- Elements of the 6-dimensional KLR / Brauer-tree quiver algebra
`F_3(0 <-> 1)/(aba, bab)` with ordered basis `(e_0, e_1, a, b, ab, ba)`. -/
structure QuiverElemF3 where
  c0 : Fin 3
  c1 : Fin 3
  ca : Fin 3
  cb : Fin 3
  cab : Fin 3
  cba : Fin 3

/-- Helper arithmetic in `Fin 3`. -/
def f3Add (x y : Fin 3) : Fin 3 := ⟨(x.val + y.val) % 3, by omega⟩
def f3Neg (x : Fin 3) : Fin 3 := ⟨(3 - x.val) % 3, by omega⟩
def f3Mul (x y : Fin 3) : Fin 3 := ⟨(x.val * y.val) % 3, by omega⟩

/-- Path multiplication in `F_3(0 <-> 1)/(aba, bab)` with `a : 0 -> 1`, `b : 1 -> 0`,
`e_0^2 = e_0`, `e_1^2 = e_1`, `a = e_1 a e_0`, `b = e_0 b e_1`, `aba = bab = 0`. -/
def quiverMul (x y : QuiverElemF3) : QuiverElemF3 where
  c0 := f3Mul x.c0 y.c0
  c1 := f3Mul x.c1 y.c1
  ca := f3Add (f3Mul x.c1 y.ca) (f3Mul x.ca y.c0)
  cb := f3Add (f3Mul x.c0 y.cb) (f3Mul x.cb y.c1)
  cab := f3Add (f3Add (f3Mul x.c1 y.cab) (f3Mul x.ca y.cb)) (f3Mul x.cab y.c1)
  cba := f3Add (f3Add (f3Mul x.c0 y.cba) (f3Mul x.cb y.ca)) (f3Mul x.cba y.c0)

/-- The 6-dimensional KLR / Brauer-tree quiver algebra `F_3(0 <-> 1)/(aba, bab)`. -/
def quiverAlgF3 : AlgData f3Ring :=
  let mod3_add_left (a b : Nat) : (a % 3 + b) % 3 = (a + b) % 3 := by omega
  let mod3_add_right (a b : Nat) : (a + b % 3) % 3 = (a + b) % 3 := by omega
  let mod3_mul_left (a b : Nat) : (a % 3 * b) % 3 = (a * b) % 3 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  let mod3_mul_right (a b : Nat) : (a * (b % 3)) % 3 = (a * b) % 3 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  {
    Carrier := QuiverElemF3
    zero := ⟨⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩⟩
    one := ⟨⟨1, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩⟩
    add x y := ⟨f3Add x.c0 y.c0, f3Add x.c1 y.c1, f3Add x.ca y.ca,
      f3Add x.cb y.cb, f3Add x.cab y.cab, f3Add x.cba y.cba⟩
    neg x := ⟨f3Neg x.c0, f3Neg x.c1, f3Neg x.ca, f3Neg x.cb, f3Neg x.cab, f3Neg x.cba⟩
    mul := quiverMul
    smul r x := ⟨f3Mul r x.c0, f3Mul r x.c1, f3Mul r x.ca,
      f3Mul r x.cb, f3Mul r x.cab, f3Mul r x.cba⟩
    add_assoc a b c := by
      cases a; cases b; cases c
      simp only [QuiverElemF3.mk.injEq, f3Add, Fin.mk.injEq, mod3_add_left, mod3_add_right]
      exact ⟨by ring_nf, by ring_nf, by ring_nf, by ring_nf, by ring_nf, by ring_nf⟩
    zero_add a := by
      cases a
      simp only [QuiverElemF3.mk.injEq, f3Add]
      exact ⟨f3Ring.zero_add _, f3Ring.zero_add _, f3Ring.zero_add _,
        f3Ring.zero_add _, f3Ring.zero_add _, f3Ring.zero_add _⟩
    add_comm a b := by
      cases a; cases b
      simp only [QuiverElemF3.mk.injEq, f3Add]
      exact ⟨f3Ring.add_comm _ _, f3Ring.add_comm _ _, f3Ring.add_comm _ _,
        f3Ring.add_comm _ _, f3Ring.add_comm _ _, f3Ring.add_comm _ _⟩
    add_left_neg a := by
      cases a
      simp only [QuiverElemF3.mk.injEq, f3Add, f3Neg]
      exact ⟨f3Ring.add_left_neg _, f3Ring.add_left_neg _, f3Ring.add_left_neg _,
        f3Ring.add_left_neg _, f3Ring.add_left_neg _, f3Ring.add_left_neg _⟩
    mul_assoc a b c := by
      cases a; cases b; cases c
      simp only [quiverMul, QuiverElemF3.mk.injEq, f3Add, f3Mul, Fin.mk.injEq,
        mod3_add_left, mod3_add_right, mod3_mul_left, mod3_mul_right]
      exact ⟨by ring_nf, by ring_nf, by ring_nf, by ring_nf, by ring_nf, by ring_nf⟩
    one_mul a := by
      cases a with | mk a0 a1 aa ab aab aba =>
      cases a0; cases a1; cases aa; cases ab; cases aab; cases aba
      simp only [quiverMul, QuiverElemF3.mk.injEq, f3Add, f3Mul, Fin.mk.injEq]
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    mul_one a := by
      cases a with | mk a0 a1 aa ab aab aba =>
      cases a0; cases a1; cases aa; cases ab; cases aab; cases aba
      simp only [quiverMul, QuiverElemF3.mk.injEq, f3Add, f3Mul, Fin.mk.injEq]
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    left_distrib a b c := by
      cases a; cases b; cases c
      simp only [quiverMul, QuiverElemF3.mk.injEq, f3Add, f3Mul, Fin.mk.injEq,
        mod3_add_left, mod3_add_right, mod3_mul_right]
      exact ⟨by ring_nf, by ring_nf, by ring_nf, by ring_nf, by ring_nf, by ring_nf⟩
    right_distrib a b c := by
      cases a; cases b; cases c
      simp only [quiverMul, QuiverElemF3.mk.injEq, f3Add, f3Mul, Fin.mk.injEq,
        mod3_add_left, mod3_add_right, mod3_mul_left]
      exact ⟨by ring_nf, by ring_nf, by ring_nf, by ring_nf, by ring_nf, by ring_nf⟩
    smul_add r a b := by
      cases a; cases b
      simp only [QuiverElemF3.mk.injEq, f3Add, f3Mul, Fin.mk.injEq,
        mod3_add_left, mod3_add_right, mod3_mul_right]
      exact ⟨by ring_nf, by ring_nf, by ring_nf, by ring_nf, by ring_nf, by ring_nf⟩
    add_smul r s a := by
      cases a
      simp only [QuiverElemF3.mk.injEq, f3Add, f3Mul, f3Ring, Fin.mk.injEq,
        mod3_add_left, mod3_add_right, mod3_mul_left]
      exact ⟨by ring_nf, by ring_nf, by ring_nf, by ring_nf, by ring_nf, by ring_nf⟩
    mul_smul r s a := by
      cases a
      simp only [QuiverElemF3.mk.injEq, f3Mul, f3Ring, Fin.mk.injEq,
        mod3_mul_left, mod3_mul_right]
      exact ⟨by ring_nf, by ring_nf, by ring_nf, by ring_nf, by ring_nf, by ring_nf⟩
    one_smul a := by
      cases a with | mk a0 a1 aa ab aab aba =>
      cases a0; cases a1; cases aa; cases ab; cases aab; cases aba
      simp only [QuiverElemF3.mk.injEq, f3Mul, f3Ring, Fin.mk.injEq]
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    smul_mul_assoc r a b := by
      cases a; cases b
      simp only [quiverMul, QuiverElemF3.mk.injEq, f3Add, f3Mul, Fin.mk.injEq,
        mod3_add_left, mod3_add_right, mod3_mul_left, mod3_mul_right]
      exact ⟨by ring_nf, by ring_nf, by ring_nf, by ring_nf, by ring_nf, by ring_nf⟩
    mul_smul_comm r a b := by
      cases a; cases b
      simp only [quiverMul, QuiverElemF3.mk.injEq, f3Add, f3Mul, Fin.mk.injEq,
        mod3_add_left, mod3_add_right, mod3_mul_right]
      exact ⟨by ring_nf, by ring_nf, by ring_nf, by ring_nf, by ring_nf, by ring_nf⟩
  }

/-- Degree-`d` homogeneity predicate for `quiverAlgF3`. -/
def quiverIsHomog (d : Int) (x : QuiverElemF3) : Prop :=
  match d with
  | 0 => x.ca = ⟨0, by omega⟩ ∧ x.cb = ⟨0, by omega⟩ ∧ x.cab = ⟨0, by omega⟩ ∧ x.cba = ⟨0, by omega⟩
  | 1 => x.c0 = ⟨0, by omega⟩ ∧ x.c1 = ⟨0, by omega⟩ ∧ x.cab = ⟨0, by omega⟩ ∧ x.cba = ⟨0, by omega⟩
  | 2 => x.c0 = ⟨0, by omega⟩ ∧ x.c1 = ⟨0, by omega⟩ ∧ x.ca = ⟨0, by omega⟩ ∧ x.cb = ⟨0, by omega⟩
  | _ => x = quiverAlgF3.zero

/-- Canonical path-length grading on `F_3(0 <-> 1)/(aba, bab)`:
deg 0 = span(e_0, e_1), deg 1 = span(a, b), deg 2 = span(ab, ba). -/
def quiverAlgF3Grading : ZGrading quiverAlgF3 where
  isHomog := quiverIsHomog
  zero_mem d := by
    match d with
    | 0 => exact ⟨rfl, rfl, rfl, rfl⟩
    | 1 => exact ⟨rfl, rfl, rfl, rfl⟩
    | 2 => exact ⟨rfl, rfl, rfl, rfl⟩
    | Int.ofNat (_ + 3) => rfl
    | Int.negSucc _ => rfl
  add_mem d x y hx hy := by
    match d with
    | 0 =>
      rcases hx with ⟨h1, h2, h3, h4⟩; rcases hy with ⟨g1, g2, g3, g4⟩
      exact ⟨by show f3Add x.ca y.ca = _; rw [h1, g1]; rfl,
        by show f3Add x.cb y.cb = _; rw [h2, g2]; rfl,
        by show f3Add x.cab y.cab = _; rw [h3, g3]; rfl,
        by show f3Add x.cba y.cba = _; rw [h4, g4]; rfl⟩
    | 1 =>
      rcases hx with ⟨h1, h2, h3, h4⟩; rcases hy with ⟨g1, g2, g3, g4⟩
      exact ⟨by show f3Add x.c0 y.c0 = _; rw [h1, g1]; rfl,
        by show f3Add x.c1 y.c1 = _; rw [h2, g2]; rfl,
        by show f3Add x.cab y.cab = _; rw [h3, g3]; rfl,
        by show f3Add x.cba y.cba = _; rw [h4, g4]; rfl⟩
    | 2 =>
      rcases hx with ⟨h1, h2, h3, h4⟩; rcases hy with ⟨g1, g2, g3, g4⟩
      exact ⟨by show f3Add x.c0 y.c0 = _; rw [h1, g1]; rfl,
        by show f3Add x.c1 y.c1 = _; rw [h2, g2]; rfl,
        by show f3Add x.ca y.ca = _; rw [h3, g3]; rfl,
        by show f3Add x.cb y.cb = _; rw [h4, g4]; rfl⟩
    | Int.ofNat (_ + 3) =>
      have hx0 : x = quiverAlgF3.zero := hx
      have hy0 : y = quiverAlgF3.zero := hy
      rw [hx0, hy0]; rfl
    | Int.negSucc _ =>
      have hx0 : x = quiverAlgF3.zero := hx
      have hy0 : y = quiverAlgF3.zero := hy
      rw [hx0, hy0]; rfl
  smul_mem d r x hx := by
    have hmul0 : ∀ t : Fin 3, f3Mul t ⟨0, by omega⟩ = ⟨0, by omega⟩ := by decide
    match d with
    | 0 =>
      rcases hx with ⟨h1, h2, h3, h4⟩
      exact ⟨by show f3Mul r x.ca = _; rw [h1]; exact hmul0 r,
        by show f3Mul r x.cb = _; rw [h2]; exact hmul0 r,
        by show f3Mul r x.cab = _; rw [h3]; exact hmul0 r,
        by show f3Mul r x.cba = _; rw [h4]; exact hmul0 r⟩
    | 1 =>
      rcases hx with ⟨h1, h2, h3, h4⟩
      exact ⟨by show f3Mul r x.c0 = _; rw [h1]; exact hmul0 r,
        by show f3Mul r x.c1 = _; rw [h2]; exact hmul0 r,
        by show f3Mul r x.cab = _; rw [h3]; exact hmul0 r,
        by show f3Mul r x.cba = _; rw [h4]; exact hmul0 r⟩
    | 2 =>
      rcases hx with ⟨h1, h2, h3, h4⟩
      exact ⟨by show f3Mul r x.c0 = _; rw [h1]; exact hmul0 r,
        by show f3Mul r x.c1 = _; rw [h2]; exact hmul0 r,
        by show f3Mul r x.ca = _; rw [h3]; exact hmul0 r,
        by show f3Mul r x.cb = _; rw [h4]; exact hmul0 r⟩
    | Int.ofNat (_ + 3) =>
      have hx0 : x = quiverAlgF3.zero := hx
      rw [hx0]
      show QuiverElemF3.mk (f3Mul r ⟨0, by omega⟩) (f3Mul r ⟨0, by omega⟩) (f3Mul r ⟨0, by omega⟩)
        (f3Mul r ⟨0, by omega⟩) (f3Mul r ⟨0, by omega⟩) (f3Mul r ⟨0, by omega⟩) = quiverAlgF3.zero
      rw [hmul0 r]; rfl
    | Int.negSucc _ =>
      have hx0 : x = quiverAlgF3.zero := hx
      rw [hx0]
      show QuiverElemF3.mk (f3Mul r ⟨0, by omega⟩) (f3Mul r ⟨0, by omega⟩) (f3Mul r ⟨0, by omega⟩)
        (f3Mul r ⟨0, by omega⟩) (f3Mul r ⟨0, by omega⟩) (f3Mul r ⟨0, by omega⟩) = quiverAlgF3.zero
      rw [hmul0 r]; rfl
  one_mem := ⟨rfl, rfl, rfl, rfl⟩
  mul_mem d e x y hx hy := by
    have hmul0L : ∀ y : QuiverElemF3, quiverMul quiverAlgF3.zero y = quiverAlgF3.zero := by
      intro y; cases y; simp [quiverMul, quiverAlgF3, f3Mul, f3Add]
    have hmul0R : ∀ x : QuiverElemF3, quiverMul x quiverAlgF3.zero = quiverAlgF3.zero := by
      intro x; cases x; simp [quiverMul, quiverAlgF3, f3Mul, f3Add]
    have hz_mem : ∀ k : Int, quiverIsHomog k quiverAlgF3.zero := by
      intro k; match k with
      | 0 => exact ⟨rfl, rfl, rfl, rfl⟩
      | 1 => exact ⟨rfl, rfl, rfl, rfl⟩
      | 2 => exact ⟨rfl, rfl, rfl, rfl⟩
      | Int.ofNat (_ + 3) => rfl
      | Int.negSucc _ => rfl
    match d, e with
    | 0, 0 =>
      rcases hx with ⟨h1, h2, h3, h4⟩; rcases hy with ⟨g1, g2, g3, g4⟩
      cases x; cases y; dsimp at h1 h2 h3 h4 g1 g2 g3 g4; subst h1; subst h2; subst h3; subst h4
      subst g1; subst g2; subst g3; subst g4
      exact ⟨by simp [quiverAlgF3, quiverMul, f3Mul, f3Add],
        by simp [quiverAlgF3, quiverMul, f3Mul, f3Add],
        by simp [quiverAlgF3, quiverMul, f3Mul, f3Add],
        by simp [quiverAlgF3, quiverMul, f3Mul, f3Add]⟩
    | 0, 1 =>
      rcases hx with ⟨h1, h2, h3, h4⟩; rcases hy with ⟨g1, g2, g3, g4⟩
      cases x; cases y; dsimp at h1 h2 h3 h4 g1 g2 g3 g4; subst h1; subst h2; subst h3; subst h4
      subst g1; subst g2; subst g3; subst g4
      exact ⟨by simp [quiverAlgF3, quiverMul, f3Mul, f3Add],
        by simp [quiverAlgF3, quiverMul, f3Mul, f3Add],
        by simp [quiverAlgF3, quiverMul, f3Mul, f3Add],
        by simp [quiverAlgF3, quiverMul, f3Mul, f3Add]⟩
    | 0, 2 =>
      rcases hx with ⟨h1, h2, h3, h4⟩; rcases hy with ⟨g1, g2, g3, g4⟩
      cases x; cases y; dsimp at h1 h2 h3 h4 g1 g2 g3 g4; subst h1; subst h2; subst h3; subst h4
      subst g1; subst g2; subst g3; subst g4
      exact ⟨by simp [quiverAlgF3, quiverMul, f3Mul, f3Add],
        by simp [quiverAlgF3, quiverMul, f3Mul, f3Add],
        by simp [quiverAlgF3, quiverMul, f3Mul, f3Add],
        by simp [quiverAlgF3, quiverMul, f3Mul, f3Add]⟩
    | 1, 0 =>
      rcases hx with ⟨h1, h2, h3, h4⟩; rcases hy with ⟨g1, g2, g3, g4⟩
      cases x; cases y; dsimp at h1 h2 h3 h4 g1 g2 g3 g4; subst h1; subst h2; subst h3; subst h4
      subst g1; subst g2; subst g3; subst g4
      exact ⟨by simp [quiverAlgF3, quiverMul, f3Mul, f3Add],
        by simp [quiverAlgF3, quiverMul, f3Mul, f3Add],
        by simp [quiverAlgF3, quiverMul, f3Mul, f3Add],
        by simp [quiverAlgF3, quiverMul, f3Mul, f3Add]⟩
    | 1, 1 =>
      rcases hx with ⟨h1, h2, h3, h4⟩; rcases hy with ⟨g1, g2, g3, g4⟩
      cases x; cases y; dsimp at h1 h2 h3 h4 g1 g2 g3 g4; subst h1; subst h2; subst h3; subst h4
      subst g1; subst g2; subst g3; subst g4
      exact ⟨by simp [quiverAlgF3, quiverMul, f3Mul, f3Add],
        by simp [quiverAlgF3, quiverMul, f3Mul, f3Add],
        by simp [quiverAlgF3, quiverMul, f3Mul, f3Add],
        by simp [quiverAlgF3, quiverMul, f3Mul, f3Add]⟩
    | 1, 2 =>
      rcases hx with ⟨h1, h2, h3, h4⟩; rcases hy with ⟨g1, g2, g3, g4⟩
      cases x; cases y; dsimp at h1 h2 h3 h4 g1 g2 g3 g4; subst h1; subst h2; subst h3; subst h4
      subst g1; subst g2; subst g3; subst g4
      simp [quiverAlgF3, quiverMul, f3Mul, f3Add]; rfl
    | 2, 0 =>
      rcases hx with ⟨h1, h2, h3, h4⟩; rcases hy with ⟨g1, g2, g3, g4⟩
      cases x; cases y; dsimp at h1 h2 h3 h4 g1 g2 g3 g4; subst h1; subst h2; subst h3; subst h4
      subst g1; subst g2; subst g3; subst g4
      exact ⟨by simp [quiverAlgF3, quiverMul, f3Mul, f3Add],
        by simp [quiverAlgF3, quiverMul, f3Mul, f3Add],
        by simp [quiverAlgF3, quiverMul, f3Mul, f3Add],
        by simp [quiverAlgF3, quiverMul, f3Mul, f3Add]⟩
    | 2, 1 =>
      rcases hx with ⟨h1, h2, h3, h4⟩; rcases hy with ⟨g1, g2, g3, g4⟩
      cases x; cases y; dsimp at h1 h2 h3 h4 g1 g2 g3 g4; subst h1; subst h2; subst h3; subst h4
      subst g1; subst g2; subst g3; subst g4
      simp [quiverAlgF3, quiverMul, f3Mul, f3Add]; rfl
    | 2, 2 =>
      rcases hx with ⟨h1, h2, h3, h4⟩; rcases hy with ⟨g1, g2, g3, g4⟩
      cases x; cases y; dsimp at h1 h2 h3 h4 g1 g2 g3 g4; subst h1; subst h2; subst h3; subst h4
      subst g1; subst g2; subst g3; subst g4
      simp [quiverAlgF3, quiverMul, f3Mul, f3Add]; rfl
    | Int.ofNat (_ + 3), _ =>
      have hx0 : x = quiverAlgF3.zero := hx
      rw [hx0, show quiverAlgF3.mul quiverAlgF3.zero y = quiverAlgF3.zero from hmul0L y]
      exact hz_mem _
    | Int.negSucc _, _ =>
      have hx0 : x = quiverAlgF3.zero := hx
      rw [hx0, show quiverAlgF3.mul quiverAlgF3.zero y = quiverAlgF3.zero from hmul0L y]
      exact hz_mem _
    | 0, Int.ofNat (_ + 3) =>
      have hy0 : y = quiverAlgF3.zero := hy
      rw [hy0, show quiverAlgF3.mul x quiverAlgF3.zero = quiverAlgF3.zero from hmul0R x]
      exact hz_mem _
    | 1, Int.ofNat (_ + 3) =>
      have hy0 : y = quiverAlgF3.zero := hy
      rw [hy0, show quiverAlgF3.mul x quiverAlgF3.zero = quiverAlgF3.zero from hmul0R x]
      exact hz_mem _
    | 2, Int.ofNat (_ + 3) =>
      have hy0 : y = quiverAlgF3.zero := hy
      rw [hy0, show quiverAlgF3.mul x quiverAlgF3.zero = quiverAlgF3.zero from hmul0R x]
      exact hz_mem _
    | 0, Int.negSucc _ =>
      have hy0 : y = quiverAlgF3.zero := hy
      rw [hy0, show quiverAlgF3.mul x quiverAlgF3.zero = quiverAlgF3.zero from hmul0R x]
      exact hz_mem _
    | 1, Int.negSucc _ =>
      have hy0 : y = quiverAlgF3.zero := hy
      rw [hy0, show quiverAlgF3.mul x quiverAlgF3.zero = quiverAlgF3.zero from hmul0R x]
      exact hz_mem _
    | 2, Int.negSucc _ =>
      have hy0 : y = quiverAlgF3.zero := hy
      rw [hy0, show quiverAlgF3.mul x quiverAlgF3.zero = quiverAlgF3.zero from hmul0R x]
      exact hz_mem _
  decomp x d :=
    match d with
    | 0 => ⟨x.c0, x.c1, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩⟩
    | 1 => ⟨⟨0, by omega⟩, ⟨0, by omega⟩, x.ca, x.cb, ⟨0, by omega⟩, ⟨0, by omega⟩⟩
    | 2 => ⟨⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, x.cab, x.cba⟩
    | _ => quiverAlgF3.zero
  support _ := [0, 1, 2]
  decomp_mem x d := by
    match d with
    | 0 => exact ⟨rfl, rfl, rfl, rfl⟩
    | 1 => exact ⟨rfl, rfl, rfl, rfl⟩
    | 2 => exact ⟨rfl, rfl, rfl, rfl⟩
    | Int.ofNat (_ + 3) => rfl
    | Int.negSucc _ => rfl
  decomp_sum x := by
    cases x with | mk x0 x1 xa xb xab xba =>
    simp only [List.map, algListSum, quiverAlgF3, f3Add, QuiverElemF3.mk.injEq]
    cases x0; cases x1; cases xa; cases xb; cases xab; cases xba
    simp only [Fin.mk.injEq]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  decomp_homog_eq d x hx := by
    match d with
    | 0 =>
      rcases hx with ⟨h1, h2, h3, h4⟩; cases x; dsimp at h1 h2 h3 h4
      subst h1; subst h2; subst h3; subst h4; rfl
    | 1 =>
      rcases hx with ⟨h1, h2, h3, h4⟩; cases x; dsimp at h1 h2 h3 h4
      subst h1; subst h2; subst h3; subst h4; rfl
    | 2 =>
      rcases hx with ⟨h1, h2, h3, h4⟩; cases x; dsimp at h1 h2 h3 h4
      subst h1; subst h2; subst h3; subst h4; rfl
    | Int.ofNat (_ + 3) => exact hx.symm
    | Int.negSucc _ => exact hx.symm
  decomp_homog_ne d e x hx hed := by
    match d, e with
    | 0, 0 => exact False.elim (hed rfl)
    | 1, 1 => exact False.elim (hed rfl)
    | 2, 2 => exact False.elim (hed rfl)
    | 0, 1 => rcases hx with ⟨h1, h2, _, _⟩; cases x; dsimp at h1 h2; subst h1; subst h2; rfl
    | 0, 2 => rcases hx with ⟨_, _, h3, h4⟩; cases x; dsimp at h3 h4; subst h3; subst h4; rfl
    | 1, 0 => rcases hx with ⟨h1, h2, _, _⟩; cases x; dsimp at h1 h2; subst h1; subst h2; rfl
    | 1, 2 => rcases hx with ⟨_, _, h3, h4⟩; cases x; dsimp at h3 h4; subst h3; subst h4; rfl
    | 2, 0 => rcases hx with ⟨h1, h2, _, _⟩; cases x; dsimp at h1 h2; subst h1; subst h2; rfl
    | 2, 1 => rcases hx with ⟨_, _, h3, h4⟩; cases x; dsimp at h3 h4; subst h3; subst h4; rfl
    | 0, Int.ofNat (_ + 3) => rfl
    | 1, Int.ofNat (_ + 3) => rfl
    | 2, Int.ofNat (_ + 3) => rfl
    | 0, Int.negSucc _ => rfl
    | 1, Int.negSucc _ => rfl
    | 2, Int.negSucc _ => rfl
    | Int.ofNat (_ + 3), 0 => rw [hx]; rfl
    | Int.ofNat (_ + 3), 1 => rw [hx]; rfl
    | Int.ofNat (_ + 3), 2 => rw [hx]; rfl
    | Int.ofNat (_ + 3), Int.ofNat (_ + 3) => rfl
    | Int.ofNat (_ + 3), Int.negSucc _ => rfl
    | Int.negSucc _, 0 => rw [hx]; rfl
    | Int.negSucc _, 1 => rw [hx]; rfl
    | Int.negSucc _, 2 => rw [hx]; rfl
    | Int.negSucc _, Int.ofNat (_ + 3) => rfl
    | Int.negSucc _, Int.negSucc _ => rfl

/--
Main theorem for MathOverflow 390888 (Hidden grading on kS_n):
1. F_2[S_2] admits an explicit nontrivial Z-grading with 1 in degree 0, 1 + (12) in
   degree 2, and (12) not homogeneous.
2. F_2[S_3] admits an explicit nontrivial Z-grading with central idempotent
   1 + (123) + (132) in degree 0, the all-permutations sum in degree 2, and (12) not
   homogeneous.
3. F_3[S_3] admits an explicit nontrivial non-commutative Brundan-Kleshchev / KLR
   Z-grading isomorphic as a graded F_3-algebra to F_3(0 <-> 1)/(aba, bab), with
   (12) homogeneous of degree 0, a nonzero homogeneous element of degree 1, the
   all-permutations sum homogeneous of degree 2, and (23) not homogeneous.
4. Contrast with the semisimple (Maschke) case: F_3[S_2] admits NO nontrivial Z-grading.
-/
theorem main :
    (∃ G : ZGrading (groupAlg f2Ring sym2Group),
      IsNontrivialGrading G ∧
      G.isHomog 0 (groupBasis f2Ring sym2Group sym2Id) ∧
      G.isHomog 2 ((groupAlg f2Ring sym2Group).add
        (groupBasis f2Ring sym2Group sym2Id) (groupBasis f2Ring sym2Group sym2Swap)) ∧
      ¬ IsHomogeneous G (groupBasis f2Ring sym2Group sym2Swap)) ∧
    (∃ G : ZGrading (groupAlg f2Ring sym3Group),
      IsNontrivialGrading G ∧
      G.isHomog 0 ((groupAlg f2Ring sym3Group).add
        (groupBasis f2Ring sym3Group sym3Id)
        ((groupAlg f2Ring sym3Group).add
          (groupBasis f2Ring sym3Group sym3C) (groupBasis f2Ring sym3Group sym3C2))) ∧
      G.isHomog 2 (groupSumAll f2Ring sym3Group) ∧
      groupSumAll f2Ring sym3Group ≠ (groupAlg f2Ring sym3Group).zero ∧
      ¬ IsHomogeneous G (groupBasis f2Ring sym3Group sym3S1)) ∧
    (∃ G : ZGrading (groupAlg f3Ring sym3Group),
      IsNontrivialGrading G ∧
      Nonempty (GradedAlgIso (groupAlg f3Ring sym3Group) G quiverAlgF3 quiverAlgF3Grading) ∧
      G.isHomog 0 (groupBasis f3Ring sym3Group sym3S1) ∧
      (∃ x : (groupAlg f3Ring sym3Group).Carrier,
        G.isHomog 1 x ∧ x ≠ (groupAlg f3Ring sym3Group).zero) ∧
      G.isHomog 2 (groupSumAll f3Ring sym3Group) ∧
      ¬ IsHomogeneous G (groupBasis f3Ring sym3Group sym3S2)) ∧
    (∀ G : ZGrading (groupAlg f3Ring sym2Group), ¬ IsNontrivialGrading G) := by
  sorry

end OMA.S_mo_390888
