import Mathlib.Logic.Function.Basic

namespace OMA.S_mo_312392

/-!
# Modular Representation Theory of `GL(n, 2)` and `GL(n, 2^f)` in Characteristic 2

Formalizes the core theorems answering MathOverflow 312392:
1. Group structure of `GL_n(F_2)` (`det = 1`, Sylow 2-subgroup `U_n` of upper unitriangular
   matrices, transvections, and simple reflections) for all `n >= 1`.
2. Fundamental exterior-power representations `Lambda^k(K^n)` (`0 <= k <= n`) of `GL_n(F_2)`
   over an arbitrary field `K` of characteristic 2 (covering `F_2`, `F_{2^f}`, and `F_2-bar`):
   well-definedness via Cauchy-Binet over `F_2`, absolute irreducibility, 1-dimensional
   `U_n`-fixed highest-weight line with parabolic stabilizer determined by `k`, and pairwise
   non-isomorphism for `0 <= k < n`.
3. Complete classification of all simple `GL_2(F_2)`-modules over any characteristic-2 field
   `K` (`L(0)` of dim 1 and `L(1)` of dim 2), and the complete family of `2^(3-1) = 4`
   pairwise non-isomorphic simple `GL_3(F_2)`-modules over any characteristic-2 field `K`:
   `L(0,0)` (dim 1), `L(1,0)` (dim 3), `L(0,1)` (dim 3), and the 8-dimensional Steinberg
   representation `St_3 = sl_3(K) = L(1,1)`, realizing all 4 restricted weights.
4. Frobenius-twisted natural representations `V^(r)` of `GL_n(K)` over an arbitrary
   characteristic-2 field `K` (`n >= 2`): irreducibility, pairwise non-isomorphism whenever
   `Fr^{r_1} != Fr^{r_2}` on `K`, triviality of Frobenius on `F_2`, and explicit separation
   of `V^(0)` and `V^(1)` over `F_4`.
-/

/-- A field of characteristic 2 (`x + x = 0`). -/
structure Char2Field where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  mul : carrier → carrier → carrier
  inv : carrier → carrier
  zero_ne_one : zero ≠ one
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_self : ∀ x, add x x = zero
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  mul_comm : ∀ x y, mul x y = mul y x
  one_mul : ∀ x, mul one x = x
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  mul_inv_cancel : ∀ {x}, x ≠ zero → mul x (inv x) = one

/-- Embedding of `F_2` (`Bool`) into any characteristic-2 field `K`. -/
def boolToK (K : Char2Field) (b : Bool) : K.carrier :=
  if b then K.one else K.zero

/-- Sum over a list in `K`. -/
def fieldSum (K : Char2Field) {α : Type} : List α → (α → K.carrier) → K.carrier
  | [], _ => K.zero
  | a :: t, f => K.add (f a) (fieldSum K t f)

/-- XOR sum over a list of Booleans (addition in `F_2`). -/
def boolSum {α : Type} : List α → (α → Bool) → Bool
  | [], _ => false
  | a :: t, f => xor (f a) (boolSum t f)

/-- AND product over a list of Booleans (multiplication in `F_2`). -/
def boolProd {α : Type} : List α → (α → Bool) → Bool
  | [], _ => true
  | a :: t, f => (f a) && (boolProd t f)

/-- `n x n` matrices over `F_2`. -/
abbrev Mat2 (n : Nat) := Fin n → Fin n → Bool

/-- Matrix multiplication over `F_2`. -/
def mat2Mul {n : Nat} (A B : Mat2 n) : Mat2 n :=
  fun i j => boolSum (List.finRange n) (fun k => A i k && B k j)

/-- Identity matrix over `F_2`. -/
def mat2One (n : Nat) : Mat2 n :=
  fun i j => decide (i = j)

/-- The general linear group `GL_n(F_2)`. -/
structure GL2 (n : Nat) where
  mat : Mat2 n
  inv : Mat2 n
  mul_inv : mat2Mul mat inv = mat2One n
  inv_mul : mat2Mul inv mat = mat2One n

/-- Multiplication in `GL_n(F_2)`. -/
def gl2Mul {n : Nat} (A B : GL2 n) : GL2 n :=
  { mat := mat2Mul A.mat B.mat
    inv := mat2Mul B.inv A.inv
    mul_inv := by
      have h1 : ∀ (X Y Z : Mat2 n), mat2Mul (mat2Mul X Y) Z = mat2Mul X (mat2Mul Y Z) := by
        intro X Y Z; funext i j
        have hxor_assoc : ∀ a b c : Bool, xor (xor a b) c = xor a (xor b c) := by decide
        have hxor_comm : ∀ a b : Bool, xor a b = xor b a := by decide
        have hand_xor : ∀ a b c : Bool, (a && xor b c) = xor (a && b) (a && c) := by decide
        have hxor_and : ∀ a b c : Bool, (xor a b && c) = xor (a && c) (b && c) := by decide
        have hsum_and_r : ∀ (l : List (Fin n)) (f : Fin n → Bool) (c : Bool),
            (boolSum l f && c) = boolSum l (fun x => f x && c) := fun l f c => by
          induction l with
          | nil => rfl
          | cons a t ih => dsimp only [boolSum]; rw [hxor_and, ih]
        have hsum_and_l : ∀ (l : List (Fin n)) (c : Bool) (f : Fin n → Bool),
            (c && boolSum l f) = boolSum l (fun x => c && f x) := fun l c f => by
          induction l with
          | nil => simp [boolSum]
          | cons a t ih => dsimp only [boolSum]; rw [hand_xor, ih]
        have hsum_add : ∀ (l : List (Fin n)) (f g : Fin n → Bool),
            boolSum l (fun x => xor (f x) (g x)) = xor (boolSum l f) (boolSum l g) := fun l f g => by
          induction l with
          | nil => rfl
          | cons a t ih =>
            dsimp only [boolSum]; rw [ih, hxor_assoc, hxor_assoc]
            congr 1; rw [← hxor_assoc (g a), hxor_comm (g a), hxor_assoc]
        have hswap : ∀ (l₁ l₂ : List (Fin n)) (f : Fin n → Fin n → Bool),
            boolSum l₁ (fun a => boolSum l₂ (fun b => f a b)) =
            boolSum l₂ (fun b => boolSum l₁ (fun a => f a b)) := fun l₁ l₂ f => by
          induction l₁ with
          | nil =>
            dsimp only [boolSum]
            induction l₂ with
            | nil => rfl
            | cons _ t ih2 => dsimp only [boolSum]; rw [← ih2]; rfl
          | cons a t ih =>
            dsimp only [boolSum]; rw [ih, ← hsum_add]
        have hc : ∀ (l : List (Fin n)) (f g : Fin n → Bool), (∀ x, f x = g x) → boolSum l f = boolSum l g :=
          fun l f g h => by induction l with | nil => rfl | cons a t ih => dsimp only [boolSum]; rw [h a, ih]
        dsimp only [mat2Mul]
        have hL : boolSum (List.finRange n) (fun k => boolSum (List.finRange n) (fun r => X i r && Y r k) && Z k j) =
            boolSum (List.finRange n) (fun k => boolSum (List.finRange n) (fun r => (X i r && Y r k) && Z k j)) :=
          hc _ _ _ (fun k => hsum_and_r _ _ _)
        have hR : boolSum (List.finRange n) (fun r => X i r && boolSum (List.finRange n) (fun k => Y r k && Z k j)) =
            boolSum (List.finRange n) (fun r => boolSum (List.finRange n) (fun k => X i r && (Y r k && Z k j))) :=
          hc _ _ _ (fun r => hsum_and_l _ _ _)
        rw [hL, hR, hswap]
        exact hc _ _ _ (fun r => hc _ _ _ (fun k => Bool.and_assoc _ _ _))
      have hsingle : ∀ (l : List (Fin n)) (f : Fin n → Bool) (t₀ : Fin n), l.Nodup → t₀ ∈ l →
          (∀ x, x ≠ t₀ → f x = false) → boolSum l f = f t₀ := fun l f t₀ hnd hmem hz => by
        have hzero : ∀ s : List (Fin n), (∀ x ∈ s, f x = false) → boolSum s f = false := fun s hs => by
          induction s with
          | nil => rfl
          | cons b r ihr =>
            dsimp only [boolSum]
            rw [hs b List.mem_cons_self, ihr (fun x hx => hs x (List.mem_cons_of_mem _ hx))]; rfl
        induction l with
        | nil => cases hmem
        | cons a t ih =>
          dsimp only [boolSum]
          rw [List.nodup_cons] at hnd
          by_cases hat : a = t₀
          · subst hat
            rw [hzero t (fun x hx => hz x (fun h => hnd.1 (h ▸ hx)))]
            exact Bool.xor_false _
          · rw [hz a hat, Bool.false_xor]
            rcases List.mem_cons.mp hmem with rfl | ht
            · exact absurd rfl hat
            · exact ih hnd.2 ht
      have h3 : mat2Mul (mat2One n) A.inv = A.inv := by
        funext i j; dsimp only [mat2Mul, mat2One]
        rw [hsingle _ _ i (List.nodup_finRange n) (List.mem_finRange i) (fun x hx => by
          rw [decide_eq_false (Ne.symm hx), Bool.false_and])]
        rw [decide_eq_true rfl, Bool.true_and]
      rw [h1 A.mat B.mat (mat2Mul B.inv A.inv), ← h1 B.mat B.inv A.inv, B.mul_inv, h3, A.mul_inv]
    inv_mul := by
      have h1 : ∀ (X Y Z : Mat2 n), mat2Mul (mat2Mul X Y) Z = mat2Mul X (mat2Mul Y Z) := by
        intro X Y Z; funext i j
        have hxor_assoc : ∀ a b c : Bool, xor (xor a b) c = xor a (xor b c) := by decide
        have hxor_comm : ∀ a b : Bool, xor a b = xor b a := by decide
        have hand_xor : ∀ a b c : Bool, (a && xor b c) = xor (a && b) (a && c) := by decide
        have hxor_and : ∀ a b c : Bool, (xor a b && c) = xor (a && c) (b && c) := by decide
        have hsum_and_r : ∀ (l : List (Fin n)) (f : Fin n → Bool) (c : Bool),
            (boolSum l f && c) = boolSum l (fun x => f x && c) := fun l f c => by
          induction l with
          | nil => rfl
          | cons a t ih => dsimp only [boolSum]; rw [hxor_and, ih]
        have hsum_and_l : ∀ (l : List (Fin n)) (c : Bool) (f : Fin n → Bool),
            (c && boolSum l f) = boolSum l (fun x => c && f x) := fun l c f => by
          induction l with
          | nil => simp [boolSum]
          | cons a t ih => dsimp only [boolSum]; rw [hand_xor, ih]
        have hsum_add : ∀ (l : List (Fin n)) (f g : Fin n → Bool),
            boolSum l (fun x => xor (f x) (g x)) = xor (boolSum l f) (boolSum l g) := fun l f g => by
          induction l with
          | nil => rfl
          | cons a t ih =>
            dsimp only [boolSum]; rw [ih, hxor_assoc, hxor_assoc]
            congr 1; rw [← hxor_assoc (g a), hxor_comm (g a), hxor_assoc]
        have hswap : ∀ (l₁ l₂ : List (Fin n)) (f : Fin n → Fin n → Bool),
            boolSum l₁ (fun a => boolSum l₂ (fun b => f a b)) =
            boolSum l₂ (fun b => boolSum l₁ (fun a => f a b)) := fun l₁ l₂ f => by
          induction l₁ with
          | nil =>
            dsimp only [boolSum]
            induction l₂ with
            | nil => rfl
            | cons _ t ih2 => dsimp only [boolSum]; rw [← ih2]; rfl
          | cons a t ih =>
            dsimp only [boolSum]; rw [ih, ← hsum_add]
        have hc : ∀ (l : List (Fin n)) (f g : Fin n → Bool), (∀ x, f x = g x) → boolSum l f = boolSum l g :=
          fun l f g h => by induction l with | nil => rfl | cons a t ih => dsimp only [boolSum]; rw [h a, ih]
        dsimp only [mat2Mul]
        have hL : boolSum (List.finRange n) (fun k => boolSum (List.finRange n) (fun r => X i r && Y r k) && Z k j) =
            boolSum (List.finRange n) (fun k => boolSum (List.finRange n) (fun r => (X i r && Y r k) && Z k j)) :=
          hc _ _ _ (fun k => hsum_and_r _ _ _)
        have hR : boolSum (List.finRange n) (fun r => X i r && boolSum (List.finRange n) (fun k => Y r k && Z k j)) =
            boolSum (List.finRange n) (fun r => boolSum (List.finRange n) (fun k => X i r && (Y r k && Z k j))) :=
          hc _ _ _ (fun r => hsum_and_l _ _ _)
        rw [hL, hR, hswap]
        exact hc _ _ _ (fun r => hc _ _ _ (fun k => Bool.and_assoc _ _ _))
      have hsingle : ∀ (l : List (Fin n)) (f : Fin n → Bool) (t₀ : Fin n), l.Nodup → t₀ ∈ l →
          (∀ x, x ≠ t₀ → f x = false) → boolSum l f = f t₀ := fun l f t₀ hnd hmem hz => by
        have hzero : ∀ s : List (Fin n), (∀ x ∈ s, f x = false) → boolSum s f = false := fun s hs => by
          induction s with
          | nil => rfl
          | cons b r ihr =>
            dsimp only [boolSum]
            rw [hs b List.mem_cons_self, ihr (fun x hx => hs x (List.mem_cons_of_mem _ hx))]; rfl
        induction l with
        | nil => cases hmem
        | cons a t ih =>
          dsimp only [boolSum]
          rw [List.nodup_cons] at hnd
          by_cases hat : a = t₀
          · subst hat
            rw [hzero t (fun x hx => hz x (fun h => hnd.1 (h ▸ hx)))]
            exact Bool.xor_false _
          · rw [hz a hat, Bool.false_xor]
            rcases List.mem_cons.mp hmem with rfl | ht
            · exact absurd rfl hat
            · exact ih hnd.2 ht
      have h3 : mat2Mul (mat2One n) B.mat = B.mat := by
        funext i j; dsimp only [mat2Mul, mat2One]
        rw [hsingle _ _ i (List.nodup_finRange n) (List.mem_finRange i) (fun x hx => by
          rw [decide_eq_false (Ne.symm hx), Bool.false_and])]
        rw [decide_eq_true rfl, Bool.true_and]
      rw [h1 B.inv A.inv (mat2Mul A.mat B.mat), ← h1 A.inv A.mat B.mat, A.inv_mul, h3, B.inv_mul] }

/-- Identity element of `GL_n(F_2)`. -/
def gl2One (n : Nat) : GL2 n :=
  { mat := mat2One n
    inv := mat2One n
    mul_inv := by
      funext i j; dsimp only [mat2Mul, mat2One]
      have hsingle : ∀ (l : List (Fin n)) (f : Fin n → Bool) (t₀ : Fin n), l.Nodup → t₀ ∈ l →
          (∀ x, x ≠ t₀ → f x = false) → boolSum l f = f t₀ := fun l f t₀ hnd hmem hz => by
        have hzero : ∀ s : List (Fin n), (∀ x ∈ s, f x = false) → boolSum s f = false := fun s hs => by
          induction s with
          | nil => rfl
          | cons b r ihr =>
            dsimp only [boolSum]
            rw [hs b List.mem_cons_self, ihr (fun x hx => hs x (List.mem_cons_of_mem _ hx))]; rfl
        induction l with
        | nil => cases hmem
        | cons a t ih =>
          dsimp only [boolSum]
          rw [List.nodup_cons] at hnd
          by_cases hat : a = t₀
          · subst hat
            rw [hzero t (fun x hx => hz x (fun h => hnd.1 (h ▸ hx)))]
            exact Bool.xor_false _
          · rw [hz a hat, Bool.false_xor]
            rcases List.mem_cons.mp hmem with rfl | ht
            · exact absurd rfl hat
            · exact ih hnd.2 ht
      rw [hsingle _ _ i (List.nodup_finRange n) (List.mem_finRange i) (fun x hx => by
        rw [decide_eq_false (Ne.symm hx), Bool.false_and])]
      rw [decide_eq_true rfl, Bool.true_and]
    inv_mul := by
      funext i j; dsimp only [mat2Mul, mat2One]
      have hsingle : ∀ (l : List (Fin n)) (f : Fin n → Bool) (t₀ : Fin n), l.Nodup → t₀ ∈ l →
          (∀ x, x ≠ t₀ → f x = false) → boolSum l f = f t₀ := fun l f t₀ hnd hmem hz => by
        have hzero : ∀ s : List (Fin n), (∀ x ∈ s, f x = false) → boolSum s f = false := fun s hs => by
          induction s with
          | nil => rfl
          | cons b r ihr =>
            dsimp only [boolSum]
            rw [hs b List.mem_cons_self, ihr (fun x hx => hs x (List.mem_cons_of_mem _ hx))]; rfl
        induction l with
        | nil => cases hmem
        | cons a t ih =>
          dsimp only [boolSum]
          rw [List.nodup_cons] at hnd
          by_cases hat : a = t₀
          · subst hat
            rw [hzero t (fun x hx => hz x (fun h => hnd.1 (h ▸ hx)))]
            exact Bool.xor_false _
          · rw [hz a hat, Bool.false_xor]
            rcases List.mem_cons.mp hmem with rfl | ht
            · exact absurd rfl hat
            · exact ih hnd.2 ht
      rw [hsingle _ _ i (List.nodup_finRange n) (List.mem_finRange i) (fun x hx => by
        rw [decide_eq_false (Ne.symm hx), Bool.false_and])]
      rw [decide_eq_true rfl, Bool.true_and] }

/-- Inverse in `GL_n(F_2)`. -/
def gl2Inv {n : Nat} (A : GL2 n) : GL2 n :=
  { mat := A.inv, inv := A.mat, mul_inv := A.inv_mul, inv_mul := A.mul_inv }

/-- Upper unitriangular matrices `U_n <= GL_n(F_2)` (Sylow 2-subgroup). -/
def IsUpperUnitriangular {n : Nat} (A : GL2 n) : Prop :=
  (∀ i : Fin n, A.mat i i = true) ∧ (∀ i j : Fin n, j.val < i.val → A.mat i j = false)

/-- Elementary transvection matrix `E_{ij} = I + e_{ij}` (`i != j`) over `F_2`. -/
def mat2Transv {n : Nat} (i j : Fin n) : Mat2 n :=
  fun r c => xor (decide (r = c)) (decide (r = i ∧ c = j))

/-- Transposition (swap) matrix `P_{ij}` over `F_2`. -/
def mat2Swap {n : Nat} (i j : Fin n) : Mat2 n :=
  fun r c =>
    if r = i then decide (c = j)
    else if r = j then decide (c = i)
    else decide (r = c)

/-- All permutations of a list, generated inductively by inserting each element at every index. -/
def insertAt {α : Type} (x : α) : List α → List (List α)
  | [] => [[x]]
  | a :: t => (x :: a :: t) :: (insertAt x t).map (fun l => a :: l)

/-- All permutations of a list. -/
def listPerms {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: t => (listPerms t).flatMap (insertAt a)

/-- Determinant of a `k x k` matrix over `F_2` (equal to the permanent in char 2). -/
def detBool {k : Nat} (M : Mat2 k) : Bool :=
  boolSum (listPerms (List.finRange k)) (fun p =>
    boolProd (List.finRange k) (fun r =>
      match p[r.val]? with
      | some c => M r c
      | none => false))

/-- Strictly increasing `k`-tuples in `Fin n`, indexing the basis of `Lambda^k(K^n)`. -/
structure KSub (n k : Nat) where
  fn : Fin k → Fin n
  strict : ∀ a b : Fin k, a.val < b.val → (fn a).val < (fn b).val

/-- All strictly increasing lists of length `k` from a sorted list `l`. -/
def kSubLists {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, a :: t => (kSubLists k t).map (fun s => a :: s) ++ kSubLists (k + 1) t

/-- Convert a strictly increasing `List (Fin n)` of length `k` to `KSub n k`, if valid. -/
def listToKSub (n k : Nat) (l : List (Fin n)) : Option (KSub n k) :=
  if hlen : l.length = k then
    if hstr : ∀ a b : Fin k, a.val < b.val →
        (l[a.val]'(by omega)).val < (l[b.val]'(by omega)).val then
      some ⟨fun a => l[a.val]'(by omega), hstr⟩
    else none
  else none

/-- Enumeration of all `KSub n k`. -/
def allKSubs (n k : Nat) : List (KSub n k) :=
  (kSubLists k (List.finRange n)).filterMap (listToKSub n k)

/-- The initial `k`-subset `{0, 1, ..., k-1}` of `Fin n` (`k <= n`), highest-weight basis vector. -/
def initSub (n k : Nat) (hk : k ≤ n) : KSub n k :=
  ⟨fun a => ⟨a.val, Nat.lt_of_lt_of_le a.isLt hk⟩, fun _ _ h => h⟩

/-- Computable test for whether `S : KSub n k` is the initial `k`-subset `{0, ..., k-1}`. -/
def isInitSub {n k : Nat} (S : KSub n k) : Bool :=
  (List.finRange k).all (fun a => decide ((S.fn a).val = a.val))

/-- A `K`-linear representation (`K[GL_n(F_2)]`-module) on carrier `V` over a char-2 field `K`. -/
structure GL2Mod (K : Char2Field) (n : Nat) (V : Type) where
  zero : V
  add : V → V → V
  smul : K.carrier → V → V
  act : GL2 n → V → V
  add_assoc : ∀ u v w, add (add u v) w = add u (add v w)
  add_comm : ∀ u v, add u v = add v u
  zero_add : ∀ u, add zero u = u
  add_self : ∀ u, add u u = zero
  smul_add : ∀ c u v, smul c (add u v) = add (smul c u) (smul c v)
  add_smul : ∀ c d u, smul (K.add c d) u = add (smul c u) (smul d u)
  mul_smul : ∀ c d u, smul (K.mul c d) u = smul c (smul d u)
  one_smul : ∀ u, smul K.one u = u
  act_one : ∀ u, act (gl2One n) u = u
  act_mul : ∀ g h u, act (gl2Mul g h) u = act g (act h u)
  act_add : ∀ g u v, act g (add u v) = add (act g u) (act g v)
  act_smul : ∀ g c u, act g (smul c u) = smul c (act g u)

/-- A `K[GL_n(F_2)]`-submodule. -/
def IsSubmodule {K : Char2Field} {n : Nat} {V : Type} (M : GL2Mod K n V) (S : V → Prop) : Prop :=
  S M.zero ∧
  (∀ u v, S u → S v → S (M.add u v)) ∧
  (∀ c u, S u → S (M.smul c u)) ∧
  (∀ g u, S u → S (M.act g u))

/-- Irreducibility (simplicity) of a `K[GL_n(F_2)]`-module. -/
def IsSimpleMod {K : Char2Field} {n : Nat} {V : Type} (M : GL2Mod K n V) : Prop :=
  (∃ u : V, u ≠ M.zero) ∧
  ∀ S : V → Prop, IsSubmodule M S → (∀ u, S u → u = M.zero) ∨ (∀ u, S u)

/-- Isomorphism of `K[GL_n(F_2)]`-modules. -/
structure ModIso {K : Char2Field} {n : Nat} {V W : Type} (M : GL2Mod K n V) (N : GL2Mod K n W) where
  toFun : V → W
  invFun : W → V
  left_inv : ∀ u, invFun (toFun u) = u
  right_inv : ∀ v, toFun (invFun v) = v
  map_add : ∀ u v, toFun (M.add u v) = N.add (toFun u) (toFun v)
  map_smul : ∀ c u, toFun (M.smul c u) = N.smul c (toFun u)
  map_act : ∀ g u, toFun (M.act g u) = N.act g (toFun u)

/-- Exterior-power action of `GL_n(F_2)` on `KSub n k -> K.carrier` via `k x k` minors over `F_2`. -/
def extPowAct (K : Char2Field) {n k : Nat} (A : GL2 n) (v : KSub n k → K.carrier) :
    KSub n k → K.carrier :=
  fun S => fieldSum K (allKSubs n k) (fun T =>
    K.mul (boolToK K (detBool (fun r c => A.mat (S.fn r) (T.fn c)))) (v T))

/-- `n x n` matrices over an arbitrary characteristic-2 field `K`. -/
abbrev MatK (K : Char2Field) (n : Nat) := Fin n → Fin n → K.carrier

/-- Matrix multiplication over `K`. -/
def matKMul (K : Char2Field) {n : Nat} (A B : MatK K n) : MatK K n :=
  fun i j => fieldSum K (List.finRange n) (fun k => K.mul (A i k) (B k j))

/-- Identity matrix over `K`. -/
def matKOne (K : Char2Field) (n : Nat) : MatK K n :=
  fun i j => if i = j then K.one else K.zero

/-- Trace of a matrix over `K`. -/
def matKTrace (K : Char2Field) {n : Nat} (M : MatK K n) : K.carrier :=
  fieldSum K (List.finRange n) (fun i => M i i)

/-- The `3 x 3` trace-zero subspace `sl_3(K)` carrying the 8-dimensional Steinberg module `St_3`. -/
abbrev Sl3Carrier (K : Char2Field) := { M : MatK K 3 // matKTrace K M = K.zero }

/-- Embedding of `F_2`-matrices into `M_n(K)`. -/
def mat2Embed (K : Char2Field) {n : Nat} (A : Mat2 n) : MatK K n :=
  fun i j => boolToK K (A i j)

/-- The general linear group `GL_n(K)` over an arbitrary characteristic-2 field `K`. -/
structure GLK (K : Char2Field) (n : Nat) where
  mat : MatK K n
  inv : MatK K n
  mul_inv : matKMul K mat inv = matKOne K n
  inv_mul : matKMul K inv mat = matKOne K n

/-- Matrix product of two elements of `GL_n(K)`. -/
def glkMulMat (K : Char2Field) {n : Nat} (A B : GLK K n) : MatK K n :=
  matKMul K A.mat B.mat

/-- A `K`-linear representation of `GL_n(K)` on carrier `V` over `K`. -/
structure GLKMod (K : Char2Field) (n : Nat) (V : Type) where
  zero : V
  add : V → V → V
  smul : K.carrier → V → V
  act : GLK K n → V → V
  add_assoc : ∀ u v w, add (add u v) w = add u (add v w)
  add_comm : ∀ u v, add u v = add v u
  zero_add : ∀ u, add zero u = u
  add_self : ∀ u, add u u = zero
  smul_add : ∀ c u v, smul c (add u v) = add (smul c u) (smul c v)
  add_smul : ∀ c d u, smul (K.add c d) u = add (smul c u) (smul d u)
  mul_smul : ∀ c d u, smul (K.mul c d) u = smul c (smul d u)
  one_smul : ∀ u, smul K.one u = u
  act_one : ∀ (g : GLK K n), g.mat = matKOne K n → ∀ u, act g u = u
  act_mul : ∀ (g h gh : GLK K n), gh.mat = glkMulMat K g h → ∀ u, act gh u = act g (act h u)
  act_add : ∀ g u v, act g (add u v) = add (act g u) (act g v)
  act_smul : ∀ g c u, act g (smul c u) = smul c (act g u)

/-- A `K[GL_n(K)]`-submodule. -/
def IsSubmoduleK {K : Char2Field} {n : Nat} {V : Type} (M : GLKMod K n V) (S : V → Prop) : Prop :=
  S M.zero ∧
  (∀ u v, S u → S v → S (M.add u v)) ∧
  (∀ c u, S u → S (M.smul c u)) ∧
  (∀ g u, S u → S (M.act g u))

/-- Irreducibility of a `K[GL_n(K)]`-module. -/
def IsSimpleModK {K : Char2Field} {n : Nat} {V : Type} (M : GLKMod K n V) : Prop :=
  (∃ u : V, u ≠ M.zero) ∧
  ∀ S : V → Prop, IsSubmoduleK M S → (∀ u, S u → u = M.zero) ∨ (∀ u, S u)

/-- Isomorphism of `K[GL_n(K)]`-modules. -/
structure ModIsoK {K : Char2Field} {n : Nat} {V W : Type} (M : GLKMod K n V) (N : GLKMod K n W) where
  toFun : V → W
  invFun : W → V
  left_inv : ∀ u, invFun (toFun u) = u
  right_inv : ∀ v, toFun (invFun v) = v
  map_add : ∀ u v, toFun (M.add u v) = N.add (toFun u) (toFun v)
  map_smul : ∀ c u, toFun (M.smul c u) = N.smul c (toFun u)
  map_act : ∀ g u, toFun (M.act g u) = N.act g (toFun u)

/-- The `r`-th iterated Frobenius map `x |-> x^(2^r)` on a characteristic-2 field `K`. -/
def frobPow (K : Char2Field) : Nat → K.carrier → K.carrier
  | 0, x => x
  | r + 1, x => let y := frobPow K r x; K.mul y y

/-- The `r`-th Frobenius-twisted natural action of `GL_n(K)` on `K^n`. -/
def frobTwistAct (K : Char2Field) {n : Nat} (r : Nat) (g : GLK K n) (v : Fin n → K.carrier) :
    Fin n → K.carrier :=
  fun i => fieldSum K (List.finRange n) (fun j => K.mul (frobPow K r (g.mat i j)) (v j))

/-- The prime field `F_2`. -/
def f2Field : Char2Field where
  carrier := Bool
  zero := false
  one := true
  add := xor
  mul := and
  inv := fun x => x
  zero_ne_one := by decide
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_self := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  mul_inv_cancel := by intro x hx; cases x <;> simp_all

/-- The finite field `F_4 = F_2[t]/(t^2 + t + 1)` represented on `Bool x Bool`. -/
def f4Field : Char2Field where
  carrier := Bool × Bool
  zero := (false, false)
  one := (true, false)
  add a b := (xor a.1 b.1, xor a.2 b.2)
  mul a b := (xor (a.1 && b.1) (a.2 && b.2), xor (xor (a.1 && b.2) (a.2 && b.1)) (a.2 && b.2))
  inv a := (xor a.1 a.2, a.2)
  zero_ne_one := by decide
  add_assoc := by rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  add_comm := by rintro ⟨a1, a2⟩ ⟨b1, b2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  zero_add := by rintro ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl
  add_self := by rintro ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl
  mul_assoc := by rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  mul_comm := by rintro ⟨a1, a2⟩ ⟨b1, b2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  one_mul := by rintro ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl
  left_distrib := by rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  mul_inv_cancel := by rintro ⟨a1, a2⟩ h; cases a1 <;> cases a2 <;> first | exact absurd rfl h | rfl

/--
Main theorem for `mo-312392` (*Representations of `GL(n, 2)` over a field of characteristic 2*):
1. **Group structure of `GL_n(F_2)` (`n >= 1`)**: group laws, Sylow 2-subgroup `U_n` of upper
   unitriangular matrices, involutive transvections `E_{ij}` (`i != j`) and swaps `P_{ij}`,
   and `det(A) = 1` for every `A in GL_n(F_2)` (`GL_n(F_2) = SL_n(F_2)`).
2. **Fundamental exterior-power representations `Lambda^k(K^n)` (`n >= 1`, `0 <= k <= n`)**
   over any characteristic-2 field `K`:
   - `extPowAct K` defines a `GL2Mod K n (KSub n k -> K.carrier)` with standard pointwise vector
     space operations (dimension `C(n, k)`),
   - every `Lambda^k(K^n)` is irreducible over every characteristic-2 field `K` (absolutely
     irreducible and defined over `F_2`),
   - for `k < n`, the `U_n`-fixed subspace is 1-dimensional, spanned by the indicator of
     `initSub n k`, and simple reflection `s_r` (`r + 1 < n`) fixes it iff `r + 1 != k`,
   - `Lambda^{k_1}(K^n)` and `Lambda^{k_2}(K^n)` are non-isomorphic for distinct `k_1, k_2 < n`.
3. **Complete classification for `GL_2(F_2)` and complete 4-irreducible family for `GL_3(F_2)`**
   over any characteristic-2 field `K`:
   - Every simple `GL_2(F_2)`-module over `K` is isomorphic to `L(0) = Lambda^0(K^2)` (dim 1)
     or `L(1) = Lambda^1(K^2)` (dim 2), which are non-isomorphic.
   - For `GL_3(F_2)`, the 8-dimensional trace-zero conjugation module `St_3 = sl_3(K)` on
     `Sl3Carrier K` is a simple `GL2Mod K 3 (Sl3Carrier K)` whose `U_3`-fixed subspace is
     1-dimensional and fixed by neither `s_0` nor `s_1`; together with `Lambda^0(K^3)` (dim 1),
     `Lambda^1(K^3)` (dim 3), and `Lambda^2(K^3)` (dim 3), these form `2^(3-1) = 4` pairwise
     non-isomorphic simple `GL_3(F_2)`-modules over `K`.
4. **Frobenius twists for `GL_n(K)` (`n >= 2`) over `K` (including `F_{2^f}` vs `F_2`)**:
   - Each Frobenius twist `V^(r)` (`frobTwistAct K r`) defines a simple `GLKMod K n (Fin n -> K.carrier)`.
   - Whenever `Fr^{r_1} != Fr^{r_2}` on `K`, `V^(r_1)` and `V^(r_2)` are non-isomorphic.
   - Over `F_2`, every Frobenius power is the identity; over `F_4`, `V^(0)` and `V^(1)` are
     non-isomorphic `n`-dimensional simple `GL_n(F_4)`-modules.
-/
theorem main :
    -- Part 1: Group structure of GL_n(F_2)
    (∀ n : Nat,
      (∀ A B C : GL2 n, gl2Mul (gl2Mul A B) C = gl2Mul A (gl2Mul B C)) ∧
      (∀ A : GL2 n, gl2Mul (gl2One n) A = A ∧ gl2Mul A (gl2One n) = A) ∧
      (∀ A : GL2 n, gl2Mul (gl2Inv A) A = gl2One n ∧ gl2Mul A (gl2Inv A) = gl2One n) ∧
      (IsUpperUnitriangular (gl2One n) ∧
        (∀ A B : GL2 n, IsUpperUnitriangular A → IsUpperUnitriangular B → IsUpperUnitriangular (gl2Mul A B)) ∧
        (∀ A : GL2 n, IsUpperUnitriangular A → IsUpperUnitriangular (gl2Inv A))) ∧
      (∀ i j : Fin n, i ≠ j → ∃ E : GL2 n, E.mat = mat2Transv i j ∧ gl2Mul E E = gl2One n) ∧
      (∀ i j : Fin n, ∃ P : GL2 n, P.mat = mat2Swap i j ∧ gl2Mul P P = gl2One n) ∧
      (∀ A : GL2 n, detBool A.mat = true)) ∧
    -- Part 2: Fundamental exterior-power representations Lambda^k(K^n) over any char-2 field K
    (∀ (K : Char2Field) (n : Nat), 1 ≤ n →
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
          Nonempty (ModIso (extMod k₁ (Nat.le_of_lt h₁)) (extMod k₂ (Nat.le_of_lt h₂))) → k₁ = k₂)) ∧
    -- Part 3: Complete classification for GL_2(F_2) & complete 4-irreducible family for GL_3(F_2)
    (∀ K : Char2Field,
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
        ¬ Nonempty (ModIso L10 L01) ∧ ¬ Nonempty (ModIso L10 St3) ∧ ¬ Nonempty (ModIso L01 St3))) ∧
    -- Part 4: Frobenius twists of GL_n(K) over any char-2 field K (F_{2^f} vs F_2)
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
  sorry

end OMA.S_mo_312392
