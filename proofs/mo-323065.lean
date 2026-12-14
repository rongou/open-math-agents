import OMAStatements.S_mo_323065

namespace OMA.S_mo_323065

/-!
## Section 1: Basic `Ab`, `AbHom`, `abFinSum`, `abCast`, and `AbTensor` Algebra
-/

private theorem AbHom.ext {A B : Ab} {f g : AbHom A B}
    (h : ∀ x : A.carrier, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; exact funext h

private theorem ab_add_neg_cancel (A : Ab) (x : A.carrier) : A.add x (A.neg x) = A.zero :=
  (A.add_comm x (A.neg x)).trans (A.neg_add_cancel x)

private theorem ab_neg_zero (A : Ab) : A.neg A.zero = A.zero :=
  (A.add_zero (A.neg A.zero)).symm.trans (A.neg_add_cancel A.zero)

private theorem ab_add_add_comm (A : Ab) (a b c d : A.carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc, ← A.add_assoc b c d, A.add_comm b c, A.add_assoc c b d, ← A.add_assoc]

private theorem ab_neg_add (A : Ab) (x y : A.carrier) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  have hc : A.add (A.add x y) (A.add (A.neg x) (A.neg y)) = A.zero := by
    rw [ab_add_add_comm, ab_add_neg_cancel, ab_add_neg_cancel, A.add_zero]
  calc A.neg (A.add x y)
      = A.add (A.neg (A.add x y)) A.zero := (A.add_zero _).symm
    _ = A.add (A.neg (A.add x y)) (A.add (A.add x y) (A.add (A.neg x) (A.neg y))) := by rw [← hc]
    _ = A.add (A.add (A.neg (A.add x y)) (A.add x y)) (A.add (A.neg x) (A.neg y)) :=
          (A.add_assoc _ _ _).symm
    _ = A.add A.zero (A.add (A.neg x) (A.neg y)) := by rw [A.neg_add_cancel]
    _ = A.add (A.neg x) (A.neg y) := A.zero_add _

private theorem ab_neg_neg (A : Ab) (x : A.carrier) : A.neg (A.neg x) = x := by
  calc A.neg (A.neg x)
      = A.add (A.neg (A.neg x)) A.zero := (A.add_zero _).symm
    _ = A.add (A.neg (A.neg x)) (A.add (A.neg x) x) := by rw [← A.neg_add_cancel x]
    _ = A.add (A.add (A.neg (A.neg x)) (A.neg x)) x := (A.add_assoc _ _ _).symm
    _ = A.add A.zero x := by rw [A.neg_add_cancel]
    _ = x := A.zero_add x

private theorem ab_eq_of_add_neg_eq_zero (A : Ab) {x y : A.carrier}
    (h : A.add x (A.neg y) = A.zero) : x = y := by
  calc x = A.add x A.zero := (A.add_zero x).symm
    _ = A.add x (A.add (A.neg y) y) := by rw [← A.neg_add_cancel y]
    _ = A.add (A.add x (A.neg y)) y := (A.add_assoc _ _ _).symm
    _ = A.add A.zero y := by rw [h]
    _ = y := A.zero_add y

private theorem ab_eq_neg_of_add_eq_zero (A : Ab) {x y : A.carrier}
    (h : A.add x y = A.zero) : x = A.neg y := by
  apply ab_eq_of_add_neg_eq_zero A
  rw [ab_neg_neg]; exact h

private theorem AbHom.map_neg {A B : Ab} (f : AbHom A B) (x : A.carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  apply ab_eq_neg_of_add_eq_zero B
  rw [← f.map_add, A.neg_add_cancel, f.map_zero]

private theorem abComp_assoc {A B C D : Ab} (h : AbHom C D) (g : AbHom B C) (f : AbHom A B) :
    abComp (abComp h g) f = abComp h (abComp g f) := rfl

private theorem abComp_id {A B : Ab} (f : AbHom A B) : abComp f (abId A) = f := by
  apply AbHom.ext; intro x; rfl

private theorem abId_comp {A B : Ab} (f : AbHom A B) : abComp (abId B) f = f := by
  apply AbHom.ext; intro x; rfl

private theorem abComp_zero {A B C : Ab} (g : AbHom B C) :
    abComp g (abZero A B) = abZero A C := by
  apply AbHom.ext; intro _; exact g.map_zero

private theorem abZero_comp {A B C : Ab} (f : AbHom A B) :
    abComp (abZero B C) f = abZero A C := by
  apply AbHom.ext; intro _; rfl

private theorem abAdd_assoc {A B : Ab} (f g h : AbHom A B) :
    abAdd (abAdd f g) h = abAdd f (abAdd g h) := by
  apply AbHom.ext; intro x; exact B.add_assoc _ _ _

private theorem abAdd_comm {A B : Ab} (f g : AbHom A B) :
    abAdd f g = abAdd g f := by
  apply AbHom.ext; intro x; exact B.add_comm _ _

private theorem abZero_add {A B : Ab} (f : AbHom A B) :
    abAdd (abZero A B) f = f := by
  apply AbHom.ext; intro x; exact B.zero_add _

private theorem abAdd_zero {A B : Ab} (f : AbHom A B) :
    abAdd f (abZero A B) = f := by
  apply AbHom.ext; intro x; exact B.add_zero _

private theorem abNeg_add_cancel {A B : Ab} (f : AbHom A B) :
    abAdd (abNeg f) f = abZero A B := by
  apply AbHom.ext; intro x; exact B.neg_add_cancel _

private theorem abAdd_neg_cancel {A B : Ab} (f : AbHom A B) :
    abAdd f (abNeg f) = abZero A B := by
  apply AbHom.ext; intro x; exact ab_add_neg_cancel B _

private theorem abNeg_neg {A B : Ab} (f : AbHom A B) : abNeg (abNeg f) = f := by
  apply AbHom.ext; intro x; exact ab_neg_neg B _

private theorem abNeg_zero {A B : Ab} : abNeg (abZero A B) = abZero A B := by
  apply AbHom.ext; intro _; exact ab_neg_zero B

private theorem abNeg_add {A B : Ab} (f g : AbHom A B) :
    abNeg (abAdd f g) = abAdd (abNeg f) (abNeg g) := by
  apply AbHom.ext; intro x; exact ab_neg_add B _ _

private theorem abSub_self {A B : Ab} (f : AbHom A B) : abSub f f = abZero A B :=
  abAdd_neg_cancel f

private theorem abSub_zero {A B : Ab} (f : AbHom A B) : abSub f (abZero A B) = f := by
  unfold abSub; rw [abNeg_zero, abAdd_zero]

private theorem abZero_sub {A B : Ab} (f : AbHom A B) : abSub (abZero A B) f = abNeg f := by
  unfold abSub; rw [abZero_add]

private theorem abComp_add {A B C : Ab} (g : AbHom B C) (f₁ f₂ : AbHom A B) :
    abComp g (abAdd f₁ f₂) = abAdd (abComp g f₁) (abComp g f₂) := by
  apply AbHom.ext; intro x; exact g.map_add _ _

private theorem abAdd_comp {A B C : Ab} (g₁ g₂ : AbHom B C) (f : AbHom A B) :
    abComp (abAdd g₁ g₂) f = abAdd (abComp g₁ f) (abComp g₂ f) := by
  apply AbHom.ext; intro x; rfl

private theorem abComp_neg {A B C : Ab} (g : AbHom B C) (f : AbHom A B) :
    abComp g (abNeg f) = abNeg (abComp g f) := by
  apply AbHom.ext; intro x; exact g.map_neg _

private theorem abNeg_comp {A B C : Ab} (g : AbHom B C) (f : AbHom A B) :
    abComp (abNeg g) f = abNeg (abComp g f) := by
  apply AbHom.ext; intro x; rfl

private theorem abComp_sub {A B C : Ab} (g : AbHom B C) (f₁ f₂ : AbHom A B) :
    abComp g (abSub f₁ f₂) = abSub (abComp g f₁) (abComp g f₂) := by
  unfold abSub; rw [abComp_add, abComp_neg]

private theorem abSub_comp {A B C : Ab} (g₁ g₂ : AbHom B C) (f : AbHom A B) :
    abComp (abSub g₁ g₂) f = abSub (abComp g₁ f) (abComp g₂ f) := by
  unfold abSub; rw [abAdd_comp, abNeg_comp]

private theorem abAdd_add_comm {A B : Ab} (f₁ f₂ g₁ g₂ : AbHom A B) :
    abAdd (abAdd f₁ f₂) (abAdd g₁ g₂) = abAdd (abAdd f₁ g₁) (abAdd f₂ g₂) := by
  apply AbHom.ext; intro x; exact ab_add_add_comm B _ _ _ _

private theorem abEq_of_sub_eq_zero {A B : Ab} {f g : AbHom A B}
    (h : abSub f g = abZero A B) : f = g := by
  apply AbHom.ext; intro x
  exact ab_eq_of_add_neg_eq_zero B (congrArg (fun u => u.toFun x) h)

private theorem abSign_zero {A B : Ab} (f : AbHom A B) : abSign 0 f = f := rfl

private theorem abSign_succ {A B : Ab} (n : Nat) (f : AbHom A B) :
    abSign (n + 1) f = abNeg (abSign n f) := by
  unfold abSign
  by_cases h : n % 2 = 0
  · have h1 : (n + 1) % 2 ≠ 0 := by omega
    rw [if_pos h, if_neg h1]
  · have h1 : (n + 1) % 2 = 0 := by omega
    rw [if_neg h, if_pos h1, abNeg_neg]

private theorem abSign_add {A B : Ab} (m n : Nat) (f : AbHom A B) :
    abSign (m + n) f = abSign m (abSign n f) := by
  induction m with
  | zero => simp [abSign_zero]
  | succ m ih =>
    rw [Nat.succ_add, abSign_succ, abSign_succ, ih]

private theorem abSign_neg {A B : Ab} (n : Nat) (f : AbHom A B) :
    abSign n (abNeg f) = abNeg (abSign n f) := by
  unfold abSign; split <;> rfl

private theorem abSign_zero_hom {A B : Ab} (n : Nat) :
    abSign n (abZero A B) = abZero A B := by
  unfold abSign; split
  · rfl
  · exact abNeg_zero

private theorem abSign_add_hom {A B : Ab} (n : Nat) (f g : AbHom A B) :
    abSign n (abAdd f g) = abAdd (abSign n f) (abSign n g) := by
  unfold abSign; split
  · rfl
  · exact abNeg_add f g

private theorem abSign_comp {A B C : Ab} (n : Nat) (g : AbHom B C) (f : AbHom A B) :
    abComp (abSign n g) f = abSign n (abComp g f) := by
  unfold abSign; split
  · rfl
  · exact abNeg_comp g f

private theorem abComp_sign {A B C : Ab} (n : Nat) (g : AbHom B C) (f : AbHom A B) :
    abComp g (abSign n f) = abSign n (abComp g f) := by
  unfold abSign; split
  · rfl
  · exact abComp_neg g f

private theorem abIter_zero {A : Ab} (f : AbHom A A) : abIter f 0 = abId A := rfl

private theorem abIter_succ {A : Ab} (f : AbHom A A) (k : Nat) :
    abIter f (k + 1) = abComp f (abIter f k) := rfl

private theorem abIter_succ_right {A : Ab} (f : AbHom A A) (k : Nat) :
    abIter f (k + 1) = abComp (abIter f k) f := by
  induction k with
  | zero => simp [abIter, abComp_id, abId_comp]
  | succ k ih =>
    rw [abIter_succ, ih, ← abComp_assoc, ← ih, ← abIter_succ]

private theorem abIter_add {A : Ab} (f : AbHom A A) (m n : Nat) :
    abIter f (m + n) = abComp (abIter f m) (abIter f n) := by
  induction m with
  | zero => simp [abIter, abId_comp]
  | succ m ih =>
    rw [Nat.succ_add, abIter_succ, ih, abIter_succ, abComp_assoc]

private theorem abIter_sign {A : Ab} (n : Nat) (f : AbHom A A) (k : Nat) :
    abIter (abSign n f) k = abSign (n * k) (abIter f k) := by
  induction k with
  | zero => simp [abIter, abSign_zero]
  | succ k ih =>
    rw [abIter_succ, ih, abSign_comp, abComp_sign, ← abSign_add, ← abIter_succ,
      Nat.mul_succ, Nat.add_comm]

private theorem abFinSum_ext {A B : Ab} {m : Nat} {g₁ g₂ : Fin m → AbHom A B}
    (h : ∀ i, g₁ i = g₂ i) : abFinSum m g₁ = abFinSum m g₂ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [abFinSum]
    rw [ih (fun i => h i.castSucc), h ⟨m, Nat.lt_succ_self m⟩]

private theorem abFinSum_zero {A B : Ab} (m : Nat) :
    abFinSum m (fun _ => abZero A B) = abZero A B := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [abFinSum, ih, abAdd_zero]

private theorem abFinSum_add {A B : Ab} (m : Nat) (g₁ g₂ : Fin m → AbHom A B) :
    abFinSum m (fun i => abAdd (g₁ i) (g₂ i)) = abAdd (abFinSum m g₁) (abFinSum m g₂) := by
  induction m with
  | zero => exact (abAdd_zero _).symm
  | succ m ih =>
    simp only [abFinSum]
    rw [ih, abAdd_add_comm]

private theorem abFinSum_neg {A B : Ab} (m : Nat) (g : Fin m → AbHom A B) :
    abFinSum m (fun i => abNeg (g i)) = abNeg (abFinSum m g) := by
  induction m with
  | zero => exact abNeg_zero.symm
  | succ m ih =>
    simp only [abFinSum]
    rw [ih, abNeg_add]

private theorem abComp_finSum {A B C : Ab} (h : AbHom B C) (m : Nat) (g : Fin m → AbHom A B) :
    abComp h (abFinSum m g) = abFinSum m (fun i => abComp h (g i)) := by
  induction m with
  | zero => exact abComp_zero h
  | succ m ih =>
    simp only [abFinSum]
    rw [abComp_add, ih]

private theorem abFinSum_comp {A B C : Ab} (m : Nat) (g : Fin m → AbHom B C) (f : AbHom A B) :
    abComp (abFinSum m g) f = abFinSum m (fun i => abComp (g i) f) := by
  induction m with
  | zero => exact abZero_comp f
  | succ m ih =>
    simp only [abFinSum]
    rw [abAdd_comp, ih]

private theorem abFinSum_sign {A B : Ab} (n m : Nat) (g : Fin m → AbHom A B) :
    abSign n (abFinSum m g) = abFinSum m (fun i => abSign n (g i)) := by
  unfold abSign; split
  · rfl
  · exact (abFinSum_neg m g).symm

private theorem abFinSum_swap {A B : Ab} (m n : Nat) (g : Fin m → Fin n → AbHom A B) :
    abFinSum m (fun i => abFinSum n (fun j => g i j)) =
      abFinSum n (fun j => abFinSum m (fun i => g i j)) := by
  induction m with
  | zero => exact (abFinSum_zero n).symm
  | succ m ih =>
    simp only [abFinSum]
    rw [ih, ← abFinSum_add]

private theorem abFinSum_succ_first {A B : Ab} (m : Nat) (g : Fin (m + 1) → AbHom A B) :
    abFinSum (m + 1) g = abAdd (g ⟨0, Nat.zero_lt_succ m⟩) (abFinSum m (fun i => g i.succ)) := by
  induction m with
  | zero =>
    simp only [abFinSum, abZero_add, abAdd_zero]
  | succ m ih =>
    calc abFinSum (m + 2) g
        = abAdd (abFinSum (m + 1) (fun i => g i.castSucc)) (g ⟨m + 1, Nat.lt_succ_self _⟩) := rfl
      _ = abAdd (abAdd (g ⟨0, Nat.zero_lt_succ _⟩) (abFinSum m (fun i => g i.succ.castSucc)))
            (g ⟨m + 1, Nat.lt_succ_self _⟩) := by rw [ih]; rfl
      _ = abAdd (g ⟨0, Nat.zero_lt_succ _⟩)
            (abAdd (abFinSum m (fun i => g i.succ.castSucc)) (g ⟨m + 1, Nat.lt_succ_self _⟩)) :=
          abAdd_assoc _ _ _
      _ = abAdd (g ⟨0, Nat.zero_lt_succ _⟩) (abFinSum (m + 1) (fun i => g i.succ)) := rfl

private theorem abCast_rfl {F : Nat → Ab} (n : Nat) : abCast (F := F) (rfl : n = n) = abId (F n) :=
  rfl

private theorem abCast_trans {F : Nat → Ab} {k m n : Nat} (h₁ : k = m) (h₂ : m = n) :
    abComp (abCast (F := F) h₂) (abCast (F := F) h₁) = abCast (F := F) (h₁.trans h₂) := by
  subst h₁; subst h₂; exact abComp_id _

private theorem abCast_comp_cancel {F : Nat → Ab} {m n : Nat} (h : m = n) :
    abComp (abCast (F := F) h.symm) (abCast (F := F) h) = abId (F m) := by
  subst h; exact abComp_id _

private def tensorMk {A B : Ab} (e : TensorExpr A B) : (AbTensor A B).carrier :=
  Quot.mk (TensorRel A B) e

private theorem abTensor_hom_ext {A B C : Ab} {f g : AbHom (AbTensor A B) C}
    (h : ∀ (a : A.carrier) (b : B.carrier), f.toFun (abTmul a b) = g.toFun (abTmul a b)) :
    f = g := by
  apply AbHom.ext
  intro q
  refine @Quot.ind _ (TensorRel A B) (fun q => f.toFun q = g.toFun q) (fun e => ?_) q
  change f.toFun (tensorMk e) = g.toFun (tensorMk e)
  induction e with
  | zero => exact f.map_zero.trans g.map_zero.symm
  | tmul a b => exact h a b
  | add x y ihx ihy =>
    change f.toFun ((AbTensor A B).add (tensorMk x) (tensorMk y)) =
      g.toFun ((AbTensor A B).add (tensorMk x) (tensorMk y))
    rw [f.map_add, g.map_add, ihx, ihy]
  | neg x ihx =>
    change f.toFun ((AbTensor A B).neg (tensorMk x)) =
      g.toFun ((AbTensor A B).neg (tensorMk x))
    rw [f.map_neg, g.map_neg, ihx]

private theorem abTensorMap_tmul {A A' B B' : Ab} (f : AbHom A A') (g : AbHom B B')
    (a : A.carrier) (b : B.carrier) :
    (abTensorMap f g).toFun (abTmul a b) = abTmul (f.toFun a) (g.toFun b) := rfl

private theorem abTensorMap_id (A B : Ab) :
    abTensorMap (abId A) (abId B) = abId (AbTensor A B) := by
  apply abTensor_hom_ext; intro a b; rfl

private theorem abTensorMap_comp {A A' A'' B B' B'' : Ab}
    (f₂ : AbHom A' A'') (f₁ : AbHom A A') (g₂ : AbHom B' B'') (g₁ : AbHom B B') :
    abComp (abTensorMap f₂ g₂) (abTensorMap f₁ g₁) =
      abTensorMap (abComp f₂ f₁) (abComp g₂ g₁) := by
  apply abTensor_hom_ext; intro a b; rfl

private theorem abTensorMap_zero_left {A A' B B' : Ab} (g : AbHom B B') :
    abTensorMap (abZero A A') g = abZero (AbTensor A B) (AbTensor A' B') := by
  apply abTensor_hom_ext; intro _ b
  exact Quot.sound (TensorRel.zero_left (g.toFun b))

private theorem abTensorMap_zero_right {A A' B B' : Ab} (f : AbHom A A') :
    abTensorMap f (abZero B B') = abZero (AbTensor A B) (AbTensor A' B') := by
  apply abTensor_hom_ext; intro a _
  exact Quot.sound (TensorRel.zero_right (f.toFun a))

private theorem abTensorMap_add_left {A A' B B' : Ab} (f₁ f₂ : AbHom A A') (g : AbHom B B') :
    abTensorMap (abAdd f₁ f₂) g = abAdd (abTensorMap f₁ g) (abTensorMap f₂ g) := by
  apply abTensor_hom_ext; intro a b
  exact Quot.sound (TensorRel.add_left (f₁.toFun a) (f₂.toFun a) (g.toFun b))

private theorem abTensorMap_add_right {A A' B B' : Ab} (f : AbHom A A') (g₁ g₂ : AbHom B B') :
    abTensorMap f (abAdd g₁ g₂) = abAdd (abTensorMap f g₁) (abTensorMap f g₂) := by
  apply abTensor_hom_ext; intro a b
  exact Quot.sound (TensorRel.add_right (f.toFun a) (g₁.toFun b) (g₂.toFun b))

private theorem abTensorMap_neg_left {A A' B B' : Ab} (f : AbHom A A') (g : AbHom B B') :
    abTensorMap (abNeg f) g = abNeg (abTensorMap f g) := by
  apply abEq_of_sub_eq_zero
  unfold abSub; rw [abNeg_neg, ← abTensorMap_add_left, abNeg_add_cancel, abTensorMap_zero_left]

private theorem abTensorMap_neg_right {A A' B B' : Ab} (f : AbHom A A') (g : AbHom B B') :
    abTensorMap f (abNeg g) = abNeg (abTensorMap f g) := by
  apply abEq_of_sub_eq_zero
  unfold abSub; rw [abNeg_neg, ← abTensorMap_add_right, abNeg_add_cancel, abTensorMap_zero_right]

private theorem abTensorMap_sign_left {A A' B B' : Ab} (n : Nat) (f : AbHom A A') (g : AbHom B B') :
    abTensorMap (abSign n f) g = abSign n (abTensorMap f g) := by
  unfold abSign; split
  · rfl
  · exact abTensorMap_neg_left f g

private theorem abTensorMap_sign_right {A A' B B' : Ab} (n : Nat) (f : AbHom A A') (g : AbHom B B') :
    abTensorMap f (abSign n g) = abSign n (abTensorMap f g) := by
  unfold abSign; split
  · rfl
  · exact abTensorMap_neg_right f g

private theorem abTensorMap_finSum_left {A A' B B' : Ab} (m : Nat) (f : Fin m → AbHom A A')
    (g : AbHom B B') :
    abTensorMap (abFinSum m f) g = abFinSum m (fun i => abTensorMap (f i) g) := by
  induction m with
  | zero => exact abTensorMap_zero_left g
  | succ m ih => simp only [abFinSum]; rw [abTensorMap_add_left, ih]

private theorem abTensorMap_finSum_right {A A' B B' : Ab} (f : AbHom A A') (m : Nat)
    (g : Fin m → AbHom B B') :
    abTensorMap f (abFinSum m g) = abFinSum m (fun i => abTensorMap f (g i)) := by
  induction m with
  | zero => exact abTensorMap_zero_right f
  | succ m ih => simp only [abFinSum]; rw [abTensorMap_add_right, ih]

private theorem abTensorMap_iter {A B : Ab} (f : AbHom A A) (g : AbHom B B) (k : Nat) :
    abIter (abTensorMap f g) k = abTensorMap (abIter f k) (abIter g k) := by
  induction k with
  | zero => exact (abTensorMap_id A B).symm
  | succ k ih => rw [abIter_succ, ih, abTensorMap_comp, ← abIter_succ, ← abIter_succ]

/-!
## Section 2: Pillar 1 — Cyclic Abelian Groups to Mixed Complexes, Diagonal & Total Complexes
-/

/-- Split a finite sum at index `k < m` into `0..k-1`, `k`, and `k+1..m-1` (via telescoping). -/
private theorem abFinSum_sub_cancel_pairs {A B : Ab} :
    ∀ (m : Nat) (F : Fin (m + 1) → Fin (m + 2) → AbHom A B),
      (∀ (i : Fin (m + 1)) (j : Fin (m + 2)) (hij : i.val < j.val),
        F i j = abNeg (F ⟨j.val - 1, Nat.lt_of_succ_lt_succ ((Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le _) hij)).symm ▸ j.isLt)⟩
          ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩)) →
      abFinSum (m + 1) (fun i => abFinSum (m + 2) (fun j => F i j)) = abZero A B := by
  intro m
  induction m with
  | zero =>
    intro F hF
    simp only [abFinSum, abZero_add]
    have h01 := hF ⟨0, Nat.zero_lt_succ 0⟩ ⟨1, Nat.lt_succ_self 1⟩ (Nat.zero_lt_succ 0)
    change F ⟨0, _⟩ ⟨1, _⟩ = abNeg (F ⟨0, _⟩ ⟨0, _⟩) at h01
    have h00 : (⟨0, Nat.zero_lt_succ 0⟩ : Fin 1).castSucc = ⟨0, Nat.zero_lt_succ 1⟩ := rfl
    rw [h00, h01, abAdd_neg_cancel]
  | succ m ih =>
    intro F hF
    have hsplit :
        abFinSum (m + 2) (fun i => abFinSum (m + 3) (fun j => F i j)) =
          abAdd
            (abFinSum (m + 1) (fun i => abFinSum (m + 2) (fun j => F i.castSucc j.castSucc)))
            (abAdd
              (abFinSum (m + 1) (fun i => F i.castSucc ⟨m + 2, Nat.lt_succ_self _⟩))
              (abAdd
                (abFinSum (m + 1) (fun j => F ⟨m + 1, Nat.lt_succ_self _⟩ j.castSucc.castSucc))
                (abAdd
                  (F ⟨m + 1, Nat.lt_succ_self _⟩ ⟨m + 1, Nat.lt_succ_of_lt (Nat.lt_succ_self _)⟩)
                  (F ⟨m + 1, Nat.lt_succ_self _⟩ ⟨m + 2, Nat.lt_succ_self _⟩)))) := by
      change abAdd (abFinSum (m + 1) (fun i => abAdd (abFinSum (m + 2) (fun j => F i.castSucc j.castSucc))
        (F i.castSucc ⟨m + 2, Nat.lt_succ_self _⟩)))
        (abAdd (abAdd (abFinSum (m + 1) (fun j => F ⟨m + 1, Nat.lt_succ_self _⟩ j.castSucc.castSucc))
          (F ⟨m + 1, Nat.lt_succ_self _⟩ ⟨m + 1, Nat.lt_succ_of_lt (Nat.lt_succ_self _)⟩))
          (F ⟨m + 1, Nat.lt_succ_self _⟩ ⟨m + 2, Nat.lt_succ_self _⟩)) = _
      rw [abFinSum_add, abAdd_assoc, abAdd_assoc]
    rw [hsplit]
    have hsub : abFinSum (m + 1) (fun i => abFinSum (m + 2) (fun j => F i.castSucc j.castSucc)) = abZero A B :=
      ih (fun i j => F i.castSucc j.castSucc) (fun i j hij => hF i.castSucc j.castSucc hij)
    have hlast_pair :
        abAdd
          (F ⟨m + 1, Nat.lt_succ_self _⟩ ⟨m + 1, Nat.lt_succ_of_lt (Nat.lt_succ_self _)⟩)
          (F ⟨m + 1, Nat.lt_succ_self _⟩ ⟨m + 2, Nat.lt_succ_self _⟩) = abZero A B := by
      have h := hF ⟨m + 1, Nat.lt_succ_self _⟩ ⟨m + 2, Nat.lt_succ_self _⟩ (Nat.lt_succ_self _)
      change F ⟨m + 1, _⟩ ⟨m + 2, _⟩ = abNeg (F ⟨m + 1, _⟩ ⟨m + 1, _⟩) at h
      rw [h, abAdd_neg_cancel]
    have hborder :
        abAdd
          (abFinSum (m + 1) (fun i => F i.castSucc ⟨m + 2, Nat.lt_succ_self _⟩))
          (abFinSum (m + 1) (fun j => F ⟨m + 1, Nat.lt_succ_self _⟩ j.castSucc.castSucc)) = abZero A B := by
      rw [← abFinSum_add]
      have hterm : ∀ i : Fin (m + 1),
          abAdd (F i.castSucc ⟨m + 2, Nat.lt_succ_self _⟩)
            (F ⟨m + 1, Nat.lt_succ_self _⟩ i.castSucc.castSucc) = abZero A B := by
        intro i
        have hi : i.val < m + 2 := Nat.lt_trans i.isLt (Nat.lt_succ_self _)
        have h := hF i.castSucc ⟨m + 2, Nat.lt_succ_self _⟩ hi
        change F i.castSucc ⟨m + 2, _⟩ = abNeg (F ⟨m + 1, _⟩ i.castSucc.castSucc) at h
        rw [h, abNeg_add_cancel]
      rw [abFinSum_ext hterm, abFinSum_zero]
    rw [hsub, abZero_add, hlast_pair, abAdd_zero, hborder]

private theorem cyclic_b_sq (X : CyclicAb) (n : Nat) :
    abComp (cyclicBdry X n) (cyclicBdry X (n + 1)) = abZero (X.obj (n + 2)) (X.obj n) := by
  unfold cyclicBdry
  rw [abFinSum_comp]
  have h1 : abFinSum (n + 2) (fun i => abComp (abSign i.val (X.d n i))
      (abFinSum (n + 3) (fun j => abSign j.val (X.d (n + 1) j)))) =
    abFinSum (n + 2) (fun i => abFinSum (n + 3) (fun j =>
      abSign (i.val + j.val) (abComp (X.d n i) (X.d (n + 1) j)))) := by
    apply abFinSum_ext; intro i
    rw [abComp_finSum]
    apply abFinSum_ext; intro j
    rw [abSign_comp, abComp_sign, ← abSign_add]
  rw [h1]
  apply abFinSum_sub_cancel_pairs (n + 1)
  intro i j hij
  rw [X.d_d n i j hij]
  have hsum : i.val + j.val = (j.val - 1 + i.val) + 1 := by omega
  rw [hsum, abSign_succ]

private theorem cyclic_T_pow (X : CyclicAb) (n : Nat) :
    abIter (cyclicSignedT X n) (n + 1) = abId (X.obj n) := by
  unfold cyclicSignedT
  rw [abIter_sign, X.t_pow]
  have heven : (n * (n + 1)) % 2 = 0 := by
    rw [Nat.mul_mod]
    have h : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases h with h | h <;> simp [h, Nat.add_mod]
  unfold abSign; rw [if_pos heven]

private theorem cyclic_N_comp_one_sub_T (X : CyclicAb) (n : Nat) :
    abComp (cyclicNorm X n) (abSub (abId (X.obj n)) (cyclicSignedT X n)) =
      abZero (X.obj n) (X.obj n) := by
  unfold cyclicNorm
  rw [abComp_sub, abComp_id]
  have hshift : abComp (abFinSum (n + 1) (fun j => abIter (cyclicSignedT X n) j.val))
      (cyclicSignedT X n) =
      abFinSum (n + 1) (fun j => abIter (cyclicSignedT X n) (j.val + 1)) := by
    rw [abFinSum_comp]
    apply abFinSum_ext; intro j
    exact (abIter_succ_right _ _).symm
  rw [hshift]
  have h1 := abFinSum_succ_first n (fun j => abIter (cyclicSignedT X n) j.val)
  have h2 : abFinSum (n + 1) (fun j => abIter (cyclicSignedT X n) (j.val + 1)) =
      abAdd (abFinSum n (fun j => abIter (cyclicSignedT X n) (j.val + 1)))
        (abIter (cyclicSignedT X n) (n + 1)) := rfl
  have h1' : abFinSum (n + 1) (fun j => abIter (cyclicSignedT X n) j.val) =
      abAdd (abId (X.obj n)) (abFinSum n (fun j => abIter (cyclicSignedT X n) (j.val + 1))) := h1
  rw [h1', h2, cyclic_T_pow]
  unfold abSub
  rw [abNeg_add, abAdd_comm (abId _) (abFinSum _ _), abAdd_add_comm,
    abAdd_neg_cancel, abAdd_neg_cancel, abAdd_zero]

private theorem cyclic_one_sub_T_comp_N (X : CyclicAb) (n : Nat) :
    abComp (abSub (abId (X.obj n)) (cyclicSignedT X n)) (cyclicNorm X n) =
      abZero (X.obj n) (X.obj n) := by
  unfold cyclicNorm
  rw [abSub_comp, abId_comp]
  have hshift : abComp (cyclicSignedT X n)
      (abFinSum (n + 1) (fun j => abIter (cyclicSignedT X n) j.val)) =
      abFinSum (n + 1) (fun j => abIter (cyclicSignedT X n) (j.val + 1)) := by
    rw [abComp_finSum]; rfl
  rw [hshift]
  have h1 := abFinSum_succ_first n (fun j => abIter (cyclicSignedT X n) j.val)
  have h2 : abFinSum (n + 1) (fun j => abIter (cyclicSignedT X n) (j.val + 1)) =
      abAdd (abFinSum n (fun j => abIter (cyclicSignedT X n) (j.val + 1)))
        (abIter (cyclicSignedT X n) (n + 1)) := rfl
  have h1' : abFinSum (n + 1) (fun j => abIter (cyclicSignedT X n) j.val) =
      abAdd (abId (X.obj n)) (abFinSum n (fun j => abIter (cyclicSignedT X n) (j.val + 1))) := h1
  rw [h1', h2, cyclic_T_pow]
  unfold abSub
  rw [abNeg_add, abAdd_comm (abId _) (abFinSum _ _), abAdd_add_comm,
    abAdd_neg_cancel, abAdd_neg_cancel, abAdd_zero]

private theorem cyclic_B_sq (X : CyclicAb) (n : Nat) :
    abComp (cyclicConnes X (n + 1)) (cyclicConnes X n) =
      abZero (X.obj n) (X.obj (n + 2)) := by
  unfold cyclicConnes
  rw [abComp_assoc, abComp_assoc (cyclicExtraS X (n + 1)),
    ← abComp_assoc (cyclicNorm X (n + 1)), cyclic_N_comp_one_sub_T,
    abZero_comp, abComp_zero, abComp_zero]

/-- Acyclic bar differential `b'_n = ∑_{i=0}^n (-1)^i d_i`. -/
private def cyclicBdryPrime (X : CyclicAb) (n : Nat) : AbHom (X.obj (n + 1)) (X.obj n) :=
  abFinSum (n + 1) (fun i => abSign i.val (X.d n i.castSucc))

private theorem cyclic_b_eq_bPrime_add_last (X : CyclicAb) (n : Nat) :
    cyclicBdry X n = abAdd (cyclicBdryPrime X n)
      (abSign (n + 1) (X.d n ⟨n + 1, Nat.lt_succ_self _⟩)) := rfl

private theorem cyclic_b_comp_one_sub_T (X : CyclicAb) (n : Nat) :
    abComp (cyclicBdry X n) (abSub (abId (X.obj (n + 1))) (cyclicSignedT X (n + 1))) =
      abComp (abSub (abId (X.obj n)) (cyclicSignedT X n)) (cyclicBdryPrime X n) := by
  rw [abComp_sub, abComp_id, abSub_comp, abId_comp]
  have hbT : abComp (cyclicBdry X n) (cyclicSignedT X (n + 1)) =
      abAdd (abSign (n + 1) (X.d n ⟨n + 1, Nat.lt_succ_self _⟩))
        (abComp (cyclicSignedT X n) (cyclicBdryPrime X n)) := by
    unfold cyclicBdry cyclicSignedT cyclicBdryPrime
    rw [abFinSum_succ_first, abAdd_comp, abComp_sign, abSign_zero, X.d_zero_t]
    congr 1
    rw [abFinSum_comp, abComp_finSum]
    apply abFinSum_ext; intro i
    have hd := X.d_succ_t n i
    change abComp (X.d n i.succ) (X.t (n + 1)) = abComp (X.t n) (X.d n i.castSucc) at hd
    rw [abSign_comp, abComp_sign, hd, ← abSign_add, abSign_comp, abComp_sign, ← abSign_add]
    have hpar : (i.succ.val + (n + 1)) % 2 = (n + i.val) % 2 := by simp [Fin.val_succ]; omega
    unfold abSign; rw [hpar]
  rw [hbT, cyclic_b_eq_bPrime_add_last]
  unfold abSub
  rw [abNeg_add, abAdd_comm (cyclicBdryPrime X n), abAdd_add_comm, abAdd_neg_cancel, abZero_add]

private theorem cyclic_d_succ_signedT (X : CyclicAb) (n : Nat) (i : Fin (n + 2)) (hpos : 0 < i.val) :
    abComp (abSign i.val (X.d n i)) (cyclicSignedT X (n + 1)) =
      abComp (cyclicSignedT X n) (abSign (i.val - 1) (X.d n ⟨i.val - 1, by omega⟩)) := by
  rcases i with ⟨iv, hilt⟩
  cases iv with
  | zero => exact False.elim (Nat.not_lt_zero 0 hpos)
  | succ m =>
    have hm : m < n + 1 := Nat.lt_of_succ_lt_succ hilt
    unfold cyclicSignedT
    rw [abSign_comp, abComp_sign, X.d_succ_t n ⟨m, hm⟩, ← abSign_add, abSign_comp, abComp_sign, ← abSign_add]
    have hpar : (m + 1 + (n + 1)) % 2 = (n + m) % 2 := by omega
    unfold abSign; rw [hpar]; rfl

private theorem cyclic_d_comp_T_iter (X : CyclicAb) (n : Nat) :
    ∀ (k : Nat) (i : Fin (n + 2)),
      abComp (abSign i.val (X.d n i)) (abIter (cyclicSignedT X (n + 1)) k) =
        if h : k ≤ i.val then
          abComp (abIter (cyclicSignedT X n) k)
            (abSign (i.val - k) (X.d n ⟨i.val - k, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩))
        else if h2 : k ≤ n + 1 then
          abComp (abIter (cyclicSignedT X n) (k - 1))
            (abSign (n + 2 - k + i.val)
              (X.d n ⟨n + 2 - k + i.val, by omega⟩))
        else abComp (abSign i.val (X.d n i)) (abIter (cyclicSignedT X (n + 1)) k) := by
  intro k
  induction k with
  | zero =>
    intro i
    simp only [abIter_zero, abComp_id, abId_comp, Nat.zero_le, ↓reduceDIte, Nat.sub_zero]
  | succ k ih =>
    intro i
    by_cases hle : k + 1 ≤ i.val
    · rw [dif_pos hle]
      have hpos : 0 < i.val := by omega
      rw [abIter_succ, ← abComp_assoc, cyclic_d_succ_signedT X n i hpos, abComp_assoc,
        ih ⟨i.val - 1, by omega⟩]
      have hk1 : k ≤ i.val - 1 := by omega
      rw [dif_pos hk1, ← abComp_assoc, ← abIter_succ]
      have hsub : i.val - 1 - k = i.val - (k + 1) := by omega
      simp only [hsub]
    · rw [dif_neg hle]
      by_cases hkn : k + 1 ≤ n + 1
      · rw [dif_pos hkn]
        rcases i with ⟨iv, hilt⟩
        cases iv with
        | zero =>
          rw [abIter_succ, ← abComp_assoc]
          have hd0 : abComp (abSign 0 (X.d n ⟨0, hilt⟩)) (cyclicSignedT X (n + 1)) =
              abSign (n + 1) (X.d n ⟨n + 1, Nat.lt_succ_self _⟩) := by
            unfold cyclicSignedT
            rw [abSign_zero, abComp_sign, X.d_zero_t]
          rw [hd0, ih ⟨n + 1, Nat.lt_succ_self _⟩]
          have hkn' : k ≤ n + 1 := by omega
          rw [dif_pos hkn']
          have h1 : k + 1 - 1 = k := Nat.add_sub_cancel k 1
          have h2 : n + 1 - k = n + 2 - (k + 1) + 0 := by omega
          simp only [h1, h2]
        | succ m =>
          have hpos : 0 < m + 1 := Nat.zero_lt_succ m
          rw [abIter_succ, ← abComp_assoc, cyclic_d_succ_signedT X n ⟨m + 1, hilt⟩ hpos,
            abComp_assoc]
          change abComp (cyclicSignedT X n) (abComp (abSign m (X.d n ⟨m, by omega⟩)) (abIter (cyclicSignedT X (n + 1)) k)) = _
          rw [ih ⟨m, by omega⟩]
          have hnk : ¬ k ≤ m := by dsimp at hle; omega
          have hkn' : k ≤ n + 1 := by omega
          rw [dif_neg hnk, dif_pos hkn', ← abComp_assoc]
          have hiter : abComp (cyclicSignedT X n) (abIter (cyclicSignedT X n) (k - 1)) =
              abIter (cyclicSignedT X n) (k + 1 - 1) := by
            rw [← abIter_succ]; congr 1; omega
          rw [hiter]
          have hidx : n + 2 - k + m = n + 2 - (k + 1) + (m + 1) := by omega
          simp only [hidx]
      · rw [dif_neg hkn]

private theorem abFinSum_congr {A B : Ab} {m n : Nat} (h : m = n)
    (g₁ : Fin m → AbHom A B) (g₂ : Fin n → AbHom A B)
    (heq : ∀ (i : Fin m), g₁ i = g₂ ⟨i.val, h ▸ i.isLt⟩) :
    abFinSum m g₁ = abFinSum n g₂ := by
  subst h; exact abFinSum_ext heq

private theorem abFinSum_split_at {A B : Ab} (m k : Nat) (hk : k ≤ m) (g : Fin m → AbHom A B) :
    abFinSum m g =
      abAdd
        (abFinSum k (fun i => g ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩))
        (abFinSum (m - k) (fun i => g ⟨k + i.val, by omega⟩)) := by
  induction m with
  | zero =>
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0; simp [abFinSum, abAdd_zero]
  | succ m ih =>
    by_cases hkm : k ≤ m
    · have hsub : m + 1 - k = (m - k) + 1 := Nat.succ_sub hkm
      have hcast := abFinSum_congr hsub
        (fun i => g ⟨k + i.val, by omega⟩)
        (fun i => g ⟨k + i.val, by omega⟩)
        (fun i => rfl)
      rw [hcast]
      change abAdd (abFinSum m (fun i => g i.castSucc)) (g ⟨m, Nat.lt_succ_self m⟩) =
        abAdd (abFinSum k (fun i => g ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩))
          (abAdd (abFinSum (m - k) (fun i => g ⟨k + i.val, by omega⟩))
            (g ⟨k + (m - k), by omega⟩))
      rw [ih hkm (fun i => g i.castSucc), abAdd_assoc]
      congr 1; congr 1; exact congrArg g (Fin.ext (by dsimp; omega))
    · have hkeq : k = m + 1 := by omega
      subst hkeq
      have hcast := abFinSum_congr (Nat.sub_self (m + 1))
        (fun i => g ⟨m + 1 + i.val, by omega⟩)
        (fun i => abZero A B)
        (fun i => False.elim (Nat.not_lt_zero i.val (by omega)))
      rw [hcast, abFinSum, abAdd_zero]

private theorem cyclic_bPrime_comp_N (X : CyclicAb) (n : Nat) :
    abComp (cyclicBdryPrime X n) (cyclicNorm X (n + 1)) =
      abComp (cyclicNorm X n) (cyclicBdry X n) := by
  unfold cyclicBdryPrime cyclicNorm cyclicBdry
  rw [abComp_finSum, abFinSum_comp]
  have hL : abFinSum (n + 2) (fun k => abComp (abFinSum (n + 1) (fun r => abSign r.val (X.d n r.castSucc)))
      (abIter (cyclicSignedT X (n + 1)) k.val)) =
    abFinSum (n + 2) (fun k =>
      abAdd
        (abFinSum k.val (fun r =>
          abComp (abIter (cyclicSignedT X n) (k.val - 1))
            (abSign (n + 2 - k.val + r.val) (X.d n ⟨n + 2 - k.val + r.val, by omega⟩))))
        (abFinSum (n + 1 - k.val) (fun s =>
          abComp (abIter (cyclicSignedT X n) k.val)
            (abSign s.val (X.d n ⟨s.val, by omega⟩))))) := by
    apply abFinSum_ext; intro k
    rw [abFinSum_comp]
    by_cases hk : k.val ≤ n + 1
    · rw [abFinSum_split_at (n + 1) k.val hk]
      congr 1
      · apply abFinSum_ext; intro r
        have h := cyclic_d_comp_T_iter X n k.val ⟨r.val, by omega⟩
        have hnot : ¬ k.val ≤ r.val := by omega
        rw [dif_neg hnot, dif_pos hk] at h
        exact h
      · apply abFinSum_ext; intro s
        have h := cyclic_d_comp_T_iter X n k.val ⟨k.val + s.val, by omega⟩
        have hle : k.val ≤ k.val + s.val := Nat.le_add_right _ _
        rw [dif_pos hle] at h
        have hsub : k.val + s.val - k.val = s.val := Nat.add_sub_cancel_left k.val s.val
        simp only [hsub] at h
        exact h
    · omega
  rw [hL, abFinSum_add]
  have hPart1 :
      abFinSum (n + 2) (fun k => abFinSum k.val (fun r =>
        abComp (abIter (cyclicSignedT X n) (k.val - 1))
          (abSign (n + 2 - k.val + r.val) (X.d n ⟨n + 2 - k.val + r.val, by omega⟩)))) =
      abFinSum (n + 1) (fun j => abFinSum (j.val + 1) (fun r =>
        abComp (abIter (cyclicSignedT X n) j.val)
          (abSign (n + 1 - j.val + r.val) (X.d n ⟨n + 1 - j.val + r.val, by omega⟩)))) := by
    rw [abFinSum_succ_first]
    change abAdd (abZero _ _) _ = _
    rw [abZero_add]
    apply abFinSum_ext; intro j
    apply abFinSum_ext; intro r
    have h1 : j.val + 1 - 1 = j.val := Nat.add_sub_cancel j.val 1
    have h2 : n + 2 - (j.val + 1) + r.val = n + 1 - j.val + r.val := by omega
    simp only [Fin.val_succ, h1, h2]
  have hPart2 :
      abFinSum (n + 2) (fun k => abFinSum (n + 1 - k.val) (fun s =>
        abComp (abIter (cyclicSignedT X n) k.val)
          (abSign s.val (X.d n ⟨s.val, by omega⟩)))) =
      abFinSum (n + 1) (fun j => abFinSum (n + 1 - j.val) (fun s =>
        abComp (abIter (cyclicSignedT X n) j.val)
          (abSign s.val (X.d n ⟨s.val, by omega⟩)))) := by
    change abAdd (abFinSum (n + 1) (fun j => abFinSum (n + 1 - j.val) (fun s =>
      abComp (abIter (cyclicSignedT X n) j.val) (abSign s.val (X.d n ⟨s.val, by omega⟩)))))
      (abFinSum (n + 1 - (n + 1)) _) = _
    have h0 : abFinSum (n + 1 - (n + 1)) (fun s =>
        abComp (abIter (cyclicSignedT X n) (n + 1)) (abSign s.val (X.d n ⟨s.val, by omega⟩))) =
        abZero _ _ := by
      exact abFinSum_congr (Nat.sub_self (n + 1)) _ (fun _ => abZero _ _)
        (fun i => False.elim (Nat.not_lt_zero i.val (by omega)))
    rw [h0, abAdd_zero]
  rw [hPart1, hPart2, ← abFinSum_add]
  apply abFinSum_ext; intro j
  rw [abComp_finSum, abAdd_comm]
  have hsplit := abFinSum_split_at (n + 2) (n + 1 - j.val) (by omega)
    (fun i => abComp (abIter (cyclicSignedT X n) j.val) (abSign i.val (X.d n i)))
  rw [hsplit]
  congr 1
  exact abFinSum_congr (by omega) _ _ (fun _ => rfl)

private theorem cyclic_bPrime_zero_sNeg (X : CyclicAb) :
    abComp (cyclicBdryPrime X 0) (cyclicExtraS X 0) = abId (X.obj 0) := by
  unfold cyclicBdryPrime cyclicExtraS
  simp only [abFinSum, abZero_add, abSign_zero]
  have h0 : (⟨0, Nat.zero_lt_succ 0⟩ : Fin 1).castSucc = ⟨0, Nat.zero_lt_succ 1⟩ := rfl
  rw [h0, ← abComp_assoc, X.d_zero_t, X.d_s_succ 0 ⟨0, Nat.zero_lt_succ 0⟩]

private theorem cyclic_bPrime_sNeg_add (X : CyclicAb) (n : Nat) :
    abAdd (abComp (cyclicBdryPrime X (n + 1)) (cyclicExtraS X (n + 1)))
      (abComp (cyclicExtraS X n) (cyclicBdryPrime X n)) = abId (X.obj (n + 1)) := by
  unfold cyclicBdryPrime cyclicExtraS
  rw [abFinSum_succ_first, abAdd_comp, ← abComp_assoc, abSign_zero]
  have h0 : (⟨0, Nat.zero_lt_succ (n + 1)⟩ : Fin (n + 2)).castSucc = ⟨0, Nat.zero_lt_succ (n + 2)⟩ := rfl
  rw [h0, X.d_zero_t, X.d_s_succ (n + 1) ⟨n + 1, Nat.lt_succ_self _⟩]
  rw [abAdd_assoc]
  have hcancel :
      abAdd
        (abComp (abFinSum (n + 1) (fun i => abSign (i.val + 1) (X.d (n + 1) i.succ.castSucc)))
          (abComp (X.t (n + 2)) (X.s (n + 1) ⟨n + 1, Nat.lt_succ_self _⟩)))
        (abComp (abComp (X.t (n + 1)) (X.s n ⟨n, Nat.lt_succ_self _⟩))
          (abFinSum (n + 1) (fun i => abSign i.val (X.d n i.castSucc)))) =
      abZero (X.obj (n + 1)) (X.obj (n + 1)) := by
    rw [abFinSum_comp, abComp_finSum, ← abFinSum_add]
    have hterm : ∀ i : Fin (n + 1),
        abAdd
          (abComp (abSign (i.val + 1) (X.d (n + 1) i.succ.castSucc))
            (abComp (X.t (n + 2)) (X.s (n + 1) ⟨n + 1, Nat.lt_succ_self _⟩)))
          (abComp (abComp (X.t (n + 1)) (X.s n ⟨n, Nat.lt_succ_self _⟩))
            (abSign i.val (X.d n i.castSucc))) =
        abZero (X.obj (n + 1)) (X.obj (n + 1)) := by
      intro i
      have hdt := X.d_succ_t (n + 1) i.castSucc
      change abComp (X.d (n + 1) i.succ.castSucc) (X.t (n + 2)) = abComp (X.t (n + 1)) (X.d (n + 1) i.castSucc.castSucc) at hdt
      rw [← abComp_assoc, abSign_comp, hdt, abComp_sign, abSign_comp, abComp_assoc,
        X.d_s_lt (n + 1) i.castSucc.castSucc ⟨n + 1, Nat.lt_succ_self _⟩ i.isLt]
      dsimp only
      rw [← abComp_assoc, abSign_succ]
      have h1 : abComp (abComp (X.t (n + 1)) (X.s n ⟨n + 1 - 1, Nat.lt_of_succ_lt_succ ((Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)).symm ▸ (Nat.lt_succ_self (n + 1)))⟩)) (X.d n ⟨i.castSucc.castSucc.val, Nat.lt_trans i.isLt (Nat.lt_succ_self (n + 1))⟩) = abComp (abComp (X.t (n + 1)) (X.s n ⟨n, Nat.lt_succ_self n⟩)) (X.d n i.castSucc) := rfl
      rw [h1, abNeg_add_cancel]
    rw [abFinSum_ext hterm, abFinSum_zero]
  change abAdd (abId (X.obj (n + 1))) (abAdd (abComp (abFinSum (n + 1) (fun i => abSign (i.val + 1) (X.d (n + 1) i.succ.castSucc))) (abComp (X.t (n + 2)) (X.s (n + 1) ⟨n + 1, Nat.lt_succ_self _⟩))) (abComp (abComp (X.t (n + 1)) (X.s n ⟨n, Nat.lt_succ_self _⟩)) (abFinSum (n + 1) (fun i => abSign i.val (X.d n i.castSucc))))) = abId (X.obj (n + 1))
  rw [hcancel, abAdd_zero]

private theorem cyclic_isMixedOps (X : CyclicAb) :
    IsMixedOps X.obj (cyclicBdry X) (cyclicConnes X) := by
  refine ⟨cyclic_b_sq X, cyclic_B_sq X, ?_, ?_⟩
  · unfold cyclicConnes
    rw [← abComp_assoc, cyclic_b_comp_one_sub_T, abComp_assoc, ← abComp_assoc (cyclicBdryPrime X 0),
      cyclic_bPrime_zero_sNeg, abId_comp, cyclic_one_sub_T_comp_N]
  · intro n
    unfold cyclicConnes
    rw [← abComp_assoc (cyclicBdry X (n + 1)), cyclic_b_comp_one_sub_T, abComp_assoc,
      abComp_assoc (abSub _ _), abComp_assoc (cyclicExtraS X n),
      ← cyclic_bPrime_comp_N, ← abComp_assoc (cyclicExtraS X n),
      ← abComp_add, ← abComp_assoc (cyclicBdryPrime X (n + 1)), ← abAdd_comp, cyclic_bPrime_sNeg_add, abId_comp,
      cyclic_one_sub_T_comp_N]

/-- Diagonal cyclic abelian group `X ⊗ Y`. -/
private def diagCyclic (X Y : CyclicAb) : CyclicAb where
  obj := diagObj X Y
  d := diagD X Y
  s := diagS X Y
  t := diagT X Y
  d_d n i j hij := by
    unfold diagD diagObj
    rw [abTensorMap_comp, abTensorMap_comp, X.d_d n i j hij, Y.d_d n i j hij]
  s_s n i j hij := by
    unfold diagS diagObj; rw [abTensorMap_comp, abTensorMap_comp, X.s_s n i j hij, Y.s_s n i j hij]
  d_s_lt n i j hij := by
    unfold diagD diagS diagObj
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero i.val (Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ j.isLt)))
    | succ m =>
      dsimp only
      rw [abTensorMap_comp, abTensorMap_comp, X.d_s_lt (m + 1) i j hij, Y.d_s_lt (m + 1) i j hij]
  d_s_eq n j := by
    unfold diagD diagS diagObj
    rw [abTensorMap_comp, X.d_s_eq n j, Y.d_s_eq n j, abTensorMap_id]
  d_s_succ n j := by
    unfold diagD diagS diagObj
    rw [abTensorMap_comp, X.d_s_succ n j, Y.d_s_succ n j, abTensorMap_id]
  d_s_gt n i j hij := by
    unfold diagD diagS diagObj
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero j.val (Nat.lt_of_succ_lt_succ (Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ i.isLt))))
    | succ m =>
      dsimp only
      rw [abTensorMap_comp, abTensorMap_comp, X.d_s_gt (m + 1) i j hij, Y.d_s_gt (m + 1) i j hij]
  t_pow n := by
    unfold diagT diagObj
    rw [abTensorMap_iter, X.t_pow n, Y.t_pow n, abTensorMap_id]
  d_zero_t n := by
    unfold diagD diagT diagObj
    rw [abTensorMap_comp, X.d_zero_t n, Y.d_zero_t n]
  d_succ_t n i := by
    unfold diagD diagT diagObj
    rw [abTensorMap_comp, abTensorMap_comp, X.d_succ_t n i, Y.d_succ_t n i]
  s_zero_t n := by
    unfold diagS diagT diagObj
    rw [abTensorMap_comp, abTensorMap_comp, abTensorMap_comp, X.s_zero_t n, Y.s_zero_t n]
  s_succ_t n i := by
    unfold diagS diagT diagObj
    rw [abTensorMap_comp, abTensorMap_comp, X.s_succ_t n i, Y.s_succ_t n i]

private theorem diag_isMixedOps (X Y : CyclicAb) :
    IsMixedOps (diagObj X Y) (diagBdry X Y) (diagConnes X Y) :=
  cyclic_isMixedOps (diagCyclic X Y)

private theorem abSign_eq_neg_pred {A B : Ab} {k : Nat} (hk : k ≠ 0) (f : AbHom A B) :
    abSign k f = abNeg (abSign (k - 1) f) := by
  have h : k = (k - 1) + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)).symm
  exact (congrArg (fun m => abSign m f) h).trans (abSign_succ (k - 1) f)

private theorem mixed_bB_add_Bb_cast (Y : CyclicAb) {q q' : Nat} (hq : q' = q + 1) :
    abAdd (abComp (cyclicBdry Y q') (cyclicConnes Y q'))
      (abComp (abCast (F := Y.obj) hq.symm)
        (abComp (cyclicConnes Y q) (abComp (cyclicBdry Y q) (abCast (F := Y.obj) hq)))) =
    abZero (Y.obj q') (Y.obj q') := by
  subst hq
  rw [abCast_rfl, abId_comp, abComp_id]
  exact (cyclic_isMixedOps Y).2.2.2 q

private theorem mixed_bB_zero_cast (Y : CyclicAb) {q : Nat} (hq : q = 0) :
    abComp (cyclicBdry Y q) (cyclicConnes Y q) = abZero (Y.obj q) (Y.obj q) := by
  subst hq
  exact (cyclic_isMixedOps Y).2.2.1

private theorem tot_hom_ext {A : Ab} {X Y : CyclicAb} {n : Nat}
    {f g : AbHom A (totObj X Y n)}
    (h : ∀ p : Fin (n + 1), abComp (totProj X Y n p) f = abComp (totProj X Y n p) g) :
    f = g := by
  apply AbHom.ext; intro a; apply funext; intro p
  exact congrArg (fun u => u.toFun a) (h p)

private theorem totProj_totMk {A : Ab} (X Y : CyclicAb) (n : Nat)
    (f : (p : Fin (n + 1)) → AbHom A (AbTensor (X.obj p.val) (Y.obj (n - p.val))))
    (p : Fin (n + 1)) :
    abComp (totProj X Y n p) (totMk X Y n f) = f p := by
  apply AbHom.ext; intro _; rfl

private theorem totProj_comp_add {A : Ab} (X Y : CyclicAb) (n : Nat) (p : Fin (n + 1))
    (f g : AbHom A (totObj X Y n)) :
    abComp (totProj X Y n p) (abAdd f g) =
      abAdd (abComp (totProj X Y n p) f) (abComp (totProj X Y n p) g) :=
  abComp_add _ _ _

private theorem totProj_comp_zero {A : Ab} (X Y : CyclicAb) (n : Nat) (p : Fin (n + 1)) :
    abComp (totProj X Y n p) (abZero A (totObj X Y n)) = abZero A _ :=
  abComp_zero _

private theorem abCast_nat_comp {F : Nat → Ab} {k m n : Nat} (h₁ : k = m) (h₂ : m = n) :
    abComp (abCast (F := F) h₂) (abCast (F := F) h₁) = abCast (F := F) (h₁.trans h₂) :=
  abCast_trans h₁ h₂

private theorem abCast_natural {F : Nat → Ab} (op : (k : Nat) → AbHom (F (k + 1)) (F k))
    {m n : Nat} (h : m = n) :
    abComp (abCast (F := F) h) (op m) = abComp (op n) (abCast (F := F) (congrArg (· + 1) h)) := by
  subst h; rw [abCast_rfl, abCast_rfl, abId_comp, abComp_id]

private theorem abCast_natural_up {F : Nat → Ab} (op : (k : Nat) → AbHom (F k) (F (k + 1)))
    {m n : Nat} (h : m = n) :
    abComp (abCast (F := F) (congrArg (· + 1) h)) (op m) = abComp (op n) (abCast (F := F) h) := by
  subst h; rw [abCast_rfl, abCast_rfl, abId_comp, abComp_id]

private theorem tot_b_sq (X Y : CyclicAb) (n : Nat) :
    abComp (totBdry X Y n) (totBdry X Y (n + 1)) = abZero (totObj X Y (n + 2)) (totObj X Y n) := by
  apply tot_hom_ext; intro p
  rw [totProj_comp_zero, ← abComp_assoc]
  unfold totBdry
  rw [totProj_totMk, abAdd_comp, abComp_assoc, abComp_assoc,
    totProj_totMk, totProj_totMk, abComp_add, abComp_add]
  have hXX :
      abComp (abTensorMap (cyclicBdry X p.val) (abCast (F := Y.obj) (Nat.succ_sub_succ_eq_sub n p.val)))
        (abComp (abTensorMap (cyclicBdry X (p.val + 1)) (abCast (F := Y.obj) (Nat.succ_sub_succ_eq_sub (n + 1) (p.val + 1))))
          (totProj X Y (n + 2) ⟨p.val + 2, Nat.succ_lt_succ (Nat.succ_lt_succ p.isLt)⟩)) =
      abZero (totObj X Y (n + 2)) _ := by
    rw [← abComp_assoc, abTensorMap_comp, cyclic_b_sq X p.val, abTensorMap_zero_left, abZero_comp]
  have hYY :
      abComp (abSign p.val (abTensorMap (abId (X.obj p.val))
          (abComp (cyclicBdry Y (n - p.val)) (abCast (F := Y.obj) (Nat.succ_sub (Nat.le_of_lt_succ p.isLt))))))
        (abComp (abSign p.val (abTensorMap (abId (X.obj p.val))
            (abComp (cyclicBdry Y (n + 1 - p.val)) (abCast (F := Y.obj) (Nat.succ_sub (Nat.le_of_lt_succ (Nat.lt_trans p.isLt (Nat.lt_succ_self _))))))))
          (totProj X Y (n + 2) ⟨p.val, Nat.lt_trans p.isLt (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _))⟩)) =
      abZero (totObj X Y (n + 2)) _ := by
    rw [← abComp_assoc, abSign_comp, abComp_sign, ← abSign_add, abTensorMap_comp, abComp_assoc]
    have hq : n + 1 - p.val = (n - p.val) + 1 := Nat.succ_sub (Nat.le_of_lt_succ p.isLt)
    rw [← abComp_assoc (abCast (F := Y.obj) hq), abCast_natural (cyclicBdry Y) hq,
      abComp_assoc, ← abComp_assoc (cyclicBdry Y (n - p.val)), cyclic_b_sq Y (n - p.val),
      abZero_comp, abTensorMap_zero_right, abSign_zero_hom, abZero_comp]
  rw [hXX, abZero_add, hYY, abAdd_zero]
  rw [← abComp_assoc, ← abComp_assoc, abComp_sign, abSign_comp, abSign_comp,
    abTensorMap_comp, abTensorMap_comp, abComp_id, abId_comp, abSign_succ]
  have hq1 : n + 1 - (p.val + 1) = n - p.val := Nat.succ_sub_succ_eq_sub n p.val
  have hYeq :
      abComp (abCast (F := Y.obj) hq1)
        (abComp (cyclicBdry Y (n + 1 - (p.val + 1)))
          (abCast (F := Y.obj) (Nat.succ_sub (Nat.le_of_lt_succ (Nat.succ_lt_succ p.isLt))))) =
      abComp (abComp (cyclicBdry Y (n - p.val)) (abCast (F := Y.obj) (Nat.succ_sub (Nat.le_of_lt_succ p.isLt))))
        (abCast (F := Y.obj) (Nat.succ_sub_succ_eq_sub (n + 1) p.val)) := by
    rw [← abComp_assoc, abCast_natural (cyclicBdry Y) hq1, abComp_assoc, abComp_assoc,
      abCast_nat_comp, abCast_nat_comp]
  rw [hYeq]
  rw [abSign_comp, abNeg_add_cancel]

private theorem totConnes_proj_eq (X Y : CyclicAb) (n : Nat) (p : Fin (n + 2)) :
    abComp (totProj X Y (n + 1) p) (totConnes X Y n) =
      abAdd
        (if hp : p.val = 0 then abZero _ _ else
          abComp (abTensorMap (abComp (abCast (F := X.obj) (Nat.sub_add_cancel (Nat.pos_of_ne_zero hp))) (cyclicConnes X (p.val - 1)))
            (abCast (F := Y.obj) ((Nat.succ_sub_succ_eq_sub n (p.val - 1)).symm.trans (congrArg (n + 1 - ·) (Nat.sub_add_cancel (Nat.pos_of_ne_zero hp))))))
            (totProj X Y n ⟨p.val - 1, Nat.lt_of_succ_lt_succ (Eq.mp (congrArg (· < n + 2) (Nat.sub_add_cancel (Nat.pos_of_ne_zero hp)).symm) p.isLt)⟩))
        (if hp : p.val < n + 1 then
          abComp (abSign p.val (abTensorMap (abId (X.obj p.val))
            (abComp (abCast (F := Y.obj) (Nat.succ_sub (Nat.le_of_lt_succ hp)).symm) (cyclicConnes Y (n - p.val)))))
            (totProj X Y n ⟨p.val, hp⟩)
        else abZero _ _) :=
  totProj_totMk X Y (n + 1) _ p

private theorem totBdry_proj_eq (X Y : CyclicAb) (n : Nat) (p : Fin (n + 1)) :
    abComp (totProj X Y n p) (totBdry X Y n) =
      abAdd
        (abComp (abTensorMap (cyclicBdry X p.val) (abCast (F := Y.obj) (Nat.succ_sub_succ_eq_sub n p.val)))
          (totProj X Y (n + 1) ⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩))
        (abComp
          (abSign p.val (abTensorMap (abId (X.obj p.val))
            (abComp (cyclicBdry Y (n - p.val)) (abCast (F := Y.obj) (Nat.succ_sub (Nat.le_of_lt_succ p.isLt))))))
          (totProj X Y (n + 1) ⟨p.val, Nat.lt_trans p.isLt (Nat.lt_succ_self _)⟩)) :=
  totProj_totMk X Y n _ p

private theorem tot_B_sq (X Y : CyclicAb) (n : Nat) :
    abComp (totConnes X Y (n + 1)) (totConnes X Y n) = abZero (totObj X Y n) (totObj X Y (n + 2)) := by
  apply tot_hom_ext; intro p
  rw [totProj_comp_zero, ← abComp_assoc, totConnes_proj_eq, abAdd_comp]
  have hL :
      abComp (if hp : p.val = 0 then abZero _ _ else
        abComp (abTensorMap (abComp (abCast (F := X.obj) (Nat.sub_add_cancel (Nat.pos_of_ne_zero hp))) (cyclicConnes X (p.val - 1)))
          (abCast (F := Y.obj) ((Nat.succ_sub_succ_eq_sub (n + 1) (p.val - 1)).symm.trans (congrArg (n + 2 - ·) (Nat.sub_add_cancel (Nat.pos_of_ne_zero hp))))))
          (totProj X Y (n + 1) ⟨p.val - 1, Nat.lt_of_succ_lt_succ (Eq.mp (congrArg (· < n + 3) (Nat.sub_add_cancel (Nat.pos_of_ne_zero hp)).symm) p.isLt)⟩))
        (totConnes X Y n) =
      if hp : p.val = 0 then abZero _ _
      else if hp2 : p.val - 1 < n + 1 then
        abComp (abSign (p.val - 1) (abTensorMap (abComp (abCast (F := X.obj) (Nat.sub_add_cancel (Nat.pos_of_ne_zero hp))) (cyclicConnes X (p.val - 1)))
          (abComp (abCast (F := Y.obj) (by omega : (n - (p.val - 1)) + 1 = n + 2 - p.val)) (cyclicConnes Y (n - (p.val - 1))))))
          (totProj X Y n ⟨p.val - 1, hp2⟩)
      else abZero _ _ := by
    by_cases hp : p.val = 0
    · rw [dif_pos hp, dif_pos hp, abZero_comp]
    · rw [dif_neg hp, dif_neg hp, abComp_assoc, totConnes_proj_eq, abComp_add]
      have hXX :
          abComp (abTensorMap (abComp (abCast (F := X.obj) (Nat.sub_add_cancel (Nat.pos_of_ne_zero hp))) (cyclicConnes X (p.val - 1)))
            (abCast (F := Y.obj) ((Nat.succ_sub_succ_eq_sub (n + 1) (p.val - 1)).symm.trans (congrArg (n + 2 - ·) (Nat.sub_add_cancel (Nat.pos_of_ne_zero hp))))))
            (if hp1 : p.val - 1 = 0 then abZero _ _ else
              abComp (abTensorMap (abComp (abCast (F := X.obj) (Nat.sub_add_cancel (Nat.pos_of_ne_zero hp1))) (cyclicConnes X (p.val - 1 - 1)))
                (abCast (F := Y.obj) ((Nat.succ_sub_succ_eq_sub n (p.val - 1 - 1)).symm.trans (congrArg (n + 1 - ·) (Nat.sub_add_cancel (Nat.pos_of_ne_zero hp1))))))
                (totProj X Y n ⟨p.val - 1 - 1, Nat.lt_of_succ_lt_succ (Eq.mp (congrArg (· < n + 2) (Nat.sub_add_cancel (Nat.pos_of_ne_zero hp1)).symm) (Nat.lt_of_succ_lt_succ (Eq.mp (congrArg (· < n + 3) (Nat.sub_add_cancel (Nat.pos_of_ne_zero hp)).symm) p.isLt)))⟩)) = abZero _ _ := by
        by_cases hp1 : p.val - 1 = 0
        · rw [dif_pos hp1, abComp_zero]
        · rw [dif_neg hp1, ← abComp_assoc, abTensorMap_comp, abComp_assoc (abCast (F := X.obj) _),
            ← abComp_assoc (cyclicConnes X (p.val - 1)),
            ← abCast_natural_up (cyclicConnes X) (Nat.sub_add_cancel (Nat.pos_of_ne_zero hp1)),
            abComp_assoc (abCast (F := X.obj) _), cyclic_B_sq, abComp_zero, abComp_zero,
            abTensorMap_zero_left, abZero_comp]
      rw [hXX, abZero_add]
      by_cases hp2 : p.val - 1 < n + 1
      · rw [dif_pos hp2, dif_pos hp2, ← abComp_assoc, abComp_sign, abTensorMap_comp, abComp_id,
          ← abComp_assoc (abCast (F := Y.obj) _), abCast_nat_comp]
      · rw [dif_neg hp2, dif_neg hp2, abComp_zero]
  have hR :
      abComp (if hp : p.val < n + 2 then
        abComp (abSign p.val (abTensorMap (abId (X.obj p.val))
          (abComp (abCast (F := Y.obj) (Nat.succ_sub (Nat.le_of_lt_succ hp)).symm) (cyclicConnes Y (n + 1 - p.val)))))
          (totProj X Y (n + 1) ⟨p.val, hp⟩)
      else abZero _ _)
        (totConnes X Y n) =
      if hp : p.val = 0 then abZero _ _
      else if hp2 : p.val - 1 < n + 1 then
        abComp (abSign p.val (abTensorMap (abComp (abCast (F := X.obj) (Nat.sub_add_cancel (Nat.pos_of_ne_zero hp))) (cyclicConnes X (p.val - 1)))
          (abComp (abCast (F := Y.obj) (by omega : (n - (p.val - 1)) + 1 = n + 2 - p.val)) (cyclicConnes Y (n - (p.val - 1))))))
          (totProj X Y n ⟨p.val - 1, hp2⟩)
      else abZero _ _ := by
    by_cases hlt : p.val < n + 2
    · rw [dif_pos hlt, abComp_assoc, totConnes_proj_eq, abComp_add]
      have hYY :
          abComp (abSign p.val (abTensorMap (abId (X.obj p.val))
            (abComp (abCast (F := Y.obj) (Nat.succ_sub (Nat.le_of_lt_succ hlt)).symm) (cyclicConnes Y (n + 1 - p.val)))))
            (if hp' : p.val < n + 1 then
              abComp (abSign p.val (abTensorMap (abId (X.obj p.val))
                (abComp (abCast (F := Y.obj) (Nat.succ_sub (Nat.le_of_lt_succ hp')).symm) (cyclicConnes Y (n - p.val)))))
                (totProj X Y n ⟨p.val, hp'⟩)
            else abZero _ _) = abZero _ _ := by
        by_cases hp' : p.val < n + 1
        · rw [dif_pos hp', ← abComp_assoc, abSign_comp, abComp_sign, ← abSign_add, abTensorMap_comp,
            abComp_assoc (abCast (F := Y.obj) _), ← abComp_assoc (cyclicConnes Y (n + 1 - p.val)),
            ← abCast_natural_up (cyclicConnes Y) (Nat.succ_sub (Nat.le_of_lt_succ hp')).symm,
            abComp_assoc (abCast (F := Y.obj) _), cyclic_B_sq, abComp_zero, abComp_zero,
            abTensorMap_zero_right, abSign_zero_hom, abZero_comp]
        · rw [dif_neg hp', abComp_zero]
      rw [hYY, abAdd_zero]
      by_cases hp0 : p.val = 0
      · rw [dif_pos hp0, dif_pos hp0, abComp_zero]
      · have hp2 : p.val - 1 < n + 1 := by omega
        rw [dif_neg hp0, dif_neg hp0, dif_pos hp2, ← abComp_assoc, abSign_comp, abTensorMap_comp, abId_comp,
          abComp_assoc (abCast (F := Y.obj) _),
          ← abCast_natural_up (cyclicConnes Y)
            ((Nat.succ_sub_succ_eq_sub n (p.val - 1)).symm.trans (congrArg (n + 1 - ·) (Nat.sub_add_cancel (Nat.pos_of_ne_zero hp0)))),
          ← abComp_assoc (abCast (F := Y.obj) _), abCast_nat_comp]
    · rw [dif_neg hlt, abZero_comp]
      have hp0 : p.val ≠ 0 := by omega
      have hnp2 : ¬ p.val - 1 < n + 1 := by omega
      rw [dif_neg hp0, dif_neg hnp2]
  rw [hL, hR]
  by_cases hp0 : p.val = 0
  · rw [dif_pos hp0, dif_pos hp0, abAdd_zero]
  · rw [dif_neg hp0, dif_neg hp0]
    by_cases hp2 : p.val - 1 < n + 1
    · rw [dif_pos hp2, dif_pos hp2, abSign_eq_neg_pred hp0, abNeg_comp, abAdd_neg_cancel]
    · rw [dif_neg hp2, dif_neg hp2, abAdd_zero]

private theorem tot_bB_zero (X Y : CyclicAb) :
    abComp (totBdry X Y 0) (totConnes X Y 0) = abZero (totObj X Y 0) (totObj X Y 0) := by
  apply tot_hom_ext; intro p
  have hp0 : p.val = 0 := Nat.lt_one_iff.mp p.isLt
  have hpeq : p = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext hp0
  subst hpeq
  rw [totProj_comp_zero, ← abComp_assoc, totBdry_proj_eq, abAdd_comp,
    abComp_assoc, abComp_assoc, totConnes_proj_eq, totConnes_proj_eq]
  dsimp only
  rw [dif_neg (Nat.succ_ne_zero 0), dif_neg (Nat.lt_irrefl 1), abAdd_zero,
    dif_pos rfl, dif_pos (Nat.zero_lt_succ 0), abZero_add,
    ← abComp_assoc, ← abComp_assoc, abSign_zero, abSign_zero,
    abTensorMap_comp, abTensorMap_comp, abComp_id, abCast_nat_comp]
  simp only [Nat.sub_zero, abCast_rfl, abId_comp, abComp_id]
  rw [(cyclic_isMixedOps X).2.2.1, (cyclic_isMixedOps Y).2.2.1,
    abTensorMap_zero_left, abTensorMap_zero_right, abZero_comp, abAdd_zero]

private theorem tot_bB_add_Bb (X Y : CyclicAb) (n : Nat) :
    abAdd (abComp (totBdry X Y (n + 1)) (totConnes X Y (n + 1)))
      (abComp (totConnes X Y n) (totBdry X Y n)) =
    abZero (totObj X Y (n + 1)) (totObj X Y (n + 1)) := by
  apply tot_hom_ext; intro p
  rw [totProj_comp_zero, totProj_comp_add, ← abComp_assoc, ← abComp_assoc,
    totBdry_proj_eq, totConnes_proj_eq, abAdd_comp, abAdd_comp,
    abComp_assoc, abComp_assoc, totConnes_proj_eq, totConnes_proj_eq]
  have h1L :
      abComp (abTensorMap (cyclicBdry X p.val) (abCast (F := Y.obj) (Nat.succ_sub_succ_eq_sub (n + 1) p.val)))
        (abAdd
          (if hp : p.val + 1 = 0 then abZero _ _ else
            abComp (abTensorMap (abComp (abCast (F := X.obj) (Nat.sub_add_cancel (Nat.pos_of_ne_zero hp))) (cyclicConnes X (p.val + 1 - 1)))
              (abCast (F := Y.obj) ((Nat.succ_sub_succ_eq_sub (n + 1) (p.val + 1 - 1)).symm.trans (congrArg (n + 2 - ·) (Nat.sub_add_cancel (Nat.pos_of_ne_zero hp))))))
              (totProj X Y (n + 1) ⟨p.val + 1 - 1, Nat.lt_of_succ_lt_succ (Eq.mp (congrArg (· < n + 3) (Nat.sub_add_cancel (Nat.pos_of_ne_zero hp)).symm) (Nat.succ_lt_succ p.isLt))⟩))
          (if hp : p.val + 1 < n + 2 then
            abComp (abSign (p.val + 1) (abTensorMap (abId (X.obj (p.val + 1)))
              (abComp (abCast (F := Y.obj) (Nat.succ_sub (Nat.le_of_lt_succ hp)).symm) (cyclicConnes Y (n + 1 - (p.val + 1))))))
              (totProj X Y (n + 1) ⟨p.val + 1, hp⟩)
          else abZero _ _)) =
      abAdd
        (abComp (abTensorMap (abComp (cyclicBdry X p.val) (cyclicConnes X p.val)) (abId (Y.obj (n + 1 - p.val))))
          (totProj X Y (n + 1) p))
        (if hp : p.val + 1 < n + 2 then
          abComp (abSign (p.val + 1) (abTensorMap (cyclicBdry X p.val)
            (abComp (abCast (F := Y.obj) (by omega : (n + 1 - (p.val + 1)) + 1 = n + 1 - p.val))
              (cyclicConnes Y (n + 1 - (p.val + 1))))))
            (totProj X Y (n + 1) ⟨p.val + 1, hp⟩)
        else abZero _ _) := by
    rw [abComp_add, dif_neg (Nat.succ_ne_zero p.val)]
    congr 1
    · rw [← abComp_assoc, abTensorMap_comp, abCast_nat_comp, abCast_rfl]
      change abComp (abTensorMap (abComp (cyclicBdry X p.val) (abComp (abCast (F := X.obj) rfl) (cyclicConnes X p.val))) (abId _)) (totProj X Y (n + 1) p) = _
      rw [abCast_rfl, abId_comp]
    · by_cases hp : p.val + 1 < n + 2
      · rw [dif_pos hp, dif_pos hp, ← abComp_assoc, abComp_sign, abTensorMap_comp, abComp_id,
          ← abComp_assoc (abCast (F := Y.obj) _), abCast_nat_comp]
      · rw [dif_neg hp, dif_neg hp, abComp_zero]
  have h1R :
      abComp (abSign p.val (abTensorMap (abId (X.obj p.val))
          (abComp (cyclicBdry Y (n + 1 - p.val)) (abCast (F := Y.obj) (Nat.succ_sub (Nat.le_of_lt_succ p.isLt))))))
        (abAdd
          (if hp : p.val = 0 then abZero _ _ else
            abComp (abTensorMap (abComp (abCast (F := X.obj) (Nat.sub_add_cancel (Nat.pos_of_ne_zero hp))) (cyclicConnes X (p.val - 1)))
              (abCast (F := Y.obj) ((Nat.succ_sub_succ_eq_sub (n + 1) (p.val - 1)).symm.trans (congrArg (n + 2 - ·) (Nat.sub_add_cancel (Nat.pos_of_ne_zero hp))))))
              (totProj X Y (n + 1) ⟨p.val - 1, Nat.lt_of_succ_lt_succ (Eq.mp (congrArg (· < n + 3) (Nat.sub_add_cancel (Nat.pos_of_ne_zero hp)).symm) (Nat.lt_trans p.isLt (Nat.lt_succ_self _)))⟩))
          (if hp : p.val < n + 2 then
            abComp (abSign p.val (abTensorMap (abId (X.obj p.val))
              (abComp (abCast (F := Y.obj) (Nat.succ_sub (Nat.le_of_lt_succ hp)).symm) (cyclicConnes Y (n + 1 - p.val)))))
              (totProj X Y (n + 1) ⟨p.val, hp⟩)
          else abZero _ _)) =
      abAdd
        (if hp : p.val = 0 then abZero _ _ else
          abComp (abSign p.val (abTensorMap (abComp (abCast (F := X.obj) (Nat.sub_add_cancel (Nat.pos_of_ne_zero hp))) (cyclicConnes X (p.val - 1)))
            (abComp (cyclicBdry Y (n + 1 - p.val)) (abCast (F := Y.obj) (by omega : n + 1 - (p.val - 1) = (n + 1 - p.val) + 1)))))
            (totProj X Y (n + 1) ⟨p.val - 1, by omega⟩))
        (abComp (abTensorMap (abId (X.obj p.val)) (abComp (cyclicBdry Y (n + 1 - p.val)) (cyclicConnes Y (n + 1 - p.val))))
          (totProj X Y (n + 1) p)) := by
    rw [abComp_add, dif_pos p.isLt]
    congr 1
    · by_cases hp : p.val = 0
      · rw [dif_pos hp, dif_pos hp, abComp_zero]
      · rw [dif_neg hp, dif_neg hp, ← abComp_assoc, abSign_comp, abTensorMap_comp, abId_comp,
          abComp_assoc, abCast_nat_comp]
    · rw [← abComp_assoc, abSign_comp, abComp_sign, ← abSign_add, abTensorMap_comp, abId_comp,
        abComp_assoc (cyclicBdry Y _), ← abComp_assoc (abCast (F := Y.obj) _), abCast_nat_comp,
        abCast_rfl, abId_comp]
      have hev : (p.val + p.val) % 2 = 0 := by omega
      unfold abSign; rw [if_pos hev]
  have h2L :
      abComp (if hp : p.val = 0 then abZero _ _ else
        abComp (abTensorMap (abComp (abCast (F := X.obj) (Nat.sub_add_cancel (Nat.pos_of_ne_zero hp))) (cyclicConnes X (p.val - 1)))
          (abCast (F := Y.obj) ((Nat.succ_sub_succ_eq_sub n (p.val - 1)).symm.trans (congrArg (n + 1 - ·) (Nat.sub_add_cancel (Nat.pos_of_ne_zero hp))))))
          (totProj X Y n ⟨p.val - 1, Nat.lt_of_succ_lt_succ (Eq.mp (congrArg (· < n + 2) (Nat.sub_add_cancel (Nat.pos_of_ne_zero hp)).symm) p.isLt)⟩))
        (totBdry X Y n) =
      if hp : p.val = 0 then abZero _ _ else
        abAdd
          (abComp (abTensorMap (abComp (abCast (F := X.obj) (Nat.sub_add_cancel (Nat.pos_of_ne_zero hp)))
              (abComp (cyclicConnes X (p.val - 1)) (abComp (cyclicBdry X (p.val - 1)) (abCast (F := X.obj) (Nat.sub_add_cancel (Nat.pos_of_ne_zero hp)).symm))))
            (abId (Y.obj (n + 1 - p.val))))
            (totProj X Y (n + 1) p))
          (abComp (abSign (p.val - 1) (abTensorMap (abComp (abCast (F := X.obj) (Nat.sub_add_cancel (Nat.pos_of_ne_zero hp))) (cyclicConnes X (p.val - 1)))
            (abComp (cyclicBdry Y (n + 1 - p.val)) (abCast (F := Y.obj) (by omega : n + 1 - (p.val - 1) = (n + 1 - p.val) + 1)))))
            (totProj X Y (n + 1) ⟨p.val - 1, by omega⟩)) := by
    by_cases hp : p.val = 0
    · rw [dif_pos hp, dif_pos hp, abZero_comp]
    · rw [dif_neg hp, dif_neg hp, abComp_assoc, totBdry_proj_eq, abComp_add]
      congr 1
      · rcases p with ⟨pv, hlt⟩; dsimp at hp
        cases pv with
        | zero => exact False.elim (hp rfl)
        | succ m =>
          rw [← abComp_assoc, abTensorMap_comp, abCast_nat_comp]
          simp only [abCast_rfl, abId_comp, abComp_id]; rfl
      · rw [← abComp_assoc, abComp_sign, abTensorMap_comp, abComp_id]
        have hqeq : n - (p.val - 1) = n + 1 - p.val :=
          (Nat.succ_sub_succ_eq_sub n (p.val - 1)).symm.trans (congrArg (n + 1 - ·) (Nat.sub_add_cancel (Nat.pos_of_ne_zero hp)))
        rw [← abComp_assoc (abCast (F := Y.obj) hqeq), abCast_natural (cyclicBdry Y) hqeq,
          abComp_assoc, abCast_nat_comp]
  have h2R :
      abComp (if hp : p.val < n + 1 then
        abComp (abSign p.val (abTensorMap (abId (X.obj p.val))
          (abComp (abCast (F := Y.obj) (Nat.succ_sub (Nat.le_of_lt_succ hp)).symm) (cyclicConnes Y (n - p.val)))))
          (totProj X Y n ⟨p.val, hp⟩)
      else abZero _ _)
        (totBdry X Y n) =
      if hp : p.val < n + 1 then
        abAdd
          (abComp (abSign p.val (abTensorMap (cyclicBdry X p.val)
            (abComp (abCast (F := Y.obj) (by omega : (n + 1 - (p.val + 1)) + 1 = n + 1 - p.val))
              (cyclicConnes Y (n + 1 - (p.val + 1))))))
            (totProj X Y (n + 1) ⟨p.val + 1, Nat.succ_lt_succ hp⟩))
          (abComp (abTensorMap (abId (X.obj p.val))
            (abComp (abCast (F := Y.obj) (Nat.succ_sub (Nat.le_of_lt_succ hp)).symm)
              (abComp (cyclicConnes Y (n - p.val)) (abComp (cyclicBdry Y (n - p.val))
                (abCast (F := Y.obj) (Nat.succ_sub (Nat.le_of_lt_succ hp)))))))
            (totProj X Y (n + 1) p))
      else abZero _ _ := by
    by_cases hp : p.val < n + 1
    · rw [dif_pos hp, dif_pos hp, abComp_assoc, totBdry_proj_eq, abComp_add]
      congr 1
      · rw [← abComp_assoc, abSign_comp, abTensorMap_comp, abId_comp,
          abComp_assoc (abCast (F := Y.obj) _),
          ← abCast_natural_up (cyclicConnes Y) (Nat.succ_sub_succ_eq_sub n p.val),
          ← abComp_assoc (abCast (F := Y.obj) _), abCast_nat_comp]
      · rw [← abComp_assoc, abSign_comp, abComp_sign, ← abSign_add, abTensorMap_comp, abId_comp,
          abComp_assoc (abCast (F := Y.obj) _)]
        have hev : (p.val + p.val) % 2 = 0 := by omega
        unfold abSign; rw [if_pos hev]
    · rw [dif_neg hp, dif_neg hp, abZero_comp]
  rw [h1L, h1R, h2L, h2R]
  have hXdiag :
      abAdd
        (abComp (abTensorMap (abComp (cyclicBdry X p.val) (cyclicConnes X p.val)) (abId (Y.obj (n + 1 - p.val)))) (totProj X Y (n + 1) p))
        (if hp : p.val = 0 then abZero _ _ else
          abComp (abTensorMap (abComp (abCast (F := X.obj) (Nat.sub_add_cancel (Nat.pos_of_ne_zero hp)))
              (abComp (cyclicConnes X (p.val - 1)) (abComp (cyclicBdry X (p.val - 1)) (abCast (F := X.obj) (Nat.sub_add_cancel (Nat.pos_of_ne_zero hp)).symm))))
            (abId (Y.obj (n + 1 - p.val)))) (totProj X Y (n + 1) p)) = abZero _ _ := by
    by_cases hp : p.val = 0
    · rw [dif_pos hp, abAdd_zero, mixed_bB_zero_cast X hp, abTensorMap_zero_left, abZero_comp]
    · rw [dif_neg hp, ← abAdd_comp, ← abTensorMap_add_left,
        mixed_bB_add_Bb_cast X (Nat.sub_add_cancel (Nat.pos_of_ne_zero hp)).symm,
        abTensorMap_zero_left, abZero_comp]
  have hYdiag :
      abAdd
        (abComp (abTensorMap (abId (X.obj p.val)) (abComp (cyclicBdry Y (n + 1 - p.val)) (cyclicConnes Y (n + 1 - p.val)))) (totProj X Y (n + 1) p))
        (if hp : p.val < n + 1 then
          abComp (abTensorMap (abId (X.obj p.val))
            (abComp (abCast (F := Y.obj) (Nat.succ_sub (Nat.le_of_lt_succ hp)).symm)
              (abComp (cyclicConnes Y (n - p.val)) (abComp (cyclicBdry Y (n - p.val))
                (abCast (F := Y.obj) (Nat.succ_sub (Nat.le_of_lt_succ hp)))))))
            (totProj X Y (n + 1) p)
        else abZero _ _) = abZero _ _ := by
    by_cases hp : p.val < n + 1
    · rw [dif_pos hp, ← abAdd_comp, ← abTensorMap_add_right,
        mixed_bB_add_Bb_cast Y (Nat.succ_sub (Nat.le_of_lt_succ hp)),
        abTensorMap_zero_right, abZero_comp]
    · rw [dif_neg hp, abAdd_zero, mixed_bB_zero_cast Y (by omega : n + 1 - p.val = 0),
        abTensorMap_zero_right, abZero_comp]
  -- Combine all four quadrants cleanly via abAdd_add_comm!
  have hrearr : ∀ (a b c d e f g h : AbHom (totObj X Y (n + 1)) (AbTensor (X.obj p.val) (Y.obj (n + 1 - p.val)))),
      abAdd (abAdd (abAdd a b) (abAdd c d)) (abAdd (abAdd e f) (abAdd g h)) =
        abAdd (abAdd (abAdd a e) (abAdd d h)) (abAdd (abAdd b g) (abAdd c f)) := by
    intro a b c d e f g h
    apply AbHom.ext; intro x
    let C := AbTensor (X.obj p.val) (Y.obj (n + 1 - p.val))
    change C.add (C.add (C.add (a.toFun x) (b.toFun x)) (C.add (c.toFun x) (d.toFun x)))
      (C.add (C.add (e.toFun x) (f.toFun x)) (C.add (g.toFun x) (h.toFun x))) =
      C.add (C.add (C.add (a.toFun x) (e.toFun x)) (C.add (d.toFun x) (h.toFun x)))
        (C.add (C.add (b.toFun x) (g.toFun x)) (C.add (c.toFun x) (f.toFun x)))
    have h4 : ∀ u₁ u₂ v₁ v₂ : C.carrier,
        C.add (C.add u₁ u₂) (C.add v₁ v₂) = C.add (C.add u₁ v₁) (C.add u₂ v₂) := fun u₁ u₂ v₁ v₂ => by
      rw [C.add_assoc, ← C.add_assoc u₂, C.add_comm u₂ v₁, C.add_assoc v₁, ← C.add_assoc]
    calc C.add (C.add (C.add (a.toFun x) (b.toFun x)) (C.add (c.toFun x) (d.toFun x)))
          (C.add (C.add (e.toFun x) (f.toFun x)) (C.add (g.toFun x) (h.toFun x)))
        = C.add (C.add (C.add (a.toFun x) (b.toFun x)) (C.add (e.toFun x) (f.toFun x)))
            (C.add (C.add (c.toFun x) (d.toFun x)) (C.add (g.toFun x) (h.toFun x))) := h4 _ _ _ _
      _ = C.add (C.add (C.add (a.toFun x) (e.toFun x)) (C.add (b.toFun x) (f.toFun x)))
            (C.add (C.add (c.toFun x) (g.toFun x)) (C.add (d.toFun x) (h.toFun x))) := by
          rw [h4 (a.toFun x) (b.toFun x) (e.toFun x) (f.toFun x),
              h4 (c.toFun x) (d.toFun x) (g.toFun x) (h.toFun x)]
      _ = C.add (C.add (C.add (a.toFun x) (e.toFun x)) (C.add (b.toFun x) (f.toFun x)))
            (C.add (C.add (d.toFun x) (h.toFun x)) (C.add (g.toFun x) (c.toFun x))) := by
          rw [C.add_comm (C.add (c.toFun x) (g.toFun x)), C.add_comm (c.toFun x) (g.toFun x)]
      _ = C.add (C.add (C.add (a.toFun x) (e.toFun x)) (C.add (d.toFun x) (h.toFun x)))
            (C.add (C.add (b.toFun x) (f.toFun x)) (C.add (g.toFun x) (c.toFun x))) := h4 _ _ _ _
      _ = C.add (C.add (C.add (a.toFun x) (e.toFun x)) (C.add (d.toFun x) (h.toFun x)))
            (C.add (C.add (b.toFun x) (g.toFun x)) (C.add (c.toFun x) (f.toFun x))) := by
          rw [h4 (b.toFun x) (f.toFun x) (g.toFun x) (c.toFun x), C.add_comm (f.toFun x) (c.toFun x)]
  by_cases hp0 : p.val = 0 <;> by_cases hlt : p.val < n + 1
  · have hlt2 : p.val + 1 < n + 2 := Nat.succ_lt_succ hlt
    rw [dif_pos hp0] at hXdiag; rw [dif_pos hlt] at hYdiag
    rw [dif_pos hlt2, dif_pos hp0, dif_pos hp0, dif_pos hlt]
    rw [abAdd_zero] at hXdiag
    have hc1 :
        abAdd
          (abComp (abSign (p.val + 1) (abTensorMap (cyclicBdry X p.val)
            (abComp (abCast (F := Y.obj) (by omega : (n + 1 - (p.val + 1)) + 1 = n + 1 - p.val))
              (cyclicConnes Y (n + 1 - (p.val + 1)))))) (totProj X Y (n + 1) ⟨p.val + 1, hlt2⟩))
          (abComp (abSign p.val (abTensorMap (cyclicBdry X p.val)
            (abComp (abCast (F := Y.obj) (by omega : (n + 1 - (p.val + 1)) + 1 = n + 1 - p.val))
              (cyclicConnes Y (n + 1 - (p.val + 1)))))) (totProj X Y (n + 1) ⟨p.val + 1, Nat.succ_lt_succ hlt⟩)) = abZero _ _ := by
      rw [abSign_succ, abNeg_comp, abNeg_add_cancel]
    rw [abZero_add, abZero_add, hXdiag, abZero_add, abAdd_add_comm, hc1, abZero_add, hYdiag]
  · have hlt2 : ¬ p.val + 1 < n + 2 := by omega
    rw [dif_pos hp0, abAdd_zero] at hXdiag
    rw [dif_neg hlt, abAdd_zero] at hYdiag
    rw [dif_neg hlt2, dif_pos hp0, dif_pos hp0, dif_neg hlt,
      abAdd_zero, abZero_add, abZero_add, abAdd_zero, hXdiag, hYdiag, abAdd_zero]
  · have hlt2 : p.val + 1 < n + 2 := Nat.succ_lt_succ hlt
    rw [dif_neg hp0] at hXdiag; rw [dif_pos hlt] at hYdiag
    rw [dif_pos hlt2, dif_neg hp0, dif_neg hp0, dif_pos hlt]
    rw [hrearr]
    have hc1 :
        abAdd
          (abComp (abSign (p.val + 1) (abTensorMap (cyclicBdry X p.val)
            (abComp (abCast (F := Y.obj) (by omega : (n + 1 - (p.val + 1)) + 1 = n + 1 - p.val))
              (cyclicConnes Y (n + 1 - (p.val + 1)))))) (totProj X Y (n + 1) ⟨p.val + 1, hlt2⟩))
          (abComp (abSign p.val (abTensorMap (cyclicBdry X p.val)
            (abComp (abCast (F := Y.obj) (by omega : (n + 1 - (p.val + 1)) + 1 = n + 1 - p.val))
              (cyclicConnes Y (n + 1 - (p.val + 1)))))) (totProj X Y (n + 1) ⟨p.val + 1, Nat.succ_lt_succ hlt⟩)) = abZero _ _ := by
      rw [abSign_succ, abNeg_comp, abNeg_add_cancel]
    have hc2 :
        abAdd
          (abComp (abSign p.val (abTensorMap (abComp (abCast (F := X.obj) (Nat.sub_add_cancel (Nat.pos_of_ne_zero hp0))) (cyclicConnes X (p.val - 1)))
            (abComp (cyclicBdry Y (n + 1 - p.val)) (abCast (F := Y.obj) (by omega : n + 1 - (p.val - 1) = (n + 1 - p.val) + 1)))))
            (totProj X Y (n + 1) ⟨p.val - 1, by omega⟩))
          (abComp (abSign (p.val - 1) (abTensorMap (abComp (abCast (F := X.obj) (Nat.sub_add_cancel (Nat.pos_of_ne_zero hp0))) (cyclicConnes X (p.val - 1)))
            (abComp (cyclicBdry Y (n + 1 - p.val)) (abCast (F := Y.obj) (by omega : n + 1 - (p.val - 1) = (n + 1 - p.val) + 1)))))
            (totProj X Y (n + 1) ⟨p.val - 1, by omega⟩)) = abZero _ _ := by
      rw [abSign_eq_neg_pred hp0, abNeg_comp, abNeg_add_cancel]
    rw [hXdiag, hYdiag, hc1, hc2, abAdd_zero, abAdd_zero]
  · have hlt2 : ¬ p.val + 1 < n + 2 := by omega
    rw [dif_neg hp0] at hXdiag
    rw [dif_neg hlt, abAdd_zero] at hYdiag
    rw [dif_neg hlt2, dif_neg hp0, dif_neg hp0, dif_neg hlt, abAdd_zero, abAdd_zero]
    have hc2 :
        abAdd
          (abComp (abSign p.val (abTensorMap (abComp (abCast (F := X.obj) (Nat.sub_add_cancel (Nat.pos_of_ne_zero hp0))) (cyclicConnes X (p.val - 1)))
            (abComp (cyclicBdry Y (n + 1 - p.val)) (abCast (F := Y.obj) (by omega : n + 1 - (p.val - 1) = (n + 1 - p.val) + 1)))))
            (totProj X Y (n + 1) ⟨p.val - 1, by omega⟩))
          (abComp (abSign (p.val - 1) (abTensorMap (abComp (abCast (F := X.obj) (Nat.sub_add_cancel (Nat.pos_of_ne_zero hp0))) (cyclicConnes X (p.val - 1)))
            (abComp (cyclicBdry Y (n + 1 - p.val)) (abCast (F := Y.obj) (by omega : n + 1 - (p.val - 1) = (n + 1 - p.val) + 1)))))
            (totProj X Y (n + 1) ⟨p.val - 1, by omega⟩)) = abZero _ _ := by
      rw [abSign_eq_neg_pred hp0, abNeg_comp, abNeg_add_cancel]
    rw [hYdiag, abAdd_zero, abAdd_add_comm, hXdiag, abZero_add, hc2]

private theorem tot_isMixedOps (X Y : CyclicAb) :
    IsMixedOps (totObj X Y) (totBdry X Y) (totConnes X Y) :=
  ⟨tot_b_sq X Y, tot_B_sq X Y, tot_bB_zero X Y, tot_bB_add_Bb X Y⟩

/-!
## Section 3: Pillar 2 — Classical Simplicial Alexander-Whitney Map & Non-Commutation with `B`
-/

private theorem d_backFace_le (X : CyclicAb) (p : Nat) :
    ∀ (k : Nat) (i : Fin (p + 1)),
      abComp (X.d p ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩)
        (backFace X (p + 1) k) =
      abComp (backFace X p k)
        (abComp (X.d (p + k) ⟨i.val, by omega⟩)
          (abCast (F := X.obj) (Nat.add_right_comm p 1 k))) := by
  intro k
  induction k with
  | zero =>
    intro i; simp [backFace, abCast_rfl, abComp_id, abId_comp]
  | succ k ih =>
    intro i
    change abComp (X.d p ⟨i.val, _⟩)
      (abComp (backFace X (p + 1) k) (X.d (p + 1 + k) ⟨p + 1 + k + 1, Nat.lt_succ_self _⟩)) = _
    rw [← abComp_assoc, ih i, abComp_assoc, abComp_assoc]
    have hcast :
        abComp (abCast (F := X.obj) (Nat.add_right_comm p 1 k))
          (X.d (p + 1 + k) ⟨p + 1 + k + 1, Nat.lt_succ_self _⟩) =
        abComp (X.d (p + k + 1) ⟨p + k + 2, Nat.lt_succ_self _⟩)
          (abCast (F := X.obj) (Nat.add_right_comm p 1 (k + 1))) :=
      abCast_natural (fun m => X.d m ⟨m + 1, Nat.lt_succ_self _⟩) (Nat.add_right_comm p 1 k)
    rw [hcast, ← abComp_assoc (X.d (p + k) _),
      X.d_d (p + k) ⟨i.val, by omega⟩ ⟨p + k + 2, Nat.lt_succ_self _⟩ (by dsimp; omega)]
    dsimp only
    rw [abComp_assoc, ← abComp_assoc (backFace X p k)]
    rfl

private theorem backFace_d_gt (X : CyclicAb) (p : Nat) :
    ∀ (k : Nat) (r : Fin (p + k + 2)), p < r.val →
      abComp (backFace X p k) (X.d (p + k) r) = backFace X p (k + 1) := by
  intro k
  induction k with
  | zero =>
    intro r hr
    have hlt := r.isLt; have hr1 : r = ⟨p + 1, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp at hlt ⊢; omega)
    rw [hr1]; rfl
  | succ k ih =>
    intro r hr
    by_cases hlast : r.val = p + k + 2
    · have hreq : r = ⟨p + k + 2, Nat.lt_succ_self _⟩ := Fin.ext hlast
      rw [hreq]; rfl
    · have hlt : r.val < p + k + 2 := by omega
      change abComp (abComp (backFace X p k) (X.d (p + k) ⟨p + k + 1, Nat.lt_succ_self _⟩))
        (X.d (p + k + 1) r) = _
      rw [abComp_assoc]
      have hd := X.d_d (p + k) ⟨r.val, hlt⟩ ⟨p + k + 2, Nat.lt_succ_self _⟩ (by dsimp; omega)
      dsimp only at hd
      have hhd : abComp (X.d (p + k) ⟨p + k + 1, Nat.lt_succ_self _⟩) (X.d (p + k + 1) r) =
          abComp (X.d (p + k) ⟨r.val, hlt⟩) (X.d (p + k + 1) ⟨p + k + 2, Nat.lt_succ_self _⟩) :=
        hd.symm
      rw [hhd, ← abComp_assoc, ih ⟨r.val, hlt⟩ hr]; rfl

private theorem frontFace_d_le (Y : CyclicAb) (q : Nat) :
    ∀ (p : Nat) (i : Fin (q + p + 2)), i.val ≤ p →
      abComp (frontFace Y q p) (Y.d (q + p) i) = frontFace Y q (p + 1) := by
  intro p
  induction p with
  | zero =>
    intro i hi
    have hi0 : i = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (Nat.eq_zero_of_le_zero hi)
    rw [hi0]; rfl
  | succ p ih =>
    intro i hi
    by_cases hi0 : i.val = 0
    · have hieq : i = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hi0
      rw [hieq]; rfl
    · change abComp (abComp (frontFace Y q p) (Y.d (q + p) ⟨0, Nat.zero_lt_succ _⟩))
        (Y.d (q + p + 1) i) = _
      rw [abComp_assoc, Y.d_d (q + p) ⟨0, Nat.zero_lt_succ _⟩ i (Nat.pos_of_ne_zero hi0),
        ← abComp_assoc, ih ⟨i.val - 1, by omega⟩ (by dsimp; omega)]
      rfl

private theorem d_frontFace_ge (Y : CyclicAb) (q : Nat) :
    ∀ (p : Nat) (j : Fin (q + 2)),
      abComp (Y.d q j) (frontFace Y (q + 1) p) =
      abComp (frontFace Y q p)
        (abComp (Y.d (q + p) ⟨p + j.val, by omega⟩)
          (abCast (F := Y.obj) (Nat.add_right_comm q 1 p))) := by
  intro p
  induction p with
  | zero =>
    intro j; simp [frontFace, abCast_rfl, abComp_id, abId_comp]
  | succ p ih =>
    intro j
    change abComp (Y.d q j)
      (abComp (frontFace Y (q + 1) p) (Y.d (q + 1 + p) ⟨0, Nat.zero_lt_succ _⟩)) = _
    rw [← abComp_assoc, ih j, abComp_assoc, abComp_assoc]
    have hcast :
        abComp (abCast (F := Y.obj) (Nat.add_right_comm q 1 p))
          (Y.d (q + 1 + p) ⟨0, Nat.zero_lt_succ _⟩) =
        abComp (Y.d (q + p + 1) ⟨0, Nat.zero_lt_succ _⟩)
          (abCast (F := Y.obj) (Nat.add_right_comm q 1 (p + 1))) :=
      abCast_natural (fun m => Y.d m ⟨0, Nat.zero_lt_succ _⟩) (Nat.add_right_comm q 1 p)
    rw [hcast, ← abComp_assoc (Y.d (q + p) _)]
    have hd := Y.d_d (q + p) ⟨0, Nat.zero_lt_succ _⟩ ⟨p + 1 + j.val, by omega⟩ (by dsimp; omega)
    dsimp only at hd
    have hsub : p + 1 + j.val - 1 = p + j.val := by omega
    have hhd : abComp (Y.d (q + p) ⟨p + j.val, by omega⟩) (Y.d (q + p + 1) ⟨0, Nat.zero_lt_succ _⟩) =
        abComp (Y.d (q + p) ⟨0, Nat.zero_lt_succ _⟩) (Y.d (q + p + 1) ⟨p + 1 + j.val, by omega⟩) := by
      simpa only [hsub] using hd.symm
    rw [hhd, abComp_assoc, ← abComp_assoc (frontFace Y q p)]
    rfl

private theorem backFace_cast_eq (X : CyclicAb) (p : Nat) {k₁ k₂ n : Nat}
    (hk : k₁ = k₂) (h1 : n = p + k₁) (h2 : n = p + k₂) :
    abComp (backFace X p k₁) (abCast (F := X.obj) h1) =
      abComp (backFace X p k₂) (abCast (F := X.obj) h2) := by
  subst hk; rfl

private theorem frontFace_cast_eq (Y : CyclicAb) {q₁ q₂ p n : Nat}
    (hq : q₁ = q₂) (h1 : n = q₁ + p) (h2 : n = q₂ + p) :
    abComp (abCast (F := Y.obj) hq) (abComp (frontFace Y q₁ p) (abCast (F := Y.obj) h1)) =
      abComp (frontFace Y q₂ p) (abCast (F := Y.obj) h2) := by
  subst hq; rw [abCast_rfl, abId_comp]

private theorem d_backFace_last (X : CyclicAb) (p : Nat) :
    ∀ k : Nat,
      abComp (X.d p ⟨p + 1, Nat.lt_succ_self _⟩) (backFace X (p + 1) k) =
        abComp (backFace X p (k + 1)) (abCast (F := X.obj) (Nat.add_right_comm p 1 k)) := by
  intro k
  induction k with
  | zero => simp [backFace, abCast_rfl, abComp_id, abId_comp]
  | succ k ih =>
    change abComp (X.d p ⟨p + 1, _⟩)
      (abComp (backFace X (p + 1) k) (X.d (p + 1 + k) ⟨p + 1 + k + 1, Nat.lt_succ_self _⟩)) = _
    rw [← abComp_assoc, ih, abComp_assoc]
    have hnat := abCast_natural (fun r => X.d r ⟨r + 1, Nat.lt_succ_self _⟩) (Nat.add_right_comm p 1 k)
    rw [hnat, ← abComp_assoc]; rfl

private theorem backFace_d_cast_le (X : CyclicAb) (p : Nat) {k₁ k₂ n : Nat}
    (hk : k₁ = k₂) (i : Fin (p + 1)) (hn : n = p + k₂) (hn1 : n + 1 = (p + 1) + k₁) :
    abComp (X.d p i.castSucc) (abComp (backFace X (p + 1) k₁) (abCast (F := X.obj) hn1)) =
      abComp (abComp (backFace X p k₂) (abCast (F := X.obj) hn))
        (X.d n ⟨i.val, by omega⟩) := by
  subst hk; subst hn
  rw [abCast_rfl, abComp_id, ← abComp_assoc]
  have h1 := d_backFace_le X p k₁ i
  change abComp (abComp (X.d p ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩)
    (backFace X (p + 1) k₁)) (abCast (F := X.obj) hn1) = _
  rw [h1, abComp_assoc, abComp_assoc, abCast_nat_comp, abCast_rfl, abComp_id]

private theorem frontFace_d_cast_le (Y : CyclicAb) (p : Nat) {q₁ q₂ n : Nat}
    (hq : q₁ = q₂) (i : Fin (p + 1)) (hn : n = q₂ + p) (hn1 : n + 1 = q₁ + (p + 1)) :
    abComp (abCast (F := Y.obj) hq) (abComp (frontFace Y q₁ (p + 1)) (abCast (F := Y.obj) hn1)) =
      abComp (abComp (frontFace Y q₂ p) (abCast (F := Y.obj) hn))
        (Y.d n ⟨i.val, by omega⟩) := by
  subst hq; subst hn
  rw [abCast_rfl, abId_comp, abCast_rfl, abComp_id, abCast_rfl, abComp_id]
  exact (frontFace_d_le Y q₁ p ⟨i.val, by omega⟩ (Nat.le_of_lt_succ i.isLt)).symm

private theorem backFace_last_cast (X : CyclicAb) (p : Nat) {k₁ k₂ n : Nat}
    (hk : k₁ = k₂) (hn1 : n + 1 = (p + 1) + k₁) (hn2 : n + 1 = p + (k₂ + 1)) :
    abComp (X.d p ⟨p + 1, Nat.lt_succ_self _⟩) (abComp (backFace X (p + 1) k₁) (abCast (F := X.obj) hn1)) =
      abComp (backFace X p (k₂ + 1)) (abCast (F := X.obj) hn2) := by
  subst hk
  rw [← abComp_assoc, d_backFace_last X p k₁, abComp_assoc, abCast_nat_comp]

private theorem frontFace_first_cast (Y : CyclicAb) (p : Nat) {q q1 n : Nat}
    (hq : q1 = q + 1) (hn1 : n + 1 = q1 + p) (hn2 : n + 1 = q + (p + 1)) :
    abComp (abComp (Y.d q ⟨0, Nat.zero_lt_succ _⟩) (abCast (F := Y.obj) hq))
      (abComp (frontFace Y q1 p) (abCast (F := Y.obj) hn1)) =
      abComp (frontFace Y q (p + 1)) (abCast (F := Y.obj) hn2) := by
  subst hq
  rw [abCast_rfl, abComp_id, ← abComp_assoc]
  have hff : abComp (Y.d q ⟨0, Nat.zero_lt_succ _⟩) (frontFace Y (q + 1) p) =
      abComp (frontFace Y q (p + 1)) (abCast (F := Y.obj) (Nat.add_right_comm q 1 p)) := by
    have h := d_frontFace_ge Y q p ⟨0, Nat.zero_lt_succ _⟩
    rw [h, ← abComp_assoc, frontFace_d_le Y q p ⟨p + 0, by omega⟩ (by dsimp; omega)]
  rw [hff, abComp_assoc, abCast_nat_comp]

private theorem backFace_d_cast_gt (X : CyclicAb) (p : Nat) {k k1 n : Nat}
    (hk : k1 = k + 1) (j : Fin (k + 1)) (hn : n = p + k) (hn1 : n + 1 = p + k1) :
    abComp (backFace X p k1) (abCast (F := X.obj) hn1) =
      abComp (abComp (backFace X p k) (abCast (F := X.obj) hn))
        (X.d n ⟨p + 1 + j.val, by omega⟩) := by
  subst hk; subst hn
  rw [abCast_rfl, abComp_id, abCast_rfl, abComp_id]
  exact (backFace_d_gt X p k ⟨p + 1 + j.val, by omega⟩ (by dsimp; omega)).symm

private theorem frontFace_d_cast_gt (Y : CyclicAb) (p : Nat) {q q1 n : Nat}
    (hq : q1 = q + 1) (j : Fin (q + 1)) (hn : n = q + p) (hn1 : n + 1 = q1 + p) :
    abComp (abComp (Y.d q j.succ) (abCast (F := Y.obj) hq))
      (abComp (frontFace Y q1 p) (abCast (F := Y.obj) hn1)) =
      abComp (abComp (frontFace Y q p) (abCast (F := Y.obj) hn))
        (Y.d n ⟨p + 1 + j.val, by omega⟩) := by
  subst hq; subst hn
  rw [abCast_rfl, abComp_id, abCast_rfl, abComp_id, ← abComp_assoc,
    d_frontFace_ge Y q p j.succ, abComp_assoc, abComp_assoc, abCast_nat_comp, abCast_rfl, abComp_id]
  congr 1; congr 1; apply Fin.ext; simp [Fin.val_succ]; omega

private theorem alexWhitney_comm_b (X Y : CyclicAb) (n : Nat) :
    abComp (totBdry X Y n) (alexWhitney X Y (n + 1)) =
      abComp (alexWhitney X Y n) (diagBdry X Y n) := by
  apply tot_hom_ext; intro p
  rw [← abComp_assoc, ← abComp_assoc, totBdry_proj_eq, abAdd_comp, abComp_assoc, abComp_assoc]
  unfold alexWhitney diagBdry diagD diagObj
  rw [totProj_totMk, totProj_totMk, totProj_totMk]
  dsimp only
  rw [abComp_finSum, abFinSum_split_at (n + 2) (p.val + 1) (by omega : p.val + 1 ≤ n + 2)]
  rw [abTensorMap_comp, abSign_comp, abTensorMap_comp, abId_comp]
  simp only [abComp_sign]
  have hL1 :
      abTensorMap
        (abComp (cyclicBdry X p.val)
          (abComp (backFace X (p.val + 1) (n + 1 - (p.val + 1)))
            (abCast (F := X.obj) (by omega : n + 1 = (p.val + 1) + (n + 1 - (p.val + 1))))))
        (abComp (abCast (F := Y.obj) (Nat.succ_sub_succ_eq_sub n p.val))
          (abComp (frontFace Y (n + 1 - (p.val + 1)) (p.val + 1))
            (abCast (F := Y.obj) (by omega : n + 1 = (n + 1 - (p.val + 1)) + (p.val + 1))))) =
      abAdd
        (abFinSum (p.val + 1) (fun i =>
          abSign i.val (abComp
            (abTensorMap
              (abComp (backFace X p.val (n - p.val)) (abCast (F := X.obj) (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt)).symm))
              (abComp (frontFace Y (n - p.val) p.val) (abCast (F := Y.obj) (Nat.sub_add_cancel (Nat.le_of_lt_succ p.isLt)).symm)))
            (abTensorMap (X.d n ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by omega : p.val + 1 ≤ n + 2)⟩)
              (Y.d n ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by omega : p.val + 1 ≤ n + 2)⟩)))))
        (abSign (p.val + 1)
          (abTensorMap
            (abComp (backFace X p.val (n - p.val + 1)) (abCast (F := X.obj) (by omega : n + 1 = p.val + (n - p.val + 1))))
            (abComp (frontFace Y (n - p.val) (p.val + 1)) (abCast (F := Y.obj) (by omega : n + 1 = (n - p.val) + (p.val + 1)))))) := by
    unfold cyclicBdry
    rw [abFinSum_comp, abTensorMap_finSum_left]
    change abAdd (abFinSum (p.val + 1) _) _ = _
    congr 1
    · apply abFinSum_ext; intro i; dsimp only
      rw [abSign_comp, abTensorMap_sign_left, abTensorMap_comp]
      congr 1
      apply congrArg₂ abTensorMap
      · exact backFace_d_cast_le X p.val (Nat.succ_sub_succ_eq_sub n p.val) i _ _
      · exact frontFace_d_cast_le Y p.val (Nat.succ_sub_succ_eq_sub n p.val) i _ _
    · dsimp only; rw [abSign_comp, abTensorMap_sign_left]
      congr 1
      apply congrArg₂ abTensorMap
      · exact backFace_last_cast X p.val (Nat.succ_sub_succ_eq_sub n p.val) _ _
      · exact frontFace_cast_eq Y (Nat.succ_sub_succ_eq_sub n p.val) _ _
  have hL2 :
      abSign p.val
        (abTensorMap
          (abComp (backFace X p.val (n + 1 - p.val))
            (abCast (F := X.obj) (by omega : n + 1 = p.val + (n + 1 - p.val))))
          (abComp (abComp (cyclicBdry Y (n - p.val)) (abCast (F := Y.obj) (Nat.succ_sub (Nat.le_of_lt_succ p.isLt))))
            (abComp (frontFace Y (n + 1 - p.val) p.val)
              (abCast (F := Y.obj) (by omega : n + 1 = (n + 1 - p.val) + p.val))))) =
      abAdd
        (abSign p.val
          (abTensorMap
            (abComp (backFace X p.val (n - p.val + 1)) (abCast (F := X.obj) (by omega : n + 1 = p.val + (n - p.val + 1))))
            (abComp (frontFace Y (n - p.val) (p.val + 1)) (abCast (F := Y.obj) (by omega : n + 1 = (n - p.val) + (p.val + 1))))))
        (abFinSum (n + 2 - (p.val + 1)) (fun j =>
          abSign (p.val + 1 + j.val) (abComp
            (abTensorMap
              (abComp (backFace X p.val (n - p.val)) (abCast (F := X.obj) (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt)).symm))
              (abComp (frontFace Y (n - p.val) p.val) (abCast (F := Y.obj) (Nat.sub_add_cancel (Nat.le_of_lt_succ p.isLt)).symm)))
            (abTensorMap (X.d n ⟨p.val + 1 + j.val, by omega⟩)
              (Y.d n ⟨p.val + 1 + j.val, by omega⟩))))) := by
    unfold cyclicBdry
    rw [abFinSum_comp, abFinSum_comp, abFinSum_succ_first, abTensorMap_add_right, abSign_add_hom]
    congr 1
    · congr 1
      apply congrArg₂ abTensorMap
      · exact backFace_cast_eq X p.val (Nat.succ_sub (Nat.le_of_lt_succ p.isLt)) _ _
      · dsimp only; rw [abSign_zero]
        exact frontFace_first_cast Y p.val (Nat.succ_sub (Nat.le_of_lt_succ p.isLt)) _ _
    · rw [abTensorMap_finSum_right, abFinSum_sign]
      have hrem : n - p.val + 1 = n + 2 - (p.val + 1) := by omega
      exact abFinSum_congr hrem _ _ (fun j => by
        dsimp only
        rw [abSign_comp, abSign_comp, abTensorMap_sign_right, ← abSign_add, abTensorMap_comp]
        have hpar : p.val + j.succ.val = p.val + 1 + j.val := by simp [Fin.val_succ]; omega
        rw [hpar]
        congr 1
        apply congrArg₂ abTensorMap
        · exact backFace_d_cast_gt X p.val (Nat.succ_sub (Nat.le_of_lt_succ p.isLt)) j _ _
        · exact frontFace_d_cast_gt Y p.val (Nat.succ_sub (Nat.le_of_lt_succ p.isLt)) j _ _)
  rw [hL1, hL2, abAdd_assoc, ← abAdd_assoc (abSign (p.val + 1) _),
    abSign_succ p.val, abNeg_add_cancel, abZero_add]

/-!
### Section 3b: Free Abelian Group of a Cyclic Set & Explicit Failure of `AW ∘ B_× = B_⊗ ∘ AW`
-/

private inductive FreeExpr (α : Type) : Type
  | zero : FreeExpr α
  | of : α → FreeExpr α
  | add : FreeExpr α → FreeExpr α → FreeExpr α
  | neg : FreeExpr α → FreeExpr α

private inductive FreeRel (α : Type) : FreeExpr α → FreeExpr α → Prop
  | add_assoc (x y z) : FreeRel α (.add (.add x y) z) (.add x (.add y z))
  | zero_add (x) : FreeRel α (.add .zero x) x
  | add_zero (x) : FreeRel α (.add x .zero) x
  | add_comm (x y) : FreeRel α (.add x y) (.add y x)
  | neg_add (x) : FreeRel α (.add (.neg x) x) .zero
  | add_congr_l {x₁ x₂} (y) : FreeRel α x₁ x₂ → FreeRel α (.add x₁ y) (.add x₂ y)
  | add_congr_r (x) {y₁ y₂} : FreeRel α y₁ y₂ → FreeRel α (.add x y₁) (.add x y₂)
  | neg_congr {x₁ x₂} : FreeRel α x₁ x₂ → FreeRel α (.neg x₁) (.neg x₂)

private def freeAdd (α : Type) : Quot (FreeRel α) → Quot (FreeRel α) → Quot (FreeRel α) :=
  Quot.lift
    (fun x => Quot.lift (fun y => Quot.mk (FreeRel α) (.add x y))
      (fun _ _ h => Quot.sound (FreeRel.add_congr_r x h)))
    (fun _ _ h => funext (Quot.ind (fun y => Quot.sound (FreeRel.add_congr_l y h))))

private def freeAb (α : Type) : Ab where
  carrier := Quot (FreeRel α)
  zero := Quot.mk (FreeRel α) .zero
  add := freeAdd α
  neg := Quot.lift (fun x => Quot.mk (FreeRel α) (.neg x))
    (fun _ _ h => Quot.sound (FreeRel.neg_congr h))
  add_assoc := Quot.ind (fun x => Quot.ind (fun y => Quot.ind (fun z =>
    Quot.sound (FreeRel.add_assoc x y z))))
  zero_add := Quot.ind (fun x => Quot.sound (FreeRel.zero_add x))
  add_zero := Quot.ind (fun x => Quot.sound (FreeRel.add_zero x))
  add_comm := Quot.ind (fun x => Quot.ind (fun y => Quot.sound (FreeRel.add_comm x y)))
  neg_add_cancel := Quot.ind (fun x => Quot.sound (FreeRel.neg_add x))

private def freeOf {α : Type} (a : α) : (freeAb α).carrier :=
  Quot.mk (FreeRel α) (.of a)

private def freeLiftExpr {α : Type} {C : Ab} (f : α → C.carrier) : FreeExpr α → C.carrier
  | .zero => C.zero
  | .of a => f a
  | .add x y => C.add (freeLiftExpr f x) (freeLiftExpr f y)
  | .neg x => C.neg (freeLiftExpr f x)

private def freeLift {α : Type} {C : Ab} (f : α → C.carrier) : AbHom (freeAb α) C where
  toFun :=
    let rec sound : ∀ {x y : FreeExpr α}, FreeRel α x y → freeLiftExpr f x = freeLiftExpr f y
      | _, _, .add_assoc _ _ _ => C.add_assoc _ _ _
      | _, _, .zero_add _ => C.zero_add _
      | _, _, .add_zero _ => C.add_zero _
      | _, _, .add_comm _ _ => C.add_comm _ _
      | _, _, .neg_add _ => C.neg_add_cancel _
      | _, _, .add_congr_l y h => congrArg (fun u => C.add u (freeLiftExpr f y)) (sound h)
      | _, _, .add_congr_r x h => congrArg (C.add (freeLiftExpr f x)) (sound h)
      | _, _, .neg_congr h => congrArg C.neg (sound h)
    Quot.lift (freeLiftExpr f) (fun _ _ h => sound h)
  map_zero := rfl
  map_add := Quot.ind (fun _ => Quot.ind (fun _ => rfl))

private def freeMap {α β : Type} (f : α → β) : AbHom (freeAb α) (freeAb β) :=
  freeLift (fun a => freeOf (f a))

private theorem abHom_neg {A B : Ab} (f : AbHom A B) (x : A.carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  have h1 : B.add (f.toFun (A.neg x)) (f.toFun x) = B.zero := by
    rw [← f.map_add, A.neg_add_cancel, f.map_zero]
  calc f.toFun (A.neg x)
      = B.add (f.toFun (A.neg x)) B.zero := (B.add_zero _).symm
    _ = B.add (f.toFun (A.neg x)) (B.add (f.toFun x) (B.neg (f.toFun x))) := by
        rw [B.add_comm (f.toFun x), B.neg_add_cancel]
    _ = B.add (B.add (f.toFun (A.neg x)) (f.toFun x)) (B.neg (f.toFun x)) := (B.add_assoc _ _ _).symm
    _ = B.add B.zero (B.neg (f.toFun x)) := by rw [h1]
    _ = B.neg (f.toFun x) := B.zero_add _

private theorem freeAb_hom_ext {α : Type} {C : Ab} {f g : AbHom (freeAb α) C}
    (h : ∀ a : α, f.toFun (freeOf a) = g.toFun (freeOf a)) : f = g := by
  apply AbHom.ext
  refine Quot.ind (fun e => ?_)
  induction e with
  | zero => exact f.map_zero.trans g.map_zero.symm
  | of a => exact h a
  | add x y ihx ihy =>
    let qx : (freeAb α).carrier := Quot.mk (FreeRel α) x
    let qy : (freeAb α).carrier := Quot.mk (FreeRel α) y
    exact (f.map_add qx qy).trans ((congrArg₂ C.add ihx ihy).trans (g.map_add qx qy).symm)
  | neg x ihx =>
    let qx : (freeAb α).carrier := Quot.mk (FreeRel α) x
    exact (abHom_neg f qx).trans ((congrArg C.neg ihx).trans (abHom_neg g qx).symm)

private theorem freeMap_id (α : Type) : freeMap (fun x : α => x) = abId (freeAb α) := by
  apply freeAb_hom_ext; intro _; rfl

private theorem freeMap_comp {α β γ : Type} (g : β → γ) (f : α → β) :
    abComp (freeMap g) (freeMap f) = freeMap (fun a => g (f a)) := by
  apply freeAb_hom_ext; intro _; rfl

private def fnIter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (fnIter f k x)

private theorem freeMap_iter {α : Type} (f : α → α) :
    ∀ k : Nat, abIter (freeMap f) k = freeMap (fnIter f k)
  | 0 => (freeMap_id α).symm
  | k + 1 => by
    change abComp (freeMap f) (abIter (freeMap f) k) = _
    rw [freeMap_iter f k, freeMap_comp]
    apply freeAb_hom_ext; intro a; rfl

private def abInt : Ab where
  carrier := Int
  zero := 0
  add := (· + ·)
  neg := (- ·)
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_comm := Int.add_comm
  neg_add_cancel := Int.add_left_neg

-- Cyclic nerve of the group `Bool` (Z/2Z under `xor`)
private def bnObj (n : Nat) : Type := Fin (n + 1) → Bool

private def bnD (n : Nat) (i : Fin (n + 2)) (w : bnObj (n + 1)) : bnObj n :=
  fun k =>
    if _ : i.val = n + 1 then
      if _ : k.val = 0 then xor (w ⟨n + 1, Nat.lt_succ_self _⟩) (w ⟨0, Nat.zero_lt_succ _⟩)
      else w ⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self _)⟩
    else
      if _ : k.val < i.val then w ⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self _)⟩
      else if _ : k.val = i.val then
        xor (w ⟨i.val, i.isLt⟩) (w ⟨i.val + 1, by omega⟩)
      else w ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩

private def bnS (n : Nat) (i : Fin (n + 1)) (w : bnObj n) : bnObj (n + 1) :=
  fun k =>
    if _ : k.val ≤ i.val then w ⟨k.val, by omega⟩
    else if _ : k.val = i.val + 1 then false
    else w ⟨k.val - 1, by omega⟩

private def bnT (n : Nat) (w : bnObj n) : bnObj n :=
  fun k =>
    if _ : k.val = 0 then w ⟨n, Nat.lt_succ_self _⟩
    else w ⟨k.val - 1, by omega⟩

private theorem bnT_iter (n : Nat) :
    ∀ (m : Nat), m ≤ n + 1 → ∀ (w : bnObj n) (k : Fin (n + 1)),
      fnIter (bnT n) m w k =
        w ⟨if k.val < m then k.val + (n + 1) - m else k.val - m, by split_ifs <;> omega⟩ := by
  intro m
  induction m with
  | zero =>
    intro _ w k
    apply congrArg w; apply Fin.ext; dsimp
  | succ m ih =>
    intro hm w k
    change bnT n (fnIter (bnT n) m w) k = _
    dsimp only [bnT]
    by_cases hk : k.val = 0
    · rw [dif_pos hk, ih (by omega)]
      apply congrArg w; apply Fin.ext; dsimp; split_ifs <;> omega
    · rw [dif_neg hk, ih (by omega)]
      apply congrArg w; apply Fin.ext; dsimp; split_ifs <;> omega

private theorem fin_arg_eq {m : Nat} (w : Fin m → Bool) {a b : Nat}
    (ha : a < m) (hb : b < m) (h : a = b) : w ⟨a, ha⟩ = w ⟨b, hb⟩ :=
  congrArg w (Fin.ext h)

private theorem bn_d_d (n : Nat) (i : Fin (n + 2)) (j : Fin (n + 3)) (hij : i.val < j.val)
    (w : bnObj (n + 2)) (k : Fin (n + 1)) :
    bnD n i (bnD (n + 1) j w) k =
      bnD n ⟨j.val - 1, by omega⟩ (bnD (n + 1) ⟨i.val, by omega⟩ w) k := by
  dsimp only [bnD]
  by_cases hj : j.val = n + 1 + 1
  · have hj1 : j.val - 1 = n + 1 := by omega
    have hi2 : i.val ≠ n + 1 + 1 := by omega
    simp only [dif_pos hj, dif_pos hj1, dif_neg hi2]
    by_cases hi : i.val = n + 1
    · simp only [dif_pos hi]
      by_cases hk0 : k.val = 0
      · simp only [dif_pos hk0, dif_neg (by omega : ¬ n + 1 = 0),
          dif_neg (by omega : ¬ n + 1 < i.val), dif_pos hi.symm,
          dif_pos (by omega : (0 : Nat) < i.val), dite_true]
        rw [Bool.xor_assoc]
        congr 1
        · exact fin_arg_eq w _ _ (by omega)
        · congr 1 <;> exact fin_arg_eq w _ _ (by omega)
      · simp only [dif_neg hk0, dif_pos (by omega : k.val < i.val)]
    · simp only [dif_neg hi]
      by_cases hk0 : k.val = 0
      · simp only [dif_pos hk0]
        by_cases hi0 : i.val = 0
        · simp only [dif_neg (by omega : ¬ k.val < i.val), dif_pos (by omega : k.val = i.val),
            dif_pos (by omega : i.val = 0), dif_neg (by omega : ¬ i.val + 1 = 0),
            dif_neg (by omega : ¬ n + 1 < i.val), dif_neg (by omega : ¬ n + 1 = i.val),
            dif_neg (by omega : ¬ (0 : Nat) < i.val), dif_pos hi0.symm]
          rw [Bool.xor_assoc]
          congr 1; congr 1; exact fin_arg_eq w _ _ (by omega)
        · simp only [dif_pos (by omega : k.val < i.val),
            dif_neg (by omega : ¬ n + 1 < i.val), dif_neg (by omega : ¬ n + 1 = i.val),
            dif_pos (by omega : (0 : Nat) < i.val)]
      · simp only [dif_neg hk0]
        by_cases hki : k.val < i.val
        · simp only [dif_pos hki]
        · by_cases hke : k.val = i.val
          · simp only [dif_neg hki, dif_pos hke,
              dif_neg (by omega : ¬ i.val = 0), dif_neg (by omega : ¬ i.val + 1 = 0)]
          · simp only [dif_neg hki, dif_neg hke, dif_neg (by omega : ¬ k.val + 1 = 0)]
  · have hi : i.val ≠ n + 1 := by omega
    have hj1 : j.val - 1 ≠ n + 1 := by omega
    have hi2 : i.val ≠ n + 1 + 1 := by omega
    simp only [dif_neg hj, dif_neg hi, dif_neg hj1, dif_neg hi2]
    by_cases hki : k.val < i.val
    · simp only [dif_pos hki, dif_pos (by omega : k.val < j.val - 1),
        dif_pos (by omega : k.val < j.val)]
    · by_cases hke : k.val = i.val
      · simp only [dif_neg hki, dif_pos hke]
        by_cases hji : j.val = i.val + 1
        · simp only [dif_neg (by omega : ¬ k.val < j.val - 1), dif_pos (by omega : k.val = j.val - 1),
            dif_pos (by omega : i.val < j.val),
            dif_neg (by omega : ¬ i.val + 1 < j.val), dif_pos hji.symm,
            dif_neg (by omega : ¬ j.val - 1 < i.val), dif_pos (by omega : j.val - 1 = i.val),
            dif_neg (by omega : ¬ j.val - 1 + 1 < i.val), dif_neg (by omega : ¬ j.val - 1 + 1 = i.val)]
          rw [Bool.xor_assoc]
          congr 1; congr 1 <;> exact fin_arg_eq w _ _ (by omega)
        · simp only [dif_pos (by omega : k.val < j.val - 1),
            dif_pos (by omega : i.val < j.val), dif_pos (by omega : i.val + 1 < j.val)]
      · simp only [dif_neg hki, dif_neg hke]
        by_cases hkj : k.val < j.val - 1
        · simp only [dif_pos hkj, dif_pos (by omega : k.val + 1 < j.val)]
        · by_cases hkje : k.val = j.val - 1
          · simp only [dif_neg hkj, dif_pos hkje,
              dif_neg (by omega : ¬ k.val + 1 < j.val), dif_pos (by omega : k.val + 1 = j.val),
              dif_neg (by omega : ¬ j.val - 1 < i.val), dif_neg (by omega : ¬ j.val - 1 = i.val),
              dif_neg (by omega : ¬ j.val - 1 + 1 < i.val), dif_neg (by omega : ¬ j.val - 1 + 1 = i.val)]
            congr 1 <;> exact fin_arg_eq w _ _ (by omega)
          · simp only [dif_neg hkj, dif_neg hkje,
              dif_neg (by omega : ¬ k.val + 1 < j.val), dif_neg (by omega : ¬ k.val + 1 = j.val),
              dif_neg (by omega : ¬ k.val + 1 < i.val), dif_neg (by omega : ¬ k.val + 1 = i.val)]

private theorem bn_s_s (n : Nat) (i j : Fin (n + 1)) (hij : i.val ≤ j.val)
    (w : bnObj n) (k : Fin (n + 3)) :
    bnS (n + 1) ⟨i.val, by omega⟩ (bnS n j w) k =
      bnS (n + 1) ⟨j.val + 1, by omega⟩ (bnS n i w) k := by
  dsimp only [bnS]
  by_cases h1 : k.val ≤ i.val
  · simp only [dif_pos h1, dif_pos (by omega : k.val ≤ j.val + 1), dif_pos (by omega : k.val ≤ j.val)]
  · by_cases h2 : k.val = i.val + 1
    · simp only [dif_neg h1, dif_pos h2, dif_pos (by omega : k.val ≤ j.val + 1)]
    · simp only [dif_neg h1, dif_neg h2]
      by_cases h3 : k.val ≤ j.val + 1
      · simp only [dif_pos h3, dif_pos (by omega : k.val - 1 ≤ j.val)]
      · by_cases h4 : k.val = j.val + 2
        · simp only [dif_neg h3, dif_pos (by omega : k.val = j.val + 1 + 1),
            dif_neg (by omega : ¬ k.val - 1 ≤ j.val), dif_pos (by omega : k.val - 1 = j.val + 1)]
        · simp only [dif_neg h3, dif_neg (by omega : ¬ k.val = j.val + 1 + 1),
            dif_neg (by omega : ¬ k.val - 1 ≤ j.val), dif_neg (by omega : ¬ k.val - 1 = j.val + 1),
            dif_neg (by omega : ¬ k.val - 1 ≤ i.val), dif_neg (by omega : ¬ k.val - 1 = i.val + 1)]

private theorem bn_d_s_lt (m : Nat) (i : Fin (m + 3)) (j : Fin (m + 2)) (hij : i.val < j.val)
    (w : bnObj (m + 1)) (k : Fin (m + 2)) :
    bnD (m + 1) i (bnS (m + 1) j w) k =
      bnS m ⟨j.val - 1, by omega⟩ (bnD m ⟨i.val, by omega⟩ w) k := by
  dsimp only [bnD, bnS]
  simp only [dif_neg (by omega : i.val ≠ m + 1 + 1), dif_neg (by omega : i.val ≠ m + 1)]
  by_cases h1 : k.val < i.val
  · simp only [dif_pos h1, dif_pos (by omega : k.val ≤ j.val - 1), dif_pos (by omega : k.val ≤ j.val)]
  · by_cases h2 : k.val = i.val
    · simp only [dif_neg h1, dif_pos h2, dif_pos (by omega : k.val ≤ j.val - 1),
        dif_pos (by omega : i.val ≤ j.val), dif_pos (by omega : i.val + 1 ≤ j.val)]
    · simp only [dif_neg h1, dif_neg h2]
      by_cases h3 : k.val ≤ j.val - 1
      · simp only [dif_pos h3, dif_pos (by omega : k.val + 1 ≤ j.val)]
      · by_cases h4 : k.val = j.val
        · simp only [dif_neg h3, dif_pos (by omega : k.val = j.val - 1 + 1),
            dif_neg (by omega : ¬ k.val + 1 ≤ j.val), dif_pos (by omega : k.val + 1 = j.val + 1)]
        · simp only [dif_neg h3, dif_neg (by omega : ¬ k.val = j.val - 1 + 1),
            dif_neg (by omega : ¬ k.val + 1 ≤ j.val), dif_neg (by omega : ¬ k.val + 1 = j.val + 1),
            dif_neg (by omega : ¬ k.val - 1 < i.val), dif_neg (by omega : ¬ k.val - 1 = i.val)]
          exact fin_arg_eq w _ _ (by omega)

private theorem bn_d_s_gt (m : Nat) (i : Fin (m + 3)) (j : Fin (m + 2)) (hij : j.val + 1 < i.val)
    (w : bnObj (m + 1)) (k : Fin (m + 2)) :
    bnD (m + 1) i (bnS (m + 1) j w) k =
      bnS m ⟨j.val, by omega⟩ (bnD m ⟨i.val - 1, by omega⟩ w) k := by
  dsimp only [bnD, bnS]
  by_cases hi : i.val = m + 1 + 1
  · simp only [dif_pos hi, dif_pos (by omega : i.val - 1 = m + 1)]
    by_cases hk0 : k.val = 0
    · simp only [dif_pos hk0, dif_pos (by omega : k.val ≤ j.val),
        dif_neg (by omega : ¬ m + 1 + 1 ≤ j.val), dif_neg (by omega : ¬ m + 1 + 1 = j.val + 1),
        dif_pos (by omega : (0 : Nat) ≤ j.val)]
      congr 1
    · simp only [dif_neg hk0]
      by_cases hkj : k.val ≤ j.val
      · simp only [dif_pos hkj]
      · by_cases hk2 : k.val = j.val + 1
        · simp only [dif_neg hkj, dif_pos hk2]
        · simp only [dif_neg hkj, dif_neg hk2, dif_neg (by omega : ¬ k.val - 1 = 0)]
  · simp only [dif_neg hi, dif_neg (by omega : i.val - 1 ≠ m + 1)]
    by_cases hkj : k.val ≤ j.val
    · simp only [dif_pos (by omega : k.val < i.val), dif_pos hkj, dif_pos (by omega : k.val < i.val - 1)]
    · by_cases hk2 : k.val = j.val + 1
      · simp only [dif_pos (by omega : k.val < i.val), dif_neg hkj, dif_pos hk2]
      · simp only [dif_neg hkj, dif_neg hk2]
        by_cases hki : k.val < i.val
        · simp only [dif_pos hki, dif_pos (by omega : k.val - 1 < i.val - 1)]
        · by_cases hke : k.val = i.val
          · simp only [dif_neg hki, dif_pos hke,
              dif_neg (by omega : ¬ i.val ≤ j.val), dif_neg (by omega : ¬ i.val = j.val + 1),
              dif_neg (by omega : ¬ i.val + 1 ≤ j.val), dif_neg (by omega : ¬ i.val + 1 = j.val + 1),
              dif_neg (by omega : ¬ k.val - 1 < i.val - 1), dif_pos (by omega : k.val - 1 = i.val - 1)]
            congr 1 <;> exact fin_arg_eq w _ _ (by omega)
          · simp only [dif_neg hki, dif_neg hke,
              dif_neg (by omega : ¬ k.val + 1 ≤ j.val), dif_neg (by omega : ¬ k.val + 1 = j.val + 1),
              dif_neg (by omega : ¬ k.val - 1 < i.val - 1), dif_neg (by omega : ¬ k.val - 1 = i.val - 1)]
            exact fin_arg_eq w _ _ (by omega)

private theorem bn_s_succ_t (n : Nat) (i : Fin n) (w : bnObj n) (k : Fin (n + 2)) :
    bnS n ⟨i.val + 1, by omega⟩ (bnT n w) k = bnT (n + 1) (bnS n ⟨i.val, by omega⟩ w) k := by
  dsimp only [bnS, bnT]
  by_cases hk0 : k.val = 0
  · simp only [dif_pos (by omega : k.val ≤ i.val + 1), dif_pos hk0,
      dif_neg (by omega : ¬ n + 1 ≤ i.val), dif_neg (by omega : ¬ n + 1 = i.val + 1)]
    exact fin_arg_eq w _ _ (by omega)
  · simp only [dif_neg hk0]
    by_cases h1 : k.val ≤ i.val + 1
    · simp only [dif_pos h1, dif_pos (by omega : k.val - 1 ≤ i.val)]
    · by_cases h2 : k.val = i.val + 2
      · simp only [dif_neg h1, dif_pos (by omega : k.val = i.val + 1 + 1),
          dif_neg (by omega : ¬ k.val - 1 ≤ i.val), dif_pos (by omega : k.val - 1 = i.val + 1)]
      · simp only [dif_neg h1, dif_neg (by omega : ¬ k.val = i.val + 1 + 1),
          dif_neg (by omega : ¬ k.val - 1 = 0),
          dif_neg (by omega : ¬ k.val - 1 ≤ i.val), dif_neg (by omega : ¬ k.val - 1 = i.val + 1)]

private def boolNerveCyclic : CyclicAb where
  obj n := freeAb (bnObj n)
  d n i := freeMap (bnD n i)
  s n i := freeMap (bnS n i)
  t n := freeMap (bnT n)
  d_d n i j hij := by
    rw [freeMap_comp, freeMap_comp]
    apply freeAb_hom_ext; intro w; apply congrArg freeOf; funext k
    exact bn_d_d n i j hij w k
  s_s n i j hij := by
    rw [freeMap_comp, freeMap_comp]
    apply freeAb_hom_ext; intro w; apply congrArg freeOf; funext k
    exact bn_s_s n i j hij w k
  d_s_lt n i j hij := by
    cases n with
    | zero => exact False.elim (by omega)
    | succ m =>
      dsimp only; rw [freeMap_comp, freeMap_comp]
      apply freeAb_hom_ext; intro w; apply congrArg freeOf; funext k
      exact bn_d_s_lt m i j hij w k
  d_s_eq n j := by
    rw [freeMap_comp]
    apply freeAb_hom_ext; intro w; apply congrArg freeOf; funext k
    dsimp only [bnD, bnS]
    simp only [dif_neg (by omega : j.val ≠ n + 1)]
    by_cases h1 : k.val < j.val
    · simp only [dif_pos h1, dif_pos (by omega : k.val ≤ j.val)]
    · by_cases h2 : k.val = j.val
      · simp only [dif_neg h1, dif_pos h2, dif_pos (by omega : j.val ≤ j.val),
          dif_neg (by omega : ¬ j.val + 1 ≤ j.val), dite_true, Bool.xor_false]
        exact fin_arg_eq w _ _ (by omega)
      · simp only [dif_neg h1, dif_neg h2, dif_neg (by omega : ¬ k.val + 1 ≤ j.val),
          dif_neg (by omega : ¬ k.val + 1 = j.val + 1)]
        exact fin_arg_eq w _ _ (by omega)
  d_s_succ n j := by
    rw [freeMap_comp]
    apply freeAb_hom_ext; intro w; apply congrArg freeOf; funext k
    dsimp only [bnD, bnS]
    by_cases hj : j.val = n
    · simp only [dif_pos (by omega : j.val + 1 = n + 1)]
      by_cases hk0 : k.val = 0
      · simp only [dif_pos hk0, dif_neg (by omega : ¬ n + 1 ≤ j.val),
          dif_pos (by omega : n + 1 = j.val + 1), dif_pos (by omega : (0 : Nat) ≤ j.val), Bool.false_xor]
        exact fin_arg_eq w _ _ (by omega)
      · simp only [dif_neg hk0, dif_pos (by omega : k.val ≤ j.val)]
    · simp only [dif_neg (by omega : j.val + 1 ≠ n + 1)]
      by_cases h1 : k.val < j.val + 1
      · simp only [dif_pos h1, dif_pos (by omega : k.val ≤ j.val)]
      · by_cases h2 : k.val = j.val + 1
        · simp only [dif_neg h1, dif_pos h2, dif_neg (by omega : ¬ j.val + 1 ≤ j.val),
            dite_true, dif_neg (by omega : ¬ j.val + 1 + 1 ≤ j.val),
            dif_neg (by omega : ¬ j.val + 1 + 1 = j.val + 1), Bool.false_xor]
          exact fin_arg_eq w _ _ (by omega)
        · simp only [dif_neg h1, dif_neg h2, dif_neg (by omega : ¬ k.val + 1 ≤ j.val),
            dif_neg (by omega : ¬ k.val + 1 = j.val + 1)]
          exact fin_arg_eq w _ _ (by omega)
  d_s_gt n i j hij := by
    cases n with
    | zero => exact False.elim (by omega)
    | succ m =>
      dsimp only; rw [freeMap_comp, freeMap_comp]
      apply freeAb_hom_ext; intro w; apply congrArg freeOf; funext k
      exact bn_d_s_gt m i j hij w k
  t_pow n := by
    rw [freeMap_iter]
    apply freeAb_hom_ext; intro w; apply congrArg freeOf; funext k
    rw [bnT_iter n (n + 1) (Nat.le_refl _)]
    apply congrArg w; apply Fin.ext; dsimp; rw [if_pos k.isLt]; omega
  d_zero_t n := by
    rw [freeMap_comp]
    apply freeAb_hom_ext; intro w; apply congrArg freeOf; funext k
    dsimp only [bnD, bnT]
    simp only [dif_neg (by omega : (0 : Nat) ≠ n + 1), dite_true]
    by_cases hk0 : k.val = 0
    · simp only [dif_neg (by omega : ¬ k.val < 0), dif_pos hk0, dif_neg (Nat.succ_ne_zero 0)]
    · simp only [dif_neg (by omega : ¬ k.val < 0), dif_neg hk0, dif_neg (Nat.succ_ne_zero k.val)]
      exact fin_arg_eq w _ _ (by omega)
  d_succ_t n i := by
    rw [freeMap_comp, freeMap_comp]
    apply freeAb_hom_ext; intro w; apply congrArg freeOf; funext k
    dsimp only [bnD, bnT]
    by_cases hi : i.val = n
    · simp only [dif_pos (by omega : i.val + 1 = n + 1), dif_neg (by omega : i.val ≠ n + 1)]
      by_cases hk0 : k.val = 0
      · simp only [dif_pos hk0, dif_neg (Nat.succ_ne_zero n), dite_true,
          dif_neg (by omega : ¬ n < i.val), dif_pos hi.symm]
        congr 1 <;> exact fin_arg_eq w _ _ (by omega)
      · simp only [dif_neg hk0, dif_pos (by omega : k.val - 1 < i.val)]
    · simp only [dif_neg (by omega : i.val + 1 ≠ n + 1), dif_neg (by omega : i.val ≠ n + 1)]
      by_cases hk0 : k.val = 0
      · simp only [dif_pos (by omega : k.val < i.val + 1), dif_pos hk0,
          dif_neg (by omega : ¬ n < i.val), dif_neg (by omega : ¬ n = i.val)]
      · simp only [dif_neg hk0]
        by_cases hki : k.val < i.val + 1
        · simp only [dif_pos hki, dif_pos (by omega : k.val - 1 < i.val)]
        · by_cases hke : k.val = i.val + 1
          · simp only [dif_neg hki, dif_pos hke,
              dif_neg (Nat.succ_ne_zero i.val), dif_neg (Nat.succ_ne_zero (i.val + 1)),
              dif_neg (by omega : ¬ k.val - 1 < i.val), dif_pos (by omega : k.val - 1 = i.val)]
            congr 1
          · simp only [dif_neg hki, dif_neg hke, dif_neg (Nat.succ_ne_zero k.val),
              dif_neg (by omega : ¬ k.val - 1 < i.val), dif_neg (by omega : ¬ k.val - 1 = i.val)]
            exact fin_arg_eq w _ _ (by omega)
  s_zero_t n := by
    rw [freeMap_comp, freeMap_comp, freeMap_comp]
    apply freeAb_hom_ext; intro w; apply congrArg freeOf; funext k
    dsimp only [bnS, bnT]
    by_cases hk0 : k.val = 0
    · simp only [dif_pos (by omega : k.val ≤ 0), dif_pos hk0,
        dif_neg (Nat.succ_ne_zero n), dif_pos (by omega : n + 1 - 1 ≤ n)]
      exact fin_arg_eq w _ _ (by omega)
    · by_cases hk1 : k.val = 1
      · simp only [dif_neg (by omega : ¬ k.val ≤ 0), dif_pos (by omega : k.val = 0 + 1), dif_neg hk0,
          dif_pos (by omega : k.val - 1 = 0), dif_neg (by omega : ¬ n + 1 ≤ n), dite_true]
      · simp only [dif_neg (by omega : ¬ k.val ≤ 0), dif_neg (by omega : ¬ k.val = 0 + 1), dif_neg hk0,
          dif_neg (by omega : ¬ k.val - 1 = 0), dif_pos (by omega : k.val - 1 - 1 ≤ n)]
  s_succ_t n i := by
    rw [freeMap_comp, freeMap_comp]
    apply freeAb_hom_ext; intro w; apply congrArg freeOf; funext k
    exact bn_s_succ_t n i w k

private def bnElem01 : bnObj 1 := fun k => if k.val = 0 then false else true
private def bnElem10 : bnObj 1 := fun k => if k.val = 0 then true else false

private def bnEval (target : bnObj 1) : AbHom (boolNerveCyclic.obj 1) abInt :=
  freeLift (fun w =>
    if (w ⟨0, Nat.zero_lt_succ 1⟩ == target ⟨0, Nat.zero_lt_succ 1⟩) &&
       (w ⟨1, Nat.lt_succ_self 1⟩ == target ⟨1, Nat.lt_succ_self 1⟩)
    then (1 : Int) else (0 : Int))

private def bnPairEval :
    AbHom (AbTensor (boolNerveCyclic.obj 1) (boolNerveCyclic.obj 1)) abInt :=
  abTensorLift (fun a b => Int.mul ((bnEval bnElem10).toFun a) ((bnEval bnElem01).toFun b))
    (fun b => by
      change Int.mul ((bnEval bnElem10).toFun (boolNerveCyclic.obj 1).zero) _ = 0
      rw [(bnEval bnElem10).map_zero]; exact Int.zero_mul _)
    (fun a => by
      change Int.mul _ ((bnEval bnElem01).toFun (boolNerveCyclic.obj 1).zero) = 0
      rw [(bnEval bnElem01).map_zero]; exact Int.mul_zero _)
    (fun a₁ a₂ b => by
      change Int.mul ((bnEval bnElem10).toFun ((boolNerveCyclic.obj 1).add a₁ a₂)) _ = _
      rw [(bnEval bnElem10).map_add]; exact Int.add_mul _ _ _)
    (fun a b₁ b₂ => by
      change Int.mul _ ((bnEval bnElem01).toFun ((boolNerveCyclic.obj 1).add b₁ b₂)) = _
      rw [(bnEval bnElem01).map_add]; exact Int.mul_add _ _ _)

private def bnPairEvalInt
    (x : (AbTensor (boolNerveCyclic.obj 1) (boolNerveCyclic.obj 1)).carrier) : Int :=
  bnPairEval.toFun x

private theorem alexWhitney_not_comm_B :
    ∃ (X Y : CyclicAb) (z : (diagObj X Y 1).carrier),
      (alexWhitney X Y 2).toFun ((diagConnes X Y 1).toFun z) ≠
        (totConnes X Y 1).toFun ((alexWhitney X Y 1).toFun z) := by
  refine ⟨boolNerveCyclic, boolNerveCyclic, abTmul (freeOf bnElem01) (freeOf bnElem01), ?_⟩
  intro h
  have h1 : bnPairEvalInt ((totProj boolNerveCyclic boolNerveCyclic 2 ⟨1, by omega⟩).toFun
      ((alexWhitney boolNerveCyclic boolNerveCyclic 2).toFun
        ((diagConnes boolNerveCyclic boolNerveCyclic 1).toFun
          (abTmul (freeOf bnElem01) (freeOf bnElem01))))) =
      bnPairEvalInt ((totProj boolNerveCyclic boolNerveCyclic 2 ⟨1, by omega⟩).toFun
        ((totConnes boolNerveCyclic boolNerveCyclic 1).toFun
          ((alexWhitney boolNerveCyclic boolNerveCyclic 1).toFun
            (abTmul (freeOf bnElem01) (freeOf bnElem01))))) :=
    congrArg (fun u => bnPairEvalInt ((totProj boolNerveCyclic boolNerveCyclic 2 ⟨1, by omega⟩).toFun u)) h
  have hLHS : bnPairEvalInt ((totProj boolNerveCyclic boolNerveCyclic 2 ⟨1, by omega⟩).toFun
      ((alexWhitney boolNerveCyclic boolNerveCyclic 2).toFun
        ((diagConnes boolNerveCyclic boolNerveCyclic 1).toFun
          (abTmul (freeOf bnElem01) (freeOf bnElem01))))) = 2 := by
    rfl
  have hRHS : bnPairEvalInt ((totProj boolNerveCyclic boolNerveCyclic 2 ⟨1, by omega⟩).toFun
      ((totConnes boolNerveCyclic boolNerveCyclic 1).toFun
        ((alexWhitney boolNerveCyclic boolNerveCyclic 1).toFun
          (abTmul (freeOf bnElem01) (freeOf bnElem01))))) = 1 := by
    rfl
  rw [hLHS, hRHS] at h1
  omega

/-!
## Section 4: Pillar 3 — Explicit Homological Perturbation & Bauval `A_∞` Extension
-/

private def seriesZero (M N : MixedComplex) : SeriesMap M N :=
  fun k n => abZero (M.obj n) (N.obj (n + 2 * k))

private def seriesAdd {M N : MixedComplex} (f g : SeriesMap M N) : SeriesMap M N :=
  fun k n => abAdd (f k n) (g k n)

private def seriesNeg {M N : MixedComplex} (f : SeriesMap M N) : SeriesMap M N :=
  fun k n => abNeg (f k n)

private def seriesSub {M N : MixedComplex} (f g : SeriesMap M N) : SeriesMap M N :=
  fun k n => abSub (f k n) (g k n)

private def seriesHomZero (M N : MixedComplex) : SeriesHomotopy M N :=
  fun k n => abZero (M.obj n) (N.obj (n + 2 * k + 1))

private def seriesHomAdd {M N : MixedComplex} (H₁ H₂ : SeriesHomotopy M N) : SeriesHomotopy M N :=
  fun k n => abAdd (H₁ k n) (H₂ k n)

private theorem seriesMap_ext {M N : MixedComplex} {f g : SeriesMap M N}
    (h : ∀ k n, f k n = g k n) : f = g :=
  funext (fun k => funext (fun n => h k n))

private theorem abFinSum_zero_fn {A B : Ab} (m : Nat) :
    abFinSum m (fun _ : Fin m => abZero A B) = abZero A B := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change abAdd (abFinSum m (fun _ => abZero A B)) (abZero A B) = _
    rw [ih, abAdd_zero]

private theorem abFinSum_single {A B : Ab} (m : Nat) (g : Fin m → AbHom A B) (i₀ : Fin m)
    (hz : ∀ i : Fin m, i ≠ i₀ → g i = abZero A B) :
    abFinSum m g = g i₀ := by
  induction m with
  | zero => exact Fin.elim0 i₀
  | succ m ih =>
    change abAdd (abFinSum m (fun i => g i.castSucc)) (g ⟨m, Nat.lt_succ_self m⟩) = _
    by_cases hlast : i₀.val = m
    · have hi0 : i₀ = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hlast
      subst hi0
      have hpre : abFinSum m (fun i => g i.castSucc) = abZero A B := by
        have heq : (fun i : Fin m => g i.castSucc) = (fun _ => abZero A B) := by
          funext i; apply hz; intro heq; have := congrArg Fin.val heq; dsimp at this; omega
        rw [heq, abFinSum_zero_fn]
      rw [hpre, abZero_add]
    · have hlt : i₀.val < m := by omega
      have hlast0 : g ⟨m, Nat.lt_succ_self m⟩ = abZero A B := by
        apply hz; intro heq; exact hlast (congrArg Fin.val heq).symm
      rw [hlast0, abAdd_zero]
      have hih := ih (fun i => g i.castSucc) ⟨i₀.val, hlt⟩ (fun i hne => by
        apply hz; intro heq; apply hne; apply Fin.ext; exact congrArg (fun x : Fin (m + 1) => x.val) heq)
      exact hih

private theorem abFinSum_sub {A B : Ab} (m : Nat) (f g : Fin m → AbHom A B) :
    abFinSum m (fun i => abSub (f i) (g i)) = abSub (abFinSum m f) (abFinSum m g) := by
  unfold abSub; rw [abFinSum_add, abFinSum_neg]

private theorem abFinSum_tri_swap {A B : Ab} (k : Nat)
    (F : (a b : Nat) → a + b ≤ k → AbHom A B) :
    abFinSum (k + 1) (fun j =>
      abFinSum (k - j.val + 1) (fun r => F j.val r.val (by omega))) =
    abFinSum (k + 1) (fun s =>
      abFinSum (s.val + 1) (fun j => F j.val (s.val - j.val) (by omega))) := by
  induction k with
  | zero =>
    change abAdd (abZero A B) (abAdd (abZero A B) (F 0 0 _)) =
      abAdd (abZero A B) (abAdd (abZero A B) (F 0 0 _))
    rfl
  | succ k ih =>
    -- Split LHS at j = k + 1, and each inner sum (for j ≤ k) at r = k + 1 - j
    change abAdd
      (abFinSum (k + 1) (fun j =>
        abFinSum (k + 1 - j.val + 1) (fun r => F j.val r.val (by omega))))
      (abFinSum (k + 1 - (k + 1) + 1) (fun r => F (k + 1) r.val (by omega))) =
      abAdd
        (abFinSum (k + 1) (fun s =>
          abFinSum (s.val + 1) (fun j => F j.val (s.val - j.val) (by omega))))
        (abFinSum (k + 2) (fun j => F j.val (k + 1 - j.val) (by omega)))
    have hLsplit :
        abFinSum (k + 1) (fun j =>
          abFinSum (k + 1 - j.val + 1) (fun r => F j.val r.val (by omega))) =
        abAdd
          (abFinSum (k + 1) (fun j =>
            abFinSum (k - j.val + 1) (fun r => F j.val r.val (by omega))))
          (abFinSum (k + 1) (fun j => F j.val (k + 1 - j.val) (by omega))) := by
      rw [← abFinSum_add]
      apply abFinSum_ext; intro j
      have hlen : k + 1 - j.val + 1 = (k - j.val + 1) + 1 := by omega
      rw [abFinSum_congr hlen _ (fun r => F j.val r.val (by omega)) (fun _ => rfl)]
      change abAdd (abFinSum (k - j.val + 1) _) (F j.val (k - j.val + 1) _) = _
      congr 1
      have hval : k - j.val + 1 = k + 1 - j.val := by omega
      have hF : ∀ {b₁ b₂ : Nat} (hb : b₁ = b₂) (h1 : j.val + b₁ ≤ k + 1) (h2 : j.val + b₂ ≤ k + 1),
          F j.val b₁ h1 = F j.val b₂ h2 := fun hb _ _ => by subst hb; rfl
      exact hF hval _ _
    have hLlast :
        abFinSum (k + 1 - (k + 1) + 1) (fun r => F (k + 1) r.val (by omega)) =
        F (k + 1) 0 (by omega) := by
      have hlen : k + 1 - (k + 1) + 1 = 1 := by omega
      rw [abFinSum_congr hlen _ (fun r => F (k + 1) r.val (by omega)) (fun _ => rfl)]
      change abAdd (abZero A B) (F (k + 1) 0 _) = _
      rw [abZero_add]
    rw [hLsplit, hLlast, abAdd_assoc]
    congr 1
    · exact ih (fun a b hab => F a b (Nat.le_succ_of_le hab))
    · change abAdd (abFinSum (k + 1) (fun j => F j.val (k + 1 - j.val) _)) (F (k + 1) 0 _) =
        abAdd (abFinSum (k + 1) (fun j => F j.val (k + 1 - j.val) _)) (F (k + 1) (k + 1 - (k + 1)) _)
      congr 1
      have hval : 0 = k + 1 - (k + 1) := by omega
      have hF : ∀ {b₁ b₂ : Nat} (hb : b₁ = b₂) (h1 : (k + 1) + b₁ ≤ k + 1) (h2 : (k + 1) + b₂ ≤ k + 1),
          F (k + 1) b₁ h1 = F (k + 1) b₂ h2 := fun hb _ _ => by subst hb; rfl
      exact hF hval _ _

private theorem seriesComp_id_left {M N : MixedComplex} (f : SeriesMap M N) :
    seriesComp (seriesId N) f = f := by
  apply seriesMap_ext; intro k n
  unfold seriesComp
  rw [abFinSum_single (k + 1) _ ⟨0, Nat.zero_lt_succ k⟩ (fun j hne => by
    cases j with | mk jv hlt =>
      cases jv with
      | zero => exact False.elim (hne (Fin.ext rfl))
      | succ j' =>
        change abComp (abCast _) (abComp (abZero _ _) _) = _
        rw [abZero_comp, abComp_zero])]
  change abComp (abCast _) (abComp (abId _) (f (k - 0) n)) = f k n
  rw [abId_comp, abCast_rfl, abId_comp]; rfl

private theorem seriesComp_id_right {M N : MixedComplex} (f : SeriesMap M N) :
    seriesComp f (seriesId M) = f := by
  apply seriesMap_ext; intro k n
  unfold seriesComp
  rw [abFinSum_single (k + 1) _ ⟨k, Nat.lt_succ_self k⟩ (fun j hne => by
    have hne' : k - j.val ≠ 0 := by
      intro h0; apply hne; apply Fin.ext; dsimp; omega
    have hsub : ∃ r, k - j.val = r + 1 := Nat.exists_eq_succ_of_ne_zero hne'
    rcases hsub with ⟨r, hr⟩
    have hz : seriesId M (k - j.val) n = abZero _ _ := by rw [hr]; rfl
    rw [hz, abComp_zero, abComp_zero])]
  dsimp only
  have hsub : k - k = 0 := Nat.sub_self k
  have hfn : ∀ {r : Nat} (hr : r = 0) (hd : (n + 2 * r) + 2 * k = n + 2 * k),
      abComp (abCast (F := N.obj) hd) (abComp (f k (n + 2 * r)) (seriesId M r n)) = f k n := by
    intro r hr hd; subst hr
    change abComp (abCast (F := N.obj) hd) (abComp (f k n) (abId (M.obj n))) = f k n
    rw [abComp_id, abCast_rfl, abId_comp]
  exact hfn hsub _

private theorem abCast_series_shift {P : MixedComplex} {a b c d : Nat}
    (h1 : a = b) (h2 : b + c = d) (g : AbHom (P.obj b) (P.obj (b + c))) :
    abComp (abCast (F := P.obj) h2) (abComp g (abCast (F := P.obj) h1)) =
      abComp (abCast (F := P.obj) h2) (abComp g (abCast (F := P.obj) h1)) := rfl

private theorem seriesComp_assoc {M N P Q : MixedComplex}
    (h : SeriesMap P Q) (g : SeriesMap N P) (f : SeriesMap M N) :
    seriesComp h (seriesComp g f) = seriesComp (seriesComp h g) f := by
  apply seriesMap_ext; intro k n
  unfold seriesComp
  simp only [abComp_finSum, abFinSum_comp]
  -- Rewrite LHS as triangular sum over (j, r) with j + r ≤ k
  have hLHS :
      abFinSum (k + 1) (fun j =>
        abFinSum (k - j.val + 1) (fun r =>
          abComp (abCast (F := Q.obj) (by omega : n + 2 * (k - j.val) + 2 * j.val = n + 2 * k))
            (abComp (h j.val (n + 2 * (k - j.val)))
              (abComp (abCast (F := P.obj) (by omega : n + 2 * (k - j.val - r.val) + 2 * r.val = n + 2 * (k - j.val)))
                (abComp (g r.val (n + 2 * (k - j.val - r.val))) (f (k - j.val - r.val) n)))))) =
      abFinSum (k + 1) (fun j =>
        abFinSum (k - j.val + 1) (fun r =>
          abComp (abCast (F := Q.obj) (by omega : (n + 2 * (k - (j.val + r.val)) + 2 * r.val) + 2 * j.val = n + 2 * k))
            (abComp (h j.val (n + 2 * (k - (j.val + r.val)) + 2 * r.val))
              (abComp (g r.val (n + 2 * (k - (j.val + r.val)))) (f (k - (j.val + r.val)) n))))) := by
    apply abFinSum_ext; intro j
    apply abFinSum_ext; intro r
    have hsub : k - j.val - r.val = k - (j.val + r.val) := Nat.sub_sub k j.val r.val
    have haux : ∀ {d₁ d₂ : Nat} (hd : d₁ = d₂)
        (hcast1 : n + 2 * d₁ + 2 * r.val = n + 2 * (k - j.val))
        (hcast2 : n + 2 * (k - j.val) + 2 * j.val = n + 2 * k)
        (hcast3 : n + 2 * d₂ + 2 * r.val + 2 * j.val = n + 2 * k),
        abComp (abCast (F := Q.obj) hcast2)
          (abComp (h j.val (n + 2 * (k - j.val)))
            (abComp (abCast (F := P.obj) hcast1)
              (abComp (g r.val (n + 2 * d₁)) (f d₁ n)))) =
        abComp (abCast (F := Q.obj) hcast3)
          (abComp (h j.val (n + 2 * d₂ + 2 * r.val))
            (abComp (g r.val (n + 2 * d₂)) (f d₂ n))) := by
      intro d₁ d₂ hd hc1 hc2 hc3; subst hd
      have hcast_h :
          abComp (abCast (F := Q.obj) hc2)
            (abComp (h j.val (n + 2 * (k - j.val))) (abCast (F := P.obj) hc1)) =
          abComp (abCast (F := Q.obj) hc3) (h j.val (n + 2 * d₁ + 2 * r.val)) := by
        have hstep : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (hA : m₂ + 2 * j.val = n + 2 * k)
            (hB : m₁ + 2 * j.val = n + 2 * k),
            abComp (abCast (F := Q.obj) hA) (abComp (h j.val m₂) (abCast (F := P.obj) hm)) =
              abComp (abCast (F := Q.obj) hB) (h j.val m₁) := by
          intro m₁ m₂ hm hA hB; subst hm; rw [abCast_rfl, abComp_id]
        exact hstep hc1 hc2 hc3
      rw [← abComp_assoc (h j.val _), ← abComp_assoc (abCast (F := Q.obj) hc2), hcast_h, abComp_assoc]
    exact haux hsub _ _ _
  have hRHS :
      abFinSum (k + 1) (fun s =>
        abFinSum (s.val + 1) (fun j =>
          abComp (abCast (F := Q.obj) (by omega : (n + 2 * (k - s.val)) + 2 * s.val = n + 2 * k))
            (abComp
              (abComp (abCast (F := Q.obj) (by omega : (n + 2 * (k - s.val)) + 2 * (s.val - j.val) + 2 * j.val = (n + 2 * (k - s.val)) + 2 * s.val))
                (abComp (h j.val ((n + 2 * (k - s.val)) + 2 * (s.val - j.val)))
                  (g (s.val - j.val) (n + 2 * (k - s.val)))))
              (f (k - s.val) n)))) =
      abFinSum (k + 1) (fun s =>
        abFinSum (s.val + 1) (fun j =>
          abComp (abCast (F := Q.obj) (by omega : (n + 2 * (k - (j.val + (s.val - j.val))) + 2 * (s.val - j.val)) + 2 * j.val = n + 2 * k))
            (abComp (h j.val (n + 2 * (k - (j.val + (s.val - j.val))) + 2 * (s.val - j.val)))
              (abComp (g (s.val - j.val) (n + 2 * (k - (j.val + (s.val - j.val)))))
                (f (k - (j.val + (s.val - j.val))) n))))) := by
    apply abFinSum_ext; intro s
    apply abFinSum_ext; intro j
    have hsj : j.val + (s.val - j.val) = s.val := Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)
    have haux : ∀ {s₁ s₂ : Nat} (hs : s₁ = s₂)
        (hc1 : (n + 2 * (k - s₂)) + 2 * (s.val - j.val) + 2 * j.val = (n + 2 * (k - s₂)) + 2 * s.val)
        (hc2 : (n + 2 * (k - s₂)) + 2 * s.val = n + 2 * k)
        (hc3 : (n + 2 * (k - s₁) + 2 * (s.val - j.val)) + 2 * j.val = n + 2 * k),
        abComp (abCast (F := Q.obj) hc2)
          (abComp (abComp (abCast (F := Q.obj) hc1)
            (abComp (h j.val ((n + 2 * (k - s₂)) + 2 * (s.val - j.val)))
              (g (s.val - j.val) (n + 2 * (k - s₂)))))
            (f (k - s₂) n)) =
        abComp (abCast (F := Q.obj) hc3)
          (abComp (h j.val (n + 2 * (k - s₁) + 2 * (s.val - j.val)))
            (abComp (g (s.val - j.val) (n + 2 * (k - s₁))) (f (k - s₁) n))) := by
      intro s₁ s₂ hs hc1 hc2 hc3; subst hs
      rw [abComp_assoc (abCast (F := Q.obj) hc1), ← abComp_assoc (abCast (F := Q.obj) hc2),
        abCast_nat_comp, abComp_assoc (h j.val _)]
    exact haux hsj _ _ _
  rw [hLHS, hRHS]
  exact abFinSum_tri_swap k (fun a b hab =>
    abComp (abCast (F := Q.obj) (by omega : (n + 2 * (k - (a + b)) + 2 * b) + 2 * a = n + 2 * k))
      (abComp (h a (n + 2 * (k - (a + b)) + 2 * b))
        (abComp (g b (n + 2 * (k - (a + b)))) (f (k - (a + b)) n))))

private theorem seriesComp_add_left {M N P : MixedComplex}
    (g₁ g₂ : SeriesMap N P) (f : SeriesMap M N) :
    seriesComp (seriesAdd g₁ g₂) f = seriesAdd (seriesComp g₁ f) (seriesComp g₂ f) := by
  apply seriesMap_ext; intro k n
  unfold seriesComp seriesAdd
  rw [← abFinSum_add]
  apply abFinSum_ext; intro j
  rw [abAdd_comp, abComp_add]

private theorem seriesComp_add_right {M N P : MixedComplex}
    (g : SeriesMap N P) (f₁ f₂ : SeriesMap M N) :
    seriesComp g (seriesAdd f₁ f₂) = seriesAdd (seriesComp g f₁) (seriesComp g f₂) := by
  apply seriesMap_ext; intro k n
  unfold seriesComp seriesAdd
  rw [← abFinSum_add]
  apply abFinSum_ext; intro j
  rw [abComp_add, abComp_add]

private theorem seriesComp_neg_left {M N P : MixedComplex}
    (g : SeriesMap N P) (f : SeriesMap M N) :
    seriesComp (seriesNeg g) f = seriesNeg (seriesComp g f) := by
  apply seriesMap_ext; intro k n
  unfold seriesComp seriesNeg
  rw [← abFinSum_neg]
  apply abFinSum_ext; intro j
  rw [abNeg_comp, abComp_neg]

private theorem seriesComp_neg_right {M N P : MixedComplex}
    (g : SeriesMap N P) (f : SeriesMap M N) :
    seriesComp g (seriesNeg f) = seriesNeg (seriesComp g f) := by
  apply seriesMap_ext; intro k n
  unfold seriesComp seriesNeg
  rw [← abFinSum_neg]
  apply abFinSum_ext; intro j
  rw [abComp_neg, abComp_neg]

private theorem seriesComp_sub_left {M N P : MixedComplex}
    (g₁ g₂ : SeriesMap N P) (f : SeriesMap M N) :
    seriesComp (seriesSub g₁ g₂) f = seriesSub (seriesComp g₁ f) (seriesComp g₂ f) := by
  apply seriesMap_ext; intro k n
  unfold seriesComp seriesSub
  rw [← abFinSum_sub]
  apply abFinSum_ext; intro j
  unfold abSub; rw [abAdd_comp, abNeg_comp, abComp_add, abComp_neg]

private theorem seriesComp_sub_right {M N P : MixedComplex}
    (g : SeriesMap N P) (f₁ f₂ : SeriesMap M N) :
    seriesComp g (seriesSub f₁ f₂) = seriesSub (seriesComp g f₁) (seriesComp g f₂) := by
  apply seriesMap_ext; intro k n
  unfold seriesComp seriesSub
  rw [← abFinSum_sub]
  apply abFinSum_ext; intro j
  unfold abSub; rw [abComp_add, abComp_neg, abComp_add, abComp_neg]

private theorem seriesComp_zero_left {M N P : MixedComplex} (f : SeriesMap M N) :
    seriesComp (seriesZero N P) f = seriesZero M P := by
  apply seriesMap_ext; intro k n
  unfold seriesComp seriesZero
  have heq : (fun j : Fin (k + 1) =>
      abComp (abCast (F := P.obj) (((Nat.add_assoc n (2 * (k - j.val)) (2 * j.val)).trans (congrArg (n + ·) ((Nat.mul_add 2 (k - j.val) j.val).symm.trans (congrArg (2 * ·) (Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt))))))))
        (abComp (abZero (N.obj (n + 2 * (k - j.val))) (P.obj ((n + 2 * (k - j.val)) + 2 * j.val))) (f (k - j.val) n))) =
      (fun _ => abZero (M.obj n) (P.obj (n + 2 * k))) := by
    funext j; rw [abZero_comp, abComp_zero]
  rw [heq, abFinSum_zero_fn]

private theorem seriesComp_zero_right {M N P : MixedComplex} (g : SeriesMap N P) :
    seriesComp g (seriesZero M N) = seriesZero M P := by
  apply seriesMap_ext; intro k n
  unfold seriesComp seriesZero
  have heq : (fun j : Fin (k + 1) =>
      abComp (abCast (F := P.obj) (((Nat.add_assoc n (2 * (k - j.val)) (2 * j.val)).trans (congrArg (n + ·) ((Nat.mul_add 2 (k - j.val) j.val).symm.trans (congrArg (2 * ·) (Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt))))))))
        (abComp (g j.val (n + 2 * (k - j.val))) (abZero (M.obj n) (N.obj (n + 2 * (k - j.val)))))) =
      (fun _ => abZero (M.obj n) (P.obj (n + 2 * k))) := by
    funext j; rw [abComp_zero, abComp_zero]
  rw [heq, abFinSum_zero_fn]

-- Explicit recursive inverse `seriesInv Phi` for any `Phi : SeriesMap N N` with `Phi 0 = id`
private def seriesInv {N : MixedComplex} (Phi : SeriesMap N N) : SeriesMap N N
  | 0, n => abId (N.obj n)
  | k + 1, n =>
    abNeg (abFinSum (k + 1) (fun j =>
      let hdeg : (n + 2 * (j.val + 1)) + 2 * (k - j.val) = n + 2 * (k + 1) := by omega
      abComp (abCast (F := N.obj) hdeg)
        (abComp (seriesInv Phi (k - j.val) (n + 2 * (j.val + 1))) (Phi (j.val + 1) n))))

private theorem seriesInv_zero {N : MixedComplex} (Phi : SeriesMap N N) (n : Nat) :
    seriesInv Phi 0 n = abId (N.obj n) := by
  unfold seriesInv; rfl

private theorem seriesInv_succ {N : MixedComplex} (Phi : SeriesMap N N) (k n : Nat) :
    seriesInv Phi (k + 1) n =
      abNeg (abFinSum (k + 1) (fun j =>
        abComp (abCast (F := N.obj) (by omega : (n + 2 * (j.val + 1)) + 2 * (k - j.val) = n + 2 * (k + 1)))
          (abComp (seriesInv Phi (k - j.val) (n + 2 * (j.val + 1))) (Phi (j.val + 1) n)))) := by
  rw [seriesInv]

private theorem seriesInv_comp_right {N : MixedComplex} (Phi : SeriesMap N N)
    (h0 : ∀ n, Phi 0 n = abId (N.obj n)) :
    seriesComp (seriesInv Phi) Phi = seriesId N := by
  apply seriesMap_ext; intro k n
  cases k with
  | zero =>
    unfold seriesComp seriesId
    change abAdd (abZero _ _) (abComp (abCast _) (abComp (seriesInv Phi 0 _) (Phi 0 n))) = abId _
    rw [abZero_add, seriesInv_zero, h0 n, abId_comp, abCast_rfl, abId_comp]
  | succ k =>
    unfold seriesComp seriesId
    -- Split off the last term j = k + 1 from the sum of length k + 2
    change abAdd (abFinSum (k + 1) (fun j =>
      abComp (abCast (F := N.obj) _)
        (abComp (seriesInv Phi j.val (n + 2 * (k + 1 - j.val))) (Phi (k + 1 - j.val) n))))
      (abComp (abCast (F := N.obj) _)
        (abComp (seriesInv Phi (k + 1) (n + 2 * (k + 1 - (k + 1)))) (Phi (k + 1 - (k + 1)) n))) =
      abZero _ _
    have hlast :
        abComp (abCast (F := N.obj) (by omega : n + 2 * (k + 1 - (k + 1)) + 2 * (k + 1) = n + 2 * (k + 1)))
          (abComp (seriesInv Phi (k + 1) (n + 2 * (k + 1 - (k + 1)))) (Phi (k + 1 - (k + 1)) n)) =
        seriesInv Phi (k + 1) n := by
      have haux : ∀ {r : Nat} (hr : r = 0) (hd : (n + 2 * r) + 2 * (k + 1) = n + 2 * (k + 1)),
          abComp (abCast (F := N.obj) hd) (abComp (seriesInv Phi (k + 1) (n + 2 * r)) (Phi r n)) =
            seriesInv Phi (k + 1) n := by
        intro r hr hd; subst hr; rw [h0 n, abComp_id, abCast_rfl, abId_comp]; rfl
      exact haux (Nat.sub_self (k + 1)) _
    rw [hlast]
    -- Reverse index in `seriesInv Phi (k + 1) n`: `j' = k - j`
    have hrev :
        abFinSum (k + 1) (fun j =>
          abComp (abCast (F := N.obj) (by omega : (n + 2 * (k + 1 - j.val)) + 2 * j.val = n + 2 * (k + 1)))
            (abComp (seriesInv Phi j.val (n + 2 * (k + 1 - j.val))) (Phi (k + 1 - j.val) n))) =
        abFinSum (k + 1) (fun j =>
          abComp (abCast (F := N.obj) (by omega : (n + 2 * (j.val + 1)) + 2 * (k - j.val) = n + 2 * (k + 1)))
            (abComp (seriesInv Phi (k - j.val) (n + 2 * (j.val + 1))) (Phi (j.val + 1) n))) := by
      -- Prove via abFinSum_reverse!
      have hrevs : ∀ {A B : Ab} (m : Nat) (g : Fin m → AbHom A B),
          abFinSum m g = abFinSum m (fun i => g ⟨m - 1 - i.val, by omega⟩) := by
        intro A B m
        induction m with
        | zero => intro _; rfl
        | succ m ih =>
          intro g
          rw [abFinSum_succ_first (g := fun i : Fin (m + 1) => g ⟨m + 1 - 1 - i.val, by omega⟩)]
          change abAdd (abFinSum m (fun i => g i.castSucc)) (g ⟨m, Nat.lt_succ_self m⟩) =
            abAdd (g ⟨m + 1 - 1 - 0, by omega⟩) (abFinSum m (fun i => g ⟨m + 1 - 1 - (i.val + 1), by omega⟩))
          rw [abAdd_comm]
          congr 1
          have h1 := ih (fun i => g i.castSucc)
          rw [h1]
          apply abFinSum_ext; intro i
          congr 1; apply Fin.ext; dsimp; omega
      rw [hrevs (k + 1)]
      apply abFinSum_ext; intro j
      dsimp only
      have hsub1 : k + 1 - 1 - j.val = k - j.val := by omega
      have hsub2 : k + 1 - (k + 1 - 1 - j.val) = j.val + 1 := by omega
      have haux : ∀ {a₁ a₂ b₁ b₂ : Nat} (ha : a₁ = a₂) (hb : b₁ = b₂)
          (h1 : (n + 2 * b₁) + 2 * a₁ = n + 2 * (k + 1))
          (h2 : (n + 2 * b₂) + 2 * a₂ = n + 2 * (k + 1)),
          abComp (abCast (F := N.obj) h1) (abComp (seriesInv Phi a₁ (n + 2 * b₁)) (Phi b₁ n)) =
            abComp (abCast (F := N.obj) h2) (abComp (seriesInv Phi a₂ (n + 2 * b₂)) (Phi b₂ n)) := by
        intro a₁ a₂ b₁ b₂ ha hb h1 h2; subst ha; subst hb; rfl
      exact haux hsub1 hsub2 _ _
    rw [hrev, seriesInv_succ]
    exact abAdd_neg_cancel _

private theorem seriesInv_comp_left {N : MixedComplex} (Phi : SeriesMap N N)
    (h0 : ∀ n, Phi 0 n = abId (N.obj n)) :
    seriesComp Phi (seriesInv Phi) = seriesId N := by
  -- Standard monoid trick: if `Psi ∘ Phi = id` and `Psi` also has a left inverse `Chi`,
  -- then `Phi ∘ Psi = Chi ∘ (Psi ∘ Phi) ∘ Psi = Chi ∘ Psi = id`!
  let Psi := seriesInv Phi
  have hPsi0 : ∀ n, Psi 0 n = abId (N.obj n) := seriesInv_zero Phi
  let Chi := seriesInv Psi
  have hL1 : seriesComp Psi Phi = seriesId N := seriesInv_comp_right Phi h0
  have hL2 : seriesComp Chi Psi = seriesId N := seriesInv_comp_right Psi hPsi0
  have hChiEq : Chi = Phi := by
    calc Chi = seriesComp Chi (seriesId N) := (seriesComp_id_right Chi).symm
      _ = seriesComp Chi (seriesComp Psi Phi) := by rw [hL1]
      _ = seriesComp (seriesComp Chi Psi) Phi := seriesComp_assoc Chi Psi Phi
      _ = seriesComp (seriesId N) Phi := by rw [hL2]
      _ = Phi := seriesComp_id_left Phi
  change seriesComp Phi Psi = seriesId N
  rw [← hChiEq, hL2]

/-!
### Section 4b: Perturbed `S`-Morphisms, Homotopy Algebra, and Basic Perturbation Lemma
-/

private def constPerturb {M : MixedComplex} (B : (n : Nat) → AbHom (M.obj n) (M.obj (n + 1))) :
    SeriesHomotopy M M :=
  fun k n => match k with
    | 0 => B n
    | k + 1 => abZero (M.obj n) (M.obj (n + 2 * (k + 1) + 1))

private def IsPertMorphism {M N : MixedComplex}
    (dM : SeriesHomotopy M M) (dN : SeriesHomotopy N N) (f : SeriesMap M N) : Prop :=
  (∀ n : Nat, abComp (N.b n) (f 0 (n + 1)) = abComp (f 0 n) (M.b n)) ∧
  (∀ k : Nat,
    abAdd
      (abComp (N.b (2 * k + 1))
        (abComp (abCast (F := N.obj) (Nat.zero_add (2 * (k + 1)))) (f (k + 1) 0)))
      (abComp (abCast (F := N.obj) (by omega : 0 + 2 * k + 1 = 2 * k + 1))
        (seriesCompHomMap dN f k 0)) =
    abComp (abCast (F := N.obj) (by omega : 0 + 2 * k + 1 = 2 * k + 1))
      (seriesCompMapHom f dM k 0)) ∧
  (∀ k n : Nat,
    abAdd
      (abComp (N.b (n + 2 * (k + 1)))
        (abComp (abCast (F := N.obj) (Nat.add_right_comm n 1 (2 * (k + 1)))) (f (k + 1) (n + 1))))
      (abComp (abCast (F := N.obj) (by omega : (n + 1) + 2 * k + 1 = n + 2 * (k + 1)))
        (seriesCompHomMap dN f k (n + 1))) =
    abAdd
      (abComp (f (k + 1) n) (M.b n))
      (abComp (abCast (F := N.obj) (by omega : (n + 1) + 2 * k + 1 = n + 2 * (k + 1)))
        (seriesCompMapHom f dM k (n + 1))))

private theorem abSub_eq_sub_iff_add {A B : Ab} (a b c d : AbHom A B) :
    abSub a b = abSub c d ↔ abAdd a d = abAdd b c := by
  constructor
  · intro h
    calc abAdd a d
        = abAdd (abAdd (abSub a b) b) d := by
            unfold abSub; rw [abAdd_assoc a, abNeg_add_cancel, abAdd_zero]
      _ = abAdd (abAdd (abSub c d) b) d := by rw [h]
      _ = abAdd b (abAdd (abSub c d) d) := by
            rw [abAdd_comm (abSub c d) b, abAdd_assoc]
      _ = abAdd b c := by
            unfold abSub; rw [abAdd_assoc c, abNeg_add_cancel, abAdd_zero]
  · intro h
    calc abSub a b
        = abSub (abAdd (abAdd a d) (abNeg d)) b := by
            rw [abAdd_assoc a, abAdd_neg_cancel, abAdd_zero]
      _ = abSub (abAdd (abAdd b c) (abNeg d)) b := by rw [h]
      _ = abSub c d := by
            unfold abSub
            rw [abAdd_assoc b c, abAdd_comm b, abAdd_assoc, abAdd_neg_cancel, abAdd_zero]

private theorem abEq_sub_iff_add {A B : Ab} (a c d : AbHom A B) :
    a = abSub c d ↔ abAdd a d = c := by
  have h := abSub_eq_sub_iff_add a (abZero A B) c d
  unfold abSub at h
  rw [abNeg_zero, abAdd_zero, abZero_add] at h
  exact h

private theorem seriesCompHomMap_const {M N : MixedComplex} (f : SeriesMap M N) (k n : Nat) :
    seriesCompHomMap (constPerturb N.B) f k n =
      abComp (abCast (F := N.obj) (by omega : (n + 2 * k) + 1 = n + 2 * k + 1))
        (abComp (N.B (n + 2 * k)) (f k n)) := by
  unfold seriesCompHomMap
  rw [abFinSum_single (k + 1) _ ⟨0, Nat.zero_lt_succ k⟩ (fun j hne => by
    cases j with | mk jv hlt =>
      cases jv with
      | zero => exact False.elim (hne (Fin.ext rfl))
      | succ j' =>
        change abComp (abCast _) (abComp (abZero _ _) _) = _
        rw [abZero_comp, abComp_zero])]
  dsimp only
  change abComp (abCast _) (abComp (N.B (n + 2 * (k - 0))) (f (k - 0) n)) = _
  rfl

private theorem seriesCompMapHom_const {M N : MixedComplex} (f : SeriesMap M N) (k n : Nat) :
    seriesCompMapHom f (constPerturb M.B) k n =
      abComp (abCast (F := N.obj) (by omega : (n + 1) + 2 * k = n + 2 * k + 1))
        (abComp (f k (n + 1)) (M.B n)) := by
  unfold seriesCompMapHom
  rw [abFinSum_single (k + 1) _ ⟨k, Nat.lt_succ_self k⟩ (fun j hne => by
    have hne' : k - j.val ≠ 0 := by intro h0; apply hne; apply Fin.ext; dsimp; omega
    rcases Nat.exists_eq_succ_of_ne_zero hne' with ⟨r, hr⟩
    have hz : constPerturb M.B (k - j.val) n = abZero _ _ := by rw [hr]; rfl
    rw [hz, abComp_zero, abComp_zero])]
  dsimp only
  have haux : ∀ {r : Nat} (hr : r = 0)
      (h1 : (n + 2 * r + 1) + 2 * k = n + 2 * k + 1)
      (h2 : (n + 1) + 2 * k = n + 2 * k + 1),
      abComp (abCast (F := N.obj) h1) (abComp (f k (n + 2 * r + 1)) (constPerturb M.B r n)) =
        abComp (abCast (F := N.obj) h2) (abComp (f k (n + 1)) (M.B n)) := by
    intro r hr h1 h2; subst hr; rfl
  exact haux (Nat.sub_self k) _ _

private theorem isPertMorphism_iff_isMixedMorphism {M N : MixedComplex} (f : SeriesMap M N) :
    IsPertMorphism (constPerturb M.B) (constPerturb N.B) f ↔ IsMixedMorphism f := by
  unfold IsPertMorphism IsMixedMorphism
  constructor
  · rintro ⟨h0, hz, hs⟩
    refine ⟨h0, fun k => ?_, fun k n => ?_⟩
    · have hk := hz k
      rw [seriesCompHomMap_const, seriesCompMapHom_const, ← abComp_assoc (abCast (F := N.obj) _),
        ← abComp_assoc (abCast (F := N.obj) _), abCast_nat_comp, abCast_nat_comp] at hk
      rw [abEq_sub_iff_add]
      have hcastN :
          abComp (N.B (2 * k)) (abComp (abCast (F := N.obj) (Nat.zero_add (2 * k))) (f k 0)) =
            abComp (abCast (F := N.obj) (by omega : 0 + 2 * k + 1 = 2 * k + 1))
              (abComp (N.B (0 + 2 * k)) (f k 0)) := by
        rw [← abComp_assoc, ← abCast_natural_up N.B (Nat.zero_add (2 * k)), abComp_assoc]
      rw [hcastN]; exact hk
    · have hkn := hs k n
      rw [seriesCompHomMap_const, seriesCompMapHom_const, ← abComp_assoc (abCast (F := N.obj) _),
        ← abComp_assoc (abCast (F := N.obj) _), abCast_nat_comp, abCast_nat_comp] at hkn
      rw [abSub_eq_sub_iff_add]; exact hkn
  · rintro ⟨h0, hz, hs⟩
    refine ⟨h0, fun k => ?_, fun k n => ?_⟩
    · have hk := (abEq_sub_iff_add _ _ _).mp (hz k)
      rw [seriesCompHomMap_const, seriesCompMapHom_const, ← abComp_assoc (abCast (F := N.obj) _),
        ← abComp_assoc (abCast (F := N.obj) _), abCast_nat_comp, abCast_nat_comp]
      have hcastN :
          abComp (N.B (2 * k)) (abComp (abCast (F := N.obj) (Nat.zero_add (2 * k))) (f k 0)) =
            abComp (abCast (F := N.obj) (by omega : 0 + 2 * k + 1 = 2 * k + 1))
              (abComp (N.B (0 + 2 * k)) (f k 0)) := by
        rw [← abComp_assoc, ← abCast_natural_up N.B (Nat.zero_add (2 * k)), abComp_assoc]
      rw [← hcastN]; exact hk
    · have hkn := (abSub_eq_sub_iff_add _ _ _ _).mp (hs k n)
      rw [seriesCompHomMap_const, seriesCompMapHom_const, ← abComp_assoc (abCast (F := N.obj) _),
        ← abComp_assoc (abCast (F := N.obj) _), abCast_nat_comp, abCast_nat_comp]
      exact hkn

private theorem seriesCompMapHom_assoc {M N P Q : MixedComplex}
    (g : SeriesMap P Q) (f : SeriesMap N P) (H : SeriesHomotopy M N) :
    seriesCompMapHom g (seriesCompMapHom f H) = seriesCompMapHom (seriesComp g f) H := by
  funext k; funext n
  unfold seriesCompMapHom seriesComp
  simp only [abComp_finSum, abFinSum_comp]
  have hLHS :
      abFinSum (k + 1) (fun j =>
        abFinSum (k - j.val + 1) (fun r =>
          abComp (abCast (F := Q.obj) (by omega : (n + 2 * (k - j.val) + 1) + 2 * j.val = n + 2 * k + 1))
            (abComp (g j.val (n + 2 * (k - j.val) + 1))
              (abComp (abCast (F := P.obj) (by omega : (n + 2 * (k - j.val - r.val) + 1) + 2 * r.val = n + 2 * (k - j.val) + 1))
                (abComp (f r.val (n + 2 * (k - j.val - r.val) + 1)) (H (k - j.val - r.val) n)))))) =
      abFinSum (k + 1) (fun j =>
        abFinSum (k - j.val + 1) (fun r =>
          abComp (abCast (F := Q.obj) (by omega : (n + 2 * (k - (j.val + r.val)) + 1 + 2 * r.val) + 2 * j.val = n + 2 * k + 1))
            (abComp (g j.val (n + 2 * (k - (j.val + r.val)) + 1 + 2 * r.val))
              (abComp (f r.val (n + 2 * (k - (j.val + r.val)) + 1)) (H (k - (j.val + r.val)) n))))) := by
    apply abFinSum_ext; intro j; apply abFinSum_ext; intro r
    have hsub : k - j.val - r.val = k - (j.val + r.val) := Nat.sub_sub k j.val r.val
    have haux : ∀ {d₁ d₂ : Nat} (hd : d₁ = d₂)
        (hc1 : (n + 2 * d₁ + 1) + 2 * r.val = n + 2 * (k - j.val) + 1)
        (hc2 : (n + 2 * (k - j.val) + 1) + 2 * j.val = n + 2 * k + 1)
        (hc3 : (n + 2 * d₂ + 1 + 2 * r.val) + 2 * j.val = n + 2 * k + 1),
        abComp (abCast (F := Q.obj) hc2)
          (abComp (g j.val (n + 2 * (k - j.val) + 1))
            (abComp (abCast (F := P.obj) hc1) (abComp (f r.val (n + 2 * d₁ + 1)) (H d₁ n)))) =
        abComp (abCast (F := Q.obj) hc3)
          (abComp (g j.val (n + 2 * d₂ + 1 + 2 * r.val)) (abComp (f r.val (n + 2 * d₂ + 1)) (H d₂ n))) := by
      intro d₁ d₂ hd hc1 hc2 hc3; subst hd
      have hstep : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (hA : m₂ + 2 * j.val = n + 2 * k + 1)
          (hB : m₁ + 2 * j.val = n + 2 * k + 1),
          abComp (abCast (F := Q.obj) hA) (abComp (g j.val m₂) (abCast (F := P.obj) hm)) =
            abComp (abCast (F := Q.obj) hB) (g j.val m₁) := by
        intro m₁ m₂ hm hA hB; subst hm; rw [abCast_rfl, abComp_id]
      rw [← abComp_assoc (g j.val _), ← abComp_assoc (abCast (F := Q.obj) hc2), hstep hc1 hc2 hc3, abComp_assoc]
    exact haux hsub _ _ _
  have hRHS :
      abFinSum (k + 1) (fun s =>
        abFinSum (s.val + 1) (fun j =>
          abComp (abCast (F := Q.obj) (by omega : (n + 2 * (k - s.val) + 1) + 2 * s.val = n + 2 * k + 1))
            (abComp
              (abComp (abCast (F := Q.obj) (by omega : (n + 2 * (k - s.val) + 1) + 2 * (s.val - j.val) + 2 * j.val = (n + 2 * (k - s.val) + 1) + 2 * s.val))
                (abComp (g j.val ((n + 2 * (k - s.val) + 1) + 2 * (s.val - j.val)))
                  (f (s.val - j.val) (n + 2 * (k - s.val) + 1))))
              (H (k - s.val) n)))) =
      abFinSum (k + 1) (fun s =>
        abFinSum (s.val + 1) (fun j =>
          abComp (abCast (F := Q.obj) (by omega : (n + 2 * (k - (j.val + (s.val - j.val))) + 1 + 2 * (s.val - j.val)) + 2 * j.val = n + 2 * k + 1))
            (abComp (g j.val (n + 2 * (k - (j.val + (s.val - j.val))) + 1 + 2 * (s.val - j.val)))
              (abComp (f (s.val - j.val) (n + 2 * (k - (j.val + (s.val - j.val))) + 1))
                (H (k - (j.val + (s.val - j.val))) n))))) := by
    apply abFinSum_ext; intro s; apply abFinSum_ext; intro j
    have hsj : j.val + (s.val - j.val) = s.val := Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)
    have haux : ∀ {s₁ s₂ : Nat} (hs : s₁ = s₂)
        (hc1 : (n + 2 * (k - s₂) + 1) + 2 * (s.val - j.val) + 2 * j.val = (n + 2 * (k - s₂) + 1) + 2 * s.val)
        (hc2 : (n + 2 * (k - s₂) + 1) + 2 * s.val = n + 2 * k + 1)
        (hc3 : (n + 2 * (k - s₁) + 1 + 2 * (s.val - j.val)) + 2 * j.val = n + 2 * k + 1),
        abComp (abCast (F := Q.obj) hc2)
          (abComp (abComp (abCast (F := Q.obj) hc1)
            (abComp (g j.val ((n + 2 * (k - s₂) + 1) + 2 * (s.val - j.val)))
              (f (s.val - j.val) (n + 2 * (k - s₂) + 1))))
            (H (k - s₂) n)) =
        abComp (abCast (F := Q.obj) hc3)
          (abComp (g j.val (n + 2 * (k - s₁) + 1 + 2 * (s.val - j.val)))
            (abComp (f (s.val - j.val) (n + 2 * (k - s₁) + 1)) (H (k - s₁) n))) := by
      intro s₁ s₂ hs hc1 hc2 hc3; subst hs
      rw [abComp_assoc (abCast (F := Q.obj) hc1), ← abComp_assoc (abCast (F := Q.obj) hc2),
        abCast_nat_comp, abComp_assoc (g j.val _)]
    exact haux hsj _ _ _
  rw [hLHS, hRHS]
  exact abFinSum_tri_swap k (fun a b hab =>
    abComp (abCast (F := Q.obj) (by omega : (n + 2 * (k - (a + b)) + 1 + 2 * b) + 2 * a = n + 2 * k + 1))
      (abComp (g a (n + 2 * (k - (a + b)) + 1 + 2 * b))
        (abComp (f b (n + 2 * (k - (a + b)) + 1)) (H (k - (a + b)) n))))

private theorem seriesCompHomMap_assoc {M N P Q : MixedComplex}
    (H : SeriesHomotopy P Q) (g : SeriesMap N P) (f : SeriesMap M N) :
    seriesCompHomMap H (seriesComp g f) = seriesCompHomMap (seriesCompHomMap H g) f := by
  funext k; funext n
  unfold seriesCompHomMap seriesComp
  simp only [abComp_finSum, abFinSum_comp]
  have hLHS :
      abFinSum (k + 1) (fun j =>
        abFinSum (k - j.val + 1) (fun r =>
          abComp (abCast (F := Q.obj) (by omega : (n + 2 * (k - j.val)) + 2 * j.val + 1 = n + 2 * k + 1))
            (abComp (H j.val (n + 2 * (k - j.val)))
              (abComp (abCast (F := P.obj) (by omega : (n + 2 * (k - j.val - r.val)) + 2 * r.val = n + 2 * (k - j.val)))
                (abComp (g r.val (n + 2 * (k - j.val - r.val))) (f (k - j.val - r.val) n)))))) =
      abFinSum (k + 1) (fun j =>
        abFinSum (k - j.val + 1) (fun r =>
          abComp (abCast (F := Q.obj) (by omega : (n + 2 * (k - (j.val + r.val)) + 2 * r.val) + 2 * j.val + 1 = n + 2 * k + 1))
            (abComp (H j.val (n + 2 * (k - (j.val + r.val)) + 2 * r.val))
              (abComp (g r.val (n + 2 * (k - (j.val + r.val)))) (f (k - (j.val + r.val)) n))))) := by
    apply abFinSum_ext; intro j; apply abFinSum_ext; intro r
    have hsub : k - j.val - r.val = k - (j.val + r.val) := Nat.sub_sub k j.val r.val
    have haux : ∀ {d₁ d₂ : Nat} (hd : d₁ = d₂)
        (hc1 : (n + 2 * d₁) + 2 * r.val = n + 2 * (k - j.val))
        (hc2 : (n + 2 * (k - j.val)) + 2 * j.val + 1 = n + 2 * k + 1)
        (hc3 : (n + 2 * d₂ + 2 * r.val) + 2 * j.val + 1 = n + 2 * k + 1),
        abComp (abCast (F := Q.obj) hc2)
          (abComp (H j.val (n + 2 * (k - j.val)))
            (abComp (abCast (F := P.obj) hc1) (abComp (g r.val (n + 2 * d₁)) (f d₁ n)))) =
        abComp (abCast (F := Q.obj) hc3)
          (abComp (H j.val (n + 2 * d₂ + 2 * r.val)) (abComp (g r.val (n + 2 * d₂)) (f d₂ n))) := by
      intro d₁ d₂ hd hc1 hc2 hc3; subst hd
      have hstep : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (hA : m₂ + 2 * j.val + 1 = n + 2 * k + 1)
          (hB : m₁ + 2 * j.val + 1 = n + 2 * k + 1),
          abComp (abCast (F := Q.obj) hA) (abComp (H j.val m₂) (abCast (F := P.obj) hm)) =
            abComp (abCast (F := Q.obj) hB) (H j.val m₁) := by
        intro m₁ m₂ hm hA hB; subst hm; rw [abCast_rfl, abComp_id]
      rw [← abComp_assoc (H j.val _), ← abComp_assoc (abCast (F := Q.obj) hc2), hstep hc1 hc2 hc3, abComp_assoc]
    exact haux hsub _ _ _
  have hRHS :
      abFinSum (k + 1) (fun s =>
        abFinSum (s.val + 1) (fun j =>
          abComp (abCast (F := Q.obj) (by omega : (n + 2 * (k - s.val)) + 2 * s.val + 1 = n + 2 * k + 1))
            (abComp
              (abComp (abCast (F := Q.obj) (by omega : ((n + 2 * (k - s.val)) + 2 * (s.val - j.val)) + 2 * j.val + 1 = (n + 2 * (k - s.val)) + 2 * s.val + 1))
                (abComp (H j.val ((n + 2 * (k - s.val)) + 2 * (s.val - j.val)))
                  (g (s.val - j.val) (n + 2 * (k - s.val)))))
              (f (k - s.val) n)))) =
      abFinSum (k + 1) (fun s =>
        abFinSum (s.val + 1) (fun j =>
          abComp (abCast (F := Q.obj) (by omega : (n + 2 * (k - (j.val + (s.val - j.val))) + 2 * (s.val - j.val)) + 2 * j.val + 1 = n + 2 * k + 1))
            (abComp (H j.val (n + 2 * (k - (j.val + (s.val - j.val))) + 2 * (s.val - j.val)))
              (abComp (g (s.val - j.val) (n + 2 * (k - (j.val + (s.val - j.val)))))
                (f (k - (j.val + (s.val - j.val))) n))))) := by
    apply abFinSum_ext; intro s; apply abFinSum_ext; intro j
    have hsj : j.val + (s.val - j.val) = s.val := Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)
    have haux : ∀ {s₁ s₂ : Nat} (hs : s₁ = s₂)
        (hc1 : ((n + 2 * (k - s₂)) + 2 * (s.val - j.val)) + 2 * j.val + 1 = (n + 2 * (k - s₂)) + 2 * s.val + 1)
        (hc2 : (n + 2 * (k - s₂)) + 2 * s.val + 1 = n + 2 * k + 1)
        (hc3 : (n + 2 * (k - s₁) + 2 * (s.val - j.val)) + 2 * j.val + 1 = n + 2 * k + 1),
        abComp (abCast (F := Q.obj) hc2)
          (abComp (abComp (abCast (F := Q.obj) hc1)
            (abComp (H j.val ((n + 2 * (k - s₂)) + 2 * (s.val - j.val)))
              (g (s.val - j.val) (n + 2 * (k - s₂)))))
            (f (k - s₂) n)) =
        abComp (abCast (F := Q.obj) hc3)
          (abComp (H j.val (n + 2 * (k - s₁) + 2 * (s.val - j.val)))
            (abComp (g (s.val - j.val) (n + 2 * (k - s₁))) (f (k - s₁) n))) := by
      intro s₁ s₂ hs hc1 hc2 hc3; subst hs
      rw [abComp_assoc (abCast (F := Q.obj) hc1), ← abComp_assoc (abCast (F := Q.obj) hc2),
        abCast_nat_comp, abComp_assoc (H j.val _)]
    exact haux hsj _ _ _
  rw [hLHS, hRHS]
  exact abFinSum_tri_swap k (fun a b hab =>
    abComp (abCast (F := Q.obj) (by omega : (n + 2 * (k - (a + b)) + 2 * b) + 2 * a + 1 = n + 2 * k + 1))
      (abComp (H a (n + 2 * (k - (a + b)) + 2 * b))
        (abComp (g b (n + 2 * (k - (a + b)))) (f (k - (a + b)) n))))

private theorem seriesCompMapHom_homMap {M N P Q : MixedComplex}
    (g : SeriesMap P Q) (H : SeriesHomotopy N P) (f : SeriesMap M N) :
    seriesCompMapHom g (seriesCompHomMap H f) = seriesCompHomMap (seriesCompMapHom g H) f := by
  funext k; funext n
  unfold seriesCompMapHom seriesCompHomMap
  simp only [abComp_finSum, abFinSum_comp]
  have hLHS :
      abFinSum (k + 1) (fun j =>
        abFinSum (k - j.val + 1) (fun r =>
          abComp (abCast (F := Q.obj) (by omega : (n + 2 * (k - j.val) + 1) + 2 * j.val = n + 2 * k + 1))
            (abComp (g j.val (n + 2 * (k - j.val) + 1))
              (abComp (abCast (F := P.obj) (by omega : (n + 2 * (k - j.val - r.val)) + 2 * r.val + 1 = n + 2 * (k - j.val) + 1))
                (abComp (H r.val (n + 2 * (k - j.val - r.val))) (f (k - j.val - r.val) n)))))) =
      abFinSum (k + 1) (fun j =>
        abFinSum (k - j.val + 1) (fun r =>
          abComp (abCast (F := Q.obj) (by omega : (n + 2 * (k - (j.val + r.val)) + 2 * r.val + 1) + 2 * j.val = n + 2 * k + 1))
            (abComp (g j.val (n + 2 * (k - (j.val + r.val)) + 2 * r.val + 1))
              (abComp (H r.val (n + 2 * (k - (j.val + r.val)))) (f (k - (j.val + r.val)) n))))) := by
    apply abFinSum_ext; intro j; apply abFinSum_ext; intro r
    have hsub : k - j.val - r.val = k - (j.val + r.val) := Nat.sub_sub k j.val r.val
    have haux : ∀ {d₁ d₂ : Nat} (hd : d₁ = d₂)
        (hc1 : (n + 2 * d₁) + 2 * r.val + 1 = n + 2 * (k - j.val) + 1)
        (hc2 : (n + 2 * (k - j.val) + 1) + 2 * j.val = n + 2 * k + 1)
        (hc3 : (n + 2 * d₂ + 2 * r.val + 1) + 2 * j.val = n + 2 * k + 1),
        abComp (abCast (F := Q.obj) hc2)
          (abComp (g j.val (n + 2 * (k - j.val) + 1))
            (abComp (abCast (F := P.obj) hc1) (abComp (H r.val (n + 2 * d₁)) (f d₁ n)))) =
        abComp (abCast (F := Q.obj) hc3)
          (abComp (g j.val (n + 2 * d₂ + 2 * r.val + 1)) (abComp (H r.val (n + 2 * d₂)) (f d₂ n))) := by
      intro d₁ d₂ hd hc1 hc2 hc3; subst hd
      have hstep : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (hA : m₂ + 2 * j.val = n + 2 * k + 1)
          (hB : m₁ + 2 * j.val = n + 2 * k + 1),
          abComp (abCast (F := Q.obj) hA) (abComp (g j.val m₂) (abCast (F := P.obj) hm)) =
            abComp (abCast (F := Q.obj) hB) (g j.val m₁) := by
        intro m₁ m₂ hm hA hB; subst hm; rw [abCast_rfl, abComp_id]
      rw [← abComp_assoc (g j.val _), ← abComp_assoc (abCast (F := Q.obj) hc2), hstep hc1 hc2 hc3, abComp_assoc]
    exact haux hsub _ _ _
  have hRHS :
      abFinSum (k + 1) (fun s =>
        abFinSum (s.val + 1) (fun j =>
          abComp (abCast (F := Q.obj) (by omega : (n + 2 * (k - s.val)) + 2 * s.val + 1 = n + 2 * k + 1))
            (abComp
              (abComp (abCast (F := Q.obj) (by omega : ((n + 2 * (k - s.val)) + 2 * (s.val - j.val) + 1) + 2 * j.val = (n + 2 * (k - s.val)) + 2 * s.val + 1))
                (abComp (g j.val ((n + 2 * (k - s.val)) + 2 * (s.val - j.val) + 1))
                  (H (s.val - j.val) (n + 2 * (k - s.val)))))
              (f (k - s.val) n)))) =
      abFinSum (k + 1) (fun s =>
        abFinSum (s.val + 1) (fun j =>
          abComp (abCast (F := Q.obj) (by omega : (n + 2 * (k - (j.val + (s.val - j.val))) + 2 * (s.val - j.val) + 1) + 2 * j.val = n + 2 * k + 1))
            (abComp (g j.val (n + 2 * (k - (j.val + (s.val - j.val))) + 2 * (s.val - j.val) + 1))
              (abComp (H (s.val - j.val) (n + 2 * (k - (j.val + (s.val - j.val)))))
                (f (k - (j.val + (s.val - j.val))) n))))) := by
    apply abFinSum_ext; intro s; apply abFinSum_ext; intro j
    have hsj : j.val + (s.val - j.val) = s.val := Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)
    have haux : ∀ {s₁ s₂ : Nat} (hs : s₁ = s₂)
        (hc1 : ((n + 2 * (k - s₂)) + 2 * (s.val - j.val) + 1) + 2 * j.val = (n + 2 * (k - s₂)) + 2 * s.val + 1)
        (hc2 : (n + 2 * (k - s₂)) + 2 * s.val + 1 = n + 2 * k + 1)
        (hc3 : (n + 2 * (k - s₁) + 2 * (s.val - j.val) + 1) + 2 * j.val = n + 2 * k + 1),
        abComp (abCast (F := Q.obj) hc2)
          (abComp (abComp (abCast (F := Q.obj) hc1)
            (abComp (g j.val ((n + 2 * (k - s₂)) + 2 * (s.val - j.val) + 1))
              (H (s.val - j.val) (n + 2 * (k - s₂)))))
            (f (k - s₂) n)) =
        abComp (abCast (F := Q.obj) hc3)
          (abComp (g j.val (n + 2 * (k - s₁) + 2 * (s.val - j.val) + 1))
            (abComp (H (s.val - j.val) (n + 2 * (k - s₁))) (f (k - s₁) n))) := by
      intro s₁ s₂ hs hc1 hc2 hc3; subst hs
      rw [abComp_assoc (abCast (F := Q.obj) hc1), ← abComp_assoc (abCast (F := Q.obj) hc2),
        abCast_nat_comp, abComp_assoc (g j.val _)]
    exact haux hsj _ _ _
  rw [hLHS, hRHS]
  exact abFinSum_tri_swap k (fun a b hab =>
    abComp (abCast (F := Q.obj) (by omega : (n + 2 * (k - (a + b)) + 2 * b + 1) + 2 * a = n + 2 * k + 1))
      (abComp (g a (n + 2 * (k - (a + b)) + 2 * b + 1))
        (abComp (H b (n + 2 * (k - (a + b)))) (f (k - (a + b)) n))))

private theorem seriesCompHomMap_id_right {M N : MixedComplex} (H : SeriesHomotopy M N) :
    seriesCompHomMap H (seriesId M) = H := by
  funext k; funext n
  unfold seriesCompHomMap
  rw [abFinSum_single (k + 1) _ ⟨k, Nat.lt_succ_self k⟩ (fun j hne => by
    have hne' : k - j.val ≠ 0 := by intro h0; apply hne; apply Fin.ext; dsimp; omega
    rcases Nat.exists_eq_succ_of_ne_zero hne' with ⟨r, hr⟩
    have hz : seriesId M (k - j.val) n = abZero _ _ := by rw [hr]; rfl
    rw [hz, abComp_zero, abComp_zero])]
  dsimp only
  have haux : ∀ {r : Nat} (hr : r = 0) (hd : (n + 2 * r) + 2 * k + 1 = n + 2 * k + 1),
      abComp (abCast (F := N.obj) hd) (abComp (H k (n + 2 * r)) (seriesId M r n)) = H k n := by
    intro r hr hd; subst hr
    change abComp (abCast (F := N.obj) hd) (abComp (H k n) (abId (M.obj n))) = H k n
    rw [abComp_id, abCast_rfl, abId_comp]
  exact haux (Nat.sub_self k) _

private theorem seriesCompMapHom_id_left {M N : MixedComplex} (H : SeriesHomotopy M N) :
    seriesCompMapHom (seriesId N) H = H := by
  funext k; funext n
  unfold seriesCompMapHom
  rw [abFinSum_single (k + 1) _ ⟨0, Nat.zero_lt_succ k⟩ (fun j hne => by
    cases j with | mk jv hlt =>
      cases jv with
      | zero => exact False.elim (hne (Fin.ext rfl))
      | succ j' =>
        change abComp (abCast _) (abComp (abZero _ _) _) = _
        rw [abZero_comp, abComp_zero])]
  change abComp (abCast _) (abComp (abId _) (H (k - 0) n)) = H k n
  rw [abId_comp, abCast_rfl, abId_comp]; rfl

private theorem seriesCompHomMap_zero_left {M N P : MixedComplex} (f : SeriesMap M N) :
    seriesCompHomMap (seriesHomZero N P) f = seriesHomZero M P := by
  funext k; funext n
  unfold seriesCompHomMap seriesHomZero
  calc abFinSum (k + 1) _ = abFinSum (k + 1) (fun _ => abZero (M.obj n) (P.obj (n + 2 * k + 1))) :=
        abFinSum_ext (fun j => by rw [abZero_comp, abComp_zero])
    _ = abZero _ _ := abFinSum_zero_fn (k + 1)

private theorem seriesCompHomMap_zero_right {M N P : MixedComplex} (H : SeriesHomotopy N P) :
    seriesCompHomMap H (seriesZero M N) = seriesHomZero M P := by
  funext k; funext n
  unfold seriesCompHomMap seriesZero seriesHomZero
  calc abFinSum (k + 1) _ = abFinSum (k + 1) (fun _ => abZero (M.obj n) (P.obj (n + 2 * k + 1))) :=
        abFinSum_ext (fun j => by rw [abComp_zero, abComp_zero])
    _ = abZero _ _ := abFinSum_zero_fn (k + 1)

private theorem seriesCompMapHom_zero_right {M N P : MixedComplex} (g : SeriesMap N P) :
    seriesCompMapHom g (seriesHomZero M N) = seriesHomZero M P := by
  funext k; funext n
  unfold seriesCompMapHom seriesHomZero
  calc abFinSum (k + 1) _ = abFinSum (k + 1) (fun _ => abZero (M.obj n) (P.obj (n + 2 * k + 1))) :=
        abFinSum_ext (fun j => by rw [abComp_zero, abComp_zero])
    _ = abZero _ _ := abFinSum_zero_fn (k + 1)

private theorem seriesCompHomMap_sub_right {M N P : MixedComplex}
    (H : SeriesHomotopy N P) (f₁ f₂ : SeriesMap M N) (k n : Nat) :
    seriesCompHomMap H (seriesSub f₁ f₂) k n =
      abSub (seriesCompHomMap H f₁ k n) (seriesCompHomMap H f₂ k n) := by
  unfold seriesCompHomMap seriesSub
  rw [← abFinSum_sub]
  apply abFinSum_ext; intro j
  unfold abSub; rw [abComp_add, abComp_neg, abComp_add, abComp_neg]

/-!
### Section 4c: Defect Calculus for `IsPertMorphism` (Composition & Inversion) and BPL
-/

private def pertDefectZero {M N : MixedComplex}
    (dM : SeriesHomotopy M M) (dN : SeriesHomotopy N N) (f : SeriesMap M N) (k : Nat) :
    AbHom (M.obj 0) (N.obj (2 * k + 1)) :=
  abSub
    (abAdd
      (abComp (N.b (2 * k + 1))
        (abComp (abCast (F := N.obj) (Nat.zero_add (2 * (k + 1)))) (f (k + 1) 0)))
      (abComp (abCast (F := N.obj) (by omega : 0 + 2 * k + 1 = 2 * k + 1))
        (seriesCompHomMap dN f k 0)))
    (abComp (abCast (F := N.obj) (by omega : 0 + 2 * k + 1 = 2 * k + 1))
      (seriesCompMapHom f dM k 0))

private def pertDefectSucc {M N : MixedComplex}
    (dM : SeriesHomotopy M M) (dN : SeriesHomotopy N N) (f : SeriesMap M N) (k n : Nat) :
    AbHom (M.obj (n + 1)) (N.obj (n + 2 * (k + 1))) :=
  abSub
    (abAdd
      (abComp (N.b (n + 2 * (k + 1)))
        (abComp (abCast (F := N.obj) (Nat.add_right_comm n 1 (2 * (k + 1)))) (f (k + 1) (n + 1))))
      (abComp (abCast (F := N.obj) (by omega : (n + 1) + 2 * k + 1 = n + 2 * (k + 1)))
        (seriesCompHomMap dN f k (n + 1))))
    (abAdd
      (abComp (f (k + 1) n) (M.b n))
      (abComp (abCast (F := N.obj) (by omega : (n + 1) + 2 * k + 1 = n + 2 * (k + 1)))
        (seriesCompMapHom f dM k (n + 1))))

private theorem abSub_eq_zero_iff {A B : Ab} (a b : AbHom A B) :
    abSub a b = abZero A B ↔ a = b := by
  constructor
  · intro h
    calc a = abAdd (abSub a b) b := by unfold abSub; rw [abAdd_assoc, abNeg_add_cancel, abAdd_zero]
      _ = abAdd (abZero A B) b := by rw [h]
      _ = b := abZero_add b
  · intro h; subst h; exact abAdd_neg_cancel a

private theorem isPertMorphism_iff_defect {M N : MixedComplex}
    (dM : SeriesHomotopy M M) (dN : SeriesHomotopy N N) (f : SeriesMap M N) :
    IsPertMorphism dM dN f ↔
      (∀ n, abComp (N.b n) (f 0 (n + 1)) = abComp (f 0 n) (M.b n)) ∧
      (∀ k, pertDefectZero dM dN f k = abZero _ _) ∧
      (∀ k n, pertDefectSucc dM dN f k n = abZero _ _) := by
  unfold IsPertMorphism pertDefectZero pertDefectSucc
  simp only [abSub_eq_zero_iff]

private theorem pertDefectZero_id {N : MixedComplex} (dN : SeriesHomotopy N N) (k : Nat) :
    pertDefectZero dN dN (seriesId N) k = abZero _ _ := by
  unfold pertDefectZero
  rw [seriesCompHomMap_id_right, seriesCompMapHom_id_left]
  dsimp only [seriesId]
  unfold abSub; rw [abComp_zero, abComp_zero, abZero_add, abAdd_neg_cancel]

private theorem pertDefectSucc_id {N : MixedComplex} (dN : SeriesHomotopy N N) (k n : Nat) :
    pertDefectSucc dN dN (seriesId N) k n = abZero _ _ := by
  unfold pertDefectSucc
  rw [seriesCompHomMap_id_right, seriesCompMapHom_id_left]
  dsimp only [seriesId]
  unfold abSub; rw [abComp_zero, abComp_zero, abZero_comp, abZero_add, abAdd_neg_cancel]

-- Unified cast helper for `N.b` on `seriesComp`
private theorem pert_b_comp_g {N P : MixedComplex}
    {dN : SeriesHomotopy N N} {dP : SeriesHomotopy P P} {g : SeriesMap N P}
    (hg : IsPertMorphism dN dP g) (j m : Nat) :
    abComp (P.b (m + 2 * (j + 1)))
      (abComp (abCast (F := P.obj) (Nat.add_right_comm m 1 (2 * (j + 1)))) (g (j + 1) (m + 1))) =
    abSub
      (abAdd (abComp (g (j + 1) m) (N.b m))
        (abComp (abCast (F := P.obj) (by omega : (m + 1) + 2 * j + 1 = m + 2 * (j + 1)))
          (seriesCompMapHom g dN j (m + 1))))
      (abComp (abCast (F := P.obj) (by omega : (m + 1) + 2 * j + 1 = m + 2 * (j + 1)))
        (seriesCompHomMap dP g j (m + 1))) :=
  (abEq_sub_iff_add _ _ _).mpr (hg.2.2 j m)

private theorem pert_b_comp_g_zero {N P : MixedComplex}
    {dN : SeriesHomotopy N N} {dP : SeriesHomotopy P P} {g : SeriesMap N P}
    (hg : IsPertMorphism dN dP g) (j : Nat) :
    abComp (P.b (2 * j + 1))
      (abComp (abCast (F := P.obj) (Nat.zero_add (2 * (j + 1)))) (g (j + 1) 0)) =
    abSub
      (abComp (abCast (F := P.obj) (by omega : 0 + 2 * j + 1 = 2 * j + 1))
        (seriesCompMapHom g dN j 0))
      (abComp (abCast (F := P.obj) (by omega : 0 + 2 * j + 1 = 2 * j + 1))
        (seriesCompHomMap dP g j 0)) :=
  (abEq_sub_iff_add _ _ _).mpr (hg.2.1 j)

-- Key algebraic lemma: defect of `g ∘ f` when `g` is a perturbed morphism and `f 0` commutes with `b`
private theorem pertDefectSucc_comp {M N P : MixedComplex}
    {dM : SeriesHomotopy M M} {dN : SeriesHomotopy N N} {dP : SeriesHomotopy P P}
    {g : SeriesMap N P} {f : SeriesMap M N}
    (hg : IsPertMorphism dN dP g)
    (hf0 : ∀ n, abComp (N.b n) (f 0 (n + 1)) = abComp (f 0 n) (M.b n))
    (k n : Nat) :
    pertDefectSucc dM dP (seriesComp g f) k n =
      abFinSum (k + 1) (fun j =>
        abComp (abCast (F := P.obj) (by omega : (n + 2 * (k - j.val + 1)) + 2 * j.val = n + 2 * (k + 1)))
          (abComp (g j.val (n + 2 * (k - j.val + 1))) (pertDefectSucc dM dN f (k - j.val) n))) := by
  -- Expand RHS sum of `g j ∘ pertDefectSucc f (k - j)` into 4 sums:
  -- R1 = ∑_{j=0}^k g j ∘ (N.b ∘ f (k+1-j))
  -- R2 = ∑_{j=0}^k g j ∘ (dN ∘ f) (k-j) = (g ∘ (dN ∘ f)) k = ((g ∘ dN) ∘ f) k
  -- R3 = ∑_{j=0}^k g j ∘ (f (k+1-j) ∘ M.b)
  -- R4 = ∑_{j=0}^k g j ∘ (f ∘ dM) (k-j) = (g ∘ (f ∘ dM)) k = ((g ∘ f) ∘ dM) k
  -- Meanwhile expand LHS:
  -- L1 = P.b ∘ (g ∘ f) (k+1) (n+1) = P.b ∘ g 0 ∘ f (k+1) + ∑_{j=0}^k P.b ∘ g (j+1) ∘ f (k-j)
  --    = g 0 ∘ N.b ∘ f (k+1) + ∑_{j=0}^k (g (j+1) ∘ N.b + (g ∘ dN) j - (dP ∘ g) j) ∘ f (k-j)
  --    = (R1 + g (k+1) ∘ N.b ∘ f 0) + R2 - (dP ∘ g ∘ f) k!
  -- L2 = (dP ∘ (g ∘ f)) k  (cancels -(dP ∘ g ∘ f) k!)
  -- L3 = (g ∘ f) (k+1) n ∘ M.b n = R3 + g (k+1) ∘ f 0 ∘ M.b n  (cancels g (k+1) ∘ N.b ∘ f 0 via hf0!)
  -- L4 = ((g ∘ f) ∘ dM) k = R4!
  -- Everything cancels identically!
  have hR_split :
      abFinSum (k + 1) (fun j =>
        abComp (abCast (F := P.obj) (by omega : (n + 2 * (k - j.val + 1)) + 2 * j.val = n + 2 * (k + 1)))
          (abComp (g j.val (n + 2 * (k - j.val + 1))) (pertDefectSucc dM dN f (k - j.val) n))) =
      abSub
        (abAdd
          (abFinSum (k + 1) (fun j =>
            abComp (abCast (F := P.obj) (by omega : (n + 2 * (k - j.val + 1)) + 2 * j.val = n + 2 * (k + 1)))
              (abComp (g j.val (n + 2 * (k - j.val + 1)))
                (abComp (N.b (n + 2 * (k - j.val + 1)))
                  (abComp (abCast (F := N.obj) (Nat.add_right_comm n 1 (2 * (k - j.val + 1))))
                    (f (k - j.val + 1) (n + 1)))))))
          (abComp (abCast (F := P.obj) (by omega : (n + 1) + 2 * k + 1 = n + 2 * (k + 1)))
            (seriesCompMapHom g (seriesCompHomMap dN f) k (n + 1))))
        (abAdd
          (abFinSum (k + 1) (fun j =>
            abComp (abCast (F := P.obj) (by omega : (n + 2 * (k - j.val + 1)) + 2 * j.val = n + 2 * (k + 1)))
              (abComp (g j.val (n + 2 * (k - j.val + 1))) (abComp (f (k - j.val + 1) n) (M.b n)))))
          (abComp (abCast (F := P.obj) (by omega : (n + 1) + 2 * k + 1 = n + 2 * (k + 1)))
            (seriesCompMapHom g (seriesCompMapHom f dM) k (n + 1)))) := by
    unfold pertDefectSucc
    have hstep : ∀ j : Fin (k + 1),
        abComp (abCast (F := P.obj) (by omega : (n + 2 * (k - j.val + 1)) + 2 * j.val = n + 2 * (k + 1)))
          (abComp (g j.val (n + 2 * (k - j.val + 1)))
            (abSub
              (abAdd
                (abComp (N.b (n + 2 * (k - j.val + 1)))
                  (abComp (abCast (F := N.obj) (Nat.add_right_comm n 1 (2 * (k - j.val + 1)))) (f (k - j.val + 1) (n + 1))))
                (abComp (abCast (F := N.obj) (by omega : (n + 1) + 2 * (k - j.val) + 1 = n + 2 * (k - j.val + 1)))
                  (seriesCompHomMap dN f (k - j.val) (n + 1))))
              (abAdd
                (abComp (f (k - j.val + 1) n) (M.b n))
                (abComp (abCast (F := N.obj) (by omega : (n + 1) + 2 * (k - j.val) + 1 = n + 2 * (k - j.val + 1)))
                  (seriesCompMapHom f dM (k - j.val) (n + 1)))))) =
        abSub
          (abAdd
            (abComp (abCast (F := P.obj) (by omega : (n + 2 * (k - j.val + 1)) + 2 * j.val = n + 2 * (k + 1)))
              (abComp (g j.val (n + 2 * (k - j.val + 1)))
                (abComp (N.b (n + 2 * (k - j.val + 1)))
                  (abComp (abCast (F := N.obj) (Nat.add_right_comm n 1 (2 * (k - j.val + 1)))) (f (k - j.val + 1) (n + 1))))))
            (abComp (abCast (F := P.obj) (by omega : ((n + 1) + 2 * (k - j.val) + 1) + 2 * j.val = n + 2 * (k + 1)))
              (abComp (g j.val ((n + 1) + 2 * (k - j.val) + 1))
                (seriesCompHomMap dN f (k - j.val) (n + 1)))))
          (abAdd
            (abComp (abCast (F := P.obj) (by omega : (n + 2 * (k - j.val + 1)) + 2 * j.val = n + 2 * (k + 1)))
              (abComp (g j.val (n + 2 * (k - j.val + 1))) (abComp (f (k - j.val + 1) n) (M.b n))))
            (abComp (abCast (F := P.obj) (by omega : ((n + 1) + 2 * (k - j.val) + 1) + 2 * j.val = n + 2 * (k + 1)))
              (abComp (g j.val ((n + 1) + 2 * (k - j.val) + 1))
                (seriesCompMapHom f dM (k - j.val) (n + 1))))) := by
      intro j
      unfold abSub
      rw [abComp_add, abComp_neg, abComp_add, abComp_add, abComp_add, abComp_neg, abComp_add, abComp_add]
      have hc : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (hA : m₂ + 2 * j.val = n + 2 * (k + 1))
          (hB : m₁ + 2 * j.val = n + 2 * (k + 1)),
          abComp (abCast (F := P.obj) hA) (abComp (g j.val m₂) (abCast (F := N.obj) hm)) =
            abComp (abCast (F := P.obj) hB) (g j.val m₁) := by
        intro m₁ m₂ hm hA hB; subst hm; rw [abCast_rfl, abComp_id]
      congr 1
      · congr 1
        rw [← abComp_assoc (g j.val _), ← abComp_assoc (abCast (F := P.obj) _), hc _ _ _, abComp_assoc]
      · congr 1; congr 1
        rw [← abComp_assoc (g j.val _), ← abComp_assoc (abCast (F := P.obj) _), hc _ _ _, abComp_assoc]
    rw [abFinSum_ext hstep, abFinSum_sub, abFinSum_add, abFinSum_add]
    congr 1
    · congr 1
      unfold seriesCompMapHom; rw [abComp_finSum]
      apply abFinSum_ext; intro j
      dsimp only; rw [← abComp_assoc (abCast (F := P.obj) _) (abCast (F := P.obj) _), abCast_nat_comp]
    · congr 1
      unfold seriesCompMapHom; rw [abComp_finSum]
      apply abFinSum_ext; intro j
      dsimp only; rw [← abComp_assoc (abCast (F := P.obj) _) (abCast (F := P.obj) _), abCast_nat_comp]
  rw [hR_split, seriesCompMapHom_homMap, seriesCompMapHom_assoc]
  -- Now expand LHS `pertDefectSucc dM dP (seriesComp g f) k n`
  unfold pertDefectSucc
  -- Rewrite `P.b ∘ (g ∘ f) (k+1) (n+1)` by splitting off `j = 0`
  have hPb :
      abComp (P.b (n + 2 * (k + 1)))
        (abComp (abCast (F := P.obj) (Nat.add_right_comm n 1 (2 * (k + 1)))) (seriesComp g f (k + 1) (n + 1))) =
      abAdd
        (abFinSum (k + 1) (fun j =>
          abComp (abCast (F := P.obj) (by omega : (n + 2 * (k - j.val + 1)) + 2 * j.val = n + 2 * (k + 1)))
            (abComp (g j.val (n + 2 * (k - j.val + 1)))
              (abComp (N.b (n + 2 * (k - j.val + 1)))
                (abComp (abCast (F := N.obj) (Nat.add_right_comm n 1 (2 * (k - j.val + 1))))
                  (f (k - j.val + 1) (n + 1)))))))
        (abAdd
          (abComp (abCast (F := P.obj) (by omega : n + 2 * (k + 1) = n + 2 * (k + 1)))
            (abComp (g (k + 1) n) (abComp (f 0 n) (M.b n))))
          (abSub
            (abComp (abCast (F := P.obj) (by omega : (n + 1) + 2 * k + 1 = n + 2 * (k + 1)))
              (seriesCompHomMap (seriesCompMapHom g dN) f k (n + 1)))
            (abComp (abCast (F := P.obj) (by omega : (n + 1) + 2 * k + 1 = n + 2 * (k + 1)))
              (seriesCompHomMap (seriesCompHomMap dP g) f k (n + 1))))) := by
    unfold seriesComp
    rw [abComp_finSum, abComp_finSum, abFinSum_succ_first]
    -- First term j = 0: P.b ∘ g 0 ∘ f (k+1) = g 0 ∘ N.b ∘ f (k+1)
    have hj0 :
        abComp (P.b (n + 2 * (k + 1)))
          (abComp (abCast (F := P.obj) (Nat.add_right_comm n 1 (2 * (k + 1))))
            (abComp (abCast (F := P.obj) (by omega : ((n + 1) + 2 * (k + 1 - 0)) + 2 * 0 = (n + 1) + 2 * (k + 1)))
              (abComp (g 0 ((n + 1) + 2 * (k + 1 - 0))) (f (k + 1 - 0) (n + 1))))) =
        abComp (abCast (F := P.obj) (by omega : (n + 2 * (k - 0 + 1)) + 2 * 0 = n + 2 * (k + 1)))
          (abComp (g 0 (n + 2 * (k - 0 + 1)))
            (abComp (N.b (n + 2 * (k - 0 + 1)))
              (abComp (abCast (F := N.obj) (Nat.add_right_comm n 1 (2 * (k - 0 + 1))))
                (f (k - 0 + 1) (n + 1))))) := by
      rw [← abComp_assoc (abCast (F := P.obj) (Nat.add_right_comm n 1 (2 * (k + 1)))),
        abCast_nat_comp, abCast_rfl, abId_comp]
      have hnat : abComp (abCast (F := P.obj) (Nat.add_right_comm n 1 (2 * (k + 1))))
          (g 0 ((n + 1) + 2 * (k + 1))) =
          abComp (g 0 (n + 2 * (k + 1) + 1)) (abCast (F := N.obj) (Nat.add_right_comm n 1 (2 * (k + 1)))) := by
        have hstep : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂),
            abComp (abCast (F := P.obj) hm) (g 0 m₁) = abComp (g 0 m₂) (abCast (F := N.obj) hm) := by
          intro m₁ m₂ hm; subst hm; rw [abCast_rfl, abCast_rfl, abId_comp, abComp_id]
        exact hstep _
      dsimp only [Nat.sub_zero]
      rw [← abComp_assoc (abCast (F := P.obj) _), hnat, abComp_assoc, ← abComp_assoc (P.b _),
        hg.1 _, abComp_assoc]
    -- Remaining terms j.succ (j : Fin (k + 1)): use pert_b_comp_g
    have hrem :
        abFinSum (k + 1) (fun j =>
          abComp (P.b (n + 2 * (k + 1)))
            (abComp (abCast (F := P.obj) (Nat.add_right_comm n 1 (2 * (k + 1))))
              (abComp (abCast (F := P.obj) (by omega : ((n + 1) + 2 * (k + 1 - (j.val + 1))) + 2 * (j.val + 1) = (n + 1) + 2 * (k + 1)))
                (abComp (g (j.val + 1) ((n + 1) + 2 * (k + 1 - (j.val + 1))))
                  (f (k + 1 - (j.val + 1)) (n + 1)))))) =
        abAdd
          (abFinSum (k + 1) (fun j =>
            abComp (abCast (F := P.obj) (by omega : (n + 2 * (k - j.val)) + 2 * (j.val + 1) = n + 2 * (k + 1)))
              (abComp (g (j.val + 1) (n + 2 * (k - j.val)))
                (abComp (N.b (n + 2 * (k - j.val)))
                  (abComp (abCast (F := N.obj) (Nat.add_right_comm n 1 (2 * (k - j.val))))
                    (f (k - j.val) (n + 1)))))))
          (abSub
            (abComp (abCast (F := P.obj) (by omega : (n + 1) + 2 * k + 1 = n + 2 * (k + 1)))
              (seriesCompHomMap (seriesCompMapHom g dN) f k (n + 1)))
            (abComp (abCast (F := P.obj) (by omega : (n + 1) + 2 * k + 1 = n + 2 * (k + 1)))
              (seriesCompHomMap (seriesCompHomMap dP g) f k (n + 1)))) := by
      have hterm : ∀ j : Fin (k + 1),
          abComp (P.b (n + 2 * (k + 1)))
            (abComp (abCast (F := P.obj) (Nat.add_right_comm n 1 (2 * (k + 1))))
              (abComp (abCast (F := P.obj) (by omega : ((n + 1) + 2 * (k + 1 - (j.val + 1))) + 2 * (j.val + 1) = (n + 1) + 2 * (k + 1)))
                (abComp (g (j.val + 1) ((n + 1) + 2 * (k + 1 - (j.val + 1))))
                  (f (k + 1 - (j.val + 1)) (n + 1))))) =
          abSub
            (abAdd
              (abComp (abCast (F := P.obj) (by omega : (n + 2 * (k - j.val)) + 2 * (j.val + 1) = n + 2 * (k + 1)))
                (abComp (g (j.val + 1) (n + 2 * (k - j.val)))
                  (abComp (N.b (n + 2 * (k - j.val)))
                    (abComp (abCast (F := N.obj) (Nat.add_right_comm n 1 (2 * (k - j.val))))
                      (f (k - j.val) (n + 1))))))
              (abComp (abCast (F := P.obj) (by omega : ((n + 1) + 2 * (k - j.val)) + 2 * j.val + 1 = n + 2 * (k + 1)))
                (abComp (seriesCompMapHom g dN j.val ((n + 1) + 2 * (k - j.val))) (f (k - j.val) (n + 1)))))
            (abComp (abCast (F := P.obj) (by omega : ((n + 1) + 2 * (k - j.val)) + 2 * j.val + 1 = n + 2 * (k + 1)))
              (abComp (seriesCompHomMap dP g j.val ((n + 1) + 2 * (k - j.val))) (f (k - j.val) (n + 1)))) := by
        intro j
        have hsub : k + 1 - (j.val + 1) = k - j.val := Nat.succ_sub_succ_eq_sub k j.val
        have haux : ∀ {r : Nat} (hr : r = k - j.val)
            (h1 : ((n + 1) + 2 * r) + 2 * (j.val + 1) = (n + 1) + 2 * (k + 1)),
            abComp (P.b (n + 2 * (k + 1)))
              (abComp (abCast (F := P.obj) (Nat.add_right_comm n 1 (2 * (k + 1))))
                (abComp (abCast (F := P.obj) h1) (abComp (g (j.val + 1) ((n + 1) + 2 * r)) (f r (n + 1))))) =
            abSub
              (abAdd
                (abComp (abCast (F := P.obj) (by omega : (n + 2 * (k - j.val)) + 2 * (j.val + 1) = n + 2 * (k + 1)))
                  (abComp (g (j.val + 1) (n + 2 * (k - j.val)))
                    (abComp (N.b (n + 2 * (k - j.val)))
                      (abComp (abCast (F := N.obj) (Nat.add_right_comm n 1 (2 * (k - j.val))))
                        (f (k - j.val) (n + 1))))))
                (abComp (abCast (F := P.obj) (by omega : ((n + 1) + 2 * (k - j.val)) + 2 * j.val + 1 = n + 2 * (k + 1)))
                  (abComp (seriesCompMapHom g dN j.val ((n + 1) + 2 * (k - j.val))) (f (k - j.val) (n + 1)))))
              (abComp (abCast (F := P.obj) (by omega : ((n + 1) + 2 * (k - j.val)) + 2 * j.val + 1 = n + 2 * (k + 1)))
                (abComp (seriesCompHomMap dP g j.val ((n + 1) + 2 * (k - j.val))) (f (k - j.val) (n + 1)))) := by
          intro r hr h1; subst hr
          let m := n + 2 * (k - j.val)
          have hm1 : (n + 1) + 2 * (k - j.val) = m + 1 := Nat.add_right_comm n 1 (2 * (k - j.val))
          have hm2 : m + 2 * (j.val + 1) = n + 2 * (k + 1) := by omega
          -- Shift P.b (n + 2*(k+1)) to P.b (m + 2*(j+1)) via abCast_natural
          have hPbg :
              abComp (P.b (n + 2 * (k + 1)))
                (abComp (abCast (F := P.obj) (Nat.add_right_comm n 1 (2 * (k + 1))))
                  (abComp (abCast (F := P.obj) h1) (g (j.val + 1) ((n + 1) + 2 * (k - j.val))))) =
              abComp (abCast (F := P.obj) hm2)
                (abComp (P.b (m + 2 * (j.val + 1)))
                  (abComp (abCast (F := P.obj) (Nat.add_right_comm m 1 (2 * (j.val + 1))))
                    (abComp (g (j.val + 1) (m + 1)) (abCast (F := N.obj) hm1)))) := by
            have hstep : ∀ {a₁ a₂ : Nat} (ha : a₁ = a₂) (hb : a₂ + 2 * (j.val + 1) = (n + 2 * (k + 1)) + 1)
                (hc : a₁ + 2 * (j.val + 1) = (n + 2 * (k + 1)) + 1),
                abComp (abCast (F := P.obj) hc) (g (j.val + 1) a₁) =
                  abComp (abCast (F := P.obj) hb) (abComp (g (j.val + 1) a₂) (abCast (F := N.obj) ha)) := by
              intro a₁ a₂ ha hb hc; subst ha; rw [abCast_rfl, abComp_id]
            rw [← abComp_assoc (abCast (F := P.obj) (Nat.add_right_comm n 1 (2 * (k + 1)))),
              abCast_nat_comp, hstep hm1 (by omega) _]
            have hcast2 : abCast (F := P.obj) (by omega : (m + 1) + 2 * (j.val + 1) = (n + 2 * (k + 1)) + 1) =
                abComp (abCast (F := P.obj) (congrArg (· + 1) hm2)) (abCast (F := P.obj) (Nat.add_right_comm m 1 (2 * (j.val + 1)))) := by
              rw [abCast_nat_comp]
            rw [hcast2, abComp_assoc (abCast (F := P.obj) (congrArg (· + 1) hm2)),
              ← abComp_assoc (P.b _), ← abCast_natural P.b hm2, abComp_assoc]
          rw [← abComp_assoc (abCast (F := P.obj) h1), ← abComp_assoc (abCast (F := P.obj) _),
            ← abComp_assoc (P.b _), hPbg,
            ← abComp_assoc (abCast (F := P.obj) (Nat.add_right_comm m 1 (2 * (j.val + 1)))),
            ← abComp_assoc (P.b _), pert_b_comp_g hg j.val m]
          unfold abSub
          rw [abAdd_comp, abAdd_comp, abNeg_comp, abComp_add, abComp_add, abComp_neg, abAdd_comp, abAdd_comp, abNeg_comp]
          congr 1
          · congr 1
            have hmap : ∀ {a₁ a₂ : Nat} (ha : a₁ = a₂)
                (hA : a₂ + 2 * j.val + 1 = m + 2 * (j.val + 1))
                (hB : a₁ + 2 * j.val + 1 = n + 2 * (k + 1)),
                abComp (abCast (F := P.obj) hm2)
                  (abComp (abCast (F := P.obj) hA) (abComp (seriesCompMapHom g dN j.val a₂) (abCast (F := N.obj) ha))) =
                abComp (abCast (F := P.obj) hB) (seriesCompMapHom g dN j.val a₁) := by
              intro a₁ a₂ ha hA hB; subst ha; rw [abCast_rfl, abComp_id, ← abComp_assoc, abCast_nat_comp]
            rw [abComp_assoc (abCast (F := P.obj) _) (seriesCompMapHom g dN j.val _), hmap hm1 _ _, abComp_assoc]
          · congr 1
            have hhom : ∀ {a₁ a₂ : Nat} (ha : a₁ = a₂)
                (hA : a₂ + 2 * j.val + 1 = m + 2 * (j.val + 1))
                (hB : a₁ + 2 * j.val + 1 = n + 2 * (k + 1)),
                abComp (abCast (F := P.obj) hm2)
                  (abComp (abCast (F := P.obj) hA) (abComp (seriesCompHomMap dP g j.val a₂) (abCast (F := N.obj) ha))) =
                abComp (abCast (F := P.obj) hB) (seriesCompHomMap dP g j.val a₁) := by
              intro a₁ a₂ ha hA hB; subst ha; rw [abCast_rfl, abComp_id, ← abComp_assoc, abCast_nat_comp]
            rw [abComp_assoc (abCast (F := P.obj) _) (seriesCompHomMap dP g j.val _), hhom hm1 _ _, abComp_assoc]
        exact haux hsub _
      rw [abFinSum_ext hterm, abFinSum_sub, abFinSum_add]
      -- Rearrange `abSub (abAdd A B) C = abAdd A (abSub B C)`
      unfold abSub; rw [abAdd_assoc]
      congr 1
      unfold seriesCompHomMap
      rw [abComp_finSum, abComp_finSum]
      congr 1
      · apply abFinSum_ext; intro j; dsimp only; rw [← abComp_assoc (abCast (F := P.obj) _) (abCast (F := P.obj) _), abCast_nat_comp]
      · congr 1; apply abFinSum_ext; intro j; dsimp only; rw [← abComp_assoc (abCast (F := P.obj) _) (abCast (F := P.obj) _), abCast_nat_comp]
    dsimp only [Fin.val_succ]
    rw [hj0, hrem]
    -- Now combine `j = 0` term with `j = 1..k` terms of `hrem`, leaving `j = k + 1` term!
    -- Split `hrem`'s first sum (length k + 1) into `j = 0..k-1` + `j = k`
    -- Wait: `j = 0` term + `hrem`'s first sum (over j : Fin (k + 1)) is a sum of length k + 2!
    -- Split that sum of length k + 2 at its LAST term (j = k + 1), which is `g (k + 1) ∘ N.b n ∘ f 0 (n + 1)`!
    have hcomb :
        abAdd
          (abComp (abCast (F := P.obj) (by omega : (n + 2 * (k - 0 + 1)) + 2 * 0 = n + 2 * (k + 1)))
            (abComp (g 0 (n + 2 * (k - 0 + 1)))
              (abComp (N.b (n + 2 * (k - 0 + 1)))
                (abComp (abCast (F := N.obj) (Nat.add_right_comm n 1 (2 * (k - 0 + 1))))
                  (f (k - 0 + 1) (n + 1))))))
          (abFinSum (k + 1) (fun j =>
            abComp (abCast (F := P.obj) (by omega : (n + 2 * (k - j.val)) + 2 * (j.val + 1) = n + 2 * (k + 1)))
              (abComp (g (j.val + 1) (n + 2 * (k - j.val)))
                (abComp (N.b (n + 2 * (k - j.val)))
                  (abComp (abCast (F := N.obj) (Nat.add_right_comm n 1 (2 * (k - j.val))))
                    (f (k - j.val) (n + 1))))))) =
        abAdd
          (abFinSum (k + 1) (fun j =>
            abComp (abCast (F := P.obj) (by omega : (n + 2 * (k - j.val + 1)) + 2 * j.val = n + 2 * (k + 1)))
              (abComp (g j.val (n + 2 * (k - j.val + 1)))
                (abComp (N.b (n + 2 * (k - j.val + 1)))
                  (abComp (abCast (F := N.obj) (Nat.add_right_comm n 1 (2 * (k - j.val + 1))))
                    (f (k - j.val + 1) (n + 1)))))))
          (abComp (abCast (F := P.obj) (by omega : n + 2 * (k + 1) = n + 2 * (k + 1)))
            (abComp (g (k + 1) n) (abComp (f 0 n) (M.b n)))) := by
      let F : Fin (k + 2) → AbHom (M.obj (n + 1)) (P.obj (n + 2 * (k + 1))) := fun j =>
        abComp (abCast (F := P.obj) (by omega : (n + 2 * (k + 1 - j.val)) + 2 * j.val = n + 2 * (k + 1)))
          (abComp (g j.val (n + 2 * (k + 1 - j.val)))
            (abComp (N.b (n + 2 * (k + 1 - j.val)))
              (abComp (abCast (F := N.obj) (Nat.add_right_comm n 1 (2 * (k + 1 - j.val))))
                (f (k + 1 - j.val) (n + 1)))))
      have h1 : abFinSum (k + 2) F = abAdd (F ⟨0, Nat.zero_lt_succ _⟩) (abFinSum (k + 1) (fun j => F j.succ)) :=
        abFinSum_succ_first (k + 1) F
      have h2 : abFinSum (k + 2) F = abAdd (abFinSum (k + 1) (fun j => F j.castSucc)) (F ⟨k + 1, Nat.lt_succ_self _⟩) := rfl
      have hEq := h1.symm.trans h2
      have hL1 : F ⟨0, Nat.zero_lt_succ _⟩ =
          abComp (abCast (F := P.obj) (by omega : (n + 2 * (k - 0 + 1)) + 2 * 0 = n + 2 * (k + 1)))
            (abComp (g 0 (n + 2 * (k - 0 + 1)))
              (abComp (N.b (n + 2 * (k - 0 + 1)))
                (abComp (abCast (F := N.obj) (Nat.add_right_comm n 1 (2 * (k - 0 + 1))))
                  (f (k - 0 + 1) (n + 1))))) := rfl
      have hL2 : abFinSum (k + 1) (fun j => F j.succ) =
          abFinSum (k + 1) (fun j =>
            abComp (abCast (F := P.obj) (by omega : (n + 2 * (k - j.val)) + 2 * (j.val + 1) = n + 2 * (k + 1)))
              (abComp (g (j.val + 1) (n + 2 * (k - j.val)))
                (abComp (N.b (n + 2 * (k - j.val)))
                  (abComp (abCast (F := N.obj) (Nat.add_right_comm n 1 (2 * (k - j.val))))
                    (f (k - j.val) (n + 1)))))) := by
        apply abFinSum_ext; intro j
        dsimp only [F, Fin.val_succ]
        have hsub : k + 1 - (j.val + 1) = k - j.val := Nat.succ_sub_succ_eq_sub k j.val
        have haux : ∀ {r : Nat} (hr : r = k - j.val) (hc : (n + 2 * r) + 2 * (j.val + 1) = n + 2 * (k + 1)),
            abComp (abCast (F := P.obj) hc) (abComp (g (j.val + 1) (n + 2 * r))
              (abComp (N.b (n + 2 * r)) (abComp (abCast (F := N.obj) (Nat.add_right_comm n 1 (2 * r))) (f r (n + 1))))) =
            abComp (abCast (F := P.obj) (by omega : (n + 2 * (k - j.val)) + 2 * (j.val + 1) = n + 2 * (k + 1)))
              (abComp (g (j.val + 1) (n + 2 * (k - j.val)))
                (abComp (N.b (n + 2 * (k - j.val)))
                  (abComp (abCast (F := N.obj) (Nat.add_right_comm n 1 (2 * (k - j.val)))) (f (k - j.val) (n + 1))))) := by
          intro r hr hc; subst hr; rfl
        exact haux hsub _
      have hR1 : abFinSum (k + 1) (fun j => F j.castSucc) =
          abFinSum (k + 1) (fun j =>
            abComp (abCast (F := P.obj) (by omega : (n + 2 * (k - j.val + 1)) + 2 * j.val = n + 2 * (k + 1)))
              (abComp (g j.val (n + 2 * (k - j.val + 1)))
                (abComp (N.b (n + 2 * (k - j.val + 1)))
                  (abComp (abCast (F := N.obj) (Nat.add_right_comm n 1 (2 * (k - j.val + 1))))
                    (f (k - j.val + 1) (n + 1)))))) := by
        apply abFinSum_ext; intro j
        dsimp only [F, Fin.val_castSucc]
        have hsub : k + 1 - j.val = k - j.val + 1 := Nat.succ_sub (Nat.le_of_lt_succ j.isLt)
        have haux : ∀ {r : Nat} (hr : r = k - j.val + 1) (hc : (n + 2 * r) + 2 * j.val = n + 2 * (k + 1)),
            abComp (abCast (F := P.obj) hc) (abComp (g j.val (n + 2 * r))
              (abComp (N.b (n + 2 * r)) (abComp (abCast (F := N.obj) (Nat.add_right_comm n 1 (2 * r))) (f r (n + 1))))) =
            abComp (abCast (F := P.obj) (by omega : (n + 2 * (k - j.val + 1)) + 2 * j.val = n + 2 * (k + 1)))
              (abComp (g j.val (n + 2 * (k - j.val + 1)))
                (abComp (N.b (n + 2 * (k - j.val + 1)))
                  (abComp (abCast (F := N.obj) (Nat.add_right_comm n 1 (2 * (k - j.val + 1)))) (f (k - j.val + 1) (n + 1))))) := by
          intro r hr hc; subst hr; rfl
        exact haux hsub _
      have hR2 : F ⟨k + 1, Nat.lt_succ_self _⟩ =
          abComp (abCast (F := P.obj) (by omega : n + 2 * (k + 1) = n + 2 * (k + 1)))
            (abComp (g (k + 1) n) (abComp (f 0 n) (M.b n))) := by
        dsimp only [F]
        have hsub : k + 1 - (k + 1) = 0 := Nat.sub_self (k + 1)
        have haux : ∀ {r : Nat} (hr : r = 0) (hc : (n + 2 * r) + 2 * (k + 1) = n + 2 * (k + 1)),
            abComp (abCast (F := P.obj) hc) (abComp (g (k + 1) (n + 2 * r))
              (abComp (N.b (n + 2 * r)) (abComp (abCast (F := N.obj) (Nat.add_right_comm n 1 (2 * r))) (f r (n + 1))))) =
            abComp (abCast (F := P.obj) (by omega : n + 2 * (k + 1) = n + 2 * (k + 1)))
              (abComp (g (k + 1) n) (abComp (f 0 n) (M.b n))) := by
          intro r hr hc; subst hr
          rw [abCast_rfl, abId_comp]
          change abComp (g (k + 1) n) (abComp (N.b n) (abComp (abCast (F := N.obj) _) (f 0 (n + 1)))) =
            abComp (abId (P.obj (n + 2 * (k + 1)))) (abComp (g (k + 1) n) (abComp (f 0 n) (M.b n)))
          rw [abCast_rfl, abId_comp, hf0 n, abId_comp]
        exact haux hsub _
      rw [← hL1, ← hL2, ← hR1, ← hR2]
      exact hEq
    rw [← abAdd_assoc, hcomb, abAdd_assoc]
  -- Also expand `(g ∘ f) (k+1) n ∘ M.b n` by splitting off last term `j = k + 1`
  have hMb :
      abComp (seriesComp g f (k + 1) n) (M.b n) =
      abAdd
        (abFinSum (k + 1) (fun j =>
          abComp (abCast (F := P.obj) (by omega : (n + 2 * (k - j.val + 1)) + 2 * j.val = n + 2 * (k + 1)))
            (abComp (g j.val (n + 2 * (k - j.val + 1))) (abComp (f (k - j.val + 1) n) (M.b n)))))
        (abComp (abCast (F := P.obj) (by omega : n + 2 * (k + 1) = n + 2 * (k + 1)))
          (abComp (g (k + 1) n) (abComp (f 0 n) (M.b n)))) := by
    unfold seriesComp
    rw [abFinSum_comp]
    change abAdd (abFinSum (k + 1) _) _ = _
    congr 1
    · apply abFinSum_ext; intro j
      dsimp only [Fin.val_castSucc]
      have hsub : k + 1 - j.val = k - j.val + 1 := Nat.succ_sub (Nat.le_of_lt_succ j.isLt)
      have haux : ∀ {r : Nat} (hr : r = k - j.val + 1) (hc : (n + 2 * r) + 2 * j.val = n + 2 * (k + 1)),
          abComp (abComp (abCast (F := P.obj) hc) (abComp (g j.val (n + 2 * r)) (f r n))) (M.b n) =
            abComp (abCast (F := P.obj) (by omega : (n + 2 * (k - j.val + 1)) + 2 * j.val = n + 2 * (k + 1)))
              (abComp (g j.val (n + 2 * (k - j.val + 1))) (abComp (f (k - j.val + 1) n) (M.b n))) := by
        intro r hr hc; subst hr; rw [abComp_assoc, abComp_assoc]
      exact haux hsub _
    · dsimp only
      have hsub : k + 1 - (k + 1) = 0 := Nat.sub_self (k + 1)
      have haux : ∀ {r : Nat} (hr : r = 0) (hc : (n + 2 * r) + 2 * (k + 1) = n + 2 * (k + 1)),
          abComp (abComp (abCast (F := P.obj) hc) (abComp (g (k + 1) (n + 2 * r)) (f r n))) (M.b n) =
            abComp (abCast (F := P.obj) (by omega : n + 2 * (k + 1) = n + 2 * (k + 1)))
              (abComp (g (k + 1) n) (abComp (f 0 n) (M.b n))) := by
        intro r hr hc; subst hr; rw [abComp_assoc, abComp_assoc]; rfl
      exact haux hsub _
  rw [hPb, hMb, seriesCompHomMap_assoc]
  -- Pure abelian group cancellation: `((A + (C + (B - D))) + D) - ((E + C) + F) = (A + B) - (E + F)`!
  have hcancel : ∀ {X Y : Ab} (A B C D E F : AbHom X Y),
      abSub (abAdd (abAdd A (abAdd C (abSub B D))) D) (abAdd (abAdd E C) F) =
        abSub (abAdd A B) (abAdd E F) := by
    intro X Y A B C D E F
    unfold abSub
    apply AbHom.ext; intro x
    change Y.add (Y.add (Y.add (A.toFun x) (Y.add (C.toFun x) (Y.add (B.toFun x) (Y.neg (D.toFun x))))) (D.toFun x))
      (Y.neg (Y.add (Y.add (E.toFun x) (C.toFun x)) (F.toFun x))) =
      Y.add (Y.add (A.toFun x) (B.toFun x)) (Y.neg (Y.add (E.toFun x) (F.toFun x)))
    have hneg_add : ∀ u v : Y.carrier, Y.neg (Y.add u v) = Y.add (Y.neg u) (Y.neg v) :=
      fun u v => (abNeg (abId Y)).map_add u v
    have hD : Y.add (Y.add (A.toFun x) (Y.add (C.toFun x) (Y.add (B.toFun x) (Y.neg (D.toFun x))))) (D.toFun x) =
        Y.add (Y.add (A.toFun x) (B.toFun x)) (C.toFun x) := by
      rw [Y.add_assoc (A.toFun x), Y.add_assoc (C.toFun x), Y.add_assoc (B.toFun x),
        Y.neg_add_cancel, Y.add_zero, Y.add_comm (C.toFun x) (B.toFun x), ← Y.add_assoc]
    rw [hD, hneg_add, hneg_add, Y.add_assoc (Y.add (A.toFun x) (B.toFun x)),
      ← Y.add_assoc (C.toFun x), Y.add_comm (Y.neg (E.toFun x)) (Y.neg (C.toFun x)),
      ← Y.add_assoc (C.toFun x), Y.add_comm (C.toFun x) (Y.neg (C.toFun x)),
      Y.neg_add_cancel, Y.zero_add, ← hneg_add]
  exact hcancel _ _ _ _ _ _

-- Degree-0 defect of composition `g ∘ f`
private theorem pertDefectZero_comp {M N P : MixedComplex}
    {dM : SeriesHomotopy M M} {dN : SeriesHomotopy N N} {dP : SeriesHomotopy P P}
    {g : SeriesMap N P} {f : SeriesMap M N}
    (hg : IsPertMorphism dN dP g) (k : Nat) :
    pertDefectZero dM dP (seriesComp g f) k =
      abFinSum (k + 1) (fun j =>
        abComp (abCast (F := P.obj) (by omega : (2 * (k - j.val) + 1) + 2 * j.val = 2 * k + 1))
          (abComp (g j.val (2 * (k - j.val) + 1)) (pertDefectZero dM dN f (k - j.val)))) := by
  have hR_split :
      abFinSum (k + 1) (fun j =>
        abComp (abCast (F := P.obj) (by omega : (2 * (k - j.val) + 1) + 2 * j.val = 2 * k + 1))
          (abComp (g j.val (2 * (k - j.val) + 1)) (pertDefectZero dM dN f (k - j.val)))) =
      abSub
        (abAdd
          (abFinSum (k + 1) (fun j =>
            abComp (abCast (F := P.obj) (by omega : (2 * (k - j.val) + 1) + 2 * j.val = 2 * k + 1))
              (abComp (g j.val (2 * (k - j.val) + 1))
                (abComp (N.b (2 * (k - j.val) + 1))
                  (abComp (abCast (F := N.obj) (Nat.zero_add (2 * (k - j.val + 1))))
                    (f (k - j.val + 1) 0))))))
          (abComp (abCast (F := P.obj) (by omega : 0 + 2 * k + 1 = 2 * k + 1))
            (seriesCompMapHom g (seriesCompHomMap dN f) k 0)))
        (abComp (abCast (F := P.obj) (by omega : 0 + 2 * k + 1 = 2 * k + 1))
          (seriesCompMapHom g (seriesCompMapHom f dM) k 0)) := by
    unfold pertDefectZero
    have hstep : ∀ j : Fin (k + 1),
        abComp (abCast (F := P.obj) (by omega : (2 * (k - j.val) + 1) + 2 * j.val = 2 * k + 1))
          (abComp (g j.val (2 * (k - j.val) + 1))
            (abSub
              (abAdd
                (abComp (N.b (2 * (k - j.val) + 1))
                  (abComp (abCast (F := N.obj) (Nat.zero_add (2 * (k - j.val + 1)))) (f (k - j.val + 1) 0)))
                (abComp (abCast (F := N.obj) (by omega : 0 + 2 * (k - j.val) + 1 = 2 * (k - j.val) + 1))
                  (seriesCompHomMap dN f (k - j.val) 0)))
              (abComp (abCast (F := N.obj) (by omega : 0 + 2 * (k - j.val) + 1 = 2 * (k - j.val) + 1))
                (seriesCompMapHom f dM (k - j.val) 0)))) =
        abSub
          (abAdd
            (abComp (abCast (F := P.obj) (by omega : (2 * (k - j.val) + 1) + 2 * j.val = 2 * k + 1))
              (abComp (g j.val (2 * (k - j.val) + 1))
                (abComp (N.b (2 * (k - j.val) + 1))
                  (abComp (abCast (F := N.obj) (Nat.zero_add (2 * (k - j.val + 1)))) (f (k - j.val + 1) 0)))))
            (abComp (abCast (F := P.obj) (by omega : (0 + 2 * (k - j.val) + 1) + 2 * j.val = 2 * k + 1))
              (abComp (g j.val (0 + 2 * (k - j.val) + 1))
                (seriesCompHomMap dN f (k - j.val) 0))))
          (abComp (abCast (F := P.obj) (by omega : (0 + 2 * (k - j.val) + 1) + 2 * j.val = 2 * k + 1))
            (abComp (g j.val (0 + 2 * (k - j.val) + 1))
              (seriesCompMapHom f dM (k - j.val) 0))) := by
      intro j
      unfold abSub
      rw [abComp_add, abComp_neg, abComp_add, abComp_add, abComp_neg, abComp_add]
      have hc : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (hA : m₂ + 2 * j.val = 2 * k + 1)
          (hB : m₁ + 2 * j.val = 2 * k + 1),
          abComp (abCast (F := P.obj) hA) (abComp (g j.val m₂) (abCast (F := N.obj) hm)) =
            abComp (abCast (F := P.obj) hB) (g j.val m₁) := by
        intro m₁ m₂ hm hA hB; subst hm; rw [abCast_rfl, abComp_id]
      congr 1
      · congr 1
        rw [← abComp_assoc (g j.val _), ← abComp_assoc (abCast (F := P.obj) _), hc _ _ _, abComp_assoc]
      · congr 1
        rw [← abComp_assoc (g j.val _), ← abComp_assoc (abCast (F := P.obj) _), hc _ _ _, abComp_assoc]
    rw [abFinSum_ext hstep, abFinSum_sub, abFinSum_add]
    congr 1
    · congr 1
      unfold seriesCompMapHom; rw [abComp_finSum]
      apply abFinSum_ext; intro j
      dsimp only; rw [← abComp_assoc (abCast (F := P.obj) _) (abCast (F := P.obj) _), abCast_nat_comp]
    · unfold seriesCompMapHom; rw [abComp_finSum]
      apply abFinSum_ext; intro j
      dsimp only; rw [← abComp_assoc (abCast (F := P.obj) _) (abCast (F := P.obj) _), abCast_nat_comp]
  rw [hR_split, seriesCompMapHom_homMap, seriesCompMapHom_assoc]
  unfold pertDefectZero
  have hPb :
      abComp (P.b (2 * k + 1))
        (abComp (abCast (F := P.obj) (Nat.zero_add (2 * (k + 1)))) (seriesComp g f (k + 1) 0)) =
      abAdd
        (abFinSum (k + 1) (fun j =>
          abComp (abCast (F := P.obj) (by omega : (2 * (k - j.val) + 1) + 2 * j.val = 2 * k + 1))
            (abComp (g j.val (2 * (k - j.val) + 1))
              (abComp (N.b (2 * (k - j.val) + 1))
                (abComp (abCast (F := N.obj) (Nat.zero_add (2 * (k - j.val + 1))))
                  (f (k - j.val + 1) 0))))))
        (abSub
          (abComp (abCast (F := P.obj) (by omega : 0 + 2 * k + 1 = 2 * k + 1))
            (seriesCompHomMap (seriesCompMapHom g dN) f k 0))
          (abComp (abCast (F := P.obj) (by omega : 0 + 2 * k + 1 = 2 * k + 1))
            (seriesCompHomMap (seriesCompHomMap dP g) f k 0))) := by
    unfold seriesComp
    rw [abComp_finSum, abComp_finSum, abFinSum_succ_first]
    -- `j = 0` term
    have hj0 :
        abComp (P.b (2 * k + 1))
          (abComp (abCast (F := P.obj) (Nat.zero_add (2 * (k + 1))))
            (abComp (abCast (F := P.obj) (by omega : (0 + 2 * (k + 1 - 0)) + 2 * 0 = 0 + 2 * (k + 1)))
              (abComp (g 0 (0 + 2 * (k + 1 - 0))) (f (k + 1 - 0) 0)))) =
        abComp (abCast (F := P.obj) (by omega : (2 * (k - 0) + 1) + 2 * 0 = 2 * k + 1))
          (abComp (g 0 (2 * (k - 0) + 1))
            (abComp (N.b (2 * (k - 0) + 1))
              (abComp (abCast (F := N.obj) (Nat.zero_add (2 * (k - 0 + 1))))
                (f (k - 0 + 1) 0)))) := by
      have haux : ∀ {m : Nat} (f0 : AbHom (M.obj 0) (N.obj m)) (hm : m = 2 * (k + 1))
          (hc1 : m + 2 * 0 = 0 + 2 * (k + 1))
          (hc2 : 0 + 2 * (k + 1) = (2 * k + 1) + 1)
          (hc3 : (2 * k + 1) + 2 * 0 = 2 * k + 1),
          abComp (P.b (2 * k + 1))
            (abComp (abCast (F := P.obj) hc2)
              (abComp (abCast (F := P.obj) hc1) (abComp (g 0 m) f0))) =
          abComp (abCast (F := P.obj) hc3)
            (abComp (g 0 (2 * k + 1))
              (abComp (N.b (2 * k + 1))
                (abComp (abCast (F := N.obj) hm) f0))) := by
        intro m f0 hm hc1 hc2 hc3
        subst hm
        rw [abCast_rfl, abId_comp, ← abComp_assoc (abCast (F := P.obj) hc2), abCast_nat_comp,
          abCast_rfl, abId_comp, abCast_rfl, abId_comp, ← abComp_assoc (P.b _)]
        change abComp (abComp (P.b (2 * k + 1)) (g 0 ((2 * k + 1) + 1))) f0 = _
        rw [hg.1 (2 * k + 1), abComp_assoc]
      exact haux (f (k + 1) 0) (Nat.zero_add (2 * (k + 1))) _ _ _
    -- `j = j' + 1` terms: split off `j' = k` (where `k - j' = 0`, using `pert_b_comp_g_zero`)
    -- vs `j' < k` (where `k - j' ≥ 1`, using `pert_b_comp_g`)
    have hrest :
        abFinSum (k + 1) (fun j' =>
          abComp (P.b (2 * k + 1))
            (abComp (abCast (F := P.obj) (Nat.zero_add (2 * (k + 1))))
              (abComp (abCast (F := P.obj) (by omega : (0 + 2 * (k + 1 - (j'.val + 1))) + 2 * (j'.val + 1) = 0 + 2 * (k + 1)))
                (abComp (g (j'.val + 1) (0 + 2 * (k + 1 - (j'.val + 1)))) (f (k + 1 - (j'.val + 1)) 0))))) =
        abAdd
          (abFinSum k (fun j' =>
            abComp (abCast (F := P.obj) (by omega : (2 * (k - (j'.val + 1)) + 1) + 2 * (j'.val + 1) = 2 * k + 1))
              (abComp (g (j'.val + 1) (2 * (k - (j'.val + 1)) + 1))
                (abComp (N.b (2 * (k - (j'.val + 1)) + 1))
                  (abComp (abCast (F := N.obj) (Nat.zero_add (2 * (k - (j'.val + 1) + 1))))
                    (f (k - (j'.val + 1) + 1) 0))))))
          (abSub
            (abComp (abCast (F := P.obj) (by omega : 0 + 2 * k + 1 = 2 * k + 1))
              (seriesCompHomMap (seriesCompMapHom g dN) f k 0))
            (abComp (abCast (F := P.obj) (by omega : 0 + 2 * k + 1 = 2 * k + 1))
              (seriesCompHomMap (seriesCompHomMap dP g) f k 0))) := by
      -- Split LHS at last term `j' = k`
      change abAdd (abFinSum k _) _ = _
      -- Split the two `seriesCompHomMap` terms on RHS at `j' = k` too
      have hsplit_hom : ∀ (K : SeriesHomotopy N P),
          abComp (abCast (F := P.obj) (by omega : 0 + 2 * k + 1 = 2 * k + 1))
            (seriesCompHomMap K f k 0) =
          abAdd
            (abFinSum k (fun j' =>
              abComp (abCast (F := P.obj) (by omega : (0 + 2 * (k - j'.val)) + 2 * j'.val + 1 = 2 * k + 1))
                (abComp (K j'.val (0 + 2 * (k - j'.val))) (f (k - j'.val) 0))))
            (abComp (abCast (F := P.obj) (by omega : 0 + 2 * k + 1 = 2 * k + 1))
              (abComp (K k 0) (f 0 0))) := by
        intro K
        unfold seriesCompHomMap; rw [abComp_finSum]
        change abAdd (abFinSum k _) _ = _
        congr 1
        · apply abFinSum_ext; intro j'
          dsimp only [Fin.val_castSucc]
          rw [← abComp_assoc (abCast (F := P.obj) _) (abCast (F := P.obj) _), abCast_nat_comp]
        · dsimp only
          have hsub : k - k = 0 := Nat.sub_self k
          have haux : ∀ {r : Nat} (hr : r = 0)
              (h1 : (0 + 2 * r) + 2 * k + 1 = 0 + 2 * k + 1)
              (h2 : 0 + 2 * k + 1 = 2 * k + 1),
              abComp (abCast (F := P.obj) h2)
                (abComp (abCast (F := P.obj) h1) (abComp (K k (0 + 2 * r)) (f r 0))) =
              abComp (abCast (F := P.obj) h2) (abComp (K k 0) (f 0 0)) := by
            intro r hr h1 h2; subst hr; rw [← abComp_assoc (abCast (F := P.obj) h2), abCast_nat_comp]
          exact haux hsub _ _
      rw [hsplit_hom (seriesCompMapHom g dN), hsplit_hom (seriesCompHomMap dP g)]
      -- Rewrite the last term (`j' = k`) using `pert_b_comp_g_zero`
      have hlast :
          abComp (P.b (2 * k + 1))
            (abComp (abCast (F := P.obj) (Nat.zero_add (2 * (k + 1))))
              (abComp (abCast (F := P.obj) (by omega : (0 + 2 * (k + 1 - (k + 1))) + 2 * (k + 1) = 0 + 2 * (k + 1)))
                (abComp (g (k + 1) (0 + 2 * (k + 1 - (k + 1)))) (f (k + 1 - (k + 1)) 0)))) =
          abSub
            (abComp (abCast (F := P.obj) (by omega : 0 + 2 * k + 1 = 2 * k + 1))
              (abComp (seriesCompMapHom g dN k 0) (f 0 0)))
            (abComp (abCast (F := P.obj) (by omega : 0 + 2 * k + 1 = 2 * k + 1))
              (abComp (seriesCompHomMap dP g k 0) (f 0 0))) := by
        have hsub : k + 1 - (k + 1) = 0 := Nat.sub_self (k + 1)
        have haux : ∀ {r : Nat} (hr : r = 0)
            (hc1 : (0 + 2 * r) + 2 * (k + 1) = 0 + 2 * (k + 1)),
            abComp (P.b (2 * k + 1))
              (abComp (abCast (F := P.obj) (Nat.zero_add (2 * (k + 1))))
                (abComp (abCast (F := P.obj) hc1) (abComp (g (k + 1) (0 + 2 * r)) (f r 0)))) =
            abSub
              (abComp (abCast (F := P.obj) (by omega : 0 + 2 * k + 1 = 2 * k + 1))
                (abComp (seriesCompMapHom g dN k 0) (f 0 0)))
              (abComp (abCast (F := P.obj) (by omega : 0 + 2 * k + 1 = 2 * k + 1))
                (abComp (seriesCompHomMap dP g k 0) (f 0 0))) := by
          intro r hr hc1; subst hr
          rw [← abComp_assoc (abCast (F := P.obj) (Nat.zero_add (2 * (k + 1)))), abCast_nat_comp,
            ← abComp_assoc (abCast (F := P.obj) _), ← abComp_assoc (P.b (2 * k + 1))]
          change abComp (abComp (P.b (2 * k + 1)) (abComp (abCast (F := P.obj) (Nat.zero_add (2 * (k + 1)))) (g (k + 1) 0))) (f 0 0) = _
          rw [pert_b_comp_g_zero hg k, abSub_comp, abComp_assoc, abComp_assoc]
        exact haux hsub _
      -- Rewrite each `j' : Fin k` term using `pert_b_comp_g`
      have hbody :
          abFinSum k (fun j' =>
            abComp (P.b (2 * k + 1))
              (abComp (abCast (F := P.obj) (Nat.zero_add (2 * (k + 1))))
                (abComp (abCast (F := P.obj) (by omega : (0 + 2 * (k + 1 - (j'.val + 1))) + 2 * (j'.val + 1) = 0 + 2 * (k + 1)))
                  (abComp (g (j'.val + 1) (0 + 2 * (k + 1 - (j'.val + 1)))) (f (k + 1 - (j'.val + 1)) 0))))) =
          abAdd
            (abFinSum k (fun j' =>
              abComp (abCast (F := P.obj) (by omega : (2 * (k - (j'.val + 1)) + 1) + 2 * (j'.val + 1) = 2 * k + 1))
                (abComp (g (j'.val + 1) (2 * (k - (j'.val + 1)) + 1))
                  (abComp (N.b (2 * (k - (j'.val + 1)) + 1))
                    (abComp (abCast (F := N.obj) (Nat.zero_add (2 * (k - (j'.val + 1) + 1))))
                      (f (k - (j'.val + 1) + 1) 0))))))
            (abSub
              (abFinSum k (fun j' =>
                abComp (abCast (F := P.obj) (by omega : (0 + 2 * (k - j'.val)) + 2 * j'.val + 1 = 2 * k + 1))
                  (abComp (seriesCompMapHom g dN j'.val (0 + 2 * (k - j'.val))) (f (k - j'.val) 0))))
              (abFinSum k (fun j' =>
                abComp (abCast (F := P.obj) (by omega : (0 + 2 * (k - j'.val)) + 2 * j'.val + 1 = 2 * k + 1))
                  (abComp (seriesCompHomMap dP g j'.val (0 + 2 * (k - j'.val))) (f (k - j'.val) 0))))) := by
        rw [← abFinSum_sub, ← abFinSum_add]
        apply abFinSum_ext; intro j'
        have hsub : k + 1 - (j'.val + 1) = k - j'.val := by omega
        have hsub2 : k - (j'.val + 1) + 1 = k - j'.val := by omega
        let m := 2 * (k - (j'.val + 1)) + 1
        have hm1 : m + 1 = 0 + 2 * (k - j'.val) := by omega
        have hm2 : m + 2 * (j'.val + 1) = 2 * k + 1 := by omega
        have haux : ∀ {r : Nat} (hr : r = k - j'.val)
            (h1 : (0 + 2 * r) + 2 * (j'.val + 1) = 0 + 2 * (k + 1)),
            abComp (P.b (2 * k + 1))
              (abComp (abCast (F := P.obj) (Nat.zero_add (2 * (k + 1))))
                (abComp (abCast (F := P.obj) h1) (abComp (g (j'.val + 1) (0 + 2 * r)) (f r 0)))) =
            abAdd
              (abComp (abCast (F := P.obj) hm2)
                (abComp (g (j'.val + 1) m)
                  (abComp (N.b m)
                    (abComp (abCast (F := N.obj) (Nat.zero_add (2 * (k - (j'.val + 1) + 1))))
                      (f (k - (j'.val + 1) + 1) 0)))))
              (abSub
                (abComp (abCast (F := P.obj) (by omega : (0 + 2 * (k - j'.val)) + 2 * j'.val + 1 = 2 * k + 1))
                  (abComp (seriesCompMapHom g dN j'.val (0 + 2 * (k - j'.val))) (f (k - j'.val) 0)))
                (abComp (abCast (F := P.obj) (by omega : (0 + 2 * (k - j'.val)) + 2 * j'.val + 1 = 2 * k + 1))
                  (abComp (seriesCompHomMap dP g j'.val (0 + 2 * (k - j'.val))) (f (k - j'.val) 0)))) := by
          intro r hr h1; subst hr
          have hP_cast : ∀ {a : Nat} (ha : a = 2 * k + 1)
              (h_in : (m + 1) + 2 * (j'.val + 1) = a + 1),
              abComp (P.b (2 * k + 1))
                (abComp (abCast (F := P.obj) (congrArg (· + 1) ha))
                  (abComp (abCast (F := P.obj) h_in) (g (j'.val + 1) (m + 1)))) =
              abComp (abCast (F := P.obj) ha)
                (abComp (P.b a) (abComp (abCast (F := P.obj) h_in) (g (j'.val + 1) (m + 1)))) := by
            intro a ha h_in; subst ha; rw [abCast_rfl, abId_comp, abCast_rfl, abId_comp]
          have hcore : ∀ {s : Nat} (hs : m + 1 = s) (f0 : AbHom (M.obj 0) (N.obj s))
              (h_all : s + 2 * (j'.val + 1) = (2 * k + 1) + 1),
              abComp (P.b (2 * k + 1))
                (abComp (abCast (F := P.obj) h_all) (abComp (g (j'.val + 1) s) f0)) =
              abAdd
                (abComp (abCast (F := P.obj) hm2)
                  (abComp (g (j'.val + 1) m)
                    (abComp (N.b m) (abComp (abCast (F := N.obj) hs.symm) f0))))
                (abSub
                  (abComp (abCast (F := P.obj) (by omega : s + 2 * j'.val + 1 = 2 * k + 1))
                    (abComp (seriesCompMapHom g dN j'.val s) f0))
                  (abComp (abCast (F := P.obj) (by omega : s + 2 * j'.val + 1 = 2 * k + 1))
                    (abComp (seriesCompHomMap dP g j'.val s) f0))) := by
            intro s hs f0 h_all
            subst hs
            have hstep1 :
                abComp (P.b (2 * k + 1))
                  (abComp (abCast (F := P.obj) h_all) (g (j'.val + 1) (m + 1))) =
                abComp (abCast (F := P.obj) hm2)
                  (abComp (P.b (m + 2 * (j'.val + 1)))
                    (abComp (abCast (F := P.obj) (Nat.add_right_comm m 1 (2 * (j'.val + 1))))
                      (g (j'.val + 1) (m + 1)))) := by
              rw [← hP_cast hm2 (Nat.add_right_comm m 1 (2 * (j'.val + 1))),
                ← abComp_assoc (abCast (F := P.obj) (congrArg (· + 1) hm2)), abCast_nat_comp]
            rw [← abComp_assoc (abCast (F := P.obj) h_all), ← abComp_assoc (P.b (2 * k + 1)),
              hstep1, pert_b_comp_g hg j'.val m]
            unfold abSub
            rw [abComp_add, abComp_neg, abComp_add, abAdd_comp, abNeg_comp, abAdd_comp]
            rw [abComp_assoc, abComp_assoc, abComp_assoc, abComp_assoc,
              ← abComp_assoc (abCast (F := P.obj) hm2) (abCast (F := P.obj) _), abCast_nat_comp,
              abComp_assoc (abCast (F := P.obj) hm2) _ f0,
              abComp_assoc (abCast (F := P.obj) _) (seriesCompHomMap dP g j'.val (m + 1)) f0,
              ← abComp_assoc (abCast (F := P.obj) hm2) (abCast (F := P.obj) _), abCast_nat_comp,
              abAdd_assoc, abCast_rfl, abId_comp]
          have hf0_eq : ∀ {t : Nat} (ht : t = k - j'.val) (h_nb : 0 + 2 * t = m + 1),
              abComp (abCast (F := N.obj) hm1.symm) (f (k - j'.val) 0) =
              abComp (abCast (F := N.obj) h_nb) (f t 0) := by
            intro t ht h_nb; subst ht; rfl
          rw [← abComp_assoc (abCast (F := P.obj) (Nat.zero_add (2 * (k + 1)))), abCast_nat_comp,
            ← hf0_eq hsub2 _]
          exact hcore hm1 (f (k - j'.val) 0) _
        exact haux hsub _
      dsimp only [Fin.val_castSucc]
      rw [hbody, hlast]
      -- Abelian group rearrangement: `(A + (B - C)) + (D - E) = A + ((B + D) - (C + E))`
      have hrearr : ∀ {X Y : Ab} (A B C D E : AbHom X Y),
          abAdd (abAdd A (abSub B C)) (abSub D E) =
            abAdd A (abSub (abAdd B D) (abAdd C E)) := by
        intro X Y A B C D E
        unfold abSub; apply AbHom.ext; intro x
        change Y.add (Y.add (A.toFun x) (Y.add (B.toFun x) (Y.neg (C.toFun x))))
          (Y.add (D.toFun x) (Y.neg (E.toFun x))) =
          Y.add (A.toFun x) (Y.add (Y.add (B.toFun x) (D.toFun x)) (Y.neg (Y.add (C.toFun x) (E.toFun x))))
        have hneg_add : ∀ u v : Y.carrier, Y.neg (Y.add u v) = Y.add (Y.neg u) (Y.neg v) :=
          fun u v => (abNeg (abId Y)).map_add u v
        rw [hneg_add, Y.add_assoc (A.toFun x)]
        congr 1
        rw [Y.add_assoc (B.toFun x), ← Y.add_assoc (Y.neg (C.toFun x)),
          Y.add_comm (Y.neg (C.toFun x)) (D.toFun x), Y.add_assoc (D.toFun x), ← Y.add_assoc (B.toFun x)]
      exact hrearr _ _ _ _ _
    dsimp only [Fin.val_succ]
    rw [hj0, hrest, ← abAdd_assoc]
    congr 1
    rw [abFinSum_succ_first]
    rfl
  rw [hPb, seriesCompHomMap_assoc]
  -- Pure abelian group cancellation: `((A + (B - C)) + C) - D = (A + B) - D`
  have hcancel : ∀ {X Y : Ab} (A B C D : AbHom X Y),
      abSub (abAdd (abAdd A (abSub B C)) C) D = abSub (abAdd A B) D := by
    intro X Y A B C D
    unfold abSub; congr 1; apply AbHom.ext; intro x
    change Y.add (Y.add (A.toFun x) (Y.add (B.toFun x) (Y.neg (C.toFun x)))) (C.toFun x) =
      Y.add (A.toFun x) (B.toFun x)
    rw [Y.add_assoc (A.toFun x), Y.add_assoc (B.toFun x), Y.neg_add_cancel, Y.add_zero]
  exact hcancel _ _ _ _

private theorem isPertMorphism_comp {M N P : MixedComplex}
    {dM : SeriesHomotopy M M} {dN : SeriesHomotopy N N} {dP : SeriesHomotopy P P}
    {g : SeriesMap N P} {f : SeriesMap M N}
    (hg : IsPertMorphism dN dP g) (hf : IsPertMorphism dM dN f) :
    IsPertMorphism dM dP (seriesComp g f) := by
  rw [isPertMorphism_iff_defect]
  have hf_def := (isPertMorphism_iff_defect dM dN f).mp hf
  refine ⟨?_, ?_, ?_⟩
  · intro n
    have hcomp0 : ∀ m, seriesComp g f 0 m = abComp (g 0 m) (f 0 m) := by
      intro m; unfold seriesComp
      change abAdd (abZero _ _) (abComp (abCast (F := P.obj) _) (abComp (g 0 (m + 2 * 0)) (f 0 m))) = _
      rw [abZero_add, abCast_rfl, abId_comp]; rfl
    rw [hcomp0 (n + 1), hcomp0 n, ← abComp_assoc, hg.1 n, abComp_assoc, hf.1 n, ← abComp_assoc]
  · intro k
    rw [pertDefectZero_comp hg k]
    have hz : ∀ j : Fin (k + 1),
        abComp (abCast (F := P.obj) (by omega : (2 * (k - j.val) + 1) + 2 * j.val = 2 * k + 1))
          (abComp (g j.val (2 * (k - j.val) + 1)) (pertDefectZero dM dN f (k - j.val))) =
        abZero (M.obj 0) (P.obj (2 * k + 1)) := by
      intro j; rw [hf_def.2.1 (k - j.val), abComp_zero, abComp_zero]
    rw [abFinSum_ext hz, abFinSum_zero]
  · intro k n
    rw [pertDefectSucc_comp hg hf.1 k n]
    have hz : ∀ j : Fin (k + 1),
        abComp (abCast (F := P.obj) (by omega : (n + 2 * (k - j.val + 1)) + 2 * j.val = n + 2 * (k + 1)))
          (abComp (g j.val (n + 2 * (k - j.val + 1))) (pertDefectSucc dM dN f (k - j.val) n)) =
        abZero (M.obj (n + 1)) (P.obj (n + 2 * (k + 1))) := by
      intro j; rw [hf_def.2.2 (k - j.val) n, abComp_zero, abComp_zero]
    rw [abFinSum_ext hz, abFinSum_zero]

private theorem isPertMorphism_inv {N : MixedComplex}
    {d1 d2 : SeriesHomotopy N N} {Phi : SeriesMap N N}
    (h0 : ∀ n, Phi 0 n = abId (N.obj n))
    (hPhi : IsPertMorphism d1 d2 Phi) :
    IsPertMorphism d2 d1 (seriesInv Phi) := by
  rw [isPertMorphism_iff_defect]
  have hinv_b : ∀ n, abComp (N.b n) (seriesInv Phi 0 (n + 1)) = abComp (seriesInv Phi 0 n) (N.b n) := by
    intro n; rw [seriesInv, seriesInv, abComp_id, abId_comp]
  have hcomp_id : seriesComp Phi (seriesInv Phi) = seriesId N := seriesInv_comp_left Phi h0
  refine ⟨hinv_b, ?_, ?_⟩
  · -- Strong induction on `k` for `pertDefectZero d2 d1 (seriesInv Phi) k = 0`
    have hstrong : ∀ m : Nat, ∀ k : Nat, k < m → pertDefectZero d2 d1 (seriesInv Phi) k = abZero _ _ := by
      intro m
      induction m with
      | zero => intro k hk; omega
      | succ m ih =>
        intro k hk
        have hdef := pertDefectZero_comp (dM := d2) (f := seriesInv Phi) hPhi k
        rw [hcomp_id, pertDefectZero_id] at hdef
        rw [abFinSum_succ_first] at hdef
        have hrest :
            abFinSum k (fun j : Fin k =>
              abComp (abCast (F := N.obj) (by omega : (2 * (k - (j.val + 1)) + 1) + 2 * (j.val + 1) = 2 * k + 1))
                (abComp (Phi (j.val + 1) (2 * (k - (j.val + 1)) + 1))
                  (pertDefectZero d2 d1 (seriesInv Phi) (k - (j.val + 1))))) =
            abZero _ _ := by
          have hz : ∀ j : Fin k,
              abComp (abCast (F := N.obj) (by omega : (2 * (k - (j.val + 1)) + 1) + 2 * (j.val + 1) = 2 * k + 1))
                (abComp (Phi (j.val + 1) (2 * (k - (j.val + 1)) + 1))
                  (pertDefectZero d2 d1 (seriesInv Phi) (k - (j.val + 1)))) = abZero _ _ := by
            intro j
            rw [ih (k - (j.val + 1)) (by omega), abComp_zero, abComp_zero]
          rw [abFinSum_ext hz, abFinSum_zero]
        dsimp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ] at hdef
        rw [hrest, abAdd_zero, h0, abId_comp, abCast_rfl, abId_comp] at hdef
        exact hdef.symm
    exact fun k => hstrong (k + 1) k (Nat.lt_succ_self k)
  · -- Strong induction on `k` for `pertDefectSucc d2 d1 (seriesInv Phi) k n = 0`
    have hstrong : ∀ m : Nat, ∀ k n : Nat, k < m → pertDefectSucc d2 d1 (seriesInv Phi) k n = abZero _ _ := by
      intro m
      induction m with
      | zero => intro k _ hk; omega
      | succ m ih =>
        intro k n hk
        have hdef := pertDefectSucc_comp (dM := d2) (f := seriesInv Phi) hPhi hinv_b k n
        rw [hcomp_id, pertDefectSucc_id] at hdef
        rw [abFinSum_succ_first] at hdef
        have hrest :
            abFinSum k (fun j : Fin k =>
              abComp (abCast (F := N.obj) (by omega : (n + 2 * (k - (j.val + 1) + 1)) + 2 * (j.val + 1) = n + 2 * (k + 1)))
                (abComp (Phi (j.val + 1) (n + 2 * (k - (j.val + 1) + 1)))
                  (pertDefectSucc d2 d1 (seriesInv Phi) (k - (j.val + 1)) n))) =
            abZero _ _ := by
          have hz : ∀ j : Fin k,
              abComp (abCast (F := N.obj) (by omega : (n + 2 * (k - (j.val + 1) + 1)) + 2 * (j.val + 1) = n + 2 * (k + 1)))
                (abComp (Phi (j.val + 1) (n + 2 * (k - (j.val + 1) + 1)))
                  (pertDefectSucc d2 d1 (seriesInv Phi) (k - (j.val + 1)) n)) = abZero _ _ := by
            intro j
            rw [ih (k - (j.val + 1)) n (by omega), abComp_zero, abComp_zero]
          rw [abFinSum_ext hz, abFinSum_zero]
        dsimp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ] at hdef
        rw [hrest, abAdd_zero, h0, abId_comp, abCast_rfl, abId_comp] at hdef
        exact hdef.symm
    exact fun k n => hstrong (k + 1) k n (Nat.lt_succ_self k)

/-! ### Section 4d: Basic Perturbation Lemma (BPL) & Pillar 3 -/

private def bplHomotopy {M N : MixedComplex} (sdr : ChainSDR M N) : SeriesHomotopy M M :=
  fun k n => abSign k (abComp (sdr.h (n + 2 * k)) (bplBhIter sdr k n))

private def bplHbIter {M N : MixedComplex} (sdr : ChainSDR M N) :
    (k n : Nat) → AbHom (M.obj n) (M.obj (n + 2 * k))
  | 0, n => abId (M.obj n)
  | k + 1, n => abComp (sdr.h (n + 2 * k + 1)) (abComp (M.B (n + 2 * k)) (bplHbIter sdr k n))

private def bplInclude {M N : MixedComplex} (sdr : ChainSDR M N) : SeriesMap N M :=
  fun k n => abSign k (abComp (bplHbIter sdr k n) (sdr.i n))

private def bplPerturbDiff {M N : MixedComplex} (sdr : ChainSDR M N) : SeriesHomotopy N N :=
  fun k n => abSign k
    (abComp (sdr.p (n + 2 * k + 1))
      (abComp (M.B (n + 2 * k)) (abComp (bplHbIter sdr k n) (sdr.i n))))

private theorem bplBhIter_B_eq_B_bplHbIter {M N : MixedComplex} (sdr : ChainSDR M N) :
    ∀ k n : Nat,
      abComp (bplBhIter sdr k (n + 1)) (M.B n) =
        abComp (abCast (F := M.obj) (Nat.add_right_comm n 1 (2 * k)).symm)
          (abComp (M.B (n + 2 * k)) (bplHbIter sdr k n))
  | 0, n => by
      dsimp only [bplBhIter, bplHbIter]
      rw [abId_comp, abComp_id, abCast_rfl, abId_comp]; rfl
  | k + 1, n => by
      dsimp only [bplBhIter, bplHbIter]
      rw [abComp_assoc, abComp_assoc, bplBhIter_B_eq_B_bplHbIter sdr k n]
      have hc : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂)
          (h1 : m₂ + 2 = (n + 2 * k + 1) + 1 + 1)
          (h2 : m₁ + 2 = (n + 2 * k + 1) + 1 + 1),
          abComp (abCast (F := M.obj) h1)
            (abComp (M.B (m₂ + 1)) (abComp (sdr.h m₂) (abCast (F := M.obj) hm))) =
          abComp (abCast (F := M.obj) h2)
            (abComp (M.B (m₁ + 1)) (sdr.h m₁)) := by
        intro m₁ m₂ hm h1 h2; subst hm; rw [abCast_rfl, abComp_id]
      have h1 : abComp (M.B (n + 1 + 2 * k + 1))
          (abComp (sdr.h (n + 1 + 2 * k))
            (abCast (F := M.obj) (Nat.add_right_comm n 1 (2 * k)).symm)) =
          abComp (abCast (F := M.obj) (Nat.add_right_comm n 1 (2 * (k + 1))).symm)
            (abComp (M.B (n + 2 * k + 2)) (sdr.h (n + 2 * k + 1))) := by
        have hstep := hc (Nat.add_right_comm n 1 (2 * k)).symm
          (by omega : (n + 1 + 2 * k) + 2 = (n + 2 * k + 1) + 1 + 1)
          (by omega : (n + 2 * k + 1) + 2 = (n + 2 * k + 1) + 1 + 1)
        have hinv := congrArg (abComp (abCast (F := M.obj) (by omega : (n + 2 * k + 1) + 1 + 1 = (n + 1) + 2 * (k + 1)))) hstep
        rw [← abComp_assoc (abCast (F := M.obj) _) (abCast (F := M.obj) _), abCast_nat_comp,
          ← abComp_assoc (abCast (F := M.obj) _) (abCast (F := M.obj) _), abCast_nat_comp,
          abCast_rfl, abId_comp] at hinv
        exact hinv
      rw [← abComp_assoc (sdr.h _), ← abComp_assoc (M.B _), h1, abComp_assoc, abComp_assoc]; rfl

private theorem bpl_h_bplBhIter_B {M N : MixedComplex} (sdr : ChainSDR M N) (k n : Nat) :
    abComp (sdr.h (n + 1 + 2 * k)) (abComp (bplBhIter sdr k (n + 1)) (M.B n)) =
      abComp (abCast (F := M.obj) (by omega : n + 2 * (k + 1) = (n + 1) + 2 * k + 1))
        (bplHbIter sdr (k + 1) n) := by
  rw [bplBhIter_B_eq_B_bplHbIter sdr k n]
  dsimp only [bplHbIter]
  have hc : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (h2 : m₁ + 1 = m₂ + 1),
      abComp (sdr.h m₂) (abCast (F := M.obj) hm) =
        abComp (abCast (F := M.obj) h2) (sdr.h m₁) := by
    intro m₁ m₂ hm h2; subst hm; rw [abCast_rfl, abComp_id, abCast_rfl, abId_comp]
  rw [← abComp_assoc (sdr.h _), hc (Nat.add_right_comm n 1 (2 * k)).symm (by omega), abComp_assoc]

private theorem ab_bB_neg {M : MixedComplex} (n : Nat) :
    abComp (M.b (n + 1)) (M.B (n + 1)) = abNeg (abComp (M.B n) (M.b n)) := by
  apply AbHom.ext; intro x
  have h := congrArg (fun f => f.toFun x) (M.bB_add_Bb n)
  change (M.obj (n + 1)).add ((abComp (M.b (n + 1)) (M.B (n + 1))).toFun x)
    ((abComp (M.B n) (M.b n)).toFun x) = (M.obj (n + 1)).zero at h
  have h2 := congrArg (fun u => (M.obj (n + 1)).add u ((M.obj (n + 1)).neg ((abComp (M.B n) (M.b n)).toFun x))) h
  rw [(M.obj (n + 1)).add_assoc, (M.obj (n + 1)).add_comm ((abComp (M.B n) (M.b n)).toFun x),
    (M.obj (n + 1)).neg_add_cancel, (M.obj (n + 1)).add_zero, (M.obj (n + 1)).zero_add] at h2
  exact h2

private theorem sdr_bh_succ {M N : MixedComplex} (sdr : ChainSDR M N) (r : Nat) :
    abComp (M.b (r + 1)) (sdr.h (r + 1)) =
      abSub (abSub (abId (M.obj (r + 1))) (abComp (sdr.i (r + 1)) (sdr.p (r + 1))))
        (abComp (sdr.h r) (M.b r)) :=
  (abEq_sub_iff_add _ _ _).mpr (sdr.homotopy_succ r).symm

-- Core BPL commutator at `n = 0`: `M.b (2k+1) ∘ (B h)^{k+1}`
private theorem bplBhIter_b_zero {M N : MixedComplex} (sdr : ChainSDR M N) :
    ∀ k : Nat,
      abComp (M.b (2 * k + 1))
        (abComp (abCast (F := M.obj) (Nat.zero_add (2 * (k + 1)))) (bplBhIter sdr (k + 1) 0)) =
      abSub
        (abFinSum (k + 1) (fun j =>
          abComp (abCast (F := M.obj) (by omega : (0 + 2 * j.val + 1) + 2 * (k - j.val) = 2 * k + 1))
            (abComp (bplBhIter sdr (k - j.val) (0 + 2 * j.val + 1))
              (abComp (M.B (0 + 2 * j.val))
                (abComp (sdr.i (0 + 2 * j.val))
                  (abComp (sdr.p (0 + 2 * j.val)) (bplBhIter sdr j.val 0)))))))
        (abComp (abCast (F := M.obj) (Nat.add_comm 1 (2 * k)))
          (abComp (bplBhIter sdr k 1) (M.B 0)))
  | 0 => by
      dsimp only [bplBhIter]
      rw [abComp_id, abCast_rfl, abId_comp, abCast_rfl, abId_comp,
        ← abComp_assoc (M.b 1), ab_bB_neg 0, abNeg_comp, abComp_assoc]
      change abNeg (abComp (M.B 0) (abComp (M.b 0) (sdr.h 0))) = _
      rw [← sdr.homotopy_zero]
      unfold abSub
      rw [abComp_add, abComp_neg, abComp_id, abNeg_add, abNeg_neg, abAdd_comm]
      change _ = abAdd (abAdd (abZero _ _) _) _
      rw [abZero_add]; dsimp only [Nat.sub_zero, bplBhIter]
      rw [abCast_rfl, abId_comp, abId_comp, abComp_id, abId_comp]
  | k + 1 => by
      have ih := bplBhIter_b_zero sdr k
      have hcast : abComp (abCast (F := M.obj) (Nat.zero_add (2 * (k + 2)))) (bplBhIter sdr (k + 2) 0) =
          abComp (M.B (2 * k + 3))
            (abComp (sdr.h (2 * k + 2))
              (abComp (abCast (F := M.obj) (Nat.zero_add (2 * (k + 1)))) (bplBhIter sdr (k + 1) 0))) := by
        dsimp only [bplBhIter]
        have hstep : ∀ {m : Nat} (hm : m = 2 * k + 2),
            abComp (abCast (F := M.obj) (by omega : m + 2 = 2 * k + 4))
              (abComp (M.B (m + 1)) (sdr.h m)) =
            abComp (M.B (2 * k + 3)) (abComp (sdr.h (2 * k + 2)) (abCast (F := M.obj) hm)) := by
          intro m hm; subst hm; rw [abCast_rfl, abId_comp, abCast_rfl, abComp_id]
        rw [← abComp_assoc (M.B _), ← abComp_assoc (abCast (F := M.obj) _), hstep (Nat.zero_add (2 * (k + 1))),
          abComp_assoc, abComp_assoc]
      rw [hcast, ← abComp_assoc (M.b _)]
      change abComp (abComp (M.b (2 * k + 3)) (M.B (2 * k + 3))) _ = _
      rw [ab_bB_neg (2 * k + 2), abNeg_comp,
        abComp_assoc, ← abComp_assoc (M.b (2 * k + 2)), sdr_bh_succ sdr (2 * k + 1)]
      -- Expand `-(M.B (2k+2) ∘ ((id - i p) - h b) ∘ bplBhIter (k+1) 0)`
      have hB_kill :
          abComp (M.B (2 * k + 2))
            (abComp (abCast (F := M.obj) (Nat.zero_add (2 * (k + 1)))) (bplBhIter sdr (k + 1) 0)) =
          abZero (M.obj 0) (M.obj (2 * k + 3)) := by
        dsimp only [bplBhIter]
        have hstep : ∀ {m : Nat} (hm : m = 2 * k + 1),
            abComp (M.B (2 * k + 2))
              (abComp (abCast (F := M.obj) (by omega : m + 1 = 2 * k + 2)) (M.B m)) =
            abComp (M.B (2 * k + 2)) (abComp (M.B (2 * k + 1)) (abCast (F := M.obj) hm)) := by
          intro m hm; subst hm; rw [abCast_rfl, abId_comp, abCast_rfl, abComp_id]
        rw [← abComp_assoc (abCast (F := M.obj) _), ← abComp_assoc (M.B _),
          hstep (by omega : 0 + 2 * k + 1 = 2 * k + 1),
          ← abComp_assoc (M.B _), M.B_sq (2 * k + 1), abZero_comp, abZero_comp]
      unfold abSub
      rw [abAdd_comp, abAdd_comp, abId_comp, abNeg_comp, abNeg_comp,
        abComp_add, abComp_add, abComp_neg, abComp_neg,
        hB_kill, abZero_add, abNeg_add, abNeg_neg, abNeg_neg]
      -- Now we have `(B ∘ i ∘ p ∘ bplBhIter (k+1) 0) + (B ∘ h ∘ (b ∘ bplBhIter (k+1) 0))`
      rw [abComp_assoc (sdr.h (2 * k + 1)), ih]
      unfold abSub
      rw [abComp_add, abComp_neg, abComp_add, abComp_neg, abComp_finSum, abComp_finSum]
      -- Match with `abFinSum (k + 2)` by splitting off `j = k + 1`
      rw [abAdd_comm (abComp (M.B (2 * k + 2)) _), abAdd_assoc]
      -- Wait: RHS has `(∑_{j=0}^{k+1} ...) + (-(bplBhIter (k+1) 1 ∘ B 0))`
      -- LHS has `(∑_{j=0}^k ...) + (-(B h ∘ bplBhIter k 1 ∘ B 0)) + (B i p ∘ bplBhIter (k+1) 0)`
      rw [abAdd_comm (abNeg _), ← abAdd_assoc]
      congr 1
      · change _ = abAdd (abFinSum (k + 1) _) _
        congr 1
        · apply abFinSum_ext; intro j
          dsimp only [Fin.val_castSucc]
          have hsub : k + 1 - j.val = (k - j.val) + 1 := Nat.succ_sub (Nat.le_of_lt_succ j.isLt)
          have haux : ∀ {r : Nat} (hr : r = k - j.val + 1)
              (hc1 : (0 + 2 * j.val + 1) + 2 * (k - j.val) = 2 * k + 1)
              (hc2 : (0 + 2 * j.val + 1) + 2 * r = 2 * (k + 1) + 1),
              abComp (M.B (2 * k + 2))
                (abComp (sdr.h (2 * k + 1))
                  (abComp (abCast (F := M.obj) hc1) (bplBhIter sdr (k - j.val) (0 + 2 * j.val + 1)))) =
              abComp (abCast (F := M.obj) hc2) (bplBhIter sdr r (0 + 2 * j.val + 1)) := by
            intro r hr hc1 hc2; subst hr
            dsimp only [bplBhIter]
            have hstep : ∀ {m : Nat} (hm : m = 2 * k + 1),
                abComp (M.B (2 * k + 2)) (abComp (sdr.h (2 * k + 1)) (abCast (F := M.obj) hm)) =
                abComp (abCast (F := M.obj) (by omega : m + 2 = 2 * (k + 1) + 1))
                  (abComp (M.B (m + 1)) (sdr.h m)) := by
              intro m hm; subst hm; rw [abCast_rfl, abComp_id, abCast_rfl, abId_comp]
            rw [← abComp_assoc (sdr.h _), ← abComp_assoc (M.B _), hstep hc1, abComp_assoc, abComp_assoc]
          rw [← abComp_assoc (abCast (F := M.obj) _), ← abComp_assoc (sdr.h _), ← abComp_assoc (M.B _),
            haux hsub _ _, abComp_assoc]
        · dsimp only
          have hsub : k + 1 - (k + 1) = 0 := Nat.sub_self (k + 1)
          have haux : ∀ {r : Nat} (hr : r = 0)
              (hc : (0 + 2 * (k + 1) + 1) + 2 * r = 2 * (k + 1) + 1),
              abComp (M.B (2 * k + 2))
                (abComp (sdr.i (2 * k + 2))
                  (abComp (sdr.p (2 * k + 2))
                    (abComp (abCast (F := M.obj) (Nat.zero_add (2 * (k + 1)))) (bplBhIter sdr (k + 1) 0)))) =
              abComp (abCast (F := M.obj) hc)
                (abComp (bplBhIter sdr r (0 + 2 * (k + 1) + 1))
                  (abComp (M.B (0 + 2 * (k + 1)))
                    (abComp (sdr.i (0 + 2 * (k + 1)))
                      (abComp (sdr.p (0 + 2 * (k + 1))) (bplBhIter sdr (k + 1) 0))))) := by
            intro r hr hc; subst hr
            dsimp only [bplBhIter]; rw [abId_comp]
            have hstep : ∀ {m : Nat} (hm : m = 2 * k + 2),
                abComp (M.B (2 * k + 2)) (abComp (sdr.i (2 * k + 2)) (abComp (sdr.p (2 * k + 2)) (abCast (F := M.obj) hm))) =
                abComp (abCast (F := M.obj) (by omega : m + 1 = 2 * (k + 1) + 1))
                  (abComp (M.B m) (abComp (sdr.i m) (sdr.p m))) := by
              intro m hm; subst hm; rw [abCast_rfl, abComp_id, abCast_rfl, abId_comp]
            rw [← abComp_assoc (sdr.p _), ← abComp_assoc (sdr.i _), ← abComp_assoc (M.B _),
              hstep (Nat.zero_add (2 * (k + 1))), abComp_assoc, abComp_assoc, abComp_assoc]
          exact haux hsub _
      · congr 1
        dsimp only [bplBhIter]
        have hstep : ∀ {m : Nat} (hm : m = 2 * k + 1),
            abComp (M.B (2 * k + 2)) (abComp (sdr.h (2 * k + 1)) (abCast (F := M.obj) hm)) =
            abComp (abCast (F := M.obj) (by omega : m + 2 = 2 * (k + 1) + 1))
              (abComp (M.B (m + 1)) (sdr.h m)) := by
          intro m hm; subst hm; rw [abCast_rfl, abComp_id, abCast_rfl, abId_comp]
        rw [← abComp_assoc (abCast (F := M.obj) _), ← abComp_assoc (sdr.h _), ← abComp_assoc (M.B _),
          ← abComp_assoc (sdr.h _), ← abComp_assoc (M.B _),
          hstep (Nat.add_comm 1 (2 * k)), abComp_assoc, abComp_assoc, abComp_assoc,
          abComp_assoc (M.B _), abComp_assoc (sdr.h _)]

-- Core BPL commutator at `n + 1`: `M.b (n + 2*(k+1)) ∘ (B h)^{k+1}`
private theorem bplBhIter_b_succ {M N : MixedComplex} (sdr : ChainSDR M N) :
    ∀ k n : Nat,
      abComp (M.b (n + 2 * (k + 1)))
        (abComp (abCast (F := M.obj) (Nat.add_right_comm n 1 (2 * (k + 1)))) (bplBhIter sdr (k + 1) (n + 1))) =
      abAdd
        (abComp (bplBhIter sdr (k + 1) n) (M.b n))
        (abSub
          (abFinSum (k + 1) (fun j =>
            abComp (abCast (F := M.obj) (by omega : ((n + 1) + 2 * j.val + 1) + 2 * (k - j.val) = n + 2 * (k + 1)))
              (abComp (bplBhIter sdr (k - j.val) ((n + 1) + 2 * j.val + 1))
                (abComp (M.B ((n + 1) + 2 * j.val))
                  (abComp (sdr.i ((n + 1) + 2 * j.val))
                    (abComp (sdr.p ((n + 1) + 2 * j.val)) (bplBhIter sdr j.val (n + 1))))))))
          (abComp (abCast (F := M.obj) (Nat.add_right_comm n 2 (2 * k)))
            (abComp (bplBhIter sdr k (n + 2)) (M.B (n + 1)))))
  | 0, n => by
      dsimp only [bplBhIter]
      rw [abComp_id, abComp_id, abCast_rfl, abId_comp, abCast_rfl, abId_comp,
        ← abComp_assoc (M.b (n + 2)), ab_bB_neg (n + 1), abNeg_comp, abComp_assoc, sdr_bh_succ sdr n]
      unfold abSub
      rw [abComp_add, abComp_neg, abComp_add, abComp_neg, abComp_id,
        abNeg_add, abNeg_neg, abNeg_add, abNeg_neg, abAdd_comm _ (abComp (M.B (n + 1)) (abComp (sdr.h n) (M.b n)))]
      congr 1
      rw [abAdd_comm (abNeg (M.B (n + 1)))]
      congr 1
      change _ = abAdd (abZero _ _) _
      rw [abZero_add]; dsimp only [Nat.sub_zero, bplBhIter]
      rw [abCast_rfl, abId_comp, abId_comp, abComp_id]
  | k + 1, n => by
      have ih := bplBhIter_b_succ sdr k n
      have hcast :
          abComp (abCast (F := M.obj) (Nat.add_right_comm n 1 (2 * (k + 2)))) (bplBhIter sdr (k + 2) (n + 1)) =
          abComp (M.B (n + 2 * (k + 1) + 2))
            (abComp (sdr.h (n + 2 * (k + 1) + 1))
              (abComp (abCast (F := M.obj) (Nat.add_right_comm n 1 (2 * (k + 1)))) (bplBhIter sdr (k + 1) (n + 1)))) := by
        dsimp only [bplBhIter]
        have hstep : ∀ {m : Nat} (hm : m = n + 2 * (k + 1) + 1),
            abComp (abCast (F := M.obj) (by omega : m + 2 = n + 2 * (k + 2) + 1))
              (abComp (M.B (m + 1)) (sdr.h m)) =
            abComp (M.B (n + 2 * (k + 1) + 2))
              (abComp (sdr.h (n + 2 * (k + 1) + 1)) (abCast (F := M.obj) hm)) := by
          intro m hm; subst hm; rw [abCast_rfl, abId_comp, abCast_rfl, abComp_id]
        rw [← abComp_assoc (M.B _), ← abComp_assoc (abCast (F := M.obj) _),
          hstep (Nat.add_right_comm n 1 (2 * (k + 1))), abComp_assoc, abComp_assoc]
      rw [hcast, ← abComp_assoc (M.b _)]
      change abComp (abComp (M.b (n + 2 * (k + 1) + 2)) (M.B (n + 2 * (k + 1) + 2))) _ = _
      rw [ab_bB_neg (n + 2 * (k + 1) + 1), abNeg_comp,
        abComp_assoc, ← abComp_assoc (M.b (n + 2 * (k + 1) + 1)), sdr_bh_succ sdr (n + 2 * (k + 1))]
      have hB_kill :
          abComp (M.B (n + 2 * (k + 1) + 1))
            (abComp (abCast (F := M.obj) (Nat.add_right_comm n 1 (2 * (k + 1)))) (bplBhIter sdr (k + 1) (n + 1))) =
          abZero (M.obj (n + 1)) (M.obj (n + 2 * (k + 2))) := by
        dsimp only [bplBhIter]
        have hstep : ∀ {m : Nat} (hm : m = n + 2 * (k + 1)),
            abComp (M.B (n + 2 * (k + 1) + 1))
              (abComp (abCast (F := M.obj) (by omega : m + 1 = n + 2 * (k + 1) + 1)) (M.B m)) =
            abComp (M.B (n + 2 * (k + 1) + 1))
              (abComp (M.B (n + 2 * (k + 1))) (abCast (F := M.obj) hm)) := by
          intro m hm; subst hm; rw [abCast_rfl, abId_comp, abCast_rfl, abComp_id]
        rw [← abComp_assoc (abCast (F := M.obj) _), ← abComp_assoc (M.B _),
          hstep (by omega : (n + 1) + 2 * k + 1 = n + 2 * (k + 1)),
          ← abComp_assoc (M.B _), M.B_sq (n + 2 * (k + 1)), abZero_comp, abZero_comp]; rfl
      unfold abSub
      rw [abAdd_comp, abAdd_comp, abId_comp, abNeg_comp, abNeg_comp,
        abComp_add, abComp_add, abComp_neg, abComp_neg, hB_kill]
      change abNeg (abAdd (abAdd (abZero _ _) _) _) = _
      rw [abZero_add, abNeg_add, abNeg_neg, abNeg_neg]
      rw [abComp_assoc (sdr.h (n + 2 * (k + 1))), ih]
      unfold abSub
      rw [abComp_add, abComp_add, abComp_add, abComp_neg, abComp_add, abComp_neg, abComp_finSum, abComp_finSum]
      -- Rearrange `C + (A + (S + (-E))) = A + ((S + C) + (-E))`
      have hrearr : ∀ {X Y : Ab} (A C S E : AbHom X Y),
          abAdd C (abAdd A (abAdd S (abNeg E))) = abAdd A (abAdd (abAdd S C) (abNeg E)) := by
        intro X Y A C S E
        rw [abAdd_comm C, abAdd_assoc A, abAdd_comm (abAdd S (abNeg E)) C, ← abAdd_assoc C,
          abAdd_comm C S]
      rw [hrearr]
      congr 1
      congr 1
      · change _ = abAdd (abFinSum (k + 1) _) _
        congr 1
        · apply abFinSum_ext; intro j
          dsimp only [Fin.val_castSucc]
          have hsub : k + 1 - j.val = (k - j.val) + 1 := Nat.succ_sub (Nat.le_of_lt_succ j.isLt)
          have haux : ∀ {r : Nat} (hr : r = k - j.val + 1)
              (hc1 : ((n + 1) + 2 * j.val + 1) + 2 * (k - j.val) = n + 2 * (k + 1))
              (hc2 : ((n + 1) + 2 * j.val + 1) + 2 * r = n + 2 * (k + 2)),
              abComp (M.B (n + 2 * (k + 1) + 1))
                (abComp (sdr.h (n + 2 * (k + 1)))
                  (abComp (abCast (F := M.obj) hc1) (bplBhIter sdr (k - j.val) ((n + 1) + 2 * j.val + 1)))) =
              abComp (abCast (F := M.obj) hc2) (bplBhIter sdr r ((n + 1) + 2 * j.val + 1)) := by
            intro r hr hc1 hc2; subst hr
            dsimp only [bplBhIter]
            have hstep : ∀ {m : Nat} (hm : m = n + 2 * (k + 1)),
                abComp (M.B (n + 2 * (k + 1) + 1)) (abComp (sdr.h (n + 2 * (k + 1))) (abCast (F := M.obj) hm)) =
                abComp (abCast (F := M.obj) (by omega : m + 2 = n + 2 * (k + 2)))
                  (abComp (M.B (m + 1)) (sdr.h m)) := by
              intro m hm; subst hm; rw [abCast_rfl, abComp_id, abCast_rfl, abId_comp]
            rw [← abComp_assoc (sdr.h _), ← abComp_assoc (M.B _), hstep hc1, abComp_assoc, abComp_assoc]
          rw [← abComp_assoc (abCast (F := M.obj) _), ← abComp_assoc (sdr.h _), ← abComp_assoc (M.B _),
            haux hsub _ _, abComp_assoc]
        · dsimp only
          have hsub : k + 1 - (k + 1) = 0 := Nat.sub_self (k + 1)
          have haux : ∀ {r : Nat} (hr : r = 0)
              (hc : ((n + 1) + 2 * (k + 1) + 1) + 2 * r = n + 2 * (k + 2)),
              abComp (M.B (n + 2 * (k + 1) + 1))
                (abComp (sdr.i (n + 2 * (k + 1) + 1))
                  (abComp (sdr.p (n + 2 * (k + 1) + 1))
                    (abComp (abCast (F := M.obj) (Nat.add_right_comm n 1 (2 * (k + 1)))) (bplBhIter sdr (k + 1) (n + 1))))) =
              abComp (abCast (F := M.obj) hc)
                (abComp (bplBhIter sdr r ((n + 1) + 2 * (k + 1) + 1))
                  (abComp (M.B ((n + 1) + 2 * (k + 1)))
                    (abComp (sdr.i ((n + 1) + 2 * (k + 1)))
                      (abComp (sdr.p ((n + 1) + 2 * (k + 1))) (bplBhIter sdr (k + 1) (n + 1)))))) := by
            intro r hr hc; subst hr
            dsimp only [bplBhIter]; rw [abId_comp]
            have hstep : ∀ {m : Nat} (hm : m = n + 2 * (k + 1) + 1),
                abComp (M.B (n + 2 * (k + 1) + 1))
                  (abComp (sdr.i (n + 2 * (k + 1) + 1))
                    (abComp (sdr.p (n + 2 * (k + 1) + 1)) (abCast (F := M.obj) hm))) =
                abComp (abCast (F := M.obj) (by omega : m + 1 = n + 2 * (k + 2)))
                  (abComp (M.B m) (abComp (sdr.i m) (sdr.p m))) := by
              intro m hm; subst hm; rw [abCast_rfl, abComp_id, abCast_rfl, abId_comp]
            rw [← abComp_assoc (sdr.p _), ← abComp_assoc (sdr.i _), ← abComp_assoc (M.B _),
              hstep (Nat.add_right_comm n 1 (2 * (k + 1))), abComp_assoc, abComp_assoc, abComp_assoc]
          exact haux hsub _
      · congr 1
        dsimp only [bplBhIter]
        have hstep : ∀ {m : Nat} (hm : m = n + 2 * (k + 1)),
            abComp (M.B (n + 2 * (k + 1) + 1)) (abComp (sdr.h (n + 2 * (k + 1))) (abCast (F := M.obj) hm)) =
            abComp (abCast (F := M.obj) (by omega : m + 2 = n + 2 * (k + 2)))
              (abComp (M.B (m + 1)) (sdr.h m)) := by
          intro m hm; subst hm; rw [abCast_rfl, abComp_id, abCast_rfl, abId_comp]
        rw [← abComp_assoc (abCast (F := M.obj) _), ← abComp_assoc (sdr.h _), ← abComp_assoc (M.B _),
          ← abComp_assoc (sdr.h _), ← abComp_assoc (M.B _),
          hstep (Nat.add_right_comm n 2 (2 * k)), abComp_assoc, abComp_assoc, abComp_assoc,
          abComp_assoc (M.B _), abComp_assoc (sdr.h _)]

private theorem abSign_finSum {A B : Ab} (k m : Nat) (g : Fin m → AbHom A B) :
    abSign k (abFinSum m g) = abFinSum m (fun i => abSign k (g i)) := by
  induction m with
  | zero => dsimp only [abFinSum]; exact abSign_zero_hom k
  | succ m ih => dsimp only [abFinSum]; rw [abSign_add_hom, ih]

private theorem abNeg_finSum {A B : Ab} (m : Nat) (g : Fin m → AbHom A B) :
    abNeg (abFinSum m g) = abFinSum m (fun i => abNeg (g i)) := by
  induction m with
  | zero => dsimp only [abFinSum]; exact abNeg_zero
  | succ m ih => dsimp only [abFinSum]; rw [abNeg_add, ih]

-- Helper: `abSign (k + 1)` on sum of products matches `- (bplPerturbDiff ∘ bplRetract)`
private theorem bpl_p_sum_eq_perturb {M N : MixedComplex} (sdr : ChainSDR M N) (k m : Nat) :
    abSign (k + 1)
      (abFinSum (k + 1) (fun j =>
        abComp (abCast (F := N.obj) (by omega : (m + 2 * j.val + 1) + 2 * (k - j.val) = m + 2 * k + 1))
          (abComp (sdr.p ((m + 2 * j.val + 1) + 2 * (k - j.val)))
            (abComp (bplBhIter sdr (k - j.val) (m + 2 * j.val + 1))
              (abComp (M.B (m + 2 * j.val))
                (abComp (sdr.i (m + 2 * j.val))
                  (abComp (sdr.p (m + 2 * j.val)) (bplBhIter sdr j.val m)))))))) =
    abNeg (seriesCompHomMap (bplPerturbDiff sdr) (bplRetract sdr) k m) := by
  unfold seriesCompHomMap bplPerturbDiff bplRetract
  -- Reverse index in `seriesCompHomMap`: `j_new = k - j`
  have hrevs : ∀ {A B : Ab} (len : Nat) (g : Fin len → AbHom A B),
      abFinSum len g = abFinSum len (fun i => g ⟨len - 1 - i.val, by omega⟩) := by
    intro A B len
    induction len with
    | zero => intro _; rfl
    | succ len ih =>
      intro g
      rw [abFinSum_succ_first (g := fun i : Fin (len + 1) => g ⟨len + 1 - 1 - i.val, by omega⟩)]
      change abAdd (abFinSum len (fun i => g i.castSucc)) (g ⟨len, Nat.lt_succ_self len⟩) =
        abAdd (g ⟨len + 1 - 1 - 0, by omega⟩) (abFinSum len (fun i => g ⟨len + 1 - 1 - (i.val + 1), by omega⟩))
      rw [abAdd_comm]
      congr 1
      rw [ih (fun i => g i.castSucc)]
      apply abFinSum_ext; intro i; congr 1; apply Fin.ext; dsimp; omega
  rw [hrevs (k + 1), abSign_finSum, abNeg_finSum]
  apply abFinSum_ext; intro j
  dsimp only
  have hsub1 : k + 1 - 1 - j.val = k - j.val := by omega
  have hsub2 : k - (k + 1 - 1 - j.val) = j.val := by omega
  have haux : ∀ {a b : Nat} (ha : a = k - j.val) (hb : b = j.val)
      (hc1 : (m + 2 * a + 1) + 2 * b = m + 2 * k + 1)
      (hc2 : (m + 2 * (k - j.val)) + 2 * j.val + 1 = m + 2 * k + 1),
      abSign (k + 1)
        (abComp (abCast (F := N.obj) hc1)
          (abComp (sdr.p ((m + 2 * a + 1) + 2 * b))
            (abComp (bplBhIter sdr b (m + 2 * a + 1))
              (abComp (M.B (m + 2 * a))
                (abComp (sdr.i (m + 2 * a))
                  (abComp (sdr.p (m + 2 * a)) (bplBhIter sdr a m))))))) =
      abNeg
        (abComp (abCast (F := N.obj) hc2)
          (abComp (abSign j.val (abComp (sdr.p ((m + 2 * (k - j.val)) + 2 * j.val + 1))
              (abComp (M.B ((m + 2 * (k - j.val)) + 2 * j.val)) (abComp (bplHbIter sdr j.val (m + 2 * (k - j.val))) (sdr.i (m + 2 * (k - j.val)))))))
            (abSign (k - j.val) (abComp (sdr.p (m + 2 * (k - j.val))) (bplBhIter sdr (k - j.val) m))))) := by
    intro a b ha hb hc1 hc2; subst ha; subst hb
    rw [abComp_sign, abSign_comp, abComp_sign, abComp_sign, ← abSign_add, ← abSign_succ]
    have hsign_eq : (k - j.val) + j.val + 1 = k + 1 := by omega
    rw [hsign_eq]
    congr 1
    rw [← abComp_assoc (bplBhIter sdr j.val _), bplBhIter_B_eq_B_bplHbIter sdr j.val (m + 2 * (k - j.val))]
    have hp_cast : ∀ {r₁ r₂ : Nat} (hr : r₁ = r₂) (h1 : r₂ = m + 2 * k + 1) (h2 : r₁ = m + 2 * k + 1),
        abComp (abCast (F := N.obj) h1) (abComp (sdr.p r₂) (abCast (F := M.obj) hr)) =
        abComp (abCast (F := N.obj) h2) (sdr.p r₁) := by
      intro r₁ r₂ hr h1 h2; subst hr; rw [abCast_rfl, abComp_id]
    rw [abComp_assoc (abCast (F := M.obj) _), ← abComp_assoc (sdr.p _), ← abComp_assoc (abCast hc1), hp_cast _ _ hc2,
      abComp_assoc, abComp_assoc, abComp_assoc, abComp_assoc, abComp_assoc]
  exact haux hsub1 hsub2 _ _

private theorem seriesCompMapHom_constPerturb {M N : MixedComplex}
    (f : SeriesMap M N) (k n : Nat) :
    seriesCompMapHom f (constPerturb M.B) k n =
      abComp (abCast (F := N.obj) (by omega : (n + 1) + 2 * k = n + 2 * k + 1))
        (abComp (f k (n + 1)) (M.B n)) := by
  unfold seriesCompMapHom
  rw [abFinSum_single (k + 1) _ ⟨k, Nat.lt_succ_self k⟩]
  · dsimp only
    have hsub : k - k = 0 := Nat.sub_self k
    have haux : ∀ {r : Nat} (hr : r = 0) (hc : (n + 2 * r + 1) + 2 * k = n + 2 * k + 1),
        abComp (abCast (F := N.obj) hc) (abComp (f k (n + 2 * r + 1)) (constPerturb M.B r n)) =
        abComp (abCast (F := N.obj) (by omega : (n + 1) + 2 * k = n + 2 * k + 1))
          (abComp (f k (n + 1)) (M.B n)) := by
      intro r hr hc; subst hr; dsimp only [constPerturb]
    exact haux hsub _
  · intro j hj
    dsimp only
    have hne : k - j.val ≠ 0 := by intro h; apply hj; apply Fin.ext; dsimp; omega
    have hzero : constPerturb M.B (k - j.val) n = abZero _ _ := by
      cases hkj : k - j.val with
      | zero => exact absurd hkj hne
      | succ _ => rfl
    rw [hzero, abComp_zero, abComp_zero]

private theorem bplRetract_isPertMorphism {M N : MixedComplex} (sdr : ChainSDR M N) :
    IsPertMorphism (constPerturb M.B) (bplPerturbDiff sdr) (bplRetract sdr) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n; dsimp only [bplRetract, bplBhIter]
    rw [abSign_zero, abSign_zero, abComp_id, abComp_id, sdr.p_b n]; rfl
  · intro k
    dsimp only [bplRetract]
    rw [abComp_sign, abComp_sign]
    have h1 :
        abComp (N.b (2 * k + 1))
          (abComp (abCast (F := N.obj) (Nat.zero_add (2 * (k + 1))))
            (abComp (sdr.p (0 + 2 * (k + 1))) (bplBhIter sdr (k + 1) 0))) =
        abComp (sdr.p (2 * k + 1))
          (abComp (M.b (2 * k + 1))
            (abComp (abCast (F := M.obj) (Nat.zero_add (2 * (k + 1)))) (bplBhIter sdr (k + 1) 0))) := by
      have hstep : ∀ {m : Nat} (hm : m = 2 * k + 2),
          abComp (N.b (2 * k + 1)) (abComp (abCast (F := N.obj) hm) (sdr.p m)) =
          abComp (sdr.p (2 * k + 1)) (abComp (M.b (2 * k + 1)) (abCast (F := M.obj) hm)) := by
        intro m hm; subst hm; rw [abCast_rfl, abId_comp, abCast_rfl, abComp_id, sdr.p_b (2 * k + 1)]
      rw [← abComp_assoc (abCast (F := N.obj) _), ← abComp_assoc (N.b _),
        hstep (Nat.zero_add (2 * (k + 1))), abComp_assoc, abComp_assoc]
    rw [h1, bplBhIter_b_zero sdr k]
    unfold abSub
    rw [abComp_add, abComp_neg, abSign_add_hom, abSign_neg, abComp_finSum]
    have hsum_p :
        abSign (k + 1)
          (abFinSum (k + 1) (fun j =>
            abComp (sdr.p (2 * k + 1))
              (abComp (abCast (F := M.obj) (by omega : (0 + 2 * j.val + 1) + 2 * (k - j.val) = 2 * k + 1))
                (abComp (bplBhIter sdr (k - j.val) (0 + 2 * j.val + 1))
                  (abComp (M.B (0 + 2 * j.val))
                    (abComp (sdr.i (0 + 2 * j.val))
                      (abComp (sdr.p (0 + 2 * j.val)) (bplBhIter sdr j.val 0)))))))) =
        abNeg
          (abComp (abCast (F := N.obj) (by omega : 0 + 2 * k + 1 = 2 * k + 1))
            (seriesCompHomMap (bplPerturbDiff sdr) (bplRetract sdr) k 0)) := by
      rw [← abComp_neg, ← bpl_p_sum_eq_perturb sdr k 0, abComp_sign, abComp_finSum]
      congr 1; apply abFinSum_ext; intro j
      have hpc : ∀ {m : Nat} (hm : m = 2 * k + 1) (hm' : m = 0 + 2 * k + 1),
          abComp (sdr.p (2 * k + 1)) (abCast (F := M.obj) hm) =
          abComp (abCast (F := N.obj) (by omega : 0 + 2 * k + 1 = 2 * k + 1))
            (abComp (abCast (F := N.obj) hm') (sdr.p m)) := by
        intro m hm hm'; subst hm
        rw [abCast_rfl, abComp_id, ← abComp_assoc (abCast (F := N.obj) _), abCast_nat_comp, abCast_rfl, abId_comp]
      rw [← abComp_assoc (sdr.p _), hpc _ (by omega), abComp_assoc, abComp_assoc]
    rw [hsum_p, abSign_succ, abNeg_neg, seriesCompMapHom_constPerturb]
    dsimp only [bplRetract]
    rw [abAdd_comm (abNeg _), abAdd_assoc, abAdd_comm (abNeg _), abAdd_neg_cancel, abAdd_zero]
    have hpc2 : ∀ {m : Nat} (hm : m = 2 * k + 1) (hm' : m = 0 + 2 * k + 1),
        abComp (sdr.p (2 * k + 1)) (abCast (F := M.obj) hm) =
        abComp (abCast (F := N.obj) (by omega : 0 + 2 * k + 1 = 2 * k + 1))
          (abComp (abCast (F := N.obj) hm') (sdr.p m)) := by
      intro m hm hm'; subst hm
      rw [abCast_rfl, abComp_id, ← abComp_assoc (abCast (F := N.obj) _), abCast_nat_comp, abCast_rfl, abId_comp]
    rw [← abComp_assoc (sdr.p _), hpc2 _ (by omega), abComp_assoc, abComp_assoc,
      abSign_comp, abComp_sign, abComp_sign, abComp_assoc]
  · intro k n
    dsimp only [bplRetract]
    rw [abComp_sign, abComp_sign]
    have h1 :
        abComp (N.b (n + 2 * (k + 1)))
          (abComp (abCast (F := N.obj) (Nat.add_right_comm n 1 (2 * (k + 1))))
            (abComp (sdr.p ((n + 1) + 2 * (k + 1))) (bplBhIter sdr (k + 1) (n + 1)))) =
        abComp (sdr.p (n + 2 * (k + 1)))
          (abComp (M.b (n + 2 * (k + 1)))
            (abComp (abCast (F := M.obj) (Nat.add_right_comm n 1 (2 * (k + 1)))) (bplBhIter sdr (k + 1) (n + 1)))) := by
      have hstep : ∀ {m : Nat} (hm : m = n + 2 * (k + 1) + 1),
          abComp (N.b (n + 2 * (k + 1))) (abComp (abCast (F := N.obj) hm) (sdr.p m)) =
          abComp (sdr.p (n + 2 * (k + 1))) (abComp (M.b (n + 2 * (k + 1))) (abCast (F := M.obj) hm)) := by
        intro m hm; subst hm; rw [abCast_rfl, abId_comp, abCast_rfl, abComp_id, sdr.p_b (n + 2 * (k + 1))]
      rw [← abComp_assoc (abCast (F := N.obj) _), ← abComp_assoc (N.b _),
        hstep (Nat.add_right_comm n 1 (2 * (k + 1))), abComp_assoc, abComp_assoc]
    rw [h1, bplBhIter_b_succ sdr k n]
    unfold abSub
    rw [abComp_add, abComp_add, abComp_neg, abSign_add_hom, abSign_add_hom, abSign_neg, abComp_finSum]
    have hsum_p :
        abSign (k + 1)
          (abFinSum (k + 1) (fun j =>
            abComp (sdr.p (n + 2 * (k + 1)))
              (abComp (abCast (F := M.obj) (by omega : ((n + 1) + 2 * j.val + 1) + 2 * (k - j.val) = n + 2 * (k + 1)))
                (abComp (bplBhIter sdr (k - j.val) ((n + 1) + 2 * j.val + 1))
                  (abComp (M.B ((n + 1) + 2 * j.val))
                    (abComp (sdr.i ((n + 1) + 2 * j.val))
                      (abComp (sdr.p ((n + 1) + 2 * j.val)) (bplBhIter sdr j.val (n + 1))))))))) =
        abNeg
          (abComp (abCast (F := N.obj) (by omega : (n + 1) + 2 * k + 1 = n + 2 * (k + 1)))
            (seriesCompHomMap (bplPerturbDiff sdr) (bplRetract sdr) k (n + 1))) := by
      rw [← abComp_neg, ← bpl_p_sum_eq_perturb sdr k (n + 1), abComp_sign, abComp_finSum]
      congr 1; apply abFinSum_ext; intro j
      have hpc : ∀ {m : Nat} (hm : m = n + 2 * (k + 1)) (hm' : m = (n + 1) + 2 * k + 1),
          abComp (sdr.p (n + 2 * (k + 1))) (abCast (F := M.obj) hm) =
          abComp (abCast (F := N.obj) (by omega : (n + 1) + 2 * k + 1 = n + 2 * (k + 1)))
            (abComp (abCast (F := N.obj) hm') (sdr.p m)) := by
        intro m hm hm'; subst hm
        rw [abCast_rfl, abComp_id, ← abComp_assoc (abCast (F := N.obj) _), abCast_nat_comp, abCast_rfl, abId_comp]
      rw [← abComp_assoc (sdr.p _), hpc _ (by omega), abComp_assoc, abComp_assoc]
    rw [hsum_p, abSign_succ k (abComp (sdr.p (n + 2 * (k + 1))) (abComp (abCast (F := M.obj) _) _)),
      abNeg_neg, seriesCompMapHom_constPerturb]
    dsimp only [bplRetract]
    rw [abAdd_assoc (abSign (k + 1) _), abAdd_comm (abNeg _), abAdd_assoc _ (abNeg _),
      abAdd_comm (abNeg _), abAdd_neg_cancel, abAdd_zero]
    congr 1
    · rw [abSign_comp, abComp_assoc]
    · have hpc2 : ∀ {m : Nat} (hm : m = n + 2 * (k + 1)) (hm' : m = (n + 1) + 2 * k + 1),
          abComp (sdr.p (n + 2 * (k + 1))) (abCast (F := M.obj) hm) =
          abComp (abCast (F := N.obj) (by omega : (n + 1) + 2 * k + 1 = n + 2 * (k + 1)))
            (abComp (abCast (F := N.obj) hm') (sdr.p m)) := by
        intro m hm hm'; subst hm
        rw [abCast_rfl, abComp_id, ← abComp_assoc (abCast (F := N.obj) _), abCast_nat_comp, abCast_rfl, abId_comp]
      rw [← abComp_assoc (sdr.p _), hpc2 _ (by omega), abComp_assoc, abComp_assoc,
        abSign_comp, abComp_sign, abComp_sign, abComp_assoc]

-- Helper: `abSign (k + 1)` on `h ∘ (B h)^{k-j} ∘ B ∘ i ∘ p ∘ (B h)^j` plus `i ∘ p ∘ (B h)^{k+1}`
-- equals `seriesComp (bplInclude sdr) (bplRetract sdr) (k + 1) m`
private theorem bpl_h_sum_eq_incl_retract {M N : MixedComplex} (sdr : ChainSDR M N) (k m : Nat) :
    abSign (k + 1)
      (abAdd
        (abComp (sdr.i (m + 2 * (k + 1))) (abComp (sdr.p (m + 2 * (k + 1))) (bplBhIter sdr (k + 1) m)))
        (abFinSum (k + 1) (fun j =>
          abComp (abCast (F := M.obj) (by omega : ((m + 2 * j.val + 1) + 2 * (k - j.val)) + 1 = m + 2 * (k + 1)))
            (abComp (sdr.h ((m + 2 * j.val + 1) + 2 * (k - j.val)))
              (abComp (bplBhIter sdr (k - j.val) (m + 2 * j.val + 1))
                (abComp (M.B (m + 2 * j.val))
                  (abComp (sdr.i (m + 2 * j.val))
                    (abComp (sdr.p (m + 2 * j.val)) (bplBhIter sdr j.val m))))))))) =
    seriesComp (bplInclude sdr) (bplRetract sdr) (k + 1) m := by
  unfold seriesComp bplInclude bplRetract
  -- Reverse index in `seriesComp`: `j_new = k + 1 - j`
  have hrevs : ∀ {A B : Ab} (len : Nat) (g : Fin len → AbHom A B),
      abFinSum len g = abFinSum len (fun i => g ⟨len - 1 - i.val, by omega⟩) := by
    intro A B len
    induction len with
    | zero => intro _; rfl
    | succ len ih =>
      intro g
      rw [abFinSum_succ_first (g := fun i : Fin (len + 1) => g ⟨len + 1 - 1 - i.val, by omega⟩)]
      change abAdd (abFinSum len (fun i => g i.castSucc)) (g ⟨len, Nat.lt_succ_self len⟩) =
        abAdd (g ⟨len + 1 - 1 - 0, by omega⟩) (abFinSum len (fun i => g ⟨len + 1 - 1 - (i.val + 1), by omega⟩))
      rw [abAdd_comm]
      congr 1
      rw [ih (fun i => g i.castSucc)]
      apply abFinSum_ext; intro i; congr 1; apply Fin.ext; dsimp; omega
  rw [hrevs (k + 2)]
  -- Split off last term `i = k + 1` (which corresponds to `j = 0` in `seriesComp`, i.e. `bplInclude 0 ∘ bplRetract (k+1)`)
  change _ = abAdd (abFinSum (k + 1) _) _
  rw [abSign_add_hom, abAdd_comm, abSign_finSum]
  congr 1
  · apply abFinSum_ext; intro j
    dsimp only [Fin.val_castSucc]
    have hsub1 : k + 2 - 1 - j.val = (k - j.val) + 1 := by omega
    have hsub2 : k + 1 - (k + 2 - 1 - j.val) = j.val := by omega
    have haux : ∀ {a b : Nat} (ha : a = (k - j.val) + 1) (hb : b = j.val)
        (hc : (m + 2 * b) + 2 * a = m + 2 * (k + 1)),
        abSign (k + 1)
          (abComp (abCast (F := M.obj) (by omega : ((m + 2 * j.val + 1) + 2 * (k - j.val)) + 1 = m + 2 * (k + 1)))
            (abComp (sdr.h ((m + 2 * j.val + 1) + 2 * (k - j.val)))
              (abComp (bplBhIter sdr (k - j.val) (m + 2 * j.val + 1))
                (abComp (M.B (m + 2 * j.val))
                  (abComp (sdr.i (m + 2 * j.val))
                    (abComp (sdr.p (m + 2 * j.val)) (bplBhIter sdr j.val m))))))) =
        abComp (abCast (F := M.obj) hc)
          (abComp (abSign a (abComp (bplHbIter sdr a (m + 2 * b)) (sdr.i (m + 2 * b))))
            (abSign b (abComp (sdr.p (m + 2 * b)) (bplBhIter sdr b m)))) := by
      intro a b ha hb hc; subst ha; subst hb
      rw [abComp_sign, abSign_comp, abComp_sign, abComp_sign, ← abSign_add]
      have hsign_eq : j.val + (k - j.val + 1) = k + 1 := by omega
      rw [hsign_eq]
      congr 1
      rw [← abComp_assoc (bplBhIter sdr (k - j.val) _),
        ← abComp_assoc (sdr.h _), bpl_h_bplBhIter_B sdr (k - j.val) (m + 2 * j.val),
        ← abComp_assoc (abCast (F := M.obj) _), ← abComp_assoc (abCast (F := M.obj) _),
        abCast_nat_comp, abComp_assoc, abComp_assoc]
    exact haux hsub1 hsub2 _
  · dsimp only
    have hsub1 : k + 2 - 1 - (k + 1) = 0 := by omega
    have hsub2 : k + 1 - (k + 2 - 1 - (k + 1)) = k + 1 := by omega
    have haux : ∀ {a b : Nat} (ha : a = 0) (hb : b = k + 1)
        (hc : (m + 2 * b) + 2 * a = m + 2 * (k + 1)),
        abSign (k + 1)
          (abComp (sdr.i (m + 2 * (k + 1))) (abComp (sdr.p (m + 2 * (k + 1))) (bplBhIter sdr (k + 1) m))) =
        abComp (abCast (F := M.obj) hc)
          (abComp (abSign a (abComp (bplHbIter sdr a (m + 2 * b)) (sdr.i (m + 2 * b))))
            (abSign b (abComp (sdr.p (m + 2 * b)) (bplBhIter sdr b m)))) := by
      intro a b ha hb hc; subst ha; subst hb
      dsimp only [bplHbIter]
      rw [abSign_zero, abId_comp, abComp_sign, abComp_sign, abCast_rfl, abId_comp]
    exact haux hsub1 hsub2 _

private theorem bplHomotopy_isMixedHomotopy {M N : MixedComplex} (sdr : ChainSDR M N) :
    IsMixedHomotopy (seriesId M) (seriesComp (bplInclude sdr) (bplRetract sdr)) (bplHomotopy sdr) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [seriesId, seriesComp, bplInclude, bplRetract, bplHomotopy, bplHbIter, bplBhIter]
    change abSub (abId (M.obj 0)) (abAdd (abZero _ _) _) = _
    rw [abZero_add]; dsimp only
    change abSub (abId (M.obj 0))
      (abComp (abCast (F := M.obj) _)
        (abComp (abSign 0 (abComp (abId (M.obj 0)) (sdr.i 0)))
          (abSign 0 (abComp (sdr.p 0) (abId (M.obj 0)))))) = _
    rw [abSign_zero, abSign_zero, abSign_zero, abId_comp, abComp_id, abComp_id,
      abCast_rfl, abId_comp]
    exact sdr.homotopy_zero
  · intro n
    dsimp only [seriesId, seriesComp, bplInclude, bplRetract, bplHomotopy, bplHbIter, bplBhIter]
    change abSub (abId (M.obj (n + 1))) (abAdd (abZero _ _) _) = _
    rw [abZero_add]; dsimp only
    change abSub (abId (M.obj (n + 1)))
      (abComp (abCast (F := M.obj) _)
        (abComp (abSign 0 (abComp (abId (M.obj (n + 1))) (sdr.i (n + 1))))
          (abSign 0 (abComp (sdr.p (n + 1)) (abId (M.obj (n + 1))))))) = _
    rw [abSign_zero, abSign_zero, abSign_zero, abSign_zero,
      abId_comp, abComp_id, abComp_id, abComp_id, abCast_rfl, abId_comp]
    exact sdr.homotopy_succ n
  · intro k
    dsimp only [seriesId, bplHomotopy]
    unfold abSub; rw [abZero_add, abComp_neg]
    -- Expand `M.b (2*k+2) ∘ abCast ∘ H (k+1) 0` using `sdr_bh_succ sdr (2*k+1)` and `bplBhIter_b_zero sdr k`
    have hbh :
        abComp (M.b (2 * k + 2))
          (abComp (abCast (F := M.obj) (congrArg (· + 1) (Nat.zero_add (2 * (k + 1)))))
            (abSign (k + 1) (abComp (sdr.h (0 + 2 * (k + 1))) (bplBhIter sdr (k + 1) 0)))) =
        abSign (k + 1)
          (abSub
            (abSub
              (abComp (abCast (F := M.obj) (Nat.zero_add (2 * (k + 1)))) (bplBhIter sdr (k + 1) 0))
              (abComp (sdr.i (2 * k + 2))
                (abComp (sdr.p (2 * k + 2))
                  (abComp (abCast (F := M.obj) (Nat.zero_add (2 * (k + 1)))) (bplBhIter sdr (k + 1) 0)))))
            (abComp (sdr.h (2 * k + 1))
              (abComp (M.b (2 * k + 1))
                (abComp (abCast (F := M.obj) (Nat.zero_add (2 * (k + 1)))) (bplBhIter sdr (k + 1) 0))))) := by
      rw [abComp_sign, abComp_sign]
      congr 1
      have hstep : ∀ {m : Nat} (hm : m = 2 * k + 2),
          abComp (M.b (2 * k + 2)) (abComp (abCast (F := M.obj) (congrArg (· + 1) hm)) (sdr.h m)) =
          abComp (abComp (M.b (2 * k + 2)) (sdr.h (2 * k + 2))) (abCast (F := M.obj) hm) := by
        intro m hm; subst hm; rw [abCast_rfl, abId_comp, abCast_rfl, abComp_id]
      rw [← abComp_assoc (abCast (F := M.obj) _), ← abComp_assoc (M.b _),
        hstep (Nat.zero_add (2 * (k + 1))), sdr_bh_succ sdr (2 * k + 1)]
      unfold abSub
      rw [abAdd_comp, abNeg_comp, abAdd_comp, abNeg_comp, abAdd_comp, abNeg_comp, abAdd_comp, abNeg_comp,
        abId_comp, abComp_assoc, abComp_assoc, abComp_assoc, abComp_assoc]
    rw [hbh, bplBhIter_b_zero sdr k]
    -- Show `M.B (2*k+1) ∘ abCast ∘ H k 0 = - abSign (k+1) (abCast ∘ bplBhIter (k+1) 0)`
    have hB_term :
        abComp (M.B (2 * k + 1))
          (abComp (abCast (F := M.obj) (congrArg (· + 1) (Nat.zero_add (2 * k))))
            (abSign k (abComp (sdr.h (0 + 2 * k)) (bplBhIter sdr k 0)))) =
        abNeg (abSign (k + 1) (abComp (abCast (F := M.obj) (Nat.zero_add (2 * (k + 1)))) (bplBhIter sdr (k + 1) 0))) := by
      rw [abComp_sign, abComp_sign, abSign_succ, abNeg_neg]
      congr 1
      dsimp only [bplBhIter]
      have hstep : ∀ {m : Nat} (hm : m = 2 * k + 1),
          abComp (M.B (2 * k + 1)) (abCast (F := M.obj) hm) =
          abComp (abCast (F := M.obj) (by omega : m + 1 = 2 * k + 2)) (M.B m) := by
        intro m hm; subst hm; rw [abCast_rfl, abComp_id, abCast_rfl, abId_comp]
      rw [← abComp_assoc (M.B _), hstep (congrArg (· + 1) (Nat.zero_add (2 * k))), abComp_assoc]
    -- Show `abCast ∘ H k 1 ∘ M.B 0 = - abSign (k+1) (h (2*k+1) ∘ abCast ∘ bplBhIter k 1 ∘ M.B 0)`
    have hHB_term :
        abComp (abCast (F := M.obj) (congrArg (· + 1) (Nat.add_comm 1 (2 * k))))
          (abComp (abSign k (abComp (sdr.h (1 + 2 * k)) (bplBhIter sdr k 1))) (M.B 0)) =
        abNeg (abSign (k + 1)
          (abComp (sdr.h (2 * k + 1))
            (abComp (abCast (F := M.obj) (Nat.add_comm 1 (2 * k))) (abComp (bplBhIter sdr k 1) (M.B 0))))) := by
      rw [abSign_comp, abComp_sign, abSign_succ, abNeg_neg]
      congr 1
      have hstep : ∀ {m : Nat} (hm : m = 2 * k + 1),
          abComp (abCast (F := M.obj) (congrArg (· + 1) hm)) (sdr.h m) =
          abComp (sdr.h (2 * k + 1)) (abCast (F := M.obj) hm) := by
        intro m hm; subst hm; rw [abCast_rfl, abId_comp, abCast_rfl, abComp_id]
      rw [abComp_assoc (sdr.h _), ← abComp_assoc (abCast (F := M.obj) _),
        hstep (Nat.add_comm 1 (2 * k)), abComp_assoc]
    -- Show the remaining `i p` + `h ∘ sum` equals `- abCast ∘ (bplInclude ∘ bplRetract) (k+1) 0`
    have hIR :
        abSign (k + 1)
          (abAdd
            (abComp (sdr.i (2 * k + 2))
              (abComp (sdr.p (2 * k + 2))
                (abComp (abCast (F := M.obj) (Nat.zero_add (2 * (k + 1)))) (bplBhIter sdr (k + 1) 0))))
            (abComp (sdr.h (2 * k + 1))
              (abFinSum (k + 1) (fun j =>
                abComp (abCast (F := M.obj) (by omega : (0 + 2 * j.val + 1) + 2 * (k - j.val) = 2 * k + 1))
                  (abComp (bplBhIter sdr (k - j.val) (0 + 2 * j.val + 1))
                    (abComp (M.B (0 + 2 * j.val))
                      (abComp (sdr.i (0 + 2 * j.val))
                        (abComp (sdr.p (0 + 2 * j.val)) (bplBhIter sdr j.val 0))))))))) =
        abComp (abCast (F := M.obj) (Nat.zero_add (2 * (k + 1))))
          (seriesComp (bplInclude sdr) (bplRetract sdr) (k + 1) 0) := by
      rw [← bpl_h_sum_eq_incl_retract sdr k 0, abComp_sign, abComp_add, abComp_finSum, abComp_finSum]
      congr 1; congr 1
      · have hstep : ∀ {m : Nat} (hm : m = 2 * k + 2),
            abComp (sdr.i (2 * k + 2)) (abComp (sdr.p (2 * k + 2)) (abCast (F := M.obj) hm)) =
            abComp (abCast (F := M.obj) hm) (abComp (sdr.i m) (sdr.p m)) := by
          intro m hm; subst hm; rw [abCast_rfl, abComp_id, abId_comp]
        rw [← abComp_assoc (sdr.p _), ← abComp_assoc (sdr.i _), hstep (Nat.zero_add (2 * (k + 1))),
          abComp_assoc, abComp_assoc]
      · apply abFinSum_ext; intro j
        have hstep : ∀ {m : Nat} (hm : m = 2 * k + 1) (h1 : m + 1 = 0 + 2 * (k + 1)),
            abComp (sdr.h (2 * k + 1)) (abCast (F := M.obj) hm) =
            abComp (abCast (F := M.obj) (Nat.zero_add (2 * (k + 1))))
              (abComp (abCast (F := M.obj) h1) (sdr.h m)) := by
          intro m hm h1; subst hm
          rw [abCast_rfl, abComp_id, ← abComp_assoc (abCast (F := M.obj) _), abCast_nat_comp, abCast_rfl, abId_comp]
        rw [← abComp_assoc (sdr.h _), hstep _ (by omega), abComp_assoc, abComp_assoc]
    rw [hB_term, hHB_term, ← hIR]
    unfold abSub
    rw [abComp_add, abComp_neg, abNeg_add, abNeg_neg, abSign_add_hom, abSign_add_hom, abSign_add_hom,
      abSign_add_hom, abSign_neg, abSign_neg]
    -- Pure abelian group cancellation: `((A + (-B)) + ((-C) + D)) + ((-A) + (-D)) = -(B + C)`
    have hcancel : ∀ {X Y : Ab} (A B C D : AbHom X Y),
        abNeg (abAdd B C) =
        abAdd (abAdd (abAdd A (abNeg B)) (abAdd (abNeg C) D)) (abAdd (abNeg A) (abNeg D)) := by
      intro X Y A B C D
      apply AbHom.ext; intro x
      have hneg_add : ∀ u v : Y.carrier, Y.neg (Y.add u v) = Y.add (Y.neg u) (Y.neg v) :=
        fun u v => (abNeg (abId Y)).map_add u v
      change Y.neg (Y.add (B.toFun x) (C.toFun x)) =
        Y.add (Y.add (Y.add (A.toFun x) (Y.neg (B.toFun x))) (Y.add (Y.neg (C.toFun x)) (D.toFun x)))
          (Y.add (Y.neg (A.toFun x)) (Y.neg (D.toFun x)))
      rw [hneg_add,
        Y.add_assoc (Y.add (A.toFun x) (Y.neg (B.toFun x))) (Y.add (Y.neg (C.toFun x)) (D.toFun x)),
        Y.add_comm (Y.neg (A.toFun x)) (Y.neg (D.toFun x)),
        ← Y.add_assoc (Y.add (Y.neg (C.toFun x)) (D.toFun x)),
        Y.add_assoc (Y.neg (C.toFun x)) (D.toFun x), Y.add_comm (D.toFun x) (Y.neg (D.toFun x)),
        Y.neg_add_cancel, Y.add_zero,
        Y.add_assoc (A.toFun x) (Y.neg (B.toFun x)),
        Y.add_comm (A.toFun x), Y.add_assoc,
        Y.add_assoc (Y.neg (C.toFun x)), Y.add_comm (Y.neg (A.toFun x)) (A.toFun x),
        Y.add_comm (A.toFun x) (Y.neg (A.toFun x)), Y.neg_add_cancel, Y.add_zero]
    exact hcancel _ _ _ _
  · intro k n
    dsimp only [seriesId, bplHomotopy]
    unfold abSub; rw [abZero_add, abComp_neg]
    have hbh :
        abComp (M.b (n + 2 * k + 3))
          (abComp (abCast (F := M.obj) (congrArg (· + 1) ((Nat.add_right_comm n 1 (2 * (k + 1))).trans rfl)))
            (abSign (k + 1) (abComp (sdr.h ((n + 1) + 2 * (k + 1))) (bplBhIter sdr (k + 1) (n + 1))))) =
        abSign (k + 1)
          (abSub
            (abSub
              (abComp (abCast (F := M.obj) (Nat.add_right_comm n 1 (2 * (k + 1)))) (bplBhIter sdr (k + 1) (n + 1)))
              (abComp (sdr.i (n + 2 * k + 3))
                (abComp (sdr.p (n + 2 * k + 3))
                  (abComp (abCast (F := M.obj) (Nat.add_right_comm n 1 (2 * (k + 1)))) (bplBhIter sdr (k + 1) (n + 1))))))
            (abComp (sdr.h (n + 2 * (k + 1)))
              (abComp (M.b (n + 2 * (k + 1)))
                (abComp (abCast (F := M.obj) (Nat.add_right_comm n 1 (2 * (k + 1)))) (bplBhIter sdr (k + 1) (n + 1)))))) := by
      rw [abComp_sign, abComp_sign]
      congr 1
      have hstep : ∀ {m : Nat} (hm : m = n + 2 * k + 3),
          abComp (M.b (n + 2 * k + 3)) (abComp (abCast (F := M.obj) (congrArg (· + 1) hm)) (sdr.h m)) =
          abComp (abComp (M.b (n + 2 * k + 3)) (sdr.h (n + 2 * k + 3))) (abCast (F := M.obj) hm) := by
        intro m hm; subst hm; rw [abCast_rfl, abId_comp, abCast_rfl, abComp_id]
      rw [← abComp_assoc (abCast (F := M.obj) _), ← abComp_assoc (M.b _),
        hstep (Nat.add_right_comm n 1 (2 * (k + 1)))]
      change abComp (abComp (abComp (M.b (n + 2 * (k + 1) + 1)) (sdr.h (n + 2 * (k + 1) + 1))) _) _ = _
      rw [sdr_bh_succ sdr (n + 2 * (k + 1))]
      unfold abSub
      rw [abAdd_comp, abNeg_comp, abAdd_comp, abNeg_comp, abAdd_comp, abNeg_comp, abAdd_comp, abNeg_comp,
        abId_comp, abComp_assoc, abComp_assoc, abComp_assoc, abComp_assoc]; rfl
    rw [hbh, bplBhIter_b_succ sdr k n]
    have hHb_term :
        abComp (abCast (F := M.obj) (rfl : n + 2 * (k + 1) + 1 = n + 2 * k + 3))
          (abComp (abSign (k + 1) (abComp (sdr.h (n + 2 * (k + 1))) (bplBhIter sdr (k + 1) n))) (M.b n)) =
        abSign (k + 1) (abComp (sdr.h (n + 2 * (k + 1))) (abComp (bplBhIter sdr (k + 1) n) (M.b n))) := by
      rw [abCast_rfl, abId_comp, abSign_comp, abComp_assoc]
    have hB_term :
        abComp (abCast (F := M.obj) (congrArg (· + 2) (Nat.add_right_comm n 1 (2 * k))))
          (abComp (M.B ((n + 1) + 2 * k + 1))
            (abSign k (abComp (sdr.h ((n + 1) + 2 * k)) (bplBhIter sdr k (n + 1))))) =
        abNeg (abSign (k + 1)
          (abComp (abCast (F := M.obj) (Nat.add_right_comm n 1 (2 * (k + 1)))) (bplBhIter sdr (k + 1) (n + 1)))) := by
      rw [abComp_sign, abComp_sign, abSign_succ, abNeg_neg]
      rfl
    have hHB_term :
        abComp (abCast (F := M.obj) (congrArg (· + 1) (Nat.add_right_comm n 2 (2 * k))))
          (abComp (abSign k (abComp (sdr.h ((n + 2) + 2 * k)) (bplBhIter sdr k (n + 2)))) (M.B (n + 1))) =
        abNeg (abSign (k + 1)
          (abComp (sdr.h (n + 2 * (k + 1)))
            (abComp (abCast (F := M.obj) (Nat.add_right_comm n 2 (2 * k)))
              (abComp (bplBhIter sdr k (n + 2)) (M.B (n + 1)))))) := by
      rw [abSign_comp, abComp_sign, abSign_succ, abNeg_neg]
      congr 1
      have hstep : ∀ {m : Nat} (hm : m = n + 2 * (k + 1)),
          abComp (abCast (F := M.obj) (congrArg (· + 1) hm)) (sdr.h m) =
          abComp (sdr.h (n + 2 * (k + 1))) (abCast (F := M.obj) hm) := by
        intro m hm; subst hm; rw [abCast_rfl, abId_comp, abCast_rfl, abComp_id]
      rw [abComp_assoc (sdr.h _), ← abComp_assoc (abCast (F := M.obj) _),
        hstep (Nat.add_right_comm n 2 (2 * k)), abComp_assoc]
    have hIR :
        abSign (k + 1)
          (abAdd
            (abComp (sdr.i (n + 2 * k + 3))
              (abComp (sdr.p (n + 2 * k + 3))
                (abComp (abCast (F := M.obj) (Nat.add_right_comm n 1 (2 * (k + 1)))) (bplBhIter sdr (k + 1) (n + 1)))))
            (abComp (sdr.h (n + 2 * (k + 1)))
              (abFinSum (k + 1) (fun j =>
                abComp (abCast (F := M.obj) (by omega : ((n + 1) + 2 * j.val + 1) + 2 * (k - j.val) = n + 2 * (k + 1)))
                  (abComp (bplBhIter sdr (k - j.val) ((n + 1) + 2 * j.val + 1))
                    (abComp (M.B ((n + 1) + 2 * j.val))
                      (abComp (sdr.i ((n + 1) + 2 * j.val))
                        (abComp (sdr.p ((n + 1) + 2 * j.val)) (bplBhIter sdr j.val (n + 1)))))))))) =
        abComp (abCast (F := M.obj) ((Nat.add_right_comm n 1 (2 * (k + 1))).trans rfl))
          (seriesComp (bplInclude sdr) (bplRetract sdr) (k + 1) (n + 1)) := by
      rw [← bpl_h_sum_eq_incl_retract sdr k (n + 1), abComp_sign, abComp_add, abComp_finSum, abComp_finSum]
      congr 1; congr 1
      · have hstep : ∀ {m : Nat} (hm : m = n + 2 * k + 3),
            abComp (sdr.i (n + 2 * k + 3)) (abComp (sdr.p (n + 2 * k + 3)) (abCast (F := M.obj) hm)) =
            abComp (abCast (F := M.obj) hm) (abComp (sdr.i m) (sdr.p m)) := by
          intro m hm; subst hm; rw [abCast_rfl, abComp_id, abId_comp]
        rw [← abComp_assoc (sdr.p _), ← abComp_assoc (sdr.i _), hstep (Nat.add_right_comm n 1 (2 * (k + 1))),
          abComp_assoc, abComp_assoc]
      · apply abFinSum_ext; intro j
        have hstep : ∀ {m : Nat} (hm : m = n + 2 * (k + 1)) (h1 : m + 1 = (n + 1) + 2 * (k + 1)),
            abComp (sdr.h (n + 2 * (k + 1))) (abCast (F := M.obj) hm) =
            abComp (abCast (F := M.obj) ((Nat.add_right_comm n 1 (2 * (k + 1))).trans rfl))
              (abComp (abCast (F := M.obj) h1) (sdr.h m)) := by
          intro m hm h1; subst hm
          rw [abCast_rfl, abComp_id, ← abComp_assoc (abCast (F := M.obj) _), abCast_nat_comp, abCast_rfl, abId_comp]
        rw [← abComp_assoc (sdr.h _), hstep _ (by omega), abComp_assoc, abComp_assoc]
    rw [hHb_term, hB_term, hHB_term, ← hIR]
    unfold abSub
    rw [abComp_add, abComp_add, abComp_neg, abNeg_add, abNeg_add, abNeg_neg,
      abSign_add_hom, abSign_add_hom, abSign_add_hom, abSign_add_hom, abSign_add_hom,
      abSign_neg, abSign_neg, abSign_neg]
    have hcancel : ∀ {X Y : Ab} (A B C D E : AbHom X Y),
        abNeg (abAdd B C) =
        abAdd
          (abAdd (abAdd (abAdd A (abNeg B)) (abAdd (abNeg E) (abAdd (abNeg C) D))) E)
          (abAdd (abNeg A) (abNeg D)) := by
      intro X Y A B C D E
      apply AbHom.ext; intro x
      have hneg_add : ∀ u v : Y.carrier, Y.neg (Y.add u v) = Y.add (Y.neg u) (Y.neg v) :=
        fun u v => (abNeg (abId Y)).map_add u v
      change Y.neg (Y.add (B.toFun x) (C.toFun x)) =
        Y.add
          (Y.add (Y.add (Y.add (A.toFun x) (Y.neg (B.toFun x)))
            (Y.add (Y.neg (E.toFun x)) (Y.add (Y.neg (C.toFun x)) (D.toFun x)))) (E.toFun x))
          (Y.add (Y.neg (A.toFun x)) (Y.neg (D.toFun x)))
      have hE : Y.add (Y.add (Y.neg (E.toFun x)) (Y.add (Y.neg (C.toFun x)) (D.toFun x))) (E.toFun x) =
          Y.add (Y.neg (C.toFun x)) (D.toFun x) := by
        rw [Y.add_comm (Y.neg (E.toFun x)), Y.add_assoc, Y.neg_add_cancel, Y.add_zero]
      rw [Y.add_assoc (Y.add (A.toFun x) (Y.neg (B.toFun x))), hE]
      rw [hneg_add,
        Y.add_assoc (Y.add (A.toFun x) (Y.neg (B.toFun x))) (Y.add (Y.neg (C.toFun x)) (D.toFun x)),
        Y.add_comm (Y.neg (A.toFun x)) (Y.neg (D.toFun x)),
        ← Y.add_assoc (Y.add (Y.neg (C.toFun x)) (D.toFun x)),
        Y.add_assoc (Y.neg (C.toFun x)) (D.toFun x), Y.add_comm (D.toFun x) (Y.neg (D.toFun x)),
        Y.neg_add_cancel, Y.add_zero,
        Y.add_assoc (A.toFun x) (Y.neg (B.toFun x)),
        Y.add_comm (A.toFun x), Y.add_assoc,
        Y.add_assoc (Y.neg (C.toFun x)), Y.add_comm (Y.neg (A.toFun x)) (A.toFun x),
        Y.add_comm (A.toFun x) (Y.neg (A.toFun x)), Y.neg_add_cancel, Y.add_zero]
    exact hcancel _ _ _ _ _

-- BPL side-condition annihilation helpers
private theorem bplBhIter_succ_comp_h {M N : MixedComplex} (sdr : ChainSDR M N) :
    ∀ j m : Nat, abComp (bplBhIter sdr (j + 1) (m + 1)) (sdr.h m) = abZero (M.obj m) (M.obj ((m + 1) + 2 * (j + 1)))
  | 0, m => by
      dsimp only [bplBhIter]; rw [abComp_id, abComp_assoc]
      change abComp _ (abComp (sdr.h (m + 1)) (sdr.h m)) = _
      rw [sdr.h_h m, abComp_zero]
  | j + 1, m => by
      change abComp (abComp (M.B _) (abComp (sdr.h _) (bplBhIter sdr (j + 1) (m + 1)))) (sdr.h m) = _
      rw [abComp_assoc, abComp_assoc, bplBhIter_succ_comp_h sdr j m, abComp_zero, abComp_zero]; rfl

private theorem bplBhIter_succ_comp_i {M N : MixedComplex} (sdr : ChainSDR M N) :
    ∀ j m : Nat, abComp (bplBhIter sdr (j + 1) m) (sdr.i m) = abZero (N.obj m) (M.obj (m + 2 * (j + 1)))
  | 0, m => by
      dsimp only [bplBhIter]; rw [abComp_id, abComp_assoc]
      change abComp _ (abComp (sdr.h m) (sdr.i m)) = _
      rw [sdr.h_i m, abComp_zero]
  | j + 1, m => by
      change abComp (abComp (M.B _) (abComp (sdr.h _) (bplBhIter sdr (j + 1) m))) (sdr.i m) = _
      rw [abComp_assoc, abComp_assoc, bplBhIter_succ_comp_i sdr j m, abComp_zero, abComp_zero]; rfl

private theorem bplRetract_comp_bplHomotopy {M N : MixedComplex} (sdr : ChainSDR M N) (k n : Nat) :
    seriesCompMapHom (bplRetract sdr) (bplHomotopy sdr) k n = abZero (M.obj n) (N.obj (n + 2 * k + 1)) := by
  unfold seriesCompMapHom bplRetract bplHomotopy
  have hz : ∀ j : Fin (k + 1),
      abComp (abCast (F := N.obj) (by omega : (n + 2 * (k - j.val) + 1) + 2 * j.val = n + 2 * k + 1))
        (abComp (abSign j.val (abComp (sdr.p ((n + 2 * (k - j.val) + 1) + 2 * j.val))
            (bplBhIter sdr j.val (n + 2 * (k - j.val) + 1))))
          (abSign (k - j.val) (abComp (sdr.h (n + 2 * (k - j.val))) (bplBhIter sdr (k - j.val) n)))) =
      abZero (M.obj n) (N.obj (n + 2 * k + 1)) := by
    intro j
    rw [abComp_sign, abSign_comp, abComp_sign, abComp_sign]
    have hcore :
        abComp (abComp (sdr.p ((n + 2 * (k - j.val) + 1) + 2 * j.val))
            (bplBhIter sdr j.val (n + 2 * (k - j.val) + 1)))
          (abComp (sdr.h (n + 2 * (k - j.val))) (bplBhIter sdr (k - j.val) n)) =
        abZero _ _ := by
      cases hj : j.val with
      | zero =>
        dsimp only [bplBhIter]; rw [abComp_id, ← abComp_assoc, sdr.p_h _, abZero_comp]
      | succ d =>
        rw [abComp_assoc (sdr.p _), ← abComp_assoc (bplBhIter sdr (d + 1) _),
          bplBhIter_succ_comp_h sdr d _, abZero_comp, abComp_zero]
    rw [hcore, abComp_zero, abSign_zero_hom, abSign_zero_hom]
  rw [abFinSum_ext hz, abFinSum_zero]

private theorem bplHomotopy_comp_bplHomotopy {M N : MixedComplex} (sdr : ChainSDR M N) (k n : Nat) :
    seriesCompHomHom (bplHomotopy sdr) (bplHomotopy sdr) k n = abZero (M.obj n) (M.obj (n + 2 * k + 2)) := by
  unfold seriesCompHomHom bplHomotopy
  have hz : ∀ j : Fin (k + 1),
      abComp (abCast (F := M.obj) (by omega : (n + 2 * (k - j.val) + 1) + 2 * j.val + 1 = n + 2 * k + 2))
        (abComp (abSign j.val (abComp (sdr.h ((n + 2 * (k - j.val) + 1) + 2 * j.val))
            (bplBhIter sdr j.val (n + 2 * (k - j.val) + 1))))
          (abSign (k - j.val) (abComp (sdr.h (n + 2 * (k - j.val))) (bplBhIter sdr (k - j.val) n)))) =
      abZero (M.obj n) (M.obj (n + 2 * k + 2)) := by
    intro j
    rw [abComp_sign, abSign_comp, abComp_sign, abComp_sign]
    have hcore :
        abComp (abComp (sdr.h ((n + 2 * (k - j.val) + 1) + 2 * j.val))
            (bplBhIter sdr j.val (n + 2 * (k - j.val) + 1)))
          (abComp (sdr.h (n + 2 * (k - j.val))) (bplBhIter sdr (k - j.val) n)) =
        abZero _ _ := by
      cases hj : j.val with
      | zero =>
        dsimp only [bplBhIter]; rw [abComp_id, ← abComp_assoc, sdr.h_h _, abZero_comp]
      | succ d =>
        rw [abComp_assoc (sdr.h _), ← abComp_assoc (bplBhIter sdr (d + 1) _),
          bplBhIter_succ_comp_h sdr d _, abZero_comp, abComp_zero]
    rw [hcore, abComp_zero, abSign_zero_hom, abSign_zero_hom]
  rw [abFinSum_ext hz, abFinSum_zero]

-- Mixed morphism closure under `seriesId`, `seriesComp`, `seriesSub`
private theorem isMixedMorphism_id (M : MixedComplex) : IsMixedMorphism (seriesId M) := by
  rw [← isPertMorphism_iff_isMixedMorphism, isPertMorphism_iff_defect]
  exact ⟨fun n => by dsimp only [seriesId]; rw [abComp_id, abId_comp],
    fun k => pertDefectZero_id (constPerturb M.B) k,
    fun k n => pertDefectSucc_id (constPerturb M.B) k n⟩

private theorem isMixedMorphism_comp {M N P : MixedComplex}
    {g : SeriesMap N P} {f : SeriesMap M N}
    (hg : IsMixedMorphism g) (hf : IsMixedMorphism f) :
    IsMixedMorphism (seriesComp g f) := by
  rw [← isPertMorphism_iff_isMixedMorphism] at hg hf ⊢
  exact isPertMorphism_comp hg hf

private theorem isMixedMorphism_sub {M N : MixedComplex}
    {f g : SeriesMap M N} (hf : IsMixedMorphism f) (hg : IsMixedMorphism g) :
    IsMixedMorphism (seriesSub f g) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n; dsimp only [seriesSub]; unfold abSub
    rw [abComp_add, abComp_neg, abAdd_comp, abNeg_comp, hf.1 n, hg.1 n]
  · intro k; dsimp only [seriesSub]; unfold abSub
    rw [abComp_add, abComp_neg, abComp_add, abComp_neg, hf.2.1 k, hg.2.1 k]
    unfold abSub
    rw [abAdd_comp, abNeg_comp, abComp_add, abComp_neg, abComp_add, abComp_neg,
      abComp_add, abComp_neg, abNeg_add, abNeg_neg]
    apply AbHom.ext; intro x
    have hneg_add : ∀ u v : (N.obj (2 * k + 1)).carrier,
        (N.obj (2 * k + 1)).neg ((N.obj (2 * k + 1)).add u v) =
          (N.obj (2 * k + 1)).add ((N.obj (2 * k + 1)).neg u) ((N.obj (2 * k + 1)).neg v) :=
      fun u v => (abNeg (abId (N.obj (2 * k + 1)))).map_add u v
    have hnn : ∀ u : (N.obj (2 * k + 1)).carrier, (N.obj (2 * k + 1)).neg ((N.obj (2 * k + 1)).neg u) = u :=
      fun u => congrArg (fun f => f.toFun u) (abNeg_neg (abId (N.obj (2 * k + 1))))
    dsimp only [abAdd, abNeg]
    rw [hneg_add, hnn, (N.obj (2 * k + 1)).add_assoc, (N.obj (2 * k + 1)).add_assoc]
    congr 1
    rw [← (N.obj (2 * k + 1)).add_assoc, (N.obj (2 * k + 1)).add_comm ((N.obj (2 * k + 1)).neg _),
      (N.obj (2 * k + 1)).add_assoc]
  · intro k n; dsimp only [seriesSub]; unfold abSub
    rw [abComp_add, abComp_neg, abComp_add, abComp_neg, abAdd_comp, abNeg_comp,
      abAdd_comp, abNeg_comp, abComp_add, abComp_neg, abComp_add, abComp_neg,
      abComp_add, abComp_neg]
    have h1 := hf.2.2 k n
    have h2 := hg.2.2 k n
    unfold abSub at h1 h2
    have hdiff : ∀ {X Y : Ab} (a1 b1 c1 d1 a2 b2 c2 d2 : AbHom X Y),
        abAdd a1 (abNeg b1) = abAdd c1 (abNeg d1) →
        abAdd a2 (abNeg b2) = abAdd c2 (abNeg d2) →
        abAdd (abAdd a1 (abNeg a2)) (abNeg (abAdd b1 (abNeg b2))) =
        abAdd (abAdd c1 (abNeg c2)) (abNeg (abAdd d1 (abNeg d2))) := by
      intro X Y a1 b1 c1 d1 a2 b2 c2 d2 h1' h2'
      have hre : ∀ (p q r s : AbHom X Y),
          abAdd (abAdd p (abNeg r)) (abNeg (abAdd q (abNeg s))) =
          abAdd (abAdd p (abNeg q)) (abNeg (abAdd r (abNeg s))) := by
        intro p q r s
        apply AbHom.ext; intro x
        have hn : ∀ u v : Y.carrier, Y.neg (Y.add u v) = Y.add (Y.neg u) (Y.neg v) :=
          fun u v => (abNeg (abId Y)).map_add u v
        have hnn : ∀ u : Y.carrier, Y.neg (Y.neg u) = u :=
          fun u => congrArg (fun f => f.toFun u) (abNeg_neg (abId Y))
        dsimp only [abAdd, abNeg]
        rw [hn, hn, hnn, Y.add_assoc, Y.add_assoc]
        congr 1
        rw [← Y.add_assoc, Y.add_comm (Y.neg (r.toFun x)) (Y.neg (q.toFun x)), Y.add_assoc]
      rw [hre, h1', h2', ← hre]
    exact hdiff _ _ _ _ _ _ _ _ h1 h2

-- Homotopy right-composition with a mixed morphism:
-- if `f - g = D H + H D` and `u` is a mixed morphism, then `f ∘ u - g ∘ u = D (H ∘ u) + (H ∘ u) D`.
private theorem isMixedHomotopy_comp_right {M N P : MixedComplex}
    {f g : SeriesMap N P} {H : SeriesHomotopy N P} {u : SeriesMap M N}
    (hH : IsMixedHomotopy f g H) (hu : IsMixedMorphism u) :
    IsMixedHomotopy (seriesComp f u) (seriesComp g u) (seriesCompHomMap H u) := by
  have hcomp0 : ∀ (q : SeriesMap N P) (m : Nat), seriesComp q u 0 m = abComp (q 0 m) (u 0 m) := by
    intro q m; unfold seriesComp
    change abAdd (abZero _ _) (abComp (abCast (F := P.obj) _) (abComp (q 0 (m + 2 * 0)) (u 0 m))) = _
    rw [abZero_add, abCast_rfl, abId_comp]; rfl
  have hhom0 : ∀ (m : Nat), seriesCompHomMap H u 0 m = abComp (H 0 m) (u 0 m) := by
    intro m; unfold seriesCompHomMap
    change abAdd (abZero _ _) (abComp (abCast (F := P.obj) _) (abComp (H 0 (m + 2 * 0)) (u 0 m))) = _
    rw [abZero_add, abCast_rfl, abId_comp]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hcomp0 f 0, hcomp0 g 0, hhom0 0, ← abSub_comp, hH.1, abComp_assoc]
  · intro n
    rw [hcomp0 f (n + 1), hcomp0 g (n + 1), hhom0 (n + 1), hhom0 n, ← abSub_comp, hH.2.1 n,
      abAdd_comp, abComp_assoc, abComp_assoc, hu.1 n, ← abComp_assoc (H 0 n)]
  · intro k
    -- Degree `k + 1, n = 0`:
    -- LHS = cast ∘ ∑_{j=0}^{k+1} (f j - g j) ∘ u (k+1-j) 0
    have hLHS :
        abComp (abCast (F := P.obj) (Nat.zero_add (2 * (k + 1))))
          (abSub (seriesComp f u (k + 1) 0) (seriesComp g u (k + 1) 0)) =
        abFinSum (k + 2) (fun j =>
          abComp (abCast (F := P.obj) (by omega : (0 + 2 * (k + 1 - j.val)) + 2 * j.val = 2 * k + 2))
            (abComp (abSub (f j.val (0 + 2 * (k + 1 - j.val))) (g j.val (0 + 2 * (k + 1 - j.val))))
              (u (k + 1 - j.val) 0))) := by
      unfold seriesComp
      rw [← abFinSum_sub, abComp_finSum]
      apply abFinSum_ext; intro j
      rw [← abComp_sub, ← abComp_assoc (abCast (F := P.obj) _) (abCast (F := P.obj) _),
        abCast_nat_comp, ← abSub_comp]
    dsimp only; rw [hLHS, abFinSum_succ_first]
    -- Split each term using `hH`:
    -- `j = 0`: `u (k+1) 0` lands in degree `2*k + 2 = (2*k+1) + 1`, so `hH.2.1 (2*k+1)` gives `b H_0 u_{k+1} + H_0 b u_{k+1}`
    have hj0 :
        abComp (abCast (F := P.obj) (by omega : (0 + 2 * (k + 1 - 0)) + 2 * 0 = 2 * k + 2))
          (abComp (abSub (f 0 (0 + 2 * (k + 1 - 0))) (g 0 (0 + 2 * (k + 1 - 0)))) (u (k + 1 - 0) 0)) =
        abAdd
          (abComp (P.b (2 * k + 2))
            (abComp (abCast (F := P.obj) (by omega : (0 + 2 * (k + 1)) + 2 * 0 + 1 = (2 * k + 2) + 1))
              (abComp (H 0 (0 + 2 * (k + 1))) (u (k + 1) 0))))
          (abComp (abCast (F := P.obj) (by omega : (2 * k + 1) + 2 * 0 + 1 = 2 * k + 2))
            (abComp (H 0 (2 * k + 1))
              (abComp (N.b (2 * k + 1))
                (abComp (abCast (F := N.obj) (Nat.zero_add (2 * (k + 1)))) (u (k + 1) 0))))) := by
      have haux : ∀ {m : Nat} (u0 : AbHom (M.obj 0) (N.obj m)) (hm : m = 2 * k + 2)
          (hc1 : m + 2 * 0 = 2 * k + 2) (hc2 : m + 2 * 0 + 1 = (2 * k + 2) + 1)
          (hc3 : (2 * k + 1) + 2 * 0 + 1 = 2 * k + 2),
          abComp (abCast (F := P.obj) hc1) (abComp (abSub (f 0 m) (g 0 m)) u0) =
          abAdd
            (abComp (P.b (2 * k + 2)) (abComp (abCast (F := P.obj) hc2) (abComp (H 0 m) u0)))
            (abComp (abCast (F := P.obj) hc3)
              (abComp (H 0 (2 * k + 1)) (abComp (N.b (2 * k + 1)) (abComp (abCast (F := N.obj) hm) u0)))) := by
        intro m u0 hm hc1 hc2 hc3; subst hm
        rw [abCast_rfl, abId_comp, abCast_rfl, abId_comp, abCast_rfl, abId_comp, abId_comp]
        change abComp (abSub (f 0 ((2 * k + 1) + 1)) (g 0 ((2 * k + 1) + 1))) u0 = _
        rw [hH.2.1 (2 * k + 1), abAdd_comp, abComp_assoc, abComp_assoc]
      exact haux (u (k + 1) 0) (Nat.zero_add (2 * (k + 1))) _ _ _
    -- `j = j' + 1` (`j' : Fin (k + 1)`): split off `j' = k` (uses `hH.2.2.1`) vs `j' < k` (uses `hH.2.2.2`)
    -- Better: unify both! For every `j' : Fin (k + 1)`:
    -- `j' < k` gives 4 terms: `b H_{j'+1} u_{k-j'} + H_{j'+1} b u_{k-j'} + B H_{j'} u_{k-j'} + H_{j'} B u_{k-j'}`
    -- `j' = k` gives 3 terms: `b H_{k+1} u_0 + B H_k u_0 + H_k B u_0` (no `b u_0` term!)
    -- Notice: the `H_j b u_{k+1-j}` terms (for `j = 0..k`) pair with `H_j B u_{k-j}` (for `j = 0..k`)
    -- via `hu.2.1 (k - j)` to give `H_j u_{k-j} 1 ∘ M.B 0`!
    have htail :
        abFinSum (k + 1) (fun j' =>
          abComp (abCast (F := P.obj) (by omega : (0 + 2 * (k + 1 - (j'.val + 1))) + 2 * (j'.val + 1) = 2 * k + 2))
            (abComp (abSub (f (j'.val + 1) (0 + 2 * (k + 1 - (j'.val + 1)))) (g (j'.val + 1) (0 + 2 * (k + 1 - (j'.val + 1)))))
              (u (k + 1 - (j'.val + 1)) 0))) =
        abAdd
          (abAdd
            (abFinSum (k + 1) (fun j' =>
              abComp (P.b (2 * k + 2))
                (abComp (abCast (F := P.obj) (by omega : (0 + 2 * (k - j'.val)) + 2 * (j'.val + 1) + 1 = (2 * k + 2) + 1))
                  (abComp (H (j'.val + 1) (0 + 2 * (k - j'.val))) (u (k - j'.val) 0)))))
            (abFinSum k (fun j' =>
              abComp (abCast (F := P.obj) (by omega : (2 * (k - (j'.val + 1)) + 1) + 2 * (j'.val + 1) + 1 = 2 * k + 2))
                (abComp (H (j'.val + 1) (2 * (k - (j'.val + 1)) + 1))
                  (abComp (N.b (2 * (k - (j'.val + 1)) + 1))
                    (abComp (abCast (F := N.obj) (Nat.zero_add (2 * (k - (j'.val + 1) + 1))))
                      (u (k - (j'.val + 1) + 1) 0)))))))
          (abAdd
            (abFinSum (k + 1) (fun j' =>
              abComp (P.B (2 * k + 1))
                (abComp (abCast (F := P.obj) (by omega : (0 + 2 * (k - j'.val)) + 2 * j'.val + 1 = 2 * k + 1))
                  (abComp (H j'.val (0 + 2 * (k - j'.val))) (u (k - j'.val) 0)))))
            (abFinSum (k + 1) (fun j' =>
              abComp (abCast (F := P.obj) (by omega : (0 + 2 * (k - j'.val) + 1) + 2 * j'.val + 1 = 2 * k + 2))
                (abComp (H j'.val (0 + 2 * (k - j'.val) + 1))
                  (abComp (N.B (0 + 2 * (k - j'.val))) (u (k - j'.val) 0)))))) := by
      -- Split LHS, 1st sum, 3rd sum, 4th sum at `j' = k`!
      change abAdd (abFinSum k _) _ = _
      have hlast :
          abComp (abCast (F := P.obj) (by omega : (0 + 2 * (k + 1 - (k + 1))) + 2 * (k + 1) = 2 * k + 2))
            (abComp (abSub (f (k + 1) (0 + 2 * (k + 1 - (k + 1)))) (g (k + 1) (0 + 2 * (k + 1 - (k + 1)))))
              (u (k + 1 - (k + 1)) 0)) =
          abAdd
            (abComp (P.b (2 * k + 2))
              (abComp (abCast (F := P.obj) (by omega : (0 + 2 * (k - k)) + 2 * (k + 1) + 1 = (2 * k + 2) + 1))
                (abComp (H (k + 1) (0 + 2 * (k - k))) (u (k - k) 0))))
            (abAdd
              (abComp (P.B (2 * k + 1))
                (abComp (abCast (F := P.obj) (by omega : (0 + 2 * (k - k)) + 2 * k + 1 = 2 * k + 1))
                  (abComp (H k (0 + 2 * (k - k))) (u (k - k) 0))))
              (abComp (abCast (F := P.obj) (by omega : (0 + 2 * (k - k) + 1) + 2 * k + 1 = 2 * k + 2))
                (abComp (H k (0 + 2 * (k - k) + 1))
                  (abComp (N.B (0 + 2 * (k - k))) (u (k - k) 0))))) := by
        have hsub1 : k + 1 - (k + 1) = 0 := Nat.sub_self (k + 1)
        have hsub2 : k - k = 0 := Nat.sub_self k
        have haux : ∀ {r1 r2 : Nat} (hr1 : r1 = 0) (hr2 : r2 = 0)
            (h1 : (0 + 2 * r1) + 2 * (k + 1) = 2 * k + 2)
            (h2 : (0 + 2 * r2) + 2 * (k + 1) + 1 = (2 * k + 2) + 1)
            (h3 : (0 + 2 * r2) + 2 * k + 1 = 2 * k + 1)
            (h4 : (0 + 2 * r2 + 1) + 2 * k + 1 = 2 * k + 2),
            abComp (abCast (F := P.obj) h1) (abComp (abSub (f (k + 1) (0 + 2 * r1)) (g (k + 1) (0 + 2 * r1))) (u r1 0)) =
            abAdd
              (abComp (P.b (2 * k + 2)) (abComp (abCast (F := P.obj) h2) (abComp (H (k + 1) (0 + 2 * r2)) (u r2 0))))
              (abAdd
                (abComp (P.B (2 * k + 1)) (abComp (abCast (F := P.obj) h3) (abComp (H k (0 + 2 * r2)) (u r2 0))))
                (abComp (abCast (F := P.obj) h4) (abComp (H k (0 + 2 * r2 + 1)) (abComp (N.B (0 + 2 * r2)) (u r2 0))))) := by
          intro r1 r2 hr1 hr2 h1 h2 h3 h4; subst hr1; subst hr2
          rw [← abComp_assoc (abCast (F := P.obj) h1)]
          have hh := hH.2.2.1 k
          dsimp only at hh
          rw [hh, abAdd_comp, abAdd_comp, abComp_assoc, abComp_assoc, abComp_assoc, abComp_assoc, abComp_assoc, abComp_assoc]
        exact haux hsub1 hsub2 _ _ _ _
      have hbody :
          abFinSum k (fun j' : Fin k =>
            abComp (abCast (F := P.obj) (by omega : (0 + 2 * (k + 1 - (j'.val + 1))) + 2 * (j'.val + 1) = 2 * k + 2))
              (abComp (abSub (f (j'.val + 1) (0 + 2 * (k + 1 - (j'.val + 1)))) (g (j'.val + 1) (0 + 2 * (k + 1 - (j'.val + 1)))))
                (u (k + 1 - (j'.val + 1)) 0))) =
          abAdd
            (abAdd
              (abFinSum k (fun j' : Fin k =>
                abComp (P.b (2 * k + 2))
                  (abComp (abCast (F := P.obj) (by omega : (0 + 2 * (k - j'.val)) + 2 * (j'.val + 1) + 1 = (2 * k + 2) + 1))
                    (abComp (H (j'.val + 1) (0 + 2 * (k - j'.val))) (u (k - j'.val) 0)))))
              (abFinSum k (fun j' : Fin k =>
                abComp (abCast (F := P.obj) (by omega : (2 * (k - (j'.val + 1)) + 1) + 2 * (j'.val + 1) + 1 = 2 * k + 2))
                  (abComp (H (j'.val + 1) (2 * (k - (j'.val + 1)) + 1))
                    (abComp (N.b (2 * (k - (j'.val + 1)) + 1))
                      (abComp (abCast (F := N.obj) (Nat.zero_add (2 * (k - (j'.val + 1) + 1))))
                        (u (k - (j'.val + 1) + 1) 0)))))))
            (abAdd
              (abFinSum k (fun j' : Fin k =>
                abComp (P.B (2 * k + 1))
                  (abComp (abCast (F := P.obj) (by omega : (0 + 2 * (k - j'.val)) + 2 * j'.val + 1 = 2 * k + 1))
                    (abComp (H j'.val (0 + 2 * (k - j'.val))) (u (k - j'.val) 0)))))
              (abFinSum k (fun j' : Fin k =>
                abComp (abCast (F := P.obj) (by omega : (0 + 2 * (k - j'.val) + 1) + 2 * j'.val + 1 = 2 * k + 2))
                  (abComp (H j'.val (0 + 2 * (k - j'.val) + 1))
                    (abComp (N.B (0 + 2 * (k - j'.val))) (u (k - j'.val) 0)))))) := by
        rw [← abFinSum_add, ← abFinSum_add, ← abFinSum_add]
        apply abFinSum_ext; intro j'
        have hsub : k + 1 - (j'.val + 1) = k - j'.val := by omega
        have hsub2 : k - (j'.val + 1) + 1 = k - j'.val := by omega
        let m := 2 * (k - (j'.val + 1)) + 1
        have hm1 : m + 1 = 0 + 2 * (k - j'.val) := by omega
        have hm2 : m + 2 * j'.val + 3 = 2 * k + 2 := by omega
        have haux : ∀ {r : Nat} (hr : r = k - j'.val)
            (h0 : (0 + 2 * r) + 2 * (j'.val + 1) = 2 * k + 2),
            abComp (abCast (F := P.obj) h0)
              (abComp (abSub (f (j'.val + 1) (0 + 2 * r)) (g (j'.val + 1) (0 + 2 * r))) (u r 0)) =
            abAdd
              (abAdd
                (abComp (P.b (2 * k + 2))
                  (abComp (abCast (F := P.obj) (by omega : (0 + 2 * (k - j'.val)) + 2 * (j'.val + 1) + 1 = (2 * k + 2) + 1))
                    (abComp (H (j'.val + 1) (0 + 2 * (k - j'.val))) (u (k - j'.val) 0))))
                (abComp (abCast (F := P.obj) (by omega : m + 2 * (j'.val + 1) + 1 = 2 * k + 2))
                  (abComp (H (j'.val + 1) m)
                    (abComp (N.b m) (abComp (abCast (F := N.obj) (Nat.zero_add (2 * (k - (j'.val + 1) + 1))))
                      (u (k - (j'.val + 1) + 1) 0))))))
              (abAdd
                (abComp (P.B (2 * k + 1))
                  (abComp (abCast (F := P.obj) (by omega : (0 + 2 * (k - j'.val)) + 2 * j'.val + 1 = 2 * k + 1))
                    (abComp (H j'.val (0 + 2 * (k - j'.val))) (u (k - j'.val) 0))))
                (abComp (abCast (F := P.obj) (by omega : (0 + 2 * (k - j'.val) + 1) + 2 * j'.val + 1 = 2 * k + 2))
                  (abComp (H j'.val (0 + 2 * (k - j'.val) + 1))
                    (abComp (N.B (0 + 2 * (k - j'.val))) (u (k - j'.val) 0))))) := by
          intro r hr h0; subst hr
          have hcore : ∀ {s : Nat} (u0 : AbHom (M.obj 0) (N.obj s)) (hs : m + 1 = s)
              (h_all : s + 2 * (j'.val + 1) = 2 * k + 2)
              (h_nb : s = m + 1)
              (h_b : s + 2 * (j'.val + 1) + 1 = (2 * k + 2) + 1)
              (h_B1 : s + 2 * j'.val + 1 = 2 * k + 1)
              (h_B2 : (s + 1) + 2 * j'.val + 1 = 2 * k + 2),
              abComp (abCast (F := P.obj) h_all) (abComp (abSub (f (j'.val + 1) s) (g (j'.val + 1) s)) u0) =
              abAdd
                (abAdd
                  (abComp (P.b (2 * k + 2)) (abComp (abCast (F := P.obj) h_b) (abComp (H (j'.val + 1) s) u0)))
                  (abComp (abCast (F := P.obj) (by omega : m + 2 * (j'.val + 1) + 1 = 2 * k + 2))
                    (abComp (H (j'.val + 1) m) (abComp (N.b m) (abComp (abCast (F := N.obj) h_nb) u0)))))
                (abAdd
                  (abComp (P.B (2 * k + 1)) (abComp (abCast (F := P.obj) h_B1) (abComp (H j'.val s) u0)))
                  (abComp (abCast (F := P.obj) h_B2) (abComp (H j'.val (s + 1)) (abComp (N.B s) u0)))) := by
            intro s u0 hs h_all h_nb h_b h_B1 h_B2; subst hs
            have hcast_split : abCast (F := P.obj) h_all =
                abComp (abCast (F := P.obj) hm2)
                  (abCast (F := P.obj) ((Nat.add_right_comm m 1 (2 * (j'.val + 1))).trans rfl)) := by
              rw [abCast_nat_comp]
            rw [hcast_split, abComp_assoc (abCast (F := P.obj) hm2),
              ← abComp_assoc (abCast (F := P.obj) ((Nat.add_right_comm m 1 (2 * (j'.val + 1))).trans rfl))]
            have hh := hH.2.2.2 j'.val m
            dsimp only at hh
            rw [hh, abAdd_comp, abAdd_comp, abAdd_comp, abComp_add, abComp_add, abComp_add]
            congr 1
            · congr 1
              rw [abComp_assoc, abComp_assoc, ← abComp_assoc (abCast (F := P.obj) hm2),
                abCast_natural P.b hm2, abComp_assoc, ← abComp_assoc (abCast (F := P.obj) (congrArg (· + 1) hm2)),
                abCast_nat_comp]
            · congr 1
              · rw [abComp_assoc, abComp_assoc, ← abComp_assoc (abCast (F := P.obj) hm2), abCast_nat_comp]
                have hB_nat : ∀ {a : Nat} (ha : a + 1 = 2 * k + 2),
                    abComp (abCast (F := P.obj) ha) (P.B a) =
                    abComp (P.B (2 * k + 1)) (abCast (F := P.obj) (by omega : a = 2 * k + 1)) := by
                  intro a ha
                  have ha' : a = 2 * k + 1 := by omega
                  subst ha'; rw [abCast_rfl, abId_comp, abCast_rfl, abComp_id]
                rw [← abComp_assoc (abCast (F := P.obj) _), hB_nat _, abComp_assoc]
              · rw [abComp_assoc, abComp_assoc, ← abComp_assoc (abCast (F := P.obj) hm2), abCast_nat_comp]
          have hu_eq : ∀ {r2 : Nat} (hr2 : r2 = k - j'.val)
              (h_nb : 0 + 2 * r2 = m + 1),
              abComp (abCast (F := N.obj) h_nb) (u r2 0) =
              abComp (abCast (F := N.obj) hm1.symm) (u (k - j'.val) 0) := by
            intro r2 hr2 h_nb; subst hr2; rfl
          rw [hu_eq hsub2 _]
          exact hcore (u (k - j'.val) 0) hm1 h0 hm1.symm _ _ _
        exact haux hsub _
      dsimp only [Fin.val_castSucc]
      rw [hbody, hlast]
      -- Combine the `(k)`-sums + last term into `(k + 1)`-sums on RHS
      change _ = abAdd (abAdd (abAdd _ _) _) (abAdd (abAdd _ _) (abAdd _ _))
      have hrearr : ∀ {X Y : Ab} (A1 A2 B C1 C2 D1 D2 : AbHom X Y),
          abAdd (abAdd (abAdd A1 B) (abAdd C1 D1)) (abAdd A2 (abAdd C2 D2)) =
          abAdd (abAdd (abAdd A1 A2) B) (abAdd (abAdd C1 C2) (abAdd D1 D2)) := by
        intro X Y A1 A2 B C1 C2 D1 D2
        apply AbHom.ext; intro x
        dsimp only [abAdd]
        -- Pure AC rearrangement in `Y`
        rw [Y.add_assoc (Y.add (A1.toFun x) (B.toFun x)),
          ← Y.add_assoc (Y.add (C1.toFun x) (D1.toFun x)) (A2.toFun x),
          Y.add_comm (Y.add (C1.toFun x) (D1.toFun x)) (A2.toFun x),
          Y.add_assoc (A2.toFun x),
          ← Y.add_assoc (Y.add (A1.toFun x) (B.toFun x)) (A2.toFun x),
          Y.add_assoc (A1.toFun x) (B.toFun x) (A2.toFun x),
          Y.add_comm (B.toFun x) (A2.toFun x),
          ← Y.add_assoc (A1.toFun x) (A2.toFun x) (B.toFun x)]
        congr 1
        rw [Y.add_assoc (C1.toFun x) (D1.toFun x),
          ← Y.add_assoc (D1.toFun x) (C2.toFun x),
          Y.add_comm (D1.toFun x) (C2.toFun x),
          Y.add_assoc (C2.toFun x) (D1.toFun x),
          ← Y.add_assoc (C1.toFun x) (C2.toFun x)]
      exact hrearr _ _ _ _ _ _ _
    dsimp only [Fin.val_zero, Fin.val_succ]
    rw [hj0, htail]
    -- Now pair `H_0 b u_{k+1} + ∑_{j'=0}^{k-1} H_{j'+1} b u_{k-j'}` with `∑_{j'=0}^k H_{j'} B u_{k-j'}`
    -- using `hu.2.1 (k - j')`!
    have hpair :
        abAdd
          (abAdd
            (abComp (abCast (F := P.obj) (by omega : (2 * k + 1) + 2 * 0 + 1 = 2 * k + 2))
              (abComp (H 0 (2 * k + 1))
                (abComp (N.b (2 * k + 1))
                  (abComp (abCast (F := N.obj) (Nat.zero_add (2 * (k + 1)))) (u (k + 1) 0)))))
            (abFinSum k (fun j' =>
              abComp (abCast (F := P.obj) (by omega : (2 * (k - (j'.val + 1)) + 1) + 2 * (j'.val + 1) + 1 = 2 * k + 2))
                (abComp (H (j'.val + 1) (2 * (k - (j'.val + 1)) + 1))
                  (abComp (N.b (2 * (k - (j'.val + 1)) + 1))
                    (abComp (abCast (F := N.obj) (Nat.zero_add (2 * (k - (j'.val + 1) + 1))))
                      (u (k - (j'.val + 1) + 1) 0)))))))
          (abFinSum (k + 1) (fun j' =>
            abComp (abCast (F := P.obj) (by omega : (0 + 2 * (k - j'.val) + 1) + 2 * j'.val + 1 = 2 * k + 2))
              (abComp (H j'.val (0 + 2 * (k - j'.val) + 1))
                (abComp (N.B (0 + 2 * (k - j'.val))) (u (k - j'.val) 0))))) =
        abComp (abCast (F := P.obj) (congrArg (· + 1) (Nat.add_comm 1 (2 * k))))
          (abComp (seriesCompHomMap H u k 1) (M.B 0)) := by
      -- First merge the `j = 0` + `j' : Fin k` sum into a `Fin (k + 1)` sum
      have hmerge :
          abAdd
            (abComp (abCast (F := P.obj) (by omega : (2 * k + 1) + 2 * 0 + 1 = 2 * k + 2))
              (abComp (H 0 (2 * k + 1))
                (abComp (N.b (2 * k + 1))
                  (abComp (abCast (F := N.obj) (Nat.zero_add (2 * (k + 1)))) (u (k + 1) 0)))))
            (abFinSum k (fun j' =>
              abComp (abCast (F := P.obj) (by omega : (2 * (k - (j'.val + 1)) + 1) + 2 * (j'.val + 1) + 1 = 2 * k + 2))
                (abComp (H (j'.val + 1) (2 * (k - (j'.val + 1)) + 1))
                  (abComp (N.b (2 * (k - (j'.val + 1)) + 1))
                    (abComp (abCast (F := N.obj) (Nat.zero_add (2 * (k - (j'.val + 1) + 1))))
                      (u (k - (j'.val + 1) + 1) 0)))))) =
          abFinSum (k + 1) (fun j =>
            abComp (abCast (F := P.obj) (by omega : (2 * (k - j.val) + 1) + 2 * j.val + 1 = 2 * k + 2))
              (abComp (H j.val (2 * (k - j.val) + 1))
                (abComp (N.b (2 * (k - j.val) + 1))
                  (abComp (abCast (F := N.obj) (Nat.zero_add (2 * (k - j.val + 1))))
                    (u (k - j.val + 1) 0))))) := by
        rw [abFinSum_succ_first]; rfl
      rw [hmerge, ← abFinSum_add]
      unfold seriesCompHomMap
      rw [abFinSum_comp, abComp_finSum]
      apply abFinSum_ext; intro j
      rw [abComp_assoc (abCast (F := P.obj) _), ← abComp_assoc (abCast (F := P.obj) _) (abCast (F := P.obj) _),
        abCast_nat_comp, abComp_assoc]
      -- Rewrite `H j (2*(k-j)+1) ∘ N.b ∘ u (k-j+1) 0 + H j (0+2*(k-j)+1) ∘ N.B ∘ u (k-j) 0` using `hu.2.1 (k - j)`
      have hterm :
          abComp (abCast (F := P.obj) (by omega : (0 + 2 * (k - j.val) + 1) + 2 * j.val + 1 = 2 * k + 2))
            (abComp (H j.val (0 + 2 * (k - j.val) + 1)) (abComp (N.B (0 + 2 * (k - j.val))) (u (k - j.val) 0))) =
          abComp (abCast (F := P.obj) (by omega : (2 * (k - j.val) + 1) + 2 * j.val + 1 = 2 * k + 2))
            (abComp (H j.val (2 * (k - j.val) + 1))
              (abComp (N.B (2 * (k - j.val)))
                (abComp (abCast (F := N.obj) (Nat.zero_add (2 * (k - j.val)))) (u (k - j.val) 0)))) := by
        have hstep : ∀ {m : Nat} (hm : m = 2 * (k - j.val))
            (h1 : (m + 1) + 2 * j.val + 1 = 2 * k + 2)
            (h2 : (2 * (k - j.val) + 1) + 2 * j.val + 1 = 2 * k + 2),
            abComp (abCast (F := P.obj) h1) (abComp (H j.val (m + 1)) (N.B m)) =
            abComp (abCast (F := P.obj) h2) (abComp (H j.val (2 * (k - j.val) + 1)) (abComp (N.B (2 * (k - j.val))) (abCast (F := N.obj) hm))) := by
          intro m hm h1 h2; subst hm; rw [abCast_rfl, abComp_id]
        rw [← abComp_assoc (H j.val _), ← abComp_assoc (abCast (F := P.obj) _),
          hstep (Nat.zero_add (2 * (k - j.val))) _ _, abComp_assoc, abComp_assoc, abComp_assoc]
      rw [hterm, ← abComp_add, ← abComp_add, hu.2.1 (k - j.val)]
      unfold abSub
      rw [abAdd_assoc, abAdd_comm (abNeg _), abAdd_neg_cancel, abAdd_zero]
      have hstep2 : ∀ {m : Nat} (hm : m = 2 * (k - j.val) + 1)
          (h1 : (2 * (k - j.val) + 1) + 2 * j.val + 1 = 2 * k + 2)
          (h2 : m + 2 * j.val + 1 = 2 * k + 2),
          abComp (abCast (F := P.obj) h1) (abComp (H j.val (2 * (k - j.val) + 1)) (abCast (F := N.obj) hm)) =
          abComp (abCast (F := P.obj) h2) (H j.val m) := by
        intro m hm h1 h2; subst hm; rw [abCast_rfl, abComp_id]
      rw [← abComp_assoc (H j.val _), ← abComp_assoc (abCast (F := P.obj) _),
        hstep2 (Nat.add_comm 1 (2 * (k - j.val))) _ _, abComp_assoc]
    -- Also merge `P.b ∘ H 0 u_{k+1}` + `∑ P.b ∘ H (j'+1) u_{k-j'}` into `P.b ∘ (H ∘ u) (k+1) 0`
    have hb_merge :
        abAdd
          (abComp (P.b (2 * k + 2))
            (abComp (abCast (F := P.obj) (by omega : (0 + 2 * (k + 1)) + 2 * 0 + 1 = (2 * k + 2) + 1))
              (abComp (H 0 (0 + 2 * (k + 1))) (u (k + 1) 0))))
          (abFinSum (k + 1) (fun j' =>
            abComp (P.b (2 * k + 2))
              (abComp (abCast (F := P.obj) (by omega : (0 + 2 * (k - j'.val)) + 2 * (j'.val + 1) + 1 = (2 * k + 2) + 1))
                (abComp (H (j'.val + 1) (0 + 2 * (k - j'.val))) (u (k - j'.val) 0))))) =
        abComp (P.b (2 * k + 2))
          (abComp (abCast (F := P.obj) (congrArg (· + 1) (Nat.zero_add (2 * (k + 1)))))
            (seriesCompHomMap H u (k + 1) 0)) := by
      unfold seriesCompHomMap
      rw [abComp_finSum, abComp_finSum, abFinSum_succ_first (k + 1)]
      congr 1
      · apply abFinSum_ext; intro j'
        dsimp only [Fin.val_succ]
        have hsub : k + 1 - (j'.val + 1) = k - j'.val := by omega
        have haux : ∀ {r : Nat} (hr : r = k - j'.val)
            (h1 : (0 + 2 * r) + 2 * (j'.val + 1) + 1 = 0 + 2 * (k + 1) + 1),
            abComp (P.b (2 * k + 2))
              (abComp (abCast (F := P.obj) (by omega : (0 + 2 * (k - j'.val)) + 2 * (j'.val + 1) + 1 = (2 * k + 2) + 1))
                (abComp (H (j'.val + 1) (0 + 2 * (k - j'.val))) (u (k - j'.val) 0))) =
            abComp (P.b (2 * k + 2))
              (abComp (abCast (F := P.obj) (congrArg (· + 1) (Nat.zero_add (2 * (k + 1)))))
                (abComp (abCast (F := P.obj) h1) (abComp (H (j'.val + 1) (0 + 2 * r)) (u r 0)))) := by
          intro r hr h1; subst hr
          rw [← abComp_assoc (abCast (F := P.obj) _) (abCast (F := P.obj) _), abCast_nat_comp]
        exact haux hsub _
    have hB_merge :
        abFinSum (k + 1) (fun j' =>
          abComp (P.B (2 * k + 1))
            (abComp (abCast (F := P.obj) (by omega : (0 + 2 * (k - j'.val)) + 2 * j'.val + 1 = 2 * k + 1))
              (abComp (H j'.val (0 + 2 * (k - j'.val))) (u (k - j'.val) 0)))) =
        abComp (P.B (2 * k + 1))
          (abComp (abCast (F := P.obj) (congrArg (· + 1) (Nat.zero_add (2 * k))))
            (seriesCompHomMap H u k 0)) := by
      unfold seriesCompHomMap
      rw [abComp_finSum, abComp_finSum]
      apply abFinSum_ext; intro j'
      dsimp only
      rw [← abComp_assoc (abCast (F := P.obj) _) (abCast (F := P.obj) _), abCast_nat_comp]
    rw [← hb_merge, ← hB_merge, ← hpair]
    -- Pure AC rearrangement: `(A1 + B1) + ((A2 + B2) + (C + D)) = (A1 + A2) + (C + ((B1 + B2) + D))`
    have hfin : ∀ {X Y : Ab} (A1 A2 B1 B2 C D : AbHom X Y),
        abAdd (abAdd A1 B1) (abAdd (abAdd A2 B2) (abAdd C D)) =
        abAdd (abAdd A1 A2) (abAdd C (abAdd (abAdd B1 B2) D)) := by
      intro X Y A1 A2 B1 B2 C D
      apply AbHom.ext; intro x; dsimp only [abAdd]
      rw [← Y.add_assoc (Y.add (A1.toFun x) (B1.toFun x)) (Y.add (A2.toFun x) (B2.toFun x)),
        Y.add_assoc (A1.toFun x) (B1.toFun x), ← Y.add_assoc (B1.toFun x) (A2.toFun x),
        Y.add_comm (B1.toFun x) (A2.toFun x), Y.add_assoc (A2.toFun x) (B1.toFun x),
        ← Y.add_assoc (A1.toFun x) (A2.toFun x), Y.add_assoc (Y.add (A1.toFun x) (A2.toFun x))]
      congr 1
      rw [Y.add_comm (Y.add (B1.toFun x) (B2.toFun x)) (Y.add (C.toFun x) (D.toFun x)),
        Y.add_assoc (C.toFun x) (D.toFun x), Y.add_comm (D.toFun x)]
    exact hfin _ _ _ _ _ _
  · intro k n
    -- Degree `k + 1, n + 1`: every term `j : Fin (k + 2)` has `u (k+1-j) (n+1)` landing in degree `≥ 1`!
    have hLHS :
        abComp (abCast (F := P.obj) ((Nat.add_right_comm n 1 (2 * (k + 1))).trans rfl))
          (abSub (seriesComp f u (k + 1) (n + 1)) (seriesComp g u (k + 1) (n + 1))) =
        abFinSum (k + 2) (fun j =>
          abComp (abCast (F := P.obj) (by omega : ((n + 1) + 2 * (k + 1 - j.val)) + 2 * j.val = n + 2 * k + 3))
            (abComp (abSub (f j.val ((n + 1) + 2 * (k + 1 - j.val))) (g j.val ((n + 1) + 2 * (k + 1 - j.val))))
              (u (k + 1 - j.val) (n + 1)))) := by
      unfold seriesComp
      rw [← abFinSum_sub, abComp_finSum]
      apply abFinSum_ext; intro j
      rw [← abComp_sub, ← abComp_assoc (abCast (F := P.obj) _) (abCast (F := P.obj) _),
        abCast_nat_comp, ← abSub_comp]
    dsimp only; rw [hLHS, abFinSum_succ_first]
    -- `j = 0`: uses `hH.2.1 (n + 2 * (k + 1))`
    have hj0 :
        abComp (abCast (F := P.obj) (by omega : ((n + 1) + 2 * (k + 1 - 0)) + 2 * 0 = n + 2 * k + 3))
          (abComp (abSub (f 0 ((n + 1) + 2 * (k + 1 - 0))) (g 0 ((n + 1) + 2 * (k + 1 - 0)))) (u (k + 1 - 0) (n + 1))) =
        abAdd
          (abComp (P.b (n + 2 * k + 3))
            (abComp (abCast (F := P.obj) (by omega : ((n + 1) + 2 * (k + 1)) + 2 * 0 + 1 = (n + 2 * k + 3) + 1))
              (abComp (H 0 ((n + 1) + 2 * (k + 1))) (u (k + 1) (n + 1)))))
          (abComp (abCast (F := P.obj) (by omega : (n + 2 * (k + 1)) + 2 * 0 + 1 = n + 2 * k + 3))
            (abComp (H 0 (n + 2 * (k + 1)))
              (abComp (N.b (n + 2 * (k + 1)))
                (abComp (abCast (F := N.obj) (Nat.add_right_comm n 1 (2 * (k + 1)))) (u (k + 1) (n + 1)))))) := by
      have haux : ∀ {m : Nat} (u0 : AbHom (M.obj (n + 1)) (N.obj m)) (hm : m = n + 2 * k + 3)
          (hc1 : m + 2 * 0 = n + 2 * k + 3) (hc2 : m + 2 * 0 + 1 = (n + 2 * k + 3) + 1)
          (hc3 : (n + 2 * (k + 1)) + 2 * 0 + 1 = n + 2 * k + 3),
          abComp (abCast (F := P.obj) hc1) (abComp (abSub (f 0 m) (g 0 m)) u0) =
          abAdd
            (abComp (P.b (n + 2 * k + 3)) (abComp (abCast (F := P.obj) hc2) (abComp (H 0 m) u0)))
            (abComp (abCast (F := P.obj) hc3)
              (abComp (H 0 (n + 2 * (k + 1))) (abComp (N.b (n + 2 * (k + 1))) (abComp (abCast (F := N.obj) hm) u0)))) := by
        intro m u0 hm hc1 hc2 hc3; subst hm
        rw [abCast_rfl, abId_comp, abCast_rfl, abId_comp, abCast_rfl, abId_comp]
        change abComp (abSub (f 0 ((n + 2 * (k + 1)) + 1)) (g 0 ((n + 2 * (k + 1)) + 1))) u0 =
          abAdd (abComp (P.b (n + 2 * k + 3)) (abComp (H 0 (n + 2 * k + 3)) u0))
            (abComp (abId (P.obj (n + 2 * k + 3)))
              (abComp (H 0 (n + 2 * (k + 1))) (abComp (N.b (n + 2 * (k + 1))) u0)))
        rw [abId_comp]
        rw [hH.2.1 (n + 2 * (k + 1)), abAdd_comp, abComp_assoc, abComp_assoc]; rfl
      exact haux (u (k + 1) (n + 1)) (Nat.add_right_comm n 1 (2 * (k + 1))) _ _ _
    -- `j = j' + 1` (`j' : Fin (k + 1)`): ALL `j'` use `hH.2.2.2 j' (n + 2*(k - j'))`! No case split needed!
    have htail :
        abFinSum (k + 1) (fun j' =>
          abComp (abCast (F := P.obj) (by omega : ((n + 1) + 2 * (k + 1 - (j'.val + 1))) + 2 * (j'.val + 1) = n + 2 * k + 3))
            (abComp (abSub (f (j'.val + 1) ((n + 1) + 2 * (k + 1 - (j'.val + 1)))) (g (j'.val + 1) ((n + 1) + 2 * (k + 1 - (j'.val + 1)))))
              (u (k + 1 - (j'.val + 1)) (n + 1)))) =
        abAdd
          (abAdd
            (abFinSum (k + 1) (fun j' =>
              abComp (P.b (n + 2 * k + 3))
                (abComp (abCast (F := P.obj) (by omega : ((n + 1) + 2 * (k - j'.val)) + 2 * (j'.val + 1) + 1 = (n + 2 * k + 3) + 1))
                  (abComp (H (j'.val + 1) ((n + 1) + 2 * (k - j'.val))) (u (k - j'.val) (n + 1))))))
            (abFinSum (k + 1) (fun j' =>
              abComp (abCast (F := P.obj) (by omega : (n + 2 * (k - j'.val)) + 2 * (j'.val + 1) + 1 = n + 2 * k + 3))
                (abComp (H (j'.val + 1) (n + 2 * (k - j'.val)))
                  (abComp (N.b (n + 2 * (k - j'.val)))
                    (abComp (abCast (F := N.obj) (Nat.add_right_comm n 1 (2 * (k - j'.val))))
                      (u (k - j'.val) (n + 1))))))))
          (abAdd
            (abFinSum (k + 1) (fun j' =>
              abComp (abCast (F := P.obj) (by omega : ((n + 1) + 2 * (k - j'.val)) + 2 * j'.val + 1 + 1 = n + 2 * k + 3))
                (abComp (P.B (((n + 1) + 2 * (k - j'.val)) + 2 * j'.val + 1))
                  (abComp (H j'.val ((n + 1) + 2 * (k - j'.val))) (u (k - j'.val) (n + 1))))))
            (abFinSum (k + 1) (fun j' =>
              abComp (abCast (F := P.obj) (by omega : ((n + 1) + 2 * (k - j'.val) + 1) + 2 * j'.val + 1 = n + 2 * k + 3))
                (abComp (H j'.val ((n + 1) + 2 * (k - j'.val) + 1))
                  (abComp (N.B ((n + 1) + 2 * (k - j'.val))) (u (k - j'.val) (n + 1))))))) := by
      rw [← abFinSum_add, ← abFinSum_add, ← abFinSum_add]
      apply abFinSum_ext; intro j'
      have hsub : k + 1 - (j'.val + 1) = k - j'.val := by omega
      let m := n + 2 * (k - j'.val)
      have hm1 : m + 1 = (n + 1) + 2 * (k - j'.val) := (Nat.add_right_comm n 1 (2 * (k - j'.val))).symm
      have hm2 : m + 2 * j'.val + 3 = n + 2 * k + 3 := by omega
      have haux : ∀ {r : Nat} (hr : r = k - j'.val)
          (h0 : ((n + 1) + 2 * r) + 2 * (j'.val + 1) = n + 2 * k + 3),
          abComp (abCast (F := P.obj) h0)
            (abComp (abSub (f (j'.val + 1) ((n + 1) + 2 * r)) (g (j'.val + 1) ((n + 1) + 2 * r))) (u r (n + 1))) =
          abAdd
            (abAdd
              (abComp (P.b (n + 2 * k + 3))
                (abComp (abCast (F := P.obj) (by omega : ((n + 1) + 2 * (k - j'.val)) + 2 * (j'.val + 1) + 1 = (n + 2 * k + 3) + 1))
                  (abComp (H (j'.val + 1) ((n + 1) + 2 * (k - j'.val))) (u (k - j'.val) (n + 1)))))
              (abComp (abCast (F := P.obj) (by omega : m + 2 * (j'.val + 1) + 1 = n + 2 * k + 3))
                (abComp (H (j'.val + 1) m)
                  (abComp (N.b m)
                    (abComp (abCast (F := N.obj) (Nat.add_right_comm n 1 (2 * (k - j'.val))))
                      (u (k - j'.val) (n + 1)))))))
            (abAdd
              (abComp (abCast (F := P.obj) (by omega : ((n + 1) + 2 * (k - j'.val)) + 2 * j'.val + 1 + 1 = n + 2 * k + 3))
                (abComp (P.B (((n + 1) + 2 * (k - j'.val)) + 2 * j'.val + 1))
                  (abComp (H j'.val ((n + 1) + 2 * (k - j'.val))) (u (k - j'.val) (n + 1)))))
              (abComp (abCast (F := P.obj) (by omega : ((n + 1) + 2 * (k - j'.val) + 1) + 2 * j'.val + 1 = n + 2 * k + 3))
                (abComp (H j'.val ((n + 1) + 2 * (k - j'.val) + 1))
                  (abComp (N.B ((n + 1) + 2 * (k - j'.val))) (u (k - j'.val) (n + 1)))))) := by
        intro r hr h0; subst hr
        have hcore : ∀ {s : Nat} (u0 : AbHom (M.obj (n + 1)) (N.obj s)) (hs : m + 1 = s)
            (h_all : s + 2 * (j'.val + 1) = n + 2 * k + 3)
            (h_nb : s = m + 1)
            (h_b : s + 2 * (j'.val + 1) + 1 = (n + 2 * k + 3) + 1)
            (h_B1 : s + 2 * j'.val + 1 + 1 = n + 2 * k + 3)
            (h_B2 : (s + 1) + 2 * j'.val + 1 = n + 2 * k + 3),
            abComp (abCast (F := P.obj) h_all) (abComp (abSub (f (j'.val + 1) s) (g (j'.val + 1) s)) u0) =
            abAdd
              (abAdd
                (abComp (P.b (n + 2 * k + 3)) (abComp (abCast (F := P.obj) h_b) (abComp (H (j'.val + 1) s) u0)))
                (abComp (abCast (F := P.obj) (by omega : m + 2 * (j'.val + 1) + 1 = n + 2 * k + 3))
                  (abComp (H (j'.val + 1) m) (abComp (N.b m) (abComp (abCast (F := N.obj) h_nb) u0)))))
              (abAdd
                (abComp (abCast (F := P.obj) h_B1) (abComp (P.B (s + 2 * j'.val + 1)) (abComp (H j'.val s) u0)))
                (abComp (abCast (F := P.obj) h_B2) (abComp (H j'.val (s + 1)) (abComp (N.B s) u0)))) := by
          intro s u0 hs h_all h_nb h_b h_B1 h_B2; subst hs
          have hcast_split : abCast (F := P.obj) h_all =
              abComp (abCast (F := P.obj) hm2)
                (abCast (F := P.obj) ((Nat.add_right_comm m 1 (2 * (j'.val + 1))).trans rfl)) := by
            rw [abCast_nat_comp]
          rw [hcast_split, abComp_assoc (abCast (F := P.obj) hm2),
            ← abComp_assoc (abCast (F := P.obj) ((Nat.add_right_comm m 1 (2 * (j'.val + 1))).trans rfl))]
          have hh := hH.2.2.2 j'.val m
          dsimp only at hh
          rw [hh, abAdd_comp, abAdd_comp, abAdd_comp, abComp_add, abComp_add, abComp_add]
          congr 1
          · congr 1
            rw [abComp_assoc, abComp_assoc, ← abComp_assoc (abCast (F := P.obj) hm2),
              abCast_natural P.b hm2, abComp_assoc, ← abComp_assoc (abCast (F := P.obj) (congrArg (· + 1) hm2)),
              abCast_nat_comp]
          · congr 1
            rw [abComp_assoc, abComp_assoc, ← abComp_assoc (abCast (F := P.obj) hm2), abCast_nat_comp]
        exact hcore (u (k - j'.val) (n + 1)) hm1 h0 hm1.symm _ _ _
      exact haux hsub _
    dsimp only [Fin.val_zero, Fin.val_succ]
    rw [hj0, htail]
    -- Split `j' = k` off the `H (j'+1) ∘ N.b ∘ u (k - j')` sum (since `k - k = 0` uses `hu.1 n`!),
    -- and combine `j = 0` with `j' : Fin k` to pair with `H j ∘ N.B ∘ u (k - j)` via `hu.2.2 (k - j) n`!
    have hpair :
        abAdd
          (abAdd
            (abComp (abCast (F := P.obj) (by omega : (n + 2 * (k + 1)) + 2 * 0 + 1 = n + 2 * k + 3))
              (abComp (H 0 (n + 2 * (k + 1)))
                (abComp (N.b (n + 2 * (k + 1)))
                  (abComp (abCast (F := N.obj) (Nat.add_right_comm n 1 (2 * (k + 1)))) (u (k + 1) (n + 1))))))
            (abFinSum (k + 1) (fun j' =>
              abComp (abCast (F := P.obj) (by omega : (n + 2 * (k - j'.val)) + 2 * (j'.val + 1) + 1 = n + 2 * k + 3))
                (abComp (H (j'.val + 1) (n + 2 * (k - j'.val)))
                  (abComp (N.b (n + 2 * (k - j'.val)))
                    (abComp (abCast (F := N.obj) (Nat.add_right_comm n 1 (2 * (k - j'.val))))
                      (u (k - j'.val) (n + 1))))))))
          (abFinSum (k + 1) (fun j' =>
            abComp (abCast (F := P.obj) (by omega : ((n + 1) + 2 * (k - j'.val) + 1) + 2 * j'.val + 1 = n + 2 * k + 3))
              (abComp (H j'.val ((n + 1) + 2 * (k - j'.val) + 1))
                (abComp (N.B ((n + 1) + 2 * (k - j'.val))) (u (k - j'.val) (n + 1)))))) =
        abAdd
          (abComp (abCast (F := P.obj) (rfl : n + 2 * (k + 1) + 1 = n + 2 * k + 3))
            (abComp (seriesCompHomMap H u (k + 1) n) (M.b n)))
          (abComp (abCast (F := P.obj) (congrArg (· + 1) (Nat.add_right_comm n 2 (2 * k))))
            (abComp (seriesCompHomMap H u k (n + 2)) (M.B (n + 1)))) := by
      -- Split `abFinSum (k + 1)` on LHS at last term `j' = k`
      change abAdd (abAdd _ (abAdd (abFinSum k _) _)) _ = _
      -- Merge `j = 0` + `abFinSum k` into `abFinSum (k + 1)` indexed by `j : Fin (k + 1)`
      have hmerge :
          abAdd
            (abComp (abCast (F := P.obj) (by omega : (n + 2 * (k + 1)) + 2 * 0 + 1 = n + 2 * k + 3))
              (abComp (H 0 (n + 2 * (k + 1)))
                (abComp (N.b (n + 2 * (k + 1)))
                  (abComp (abCast (F := N.obj) (Nat.add_right_comm n 1 (2 * (k + 1)))) (u (k + 1) (n + 1))))))
            (abFinSum k (fun j' : Fin k =>
              abComp (abCast (F := P.obj) (by omega : (n + 2 * (k - j'.val)) + 2 * (j'.val + 1) + 1 = n + 2 * k + 3))
                (abComp (H (j'.val + 1) (n + 2 * (k - j'.val)))
                  (abComp (N.b (n + 2 * (k - j'.val)))
                    (abComp (abCast (F := N.obj) (Nat.add_right_comm n 1 (2 * (k - j'.val))))
                      (u (k - j'.val) (n + 1))))))) =
          abFinSum (k + 1) (fun j =>
            abComp (abCast (F := P.obj) (by omega : (n + 2 * (k - j.val + 1)) + 2 * j.val + 1 = n + 2 * k + 3))
              (abComp (H j.val (n + 2 * (k - j.val + 1)))
                (abComp (N.b (n + 2 * (k - j.val + 1)))
                  (abComp (abCast (F := N.obj) (Nat.add_right_comm n 1 (2 * (k - j.val + 1))))
                    (u (k - j.val + 1) (n + 1)))))) := by
        rw [abFinSum_succ_first]
        congr 1
        apply abFinSum_ext; intro j'
        dsimp only [Fin.val_succ]
        have hsub : k - (j'.val + 1) + 1 = k - j'.val := by omega
        have haux : ∀ {r : Nat} (hr : r = k - j'.val)
            (h1 : (n + 2 * r) + 2 * (j'.val + 1) + 1 = n + 2 * k + 3),
            abComp (abCast (F := P.obj) (by omega : (n + 2 * (k - j'.val)) + 2 * (j'.val + 1) + 1 = n + 2 * k + 3))
              (abComp (H (j'.val + 1) (n + 2 * (k - j'.val)))
                (abComp (N.b (n + 2 * (k - j'.val)))
                  (abComp (abCast (F := N.obj) (Nat.add_right_comm n 1 (2 * (k - j'.val))))
                    (u (k - j'.val) (n + 1))))) =
            abComp (abCast (F := P.obj) h1)
              (abComp (H (j'.val + 1) (n + 2 * r))
                (abComp (N.b (n + 2 * r))
                  (abComp (abCast (F := N.obj) (Nat.add_right_comm n 1 (2 * r))) (u r (n + 1))))) := by
          intro r hr h1; subst hr; rfl
        exact haux hsub _
      -- Last term `j' = k`: uses `hu.1 n`
      have hlast_b :
          abComp (abCast (F := P.obj) (by omega : (n + 2 * (k - k)) + 2 * (k + 1) + 1 = n + 2 * k + 3))
            (abComp (H (k + 1) (n + 2 * (k - k)))
              (abComp (N.b (n + 2 * (k - k)))
                (abComp (abCast (F := N.obj) (Nat.add_right_comm n 1 (2 * (k - k))))
                  (u (k - k) (n + 1))))) =
          abComp (abCast (F := P.obj) (by omega : (n + 2 * 0) + 2 * (k + 1) + 1 = n + 2 * k + 3))
            (abComp (H (k + 1) n) (abComp (u 0 n) (M.b n))) := by
        have hsub : k - k = 0 := Nat.sub_self k
        have haux : ∀ {r : Nat} (hr : r = 0) (hc : (n + 2 * r) + 2 * (k + 1) + 1 = n + 2 * k + 3),
            abComp (abCast (F := P.obj) hc)
              (abComp (H (k + 1) (n + 2 * r))
                (abComp (N.b (n + 2 * r))
                  (abComp (abCast (F := N.obj) (Nat.add_right_comm n 1 (2 * r))) (u r (n + 1))))) =
            abComp (abCast (F := P.obj) (by omega : (n + 2 * 0) + 2 * (k + 1) + 1 = n + 2 * k + 3))
              (abComp (H (k + 1) n) (abComp (u 0 n) (M.b n))) := by
          intro r hr hc; subst hr
          change abComp (abCast (F := P.obj) hc) (abComp (H (k + 1) n) (abComp (N.b n) (abComp (abCast (F := N.obj) _) (u 0 (n + 1))))) = _
          rw [abCast_rfl, abId_comp, abCast_rfl, abId_comp, hu.1 n, abId_comp]
        exact haux hsub _
      -- Pair the two `Fin (k + 1)` sums via `hu.2.2 (k - j) n`
      have hsum_pair :
          abAdd
            (abFinSum (k + 1) (fun j =>
              abComp (abCast (F := P.obj) (by omega : (n + 2 * (k - j.val + 1)) + 2 * j.val + 1 = n + 2 * k + 3))
                (abComp (H j.val (n + 2 * (k - j.val + 1)))
                  (abComp (N.b (n + 2 * (k - j.val + 1)))
                    (abComp (abCast (F := N.obj) (Nat.add_right_comm n 1 (2 * (k - j.val + 1))))
                      (u (k - j.val + 1) (n + 1)))))))
            (abFinSum (k + 1) (fun j =>
              abComp (abCast (F := P.obj) (by omega : ((n + 1) + 2 * (k - j.val) + 1) + 2 * j.val + 1 = n + 2 * k + 3))
                (abComp (H j.val ((n + 1) + 2 * (k - j.val) + 1))
                  (abComp (N.B ((n + 1) + 2 * (k - j.val))) (u (k - j.val) (n + 1)))))) =
          abAdd
            (abFinSum (k + 1) (fun j =>
              abComp (abCast (F := P.obj) (by omega : (n + 2 * (k - j.val + 1)) + 2 * j.val + 1 = n + 2 * k + 3))
                (abComp (H j.val (n + 2 * (k - j.val + 1))) (abComp (u (k - j.val + 1) n) (M.b n)))))
            (abFinSum (k + 1) (fun j =>
              abComp (abCast (F := P.obj) (by omega : ((n + 2) + 2 * (k - j.val)) + 2 * j.val + 1 = n + 2 * k + 3))
                (abComp (H j.val ((n + 2) + 2 * (k - j.val))) (abComp (u (k - j.val) (n + 2)) (M.B (n + 1)))))) := by
        rw [← abFinSum_add, ← abFinSum_add]
        apply abFinSum_ext; intro j
        have hB_shift :
            abComp (abCast (F := P.obj) (by omega : ((n + 1) + 2 * (k - j.val) + 1) + 2 * j.val + 1 = n + 2 * k + 3))
              (abComp (H j.val ((n + 1) + 2 * (k - j.val) + 1)) (abComp (N.B ((n + 1) + 2 * (k - j.val))) (u (k - j.val) (n + 1)))) =
            abComp (abCast (F := P.obj) (by omega : (n + 2 * (k - j.val + 1)) + 2 * j.val + 1 = n + 2 * k + 3))
              (abComp (H j.val (n + 2 * (k - j.val + 1)))
                (abComp (abCast (F := N.obj) (congrArg (· + 1) (Nat.add_right_comm n 1 (2 * (k - j.val)))))
                  (abComp (N.B ((n + 1) + 2 * (k - j.val))) (u (k - j.val) (n + 1))))) := by
          have hstep : ∀ {m : Nat} (hm : m = n + 2 * (k - j.val + 1))
              (h1 : m + 2 * j.val + 1 = n + 2 * k + 3)
              (h2 : (n + 2 * (k - j.val + 1)) + 2 * j.val + 1 = n + 2 * k + 3),
              abComp (abCast (F := P.obj) h1) (H j.val m) =
              abComp (abCast (F := P.obj) h2) (abComp (H j.val (n + 2 * (k - j.val + 1))) (abCast (F := N.obj) hm)) := by
            intro m hm h1 h2; subst hm; rw [abCast_rfl, abComp_id]
          rw [← abComp_assoc (abCast (F := P.obj) _),
            hstep (congrArg (· + 1) (Nat.add_right_comm n 1 (2 * (k - j.val)))) _ _,
            abComp_assoc, abComp_assoc]
        rw [hB_shift, ← abComp_add, ← abComp_add]
        have hu_eq :
            abAdd
              (abComp (N.b (n + 2 * (k - j.val + 1)))
                (abComp (abCast (F := N.obj) (Nat.add_right_comm n 1 (2 * (k - j.val + 1)))) (u (k - j.val + 1) (n + 1))))
              (abComp (abCast (F := N.obj) (congrArg (· + 1) (Nat.add_right_comm n 1 (2 * (k - j.val)))))
                (abComp (N.B ((n + 1) + 2 * (k - j.val))) (u (k - j.val) (n + 1)))) =
            abAdd
              (abComp (u (k - j.val + 1) n) (M.b n))
              (abComp (abCast (F := N.obj) (Nat.add_right_comm n 2 (2 * (k - j.val))))
                (abComp (u (k - j.val) (n + 2)) (M.B (n + 1)))) := by
          have h := hu.2.2 (k - j.val) n
          dsimp only at h
          unfold abSub at h
          have hmove : ∀ {X Y : Ab} (a b c d : AbHom X Y),
              abAdd a (abNeg b) = abAdd c (abNeg d) → abAdd a d = abAdd b c := by
            intro X Y a b c d h'
            apply AbHom.ext; intro x
            have hx := congrArg (fun q => q.toFun x) h'
            dsimp only [abAdd, abNeg] at hx ⊢
            have h1 := congrArg (fun t => Y.add (Y.add t (b.toFun x)) (d.toFun x)) hx
            rw [Y.add_assoc (a.toFun x), Y.neg_add_cancel, Y.add_zero] at h1
            rw [Y.add_assoc (c.toFun x), Y.add_comm (Y.neg (d.toFun x)) (b.toFun x),
              ← Y.add_assoc (c.toFun x) (b.toFun x), Y.add_assoc (Y.add (c.toFun x) (b.toFun x)),
              Y.neg_add_cancel, Y.add_zero, Y.add_comm (c.toFun x) (b.toFun x)] at h1
            exact h1
          exact hmove _ _ _ _ h
        rw [hu_eq, abComp_add, abComp_add]
        congr 1
        have hstep2 : ∀ {m : Nat} (hm : m = n + 2 * (k - j.val + 1))
            (h1 : (n + 2 * (k - j.val + 1)) + 2 * j.val + 1 = n + 2 * k + 3)
            (h2 : m + 2 * j.val + 1 = n + 2 * k + 3),
            abComp (abCast (F := P.obj) h1) (abComp (H j.val (n + 2 * (k - j.val + 1))) (abCast (F := N.obj) hm)) =
            abComp (abCast (F := P.obj) h2) (H j.val m) := by
          intro m hm h1 h2; subst hm; rw [abCast_rfl, abComp_id]
        rw [← abComp_assoc (H j.val _), ← abComp_assoc (abCast (F := P.obj) _),
          hstep2 (Nat.add_right_comm n 2 (2 * (k - j.val))) _ _, abComp_assoc]
      dsimp only [Fin.val_castSucc]
      rw [← abAdd_assoc (abComp (abCast (F := P.obj) _) _), hmerge, hlast_b,
        abAdd_assoc (abFinSum (k + 1) _), abAdd_comm (abComp (abCast (F := P.obj) _) _),
        ← abAdd_assoc (abFinSum (k + 1) _), hsum_pair]
      -- Match RHS
      rw [abAdd_assoc, abAdd_comm (abFinSum (k + 1) (fun j => abComp (abCast (F := P.obj) _) (abComp (H j.val ((n + 2) + 2 * (k - j.val))) _))),
        ← abAdd_assoc]
      congr 1
      · unfold seriesCompHomMap
        rw [abCast_rfl, abId_comp, abFinSum_comp]
        change abAdd (abFinSum (k + 1) _) _ = abAdd (abFinSum (k + 1) _) _
        congr 1
        · apply abFinSum_ext; intro j
          dsimp only [Fin.val_castSucc]
          have hsub : k + 1 - j.val = k - j.val + 1 := Nat.succ_sub (Nat.le_of_lt_succ j.isLt)
          have haux : ∀ {r : Nat} (hr : r = k - j.val + 1)
              (hc : (n + 2 * r) + 2 * j.val + 1 = n + 2 * (k + 1) + 1),
              abComp (abCast (F := P.obj) (by omega : (n + 2 * (k - j.val + 1)) + 2 * j.val + 1 = n + 2 * k + 3))
                (abComp (H j.val (n + 2 * (k - j.val + 1))) (abComp (u (k - j.val + 1) n) (M.b n))) =
              abComp (abComp (abCast (F := P.obj) hc) (abComp (H j.val (n + 2 * r)) (u r n))) (M.b n) := by
            intro r hr hc; subst hr; rw [abComp_assoc, abComp_assoc]
          exact haux hsub _
        · dsimp only
          have hsub : k + 1 - (k + 1) = 0 := Nat.sub_self (k + 1)
          have haux : ∀ {r : Nat} (hr : r = 0) (hc : (n + 2 * r) + 2 * (k + 1) + 1 = n + 2 * (k + 1) + 1),
              abComp (abCast (F := P.obj) (by omega : (n + 2 * 0) + 2 * (k + 1) + 1 = n + 2 * k + 3))
                (abComp (H (k + 1) n) (abComp (u 0 n) (M.b n))) =
              abComp (abComp (abCast (F := P.obj) hc) (abComp (H (k + 1) (n + 2 * r)) (u r n))) (M.b n) := by
            intro r hr hc; subst hr; rw [abComp_assoc, abComp_assoc]; rfl
          exact haux hsub _
      · unfold seriesCompHomMap
        rw [abFinSum_comp, abComp_finSum]
        apply abFinSum_ext; intro j
        rw [abComp_assoc (abCast (F := P.obj) _), ← abComp_assoc (abCast (F := P.obj) _) (abCast (F := P.obj) _),
          abCast_nat_comp, abComp_assoc]
    -- Merge `P.b` and `P.B` sums
    have hb_merge :
        abAdd
          (abComp (P.b (n + 2 * k + 3))
            (abComp (abCast (F := P.obj) (by omega : ((n + 1) + 2 * (k + 1)) + 2 * 0 + 1 = (n + 2 * k + 3) + 1))
              (abComp (H 0 ((n + 1) + 2 * (k + 1))) (u (k + 1) (n + 1)))))
          (abFinSum (k + 1) (fun j' =>
            abComp (P.b (n + 2 * k + 3))
              (abComp (abCast (F := P.obj) (by omega : ((n + 1) + 2 * (k - j'.val)) + 2 * (j'.val + 1) + 1 = (n + 2 * k + 3) + 1))
                (abComp (H (j'.val + 1) ((n + 1) + 2 * (k - j'.val))) (u (k - j'.val) (n + 1)))))) =
        abComp (P.b (n + 2 * k + 3))
          (abComp (abCast (F := P.obj) (congrArg (· + 1) ((Nat.add_right_comm n 1 (2 * (k + 1))).trans rfl)))
            (seriesCompHomMap H u (k + 1) (n + 1))) := by
      unfold seriesCompHomMap
      rw [abComp_finSum, abComp_finSum, abFinSum_succ_first (k + 1)]
      congr 1
      · apply abFinSum_ext; intro j'
        dsimp only [Fin.val_succ]
        have hsub : k + 1 - (j'.val + 1) = k - j'.val := by omega
        have haux : ∀ {r : Nat} (hr : r = k - j'.val)
            (h1 : ((n + 1) + 2 * r) + 2 * (j'.val + 1) + 1 = (n + 1) + 2 * (k + 1) + 1),
            abComp (P.b (n + 2 * k + 3))
              (abComp (abCast (F := P.obj) (by omega : ((n + 1) + 2 * (k - j'.val)) + 2 * (j'.val + 1) + 1 = (n + 2 * k + 3) + 1))
                (abComp (H (j'.val + 1) ((n + 1) + 2 * (k - j'.val))) (u (k - j'.val) (n + 1)))) =
            abComp (P.b (n + 2 * k + 3))
              (abComp (abCast (F := P.obj) (congrArg (· + 1) ((Nat.add_right_comm n 1 (2 * (k + 1))).trans rfl)))
                (abComp (abCast (F := P.obj) h1) (abComp (H (j'.val + 1) ((n + 1) + 2 * r)) (u r (n + 1))))) := by
          intro r hr h1; subst hr
          rw [← abComp_assoc (abCast (F := P.obj) _) (abCast (F := P.obj) _), abCast_nat_comp]
        exact haux hsub _
    have hB_merge :
        abFinSum (k + 1) (fun j' =>
          abComp (abCast (F := P.obj) (by omega : ((n + 1) + 2 * (k - j'.val)) + 2 * j'.val + 1 + 1 = n + 2 * k + 3))
            (abComp (P.B (((n + 1) + 2 * (k - j'.val)) + 2 * j'.val + 1))
              (abComp (H j'.val ((n + 1) + 2 * (k - j'.val))) (u (k - j'.val) (n + 1))))) =
        abComp (abCast (F := P.obj) (congrArg (· + 2) (Nat.add_right_comm n 1 (2 * k))))
          (abComp (P.B ((n + 1) + 2 * k + 1)) (seriesCompHomMap H u k (n + 1))) := by
      unfold seriesCompHomMap
      rw [abComp_finSum, abComp_finSum]
      apply abFinSum_ext; intro j'
      dsimp only
      have hB_nat : ∀ {a : Nat} (ha : a = (n + 1) + 2 * k + 1)
          (h1 : a + 1 = n + 2 * k + 3),
          abComp (abCast (F := P.obj) h1) (P.B a) =
          abComp (abCast (F := P.obj) (congrArg (· + 2) (Nat.add_right_comm n 1 (2 * k))))
            (abComp (P.B ((n + 1) + 2 * k + 1)) (abCast (F := P.obj) ha)) := by
        intro a ha h1; subst ha; rw [abCast_rfl, abComp_id]
      rw [← abComp_assoc (abCast (F := P.obj) _), hB_nat _ _, abComp_assoc, abComp_assoc]
    -- Combine `(A1 + B1) + ((A2 + B2) + (C + D)) = ((A1 + A2) + E1) + (C + E2)` where `(B1 + B2) + D = E1 + E2`!
    have hfin : ∀ {X Y : Ab} (A1 A2 B1 B2 C D E1 E2 : AbHom X Y),
        abAdd (abAdd B1 B2) D = abAdd E1 E2 →
        abAdd (abAdd A1 B1) (abAdd (abAdd A2 B2) (abAdd C D)) =
        abAdd (abAdd (abAdd A1 A2) E1) (abAdd C E2) := by
      intro X Y A1 A2 B1 B2 C D E1 E2 hE
      have h1 : abAdd (abAdd A1 B1) (abAdd (abAdd A2 B2) (abAdd C D)) =
          abAdd (abAdd (abAdd A1 A2) C) (abAdd (abAdd B1 B2) D) := by
        apply AbHom.ext; intro x; dsimp only [abAdd]
        rw [← Y.add_assoc (Y.add (A1.toFun x) (B1.toFun x)) (Y.add (A2.toFun x) (B2.toFun x)),
          Y.add_assoc (A1.toFun x) (B1.toFun x), ← Y.add_assoc (B1.toFun x) (A2.toFun x),
          Y.add_comm (B1.toFun x) (A2.toFun x), Y.add_assoc (A2.toFun x) (B1.toFun x),
          ← Y.add_assoc (A1.toFun x) (A2.toFun x), Y.add_assoc (Y.add (A1.toFun x) (A2.toFun x)),
          Y.add_comm (Y.add (B1.toFun x) (B2.toFun x)) (Y.add (C.toFun x) (D.toFun x)),
          Y.add_assoc (C.toFun x) (D.toFun x), Y.add_comm (D.toFun x),
          ← Y.add_assoc (Y.add (A1.toFun x) (A2.toFun x)) (C.toFun x)]
      rw [h1, hE]
      apply AbHom.ext; intro x; dsimp only [abAdd]
      rw [Y.add_assoc (Y.add (A1.toFun x) (A2.toFun x)),
        ← Y.add_assoc (C.toFun x) (E1.toFun x), Y.add_comm (C.toFun x) (E1.toFun x),
        Y.add_assoc (E1.toFun x) (C.toFun x), ← Y.add_assoc (Y.add (A1.toFun x) (A2.toFun x))]
    rw [← hb_merge, ← hB_merge]
    exact hfin _ _ _ _ _ _ _ _ hpair

-- Extra `seriesCompHomHom` & `seriesCompMapHom` algebraic lemmas for side conditions
private theorem seriesCompMapHom_sub_left {M N P : MixedComplex}
    (f g : SeriesMap N P) (H : SeriesHomotopy M N) (k n : Nat) :
    seriesCompMapHom (seriesSub f g) H k n =
      abSub (seriesCompMapHom f H k n) (seriesCompMapHom g H k n) := by
  unfold seriesCompMapHom seriesSub
  rw [← abFinSum_sub]
  apply abFinSum_ext; intro j; dsimp only
  rw [abSub_comp, abComp_sub]

private theorem seriesCompHomHom_homMap_left {M N P Q : MixedComplex}
    (H₁ : SeriesHomotopy P Q) (u : SeriesMap N P) (H₂ : SeriesHomotopy M N) (k n : Nat) :
    seriesCompHomHom (seriesCompHomMap H₁ u) H₂ k n =
      seriesCompHomHom H₁ (seriesCompMapHom u H₂) k n := by
  unfold seriesCompHomHom seriesCompHomMap seriesCompMapHom
  have hL :
      abFinSum (k + 1) (fun j =>
        abComp (abCast (F := Q.obj) (by omega : (n + 2 * (k - j.val) + 1) + 2 * j.val + 1 = n + 2 * k + 2))
          (abComp (abFinSum (j.val + 1) (fun i =>
            abComp (abCast (F := Q.obj) (by omega : ((n + 2 * (k - j.val) + 1) + 2 * (j.val - i.val)) + 2 * i.val + 1 = (n + 2 * (k - j.val) + 1) + 2 * j.val + 1))
              (abComp (H₁ i.val ((n + 2 * (k - j.val) + 1) + 2 * (j.val - i.val))) (u (j.val - i.val) (n + 2 * (k - j.val) + 1)))))
            (H₂ (k - j.val) n))) =
      abFinSum (k + 1) (fun j =>
        abFinSum (j.val + 1) (fun i =>
          abComp (abCast (F := Q.obj) (by omega : ((n + 2 * (k - j.val) + 1) + 2 * (j.val - i.val)) + 2 * i.val + 1 = n + 2 * k + 2))
            (abComp (H₁ i.val ((n + 2 * (k - j.val) + 1) + 2 * (j.val - i.val)))
              (abComp (u (j.val - i.val) (n + 2 * (k - j.val) + 1)) (H₂ (k - j.val) n))))) := by
    apply abFinSum_ext; intro j
    rw [abFinSum_comp, abComp_finSum]
    apply abFinSum_ext; intro i
    rw [abComp_assoc (abCast (F := Q.obj) _), ← abComp_assoc (abCast (F := Q.obj) _) (abCast (F := Q.obj) _),
      abCast_nat_comp, abComp_assoc]
  have hR :
      abFinSum (k + 1) (fun i =>
        abComp (abCast (F := Q.obj) (by omega : (n + 2 * (k - i.val) + 1) + 2 * i.val + 1 = n + 2 * k + 2))
          (abComp (H₁ i.val (n + 2 * (k - i.val) + 1))
            (abFinSum (k - i.val + 1) (fun r =>
              abComp (abCast (F := P.obj) (by omega : (n + 2 * (k - i.val - r.val) + 1) + 2 * r.val = n + 2 * (k - i.val) + 1))
                (abComp (u r.val (n + 2 * (k - i.val - r.val) + 1)) (H₂ (k - i.val - r.val) n)))))) =
      abFinSum (k + 1) (fun i =>
        abFinSum (k - i.val + 1) (fun r =>
          abComp (abCast (F := Q.obj) (by omega : ((n + 2 * (k - i.val - r.val) + 1) + 2 * r.val) + 2 * i.val + 1 = n + 2 * k + 2))
            (abComp (H₁ i.val ((n + 2 * (k - i.val - r.val) + 1) + 2 * r.val))
              (abComp (u r.val (n + 2 * (k - i.val - r.val) + 1)) (H₂ (k - i.val - r.val) n))))) := by
    apply abFinSum_ext; intro i
    rw [abComp_finSum, abComp_finSum]
    apply abFinSum_ext; intro r
    have hc : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (h1 : m₂ + 2 * i.val + 1 = n + 2 * k + 2)
        (h2 : m₁ + 2 * i.val + 1 = n + 2 * k + 2),
        abComp (abCast (F := Q.obj) h1) (abComp (H₁ i.val m₂) (abCast (F := P.obj) hm)) =
        abComp (abCast (F := Q.obj) h2) (H₁ i.val m₁) := by
      intro m₁ m₂ hm h1 h2; subst hm; rw [abCast_rfl, abComp_id]
    rw [← abComp_assoc (H₁ i.val _), ← abComp_assoc (abCast (F := Q.obj) _), hc _ _ _, abComp_assoc]
  dsimp only
  rw [hL, hR]
  symm
  refine (abFinSum_tri_swap k (fun a b hab =>
    abComp (abCast (F := Q.obj) (by omega : ((n + 2 * (k - a - b) + 1) + 2 * b) + 2 * a + 1 = n + 2 * k + 2))
      (abComp (H₁ a ((n + 2 * (k - a - b) + 1) + 2 * b))
        (abComp (u b (n + 2 * (k - a - b) + 1)) (H₂ (k - a - b) n))))).trans ?_
  apply abFinSum_ext; intro s
  apply abFinSum_ext; intro i
  have h1 : k - i.val - (s.val - i.val) = k - s.val := by omega
  have haux : ∀ {a : Nat} (ha : a = k - s.val)
      (hc1 : ((n + 2 * a + 1) + 2 * (s.val - i.val)) + 2 * i.val + 1 = n + 2 * k + 2)
      (hc2 : ((n + 2 * (k - s.val) + 1) + 2 * (s.val - i.val)) + 2 * i.val + 1 = n + 2 * k + 2),
      abComp (abCast (F := Q.obj) hc1)
        (abComp (H₁ i.val ((n + 2 * a + 1) + 2 * (s.val - i.val))) (abComp (u (s.val - i.val) (n + 2 * a + 1)) (H₂ a n))) =
      abComp (abCast (F := Q.obj) hc2)
        (abComp (H₁ i.val ((n + 2 * (k - s.val) + 1) + 2 * (s.val - i.val)))
          (abComp (u (s.val - i.val) (n + 2 * (k - s.val) + 1)) (H₂ (k - s.val) n))) := by
    intro a ha hc1 hc2; subst ha; rfl
  exact haux h1 _ _

private theorem seriesCompHomHom_homMap_right_zero {M N P Q : MixedComplex}
    (H₁ : SeriesHomotopy P Q) (H₂ : SeriesHomotopy N P) (u : SeriesMap M N)
    (h12 : ∀ k n, seriesCompHomHom H₁ H₂ k n = abZero (N.obj n) (Q.obj (n + 2 * k + 2)))
    (k n : Nat) :
    seriesCompHomHom H₁ (seriesCompHomMap H₂ u) k n = abZero (M.obj n) (Q.obj (n + 2 * k + 2)) := by
  unfold seriesCompHomHom seriesCompHomMap
  have hL :
      abFinSum (k + 1) (fun i =>
        abComp (abCast (F := Q.obj) (by omega : (n + 2 * (k - i.val) + 1) + 2 * i.val + 1 = n + 2 * k + 2))
          (abComp (H₁ i.val (n + 2 * (k - i.val) + 1))
            (abFinSum (k - i.val + 1) (fun r =>
              abComp (abCast (F := P.obj) (by omega : (n + 2 * (k - i.val - r.val)) + 2 * r.val + 1 = n + 2 * (k - i.val) + 1))
                (abComp (H₂ r.val (n + 2 * (k - i.val - r.val))) (u (k - i.val - r.val) n)))))) =
      abFinSum (k + 1) (fun j =>
        abComp (abCast (F := Q.obj) (by omega : (n + 2 * (k - j.val)) + 2 * j.val + 2 = n + 2 * k + 2))
          (abComp (seriesCompHomHom H₁ H₂ j.val (n + 2 * (k - j.val))) (u (k - j.val) n))) := by
    have h1 :
        abFinSum (k + 1) (fun i =>
          abComp (abCast (F := Q.obj) (by omega : (n + 2 * (k - i.val) + 1) + 2 * i.val + 1 = n + 2 * k + 2))
            (abComp (H₁ i.val (n + 2 * (k - i.val) + 1))
              (abFinSum (k - i.val + 1) (fun r =>
                abComp (abCast (F := P.obj) (by omega : (n + 2 * (k - i.val - r.val)) + 2 * r.val + 1 = n + 2 * (k - i.val) + 1))
                  (abComp (H₂ r.val (n + 2 * (k - i.val - r.val))) (u (k - i.val - r.val) n)))))) =
        abFinSum (k + 1) (fun i =>
          abFinSum (k - i.val + 1) (fun r =>
            abComp (abCast (F := Q.obj) (by omega : ((n + 2 * (k - i.val - r.val)) + 2 * r.val + 1) + 2 * i.val + 1 = n + 2 * k + 2))
              (abComp (H₁ i.val ((n + 2 * (k - i.val - r.val)) + 2 * r.val + 1))
                (abComp (H₂ r.val (n + 2 * (k - i.val - r.val))) (u (k - i.val - r.val) n))))) := by
      apply abFinSum_ext; intro i
      rw [abComp_finSum, abComp_finSum]
      apply abFinSum_ext; intro r
      have hc : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (h1 : m₂ + 2 * i.val + 1 = n + 2 * k + 2)
          (h2 : m₁ + 2 * i.val + 1 = n + 2 * k + 2),
          abComp (abCast (F := Q.obj) h1) (abComp (H₁ i.val m₂) (abCast (F := P.obj) hm)) =
          abComp (abCast (F := Q.obj) h2) (H₁ i.val m₁) := by
        intro m₁ m₂ hm h1 h2; subst hm; rw [abCast_rfl, abComp_id]
      rw [← abComp_assoc (H₁ i.val _), ← abComp_assoc (abCast (F := Q.obj) _), hc _ _ _, abComp_assoc]
    have h2 :
        abFinSum (k + 1) (fun j =>
          abComp (abCast (F := Q.obj) (by omega : (n + 2 * (k - j.val)) + 2 * j.val + 2 = n + 2 * k + 2))
            (abComp (seriesCompHomHom H₁ H₂ j.val (n + 2 * (k - j.val))) (u (k - j.val) n))) =
        abFinSum (k + 1) (fun j =>
          abFinSum (j.val + 1) (fun i =>
            abComp (abCast (F := Q.obj) (by omega : ((n + 2 * (k - j.val)) + 2 * (j.val - i.val) + 1) + 2 * i.val + 1 = n + 2 * k + 2))
              (abComp (H₁ i.val ((n + 2 * (k - j.val)) + 2 * (j.val - i.val) + 1))
                (abComp (H₂ (j.val - i.val) (n + 2 * (k - j.val))) (u (k - j.val) n))))) := by
      apply abFinSum_ext; intro j
      unfold seriesCompHomHom
      rw [abFinSum_comp, abComp_finSum]
      apply abFinSum_ext; intro i
      rw [abComp_assoc (abCast (F := Q.obj) _), ← abComp_assoc (abCast (F := Q.obj) _) (abCast (F := Q.obj) _),
        abCast_nat_comp, abComp_assoc]
    rw [h1, h2]
    refine (abFinSum_tri_swap k (fun a b hab =>
      abComp (abCast (F := Q.obj) (by omega : ((n + 2 * (k - a - b)) + 2 * b + 1) + 2 * a + 1 = n + 2 * k + 2))
        (abComp (H₁ a ((n + 2 * (k - a - b)) + 2 * b + 1))
          (abComp (H₂ b (n + 2 * (k - a - b))) (u (k - a - b) n))))).trans ?_
    apply abFinSum_ext; intro s
    apply abFinSum_ext; intro i
    have h1' : k - i.val - (s.val - i.val) = k - s.val := by omega
    have haux : ∀ {a : Nat} (ha' : a = k - s.val)
        (hc1 : ((n + 2 * a) + 2 * (s.val - i.val) + 1) + 2 * i.val + 1 = n + 2 * k + 2)
        (hc2 : ((n + 2 * (k - s.val)) + 2 * (s.val - i.val) + 1) + 2 * i.val + 1 = n + 2 * k + 2),
        abComp (abCast (F := Q.obj) hc1)
          (abComp (H₁ i.val ((n + 2 * a) + 2 * (s.val - i.val) + 1)) (abComp (H₂ (s.val - i.val) (n + 2 * a)) (u a n))) =
        abComp (abCast (F := Q.obj) hc2)
          (abComp (H₁ i.val ((n + 2 * (k - s.val)) + 2 * (s.val - i.val) + 1))
            (abComp (H₂ (s.val - i.val) (n + 2 * (k - s.val))) (u (k - s.val) n))) := by
      intro a ha' hc1 hc2; subst ha'; rfl
    exact haux h1' _ _
  dsimp only
  rw [hL]
  have hz : ∀ j : Fin (k + 1),
      abComp (abCast (F := Q.obj) (by omega : (n + 2 * (k - j.val)) + 2 * j.val + 2 = n + 2 * k + 2))
        (abComp (seriesCompHomHom H₁ H₂ j.val (n + 2 * (k - j.val))) (u (k - j.val) n)) =
      abZero (M.obj n) (Q.obj (n + 2 * k + 2)) := by
    intro j; rw [h12 j.val _, abZero_comp, abComp_zero]
  rw [abFinSum_ext hz, abFinSum_zero]

-- Pillar 3 main theorem (all 9 series-level properties of `(aw, H)`)
private theorem pillar3_cyclic_aw (M N : MixedComplex) (sdr : ChainSDR M N) (sh : SeriesMap N M)
    (hsh_mor : IsMixedMorphism sh) (hsh0 : ∀ n : Nat, sh 0 n = sdr.i n) :
    let Phi := seriesComp (bplRetract sdr) sh
    let phiInv := seriesInv Phi
    let aw := seriesComp phiInv (bplRetract sdr)
    let H := seriesCompHomMap (bplHomotopy sdr) (seriesSub (seriesId M) (seriesComp sh aw))
    IsMixedMorphism aw ∧
    (∀ n : Nat, aw 0 n = sdr.p n) ∧
    seriesComp aw sh = seriesId N ∧
    IsMixedHomotopy (seriesId M) (seriesComp sh aw) H ∧
    (∀ k n : Nat, seriesCompMapHom aw H k n = abZero (M.obj n) (N.obj (n + 2 * k + 1))) ∧
    (∀ k n : Nat, seriesCompHomMap H sh k n = abZero (N.obj n) (M.obj (n + 2 * k + 1))) ∧
    (∀ k n : Nat, seriesCompHomHom H H k n = abZero (M.obj n) (M.obj (n + 2 * k + 2))) ∧
    (∀ n : Nat,
      aw 1 n =
        abSub
          (abNeg (abComp (sdr.p (n + 2))
            (abComp (M.B (n + 1))
              (abComp (sdr.h n) (abSub (abId (M.obj n)) (abComp (sdr.i n) (sdr.p n)))))))
          (abComp (sdr.p (n + 2)) (abComp (sh 1 n) (sdr.p n)))) ∧
    ((∀ k n : Nat, sh (k + 1) n = abZero (N.obj n) (M.obj (n + 2 * (k + 1)))) →
      aw = bplRetract sdr) := by
  intro Phi phiInv aw H
  have hPhi0 : ∀ n : Nat, Phi 0 n = abId (N.obj n) := by
    intro n; dsimp only [Phi, seriesComp, bplRetract]
    change abAdd (abZero _ _) _ = _
    rw [abZero_add]; dsimp only
    change abComp (abCast (F := N.obj) _) (abComp (abSign 0 (abComp (sdr.p n) (abId (M.obj n)))) (sh 0 n)) = _
    rw [abCast_rfl, abId_comp, abSign_zero, abComp_id, hsh0 n, sdr.p_i n]
  have hPhi_right : seriesComp phiInv Phi = seriesId N := seriesInv_comp_right Phi hPhi0
  have hPhi_left : seriesComp Phi phiInv = seriesId N := seriesInv_comp_left Phi hPhi0
  have hsh_pert : IsPertMorphism (constPerturb N.B) (constPerturb M.B) sh :=
    (isPertMorphism_iff_isMixedMorphism sh).mpr hsh_mor
  have hbpl_pert : IsPertMorphism (constPerturb M.B) (bplPerturbDiff sdr) (bplRetract sdr) :=
    bplRetract_isPertMorphism sdr
  have hPhi_pert : IsPertMorphism (constPerturb N.B) (bplPerturbDiff sdr) Phi :=
    isPertMorphism_comp hbpl_pert hsh_pert
  have hphiInv_pert : IsPertMorphism (bplPerturbDiff sdr) (constPerturb N.B) phiInv :=
    isPertMorphism_inv hPhi0 hPhi_pert
  have haw_mor : IsMixedMorphism aw :=
    (isPertMorphism_iff_isMixedMorphism aw).mp (isPertMorphism_comp hphiInv_pert hbpl_pert)
  have haw0 : ∀ n : Nat, aw 0 n = sdr.p n := by
    intro n; dsimp only [aw, seriesComp, phiInv, bplRetract]
    change abAdd (abZero _ _) _ = _
    rw [abZero_add]; dsimp only
    change abComp (abCast (F := N.obj) _) (abComp (seriesInv Phi 0 n) (abSign 0 (abComp (sdr.p n) (abId (M.obj n))))) = _
    rw [abCast_rfl, abId_comp, seriesInv, abId_comp, abSign_zero, abComp_id]
  have haw_sh : seriesComp aw sh = seriesId N := by
    dsimp only [aw]
    rw [← seriesComp_assoc]
    exact hPhi_right
  have hbpl_u : seriesComp (bplRetract sdr) (seriesSub (seriesId M) (seriesComp sh aw)) = seriesZero M N := by
    rw [seriesComp_sub_right, seriesComp_id_right, seriesComp_assoc (bplRetract sdr) sh aw]
    change seriesSub (bplRetract sdr) (seriesComp Phi (seriesComp phiInv (bplRetract sdr))) = _
    rw [seriesComp_assoc Phi phiInv (bplRetract sdr), hPhi_left, seriesComp_id_left]
    funext k n; dsimp only [seriesSub, seriesZero]; unfold abSub; exact abAdd_neg_cancel _
  have hH_hom : IsMixedHomotopy (seriesId M) (seriesComp sh aw) H := by
    have hu_mor : IsMixedMorphism (seriesSub (seriesId M) (seriesComp sh aw)) :=
      isMixedMorphism_sub (isMixedMorphism_id M) (isMixedMorphism_comp hsh_mor haw_mor)
    have hcomp := isMixedHomotopy_comp_right (bplHomotopy_isMixedHomotopy sdr) hu_mor
    rw [seriesComp_id_left, ← seriesComp_assoc, hbpl_u, seriesComp_zero_right] at hcomp
    -- `hcomp : IsMixedHomotopy (seriesSub (seriesId M) (seriesComp sh aw)) (seriesZero M M) H`
    -- Since `abSub (abSub a b) 0 = abSub a b`, this is literally `IsMixedHomotopy (seriesId M) (seriesComp sh aw) H`!
    have hsub0 : ∀ k n, abSub (seriesSub (seriesId M) (seriesComp sh aw) k n) (seriesZero M M k n) =
        abSub (seriesId M k n) (seriesComp sh aw k n) := by
      intro k n; dsimp only [seriesSub, seriesZero]; unfold abSub; rw [abNeg_zero, abAdd_zero]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hsub0 0 0]; exact hcomp.1
    · intro n; rw [← hsub0 0 (n + 1)]; exact hcomp.2.1 n
    · intro k; rw [← hsub0 (k + 1) 0]; exact hcomp.2.2.1 k
    · intro k n; rw [← hsub0 (k + 1) (n + 1)]; exact hcomp.2.2.2 k n
  have haw_H : ∀ k n : Nat, seriesCompMapHom aw H k n = abZero (M.obj n) (N.obj (n + 2 * k + 1)) := by
    intro k n
    have h1 : seriesCompMapHom aw H = seriesCompHomMap (seriesCompMapHom aw (bplHomotopy sdr))
        (seriesSub (seriesId M) (seriesComp sh aw)) := by
      dsimp only [H]; exact seriesCompMapHom_homMap aw (bplHomotopy sdr) _
    have h2 : seriesCompMapHom aw (bplHomotopy sdr) =
        seriesCompMapHom phiInv (seriesCompMapHom (bplRetract sdr) (bplHomotopy sdr)) := by
      dsimp only [aw]; exact (seriesCompMapHom_assoc phiInv (bplRetract sdr) (bplHomotopy sdr)).symm
    have hbpl_h0 : seriesCompMapHom (bplRetract sdr) (bplHomotopy sdr) = seriesHomZero M N := by
      funext k' n'; exact bplRetract_comp_bplHomotopy sdr k' n'
    have h3 : seriesCompMapHom aw (bplHomotopy sdr) = seriesHomZero M N := by
      rw [h2, hbpl_h0, seriesCompMapHom_zero_right]
    rw [h1, h3, seriesCompHomMap_zero_left]; rfl
  have hH_sh : ∀ k n : Nat, seriesCompHomMap H sh k n = abZero (N.obj n) (M.obj (n + 2 * k + 1)) := by
    intro k n
    have h1 : seriesCompHomMap H sh =
        seriesCompHomMap (bplHomotopy sdr) (seriesComp (seriesSub (seriesId M) (seriesComp sh aw)) sh) := by
      dsimp only [H]; exact (seriesCompHomMap_assoc (bplHomotopy sdr) _ sh).symm
    have h2 : seriesComp (seriesSub (seriesId M) (seriesComp sh aw)) sh = seriesZero N M := by
      rw [seriesComp_sub_left, seriesComp_id_left, ← seriesComp_assoc, haw_sh, seriesComp_id_right]
      funext k' n'; dsimp only [seriesSub, seriesZero]; unfold abSub; exact abAdd_neg_cancel _
    rw [h1, h2, seriesCompHomMap_zero_right]; rfl
  have hH_H : ∀ k n : Nat, seriesCompHomHom H H k n = abZero (M.obj n) (M.obj (n + 2 * k + 2)) := by
    intro k n
    dsimp only [H]
    rw [seriesCompHomHom_homMap_left]
    have haw_H0 : seriesCompMapHom aw H = seriesHomZero M N := by
      funext k' n'; exact haw_H k' n'
    have huH : ∀ k' n', seriesCompMapHom (seriesSub (seriesId M) (seriesComp sh aw)) H k' n' = H k' n' := by
      intro k' n'
      rw [seriesCompMapHom_sub_left, seriesCompMapHom_id_left, ← seriesCompMapHom_assoc,
        haw_H0, seriesCompMapHom_zero_right]
      dsimp only [seriesHomZero]; unfold abSub; rw [abNeg_zero, abAdd_zero]
    have heq : seriesCompMapHom (seriesSub (seriesId M) (seriesComp sh aw)) H = H := by
      funext k' n'; exact huH k' n'
    rw [heq]
    exact seriesCompHomHom_homMap_right_zero (bplHomotopy sdr) (bplHomotopy sdr) _
      (bplHomotopy_comp_bplHomotopy sdr) k n
  have haw1 : ∀ n : Nat,
      aw 1 n =
        abSub
          (abNeg (abComp (sdr.p (n + 2))
            (abComp (M.B (n + 1))
              (abComp (sdr.h n) (abSub (abId (M.obj n)) (abComp (sdr.i n) (sdr.p n)))))))
          (abComp (sdr.p (n + 2)) (abComp (sh 1 n) (sdr.p n))) := by
    intro n
    -- Step 1: `Phi 1 n = sdr.p (n + 2) ∘ sh 1 n`
    have hPhi1 : Phi 1 n = abComp (sdr.p (n + 2)) (sh 1 n) := by
      dsimp only [Phi, seriesComp, bplRetract]
      change abAdd (abAdd (abZero _ _) _) _ = _
      rw [abZero_add]; dsimp only
      change abAdd
        (abComp (abCast (F := N.obj) _) (abComp (abSign 0 (abComp (sdr.p (n + 2)) (abId (M.obj (n + 2))))) (sh 1 n)))
        (abComp (abCast (F := N.obj) _) (abComp (abSign 1 (abComp (sdr.p (n + 2)) (bplBhIter sdr 1 n))) (sh 0 n))) = _
      rw [abCast_rfl, abId_comp, abId_comp, abSign_zero]
      dsimp only [bplBhIter]
      rw [abComp_id, abSign_comp, hsh0 n, abComp_assoc (sdr.p _), abComp_assoc (M.B _), abComp_id]
      change abAdd (abComp (sdr.p (n + 2)) (sh 1 n))
        (abSign 1 (abComp (sdr.p (n + 2)) (abComp (M.B (n + 1)) (abComp (sdr.h n) (sdr.i n))))) = _
      rw [sdr.h_i n, abComp_zero, abComp_zero, abSign_zero_hom, abAdd_zero]
    -- Step 2: `phiInv 1 n = - (sdr.p (n + 2) ∘ sh 1 n)`
    have hphiInv1 : phiInv 1 n = abNeg (abComp (sdr.p (n + 2)) (sh 1 n)) := by
      dsimp only [phiInv]
      rw [seriesInv]
      change abNeg (abAdd (abZero _ _) _) = _
      rw [abZero_add]; dsimp only
      rw [abCast_rfl, abId_comp, seriesInv, abId_comp, hPhi1]
    -- Step 3: `aw 1 n = bplRetract 1 n + phiInv 1 n ∘ sdr.p n`
    have haw1_raw : aw 1 n =
        abAdd (abNeg (abComp (sdr.p (n + 2)) (abComp (M.B (n + 1)) (sdr.h n))))
          (abNeg (abComp (sdr.p (n + 2)) (abComp (sh 1 n) (sdr.p n)))) := by
      dsimp only [aw, seriesComp]
      change abAdd (abAdd (abZero _ _) _) _ = _
      rw [abZero_add]; dsimp only
      change abAdd
        (abComp (abCast (F := N.obj) _) (abComp (phiInv 0 (n + 2)) (bplRetract sdr 1 n)))
        (abComp (abCast (F := N.obj) _) (abComp (phiInv 1 n) (bplRetract sdr 0 n))) = _
      rw [abCast_rfl, abId_comp, abId_comp]
      rw [hphiInv1]
      dsimp only [phiInv]; rw [seriesInv, abId_comp]
      dsimp only [bplRetract, bplBhIter]
      rw [abSign_zero, abComp_id, abComp_id, abSign_succ, abSign_zero, abNeg_comp, abComp_assoc]; rfl
    rw [haw1_raw]
    unfold abSub
    congr 1; congr 1
    rw [abComp_add, abComp_neg, abComp_id, ← abComp_assoc (sdr.h n), sdr.h_i n, abZero_comp, abNeg_zero, abAdd_zero]
  have hcollapse : (∀ k n : Nat, sh (k + 1) n = abZero (N.obj n) (M.obj (n + 2 * (k + 1)))) →
      aw = bplRetract sdr := by
    intro hsh_strict
    have hPhi_id : Phi = seriesId N := by
      funext k n
      cases k with
      | zero => exact hPhi0 n
      | succ k =>
        dsimp only [Phi, seriesComp, seriesId]
        have hz : ∀ j : Fin (k + 2),
            abComp (abCast (F := N.obj) (by omega : (n + 2 * (k + 1 - j.val)) + 2 * j.val = n + 2 * (k + 1)))
              (abComp (bplRetract sdr j.val (n + 2 * (k + 1 - j.val))) (sh (k + 1 - j.val) n)) =
            abZero (N.obj n) (N.obj (n + 2 * (k + 1))) := by
          intro j
          by_cases hkj : k + 1 - j.val = 0
          · have hj_eq : j.val = k + 1 := by omega
            have haux : ∀ {a b : Nat} (ha : a = 0) (hb : b = k + 1)
                (hc : (n + 2 * a) + 2 * b = n + 2 * (k + 1)),
                abComp (abCast (F := N.obj) hc) (abComp (bplRetract sdr b (n + 2 * a)) (sh a n)) =
                abZero (N.obj n) (N.obj (n + 2 * (k + 1))) := by
              intro a b ha hb hc; subst ha; subst hb
              dsimp only [bplRetract]
              rw [hsh0 n, abSign_comp, abComp_assoc (sdr.p _)]
              change abComp (abCast (F := N.obj) hc)
                (abSign (k + 1) (abComp (sdr.p (n + 2 * (k + 1))) (abComp (bplBhIter sdr (k + 1) n) (sdr.i n)))) = _
              rw [bplBhIter_succ_comp_i sdr k n, abComp_zero, abSign_zero_hom, abComp_zero]
            exact haux hkj hj_eq _
          · have hd : k + 1 - j.val = (k + 1 - j.val - 1) + 1 := by omega
            have haux : ∀ {a : Nat} (ha : a = (k + 1 - j.val - 1) + 1)
                (hc : (n + 2 * a) + 2 * j.val = n + 2 * (k + 1)),
                abComp (abCast (F := N.obj) hc) (abComp (bplRetract sdr j.val (n + 2 * a)) (sh a n)) =
                abZero (N.obj n) (N.obj (n + 2 * (k + 1))) := by
              intro a ha hc; subst ha
              rw [hsh_strict _ n, abComp_zero, abComp_zero]
            exact haux hd _
        rw [abFinSum_ext hz, abFinSum_zero]
    have hphiInv_id : phiInv = seriesId N := by
      have h := hPhi_right
      rw [hPhi_id, seriesComp_id_right] at h
      exact h
    dsimp only [aw]
    rw [hphiInv_id, seriesComp_id_left]
  exact ⟨haw_mor, haw0, haw_sh, hH_hom, haw_H, hH_sh, hH_H, haw1, hcollapse⟩

-- ============================================================================
-- Section 5: Pillar 4 — Negative Cyclic Complex `CC⁻` Functoriality & SDR
-- ============================================================================

private theorem abElemFinSum_ext {A : Ab} {m : Nat} {f g : Fin m → A.carrier}
    (h : ∀ i : Fin m, f i = g i) : abElemFinSum m f = abElemFinSum m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp only [abElemFinSum]
    rw [ih (fun i => h i.castSucc), h ⟨m, Nat.lt_succ_self m⟩]

private theorem abElemFinSum_zero {A : Ab} (m : Nat) :
    abElemFinSum m (fun _ => A.zero) = A.zero := by
  induction m with
  | zero => rfl
  | succ m ih => dsimp only [abElemFinSum]; rw [ih, A.add_zero]

private theorem abElemFinSum_add {A : Ab} (m : Nat) (f g : Fin m → A.carrier) :
    abElemFinSum m (fun i => A.add (f i) (g i)) = A.add (abElemFinSum m f) (abElemFinSum m g) := by
  induction m with
  | zero => dsimp only [abElemFinSum]; rw [A.add_zero]
  | succ m ih =>
    dsimp only [abElemFinSum]
    rw [ih]
    rw [A.add_assoc, ← A.add_assoc (abElemFinSum m (fun i => g i.castSucc)),
      A.add_comm (abElemFinSum m (fun i => g i.castSucc)), A.add_assoc, ← A.add_assoc]

private theorem abElemFinSum_neg {A : Ab} (m : Nat) (f : Fin m → A.carrier) :
    abElemFinSum m (fun i => A.neg (f i)) = A.neg (abElemFinSum m f) := by
  induction m with
  | zero =>
    dsimp only [abElemFinSum]
    exact ((abNeg (abId A)).map_zero).symm
  | succ m ih =>
    dsimp only [abElemFinSum]
    rw [ih]
    exact ((abNeg (abId A)).map_add _ _).symm

private theorem abElemFinSum_map {A B : Ab} (h : AbHom A B) (m : Nat) (f : Fin m → A.carrier) :
    h.toFun (abElemFinSum m f) = abElemFinSum m (fun i => h.toFun (f i)) := by
  induction m with
  | zero => exact h.map_zero
  | succ m ih =>
    dsimp only [abElemFinSum]
    rw [h.map_add, ih]

private theorem abElemFinSum_succ_first {A : Ab} (m : Nat) (f : Fin (m + 1) → A.carrier) :
    abElemFinSum (m + 1) f =
      A.add (f ⟨0, Nat.zero_lt_succ m⟩) (abElemFinSum m (fun i => f i.succ)) := by
  induction m with
  | zero =>
    dsimp only [abElemFinSum]
    rw [A.zero_add, A.add_zero]
  | succ m ih =>
    change A.add (abElemFinSum (m + 1) (fun i => f i.castSucc)) (f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) = _
    rw [ih (fun i => f i.castSucc), A.add_assoc]
    rfl

private theorem abFinSum_apply {A B : Ab} (m : Nat) (f : Fin m → AbHom A B) (x : A.carrier) :
    (abFinSum m f).toFun x = abElemFinSum m (fun i => (f i).toFun x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp only [abFinSum, abElemFinSum, abAdd]
    rw [ih]

private theorem abElemFinSum_tri_swap {A : Ab} (k : Nat)
    (F : (a b : Nat) → a + b ≤ k → A.carrier) :
    abElemFinSum (k + 1) (fun j =>
      abElemFinSum (k - j.val + 1) (fun r => F j.val r.val (by omega))) =
    abElemFinSum (k + 1) (fun s =>
      abElemFinSum (s.val + 1) (fun j => F j.val (s.val - j.val) (by omega))) := by
  induction k with
  | zero =>
    change A.add A.zero (A.add A.zero (F 0 0 _)) = A.add A.zero (A.add A.zero (F 0 0 _))
    rfl
  | succ k ih =>
    change A.add
      (abElemFinSum (k + 1) (fun j =>
        abElemFinSum (k + 1 - j.val + 1) (fun r => F j.val r.val (by omega))))
      (abElemFinSum (k + 1 - (k + 1) + 1) (fun r => F (k + 1) r.val (by omega))) =
    A.add
      (abElemFinSum (k + 1) (fun s =>
        abElemFinSum (s.val + 1) (fun j => F j.val (s.val - j.val) (by omega))))
      (abElemFinSum (k + 2) (fun j => F j.val (k + 1 - j.val) (by omega)))
    have hsplit :
        abElemFinSum (k + 1) (fun j =>
          abElemFinSum (k + 1 - j.val + 1) (fun r => F j.val r.val (by omega))) =
        A.add
          (abElemFinSum (k + 1) (fun j =>
            abElemFinSum (k - j.val + 1) (fun r => F j.val r.val (by omega))))
          (abElemFinSum (k + 1) (fun j => F j.val (k + 1 - j.val) (by omega))) := by
      rw [← abElemFinSum_add]
      apply abElemFinSum_ext; intro j
      have hlen : k + 1 - j.val = (k - j.val) + 1 := by omega
      have haux : ∀ {m : Nat} (hm : m = k - j.val) (hbound : j.val + (m + 1) ≤ k + 1),
          abElemFinSum ((m + 1) + 1) (fun r => F j.val r.val (by omega)) =
          A.add (abElemFinSum (k - j.val + 1) (fun r => F j.val r.val (by omega)))
            (F j.val (k + 1 - j.val) (by omega)) := by
        intro m hm hbound; subst hm
        dsimp only [abElemFinSum]
        congr 1
        have heq : k - j.val + 1 = k + 1 - j.val := by omega
        have hF : ∀ {c : Nat} (hc : c = k + 1 - j.val) (hb : j.val + c ≤ k + 1),
            F j.val c hb = F j.val (k + 1 - j.val) (by omega) := by
          intro c hc hb; subst hc; rfl
        exact hF heq _
      have hwrap : ∀ {t : Nat} (ht : t = (k - j.val) + 1) (hb : j.val + t ≤ k + 1),
          abElemFinSum (t + 1) (fun r => F j.val r.val (by omega)) =
          A.add (abElemFinSum (k - j.val + 1) (fun r => F j.val r.val (by omega)))
            (F j.val (k + 1 - j.val) (by omega)) := by
        intro t ht hb; subst ht; exact haux rfl hb
      exact hwrap hlen (by omega)
    have hlast :
        abElemFinSum (k + 1 - (k + 1) + 1) (fun r => F (k + 1) r.val (by omega)) =
        F (k + 1) (k + 1 - (k + 1)) (by omega) := by
      have hsub : k + 1 - (k + 1) = 0 := Nat.sub_self (k + 1)
      have haux : ∀ {t : Nat} (ht : t = 0) (hb : (k + 1) + t ≤ k + 1),
          abElemFinSum (t + 1) (fun r => F (k + 1) r.val (by omega)) = F (k + 1) t hb := by
        intro t ht hb; subst ht; dsimp only [abElemFinSum]; rw [A.zero_add]
      exact haux hsub _
    rw [hsplit, hlast, A.add_assoc, ih (fun a b hab => F a b (by omega))]
    rfl

private theorem negCyclicMap_id {M : MixedComplex} (n : Nat) (x : NegCyclicChain M n) :
    negCyclicMap (seriesId M) n x = x := by
  funext k
  dsimp only [negCyclicMap]
  rw [abElemFinSum_succ_first]
  have hz : abElemFinSum k (fun i =>
      (abCast (F := M.obj) (by omega : n + 2 * (k - i.succ.val) + 2 * i.succ.val = n + 2 * k)).toFun
        ((seriesId M i.succ.val (n + 2 * (k - i.succ.val))).toFun (x (k - i.succ.val)))) =
      (M.obj (n + 2 * k)).zero := by
    have h0 : ∀ i : Fin k,
        (abCast (F := M.obj) (by omega : n + 2 * (k - i.succ.val) + 2 * i.succ.val = n + 2 * k)).toFun
          ((seriesId M i.succ.val (n + 2 * (k - i.succ.val))).toFun (x (k - i.succ.val))) =
        (M.obj (n + 2 * k)).zero := by
      intro i
      dsimp only [Fin.val_succ, seriesId, abZero]
      exact (abCast (F := M.obj) _).map_zero
    rw [abElemFinSum_ext h0, abElemFinSum_zero]
  rw [hz, (M.obj (n + 2 * k)).add_zero]
  dsimp only [Fin.val_zero, Nat.sub_zero, seriesId]
  rw [abCast_rfl]; rfl

private theorem negCyclicMap_comp {M N P : MixedComplex}
    (g : SeriesMap N P) (f : SeriesMap M N) (n : Nat) (x : NegCyclicChain M n) :
    negCyclicMap g n (negCyclicMap f n x) = negCyclicMap (seriesComp g f) n x := by
  funext k
  dsimp only [negCyclicMap]
  have hL :
      abElemFinSum (k + 1) (fun j =>
        (abCast (F := P.obj) (by omega : n + 2 * (k - j.val) + 2 * j.val = n + 2 * k)).toFun
          ((g j.val (n + 2 * (k - j.val))).toFun
            (abElemFinSum (k - j.val + 1) (fun r =>
              (abCast (F := N.obj) (by omega : n + 2 * (k - j.val - r.val) + 2 * r.val = n + 2 * (k - j.val))).toFun
                ((f r.val (n + 2 * (k - j.val - r.val))).toFun (x (k - j.val - r.val))))))) =
      abElemFinSum (k + 1) (fun j =>
        abElemFinSum (k - j.val + 1) (fun r =>
          (abCast (F := P.obj) (by omega : (n + 2 * (k - j.val - r.val) + 2 * r.val) + 2 * j.val = n + 2 * k)).toFun
            ((g j.val (n + 2 * (k - j.val - r.val) + 2 * r.val)).toFun
              ((f r.val (n + 2 * (k - j.val - r.val))).toFun (x (k - j.val - r.val)))))) := by
    apply abElemFinSum_ext; intro j
    rw [abElemFinSum_map, abElemFinSum_map]
    apply abElemFinSum_ext; intro r
    have hc : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (h1 : m₂ + 2 * j.val = n + 2 * k)
        (h2 : m₁ + 2 * j.val = n + 2 * k) (y : (N.obj m₁).carrier),
        (abCast (F := P.obj) h1).toFun ((g j.val m₂).toFun ((abCast (F := N.obj) hm).toFun y)) =
        (abCast (F := P.obj) h2).toFun ((g j.val m₁).toFun y) := by
      intro m₁ m₂ hm h1 h2 y; subst hm; rw [abCast_rfl]; rfl
    exact hc _ _ _ _
  have hR :
      abElemFinSum (k + 1) (fun s =>
        (abCast (F := P.obj) (by omega : n + 2 * (k - s.val) + 2 * s.val = n + 2 * k)).toFun
          ((seriesComp g f s.val (n + 2 * (k - s.val))).toFun (x (k - s.val)))) =
      abElemFinSum (k + 1) (fun s =>
        abElemFinSum (s.val + 1) (fun j =>
          (abCast (F := P.obj) (by omega : (n + 2 * (k - s.val) + 2 * (s.val - j.val)) + 2 * j.val = n + 2 * k)).toFun
            ((g j.val (n + 2 * (k - s.val) + 2 * (s.val - j.val))).toFun
              ((f (s.val - j.val) (n + 2 * (k - s.val))).toFun (x (k - s.val)))))) := by
    apply abElemFinSum_ext; intro s
    unfold seriesComp
    rw [abFinSum_apply, abElemFinSum_map]
    apply abElemFinSum_ext; intro j
    have hc : ∀ {m₁ m₂ m₃ : Nat} (h1 : m₁ = m₂) (h2 : m₂ = m₃) (y : (P.obj m₁).carrier),
        (abCast (F := P.obj) h2).toFun ((abCast (F := P.obj) h1).toFun y) =
        (abCast (F := P.obj) (h1.trans h2)).toFun y := by
      intro m₁ m₂ m₃ h1 h2 y; subst h1; subst h2; rfl
    exact hc _ _ _
  rw [hL, hR]
  refine (abElemFinSum_tri_swap k (fun a b hab =>
    (abCast (F := P.obj) (by omega : (n + 2 * (k - a - b) + 2 * b) + 2 * a = n + 2 * k)).toFun
      ((g a (n + 2 * (k - a - b) + 2 * b)).toFun
        ((f b (n + 2 * (k - a - b))).toFun (x (k - a - b)))))).trans ?_
  apply abElemFinSum_ext; intro s
  apply abElemFinSum_ext; intro j
  have h1 : k - j.val - (s.val - j.val) = k - s.val := by omega
  have haux : ∀ {a : Nat} (ha : a = k - s.val)
      (hc1 : (n + 2 * a + 2 * (s.val - j.val)) + 2 * j.val = n + 2 * k)
      (hc2 : (n + 2 * (k - s.val) + 2 * (s.val - j.val)) + 2 * j.val = n + 2 * k),
      (abCast (F := P.obj) hc1).toFun
        ((g j.val (n + 2 * a + 2 * (s.val - j.val))).toFun ((f (s.val - j.val) (n + 2 * a)).toFun (x a))) =
      (abCast (F := P.obj) hc2).toFun
        ((g j.val (n + 2 * (k - s.val) + 2 * (s.val - j.val))).toFun
          ((f (s.val - j.val) (n + 2 * (k - s.val))).toFun (x (k - s.val)))) := by
    intro a ha hc1 hc2; subst ha; rfl
  exact haux h1 _ _

private theorem abCast_toFun_trans {F : Nat → Ab} {a b c : Nat} (h1 : a = b) (h2 : b = c)
    (y : (F a).carrier) :
    (abCast (F := F) h2).toFun ((abCast (F := F) h1).toFun y) =
    (abCast (F := F) (h1.trans h2)).toFun y := by
  subst h1; subst h2; rfl

private theorem abCast_toFun_rfl {F : Nat → Ab} {a : Nat} (h : a = a) (y : (F a).carrier) :
    (abCast (F := F) h).toFun y = y := by
  rfl

private theorem negCyclicMap_comm_diff {M N : MixedComplex}
    {f : SeriesMap M N} (hf : IsMixedMorphism f)
    (n : Nat) (x : NegCyclicChain M (n + 1)) :
    negCyclicDiff N n (negCyclicMap f (n + 1) x) =
      negCyclicMap f n (negCyclicDiff M n x) := by
  funext k
  cases k with
  | zero =>
    dsimp only [negCyclicDiff, negCyclicMap, abElemFinSum]
    rw [(N.obj (n + 1 + 2 * 0)).zero_add, (N.obj (n + 2 * 0)).zero_add]
    dsimp only [Fin.val_zero, Nat.sub_zero]
    change (N.b n).toFun ((abCast (F := N.obj) _).toFun ((f 0 (n + 1)).toFun (x 0))) =
      (abCast (F := N.obj) _).toFun ((f 0 n).toFun ((M.b n).toFun (x 0)))
    rw [abCast_toFun_rfl, abCast_toFun_rfl]
    exact congrArg (fun h => h.toFun (x 0)) (hf.1 n)
  | succ k =>
    dsimp only [negCyclicDiff, negCyclicMap]
    -- Expand `N.b` and `N.B` into `abElemFinSum`s
    rw [abElemFinSum_map, abElemFinSum_map, abElemFinSum_map, abElemFinSum_map]
    -- Split `j = 0` off the `N.b` sum
    rw [abElemFinSum_succ_first (k + 1)]
    rw [(N.obj (n + 2 * (k + 1))).add_assoc, ← abElemFinSum_add]
    -- On RHS, split last term `j = k + 1` (where `k + 1 - j = 0`, so `negCyclicDiff` has only `M.b n (x 0)`)
    change _ = (N.obj (n + 2 * (k + 1))).add
      (abElemFinSum (k + 1) (fun j =>
        (abCast (F := N.obj) (by omega : n + 2 * (k + 1 - j.val) + 2 * j.val = n + 2 * (k + 1))).toFun
          ((f j.val (n + 2 * (k + 1 - j.val))).toFun (negCyclicDiff M n x (k + 1 - j.val)))))
      ((abCast (F := N.obj) (by omega : n + 2 * (k + 1 - (k + 1)) + 2 * (k + 1) = n + 2 * (k + 1))).toFun
        ((f (k + 1) (n + 2 * (k + 1 - (k + 1)))).toFun (negCyclicDiff M n x (k + 1 - (k + 1)))))
    -- Expand `negCyclicDiff M n x (k + 1 - j)` for `j : Fin (k + 1)` into `M.b` part + `M.B` part
    have hR_split :
        abElemFinSum (k + 1) (fun j =>
          (abCast (F := N.obj) (by omega : n + 2 * (k + 1 - j.val) + 2 * j.val = n + 2 * (k + 1))).toFun
            ((f j.val (n + 2 * (k + 1 - j.val))).toFun (negCyclicDiff M n x (k + 1 - j.val)))) =
        (N.obj (n + 2 * (k + 1))).add
          (abElemFinSum (k + 1) (fun j =>
            (abCast (F := N.obj) (by omega : n + 2 * (k - j.val + 1) + 2 * j.val = n + 2 * (k + 1))).toFun
              ((f j.val (n + 2 * (k - j.val + 1))).toFun
                ((M.b (n + 2 * (k - j.val + 1))).toFun
                  ((abCast (F := M.obj) (Nat.add_right_comm n 1 (2 * (k - j.val + 1)))).toFun (x (k - j.val + 1)))))))
          (abElemFinSum (k + 1) (fun j =>
            (abCast (F := N.obj) (by omega : n + 2 * (k - j.val + 1) + 2 * j.val = n + 2 * (k + 1))).toFun
              ((f j.val (n + 2 * (k - j.val + 1))).toFun
                ((abCast (F := M.obj) (congrArg (· + 1) (Nat.add_right_comm n 1 (2 * (k - j.val))))).toFun
                  ((M.B ((n + 1) + 2 * (k - j.val))).toFun (x (k - j.val))))))) := by
      rw [← abElemFinSum_add]
      apply abElemFinSum_ext; intro j
      have hsub : k + 1 - j.val = (k - j.val) + 1 := by omega
      have haux : ∀ {r : Nat} (hr : r = (k - j.val) + 1)
          (hc : n + 2 * r + 2 * j.val = n + 2 * (k + 1)),
          (abCast (F := N.obj) hc).toFun ((f j.val (n + 2 * r)).toFun (negCyclicDiff M n x r)) =
          (N.obj (n + 2 * (k + 1))).add
            ((abCast (F := N.obj) (by omega : n + 2 * (k - j.val + 1) + 2 * j.val = n + 2 * (k + 1))).toFun
              ((f j.val (n + 2 * (k - j.val + 1))).toFun
                ((M.b (n + 2 * (k - j.val + 1))).toFun
                  ((abCast (F := M.obj) (Nat.add_right_comm n 1 (2 * (k - j.val + 1)))).toFun (x (k - j.val + 1))))))
            ((abCast (F := N.obj) (by omega : n + 2 * (k - j.val + 1) + 2 * j.val = n + 2 * (k + 1))).toFun
              ((f j.val (n + 2 * (k - j.val + 1))).toFun
                ((abCast (F := M.obj) (congrArg (· + 1) (Nat.add_right_comm n 1 (2 * (k - j.val))))).toFun
                  ((M.B ((n + 1) + 2 * (k - j.val))).toFun (x (k - j.val)))))) := by
        intro r hr hc; subst hr
        dsimp only [negCyclicDiff]
        rw [(f j.val _).map_add, (abCast (F := N.obj) _).map_add]
      exact haux hsub _
    rw [hR_split]
    -- On RHS, re-associate: `((b_0 + ∑_{i=0}^{k-1} b_{i+1}) + ∑_{i=0}^k B_i) + b_{k+1}`
    -- = `b_0 + ∑_{i=0}^k (b_{i+1} + B_i)`
    have hR_rearr :
        (N.obj (n + 2 * (k + 1))).add
          ((N.obj (n + 2 * (k + 1))).add
            (abElemFinSum (k + 1) (fun j =>
              (abCast (F := N.obj) (by omega : n + 2 * (k - j.val + 1) + 2 * j.val = n + 2 * (k + 1))).toFun
                ((f j.val (n + 2 * (k - j.val + 1))).toFun
                  ((M.b (n + 2 * (k - j.val + 1))).toFun
                    ((abCast (F := M.obj) (Nat.add_right_comm n 1 (2 * (k - j.val + 1)))).toFun (x (k - j.val + 1)))))))
            (abElemFinSum (k + 1) (fun j =>
              (abCast (F := N.obj) (by omega : n + 2 * (k - j.val + 1) + 2 * j.val = n + 2 * (k + 1))).toFun
                ((f j.val (n + 2 * (k - j.val + 1))).toFun
                  ((abCast (F := M.obj) (congrArg (· + 1) (Nat.add_right_comm n 1 (2 * (k - j.val))))).toFun
                    ((M.B ((n + 1) + 2 * (k - j.val))).toFun (x (k - j.val))))))))
          ((abCast (F := N.obj) (by omega : n + 2 * (k + 1 - (k + 1)) + 2 * (k + 1) = n + 2 * (k + 1))).toFun
            ((f (k + 1) (n + 2 * (k + 1 - (k + 1)))).toFun (negCyclicDiff M n x (k + 1 - (k + 1))))) =
        (N.obj (n + 2 * (k + 1))).add
          ((abCast (F := N.obj) (by omega : n + 2 * (k + 1) + 2 * 0 = n + 2 * (k + 1))).toFun
            ((f 0 (n + 2 * (k + 1))).toFun
              ((M.b (n + 2 * (k + 1))).toFun
                ((abCast (F := M.obj) (Nat.add_right_comm n 1 (2 * (k + 1)))).toFun (x (k + 1))))))
          (abElemFinSum (k + 1) (fun i =>
            (N.obj (n + 2 * (k + 1))).add
              ((abCast (F := N.obj) (by omega : n + 2 * (k - i.val) + 2 * (i.val + 1) = n + 2 * (k + 1))).toFun
                ((f (i.val + 1) (n + 2 * (k - i.val))).toFun
                  ((M.b (n + 2 * (k - i.val))).toFun
                    ((abCast (F := M.obj) (Nat.add_right_comm n 1 (2 * (k - i.val)))).toFun (x (k - i.val))))))
              ((abCast (F := N.obj) (by omega : n + 2 * (k - i.val + 1) + 2 * i.val = n + 2 * (k + 1))).toFun
                ((f i.val (n + 2 * (k - i.val + 1))).toFun
                  ((abCast (F := M.obj) (congrArg (· + 1) (Nat.add_right_comm n 1 (2 * (k - i.val))))).toFun
                    ((M.B ((n + 1) + 2 * (k - i.val))).toFun (x (k - i.val)))))))) := by
      have hshift :
          (N.obj (n + 2 * (k + 1))).add
            (abElemFinSum (k + 1) (fun j =>
              (abCast (F := N.obj) (by omega : n + 2 * (k - j.val + 1) + 2 * j.val = n + 2 * (k + 1))).toFun
                ((f j.val (n + 2 * (k - j.val + 1))).toFun
                  ((M.b (n + 2 * (k - j.val + 1))).toFun
                    ((abCast (F := M.obj) (Nat.add_right_comm n 1 (2 * (k - j.val + 1)))).toFun (x (k - j.val + 1)))))))
            ((abCast (F := N.obj) (by omega : n + 2 * (k + 1 - (k + 1)) + 2 * (k + 1) = n + 2 * (k + 1))).toFun
              ((f (k + 1) (n + 2 * (k + 1 - (k + 1)))).toFun (negCyclicDiff M n x (k + 1 - (k + 1))))) =
          (N.obj (n + 2 * (k + 1))).add
            ((abCast (F := N.obj) (by omega : n + 2 * (k + 1) + 2 * 0 = n + 2 * (k + 1))).toFun
              ((f 0 (n + 2 * (k + 1))).toFun
                ((M.b (n + 2 * (k + 1))).toFun
                  ((abCast (F := M.obj) (Nat.add_right_comm n 1 (2 * (k + 1)))).toFun (x (k + 1))))))
            (abElemFinSum (k + 1) (fun i =>
              (abCast (F := N.obj) (by omega : n + 2 * (k - i.val) + 2 * (i.val + 1) = n + 2 * (k + 1))).toFun
                ((f (i.val + 1) (n + 2 * (k - i.val))).toFun
                  ((M.b (n + 2 * (k - i.val))).toFun
                    ((abCast (F := M.obj) (Nat.add_right_comm n 1 (2 * (k - i.val)))).toFun (x (k - i.val))))))) := by
        rw [abElemFinSum_succ_first k]
        rw [(N.obj (n + 2 * (k + 1))).add_assoc]
        congr 1
        dsimp only [abElemFinSum]
        congr 1
        · apply abElemFinSum_ext; intro i
          dsimp only [Fin.val_succ, Fin.val_castSucc]
          have hsub : k - (i.val + 1) + 1 = k - i.val := by omega
          have haux : ∀ {r : Nat} (hr : r = k - i.val)
              (hc1 : n + 2 * r + 2 * (i.val + 1) = n + 2 * (k + 1)),
              (abCast (F := N.obj) hc1).toFun
                ((f (i.val + 1) (n + 2 * r)).toFun
                  ((M.b (n + 2 * r)).toFun ((abCast (F := M.obj) (Nat.add_right_comm n 1 (2 * r))).toFun (x r)))) =
              (abCast (F := N.obj) (by omega : n + 2 * (k - i.val) + 2 * (i.val + 1) = n + 2 * (k + 1))).toFun
                ((f (i.val + 1) (n + 2 * (k - i.val))).toFun
                  ((M.b (n + 2 * (k - i.val))).toFun
                    ((abCast (F := M.obj) (Nat.add_right_comm n 1 (2 * (k - i.val)))).toFun (x (k - i.val))))) := by
            intro r hr hc1; subst hr; rfl
          exact haux hsub _
        · have hsub : k + 1 - (k + 1) = 0 := Nat.sub_self (k + 1)
          have hsub2 : k - k = 0 := Nat.sub_self k
          have haux : ∀ {r1 r2 : Nat} (hr1 : r1 = 0) (hr2 : r2 = 0)
              (hc1 : n + 2 * r1 + 2 * (k + 1) = n + 2 * (k + 1))
              (hc2 : n + 2 * r2 + 2 * (k + 1) = n + 2 * (k + 1)),
              (abCast (F := N.obj) hc1).toFun ((f (k + 1) (n + 2 * r1)).toFun (negCyclicDiff M n x r1)) =
              (abCast (F := N.obj) hc2).toFun
                ((f (k + 1) (n + 2 * r2)).toFun
                  ((M.b (n + 2 * r2)).toFun ((abCast (F := M.obj) (Nat.add_right_comm n 1 (2 * r2))).toFun (x r2)))) := by
            intro r1 r2 hr1 hr2 hc1 hc2; subst hr1; subst hr2
            dsimp only [negCyclicDiff]
            rw [abCast_toFun_rfl]; rfl
          exact haux hsub hsub2 _ _
      rw [abElemFinSum_add, ← (N.obj (n + 2 * (k + 1))).add_assoc, ← hshift]
      have h3 : ∀ {A : Ab} (a b c : A.carrier), A.add (A.add a b) c = A.add (A.add a c) b := by
        intro A a b c; rw [A.add_assoc, A.add_comm b c, ← A.add_assoc]
      exact h3 _ _ _
    rw [hR_rearr]
    congr 1
    · -- `j = 0`: `N.b (n + 2*(k+1)) ∘ f 0 = f 0 ∘ M.b (n + 2*(k+1))`
      dsimp only [Fin.val_zero, Nat.sub_zero]
      rw [abCast_toFun_trans, abCast_toFun_rfl]
      have h0 : ∀ {m : Nat} (hm : m = n + 2 * (k + 1) + 1) (y : (M.obj m).carrier),
          (N.b (n + 2 * (k + 1))).toFun ((abCast (F := N.obj) hm).toFun ((f 0 m).toFun y)) =
          (f 0 (n + 2 * (k + 1))).toFun ((M.b (n + 2 * (k + 1))).toFun ((abCast (F := M.obj) hm).toFun y)) := by
        intro m hm y; subst hm
        rw [abCast_toFun_rfl, abCast_toFun_rfl]
        exact congrArg (fun h => h.toFun y) (hf.1 (n + 2 * (k + 1)))
      exact h0 (Nat.add_right_comm n 1 (2 * (k + 1))) (x (k + 1))
    · -- `i : Fin (k + 1)`: apply `hf.2.2 i (n + 2 * (k - i))`!
      apply abElemFinSum_ext; intro i
      dsimp only [Fin.val_succ]
      have hsub : k + 1 - (i.val + 1) = k - i.val := by omega
      have haux : ∀ {r : Nat} (hr : r = k - i.val)
          (hc1 : (n + 1) + 2 * r + 2 * (i.val + 1) = (n + 1) + 2 * (k + 1)),
          (N.obj (n + 2 * (k + 1))).add
            ((N.b (n + 2 * (k + 1))).toFun
              ((abCast (F := N.obj) (Nat.add_right_comm n 1 (2 * (k + 1)))).toFun
                ((abCast (F := N.obj) hc1).toFun ((f (i.val + 1) ((n + 1) + 2 * r)).toFun (x r)))))
            ((abCast (F := N.obj) (congrArg (· + 1) (Nat.add_right_comm n 1 (2 * k)))).toFun
              ((N.B ((n + 1) + 2 * k)).toFun
                ((abCast (F := N.obj) (by omega : (n + 1) + 2 * (k - i.val) + 2 * i.val = (n + 1) + 2 * k)).toFun
                  ((f i.val ((n + 1) + 2 * (k - i.val))).toFun (x (k - i.val)))))) =
          (N.obj (n + 2 * (k + 1))).add
            ((abCast (F := N.obj) (by omega : n + 2 * (k - i.val) + 2 * (i.val + 1) = n + 2 * (k + 1))).toFun
              ((f (i.val + 1) (n + 2 * (k - i.val))).toFun
                ((M.b (n + 2 * (k - i.val))).toFun
                  ((abCast (F := M.obj) (Nat.add_right_comm n 1 (2 * (k - i.val)))).toFun (x (k - i.val))))))
            ((abCast (F := N.obj) (by omega : n + 2 * (k - i.val + 1) + 2 * i.val = n + 2 * (k + 1))).toFun
              ((f i.val (n + 2 * (k - i.val + 1))).toFun
                ((abCast (F := M.obj) (congrArg (· + 1) (Nat.add_right_comm n 1 (2 * (k - i.val))))).toFun
                  ((M.B ((n + 1) + 2 * (k - i.val))).toFun (x (k - i.val)))))) := by
        intro r hr hc1; subst hr
        let m := n + 2 * (k - i.val)
        have hm1 : m + 1 = (n + 1) + 2 * (k - i.val) := (Nat.add_right_comm n 1 (2 * (k - i.val))).symm
        have hm2 : m + 2 * (i.val + 1) = n + 2 * (k + 1) := by omega
        have hcore : ∀ {s : Nat} (hs : m + 1 = s) (y : (M.obj s).carrier)
            (h_b : s + 2 * (i.val + 1) = (n + 1) + 2 * (k + 1))
            (h_B : s + 2 * i.val = (n + 1) + 2 * k)
            (h_MB : s + 1 = n + 2 * (k - i.val + 1)),
            (N.obj (n + 2 * (k + 1))).add
              ((N.b (n + 2 * (k + 1))).toFun
                ((abCast (F := N.obj) (Nat.add_right_comm n 1 (2 * (k + 1)))).toFun
                  ((abCast (F := N.obj) h_b).toFun ((f (i.val + 1) s).toFun y))))
              ((abCast (F := N.obj) (congrArg (· + 1) (Nat.add_right_comm n 1 (2 * k)))).toFun
                ((N.B ((n + 1) + 2 * k)).toFun
                  ((abCast (F := N.obj) h_B).toFun ((f i.val s).toFun y)))) =
            (N.obj (n + 2 * (k + 1))).add
              ((abCast (F := N.obj) hm2).toFun
                ((f (i.val + 1) m).toFun ((M.b m).toFun ((abCast (F := M.obj) hs.symm).toFun y))))
              ((abCast (F := N.obj) (by omega : n + 2 * (k - i.val + 1) + 2 * i.val = n + 2 * (k + 1))).toFun
                ((f i.val (n + 2 * (k - i.val + 1))).toFun
                  ((abCast (F := M.obj) h_MB).toFun ((M.B s).toFun y)))) := by
          intro s hs y h_b h_B h_MB; subst hs
          have hhf := congrArg (fun h => (abCast (F := N.obj) hm2).toFun (h.toFun y)) (hf.2.2 i.val m)
          dsimp only [abSub, abAdd, abNeg, abComp] at hhf
          have heq_add : ∀ {A : Ab} (a b c d : A.carrier),
              A.add a (A.neg c) = A.add d (A.neg b) → A.add a b = A.add c d := by
            intro A a b c d h
            have h1 := congrArg (fun z => A.add (A.add z c) b) h
            rw [A.add_assoc a, A.neg_add_cancel, A.add_zero] at h1
            rw [A.add_assoc d, A.add_comm (A.neg b) c, ← A.add_assoc d,
              A.add_assoc (A.add d c), A.neg_add_cancel, A.add_zero, A.add_comm d c] at h1
            exact h1
          have hnat_b :
              (N.b (n + 2 * (k + 1))).toFun
                ((abCast (F := N.obj) (Nat.add_right_comm n 1 (2 * (k + 1)))).toFun
                  ((abCast (F := N.obj) h_b).toFun ((f (i.val + 1) (m + 1)).toFun y))) =
              (abCast (F := N.obj) hm2).toFun
                ((N.b (m + 2 * (i.val + 1))).toFun
                  ((abCast (F := N.obj) (Nat.add_right_comm m 1 (2 * (i.val + 1)))).toFun
                    ((f (i.val + 1) (m + 1)).toFun y))) := by
            have hn : ∀ {a : Nat} (ha : a = n + 2 * (k + 1)) (z : (N.obj (a + 1)).carrier),
                (N.b (n + 2 * (k + 1))).toFun ((abCast (F := N.obj) (congrArg (· + 1) ha)).toFun z) =
                (abCast (F := N.obj) ha).toFun ((N.b a).toFun z) := by
              intro a ha z; subst ha; rfl
            rw [abCast_toFun_trans, ← hn hm2]
            congr 1; rw [abCast_toFun_trans]
          have hnat_B :
              (abCast (F := N.obj) (congrArg (· + 1) (Nat.add_right_comm n 1 (2 * k)))).toFun
                ((N.B ((n + 1) + 2 * k)).toFun
                  ((abCast (F := N.obj) h_B).toFun ((f i.val (m + 1)).toFun y))) =
              (abCast (F := N.obj) hm2).toFun
                ((abCast (F := N.obj) (by omega : m + 1 + 2 * i.val + 1 = m + 2 * (i.val + 1))).toFun
                  ((N.B (m + 1 + 2 * i.val)).toFun ((f i.val (m + 1)).toFun y))) := by
            have hn : ∀ {a b : Nat} (hab : a = b) (hb : b + 1 = n + 2 * (k + 1)) (z : (N.obj a).carrier),
                (abCast (F := N.obj) hb).toFun ((N.B b).toFun ((abCast (F := N.obj) hab).toFun z)) =
                (abCast (F := N.obj) ((congrArg (· + 1) hab).trans hb)).toFun ((N.B a).toFun z) := by
              intro a b hab hb z; subst hab; rfl
            rw [hn h_B, abCast_toFun_trans]
          have hnat_MB :
              (abCast (F := N.obj) (by omega : n + 2 * (k - i.val + 1) + 2 * i.val = n + 2 * (k + 1))).toFun
                ((f i.val (n + 2 * (k - i.val + 1))).toFun
                  ((abCast (F := M.obj) h_MB).toFun ((M.B (m + 1)).toFun y))) =
              (abCast (F := N.obj) hm2).toFun
                ((abCast (F := N.obj) (by omega : (m + 1 + 1) + 2 * i.val = m + 2 * (i.val + 1))).toFun
                  ((f i.val (m + 1 + 1)).toFun ((M.B (m + 1)).toFun y))) := by
            have hn : ∀ {a b : Nat} (hab : a = b) (hb : b + 2 * i.val = n + 2 * (k + 1)) (z : (M.obj a).carrier),
                (abCast (F := N.obj) hb).toFun ((f i.val b).toFun ((abCast (F := M.obj) hab).toFun z)) =
                (abCast (F := N.obj) ((congrArg (· + 2 * i.val) hab).trans hb)).toFun ((f i.val a).toFun z) := by
              intro a b hab hb z; subst hab; rfl
            rw [hn h_MB, abCast_toFun_trans]
          rw [hnat_b, hnat_B, hnat_MB, abCast_toFun_rfl]
          rw [(abCast (F := N.obj) hm2).map_add, (abCast (F := N.obj) hm2).map_neg,
            (abCast (F := N.obj) hm2).map_add, (abCast (F := N.obj) hm2).map_neg] at hhf
          exact heq_add _ _ _ _ hhf
        exact hcore hm1 (x (k - i.val)) hc1 _ _
      exact haux hsub _

private theorem negCyclicHomotopy_eq {M : MixedComplex}
    {f g : SeriesMap M M} {H : SeriesHomotopy M M}
    (hH : IsMixedHomotopy f g H)
    (n : Nat) (x : NegCyclicChain M (n + 1)) (k : Nat) :
    (M.obj ((n + 1) + 2 * k)).add (negCyclicMap f (n + 1) x k)
      ((M.obj ((n + 1) + 2 * k)).neg (negCyclicMap g (n + 1) x k)) =
    (M.obj ((n + 1) + 2 * k)).add
      (negCyclicDiff M (n + 1) (negCyclicHomotopyMap H (n + 1) x) k)
      (negCyclicHomotopyMap H n (negCyclicDiff M n x) k) := by
  cases k with
  | zero =>
    dsimp only [negCyclicMap, negCyclicDiff, negCyclicHomotopyMap, abElemFinSum]
    rw [(M.obj (n + 1)).zero_add, (M.obj (n + 1)).zero_add,
      (M.obj ((n + 1) + 1)).zero_add, (M.obj (n + 1)).zero_add]
    dsimp only [Fin.val_zero, Nat.sub_zero]
    rw [abCast_toFun_rfl, abCast_toFun_rfl, abCast_toFun_rfl, abCast_toFun_rfl]
    exact congrArg (fun h => h.toFun (x 0)) (hH.2.1 n)
  | succ k =>
    dsimp only [negCyclicMap, negCyclicDiff, negCyclicHomotopyMap]
    -- Combine LHS into a single `abElemFinSum (k + 2)` of `(abSub (f j _) (g j _)).toFun (x (k + 1 - j))`
    have hLHS :
        (M.obj ((n + 1) + 2 * (k + 1))).add
          (abElemFinSum (k + 2) (fun j =>
            (abCast (F := M.obj) (by omega : (n + 1) + 2 * (k + 1 - j.val) + 2 * j.val = (n + 1) + 2 * (k + 1))).toFun
              ((f j.val ((n + 1) + 2 * (k + 1 - j.val))).toFun (x (k + 1 - j.val)))))
          ((M.obj ((n + 1) + 2 * (k + 1))).neg
            (abElemFinSum (k + 2) (fun j =>
              (abCast (F := M.obj) (by omega : (n + 1) + 2 * (k + 1 - j.val) + 2 * j.val = (n + 1) + 2 * (k + 1))).toFun
                ((g j.val ((n + 1) + 2 * (k + 1 - j.val))).toFun (x (k + 1 - j.val)))))) =
        abElemFinSum (k + 2) (fun j =>
          (abCast (F := M.obj) (by omega : (n + 1) + 2 * (k + 1 - j.val) + 2 * j.val = (n + 1) + 2 * (k + 1))).toFun
            ((abSub (f j.val ((n + 1) + 2 * (k + 1 - j.val))) (g j.val ((n + 1) + 2 * (k + 1 - j.val)))).toFun
              (x (k + 1 - j.val)))) := by
      rw [← abElemFinSum_neg, ← abElemFinSum_add]
      apply abElemFinSum_ext; intro j
      dsimp only [abSub, abAdd, abNeg]
      rw [(abCast (F := M.obj) _).map_add, (abCast (F := M.obj) _).map_neg]
    rw [hLHS, abElemFinSum_succ_first (k + 1)]
    -- Expand RHS `M.b` and `M.B` into `abElemFinSum`s
    rw [abElemFinSum_map, abElemFinSum_map, abElemFinSum_map, abElemFinSum_map]
    -- Split `j = 0` off the `M.b` sum on RHS
    rw [abElemFinSum_succ_first (k + 1)]
    -- Split `negCyclicHomotopyMap H n (negCyclicDiff M n x) (k + 1)` into last term `j = k + 1` + first `k + 1` terms
    have hRHS_H :
        abElemFinSum (k + 2) (fun j =>
          (abCast (F := M.obj) (by omega : (n + 2 * (k + 1 - j.val)) + 2 * j.val + 1 = (n + 1) + 2 * (k + 1))).toFun
            ((H j.val (n + 2 * (k + 1 - j.val))).toFun (negCyclicDiff M n x (k + 1 - j.val)))) =
        (M.obj ((n + 1) + 2 * (k + 1))).add
          ((abCast (F := M.obj) (by omega : (n + 2 * (k + 1)) + 2 * 0 + 1 = (n + 1) + 2 * (k + 1))).toFun
            ((H 0 (n + 2 * (k + 1))).toFun
              ((M.b (n + 2 * (k + 1))).toFun
                ((abCast (F := M.obj) (Nat.add_right_comm n 1 (2 * (k + 1)))).toFun (x (k + 1))))))
          (abElemFinSum (k + 1) (fun i =>
            (M.obj ((n + 1) + 2 * (k + 1))).add
              ((abCast (F := M.obj) (by omega : (n + 2 * (k - i.val)) + 2 * (i.val + 1) + 1 = (n + 1) + 2 * (k + 1))).toFun
                ((H (i.val + 1) (n + 2 * (k - i.val))).toFun
                  ((M.b (n + 2 * (k - i.val))).toFun
                    ((abCast (F := M.obj) (Nat.add_right_comm n 1 (2 * (k - i.val)))).toFun (x (k - i.val))))))
              ((abCast (F := M.obj) (by omega : (n + 2 * (k - i.val + 1)) + 2 * i.val + 1 = (n + 1) + 2 * (k + 1))).toFun
                ((H i.val (n + 2 * (k - i.val + 1))).toFun
                  ((abCast (F := M.obj) (congrArg (· + 1) (Nat.add_right_comm n 1 (2 * (k - i.val))))).toFun
                    ((M.B ((n + 1) + 2 * (k - i.val))).toFun (x (k - i.val)))))))) := by
      -- Same split as `negCyclicMap_comm_diff`: split last term `j = k + 1`, expand `negCyclicDiff`, shift `M.b` sum
      change (M.obj ((n + 1) + 2 * (k + 1))).add
        (abElemFinSum (k + 1) (fun j =>
          (abCast (F := M.obj) (by omega : (n + 2 * (k + 1 - j.val)) + 2 * j.val + 1 = (n + 1) + 2 * (k + 1))).toFun
            ((H j.val (n + 2 * (k + 1 - j.val))).toFun (negCyclicDiff M n x (k + 1 - j.val)))))
        ((abCast (F := M.obj) (by omega : (n + 2 * (k + 1 - (k + 1))) + 2 * (k + 1) + 1 = (n + 1) + 2 * (k + 1))).toFun
          ((H (k + 1) (n + 2 * (k + 1 - (k + 1)))).toFun (negCyclicDiff M n x (k + 1 - (k + 1))))) = _
      have hsplit :
          abElemFinSum (k + 1) (fun j =>
            (abCast (F := M.obj) (by omega : (n + 2 * (k + 1 - j.val)) + 2 * j.val + 1 = (n + 1) + 2 * (k + 1))).toFun
              ((H j.val (n + 2 * (k + 1 - j.val))).toFun (negCyclicDiff M n x (k + 1 - j.val)))) =
          (M.obj ((n + 1) + 2 * (k + 1))).add
            (abElemFinSum (k + 1) (fun j =>
              (abCast (F := M.obj) (by omega : (n + 2 * (k - j.val + 1)) + 2 * j.val + 1 = (n + 1) + 2 * (k + 1))).toFun
                ((H j.val (n + 2 * (k - j.val + 1))).toFun
                  ((M.b (n + 2 * (k - j.val + 1))).toFun
                    ((abCast (F := M.obj) (Nat.add_right_comm n 1 (2 * (k - j.val + 1)))).toFun (x (k - j.val + 1)))))))
            (abElemFinSum (k + 1) (fun j =>
              (abCast (F := M.obj) (by omega : (n + 2 * (k - j.val + 1)) + 2 * j.val + 1 = (n + 1) + 2 * (k + 1))).toFun
                ((H j.val (n + 2 * (k - j.val + 1))).toFun
                  ((abCast (F := M.obj) (congrArg (· + 1) (Nat.add_right_comm n 1 (2 * (k - j.val))))).toFun
                    ((M.B ((n + 1) + 2 * (k - j.val))).toFun (x (k - j.val))))))) := by
        rw [← abElemFinSum_add]
        apply abElemFinSum_ext; intro j
        have hsub : k + 1 - j.val = (k - j.val) + 1 := by omega
        have haux : ∀ {r : Nat} (hr : r = (k - j.val) + 1)
            (hc : (n + 2 * r) + 2 * j.val + 1 = (n + 1) + 2 * (k + 1)),
            (abCast (F := M.obj) hc).toFun ((H j.val (n + 2 * r)).toFun (negCyclicDiff M n x r)) =
            (M.obj ((n + 1) + 2 * (k + 1))).add
              ((abCast (F := M.obj) (by omega : (n + 2 * (k - j.val + 1)) + 2 * j.val + 1 = (n + 1) + 2 * (k + 1))).toFun
                ((H j.val (n + 2 * (k - j.val + 1))).toFun
                  ((M.b (n + 2 * (k - j.val + 1))).toFun
                    ((abCast (F := M.obj) (Nat.add_right_comm n 1 (2 * (k - j.val + 1)))).toFun (x (k - j.val + 1))))))
              ((abCast (F := M.obj) (by omega : (n + 2 * (k - j.val + 1)) + 2 * j.val + 1 = (n + 1) + 2 * (k + 1))).toFun
                ((H j.val (n + 2 * (k - j.val + 1))).toFun
                  ((abCast (F := M.obj) (congrArg (· + 1) (Nat.add_right_comm n 1 (2 * (k - j.val))))).toFun
                    ((M.B ((n + 1) + 2 * (k - j.val))).toFun (x (k - j.val)))))) := by
          intro r hr hc; subst hr
          dsimp only [negCyclicDiff]
          rw [(H j.val _).map_add, (abCast (F := M.obj) _).map_add]
        exact haux hsub _
      rw [hsplit]
      have hshift :
          (M.obj ((n + 1) + 2 * (k + 1))).add
            (abElemFinSum (k + 1) (fun j =>
              (abCast (F := M.obj) (by omega : (n + 2 * (k - j.val + 1)) + 2 * j.val + 1 = (n + 1) + 2 * (k + 1))).toFun
                ((H j.val (n + 2 * (k - j.val + 1))).toFun
                  ((M.b (n + 2 * (k - j.val + 1))).toFun
                    ((abCast (F := M.obj) (Nat.add_right_comm n 1 (2 * (k - j.val + 1)))).toFun (x (k - j.val + 1)))))))
            ((abCast (F := M.obj) (by omega : (n + 2 * (k + 1 - (k + 1))) + 2 * (k + 1) + 1 = (n + 1) + 2 * (k + 1))).toFun
              ((H (k + 1) (n + 2 * (k + 1 - (k + 1)))).toFun (negCyclicDiff M n x (k + 1 - (k + 1))))) =
          (M.obj ((n + 1) + 2 * (k + 1))).add
            ((abCast (F := M.obj) (by omega : (n + 2 * (k + 1)) + 2 * 0 + 1 = (n + 1) + 2 * (k + 1))).toFun
              ((H 0 (n + 2 * (k + 1))).toFun
                ((M.b (n + 2 * (k + 1))).toFun
                  ((abCast (F := M.obj) (Nat.add_right_comm n 1 (2 * (k + 1)))).toFun (x (k + 1))))))
            (abElemFinSum (k + 1) (fun i =>
              (abCast (F := M.obj) (by omega : (n + 2 * (k - i.val)) + 2 * (i.val + 1) + 1 = (n + 1) + 2 * (k + 1))).toFun
                ((H (i.val + 1) (n + 2 * (k - i.val))).toFun
                  ((M.b (n + 2 * (k - i.val))).toFun
                    ((abCast (F := M.obj) (Nat.add_right_comm n 1 (2 * (k - i.val)))).toFun (x (k - i.val))))))) := by
        rw [abElemFinSum_succ_first k, (M.obj ((n + 1) + 2 * (k + 1))).add_assoc]
        congr 1
        dsimp only [abElemFinSum]
        congr 1
        · apply abElemFinSum_ext; intro i
          dsimp only [Fin.val_succ, Fin.val_castSucc]
          have hsub : k - (i.val + 1) + 1 = k - i.val := by omega
          have haux : ∀ {r : Nat} (hr : r = k - i.val)
              (hc : (n + 2 * r) + 2 * (i.val + 1) + 1 = (n + 1) + 2 * (k + 1)),
              (abCast (F := M.obj) hc).toFun
                ((H (i.val + 1) (n + 2 * r)).toFun
                  ((M.b (n + 2 * r)).toFun ((abCast (F := M.obj) (Nat.add_right_comm n 1 (2 * r))).toFun (x r)))) =
              (abCast (F := M.obj) (by omega : (n + 2 * (k - i.val)) + 2 * (i.val + 1) + 1 = (n + 1) + 2 * (k + 1))).toFun
                ((H (i.val + 1) (n + 2 * (k - i.val))).toFun
                  ((M.b (n + 2 * (k - i.val))).toFun
                    ((abCast (F := M.obj) (Nat.add_right_comm n 1 (2 * (k - i.val)))).toFun (x (k - i.val))))) := by
            intro r hr hc; subst hr; rfl
          exact haux hsub _
        · have hsub : k + 1 - (k + 1) = 0 := Nat.sub_self (k + 1)
          have hsub2 : k - k = 0 := Nat.sub_self k
          have haux : ∀ {r1 r2 : Nat} (hr1 : r1 = 0) (hr2 : r2 = 0)
              (hc1 : (n + 2 * r1) + 2 * (k + 1) + 1 = (n + 1) + 2 * (k + 1))
              (hc2 : (n + 2 * r2) + 2 * (k + 1) + 1 = (n + 1) + 2 * (k + 1)),
              (abCast (F := M.obj) hc1).toFun ((H (k + 1) (n + 2 * r1)).toFun (negCyclicDiff M n x r1)) =
              (abCast (F := M.obj) hc2).toFun
                ((H (k + 1) (n + 2 * r2)).toFun
                  ((M.b (n + 2 * r2)).toFun ((abCast (F := M.obj) (Nat.add_right_comm n 1 (2 * r2))).toFun (x r2)))) := by
            intro r1 r2 hr1 hr2 hc1 hc2; subst hr1; subst hr2
            dsimp only [negCyclicDiff]; rw [abCast_toFun_rfl]; rfl
          exact haux hsub hsub2 _ _
      rw [abElemFinSum_add, ← (M.obj ((n + 1) + 2 * (k + 1))).add_assoc, ← hshift]
      have h3 : ∀ {A : Ab} (a b c : A.carrier), A.add (A.add a b) c = A.add (A.add a c) b := by
        intro A a b c; rw [A.add_assoc, A.add_comm b c, ← A.add_assoc]
      exact h3 _ _ _
    change _ = (M.obj ((n + 1) + 2 * (k + 1))).add _
      (abElemFinSum (k + 2) (fun j =>
        (abCast (F := M.obj) (by omega : (n + 2 * (k + 1 - j.val)) + 2 * j.val + 1 = (n + 1) + 2 * (k + 1))).toFun
          ((H j.val (n + 2 * (k + 1 - j.val))).toFun (negCyclicDiff M n x (k + 1 - j.val)))))
    rw [hRHS_H]
    -- Rearrange RHS: `((b0 + B_sum_b) + B_sum_B) + (h0 + H_sum)` = `(b0 + h0) + (B_sum_b + B_sum_B + H_sum)`
    have hrearr : ∀ {A : Ab} (a b c d e : A.carrier),
        A.add (A.add (A.add a b) c) (A.add d e) = A.add (A.add a d) (A.add (A.add b c) e) := by
      intro A a b c d e
      rw [A.add_assoc a b, A.add_assoc a, ← A.add_assoc (A.add b c) d e,
        A.add_comm (A.add b c) d, A.add_assoc d, ← A.add_assoc a d]
    rw [hrearr, ← abElemFinSum_add, ← abElemFinSum_add]
    congr 1
    · -- `j = 0`: apply `hH.2.1 (n + 2 * (k + 1))`
      dsimp only [Fin.val_zero, Nat.sub_zero]
      rw [abCast_toFun_rfl, abCast_toFun_trans]
      have h0 : ∀ {a : Nat} (ha : a = n + 2 * (k + 1) + 1) (y : (M.obj a).carrier)
          (hc1 : a + 2 * 0 + 1 = a + 1)
          (hc2 : (n + 2 * (k + 1)) + 2 * 0 + 1 = a),
          (abSub (f 0 a) (g 0 a)).toFun y =
          (M.obj a).add
            ((M.b a).toFun ((abCast (F := M.obj) hc1).toFun ((H 0 a).toFun y)))
            ((abCast (F := M.obj) hc2).toFun ((H 0 (n + 2 * (k + 1))).toFun
              ((M.b (n + 2 * (k + 1))).toFun ((abCast (F := M.obj) ha).toFun y)))) := by
        intro a ha y hc1 hc2; subst ha
        rw [abCast_toFun_rfl, abCast_toFun_rfl, abCast_toFun_rfl]
        exact congrArg (fun h => h.toFun y) (hH.2.1 (n + 2 * (k + 1)))
      exact h0 (Nat.add_right_comm n 1 (2 * (k + 1))) (x (k + 1)) _ _
    · -- `i : Fin (k + 1)`: apply `hH.2.2.2 i (n + 2 * (k - i))`!
      apply abElemFinSum_ext; intro i
      dsimp only [Fin.val_succ]
      have hsub : k + 1 - (i.val + 1) = k - i.val := by omega
      have haux : ∀ {r : Nat} (hr : r = k - i.val)
          (hc1 : (n + 1) + 2 * r + 2 * (i.val + 1) = (n + 1) + 2 * (k + 1))
          (hc2 : ((n + 1) + 2 * r) + 2 * (i.val + 1) + 1 = ((n + 1) + 1) + 2 * (k + 1)),
          (abCast (F := M.obj) hc1).toFun
            ((abSub (f (i.val + 1) ((n + 1) + 2 * r)) (g (i.val + 1) ((n + 1) + 2 * r))).toFun (x r)) =
          (M.obj ((n + 1) + 2 * (k + 1))).add
            ((M.obj ((n + 1) + 2 * (k + 1))).add
              ((M.b ((n + 1) + 2 * (k + 1))).toFun
                ((abCast (F := M.obj) (Nat.add_right_comm (n + 1) 1 (2 * (k + 1)))).toFun
                  ((abCast (F := M.obj) hc2).toFun ((H (i.val + 1) ((n + 1) + 2 * r)).toFun (x r)))))
              ((abCast (F := M.obj) (congrArg (· + 1) (Nat.add_right_comm (n + 1) 1 (2 * k)))).toFun
                ((M.B (((n + 1) + 1) + 2 * k)).toFun
                  ((abCast (F := M.obj) (by omega : ((n + 1) + 2 * (k - i.val)) + 2 * i.val + 1 = ((n + 1) + 1) + 2 * k)).toFun
                    ((H i.val ((n + 1) + 2 * (k - i.val))).toFun (x (k - i.val)))))))
            ((M.obj ((n + 1) + 2 * (k + 1))).add
              ((abCast (F := M.obj) (by omega : (n + 2 * (k - i.val)) + 2 * (i.val + 1) + 1 = (n + 1) + 2 * (k + 1))).toFun
                ((H (i.val + 1) (n + 2 * (k - i.val))).toFun
                  ((M.b (n + 2 * (k - i.val))).toFun
                    ((abCast (F := M.obj) (Nat.add_right_comm n 1 (2 * (k - i.val)))).toFun (x (k - i.val))))))
              ((abCast (F := M.obj) (by omega : (n + 2 * (k - i.val + 1)) + 2 * i.val + 1 = (n + 1) + 2 * (k + 1))).toFun
                ((H i.val (n + 2 * (k - i.val + 1))).toFun
                  ((abCast (F := M.obj) (congrArg (· + 1) (Nat.add_right_comm n 1 (2 * (k - i.val))))).toFun
                    ((M.B ((n + 1) + 2 * (k - i.val))).toFun (x (k - i.val))))))) := by
        intro r hr hc1 hc2; subst hr
        let m := n + 2 * (k - i.val)
        have hm1 : m + 1 = (n + 1) + 2 * (k - i.val) := (Nat.add_right_comm n 1 (2 * (k - i.val))).symm
        have hm2 : m + 2 * (i.val + 1) + 1 = (n + 1) + 2 * (k + 1) := by omega
        have hcore : ∀ {s : Nat} (hs : m + 1 = s) (y : (M.obj s).carrier)
            (h_fg : s + 2 * (i.val + 1) = (n + 1) + 2 * (k + 1))
            (h_b : s + 2 * (i.val + 1) + 1 = ((n + 1) + 1) + 2 * (k + 1))
            (h_B : s + 2 * i.val + 1 = ((n + 1) + 1) + 2 * k)
            (h_MB : s + 1 = n + 2 * (k - i.val + 1)),
            (abCast (F := M.obj) h_fg).toFun ((abSub (f (i.val + 1) s) (g (i.val + 1) s)).toFun y) =
            (M.obj ((n + 1) + 2 * (k + 1))).add
              ((M.obj ((n + 1) + 2 * (k + 1))).add
                ((M.b ((n + 1) + 2 * (k + 1))).toFun
                  ((abCast (F := M.obj) (Nat.add_right_comm (n + 1) 1 (2 * (k + 1)))).toFun
                    ((abCast (F := M.obj) h_b).toFun ((H (i.val + 1) s).toFun y))))
                ((abCast (F := M.obj) (congrArg (· + 1) (Nat.add_right_comm (n + 1) 1 (2 * k)))).toFun
                  ((M.B (((n + 1) + 1) + 2 * k)).toFun
                    ((abCast (F := M.obj) h_B).toFun ((H i.val s).toFun y)))))
              ((M.obj ((n + 1) + 2 * (k + 1))).add
                ((abCast (F := M.obj) hm2).toFun
                  ((H (i.val + 1) m).toFun ((M.b m).toFun ((abCast (F := M.obj) hs.symm).toFun y))))
                ((abCast (F := M.obj) (by omega : (n + 2 * (k - i.val + 1)) + 2 * i.val + 1 = (n + 1) + 2 * (k + 1))).toFun
                  ((H i.val (n + 2 * (k - i.val + 1))).toFun
                    ((abCast (F := M.obj) h_MB).toFun ((M.B s).toFun y))))) := by
          intro s hs y h_fg h_b h_B h_MB; subst hs
          have hh := congrArg (fun h => (abCast (F := M.obj) hm2).toFun (h.toFun y)) (hH.2.2.2 i.val m)
          dsimp only [abAdd, abComp] at hh
          change (abCast (F := M.obj) hm2).toFun ((abCast (F := M.obj) _).toFun ((abSub (f (i.val + 1) (m + 1)) (g (i.val + 1) (m + 1))).toFun y)) =
            (abCast (F := M.obj) hm2).toFun
              ((M.obj (m + 2 * (i.val + 1) + 1)).add
                ((M.obj (m + 2 * (i.val + 1) + 1)).add
                  ((M.b (m + 2 * (i.val + 1) + 1)).toFun ((abCast (F := M.obj) _).toFun ((H (i.val + 1) (m + 1)).toFun y)))
                  ((abCast (F := M.obj) _).toFun ((H (i.val + 1) m).toFun ((M.b m).toFun y))))
                ((M.obj (m + 2 * (i.val + 1) + 1)).add
                  ((abCast (F := M.obj) _).toFun ((M.B (m + 1 + 2 * i.val + 1)).toFun ((H i.val (m + 1)).toFun y)))
                  ((abCast (F := M.obj) _).toFun ((H i.val (m + 1 + 1)).toFun ((M.B (m + 1)).toFun y))))) at hh
          rw [(abCast (F := M.obj) hm2).map_add, (abCast (F := M.obj) hm2).map_add,
            (abCast (F := M.obj) hm2).map_add, abCast_toFun_trans, abCast_toFun_rfl] at hh
          -- Rearrange `(A + C) + (B + D) = (A + B) + (C + D)`
          have h4 : ∀ {A : Ab} (a b c d : A.carrier),
              A.add (A.add a c) (A.add b d) = A.add (A.add a b) (A.add c d) := by
            intro A a b c d
            rw [A.add_assoc a c, ← A.add_assoc c b d, A.add_comm c b, A.add_assoc b c d, ← A.add_assoc a b]
          rw [h4] at hh
          -- Match each of the 4 terms with `hh`
          have ht1 :
              (abCast (F := M.obj) hm2).toFun
                ((M.b (m + 2 * (i.val + 1) + 1)).toFun
                  ((abCast (F := M.obj) (by omega : m + 1 + 2 * (i.val + 1) + 1 = m + 2 * (i.val + 1) + 1 + 1)).toFun
                    ((H (i.val + 1) (m + 1)).toFun y))) =
              (M.b ((n + 1) + 2 * (k + 1))).toFun
                ((abCast (F := M.obj) (Nat.add_right_comm (n + 1) 1 (2 * (k + 1)))).toFun
                  ((abCast (F := M.obj) h_b).toFun ((H (i.val + 1) (m + 1)).toFun y))) := by
            have hn : ∀ {a : Nat} (ha : a = (n + 1) + 2 * (k + 1)) (z : (M.obj (a + 1)).carrier),
                (abCast (F := M.obj) ha).toFun ((M.b a).toFun z) =
                (M.b ((n + 1) + 2 * (k + 1))).toFun ((abCast (F := M.obj) (congrArg (· + 1) ha)).toFun z) := by
              intro a ha z; subst ha; rfl
            rw [hn hm2, abCast_toFun_trans, abCast_toFun_trans]
          have ht2 :
              (abCast (F := M.obj) hm2).toFun
                ((abCast (F := M.obj) (by omega : m + 1 + 2 * i.val + 1 + 1 = m + 2 * (i.val + 1) + 1)).toFun
                  ((M.B (m + 1 + 2 * i.val + 1)).toFun ((H i.val (m + 1)).toFun y))) =
              (abCast (F := M.obj) (congrArg (· + 1) (Nat.add_right_comm (n + 1) 1 (2 * k)))).toFun
                ((M.B (((n + 1) + 1) + 2 * k)).toFun
                  ((abCast (F := M.obj) h_B).toFun ((H i.val (m + 1)).toFun y))) := by
            have hn : ∀ {a b : Nat} (hab : a = b) (hb : b + 1 = (n + 1) + 2 * (k + 1)) (z : (M.obj a).carrier),
                (abCast (F := M.obj) hb).toFun ((M.B b).toFun ((abCast (F := M.obj) hab).toFun z)) =
                (abCast (F := M.obj) ((congrArg (· + 1) hab).trans hb)).toFun ((M.B a).toFun z) := by
              intro a b hab hb z; subst hab; rfl
            rw [hn h_B, abCast_toFun_trans]
          have ht4 :
              (abCast (F := M.obj) hm2).toFun
                ((abCast (F := M.obj) (by omega : (m + 1 + 1) + 2 * i.val + 1 = m + 2 * (i.val + 1) + 1)).toFun
                  ((H i.val (m + 1 + 1)).toFun ((M.B (m + 1)).toFun y))) =
              (abCast (F := M.obj) (by omega : (n + 2 * (k - i.val + 1)) + 2 * i.val + 1 = (n + 1) + 2 * (k + 1))).toFun
                ((H i.val (n + 2 * (k - i.val + 1))).toFun
                  ((abCast (F := M.obj) h_MB).toFun ((M.B (m + 1)).toFun y))) := by
            have hn : ∀ {a b : Nat} (hab : a = b) (hb : b + 2 * i.val + 1 = (n + 1) + 2 * (k + 1)) (z : (M.obj a).carrier),
                (abCast (F := M.obj) hb).toFun ((H i.val b).toFun ((abCast (F := M.obj) hab).toFun z)) =
                (abCast (F := M.obj) ((congrArg (· + 2 * i.val + 1) hab).trans hb)).toFun ((H i.val a).toFun z) := by
              intro a b hab hb z; subst hab; rfl
            rw [hn h_MB, abCast_toFun_trans]
          rw [ht1, ht2, ht4] at hh
          rw [abCast_toFun_rfl]
          exact hh
        exact hcore hm1 (x (k - i.val)) hc1 hc2 _ _
      exact haux hsub _ _

-- ============================================================================
-- Section 6: Final Assembly (`OMA.solution`)
-- ============================================================================

private theorem main_proof : type_of% @OMA.S_mo_323065.main := by
  refine ⟨cyclic_isMixedOps, ?_, alexWhitney_comm_b, alexWhitney_not_comm_B, ?_⟩
  · intro X Y
    exact ⟨diag_isMixedOps X Y, tot_isMixedOps X Y⟩
  · intro M N sdr sh hsh_mor hsh0
    let Phi : SeriesMap N N := seriesComp (bplRetract sdr) sh
    let phiInv : SeriesMap N N := seriesInv Phi
    let aw : SeriesMap M N := seriesComp phiInv (bplRetract sdr)
    let H : SeriesHomotopy M M := seriesCompHomMap (bplHomotopy sdr) (seriesSub (seriesId M) (seriesComp sh aw))
    obtain ⟨haw_mor, haw0, haw_sh, hH_hom, haw_H, hH_sh, hH_H, haw1, hcoll⟩ :=
      pillar3_cyclic_aw M N sdr sh hsh_mor hsh0
    refine ⟨aw, H, haw_mor, haw0, haw_sh, hH_hom, haw_H, hH_sh, hH_H, haw1, hcoll, ?_, ?_, ?_, ?_⟩
    · intro n x
      exact negCyclicMap_comm_diff haw_mor n x
    · intro n y
      exact negCyclicMap_comm_diff hsh_mor n y
    · intro n y
      rw [negCyclicMap_comp, haw_sh, negCyclicMap_id]
    · intro n x k
      have h := negCyclicHomotopy_eq hH_hom n x k
      rw [negCyclicMap_id, ← negCyclicMap_comp] at h
      exact h

end OMA.S_mo_323065

theorem OMA.solution : type_of% @OMA.S_mo_323065.main :=
  OMA.S_mo_323065.main_proof
