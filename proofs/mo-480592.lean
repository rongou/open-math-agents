import OMAStatements.S_mo_480592

namespace OMA.P_mo_480592

open OMA.S_mo_480592

/-! ### Basic algebra of `evalList` and `SparseOp` -/

private lemma signOf_zero (K : CommRingData) (b : Bool) : signOf K b K.zero = K.zero := by
  cases b
  · rfl
  · exact K.neg_zero

private lemma signOf_add (K : CommRingData) (b : Bool) (x y : K.R) :
    signOf K b (K.add x y) = K.add (signOf K b x) (signOf K b y) := by
  cases b
  · rfl
  · exact K.neg_add x y

private lemma signOf_mul_left (K : CommRingData) (b : Bool) (x y : K.R) :
    K.mul (signOf K b x) y = signOf K b (K.mul x y) := by
  cases b
  · rfl
  · exact K.neg_mul x y

private lemma evalList_append {K : CommRingData} {A : Type}
    (xs ys : List (A × K.R)) (v : A → K.R) :
    evalList (xs ++ ys) v = K.add (evalList xs v) (evalList ys v) := by
  induction xs with
  | nil => exact (K.zero_add _).symm
  | cons p xs ih =>
    simp only [List.cons_append, evalList, ih, K.add_assoc]

private lemma evalList_zero {K : CommRingData} {A : Type} (xs : List (A × K.R)) :
    evalList xs (fun _ => K.zero) = K.zero := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    simp only [evalList, K.mul_zero, ih, K.add_zero]

private lemma evalList_add {K : CommRingData} {A : Type}
    (xs : List (A × K.R)) (v w : A → K.R) :
    evalList xs (fun a => K.add (v a) (w a)) = K.add (evalList xs v) (evalList xs w) := by
  induction xs with
  | nil => exact (K.zero_add K.zero).symm
  | cons p xs ih =>
    simp only [evalList, K.left_distrib, ih]
    rw [K.add_assoc, ← K.add_assoc (K.mul p.2 (w p.1)), K.add_comm (K.mul p.2 (w p.1)),
        K.add_assoc, ← K.add_assoc]

private lemma evalList_neg {K : CommRingData} {A : Type}
    (xs : List (A × K.R)) (v : A → K.R) :
    evalList xs (fun a => K.neg (v a)) = K.neg (evalList xs v) := by
  induction xs with
  | nil => exact K.neg_zero.symm
  | cons p xs ih =>
    simp only [evalList, K.mul_neg, ih, K.neg_add]

private lemma evalList_smul {K : CommRingData} {A : Type}
    (xs : List (A × K.R)) (r : K.R) (v : A → K.R) :
    evalList xs (fun a => K.mul r (v a)) = K.mul r (evalList xs v) := by
  induction xs with
  | nil => exact (K.mul_zero r).symm
  | cons p xs ih =>
    simp only [evalList, ih, K.left_distrib]
    congr 1
    rw [← K.mul_assoc, K.mul_comm p.2 r, K.mul_assoc]

private lemma evalList_map_mul {K : CommRingData} {A : Type}
    (xs : List (A × K.R)) (r : K.R) (v : A → K.R) :
    evalList (xs.map (fun q => (q.1, K.mul r q.2))) v = K.mul r (evalList xs v) := by
  induction xs with
  | nil => exact (K.mul_zero r).symm
  | cons q xs ih =>
    simp only [List.map_cons, evalList, ih, K.left_distrib, K.mul_assoc]

private lemma evalList_map_neg {K : CommRingData} {A : Type}
    (xs : List (A × K.R)) (v : A → K.R) :
    evalList (xs.map (fun q => (q.1, K.neg q.2))) v = K.neg (evalList xs v) := by
  induction xs with
  | nil => exact K.neg_zero.symm
  | cons q xs ih =>
    simp only [List.map_cons, evalList, ih, K.neg_mul, K.neg_add]

private lemma evalList_comm {K : CommRingData} {A B : Type}
    (xs : List (A × K.R)) (ys : List (B × K.R)) (v : A → B → K.R) :
    evalList xs (fun a => evalList ys (fun b => v a b)) =
    evalList ys (fun b => evalList xs (fun a => v a b)) := by
  induction xs with
  | nil => exact (evalList_zero ys).symm
  | cons p xs ih =>
    simp only [evalList]
    rw [ih, ← evalList_smul ys p.2 (fun b => v p.1 b), ← evalList_add ys]

private lemma evalList_congr {K : CommRingData} {A : Type}
    (xs : List (A × K.R)) (v w : A → K.R) (h : ∀ a c, (a, c) ∈ xs → v a = w a) :
    evalList xs v = evalList xs w := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    simp only [evalList]
    rw [h p.1 p.2 (List.Mem.head _)]
    congr 1
    exact ih (fun a c hm => h a c (List.Mem.tail _ hm))

private lemma evalOp_zero {K : CommRingData} {A B : Type} (v : A → K.R) (b : B) :
    evalOp (zeroOp : SparseOp K A B) v b = K.zero := rfl

private lemma evalOp_id {K : CommRingData} {A : Type} (v : A → K.R) (a : A) :
    evalOp (idOp : SparseOp K A A) v a = v a := by
  simp only [evalOp, idOp, evalList, K.one_mul, K.add_zero]

private lemma evalOp_add {K : CommRingData} {A B : Type}
    (f g : SparseOp K A B) (v : A → K.R) (b : B) :
    evalOp (addOp f g) v b = K.add (evalOp f v b) (evalOp g v b) :=
  evalList_append (f b) (g b) v

private lemma evalOp_neg {K : CommRingData} {A B : Type}
    (f : SparseOp K A B) (v : A → K.R) (b : B) :
    evalOp (negOp f) v b = K.neg (evalOp f v b) :=
  evalList_map_neg (f b) v

private lemma evalOp_comp {K : CommRingData} {A B C : Type}
    (f : SparseOp K B C) (g : SparseOp K A B) (v : A → K.R) (c : C) :
    evalOp (compOp f g) v c = evalOp f (evalOp g v) c := by
  simp only [evalOp, compOp]
  induction (f c) with
  | nil => rfl
  | cons p xs ih =>
    simp only [List.flatMap_cons, evalList_append, evalList_map_mul, evalList, ih]; rfl

private lemma evalOp_whiskerLeft {K : CommRingData} {A₁ A₂ B : Type}
    (f : SparseOp K A₁ A₂) (v : A₁ × B → K.R) (a₂ : A₂) (b : B) :
    evalOp (whiskerLeftOp f) v (a₂, b) = evalOp f (fun a₁ => v (a₁, b)) a₂ := by
  simp only [evalOp, whiskerLeftOp]
  induction (f a₂) with
  | nil => rfl
  | cons q xs ih => simp only [List.map_cons, evalList, ih]

private lemma evalOp_whiskerRightEven {K : CommRingData} {A B₁ B₂ : Type}
    (g : SparseOp K B₁ B₂) (v : A × B₁ → K.R) (a : A) (b₂ : B₂) :
    evalOp (whiskerRightEven g) v (a, b₂) = evalOp g (fun b₁ => v (a, b₁)) b₂ := by
  simp only [evalOp, whiskerRightEven]
  induction (g b₂) with
  | nil => rfl
  | cons q xs ih => simp only [List.map_cons, evalList, ih]

private lemma evalOp_whiskerRightOdd {K : CommRingData} {A B₁ B₂ : Type}
    (degA : A → Bool) (g : SparseOp K B₁ B₂) (v : A × B₁ → K.R) (a : A) (b₂ : B₂) :
    evalOp (whiskerRightOdd degA g) v (a, b₂) =
      signOf K (degA a) (evalOp g (fun b₁ => v (a, b₁)) b₂) := by
  simp only [evalOp, whiskerRightOdd]
  induction (g b₂) with
  | nil => exact (signOf_zero K (degA a)).symm
  | cons q xs ih =>
    simp only [List.map_cons, evalList]
    rw [ih, signOf_mul_left, signOf_add]

/-! ### `OpEq` congruence and composition laws -/

private lemma opEq_refl {K : CommRingData} {A B : Type} (f : SparseOp K A B) : OpEq f f :=
  fun _ _ => rfl

private lemma opEq_symm {K : CommRingData} {A B : Type} {f g : SparseOp K A B}
    (h : OpEq f g) : OpEq g f :=
  fun v b => (h v b).symm

private lemma opEq_trans {K : CommRingData} {A B : Type} {f g h : SparseOp K A B}
    (h1 : OpEq f g) (h2 : OpEq g h) : OpEq f h :=
  fun v b => (h1 v b).trans (h2 v b)

private lemma opEq_comp_congr {K : CommRingData} {A B C : Type}
    {f₁ f₂ : SparseOp K B C} {g₁ g₂ : SparseOp K A B}
    (hf : OpEq f₁ f₂) (hg : OpEq g₁ g₂) : OpEq (compOp f₁ g₁) (compOp f₂ g₂) := by
  intro v c
  rw [evalOp_comp, evalOp_comp, hf]
  congr 1; funext b; exact hg v b

private lemma opEq_comp_zero_left {K : CommRingData} {A B C : Type}
    (g : SparseOp K A B) : OpEq (compOp (zeroOp : SparseOp K B C) g) zeroOp := by
  intro v c
  rw [evalOp_comp, evalOp_zero, evalOp_zero]

private lemma opEq_comp_zero_right {K : CommRingData} {A B C : Type}
    (f : SparseOp K B C) : OpEq (compOp f (zeroOp : SparseOp K A B)) zeroOp := by
  intro v c
  rw [evalOp_comp, evalOp_zero]
  exact evalList_zero (f c)

private lemma opEq_comp_id_left {K : CommRingData} {A B : Type}
    (g : SparseOp K A B) : OpEq (compOp idOp g) g := by
  intro v b
  rw [evalOp_comp, evalOp_id]

private lemma opEq_comp_assoc {K : CommRingData} {A B C D : Type}
    (f : SparseOp K C D) (g : SparseOp K B C) (h : SparseOp K A B) :
    OpEq (compOp (compOp f g) h) (compOp f (compOp g h)) := by
  intro v d
  rw [evalOp_comp, evalOp_comp, evalOp_comp]
  congr 1; funext c; exact (evalOp_comp g h v c).symm

private lemma opEq_whiskerLeft_congr {K : CommRingData} {A₁ A₂ B : Type}
    {f₁ f₂ : SparseOp K A₁ A₂} (hf : OpEq f₁ f₂) :
    OpEq (whiskerLeftOp (B := B) f₁) (whiskerLeftOp f₂) := by
  intro v ⟨a, b⟩
  rw [evalOp_whiskerLeft, evalOp_whiskerLeft, hf]

private lemma opEq_whiskerRightEven_congr {K : CommRingData} {A B₁ B₂ : Type}
    {g₁ g₂ : SparseOp K B₁ B₂} (hg : OpEq g₁ g₂) :
    OpEq (whiskerRightEven (A := A) g₁) (whiskerRightEven g₂) := by
  intro v ⟨a, b⟩
  rw [evalOp_whiskerRightEven, evalOp_whiskerRightEven, hg]

private lemma opEq_whiskerRightOdd_congr {K : CommRingData} {A B₁ B₂ : Type}
    (degA : A → Bool) {g₁ g₂ : SparseOp K B₁ B₂} (hg : OpEq g₁ g₂) :
    OpEq (whiskerRightOdd degA g₁) (whiskerRightOdd degA g₂) := by
  intro v ⟨a, b⟩
  rw [evalOp_whiskerRightOdd, evalOp_whiskerRightOdd, hg]

/-! ### Whiskering commutation & anticommutation laws -/

private lemma whiskerLeft_comp {K : CommRingData} {A₁ A₂ A₃ B : Type}
    (f : SparseOp K A₂ A₃) (g : SparseOp K A₁ A₂) :
    OpEq (compOp (whiskerLeftOp (B := B) f) (whiskerLeftOp g)) (whiskerLeftOp (compOp f g)) := by
  intro v ⟨a₃, b⟩
  rw [evalOp_comp, evalOp_whiskerLeft, evalOp_whiskerLeft, evalOp_comp]
  congr 1; funext a₂; exact evalOp_whiskerLeft g v a₂ b

private lemma whiskerRightEven_comp {K : CommRingData} {A B₁ B₂ B₃ : Type}
    (f : SparseOp K B₂ B₃) (g : SparseOp K B₁ B₂) :
    OpEq (compOp (whiskerRightEven (A := A) f) (whiskerRightEven g))
      (whiskerRightEven (compOp f g)) := by
  intro v ⟨a, b₃⟩
  rw [evalOp_comp, evalOp_whiskerRightEven, evalOp_whiskerRightEven, evalOp_comp]
  congr 1; funext b₂; exact evalOp_whiskerRightEven g v a b₂

private lemma whiskerRightOdd_comp_odd {K : CommRingData} {A B₁ B₂ B₃ : Type}
    (degA : A → Bool) (f : SparseOp K B₂ B₃) (g : SparseOp K B₁ B₂) :
    OpEq (compOp (whiskerRightOdd degA f) (whiskerRightOdd degA g))
      (whiskerRightEven (compOp f g)) := by
  intro v ⟨a, b₃⟩
  rw [evalOp_comp, evalOp_whiskerRightOdd, evalOp_whiskerRightEven, evalOp_comp]
  have h1 : (fun b₂ => evalOp (whiskerRightOdd degA g) v (a, b₂)) =
      (fun b₂ => signOf K (degA a) (evalOp g (fun b₁ => v (a, b₁)) b₂)) := by
    funext b₂; exact evalOp_whiskerRightOdd degA g v a b₂
  rw [h1]
  cases hdeg : degA a
  · rfl
  · change K.neg (evalList (f b₃) (fun b₂ => K.neg (evalOp g (fun b₁ => v (a, b₁)) b₂))) = _
    rw [evalList_neg, K.neg_neg]
    rfl

private lemma whiskerRightEven_comp_odd {K : CommRingData} {A B₁ B₂ B₃ : Type}
    (degA : A → Bool) (f : SparseOp K B₂ B₃) (g : SparseOp K B₁ B₂) :
    OpEq (compOp (whiskerRightEven f) (whiskerRightOdd degA g))
      (whiskerRightOdd degA (compOp f g)) := by
  intro v ⟨a, b₃⟩
  rw [evalOp_comp, evalOp_whiskerRightEven, evalOp_whiskerRightOdd, evalOp_comp]
  have h1 : (fun b₂ => evalOp (whiskerRightOdd degA g) v (a, b₂)) =
      (fun b₂ => signOf K (degA a) (evalOp g (fun b₁ => v (a, b₁)) b₂)) := by
    funext b₂; exact evalOp_whiskerRightOdd degA g v a b₂
  rw [h1]
  cases hdeg : degA a
  · rfl
  · change evalList (f b₃) (fun b₂ => K.neg (evalOp g (fun b₁ => v (a, b₁)) b₂)) =
      K.neg (evalList (f b₃) (fun b₂ => evalOp g (fun b₁ => v (a, b₁)) b₂))
    exact evalList_neg _ _

private lemma whiskerRightOdd_comp_even {K : CommRingData} {A B₁ B₂ B₃ : Type}
    (degA : A → Bool) (f : SparseOp K B₂ B₃) (g : SparseOp K B₁ B₂) :
    OpEq (compOp (whiskerRightOdd degA f) (whiskerRightEven g))
      (whiskerRightOdd degA (compOp f g)) := by
  intro v ⟨a, b₃⟩
  rw [evalOp_comp, evalOp_whiskerRightOdd, evalOp_whiskerRightOdd, evalOp_comp]
  congr 1; congr 1; funext b₂; exact evalOp_whiskerRightEven g v a b₂

private lemma whiskerLeft_whiskerRightEven_comm {K : CommRingData} {A₁ A₂ B₁ B₂ : Type}
    (f : SparseOp K A₁ A₂) (g : SparseOp K B₁ B₂) :
    OpEq (compOp (whiskerLeftOp f) (whiskerRightEven g))
      (compOp (whiskerRightEven g) (whiskerLeftOp f)) := by
  intro v ⟨a₂, b₂⟩
  rw [evalOp_comp, evalOp_whiskerLeft, evalOp_comp, evalOp_whiskerRightEven]
  have h1 : (fun a₁ => evalOp (whiskerRightEven g) v (a₁, b₂)) =
      (fun a₁ => evalOp g (fun b₁ => v (a₁, b₁)) b₂) := by
    funext a₁; exact evalOp_whiskerRightEven g v a₁ b₂
  have h2 : (fun b₁ => evalOp (whiskerLeftOp f) v (a₂, b₁)) =
      (fun b₁ => evalOp f (fun a₁ => v (a₁, b₁)) a₂) := by
    funext b₁; exact evalOp_whiskerLeft f v a₂ b₁
  rw [h1, h2]
  exact evalList_comm (f a₂) (g b₂) (fun a₁ b₁ => v (a₁, b₁))

private lemma whiskerLeft_even_whiskerRightOdd_comm {K : CommRingData} {A₁ A₂ B₁ B₂ : Type}
    {degA₁ : A₁ → Bool} {degA₂ : A₂ → Bool}
    (f : SparseOp K A₁ A₂) (hf : IsEvenOp degA₁ degA₂ f) (g : SparseOp K B₁ B₂) :
    OpEq (compOp (whiskerLeftOp f) (whiskerRightOdd degA₁ g))
      (compOp (whiskerRightOdd degA₂ g) (whiskerLeftOp f)) := by
  intro v ⟨a₂, b₂⟩
  rw [evalOp_comp, evalOp_whiskerLeft, evalOp_comp, evalOp_whiskerRightOdd]
  have h1 : (fun a₁ => evalOp (whiskerRightOdd degA₁ g) v (a₁, b₂)) =
      (fun a₁ => signOf K (degA₁ a₁) (evalOp g (fun b₁ => v (a₁, b₁)) b₂)) := by
    funext a₁; exact evalOp_whiskerRightOdd degA₁ g v a₁ b₂
  have h2 : (fun b₁ => evalOp (whiskerLeftOp f) v (a₂, b₁)) =
      (fun b₁ => evalOp f (fun a₁ => v (a₁, b₁)) a₂) := by
    funext b₁; exact evalOp_whiskerLeft f v a₂ b₁
  rw [h1, h2]
  simp only [evalOp]
  rw [evalList_congr (f a₂)
    (fun a₁ => signOf K (degA₁ a₁) (evalList (g b₂) (fun b₁ => v (a₁, b₁))))
    (fun a₁ => signOf K (degA₂ a₂) (evalList (g b₂) (fun b₁ => v (a₁, b₁))))
    (fun a₁ c hm => by rw [hf a₂ a₁ c hm])]
  cases hdeg : degA₂ a₂
  · simp only [signOf]
    exact evalList_comm (f a₂) (g b₂) (fun a₁ b₁ => v (a₁, b₁))
  · change evalList (f a₂) (fun a₁ => K.neg (evalList (g b₂) (fun b₁ => v (a₁, b₁)))) =
      K.neg (evalList (g b₂) (fun b₁ => evalList (f a₂) (fun a₁ => v (a₁, b₁))))
    rw [evalList_neg, evalList_comm (f a₂) (g b₂) (fun a₁ b₁ => v (a₁, b₁))]

private lemma whiskerLeft_odd_whiskerRightOdd_anticomm {K : CommRingData} {A₁ A₂ B₁ B₂ : Type}
    {degA₁ : A₁ → Bool} {degA₂ : A₂ → Bool}
    (f : SparseOp K A₁ A₂) (hf : IsOddOp degA₁ degA₂ f) (g : SparseOp K B₁ B₂) :
    OpEq (addOp (compOp (whiskerLeftOp f) (whiskerRightOdd degA₁ g))
                (compOp (whiskerRightOdd degA₂ g) (whiskerLeftOp f)))
      zeroOp := by
  intro v ⟨a₂, b₂⟩
  rw [evalOp_add, evalOp_comp, evalOp_whiskerLeft, evalOp_comp, evalOp_whiskerRightOdd, evalOp_zero]
  have h1 : (fun a₁ => evalOp (whiskerRightOdd degA₁ g) v (a₁, b₂)) =
      (fun a₁ => signOf K (degA₁ a₁) (evalOp g (fun b₁ => v (a₁, b₁)) b₂)) := by
    funext a₁; exact evalOp_whiskerRightOdd degA₁ g v a₁ b₂
  have h2 : (fun b₁ => evalOp (whiskerLeftOp f) v (a₂, b₁)) =
      (fun b₁ => evalOp f (fun a₁ => v (a₁, b₁)) a₂) := by
    funext b₁; exact evalOp_whiskerLeft f v a₂ b₁
  rw [h1, h2]
  simp only [evalOp]
  rw [evalList_congr (f a₂)
    (fun a₁ => signOf K (degA₁ a₁) (evalList (g b₂) (fun b₁ => v (a₁, b₁))))
    (fun a₁ => signOf K (!(degA₂ a₂)) (evalList (g b₂) (fun b₁ => v (a₁, b₁))))
    (fun a₁ c hm => by rw [hf a₂ a₁ c hm])]
  have hcomm := evalList_comm (f a₂) (g b₂) (fun a₁ b₁ => v (a₁, b₁))
  cases hdeg : degA₂ a₂
  · change K.add (evalList (f a₂) (fun a₁ => K.neg (evalList (g b₂) (fun b₁ => v (a₁, b₁)))))
                 (evalList (g b₂) (fun b₁ => evalList (f a₂) (fun a₁ => v (a₁, b₁)))) = K.zero
    rw [evalList_neg, hcomm, K.add_left_neg]
  · change K.add (evalList (f a₂) (fun a₁ => evalList (g b₂) (fun b₁ => v (a₁, b₁))))
                 (K.neg (evalList (g b₂) (fun b₁ => evalList (f a₂) (fun a₁ => v (a₁, b₁))))) = K.zero
    rw [hcomm, K.add_comm, K.add_left_neg]

/-! ### Binary tensor product lemmas (purely on `A × B`, zero `PowB` transparency friction) -/

private lemma bin_tensorEven_comp {K : CommRingData} {A₁ A₂ A₃ B₁ B₂ B₃ : Type}
    (f₁ : SparseOp K A₂ A₃) (g₁ : SparseOp K A₁ A₂)
    (f₂ : SparseOp K B₂ B₃) (g₂ : SparseOp K B₁ B₂) :
    OpEq (compOp (tensorEvenOp f₁ f₂) (tensorEvenOp g₁ g₂))
         (tensorEvenOp (compOp f₁ g₁) (compOp f₂ g₂)) := by
  simp only [tensorEvenOp]
  refine opEq_trans (opEq_comp_assoc _ _ _) ?_
  refine opEq_trans (opEq_comp_congr (opEq_refl _) (opEq_symm (opEq_comp_assoc _ _ _))) ?_
  refine opEq_trans (opEq_comp_congr (opEq_refl _)
    (opEq_comp_congr (opEq_symm (whiskerLeft_whiskerRightEven_comm g₁ f₂)) (opEq_refl _))) ?_
  refine opEq_trans (opEq_comp_congr (opEq_refl _) (opEq_comp_assoc _ _ _)) ?_
  refine opEq_trans (opEq_symm (opEq_comp_assoc _ _ _)) ?_
  exact opEq_comp_congr (whiskerLeft_comp f₁ g₁) (whiskerRightEven_comp f₂ g₂)

private lemma bin_diff_sq {K : CommRingData} {A B : Type} (degA : A → Bool)
    (dA : SparseOp K A A) (hdA_odd : IsOddOp degA degA dA) (hdA_sq : OpEq (compOp dA dA) zeroOp)
    (dB : SparseOp K B B) (hdB_sq : OpEq (compOp dB dB) zeroOp) :
    OpEq (compOp (addOp (whiskerLeftOp dA) (whiskerRightOdd degA dB))
                 (addOp (whiskerLeftOp dA) (whiskerRightOdd degA dB))) zeroOp := by
  intro v p
  rw [evalOp_comp, evalOp_add, evalOp_zero]
  have hsum : evalOp (addOp (whiskerLeftOp dA) (whiskerRightOdd degA dB)) v =
      (fun x => K.add (evalOp (whiskerLeftOp dA) v x) (evalOp (whiskerRightOdd degA dB) v x)) :=
    funext (evalOp_add _ _ v)
  rw [hsum]
  change K.add (evalList (whiskerLeftOp dA p) _) (evalList (whiskerRightOdd degA dB p) _) = K.zero
  rw [evalList_add, evalList_add]
  have hLL : evalOp (whiskerLeftOp dA) (evalOp (whiskerLeftOp dA) v) p = K.zero := by
    rw [← evalOp_comp, whiskerLeft_comp, evalOp_whiskerLeft, hdA_sq, evalOp_zero]
  have hRR : evalOp (whiskerRightOdd degA dB) (evalOp (whiskerRightOdd degA dB) v) p = K.zero := by
    rw [← evalOp_comp, whiskerRightOdd_comp_odd, evalOp_whiskerRightEven, hdB_sq, evalOp_zero]
  have hMix : K.add (evalOp (whiskerLeftOp dA) (evalOp (whiskerRightOdd degA dB) v) p)
                    (evalOp (whiskerRightOdd degA dB) (evalOp (whiskerLeftOp dA) v) p) = K.zero := by
    have h := whiskerLeft_odd_whiskerRightOdd_anticomm dA hdA_odd dB v p
    rw [evalOp_add, evalOp_comp, evalOp_comp, evalOp_zero] at h
    exact h
  change K.add (K.add (evalOp (whiskerLeftOp dA) (evalOp (whiskerLeftOp dA) v) p)
                      (evalOp (whiskerLeftOp dA) (evalOp (whiskerRightOdd degA dB) v) p))
               (K.add (evalOp (whiskerRightOdd degA dB) (evalOp (whiskerLeftOp dA) v) p)
                      (evalOp (whiskerRightOdd degA dB) (evalOp (whiskerRightOdd degA dB) v) p)) = K.zero
  rw [hLL, hRR, K.zero_add, K.add_zero, hMix]

private lemma bin_diff_chain {K : CommRingData} {A₁ A₂ B₁ B₂ : Type}
    (degA₁ : A₁ → Bool) (degA₂ : A₂ → Bool)
    (dA₁ : SparseOp K A₁ A₁) (dA₂ : SparseOp K A₂ A₂)
    (dB₁ : SparseOp K B₁ B₁) (dB₂ : SparseOp K B₂ B₂)
    (f : SparseOp K A₁ A₂) (hf_even : IsEvenOp degA₁ degA₂ f)
    (hf_chain : OpEq (compOp dA₂ f) (compOp f dA₁))
    (g : SparseOp K B₁ B₂) (hg_chain : OpEq (compOp dB₂ g) (compOp g dB₁)) :
    OpEq (compOp (addOp (whiskerLeftOp dA₂) (whiskerRightOdd degA₂ dB₂)) (tensorEvenOp f g))
         (compOp (tensorEvenOp f g) (addOp (whiskerLeftOp dA₁) (whiskerRightOdd degA₁ dB₁))) := by
  intro v p
  simp only [tensorEvenOp]
  have hL : OpEq (compOp (whiskerLeftOp dA₂) (compOp (whiskerLeftOp f) (whiskerRightEven g)))
                 (compOp (compOp (whiskerLeftOp f) (whiskerRightEven g)) (whiskerLeftOp dA₁)) := by
    refine opEq_trans (opEq_symm (opEq_comp_assoc _ _ _)) ?_
    refine opEq_trans (opEq_comp_congr (whiskerLeft_comp dA₂ f) (opEq_refl _)) ?_
    refine opEq_trans (opEq_comp_congr (opEq_whiskerLeft_congr hf_chain) (opEq_refl _)) ?_
    refine opEq_trans (opEq_comp_congr (opEq_symm (whiskerLeft_comp f dA₁)) (opEq_refl _)) ?_
    refine opEq_trans (opEq_comp_assoc _ _ _) ?_
    refine opEq_trans (opEq_comp_congr (opEq_refl _) (whiskerLeft_whiskerRightEven_comm dA₁ g)) ?_
    exact opEq_symm (opEq_comp_assoc _ _ _)
  have hR : OpEq (compOp (whiskerRightOdd degA₂ dB₂) (compOp (whiskerLeftOp f) (whiskerRightEven g)))
                 (compOp (compOp (whiskerLeftOp f) (whiskerRightEven g)) (whiskerRightOdd degA₁ dB₁)) := by
    refine opEq_trans (opEq_symm (opEq_comp_assoc _ _ _)) ?_
    refine opEq_trans (opEq_comp_congr (opEq_symm (whiskerLeft_even_whiskerRightOdd_comm f hf_even dB₂)) (opEq_refl _)) ?_
    refine opEq_trans (opEq_comp_assoc _ _ _) ?_
    refine opEq_trans (opEq_comp_congr (opEq_refl _) (whiskerRightOdd_comp_even degA₁ dB₂ g)) ?_
    refine opEq_trans (opEq_comp_congr (opEq_refl _) (opEq_whiskerRightOdd_congr degA₁ hg_chain)) ?_
    refine opEq_trans (opEq_comp_congr (opEq_refl _) (opEq_symm (whiskerRightEven_comp_odd degA₁ g dB₁))) ?_
    exact opEq_symm (opEq_comp_assoc _ _ _)
  rw [evalOp_comp, evalOp_add, ← evalOp_comp (whiskerLeftOp dA₂), ← evalOp_comp (whiskerRightOdd degA₂ dB₂)]
  rw [hL, hR]
  rw [evalOp_comp (compOp (whiskerLeftOp f) (whiskerRightEven g)) (whiskerLeftOp dA₁),
      evalOp_comp (compOp (whiskerLeftOp f) (whiskerRightEven g)) (whiskerRightOdd degA₁ dB₁),
      evalOp_comp (compOp (whiskerLeftOp f) (whiskerRightEven g)) (addOp _ _)]
  have hsum : evalOp (addOp (whiskerLeftOp dA₁) (whiskerRightOdd degA₁ dB₁)) v =
      (fun x => K.add (evalOp (whiskerLeftOp dA₁) v x) (evalOp (whiskerRightOdd degA₁ dB₁) v x)) :=
    funext (evalOp_add _ _ v)
  rw [hsum]
  exact (evalList_add _ _ _).symm

private lemma bin_homotopy {K : CommRingData} {A B : Type} (degA : A → Bool)
    (dA hA ipA : SparseOp K A A)
    (hdA_odd : IsOddOp degA degA dA) (hhA_odd : IsOddOp degA degA hA)
    (hHomA : OpEq (addOp (compOp dA hA) (compOp hA dA)) (addOp idOp (negOp ipA)))
    (dB hB ipB : SparseOp K B B)
    (hipB_chain : OpEq (compOp dB ipB) (compOp ipB dB))
    (hHomB : OpEq (addOp (compOp dB hB) (compOp hB dB)) (addOp idOp (negOp ipB))) :
    OpEq (addOp (compOp (addOp (whiskerLeftOp dA) (whiskerRightOdd degA dB))
                        (addOp (tensorOddEvenOp hA ipB) (whiskerRightOdd degA hB)))
                (compOp (addOp (tensorOddEvenOp hA ipB) (whiskerRightOdd degA hB))
                        (addOp (whiskerLeftOp dA) (whiskerRightOdd degA dB))))
         (addOp idOp (negOp (tensorEvenOp ipA ipB))) := by
  intro v p
  let dL := whiskerLeftOp (B := B) dA
  let dR := whiskerRightOdd degA dB
  let hL := compOp (whiskerLeftOp hA) (whiskerRightEven ipB)
  let hR := whiskerRightOdd degA hB
  have expand : ∀ (X₁ X₂ Y₁ Y₂ : SparseOp K (A × B) (A × B)),
      evalOp (compOp (addOp X₁ X₂) (addOp Y₁ Y₂)) v p =
      K.add (K.add (evalOp (compOp X₁ Y₁) v p) (evalOp (compOp X₁ Y₂) v p))
            (K.add (evalOp (compOp X₂ Y₁) v p) (evalOp (compOp X₂ Y₂) v p)) := by
    intro X₁ X₂ Y₁ Y₂
    rw [evalOp_comp, evalOp_add]
    have hY : evalOp (addOp Y₁ Y₂) v =
        (fun x => K.add (evalOp Y₁ v x) (evalOp Y₂ v x)) :=
      funext (evalOp_add Y₁ Y₂ v)
    rw [hY]
    change K.add (evalList (X₁ p) (fun x => K.add (evalOp Y₁ v x) (evalOp Y₂ v x)))
                 (evalList (X₂ p) (fun x => K.add (evalOp Y₁ v x) (evalOp Y₂ v x))) = _
    rw [evalList_add, evalList_add]
    rw [evalOp_comp X₁ Y₁, evalOp_comp X₁ Y₂, evalOp_comp X₂ Y₁, evalOp_comp X₂ Y₂]
    rfl
  simp only [tensorOddEvenOp, tensorEvenOp]
  rw [evalOp_add, expand dL dR hL hR, expand hL hR dL dR]
  have h1 : K.add (evalOp (compOp dL hL) v p) (evalOp (compOp hL dL) v p) =
      K.add (evalOp (whiskerRightEven ipB) v p)
            (K.neg (evalOp (compOp (whiskerLeftOp ipA) (whiskerRightEven ipB)) v p)) := by
    have hdLhL : OpEq (compOp dL hL) (compOp (whiskerLeftOp (compOp dA hA)) (whiskerRightEven ipB)) :=
      opEq_trans (opEq_symm (opEq_comp_assoc _ _ _)) (opEq_comp_congr (whiskerLeft_comp _ _) (opEq_refl _))
    have hhLdL : OpEq (compOp hL dL) (compOp (whiskerLeftOp (compOp hA dA)) (whiskerRightEven ipB)) :=
      opEq_trans (opEq_comp_assoc _ _ _)
        (opEq_trans (opEq_comp_congr (opEq_refl _) (opEq_symm (whiskerLeft_whiskerRightEven_comm dA ipB)))
          (opEq_trans (opEq_symm (opEq_comp_assoc _ _ _)) (opEq_comp_congr (whiskerLeft_comp _ _) (opEq_refl _))))
    rw [hdLhL, hhLdL]
    rcases p with ⟨a, b⟩
    rw [evalOp_comp, evalOp_comp, evalOp_whiskerLeft, evalOp_whiskerLeft]
    rw [← evalOp_add, hHomA, evalOp_add, evalOp_id, evalOp_neg, evalOp_comp, evalOp_whiskerLeft]
  have h2 : K.add (evalOp (compOp dL hR) v p) (evalOp (compOp hR dL) v p) = K.zero := by
    have h := whiskerLeft_odd_whiskerRightOdd_anticomm dA hdA_odd hB v p
    rw [evalOp_add, evalOp_zero] at h; exact h
  have h3 : K.add (evalOp (compOp dR hL) v p) (evalOp (compOp hL dR) v p) = K.zero := by
    have hEqA : OpEq (compOp dR hL) (compOp (compOp dR (whiskerLeftOp hA)) (whiskerRightEven ipB)) :=
      opEq_symm (opEq_comp_assoc _ _ _)
    have hEqB : OpEq (compOp hL dR) (compOp (compOp (whiskerLeftOp hA) dR) (whiskerRightEven ipB)) := by
      refine opEq_trans (opEq_comp_assoc _ _ _) ?_
      refine opEq_trans (opEq_comp_congr (opEq_refl _) (whiskerRightEven_comp_odd degA ipB dB)) ?_
      refine opEq_trans (opEq_comp_congr (opEq_refl _) (opEq_whiskerRightOdd_congr degA (opEq_symm hipB_chain))) ?_
      refine opEq_trans (opEq_comp_congr (opEq_refl _) (opEq_symm (whiskerRightOdd_comp_even degA dB ipB))) ?_
      exact opEq_symm (opEq_comp_assoc _ _ _)
    rw [hEqA, hEqB, evalOp_comp (compOp dR (whiskerLeftOp hA)), evalOp_comp (compOp (whiskerLeftOp hA) dR), ← evalOp_add]
    have hanti := whiskerLeft_odd_whiskerRightOdd_anticomm hA hhA_odd dB
      (evalOp (whiskerRightEven ipB) v) p
    rw [evalOp_add, K.add_comm, ← evalOp_add] at hanti
    rw [hanti, evalOp_zero]
  have h4 : K.add (evalOp (compOp dR hR) v p) (evalOp (compOp hR dR) v p) =
      K.add (evalOp idOp v p) (K.neg (evalOp (whiskerRightEven ipB) v p)) := by
    rw [whiskerRightOdd_comp_odd, whiskerRightOdd_comp_odd]
    rcases p with ⟨a, b⟩
    rw [evalOp_whiskerRightEven, evalOp_whiskerRightEven, ← evalOp_add]
    rw [hHomB, evalOp_add, evalOp_id, evalOp_neg, evalOp_id, evalOp_whiskerRightEven]
  have h8 : ∀ x1 x2 x3 x4 y1 y2 y3 y4 : K.R,
      K.add (K.add (K.add x1 x2) (K.add x3 x4)) (K.add (K.add y1 y2) (K.add y3 y4)) =
      K.add (K.add (K.add x1 y1) (K.add x4 y4)) (K.add (K.add x2 y3) (K.add x3 y2)) := by
    intro x1 x2 x3 x4 y1 y2 y3 y4
    have hswap : ∀ a b c d : K.R,
        K.add (K.add a b) (K.add c d) = K.add (K.add a c) (K.add b d) := by
      intro a b c d
      rw [K.add_assoc, ← K.add_assoc b c d, K.add_comm b c, K.add_assoc c b d, ← K.add_assoc]
    have s1 : K.add (K.add x1 x2) (K.add x3 x4) = K.add (K.add x1 x4) (K.add x2 x3) := by
      rw [hswap x1 x2 x3 x4, K.add_comm x2 x4, ← hswap x1 x4 x3 x2, K.add_comm x3 x2]
    have s2 : K.add (K.add y1 y2) (K.add y3 y4) = K.add (K.add y1 y4) (K.add y3 y2) := by
      rw [hswap y1 y2 y3 y4, K.add_comm y2 y4, ← hswap y1 y4 y3 y2]
    rw [s1, s2, hswap, hswap x1 x4 y1 y4, hswap x2 x3 y3 y2]
  rw [h8, h1, h2, h3, h4, K.add_zero, K.add_zero, evalOp_add, evalOp_neg]
  let M := evalOp (whiskerRightEven ipB) v p
  let N := evalOp (compOp (whiskerLeftOp ipA) (whiskerRightEven ipB)) v p
  let I := evalOp idOp v p
  rw [K.add_comm (K.add M (K.neg N)) (K.add I (K.neg M)),
      K.add_assoc, ← K.add_assoc (K.neg M) M (K.neg N), K.add_left_neg, K.zero_add]

private lemma bin_side_p_h {K : CommRingData} {A B HA HB : Type} (degA : A → Bool)
    (pA : SparseOp K A HA) (hA : SparseOp K A A) (hpAhA : OpEq (compOp pA hA) zeroOp)
    (pB : SparseOp K B HB) (hB ipB : SparseOp K B B) (hpBhB : OpEq (compOp pB hB) zeroOp) :
    OpEq (compOp (tensorEvenOp pA pB) (addOp (tensorOddEvenOp hA ipB) (whiskerRightOdd degA hB)))
         zeroOp := by
  intro v p
  simp only [tensorEvenOp, tensorOddEvenOp]
  rw [evalOp_comp, evalOp_zero]
  have hsum : evalOp (addOp
      (compOp (whiskerLeftOp hA) (whiskerRightEven ipB))
      (whiskerRightOdd degA hB)) v =
    (fun x => K.add
      (evalOp (compOp (whiskerLeftOp hA) (whiskerRightEven ipB)) v x)
      (evalOp (whiskerRightOdd degA hB) v x)) :=
    funext (evalOp_add _ _ v)
  rw [hsum]
  change evalList (compOp (whiskerLeftOp pA) (whiskerRightEven pB) p) _ = K.zero
  rw [evalList_add]
  have h1 : evalOp (compOp (compOp (whiskerLeftOp pA) (whiskerRightEven pB))
      (compOp (whiskerLeftOp hA) (whiskerRightEven ipB))) v p = K.zero := by
    have hb := bin_tensorEven_comp pA hA pB ipB v p
    simp only [tensorEvenOp] at hb
    rw [hb, evalOp_comp, evalOp_whiskerLeft, hpAhA, evalOp_zero]
  have h2 : evalOp (compOp (compOp (whiskerLeftOp pA) (whiskerRightEven pB))
      (whiskerRightOdd degA hB)) v p = K.zero := by
    rw [opEq_comp_assoc, opEq_comp_congr (opEq_refl _) (whiskerRightEven_comp_odd degA pB hB)]
    rw [evalOp_comp, evalOp_whiskerLeft]
    have hz : (fun a => evalOp (whiskerRightOdd degA (compOp pB hB)) v (a, p.2)) =
        (fun _ => K.zero) := by
      funext a; rw [evalOp_whiskerRightOdd, hpBhB, evalOp_zero, signOf_zero]
    rw [hz]; exact evalList_zero _
  change K.add
    (evalOp (compOp (whiskerLeftOp pA) (whiskerRightEven pB))
      (evalOp (compOp (whiskerLeftOp hA) (whiskerRightEven ipB)) v) p)
    (evalOp (compOp (whiskerLeftOp pA) (whiskerRightEven pB))
      (evalOp (whiskerRightOdd degA hB) v) p) = K.zero
  rw [← evalOp_comp (compOp (whiskerLeftOp pA) (whiskerRightEven pB)),
      ← evalOp_comp (compOp (whiskerLeftOp pA) (whiskerRightEven pB)), h1, h2, K.add_zero]

private lemma bin_side_h_i {K : CommRingData} {A B HA HB : Type}
    (degA : A → Bool) (degHA : HA → Bool)
    (iA : SparseOp K HA A) (hiA_even : IsEvenOp degHA degA iA)
    (hA : SparseOp K A A) (hhAiA : OpEq (compOp hA iA) zeroOp)
    (iB : SparseOp K HB B) (hB ipB : SparseOp K B B) (hhBiB : OpEq (compOp hB iB) zeroOp) :
    OpEq (compOp (addOp (tensorOddEvenOp hA ipB) (whiskerRightOdd degA hB)) (tensorEvenOp iA iB))
         zeroOp := by
  intro v p
  simp only [tensorEvenOp, tensorOddEvenOp]
  rw [evalOp_comp, evalOp_add, evalOp_zero]
  have h1 : evalOp (compOp (compOp (whiskerLeftOp hA) (whiskerRightEven ipB))
      (compOp (whiskerLeftOp iA) (whiskerRightEven iB))) v p = K.zero := by
    have hb := bin_tensorEven_comp hA iA ipB iB v p
    simp only [tensorEvenOp] at hb
    rw [hb, evalOp_comp, evalOp_whiskerLeft, hhAiA, evalOp_zero]
  have h2 : evalOp (compOp (whiskerRightOdd degA hB)
      (compOp (whiskerLeftOp iA) (whiskerRightEven iB))) v p = K.zero := by
    rw [← opEq_comp_assoc,
        opEq_comp_congr (opEq_symm (whiskerLeft_even_whiskerRightOdd_comm iA hiA_even hB)) (opEq_refl _),
        opEq_comp_assoc,
        opEq_comp_congr (opEq_refl _) (whiskerRightOdd_comp_even degHA hB iB)]
    rw [evalOp_comp, evalOp_whiskerLeft]
    have hz : (fun a => evalOp (whiskerRightOdd degHA (compOp hB iB)) v (a, p.2)) =
        (fun _ => K.zero) := by
      funext a; rw [evalOp_whiskerRightOdd, hhBiB, evalOp_zero, signOf_zero]
    rw [hz]; exact evalList_zero _
  rw [← evalOp_comp, ← evalOp_comp, h1, h2, K.add_zero]

private lemma bin_side_h_sq {K : CommRingData} {A B : Type} (degA : A → Bool)
    (hA : SparseOp K A A) (hhA_odd : IsOddOp degA degA hA) (hhA_sq : OpEq (compOp hA hA) zeroOp)
    (hB ipB : SparseOp K B B)
    (hhB_sq : OpEq (compOp hB hB) zeroOp)
    (hipB_hB : OpEq (compOp ipB hB) zeroOp)
    (hhB_ipB : OpEq (compOp hB ipB) zeroOp) :
    OpEq (compOp (addOp (tensorOddEvenOp hA ipB) (whiskerRightOdd degA hB))
                 (addOp (tensorOddEvenOp hA ipB) (whiskerRightOdd degA hB))) zeroOp := by
  intro v p
  simp only [tensorOddEvenOp]
  let hL := compOp (whiskerLeftOp hA) (whiskerRightEven ipB)
  let hR := whiskerRightOdd degA hB
  rw [evalOp_comp, evalOp_add, evalOp_zero]
  have hsum : evalOp (addOp hL hR) v =
      (fun x => K.add (evalOp hL v x) (evalOp hR v x)) :=
    funext (evalOp_add hL hR v)
  rw [hsum]
  change K.add (evalList (hL p) (fun x => K.add (evalOp hL v x) (evalOp hR v x)))
               (evalList (hR p) (fun x => K.add (evalOp hL v x) (evalOp hR v x))) = K.zero
  rw [evalList_add, evalList_add]
  have hLL : evalOp (compOp hL hL) v p = K.zero := by
    have hb := bin_tensorEven_comp hA hA ipB ipB v p
    simp only [tensorEvenOp] at hb
    rw [hb, evalOp_comp, evalOp_whiskerLeft, hhA_sq, evalOp_zero]
  have hLR : evalOp (compOp hL hR) v p = K.zero := by
    rw [opEq_comp_assoc, opEq_comp_congr (opEq_refl _) (whiskerRightEven_comp_odd degA ipB hB)]
    rw [evalOp_comp, evalOp_whiskerLeft]
    have hz : (fun a => evalOp (whiskerRightOdd degA (compOp ipB hB)) v (a, p.2)) =
        (fun _ => K.zero) := by
      funext a; rw [evalOp_whiskerRightOdd, hipB_hB, evalOp_zero, signOf_zero]
    rw [hz]; exact evalList_zero _
  have hRL : evalOp (compOp hR hL) v p = K.zero := by
    have ha : OpEq (compOp hR (whiskerLeftOp hA)) (negOp (compOp (whiskerLeftOp hA) hR)) := by
      intro w x
      have hanti := whiskerLeft_odd_whiskerRightOdd_anticomm hA hhA_odd hB w x
      rw [evalOp_add, evalOp_zero] at hanti
      rw [evalOp_neg]
      have hsub := congrArg (K.add (K.neg (evalOp (compOp (whiskerLeftOp hA) hR) w x))) hanti
      rw [← K.add_assoc, K.add_left_neg, K.zero_add, K.add_zero] at hsub
      exact hsub
    rw [← opEq_comp_assoc, opEq_comp_congr ha (opEq_refl _)]
    rw [evalOp_comp, evalOp_neg, ← evalOp_comp, opEq_comp_assoc,
        opEq_comp_congr (opEq_refl _) (whiskerRightOdd_comp_even degA hB ipB)]
    rw [evalOp_comp, evalOp_whiskerLeft]
    have hz : (fun a => evalOp (whiskerRightOdd degA (compOp hB ipB)) v (a, p.2)) =
        (fun _ => K.zero) := by
      funext a; rw [evalOp_whiskerRightOdd, hhB_ipB, evalOp_zero, signOf_zero]
    rw [hz]
    change K.neg (evalList (hA p.1) (fun _ => K.zero)) = K.zero
    rw [evalList_zero, K.neg_zero]
  have hRR : evalOp (compOp hR hR) v p = K.zero := by
    rw [whiskerRightOdd_comp_odd, evalOp_whiskerRightEven, hhB_sq, evalOp_zero]
  change K.add
    (K.add (evalOp hL (evalOp hL v) p) (evalOp hL (evalOp hR v) p))
    (K.add (evalOp hR (evalOp hL v) p) (evalOp hR (evalOp hR v) p)) = K.zero
  rw [← evalOp_comp hL hL, ← evalOp_comp hL hR, ← evalOp_comp hR hL, ← evalOp_comp hR hR,
      hLL, hLR, hRL, hRR, K.add_zero, K.add_zero]

/-! ### Part 1: 1-line inductions on `k` via the binary tensor lemmas -/

private lemma powEvenOp_comp {K : CommRingData} {A B C : Type}
    (f : SparseOp K B C) (g : SparseOp K A B) :
    ∀ k : Nat, OpEq (compOp (powEvenOp f k) (powEvenOp g k)) (powEvenOp (compOp f g) k)
  | 0 => opEq_comp_id_left (idOp : SparseOp K Unit Unit)
  | k + 1 =>
    opEq_trans (bin_tensorEven_comp f g (powEvenOp f k) (powEvenOp g k))
      (opEq_comp_congr (opEq_refl _) (opEq_whiskerRightEven_congr (powEvenOp_comp f g k)))

private lemma powEvenOp_congr {K : CommRingData} {A B : Type}
    {f₁ f₂ : SparseOp K A B} (hf : OpEq f₁ f₂) :
    ∀ k : Nat, OpEq (powEvenOp f₁ k) (powEvenOp f₂ k)
  | 0 => opEq_refl _
  | k + 1 =>
    opEq_comp_congr (opEq_whiskerLeft_congr hf) (opEq_whiskerRightEven_congr (powEvenOp_congr hf k))

private lemma bin_tensorEven_id {K : CommRingData} {A B : Type}
    (g : SparseOp K B B) (hg : OpEq g idOp) :
    OpEq (tensorEvenOp (idOp : SparseOp K A A) g) idOp := by
  intro v ⟨a, b⟩
  simp only [tensorEvenOp]
  rw [evalOp_comp, evalOp_whiskerLeft, evalOp_id, evalOp_whiskerRightEven, hg, evalOp_id, evalOp_id]

private lemma powEvenOp_id {K : CommRingData} {A : Type} :
    ∀ k : Nat, OpEq (powEvenOp (idOp : SparseOp K A A) k) idOp
  | 0 => opEq_refl _
  | k + 1 => bin_tensorEven_id (powEvenOp idOp k) (powEvenOp_id k)

private lemma powDiff_sq {K : CommRingData} (C : GradedComplex K) :
    ∀ k : Nat, OpEq (compOp (powDiff C k) (powDiff C k)) zeroOp
  | 0 => fun _ _ => rfl
  | k + 1 => bin_diff_sq C.deg C.d C.d_odd C.d_sq (powDiff C k) (powDiff_sq C k)

private lemma powDiff_chain {K : CommRingData} {C D : GradedComplex K}
    (f : SparseOp K C.B D.B) (hf_even : IsEvenOp C.deg D.deg f)
    (hf_chain : OpEq (compOp D.d f) (compOp f C.d)) :
    ∀ k : Nat, OpEq (compOp (powDiff D k) (powEvenOp f k))
                    (compOp (powEvenOp f k) (powDiff C k))
  | 0 => opEq_trans (opEq_comp_zero_left (idOp : SparseOp K Unit Unit))
      (opEq_symm (opEq_comp_zero_right (idOp : SparseOp K Unit Unit)))
  | k + 1 => bin_diff_chain C.deg D.deg C.d D.d (powDiff C k) (powDiff D k)
      f hf_even hf_chain (powEvenOp f k) (powDiff_chain f hf_even hf_chain k)

private lemma comp_ip_even {K : CommRingData} (R : DeformationRetract K) :
    IsEvenOp R.A.deg R.A.deg (compOp R.i R.p) := by
  intro a₂ a₁ c hm
  simp only [compOp, List.mem_flatMap, List.mem_map] at hm
  rcases hm with ⟨⟨h, r⟩, hmi, ⟨a', s⟩, hmp, heq⟩
  cases heq
  exact (R.p_even h a' s hmp).trans (R.i_even a₂ h r hmi)

private lemma comp_ip_chain {K : CommRingData} (R : DeformationRetract K) :
    OpEq (compOp R.A.d (compOp R.i R.p)) (compOp (compOp R.i R.p) R.A.d) :=
  opEq_trans (opEq_symm (opEq_comp_assoc _ _ _))
    (opEq_trans (opEq_comp_congr R.i_chain (opEq_refl _))
      (opEq_trans (opEq_comp_assoc _ _ _)
        (opEq_trans (opEq_comp_congr (opEq_refl _) R.p_chain)
          (opEq_symm (opEq_comp_assoc _ _ _)))))

private lemma levelHomotopy_homotopy {K : CommRingData} (R : DeformationRetract K) :
    ∀ k : Nat,
      OpEq (addOp (compOp (powDiff R.A k) (levelHomotopy R k))
                  (compOp (levelHomotopy R k) (powDiff R.A k)))
           (addOp idOp (negOp (powEvenOp (compOp R.i R.p) k)))
  | 0 => fun v a => by
    change K.zero = K.add (K.mul K.one (v a)) (K.add (K.mul (K.neg K.one) (v a)) K.zero)
    rw [K.one_mul, K.neg_mul, K.one_mul, K.add_zero, K.add_comm, K.add_left_neg]
  | k + 1 =>
    bin_homotopy R.A.deg R.A.d R.h (compOp R.i R.p) R.A.d_odd R.h_odd R.homotopy
      (powDiff R.A k) (levelHomotopy R k) (powEvenOp (compOp R.i R.p) k)
      (powDiff_chain (compOp R.i R.p) (comp_ip_even R) (comp_ip_chain R) k)
      (levelHomotopy_homotopy R k)

private lemma levelHomotopy_side_p_h {K : CommRingData} (R : DeformationRetract K) :
    ∀ k : Nat, OpEq (compOp (powEvenOp R.p k) (levelHomotopy R k)) zeroOp
  | 0 => opEq_comp_zero_right (idOp : SparseOp K Unit Unit)
  | k + 1 =>
    bin_side_p_h R.A.deg R.p R.h R.side_p_h (powEvenOp R.p k) (levelHomotopy R k)
      (powEvenOp (compOp R.i R.p) k) (levelHomotopy_side_p_h R k)

private lemma levelHomotopy_side_h_i {K : CommRingData} (R : DeformationRetract K) :
    ∀ k : Nat, OpEq (compOp (levelHomotopy R k) (powEvenOp R.i k)) zeroOp
  | 0 => opEq_comp_zero_left (idOp : SparseOp K Unit Unit)
  | k + 1 =>
    bin_side_h_i R.A.deg R.H.deg R.i R.i_even R.h R.side_h_i (powEvenOp R.i k) (levelHomotopy R k)
      (powEvenOp (compOp R.i R.p) k) (levelHomotopy_side_h_i R k)

private lemma levelHomotopy_side_h_sq {K : CommRingData} (R : DeformationRetract K) :
    ∀ k : Nat, OpEq (compOp (levelHomotopy R k) (levelHomotopy R k)) zeroOp
  | 0 => fun _ _ => rfl
  | k + 1 =>
    have hipk_h : OpEq (compOp (powEvenOp (compOp R.i R.p) k) (levelHomotopy R k)) zeroOp :=
      opEq_trans (opEq_comp_congr (opEq_symm (powEvenOp_comp R.i R.p k)) (opEq_refl _))
        (opEq_trans (opEq_comp_assoc _ _ _)
          (opEq_trans (opEq_comp_congr (opEq_refl _) (levelHomotopy_side_p_h R k))
            (opEq_comp_zero_right _)))
    have hh_ipk : OpEq (compOp (levelHomotopy R k) (powEvenOp (compOp R.i R.p) k)) zeroOp :=
      opEq_trans (opEq_comp_congr (opEq_refl _) (opEq_symm (powEvenOp_comp R.i R.p k)))
        (opEq_trans (opEq_symm (opEq_comp_assoc _ _ _))
          (opEq_trans (opEq_comp_congr (levelHomotopy_side_h_i R k) (opEq_refl _))
            (opEq_comp_zero_left _)))
    bin_side_h_sq R.A.deg R.h R.h_odd R.side_h_sq (levelHomotopy R k)
      (powEvenOp (compOp R.i R.p) k) (levelHomotopy_side_h_sq R k) hipk_h hh_ipk

private lemma part1 (K : CommRingData) (R : DeformationRetract K) (k : Nat) :
    OpEq (compOp (powDiff R.A k) (powDiff R.A k)) zeroOp ∧
    OpEq (compOp (powEvenOp R.p k) (powEvenOp R.i k)) idOp ∧
    OpEq (addOp (compOp (powDiff R.A k) (levelHomotopy R k))
                (compOp (levelHomotopy R k) (powDiff R.A k)))
         (addOp idOp (negOp (powEvenOp (compOp R.i R.p) k))) ∧
    OpEq (compOp (levelHomotopy R k) (levelHomotopy R k)) zeroOp ∧
    OpEq (compOp (powEvenOp R.p k) (levelHomotopy R k)) zeroOp ∧
    OpEq (compOp (levelHomotopy R k) (powEvenOp R.i k)) zeroOp :=
  ⟨powDiff_sq R.A k,
   opEq_trans (powEvenOp_comp R.p R.i k)
     (opEq_trans (powEvenOp_congr R.p_i k) (powEvenOp_id k)),
   levelHomotopy_homotopy R k,
   levelHomotopy_side_h_sq R k,
   levelHomotopy_side_p_h R k,
   levelHomotopy_side_h_i R k⟩

/-! ### Part 2: Structural Vanishing Laws for `evalLevelledTree` & `pInftyTree` -/

private lemma part2 (K : CommRingData) (R : DeformationRetract K) :
    (∀ {k₀ k₁ k₂ : Nat} (τ : LevelledTree K R.A k₀ k₁)
        (α : SparseOp K (PowB R.A.B k₁) (PowB R.A.B k₂)),
      OpEq (evalLevelledTree R (LevelledTree.step (LevelledTree.step τ idOp) α)) zeroOp) ∧
    (∀ {k₀ k₁ k₂ : Nat} (β : SparseOp K (PowB R.A.B k₀) (PowB R.H.B k₁))
        (α : SparseOp K (PowB R.A.B k₁) (PowB R.A.B k₂)),
      OpEq (evalLevelledTree R
        (LevelledTree.step (LevelledTree.single (compOp (powEvenOp R.i k₁) β)) α)) zeroOp) ∧
    (∀ {k₀ k₁ : Nat} (τ : LevelledTree K R.A k₀ k₁),
      OpEq (pInftyTree R (LevelledTree.step τ idOp)) zeroOp) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k₀ k₁ k₂ τ α
    simp only [evalLevelledTree]
    have h1 : OpEq (compOp idOp (compOp (levelHomotopy R k₁) (evalLevelledTree R τ)))
        (compOp (levelHomotopy R k₁) (evalLevelledTree R τ)) := opEq_comp_id_left _
    have h2 : OpEq (compOp (levelHomotopy R k₁) (compOp (levelHomotopy R k₁) (evalLevelledTree R τ)))
        zeroOp :=
      opEq_trans (opEq_symm (opEq_comp_assoc _ _ _))
        (opEq_trans (opEq_comp_congr (levelHomotopy_side_h_sq R k₁) (opEq_refl _))
          (opEq_comp_zero_left _))
    exact opEq_trans (opEq_comp_congr (opEq_refl α) (opEq_trans (opEq_comp_congr (opEq_refl _) h1) h2))
      (opEq_comp_zero_right α)
  · intro k₀ k₁ k₂ β α
    simp only [evalLevelledTree]
    have h1 : OpEq (compOp (levelHomotopy R k₁) (compOp (powEvenOp R.i k₁) β)) zeroOp :=
      opEq_trans (opEq_symm (opEq_comp_assoc _ _ _))
        (opEq_trans (opEq_comp_congr (levelHomotopy_side_h_i R k₁) (opEq_refl _))
          (opEq_comp_zero_left _))
    exact opEq_trans (opEq_comp_congr (opEq_refl α) h1) (opEq_comp_zero_right α)
  · intro k₀ k₁ τ
    simp only [pInftyTree, evalLevelledTree]
    exact opEq_trans (opEq_comp_congr (opEq_refl _) (opEq_comp_id_left _))
      (opEq_trans (opEq_symm (opEq_comp_assoc _ _ _))
        (opEq_trans (opEq_comp_congr (levelHomotopy_side_p_h R k₁) (opEq_refl _))
          (opEq_comp_zero_left _)))

/-! ### Part 3 & 4: Concrete 3D Witness & Separating Counter-Witness -/

private def intRing : CommRingData where
  R := Int
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul
  mul_zero := Int.mul_zero
  zero_mul := Int.zero_mul
  neg_neg := Int.neg_neg
  neg_zero := rfl
  neg_add _ _ := Int.neg_add
  mul_neg := Int.mul_neg
  neg_mul := Int.neg_mul

private inductive B3 where
  | e0 | e1 | e2
  deriving DecidableEq

private def deg3 : B3 → Bool
  | B3.e0 => false
  | B3.e1 => false
  | B3.e2 => true

/-- `d(e2) = e1`, `d(e0) = d(e1) = 0`. -/
private def d3 : SparseOp intRing B3 B3
  | B3.e1 => [(B3.e2, show Int from 1)]
  | _ => []

/-- `h(e1) = e2`, `h(e0) = h(e2) = 0`. -/
private def h3 : SparseOp intRing B3 B3
  | B3.e2 => [(B3.e1, show Int from 1)]
  | _ => []

private def cA : GradedComplex intRing where
  B := B3
  deg := deg3
  d := d3
  d_odd b a c hm := by
    cases b
    · cases hm
    · cases hm with
      | head => rfl
      | tail _ h => cases h
    · cases hm
  d_sq v b := by cases b <;> rfl

private def cH : GradedComplex intRing where
  B := Unit
  deg _ := false
  d := zeroOp
  d_odd _ _ _ hm := by cases hm
  d_sq _ _ := rfl

private def i3 : SparseOp intRing Unit B3
  | B3.e0 => [((), show Int from 1)]
  | _ => []

private def p3 : SparseOp intRing B3 Unit
  | () => [(B3.e0, show Int from 1)]

private def witnessRetract : DeformationRetract intRing where
  A := cA
  H := cH
  i := i3
  p := p3
  h := h3
  i_even b a c hm := by
    cases b
    · cases hm with
      | head => rfl
      | tail _ h => cases h
    · cases hm
    · cases hm
  p_even b a c hm := by
    cases b
    cases hm with
    | head => rfl
    | tail _ h => cases h
  h_odd b a c hm := by
    cases b
    · cases hm
    · cases hm
    · cases hm with
      | head => rfl
      | tail _ h => cases h
  i_chain v b := by cases b <;> rfl
  p_chain v b := by cases b; rfl
  p_i v b := by
    cases b
    rfl
  homotopy v b := by
    cases b
    · let x : Int := v B3.e0
      change (0 : Int) = 1 * x + (-(1 * 1) * x + 0)
      simp only [Int.one_mul, Int.add_zero, Int.neg_mul]
      exact (Int.add_right_neg x).symm
    · let x : Int := v B3.e1
      change (1 * 1) * x + 0 = 1 * x + 0
      rfl
    · let x : Int := v B3.e2
      change (1 * 1) * x + 0 = 1 * x + 0
      rfl
  side_h_sq v b := by cases b <;> rfl
  side_p_h v b := by cases b; rfl
  side_h_i v b := by cases b <;> rfl

/-- Level 1 operation `α₁ : A^{⊗ 1} → A^{⊗ 2}` sending `e0 ↦ e0 ⊗ e1`. -/
private def alpha1 : SparseOp intRing (PowB B3 1) (PowB B3 2)
  | (B3.e0, (B3.e1, ())) => [((B3.e0, ()), show Int from 1)]
  | _ => []

/-- Level 2 operation `α₂ : A^{⊗ 2} → A^{⊗ 1}` sending `e0 ⊗ e2 ↦ e0`. -/
private def alpha2 : SparseOp intRing (PowB B3 2) (PowB B3 1)
  | (B3.e0, ()) => [((B3.e0, (B3.e2, ())), show Int from 1)]
  | _ => []

private def witnessTree : LevelledTree intRing witnessRetract.A 1 1 :=
  LevelledTree.step (LevelledTree.single alpha1) alpha2

private lemma part34 :
    ∃ (K : CommRingData) (R : DeformationRetract K) (τ : LevelledTree K R.A 1 1),
      ¬ OpEq (pInftyTree R τ) zeroOp ∧
      ¬ OpEq
        (addOp
          (compOp (addOp (whiskerLeftOp R.A.d) (whiskerRightOdd R.A.deg R.A.d))
                  (naiveDiagOp R.A.deg R.h))
          (compOp (naiveDiagOp R.A.deg R.h)
                  (addOp (whiskerLeftOp R.A.d) (whiskerRightOdd R.A.deg R.A.d))))
        (addOp idOp (negOp (tensorEvenOp (compOp R.i R.p) (compOp R.i R.p)))) := by
  refine ⟨intRing, witnessRetract, witnessTree, ?_, ?_⟩
  · intro h
    have h0 := h (fun | (B3.e0, ()) => (1 : Int) | _ => (0 : Int)) ((), ())
    rw [pInftyTree, witnessTree] at h0
    rw [evalLevelledTree.eq_def] at h0
    dsimp only at h0
    rw [evalLevelledTree.eq_def] at h0
    dsimp only at h0
    change (1 : Int) = 0 at h0
    exact (by decide : (1 : Int) ≠ 0) h0
  · intro h
    have h0 := h (fun | (B3.e0, B3.e1) => (1 : Int) | _ => (0 : Int)) (B3.e0, B3.e1)
    change (0 : Int) = 1 at h0
    exact (by decide : (0 : Int) ≠ 1) h0

end OMA.P_mo_480592

theorem OMA.solution : type_of% @OMA.S_mo_480592.main :=
  ⟨OMA.P_mo_480592.part1,
   OMA.P_mo_480592.part2,
   OMA.P_mo_480592.part34⟩
