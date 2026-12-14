import OMAStatements.S_mo_137144

open OMA.S_mo_137144

namespace Mo137144Proof

/-! ### Section 1: Boolean XOR and `xorRange` toolkit -/

private lemma xor_comm' (a b : Bool) : xor a b = xor b a := by cases a <;> cases b <;> rfl
private lemma xor_assoc' (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl
private lemma xor_self' (a : Bool) : xor a a = false := by cases a <;> rfl
private lemma xor_false' (a : Bool) : xor a false = a := by cases a <;> rfl
private lemma false_xor' (a : Bool) : xor false a = a := by cases a <;> rfl
private lemma and_xor_left' (a b c : Bool) : (a && xor b c) = xor (a && b) (a && c) := by
  cases a <;> cases b <;> cases c <;> rfl
private lemma and_xor_right' (a b c : Bool) : (xor a b && c) = xor (a && c) (b && c) := by
  cases a <;> cases b <;> cases c <;> rfl

private lemma xorRange_congr {k : ℕ} {p q : ℕ → Bool} (h : ∀ i < k, p i = q i) :
    xorRange p k = xorRange q k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [xorRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

private lemma xorRange_false (k : ℕ) : xorRange (fun _ => false) k = false := by
  induction k with
  | zero => rfl
  | succ k ih => simp [xorRange, ih]

private lemma xorRange_xor (p q : ℕ → Bool) (k : ℕ) :
    xorRange (fun i => xor (p i) (q i)) k = xor (xorRange p k) (xorRange q k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [xorRange, ih]
    cases xorRange p k <;> cases xorRange q k <;> cases p k <;> cases q k <;> rfl

private lemma xorRange_and_left (b : Bool) (p : ℕ → Bool) (k : ℕ) :
    xorRange (fun i => b && p i) k = (b && xorRange p k) := by
  induction k with
  | zero => simp [xorRange]
  | succ k ih => simp only [xorRange, ih, and_xor_left']

private lemma xorRange_and_right (p : ℕ → Bool) (b : Bool) (k : ℕ) :
    xorRange (fun i => p i && b) k = (xorRange p k && b) := by
  induction k with
  | zero => simp [xorRange]
  | succ k ih => simp only [xorRange, ih, and_xor_right']

private lemma xorRange_single {k i : ℕ} (hi : i < k) (p : ℕ → Bool)
    (h : ∀ j < k, j ≠ i → p j = false) :
    xorRange p k = p i := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [xorRange]
    by_cases hik : i = k
    · subst hik
      have h0 : xorRange p i = false := by
        rw [xorRange_congr (q := fun _ => false) (fun j hj => h j (Nat.lt_succ_of_lt hj) (Nat.ne_of_lt hj))]
        exact xorRange_false i
      rw [h0, false_xor']
    · have hilt : i < k := by omega
      rw [ih hilt (fun j hj hne => h j (Nat.lt_succ_of_lt hj) hne),
        h k (Nat.lt_succ_self k) (Ne.symm hik), xor_false']

private lemma xorRange_swap (p : ℕ → ℕ → Bool) (m n : ℕ) :
    xorRange (fun i => xorRange (fun j => p i j) n) m =
    xorRange (fun j => xorRange (fun i => p i j) m) n := by
  induction m with
  | zero => simp [xorRange, xorRange_false]
  | succ m ih =>
    simp only [xorRange, ih]
    rw [← xorRange_xor]

private lemma xorRange_succ_zero (p : ℕ → Bool) (k : ℕ) :
    xorRange p (k + 1) = xor (p 0) (xorRange (fun i => p (i + 1)) k) := by
  induction k with
  | zero => simp [xorRange]
  | succ k ih =>
    change xor (xorRange p (k + 1)) (p (k + 1)) =
      xor (p 0) (xor (xorRange (fun i => p (i + 1)) k) (p (k + 1)))
    rw [ih, xor_assoc']

private lemma xorRange_extend {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (p : ℕ → Bool)
    (h : ∀ i, k₁ ≤ i → i < k₂ → p i = false) :
    xorRange p k₂ = xorRange p k₁ := by
  induction k₂ with
  | zero =>
    have : k₁ = 0 := by omega
    subst this; rfl
  | succ k₂ ih =>
    by_cases hlt : k₁ ≤ k₂
    · simp only [xorRange]
      rw [ih hlt (fun i hi1 hi2 => h i hi1 (Nat.lt_succ_of_lt hi2)),
        h k₂ hlt (Nat.lt_succ_self k₂), xor_false']
    · have : k₁ = k₂ + 1 := by omega
      subst this; rfl

/-! ### Section 2: Commutative F₂-algebra axioms for `mulTw` and `mulUntw` -/

private lemma mulTw_succ_left (f g : ℕ → ℕ → Bool) (m n : ℕ) :
    mulTw f g (m + 1) n = xor (mulTw (shiftX f) g m n) (mulTw f (shiftX g) m n) := by
  induction n generalizing f g with
  | zero => simp [mulTw, mulTwAux]
  | succ n ih =>
    simp only [mulTw, mulTwAux]
    change xor (xor (mulTw (shiftY f) g (m + 1) n) (mulTw f (shiftY g) (m + 1) n))
        (mulTw (shiftX f) (shiftX g) (m + 1) n) = _
    rw [ih (shiftY f) g, ih f (shiftY g), ih (shiftX f) (shiftX g)]
    change _ = xor
      (xor (xor (mulTw (shiftY (shiftX f)) g m n) (mulTw (shiftX f) (shiftY g) m n))
        (mulTw (shiftX (shiftX f)) (shiftX g) m n))
      (xor (xor (mulTw (shiftY f) (shiftX g) m n) (mulTw f (shiftY (shiftX g)) m n))
        (mulTw (shiftX f) (shiftX (shiftX g)) m n))
    have h1 : shiftX (shiftY f) = shiftY (shiftX f) := rfl
    have h2 : shiftX (shiftY g) = shiftY (shiftX g) := rfl
    rw [h1, h2]
    generalize mulTw (shiftY (shiftX f)) g m n = b1
    generalize mulTw (shiftY f) (shiftX g) m n = b2
    generalize mulTw (shiftX f) (shiftY g) m n = b3
    generalize mulTw f (shiftY (shiftX g)) m n = b4
    generalize mulTw (shiftX (shiftX f)) (shiftX g) m n = b5
    generalize mulTw (shiftX f) (shiftX (shiftX g)) m n = b6
    cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> rfl

private lemma mulTw_comm_aux (n m : ℕ) (f g : ℕ → ℕ → Bool) :
    mulTwAux n m f g = mulTwAux n m g f := by
  induction n generalizing m f g with
  | zero =>
    induction m generalizing f g with
    | zero => simp [mulTwAux, Bool.and_comm]
    | succ m ih =>
      simp only [mulTwAux]
      rw [ih (shiftX f) g, ih f (shiftX g), xor_comm']
  | succ n ih =>
    simp only [mulTwAux]
    rw [ih m (shiftY f) g, ih m f (shiftY g), ih m (shiftX f) (shiftX g),
      xor_comm' (mulTwAux n m g (shiftY f))]

private lemma mulTw_comm (f g : ℕ → ℕ → Bool) : mulTw f g = mulTw g f := by
  funext m n
  exact mulTw_comm_aux n m f g

private lemma mulTw_zero_left_aux (n m : ℕ) (f : ℕ → ℕ → Bool) :
    mulTwAux n m zeroH f = false := by
  induction n generalizing m f with
  | zero =>
    induction m generalizing f with
    | zero => simp [mulTwAux, zeroH]
    | succ m ih =>
      simp only [mulTwAux]
      have hx : shiftX zeroH = zeroH := rfl
      rw [hx, ih f, ih (shiftX f)]; rfl
  | succ n ih =>
    simp only [mulTwAux]
    have hx : shiftX zeroH = zeroH := rfl
    have hy : shiftY zeroH = zeroH := rfl
    rw [hx, hy, ih m f, ih m (shiftY f), ih m (shiftX f)]; rfl

private lemma mulTw_zero_left (f : ℕ → ℕ → Bool) : mulTw zeroH f = zeroH := by
  funext m n; exact mulTw_zero_left_aux n m f

private lemma mulTw_zero_right (f : ℕ → ℕ → Bool) : mulTw f zeroH = zeroH := by
  rw [mulTw_comm, mulTw_zero_left]

private lemma mulTw_unit_left_aux (n m : ℕ) (f : ℕ → ℕ → Bool) :
    mulTwAux n m unitH f = f m n := by
  induction n generalizing m f with
  | zero =>
    induction m generalizing f with
    | zero => simp [mulTwAux, unitH]
    | succ m ih =>
      simp only [mulTwAux]
      have hx : shiftX unitH = zeroH := by funext i j; simp [shiftX, unitH, zeroH]
      rw [hx, mulTw_zero_left_aux, false_xor', ih (shiftX f)]
      rfl
  | succ n ih =>
    simp only [mulTwAux]
    have hx : shiftX unitH = zeroH := by funext i j; simp [shiftX, unitH, zeroH]
    have hy : shiftY unitH = zeroH := by funext i j; simp [shiftY, unitH, zeroH]
    rw [hx, hy, mulTw_zero_left_aux, mulTw_zero_left_aux, false_xor', xor_false', ih m (shiftY f)]
    rfl

private lemma mulTw_unit_left (f : ℕ → ℕ → Bool) : mulTw unitH f = f := by
  funext m n; exact mulTw_unit_left_aux n m f

private lemma mulTw_unit_right (f : ℕ → ℕ → Bool) : mulTw f unitH = f := by
  rw [mulTw_comm, mulTw_unit_left]

private lemma mulTw_add_left_aux (n m : ℕ) (f₁ f₂ g : ℕ → ℕ → Bool) :
    mulTwAux n m (addH f₁ f₂) g = xor (mulTwAux n m f₁ g) (mulTwAux n m f₂ g) := by
  induction n generalizing m f₁ f₂ g with
  | zero =>
    induction m generalizing f₁ f₂ g with
    | zero => simp [mulTwAux, addH, and_xor_right']
    | succ m ih =>
      simp only [mulTwAux]
      have hx : shiftX (addH f₁ f₂) = addH (shiftX f₁) (shiftX f₂) := rfl
      rw [hx, ih (shiftX f₁) (shiftX f₂) g, ih f₁ f₂ (shiftX g)]
      generalize mulTwAux 0 m (shiftX f₁) g = a
      generalize mulTwAux 0 m (shiftX f₂) g = b
      generalize mulTwAux 0 m f₁ (shiftX g) = c
      generalize mulTwAux 0 m f₂ (shiftX g) = d
      cases a <;> cases b <;> cases c <;> cases d <;> rfl
  | succ n ih =>
    simp only [mulTwAux]
    have hx : shiftX (addH f₁ f₂) = addH (shiftX f₁) (shiftX f₂) := rfl
    have hy : shiftY (addH f₁ f₂) = addH (shiftY f₁) (shiftY f₂) := rfl
    rw [hx, hy, ih m (shiftY f₁) (shiftY f₂) g, ih m f₁ f₂ (shiftY g),
      ih m (shiftX f₁) (shiftX f₂) (shiftX g)]
    generalize mulTwAux n m (shiftY f₁) g = a
    generalize mulTwAux n m (shiftY f₂) g = b
    generalize mulTwAux n m f₁ (shiftY g) = c
    generalize mulTwAux n m f₂ (shiftY g) = d
    generalize mulTwAux n m (shiftX f₁) (shiftX g) = e
    generalize mulTwAux n m (shiftX f₂) (shiftX g) = k
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases k <;> rfl

private lemma mulTw_add_left (f₁ f₂ g : ℕ → ℕ → Bool) :
    mulTw (addH f₁ f₂) g = addH (mulTw f₁ g) (mulTw f₂ g) := by
  funext m n; exact mulTw_add_left_aux n m f₁ f₂ g

private lemma mulTw_add_right (f g₁ g₂ : ℕ → ℕ → Bool) :
    mulTw f (addH g₁ g₂) = addH (mulTw f g₁) (mulTw f g₂) := by
  rw [mulTw_comm, mulTw_add_left, mulTw_comm g₁, mulTw_comm g₂]

private lemma shiftX_mulTw (f g : ℕ → ℕ → Bool) :
    shiftX (mulTw f g) = addH (mulTw (shiftX f) g) (mulTw f (shiftX g)) := by
  funext m n
  exact mulTw_succ_left f g m n

private lemma shiftY_mulTw (f g : ℕ → ℕ → Bool) :
    shiftY (mulTw f g) =
      addH (addH (mulTw (shiftY f) g) (mulTw f (shiftY g))) (mulTw (shiftX f) (shiftX g)) := by
  funext m n
  simp [shiftY, mulTw, mulTwAux, addH]

private lemma mulTw_assoc_aux (n m : ℕ) (f g h : ℕ → ℕ → Bool) :
    mulTwAux n m (mulTw f g) h = mulTwAux n m f (mulTw g h) := by
  induction n generalizing m f g h with
  | zero =>
    induction m generalizing f g h with
    | zero => simp [mulTwAux, mulTw, Bool.and_assoc]
    | succ m ih =>
      simp only [mulTwAux, shiftX_mulTw, mulTw_add_left_aux]
      have hr : ∀ a b₁ b₂, mulTwAux 0 m a (addH b₁ b₂) = xor (mulTwAux 0 m a b₁) (mulTwAux 0 m a b₂) := by
        intro a b₁ b₂
        rw [mulTw_comm_aux, mulTw_add_left_aux, mulTw_comm_aux _ _ b₁, mulTw_comm_aux _ _ b₂]
      rw [hr, ih (shiftX f) g h, ih f (shiftX g) h, ih f g (shiftX h), xor_assoc']
  | succ n ih =>
    simp only [mulTwAux, shiftX_mulTw, shiftY_mulTw, mulTw_add_left_aux]
    have hr : ∀ a b₁ b₂, mulTwAux n m a (addH b₁ b₂) = xor (mulTwAux n m a b₁) (mulTwAux n m a b₂) := by
      intro a b₁ b₂
      rw [mulTw_comm_aux, mulTw_add_left_aux, mulTw_comm_aux _ _ b₁, mulTw_comm_aux _ _ b₂]
    rw [hr, hr, hr,
      ih m (shiftY f) g h, ih m f (shiftY g) h, ih m f g (shiftY h),
      ih m (shiftX f) (shiftX g) h, ih m (shiftX f) g (shiftX h), ih m f (shiftX g) (shiftX h)]
    generalize mulTwAux n m (shiftY f) (mulTw g h) = b1
    generalize mulTwAux n m f (mulTw (shiftY g) h) = b2
    generalize mulTwAux n m f (mulTw g (shiftY h)) = b3
    generalize mulTwAux n m (shiftX f) (mulTw (shiftX g) h) = b4
    generalize mulTwAux n m (shiftX f) (mulTw g (shiftX h)) = b5
    generalize mulTwAux n m f (mulTw (shiftX g) (shiftX h)) = b6
    cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> rfl

private lemma mulTw_assoc (f g h : ℕ → ℕ → Bool) :
    mulTw (mulTw f g) h = mulTw f (mulTw g h) := by
  funext m n; exact mulTw_assoc_aux n m f g h

/-! ### Section 3: Exact equivalence `mulTw = mulTwFormula` -/

private def trinom (n j j' : ℕ) : ℕ :=
  if j + j' ≤ n then Nat.choose n j * Nat.choose (n - j) j' else 0

private lemma trinom_succ_zero_zero (n : ℕ) : trinom (n + 1) 0 0 = trinom n 0 0 := by
  simp [trinom]

private lemma trinom_succ_zero_succ (n j' : ℕ) :
    trinom (n + 1) 0 (j' + 1) = trinom n 0 j' + trinom n 0 (j' + 1) := by
  simp only [trinom, Nat.zero_add, Nat.choose_zero_right, Nat.sub_zero, Nat.one_mul]
  by_cases h1 : j' + 1 ≤ n
  · have h2 : j' ≤ n := by omega
    have h3 : j' + 1 ≤ n + 1 := by omega
    simp [h1, h2, h3, Nat.choose_succ_succ]
  · by_cases h2 : j' ≤ n
    · have hEq : j' = n := by omega
      subst hEq
      simp
    · have h3 : ¬ (j' + 1 ≤ n + 1) := by omega
      simp [h1, h2, h3]

private lemma trinom_succ_succ_zero (n j : ℕ) :
    trinom (n + 1) (j + 1) 0 = trinom n j 0 + trinom n (j + 1) 0 := by
  simp only [trinom, Nat.add_zero, Nat.choose_zero_right, Nat.mul_one]
  by_cases h1 : j + 1 ≤ n
  · have h2 : j ≤ n := by omega
    have h3 : j + 1 ≤ n + 1 := by omega
    simp [h1, h2, h3, Nat.choose_succ_succ]
  · by_cases h2 : j ≤ n
    · have hEq : j = n := by omega
      subst hEq
      simp
    · have h3 : ¬ (j + 1 ≤ n + 1) := by omega
      simp [h1, h2, h3]

private lemma trinom_succ_succ_succ (n j j' : ℕ) :
    trinom (n + 1) (j + 1) (j' + 1) =
      trinom n j (j' + 1) + trinom n (j + 1) j' + trinom n (j + 1) (j' + 1) := by
  by_cases h1 : j + 1 + (j' + 1) ≤ n
  · have h2 : j + (j' + 1) ≤ n := by omega
    have h3 : j + 1 + j' ≤ n := by omega
    have h4 : j + 1 + (j' + 1) ≤ n + 1 := by omega
    simp only [trinom, h1, h2, h3, h4, ↓reduceIte]
    have hsub : n + 1 - (j + 1) = n - j := by omega
    have hsub2 : n - j = (n - (j + 1)) + 1 := by omega
    rw [hsub, Nat.choose_succ_succ n j, Nat.add_mul]
    rw [hsub2, Nat.choose_succ_succ (n - (j + 1)) j', Nat.mul_add, Nat.mul_add]
    simp only [Nat.succ_eq_add_one]
    omega
  · by_cases h4 : j + 1 + (j' + 1) ≤ n + 1
    · have hEq : j + j' + 1 = n := by omega
      have h2 : j + (j' + 1) ≤ n := by omega
      have h3 : j + 1 + j' ≤ n := by omega
      simp only [trinom, h1, h2, h3, h4, ↓reduceIte, Nat.add_zero]
      have hsub : n + 1 - (j + 1) = j' + 1 := by omega
      have hsub1 : n - j = j' + 1 := by omega
      have hsub2 : n - (j + 1) = j' := by omega
      simp [hsub, hsub1, hsub2, Nat.choose_succ_succ]
    · have h2 : ¬ (j + (j' + 1) ≤ n) := by omega
      have h3 : ¬ (j + 1 + j' ≤ n) := by omega
      simp [trinom, h1, h2, h3, h4]

private lemma decide_mod2_eq_one_add (a b : ℕ) :
    decide ((a + b) % 2 = 1) = xor (decide (a % 2 = 1)) (decide (b % 2 = 1)) := by
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [Nat.add_mod, ha, hb]

private lemma mulTwFormula_eq_trinom (f g : ℕ → ℕ → Bool) (m n : ℕ) :
    mulTwFormula f g m n =
      xorRange (fun a =>
        xorRange (fun j =>
          xorRange (fun j' =>
            decide ((Nat.choose m a * trinom n j j') % 2 = 1) &&
              f (a + (n - j - j')) j && g (m - a + (n - j - j')) j') (n + 1)) (n + 1)) (m + 1) := by
  unfold mulTwFormula
  apply xorRange_congr; intro a _
  apply xorRange_congr; intro j _
  apply xorRange_congr; intro j' _
  by_cases h : j + j' ≤ n
  · simp [trinom, h, Nat.mul_assoc]
  · simp [trinom, h]

private lemma mulTw_eq_formula_aux (n m : ℕ) (f g : ℕ → ℕ → Bool) :
    mulTwAux n m f g = mulTwFormula f g m n := by
  induction n generalizing m f g with
  | zero =>
    induction m generalizing f g with
    | zero =>
      simp [mulTwAux, mulTwFormula, xorRange]
    | succ m ih =>
      have hx1 : ∀ p : ℕ → Bool, xorRange p 1 = p 0 := fun p => by simp [xorRange]
      simp only [mulTwAux, ih (shiftX f) g, ih f (shiftX g), mulTwFormula_eq_trinom,
        hx1, trinom, Nat.le_refl, ↓reduceIte, Nat.choose_zero_right, Nat.sub_zero,
        Nat.mul_one, Nat.add_zero]
      rw [xorRange_succ_zero (k := m + 1)]
      have h0 :
          (decide (Nat.choose (m + 1) 0 % 2 = 1) && f 0 0 && g (m + 1 - 0) 0) =
          (decide (Nat.choose m 0 % 2 = 1) && f 0 0 && shiftX g (m - 0) 0) := by
        simp [shiftX]
      have htail :
          xorRange (fun i =>
            decide (Nat.choose (m + 1) (i + 1) % 2 = 1) && f (i + 1) 0 && g (m + 1 - (i + 1)) 0) (m + 1) =
          xor
            (xorRange (fun i =>
              decide (Nat.choose m i % 2 = 1) && shiftX f i 0 && g (m - i) 0) (m + 1))
            (xorRange (fun i =>
              decide (Nat.choose m (i + 1) % 2 = 1) && f (i + 1) 0 && shiftX g (m - (i + 1)) 0) m) := by
        rw [← xorRange_extend (k₁ := m) (k₂ := m + 1) (Nat.le_succ m)
          (p := fun i => decide (Nat.choose m (i + 1) % 2 = 1) && f (i + 1) 0 && shiftX g (m - (i + 1)) 0)
          (by intro i hi1 hi2
              have hi : i = m := by omega
              rw [hi]
              simp)]
        rw [← xorRange_xor]
        apply xorRange_congr; intro i hi
        have hsub : m + 1 - (i + 1) = m - i := by omega
        rw [hsub, Nat.choose_succ_succ, decide_mod2_eq_one_add, and_xor_right', and_xor_right']
        by_cases him : i < m
        · have hsub2 : m - (i + 1) + 1 = m - i := by omega
          simp [shiftX, hsub2]
        · have hEq : i = m := by omega
          rw [hEq]
          simp [shiftX]
      rw [htail, h0, xorRange_succ_zero (k := m)
        (p := fun a => decide (Nat.choose m a % 2 = 1) && f a 0 && shiftX g (m - a) 0)]
      generalize (decide (Nat.choose m 0 % 2 = 1) && f 0 0 && shiftX g (m - 0) 0) = b1
      generalize xorRange (fun i => decide (Nat.choose m i % 2 = 1) && shiftX f i 0 && g (m - i) 0) (m + 1) = b2
      generalize xorRange (fun i => decide (Nat.choose m (i + 1) % 2 = 1) && f (i + 1) 0 && shiftX g (m - (i + 1)) 0) m = b3
      cases b1 <;> cases b2 <;> cases b3 <;> rfl
  | succ n ih =>
    simp only [mulTwAux, ih m (shiftY f) g, ih m f (shiftY g), ih m (shiftX f) (shiftX g),
      mulTwFormula_eq_trinom]
    rw [← xorRange_xor, ← xorRange_xor]
    apply xorRange_congr; intro a _
    let c := Nat.choose m a
    -- Define the three inner terms as functions of (j, j')
    let T1 (j j' : ℕ) :=
      decide ((c * trinom n j j') % 2 = 1) && shiftY f (a + (n - j - j')) j && g (m - a + (n - j - j')) j'
    let T2 (j j' : ℕ) :=
      decide ((c * trinom n j j') % 2 = 1) && f (a + (n - j - j')) j && shiftY g (m - a + (n - j - j')) j'
    let T3 (j j' : ℕ) :=
      decide ((c * trinom n j j') % 2 = 1) && shiftX f (a + (n - j - j')) j && shiftX g (m - a + (n - j - j')) j'
    -- Rewrite LHS in terms of T1, T2, T3
    change xor (xor (xorRange (fun j => xorRange (T1 j) (n + 1)) (n + 1))
                    (xorRange (fun j => xorRange (T2 j) (n + 1)) (n + 1)))
               (xorRange (fun j => xorRange (T3 j) (n + 1)) (n + 1)) = _
    -- Pad the outer and inner ranges of the RHS (n + 2) using trinom Pascal identity!
    -- On RHS, split j = 0 vs j + 1, and j' = 0 vs j' + 1.
    let R (j j' : ℕ) :=
      decide ((c * trinom (n + 1) j j') % 2 = 1) &&
        f (a + (n + 1 - j - j')) j && g (m - a + (n + 1 - j - j')) j'
    change _ = xorRange (fun j => xorRange (R j) (n + 2)) (n + 2)
    -- Helper: split R(j, j') into 3 pieces indexed on 0..n+1
    let P1 (j j' : ℕ) := match j with | 0 => false | j + 1 => T1 j j'
    let P2 (j j' : ℕ) := match j' with | 0 => false | j' + 1 => T2 j j'
    let P3 (j j' : ℕ) := T3 j j'
    have hP1 : xorRange (fun j => xorRange (fun j' => P1 j j') (n + 2)) (n + 2) =
        xorRange (fun j => xorRange (T1 j) (n + 1)) (n + 1) := by
      rw [xorRange_succ_zero (k := n + 1)]
      have h0 : xorRange (fun j' => P1 0 j') (n + 2) = false := xorRange_false (n + 2)
      rw [h0, false_xor']
      apply xorRange_congr; intro j _
      apply xorRange_extend (Nat.le_succ (n + 1))
      intro j' hj' _
      have h0' : trinom n j j' = 0 := by simp only [trinom]; split_ifs <;> omega
      simp [P1, T1, h0']
    have hP2 : xorRange (fun j => xorRange (fun j' => P2 j j') (n + 2)) (n + 2) =
        xorRange (fun j => xorRange (T2 j) (n + 1)) (n + 1) := by
      rw [xorRange_extend (k₁ := n + 1) (k₂ := n + 2) (Nat.le_succ (n + 1))
        (p := fun j => xorRange (fun j' => P2 j j') (n + 2))]
      · apply xorRange_congr; intro j _
        rw [xorRange_succ_zero (k := n + 1)]
        simp [P2]
      · intro j hj _
        rw [xorRange_congr (q := fun _ => false)]
        · exact xorRange_false (n + 2)
        · intro j' _
          cases j' with
          | zero => rfl
          | succ j' =>
            have h0' : trinom n j j' = 0 := by simp only [trinom]; split_ifs <;> omega
            simp [P2, T2, h0']
    have hP3 : xorRange (fun j => xorRange (fun j' => P3 j j') (n + 2)) (n + 2) =
        xorRange (fun j => xorRange (T3 j) (n + 1)) (n + 1) := by
      rw [xorRange_extend (k₁ := n + 1) (k₂ := n + 2) (Nat.le_succ (n + 1))
        (p := fun j => xorRange (fun j' => P3 j j') (n + 2))]
      · apply xorRange_congr; intro j _
        apply xorRange_extend (Nat.le_succ (n + 1))
        intro j' hj' _
        have h0' : trinom n j j' = 0 := by simp only [trinom]; split_ifs <;> omega
        simp [P3, T3, h0']
      · intro j hj _
        rw [xorRange_congr (q := fun _ => false)]
        · exact xorRange_false (n + 2)
        · intro j' _
          have h0' : trinom n j j' = 0 := by simp only [trinom]; split_ifs <;> omega
          simp [P3, T3, h0']
    rw [← hP1, ← hP2, ← hP3, ← xorRange_xor, ← xorRange_xor]
    apply xorRange_congr; intro j _
    rw [← xorRange_xor, ← xorRange_xor]
    apply xorRange_congr; intro j' _
    -- Pointwise identity: xor (xor (P1 j j') (P2 j j')) (P3 j j') = R j j'
    cases j with
    | zero =>
      cases j' with
      | zero =>
        simp [P1, P2, P3, T3, R, shiftX, trinom_succ_zero_zero, Nat.add_assoc]
      | succ j' =>
        simp only [P1, P2, P3, T2, T3, R, false_xor', shiftY, shiftX]
        rw [trinom_succ_zero_succ, Nat.mul_add, decide_mod2_eq_one_add, and_xor_right', and_xor_right']
        by_cases hle : j' + 1 ≤ n
        · have hs1 : n + 1 - 0 - (j' + 1) = n - 0 - j' := by omega
          have ha1 : a + (n - 0 - (j' + 1)) + 1 = a + (n - 0 - j') := by omega
          have ha2 : m - a + (n - 0 - (j' + 1)) + 1 = m - a + (n - 0 - j') := by omega
          rw [hs1, ha1, ha2]
        · have h0 : trinom n 0 (j' + 1) = 0 := by simp only [trinom]; split_ifs <;> omega
          have hs1 : n + 1 - 0 - (j' + 1) = n - 0 - j' := by omega
          simp [h0]
    | succ j =>
      cases j' with
      | zero =>
        simp only [P1, P2, P3, T1, T3, R, xor_false', shiftY, shiftX]
        rw [trinom_succ_succ_zero, Nat.mul_add, decide_mod2_eq_one_add, and_xor_right', and_xor_right']
        by_cases hle : j + 1 ≤ n
        · have hs1 : n + 1 - (j + 1) - 0 = n - j - 0 := by omega
          have ha1 : a + (n - j - 0) = a + (n - (j + 1) - 0) + 1 := by omega
          have ha2 : m - a + (n - j - 0) = m - a + (n - (j + 1) - 0) + 1 := by omega
          rw [hs1, ha1, ha2]
        · have h0 : trinom n (j + 1) 0 = 0 := by simp only [trinom]; split_ifs <;> omega
          have hs1 : n + 1 - (j + 1) - 0 = n - j - 0 := by omega
          simp [h0]
      | succ j' =>
        simp only [P1, P2, P3, T1, T2, T3, R, shiftY, shiftX]
        rw [trinom_succ_succ_succ, Nat.mul_add, Nat.mul_add,
          decide_mod2_eq_one_add, decide_mod2_eq_one_add,
          and_xor_right', and_xor_right', and_xor_right', and_xor_right']
        have h12 : n - (j + 1) - j' = n - j - (j' + 1) := by omega
        have hs1 : n + 1 - (j + 1) - (j' + 1) = n - j - (j' + 1) := by omega
        rw [h12, hs1]
        by_cases hle : j + 1 + (j' + 1) ≤ n
        · have ha1 : a + (n - (j + 1) - (j' + 1)) + 1 = a + (n - j - (j' + 1)) := by omega
          have ha2 : m - a + (n - (j + 1) - (j' + 1)) + 1 = m - a + (n - j - (j' + 1)) := by omega
          rw [ha1, ha2]
        · have h0 : trinom n (j + 1) (j' + 1) = 0 := by simp [trinom, hle]
          simp [h0]

private lemma mulTw_eq_formula (f g : ℕ → ℕ → Bool) : mulTw f g = mulTwFormula f g := by
  funext m n; exact mulTw_eq_formula_aux n m f g

/-! ### Section 4: Basis product formula, Lucas mod 2, and generator relations -/

private lemma mulTw_basisH (i₁ j₁ i₂ j₂ m n : ℕ) :
    mulTw (basisH i₁ j₁) (basisH i₂ j₂) m n =
      decide (j₁ + j₂ ≤ n ∧ n - j₁ - j₂ ≤ i₁ ∧ n - j₁ - j₂ ≤ i₂ ∧
        m + 2 * (n - j₁ - j₂) = i₁ + i₂ ∧
        (Nat.choose m (i₁ - (n - j₁ - j₂)) * trinom n j₁ j₂) % 2 = 1) := by
  rw [mulTw_eq_formula, mulTwFormula_eq_trinom]
  by_cases hcond : j₁ + j₂ ≤ n ∧ n - j₁ - j₂ ≤ i₁ ∧ n - j₁ - j₂ ≤ i₂ ∧
      m + 2 * (n - j₁ - j₂) = i₁ + i₂
  · rcases hcond with ⟨hjj, hk1, hk2, hdeg⟩
    have ha_lt : i₁ - (n - j₁ - j₂) < m + 1 := by omega
    have hj1_lt : j₁ < n + 1 := by omega
    have hj2_lt : j₂ < n + 1 := by omega
    rw [xorRange_single ha_lt]
    · rw [xorRange_single hj1_lt]
      · rw [xorRange_single hj2_lt]
        · have h1 : i₁ - (n - j₁ - j₂) + (n - j₁ - j₂) = i₁ := by omega
          have h2 : m - (i₁ - (n - j₁ - j₂)) + (n - j₁ - j₂) = i₂ := by omega
          simp [basisH, h1, h2, hjj, hk1, hk2, hdeg]
        · intro j' _ hne
          simp [basisH, hne]
      · intro j _ hne
        rw [xorRange_congr (q := fun _ => false)]
        · exact xorRange_false (n + 1)
        · intro j' _
          simp [basisH, hne]
    · intro a _ hne
      rw [xorRange_congr (q := fun _ => false)]
      · exact xorRange_false (n + 1)
      · intro j _
        rw [xorRange_congr (q := fun _ => false)]
        · exact xorRange_false (n + 1)
        · intro j' _
          by_cases h1 : j = j₁
          · subst h1
            by_cases h2 : j' = j₂
            · subst h2
              have hne1 : a + (n - j - j') ≠ i₁ := by omega
              simp [basisH, hne1]
            · simp [basisH, h2]
          · simp [basisH, h1]
  · have hfalse : ∀ a < m + 1,
        xorRange (fun j =>
          xorRange (fun j' =>
            decide ((Nat.choose m a * trinom n j j') % 2 = 1) &&
              basisH i₁ j₁ (a + (n - j - j')) j &&
              basisH i₂ j₂ (m - a + (n - j - j')) j') (n + 1)) (n + 1) = false := by
      intro a ha
      rw [xorRange_congr (q := fun _ => false)]
      · exact xorRange_false (n + 1)
      · intro j _
        rw [xorRange_congr (q := fun _ => false)]
        · exact xorRange_false (n + 1)
        · intro j' _
          by_cases hj1 : j = j₁
          · subst hj1
            by_cases hj2 : j' = j₂
            · subst hj2
              by_cases hjj : j + j' ≤ n
              · have hbad : ¬ (a + (n - j - j') = i₁ ∧ m - a + (n - j - j') = i₂) := by
                  intro ⟨h1, h2⟩; apply hcond; exact ⟨hjj, by omega, by omega, by omega⟩
                by_cases h1 : a + (n - j - j') = i₁
                · have h2 : m - a + (n - j - j') ≠ i₂ := fun h2 => hbad ⟨h1, h2⟩
                  simp [basisH, h2]
                · simp [basisH, h1]
              · have htr : trinom n j j' = 0 := by simp [trinom, hjj]
                simp [htr]
            · simp [basisH, hj2]
          · simp [basisH, hj1]
    rw [xorRange_congr hfalse, xorRange_false]
    have hnot : ¬ (j₁ + j₂ ≤ n ∧ n - j₁ - j₂ ≤ i₁ ∧ n - j₁ - j₂ ≤ i₂ ∧
        m + 2 * (n - j₁ - j₂) = i₁ + i₂ ∧
        (Nat.choose m (i₁ - (n - j₁ - j₂)) * trinom n j₁ j₂) % 2 = 1) := by
      intro ⟨h1, h2, h3, h4, _⟩; exact hcond ⟨h1, h2, h3, h4⟩
    symm
    exact decide_eq_false hnot

private lemma even_choose_two_mul {m : ℕ} (hm : 0 < m) : Nat.choose (2 * m) m % 2 = 0 := by
  cases m with
  | zero => omega
  | succ k =>
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2, Nat.choose_succ_succ]
    have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
      have hsub : 2 * k + 1 - k = k + 1 := by omega
      rw [← hsub, Nat.choose_symm (by omega)]
    rw [hsym]
    omega

private lemma mulUntw_comm_aux (n m : ℕ) (f g : ℕ → ℕ → Bool) :
    mulUntwAux n m f g = mulUntwAux n m g f := by
  induction n generalizing m f g with
  | zero =>
    induction m generalizing f g with
    | zero => simp [mulUntwAux, Bool.and_comm]
    | succ m ih =>
      simp only [mulUntwAux]
      rw [ih (shiftX f) g, ih f (shiftX g), xor_comm']
  | succ n ih =>
    simp only [mulUntwAux]
    rw [ih m (shiftY f) g, ih m f (shiftY g), xor_comm']

private lemma mulUntw_sq_eq_const (f : ℕ → ℕ → Bool) :
    mulUntw f f = if f 0 0 then unitH else zeroH := by
  funext m n
  cases n with
  | zero =>
    cases m with
    | zero =>
      cases h : f 0 0 <;> simp [mulUntw, mulUntwAux, unitH, zeroH, h]
    | succ m =>
      have h0 : mulUntw f f (m + 1) 0 = false := by
        simp only [mulUntw, mulUntwAux]
        rw [mulUntw_comm_aux 0 m f (shiftX f), xor_self']
      cases h : f 0 0 <;> simp [h0, unitH, zeroH]
  | succ n =>
    have h0 : mulUntw f f m (n + 1) = false := by
      simp only [mulUntw, mulUntwAux]
      rw [mulUntw_comm_aux n m f (shiftY f), xor_self']
    cases h : f 0 0 <;> simp [h0, unitH, zeroH]

private lemma generator_relations (r : ℕ) :
    mulTw (basisH (2 ^ r) 0) (basisH (2 ^ r) 0) = basisH 0 (2 ^ r) ∧
    mulTw (basisH 0 (2 ^ r)) (basisH 0 (2 ^ r)) = zeroH ∧
    powTw (basisH (2 ^ r) 0) 4 = zeroH ∧
    mulUntw (basisH (2 ^ r) 0) (basisH (2 ^ r) 0) = zeroH := by
  have h2pos : 0 < 2 ^ r := Nat.pow_pos (by omega : 0 < 2)
  have hsq : mulTw (basisH (2 ^ r) 0) (basisH (2 ^ r) 0) = basisH 0 (2 ^ r) := by
    funext m n
    rw [mulTw_basisH]
    by_cases hmn : m = 0 ∧ n = 2 ^ r
    · rcases hmn with ⟨rfl, rfl⟩
      simp [basisH, trinom]
      omega
    · simp only [basisH, hmn, decide_false, decide_eq_false_iff_not]
      intro ⟨_, hle, _, hdeg, hmod⟩
      simp only [Nat.sub_zero] at hmod
      have hn_lt : n < 2 ^ r := by omega
      have hm : m = 2 * (2 ^ r - n) := by omega
      have hpos : 0 < 2 ^ r - n := by omega
      have hev : Nat.choose m (2 ^ r - n) % 2 = 0 := by
        rw [hm]; exact even_choose_two_mul hpos
      have hmul : (Nat.choose m (2 ^ r - n) * trinom n 0 0) % 2 = 0 := by
        rw [Nat.mul_mod, hev]; simp
      omega
  have hsq2 : mulTw (basisH 0 (2 ^ r)) (basisH 0 (2 ^ r)) = zeroH := by
    funext m n
    rw [mulTw_basisH]
    simp only [zeroH, decide_eq_false_iff_not]
    intro ⟨hjj, hk1, _, hdeg, hmod⟩
    have hn : n = 2 * 2 ^ r := by omega
    have htr : trinom n (2 ^ r) (2 ^ r) = Nat.choose (2 * 2 ^ r) (2 ^ r) := by
      simp only [trinom, hjj, ↓reduceIte]
      rw [hn]
      have : 2 * 2 ^ r - 2 ^ r = 2 ^ r := by omega
      rw [this, Nat.choose_self, Nat.mul_one]
    have hev : trinom n (2 ^ r) (2 ^ r) % 2 = 0 := by
      rw [htr]; exact even_choose_two_mul h2pos
    have hmul : (Nat.choose m (0 - (n - 2 ^ r - 2 ^ r)) * trinom n (2 ^ r) (2 ^ r)) % 2 = 0 := by
      rw [Nat.mul_mod, hev]; simp
    omega
  have hpow4 : powTw (basisH (2 ^ r) 0) 4 = zeroH := by
    simp only [powTw]
    rw [mulTw_unit_right, ← mulTw_assoc, hsq, hsq2]
  have huntw : mulUntw (basisH (2 ^ r) 0) (basisH (2 ^ r) 0) = zeroH := by
    rw [mulUntw_sq_eq_const]
    have h0 : basisH (2 ^ r) 0 0 0 = false := by
      simp only [basisH, decide_eq_false_iff_not]
      intro ⟨h, _⟩; omega
    simp [h0]
  exact ⟨hsq, hsq2, hpow4, huntw⟩

/-! ### Section 5: Lucas mod 2, base-4 encoding, and the isomorphism `phi` -/

private lemma choose_mod_two (n k : ℕ) :
    Nat.choose n k % 2 = (Nat.choose (n / 2) (k / 2) * Nat.choose (n % 2) (k % 2)) % 2 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      by_cases hk : (k + 1) % 2 = 0
      · have hpos : 0 < (k + 1) / 2 := by omega
        simp [Nat.choose_eq_zero_of_lt hpos]
      · have h1 : (k + 1) % 2 = 1 := by omega
        simp [h1]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.choose_succ_succ, Nat.add_mod, ih k, ih (k + 1)]
      have hn : n % 2 = 0 ∨ n % 2 = 1 := by omega
      have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hn with hn | hn <;> rcases hk with hk | hk
      · have h1 : (n + 1) / 2 = n / 2 := by omega
        have h2 : (n + 1) % 2 = 1 := by omega
        have h3 : (k + 1) / 2 = k / 2 := by omega
        have h4 : (k + 1) % 2 = 1 := by omega
        rw [h1, h2, h3, h4, hn, hk]
        simp
      · have h1 : (n + 1) / 2 = n / 2 := by omega
        have h2 : (n + 1) % 2 = 1 := by omega
        have h3 : (k + 1) / 2 = k / 2 + 1 := by omega
        have h4 : (k + 1) % 2 = 0 := by omega
        rw [h1, h2, h3, h4, hn, hk]
        simp
      · have h1 : (n + 1) / 2 = n / 2 + 1 := by omega
        have h2 : (n + 1) % 2 = 0 := by omega
        have h3 : (k + 1) / 2 = k / 2 := by omega
        have h4 : (k + 1) % 2 = 1 := by omega
        rw [h1, h2, h3, h4, hn, hk]
        simp only [Nat.choose_zero_right, Nat.choose_self, Nat.mul_one,
          Nat.choose_zero_succ, Nat.mul_zero, Nat.zero_mod]
        omega
      · have h1 : (n + 1) / 2 = n / 2 + 1 := by omega
        have h2 : (n + 1) % 2 = 0 := by omega
        have h3 : (k + 1) / 2 = k / 2 + 1 := by omega
        have h4 : (k + 1) % 2 = 0 := by omega
        rw [h1, h2, h3, h4, hn, hk]
        simp only [Nat.choose_zero_right, Nat.choose_self, Nat.mul_one]
        rw [Nat.choose_succ_succ, Nat.add_mod]
        simp [Nat.add_mod]

private lemma choose_add_pow2_mod_two (r a : ℕ) (hbit : (a / 2 ^ r) % 2 = 0) :
    Nat.choose (a + 2 ^ r) (2 ^ r) % 2 = 1 := by
  induction r generalizing a with
  | zero =>
    rw [choose_mod_two]
    have h1 : (a + 1) % 2 = 1 := by omega
    simp [h1]
  | succ r ih =>
    rw [choose_mod_two]
    have hdiv1 : (a + 2 ^ (r + 1)) / 2 = a / 2 + 2 ^ r := by
      rw [Nat.pow_succ]; omega
    have hdiv2 : 2 ^ (r + 1) / 2 = 2 ^ r := by
      rw [Nat.pow_succ]; omega
    have hmod2 : 2 ^ (r + 1) % 2 = 0 := by
      rw [Nat.pow_succ]; omega
    rw [hdiv1, hdiv2, hmod2, Nat.choose_zero_right, Nat.mul_one]
    apply ih (a / 2)
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← Nat.pow_succ]
    exact hbit

private lemma powTw_add (f : ℕ → ℕ → Bool) (a b : ℕ) :
    mulTw (powTw f a) (powTw f b) = powTw f (a + b) := by
  induction a with
  | zero => simp [powTw, mulTw_unit_left]
  | succ a ih =>
    simp only [powTw, Nat.succ_add]
    rw [mulTw_assoc, ih]

private lemma powTw_ge_four (r k : ℕ) (hk : 4 ≤ k) :
    powTw (basisH (2 ^ r) 0) k = zeroH := by
  obtain ⟨m, rfl⟩ : ∃ m, k = 4 + m := ⟨k - 4, by omega⟩
  rw [← powTw_add, (generator_relations r).2.2.1, mulTw_zero_left]

private lemma phiBasisAux_eq (fuel₁ fuel₂ r n : ℕ) (h1 : n ≤ fuel₁) (h2 : n ≤ fuel₂) :
    phiBasisAux fuel₁ r n = phiBasisAux fuel₂ r n := by
  induction fuel₁ generalizing fuel₂ r n with
  | zero =>
    have hn : n = 0 := by omega
    subst hn
    induction fuel₂ generalizing r with
    | zero => rfl
    | succ fuel₂ ih =>
      simp only [phiBasisAux, Nat.zero_div, powTw]
      rw [← ih (r + 1) (Nat.zero_le _), mulTw_unit_left]; rfl
  | succ fuel₁ ih =>
    cases fuel₂ with
    | zero =>
      have hn : n = 0 := by omega
      subst hn
      simp only [phiBasisAux, Nat.zero_div, powTw]
      have : phiBasisAux fuel₁ (r + 1) 0 = phiBasisAux 0 (r + 1) 0 :=
        ih 0 (r + 1) 0 (Nat.zero_le _) (Nat.le_refl 0)
      rw [this, mulTw_unit_left]; rfl
    | succ fuel₂ =>
      simp only [phiBasisAux]
      have hdiv1 : n / 4 ≤ fuel₁ := by omega
      have hdiv2 : n / 4 ≤ fuel₂ := by omega
      rw [ih fuel₂ (r + 1) (n / 4) hdiv1 hdiv2]

private lemma phiBasis_zero : phiBasis 0 = unitH := rfl

private lemma phiBasis_rec (n : ℕ) (hn : 0 < n) :
    phiBasis n = mulTw (powTw (basisH 1 0) (n % 4)) (phiBasisAux (n / 4) 1 (n / 4)) := by
  unfold phiBasis
  cases n with
  | zero => omega
  | succ n =>
    simp only [phiBasisAux, Nat.pow_zero]
    rw [phiBasisAux_eq n ((n + 1) / 4) 1 ((n + 1) / 4) (by omega) (Nat.le_refl _)]

private lemma noBase4CarryAux_eq (k₁ k₂ a b : ℕ) (h1 : a + b ≤ k₁) (h2 : a + b ≤ k₂) :
    noBase4CarryAux k₁ a b = noBase4CarryAux k₂ a b := by
  induction k₁ generalizing k₂ a b with
  | zero =>
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    induction k₂ with
    | zero => rfl
    | succ k₂ ih => simp only [noBase4CarryAux, Nat.zero_mod, Nat.zero_div]; exact ih (Nat.zero_le _)
  | succ k₁ ih =>
    cases k₂ with
    | zero =>
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb
      simp only [noBase4CarryAux, Nat.zero_mod, Nat.zero_div]
      have := ih 0 0 0 (Nat.zero_le _) (Nat.le_refl 0)
      simpa [noBase4CarryAux] using this
    | succ k₂ =>
      simp only [noBase4CarryAux]
      rw [ih k₂ (a / 4) (b / 4) (by omega) (by omega)]

private lemma phiBasisAux_mul (fuel r a b : ℕ) (ha : a ≤ fuel) (hb : b ≤ fuel) (hab : a + b ≤ fuel) :
    mulTw (phiBasisAux fuel r a) (phiBasisAux fuel r b) =
      if noBase4CarryAux fuel a b then phiBasisAux fuel r (a + b) else zeroH := by
  induction fuel generalizing r a b with
  | zero =>
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0; subst hb0
    simp [phiBasisAux, noBase4CarryAux, mulTw_unit_left]
  | succ fuel ih =>
    simp only [phiBasisAux, noBase4CarryAux]
    have hrearr :
        mulTw (mulTw (powTw (basisH (2 ^ r) 0) (a % 4)) (phiBasisAux fuel (r + 1) (a / 4)))
              (mulTw (powTw (basisH (2 ^ r) 0) (b % 4)) (phiBasisAux fuel (r + 1) (b / 4))) =
        mulTw (mulTw (powTw (basisH (2 ^ r) 0) (a % 4)) (powTw (basisH (2 ^ r) 0) (b % 4)))
              (mulTw (phiBasisAux fuel (r + 1) (a / 4)) (phiBasisAux fuel (r + 1) (b / 4))) := by
      rw [mulTw_assoc, ← mulTw_assoc (phiBasisAux fuel (r + 1) (a / 4)),
        mulTw_comm (phiBasisAux fuel (r + 1) (a / 4)), mulTw_assoc, ← mulTw_assoc]
    rw [hrearr, powTw_add, ih (r + 1) (a / 4) (b / 4) (by omega) (by omega) (by omega)]
    by_cases hlt : a % 4 + b % 4 < 4
    · have hmod : (a + b) % 4 = a % 4 + b % 4 := by omega
      have hdiv : (a + b) / 4 = a / 4 + b / 4 := by omega
      simp only [hlt, decide_true, Bool.true_and]
      cases hnc : noBase4CarryAux fuel (a / 4) (b / 4)
      · simp [mulTw_zero_right]
      · simp [hmod, hdiv]
    · have hge : 4 ≤ a % 4 + b % 4 := by omega
      rw [powTw_ge_four r (a % 4 + b % 4) hge, mulTw_zero_left]
      simp [hlt]

private lemma phiBasis_mul (a b : ℕ) :
    mulTw (phiBasis a) (phiBasis b) =
      if noBase4Carry a b then phiBasis (a + b) else zeroH := by
  unfold phiBasis noBase4Carry
  rw [phiBasisAux_eq a (a + b) 0 a (Nat.le_refl _) (Nat.le_add_right _ _),
    phiBasisAux_eq b (a + b) 0 b (Nat.le_refl _) (Nat.le_add_left _ _)]
  exact phiBasisAux_mul (a + b) 0 a b (Nat.le_add_right _ _) (Nat.le_add_left _ _) (Nat.le_refl _)

/-! ### Section 6: Base-4 decoding, degree bound, homogeneity, and unitriangularity -/

private def decodeIAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, r, n => (n % 2) * 2 ^ r + decodeIAux fuel (r + 1) (n / 4)

private def decodeJAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, r, n => ((n % 4) / 2) * 2 ^ r + decodeJAux fuel (r + 1) (n / 4)

private def decodeI (n : ℕ) : ℕ := decodeIAux n 0 n
private def decodeJ (n : ℕ) : ℕ := decodeJAux n 0 n
private def degTP (n : ℕ) : ℕ := decodeI n + 2 * decodeJ n

private lemma decodeIAux_eq (f₁ f₂ r n : ℕ) (h1 : n ≤ f₁) (h2 : n ≤ f₂) :
    decodeIAux f₁ r n = decodeIAux f₂ r n := by
  induction f₁ generalizing f₂ r n with
  | zero =>
    have hn : n = 0 := by omega
    subst hn
    induction f₂ generalizing r with
    | zero => rfl
    | succ f₂ ih => simp only [decodeIAux, Nat.zero_mod, Nat.zero_div, Nat.zero_mul, Nat.zero_add]; exact ih (r + 1) (Nat.zero_le _)
  | succ f₁ ih =>
    cases f₂ with
    | zero =>
      have hn : n = 0 := by omega
      subst hn
      simp only [decodeIAux, Nat.zero_mod, Nat.zero_div, Nat.zero_mul, Nat.zero_add]
      exact ih 0 (r + 1) 0 (Nat.zero_le _) (Nat.le_refl 0)
    | succ f₂ =>
      simp only [decodeIAux]
      rw [ih f₂ (r + 1) (n / 4) (by omega) (by omega)]

private lemma decodeJAux_eq (f₁ f₂ r n : ℕ) (h1 : n ≤ f₁) (h2 : n ≤ f₂) :
    decodeJAux f₁ r n = decodeJAux f₂ r n := by
  induction f₁ generalizing f₂ r n with
  | zero =>
    have hn : n = 0 := by omega
    subst hn
    induction f₂ generalizing r with
    | zero => rfl
    | succ f₂ ih => simp only [decodeJAux, Nat.zero_mod, Nat.zero_div, Nat.zero_mul, Nat.zero_add]; exact ih (r + 1) (Nat.zero_le _)
  | succ f₁ ih =>
    cases f₂ with
    | zero =>
      have hn : n = 0 := by omega
      subst hn
      simp only [decodeJAux, Nat.zero_mod, Nat.zero_div, Nat.zero_mul, Nat.zero_add]
      exact ih 0 (r + 1) 0 (Nat.zero_le _) (Nat.le_refl 0)
    | succ f₂ =>
      simp only [decodeJAux]
      rw [ih f₂ (r + 1) (n / 4) (by omega) (by omega)]

private lemma decodeIAux_shift (f r n : ℕ) :
    decodeIAux f (r + 1) n = 2 * decodeIAux f r n := by
  induction f generalizing r n with
  | zero => simp [decodeIAux]
  | succ f ih =>
    simp only [decodeIAux, ih (r + 1) (n / 4), Nat.pow_succ]
    rw [Nat.mul_add, Nat.mul_comm 2 (n % 2 * 2 ^ r), Nat.mul_assoc]

private lemma decodeJAux_shift (f r n : ℕ) :
    decodeJAux f (r + 1) n = 2 * decodeJAux f r n := by
  induction f generalizing r n with
  | zero => simp [decodeJAux]
  | succ f ih =>
    simp only [decodeJAux, ih (r + 1) (n / 4), Nat.pow_succ]
    rw [Nat.mul_add, Nat.mul_comm 2 (n % 4 / 2 * 2 ^ r), Nat.mul_assoc]

private lemma degTP_step (n : ℕ) (hn : 0 < n) :
    degTP n = n % 4 + 2 * degTP (n / 4) := by
  unfold degTP decodeI decodeJ
  cases n with
  | zero => omega
  | succ n =>
    simp only [decodeIAux, decodeJAux, Nat.pow_zero, Nat.mul_one]
    rw [decodeIAux_eq n ((n + 1) / 4) 1 ((n + 1) / 4) (by omega) (Nat.le_refl _),
      decodeJAux_eq n ((n + 1) / 4) 1 ((n + 1) / 4) (by omega) (Nat.le_refl _),
      decodeIAux_shift, decodeJAux_shift]
    omega

private lemma le_sq_degTP_aux : ∀ B n : ℕ, n ≤ B → n ≤ (degTP n) ^ 2 := by
  intro B
  induction B with
  | zero =>
    intro n hn
    have : n = 0 := by omega
    subst this; simp [degTP, decodeI, decodeJ, decodeIAux, decodeJAux]
  | succ B ih =>
    intro n hn
    by_cases h0 : n = 0
    · subst h0; simp [degTP, decodeI, decodeJ, decodeIAux, decodeJAux]
    · have hpos : 0 < n := by omega
      have hq : n / 4 ≤ (degTP (n / 4)) ^ 2 := ih (n / 4) (by omega)
      rw [degTP_step n hpos]
      have hd : n % 4 ≤ (n % 4) ^ 2 := by
        have : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
        rcases this with h | h | h | h <;> simp [h]
      have hdecomp : n = 4 * (n / 4) + n % 4 := by omega
      have hsq : (n % 4) ^ 2 + 4 * (degTP (n / 4)) ^ 2 ≤ (n % 4 + 2 * degTP (n / 4)) ^ 2 := by
        simp only [Nat.pow_two]
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have h4 : 2 * degTP (n / 4) * (2 * degTP (n / 4)) = 4 * (degTP (n / 4) * degTP (n / 4)) := by
          rw [Nat.mul_assoc, ← Nat.mul_assoc (degTP (n / 4)) 2, Nat.mul_comm (degTP (n / 4)) 2,
            Nat.mul_assoc, ← Nat.mul_assoc 2 2]
        rw [h4]
        omega
      omega

private lemma le_sq_degTP (n : ℕ) : n ≤ (degTP n) ^ 2 :=
  le_sq_degTP_aux n n (Nat.le_refl _)

private lemma decodeIAux_div_pow_mod_two (f r n : ℕ) :
    (decodeIAux f (r + 1) n / 2 ^ r) % 2 = 0 := by
  rw [decodeIAux_shift]
  have hdiv : ∀ k m : ℕ, (2 * decodeIAux f k m) = 2 ^ (k + 1) * decodeIAux f 0 m := by
    intro k
    induction k with
    | zero => intro m; simp
    | succ k ih =>
      intro m
      rw [decodeIAux_shift, ih m, ← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ (k + 1)), ← Nat.pow_succ]
  rw [hdiv r n, Nat.pow_succ, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.pow_pos (by omega : 0 < 2))]
  omega

private lemma decodeJAux_div_pow_mod_two (f r n : ℕ) :
    (decodeJAux f (r + 1) n / 2 ^ r) % 2 = 0 := by
  rw [decodeJAux_shift]
  have hdiv : ∀ k m : ℕ, (2 * decodeJAux f k m) = 2 ^ (k + 1) * decodeJAux f 0 m := by
    intro k
    induction k with
    | zero => intro m; simp
    | succ k ih =>
      intro m
      rw [decodeJAux_shift, ih m, ← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ (k + 1)), ← Nat.pow_succ]
  rw [hdiv r n, Nat.pow_succ, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.pow_pos (by omega : 0 < 2))]
  omega

/-- Homogeneity preservation under `mulTw`. -/
private lemma mulTw_homog {f g : ℕ → ℕ → Bool} {d₁ d₂ : ℕ}
    (hf : ∀ i j, i + 2 * j ≠ d₁ → f i j = false)
    (hg : ∀ i j, i + 2 * j ≠ d₂ → g i j = false)
    (m n : ℕ) (hmn : m + 2 * n ≠ d₁ + d₂) :
    mulTw f g m n = false := by
  rw [mulTw_eq_formula, mulTwFormula_eq_trinom]
  rw [xorRange_congr (q := fun _ => false)]
  · exact xorRange_false (m + 1)
  · intro a ha
    rw [xorRange_congr (q := fun _ => false)]
    · exact xorRange_false (n + 1)
    · intro j _
      rw [xorRange_congr (q := fun _ => false)]
      · exact xorRange_false (n + 1)
      · intro j' _
        by_cases hjj : j + j' ≤ n
        · have hne : a + (n - j - j') + 2 * j ≠ d₁ ∨ m - a + (n - j - j') + 2 * j' ≠ d₂ := by
            by_contra hboth
            have h1 : a + (n - j - j') + 2 * j = d₁ := by
              by_contra h1; exact hboth (Or.inl h1)
            have h2 : m - a + (n - j - j') + 2 * j' = d₂ := by
              by_contra h2; exact hboth (Or.inr h2)
            omega
          rcases hne with h1 | h2
          · simp [hf _ _ h1]
          · simp [hg _ _ h2]
        · simp [trinom, hjj]

/-- Leading-term propagation when multiplying a homogeneous upper-triangular element by `basisH i₂ j₂`. -/
private lemma mulTw_leading_step {f : ℕ → ℕ → Bool} {i₁ j₁ i₂ j₂ : ℕ}
    (hhom : ∀ i j, i + 2 * j ≠ i₁ + 2 * j₁ → f i j = false)
    (htop : ∀ i j, i₁ < i → f i j = false)
    (hval : f i₁ j₁ = true)
    (hc1 : Nat.choose (i₁ + i₂) i₁ % 2 = 1)
    (hc2 : Nat.choose (j₁ + j₂) j₁ % 2 = 1) :
    (∀ m n, m + 2 * n ≠ (i₁ + i₂) + 2 * (j₁ + j₂) → mulTw f (basisH i₂ j₂) m n = false) ∧
    (∀ m n, i₁ + i₂ < m → mulTw f (basisH i₂ j₂) m n = false) ∧
    mulTw f (basisH i₂ j₂) (i₁ + i₂) (j₁ + j₂) = true := by
  have hhom' : ∀ m n, m + 2 * n ≠ (i₁ + i₂) + 2 * (j₁ + j₂) → mulTw f (basisH i₂ j₂) m n = false := by
    intro m n hne
    apply mulTw_homog (d₁ := i₁ + 2 * j₁) (d₂ := i₂ + 2 * j₂) hhom
    · intro i j hij
      by_cases h : i = i₂ ∧ j = j₂
      · exfalso; rcases h with ⟨rfl, rfl⟩; exact hij rfl
      · simp [basisH, h]
    · omega
  have htop' : ∀ m n, i₁ + i₂ < m → mulTw f (basisH i₂ j₂) m n = false := by
    intro m n hm
    rw [mulTw_eq_formula, mulTwFormula_eq_trinom]
    rw [xorRange_congr (q := fun _ => false)]
    · exact xorRange_false (m + 1)
    · intro a ha
      rw [xorRange_congr (q := fun _ => false)]
      · exact xorRange_false (n + 1)
      · intro j _
        rw [xorRange_congr (q := fun _ => false)]
        · exact xorRange_false (n + 1)
        · intro j' _
          by_cases h2 : m - a + (n - j - j') = i₂ ∧ j' = j₂
          · have hbig : i₁ < a + (n - j - j') := by omega
            simp [htop _ _ hbig]
          · simp [basisH, h2]
  have hval' : mulTw f (basisH i₂ j₂) (i₁ + i₂) (j₁ + j₂) = true := by
    rw [mulTw_eq_formula, mulTwFormula_eq_trinom]
    rw [xorRange_single (i := i₁) (by omega)]
    · rw [xorRange_single (i := j₁) (by omega)]
      · rw [xorRange_single (i := j₂) (by omega)]
        · have hk : j₁ + j₂ - j₁ - j₂ = 0 := by omega
          have hsub : i₁ + i₂ - i₁ = i₂ := by omega
          have htr : trinom (j₁ + j₂) j₁ j₂ = Nat.choose (j₁ + j₂) j₁ := by
            simp only [trinom, Nat.le_refl, ↓reduceIte]
            have : j₁ + j₂ - j₁ = j₂ := by omega
            rw [this, Nat.choose_self, Nat.mul_one]
          rw [hk, hsub, Nat.add_zero, Nat.add_zero, hval, htr]
          have hmod : (Nat.choose (i₁ + i₂) i₁ * Nat.choose (j₁ + j₂) j₁) % 2 = 1 := by
            rw [Nat.mul_mod, hc1, hc2]
          simp [basisH, hmod]
        · intro j' _ hne
          simp [basisH, hne]
      · intro j _ hne
        rw [xorRange_congr (q := fun _ => false)]
        · exact xorRange_false (j₁ + j₂ + 1)
        · intro j' _
          by_cases hj' : j' = j₂
          · subst hj'
            by_cases hle : j + j' ≤ j₁ + j'
            · by_cases hlt : j < j₁
              · have hbig : i₁ < i₁ + (j₁ + j' - j - j') := by omega
                simp [htop _ _ hbig]
              · have htr : trinom (j₁ + j') j j' = 0 := by simp [trinom]; intro h; omega
                simp [htr]
            · have htr : trinom (j₁ + j') j j' = 0 := by simp [trinom, hle]
              simp [htr]
          · simp [basisH, hj']
    · intro a ha hne
      rw [xorRange_congr (q := fun _ => false)]
      · exact xorRange_false (j₁ + j₂ + 1)
      · intro j _
        rw [xorRange_congr (q := fun _ => false)]
        · exact xorRange_false (j₁ + j₂ + 1)
        · intro j' _
          by_cases h2 : i₁ + i₂ - a + (j₁ + j₂ - j - j') = i₂ ∧ j' = j₂
          · rcases h2 with ⟨h2a, rfl⟩
            by_cases hle : j + j' ≤ j₁ + j'
            · have hbig : i₁ < a + (j₁ + j' - j - j') := by omega
              simp [htop _ _ hbig]
            · have htr : trinom (j₁ + j') j j' = 0 := by simp [trinom, hle]
              simp [htr]
          · simp [basisH, h2]
  exact ⟨hhom', htop', hval'⟩

private lemma powTw_basis_three (r : ℕ) :
    powTw (basisH (2 ^ r) 0) 3 = basisH (2 ^ r) (2 ^ r) := by
  simp only [powTw]
  rw [mulTw_unit_right, mulTw_comm (basisH (2 ^ r) 0), mulTw_assoc,
    (generator_relations r).1]
  funext m n
  rw [mulTw_basisH]
  by_cases hmn : m = 2 ^ r ∧ n = 2 ^ r
  · rcases hmn with ⟨rfl, rfl⟩
    simp [basisH, trinom]
  · simp only [basisH, hmn, decide_false, decide_eq_false_iff_not]
    intro ⟨hjj, hk1, hk2, hdeg, _⟩
    omega

private lemma phiBasisAux_unitriangular (fuel r n : ℕ) :
    (∀ m k, m + 2 * k ≠ decodeIAux fuel r n + 2 * decodeJAux fuel r n →
      phiBasisAux fuel r n m k = false) ∧
    (∀ m k, decodeIAux fuel r n < m → phiBasisAux fuel r n m k = false) ∧
    phiBasisAux fuel r n (decodeIAux fuel r n) (decodeJAux fuel r n) = true := by
  induction fuel generalizing r n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro m k hne
      simp only [decodeIAux, decodeJAux, Nat.mul_zero, Nat.add_zero] at hne
      have : ¬ (m = 0 ∧ k = 0) := by intro ⟨hm, hk⟩; subst hm; subst hk; exact hne rfl
      simp [phiBasisAux, unitH, this]
    · intro m k hm
      simp only [decodeIAux] at hm
      simp [phiBasisAux, unitH, Nat.ne_of_gt hm]
    · simp [phiBasisAux, decodeIAux, decodeJAux, unitH]
  | succ fuel ih =>
    rcases ih (r + 1) (n / 4) with ⟨hhom, htop, hval⟩
    simp only [phiBasisAux, decodeIAux, decodeJAux]
    have hbitI : (decodeIAux fuel (r + 1) (n / 4) / 2 ^ r) % 2 = 0 :=
      decodeIAux_div_pow_mod_two fuel r (n / 4)
    have hbitJ : (decodeJAux fuel (r + 1) (n / 4) / 2 ^ r) % 2 = 0 :=
      decodeJAux_div_pow_mod_two fuel r (n / 4)
    have hcI : Nat.choose (decodeIAux fuel (r + 1) (n / 4) + 2 ^ r) (decodeIAux fuel (r + 1) (n / 4)) % 2 = 1 := by
      have hsym := Nat.choose_symm (Nat.le_add_right (decodeIAux fuel (r + 1) (n / 4)) (2 ^ r))
      rw [Nat.add_sub_cancel_left] at hsym
      rw [← hsym]
      exact choose_add_pow2_mod_two r _ hbitI
    have hcJ : Nat.choose (decodeJAux fuel (r + 1) (n / 4) + 2 ^ r) (decodeJAux fuel (r + 1) (n / 4)) % 2 = 1 := by
      have hsym := Nat.choose_symm (Nat.le_add_right (decodeJAux fuel (r + 1) (n / 4)) (2 ^ r))
      rw [Nat.add_sub_cancel_left] at hsym
      rw [← hsym]
      exact choose_add_pow2_mod_two r _ hbitJ
    have hmod4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hmod4 with h0 | h1 | h2 | h3
    · have hm2 : n % 2 = 0 := by omega
      simp only [h0, hm2, powTw, mulTw_unit_left, Nat.zero_div, Nat.zero_mul, Nat.zero_add]
      exact ⟨hhom, htop, hval⟩
    · have hm2 : n % 2 = 1 := by omega
      simp only [h1, hm2, Nat.one_mul, Nat.reduceDiv, Nat.zero_mul, Nat.zero_add]
      have hp1 : powTw (basisH (2 ^ r) 0) 1 = basisH (2 ^ r) 0 := by
        simp [powTw, mulTw_unit_right]
      rw [hp1, mulTw_comm]
      have hstep := mulTw_leading_step (i₂ := 2 ^ r) (j₂ := 0) hhom htop hval hcI (by simp)
      refine ⟨?_, ?_, ?_⟩
      · intro m k hne; apply hstep.1; omega
      · intro m k hm; apply hstep.2.1; omega
      · have h1' : 2 ^ r + decodeIAux fuel (r + 1) (n / 4) = decodeIAux fuel (r + 1) (n / 4) + 2 ^ r := Nat.add_comm _ _
        rw [h1']; simpa using hstep.2.2
    · have hm2 : n % 2 = 0 := by omega
      simp only [h2, hm2, Nat.zero_mul, Nat.zero_add, Nat.reduceDiv, Nat.one_mul]
      have hp2 : powTw (basisH (2 ^ r) 0) 2 = basisH 0 (2 ^ r) := by
        simp only [powTw, mulTw_unit_right]
        exact (generator_relations r).1
      rw [hp2, mulTw_comm]
      have hstep := mulTw_leading_step (i₂ := 0) (j₂ := 2 ^ r) hhom htop hval (by simp) hcJ
      refine ⟨?_, ?_, ?_⟩
      · intro m k hne; apply hstep.1; omega
      · intro m k hm; apply hstep.2.1; omega
      · have h2' : 2 ^ r + decodeJAux fuel (r + 1) (n / 4) = decodeJAux fuel (r + 1) (n / 4) + 2 ^ r := Nat.add_comm _ _
        rw [h2']; simpa using hstep.2.2
    · have hm2 : n % 2 = 1 := by omega
      simp only [h3, hm2, Nat.one_mul, Nat.reduceDiv]
      rw [powTw_basis_three, mulTw_comm]
      have hstep := mulTw_leading_step (i₂ := 2 ^ r) (j₂ := 2 ^ r) hhom htop hval hcI hcJ
      refine ⟨?_, ?_, ?_⟩
      · intro m k hne; apply hstep.1; omega
      · intro m k hm; apply hstep.2.1; omega
      · have h1' : 2 ^ r + decodeIAux fuel (r + 1) (n / 4) = decodeIAux fuel (r + 1) (n / 4) + 2 ^ r := Nat.add_comm _ _
        have h2' : 2 ^ r + decodeJAux fuel (r + 1) (n / 4) = decodeJAux fuel (r + 1) (n / 4) + 2 ^ r := Nat.add_comm _ _
        rw [h1', h2']; exact hstep.2.2

private lemma phiBasis_unitriangular (n : ℕ) :
    (∀ m k, m + 2 * k ≠ degTP n → phiBasis n m k = false) ∧
    (∀ m k, decodeI n < m → phiBasis n m k = false) ∧
    phiBasis n (decodeI n) (decodeJ n) = true :=
  phiBasisAux_unitriangular n 0 n

private lemma phi_eq_xorRange_of_bound (f : ℕ → Bool) (B : ℕ)
    (hf : ∀ n, B ≤ n → f n = false) (m k : ℕ) :
    phi f m k = xorRange (fun n => f n && phiBasis n m k) B := by
  unfold phi
  by_cases hle : B ≤ (m + 2 * k) ^ 2 + 1
  · exact xorRange_extend hle _ (fun n hn _ => by simp [hf n hn])
  · symm
    apply xorRange_extend (by omega)
    intro n hn _
    have hdeg : degTP n ≠ m + 2 * k := by
      intro hEq
      have := le_sq_degTP n
      rw [hEq] at this
      omega
    simp [(phiBasis_unitriangular n).1 m k (Ne.symm hdeg)]

private lemma phi_zeroTP : phi zeroTP = zeroH := by
  funext m k
  unfold phi zeroTP zeroH
  rw [xorRange_congr (q := fun _ => false) (fun _ _ => by simp)]
  exact xorRange_false _

private lemma phi_basisTP (n : ℕ) : phi (basisTP n) = phiBasis n := by
  funext m k
  by_cases hdeg : m + 2 * k = degTP n
  · unfold phi
    have hn : n < (m + 2 * k) ^ 2 + 1 := by
      rw [hdeg]; have := le_sq_degTP n; omega
    rw [xorRange_single hn]
    · simp [basisTP]
    · intro j _ hne
      simp [basisTP, hne]
  · rw [(phiBasis_unitriangular n).1 m k hdeg]
    unfold phi
    rw [xorRange_congr (q := fun _ => false)]
    · exact xorRange_false _
    · intro j _
      by_cases hj : j = n
      · subst hj; simp [basisTP, (phiBasis_unitriangular j).1 m k hdeg]
      · simp [basisTP, hj]

private lemma phi_unitTP : phi unitTP = unitH := by
  have : unitTP = basisTP 0 := rfl
  rw [this, phi_basisTP, phiBasis_zero]

private lemma phi_addTP (f g : ℕ → Bool) : phi (addTP f g) = addH (phi f) (phi g) := by
  funext m k
  unfold phi addTP addH
  rw [← xorRange_xor]
  apply xorRange_congr; intro n _
  exact and_xor_right' (f n) (g n) (phiBasis n m k)

private lemma mulTw_xorRange_left (p : ℕ → ℕ → ℕ → Bool) (g : ℕ → ℕ → Bool) (k m n : ℕ) :
    mulTw (fun i j => xorRange (fun t => p t i j) k) g m n =
      xorRange (fun t => mulTw (p t) g m n) k := by
  induction k with
  | zero =>
    have h0 : (fun i j => xorRange (fun t => p t i j) 0) = zeroH := rfl
    rw [h0, mulTw_zero_left]; rfl
  | succ k ih =>
    have hadd : (fun i j => xorRange (fun t => p t i j) (k + 1)) =
        addH (fun i j => xorRange (fun t => p t i j) k) (p k) := rfl
    rw [hadd, mulTw_add_left]
    simp only [addH, xorRange, ih]

private lemma mulTw_xorRange_right (f : ℕ → ℕ → Bool) (p : ℕ → ℕ → ℕ → Bool) (k m n : ℕ) :
    mulTw f (fun i j => xorRange (fun t => p t i j) k) m n =
      xorRange (fun t => mulTw f (p t) m n) k := by
  rw [mulTw_comm, mulTw_xorRange_left]
  apply xorRange_congr; intro t _
  rw [mulTw_comm]

private lemma mulTw_and_left (b : Bool) (f g : ℕ → ℕ → Bool) (m n : ℕ) :
    mulTw (fun i j => b && f i j) g m n = (b && mulTw f g m n) := by
  cases b
  · have : (fun i j => false && f i j) = zeroH := rfl
    rw [this, mulTw_zero_left]; rfl
  · rfl

private lemma mulTw_and_right (f g : ℕ → ℕ → Bool) (b : Bool) (m n : ℕ) :
    mulTw f (fun i j => b && g i j) m n = (b && mulTw f g m n) := by
  rw [mulTw_comm, mulTw_and_left, mulTw_comm]

private lemma phi_mulTP (f g : ℕ → Bool) (hf : IsFinSuppTP f) (hg : IsFinSuppTP g) :
    phi (mulTP f g) = mulTw (phi f) (phi g) := by
  obtain ⟨B₁, hB₁⟩ := hf
  obtain ⟨B₂, hB₂⟩ := hg
  have hmulB : ∀ n, B₁ + B₂ ≤ n → mulTP f g n = false := by
    intro n hn
    unfold mulTP
    rw [xorRange_congr (q := fun _ => false)]
    · exact xorRange_false (n + 1)
    · intro a ha
      by_cases ha1 : B₁ ≤ a
      · simp [hB₁ a ha1]
      · have ha2 : B₂ ≤ n - a := by omega
        simp [hB₂ (n - a) ha2]
  funext m k
  rw [phi_eq_xorRange_of_bound (mulTP f g) (B₁ + B₂) hmulB m k]
  have hf_eq : phi f = fun i j => xorRange (fun a => f a && phiBasis a i j) B₁ := by
    funext i j; exact phi_eq_xorRange_of_bound f B₁ hB₁ i j
  have hg_eq : phi g = fun i j => xorRange (fun b => g b && phiBasis b i j) B₂ := by
    funext i j; exact phi_eq_xorRange_of_bound g B₂ hB₂ i j
  rw [hf_eq, hg_eq, mulTw_xorRange_left]
  -- Simplify RHS to double xorRange over a < B₁, b < B₂
  have hRHS :
      xorRange (fun a => mulTw (fun i j => f a && phiBasis a i j)
        (fun i j => xorRange (fun b => g b && phiBasis b i j) B₂) m k) B₁ =
      xorRange (fun a => xorRange (fun b =>
        (noBase4Carry a b && f a && g b) && phiBasis (a + b) m k) B₂) B₁ := by
    apply xorRange_congr; intro a _
    rw [mulTw_xorRange_right]
    apply xorRange_congr; intro b _
    rw [mulTw_and_left, mulTw_and_right, phiBasis_mul]
    cases hnc : noBase4Carry a b
    · simp [zeroH]
    · simp [Bool.and_assoc]
  rw [hRHS]
  -- Simplify LHS to the same double xorRange
  have hLHS :
      xorRange (fun n => mulTP f g n && phiBasis n m k) (B₁ + B₂) =
      xorRange (fun a => xorRange (fun b =>
        (noBase4Carry a b && f a && g b) && phiBasis (a + b) m k) B₂) B₁ := by
    have hinner : ∀ n, n < B₁ + B₂ →
        (mulTP f g n && phiBasis n m k) =
        xorRange (fun a =>
          (if a ≤ n then noBase4Carry a (n - a) && f a && g (n - a) else false) &&
            phiBasis n m k) B₁ := by
      intro n _
      unfold mulTP
      rw [← xorRange_and_right]
      by_cases hle : n + 1 ≤ B₁
      · symm
        rw [xorRange_extend hle
          (p := fun a => (if a ≤ n then noBase4Carry a (n - a) && f a && g (n - a) else false) && phiBasis n m k)
          (fun a ha _ => by simp [Nat.not_le.mpr ha])]
        apply xorRange_congr; intro a ha
        have : a ≤ n := by omega
        simp [this]
      · have hlt : B₁ ≤ n + 1 := by omega
        rw [xorRange_extend hlt
          (p := fun a => (noBase4Carry a (n - a) && f a && g (n - a)) && phiBasis n m k)
          (fun a ha _ => by simp [hB₁ a ha])]
        apply xorRange_congr; intro a ha
        have : a ≤ n := by omega
        simp [this]
    rw [xorRange_congr hinner, xorRange_swap]
    apply xorRange_congr; intro a ha
    -- Now compare xorRange over n < B₁ + B₂ with xorRange over b < B₂ via n = a + b
    have hsplit : ∀ K : ℕ,
        xorRange (fun n => (if a ≤ n then noBase4Carry a (n - a) && f a && g (n - a) else false) &&
          phiBasis n m k) (a + K) =
        xorRange (fun b => (noBase4Carry a b && f a && g b) && phiBasis (a + b) m k) K := by
      intro K
      induction K with
      | zero =>
        rw [Nat.add_zero]
        rw [xorRange_congr (q := fun _ => false)]
        · exact xorRange_false a
        · intro n hn
          have : ¬ (a ≤ n) := by omega
          simp [this]
      | succ K ih =>
        rw [← Nat.add_assoc]
        simp only [xorRange]
        rw [ih]
        have hle : a ≤ a + K := Nat.le_add_right a K
        simp [hle]
    have hlen : B₁ + B₂ = a + (B₁ + B₂ - a) := by omega
    rw [hlen, hsplit (B₁ + B₂ - a)]
    apply xorRange_extend (by omega)
    intro b hb _
    simp [hB₂ b hb]
  rw [hLHS]

private lemma phi_finSupp (f : ℕ → Bool) (hf : IsFinSuppTP f) : IsFinSuppH (phi f) := by
  obtain ⟨B, hB⟩ := hf
  -- Every n < B has degTP n ≤ 3 * B
  have hdeg_le : ∀ n, degTP n ≤ 3 * n := by
    intro n
    have haux : ∀ k, ∀ x ≤ k, degTP x ≤ 3 * x := by
      intro k
      induction k with
      | zero =>
        intro x hx
        have : x = 0 := by omega
        subst this; simp [degTP, decodeI, decodeJ, decodeIAux, decodeJAux]
      | succ k ih =>
        intro x hx
        by_cases h0 : x = 0
        · subst h0; simp [degTP, decodeI, decodeJ, decodeIAux, decodeJAux]
        · rw [degTP_step x (by omega)]
          have hq := ih (x / 4) (by omega)
          omega
    exact haux n n (Nat.le_refl _)
  refine ⟨3 * B + 1, fun m k hmk => ?_⟩
  rw [phi_eq_xorRange_of_bound f B hB m k]
  rw [xorRange_congr (q := fun _ => false)]
  · exact xorRange_false B
  · intro n hn
    have hd : degTP n ≤ 3 * n := hdeg_le n
    have hne : m + 2 * k ≠ degTP n := by omega
    simp [(phiBasis_unitriangular n).1 m k hne]

/-! ### Section 7: Encoding `(i, j) ↔ n`, injectivity and surjectivity of `phi` -/

private def encodeIJAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, i, j => (i % 2 + 2 * (j % 2)) + 4 * encodeIJAux fuel (i / 2) (j / 2)

private def encodeIJ (i j : ℕ) : ℕ := encodeIJAux (i + j) i j

private lemma decodeI_encodeIJ_aux (fuel i j : ℕ) (h : i + j ≤ fuel) :
    decodeI (encodeIJAux fuel i j) = i ∧ decodeJ (encodeIJAux fuel i j) = j := by
  induction fuel generalizing i j with
  | zero =>
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst hi; subst hj
    simp [encodeIJAux, decodeI, decodeJ, decodeIAux, decodeJAux]
  | succ fuel ih =>
    rcases ih (i / 2) (j / 2) (by omega) with ⟨hI, hJ⟩
    let q := encodeIJAux fuel (i / 2) (j / 2)
    let d := i % 2 + 2 * (j % 2)
    have hd : d < 4 := by omega
    have hn : encodeIJAux (fuel + 1) i j = d + 4 * q := rfl
    rw [hn]
    by_cases h0 : d + 4 * q = 0
    · have hd0 : d = 0 := by omega
      have hq0 : encodeIJAux fuel (i / 2) (j / 2) = 0 := by omega
      rw [hq0] at hI hJ
      have hi2 : i / 2 = 0 := by simpa [decodeI, decodeIAux] using hI.symm
      have hj2 : j / 2 = 0 := by simpa [decodeJ, decodeJAux] using hJ.symm
      have hi0 : i = 0 := by omega
      have hj0 : j = 0 := by omega
      subst hi0; subst hj0
      simp [h0, decodeI, decodeJ, decodeIAux, decodeJAux]
    · have hdiv : (d + 4 * q) / 4 = q := by omega
      have hmod2 : (d + 4 * q) % 2 = i % 2 := by omega
      have hmod4 : (d + 4 * q) % 4 / 2 = j % 2 := by omega
      have hI' : decodeI (d + 4 * q) = i % 2 + 2 * decodeI q := by
        unfold decodeI
        cases hEq : d + 4 * q with
        | zero => exact absurd hEq h0
        | succ m =>
          simp only [decodeIAux, Nat.pow_zero, Nat.mul_one]
          rw [← hEq, hmod2, hdiv]
          rw [decodeIAux_eq m q 1 q (by omega) (Nat.le_refl _), decodeIAux_shift]
      have hJ' : decodeJ (d + 4 * q) = j % 2 + 2 * decodeJ q := by
        unfold decodeJ
        cases hEq : d + 4 * q with
        | zero => exact absurd hEq h0
        | succ m =>
          simp only [decodeJAux, Nat.pow_zero, Nat.mul_one]
          rw [← hEq, hmod4, hdiv]
          rw [decodeJAux_eq m q 1 q (by omega) (Nat.le_refl _), decodeJAux_shift]
      rw [hI', hJ', hI, hJ]
      omega

private lemma decodeI_encodeIJ (i j : ℕ) : decodeI (encodeIJ i j) = i :=
  (decodeI_encodeIJ_aux (i + j) i j (Nat.le_refl _)).1

private lemma decodeJ_encodeIJ (i j : ℕ) : decodeJ (encodeIJ i j) = j :=
  (decodeI_encodeIJ_aux (i + j) i j (Nat.le_refl _)).2

private lemma decode_inj_aux : ∀ B n₁ n₂ : ℕ, n₁ ≤ B → n₂ ≤ B →
    decodeI n₁ = decodeI n₂ → decodeJ n₁ = decodeJ n₂ → n₁ = n₂ := by
  intro B
  induction B with
  | zero => intro n₁ n₂ h1 h2 _ _; omega
  | succ B ih =>
    intro n₁ n₂ h1 h2 hI hJ
    have hstepI : ∀ n, decodeI n = n % 2 + 2 * decodeI (n / 4) := by
      intro n
      cases n with
      | zero => simp [decodeI, decodeIAux]
      | succ m =>
        unfold decodeI
        simp only [decodeIAux, Nat.pow_zero, Nat.mul_one]
        rw [decodeIAux_eq m ((m + 1) / 4) 1 ((m + 1) / 4) (by omega) (Nat.le_refl _), decodeIAux_shift]
    have hstepJ : ∀ n, decodeJ n = (n % 4) / 2 + 2 * decodeJ (n / 4) := by
      intro n
      cases n with
      | zero => simp [decodeJ, decodeJAux]
      | succ m =>
        unfold decodeJ
        simp only [decodeJAux, Nat.pow_zero, Nat.mul_one]
        rw [decodeJAux_eq m ((m + 1) / 4) 1 ((m + 1) / 4) (by omega) (Nat.le_refl _), decodeJAux_shift]
    rw [hstepI n₁, hstepI n₂] at hI
    rw [hstepJ n₁, hstepJ n₂] at hJ
    have hm2 : n₁ % 2 = n₂ % 2 := by omega
    have hm4 : (n₁ % 4) / 2 = (n₂ % 4) / 2 := by omega
    have hqI : decodeI (n₁ / 4) = decodeI (n₂ / 4) := by omega
    have hqJ : decodeJ (n₁ / 4) = decodeJ (n₂ / 4) := by omega
    have hq : n₁ / 4 = n₂ / 4 := ih (n₁ / 4) (n₂ / 4) (by omega) (by omega) hqI hqJ
    omega

private lemma decode_inj {n₁ n₂ : ℕ} (hI : decodeI n₁ = decodeI n₂) (hJ : decodeJ n₁ = decodeJ n₂) :
    n₁ = n₂ :=
  decode_inj_aux (max n₁ n₂) n₁ n₂ (Nat.le_max_left _ _) (Nat.le_max_right _ _) hI hJ

private lemma phi_eq_zero_imp_zero (f : ℕ → Bool) (hf : IsFinSuppTP f) (h0 : phi f = zeroH) :
    f = zeroTP := by
  obtain ⟨B, hB⟩ := hf
  -- Show f n = false for all n by strong induction on (B - n)? No, by descending induction on decodeI n!
  -- Even simpler: prove for every M, ∀ n < B, M ≤ decodeI n → f n = false, by descending induction!
  -- Better: find max decodeI among {n < B | f n = true} constructively!
  have hmax : ∀ K : ℕ, (∃ n < K, f n = true) →
      ∃ n₀ < K, f n₀ = true ∧ ∀ n < K, f n = true → decodeI n ≤ decodeI n₀ := by
    intro K
    induction K with
    | zero => rintro ⟨n, hn, _⟩; omega
    | succ K ih =>
      rintro ⟨n, hn, hfn⟩
      by_cases hprev : ∃ m < K, f m = true
      · rcases ih hprev with ⟨n₀, hn₀, hfn₀, hmax₀⟩
        by_cases hK : f K = true
        · by_cases hcmp : decodeI n₀ ≤ decodeI K
          · refine ⟨K, Nat.lt_succ_self K, hK, fun m hm hfm => ?_⟩
            by_cases hmK : m = K
            · subst hmK; exact Nat.le_refl _
            · exact Nat.le_trans (hmax₀ m (by omega) hfm) hcmp
          · refine ⟨n₀, Nat.lt_succ_of_lt hn₀, hfn₀, fun m hm hfm => ?_⟩
            by_cases hmK : m = K
            · subst hmK; omega
            · exact hmax₀ m (by omega) hfm
        · refine ⟨n₀, Nat.lt_succ_of_lt hn₀, hfn₀, fun m hm hfm => ?_⟩
          by_cases hmK : m = K
          · subst hmK; exact absurd hfm hK
          · exact hmax₀ m (by omega) hfm
      · have hnK : n = K := by
          by_contra hne; exact hprev ⟨n, by omega, hfn⟩
        subst hnK
        refine ⟨n, Nat.lt_succ_self n, hfn, fun m hm hfm => ?_⟩
        by_cases hmn : m = n
        · subst hmn; exact Nat.le_refl _
        · exfalso; exact hprev ⟨m, by omega, hfm⟩
  funext n
  by_contra hne
  have hfn : f n = true := by cases h : f n <;> simp_all [zeroTP]
  have hnB : n < B := by
    by_contra hge; have := hB n (by omega); rw [hfn] at this; exact Bool.noConfusion this
  rcases hmax B ⟨n, hnB, hfn⟩ with ⟨n₀, hn₀B, hfn₀, hmax₀⟩
  have hphi0 : phi f (decodeI n₀) (decodeJ n₀) = false := by rw [h0]; rfl
  rw [phi_eq_xorRange_of_bound f B hB] at hphi0
  rw [xorRange_single hn₀B] at hphi0
  · rw [hfn₀, (phiBasis_unitriangular n₀).2.2] at hphi0
    exact Bool.noConfusion hphi0
  · intro m hmB hne0
    by_cases hfm : f m = true
    · have hle : decodeI m ≤ decodeI n₀ := hmax₀ m hmB hfm
      by_cases hlt : decodeI m < decodeI n₀
      · simp [(phiBasis_unitriangular m).2.1 (decodeI n₀) (decodeJ n₀) hlt]
      · have hIeq : decodeI m = decodeI n₀ := by omega
        have hJne : decodeJ m ≠ decodeJ n₀ := fun hJeq => hne0 (decode_inj hIeq hJeq)
        have hdegne : decodeI n₀ + 2 * decodeJ n₀ ≠ degTP m := by
          unfold degTP; omega
        simp [(phiBasis_unitriangular m).1 (decodeI n₀) (decodeJ n₀) hdegne]
    · have hfm0 : f m = false := by cases h : f m <;> simp_all
      simp [hfm0]

private lemma phi_injective (f g : ℕ → Bool) (hf : IsFinSuppTP f) (hg : IsFinSuppTP g)
    (hEq : phi f = phi g) : f = g := by
  have hfin : IsFinSuppTP (addTP f g) := by
    obtain ⟨B₁, hB₁⟩ := hf
    obtain ⟨B₂, hB₂⟩ := hg
    refine ⟨max B₁ B₂, fun n hn => ?_⟩
    simp [addTP, hB₁ n (le_trans (Nat.le_max_left _ _) hn),
      hB₂ n (le_trans (Nat.le_max_right _ _) hn)]
  have h0 : phi (addTP f g) = zeroH := by
    rw [phi_addTP, hEq]
    funext m k; simp [addH, zeroH]
  have hadd0 := phi_eq_zero_imp_zero (addTP f g) hfin h0
  funext n
  have := congrFun hadd0 n
  simp only [addTP, zeroTP] at this
  cases h1 : f n <;> cases h2 : g n <;> simp_all

private lemma isFinSuppTP_add {f g : ℕ → Bool} (hf : IsFinSuppTP f) (hg : IsFinSuppTP g) :
    IsFinSuppTP (addTP f g) := by
  obtain ⟨B₁, hB₁⟩ := hf
  obtain ⟨B₂, hB₂⟩ := hg
  exact ⟨max B₁ B₂, fun n hn => by
    simp [addTP, hB₁ n (le_trans (Nat.le_max_left _ _) hn),
      hB₂ n (le_trans (Nat.le_max_right _ _) hn)]⟩

private lemma isFinSuppTP_basis (k : ℕ) : IsFinSuppTP (basisTP k) :=
  ⟨k + 1, fun n hn => by simp [basisTP]; omega⟩

private lemma phi_surj_basis :
    ∀ i j : ℕ, ∃ f : ℕ → Bool, IsFinSuppTP f ∧ phi f = basisH i j := by
  -- Strong induction on i (for all j simultaneously)
  have haux : ∀ I : ℕ, ∀ i j : ℕ, i ≤ I → ∃ f : ℕ → Bool, IsFinSuppTP f ∧ phi f = basisH i j := by
    intro I
    induction I with
    | zero =>
      intro i j hi
      have hi0 : i = 0 := by omega
      subst hi0
      refine ⟨basisTP (encodeIJ 0 j), isFinSuppTP_basis _, ?_⟩
      rw [phi_basisTP]
      funext m k
      have hI := decodeI_encodeIJ 0 j
      have hJ := decodeJ_encodeIJ 0 j
      by_cases hmk : m = 0 ∧ k = j
      · rcases hmk with ⟨rfl, rfl⟩
        simpa [basisH, hI, hJ] using (phiBasis_unitriangular (encodeIJ 0 k)).2.2
      · simp only [basisH, hmk, decide_false]
        by_cases hm0 : m = 0
        · subst hm0
          have hne : 0 + 2 * k ≠ degTP (encodeIJ 0 j) := by
            unfold degTP; rw [hI, hJ]; omega
          exact (phiBasis_unitriangular (encodeIJ 0 j)).1 0 k hne
        · have hgt : decodeI (encodeIJ 0 j) < m := by rw [hI]; omega
          exact (phiBasis_unitriangular (encodeIJ 0 j)).2.1 m k hgt
    | succ I ih =>
      intro i j hi
      let n := encodeIJ i j
      have hI := decodeI_encodeIJ i j
      have hJ := decodeJ_encodeIJ i j
      -- Residual r = addH (phiBasis n) (basisH i j) is supported only on i' < i with i' + 2*j' = i + 2*j
      let r := addH (phiBasis n) (basisH i j)
      have hr_supp : ∀ m k, r m k = true → m < i ∧ m + 2 * k = i + 2 * j := by
        intro m k hr
        by_cases hmk : m = i ∧ k = j
        · rcases hmk with ⟨rfl, rfl⟩
          have h1 : phiBasis n m k = true := by
            have hu := (phiBasis_unitriangular n).2.2
            rwa [hI, hJ] at hu
          simp [r, addH, basisH, h1] at hr
        · have hb : basisH i j m k = false := by simp [basisH, hmk]
          have hp : phiBasis n m k = true := by
            simp only [r, addH, hb, xor_false'] at hr; exact hr
          have hdeg : m + 2 * k = i + 2 * j := by
            by_contra hne
            have hne' : m + 2 * k ≠ degTP n := by unfold degTP; rw [hI, hJ]; exact hne
            rw [(phiBasis_unitriangular n).1 m k hne'] at hp
            exact Bool.noConfusion hp
          have hlt : m < i := by
            by_contra hge
            by_cases hgt : i < m
            · have hgt' : decodeI n < m := by rw [hI]; exact hgt
              rw [(phiBasis_unitriangular n).2.1 m k hgt'] at hp
              exact Bool.noConfusion hp
            · have hmEq : m = i := by omega
              have hkEq : k = j := by omega
              exact hmk ⟨hmEq, hkEq⟩
          exact ⟨hlt, hdeg⟩
      -- Build a preimage of r by folding over m < i (for each m < i, k is uniquely (i + 2*j - m) / 2!)
      have hfold : ∀ M : ℕ, M ≤ i →
          ∃ g : ℕ → Bool, IsFinSuppTP g ∧
            ∀ m k, phi g m k = (decide (m < M) && r m k) := by
        intro M
        induction M with
        | zero =>
          intro _
          exact ⟨zeroTP, ⟨0, fun _ _ => rfl⟩, fun m k => by rw [phi_zeroTP]; rfl⟩
        | succ M ihM =>
          intro hMi
          rcases ihM (by omega) with ⟨g, hgfin, hg⟩
          by_cases hev : (i + 2 * j - M) % 2 = 0 ∧ M ≤ i + 2 * j
          · let kM := (i + 2 * j - M) / 2
            by_cases hrM : r M kM = true
            · rcases ih M kM (by omega) with ⟨gM, hgMfin, hgM⟩
              refine ⟨addTP g gM, isFinSuppTP_add hgfin hgMfin, fun m k => ?_⟩
              rw [phi_addTP]
              simp only [addH, hg m k, hgM]
              by_cases hmM : m = M
              · subst hmM
                have hlt1 : ¬ (m < m) := Nat.lt_irrefl m
                have hlt2 : m < m + 1 := Nat.lt_succ_self m
                simp only [hlt1, hlt2, decide_false, decide_true, Bool.false_and, Bool.true_and, false_xor']
                by_cases hkM : k = kM
                · subst hkM; simp [basisH, hrM]
                · have hr0 : r m k = false := by
                    by_contra hne
                    have hrt : r m k = true := by cases h : r m k <;> simp_all
                    have ⟨_, hdeg⟩ := hr_supp m k hrt
                    omega
                  simp [basisH, hkM, hr0]
              · have hlt_iff : (m < M) ↔ (m < M + 1) := by omega
                simp [basisH, hmM, hlt_iff]
            · refine ⟨g, hgfin, fun m k => ?_⟩
              rw [hg m k]
              by_cases hmM : m = M
              · subst hmM
                have hr0 : r m k = false := by
                  by_contra hne
                  have hrt : r m k = true := by cases h : r m k <;> simp_all
                  have ⟨_, hdeg⟩ := hr_supp m k hrt
                  have hkEq : k = kM := by omega
                  subst hkEq; exact hrM hrt
                simp [hr0]
              · have hlt_iff : (m < M) ↔ (m < M + 1) := by omega
                simp [hlt_iff]
          · refine ⟨g, hgfin, fun m k => ?_⟩
            rw [hg m k]
            by_cases hmM : m = M
            · subst hmM
              have hr0 : r m k = false := by
                by_contra hne
                have hrt : r m k = true := by cases h : r m k <;> simp_all
                have ⟨_, hdeg⟩ := hr_supp m k hrt
                omega
              simp [hr0]
            · have hlt_iff : (m < M) ↔ (m < M + 1) := by omega
              simp [hlt_iff]
      rcases hfold i (Nat.le_refl i) with ⟨g, hgfin, hg⟩
      refine ⟨addTP (basisTP n) g, isFinSuppTP_add (isFinSuppTP_basis n) hgfin, ?_⟩
      funext m k
      rw [phi_addTP]
      simp only [addH, phi_basisTP, hg m k]
      by_cases hlt : m < i
      · simp only [hlt, decide_true, Bool.true_and, r, addH]
        cases phiBasis n m k <;> cases basisH i j m k <;> rfl
      · have hr0 : r m k = false := by
          by_contra hne
          have hrt : r m k = true := by cases h : r m k <;> simp_all
          exact hlt (hr_supp m k hrt).1
        simp only [hlt, decide_false, Bool.false_and, xor_false']
        simp only [r, addH] at hr0
        cases h1 : phiBasis n m k <;> cases h2 : basisH i j m k <;> simp_all
  intro i j; exact haux i i j (Nat.le_refl i)

private lemma phi_surjective (h : ℕ → ℕ → Bool) (hh : IsFinSuppH h) :
    ∃ f : ℕ → Bool, IsFinSuppTP f ∧ phi f = h := by
  obtain ⟨B, hB⟩ := hh
  -- Fold over all (i, j) with i < B and j < B
  have hfold_j : ∀ i J : ℕ,
      ∃ f : ℕ → Bool, IsFinSuppTP f ∧
        ∀ m k, phi f m k = (decide (m = i ∧ k < J) && h m k) := by
    intro i J
    induction J with
    | zero =>
      exact ⟨zeroTP, ⟨0, fun _ _ => rfl⟩, fun m k => by rw [phi_zeroTP]; simp [zeroH]⟩
    | succ J ih =>
      rcases ih with ⟨f, hffin, hf⟩
      by_cases hij : h i J = true
      · rcases phi_surj_basis i J with ⟨fIJ, hfIJfin, hfIJ⟩
        refine ⟨addTP f fIJ, isFinSuppTP_add hffin hfIJfin, fun m k => ?_⟩
        rw [phi_addTP]
        simp only [addH, hf m k, hfIJ]
        by_cases hmk : m = i ∧ k = J
        · rcases hmk with ⟨rfl, rfl⟩
          simp [basisH, hij]
        · have hiff : (m = i ∧ k < J) ↔ (m = i ∧ k < J + 1) := by omega
          simp [basisH, hmk, hiff]
      · refine ⟨f, hffin, fun m k => ?_⟩
        rw [hf m k]
        by_cases hmk : m = i ∧ k = J
        · rcases hmk with ⟨rfl, rfl⟩
          have h0 : h m k = false := by cases hv : h m k <;> simp_all
          simp [h0]
        · have hiff : (m = i ∧ k < J) ↔ (m = i ∧ k < J + 1) := by omega
          simp [hiff]
  have hfold_i : ∀ I : ℕ,
      ∃ f : ℕ → Bool, IsFinSuppTP f ∧
        ∀ m k, phi f m k = (decide (m < I ∧ k < B) && h m k) := by
    intro I
    induction I with
    | zero =>
      exact ⟨zeroTP, ⟨0, fun _ _ => rfl⟩, fun m k => by rw [phi_zeroTP]; simp [zeroH]⟩
    | succ I ih =>
      rcases ih with ⟨f, hffin, hf⟩
      rcases hfold_j I B with ⟨g, hgfin, hg⟩
      refine ⟨addTP f g, isFinSuppTP_add hffin hgfin, fun m k => ?_⟩
      rw [phi_addTP]
      simp only [addH, hf m k, hg m k]
      by_cases hmI : m = I
      · subst hmI
        have hlt2 : m < m + 1 := Nat.lt_succ_self m
        simp [hlt2]
      · have hiff : (m < I ∧ k < B) ↔ (m < I + 1 ∧ k < B) := by omega
        simp [hmI, hiff]
  rcases hfold_i B with ⟨f, hffin, hf⟩
  refine ⟨f, hffin, ?_⟩
  funext m k
  rw [hf m k]
  by_cases hlt : m < B ∧ k < B
  · simp [hlt]
  · have h0 : h m k = false := hB m k (by omega)
    simp [h0]

/-! ### Section 8: Strict non-isomorphism between twisted and untwisted rings -/

private lemma isFinSuppH_basis (i j : ℕ) : IsFinSuppH (basisH i j) :=
  ⟨i + 2 * j + 1, fun m k hmk => by simp [basisH]; omega⟩

private lemma isFinSuppH_zero : IsFinSuppH zeroH :=
  ⟨0, fun _ _ _ => rfl⟩

private lemma non_isomorphic_rings :
    ¬ ∃ ψ : (ℕ → ℕ → Bool) → (ℕ → ℕ → Bool),
      (∀ f, IsFinSuppH f → IsFinSuppH (ψ f)) ∧
      ψ zeroH = zeroH ∧
      (∀ f g, IsFinSuppH f → IsFinSuppH g → ψ (mulTw f g) = mulUntw (ψ f) (ψ g)) ∧
      (∀ f g, IsFinSuppH f → IsFinSuppH g → ψ f = ψ g → f = g) := by
  rintro ⟨ψ, hfin, hzero, hmul, hinj⟩
  let a := basisH 1 0
  let b := basisH 0 1
  have ha_fin : IsFinSuppH a := isFinSuppH_basis 1 0
  have hb_fin : IsFinSuppH b := isFinSuppH_basis 0 1
  have hsq : mulTw a a = b := by
    simpa [a, b] using (generator_relations 0).1
  have hsq2 : mulTw b b = zeroH := by
    simpa [b] using (generator_relations 0).2.1
  let u := ψ a
  have hψb : ψ b = mulUntw u u := by
    rw [← hsq, hmul a a ha_fin ha_fin]
  have hψ0 : mulUntw (mulUntw u u) (mulUntw u u) = zeroH := by
    rw [← hψb, ← hmul b b hb_fin hb_fin, hsq2, hzero]
  have hu2 : mulUntw u u = zeroH := by
    rw [mulUntw_sq_eq_const u] at hψ0 ⊢
    cases hu : u 0 0
    · simp
    · simp only [hu, ↓reduceIte] at hψ0
      have h1 : mulUntw unitH unitH 0 0 = true := by simp [mulUntw, mulUntwAux, unitH]
      rw [hψ0] at h1
      exact Bool.noConfusion h1
  have hψb0 : ψ b = ψ zeroH := by rw [hψb, hu2, hzero]
  have hb0 : b = zeroH := hinj b zeroH hb_fin isFinSuppH_zero hψb0
  have hcontra : b 0 1 = false := by rw [hb0]; rfl
  simp [b, basisH] at hcontra

end Mo137144Proof

theorem OMA.solution : type_of% @OMA.S_mo_137144.main :=
  ⟨Mo137144Proof.mulTw_comm,
   Mo137144Proof.mulTw_assoc,
   Mo137144Proof.mulTw_unit_left,
   Mo137144Proof.mulTw_add_left,
   Mo137144Proof.mulTw_eq_formula,
   Mo137144Proof.generator_relations,
   ⟨Mo137144Proof.phi_zeroTP,
    Mo137144Proof.phi_unitTP,
    Mo137144Proof.phi_basisTP,
    Mo137144Proof.phi_addTP,
    Mo137144Proof.phi_mulTP,
    Mo137144Proof.phi_finSupp,
    Mo137144Proof.phi_injective,
    Mo137144Proof.phi_surjective⟩,
   Mo137144Proof.non_isomorphic_rings⟩
