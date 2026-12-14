import OMAStatements.S_mo_364828

open OMA.S_mo_364828

-- ============================================================
-- Section 1: finSum algebra
-- ============================================================

private theorem finSum_congr {n : Nat} {f g : Nat -> Int}
    (h : forall i, i <= n -> f i = g i) : finSum n f = finSum n g := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i hi => h i (Nat.le_succ_of_le hi)), h (k + 1) (Nat.le_refl _)]

private theorem finSum_zero_fn {n : Nat} {f : Nat -> Int}
    (h : forall i, i <= n -> f i = 0) : finSum n f = 0 := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i hi => h i (Nat.le_succ_of_le hi)), h (k + 1) (Nat.le_refl _), Int.add_zero]

private theorem finSum_add (n : Nat) (f g : Nat -> Int) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum, ih]
    omega

private theorem finSum_sub (n : Nat) (f g : Nat -> Int) :
    finSum n (fun i => f i - g i) = finSum n f - finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum, ih]
    omega

private theorem finSum_single (n k : Nat) (v : Int) :
    finSum n (fun i => if i = k then v else 0) = if k <= n then v else 0 := by
  induction n with
  | zero =>
    simp only [finSum]
    by_cases hk : k = 0
    · subst hk; rfl
    · have h1 : ¬ (0 = k) := fun h => hk h.symm
      have h2 : ¬ (k <= 0) := by omega
      simp [h1, h2]
  | succ m ih =>
    simp only [finSum, ih]
    by_cases hkm : k <= m
    · have h1 : ¬ (m + 1 = k) := by omega
      have h2 : k <= m + 1 := Nat.le_succ_of_le hkm
      simp [hkm, h1, h2]
    · by_cases hk1 : k = m + 1
      · subst hk1
        have h1 : ¬ (m + 1 <= m) := by omega
        simp [h1]
      · have h1 : ¬ (m + 1 = k) := fun h => hk1 h.symm
        have h2 : ¬ (k <= m + 1) := by omega
        simp [hkm, h1, h2]

private theorem finSum_succ_start (n : Nat) (f : Nat -> Int) :
    finSum (n + 1) f = f 0 + finSum n (fun i => f (i + 1)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [finSum, ih, finSum]
    exact Int.add_assoc _ _ _

private theorem finSum_rev (n : Nat) (f : Nat -> Int) :
    finSum n (fun i => f (n - i)) = finSum n f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [finSum_succ_start]
    have h1 : finSum k (fun i => f (k + 1 - (i + 1))) = finSum k (fun i => f (k - i)) := by
      apply finSum_congr
      intro i _
      have : k + 1 - (i + 1) = k - i := by omega
      rw [this]
    rw [h1, ih]
    simp only [finSum, Nat.sub_zero]
    omega

private theorem finSum_shift_left (n k : Nat) (f : Nat -> Int) :
    finSum n (fun i => if i >= k then f (i - k) else 0) =
    if n >= k then finSum (n - k) f else 0 := by
  induction n with
  | zero =>
    simp only [finSum]
    by_cases hk : 0 >= k
    · have hk0 : k = 0 := by omega
      subst hk0; rfl
    · simp [hk]
  | succ m ih =>
    simp only [finSum, ih]
    by_cases hmk : m >= k
    · have h1 : m + 1 >= k := by omega
      have h2 : m + 1 - k = (m - k) + 1 := by omega
      simp only [hmk, h1, h2, ↓reduceIte, finSum]
    · by_cases h1 : m + 1 >= k
      · have hmk' : m + 1 = k := by omega
        subst hmk'
        have h0 : m + 1 - (m + 1) = 0 := by omega
        simp only [hmk, ↓reduceIte, h0, finSum, Int.zero_add]
      · simp [hmk, h1]

-- ============================================================
-- Section 2: PS4 helpers (shifts, monomials, commutativity, tElem4)
-- ============================================================

private def shift4 (a0 b0 c0 d0 : Nat) (f : PS4) : PS4 := fun a b c d =>
  if a >= a0 /\ b >= b0 /\ c >= c0 /\ d >= d0 then
    f (a - a0) (b - b0) (c - c0) (d - d0)
  else 0

private def mono4 (a0 b0 c0 d0 : Nat) : PS4 := fun a b c d =>
  if a = a0 /\ b = b0 /\ c = c0 /\ d = d0 then 1 else 0

private def sub4 (f g : PS4) : PS4 := fun a b c d => f a b c d - g a b c d

private theorem mul4_comm (f g : PS4) : mul4 f g = mul4 g f := by
  funext a b c d
  unfold mul4
  rw [← finSum_rev a]
  apply finSum_congr; intro a1 ha1
  rw [← finSum_rev b]
  apply finSum_congr; intro b1 hb1
  rw [← finSum_rev c]
  apply finSum_congr; intro c1 hc1
  rw [← finSum_rev d]
  apply finSum_congr; intro d1 hd1
  have ha : a - (a - a1) = a1 := by omega
  have hb : b - (b - b1) = b1 := by omega
  have hc : c - (c - c1) = c1 := by omega
  have hd : d - (d - d1) = d1 := by omega
  rw [ha, hb, hc, hd, Int.mul_comm]

private theorem mul4_sub_left (f g h : PS4) : mul4 (sub4 f g) h = sub4 (mul4 f h) (mul4 g h) := by
  funext a b c d
  unfold mul4 sub4
  have step : forall a1 b1 c1 d1,
      (f a1 b1 c1 d1 - g a1 b1 c1 d1) * h (a - a1) (b - b1) (c - c1) (d - d1) =
      f a1 b1 c1 d1 * h (a - a1) (b - b1) (c - c1) (d - d1) -
      g a1 b1 c1 d1 * h (a - a1) (b - b1) (c - c1) (d - d1) :=
    fun _ _ _ _ => Int.sub_mul _ _ _
  simp only [step, finSum_sub]

private theorem mul4_mono_left (a0 b0 c0 d0 : Nat) (f : PS4) :
    mul4 (mono4 a0 b0 c0 d0) f = shift4 a0 b0 c0 d0 f := by
  funext a b c d
  unfold mul4 mono4 shift4
  have hd : forall a1 b1 c1,
      finSum d (fun d1 => (if a1 = a0 /\ b1 = b0 /\ c1 = c0 /\ d1 = d0 then (1 : Int) else 0) *
                          f (a - a1) (b - b1) (c - c1) (d - d1)) =
      if a1 = a0 /\ b1 = b0 /\ c1 = c0 /\ d >= d0 then f (a - a1) (b - b1) (c - c1) (d - d0) else 0 := by
    intro a1 b1 c1
    by_cases h : a1 = a0 /\ b1 = b0 /\ c1 = c0
    · have eq1 : finSum d (fun d1 => (if a1 = a0 /\ b1 = b0 /\ c1 = c0 /\ d1 = d0 then (1 : Int) else 0) *
                                     f (a - a1) (b - b1) (c - c1) (d - d1)) =
                 finSum d (fun d1 => if d1 = d0 then f (a - a1) (b - b1) (c - c1) (d - d0) else 0) := by
        apply finSum_congr; intro d1 _
        by_cases hd1 : d1 = d0
        · subst hd1; simp [h]
        · simp [h, hd1]
      rw [eq1, finSum_single]
      by_cases hdd : d >= d0
      · simp [h, hdd]
      · simp [h, hdd]
    · have h0 : forall d1, ¬ (a1 = a0 /\ b1 = b0 /\ c1 = c0 /\ d1 = d0) := by
        intro d1 ⟨h1, h2, h3, _⟩; exact h ⟨h1, h2, h3⟩
      have h0' : ¬ (a1 = a0 /\ b1 = b0 /\ c1 = c0 /\ d >= d0) := by
        rintro ⟨h1, h2, h3, _⟩; exact h ⟨h1, h2, h3⟩
      simp only [h0, h0', ↓reduceIte, Int.zero_mul]
      exact finSum_zero_fn (fun _ _ => rfl)
  simp only [hd]
  have hc : forall a1 b1,
      finSum c (fun c1 => if a1 = a0 /\ b1 = b0 /\ c1 = c0 /\ d >= d0
                          then f (a - a1) (b - b1) (c - c1) (d - d0) else 0) =
      if a1 = a0 /\ b1 = b0 /\ c >= c0 /\ d >= d0 then f (a - a1) (b - b1) (c - c0) (d - d0) else 0 := by
    intro a1 b1
    by_cases h : a1 = a0 /\ b1 = b0 /\ d >= d0
    · have eq1 : finSum c (fun c1 => if a1 = a0 /\ b1 = b0 /\ c1 = c0 /\ d >= d0
                                     then f (a - a1) (b - b1) (c - c1) (d - d0) else 0) =
                 finSum c (fun c1 => if c1 = c0 then f (a - a1) (b - b1) (c - c0) (d - d0) else 0) := by
        apply finSum_congr; intro c1 _
        by_cases hc1 : c1 = c0
        · subst hc1; simp [h]
        · simp [h, hc1]
      rw [eq1, finSum_single]
      by_cases hcc : c >= c0
      · simp [h, hcc]
      · simp [h, hcc]
    · have h0 : forall c1, ¬ (a1 = a0 /\ b1 = b0 /\ c1 = c0 /\ d >= d0) := by
        intro c1 ⟨h1, h2, _, h4⟩; exact h ⟨h1, h2, h4⟩
      have h0' : ¬ (a1 = a0 /\ b1 = b0 /\ c >= c0 /\ d >= d0) := by
        rintro ⟨h1, h2, _, h4⟩; exact h ⟨h1, h2, h4⟩
      simp only [h0, h0', ↓reduceIte]
      exact finSum_zero_fn (fun _ _ => rfl)
  simp only [hc]
  have hb : forall a1,
      finSum b (fun b1 => if a1 = a0 /\ b1 = b0 /\ c >= c0 /\ d >= d0
                          then f (a - a1) (b - b1) (c - c0) (d - d0) else 0) =
      if a1 = a0 /\ b >= b0 /\ c >= c0 /\ d >= d0 then f (a - a1) (b - b0) (c - c0) (d - d0) else 0 := by
    intro a1
    by_cases h : a1 = a0 /\ c >= c0 /\ d >= d0
    · have eq1 : finSum b (fun b1 => if a1 = a0 /\ b1 = b0 /\ c >= c0 /\ d >= d0
                                     then f (a - a1) (b - b1) (c - c0) (d - d0) else 0) =
                 finSum b (fun b1 => if b1 = b0 then f (a - a1) (b - b0) (c - c0) (d - d0) else 0) := by
        apply finSum_congr; intro b1 _
        by_cases hb1 : b1 = b0
        · subst hb1; simp [h]
        · simp [h, hb1]
      rw [eq1, finSum_single]
      by_cases hbb : b >= b0
      · simp [h, hbb]
      · simp [h, hbb]
    · have h0 : forall b1, ¬ (a1 = a0 /\ b1 = b0 /\ c >= c0 /\ d >= d0) := by
        intro b1 ⟨h1, _, h3, h4⟩; exact h ⟨h1, h3, h4⟩
      have h0' : ¬ (a1 = a0 /\ b >= b0 /\ c >= c0 /\ d >= d0) := by
        rintro ⟨h1, _, h3, h4⟩; exact h ⟨h1, h3, h4⟩
      simp only [h0, h0', ↓reduceIte]
      exact finSum_zero_fn (fun _ _ => rfl)
  simp only [hb]
  by_cases h : b >= b0 /\ c >= c0 /\ d >= d0
  · have eq1 : finSum a (fun a1 => if a1 = a0 /\ b >= b0 /\ c >= c0 /\ d >= d0
                                   then f (a - a1) (b - b0) (c - c0) (d - d0) else 0) =
               finSum a (fun a1 => if a1 = a0 then f (a - a0) (b - b0) (c - c0) (d - d0) else 0) := by
      apply finSum_congr; intro a1 _
      by_cases ha1 : a1 = a0
      · subst ha1; simp [h]
      · simp [h, ha1]
    rw [eq1, finSum_single]
    by_cases haa : a >= a0
    · simp [h, haa]
    · simp [h, haa]
  · have h0 : forall a1, ¬ (a1 = a0 /\ b >= b0 /\ c >= c0 /\ d >= d0) := by
      intro a1 ⟨_, h2, h3, h4⟩; exact h ⟨h2, h3, h4⟩
    have h0' : ¬ (a >= a0 /\ b >= b0 /\ c >= c0 /\ d >= d0) := by
      rintro ⟨_, h2, h3, h4⟩; exact h ⟨h2, h3, h4⟩
    simp only [h0, h0', ↓reduceIte]
    exact finSum_zero_fn (fun _ _ => rfl)

private theorem mul4_one_left (f : PS4) : mul4 one4 f = f := by
  have h1 : one4 = mono4 0 0 0 0 := rfl
  rw [h1, mul4_mono_left]
  funext a b c d
  simp [shift4]

private theorem mul4_shift_left (a0 b0 c0 d0 : Nat) (f g : PS4) :
    mul4 (shift4 a0 b0 c0 d0 f) g = shift4 a0 b0 c0 d0 (mul4 f g) := by
  funext a b c d
  unfold mul4 shift4
  have hd : forall a1 b1 c1,
      finSum d (fun d1 =>
        (if a1 >= a0 /\ b1 >= b0 /\ c1 >= c0 /\ d1 >= d0 then f (a1 - a0) (b1 - b0) (c1 - c0) (d1 - d0) else 0) *
        g (a - a1) (b - b1) (c - c1) (d - d1)) =
      if a1 >= a0 /\ b1 >= b0 /\ c1 >= c0 /\ d >= d0 then
        finSum (d - d0) (fun d1 => f (a1 - a0) (b1 - b0) (c1 - c0) d1 * g (a - a1) (b - b1) (c - c1) ((d - d0) - d1))
      else 0 := by
    intro a1 b1 c1
    by_cases h : a1 >= a0 /\ b1 >= b0 /\ c1 >= c0
    · have eq1 : finSum d (fun d1 =>
          (if a1 >= a0 /\ b1 >= b0 /\ c1 >= c0 /\ d1 >= d0 then f (a1 - a0) (b1 - b0) (c1 - c0) (d1 - d0) else 0) *
          g (a - a1) (b - b1) (c - c1) (d - d1)) =
        finSum d (fun d1 =>
          if d1 >= d0 then f (a1 - a0) (b1 - b0) (c1 - c0) (d1 - d0) * g (a - a1) (b - b1) (c - c1) ((d - d0) - (d1 - d0))
          else 0) := by
        apply finSum_congr; intro d1 _
        by_cases hd1 : d1 >= d0
        · have : d - d1 = (d - d0) - (d1 - d0) := by omega
          simp [h, hd1, this]
        · simp [h, hd1]
      rw [eq1, finSum_shift_left d d0 (fun d1 => f (a1 - a0) (b1 - b0) (c1 - c0) d1 * g (a - a1) (b - b1) (c - c1) ((d - d0) - d1))]
      by_cases hdd : d >= d0
      · simp [h, hdd]
      · simp [h, hdd]
    · have h0 : forall d1, ¬ (a1 >= a0 /\ b1 >= b0 /\ c1 >= c0 /\ d1 >= d0) := by
        intro d1 ⟨h1, h2, h3, _⟩; exact h ⟨h1, h2, h3⟩
      simp only [h0, ↓reduceIte, Int.zero_mul]
      exact finSum_zero_fn (fun _ _ => rfl)
  simp only [hd]
  have hc : forall a1 b1,
      finSum c (fun c1 =>
        if a1 >= a0 /\ b1 >= b0 /\ c1 >= c0 /\ d >= d0 then
          finSum (d - d0) (fun d1 => f (a1 - a0) (b1 - b0) (c1 - c0) d1 * g (a - a1) (b - b1) (c - c1) ((d - d0) - d1))
        else 0) =
      if a1 >= a0 /\ b1 >= b0 /\ c >= c0 /\ d >= d0 then
        finSum (c - c0) (fun c1 =>
          finSum (d - d0) (fun d1 => f (a1 - a0) (b1 - b0) c1 d1 * g (a - a1) (b - b1) ((c - c0) - c1) ((d - d0) - d1)))
      else 0 := by
    intro a1 b1
    by_cases h : a1 >= a0 /\ b1 >= b0 /\ d >= d0
    · have eq1 : finSum c (fun c1 =>
          if a1 >= a0 /\ b1 >= b0 /\ c1 >= c0 /\ d >= d0 then
            finSum (d - d0) (fun d1 => f (a1 - a0) (b1 - b0) (c1 - c0) d1 * g (a - a1) (b - b1) (c - c1) ((d - d0) - d1))
          else 0) =
        finSum c (fun c1 =>
          if c1 >= c0 then
            finSum (d - d0) (fun d1 => f (a1 - a0) (b1 - b0) (c1 - c0) d1 * g (a - a1) (b - b1) ((c - c0) - (c1 - c0)) ((d - d0) - d1))
          else 0) := by
        apply finSum_congr; intro c1 _
        by_cases hc1 : c1 >= c0
        · have : c - c1 = (c - c0) - (c1 - c0) := by omega
          simp [h, hc1, this]
        · simp [h, hc1]
      rw [eq1, finSum_shift_left c c0 (fun c1 => finSum (d - d0) (fun d1 => f (a1 - a0) (b1 - b0) c1 d1 * g (a - a1) (b - b1) ((c - c0) - c1) ((d - d0) - d1)))]
      by_cases hcc : c >= c0
      · simp [h, hcc]
      · simp [h, hcc]
    · have h0 : forall c1, ¬ (a1 >= a0 /\ b1 >= b0 /\ c1 >= c0 /\ d >= d0) := by
        intro c1 ⟨h1, h2, _, h4⟩; exact h ⟨h1, h2, h4⟩
      simp only [h0, ↓reduceIte]
      exact finSum_zero_fn (fun _ _ => rfl)
  simp only [hc]
  have hb : forall a1,
      finSum b (fun b1 =>
        if a1 >= a0 /\ b1 >= b0 /\ c >= c0 /\ d >= d0 then
          finSum (c - c0) (fun c1 =>
            finSum (d - d0) (fun d1 => f (a1 - a0) (b1 - b0) c1 d1 * g (a - a1) (b - b1) ((c - c0) - c1) ((d - d0) - d1)))
        else 0) =
      if a1 >= a0 /\ b >= b0 /\ c >= c0 /\ d >= d0 then
        finSum (b - b0) (fun b1 =>
          finSum (c - c0) (fun c1 =>
            finSum (d - d0) (fun d1 => f (a1 - a0) b1 c1 d1 * g (a - a1) ((b - b0) - b1) ((c - c0) - c1) ((d - d0) - d1))))
      else 0 := by
    intro a1
    by_cases h : a1 >= a0 /\ c >= c0 /\ d >= d0
    · have eq1 : finSum b (fun b1 =>
          if a1 >= a0 /\ b1 >= b0 /\ c >= c0 /\ d >= d0 then
            finSum (c - c0) (fun c1 =>
              finSum (d - d0) (fun d1 => f (a1 - a0) (b1 - b0) c1 d1 * g (a - a1) (b - b1) ((c - c0) - c1) ((d - d0) - d1)))
          else 0) =
        finSum b (fun b1 =>
          if b1 >= b0 then
            finSum (c - c0) (fun c1 =>
              finSum (d - d0) (fun d1 => f (a1 - a0) (b1 - b0) c1 d1 * g (a - a1) ((b - b0) - (b1 - b0)) ((c - c0) - c1) ((d - d0) - d1)))
          else 0) := by
        apply finSum_congr; intro b1 _
        by_cases hb1 : b1 >= b0
        · have : b - b1 = (b - b0) - (b1 - b0) := by omega
          simp [h, hb1, this]
        · simp [h, hb1]
      rw [eq1, finSum_shift_left b b0 (fun b1 => finSum (c - c0) (fun c1 => finSum (d - d0) (fun d1 => f (a1 - a0) b1 c1 d1 * g (a - a1) ((b - b0) - b1) ((c - c0) - c1) ((d - d0) - d1))))]
      by_cases hbb : b >= b0
      · simp [h, hbb]
      · simp [h, hbb]
    · have h0 : forall b1, ¬ (a1 >= a0 /\ b1 >= b0 /\ c >= c0 /\ d >= d0) := by
        intro b1 ⟨h1, _, h3, h4⟩; exact h ⟨h1, h3, h4⟩
      simp only [h0, ↓reduceIte]
      exact finSum_zero_fn (fun _ _ => rfl)
  simp only [hb]
  by_cases h : b >= b0 /\ c >= c0 /\ d >= d0
  · have eq1 : finSum a (fun a1 =>
        if a1 >= a0 /\ b >= b0 /\ c >= c0 /\ d >= d0 then
          finSum (b - b0) (fun b1 =>
            finSum (c - c0) (fun c1 =>
              finSum (d - d0) (fun d1 => f (a1 - a0) b1 c1 d1 * g (a - a1) ((b - b0) - b1) ((c - c0) - c1) ((d - d0) - d1))))
        else 0) =
      finSum a (fun a1 =>
        if a1 >= a0 then
          finSum (b - b0) (fun b1 =>
            finSum (c - c0) (fun c1 =>
              finSum (d - d0) (fun d1 => f (a1 - a0) b1 c1 d1 * g ((a - a0) - (a1 - a0)) ((b - b0) - b1) ((c - c0) - c1) ((d - d0) - d1))))
        else 0) := by
      apply finSum_congr; intro a1 _
      by_cases ha1 : a1 >= a0
      · have : a - a1 = (a - a0) - (a1 - a0) := by omega
        simp [h, ha1, this]
      · simp [h, ha1]
    rw [eq1, finSum_shift_left a a0 (fun a1 => finSum (b - b0) (fun b1 => finSum (c - c0) (fun c1 => finSum (d - d0) (fun d1 => f a1 b1 c1 d1 * g ((a - a0) - a1) ((b - b0) - b1) ((c - c0) - c1) ((d - d0) - d1)))))]
    by_cases haa : a >= a0
    · simp [h, haa]
    · simp [h, haa]
  · have h0 : forall a1, ¬ (a1 >= a0 /\ b >= b0 /\ c >= c0 /\ d >= d0) := by
      intro a1 ⟨_, h2, h3, h4⟩; exact h ⟨h2, h3, h4⟩
    simp only [h0, ↓reduceIte]
    exact finSum_zero_fn (fun _ _ => rfl)

private theorem shift4_inj (a0 b0 c0 d0 : Nat) {f g : PS4}
    (h : shift4 a0 b0 c0 d0 f = shift4 a0 b0 c0 d0 g) : f = g := by
  funext a b c d
  have h1 := congrFun (congrFun (congrFun (congrFun h (a + a0)) (b + b0)) (c + c0)) (d + d0)
  unfold shift4 at h1
  have ha : a + a0 >= a0 := by omega
  have hb : b + b0 >= b0 := by omega
  have hc : c + c0 >= c0 := by omega
  have hd : d + d0 >= d0 := by omega
  simp only [ha, hb, hc, hd, and_self, ↓reduceIte, Nat.add_sub_cancel] at h1
  exact h1

private theorem shift4_shift4 (a1 b1 c1 d1 a2 b2 c2 d2 : Nat) (f : PS4) :
    shift4 a1 b1 c1 d1 (shift4 a2 b2 c2 d2 f) = shift4 (a1 + a2) (b1 + b2) (c1 + c2) (d1 + d2) f := by
  funext a b c d
  unfold shift4
  by_cases h1 : a >= a1 + a2 /\ b >= b1 + b2 /\ c >= c1 + c2 /\ d >= d1 + d2
  · have ha : a >= a1 /\ a - a1 >= a2 := by omega
    have hb : b >= b1 /\ b - b1 >= b2 := by omega
    have hc : c >= c1 /\ c - c1 >= c2 := by omega
    have hd : d >= d1 /\ d - d1 >= d2 := by omega
    simp only [h1, ha.1, ha.2, hb.1, hb.2, hc.1, hc.2, hd.1, hd.2, and_self, ↓reduceIte, Nat.sub_sub]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : a >= a1 /\ b >= b1 /\ c >= c1 /\ d >= d1
    · have h3 : ¬ (a - a1 >= a2 /\ b - b1 >= b2 /\ c - c1 >= c2 /\ d - d1 >= d2) := by omega
      simp [h2, h3]
    · simp [h2]

private theorem mul4_tElem_eq (f : PS4) :
    mul4 tElem4 f = sub4 (shift4 1 0 0 1 f) (shift4 0 1 1 0 f) := by
  have ht : tElem4 = sub4 (mono4 1 0 0 1) (mono4 0 1 1 0) := rfl
  rw [ht, mul4_sub_left, mul4_mono_left, mul4_mono_left]

private theorem mul4_tElem_assoc (f g : PS4) :
    mul4 tElem4 (mul4 f g) = mul4 (mul4 tElem4 f) g := by
  rw [mul4_tElem_eq, mul4_tElem_eq, mul4_sub_left, mul4_shift_left, mul4_shift_left]

private theorem mul4_tPow_assoc (n : Nat) (f g : PS4) :
    mul4 (tPow4 n) (mul4 f g) = mul4 (mul4 (tPow4 n) f) g := by
  induction n with
  | zero => simp [tPow4, mul4_one_left]
  | succ k ih =>
    simp only [tPow4]
    rw [← mul4_tElem_assoc, ih, mul4_tElem_assoc, mul4_tElem_assoc]

private theorem mul4_tPow_add (m n : Nat) (f : PS4) :
    mul4 (tPow4 (m + n)) f = mul4 (tPow4 m) (mul4 (tPow4 n) f) := by
  induction m with
  | zero =>
    simp only [Nat.zero_add, tPow4, mul4_one_left]
  | succ k ih =>
    have h1 : k + 1 + n = (k + n) + 1 := by omega
    rw [h1]
    simp only [tPow4]
    rw [← mul4_tElem_assoc, ih, ← mul4_tElem_assoc]

private theorem tElem_cancel {f g : PS4} (h : mul4 tElem4 f = mul4 tElem4 g) : f = g := by
  -- Prove f a b c d = g a b c d by strong induction on c
  have hsub : forall a b c d, f a b c d = g a b c d := by
    intro a b c
    induction c generalizing a b with
    | zero =>
      intro d
      have h1 := congrFun (congrFun (congrFun (congrFun h (a + 1)) b) 0) (d + 1)
      rw [mul4_tElem_eq, mul4_tElem_eq] at h1
      unfold sub4 shift4 at h1
      simp only [Nat.add_sub_cancel, Nat.le_add_left, Nat.zero_le, and_self, ↓reduceIte] at h1
      have h0 : ¬ (1 <= 0) := by omega
      simp only [h0, and_false, false_and, ↓reduceIte, Int.sub_zero] at h1
      exact h1
    | succ c ih =>
      intro d
      have h1 := congrFun (congrFun (congrFun (congrFun h (a + 1)) b) (c + 1)) (d + 1)
      rw [mul4_tElem_eq, mul4_tElem_eq] at h1
      unfold sub4 shift4 at h1
      have ha1 : a + 1 >= 1 := by omega
      have hd1 : d + 1 >= 1 := by omega
      have hc1 : c + 1 >= 1 := by omega
      simp only [ha1, hd1, hc1, Nat.zero_le, and_self, true_and, and_true,
                 ↓reduceIte, Nat.add_sub_cancel, Nat.sub_zero] at h1
      by_cases hb : 1 <= b
      · simp only [hb, ↓reduceIte] at h1
        rw [ih (a + 1) (b - 1) (d + 1)] at h1
        omega
      · simp only [hb, ↓reduceIte, Int.sub_zero] at h1
        exact h1
  funext a b c d
  exact hsub a b c d

private theorem tPow_cancel (n : Nat) {f g : PS4} (h : mul4 (tPow4 n) f = mul4 (tPow4 n) g) : f = g := by
  induction n with
  | zero => simp [tPow4, mul4_one_left] at h; exact h
  | succ k ih =>
    simp only [tPow4] at h
    rw [← mul4_tElem_assoc, ← mul4_tElem_assoc] at h
    exact ih (tElem_cancel h)

-- ============================================================
-- Section 3: Segre & J4 closure properties + Part 1 (J reflexive over A)
-- ============================================================

private theorem isSegre_mul (f g : PS4) (hf : IsSegre f) (hg : IsSegre g) :
    IsSegre (mul4 f g) := by
  intro a b c d hne
  unfold mul4
  apply finSum_zero_fn; intro a1 ha1
  apply finSum_zero_fn; intro b1 hb1
  apply finSum_zero_fn; intro c1 hc1
  apply finSum_zero_fn; intro d1 hd1
  by_cases h1 : a1 + b1 = c1 + d1
  · have h2 : (a - a1) + (b - b1) ≠ (c - c1) + (d - d1) := by omega
    rw [hg _ _ _ _ h2, Int.mul_zero]
  · rw [hf _ _ _ _ h1, Int.zero_mul]

private theorem isSegre_mono (a0 b0 c0 d0 : Nat) (h : a0 + b0 = c0 + d0) :
    IsSegre (mono4 a0 b0 c0 d0) := by
  intro a b c d hne
  unfold mono4
  have : ¬ (a = a0 /\ b = b0 /\ c = c0 /\ d = d0) := by omega
  simp [this]

private theorem isSegre_tElem : IsSegre tElem4 := by
  intro a b c d hne
  unfold tElem4
  have h1 : ¬ (a = 1 /\ b = 0 /\ c = 0 /\ d = 1) := by omega
  have h2 : ¬ (a = 0 /\ b = 1 /\ c = 1 /\ d = 0) := by omega
  simp [h1, h2]

private theorem inJ4_mul_left (a f : PS4) (ha : IsSegre a) (hf : InJ4 f) :
    InJ4 (mul4 a f) := by
  refine ⟨isSegre_mul a f ha hf.1, ?_⟩
  intro a0 b0 c0 d0 hc0
  unfold mul4
  apply finSum_zero_fn; intro a1 _
  apply finSum_zero_fn; intro b1 _
  apply finSum_zero_fn; intro c1 _
  apply finSum_zero_fn; intro d1 _
  have : c0 - c1 < 2 := by omega
  rw [hf.2 _ _ _ _ this, Int.mul_zero]

private theorem inJ4_x2 : InJ4 (mono4 2 0 2 0) := by
  refine ⟨isSegre_mono 2 0 2 0 rfl, ?_⟩
  intro a b c d hc
  unfold mono4
  have : ¬ (a = 2 /\ b = 0 /\ c = 2 /\ d = 0) := by omega
  simp [this]

-- Concrete operators on J: divT0_mulT1 (multiplication by t1/t0) and its square
private def divT0_mulT1 (f : PS4) : PS4 := fun a b c d =>
  if d >= 1 then f a b (c + 1) (d - 1) else 0

private def divT0_mulT1_sq (f : PS4) : PS4 := fun a b c d =>
  if d >= 2 then f a b (c + 2) (d - 2) else 0

private theorem isSegre_divT0_mulT1 (f : PS4) (hf : IsSegre f) : IsSegre (divT0_mulT1 f) := by
  intro a b c d hne
  unfold divT0_mulT1
  by_cases hd : d >= 1
  · simp only [hd, ↓reduceIte]
    apply hf; omega
  · simp [hd]

private theorem isSegre_divT0_mulT1_sq (f : PS4) (hf : IsSegre f) : IsSegre (divT0_mulT1_sq f) := by
  intro a b c d hne
  unfold divT0_mulT1_sq
  by_cases hd : d >= 2
  · simp only [hd, ↓reduceIte]
    apply hf; omega
  · simp [hd]

private theorem mul4_x_divT0_mulT1_aux (f : PS4) (hf2 : forall a b c d, c < 2 -> f a b c d = 0) :
    mul4 (mono4 1 0 1 0) (divT0_mulT1 f) = mul4 (mono4 1 0 0 1) f := by
  rw [mul4_mono_left, mul4_mono_left]
  funext a b c d
  unfold shift4 divT0_mulT1
  simp only [Nat.sub_zero, Nat.zero_le, true_and, and_true]
  by_cases ha : a >= 1
  · simp only [ha, true_and]
    by_cases hc : c >= 1
    · simp only [hc, ↓reduceIte]
      by_cases hd : d >= 1
      · have h1 : c - 1 + 1 = c := by omega
        simp only [hd, ↓reduceIte, h1]
      · simp only [hd, ↓reduceIte]
    · simp only [hc, ↓reduceIte]
      by_cases hd : d >= 1
      · have hc0 : c = 0 := by omega
        subst hc0
        simp only [hd, ↓reduceIte]
        exact (hf2 (a - 1) b 0 (d - 1) (by omega)).symm
      · simp only [hd, ↓reduceIte]
  · simp only [ha, false_and, ↓reduceIte]

private theorem mul4_x_divT0_mulT1 (f : PS4) (hf : InJ4 f) :
    mul4 (mono4 1 0 1 0) (divT0_mulT1 f) = mul4 (mono4 1 0 0 1) f :=
  mul4_x_divT0_mulT1_aux f hf.2

private theorem mul4_x_divT0_mulT1_sq_aux (f : PS4) (hf2 : forall a b c d, c < 2 -> f a b c d = 0) :
    mul4 (mono4 1 0 1 0) (divT0_mulT1_sq f) = mul4 (mono4 1 0 0 1) (divT0_mulT1 f) := by
  rw [mul4_mono_left, mul4_mono_left]
  funext a b c d
  unfold shift4 divT0_mulT1_sq divT0_mulT1
  simp only [Nat.sub_zero, Nat.zero_le, true_and, and_true]
  by_cases ha : a >= 1
  · simp only [ha, true_and]
    by_cases hc : c >= 1
    · simp only [hc, ↓reduceIte]
      by_cases hd2 : d >= 2
      · have hd1 : d >= 1 := by omega
        have hdm1 : d - 1 >= 1 := by omega
        have h1c : c - 1 + 2 = c + 1 := by omega
        have h2d : d - 1 - 1 = d - 2 := by omega
        simp only [hd2, hd1, hdm1, ↓reduceIte, h1c, h2d]
      · simp only [hd2, ↓reduceIte]
        by_cases hd1 : d >= 1
        · have hnd : ¬ (d - 1 >= 1) := by omega
          simp only [hd1, hnd, ↓reduceIte]
        · simp only [hd1, ↓reduceIte]
    · simp only [hc, ↓reduceIte]
      by_cases hd1 : d >= 1
      · simp only [hd1, ↓reduceIte]
        by_cases hdm1 : d - 1 >= 1
        · have hc0 : c = 0 := by omega
          subst hc0
          simp only [hdm1, ↓reduceIte]
          exact (hf2 (a - 1) b 1 (d - 1 - 1) (by omega)).symm
        · simp only [hdm1, ↓reduceIte]
      · simp only [hd1, ↓reduceIte]
  · simp only [ha, false_and, ↓reduceIte]

private theorem mul4_x_divT0_mulT1_sq (f : PS4) (hf : InJ4 f) :
    mul4 (mono4 1 0 1 0) (divT0_mulT1_sq f) = mul4 (mono4 1 0 0 1) (divT0_mulT1 f) :=
  mul4_x_divT0_mulT1_sq_aux f hf.2

private theorem divT0_mulT1_smul (a f : PS4) (hf : InJ4 f) :
    divT0_mulT1 (mul4 a f) = mul4 a (divT0_mulT1 f) := by
  apply shift4_inj 1 0 1 0
  rw [← mul4_mono_left 1 0 1 0, ← mul4_mono_left 1 0 1 0]
  have h0 : forall p q r s, r < 2 -> mul4 a f p q r s = 0 := by
    intro p q r s hr
    unfold mul4
    apply finSum_zero_fn; intro i1 _
    apply finSum_zero_fn; intro j1 _
    apply finSum_zero_fn; intro k1 _
    apply finSum_zero_fn; intro l1 _
    rw [hf.2 _ _ _ _ (by omega), Int.mul_zero]
  have hL : mul4 (mono4 1 0 1 0) (divT0_mulT1 (mul4 a f)) =
            mul4 (mono4 1 0 0 1) (mul4 a f) :=
    mul4_x_divT0_mulT1_aux (mul4 a f) h0
  have hR : mul4 (mono4 1 0 1 0) (mul4 a (divT0_mulT1 f)) =
            mul4 (mono4 1 0 0 1) (mul4 a f) := by
    rw [mul4_comm a (divT0_mulT1 f), mul4_mono_left, ← mul4_shift_left, ← mul4_mono_left,
        mul4_x_divT0_mulT1 f hf, mul4_mono_left, mul4_shift_left, ← mul4_mono_left, mul4_comm f a]
  rw [hL, hR]

private theorem divT0_mulT1_sq_smul (a f : PS4) (hf : InJ4 f) :
    divT0_mulT1_sq (mul4 a f) = mul4 a (divT0_mulT1_sq f) := by
  apply shift4_inj 1 0 1 0
  rw [← mul4_mono_left 1 0 1 0, ← mul4_mono_left 1 0 1 0]
  have h0 : forall p q r s, r < 2 -> mul4 a f p q r s = 0 := by
    intro p q r s hr
    unfold mul4
    apply finSum_zero_fn; intro i1 _
    apply finSum_zero_fn; intro j1 _
    apply finSum_zero_fn; intro k1 _
    apply finSum_zero_fn; intro l1 _
    rw [hf.2 _ _ _ _ (by omega), Int.mul_zero]
  have hL : mul4 (mono4 1 0 1 0) (divT0_mulT1_sq (mul4 a f)) =
            mul4 (mono4 1 0 0 1) (divT0_mulT1 (mul4 a f)) :=
    mul4_x_divT0_mulT1_sq_aux (mul4 a f) h0
  have hR : mul4 (mono4 1 0 1 0) (mul4 a (divT0_mulT1_sq f)) =
            mul4 (mono4 1 0 0 1) (divT0_mulT1 (mul4 a f)) := by
    rw [divT0_mulT1_smul a f hf, mul4_comm a (divT0_mulT1_sq f), mul4_mono_left, ← mul4_shift_left,
        ← mul4_mono_left, mul4_x_divT0_mulT1_sq f hf, mul4_mono_left, mul4_shift_left,
        ← mul4_mono_left, mul4_comm (divT0_mulT1 f) a]
  rw [hL, hR]

private def phi0J : SegreJDual where
  toFun f := f
  maps_segre _ hf := hf.1
  map_add _ _ _ _ := rfl
  map_smul _ _ _ _ := rfl

private def phi1J : SegreJDual where
  toFun := divT0_mulT1
  maps_segre f hf := isSegre_divT0_mulT1 f hf.1
  map_add f g _ _ := by
    funext a b c d; unfold divT0_mulT1 add4
    by_cases hd : d >= 1 <;> simp [hd]
  map_smul a f _ hf := divT0_mulT1_smul a f hf

private def phi2J : SegreJDual where
  toFun := divT0_mulT1_sq
  maps_segre f hf := isSegre_divT0_mulT1_sq f hf.1
  map_add f g _ _ := by
    funext a b c d; unfold divT0_mulT1_sq add4
    by_cases hd : d >= 2 <;> simp [hd]
  map_smul a f _ hf := divT0_mulT1_sq_smul a f hf

private theorem part1_reflexive :
    (forall f1 f2 (hf1 : InJ4 f1) (hf2 : InJ4 f2),
      (forall phi, (evalJ f1 hf1).toFun phi = (evalJ f2 hf2).toFun phi) -> f1 = f2) /\
    (forall Psi : SegreJDoubleDual,
      exists f, exists hf : InJ4 f, forall phi, (evalJ f hf).toFun phi = Psi.toFun phi) := by
  constructor
  · intro f1 f2 hf1 hf2 h
    exact h phi0J
  · intro Psi
    let r0 := Psi.toFun phi0J
    let r1 := Psi.toFun phi1J
    let r2 := Psi.toFun phi2J
    have hr0_segre : IsSegre r0 := Psi.maps_segre phi0J
    have hx : IsSegre (mono4 1 0 1 0) := isSegre_mono 1 0 1 0 rfl
    have hw : IsSegre (mono4 1 0 0 1) := isSegre_mono 1 0 0 1 rfl
    have hrel1 : mul4 (mono4 1 0 1 0) r1 = mul4 (mono4 1 0 0 1) r0 :=
      Psi.map_smul_eq (mono4 1 0 1 0) (mono4 1 0 0 1) phi1J phi0J hx hw
        (fun f hf => mul4_x_divT0_mulT1 f hf)
    have hrel2 : mul4 (mono4 1 0 1 0) r2 = mul4 (mono4 1 0 0 1) r1 :=
      Psi.map_smul_eq (mono4 1 0 1 0) (mono4 1 0 0 1) phi2J phi1J hx hw
        (fun f hf => mul4_x_divT0_mulT1_sq f hf)
    -- shift4 2 0 2 0 r2 = shift4 2 0 0 2 r0
    have hsq : shift4 2 0 2 0 r2 = shift4 2 0 0 2 r0 := by
      rw [mul4_mono_left, mul4_mono_left] at hrel1 hrel2
      calc
        shift4 2 0 2 0 r2 = shift4 1 0 1 0 (shift4 1 0 1 0 r2) := by rw [shift4_shift4]
        _ = shift4 1 0 1 0 (shift4 1 0 0 1 r1) := by rw [hrel2]
        _ = shift4 1 0 0 1 (shift4 1 0 1 0 r1) := by rw [shift4_shift4, shift4_shift4]
        _ = shift4 1 0 0 1 (shift4 1 0 0 1 r0) := by rw [hrel1]
        _ = shift4 2 0 0 2 r0 := by rw [shift4_shift4]
    have hr0_J : InJ4 r0 := by
      refine ⟨hr0_segre, ?_⟩
      intro a b c d hc
      have h1 := congrFun (congrFun (congrFun (congrFun hsq (a + 2)) b) c) (d + 2)
      unfold shift4 at h1
      have ha : a + 2 >= 2 := by omega
      have hd : d + 2 >= 2 := by omega
      have hnc : ¬ (c >= 2) := by omega
      simp only [ha, hd, hnc, Nat.zero_le, and_self, and_true, and_false, ↓reduceIte, Nat.add_sub_cancel] at h1
      exact h1.symm
    refine ⟨r0, hr0_J, ?_⟩
    intro phi
    -- x^2 * phi(f) = phi(x^2) * f for all f in J
    have hphi_rel : forall f, InJ4 f ->
        mul4 (mono4 2 0 2 0) (phi.toFun f) = mul4 (phi.toFun (mono4 2 0 2 0)) (phi0J.toFun f) := by
      intro f hf
      rw [← phi.map_smul (mono4 2 0 2 0) f inJ4_x2.1 hf,
          mul4_comm (mono4 2 0 2 0) f,
          phi.map_smul f (mono4 2 0 2 0) hf.1 inJ4_x2,
          mul4_comm f]
      rfl
    have hpsi := Psi.map_smul_eq (mono4 2 0 2 0) (phi.toFun (mono4 2 0 2 0)) phi phi0J
      inJ4_x2.1 (phi.maps_segre _ inJ4_x2) hphi_rel
    have hpsi2 : mul4 (mono4 2 0 2 0) (phi.toFun r0) = mul4 (phi.toFun (mono4 2 0 2 0)) r0 :=
      hphi_rel r0 hr0_J
    have hEq : mul4 (mono4 2 0 2 0) (phi.toFun r0) = mul4 (mono4 2 0 2 0) (Psi.toFun phi) :=
      hpsi2.trans hpsi.symm
    rw [mul4_mono_left, mul4_mono_left] at hEq
    exact shift4_inj 2 0 2 0 hEq

-- ============================================================
-- Section 4: Part 2 (Generic fiber J_K reflexive over A_K)
-- ============================================================

private theorem inJ4_tElem_iff (f : PS4) (hf : IsSegre f) :
    InJ4 (mul4 tElem4 f) <-> InJ4 f := by
  constructor
  · intro htf
    refine ⟨hf, ?_⟩
    have h0 : forall a b d, f a b 0 d = 0 := by
      intro a b d
      have h1 := htf.2 (a + 1) b 0 (d + 1) (by omega)
      rw [mul4_tElem_eq] at h1
      unfold sub4 shift4 at h1
      have ha1 : a + 1 >= 1 := by omega
      have hd1 : d + 1 >= 1 := by omega
      have hc0 : ¬ (0 >= 1) := by omega
      simp only [ha1, hd1, hc0, Nat.zero_le, and_self, and_true, and_false, ↓reduceIte, Nat.add_sub_cancel, Int.sub_zero] at h1
      exact h1
    intro a b c d hc
    match c with
    | 0 => exact h0 a b d
    | 1 =>
      have h1 := htf.2 (a + 1) b 1 (d + 1) (by omega)
      rw [mul4_tElem_eq] at h1
      unfold sub4 shift4 at h1
      have ha1 : a + 1 >= 1 := by omega
      have hd1 : d + 1 >= 1 := by omega
      have hc1 : 1 >= 1 := by omega
      simp only [ha1, hd1, hc1, Nat.zero_le, and_self, true_and, and_true,
                 ↓reduceIte, Nat.add_sub_cancel, Nat.sub_zero] at h1
      by_cases hb : 1 <= b
      · simp only [hb, ↓reduceIte, h0 (a + 1) (b - 1) (d + 1), Int.sub_zero] at h1
        exact h1
      · simp only [hb, ↓reduceIte, Int.sub_zero] at h1
        exact h1
    | c + 2 => omega
  · intro hfJ
    exact inJ4_mul_left tElem4 f isSegre_tElem hfJ

private theorem inJ4_tPow_cancel (n : Nat) (f : PS4) (hf : IsSegre f)
    (h : forall a b c d, c < 2 -> mul4 (tPow4 n) f a b c d = 0) : InJ4 f := by
  induction n with
  | zero =>
    refine ⟨hf, ?_⟩
    intro a b c d hc
    have h1 := h a b c d hc
    simp only [tPow4, mul4_one_left] at h1
    exact h1
  | succ k ih =>
    have hseg : IsSegre (mul4 (tPow4 k) f) := by
      clear h ih
      induction k with
      | zero => simp [tPow4, mul4_one_left]; exact hf
      | succ m ihm =>
        simp only [tPow4]
        rw [← mul4_tElem_assoc]
        exact isSegre_mul tElem4 _ isSegre_tElem ihm
    have htf : InJ4 (mul4 tElem4 (mul4 (tPow4 k) f)) := by
      refine ⟨isSegre_mul tElem4 _ isSegre_tElem hseg, ?_⟩
      intro a b c d hc
      have h1 := h a b c d hc
      simp only [tPow4] at h1
      rw [← mul4_tElem_assoc] at h1
      exact h1
    have hk := (inJ4_tElem_iff (mul4 (tPow4 k) f) hseg).mp htf
    exact ih hk.2

private def phi0Loc : LocJDual where
  toFun p := p
  maps_segre _ hp := hp.1
  respects_equiv _ _ _ _ h := h
  map_smul _ _ _ _ _ := rfl

private def phi1Loc : LocJDual where
  toFun p := (divT0_mulT1 p.1, p.2)
  maps_segre p hp := isSegre_divT0_mulT1 p.1 hp.1
  respects_equiv p1 p2 hp1 hp2 h := by
    unfold LocEquiv at h ⊢
    dsimp only
    rw [← divT0_mulT1_smul (tPow4 p2.2) p1.1 hp1,
        ← divT0_mulT1_smul (tPow4 p1.2) p2.1 hp2, h]
  map_smul a m p _ hp := by
    unfold LocEquiv
    dsimp only
    rw [divT0_mulT1_smul a p.1 hp]

private def phi2Loc : LocJDual where
  toFun p := (divT0_mulT1_sq p.1, p.2)
  maps_segre p hp := isSegre_divT0_mulT1_sq p.1 hp.1
  respects_equiv p1 p2 hp1 hp2 h := by
    unfold LocEquiv at h ⊢
    dsimp only
    rw [← divT0_mulT1_sq_smul (tPow4 p2.2) p1.1 hp1,
        ← divT0_mulT1_sq_smul (tPow4 p1.2) p2.1 hp2, h]
  map_smul a m p _ hp := by
    unfold LocEquiv
    dsimp only
    rw [divT0_mulT1_sq_smul a p.1 hp]

private theorem locEquiv_symm {p1 p2 : PS4 × Nat} (h : LocEquiv p1 p2) : LocEquiv p2 p1 :=
  h.symm

private theorem locEquiv_trans {p1 p2 p3 : PS4 × Nat}
    (h12 : LocEquiv p1 p2) (h23 : LocEquiv p2 p3) : LocEquiv p1 p3 := by
  unfold LocEquiv at h12 h23 ⊢
  apply tPow_cancel p2.2
  calc
    mul4 (tPow4 p2.2) (mul4 (tPow4 p3.2) p1.1)
      = mul4 (tPow4 p3.2) (mul4 (tPow4 p2.2) p1.1) := by
        rw [← mul4_tPow_add, Nat.add_comm, mul4_tPow_add]
    _ = mul4 (tPow4 p3.2) (mul4 (tPow4 p1.2) p2.1) := by rw [h12]
    _ = mul4 (tPow4 p1.2) (mul4 (tPow4 p3.2) p2.1) := by
        rw [← mul4_tPow_add, Nat.add_comm, mul4_tPow_add]
    _ = mul4 (tPow4 p1.2) (mul4 (tPow4 p2.2) p3.1) := by rw [h23]
    _ = mul4 (tPow4 p2.2) (mul4 (tPow4 p1.2) p3.1) := by
        rw [← mul4_tPow_add, Nat.add_comm, mul4_tPow_add]

private theorem part2_generic_reflexive :
    (forall p1 p2 (hp1 : InJK p1) (hp2 : InJK p2),
      (forall phi, LocEquiv ((evalJK p1 hp1).toFun phi) ((evalJK p2 hp2).toFun phi)) ->
      LocEquiv p1 p2) /\
    (forall Psi : LocJDoubleDual,
      exists p, exists hp : InJK p,
        forall phi, LocEquiv ((evalJK p hp).toFun phi) (Psi.toFun phi)) := by
  constructor
  · intro p1 p2 hp1 hp2 h
    exact h phi0Loc
  · intro Psi
    let r0 := Psi.toFun phi0Loc
    let r1 := Psi.toFun phi1Loc
    let r2 := Psi.toFun phi2Loc
    have hr0_segre : IsSegre r0.1 := Psi.maps_segre phi0Loc
    have hx : IsSegre (mono4 1 0 1 0) := isSegre_mono 1 0 1 0 rfl
    have hw : IsSegre (mono4 1 0 0 1) := isSegre_mono 1 0 0 1 rfl
    have hrel1 : LocEquiv (mul4 (mono4 1 0 1 0) r1.1, 0 + r1.2)
                          (mul4 (mono4 1 0 0 1) r0.1, 0 + r0.2) :=
      Psi.map_smul_eq (mono4 1 0 1 0) (mono4 1 0 0 1) 0 0 phi1Loc phi0Loc hx hw
        (fun p hp => by
          unfold LocEquiv phi1Loc phi0Loc
          dsimp only
          rw [mul4_x_divT0_mulT1 p.1 hp])
    have hrel2 : LocEquiv (mul4 (mono4 1 0 1 0) r2.1, 0 + r2.2)
                          (mul4 (mono4 1 0 0 1) r1.1, 0 + r1.2) :=
      Psi.map_smul_eq (mono4 1 0 1 0) (mono4 1 0 0 1) 0 0 phi2Loc phi1Loc hx hw
        (fun p hp => by
          unfold LocEquiv phi2Loc phi1Loc
          dsimp only
          rw [mul4_x_divT0_mulT1_sq p.1 hp])
    unfold LocEquiv at hrel1 hrel2
    simp only [Nat.zero_add] at hrel1 hrel2
    -- Combine hrel1 and hrel2 to get shift4 2 0 2 0 (tPow4 r0.2 * r2.1) = shift4 2 0 0 2 (tPow4 r2.2 * r0.1)
    have hsq : shift4 2 0 2 0 (mul4 (tPow4 r0.2) r2.1) = shift4 2 0 0 2 (mul4 (tPow4 r2.2) r0.1) := by
      apply tPow_cancel r1.2
      rw [mul4_comm (tPow4 r1.2), mul4_shift_left, mul4_comm (tPow4 r1.2), mul4_shift_left]
      have s1 : mul4 (tPow4 r0.2) (shift4 1 0 1 0 r1.1) = mul4 (tPow4 r1.2) (shift4 1 0 0 1 r0.1) := by
        rw [← mul4_mono_left, ← mul4_mono_left]; exact hrel1
      have s2 : mul4 (tPow4 r1.2) (shift4 1 0 1 0 r2.1) = mul4 (tPow4 r2.2) (shift4 1 0 0 1 r1.1) := by
        rw [← mul4_mono_left, ← mul4_mono_left]; exact hrel2
      rw [mul4_comm (tPow4 r0.2), mul4_shift_left, mul4_comm (tPow4 r1.2), mul4_shift_left] at s1
      rw [mul4_comm (tPow4 r1.2), mul4_shift_left, mul4_comm (tPow4 r2.2), mul4_shift_left] at s2
      calc
        shift4 2 0 2 0 (mul4 (mul4 (tPow4 r0.2) r2.1) (tPow4 r1.2))
          = shift4 1 0 1 0 (mul4 (tPow4 r0.2) (shift4 1 0 1 0 (mul4 r2.1 (tPow4 r1.2)))) := by
            rw [mul4_comm (tPow4 r0.2) (shift4 _ _ _ _ _), mul4_shift_left, shift4_shift4,
                mul4_comm (mul4 r2.1 (tPow4 r1.2)) (tPow4 r0.2),
                mul4_tPow_assoc, mul4_comm (tPow4 r0.2) r2.1, mul4_comm r2.1 (tPow4 r0.2)]
        _ = shift4 1 0 1 0 (mul4 (tPow4 r0.2) (shift4 1 0 0 1 (mul4 r1.1 (tPow4 r2.2)))) := by
            rw [s2]
        _ = shift4 1 0 0 1 (mul4 (tPow4 r2.2) (shift4 1 0 1 0 (mul4 r1.1 (tPow4 r0.2)))) := by
            rw [mul4_comm (tPow4 r0.2) (shift4 _ _ _ _ _), mul4_shift_left, shift4_shift4,
                mul4_comm (tPow4 r2.2) (shift4 _ _ _ _ _), mul4_shift_left, shift4_shift4]
            congr 1
            rw [mul4_comm (mul4 r1.1 (tPow4 r2.2)) (tPow4 r0.2),
                mul4_comm (mul4 r1.1 (tPow4 r0.2)) (tPow4 r2.2),
                mul4_comm r1.1 (tPow4 r2.2), mul4_comm r1.1 (tPow4 r0.2),
                ← mul4_tPow_add, Nat.add_comm r0.2 r2.2, mul4_tPow_add]
        _ = shift4 1 0 0 1 (mul4 (tPow4 r2.2) (shift4 1 0 0 1 (mul4 r0.1 (tPow4 r1.2)))) := by
            rw [s1]
        _ = shift4 2 0 0 2 (mul4 (mul4 (tPow4 r2.2) r0.1) (tPow4 r1.2)) := by
            rw [mul4_comm (tPow4 r2.2) (shift4 _ _ _ _ _), mul4_shift_left, shift4_shift4,
                mul4_comm (mul4 r0.1 (tPow4 r1.2)) (tPow4 r2.2),
                mul4_tPow_assoc, mul4_comm (tPow4 r2.2) r0.1, mul4_comm r0.1 (tPow4 r2.2)]
    have hr0_JK : InJK r0 := by
      apply inJ4_tPow_cancel r2.2 r0.1 hr0_segre
      intro a b c d hc
      have h1 := congrFun (congrFun (congrFun (congrFun hsq (a + 2)) b) c) (d + 2)
      unfold shift4 at h1
      have ha : a + 2 >= 2 := by omega
      have hd : d + 2 >= 2 := by omega
      have hnc : ¬ (c >= 2) := by omega
      simp only [ha, hd, hnc, Nat.zero_le, and_self, and_true, and_false, ↓reduceIte, Nat.add_sub_cancel] at h1
      exact h1.symm
    refine ⟨r0, hr0_JK, ?_⟩
    intro phi
    -- x^2 * phi(p) = phi(x^2, 0) * p for all p in J_K
    have hx2_in : InJK (mono4 2 0 2 0, 0) := inJ4_x2
    let qx := phi.toFun (mono4 2 0 2 0, 0)
    have hqx_segre : IsSegre qx.1 := phi.maps_segre (mono4 2 0 2 0, 0) hx2_in
    have hphi_rel : forall p, InJK p ->
        LocEquiv (mul4 (mono4 2 0 2 0) (phi.toFun p).1, 0 + (phi.toFun p).2)
                 (mul4 qx.1 (phi0Loc.toFun p).1, qx.2 + (phi0Loc.toFun p).2) := by
      intro p hp
      have h1 := phi.map_smul (mono4 2 0 2 0) 0 p inJ4_x2.1 hp
      have h2 := phi.map_smul p.1 p.2 (mono4 2 0 2 0, 0) hp.1 hx2_in
      have hmid : LocEquiv (phi.toFun (mul4 (mono4 2 0 2 0) p.1, 0 + p.2))
                           (phi.toFun (mul4 p.1 (mono4 2 0 2 0), p.2 + 0)) := by
        apply phi.respects_equiv
        · exact inJ4_mul_left _ _ inJ4_x2.1 hp
        · rw [mul4_comm]; exact inJ4_mul_left _ _ inJ4_x2.1 hp
        · unfold LocEquiv; dsimp only; rw [mul4_comm (mono4 2 0 2 0) p.1, Nat.zero_add, Nat.add_zero]
      have h3 : LocEquiv (mul4 p.1 qx.1, p.2 + qx.2) (mul4 qx.1 p.1, qx.2 + p.2) := by
        unfold LocEquiv; dsimp only; rw [mul4_comm p.1 qx.1, Nat.add_comm p.2 qx.2]
      exact locEquiv_trans (locEquiv_symm h1) (locEquiv_trans hmid (locEquiv_trans h2 h3))
    have hpsi := Psi.map_smul_eq (mono4 2 0 2 0) qx.1 0 qx.2 phi phi0Loc inJ4_x2.1 hqx_segre hphi_rel
    have hpsi2 := hphi_rel r0 hr0_JK
    have hEq := locEquiv_trans hpsi2 (locEquiv_symm hpsi)
    unfold LocEquiv at hEq ⊢
    simp only [Nat.zero_add] at hEq
    rw [mul4_mono_left, mul4_mono_left,
        mul4_comm (tPow4 (Psi.toFun phi).2), mul4_shift_left,
        mul4_comm (tPow4 (phi.toFun r0).2), mul4_shift_left] at hEq
    have hEq2 := shift4_inj 2 0 2 0 hEq
    rw [mul4_comm _ (tPow4 (Psi.toFun phi).2), mul4_comm _ (tPow4 (phi.toFun r0).2)] at hEq2
    exact hEq2

-- ============================================================
-- Section 5: Part 3 (Specialization A -> A_k)
-- ============================================================

private theorem specMap_tElem_zero (f : PS4) (_ : IsSegre f) :
    specMap (mul4 tElem4 f) = fun _ _ => 0 := by
  funext p q
  rw [mul4_tElem_eq]
  unfold specMap sub4 shift4
  simp only [Nat.sub_zero]
  have h1 : finSum p (fun a => finSum q (fun b =>
      (if a >= 1 /\ b >= 0 /\ p - a >= 0 /\ q - b >= 1 then f (a - 1) b (p - a) (q - b - 1) else 0) -
      (if a >= 0 /\ b >= 1 /\ p - a >= 1 /\ q - b >= 0 then f a (b - 1) (p - a - 1) (q - b) else 0))) =
    finSum p (fun a => finSum q (fun b =>
      if a >= 1 /\ q - b >= 1 then f (a - 1) b (p - a) (q - b - 1) else 0)) -
    finSum p (fun a => finSum q (fun b =>
      if b >= 1 /\ p - a >= 1 then f a (b - 1) (p - a - 1) (q - b) else 0)) := by
    rw [← finSum_sub]
    apply finSum_congr; intro a _
    rw [← finSum_sub]
    apply finSum_congr; intro b _
    have h0 : b >= 0 /\ p - a >= 0 /\ a >= 0 /\ q - b >= 0 := by omega
    simp [h0]
  rw [h1]
  -- Evaluate both double sums: if p = 0 or q = 0 both are 0; if p = p'+1 and q = q'+1 both equal
  -- finSum p' (fun a => finSum q' (fun b => f a b (p' - a) (q' - b)))
  match p, q with
  | 0, q =>
    have s1 : finSum 0 (fun a => finSum q (fun b => if a >= 1 /\ q - b >= 1 then f (a - 1) b (0 - a) (q - b - 1) else 0)) = 0 := by
      simp only [finSum]
      exact finSum_zero_fn (fun _ _ => by simp)
    have s2 : finSum 0 (fun a => finSum q (fun b => if b >= 1 /\ 0 - a >= 1 then f a (b - 1) (0 - a - 1) (q - b) else 0)) = 0 := by
      simp only [finSum]
      exact finSum_zero_fn (fun _ _ => by simp)
    rw [s1, s2]; rfl
  | p + 1, 0 =>
    have s1 : finSum (p + 1) (fun a => finSum 0 (fun b => if a >= 1 /\ 0 - b >= 1 then f (a - 1) b (p + 1 - a) (0 - b - 1) else 0)) = 0 :=
      finSum_zero_fn (fun _ _ => by simp [finSum])
    have s2 : finSum (p + 1) (fun a => finSum 0 (fun b => if b >= 1 /\ p + 1 - a >= 1 then f a (b - 1) (p + 1 - a - 1) (0 - b) else 0)) = 0 :=
      finSum_zero_fn (fun _ _ => by simp [finSum])
    rw [s1, s2]; rfl
  | p + 1, q + 1 =>
    have s1 : finSum (p + 1) (fun a => finSum (q + 1) (fun b =>
        if a >= 1 /\ q + 1 - b >= 1 then f (a - 1) b (p + 1 - a) (q + 1 - b - 1) else 0)) =
      finSum p (fun a => finSum q (fun b => f a b (p - a) (q - b))) := by
      rw [finSum_succ_start]
      have h0 : finSum (q + 1) (fun b => if (0 : Nat) >= 1 /\ q + 1 - b >= 1 then f (0 - 1) b (p + 1 - 0) (q + 1 - b - 1) else 0) = 0 :=
        finSum_zero_fn (fun _ _ => by simp)
      rw [h0, Int.zero_add]
      apply finSum_congr; intro a _
      simp only [finSum]
      have hq1 : ¬ (q + 1 - (q + 1) >= 1) := by omega
      simp only [hq1, and_false, ↓reduceIte, Int.add_zero]
      apply finSum_congr; intro b hb
      have h1 : a + 1 >= 1 /\ q + 1 - b >= 1 := by omega
      have h2 : a + 1 - 1 = a := by omega
      have h3 : p + 1 - (a + 1) = p - a := by omega
      have h4 : q + 1 - b - 1 = q - b := by omega
      simp [h1, h2, h3, h4]
    have s2 : finSum (p + 1) (fun a => finSum (q + 1) (fun b =>
        if b >= 1 /\ p + 1 - a >= 1 then f a (b - 1) (p + 1 - a - 1) (q + 1 - b) else 0)) =
      finSum p (fun a => finSum q (fun b => f a b (p - a) (q - b))) := by
      rw [finSum]
      have hp1 : finSum (q + 1) (fun b => if b >= 1 /\ p + 1 - (p + 1) >= 1 then f (p + 1) (b - 1) (p + 1 - (p + 1) - 1) (q + 1 - b) else 0) = 0 :=
        finSum_zero_fn (fun _ _ => by simp)
      rw [hp1, Int.add_zero]
      apply finSum_congr; intro a ha
      rw [finSum_succ_start]
      have h0 : ¬ ((0 : Nat) >= 1) := by omega
      simp only [h0, false_and, ↓reduceIte, Int.zero_add]
      apply finSum_congr; intro b _
      have h1 : b + 1 >= 1 /\ p + 1 - a >= 1 := by omega
      have h2 : b + 1 - 1 = b := by omega
      have h3 : p + 1 - a - 1 = p - a := by omega
      have h4 : q + 1 - (b + 1) = q - b := by omega
      simp [h1, h2, h3, h4]
    rw [s1, s2, Int.sub_self]

private theorem specMap_J_in_shiftU2 (f : PS4) (hf : InJ4 f) :
    exists g, InMax2 g /\ specMap f = shiftU2 g := by
  refine ⟨fun p q => specMap f (p + 2) q, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro p q hodd
      unfold specMap
      apply finSum_zero_fn; intro a ha
      apply finSum_zero_fn; intro b hb
      apply hf.1; omega
    · unfold specMap
      simp only [Nat.zero_add, finSum, Nat.sub_zero]
      have h1 : f 0 0 2 0 = 0 := hf.1 0 0 2 0 (by omega)
      have h2 : f 1 0 1 0 = 0 := hf.2 1 0 1 0 (by omega)
      have h3 : f 2 0 0 0 = 0 := hf.2 2 0 0 0 (by omega)
      rw [h1, h2, h3]; rfl
  · funext p q
    unfold shiftU2
    by_cases hp : p >= 2
    · have : p - 2 + 2 = p := by omega
      simp [hp, this]
    · simp only [hp, ↓reduceIte]
      unfold specMap
      apply finSum_zero_fn; intro a ha
      apply finSum_zero_fn; intro b hb
      apply hf.2; omega

private def liftFromMax (g : PS2) : PS4 := fun a b c d =>
  if a + b = c + d /\ a + c >= 2 /\ c >= 2 /\
     ((a + c >= a + b /\ d = 0) \/ (a + c < a + b /\ a = 0))
  then g (a + c - 2) (b + d)
  else 0

private theorem specMap_J_surj (g : PS2) (hg : InMax2 g) :
    exists f, InJ4 f /\ specMap f = shiftU2 g := by
  refine ⟨liftFromMax g, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro a b c d hne
      unfold liftFromMax
      simp [hne]
    · intro a b c d hc
      unfold liftFromMax
      have : ¬ (c >= 2) := by omega
      simp [this]
  · funext p q
    unfold specMap shiftU2
    by_cases hp : p >= 2
    · simp only [hp, ↓reduceIte]
      by_cases hodd : (p + q) % 2 = 1
      · have hg0 : g (p - 2) q = 0 := hg.1 (p - 2) q (by omega)
        rw [hg0]
        apply finSum_zero_fn; intro a ha
        apply finSum_zero_fn; intro b hb
        unfold liftFromMax
        have hne : ¬ (a + b = (p - a) + (q - b)) := by omega
        simp [hne]
      · by_cases hzero : p = 2 /\ q = 0
        · rcases hzero with ⟨rfl, rfl⟩
          rw [hg.2]
          apply finSum_zero_fn; intro a ha
          apply finSum_zero_fn; intro b hb
          unfold liftFromMax
          have hne : ¬ (a + b = (2 - a) + (0 - b) /\ a + (2 - a) >= 2 /\ 2 - a >= 2 /\
              ((a + (2 - a) >= a + b /\ 0 - b = 0) \/ (a + (2 - a) < a + b /\ a = 0))) := by omega
          exact if_neg hne
        · -- p + q = 2m with m >= 2 (since p >= 2 and not (p=2, q=0))
          let m := (p + q) / 2
          have hm2 : m >= 2 := by omega
          have hpq : p + q = 2 * m := by omega
          by_cases hpm : p >= m
          · -- Unique term is a = p - m, b = q
            have eq1 : finSum p (fun a => finSum q (fun b => liftFromMax g a b (p - a) (q - b))) =
                       finSum p (fun a => if a = p - m then g (p - 2) q else 0) := by
              apply finSum_congr; intro a ha
              have eq2 : finSum q (fun b => liftFromMax g a b (p - a) (q - b)) =
                         finSum q (fun b => if b = q then (if a = p - m then g (p - 2) q else 0) else 0) := by
                apply finSum_congr; intro b hb
                unfold liftFromMax
                by_cases hbq : b = q
                · rw [hbq]
                  by_cases hap : a = p - m
                  · rw [hap]
                    have hcond : (p - m) + q = (p - (p - m)) + (q - q) /\
                        (p - m) + (p - (p - m)) >= 2 /\ (p - (p - m)) >= 2 /\
                        (((p - m) + (p - (p - m)) >= (p - m) + q /\ q - q = 0) \/
                         ((p - m) + (p - (p - m)) < (p - m) + q /\ p - m = 0)) := by omega
                    have h1 : (p - m) + (p - (p - m)) - 2 = p - 2 := by omega
                    have h2 : q + (q - q) = q := by omega
                    rw [if_pos hcond, h1, h2]; simp
                  · have hcond : ¬ (a + q = (p - a) + (q - q) /\ a + (p - a) >= 2 /\ p - a >= 2 /\
                        ((a + (p - a) >= a + q /\ q - q = 0) \/ (a + (p - a) < a + q /\ a = 0))) := by omega
                    rw [if_neg hcond]; simp [hap]
                · have hcond : ¬ (a + b = (p - a) + (q - b) /\ a + (p - a) >= 2 /\ p - a >= 2 /\
                      ((a + (p - a) >= a + b /\ q - b = 0) \/ (a + (p - a) < a + b /\ a = 0))) := by omega
                  rw [if_neg hcond]; simp [hbq]
              rw [eq2, finSum_single]
              simp
            rw [eq1, finSum_single]
            have : p - m <= p := by omega
            simp [this]
          · -- p < m: unique term is a = 0, b = m
            have eq1 : finSum p (fun a => finSum q (fun b => liftFromMax g a b (p - a) (q - b))) =
                       finSum p (fun a => if a = 0 then g (p - 2) q else 0) := by
              apply finSum_congr; intro a ha
              have eq2 : finSum q (fun b => liftFromMax g a b (p - a) (q - b)) =
                         finSum q (fun b => if b = m then (if a = 0 then g (p - 2) q else 0) else 0) := by
                apply finSum_congr; intro b hb
                unfold liftFromMax
                by_cases hbm : b = m
                · rw [hbm]
                  by_cases ha0 : a = 0
                  · rw [ha0]
                    have hcond : 0 + m = (p - 0) + (q - m) /\
                        0 + (p - 0) >= 2 /\ p - 0 >= 2 /\
                        ((0 + (p - 0) >= 0 + m /\ q - m = 0) \/
                         (0 + (p - 0) < 0 + m /\ 0 = 0)) := by omega
                    have h1 : 0 + (p - 0) - 2 = p - 2 := by omega
                    have h2 : m + (q - m) = q := by omega
                    rw [if_pos hcond, h1, h2]; simp
                  · have hcond : ¬ (a + m = (p - a) + (q - m) /\ a + (p - a) >= 2 /\ p - a >= 2 /\
                        ((a + (p - a) >= a + m /\ q - m = 0) \/ (a + (p - a) < a + m /\ a = 0))) := by omega
                    rw [if_neg hcond]; simp [ha0]
                · have hcond : ¬ (a + b = (p - a) + (q - b) /\ a + (p - a) >= 2 /\ p - a >= 2 /\
                      ((a + (p - a) >= a + b /\ q - b = 0) \/ (a + (p - a) < a + b /\ a = 0))) := by omega
                  rw [if_neg hcond]; simp [hbm]
              rw [eq2, finSum_single]
              have hmq : m <= q := by omega
              simp [hmq]
            rw [eq1, finSum_single]
            simp
    · simp only [hp, ↓reduceIte]
      apply finSum_zero_fn; intro a ha
      apply finSum_zero_fn; intro b hb
      unfold liftFromMax
      have : ¬ (p - a >= 2) := by omega
      simp [this]

-- ============================================================
-- Section 6: Part 4 (Special fiber m_{A_k} is NOT reflexive)
-- ============================================================

private def mono2 (p0 q0 : Nat) : PS2 := fun p q =>
  if p = p0 /\ q = q0 then 1 else 0

private def shift2 (p0 q0 : Nat) (g : PS2) : PS2 := fun p q =>
  if p >= p0 /\ q >= q0 then g (p - p0) (q - q0) else 0

private theorem mul2_comm (f g : PS2) : mul2 f g = mul2 g f := by
  funext p q
  unfold mul2
  rw [← finSum_rev p]
  apply finSum_congr; intro p1 hp1
  rw [← finSum_rev q]
  apply finSum_congr; intro q1 hq1
  have hp : p - (p - p1) = p1 := by omega
  have hq : q - (q - q1) = q1 := by omega
  rw [hp, hq, Int.mul_comm]

private theorem mul2_mono_left (p0 q0 : Nat) (g : PS2) :
    mul2 (mono2 p0 q0) g = shift2 p0 q0 g := by
  funext p q
  unfold mul2 mono2 shift2
  have hq : forall p1,
      finSum q (fun q1 => (if p1 = p0 /\ q1 = q0 then (1 : Int) else 0) * g (p - p1) (q - q1)) =
      if p1 = p0 /\ q >= q0 then g (p - p1) (q - q0) else 0 := by
    intro p1
    by_cases hp1 : p1 = p0
    · have eq1 : finSum q (fun q1 => (if p1 = p0 /\ q1 = q0 then (1 : Int) else 0) * g (p - p1) (q - q1)) =
                 finSum q (fun q1 => if q1 = q0 then g (p - p1) (q - q0) else 0) := by
        apply finSum_congr; intro q1 _
        by_cases hq1 : q1 = q0
        · subst hq1; simp [hp1]
        · simp [hp1, hq1]
      rw [eq1, finSum_single]
      by_cases hqq : q >= q0
      · simp [hp1, hqq]
      · simp [hp1, hqq]
    · simp only [hp1, false_and, ↓reduceIte, Int.zero_mul]
      exact finSum_zero_fn (fun _ _ => rfl)
  simp only [hq]
  by_cases hqq : q >= q0
  · have eq1 : finSum p (fun p1 => if p1 = p0 /\ q >= q0 then g (p - p1) (q - q0) else 0) =
               finSum p (fun p1 => if p1 = p0 then g (p - p0) (q - q0) else 0) := by
      apply finSum_congr; intro p1 _
      by_cases hp1 : p1 = p0
      · subst hp1; simp [hqq]
      · simp [hqq, hp1]
    rw [eq1, finSum_single]
    by_cases hpp : p >= p0
    · simp [hqq, hpp]
    · simp [hqq, hpp]
  · simp only [hqq, and_false, ↓reduceIte]
    exact finSum_zero_fn (fun _ _ => rfl)

private theorem mul2_shiftU2_right (a g : PS2) :
    mul2 a (shiftU2 g) = shiftU2 (mul2 a g) := by
  rw [mul2_comm a (shiftU2 g), mul2_comm a g]
  funext p q
  unfold mul2 shiftU2
  have eq1 : finSum p (fun p1 => finSum q (fun q1 =>
      (if p1 >= 2 then g (p1 - 2) q1 else 0) * a (p - p1) (q - q1))) =
    finSum p (fun p1 => if p1 >= 2 then
      finSum q (fun q1 => g (p1 - 2) q1 * a ((p - 2) - (p1 - 2)) (q - q1)) else 0) := by
    apply finSum_congr; intro p1 _
    by_cases hp1 : p1 >= 2
    · simp only [hp1, ↓reduceIte]
      apply finSum_congr; intro q1 _
      have : p - p1 = (p - 2) - (p1 - 2) := by omega
      rw [this]
    · simp only [hp1, ↓reduceIte, Int.zero_mul]
      exact finSum_zero_fn (fun _ _ => rfl)
  rw [eq1]
  exact finSum_shift_left p 2 (fun p1 => finSum q (fun q1 => g p1 q1 * a ((p - 2) - p1) (q - q1)))

private theorem shiftU2_inj {f g : PS2} (h : shiftU2 f = shiftU2 g) : f = g := by
  funext p q
  have h1 := congrFun (congrFun h (p + 2)) q
  unfold shiftU2 at h1
  have hp : p + 2 >= 2 := by omega
  simp only [hp, ↓reduceIte, Nat.add_sub_cancel] at h1
  exact h1

private theorem inMax2_u2 : InMax2 (mono2 2 0) := by
  refine ⟨?_, by simp [mono2]⟩
  intro p q hodd
  unfold mono2
  have : ¬ (p = 2 /\ q = 0) := by omega
  simp [this]

private theorem inMax2_v2 : InMax2 (mono2 0 2) := by
  refine ⟨?_, by simp [mono2]⟩
  intro p q hodd
  unfold mono2
  have : ¬ (p = 0 /\ q = 2) := by omega
  simp [this]

private theorem maxDual_u2_div (phi : MaxDual) :
    phi.toFun (mono2 2 0) = shiftU2 (fun p q => phi.toFun (mono2 2 0) (p + 2) q) := by
  -- v^2 * phi(u^2) = phi(u^2 * v^2) = u^2 * phi(v^2)
  have hrel : mul2 (mono2 0 2) (phi.toFun (mono2 2 0)) =
              mul2 (mono2 2 0) (phi.toFun (mono2 0 2)) := by
    rw [← phi.map_smul (mono2 0 2) (mono2 2 0) inMax2_v2.1 inMax2_u2,
        mul2_comm (mono2 0 2) (mono2 2 0),
        phi.map_smul (mono2 2 0) (mono2 0 2) inMax2_u2.1 inMax2_v2]
  rw [mul2_mono_left, mul2_mono_left] at hrel
  funext p q
  unfold shiftU2
  by_cases hp : p >= 2
  · have : p - 2 + 2 = p := by omega
    simp [hp, this]
  · simp only [hp, ↓reduceIte]
    have h1 := congrFun (congrFun hrel p) (q + 2)
    unfold shift2 at h1
    have hq : q + 2 >= 2 := by omega
    simp only [hp, hq, Nat.zero_le, and_self, and_true, ↓reduceIte, Nat.add_sub_cancel] at h1
    exact h1

private def psiOne : MaxDoubleDual where
  toFun phi := fun p q => phi.toFun (mono2 2 0) (p + 2) q
  maps_veronese phi p q hodd := phi.maps_veronese (mono2 2 0) inMax2_u2 (p + 2) q (by omega)
  map_smul_eq a b phi1 phi2 _ _ h := by
    apply shiftU2_inj
    calc
      shiftU2 (mul2 a (fun p q => phi1.toFun (mono2 2 0) (p + 2) q))
        = mul2 a (shiftU2 (fun p q => phi1.toFun (mono2 2 0) (p + 2) q)) :=
          (mul2_shiftU2_right a _).symm
      _ = mul2 a (phi1.toFun (mono2 2 0)) := by rw [← maxDual_u2_div phi1]
      _ = mul2 b (phi2.toFun (mono2 2 0)) := h (mono2 2 0) inMax2_u2
      _ = mul2 b (shiftU2 (fun p q => phi2.toFun (mono2 2 0) (p + 2) q)) := by
          rw [← maxDual_u2_div phi2]
      _ = shiftU2 (mul2 b (fun p q => phi2.toFun (mono2 2 0) (p + 2) q)) :=
          mul2_shiftU2_right b _

private def incMax : MaxDual where
  toFun g := g
  maps_veronese _ hg := hg.1
  map_add _ _ _ _ := rfl
  map_smul _ _ _ _ := rfl

private theorem part4_not_reflexive :
    exists Psi : MaxDoubleDual,
      forall g (hg : InMax2 g), ¬ (forall phi, (evalMax g hg).toFun phi = Psi.toFun phi) := by
  refine ⟨psiOne, ?_⟩
  intro g hg h
  have h1 := congrFun (congrFun (h incMax) 0) 0
  unfold evalMax psiOne incMax mono2 at h1
  dsimp only at h1
  rw [hg.2] at h1
  simp at h1

theorem OMA.solution : type_of% @OMA.S_mo_364828.main :=
  ⟨part1_reflexive,
   part2_generic_reflexive,
   ⟨specMap_tElem_zero, inJ4_tElem_iff, specMap_J_in_shiftU2, specMap_J_surj⟩,
   part4_not_reflexive⟩
