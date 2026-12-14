import OMAStatements.S_mo_141165

namespace OMA.P_mo_141165

open OMA.S_mo_141165

private theorem natChoose_eq_zero_of_lt : ∀ n k : Nat, n < k → natChoose n k = 0
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
    have h1 : n < k := Nat.lt_of_succ_lt_succ h
    have h2 : n < k + 1 := Nat.lt_trans h1 (Nat.lt_succ_self k)
    simp [natChoose, natChoose_eq_zero_of_lt n k h1, natChoose_eq_zero_of_lt n (k + 1) h2]

private theorem natChoose_pos : ∀ n k : Nat, k ≤ n → 0 < natChoose n k
  | n, 0, _ => by cases n <;> exact Nat.zero_lt_one
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, k + 1, h => by
    have hk : k ≤ n := Nat.le_of_succ_le_succ h
    have hpos : 0 < natChoose n k := natChoose_pos n k hk
    show 0 < natChoose n k + natChoose n (k + 1)
    omega

private theorem natChoose_le_succ (n k : Nat) : natChoose n k ≤ natChoose (n + 1) k := by
  cases k with
  | zero => simp [natChoose]
  | succ k =>
    show natChoose n (k + 1) ≤ natChoose n k + natChoose n (k + 1)
    omega

private theorem natChoose_mono_left {n m : Nat} (k : Nat) (h : n ≤ m) :
    natChoose n k ≤ natChoose m k := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (natChoose_le_succ _ k)

private theorem natChoose_one : ∀ n : Nat, natChoose n 1 = n
  | 0 => rfl
  | n + 1 => by
    show natChoose n 0 + natChoose n 1 = n + 1
    simp [natChoose, natChoose_one n]
    omega

private theorem natChoose_succ_mul : ∀ n k : Nat,
    (k + 1) * natChoose n (k + 1) + k * natChoose n k = n * natChoose n k
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | n + 1, 0 => by
    simp [natChoose, natChoose_one]
    omega
  | n + 1, k + 1 => by
    have ih1 := natChoose_succ_mul n k
    have ih2 := natChoose_succ_mul n (k + 1)
    show (k + 1 + 1) * (natChoose n (k + 1) + natChoose n (k + 1 + 1)) +
      (k + 1) * (natChoose n k + natChoose n (k + 1)) =
      (n + 1) * (natChoose n k + natChoose n (k + 1))
    rw [Nat.mul_add (k + 1 + 1), Nat.mul_add (k + 1), Nat.mul_add (n + 1)]
    rw [Nat.add_mul (k + 1) 1 (natChoose n (k + 1)), Nat.one_mul]
    rw [Nat.add_mul k 1 (natChoose n k), Nat.one_mul]
    rw [Nat.add_mul n 1 (natChoose n k), Nat.one_mul]
    rw [Nat.add_mul n 1 (natChoose n (k + 1)), Nat.one_mul]
    omega

private theorem natChoose_absorption (n k : Nat) :
    (k + 1) * natChoose n (k + 1) = (n - k) * natChoose n k := by
  have h := natChoose_succ_mul n k
  by_cases hkn : k ≤ n
  · have hsub : (n - k) * natChoose n k + k * natChoose n k = n * natChoose n k := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hkn]
    omega
  · have hlt : n < k := Nat.lt_of_not_ge hkn
    have hlt1 : n < k + 1 := Nat.lt_trans hlt (Nat.lt_succ_self k)
    rw [natChoose_eq_zero_of_lt n k hlt, natChoose_eq_zero_of_lt n (k + 1) hlt1]
    simp

private theorem natChoose_succ_left_mul (m k : Nat) (hkm : k ≤ m) :
    (m + 1 - k) * natChoose (m + 1) k = (m + 1) * natChoose m k := by
  have h1 := natChoose_absorption (m + 1) k
  have h2 : (k + 1) * natChoose (m + 1) (k + 1) = (m + 1) * natChoose m k := by
    have habs := natChoose_absorption m k
    show (k + 1) * (natChoose m k + natChoose m (k + 1)) = (m + 1) * natChoose m k
    rw [Nat.mul_add, habs, ← Nat.add_mul]
    have : k + 1 + (m - k) = m + 1 := by omega
    rw [this]
  omega

private theorem sumTo_congr (n : Nat) (f g : Nat → Nat) (h : ∀ i, i ≤ n → f i = g i) :
    sumTo n f = sumTo n g := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ n ih =>
    simp only [sumTo]
    rw [ih (fun i hi => h i (Nat.le_succ_of_le hi)), h (n + 1) (Nat.le_refl _)]

private theorem sumTo_add (n : Nat) (f g : Nat → Nat) :
    sumTo n (fun i => f i + g i) = sumTo n f + sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumTo, ih]
    omega

private theorem sumTo_mul_right (n c : Nat) (f : Nat → Nat) :
    sumTo n (fun i => f i * c) = sumTo n f * c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumTo, ih, Nat.add_mul]

private theorem sumTo_shift (n : Nat) (f : Nat → Nat) :
    sumTo (n + 1) f = f 0 + sumTo n (fun i => f (i + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show sumTo (n + 1) f + f (n + 2) = f 0 + (sumTo n (fun i => f (i + 1)) + f (n + 2))
    rw [ih]
    omega

private theorem sumTo_rev (n : Nat) (f : Nat → Nat) :
    sumTo n (fun i => f (n - i)) = sumTo n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    show sumTo n (fun i => f (n + 1 - i)) + f (n + 1 - (n + 1)) = sumTo (n + 1) f
    rw [Nat.sub_self]
    have hcongr : sumTo n (fun i => f (n + 1 - i)) = sumTo n (fun i => f ((n - i) + 1)) := by
      apply sumTo_congr
      intro i hi
      have : n + 1 - i = (n - i) + 1 := by omega
      rw [this]
    rw [hcongr, ih (fun i => f (i + 1)), sumTo_shift]
    omega

private theorem sumTo_lt_of_le_of_lt_zero (n : Nat) (f g : Nat → Nat)
    (hle : ∀ i, i ≤ n → f i ≤ g i) (h0 : f 0 < g 0) :
    sumTo n f < sumTo n g := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    have hlt := ih (fun i hi => hle i (Nat.le_succ_of_le hi))
    have hlast := hle (n + 1) (Nat.le_refl _)
    show sumTo n f + f (n + 1) < sumTo n g + g (n + 1)
    omega

private theorem weighted_avg_le {x a b y Ax Aa Ab Ay : Nat}
    (hxa : x ≤ a) (hab : a ≤ b) (hsum : x + y = a + b)
    (hAxa : Ax ≤ Aa) (hAab : Aa ≤ Ab) (hAby : Ab ≤ Ay) :
    (Ax + Ay) * (a * Aa + b * Ab) ≤ (x * Ax + y * Ay) * (Aa + Ab) := by
  let d1 := a - x
  let d2 := b - x
  have ha : a = x + d1 := by omega
  have hb : b = x + d2 := by omega
  have hy : y = x + d1 + d2 := by omega
  have h1 : Ax * Aa ≤ Ay * Ab :=
    Nat.mul_le_mul (Nat.le_trans hAxa (Nat.le_trans hAab hAby)) hAab
  have h2 : Ax * Ab ≤ Ay * Aa := by
    calc Ax * Ab ≤ Aa * Ab := Nat.mul_le_mul hAxa (Nat.le_refl _)
      _ ≤ Aa * Ay := Nat.mul_le_mul (Nat.le_refl _) hAby
      _ = Ay * Aa := Nat.mul_comm _ _
  have hm1 : d1 * (Ax * Aa) ≤ d1 * (Ay * Ab) := Nat.mul_le_mul_left d1 h1
  have hm2 : d2 * (Ax * Ab) ≤ d2 * (Ay * Aa) := Nat.mul_le_mul_left d2 h2
  rw [ha, hb, hy]
  have eL : (Ax + Ay) * ((x + d1) * Aa + (x + d2) * Ab) =
      x * (Ax * Aa + Ax * Ab + Ay * Aa + Ay * Ab) +
      d1 * (Ax * Aa) + d1 * (Ay * Aa) + d2 * (Ax * Ab) + d2 * (Ay * Ab) := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    omega
  have eR : (x * Ax + (x + d1 + d2) * Ay) * (Aa + Ab) =
      x * (Ax * Aa + Ax * Ab + Ay * Aa + Ay * Ab) +
      d1 * (Ay * Ab) + d1 * (Ay * Aa) + d2 * (Ay * Aa) + d2 * (Ay * Ab) := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    omega
  rw [eL, eR]
  omega

private theorem nikulin_pointwise_le (k n i : Nat) (hin : i ≤ n) :
    (natChoose i k + natChoose (n - i) k) * nikulinDen k n ≤
      (natChoose i (k + 1) + natChoose (n - i) (k + 1)) *
        (natChoose (n / 2) k + natChoose ((n + 1) / 2) k) := by
  let a := n / 2
  let b := (n + 1) / 2
  have hab : a ≤ b := by omega
  have hmul : (k + 1) * ((natChoose i k + natChoose (n - i) k) * nikulinDen k n) ≤
      (k + 1) * ((natChoose i (k + 1) + natChoose (n - i) (k + 1)) *
        (natChoose a k + natChoose b k)) := by
    have hL : (k + 1) * nikulinDen k n + k * (natChoose a k + natChoose b k) =
        a * natChoose a k + b * natChoose b k := by
      show (k + 1) * (natChoose a (k + 1) + natChoose b (k + 1)) +
        k * (natChoose a k + natChoose b k) = a * natChoose a k + b * natChoose b k
      rw [Nat.mul_add, Nat.mul_add]
      have ha := natChoose_succ_mul a k
      have hb := natChoose_succ_mul b k
      omega
    have hR : (k + 1) * (natChoose i (k + 1) + natChoose (n - i) (k + 1)) +
        k * (natChoose i k + natChoose (n - i) k) =
        i * natChoose i k + (n - i) * natChoose (n - i) k := by
      rw [Nat.mul_add, Nat.mul_add]
      have hi := natChoose_succ_mul i k
      have hj := natChoose_succ_mul (n - i) k
      omega
    have hcore : (natChoose i k + natChoose (n - i) k) * (a * natChoose a k + b * natChoose b k) ≤
        (i * natChoose i k + (n - i) * natChoose (n - i) k) * (natChoose a k + natChoose b k) := by
      by_cases hia : i ≤ a
      · have hbi : b ≤ n - i := by omega
        exact weighted_avg_le (y := n - i) hia hab (by omega)
          (natChoose_mono_left k hia) (natChoose_mono_left k hab)
          (natChoose_mono_left k hbi)
      · have hja : n - i ≤ a := by omega
        have hbi : b ≤ i := by omega
        have hswap := weighted_avg_le (y := i) hja hab (by omega)
          (natChoose_mono_left k hja) (natChoose_mono_left k hab)
          (natChoose_mono_left k hbi)
        have hcomm1 : natChoose (n - i) k + natChoose i k = natChoose i k + natChoose (n - i) k :=
          Nat.add_comm _ _
        have hcomm2 : (n - i) * natChoose (n - i) k + i * natChoose i k =
            i * natChoose i k + (n - i) * natChoose (n - i) k := Nat.add_comm _ _
        rw [hcomm1, hcomm2] at hswap
        exact hswap
    have eL : (natChoose i k + natChoose (n - i) k) * (a * natChoose a k + b * natChoose b k) =
        (k + 1) * ((natChoose i k + natChoose (n - i) k) * nikulinDen k n) +
        k * ((natChoose i k + natChoose (n - i) k) * (natChoose a k + natChoose b k)) := by
      rw [← hL, Nat.mul_add]
      simp only [Nat.mul_left_comm]
    have eR : (i * natChoose i k + (n - i) * natChoose (n - i) k) *
          (natChoose a k + natChoose b k) =
        (k + 1) * ((natChoose i (k + 1) + natChoose (n - i) (k + 1)) *
          (natChoose a k + natChoose b k)) +
        k * ((natChoose i k + natChoose (n - i) k) * (natChoose a k + natChoose b k)) := by
      rw [← hR, Nat.add_mul]
      simp only [Nat.mul_assoc]
    omega
  exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos k)

private theorem nikulin_pointwise_lt_zero (k n : Nat) (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n) :
    (natChoose 0 k + natChoose (n - 0) k) * nikulinDen k n <
      (natChoose 0 (k + 1) + natChoose (n - 0) (k + 1)) *
        (natChoose (n / 2) k + natChoose ((n + 1) / 2) k) := by
  let a := n / 2
  let b := (n + 1) / 2
  have hab_sum : a + b = n := by omega
  have ha_pos : 1 ≤ a := by omega
  have h0k : natChoose 0 k = 0 := natChoose_eq_zero_of_lt 0 k (by omega)
  have h0k1 : natChoose 0 (k + 1) = 0 := natChoose_eq_zero_of_lt 0 (k + 1) (by omega)
  rw [h0k, h0k1, Nat.sub_zero, Nat.zero_add, Nat.zero_add]
  have hmul : (k + 1) * (natChoose n k * nikulinDen k n) <
      (k + 1) * (natChoose n (k + 1) * (natChoose a k + natChoose b k)) := by
    have hL : (k + 1) * nikulinDen k n + k * (natChoose a k + natChoose b k) =
        a * natChoose a k + b * natChoose b k := by
      show (k + 1) * (natChoose a (k + 1) + natChoose b (k + 1)) +
        k * (natChoose a k + natChoose b k) = a * natChoose a k + b * natChoose b k
      rw [Nat.mul_add, Nat.mul_add]
      have ha := natChoose_succ_mul a k
      have hb := natChoose_succ_mul b k
      omega
    have hR := natChoose_succ_mul n k
    have hpos_term : 0 < natChoose n k * (a * natChoose b k) :=
      Nat.mul_pos (natChoose_pos n k (by omega))
        (Nat.mul_pos ha_pos (natChoose_pos b k (by omega)))
    have hstrict : natChoose n k * (a * natChoose a k + b * natChoose b k) <
        n * natChoose n k * (natChoose a k + natChoose b k) := by
      have hn_eq : n * natChoose n k = (a + b) * natChoose n k := by rw [hab_sum]
      have eR : (a + b) * natChoose n k * (natChoose a k + natChoose b k) =
          natChoose n k * (a * natChoose a k + b * natChoose b k) +
          natChoose n k * (b * natChoose a k) +
          natChoose n k * (a * natChoose b k) := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm]
        omega
      rw [hn_eq, eR]
      omega
    have eL : natChoose n k * (a * natChoose a k + b * natChoose b k) =
        (k + 1) * (natChoose n k * nikulinDen k n) +
        k * (natChoose n k * (natChoose a k + natChoose b k)) := by
      rw [← hL, Nat.mul_add]
      simp only [Nat.mul_left_comm]
    have eR : n * natChoose n k * (natChoose a k + natChoose b k) =
        (k + 1) * (natChoose n (k + 1) * (natChoose a k + natChoose b k)) +
        k * (natChoose n k * (natChoose a k + natChoose b k)) := by
      rw [← hR, Nat.add_mul]
      simp only [Nat.mul_assoc]
    omega
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem two_mul_fVector (n : Nat) (P : SimplePolytopeH n) (k : Nat) :
    2 * fVector n P k = sumTo n (fun i => (natChoose i k + natChoose (n - i) k) * P.h i) := by
  have hrev : fVector n P k = sumTo n (fun i => natChoose (n - i) k * P.h i) := by
    unfold fVector
    rw [← sumTo_rev n (fun i => natChoose i k * P.h i)]
    apply sumTo_congr
    intro i hi
    rw [← P.h_symm i hi]
  have h2 : 2 * fVector n P k = fVector n P k + fVector n P k := by omega
  have hfun : (fun i => (natChoose i k + natChoose (n - i) k) * P.h i) =
      (fun i => natChoose i k * P.h i + natChoose (n - i) k * P.h i) :=
    funext (fun i => Nat.add_mul _ _ _)
  rw [h2, hfun, sumTo_add, ← hrev]
  rfl

private theorem nikulin_general (k n : Nat) (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n) :
    0 < nikulinDen k n ∧
    ∀ (P : SimplePolytopeH n),
      (n - k) * fVector n P k * nikulinDen k n <
        fVector n P (k + 1) * nikulinNum k n := by
  have hden : 0 < nikulinDen k n := by
    have hpos : 0 < natChoose ((n + 1) / 2) (k + 1) := natChoose_pos _ _ (by omega)
    unfold nikulinDen
    omega
  refine ⟨hden, fun P => ?_⟩
  let C := natChoose (n / 2) k + natChoose ((n + 1) / 2) k
  have hsum_lt : 2 * fVector n P k * nikulinDen k n < 2 * fVector n P (k + 1) * C := by
    rw [two_mul_fVector n P k, two_mul_fVector n P (k + 1), ← sumTo_mul_right, ← sumTo_mul_right]
    apply sumTo_lt_of_le_of_lt_zero
    · intro i hi
      have hpt := nikulin_pointwise_le k n i hi
      calc (natChoose i k + natChoose (n - i) k) * P.h i * nikulinDen k n
          = (natChoose i k + natChoose (n - i) k) * nikulinDen k n * P.h i := by
            rw [Nat.mul_right_comm]
        _ ≤ (natChoose i (k + 1) + natChoose (n - i) (k + 1)) * C * P.h i :=
            Nat.mul_le_mul_right _ hpt
        _ = (natChoose i (k + 1) + natChoose (n - i) (k + 1)) * P.h i * C := by
            rw [Nat.mul_right_comm]
    · simp only [P.h_zero, Nat.mul_one]
      exact nikulin_pointwise_lt_zero k n hk hn
  have hlt : fVector n P k * nikulinDen k n < fVector n P (k + 1) * C := by
    have h1 : 2 * (fVector n P k * nikulinDen k n) = 2 * fVector n P k * nikulinDen k n :=
      (Nat.mul_assoc _ _ _).symm
    have h2 : 2 * (fVector n P (k + 1) * C) = 2 * fVector n P (k + 1) * C :=
      (Nat.mul_assoc _ _ _).symm
    omega
  have hnk : 0 < n - k := by omega
  have hmul := Nat.mul_lt_mul_of_pos_left hlt hnk
  unfold nikulinNum
  calc (n - k) * fVector n P k * nikulinDen k n
      = (n - k) * (fVector n P k * nikulinDen k n) := Nat.mul_assoc _ _ _
    _ < (n - k) * (fVector n P (k + 1) * C) := hmul
    _ = fVector n P (k + 1) * ((n - k) * C) := by
        rw [Nat.mul_left_comm]

private theorem nikulin_closed_odd (k m : Nat) (hkm : k ≤ m) :
    nikulinNum k (2 * m + 1) * (m + 1 - k) =
      (k + 1) * (2 * m + 2 - k) * nikulinDen k (2 * m + 1) := by
  have hd1 : (2 * m + 1) / 2 = m := by omega
  have hd2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  unfold nikulinNum nikulinDen
  rw [hd1, hd2]
  have hA : (natChoose m k + natChoose (m + 1) k) * (m + 1 - k) =
      (2 * m + 2 - k) * natChoose m k := by
    rw [Nat.add_mul, Nat.mul_comm (natChoose (m + 1) k), natChoose_succ_left_mul m k hkm,
        Nat.mul_comm (natChoose m k), ← Nat.add_mul]
    have : m + 1 - k + (m + 1) = 2 * m + 2 - k := by omega
    rw [this]
  have hB : (k + 1) * (natChoose m (k + 1) + natChoose (m + 1) (k + 1)) =
      (2 * m + 1 - k) * natChoose m k := by
    rw [Nat.mul_add, natChoose_absorption m k]
    have hsucc : (k + 1) * natChoose (m + 1) (k + 1) = (m + 1) * natChoose m k := by
      show (k + 1) * (natChoose m k + natChoose m (k + 1)) = (m + 1) * natChoose m k
      rw [Nat.mul_add, natChoose_absorption m k, ← Nat.add_mul]
      have : k + 1 + (m - k) = m + 1 := by omega
      rw [this]
    rw [hsucc, ← Nat.add_mul]
    have : m - k + (m + 1) = 2 * m + 1 - k := by omega
    rw [this]
  calc (2 * m + 1 - k) * (natChoose m k + natChoose (m + 1) k) * (m + 1 - k)
      = (2 * m + 1 - k) * ((natChoose m k + natChoose (m + 1) k) * (m + 1 - k)) :=
        Nat.mul_assoc _ _ _
    _ = (2 * m + 1 - k) * ((2 * m + 2 - k) * natChoose m k) := by rw [hA]
    _ = (2 * m + 2 - k) * ((2 * m + 1 - k) * natChoose m k) := by rw [Nat.mul_left_comm]
    _ = (2 * m + 2 - k) * ((k + 1) * (natChoose m (k + 1) + natChoose (m + 1) (k + 1))) := by
        rw [← hB]
    _ = (k + 1) * (2 * m + 2 - k) * (natChoose m (k + 1) + natChoose (m + 1) (k + 1)) := by
        rw [Nat.mul_left_comm, ← Nat.mul_assoc]

private theorem nikulin_closed_even (k m : Nat) :
    nikulinNum k (2 * m + 2) * (m + 1 - k) =
      (k + 1) * (2 * m + 2 - k) * nikulinDen k (2 * m + 2) := by
  have hd1 : (2 * m + 2) / 2 = m + 1 := by omega
  have hd2 : (2 * m + 2 + 1) / 2 = m + 1 := by omega
  unfold nikulinNum nikulinDen
  rw [hd1, hd2]
  have habs := natChoose_absorption (m + 1) k
  calc (2 * m + 2 - k) * (natChoose (m + 1) k + natChoose (m + 1) k) * (m + 1 - k)
      = (2 * m + 2 - k) * (2 * natChoose (m + 1) k) * (m + 1 - k) := by
        rw [← Nat.two_mul (natChoose (m + 1) k)]
    _ = (2 * m + 2 - k) * (2 * ((m + 1 - k) * natChoose (m + 1) k)) := by
        rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm (natChoose (m + 1) k)]
    _ = (2 * m + 2 - k) * (2 * ((k + 1) * natChoose (m + 1) (k + 1))) := by rw [← habs]
    _ = (k + 1) * (2 * m + 2 - k) * (2 * natChoose (m + 1) (k + 1)) := by
        rw [Nat.mul_left_comm 2 (k + 1), Nat.mul_left_comm (2 * m + 2 - k) (k + 1), ← Nat.mul_assoc]
    _ = (k + 1) * (2 * m + 2 - k) * (natChoose (m + 1) (k + 1) + natChoose (m + 1) (k + 1)) := by
        rw [Nat.two_mul (natChoose (m + 1) (k + 1))]

private theorem nikulin_mono (k n : Nat) (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n) :
    nikulinNum k (n + 1) * nikulinDen k n ≤
      nikulinNum k n * nikulinDen k (n + 1) := by
  by_cases hodd : n % 2 = 1
  · let m := n / 2
    have hnm : n = 2 * m + 1 := by omega
    have hkm : k ≤ m := by omega
    have hm1 : 0 < m + 1 - k := by omega
    rw [hnm]
    have h1 := nikulin_closed_odd k m hkm
    have h2 := nikulin_closed_even k m
    have heq : nikulinNum k (2 * m + 2) * nikulinDen k (2 * m + 1) * (m + 1 - k) =
        nikulinNum k (2 * m + 1) * nikulinDen k (2 * m + 2) * (m + 1 - k) := by
      calc nikulinNum k (2 * m + 2) * nikulinDen k (2 * m + 1) * (m + 1 - k)
          = (nikulinNum k (2 * m + 2) * (m + 1 - k)) * nikulinDen k (2 * m + 1) := by
            rw [Nat.mul_right_comm]
        _ = (k + 1) * (2 * m + 2 - k) * nikulinDen k (2 * m + 2) * nikulinDen k (2 * m + 1) := by
            rw [h2]
        _ = (k + 1) * (2 * m + 2 - k) * nikulinDen k (2 * m + 1) * nikulinDen k (2 * m + 2) := by
            rw [Nat.mul_right_comm]
        _ = (nikulinNum k (2 * m + 1) * (m + 1 - k)) * nikulinDen k (2 * m + 2) := by
            rw [← h1]
        _ = nikulinNum k (2 * m + 1) * nikulinDen k (2 * m + 2) * (m + 1 - k) := by
            rw [Nat.mul_right_comm]
    have hle : nikulinNum k (2 * m + 2) * nikulinDen k (2 * m + 1) * (m + 1 - k) ≤
        nikulinNum k (2 * m + 1) * nikulinDen k (2 * m + 2) * (m + 1 - k) := Nat.le_of_eq heq
    exact Nat.le_of_mul_le_mul_right hle hm1
  · let m := n / 2 - 1
    have hnm : n = 2 * m + 2 := by omega
    have hkm : k ≤ m := by omega
    have hkm1 : k ≤ m + 1 := by omega
    have hpos : 0 < (m + 1 - k) * (m + 2 - k) := Nat.mul_pos (by omega) (by omega)
    rw [hnm]
    have h1 := nikulin_closed_even k m
    have h2 := nikulin_closed_odd k (m + 1) hkm1
    have hstep : (2 * (m + 1) + 2 - k) * (m + 1 - k) ≤ (2 * m + 2 - k) * (m + 2 - k) := by
      have ha : 2 * (m + 1) + 2 - k = (2 * m + 2 - k) + 2 := by omega
      have hb : m + 2 - k = (m + 1 - k) + 1 := by omega
      rw [ha, hb, Nat.add_mul, Nat.mul_add]
      omega
    have hmul : nikulinNum k (2 * m + 2 + 1) * nikulinDen k (2 * m + 2) *
          ((m + 1 - k) * (m + 2 - k)) ≤
        nikulinNum k (2 * m + 2) * nikulinDen k (2 * m + 2 + 1) *
          ((m + 1 - k) * (m + 2 - k)) := by
      have eL : nikulinNum k (2 * m + 2 + 1) * nikulinDen k (2 * m + 2) *
            ((m + 1 - k) * (m + 2 - k)) =
          ((k + 1) * (nikulinDen k (2 * m + 2) * nikulinDen k (2 * m + 2 + 1))) *
            ((2 * (m + 1) + 2 - k) * (m + 1 - k)) := by
        have h2' : nikulinNum k (2 * m + 2 + 1) * (m + 2 - k) =
            (k + 1) * (2 * (m + 1) + 2 - k) * nikulinDen k (2 * m + 2 + 1) := by
          have e1 : 2 * (m + 1) + 1 = 2 * m + 2 + 1 := by omega
          have e2 : m + 1 + 1 - k = m + 2 - k := by omega
          simpa only [e1, e2] using h2
        calc nikulinNum k (2 * m + 2 + 1) * nikulinDen k (2 * m + 2) *
              ((m + 1 - k) * (m + 2 - k))
            = (nikulinNum k (2 * m + 2 + 1) * (m + 2 - k)) *
              (nikulinDen k (2 * m + 2) * (m + 1 - k)) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ = (k + 1) * (2 * (m + 1) + 2 - k) * nikulinDen k (2 * m + 2 + 1) *
              (nikulinDen k (2 * m + 2) * (m + 1 - k)) := by rw [h2']
          _ = ((k + 1) * (nikulinDen k (2 * m + 2) * nikulinDen k (2 * m + 2 + 1))) *
              ((2 * (m + 1) + 2 - k) * (m + 1 - k)) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      have eR : nikulinNum k (2 * m + 2) * nikulinDen k (2 * m + 2 + 1) *
            ((m + 1 - k) * (m + 2 - k)) =
          ((k + 1) * (nikulinDen k (2 * m + 2) * nikulinDen k (2 * m + 2 + 1))) *
            ((2 * m + 2 - k) * (m + 2 - k)) := by
        calc nikulinNum k (2 * m + 2) * nikulinDen k (2 * m + 2 + 1) *
              ((m + 1 - k) * (m + 2 - k))
            = (nikulinNum k (2 * m + 2) * (m + 1 - k)) *
              (nikulinDen k (2 * m + 2 + 1) * (m + 2 - k)) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ = (k + 1) * (2 * m + 2 - k) * nikulinDen k (2 * m + 2) *
              (nikulinDen k (2 * m + 2 + 1) * (m + 2 - k)) := by rw [h1]
          _ = ((k + 1) * (nikulinDen k (2 * m + 2) * nikulinDen k (2 * m + 2 + 1))) *
              ((2 * m + 2 - k) * (m + 2 - k)) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [eL, eR]
      exact Nat.mul_le_mul_left _ hstep
    exact Nat.le_of_mul_le_mul_right hmul hpos

private theorem nikulin_closed_barrier (k n B : Nat) (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n)
    (hB : (k + 1) * (2 * ((n - 1) / 2) + 2 - k) ≤ B * (((n - 1) / 2) + 1 - k))
    (P : SimplePolytopeH n) :
    (n - k) * fVector n P k < B * fVector n P (k + 1) := by
  let m := (n - 1) / 2
  have hkm : k ≤ m := by omega
  have hm_pos : 0 < m + 1 - k := by omega
  have ⟨_, hgen⟩ := nikulin_general k n hk hn
  have hlt := hgen P
  have hclosed : nikulinNum k n * (m + 1 - k) =
      (k + 1) * (2 * m + 2 - k) * nikulinDen k n := by
    by_cases hodd : n % 2 = 1
    · have : n = 2 * m + 1 := by omega
      rw [this]
      exact nikulin_closed_odd k m hkm
    · have : n = 2 * m + 2 := by omega
      rw [this]
      exact nikulin_closed_even k m
  have hmul : (n - k) * fVector n P k * nikulinDen k n * (m + 1 - k) <
      fVector n P (k + 1) * (nikulinNum k n * (m + 1 - k)) := by
    have := Nat.mul_lt_mul_of_pos_right hlt hm_pos
    simpa only [Nat.mul_assoc] using this
  rw [hclosed] at hmul
  have hmul2 : ((n - k) * fVector n P k * (m + 1 - k)) * nikulinDen k n <
      ((k + 1) * (2 * m + 2 - k) * fVector n P (k + 1)) * nikulinDen k n := by
    calc ((n - k) * fVector n P k * (m + 1 - k)) * nikulinDen k n
        = (n - k) * fVector n P k * nikulinDen k n * (m + 1 - k) := by
          rw [Nat.mul_right_comm]
      _ < fVector n P (k + 1) * ((k + 1) * (2 * m + 2 - k) * nikulinDen k n) := hmul
      _ = ((k + 1) * (2 * m + 2 - k) * fVector n P (k + 1)) * nikulinDen k n := by
          rw [← Nat.mul_assoc, Nat.mul_comm (fVector n P (k + 1))]
  have hlt_m : (n - k) * fVector n P k * (m + 1 - k) <
      (k + 1) * (2 * m + 2 - k) * fVector n P (k + 1) :=
    Nat.lt_of_mul_lt_mul_right hmul2
  have hle_B : (k + 1) * (2 * m + 2 - k) * fVector n P (k + 1) ≤
      B * fVector n P (k + 1) * (m + 1 - k) := by
    calc (k + 1) * (2 * m + 2 - k) * fVector n P (k + 1)
        ≤ B * (m + 1 - k) * fVector n P (k + 1) := Nat.mul_le_mul_right _ hB
      _ = B * fVector n P (k + 1) * (m + 1 - k) := by
          rw [Nat.mul_right_comm]
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le hlt_m hle_B)

private def dodecahedronH : SimplePolytopeH 3 where
  h
    | 0 => 1
    | 1 => 9
    | 2 => 9
    | 3 => 1
    | _ => 0
  h_zero := rfl
  h_symm := fun i hi => by
    match i with
    | 0 | 1 | 2 | 3 => rfl
    | i + 4 => omega

private def cell120H : SimplePolytopeH 4 where
  h
    | 0 => 1
    | 1 => 116
    | 2 => 366
    | 3 => 116
    | 4 => 1
    | _ => 0
  h_zero := rfl
  h_symm := fun i hi => by
    match i with
    | 0 | 1 | 2 | 3 | 4 => rfl
    | i + 5 => omega

theorem solution_main : type_of% @OMA.S_mo_141165.main := by
  refine ⟨fun k n hk hn => nikulin_general k n hk hn,
    fun k m _ hkm => ⟨nikulin_closed_odd k m hkm, nikulin_closed_even k m⟩,
    fun k n hk hn => nikulin_mono k n hk hn, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn P
    exact nikulin_closed_barrier 1 n 5 (by omega) (by omega) (by omega) P
  · intro n hn P
    exact nikulin_closed_barrier 3 n 24 (by omega) (by omega) (by omega) P
  · intro n hn P
    exact nikulin_closed_barrier 5 n 27 (by omega) (by omega) (by omega) P
  · exact ⟨dodecahedronH, rfl, rfl, rfl, rfl⟩
  · exact ⟨cell120H, rfl, rfl, rfl, rfl, rfl⟩

end OMA.P_mo_141165

theorem OMA.solution : type_of% @OMA.S_mo_141165.main := OMA.P_mo_141165.solution_main
