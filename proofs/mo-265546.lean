import OMAStatements.S_mo_265546
import Mathlib
-- Credit: @pankajarm

namespace OMA.X186w7C

open OMA.S_mo_265546

theorem bitLen_eq (n : Nat) : bitLen n = (Nat.digits 2 n).length := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [bitLen]
    | succ n =>
      have e : bitLen (n + 1) = bitLen ((n + 1) / 2) + 1 := by rw [bitLen]
      rw [e, ih ((n + 1) / 2) (by omega), Nat.digits_def' (b := 2) (n := n + 1) (by norm_num) (by omega)]
      simp

theorem bitLen_le_iff (n k : Nat) : bitLen n ≤ k ↔ n < 2 ^ k := by
  rw [bitLen_eq]
  exact Nat.digits_length_le_iff (by norm_num) n

theorem lt_pow_bitLen (n : Nat) : n < 2 ^ bitLen n := (bitLen_le_iff n _).1 le_rfl

theorem bitLen_mono {m n : Nat} (h : m ≤ n) : bitLen m ≤ bitLen n :=
  (bitLen_le_iff _ _).2 (lt_of_le_of_lt h (lt_pow_bitLen n))

theorem bitLen_odd (n : Nat) : bitLen (2 * n + 1) = bitLen n + 1 := by
  rw [show 2 * n + 1 = n * 2 + 1 by ring, ← Nat.succ_eq_add_one, bitLen_eq, bitLen_eq,
    Nat.digits_def' (b := 2) (by norm_num) (by omega)]
  simp only [List.length_cons]
  rw [show (n * 2 + 1) / 2 = n by omega]

theorem bitLen_pow (k : Nat) : bitLen (2 ^ k) = k + 1 := by
  apply le_antisymm
  · rw [bitLen_le_iff]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  · by_contra h
    have : bitLen (2 ^ k) ≤ k := by omega
    rw [bitLen_le_iff] at this
    omega

theorem bitLen_double (n : Nat) : bitLen (2 * n) ≤ bitLen n + 1 := by
  rw [← bitLen_odd]
  exact bitLen_mono (by omega)

theorem bitLen_succ_half (y : Nat) : bitLen (y + 1) = bitLen ((y + 1) / 2) + 1 := by
  rw [bitLen_eq, bitLen_eq, Nat.digits_def' (b := 2) (n := y + 1) (by norm_num) (by omega)]
  simp

theorem bitLen_le_self (n : Nat) : bitLen n ≤ n := by
  rw [bitLen_le_iff]
  exact Nat.lt_two_pow_self

theorem partOne :
    ((∀ n : Nat, n < 2 ^ bitLen n) ∧
      (∀ m n : Nat, m ≤ n → bitLen m ≤ bitLen n) ∧
      (∀ n : Nat, bitLen (2 * n + 1) = bitLen n + 1) ∧
      (∀ x y : Nat, bitLen (smashHF x y) = bitLen x * bitLen y + 1)) :=
  ⟨lt_pow_bitLen, fun _ _ h => bitLen_mono h, bitLen_odd, fun _ _ => bitLen_pow _⟩

theorem le_maxT : ∀ {k : Nat} (v : Fin k → Nat) (i : Fin k), v i ≤ maxNatTuple v
  | 0, _, i => i.elim0
  | k + 1, v, i => by
    simp only [maxNatTuple]
    rcases Fin.lt_or_eq_of_le (Fin.le_last i) with h | h
    · have := le_maxT (fun i : Fin k => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩) ⟨i.1, h⟩
      exact le_trans this (Nat.le_max_left _ _)
    · subst h
      exact Nat.le_max_right _ _

theorem maxT_le : ∀ {k : Nat} (v : Fin k → Nat) (B : Nat), (∀ i, v i ≤ B) → maxNatTuple v ≤ B
  | 0, _, _, _ => Nat.zero_le _
  | k + 1, v, B, h => by
    simp only [maxNatTuple]
    exact Nat.max_le.2 ⟨maxT_le _ B (fun i => h _), h _⟩

theorem sumT_le : ∀ {k : Nat} (v : Fin k → Nat) (B : Nat), (∀ i, v i ≤ B) →
    sumNatTuple v ≤ k * B
  | 0, _, _, _ => Nat.zero_le _
  | k + 1, v, B, h => by
    simp only [sumNatTuple]
    have := sumT_le (fun i : Fin k => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩) B (fun i => h _)
    have := h ⟨k, Nat.lt_succ_self k⟩
    rw [Nat.succ_mul]
    omega


theorem bitLen_zero : bitLen 0 = 0 := by rw [bitLen_eq]; rfl

theorem bLift {x K M a b : Nat} (hM : 1 ≤ M) (h : x ≤ K * M ^ a) (hab : a ≤ b) :
    x ≤ K * M ^ b :=
  le_trans h (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM hab))

theorem bK {x K K' M a : Nat} (h : x ≤ K * M ^ a) (hK : K ≤ K') : x ≤ K' * M ^ a :=
  le_trans h (Nat.mul_le_mul_right _ hK)

theorem bAdd {x y K1 K2 M a b : Nat} (hM : 1 ≤ M) (h1 : x ≤ K1 * M ^ a) (h2 : y ≤ K2 * M ^ b) :
    x + y ≤ (K1 + K2) * M ^ (max a b) := by
  have e1 := bLift hM h1 (le_max_left a b)
  have e2 := bLift hM h2 (le_max_right a b)
  rw [Nat.add_mul]
  omega

theorem bMul {x y K1 K2 M a b : Nat} (h1 : x ≤ K1 * M ^ a) (h2 : y ≤ K2 * M ^ b) :
    x * y ≤ (K1 * K2) * M ^ (a + b) := by
  calc x * y ≤ (K1 * M ^ a) * (K2 * M ^ b) := Nat.mul_le_mul h1 h2
    _ = (K1 * K2) * M ^ (a + b) := by rw [pow_add]; ring

theorem bPow {X K M e : Nat} (d : Nat) (h : X ≤ K * M ^ e) : X ^ d ≤ K ^ d * M ^ (e * d) := by
  calc X ^ d ≤ (K * M ^ e) ^ d := Nat.pow_le_pow_left h d
    _ = K ^ d * M ^ (e * d) := by rw [mul_pow, pow_mul]

theorem bOne {M a : Nat} (hM : 1 ≤ M) : 1 ≤ 1 * M ^ a := by
  rw [one_mul]; exact Nat.one_le_pow _ _ hM

theorem bSucc {x K M a : Nat} (hM : 1 ≤ M) (h : x ≤ K * M ^ a) : x + 1 ≤ (K + 1) * M ^ a := by
  have := Nat.one_le_pow a M hM
  rw [Nat.add_mul]
  omega

theorem bBase {x C X Y d : Nat} (h : x ≤ C * X ^ d) (hXY : X ≤ Y) : x ≤ C * Y ^ d :=
  le_trans h (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hXY d))

theorem bitLen_min (a b : Nat) : bitLen (Nat.min a b) ≤ bitLen b :=
  bitLen_mono (Nat.min_le_right a b)

theorem brnLen {k : Nat} (base : (Fin k → Nat) → Nat)
    (step0 step1 : (Fin (k + 2) → Nat) → Nat)
    (bound : (Fin (k + 1) → Nat) → Nat)
    (u : Fin k → Nat) (L X : Nat) (hb : bitLen (base u) ≤ X)
    (hbd : ∀ w : Fin (k + 1) → Nat, maxBitLen w ≤ L → bitLen (bound w) ≤ X)
    (hu : maxBitLen u ≤ L) :
    ∀ y, bitLen y ≤ L → bitLen (evalBrnRec base step0 step1 bound u y) ≤ X := by
  intro y hy
  cases y with
  | zero => rw [evalBrnRec]; exact hb
  | succ y =>
    rw [evalBrnRec]
    refine le_trans (bitLen_min _ _) (hbd _ ?_)
    apply maxT_le
    intro i
    show bitLen (if h : i.1 < k then u ⟨i.1, h⟩ else y + 1) ≤ L
    split_ifs with h
    · exact le_trans (le_maxT (fun i => bitLen (u i)) ⟨i.1, h⟩) hu
    · exact hy


theorem brnTime {k : Nat} (base : (Fin k → Nat) → Nat)
    (step0 step1 : (Fin (k + 2) → Nat) → Nat)
    (bound : (Fin (k + 1) → Nat) → Nat)
    (tBase : (Fin k → Nat) → Nat)
    (tStep0 tStep1 : (Fin (k + 2) → Nat) → Nat)
    (tBound : (Fin (k + 1) → Nat) → Nat)
    (u : Fin k → Nat) (L S T0 Ts Tb : Nat) (hLS : L ≤ S) (hu : maxBitLen u ≤ L)
    (hT0 : tBase u ≤ T0)
    (hS0 : ∀ w : Fin (k + 2) → Nat, maxBitLen w ≤ S → tStep0 w ≤ Ts)
    (hS1 : ∀ w : Fin (k + 2) → Nat, maxBitLen w ≤ S → tStep1 w ≤ Ts)
    (hB : ∀ w : Fin (k + 1) → Nat, maxBitLen w ≤ L → tBound w + bitLen (bound w) + 1 ≤ Tb)
    (hprev : ∀ y, bitLen y ≤ L → bitLen (evalBrnRec base step0 step1 bound u y) ≤ S) :
    ∀ y, bitLen y ≤ L →
      evalBrnTime base step0 step1 bound tBase tStep0 tStep1 tBound u y ≤
        T0 + bitLen y * (Ts + Tb) := by
  intro y
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    intro hy
    cases y with
    | zero => rw [evalBrnTime]; omega
    | succ y =>
      rw [evalBrnTime]
      have hh : bitLen (y + 1) = bitLen ((y + 1) / 2) + 1 := bitLen_succ_half y
      have i1 := ih ((y + 1) / 2) (by omega) (by omega)
      have hst : maxBitLen (fun i : Fin (k + 2) =>
          if h : i.1 < k then u ⟨i.1, h⟩ else if i.1 = k then y + 1
          else evalBrnRec base step0 step1 bound u ((y + 1) / 2)) ≤ S := by
        apply maxT_le
        intro i
        show bitLen (if h : i.1 < k then u ⟨i.1, h⟩ else if i.1 = k then y + 1
          else evalBrnRec base step0 step1 bound u ((y + 1) / 2)) ≤ S
        split_ifs with h h'
        · exact le_trans (le_trans (le_maxT (fun i => bitLen (u i)) ⟨i.1, h⟩) hu) hLS
        · exact le_trans hy hLS
        · exact hprev _ (by omega)
      have hbd : maxBitLen (fun i : Fin (k + 1) =>
          if h : i.1 < k then u ⟨i.1, h⟩ else y + 1) ≤ L := by
        apply maxT_le
        intro i
        show bitLen (if h : i.1 < k then u ⟨i.1, h⟩ else y + 1) ≤ L
        split_ifs with h
        · exact le_trans (le_maxT (fun i => bitLen (u i)) ⟨i.1, h⟩) hu
        · exact hy
      have i2 := hB _ hbd
      have i3 : (if (y + 1) % 2 = 0 then tStep0 (fun i : Fin (k + 2) =>
          if h : i.1 < k then u ⟨i.1, h⟩ else if i.1 = k then y + 1
          else evalBrnRec base step0 step1 bound u ((y + 1) / 2)) else tStep1 (fun i : Fin (k + 2) =>
          if h : i.1 < k then u ⟨i.1, h⟩ else if i.1 = k then y + 1
          else evalBrnRec base step0 step1 bound u ((y + 1) / 2))) ≤ Ts := by
        split_ifs
        · exact hS0 _ hst
        · exact hS1 _ hst
      rw [hh, Nat.add_mul, one_mul]
      omega


theorem bFin {x K C M a b : Nat} (hM : 1 ≤ M) (h : x ≤ K * M ^ a) (hK : K ≤ C) (hab : a ≤ b) :
    x ≤ C * M ^ b := bK (bLift hM h hab) hK

theorem natMaxEq (a b : Nat) : Nat.max a b = max a b := rfl


theorem bounds : ∀ {k : Nat} (f : Cobham k), ∃ C : Nat, ∀ v : Fin k → Nat,
    bitLen (evalCobham f v) ≤ C * (maxBitLen v + 1) ^ lenDeg f ∧
    cobhamTime f v ≤ C * (maxBitLen v + 1) ^ timeDeg f := by
  intro k f
  induction f with
  | zero => exact ⟨1, fun v => by simp [evalCobham, cobhamTime, lenDeg, timeDeg, bitLen_zero]⟩
  | s0 =>
    refine ⟨2, fun v => ?_⟩
    have h0 : bitLen (v ⟨0, by decide⟩) ≤ maxBitLen v := le_maxT (fun i => bitLen (v i)) _
    have := bitLen_double (v ⟨0, by decide⟩)
    simp only [evalCobham, cobhamTime, lenDeg, timeDeg, pow_one]
    omega
  | s1 =>
    refine ⟨2, fun v => ?_⟩
    have h0 : bitLen (v ⟨0, by decide⟩) ≤ maxBitLen v := le_maxT (fun i => bitLen (v i)) _
    have := bitLen_odd (v ⟨0, by decide⟩)
    simp only [evalCobham, cobhamTime, lenDeg, timeDeg, pow_one]
    omega
  | proj i =>
    refine ⟨1, fun v => ?_⟩
    have h0 : bitLen (v i) ≤ maxBitLen v := le_maxT (fun i => bitLen (v i)) _
    simp only [evalCobham, cobhamTime, lenDeg, timeDeg, pow_one]
    omega
  | smash a b iha ihb =>
    obtain ⟨Ca, ha⟩ := iha
    obtain ⟨Cb, hb⟩ := ihb
    refine ⟨Ca * Cb + 1 + (Ca + Cb + (Ca + 1) * (Cb + 1)), fun v => ?_⟩
    obtain ⟨ha1, ha2⟩ := ha v
    obtain ⟨hb1, hb2⟩ := hb v
    have hM : 1 ≤ maxBitLen v + 1 := by omega
    simp only [evalCobham, cobhamTime, lenDeg, timeDeg, smashHF, natMaxEq]
    rw [bitLen_pow]
    constructor
    · exact bFin hM (bSucc hM (bMul ha1 hb1)) (Nat.le_add_right _ _) le_rfl
    · have e1 := bAdd hM ha2 hb2
      have e2 := bMul (bSucc hM ha1) (bSucc hM hb1)
      have e3 := bAdd hM e1 e2
      exact bFin hM e3 (Nat.le_add_left _ _) le_rfl
  | @comp k m g hs ihg ihs =>
    obtain ⟨Cg, hg⟩ := ihg
    choose Cs hCs using ihs
    have hCH : ∀ j, Cs j ≤ ∑ j, Cs j := fun j =>
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    refine ⟨Cg * ((∑ j, Cs j) + 1) ^ lenDeg g +
      (m * (∑ j, Cs j) + Cg * ((∑ j, Cs j) + 1) ^ timeDeg g), fun v => ?_⟩
    have hM : 1 ≤ maxBitLen v + 1 := by omega
    have hw : ∀ j, bitLen (evalCobham (hs j) v) ≤
        (∑ j, Cs j) * (maxBitLen v + 1) ^ maxNatTuple (fun j => lenDeg (hs j)) := fun j =>
      bFin hM (hCs j v).1 (hCH j) (le_maxT (fun j => lenDeg (hs j)) j)
    have hmw : maxBitLen (fun j => evalCobham (hs j) v) + 1 ≤
        ((∑ j, Cs j) + 1) * (maxBitLen v + 1) ^ maxNatTuple (fun j => lenDeg (hs j)) :=
      bSucc hM (maxT_le _ _ hw)
    obtain ⟨hg1, hg2⟩ := hg (fun j => evalCobham (hs j) v)
    simp only [evalCobham, cobhamTime, lenDeg, timeDeg, natMaxEq]
    constructor
    · have e1 := le_trans (bBase hg1 hmw) (Nat.mul_le_mul_left Cg (bPow (lenDeg g) le_rfl))
      rw [← mul_assoc] at e1
      exact bFin hM e1 (Nat.le_add_right _ _) (by rw [mul_comm])
    · have e1 := le_trans (bBase hg2 hmw) (Nat.mul_le_mul_left Cg (bPow (timeDeg g) le_rfl))
      rw [← mul_assoc] at e1
      have e2 : sumNatTuple (fun j => cobhamTime (hs j) v) ≤
          m * ((∑ j, Cs j) * (maxBitLen v + 1) ^ maxNatTuple (fun j => timeDeg (hs j))) :=
        sumT_le _ _ (fun j => bFin hM (hCs j v).2 (hCH j) (le_maxT (fun j => timeDeg (hs j)) j))
      rw [← mul_assoc] at e2
      have e3 := bAdd hM e2 e1
      exact bFin hM e3 (Nat.le_add_left _ _) (by rw [mul_comm (timeDeg g)])
  | @brn k base step0 step1 bound ihb ih0 ih1 ihd =>
    obtain ⟨Cb, hb⟩ := ihb
    obtain ⟨C0, h0⟩ := ih0
    obtain ⟨C1, h1⟩ := ih1
    obtain ⟨Cd, hd⟩ := ihd
    have Kdef : ∃ K, K = (C0 + C1) * (Cb + Cd + 2) ^ (max (timeDeg step0) (timeDeg step1)) +
        (2 * Cd + 1) := ⟨_, rfl⟩
    obtain ⟨K, hK⟩ := Kdef
    refine ⟨(Cb + Cd) + (Cb + K), fun v => ?_⟩
    have hM : 1 ≤ maxBitLen v + 1 := by omega
    have hu : maxBitLen (fun i : Fin k => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩) ≤ maxBitLen v :=
      maxT_le _ _ (fun i => le_maxT (fun i => bitLen (v i)) _)
    have hy : bitLen (v ⟨k, Nat.lt_succ_self k⟩) ≤ maxBitLen v :=
      le_maxT (fun i => bitLen (v i)) _
    have hbX : bitLen (evalCobham base (fun i : Fin k => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) ≤
        (Cb + Cd) * (maxBitLen v + 1) ^ (max (lenDeg base) (lenDeg bound)) :=
      bFin hM (bBase (hb _).1 (by omega)) (Nat.le_add_right _ _) (le_max_left _ _)
    have hbd : ∀ w : Fin (k + 1) → Nat, maxBitLen w ≤ maxBitLen v →
        bitLen (evalCobham bound w) ≤
          (Cb + Cd) * (maxBitLen v + 1) ^ (max (lenDeg base) (lenDeg bound)) := fun w hw =>
      bFin hM (bBase (hd w).1 (by omega)) (Nat.le_add_left _ _) (le_max_right _ _)
    have hlen := brnLen (evalCobham base) (evalCobham step0) (evalCobham step1)
      (evalCobham bound) _ _ _ hbX hbd hu
    have hMd : maxBitLen v + 1 ≤ 1 * (maxBitLen v + 1) ^
        (max 1 (max (lenDeg base) (lenDeg bound))) := by
      have := Nat.pow_le_pow_right hM (le_max_left 1 (max (lenDeg base) (lenDeg bound)))
      rw [pow_one] at this
      omega
    have hLS : maxBitLen v ≤ (Cb + Cd + 1) * (maxBitLen v + 1) ^
        (max 1 (max (lenDeg base) (lenDeg bound))) := by
      have := bK hMd (show 1 ≤ Cb + Cd + 1 by omega)
      omega
    have hprev : ∀ y, bitLen y ≤ maxBitLen v →
        bitLen (evalBrnRec (evalCobham base) (evalCobham step0) (evalCobham step1)
          (evalCobham bound) (fun i : Fin k => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩) y) ≤
        (Cb + Cd + 1) * (maxBitLen v + 1) ^ (max 1 (max (lenDeg base) (lenDeg bound))) :=
      fun y hy' => bFin hM (hlen y hy') (by omega) (le_max_right _ _)
    have hSb : ∀ w : Fin (k + 2) → Nat, maxBitLen w ≤ (Cb + Cd + 1) * (maxBitLen v + 1) ^
        (max 1 (max (lenDeg base) (lenDeg bound))) → maxBitLen w + 1 ≤
        (Cb + Cd + 2) * (maxBitLen v + 1) ^ (max 1 (max (lenDeg base) (lenDeg bound))) :=
      fun w hw => bSucc hM hw
    have hS0 : ∀ w : Fin (k + 2) → Nat, maxBitLen w ≤ (Cb + Cd + 1) * (maxBitLen v + 1) ^
        (max 1 (max (lenDeg base) (lenDeg bound))) → cobhamTime step0 w ≤
        ((C0 + C1) * (Cb + Cd + 2) ^ (max (timeDeg step0) (timeDeg step1))) *
          (maxBitLen v + 1) ^ ((max 1 (max (lenDeg base) (lenDeg bound))) *
            (max (timeDeg step0) (timeDeg step1))) := by
      intro w hw
      have e1 := bLift (by omega : 1 ≤ maxBitLen w + 1) (h0 w).2
        (le_max_left (timeDeg step0) (timeDeg step1))
      have e2 := le_trans (bBase e1 (hSb w hw)) (Nat.mul_le_mul_left C0 (bPow _ le_rfl))
      rw [← mul_assoc] at e2
      exact bK e2 (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    have hS1 : ∀ w : Fin (k + 2) → Nat, maxBitLen w ≤ (Cb + Cd + 1) * (maxBitLen v + 1) ^
        (max 1 (max (lenDeg base) (lenDeg bound))) → cobhamTime step1 w ≤
        ((C0 + C1) * (Cb + Cd + 2) ^ (max (timeDeg step0) (timeDeg step1))) *
          (maxBitLen v + 1) ^ ((max 1 (max (lenDeg base) (lenDeg bound))) *
            (max (timeDeg step0) (timeDeg step1))) := by
      intro w hw
      have e1 := bLift (by omega : 1 ≤ maxBitLen w + 1) (h1 w).2
        (le_max_right (timeDeg step0) (timeDeg step1))
      have e2 := le_trans (bBase e1 (hSb w hw)) (Nat.mul_le_mul_left C1 (bPow _ le_rfl))
      rw [← mul_assoc] at e2
      exact bK e2 (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
    have hB : ∀ w : Fin (k + 1) → Nat, maxBitLen w ≤ maxBitLen v →
        cobhamTime bound w + bitLen (evalCobham bound w) + 1 ≤
          (Cd + Cd + 1) * (maxBitLen v + 1) ^ (max (timeDeg bound) (max (lenDeg bound)
            ((max 1 (max (lenDeg base) (lenDeg bound))) *
              (max (timeDeg step0) (timeDeg step1))))) := by
      intro w hw
      have e1 := bBase (hd w).2 (show maxBitLen w + 1 ≤ maxBitLen v + 1 by omega)
      have e2 := bBase (hd w).1 (show maxBitLen w + 1 ≤ maxBitLen v + 1 by omega)
      have e3 := bAdd hM (bAdd hM e1 e2) (bOne (a := 0) hM)
      exact bFin hM e3 le_rfl (by omega)
    have hT0 := bBase (hb (fun i : Fin k => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩)).2
      (show _ ≤ maxBitLen v + 1 by omega)
    have ht := brnTime (evalCobham base) (evalCobham step0) (evalCobham step1)
      (evalCobham bound) (cobhamTime base) (cobhamTime step0) (cobhamTime step1)
      (cobhamTime bound) _ _ _ _ _ _ hLS hu hT0 hS0 hS1 hB hprev _ hy
    have hlev := bAdd hM (le_of_eq (Eq.refl (((C0 + C1) * (Cb + Cd + 2) ^
        (max (timeDeg step0) (timeDeg step1))) * (maxBitLen v + 1) ^
        ((max 1 (max (lenDeg base) (lenDeg bound))) * (max (timeDeg step0) (timeDeg step1))))))
      (le_of_eq (Eq.refl ((Cd + Cd + 1) * (maxBitLen v + 1) ^ (max (timeDeg bound)
        (max (lenDeg bound) ((max 1 (max (lenDeg base) (lenDeg bound))) *
          (max (timeDeg step0) (timeDeg step1))))))))
    have hlev2 := bFin hM hlev (show _ ≤ K by omega) (show _ ≤ max (timeDeg bound)
        (max (lenDeg bound) ((max 1 (max (lenDeg base) (lenDeg bound))) *
          (max (timeDeg step0) (timeDeg step1)))) by omega)
    have hlev3 := bMul (show bitLen (v ⟨k, Nat.lt_succ_self k⟩) ≤ 1 * (maxBitLen v + 1) ^ 1 by
      rw [pow_one]; omega) hlev2
    have hlev4 := bAdd hM (le_refl (Cb * (maxBitLen v + 1) ^ timeDeg base)) hlev3
    simp only [evalCobham, cobhamTime, lenDeg, timeDeg, natMaxEq]
    constructor
    · exact bFin hM (hlen _ hy) (Nat.le_add_right _ _) le_rfl
    · have fin := le_trans ht hlev4
      exact bFin hM fin (show Cb + 1 * K ≤ _ by omega) (by omega)


theorem maxBitLenOne (x : Nat) : maxBitLen (fun _ : Fin 1 => x) = bitLen x :=
  le_antisymm (maxT_le _ _ (fun _ => le_rfl)) (le_maxT (fun _ : Fin 1 => bitLen x) 0)

def Pd : Nat → Cobham 1
  | 0 => Cobham.proj 0
  | d + 1 => Cobham.smash (Pd d) (Cobham.proj 0)

theorem lenDeg_Pd : ∀ d, lenDeg (Pd d) = d + 1
  | 0 => rfl
  | d + 1 => by
    simp only [Pd, lenDeg, lenDeg_Pd d]

theorem eval_Pd (x : Nat) : ∀ d, bitLen x ^ (d + 1) ≤ bitLen (evalCobham (Pd d) (fun _ => x))
  | 0 => by simp [Pd, evalCobham]
  | d + 1 => by
    simp only [Pd, evalCobham, smashHF]
    rw [bitLen_pow, pow_succ]
    have := Nat.mul_le_mul_right (bitLen x) (eval_Pd x d)
    omega

theorem partThree (d : Nat) : ∃ P : Cobham 1, lenDeg P = d + 1 ∧
      ∀ f : Cobham 1, lenDeg f ≤ d →
        ∃ x : Nat, bitLen (evalCobham f (fun _ => x)) < bitLen (evalCobham P (fun _ => x)) := by
  refine ⟨Pd d, lenDeg_Pd d, fun f hf => ?_⟩
  obtain ⟨C, hC⟩ := bounds f
  refine ⟨2 ^ (C * 2 ^ d), ?_⟩
  have e1 := (hC (fun _ => 2 ^ (C * 2 ^ d))).1
  rw [maxBitLenOne, bitLen_pow] at e1
  have e2 := eval_Pd (2 ^ (C * 2 ^ d)) d
  rw [bitLen_pow] at e2
  have e3 : (C * 2 ^ d + 1 + 1) ^ lenDeg f ≤ (C * 2 ^ d + 1 + 1) ^ d :=
    Nat.pow_le_pow_right (by omega) hf
  have h1 : (C * 2 ^ d + 1 + 1) ^ d ≤ 2 ^ d * (C * 2 ^ d + 1) ^ d := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) d
  have h2 : 0 < (C * 2 ^ d + 1) ^ d := by positivity
  have h3 : C * (C * 2 ^ d + 1 + 1) ^ d < (C * 2 ^ d + 1) ^ (d + 1) := by
    calc C * (C * 2 ^ d + 1 + 1) ^ d ≤ C * (2 ^ d * (C * 2 ^ d + 1) ^ d) :=
          Nat.mul_le_mul_left _ h1
      _ = (C * 2 ^ d) * (C * 2 ^ d + 1) ^ d := by ring
      _ < (C * 2 ^ d + 1) * (C * 2 ^ d + 1) ^ d := Nat.mul_lt_mul_of_pos_right (by omega) h2
      _ = (C * 2 ^ d + 1) ^ (d + 1) := by ring
  have e4 := Nat.mul_le_mul_left C e3
  omega

theorem expBeat (C d : Nat) : ∃ n : Nat, C * (bitLen n + 1) ^ d < n + 1 := by
  refine ⟨2 ^ (2 ^ (2 * (bitLen C + 2 * d + 1))), ?_⟩
  rw [bitLen_pow]
  have hm := Nat.lt_two_pow_self (n := bitLen C + 2 * d + 1)
  have hj : (2 : Nat) ^ (2 * (bitLen C + 2 * d + 1)) =
      2 ^ (bitLen C + 2 * d + 1) * 2 ^ (bitLen C + 2 * d + 1) := by rw [two_mul, pow_add]
  have h4 : bitLen C + (2 * (bitLen C + 2 * d + 1) + 1) * d ≤
      2 ^ (2 * (bitLen C + 2 * d + 1)) := by
    rw [hj]
    have := Nat.mul_le_mul hm hm
    nlinarith
  have h1 : 2 ^ (2 * (bitLen C + 2 * d + 1)) + 1 + 1 ≤ 2 ^ (2 * (bitLen C + 2 * d + 1) + 1) := by
    rw [pow_succ]
    have : 2 ≤ 2 ^ (2 * (bitLen C + 2 * d + 1)) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h2 := Nat.pow_le_pow_left h1 d
  rw [← pow_mul] at h2
  have h3 := lt_pow_bitLen C
  have h5 : 0 < (2 ^ (2 * (bitLen C + 2 * d + 1)) + 1 + 1) ^ d := by positivity
  have h6 : C * (2 ^ (2 * (bitLen C + 2 * d + 1)) + 1 + 1) ^ d <
      2 ^ bitLen C * 2 ^ ((2 * (bitLen C + 2 * d + 1) + 1) * d) :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h3 h5) (Nat.mul_le_mul_left _ h2)
  rw [← pow_add] at h6
  have h7 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h4
  omega

theorem partFour : ¬ ∃ f : Cobham 1, ∀ n : Nat, evalCobham f (fun _ => n) = 2 ^ n := by
  rintro ⟨f, hf⟩
  obtain ⟨C, hC⟩ := bounds f
  obtain ⟨n, hn⟩ := expBeat C (lenDeg f)
  have := (hC (fun _ => n)).1
  rw [hf, bitLen_pow, maxBitLenOne] at this
  omega

end OMA.X186w7C

theorem OMA.solution : type_of% @OMA.S_mo_265546.main :=
  ⟨OMA.X186w7C.partOne, fun _ f => OMA.X186w7C.bounds f, OMA.X186w7C.partThree,
    OMA.X186w7C.partFour⟩
