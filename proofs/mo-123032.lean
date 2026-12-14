import OMAStatements.S_mo_123032
import Mathlib

open OMA.S_mo_123032

namespace OMA.P_mo_123032

lemma above (n k d : Nat) (h : n < k) : qBinom n k d = 0 := by
  induction n generalizing k d with
  | zero => cases k <;> simp_all [qBinom]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [qBinom, ih (k + 1) d (by omega)]
      split <;> simp [ih k _ (by omega)]

def Q (n : Nat) (k e : Int) : Int :=
  if 0 ≤ k ∧ 0 ≤ e then qBinom n k.toNat e.toNat else 0

lemma qabove (n : Nat) (k e : Int) (h : (n : Int) < k) : Q n k e = 0 := by
  unfold Q
  split
  · exact above _ _ _ (by omega)
  · rfl

lemma qzero (n : Nat) (e : Int) : Q n 0 e = if e = 0 then 1 else 0 := by
  unfold Q
  by_cases h : 0 ≤ e
  · have he : e.toNat = 0 ↔ e = 0 := by omega
    simp [h, qBinom, he]
  · simp [h, show e ≠ 0 by omega]

lemma high (n : Nat) (k e : Int) :
    Q (n + 1) k e = Q n k e + Q n (k - 1) (e - ((n : Int) + 1 - k)) := by
  by_cases hk : k < 0
  · simp only [Q, show ¬ 0 ≤ k by omega, show ¬ 0 ≤ k - 1 by omega, false_and, if_false, add_zero]
  by_cases hz : k = 0
  · subst k
    rw [qzero, qzero]
    have hn : ¬ (0 : Int) ≤ 0 - 1 := by omega
    simp only [Q, hn, false_and, if_false, add_zero]
  by_cases hout : (n : Int) + 1 < k
  · rw [qabove (n + 1) k _ (by omega), qabove n k _ (by omega),
        qabove n (k - 1) _ (by omega)]
    rfl
  by_cases he : e < 0
  · simp only [Q, show ¬ 0 ≤ e by omega, show ¬ 0 ≤ e - ((n : Int) + 1 - k) by omega, and_false, if_false, add_zero]
  let j : Nat := (k - 1).toNat
  have hj : k.toNat = j + 1 := by dsimp [j]; omega
  have hs : ((n : Int) + 1 - k) = ((n - j : Nat) : Int) := by dsimp [j]; omega
  simp only [Q, show 0 ≤ k by omega, show 0 ≤ k - 1 by omega, show 0 ≤ e by omega,
    true_and, if_true, hj, ← show j = (k - 1).toNat by rfl, hs, qBinom]
  have hc : n - j ≤ e.toNat ↔ 0 ≤ e - (↑(n - j) : Int) := by omega
  by_cases hd : n - j ≤ e.toNat
  · simp only [if_pos hd, if_pos (hc.mp hd)]
    congr 2
    omega
  · simp only [if_neg hd, if_neg (fun h => hd (hc.mpr h))]

lemma low (n : Nat) (k e : Int) :
    Q (n + 1) k e = Q n (k - 1) e + Q n k (e - k) := by
  induction n generalizing k e with
  | zero =>
    rw [high]
    by_cases h0 : k = 0
    · subst k
      simp [qzero, Q]
    by_cases h1 : k = 1
    · subst k
      simp [qzero, qabove 0 1 _ (by omega)]
    by_cases hn : k < 0
    · simp only [Q, show ¬ 0 ≤ k by omega, show ¬ 0 ≤ k - 1 by omega, false_and, if_false]
    · rw [qabove 0 k _ (by omega), qabove 0 (k - 1) _ (by omega),
          qabove 0 (k - 1) _ (by omega), qabove 0 k _ (by omega)]
  | succ n ih =>
    rw [high, ih k e, ih (k - 1), high n (k - 1), high n k]
    push_cast
    have h₁ : e - (↑n + 1 + 1 - k) = e - (↑n + 1 - (k - 1)) := by ring
    have h₂ : e - (↑n + 1 + 1 - k) - (k - 1) = e - k - (↑n + 1 - k) := by ring
    rw [h₂, h₁]
    ring

def T (m : Int) : Int := diracVacuumEnergy m

lemma energy (m : Int) : 2 * T m = m * (m - 1) := by
  have hp (n : Nat) : 2 * (particleEnergySum n : Int) = (n : Int) * (n - 1) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [particleEnergySum, Nat.cast_add, Nat.cast_succ]
      linear_combination ih
  have hh (n : Nat) : 2 * (holeEnergySum n : Int) = (n : Int) * (n + 1) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [holeEnergySum, Nat.cast_add, Nat.cast_succ]
      linear_combination ih
  unfold T diracVacuumEnergy
  split
  · simpa [Int.toNat_of_nonneg ‹0 ≤ m›] using hp m.toNat
  · have hm : 0 ≤ -m := by omega
    have h := hh (-m).toNat
    rw [Int.toNat_of_nonneg hm] at h
    linear_combination h

lemma tri (m : Int) : (triEnergy m : Int) = T m := by
  have h := energy m
  unfold triEnergy
  have hh : m * (m - 1) / 2 = T m := by omega
  rw [hh]
  simp [T]

lemma delta (m : Int) : T (m + 1) = T m + m := by
  linarith only [show 2 * T (m + 1) = m * (m - 1) + 2 * m by
    rw [energy]; ring, energy m]

lemma signNext (m : Int) : paritySign (m + 1) = -paritySign m := by
  unfold paritySign
  by_cases h : m % 2 = 0 <;> simp [h, show (m + 1) % 2 = 0 ↔ m % 2 ≠ 0 by omega]

def F (a n : Nat) (m e : Int) : Int :=
  paritySign m * Q n (a + m) (e - T m)

lemma fneg (a n : Nat) (m e : Int) (h : e < 0) : F a n m e = 0 := by
  have ht : 0 ≤ T m := by simp [T]
  simp only [F, Q, show ¬ 0 ≤ e - T m by omega, and_false, if_false, mul_zero]

lemma pushHigh (a n : Nat) (m e : Int) :
    F a (n + 1) m e = F a n m e - F a n (m - 1) (e - ((n : Int) - a)) := by
  have ht := delta (m - 1)
  have hs := signNext (m - 1)
  rw [show m - 1 + 1 = m by omega] at ht hs
  unfold F
  rw [high, hs]
  rw [show (a : Int) + m - 1 = ↑a + (m - 1) by ring,
      show e - T m - (↑n + 1 - (↑a + m)) = e - (↑n - ↑a) - T (m - 1) by omega]
  ring

lemma pushLow (a n : Nat) (m e : Int) :
    F (a + 1) (n + 1) m e = F a n m e - F a n (m + 1) (e - (↑a + 1)) := by
  unfold F
  push_cast
  rw [low, delta, signNext]
  rw [show (a : Int) + 1 + m - 1 = ↑a + m by ring,
      show (a : Int) + 1 + m = ↑a + (m + 1) by ring,
      show e - T m - (↑a + (m + 1)) = e - (↑a + 1) - (T m + m) by ring]
  ring

lemma truncSub (a n b : Nat) (m : Int) (d : Nat) :
    (if b ≤ d then F a n m (↑(d - b : Nat)) else 0) = F a n m (d - (b : Int)) := by
  split
  · congr 1
    omega
  · exact (fneg _ _ _ _ (by omega)).symm

lemma fermion (N : Nat) (m : Int) (d : Nat) : fermionProd N m d = F N (2 * N) m d := by
  induction N generalizing m d with
  | zero =>
    simp only [fermionProd, F, Nat.mul_zero, Nat.cast_zero, zero_add]
    by_cases h : m = 0
    · subst m
      simp [paritySign, T, diracVacuumEnergy, particleEnergySum, qzero]
    · by_cases hm : m < 0
      · simp [h, Q, show ¬ 0 ≤ m by omega]
      · simp [h, qabove 0 m _ (by omega)]
  | succ N ih =>
    have hp (m : Int) (d : Nat) :
        mulOneMinusUQ N (fermionProd N) m d = F N (2 * N + 1) m d := by
      simp only [mulOneMinusUQ, ih, truncSub, pushHigh]
      push_cast
      congr 2
      omega
    simp only [fermionProd, mulOneMinusUInvQ, hp, truncSub]
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, pushLow]
    push_cast
    rfl

lemma orbit (w : List AffineGen) :
    (applyWord w (0, 0)).2 = T (applyWord w (0, 0)).1 ∧
    coxeterSign w = paritySign (applyWord w (0, 0)).1 := by
  induction w with
  | nil => exact ⟨rfl, rfl⟩
  | cons g w ih =>
    simp only [applyWord]
    generalize applyWord w (0, 0) = p at ih ⊢
    obtain ⟨m, e⟩ := p
    change e = T m ∧ coxeterSign w = paritySign m at ih
    have hsign (x : Int) (hx : x % 2 = 0 ↔ m % 2 ≠ 0) :
        coxeterSign (g :: w) = paritySign x := by
      unfold coxeterSign paritySign at *
      simp only [List.length_cons]
      by_cases h : m % 2 = 0 <;> by_cases hw : w.length % 2 = 0 <;>
        simp [hx, h, hw, show (w.length + 1) % 2 = 0 ↔ w.length % 2 ≠ 0 by omega] at *
    cases g
    · change e + 2 * m + 1 = T (-1 - m) ∧ _
      refine ⟨?_, hsign (-1 - m) (by omega)⟩
      linarith only [ih.1, energy m, show 2 * T (-1 - m) = m * (m - 1) + 4*m+2 by
        rw [energy]; ring]
    · change e = T (1 - m) ∧ _
      refine ⟨?_, hsign (1 - m) (by omega)⟩
      linarith only [ih.1, energy m, show 2 * T (1 - m) = m * (m - 1) by
        rw [energy]; ring]

lemma reach (n : Nat) :
    (∃ w : List AffineGen, w.length = n ∧ (applyWord w (0, 0)).1 = (n : Int)) ∧
    (∃ w : List AffineGen, w.length = n ∧ (applyWord w (0, 0)).1 = -(n : Int)) := by
  induction n with
  | zero => exact ⟨⟨[], rfl, rfl⟩, ⟨[], rfl, rfl⟩⟩
  | succ n ih =>
    obtain ⟨⟨u, hu, pu⟩, ⟨v, hv, pv⟩⟩ := ih
    refine ⟨⟨.s1 :: v, by simp [hv], ?_⟩, ⟨.s0 :: u, by simp [hu], ?_⟩⟩
    · change 1 - (applyWord v (0, 0)).1 = _
      omega
    · change -1 - (applyWord u (0, 0)).1 = _
      omega

lemma stable (N : Nat) (m e : Int) (h : e + (m.natAbs : Int) ≤ N) :
    Q (2 * (N + 1)) (N + 1 + m) e = Q (2 * N) (N + m) e := by
  rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, low]
  have hz : Q (2 * N + 1) (↑N + 1 + m) (e - (↑N + 1 + m)) = 0 := by
    have hh : ¬ 0 ≤ e - (↑N + 1 + m) := by omega
    simp only [Q, hh, and_false, if_false]
  rw [hz, add_zero, show (N : Int) + 1 + m - 1 = ↑N + m by ring, high]
  have hy : Q (2 * N) (↑N + m - 1) (e - (↑(2 * N) + 1 - (↑N + m))) = 0 := by
    have hh : ¬ 0 ≤ e - (↑(2 * N) + 1 - (↑N + m)) := by push_cast; omega
    simp only [Q, hh, and_false, if_false]
  rw [hy, add_zero]

end OMA.P_mo_123032

open OMA.P_mo_123032

theorem OMA.solution : type_of% @OMA.S_mo_123032.main := by
  refine ⟨?_, ?_, ⟨?_, orbit, ?_⟩, ?_⟩
  · intro N m d
    rw [fermion]
    have ht : T m = (triEnergy m : Int) := (tri m).symm
    unfold F
    split
    · rename_i h
      have he : 0 ≤ (d : Int) - T m := by omega
      have hk : 0 ≤ (N : Int) + m := by omega
      have hd : ((d : Int) - T m).toNat = d - triEnergy m := by omega
      simp only [Q, hk, he, and_self, if_true, hd]
    · rename_i h
      by_cases hout : (N : Int) < m
      · rw [qabove _ _ _ (by omega), mul_zero]
      · have hh : ¬ (0 ≤ (N : Int) + m ∧ 0 ≤ (d : Int) - T m) := by omega
        simp only [Q, if_neg hh, mul_zero]
  · intro m
    have h : (diracVacuumEnergy m : Int) = (triEnergy m : Int) := (tri m).symm
    exact ⟨by exact_mod_cast h, energy m⟩
  · rintro g ⟨m, e⟩
    cases g <;> simp [applyGen] <;> omega
  · intro m
    have h : ∃ w : List AffineGen, w.length = m.natAbs ∧ (applyWord w (0, 0)).1 = m := by
      rcases reach m.natAbs with ⟨⟨u, hu, pu⟩, ⟨v, hv, pv⟩⟩
      by_cases hm : 0 ≤ m
      · exact ⟨u, hu, by omega⟩
      · exact ⟨v, hv, by omega⟩
    obtain ⟨w, hw, hm⟩ := h
    have hv := orbit w
    refine ⟨w, hw, Prod.ext hm ?_, ?_⟩
    · simpa [hm, T] using hv.1
    · simpa [hm] using hv.2
  · intro N m d hl hr
    constructor
    · intro h
      have hs := stable N m d (by omega)
      simpa [Q, show 0 ≤ (N : Int) + m by omega,
        show 0 ≤ (N : Int) + 1 + m by omega] using hs
    · intro ht h
      rw [fermion, fermion]
      unfold F
      push_cast
      rw [show (N : Int) + 1 + m = ↑N + 1 + m by rfl,
          stable N m (d - T m) (by have := tri m; omega)]
