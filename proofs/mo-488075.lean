import OMAStatements.S_mo_488075
import Mathlib
-- Credit: @pankajarm

namespace OMA.X191B

open OMA.S_mo_488075

theorem D_add (r : Nat) (f g : KoszulChain r) (m : Vec Nat r) (S : Vec Bool r) :
    koszulD r (fun m S => f m S + g m S) m S = koszulD r f m S + koszulD r g m S := by
  induction r with
  | zero => cases m; cases S; simp [koszulD]
  | succ n ih =>
    cases m with
    | cons a m =>
      cases S with
      | cons b S =>
        cases b <;> cases a <;> simp only [koszulD, ih] <;> ring

theorem D_neg (r : Nat) (f : KoszulChain r) (m : Vec Nat r) (S : Vec Bool r) :
    koszulD r (fun m S => -f m S) m S = -koszulD r f m S := by
  induction r with
  | zero => cases m; cases S; simp [koszulD]
  | succ n ih =>
    cases m with
    | cons a m =>
      cases S with
      | cons b S =>
        cases b <;> cases a <;> simp only [koszulD, ih] <;> ring

theorem D_zero (r : Nat) (m : Vec Nat r) (S : Vec Bool r) :
    koszulD r (fun _ _ => 0) m S = 0 := by
  induction r with
  | zero => cases m; cases S; simp [koszulD]
  | succ n ih =>
    cases m with
    | cons a m =>
      cases S with
      | cons b S =>
        cases b <;> cases a <;> simp only [koszulD, ih] <;> ring

theorem H_zero (r : Nat) (m : Vec Nat r) (S : Vec Bool r) :
    koszulH r (fun _ _ => 0) m S = 0 := by
  induction r with
  | zero => cases m; cases S; simp [koszulH]
  | succ n ih =>
    cases m with
    | cons a m =>
      cases S with
      | cons b S =>
        cases b <;> cases a <;> simp only [koszulH, ih]

theorem DD (r : Nat) (f : KoszulChain r) (m : Vec Nat r) (S : Vec Bool r) :
    koszulD r (koszulD r f) m S = 0 := by
  induction r with
  | zero => cases m; cases S; simp [koszulD]
  | succ n ih =>
    cases m with
    | cons a m =>
      cases S with
      | cons b S =>
        cases b <;> cases a <;> simp only [koszulD, D_add, D_neg, ih, zero_add] <;> ring

theorem DH (r : Nat) (f : KoszulChain r) (m : Vec Nat r) (S : Vec Bool r) :
    koszulD r (koszulH r f) m S + koszulH r (koszulD r f) m S =
      if isZeroVec m && isFalseVec S then 0 else f m S := by
  induction r with
  | zero => cases m; cases S; simp [koszulD, koszulH, isZeroVec, isFalseVec]
  | succ n ih =>
    cases m with
    | cons a m =>
      cases S with
      | cons b S =>
        cases b <;> cases a <;>
          simp only [koszulD, koszulH, D_zero, ih, zero_add, isZeroVec, isFalseVec] <;>
          simp


theorem isZero_eq (r : Nat) (m : Vec Nat r) (h : isZeroVec m = true) : m = zeroVec r := by
  induction m with
  | nil => rfl
  | cons a m ih =>
    simp only [isZeroVec, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, ih h.2]; rfl

theorem isFalse_eq (r : Nat) (S : Vec Bool r) (h : isFalseVec S = true) : S = falseVec r := by
  induction S with
  | nil => rfl
  | cons b S ih =>
    simp only [isFalseVec, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [h.1, ih h.2]; rfl

theorem exactness (r : Nat) (f : KoszulChain r) (hd : ∀ m S, koszulD r f m S = 0)
    (h0 : f (zeroVec r) (falseVec r) = 0) : ∃ g : KoszulChain r, ∀ m S, koszulD r g m S = f m S := by
  refine ⟨koszulH r f, fun m S => ?_⟩
  have e := DH r f m S
  have hz : koszulD r f = fun _ _ => 0 := funext fun m => funext fun S => hd m S
  rw [hz, H_zero, add_zero] at e
  rw [e]
  split_ifs with hc
  · simp only [Bool.and_eq_true] at hc
    rw [isZero_eq r m hc.1, isFalse_eq r S hc.2, h0]
  · rfl

theorem D_supp (r : Nat) (w : Vec Nat r) (f : KoszulChain r) (m : Vec Nat r) (S : Vec Bool r)
    (h : koszulD r f m S ≠ 0) : ∃ m' S', f m' S' ≠ 0 ∧ popcount S' = popcount S + 1 ∧
      wtDeg w m' S' = wtDeg w m S := by
  induction r with
  | zero => cases m; cases S; simp [koszulD] at h
  | succ n ih =>
    cases w with
    | cons w0 ws =>
    cases m with
    | cons a m =>
    cases S with
    | cons b S =>
    cases b with
    | true =>
      simp only [koszulD, ne_eq, neg_eq_zero] at h
      obtain ⟨m', S', h1, h2, h3⟩ := ih ws _ m S h
      refine ⟨.cons a m', .cons true S', h1, ?_, ?_⟩
      · simp only [popcount, if_true]; omega
      · simp only [wtDeg, dotNat, dotBool, if_true] at h3 ⊢; omega
    | false =>
      cases a with
      | zero =>
        simp only [koszulD, zero_add] at h
        obtain ⟨m', S', h1, h2, h3⟩ := ih ws _ m S h
        refine ⟨.cons 0 m', .cons false S', h1, ?_, ?_⟩
        · simp only [popcount, Bool.false_eq_true, if_false]; omega
        · simp only [wtDeg, dotNat, dotBool, Bool.false_eq_true, if_false] at h3 ⊢; omega
      | succ a =>
        simp only [koszulD] at h
        by_cases h0 : f (.cons a m) (.cons true S) = 0
        · rw [h0, zero_add] at h
          obtain ⟨m', S', h1, h2, h3⟩ := ih ws _ m S h
          refine ⟨.cons (a + 1) m', .cons false S', h1, ?_, ?_⟩
          · simp only [popcount, Bool.false_eq_true, if_false]; omega
          · simp only [wtDeg, dotNat, dotBool, Bool.false_eq_true, if_false] at h3 ⊢; omega
        · refine ⟨.cons a m, .cons true S, h0, ?_, ?_⟩
          · simp only [popcount, Bool.false_eq_true, if_false, if_true]; omega
          · simp only [wtDeg, dotNat, dotBool, Bool.false_eq_true, if_false, if_true]; ring

theorem H_supp (r : Nat) (w : Vec Nat r) (f : KoszulChain r) (m : Vec Nat r) (S : Vec Bool r)
    (h : koszulH r f m S ≠ 0) : ∃ m' S', f m' S' ≠ 0 ∧ popcount S' + 1 = popcount S ∧
      wtDeg w m' S' = wtDeg w m S := by
  induction r with
  | zero => cases m; cases S; simp [koszulH] at h
  | succ n ih =>
    cases w with
    | cons w0 ws =>
    cases m with
    | cons a m =>
    cases S with
    | cons b S =>
    cases b with
    | true =>
      simp only [koszulH] at h
      refine ⟨.cons (a + 1) m, .cons false S, h, ?_, ?_⟩
      · simp only [popcount, Bool.false_eq_true, if_false, if_true]; omega
      · simp only [wtDeg, dotNat, dotBool, Bool.false_eq_true, if_false, if_true]; ring
    | false =>
      cases a with
      | zero =>
        simp only [koszulH] at h
        obtain ⟨m', S', h1, h2, h3⟩ := ih ws _ m S h
        refine ⟨.cons 0 m', .cons false S', h1, ?_, ?_⟩
        · simp only [popcount, Bool.false_eq_true, if_false]; omega
        · simp only [wtDeg, dotNat, dotBool, Bool.false_eq_true, if_false] at h3 ⊢; omega
      | succ a => simp [koszulH] at h

theorem homD (r : Nat) (w : Vec Nat r) (p q : Nat) (f : KoszulChain r)
    (hf : IsHomog w (p + 1) q f) : IsHomog w p q (koszulD r f) := by
  intro m S hne
  by_contra h
  obtain ⟨m', S', h1, h2, h3⟩ := D_supp r w f m S h
  have := mt (hf m' S') h1
  push Not at this
  omega

theorem homH (r : Nat) (w : Vec Nat r) (p q : Nat) (f : KoszulChain r)
    (hf : IsHomog w p q f) : IsHomog w (p + 1) q (koszulH r f) := by
  intro m S hne
  by_contra h
  obtain ⟨m', S', h1, h2, h3⟩ := H_supp r w f m S h
  have := mt (hf m' S') h1
  push Not at this
  omega


theorem sumInt_eq (n : Nat) (g : Nat → Int) : sumInt n g = ∑ k ∈ Finset.range (n + 1), g k := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih => rw [sumInt, ih, Finset.sum_range_succ _ (n + 1)]

theorem sumNat_eq (n : Nat) (g : Nat → Nat) : sumNat n g = ∑ k ∈ Finset.range (n + 1), g k := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih => rw [sumNat, ih, Finset.sum_range_succ _ (n + 1)]

theorem extRank_bigp {r : Nat} (w : Vec Nat r) (p q : Nat) (h : r < p) : extRank w p q = 0 := by
  induction w generalizing p q with
  | nil => simp [extRank]; omega
  | cons w0 ws ih =>
    simp only [extRank]
    rw [ih p q (by omega)]
    split_ifs with hc
    · rw [ih (p - 1) (q - w0) (by omega)]
    · rfl

theorem extRank_bigq {r : Nat} (w : Vec Nat r) (p q : Nat) (h : sumVec w < q) :
    extRank w p q = 0 := by
  induction w generalizing p q with
  | nil => simp [extRank]; simp [sumVec] at h; omega
  | cons w0 ws ih =>
    simp only [sumVec] at h
    simp only [extRank]
    rw [ih p q (by omega)]
    split_ifs with hc
    · rw [ih (p - 1) (q - w0) (by omega)]
    · rfl

theorem sgn_succ (i : Nat) :
    (if (i + 1) % 2 = 0 then (1 : Int) else -1) = -(if i % 2 = 0 then 1 else -1) := by
  split_ifs <;> omega

theorem euler (r : Nat) (w : Vec Nat r) (N : Nat) :
    extEuler w N = sumInt r (fun p => (if p % 2 = 0 then (1 : Int) else -1) * (extRank w p N : Int)) := by
  rw [sumInt_eq]
  induction w generalizing N with
  | nil => simp [extEuler, extRank]
  | @cons n w0 ws ih =>
    simp only [extEuler, extRank, Nat.cast_add, mul_add, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ (fun p => _ * ((extRank ws p N : Nat) : Int)), extRank_bigp ws _ _ (by omega),
      ← ih N, Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, add_zero, Nat.le_add_left, true_and,
      Nat.add_sub_cancel, sgn_succ]
    have : (1 ≤ 0 ∧ w0 ≤ N) = False := by simp
    simp only [this, if_false, Nat.cast_zero, mul_zero, add_zero]
    split_ifs with hw
    · rw [ih (N - w0)]
      simp [Finset.sum_neg_distrib, sub_eq_add_neg]
    · simp

theorem ones_diag (r : Nat) (p q : Nat) (h : p ≠ q) : extRank (onesVec r) p q = 0 := by
  induction r generalizing p q with
  | zero => simp [onesVec, extRank]; omega
  | succ n ih =>
    simp only [onesVec, extRank]
    rw [ih p q h]
    split_ifs with hc
    · rw [ih (p - 1) (q - 1) (by omega)]
    · rfl

theorem geTwo (r : Nat) (w : Vec Nat r) (h : AllGeTwo w) : polyRank w 1 = 0 ∧ extRank w 1 1 = 0 := by
  induction w with
  | nil => simp [polyRank, extRank]
  | cons w0 ws ih =>
    simp only [AllGeTwo] at h
    obtain ⟨h1, h2⟩ := ih h.2
    constructor
    · simp only [polyRank]
      rw [if_neg (by omega), Nat.div_eq_of_lt (by omega)]
      simpa [sumNat] using h1
    · simp only [extRank]
      rw [h2, if_neg (by omega)]

theorem total {r : Nat} (w : Vec Nat r) : ∀ P Q, r ≤ P → sumVec w ≤ Q →
    ∑ p ∈ Finset.range (P + 1), ∑ q ∈ Finset.range (Q + 1), extRank w p q = 2 ^ r := by
  induction w with
  | nil =>
    intro P Q _ _
    rw [Finset.sum_eq_single 0, Finset.sum_eq_single 0]
    · simp [extRank]
    · intro b _ hb; simp [extRank, hb]
    · simp
    · intro b _ hb
      apply Finset.sum_eq_zero
      intro q _; simp [extRank, hb]
    · simp
  | @cons n w0 ws ih =>
    intro P Q hP hQ
    simp only [sumVec] at hQ
    simp only [extRank, Finset.sum_add_distrib]
    rw [ih P Q (by omega) (by omega)]
    obtain ⟨P', rfl⟩ : ∃ P', P = P' + 1 := ⟨P - 1, by omega⟩
    rw [Finset.sum_range_succ']
    have hz : ∑ q ∈ Finset.range (Q + 1),
        (if 1 ≤ 0 ∧ w0 ≤ q then extRank ws (0 - 1) (q - w0) else 0) = 0 := by simp
    rw [hz, add_zero]
    have hs : ∀ i, ∑ q ∈ Finset.range (Q + 1),
        (if 1 ≤ i + 1 ∧ w0 ≤ q then extRank ws (i + 1 - 1) (q - w0) else 0) =
        ∑ x ∈ Finset.range (Q - w0 + 1), extRank ws i x := by
      intro i
      rw [show Q + 1 = w0 + (Q - w0 + 1) by omega, Finset.sum_range_add]
      rw [Finset.sum_eq_zero (fun q hq => by simp at hq; simp; omega), zero_add]
      apply Finset.sum_congr rfl
      intro x _
      simp
    simp only [hs]
    rw [ih P' (Q - w0) (by omega) (by omega)]
    ring

theorem total' (r : Nat) (w : Vec Nat r) :
    sumNat r (fun p => sumNat (sumVec w) (fun q => extRank w p q)) = 2 ^ r := by
  simp only [sumNat_eq]
  exact total w r (sumVec w) le_rfl le_rfl

open PowerSeries in
theorem E_cons {n : Nat} (w0 : Nat) (ws : Vec Nat n) :
    mk (extEuler (.cons w0 ws)) = (1 - X ^ w0) * mk (extEuler ws) := by
  ext N
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_mk, coeff_mk]
  simp only [extEuler, coeff_mk]

theorem sumNat_succ' (k : Nat) (g : Nat → Nat) : sumNat (k + 1) g = g 0 + sumNat k (fun j => g (j + 1)) := by
  rw [sumNat_eq, sumNat_eq, Finset.sum_range_succ']; ring

open PowerSeries in
theorem P_cons {n : Nat} (w0 : Nat) (ws : Vec Nat n) (hw : 0 < w0) :
    mk (fun k => (polyRank (.cons w0 ws) k : Int)) * (1 - X ^ w0) =
      mk (fun k => (polyRank ws k : Int)) := by
  ext N
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_mk, coeff_mk]
  simp only [polyRank, if_neg (show w0 ≠ 0 by omega)]
  split_ifs with h
  · rw [coeff_mk, Nat.div_eq_sub_div hw h, sumNat_succ']
    simp only [Nat.zero_mul, Nat.sub_zero, Nat.cast_add]
    have : (fun j => polyRank ws (N - (j + 1) * w0)) = (fun j => polyRank ws (N - w0 - j * w0)) := by
      funext j; congr 1; rw [Nat.succ_mul]; omega
    rw [this]; ring
  · rw [Nat.div_eq_of_lt (by omega)]
    simp [sumNat]

open PowerSeries in
theorem PE (r : Nat) (w : Vec Nat r) (hw : AllPos w) :
    mk (fun k => (polyRank w k : Int)) * mk (extEuler w) = 1 := by
  induction w with
  | nil =>
    have h1 : mk (fun k => (polyRank Vec.nil k : Int)) = 1 := by
      ext N; simp [polyRank, coeff_one]
    have h2 : mk (extEuler Vec.nil) = 1 := by
      ext N; simp [extEuler, coeff_one]
    rw [h1, h2, one_mul]
  | cons w0 ws ih =>
    simp only [AllPos] at hw
    rw [E_cons, ← mul_assoc, P_cons w0 ws hw.1, ih hw.2]

theorem hilb (r : Nat) (w : Vec Nat r) (hw : AllPos w) (N : Nat) :
    sumInt N (fun k => (polyRank w k : Int) * extEuler w (N - k)) = if N = 0 then 1 else 0 := by
  have := congrArg (PowerSeries.coeff N) (PE r w hw)
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i _ * PowerSeries.coeff j _)] at this
  simp only [PowerSeries.coeff_mk, Nat.succ_eq_add_one] at this
  rw [sumInt_eq, this]

theorem sol : type_of% @OMA.S_mo_488075.main := by
  refine ⟨⟨DD, DH, exactness, homD, homH⟩, ⟨euler, ones_diag, geTwo, total'⟩, hilb, ?_⟩
  refine ⟨⟨by decide, by decide, trivial⟩, ⟨by decide, by decide, trivial⟩, ?_⟩
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

end OMA.X191B

theorem OMA.solution : type_of% @OMA.S_mo_488075.main := OMA.X191B.sol
