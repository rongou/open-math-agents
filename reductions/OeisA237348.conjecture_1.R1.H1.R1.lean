import OMAReductions.R_OeisA237348_conjecture_1_R1

/-!
# From a fourth moment to uniform nested-prime representations

Credit: @Ethant35. On a whole block use two fixed sets of indices A and B.
The window length is 4^t. Outside at most 14^t exceptional starts, the first
set supplies 3^t hits per window. The second set supplies 2 * 14^t indices.
Thus averaging the representation counts over forward translations gives a
sum of at least 42^t. The error in removing the average is controlled by one
spectral estimate per block, independent of the point being represented.

The multiplier is zero at frequency zero. The estimate concerns a second
moment of a frequency convolution, or equivalently a fourth moment of the
error in physical space. It allows individual errors as large as 36^t.
All three estimates below are hypotheses, including the fixed-gap densities.
-/

namespace OMA.R_OeisA237348_conjecture_1_R1_H1_R1

open Finset ZMod AddChar

/-- Almost all short intervals contain enough ordinary prime indices. -/
def H1 : Prop := ∀ d : ℕ, 1 ≤ d → ∃ T : ℕ, ∀ t ≥ T,
  let p := fun j : ℕ => Nat.nth Nat.Prime (j - 1)
  ((Ico 1 (16 ^ (t+1))).filter fun x =>
    ((Ico x (x + 4^t)).filter fun k => IsPrimePow (p k + 2*d)).card < 3^t).card ≤ 14^t

/-- A global lower bound only for primes indexed by primes. -/
def H2 : Prop := ∀ d : ℕ, 1 ≤ d → ∃ T : ℕ, ∀ t ≥ T,
  let p := fun j : ℕ => Nat.nth Nat.Prime (j - 1)
  2 * 14^t ≤ ((Ico (4^t) (16^t)).filter fun m =>
    IsPrimePow (p (p m) + 2*d)).card

/-- A single mean square on each frequency group, with no chosen target sum. -/
def H3 : Prop := ∀ d : ℕ, 1 ≤ d → ∃ T : ℕ, ∀ t ≥ T,
  let p := fun j : ℕ => Nat.nth Nat.Prime (j - 1)
  let A := (Ico 1 (16 ^ (t+1))).filter fun k => IsPrimePow (p k + 2*d)
  let B := (Ico (4^t) (16^t)).filter fun m => IsPrimePow (p (p m) + 2*d)
  let M := 2 * 16 ^ (t+1)
  let F := fun r : ZMod M =>
    (∑ k ∈ A, stdAddChar ((k : ZMod M) * r)) * (∑ m ∈ B, stdAddChar ((m : ZMod M) * r)) *
    (∑ h ∈ range (4^t), (1 - stdAddChar (-((h : ZMod M) * r))))
  (∑ c : ZMod M, ‖∑ r : ZMod M, F r * F (c - r)‖ ^ 2) ≤
    (M : ℝ) ^ 3 * ((36 : ℝ) ^ t) ^ 4

-- Squaring a Fourier series converts its coefficients by additive convolution.
lemma wave_square {M : ℕ} [NeZero M] (F : ZMod M → ℂ) (u : ZMod M) :
    (∑ r, F r * stdAddChar (u * r)) ^ 2 =
    ∑ c, (∑ r, F r * F (c - r)) * stdAddChar (u * c) := by
  simp only [sq, sum_mul, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  refine Fintype.sum_equiv (Equiv.addRight r) _ _ (fun j => ?_)
  rw [show (Equiv.addRight r) j = j + r from rfl, add_sub_cancel_right, mul_add, map_add_eq_mul]
  ring

lemma wave_energy {M : ℕ} [NeZero M] (F : ZMod M → ℂ) (u : ZMod M) (b : ℕ)
    (hen : (∑ c : ZMod M, ‖∑ r, F r * F (c - r)‖ ^ 2) ≤
      (M : ℝ)^3 * (b : ℝ)^4) :
    ‖∑ r, F r * stdAddChar (u * r)‖ ≤ (M : ℝ) * b := by
  let G := fun c : ZMod M => ∑ r, F r * F (c - r)
  have h : ‖∑ r, F r * stdAddChar (u * r)‖ ^ 2 ≤ ∑ c, ‖G c‖ := by
    rw [← norm_pow, wave_square]
    exact norm_sum_le_of_le _ (fun c _ => by rw [norm_mul, AddChar.norm_apply, mul_one])
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : 4 ≠ 0)).mp
  calc
    _ = (‖∑ r, F r * stdAddChar (u * r)‖ ^ 2)^2 := by ring
    _ ≤ (∑ c, ‖G c‖)^2 := pow_le_pow_left₀ (by positivity) h _
    _ ≤ (M : ℝ) * ∑ c, ‖G c‖^2 := by
      simpa only [card_univ, ZMod.card] using
        (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun c => ‖G c‖))
    _ ≤ (M : ℝ) * ((M : ℝ)^3 * (b : ℝ)^4) :=
      mul_le_mul_of_nonneg_left hen (by positivity)
    _ = _ := by ring

lemma orthogonal {M : ℕ} [NeZero M] (x y : ℕ) (hx : x < M) (hy : y < M) :
    (∑ r : ZMod M, stdAddChar (((x : ZMod M) - (y : ZMod M)) * r)) =
    if x = y then (M : ℂ) else 0 := by
  by_cases he : x = y
  · simp [he, AddChar.map_zero_eq_one, ZMod.card]
  rw [if_neg he]
  have h : (x : ZMod M) - (y : ZMod M) ≠ 0 := by
    intro hz
    have hv := congrArg ZMod.val (sub_eq_zero.mp hz)
    rw [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] at hv
    exact he hv
  exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar M h)

lemma select_window (x n w : ℕ) (a : ℂ) :
    (∑ j ∈ range w, if x = n + j then a else 0) =
    if x ∈ Ico n (n+w) then a else 0 := by
  by_cases hx : n ≤ x
  · have hh (j : ℕ) : x = n + j ↔ x - n = j := by omega
    simp only [hh, sum_ite_eq, mem_range, mem_Ico]
    split_ifs <;> first | rfl | omega
  · have hh (j : ℕ) : x ≠ n + j := by omega
    simp [hh, mem_Ico, hx]

lemma kernel {M : ℕ} [NeZero M] (x n w : ℕ) (hx : x < M) (hw : n+w ≤ M) (hn : n < M) :
    (∑ r : ZMod M, stdAddChar ((x : ZMod M) * r) *
      (∑ j ∈ range w, (1 - stdAddChar (-((j : ZMod M) * r)))) * stdAddChar (-(n : ZMod M) * r)) =
    (M : ℂ) * ((w : ℂ) * (if x = n then 1 else 0 : ℂ) -
      (if x ∈ Ico n (n+w) then 1 else 0 : ℂ)) := by
  calc
    _ = ∑ r : ZMod M, ∑ j ∈ range w,
          (stdAddChar (((x : ZMod M) - (n : ZMod M)) * r) -
            stdAddChar (((x : ZMod M) - ↑(n+j)) * r)) := by
      refine sum_congr rfl fun r _ => ?_
      rw [mul_sum, sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sub, mul_one, sub_mul, ← map_add_eq_mul, ← map_add_eq_mul, ← map_add_eq_mul]
      congr 2 <;> push_cast <;> ring
    _ = ∑ j ∈ range w,
          ((if x = n then (M : ℂ) else 0) - (if x = n+j then (M : ℂ) else 0)) := by
      rw [sum_comm]
      refine sum_congr rfl fun j hj => ?_
      have hjw := mem_range.mp hj
      rw [sum_sub_distrib, orthogonal x n hx hn, orthogonal x (n+j) hx (by omega)]
    _ = _ := by
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, select_window]
      split_ifs <;> ring

lemma product_wave {M : ℕ} [NeZero M] (A B : Finset ℕ) (r : ZMod M) :
    (∑ k ∈ A, stdAddChar ((k : ZMod M) * r)) * (∑ m ∈ B, stdAddChar ((m : ZMod M) * r)) =
    ∑ m ∈ B, ∑ k ∈ A, stdAddChar (((k+m : ℕ) : ZMod M) * r) := by
  rw [mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [Nat.cast_add, add_mul, map_add_eq_mul]

set_option maxHeartbeats 400000 in
lemma wave_identity {M : ℕ} [NeZero M] (A B : Finset ℕ) (n w : ℕ)
    (hab : ∀ m ∈ B, ∀ k ∈ A, k+m < M) (hw : n+w ≤ M) (hn : n < M) :
    (∑ r : ZMod M, (∑ k ∈ A, stdAddChar ((k : ZMod M) * r)) *
      (∑ m ∈ B, stdAddChar ((m : ZMod M) * r)) *
      (∑ j ∈ range w, (1 - stdAddChar (-((j : ZMod M) * r)))) *
      stdAddChar (-(n : ZMod M) * r)) =
    (M : ℂ) * (((w * ∑ m ∈ B, (A.filter fun k => k + m = n).card : ℕ) : ℂ) -
      ((∑ m ∈ B, (A.filter fun k => k+m ∈ Ico n (n+w)).card : ℕ) : ℂ)) := by
  simp_rw [product_wave]
  simp only [sum_mul]
  rw [sum_comm]
  conv_rhs => rw [Nat.cast_mul, Nat.cast_sum, Nat.cast_sum, mul_sum, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro m hm
  rw [sum_comm]
  conv_rhs => rw [← sum_boole, ← sum_boole, mul_sum, ← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun k hk => kernel (k+m) n w (hab m hm k hk) hw hn

lemma drop_error (m a b e : ℕ) (hm : 0 < m)
    (h : ‖(m : ℂ) * ((a : ℂ) - (b : ℂ))‖ ≤ (m : ℝ) * (e : ℝ)) : b ≤ a+e := by
  rw [norm_mul, Complex.norm_natCast] at h
  have h' := le_of_mul_le_mul_left h (by exact_mod_cast hm : (0 : ℝ) < m)
  have hh : (b : ℝ) - (a : ℝ) ≤ (e : ℝ) := by
    rw [← neg_sub]
    have hl : -((a : ℂ) - (b : ℂ)).re ≤ ‖(a : ℂ) - (b : ℂ)‖ :=
      (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    simpa using hl.trans h'
  exact_mod_cast (show (b : ℝ) ≤ (a : ℝ) + (e : ℝ) by linarith)

lemma window_hits (P : ℕ → Prop) [DecidablePred P] (b w n m : ℕ)
    (hm : w ≤ m) (hmn : m < n) (hn : n < b) :
    (((Ico 1 b).filter P).filter (fun k => k+m ∈ Ico n (n+w))) =
      (Ico (n-m) (n-m+w)).filter P := by
  ext k
  simp only [mem_filter, mem_Ico]
  constructor
  · rintro ⟨⟨_, hp⟩, h⟩
    exact ⟨by omega, hp⟩
  · rintro ⟨h, hp⟩
    exact ⟨⟨by omega, hp⟩, by omega⟩

lemma many_hits (P : ℕ → Prop) [DecidablePred P] (B : Finset ℕ)
    (b w n a q : ℕ) (hb : ∀ m ∈ B, w ≤ m ∧ m < n) (hn : n < b)
    (hB : 2*q ≤ B.card)
    (hA : ((Ico 1 b).filter fun x => ((Ico x (x+w)).filter P).card < a).card ≤ q) :
    q*a ≤ ∑ m ∈ B, (((Ico 1 b).filter P).filter fun k => k+m ∈ Ico n (n+w)).card := by
  let f := fun m => (((Ico 1 b).filter P).filter fun k => k+m ∈ Ico n (n+w)).card
  let E := B.filter fun m => f m < a
  have he : E.card ≤ q := by
    apply le_trans _ hA
    apply card_le_card_of_injOn (fun m => n-m)
    · intro m hm
      obtain ⟨hmB, hf⟩ := mem_filter.mp hm
      obtain ⟨hwm, hmn⟩ := hb m hmB
      refine mem_filter.mpr ⟨mem_Ico.mpr (show 1 ≤ n-m ∧ n-m < b by omega), ?_⟩
      dsimp only [f] at hf
      rw [window_hits P b w n m hwm hmn hn] at hf
      exact hf
    · intro i hi j hj hij
      have hi' := (hb i (mem_filter.mp hi).1).2
      have hj' := (hb j (mem_filter.mp hj).1).2
      dsimp at hij
      omega
  have hg : q ≤ (B \ E).card := by
    have ht := card_sdiff_add_card_eq_card (show E ⊆ B from filter_subset _ _)
    omega
  calc
    q*a ≤ (B \ E).card * a := Nat.mul_le_mul_right a hg
    _ = ∑ _m ∈ B \ E, a := by simp
    _ ≤ ∑ m ∈ B \ E, f m := by
      apply sum_le_sum
      intro m hm
      obtain ⟨hmB, hmE⟩ := mem_sdiff.mp hm
      exact le_of_not_gt (fun hl => hmE (mem_filter.mpr ⟨hmB, hl⟩))
    _ ≤ ∑ m ∈ B, f m := sum_le_sum_of_subset (sdiff_subset)

lemma disjoint_count (A B S : Finset ℕ) (n : ℕ)
    (h : ∀ m ∈ B, ∀ k ∈ A, k+m = n → k ∈ S) :
    (∑ m ∈ B, (A.filter fun k => k+m = n).card) ≤ S.card := by
  let f := fun m => A.filter (fun k => k+m = n)
  have hd : (B : Set ℕ).PairwiseDisjoint f := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro k hki hkj
    have hi := (mem_filter.mp hki).2
    have hj := (mem_filter.mp hkj).2
    omega
  rw [← card_biUnion hd]
  apply card_le_card
  intro k hk
  obtain ⟨m, hm, hkm⟩ := mem_biUnion.mp hk
  exact h m hm k (mem_filter.mp hkm).1 (mem_filter.mp hkm).2

lemma growth (t : ℕ) (ht : 32 ≤ t) :
    4^t * (2 * ((8^t + 1) * (6*t + 1))) + 36^t < 14^t * 3^t := by
  have h : 4 * (6*t+1) * 32^t + 36^t < 42^t := by
    induction t, ht using Nat.le_induction with
    | base => norm_num
    | succ t ht ih =>
      rw [pow_succ, pow_succ, pow_succ]
      have hc : 4 * (6 * (t+1) + 1) * 32 ≤ 4 * (6*t+1) * 42 := by omega
      have hp := Nat.mul_le_mul_right (32^t) hc
      linarith [Nat.zero_le (36^t)]
  have h8 : 8^t + 1 ≤ 2*8^t := by
    have : 0 < 8^t := by positivity
    omega
  rw [← mul_pow]
  calc
    _ ≤ 4^t * (2 * (2*8^t * (6*t+1))) + 36^t := by gcongr
    _ = 4 * (6*t+1) * 32^t + 36^t := by rw [show 32 = 4*8 by rfl, mul_pow]; ring
    _ < _ := h

lemma unsmooth {M : ℕ} [NeZero M] (A B : Finset ℕ) (n w e : ℕ)
    (hab : ∀ m ∈ B, ∀ k ∈ A, k+m < M) (hw : n+w ≤ M) (hn : n < M)
    (he :
      let F := fun r : ZMod M =>
        (∑ k ∈ A, stdAddChar ((k : ZMod M) * r)) * (∑ m ∈ B, stdAddChar ((m : ZMod M) * r)) *
        (∑ j ∈ range w, (1 - stdAddChar (-((j : ZMod M) * r))))
      (∑ c : ZMod M, ‖∑ r, F r * F (c - r)‖ ^ 2) ≤ (M : ℝ)^3 * (e : ℝ)^4) :
    (∑ m ∈ B, (A.filter fun k => k+m ∈ Ico n (n+w)).card) ≤
    w * (∑ m ∈ B, (A.filter fun k => k+m = n).card) + e := by
  let F := fun r : ZMod M =>
    (∑ k ∈ A, stdAddChar ((k : ZMod M) * r)) * (∑ m ∈ B, stdAddChar ((m : ZMod M) * r)) *
    (∑ j ∈ range w, (1 - stdAddChar (-((j : ZMod M) * r))))
  have uh := wave_energy F (-(n : ZMod M)) e he
  dsimp only [F] at uh
  rw [wave_identity A B n w hab hw hn] at uh
  exact drop_error M _ _ e (NeZero.pos _) uh

theorem main : H1 → H2 → H3 → OMA.R_OeisA237348_conjecture_1_R1.H1 := by
  intro first nested energy d hd
  obtain ⟨T₁, h₁⟩ := first d hd
  obtain ⟨T₂, h₂⟩ := nested d hd
  obtain ⟨T₃, h₃⟩ := energy d hd
  refine ⟨T₁ + T₂ + T₃ + 32, ?_⟩
  intro t ht n hn hn'
  let p := fun j : ℕ => Nat.nth Nat.Prime (j - 1)
  let P := fun k => IsPrimePow (p k + 2*d)
  let Q := fun m => IsPrimePow (p (p m) + 2*d)
  let A := (Ico 1 (16 ^ (t+1))).filter P
  let B := (Ico (4^t) (16^t)).filter Q
  let M := 2 * 16 ^ (t+1)
  have hb (m : ℕ) (hm : m ∈ B) : 4^t ≤ m ∧ m < n := by
    obtain ⟨hl, hu⟩ := mem_Ico.mp (mem_filter.mp hm).1
    exact ⟨hl, lt_of_lt_of_le hu hn⟩
  have hab : ∀ m ∈ B, ∀ k ∈ A, k+m < M := by
    intro m hm k hk
    have hk' := (mem_Ico.mp (mem_filter.mp hk).1).2
    have hm' := (hb m hm).2
    dsimp only [M]
    omega
  have hp : 4^t ≤ 16^t := Nat.pow_le_pow_left (by decide) _
  have hw : n + 4^t ≤ M := by dsimp only [M]; omega
  have hnm : n < M := by dsimp only [M]; omega
  have lower := many_hits P B (16^(t+1)) (4^t) n (3^t) (14^t) hb hn'
    (h₂ t (by omega)) (h₁ t (by omega))
  have upper := unsmooth A B n (4^t) (36^t) hab hw hnm (by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact h₃ t (by omega))
  let S := (Ico 1 n).filter fun k => P k ∧ Q (n-k)
  have inject := disjoint_count A B S n (by
    intro m hm k hk hkm
    have hk' := (mem_Ico.mp (mem_filter.mp hk).1).1
    have hm' := (hb m hm).1
    have hpos : 0 < 4^t := by positivity
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hk', by omega⟩, (mem_filter.mp hk).2, ?_⟩
    rw [show n-k = m by omega]
    exact (mem_filter.mp hm).2)
  have endpt := (growth t (by omega)).trans_le ((lower.trans upper).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ inject) _))
  exact lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right endpt) (Nat.zero_le _)

end OMA.R_OeisA237348_conjecture_1_R1_H1_R1
