import OMAReductions.R_oeis_a352298_R1
import Mathlib

/-! Step H1 of oeis-a352298.R1: for `2 ≤ n ≤ 60` an explicit `m` has exactly `n` representations
`m = p + q` with `3 ≤ p ≤ m / 2` and `p, q` prime. Primality below `14641` is decided by trial
division (`isP`), proved sound and complete; the count with the classical instance is rewritten
to the computable one (`Finset.filter_congr`) and checked by `decide +kernel`.
The trial-division checker and its soundness are adapted from the merged proof of
oeis-a124868.R1.H1 (Marcus Buffett); completeness is proved here. -/

namespace OMA.A352298H1

/-- Trial division by `d, d + 2, ...` while `d * d ≤ q`. -/
def trial (q : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d => if q < d * d then true else if q % d = 0 then false else trial q fuel (d + 2)

def primeB (q : ℕ) : Bool := 3 ≤ q && q % 2 != 0 && trial q 60 3

theorem trial_sound (q : ℕ) : ∀ fuel d, trial q fuel d = true → ∀ e, d ≤ e → e * e ≤ q →
    e % 2 = 1 → d % 2 = 1 → ¬ e ∣ q := by
  intro fuel
  induction fuel with
  | zero => intro d h; simp [trial] at h
  | succ fuel ih =>
    intro d h e hde hee he hd hdiv
    simp only [trial] at h
    split_ifs at h with h1 h2
    · have : d * d ≤ e * e := Nat.mul_le_mul hde hde
      omega
    · rcases Nat.eq_or_lt_of_le hde with h3 | h3
      · subst h3; exact h2 (Nat.mod_eq_zero_of_dvd hdiv)
      · exact ih (d + 2) h e (by omega) hee he (by omega) hdiv

theorem primeB_sound (q : ℕ) (h : primeB q = true) : q.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h3, hodd⟩, ht⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨by omega, ?_⟩
  intro m hm2 hms hdiv
  have hmm : m * m ≤ q := Nat.le_sqrt.mp hms
  rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
  · have : 2 ∣ q := dvd_trans (Nat.dvd_of_mod_eq_zero h0) hdiv
    omega
  · exact trial_sound q 60 3 ht m (by omega) hmm h1 rfl hdiv

theorem trial_complete (q : ℕ) : ∀ fuel d, (∀ e, d ≤ e → e * e ≤ q → ¬ e ∣ q) →
    q < (d + 2 * fuel) * (d + 2 * fuel) → trial q (fuel + 1) d = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro d _ hq
    rw [trial, if_pos (by simpa using hq)]
  | succ fuel ih =>
    intro d hnd hq
    rw [trial]
    split_ifs with h1 h2
    · rfl
    · exact absurd (Nat.dvd_of_mod_eq_zero h2) (hnd d le_rfl (by omega))
    · exact ih (d + 2) (fun e he hee => hnd e (by omega) hee) (by
        have : d + 2 + 2 * fuel = d + 2 * (fuel + 1) := by ring
        rw [this]; exact hq)

theorem primeB_complete (q : ℕ) (hq : q.Prime) (h3 : 3 ≤ q) (hb : q < 14641) : primeB q = true := by
  have hodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h | h
    · omega
    · exact h
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
  refine ⟨⟨h3, by omega⟩, ?_⟩
  refine trial_complete q 59 3 (fun e he hee hdiv => ?_) (by omega)
  rcases (Nat.dvd_prime hq).mp hdiv with h | h
  · omega
  · subst h; nlinarith

/-- Primality test below `14641`. -/
def isP (x : ℕ) : Bool := x == 2 || primeB x

theorem isP_iff (x : ℕ) (hx : x < 14641) : isP x = true ↔ x.Prime := by
  constructor
  · intro h
    simp only [isP, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h
    · exact Nat.prime_two
    · exact primeB_sound x h
  · intro h
    simp only [isP, Bool.or_eq_true, beq_iff_eq]
    rcases h.eq_two_or_odd with h2 | h2
    · exact Or.inl h2
    · right
      have : 3 ≤ x := by
        have := h.two_le
        rcases Nat.eq_or_lt_of_le this with e | e
        · subst e; simp at h2
        · omega
      exact primeB_complete x h this hx

/-- The computable count. -/
def cnt (m : ℕ) : ℕ := ((Finset.Icc 3 (m / 2)).filter (fun p => (isP p && isP (m - p)) = true)).card

theorem cnt_eq (m : ℕ) (hm : m < 14641) : OMA.S_oeis_a352298.oddPrimeWays m = cnt m := by
  unfold OMA.S_oeis_a352298.oddPrimeWays cnt
  congr 1
  apply Finset.filter_congr
  intro p hp
  have hpm : p ≤ m := by
    have := (Finset.mem_Icc.mp hp).2
    omega
  rw [Bool.and_eq_true, isP_iff p (by omega), isP_iff (m - p) (by omega)]

def certs : List ℕ := [10, 22, 34, 48, 60, 78, 84, 90, 114, 144, 120, 168, 180, 234, 246, 288, 240, 210, 324, 300, 360, 474, 330, 528, 576, 390, 462, 480, 420, 570, 510, 672, 792, 756, 876, 714, 798, 690, 1038, 630, 1008, 930, 780, 960, 870, 924, 900, 1134, 1434, 840, 990, 1302, 1080, 1230, 1518, 1050, 1140, 1386, 1290]

set_option maxHeartbeats 0 in
theorem blk : (List.range' 2 59).all (fun n => decide (certs.getD (n - 2) 0 < 14641) &&
    cnt (certs.getD (n - 2) 0) == n) = true := by
  decide +kernel

theorem step : OMA.R_oeis_a352298_R1.H1 := by
  intro n h1 h2
  have h := List.all_eq_true.mp blk n (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨certs.getD (n - 2) 0, by rw [cnt_eq _ h.1]; exact h.2⟩

end OMA.A352298H1

theorem OMA.solution : OMA.R_oeis_a352298_R1.H1 := OMA.A352298H1.step
