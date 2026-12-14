import OMAReductions.R_mo_181683_R2
import Mathlib

/-! Finite certificate for the window `1 ≤ h ≤ 2048`.
For `h ≥ 3` the number `x = 2 d + h` divides `h^4 - 16 = (h - 2) (h + 2) (h^2 + 4)`, so it is a
product `a b w c` of divisors of `h - 2`, `h + 2` and of the two-power and odd parts of
`h^2 + 4`. Trial division up to the square root lists all such divisors, and the kernel checks
every product (in sixteen chunks): either `3 d + h` does not divide `h^4 - 81`, or the quartic
divisibility fails. The cases `h = 1` and `h = 2` have at most twenty values of `d` each. -/

namespace OMA.Helpers.MO181683

/-- Divisors `t` and `n / t` of `n` for `t` from the start up to the square root (fuel `f`),
stepping by `s`. -/
def dlA (n s : ℕ) (f : ℕ) : ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
    (fun _ ih t => cond (Nat.blt n (t * t)) []
      (cond (Nat.beq (n % t) 0) (t :: (n / t) :: ih (t + s)) (ih (t + s)))) f

theorem dlA_succ (n s f t : ℕ) : dlA n s (f + 1) t = cond (Nat.blt n (t * t)) []
      (cond (Nat.beq (n % t) 0) (t :: (n / t) :: dlA n s f (t + s)) (dlA n s f (t + s))) := rfl

theorem dlA_complete (n s : ℕ) (_hs : 0 < s) : ∀ f t m, t ≤ m → m % s = t % s → m * m ≤ n →
    m < t + s * f → m ∣ n → m ∈ dlA n s f t ∧ n / m ∈ dlA n s f t := by
  intro f
  induction f with
  | zero => intro t m h1 _ h2 h3 h4; simp at h3; omega
  | succ f ih =>
    intro t m h1 hmod h2 h3 h4
    rw [dlA_succ]
    have ht : Nat.blt n (t * t) = false := by
      have : t * t ≤ m * m := Nat.mul_le_mul h1 h1
      rw [Bool.eq_false_iff]
      intro hb
      simp only [Nat.blt_eq] at hb
      omega
    rw [ht, cond_false]
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · have h0 : Nat.beq (n % t) 0 = true := by
        rw [Nat.mod_eq_zero_of_dvd h4]
        rfl
      rw [h0, cond_true]
      simp
    · have hts : t + s ≤ m := by
        have h5 : (m - t) % s = 0 := by
          have := Nat.sub_mod_eq_zero_of_mod_eq hmod
          exact this
        have h6 : 0 < m - t := by omega
        have h7 : s ≤ m - t := Nat.le_of_dvd h6 (Nat.dvd_of_mod_eq_zero h5)
        omega
      have hih := ih (t + s) m hts (by rw [Nat.add_mod_right]; exact hmod) h2
        (by rw [Nat.mul_succ] at h3; omega) h4
      cases Nat.beq (n % t) 0
      · simpa using hih
      · simp [hih]

/-- A list containing every divisor of `n > 0` (trial division by every `t`). -/
def dl (n : ℕ) : List ℕ := dlA n 1 (n + 1) 1

/-- A list containing every divisor of an odd `n` (trial division by odd `t`). -/
def dlO (n : ℕ) : List ℕ := dlA n 2 (n + 1) 1

theorem mem_dlA_gen (n s : ℕ) (hs : 0 < s) (hn : 0 < n) (x : ℕ) (hx : x ∣ n)
    (hpar : ∀ y, y ∣ n → y % s = 1 % s) : x ∈ dlA n s (n + 1) 1 := by
  have hx0 : 0 < x := Nat.pos_of_dvd_of_pos hx hn
  have hq : x * (n / x) = n := Nat.mul_div_cancel' hx
  have hq0 : 0 < n / x := Nat.div_pos (Nat.le_of_dvd hn hx) hx0
  have hqd : n / x ∣ n := Nat.div_dvd_of_dvd hx
  have hxn := Nat.le_of_dvd hn hx
  have hqn := Nat.div_le_self n x
  have hbig : ∀ m, m ≤ n → m < 1 + s * (n + 1) := by
    intro m hm
    have : n + 1 ≤ s * (n + 1) := Nat.le_mul_of_pos_left _ hs
    omega
  rcases le_total x (n / x) with hle | hle
  · have hmm : x * x ≤ n := by
      calc x * x ≤ x * (n / x) := Nat.mul_le_mul_left _ hle
        _ = n := hq
    exact (dlA_complete n s hs (n + 1) 1 x (by omega) (hpar x hx) hmm (hbig x hxn) hx).1
  · have hmm : (n / x) * (n / x) ≤ n := by
      calc (n / x) * (n / x) ≤ x * (n / x) := Nat.mul_le_mul_right _ hle
        _ = n := hq
    have h2 := (dlA_complete n s hs (n + 1) 1 (n / x) (by omega) (hpar _ hqd) hmm
      (hbig _ hqn) hqd).2
    rwa [Nat.div_div_self hx (by omega)] at h2

theorem mem_dl {n x : ℕ} (hn : 0 < n) (hx : x ∣ n) : x ∈ dl n :=
  mem_dlA_gen n 1 one_pos hn x hx (fun y _ => by simp [Nat.mod_one])

theorem mem_dlO {n x : ℕ} (hn : 0 < n) (hodd : n % 2 = 1) (hx : x ∣ n) : x ∈ dlO n :=
  mem_dlA_gen n 2 two_pos hn x hx (fun y hy => by
    rcases Nat.mod_two_eq_zero_or_one y with h | h
    · exfalso
      have : 2 ∣ n := (Nat.dvd_of_mod_eq_zero h).trans hy
      omega
    · simpa using h)

/-- The power of two in `h ^ 2 + 4`. -/
def Bpow (h : ℕ) : ℕ := if h % 2 = 1 then 1 else if h % 4 = 2 then 8 else 4

/-- The odd part of `h ^ 2 + 4`. -/
def Bodd (h : ℕ) : ℕ := (h ^ 2 + 4) / Bpow h

theorem B_spec (h : ℕ) : Bpow h * Bodd h = h ^ 2 + 4 ∧ Bodd h % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one h with he | ho
  · rcases (by omega : h % 4 = 0 ∨ h % 4 = 2) with h0 | h2
    · have hp : Bpow h = 4 := by
        unfold Bpow; rw [if_neg (by omega), if_neg (by omega)]
      obtain ⟨j, rfl⟩ : ∃ j, h = 4 * j := ⟨h / 4, by omega⟩
      have e : (4 * j) ^ 2 + 4 = 4 * (4 * j ^ 2 + 1) := by ring
      have hb : Bodd (4 * j) = 4 * j ^ 2 + 1 := by
        unfold Bodd; rw [hp, e, Nat.mul_div_cancel_left _ (by norm_num)]
      rw [hp, hb, e]
      omega
    · have hp : Bpow h = 8 := by
        unfold Bpow; rw [if_neg (by omega), if_pos h2]
      obtain ⟨j, rfl⟩ : ∃ j, h = 4 * j + 2 := ⟨h / 4, by omega⟩
      have e : (4 * j + 2) ^ 2 + 4 = 8 * (2 * j ^ 2 + 2 * j + 1) := by ring
      have hb : Bodd (4 * j + 2) = 2 * j ^ 2 + 2 * j + 1 := by
        unfold Bodd; rw [hp, e, Nat.mul_div_cancel_left _ (by norm_num)]
      rw [hp, hb, e]
      omega
  · have hp : Bpow h = 1 := by
      unfold Bpow; rw [if_pos ho]
    have hb : Bodd h = h ^ 2 + 4 := by
      unfold Bodd; rw [hp, Nat.div_one]
    rw [hp, hb, one_mul]
    obtain ⟨j, rfl⟩ : ∃ j, h = 2 * j + 1 := ⟨h / 2, by omega⟩
    have e : (2 * j + 1) ^ 2 + 4 = 4 * (j ^ 2 + j + 1) + 1 := by ring
    rw [e]
    omega

/-- The test of one candidate `x = 2 d + h`. -/
def test (h x : ℕ) : Bool :=
  cond (Nat.beq (x % 2) (h % 2) && Nat.ble (h + 4) x && Nat.blt x (11 * h * h + h))
    (!(Nat.beq ((h ^ 4 - 81) % (3 * ((x - h) / 2) + h)) 0) ||
      !(Nat.beq ((((x - h) / 2) ^ 4 - 1) % (4 * (3 * ((x - h) / 2) + h) ^ 2 * x)) 0))
    true

theorem test_spec (h d : ℕ) (ht : test h (2 * d + h) = true) (hd : 2 ≤ d)
    (hr : 2 * d < 11 * h ^ 2) (hy : (3 * d + h) ∣ h ^ 4 - 81) :
    ¬ (4 * (3 * d + h) ^ 2 * (2 * d + h) ∣ d ^ 4 - 1) := by
  have hx : (2 * d + h - h) / 2 = d := by omega
  have hc : (Nat.beq ((2 * d + h) % 2) (h % 2) && Nat.ble (h + 4) (2 * d + h) &&
      Nat.blt (2 * d + h) (11 * h * h + h)) = true := by
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have : 11 * h * h = 11 * h ^ 2 := by ring
    omega
  rw [test, hc, cond_true, hx] at ht
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at ht
  rcases ht with h1 | h1
  · rw [Nat.mod_eq_zero_of_dvd hy] at h1
    exact absurd h1 (by decide)
  · intro hdv
    rw [Nat.mod_eq_zero_of_dvd hdv] at h1
    exact absurd h1 (by decide)

/-- Every product of entries of the four lists passes the test. -/
def okL (h : ℕ) (A B W C : List ℕ) : Bool :=
  A.all fun a => B.all fun b => W.all fun w => C.all fun c => test h (a * b * (w * c))

/-- Every product of divisors of the four factors passes the test. -/
def okH (h : ℕ) : Bool := okL h (dl (h - 2)) (dl (h + 2)) (dl (Bpow h)) (dlO (Bodd h))

/-- `okR s k` checks `okH` for `h = s + 1, ..., s + k`. -/
def okR (s : ℕ) (k : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun j ih => okH (s + j + 1) && ih) k

theorem okR_spec (s : ℕ) : ∀ k, okR s k = true → ∀ h, s < h → h ≤ s + k → okH h = true := by
  intro k
  induction k with
  | zero => intro _ h h1 h2; omega
  | succ k ih =>
    intro hk h h1 h2
    have hk' : (okH (s + k + 1) && okR s k) = true := hk
    rw [Bool.and_eq_true] at hk'
    rcases Nat.eq_or_lt_of_le h2 with rfl | hlt
    · simpa [Nat.add_assoc] using hk'.1
    · exact ih hk'.2 h h1 (by omega)


theorem chunk0 : okR 2 128 = true := by decide +kernel
theorem chunk1 : okR 130 128 = true := by decide +kernel
theorem chunk2 : okR 258 128 = true := by decide +kernel
theorem chunk3 : okR 386 128 = true := by decide +kernel
theorem chunk4 : okR 514 128 = true := by decide +kernel
theorem chunk5 : okR 642 128 = true := by decide +kernel
theorem chunk6 : okR 770 128 = true := by decide +kernel
theorem chunk7 : okR 898 128 = true := by decide +kernel
theorem chunk8 : okR 1026 128 = true := by decide +kernel
theorem chunk9 : okR 1154 128 = true := by decide +kernel
theorem chunk10 : okR 1282 128 = true := by decide +kernel
theorem chunk11 : okR 1410 128 = true := by decide +kernel
theorem chunk12 : okR 1538 128 = true := by decide +kernel
theorem chunk13 : okR 1666 128 = true := by decide +kernel
theorem chunk14 : okR 1794 128 = true := by decide +kernel
theorem chunk15 : okR 1922 126 = true := by decide +kernel

theorem okH_all (h : ℕ) (h3 : 3 ≤ h) (hle : h ≤ 2048) : okH h = true := by
  by_cases c0 : h ≤ 130
  · exact okR_spec 2 128 chunk0 h (by omega) (by omega)
  by_cases c1 : h ≤ 258
  · exact okR_spec 130 128 chunk1 h (by omega) (by omega)
  by_cases c2 : h ≤ 386
  · exact okR_spec 258 128 chunk2 h (by omega) (by omega)
  by_cases c3 : h ≤ 514
  · exact okR_spec 386 128 chunk3 h (by omega) (by omega)
  by_cases c4 : h ≤ 642
  · exact okR_spec 514 128 chunk4 h (by omega) (by omega)
  by_cases c5 : h ≤ 770
  · exact okR_spec 642 128 chunk5 h (by omega) (by omega)
  by_cases c6 : h ≤ 898
  · exact okR_spec 770 128 chunk6 h (by omega) (by omega)
  by_cases c7 : h ≤ 1026
  · exact okR_spec 898 128 chunk7 h (by omega) (by omega)
  by_cases c8 : h ≤ 1154
  · exact okR_spec 1026 128 chunk8 h (by omega) (by omega)
  by_cases c9 : h ≤ 1282
  · exact okR_spec 1154 128 chunk9 h (by omega) (by omega)
  by_cases c10 : h ≤ 1410
  · exact okR_spec 1282 128 chunk10 h (by omega) (by omega)
  by_cases c11 : h ≤ 1538
  · exact okR_spec 1410 128 chunk11 h (by omega) (by omega)
  by_cases c12 : h ≤ 1666
  · exact okR_spec 1538 128 chunk12 h (by omega) (by omega)
  by_cases c13 : h ≤ 1794
  · exact okR_spec 1666 128 chunk13 h (by omega) (by omega)
  by_cases c14 : h ≤ 1922
  · exact okR_spec 1794 128 chunk14 h (by omega) (by omega)
  exact okR_spec 1922 126 chunk15 h (by omega) (by omega)

theorem natCase (h d : ℕ) (h3 : 3 ≤ h) (hle : h ≤ 2048) (hd : 2 ≤ d) (hr : 2 * d < 11 * h ^ 2)
    (hy : (3 * d + h) ∣ h ^ 4 - 81) (hx : (2 * d + h) ∣ (h - 2) * (h + 2) * (h ^ 2 + 4)) :
    ¬ (4 * (3 * d + h) ^ 2 * (2 * d + h) ∣ d ^ 4 - 1) := by
  apply test_spec h d _ hd hr hy
  have hok := okH_all h h3 hle
  obtain ⟨hB, hBodd⟩ := B_spec h
  rw [← hB] at hx
  obtain ⟨u, v, hu, hv, huv⟩ := dvd_mul.mp hx
  obtain ⟨a, b, ha, hb, rfl⟩ := dvd_mul.mp hu
  obtain ⟨w, c, hw, hc, rfl⟩ := dvd_mul.mp hv
  have hBp : 0 < Bpow h := by unfold Bpow; split_ifs <;> norm_num
  have hBo : 0 < Bodd h := by omega
  unfold okH okL at hok
  simp only [List.all_eq_true] at hok
  rw [huv]
  exact hok a (mem_dl (by omega) ha) b (mem_dl (by omega) hb) w (mem_dl hBp hw) c
    (mem_dlO hBo hBodd hc)

end OMA.Helpers.MO181683

open OMA.Helpers.MO181683 in
theorem OMA.solution : OMA.R_mo_181683_R2.H1 := by
  intro h d h1 hle hd hr hy hx
  lift h to ℕ using (by omega)
  lift d to ℕ using (by omega)
  have h1' : 1 ≤ h := by exact_mod_cast h1
  have hle' : h ≤ 2048 := by exact_mod_cast hle
  have hd' : 2 ≤ d := by exact_mod_cast hd
  have hr' : 2 * d < 11 * h ^ 2 := by exact_mod_cast hr
  rcases (by omega : h = 1 ∨ h = 2 ∨ 3 ≤ h) with rfl | rfl | h3
  · have hd5 : d ≤ 5 := by omega
    interval_cases d <;> revert hx hy <;> norm_num
  · have hd21 : d ≤ 21 := by omega
    interval_cases d <;> revert hy <;> norm_num
  · intro hdv
    have h81 : 81 ≤ h ^ 4 := by
      calc 81 = 3 ^ 4 := by norm_num
        _ ≤ h ^ 4 := Nat.pow_le_pow_left h3 4
    have e1 : ((h : ℤ) ^ 4 - 81) = ((h ^ 4 - 81 : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub h81]; ring
    have e2 : ((h : ℤ) ^ 4 - 16) = (((h - 2) * (h + 2) * (h ^ 2 + 4) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub (by omega : 2 ≤ h)]; ring
    have hd1 : 1 ≤ d ^ 4 := Nat.one_le_pow _ _ (by omega)
    have e3 : ((d : ℤ) ^ 4 - 1) = ((d ^ 4 - 1 : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hd1]; ring
    rw [e1] at hy
    rw [e2] at hx
    rw [e3] at hdv
    have hy' : (3 * d + h) ∣ h ^ 4 - 81 := by exact_mod_cast hy
    have hx' : (2 * d + h) ∣ (h - 2) * (h + 2) * (h ^ 2 + 4) := by exact_mod_cast hx
    have hdv' : 4 * (3 * d + h) ^ 2 * (2 * d + h) ∣ d ^ 4 - 1 := by exact_mod_cast hdv
    exact natCase h d h3 hle' hd' hr' hy' hx' hdv'
