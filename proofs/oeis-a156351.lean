import OMAStatements.S_oeis_a156351
import Mathlib

open Nat Finset Int
namespace KolA156351

open OMA.S_oeis_a156351

abbrev S (i : ℕ) : ℕ := (kolRuns i).1
abbrev F (i : ℕ) : ℕ → ℕ := (kolRuns i).2
abbrev L (i : ℕ) : ℕ := runLen i (F i)

lemma ks (i : ℕ) : kolRuns (i + 1) = (S i + L i,
    fun p => if S i ≤ p ∧ p < S i + L i then runSym i else F i p) := by
  show (match kolRuns i with
    | (s, f) => (s + runLen i f, fun p => if s ≤ p ∧ p < s + runLen i f then runSym i else f p)) = _
  rcases h : kolRuns i with ⟨s, f⟩
  simp [S, F, L, h]

lemma Su (i : ℕ) : S (i + 1) = S i + L i := by
  rw [S, ks]

lemma Fu (i p : ℕ) : F (i + 1) p =
    if S i ≤ p ∧ p < S i + L i then runSym i else F i p := by
  rw [F, ks]

lemma Sz : S 0 = 0 := rfl
lemma So : S 1 = 1 := by decide
lemma St : S 2 = 3 := by decide

lemma Sm {i j : ℕ} (h : i ≤ j) : S i ≤ S j := by
  induction j, h using le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [Su]; omega

lemma Fs {i j p : ℕ} (h : i ≤ j) (hp : p < S i) : F j p = F i p := by
  induction j, h using le_induction with
  | base => rfl
  | succ j hij ih =>
    have := Sm hij
    rw [Fu, if_neg (by omega), ih]

lemma rv (i : ℕ) : runSym i = 1 ∨ runSym i = 2 := by
  unfold runSym; split_ifs <;> simp

lemma Fv (i p : ℕ) (hp : p < S i) : F i p = 1 ∨ F i p = 2 := by
  induction i with
  | zero => simp [Sz] at hp
  | succ i ih =>
    rw [Fu]
    split_ifs with h
    · exact rv i
    · rw [Su] at hp
      exact ih (by omega)

lemma Sg (i : ℕ) (hi : 2 ≤ i) : i + 1 ≤ S i := by
  induction i, hi using le_induction with
  | base => rw [St]
  | succ i hi ih =>
    rw [Su]
    have hL : L i = F i i := by
      simp only [L, runLen]; rw [if_neg (by omega), if_neg (by omega)]
    rcases Fv i i (by omega) with h | h <;> omega

lemma Sq (i : ℕ) : i ≤ S i := by
  rcases lt_or_ge i 2 with h | h
  · interval_cases i
    · rfl
    · rw [So]
  · have := Sg i h; omega

lemma Lv (i : ℕ) : L i = 1 ∨ L i = 2 := by
  rcases lt_or_ge i 2 with h | h
  · interval_cases i <;> simp [L, runLen]
  · have hL : L i = F i i := by
      simp only [L, runLen]; rw [if_neg (by omega), if_neg (by omega)]
    rw [hL]; exact Fv i i (by have := Sg i h; omega)

lemma SS : StrictMono S := by
  apply strictMono_nat_of_lt_succ
  intro i; rw [Su]; rcases Lv i with h | h <;> omega

def g (p : ℕ) : ℕ := F (p + 1) p

lemma gq {m p : ℕ} (hp : p < S m) : F m p = g p := by
  unfold g
  rcases le_total m (p + 1) with h | h
  · exact (Fs h hp).symm
  · exact Fs h (by have := Sq (p + 1); omega)

lemma Lg (j : ℕ) : L j = g j := by
  rcases lt_or_ge j 2 with h | h
  · interval_cases j <;> decide
  · have hL : L j = F j j := by
      simp only [L, runLen]; rw [if_neg (by omega), if_neg (by omega)]
    rw [hL]; exact gq (by have := Sg j h; omega)

lemma ex_run (p : ℕ) : ∃ i, p < S (i + 1) := ⟨p, by have := Sq (p + 1); omega⟩

noncomputable def R (p : ℕ) : ℕ := Nat.find (ex_run p)

lemma Rl (p : ℕ) : p < S (R p + 1) := Nat.find_spec (ex_run p)

lemma Rg (p : ℕ) : S (R p) ≤ p := by
  rcases h : R p with _ | r
  · rw [Sz]; omega
  · have := Nat.find_min (ex_run p) (show r < Nat.find (ex_run p) by unfold R at h; omega)
    omega

lemma Re {i p : ℕ} (h1 : S i ≤ p) (h2 : p < S (i + 1)) : R p = i := by
  have a1 : R p < i + 1 := SS.lt_iff_lt.mp (lt_of_le_of_lt (Rg p) h2)
  have a2 : i < R p + 1 := SS.lt_iff_lt.mp (lt_of_le_of_lt h1 (Rl p))
  omega

lemma gR (p : ℕ) : g p = runSym (R p) := by
  rw [← gq (Rl p), Fu, if_pos]
  exact ⟨Rg p, by rw [← Su]; exact Rl p⟩

lemma Ks (k : ℕ) : K (k + 1) = g k := rfl

lemma Rz : R 0 = 0 := Re (by rw [Sz]) (by rw [So]; omega)

lemma Rp (n : ℕ) : R (n + 1) = R n ∨ R (n + 1) = R n + 1 := by
  have h1 := Rg n
  have h2 := Rl n
  by_cases h : n + 1 < S (R n + 1)
  · left; exact Re (by omega) h
  · right
    have h3 : S (R n + 1) < S (R n + 1 + 1) := SS (by omega)
    exact Re (by omega) (by omega)

lemma aq (n : ℕ) : a n = (R n : ℤ) := by
  induction n with
  | zero => simp [a, Rz]
  | succ n ih =>
    have e : a (n + 1) = a n + (-1 : ℤ) ^ K (n + 1 + 1) * ((K (n + 1 + 1) : ℤ) - (K (n + 1) : ℤ)) := by
      unfold a
      rw [sum_Icc_succ_top (by omega)]
    rw [e, ih, Ks, Ks, gR, gR]
    rcases Rp n with h | h
    · rw [h]; simp
    · rw [h]
      unfold runSym
      rcases mod_two_eq_zero_or_one (R n) with hr | hr
      · have h1 : ¬ (R n + 1) % 2 = 0 := by omega
        rw [if_pos hr, if_neg h1]; push_cast; ring
      · have h1 : (R n + 1) % 2 = 0 := by omega
        have h2 : ¬ R n % 2 = 0 := by omega
        rw [if_neg h2, if_pos h1]; push_cast; ring

lemma key (n : ℕ) (hn : 3 ≤ n) :
    R n = (if R (R (n - 1)) % 2 = 0 then 2 else 1) + R (n - 2) := by
  set j := R (n - 1) with hj
  have h1 := Rg (n - 1)
  have h2 := Rl (n - 1)
  rw [← hj] at h1 h2
  have hL := Lg j
  rw [gR] at hL
  have hs := Su j
  have hj1 : 1 ≤ j := by
    by_contra h0
    have : j = 0 := by omega
    rw [this, So] at h2; omega
  have hst : S (j - 1) < S j := SS (by omega)
  have hst2 : S (j + 1) < S (j + 1 + 1) := SS (by omega)
  have hjm : j - 1 + 1 = j := by omega
  unfold runSym at hL
  split_ifs with hp
  · rw [if_pos hp] at hL
    -- run j has length 1
    have e1 : R (n - 2) = j - 1 := Re (by omega) (by rw [hjm]; omega)
    have e2 : R n = j + 1 := Re (by omega) (by omega)
    omega
  · rw [if_neg hp] at hL
    by_cases hc : n - 1 = S j
    · have e1 : R (n - 2) = j - 1 := Re (by omega) (by rw [hjm]; omega)
      have e2 : R n = j := Re (by omega) (by omega)
      omega
    · have e1 : R (n - 2) = j := Re (by omega) (by omega)
      have e2 : R n = j + 1 := Re (by omega) (by omega)
      omega

end KolA156351

open KolA156351 in
theorem OMA.solution : type_of% @OMA.S_oeis_a156351.main := by
  intro n hn
  rw [aq, aq, aq, toNat_natCast, aq, key n hn]
  have : Int.gcd ((R (R (n - 1)) : ℤ)) 2 = Nat.gcd (R (R (n - 1))) 2 := rfl
  rw [this]
  rcases mod_two_eq_zero_or_one (R (R (n - 1))) with h | h
  · rw [if_pos h, gcd_eq_right (dvd_of_mod_eq_zero h)]; push_cast; ring
  · rw [if_neg (by omega)]
    have : Nat.gcd (R (R (n - 1))) 2 = 1 := by
      rw [Nat.gcd_comm, gcd_rec]; rw [h]; rfl
    rw [this]; push_cast; ring
