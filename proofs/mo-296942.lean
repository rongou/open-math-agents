import OMAStatements.S_mo_296942
import Mathlib
open OMA.S_mo_296942 PowerSeries
noncomputable section
def g : PowerSeries ℚ := X * mk 1
def a (i n : ℕ) : ℚ := coeff n (g ^ i)
theorem cut (i n : ℕ) (h : n < i) : a i n = 0 := by
  simp [a,g,mul_pow,coeff_X_pow_mul', Nat.not_le.mpr h]
theorem mor : Endo a := by
  constructor
  · intro n
    apply (Finset.finite_toSet (Finset.range (n+1))).subset
    intro i hi
    by_contra hn
    have hh : ¬ i < n+1 := by simpa using hn
    exact hi (cut i n (by omega))
  · intro n; simp [a,coeff_one]
  · intro i; cases i with
    | zero => simp [a]
    | succ i => simpa using cut (i+1) 0 (Nat.zero_lt_succ i)
  · intro i j n; simp only [a,pow_add,coeff_mul]
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_296942.main) := by
  intro h
  obtain ⟨F,hF,hc⟩ := h a mor
  obtain ⟨N,hN⟩ := hc 2
  simpa [hF, a, g, coeff_succ_X_mul, coeff_mk] using
    hN (basis (N + 1)) (by intro i hi; simp [basis, show i ≠ N + 1 by omega]) 1 (by decide)
