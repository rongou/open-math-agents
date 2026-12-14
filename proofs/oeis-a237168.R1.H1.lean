import OMAReductions.R_oeis_a237168_R1
import Mathlib

namespace A168W
def pb (q : ℕ) : Bool := 2 ≤ q && (List.range' 2 77).all (fun d => d < q → q % d != 0)

lemma pb_sound (q : ℕ) (hq : q < 6084) (h : pb q = true) : q.Prime := by
  simp only [pb, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'] at h
  obtain ⟨h2, h⟩ := h
  rw [Nat.prime_def_minFac]
  refine ⟨h2, ?_⟩
  by_contra hne
  have hm := Nat.minFac_sq_le_self (by omega : 0 < q) (by
    intro hp; exact hne (hp.minFac_eq))
  have hm2 : 2 ≤ q.minFac := (Nat.minFac_prime (by omega)).two_le
  have hlt : q.minFac < q := lt_of_le_of_ne (Nat.minFac_le (by omega)) hne
  have h78 : q.minFac < 78 := by nlinarith
  have := h q.minFac ⟨q.minFac - 2, by omega, by omega⟩
  revert this
  simp [Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd q), hlt]

def L : List ℕ := [11, 13, 7, 17, 61, 233, 41, 619, 197, 97, 53, 151, 839, 433, 457, 227, 181, 929, 37, 593, 541, 251, 269]

lemma tot_eq (n : ℕ) : n.totient = ((List.range n).filter (fun i => Nat.gcd n i == 1)).length := by
  rw [Nat.totient]
  rfl

def tt (n : ℕ) : ℕ := ((List.range n).filter (fun i => Nat.gcd n i == 1)).length

def good (p : ℕ) : Bool := pb p && pb (tt (p+1) - 1) && pb (tt (p+1) + 1)

lemma good_all : L.all good = true := by decide +kernel

def check (n : ℕ) : Bool := L.any (fun p => 2*p+1 < 2*n && pb (2*n-1-2*p))

def chk (a b : ℕ) : Bool := (List.range' a b).all check

lemma c1 : chk 13 500 = true := by decide +kernel
lemma c2 : chk 513 500 = true := by decide +kernel
lemma c3 : chk 1013 500 = true := by decide +kernel
lemma c4 : chk 1513 500 = true := by decide +kernel
lemma c5 : chk 2013 500 = true := by decide +kernel
lemma c6 : chk 2513 488 = true := by decide +kernel

lemma check_all (n : ℕ) (h1 : 13 ≤ n) (h2 : n ≤ 3000) : check n = true := by
  have hc : ∀ a b, chk a b = true → a ≤ n → n < a + b → check n = true := by
    intro a b h ha hb
    simp only [chk, List.all_eq_true, List.mem_range'] at h
    exact h n ⟨n - a, by omega, by omega⟩
  by_cases k1 : n < 513; · exact hc _ _ c1 h1 (by omega)
  by_cases k2 : n < 1013; · exact hc _ _ c2 (by omega) (by omega)
  by_cases k3 : n < 1513; · exact hc _ _ c3 (by omega) (by omega)
  by_cases k4 : n < 2013; · exact hc _ _ c4 (by omega) (by omega)
  by_cases k5 : n < 2513; · exact hc _ _ c5 (by omega) (by omega)
  exact hc _ _ c6 (by omega) (by omega)

lemma L_lt : ∀ p ∈ L, p < 1000 := by decide
end A168W

open A168W OMA.S_oeis_a237168

theorem OMA.solution : OMA.R_oeis_a237168_R1.H1 := by
  unfold OMA.R_oeis_a237168_R1.H1
  intro n h1 h2
  have hfin : {t : ℕ × ℕ | P n t.1 t.2}.Finite := by
    apply ((Set.finite_Iio (2*n)).prod (Set.finite_Iio (2*n))).subset
    rintro ⟨p, q⟩ ⟨h, -⟩
    simp only [Set.mem_prod, Set.mem_Iio]
    omega
  unfold a
  rw [Set.ncard_pos hfin]
  have hc := check_all n (by omega) h2
  simp only [check, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨p, hpL, hlt, hq⟩ := hc
  have hg : good p = true := by
    have := good_all
    simp only [List.all_eq_true] at this
    exact this p hpL
  have hp1 := L_lt p hpL
  simp only [good, Bool.and_eq_true] at hg
  obtain ⟨⟨g1, g2⟩, g3⟩ := hg
  have ht : tt (p+1) ≤ p + 1 := by
    rw [tt, ← tot_eq]; exact Nat.totient_le _
  refine ⟨(p, 2*n-1-2*p), ?_, pb_sound p (by omega) g1, pb_sound _ (by omega) hq, ?_, ?_⟩
  · show 2 * p + (2*n-1-2*p) + 1 = 2 * n
    omega
  · show (Nat.totient (p+1) - 1).Prime
    rw [tot_eq]; exact pb_sound _ (by rw [tt] at ht; omega) g2
  · show (Nat.totient (p+1) + 1).Prime
    rw [tot_eq]; exact pb_sound _ (by rw [tt] at ht; omega) g3
