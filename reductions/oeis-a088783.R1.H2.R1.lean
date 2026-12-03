import OMAReductions.R_oeis_a088783_R1
import Mathlib

namespace OMA.R_oeis_a088783_R1_H2_R1

/-- Binary modular powering keeps the closed checks small even for large periods. -/
private def pow185 (p k : ℕ) : ℕ :=
  if k = 0 then 1 % p else
    let u := pow185 p (k / 2)
    (u*u*(if k % 2 = 0 then 1 else 185)) % p
termination_by k
decreasing_by omega

private lemma pow185_spec (p k : ℕ) : pow185 p k ≡ 185^k [MOD p] := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [pow185]
    by_cases h : k = 0
    · simpa [h] using Nat.mod_modEq 1 p
    simp only [if_neg h]
    have hu := ih (k/2) (by omega)
    have hm : (if k%2=0 then 1 else 185) = 185^(k%2) := by
      by_cases hh : k%2=0
      · simp [hh]
      · simp [hh,show k%2=1 by omega]
    rw [hm]
    refine (Nat.mod_modEq _ _).trans ?_
    have hh := (hu.mul hu).mul_right (185^(k%2))
    simpa only [← pow_add, show k/2+k/2+k%2=k by omega] using hh

private lemma pow185_eq (p k : ℕ) : pow185 p k = 185^k % p := by
  have hs := pow185_spec p k
  change pow185 p k % p = 185^k % p at hs
  have hr : pow185 p k % p = pow185 p k := by
    rw [pow185]
    split <;> exact Nat.mod_mod _ _
  exact hr.symm.trans hs

/-- A residue class supplied with a modulus and a proper divisor. -/
private def valid (p d r : ℕ) : Prop :=
  2 ≤ p ∧ p ≤ 342250 ∧ pow185 p d = 1 % p ∧ (10*pow185 p r+1) % p = 0

private lemma covered {p d r k : ℕ} (h : valid p d r) (hk : 2 ≤ k)
    (hr : k % d = r) : ¬ Nat.Prime (10*185^k+1) := by
  rcases h with ⟨hp,hp',hm,hn⟩
  have hm' : 185^d ≡ 1 [MOD p] := by rw [pow185_eq] at hm; exact hm
  have he : r+d*(k/d) = k := by
    rw [← hr]
    exact Nat.mod_add_div k d
  have hmod : 185^k ≡ 185^r [MOD p] := by
    have h := (hm'.pow (k/d)).mul_left (185^r)
    simpa only [← pow_mul, ← pow_add, he, one_pow, mul_one] using h
  have hval : 10*185^k+1 ≡ 10*185^r+1 [MOD p] := (hmod.mul_left 10).add_right 1
  change (10*185^k+1)%p = (10*185^r+1)%p at hval
  have hval' : (10*185^r+1)%p = (10*pow185 p r+1)%p :=
    ((pow185_spec p r).symm.mul_left 10).add_right 1
  have hd : p ∣ 10*185^k+1 := Nat.dvd_of_mod_eq_zero (hval.trans (hval'.trans hn))
  have hb : 34225 ≤ 185^k := Nat.pow_le_pow_right (by decide : 0 < 185) hk
  exact Nat.not_prime_of_dvd_of_lt hd hp (by omega)

private def candidate (k : ℕ) : Prop :=
  k % 60 = 4 ∨ k % 60 = 6 ∨ k % 60 = 12 ∨
  k % 60 = 16 ∨ k % 60 = 22 ∨ k % 60 = 24 ∨
  k % 60 = 28 ∨ k % 60 = 34 ∨ k % 60 = 36 ∨
  k % 60 = 42 ∨ k % 60 = 46 ∨ k % 60 = 48 ∨
  k % 60 = 52 ∨ k % 60 = 54

private def extraCovered (k : ℕ) : Prop :=
  k % 18 = 4 ∨ k % 46 = 14 ∨ k % 52 = 22 ∨
  k % 58 = 46 ∨ k % 88 = 6 ∨ k % 51 = 12 ∨
  k % 126 = 24 ∨ k % 130 = 54 ∨ k % 69 = 24 ∨
  k % 83 = 81 ∨ k % 400 = 46 ∨ k % 231 = 114 ∨
  k % 1050 = 46 ∨ k % 1200 = 414 ∨ k % 660 = 162 ∨
  k % 2160 = 144 ∨ k % 1485 = 208 ∨ k % 3168 = 1276 ∨
  k % 4200 = 28 ∨ k % 4158 = 1908 ∨ k % 7700 = 5306 ∨
  k % 2640 = 2614 ∨ k % 34650 = 26508 ∨ k % 33264 = 15010 ∨
  k % 110880 = 75724

/-- Each extra class has a uniform proper divisor. -/
theorem extra_composite {k : ℕ} (hk : 2 ≤ k) (h : extraCovered k) :
    ¬ Nat.Prime (10*185^k+1) := by
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact covered (p := 19) (by unfold valid; decide +kernel) hk h
  · exact covered (p := 47) (by unfold valid; decide +kernel) hk h
  · exact covered (p := 53) (by unfold valid; decide +kernel) hk h
  · exact covered (p := 59) (by unfold valid; decide +kernel) hk h
  · exact covered (p := 89) (by unfold valid; decide +kernel) hk h
  · exact covered (p := 103) (by unfold valid; decide +kernel) hk h
  · exact covered (p := 127) (by unfold valid; decide +kernel) hk h
  · exact covered (p := 131) (by unfold valid; decide +kernel) hk h
  · exact covered (p := 139) (by unfold valid; decide +kernel) hk h
  · exact covered (p := 167) (by unfold valid; decide +kernel) hk h
  · exact covered (p := 401) (by unfold valid; decide +kernel) hk h
  · exact covered (p := 463) (by unfold valid; decide +kernel) hk h
  · exact covered (p := 1051) (by unfold valid; decide +kernel) hk h
  · exact covered (p := 1201) (by unfold valid; decide +kernel) hk h
  · exact covered (p := 1321) (by unfold valid; decide +kernel) hk h
  · exact covered (p := 2161) (by unfold valid; decide +kernel) hk h
  · exact covered (p := 2971) (by unfold valid; decide +kernel) hk h
  · exact covered (p := 3169) (by unfold valid; decide +kernel) hk h
  · exact covered (p := 4201) (by unfold valid; decide +kernel) hk h
  · exact covered (p := 8317) (by unfold valid; decide +kernel) hk h
  · exact covered (p := 15401) (by unfold valid; decide +kernel) hk h
  · exact covered (p := 18481) (by unfold valid; decide +kernel) hk h
  · exact covered (p := 34651) (by unfold valid; decide +kernel) hk h
  · exact covered (p := 66529) (by unfold valid; decide +kernel) hk h
  · exact covered (p := 110881) (by unfold valid; decide +kernel) hk h

def H1 : Prop := ∀ k : ℕ, 1 ≤ k → candidate k → ¬ extraCovered k → k % 3 = 0 →
  ¬ Nat.Prime (10*185^k+1)

def H2 : Prop := ∀ k : ℕ, 1 ≤ k → candidate k → ¬ extraCovered k → k % 3 = 1 →
  ¬ Nat.Prime (10*185^k+1)

theorem main : H1 → H2 → OMA.R_oeis_a088783_R1.H2 := by
  intro h0 h1 k hk hc
  have hc' : candidate k := hc
  by_cases hv : extraCovered k
  · apply extra_composite _ hv
    rcases hc with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega
  · by_cases hm : k % 3 = 0
    · exact h0 k hk hc' hv hm
    · have he : k % 60 % 3 = k % 3 := Nat.mod_mod_of_dvd k (by decide)
      have hm' : k % 3 = 1 := by
        rcases hc with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega
      exact h1 k hk hc' hv hm'

end OMA.R_oeis_a088783_R1_H2_R1
