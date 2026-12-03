import OMAStatements.S_oeis_a232565
import Mathlib

namespace OMA.R_oeis_a232565_R1
open OMA.S_oeis_a232565

private theorem common_fermat {n d : ℕ} (hd : ¬ 2 ^ n ∣ d) :
    ∃ i < n, Nat.fermatNumber i ∣ 2 ^ (2 ^ n) - 1 ∧ Nat.fermatNumber i ∣ 2 ^ d + 1 := by
  obtain ⟨i,t,ht,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show d ≠ 0 from fun h => hd (h ▸ dvd_zero _))
  have hi : i < n := by
    by_contra! h
    exact hd ((pow_dvd_pow 2 h).trans (dvd_mul_right _ _))
  refine ⟨i,hi,?_,?_⟩
  · have h := Finset.dvd_prod_of_mem Nat.fermatNumber (Finset.mem_range.mpr hi)
    rw [Nat.prod_fermatNumber] at h
    simpa [Nat.fermatNumber] using h
  · simpa [Nat.fermatNumber,pow_mul] using ht.nat_add_dvd_pow_add_pow (2 ^ 2 ^ i) 1

private theorem sum_factor {k m f : ℕ} (h : f ∣ 2 ^ (Nat.dist k m) + 1) :
    f ∣ 2 ^ k + 2 ^ m := by
  wlog hkm : k ≤ m generalizing k m
  · simpa [add_comm] using this (by simpa [Nat.dist_comm] using h) (le_of_not_ge hkm)
  rw [Nat.dist_eq_sub_of_le hkm] at h
  have he := dvd_mul_of_dvd_right h (2 ^ k)
  rwa [mul_add,mul_one,← pow_add, Nat.add_sub_of_le hkm, add_comm] at he

private theorem cand_exact {n k : ℕ} (hp : (cand n k).Prime) :
    k < 2^n ∧ cand n k + 2^k + 1 = 2^(2^n) := by
  have h := hp.two_le
  unfold cand at *
  constructor
  · by_contra! hes
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hes
    omega
  · omega

private theorem diff_factor {n k m i : ℕ} (hp : (cand n k).Prime)
    (ha : Nat.fermatNumber i ∣ 2^(2^n)-1) (hb : Nat.fermatNumber i ∣ 2^k+2^m) :
    Nat.fermatNumber i ∣ ((cand n k : ℤ)-2^m).natAbs := by
  have hc := (cand_exact hp).2
  have hs : 2^(2^n)-1 = cand n k + 2^k := by rw [← hc, Nat.add_sub_cancel]
  rw [hs] at ha
  apply Int.natCast_dvd_natCast.mp
  apply Int.dvd_natAbs.mpr
  have hza : (Nat.fermatNumber i : ℤ) ∣ (cand n k : ℤ)+2^k := by exact_mod_cast ha
  have hzb : (Nat.fermatNumber i : ℤ) ∣ (2:ℤ)^k+2^m := by exact_mod_cast hb
  have eqn : (cand n k : ℤ)-2^m = ((cand n k : ℤ)+2^k) - ((2:ℤ)^k+2^m) := by ring
  rw [eqn]
  exact dvd_sub hza hzb

private theorem dual_factor {n k m i : ℕ} (hp : (cand n k).Prime)
    (ha : Nat.fermatNumber i ∣ 2^(2^n)-1) (hb : Nat.fermatNumber i ∣ 2^(k+m)+1) :
    Nat.fermatNumber i ∣ cand n k * 2^m - 1 := by
  have hc := (cand_exact hp).2
  have hs : 2^(2^n)-1 = cand n k + 2^k := by rw [← hc, Nat.add_sub_cancel]
  rw [hs] at ha
  have hz := Nat.dvd_sub (dvd_mul_of_dvd_left ha (2^m)) hb
  rwa [add_mul, ← pow_add, add_comm (2 ^ (k + m)) 1, Nat.add_sub_add_right] at hz

private theorem sum_bound {N k m : ℕ} (hk : k < N) (hm : m < N) (hne : k ≠ m) :
    4 * (2^k+2^m) ≤ 3 * 2^N := by
  wlog h : k ≤ m generalizing k m
  · rw [add_comm (2^k) (2^m)]
    exact this hm hk hne.symm (le_of_not_ge h)
  have h₁ := Nat.pow_le_pow_right (by decide : 0<2) (show k+2 ≤ N by omega)
  have h₂ := Nat.pow_le_pow_right (by decide : 0<2) (show m+1 ≤ N by omega)
  simp only [pow_succ] at h₁ h₂
  omega

private theorem size_margin {n i : ℕ} (hn : 6 < n) (hi : i < n) :
    4 * (Nat.fermatNumber i + 3) < 2^(2^n) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have h₁ := Nat.fermatNumber_mono (show i ≤ s by omega)
  have h₂ := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ 2 ^ s by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ s by omega)
    norm_num at h ⊢
    omega)
  change 8 ≤ 2^(2^s) at h₂
  change 4 * (Nat.fermatNumber i + 3) < 2 ^ (2 ^ s * 2)
  rw [pow_mul]
  unfold Nat.fermatNumber at h₁
  change 4 * ((2 ^ (2 ^ i) + 1) + 3) < (2 ^ (2 ^ s)) ^ 2
  nlinarith [Nat.mul_self_le_mul_self h₂]

private theorem composite_of_factor {f x : ℕ} (hf : 1 < f) (hfx : f < x) (hd : f ∣ x) :
    IsComposite x := ⟨hf.trans hfx, fun h => by
      rcases (Nat.dvd_prime h).mp hd with he | he <;> omega⟩

private theorem diff_bound {n k m i : ℕ} (hn : 6 < n) (hp : (cand n k).Prime)
    (hi : i<n) (hne : k ≠ m) (hskip : m ≠ 2^n) :
    Nat.fermatNumber i < ((cand n k : ℤ)-2^m).natAbs := by
  obtain ⟨hk,hval⟩ := cand_exact hp
  have hmargin := size_margin hn hi
  by_cases h : m < 2^n
  · have hs := sum_bound hk h hne
    have hz : Nat.fermatNumber i + 2^m < cand n k := by omega
    have hz' : (Nat.fermatNumber i : ℤ) + 2^m < cand n k := by exact_mod_cast hz
    have ha := @Int.le_natAbs ((cand n k : ℤ)-2^m)
    exact_mod_cast (show (Nat.fermatNumber i : ℤ) < ↑((cand n k : ℤ)-2^m).natAbs by linarith)
  · have ht := Nat.pow_le_pow_right (by decide : 0<2) (show 2^n+1 ≤ m by omega)
    rw [pow_succ] at ht
    have hc : cand n k ≤ 2^(2^n) := (Nat.sub_le _ 1).trans (Nat.sub_le _ _)
    have hz : Nat.fermatNumber i + cand n k < 2^m := by omega
    have hz' : (Nat.fermatNumber i : ℤ) + cand n k < 2^m := by exact_mod_cast hz
    have ha := @Int.le_natAbs (-((cand n k : ℤ)-2^m))
    rw [Int.natAbs_neg] at ha
    exact_mod_cast (show (Nat.fermatNumber i : ℤ) < ↑((cand n k : ℤ)-2^m).natAbs by linarith)

private theorem dual_bound {n k m i : ℕ} (hn : 6<n) (hp : (cand n k).Prime) (hi : i<n) :
    Nat.fermatNumber i < cand n k * 2^m - 1 := by
  obtain ⟨hk,hval⟩ := cand_exact hp
  have hmargin := size_margin hn hi
  have hk' := Nat.pow_le_pow_right (by decide : 0<2) (show k+1 ≤ 2^n by omega)
  rw [pow_succ] at hk'
  have hc : cand n k ≤ cand n k * 2^m := Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)
  omega

/-- Only the aligned difference exponents, and the single Fermat-number exception. -/
def H1 : Prop := ∀ n : ℕ, 6<n → ∀ k : ℕ, IsLeast {j : ℕ | (cand n j).Prime} k →
  ∀ m : ℕ, (2^n ∣ Nat.dist k m ∨ (m=2^n ∧ ∃ i : ℕ, k=2^i)) →
  IsComposite (((cand n k : ℤ) - 2^m).natAbs)

/-- Only one residue class modulo the double-power exponent survives on the Riesel side. -/
def H2 : Prop := ∀ n : ℕ, 6<n → ∀ k : ℕ, IsLeast {j : ℕ | (cand n j).Prime} k →
  ∀ m : ℕ, 2^n ∣ k+m → IsComposite (cand n k * 2^m - 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a232565.main := by
  intro h1 h2 n hn k hleast m
  have hp : (cand n k).Prime := hleast.1
  constructor
  · by_cases h : 2^n ∣ Nat.dist k m
    · exact h1 n hn k hleast m (Or.inl h)
    by_cases hb : m = 2^n
    · subst m
      have hval := (cand_exact hp).2
      have he : ((cand n k : ℤ) - 2 ^ (2 ^ n)).natAbs = 2^k+1 := by
        have hcast : (cand n k : ℤ)+(2:ℤ)^k+1 = (2:ℤ)^(2^n) := by exact_mod_cast hval
        rw [← hcast]
        have he' : (cand n k : ℤ)-((cand n k : ℤ)+2^k+1) = -(↑(2^k+1 : ℕ) : ℤ) := by push_cast; ring
        rw [he',Int.natAbs_neg,Int.natAbs_natCast]
      by_cases hpow : ∃ i : ℕ, k=2^i
      · exact h1 n hn k hleast _ (Or.inr ⟨rfl,hpow⟩)
      rw [he]
      refine ⟨by have := Nat.one_le_two_pow (n:=k); omega, ?_⟩
      intro hprime
      by_cases hk : k=0
      · subst k
        simp [Nat.dist_eq_sub_of_le (Nat.zero_le _)] at h
      · exact hpow (Nat.pow_of_pow_add_prime (by decide) hk hprime)
    obtain ⟨i,hi,ha,hd⟩ := common_fermat h
    have hne : k ≠ m := by rintro rfl; simp at h
    exact composite_of_factor (by have := Nat.two_lt_fermatNumber i; omega)
      (diff_bound hn hp hi hne hb) (diff_factor hp ha (sum_factor hd))
  · by_cases h : 2^n ∣ k+m
    · exact h2 n hn k hleast m h
    obtain ⟨i,hi,ha,hd⟩ := common_fermat h
    exact composite_of_factor (by have := Nat.two_lt_fermatNumber i; omega)
      (dual_bound hn hp hi) (dual_factor hp ha hd)

end OMA.R_oeis_a232565_R1
