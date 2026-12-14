-- Credit: @MBimrose
import OMAReductions.R_oeis_a191355_R1_H3_R1

namespace OMA.R_oeis_a191355_R1_H3_R1

open OMA.S_oeis_a191355

/-- Reverse the four low decimal digits, with the leading zero retained. -/
private def rev4 (v : ℕ) : ℕ :=
  ((v % 10 * 10 + v / 10 % 10) * 10 + v / 100 % 10) * 10 + v / 1000 % 10

private lemma four_decomp {q : ℕ} (hq : q < 10000) :
    q = q % 10 + 10 * (q / 10 % 10) + 100 * (q / 100 % 10) +
      1000 * (q / 1000 % 10) := by
  omega

/-- The top four digits of a palindrome are the reversal of its low four
digits.  This uses the pointwise digit symmetry from the reduction. -/
private lemma top4_of_pal {n : ℕ} (hn : n ≠ 0) (hpal : IsPal n)
    {e : ℕ} (hlen : (Nat.digits 10 n).length = e + 4) :
    n / 10 ^ e = rev4 (n % 10000) := by
  have hpow : 0 < 10 ^ e := by positivity
  have hq : n / 10 ^ e < 10000 := by
    have hb := (pow_bounds hn rfl).2
    rw [hlen, pow_add] at hb
    have hsplit : 10 ^ e * 10 ^ 4 = 10 ^ e * 10000 := by norm_num
    rw [hsplit] at hb
    exact (Nat.div_lt_iff_lt_mul hpow).2 (by simpa [Nat.mul_comm] using hb)
  have hd (i : ℕ) (hi : i < 4) :
      (n / 10 ^ e) / 10 ^ i % 10 = n / 10 ^ (3 - i) % 10 := by
    rw [Nat.div_div_eq_div_mul, ← pow_add]
    have hsym := pal_sym hn hpal (i := 3 - i) (by omega)
    rw [digit_get hn (by omega : 3 - i < (Nat.digits 10 n).length),
      digit_get hn (by omega : (Nat.digits 10 n).length - 1 - (3 - i) <
        (Nat.digits 10 n).length)] at hsym
    have hidx : (Nat.digits 10 n).length - 1 - (3 - i) = e + i := by omega
    rw [hidx] at hsym
    exact hsym.symm
  have h0 := hd 0 (by decide)
  have h1 := hd 1 (by decide)
  have h2 := hd 2 (by decide)
  have h3 := hd 3 (by decide)
  simp only [pow_zero, Nat.div_one] at h0
  have h0' : n / 10 ^ e % 10 = n / 1000 % 10 := by
    convert h0 using 1 <;> norm_num
  norm_num at h1 h2 h3
  have e0 : n % 10000 % 10 = n % 10 := by omega
  have e1 : n % 10000 / 10 % 10 = n / 10 % 10 := by omega
  have e2 : n % 10000 / 100 % 10 = n / 100 % 10 := by omega
  have e3 : n % 10000 / 1000 % 10 = n / 1000 % 10 := by omega
  have hq_decomp := four_decomp (q := n / 10 ^ e) hq
  rw [h0', h1, h2, h3] at hq_decomp
  have hbottom : rev4 (n % 10000) = n / 1000 % 10 + 10 * (n / 100 % 10) +
      100 * (n / 10 % 10) + 1000 * (n % 10) := by
    simp only [rev4, e0, e1, e2, e3]
    ring
  rw [hq_decomp, hbottom]

/-- If `q` is the top `t`-block of `n`, then the top `(t^3*c)`-block of the
cube is squeezed between the two corresponding cubes of `q`. -/
private lemma cube_ratio_bounds (n t c : ℕ) (ht : 0 < t) (hc : 0 < c) :
    let q := n / t
    let b := n ^ 3 / (t ^ 3 * c)
    q ^ 3 < (b + 1) * c ∧ b * c < (q + 1) ^ 3 := by
  dsimp only
  have hlow : (n / t) ^ 3 * t ^ 3 ≤ n ^ 3 := by
    simpa [mul_pow] using Nat.pow_le_pow_left (Nat.div_mul_le_self n t) 3
  have hhigh : n ^ 3 < (n / t + 1) ^ 3 * t ^ 3 := by
    have h : n < (n / t + 1) * t :=
      (Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_self _)
    calc
      n ^ 3 < ((n / t + 1) * t) ^ 3 := Nat.pow_lt_pow_left h (by decide)
      _ = (n / t + 1) ^ 3 * t ^ 3 := by rw [mul_pow]
  have hnext : n ^ 3 < (n ^ 3 / (t ^ 3 * c) + 1) * (t ^ 3 * c) :=
    (Nat.div_lt_iff_lt_mul (Nat.mul_pos (pow_pos ht 3) hc)).mp (Nat.lt_succ_self _)
  have hprev : n ^ 3 / (t ^ 3 * c) * (t ^ 3 * c) ≤ n ^ 3 :=
    Nat.div_mul_le_self _ _
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a := t ^ 3)
    calc
      (n / t) ^ 3 * t ^ 3 ≤ n ^ 3 := hlow
      _ < (n ^ 3 / (t ^ 3 * c) + 1) * (t ^ 3 * c) := hnext
      _ = ((n ^ 3 / (t ^ 3 * c) + 1) * c) * t ^ 3 := by ring
  · apply Nat.lt_of_mul_lt_mul_right (a := t ^ 3)
    calc
      (n ^ 3 / (t ^ 3 * c) * c) * t ^ 3 = n ^ 3 / (t ^ 3 * c) * (t ^ 3 * c) := by ring
      _ ≤ n ^ 3 := hprev
      _ < (n / t + 1) ^ 3 * t ^ 3 := hhigh

private lemma cube_window_bounds (n L : ℕ) (hL : 4 ≤ L) :
    let a := n / 10 ^ (L - 4)
    let b := n ^ 3 / 10 ^ (3 * L - 4)
    a ^ 3 < (b + 1) * 10 ^ 8 ∧ b * 10 ^ 8 < (a + 1) ^ 3 := by
  have ht : 0 < 10 ^ (L - 4) := by positivity
  have hc : 0 < 10 ^ 8 := by positivity
  have h := cube_ratio_bounds n (10 ^ (L - 4)) (10 ^ 8) ht hc
  have heq : (10 ^ (L - 4)) ^ 3 * 10 ^ 8 = 10 ^ (3 * L - 4) := by
    calc
      (10 ^ (L - 4)) ^ 3 * 10 ^ 8 = 10 ^ ((L - 4) * 3) * 10 ^ 8 := by rw [pow_mul]
      _ = 10 ^ ((L - 4) * 3 + 8) := by rw [← pow_add]
      _ = 10 ^ (3 * L - 4) := by congr 1; omega
  dsimp only at h ⊢
  rwa [heq] at h

private lemma rev4_last9 {i j l : ℕ} (hi : i < 10) (hj : j < 10) (hl : l < 10) :
    rev4 (1000 * i + 100 * j + 10 * l + 9) = 9000 + 100 * l + 10 * j + i := by
  simp only [rev4]
  omega

private theorem sieve40 : ∀ (i : Fin 10) (x : Fin 4),
    let s := 1000 * i.val + 100 * (5 + x.val) + 69
    let a := rev4 s
    let b := rev4 (s ^ 3 % 10000)
    a ^ 3 < (b + 1) * 10 ^ 8 → b * 10 ^ 8 < (a + 1) ^ 3 → False := by
  decide +kernel

theorem branchA : H1 := by
  intro k hk hmod hpal hp hcube
  let L := (Nat.digits 10 k).length
  have hk0 : k ≠ 0 := by omega
  change k / 10 ^ (L - 3) = 965 ∨ k / 10 ^ (L - 3) = 966 ∨
    k / 10 ^ (L - 3) = 967 ∨ k / 10 ^ (L - 3) = 968 at hp
  have hL4 : 4 ≤ L := by
    by_contra hnot
    have hL3 : L ≤ 3 := by omega
    have hklt : k < 10 ^ L := (pow_bounds hk0 rfl).2
    have hle : 10 ^ L ≤ 1000 := by
      calc
        10 ^ L ≤ 10 ^ 3 := Nat.pow_le_pow_right (by decide) hL3
        _ = 1000 := by norm_num
    have hdiv : k / 10 ^ (L - 3) = k := by
      simp [Nat.sub_eq_zero_of_le hL3]
    rw [hdiv] at hp
    rcases hp with h | h | h | h <;> omega
  have ha_div : k / 10 ^ (L - 4) / 10 = k / 10 ^ (L - 3) := by
    rw [show L - 3 = (L - 4) + 1 by omega, pow_succ, Nat.div_div_eq_div_mul]
  have hp' : k / 10 ^ (L - 4) / 10 = 965 ∨ k / 10 ^ (L - 4) / 10 = 966 ∨
      k / 10 ^ (L - 4) / 10 = 967 ∨ k / 10 ^ (L - 4) / 10 = 968 := by
    rwa [ha_div]
  have hclo : 10 ^ (3 * L - 1) ≤ k ^ 3 := by
    have hkle : 965 * 10 ^ (L - 3) ≤ k := by
      have htop : 965 ≤ k / 10 ^ (L - 3) := by
        rcases hp with h | h | h | h <;> omega
      calc
        965 * 10 ^ (L - 3) ≤ (k / 10 ^ (L - 3)) * 10 ^ (L - 3) :=
          Nat.mul_le_mul_right _ htop
        _ ≤ k := Nat.div_mul_le_self _ _
    have hcube := Nat.pow_le_pow_left hkle 3
    rw [mul_pow] at hcube
    have hconst : 10 ^ (3 * L - 1) ≤ 965 ^ 3 * (10 ^ (L - 3)) ^ 3 := by
      rw [← pow_mul]
      have he : 3 * L - 1 = 8 + (L - 3) * 3 := by omega
      rw [he, pow_add]
      exact Nat.mul_le_mul_right _ (by norm_num)
    exact hconst.trans hcube
  have hchi : k ^ 3 < 10 ^ (3 * L) := by
    have hkhi : k < 10 ^ L := (pow_bounds hk0 rfl).2
    have h := Nat.pow_lt_pow_left hkhi (by decide : 3 ≠ 0)
    simpa [← pow_mul, Nat.mul_comm] using h
  have hclen : (Nat.digits 10 (k ^ 3)).length = 3 * L := by
    have lo := (Nat.lt_digits_length_iff (by decide : 1 < 10) _).mpr hclo
    have hi := (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr hchi
    omega
  let a := k / 10 ^ (L - 4)
  let b := k ^ 3 / 10 ^ (3 * L - 4)
  have hfit : a ^ 3 < (b + 1) * 10 ^ 8 ∧ b * 10 ^ 8 < (a + 1) ^ 3 :=
    cube_window_bounds k L hL4
  have hwinK : a = rev4 (k % 10000) := by
    apply top4_of_pal hk0 hpal
    dsimp [L]
    omega
  have hwinC : b = rev4 (k ^ 3 % 10000) := by
    apply top4_of_pal (pow_ne_zero 3 hk0) hcube
    omega
  have hmodpow : k ^ 3 % 10000 = (k % 10000) ^ 3 % 10000 := by
    rw [Nat.pow_mod]
  rw [hwinK, hwinC, hmodpow] at hfit
  let s := k % 10000
  have hslt : s < 10000 := Nat.mod_lt _ (by decide)
  have hs9 : s % 10 = 9 := by
    dsimp [s]
    rw [Nat.mod_mod_of_dvd _ (by decide : 10 ∣ 10000)]
    exact hmod
  let i := s / 1000
  let j := s / 100 % 10
  let l := s / 10 % 10
  have hi : i < 10 := by
    dsimp [i]
    omega
  have hj : j < 10 := Nat.mod_lt _ (by decide)
  have hl : l < 10 := Nat.mod_lt _ (by decide)
  have hs_decomp : s = 1000 * i + 100 * j + 10 * l + 9 := by
    dsimp [i, j, l]
    omega
  have ha_eq : a = 9000 + 100 * l + 10 * j + i := by
    rw [hwinK]
    change rev4 s = _
    rw [hs_decomp, rev4_last9 hi hj hl]
  have ha10 : a / 10 = 900 + 10 * l + j := by
    rw [ha_eq]
    omega
  have hl6 : l = 6 := by
    change a / 10 = 965 ∨ a / 10 = 966 ∨ a / 10 = 967 ∨ a / 10 = 968 at hp'
    rw [ha10] at hp'
    omega
  have hjlo : 5 ≤ j := by
    change a / 10 = 965 ∨ a / 10 = 966 ∨ a / 10 = 967 ∨ a / 10 = 968 at hp'
    rw [ha10] at hp'
    omega
  have hjhi : j ≤ 8 := by
    change a / 10 = 965 ∨ a / 10 = 966 ∨ a / 10 = 967 ∨ a / 10 = 968 at hp'
    rw [ha10] at hp'
    omega
  let x := j - 5
  have hx : x < 4 := by dsimp [x]; omega
  have hs_form : s = 1000 * i + 100 * (5 + x) + 69 := by
    dsimp [x]
    omega
  change rev4 s ^ 3 < (rev4 (s ^ 3 % 10000) + 1) * 10 ^ 8 ∧
    rev4 (s ^ 3 % 10000) * 10 ^ 8 < (rev4 s + 1) ^ 3 at hfit
  rw [hs_form] at hfit
  exact sieve40 ⟨i, hi⟩ ⟨x, hx⟩ hfit.1 hfit.2

end OMA.R_oeis_a191355_R1_H3_R1

theorem OMA.solution : OMA.R_oeis_a191355_R1_H3_R1.H1 :=
  OMA.R_oeis_a191355_R1_H3_R1.branchA
