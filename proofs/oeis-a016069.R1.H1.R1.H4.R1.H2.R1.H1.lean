import OMAReductions.R_oeis_a016069_R1_H1_R1_H4_R1_H2_R1

/-!
# Excluding two-digit squares of length 15 through 28 ending in 3 (OEIS A016069)

Proves `OMA.R_oeis_a016069_R1_H1_R1_H4_R1_H2_R1.H1`: no integer `k` with `k % 10 = 3` and
`10^(L - 1) ≤ k^2 < 10^L` (`15 ≤ L ≤ 28`) has all decimal digits of `k^2` in `{a, 9}` for
`a ∈ {0, 2, 4, 6, 8}`. Since `10^7 ≤ k < 10^14`, lifting `k` digit-by-digit modulo `10^m`
gives exactly two valid lifts at each step (as `6 * d` has fixed parity mod 10 and is invertible
mod 5), yielding `2^13 = 8192` candidate roots per alphabet `a`, each ruled out by inspecting
the upper 14 digits `k^2 / 10^14`.
-/

namespace OEISA016069H1Proof

open OMA.R_oeis_a016069_R1_H1_R1_H4_R1_H2_R1

private def allDigitsOk (a : ℕ) : ℕ → ℕ → Bool
  | 0, x => x == 0
  | fuel + 1, x =>
    if x == 0 then true
    else (x % 10 == a || x % 10 == 9) && allDigitsOk a fuel (x / 10)

private lemma allDigitsOk_div_pow (a x : ℕ)
    (hdig : ∀ d ∈ Nat.digits 10 x, d = a ∨ d = 9) :
    ∀ fuel m, x / 10 ^ m < 10 ^ fuel → allDigitsOk a fuel (x / 10 ^ m) = true
  | 0, m, hlt => by
    have hz : x / 10 ^ m = 0 := by simpa using hlt
    simp [allDigitsOk, hz]
  | fuel + 1, m, hlt => by
    unfold allDigitsOk
    by_cases hz : x / 10 ^ m = 0
    · simp [hz]
    · rw [if_neg (by simpa using hz)]
      have hge : 10 ^ m ≤ x := by
        by_contra hlt'
        exact hz (Nat.div_eq_of_lt (Nat.lt_of_not_ge hlt'))
      have hd := hdig _ (digit_mem_of_pow_le hge)
      have hbool : (x / 10 ^ m % 10 == a || x / 10 ^ m % 10 == 9) = true := by
        simp only [Bool.or_eq_true, beq_iff_eq]
        exact hd
      rw [hbool, Bool.true_and]
      have hdiv : x / 10 ^ m / 10 = x / 10 ^ (m + 1) := by
        rw [Nat.div_div_eq_div_mul, pow_succ]
      rw [hdiv]
      apply allDigitsOk_div_pow a x hdig fuel (m + 1)
      rw [← hdiv, Nat.div_lt_iff_lt_mul (by decide)]
      simpa [pow_succ] using hlt

private def nextDigit (a c : ℕ) : ℕ :=
  let target := if c % 2 == 0 then a else 9
  (2 * (((target + 10 - c) % 10) / 2)) % 5

private lemma nextDigit_sound :
    ∀ a ∈ ([0, 2, 4, 6, 8] : List ℕ), ∀ c < 10, ∀ d < 10,
      ((c + 6 * d) % 10 = a ∨ (c + 6 * d) % 10 = 9) →
        d = nextDigit a c ∨ d = nextDigit a c + 5 := by decide

private lemma sq_digit_step {k m : ℕ} (hm : 1 ≤ m) (hk : k % 10 = 3) :
    (k ^ 2 / 10 ^ m) % 10 =
      (((k % 10 ^ m) * (k % 10 ^ m) / 10 ^ m) % 10 + 6 * ((k / 10 ^ m) % 10)) % 10 := by
  set p := 10 ^ m
  set r := k % p
  set d := (k / p) % 10
  set q := (k / p) / 10
  have hp_pos : 0 < p := by positivity
  have hp10 : p = 10 * 10 ^ (m - 1) := by
    have hm' : m = (m - 1) + 1 := by omega
    conv_lhs => rw [show p = 10 ^ m from rfl, hm', pow_succ']
  set p' := 10 ^ (m - 1)
  have hr10 : r % 10 = 3 := by
    have hdvd : 10 ∣ p := ⟨p', hp10⟩
    rw [show r = k % p from rfl, Nat.mod_mod_of_dvd k hdvd, hk]
  have hr_eq : r = 10 * (r / 10) + 3 := by
    have := Nat.div_add_mod r 10
    omega
  set r' := r / 10
  have hk_eq : k = r + d * p + 10 * p * q := by
    have h1 : k = p * (k / p) + r := (Nat.div_add_mod k p).symm
    have h2 : k / p = 10 * q + d := (Nat.div_add_mod (k / p) 10).symm
    rw [h1, h2]
    ring
  have hsq : k ^ 2 = r * r + p * (6 * d +
      10 * (2 * r' * d + d * d * p' + 2 * (r + d * p) * q + 10 * p * q * q)) := by
    have h1 : k ^ 2 = r * r + p * (2 * r * d + d * d * p + 20 * (r + d * p) * q + 100 * p * q * q) := by
      rw [hk_eq]; ring
    rw [h1]
    congr 1
    congr 1
    rw [hr_eq, hp10]
    ring
  rw [hsq, Nat.add_mul_div_left _ _ hp_pos]
  simp only [Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod]

private def checkTree (a : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, r => r < 10 ^ 7 || !allDigitsOk a 14 (r * r / 10 ^ 14)
  | j + 1, p10, r =>
    let c := (r * r / p10) % 10
    let d1 := nextDigit a c
    checkTree a j (10 * p10) (r + d1 * p10) &&
    checkTree a j (10 * p10) (r + (d1 + 5) * p10)

private lemma checkTree_sound (a : ℕ) (ha : a ∈ ([0, 2, 4, 6, 8] : List ℕ))
    (k : ℕ) (hk3 : k % 10 = 3) (hlo : 10 ^ 7 ≤ k) (hhi : k < 10 ^ 14)
    (hdig : ∀ d ∈ Nat.digits 10 (k ^ 2), d = a ∨ d = 9) :
    ∀ j m, 1 ≤ m → m + j = 14 → checkTree a j (10 ^ m) (k % 10 ^ m) = true → False
  | 0, m, _, hmj, hchk => by
    have hm : m = 14 := by omega
    subst hm
    have hmod : k % 10 ^ 14 = k := Nat.mod_eq_of_lt hhi
    simp only [checkTree, hmod, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hchk
    rcases hchk with hlt | hbad
    · omega
    · have hksq : k ^ 2 / 10 ^ 14 < 10 ^ 14 := by
        rw [Nat.div_lt_iff_lt_mul (by decide)]
        have : k * k < 10 ^ 14 * 10 ^ 14 := Nat.mul_lt_mul'' hhi hhi
        simpa [sq] using this
      have hok := allDigitsOk_div_pow a (k ^ 2) hdig 14 14 hksq
      rw [sq] at hok
      rw [hok] at hbad
      exact Bool.noConfusion hbad
  | j + 1, m, hm, hmj, hchk => by
    simp only [checkTree, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hleft, hright⟩
    have hpow_le : 10 ^ m ≤ k ^ 2 := by
      have h1 : 10 ^ m ≤ 10 ^ 14 := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 10 ^ 14 ≤ k ^ 2 := by
        have : 10 ^ 7 * 10 ^ 7 ≤ k * k := Nat.mul_le_mul hlo hlo
        simpa [sq] using this
      omega
    have hdm : (k ^ 2 / 10 ^ m) % 10 = a ∨ (k ^ 2 / 10 ^ m) % 10 = 9 :=
      hdig _ (digit_mem_of_pow_le hpow_le)
    rw [sq_digit_step hm hk3] at hdm
    have hd_lt : (k / 10 ^ m) % 10 < 10 := Nat.mod_lt _ (by decide)
    have hc_lt : ((k % 10 ^ m) * (k % 10 ^ m) / 10 ^ m) % 10 < 10 := Nat.mod_lt _ (by decide)
    have hbranch := nextDigit_sound a ha _ hc_lt _ hd_lt hdm
    have hmod_succ : k % 10 ^ (m + 1) = k % 10 ^ m + ((k / 10 ^ m) % 10) * 10 ^ m := by
      have h1 : k = 10 ^ m * (k / 10 ^ m) + k % 10 ^ m := (Nat.div_add_mod k (10 ^ m)).symm
      have h2 : k / 10 ^ m = 10 * ((k / 10 ^ m) / 10) + (k / 10 ^ m) % 10 :=
        (Nat.div_add_mod (k / 10 ^ m) 10).symm
      have h3 : k = (k % 10 ^ m + ((k / 10 ^ m) % 10) * 10 ^ m) +
          10 ^ (m + 1) * ((k / 10 ^ m) / 10) := by
        conv_lhs => rw [h1, h2]
        rw [pow_succ]; ring
      have hlt_rem : k % 10 ^ m + ((k / 10 ^ m) % 10) * 10 ^ m < 10 ^ (m + 1) := by
        have hr_lt : k % 10 ^ m < 10 ^ m := Nat.mod_lt _ (by positivity)
        have : ((k / 10 ^ m) % 10 + 1) * 10 ^ m ≤ 10 * 10 ^ m :=
          Nat.mul_le_mul_right _ (by omega)
        rw [pow_succ']
        linarith
      conv_lhs => rw [h3]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_rem]
    have h10p : 10 * 10 ^ m = 10 ^ (m + 1) := by rw [pow_succ']
    rcases hbranch with hd1 | hd2
    · rw [h10p, ← hd1, ← hmod_succ] at hleft
      exact checkTree_sound a ha k hk3 hlo hhi hdig j (m + 1) (by omega) (by omega) hleft
    · rw [h10p, ← hd2, ← hmod_succ] at hright
      exact checkTree_sound a ha k hk3 hlo hhi hdig j (m + 1) (by omega) (by omega) hright

private lemma checkTree_split (a j p10 r : ℕ)
    (h1 : checkTree a j (10 * p10) (r + nextDigit a ((r * r / p10) % 10) * p10) = true)
    (h2 : checkTree a j (10 * p10) (r + (nextDigit a ((r * r / p10) % 10) + 5) * p10) = true) :
    checkTree a (j + 1) p10 r = true := by
  simp only [checkTree, Bool.and_eq_true]
  exact ⟨h1, h2⟩

private lemma check_a0 : checkTree 0 13 10 3 = true := by
  apply checkTree_split; · apply checkTree_split <;> decide
  · apply checkTree_split <;> decide

private lemma check_a2 : checkTree 2 13 10 3 = true := by
  apply checkTree_split; · apply checkTree_split <;> decide
  · apply checkTree_split <;> decide

private lemma check_a4 : checkTree 4 13 10 3 = true := by
  apply checkTree_split; · apply checkTree_split <;> decide
  · apply checkTree_split <;> decide

private lemma check_a6 : checkTree 6 13 10 3 = true := by
  apply checkTree_split; · apply checkTree_split <;> decide
  · apply checkTree_split <;> decide

private lemma check_a8 : checkTree 8 13 10 3 = true := by
  apply checkTree_split; · apply checkTree_split <;> decide
  · apply checkTree_split <;> decide

end OEISA016069H1Proof

theorem OMA.solution : OMA.R_oeis_a016069_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro a L k ha hL1 hL2 hlo_sq hhi_sq hk3 hdig
  have h14 : 10 ^ 14 ≤ k ^ 2 := le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hlo_sq
  have h28 : k ^ 2 < 10 ^ 28 := lt_of_lt_of_le hhi_sq (Nat.pow_le_pow_right (by decide) hL2)
  have hlo : 10 ^ 7 ≤ k := by
    by_contra hlt
    have hk_lt : k < 10 ^ 7 := Nat.lt_of_not_ge hlt
    have hmul : k ^ 2 < 10 ^ 14 := by
      calc k ^ 2 = k * k := sq k
        _ < 10 ^ 7 * 10 ^ 7 := Nat.mul_lt_mul'' hk_lt hk_lt
        _ = 10 ^ 14 := by norm_num
    omega
  have hhi : k < 10 ^ 14 := by
    by_contra hge
    have hk_ge : 10 ^ 14 ≤ k := Nat.le_of_not_lt hge
    have hmul : 10 ^ 28 ≤ k ^ 2 := by
      calc 10 ^ 28 = 10 ^ 14 * 10 ^ 14 := by norm_num
        _ ≤ k * k := Nat.mul_le_mul hk_ge hk_ge
        _ = k ^ 2 := (sq k).symm
    omega
  have hchk : OEISA016069H1Proof.checkTree a 13 (10 ^ 1) (k % 10 ^ 1) = true := by
    rw [pow_one, hk3]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact OEISA016069H1Proof.check_a0
    · exact OEISA016069H1Proof.check_a2
    · exact OEISA016069H1Proof.check_a4
    · exact OEISA016069H1Proof.check_a6
    · exact OEISA016069H1Proof.check_a8
  exact OEISA016069H1Proof.checkTree_sound a ha k hk3 hlo hhi hdig 13 1 le_rfl rfl hchk
