import OMAReductions.R_oeis_a217157_R2

-- Credit: @k-karthik-pai
namespace OMA.R_oeis_a217157_R2_H1_R1

open OMA.S_oeis_a217157

/-- The digits at positions i and i+1 counted from the units column. -/
private def equalPair (v i : ℕ) : Bool :=
  decide (v / 10^i % 10 = v / 10^(i+1) % 10)

private def suffixHit (width r : ℕ) : Bool :=
  (List.range 15).any fun k =>
    (List.range (width-1)).any fun i => equalPair (r^(k+1) % 10^width) i

/-- Start with a prescribed two-digit ending. Append a digit only when the
new suffix still has no repeated pair in any of the first fifteen powers. -/
private def survivors (ending : ℕ) : ℕ → List ℕ
  | 0 => [ending]
  | d+1 =>
    ((survivors ending d).flatMap fun r =>
      (List.range 10).map fun j => r + j*10^(d+2)).filter
        (fun r => ! suffixHit (d+3) r)

private theorem repeated {v i : ℕ} (size : 10^(i+1) ≤ v) (hit : equalPair v i = true) :
    HasRepeatedDigit v := by
  have hi : i+1 < (Nat.digits 10 v).length :=
    (Nat.lt_digits_length_iff (by decide) v).mpr size
  refine ⟨i, hi, ?_⟩
  have entry (j : ℕ) (hj : j < (Nat.digits 10 v).length) :
      (Nat.digits 10 v)[j] = v / 10^j % 10 := by
    rw [← List.getD_eq_getElem _ 0 hj]
    exact Nat.getD_digits v j (by decide)
  rw [entry i (by omega), entry (i+1) hi]
  exact of_decide_eq_true hit

private theorem digit_eq {x y w i : ℕ} (hi : i < w)
    (same : x % 10^w = y % 10^w) :
    x / 10^i % 10 = y / 10^i % 10 := by
  have dvd : 10^i * 10 ∣ (10 : ℕ)^w := by
    rw [← pow_succ]
    exact pow_dvd_pow _ (by omega)
  rw [← Nat.mod_mul_right_div_self x (10^i) 10, ← Nat.mod_mul_right_div_self y (10^i) 10,
    ← Nat.mod_mod_of_dvd x dvd, ← Nat.mod_mod_of_dvd y dvd, same]

private theorem suffixSound {n w : ℕ} (hn : 1 ≤ n) (large : 10^(w-1) ≤ n)
    (hit : suffixHit w (n % 10^w) = true) :
    ∃ k, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k) := by
  obtain ⟨k, hk, hx⟩ := List.any_eq_true.mp hit
  obtain ⟨i, hi, hpair⟩ := List.any_eq_true.mp hx
  have ik := List.mem_range.mp hi
  have rk := List.mem_range.mp hk
  have hm : ((n % 10^w)^(k+1) % 10^w) % 10^w = n^(k+1) % 10^w := by
    rw [Nat.mod_mod]
    exact (Nat.mod_modEq n _).pow _
  refine ⟨k+1, by omega, by omega, repeated (i := i) ?_ ?_⟩
  · have le : 10^(i+1) ≤ 10^(w-1) := Nat.pow_le_pow_right (by decide) (by omega)
    have powle : n ≤ n^(k+1) := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < n) (by omega : 1 ≤ k+1)
    exact le.trans (large.trans powle)
  · unfold equalPair at hpair ⊢
    rw [← digit_eq (by omega : i < w) hm, ← digit_eq (by omega : i+1 < w) hm]
    exact hpair

private theorem memSurvivors {n : ℕ} (hn : 10^6 ≤ n)
    (nosol : ¬ ∃ k, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k)) :
    ∀ d ≤ 5, n % 10^(d+2) ∈ survivors (n%100) d := by
  intro d
  induction d with
  | zero => simp [survivors]
  | succ d ih =>
    intro hd
    have hr := ih (by omega)
    let m := (10 : ℕ)^(d+2)
    have mpos : 0 < m := by dsimp [m]; positivity
    let v := n % (10*m)
    have hv : v < 10*m := Nat.mod_lt _ (by positivity)
    have hdigit : v/m < 10 := (Nat.div_lt_iff_lt_mul mpos).mpr hv
    have hvsmall : v % m = n % m := by
      apply Nat.mod_mod_of_dvd
      exact dvd_mul_left m 10
    have hreassemble : n%m + v/m*m = v := by
      rw [← hvsmall, Nat.mul_comm (v/m)]
      exact Nat.mod_add_div v m
    have hv_eq : n % 10^(d+2+1) = v := by
      rw [pow_succ, Nat.mul_comm]
    change n % 10^(d+2+1) ∈ survivors (n%100) (d+1)
    rw [hv_eq, survivors]
    apply List.mem_filter.mpr
    refine ⟨List.mem_flatMap.mpr ⟨n % m, hr, List.mem_map.mpr
      ⟨v/m, List.mem_range.mpr hdigit, hreassemble⟩⟩, ?_⟩
    have hfalse : suffixHit (d+3) v = false := by
      cases hh : suffixHit (d+3) v
      · rfl
      · have large : 10^(d+3-1) ≤ n := by
          exact (Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) (by omega : d+3-1 ≤ 6)).trans hn
        rw [← hv_eq] at hh
        exact (nosol (suffixSound (by omega : 1 ≤ n) large hh)).elim
    simp [hfalse]

private def smallHit (n : ℕ) : Bool :=
  (List.range 4).any fun k =>
    (List.range 29).any fun i =>
      decide (10^(i+7) ≤ n^(k+2)) && equalPair (n^(k+2)) (i+6)

private theorem smallSound {n : ℕ} (hit : smallHit n = true) :
    ∃ k, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k) := by
  obtain ⟨k, hk, h⟩ := List.any_eq_true.mp hit
  obtain ⟨i, _, hi⟩ := List.any_eq_true.mp h
  have hk' := List.mem_range.mp hk
  simp only [Bool.and_eq_true] at hi
  obtain ⟨hsize, heq⟩ := hi
  exact ⟨k+2, by omega, by omega, repeated (of_decide_eq_true hsize) heq⟩

private def intervalCheck (ending : ℕ) : Bool :=
  (survivors ending 5).all fun n => decide (n < 10^6) || smallHit n

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem covered0 : intervalCheck 0 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem covered1 : intervalCheck 2 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem covered2 : intervalCheck 4 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem covered3 : intervalCheck 6 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem covered4 : intervalCheck 8 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem covered5 : intervalCheck 10 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem covered6 : intervalCheck 12 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem covered7 : intervalCheck 14 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem covered8 : intervalCheck 16 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem covered9 : intervalCheck 18 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem covered10 : intervalCheck 20 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem covered11 : intervalCheck 22 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem covered12 : intervalCheck 24 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem covered13 : intervalCheck 26 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem covered14 : intervalCheck 28 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem covered15 : intervalCheck 30 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem covered16 : intervalCheck 32 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem covered17 : intervalCheck 34 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem covered18 : intervalCheck 36 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem covered19 : intervalCheck 38 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem covered20 : intervalCheck 40 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem covered21 : intervalCheck 42 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem covered22 : intervalCheck 44 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem covered23 : intervalCheck 46 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem covered24 : intervalCheck 48 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem covered25 : intervalCheck 50 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem covered26 : intervalCheck 52 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem covered27 : intervalCheck 54 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem covered28 : intervalCheck 56 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem covered29 : intervalCheck 58 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem covered30 : intervalCheck 60 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem covered31 : intervalCheck 62 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem covered32 : intervalCheck 64 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem covered33 : intervalCheck 66 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem covered34 : intervalCheck 68 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem covered35 : intervalCheck 70 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem covered36 : intervalCheck 72 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem covered37 : intervalCheck 74 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem covered38 : intervalCheck 76 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem covered39 : intervalCheck 78 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem covered40 : intervalCheck 80 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem covered41 : intervalCheck 82 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem covered42 : intervalCheck 84 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem covered43 : intervalCheck 86 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem covered44 : intervalCheck 88 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem covered45 : intervalCheck 90 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem covered46 : intervalCheck 92 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem covered47 : intervalCheck 94 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem covered48 : intervalCheck 96 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem covered49 : intervalCheck 98 = true := by decide +kernel

private theorem allCovered (j : ℕ) (hj : j < 50) : intervalCheck (2*j) = true := by
  interval_cases j
  · exact covered0
  · exact covered1
  · exact covered2
  · exact covered3
  · exact covered4
  · exact covered5
  · exact covered6
  · exact covered7
  · exact covered8
  · exact covered9
  · exact covered10
  · exact covered11
  · exact covered12
  · exact covered13
  · exact covered14
  · exact covered15
  · exact covered16
  · exact covered17
  · exact covered18
  · exact covered19
  · exact covered20
  · exact covered21
  · exact covered22
  · exact covered23
  · exact covered24
  · exact covered25
  · exact covered26
  · exact covered27
  · exact covered28
  · exact covered29
  · exact covered30
  · exact covered31
  · exact covered32
  · exact covered33
  · exact covered34
  · exact covered35
  · exact covered36
  · exact covered37
  · exact covered38
  · exact covered39
  · exact covered40
  · exact covered41
  · exact covered42
  · exact covered43
  · exact covered44
  · exact covered45
  · exact covered46
  · exact covered47
  · exact covered48
  · exact covered49

private def sharedAdjacent : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, lo, hi =>
    if lo < 10 then false
    else decide (lo = hi ∧ lo % 10 = lo / 10 % 10) ||
      sharedAdjacent fuel (lo / 10) (hi / 10)

private def prefixTest (a : ℕ) : Bool :=
  (List.range 15).any fun k => sharedAdjacent 90 (a ^ (k + 1)) ((a + 1) ^ (k + 1) - 1)

def H1 : Prop := ∀ n a shift : ℕ, 10^7 ≤ n → (n%10 = 2 ∨ n%10 = 4) →
  10000 ≤ a → a < 100000 → a * 10^shift ≤ n → n < (a+1) * 10^shift →
  prefixTest a = false → n % 10^7 ∈ survivors (n%100) 5 →
  ∃ k, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k)

def H2 : Prop := ∀ n a shift : ℕ, 10^7 ≤ n → (n%10 = 6 ∨ n%10 = 8) →
  10000 ≤ a → a < 100000 → a * 10^shift ≤ n → n < (a+1) * 10^shift →
  prefixTest a = false → n % 10^7 ∈ survivors (n%100) 5 →
  ∃ k, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k)

theorem main : H1 → H2 → OMA.R_oeis_a217157_R2.H1 := by
  intro h1 h2 n a shift hn even alo ahi lo hi _ pre
  by_contra h
  have mem : n % 10^7 ∈ survivors (n%100) 5 := memSurvivors hn h 5 (by decide)
  have endings : n%10 = 0 ∨ n%10 = 2 ∨ n%10 = 4 ∨ n%10 = 6 ∨ n%10 = 8 := by omega
  have halved : 2 * (n%100 / 2) = n%100 := by omega
  have checked : intervalCheck (n%100) = true :=
    halved ▸ allCovered (n%100 / 2) (by omega)
  by_cases hlarge : 10^7 ≤ n
  · rcases endings with zero | two | four | six | eight
    · have hit : suffixHit 2 (n % 10^2) = true := by
        apply List.any_eq_true.mpr
        refine ⟨1, by decide, List.any_eq_true.mpr ⟨0, by decide, ?_⟩⟩
        have d10 : 10 ∣ n % 10^2 := by omega
        obtain ⟨q, hq⟩ := d10
        have d : 100 ∣ (n % 10^2)^2 := by
          refine ⟨q^2, ?_⟩
          rw [hq]
          ring
        have hz : (n % 10^2)^2 % 10^2 = 0 := Nat.mod_eq_zero_of_dvd d
        change equalPair ((n % 10^2)^2 % 10^2) 0 = true
        rw [hz]
        decide
      exact h (suffixSound (by omega) (by omega) hit)
    · exact h (h1 n a shift hlarge (Or.inl two) alo ahi lo hi pre mem)
    · exact h (h1 n a shift hlarge (Or.inr four) alo ahi lo hi pre mem)
    · exact h (h2 n a shift hlarge (Or.inl six) alo ahi lo hi pre mem)
    · exact h (h2 n a shift hlarge (Or.inr eight) alo ahi lo hi pre mem)
  · have nmem : n ∈ survivors (n%100) 5 := by
      simpa only [Nat.mod_eq_of_lt (by omega : n < 10^7)] using mem
    have checks := List.all_eq_true.mp checked n nmem
    simp only [Bool.or_eq_true] at checks
    rcases checks with small | solved
    · have : n < 10^6 := of_decide_eq_true small
      omega
    · exact h (smallSound solved)

end OMA.R_oeis_a217157_R2_H1_R1




