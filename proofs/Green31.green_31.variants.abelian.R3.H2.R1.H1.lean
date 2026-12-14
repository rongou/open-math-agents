import OMAReductions.R_Green31_green_31_variants_abelian_R3_H2_R1

-- Step Green31.green_31.variants.abelian.R3.H2.R1.H1: hypothesis H1 of reduction Green31.green_31.variants.abelian.R3.H2.R1
-- Credit: @MatEE404
-- H1 := for every n > 0, ZMod n contains a group-Sidon set with at least sqrt(n) / 4 elements.
-- Proof: for n < 16 take {0}. Otherwise let s = sqrt n, m = s / 4 and take a Bertrand prime
-- m < p <= 2 m. The Erdos-Turan set a k = 2 p k + (k^2 mod p), k < p, lies below 2 p^2, so all
-- pair sums lie below 4 p^2 <= n and do not wrap. Equal pair sums give i + j = k + l and
-- i^2 + j^2 = k^2 + l^2 mod p, hence 2 (i - k) (i - l) = 0 mod p; p = 2 is checked by cases.

namespace OMA.Green31SidonZMod

def et (p k : ℕ) : ℕ := 2 * p * k + k ^ 2 % p

theorem et_lt (p k : ℕ) (hk : k < p) : et p k < 2 * p * p := by
  unfold et
  have hp : 0 < p := by omega
  have hr := Nat.mod_lt (k ^ 2) hp
  have h1 := Nat.mul_le_mul_left (2 * p) (show k + 1 ≤ p by omega)
  nlinarith

theorem split_eq (P A B C D : ℕ) (hB : B < P) (hD : D < P)
    (h : P * A + B = P * C + D) : A = C ∧ B = D := by
  rcases lt_trichotomy A C with hlt | heq | hgt
  · exfalso
    have := Nat.mul_le_mul_left P (show A + 1 ≤ C by omega)
    nlinarith
  · subst heq
    exact ⟨rfl, Nat.add_left_cancel h⟩
  · exfalso
    have := Nat.mul_le_mul_left P (show C + 1 ≤ A by omega)
    nlinarith

theorem nat_sidon (p : ℕ) (hp : p.Prime) (i j k l : ℕ) (hi : i < p) (hj : j < p) (hk : k < p)
    (hl : l < p) (h : et p i + et p j = et p k + et p l) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  have hpos : 0 < p := hp.pos
  have key : 2 * p * (i + j) + (i ^ 2 % p + j ^ 2 % p) =
      2 * p * (k + l) + (k ^ 2 % p + l ^ 2 % p) := by
    calc 2 * p * (i + j) + (i ^ 2 % p + j ^ 2 % p) = et p i + et p j := by unfold et; ring
      _ = et p k + et p l := h
      _ = 2 * p * (k + l) + (k ^ 2 % p + l ^ 2 % p) := by unfold et; ring
  have ri := Nat.mod_lt (i ^ 2) hpos
  have rj := Nat.mod_lt (j ^ 2) hpos
  have rk := Nat.mod_lt (k ^ 2) hpos
  have rl := Nat.mod_lt (l ^ 2) hpos
  obtain ⟨hs, hr⟩ := split_eq (2 * p) _ _ _ _ (by omega) (by omega) key
  by_cases hp2 : p = 2
  · subst hp2
    interval_cases i <;> interval_cases j <;> interval_cases k <;> interval_cases l <;> omega
  haveI := Fact.mk hp
  have hmod : ((i ^ 2 + j ^ 2 : ℕ) : ZMod p) = ((k ^ 2 + l ^ 2 : ℕ) : ZMod p) := by
    rw [ZMod.natCast_eq_natCast_iff', Nat.add_mod, hr, ← Nat.add_mod]
  push_cast at hmod
  have hs' : (i : ZMod p) + j = k + l := by exact_mod_cast congrArg (Nat.cast : ℕ → ZMod p) hs
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h0' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp h0'
    have := Nat.le_of_dvd (by norm_num) hd
    have := hp.two_le
    omega
  have hj' : (j : ZMod p) = k + l - i := by linear_combination hs'
  rw [hj'] at hmod
  have key2 : (2 : ZMod p) * (((i : ZMod p) - k) * ((i : ZMod p) - l)) = 0 := by
    linear_combination hmod
  rcases mul_eq_zero.mp ((mul_eq_zero.mp key2).resolve_left h2) with h3 | h3
  · left
    have h4 : (i : ZMod p) = k := by linear_combination h3
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hk] at h4
    omega
  · right
    have h4 : (i : ZMod p) = l := by linear_combination h3
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hl] at h4
    omega

end OMA.Green31SidonZMod

open OMA.Green31SidonZMod in
theorem OMA.solution : OMA.R_Green31_green_31_variants_abelian_R3_H2_R1.H1 := by
  intro n hn
  classical
  haveI : NeZero n := ⟨by omega⟩
  by_cases hsmall : n < 16
  · refine ⟨{0}, ?_, ?_⟩
    · intro a b c d ha hb hc hd _
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb hc hd
      subst ha hb hc hd
      exact Or.inl ⟨rfl, rfl⟩
    · rw [Finset.card_singleton]
      have h4 : Real.sqrt (n : ℝ) ≤ 4 := by
        rw [Real.sqrt_le_left (by norm_num)]
        have : (n : ℝ) ≤ 16 := by exact_mod_cast hsmall.le
        linarith
      push_cast
      linarith
  · set s := Nat.sqrt n with hs
    have hs16 : 4 ≤ s := by
      rw [hs, Nat.le_sqrt]
      omega
    obtain ⟨p, hp, hmp, hp2m⟩ := Nat.exists_prime_lt_and_le_two_mul (s / 4) (by omega)
    have hsn : s ^ 2 ≤ n := Nat.sqrt_le' n
    have hns : n < (s + 1) ^ 2 := Nat.lt_succ_sqrt' n
    have h4p : 4 * p * p ≤ n := by
      have h1 : 2 * p ≤ s := by omega
      have h2 := Nat.mul_le_mul h1 h1
      nlinarith
    refine ⟨(Finset.range p).image (fun k => ((et p k : ℕ) : ZMod n)), ?_, ?_⟩
    · intro a b c d ha hb hc hd h
      simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at ha hb hc hd
      obtain ⟨i, hi, rfl⟩ := ha
      obtain ⟨j, hj, rfl⟩ := hb
      obtain ⟨k, hk, rfl⟩ := hc
      obtain ⟨l, hl, rfl⟩ := hd
      have hcast : ((et p i + et p j : ℕ) : ZMod n) = ((et p k + et p l : ℕ) : ZMod n) := by
        push_cast
        exact h
      have ei := et_lt p i hi
      have ej := et_lt p j hj
      have ek := et_lt p k hk
      have el := et_lt p l hl
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by nlinarith),
        Nat.mod_eq_of_lt (by nlinarith)] at hcast
      rcases nat_sidon p hp i j k l hi hj hk hl hcast with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h1 h2
        exact Or.inl ⟨rfl, rfl⟩
      · subst h1 h2
        exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · have hinj : Set.InjOn (fun k => ((et p k : ℕ) : ZMod n)) (Finset.range p : Set ℕ) := by
        intro x hx y hy hxy
        simp only [Finset.coe_range, Set.mem_Iio] at hx hy
        have ex := et_lt p x hx
        have ey := et_lt p y hy
        have hxy' : ((et p x : ℕ) : ZMod n) = ((et p y : ℕ) : ZMod n) := hxy
        rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by nlinarith),
          Nat.mod_eq_of_lt (by nlinarith)] at hxy'
        have hxy2 : 2 * p * x = 2 * p * y := by
          have rx := Nat.mod_lt (x ^ 2) (show 0 < p by omega)
          have ry := Nat.mod_lt (y ^ 2) (show 0 < p by omega)
          unfold et at hxy'
          have := split_eq (2 * p) x (x ^ 2 % p) y (y ^ 2 % p) (by omega) (by omega) hxy'
          rw [this.1]
        exact Nat.eq_of_mul_eq_mul_left (by omega) hxy2
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
      have hlt : Real.sqrt (n : ℝ) < (s : ℝ) + 1 := by
        rw [Real.sqrt_lt' (by positivity)]
        exact_mod_cast hns
      have hsp : s + 1 ≤ 4 * p := by omega
      have hsp' : (s : ℝ) + 1 ≤ 4 * (p : ℝ) := by exact_mod_cast hsp
      linarith
