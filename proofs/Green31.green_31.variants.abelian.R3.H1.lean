import OMAReductions.R_Green31_green_31_variants_abelian_R3

/-!
Step H1 of reduction R3 for Green's Open Problem 31 (the cyclic case).
Credit: @bigdegenenergy

Erdős–Turán construction: for a prime `p ≥ 3` with `4 p² ≤ n`, the set
`{2 p k + (k² mod p) : k < p}` is a Sidon set in `ℕ` with all elements `< 2p²`.
So it has no wraparound in `ZMod n`. Bertrand's postulate gives `p` with `p ≥ (√n)/4`.
-/

namespace OMA.H1Green31Cyclic

def f (p k : ℕ) : ℕ := 2 * p * k + k ^ 2 % p

theorem key (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (i j k l : ℕ) (hi : i < p) (hj : j < p)
    (hk : k < p) (hl : l < p) (h : f p i + f p j = f p k + f p l) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  have ri := Nat.mod_lt (i ^ 2) hp.pos
  have rj := Nat.mod_lt (j ^ 2) hp.pos
  have rk := Nat.mod_lt (k ^ 2) hp.pos
  have rl := Nat.mod_lt (l ^ 2) hp.pos
  unfold f at h
  have hs : i + j = k + l := by
    rcases lt_trichotomy (i + j) (k + l) with hlt | heq | hgt
    · exfalso
      have : 2 * p * (i + j + 1) ≤ 2 * p * (k + l) := Nat.mul_le_mul_left _ hlt
      have e1 : 2 * p * (i + j + 1) = 2 * p * i + 2 * p * j + 2 * p := by ring
      have e2 : 2 * p * (k + l) = 2 * p * k + 2 * p * l := by ring
      rw [e1, e2] at this
      omega
    · exact heq
    · exfalso
      have : 2 * p * (k + l + 1) ≤ 2 * p * (i + j) := Nat.mul_le_mul_left _ hgt
      have e1 : 2 * p * (k + l + 1) = 2 * p * k + 2 * p * l + 2 * p := by ring
      have e2 : 2 * p * (i + j) = 2 * p * i + 2 * p * j := by ring
      rw [e1, e2] at this
      omega
  have hr : i ^ 2 % p + j ^ 2 % p = k ^ 2 % p + l ^ 2 % p := by
    have : 2 * p * (i + j) = 2 * p * (k + l) := by rw [hs]
    have e1 : 2 * p * (k + l) = 2 * p * k + 2 * p * l := by ring
    have e2 : 2 * p * (i + j) = 2 * p * i + 2 * p * j := by ring
    rw [e1, e2] at this
    omega
  haveI := Fact.mk hp
  have e1 : ((i : ZMod p) + j) = k + l := by exact_mod_cast congrArg (Nat.cast : ℕ → ZMod p) hs
  have e2 : ((i : ZMod p) ^ 2 + (j : ZMod p) ^ 2) = (k : ZMod p) ^ 2 + (l : ZMod p) ^ 2 := by
    have := congrArg (Nat.cast : ℕ → ZMod p) hr
    simp only [Nat.cast_add, ZMod.natCast_mod, Nat.cast_pow] at this
    exact this
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h0' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at h0'
    have := Nat.le_of_dvd (by norm_num) h0'
    omega
  have e3 : (2 : ZMod p) * (((i : ZMod p) - k) * ((i : ZMod p) - l)) = 0 := by
    have hj' : (j : ZMod p) = k + l - i := by rw [← e1]; ring
    rw [hj'] at e2
    linear_combination e2
  rcases mul_eq_zero.mp e3 with h3 | h3
  · exact absurd h3 h2
  rcases mul_eq_zero.mp h3 with h4 | h4
  · have h5 : (i : ZMod p) = k := sub_eq_zero.mp h4
    have hik : i = k := by
      have := congrArg ZMod.val h5
      rwa [ZMod.val_cast_of_lt hi, ZMod.val_cast_of_lt hk] at this
    left; omega
  · have h5 : (i : ZMod p) = l := sub_eq_zero.mp h4
    have hil : i = l := by
      have := congrArg ZMod.val h5
      rwa [ZMod.val_cast_of_lt hi, ZMod.val_cast_of_lt hl] at this
    right; omega

end OMA.H1Green31Cyclic

open OMA.H1Green31Cyclic in
theorem OMA.solution : OMA.R_Green31_green_31_variants_abelian_R3.H1 := by
  intro n hn
  by_cases hsmall : n < 10000
  · refine ⟨{0}, ?_, ?_⟩
    · intro a b c d ha hb hc hd _
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb hc hd
      left
      exact ⟨by rw [ha, hc], by rw [hb, hd]⟩
    · have h1 : (n : ℝ) ≤ (100 : ℝ) ^ 2 := by
        have : n ≤ 10000 := hsmall.le
        have : (n : ℝ) ≤ 10000 := by exact_mod_cast this
        norm_num
        exact_mod_cast this
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_sq (by norm_num)] at h2
      rw [Finset.card_singleton]
      norm_num
      linarith
  · push_neg at hsmall
    have hs100 : 100 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
    obtain ⟨p, hp, hmp, hp2m⟩ := Nat.exists_prime_lt_and_le_two_mul (Nat.sqrt n / 4) (by omega)
    have hp3 : 3 ≤ p := by omega
    have h2p : 2 * p ≤ Nat.sqrt n := by omega
    have hsq := Nat.sqrt_le n
    have h4p : 4 * p * p ≤ n := by nlinarith
    have hf : ∀ k < p, f p k < 2 * p * p := by
      intro k hk
      unfold f
      have := Nat.mod_lt (k ^ 2) hp.pos
      have : 2 * p * k + 2 * p ≤ 2 * p * p := by nlinarith
      omega
    have natEq : ∀ i j k l, i < p → j < p → k < p → l < p →
        ((f p i : ℕ) : ZMod n) + (f p j : ZMod n) = (f p k : ZMod n) + (f p l : ZMod n) →
        f p i + f p j = f p k + f p l := by
      intro i j k l hi hj hk hl h
      have h' : ((f p i + f p j : ℕ) : ZMod n) = ((f p k + f p l : ℕ) : ZMod n) := by
        push_cast; exact h
      have := congrArg ZMod.val h'
      have b1 := hf i hi
      have b2 := hf j hj
      have b3 := hf k hk
      have b4 := hf l hl
      have b5 : 4 * p * p = 2 * p * p + 2 * p * p := by ring
      rwa [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)] at this
    refine ⟨(Finset.range p).image (fun k => ((f p k : ℕ) : ZMod n)), ?_, ?_⟩
    · intro a b c d ha hb hc hd h
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_range] at ha hb hc hd
      obtain ⟨i, hi, rfl⟩ := ha
      obtain ⟨j, hj, rfl⟩ := hb
      obtain ⟨k, hk, rfl⟩ := hc
      obtain ⟨l, hl, rfl⟩ := hd
      rcases key p hp hp3 i j k l hi hj hk hl (natEq i j k l hi hj hk hl h) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · rw [Finset.card_image_of_injOn, Finset.card_range]
      · have hlt := Nat.lt_succ_sqrt n
        have h1 : (n : ℝ) < ((Nat.sqrt n + 1 : ℕ) : ℝ) ^ 2 := by
          have : n < (Nat.sqrt n + 1) ^ 2 := by rw [pow_two]; exact hlt
          exact_mod_cast this
        have h2 := Real.sqrt_lt_sqrt (by positivity) h1
        rw [Real.sqrt_sq (by positivity)] at h2
        have h3 : Nat.sqrt n + 1 ≤ 4 * p := by omega
        have h4 : ((Nat.sqrt n + 1 : ℕ) : ℝ) ≤ 4 * (p : ℝ) := by exact_mod_cast h3
        have h5 : (0 : ℝ) ≤ Real.sqrt n := Real.sqrt_nonneg _
        linarith
      · intro a ha b hb hab
        simp only [Finset.coe_range, Set.mem_Iio] at ha hb
        have := natEq a a b b ha ha hb hb (by simp only at hab; rw [hab])
        rcases key p hp hp3 a a b b ha ha hb hb this with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
