import OMAStatements.S_oeis_a227135
import Mathlib

/-!
# OEIS A227135 (Arndt): A227134(n) + A227135(n) = A182372(n)

Both sides are shown to be the coefficient of `X ^ n` in `∑ L, X ^ ⌊L² / 4⌋ / ((1 - X) ⋯ (1 - X ^ L))`.

* `Q M L` is the Gaussian binomial coefficient `[M choose L]` as a polynomial, with both Pascal rules,
  and `pc L d` its stable coefficient (partitions of `d` into at most `L` parts).
* Sets: adding the elements `0, 1, 2, …` one at a time gives a three-term linear recursion for the
  perimeter polynomial `Ts j = ∑ S ⊆ {0, …, j - 1}, X ^ perim S`, solved by
  `Ts j = ∑ L, X ^ ⌊L² / 4⌋ * Q j L`.
* Partitions: adding the part sizes `1, 2, 3, …` one at a time gives a recursion for the polynomial
  `Cs r N L` of the good partitions with `L` parts, all at most `N`, solved by a single monomial times
  a Gaussian binomial coefficient.
* The two answers are matched by one Pascal step, `pc (L + 1) d = pc L d + pc (L + 1) (d - (L + 1))`.
-/

open Polynomial

namespace OMA.A227135P

open OMA.S_oeis_a227135

/-- Gaussian binomial coefficients, as integer polynomials. -/
noncomputable def Q : ℕ → ℕ → ℤ[X]
  | _, 0 => 1
  | 0, _ + 1 => 0
  | M + 1, L + 1 => Q M L + X ^ (L + 1) * Q M (L + 1)

lemma Q_zero_right (M : ℕ) : Q M 0 = 1 := by cases M <;> simp [Q]

lemma Q_zero_succ (L : ℕ) : Q 0 (L + 1) = 0 := by simp [Q]

lemma Q_succ_succ (M L : ℕ) : Q (M + 1) (L + 1) = Q M L + X ^ (L + 1) * Q M (L + 1) := by
  simp [Q]

lemma Q_eq_zero : ∀ (M L : ℕ), M < L → Q M L = 0 := by
  intro M
  induction M with
  | zero =>
    intro L h
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    exact Q_zero_succ L'
  | succ M ih =>
    intro L h
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    rw [Q_succ_succ, ih L' (by omega), ih (L' + 1) (by omega)]
    simp

lemma Q_pascal_aux : ∀ (M L d : ℕ), M = L + d →
    Q (M + 1) (L + 1) = Q M (L + 1) + X ^ d * Q M L := by
  intro M
  induction M with
  | zero =>
    intro L d h
    obtain ⟨rfl, rfl⟩ : L = 0 ∧ d = 0 := by omega
    simp [Q]
  | succ M ih =>
    intro L d h
    rcases L with _ | L'
    · obtain rfl : d = M + 1 := by omega
      have h1 := ih 0 M (by omega)
      have h2 := Q_succ_succ (M + 1) 0
      have h3 := Q_succ_succ M 0
      simp only [Q_zero_right] at h1 h2 h3 ⊢
      linear_combination h2 + X * h1 - h3
    · rcases d with _ | d'
      · have hM : M = L' := by omega
        subst hM
        rw [Q_succ_succ, Q_eq_zero (M + 1) (M + 1 + 1) (by omega)]
        simp
      · have h1 := ih L' (d' + 1) (by omega)
        have h2 := ih (L' + 1) d' (by omega)
        have D1 := Q_succ_succ (M + 1) (L' + 1)
        have D2 := Q_succ_succ M (L' + 1)
        have D3 := Q_succ_succ M L'
        linear_combination D1 + h1 + X ^ (L' + 1 + 1) * h2 - D2 - X ^ (d' + 1) * D3

lemma Q_pascal' (M L : ℕ) (h : L ≤ M) :
    Q (M + 1) (L + 1) = Q M (L + 1) + X ^ (M - L) * Q M L :=
  Q_pascal_aux M L (M - L) (by omega)

/-- stabilisation of low coefficients -/
lemma Q_coeff_stable (L d : ℕ) : ∀ k : ℕ, (Q (L + d + k) L).coeff d = (Q (L + d) L).coeff d := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rcases L with _ | L'
    · simp [Q_zero_right]
    · have h := Q_pascal' (L' + 1 + d + k) L' (by omega)
      have e1 : L' + 1 + d + (k + 1) = L' + 1 + d + k + 1 := by omega
      rw [e1, h, coeff_add, ih, coeff_X_pow_mul', if_neg (by omega), add_zero]

lemma Q_coeff_of_le (M L d : ℕ) (h : L + d ≤ M) : (Q M L).coeff d = (Q (L + d) L).coeff d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact Q_coeff_stable L d k

/-- number of partitions of `d` into at most `L` parts -/
noncomputable def pc (L d : ℕ) : ℤ := (Q (L + d) L).coeff d

lemma pc_succ (L d : ℕ) :
    pc (L + 1) d = pc L d + if L + 1 ≤ d then pc (L + 1) (d - (L + 1)) else 0 := by
  unfold pc
  have e1 : L + 1 + d = L + d + 1 := by omega
  rw [e1, Q_succ_succ, coeff_add, coeff_X_pow_mul']
  split_ifs with h
  · rw [Q_coeff_of_le (L + d) (L + 1) (d - (L + 1)) (by omega)]
  · rfl

lemma coeff_shift_Q (a M L n : ℕ) (h : L + n ≤ M + a) :
    (X ^ a * Q M L).coeff n = if a ≤ n then pc L (n - a) else 0 := by
  rw [coeff_X_pow_mul']
  split_ifs with h1
  · unfold pc
    rw [Q_coeff_of_le M L (n - a) (by omega)]
  · rfl

def e (L : ℕ) : ℕ := L ^ 2 / 4

lemma e_add_two (L : ℕ) : e (L + 2) = e L + L + 1 := by
  unfold e
  have : (L + 2) ^ 2 = L ^ 2 + (L + 1) * 4 := by ring
  rw [this, Nat.add_mul_div_right _ _ (by norm_num)]
  omega

lemma e_zero : e 0 = 0 := by decide
lemma e_one : e 1 = 0 := by decide

noncomputable def Tc (j : ℕ) : ℤ[X] := ∑ L ∈ Finset.range (j + 1), X ^ (e L) * Q j L
noncomputable def Bc (j : ℕ) : ℤ[X] := ∑ L ∈ Finset.range (j + 1), X ^ (e (L + 1)) * Q j L

lemma Bc_shift (i : ℕ) :
    ∑ L ∈ Finset.range (i + 1), X ^ (e (L + 2)) * Q i (L + 1) + 1 = Bc i := by
  have h := Finset.sum_range_succ' (fun L => (X : ℤ[X]) ^ (e (L + 1)) * Q i L) (i + 1)
  have h' := Finset.sum_range_succ (fun L => (X : ℤ[X]) ^ (e (L + 1)) * Q i L) (i + 1)
  rw [Q_eq_zero i (i + 1) (by omega)] at h'
  simp only [Q_zero_right, e_one, zero_add, pow_zero, mul_one, mul_zero, add_zero] at h h'
  unfold Bc
  rw [← h', h]

lemma Bc_succ (i : ℕ) : Bc (i + 1) = Bc i + X ^ (i + 1) * Tc i := by
  have h1 : Bc (i + 1) =
      ∑ L ∈ Finset.range (i + 1), X ^ (e (L + 2)) * Q (i + 1) (L + 1) + 1 := by
    unfold Bc
    rw [Finset.sum_range_succ']
    simp [Q_zero_right, e_one]
  have h2 : ∑ L ∈ Finset.range (i + 1), X ^ (e (L + 2)) * Q (i + 1) (L + 1) =
      ∑ L ∈ Finset.range (i + 1),
        (X ^ (e (L + 2)) * Q i (L + 1) + X ^ (i + 1) * (X ^ (e L) * Q i L)) := by
    apply Finset.sum_congr rfl
    intro L hL
    have hL' : L ≤ i := by have := Finset.mem_range.mp hL; omega
    rw [Q_pascal' i L hL']
    have he : e (L + 2) + (i - L) = (i + 1) + e L := by have := e_add_two L; omega
    rw [mul_add, ← mul_assoc, ← pow_add, he, pow_add, mul_assoc]
  rw [h1, h2, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h3 := Bc_shift i
  unfold Tc
  linear_combination h3

lemma Tc_succ_succ (j : ℕ) : Tc (j + 2) = Tc (j + 1) + X ^ (j + 1) * (Tc j + Bc j) := by
  have h1 : Tc (j + 2) =
      ∑ L ∈ Finset.range (j + 2), X ^ (e (L + 1)) * Q (j + 2) (L + 1) + 1 := by
    unfold Tc
    rw [Finset.sum_range_succ']
    simp [Q_zero_right, e_zero]
  have h2 : ∑ L ∈ Finset.range (j + 2), X ^ (e (L + 1)) * Q (j + 2) (L + 1) =
      ∑ L ∈ Finset.range (j + 2), X ^ (e (L + 1)) * Q (j + 1) (L + 1) +
      ∑ L ∈ Finset.range (j + 2), X ^ (e (L + 1) + (j + 1 - L)) * Q (j + 1) L := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro L hL
    have hL' : L ≤ j + 1 := by have := Finset.mem_range.mp hL; omega
    rw [Q_pascal' (j + 1) L hL', mul_add, ← mul_assoc, ← pow_add]
  have h3 : ∑ L ∈ Finset.range (j + 2), X ^ (e (L + 1)) * Q (j + 1) (L + 1) + 1 = Tc (j + 1) := by
    have h := Finset.sum_range_succ' (fun L => (X : ℤ[X]) ^ (e L) * Q (j + 1) L) (j + 2)
    have h' := Finset.sum_range_succ (fun L => (X : ℤ[X]) ^ (e L) * Q (j + 1) L) (j + 2)
    rw [Q_eq_zero (j + 1) (j + 2) (by omega)] at h'
    simp only [Q_zero_right, e_zero, pow_zero, mul_one, mul_zero, add_zero] at h h'
    unfold Tc
    rw [← h', h]
  have h4 : ∑ L ∈ Finset.range (j + 2), X ^ (e (L + 1) + (j + 1 - L)) * Q (j + 1) L =
      X ^ (j + 1) * (Tc j + Bc j) := by
    rw [Finset.sum_range_succ']
    have h5 : ∑ L ∈ Finset.range (j + 1),
          X ^ (e (L + 1 + 1) + (j + 1 - (L + 1))) * Q (j + 1) (L + 1) =
        ∑ L ∈ Finset.range (j + 1), (X ^ (j + 1) * (X ^ (e L) * Q j L) +
          X ^ (j + 1) * (X ^ (e (L + 2)) * Q j (L + 1))) := by
      apply Finset.sum_congr rfl
      intro L hL
      have hL' : L ≤ j := by have := Finset.mem_range.mp hL; omega
      have h22 : e (L + 1 + 1) = e (L + 2) := rfl
      have he : e (L + 1 + 1) + (j + 1 - (L + 1)) = (j + 1) + e L := by
        have := e_add_two L; omega
      have he2 : e (L + 1 + 1) + (j + 1 - (L + 1)) + (L + 1) = (j + 1) + e (L + 2) := by
        have := e_add_two L; omega
      rw [Q_succ_succ, mul_add, ← mul_assoc, ← pow_add, he2, he,
        pow_add X (j + 1) (e L), pow_add X (j + 1) (e (L + 2)), mul_assoc, mul_assoc]
    rw [h5, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h6 := Bc_shift j
    simp only [Q_zero_right, e_one, zero_add, Nat.sub_zero, mul_one]
    unfold Tc
    linear_combination X ^ (j + 1) * h6
  rw [h1, h2, h4]
  linear_combination h3

/-- the summand of the perimeter -/
def pt (W : Finset ℕ) (s : ℕ) : ℕ := if (s = 0 ∨ s - 1 ∉ W ∨ s + 1 ∉ W) then s else 0

lemma perim_eq (W : Finset ℕ) : perim W = ∑ s ∈ W, pt W s := by
  unfold perim pt
  rw [Finset.sum_filter]

lemma perim_insert_top (W : Finset ℕ) (t : ℕ) (hW : ∀ x ∈ W, x < t) :
    perim (insert t W) + (if (t - 1 ∈ W ∧ t - 2 ∈ W ∧ 2 ≤ t) then t - 1 else 0)
      = perim W + t := by
  have ht : t ∉ W := fun h => lt_irrefl _ (hW t h)
  have ht1 : t + 1 ∉ W := fun h => by have := hW _ h; omega
  rw [perim_eq, perim_eq, Finset.sum_insert ht]
  have hfirst : pt (insert t W) t = t := by
    unfold pt
    rw [if_pos]
    right; right
    simp [ht1]
  rw [hfirst]
  -- elements other than `t - 1` keep their summand
  have hsame : ∀ s ∈ W, s + 1 ≠ t → pt (insert t W) s = pt W s := by
    intro s hs hne
    have hlt := hW s hs
    unfold pt
    have e1 : s - 1 ∈ insert t W ↔ s - 1 ∈ W := by
      rw [Finset.mem_insert]
      constructor
      · rintro (h | h)
        · omega
        · exact h
      · exact fun h => Or.inr h
    have e2 : s + 1 ∈ insert t W ↔ s + 1 ∈ W := by
      rw [Finset.mem_insert]
      constructor
      · rintro (h | h)
        · exact absurd h hne
        · exact h
      · exact fun h => Or.inr h
    simp only [e1, e2]
  by_cases hc : t - 1 ∈ W ∧ 1 ≤ t
  · obtain ⟨hc1, hc2⟩ := hc
    rw [← Finset.add_sum_erase W (pt (insert t W)) hc1, ← Finset.add_sum_erase W (pt W) hc1]
    have hrest : ∑ s ∈ W.erase (t - 1), pt (insert t W) s = ∑ s ∈ W.erase (t - 1), pt W s := by
      apply Finset.sum_congr rfl
      intro s hs
      have hs1 := Finset.mem_erase.mp hs
      exact hsame s hs1.2 (by omega)
    rw [hrest]
    have hsp1 : pt W (t - 1) = t - 1 := by
      unfold pt
      rw [if_pos]
      right; right
      rwa [Nat.sub_add_cancel hc2]
    have hsp2 : pt (insert t W) (t - 1) +
        (if (t - 1 ∈ W ∧ t - 2 ∈ W ∧ 2 ≤ t) then t - 1 else 0) = t - 1 := by
      unfold pt
      have e3 : t - 1 + 1 ∈ insert t W := by
        rw [Nat.sub_add_cancel hc2]; exact Finset.mem_insert_self _ _
      have e4 : t - 1 - 1 ∈ insert t W ↔ t - 2 ∈ W := by
        rw [Finset.mem_insert]
        constructor
        · rintro (h | h)
          · omega
          · exact h
        · exact fun h => Or.inr h
      by_cases h2 : 2 ≤ t
      · by_cases h3 : t - 2 ∈ W
        · rw [if_neg, if_pos ⟨hc1, h3, h2⟩, zero_add]
          rintro (h | h | h)
          · omega
          · exact h (e4.mpr h3)
          · exact h e3
        · rw [if_pos, if_neg, add_zero]
          · rintro ⟨_, h, _⟩; exact h3 h
          · right; left; rw [e4]; exact h3
      · rw [if_pos, if_neg, add_zero]
        · rintro ⟨_, _, h⟩; exact h2 h
        · left; omega
    omega
  · have hrest : ∑ s ∈ W, pt (insert t W) s = ∑ s ∈ W, pt W s := by
      apply Finset.sum_congr rfl
      intro s hs
      apply hsame s hs
      intro h
      apply hc
      constructor
      · have : t - 1 = s := by omega
        rw [this]; exact hs
      · omega
    rw [hrest, if_neg]
    · omega
    · rintro ⟨h1, _, h3⟩
      exact hc ⟨h1, by omega⟩

lemma perim_P1 (j : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.range j) :
    perim (insert (j + 1) S) = perim S + (j + 1) := by
  have hW : ∀ x ∈ S, x < j + 1 := fun x hx => by
    have := Finset.mem_range.mp (hS hx); omega
  have h := perim_insert_top S (j + 1) hW
  rw [if_neg] at h
  · simpa using h
  · rintro ⟨h1, _, _⟩
    have := Finset.mem_range.mp (hS h1)
    omega

lemma perim_P2 (j : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.range j) :
    perim (insert (j + 2) (insert (j + 1) S)) = perim S + (2 * j + 3) := by
  have hW : ∀ x ∈ insert (j + 1) S, x < j + 2 := fun x hx => by
    rcases Finset.mem_insert.mp hx with h | h
    · omega
    · have := Finset.mem_range.mp (hS h); omega
  have h := perim_insert_top (insert (j + 1) S) (j + 2) hW
  rw [if_neg, perim_P1 j S hS] at h
  · omega
  · rintro ⟨_, h2, _⟩
    rcases Finset.mem_insert.mp h2 with h | h
    · omega
    · have := Finset.mem_range.mp (hS h); omega

lemma perim_P3 (j : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.range j) :
    perim (insert (j + 2) (insert (j + 1) (insert j S))) =
      perim (insert (j + 1) (insert j S)) + 1 := by
  have hW : ∀ x ∈ insert (j + 1) (insert j S), x < j + 2 := fun x hx => by
    rcases Finset.mem_insert.mp hx with h | h
    · omega
    · rcases Finset.mem_insert.mp h with h | h
      · omega
      · have := Finset.mem_range.mp (hS h); omega
  have h := perim_insert_top (insert (j + 1) (insert j S)) (j + 2) hW
  rw [if_pos] at h
  · omega
  · refine ⟨?_, ?_, by omega⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

noncomputable def Ts (j : ℕ) : ℤ[X] := ∑ S ∈ (Finset.range j).powerset, X ^ (perim S)

noncomputable def Vs (j : ℕ) : ℤ[X] :=
  ∑ S ∈ (Finset.range j).powerset, X ^ (perim (insert (j + 1) (insert j S)))

lemma sum_powerset_range_succ (j : ℕ) (f : Finset ℕ → ℤ[X]) :
    ∑ S ∈ (Finset.range (j + 1)).powerset, f S =
      ∑ S ∈ (Finset.range j).powerset, f S + ∑ S ∈ (Finset.range j).powerset, f (insert j S) := by
  rw [Finset.range_add_one, Finset.sum_powerset_insert Finset.notMem_range_self]

lemma Ts_rec (j : ℕ) : Ts (j + 2) = Ts (j + 1) + X ^ (j + 1) * Ts j + Vs j := by
  unfold Ts Vs
  rw [sum_powerset_range_succ (j + 1), sum_powerset_range_succ j (fun S => X ^ perim (insert (j + 1) S)),
    Finset.mul_sum]
  have h : ∑ S ∈ (Finset.range j).powerset, (X : ℤ[X]) ^ perim (insert (j + 1) S) =
      ∑ S ∈ (Finset.range j).powerset, X ^ (j + 1) * X ^ perim S := by
    apply Finset.sum_congr rfl
    intro S hS
    rw [perim_P1 j S (Finset.mem_powerset.mp hS), pow_add, mul_comm]
  rw [h]
  ring

lemma Vs_rec (j : ℕ) : Vs (j + 1) = X ^ (2 * j + 3) * Ts j + X * Vs j := by
  unfold Ts Vs
  rw [sum_powerset_range_succ j, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro S hS
    rw [perim_P2 j S (Finset.mem_powerset.mp hS), pow_add, mul_comm]
  · apply Finset.sum_congr rfl
    intro S hS
    rw [perim_P3 j S (Finset.mem_powerset.mp hS), pow_add, pow_one, mul_comm]

lemma perim_empty : perim ∅ = 0 := by simp [perim]
lemma perim_zero : perim {0} = 0 := by simp [perim]
lemma perim_zero_one : perim {1, 0} = 1 := by decide

lemma Ts_closed : ∀ j : ℕ, Ts j = Tc j ∧ Ts (j + 1) = Tc (j + 1) ∧ Vs j = X ^ (j + 1) * Bc j := by
  intro j
  induction j with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · simp [Ts, Tc, perim_empty, Q_zero_right, e_zero]
    · unfold Ts Tc
      rw [sum_powerset_range_succ 0]
      simp [perim_empty, perim_zero, Q_zero_right, e_zero, e_one, Finset.sum_range_succ, Q_succ_succ,
        Q_zero_succ]
    · unfold Vs Bc
      simp [perim_zero_one, Q_zero_right, e_one]
  | succ j ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨h2, ?_, ?_⟩
    · rw [Ts_rec, h1, h2, h3, Tc_succ_succ]
      ring
    · rw [Vs_rec, h1, h3, Bc_succ]
      ring

lemma coeff_Ts (n : ℕ) : ((Ts (n + 1)).coeff n) = (A182372 n : ℤ) := by
  unfold Ts A182372
  rw [finsetSum_coeff]
  simp only [coeff_X_pow]
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro S _
  by_cases h : perim S = n
  · simp [h]
  · have h' : ¬ n = perim S := fun h2 => h h2.symm
    simp [h, h']

/-- the condition `Good`, on a multiset -/
def GoodM (r : ℕ) (s : Multiset ℕ) : Prop :=
  ∀ v ∈ s, s.count v ≤ 2 ∧ (s.count v = 2 → (s.filter (· < v)).card % 2 = r)

/-- all good multisets with parts in `[1, N]` -/
def G (r : ℕ) : ℕ → Finset (Multiset ℕ)
  | 0 => {0}
  | N + 1 => (G r N ∪ (G r N).image (fun s => (N + 1) ::ₘ s)) ∪
      ((G r N).filter (fun s => s.card % 2 = r)).image (fun s => (N + 1) ::ₘ (N + 1) ::ₘ s)

lemma goodM_cons (r N : ℕ) (t : Multiset ℕ) (hb : ∀ v ∈ t, 1 ≤ v ∧ v ≤ N) (hg : GoodM r t) :
    GoodM r ((N + 1) ::ₘ t) := by
  have hc : t.count (N + 1) = 0 := by
    rw [Multiset.count_eq_zero]
    intro h
    have := (hb _ h).2
    omega
  intro v hv
  rcases Multiset.mem_cons.mp hv with h | h
  · subst h
    rw [Multiset.count_cons_self, hc]
    constructor
    · omega
    · intro h2; omega
  · have hv' := hb v h
    have hne : v ≠ N + 1 := by omega
    rw [Multiset.count_cons_of_ne hne, Multiset.filter_cons_of_neg _ (by omega)]
    exact hg v h

lemma goodM_cons_cons (r N : ℕ) (t : Multiset ℕ) (hb : ∀ v ∈ t, 1 ≤ v ∧ v ≤ N) (hg : GoodM r t)
    (hp : t.card % 2 = r) : GoodM r ((N + 1) ::ₘ (N + 1) ::ₘ t) := by
  have hc : t.count (N + 1) = 0 := by
    rw [Multiset.count_eq_zero]
    intro h
    have := (hb _ h).2
    omega
  intro v hv
  by_cases h : v = N + 1
  · subst h
    rw [Multiset.count_cons_self, Multiset.count_cons_self, hc]
    constructor
    · omega
    · intro _
      rw [Multiset.filter_cons_of_neg _ (by omega), Multiset.filter_cons_of_neg _ (by omega),
        Multiset.filter_eq_self.mpr]
      · exact hp
      · intro a ha
        have := (hb a ha).2
        omega
  · have hvt : v ∈ t := by
      rcases Multiset.mem_cons.mp hv with h1 | h1
      · exact absurd h1 h
      · rcases Multiset.mem_cons.mp h1 with h2 | h2
        · exact absurd h2 h
        · exact h2
    have hv' := hb v hvt
    rw [Multiset.count_cons_of_ne h, Multiset.count_cons_of_ne h,
      Multiset.filter_cons_of_neg _ (by omega), Multiset.filter_cons_of_neg _ (by omega)]
    exact hg v hvt

lemma mem_G (r : ℕ) : ∀ (N : ℕ) (s : Multiset ℕ),
    s ∈ G r N ↔ (∀ v ∈ s, 1 ≤ v ∧ v ≤ N) ∧ GoodM r s := by
  intro N
  induction N with
  | zero =>
    intro s
    simp only [G, Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨by simp, by intro v hv; simp at hv⟩
    · rintro ⟨h, _⟩
      apply Multiset.eq_zero_of_forall_notMem
      intro v hv
      have := h v hv
      omega
  | succ N ih =>
    intro s
    simp only [G, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ((h | ⟨t, ht, rfl⟩) | ⟨t, ⟨ht, hp⟩, rfl⟩)
      · obtain ⟨hb, hg⟩ := (ih s).mp h
        exact ⟨fun v hv => ⟨(hb v hv).1, by have := (hb v hv).2; omega⟩, hg⟩
      · obtain ⟨hb, hg⟩ := (ih t).mp ht
        refine ⟨?_, goodM_cons r N t hb hg⟩
        intro v hv
        rcases Multiset.mem_cons.mp hv with h | h
        · omega
        · exact ⟨(hb v h).1, by have := (hb v h).2; omega⟩
      · obtain ⟨hb, hg⟩ := (ih t).mp ht
        refine ⟨?_, goodM_cons_cons r N t hb hg hp⟩
        intro v hv
        rcases Multiset.mem_cons.mp hv with h | h
        · omega
        · rcases Multiset.mem_cons.mp h with h | h
          · omega
          · exact ⟨(hb v h).1, by have := (hb v h).2; omega⟩
    · rintro ⟨hb, hg⟩
      -- remove all copies of `N + 1`
      have hsplit : s.filter (· = N + 1) + s.filter (fun a => ¬ a = N + 1) = s :=
        Multiset.filter_add_not _ s
      rw [Multiset.filter_eq'] at hsplit
      set t := s.filter (fun a => ¬ a = N + 1) with ht
      have htb : ∀ v ∈ t, 1 ≤ v ∧ v ≤ N := by
        intro v hv
        obtain ⟨hv1, hv2⟩ := Multiset.mem_filter.mp hv
        have := hb v hv1
        omega
      have htg : GoodM r t := by
        intro v hv
        obtain ⟨hv1, hv2⟩ := Multiset.mem_filter.mp hv
        have hvN := (htb v hv).2
        have hcnt : t.count v = s.count v := Multiset.count_filter_of_pos hv2
        have hfil : t.filter (· < v) = s.filter (· < v) := by
          rw [ht, Multiset.filter_filter]
          apply Multiset.filter_congr
          intro a _
          constructor
          · exact fun h => h.1
          · exact fun h => ⟨h, by omega⟩
        rw [hcnt, hfil]
        exact hg v hv1
      have htG : t ∈ G r N := (ih t).mpr ⟨htb, htg⟩
      have hc2 : s.count (N + 1) ≤ 2 := by
        by_cases hm : N + 1 ∈ s
        · exact (hg _ hm).1
        · rw [Multiset.count_eq_zero_of_notMem hm]; omega
      have hc : s.count (N + 1) = 0 ∨ s.count (N + 1) = 1 ∨ s.count (N + 1) = 2 := by omega
      rcases hc with hc | hc | hc
      · left; left
        rw [hc] at hsplit
        simp only [Multiset.replicate_zero, zero_add] at hsplit
        rw [← hsplit]; exact htG
      · left; right
        refine ⟨t, htG, ?_⟩
        rw [hc] at hsplit
        simpa using hsplit
      · right
        have hm : N + 1 ∈ s := by
          rw [← Multiset.count_pos]; omega
        have hfil : s.filter (· < N + 1) = t := by
          rw [ht]
          apply Multiset.filter_congr
          intro a ha
          have := (hb a ha).2
          omega
        have hpar := (hg _ hm).2 hc
        rw [hfil] at hpar
        refine ⟨t, ⟨htG, hpar⟩, ?_⟩
        rw [hc] at hsplit
        rw [← hsplit]
        simp [Multiset.replicate_succ]

lemma count_top (r N : ℕ) (t : Multiset ℕ) (ht : t ∈ G r N) : t.count (N + 1) = 0 := by
  rw [Multiset.count_eq_zero]
  intro h
  have := (((mem_G r N t).mp ht).1 _ h).2
  omega

noncomputable def Cs (r N L : ℕ) : ℤ[X] :=
  ∑ s ∈ (G r N).filter (fun s => s.card = L), X ^ s.sum

lemma Cs_zero (r L : ℕ) : Cs r 0 L = if L = 0 then 1 else 0 := by
  unfold Cs
  rw [Finset.sum_filter]
  simp only [G, Finset.sum_singleton, Multiset.card_zero, Multiset.sum_zero, pow_zero]
  by_cases h : L = 0
  · simp [h]
  · have h' : ¬ 0 = L := fun h2 => h h2.symm
    simp [h, h']

lemma Cs_succ (r N L : ℕ) : Cs r (N + 1) L = Cs r N L +
    (∑ s ∈ G r N, if s.card + 1 = L then X ^ (N + 1) * X ^ s.sum else 0) +
    (∑ s ∈ G r N, if s.card % 2 = r ∧ s.card + 2 = L then X ^ (2 * N + 2) * X ^ s.sum else 0) := by
  unfold Cs
  rw [Finset.sum_filter, Finset.sum_filter]
  simp only [G]
  have hd1 : Disjoint (G r N) ((G r N).image (fun s => (N + 1) ::ₘ s)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
    have h1 := count_top r N _ ha
    rw [Multiset.count_cons_self] at h1
    omega
  have hd2 : Disjoint (G r N ∪ (G r N).image (fun s => (N + 1) ::ₘ s))
      (((G r N).filter (fun s => s.card % 2 = r)).image (fun s => (N + 1) ::ₘ (N + 1) ::ₘ s)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
    have ht' := (Finset.mem_filter.mp ht).1
    have h0 := count_top r N t ht'
    rcases Finset.mem_union.mp ha with h | h
    · have h1 := count_top r N _ h
      rw [Multiset.count_cons_self] at h1
      omega
    · obtain ⟨u, hu, hue⟩ := Finset.mem_image.mp h
      have h1 := count_top r N u hu
      have h2 : ((N + 1) ::ₘ u).count (N + 1) = ((N + 1) ::ₘ (N + 1) ::ₘ t).count (N + 1) := by
        rw [hue]
      rw [Multiset.count_cons_self, Multiset.count_cons_self, Multiset.count_cons_self] at h2
      omega
  rw [Finset.sum_union hd2, Finset.sum_union hd1,
    Finset.sum_image (fun a _ b _ h => (Multiset.cons_inj_right _).mp h),
    Finset.sum_image (fun a _ b _ h =>
      (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp h)),
    Finset.sum_filter]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro s _
    simp only [Multiset.card_cons, Multiset.sum_cons, pow_add]
  · apply Finset.sum_congr rfl
    intro s _
    simp only [Multiset.card_cons, Multiset.sum_cons]
    by_cases h1 : s.card % 2 = r
    · by_cases h2 : s.card + 2 = L
      · have h3 : s.card + 1 + 1 = L := by omega
        rw [if_pos h1, if_pos h3, if_pos ⟨h1, h2⟩, ← add_assoc, pow_add]
        congr 2
        ring
      · have h3 : ¬ s.card + 1 + 1 = L := by omega
        rw [if_pos h1, if_neg h3, if_neg (fun h => h2 h.2)]
    · rw [if_neg h1, if_neg (fun h => h1 h.1)]

lemma Cs_rec0 (r N : ℕ) : Cs r (N + 1) 0 = Cs r N 0 := by
  rw [Cs_succ]
  simp

lemma Cs_rec1 (r N : ℕ) : Cs r (N + 1) 1 = Cs r N 1 + X ^ (N + 1) * Cs r N 0 := by
  rw [Cs_succ]
  have h2 : (∑ s ∈ G r N, if s.card % 2 = r ∧ s.card + 2 = 1 then
      (X : ℤ[X]) ^ (2 * N + 2) * X ^ s.sum else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro s _
    rw [if_neg]
    omega
  rw [h2, add_zero]
  congr 1
  unfold Cs
  rw [Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : s.card = 0
  · simp [h]
  · have h' : ¬ s.card + 1 = 1 := by omega
    simp [h]

lemma Cs_rec2 (r N L : ℕ) : Cs r (N + 1) (L + 2) = Cs r N (L + 2) + X ^ (N + 1) * Cs r N (L + 1) +
    (if L % 2 = r then X ^ (2 * N + 2) * Cs r N L else 0) := by
  rw [Cs_succ]
  congr 1
  · congr 1
    unfold Cs
    rw [Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : s.card = L + 1
    · simp [h]
    · simp [h]
  · by_cases hr : L % 2 = r
    · rw [if_pos hr]
      unfold Cs
      rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro s _
      by_cases h : s.card = L
      · have h1 : s.card % 2 = r ∧ s.card + 2 = L + 2 := ⟨by rw [h]; exact hr, by omega⟩
        rw [if_pos h1, if_pos h]
      · have h1 : ¬ (s.card % 2 = r ∧ s.card + 2 = L + 2) := fun h2 => h (by omega)
        rw [if_neg h1, if_neg h]
    · rw [if_neg hr]
      apply Finset.sum_eq_zero
      intro s _
      rw [if_neg]
      rintro ⟨h1, h2⟩
      have : s.card = L := by omega
      rw [this] at h1
      exact hr h1

lemma Q_step_mul (a b M L M' L' : ℕ) (hM : M' = M + 1) (hL : L' = L + 1)
    (h : L ≤ M → a + (M - L) = b) :
    X ^ a * Q M' L' = X ^ a * Q M L' + X ^ b * Q M L := by
  subst hM hL
  by_cases hle : L ≤ M
  · rw [Q_pascal' M L hle, mul_add, ← mul_assoc, ← pow_add, h hle]
  · rw [Q_eq_zero (M + 1) (L + 1) (by omega), Q_eq_zero M (L + 1) (by omega),
      Q_eq_zero M L (by omega)]
    simp

lemma Cs0_closed : ∀ N k : ℕ, Cs 0 N (2 * k) = X ^ (k ^ 2 + k) * Q (N + k) (2 * k) ∧
    Cs 0 N (2 * k + 1) = X ^ ((k + 1) ^ 2) * Q (N + k) (2 * k + 1) := by
  intro N
  induction N with
  | zero =>
    intro k
    rw [Cs_zero, Cs_zero]
    rcases k with _ | k
    · simp [Q_zero_right, Q_zero_succ]
    · rw [Q_eq_zero _ _ (by omega : 0 + (k + 1) < 2 * (k + 1)),
        Q_eq_zero _ _ (by omega : 0 + (k + 1) < 2 * (k + 1) + 1)]
      simp
  | succ N ih =>
    intro k
    rcases k with _ | k
    · have h0 := (ih 0).1
      have h1 := (ih 0).2
      have S := Q_step_mul 1 (N + 1) N 0 (N + 1) 1 rfl rfl (by intro _; omega)
      norm_num [Q_zero_right] at h0 h1 S ⊢
      constructor
      · rw [Cs_rec0, h0]
      · rw [Cs_rec1, h0, h1]
        linear_combination (-1 : ℤ[X]) * S
    · have hsq : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
      have hsq2 : (k + 1 + 1) ^ 2 = (k + 1) ^ 2 + 2 * k + 3 := by ring
      have e2 : 2 * (k + 1) = 2 * k + 2 := by ring
      have e3 : 2 * (k + 1) + 1 = 2 * k + 1 + 2 := by ring
      have e4 : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
      obtain ⟨hA, hB⟩ := ih k
      obtain ⟨hC, hD⟩ := ih (k + 1)
      constructor
      · rw [e2] at hC ⊢
        rw [Cs_rec2, if_pos (by omega), hC, hB, hA]
        have S1 := Q_step_mul ((k + 1) ^ 2 + (k + 1)) ((k + 1) ^ 2 + N + 1) (N + (k + 1))
          (2 * k + 1) (N + 1 + (k + 1)) (2 * k + 2) (by omega) (by omega) (by intro h; omega)
        have S2 := Q_step_mul ((k + 1) ^ 2 + N + 1) (k ^ 2 + k + (2 * N + 2)) (N + k)
          (2 * k) (N + (k + 1)) (2 * k + 1) (by omega) (by omega) (by intro h; omega)
        linear_combination (-1 : ℤ[X]) * S1 - S2
      · rw [e3] at hD ⊢
        rw [e4] at hC
        rw [Cs_rec2, if_neg (by omega), add_zero, hD, hC]
        have S := Q_step_mul ((k + 1 + 1) ^ 2) ((k + 1) ^ 2 + (k + 1) + (N + 1)) (N + (k + 1))
          (2 * k + 1 + 1) (N + 1 + (k + 1)) (2 * k + 1 + 2) (by omega) (by omega)
          (by intro h; omega)
        linear_combination (-1 : ℤ[X]) * S

lemma Cs1_closed : ∀ N : ℕ, Cs 1 N 0 = 1 ∧ ∀ k : ℕ,
    Cs 1 N (2 * k + 1) = X ^ (k ^ 2 + 3 * k + 1) * Q (N + k) (2 * k + 1) ∧
    Cs 1 N (2 * k + 2) = X ^ ((k + 1) ^ 2 + 2 * (k + 1)) * Q (N + k) (2 * k + 2) := by
  intro N
  induction N with
  | zero =>
    refine ⟨by rw [Cs_zero]; simp, ?_⟩
    intro k
    rw [Cs_zero, Cs_zero, Q_eq_zero _ _ (by omega : 0 + k < 2 * k + 1),
      Q_eq_zero _ _ (by omega : 0 + k < 2 * k + 2)]
    simp
  | succ N ih =>
    obtain ⟨ih0, ih⟩ := ih
    refine ⟨by rw [Cs_rec0, ih0], ?_⟩
    intro k
    rcases k with _ | k
    · have h1 := (ih 0).1
      have h2 := (ih 0).2
      have S := Q_step_mul 1 (N + 1) N 0 (N + 1) 1 rfl rfl (by intro _; omega)
      have S' := Q_step_mul 3 (N + 2) N 1 (N + 1) 2 rfl rfl (by intro _; omega)
      norm_num [Q_zero_right] at h1 h2 S S' ⊢
      constructor
      · rw [Cs_rec1, ih0, h1]
        linear_combination (-1 : ℤ[X]) * S
      · have hr := Cs_rec2 1 N 0
        norm_num at hr
        rw [hr, h1, h2]
        linear_combination (-1 : ℤ[X]) * S'
    · have hsq : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
      have hsq2 : (k + 1 + 1) ^ 2 = (k + 1) ^ 2 + 2 * k + 3 := by ring
      have e3 : 2 * (k + 1) + 1 = 2 * k + 1 + 2 := by ring
      have e4 : 2 * k + 2 = 2 * k + 1 + 1 := by ring
      have e5 : 2 * (k + 1) + 2 = 2 * k + 2 + 2 := by ring
      have e6 : 2 * (k + 1) + 1 = 2 * k + 2 + 1 := by ring
      obtain ⟨hA, hB⟩ := ih k
      obtain ⟨hC, hD⟩ := ih (k + 1)
      constructor
      · rw [e3] at hC ⊢
        rw [e4] at hB
        rw [Cs_rec2, if_pos (by omega), hC, hB, hA]
        have S1 := Q_step_mul ((k + 1) ^ 2 + 3 * (k + 1) + 1) ((k + 1) ^ 2 + 2 * (k + 1) + (N + 1))
          (N + (k + 1)) (2 * k + 1 + 1) (N + 1 + (k + 1)) (2 * k + 1 + 2) (by omega) (by omega)
          (by intro h; omega)
        have S2 := Q_step_mul ((k + 1) ^ 2 + 2 * (k + 1) + (N + 1)) (k ^ 2 + 3 * k + 1 + (2 * N + 2))
          (N + k) (2 * k + 1) (N + (k + 1)) (2 * k + 1 + 1) (by omega) (by omega)
          (by intro h; omega)
        linear_combination (-1 : ℤ[X]) * S1 - S2
      · rw [e5] at hD ⊢
        rw [e6] at hC
        rw [Cs_rec2, if_neg (by omega), add_zero, hD, hC]
        have S := Q_step_mul ((k + 1 + 1) ^ 2 + 2 * (k + 1 + 1))
          ((k + 1) ^ 2 + 3 * (k + 1) + 1 + (N + 1)) (N + (k + 1))
          (2 * k + 2 + 1) (N + 1 + (k + 1)) (2 * k + 2 + 2) (by omega) (by omega)
          (by intro h; omega)
        linear_combination (-1 : ℤ[X]) * S

lemma card_good_eq (r n : ℕ) :
    (Finset.univ.filter fun p : n.Partition => Good r p).card =
      ((G r n).filter (fun s => s.sum = n)).card := by
  apply Finset.card_bij (fun p _ => p.parts)
  · intro p hp
    have hg : Good r p := (Finset.mem_filter.mp hp).2
    rw [Finset.mem_filter, mem_G]
    exact ⟨⟨fun v hv => ⟨p.parts_pos hv, Nat.Partition.le_of_mem_parts hv⟩, hg⟩, p.parts_sum⟩
  · intro p _ q _ h
    exact Nat.Partition.ext h
  · intro s hs
    obtain ⟨hG, hsum⟩ := Finset.mem_filter.mp hs
    obtain ⟨hb, hg⟩ := (mem_G r n s).mp hG
    refine ⟨⟨s, fun {i} hi => (hb i hi).1, hsum⟩, ?_, rfl⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hg⟩

lemma coeff_Cs (r n L : ℕ) : (Cs r n L).coeff n =
    ((((G r n).filter (fun s => s.sum = n)).filter (fun s => s.card = L)).card : ℤ) := by
  unfold Cs
  rw [finsetSum_coeff, Finset.filter_filter, Finset.card_filter]
  push_cast
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s _
  rw [coeff_X_pow]
  by_cases h1 : s.card = L
  · by_cases h2 : s.sum = n
    · rw [if_pos h1, if_pos h2.symm, if_pos ⟨h2, h1⟩]
    · rw [if_pos h1, if_neg (fun h => h2 h.symm), if_neg (fun h => h2 h.1)]
  · rw [if_neg h1, if_neg (fun h => h1 h.2)]

lemma card_good_sum (r n : ℕ) :
    (((Finset.univ.filter fun p : n.Partition => Good r p).card : ℕ) : ℤ) =
      ∑ L ∈ Finset.range (n + 1), (Cs r n L).coeff n := by
  rw [card_good_eq, Finset.card_eq_sum_card_fiberwise (f := Multiset.card)
    (t := Finset.range (n + 1))]
  · push_cast
    apply Finset.sum_congr rfl
    intro L _
    rw [coeff_Cs]
  · intro s hs
    obtain ⟨hG, hsum⟩ := Finset.mem_filter.mp hs
    obtain ⟨hb, _⟩ := (mem_G r n s).mp hG
    have h := Multiset.card_nsmul_le_sum (fun x hx => (hb x hx).1)
    simp only [smul_eq_mul, mul_one] at h
    simp only [Finset.coe_range, Set.mem_Iio]
    omega

lemma e_even (k : ℕ) : e (2 * k) = k ^ 2 := by
  unfold e
  have : (2 * k) ^ 2 = k ^ 2 * 4 := by ring
  rw [this, Nat.mul_div_cancel _ (by norm_num)]

lemma e_odd (k : ℕ) : e (2 * k + 1) = k ^ 2 + k := by
  unfold e
  have : (2 * k + 1) ^ 2 = 1 + (k ^ 2 + k) * 4 := by ring
  rw [this, Nat.add_mul_div_right _ _ (by norm_num)]
  norm_num

lemma e_ge (L : ℕ) : L ≤ e L + 1 := by
  rcases Nat.even_or_odd' L with ⟨k, rfl | rfl⟩
  · rw [e_even]; nlinarith [sq_nonneg (k : ℤ), Nat.zero_le k, sq_nonneg ((k : ℤ) - 1)]
  · rw [e_odd]; nlinarith [Nat.zero_le k]

lemma coeff_Cs0 (n L : ℕ) : (Cs 0 n L).coeff n =
    if e (L + 1) ≤ n then pc L (n - e (L + 1)) else 0 := by
  rcases Nat.even_or_odd' L with ⟨k, rfl | rfl⟩
  · rw [(Cs0_closed n k).1, coeff_shift_Q _ _ _ _ (by omega), e_odd]
  · have h2 : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
    have h3 : k + 1 ≤ (k + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
    rw [(Cs0_closed n k).2, coeff_shift_Q _ _ _ _ (by omega), h2, e_even]

lemma coeff_Cs1 (n L : ℕ) : (Cs 1 n L).coeff n =
    if e L + L ≤ n then pc L (n - (e L + L)) else 0 := by
  rcases Nat.even_or_odd' L with ⟨k, rfl | rfl⟩
  · rcases k with _ | k
    · have h1 : (1 : ℤ[X]) = X ^ 0 * Q n 0 := by simp [Q_zero_right]
      rw [Nat.mul_zero, (Cs1_closed n).1, h1, coeff_shift_Q _ _ _ _ (by omega)]
      simp [e_zero]
    · have h2 : 2 * (k + 1) = 2 * k + 2 := by ring
      have h3 : e (2 * k + 2) + (2 * k + 2) = (k + 1) ^ 2 + 2 * (k + 1) := by
        rw [← h2, e_even]
      rw [h2, ((Cs1_closed n).2 k).2, coeff_shift_Q _ _ _ _ (by omega), h3]
  · have h3 : e (2 * k + 1) + (2 * k + 1) = k ^ 2 + 3 * k + 1 := by
      rw [e_odd]; ring
    rw [((Cs1_closed n).2 k).1, coeff_shift_Q _ _ _ _ (by omega), h3]

theorem final (n : ℕ) : A227134 n + A227135 n = A182372 n := by
  have hR : (A182372 n : ℤ) =
      ∑ L ∈ Finset.range (n + 2), (if e L ≤ n then pc L (n - e L) else 0) := by
    rw [← coeff_Ts, (Ts_closed n).2.1]
    unfold Tc
    rw [finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro L _
    exact coeff_shift_Q (e L) (n + 1) L n (by have := e_ge L; omega)
  have h0 : (A227134 n : ℤ) =
      ∑ L ∈ Finset.range (n + 1), (if e (L + 1) ≤ n then pc L (n - e (L + 1)) else 0) := by
    unfold A227134
    rw [card_good_sum]
    apply Finset.sum_congr rfl
    intro L _
    exact coeff_Cs0 n L
  have h1 : (A227135 n : ℤ) =
      ∑ L ∈ Finset.range (n + 1), (if e L + L ≤ n then pc L (n - (e L + L)) else 0) := by
    unfold A227135
    rw [card_good_sum]
    apply Finset.sum_congr rfl
    intro L _
    exact coeff_Cs1 n L
  have key : ∀ L : ℕ, (if e (L + 1) ≤ n then pc (L + 1) (n - e (L + 1)) else 0) =
      (if e (L + 1) ≤ n then pc L (n - e (L + 1)) else 0) +
      (if e (L + 1) + (L + 1) ≤ n then pc (L + 1) (n - (e (L + 1) + (L + 1))) else 0) := by
    intro L
    by_cases h : e (L + 1) ≤ n
    · rw [if_pos h, if_pos h, pc_succ]
      congr 1
      by_cases h2 : L + 1 ≤ n - e (L + 1)
      · rw [if_pos h2, if_pos (by omega), Nat.sub_sub]
      · rw [if_neg h2, if_neg (by omega)]
    · rw [if_neg h, if_neg h, if_neg (by omega), add_zero]
  have hsum : ∑ L ∈ Finset.range (n + 2), (if e L ≤ n then pc L (n - e L) else 0) =
      ∑ L ∈ Finset.range (n + 1), (if e (L + 1) ≤ n then pc L (n - e (L + 1)) else 0) +
      ∑ L ∈ Finset.range (n + 1), (if e L + L ≤ n then pc L (n - (e L + L)) else 0) := by
    rw [Finset.sum_range_succ' (fun L => if e L ≤ n then pc L (n - e L) else 0) (n + 1),
      Finset.sum_congr rfl (fun L _ => key L), Finset.sum_add_distrib]
    have hc1 := Finset.sum_range_succ'
      (fun L => if e L + L ≤ n then pc L (n - (e L + L)) else 0) (n + 1)
    have hc1' := Finset.sum_range_succ
      (fun L => if e L + L ≤ n then pc L (n - (e L + L)) else 0) (n + 1)
    have hz : ¬ (e (n + 1) + (n + 1) ≤ n) := by omega
    rw [if_neg hz, add_zero] at hc1'
    simp only [e_zero, Nat.sub_zero, add_zero] at hc1 ⊢
    linarith
  have hfin : ((A227134 n + A227135 n : ℕ) : ℤ) = (A182372 n : ℤ) := by
    push_cast
    rw [h0, h1, hR, hsum]
  exact_mod_cast hfin

end OMA.A227135P

theorem OMA.solution : type_of% @OMA.S_oeis_a227135.main := by
  intro n
  exact OMA.A227135P.final n
