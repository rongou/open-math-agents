import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H1_R2
import Mathlib

open Polynomial Finset

namespace OMA.Mord

lemma fact_dvd (a k : ℕ) : k.factorial ∣ 3 ^ k * ∏ i ∈ range k, (a + 3 * i) := by
  obtain ⟨s, m, hm, hk⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.factorial_ne_zero k) 3 (by norm_num)
  have hs : s ≤ k := by
    have h1 := sub_one_mul_padicValNat_factorial (p := 3) k
    have h2 : padicValNat 3 k.factorial = s := by
      rw [hk, padicValNat.mul (by positivity) (by rintro rfl; simp at hm),
        padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hm, add_zero]
    omega
  have hcop : Nat.Coprime 3 m := (Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 hm
  rw [hk]
  apply mul_dvd_mul (pow_dvd_pow 3 hs)
  -- choose b with 3 b ≡ a mod m
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hm; simp at hm
    · exact h
  obtain ⟨c, hc⟩ : ∃ c : ℕ, 3 * c ≡ 1 [MOD m] := by
    rcases Nat.lt_or_ge 1 m with h1 | h1
    · obtain ⟨c, -, hc⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop h1
      exact ⟨c, by rw [Nat.ModEq, hc, Nat.mod_eq_of_lt h1]⟩
    · have : m = 1 := by omega
      exact ⟨0, by rw [this]; exact Nat.modEq_one⟩
  have hmod : (∏ i ∈ range k, (a + 3 * i)) ≡ ∏ i ∈ range k, (3 * (c * a + i)) [MOD m] := by
    apply Nat.ModEq.prod
    intro i _
    have : 3 * (c * a + i) = (3 * c) * a + 3 * i := by ring
    rw [this]
    have := (hc.mul_right a).add_right (3 * i)
    simpa using this.symm
  have hd : m ∣ ∏ i ∈ range k, (3 * (c * a + i)) := by
    rw [prod_mul_distrib, ← Nat.ascFactorial_eq_prod_range]
    apply Dvd.dvd.mul_left
    exact (Dvd.intro_left _ hk.symm).trans (Nat.factorial_dvd_ascFactorial _ _)
  exact (hmod.dvd_iff dvd_rfl).2 hd

def f (a k : ℕ) : ℕ := (3 ^ k * ∏ i ∈ range k, (a + 3 * i)) / k.factorial

lemma f_mul (a k : ℕ) : f a k * k.factorial = 3 ^ k * ∏ i ∈ range k, (a + 3 * i) :=
  Nat.div_mul_cancel (fact_dvd a k)

lemma f_pos (a k : ℕ) (ha : 0 < a) : 0 < f a k := by
  have h := f_mul a k
  have : 0 < 3 ^ k * ∏ i ∈ range k, (a + 3 * i) :=
    Nat.mul_pos (by positivity) (prod_pos fun i _ => by omega)
  rw [← h] at this
  exact Nat.pos_of_mul_pos_right this

lemma f_le (a b k : ℕ) (h : a ≤ 3 * (b + 1)) : f a k ≤ 9 ^ k * 2 ^ (b + k) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos k)
  rw [f_mul]
  calc 3 ^ k * ∏ i ∈ range k, (a + 3 * i) ≤ 3 ^ k * ∏ i ∈ range k, (3 * ((b + 1) + i)) := by
        apply Nat.mul_le_mul_left
        apply prod_le_prod' 
        intro i _
        omega
    _ = 9 ^ k * ((b + k).choose k * k.factorial) := by
        rw [prod_mul_distrib, ← Nat.ascFactorial_eq_prod_range, Nat.ascFactorial_eq_factorial_mul_choose]
        simp only [prod_const, card_range]
        rw [show (9:ℕ) = 3 * 3 by norm_num, mul_pow]
        ring
    _ ≤ 9 ^ k * (2 ^ (b + k) * k.factorial) := by
        gcongr
        exact Nat.choose_le_two_pow _ _
    _ = _ := by ring

def W (j m : ℕ) : ℕ := f (3 * j + 2) m * f (3 * m + 4) j

lemma W_le (j m : ℕ) : W j m ≤ 8 * 36 ^ (j + m) := by
  have h1 := f_le (3 * j + 2) j m (by omega)
  have h2 := f_le (3 * m + 4) (m + 1) j (by omega)
  calc W j m ≤ (9 ^ m * 2 ^ (j + m)) * (9 ^ j * 2 ^ (m + 1 + j)) := Nat.mul_le_mul h1 h2
    _ = 2 * 36 ^ (j + m) := by
      rw [show (36:ℕ) = 9 * (2 * 2) by norm_num, mul_pow, mul_pow]
      ring
    _ ≤ _ := by gcongr; norm_num

def p (n : ℕ) : ℚ := ∏ i ∈ range n, (3 * (i : ℚ) + 2)
def q (n : ℕ) : ℚ := ∏ i ∈ range n, (3 * (i : ℚ) + 4)

lemma p_pos (n : ℕ) : 0 < p n := prod_pos fun i _ => by positivity
lemma q_pos (n : ℕ) : 0 < q n := prod_pos fun i _ => by positivity

lemma f_mulq (a k : ℕ) : (f a k : ℚ) * k.factorial = 3 ^ k * ∏ i ∈ range k, ((a : ℚ) + 3 * i) := by
  have := f_mul a k
  exact_mod_cast this

lemma W_eq (j m : ℕ) : (W j m : ℚ) * (j.factorial * m.factorial * p j * q m)
    = 3 ^ (j + m) * (p (j + m) * q (j + m)) := by
  have hp : p (j + m) = p j * ∏ i ∈ range m, (((3 * j + 2 : ℕ) : ℚ) + 3 * i) := by
    unfold p
    rw [prod_range_add]
    congr 1
    apply prod_congr rfl
    intro i _
    push_cast; ring
  have hq : q (j + m) = q m * ∏ i ∈ range j, (((3 * m + 4 : ℕ) : ℚ) + 3 * i) := by
    unfold q
    rw [add_comm j m, prod_range_add]
    congr 1
    apply prod_congr rfl
    intro i _
    push_cast; ring
  have h1 := f_mulq (3 * j + 2) m
  have h2 := f_mulq (3 * m + 4) j
  rw [hp, hq]
  unfold W
  rw [Nat.cast_mul]
  calc _ = ((f (3 * j + 2) m : ℚ) * m.factorial) * ((f (3 * m + 4) j : ℚ) * j.factorial) * (p j * q m) := by ring
    _ = _ := by rw [h1, h2, pow_add]; ring

lemma split (h : ℚ → ℚ) (j m : ℕ) : ∏ k ∈ range (j + m + 1), h ((j : ℚ) - k)
    = h 0 * (∏ i ∈ range j, h ((i : ℚ) + 1)) * ∏ i ∈ range m, h (-((i : ℚ) + 1)) := by
  induction m with
  | zero =>
    simp only [add_zero, range_zero, prod_empty, mul_one]
    induction j with
    | zero => simp
    | succ j ih =>
      rw [prod_range_succ', prod_range_succ (fun i : ℕ => h ((i : ℚ) + 1)), ← mul_assoc, ← ih]
      congr 1
      · apply prod_congr rfl
        intro i _
        congr 1; push_cast; ring
      · congr 1; push_cast; ring
  | succ m ih =>
    rw [← add_assoc, prod_range_succ, ih, prod_range_succ (fun i : ℕ => h (-((i : ℚ) + 1))), ← mul_assoc]
    congr 2
    push_cast; ring

lemma prod_shift (n : ℕ) : (∏ i ∈ range n, (3 * ((i : ℚ) + 1))) = 3 ^ n * n.factorial := by
  rw [prod_mul_distrib]
  simp only [prod_const, card_range]
  congr 1
  induction n with
  | zero => simp
  | succ n ih => rw [prod_range_succ, ih, Nat.factorial_succ]; push_cast; ring

lemma prod_erase0 (j m : ℕ) : ∏ k ∈ (range (j + m + 1)).erase j, (3 * ((j : ℚ) - k))
    = (-1) ^ m * 3 ^ (j + m) * (j.factorial * m.factorial) := by
  have hh := split (fun x => if x = 0 then 1 else 3 * x) j m
  have e1 : ∏ k ∈ (range (j + m + 1)).erase j, (3 * ((j : ℚ) - k))
      = ∏ k ∈ range (j + m + 1), (fun x : ℚ => if x = 0 then 1 else 3 * x) ((j : ℚ) - k) := by
    rw [← prod_erase (s := range (j + m + 1)) (a := j)]
    · apply prod_congr rfl
      intro k hk
      have hne : k ≠ j := (mem_erase.1 hk).1
      have : (j : ℚ) - k ≠ 0 := by
        rw [sub_ne_zero]; exact_mod_cast hne.symm
      simp [this]
    · simp
  rw [e1, hh]
  have a1 : ∏ i ∈ range j, (fun x : ℚ => if x = 0 then 1 else 3 * x) ((i : ℚ) + 1) = 3 ^ j * j.factorial := by
    rw [← prod_shift]
    apply prod_congr rfl
    intro i _
    have : (i : ℚ) + 1 ≠ 0 := by positivity
    simp [this]
  have a2 : ∏ i ∈ range m, (fun x : ℚ => if x = 0 then 1 else 3 * x) (-((i : ℚ) + 1)) = (-1) ^ m * (3 ^ m * m.factorial) := by
    rw [← prod_shift]
    have : ((-1 : ℚ)) ^ m = ∏ i ∈ range m, (-1 : ℚ) := by simp
    rw [this, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    have : -((i : ℚ) + 1) ≠ 0 := by
      have : (i : ℚ) + 1 ≠ 0 := by positivity
      exact neg_ne_zero.2 this
    simp only [this, if_false]; ring
  rw [a1, a2]
  simp only [if_true]
  rw [pow_add]; ring

lemma prod_A (j m : ℕ) : ∏ k ∈ range (j + m + 1), (3 * ((j : ℚ) - k) - 1)
    = - ((-1) ^ m * (p j * q m)) := by
  have hh := split (fun x => 3 * x - 1) j m
  rw [hh]
  have a1 : ∏ i ∈ range j, (3 * ((i : ℚ) + 1) - 1) = p j := by
    apply prod_congr rfl; intro i _; ring
  have a2 : ∏ i ∈ range m, (3 * (-((i : ℚ) + 1)) - 1) = (-1) ^ m * q m := by
    have : ((-1 : ℚ)) ^ m = ∏ i ∈ range m, (-1 : ℚ) := by simp
    rw [this, q, ← prod_mul_distrib]
    apply prod_congr rfl; intro i _; ring
  rw [a1, a2]; ring

lemma prod_B (j m : ℕ) : ∏ k ∈ range (j + m + 1), (3 * ((j : ℚ) - k) + 1)
    = (-1) ^ m * (q j * p m) := by
  have hh := split (fun x => 3 * x + 1) j m
  rw [hh]
  have a1 : ∏ i ∈ range j, (3 * ((i : ℚ) + 1) + 1) = q j := by
    apply prod_congr rfl; intro i _; ring
  have a2 : ∏ i ∈ range m, (3 * (-((i : ℚ) + 1)) + 1) = (-1) ^ m * p m := by
    have : ((-1 : ℚ)) ^ m = ∏ i ∈ range m, (-1 : ℚ) := by simp
    rw [this, p, ← prod_mul_distrib]
    apply prod_congr rfl; intro i _; ring
  rw [a1, a2]; ring

def v : ℕ ⊕ ℕ → ℚ := Sum.elim (fun j => 3 * (j : ℚ)) (fun j => 3 * (j : ℚ) + 1)

lemma v_inj : Function.Injective v := by
  have key : ∀ a b : ℕ, (3 * (a : ℚ)) ≠ 3 * (b : ℚ) + 1 := by
    intro a b h
    have : 3 * a = 3 * b + 1 := by exact_mod_cast h
    omega
  rintro (a | a) (b | b) h
  · simp [v] at h; simp [h]
  · exact absurd h (key a b)
  · exact absurd h.symm (key b a)
  · simp [v] at h; simp [h]

lemma neg_one_sq_pow (m : ℕ) : ((-1 : ℚ)) ^ m * (-1) ^ m = 1 := by
  rw [← mul_pow]; norm_num

lemma moment (r : ℕ) (P : ℚ[X]) (hP : P.natDegree ≤ 2 * r) :
    ∑ j ∈ range (r + 1), (W j (r - j) : ℚ) * P.eval (3 * (j : ℚ))
      = ∑ j ∈ range (r + 1), (W (r - j) j : ℚ) * P.eval (3 * (j : ℚ) + 1) := by
  set s : Finset (ℕ ⊕ ℕ) := (range (r + 1)).disjSum (range (r + 1)) with hs
  have hcard : #s = 2 * r + 2 := by rw [hs, card_disjSum, card_range]; ring
  have hdeg : P.degree < #s := by
    refine lt_of_le_of_lt degree_le_natDegree ?_
    rw [hcard]
    exact_mod_cast (by omega : P.natDegree < 2 * r + 2)
  have hL := Lagrange.coeff_eq_sum (s := s) (v := v) (v_inj.injOn) hdeg
  rw [coeff_eq_zero_of_natDegree_lt (by rw [hcard]; omega), hs, sum_disjSum] at hL
  set c : ℚ := 1 / (9 ^ r * (p r * q r)) with hc
  have hcne : c ≠ 0 := by
    have := p_pos r
    have := q_pos r
    rw [hc]; positivity
  have e1 : ∀ j ∈ range (r + 1), P.eval (v (Sum.inl j)) /
      ∏ i ∈ ((range (r + 1)).disjSum (range (r + 1))).erase (Sum.inl j), (v (Sum.inl j) - v i)
      = -c * ((W j (r - j) : ℚ) * P.eval (3 * (j : ℚ))) := by
    intro j hj
    obtain ⟨m, rfl⟩ : ∃ m, r = j + m := ⟨r - j, by have := mem_range.1 hj; omega⟩
    have he : ((range (j + m + 1)).disjSum (range (j + m + 1))).erase (Sum.inl j)
        = ((range (j + m + 1)).erase j).disjSum (range (j + m + 1)) := by
      ext (x | x) <;> simp
    rw [he, prod_disjSum]
    have h1 : ∏ k ∈ (range (j + m + 1)).erase j, (v (Sum.inl j) - v (Sum.inl k))
        = (-1) ^ m * 3 ^ (j + m) * (j.factorial * m.factorial) := by
      rw [← prod_erase0]; apply prod_congr rfl; intro k _; simp only [v, Sum.elim_inl]; ring
    have h2 : ∏ k ∈ range (j + m + 1), (v (Sum.inl j) - v (Sum.inr k))
        = - ((-1) ^ m * (p j * q m)) := by
      rw [← prod_A]; apply prod_congr rfl; intro k _; simp only [v, Sum.elim_inl, Sum.elim_inr]; ring
    rw [h1, h2, show j + m - j = m by omega]
    have hW := W_eq j m
    have hpj := (p_pos j).ne'
    have hqm := (q_pos m).ne'
    have hpr := (p_pos (j+m)).ne'
    have hqr := (q_pos (j+m)).ne'
    have hj0 : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    have hm0 : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    have h1m : ((-1 : ℚ)) ^ m ≠ 0 := by positivity
    have hden : (-1 : ℚ) ^ m * 3 ^ (j + m) * (j.factorial * m.factorial) * -((-1) ^ m * (p j * q m))
        = -(3 ^ (j + m) * (j.factorial * m.factorial * p j * q m)) := by
      linear_combination (-(3 ^ (j + m) * (j.factorial * m.factorial * p j * q m))) * neg_one_sq_pow m
    rw [hden, hc, show (9 : ℚ) ^ (j+m) = 3 ^ (j+m) * 3 ^ (j+m) by rw [← mul_pow]; norm_num]
    have hD : (j.factorial * m.factorial * p j * q m : ℚ) ≠ 0 := by positivity
    simp only [v, Sum.elim_inl]
    rw [div_eq_iff (by simp [hD, hpj, hqm, hj0, hm0])]
    field_simp
    linear_combination (-(P.eval (3 * (j:ℚ)))) * hW
  have e2 : ∀ j ∈ range (r + 1), P.eval (v (Sum.inr j)) /
      ∏ i ∈ ((range (r + 1)).disjSum (range (r + 1))).erase (Sum.inr j), (v (Sum.inr j) - v i)
      = c * ((W (r - j) j : ℚ) * P.eval (3 * (j : ℚ) + 1)) := by
    intro j hj
    obtain ⟨m, rfl⟩ : ∃ m, r = j + m := ⟨r - j, by have := mem_range.1 hj; omega⟩
    have he : ((range (j + m + 1)).disjSum (range (j + m + 1))).erase (Sum.inr j)
        = (range (j + m + 1)).disjSum ((range (j + m + 1)).erase j) := by
      ext (x | x) <;> simp
    rw [he, prod_disjSum]
    have h1 : ∏ k ∈ (range (j + m + 1)).erase j, (v (Sum.inr j) - v (Sum.inr k))
        = (-1) ^ m * 3 ^ (j + m) * (j.factorial * m.factorial) := by
      rw [← prod_erase0]; apply prod_congr rfl; intro k _; simp only [v, Sum.elim_inr]; ring
    have h2 : ∏ k ∈ range (j + m + 1), (v (Sum.inr j) - v (Sum.inl k))
        = (-1) ^ m * (q j * p m) := by
      rw [← prod_B]; apply prod_congr rfl; intro k _; simp only [v, Sum.elim_inl, Sum.elim_inr]; ring
    rw [h1, h2, show j + m - j = m by omega]
    have hW := W_eq m j
    rw [add_comm m j] at hW
    have hpj := (q_pos j).ne'
    have hqm := (p_pos m).ne'
    have hpr := (p_pos (j+m)).ne'
    have hqr := (q_pos (j+m)).ne'
    have hj0 : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    have hm0 : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    have hden : (-1 : ℚ) ^ m * (q j * p m) * ((-1) ^ m * 3 ^ (j + m) * (j.factorial * m.factorial))
        = (3 ^ (j + m) * (m.factorial * j.factorial * p m * q j)) := by
      linear_combination ((3 ^ (j + m) * (m.factorial * j.factorial * p m * q j))) * neg_one_sq_pow m
    rw [hden, hc, show (9 : ℚ) ^ (j+m) = 3 ^ (j+m) * 3 ^ (j+m) by rw [← mul_pow]; norm_num]
    simp only [v, Sum.elim_inr]
    rw [div_eq_iff (by simp [hpj, hqm, hj0, hm0])]
    field_simp
    linear_combination (-(P.eval (3 * (j:ℚ) + 1))) * hW
  rw [sum_congr rfl e1, sum_congr rfl e2, ← mul_sum, ← mul_sum] at hL
  have : c * (∑ j ∈ range (r + 1), (W (r - j) j : ℚ) * P.eval (3 * (j : ℚ) + 1)
     - ∑ j ∈ range (r + 1), (W j (r - j) : ℚ) * P.eval (3 * (j : ℚ))) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hcne
  · linarith

def cc (r k : ℕ) : ℤ := ∑ j ∈ range (r + 1), (W j (r - j) : ℤ) * ((3 * j).choose k : ℤ)
      - ∑ j ∈ range (r + 1), (W (r - j) j : ℤ) * ((3 * j + 1).choose k : ℤ)

lemma choose_poly (k : ℕ) : ∃ P : ℚ[X], P.natDegree ≤ k ∧ ∀ n : ℕ, P.eval (n : ℚ) = (n.choose k : ℚ) := by
  refine ⟨C ((k.factorial : ℚ)⁻¹) * descPochhammer ℚ k, ?_, ?_⟩
  · refine (natDegree_C_mul_le _ _).trans ?_
    rw [descPochhammer_natDegree]
  · intro n
    rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    have : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    field_simp

lemma cc_zero (r k : ℕ) (hk : k ≤ 2 * r) : cc r k = 0 := by
  obtain ⟨P, hP, hPe⟩ := choose_poly k
  have := moment r P (hP.trans hk)
  have h1 : ((cc r k : ℤ) : ℚ) = 0 := by
    unfold cc
    push_cast
    rw [sub_eq_zero]
    convert this using 2 with j _ j _
    · rw [← hPe]; push_cast; rfl
    · rw [← hPe]; push_cast; rfl
  exact_mod_cast h1

lemma two_bound (r : ℕ) : r + 1 ≤ 2 ^ r := Nat.lt_two_pow_self

lemma cc_bound (r k : ℕ) : |cc r k| ≤ 32 * 576 ^ r := by
  have b1 : ∀ j ∈ range (r + 1), (W j (r - j) : ℤ) * ((3 * j).choose k : ℤ) ≤ 8 * 36 ^ r * 2 ^ (3 * r + 1) := by
    intro j hj
    have hj' := mem_range.1 hj
    have h1 := W_le j (r - j)
    rw [show j + (r - j) = r by omega] at h1
    have h2 : (3 * j).choose k ≤ 2 ^ (3 * r + 1) :=
      (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact_mod_cast Nat.mul_le_mul h1 h2
  have b2 : ∀ j ∈ range (r + 1), (W (r - j) j : ℤ) * ((3 * j + 1).choose k : ℤ) ≤ 8 * 36 ^ r * 2 ^ (3 * r + 1) := by
    intro j hj
    have hj' := mem_range.1 hj
    have h1 := W_le (r - j) j
    rw [show (r - j) + j = r by omega] at h1
    have h2 : (3 * j + 1).choose k ≤ 2 ^ (3 * r + 1) :=
      (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact_mod_cast Nat.mul_le_mul h1 h2
  have s1 := sum_le_card_nsmul _ _ _ b1
  have s2 := sum_le_card_nsmul _ _ _ b2
  have p1 : 0 ≤ ∑ j ∈ range (r + 1), (W j (r - j) : ℤ) * ((3 * j).choose k : ℤ) := sum_nonneg fun _ _ => by positivity
  have p2 : 0 ≤ ∑ j ∈ range (r + 1), (W (r - j) j : ℤ) * ((3 * j + 1).choose k : ℤ) := sum_nonneg fun _ _ => by positivity
  simp only [card_range, nsmul_eq_mul] at s1 s2
  have t : ((r + 1 : ℕ) : ℤ) * (8 * 36 ^ r * 2 ^ (3 * r + 1)) ≤ 32 * 576 ^ r := by
    have h := two_bound r
    have h' : ((r + 1 : ℕ) : ℤ) ≤ 2 ^ r := by exact_mod_cast h
    calc ((r + 1 : ℕ) : ℤ) * (8 * 36 ^ r * 2 ^ (3 * r + 1)) ≤ 2 ^ r * (8 * 36 ^ r * 2 ^ (3 * r + 1)) := by gcongr
      _ = 16 * 576 ^ r := by
        rw [show (576 : ℤ) = 2 * 36 * 2 ^ 3 by norm_num, mul_pow, mul_pow, ← pow_mul, pow_succ]; ring
      _ ≤ _ := by gcongr; norm_num
  unfold cc
  rw [abs_le]
  constructor <;> linarith

noncomputable def A (r : ℕ) : ℂ[X] := ∑ j ∈ range (r + 1), C (W j (r - j) : ℂ) * X ^ j
noncomputable def B (r : ℕ) : ℂ[X] := ∑ j ∈ range (r + 1), C (W (r - j) j : ℂ) * X ^ j
noncomputable def F (r : ℕ) : ℂ[X] := (A r).comp (X ^ 3) - X * (B r).comp (X ^ 3)

lemma X_expand (n N : ℕ) (h : n < N) : (X ^ n : ℂ[X]) = ∑ k ∈ range N, C ((n.choose k : ℕ) : ℂ) * (X - 1) ^ k := by
  have h1 : (X ^ n : ℂ[X]) = ((X - 1) + 1) ^ n := by rw [sub_add_cancel]
  rw [h1, add_pow]
  have : range (n + 1) ⊆ range N := range_subset_range.2 h
  rw [← sum_subset this]
  · apply sum_congr rfl
    intro k _
    simp only [one_pow, mul_one, map_natCast]
    ring
  · intro k _ hk
    have : n < k := by simpa using hk
    simp [Nat.choose_eq_zero_of_lt this]

lemma F_eq (r : ℕ) : F r = ∑ k ∈ range (3 * r + 2), C ((cc r k : ℤ) : ℂ) * (X - 1) ^ k := by
  have e1 : (A r).comp (X ^ 3) = ∑ j ∈ range (r + 1), C (W j (r - j) : ℂ) *
      ∑ k ∈ range (3 * r + 2), C (((3 * j).choose k : ℕ) : ℂ) * (X - 1) ^ k := by
    unfold A
    rw [Polynomial.sum_comp]
    apply sum_congr rfl
    intro j hj
    have := mem_range.1 hj
    rw [← X_expand (3 * j) (3 * r + 2) (by omega)]
    simp [pow_mul]
  have e2 : X * (B r).comp (X ^ 3) = ∑ j ∈ range (r + 1), C (W (r - j) j : ℂ) *
      ∑ k ∈ range (3 * r + 2), C (((3 * j + 1).choose k : ℕ) : ℂ) * (X - 1) ^ k := by
    unfold B
    rw [Polynomial.sum_comp, mul_sum]
    apply sum_congr rfl
    intro j hj
    have := mem_range.1 hj
    rw [← X_expand (3 * j + 1) (3 * r + 2) (by omega)]
    simp [pow_mul, pow_succ]
    ring
  unfold F
  rw [e1, e2]
  simp only [mul_sum]
  rw [sum_comm, sum_comm (s := range (r + 1)) (t := range (3 * r + 2)), ← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  unfold cc
  push_cast
  simp only [map_sub, map_sum, map_mul, sub_mul, sum_mul, mul_assoc]

lemma F_dvd (r : ℕ) : (X - 1 : ℂ[X]) ^ (2 * r + 1) ∣ F r := by
  rw [F_eq]
  apply dvd_sum
  intro k _
  by_cases hk : k ≤ 2 * r
  · simp [cc_zero r k hk]
  · exact Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _

noncomputable def Dt (r : ℕ) : ℂ[X] := A r * B (r + 1) - A (r + 1) * B r

lemma A_deg (r : ℕ) : (A r).natDegree ≤ r := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have := mem_range.1 hj
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

lemma B_deg (r : ℕ) : (B r).natDegree ≤ r := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have := mem_range.1 hj
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

lemma Dt_deg (r : ℕ) : (Dt r).natDegree ≤ 2 * r + 1 := by
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · exact natDegree_mul_le.trans (by have := A_deg r; have := B_deg (r+1); omega)
  · exact natDegree_mul_le.trans (by have := A_deg (r+1); have := B_deg r; omega)

lemma Dt_dvd_comp (r : ℕ) : (X - 1 : ℂ[X]) ^ (2 * r + 1) ∣ (Dt r).comp (X ^ 3) := by
  have : (Dt r).comp (X ^ 3) = (B (r + 1)).comp (X ^ 3) * F r - (B r).comp (X ^ 3) * F (r + 1) := by
    unfold Dt F
    simp only [sub_comp, mul_comp]
    ring
  rw [this]
  apply dvd_sub
  · exact (F_dvd r).mul_left _
  · exact ((pow_dvd_pow _ (by omega)).trans (F_dvd (r + 1))).mul_left _

lemma f_zero (a : ℕ) : f a 0 = 1 := by simp [f]

lemma f_succ (a r : ℕ) : f a (r + 1) * (r + 1) = 3 * (a + 3 * r) * f a r := by
  have h1 := f_mul a (r + 1)
  have h2 := f_mul a r
  rw [prod_range_succ, Nat.factorial_succ, pow_succ] at h1
  apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos r)
  calc f a (r + 1) * (r + 1) * r.factorial = f a (r + 1) * ((r + 1) * r.factorial) := by ring
    _ = 3 * (a + 3 * r) * (f a r * r.factorial) := by rw [h1, h2]; ring
    _ = _ := by ring

lemma Dt_zero (r : ℕ) : (Dt r).eval 0 ≠ 0 := by
  have hA : ∀ r, (A r).eval 0 = (f 2 r : ℂ) := by
    intro r
    unfold A
    rw [eval_finsetSum, sum_eq_single 0]
    · simp [W, f_zero]
    · intro j _ hj; simp [hj]
    · simp
  have hB : ∀ r, (B r).eval 0 = (f 4 r : ℂ) := by
    intro r
    unfold B
    rw [eval_finsetSum, sum_eq_single 0]
    · simp [W, f_zero]
    · intro j _ hj; simp [hj]
    · simp
  unfold Dt
  rw [eval_sub, eval_mul, eval_mul, hA, hB, hA, hB, sub_ne_zero]
  intro h
  have h' : f 2 r * f 4 (r + 1) = f 2 (r + 1) * f 4 r := by exact_mod_cast h
  have h2 := f_succ 2 r
  have h4 := f_succ 4 r
  have p2 := f_pos 2 r (by norm_num)
  have p4 := f_pos 4 r (by norm_num)
  have hpp : 0 < f 2 r * f 4 r := Nat.mul_pos p2 p4
  have : f 2 r * (f 4 (r + 1) * (r + 1)) = (f 2 (r + 1) * (r + 1)) * f 4 r := by
    calc _ = f 2 r * f 4 (r + 1) * (r + 1) := by ring
      _ = _ := by rw [h']; ring
  rw [h2, h4] at this
  nlinarith

lemma Dt_dvd (r : ℕ) : (X - 1 : ℂ[X]) ^ (2 * r + 1) ∣ Dt r := by
  have hne : Dt r ≠ 0 := by
    intro h; apply Dt_zero r; rw [h]; simp
  obtain ⟨E, hE, hEd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd (Dt r) hne 1
  set m := rootMultiplicity 1 (Dt r)
  by_cases hm : 2 * r + 1 ≤ m
  · rw [hE]
    simp only [map_one]
    exact (pow_dvd_pow _ hm).mul_right _
  · exfalso
    have hd := Dt_dvd_comp r
    rw [hE] at hd
    have e : (((X : ℂ[X]) - C 1) ^ m * E).comp (X ^ 3) = (X - 1) ^ m * ((X ^ 2 + X + 1) ^ m * E.comp (X ^ 3)) := by
      rw [mul_comp, pow_comp, sub_comp, X_comp, C_comp, ← mul_assoc, ← mul_pow]
      congr 2
      simp only [map_one]; ring
    rw [e] at hd
    have hd2 : (X - 1 : ℂ[X]) ^ m * (X - 1) ∣ (X - 1) ^ m * ((X ^ 2 + X + 1) ^ m * E.comp (X ^ 3)) := by
      rw [← pow_succ]
      exact (pow_dvd_pow _ (by omega)).trans hd
    have hX : (X - 1 : ℂ[X]) ≠ 0 := by
      have := X_sub_C_ne_zero (1 : ℂ)
      simpa using this
    have hd3 := (mul_dvd_mul_iff_left (pow_ne_zero m hX)).1 hd2
    have hr : IsRoot ((X ^ 2 + X + 1) ^ m * E.comp (X ^ 3)) (1 : ℂ) := by
      rw [← dvd_iff_isRoot]; simpa using hd3
    rw [IsRoot, eval_mul, eval_comp] at hr
    simp only [eval_pow, eval_add, eval_X, eval_one, one_pow] at hr
    have h3 : ((1 : ℂ) + 1 + 1) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
    have : eval 1 E = 0 := by simpa [h3] using hr
    exact hEd (dvd_iff_isRoot.2 this)

lemma Dt_ne (r : ℕ) (w : ℂ) (hw : w ≠ 1) : (Dt r).eval w ≠ 0 := by
  obtain ⟨E, hE⟩ := Dt_dvd r
  have hne : Dt r ≠ 0 := by
    intro h; apply Dt_zero r; rw [h]; simp
  have hEne : E ≠ 0 := by rintro rfl; simp at hE; exact hne hE
  have hX : (X - 1 : ℂ[X]).natDegree = 1 := by
    have := natDegree_X_sub_C (1 : ℂ); simpa using this
  have hX0 : (X - 1 : ℂ[X]) ≠ 0 := by
    have := X_sub_C_ne_zero (1 : ℂ)
    simpa using this
  have hd := Dt_deg r
  rw [hE, natDegree_mul (pow_ne_zero _ hX0) hEne, natDegree_pow, hX] at hd
  have h0 : E.natDegree = 0 := by omega
  rw [eq_C_of_natDegree_eq_zero h0] at hE
  have hz := Dt_zero r
  rw [hE] at hz ⊢
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_one, eval_C] at hz ⊢
  exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.2 hw)) (right_ne_zero_of_mul hz)

end OMA.Mord

namespace OMA.Mord

noncomputable def S : Subring ℂ := GaussianInt.toComplex.range

lemma S_conj {x : ℂ} (hx : x ∈ S) : (starRingEnd ℂ) x ∈ S := by
  obtain ⟨g, rfl⟩ := hx
  exact ⟨star g, by rw [GaussianInt.toComplex_star]⟩

lemma S_norm {x : ℂ} (hx : x ∈ S) (h0 : x ≠ 0) : 1 ≤ ‖x‖ := by
  obtain ⟨g, rfl⟩ := hx
  have hg : g ≠ 0 := by rintro rfl; simp at h0
  have h1 : 0 < Zsqrtd.norm g := GaussianInt.norm_pos.2 hg
  have h2 : (1 : ℝ) ≤ Complex.normSq (GaussianInt.toComplex g) := by
    rw [← GaussianInt.intCast_real_norm]
    exact_mod_cast h1
  rw [Complex.normSq_eq_norm_sq] at h2
  nlinarith [norm_nonneg (GaussianInt.toComplex g)]

noncomputable def At (r : ℕ) (a : ℂ) : ℂ :=
  ∑ j ∈ range (r + 1), (W j (r - j) : ℂ) * (a ^ j * (starRingEnd ℂ) a ^ (r - j))
noncomputable def Bt (r : ℕ) (a : ℂ) : ℂ :=
  ∑ j ∈ range (r + 1), (W (r - j) j : ℂ) * (a ^ j * (starRingEnd ℂ) a ^ (r - j))

lemma At_mem (r : ℕ) {a : ℂ} (h : a ∈ S) : At r a ∈ S :=
  sum_mem fun _ _ => mul_mem (natCast_mem S _) (mul_mem (pow_mem h _) (pow_mem (S_conj h) _))
lemma Bt_mem (r : ℕ) {a : ℂ} (h : a ∈ S) : Bt r a ∈ S :=
  sum_mem fun _ _ => mul_mem (natCast_mem S _) (mul_mem (pow_mem h _) (pow_mem (S_conj h) _))

lemma hom_aux (a c : ℂ) (hc : c ≠ 0) (j r : ℕ) (hj : j ≤ r) : a ^ j * c ^ (r - j) = c ^ r * (a / c) ^ j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [show j + m - j = m by omega, div_pow, pow_add]
  field_simp

lemma At_eq (r : ℕ) (a : ℂ) (h : (starRingEnd ℂ) a ≠ 0) :
    At r a = (starRingEnd ℂ) a ^ r * (A r).eval (a / (starRingEnd ℂ) a) := by
  unfold At A
  rw [eval_finsetSum, mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [hom_aux _ _ h j r (by have := mem_range.1 hj; omega)]
  simp only [eval_mul, eval_C, eval_pow, eval_X]; ring

lemma Bt_eq (r : ℕ) (a : ℂ) (h : (starRingEnd ℂ) a ≠ 0) :
    Bt r a = (starRingEnd ℂ) a ^ r * (B r).eval (a / (starRingEnd ℂ) a) := by
  unfold Bt B
  rw [eval_finsetSum, mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [hom_aux _ _ h j r (by have := mem_range.1 hj; omega)]
  simp only [eval_mul, eval_C, eval_pow, eval_X]; ring

lemma det_ne (r : ℕ) (a : ℂ) (h : a ≠ (starRingEnd ℂ) a) :
    At r a * Bt (r + 1) a - At (r + 1) a * Bt r a ≠ 0 := by
  have h0 : (starRingEnd ℂ) a ≠ 0 := by
    intro h1
    have : a = 0 := by simpa using h1
    apply h; rw [this]; simp
  rw [At_eq r a h0, At_eq (r+1) a h0, Bt_eq r a h0, Bt_eq (r+1) a h0]
  have hw : a / (starRingEnd ℂ) a ≠ 1 := by
    intro h1; exact h ((div_eq_one_iff_eq h0).1 h1)
  have hD := Dt_ne r _ hw
  unfold Dt at hD
  rw [eval_sub, eval_mul, eval_mul] at hD
  have e : (starRingEnd ℂ) a ^ r * eval (a / (starRingEnd ℂ) a) (A r) *
      ((starRingEnd ℂ) a ^ (r + 1) * eval (a / (starRingEnd ℂ) a) (B (r + 1))) -
      (starRingEnd ℂ) a ^ (r + 1) * eval (a / (starRingEnd ℂ) a) (A (r + 1)) *
      ((starRingEnd ℂ) a ^ r * eval (a / (starRingEnd ℂ) a) (B r)) =
      ((starRingEnd ℂ) a ^ r * (starRingEnd ℂ) a ^ (r + 1)) * (eval (a / (starRingEnd ℂ) a) (A r) * eval (a / (starRingEnd ℂ) a) (B (r + 1)) -
        eval (a / (starRingEnd ℂ) a) (A (r + 1)) * eval (a / (starRingEnd ℂ) a) (B r)) := by ring
  rw [e]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h0)) hD

lemma Bt_norm (r : ℕ) (a : ℂ) : ‖Bt r a‖ ≤ 8 * 72 ^ r * ‖a‖ ^ r := by
  unfold Bt
  have hb : ∀ j ∈ range (r + 1), ‖(W (r - j) j : ℂ) * (a ^ j * (starRingEnd ℂ) a ^ (r - j))‖ ≤ 8 * 36 ^ r * ‖a‖ ^ r := by
    intro j hj
    have hj' := mem_range.1 hj
    have h1 := W_le (r - j) j
    rw [show (r - j) + j = r by omega] at h1
    have h2 : (W (r - j) j : ℝ) ≤ 8 * 36 ^ r := by exact_mod_cast h1
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_conj, ← pow_add, show j + (r - j) = r by omega,
      Complex.norm_natCast]
    gcongr
  refine (norm_sum_le_of_le _ hb).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  have h : ((r + 1 : ℕ) : ℝ) ≤ 2 ^ r := by exact_mod_cast two_bound r
  calc ((r + 1 : ℕ) : ℝ) * (8 * 36 ^ r * ‖a‖ ^ r) ≤ 2 ^ r * (8 * 36 ^ r * ‖a‖ ^ r) := by gcongr
    _ = _ := by rw [show (72 : ℝ) = 2 * 36 by norm_num, mul_pow]; ring

lemma three_bound (r : ℕ) : 3 * r + 2 ≤ 2 * 4 ^ r := by
  induction r with
  | zero => norm_num
  | succ n ih =>
    have := Nat.one_le_pow n 4 (by norm_num)
    rw [pow_succ]; omega

lemma F_norm (r : ℕ) (t : ℂ) (e : ℝ) (he : ‖t - 1‖ ≤ e) (he1 : e ≤ 1) :
    ‖(F r).eval t‖ ≤ 64 * 2304 ^ r * e ^ (2 * r + 1) := by
  have he0 : 0 ≤ e := (norm_nonneg _).trans he
  rw [F_eq, eval_finsetSum]
  have hb : ∀ k ∈ range (3 * r + 2), ‖eval t (C ((cc r k : ℤ) : ℂ) * (X - 1) ^ k)‖ ≤ 32 * 576 ^ r * e ^ (2 * r + 1) := by
    intro k _
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_one]
    by_cases hk : k ≤ 2 * r
    · rw [cc_zero r k hk]; simp; positivity
    · rw [norm_mul, norm_pow, Complex.norm_intCast]
      have h1 : |((cc r k : ℤ) : ℝ)| ≤ 32 * 576 ^ r := by exact_mod_cast cc_bound r k
      have h2 : ‖t - 1‖ ^ k ≤ e ^ (2 * r + 1) :=
        (pow_le_pow_left₀ (norm_nonneg _) he k).trans (pow_le_pow_of_le_one he0 he1 (by omega))
      gcongr
  refine (norm_sum_le_of_le _ hb).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  have h : ((3 * r + 2 : ℕ) : ℝ) ≤ 2 * 4 ^ r := by
    have : 3 * r + 2 ≤ 2 * 4 ^ r := by
      exact three_bound r
    exact_mod_cast this
  calc ((3 * r + 2 : ℕ) : ℝ) * (32 * 576 ^ r * e ^ (2 * r + 1)) ≤ (2 * 4 ^ r) * (32 * 576 ^ r * e ^ (2 * r + 1)) := by gcongr
    _ = _ := by rw [show (2304 : ℝ) = 4 * 576 by norm_num, mul_pow]; ring

lemma lin_eq (r : ℕ) (z : ℂ) (hz : z ≠ 0) :
    (starRingEnd ℂ) z * At r (z ^ 3) - z * Bt r (z ^ 3)
      = (starRingEnd ℂ) z ^ (3 * r + 1) * (F r).eval (z / (starRingEnd ℂ) z) := by
  have hc : (starRingEnd ℂ) z ≠ 0 := by simpa using hz
  have hc3 : (starRingEnd ℂ) (z ^ 3) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ hc
  rw [At_eq r _ hc3, Bt_eq r _ hc3]
  unfold F
  simp only [eval_sub, eval_mul, eval_comp, eval_pow, eval_X, map_pow, div_pow]
  rw [pow_succ ((starRingEnd ℂ) z) (3 * r), pow_mul ((starRingEnd ℂ) z) 3 r]
  generalize eval (z ^ 3 / (starRingEnd ℂ) z ^ 3) (A r) = u
  generalize eval (z ^ 3 / (starRingEnd ℂ) z ^ 3) (B r) = w
  field_simp

lemma delta_small (κ : ℝ) (hκ : 1 ≤ κ) (ρ z0 z1 : ℂ) (hρ : 1 ≤ ‖ρ‖)
    (hz0 : ρ * z0 ≠ 0) (hz1 : ρ * z1 ≠ 0)
    (h0 : ‖ρ * z0‖ ^ 2 * ‖ρ * z0 - (starRingEnd ℂ) (ρ * z0)‖ ≤ κ)
    (h1 : ‖ρ * z1‖ ^ 2 * ‖ρ * z1 - (starRingEnd ℂ) (ρ * z1)‖ ≤ κ)
    (hM : κ ≤ ‖ρ * z0‖ ^ 3) (r : ℕ)
    (hr1 : (2304 * κ ^ 2) ^ (r + 1) * ‖ρ * z1‖ ≤ ‖ρ * z0‖ ^ (3 * r + 2))
    (hr2 : (2304 * κ ^ 2) ^ (r + 1) * ‖ρ * z0‖ ^ (3 * r + 1) ≤ ‖ρ * z1‖ ^ 2) :
    ‖z1 * (starRingEnd ℂ) z0 * At r ((ρ * z0) ^ 3) - (starRingEnd ℂ) z1 * z0 * Bt r ((ρ * z0) ^ 3)‖ < 1 := by
  set a := (ρ * z0) ^ 3 with ha
  set Δ := z1 * (starRingEnd ℂ) z0 * At r a - (starRingEnd ℂ) z1 * z0 * Bt r a with hΔ
  set x := ρ * z0 with hx
  set y := ρ * z1 with hy
  set M := ‖x‖ with hMd
  set N := ‖y‖ with hNd
  have M0 : 0 < M := norm_pos_iff.2 hz0
  have N0 : 0 < N := norm_pos_iff.2 hz1
  have id : ρ * (starRingEnd ℂ) ρ * Δ = y * ((starRingEnd ℂ) x * At r a - x * Bt r a)
      + (y - (starRingEnd ℂ) y) * (x * Bt r a) := by
    rw [hΔ, hx, hy, map_mul, map_mul]; ring
  have hcx : (starRingEnd ℂ) x ≠ 0 := by simpa using hz0
  -- first term
  have hF := F_norm r (x / (starRingEnd ℂ) x) (κ / M ^ 3) (by
    have : x / (starRingEnd ℂ) x - 1 = (x - (starRingEnd ℂ) x) / (starRingEnd ℂ) x := by
      rw [sub_div, div_self hcx]
    rw [this, norm_div, Complex.norm_conj, div_le_div_iff₀ M0 (by positivity)]
    calc _ = M * (M ^ 2 * ‖x - (starRingEnd ℂ) x‖) := by ring
      _ ≤ M * κ := by gcongr
      _ = _ := by ring) (by rw [div_le_one (by positivity)]; exact hM)
  have T1 : ‖y * ((starRingEnd ℂ) x * At r a - x * Bt r a)‖ < 1 / 2 := by
    rw [ha, lin_eq r x hz0, norm_mul y, norm_mul ((starRingEnd ℂ) x ^ (3 * r + 1)), norm_pow, Complex.norm_conj]
    have k1 : N * (M ^ (3 * r + 1) * (64 * 2304 ^ r * (κ / M ^ 3) ^ (2 * r + 1)))
        = (64 * κ * (2304 * κ ^ 2) ^ r * N) / M ^ (3 * r + 2) := by
      rw [div_pow, ← pow_mul, mul_pow, ← pow_mul]
      have : M ^ (3 * (2 * r + 1)) = M ^ (3 * r + 1) * M ^ (3 * r + 2) := by
        rw [← pow_add]; congr 1; ring
      rw [this, pow_succ κ (2 * r)]
      field_simp
    calc N * (M ^ (3 * r + 1) * ‖(F r).eval (x / (starRingEnd ℂ) x)‖)
        ≤ N * (M ^ (3 * r + 1) * (64 * 2304 ^ r * (κ / M ^ 3) ^ (2 * r + 1))) := by gcongr
      _ = (64 * κ * (2304 * κ ^ 2) ^ r * N) / M ^ (3 * r + 2) := k1
      _ < 1 / 2 := by
        rw [div_lt_iff₀ (by positivity)]
        have hP : 0 < (2304 * κ ^ 2) ^ r * N := by positivity
        have : (2304 * κ ^ 2) ^ (r + 1) * N = 2304 * κ ^ 2 * ((2304 * κ ^ 2) ^ r * N) := by rw [pow_succ]; ring
        rw [this] at hr1
        have k2 : 128 * κ * ((2304 * κ ^ 2) ^ r * N) < 2304 * κ ^ 2 * ((2304 * κ ^ 2) ^ r * N) := by
          apply mul_lt_mul_of_pos_right _ hP
          nlinarith
        linarith
  have T2 : ‖(y - (starRingEnd ℂ) y) * (x * Bt r a)‖ < 1 / 2 := by
    rw [norm_mul, norm_mul]
    have hB := Bt_norm r a
    have haM : ‖a‖ ^ r = M ^ (3 * r) := by rw [ha, norm_pow, ← pow_mul]
    rw [haM] at hB
    have hyb : ‖y - (starRingEnd ℂ) y‖ ≤ κ / N ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; linarith
    calc ‖y - (starRingEnd ℂ) y‖ * (M * ‖Bt r a‖) ≤ κ / N ^ 2 * (M * (8 * 72 ^ r * M ^ (3 * r))) := by gcongr
      _ = (8 * κ * 72 ^ r * M ^ (3 * r + 1)) / N ^ 2 := by rw [pow_succ]; ring
      _ < 1 / 2 := by
        rw [div_lt_iff₀ (by positivity)]
        have h72 : (72 : ℝ) ^ r ≤ (2304 * κ ^ 2) ^ r := by
          apply pow_le_pow_left₀ (by norm_num); nlinarith
        have hP : 0 < (2304 * κ ^ 2) ^ r * M ^ (3 * r + 1) := by positivity
        have e2 : (2304 * κ ^ 2) ^ (r + 1) * M ^ (3 * r + 1) = 2304 * κ ^ 2 * ((2304 * κ ^ 2) ^ r * M ^ (3 * r + 1)) := by rw [pow_succ]; ring
        rw [e2] at hr2
        have k2 : 16 * κ * ((2304 * κ ^ 2) ^ r * M ^ (3 * r + 1)) < 2304 * κ ^ 2 * ((2304 * κ ^ 2) ^ r * M ^ (3 * r + 1)) := by
          apply mul_lt_mul_of_pos_right _ hP
          nlinarith
        have k3 : 16 * κ * (72 ^ r * M ^ (3 * r + 1)) ≤ 16 * κ * ((2304 * κ ^ 2) ^ r * M ^ (3 * r + 1)) := by gcongr
        linarith
  have hlt : ‖ρ * (starRingEnd ℂ) ρ * Δ‖ < 1 := by
    rw [id]
    exact (norm_add_le _ _).trans_lt (by linarith)
  rw [norm_mul, norm_mul, Complex.norm_conj] at hlt
  have : 1 ≤ ‖ρ‖ * ‖ρ‖ := by nlinarith
  nlinarith [norm_nonneg Δ]

lemma gap (κ : ℝ) (hκ : 1 ≤ κ) (ρ z0 z1 : ℂ) (hρ : 1 ≤ ‖ρ‖) (hρS : ρ ^ 3 ∈ S)
    (hS0 : z0 ∈ S) (hS1 : z1 ∈ S)
    (h0 : ‖ρ * z0‖ ^ 2 * ‖ρ * z0 - (starRingEnd ℂ) (ρ * z0)‖ ≤ κ)
    (h1 : ‖ρ * z1‖ ^ 2 * ‖ρ * z1 - (starRingEnd ℂ) (ρ * z1)‖ ≤ κ)
    (hne : (ρ * z0) ^ 3 ≠ (starRingEnd ℂ) ((ρ * z0) ^ 3))
    (hM : (2304 * κ ^ 2) ^ 4 ≤ ‖ρ * z0‖) : ‖ρ * z1‖ < ‖ρ * z0‖ ^ 16 := by
  by_contra! hN
  set M := ‖ρ * z0‖ with hMd
  set N := ‖ρ * z1‖ with hNd
  set K := 2304 * κ ^ 2 with hK
  have hK1 : 2304 ≤ K := by rw [hK]; nlinarith
  have hKκ : κ ≤ K := by rw [hK]; nlinarith
  have hM1 : 1 < M := by
    have : (1 : ℝ) < K ^ 4 := one_lt_pow₀ (by linarith) (by norm_num)
    linarith
  have hN1 : 1 ≤ N := (one_le_pow₀ hM1.le).trans hN
  have hz0 : ρ * z0 ≠ 0 := norm_pos_iff.1 (by linarith)
  have hz1 : ρ * z1 ≠ 0 := norm_pos_iff.1 (by linarith)
  obtain ⟨e, he1, he2⟩ := exists_nat_pow_near hN1 hM1
  have he : 16 ≤ e := by
    by_contra! hlt
    have : M ^ (e + 1) ≤ M ^ 16 := pow_le_pow_right₀ hM1.le (by omega)
    linarith
  have hMκ : κ ≤ M ^ 3 := by
    have a1 : K ≤ K ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
    have a2 : M ≤ M ^ 3 := le_self_pow₀ hM1.le (by norm_num)
    linarith
  have main : ∀ r : ℕ, 4 * e ≤ 11 * r + 3 → 13 * r + 5 ≤ 8 * e →
      z1 * (starRingEnd ℂ) z0 * At r ((ρ * z0) ^ 3) - (starRingEnd ℂ) z1 * z0 * Bt r ((ρ * z0) ^ 3) = 0 := by
    intro r hra hrb
    by_contra hΔ
    have hKM : (K ^ (r + 1)) ^ 4 ≤ M ^ (r + 1) := by
      rw [← pow_mul, mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hM _
    have hsm := delta_small κ hκ ρ z0 z1 hρ hz0 hz1 h0 h1 hMκ r (by
      apply le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity)
      calc (K ^ (r + 1) * N) ^ 4 = (K ^ (r + 1)) ^ 4 * N ^ 4 := by ring
        _ ≤ M ^ (r + 1) * (M ^ (e + 1)) ^ 4 := by gcongr
        _ = M ^ (r + 1 + (e + 1) * 4) := by rw [← pow_mul, ← pow_add]
        _ ≤ M ^ ((3 * r + 2) * 4) := pow_le_pow_right₀ hM1.le (by omega)
        _ = _ := by rw [pow_mul]) (by
      apply le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity)
      calc (K ^ (r + 1) * M ^ (3 * r + 1)) ^ 4 = (K ^ (r + 1)) ^ 4 * (M ^ (3 * r + 1)) ^ 4 := by ring
        _ ≤ M ^ (r + 1) * (M ^ (3 * r + 1)) ^ 4 := by gcongr
        _ = M ^ (r + 1 + (3 * r + 1) * 4) := by rw [← pow_mul, ← pow_add]
        _ ≤ M ^ (e * 8) := pow_le_pow_right₀ hM1.le (by omega)
        _ = (M ^ e) ^ 8 := by rw [pow_mul]
        _ ≤ N ^ 8 := by gcongr
        _ = _ := by rw [← pow_mul])
    have hmem : z1 * (starRingEnd ℂ) z0 * At r ((ρ * z0) ^ 3) - (starRingEnd ℂ) z1 * z0 * Bt r ((ρ * z0) ^ 3) ∈ S := by
      have haS : (ρ * z0) ^ 3 ∈ S := by rw [mul_pow]; exact mul_mem hρS (pow_mem hS0 3)
      exact sub_mem (mul_mem (mul_mem hS1 (S_conj hS0)) (At_mem r haS))
        (mul_mem (mul_mem (S_conj hS1) hS0) (Bt_mem r haS))
    linarith [S_norm hmem hΔ]
  have e1 := main (e / 2) (by omega) (by omega)
  have e2 := main (e / 2 + 1) (by omega) (by omega)
  have hd := det_ne (e / 2) _ hne
  have hzz : z1 * (starRingEnd ℂ) z0 ≠ 0 := by
    apply mul_ne_zero (right_ne_zero_of_mul hz1)
    simpa using right_ne_zero_of_mul hz0
  apply hd
  have : z1 * (starRingEnd ℂ) z0 * (At (e/2) ((ρ * z0) ^ 3) * Bt (e/2 + 1) ((ρ * z0) ^ 3) - At (e/2 + 1) ((ρ * z0) ^ 3) * Bt (e/2) ((ρ * z0) ^ 3)) = 0 := by
    linear_combination Bt (e/2 + 1) ((ρ * z0) ^ 3) * e1 - Bt (e/2) ((ρ * z0) ^ 3) * e2
  exact (mul_eq_zero.1 this).resolve_left hzz

end OMA.Mord

namespace OMA.Mord

lemma im3 (x : ℂ) : (x ^ 3).im = x.im * (3 * x.re ^ 2 - x.im ^ 2) := by
  simp only [pow_succ, pow_zero, one_mul, Complex.mul_im, Complex.mul_re]; ring

lemma nsq (x : ℂ) : ‖x‖ ^ 2 = x.re ^ 2 + x.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

lemma conj_diff (x : ℂ) : ‖x - (starRingEnd ℂ) x‖ = 2 * |x.im| := by
  rw [Complex.sub_conj]
  simp

/-- the other two linear forms, as explicit real numbers -/
lemma small_dir (x : ℂ) (s : ℝ) (hs : s ^ 2 = 3)
    (h1 : |x.im| ≤ |(x.im + s * x.re) / 2|) (h2 : |x.im| ≤ |(s * x.re - x.im) / 2|) :
    ‖x‖ ^ 2 * ‖x - (starRingEnd ℂ) x‖ ≤ 2 * |(x ^ 3).im| := by
  rw [conj_diff, nsq, im3, abs_mul]
  set a := x.re
  set b := x.im
  have h1' := sq_le_sq.2 h1
  have h2' := sq_le_sq.2 h2
  -- key: a^2 + b^2 ≤ |3 a^2 - b^2|
  have key : a ^ 2 + b ^ 2 ≤ |3 * a ^ 2 - b ^ 2| := by
    have e : 3 * a ^ 2 = (s * a) ^ 2 := by rw [mul_pow, hs]
    have hab : b ^ 2 ≤ a ^ 2 := by
      -- |b| ≤ (s|a| - |b|)/2 so 3|b| ≤ s|a|
      rcases le_total 0 (s * a * b) with h | h
      · nlinarith [sq_nonneg (s * a - 3 * b), sq_nonneg (s * a + b), sq_nonneg (s * a - b)]
      · nlinarith [sq_nonneg (s * a + 3 * b), sq_nonneg (s * a - b), sq_nonneg (s * a + b)]
    rw [abs_of_nonneg (by nlinarith [sq_nonneg a])]
    linarith
  nlinarith [abs_nonneg b]

noncomputable def om : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩

lemma om_norm : ‖om‖ = 1 := by
  have h : ‖om‖ ^ 2 = 1 := by
    rw [nsq]; simp only [om]
    have := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
    nlinarith
  nlinarith [norm_nonneg om]

lemma om_cube : om ^ 3 = -1 := by
  have := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  apply Complex.ext
  · simp only [om, pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.one_re]
    nlinarith
  · simp only [om, pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, Complex.neg_im, Complex.one_im]
    linear_combination (-(Real.sqrt 3) / 8) * this

lemma om_im (x : ℂ) : (om * x).im = (x.im + Real.sqrt 3 * x.re) / 2 := by
  simp only [om, Complex.mul_im]; ring
lemma om_re (x : ℂ) : (om * x).re = (x.re - Real.sqrt 3 * x.im) / 2 := by
  simp only [om, Complex.mul_re]; ring

lemma three_dir (x : ℂ) : ∃ i : Fin 3, ‖om ^ (i : ℕ) * x‖ ^ 2 * ‖om ^ (i : ℕ) * x - (starRingEnd ℂ) (om ^ (i : ℕ) * x)‖
    ≤ 2 * |(x ^ 3).im| := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  set s := Real.sqrt 3 with hsd
  set l1 := x.im with hl1
  set l2 := (x.im + s * x.re) / 2 with hl2
  set l3 := (s * x.re - x.im) / 2 with hl3
  have c1 : |(x ^ 3).im| = |((om * x) ^ 3).im| := by rw [mul_pow, om_cube]; simp
  have c2 : |(x ^ 3).im| = |((om ^ 2 * x) ^ 3).im| := by
    rw [mul_pow, ← pow_mul, mul_comm 2 3, pow_mul, om_cube]; simp
  have i2 : (om * x).im = l2 := om_im x
  have j2 : (om * x).re = (x.re - s * x.im) / 2 := om_re x
  have e3 : om ^ 2 * x = om * (om * x) := by ring
  have i3 : (om ^ 2 * x).im = l3 := by
    rw [e3, om_im, i2, j2, hl3, hl2]
    linear_combination (-(x.im) / 4) * hs
  have j3 : (om ^ 2 * x).re = (-(x.re) - s * x.im) / 2 := by
    rw [e3, om_re, i2, j2, hl2]
    linear_combination (-(x.re) / 4) * hs
  have a2 : ((om * x).im + s * (om * x).re) / 2 = l3 := by
    rw [i2, j2, hl3, hl2]; linear_combination (-(x.im) / 4) * hs
  have b2 : (s * (om * x).re - (om * x).im) / 2 = -l1 := by
    rw [i2, j2, hl1, hl2]; linear_combination (-(x.im) / 4) * hs
  have a3 : ((om ^ 2 * x).im + s * (om ^ 2 * x).re) / 2 = -l1 := by
    rw [i3, j3, hl3, hl1]; linear_combination (-(x.im) / 4) * hs
  have b3 : (s * (om ^ 2 * x).re - (om ^ 2 * x).im) / 2 = -l2 := by
    rw [i3, j3, hl3, hl2]; linear_combination (-(x.im) / 4) * hs
  rcases le_total |l1| |l2| with h12 | h12
  · rcases le_total |l1| |l3| with h13 | h13
    · refine ⟨0, ?_⟩
      simpa using small_dir x s hs h12 h13
    · refine ⟨2, ?_⟩
      rw [c2, show ((2 : Fin 3) : ℕ) = 2 from rfl]
      apply small_dir _ s hs
      · rw [a3, i3, abs_neg]; exact h13
      · rw [b3, i3, abs_neg]; exact h13.trans h12
  · rcases le_total |l2| |l3| with h23 | h23
    · refine ⟨1, ?_⟩
      rw [c1]
      simp only [Fin.val_one, pow_one]
      apply small_dir _ s hs
      · rw [a2, i2]; exact h23
      · rw [b2, i2, abs_neg]; exact h12
    · refine ⟨2, ?_⟩
      rw [c2, show ((2 : Fin 3) : ℕ) = 2 from rfl]
      apply small_dir _ s hs
      · rw [a3, i3, abs_neg]; exact h23.trans h12
      · rw [b3, i3, abs_neg]; exact h23

/-! Gaussian integer arithmetic -/

lemma cube_split : ∀ n : ℕ, ∀ α : GaussianInt, α ≠ 0 → (Zsqrtd.norm α).natAbs ≤ n →
    ∃ δ z : GaussianInt, α = δ * z ^ 3 ∧ ∀ π : GaussianInt, Prime π → ¬ π ^ 3 ∣ δ := by
  intro n
  induction n with
  | zero =>
    intro α h0 hn
    exfalso
    have := GaussianInt.norm_pos.2 h0
    omega
  | succ n ih =>
    intro α h0 hn
    by_cases h : ∃ π : GaussianInt, Prime π ∧ π ^ 3 ∣ α
    · obtain ⟨π, hπ, β, hβ⟩ := h
      have hβ0 : β ≠ 0 := by rintro rfl; simp at hβ; exact h0 hβ
      have hnorm : Zsqrtd.norm α = Zsqrtd.norm π ^ 3 * Zsqrtd.norm β := by
        rw [hβ, Zsqrtd.norm_mul]
        simp [pow_succ, Zsqrtd.norm_mul]
      have p1 : 0 < Zsqrtd.norm π := GaussianInt.norm_pos.2 hπ.ne_zero
      have p2 : 0 < Zsqrtd.norm β := GaussianInt.norm_pos.2 hβ0
      have p3 : Zsqrtd.norm π ≠ 1 := by
        intro h1
        apply hπ.not_unit
        rw [← Zsqrtd.norm_eq_one_iff]
        omega
      have p4 : 2 ≤ Zsqrtd.norm π := by omega
      have p5 : Zsqrtd.norm β < Zsqrtd.norm α := by
        rw [hnorm]
        have : 2 ^ 3 ≤ Zsqrtd.norm π ^ 3 := pow_le_pow_left₀ (by norm_num) p4 3
        nlinarith
      obtain ⟨δ, z, hz, hc⟩ := ih β hβ0 (by omega)
      exact ⟨δ, π * z, by rw [hβ, hz]; ring, hc⟩
    · exact ⟨α, 1, by simp, fun π hπ hd => h ⟨π, hπ, hd⟩⟩

end OMA.Mord

namespace OMA.Mord

open UniqueFactorizationMonoid

/-- the Gaussian integer x + i -/
def al (x : ℕ) : GaussianInt := ⟨(x : ℤ), 1⟩

lemma al_ne (x : ℕ) : al x ≠ 0 := by
  intro h
  have : (al x).im = 0 := by rw [h]; rfl
  simp [al] at this

lemma al_cast (x : ℕ) : ((al x : GaussianInt) : ℂ) = (x : ℂ) + Complex.I := by
  apply Complex.ext <;> simp [al]

lemma real_of_delta (x y : ℕ) (δ z w : GaussianInt) (hx : al x = δ * z ^ 3) (hy : al y = δ * w ^ 3)
    (h : (w : ℂ) * (starRingEnd ℂ) z - (starRingEnd ℂ) w * z = 0) : x = y := by
  have hxC : ((al x : GaussianInt) : ℂ) = (δ : ℂ) * (z : ℂ) ^ 3 := by rw [hx]; simp
  have hyC : ((al y : GaussianInt) : ℂ) = (δ : ℂ) * (w : ℂ) ^ 3 := by rw [hy]; simp
  have h3 : ((w : ℂ) * (starRingEnd ℂ) z) ^ 3 = ((starRingEnd ℂ) w * z) ^ 3 := by rw [sub_eq_zero.1 h]
  have e : ((al y : GaussianInt) : ℂ) * (starRingEnd ℂ) (al x : GaussianInt)
      = (starRingEnd ℂ) (al y : GaussianInt) * ((al x : GaussianInt) : ℂ) := by
    rw [hxC, hyC, map_mul, map_mul, map_pow, map_pow]
    linear_combination ((δ : ℂ) * (starRingEnd ℂ) δ) * h3
  rw [al_cast, al_cast] at e
  have := congrArg Complex.im e
  simp at this
  have h2 : (x : ℝ) = y := by linarith
  exact_mod_cast h2

lemma gap2 (ρ z w : ℂ) (hρ : 1 ≤ ‖ρ‖) (hz : z ∈ S) (hw : w ∈ S)
    (h0 : ‖ρ * z‖ ^ 2 * ‖ρ * z - (starRingEnd ℂ) (ρ * z)‖ ≤ 2)
    (h1 : ‖ρ * w‖ ^ 2 * ‖ρ * w - (starRingEnd ℂ) (ρ * w)‖ ≤ 2)
    (hne : w * (starRingEnd ℂ) z - (starRingEnd ℂ) w * z ≠ 0)
    (hM : 16 ≤ ‖ρ * z‖) (hN : ‖ρ * z‖ ≤ ‖ρ * w‖) : ‖ρ * z‖ ^ 3 ≤ ‖ρ * w‖ ^ 2 := by
  set a := ρ * z with ha
  set b := ρ * w with hb
  set M := ‖a‖
  set N := ‖b‖
  have hmem : w * (starRingEnd ℂ) z - (starRingEnd ℂ) w * z ∈ S :=
    sub_mem (mul_mem hw (S_conj hz)) (mul_mem (S_conj hw) hz)
  have hbig := S_norm hmem hne
  have id : ρ * (starRingEnd ℂ) ρ * (w * (starRingEnd ℂ) z - (starRingEnd ℂ) w * z)
      = (b - (starRingEnd ℂ) b) * (starRingEnd ℂ) a - (starRingEnd ℂ) b * (a - (starRingEnd ℂ) a) := by
    rw [ha, hb, map_mul, map_mul]; ring
  have hn := congrArg norm id
  rw [norm_mul, norm_mul, Complex.norm_conj] at hn
  have M0 : 0 < M := by linarith
  have N0 : 0 < N := by linarith
  have t1 : ‖b - (starRingEnd ℂ) b‖ ≤ 2 / N ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
  have t2 : ‖a - (starRingEnd ℂ) a‖ ≤ 2 / M ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
  have up : ‖(b - (starRingEnd ℂ) b) * (starRingEnd ℂ) a - (starRingEnd ℂ) b * (a - (starRingEnd ℂ) a)‖
      ≤ 2 / N ^ 2 * M + N * (2 / M ^ 2) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
    gcongr
  have lo : 1 ≤ 2 / N ^ 2 * M + N * (2 / M ^ 2) := by
    rw [← hn] at up
    have : 1 ≤ ‖ρ‖ * ‖ρ‖ := by nlinarith
    nlinarith
  have s1 : 2 / N ^ 2 * M ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have s2 : 1 / 2 ≤ N * (2 / M ^ 2) := by linarith
  have s3 : M ^ 2 ≤ 4 * N := by
    rw [mul_div_assoc', le_div_iff₀ (by positivity)] at s2
    linarith
  have s4 : M ^ 2 * M ^ 2 ≤ (4 * N) * (4 * N) := mul_le_mul s3 s3 (by positivity) (by positivity)
  have : 16 * M ^ 3 ≤ M ^ 2 * M ^ 2 := by
    have : M ^ 2 * M ^ 2 = M * M ^ 3 := by ring
    rw [this]; gcongr
  nlinarith

/-- big solutions in one direction -/
lemma big_class (δ : GaussianInt) (ρ : ℂ) (hρ : 1 ≤ ‖ρ‖) (hρS : ρ ^ 3 ∈ S) (hρn : ‖ρ‖ ^ 3 = ‖(δ : ℂ)‖) (z : ℕ → GaussianInt) (G : Finset ℕ)
    (hG : ∀ x ∈ G, al x = δ * z x ^ 3 ∧ ‖ρ * (z x : ℂ)‖ ^ 2 * ‖ρ * (z x : ℂ) - (starRingEnd ℂ) (ρ * (z x : ℂ))‖ ≤ 2 ∧
      (ρ * (z x : ℂ)) ^ 3 ≠ (starRingEnd ℂ) ((ρ * (z x : ℂ)) ^ 3) ∧ ((2304 : ℝ) * 2 ^ 2) ^ 4 ≤ ‖ρ * (z x : ℂ)‖) : G.card ≤ 7 := by
  by_contra! hcard
  set φ := G.orderEmbOfCardLe (show 8 ≤ G.card by omega) with hφ
  have hmem : ∀ i, φ i ∈ G := fun i => G.orderEmbOfCardLe_mem _ i
  set M : ℕ → ℝ := fun x => ‖ρ * (z x : ℂ)‖ with hM
  have cube : ∀ x ∈ G, M x ^ 3 = ‖(x : ℂ) + Complex.I‖ := by
    intro x hx
    rw [hM]; simp only
    rw [norm_mul, mul_pow, hρn, ← norm_pow, ← norm_mul, ← al_cast, (hG x hx).1]
    simp
  have mono : ∀ x ∈ G, ∀ y ∈ G, x < y → M x ≤ M y := by
    intro x hx y hy hxy
    apply le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (norm_nonneg _)
    rw [cube x hx, cube y hy]
    have hxy' : (x : ℝ) ≤ y := by exact_mod_cast hxy.le
    apply le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (norm_nonneg _)
    rw [nsq, nsq]
    simp
    gcongr
  have b16 : ∀ x ∈ G, 16 ≤ M x := fun x hx => le_trans (by norm_num) (hG x hx).2.2.2
  have step : ∀ x ∈ G, ∀ y ∈ G, x < y → M x ^ 3 ≤ M y ^ 2 := by
    intro x hx y hy hxy
    apply gap2 ρ (z x) (z y) hρ ⟨_, rfl⟩ ⟨_, rfl⟩ (hG x hx).2.1 (hG y hy).2.1 _ (b16 x hx) (mono x hx y hy hxy)
    intro h
    exact hxy.ne (real_of_delta x y δ _ _ (hG x hx).1 (hG y hy).1 h)
  have chain : ∀ k : ℕ, ∀ hk : k < 8, M (φ 0) ^ (3 ^ k) ≤ M (φ ⟨k, hk⟩) ^ (2 ^ k) := by
    intro k
    induction k with
    | zero => intro hk; simp
    | succ k ih =>
      intro hk
      have i1 := ih (by omega)
      have lt : φ ⟨k, by omega⟩ < φ ⟨k + 1, hk⟩ := φ.strictMono (by simp [Fin.lt_def])
      have s := step _ (hmem _) _ (hmem _) lt
      calc M (φ 0) ^ (3 ^ (k + 1)) = (M (φ 0) ^ (3 ^ k)) ^ 3 := by rw [← pow_mul, pow_succ]
        _ ≤ (M (φ ⟨k, by omega⟩) ^ (2 ^ k)) ^ 3 := by
          apply pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) i1
        _ = (M (φ ⟨k, by omega⟩) ^ 3) ^ (2 ^ k) := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ (M (φ ⟨k + 1, hk⟩) ^ 2) ^ (2 ^ k) := by
          apply pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) s
        _ = _ := by rw [← pow_mul, pow_succ, mul_comm]
  have c7 := chain 7 (by norm_num)
  have m0 := hmem 0
  have m7 := hmem ⟨7, by norm_num⟩
  have g := gap 2 (by norm_num) ρ (z (φ 0)) (z (φ ⟨7, by norm_num⟩)) hρ hρS ⟨_, rfl⟩ ⟨_, rfl⟩ (hG _ m0).2.1 (hG _ m7).2.1
    (hG _ m0).2.2.1 (hG _ m0).2.2.2
  have g' : M (φ ⟨7, by norm_num⟩) < M (φ 0) ^ 16 := g
  have h16 := b16 _ m0
  have : M (φ ⟨7, by norm_num⟩) ^ (2 ^ 7) ≤ (M (φ 0) ^ 16) ^ (2 ^ 7) := pow_le_pow_left₀ (norm_nonneg _) g'.le _
  rw [← pow_mul] at this
  have hlt : M (φ 0) ^ (16 * 2 ^ 7) < M (φ 0) ^ (3 ^ 7) := pow_lt_pow_right₀ (by linarith) (by norm_num)
  linarith

/-- an absolute bound for each cube class -/
def CC : ℕ := 3 * (7 + ((2304 * 2 ^ 2) ^ 4) ^ 3 + 1)

lemma class_bound (δ : GaussianInt) (F : Finset ℕ) (hF : ∀ x ∈ F, ∃ z : GaussianInt, al x = δ * z ^ 3) : F.card ≤ CC := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · simp
  have hδ : δ ≠ 0 := by
    obtain ⟨z, hz⟩ := hF x0 hx0
    rintro rfl
    rw [zero_mul] at hz
    exact al_ne _ hz
  have hz' : ∀ x, ∃ z : GaussianInt, x ∈ F → al x = δ * z ^ 3 := by
    intro x
    by_cases hx : x ∈ F
    · obtain ⟨z, h⟩ := hF x hx
      exact ⟨z, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose z hz using hz'
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (δ : ℂ) (n := 3) (by norm_num)
  have hδ0 : (δ : ℂ) ≠ 0 := by simpa using hδ
  have hδS : (δ : ℂ) ∈ S := ⟨δ, rfl⟩
  have hρ1 : 1 ≤ ‖ρ‖ := by
    have : 1 ≤ ‖ρ‖ ^ 3 := by rw [← norm_pow, hρ]; exact S_norm hδS hδ0
    by_contra! h
    have := pow_lt_one₀ (norm_nonneg ρ) h (n := 3) (by norm_num)
    linarith
  have hx3 : ∀ x ∈ F, (ρ * (z x : ℂ)) ^ 3 = (x : ℂ) + Complex.I := by
    intro x hx
    rw [mul_pow, hρ, ← al_cast, hz x hx]; simp
  choose col hcol using fun x => three_dir (ρ * (z x : ℂ))
  have hfib : ∀ i ∈ (univ : Finset (Fin 3)), (F.filter (fun x => col x = i)).card ≤ 7 + ((2304 * 2 ^ 2) ^ 4) ^ 3 + 1 := by
    intro i _
    set ρ' := om ^ (i : ℕ) * ρ with hρ'
    have hn' : ‖ρ'‖ = ‖ρ‖ := by rw [hρ', norm_mul, norm_pow, om_norm, one_pow, one_mul]
    set H := F.filter (fun x => col x = i) with hH
    set KK : ℝ := (2304 * 2 ^ 2) ^ 4 with hKK
    have hsplit : H.card = (H.filter (fun x => KK ≤ ‖ρ' * (z x : ℂ)‖)).card + (H.filter (fun x => ¬ KK ≤ ‖ρ' * (z x : ℂ)‖)).card :=
      (Finset.card_filter_add_card_filter_not _).symm
    have big : (H.filter (fun x => KK ≤ ‖ρ' * (z x : ℂ)‖)).card ≤ 7 := by
      apply big_class δ ρ' (by rw [hn']; exact hρ1)
        (by rw [hρ', mul_pow, ← pow_mul, mul_comm (i : ℕ) 3, pow_mul, om_cube, hρ]
            exact mul_mem (pow_mem (neg_mem (one_mem S)) _) hδS)
        (by rw [hn', ← norm_pow, hρ]) z
      intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
      obtain ⟨hxF, hxc⟩ := Finset.mem_filter.1 hx1
      have hc := hcol x
      rw [hxc, ← mul_assoc, hx3 x hxF] at hc
      have hone : 2 * |((x : ℂ) + Complex.I).im| = 2 := by simp
      rw [hone] at hc
      refine ⟨hz x hxF, hc, ?_, hx2⟩
      intro h
      have h2 := (Complex.conj_eq_iff_im.1 h.symm)
      rw [hρ', mul_assoc, mul_pow, hx3 x hxF, ← pow_mul, mul_comm (i : ℕ) 3, pow_mul, om_cube] at h2
      rcases neg_one_pow_eq_or ℂ (i : ℕ) with h3 | h3
      · rw [h3] at h2; simp at h2
      · rw [h3] at h2; simp at h2
    have small : (H.filter (fun x => ¬ KK ≤ ‖ρ' * (z x : ℂ)‖)).card ≤ ((2304 * 2 ^ 2) ^ 4) ^ 3 + 1 := by
      have hsub : H.filter (fun x => ¬ KK ≤ ‖ρ' * (z x : ℂ)‖) ⊆ range (((2304 * 2 ^ 2) ^ 4) ^ 3 + 1) := by
        intro x hx
        obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
        obtain ⟨hxF, _⟩ := Finset.mem_filter.1 hx1
        rw [Finset.mem_range]
        have hlt := not_le.1 hx2
        have e : ‖ρ' * (z x : ℂ)‖ ^ 3 = ‖(x : ℂ) + Complex.I‖ := by
          rw [norm_mul, hn', ← norm_mul, ← norm_pow, hx3 x hxF]
        have hre : (x : ℝ) ≤ ‖(x : ℂ) + Complex.I‖ := by
          have := Complex.abs_re_le_norm ((x : ℂ) + Complex.I)
          have h2 := le_abs_self ((x : ℂ) + Complex.I).re
          have h3 : ((x : ℂ) + Complex.I).re = x := by simp
          linarith
        have hp : ‖ρ' * (z x : ℂ)‖ ^ 3 ≤ KK ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hlt.le 3
        have hx' : (x : ℝ) ≤ ((((2304 * 2 ^ 2) ^ 4) ^ 3 : ℕ) : ℝ) := by
          rw [← e] at hre
          refine (hre.trans hp).trans (le_of_eq ?_)
          rw [hKK]; norm_num
        have : x ≤ ((2304 * 2 ^ 2) ^ 4) ^ 3 := Nat.cast_le.1 hx'
        omega
      exact (Finset.card_le_card hsub).trans (by rw [card_range])
    omega
  have := Finset.card_le_mul_card_image_of_maps_to (f := col) (t := univ) (s := F) (fun x _ => Finset.mem_univ _) _ hfib
  rw [Finset.card_univ, Fintype.card_fin] at this
  unfold CC
  rw [mul_comm]; exact this

lemma unit_cube (ε : GaussianIntˣ) : ∃ η : GaussianInt, (ε : GaussianInt) = η ^ 3 := by
  have h1 : (Zsqrtd.norm (ε : GaussianInt)).natAbs = 1 := Zsqrtd.norm_eq_one_iff.2 ε.isUnit
  have hn : 0 ≤ Zsqrtd.norm (ε : GaussianInt) := GaussianInt.norm_nonneg _
  have h2 : Zsqrtd.norm (ε : GaussianInt) = 1 := by omega
  set e : GaussianInt := (ε : GaussianInt) with he
  rw [Zsqrtd.norm_def] at h2
  have h3 : e.re * e.re + e.im * e.im = 1 := by linarith
  refine ⟨e ^ 3, ?_⟩
  have hre : e.re * e.im = 0 := by
    by_contra hne
    have a : e.re ≠ 0 := left_ne_zero_of_mul hne
    have b : e.im ≠ 0 := right_ne_zero_of_mul hne
    have a' : 1 ≤ e.re * e.re := by have := mul_self_pos.2 a; omega
    have b' : 1 ≤ e.im * e.im := by have := mul_self_pos.2 b; omega
    omega
  have e4 : e ^ 4 = 1 := by
    have s : e ^ 2 = ⟨e.re * e.re - e.im * e.im, 0⟩ := by
      rw [pow_two]
      apply Zsqrtd.ext
      · simp; ring
      · simp; linarith
    have : e ^ 4 = (e ^ 2) * (e ^ 2) := by ring
    rw [this, s]
    apply Zsqrtd.ext
    · simp
      have : (e.re * e.re - e.im * e.im) * (e.re * e.re - e.im * e.im) = (e.re * e.re + e.im * e.im) ^ 2 - 4 * (e.re * e.im) ^ 2 := by ring
      rw [this, h3, hre]; norm_num
    · simp
  calc e = e * (e ^ 4) ^ 2 := by rw [e4]; ring
    _ = _ := by ring

lemma two_primes (r : ℕ) (hr : r.Prime) : ∃ a b : GaussianInt, ∀ π : GaussianInt, Prime π → π ∣ (r : GaussianInt) → Associated π a ∨ Associated π b := by
  by_cases h : ∃ π0 : GaussianInt, Prime π0 ∧ π0 ∣ (r : GaussianInt)
  · obtain ⟨π0, hp0, β, hβ⟩ := h
    refine ⟨π0, β, fun π hπ hd => ?_⟩
    rw [hβ] at hd
    rcases hπ.dvd_or_dvd hd with h1 | h1
    · exact Or.inl (hπ.associated_of_dvd hp0 h1)
    · right
      have hnr : Zsqrtd.norm ((r : GaussianInt)) = (r : ℤ) ^ 2 := by
        have : ((r : GaussianInt)) = (((r : ℤ)) : GaussianInt) := by simp
        rw [this, Zsqrtd.norm_intCast]; ring
      have hN : (Zsqrtd.norm π0).natAbs * (Zsqrtd.norm β).natAbs = r ^ 2 := by
        rw [← Int.natAbs_mul, ← Zsqrtd.norm_mul, ← hβ, hnr, Int.natAbs_pow, Int.natAbs_natCast]
      have n0 : (Zsqrtd.norm π0).natAbs ≠ 1 := fun h => hp0.not_unit (Zsqrtd.norm_eq_one_iff.1 h)
      have nπ : (Zsqrtd.norm π).natAbs ≠ 1 := fun h => hπ.not_unit (Zsqrtd.norm_eq_one_iff.1 h)
      obtain ⟨κ, hκ⟩ := h1
      have hβN : (Zsqrtd.norm β).natAbs = (Zsqrtd.norm π).natAbs * (Zsqrtd.norm κ).natAbs := by
        rw [hκ, Zsqrtd.norm_mul, Int.natAbs_mul]
      have hd1 : (Zsqrtd.norm π0).natAbs ∣ r ^ 2 := Dvd.intro _ hN
      have hd2 : (Zsqrtd.norm β).natAbs ∣ r ^ 2 := Dvd.intro_left _ hN
      obtain ⟨i, hi, hi'⟩ := (Nat.dvd_prime_pow hr).1 hd1
      have hβr : (Zsqrtd.norm β).natAbs ∣ r := by
        interval_cases i
        · simp at hi'; exact absurd hi' n0
        · rw [hi', pow_one, pow_two] at hN
          exact (Nat.eq_of_mul_eq_mul_left hr.pos hN).dvd
        · rw [hi'] at hN
          have : (Zsqrtd.norm β).natAbs = 1 := Nat.eq_of_mul_eq_mul_left (pow_pos hr.pos 2) (by rw [hN, mul_one])
          rw [this]; exact one_dvd _
      have hκu : IsUnit κ := by
        rw [← Zsqrtd.norm_eq_one_iff]
        have a1 : (Zsqrtd.norm π).natAbs ∣ r := (Dvd.intro _ hβN.symm).trans hβr
        have a2 := (Nat.dvd_prime hr).1 a1
        have a3 : (Zsqrtd.norm π).natAbs = r := a2.resolve_left nπ
        rw [hβN, a3] at hβr
        obtain ⟨t, ht⟩ := hβr
        have : (Zsqrtd.norm κ).natAbs * t = 1 := by
          apply Nat.eq_of_mul_eq_mul_left hr.pos
          rw [mul_one]
          calc r * ((Zsqrtd.norm κ).natAbs * t) = r * (Zsqrtd.norm κ).natAbs * t := by ring
            _ = r := ht.symm
        exact Nat.eq_one_of_mul_eq_one_right this
      rw [hκ]
      exact (associated_mul_unit_right π κ hκu)
  · exact ⟨0, 0, fun π hπ hd => absurd ⟨π, hπ, hd⟩ h⟩

lemma prime_dvd_nat (π : GaussianInt) (hπ : Prime π) :
    ∀ M : ℕ, M ≠ 0 → π ∣ (M : GaussianInt) → ∃ r : ℕ, r.Prime ∧ r ∣ M ∧ π ∣ (r : GaussianInt) := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    intro h0 hM
    by_cases h1 : M = 1
    · exfalso
      rw [h1, Nat.cast_one] at hM
      exact hπ.not_unit (isUnit_of_dvd_one hM)
    · have hpr := Nat.minFac_prime h1
      obtain ⟨k, hk⟩ := Nat.minFac_dvd M
      have hk0 : k ≠ 0 := by rintro rfl; rw [mul_zero] at hk; exact h0 hk
      have hlt : k < M := by
        have := hpr.two_le
        have hkpos := Nat.pos_of_ne_zero hk0
        calc k < 2 * k := by omega
          _ ≤ M.minFac * k := Nat.mul_le_mul_right k this
          _ = M := hk.symm
      rw [hk, Nat.cast_mul] at hM
      rcases hπ.dvd_or_dvd hM with h | h
      · exact ⟨_, hpr, Nat.minFac_dvd M, h⟩
      · obtain ⟨r, a, b, c⟩ := ih k hlt hk0 h
        exact ⟨r, a, b.trans ⟨M.minFac, by rw [mul_comm]; exact hk⟩, c⟩

lemma count_main (s : ℕ) (T V : Finset ℕ) (hT : T.card ≤ s) (hV : ∀ x ∈ V, (x ^ 2 + 1).primeFactors ⊆ T) :
    V.card ≤ CC * 3 ^ (2 * s) := by
  classical
  letI : StrongNormalizationMonoid GaussianInt := UniqueFactorizationMonoid.strongNormalizationMonoid
  have h2 : ∀ r : ℕ, ∃ a b : GaussianInt, r.Prime → ∀ π : GaussianInt, Prime π → π ∣ (r : GaussianInt) → Associated π a ∨ Associated π b := by
    intro r
    by_cases hr : r.Prime
    · obtain ⟨a, b, h⟩ := two_primes r hr
      exact ⟨a, b, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hr⟩
  choose a b hab using h2
  set P : Finset GaussianInt := T.image (fun r => normalize (a r)) ∪ T.image (fun r => normalize (b r)) with hP
  have hPc : P.card ≤ 2 * s := by
    refine (Finset.card_union_le _ _).trans ?_
    have h1 := Finset.card_image_le (s := T) (f := fun r => normalize (a r))
    have h2 := Finset.card_image_le (s := T) (f := fun r => normalize (b r))
    omega
  choose δ z hδz hcf using fun x => cube_split _ (al x) (al_ne x) le_rfl
  have hδ0 : ∀ x, δ x ≠ 0 := by
    intro x h
    have := hδz x
    rw [h, zero_mul] at this
    exact al_ne x this
  have hnP : ∀ x ∈ V, ∀ π ∈ normalizedFactors (δ x), π ∈ P := by
    intro x hx π hπm
    have hp := prime_of_normalized_factor π hπm
    have hd : π ∣ δ x := dvd_of_mem_normalizedFactors hπm
    have hn := normalize_normalized_factor π hπm
    have hda : π ∣ al x := by rw [hδz x]; exact hd.mul_right _
    have hdn : π ∣ ((x ^ 2 + 1 : ℕ) : GaussianInt) := by
      have : ((x ^ 2 + 1 : ℕ) : GaussianInt) = al x * ⟨(x : ℤ), -1⟩ := by
        push_cast
        apply Zsqrtd.ext
        · simp [al, pow_two]
        · simp [al, pow_two]
      rw [this]; exact hda.mul_right _
    obtain ⟨r, hr, hrd, hπr⟩ := prime_dvd_nat π hp _ (by positivity) hdn
    have hrT : r ∈ T := hV x hx (Nat.mem_primeFactors.2 ⟨hr, hrd, by positivity⟩)
    rw [hP, Finset.mem_union, Finset.mem_image, Finset.mem_image]
    rcases hab r hr π hp hπr with h | h
    · left; exact ⟨r, hrT, by rw [← hn]; exact normalize_eq_normalize h.symm.dvd h.dvd⟩
    · right; exact ⟨r, hrT, by rw [← hn]; exact normalize_eq_normalize h.symm.dvd h.dvd⟩
  have hlt : ∀ x π, Multiset.count π (normalizedFactors (δ x)) < 3 := by
    intro x π
    by_contra! hge
    have hm : π ∈ normalizedFactors (δ x) := Multiset.count_pos.1 (by omega)
    have hp := prime_of_normalized_factor π hm
    apply hcf x π hp
    have hrep := Multiset.le_count_iff_replicate_le.1 hge
    rw [← Multiset.prod_replicate]
    exact (Multiset.prod_dvd_prod_of_le hrep).trans (prod_normalizedFactors (hδ0 x)).dvd
  let col : ℕ → (P → Fin 3) := fun x π => ⟨Multiset.count (π : GaussianInt) (normalizedFactors (δ x)), hlt x π⟩
  have hfib : ∀ c ∈ (univ : Finset (P → Fin 3)), (V.filter (fun x => col x = c)).card ≤ CC := by
    intro c _
    rcases (V.filter (fun x => col x = c)).eq_empty_or_nonempty with he | ⟨x0, hx0⟩
    · rw [he]; simp
    · apply class_bound (δ x0)
      intro x hx
      obtain ⟨hxV, hxc⟩ := Finset.mem_filter.1 hx
      obtain ⟨hx0V, hx0c⟩ := Finset.mem_filter.1 hx0
      have hmul : normalizedFactors (δ x0) = normalizedFactors (δ x) := by
        ext π
        by_cases hπ : π ∈ P
        · have := congrFun (hx0c.trans hxc.symm) ⟨π, hπ⟩
          simpa [col] using this
        · rw [Multiset.count_eq_zero_of_notMem (fun h => hπ (hnP x0 hx0V π h)),
            Multiset.count_eq_zero_of_notMem (fun h => hπ (hnP x hxV π h))]
      have hass : Associated (δ x0) (δ x) :=
        (prod_normalizedFactors (hδ0 x0)).symm.trans (by rw [hmul]; exact prod_normalizedFactors (hδ0 x))
      obtain ⟨ε, hε⟩ := hass
      obtain ⟨η, hη⟩ := unit_cube ε
      exact ⟨η * z x, by rw [hδz x, ← hε, hη]; ring⟩
  have := Finset.card_le_mul_card_image_of_maps_to (f := col) (t := univ) (s := V) (fun x _ => Finset.mem_univ _) _ hfib
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at this
  refine this.trans ?_
  gcongr
  norm_num

end OMA.Mord

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H1_R2.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H1_R2.H1
  intro s
  refine ⟨OMA.Mord.CC * 3 ^ (2 * s), fun T V hT hV => ?_⟩
  apply OMA.Mord.count_main s T V hT
  intro x hx
  have h := (hV x hx).2
  have hc : (cyclotomic 4 ℤ) = X ^ 2 + 1 := by
    have := cyclotomic_prime_pow_eq_geom_sum (R := ℤ) (p := 2) (n := 1) (by norm_num)
    norm_num [Finset.sum_range_succ] at this
    rw [this]; ring
  have he : (eval (x : ℤ) (cyclotomic 4 ℤ)).natAbs = x ^ 2 + 1 := by
    rw [hc]
    simp only [eval_add, eval_pow, eval_X, eval_one]
    have : ((x : ℤ) ^ 2 + 1) = ((x ^ 2 + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.natAbs_natCast]
  rw [he] at h
  exact h
