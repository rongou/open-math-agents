import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H1_R2
import Mathlib

open Polynomial Finset

namespace OMA.Smooth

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

end OMA.Smooth

namespace OMA.Smooth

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


end OMA.Smooth

namespace OMA.Smooth

open NumberField UniqueFactorizationMonoid

lemma inf_fiber {α : Type*} {C : Type*} (Q : Set α) (hQ : Q.Infinite) (g : α → C) (h : (g '' Q).Finite) :
    ∃ Q' ⊆ Q, Q'.Infinite ∧ ∀ x ∈ Q', ∀ y ∈ Q', g x = g y := by
  by_contra hcon
  apply hQ
  apply Set.Finite.of_finite_fibers g h
  intro c _
  by_contra hinf
  apply hcon
  refine ⟨Q ∩ g ⁻¹' {c}, Set.inter_subset_left, hinf, ?_⟩
  rintro x ⟨_, hx⟩ y ⟨_, hy⟩
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hx hy
  rw [hx, hy]

lemma units_cubes {K : Type*} [Field K] [NumberField K] :
    Finite ((𝓞 K)ˣ ⧸ (powMonoidHom 3 : (𝓞 K)ˣ →* (𝓞 K)ˣ).range) := by
  haveI : Group.FG (𝓞 K)ˣ := Group.fg_iff_monoid_fg.2 inferInstance
  haveI : Group.FG ((𝓞 K)ˣ ⧸ (powMonoidHom 3 : (𝓞 K)ˣ →* (𝓞 K)ˣ).range) := QuotientGroup.fg _
  apply CommGroup.finite_of_fg_torsion
  intro x
  induction x using QuotientGroup.induction_on with
  | H z =>
    rw [isOfFinOrder_iff_pow_eq_one]
    refine ⟨3, by norm_num, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact ⟨z, rfl⟩

lemma ideal_prod {K : Type*} [Field K] [NumberField K] (T : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) (hI : I ≠ 0)
    (hT : ∀ p ∈ normalizedFactors I, p ∈ T) :
    I = ∏ p ∈ T, p ^ (normalizedFactors I).count p := by
  classical
  conv_lhs => rw [← prod_normalizedFactors_eq_self hI]
  rw [Finset.prod_multiset_count]
  apply Finset.prod_subset
  · intro p hp
    exact hT p (Multiset.mem_toFinset.1 hp)
  · intro p _ hp
    rw [Multiset.mem_toFinset] at hp
    rw [Multiset.count_eq_zero_of_notMem hp, pow_zero]

lemma cube_class {K : Type*} [Field K] [NumberField K] (Q : Set ℕ) (hQ : Q.Infinite) (u : ℕ → 𝓞 K)
    (hu : ∀ q ∈ Q, u q ≠ 0) (N : 𝓞 K) (hN : N ≠ 0)
    (hp : ∀ q ∈ Q, ∀ p : Ideal (𝓞 K), p.IsPrime → u q ∈ p → N ∈ p) :
    ∃ Q' ⊆ Q, Q'.Infinite ∧ ∀ q1 ∈ Q', ∀ q2 ∈ Q', ∃ x y : 𝓞 K, x ≠ 0 ∧ y ≠ 0 ∧ u q1 * x ^ 3 = u q2 * y ^ 3 := by
  classical
  set T : Finset (Ideal (𝓞 K)) := (normalizedFactors (Ideal.span {N})).toFinset with hT
  have hNs : Ideal.span {N} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hN
  have hTne : ∀ p ∈ T, p ≠ 0 := by
    intro p hpT
    exact (prime_of_normalized_factor p (Multiset.mem_toFinset.1 hpT)).ne_zero
  let I : ℕ → Ideal (𝓞 K) := fun q => Ideal.span {u q}
  have hI : ∀ q ∈ Q, I q ≠ 0 := by
    intro q hq
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hu q hq
  have hIT : ∀ q ∈ Q, ∀ p ∈ normalizedFactors (I q), p ∈ T := by
    intro q hq p hpm
    have hpr := prime_of_normalized_factor p hpm
    have hdv := dvd_of_mem_normalizedFactors hpm
    have hmem : u q ∈ p := Ideal.dvd_span_singleton.1 hdv
    have hNm := hp q hq p (Ideal.isPrime_of_prime hpr) hmem
    rw [hT, Multiset.mem_toFinset, mem_normalizedFactors_iff hNs]
    exact ⟨hpr, Ideal.dvd_span_singleton.2 hNm⟩
  let J : ℕ → Ideal (𝓞 K) := fun q => ∏ p ∈ T, p ^ ((normalizedFactors (I q)).count p / 3)
  have hJ : ∀ q, J q ≠ 0 := by
    intro q
    exact Finset.prod_ne_zero_iff.2 fun p hpT => pow_ne_zero _ (hTne p hpT)
  let A : (T → Fin 3) → Ideal (𝓞 K) := fun c => ∏ p : T, (p : Ideal (𝓞 K)) ^ (c p : ℕ)
  let col : ℕ → (T → Fin 3) := fun q p => ⟨(normalizedFactors (I q)).count (p : Ideal (𝓞 K)) % 3, Nat.mod_lt _ (by norm_num)⟩
  have hdec : ∀ q ∈ Q, I q = A (col q) * J q ^ 3 := by
    intro q hq
    conv_lhs => rw [ideal_prod T (I q) (hI q hq) (hIT q hq)]
    have : A (col q) = ∏ p ∈ T, p ^ ((normalizedFactors (I q)).count p % 3) := by
      rw [← Finset.prod_coe_sort]
    rw [this, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  let cl : ℕ → ClassGroup (𝓞 K) := fun q => ClassGroup.mk0 ⟨J q, mem_nonZeroDivisors_iff_ne_zero.2 (hJ q)⟩
  obtain ⟨Q1, hQ1, hQ1i, hQ1c⟩ := inf_fiber Q hQ (fun q => (col q, cl q)) (Set.toFinite _)
  have hunit : ∀ q1 ∈ Q1, ∀ q2 ∈ Q1, ∃ (ε : (𝓞 K)ˣ) (x y : 𝓞 K), x ≠ 0 ∧ y ≠ 0 ∧ u q1 * x ^ 3 = ε * (u q2 * y ^ 3) := by
    intro q1 h1 q2 h2
    have hc := hQ1c q1 h1 q2 h2
    simp only [Prod.mk.injEq] at hc
    obtain ⟨hc1, hc2⟩ := hc
    obtain ⟨x, y, hx, hy, hxy⟩ := ClassGroup.mk0_eq_mk0_iff.1 hc2
    simp only at hxy
    refine ?_
    have e : Ideal.span {u q1 * x ^ 3} = Ideal.span {u q2 * y ^ 3} := by
      rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
        ← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow]
      have d1 := hdec q1 (hQ1 h1)
      have d2 := hdec q2 (hQ1 h2)
      change I q1 * _ = I q2 * _
      rw [d1, d2, hc1]
      calc A (col q2) * J q1 ^ 3 * Ideal.span {x} ^ 3 = A (col q2) * (Ideal.span {x} * J q1) ^ 3 := by ring
        _ = A (col q2) * (Ideal.span {y} * J q2) ^ 3 := by rw [hxy]
        _ = _ := by ring
    rw [Ideal.span_singleton_eq_span_singleton] at e
    obtain ⟨ε, hε⟩ := e.symm
    exact ⟨ε, x, y, hx, hy, by rw [← hε]; ring⟩
  obtain ⟨q0, hq0⟩ := hQ1i.nonempty
  have hunit0 : ∀ q : ℕ, ∃ ε : (𝓞 K)ˣ, q ∈ Q1 → ∃ x y : 𝓞 K, x ≠ 0 ∧ y ≠ 0 ∧ u q * x ^ 3 = ε * (u q0 * y ^ 3) := by
    intro q
    by_cases hq : q ∈ Q1
    · obtain ⟨ε, h⟩ := hunit q hq q0 hq0
      exact ⟨ε, fun _ => h⟩
    · exact ⟨1, fun h => absurd h hq⟩
  choose ε hε using hunit0
  haveI := units_cubes (K := K)
  obtain ⟨Q2, hQ2, hQ2i, hQ2c⟩ := inf_fiber Q1 hQ1i
    (fun q => (QuotientGroup.mk (ε q) : (𝓞 K)ˣ ⧸ (powMonoidHom 3 : (𝓞 K)ˣ →* (𝓞 K)ˣ).range)) (Set.toFinite _)
  refine ⟨Q2, hQ2.trans hQ1, hQ2i, fun q1 h1 q2 h2 => ?_⟩
  have hc := hQ2c q1 h1 q2 h2
  rw [QuotientGroup.eq] at hc
  obtain ⟨η, hη⟩ := hc
  have hη' : ε q2 = ε q1 * η ^ 3 := by
    have : η ^ 3 = (ε q1)⁻¹ * ε q2 := hη
    rw [this]; group
  obtain ⟨x1, y1, hx1, hy1, e1⟩ := hε q1 (hQ2 h1)
  obtain ⟨x2, y2, hx2, hy2, e2⟩ := hε q2 (hQ2 h2)
  refine ⟨x1 * (η : 𝓞 K) * y2, x2 * y1, mul_ne_zero (mul_ne_zero hx1 η.ne_zero) hy2, mul_ne_zero hx2 hy1, ?_⟩
  rw [hη'] at e2
  push_cast at e2
  linear_combination ((η : 𝓞 K) * y2) ^ 3 * e1 - y1 ^ 3 * e2

lemma exists_big {K : Type*} [Field K] [NumberField K] (x : K) (hx : IsIntegral ℤ x) (h0 : x ≠ 0) :
    ∃ σ : K →+* ℂ, 1 ≤ ‖σ x‖ := by
  by_contra! hcon
  let xx : 𝓞 K := ⟨x, hx⟩
  have hxx : xx ≠ 0 := by
    intro h; apply h0
    have h' : ((xx : 𝓞 K) : K) = 0 := by rw [h]; simp
    exact h'
  have hn : Algebra.norm ℤ xx ≠ 0 := Algebra.norm_ne_zero_iff.2 hxx
  have h1 := Algebra.norm_eq_prod_embeddings ℚ ℂ x
  have h2 := Algebra.coe_norm_int xx
  have h3 : ((Algebra.norm ℤ xx : ℤ) : ℂ) = ∏ σ : K →ₐ[ℚ] ℂ, σ x := by
    rw [← h1]
    have : (Algebra.norm ℚ x) = ((Algebra.norm ℤ xx : ℤ) : ℚ) := by rw [h2]; rfl
    rw [this]; simp
  have h4 : ‖((Algebra.norm ℤ xx : ℤ) : ℂ)‖ < 1 := by
    rw [h3, norm_prod]
    obtain ⟨τ⟩ : Nonempty (K →ₐ[ℚ] ℂ) := ⟨IsAlgClosed.lift⟩
    calc ∏ σ : K →ₐ[ℚ] ℂ, ‖σ x‖ < ∏ σ : K →ₐ[ℚ] ℂ, (1 : ℝ) := by
          apply Finset.prod_lt_prod_of_nonempty
          · intro σ _
            exact norm_pos_iff.2 ((map_ne_zero σ).2 h0)
          · intro σ _; exact hcon σ.toRingHom
          · exact ⟨τ, Finset.mem_univ _⟩
      _ = 1 := by simp
  rw [Complex.norm_intCast] at h4
  have h5 : |Algebra.norm ℤ xx| < 1 := by exact_mod_cast h4
  exact hn (Int.abs_lt_one_iff.1 h5)

end OMA.Smooth

namespace OMA.Smooth

/-- homogenised forms -/
noncomputable def Ah {R : Type*} [CommRing R] (r : ℕ) (a c : R) : R :=
  ∑ j ∈ range (r + 1), (W j (r - j) : R) * (a ^ j * c ^ (r - j))
noncomputable def Bh {R : Type*} [CommRing R] (r : ℕ) (a c : R) : R :=
  ∑ j ∈ range (r + 1), (W (r - j) j : R) * (a ^ j * c ^ (r - j))

lemma map_Ah {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (r : ℕ) (a c : R) :
    f (Ah r a c) = Ah r (f a) (f c) := by
  unfold Ah; simp
lemma map_Bh {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (r : ℕ) (a c : R) :
    f (Bh r a c) = Bh r (f a) (f c) := by
  unfold Bh; simp

lemma hom_aux (a c : ℂ) (hc : c ≠ 0) (j r : ℕ) (hj : j ≤ r) : a ^ j * c ^ (r - j) = c ^ r * (a / c) ^ j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [show j + m - j = m by omega, div_pow, pow_add]
  field_simp

lemma Ah_eq (r : ℕ) (a c : ℂ) (h : c ≠ 0) : Ah r a c = c ^ r * (A r).eval (a / c) := by
  unfold Ah A
  rw [eval_finsetSum, mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [hom_aux _ _ h j r (by have := mem_range.1 hj; omega)]
  simp only [eval_mul, eval_C, eval_pow, eval_X]; ring

lemma Bh_eq (r : ℕ) (a c : ℂ) (h : c ≠ 0) : Bh r a c = c ^ r * (B r).eval (a / c) := by
  unfold Bh B
  rw [eval_finsetSum, mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [hom_aux _ _ h j r (by have := mem_range.1 hj; omega)]
  simp only [eval_mul, eval_C, eval_pow, eval_X]; ring

lemma det_ne (r : ℕ) (a c : ℂ) (h0 : c ≠ 0) (h : a ≠ c) :
    Ah r a c * Bh (r + 1) a c - Ah (r + 1) a c * Bh r a c ≠ 0 := by
  rw [Ah_eq r a c h0, Ah_eq (r+1) a c h0, Bh_eq r a c h0, Bh_eq (r+1) a c h0]
  have hw : a / c ≠ 1 := by
    intro h1; exact h ((div_eq_one_iff_eq h0).1 h1)
  have hD := Dt_ne r _ hw
  unfold Dt at hD
  rw [eval_sub, eval_mul, eval_mul] at hD
  have e : c ^ r * eval (a / c) (A r) * (c ^ (r + 1) * eval (a / c) (B (r + 1))) -
      c ^ (r + 1) * eval (a / c) (A (r + 1)) * (c ^ r * eval (a / c) (B r)) =
      (c ^ r * c ^ (r + 1)) * (eval (a / c) (A r) * eval (a / c) (B (r + 1)) -
        eval (a / c) (A (r + 1)) * eval (a / c) (B r)) := by ring
  rw [e]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h0)) hD

lemma Bh_norm (r : ℕ) (a c : ℂ) (m : ℝ) (ha : ‖a‖ ≤ m) (hc : ‖c‖ ≤ m) : ‖Bh r a c‖ ≤ 8 * 72 ^ r * m ^ r := by
  have hm : 0 ≤ m := (norm_nonneg a).trans ha
  unfold Bh
  have hb : ∀ j ∈ range (r + 1), ‖(W (r - j) j : ℂ) * (a ^ j * c ^ (r - j))‖ ≤ 8 * 36 ^ r * m ^ r := by
    intro j hj
    have hj' := mem_range.1 hj
    have h1 := W_le (r - j) j
    rw [show (r - j) + j = r by omega] at h1
    have h2 : (W (r - j) j : ℝ) ≤ 8 * 36 ^ r := by exact_mod_cast h1
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
    have e : m ^ r = m ^ j * m ^ (r - j) := by rw [← pow_add]; congr 1; omega
    rw [e]
    gcongr
  refine (norm_sum_le_of_le _ hb).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  have h : ((r + 1 : ℕ) : ℝ) ≤ 2 ^ r := by exact_mod_cast two_bound r
  calc ((r + 1 : ℕ) : ℝ) * (8 * 36 ^ r * m ^ r) ≤ 2 ^ r * (8 * 36 ^ r * m ^ r) := by gcongr
    _ = _ := by rw [show (72 : ℝ) = 2 * 36 by norm_num, mul_pow]; ring

lemma lin_eq (r : ℕ) (a c t : ℂ) (hc : c ≠ 0) (ht : t ^ 3 = a / c) :
    Ah r a c - t * Bh r a c = c ^ r * (F r).eval t := by
  rw [Ah_eq r a c hc, Bh_eq r a c hc]
  unfold F
  simp only [eval_sub, eval_mul, eval_comp, eval_pow, eval_X, ht]
  ring

/-- a cube root close to one -/
lemma cube_root_near (w : ℂ) : ∃ t : ℂ, t ^ 3 = w ∧ ‖t - 1‖ ≤ 2 * ‖w - 1‖ := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq w (n := 3) (by norm_num)
  -- a primitive cube root of unity
  set o : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩ with ho
  have h3 := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have ho2 : o ^ 2 + o + 1 = 0 := by
    apply Complex.ext
    · simp only [ho, pow_two, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re]
      nlinarith
    · simp only [ho, pow_two, Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im]
      ring
  have ho3 : o ^ 3 = 1 := by linear_combination (o - 1) * ho2
  have hon : ‖o‖ = 1 := by
    have : ‖o‖ ^ 3 = 1 := by rw [← norm_pow, ho3, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 this
  have key : ∀ t : ℂ, t ^ 3 = w → ‖t - 1‖ ≤ ‖o * t - 1‖ → ‖t - 1‖ ≤ ‖o ^ 2 * t - 1‖ → ‖t - 1‖ ≤ 2 * ‖w - 1‖ := by
    intro t ht h1 h2
    have hfac : w - 1 = (t - 1) * ((o * t - 1) * (o ^ 2 * t - 1)) := by
      rw [← ht]; linear_combination (t ^ 3 * (-1) - t + t ^ 2 * 1 + 0) * 0 - (t - 1) * (t ^ 2 * (o - 1) - t) * ho2
    have hd : ∀ z z' : ℂ, ‖z - z'‖ ^ 2 = 3 → ‖z‖ ≤ ‖z'‖ → 3 / 4 ≤ ‖z'‖ ^ 2 := by
      intro z z' hz hle
      have := norm_sub_le z z'
      nlinarith [norm_nonneg z, norm_nonneg z', norm_nonneg (z - z')]
    -- t - 1 and o^2 (o t - 1) = t - o^2
    have hn1 : ‖o ^ 2 * (o * t - 1)‖ = ‖o * t - 1‖ := by rw [norm_mul, norm_pow, hon]; ring
    have hn2 : ‖o * (o ^ 2 * t - 1)‖ = ‖o ^ 2 * t - 1‖ := by rw [norm_mul, hon]; ring
    have hdist : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      intro z; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have d1 : ‖(t - 1) - o ^ 2 * (o * t - 1)‖ ^ 2 = 3 := by
      have : (t - 1) - o ^ 2 * (o * t - 1) = -o - 2 := by linear_combination (-t) * ho3 + ho2
      rw [this, hdist]
      simp only [ho, Complex.sub_re, Complex.neg_re, Complex.sub_im, Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat]
      nlinarith
    have d2 : ‖(t - 1) - o * (o ^ 2 * t - 1)‖ ^ 2 = 3 := by
      have : (t - 1) - o * (o ^ 2 * t - 1) = o - 1 := by linear_combination (-t) * ho3
      rw [this, hdist]
      simp only [ho, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
      nlinarith
    have e1 := hd _ _ d1 (by rw [hn1]; exact h1)
    have e2 := hd _ _ d2 (by rw [hn2]; exact h2)
    rw [hn1] at e1
    rw [hn2] at e2
    rw [hfac, norm_mul, norm_mul]
    have f1 : 3 / 4 ≤ ‖o * t - 1‖ * ‖o ^ 2 * t - 1‖ := by
      have p := mul_le_mul e1 e2 (by norm_num) (by positivity)
      have : (3 / 4 : ℝ) ^ 2 ≤ (‖o * t - 1‖ * ‖o ^ 2 * t - 1‖) ^ 2 := by rw [mul_pow]; linarith
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) this
    nlinarith [norm_nonneg (t - 1)]
  have hos : (o * s) ^ 3 = w := by rw [mul_pow, ho3, hs, one_mul]
  have hos2 : (o ^ 2 * s) ^ 3 = w := by rw [mul_pow, ← pow_mul, mul_comm 2 3, pow_mul, ho3, hs]; ring
  have a1 : o ^ 2 * (o * s) = s := by linear_combination s * ho3
  have a2 : o * (o ^ 2 * s) = s := by linear_combination s * ho3
  have a3 : o ^ 2 * (o ^ 2 * s) = o * s := by linear_combination (o * s) * ho3
  have a4 : o * (o * s) = o ^ 2 * s := by ring
  rcases le_total ‖s - 1‖ ‖o * s - 1‖ with h12 | h12
  · rcases le_total ‖s - 1‖ ‖o ^ 2 * s - 1‖ with h13 | h13
    · exact ⟨s, hs, key s hs h12 h13⟩
    · refine ⟨o ^ 2 * s, hos2, key _ hos2 ?_ ?_⟩
      · rw [a2]; exact h13
      · rw [a3]; exact h13.trans h12
  · rcases le_total ‖o * s - 1‖ ‖o ^ 2 * s - 1‖ with h23 | h23
    · refine ⟨o * s, hos, key _ hos ?_ ?_⟩
      · rw [a4]; exact h23
      · rw [a1]; exact h12
    · refine ⟨o ^ 2 * s, hos2, key _ hos2 ?_ ?_⟩
      · rw [a2]; exact h23.trans h12
      · rw [a3]; exact h23

lemma root_size (q : ℝ) (hq : 2 ≤ q) (a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    (q + b ≠ 0) ∧ ‖(q : ℂ) + a‖ ≤ 2 * q ∧ q / 2 ≤ ‖(q : ℂ) + a‖ ∧ ‖((q : ℂ) + a) / (q + b) - 1‖ ≤ 4 / q := by
  have hqn : ‖(q : ℂ)‖ = q := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have up : ∀ c : ℂ, ‖c‖ = 1 → ‖(q : ℂ) + c‖ ≤ 2 * q := by
    intro c hc
    have := norm_add_le (q : ℂ) c
    rw [hqn, hc] at this; linarith
  have lo : ∀ c : ℂ, ‖c‖ = 1 → q / 2 ≤ ‖(q : ℂ) + c‖ := by
    intro c hc
    have := norm_sub_le_norm_add (q : ℂ) c
    rw [hqn, hc] at this; linarith
  have hne : (q : ℂ) + b ≠ 0 := by
    apply norm_pos_iff.1
    have := lo b hb
    linarith
  refine ⟨hne, up a ha, lo a ha, ?_⟩
  have e : ((q : ℂ) + a) / (q + b) - 1 = (a - b) / (q + b) := by
    field_simp; ring
  rw [e, norm_div]
  have h1 : ‖a - b‖ ≤ 2 := by
    have := norm_sub_le a b; rw [ha, hb] at this; linarith
  have h2 := lo b hb
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [norm_nonneg (a - b)]

lemma half_bound (g K X Y : ℝ) (r : ℕ) (hg : 0 ≤ g) (hK : 2 ^ 19 ≤ K) (hX : 0 < X) (hY : 0 < Y) (q1 : ℝ) (hq1 : 0 < q1)
    (hg3 : g ^ 3 ≤ 4 * q1) (h : K ^ (3 * r + 6) * q1 * X ^ 3 ≤ Y ^ 3) :
    g * (2 ^ 13 * K ^ r * (X / Y)) < 1 / 2 := by
  have hK0 : 0 < K := by linarith [show (0:ℝ) < 2 ^ 19 by norm_num]
  apply lt_of_pow_lt_pow_left₀ 3 (by norm_num)
  have e : (g * (2 ^ 13 * K ^ r * (X / Y))) ^ 3 = g ^ 3 * (2 ^ 39 * K ^ (3 * r) * (X ^ 3 / Y ^ 3)) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    rw [show 3 * r = r * 3 by ring, pow_mul K r 3]
    ring
  rw [e]
  have hk6 : (2 : ℝ) ^ 45 ≤ K ^ 6 := by
    calc (2 : ℝ) ^ 45 ≤ (2 ^ 19) ^ 6 := by norm_num
      _ ≤ K ^ 6 := by gcongr
  have hP : 0 < K ^ (3 * r) * q1 * X ^ 3 := by positivity
  calc g ^ 3 * (2 ^ 39 * K ^ (3 * r) * (X ^ 3 / Y ^ 3)) ≤ (4 * q1) * (2 ^ 39 * K ^ (3 * r) * (X ^ 3 / Y ^ 3)) := by gcongr
    _ = (2 ^ 41 * (K ^ (3 * r) * q1 * X ^ 3)) / Y ^ 3 := by ring
    _ < (1 / 2) ^ 3 := by
      rw [div_lt_iff₀ (by positivity)]
      rw [pow_add] at h
      have : K ^ 6 * (K ^ (3 * r) * q1 * X ^ 3) ≤ Y ^ 3 := by linarith
      have : 2 ^ 45 * (K ^ (3 * r) * q1 * X ^ 3) ≤ K ^ 6 * (K ^ (3 * r) * q1 * X ^ 3) := by gcongr
      nlinarith

lemma delta_small (q0 q1 K : ℝ) (hq0 : 8 ≤ q0) (hq1 : 8 ≤ q1) (hK : 2 ^ 19 ≤ K) (a b g g' t0 t1 : ℂ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (ht0 : t0 ^ 3 = ((q0 : ℂ) + a) / (q0 + b)) (ht0' : ‖t0 - 1‖ ≤ 2 * ‖((q0 : ℂ) + a) / (q0 + b) - 1‖)
    (ht1 : ‖t1 - 1‖ ≤ 2 * ‖((q1 : ℂ) + a) / (q1 + b) - 1‖)
    (hgg : g * t0 = g' * t1) (hg3 : g' ^ 3 * ((q0 : ℂ) + b) = (q1 : ℂ) + b) (r : ℕ)
    (hr1 : K ^ (3 * r + 6) * q1 * (q0 ^ 2) ^ 3 ≤ (q0 ^ (r + 1)) ^ 3)
    (hr2 : K ^ (3 * r + 6) * q1 * (q0 ^ (r + 2)) ^ 3 ≤ q1 ^ 3) :
    ‖((q0 : ℂ) + a) * (q0 + b) * (g * Ah r ((q0 : ℂ) + a) (q0 + b) - g' * Bh r ((q0 : ℂ) + a) (q0 + b))‖ < 1 := by
  obtain ⟨hne, u0, l0, w0⟩ := root_size q0 (by linarith) a b ha hb
  obtain ⟨-, u0', l0', -⟩ := root_size q0 (by linarith) b a hb ha
  obtain ⟨hne1, -, -, w1⟩ := root_size q1 (by linarith) a b ha hb
  obtain ⟨-, u1', -, -⟩ := root_size q1 (by linarith) b a hb ha
  have q0p : 0 < q0 := by linarith
  have q1p : 0 < q1 := by linarith
  set x : ℂ := (q0 : ℂ) + a with hx
  set y : ℂ := (q0 : ℂ) + b with hy
  have T0 : ‖t0 - 1‖ ≤ 8 / q0 := by
    have : 8 / q0 = 2 * (4 / q0) := by ring
    rw [this]; linarith
  have T1 : ‖t1 - 1‖ ≤ 8 / q1 := by
    have : 8 / q1 = 2 * (4 / q1) := by ring
    rw [this]; linarith
  have T0' : ‖t0‖ ≤ 2 := by
    have h1 : 8 / q0 ≤ 1 := by rw [div_le_one q0p]; exact hq0
    have : ‖t0‖ ≤ ‖t0 - 1‖ + ‖(1:ℂ)‖ := by simpa using norm_add_le (t0 - 1) 1
    rw [norm_one] at this; linarith
  have T1' : ‖t1‖ ≤ 2 := by
    have h1 : 8 / q1 ≤ 1 := by rw [div_le_one q1p]; exact hq1
    have : ‖t1‖ ≤ ‖t1 - 1‖ + ‖(1:ℂ)‖ := by simpa using norm_add_le (t1 - 1) 1
    rw [norm_one] at this; linarith
  have t0ne : t0 ≠ 0 := by
    rintro rfl
    rw [eq_comm, div_eq_iff hne] at ht0
    simp at ht0
    rw [ht0, norm_zero] at l0
    linarith
  have T0low : 1 / 2 ≤ ‖t0‖ := by
    by_contra! hlt
    have c : ‖t0‖ ^ 3 < (1 / 2) ^ 3 := pow_lt_pow_left₀ hlt (norm_nonneg _) (by norm_num)
    rw [← norm_pow, ht0, norm_div, div_lt_iff₀ (by linarith)] at c
    linarith
  have hgn : ‖g'‖ ^ 3 ≤ 4 * q1 := by
    have : ‖g'‖ ^ 3 * ‖y‖ ≤ 2 * q1 := by rw [← norm_pow, ← norm_mul, hg3]; exact u1'
    have h2 : ‖g'‖ ^ 3 * (q0 / 2) ≤ ‖g'‖ ^ 3 * ‖y‖ := by gcongr
    nlinarith [pow_nonneg (norm_nonneg g') 3]
  -- main identity
  have id : t0 * (g * Ah r x y - g' * Bh r x y) = g' * (t1 * (Ah r x y - t0 * Bh r x y) + t0 * (t1 - 1) * Bh r x y) := by
    linear_combination (Ah r x y) * hgg
  have hF := F_norm r t0 (8 / q0) T0 (by rw [div_le_one q0p]; exact hq0)
  have L1 : ‖Ah r x y - t0 * Bh r x y‖ ≤ 512 * K ^ r / q0 ^ (r + 1) := by
    rw [lin_eq r x y t0 hne ht0, norm_mul, norm_pow]
    calc ‖y‖ ^ r * ‖eval t0 (F r)‖ ≤ (2 * q0) ^ r * (64 * 2304 ^ r * (8 / q0) ^ (2 * r + 1)) := by gcongr
      _ = 512 * 294912 ^ r / q0 ^ (r + 1) := by
        rw [div_pow, mul_pow, pow_succ (8:ℝ) (2 * r), pow_mul, show (294912 : ℝ) = 2 * 2304 * 8 ^ 2 by norm_num, mul_pow, mul_pow]
        rw [show 2 * r + 1 = r + (r + 1) by ring, pow_add q0 r (r+1)]
        field_simp
        ring
      _ ≤ 512 * K ^ r / q0 ^ (r + 1) := by
        gcongr
        linarith [show (294912 : ℝ) ≤ 2 ^ 19 by norm_num]
  have L2 : ‖Bh r x y‖ ≤ 8 * K ^ r * q0 ^ r := by
    calc ‖Bh r x y‖ ≤ 8 * 72 ^ r * (2 * q0) ^ r := Bh_norm r x y _ u0 u0'
      _ = 8 * 144 ^ r * q0 ^ r := by rw [mul_pow, show (144:ℝ) = 72 * 2 by norm_num, mul_pow]; ring
      _ ≤ _ := by
        gcongr
        linarith [show (144 : ℝ) ≤ 2 ^ 19 by norm_num]
  have hKr : 0 < K ^ r := pow_pos (by linarith [show (0:ℝ) < 2 ^ 19 by norm_num]) _
  have L3 : ‖g * Ah r x y - g' * Bh r x y‖ ≤ 2 * (‖g'‖ * (2 * (512 * K ^ r / q0 ^ (r + 1)) + 2 * (8 / q1) * (8 * K ^ r * q0 ^ r))) := by
    have e1 : ‖t0‖ * ‖g * Ah r x y - g' * Bh r x y‖ ≤ ‖g'‖ * (2 * (512 * K ^ r / q0 ^ (r + 1)) + 2 * (8 / q1) * (8 * K ^ r * q0 ^ r)) := by
      rw [← norm_mul, id, norm_mul]
      gcongr
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul]
      gcongr
    nlinarith [norm_nonneg (g * Ah r x y - g' * Bh r x y)]
  rw [norm_mul, norm_mul]
  have S1 := half_bound ‖g'‖ K (q0 ^ 2) (q0 ^ (r + 1)) r (norm_nonneg _) hK (by positivity) (by positivity) q1 q1p hgn hr1
  have S2 := half_bound ‖g'‖ K (q0 ^ (r + 2)) q1 r (norm_nonneg _) hK (by positivity) q1p q1 q1p hgn hr2
  calc ‖x‖ * ‖y‖ * ‖g * Ah r x y - g' * Bh r x y‖
      ≤ (2 * q0) * (2 * q0) * (2 * (‖g'‖ * (2 * (512 * K ^ r / q0 ^ (r + 1)) + 2 * (8 / q1) * (8 * K ^ r * q0 ^ r)))) := by gcongr
    _ = ‖g'‖ * (2 ^ 13 * K ^ r * (q0 ^ 2 / q0 ^ (r + 1))) + (‖g'‖ * (2 ^ 10 * K ^ r * (q0 ^ (r + 2) / q1))) := by
        rw [pow_add q0 r 2]; ring
    _ ≤ ‖g'‖ * (2 ^ 13 * K ^ r * (q0 ^ 2 / q0 ^ (r + 1))) + (‖g'‖ * (2 ^ 13 * K ^ r * (q0 ^ (r + 2) / q1))) := by
        gcongr <;> norm_num
    _ < 1 := by linarith

end OMA.Smooth
namespace OMA.Smooth

open NumberField

lemma prime_in_ideal {R : Type*} [CommRing R] (p : Ideal R) (hp : p.IsPrime) :
    ∀ M : ℕ, M ≠ 0 → (M : R) ∈ p → ∃ r : ℕ, r.Prime ∧ r ∣ M ∧ (r : R) ∈ p := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    intro h0 hM
    by_cases h1 : M = 1
    · exfalso
      rw [h1, Nat.cast_one] at hM
      exact hp.ne_top ((Ideal.eq_top_iff_one p).2 hM)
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
      rcases hp.mem_or_mem hM with h | h
      · exact ⟨_, hpr, Nat.minFac_dvd M, h⟩
      · obtain ⟨r, a, b, c⟩ := ih k hlt hk0 h
        exact ⟨r, a, b.trans ⟨M.minFac, by rw [mul_comm]; exact hk⟩, c⟩


lemma natInt {K : Type*} [Field K] (n : ℕ) : IsIntegral ℤ (n : K) := by
  have := isIntegral_algebraMap (R := ℤ) (A := K) (x := (n : ℤ))
  simpa using this

end OMA.Smooth

namespace OMA.Smooth

open NumberField

lemma far {K : Type*} [Field K] [NumberField K] (z z' : 𝓞 K) (hzzK : (z : K) ≠ (z' : K))
    (hna : ∀ σ : K →+* ℂ, ‖σ z‖ = 1) (hnb : ∀ σ : K →+* ℂ, ‖σ z'‖ = 1)
    (u u' : ℕ → K) (hu : ∀ q, u q = (q : K) + (z : K)) (hu' : ∀ q, u' q = (q : K) + (z' : K)) 
    (q0 q1 : ℕ) (hq0b : 2 ^ 228 < q0) (hq1b : q0 ^ 30 ≤ q1)
    (une : u q0 ≠ 0) (une' : u' q0 ≠ 0)
    (t : ℕ → (K →+* ℂ) → ℂ) (ht : ∀ q σ, t q σ ^ 3 = ((q : ℂ) + σ z) / ((q : ℂ) + σ z'))
    (ht' : ∀ q σ, ‖t q σ - 1‖ ≤ 2 * ‖((q : ℂ) + σ z) / ((q : ℂ) + σ z') - 1‖)
    (G G' : K) (hGne : G ≠ 0) (GE : G ^ 3 * u q0 = u q1) (GE' : G' ^ 3 * u' q0 = u' q1)
    (hggs : ∀ σ : K →+* ℂ, σ G * t q0 σ = σ G' * t q1 σ) : False := by
  classical
  have su : ∀ q (σ : K →+* ℂ), σ (u q) = (q : ℂ) + σ z := fun q σ => by simp [hu]
  have su' : ∀ q (σ : K →+* ℂ), σ (u' q) = (q : ℂ) + σ z' := fun q σ => by simp [hu']
  set KK : ℝ := 2 ^ 19 with hKK
  have Q0 : KK ^ 12 ≤ (q0 : ℝ) := by
    have h1 : ((2 ^ 228 : ℕ) : ℝ) ≤ q0 := Nat.cast_le.2 hq0b.le
    have h2 : KK ^ 12 = ((2 ^ 228 : ℕ) : ℝ) := by rw [hKK]; norm_num
    rw [h2]; exact h1
  have hKK1 : 1 ≤ KK := by rw [hKK]; norm_num
  have Q0' : (8 : ℝ) ≤ q0 := by
    have : (8 : ℝ) ≤ KK ^ 12 := by rw [hKK]; norm_num
    linarith
  have Q0pos : (1 : ℝ) < q0 := by linarith
  have Q1 : (q0 : ℝ) ^ 30 ≤ q1 := by exact_mod_cast hq1b
  have Q1' : (8 : ℝ) ≤ q1 := by
    have : (q0 : ℝ) ≤ (q0 : ℝ) ^ 30 := le_self_pow₀ Q0pos.le (by norm_num)
    linarith
  obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near (show (1:ℝ) ≤ q1 by linarith) Q0pos
  have hm : 30 ≤ m := by
    by_contra! hlt
    have : (q0 : ℝ) ^ (m + 1) ≤ (q0 : ℝ) ^ 30 := pow_le_pow_right₀ Q0pos.le (by omega)
    linarith
  have iu : ∀ q, IsIntegral ℤ (u q) := fun q => by rw [hu]; exact (natInt q).add (RingOfIntegers.isIntegral_coe z)
  have iu' : ∀ q, IsIntegral ℤ (u' q) := fun q => by rw [hu']; exact (natInt q).add (RingOfIntegers.isIntegral_coe z')
  have iG : IsIntegral ℤ (u q0 * G) := by
    apply IsIntegral.of_pow (n := 3) (by norm_num)
    have : (u q0 * G) ^ 3 = u q0 ^ 2 * u q1 := by rw [← GE]; ring
    rw [this]; exact ((iu q0).pow 2).mul (iu q1)
  have iG' : IsIntegral ℤ (u' q0 * G') := by
    apply IsIntegral.of_pow (n := 3) (by norm_num)
    have : (u' q0 * G') ^ 3 = u' q0 ^ 2 * u' q1 := by rw [← GE']; ring
    rw [this]; exact ((iu' q0).pow 2).mul (iu' q1)
  have iA : ∀ r, IsIntegral ℤ (Ah r (u q0) (u' q0)) := fun r =>
    IsIntegral.sum _ fun j _ => (natInt _).mul (((iu q0).pow _).mul ((iu' q0).pow _))
  have iB : ∀ r, IsIntegral ℤ (Bh r (u q0) (u' q0)) := fun r =>
    IsIntegral.sum _ fun j _ => (natInt _).mul (((iu q0).pow _).mul ((iu' q0).pow _))
  have main : ∀ r : ℕ, 4 * m + 18 ≤ 11 * r → 13 * r + 26 ≤ 8 * m →
      G * Ah r (u q0) (u' q0) - G' * Bh r (u q0) (u' q0) = 0 := by
    intro r hra hrb
    by_contra hΔ
    have hi : IsIntegral ℤ (u q0 * u' q0 * (G * Ah r (u q0) (u' q0) - G' * Bh r (u q0) (u' q0))) := by
      have : u q0 * u' q0 * (G * Ah r (u q0) (u' q0) - G' * Bh r (u q0) (u' q0))
          = u' q0 * (u q0 * G) * Ah r (u q0) (u' q0) - u q0 * (u' q0 * G') * Bh r (u q0) (u' q0) := by ring
      rw [this]
      exact (((iu' q0).mul iG).mul (iA r)).sub (((iu q0).mul iG').mul (iB r))
    obtain ⟨σ, hσ⟩ := exists_big _ hi (mul_ne_zero (mul_ne_zero une une') hΔ)
    rw [map_mul, map_mul, map_sub, map_mul, map_mul, map_Ah, map_Bh, su, su'] at hσ
    have hna := hna σ
    have hnb := hnb σ
    have hgg := hggs σ
    have hg3 : (σ G') ^ 3 * ((q0 : ℂ) + σ z') = (q1 : ℂ) + σ z' := by
      rw [← su', ← su', ← map_pow, ← map_mul, GE']
    have hKM : (KK ^ (3 * r + 6)) ^ 4 ≤ (q0 : ℝ) ^ (r + 2) := by
      have : (KK ^ (3 * r + 6)) ^ 4 = (KK ^ 12) ^ (r + 2) := by
        rw [← pow_mul KK (3 * r + 6) 4, ← pow_mul KK 12 (r + 2)]; congr 1; ring
      rw [this]; gcongr
    have hfin := delta_small q0 q1 KK Q0' Q1' le_rfl (σ z) (σ z') (σ G) (σ G') (t q0 σ) (t q1 σ) hna hnb
      (by simpa using ht q0 σ) (by simpa using ht' q0 σ) (by simpa using ht' q1 σ) hgg (by simpa using hg3) r (by
        apply le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity)
        calc (KK ^ (3 * r + 6) * (q1 : ℝ) * ((q0 : ℝ) ^ 2) ^ 3) ^ 4
            = (KK ^ (3 * r + 6)) ^ 4 * (q1 : ℝ) ^ 4 * (q0 : ℝ) ^ 24 := by ring
          _ ≤ (q0 : ℝ) ^ (r + 2) * ((q0 : ℝ) ^ (m + 1)) ^ 4 * (q0 : ℝ) ^ 24 := by gcongr
          _ = (q0 : ℝ) ^ (r + 2 + (m + 1) * 4 + 24) := by rw [← pow_mul, ← pow_add, ← pow_add]
          _ ≤ (q0 : ℝ) ^ ((r + 1) * 3 * 4) := pow_le_pow_right₀ Q0pos.le (by omega)
          _ = _ := by rw [pow_mul, pow_mul]) (by
        have key : KK ^ (3 * r + 6) * ((q0 : ℝ) ^ (r + 2)) ^ 3 ≤ (q1 : ℝ) ^ 2 := by
          apply le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity)
          calc (KK ^ (3 * r + 6) * ((q0 : ℝ) ^ (r + 2)) ^ 3) ^ 4
              = (KK ^ (3 * r + 6)) ^ 4 * ((q0 : ℝ) ^ (r + 2)) ^ 12 := by ring
            _ ≤ (q0 : ℝ) ^ (r + 2) * ((q0 : ℝ) ^ (r + 2)) ^ 12 := by gcongr
            _ = (q0 : ℝ) ^ (r + 2 + (r + 2) * 12) := by rw [← pow_mul, ← pow_add]
            _ ≤ (q0 : ℝ) ^ (m * 8) := pow_le_pow_right₀ Q0pos.le (by omega)
            _ = ((q0 : ℝ) ^ m) ^ 8 := by rw [pow_mul]
            _ ≤ (q1 : ℝ) ^ 8 := by gcongr
            _ = _ := by rw [← pow_mul]
        calc KK ^ (3 * r + 6) * (q1 : ℝ) * ((q0 : ℝ) ^ (r + 2)) ^ 3
            = (KK ^ (3 * r + 6) * ((q0 : ℝ) ^ (r + 2)) ^ 3) * q1 := by ring
          _ ≤ (q1 : ℝ) ^ 2 * q1 := by gcongr
          _ = _ := by ring)
    simp only [Complex.ofReal_natCast] at hfin
    linarith
  have e1 := main (m / 2) (by omega) (by omega)
  have e2 := main (m / 2 + 1) (by omega) (by omega)
  obtain ⟨σ⟩ : Nonempty (K →+* ℂ) := inferInstance
  have hcne : u q0 ≠ u' q0 := by
    intro h; rw [hu, hu'] at h; exact hzzK (add_left_cancel h)
  apply det_ne (m / 2) (σ (u q0)) (σ (u' q0)) ((map_ne_zero σ).2 une') (fun h => hcne (σ.injective h))
  rw [← map_Ah, ← map_Bh, ← map_Ah, ← map_Bh, ← map_mul, ← map_mul, ← map_sub, map_eq_zero]
  have : G * (Ah (m / 2) (u q0) (u' q0) * Bh (m / 2 + 1) (u q0) (u' q0) - Ah (m / 2 + 1) (u q0) (u' q0) * Bh (m / 2) (u q0) (u' q0)) = 0 := by
    linear_combination Bh (m / 2 + 1) (u q0) (u' q0) * e1 - Bh (m / 2) (u q0) (u' q0) * e2
  exact (mul_eq_zero.1 this).resolve_left hGne


end OMA.Smooth

namespace OMA.Smooth

open NumberField UniqueFactorizationMonoid

lemma pow_card_dvd {α : Type*} (r : ℕ) (g : α → ℕ) (m : Multiset α) (h : ∀ p ∈ m, r ∣ g p) :
    r ^ m.card ∣ (m.map g).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, pow_succ']
    exact mul_dvd_mul (h a (Multiset.mem_cons_self a m)) (ih fun p hp => h p (Multiset.mem_cons_of_mem hp))

lemma primes_over {K : Type*} [Field K] [NumberField K] (r : ℕ) (hr : r.Prime) :
    (normalizedFactors (Ideal.span {(r : 𝓞 K)})).card ≤ Module.finrank ℤ (𝓞 K) := by
  classical
  set I : Ideal (𝓞 K) := Ideal.span {(r : 𝓞 K)} with hI
  have hI0 : I ≠ 0 := by
    rw [hI, Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast hr.ne_zero
  have hn : Ideal.absNorm I = r ^ Module.finrank ℤ (𝓞 K) := by
    rw [hI, Ideal.absNorm_span_singleton]
    have : (r : 𝓞 K) = algebraMap ℤ (𝓞 K) (r : ℤ) := by simp
    rw [this, Algebra.norm_algebraMap, Int.natAbs_pow, Int.natAbs_natCast]
  have hprod : ((normalizedFactors I).map (fun p => Ideal.absNorm p)).prod = r ^ Module.finrank ℤ (𝓞 K) := by
    rw [← hn]
    conv_rhs => rw [← prod_normalizedFactors_eq_self hI0]
    rw [map_multiset_prod]
  have hd := pow_card_dvd r (fun p => Ideal.absNorm p) (normalizedFactors I) (by
    intro p hp
    have hpr := prime_of_normalized_factor p hp
    have hdv := dvd_of_mem_normalizedFactors hp
    have h1 : Ideal.absNorm p ∣ r ^ Module.finrank ℤ (𝓞 K) := by
      rw [← hn]; exact map_dvd Ideal.absNorm hdv
    obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hr).1 h1
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · exfalso
      rw [h0, pow_zero, Ideal.absNorm_eq_one_iff] at hi
      exact (Ideal.isPrime_of_prime hpr).ne_top hi
    · rw [hi]; exact dvd_pow_self r h0.ne')
  rw [hprod] at hd
  exact (Nat.pow_dvd_pow_iff_le_right hr.one_lt).1 hd

/-- structure of one cube class -/
def Str {K : Type*} [Field K] [NumberField K] (D : ℕ) (u : ℕ → 𝓞 K) (V : Finset ℕ) : Prop :=
  ∃ Θ : ℕ → 𝓞 K, (∀ x ∈ V, Θ x ≠ 0 ∧ (Algebra.norm ℤ (Θ x)).natAbs ^ 3 ≤ D * (Algebra.norm ℤ (u x)).natAbs) ∧
    ∀ x ∈ V, ∀ y ∈ V, u x * Θ y ^ 3 = u y * Θ x ^ 3

lemma stage {K : Type*} [Field K] [NumberField K] (s : ℕ) : ∃ N D : ℕ, 1 ≤ D ∧ ∀ (u : ℕ → 𝓞 K) (T V : Finset ℕ), T.card ≤ s →
    (∀ x ∈ V, u x ≠ 0) →
    (∀ x ∈ V, ∀ p : Ideal (𝓞 K), p.IsPrime → u x ∈ p → ∃ r ∈ T, r.Prime ∧ (r : 𝓞 K) ∈ p) →
    ∀ m : ℕ, (∀ V' ⊆ V, Str D u V' → V'.card ≤ m) → V.card ≤ m * N := by
  classical
  have hCex : ∀ c : ClassGroup (𝓞 K), ∃ C : nonZeroDivisors (Ideal (𝓞 K)), ClassGroup.mk0 C = c⁻¹ := fun c => ClassGroup.mk0_surjective _
  choose C hC using hCex
  haveI := units_cubes (K := K)
  haveI : Fintype ((𝓞 K)ˣ ⧸ (powMonoidHom 3 : (𝓞 K)ˣ →* (𝓞 K)ˣ).range) := Fintype.ofFinite _
  set D : ℕ := 1 + ∑ c : ClassGroup (𝓞 K), Ideal.absNorm (C c : Ideal (𝓞 K)) ^ 3 with hD
  set w := Fintype.card ((𝓞 K)ˣ ⧸ (powMonoidHom 3 : (𝓞 K)ˣ →* (𝓞 K)ˣ).range) with hw
  set n := Module.finrank ℤ (𝓞 K) with hn
  refine ⟨w * (3 ^ (s * n) * Fintype.card (ClassGroup (𝓞 K))), D, by omega, ?_⟩
  intro u T V hT hu hp m hm
  set P : Finset (Ideal (𝓞 K)) := (T.filter Nat.Prime).biUnion (fun r => (normalizedFactors (Ideal.span {(r : 𝓞 K)})).toFinset) with hP
  have hPc : P.card ≤ s * n := by
    refine (Finset.card_biUnion_le_card_mul _ _ n ?_).trans ?_
    · intro r hr
      exact (Multiset.toFinset_card_le _).trans (primes_over r (Finset.mem_filter.1 hr).2)
    · exact Nat.mul_le_mul_right n ((Finset.card_filter_le _ _).trans hT)
  have hPne : ∀ p ∈ P, p ≠ 0 := by
    intro p hpP
    obtain ⟨r, _, h⟩ := Finset.mem_biUnion.1 hpP
    exact (prime_of_normalized_factor p (Multiset.mem_toFinset.1 h)).ne_zero
  let I : ℕ → Ideal (𝓞 K) := fun q => Ideal.span {u q}
  have hI : ∀ q ∈ V, I q ≠ 0 := by
    intro q hq
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hu q hq
  have hIP : ∀ q ∈ V, ∀ p ∈ normalizedFactors (I q), p ∈ P := by
    intro q hq p hpm
    have hpr := prime_of_normalized_factor p hpm
    have hdv := dvd_of_mem_normalizedFactors hpm
    have hmem : u q ∈ p := Ideal.dvd_span_singleton.1 hdv
    obtain ⟨r, hrT, hr, hrp⟩ := hp q hq p (Ideal.isPrime_of_prime hpr) hmem
    rw [hP, Finset.mem_biUnion]
    refine ⟨r, Finset.mem_filter.2 ⟨hrT, hr⟩, ?_⟩
    rw [Multiset.mem_toFinset, mem_normalizedFactors_iff]
    · exact ⟨hpr, Ideal.dvd_span_singleton.2 hrp⟩
    · rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
      exact_mod_cast hr.ne_zero
  let J : ℕ → Ideal (𝓞 K) := fun q => ∏ p ∈ P, p ^ ((normalizedFactors (I q)).count p / 3)
  have hJ : ∀ q, J q ≠ 0 := by
    intro q
    exact Finset.prod_ne_zero_iff.2 fun p hpT => pow_ne_zero _ (hPne p hpT)
  let A : (P → Fin 3) → Ideal (𝓞 K) := fun c => ∏ p : P, (p : Ideal (𝓞 K)) ^ (c p : ℕ)
  let col : ℕ → (P → Fin 3) := fun q p => ⟨(normalizedFactors (I q)).count (p : Ideal (𝓞 K)) % 3, Nat.mod_lt _ (by norm_num)⟩
  have hdec : ∀ q ∈ V, I q = A (col q) * J q ^ 3 := by
    intro q hq
    conv_lhs => rw [ideal_prod P (I q) (hI q hq) (hIP q hq)]
    have : A (col q) = ∏ p ∈ P, p ^ ((normalizedFactors (I q)).count p % 3) := by
      rw [← Finset.prod_coe_sort]
    rw [this, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  let cl : ℕ → ClassGroup (𝓞 K) := fun q => ClassGroup.mk0 ⟨J q, mem_nonZeroDivisors_iff_ne_zero.2 (hJ q)⟩
  have hθ : ∀ q, ∃ θ : 𝓞 K, J q * (C (cl q) : Ideal (𝓞 K)) = Ideal.span {θ} := by
    intro q
    have h1 : ClassGroup.mk0 (⟨J q, mem_nonZeroDivisors_iff_ne_zero.2 (hJ q)⟩ * C (cl q)) = 1 := by
      rw [map_mul, hC]; exact mul_inv_cancel _
    rw [ClassGroup.mk0_eq_one_iff] at h1
    obtain ⟨θ, hθ⟩ := h1.principal
    exact ⟨θ, by simpa using hθ⟩
  choose θ hθ using hθ
  have hCne : ∀ c, (C c : Ideal (𝓞 K)) ≠ 0 := fun c => nonZeroDivisors.coe_ne_zero _
  have hθne : ∀ q, θ q ≠ 0 := by
    intro q h
    have := hθ q
    rw [h, Ideal.span_singleton_eq_bot.2 rfl, ← Ideal.zero_eq_bot] at this
    exact mul_ne_zero (hJ q) (hCne _) this
  have hθN : ∀ q ∈ V, (Algebra.norm ℤ (θ q)).natAbs ^ 3 ≤ D * (Algebra.norm ℤ (u q)).natAbs := by
    intro q hq
    have h1 := congrArg Ideal.absNorm (hθ q)
    rw [map_mul, Ideal.absNorm_span_singleton] at h1
    have h2 := congrArg Ideal.absNorm (hdec q hq)
    rw [map_mul, map_pow] at h2
    have h3 : Ideal.absNorm (I q) = (Algebra.norm ℤ (u q)).natAbs := Ideal.absNorm_span_singleton _
    have hA : 1 ≤ Ideal.absNorm (A (col q)) := by
      rw [Nat.one_le_iff_ne_zero]
      intro h0
      rw [h0, zero_mul, Ideal.absNorm_eq_zero_iff] at h2
      exact hI q hq h2
    rw [← h1, ← h3, h2, mul_pow]
    have hCD : Ideal.absNorm (C (cl q) : Ideal (𝓞 K)) ^ 3 ≤ D := by
      have := Finset.single_le_sum (f := fun c => Ideal.absNorm (C c : Ideal (𝓞 K)) ^ 3) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (cl q))
      omega
    calc Ideal.absNorm (J q) ^ 3 * Ideal.absNorm (C (cl q) : Ideal (𝓞 K)) ^ 3
        ≤ Ideal.absNorm (J q) ^ 3 * D := by gcongr
      _ = D * (1 * Ideal.absNorm (J q) ^ 3) := by ring
      _ ≤ D * (Ideal.absNorm (A (col q)) * Ideal.absNorm (J q) ^ 3) := by gcongr
  have hunit : ∀ x ∈ V, ∀ y ∈ V, col x = col y → cl x = cl y → ∃ ε : (𝓞 K)ˣ, u x * θ y ^ 3 = ε * (u y * θ x ^ 3) := by
    intro x hx y hy h1 h2
    have e : Ideal.span {u x * θ y ^ 3} = Ideal.span {u y * θ x ^ 3} := by
      rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
        ← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow, ← hθ, ← hθ]
      change I x * _ = I y * _
      rw [hdec x hx, hdec y hy, h1, h2]
      ring
    rw [Ideal.span_singleton_eq_span_singleton] at e
    obtain ⟨ε, hε⟩ := e.symm
    exact ⟨ε, by rw [← hε]; ring⟩
  -- first colouring
  have fib1 : ∀ c ∈ (univ : Finset ((P → Fin 3) × ClassGroup (𝓞 K))), (V.filter (fun x => (col x, cl x) = c)).card ≤ m * w := by
    intro c _
    set V1 := V.filter (fun x => (col x, cl x) = c) with hV1
    rcases V1.eq_empty_or_nonempty with he | ⟨x0, hx0⟩
    · rw [he]; simp
    have hx0V := (Finset.mem_filter.1 hx0).1
    have hε : ∀ x, ∃ ε : (𝓞 K)ˣ, x ∈ V1 → u x * θ x0 ^ 3 = ε * (u x0 * θ x ^ 3) := by
      intro x
      by_cases hx : x ∈ V1
      · have h1 := (Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hx0).2.symm
        simp only [Prod.mk.injEq] at h1
        obtain ⟨ε, h⟩ := hunit x (Finset.mem_filter.1 hx).1 x0 hx0V h1.1 h1.2
        exact ⟨ε, fun _ => h⟩
      · exact ⟨1, fun h => absurd h hx⟩
    choose ε hε using hε
    let col2 : ℕ → (𝓞 K)ˣ ⧸ (powMonoidHom 3 : (𝓞 K)ˣ →* (𝓞 K)ˣ).range := fun q => QuotientGroup.mk (ε q)
    have fib2 : ∀ d ∈ (univ : Finset ((𝓞 K)ˣ ⧸ (powMonoidHom 3 : (𝓞 K)ˣ →* (𝓞 K)ˣ).range)), (V1.filter (fun x => col2 x = d)).card ≤ m := by
      intro d _
      apply hm _ ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
      set V2 := V1.filter (fun x => col2 x = d) with hV2
      rcases V2.eq_empty_or_nonempty with he | ⟨x1, hx1⟩
      · exact ⟨fun _ => 1, by rw [he]; simp, by rw [he]; simp⟩
      have hx1' := Finset.mem_filter.1 hx1
      have hκ : ∀ x, ∃ κ : (𝓞 K)ˣ, x ∈ V2 → u x * θ x1 ^ 3 = u x1 * ((κ : 𝓞 K) * θ x) ^ 3 := by
        intro x
        by_cases hx : x ∈ V2
        · have hx' := Finset.mem_filter.1 hx
          have hc : col2 x1 = col2 x := hx1'.2.trans hx'.2.symm
          have hc' : (QuotientGroup.mk (ε x1) : (𝓞 K)ˣ ⧸ (powMonoidHom 3 : (𝓞 K)ˣ →* (𝓞 K)ˣ).range) = QuotientGroup.mk (ε x) := hc
          rw [QuotientGroup.eq] at hc'
          obtain ⟨κ, hκ⟩ := hc'
          have hκ' : ε x = ε x1 * κ ^ 3 := by
            have : κ ^ 3 = (ε x1)⁻¹ * ε x := hκ
            rw [this]; group
          refine ⟨κ, fun _ => ?_⟩
          have e1 := hε x1 hx1'.1
          have e2 := hε x hx'.1
          rw [hκ'] at e2
          push_cast at e2
          have hz : θ x0 ^ 3 ≠ 0 := pow_ne_zero 3 (hθne x0)
          apply mul_right_cancel₀ hz
          linear_combination (θ x1 ^ 3) * e2 - ((κ : 𝓞 K) ^ 3 * θ x ^ 3) * e1
        · exact ⟨1, fun h => absurd h hx⟩
      choose κ hκ using hκ
      refine ⟨fun x => (κ x : 𝓞 K) * θ x, ?_, ?_⟩
      · intro x hx
        have hxV := (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).1
        refine ⟨mul_ne_zero (κ x).ne_zero (hθne x), ?_⟩
        rw [map_mul, Int.natAbs_mul]
        have : (Algebra.norm ℤ ((κ x : (𝓞 K)ˣ) : 𝓞 K)).natAbs = 1 := Int.isUnit_iff_natAbs_eq.1 ((κ x).isUnit.map (Algebra.norm ℤ))
        rw [this, one_mul]
        exact hθN x hxV
      · intro x hx y hy
        have e1 := hκ x hx
        have e2 := hκ y hy
        have hx1V : x1 ∈ V := (Finset.mem_filter.1 hx1'.1).1
        have hz : u x1 * θ x1 ^ 3 ≠ 0 := mul_ne_zero (hu x1 hx1V) (pow_ne_zero 3 (hθne x1))
        apply mul_right_cancel₀ hz
        linear_combination (u x1 * ((κ y : 𝓞 K) * θ y) ^ 3) * e1 - (u x1 * ((κ x : 𝓞 K) * θ x) ^ 3) * e2
    have := Finset.card_le_mul_card_image_of_maps_to (f := col2) (t := univ) (s := V1) (fun x _ => Finset.mem_univ _) _ fib2
    rwa [Finset.card_univ] at this
  have h1 := Finset.card_le_mul_card_image_of_maps_to (f := fun x => (col x, cl x)) (t := univ) (s := V) (fun x _ => Finset.mem_univ _) _ fib1
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at h1
  calc V.card ≤ m * w * (3 ^ P.card * Fintype.card (ClassGroup (𝓞 K))) := h1
    _ ≤ m * w * (3 ^ (s * n) * Fintype.card (ClassGroup (𝓞 K))) := by gcongr; norm_num
    _ = _ := by ring

end OMA.Smooth

namespace OMA.Smooth

open NumberField

lemma norm_prod_emb {K : Type*} [Field K] [NumberField K] (a : 𝓞 K) :
    ((Algebra.norm ℤ a).natAbs : ℝ) = ∏ σ : K →ₐ[ℚ] ℂ, ‖σ (a : K)‖ := by
  have h1 := Algebra.norm_eq_prod_embeddings ℚ ℂ (a : K)
  have h2 := Algebra.coe_norm_int a
  have h3 : ((Algebra.norm ℤ a : ℤ) : ℂ) = ∏ σ : K →ₐ[ℚ] ℂ, σ (a : K) := by
    rw [← h1]
    have : (Algebra.norm ℚ (a : K)) = ((Algebra.norm ℤ a : ℤ) : ℚ) := by rw [h2]
    rw [this]; simp
  rw [← norm_prod, ← h3, Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]

/-- the gap principle -/
lemma gapK {K : Type*} [Field K] [NumberField K] (z z' : 𝓞 K) (hzz : z ≠ z')
    (hna : ∀ σ : K →+* ℂ, ‖σ z‖ = 1) (hnb : ∀ σ : K →+* ℂ, ‖σ z'‖ = 1) (D : ℕ) (hD : 1 ≤ D)
    (x y : ℕ) (hx8 : 8 ≤ x) (hxy : x < y)
    (a b a' b' : 𝓞 K) (ha0 : a ≠ 0) (ha0' : a' ≠ 0)
    (hb0' : b' ≠ 0)
    (e1 : ((x : 𝓞 K) + z) * b ^ 3 = ((y : 𝓞 K) + z) * a ^ 3)
    (e2 : ((x : 𝓞 K) + z') * b' ^ 3 = ((y : 𝓞 K) + z') * a' ^ 3)
    (na : (Algebra.norm ℤ a).natAbs ^ 3 ≤ D * (Algebra.norm ℤ ((x : 𝓞 K) + z)).natAbs)
    (na' : (Algebra.norm ℤ a').natAbs ^ 3 ≤ D * (Algebra.norm ℤ ((x : 𝓞 K) + z')).natAbs)
    (t : ℕ → (K →+* ℂ) → ℂ)
    (ht3 : ∀ q σ, t q σ ^ 3 = ((q : ℂ) + σ z) / ((q : ℂ) + σ z'))
    (ht' : ∀ q σ, ‖t q σ - 1‖ ≤ 2 * ‖((q : ℂ) + σ z) / ((q : ℂ) + σ z') - 1‖)
    (hgg : ∀ σ : K →+* ℂ, σ a * σ b' * t y σ = σ b * σ a' * t x σ) :
    (x : ℝ) ^ 2 ≤ 2 ^ 19 * (D : ℝ) ^ 2 * y := by
  by_contra! hcon
  have hx : (8 : ℝ) ≤ x := by exact_mod_cast hx8
  have hxyR : (x : ℝ) ≤ y := by exact_mod_cast hxy.le
  have hy : (8 : ℝ) ≤ y := by linarith
  set Δ : 𝓞 K := b * a' - b' * a with hΔ
  have hΔ0 : Δ ≠ 0 := by
    intro h
    have h3 : (b * a') ^ 3 = (b' * a) ^ 3 := by rw [sub_eq_zero.1 h]
    have hne : a ^ 3 * a' ^ 3 ≠ 0 := mul_ne_zero (pow_ne_zero _ ha0) (pow_ne_zero _ ha0')
    have key : ((y : 𝓞 K) + z) * ((x : 𝓞 K) + z') = ((y : 𝓞 K) + z') * ((x : 𝓞 K) + z) := by
      apply mul_right_cancel₀ hne
      linear_combination (-((x : 𝓞 K) + z') * a' ^ 3) * e1 + (((x : 𝓞 K) + z) * a ^ 3) * e2 + (((x : 𝓞 K) + z) * ((x : 𝓞 K) + z')) * h3
    have key2 : ((y : 𝓞 K) - x) * (z' - z) = 0 := by linear_combination key
    rcases mul_eq_zero.1 key2 with h | h
    · have : (y : 𝓞 K) = x := sub_eq_zero.1 h
      have : y = x := by exact_mod_cast this
      omega
    · exact hzz (sub_eq_zero.1 h).symm
  have hlow : (1 : ℝ) ≤ ∏ σ : K →ₐ[ℚ] ℂ, ‖σ (Δ : K)‖ ^ 3 := by
    rw [Finset.prod_pow, ← norm_prod_emb]
    have : 1 ≤ (Algebra.norm ℤ Δ).natAbs := by
      have := (Algebra.norm_ne_zero_iff (R := ℤ)).2 hΔ0
      omega
    have h' : (1 : ℝ) ≤ ((Algebra.norm ℤ Δ).natAbs : ℝ) := by exact_mod_cast this
    exact one_le_pow₀ h'
  -- pointwise
  have hpt : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (Δ : K)‖ ^ 3 ≤ ‖σ (a : K)‖ ^ 3 * ‖σ (a' : K)‖ ^ 3 * (2 ^ 17 * y / x ^ 4) := by
    intro σ
    have hg := hgg σ.toRingHom
    have hz1 := hna σ.toRingHom
    have hz2 := hnb σ.toRingHom
    have T := ht' x σ.toRingHom
    have T1 := ht' y σ.toRingHom
    have hc := ht3 x σ.toRingHom
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hg hz1 hz2 T T1 hc
    set tx := t x (σ : K →+* ℂ)
    set ty := t y (σ : K →+* ℂ)
    obtain ⟨nx, ux, lx, wx⟩ := root_size (x : ℝ) (by linarith) (σ z) (σ z') hz1 hz2
    obtain ⟨_, ux', lx', _⟩ := root_size (x : ℝ) (by linarith) (σ z') (σ z) hz2 hz1
    obtain ⟨_, _, _, wy⟩ := root_size (y : ℝ) (by linarith) (σ z) (σ z') hz1 hz2
    obtain ⟨_, uy', _, _⟩ := root_size (y : ℝ) (by linarith) (σ z') (σ z) hz2 hz1
    simp only [Complex.ofReal_natCast] at nx ux lx wx ux' lx' wy uy'
    have Tx : ‖tx - 1‖ ≤ 8 / x := by
      have : (8 : ℝ) / x = 2 * (4 / x) := by ring
      rw [this]; linarith
    have Ty : ‖ty - 1‖ ≤ 8 / x := by
      have h1 : (4 : ℝ) / y ≤ 4 / x := by gcongr
      have : (8 : ℝ) / x = 2 * (4 / x) := by ring
      rw [this]; linarith
    have tlow : 1 / 2 ≤ ‖tx‖ := by
      by_contra! hlt
      have c : ‖tx‖ ^ 3 < (1 / 2) ^ 3 := pow_lt_pow_left₀ hlt (norm_nonneg _) (by norm_num)
      rw [← norm_pow, hc, norm_div, div_lt_iff₀ (by linarith)] at c
      linarith
    have hdiff : ‖ty - tx‖ ≤ 16 / x := by
      have : ty - tx = (ty - 1) - (tx - 1) := by ring
      rw [this]
      refine (norm_sub_le _ _).trans ?_
      have : (16 : ℝ) / x = 8 / x + 8 / x := by ring
      rw [this]; linarith
    have id : tx * σ (Δ : K) = σ a * σ b' * (ty - tx) := by
      have : σ (Δ : K) = σ b * σ a' - σ b' * σ a := by rw [hΔ]; simp
      rw [this]; linear_combination -hg
    have idn : ‖σ (Δ : K)‖ ≤ ‖σ (a : K)‖ * ‖σ (b' : K)‖ * (32 / x) := by
      have h := congrArg norm id
      rw [norm_mul, norm_mul, norm_mul] at h
      have h2 : ‖tx‖ * ‖σ (Δ : K)‖ ≤ ‖σ (a : K)‖ * ‖σ (b' : K)‖ * (16 / x) := by rw [h]; gcongr
      have h3 : (32 : ℝ) / x = 2 * (16 / x) := by ring
      rw [h3]
      nlinarith [norm_nonneg (σ (Δ : K))]
    have hb3 : ‖σ (b' : K)‖ ^ 3 ≤ ‖σ (a' : K)‖ ^ 3 * (4 * y / x) := by
      have h := congrArg (fun k : 𝓞 K => ‖σ (k : K)‖) e2
      simp only [map_mul, map_add, map_pow, map_natCast, norm_mul, norm_pow] at h
      rw [mul_div_assoc', le_div_iff₀ (by linarith)]
      have h4 : (x : ℝ) / 2 * ‖σ (b' : K)‖ ^ 3 ≤ 2 * y * ‖σ (a' : K)‖ ^ 3 := by
        calc (x : ℝ) / 2 * ‖σ (b' : K)‖ ^ 3 ≤ ‖(x : ℂ) + σ z'‖ * ‖σ (b' : K)‖ ^ 3 := by gcongr
          _ = ‖(y : ℂ) + σ z'‖ * ‖σ (a' : K)‖ ^ 3 := h
          _ ≤ _ := by gcongr
      linarith
    calc ‖σ (Δ : K)‖ ^ 3 ≤ (‖σ (a : K)‖ * ‖σ (b' : K)‖ * (32 / x)) ^ 3 := by gcongr
      _ = ‖σ (a : K)‖ ^ 3 * ‖σ (b' : K)‖ ^ 3 * (32 / x) ^ 3 := by ring
      _ ≤ ‖σ (a : K)‖ ^ 3 * (‖σ (a' : K)‖ ^ 3 * (4 * y / x)) * (32 / x) ^ 3 := by gcongr
      _ = _ := by
        have : (x : ℝ) ≠ 0 := by linarith
        field_simp
        ring
  have hup := Finset.prod_le_prod (s := (univ : Finset (K →ₐ[ℚ] ℂ))) (fun σ _ => pow_nonneg (norm_nonneg (σ (Δ : K))) 3) (fun σ _ => hpt σ)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_pow, Finset.prod_pow, ← norm_prod_emb, ← norm_prod_emb, ← norm_prod_emb,
    Finset.prod_const] at hup
  rw [Finset.prod_pow, ← norm_prod_emb] at hlow
  set n := #(univ : Finset (K →ₐ[ℚ] ℂ)) with hn
  have hn1 : n ≠ 0 := by
    obtain ⟨τ⟩ : Nonempty (K →ₐ[ℚ] ℂ) := ⟨IsAlgClosed.lift⟩
    exact (Finset.card_pos.2 ⟨τ, Finset.mem_univ _⟩).ne'
  have ub : ∀ c : 𝓞 K, (∀ σ : K →+* ℂ, ‖σ c‖ = 1) → ((Algebra.norm ℤ ((x : 𝓞 K) + c)).natAbs : ℝ) ≤ (2 * x) ^ n := by
    intro c hc
    rw [norm_prod_emb, hn, ← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro σ _; exact norm_nonneg _
    · intro σ _
      have h1 := hc (σ : K →+* ℂ)
      simp only [RingHom.coe_coe] at h1
      obtain ⟨_, h, _⟩ := root_size (x : ℝ) (by linarith) (σ c) (σ c) h1 h1
      simpa using h
  have NA : ((Algebra.norm ℤ a).natAbs : ℝ) ^ 3 ≤ D * (2 * x) ^ n := by
    have h1 : ((Algebra.norm ℤ a).natAbs : ℝ) ^ 3 ≤ D * ((Algebra.norm ℤ ((x : 𝓞 K) + z)).natAbs : ℝ) := by exact_mod_cast na
    exact h1.trans (by gcongr; exact ub z hna)
  have NA' : ((Algebra.norm ℤ a').natAbs : ℝ) ^ 3 ≤ D * (2 * x) ^ n := by
    have h1 : ((Algebra.norm ℤ a').natAbs : ℝ) ^ 3 ≤ D * ((Algebra.norm ℤ ((x : 𝓞 K) + z')).natAbs : ℝ) := by exact_mod_cast na'
    exact h1.trans (by gcongr; exact ub z' hnb)
  have hDR : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have tot : (1 : ℝ) ≤ (2 ^ 19 * (D : ℝ) ^ 2 * y / x ^ 2) ^ n := by
    calc (1 : ℝ) ≤ _ := hlow.trans hup
      _ ≤ (D * (2 * x) ^ n) * (D * (2 * x) ^ n) * (2 ^ 17 * y / x ^ 4) ^ n := by gcongr
      _ = (D : ℝ) ^ 2 * (2 ^ 19 * y / x ^ 2) ^ n := by
        have e : (2 ^ 19 * (y : ℝ) / x ^ 2) = (2 * x) * (2 * x) * (2 ^ 17 * y / x ^ 4) := by
          have : (x : ℝ) ≠ 0 := by linarith
          field_simp
          try ring
        rw [e, mul_pow (2 * (x:ℝ) * (2 * x)) _ n, mul_pow (2 * (x:ℝ)) (2 * x) n]; ring
      _ ≤ ((D : ℝ) ^ 2) ^ n * (2 ^ 19 * y / x ^ 2) ^ n := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact le_self_pow₀ (one_le_pow₀ hDR) hn1
      _ = _ := by rw [← mul_pow]; try (congr 1; ring)
  have hlt : 2 ^ 19 * (D : ℝ) ^ 2 * y / x ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]; exact hcon
  have := pow_lt_one₀ (by positivity) hlt hn1
  linarith

lemma chain_count (G : Finset ℕ) (h2 : ∀ x ∈ G, 2 ≤ x) (h3 : ∀ x ∈ G, ∀ y ∈ G, x < y → x ^ 3 ≤ y ^ 2)
    (h30 : ∀ x ∈ G, ∀ y ∈ G, y < x ^ 30) : G.card ≤ 9 := by
  by_contra! hcard
  set φ := G.orderEmbOfCardLe (show 10 ≤ G.card by omega) with hφ
  have hmem : ∀ i, φ i ∈ G := fun i => G.orderEmbOfCardLe_mem _ i
  have chain : ∀ k : ℕ, ∀ hk : k < 10, (φ 0) ^ (3 ^ k) ≤ (φ ⟨k, hk⟩) ^ (2 ^ k) := by
    intro k
    induction k with
    | zero => intro hk; simp
    | succ k ih =>
      intro hk
      have i1 := ih (by omega)
      have lt : φ ⟨k, by omega⟩ < φ ⟨k + 1, hk⟩ := φ.strictMono (by simp [Fin.lt_def])
      have s := h3 _ (hmem _) _ (hmem _) lt
      calc (φ 0) ^ (3 ^ (k + 1)) = ((φ 0) ^ (3 ^ k)) ^ 3 := by rw [← pow_mul, pow_succ]
        _ ≤ ((φ ⟨k, by omega⟩) ^ (2 ^ k)) ^ 3 := Nat.pow_le_pow_left i1 3
        _ = ((φ ⟨k, by omega⟩) ^ 3) ^ (2 ^ k) := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ ((φ ⟨k + 1, hk⟩) ^ 2) ^ (2 ^ k) := Nat.pow_le_pow_left s _
        _ = _ := by rw [← pow_mul, pow_succ, mul_comm]
  have c9 := chain 9 (by norm_num)
  have g := h30 _ (hmem 0) _ (hmem ⟨9, by norm_num⟩)
  have h0 := h2 _ (hmem 0)
  have l1 : (φ ⟨9, by norm_num⟩) ^ (2 ^ 9) ≤ ((φ 0) ^ 30) ^ (2 ^ 9) := Nat.pow_le_pow_left g.le _
  rw [← pow_mul] at l1
  have l2 : (φ 0) ^ (30 * 2 ^ 9) < (φ 0) ^ (3 ^ 9) := Nat.pow_lt_pow_right (by omega) (by norm_num)
  omega

lemma field_count {K : Type*} [Field K] [NumberField K] (z z' : 𝓞 K) (hzz : z ≠ z')
    (hna : ∀ σ : K →+* ℂ, ‖σ z‖ = 1) (hnb : ∀ σ : K →+* ℂ, ‖σ z'‖ = 1) (s : ℕ) :
    ∃ B : ℕ, ∀ T V : Finset ℕ, T.card ≤ s → (∀ x ∈ V, 2 ≤ x) →
      (∀ x ∈ V, ∀ p : Ideal (𝓞 K), p.IsPrime → (x : 𝓞 K) + z ∈ p → ∃ r ∈ T, r.Prime ∧ (r : 𝓞 K) ∈ p) →
      (∀ x ∈ V, ∀ p : Ideal (𝓞 K), p.IsPrime → (x : 𝓞 K) + z' ∈ p → ∃ r ∈ T, r.Prime ∧ (r : 𝓞 K) ∈ p) → V.card ≤ B := by
  classical
  obtain ⟨N, D, hD, hst⟩ := stage (K := K) s
  have hzzK : (z : K) ≠ (z' : K) := fun h => hzz (RingOfIntegers.ext h)
  choose t ht ht' using fun (q : ℕ) (σ : K →+* ℂ) => cube_root_near (((q : ℂ) + σ z) / ((q : ℂ) + σ z'))
  let L : ℕ := 2 ^ 228 + (2 ^ 19 * D ^ 2) ^ 2
  let e := Fintype.card (K →+* ℂ)
  refine ⟨((L + 1 + 9) * 3 ^ e) * N * N, ?_⟩
  intro T V hT hV2 hp hp'
  have hne : ∀ c : 𝓞 K, (∀ σ : K →+* ℂ, ‖σ c‖ = 1) → ∀ x : ℕ, 2 ≤ x → (x : 𝓞 K) + c ≠ 0 := by
    intro c hc x hx h
    obtain ⟨σ⟩ : Nonempty (K →+* ℂ) := inferInstance
    have h1 := congrArg (fun k : 𝓞 K => σ (k : K)) h
    have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
    obtain ⟨h2, _⟩ := root_size (x : ℝ) hx' (σ c) (σ c) (hc σ) (hc σ)
    apply h2
    simpa using h1
  apply hst (fun x => (x : 𝓞 K) + z) T V hT (fun x hx => hne z hna x (hV2 x hx)) hp
  intro V1 hV1 hS1
  apply hst (fun x => (x : 𝓞 K) + z') T V1 hT (fun x hx => hne z' hnb x (hV2 x (hV1 hx))) (fun x hx => hp' x (hV1 hx))
  intro V2 hV12 hS2
  obtain ⟨Θ, hΘ, hΘ3⟩ := hS1
  obtain ⟨Θ', hΘ', hΘ3'⟩ := hS2
  simp only at hΘ hΘ3 hΘ' hΘ3'
  rcases V2.eq_empty_or_nonempty with he | ⟨qs, hqs⟩
  · rw [he]; simp
  have tne : ∀ x ∈ V2, ∀ σ, t x σ ≠ 0 := by
    intro x hx σ h
    have h1 := ht x σ
    have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hV2 x (hV1 (hV12 hx))
    obtain ⟨n1, _⟩ := root_size (x : ℝ) hx' (σ z) (σ z') (hna σ) (hnb σ)
    obtain ⟨n2, _⟩ := root_size (x : ℝ) hx' (σ z') (σ z) (hnb σ) (hna σ)
    simp only [Complex.ofReal_natCast] at n1 n2
    rw [h] at h1
    apply div_ne_zero n2 n1
    rw [← h1]; norm_num
  let w : ℕ → (K →+* ℂ) → ℂ := fun x σ => σ (Θ x) / (σ (Θ' x) * t x σ)
  let cst : (K →+* ℂ) → ℂ := fun σ => (σ (Θ qs)) ^ 3 * ((qs : ℂ) + σ z') / (((qs : ℂ) + σ z) * (σ (Θ' qs)) ^ 3)
  have nzK : ∀ a : 𝓞 K, a ≠ 0 → ∀ σ : K →+* ℂ, σ (a : K) ≠ 0 := by
    intro a ha σ
    rw [_root_.map_ne_zero]
    simpa using ha
  have uneσ : ∀ c : 𝓞 K, (∀ σ : K →+* ℂ, ‖σ c‖ = 1) → ∀ x : ℕ, 2 ≤ x → ∀ σ : K →+* ℂ, (x : ℂ) + σ c ≠ 0 := by
    intro c hc x hx σ
    have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
    obtain ⟨n1, _⟩ := root_size (x : ℝ) hx' (σ c) (σ c) (hc σ) (hc σ)
    simpa using n1
  have hmaps : ∀ x ∈ V2, w x ∈ Fintype.piFinset (fun σ => (nthRoots 3 (cst σ)).toFinset) := by
    intro x hx
    rw [Fintype.mem_piFinset]
    intro σ
    rw [Multiset.mem_toFinset, mem_nthRoots (by norm_num)]
    have e1 := congrArg (fun k : 𝓞 K => σ (k : K)) (hΘ3 x (hV12 hx) qs (hV12 hqs))
    have e2 := congrArg (fun k : 𝓞 K => σ (k : K)) (hΘ3' x hx qs hqs)
    simp only [map_mul, map_add, map_pow, map_natCast] at e1 e2
    have n1 := nzK _ (hΘ' x hx).1 σ
    have n2 := nzK _ (hΘ' qs hqs).1 σ
    have n5 := uneσ z hna qs (hV2 qs (hV1 (hV12 hqs))) σ
    have n6 := uneσ z' hnb x (hV2 x (hV1 (hV12 hx))) σ
    have n7 := uneσ z hna x (hV2 x (hV1 (hV12 hx))) σ
    have hx3 := ht x σ
    simp only [w, cst]
    rw [div_pow, mul_pow, hx3, div_eq_div_iff (mul_ne_zero (pow_ne_zero _ n1) (div_ne_zero n7 n6)) (mul_ne_zero n5 (pow_ne_zero _ n2))]
    field_simp
    linear_combination (-(σ (Θ' qs : K)) ^ 3 * ((x : ℂ) + σ z')) * e1 + (σ (Θ qs : K) ^ 3 * ((x : ℂ) + σ z)) * e2
  have hcard : (Fintype.piFinset (fun σ : K →+* ℂ => (nthRoots 3 (cst σ)).toFinset)).card ≤ 3 ^ e := by
    rw [Fintype.card_piFinset]
    calc ∏ σ : K →+* ℂ, (nthRoots 3 (cst σ)).toFinset.card ≤ ∏ σ : K →+* ℂ, 3 :=
          Finset.prod_le_prod' (fun σ _ => (Multiset.toFinset_card_le _).trans (card_nthRoots 3 _))
      _ = 3 ^ e := by simp [e]
  have fib : ∀ c ∈ Fintype.piFinset (fun σ : K →+* ℂ => (nthRoots 3 (cst σ)).toFinset), (V2.filter (fun x => w x = c)).card ≤ L + 1 + 9 := by
    intro c _
    set H := V2.filter (fun x => w x = c) with hH
    have hsplit : H.card = (H.filter (fun x => x ≤ L)).card + (H.filter (fun x => ¬ x ≤ L)).card :=
      (Finset.card_filter_add_card_filter_not _).symm
    have small : (H.filter (fun x => x ≤ L)).card ≤ L + 1 := by
      have : H.filter (fun x => x ≤ L) ⊆ range (L + 1) := by
        intro x hx
        have := (Finset.mem_filter.1 hx).2
        rw [Finset.mem_range]; omega
      exact (Finset.card_le_card this).trans (by rw [card_range])
    have big : (H.filter (fun x => ¬ x ≤ L)).card ≤ 9 := by
      have hfacts : ∀ x ∈ H.filter (fun x => ¬ x ≤ L), x ∈ V2 ∧ w x = c ∧ 2 ^ 228 < x ∧ (2 ^ 19 * D ^ 2) ^ 2 ≤ x := by
        intro x hx
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
        obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h1
        have : 2 ^ 228 + (2 ^ 19 * D ^ 2) ^ 2 < x := not_le.1 h2
        have hpos : 0 < (2 ^ 19 * D ^ 2) ^ 2 := by positivity
        exact ⟨h3, h4, by omega, by omega⟩
      have hggs : ∀ x ∈ H.filter (fun x => ¬ x ≤ L), ∀ y ∈ H.filter (fun x => ¬ x ≤ L), ∀ σ : K →+* ℂ,
          σ (Θ x) * σ (Θ' y) * t y σ = σ (Θ y) * σ (Θ' x) * t x σ := by
        intro x hx y hy σ
        obtain ⟨hx1, hx2, _⟩ := hfacts x hx
        obtain ⟨hy1, hy2, _⟩ := hfacts y hy
        have hw := congrFun (hx2.trans hy2.symm) σ
        simp only [w] at hw
        rw [div_eq_div_iff (mul_ne_zero (nzK _ (hΘ' x hx1).1 σ) (tne x hx1 σ)) (mul_ne_zero (nzK _ (hΘ' y hy1).1 σ) (tne y hy1 σ))] at hw
        linear_combination hw
      apply chain_count
      · intro x hx
        obtain ⟨_, _, h, _⟩ := hfacts x hx
        have : 2 ≤ 2 ^ 228 := by norm_num
        omega
      · intro x hx y hy hxy
        obtain ⟨hx1, _, hxb, hxc⟩ := hfacts x hx
        obtain ⟨hy1, _, _, _⟩ := hfacts y hy
        have h8 : 8 ≤ x := by
          have : 8 ≤ 2 ^ 228 := by norm_num
          omega
        have g := gapK z z' hzz hna hnb D hD x y h8 hxy (Θ x) (Θ y) (Θ' x) (Θ' y) (hΘ x (hV12 hx1)).1 (hΘ' x hx1).1
          (hΘ' y hy1).1 (hΘ3 x (hV12 hx1) y (hV12 hy1)) (hΘ3' x hx1 y hy1) (hΘ x (hV12 hx1)).2 (hΘ' x hx1).2 t ht ht'
          (hggs x hx y hy)
        have g' : x ^ 2 ≤ (2 ^ 19 * D ^ 2) * y := by exact_mod_cast g
        have g4 : x ^ 2 * x ^ 2 ≤ ((2 ^ 19 * D ^ 2) * y) * ((2 ^ 19 * D ^ 2) * y) := Nat.mul_le_mul g' g'
        apply Nat.le_of_mul_le_mul_left _ (show 0 < x by omega)
        calc x * x ^ 3 = x ^ 2 * x ^ 2 := by ring
          _ ≤ _ := g4
          _ = (2 ^ 19 * D ^ 2) ^ 2 * y ^ 2 := by ring
          _ ≤ x * y ^ 2 := Nat.mul_le_mul_right _ hxc
      · intro x hx y hy
        by_contra! hle
        obtain ⟨hx1, _, hxb, _⟩ := hfacts x hx
        obtain ⟨hy1, _, _, _⟩ := hfacts y hy
        have n1 : (Θ x : K) ≠ 0 := by simpa using (hΘ x (hV12 hx1)).1
        have n2 : (Θ' x : K) ≠ 0 := by simpa using (hΘ' x hx1).1
        have n3 : (Θ y : K) ≠ 0 := by simpa using (hΘ y (hV12 hy1)).1
        have hu1 : ((x : K) + (z : K)) ≠ 0 := by
          have := hne z hna x (hV2 x (hV1 (hV12 hx1)))
          intro h; apply this; apply RingOfIntegers.ext; simpa using h
        have hu2 : ((x : K) + (z' : K)) ≠ 0 := by
          have := hne z' hnb x (hV2 x (hV1 (hV12 hx1)))
          intro h; apply this; apply RingOfIntegers.ext; simpa using h
        have e1 := congrArg (fun k : 𝓞 K => (k : K)) (hΘ3 x (hV12 hx1) y (hV12 hy1))
        have e2 := congrArg (fun k : 𝓞 K => (k : K)) (hΘ3' x hx1 y hy1)
        simp only [map_mul, map_add, map_pow, map_natCast] at e1 e2
        refine far z z' hzzK hna hnb (fun q => (q : K) + z) (fun q => (q : K) + z') (fun _ => rfl) (fun _ => rfl) x y hxb hle hu1 hu2 t ht ht'
          ((Θ y : K) / Θ x) ((Θ' y : K) / Θ' x) (div_ne_zero n3 n1) ?_ ?_ ?_
        · rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 3 n1)]
          linear_combination e1
        · rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 3 n2)]
          linear_combination e2
        · intro σ
          have h := hggs x hx y hy σ
          have m1 := nzK _ (hΘ x (hV12 hx1)).1 σ
          have m2 := nzK _ (hΘ' x hx1).1 σ
          rw [map_div₀, map_div₀, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff m1 m2]
          linear_combination -h
    omega
  have h1 := Finset.card_le_mul_card_image_of_maps_to (f := w) hmaps _ fib
  exact h1.trans (Nat.mul_le_mul_left _ hcard)

lemma eval_factor {R : Type*} [CommRing R] (j : ℕ) (c : R) (hc : (cyclotomic j R).IsRoot c) (x : ℕ) :
    (x : R) - c ∣ ((eval (x : ℤ) (cyclotomic j ℤ) : ℤ) : R) := by
  have h := sub_dvd_eval_sub (x : R) c (cyclotomic j R)
  rw [hc.eq_zero, sub_zero] at h
  have e : eval (x : R) (cyclotomic j R) = ((eval (x : ℤ) (cyclotomic j ℤ) : ℤ) : R) := by
    rw [← map_cyclotomic_int j R]
    have := eval_intCast_map (Int.castRingHom R) (cyclotomic j ℤ) (x : ℤ)
    simpa using this
  rw [e] at h
  exact h

lemma smooth_aux {R : Type*} [CommRing R] (j : ℕ) (hj : 3 ≤ j) (T : Finset ℕ) (x : ℕ)
    (hV : (eval (x : ℤ) (cyclotomic j ℤ)).natAbs.primeFactors ⊆ T) (p : Ideal R) (hp : p.IsPrime)
    (hmem : ((eval (x : ℤ) (cyclotomic j ℤ) : ℤ) : R) ∈ p) : ∃ r ∈ T, r.Prime ∧ (r : R) ∈ p := by
  have hpos : 0 < eval (x : ℤ) (cyclotomic j ℤ) := cyclotomic_pos (by omega) _
  set E := eval (x : ℤ) (cyclotomic j ℤ)
  have hE : ((E.natAbs : ℕ) : R) = ((E : ℤ) : R) := by
    have : ((E.natAbs : ℕ) : ℤ) = E := Int.natAbs_of_nonneg hpos.le
    rw [← this]; simp
  rw [← hE] at hmem
  have h0 : E.natAbs ≠ 0 := by omega
  obtain ⟨r, hr, hrd, hrp⟩ := prime_in_ideal p hp _ h0 hmem
  exact ⟨r, hV (Nat.mem_primeFactors.2 ⟨hr, hrd, h0⟩), hr, hrp⟩

lemma cyc_count_aux {K : Type*} [Field K] [NumberField K] (ζ : K) (j s : ℕ) (hj : 3 ≤ j) (hζ : IsPrimitiveRoot ζ j) :
    ∃ B : ℕ, ∀ T V : Finset ℕ, T.card ≤ s →
      (∀ x ∈ V, 2 ≤ x ∧ (eval (x : ℤ) (cyclotomic j ℤ)).natAbs.primeFactors ⊆ T) → V.card ≤ B := by
  have hint : IsIntegral ℤ ζ := hζ.isIntegral (by omega)
  obtain ⟨z, hcoe⟩ : ∃ z : 𝓞 K, algebraMap (𝓞 K) K z = ζ := ⟨⟨ζ, hint⟩, rfl⟩
  have hinj : Function.Injective (algebraMap (𝓞 K) K) := RingOfIntegers.coe_injective
  have hz : IsPrimitiveRoot z j := by
    rw [← hcoe] at hζ
    exact hζ.of_map_of_injective hinj
  have hcop : Nat.Coprime (j - 1) j := by
    have h := Nat.coprime_self_sub_left (m := 1) (n := j) (by omega)
    rw [h]; exact Nat.coprime_one_left j
  have hz' : IsPrimitiveRoot (z ^ (j - 1)) j := hz.pow_of_coprime _ hcop
  haveI : NeZero ((j : ℕ) : 𝓞 K) := ⟨by exact_mod_cast (by omega : j ≠ 0)⟩
  have r1 : (cyclotomic j (𝓞 K)).IsRoot z := hz.isRoot_cyclotomic (by omega)
  have r2 : (cyclotomic j (𝓞 K)).IsRoot (z ^ (j - 1)) := hz'.isRoot_cyclotomic (by omega)
  have hzz : -z ≠ -(z ^ (j - 1)) := by
    intro h
    have h1 : z = z ^ (j - 1) := neg_injective h
    have h2 : z ^ 1 = z ^ (j - 1) := by rw [pow_one]; exact h1
    have := hz.pow_inj (by omega) (by omega) h2
    omega
  have nrm : ∀ c : 𝓞 K, c ^ j = 1 → ∀ σ : K →+* ℂ, ‖σ ((-c : 𝓞 K) : K)‖ = 1 := by
    intro c hc σ
    have hcK : (c : K) ^ j = 1 := by
      have := congrArg (algebraMap (𝓞 K) K) hc
      simpa using this
    have : ‖σ (c : K)‖ ^ j = 1 := by rw [← norm_pow, ← map_pow, hcK, map_one, norm_one]
    have h1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 this
    simpa using h1
  obtain ⟨B, hB⟩ := field_count (-z) (-(z ^ (j - 1))) hzz (nrm z hz.pow_eq_one) (nrm _ hz'.pow_eq_one) s
  refine ⟨B, fun T V hT hV => hB T V hT (fun x hx => (hV x hx).1) ?_ ?_⟩
  all_goals
    intro x hx p hp hmem
    rw [← sub_eq_add_neg] at hmem
  · exact smooth_aux j hj T x (hV x hx).2 p hp (p.mem_of_dvd (eval_factor j z r1 x) hmem)
  · exact smooth_aux j hj T x (hV x hx).2 p hp (p.mem_of_dvd (eval_factor j _ r2 x) hmem)

lemma cyc_count (j s : ℕ) (hj : 3 ≤ j) :
    ∃ B : ℕ, ∀ T V : Finset ℕ, T.card ≤ s →
      (∀ x ∈ V, 2 ≤ x ∧ (eval (x : ℤ) (cyclotomic j ℤ)).natAbs.primeFactors ⊆ T) → V.card ≤ B := by
  haveI : NeZero j := ⟨by omega⟩
  haveI : NeZero ((j : ℕ) : ℚ) := ⟨by exact_mod_cast (by omega : j ≠ 0)⟩
  haveI : IsCyclotomicExtension {j} ℚ (CyclotomicField j ℚ) := CyclotomicField.isCyclotomicExtension j ℚ
  haveI : NumberField (CyclotomicField j ℚ) := IsCyclotomicExtension.numberField {j} ℚ _
  exact cyc_count_aux _ j s hj (IsCyclotomicExtension.zeta_spec j ℚ (CyclotomicField j ℚ))

end OMA.Smooth

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H1_R2.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H1_R2.H2
  intro M s
  have h : ∀ j : ℕ, ∃ B : ℕ, j < 3 ∨ ∀ T V : Finset ℕ, T.card ≤ s →
      (∀ x ∈ V, 2 ≤ x ∧ (eval (x : ℤ) (cyclotomic j ℤ)).natAbs.primeFactors ⊆ T) → V.card ≤ B := by
    intro j
    by_cases hj : 3 ≤ j
    · obtain ⟨B, hB⟩ := OMA.Smooth.cyc_count j s hj
      exact ⟨B, Or.inr hB⟩
    · exact ⟨0, Or.inl (by omega)⟩
  choose B hB using h
  refine ⟨∑ j ∈ range (M + 1), B j, fun j hj hjM _ T V hT hV => ?_⟩
  have h1 := (hB j).resolve_left (by omega) T V hT hV
  exact h1.trans (Finset.single_le_sum (f := B) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega)))
