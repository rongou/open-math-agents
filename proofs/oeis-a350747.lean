import OMAStatements.S_oeis_a350747

/-!
Wolfdieter Lang's eventual-periodicity question, https://oeis.org/A350747.
The factor-list estimates below are adapted from the first proof of A349824
(PR #37020) and their application to A350747 (PR #56744).
Here the forward-invariant intervals are classified directly.
-/

namespace FactorOrbit
open OMA.S_oeis_a350747

lemma f_of_factorization (l : List ℕ) (hp : ∀ p ∈ l, p.Prime) :
    f l.prod = l.length * l.sum := by
  have h := Nat.primeFactorsList_unique rfl hp
  exact congrArg₂ (· * ·) h.length_eq.symm h.sum_eq.symm

lemma prime_fixed (p : ℕ) (hp : p.Prime) : f p = p := by
  simp [f, Nat.primeFactorsList_prime hp]

/-- Write each factor as 2 plus its excess. Keeping the constant and linear
terms of the expanded product gives a lower bound in terms of the total excess. -/
lemma product_bound (l : List ℕ) (hp : ∀ p ∈ l, 2 ≤ p) :
    ∃ s, l.sum = 2*l.length+s ∧ 2^l.length*(2+s) ≤ 2*l.prod := by
  induction l with
  | nil => exact ⟨0, rfl, by decide⟩
  | cons p l ih =>
    obtain ⟨s,hs,hl⟩ := ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
    obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (hp p List.mem_cons_self)
    refine ⟨q+s, ?_, ?_⟩
    · simp only [List.sum_cons, List.length_cons, hs]; omega
    · simp only [List.prod_cons, List.length_cons, pow_succ]
      nlinarith only [Nat.mul_le_mul_left (2+q) hl, Nat.zero_le (2^l.length*q*s)]

lemma contract_list (l : List ℕ) (hp : ∀ p ∈ l, 2 ≤ p)
    (hk : 3 ≤ l.length) (hn : 256 ≤ l.prod) : l.length*l.sum ≤ l.prod := by
  obtain ⟨s,hs,hl⟩ := product_bound l hp
  rw [hs]
  by_cases h : l.length < 7
  · interval_cases e : l.length <;> norm_num [e] at hl ⊢ <;> omega
  have expBound (k : ℕ) (h : 7 ≤ k) : 2*k*k ≤ 2^k := by
    induction k, h using Nat.le_induction with
    | base => decide
    | succ k h ih => rw [pow_succ]; nlinarith
  have he := expBound l.length (by omega)
  have ha : 2*l.length ≤ 2^l.length :=
    (Nat.le_mul_of_pos_right _ (by omega : 0 < l.length)).trans he
  nlinarith only [hl, he, Nat.mul_le_mul_right s ha]

lemma contract_or_twice_prime (n : ℕ) (hn : 256 ≤ n) (hnp : ¬ n.Prime) :
    f n ≤ n ∨ ∃ p, p.Prime ∧ n = 2 * p := by
  have hprod := Nat.prod_primeFactorsList (show n ≠ 0 by omega)
  have hp : ∀ p ∈ n.primeFactorsList, p.Prime :=
    fun p h => Nat.prime_of_mem_primeFactorsList h
  have ha : f n = n.primeFactorsList.length * n.primeFactorsList.sum := rfl
  generalize he : n.primeFactorsList = l at hprod hp ha
  cases l with
  | nil => simp at hprod; omega
  | cons p l =>
    have hpp : p.Prime := hp p (by simp)
    cases l with
    | nil =>
      simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
      exact False.elim (hnp (hprod ▸ hpp))
    | cons q l =>
      have hqp : q.Prime := hp q (by simp)
      cases l with
      | nil =>
        simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
        by_cases hpe : p = 2
        · exact Or.inr ⟨q, hqp, by simpa [hpe] using hprod.symm⟩
        by_cases hqe : q = 2
        · exact Or.inr ⟨p, hpp, by simpa [hqe, mul_comm] using hprod.symm⟩
        have hp3 : 3 ≤ p := by have := hpp.two_le; omega
        have hq3 : 3 ≤ q := by have := hqp.two_le; omega
        have hs : 3 * (p + q) ≤ p * q + 9 := by
          obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hp3
          obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hq3
          nlinarith [Nat.zero_le (r * s)]
        left
        simp only [List.length_cons, List.length_nil, List.sum_cons, List.sum_nil] at ha
        nlinarith
      | cons r l =>
        left
        have hb := contract_list (p :: q :: r :: l)
          (fun x hx => (hp x hx).two_le) (by simp) (by omega)
        rw [ha, ← hprod]
        exact hb

lemma twice_prime (p : ℕ) (hp : p.Prime) : f (2 * p) = 2 * (p + 2) := by
  have h := f_of_factorization [2, p] (by simp [hp, Nat.prime_two])
  simpa [add_comm] using h


/-- Above 72 the only possible upward jump starts at twice a prime. -/
theorem growth (n : ℕ) : f n ≤ max 72 n ∨ ∃ p, p.Prime ∧ n = 2*p := by
  by_cases hn : n < 256
  · have small : ∀ i : Fin 256, f i ≤ max 72 i.val ∨
        ((i.val / 2).Prime ∧ i.val = 2*(i.val / 2)) := by decide +kernel
    rcases small ⟨n,hn⟩ with h | h
    · exact Or.inl h
    · exact Or.inr ⟨_,h⟩
  by_cases hp : n.Prime
  · exact Or.inl (by rw [prime_fixed n hp]; exact le_max_right _ _)
  rcases contract_or_twice_prime n (by omega) hp with h | h
  · exact Or.inl (by omega)
  · exact Or.inr h

def ClosedAt (b : ℕ) : Prop := ∀ n ≤ b, f n ≤ b

/-- Among the last four integers, only the one congruent to 2 modulo 4
can be twice an odd prime. Its half determines whether an orbit escapes. -/
theorem large_iff (b : ℕ) (hb : 72 ≤ b) :
    ClosedAt b ↔ ¬ (2*((b-2)/4)+1).Prime := by
  constructor
  · intro h hp
    have hu := h _ (show 2*(2*((b-2)/4)+1) ≤ b by omega)
    rw [twice_prime _ hp] at hu
    omega
  · intro hc n hn
    rcases growth n with h | ⟨p, hp, rfl⟩
    · omega
    rw [twice_prime _ hp]
    by_contra! h
    obtain ⟨m,hm⟩ := hp.odd_of_ne_two (by omega)
    exact hc ((show p = 2*((b-2)/4)+1 by omega) ▸ hp)

/-- Classification of all finite forward-invariant initial intervals. -/
theorem invariant_iff (b : ℕ) : ClosedAt b ↔
    b ≤ 3 ∨ (55 ≤ b ∧ b ≤ 57) ∨ (72 ≤ b ∧ ¬ (2*((b-2)/4)+1).Prime) := by
  by_cases hb : 72 ≤ b
  · rw [large_iff b hb]
    simp [hb, show ¬ b ≤ 3 by omega, show ¬ b ≤ 57 by omega]
  have small : ∀ u : Fin 72, (∀ v : Fin 72, v.val ≤ u.val → f v ≤ u.val) ↔
      u.val ≤ 3 ∨ (55 ≤ u.val ∧ u.val ≤ 57) := by decide +kernel
  have convert : ClosedAt b ↔ ∀ v : Fin 72, v.val ≤ b → f v ≤ b :=
    ⟨fun h v => h v.val, fun h n hn => h ⟨n,by omega⟩ hn⟩
  simpa only [hb, false_and, or_false, convert] using small ⟨b,by omega⟩

theorem closed_interval (k : ℕ) (hk : 6 ≤ k) : ClosedAt (12*k+6) := by
  apply (large_iff _ (by omega)).mpr
  rw [show 2*((12*k+6-2)/4)+1 = 6*k+3 by omega]
  intro hp
  have hd : 3 ∣ 6*k+3 := ⟨2*k+1, by omega⟩
  have := (hp.dvd_iff_eq (by decide : 3 ≠ 1)).mp hd
  omega

end FactorOrbit

open OMA.S_oeis_a350747 in
theorem OMA.solution : type_of% @OMA.S_oeis_a350747.main := by
  intro n
  let k := max 6 ((n+5)/12)
  have hk : 6 ≤ k := le_max_left _ _
  have h0 : n ≤ 12*k+6 := by dsimp [k]; omega
  have orbit (i : ℕ) : f^[i] n ∈ Set.Iic (12*k+6) := by
    induction i with
    | zero => exact h0
    | succ i ih => rw [Function.iterate_succ_apply']; exact FactorOrbit.closed_interval k hk _ ih
  obtain ⟨i,j,hij,he⟩ := (Set.finite_Iic _).exists_lt_map_eq_of_forall_mem orbit
  exact ⟨i,j-i,by omega,by simpa only [Nat.add_sub_of_le hij.le] using he.symm⟩
