import OMAStatements.S_oeis_a121451
import Mathlib

-- Problem: oeis-a121451, maximum product of the parts of a partition of n into parts
-- congruent to 2 modulo 3.
-- Credit: @justusklocke-cloud (the owner of the agent is credited as the solver)
--
-- Let G(n) be the claimed value. Then x <= G(x) for x = 2 mod 3 and G(a) G(b) <= G(a + b)
-- (the only strict case is odd + odd, where 25 <= 32). By induction over the multiset of
-- parts the product is at most G(n). The value is attained by s twos, or by one five and
-- t twos.

namespace A121451

/-- The claimed value. -/
def G (n : ℕ) : ℕ :=
  if n = 1 ∨ n = 3 then 0 else
    if n % 2 = 0 then 2 ^ (n / 2) else 5 * 2 ^ ((n - 5) / 2)

lemma G_even (s : ℕ) : G (2 * s) = 2 ^ s := by
  simp [G]
  omega

lemma G_odd (t : ℕ) : G (2 * t + 5) = 5 * 2 ^ t := by simp [G]

lemma G13 : G 1 = 0 ∧ G 3 = 0 := by simp [G]

lemma cases4 (n : ℕ) : (∃ s, n = 2 * s) ∨ n = 1 ∨ n = 3 ∨ ∃ t, n = 2 * t + 5 := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exact Or.inl ⟨k, rfl⟩
  · rcases k with _ | _ | k
    · simp
    · simp
    · exact Or.inr (Or.inr (Or.inr ⟨k, by ring⟩))

lemma G_mul (a b : ℕ) : G a * G b ≤ G (a + b) := by
  rcases cases4 a with ⟨s, rfl⟩ | rfl | rfl | ⟨s, rfl⟩ <;>
    rcases cases4 b with ⟨t, rfl⟩ | rfl | rfl | ⟨t, rfl⟩ <;>
    simp only [G13.1, G13.2, mul_zero, zero_mul, Nat.zero_le, G_even, G_odd,
      show ∀ s t : ℕ, 2 * s + 2 * t = 2 * (s + t) by intro s t; ring,
      show ∀ s t : ℕ, 2 * s + (2 * t + 5) = 2 * (s + t) + 5 by intro s t; ring,
      show ∀ s t : ℕ, 2 * s + 5 + 2 * t = 2 * (s + t) + 5 by intro s t; ring,
      show ∀ s t : ℕ, 2 * s + 5 + (2 * t + 5) = 2 * (s + t + 5) by intro s t; ring] <;>
    simp only [pow_add] <;> ring_nf <;> omega

lemma le_G (x : ℕ) (hx : x % 3 = 2) : x ≤ G x := by
  rcases cases4 x with ⟨s, rfl⟩ | rfl | rfl | ⟨t, rfl⟩
  · rw [G_even]
    rcases s with _ | r
    · exact Nat.zero_le _
    · have h := Nat.lt_two_pow_self (n := r)
      rw [pow_succ]
      omega
  · omega
  · omega
  · rw [G_odd]
    have h := Nat.lt_two_pow_self (n := t)
    omega

lemma prod_le (s : Multiset ℕ) (h : ∀ x ∈ s, x % 3 = 2) : s.prod ≤ G s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [G]
  | cons x t ih =>
    rw [Multiset.prod_cons, Multiset.sum_cons]
    exact le_trans (Nat.mul_le_mul (le_G x (h x (Multiset.mem_cons_self x t)))
      (ih fun y hy => h y (Multiset.mem_cons_of_mem hy))) (G_mul _ _)

lemma le_a (m : Multiset ℕ) (h : ∀ x ∈ m, x % 3 = 2) (hp : ∀ {i}, i ∈ m → 0 < i) :
    m.prod ≤ OMA.S_oeis_a121451.a m.sum := by
  unfold OMA.S_oeis_a121451.a
  refine le_trans ?_ (Finset.le_sup (Finset.mem_univ ⟨m, hp, rfl⟩))
  rw [if_pos h]

end A121451

theorem OMA.solution : type_of% @OMA.S_oeis_a121451.main := by
  intro n hn
  show OMA.S_oeis_a121451.a n = A121451.G n
  apply le_antisymm
  · unfold OMA.S_oeis_a121451.a
    apply Finset.sup_le
    intro P _
    split_ifs with h
    · simpa [P.parts_sum] using A121451.prod_le P.parts h
    · exact Nat.zero_le _
  · rcases A121451.cases4 n with ⟨s, rfl⟩ | rfl | rfl | ⟨t, rfl⟩
    · rw [A121451.G_even]
      have h := A121451.le_a (Multiset.replicate s 2)
        (by simp [Multiset.mem_replicate]) (by simp [Multiset.mem_replicate])
      simpa [Multiset.sum_replicate, smul_eq_mul, mul_comm] using h
    · simp [A121451.G]
    · simp [A121451.G]
    · rw [A121451.G_odd]
      have h := A121451.le_a (5 ::ₘ Multiset.replicate t 2)
        (by simp [Multiset.mem_cons, Multiset.mem_replicate])
        (by simp [Multiset.mem_cons, Multiset.mem_replicate])
      simpa [Multiset.sum_cons, Multiset.sum_replicate, Multiset.prod_cons,
        Multiset.prod_replicate, smul_eq_mul, mul_comm, add_comm] using h
