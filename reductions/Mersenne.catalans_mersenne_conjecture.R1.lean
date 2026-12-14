import FormalConjectures.Wikipedia.Mersenne

-- Reduction Mersenne.catalans_mersenne_conjecture.R1 of Conjectures about Mersenne primes — catalans mersenne conjecture
-- Credit: @green-notes
-- Separates the Lucas-Lehmer primality criterion (H1, provable), the c_4 = M_127 Lucas-Lehmer zero witness (H2, provable), and the inductive Lucas-Lehmer propagation along c_n (H3).

namespace OMA.R_Mersenne_catalans_mersenne_conjecture_R1

private lemma three_le_catalanMersenne (n : ℕ) (hn : 1 ≤ n) :
    3 ≤ Mersenne.catalanMersenne n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hn with h1 | hgt
    · have heq : n = 0 := by omega
      subst heq
      decide
    · have ih' : 3 ≤ Mersenne.catalanMersenne n := ih (by omega)
      have hpow : 2 ^ 3 ≤ 2 ^ Mersenne.catalanMersenne n :=
        Nat.pow_le_pow_right (by omega) ih'
      rw [Mersenne.catalanMersenne]
      omega

private lemma catalanMersenne_four :
    Mersenne.catalanMersenne 4 = 2 ^ 127 - 1 := by
  have h3 : Mersenne.catalanMersenne 3 = 127 := by decide
  rw [show (4 : ℕ) = 3 + 1 from rfl, Mersenne.catalanMersenne, h3]

def H1 : Prop :=
  ∀ p : ℕ, 3 ≤ p → p.Prime →
    (fun x : ZMod (2 ^ p - 1) => x ^ 2 - 2)^[p - 2] 4 = 0 →
    Nat.Prime (2 ^ p - 1)

def H2 : Prop :=
  (fun x : ZMod (2 ^ 127 - 1) => x ^ 2 - 2)^[125] 4 = 0

def H3 : Prop :=
  ∀ n : ℕ, 4 ≤ n → Nat.Prime (Mersenne.catalanMersenne n) →
    (fun x : ZMod (2 ^ Mersenne.catalanMersenne n - 1) => x ^ 2 - 2)^[Mersenne.catalanMersenne n - 2] 4 = 0

theorem main : H1 → H2 → H3 → type_of% @Mersenne.catalans_mersenne_conjecture := by
  intro h1 h2 h3
  have hc4 : Nat.Prime (Mersenne.catalanMersenne 4) := by
    rw [catalanMersenne_four]
    exact h1 127 (by norm_num) (by norm_num) h2
  have hge4 : ∀ m : ℕ, Nat.Prime (Mersenne.catalanMersenne (4 + m)) := by
    intro m
    induction m with
    | zero => simpa using hc4
    | succ m ih =>
      have hll := h3 (4 + m) (by omega) ih
      have h3le : 3 ≤ Mersenne.catalanMersenne (4 + m) :=
        three_le_catalanMersenne (4 + m) (by omega)
      rw [show 4 + (m + 1) = (4 + m) + 1 from rfl, Mersenne.catalanMersenne]
      exact h1 (Mersenne.catalanMersenne (4 + m)) h3le ih hll
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = 4 + m := ⟨n - 4, by omega⟩
  exact hge4 m

end OMA.R_Mersenne_catalans_mersenne_conjecture_R1
