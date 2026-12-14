import OMAStatements.S_mo_121719
import Mathlib

/-!
Reduction for MathOverflow 121719 (Kourovka Notebook Problem 18.51).
Credit: @bigdegenenergy

`H1` isolates Francois Brunault's Sylow embedding theorem: every group of order `p ^ n` embeds
into a Sylow `p`-subgroup of `Equiv.Perm (Fin (p ^ n))`, which has order
`p ^ ((p ^ n - 1) / (p - 1))` by Legendre's formula. This establishes both the well-definedness
of the least admissible exponent `f_p(n) = sInf {m | Admissible p n m}` and the exponential upper
bound `f_p(n) < b ^ n` for all bases `b ≥ p` and all `n : ℕ`.

`H2` and `H3` state the complementary open asymptotic bounds: superpolynomial growth of `f_p(n)`
and subexponential upper bounds `f_p(n) < b ^ n` in the sub-Brunault regime `1 < b < p`.
-/

namespace OMA.R_mo_121719_R1

/-- Brunault's Sylow embedding bound: for every prime `p` and `n : ℕ`, there is a group of order
`p ^ ((p ^ n - 1) / (p - 1))` into which every group of order `p ^ n` embeds. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime →
    ∀ n : ℕ, OMA.S_mo_121719.Admissible p n ((p ^ n - 1) / (p - 1))

/-- Superpolynomial lower bound for the least admissible exponent `f` for each prime `p`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime →
    ∀ f : ℕ → ℕ, (∀ n : ℕ, IsLeast {m : ℕ | OMA.S_mo_121719.Admissible p n m} (f n)) →
      ∀ d : ℕ, ∃ N : ℕ, ∀ n ≥ N, n ^ d < f n

/-- Subexponential upper bound in the open regime `1 < b < p` below Brunault's base `p`. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime →
    ∀ f : ℕ → ℕ, (∀ n : ℕ, IsLeast {m : ℕ | OMA.S_mo_121719.Admissible p n m} (f n)) →
      ∀ b : ℝ, 1 < b → b < p → ∃ N : ℕ, ∀ n ≥ N, (f n : ℝ) < b ^ n

lemma exists_isLeast_admissible (h1 : H1) {p : ℕ} (hp : p.Prime) :
    ∃ f : ℕ → ℕ, ∀ n : ℕ, IsLeast {m : ℕ | OMA.S_mo_121719.Admissible p n m} (f n) := by
  refine ⟨fun n => sInf {m : ℕ | OMA.S_mo_121719.Admissible p n m}, fun n => ?_⟩
  exact ⟨Nat.sInf_mem ⟨(p ^ n - 1) / (p - 1), h1 p hp n⟩, fun m hm => Nat.sInf_le hm⟩

lemma brunault_exp_bound (h1 : H1) {p : ℕ} (hp : p.Prime) {f : ℕ → ℕ}
    (hf : ∀ n : ℕ, IsLeast {m : ℕ | OMA.S_mo_121719.Admissible p n m} (f n))
    {b : ℝ} (hb : (p : ℝ) ≤ b) :
    ∃ N : ℕ, ∀ n ≥ N, (f n : ℝ) < b ^ n := by
  refine ⟨0, fun n _ => ?_⟩
  have hle : f n ≤ (p ^ n - 1) / (p - 1) := (hf n).2 (h1 p hp n)
  have hdiv : (p ^ n - 1) / (p - 1) ≤ p ^ n - 1 := Nat.div_le_self _ _
  have hpos : 0 < p ^ n := pow_pos hp.pos n
  have hlt_nat : f n < p ^ n :=
    lt_of_le_of_lt (hle.trans hdiv) (Nat.sub_lt hpos Nat.one_pos)
  have hlt_real : (f n : ℝ) < (p : ℝ) ^ n := by
    exact_mod_cast hlt_nat
  have hpow_le : (p : ℝ) ^ n ≤ b ^ n :=
    pow_le_pow_left₀ (Nat.cast_nonneg p) hb n
  exact lt_of_lt_of_le hlt_real hpow_le

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_121719.main := by
  intro h1 h2 h3 p hp
  obtain ⟨f, hf⟩ := exists_isLeast_admissible h1 hp
  refine ⟨f, hf, h2 p hp f hf, fun b hb => ?_⟩
  rcases lt_or_ge b (p : ℝ) with hbp | hbp
  · exact h3 p hp f hf b hb hbp
  · exact brunault_exp_bound h1 hp hf hbp

end OMA.R_mo_121719_R1
