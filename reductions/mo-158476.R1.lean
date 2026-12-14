import OMAStatements.S_mo_158476
import Mathlib

/-!
# Two arithmetic tests for an abelian normal Sylow subgroup

If a prime occurs only once or twice in the order, its Sylow subgroups are
abelian. The ordinary Sylow count can force uniqueness. A different test uses
fixed-point congruences in both directions to force centrality. This leaves
the orders where both tests fail for every prime of multiplicity one or two.

Credit: @saphitv
-/

namespace OMA.R_mo_158476_R1

/-- The remaining orders have a possible nontrivial Sylow count and a power
residue collision for each prime occurring at most twice. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 13 < p → p ≠ 239 →
    let n := (p^2+1)/2
    (∀ q : ℕ, q.Prime → q ∣ n → n.factorization q ≤ 2 →
      (∃ k : ℕ, k ∣ n / q^(n.factorization q) ∧ Nat.ModEq q k 1 ∧ k ≠ 1) ∧
      ¬ (∀ r : ℕ, r.Prime → r ∣ n → r ≠ q →
          (∀ a b : ℕ, r^a ∣ n → b < a → r^b % q ≠ r^a % q) ∧
          (∀ a b : ℕ, q^a ∣ n → b < a → q^b % r ≠ q^a % r))) →
    ∀ (G : Type) [Group G], Nat.card G = n →
      ∃ q : ℕ, q.Prime ∧ ∃ P : Sylow q G,
      (P : Subgroup G) ≠ ⊥ ∧ (P : Subgroup G).Normal ∧
        ∀ x ∈ (P : Subgroup G), ∀ y ∈ (P : Subgroup G), x * y = y * x

/-- A two-sided power-residue test forces every Sylow subgroup of order
q or q² into the center of any finite group of that order. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (n q : ℕ), q.Prime →
    ∀ P : Sylow q G, Nat.card G = n → (Nat.card P = q ∨ Nat.card P = q^2) →
      (∀ r : ℕ, r.Prime → r ∣ n → r ≠ q →
          (∀ a b : ℕ, r^a ∣ n → b < a → r^b % q ≠ r^a % q) ∧
          (∀ a b : ℕ, q^a ∣ n → b < a → q^b % r ≠ q^a % r)) → (P : Subgroup G) ≤ Subgroup.center G

theorem main : H1 → H2 → type_of% @OMA.S_mo_158476.main := by
  intro residual central p hp h13 h239 G inst hG
  let n := (p^2+1)/2
  have hn : 0 < n := by dsimp [n]; have := Nat.pow_le_pow_left (by omega : 14 ≤ p) 2; omega
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact hn.ne')
  by_contra no_sylow
  apply no_sylow
  apply residual p hp h13 h239 _ G hG
  intro q hq hd he
  change n.factorization q ≤ 2 at he
  have : Fact q.Prime := ⟨hq⟩
  let P : Sylow q G := default
  have hdG : q ∣ Nat.card G := hG ▸ hd
  have hcard : Nat.card P = q^(n.factorization q) := by rw [P.card_eq_multiplicity, hG]
  have epos : 1 ≤ n.factorization q := by
    apply (hq.pow_dvd_iff_le_factorization hn.ne').mp
    simpa using hd
  have hs : Nat.card P = q ∨ Nat.card P = q^2 := by
    rcases (by omega : n.factorization q = 1 ∨ n.factorization q = 2) with h | h
    · exact Or.inl (by simpa [h] using hcard)
    · exact Or.inr (by simpa [h] using hcard)
  have hab : IsMulCommutative P := hs.elim
    (fun h => (isCyclic_of_prime_card h).isMulCommutative)
    (fun h => IsPGroup.isMulCommutative_of_card_eq_prime_sq h)
  have nonnormal : ¬ (P : Subgroup G).Normal := by
    intro normal
    exact no_sylow ⟨q,hq,P,P.ne_bot_of_dvd_card hdG,normal,fun x hx y hy =>
      congrArg Subtype.val (hab.is_comm.comm (⟨x,hx⟩ : P) (⟨y,hy⟩ : P))⟩
  constructor
  · refine ⟨Nat.card (Sylow q G), ?_, card_sylow_modEq_one q G, ?_⟩
    · have heq : n / q^(n.factorization q) = (P : Subgroup G).index := by
        rw [← hcard, show n = Nat.card G from hG.symm, ← (P : Subgroup G).index_mul_card]
        exact Nat.mul_div_cancel _ Nat.card_pos
      rw [heq]
      exact P.card_dvd_index
    · intro hone
      have : Subsingleton (Sylow q G) := (Nat.card_eq_one_iff_unique.mp hone).1
      exact nonnormal (Sylow.normal_of_subsingleton P)
  · intro tests
    have hc := central G n q hq P hG hs tests
    apply nonnormal
    constructor
    intro x hx g
    rwa [Subgroup.mem_center_iff.mp (hc hx) g, mul_inv_cancel_right]

end OMA.R_mo_158476_R1
