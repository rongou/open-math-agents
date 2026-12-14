import OMAReductions.R_TwinPrimes_twin_primes_R3
import Mathlib

-- Credit: @mattdax

/-
# A fixed roughness threshold and a count of two- and three-factor shifts

In the window x < p ≤ 2x, keep p+2 squarefree with all prime factors
above x^(1/7), dropping the last two positions. H1 compares this set
to the moving tenth-root candidates using a linear sieve. H2 bounds
a reciprocal sum over ordinary integers. H3 switches from shifts with
at least four factors to multipliers left by marking one prime factor.
Their combined contribution is at most 1.02629 x/(log x)^2.

H4 is the open estimate. It counts just the shifts that are products
of two or three distinct primes. The proof uses no Möbius cancellation
hypothesis. The local comparison sums to the required global one by
halving, using the even upper endpoint to avoid a boundary loss.
-/
namespace OMA.R_TwinPrimes_twin_primes_R3_H2_R2
open Finset Filter ArithmeticFunction
open scoped Classical

/-- Linear sieve comparison at exponents 1/7 and 1/10. -/
def H1 : Prop :=
  ∀ᶠ x : ℕ in atTop,
    let A := (Ioc x (2*x)).filter (fun p : ℕ => decide (p.Prime ∧ ∀ d : Fin (p+3),
      2 ≤ d.val → d.val^10 ≤ p+2 → ¬ d.val ∣ p+2) = true)
    let B := (Ioc x (2*x)).filter (fun p =>
      p+2 ≤ 2*x ∧ p.Prime ∧ Squarefree (p+2) ∧ x < (p+2).minFac^7)
    4.817*x + A.card*Real.log x^2/10000 ≤ B.card*Real.log x^2

/-- Reciprocal mass of the rough multipliers with at least three factors. -/
def H2 : Prop :=
  ∀ᶠ x : ℕ in atTop,
    let z := ⌊Real.exp ((1/7:ℝ)*Real.log x)⌋₊
    let M := (Ioc 1 (2*x)).filter (fun m =>
      z < m.minFac ∧ m*z ≤ 2*x ∧ 3 ≤ cardFactors m)
    (∑ m ∈ M, 1/(m:ℝ)) ≤ 0.194

/-- Upper sieve for shifts with at least four factors. -/
def H3 : Prop :=
  ∀ᶠ x : ℕ in atTop,
    let B := (Ioc x (2*x)).filter (fun p =>
      p+2 ≤ 2*x ∧ p.Prime ∧ Squarefree (p+2) ∧ x < (p+2).minFac^7)
    let D := B.filter (fun p => 4 ≤ cardFactors (p+2))
    let z := ⌊Real.exp ((1/7:ℝ)*Real.log x)⌋₊
    let M := (Ioc 1 (2*x)).filter (fun m =>
      z < m.minFac ∧ m*z ≤ 2*x ∧ 3 ≤ cardFactors m)
    D.card*Real.log x^2 ≤ (5.285 * (∑ m ∈ M, 1/(m:ℝ)) + 0.001)*x

/-- The remaining parity estimate on two- and three-factor shifts. -/
def H4 : Prop :=
  ∀ᶠ x : ℕ in atTop,
    let B := (Ioc x (2*x)).filter (fun p =>
      p+2 ≤ 2*x ∧ p.Prime ∧ Squarefree (p+2) ∧ x < (p+2).minFac^7)
    let E := B.filter (fun p => 2 ≤ cardFactors (p+2) ∧ cardFactors (p+2) ≤ 3)
    E.card*Real.log x^2 ≤ 3.79*x

lemma partition_card {x : ℕ} {B : Finset ℕ}
    (hB : ∀ p ∈ B, p ∈ Ioc x (2*x) ∧ p.Prime) :
    B.card ≤ ((Ioc x (2*x)).filter (fun p : ℕ => decide (p.Prime ∧ (p+2).Prime) = true)).card +
      (B.filter (fun p => 4 ≤ cardFactors (p+2))).card +
      (B.filter (fun p => 2 ≤ cardFactors (p+2) ∧ cardFactors (p+2) ≤ 3)).card := by
  let T := (Ioc x (2*x)).filter (fun p : ℕ => decide (p.Prime ∧ (p+2).Prime) = true)
  let D := B.filter (fun p => 4 ≤ cardFactors (p+2))
  let E := B.filter (fun p => 2 ≤ cardFactors (p+2) ∧ cardFactors (p+2) ≤ 3)
  have hs : B ⊆ T ∪ D ∪ E := by
    intro p hp
    have hn : cardFactors (p+2) ≠ 0 := by
      rw [Ne,cardFactors_eq_zero_iff_eq_zero_or_one]
      omega
    by_cases h : cardFactors (p+2) = 1
    · have hh := hB p hp
      exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hh.1,
        decide_eq_true_eq.mpr ⟨hh.2,cardFactors_eq_one_iff_prime.mp h⟩⟩))
    by_cases h' : 4 ≤ cardFactors (p+2)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,h'⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨hp,by omega⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

lemma local_ratio (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) :
    ∀ᶠ x : ℕ in atTop,
      let A := (Ioc x (2*x)).filter (fun p : ℕ => decide (p.Prime ∧ ∀ d : Fin (p+3),
      2 ≤ d.val → d.val^10 ≤ p+2 → ¬ d.val ∣ p+2) = true)
      let T := (Ioc x (2*x)).filter (fun p : ℕ => decide (p.Prime ∧ (p+2).Prime) = true)
      A.card ≤ 10000*T.card := by
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  unfold H4 at h4
  filter_upwards [h1,h2,h3,h4,eventually_gt_atTop 1] with x ha hb hc hd hx
  let A := (Ioc x (2*x)).filter (fun p : ℕ => decide (p.Prime ∧ ∀ d : Fin (p+3),
      2 ≤ d.val → d.val^10 ≤ p+2 → ¬ d.val ∣ p+2) = true)
  let B := (Ioc x (2*x)).filter (fun p =>
      p+2 ≤ 2*x ∧ p.Prime ∧ Squarefree (p+2) ∧ x < (p+2).minFac^7)
  let T := (Ioc x (2*x)).filter (fun p : ℕ => decide (p.Prime ∧ (p+2).Prime) = true)
  let D := B.filter (fun p => 4 ≤ cardFactors (p+2))
  let E := B.filter (fun p => 2 ≤ cardFactors (p+2) ∧ cardFactors (p+2) ≤ 3)
  let z := ⌊Real.exp ((1/7:ℝ)*Real.log x)⌋₊
  let M := (Ioc 1 (2*x)).filter (fun m =>
      z < m.minFac ∧ m*z ≤ 2*x ∧ 3 ≤ cardFactors m)
  change 4.817*x + A.card*Real.log x^2/10000 ≤ B.card*Real.log x^2 at ha
  change (∑ m ∈ M, 1/(m:ℝ)) ≤ 0.194 at hb
  change D.card*Real.log x^2 ≤ (5.285 * (∑ m ∈ M, 1/(m:ℝ)) + 0.001)*x at hc
  change E.card*Real.log x^2 ≤ 3.79*x at hd
  have he : B.card ≤ T.card + D.card + E.card :=
    partition_card (x:=x) fun _ hp => ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.2.1⟩
  have he' := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he : (B.card:ℝ) ≤ ↑(T.card+D.card+E.card))
    (sq_nonneg (Real.log x))
  push_cast at he'
  have hl : 0 < Real.log x := Real.log_pos (by exact_mod_cast hx)
  change A.card ≤ 10000*T.card
  apply (Nat.cast_le (α:=ℝ)).mp
  push_cast
  apply le_of_mul_le_mul_right _ (by positivity : 0 < Real.log x ^ 2)
  linarith only [ha,hc,hd,he',Nat.cast_nonneg (α:=ℝ) x,
    mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℝ) x)]

lemma aggregate (f g : ℕ → Prop) [DecidablePred f] [DecidablePred g]
    (hg : ∀ n, g n → n.Prime)
    (h : ∀ᶠ x : ℕ in atTop, ((Ioc x (2*x)).filter f).card ≤
      10000*((Ioc x (2*x)).filter g).card) :
    ∃ C : ℕ, 0 < C ∧ ∀ X : ℕ,
      ((range X).filter f).card ≤ C*((range X).filter g).card+C := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp h
  let C := 10000 + 2*n
  refine ⟨C,by unfold C;omega,?_⟩
  intro X
  induction X using Nat.strong_induction_on with
  | h X ih =>
    by_cases hs : X ≤ C
    · exact ((card_filter_le _ _).trans (card_range X).le).trans
        (hs.trans (Nat.le_add_left _ _))
    let x := X/2
    have h₁ : n ≤ x := by unfold x C at *;omega
    have h₂ : 1 < x := by unfold x C at *;omega
    have h₃ : x+1 < X := by unfold x;omega
    have sub : (range X).filter f ⊆ (range (x+1)).filter f ∪ (Ioc x (2*x)).filter f := by
      intro p hp
      simp only [mem_filter,mem_range,mem_union,mem_Ioc] at hp ⊢
      by_cases hh : p ≤ x
      · exact Or.inl ⟨by omega,hp.2⟩
      exact Or.inr ⟨⟨by omega,by unfold x;omega⟩,hp.2⟩
    have both : ((range (x+1)).filter g).card + ((Ioc x (2*x)).filter g).card ≤
        ((range X).filter g).card := by
      have hd : Disjoint ((range (x+1)).filter g) ((Ioc x (2*x)).filter g) := by
        rw [disjoint_left]
        intro p hp ht
        have := mem_range.mp (mem_filter.mp hp).1
        have := (mem_Ioc.mp (mem_filter.mp ht).1).1
        omega
      rw [←card_union_of_disjoint hd]
      apply card_le_card
      intro p hp
      rcases mem_union.mp hp with hp|hp
      · exact mem_filter.mpr ⟨mem_range.mpr
          ((mem_range.mp (mem_filter.mp hp).1).trans h₃),(mem_filter.mp hp).2⟩
      obtain ⟨hu,hgp⟩ := mem_filter.mp hp
      have hu' := (mem_Ioc.mp hu).2
      have hne : p ≠ 2*x := by
        intro he
        have hp' := hg p hgp
        rw [he] at hp'
        exact (Nat.not_prime_mul (by decide : (2:ℕ) ≠ 1) h₂.ne') hp'
      exact mem_filter.mpr ⟨mem_range.mpr (by unfold x at *;omega),hgp⟩
    refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
    have hw := (hn _ h₁).trans (Nat.mul_le_mul_right _ (by unfold C;omega : 10000 ≤ C))
    refine (Nat.add_le_add (ih _ h₃) hw).trans ?_
    rw [add_right_comm,←Nat.mul_add]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ both) _

theorem main : H1 → H2 → H3 → H4 → OMA.R_TwinPrimes_twin_primes_R3.H2 := by
  intro h1 h2 h3 h4
  exact aggregate (fun p : ℕ => decide (p.Prime ∧ ∀ d : Fin (p+3),
      2 ≤ d.val → d.val^10 ≤ p+2 → ¬ d.val ∣ p+2) = true)
    (fun p : ℕ => decide (p.Prime ∧ (p+2).Prime) = true)
    (fun _ h => (decide_eq_true_eq.mp h).1) (local_ratio h1 h2 h3 h4)

end OMA.R_TwinPrimes_twin_primes_R3_H2_R2
