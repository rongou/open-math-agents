import Mathlib

/-!
# Word counts at the mixing time of a finite Cayley walk

Mark S asks whether total-variation mixing makes almost all word counts close
to uniform, and whether there must be many half-deficient positions before mixing.
Moves are chosen independently and uniformly from the finite generating set.
An exact-length density is the word count divided by the uniform share of all
words of that length. For words of lengths 0 through n the total is instead
the sum of the powers of the number of moves. Variation is half the mean
absolute relative error. A bad endpoint has relative error at least eta,
and a low endpoint has relative density at most one minus eta.

The theorem gives quantitative exceptional fractions, the cumulative-length
bound, and the corresponding conclusions on both sides of a total-variation
cutoff. The walk on the cyclic group of order 19 has 18 distinct moves.
Its mixing time at tolerance one in a billion is eight, yet at time seven
every endpoint exceeds half its uniform share. The cumulative/exact-length
normalization ratio at every endpoint tends to 18/17.

The block bound gives a coarse numerical application to the standard cube's
parameters. Its hypotheses explicitly list the size of the group, the number
of moves, diameter bound, two-step return, and two-move spelling of every move.
Under those hypotheses there is a fixed time N at which every position exceeds
half its uniform exact-length count. For every sufficiently small positive
tolerance the mixing time lies strictly later. The same inequality holds
for the cumulative counts with the denominator used in the original question.
The proof uses the prime 5 in the group order to rule out exact uniformity
at every finite time.

Source: https://mathoverflow.net/questions/326148
-/

open Filter
open scoped BigOperators Classical Topology
noncomputable section
namespace OMA.S_mo_326148

def mean {G : Type*} [Fintype G] (f : G → ℝ) : ℝ := (∑ x, f x) / Fintype.card G

def variation {G : Type*} [Fintype G] (r : G → ℝ) : ℝ :=
  mean (fun x => |r x - 1|) / 2

def fraction {G : Type*} [Fintype G] (P : G → Prop) : ℝ :=
  mean (fun x => if P x then 1 else 0)

def bad {G : Type*} [Fintype G] (r : G → ℝ) (η : ℝ) : ℝ :=
  fraction (fun x => η ≤ |r x - 1|)

def low {G : Type*} [Fintype G] (r : G → ℝ) (η : ℝ) : ℝ :=
  fraction (fun x => r x ≤ 1 - η)

def endpoint {G : Type*} [Group G] (S : Finset G) : (n : ℕ) → (Fin n → ↥S) → G
  | 0, _ => 1
  | n+1, w => (w 0).val * endpoint S n (Fin.tail w)

def words {G : Type*} [Group G] (S : Finset G) (n : ℕ) (g : G) : ℕ :=
  (Finset.univ.filter fun w : Fin n → ↥S => endpoint S n w = g).card

def volume (d n : ℕ) : ℕ := ∑ t ∈ Finset.range (n+1), d^t

def through {G : Type*} [Group G] (S : Finset G) (n : ℕ) (g : G) : ℕ :=
  ∑ t ∈ Finset.range (n+1), words S t g

def exactDensity {G : Type*} [Fintype G] [Group G] (S : Finset G) (n : ℕ) (g : G) : ℝ :=
  (Fintype.card G : ℝ) * words S n g / (S.card : ℝ)^n

def throughDensity {G : Type*} [Fintype G] [Group G] (S : Finset G) (n : ℕ) (g : G) : ℝ :=
  (Fintype.card G : ℝ) * through S n g / volume S.card n

def mixesAt {G : Type*} [Fintype G] [Group G] (S : Finset G) (ε : ℝ) (m : ℕ) : Prop :=
  variation (exactDensity S m) ≤ ε ∧ ∀ t < m, ε < variation (exactDensity S t)

abbrev C19 := Multiplicative (ZMod 19)

def allMoves : Finset C19 := Finset.univ.erase 1

theorem main :
    (∀ (G : Type) [Fintype G] [Group G] (S : Finset G), S.Nonempty →
      (∀ n g, words S (n+1) g = ∑ s : ↥S, words S n (s.val⁻¹*g)) ∧
      (∀ n, (∑ g, words S n g) = S.card^n ∧ (∑ g, through S n g) = volume S.card n) ∧
      (∀ (n : ℕ) (η : ℝ), 0 < η → η < 1 →
        let r := exactDensity S n
        η * bad r η ≤ 2 * variation r ∧ η * low r η ≤ variation r ∧
        variation r ≤ η + (1-η) * low r η) ∧
      (∀ (m n : ℕ) (ε η : ℝ), mixesAt S ε m → m≤n → 0 < η → η < 1 →
        η * bad (exactDensity S n) η ≤ 2*ε ∧
        η * bad (throughDensity S n) η ≤ 2*(ε +
          (∑ i ∈ Finset.range m,(S.card:ℝ)^i)/volume S.card n)) ∧
      (∀ (L k : ℕ), (∀g,0 < words S L g) → variation (exactDensity S (L*k)) ≤
        (1-(Fintype.card G:ℝ)/(S.card:ℝ)^L)^k) ∧
      (Fintype.card G = 43252003274489856000 → S.card=18 →
        (∀g, ∃k≤20, 0 < words S k g) → 0 < words S 2 1 → (∀s : ↥S, 0 < words S 2 s.val) →
        variation (exactDensity S 124000000) ≤ 1/10^9 ∧
    (∃ N : ℕ, (∀ g, 1/2 < exactDensity S N g ∧
      (18:ℝ)^N / (2 * Fintype.card G) < through S N g) ∧
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∃ m, N < m ∧ mixesAt S ε m))) ∧
    (allMoves.card=18 ∧ mixesAt allMoves (1/10^9) 8 ∧
      (∀ n, variation (exactDensity allMoves n) = (18/19:ℝ)*(1/18:ℝ)^n) ∧
      (∀g : C19, 1/2 < exactDensity allMoves 7 g ∧ 1/2 < throughDensity allMoves 7 g ∧
        (18:ℝ)^7/(2*19) < through allMoves 7 g) ∧
      (∀g : C19, Tendsto (fun n : ℕ => 19*(through allMoves n g : ℝ)/(18:ℝ)^n)
        atTop (𝓝 (18/17)))) ∧
    (∀ (G : ℕ → Type) [∀ j,Fintype (G j)] [∀ j,Nonempty (G j)]
      (r : (j : ℕ) → G j → ℝ), (∀j x, 0≤r j x) → (∀ j,mean (r j)=1) →
      ∀ η : ℝ, 0 < η → η < 1 →
        (Tendsto (fun j => variation (r j)) atTop (𝓝 0) →
          Tendsto (fun j => bad (r j) η) atTop (𝓝 0)) ∧
        (Tendsto (fun j => variation (r j)) atTop (𝓝 1) →
          Tendsto (fun j => low (r j) η) atTop (𝓝 1))) := by
  sorry

end OMA.S_mo_326148
