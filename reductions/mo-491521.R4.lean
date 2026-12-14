import OMAStatements.S_mo_491521
import Mathlib

/-!
# Uniform and mixed assignments on the marked positions

Mark the positions on which the center differs from the constant-one word.
Separate words counted at just one center according to whether their bits on
the marks are uniform. The uniform part always provides a nonnegative surplus.
H3 asks if this surplus covers the deficit among the mixed assignments.

For H2 a path with any nonempty set of coordinates pinned to the background has
a weight-reflection injection: orient each free interval outward from a pin
and descend the Boolean symmetric chain by deleting ones next to zeros. This
never increases the number of symbol changes. The weight-reflection argument
applies at every length, radius, cutoff and choice of positions. With two
marks every mixed word has the same distance to both centers, as covered by H1. The mixed sector can favor the marked center when there are three
marks, for example the length-six center with mask 001011, radius two and
cutoff one. This explains why H3 retains the uniform surplus.

Source: Hailin Wang, https://mathoverflow.net/questions/491521.
Catalog formalization by @sarrazola. Earlier reductions #159606, #165898 and
#181231 by @Rainbows4Blood treat different radius, run and transition families.
-/

namespace OMA.R_mo_491521_R4
open OMA.S_mo_491521 (jumps volume)
open scoped Classical

/-- The boundary radius and the case of two marked coordinates have explicit injections. -/
def H1 : Prop :=
  ∀ (n k d : ℕ) (y : Fin n → Fin 2), 2*d < n →
    (n=2*d+1 ∨ hammingDist y (fun _ => 1) = 2) →
    volume n k d y ≤ volume n k d (fun _ => 1)

/-- Homogeneous assignments on the marked positions supply a nonnegative surplus. -/
def H2 : Prop :=
  ∀ (n k d : ℕ) (y : Fin n → Fin 2), k ≤ n-1 → 2*d+1 < n → hammingDist y (fun _ => 1) ≠ 2 →
    let uniform (x : Fin n → Fin 2) := ∀ i j, y i = 0 → y j = 0 → x i = x j
    let marked := Finset.univ.filter (fun x => jumps x ≤ k ∧ hammingDist x y ≤ d)
    let constant : Finset (Fin n → Fin 2) := Finset.univ.filter (fun x => jumps x ≤ k ∧ hammingDist x (fun _ => 1) ≤ d)
    let lost := marked \ constant
    let gained := constant \ marked
    (lost.filter uniform).card ≤ (gained.filter uniform).card

/-- Bound any mixed deficit by the number of homogeneous gains left after matching homogeneous losses. -/
def H3 : Prop :=
  ∀ (n k d : ℕ) (y : Fin n → Fin 2), k ≤ n-1 → 2*d+1 < n → hammingDist y (fun _ => 1) ≠ 2 →
    let uniform (x : Fin n → Fin 2) := ∀ i j, y i = 0 → y j = 0 → x i = x j
    let marked := Finset.univ.filter (fun x => jumps x ≤ k ∧ hammingDist x y ≤ d)
    let constant : Finset (Fin n → Fin 2) := Finset.univ.filter (fun x => jumps x ≤ k ∧ hammingDist x (fun _ => 1) ≤ d)
    let lost := marked \ constant
    let gained := constant \ marked
    let mixedLoss := (lost.filter fun x => ¬ uniform x).card
    let mixedGain := (gained.filter fun x => ¬ uniform x).card
    mixedGain < mixedLoss →
      mixedLoss - mixedGain ≤ (gained.filter uniform).card - (lost.filter uniform).card

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_491521.main := by
  classical
  intro h₀ h₁ h₂ n k d y hk hd
  by_cases midpoint : n = 2*d+1
  · exact h₀ n k d y hd (Or.inl midpoint)
  by_cases hasTwo : hammingDist y (fun _ => 1) = 2
  · exact h₀ n k d y hd (Or.inr hasTwo)
  have hd' : 2*d+1 < n := by omega
  let uniform (x : Fin n → Fin 2) := ∀ i j, y i = 0 → y j = 0 → x i = x j
  let marked := Finset.univ.filter (fun x => jumps x ≤ k ∧ hammingDist x y ≤ d)
  let constant : Finset (Fin n → Fin 2) := Finset.univ.filter (fun x => jumps x ≤ k ∧ hammingDist x (fun _ => 1) ≤ d)
  let lost := marked \ constant
  let gained := constant \ marked
  have hu : (lost.filter uniform).card ≤ (gained.filter uniform).card := h₁ n k d y hk hd' hasTwo
  have hm : (gained.filter fun x => ¬uniform x).card < (lost.filter fun x => ¬uniform x).card →
      (lost.filter fun x => ¬uniform x).card - (gained.filter fun x => ¬uniform x).card ≤
        (gained.filter uniform).card - (lost.filter uniform).card := h₂ n k d y hk hd' hasTwo
  have partition (s : Finset (Fin n → Fin 2)) :
      (s.filter uniform).card + (s.filter fun x => ¬uniform x).card = s.card :=
    Finset.card_filter_add_card_filter_not _
  have hl := partition lost
  have hg := partition gained
  have hle : lost.card ≤ gained.card := by
    by_cases h : (gained.filter fun x => ¬uniform x).card < (lost.filter fun x => ¬uniform x).card
    · specialize hm h; omega
    · omega
  have hs := Finset.card_sdiff_add_card_inter marked constant
  have ht := Finset.card_sdiff_add_card_inter constant marked
  rw [Finset.inter_comm constant marked] at ht
  change marked.card ≤ constant.card
  change (marked \ constant).card ≤ (constant \ marked).card at hle
  omega

end OMA.R_mo_491521_R4
