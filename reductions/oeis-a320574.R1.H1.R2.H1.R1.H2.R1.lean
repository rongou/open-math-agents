import OMAReductions.R_oeis_a320574_R1_H1_R2_H1_R1
import Mathlib

/-! Witness restrictions for row exchanges, with an extra constraint under half-turn symmetry. -/

-- Source: reductions/oeis-a320574.R1.H1.R2.H1.R1.lean
namespace OMA.R_oeis_a320574_R1_H1_R2_H1_R1_H2_R1

open OMA.S_oeis_a320574

variable {n : ℕ}

private def distSq (p : Equiv.Perm (Fin n)) (x y : Fin n) : ℤ :=
  ((x : ℤ) - y) ^ 2 + ((p x : ℤ) - p y) ^ 2

private def board (p : Equiv.Perm (Fin n)) : Finset ℤ :=
  (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2)).image
    (fun e => distSq p e.1 e.2)

private lemma flip (p : Equiv.Perm (Fin n)) (x y : Fin n) :
    distSq p x y = distSq p y x := by unfold distSq; ring

private lemma realized (p : Equiv.Perm (Fin n)) {x y : Fin n} (h : x ≠ y) :
    distSq p x y ∈ board p := by
  rcases lt_or_gt_of_ne h with hl | hg
  · exact Finset.mem_image.mpr ⟨(x,y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩, rfl⟩
  · exact Finset.mem_image.mpr ⟨(y,x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩, flip p y x⟩

private lemma twice {p : Equiv.Perm (Fin n)} (hp : p⁻¹ = p) (i : Fin n) : p (p i) = i := by
  have h : (p⁻¹) (p i) = i := p.symm_apply_apply i
  rwa [hp] at h

private lemma transpose_eq {p : Equiv.Perm (Fin n)} (hp : p⁻¹ = p) (x y : Fin n) :
    distSq p (p x) (p y) = distSq p x y := by
  unfold distSq
  rw [twice hp x, twice hp y, add_comm]

private lemma hit {p : Equiv.Perm (Fin n)} {a b x y : Fin n} (hne : x ≠ y)
    (gone : distSq p x y ∉ board (p * Equiv.swap a b)) :
    x ∈ ({a,b} : Finset (Fin n)) ∨ y ∈ ({a,b} : Finset (Fin n)) := by
  by_contra h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  obtain ⟨hx, hy⟩ := not_or.mp h
  apply gone
  have t := realized (p * Equiv.swap a b) hne
  unfold distSq at t ⊢
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne (not_or.mp hx).1 (not_or.mp hx).2,
    Equiv.swap_apply_of_ne_of_ne (not_or.mp hy).1 (not_or.mp hy).2] at t
  exact t

private def fragile (p : Equiv.Perm (Fin n)) (a b : Fin n) : Finset ℤ :=
  let s : Finset (Fin n) := {a,b}
  (board p).filter fun d => ∀ x y : Fin n, x ≠ y → distSq p x y = d →
    (x ∈ s ∨ y ∈ s) ∧ (p x ∈ s ∨ p y ∈ s)

private def passes (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ a b : Fin n, (board (p * Equiv.swap a b) \ board p).card ≤ (fragile p a b).card

private lemma bound {p : Equiv.Perm (Fin n)} (hp : p⁻¹ = p)
    (best : ∀ q : Equiv.Perm (Fin n), numD n q ≤ numD n p) : passes p := by
  intro a b
  let q := p * Equiv.swap a b
  have hq : (board q).card ≤ (board p).card := best q
  refine (Finset.card_sdiff_le_card_sdiff_iff.mpr hq).trans (Finset.card_le_card ?_)
  intro d hd
  obtain ⟨old, gone⟩ := Finset.mem_sdiff.mp hd
  refine Finset.mem_filter.mpr ⟨old, ?_⟩
  intro x y hxy he
  have hn : distSq p x y ∉ board (p * Equiv.swap a b) := by rw [he]; exact gone
  refine ⟨hit hxy hn, hit (p := p) (a := a) (b := b) (p.injective.ne hxy) ?_⟩
  rw [transpose_eq hp]
  exact hn

private lemma rotated {p : Equiv.Perm (Fin n)} (hr : ∀ i, p (Fin.rev i) = Fin.rev (p i))
    (x y : Fin n) : distSq p (Fin.rev x) (Fin.rev y) = distSq p x y := by
  have diff (i j : Fin n) : ((Fin.rev i : Fin n) : ℤ) - Fin.rev j = (j : ℤ) - i := by
    simp only [Fin.val_rev]
    omega
  unfold distSq
  rw [hr x, hr y, diff x y, diff (p x) (p y)]
  ring

private def closedUnderSwaps (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ a b : Fin n, (∀ i ∈ ({a,b} : Finset (Fin n)),
    p i ∉ ({a,b} : Finset (Fin n)) ∧ Fin.rev i ∉ ({a,b} : Finset (Fin n)) ∧
      Fin.rev (p i) ∉ ({a,b} : Finset (Fin n))) →
    board (p * Equiv.swap a b) ⊆ board p

private lemma closure {p : Equiv.Perm (Fin n)} (hp : p⁻¹ = p)
    (hr : ∀ i, p (Fin.rev i) = Fin.rev (p i))
    (best : ∀ q : Equiv.Perm (Fin n), numD n q ≤ numD n p) : closedUnderSwaps p := by
  intro a b off
  let q := p * Equiv.swap a b
  have keep : board p ⊆ board q := by
    intro d hd
    obtain ⟨⟨x,y⟩, he, rfl⟩ := Finset.mem_image.mp hd
    have hxy : x < y := (Finset.mem_filter.mp he).2
    change distSq p x y ∈ board (p * Equiv.swap a b)
    by_contra gone
    have h₁ := hit hxy.ne gone
    have h₂ := hit (p := p) (a := a) (b := b) (p.injective.ne hxy.ne)
      (by rw [transpose_eq hp]; exact gone)
    have h₃ := hit (p := p) (a := a) (b := b) (Fin.rev_injective.ne (p.injective.ne hxy.ne))
      (by rw [rotated hr, transpose_eq hp]; exact gone)
    rcases h₁ with hx | hy
    · have hpy := h₂.resolve_left (off x hx).1
      exact (off _ hpy).2.1 (h₃.resolve_left (off x hx).2.2)
    · have hpx := h₂.resolve_right (off y hy).1
      exact (off _ hpx).2.1 (h₃.resolve_right (off y hy).2.2)
  have hq : (board q).card ≤ (board p).card := best q
  exact (Finset.eq_of_subset_of_card_le keep hq).symm.subset

/-- Without half-turn symmetry, search only boards satisfying the witness budgets. -/
def H1 : Prop := ∀ n : ℕ, 130 < n → n ≤ 1095 →
  ∀ p : Equiv.Perm (Fin n), p⁻¹ = p → passes p →
    (∃ i, p (Fin.rev i) ≠ Fin.rev (p i)) →
    ∃ q : Equiv.Perm (Fin n), numD n p < numD n q

/-- With half-turn symmetry, separated swaps must preserve every distance. -/
def H2 : Prop := ∀ n : ℕ, 130 < n → n ≤ 1095 →
  ∀ p : Equiv.Perm (Fin n), p⁻¹ = p → passes p →
    (∀ i, p (Fin.rev i) = Fin.rev (p i)) → closedUnderSwaps p →
    ∃ q : Equiv.Perm (Fin n), numD n p < numD n q

theorem main : H1 → H2 → OMA.R_oeis_a320574_R1_H1_R2_H1_R1.H2 := by
  intro plain symmetric n lo hi p hp
  by_contra no
  have best : ∀ q : Equiv.Perm (Fin n), numD n q ≤ numD n p :=
    fun q => le_of_not_gt fun h => no ⟨q, h⟩
  have hb := bound hp best
  by_cases hr : ∀ i, p (Fin.rev i) = Fin.rev (p i)
  · exact no (symmetric n lo hi p hp hb hr (closure hp hr best))
  · exact no (plain n lo hi p hp hb (not_forall.mp hr))

end OMA.R_oeis_a320574_R1_H1_R2_H1_R1_H2_R1
