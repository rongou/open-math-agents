import OMAReductions.R_oeis_a320574_R1_H1_R2_H1_R1
import Mathlib

/-! A swap between disjoint two-cycles can lose at most three squared distances. -/

-- Source: reductions/oeis-a320574.R1.H1.R2.H1.R1.lean
namespace OMA.R_oeis_a320574_R1_H1_R2_H1_R1_H3_R1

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
    (x = a ∨ x = b) ∨ (y = a ∨ y = b) := by
  by_contra h
  obtain ⟨hx, hy⟩ := not_or.mp h
  apply gone
  have t := realized (p * Equiv.swap a b) hne
  unfold distSq at t ⊢
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne (not_or.mp hx).1 (not_or.mp hx).2,
    Equiv.swap_apply_of_ne_of_ne (not_or.mp hy).1 (not_or.mp hy).2] at t
  exact t

private lemma crossing {p : Equiv.Perm (Fin n)} (hp : p⁻¹ = p) {a b x y : Fin n}
    (off : ∀ i, i = a ∨ i = b → p i ≠ a ∧ p i ≠ b)
    (hx : x = a ∨ x = b) (hne : x ≠ y)
    (gone : distSq p x y ∉ board (p * Equiv.swap a b)) :
    distSq p x y ∈ ({distSq p a (p a), distSq p b (p b), distSq p a (p b)} : Finset ℤ) := by
  have ht := hit (p := p) (a := a) (b := b) (p.injective.ne hne)
    (by rw [transpose_eq hp]; exact gone)
  have hy := ht.resolve_left (not_or.mpr (off x hx))
  have hy' : y = p a ∨ y = p b := by
    rcases hy with h | h
    · left; rw [← h, twice hp]
    · right; rw [← h, twice hp]
  have cross : distSq p b (p a) = distSq p a (p b) := by
    calc
      _ = distSq p (p b) (p (p a)) := (transpose_eq hp b (p a)).symm
      _ = _ := by rw [twice hp, flip p (p b) a]
  rcases hx with rfl | rfl <;> rcases hy' with rfl | rfl <;> simp [cross]

private def limited (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ a b : Fin n, (∀ i, i = a ∨ i = b → p i ≠ a ∧ p i ≠ b) →
    (board (p * Equiv.swap a b) \ board p).card ≤ 3

private lemma budget {p : Equiv.Perm (Fin n)} (hp : p⁻¹ = p)
    (best : ∀ q : Equiv.Perm (Fin n), numD n q ≤ numD n p) : limited p := by
  intro a b off
  let q := p * Equiv.swap a b
  have hq : (board q).card ≤ (board p).card := best q
  have hsub : board p \ board q ⊆
      ({distSq p a (p a), distSq p b (p b), distSq p a (p b)} : Finset ℤ) := by
    intro d hd
    obtain ⟨old, gone⟩ := Finset.mem_sdiff.mp hd
    obtain ⟨⟨x,y⟩, he, rfl⟩ := Finset.mem_image.mp old
    have hxy : x < y := (Finset.mem_filter.mp he).2
    change distSq p x y ∉ board (p * Equiv.swap a b) at gone
    change distSq p x y ∈ _
    rcases hit hxy.ne gone with hx | hy
    · exact crossing hp off hx hxy.ne gone
    · rw [flip p x y] at gone ⊢
      exact crossing hp off hy hxy.ne' gone
  exact (Finset.card_sdiff_le_card_sdiff_iff.mpr hq).trans
    ((Finset.card_le_card hsub).trans Finset.card_le_three)

/-- Fixed-point boards surviving every disjoint-cycle exchange. -/
def H1 : Prop := ∀ n : ℕ, 1095 < n → n ≤ 960000000000 →
  ∀ p : Equiv.Perm (Fin n), p⁻¹ = p → limited p → (∃ i, p i = i) →
    ∃ q : Equiv.Perm (Fin n), numD n p < numD n q

/-- Perfect matchings surviving the same three-loss test. -/
def H2 : Prop := ∀ n : ℕ, 1095 < n → n ≤ 960000000000 →
  ∀ p : Equiv.Perm (Fin n), p⁻¹ = p → limited p → (∀ i, p i ≠ i) →
    ∃ q : Equiv.Perm (Fin n), numD n p < numD n q

theorem main : H1 → H2 → OMA.R_oeis_a320574_R1_H1_R2_H1_R1.H3 := by
  intro fixed matching n lo hi p hp
  by_contra no
  have best : ∀ q : Equiv.Perm (Fin n), numD n q ≤ numD n p :=
    fun q => le_of_not_gt fun h => no ⟨q, h⟩
  have hb := budget hp best
  by_cases hf : ∃ i, p i = i
  · exact no (fixed n lo hi p hp hb hf)
  · exact no (matching n lo hi p hp hb (fun i h => hf ⟨i, h⟩))

end OMA.R_oeis_a320574_R1_H1_R2_H1_R1_H3_R1
