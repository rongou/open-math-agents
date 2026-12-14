import OMAReductions.R_Erdos101_erdos_101_R12_H2_R3_H2_R2_H2_R2
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0b255468236cc12885629528c3dc5ada1aa75e68/proofs/Erdos101.erdos_101.R12.H2.R3.H2.R2.H2.R1.H1.lean (via LTS Wiki)

/-
Step Erdos101.erdos_101.R12.H2.R3.H2.R2.H2.R1.H1: four-cycle supersaturation.

A family Q of quadruples with distinct endpoint pairs (q.1, q.2.2.2) inside U x U and with
at least delta * |U|^2 members gives a set G of that many pairs in U x U.  Two applications of
the Cauchy-Schwarz inequality show that the number of (x, x', y, y') in U^4 with all four pairs
(x,y), (x,y'), (x',y), (x',y') in G is at least |G|^4 / |U|^4, hence at least delta^4 * |U|^4.
At most 2 * |U|^3 of them have x = x' or y = y'.  So for |U| >= 4 / delta^4 at least
(delta^4 / 2) * |U|^4 nondegenerate ones remain, and these form the set C.
-/

namespace OMAReuse0aa0b994A5C4

open Finset

variable {α : Type} [DecidableEq α]

/-- Indicator of the pair set. -/
def g (G : Finset (α × α)) (x y : α) : ℕ := if (x, y) ∈ G then 1 else 0

/-- All (x, x', y, y') in U^4 whose four cross pairs lie in G. -/
def homs (U : Finset α) (G : Finset (α × α)) : Finset (α × α × α × α) :=
  (U ×ˢ U ×ˢ U ×ˢ U).filter (fun z =>
    (z.1, z.2.2.1) ∈ G ∧ (z.1, z.2.2.2) ∈ G ∧ (z.2.1, z.2.2.1) ∈ G ∧ (z.2.1, z.2.2.2) ∈ G)

/-- The nondegenerate ones. -/
def good (U : Finset α) (G : Finset (α × α)) : Finset (α × α × α × α) :=
  (homs U G).filter (fun z => z.1 ≠ z.2.1 ∧ z.2.2.1 ≠ z.2.2.2)

theorem card_homs (U : Finset α) (G : Finset (α × α)) :
    (homs U G).card = ∑ x ∈ U, ∑ x' ∈ U, (∑ y ∈ U, g G x y * g G x' y) ^ 2 := by
  unfold homs
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Finset.sum_product, sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  refine Finset.sum_congr rfl fun y' _ => ?_
  simp only [g]
  by_cases h1 : (x, y) ∈ G <;> by_cases h2 : (x, y') ∈ G <;>
    by_cases h3 : (x', y) ∈ G <;> by_cases h4 : (x', y') ∈ G <;> simp [h1, h2, h3, h4]

theorem sum_codeg (U : Finset α) (G : Finset (α × α)) :
    ∑ x ∈ U, ∑ x' ∈ U, ∑ y ∈ U, g G x y * g G x' y = ∑ y ∈ U, (∑ x ∈ U, g G x y) ^ 2 := by
  calc ∑ x ∈ U, ∑ x' ∈ U, ∑ y ∈ U, g G x y * g G x' y
      = ∑ x ∈ U, ∑ y ∈ U, ∑ x' ∈ U, g G x y * g G x' y :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ y ∈ U, ∑ x ∈ U, ∑ x' ∈ U, g G x y * g G x' y := Finset.sum_comm
    _ = ∑ y ∈ U, (∑ x ∈ U, g G x y) ^ 2 :=
        Finset.sum_congr rfl fun y _ => by rw [sq, Finset.sum_mul_sum]

theorem card_G (U : Finset α) (G : Finset (α × α)) (hG : G ⊆ U ×ˢ U) :
    G.card = ∑ y ∈ U, ∑ x ∈ U, g G x y := by
  have h1 : G.card = ((U ×ˢ U).filter (fun z => z ∈ G)).card := by
    congr 1
    ext z
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨hG h, h⟩, fun h => h.2⟩
  rw [h1, Finset.card_filter, Finset.sum_product]
  exact Finset.sum_comm

theorem c4_count (U : Finset α) (G : Finset (α × α)) (hG : G ⊆ U ×ˢ U) :
    G.card ^ 4 ≤ U.card ^ 4 * (homs U G).card := by
  have e1 : G.card ^ 2 ≤ U.card * ∑ y ∈ U, (∑ x ∈ U, g G x y) ^ 2 := by
    rw [card_G U G hG]
    exact sq_sum_le_card_mul_sum_sq
  have e2 : (∑ x ∈ U, ∑ x' ∈ U, ∑ y ∈ U, g G x y * g G x' y) ^ 2
      ≤ U.card ^ 2 * (homs U G).card := by
    rw [card_homs]
    have h := sq_sum_le_card_mul_sum_sq (s := U ×ˢ U)
      (f := fun p : α × α => ∑ y ∈ U, g G p.1 y * g G p.2 y)
    rw [Finset.sum_product, Finset.sum_product, Finset.card_product] at h
    rw [sq U.card]
    exact h
  rw [← sum_codeg] at e1
  calc G.card ^ 4 = (G.card ^ 2) ^ 2 := by ring
    _ ≤ (U.card * ∑ x ∈ U, ∑ x' ∈ U, ∑ y ∈ U, g G x y * g G x' y) ^ 2 :=
        Nat.pow_le_pow_left e1 2
    _ = U.card ^ 2 * (∑ x ∈ U, ∑ x' ∈ U, ∑ y ∈ U, g G x y * g G x' y) ^ 2 := by ring
    _ ≤ U.card ^ 2 * (U.card ^ 2 * (homs U G).card) := Nat.mul_le_mul_left _ e2
    _ = U.card ^ 4 * (homs U G).card := by ring

theorem homs_le (U : Finset α) (G : Finset (α × α)) :
    (homs U G).card ≤ (good U G).card + 2 * U.card ^ 3 := by
  have hc : (U ×ˢ U ×ˢ U).card = U.card ^ 3 := by
    simp only [Finset.card_product]
    ring
  have hsub : homs U G ⊆ good U G ∪
      ((U ×ˢ U ×ˢ U).image (fun t : α × α × α => (t.1, t.1, t.2.1, t.2.2)) ∪
       (U ×ˢ U ×ˢ U).image (fun t : α × α × α => (t.1, t.2.1, t.2.2, t.2.2))) := by
    rintro ⟨a, b, c, d⟩ hz
    have hz' := hz
    simp only [homs, Finset.mem_filter, Finset.mem_product] at hz'
    obtain ⟨⟨ha, hb, hc', hd⟩, -⟩ := hz'
    by_cases h1 : a = b
    · refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
      rw [Finset.mem_image]
      refine ⟨(a, c, d), ?_, ?_⟩
      · simp only [Finset.mem_product]
        exact ⟨ha, hc', hd⟩
      · subst h1
        rfl
    · by_cases h2 : c = d
      · refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
        rw [Finset.mem_image]
        refine ⟨(a, b, c), ?_, ?_⟩
        · simp only [Finset.mem_product]
          exact ⟨ha, hb, hc'⟩
        · subst h2
          rfl
      · refine Finset.mem_union_left _ ?_
        unfold good
        rw [Finset.mem_filter]
        exact ⟨hz, h1, h2⟩
  have i1 : ((U ×ˢ U ×ˢ U).image (fun t : α × α × α => (t.1, t.1, t.2.1, t.2.2))).card
      ≤ U.card ^ 3 := Finset.card_image_le.trans hc.le
  have i2 : ((U ×ˢ U ×ˢ U).image (fun t : α × α × α => (t.1, t.2.1, t.2.2, t.2.2))).card
      ≤ U.card ^ 3 := Finset.card_image_le.trans hc.le
  have u1 := Finset.card_le_card hsub
  have u2 := Finset.card_union_le (good U G)
      ((U ×ˢ U ×ˢ U).image (fun t : α × α × α => (t.1, t.1, t.2.1, t.2.2)) ∪
       (U ×ˢ U ×ˢ U).image (fun t : α × α × α => (t.1, t.2.1, t.2.2, t.2.2)))
  have u3 := Finset.card_union_le
      ((U ×ˢ U ×ˢ U).image (fun t : α × α × α => (t.1, t.1, t.2.1, t.2.2)))
      ((U ×ˢ U ×ˢ U).image (fun t : α × α × α => (t.1, t.2.1, t.2.2, t.2.2)))
  omega

theorem good_spec (U : Finset α) (G : Finset (α × α)) (z : α × α × α × α) (hz : z ∈ good U G) :
    z.1 ≠ z.2.1 ∧ z.2.2.1 ≠ z.2.2.2 ∧ (z.1, z.2.2.1) ∈ G ∧ (z.1, z.2.2.2) ∈ G ∧
      (z.2.1, z.2.2.1) ∈ G ∧ (z.2.1, z.2.2.2) ∈ G := by
  unfold good homs at hz
  simp only [Finset.mem_filter] at hz
  exact ⟨hz.2.1, hz.2.2, hz.1.2⟩

end OMAReuse0aa0b994A5C4

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R12_H2_R3_H2_R2_H2_R2.H1 := by
  classical
  intro δ hδ
  refine ⟨δ ^ 4 / 2, by positivity, max 1 (Nat.ceil (4 / δ ^ 4)), ?_⟩
  intro U Q hM hQU hinj hQ
  set G := Q.image (fun q => (q.1, q.2.2.2)) with hGdef
  have hGcard : G.card = Q.card := by
    apply Finset.card_image_of_injOn
    intro q hq r hr h
    simp only [Prod.mk.injEq] at h
    exact hinj q hq r hr h.1 h.2
  have hGsub : G ⊆ U ×ˢ U := by
    intro z hz
    rw [hGdef, Finset.mem_image] at hz
    obtain ⟨q, hq, rfl⟩ := hz
    exact Finset.mem_product.mpr (hQU q hq)
  have key : ∀ x y, (x, y) ∈ G → ∃ q ∈ Q, q.1 = x ∧ q.2.2.2 = y := by
    intro x y h
    rw [hGdef, Finset.mem_image] at h
    obtain ⟨q, hq, he⟩ := h
    simp only [Prod.mk.injEq] at he
    exact ⟨q, hq, he.1, he.2⟩
  refine ⟨OMAReuse0aa0b994A5C4.good U G, ?_, ?_⟩
  · have h1 := OMAReuse0aa0b994A5C4.c4_count U G hGsub
    have h2 := OMAReuse0aa0b994A5C4.homs_le U G
    have hn1 : (1 : ℝ) ≤ (U.card : ℝ) := by
      exact_mod_cast (le_trans (le_max_left _ _) hM)
    have hn2 : 4 / δ ^ 4 ≤ (U.card : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_right _ _) hM))
    have h1' : (G.card : ℝ) ^ 4 ≤ (U.card : ℝ) ^ 4 * ((OMAReuse0aa0b994A5C4.homs U G).card : ℝ) := by
      exact_mod_cast h1
    have h2' : ((OMAReuse0aa0b994A5C4.homs U G).card : ℝ) ≤ ((OMAReuse0aa0b994A5C4.good U G).card : ℝ) + 2 * (U.card : ℝ) ^ 3 := by
      exact_mod_cast h2
    rw [hGcard] at h1'
    have h3 : (δ * (U.card : ℝ) ^ 2) ^ 4 ≤ (Q.card : ℝ) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hQ 4
    have hn4 : 0 < (U.card : ℝ) ^ 4 := by positivity
    have h4 : δ ^ 4 * (U.card : ℝ) ^ 4 ≤ ((OMAReuse0aa0b994A5C4.homs U G).card : ℝ) := by
      have h : (U.card : ℝ) ^ 4 * (δ ^ 4 * (U.card : ℝ) ^ 4)
          ≤ (U.card : ℝ) ^ 4 * ((OMAReuse0aa0b994A5C4.homs U G).card : ℝ) := by
        calc (U.card : ℝ) ^ 4 * (δ ^ 4 * (U.card : ℝ) ^ 4)
            = (δ * (U.card : ℝ) ^ 2) ^ 4 := by ring
          _ ≤ _ := h3.trans h1'
      exact le_of_mul_le_mul_left h hn4
    have h5 : 4 ≤ δ ^ 4 * (U.card : ℝ) := by
      have h := (div_le_iff₀ (by positivity : (0 : ℝ) < δ ^ 4)).mp hn2
      linarith
    have h6 : 2 * (U.card : ℝ) ^ 3 ≤ δ ^ 4 / 2 * (U.card : ℝ) ^ 4 := by
      have h : (0 : ℝ) ≤ (U.card : ℝ) ^ 3 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right h5 h]
    linarith
  · intro z hz
    obtain ⟨hne1, hne2, e1, e2, e3, e4⟩ := OMAReuse0aa0b994A5C4.good_spec U G z hz
    refine ⟨hne1, hne2, ?_⟩
    intro x hx y hy
    rw [List.mem_cons, List.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact key _ _ e1
    · exact key _ _ e2
    · exact key _ _ e3
    · exact key _ _ e4
