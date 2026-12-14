import OMAStatements.S_arxiv_2512_24346
import Mathlib

-- arxiv-2512.24346: split off the first block of a composition; the resulting recursion is
-- the alternating binomial sum.

namespace OMA.P_arxiv_2512_24346

open Finset

def w (b : ℕ) : ℚ := (-1 : ℚ) ^ (b - 1) / (b.factorial : ℚ)

def G (l : List ℕ) : ℚ := (l.map w).prod

lemma G_eq (l : List ℕ) (hpos : ∀ b ∈ l, 0 < b) :
    G l = (-1 : ℚ) ^ (l.sum - l.length) / ((l.map Nat.factorial).prod : ℚ) := by
  induction l with
  | nil => simp [G]
  | cons b t ih =>
    have hb : 0 < b := hpos b (by simp)
    have ht : ∀ x ∈ t, 0 < x := fun x hx => hpos x (by simp [hx])
    have hlen : t.length ≤ t.sum := by
      have := List.length_le_sum_of_one_le t (fun x hx => ht x hx)
      exact this
    have ih' := ih ht
    simp only [G, List.map_cons, List.prod_cons] at ih' ⊢
    rw [ih', w]
    have e : b + t.sum - (t.length + 1) = (b - 1) + (t.sum - t.length) := by omega
    simp only [List.sum_cons, List.length_cons, e, pow_add, Nat.cast_mul]
    have h1 : (b.factorial : ℚ) ≠ 0 := by positivity
    have h2 : ((t.map Nat.factorial).prod : ℚ) ≠ 0 := by
      have : 0 < (t.map Nat.factorial).prod :=
        List.prod_pos (fun x hx => by
          obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx; exact Nat.factorial_pos y)
      positivity
    field_simp

def cons (m : ℕ) (x : Σ b : Fin m, Composition (m - (b.val + 1))) : Composition m :=
  ⟨(x.1.val + 1) :: x.2.blocks, by
    intro i hi
    rcases List.mem_cons.mp hi with h | h
    · omega
    · exact x.2.blocks_pos h, by
    have := x.2.blocks_sum
    have := x.1.isLt
    simp only [List.sum_cons]
    omega⟩

lemma cons_bij (m : ℕ) (hm : 0 < m) : Function.Bijective (cons m) := by
  constructor
  · rintro ⟨b, c⟩ ⟨b', c'⟩ h
    have h' := congrArg Composition.blocks h
    simp only [cons, List.cons.injEq] at h'
    obtain ⟨hb, hc⟩ := h'
    have : b = b' := Fin.ext (by omega)
    subst this
    have : c = c' := Composition.ext hc
    subst this
    rfl
  · intro c
    match hc : c.blocks with
    | [] =>
      have := c.blocks_sum
      rw [hc] at this
      simp at this
      omega
    | x :: t =>
      have hx : 0 < x := c.blocks_pos (by rw [hc]; simp)
      have hsum : x + t.sum = m := by
        have := c.blocks_sum; rw [hc] at this; simpa using this
      refine ⟨⟨⟨x - 1, by omega⟩, ⟨t, fun hi => c.blocks_pos (by rw [hc]; simp [hi]), by
        simp only; omega⟩⟩, ?_⟩
      apply Composition.ext
      simp only [cons]
      rw [hc]
      congr 1
      omega

lemma split (m : ℕ) (hm : 0 < m) :
    ∑ c : Composition m, G c.blocks =
      ∑ b ∈ range m, w (b + 1) * ∑ c : Composition (m - (b + 1)), G c.blocks := by
  rw [← (cons_bij m hm).sum_comp, Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range
    (fun b => w (b + 1) * ∑ c : Composition (m - (b + 1)), G c.blocks)]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  simp [cons, G]

lemma alt (m : ℕ) (hm : 1 ≤ m) :
    ∑ b ∈ range m, w (b + 1) * (1 / ((m - (b + 1)).factorial : ℚ)) =
      1 / (m.factorial : ℚ) := by
  have h0 : ∑ j ∈ range (m + 1), (-1 : ℚ) ^ j * (m.choose j : ℚ) = 0 := by
    have := add_pow (-1 : ℚ) 1 m
    simp only [one_pow, mul_one] at this
    rw [← this]
    simp [zero_pow (by omega : m ≠ 0)]
  rw [Finset.sum_range_succ'] at h0
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at h0
  have hm0 : (m.factorial : ℚ) ≠ 0 := by positivity
  have key : ∀ b ∈ range m, w (b + 1) * (1 / ((m - (b + 1)).factorial : ℚ)) =
      -((-1 : ℚ) ^ (b + 1) * (m.choose (b + 1) : ℚ)) / (m.factorial : ℚ) := by
    intro b hb
    have hb' : b + 1 ≤ m := by simp at hb; omega
    rw [Nat.cast_choose ℚ hb', w]
    have e1 : ((b + 1).factorial : ℚ) ≠ 0 := by positivity
    have e2 : ((m - (b + 1)).factorial : ℚ) ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel, pow_succ]
    field_simp
  rw [Finset.sum_congr rfl key, ← Finset.sum_div, Finset.sum_neg_distrib]
  have : ∑ b ∈ range m, (-1 : ℚ) ^ (b + 1) * (m.choose (b + 1) : ℚ) = -1 := by linarith
  rw [this]
  ring

theorem total (m : ℕ) : ∑ c : Composition m, G c.blocks = 1 / (m.factorial : ℚ) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hb : ∀ c : Composition 0, G c.blocks = 1 := by
        intro c
        rcases hcb : c.blocks with _ | ⟨x, t⟩
        · simp [G]
        · exfalso
          have h1 := c.blocks_sum
          have h2 := c.blocks_pos (show x ∈ c.blocks by simp [hcb])
          rw [hcb] at h1
          simp at h1
          omega
      simp only [hb, Finset.sum_const, Finset.card_univ, composition_card]
      simp
    rw [split m hm]
    rw [Finset.sum_congr rfl (fun b hb => by
      rw [ih (m - (b + 1)) (by simp at hb; omega)])]
    exact alt m hm

end OMA.P_arxiv_2512_24346

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_24346.main := by
  intro m hm
  rw [← OMA.P_arxiv_2512_24346.total m]
  apply Finset.sum_congr rfl
  intro c _
  rw [OMA.P_arxiv_2512_24346.G_eq c.blocks (fun b hb => c.blocks_pos hb), c.blocks_sum,
    Composition.length]
