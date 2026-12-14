import OMAStatements.S_arxiv_2110_14453
import Mathlib

/-!
Proof of Theorem 1 of arXiv 2110.14453 (all direct products of cycles except C4 x C4
are Type 1), and of the exceptional case.

As in the paper, when one factor has length L with L at least 5 and L different from 7,
the colouring depends only on the coordinate of that factor: column i carries a vertex
colour and the colours of the two perfect matchings towards column i + 1. These column
data form a closed walk of length L in a finite automaton on colour triples; we use a
periodic pattern of length 5 preceded by a base block of length 5, 6, 8, 9 or 12. The
eight remaining pairs with both lengths in 3, 4, 7 are coloured by explicit tables
checked by the kernel. C4 x C4 contains K(4,4), and a pigeonhole argument over the
colour of one vertex rules out 5 colours.
-/

namespace OMA.P_arxiv_2110_14453

open OMA.S_arxiv_2110_14453 SimpleGraph Fin.CommRing

instance {α β : Type*} (G : SimpleGraph α) (H : SimpleGraph β) [DecidableRel G.Adj]
    [DecidableRel H.Adj] : DecidableRel (directProd G H).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- Five pairwise distinct colours. -/
abbrev D5 (x0 x1 x2 x3 x4 : Fin 5) : Prop :=
  x0 ≠ x1 ∧ x0 ≠ x2 ∧ x0 ≠ x3 ∧ x0 ≠ x4 ∧ x1 ≠ x2 ∧ x1 ≠ x3 ∧ x1 ≠ x4 ∧
    x2 ≠ x3 ∧ x2 ≠ x4 ∧ x3 ≠ x4

section Local

variable {p q : ℕ}

theorem q1 : (2 : Fin (p + 3)) ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  simp at this
  rw [Nat.mod_eq_of_lt (by omega)] at this
  omega

@[simp] theorem q2 (x : Fin (p + 3)) : (x - 1 = x + 1) ↔ False := by
  constructor
  · intro h
    apply q1 (p := p)
    linear_combination -h
  · exact False.elim

@[simp] theorem q3 (x : Fin (p + 3)) : (x = x + 1 + 1) ↔ False := by
  constructor
  · intro h
    apply q1 (p := p)
    linear_combination -h
  · exact False.elim

theorem q4 (a c : Fin (p + 3)) :
    (cycleGraph (p + 3)).Adj a c ↔ c = a + 1 ∨ c = a - 1 := by
  rw [cycleGraph_adj]
  constructor
  · rintro (h | h)
    · right; rw [← h]; ring
    · left; rw [← h]; ring
  · rintro (rfl | rfl)
    · right; ring
    · left; ring

abbrev Gr (p q : ℕ) := directProd (cycleGraph (p + 3)) (cycleGraph (q + 3))

theorem q5 (a c : Fin (p + 3)) (b d : Fin (q + 3)) :
    (Gr p q).Adj (a, b) (c, d) ↔ (c = a + 1 ∨ c = a - 1) ∧ (d = b + 1 ∨ d = b - 1) := by
  change (cycleGraph (p + 3)).Adj a c ∧ (cycleGraph (q + 3)).Adj b d ↔ _
  rw [q4, q4]

/-- Local conditions on a vertex colouring `cv` and the colours `e0`, `e1` of the edges
from `(a, b)` to `(a + 1, b + 1)` and to `(a + 1, b - 1)`. -/
def q6 (cv e0 e1 : Fin (p + 3) × Fin (q + 3) → Fin 5) : Prop :=
  ∀ a b, D5 (cv (a, b)) (e0 (a, b)) (e1 (a, b)) (e0 (a - 1, b - 1)) (e1 (a - 1, b + 1)) ∧
    cv (a, b) ≠ cv (a + 1, b + 1) ∧ cv (a, b) ≠ cv (a + 1, b - 1)

/-- The edge colouring determined by `e0` and `e1`. -/
def q7 (e0 e1 : Fin (p + 3) × Fin (q + 3) → Fin 5)
    (u v : Fin (p + 3) × Fin (q + 3)) : Fin 5 :=
  if v.1 = u.1 + 1 then (if v.2 = u.2 + 1 then e0 u else e1 u)
  else (if u.2 = v.2 + 1 then e0 v else e1 v)

theorem q8 (cv e0 e1 : Fin (p + 3) × Fin (q + 3) → Fin 5)
    (h : q6 cv e0 e1) : TotalColorable (Gr p q) 5 := by
  refine ⟨cv, q7 e0 e1, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ ⟨c, d⟩ hadj
    rw [q5] at hadj
    rcases hadj with ⟨rfl | rfl, rfl | rfl⟩ <;> simp [q7]
  · rintro ⟨a, b⟩ ⟨c, d⟩ hadj
    rw [q5] at hadj
    rcases hadj with ⟨rfl | rfl, rfl | rfl⟩
    · exact (h a b).2.1
    · exact (h a b).2.2
    · have := (h (a - 1) (b + 1)).2.2
      simpa using this.symm
    · have := (h (a - 1) (b - 1)).2.1
      simpa using this.symm
  · rintro ⟨a, b⟩ ⟨c, d⟩ hadj
    rw [q5] at hadj
    obtain ⟨⟨h1, h2, h3, h4, -⟩, -⟩ := h a b
    rcases hadj with ⟨rfl | rfl, rfl | rfl⟩ <;> simp [q7] <;> assumption
  · rintro ⟨a, b⟩ ⟨c, d⟩ ⟨c', d'⟩ hv hw hvw
    rw [q5] at hv hw
    obtain ⟨⟨-, -, -, -, h5, h6, h7, h8, h9, h10⟩, -⟩ := h a b
    rcases hv with ⟨rfl | rfl, rfl | rfl⟩ <;> rcases hw with ⟨rfl | rfl, rfl | rfl⟩ <;>
      simp [q7] at hvw ⊢ <;>
      first
        | assumption
        | exact fun e => (by assumption : _ ≠ _) e.symm

end Local

/-! ### Column automaton -/

abbrev q9 := Fin 5 × Fin 5 × Fin 5

/-- Transition from the data of column `i - 1` to that of column `i`. -/
abbrev Tr (s t : q9) : Prop := s.1 ≠ t.1 ∧ D5 t.1 t.2.1 t.2.2 s.2.1 s.2.2

/-- A cyclic sequence of column data indexed by `Fin (p + 3)` is valid. -/
def SeqOK {p : ℕ} (s : Fin (p + 3) → q9) : Prop := ∀ i, Tr (s (i - 1)) (s i)

theorem q10 {p q : ℕ} (s : Fin (p + 3) → q9) (hs : SeqOK s) :
    TotalColorable (Gr p q) 5 := by
  apply q8 (fun u => (s u.1).1) (fun u => (s u.1).2.1) (fun u => (s u.1).2.2)
  intro a b
  obtain ⟨_, h⟩ := hs a
  refine ⟨?_, ?_, ?_⟩
  · simpa using h
  · have := (hs (a + 1)).1
    simpa using this
  · have := (hs (a + 1)).1
    simpa using this

theorem q11 {p q : ℕ} (s : Fin (q + 3) → q9) (hs : SeqOK s) :
    TotalColorable (Gr p q) 5 := by
  apply q8 (fun u => (s u.2).1) (fun u => (s u.2).2.1) (fun u => (s (u.2 - 1)).2.2)
  intro a b
  obtain ⟨_, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hs b
  refine ⟨?_, ?_, ?_⟩
  · simp only [add_sub_cancel_right]
    exact ⟨h1, h4, h3, h2, h7, h6, h5, h10.symm, h9.symm, h8.symm⟩
  · have := (hs (b + 1)).1
    simpa using this
  · exact fun e => (hs b).1 e.symm

def q12 : List q9 := [(0, 1, 2), (3, 0, 4), (1, 2, 3), (4, 0, 1), (2, 3, 4)]

def q13 : List q9 := [(0, 1, 2), (3, 0, 4), (1, 2, 3), (4, 0, 1), (2, 3, 4)]

def q14 : List q9 := [(0, 1, 2), (3, 0, 4), (1, 2, 3), (0, 1, 4), (3, 0, 2), (1, 3, 4)]

def q15 : List q9 := [(0, 1, 2), (3, 0, 4), (1, 2, 3), (0, 1, 4), (2, 0, 3), (1, 2, 4), (3, 0, 1), (2, 3, 4)]

def q16 : List q9 := [(0, 1, 2), (3, 0, 4), (1, 2, 3), (0, 1, 4), (2, 0, 3), (1, 2, 4), (0, 1, 3), (4, 0, 2), (1, 3, 4)]

def q17 : List q9 := [(0, 1, 2), (3, 0, 4), (1, 2, 3), (0, 1, 4), (2, 0, 3), (1, 2, 4), (0, 1, 3), (2, 0, 4), (1, 2, 3), (0, 1, 4), (3, 0, 2), (1, 3, 4)]

def q18 : List (Fin 5) := [1, 1, 1, 0, 0, 0, 2, 3, 4]

def q19 : List (Fin 5) := [4, 2, 3, 2, 3, 4, 3, 4, 2]

def q20 : List (Fin 5) := [3, 4, 2, 1, 1, 1, 0, 0, 0]

def q21 : List (Fin 5) := [1, 1, 1, 1, 0, 0, 0, 0, 2, 2, 2, 2]

def q22 : List (Fin 5) := [4, 3, 4, 3, 4, 3, 4, 3, 4, 3, 4, 3]

def q23 : List (Fin 5) := [2, 2, 2, 2, 1, 1, 1, 1, 0, 0, 0, 0]

def q24 : List (Fin 5) := [3, 2, 4, 3, 2, 4, 3, 2, 4, 3, 2, 4]

def q25 : List (Fin 5) := [4, 3, 2, 4, 3, 2, 4, 3, 2, 4, 3, 2]

def q26 : List (Fin 5) := [1, 1, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0]

def q27 : List (Fin 5) := [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 3, 2, 2, 2, 2, 2, 4]

def q28 : List (Fin 5) := [3, 3, 4, 4, 4, 3, 3, 4, 4, 4, 3, 3, 3, 2, 4, 3, 3, 3, 4, 4, 2]

def q29 : List (Fin 5) := [4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0]

def q30 : List (Fin 5) := [1, 1, 2, 0, 0, 0, 4, 3, 1, 4, 3, 2, 4, 3, 2, 4, 3, 2, 4, 3, 2]

def q31 : List (Fin 5) := [4, 4, 1, 2, 2, 3, 2, 4, 3, 2, 4, 3, 2, 4, 3, 2, 4, 3, 2, 4, 3]

def q32 : List (Fin 5) := [2, 3, 3, 4, 1, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0]

def q33 : List (Fin 5) := [3, 3, 2, 2, 4, 4, 1, 4, 4, 0, 1, 3, 3, 2, 3, 3, 2, 2, 4, 4, 0, 2, 4, 4, 3, 3, 2, 2]

def q34 : List (Fin 5) := [2, 2, 4, 4, 1, 3, 3, 0, 3, 3, 2, 2, 4, 4, 2, 2, 4, 4, 3, 3, 3, 4, 3, 3, 2, 2, 4, 4]

def q35 : List (Fin 5) := [1, 1, 1, 1, 3, 1, 2, 2, 0, 4, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0]

def q36 : List (Fin 5) := [1, 1, 1, 1, 0, 0, 0, 0, 4, 3, 4, 3, 4, 3, 4, 3, 2, 2, 2, 2, 3, 4, 3, 4, 3, 4, 3, 4]

def q37 : List (Fin 5) := [4, 3, 4, 3, 4, 3, 4, 3, 2, 2, 2, 2, 3, 4, 3, 4, 3, 4, 3, 4, 2, 2, 2, 2, 4, 3, 4, 3]

def q38 : List (Fin 5) := [2, 2, 2, 2, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0]

def q39 : List (Fin 5) := [2, 1, 0, 1, 4, 3, 0, 2, 3, 0, 1, 0, 1, 1, 0, 4, 2, 3, 2, 3, 0, 3, 4, 1, 4, 4, 4, 2, 3, 2, 3, 0, 1, 1, 1, 4, 1, 1, 2, 4, 2, 0, 4, 3, 4, 2, 4, 3, 0]

def q40 : List (Fin 5) := [0, 3, 3, 3, 0, 0, 3, 0, 1, 1, 0, 2, 3, 2, 1, 3, 0, 2, 1, 1, 4, 0, 2, 2, 2, 3, 0, 4, 2, 3, 0, 3, 0, 4, 3, 0, 3, 0, 3, 0, 3, 3, 2, 1, 2, 3, 2, 4, 1]

def q41 : List (Fin 5) := [3, 4, 2, 4, 2, 1, 2, 1, 4, 2, 4, 4, 4, 4, 3, 1, 3, 0, 3, 0, 2, 2, 0, 4, 1, 1, 3, 0, 1, 1, 4, 4, 4, 2, 4, 2, 0, 2, 1, 1, 1, 2, 1, 4, 0, 4, 0, 1, 4]

def q42 (l : List q9) (j : ℕ) : q9 := l.getD j (0, 0, 0)

def q43 (b : ℕ) : List q9 :=
  if b = 5 then q13 else if b = 6 then q14 else if b = 8 then q15
  else if b = 9 then q16 else q17

def q44 (L : ℕ) : ℕ :=
  if L % 5 = 0 then 5 else if L % 5 = 1 then 6 else if L % 5 = 3 then 8
  else if L % 5 = 4 then 9 else 12

/-- Column data: a base block followed by copies of the period-5 pattern. -/
def W (L j : ℕ) : q9 :=
  if j < q44 L then q42 (q43 (q44 L)) j else q42 q12 ((j - q44 L) % 5)

theorem q45 : ∀ r < 5, Tr (q42 q12 r) (q42 q12 ((r + 1) % 5)) := by decide

theorem q46 : ∀ b ∈ [5, 6, 8, 9, 12], ∀ j < b - 1,
    Tr (q42 (q43 b) j) (q42 (q43 b) (j + 1)) := by decide

theorem q47 : ∀ b ∈ [5, 6, 8, 9, 12],
    Tr (q42 (q43 b) (b - 1)) (q42 q12 0) ∧ Tr (q42 q12 4) (q42 (q43 b) 0) ∧
      Tr (q42 (q43 b) (b - 1)) (q42 (q43 b) 0) := by decide

theorem q48 (L : ℕ) : q44 L ∈ [5, 6, 8, 9, 12] := by
  unfold q44; split_ifs <;> simp

theorem q49 (L : ℕ) (h5 : 5 ≤ L) (h7 : L ≠ 7) :
    q44 L ≤ L ∧ (L - q44 L) % 5 = 0 := by
  unfold q44; split_ifs <;> omega

theorem q50 (L : ℕ) (h5 : 5 ≤ L) (h7 : L ≠ 7) (j : ℕ) (hj : 1 ≤ j) (hjL : j < L) :
    Tr (W L (j - 1)) (W L j) := by
  have hm := q48 L
  set b := q44 L with hb
  unfold W
  rw [← hb]
  by_cases h1 : j < b
  · rw [if_pos (by omega), if_pos h1]
    have := q46 b hm (j - 1) (by omega)
    rwa [show j - 1 + 1 = j by omega] at this
  · by_cases h2 : j = b
    · subst h2
      rw [if_pos (by omega), if_neg (lt_irrefl _), Nat.sub_self]
      exact (q47 _ hm).1
    · rw [if_neg (by omega), if_neg h1]
      have := q45 ((j - 1 - b) % 5) (Nat.mod_lt _ (by norm_num))
      rwa [show ((j - 1 - b) % 5 + 1) % 5 = (j - b) % 5 by omega] at this

theorem q51 (L : ℕ) (h5 : 5 ≤ L) (h7 : L ≠ 7) : Tr (W L (L - 1)) (W L 0) := by
  have hm := q48 L
  have hs := q49 L h5 h7
  set b := q44 L with hb
  unfold W
  rw [← hb]
  have hb0 : 0 < b := by simp at hm; omega
  rw [if_pos hb0]
  by_cases h : L = b
  · rw [if_pos (by omega), h]
    exact (q47 _ hm).2.2
  · rw [if_neg (by omega), show (L - 1 - b) % 5 = 4 by omega]
    exact (q47 _ hm).2.1

theorem q52 (p : ℕ) (h5 : 5 ≤ p + 3) (h7 : p + 3 ≠ 7) :
    ∃ s : Fin (p + 3) → q9, SeqOK s := by
  refine ⟨fun i => W (p + 3) i.val, fun i => ?_⟩
  simp only
  rw [Fin.coe_sub_one]
  split_ifs with h
  · subst h
    simpa using q51 (p + 3) h5 h7
  · have hi : (i : ℕ) ≠ 0 := fun e => h (Fin.ext e)
    exact q50 (p + 3) h5 h7 i (by omega) i.isLt

/-! ### Small cases -/

def lk (l : List (Fin 5)) (n : ℕ) {p q : ℕ} (u : Fin (p + 3) × Fin (q + 3)) : Fin 5 :=
  l.getD (u.1.val * n + u.2.val) 0

theorem q53 : TotalColorable (Gr 0 0) 5 :=
  q8 (lk q18 3) (lk q19 3) (lk q20 3) (by unfold q6; decide)

theorem q54 : TotalColorable (Gr 0 1) 5 :=
  q8 (lk q21 4) (lk q22 4) (lk q23 4) (by unfold q6; decide)

theorem q55 : TotalColorable (Gr 1 0) 5 :=
  q8 (lk q24 3) (lk q25 3) (lk q26 3) (by unfold q6; decide)

theorem q56 : TotalColorable (Gr 0 4) 5 :=
  q8 (lk q27 7) (lk q28 7) (lk q29 7) (by unfold q6; decide)

theorem q57 : TotalColorable (Gr 4 0) 5 :=
  q8 (lk q30 3) (lk q31 3) (lk q32 3) (by unfold q6; decide)

theorem q58 : TotalColorable (Gr 1 4) 5 :=
  q8 (lk q33 7) (lk q34 7) (lk q35 7) (by unfold q6; decide)

theorem q59 : TotalColorable (Gr 4 1) 5 :=
  q8 (lk q36 4) (lk q37 4) (lk q38 4) (by unfold q6; decide)

theorem q60 : TotalColorable (Gr 4 4) 5 :=
  q8 (lk q39 7) (lk q40 7) (lk q41 7) (by unfold q6; decide)

/-! ### The exception C4 x C4 -/

theorem q61 : ∀ x0 x1 x2 x3 x4 c : Fin 5, D5 x0 x1 x2 x3 x4 →
    c = x0 ∨ c = x1 ∨ c = x2 ∨ c = x3 ∨ c = x4 := by decide

theorem q62 : ¬ TotalColorable (directProd (cycleGraph 4) (cycleGraph 4)) 5 := by
  rintro ⟨f, g, hsym, hvv, hve, hee⟩
  let G := directProd (cycleGraph 4) (cycleGraph 4)
  have adj : ∀ a ∈ ([(0, 0), (0, 2), (2, 0), (2, 2)] : List (Fin 4 × Fin 4)),
      ∀ b ∈ ([(1, 1), (1, 3), (3, 1), (3, 3)] : List (Fin 4 × Fin 4)), G.Adj b a := by
    decide
  have pick : ∀ b ∈ ([(1, 1), (1, 3), (3, 1), (3, 3)] : List (Fin 4 × Fin 4)),
      g b (0, 2) = f (0, 0) ∨ g b (2, 0) = f (0, 0) ∨ g b (2, 2) = f (0, 0) := by
    intro b hb
    have a0 := adj (0, 0) (by simp) b hb
    have a1 := adj (0, 2) (by simp) b hb
    have a2 := adj (2, 0) (by simp) b hb
    have a3 := adj (2, 2) (by simp) b hb
    have hd : D5 (f b) (g b (0, 0)) (g b (0, 2)) (g b (2, 0)) (g b (2, 2)) :=
      ⟨hve _ _ a0, hve _ _ a1, hve _ _ a2, hve _ _ a3,
        hee _ _ _ a0 a1 (by decide), hee _ _ _ a0 a2 (by decide), hee _ _ _ a0 a3 (by decide),
        hee _ _ _ a1 a2 (by decide), hee _ _ _ a1 a3 (by decide), hee _ _ _ a2 a3 (by decide)⟩
    rcases q61 _ _ _ _ _ (f (0, 0)) hd with h | h | h | h | h
    · exact absurd h.symm (hvv _ _ a0.symm).symm
    · exact absurd (h.trans (hsym _ _ a0)) (hve _ _ a0.symm)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr h.symm)
  have clash : ∀ a ∈ ([(0, 0), (0, 2), (2, 0), (2, 2)] : List (Fin 4 × Fin 4)),
      ∀ b ∈ ([(1, 1), (1, 3), (3, 1), (3, 3)] : List (Fin 4 × Fin 4)),
      ∀ b' ∈ ([(1, 1), (1, 3), (3, 1), (3, 3)] : List (Fin 4 × Fin 4)), b ≠ b' →
      g b a = f (0, 0) → g b' a = f (0, 0) → False := by
    intro a ha b hb b' hb' hne e e'
    have hab := adj a ha b hb
    have hab' := adj a ha b' hb'
    exact hee a b b' hab.symm hab'.symm hne
      ((hsym _ _ hab.symm).trans (e.trans e'.symm) |>.trans (hsym _ _ hab'.symm).symm)
  have h1 := pick (1, 1) (by simp)
  have h2 := pick (1, 3) (by simp)
  have h3 := pick (3, 1) (by simp)
  have h4 := pick (3, 3) (by simp)
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
    rcases h3 with h3 | h3 | h3 <;> rcases h4 with h4 | h4 | h4 <;>
    first
      | exact clash _ (by simp) _ (by simp) _ (by simp) (by decide) h1 h2
      | exact clash _ (by simp) _ (by simp) _ (by simp) (by decide) h1 h3
      | exact clash _ (by simp) _ (by simp) _ (by simp) (by decide) h1 h4
      | exact clash _ (by simp) _ (by simp) _ (by simp) (by decide) h2 h3
      | exact clash _ (by simp) _ (by simp) _ (by simp) (by decide) h2 h4
      | exact clash _ (by simp) _ (by simp) _ (by simp) (by decide) h3 h4

end OMA.P_arxiv_2110_14453

open OMA.S_arxiv_2110_14453 OMA.P_arxiv_2110_14453 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2110_14453.main := by
  intro m n hm hn
  constructor
  · rintro hc ⟨rfl, rfl⟩
    exact q62 hc
  · intro hne
    obtain ⟨p, rfl⟩ : ∃ p, m = p + 3 := ⟨m - 3, by omega⟩
    obtain ⟨q, rfl⟩ : ∃ q, n = q + 3 := ⟨n - 3, by omega⟩
    change TotalColorable (Gr p q) 5
    by_cases hp : 5 ≤ p + 3 ∧ p + 3 ≠ 7
    · obtain ⟨s, hs⟩ := q52 p hp.1 hp.2
      exact q10 s hs
    by_cases hq : 5 ≤ q + 3 ∧ q + 3 ≠ 7
    · obtain ⟨s, hs⟩ := q52 q hq.1 hq.2
      exact q11 s hs
    have hp' : p = 0 ∨ p = 1 ∨ p = 4 := by omega
    have hq' : q = 0 ∨ q = 1 ∨ q = 4 := by omega
    rcases hp' with rfl | rfl | rfl <;> rcases hq' with rfl | rfl | rfl
    · exact q53
    · exact q54
    · exact q56
    · exact q55
    · exact absurd ⟨rfl, rfl⟩ hne
    · exact q58
    · exact q57
    · exact q59
    · exact q60
