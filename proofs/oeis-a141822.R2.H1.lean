import OMAReductions.R_oeis_a141822_R2
import Mathlib

namespace OeisA141822R2H1

def F (a : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (a * p.1 + p.2, p.1)

theorem lin (l : List ℕ) : ∀ s t : ℕ, List.foldr F (s, t) l =
    (s * (List.foldr F (1, 0) l).1 + t * (List.foldr F (0, 1) l).1,
     s * (List.foldr F (1, 0) l).2 + t * (List.foldr F (0, 1) l).2) := by
  induction l with
  | nil => intro s t; simp
  | cons x l ih =>
    intro s t
    simp only [List.foldr_cons]
    rw [ih s t]
    refine Prod.ext ?_ ?_ <;> simp only [F] <;> ring

theorem rev (l : List ℕ) :
    List.foldr F (1, 0) l.reverse = ((List.foldr F (1, 0) l).1, (List.foldr F (0, 1) l).1) ∧
    List.foldr F (0, 1) l.reverse = ((List.foldr F (1, 0) l).2, (List.foldr F (0, 1) l).2) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := ih
    have e1 : F x (1, 0) = (x, 1) := by simp [F]
    have e2 : F x (0, 1) = (1, 0) := by simp [F]
    simp only [List.reverse_cons, List.foldr_append, List.foldr_cons, List.foldr_nil]
    rw [e1, e2, lin l.reverse x 1, h1, h2]
    refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩ <;> simp only [F] <;> ring

theorem L1' (u l : List ℕ) (v : ℕ × ℕ) :
    (List.foldr F v (u ++ l)).1 = (List.foldr F v l).1 * (List.foldr F (1, 0) u).1 +
      (List.foldr F v l).2 * (List.foldr F (0, 1) u).1 := by
  rw [List.foldr_append]
  generalize List.foldr F v l = w
  obtain ⟨s, t⟩ := w
  simp only [lin u s t]

theorem key (u : List ℕ) (c y : ℕ) :
    (List.foldr F (1, 0) (u ++ [c + 1, y, 1, c] ++ u.reverse)).1 =
      (y + 1) * (List.foldr F (1, 0) (u ++ [c + 1])).1 ^ 2 := by
  rw [List.append_assoc, L1' u ([c + 1, y, 1, c] ++ u.reverse) (1, 0), L1' u [c + 1] (1, 0)]
  rw [List.foldr_append, (rev u).1]
  simp only [List.foldr_cons, List.foldr_nil, F]
  ring

end OeisA141822R2H1

theorem OMA.solution : OMA.R_oeis_a141822_R2.H1 := by
  intro u c y
  exact OeisA141822R2H1.key u c y
