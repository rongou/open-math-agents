import Mathlib
/-!
# The two branches of a signature (1,1) quadric
For the question's quadric of signature (1,1), the hypersurface
x²−y²=1 is the disjoint union of its connected positive-x and
negative-x branches. Both branches are nonempty, so these are its two
connected components; this gives an explicit case of the requested count.
Source: https://mathoverflow.net/questions/168669
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_168669

def pos : Set (ℝ × ℝ) := {p | p.1^2-p.2^2=1 ∧ 0<p.1}
def neg : Set (ℝ × ℝ) := {p | p.1^2-p.2^2=1 ∧ p.1<0}

theorem main : IsConnected pos ∧ IsConnected neg ∧ Disjoint pos neg ∧
  pos ∪ neg = {p : ℝ × ℝ | p.1^2-p.2^2=1} := by sorry
end OMA.S_mo_168669