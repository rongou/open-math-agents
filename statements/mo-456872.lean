import Mathlib

/-! # Confusion around a (necklace) cobracket in Ginzburg's article Calabi-Yau Algebras
https://mathoverflow.net/questions/456872

Test the necessary suspended co-antisymmetry identity against two linear functionals
on the cyclic quotient. Such functionals are specified on words by the graded trace relation.
-/
namespace OMA.S_mo_456872

abbrev Letter (n : ℕ) := Fin n × Bool
abbrev Word (n : ℕ) := List (Letter n)
def deg {n} (w : Word n) : ℕ := (w.filter (fun a => a.2)).length
noncomputable def signC (k : ℕ) : ℂ := (-1 : ℂ)^k

def Trace {n} (t : Word n → ℂ) : Prop := ∀ a b : Word n,
  t (a ++ b) = signC (deg a * deg b) * t (b ++ a)

noncomputable def cut {n} (z : Letter n) (T : Word n → Word n → ℂ) (p : Word n) : Word n → ℂ
  | [] => 0
  | a :: b => (if a = z then signC (deg [z] * deg p) * T p b else 0) + cut z T (p ++ [a]) b

noncomputable def twice {n} (z u : Letter n) (T : Word n → Word n → ℂ) (p : Word n) : Word n → ℂ
  | [] => 0
  | a :: b => (if a = z then signC (deg p * deg (a :: b)) * cut u T [] (b ++ p) else 0) + twice z u T (p ++ [a]) b

noncomputable def nu {n} (w : Word n) (T : Word n → Word n → ℂ) :=
  ∑ i : Fin n, (twice (i,true) (i,false) T [] w - twice (i,false) (i,true) T [] w)

noncomputable def flipped {n} (T : Word n → Word n → ℂ) (a b : Word n) :=
  signC ((deg a + 1) * (deg b + 1)) * T b a

theorem main : ∀ n : ℕ, 0 < n → ∀ (w : Word n) (s t : Word n → ℂ), Trace s → Trace t →
    nu w (fun a b => s a * t b) = -nu w (flipped (fun a b => s a * t b)) := by sorry

end OMA.S_mo_456872
