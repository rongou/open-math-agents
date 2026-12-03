import Mathlib
/-!
# The two-strand action on the transpositions of S₃
For n=2 in the question, label the three transpositions by ℤ/3. Conjugation
is x*y=2x−y, so the braid generator acts as (x,y) ↦ (2x−y,x). Its order
is three; thus the image of B₂ is cyclic of order three and its only
nontrivial composition factor is C₃.
Source: https://mathoverflow.net/questions/321864
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_321864
abbrev F := ZMod 3

def trans (x : F) : Equiv.Perm F := Equiv.swap (x+1) (x+2)

def action : Equiv.Perm (F × F) where
  toFun z := (2*z.1-z.2, z.1)
  invFun z := (z.2, 2*z.2-z.1)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem main :
  Function.Injective trans ∧
  (∀ x y : F, trans (2*x-y) = trans x * trans y * (trans x)⁻¹) ∧
  orderOf action = 3 := by sorry
end OMA.S_mo_321864