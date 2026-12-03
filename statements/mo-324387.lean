import Mathlib
/-!
# An explicit small pairing-friendly curve in two models
For the coefficient-construction question, take q=7, r=3 and k=1. The
Weierstrass model y²=x³+5x+1 and the Edwards model u²+v²=1+5u²v²
are related by the displayed rational changes of variables on their common
chart. The Weierstrass curve has 12 points including the point at infinity,
and (5,2) doubles to (5,5), its negative; hence it has order three.
Source: https://mathoverflow.net/questions/324387
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_324387
abbrev F := ZMod 7
instance : Fact (Nat.Prime 7) := ⟨by decide⟩

def W (x y : F) : Prop := y^2 = x^3 + 5*x + 1
def E (u v : F) : Prop := u^2 + v^2 = 1 + 5*u^2*v^2
instance (x y : F) : Decidable (W x y) := inferInstanceAs (Decidable (_ = _))
instance (u v : F) : Decidable (E u v) := inferInstanceAs (Decidable (_ = _))

def Xcoord (u v : F) : F := 1 + 6*((1+v)/(1-v))
def Ycoord (u v : F) : F := 6*((1+v)/(1-v))/u

def Ucoord (x y : F) : F := (x-1)/y
def Vcoord (x : F) : F := ((x-1)-6)/((x-1)+6)

theorem main :
  (Nat.Prime 7 ∧ Nat.Prime 3 ∧ 3 ∣ 7^1-1) ∧
  ((4*(5:F)^3+27*1^2) ≠ 0) ∧
  (Finset.univ.filter (fun p : F × F => W p.1 p.2)).card = 11 ∧
  (Finset.univ.filter (fun p : F × F => E p.1 p.2)).card = 12 ∧
  (∀ u v : F, E u v → u ≠ 0 → v ≠ 1 →
      W (Xcoord u v) (Ycoord u v) ∧
      Ucoord (Xcoord u v) (Ycoord u v) = u ∧ Vcoord (Xcoord u v) = v) ∧
  (∀ x y : F, W x y → y ≠ 0 → (x-1)+6 ≠ 0 →
      E (Ucoord x y) (Vcoord x) ∧
      Xcoord (Ucoord x y) (Vcoord x) = x ∧ Ycoord (Ucoord x y) (Vcoord x) = y) ∧
  W 5 2 ∧ W 5 5 ∧
  (let slope : F := (3*5^2+5)/(2*2)
   slope^2-2*5 = 5 ∧ slope*(5-5)-2 = 5 ∧ (2:F)+5=0) := by sorry
end OMA.S_mo_324387