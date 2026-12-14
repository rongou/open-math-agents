import OMAReductions.R_oeis_a088719_R1
import Mathlib

-- Source: reductions/oeis-a088719.R1.lean
namespace OMA.R_oeis_a088719_R1_H2_R1

private def slope (x y : ℕ) : ℕ :=
  x^6 + x^5*y + x^4*y^2 + x^3*y^3 + x^2*y^4 + x*y^5 + y^6

private lemma mono {x y a b : ℕ} (hx : x ≤ a) (hy : y ≤ b) :
    slope x y ≤ slope a b := by
  unfold slope
  gcongr

private lemma telescoping {a b : ℕ} (h : a ≤ b) :
    a^7 + (b-a)*slope b a = b^7 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  unfold slope
  ring

private lemma gap {l m h o : ℕ} (lm : l < m) (mh : m < h) (ho : h < o)
    (eq : l^7 + o^7 = m^7 + h^7) :
    (o-h)*h^6 ≤ (m-l)*m^6 := by
  have bal : (o-h)*slope o h = (m-l)*slope m l := by
    have a := telescoping lm.le
    have b := telescoping ho.le
    omega
  have left := Nat.mul_le_mul_left (o-h) (mono ho.le (le_refl h))
  have right := Nat.mul_le_mul_left (m-l) (mono (le_refl m) lm.le)
  have hh : slope h h = 7*h^6 := by unfold slope; ring
  have mm : slope m m = 7*m^6 := by unfold slope; ring
  rw [hh, ← mul_assoc, mul_comm (o-h) 7, mul_assoc] at left
  rw [mm, ← mul_assoc, mul_comm (m-l) 7, mul_assoc] at right
  omega

private def Restricted (x : Bool) : Prop := ∀ low mid high outer excess : ℕ,
  0 < low → low < mid → mid < high → high < outer → 0 < excess →
  mid + high = low + outer + 7 * excess →
  (∀ prime : ℕ, prime.Prime → ¬ (prime ∣ low ∧ prime ∣ mid ∧ prime ∣ high ∧ prime ∣ outer)) →
  (∀ prime : ℕ, prime.Prime → ¬ 7 ∣ prime - 1 →
    (low % prime = mid % prime ↔ outer % prime = high % prime) ∧
    (low % prime = high % prime ↔ outer % prime = mid % prime)) →
  ((low : ZMod 29) ^ 7 + (outer : ZMod 29) ^ 7 ≠ 0) →
  (low : ZMod 29)^7 = (if x then (mid : ZMod 29) else (high : ZMod 29))^7 →
  (outer : ZMod 29)^7 = (if x then (high : ZMod 29) else (mid : ZMod 29))^7 →
  (outer-high)*high^6 ≤ (mid-low)*mid^6 →
  low^7 + outer^7 ≠ mid^7 + high^7

def H1 : Prop := Restricted true

def H2 : Prop := Restricted false

theorem main : H1 → H2 → OMA.R_oeis_a088719_R1.H2 := by
  intro straight cross l m h o e pos lm mh ho ep sum prim good nonzero pairing eq
  have narrow := gap lm mh ho eq
  rcases pairing with ⟨a,b⟩ | ⟨a,b⟩
  · exact straight l m h o e pos lm mh ho ep sum prim good nonzero a b narrow eq
  · exact cross l m h o e pos lm mh ho ep sum prim good nonzero a b narrow eq

end OMA.R_oeis_a088719_R1_H2_R1
