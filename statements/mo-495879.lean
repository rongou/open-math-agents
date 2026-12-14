import Mathlib.GroupTheory.PGroup

/-! # Localising Euler characteristics via group actions (mod-p fixed-point localization)
Source: https://mathoverflow.net/questions/495879
Credit: @yhay81

MO 495879 asks about localising Euler characteristics to fixed-point loci `X^G`
under group actions. In the finite / discrete case (where the Euler characteristic
of a finite set `X` is its cardinality `Nat.card X`), the classical mod-`p`
localization theorem for finite `p`-group actions asserts that for any prime `p`,
any `p`-group `G` acting on a finite type `X`, the cardinality of `X` is congruent
modulo `p` to the cardinality of the fixed-point set `MulAction.fixedPoints G X`.
-/
namespace OMA.S_mo_495879

theorem main :
    ∀ (p : ℕ) (G X : Type) [Group G] [Finite X] [MulAction G X],
      p.Prime → IsPGroup p G →
      Nat.card X ≡ Nat.card (MulAction.fixedPoints G X) [MOD p] := by
  sorry

end OMA.S_mo_495879
