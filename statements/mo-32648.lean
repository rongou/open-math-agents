import Mathlib

/-!
# From a mod-p homology condition to the fundamental-group lifting criterion

Source: https://mathoverflow.net/questions/32648
Credit: @marcusbuffett
-/

namespace OMA.S_mo_32648

/-- The subgroup of pth powers in the abelianization. -/
abbrev Powers (G : Type) [Group G] (p : ℕ) : Subgroup (Abelianization G) :=
  (powMonoidHom p : Abelianization G →* Abelianization G).range

/-- The mod-p first homology group, written multiplicatively. -/
abbrev H₁ (G : Type) [Group G] (p : ℕ) := Abelianization G ⧸ Powers G p

/-- The mod-p Hurewicz map on the fundamental group. -/
def q (G : Type) [Group G] (p : ℕ) : G →* H₁ G p :=
  (QuotientGroup.mk' (Powers G p)).comp Abelianization.of

/-- A regular cyclic p-cover corresponds to the kernel of a surjection
onto the cyclic group of order p. If the induced map on mod-p homology
preserves the image of this kernel, the fundamental-group map preserves
the kernel itself, which gives the usual lifting criterion. -/
theorem main :
    ∀ (G : Type) [Group G] (p : ℕ) (_ : p.Prime)
      (χ : G →* Multiplicative (ZMod p)) (_ : Function.Surjective χ)
      (f : G ≃* G) (F : H₁ G p ≃* H₁ G p)
      (_ : ∀ g, q G p (f g) = F (q G p g))
      (_ : ((χ.ker.map (q G p)).map F.toMonoidHom) = χ.ker.map (q G p)),
      ∀ g, f g ∈ χ.ker ↔ g ∈ χ.ker := by
  sorry

end OMA.S_mo_32648
