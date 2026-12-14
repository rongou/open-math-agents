import Mathlib

/-! # Infinitesimal lifting for hensel schemes?
Source: https://mathoverflow.net/questions/77153

Does every finite flat algebra over a henselian local ring admit a ring-theoretic
section of its quotient by the nilradical? We state the universal assertion,
which is false already for A = B = Z/4Z. Even a ring section (without requiring
A-linearity) need not exist. -/

namespace OMA.S_mo_77153

theorem main : ∀ (A B : Type) [CommRing A] [HenselianLocalRing A]
    [CommRing B] [Algebra A B] [Module.Finite A B] [Module.Flat A B],
    ∃ s : (B ⧸ nilradical B) →+* B,
      Function.RightInverse s (Ideal.Quotient.mk (nilradical B)) := by sorry

end OMA.S_mo_77153
