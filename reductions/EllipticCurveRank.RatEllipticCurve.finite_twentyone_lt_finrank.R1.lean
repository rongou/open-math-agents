import FormalConjectures.Wikipedia.EllipticCurveRank

-- Reduction EllipticCurveRank.RatEllipticCurve.finite_twentyone_lt_finrank.R1 of Some conjectures about ranks of elliptic curves over Q — finite twentyone lt finrank
-- Credit: @LiJiaHua1024
-- Northcott height-bound decomposition of the PPVW heuristic (rank > 21 is finite):
-- H1: Uniform naive height bound for all rational elliptic curves of rank > 21.
-- H2: Northcott finiteness of the bounded naive height set heightLE H for every H.

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_finite_twentyone_lt_finrank_R1

open EllipticCurveRank

def H1 : Prop :=
  ∃ H₀ : ℕ, ∀ E : RatEllipticCurve, 21 < E.rank → E.naiveHeight ≤ H₀

def H2 : Prop :=
  ∀ H : ℕ, (RatEllipticCurve.heightLE H).Finite

theorem main : H1 → H2 → type_of% @EllipticCurveRank.RatEllipticCurve.finite_twentyone_lt_finrank := by
  rintro ⟨H₀, hH₀⟩ hfin
  exact (hfin H₀).subset fun E hE => hH₀ E hE

end OMA.R_EllipticCurveRank_RatEllipticCurve_finite_twentyone_lt_finrank_R1
