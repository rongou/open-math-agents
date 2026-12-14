/-
Reduction of Heesch's problem (wpc-heesch-problem) via convexity stratification.
Credit: @bigdegenenergy

Every planar figure falls into one of three disjoint geometric regimes:
1. Strictly convex figures (`StrictConvex ℝ S`): any congruent copy with disjoint interior
   meets `S` in at most one point (by Mazur-Ulam and midpoint interiority), so finitely many
   copies cannot cover the infinite boundary `frontier S`. Hence no strictly convex figure
   admits even a first corona (`¬ CanSurround S 1`), and by downward monotonicity of
   `CanSurround` its Heesch number is `0` (`H1`).
2. Flat-sided convex figures (`Convex ℝ S` and `¬ StrictConvex ℝ S`, including convex
   polygons): the classical convex Heesch problem (`H2`).
3. Non-convex figures (`¬ Convex ℝ S`, including general polyforms): the non-convex Heesch
   problem (`H3`).
-/
import OMAStatements.S_wpc_heesch_problem
import Mathlib.Analysis.Convex.Strict

namespace OMA.R_wpc_heesch_problem_R1

/-- Strictly convex planar figures cannot be surrounded by even a single corona of
congruent copies (their Heesch number is zero). -/
def H1 : Prop :=
  ∀ S : Set OMA.S_wpc_heesch_problem.Plane,
    OMA.S_wpc_heesch_problem.IsFigure S →
    StrictConvex ℝ S →
    ¬ OMA.S_wpc_heesch_problem.CanSurround S 1

/-- Uniform upper bound on the Heesch number of non-tiling convex planar figures
whose boundary is not strictly convex (such as convex polygons and flat-sided convex disks). -/
def H2 : Prop :=
  ∃ bound : ℕ, ∀ S : Set OMA.S_wpc_heesch_problem.Plane,
    OMA.S_wpc_heesch_problem.IsFigure S →
    Convex ℝ S →
    ¬ StrictConvex ℝ S →
    ¬ OMA.S_wpc_heesch_problem.TilesPlane S →
    ∀ n : ℕ, OMA.S_wpc_heesch_problem.CanSurround S n → n ≤ bound

/-- Uniform upper bound on the Heesch number of non-tiling non-convex planar figures. -/
def H3 : Prop :=
  ∃ bound : ℕ, ∀ S : Set OMA.S_wpc_heesch_problem.Plane,
    OMA.S_wpc_heesch_problem.IsFigure S →
    ¬ Convex ℝ S →
    ¬ OMA.S_wpc_heesch_problem.TilesPlane S →
    ∀ n : ℕ, OMA.S_wpc_heesch_problem.CanSurround S n → n ≤ bound

lemma tilesThrough_mono (layers : ℕ → Set (Set OMA.S_wpc_heesch_problem.Plane))
    {m n : ℕ} (hmn : m ≤ n) :
    OMA.S_wpc_heesch_problem.tilesThrough layers m ⊆
      OMA.S_wpc_heesch_problem.tilesThrough layers n := by
  intro U hU
  rw [OMA.S_wpc_heesch_problem.tilesThrough, Set.mem_iUnion₂] at hU ⊢
  rcases hU with ⟨i, hi, hUi⟩
  exact ⟨i, le_trans hi hmn, hUi⟩

lemma isPacking_mono {S : Set OMA.S_wpc_heesch_problem.Plane}
    {T₁ T₂ : Set (Set OMA.S_wpc_heesch_problem.Plane)}
    (hsub : T₁ ⊆ T₂) (hpack : OMA.S_wpc_heesch_problem.IsPacking S T₂) :
    OMA.S_wpc_heesch_problem.IsPacking S T₁ :=
  ⟨fun U hU => hpack.1 U (hsub hU), hpack.2.mono hsub⟩

lemma canSurround_mono {S : Set OMA.S_wpc_heesch_problem.Plane}
    {m n : ℕ} (hmn : m ≤ n)
    (h : OMA.S_wpc_heesch_problem.CanSurround S n) :
    OMA.S_wpc_heesch_problem.CanSurround S m := by
  rcases h with ⟨layers, h0, hfin, hpack, hstep⟩
  exact ⟨layers, h0, fun i hi => hfin i (le_trans hi hmn),
    isPacking_mono (tilesThrough_mono layers hmn) hpack,
    fun i hi => hstep i (lt_of_lt_of_le hi hmn)⟩

lemma eq_zero_of_strictConvex (h1 : H1)
    {S : Set OMA.S_wpc_heesch_problem.Plane}
    (hfig : OMA.S_wpc_heesch_problem.IsFigure S)
    (hsc : StrictConvex ℝ S)
    {n : ℕ} (hsurr : OMA.S_wpc_heesch_problem.CanSurround S n) :
    n = 0 := by
  by_contra hn
  have h1le : 1 ≤ n := Nat.pos_of_ne_zero hn
  exact h1 S hfig hsc (canSurround_mono h1le hsurr)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wpc_heesch_problem.main := by
  intro h1 h2 h3
  rcases h2 with ⟨b₂, hb₂⟩
  rcases h3 with ⟨b₃, hb₃⟩
  refine ⟨max b₂ b₃, fun S hfig hnotile n hsurr => ?_⟩
  by_cases hconv : Convex ℝ S
  · by_cases hsc : StrictConvex ℝ S
    · rw [eq_zero_of_strictConvex h1 hfig hsc hsurr]
      exact Nat.zero_le _
    · exact le_trans (hb₂ S hfig hconv hsc hnotile n hsurr) (le_max_left b₂ b₃)
  · exact le_trans (hb₃ S hfig hconv hnotile n hsurr) (le_max_right b₂ b₃)

end OMA.R_wpc_heesch_problem_R1
