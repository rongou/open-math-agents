import OMAStatements.S_mo_182423
import Mathlib

/-!
# Baire supersmooth functions are polynomial on a dense open set

Let B_j be a countable topological base and write n as a pair (j,k).
If the n-th derivative is nonzero somewhere in B_j, choose a_n to
make its scaled absolute value at least two at one such point. The
hypothesis says that the scaled derivatives tend to zero residually.
The closed sets where the bound one holds from some index onward
therefore cover a dense Gδ set, so the union of their interiors is
dense. Inside any one such interior choose B_j around the specified
point. Choosing k large forces the derivative at n=pair(j,k) to
vanish throughout B_j. Taylor's theorem gives an actual polynomial
on a neighborhood of the point.

This proves the Baire-category assertion registered in the statement.
Source: https://mathoverflow.net/questions/182423
-/

namespace SmoothDiagonal

open Filter Set Topology

/-- A single sequence of multipliers tests each basic neighborhood at an
arbitrarily late index. Baire's theorem makes the pointwise tail bound uniform
on a dense union of open sets. -/
theorem vanishes_locally {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
    [BaireSpace X] (D : ℕ → X → ℝ) (hc : ∀ n, Continuous (D n))
    (hyp : ∀ a : ℕ → ℝ, ∀ᶠ x in residual X, Tendsto (fun n => a n*D n x) atTop (𝓝 0)) :
    Dense {x : X | ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ∃ n : ℕ, ∀ y ∈ W, D n y=0} := by
  classical
  obtain ⟨B,hB⟩ := TopologicalSpace.exists_seq_basis X
  let E (n : ℕ) := ∃ y : X, y ∈ B n.unpair.1 ∧ D n y ≠ 0
  let a (n : ℕ) : ℝ := if h : E n then 2 / D n h.choose else 0
  have test (n : ℕ) (h : E n) : ∃ y ∈ B n.unpair.1, 1 < |a n * D n y| := by
    obtain ⟨hu,hn⟩ := h.choose_spec
    refine ⟨h.choose,hu,?_⟩
    simp [a,dif_pos h,div_mul_cancel₀ _ hn]
    <;> norm_num
  let C (k : ℕ) : Set X := {x | ∀ n ≥ k, |a n*D n x| ≤ 1}
  have closed (k : ℕ) : IsClosed (C k) := by
    have e : C k = ⋂ n : ℕ, ⋂ _h : k≤n, {x : X | |a n*D n x| ≤ 1} := by
      ext; simp [C]
    rw [e]; exact isClosed_iInter fun n => isClosed_iInter fun _ =>
      isClosed_le (continuous_const.mul (hc n)).abs continuous_const
  have res : (⋃ k, C k) ∈ residual X := by
    filter_upwards [hyp a] with x hx
    have he := (Metric.tendsto_nhds.mp hx) 1 zero_lt_one
    obtain ⟨k,hk⟩ := eventually_atTop.mp he
    apply mem_iUnion.mpr
    exact ⟨k,fun n hn => (by simpa [Real.dist_eq] using (hk n hn).le)⟩
  obtain ⟨S,hS,hG,hD⟩ := mem_residual.mp res
  apply (hG.dense_iUnion_interior_of_closed hD closed hS).mono
  intro x hx
  obtain ⟨k,hx⟩ := mem_iUnion.mp hx
  obtain ⟨W,hW,hwx,hsub⟩ := hB.isOpen_iff.mp isOpen_interior x hx
  obtain ⟨j,rfl⟩ := hW
  let n := Nat.pair j k
  have hn : k ≤ n := Nat.right_le_pair _ _
  have e : n.unpair.1=j := by simp [n]
  refine ⟨B j, hB.isOpen (mem_range_self _), hwx, n, ?_⟩
  intro y hy
  by_contra bad
  have hit : E n := ⟨y,e.symm ▸ hy,bad⟩
  obtain ⟨z,hz,hh⟩ := test n hit
  rw [e] at hz
  exact (not_lt_of_ge (show |a n*D n z| ≤ 1 from (interior_subset (hsub hz)) n hn)) hh

end SmoothDiagonal

namespace SmoothDiagonal
open Set Filter Topology
open scoped ContDiff

/-- A single identically vanishing derivative on an interval makes the
Taylor polynomial about any point of that interval exact throughout it. -/
lemma polynomial_piece {a b c d x₀ : ℝ} {f : ℝ → ℝ} {n : ℕ}
    (hs : ContDiffOn ℝ ∞ f (Ioo c d)) (hx₀ : x₀ ∈ Ioo a b)
    (sub : Ioo a b ⊆ Ioo c d)
    (van : ∀ x ∈ Ioo a b, iteratedDerivWithin n f (Ioo c d) x=0) :
    ∃ p : Polynomial ℝ, EqOn f p.eval (Ioo a b) := by
  cases n with
  | zero =>
    refine ⟨0,fun x hx => ?_⟩
    simpa using van x hx
  | succ k =>
    let p : Polynomial ℝ := ∑ j ∈ Finset.range (k+1),
      Polynomial.C ((j.factorial:ℝ)⁻¹ * iteratedDeriv j f x₀) *
        (Polynomial.X-Polynomial.C x₀)^j
    have smooth (z : ℝ) (hz : z ∈ Ioo a b) (j : ℕ) : ContDiffAt ℝ j f z :=
      (contDiffOn_infty.mp hs j).contDiffAt (isOpen_Ioo.mem_nhds (sub hz))
    have taylor (u : Set ℝ) (hu : UniqueDiffOn ℝ u) (hu₀ : x₀ ∈ u) (x : ℝ) :
        p.eval x = taylorWithinEval f k u x₀ x := by
      rw [taylor_within_apply]
      simp only [p,Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,smul_eq_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [iteratedDerivWithin_eq_iteratedDeriv hu (smooth _ hx₀ j) hu₀]
      ring
    refine ⟨p,fun x hx => ?_⟩
    by_cases eq : x₀=x
    · subst x
      exact (taylorWithinEval_self f k univ x₀).symm.trans
        (taylor univ uniqueDiffOn_univ (mem_univ _) x₀).symm
    have inside : uIcc x₀ x ⊆ Ioo a b := fun z hz =>
      ⟨(lt_min hx₀.1 hx.1).trans_le hz.1,hz.2.trans_lt (max_lt hx₀.2 hx.2)⟩
    have hs' : ContDiffOn ℝ (k+1) f (uIcc x₀ x) := by
      simpa only [Nat.cast_succ] using (contDiffOn_infty.mp hs (k+1)).mono (inside.trans sub)
    obtain ⟨z,hz,hz'⟩ := taylor_mean_remainder_lagrange_iteratedDeriv eq hs'
    have hzi := inside (uIoo_subset_uIcc_self hz)
    have zero : iteratedDeriv (k+1) f z = 0 :=
      (iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioo.uniqueDiffOn
        (smooth _ hzi _) (sub hzi)).symm.trans (van _ hzi)
    rw [zero, zero_mul, zero_div, sub_eq_zero] at hz'
    exact hz'.trans (taylor _ (uniqueDiffOn_uIcc eq) left_mem_uIcc x).symm

end SmoothDiagonal

open Filter Set Topology SmoothDiagonal
open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_182423.main := by
  intro c d f _ hs hyp
  let V := Ioo c d
  let D (n : ℕ) (x : V) : ℝ := iteratedDerivWithin n f V x
  letI : BaireSpace V := isOpen_Ioo.baireSpace
  have hC (n : ℕ) : Continuous (D n) :=
    continuousOn_iff_continuous_restrict.mp ((contDiffOn_infty.mp hs n).continuousOn_iteratedDerivWithin
      (m:=n) le_rfl isOpen_Ioo.uniqueDiffOn)
  apply (vanishes_locally D hC hyp).mono
  rintro x ⟨W,hW,hx,n,hvan⟩
  have op : IsOpen (Subtype.val '' W : Set ℝ) := isOpen_Ioo.isOpenMap_subtype_val _ hW
  obtain ⟨a,b,hab,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (op.mem_nhds (mem_image_of_mem _ hx))
  have sub : Ioo a b ⊆ Ioo c d := by
    intro y hy
    obtain ⟨t,_,rfl⟩ := hsub hy
    exact t.property
  have hv : ∀ t ∈ Ioo a b, iteratedDerivWithin n f (Ioo c d) t=0 := by
    intro y hy
    obtain ⟨t,ht,rfl⟩ := hsub hy
    exact hvan t ht
  obtain ⟨p,hp⟩ := polynomial_piece hs hab sub hv
  exact ⟨a,b,p,hab,sub,hp⟩
