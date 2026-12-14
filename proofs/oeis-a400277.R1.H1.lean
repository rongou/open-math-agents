import OMAReductions.R_oeis_a400277_R1
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Continuous real algebraic branches in OEIS A400277

Credit: @bhcir. Source: https://oeis.org/A400277

Factor the largest power of Y from a polynomial relation to obtain eventual sign stability.
A polynomial envelope follows from the Cauchy root bound. Each iterated forward difference
has another algebraic relation, using polynomial translation and the ring of real germs.
At integral samples a strict sign gives a gap of one. Comparing with the polynomial envelope
forces a sufficiently high difference to vanish. Newton interpolation then gives an
integer-valued rational polynomial on a translated tail.

The rational-polynomial case below is the previously merged proof by @Air-crypto,
from proofs/oeis-a400277.R1.H2.lean in https://github.com/lefttosolve2/open-math-agents/pull/175401.
-/

open Polynomial Filter Set
open scoped Polynomial.Bivariate
namespace OMA.S_oeis_a400277


namespace BranchProgress
noncomputable section

private theorem cont_curve (q : ℝ[X][Y]) (f : ℝ → ℝ) {S : Set ℝ} (hf : ContinuousOn f S) :
    ContinuousOn (fun x => q.evalEval x (f x)) S := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb => simpa only [evalEval_add, Pi.add_def] using ha.add hb
  | monomial n a =>
      have h := (a.continuous.continuousOn (s := S)).mul (hf.pow n)
      simpa only [← C_mul_X_pow_eq_monomial, evalEval_mul, evalEval_C, evalEval_pow, evalEval_X, Pi.mul_def, Pi.pow_def] using h

theorem branch_sign (f : ℝ → ℝ) (hc : Branches.Curve f) (T : ℝ) (hf : ContinuousOn f (Ici T)) :
    (∀ᶠ x in atTop, f x = 0) ∨ (∀ᶠ x in atTop, f x < 0) ∨ (∀ᶠ x in atTop, 0 < f x) := by
  obtain ⟨P,hP,hrel⟩ := hc
  obtain ⟨q,he,hnq⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP (0 : ℝ[X])
  have hqc : q.coeff 0 ≠ 0 := by
    intro h
    apply hnq
    apply dvd_iff_isRoot.mpr
    simpa only [Polynomial.IsRoot, ← coeff_zero_eq_eval_zero] using h
  obtain ⟨D,hD⟩ := (Polynomial.finite_setOfPred_isRoot hqc).bddAbove
  obtain ⟨E,hE⟩ := eventually_atTop.1 hrel
  let B := max T (max (D+1) E)
  let S := Ici B
  have hT : T ≤ B := le_max_left _ _
  have hD' : D < B := by dsimp [B]; grind
  have hE' : E ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ici
  have hfB : ContinuousOn f S := hf.mono (Ici_subset_Ici.mpr hT)
  let F (x : S) := f x
  let G (x : S) : ℝ := q.evalEval (x : ℝ) (f x)
  have hF : Continuous F := continuousOn_iff_continuous_domRestrict.mp hfB
  have hG : Continuous G := continuousOn_iff_continuous_domRestrict.mp (cont_curve q f hfB)
  have hpair (x : S) : F x = 0 ↔ G x ≠ 0 := by
    constructor
    · intro hz
      have hroot : ¬(q.coeff 0).IsRoot (x : ℝ) := fun h => (not_le.mpr (hD'.trans_le x.property)) (hD h)
      change q.evalEval (x : ℝ) (f x) ≠ 0
      change f x = 0 at hz
      simpa [hz, Polynomial.evalEval, Polynomial.IsRoot, ← coeff_zero_eq_eval_zero] using hroot
    · intro h
      by_contra hne
      have heq := hE (x : ℝ) (hE'.trans x.property)
      rw [he] at heq
      simpa [evalEval_mul,evalEval_pow,evalEval_X,show f (x:ℝ) ≠ 0 from hne,
        show q.evalEval (x:ℝ) (f x) ≠ 0 from h] using heq
  have hsets : {x : S | F x = 0}ᶜ = {x : S | G x = 0} := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, hpair, not_not]
  have hcl : IsClopen {x : S | F x = 0} := by
    constructor
    · exact isClosed_eq hF continuous_const
    · apply isClosed_compl_iff.mp
      rw [hsets]
      exact isClosed_eq hG continuous_const
  rcases isClopen_iff.mp hcl with hzero|hall
  · have hnon (x : S) : F x ≠ 0 := fun h => by
      have hmem : x ∈ {y | F y = 0} := h
      rw [hzero] at hmem
      exact hmem
    by_cases hneg : ∃ x : S, F x < 0
    · obtain ⟨u,hu⟩ := hneg
      right; left
      apply eventually_atTop.2
      refine ⟨B,fun x hx => ?_⟩
      let v : S := ⟨x,hx⟩
      change F v < 0
      by_contra! h
      obtain ⟨w,hw⟩ := intermediate_value_univ u v hF (show 0 ∈ Icc (F u) (F v) from ⟨hu.le,h⟩)
      exact hnon w hw
    · right; right
      apply eventually_atTop.2
      refine ⟨B,fun x hx => ?_⟩
      let v : S := ⟨x,hx⟩
      exact lt_of_le_of_ne (le_of_not_gt (fun h => hneg ⟨v,h⟩)) (hnon v).symm
  · left
    apply eventually_atTop.2
    refine ⟨B,fun x hx => ?_⟩
    let v : S := ⟨x,hx⟩
    change v ∈ {y | F y = 0}
    rw [hall]; trivial

end
end BranchProgress
end OMA.S_oeis_a400277

open Polynomial Filter Set
open scoped Polynomial.Bivariate
namespace OMA.S_oeis_a400277


namespace BranchDifference
open Filter
noncomputable section

private abbrev Tail := Germ (atTop : Filter ℝ) ℝ

private def oneEval : ℝ[X] →+* (ℝ → ℝ) where
  toFun p x := p.eval x
  map_one' := by ext; simp
  map_zero' := by ext; simp
  map_add' p q := by ext; simp
  map_mul' p q := by ext; simp

private def bothEval (f : ℝ → ℝ) : ℝ[X][Y] →+* (ℝ → ℝ) where
  toFun p x := p.evalEval x (f x)
  map_one' := by ext; simp [evalEval_one]
  map_zero' := by ext; simp [evalEval_zero]
  map_add' p q := by ext; simp [evalEval_add]
  map_mul' p q := by ext; simp [evalEval_mul]

private noncomputable local instance : Algebra ℝ[X] Tail :=
  ((Germ.coeRingHom atTop).comp oneEval).toAlgebra

private theorem eval_germ (f : ℝ → ℝ) :
    (aeval (R := ℝ[X]) (Germ.ofFun (l := atTop) f)).toRingHom =
      (Germ.coeRingHom atTop).comp (bothEval f) := by
  apply Polynomial.ringHom_ext
  · intro p
    change aeval (Germ.ofFun (l := atTop) f) (C p) = _
    rw [aeval_C]
    change Germ.ofFun (fun x : ℝ => p.eval x) = Germ.ofFun (fun x : ℝ => (C p).evalEval x (f x))
    apply Germ.coe_eq.mpr
    exact Filter.Eventually.of_forall (fun x => (evalEval_C x (f x) p).symm)
  · change aeval (Germ.ofFun (l := atTop) f) X = _
    rw [aeval_X]
    change Germ.ofFun f = Germ.ofFun (fun x : ℝ => (X : ℝ[X][Y]).evalEval x (f x))
    apply Germ.coe_eq.mpr
    exact Filter.Eventually.of_forall (fun x => (evalEval_X x (f x)).symm)

private theorem curve_iff_germ (f : ℝ → ℝ) :
    Branches.Curve f ↔ IsAlgebraic ℝ[X] (Germ.ofFun (l := atTop) f) := by
  have h (p : ℝ[X][Y]) : aeval (Germ.ofFun (l := atTop) f) p = 0 ↔
      ∀ᶠ x in atTop, p.evalEval x (f x) = 0 := by
    change ((aeval (R := ℝ[X]) (Germ.ofFun (l := atTop) f)).toRingHom) p = 0 ↔ _
    rw [eval_germ]
    exact Germ.coe_eq
  constructor
  · rintro ⟨p,hp,he⟩
    exact ⟨p,hp,(h p).mpr he⟩
  · rintro ⟨p,hp,he⟩
    exact ⟨p,hp,(h p).mp he⟩

theorem curve_sub {f g : ℝ → ℝ} (hf : Branches.Curve f) (hg : Branches.Curve g) :
    Branches.Curve (fun x => f x - g x) := by
  apply (curve_iff_germ _).mpr
  exact ((curve_iff_germ _).mp hf).sub ((curve_iff_germ _).mp hg)

theorem curve_translate {f : ℝ → ℝ} (hf : Branches.Curve f) (r : ℝ) :
    Branches.Curve (fun x => f (x+r)) := by
  obtain ⟨p,hp,he⟩ := hf
  let φ := (taylorAlgHom r).toRingHom
  have hinj : Function.Injective φ := taylor_injective r
  refine ⟨p.map φ, (Polynomial.map_ne_zero_iff hinj).mpr hp, ?_⟩
  have ev (P : ℝ[X][Y]) (x y : ℝ) : (P.map φ).evalEval x y = P.evalEval (x+r) y := by
    induction P using Polynomial.induction_on' with
    | add a b ha hb => simp only [Polynomial.map_add,evalEval_add,ha,hb]
    | monomial n a =>
        simp only [← C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_pow, Polynomial.map_X, evalEval_mul, evalEval_C, evalEval_pow, evalEval_X]
        rw [show φ a = taylor r a by rfl, taylor_eval]
  obtain ⟨b,hb⟩ := eventually_atTop.1 he
  refine eventually_atTop.2 ⟨b-r,fun x hx => ?_⟩
  rw [ev]
  exact hb _ (by linarith)

theorem iterated_difference_curve (f : ℝ → ℝ) (hf : Branches.Curve f) (k : ℕ) :
    Branches.Curve ((fwdDiff (1:ℝ))^[k] f) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact curve_sub (curve_translate ih 1) ih

end
end BranchDifference
end OMA.S_oeis_a400277

open Polynomial Filter Set
open scoped Polynomial.Bivariate
namespace OMA.S_oeis_a400277


namespace BranchGrowth
open scoped NNReal
noncomputable section

private theorem coeff_lower (q : ℝ[X]) (hq : q ≠ 0) :
    ∃ e : ℝ, 0 < e ∧ ∀ᶠ x in atTop, e ≤ |q.eval x| := by
  by_cases h : 0 < q.natDegree
  · exact ⟨1,by norm_num,(q.abs_tendsto_atTop (natDegree_pos_iff_degree_pos.mp h)).eventually_ge_atTop 1⟩
  · have hh := eq_C_of_natDegree_eq_zero (p:=q) (by omega)
    have hv : q.coeff 0 ≠ 0 := fun z => hq (hh.trans (by rw [z,map_zero]))
    exact ⟨_,abs_pos.mpr hv, Filter.Eventually.of_forall (fun x => by
      conv_rhs => rw [hh,eval_C])⟩

theorem curve_polynomial_envelope (f : ℝ → ℝ) (hc : Branches.Curve f) :
    ∃ M : ℝ[X], ∀ᶠ x in atTop, |f x| ≤ M.eval x := by
  obtain ⟨P,hP,hval⟩ := hc
  obtain ⟨e,he,hlo⟩ := coeff_lower P.leadingCoeff (leadingCoeff_ne_zero.mpr hP)
  let I := Finset.range P.natDegree
  let M : ℝ[X] := ∑ i ∈ I, ((P.coeff i)^2 + 1)
  refine ⟨M * C e⁻¹ + 1, ?_⟩
  filter_upwards [hval,hlo] with x hx hex
  let φ := evalRingHom x
  let p := P.map φ
  have hc0 : φ P.leadingCoeff ≠ 0 := by
    change P.leadingCoeff.eval x ≠ 0
    exact abs_pos.mp (he.trans_le hex)
  have hlc : p.leadingCoeff = φ P.leadingCoeff := leadingCoeff_map_of_leadingCoeff_ne_zero _ hc0
  have hd : p.natDegree = P.natDegree := natDegree_eq_natDegree (degree_map_eq_of_leadingCoeff_ne_zero _ hc0)
  have hp : p ≠ 0 := leadingCoeff_ne_zero.mp (hlc ▸ hc0)
  have hr : p.IsRoot (f x) := by simpa only [p,φ,Polynomial.IsRoot,map_evalRingHom_eval] using hx
  have hsum : M.eval x = ∑ i ∈ I, ((P.coeff i).eval x ^ 2 + 1) := by
    simp [M,eval_finsetSum,eval_add,eval_pow]
  have hnon : 0 ≤ M.eval x := by rw [hsum]; positivity
  let B : ℝ≥0 := ⟨M.eval x,hnon⟩
  have hs : (Finset.range p.natDegree).sup (fun i => ‖p.coeff i‖₊) ≤ B := by
    apply Finset.sup_le
    intro i hi
    have hi' : i ∈ I := by simpa [I,hd] using hi
    change ‖p.coeff i‖ ≤ M.eval x
    rw [hsum]
    have hle := Finset.single_le_sum (f:=fun j => ((P.coeff j).eval x)^2+1)
      (fun j _ => by positivity) hi'
    apply le_trans _ hle
    change ‖(P.map φ).coeff i‖ ≤ _
    rw [coeff_map, Real.norm_eq_abs]
    change |(P.coeff i).eval x| ≤ (P.coeff i).eval x^2+1
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg ((P.coeff i).eval x - 1/2),sq_nonneg ((P.coeff i).eval x + 1/2)]
  let L : ℝ≥0 := ⟨e,he.le⟩
  have hL : L ≤ ‖p.leadingCoeff‖₊ := by
    change e ≤ ‖p.leadingCoeff‖
    rw [hlc, Real.norm_eq_abs]; exact hex
  have hcb := hr.norm_lt_cauchyBound hp
  rw [cauchyBound] at hcb
  have hdiv : (Finset.range p.natDegree).sup (fun i => ‖p.coeff i‖₊) / ‖p.leadingCoeff‖₊ ≤ B/L :=
    div_le_div₀ (by exact zero_le) hs (show 0 < L from he) hL
  have hb : ‖f x‖₊ ≤ B/L+1 := hcb.le.trans (add_le_add hdiv (le_refl 1))
  have := (show ‖f x‖ ≤ (B : ℝ)/(L:ℝ)+1 by exact_mod_cast hb)
  change ‖f x‖ ≤ M.eval x / e + 1 at this
  simpa [eval_add,eval_mul,Real.norm_eq_abs,div_eq_mul_inv] using this

end
end BranchGrowth
end OMA.S_oeis_a400277


open Polynomial Finset Function
open scoped fwdDiff
namespace BranchProgress

theorem polynomial_of_vanishing_differences (u : ℕ → ℤ) (d : ℕ)
    (hz : (fwdDiff (1:ℕ))^[d] u = 0) :
    ∃ P : ℚ[X], ∀ n : ℕ, P.eval (n : ℚ) = (u n : ℚ) := by
  have high (k : ℕ) (hk : d ≤ k) : (fwdDiff (1:ℕ))^[k] u = 0 := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hk
    clear hk
    induction t with
    | zero => simpa using hz
    | succ t ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply', ih]
      ext x
      simp [fwdDiff]
  let term (n k : ℕ) : ℤ := n.choose k • (fwdDiff (1:ℕ))^[k] u 0
  have trunc (n : ℕ) : u n = ∑ k ∈ range d, term n k := by
    have hn : u n = ∑ k ∈ range (n+1), term n k := by
      simpa [term] using shift_eq_sum_fwdDiff_iter (1:ℕ) u n 0
    rw [hn]
    rcases le_total (n+1) d with h|h
    · apply sum_subset (range_mono h)
      intro k _ hk
      have hkn : n < k := by simpa using (not_lt.mp (fun h => hk (mem_range.mpr h)))
      simp [term, Nat.choose_eq_zero_of_lt hkn]
    · symm
      apply sum_subset (range_mono h)
      intro k _ hk
      have hdk := not_lt.mp (fun h => hk (mem_range.mpr h))
      simp [term, high k hdk]
  refine ⟨∑ k ∈ range d, C ((((fwdDiff (1:ℕ))^[k] u 0 : ℤ) : ℚ) / (k.factorial : ℚ)) *
    descPochhammer ℚ k, ?_⟩
  intro n
  conv_rhs => rw [trunc n]
  simp only [eval_finsetSum, eval_mul, eval_C, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [term, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  rw [Nat.cast_choose_eq_descPochhammer_div]
  ring

end BranchProgress

open Filter Function Polynomial
namespace BranchSequence

theorem diff_forces_growth (u : ℕ → ℝ) (hu : ∀ᶠ n in atTop, 1 ≤ fwdDiff (1:ℕ) u n) :
    Tendsto u atTop atTop := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hu
  have step (n : ℕ) : u N + (n:ℝ) ≤ u (N+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := hN (N+n) (Nat.le_add_right _ _)
      change 1 ≤ u ((N+n)+1) - u (N+n) at h
      rw [Nat.cast_succ, ← Nat.add_assoc]
      linarith
  apply tendsto_atTop.2
  intro c
  obtain ⟨m,hm⟩ := exists_nat_gt (c-u N)
  refine eventually_atTop.2 ⟨N+m,fun n hn => ?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ n by omega)
  have hj : (m:ℝ) ≤ (j:ℝ) := by exact_mod_cast (show m ≤ j by omega)
  linarith [step j]

theorem high_difference_positive (u : ℕ → ℝ) (k : ℕ)
    (h : ∀ᶠ n in atTop, 1 ≤ ((fwdDiff (1:ℕ))^[k] u) n) : ∀ᶠ n in atTop, 1 ≤ u n := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at h
    exact ih ((diff_forces_growth _ h).eventually_ge_atTop 1)

theorem sample_diff (f : ℝ → ℝ) (k n : ℕ) :
    ((fwdDiff (1:ℕ))^[k] (fun j : ℕ => f j)) n = ((fwdDiff (1:ℝ))^[k] f) n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', fwdDiff, ih, Nat.cast_add, Nat.cast_one]

theorem diff_sub (u v : ℕ → ℝ) (k n : ℕ) :
    ((fwdDiff (1:ℕ))^[k] (fun j => u j-v j)) n =
       ((fwdDiff (1:ℕ))^[k] u) n - ((fwdDiff (1:ℕ))^[k] v) n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', fwdDiff, ih]; ring

theorem diff_integer (u : ℕ → ℝ) (h : ∀ᶠ n in atTop, ∃ z : ℤ, u n = z) (k : ℕ) :
    ∀ᶠ n in atTop, ∃ z : ℤ, ((fwdDiff (1:ℕ))^[k] u) n = z := by
  induction k with
  | zero => exact h
  | succ k ih =>
    obtain ⟨N,hN⟩ := eventually_atTop.mp ih
    refine eventually_atTop.mpr ⟨N,fun n hn => ?_⟩
    obtain ⟨a,ha⟩ := hN n hn
    obtain ⟨b,hb⟩ := hN (n+1) (by omega)
    exact ⟨b-a,by rw [Function.iterate_succ_apply']; change _ - _ = _; rw [ha,hb,Int.cast_sub]⟩


end BranchSequence
namespace OMA.S_oeis_a400277.FinalStep
open Filter Polynomial Set Function
open BranchDifference OMA.S_oeis_a400277.BranchProgress BranchGrowth
open _root_.BranchSequence

private theorem comparisons_impossible (u v : ℕ → ℝ) (k : ℕ) (hb : ∀ᶠ n in atTop, u n ≤ v n)
    (hd : ∀ᶠ n in atTop, 1 ≤ ((fwdDiff (1:ℕ))^[k] u) n - ((fwdDiff (1:ℕ))^[k] v) n) : False := by
  have clash := high_difference_positive (fun n => u n-v n) k (by
    filter_upwards [hd] with n h
    rwa [diff_sub])
  obtain ⟨j,hj,hb'⟩ := (clash.and hb).exists
  linarith

private theorem diff_cont (f : ℝ → ℝ) (T : ℝ) (hf : ContinuousOn f (Ici T)) (k : ℕ) :
    ContinuousOn ((fwdDiff (1:ℝ))^[k] f) (Ici T) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hmap : MapsTo (fun x : ℝ => x+1) (Ici T) (Ici T) := by
      intro x hx; change T ≤ x+1; exact le_trans hx (by linarith)
    exact (ih.comp (continuous_id.add continuous_const).continuousOn hmap).sub ih

theorem some_difference_vanishes (f : ℝ → ℝ) (hc : Branches.Curve f) (T : ℝ)
    (hf : ContinuousOn f (Ici T)) (hi : ∀ᶠ n : ℕ in atTop, ∃ z : ℤ, f n = z) :
    ∃ k : ℕ, ∀ᶠ n : ℕ in atTop, ((fwdDiff (1:ℕ))^[k] (fun j : ℕ => f j)) n = 0 := by
  obtain ⟨P,hP⟩ := curve_polynomial_envelope f hc
  let k := P.natDegree+1
  let u (n : ℕ) := f n
  have hi' := diff_integer u hi k
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have env := ht.eventually hP
  have hz (Q : ℝ[X]) (hl : Q.natDegree < k) :
      (fwdDiff (1:ℕ))^[k] (fun n : ℕ => Q.eval (n:ℝ)) = 0 := by
    ext n
    exact (sample_diff (fun x : ℝ => Q.eval x) k n).trans (congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hl) (n:ℝ))
  have hp := hz P (by dsimp [k]; omega)
  have hm := hz (-P) (by simp [k])
  rcases branch_sign _ (iterated_difference_curve f hc k) T (diff_cont f T hf k) with h|h|h
  · exact ⟨k, (ht.eventually h).mono (fun n hn => (sample_diff f k n).trans hn)⟩
  · exfalso
    apply comparisons_impossible (fun n : ℕ => (-P).eval (n:ℝ)) u k
    · filter_upwards [env] with n hn
      simpa [u] using (abs_le.mp hn).1
    · filter_upwards [ht.eventually h,hi'] with n hn hI
      obtain ⟨z,hz'⟩ := hI
      have hn' : ((fwdDiff (1:ℕ))^[k] u) n < 0 := by simpa only [u,sample_diff] using hn
      rw [hz'] at hn'
      have neg : z ≤ -1 := by
        have hzneg : z < 0 := by exact_mod_cast hn'
        omega
      rw [hm,Pi.zero_apply,zero_sub,hz']
      exact_mod_cast (show 1 ≤ -z by omega)
  · exfalso
    apply comparisons_impossible u (fun n : ℕ => P.eval (n:ℝ)) k
    · filter_upwards [env] with n hn
      exact (abs_le.mp hn).2
    · filter_upwards [ht.eventually h,hi'] with n hn hI
      obtain ⟨z,hz'⟩ := hI
      have hn' : 0 < ((fwdDiff (1:ℕ))^[k] u) n := by simpa only [u,sample_diff] using hn
      rw [hz'] at hn'
      have pos : 1 ≤ z := by
        have hzpos : 0 < z := by exact_mod_cast hn'
        omega
      rw [hp,Pi.zero_apply,sub_zero,hz']
      exact_mod_cast pos

end OMA.S_oeis_a400277.FinalStep

namespace OMA.S_oeis_a400277.FinalStep
open Filter Polynomial Set Function

private theorem cast_diff_shift (u : ℕ → ℤ) (F : ℕ → ℝ) (N : ℕ) (h : ∀ n, (u n : ℝ) = F (N+n)) (k n : ℕ) :
    ((((fwdDiff (1:ℕ))^[k] u) n : ℤ) : ℝ) = ((fwdDiff (1:ℕ))^[k] F) (N+n) := by
  induction k generalizing n with
  | zero => exact h n
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    change (((_ - _ : ℤ) : ℝ)) = _ - _
    rw [Int.cast_sub,ih,ih]
    simp only [Nat.add_assoc]

theorem integer_polynomial_tail (f : ℝ → ℝ) (hc : Branches.Curve f) (T : ℝ)
    (hf : ContinuousOn f (Ici T)) (hi : ∀ᶠ n : ℕ in atTop, ∃ z : ℤ, f n = z) :
    ∃ (N : ℕ) (P : ℚ[X]), (∀ j : ℕ, ∃ z : ℤ, P.eval (j:ℚ) = (z:ℚ)) ∧
        ∀ n : ℕ, f ((N+n : ℕ):ℝ) = ((P.eval (n:ℚ) : ℚ) : ℝ) := by
  obtain ⟨k,hk⟩ := some_difference_vanishes f hc T hf hi
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hi.and hk)
  choose u hu using fun n : ℕ => (hN (N+n) (Nat.le_add_right _ _)).1
  have hz : (fwdDiff (1:ℕ))^[k] u = 0 := by
    funext n
    have e := cast_diff_shift u (fun j : ℕ => f j) N (fun j => (hu j).symm) k n
    rw [(hN _ (Nat.le_add_right N n)).2] at e
    exact_mod_cast e
  obtain ⟨P,hP⟩ := _root_.BranchProgress.polynomial_of_vanishing_differences u k hz
  exact ⟨N,P,fun j => ⟨u j,hP j⟩,fun n => by rw [hP n,hu n]; norm_cast⟩

theorem lift_progression
    (H₂ : ∀ Q : ℚ[X], 0 < Q.natDegree → 0 < Q.leadingCoeff →
        (∀ j : ℕ, ∃ z : ℤ, Q.eval (j:ℚ)=(z:ℚ)) →
        ∃ a d : ℕ, 0 < d ∧ ∀ k : ℕ, ∃ n : ℕ,
          Q.eval ((a+d*k:ℕ):ℚ)=(n:ℚ) ∧ 1<n ∧ ¬n.Prime ∧ remainder n≠4)
    (f : ℝ → ℝ) (hc : Branches.Curve f) (T : ℝ) (hf : ContinuousOn f (Ici T))
    (hi : ∀ᶠ j : ℕ in atTop, ∃ z : ℤ, f j=(z:ℝ))
    (hub : ∀ b M : ℕ, ∃ j≥M, (b:ℝ)<f (j:ℕ)) :
    ∃ a d : ℕ, 0 < d ∧ ∀ k : ℕ, ∃ n : ℕ,
      f ((a+d*k:ℕ):ℝ)=(n:ℝ) ∧ 1<n ∧ ¬n.Prime ∧ remainder n≠4 := by
  obtain ⟨N,P,hI,hP⟩ := integer_polynomial_tail f hc T hf hi
  have grows (b m : ℕ) : ∃ j ≥ m, (b:ℚ) < P.eval (j:ℚ) := by
    obtain ⟨j,hj,hh⟩ := hub b (N+m)
    have he : N+(j-N)=j := by omega
    rw [← he,hP] at hh
    exact ⟨j-N,by omega,by exact_mod_cast hh⟩
  have hdeg : 0 < P.natDegree := by
    by_contra! zero
    have ht := eq_C_of_natDegree_eq_zero (p:=P) (by omega)
    obtain ⟨b,hb⟩ := exists_nat_gt (P.coeff 0)
    obtain ⟨j,_,hj⟩ := grows b 0
    rw [ht,eval_C] at hj
    linarith
  have hlead : 0 < P.leadingCoeff := by
    by_contra! hn
    have hb := P.tendsto_atBot_of_leadingCoeff_nonpos (natDegree_pos_iff_degree_pos.mp hdeg) hn
    have hh := (hb.comp (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℚ)) atTop atTop)).eventually_le_atBot 0
    obtain ⟨m,hm⟩ := eventually_atTop.mp hh
    obtain ⟨j,hj,hp⟩ := grows 0 m
    exact (not_lt_of_ge (hm j hj)) (by simpa using hp)
  obtain ⟨a,d,hd,ha⟩ := H₂ P hdeg hlead hI
  refine ⟨N+a,d,hd,fun k => ?_⟩
  obtain ⟨n,he,h1,h2,h3⟩ := ha k
  refine ⟨n,?_,h1,h2,h3⟩
  rw [Nat.add_assoc,hP,he]
  norm_cast

end OMA.S_oeis_a400277.FinalStep


/-!
Source: https://oeis.org/A400277

Schur's polynomial prime-divisor argument supplies an odd prime
dividing one value of P+1 after denominators are cleared. A primitive
element in a common field of a root of P and a cyclotomic root gives
a prime p with a root of P modulo p and ell dividing p-1. The Chinese
remainder theorem makes both congruences hold throughout a progression.
-/

open Polynomial Filter
open scoped Topology

private theorem eval_modEq (P : ℤ[X]) {m x y : ℤ} (h : x ≡ y [ZMOD m]) :
    P.eval x ≡ P.eval y [ZMOD m] := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simpa using hP.add hQ
  | monomial k a => simpa using (Int.ModEq.refl a).mul (h.pow k)

private theorem schur_nat_argument (P : ℤ[X]) (hP : 0 < P.natDegree) (B : ℕ) :
    ∃ p n : ℕ, B < p ∧ p.Prime ∧ (p : ℤ) ∣ P.eval (n:ℤ) := by
  let Q := P.map (Int.castRingHom ℝ)
  have hQ : 0 < Q.degree := by
    rw [show Q.degree = P.degree from Polynomial.degree_map_eq_of_injective Int.cast_injective _]
    exact Polynomial.natDegree_pos_iff_degree_pos.mp hP
  have hev (z : ℤ) : Q.eval (z : ℝ) = ((P.eval z : ℤ) : ℝ) := by
    change (P.map (Int.castRingHom ℝ)).eval (z:ℝ) = ((P.eval z : ℤ) : ℝ)
    rw [Polynomial.eval_map]
    exact Polynomial.eval₂_at_apply (p:=P) (Int.castRingHom ℝ) z
  have hlim : Tendsto (fun n : ℕ => |((P.eval (n:ℤ) : ℤ) : ℝ)|) atTop atTop := by
    have h := (Polynomial.abs_tendsto_atTop Q hQ).comp tendsto_natCast_atTop_atTop
    have heq : (fun n : ℕ => |((P.eval (n:ℤ) : ℤ) : ℝ)|) = (fun x => |Q.eval x|) ∘ (fun n : ℕ => (n : ℝ)) := by
      funext n
      simpa only [Int.cast_natCast, Function.comp_apply] using (congrArg abs (hev (n:ℤ))).symm
    rw [heq]
    exact h
  obtain ⟨v,hv⟩ := (hlim.eventually_gt_atTop 0).exists
  let g : ℤ := P.eval v
  have hg : g ≠ 0 := by
    intro h
    simpa [g, h] using hv
  let M : ℕ := (B+1).factorial
  let D : ℕ := g.natAbs ^ 2 * M
  have hD : 0 < D := mul_pos (pow_pos (Int.natAbs_pos.mpr hg) _) (Nat.factorial_pos _)
  have hf : Tendsto (fun t : ℕ => v + D*t) atTop atTop := by
    exact tendsto_atTop_mono (fun t => by
      have h := Nat.mul_le_mul_right t (show 1 ≤ D by omega)
      change t ≤ v + D * t
      omega) tendsto_id
  obtain ⟨t,ht⟩ := ((hlim.comp hf).eventually_gt_atTop |(g:ℝ)|).exists
  let n : ℕ := v+D*t
  have hn : (v : ℤ) ≡ (n : ℤ) [ZMOD g*(M:ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨g*(t:ℤ), ?_⟩
    push_cast [n,D]
    rw [sq_abs]
    ring
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp (eval_modEq P hn)
  have hfact : P.eval (n:ℤ) = g*(1+(M:ℤ)*k) := by
    change P.eval (n:ℤ) - g = g*(M:ℤ)*k at hk
    linear_combination hk
  have hne : (1+(M:ℤ)*k).natAbs ≠ 1 := by
    intro hu
    change |(g:ℝ)| < |((P.eval (n:ℤ) : ℤ):ℝ)| at ht
    rw [hfact, Int.cast_mul, abs_mul] at ht
    have h' : |((1+(M:ℤ)*k : ℤ):ℝ)| = 1 := by
      have hcast := congrArg (fun x : ℕ => (x : ℝ)) hu
      simpa only [Nat.cast_natAbs, Nat.cast_one, Int.cast_abs] using hcast
    push_cast at h' ht
    simpa [h'] using ht
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hne
  have hpi : (p:ℤ) ∣ 1+(M:ℤ)*k := Int.natCast_dvd.mpr hpd
  refine ⟨p,n,?_,hp,?_⟩
  · by_contra! h
    have hpM : p ∣ M := Nat.dvd_factorial hp.pos (by omega)
    have hpMi : (p:ℤ) ∣ (M:ℤ)*k :=
      dvd_mul_of_dvd_left (by exact_mod_cast hpM) _
    have h1 : (p:ℤ) ∣ 1 := by
      convert Int.dvd_sub hpi hpMi using 1 <;> ring
    exact hp.ne_one (Nat.dvd_one.mp (by exact_mod_cast h1))
  · rw [hfact]
    exact dvd_mul_of_dvd_right hpi _

private theorem totient_remainder_obstruction {m p ell : ℕ}
    (hp : p.Prime) (hell : ell.Prime) (hell2 : 2 < ell)
    (hpm : p ∣ m) (hellp : ell ∣ p - 1) (hellm : ell ∣ m + 1) :
    m.totient ^ 2 % (m + 1) ≠ 4 := by
  intro h
  have hphi : ell ∣ m.totient := by
    apply dvd_trans _ (Nat.totient_dvd_of_dvd hpm)
    rwa [Nat.totient_prime hp]
  have hphi2 : ell ∣ m.totient ^ 2 := by
    simpa [pow_two] using dvd_mul_of_dvd_left hphi m.totient
  have h4 : ell ∣ 4 := by
    have hre := Nat.mod_add_div (m.totient ^ 2) (m + 1)
    have hdiv : ell ∣ m.totient ^ 2 - (m + 1) * (m.totient ^ 2 / (m + 1)) :=
      Nat.dvd_sub hphi2 (dvd_mul_of_dvd_left hellm _)
    have he : m.totient ^ 2 - (m + 1) * (m.totient ^ 2 / (m + 1)) = 4 := by omega
    rwa [he] at hdiv
  have h2 : ell ∣ 2 := by
    change ell ∣ 2 * 2 at h4
    exact (hell.dvd_mul.mp h4).elim id id
  exact (not_le_of_gt hell2) (Nat.le_of_dvd (by decide) h2)

private theorem progression_from_modular_roots (F : ℤ[X]) {D ell p u v N : ℕ}
    (hD_ell : ¬ ell ∣ D) (hD_p : ¬ p ∣ D)
    (hell : ell.Prime) (hell2 : 2 < ell) (hp : p.Prime) (hellp : ell ∣ p - 1)
    (hFu : (ell:ℤ) ∣ F.eval (u:ℤ) + (D:ℤ))
    (hFv : (p:ℤ) ∣ F.eval (v:ℤ))
    (hlater : ∀ j ≥ N, ∃ m : ℕ, p < m ∧ F.eval (j:ℤ) = (D:ℤ)*m) :
    ∃ a d : ℕ, 0 < d ∧ ∀ k : ℕ, ∃ m : ℕ,
      F.eval ((a+d*k:ℕ):ℤ) = (D:ℤ)*m ∧ 1 < m ∧ ¬m.Prime ∧
        m.totient ^ 2 % (m+1) ≠ 4 := by
  have help : ell ≠ p := by
    intro he
    subst ell
    have h := Nat.le_of_dvd (show 0 < p-1 by have := hp.two_le; omega) hellp
    omega
  let a₀ := Nat.chineseRemainder ((Nat.coprime_primes hell hp).2 help) u v
  let d := ell*p
  have hd : 0 < d := Nat.mul_pos hell.pos hp.pos
  refine ⟨a₀.val+d*N,d,hd,?_⟩
  intro k
  let j := a₀.val+d*N+d*k
  have hNj : N ≤ j := by
    have hm := Nat.mul_le_mul_right N (show 1 ≤ d by omega)
    dsimp [j]
    omega
  obtain ⟨m,hm,he⟩ := hlater j hNj
  have hjell : j ≡ u [MOD ell] := by
    have hdiv : ell ∣ d*N+d*k := by
      apply dvd_add <;> exact dvd_mul_of_dvd_left (dvd_mul_right ell p) _
    have hmod := (Nat.modEq_zero_iff_dvd.mpr hdiv)
    simpa [j, Nat.add_assoc] using a₀.prop.1.add hmod
  have hjp : j ≡ v [MOD p] := by
    have hdiv : p ∣ d*N+d*k := by
      apply dvd_add <;> exact dvd_mul_of_dvd_left (dvd_mul_left p ell) _
    have hmod := (Nat.modEq_zero_iff_dvd.mpr hdiv)
    simpa [j, Nat.add_assoc] using a₀.prop.2.add hmod
  have hFu' : (ell:ℤ) ∣ F.eval (j:ℤ) + (D:ℤ) := by
    have hh := (eval_modEq F (Int.natCast_modEq_iff.mpr hjell)).add (Int.ModEq.refl (D:ℤ))
    exact Int.modEq_zero_iff_dvd.mp (hh.trans hFu.modEq_zero_int)
  have hFv' : (p:ℤ) ∣ F.eval (j:ℤ) :=
    Int.modEq_zero_iff_dvd.mp ((eval_modEq F (Int.natCast_modEq_iff.mpr hjp)).trans hFv.modEq_zero_int)
  have hpm : p ∣ m := by
    rw [he] at hFv'
    exact (hp.dvd_mul.mp (by exact_mod_cast hFv')).resolve_left hD_p
  have hEllM : ell ∣ m+1 := by
    rw [he] at hFu'
    have hh : ell ∣ D*m + D := by exact_mod_cast hFu'
    rw [show D*m + D = D*(m+1) by ring] at hh
    exact (hell.dvd_mul.mp hh).resolve_left hD_ell
  refine ⟨m,he,?_,?_,totient_remainder_obstruction hp hell hell2 hpm hellp hEllM⟩
  · have := hp.two_le
    omega
  · intro hmP
    exact (hmP.eq_one_or_self_of_dvd p hpm).elim hp.ne_one (by omega)

open scoped nonZeroDivisors

private theorem rational_progression_of_simultaneous_roots
    (roots : ∀ (F : ℤ[X]), 0 < F.natDegree → ∀ ell : ℕ, ell.Prime →
      ∀ B : ℕ, ∃ p v : ℕ, B < p ∧ p.Prime ∧ ell ∣ p-1 ∧ (p:ℤ) ∣ F.eval (v:ℤ))
    (P : ℚ[X]) (hP : 0 < P.natDegree) (hp : 0 < P.leadingCoeff)
    (hint : ∀ j : ℕ, ∃ z : ℤ, P.eval (j:ℚ) = (z:ℚ)) :
    ∃ a d : ℕ, 0 < d ∧ ∀ k : ℕ, ∃ m : ℕ,
      P.eval ((a+d*k:ℕ):ℚ) = (m:ℚ) ∧ 1 < m ∧ ¬m.Prime ∧
        m.totient ^ 2 % (m+1) ≠ 4 := by
  let F₀ := IsLocalization.integerNormalization ℤ⁰ P
  obtain ⟨c,hc,hF₀⟩ := IsLocalization.integerNormalization_spec ℤ⁰ P
  have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
  let D := c.natAbs ^ 2
  let F : ℤ[X] := C c * F₀
  have hD : 0 < D := pow_pos (Int.natAbs_pos.mpr hc0) _
  have hF₀' : F₀.map (Int.castRingHom ℚ) = C (c:ℚ) * P := by
    simpa [Algebra.smul_def, Polynomial.algebraMap_apply] using hF₀
  have hF : F.map (Int.castRingHom ℚ) = C (D:ℚ)*P := by
    change (C c * F₀).map _ = _
    rw [Polynomial.map_mul, Polynomial.map_C, hF₀', ← mul_assoc, ← C_mul]
    congr 2
    change (c:ℚ)*(c:ℚ) = ((c.natAbs^2:ℕ):ℚ)
    rw [Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, pow_two]
  have hdeg : F.natDegree = P.natDegree := by
    rw [← Polynomial.natDegree_map_eq_of_injective (f:=Int.castRingHom ℚ) Int.cast_injective,
      hF, Polynomial.natDegree_C_mul (by exact_mod_cast hD.ne')]
  have hG : 0 < (F+C (D:ℤ)).natDegree := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_C, hdeg]; exact hP),hdeg]
    exact hP
  obtain ⟨ell,u,hellB,hell,hFu⟩ := schur_nat_argument (F+C (D:ℤ)) hG (max 2 D)
  rw [Polynomial.eval_add, Polynomial.eval_C] at hFu
  have hell2 : 2 < ell := (le_max_left 2 D).trans_lt hellB
  have hellD : ¬ ell ∣ D := fun hh => (not_le_of_gt ((le_max_right 2 D).trans_lt hellB)) (Nat.le_of_dvd hD hh)
  obtain ⟨p,v,hpD,hpr,hellp,hFv⟩ := roots F (hdeg.symm ▸ hP) ell hell D
  have hDp : ¬ p ∣ D := fun hh => (not_le_of_gt hpD) (Nat.le_of_dvd hD hh)
  have hFeval (j : ℕ) : ((F.eval (j:ℤ) : ℤ):ℚ) = (D:ℚ)*P.eval (j:ℚ) := by
    have hv := congrArg (Polynomial.eval (j:ℚ)) hF
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map] at hv
    calc
      _ = F.eval₂ (Int.castRingHom ℚ) ((j:ℤ):ℚ) :=
        (Polynomial.eval₂_at_apply (p:=F) (Int.castRingHom ℚ) (j:ℤ)).symm
      _ = _ := by simpa only [Int.cast_natCast] using hv
  let Pℝ := P.map (Rat.castHom ℝ)
  have hPrdeg : 0 < Pℝ.degree := by
    rw [show Pℝ.degree = P.degree from Polynomial.degree_map_eq_of_injective Rat.cast_injective _]
    exact Polynomial.natDegree_pos_iff_degree_pos.mp hP
  have hPrlc : 0 ≤ Pℝ.leadingCoeff := by
    rw [show Pℝ.leadingCoeff = (P.leadingCoeff:ℝ) from Polynomial.leadingCoeff_map_of_injective Rat.cast_injective _]
    exact_mod_cast hp.le
  have hPeval (j : ℕ) : Pℝ.eval (j:ℝ) = ((P.eval (j:ℚ):ℚ):ℝ) := by
    change (P.map (Rat.castHom ℝ)).eval (j:ℝ) = _
    rw [Polynomial.eval_map]
    simpa using Polynomial.eval₂_at_apply (p:=P) (Rat.castHom ℝ) (j:ℚ)
  have hlim : Tendsto (fun j : ℕ => Pℝ.eval (j:ℝ)) atTop atTop :=
    (Pℝ.tendsto_atTop_of_leadingCoeff_nonneg hPrdeg hPrlc).comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hlim.eventually_gt_atTop (p:ℝ))
  have hLater : ∀ j ≥ N, ∃ m : ℕ, p < m ∧ F.eval (j:ℤ) = (D:ℤ)*m := by
    intro j hj
    obtain ⟨z,hz⟩ := hint j
    have hzgt : (p:ℤ) < z := by
      have h := hN j hj
      simp only [hPeval, hz, Rat.cast_intCast] at h
      exact_mod_cast h
    have hzn : (z.toNat:ℤ) = z := Int.toNat_of_nonneg (by omega)
    refine ⟨z.toNat,by exact_mod_cast (hzn.symm ▸ hzgt),?_⟩
    have he := hFeval j
    rw [hz] at he
    exact_mod_cast (show ((F.eval (j:ℤ):ℤ):ℚ) = (D:ℚ)*((z.toNat:ℤ):ℚ) by rwa [hzn])
  obtain ⟨a,d,hd,hadv⟩ := progression_from_modular_roots F hellD hDp hell hell2 hpr hellp hFu hFv hLater
  refine ⟨a,d,hd,?_⟩
  intro k
  obtain ⟨m,hm,hgt,hnp,hr⟩ := hadv k
  refine ⟨m,?_,hgt,hnp,hr⟩
  have hf := hFeval (a+d*k)
  rw [hm, Int.cast_mul, Int.cast_natCast, Int.cast_natCast] at hf
  exact (mul_left_cancel₀ (by exact_mod_cast hD.ne') hf).symm

private theorem normalize_rat_poly (P : ℚ[X]) :
    ∃ (D : ℤ) (F : ℤ[X]), D ≠ 0 ∧ F.map (Int.castRingHom ℚ) = C (D:ℚ) * P := by
  obtain ⟨d,hd,h⟩ := IsLocalization.integerNormalization_spec ℤ⁰ P
  refine ⟨d,IsLocalization.integerNormalization ℤ⁰ P,nonZeroDivisors.ne_zero hd,?_⟩
  simpa [Algebra.smul_def, Polynomial.algebraMap_apply] using h

private theorem make_integer_relation {E : Type*} [Field E] [Algebra ℚ E]
    {theta : E} (F : ℤ[X]) {alpha : E} (ha : aeval alpha F = 0)
    (A : ℚ[X]) (hA : aeval theta A = alpha) 
    (m : ℤ[X]) (b : ℤ) (hm : m.map (Int.castRingHom ℚ) = C (b:ℚ)* minpoly ℚ theta) :
    ∃ (d c : ℤ) (U W : ℤ[X]), d ≠ 0 ∧ c ≠ 0 ∧
      C (b*c) * ((F.scaleRoots d).comp U) = m*W := by
  obtain ⟨d,U,hd,hU⟩ := normalize_rat_poly A
  have hUev : aeval theta U = algebraMap ℤ E d * alpha := by
    have h := congrArg (aeval theta : ℚ[X] →ₐ[ℚ] E) hU
    change aeval theta (U.map (algebraMap ℤ ℚ)) = _ at h
    rw [Polynomial.aeval_map_algebraMap ℚ] at h
    simpa [hA] using h
  let H := (F.scaleRoots d).comp U
  have hH : aeval theta (H.map (Int.castRingHom ℚ)) = 0 := by
    change aeval theta (H.map (algebraMap ℤ ℚ)) = 0
    rw [Polynomial.aeval_map_algebraMap ℚ]
    change aeval theta ((F.scaleRoots d).comp U) = _
    rw [Polynomial.aeval_comp, hUev]
    exact Polynomial.scaleRoots_aeval_eq_zero ha
  obtain ⟨R,hR⟩ := minpoly.dvd ℚ theta hH
  obtain ⟨c,W,hc,hW⟩ := normalize_rat_poly R
  refine ⟨d,c,U,W,hd,hc,?_⟩
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  change (C (b*c) * H).map _ = _
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_mul, hm, hW, hR]
  simp only [map_mul]
  change C (b:ℚ) * C (c:ℚ) * (minpoly ℚ theta * R) =
    (C (b:ℚ)*minpoly ℚ theta) * (C (c:ℚ)*R)
  ring

private theorem modular_root_of_relation (F M U W : ℤ[X]) {p t : ℕ} [Fact p.Prime]
    {b c d : ℤ} (hb : (b:ZMod p) ≠ 0) (hc : (c:ZMod p) ≠ 0)
    (hd : (d:ZMod p) ≠ 0) (hM : (p:ℤ) ∣ M.eval (t:ℤ))
    (hrel : C (b*c) * ((F.scaleRoots d).comp U) = M*W) :
    ∃ v : ℕ, (p:ℤ) ∣ F.eval (v:ℤ) := by
  let f := Int.castRingHom (ZMod p)
  have hm : eval₂ f (t:ZMod p) M = 0 := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (M.eval (t:ℤ)) p).mpr hM
  have hrel' := congrArg (eval₂ f (t:ZMod p)) hrel
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_mul, hm, zero_mul,
    Polynomial.eval₂_comp] at hrel'
  have hf0 : eval₂ f (eval₂ f (t:ZMod p) U) (F.scaleRoots d) = 0 :=
    (mul_eq_zero.mp hrel').resolve_left (by simpa using mul_ne_zero hb hc)
  let w := (d:ZMod p)⁻¹ * eval₂ f (t:ZMod p) U
  have hw : f d * w = eval₂ f (t:ZMod p) U := by
    change (d:ZMod p)*((d:ZMod p)⁻¹*_) = _
    simp [← mul_assoc, hd]
  rw [← hw, Polynomial.scaleRoots_eval₂_mul] at hf0
  have hF : eval₂ f w F = 0 :=
    (mul_eq_zero.mp hf0).resolve_left (pow_ne_zero _ hd)
  refine ⟨w.val,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
  have hwval : ((w.val:ℤ):ZMod p) = w := by simp
  change f (F.eval (w.val:ℤ)) = 0
  rw [← Polynomial.eval₂_at_apply]
  change eval₂ f ((w.val:ℤ):ZMod p) F = 0
  rwa [hwval]

private theorem simultaneous_modular_roots (F G : ℤ[X])
    (hF : 0 < F.natDegree) (hG : 0 < G.natDegree) (B : ℕ) :
    ∃ p u v : ℕ, B < p ∧ p.Prime ∧ (p:ℤ) ∣ F.eval (u:ℤ) ∧ (p:ℤ) ∣ G.eval (v:ℤ) := by
  let L := AlgebraicClosure ℚ
  letI : Algebra.IsAlgebraic ℚ L := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨alpha,ha⟩ := IsAlgClosed.exists_aeval_eq_zero L F (natDegree_pos_iff_degree_pos.mp hF).ne'
  obtain ⟨beta,hb⟩ := IsAlgClosed.exists_aeval_eq_zero L G (natDegree_pos_iff_degree_pos.mp hG).ne'
  let E := IntermediateField.adjoin ℚ ({alpha,beta} : Set L)
  haveI : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin_pair
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) alpha).isIntegral
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) beta).isIntegral
  let a : E := ⟨alpha,IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let b : E := ⟨beta,IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  have haE : aeval a F = 0 := by
    let i := IsScalarTower.toAlgHom ℤ E L
    apply i.injective
    calc
      i (aeval a F) = aeval (i a) F :=
        (Polynomial.aeval_algHom_apply (R:=ℤ) (F:=E →ₐ[ℤ] L) i a F).symm
      _ = 0 := ha
      _ = i 0 := (map_zero i).symm
  have hbE : aeval b G = 0 := by
    let i := IsScalarTower.toAlgHom ℤ E L
    apply i.injective
    calc
      i (aeval b G) = aeval (i b) G :=
        (Polynomial.aeval_algHom_apply (R:=ℤ) (F:=E →ₐ[ℤ] L) i b G).symm
      _ = 0 := hb
      _ = i 0 := (map_zero i).symm
  obtain ⟨theta,hgen⟩ := Field.exists_primitive_element ℚ E
  have hti : IsIntegral ℚ theta := Algebra.IsIntegral.isIntegral theta
  have hgen' : Algebra.adjoin ℚ ({theta}:Set E) = ⊤ :=
    Algebra.adjoin_eq_top_of_primitive_element hti.isAlgebraic hgen
  have repr (z : E) : ∃ P : ℚ[X], aeval theta P = z := by
    have hm : z ∈ Algebra.adjoin ℚ ({theta}:Set E) := by rw [hgen']; trivial
    rwa [Algebra.adjoin_singleton_eq_range_aeval] at hm
  obtain ⟨A,hA⟩ := repr a
  obtain ⟨C',hC⟩ := repr b
  obtain ⟨s,M,hs,hM⟩ := normalize_rat_poly (minpoly ℚ theta)
  obtain ⟨dF,cF,UF,WF,hdF,hcF,hrelF⟩ := make_integer_relation F haE A hA M s hM
  obtain ⟨dG,cG,UG,WG,hdG,hcG,hrelG⟩ := make_integer_relation G hbE C' hC M s hM
  have hMdeg : 0 < M.natDegree := by
    rw [← Polynomial.natDegree_map_eq_of_injective (f:=Int.castRingHom ℚ) Int.cast_injective,
      hM, Polynomial.natDegree_C_mul (by exact_mod_cast hs)]
    exact minpoly.natDegree_pos hti
  let bound := B + s.natAbs + dF.natAbs + cF.natAbs + dG.natAbs + cG.natAbs
  obtain ⟨p,t,hpB,hp,hMt⟩ := schur_nat_argument M hMdeg bound
  letI : Fact p.Prime := ⟨hp⟩
  have nonzero {z : ℤ} (hz : z ≠ 0) (hzB : z.natAbs ≤ bound) : (z:ZMod p) ≠ 0 := by
    intro hzero
    have hdiv := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp hzero)
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hz) hdiv
    omega
  have hs' := nonzero hs (by dsimp [bound]; omega)
  have hdF' := nonzero hdF (by dsimp [bound]; omega)
  have hcF' := nonzero hcF (by dsimp [bound]; omega)
  have hdG' := nonzero hdG (by dsimp [bound]; omega)
  have hcG' := nonzero hcG (by dsimp [bound]; omega)
  obtain ⟨u,hu⟩ := modular_root_of_relation F M UF WF hs' hcF' hdF' hMt hrelF
  obtain ⟨v,hv⟩ := modular_root_of_relation G M UG WG hs' hcG' hdG' hMt hrelG
  refine ⟨p,u,v,?_,hp,hu,hv⟩
  dsimp [bound] at hpB
  omega

private theorem cyclotomic_primes_for_poly (F : ℤ[X]) (hF : 0 < F.natDegree)
    (ell : ℕ) (hell : ell.Prime) (B : ℕ) :
    ∃ p v : ℕ, B < p ∧ p.Prime ∧ ell ∣ p-1 ∧ (p:ℤ) ∣ F.eval (v:ℤ) := by
  let G := cyclotomic ell ℤ
  have hG : 0 < G.natDegree := by
    change 0 < (cyclotomic ell ℤ).natDegree
    rw [natDegree_cyclotomic]
    exact Nat.totient_pos.mpr hell.pos
  obtain ⟨p,v,w,hpB,hp,hv,hw⟩ := simultaneous_modular_roots F G hF hG (max B ell)
  letI : Fact p.Prime := ⟨hp⟩
  have hellp : ell < p := (le_max_right B ell).trans_lt hpB
  have hell' : (ell:ZMod p) ≠ 0 := by
    intro hz
    have hd : p ∣ ell := (ZMod.natCast_eq_zero_iff _ _).mp hz
    exact hellp.not_ge (Nat.le_of_dvd hell.pos hd)
  letI : NeZero (ell:ZMod p) := ⟨hell'⟩
  have hroot : (cyclotomic ell (ZMod p)).IsRoot (w:ZMod p) := by
    rw [Polynomial.IsRoot.def, ← Polynomial.map_cyclotomic_int ell (ZMod p), Polynomial.eval_map]
    simpa [G] using (ZMod.intCast_zmod_eq_zero_iff_dvd (G.eval (w:ℤ)) p).mpr hw
  have hprim : IsPrimitiveRoot (w:ZMod p) ell := Polynomial.isRoot_cyclotomic_iff.mp hroot
  refine ⟨p,v,(le_max_left B ell).trans_lt hpB,hp,?_,hv⟩
  rw [hprim.eq_orderOf]
  exact ZMod.orderOf_dvd_card_sub_one (hprim.ne_zero hell.ne_zero)

private theorem rational_progression_A400277 (P : ℚ[X]) (hP : 0 < P.natDegree)
    (hp : 0 < P.leadingCoeff) (hint : ∀ j : ℕ, ∃ z : ℤ, P.eval (j:ℚ) = (z:ℚ)) :
    ∃ a d : ℕ, 0 < d ∧ ∀ k : ℕ, ∃ m : ℕ,
      P.eval ((a+d*k:ℕ):ℚ) = (m:ℚ) ∧ 1 < m ∧ ¬m.Prime ∧
        m.totient ^ 2 % (m+1) ≠ 4 :=
  rational_progression_of_simultaneous_roots cyclotomic_primes_for_poly P hP hp hint

private theorem merged_polynomial_step : OMA.R_oeis_a400277_R1.H2 := by
  intro P hdegree hleading hintegral
  exact rational_progression_A400277 P hdegree hleading hintegral

theorem OMA.solution : OMA.R_oeis_a400277_R1.H1 :=
  OMA.S_oeis_a400277.FinalStep.lift_progression merged_polynomial_step
