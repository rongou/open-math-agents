import OMAReductions.R_Green2_green_2_lower_bound_sanders_R1_H2_R1
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Tactic
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Combinatorics.Additive.Corner.Roth
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Combinatorics.Additive.Randomisation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! Local density increment for Green's midpoint problem.
The argument follows Adrian Beker, The Erdős–Moser sum-free set problem via improved
bounds for k-configurations, Propositions 3.3–3.4, Corollary 3.5 and Appendix A.
https://arxiv.org/abs/2501.10203v2
The step statement is from the reduction contributed by @tkaiman in PR 36643.
The Lean proof uses the Fourier and almost-periodicity lemmas from Coleman's
earlier Erdős 142 work and specializes them to the two local density cases. -/

namespace Erdos142Moments
open Finset Complex
open scoped Classical ComplexConjugate
variable {G : Type*} [Fintype G] [AddCommGroup G]
end Erdos142Moments

namespace Erdos142Moments
open Finset Complex
open scoped Classical ComplexConjugate
variable {G : Type*} [Fintype G] [AddCommGroup G]
end Erdos142Moments

namespace Erdos142Moments
open Finset Complex
open scoped Classical ComplexConjugate
variable {G : Type*} [Fintype G] [AddCommGroup G]
end Erdos142Moments

namespace Erdos142Moments
open Finset Complex
open scoped Classical ComplexConjugate
variable {G : Type*} [Fintype G] [AddCommGroup G]
end Erdos142Moments
namespace Erdos142Law
open Finset Complex
open scoped Classical ComplexConjugate
variable {G I X Y : Type*} [Fintype G] [AddCommGroup G] [Fintype I] [Fintype X] [Fintype Y]
end Erdos142Law
namespace Erdos142Half
open Finset
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
end Erdos142Half
namespace Erdos142Balanced
open Finset
open scoped Classical
variable {G : Type*} [Fintype G] [DecidableEq G]
noncomputable def ind (A : Finset G) (x : G) : ℝ := if x ∈ A then 1 else 0
end Erdos142Balanced
namespace Erdos142Moments
open Finset
end Erdos142Moments

namespace Erdos142Moments
open Finset
variable {X : Type*} [Fintype X]
end Erdos142Moments

namespace Erdos142Moments
open Finset
variable {X : Type*} [Fintype X]
end Erdos142Moments

namespace Erdos142Balanced
open Finset Erdos142Moments
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
end Erdos142Balanced

namespace Erdos142Balanced
open Finset Erdos142Moments Erdos142Half Erdos142Law
open scoped Classical
variable {G X Y : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
  [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
end Erdos142Balanced
namespace Erdos142RectSifting
open Finset
open scoped Classical
variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I] [Nonempty I]
end Erdos142RectSifting

namespace Erdos142RectSifting
open Finset
open scoped Classical
variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I] [Nonempty I]
end Erdos142RectSifting

namespace Erdos142RectSifting
open Finset
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
noncomputable def flag (A : Finset G) (x : G) : ℝ := if x ∈ A then 1 else 0
end Erdos142RectSifting

namespace Erdos142RectSifting
open Finset
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
end Erdos142RectSifting

namespace Erdos142Balanced
open Finset Erdos142Moments Erdos142Half Erdos142Law Erdos142RectSifting
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
end Erdos142Balanced
namespace Erdos142Spectrum
open Finset Complex
open scoped ComplexConjugate
variable {G : Type*} [Fintype G] [AddCommGroup G]
noncomputable def mass (A : Finset G) (ψ : AddChar G ℂ) := ∑ a ∈ A, ψ a
lemma pair_mass (A : Finset G) (ψ : AddChar G ℂ) :
    ((‖mass A ψ‖^2:ℝ):ℂ)=∑ a ∈ A, ∑ b ∈ A, ψ (a-b) := by
  calc
    _ = mass A ψ*conj (mass A ψ) := by push_cast; rw [mul_comm,Complex.conj_mul']
    _ = ∑ a ∈ A, ∑ b ∈ A, ψ a*conj (ψ b) := by
      simp only [mass,map_sum,Finset.sum_mul,Finset.mul_sum]
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      rw [← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul,sub_eq_add_neg]

theorem mass_parseval (A : Finset G) : (∑ ψ : AddChar G ℂ, ‖mass A ψ‖^2)=(Fintype.card G:ℝ)*A.card := by
  classical
  apply Complex.ofReal_injective
  push_cast
  calc
    _ = ∑ ψ : AddChar G ℂ, ∑ a ∈ A, ∑ b ∈ A, ψ (a-b) := by
      apply Finset.sum_congr rfl; intro ψ _; simpa only [Complex.ofReal_pow] using pair_mass A ψ
    _ = ∑ a ∈ A, ∑ b ∈ A, ∑ ψ : AddChar G ℂ, ψ (a-b) := by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
    _ = _ := by
      simp_rw [AddChar.sum_apply_eq_ite, sub_eq_zero]
      simp [Finset.sum_ite_eq, mul_comm]

end Erdos142Spectrum

namespace Erdos142Spectrum
open Finset Real
lemma log_factor {t x : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1/2) (hx : |x| ≤ t) :
    x-2*t^2 ≤ log (1+x) := by
  have ⟨hx₁,hx₂⟩ := abs_le.mp hx
  have hp : 0 < 1+x := by linarith
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos hp)
  apply (mul_le_mul_iff_of_pos_right hp).mp
  simp only [sub_mul,one_mul,inv_mul_cancel₀ hp.ne']
  have hsq : x^2 ≤ t^2 := (sq_le_sq.mpr (hx.trans_eq (abs_of_nonneg ht).symm))
  have hh := mul_nonneg (sq_nonneg t) (show 0 ≤ 1+2*x by linarith)
  nlinarith only [hsq,hh]

lemma log_sum_cap {ι : Type*} (A : Finset ι) (P : ι→ℝ) {K : ℝ} (hK : 0 < K)
    (hp : ∀ a ∈ A, 0 < P a) (hs : ∑ a ∈ A, P a ≤ A.card*K) :
    ∑ a ∈ A, log (P a) ≤ A.card*log K := by
  have hlocal a (ha : a ∈ A) : log (P a)-log K ≤ P a/K-1 := by
    rw [← Real.log_div (hp a ha).ne' hK.ne']
    exact Real.log_le_sub_one_of_pos (div_pos (hp a ha) hK)
  have h := Finset.sum_le_sum hlocal
  simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,← Finset.sum_div] at h
  have hdiv := (div_le_iff₀ hK).mpr hs
  linarith


variable {G : Type*} [Fintype G] [AddCommGroup G]
end Erdos142Spectrum

namespace Erdos142Spectrum
open Finset Real
open scoped ComplexConjugate
variable {G : Type*} [Fintype G] [AddCommGroup G]
noncomputable def spectrum (A : Finset G) (η : ℝ) : Finset (AddChar G ℂ) :=
  Finset.univ.filter (fun ψ => η*A.card ≤ ‖∑ a ∈ A, ψ a‖)
lemma rotate_sum (z : ℂ) (hz : z≠0) :
    ‖conj z / (‖z‖:ℂ)‖=1 ∧ (conj z / (‖z‖:ℂ)*z).re=‖z‖ := by
  have h := norm_pos_iff.mpr hz
  constructor
  · simp [h.ne']
  · rw [div_mul_eq_mul_div,Complex.conj_mul']
    have he : (‖z‖:ℂ)^2/(‖z‖:ℂ)=‖z‖ := by
      have hn : (‖z‖:ℂ)≠0 := by exact_mod_cast h.ne'
      field_simp
    rw [he]; rfl

end Erdos142Spectrum

namespace Erdos142Spectrum
open Finset Real
variable {G : Type*} [Fintype G] [AddCommGroup G]
noncomputable def bohr (L : Finset (AddChar G ℂ)) (ρ : ℝ) : Finset G := by
  classical
  exact univ.filter (fun x => ∀ ψ ∈ L, ‖ψ x-1‖ ≤ ρ)

end Erdos142Spectrum

namespace Erdos142Spectrum
open Finset Real
variable {G : Type*} [Fintype G] [AddCommGroup G]
end Erdos142Spectrum

namespace Erdos142Spectrum
open Finset Real
open scoped ComplexConjugate
variable {G : Type*} [Fintype G] [AddCommGroup G]
lemma char_add_cost (ψ χ : AddChar G ℂ) (x : G) :
    ‖(ψ+χ) x-1‖ ≤ ‖ψ x-1‖+‖χ x-1‖ := by
  have he : (ψ+χ) x-1=(ψ x-1)*χ x+(χ x-1) := by rw [AddChar.add_apply]; ring
  rw [he]
  simpa [norm_mul,χ.norm_apply] using norm_add_le ((ψ x-1)*χ x) (χ x-1)
lemma char_neg_cost (ψ : AddChar G ℂ) (x : G) : ‖(-ψ) x-1‖=‖ψ x-1‖ := by
  rw [AddChar.neg_apply,AddChar.map_neg_eq_conj]
  have he : conj (ψ x-1)=conj (ψ x)-1 := by simp
  rw [← he]; exact Complex.norm_conj _
lemma char_sum_cost {ι : Type*} (L : Finset ι) (f : ι→AddChar G ℂ) (x : G) :
    ‖(∑ i ∈ L, f i) x-1‖ ≤ ∑ i ∈ L, ‖f i x-1‖ := by
  classical
  induction L using Finset.induction_on with
  | empty => simp [AddChar.zero_apply]
  | @insert i L hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (char_add_cost _ _ _).trans (by gcongr)

end Erdos142Spectrum

namespace Erdos142Spectrum
open Finset Real
variable {G : Type*} [Fintype G] [AddCommGroup G]
end Erdos142Spectrum

namespace Erdos142Spectrum
open Real Finset
theorem local_product_entropy {ι κ : Type*} (A B : Finset ι) (hAB : A ⊆ B) (L : Finset κ)
    (u : κ→ι→ℝ) {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1) (hA : 0 < A.card)
    (hu : ∀ k ∈ L, ∀ a, |u k a| ≤ 1) (hc : ∀ k ∈ L, η*A.card ≤ ∑ a ∈ A, u k a)
    {Q : ℝ} (hQ : 0 < Q) (hprod : ∑ a ∈ B, (∏ k ∈ L, (1+(η/4)*u k a)) ≤ (B.card:ℝ)*Q) :
    η^2*L.card ≤ 8*log ((B.card:ℝ)*Q/A.card) := by
  classical
  let t := η/4
  let P (a : ι) := ∏ k ∈ L, (1+t*u k a)
  let K := (B.card:ℝ)*Q/A.card
  have ht : 0 < t := by dsimp [t]; positivity
  have ht₁ : t ≤ 1/2 := by dsimp [t]; linarith
  have hsup k (hk : k ∈ L) a : |t*u k a| ≤ t := by
    rw [abs_mul,abs_of_pos ht]
    simpa using mul_le_mul_of_nonneg_left (hu k hk a) ht.le
  have hfactor k (hk : k ∈ L) a : 0 < 1+t*u k a := by have := (abs_le.mp (hsup k hk a)).1; linarith
  have hP a : 0 < P a := Finset.prod_pos (fun k hk => hfactor k hk a)
  have hAr : (0:ℝ) < A.card := by exact_mod_cast hA
  have hn : 0 < B.card := hA.trans_le (Finset.card_le_card hAB)
  have hK : 0 < K := div_pos (mul_pos (by exact_mod_cast hn) hQ) hAr
  have hsum : ∑ a ∈ A, P a ≤ A.card*K := by
    have he : (A.card:ℝ)*K=B.card*Q := by dsimp [K]; field_simp
    rw [he]; apply le_trans _ hprod
    exact Finset.sum_le_sum_of_subset_of_nonneg hAB (fun a _ _ => (hP a).le)
  have hupper := log_sum_cap A P hK (fun a _ => hP a) hsum
  have hlog a : log (P a)=∑ k ∈ L, log (1+t*u k a) := Real.log_prod (fun k hk => (hfactor k hk a).ne')
  simp_rw [hlog] at hupper
  rw [Finset.sum_comm] at hupper
  have hmain k (hk : k ∈ L) : (t*η-2*t^2)*A.card ≤ ∑ a ∈ A, log (1+t*u k a) := by
    have hpoint := Finset.sum_le_sum (s:=A) (fun a _ => log_factor ht.le ht₁ (hsup k hk a))
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at hpoint
    nlinarith only [hpoint,mul_le_mul_of_nonneg_left (hc k hk) ht.le]
  have h := (Finset.sum_le_sum hmain).trans hupper
  rw [Finset.sum_const,nsmul_eq_mul] at h
  apply (mul_le_mul_iff_of_pos_right hAr).mp
  dsimp [t] at h
  nlinarith only [h]
end Erdos142Spectrum

namespace Erdos142Spectrum
open Real Finset
theorem local_moment_rank {ι κ : Type*} (A B : Finset ι) (hAB : A ⊆ B) (L : Finset κ)
    (u : κ→ι→ℝ) {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1) (hA : 0 < A.card)
    (hu : ∀ k ∈ L, ∀ a, |u k a| ≤ 1) (hc : ∀ k ∈ L, η*A.card ≤ ∑ a ∈ A, u k a)
    (hm : ∀ T ⊆ L, ∑ x ∈ B, (∏ k ∈ T, u k x) ≤ B.card*(η/4)^T.card) :
    η^2*L.card ≤ 16*log ((B.card:ℝ)/A.card) := by
  classical
  let t := η/4
  have ht : 0 < t := by dsimp [t]; positivity
  have hB := hA.trans_le (Finset.card_le_card hAB)
  have hr : (0:ℝ) < B.card := by exact_mod_cast hB
  have ha : (0:ℝ) < A.card := by exact_mod_cast hA
  have hp : ∑ x ∈ B, (∏ k ∈ L, (1+t*u k x)) ≤ (B.card:ℝ)*(1+t*t)^L.card := by
    simp_rw [Finset.prod_one_add,Finset.prod_mul_distrib,Finset.prod_const]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ T ∈ L.powerset, (B.card:ℝ)*(t*t)^T.card := by
        apply Finset.sum_le_sum
        intro T hT
        rw [← Finset.mul_sum,mul_pow]
        have hh := mul_le_mul_of_nonneg_left (hm T (Finset.mem_powerset.mp hT)) (pow_nonneg ht.le T.card)
        dsimp [t] at *; nlinarith only [hh]
      _ = _ := by
        rw [← Finset.mul_sum]
        congr 1
        simpa using (Finset.prod_one_add (f:=fun _ : κ => t*t) L).symm
  have hq : 0 < 1+t*t := by positivity
  have h := local_product_entropy A B hAB L u hη hη₁ hA hu hc (pow_pos hq _) hp
  have he : (B.card:ℝ)*(1+t*t)^L.card/A.card = (B.card/A.card:ℝ)*(1+t*t)^L.card := by ring
  rw [he,Real.log_mul (div_pos hr ha).ne' (pow_pos hq _).ne',Real.log_pow] at h
  have hx := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hq) (Nat.cast_nonneg L.card : (0:ℝ) ≤ L.card)
  dsimp [t] at h hx; nlinarith only [h,hx]
end Erdos142Spectrum

namespace Erdos142Spectrum
open Real Finset
open scoped ComplexConjugate
open scoped Classical in
theorem mixed_moment {ι κ : Type*} (B : Finset ι) (T : Finset κ) (v : κ→ι→ℂ)
    {m : ℝ} (hm : ∀ U ⊆ T, ‖∑ x ∈ B, (∏ i ∈ U, v i x)*(∏ i ∈ T \ U, conj (v i x))‖ ≤ m) :
    ∑ x ∈ B, (∏ i ∈ T, (v i x).re) ≤ m := by
  classical
  have he (x : ι) : ((∏ i ∈ T, (v i x).re : ℝ):ℂ)*(2:ℂ)^T.card =
      ∑ U ∈ T.powerset, (∏ i ∈ U, v i x)*(∏ i ∈ T \ U, conj (v i x)) := by
    rw [← Finset.prod_add]
    push_cast
    rw [← Finset.prod_const (b:=(2:ℂ)),← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _; rw [Complex.re_eq_add_conj]; ring
  have hsum := Finset.sum_congr (s₁:=B) rfl (fun x _ => he x)
  rw [← Finset.sum_mul, Finset.sum_comm] at hsum
  have hh := norm_sum_le T.powerset (fun U => ∑ x ∈ B, (∏ i ∈ U, v i x)*(∏ i ∈ T \ U, conj (v i x)))
  have hu := hh.trans (Finset.sum_le_sum (fun U hU => hm U (Finset.mem_powerset.mp hU)))
  rw [← hsum, norm_mul, norm_pow, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs] at hu
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_powerset,Nat.cast_pow,Nat.cast_ofNat] at hu
  have h2 : ‖(2:ℂ)‖=2 := by norm_num
  rw [h2,mul_comm ((2:ℝ)^T.card)] at hu
  exact (le_abs_self _).trans ((mul_le_mul_iff_of_pos_right (by positivity : (0:ℝ) < 2^T.card)).mp hu)
end Erdos142Spectrum

namespace Erdos142Spectrum
open Real Finset
open scoped ComplexConjugate
variable {G : Type*} [Fintype G] [AddCommGroup G]
end Erdos142Spectrum
namespace Erdos142RelativeSpan
open Finset
open scoped Classical
variable {G : Type*} [AddCommGroup G]
def separated (F : Set G) (L : Finset G) : Prop :=
  ∀ T ⊆ L, T.Nonempty → ∀ U ⊆ T, (∑ a ∈ U,a)-(∑ a ∈ T \ U,a) ∉ F
def nearSpan (F : Set G) (L : Finset G) (x : G) : Prop :=
  ∃ f ∈ F, ∃ U ⊆ L, ∃ V ⊆ L, x=f+(∑ a ∈ U,a)-(∑ a ∈ V,a)
lemma outside_insert {F : Set G} (hsym : ∀ x ∈ F, -x ∈ F) {L : Finset G} (hL : separated F L)
    {x : G} (_hx : x ∉ L) (hbad : ¬separated F (insert x L)) : nearSpan F L x := by
  unfold separated at hbad; push Not at hbad
  obtain ⟨T,hT,hne,U,hU,hf⟩ := hbad
  have hxT : x ∈ T := by
    by_contra hn
    exact hL T (fun a ha => (mem_insert.mp (hT ha)).resolve_left (fun h => hn (h ▸ ha))) hne U hU hf
  let V := T \ U
  let f := (∑ a ∈ U,a)-(∑ a ∈ V,a)
  have hV : V ⊆ T := Finset.sdiff_subset
  have hsub (W : Finset G) (hw : W ⊆ T) (hw' : x ∉ W) : W ⊆ L := by
    intro a ha; exact (mem_insert.mp (hT (hw ha))).resolve_left (fun he => hw' (he ▸ ha))
  by_cases hxU : x ∈ U
  · have hxV : x ∉ V := fun h => (Finset.mem_sdiff.mp h).2 hxU
    refine ⟨f,hf,V,hsub _ hV hxV,U.erase x,hsub _ (Finset.erase_subset _ _ |>.trans hU) (Finset.notMem_erase _ _),?_⟩
    have hh := Finset.sum_erase_add U (fun a => a) hxU
    dsimp [f]; rw [← hh]; abel
  · have hxV : x ∈ V := Finset.mem_sdiff.mpr ⟨hxT,hxU⟩
    refine ⟨-f,hsym _ hf,U,hsub _ hU hxU,V.erase x,hsub _ (Finset.erase_subset _ _ |>.trans hV) (Finset.notMem_erase _ _),?_⟩
    have hh := Finset.sum_erase_add V (fun a => a) hxV
    dsimp [f]; rw [← hh]; abel

theorem cover (F : Set G) (hzero : 0 ∈ F) (hsym : ∀ x ∈ F, -x ∈ F) (S : Finset G) :
    ∃ L ⊆ S, separated F L ∧ ∀ x ∈ S, nearSpan F L x := by
  classical
  let C := S.powerset.filter (separated F)
  have hempty : separated F ∅ := by intro T hT hne; simp_all
  have hC : C.Nonempty := ⟨∅,by simp [C,hempty]⟩
  obtain ⟨L,hL,hmax⟩ := Finset.exists_max_image C Finset.card hC
  have ⟨hLS,hsep⟩ := Finset.mem_filter.mp hL
  have hsub := Finset.mem_powerset.mp hLS
  refine ⟨L,hsub,hsep,?_⟩
  intro x hx
  by_cases hxL : x ∈ L
  · refine ⟨0,hzero,{x},by simpa using hxL,∅,Finset.empty_subset _,by simp⟩
  · apply outside_insert hsym hsep hxL
    intro hh
    have hs : insert x L ⊆ S := Finset.insert_subset hx hsub
    have hl := hmax (insert x L) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs,hh⟩)
    rw [Finset.card_insert_of_notMem hxL] at hl; omega
end Erdos142RelativeSpan

namespace Erdos142Spectrum
open Finset Real Erdos142RelativeSpan
open scoped ComplexConjugate Classical
variable {G : Type*} [Fintype G] [AddCommGroup G]
end Erdos142Spectrum

namespace Erdos142Spectrum
open Finset Real
variable {G : Type*} [Fintype G] [AddCommGroup G]
lemma bohr_mono (L : Finset (AddChar G ℂ)) {r s : ℝ} (hr : r ≤ s) : bohr L r ⊆ bohr L s := by
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,fun ψ hp => ((mem_filter.mp hx).2 ψ hp).trans hr⟩
end Erdos142Spectrum

namespace Erdos142Spectrum
open Real Finset
variable {G : Type*} [Fintype G] [AddCommGroup G]
end Erdos142Spectrum
namespace Erdos142Spectrum
open Finset
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G]


lemma mass_le_card (A : Finset G) (ψ : AddChar G ℂ) : ‖mass A ψ‖ ≤ A.card := by
  simpa [mass,ψ.norm_apply] using norm_sum_le A (fun x => ψ x)

end Erdos142Spectrum

namespace Erdos142Spectrum
open Finset Real Erdos142RelativeSpan
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G]
theorem near_span_period {L : Finset (AddChar G ℂ)} {F : Set (AddChar G ℂ)} {y : G}
    {e v : ℝ} (he : 0 ≤ e) (hL : y ∈ bohr L e) (hF : ∀ ψ ∈ F, ‖ψ y-1‖ ≤ v)
    {ψ : AddChar G ℂ} (hψ : nearSpan F L ψ) : ‖ψ y-1‖ ≤ v+2*L.card*e := by
  obtain ⟨f,hf,U,hU,V,hV,rfl⟩ := hψ
  have hsum (S : Finset (AddChar G ℂ)) (hs : S ⊆ L) : ‖(∑ χ ∈ S,χ) y-1‖ ≤ L.card*e := by
    have hh := char_sum_cost S id y
    have hbound := Finset.sum_le_sum (fun χ (hχ : χ ∈ S) => (Finset.mem_filter.mp hL).2 χ (hs hχ))
    have hcard : (S.card:ℝ) ≤ L.card := by exact_mod_cast Finset.card_le_card hs
    exact hh.trans (hbound.trans (by simpa using mul_le_mul_of_nonneg_right hcard he))
  rw [sub_eq_add_neg (f+∑ χ ∈ U,χ) (∑ χ ∈ V,χ)]
  have ha := char_add_cost (f + ∑ χ ∈ U,χ) (-(∑ χ ∈ V,χ)) y
  rw [char_neg_cost] at ha
  linarith only [ha,char_add_cost f (∑ χ ∈ U,χ) y,hsum U hU,hsum V hV,hF f hf]

end Erdos142Spectrum
namespace Erdos142Sampling
open Finset Real
open scoped Classical
lemma one_sample {ι : Type*} [Fintype ι] (Y : ι→ℝ) (hY : ∀ i, |Y i| ≤ 1)
    (hzero : ∑ i,Y i=0) {v t : ℝ} (hvar : ∑ i,(Y i)^2 ≤ Fintype.card ι*v) (ht : |t| ≤ 1) :
    ∑ i, exp (t*Y i) ≤ Fintype.card ι*exp (t^2*v) := by
  have hpoint i : exp (t*Y i) ≤ 1+t*Y i+t^2*(Y i)^2 := by
    have hb : |t*Y i| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ ht (abs_nonneg _) (hY i)
    have hh := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le hb)
    nlinarith only [hh]
  have hh := Finset.sum_le_sum (s:=univ) (fun i _ => hpoint i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,← Finset.mul_sum,hzero,mul_zero,add_zero] at hh
  have hi := mul_le_mul_of_nonneg_left hvar (sq_nonneg t)
  have hs := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t^2*v)) (Nat.cast_nonneg (Fintype.card ι) : (0:ℝ) ≤ Fintype.card ι)
  nlinarith only [hi,hs,hh]

noncomputable def sampleSum {ι : Type*} (Y : ι→ℝ) {k : ℕ} (ω : Fin k→ι) := ∑ i,Y (ω i)
theorem product_mgf {ι : Type*} [Fintype ι] (Y : ι→ℝ) (hY : ∀ i, |Y i| ≤ 1)
    (hzero : ∑ i,Y i=0) {v t : ℝ} (hvar : ∑ i,(Y i)^2 ≤ Fintype.card ι*v) (ht : |t| ≤ 1) (k : ℕ) :
    ∑ ω : Fin k→ι, exp (t*sampleSum Y ω) ≤ (Fintype.card ι:ℝ)^k*exp (k*t^2*v) := by
  classical
  have he ω : exp (t*sampleSum Y ω)=∏ i : Fin k, exp (t*Y (ω i)) := by rw [sampleSum,Finset.mul_sum,Real.exp_sum]
  simp_rw [he]
  rw [← Fintype.prod_sum (κ:=fun _ : Fin k => ι) (fun (_ : Fin k) (i : ι) => exp (t*Y i))]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have hh := pow_le_pow_left₀ (Finset.sum_nonneg (fun i _ => (Real.exp_pos _).le)) (one_sample Y hY hzero hvar ht) k
  rw [mul_pow,← Real.exp_nat_mul,← mul_assoc] at hh
  exact hh

lemma exp_remainder (x : ℝ) {j : ℕ} (hj : 2 ≤ j) :
    |x|^j/(j.factorial:ℝ) ≤ exp x+exp (-x)-2 := by
  let u := |x|
  have hu : 0 ≤ u := abs_nonneg _
  let f (i : ℕ) := u^i/i.factorial
  have hpos i : 0 ≤ f i := by dsimp [f]; positivity
  have hs : (range 2) ⊆ range j := Finset.range_mono hj
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => hpos i)
  have hsum := Real.sum_le_exp_of_nonneg hu (j+1)
  change ∑ i ∈ range (j+1), f i ≤ _ at hsum
  rw [Finset.sum_range_succ] at hsum
  have he : (∑ i ∈ range 2, f i)=1+u := by simp [Finset.sum_range_succ,f]
  rw [he] at hsub
  have hneg := Real.add_one_le_exp (-u)
  have hsym : exp u+exp (-u)=exp x+exp (-x) := by
    rcases le_total 0 x with h|h
    · simp [u,abs_of_nonneg h]
    · simp [u,abs_of_nonpos h,add_comm]
  change f j ≤ _
  linarith only [hsub,hsum,hneg,hsym]

lemma exp_chord {a v : ℝ} (hv : 0 ≤ v) (hv₁ : v ≤ 1) :
    exp (a*v)-1 ≤ v*(exp a-1) := by
  have hh := (convexOn_exp.2 (x:=a) (y:=0) (Set.mem_univ _) (Set.mem_univ (0:ℝ)) hv (sub_nonneg.mpr hv₁) (by ring : v+(1-v)=1))
  simp only [smul_eq_mul,mul_zero,add_zero,Real.exp_zero,mul_one] at hh
  rw [mul_comm] at hh
  linarith

theorem total_moment {ι : Type*} [Fintype ι] (Y : ι→ℝ) (hY : ∀ i, |Y i| ≤ 1)
    (hzero : ∑ i,Y i=0) {v t : ℝ} (hvar : ∑ i,(Y i)^2 ≤ Fintype.card ι*v)
    (hv : 0 ≤ v) (hv₁ : v ≤ 1) (ht : |t| ≤ 1) (k j : ℕ) (hj : 2 ≤ j) :
    ∑ ω : Fin k→ι, |t*sampleSum Y ω|^j/(j.factorial:ℝ) ≤ 
      2*(Fintype.card ι:ℝ)^k*v*(exp (k*t^2)-1) := by
  have hrow := Finset.sum_le_sum (s:=univ) (fun (ω : Fin k→ι) _ => exp_remainder (t*sampleSum Y ω) hj)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] at hrow
  have hplus := product_mgf Y hY hzero hvar ht k
  have hminus := product_mgf Y hY hzero hvar (t:=-t) (by simpa using ht) k
  simp only [neg_mul,neg_sq] at hminus
  have hh := mul_le_mul_of_nonneg_left (exp_chord (a:=k*t^2) hv hv₁) (pow_nonneg (Nat.cast_nonneg (Fintype.card ι) : (0:ℝ) ≤ Fintype.card ι) k)
  nlinarith only [hrow,hplus,hminus,hh]
end Erdos142Sampling

namespace Erdos142Sampling
open Real Finset
open scoped Classical
noncomputable def mean {ι : Type*} [Fintype ι] (f : ι→ℝ) := (∑ i,f i)/(Fintype.card ι:ℝ)
lemma mean_row {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι→ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    0 ≤ mean f ∧ mean f ≤ 1 ∧ (∀ i, |f i-mean f| ≤ 1) ∧
    (∑ i, (f i-mean f))=0 ∧ (∑ i, (f i-mean f)^2) ≤ Fintype.card ι*mean f := by
  have hc : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hm₀ : 0 ≤ mean f := div_nonneg (Finset.sum_nonneg (fun i _ => (hf i).1)) hc.le
  have hm₁ : mean f ≤ 1 := (div_le_iff₀ hc).mpr (by simpa using Finset.sum_le_sum (s:=univ) (fun i _ => (hf i).2))
  have hmass : (∑ i,f i)=Fintype.card ι*mean f := by dsimp [mean]; field_simp
  refine ⟨hm₀,hm₁,fun i => abs_le.mpr ⟨by linarith only [(hf i).1,hm₁],by linarith only [(hf i).2,hm₀]⟩,?_,?_⟩
  · simp [sum_sub_distrib,hmass]
  · have hq := Finset.sum_le_sum (s:=univ) (fun i _ => show (f i-mean f)^2 ≤ f i-2*mean f*f i+(mean f)^2 by
      nlinarith only [mul_le_mul_of_nonneg_left (hf i).2 (hf i).1])
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,hmass] at hq
    nlinarith only [hq,mul_nonneg hc.le (sq_nonneg (mean f))]

noncomputable def sampleMean {ι : Type*} {k : ℕ} (f : ι→ℝ) (ω : Fin k→ι) := (∑ i,f (ω i))/(k:ℝ)

theorem error_moment {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι→ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    {j q : ℕ} (hj : 2 ≤ j) (hq : 0 < q) :
    ∑ ω : Fin (j*q^2)→ι, |sampleMean f ω-mean f|^j ≤ 
      2*(Fintype.card ι:ℝ)^(j*q^2)*mean f*(exp 1/(q:ℝ))^j := by
  let k := j*q^2
  let Y i := f i-mean f
  let t : ℝ := 1/q
  have hj' : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hq₁ : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hk : (0:ℝ) < k := by dsimp [k]; push_cast; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  obtain ⟨hm₀,hm₁,habs,hzero,hvar⟩ := mean_row f hf
  have ht₁ : |t| ≤ 1 := by rw [abs_of_pos ht]; exact (div_le_iff₀ hq').mpr (by simpa using hq₁)
  have hh := total_moment Y habs hzero hvar hm₀ hm₁ ht₁ k j hj
  have he : (k:ℝ)*t^2=j := by dsimp [k,t]; push_cast; field_simp
  rw [he] at hh
  have he' (ω : Fin k→ι) : t*sampleSum Y ω=(j:ℝ)*q*(sampleMean f ω-mean f) := by
    dsimp [sampleSum,sampleMean,Y,t,k]; rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
    simp only [Finset.card_univ,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow]
    field_simp
  have hterm (ω : Fin k→ι) : |t*sampleSum Y ω|^j=((j:ℝ)*q)^j*|sampleMean f ω-mean f|^j := by
    rw [he',abs_mul,abs_of_pos (mul_pos hj' hq'),mul_pow]
  simp_rw [hterm] at hh
  rw [← Finset.sum_div,← Finset.mul_sum] at hh
  have hfac : (0:ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have hfac' : (j.factorial:ℝ) ≤ (j:ℝ)^j := by exact_mod_cast Nat.factorial_le_pow j
  have hmain := (div_le_iff₀ hfac).mp hh
  have heexp : exp (j:ℝ)=(exp 1)^j := by simp
  rw [heexp] at hmain
  have hc : 0 ≤ 2*(Fintype.card ι:ℝ)^k*mean f := by positivity
  have hpos : 0 ≤ (exp 1)^j := by positivity
  have hincr : 2*(Fintype.card ι:ℝ)^k*mean f*((exp 1)^j-1) ≤ 2*(Fintype.card ι:ℝ)^k*mean f*(exp 1)^j := by linarith only [hc]
  have hchain := hmain.trans (mul_le_mul hincr hfac' hfac.le (mul_nonneg hc hpos))
  apply (mul_le_mul_iff_of_pos_right (pow_pos (mul_pos hj' hq') j)).mp
  have hecancel : (exp 1/(q:ℝ))^j*((j:ℝ)*q)^j=(exp 1)^j*(j:ℝ)^j := by
    rw [← mul_pow,← mul_pow]; congr 1; field_simp
  rw [mul_assoc _ ((exp 1/(q:ℝ))^j),hecancel]
  nlinarith only [hchain]

theorem matrix_sample {ι X : Type*} [Fintype ι] [Nonempty ι] [Fintype X] (f : X→ι→ℝ)
    (hf : ∀ x i,0 ≤ f x i ∧ f x i ≤ 1) {j q : ℕ} (hj : 2 ≤ j) (hq : 0 < q) :
    ∑ ω : Fin (j*q^2)→ι, (∑ x, |sampleMean (f x) ω-mean (f x)|^j) ≤ 
      2*(Fintype.card ι:ℝ)^(j*q^2)*(∑ x,mean (f x))*(exp 1/(q:ℝ))^j := by
  rw [Finset.sum_comm]
  have hh := Finset.sum_le_sum (s:=univ) (fun x _ => error_moment (f x) (hf x) hj hq)
  simpa only [← Finset.sum_mul,← Finset.mul_sum] using hh
end Erdos142Sampling

namespace Erdos142Sampling
open Finset
open scoped Classical Pointwise
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
theorem pack_tuples (A S : Finset G) (hA : A.Nonempty) (hS : S.Nonempty) (k : ℕ)
    (P : Finset (Fin k→A)) :
    ∃ T ⊆ S, P.card*S.card ≤ (A+S).card^k*T.card ∧ ∀ u ∈ T, ∀ v ∈ T,
      ∃ a ∈ P, ∃ b ∈ P, ∀ i, (a i:G)+u=(b i:G)+v := by
  classical
  let U := A+S
  have hU : U.Nonempty := hA.add hS
  let : Nonempty U := hU.to_subtype
  let B : Finset ((Fin k→A)×S) := P ×ˢ univ
  let f (t : (Fin k→A)×S) (i : Fin k) : U := ⟨(t.1 i:G)+(t.2:G),Finset.add_mem_add (t.1 i).property t.2.property⟩
  let F (z : Fin k→U) := B.filter (fun t => f t=z)
  obtain ⟨z,_,hz⟩ := (Finset.univ : Finset (Fin k→U)).exists_max_image (fun z => (F z).card) Finset.univ_nonempty
  have he := Finset.card_eq_sum_card_fiberwise (s:=B) (t:=univ) (f:=f) (fun _ _ => Finset.mem_univ _)
  have hle := Finset.sum_le_sum (s:=univ) (fun u hu => hz u hu)
  change (∑ u, (F u).card) ≤ _ at hle
  have htotal : P.card*S.card ≤ U.card^k*(F z).card := by
    rw [show (∑ u, (F u).card)=B.card from he.symm] at hle
    simpa [B,Finset.card_product,Fintype.card_fun] using hle
  let T := (F z).image (fun t => (t.2:G))
  have hinj : Set.InjOn (fun t : (Fin k→A)×S => (t.2:G)) (F z:Set ((Fin k→A)×S)) := by
    intro a ha b hb h
    change (a.2:G)=(b.2:G) at h
    have hfa := (Finset.mem_filter.mp ha).2
    have hfb := (Finset.mem_filter.mp hb).2
    have hcomp := hfa.trans hfb.symm
    apply Prod.ext
    · funext i; apply Subtype.ext
      have hh := congrArg Subtype.val (congrFun hcomp i)
      change (a.1 i:G)+(a.2:G)=(b.1 i:G)+(b.2:G) at hh
      rw [h] at hh; exact add_right_cancel hh
    · exact Subtype.ext h
  have hT : T.card=(F z).card := Finset.card_image_iff.mpr hinj
  refine ⟨T,?_,by simpa only [hT] using htotal,?_⟩
  · intro u hu; obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hu; exact t.2.property
  · intro u hu v hv
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨haB,hfa⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbB,hfb⟩ := Finset.mem_filter.mp hb
    exact ⟨a.1,(Finset.mem_product.mp haB).1,b.1,(Finset.mem_product.mp hbB).1,
      fun i => congrArg Subtype.val (congrFun (hfa.trans hfb.symm) i)⟩
end Erdos142Sampling

namespace Erdos142Sampling
open Real Finset
open scoped Classical Pointwise
lemma many_good {Ω : Type*} [Fintype Ω] (g : Ω→ℝ) (hg : ∀ a,0 ≤ g a)
    {B : ℝ} (hB : 0 ≤ B) (ht : ∑ a,g a ≤ Fintype.card Ω*B) :
    Fintype.card Ω ≤ 2*(univ.filter (fun a => g a ≤ 2*B)).card := by
  classical
  let P := univ.filter (fun a => g a ≤ 2*B)
  let Q := univ \ P
  have hQ : Q.card=Fintype.card Ω-P.card := by simp [Q,Finset.card_sdiff_of_subset (Finset.subset_univ P)]
  have hp := Finset.card_le_univ P
  by_cases hpos : 0 < B
  · have hsum := Finset.sum_le_sum (s:=Q) (fun a ha => show 2*B ≤ g a by
      have hh := (Finset.mem_sdiff.mp ha).2
      exact le_of_lt (lt_of_not_ge (fun hle => hh (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hle⟩))))
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Q) (fun x _ _ => hg x)
    simp only [Finset.sum_const,nsmul_eq_mul] at hsum
    have hcard : (2*(Q.card:ℝ))*B ≤ Fintype.card Ω*B := by nlinarith only [hsum,hsub,ht]
    have hnat : 2*Q.card ≤ Fintype.card Ω := by exact_mod_cast (mul_le_mul_iff_of_pos_right hpos).mp hcard
    change Fintype.card Ω ≤ 2*P.card
    omega
  · have hzero : B=0 := le_antisymm (le_of_not_gt hpos) hB
    subst B
    have hval (a : Ω) : g a ≤ 0 := by
      have hh := Finset.single_le_sum (f:=g) (fun x _ => hg x) (Finset.mem_univ a)
      linarith only [hh,ht]
    simp [hval]; omega

lemma distance_pow (a b c : ℝ) (j : ℕ) :
    |a-b|^j ≤ 2^j*(|a-c|^j+|b-c|^j) := by
  let m := max |a-c| |b-c|
  have hm : 0 ≤ m := (abs_nonneg _).trans (le_max_left _ _)
  have hh : |a-b| ≤ 2*m := by
    have ht := abs_sub_le a c b
    rw [abs_sub_comm c b] at ht
    linarith only [ht,show |a-c| ≤ m from le_max_left _ _,show |b-c| ≤ m from le_max_right _ _]
  have hp := pow_le_pow_left₀ (abs_nonneg _) hh j
  rw [mul_pow] at hp
  apply hp.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total |a-c| |b-c| with h|h
  · simp only [m,max_eq_right h]; linarith only [pow_nonneg (abs_nonneg (a-c)) j]
  · simp only [m,max_eq_left h]; linarith only [pow_nonneg (abs_nonneg (b-c)) j]

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
noncomputable def convolution (A B : Finset G) (x : G) : ℝ :=
  mean (fun a : A => if x+(a:G) ∈ B then (1:ℝ) else 0)
omit [Fintype G] in
lemma shift_subset_sum (D W : Finset G) (z : G) (f : G→ℝ) (hf : ∀ x,0 ≤ f x)
    (h : ∀ x ∈ D,x+z ∈ W) : (∑ x ∈ D,f (x+z)) ≤ ∑ x ∈ W,f x := by
  let U := D.image (fun x => x+z)
  have hU : U ⊆ W := by intro u hu; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu; exact h x hx
  have hi : (∑ x ∈ U,f x)=∑ x ∈ D,f (x+z) := Finset.sum_image (fun _ _ _ _ hh => add_right_cancel hh)
  rw [← hi]; exact Finset.sum_le_sum_of_subset_of_nonneg hU (fun x _ _ => hf x)

omit [Fintype G] in
theorem window_periods (A B S W : Finset G) (hA : A.Nonempty) (hS : S.Nonempty)
    {j q : ℕ} (hj : 2 ≤ j) (hq : 0 < q) :
    ∃ T ⊆ S, A.card^(j*q^2)*S.card ≤ 2*(A+S).card^(j*q^2)*T.card ∧
      ∀ u ∈ T, ∀ v ∈ T, ∀ D ⊆ W, (∀ x ∈ D,x+(u-v) ∈ W) →
        (∑ x ∈ D, |convolution A B (x+(u-v))-convolution A B x|^j) ≤ 8*W.card*(2*exp 1/(q:ℝ))^j := by
  classical
  let : Nonempty A := hA.to_subtype
  let k := j*q^2
  let f (x : G) (a : A) : ℝ := if x+(a:G) ∈ B then 1 else 0
  let E (a : Fin k→A) := ∑ x ∈ W, |sampleMean (f x) a-convolution A B x|^j
  let K := 2*(W.card:ℝ)*(exp 1/(q:ℝ))^j
  let P := univ.filter (fun a : Fin k→A => E a ≤ 2*K)
  have hf x (a : A) : 0 ≤ f x a ∧ f x a ≤ 1 := by unfold f; split <;> norm_num
  have hmean x : mean (f x) ≤ 1 := (mean_row (f x) (hf x)).2.1
  have hc : (∑ x : W, mean (f x)) ≤ (W.card:ℝ) := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one] using
      Finset.sum_le_sum (s:=(univ : Finset W)) (fun x _ => hmean (x:G))
  have hs := matrix_sample (fun x : W => f x) (fun x => hf x) hj hq
  have hEw (a : Fin k→A) :
      (∑ x : W, |sampleMean (f x) a-mean (f x)|^j)=E a := W.sum_coe_sort (fun x => |sampleMean (f x) a-mean (f x)|^j)
  change (∑ a : Fin k→A,∑ x : W, |sampleMean (f x) a-mean (f x)|^j) ≤ 
      2*(Fintype.card A:ℝ)^k*(∑ x : W,mean (f x))*(exp 1/q)^j at hs
  simp_rw [hEw] at hs
  have htt : ∑ a : Fin k→A,E a ≤ Fintype.card (Fin k→A)*K := by
    simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
    have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2*(Fintype.card A:ℝ)^k)) (by positivity : 0 ≤ (exp 1/(q:ℝ))^j)
    dsimp only [K]; nlinarith only [hs,hle]
  have hg := many_good E (fun _ => Finset.sum_nonneg (fun _ _ => pow_nonneg (abs_nonneg _) _)) (by dsimp [K]; positivity) htt
  change Fintype.card (Fin k→A) ≤ 2*P.card at hg
  obtain ⟨T,hTS,ht,hcover⟩ := pack_tuples A S hA hS k P
  have hcount : A.card^k*S.card ≤ 2*(A+S).card^k*T.card := by
    simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at hg
    nlinarith only [Nat.mul_le_mul_right S.card hg,ht]
  refine ⟨T,hTS,hcount,?_⟩
  intro u hu v hv D hD hDW
  obtain ⟨a,ha,b,hb,hm⟩ := hcover u hu v hv
  have hEa := (Finset.mem_filter.mp ha).2
  have hEb := (Finset.mem_filter.mp hb).2
  have hshift (x : G) : sampleMean (f (x+(u-v))) a=sampleMean (f x) b := by
    unfold sampleMean; congr 1; apply Finset.sum_congr rfl
    intro i _; have hi := hm i
    have hx : (x+(u-v))+(a i:G)=x+(b i:G) := by
      calc
        _ = x+(((a i:G)+u)-v) := by abel
        _ = _ := by rw [hi]; abel
    simp only [f,hx]
  have hh := Finset.sum_le_sum (s:=D) (fun x _ => distance_pow (convolution A B (x+(u-v))) (convolution A B x) (sampleMean (f x) b) j)
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at hh
  have he₁ : (∑ x ∈ D, |convolution A B (x+(u-v))-sampleMean (f x) b|^j) ≤ E a := by
    simp_rw [← hshift,abs_sub_comm (convolution A B _)]
    exact shift_subset_sum D W (u-v) (fun x => |sampleMean (f x) a-convolution A B x|^j) (fun x => pow_nonneg (abs_nonneg _) _) hDW
  have he₂ : (∑ x ∈ D, |convolution A B x-sampleMean (f x) b|^j) ≤ E b := by
    simp_rw [abs_sub_comm (convolution A B _)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hD (fun x _ _ => pow_nonneg (abs_nonneg (sampleMean (f x) b-convolution A B x)) j)
  have he := add_le_add he₁ he₂
  have hKb : E a+E b ≤ 4*K := by linarith only [hEa,hEb]
  have h := hh.trans (mul_le_mul_of_nonneg_left (he.trans hKb) (by positivity))
  rw [show 2*exp 1/(q:ℝ)=2*(exp 1/q) by ring,mul_pow]
  dsimp [K] at h; nlinarith only [h]
end Erdos142Sampling

namespace Erdos142Sampling
open Real Finset Erdos142Spectrum
open scoped Classical Pointwise
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
end Erdos142Sampling
namespace Erdos142Sampling
open Finset Real
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G]
noncomputable def translationError (f : G→ℝ) (u : G) (j : ℕ) := ∑ x : G, |f (x+u)-f x|^j

lemma sum_power {ι : Type*} (D : Finset ι) (f : ι→ℝ) (j : ℕ) (hj : 0 < j) :
    |∑ i ∈ D,f i|^j ≤ (D.card:ℝ)^(j-1)*∑ i ∈ D, |f i|^j := by
  have hr := Real.rpow_sum_le_const_mul_sum_rpow D f (p:=(j:ℝ)) (by exact_mod_cast hj)
  have he : (j:ℝ)-1=((j-1:ℕ):ℝ) := by rw [Nat.cast_sub (by omega : 1 ≤ j),Nat.cast_one]
  rw [he] at hr; simp only [Real.rpow_natCast] at hr
  exact (pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs f D) _).trans hr

lemma avg_power {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι→ℝ) (j : ℕ) (hj : 0 < j) :
    |(∑ i,f i)/(Fintype.card ι:ℝ)|^j ≤ (∑ i,|f i|^j)/(Fintype.card ι:ℝ) := by
  have hp : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h := sum_power univ f j hj
  rw [Finset.card_univ] at h
  rw [abs_div,abs_of_pos hp,div_pow]
  apply (div_le_div_iff₀ (pow_pos hp _) hp).mpr
  have hh := mul_le_mul_of_nonneg_right h hp.le
  rw [show (Fintype.card ι:ℝ)^j=(Fintype.card ι:ℝ)^(j-1)*(Fintype.card ι) by rw [← pow_succ,show j-1+1=j by omega]]
  nlinarith only [hh]
end Erdos142Sampling

namespace Erdos142Sampling
open Real Finset
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G]
noncomputable def averageShift (T : Finset G) (f : G→ℝ) (x : G) := (∑ t ∈ T,f (x+t))/(T.card:ℝ)
noncomputable def realWalk (T : Finset G) (f : G→ℝ) : ℕ→G→ℝ
  | 0 => f
  | l+1 => averageShift T (realWalk T f l)
omit [Fintype G] in
lemma window_shift_moment (D W T : Finset G) (hT : 0 < T.card) (f : G→ℝ) (j : ℕ) (hj : 0 < j)
    (hDW : ∀ x ∈ D,∀ t ∈ T,x+t ∈ W) :
    (∑ x ∈ D, |averageShift T f x|^j) ≤ ∑ x ∈ W,|f x|^j := by
  classical
  let : Nonempty T := (Finset.card_pos.mp hT).to_subtype
  have hp : (0:ℝ) < T.card := by exact_mod_cast hT
  have hrow x : |averageShift T f x|^j ≤ (∑ t ∈ T, |f (x+t)|^j)/(T.card:ℝ) := by
    simpa only [averageShift,Fintype.card_coe,T.sum_coe_sort (fun t => f (x+t)),T.sum_coe_sort (fun t => |f (x+t)|^j)] using avg_power (fun t : T => f (x+t)) j hj
  have hs := Finset.sum_le_sum (s:=D) (fun x _ => hrow x)
  rw [← Finset.sum_div,Finset.sum_comm] at hs
  apply hs.trans
  apply (div_le_iff₀ hp).mpr
  have he := Finset.sum_le_sum (s:=T) (fun t ht =>
    shift_subset_sum D W t (fun x => |f x|^j) (fun x => pow_nonneg (abs_nonneg _) _) (fun x hx => hDW x hx t ht))
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_comm] using he

omit [Fintype G] in
lemma window_single_error (D T : Finset G) (hT : 0 < T.card) (f : G→ℝ) (j : ℕ) (hj : 0 < j) {E : ℝ}
    (h : ∀ t ∈ T,(∑ x ∈ D, |f (x+t)-f x|^j) ≤ E) : (∑ x ∈ D, |averageShift T f x-f x|^j) ≤ E := by
  classical
  let : Nonempty T := (Finset.card_pos.mp hT).to_subtype
  have hp : (0:ℝ) < T.card := by exact_mod_cast hT
  have hrow x : |averageShift T f x-f x|^j ≤ (∑ t ∈ T, |f (x+t)-f x|^j)/(T.card:ℝ) := by
    have hh := avg_power (fun t : T => f (x+t)-f x) j hj
    simp only [T.sum_coe_sort (fun t => f (x+t)-f x),T.sum_coe_sort (fun t => |f (x+t)-f x|^j),Fintype.card_coe] at hh
    have he : averageShift T f x-f x=(∑ t ∈ T,(f (x+t)-f x))/(T.card:ℝ) := by
      unfold averageShift; rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]; field_simp
    simpa only [he] using hh
  have hs := Finset.sum_le_sum (s:=D) (fun x _ => hrow x)
  rw [← Finset.sum_div,Finset.sum_comm] at hs
  apply hs.trans
  apply (div_le_iff₀ hp).mpr
  simpa [translationError,mul_comm] using Finset.sum_le_sum h

omit [Fintype G] in
theorem window_walk (D : ℕ→Finset G) (T : Finset G) (hT : 0 < T.card) (f : G→ℝ)
    (j l : ℕ) (hj : 0 < j) {E : ℝ}
    (hDW : ∀ i < l, ∀ x ∈ D i,∀ t ∈ T,x+t ∈ D (i+1))
    (h : ∀ i < l,∀ t ∈ T,(∑ x ∈ D i,|f (x+t)-f x|^j) ≤ E) :
    (∑ x ∈ D 0, |realWalk T f l x-f x|^j) ≤ (l:ℝ)^j*E := by
  let d (i : ℕ) (x : G) := realWalk T f (i+1) x-realWalk T f i x
  have hs (i r : ℕ) (hr : r+i < l) : (∑ x ∈ D r,|d i x|^j) ≤ E := by
    induction i generalizing r with
    | zero => exact window_single_error (D r) T hT f j hj (h r (by omega))
    | succ i ih =>
      have he x : d (i+1) x=averageShift T (d i) x := by
        change averageShift T (realWalk T f (i+1)) x-averageShift T (realWalk T f i) x=_
        unfold averageShift; rw [← sub_div,← Finset.sum_sub_distrib]
      simp_rw [he]; exact (window_shift_moment (D r) (D (r+1)) T hT (d i) j hj (hDW r (by omega))).trans (ih (r+1) (by omega))
  have htel x (i : ℕ) : (∑ k ∈ range i,d k x)=realWalk T f i x-f x := by
    induction i with
    | zero => simp [realWalk]
    | succ i ih => rw [Finset.sum_range_succ,ih]; dsimp [d]; ring
  have hrow x := sum_power (range l) (fun i => d i x) j hj
  have hh := Finset.sum_le_sum (s:=D 0) (fun x _ => hrow x)
  simp only [htel,Finset.card_range] at hh
  rw [← Finset.mul_sum,Finset.sum_comm] at hh
  have hsum := Finset.sum_le_sum (s:=range l) (fun i hi => hs i 0 (by simpa using Finset.mem_range.mp hi))
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hsum
  have ht := hh.trans (mul_le_mul_of_nonneg_left hsum (pow_nonneg (Nat.cast_nonneg l : (0:ℝ) ≤ l) _))
  rw [← mul_assoc,← pow_succ,show j-1+1=j by omega] at ht; exact ht
end Erdos142Sampling
namespace Erdos142SpectralWalk
open Finset Complex Erdos142Spectrum
open scoped ComplexConjugate Classical
variable {G : Type*} [Fintype G] [AddCommGroup G]
noncomputable def step (T : Finset G) (f : G→ℂ) (x : G) := (∑ t ∈ T, f (x+t))/(T.card:ℂ)
noncomputable def walk (T : Finset G) (f : G→ℂ) : ℕ→G→ℂ
  | 0 => f
  | l+1 => step T (walk T f l)
noncomputable def density (A B : Finset G) (x : G) :=
  (∑ a ∈ A, if x+a ∈ B then (1:ℂ) else 0)/(A.card:ℂ)
noncomputable def multiplier (T : Finset G) (ψ : AddChar G ℂ) := mass T ψ/(T.card:ℂ)

lemma walk_invert (A B T : Finset G) (ha : 0 < A.card) (ht : 0 < T.card) (l : ℕ) (x : G) :
    (Fintype.card G:ℂ)*A.card*walk T (density A B) l x =
    ∑ ψ : AddChar G ℂ, ψ x*mass A ψ*conj (mass B ψ)*(multiplier T ψ)^l := by
  induction l generalizing x with
  | zero =>
    simp only [walk,pow_zero,mul_one]
    have hA : (A.card:ℂ)≠0 := by exact_mod_cast ha.ne'
    have hleft : (Fintype.card G:ℂ)*A.card*density A B x=(Fintype.card G:ℂ)*(∑ a ∈ A, if x+a ∈ B then (1:ℂ) else 0) := by
      unfold density; field_simp
    rw [hleft]
    symm
    calc
      _ = ∑ ψ : AddChar G ℂ, ∑ a ∈ A,∑ b ∈ B,ψ (x+a-b) := by
        apply Finset.sum_congr rfl; intro ψ _
        simp [mass,map_sum,Finset.sum_mul,Finset.mul_sum,sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj,mul_assoc]
        exact Finset.sum_comm
      _ = ∑ a ∈ A, ∑ b ∈ B, ∑ ψ : AddChar G ℂ, ψ (x+a-b) := by
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
      _ = _ := by simp_rw [AddChar.sum_apply_eq_ite,sub_eq_zero]; rw [Finset.mul_sum]; simp only [Finset.sum_ite_eq]; apply Finset.sum_congr rfl; intro a _; split_ifs <;> simp_all
  | succ l ih =>
    have hT : (T.card:ℂ)≠0 := by exact_mod_cast ht.ne'
    unfold walk step
    rw [← mul_div_assoc,Finset.mul_sum]; simp_rw [ih]
    rw [Finset.sum_comm,Finset.sum_div]
    apply Finset.sum_congr rfl; intro ψ _
    have he (t : G) : ψ (x+t)*mass A ψ*conj (mass B ψ)*(multiplier T ψ)^l =
        (ψ x*mass A ψ*conj (mass B ψ)*(multiplier T ψ)^l)*ψ t := by rw [AddChar.map_add_eq_mul]; ring
    simp_rw [he]; rw [← Finset.mul_sum,pow_succ]; unfold multiplier mass; ring

end Erdos142SpectralWalk
namespace Erdos142Sampling
open Real Finset Erdos142Spectrum
open scoped Classical Pointwise
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
omit [Fintype G] in
lemma complex_density (A B : Finset G) (x : G) :
    (convolution A B x:ℂ)=Erdos142SpectralWalk.density A B x := by
  unfold Erdos142Sampling.convolution Erdos142Sampling.mean Erdos142SpectralWalk.density
  rw [A.sum_coe_sort (fun a => if x+a ∈ B then (1:ℝ) else 0)]
  simp only [Fintype.card_coe,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> simp
omit [Fintype G] in
lemma complex_walk (A B T : Finset G) (l : ℕ) (x : G) :
    (realWalk T (convolution A B) l x:ℂ)=Erdos142SpectralWalk.walk T (Erdos142SpectralWalk.density A B) l x := by
  induction l generalizing x with
  | zero => exact complex_density _ _ _
  | succ l ih => simp only [realWalk,averageShift,Erdos142SpectralWalk.walk,Erdos142SpectralWalk.step,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast,ih]

end Erdos142Sampling

namespace Erdos142Sampling
open Real Finset Erdos142Spectrum
open scoped Classical Pointwise
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
omit [Fintype G] [AddCommGroup G] [DecidableEq G] in
lemma sum_abs_cap (D : Finset G) (f : G→ℝ) {j : ℕ} (hj : 0 < j) {η : ℝ} (hη : 0 ≤ η)
    (he : (∑ x ∈ D,|f x|^j) ≤ D.card*η^j) : (∑ x ∈ D,|f x|) ≤ D.card*η := by
  have ha := sum_power D (fun x => |f x|) j hj
  have hn : 0 ≤ ∑ x ∈ D,|f x| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  simp only [abs_of_nonneg hn,abs_abs] at ha
  have hh := ha.trans (mul_le_mul_of_nonneg_left he (pow_nonneg (Nat.cast_nonneg _) _))
  rw [← mul_assoc,← pow_succ,show j-1+1=j by omega,← mul_pow] at hh
  exact le_of_not_gt (fun h => (pow_lt_pow_left₀ h (mul_nonneg (Nat.cast_nonneg _) hη) hj.ne').not_ge hh)

end Erdos142Sampling

namespace Erdos142Sampling
open Real Finset Erdos142Spectrum
open scoped Classical Pointwise
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
end Erdos142Sampling
namespace Erdos142RectTransfer
open Real Finset
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
noncomputable def flagSet (A : Finset G) (x : G) : ℝ := if x ∈ A then 1 else 0
noncomputable def pairSum (B C : Finset G) (f : G→ℝ) (z : G) :=
  ∑ x ∈ C,∑ y ∈ B,f (z+y-x)
noncomputable def smooth (A S : Finset G) (u : G) := ∑ z ∈ S,flagSet A (u+z)
noncomputable def corr (A : Finset G) (Q : ℝ) (t d : G) :=
  Q/(A.card:ℝ)^2*(∑ a ∈ A,flagSet A (a+(t+d)))
end Erdos142RectTransfer

namespace Erdos142RectTransfer
open Real Finset Erdos142Spectrum
open scoped Classical Pointwise
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
omit [Fintype G] in
lemma rect_convolution (B C P : Finset G) (z : G) :
    (∑ w ∈ C.image (fun x => -x), Erdos142Sampling.convolution B P (w+z))=pairSum B C (flagSet P) z/B.card := by
  classical
  rw [Finset.sum_image (fun _ _ _ _ hh => neg_injective hh)]
  unfold pairSum
  rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro x _
  unfold Erdos142Sampling.convolution Erdos142Sampling.mean
  rw [B.sum_coe_sort (fun a => if -x+z+a ∈ P then (1:ℝ) else 0),Fintype.card_coe]
  congr 1; apply Finset.sum_congr rfl; intro y _
  simp only [flagSet,show -x+z+y=z+y-x by abel]

end Erdos142RectTransfer

namespace Erdos142Balanced
open Finset Real Erdos142Spectrum Erdos142Moments Erdos142Half Erdos142Law Erdos142RectSifting Erdos142RectTransfer
open scoped Classical Pointwise
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
end Erdos142Balanced
namespace Erdos142WeightedCenters
open Finset
open scoped Classical
variable {G X Y : Type*} [Fintype G] [AddCommGroup G] [Fintype X] [Fintype Y]
noncomputable def ind (A : Finset G) (x : G) : ℝ := if x ∈ A then 1 else 0
noncomputable def row (A : Finset G) (u : X→G) (c : G) :=
  (∑ i,ind A (c+u i))/(Fintype.card X:ℝ)
end Erdos142WeightedCenters

namespace Erdos142WeightedCenters
open Finset Erdos142Law
open scoped Classical
variable {G X Y : Type*} [Fintype G] [AddCommGroup G] [Fintype X] [Fintype Y]
end Erdos142WeightedCenters
namespace Erdos142Spectrum
open Real Finset
variable {G : Type*} [Fintype G] [AddCommGroup G]
end Erdos142Spectrum

namespace Erdos142Geometry
open Finset Real Erdos142Spectrum Erdos142Law Erdos142Half
open scoped Classical Pointwise
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
end Erdos142Geometry

namespace Erdos142Geometry
open Finset Real Erdos142Spectrum Erdos142Half Erdos142Law Erdos142Balanced
open scoped Classical Pointwise
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
end Erdos142Geometry

namespace Erdos142Spectrum
open Finset Real Erdos142RelativeSpan
open scoped Classical ComplexConjugate
variable {G : Type*} [Fintype G] [AddCommGroup G]
noncomputable def imageMass {E : Type*} (B : Finset E) (f : E→G) (ψ : AddChar G ℂ) := ∑ b ∈ B,ψ (f b)
noncomputable def mapSpectrum {E : Type*} (A : Finset E) (f : E→G) (η : ℝ) : Finset (AddChar G ℂ) :=
  univ.filter (fun ψ => η*A.card ≤ ‖imageMass A f ψ‖)
theorem map_direction_bound {E : Type*} (f : E→G) (A B : Finset E) (hAB : A ⊆ B) (L : Finset (AddChar G ℂ))
    (θ : AddChar G ℂ→ℂ) {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1) (hA : 0 < A.card)
    (hθ : ∀ ψ ∈ L, ‖θ ψ‖ ≤ 1)
    (hc : ∀ ψ ∈ L, η*A.card ≤ ∑ a ∈ A, (θ ψ*ψ (f a)).re)
    (hB : ∀ T ⊆ L, ∀ U ⊆ T, ‖imageMass B f ((∑ ψ ∈ U, ψ) - ∑ ψ ∈ T \ U, ψ)‖ ≤ B.card*(η/4)^T.card) :
    η^2*L.card ≤ 16*log ((B.card:ℝ)/A.card) := by
  classical
  apply local_moment_rank A B hAB L (fun ψ x => (θ ψ*ψ (f x)).re) hη hη₁ hA _ hc
  · intro T hT
    apply mixed_moment B T (fun ψ x => θ ψ*ψ (f x))
    intro U hU
    let V := T \ U
    let C := (∏ ψ ∈ U, θ ψ)*(∏ ψ ∈ V, conj (θ ψ))
    have he : (∑ x ∈ B, (∏ ψ ∈ U, θ ψ*ψ (f x))*(∏ ψ ∈ V, conj (θ ψ*ψ (f x)))) =
        C * imageMass B f ((∑ ψ ∈ U, ψ) - ∑ ψ ∈ V, ψ) := by
      dsimp only [imageMass,C]; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x _
      simp_rw [map_mul,Finset.prod_mul_distrib,AddChar.sub_apply,AddChar.sum_apply,AddChar.map_neg_eq_conj]
      ring
    have hUθ : (∏ ψ ∈ U, ‖θ ψ‖) ≤ 1 := Finset.prod_le_one (fun ψ _ => norm_nonneg _) (fun ψ h => hθ ψ (hT (hU h)))
    have hVθ : (∏ ψ ∈ V, ‖conj (θ ψ)‖) ≤ 1 := Finset.prod_le_one (fun ψ _ => norm_nonneg _)
      (fun ψ h => by simpa using hθ ψ (hT (Finset.mem_sdiff.mp h).1))
    have hC : ‖C‖ ≤ 1 := by simpa [C,norm_mul] using mul_le_mul hUθ hVθ (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) zero_le_one
    rw [he,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hC).trans (hB T hT U hU)
  · intro ψ hψ x
    exact (Complex.abs_re_le_norm _).trans (by simpa [norm_mul,ψ.norm_apply] using hθ ψ hψ)
theorem map_spectrum_cover {E : Type*} (f : E→G) (A B : Finset E) (hAB : A ⊆ B) {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1)
    (hA : 0 < A.card) {k : ℕ} (hk : 16*log ((B.card:ℝ)/A.card) < η^2*k) (hk₀ : 0 < k) :
    let F := {ψ : AddChar G ℂ | (η/4)^k*B.card < ‖imageMass B f ψ‖}
    ∃ L ⊆ mapSpectrum A f η, L.card < k ∧ ∀ ψ ∈ mapSpectrum A f η, nearSpan F L ψ := by
  classical
  intro F
  have hB := hA.trans_le (Finset.card_le_card hAB)
  have hBr : (0:ℝ) < B.card := by exact_mod_cast hB
  have ht : 0 < η/4 := by positivity
  have ht₁ : η/4 < 1 := by linarith
  have he : (η/4)^k < 1 := pow_lt_one₀ ht.le ht₁ hk₀.ne'
  have hz : (0:AddChar G ℂ) ∈ F := by
    change _<‖imageMass B f 0‖
    simpa [imageMass,AddChar.zero_apply,Real.norm_eq_abs,abs_of_pos hBr] using mul_lt_of_lt_one_left hBr he
  have hs : ∀ ψ ∈ F, -ψ ∈ F := by
    intro ψ hψ
    have h : imageMass B f (-ψ)=conj (imageMass B f ψ) := by simp [imageMass,AddChar.neg_apply,AddChar.map_neg_eq_conj]
    change (η/4)^k*B.card<‖imageMass B f ψ‖ at hψ
    change _<‖imageMass B f (-ψ)‖; simpa [h] using hψ
  obtain ⟨L,hL,hsep,hcov⟩ := cover F hz hs (mapSpectrum A f η)
  refine ⟨L,hL,?_,hcov⟩
  by_contra! hlarge
  obtain ⟨P,hP,hcard⟩ := Finset.exists_subset_card_eq hlarge
  let θ (ψ : AddChar G ℂ) := conj (imageMass A f ψ)/(‖imageMass A f ψ‖:ℂ)
  have hspec ψ (hψ : ψ ∈ P) : η*A.card ≤ ‖imageMass A f ψ‖ := (Finset.mem_filter.mp (hL (hP hψ))).2
  have hn ψ (hψ : ψ ∈ P) : imageMass A f ψ≠0 := norm_pos_iff.mp ((mul_pos hη (by exact_mod_cast hA)).trans_le (hspec ψ hψ))
  have hθ ψ (hψ : ψ ∈ P) : ‖θ ψ‖ ≤ 1 := (rotate_sum _ (hn ψ hψ)).1.le
  have hc ψ (hψ : ψ ∈ P) : η*A.card ≤ ∑ x ∈ A,(θ ψ*ψ (f x)).re := by
    have he' : (θ ψ*imageMass A f ψ).re=∑ x ∈ A,(θ ψ*ψ (f x)).re := by simp [imageMass,Finset.mul_sum,Complex.re_sum]
    rw [← he',(rotate_sum _ (hn ψ hψ)).2]; exact hspec ψ hψ
  have hbound := map_direction_bound f A B hAB P θ hη hη₁ hA hθ hc (by
    intro T hT U hU
    by_cases hne : T.Nonempty
    · have ha := hsep T (hT.trans hP) hne U hU
      change ¬ (η/4)^k*B.card < _ at ha
      have hc' : T.card ≤ k := (Finset.card_le_card hT).trans_eq hcard
      have hpow := pow_le_pow_of_le_one ht.le ht₁.le hc'
      exact (le_of_not_gt ha).trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hpow hBr.le)
    · have heT := Finset.not_nonempty_iff_eq_empty.mp hne
      subst T; simp_all [imageMass,AddChar.zero_apply])
  rw [hcard] at hbound; linarith
end Erdos142Spectrum

namespace Erdos142Spectrum
open Finset Real Erdos142RelativeSpan
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
noncomputable def shiftSamples {W : Type*} (q : W→G) : G×W ≃ G×W where
  toFun z := (z.1+q z.2,z.2)
  invFun z := (z.1-q z.2,z.2)
  left_inv := by intro z; simp
  right_inv := by intro z; simp
omit [Fintype G] [DecidableEq G] in
lemma cube_mass (C : Finset G) (k : ℕ) (ψ : AddChar G ℂ) :
    (∑ w : Fin k→C,ψ (∑ i,(w i:G)))=(mass C ψ)^k := by
  have hh (w : Fin k→C) (I : Finset (Fin k)) : ψ (∑ i ∈ I,(w i:G))=∏ i ∈ I,ψ (w i:G) := by
    classical
    induction I using Finset.induction_on with
    | empty => simp [AddChar.map_zero_eq_one]
    | insert i I hi ih => simp [hi,AddChar.map_add_eq_mul,ih]
  simp_rw [hh]
  rw [← Fintype.prod_sum (κ:=fun _ : Fin k => C) (fun (_ : Fin k) (c : C) => ψ (c:G))]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [C.sum_coe_sort (fun c => ψ c)]; rfl
omit [DecidableEq G] in
theorem smoothed_cover (A B C : Finset G) (k : ℕ) (hA : 0 < A.card) (hC : 0 < C.card)
    (hk : 0 < k) (hbound : 16*log ((B.card:ℝ)/A.card) < (1/2:ℝ)^2*k)
    (hsub : ∀ a ∈ A,∀ w : Fin k→C,a-(∑ i,(w i:G)) ∈ B) :
    ∃ L : Finset (AddChar G ℂ), L.card < k ∧ ∀ ψ ∈ spectrum A (1/2),
      nearSpan {χ : AddChar G ℂ | (1/8:ℝ)*C.card<‖mass C χ‖} L ψ := by
  classical
  let W := Fin k→C
  let q (w : W) := ∑ i,(w i:G)
  let T := A×ˢ(univ : Finset W)
  let D := (B×ˢ(univ : Finset W)).map (shiftSamples q).toEmbedding
  let f (z : G×W) := z.1
  have hcw : (Fintype.card W) = C.card^k := by simp [W]
  have hw : (0:ℝ) < Fintype.card W := by rw [hcw]; exact_mod_cast pow_pos hC k
  have hTc : T.card=A.card*Fintype.card W := by simp [T]
  have hDc : D.card=B.card*Fintype.card W := by simp [D]
  have hT : 0 < T.card := by rw [hTc,hcw]; positivity
  have hTD : T ⊆ D := by
    intro z hz
    have ha := (Finset.mem_product.mp hz).1
    apply Finset.mem_map.mpr
    exact ⟨(z.1-q z.2,z.2),Finset.mem_product.mpr ⟨hsub _ ha _,Finset.mem_univ _⟩,by simp [shiftSamples]⟩
  have hR : (D.card:ℝ)/T.card=(B.card:ℝ)/A.card := by rw [hDc,hTc]; push_cast; field_simp
  have hmA (ψ : AddChar G ℂ) : imageMass T f ψ=(Fintype.card W:ℂ)*mass A ψ := by
    simp [T,imageMass,f,Finset.sum_product,mass,Finset.mul_sum]
  have hmB (ψ : AddChar G ℂ) : imageMass D f ψ=mass B ψ*(mass C ψ)^k := by
    unfold imageMass; dsimp only [D]; rw [Finset.sum_map,Finset.sum_product]
    change (∑ b ∈ B,∑ w:W,ψ (b+q w))=_
    simp_rw [AddChar.map_add_eq_mul,← Finset.mul_sum]
    rw [show (∑ w:W,ψ (q w))=(mass C ψ)^k from cube_mass C k ψ,← Finset.sum_mul]; rfl
  obtain ⟨L,_,hL,hcov⟩ := map_spectrum_cover f T D hTD (by norm_num : (0:ℝ) < 1/2) (by norm_num)
    hT (by rwa [hR]) hk
  refine ⟨L,hL,?_⟩
  intro ψ hψ
  have hspec := (Finset.mem_filter.mp hψ).2
  change (1/2:ℝ)*A.card ≤ ‖mass A ψ‖ at hspec
  have hψ' : ψ ∈ mapSpectrum T f (1/2) := by
    apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,?_⟩
    rw [hmA,norm_mul,hTc]; push_cast; simp only [Complex.norm_natCast]
    nlinarith only [mul_le_mul_of_nonneg_right hspec hw.le]
  obtain ⟨χ,hχ,U,hU,V,hV,he⟩ := hcov ψ hψ'
  refine ⟨χ,?_,U,hU,V,hV,he⟩
  change (1/8:ℝ)*C.card<‖mass C χ‖
  change ((1/2:ℝ)/4)^k*D.card<‖imageMass D f χ‖ at hχ
  rw [hmB,norm_mul,norm_pow,hDc,hcw] at hχ
  push_cast at hχ
  by_contra! hn
  have ha := pow_le_pow_left₀ (norm_nonneg _) hn k
  have hb : ‖mass B χ‖ ≤ B.card := by
    apply (norm_sum_le B _).trans; simp [χ.norm_apply]
  have ht := mul_le_mul hb ha (pow_nonneg (norm_nonneg _) _) (Nat.cast_nonneg _)
  rw [mul_pow] at ht
  norm_num1 at hχ
  nlinarith only [hχ,ht]
end Erdos142Spectrum

namespace Erdos142Spectrum
open Real Finset Erdos142RelativeSpan
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
end Erdos142Spectrum

namespace Erdos142Sampling
open Real Finset Erdos142Spectrum
open scoped Classical Pointwise
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
end Erdos142Sampling

namespace Erdos142Sampling
open Real Finset Erdos142Spectrum
open scoped Classical Pointwise
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
end Erdos142Sampling

namespace Erdos142Sampling
open Real Finset Erdos142Spectrum
open scoped Classical Pointwise
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
end Erdos142Sampling

namespace Erdos142RectTransfer
open Real Finset Erdos142Spectrum
open scoped Classical Pointwise
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
end Erdos142RectTransfer

namespace Erdos142Balanced
open Finset Real Erdos142Spectrum Erdos142Moments Erdos142Half Erdos142Law Erdos142RectSifting Erdos142RectTransfer
open scoped Classical Pointwise
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
end Erdos142Balanced

namespace Erdos142Geometry
open Finset Real Erdos142Spectrum
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
end Erdos142Geometry

namespace Erdos142Geometry
open Finset Real Erdos142Spectrum Erdos142Half Erdos142Law Erdos142Balanced
open scoped Classical Pointwise
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
end Erdos142Geometry

namespace Erdos142RectTransfer
open Erdos142Sampling Erdos142Spectrum Finset Real
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
omit [Fintype G] [DecidableEq G] in
lemma walk_mono (T : Finset G) {f g : G→ℝ} (h : ∀ u,f u ≤ g u) (l : ℕ) (u:G) :
    realWalk T f l u ≤ realWalk T g l u := by
  induction l generalizing u with
  | zero => exact h u
  | succ l ih => exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun t _ => ih (u+t))) (Nat.cast_nonneg _)
omit [Fintype G] [DecidableEq G] in
lemma walk_const (T : Finset G) (hT : 0 < T.card) (v : ℝ) (l : ℕ) (u:G) :
    realWalk T (fun _ => v) l u=v := by
  induction l generalizing u with
  | zero => rfl
  | succ l ih => simp [realWalk,averageShift,ih,hT.ne']
omit [Fintype G] [DecidableEq G] in
lemma walk_scale_shift (T : Finset G) (v : ℝ) (t : G) (f : G→ℝ) (l : ℕ) (u : G) :
    realWalk T (fun x => v*f (t+x)) l u=v*realWalk T f l (t+u) := by
  induction l generalizing u with
  | zero => rfl
  | succ l ih => simp only [realWalk,averageShift,ih,add_assoc,← Finset.mul_sum]; ring
omit [Fintype G] [DecidableEq G] in
lemma walk_sum_shifts (T S : Finset G) (f : G→ℝ) (l : ℕ) (u : G) :
    realWalk T (fun x => ∑ s ∈ S,f (x+s)) l u=∑ s ∈ S,realWalk T f l (u+s) := by
  induction l generalizing u with
  | zero => rfl
  | succ l ih =>
    simp only [realWalk,averageShift,ih,← Finset.sum_div]
    rw [Finset.sum_comm]; congr 1; apply Finset.sum_congr rfl; intro s _
    apply Finset.sum_congr rfl; intro t _; congr 1; abel
omit [Fintype G] in
lemma conv_eq_avg (B P : Finset G) (u : G) :
    convolution B P u=(∑ b ∈ B,flagSet P (u+b))/(B.card:ℝ) := by
  unfold Erdos142Sampling.convolution Erdos142Sampling.mean; rw [B.sum_coe_sort (fun b => if u+b ∈ P then (1:ℝ) else 0),Fintype.card_coe]; rfl
omit [Fintype G] in
lemma walk_conv (T B P : Finset G) (l : ℕ) (u : G) :
    realWalk T (convolution B P) l u=(∑ b ∈ B,realWalk T (flagSet P) l (u+b))/(B.card:ℝ) := by
  have he : convolution B P=(fun x => ((B.card:ℝ)⁻¹)*(∑ b ∈ B,flagSet P ((0:G)+x+b))) := by
    funext x; rw [conv_eq_avg]; simp [div_eq_mul_inv,mul_comm]
  rw [he,walk_scale_shift T ((B.card:ℝ)⁻¹) 0 (fun v => ∑ b ∈ B,flagSet P (v+b)) l u,zero_add,walk_sum_shifts,div_eq_mul_inv,mul_comm]
end Erdos142RectTransfer

namespace Erdos142Sampling
open Real Finset Erdos142Spectrum
open scoped Classical Pointwise
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
end Erdos142Sampling

namespace Erdos142Sampling
open Real Finset Erdos142Spectrum
open scoped Classical Pointwise
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
end Erdos142Sampling

namespace Erdos142RectTransfer
open Real Finset Erdos142Spectrum
open scoped Classical Pointwise
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
end Erdos142RectTransfer

namespace Erdos142Balanced
open Finset Real Erdos142Spectrum Erdos142Moments Erdos142Half Erdos142Law Erdos142RectSifting Erdos142RectTransfer
open scoped Classical Pointwise
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
end Erdos142Balanced

namespace Erdos142Geometry
open Finset Real Erdos142Spectrum Erdos142Half Erdos142Law Erdos142Balanced
open scoped Classical Pointwise
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
end Erdos142Geometry
namespace Erdos142Centers
open Finset
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G]
noncomputable def centered (A D : Finset G) (x : G) := D.filter (fun y => x+y ∈ A)
end Erdos142Centers
namespace Erdos142Geometry
end Erdos142Geometry

namespace Erdos142Geometry
open Finset Real Erdos142Spectrum Erdos142Centers Erdos142Law
open scoped Classical Pointwise
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
end Erdos142Geometry


namespace Erdos142Geometry
open Finset Real Erdos142Spectrum Erdos142Centers Erdos142Law
open scoped Classical Pointwise
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
end Erdos142Geometry

namespace Erdos142Geometry
open Finset Real Erdos142Spectrum
open scoped Classical Pointwise
variable {p : ℕ} [NeZero p]
end Erdos142Geometry
namespace Erdos142CorrParameters
open Real
def rounds (h : ℕ) := 1000*(h+1)
def order (h : ℕ) := 102*h^2
def rank (h : ℕ) := 10^22*h^6
def mesh (h : ℕ) := 2^(1000*h)
lemma finish {h : ℕ} {α : ℝ} (hα : 1 ≤ α*(2:ℝ)^h) : 1 < (1001/1000:ℝ)^(rounds h)*α := by
  have hb : (2:ℝ) ≤ (1001/1000:ℝ)^1000 := by
    have he := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/1000) 1000
    rw [show (1:ℝ)+1/1000=1001/1000 by norm_num] at he
    simpa only [Nat.cast_ofNat,show (1:ℝ)+1000*(1/1000)=2 by norm_num] using he
  have ha : 0 < α := pos_of_mul_pos_left (zero_lt_one.trans_le hα) (by positivity : 0 ≤ (2:ℝ)^h)
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hb (h+1)
  unfold rounds; rw [pow_mul]
  have hx := mul_le_mul_of_nonneg_right hp ha.le
  apply lt_of_lt_of_le _ hx; rw [pow_succ]; nlinarith only [hα]
end Erdos142CorrParameters

namespace Erdos142CorrParameters
open Real
end Erdos142CorrParameters

namespace Erdos142CorrParameters
lemma volume {h : ℕ} (hh : 100 ≤ h) :
    let Q := 128*mesh h*(order h+1)
    let q := 2*Q^(7*rounds h+1)
    8*(2^h)^2*((2*q+1)^2)^(rounds h*rank h) ≤ 2^(10^35*h^9) := by
  let k := rank h
  let m := rounds h
  let Q := 128*mesh h*(order h+1)
  let q := 2*Q^(7*m+1)
  change 8*((2:ℕ)^h)^2*((2*q+1)^2)^(m*k) ≤ _
  have hb : 10000 ≤ h^2 := by nlinarith only [Nat.pow_le_pow_left hh 2]
  have hg : h ≤ 2^h := Nat.lt_two_pow_self.le
  have hj : order h+1 ≤ 2^(10+2*h) := by
    have hs := Nat.pow_le_pow_left hg 2
    rw [← pow_mul,Nat.mul_comm h 2] at hs
    unfold order; rw [pow_add]
    have hp : 0 < 2^(2*h) := by positivity
    omega
  have hQ : Q ≤ 2^(1200*h) := by
    calc
      Q ≤ 2^7*2^(1000*h)*2^(10+2*h) := Nat.mul_le_mul_left _ hj
      _ ≤ _ := by rw [← pow_add,← pow_add]; apply Nat.pow_le_pow_right (by decide); omega
  have hq : q ≤ 2^(1+1200*h*(7*m+1)) := by
    calc
      q ≤ 2*(2^(1200*h))^(7*m+1) := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hQ _)
      _ = _ := by rw [← pow_mul,pow_add (2:ℕ) 1 (1200*h*(7*m+1)),pow_one]
  have hqp : 0 < q := by dsimp [q,Q,mesh]; positivity
  have hq' : 2*q+1 ≤ 2^(3+1200*h*(7*m+1)) := by
    rw [show 3+1200*h*(7*m+1)=2+(1+1200*h*(7*m+1)) by omega,pow_add]; omega
  have hh' : 0 < h := by omega
  calc
    _ ≤ 8*(2^h)^2*((2^(3+1200*h*(7*m+1)))^2)^(m*k) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left hq' _) _)
    _ = 2^(3+2*h+2*(3+1200*h*(7*m+1))*m*k) := by
      rw [show (8:ℕ)=2^3 by decide,← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add]; congr 1; ring
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      dsimp [m,k,rank,rounds]
      have ha (i : ℕ) (hi : i ≤ 9) : h^i ≤ h^9 := Nat.pow_le_pow_right hh' hi
      nlinarith only [ha 0 (by decide),ha 1 (by decide),ha 6 (by decide),ha 7 (by decide),ha 8 (by decide),ha 9 le_rfl]
end Erdos142CorrParameters
namespace Erdos142CorrParameters
open Real
end Erdos142CorrParameters

namespace Erdos142Geometry
open Real Erdos142CorrParameters
end Erdos142Geometry
namespace Erdos142Fourier
open ZMod Finset Complex
end Erdos142Fourier


namespace Erdos142Geometry
open Real Finset Erdos142Fourier
end Erdos142Geometry

namespace Erdos142Geometry
open Real
end Erdos142Geometry


namespace Erdos142RectSifting
open Finset Real
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
end Erdos142RectSifting


namespace Erdos142RectSifting
open Finset Real
open scoped Classical
variable {X I : Type*} [Fintype X] [Fintype I] [Nonempty I]
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
end Erdos142RectSifting


namespace Erdos142Balanced
open Finset Erdos142Half Erdos142Law Erdos142RectSifting
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
end Erdos142Balanced


namespace Erdos142RectTransfer
open Finset Erdos142Spectrum Erdos142Moments Erdos142Sampling
open scoped Classical ComplexConjugate
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
end Erdos142RectTransfer


namespace Erdos142RectTransfer
open Finset Erdos142Sampling Erdos142Spectrum Real
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
noncomputable def kernel {I : Type*} (S : Finset I) (d : I→G) (f : G→ℝ) (x:G) :=
  (∑ i ∈ S,f (x+d i))/(S.card:ℝ)
end Erdos142RectTransfer


namespace Erdos142Sampling
open Real Finset Erdos142Spectrum
open scoped Classical Pointwise
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
end Erdos142Sampling


namespace Erdos142Sampling
open Real Finset Erdos142Spectrum
open scoped Classical Pointwise
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
end Erdos142Sampling


namespace Erdos142RectTransfer
open Finset Real Erdos142Sampling Erdos142Spectrum
open scoped Classical Pointwise
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
end Erdos142RectTransfer


namespace Erdos142RectSifting
open Finset Real
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
end Erdos142RectSifting


namespace Erdos142MomentGrowth

/- Some consecutive pair of moments balances the logarithmic energy cost against density gain. -/
end Erdos142MomentGrowth


namespace Erdos142MomentGrowth
open Finset
open scoped Classical
end Erdos142MomentGrowth


namespace Erdos142MomentGrowth
open Finset
open scoped Classical
noncomputable def raw {X : Type*} (S : Finset X) (f : X→X→ℝ) (n : ℕ) :=
  ∑ x ∈ S,∑ y ∈ S,f x y^n
end Erdos142MomentGrowth


namespace Erdos142MomentGrowth
open Finset
open scoped Classical
end Erdos142MomentGrowth


namespace Erdos142ContinuousBudget
open Real
structure Choice (h : ℕ) where
  gain : ℕ
  bits : ℕ
  positive : 1 ≤ gain
  gain_le : gain ≤ 2*h+1
  bits_le : bits ≤ 2*h+3
  budget : bits^2 ≤ 524288*h*gain
def steps (h : ℕ) := 1000*(h+1)
def order (h : ℕ) := 202*h^2
def unitRank (h : ℕ) := 10^28*h^5
def rank {h : ℕ} (c : Choice h) := unitRank h*c.gain
def mesh (h : ℕ) := 2^(10000*h)
end Erdos142ContinuousBudget


namespace Erdos142RectSifting
open Finset Real Erdos142MomentGrowth Erdos142ContinuousBudget
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
end Erdos142RectSifting

namespace Erdos142Balanced
open Finset Erdos142Moments Erdos142Half Erdos142Law
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
variable {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
end Erdos142Balanced

namespace Erdos142Balanced
open Finset Erdos142Half Erdos142Law Erdos142RectSifting
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
end Erdos142Balanced

namespace Erdos142WeightedCenters
open Finset Erdos142Law
open scoped Classical
variable {G X Y : Type*} [Fintype G] [AddCommGroup G] [Fintype X] [Fintype Y]
end Erdos142WeightedCenters

namespace Erdos142RectTransfer
open Finset Erdos142Sampling Erdos142Spectrum Erdos142Moments Erdos142SpectralWalk
open scoped Classical ComplexConjugate
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
end Erdos142RectTransfer

namespace Erdos142RectTransfer
open Finset Real Erdos142Sampling Erdos142Spectrum
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
end Erdos142RectTransfer

namespace Erdos142RectTransfer
open Finset Real Erdos142Sampling Erdos142Spectrum
open scoped Classical Pointwise
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
end Erdos142RectTransfer

namespace Erdos142Balanced
open Finset Real Erdos142Spectrum Erdos142Half Erdos142Law Erdos142RectSifting Erdos142RectTransfer Erdos142ContinuousBudget
open scoped Classical Pointwise
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
end Erdos142Balanced

namespace Erdos142Geometry
open Finset Real Erdos142Spectrum Erdos142Half Erdos142Law Erdos142Balanced Erdos142ContinuousBudget
open scoped Classical Pointwise
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
end Erdos142Geometry

namespace Erdos142Geometry
open Finset Real Erdos142Spectrum Erdos142Centers Erdos142Law Erdos142ContinuousBudget
open scoped Classical Pointwise
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
end Erdos142Geometry

namespace Erdos142Geometry
open Finset Real Erdos142Spectrum Erdos142Centers Erdos142Law Erdos142ContinuousBudget
open scoped Classical Pointwise
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
end Erdos142Geometry

namespace Erdos142ContinuousBudget
open Real
lemma finish {t : ℕ} {α : ℝ} (hα : 1 ≤ α*(2:ℝ)^t) : 1 < (1001/1000:ℝ)^(steps t)*α := by
  have hb : (2:ℝ) ≤ (1001/1000:ℝ)^1000 := by
    have he := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/1000) 1000
    rw [show (1:ℝ)+1/1000=1001/1000 by norm_num] at he
    simpa only [Nat.cast_ofNat,show (1:ℝ)+1000*(1/1000)=2 by norm_num] using he
  have ha : 0 < α := pos_of_mul_pos_left (zero_lt_one.trans_le hα) (by positivity : 0 ≤ (2:ℝ)^t)
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hb (t+1)
  unfold steps; rw [pow_mul]
  have hx := mul_le_mul_of_nonneg_right hp ha.le
  apply lt_of_lt_of_le _ hx; rw [pow_succ]; nlinarith only [hα]
set_option maxRecDepth 10000 in
lemma volume {t : ℕ} (ht : 100 ≤ t) :
    let Q := 128*mesh t*(order t+1)
    let q := 2*Q^(7*steps t+1)
    8*(2^t)^2*((2*q+1)^2)^(2*steps t*unitRank t) ≤ 2^(10^45*t^8) := by
  let k := unitRank t
  let m := steps t
  let Q := 128*mesh t*(order t+1)
  let q := 2*Q^(7*m+1)
  change 8*((2:ℕ)^t)^2*((2*q+1)^2)^(2*m*k) ≤ 2^(10^45*t^8)
  have hh := ht
  have hb : 10000 ≤ t^2 := by nlinarith only [Nat.pow_le_pow_left hh 2]
  have hg : t ≤ 2^t := Nat.lt_two_pow_self.le
  have hj : order t+1 ≤ 2^(10+2*t) := by
    have hs := Nat.pow_le_pow_left hg 2
    rw [← pow_mul,Nat.mul_comm t 2] at hs
    unfold order; rw [pow_add]
    have hp : 0 < 2^(2*t) := by positivity
    omega
  have hQ : Q ≤ 2^(11000*t) := by
    calc
      Q ≤ 2^7*2^(10000*t)*2^(10+2*t) := Nat.mul_le_mul_left _ hj
      _ ≤ _ := by rw [← pow_add,← pow_add]; apply Nat.pow_le_pow_right (by decide); omega
  have hq : q ≤ 2^(1+11000*t*(7*m+1)) := by
    calc
      q ≤ 2*(2^(11000*t))^(7*m+1) := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hQ _)
      _ = _ := by rw [← pow_mul,pow_add (2:ℕ) 1 (11000*t*(7*m+1)),pow_one]
  have hqp : 0 < q := by dsimp [q,Q,mesh]; positivity
  have hq' : 2*q+1 ≤ 2^(3+11000*t*(7*m+1)) := by
    rw [show 3+11000*t*(7*m+1)=2+(1+11000*t*(7*m+1)) by omega,pow_add]; omega
  have hh' : 0 < t := by omega
  calc
    _ ≤ 8*(2^t)^2*((2^(3+11000*t*(7*m+1)))^2)^(2*m*k) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left hq' _) _)
    _ = 2^(3+2*t+2*(3+11000*t*(7*m+1))*(2*m*k)) := by
      rw [show (8:ℕ)=2^3 by decide,← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add]; congr 1; ring
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      dsimp [m,k,unitRank,steps]
      have ha (i : ℕ) (hi : i ≤ 8) : t^i ≤ t^8 := Nat.pow_le_pow_right (by omega) hi
      nlinarith only [ha 0 (by decide),ha 1 (by decide),ha 5 (by decide),ha 6 (by decide),ha 7 (by decide),ha 8 le_rfl]
end Erdos142ContinuousBudget

namespace Erdos142MirrorCosts
open Real Erdos142ContinuousBudget
def radiusBase (t:ℕ) := 2^(600*t)
end Erdos142MirrorCosts

namespace Erdos142MirrorCosts
open Erdos142ContinuousBudget
set_option maxRecDepth 10000 in
lemma volume {h t : ℕ} (hh : 100 ≤ h) (ht : 100 ≤ t) :
    let Q := radiusBase t
    let m := steps h
    let q := 2*Q^(7*(2*m)+1)
    8*(2^h)^2*((2*q+1)^2)^(2*m*unitRank h) ≤ 2^(10^45*t*h^7) := by
  let k := unitRank h
  let m := steps h
  let Q := radiusBase t
  let q := 2*Q^(7*(2*m)+1)
  change 8*((2:ℕ)^h)^2*((2*q+1)^2)^(2*m*k) ≤ 2^(10^45*t*h^7)
  have hQ : Q ≤ 2^(600*t) := le_rfl
  have hq : q ≤ 2^(1+600*t*(7*(2*m)+1)) := by
    calc
      q ≤ 2*(2^(600*t))^(7*(2*m)+1) := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hQ _)
      _ = _ := by rw [← pow_mul,pow_add (2:ℕ) 1 (600*t*(7*(2*m)+1)),pow_one]
  have hqp : 0 < q := by dsimp [q,Q,radiusBase]; positivity
  have hq' : 2*q+1 ≤ 2^(3+600*t*(7*(2*m)+1)) := by
    rw [show 3+600*t*(7*(2*m)+1)=2+(1+600*t*(7*(2*m)+1)) by omega,pow_add]; omega
  have hh' : 0 < t := by omega
  calc
    _ ≤ 8*(2^h)^2*((2^(3+600*t*(7*(2*m)+1)))^2)^(2*m*k) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left hq' _) _)
    _ = 2^(3+2*h+2*(3+600*t*(7*(2*m)+1))*(2*m*k)) := by
      rw [show (8:ℕ)=2^3 by decide,← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add]; congr 1; ring
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      dsimp [m,k,unitRank,steps]
      have ha (i : ℕ) (hi : i ≤ 7) : h^i ≤ h^7 := Nat.pow_le_pow_right (by omega) hi
      have hta (i:ℕ) (hi:i ≤ 7) := Nat.mul_le_mul_left t (ha i hi)
      have ht₁ : h^7 ≤ t*h^7 := by simpa using Nat.mul_le_mul_right (h^7) (show 1 ≤ t by omega)
      nlinarith only [ha 0 (by decide),ha 1 (by decide),ha 5 (by decide),ha 6 (by decide),ht₁,
        hta 5 (by decide),hta 6 (by decide),hta 7 le_rfl]
end Erdos142MirrorCosts

namespace Erdos142MirrorCosts
open Real
end Erdos142MirrorCosts

namespace Erdos142Geometry
open Real Erdos142MirrorCosts Erdos142ContinuousBudget
end Erdos142Geometry
namespace Erdos142Geometry
open Real Finset Erdos142Fourier
end Erdos142Geometry


namespace Erdos142Geometry
open Real Erdos142MirrorCosts
end Erdos142Geometry
namespace GreenMidpointGridMean
open Finset
open scoped BigOperators Classical
noncomputable def mean {X : Type*} [Fintype X] (f:X→ℝ) := (∑ x:X,f x)/(Fintype.card X:ℝ)
lemma mean_pi {I X:Type*} [Fintype I] [Fintype X] (f:I→X→ℝ) :
    mean (fun u:I→X=>∏ i:I, f i (u i)) = ∏ i:I, mean (f i) := by
  classical
  unfold mean
  rw [←Fintype.prod_sum,Finset.prod_div_distrib]
  simp
lemma mean_pow {I X:Type*} [Fintype I] [Fintype X] (f:X→ℝ) :
    (mean f)^(Fintype.card I)=mean (fun u:I→X=>∏ i:I, f (u i)) := by
  rw [mean_pi]; simp
lemma mean_comm {X Y:Type*} [Fintype X] [Fintype Y] (f:X→Y→ℝ) :
    mean (fun x=>mean (f x))=mean (fun y=>mean (fun x=>f x y)) := by
  unfold mean; simp_rw [←Finset.sum_div]; rw [sum_comm]; ring
lemma abs_mean {X:Type*} [Fintype X] (f:X→ℝ) : |mean f| ≤ mean (fun x=>|f x|) := by
  unfold mean
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (Fintype.card X) : (0:ℝ) ≤ Fintype.card X)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs ..) (Nat.cast_nonneg _)
lemma mean_mono {X:Type*} [Fintype X] {f g:X→ℝ} (h:∀x,f x ≤ g x) : mean f ≤ mean g := by
  unfold mean
  exact div_le_div_of_nonneg_right (sum_le_sum (fun x _=>h x)) (Nat.cast_nonneg _)
end GreenMidpointGridMean
namespace GreenMidpointHolder
open Finset Real
open scoped BigOperators
variable {X I:Type*} [Fintype X] [Fintype I] [Nonempty I]
theorem multi_holder (f:I→X→ℝ) (B:I→ℝ) (hf:∀i x,0 ≤ f i x) (hb:∀i,0 < B i)
    (hB:∀i,∑ x:X,(f i x)^(Fintype.card I) ≤ Fintype.card X*(B i)^(Fintype.card I)) :
    (∑ x:X, ∏ i:I,f i x) ≤ Fintype.card X*(∏ i:I,B i) := by
  classical
  let m := Fintype.card I
  have hm : 0 < (m:ℝ) := by dsimp [m]; exact_mod_cast Fintype.card_pos
  let g (i:I) (x:X) := f i x/B i
  have hgn (i:I) (x:X) : 0 ≤ g i x := div_nonneg (hf _ _) (hb _).le
  have hg (i:I) : ∑ x:X,(g i x)^m ≤ Fintype.card X := by
    simp only [g,div_pow,←sum_div]
    exact (div_le_iff₀ (pow_pos (hb i) _)).mpr (hB i)
  have hw : ∑ _i:I, (m:ℝ)⁻¹ = 1 := by simp [m,hm.ne']
  have hp (x:X) : (∏ i:I,g i x) ≤ ∑ i:I,(m:ℝ)⁻¹*(g i x)^m := by
    have h := Real.geom_mean_le_arith_mean_weighted univ (fun _ : I=>(m:ℝ)⁻¹)
      (fun i=>(g i x)^m) (fun _ _=>by positivity) hw (fun i _=>pow_nonneg (hgn _ _) _)
    have he (i:I) : ((g i x)^m)^((m:ℝ)⁻¹) = g i x := by
      rw [←rpow_natCast,←rpow_mul (hgn _ _),mul_inv_cancel₀ hm.ne',rpow_one]
    simpa only [he] using h
  have hsum := sum_le_sum (s:=(univ:Finset X)) (fun x _=>hp x)
  rw [sum_comm] at hsum
  simp_rw [←Finset.mul_sum] at hsum
  have htot := sum_le_sum (s:=(univ:Finset I)) (fun i _=>mul_le_mul_of_nonneg_left (hg i) (inv_nonneg.mpr hm.le))
  have heq : (∑ _i:I,(m:ℝ)⁻¹*(Fintype.card X:ℝ)) = Fintype.card X := by
    rw [←sum_mul,hw,one_mul]
  rw [heq,←Finset.mul_sum] at htot
  have hprod : 0<∏ i:I,B i := prod_pos (fun i _=>hb i)
  simp_rw [g,Finset.prod_div_distrib,←sum_div] at hsum
  exact (div_le_iff₀ hprod).mp (hsum.trans htot)
end GreenMidpointHolder
namespace GreenMidpointGridMean
open Finset GreenMidpointHolder
open scoped BigOperators Classical
variable {I J X Y:Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
variable [Nonempty I] [Nonempty J] [Nonempty X] [Nonempty Y]
noncomputable def row (f:X→Y→ℝ) (v:J→Y) := mean (fun x:X=>∏ j:J, f x (v j))
lemma mean_holder {V K:Type*} [Fintype V] [Fintype K] [Nonempty V] [Nonempty K]
    (f:K→V→ℝ) (B:K→ℝ) (hb:∀ k,0 < B k)
    (hf:∀ k,mean (fun z=>|f k z|^(Fintype.card K)) ≤ (B k)^(Fintype.card K)) :
    |mean (fun z=>∏ k:K, f k z)| ≤ ∏ k:K,B k := by
  classical
  have hV : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  apply (abs_mean _).trans
  simp_rw [Finset.abs_prod]
  unfold mean
  apply (div_le_iff₀ hV).mpr
  rw [mul_comm]
  apply multi_holder _ B (fun _ _=>abs_nonneg _) hb
  intro k
  simpa [mul_comm] using (div_le_iff₀ hV).mp (hf k)
end GreenMidpointGridMean

namespace GreenMidpointGridMean
open Finset Real
open scoped Classical BigOperators
variable {I P X Y:Type*} (V:I→Type*) [Fintype I] [Fintype P] [Fintype X] [Fintype Y] [∀i,Fintype (V i)]
lemma mean_prod {A B:Type*} [Fintype A] [Fintype B] (f:A→ℝ) (g:B→ℝ) :
    mean (fun w:A×B=>f w.1*g w.2) = mean f*mean g := by
  unfold mean
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul]
  simp_rw [←Finset.mul_sum]
  rw [←Finset.sum_mul]
  ring
end GreenMidpointGridMean

namespace GreenMidpointGridMean
open Finset
open scoped BigOperators Classical
lemma mean_cauchy {W:Type*} [Fintype W] [Nonempty W] (u v:W→ℝ) (a b:ℝ)
    (ha:0 < a) (hb:0 < b) (hu:mean (fun w=>(u w)^2) ≤ a^2)
    (hv:mean (fun w=>(v w)^2) ≤ b^2) : |mean (fun w=>u w*v w)| ≤ a*b := by
  let F:Fin 2→W→ℝ := ![u,v]
  let B:Fin 2→ℝ := ![a,b]
  have hB (i:Fin 2) : 0 < B i := by fin_cases i <;> assumption
  have hF (i:Fin 2) : mean (fun w=>|F i w|^(Fintype.card (Fin 2))) ≤ (B i)^(Fintype.card (Fin 2)) := by
    fin_cases i
    · simpa [F,B,sq_abs] using hu
    · simpa [F,B,sq_abs] using hv
  simpa [F,B,Fin.prod_univ_two] using mean_holder F B hB hF
end GreenMidpointGridMean

namespace GreenMidpointGridMean
open Finset
open scoped BigOperators Classical
lemma mean_equiv {A B:Type*} [Fintype A] [Fintype B] (e:A≃B) (f:B→ℝ) :
    mean (fun a=>f (e a))=mean f := by
  unfold mean; rw [Fintype.card_congr e,e.sum_comp]
lemma mean_product_nested {A B:Type*} [Fintype A] [Fintype B] (f:A→B→ℝ) :
    mean (fun w:A×B=>f w.1 w.2)=mean (fun a=>mean (f a)) := by
  unfold mean
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul]
  simp_rw [←Finset.sum_div]
  ring
variable {I:Type*} [DecidableEq I] [Fintype I] (V:I→Type*) [∀i,Fintype (V i)] [∀i,Nonempty (V i)]
end GreenMidpointGridMean

namespace GreenMidpointGraphMoments
open Finset Real
open scoped Classical BigOperators
variable {X : Type*} [Fintype X] [Nonempty X]
end GreenMidpointGraphMoments

namespace GreenMidpointGraphMoments
open Finset Real
open scoped BigOperators Classical
variable {X:Type*} [Fintype X] [Nonempty X]
lemma bias_log_ratio {ε:ℝ} (he:0 < ε) (h1:ε ≤ 1) : ε/4 ≤ log ((1+ε)/(1+ε/2)) := by
  have hh:=Real.log_le_sub_one_of_pos (by positivity : 0 < (1+ε/2)/(1+ε))
  rw [show (1+ε/2)/(1+ε)=((1+ε)/(1+ε/2))⁻¹ by field_simp,log_inv] at hh
  have hq:(1+ε/2)/(1+ε) ≤ 1-ε/4 := (div_le_iff₀ (by positivity)).mpr (by nlinarith [mul_nonneg he.le (sub_nonneg.mpr h1)])
  rw [inv_div] at hh
  linarith
end GreenMidpointGraphMoments

namespace GreenMidpointGridMean
open Finset
open scoped BigOperators Classical
variable {Ω Y:Type*} [Fintype Ω] [Fintype Y] [Nonempty Ω] [Nonempty Y]
noncomputable def cross (F G:Ω→Y→ℝ) (u v:Ω) := mean (fun z=>F u z*G v z)
omit [Nonempty Ω] [Nonempty Y] in
lemma cross_grid {P:Type*} [Fintype P] (F G:Ω→Y→ℝ) :
    mean (fun w:Ω×Ω=>(cross F G w.1 w.2)^(Fintype.card P)) =
    mean (fun v:P→Y=>row F v*row G v) := by
  unfold cross
  simp_rw [mean_pow (I:=P)]
  rw [mean_comm]
  congr 1; funext v
  simp_rw [Finset.prod_mul_distrib]
  exact mean_prod (fun u:Ω=>∏j:P,F u (v j)) (fun u:Ω=>∏j:P,G u (v j))
omit [Nonempty Ω] in
theorem cross_alternative {P:Type*} [Fintype P] (F G:Ω→Y→ℝ) {b:ℝ} (hb:0 < b)
    (h:b^2 < |mean (fun w:Ω×Ω=>(cross F G w.1 w.2)^(Fintype.card P))|) :
    b^2 < mean (fun w:Ω×Ω=>(cross F F w.1 w.2)^(Fintype.card P)) ∨
    b^2 < mean (fun w:Ω×Ω=>(cross G G w.1 w.2)^(Fintype.card P)) := by
  rw [cross_grid] at h ⊢
  rw [cross_grid]
  by_contra! hn
  have hh:=mean_cauchy (fun v:P→Y=>row F v) (fun v:P→Y=>row G v) b b hb hb
    (by simpa only [sq] using hn.1) (by simpa only [sq] using hn.2)
  exact (not_lt_of_ge (by simpa [sq] using hh)) h
variable {G:Type*} [AddCommGroup G] [Fintype G]
noncomputable def localCorr (f g:G→ℝ) (z:G) := mean (fun y:G=>f (y+z)*g y)
omit [Fintype Ω] [Nonempty Ω] in
lemma cross_local (F H:G→ℝ) (t:Ω→G) (u v:Ω) :
    cross (fun u z=>F (z+t u)) (fun v z=>H (z+t v)) u v = localCorr F H (t u-t v) := by
  unfold cross localCorr
  have hh:=mean_equiv (Equiv.addRight (t v)) (fun y:G=>F (y+(t u-t v))*H y)
  simpa [add_sub_cancel_right,add_sub_assoc,add_comm,add_left_comm,add_assoc] using hh
omit [Nonempty Ω] in
theorem local_corr_alternative (F H:G→ℝ) (t:Ω→G) {P:Type*} [Fintype P] {b:ℝ} (hb:0 < b)
    (h:b^2 < |mean (fun w:Ω×Ω=>(localCorr F H (t w.1-t w.2))^(Fintype.card P))|) :
    b^2 < mean (fun w:Ω×Ω=>(localCorr F F (t w.1-t w.2))^(Fintype.card P)) ∨
    b^2 < mean (fun w:Ω×Ω=>(localCorr H H (t w.1-t w.2))^(Fintype.card P)) := by
  have hh := cross_alternative (P:=P) (fun u z=>F (z+t u)) (fun v z=>H (z+t v)) hb (by simpa only [cross_local] using h)
  simpa only [cross_local] using hh
end GreenMidpointGridMean

namespace GreenMidpointCentered
open Finset
open scoped BigOperators Classical
variable {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
noncomputable def flag (A:Finset G) (z:G) : ℝ := if z ∈ A then 1 else 0
noncomputable def ov (D T:Finset G) (z:G) := ∑y:G,flag D (z+y)*flag T y
noncomputable def centered (A B:Finset G) (a:ℝ) (z:G) := flag A z/a-flag B z
noncomputable def cov (D T B:Finset G) (a t:ℝ) (z:G) := (∑y:G,centered D B a (z+y)*centered T B t y)/(B.card:ℝ)
lemma ov_filter (D T:Finset G) (z:G) :
    ov D T z = ((T.filter (fun y=>z+y ∈ D)).card:ℝ) := by
  classical
  simp [ov,flag,Finset.inter_comm]
lemma ov_flag_sum (D T:Finset G) (z:G) :
    ov D T z = ∑y ∈ T,if z+y ∈ D then (1:ℝ) else 0 := by simp [ov_filter]
lemma cov_expand (D T B:Finset G) (a t:ℝ) (z:G) :
    cov D T B a t z = (ov D T z/(a*t)-ov D B z/a-ov B T z/t+ov B B z)/B.card := by
  unfold cov centered ov
  congr 1
  have hh (y:G) : (flag D (z+y)/a-flag B (z+y))*(flag T y/t-flag B y)=
      flag D (z+y)*flag T y/(a*t)-flag D (z+y)*flag B y/a-flag B (z+y)*flag T y/t+flag B (z+y)*flag B y := by ring
  simp_rw [hh,sum_add_distrib,sum_sub_distrib,Finset.sum_div]
lemma overlap_right (B T:Finset G) (z:G) (ht:T ⊆ B) :
    ov B B z-B.card ≤ ov B T z-T.card ∧ ov B T z ≤ T.card := by
  rw [ov_filter,ov_filter]
  have hb := card_filter_add_card_filter_not (s:=B) (fun y=>z+y ∈ B)
  have hv := card_filter_add_card_filter_not (s:=T) (fun y=>z+y ∈ B)
  have hsub : T.filter (fun y=>z+y ∉ B) ⊆ B.filter (fun y=>z+y ∉ B) := filter_subset_filter _ ht
  have hc:=card_le_card hsub
  exact_mod_cast (show ((B.filter (fun y=>z+y ∈ B)).card:ℤ)-B.card ≤ ((T.filter (fun y=>z+y ∈ B)).card:ℤ)-T.card ∧
    ((T.filter (fun y=>z+y ∈ B)).card:ℤ) ≤ T.card by omega)
lemma ov_swap (D T:Finset G) (z:G) : ov D T z=ov T D (-z) := by
  unfold ov
  have h:=Equiv.sum_comp (Equiv.addLeft z) (fun y:G=>flag T (-z+y)*flag D y)
  simpa [mul_comm,add_assoc] using h
lemma overlap_left (B D:Finset G) (z:G) (hd:D ⊆ B) :
    ov B B z-B.card ≤ ov D B z-D.card ∧ ov D B z ≤ D.card := by
  rw [ov_swap D B z,ov_swap B B z]
  exact overlap_right B D (-z) hd
end GreenMidpointCentered

namespace GreenMidpointCentered
open Finset Real
open scoped BigOperators Classical
variable {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
lemma normalized_overlap {x b a loss:ℝ} (hb:0 < b) (ha:0 < a)
    (hl: -loss*b ≤ x-a*b) (hu:x ≤ a*b) : 1-loss/a ≤ x/(a*b) ∧ x/(a*b) ≤ 1 := by
  constructor
  · apply (le_div_iff₀ (mul_pos ha hb)).mpr
    have hh:(1-loss/a)*(a*b)=a*b-loss*b := by field_simp
    rw [hh]; linarith
  · apply (div_le_iff₀ (mul_pos ha hb)).mpr; simpa using hu
theorem center_error (D T B:Finset G) (hd:D ⊆ B) (ht:T ⊆ B) (hn:B.Nonempty) {a t loss:ℝ}
    (ha:0 < a) (hT:0 < t) (had:a*B.card=D.card) (hat:t*B.card=T.card)
    (z:G) (hreg:(1-loss)*B.card ≤ ov B B z) :
    -loss ≤ cov D T B a t z - (ov D T z/(a*t*(B.card:ℝ))-1) ∧
    cov D T B a t z - (ov D T z/(a*t*(B.card:ℝ))-1) ≤ loss/a+loss/t := by
  have hb:(0:ℝ) < B.card := by exact_mod_cast hn.card_pos
  obtain ⟨hdL,hdU⟩:=overlap_left B D z hd
  obtain ⟨htL,htU⟩:=overlap_right B T z ht
  rw [←had] at hdL hdU
  rw [←hat] at htL htU
  have hD:=normalized_overlap hb ha (by linarith : -loss*B.card ≤ ov D B z-a*B.card) hdU
  have hT':=normalized_overlap hb hT (by linarith : -loss*B.card ≤ ov B T z-t*B.card) htU
  have hbase:1-loss ≤ ov B B z/B.card := (le_div_iff₀ hb).mpr hreg
  have hbase':ov B B z/B.card ≤ 1 := (div_le_iff₀ hb).mpr (by simpa using (overlap_right B B z Subset.rfl).2)
  have he : cov D T B a t z - (ov D T z/(a*t*(B.card:ℝ))-1) =
      1-ov D B z/(a*B.card)-ov B T z/(t*B.card)+ov B B z/B.card := by
    rw [cov_expand]; ring
  rw [he]; exact ⟨by linarith [hD.2,hT'.2],by linarith [hD.1,hT'.1]⟩
end GreenMidpointCentered

namespace GreenMidpointCentered
open Finset
open scoped BigOperators Classical
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
theorem raw_mean (D T B S : Finset G) {a t : ℝ} (ha : 0 < a)
    (ht : 0 < t) (hb : B.Nonempty) (hT : t * B.card = T.card) :
    a * ((∑ z ∈ S, ov D T z / (a * t * B.card)) / S.card) =
      (∑ z ∈ S, ∑ y ∈ T, if z+y ∈ D then (1:ℝ) else 0) /
        ((S.card:ℝ) * T.card) := by
  have hB : (0:ℝ) < B.card := by exact_mod_cast hb.card_pos
  rw [← Finset.sum_div, ← hT]
  simp_rw [ov_flag_sum]
  by_cases hS : S.card = 0
  · simp [hS]
  · have hS' : (S.card:ℝ) ≠ 0 := by exact_mod_cast hS
    field_simp
end GreenMidpointCentered

namespace GreenMidpointCentered
open Finset
open scoped BigOperators Classical
theorem mean_abs_transfer {G : Type*} (S : Finset G) (hs : S.Nonempty)
    (f g : G → ℝ) {ε δ : ℝ} (h : ∀ z ∈ S, |g z - (f z-1)| ≤ δ)
    (hgap : ε ≤ |(∑ z ∈ S, f z)/(S.card:ℝ)-1|) :
    ε-δ ≤ |(∑ z ∈ S, g z)/(S.card:ℝ)| := by
  have hc : (0:ℝ) < S.card := by exact_mod_cast hs.card_pos
  have hb := Finset.abs_sum_le_sum_abs (fun z => g z-(f z-1)) S
  have hu := Finset.sum_le_sum h
  simp only [sum_const,nsmul_eq_mul] at hu
  have hp := (div_le_div_iff_of_pos_right hc).mpr (hb.trans hu)
  rw [mul_div_cancel_left₀ _ hc.ne'] at hp
  have hdiv (u : ℝ) : |u|/(S.card:ℝ) = |u/(S.card:ℝ)| := by rw [abs_div,abs_of_pos hc]
  rw [hdiv] at hp
  have he : (∑ z ∈ S, (g z-(f z-1)))/(S.card:ℝ) =
      (∑ z ∈ S, g z)/(S.card:ℝ)-((∑ z ∈ S, f z)/(S.card:ℝ)-1) := by
    simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,sub_div,div_self hc.ne']
  rw [he] at hp
  have hh := abs_sub_abs_le_abs_sub ((∑ z ∈ S,f z)/(S.card:ℝ)-1) ((∑ z ∈ S,g z)/(S.card:ℝ))
  rw [abs_sub_comm] at hp
  linarith
end GreenMidpointCentered
namespace GreenMidpointGridMean
open Finset
open scoped BigOperators Classical
variable {G Ω : Type*} [AddCommGroup G] [Fintype G] [Nonempty G] [Fintype Ω] [Nonempty Ω]
omit [Nonempty G] in
lemma local_shift_first (F H : G → ℝ) (x z : G) :
    localCorr (fun y => F (y+x)) H z = localCorr F H (x+z) := by
  simp [localCorr,add_comm,add_left_comm]
omit [Nonempty G] in
lemma local_shift_both (F H : G → ℝ) (x z : G) :
    localCorr (fun y => F (y+x)) (fun y => H (y+x)) z = localCorr F H z := by
  have hh := mean_equiv (Equiv.addRight x) (fun y => F (y+z)*H y)
  simpa [localCorr,add_assoc,add_comm,add_left_comm] using hh
omit [Nonempty G] in
omit [Nonempty Ω] in
theorem shifted_alternative (F H : G → ℝ) (x : G) (t : Ω → G) {P : Type*} [Fintype P]
    {b : ℝ} (hb : 0 < b) (hh : b^2 < |mean (fun w : Ω×Ω =>
      localCorr F H (x+(t w.1-t w.2)) ^ Fintype.card P)|) :
    b^2 < mean (fun w : Ω×Ω => localCorr F F (t w.1-t w.2)^Fintype.card P) ∨
    b^2 < mean (fun w : Ω×Ω => localCorr H H (t w.1-t w.2)^Fintype.card P) := by
  have hv := local_corr_alternative (P:=P) (fun y => F (y+x)) H t hb (by simpa only [local_shift_first] using hh)
  simpa only [local_shift_both] using hv
end GreenMidpointGridMean
namespace GreenMidpointCentered
open Finset GreenMidpointGridMean
open scoped Classical BigOperators
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
theorem cov_as_local (D T B : Finset G) (a t : ℝ) (z : G) :
    cov D T B a t z = ((Fintype.card G:ℝ)/B.card) *
      localCorr (centered D B a) (centered T B t) z := by
  unfold cov localCorr mean
  simp_rw [add_comm z]
  have hc : (Fintype.card G:ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G).ne'
  by_cases hh : (B.card:ℝ) = 0 <;> field_simp [hh]
lemma scaled_cross (D T B : Finset G) (a t : ℝ) (s : ℝ) (z : G) :
    localCorr (fun y => s*centered D B a y) (fun y => s*centered T B t y) z =
      s^2*localCorr (centered D B a) (centered T B t) z := by
  unfold localCorr mean
  have he (y : G) : s*centered D B a (y+z)*(s*centered T B t y) =
      s^2*(centered D B a (y+z)*centered T B t y) := by ring
  simp_rw [he,←mul_sum]
  ring
lemma cov_as_scaled (D T B : Finset G) (a t : ℝ) (z : G) :
    cov D T B a t z =
      localCorr (fun y => Real.sqrt ((Fintype.card G:ℝ)/B.card)*centered D B a y)
        (fun y => Real.sqrt ((Fintype.card G:ℝ)/B.card)*centered T B t y) z := by
  rw [scaled_cross,Real.sq_sqrt (by positivity),cov_as_local]
end GreenMidpointCentered
namespace GreenMidpointCentered
open Finset GreenMidpointGridMean
open scoped BigOperators Classical
variable {G Ω : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype Ω] [Nonempty Ω]
omit [Nonempty Ω] in
theorem centered_alternative (D T B : Finset G) (a t : ℝ) (x : G) (v : Ω → G) {P : Type*} [Fintype P]
    {b : ℝ} (hb : 0 < b) (hh : b^2 < |mean (fun w : Ω×Ω => cov D T B a t (x+(v w.1-v w.2)) ^ Fintype.card P)|) :
    b^2 < mean (fun w : Ω×Ω => cov D D B a a (v w.1-v w.2)^Fintype.card P) ∨
    b^2 < mean (fun w : Ω×Ω => cov T T B t t (v w.1-v w.2)^Fintype.card P) := by
  simp_rw [cov_as_scaled] at hh ⊢
  exact shifted_alternative _ _ x v hb hh
end GreenMidpointCentered

namespace GreenMidpointGram
open Finset
open scoped BigOperators
variable {X Y : Type*} [Fintype X] [Fintype Y]
def kernel (f:X→Y→ℝ) (a b:X) := ∑ y:Y, f a y * f b y
lemma kernel_moment (f:X→Y→ℝ) (p:ℕ) :
    ∑ a:X,∑ b:X,(kernel f a b)^p = ∑ t:Fin p→Y,(∑ a:X,∏ i:Fin p, f a (t i))^2 := by
  classical
  unfold kernel
  have hex (a b:X) : (∑ y:Y, f a y * f b y)^p = ∑ t:Fin p→Y,(∏ i, f a (t i))*(∏ i, f b (t i)) := by
    rw [Fintype.sum_pow]; simp_rw [Finset.prod_mul_distrib]
  simp_rw [hex]
  let g (t:Fin p→Y) (a:X) := ∏ i:Fin p, f a (t i)
  change (∑ a:X, ∑ b:X, ∑ t:Fin p→Y, g t a*g t b) = ∑ t:Fin p→Y,(∑ a:X,g t a)^2
  have inner (a:X) : (∑ b:X, ∑ t:Fin p→Y, g t a*g t b) = ∑ t:Fin p→Y, g t a*∑ b:X,g t b := by
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
  simp_rw [inner]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [←Finset.sum_mul,pow_two]
lemma kernel_positive (f:X→Y→ℝ) (p:ℕ) : 0 ≤ ∑ a:X,∑ b:X,(kernel f a b)^p := by
  rw [kernel_moment]
  exact sum_nonneg (fun _ _=>sq_nonneg _)
end GreenMidpointGram
namespace GreenMidpointGram
open Finset Real
open scoped BigOperators
lemma scaled_choose {k:ℕ} (_hk:1 ≤ k) (p:ℕ) : ((k-1:ℕ):ℝ)^p ≤ (Nat.choose (k*p) p:ℝ) := by
  have hf : (p.factorial:ℝ) ≤ (p:ℝ)^p := by exact_mod_cast Nat.factorial_le_pow p
  have hb : (k-1)*p ≤ k*p+1-p := by
    rw [Nat.sub_mul]; simp; omega
  have hp : (((k-1:ℕ):ℝ)*p)^p ≤ ((k*p+1-p:ℕ):ℝ)^p := by exact_mod_cast Nat.pow_le_pow_left hb p
  apply le_trans _ (Nat.pow_le_choose (α:=ℝ) p (k*p))
  apply (le_div_iff₀ (by exact_mod_cast Nat.factorial_pos p : (0:ℝ) < p.factorial)).mpr
  rw [mul_pow] at hp
  exact (mul_le_mul_of_nonneg_left hf (by positivity)).trans hp
theorem amplify {X:Type*} [Fintype X] (f:X→ℝ) {η:ℝ} (hη:0 < η) (h1:η ≤ 1) (p:ℕ)
    (hpos:∀ n:ℕ, 0 ≤ ∑ x:X,f x^n) (hm:Fintype.card X*η^p ≤ ∑ x:X,f x^p) :
    ∃ k:ℕ, 1 ≤ k ∧ (k:ℝ) ≤ 5/η ∧
      (Fintype.card X:ℝ)*(1+η/8)^(k*p) ≤ ∑ x:X, (1+f x)^(k*p) := by
  classical
  let k := ⌈4/η⌉₊
  have hceil : 4/η ≤ k := Nat.le_ceil _
  have hup : (k:ℝ) < 4/η+1 := Nat.ceil_lt_add_one (by positivity)
  have hkη := (div_le_iff₀ hη).mp hceil
  have hk' : 1 ≤ k := by
    by_contra! hz
    have hk0 : k=0 := by omega
    rw [hk0] at hkη; norm_num at hkη
  have hk'' : (k:ℝ) ≤ 5/η := by
    apply (le_div_iff₀ hη).mpr
    have h := (lt_div_iff₀ hη).mp (show (k:ℝ)-1 < 4/η by linarith)
    nlinarith
  refine ⟨k,hk',hk'',?_⟩
  have hsm : (1+η/8)^k ≤ 2 := by
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 1+η/8) (by linarith [Real.add_one_le_exp (η/8)] : 1+η/8 ≤ exp (η/8)) k
    rw [← Real.exp_nat_mul] at hh
    apply hh.trans
    calc
      _ ≤ exp (log 2) := exp_le_exp.mpr (by nlinarith [(le_div_iff₀ hη).mp hk'',log_two_gt_d9])
      _ = 2 := exp_log (by norm_num)
  have hcoef : (2:ℝ) ≤ η*((k-1:ℕ):ℝ) := by rw [Nat.cast_sub hk']; push_cast; nlinarith
  have hbin : (∑ x:X,(1+f x)^(k*p)) = ∑ j ∈ range (k*p+1), (∑ x:X,f x^j)*((k*p).choose j:ℝ) := by
    simp_rw [add_comm 1 (f _),add_pow,one_pow,mul_one]
    rw [sum_comm]
    exact sum_congr rfl (fun j _ => (sum_mul ..).symm)
  have hterm := single_le_sum (s:=range (k*p+1)) (f:=fun j=>(∑ x:X,f x^j)*((k*p).choose j:ℝ))
    (fun j _=>mul_nonneg (hpos j) (Nat.cast_nonneg _))
    (show p ∈ range (k*p+1) by have := Nat.mul_le_mul_right p hk'; simp at this; simp; omega)
  have hh := mul_le_mul hm (scaled_choose hk' p) (by positivity) (hpos p)
  rw [hbin,pow_mul]
  apply (le_trans _ hh).trans hterm
  rw [mul_assoc,←mul_pow]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact pow_le_pow_left₀ (by positivity) (hsm.trans hcoef) p
end GreenMidpointGram
namespace GreenMidpointGram
open Finset
open scoped BigOperators
variable {X Y:Type*} [Fintype X] [Fintype Y] [Nonempty Y]
noncomputable def corr (f:X→Y→ℝ) (a b:X) := kernel f a b/Fintype.card Y
lemma corr_positive (f:X→Y→ℝ) (p:ℕ) : 0 ≤ ∑ w:X×X,(corr f w.1 w.2)^p := by
  classical
  rw [Fintype.sum_prod_type]
  simp_rw [corr,div_pow,←Finset.sum_div]
  exact div_nonneg (kernel_positive f p) (by positivity)
end GreenMidpointGram

namespace GreenMidpointCentered
open Finset GreenMidpointGridMean
open scoped Classical BigOperators
variable {G Ω : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype Ω] [Nonempty Ω]
omit [Nonempty Ω] in
lemma cov_positive (D B : Finset G) (a : ℝ) (v : Ω → G) (p : ℕ) :
    0 ≤ ∑ w : Ω×Ω, cov D D B a a (v w.1-v w.2)^p := by
  let f := fun y => Real.sqrt ((Fintype.card G:ℝ)/B.card)*centered D B a y
  have he (w : Ω×Ω) : cov D D B a a (v w.1-v w.2) =
      GreenMidpointGram.corr (fun u y=>f (y+v u)) w.1 w.2 := by
    rw [cov_as_scaled]
    exact (cross_local f f v w.1 w.2).symm
  simp_rw [he]
  exact GreenMidpointGram.corr_positive _ p
theorem cov_boost (D B : Finset G) (a : ℝ) (v : Ω → G) {η : ℝ} (hη : 0 < η) (h1 : η ≤ 1) (p : ℕ)
    (hm : η^p ≤ mean (fun w : Ω×Ω => cov D D B a a (v w.1-v w.2)^p)) :
    ∃ k : ℕ, 1 ≤ k ∧ (k:ℝ) ≤ 5/η ∧
      (1+η/8)^(k*p) ≤ mean (fun w : Ω×Ω => (1+cov D D B a a (v w.1-v w.2))^(k*p)) := by
  have hc : (0:ℝ) < Fintype.card (Ω×Ω) := by exact_mod_cast Fintype.card_pos
  have hh := (le_div_iff₀ hc).mp hm
  obtain ⟨k,hk,hu,hv⟩ := GreenMidpointGram.amplify (fun w : Ω×Ω => cov D D B a a (v w.1-v w.2)) hη h1 p
    (cov_positive D B a v) (by simpa only [mul_comm] using hh)
  exact ⟨k,hk,hu,(le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hv)⟩
end GreenMidpointCentered

namespace GreenMidpointCentered
open Finset GreenMidpointGridMean
open scoped BigOperators Classical
variable {G Ω : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype Ω] [Nonempty Ω]
noncomputable def raw (D T B : Finset G) (a t : ℝ) (z:G) := ov D T z/(a*t*(B.card:ℝ))
end GreenMidpointCentered
namespace GreenMidpointCentered
open Finset Real
open scoped BigOperators Classical
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
noncomputable def pairDensity (S T D : Finset G) :=
  (∑ z ∈ S,∑ y ∈ T,if z+y ∈ D then (1:ℝ) else 0)/((S.card:ℝ)*T.card)
theorem edge_mean_up (D T B S : Finset G) {a t η : ℝ} (ha : 0 < a) (ht : 0 < t) (hb : B.Nonempty)
    (hT : t*B.card=T.card) (hgap : (1+η)*a ≤ pairDensity S T D) :
    (1+η)*S.card ≤ ∑ z ∈ S, raw D T B a t z := by
  have hh := raw_mean D T B S ha ht hb hT
  change a*((∑ z ∈ S,raw D T B a t z)/(S.card:ℝ))=pairDensity S T D at hh
  by_cases hS : S.Nonempty
  · have hc : (0:ℝ) < S.card := by exact_mod_cast hS.card_pos
    rw [←hh,mul_comm (1+η)] at hgap
    exact (le_div_iff₀ hc).mp ((mul_le_mul_iff_of_pos_left ha).mp hgap)
  · simp [not_nonempty_iff_eq_empty.mp hS]
theorem edge_mean_signed (D T B S : Finset G) {a t η δ : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hb : B.Nonempty) (hs : S.Nonempty) (hT : t*B.card=T.card)
    (hgap : η*a ≤ |pairDensity S T D-a|)
    (herr : ∀ z ∈ S, |cov D T B a t z-(raw D T B a t z-1)| ≤ δ) :
    (η-δ)*S.card ≤ |∑ z ∈ S,cov D T B a t z| := by
  have hh := raw_mean D T B S ha ht hb hT
  change a*((∑ z ∈ S,raw D T B a t z)/(S.card:ℝ))=pairDensity S T D at hh
  have hc : (0:ℝ) < S.card := by exact_mod_cast hs.card_pos
  have he (x:ℝ) : a*x-a=a*(x-1) := by ring
  rw [←hh,he,abs_mul,abs_of_pos ha,mul_comm η] at hgap
  have hv := mean_abs_transfer S hs (raw D T B a t) (cov D T B a t) herr ((mul_le_mul_iff_of_pos_left ha).mp hgap)
  rw [abs_div,abs_of_pos hc] at hv
  exact (le_div_iff₀ hc).mp hv
end GreenMidpointCentered

namespace GreenMidpointRectangle
open Finset
open scoped Classical
variable {X Y I:Type*} [DecidableEq X] [DecidableEq Y] [DecidableEq I]
noncomputable def neigh (R:X→Y→Prop) (T:Finset Y) (x:X) := T.filter (R x)
noncomputable def bad (R:X→Y→Prop) (A:Finset X) (T:Finset Y) (D:ℕ) :=
  A.filter (fun x=>D*(neigh R T x).card < T.card)
end GreenMidpointRectangle

namespace GreenMidpointRectangle
open Finset
variable {V : Type*} [DecidableEq V]
/- Threshold for selecting distinct vertices when all large rectangles have enough edges. -/
end GreenMidpointRectangle
namespace GreenMidpointRectangle
end GreenMidpointRectangle
namespace GreenMidpointTransfer
open Finset
open scoped BigOperators
variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]
/- A positive edge discrepancy gives a local density increment if smoothing preserves the edge count. -/
end GreenMidpointTransfer
namespace GreenMidpointTransfer
open Finset
open scoped BigOperators Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
end GreenMidpointTransfer
namespace GreenMidpointTransfer
open Finset
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
end GreenMidpointTransfer

namespace GreenMidpointBohr
open Finset
open scoped Classical
variable {N : ℕ} [NeZero N]
noncomputable def phase (a : ZMod N) : ℝ := (a.valMinAbs.natAbs : ℝ)/N
lemma phase_eq (a : ZMod N) : phase a = min ((a.val:ℝ)/N) (1-(a.val:ℝ)/N) := by
  have hn : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  rw [phase, ZMod.valMinAbs_natAbs_eq_min, Nat.cast_min, Nat.cast_sub a.val_lt.le]
  rw [← min_div_div_right hn.le, sub_div, div_self hn.ne']
omit [NeZero N] in
lemma phase_add (a b : ZMod N) : phase (a+b) ≤ phase a + phase b := by
  unfold phase
  rw [←add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast (ZMod.natAbs_valMinAbs_add_le a b).trans (Int.natAbs_add_le _ _)
omit [NeZero N] in
lemma phase_neg (a : ZMod N) : phase (-a) = phase a := by
  simp [phase,ZMod.natAbs_valMinAbs_neg]
noncomputable def box (F : Finset (ZMod N)) (r : ℝ) := univ.filter (fun x => ∀ a ∈ F, phase (a*x) ≤ r)
lemma box_add {F : Finset (ZMod N)} {r s : ℝ} {x y : ZMod N} (hx : x ∈ box F r) (hy : y ∈ box F s) :
    x+y ∈ box F (r+s) := by
  refine mem_filter.mpr ⟨mem_univ _,fun a ha => ?_⟩
  rw [mul_add]
  exact (phase_add _ _).trans (add_le_add ((mem_filter.mp hx).2 a ha) ((mem_filter.mp hy).2 a ha))
lemma box_neg {F : Finset (ZMod N)} {r : ℝ} {x : ZMod N} (hx : x ∈ box F r) : -x ∈ box F r := by
  refine mem_filter.mpr ⟨mem_univ _,fun a ha => ?_⟩
  simpa [mul_neg,phase_neg] using (mem_filter.mp hx).2 a ha
end GreenMidpointBohr
namespace GreenMidpointBohr
open Finset
open scoped Classical
variable {N : ℕ} [NeZero N]
end GreenMidpointBohr
namespace GreenMidpointBohr
open Finset
open scoped Classical
variable {N : ℕ} [NeZero N]
end GreenMidpointBohr
namespace GreenMidpointBohr
open Finset
open scoped Classical
variable {N:ℕ} [NeZero N]
omit [NeZero N] in
lemma phase_as_abs (a : ZMod N) : phase a = |(a.valMinAbs:ℝ)|/N := by
  simp [phase]
lemma phase_lift_sub (a b : ZMod N) :
    phase (a-b) ≤ |(a.valMinAbs:ℝ) - b.valMinAbs|/N := by
  have hh := ZMod.natAbs_min_of_le_div_two N (a-b).valMinAbs (a.valMinAbs-b.valMinAbs)
    (by simp [ZMod.coe_valMinAbs]) (ZMod.natAbs_valMinAbs_le _)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simpa using (Nat.cast_le (α:=ℝ)).mpr hh
theorem local_cover {Y : Type*} [Fintype Y] [DecidableEq Y] (F : Finset (ZMod N)) (r : ℝ)
    (S : Finset (ZMod N)) (color : S → Y) (hc : ∀ x y : S, color x=color y → x.val-y.val ∈ box F r) :
    S.card ≤ Fintype.card Y * (box F r).card := by
  classical
  by_contra! hn
  have hlt : (univ : Finset Y).card * (box F r).card < (univ : Finset S).card := by simpa using hn
  obtain ⟨c,_,hbig⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (f:=color)
    (fun x _ => mem_univ (color x)) hlt
  let T := (univ : Finset S).filter (fun x=>color x=c)
  obtain ⟨a,ha⟩ : T.Nonempty := card_pos.mp ((Nat.zero_le _).trans_lt hbig)
  let diff (x:S) := x.val-a.val
  have hsub : T.image diff ⊆ box F r := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact hc x a ((mem_filter.mp hx).2.trans (mem_filter.mp ha).2.symm)
  have hd := card_le_card hsub
  rw [card_image_of_injective _ (show Function.Injective diff from fun x y h => Subtype.ext (sub_left_inj.mp h))] at hd
  exact (not_lt_of_ge hd) hbig
theorem doubling (F : Finset (ZMod N)) {r:ℝ} (hr:0 < r) :
    (box F (2*r)).card ≤ 5^F.card * (box F r).card := by
  classical
  let S := box F (2*r)
  have hN : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  let u (x:S) (a:F) := ((a.val*x.val).valMinAbs:ℝ)/N
  have hu (x:S) (a:F) : |u x a| ≤ 2*r := by
    have hv := (mem_filter.mp x.property).2 a.val a.property
    simpa [u,phase_as_abs,abs_div,abs_of_pos hN] using hv
  let coord (x:S) (a:F) := u x a/r+2
  have bounds (x:S) (a:F) : 0 ≤ coord x a ∧ coord x a ≤ 4 := by
    have hh := abs_le.mp (hu x a)
    have h1 : -2 ≤ u x a/r := (le_div_iff₀ hr).mpr (by linarith [hh.1])
    have h2 : u x a/r ≤ 2 := (div_le_iff₀ hr).mpr hh.2
    dsimp [coord]; constructor <;> linarith
  let color (x:S) (a:F) : Fin 5 := ⟨⌊coord x a⌋₊, (Nat.floor_lt (bounds x a).1).mpr (by norm_num; linarith [(bounds x a).2])⟩
  have hh := local_cover F r S color (by
    intro x y hxy
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro a ha
    let b : F := ⟨a,ha⟩
    have hf : ⌊coord x b⌋₊ = ⌊coord y b⌋₊ := congrArg Fin.val (congrFun hxy b)
    have hx₁ := Nat.floor_le (bounds x b).1
    have hy₁ := Nat.floor_le (bounds y b).1
    have hx₂ := Nat.lt_floor_add_one (coord x b)
    have hy₂ := Nat.lt_floor_add_one (coord y b)
    rw [hf] at hx₁ hx₂
    have hdiff : |coord x b - coord y b| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
    have hd : |u x b - u y b| ≤ r := by
      have he : coord x b - coord y b = (u x b-u y b)/r := by dsimp [coord]; ring
      rw [he,abs_div,abs_of_pos hr] at hdiff
      simpa using (div_le_iff₀ hr).mp hdiff
    rw [mul_sub]
    apply (phase_lift_sub _ _).trans
    simpa [u,b,←sub_div,abs_div,abs_of_pos hN] using hd)
  simpa [S,Fintype.card_fun] using hh
end GreenMidpointBohr
namespace GreenMidpointBohr
open Finset Filter Set Real
open scoped Topology Classical
variable {N : ℕ} [NeZero N]
lemma box_mono (F : Finset (ZMod N)) {r s : ℝ} (hrs : r ≤ s) : box F r ⊆ box F s := by
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,fun a ha=>((mem_filter.mp hx).2 a ha).trans hrs⟩
lemma box_pos (F : Finset (ZMod N)) {r : ℝ} (hr : 0 ≤ r) : 0 < (box F r).card := by
  apply Finset.card_pos.mpr
  refine ⟨0, mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  intro a _
  simpa [phase] using hr
lemma eventually_box (F : Finset (ZMod N)) (s : ℝ) :
    ∀ᶠ t in 𝓝[Set.Ici s] s, box F (exp t) = box F (exp s) := by
  have hbase (a x : ZMod N) : ∀ᶠ t in 𝓝[Set.Ici s] s, phase (a*x) ≤ exp t ↔ phase (a*x) ≤ exp s := by
    by_cases h : phase (a*x) ≤ exp s
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact iff_of_true (h.trans (Real.exp_le_exp.mpr ht)) h
    · have hh := Real.continuous_exp.continuousAt.eventually_lt
          (continuousAt_const (y:=phase (a*x))) (lt_of_not_ge h)
      filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds hh] with t ht
      exact iff_of_false (not_le.mpr ht) h
  have ha (x : ZMod N) := Filter.eventually_all.mpr (fun a=>hbase a x)
  filter_upwards [Filter.eventually_all.mpr ha] with t ht
  ext x
  simp only [box, Finset.mem_filter, Finset.mem_univ, true_and]
  exact forall_congr' (fun a=>forall_congr' (fun _=>ht x a))
noncomputable def growthMeasureData (F : Finset (ZMod N)) : StieltjesFunction ℝ where
  toFun t := log ((box F (exp t)).card:ℝ)
  mono' := by
    intro s t hst
    apply Real.log_le_log
    · exact_mod_cast box_pos F (Real.exp_pos s).le
    · exact_mod_cast Finset.card_le_card (box_mono F (Real.exp_le_exp.mpr hst))
  right_continuous' s := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_box F s] with t ht
    rw [ht]
end GreenMidpointBohr
namespace GreenMidpointRegularity
open Set Metric MeasureTheory Finset
open scoped ENNReal BigOperators
theorem finite_bad_cover {I : Type*} (t : Finset I) (x r : I → ℝ)
    (R : ℝ) (hR : ∀ i ∈ t, r i ≤ R) (K : ℝ≥0∞) (μ : Measure ℝ) (E W : Set ℝ)
    (hc : E ⊆ ⋃ i ∈ t, closedBall (x i) (r i))
    (hW : ∀ i ∈ t, closedBall (x i) (r i) ⊆ W)
    (hbad : ∀ i ∈ t, ENNReal.ofReal (8*r i) ≤ K*μ (closedBall (x i) (r i))) :
    volume E ≤ K*μ W := by
  classical
  obtain ⟨u,hu,hdis,hcover⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    (↑t : Set I) x r R hR 4 (by norm_num)
  have hfin := t.finite_toSet.subset hu
  let J := hfin.toFinset
  have hJ (i:I) : i ∈ J ↔ i ∈ u := hfin.mem_toFinset
  have hEc : E ⊆ ⋃ i ∈ J, closedBall (x i) (4*r i) := by
    intro z hz
    obtain ⟨i,ht,hz⟩ := mem_iUnion₂.mp (hc hz)
    obtain ⟨j,hj,hs⟩ := hcover i ht
    exact mem_iUnion₂.mpr ⟨j,(hJ j).mpr hj,hs hz⟩
  have hdisJ : (↑J : Set I).PairwiseDisjoint (fun i=>closedBall (x i) (r i)) := by
    simpa only [J,Set.Finite.coe_toFinset] using hdis
  have hsmall : (⋃ i ∈ J,closedBall (x i) (r i)) ⊆ W := by
    intro z hz; obtain ⟨i,hi,hz⟩ := mem_iUnion₂.mp hz
    exact hW i (hu ((hJ i).mp hi)) hz
  calc
    volume E ≤ volume (⋃ i ∈ J,closedBall (x i) (4*r i)) := measure_mono hEc
    _ ≤ ∑ i ∈ J, volume (closedBall (x i) (4*r i)) := measure_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ J, K*μ (closedBall (x i) (r i)) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [Real.volume_closedBall,show 2*(4*r i)=8*r i by ring]
      exact hbad i (hu ((hJ i).mp hi))
    _ = K*μ (⋃ i ∈ J,closedBall (x i) (r i)) := by
      rw [measure_biUnion_finset hdisJ (fun i _ => measurableSet_closedBall), Finset.mul_sum]
    _ ≤ K*μ W := by gcongr
end GreenMidpointRegularity

namespace GreenMidpointRegularity
open Set Metric MeasureTheory
open scoped ENNReal
theorem select_radius (μ : Measure ℝ) (E W : Set ℝ) (hc : IsCompact E)
    (K : ℝ≥0∞) (R : ℝ) (hsmall : K * μ W < volume E) :
    ∃ x ∈ E, ∀ r : ℝ, 0 < r → r ≤ R → closedBall x r ⊆ W →
      K*μ (closedBall x r) < ENNReal.ofReal (8*r) := by
  classical
  by_contra! hn
  have h' (x : E) := hn x.val x.property
  choose rad hpos hR hW hbad using h'
  have hcov : E ⊆ ⋃ x : E, ball x.val (rad x) := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (hpos _)⟩
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover _ (fun _=>isOpen_ball) hcov
  have hcl : E ⊆ ⋃ x ∈ t, closedBall x.val (rad x) := by
    intro z hz; obtain ⟨x,hx,hz'⟩ := mem_iUnion₂.mp (ht hz)
    exact mem_iUnion₂.mpr ⟨x,hx,ball_subset_closedBall hz'⟩
  exact (not_le_of_gt hsmall) (finite_bad_cover t (fun x:E=>x.val) rad R (fun x _=>hR x) K μ E W hcl
    (fun x _=>hW x) (fun x _=>hbad x))
end GreenMidpointRegularity
namespace GreenMidpointRegularity
open Set Real Metric MeasureTheory
open scoped ENNReal
theorem diff_measure (f : StieltjesFunction ℝ) (x q : ℝ) :
  ENNReal.ofReal |f (x+q)-f x| ≤ f.measure (closedBall x |q|) := by
  rcases le_total 0 q with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (f.mono (by linarith))),←f.measure_Ioc,abs_of_nonneg h]
    apply measure_mono
    intro z hz
    rw [Real.closedBall_eq_Icc]; exact ⟨by linarith [hz.1],hz.2⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr (f.mono (by linarith))),neg_sub,←f.measure_Ioc,abs_of_nonpos h]
    apply measure_mono
    intro z hz
    rw [Real.closedBall_eq_Icc]; exact ⟨by linarith [hz.1],by linarith [hz.2]⟩
theorem select_log_scale (f : StieltjesFunction ℝ) (b d : ℝ) (hd : 0 < d)
    (hg : f (b+2/3)-f b ≤ 2*d) :
    ∃ x ∈ Icc (b+1/16) (b+9/16), ∀ q : ℝ, |q| ≤ 1/32 →
      |f (x+q)-f x| ≤ 40*d*|q| := by
  let E := Icc (b+1/16) (b+9/16)
  let W := Ioc b (b+2/3)
  let K := ENNReal.ofReal (1/(5*d))
  have hK : 0 ≤ 1/(5*d) := by positivity
  have hsmall : K*f.measure W < volume E := by
    dsimp [K,W,E]
    rw [f.measure_Ioc,Real.volume_Icc,←ENNReal.ofReal_mul hK]
    apply (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr
    have he : 1/(5*d)*(2*d) = 2/5 := by field_simp
    linarith [mul_le_mul_of_nonneg_left hg hK]
  obtain ⟨x,hx,hs⟩ := select_radius f.measure E W isCompact_Icc K (1/32) hsmall
  refine ⟨x,hx,?_⟩
  intro q hq
  by_cases hz : q=0
  · simp [hz]
  have hb : closedBall x |q| ⊆ W := by
    intro z hz'
    rw [Real.closedBall_eq_Icc] at hz'
    exact ⟨by linarith [hx.1,hz'.1],by linarith [hx.2,hz'.2]⟩
  have hc := hs |q| (abs_pos.mpr hz) hq hb
  have hA := (mul_le_mul_of_nonneg_left (diff_measure f x q) (bot_le : (0:ℝ≥0∞) ≤ K)).trans hc.le
  change ENNReal.ofReal (1/(5*d)) * _ ≤ _ at hA
  rw [← ENNReal.ofReal_mul hK] at hA
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 8*|q|)).mp hA
  have he : 1/(5*d) * |f (x+q)-f x| = |f (x+q)-f x|/(5*d) := by ring
  rw [he] at hreal
  nlinarith only [(div_le_iff₀ (by positivity : 0 < 5*d)).mp hreal]
end GreenMidpointRegularity
namespace GreenMidpointRegularity
open Real
lemma perturb_log {e : ℝ} (he : |e| ≤ 1/100) : |log (1+e)| ≤ 6/5*|e| := by
  have he' := abs_le.mp he
  have hp : 0 < 1+e := by linarith
  have hu := log_le_sub_one_of_pos hp
  have hi := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at hi
  have hrec : (1+e)⁻¹-1 = -e/(1+e) := by field_simp; ring
  rw [hrec] at hi
  have hmul : -e ≤ 6/5*|e| *(1+e) := by
    nlinarith [neg_le_abs e, mul_nonneg (abs_nonneg e) (by linarith : 0 ≤ 6/5*(1+e)-1)]
  exact abs_le.mpr ⟨by linarith [(div_le_iff₀ hp).mpr hmul],by linarith [le_abs_self e,abs_nonneg e]⟩
lemma regular_ratio {d e x y : ℝ} (hd : 1 ≤ d) (he : |e| ≤ (100*d)⁻¹) (hx:0 < x) (hy:0 < y)
    (hlog : |log y-log x| ≤ 40*d*|log (1+e)|) :
    (1-100*d*|e|)*x ≤ y ∧ y ≤ (1+100*d*|e|)*x := by
  have hd' : 0 < 100*d := by linarith
  have hprod : |e| *(100*d) ≤ 1 := by
    rw [←one_div] at he
    exact (le_div_iff₀ hd').mp he
  have hsmall : |e| ≤ 1/100 := by nlinarith [mul_nonneg (abs_nonneg e) (sub_nonneg.mpr hd)]
  have hq := perturb_log hsmall
  have hrat := hlog.trans (mul_le_mul_of_nonneg_left hq (by linarith : 0 ≤ 40*d))
  have hcap : |log y-log x| ≤ 1 := by nlinarith only [hrat,hprod]
  have hex := abs_le.mp (Real.abs_exp_sub_one_le hcap)
  rw [Real.exp_sub, Real.exp_log hx, Real.exp_log hy] at hex
  constructor
  · apply (le_div_iff₀ hx).mp
    nlinarith [hex.1,hrat,mul_nonneg (by linarith : 0 ≤ d) (abs_nonneg e)]
  · apply (div_le_iff₀ hx).mp
    nlinarith [hex.2,hrat,mul_nonneg (by linarith : 0 ≤ d) (abs_nonneg e)]
end GreenMidpointRegularity
namespace GreenMidpointBohr
open Real Finset Set GreenMidpointRegularity
open scoped Classical
variable {N : ℕ} [NeZero N]
theorem regular_dilate (F : Finset (ZMod N)) (hF : F.Nonempty) {s:ℝ} (hs:0 < s) :
    ∃ r:ℝ, s/2 ≤ r ∧ r ≤ s ∧
       ∀ e:ℝ, |e| ≤ (100*(F.card:ℝ))⁻¹ →
       (1-100*(F.card:ℝ)*|e|)*((box F r).card:ℝ) ≤ (box F ((1+e)*r)).card ∧
       ((box F ((1+e)*r)).card:ℝ) ≤ (1+100*(F.card:ℝ)*|e|)*(box F r).card := by
  let d : ℝ := F.card
  have hd : 1 ≤ d := by dsimp [d]; exact_mod_cast (show 1 ≤ F.card from Finset.card_pos.mpr hF)
  let b := log (s/2)
  let f := growthMeasureData F
  have heb : exp b=s/2 := Real.exp_log (by positivity)
  have he2 : exp (b+2/3) ≤ 2*exp b := by
    rw [exp_add,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    calc
      exp (2/3) ≤ exp (log 2) := exp_le_exp.mpr (by linarith [log_two_gt_d9])
      _ = 2 := exp_log (by norm_num)
  have hdouble := (Finset.card_le_card (box_mono F he2)).trans (doubling F (exp_pos b))
  have hxpos : (0:ℝ) < (box F (exp b)).card := by exact_mod_cast box_pos F (exp_pos b).le
  have hcap : ((box F (exp (b+2/3))).card:ℝ) ≤ 5^F.card * (box F (exp b)).card := by exact_mod_cast hdouble
  have hlog := Real.log_le_log (by exact_mod_cast box_pos F (exp_pos (b+2/3)).le) hcap
  rw [log_mul (by positivity) hxpos.ne',log_pow] at hlog
  have hg : f (b+2/3)-f b ≤ 2*d := by
    change log _ - log _ ≤ 2*(F.card:ℝ)
    nlinarith only [hlog,mul_le_mul_of_nonneg_left (by linarith [log_five_lt_d9] : log 5 ≤ 2) (Nat.cast_nonneg F.card : (0:ℝ) ≤ F.card)]
  obtain ⟨x,hx,hvariation⟩ := select_log_scale f b d (by linarith) hg
  refine ⟨exp x,?_,?_,?_⟩
  · rw [←heb]
    exact exp_le_exp.mpr (by linarith [hx.1])
  · have hbound := exp_le_exp.mpr (show x ≤ b+2/3 by linarith [hx.2])
    linarith [hbound,he2,heb]
  intro e he
  have hd' : 0 < 100*d := by linarith
  change |e| ≤ (100*d)⁻¹ at he
  have hprod : |e| *(100*d) ≤ 1 := by rw [←one_div] at he; exact (le_div_iff₀ hd').mp he
  have hsml : |e| ≤ 1/100 := by nlinarith [mul_nonneg (abs_nonneg e) (sub_nonneg.mpr hd)]
  have hp : 0 < 1+e := by linarith [(abs_le.mp hsml).1]
  have hq := perturb_log hsml
  have hw := hvariation (log (1+e)) (by linarith : |log (1+e)| ≤ 1/32)
  have heq : exp (x+log (1+e)) = (1+e)*exp x := by rw [exp_add,exp_log hp,mul_comm]
  change |log ((box F (exp (x+log (1+e)))).card:ℝ)-log ((box F (exp x)).card:ℝ)| ≤ _ at hw
  rw [heq] at hw
  apply regular_ratio hd he _ _ hw
  · exact_mod_cast box_pos F (exp_pos x).le
  · exact_mod_cast box_pos F (mul_pos hp (exp_pos x)).le
end GreenMidpointBohr
namespace GreenMidpointCenters
open Finset
open scoped Classical BigOperators
variable {X I : Type*} [DecidableEq I] [DecidableEq X]
end GreenMidpointCenters
namespace GreenMidpointChains
end GreenMidpointChains
namespace GreenMidpointBohr
open Finset
open scoped Classical
variable {N : ℕ} [NeZero N]
end GreenMidpointBohr
namespace GreenMidpointBohr
open Finset
open scoped Classical BigOperators
variable {N : ℕ} [NeZero N]
end GreenMidpointBohr
namespace GreenMidpointBohr
open Finset GreenMidpointCenters GreenMidpointTransfer
open scoped BigOperators Classical
variable {N : ℕ} [NeZero N] {I : Type*} [DecidableEq I]
end GreenMidpointBohr
namespace GreenMidpointBohr
open Finset
open scoped Classical BigOperators
variable {N:ℕ} [NeZero N]
lemma box_union_freq (F H:Finset (ZMod N)) (r:ℝ) :
    box (F∪H) r=box F r∩box H r := by
  ext x; simp [box]; grind
end GreenMidpointBohr
namespace GreenMidpointBohr
open Finset GreenMidpointTransfer
open scoped Classical BigOperators
variable {N:ℕ} [NeZero N]
end GreenMidpointBohr
namespace GreenMidpointBohr
open Finset GreenMidpointTransfer
open scoped Classical BigOperators
variable {N:ℕ} [NeZero N] {c d:ZMod N}
end GreenMidpointBohr
namespace GreenMidpointBohr
open Finset Real
open scoped Classical BigOperators
variable {N:ℕ} [NeZero N]
end GreenMidpointBohr

namespace GreenMidpointBohr
open Finset GreenMidpointCenters GreenMidpointChains
open scoped Classical BigOperators
variable {N:ℕ} [NeZero N]
def regular (F:Finset (ZMod N)) (r:ℝ) :=
  ∀e:ℝ,|e| ≤ (100*(F.card:ℝ))⁻¹ →
    (1-100*(F.card:ℝ)*|e|)*(box F r).card ≤ ((box F ((1+e)*r)).card:ℝ) ∧
    ((box F ((1+e)*r)).card:ℝ) ≤ (1+100*(F.card:ℝ)*|e|)*(box F r).card
end GreenMidpointBohr

namespace GreenMidpointDomination
open Finset
open scoped BigOperators Classical
variable {G Ω : Type*} [AddCommGroup G] [DecidableEq G] [Fintype Ω] [Nonempty Ω]

omit [DecidableEq G] in
theorem exists_shift (B E : Finset G) (t : Ω → G) (f : G → ℝ) (hf : ∀ z, 0 ≤ f z)
    (hs : ∀ z ∈ B, ∀ w, z - t w ∈ E) (hn : B.Nonempty)
    {b K : ℝ} (hb : 0 ≤ b) (hK : 0 < K) (hsize : (E.card:ℝ) ≤ K*B.card)
    (hm : b*B.card < ∑ z ∈ B, f z) :
    ∃ x ∈ E, (b/K)*(Fintype.card Ω:ℝ) < ∑ w : Ω, f (x+t w) := by
  classical
  have hrow (w : Ω) : ∑ z ∈ B, f z ≤ ∑ x ∈ E, f (x+t w) := by
    let e := Equiv.addRight (-t w)
    have hsub : B.map e.toEmbedding ⊆ E := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hx
      simpa [e,sub_eq_add_neg] using hs z hz w
    calc
      _ = ∑ x ∈ B.map e.toEmbedding, f (x+t w) := by simp [e]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hf _)
  by_contra! h
  have hu := sum_le_sum (fun x hx => h x hx)
  have hl := sum_le_sum (s := (univ : Finset Ω)) (fun w _ => hrow w)
  rw [Finset.sum_comm] at hu
  simp only [sum_const,card_univ,nsmul_eq_mul] at hl hu
  have hc : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hd := mul_le_mul_of_nonneg_right hsize (div_nonneg hb hK.le)
  have he : (K*(B.card:ℝ))*(b/K) = b*B.card := by field_simp
  rw [he] at hd
  nlinarith [mul_le_mul_of_nonneg_right hd hc.le, mul_lt_mul_of_pos_left hm hc]
end GreenMidpointDomination

namespace GreenMidpointBohr
open Finset GreenMidpointDomination
open scoped Classical BigOperators
variable {N : ℕ} [NeZero N] {Ω : Type*} [Fintype Ω] [Nonempty Ω]
theorem local_difference_moment (F : Finset (ZMod N)) {r e b : ℝ}
    (hr : 0 < r) (he : 0 ≤ e) (hb : 0 ≤ b) (hsmall : e ≤ (100*(F.card:ℝ))⁻¹)
    (hreg : regular F r) (t : Ω → ZMod N) (ht : ∀ w, t w ∈ box F (e*r/2))
    (f : ZMod N → ℝ) (hf : ∀ z, 0 ≤ f z) (hm : b*(box F r).card < ∑ z ∈ box F r, f z) :
    ∃ x ∈ box F ((1+e)*r), b/(1+100*(F.card:ℝ)*e)*(Fintype.card (Ω×Ω):ℝ) <
      ∑ w : Ω×Ω, f (x+(t w.1-t w.2)) := by
  apply exists_shift (box F r) (box F ((1+e)*r)) (fun w : Ω×Ω => t w.1-t w.2) f hf
  · intro z hz w
    have hd := box_add (ht w.1) (box_neg (ht w.2))
    have h := box_add hz (box_neg hd)
    simpa only [sub_eq_add_neg,show r+(e*r/2+e*r/2)=(1+e)*r by ring] using h
  · exact card_pos.mp (box_pos F hr.le)
  · exact hb
  · positivity
  · simpa [abs_of_nonneg he] using (hreg e (by simpa [abs_of_nonneg he] using hsmall)).2
  · exact hm
end GreenMidpointBohr


namespace GreenMidpointCharacter
variable {N : ℕ} [NeZero N]
theorem norm_character_sub_one (a x : ZMod N) :
    ‖AddChar.zmodAddEquiv a x - 1‖ ≤ 2 * Real.pi * (|( (a*x).valMinAbs : ℝ)| / N) := by
  have hp : AddChar.zmod N a x = AddChar.zmod N 1 (a*x) := by simp [AddChar.zmod]
  have he := AddChar.zmod_intCast N 1 (a*x).valMinAbs
  simp only [Int.cast_one, ZMod.coe_valMinAbs, one_mul] at he
  change ‖((AddChar.zmod N a x : Circle) : ℂ) - 1‖ ≤ _
  rw [hp, he, Circle.coe_exp, mul_comm _ Complex.I]
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi),
    abs_of_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  exact le_rfl
end GreenMidpointCharacter

namespace GreenMidpointBohr
open Finset Real GreenMidpointGridMean
open scoped BigOperators Classical
variable {N : ℕ} [NeZero N] {Ω : Type*} [Fintype Ω] [Nonempty Ω]
theorem positive_moment_lift (F : Finset (ZMod N)) {r e b : ℝ} (hr : 0 < r) (he : 0 ≤ e) (hb : 0 < b) (hb1 : b ≤ 1)
    (hsmall : e ≤ (100*(F.card:ℝ))⁻¹) (hcap : 100*(F.card:ℝ)*e ≤ 1)
    (hreg : regular F r) (t : Ω→ZMod N) (ht : ∀w,t w ∈ box F (e*r/2))
    (f : ZMod N→ℝ) (p : ℕ) (_hp : 1 ≤ p) (hpar : Even p) (hlarge : 16 ≤ p*b)
    (hm : (box F r).card*(1+b)^p ≤ ∑ z ∈ box F r, |f z|^p) :
    ∃ x ∈ box F ((1+e)*r), (1+b/4)^p < |mean (fun w : Ω×Ω => f (x+(t w.1-t w.2))^p)| := by
  have hc : (0:ℝ) < (box F r).card := by exact_mod_cast box_pos F hr.le
  have hn : (0:ℝ) < Fintype.card (Ω×Ω) := by exact_mod_cast Fintype.card_pos
  have hm' : ((1+b)^p*3/4)*(box F r).card < ∑ z ∈ box F r, |f z|^p := by
    apply lt_of_lt_of_le _ hm
    nlinarith [mul_pos hc (pow_pos (by positivity : 0 < 1+b) p)]
  obtain ⟨x,hx,hs⟩ := local_difference_moment F hr he (by positivity) hsmall hreg t ht
    (fun z => |f z|^p) (fun z => pow_nonneg (abs_nonneg _) _) hm'
  have hden : 0 < 1+100*(F.card:ℝ)*e := by positivity
  have hfour : 4 ≤ (1+b/4)^p := by
    have hh := one_add_mul_le_pow (by linarith : -(2:ℝ) ≤ b/4) p
    nlinarith
  have hbase : (1+b/4)*(1+b/4) ≤ 1+b := by nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hb1)]
  have hh := pow_le_pow_left₀ (by positivity) hbase p
  rw [mul_pow] at hh
  have hratio := (mul_le_mul_of_nonneg_left hfour (by positivity : 0 ≤ (1+b/4)^p)).trans hh
  have hbnd : (1+b/4)^p ≤ ((1+b)^p*3/4)/(1+100*(F.card:ℝ)*e) := by
    apply (le_div_iff₀ hden).mpr
    nlinarith [mul_le_mul_of_nonneg_left hcap (by positivity : 0 ≤ (1+b/4)^p)]
  refine ⟨x,hx,lt_of_lt_of_le (hbnd.trans_lt ((lt_div_iff₀ hn).mpr hs)) ?_⟩
  simp_rw [hpar.pow_abs]
  exact le_abs_self _
end GreenMidpointBohr

namespace GreenMidpointGraphMoments
open Finset Real
open scoped BigOperators Classical
variable {X:Type*}
lemma restricted_in (A B : Finset X) (hAB : A ⊆ B) (g:X→ℝ) (n:ℕ) :
    |∑ x ∈ A,g x|^(n+1) ≤ (A.card:ℝ)^n * ∑ x ∈ B, |g x|^(n+1) := by
  classical
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg A (f:=fun x=>|g x|) (show 1 ≤ ((n+1:ℕ):ℝ) by exact_mod_cast (show 1 ≤ n+1 by omega))
    (fun _ _=>abs_nonneg _)
  rw [show ((n+1:ℕ):ℝ)-1=(n:ℝ) by push_cast; ring] at h
  simp only [Real.rpow_natCast] at h
  have ha := Finset.abs_sum_le_sum_abs (f:=g) (s:=A)
  have hs := Finset.sum_le_sum_of_subset_of_nonneg (s:=A) (t:=B) (f:=fun x=>|g x|^(n+1))
    hAB (fun _ _ _=>by positivity)
  exact ((pow_le_pow_left₀ (abs_nonneg _) ha (n+1)).trans h).trans
    (mul_le_mul_of_nonneg_left hs (by positivity))
theorem restricted_abs_mean (S B:Finset X) (hSB:S ⊆ B) (hs:S.Nonempty) (f:X→ℝ) {b:ℝ} (hb:0 ≤ b)
    (havg:b*S.card ≤ |∑z ∈ S,f z|) {p:ℕ} (hp:0 < p) :
    (S.card:ℝ)*b^p ≤ ∑z ∈ B,|f z|^p := by
  cases p with
  | zero=>omega
  | succ n =>
    have hn:(0:ℝ) < S.card := by exact_mod_cast hs.card_pos
    have hh:= (pow_le_pow_left₀ (mul_nonneg hb hn.le) havg (n+1)).trans (restricted_in S B hSB f n)
    apply le_of_mul_le_mul_left (a:=(S.card:ℝ)^n) _ (pow_pos hn n)
    calc
      _ = (b*(S.card:ℝ))^(n+1) := by rw [mul_pow,pow_succ (S.card:ℝ)]; ring
      _ ≤ _ := hh
theorem signed_local_moment (S B : Finset X) (hSB : S ⊆ B) (hs : S.Nonempty) (f : X→ℝ)
    {η : ℝ} (hη : 0 < η) (havg : η*S.card ≤ |∑ z ∈ S,f z|) {p : ℕ} (hp : 0 < p)
    (hlog : log ((B.card:ℝ)/S.card) ≤ p*log 2) :
    (B.card:ℝ)*(η/2)^p ≤ ∑ z ∈ B, |f z|^p := by
  have hs' : (0:ℝ) < S.card := by exact_mod_cast hs.card_pos
  have hb' : (0:ℝ) < B.card := by exact_mod_cast (hs.mono hSB).card_pos
  have h := restricted_abs_mean S B hSB hs f hη.le havg hp
  rw [←log_pow] at hlog
  have h' := (log_le_log_iff (div_pos hb' hs') (by positivity)).mp hlog
  have hratio := (div_le_iff₀ hs').mp h'
  apply le_trans _ h
  have he : (B.card:ℝ)*(η/2)^p / η^p = B.card/(2:ℝ)^p := by rw [div_pow]; field_simp
  apply (div_le_iff₀ (pow_pos hη p)).mp
  rw [he]
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)
end GreenMidpointGraphMoments

namespace GreenMidpointGraphMoments
open Finset Real
open scoped BigOperators Classical
variable {X:Type*}
theorem positive_in_box (S B:Finset X) (hSB:S ⊆ B) (hs:S.Nonempty) (f:X→ℝ) {ε:ℝ} (he:0 < ε) (h1:ε ≤ 1)
    (havg:(1+ε)*S.card ≤ ∑z ∈ S,f z) {p:ℕ} (hp:0 < p)
    (hlog:4*log ((B.card:ℝ)/S.card) ≤ (p:ℝ)*ε) :
    (1+ε/2)^p*(B.card:ℝ) ≤ ∑z ∈ B,|f z|^p := by
  have hc:(0:ℝ) < S.card := by exact_mod_cast hs.card_pos
  have hn:(0:ℝ) < B.card := by exact_mod_cast (hs.mono hSB).card_pos
  have hh:=restricted_abs_mean S B hSB hs f (by positivity : 0 ≤ 1+ε) (havg.trans (le_abs_self _)) hp
  have hslog:log ((B.card:ℝ)/S.card) ≤ (p:ℝ)*log ((1+ε)/(1+ε/2)) := by
    nlinarith [mul_le_mul_of_nonneg_left (bias_log_ratio he h1) (Nat.cast_nonneg p)]
  rw [←log_pow] at hslog
  have hr: (B.card:ℝ)/S.card ≤ ((1+ε)/(1+ε/2))^p :=
    (log_le_log_iff (div_pos hn hc) (by positivity)).mp hslog
  rw [div_pow,div_le_div_iff₀ hc (by positivity)] at hr
  exact (by simpa [mul_comm] using hr : (1+ε/2)^p*(B.card:ℝ) ≤ (S.card:ℝ)*(1+ε)^p).trans hh
end GreenMidpointGraphMoments

namespace GreenMidpointBohr
open Finset Real GreenMidpointGridMean GreenMidpointCentered GreenMidpointGraphMoments
open scoped Classical BigOperators
variable {N : ℕ} [NeZero N] {Ω : Type*} [Fintype Ω] [Nonempty Ω]
end GreenMidpointBohr
namespace GreenMidpointBohr
open Finset Real GreenMidpointGridMean GreenMidpointCentered GreenMidpointGraphMoments
open scoped Classical BigOperators
variable {N : ℕ} [NeZero N] {Ω : Type*} [Fintype Ω] [Nonempty Ω]
end GreenMidpointBohr
namespace GreenMidpointBohr
open Finset Real GreenMidpointGridMean GreenMidpointCentered GreenMidpointGraphMoments
open scoped Classical BigOperators
variable {N : ℕ} [NeZero N] {Ω : Type*} [Fintype Ω] [Nonempty Ω]
theorem detect_up_cross (F : Finset (ZMod N)) {r e a τ η : ℝ} (hr : 0 < r) (he : 0 ≤ e)
    (hsmall : e ≤ (100*(F.card:ℝ))⁻¹) (hcap : 100*(F.card:ℝ)*e ≤ 1) (hreg : regular F r)
    (A T B S : Finset (ZMod N)) (hS : S ⊆ box F r) (hs : S.Nonempty) (hb : B.Nonempty)
    (ha : 0 < a) (ht : 0 < τ) (hT : τ*B.card=T.card) (hη : 0 < η) (h1 : η ≤ 1)
    (hgap : (1+η)*a ≤ pairDensity S T A)
    (v : Ω→ZMod N) (hv : ∀w,v w ∈ box F (e*r/2)) {p : ℕ} (hp : 0 < p) (hpar : Even p)
    (hlog : 4*log (((box F r).card:ℝ)/S.card) ≤ p*η) (hlarge : 32 ≤ p*η) :
    ∃ x ∈ box F ((1+e)*r), (1+η/8)^p <
      mean (fun w : Ω×Ω => raw A T B a τ (x+(v w.1-v w.2))^p) := by
  have hmean := edge_mean_up A T B S ha ht hb hT hgap
  have hm := positive_in_box S (box F r) hS hs (raw A T B a τ) hη h1 hmean hp hlog
  rw [mul_comm] at hm
  obtain ⟨x,hx,h⟩ := positive_moment_lift F hr he (by positivity : 0 < η/2) (by linarith)
    hsmall hcap hreg v hv (raw A T B a τ) p hp hpar (by linarith) hm
  rw [show η/2/4=η/8 by ring] at h
  have hn : 0 ≤ mean (fun w : Ω×Ω => raw A T B a τ (x+(v w.1-v w.2))^p) := by
    unfold mean
    exact div_nonneg (sum_nonneg (fun w _ => hpar.pow_nonneg _)) (Nat.cast_nonneg _)
  exact ⟨x,hx,by rwa [abs_of_nonneg hn] at h⟩
end GreenMidpointBohr
namespace GreenMidpointBohr
open Finset Real GreenMidpointGridMean
open scoped BigOperators Classical
variable {N:ℕ} [NeZero N] {Ω:Type*} [Fintype Ω] [Nonempty Ω]
theorem strong_moment_lift (F : Finset (ZMod N)) {r e b : ℝ} (hr : 0 < r) (he : 0 ≤ e) (hb : 0 < b)
    (hsmall : e ≤ (100*(F.card:ℝ))⁻¹) (hcap : 100*(F.card:ℝ)*e ≤ 1)
    (hreg : regular F r) (t : Ω→ZMod N) (ht : ∀w,t w ∈ box F (e*r/2))
    (f : ZMod N→ℝ) (p : ℕ) (hp : 4 ≤ p) (hpar : Even p)
    (hm : (box F r).card*b^p ≤ ∑ z ∈ box F r, |f z|^p) :
    ∃ x ∈ box F ((1+e)*r), (3*b/4)^p < |mean (fun w : Ω×Ω => f (x+(t w.1-t w.2))^p)| := by
  have hc : (0:ℝ) < (box F r).card := by exact_mod_cast box_pos F hr.le
  have hn : (0:ℝ) < Fintype.card (Ω×Ω) := by exact_mod_cast Fintype.card_pos
  have hm' : (b^p*3/4)*(box F r).card < ∑ z ∈ box F r, |f z|^p := by
    apply lt_of_lt_of_le _ hm
    nlinarith [mul_pos hc (pow_pos hb p)]
  obtain ⟨x,hx,hs⟩ := local_difference_moment F hr he (by positivity) hsmall hreg t ht
    (fun z => |f z|^p) (fun z => pow_nonneg (abs_nonneg _) _) hm'
  have hden : 0 < 1+100*(F.card:ℝ)*e := by positivity
  have h4 : (3/4:ℝ)^p ≤ (3/4:ℝ)^4 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hp
  have hbnd : (3*b/4)^p ≤ (b^p*3/4)/(1+100*(F.card:ℝ)*e) := by
    rw [show 3*b/4=b*(3/4) by ring,mul_pow]
    apply (le_div_iff₀ hden).mpr
    calc
      _ ≤ (b^p*(3/4:ℝ)^4)*2 := mul_le_mul (mul_le_mul_of_nonneg_left h4 (pow_nonneg hb.le p))
        (by linarith) hden.le (by positivity)
      _ ≤ _ := by norm_num; linarith [pow_nonneg hb.le p]
  refine ⟨x,hx,lt_of_lt_of_le (hbnd.trans_lt ((lt_div_iff₀ hn).mpr hs)) ?_⟩
  simp_rw [hpar.pow_abs]
  exact le_abs_self _
end GreenMidpointBohr
namespace GreenMidpointBohr
open Finset Real GreenMidpointGridMean GreenMidpointCentered GreenMidpointGraphMoments
open scoped Classical BigOperators
variable {N : ℕ} [NeZero N] {Ω : Type*} [Fintype Ω] [Nonempty Ω]
theorem detect_signed_strong (F : Finset (ZMod N)) {r e a τ η δ : ℝ} (hr : 0 < r) (he : 0 ≤ e)
    (hsmall : e ≤ (100*(F.card:ℝ))⁻¹) (hcap : 100*(F.card:ℝ)*e ≤ 1) (hreg : regular F r)
    (A T B S : Finset (ZMod N)) (hS : S ⊆ box F r) (hs : S.Nonempty) (hb : B.Nonempty)
    (ha : 0 < a) (ht : 0 < τ) (hT : τ*B.card=T.card) (hη : 0 < η) (hδ : δ ≤ η/4)
    (hgap : η*a ≤ |pairDensity S T A-a|) (herr : ∀ z ∈ S,|cov A T B a τ z-(raw A T B a τ z-1)| ≤ δ)
    (v : Ω→ZMod N) (hv : ∀w,v w ∈ box F (e*r/2)) {p : ℕ} (hp : 4 ≤ p) (hpar : Even p)
    (hlog : log (((box F r).card:ℝ)/S.card) ≤ p*log 2) :
    (η/4)^p < mean (fun w : Ω×Ω => cov A A B a a (v w.1-v w.2)^p) ∨
    (η/4)^p < mean (fun w : Ω×Ω => cov T T B τ τ (v w.1-v w.2)^p) := by
  have hmean := edge_mean_signed A T B S ha ht hb hs hT hgap herr
  have havg : (2*η/3)*S.card ≤ |∑ z ∈ S,cov A T B a τ z| :=
    (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg S.card)).trans hmean
  have hm := signed_local_moment S (box F r) hS hs (cov A T B a τ) (by positivity : 0 < 2*η/3) havg (by omega) hlog
  have heq : 2*η/3/2 = η/3 := by ring
  rw [heq] at hm
  obtain ⟨x,hx,h⟩ := strong_moment_lift F hr he (by positivity : 0 < η/3) hsmall hcap hreg v hv (cov A T B a τ) p hp hpar hm
  have heq' : 3*(η/3)/4=η/4 := by ring
  rw [heq'] at h
  let b := Real.sqrt ((η/4)^p)
  have hb' : 0 < b := by dsimp [b]; positivity
  have hb2 : b^2=(η/4)^p := Real.sq_sqrt (by positivity)
  have hc := centered_alternative (P:=Fin p) A T B a τ x v hb' (by simpa only [hb2,Fintype.card_fin] using h)
  simpa only [hb2,Fintype.card_fin] using hc
end GreenMidpointBohr

namespace GreenMidpointDRC
open Finset Real
open scoped BigOperators Classical
variable {Ω:Type*} [Fintype Ω] [Nonempty Ω]
omit [Nonempty Ω] in
theorem asymmetric_choice (x y bad:Ω→ℝ) {a b t ε:ℝ} (ht:0 < t) (hε:0 < ε) (ha:0 ≤ a) (hb:0 ≤ b)
    (hx:∀z,0 ≤ x z) (hy:∀z,0 ≤ y z) (hbad:∀z,0 ≤ bad z)
    (hmass:t ≤ ∑z:Ω,x z*y z) (hleft:a*(∑z:Ω,y z) ≤ t/4) (hright:b*(∑z:Ω,x z) ≤ t/4)
    (hbadavg:(∑z:Ω,bad z) ≤ ε*t/4) :
    ∃z:Ω,a ≤ x z ∧ b ≤ y z ∧ bad z ≤ ε*x z*y z := by
  by_contra! h
  have hloc (z:Ω) : ε*(x z*y z) ≤ bad z+ε*(a*y z+b*x z) := by
    by_cases hl:a ≤ x z
    · by_cases hr:b ≤ y z
      · have hh:=h z hl hr
        nlinarith [hbad z,mul_nonneg hε.le (add_nonneg (mul_nonneg ha (hy z)) (mul_nonneg hb (hx z)))]
      · have hh:=mul_le_mul_of_nonneg_right (le_of_not_ge hr) (hx z)
        nlinarith [mul_le_mul_of_nonneg_left hh hε.le,mul_nonneg hε.le (mul_nonneg ha (hy z)),hbad z]
    · have hh:=mul_le_mul_of_nonneg_right (le_of_not_ge hl) (hy z)
      nlinarith [mul_le_mul_of_nonneg_left hh hε.le,mul_nonneg hε.le (mul_nonneg hb (hx z)),hbad z]
  have hz := Finset.sum_le_sum (s:=univ) (fun z _=>hloc z)
  simp only [sum_add_distrib,←mul_sum] at hz
  have ht' := mul_le_mul_of_nonneg_left hmass hε.le
  nlinarith [mul_le_mul_of_nonneg_left hleft hε.le,mul_le_mul_of_nonneg_left hright hε.le,mul_pos hε ht]
end GreenMidpointDRC

namespace GreenMidpointGridMean
open Finset Real
open scoped BigOperators Classical
variable {U V Z P:Type*} [Fintype U] [Fintype V] [Fintype Z] [Fintype P]
lemma fiber_scale {T:Type*} [Fintype T] (a:ℝ) (f:T→ℝ) : mean (fun t=>a*f t)=a*mean f := by
  unfold mean; rw [←Finset.mul_sum]; ring
noncomputable def joint (F:U→Z→ℝ) (G:V→Z→ℝ) (h:U→V→ℝ) (w:P→Z) :=
  mean (fun t:U×V=>h t.1 t.2*(∏j:P,F t.1 (w j))*(∏j:P,G t.2 (w j)))
omit [Fintype Z] in
lemma joint_one (F:U→Z→ℝ) (G:V→Z→ℝ) (w:P→Z) :
    joint F G (fun _ _=>1) w=row F w*row G w := by
  simp only [joint,one_mul]
  exact mean_prod (fun u=>∏j:P,F u (w j)) (fun v=>∏j:P,G v (w j))
lemma joint_mean (F:U→Z→ℝ) (G:V→Z→ℝ) (h:U→V→ℝ) :
    mean (fun w:P→Z=>joint F G h w)= mean (fun t:U×V=>h t.1 t.2*(mean (fun z:Z=>F t.1 z*G t.2 z))^(Fintype.card P)) := by
  unfold joint
  rw [mean_comm]
  congr 1; funext t
  simp_rw [mul_assoc,←prod_mul_distrib]
  rw [fiber_scale,mean_pow (I:=P)]
lemma single_mean (F:U→Z→ℝ) :
    mean (fun w:P→Z=>row F w) = mean (fun u:U=>(mean (F u))^(Fintype.card P)) := by
  unfold row
  rw [mean_comm]
  congr 1; funext u
  exact (mean_pow (I:=P) (F u)).symm
omit [Fintype Z] in
lemma joint_nonneg (F:U→Z→ℝ) (G:V→Z→ℝ) (h:U→V→ℝ)
    (hF:∀u z,0 ≤ F u z) (hG:∀v z,0 ≤ G v z) (hh:∀u v,0 ≤ h u v) (w:P→Z) : 0 ≤ joint F G h w := by
  unfold joint mean
  exact div_nonneg (sum_nonneg (fun t _=>mul_nonneg (mul_nonneg (hh _ _) (prod_nonneg (fun j _=>hF _ _))) (prod_nonneg (fun j _=>hG _ _)))) (Nat.cast_nonneg _)
omit [Fintype Z] in
lemma row_nonneg (F:U→Z→ℝ) (hF:∀u z,0 ≤ F u z) (w:P→Z) : 0 ≤ row F w := by
  unfold row mean
  exact div_nonneg (sum_nonneg (fun u _=>prod_nonneg (fun j _=>hF _ _))) (Nat.cast_nonneg _)
end GreenMidpointGridMean

namespace GreenMidpointGridMean
open GreenMidpointDRC Finset Real
open scoped BigOperators Classical
lemma choose_means {Ω:Type*} [Fintype Ω] [Nonempty Ω] (x y bad:Ω→ℝ) {a b t ε:ℝ} (ht:0 < t) (hε:0 < ε) (ha:0 ≤ a) (hb:0 ≤ b)
    (hx:∀z,0 ≤ x z) (hy:∀z,0 ≤ y z) (hbad:∀z,0 ≤ bad z)
    (hmass:t ≤ mean (fun z=>x z*y z)) (hleft:a*mean y ≤ t/4) (hright:b*mean x ≤ t/4)
    (hbadavg:mean bad ≤ ε*t/4) : ∃z:Ω,a ≤ x z ∧ b ≤ y z ∧ bad z ≤ ε*x z*y z := by
  have hn:(0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  apply asymmetric_choice x y bad (t:=t*Fintype.card Ω) (mul_pos ht hn) hε ha hb hx hy hbad
  · exact (le_div_iff₀ hn).mp hmass
  · unfold mean at hleft; rw [←mul_div_assoc,div_le_iff₀ hn] at hleft; linarith
  · unfold mean at hright; rw [←mul_div_assoc,div_le_iff₀ hn] at hright; linarith
  · have h:=(div_le_iff₀ hn).mp hbadavg; linarith
variable {U V Z P:Type*} [Fintype U] [Fintype V] [Fintype Z] [Fintype P] [Nonempty Z]
theorem asymmetric_fiber (F:U→Z→ℝ) (G:V→Z→ℝ) (bad:U→V→ℝ) {a b t ε:ℝ} (ht:0 < t) (he:0 < ε) (ha:0 ≤ a) (hb:0 ≤ b)
    (hF:∀u z,0 ≤ F u z) (hG:∀v z,0 ≤ G v z) (hbad:∀u v,0 ≤ bad u v)
    (hmass:t ≤ mean (fun w:U×V=>(mean (fun z:Z=>F w.1 z*G w.2 z))^(Fintype.card P)))
    (hleft:a*mean (fun v:V=>(mean (G v))^(Fintype.card P)) ≤ t/4)
    (hright:b*mean (fun u:U=>(mean (F u))^(Fintype.card P)) ≤ t/4)
    (hsmall:mean (fun w:U×V=>bad w.1 w.2*(mean (fun z:Z=>F w.1 z*G w.2 z))^(Fintype.card P)) ≤ ε*t/4) :
    ∃v:P→Z,a ≤ row F v ∧ b ≤ row G v ∧ joint F G bad v ≤ ε*row F v*row G v := by
  apply choose_means _ _ _ ht he ha hb (row_nonneg F hF) (row_nonneg G hG) (joint_nonneg F G bad hF hG hbad)
  · have hh := joint_mean (P:=P) F G (fun _ _=>1)
    simp only [joint_one,one_mul] at hh
    exact hmass.trans_eq hh.symm
  · rwa [single_mean]
  · rwa [single_mean]
  · rwa [joint_mean]
end GreenMidpointGridMean

namespace GreenMidpointGridMean
open Finset Real
open scoped BigOperators Classical
lemma loss_pow {ε:ℝ} (he:0 < ε) (h1:ε ≤ 1) {p:ℕ} (hp:8*log (64/ε) ≤ p*ε) :
    (1+3*ε/4)^p ≤ (ε/64)*(1+ε)^p := by
  have hr:log ((1+3*ε/4)/(1+ε)) ≤ -ε/8 := by
    have hh:=log_le_sub_one_of_pos (show 0 < (1+3*ε/4)/(1+ε) by positivity)
    have hq:(1+3*ε/4)/(1+ε) ≤ 1-ε/8 := (div_le_iff₀ (by positivity)).mpr (by nlinarith [mul_nonneg he.le (sub_nonneg.mpr h1)])
    linarith
  have hlog: log (((1+3*ε/4)/(1+ε))^p) ≤ log (ε/64) := by
    rw [log_pow,show ε/64=(64/ε)⁻¹ by field_simp,log_inv]
    nlinarith [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg p)]
  have hh:=(log_le_log_iff (by positivity) (by positivity)).mp hlog
  rw [div_pow,div_le_iff₀ (by positivity)] at hh
  exact hh
variable {U V Z P:Type*} [Fintype U] [Fintype V] [Fintype Z] [Fintype P] [Nonempty U] [Nonempty V] [Nonempty Z]
theorem asymmetric_gain (F:U→Z→ℝ) (G:V→Z→ℝ) {a b β ε:ℝ} (ha:0 < a) (hb:0 < b) (hβ:0 < β) (he:0 < ε) (h1:ε ≤ 1)
    (hp:8*log (64/ε) ≤ (Fintype.card P:ℝ)*ε)
    (hF:∀u z,0 ≤ F u z) (hG:∀v z,0 ≤ G v z) (hfm:∀u,mean (F u)=a*β) (hgm:∀v,mean (G v)=b*β)
    (hmass:((1+ε)*(a*b*β))^(Fintype.card P) ≤ mean (fun w:U×V=>(mean (fun z:Z=>F w.1 z*G w.2 z))^(Fintype.card P))) :
    let bad:=fun u v=>if mean (fun z:Z=>F u z*G v z) < (1+3*ε/4)*(a*b*β) then (1:ℝ) else 0
    ∃v:P→Z,a^(Fintype.card P)/4 ≤ row F v ∧ b^(Fintype.card P)/4 ≤ row G v ∧
      joint F G bad v ≤ (ε/16)*row F v*row G v := by
  let p:=Fintype.card P
  let t:=((1+ε)*(a*b*β))^p
  let bad:=fun u v=>if mean (fun z:Z=>F u z*G v z) < (1+3*ε/4)*(a*b*β) then (1:ℝ) else 0
  have ht:0 < t := by dsimp [t]; positivity
  have hbase:a*b*β ≤ (1+ε)*(a*b*β) := by nlinarith [mul_nonneg he.le (show 0 ≤ a*b*β by positivity)]
  have htlow: (a*b*β)^p ≤ t := pow_le_pow_left₀ (by positivity) hbase p
  apply asymmetric_fiber F G bad ht (by positivity) (by positivity) (by positivity) hF hG (fun u v=>by dsimp [bad]; split_ifs <;> norm_num) hmass
  · simp_rw [hgm]; simp [mean]
    dsimp [p] at htlow ⊢
    rw [mul_pow,mul_pow] at htlow
    rw [mul_pow]
    nlinarith
  · simp_rw [hfm]; simp [mean]
    dsimp [p] at htlow ⊢
    rw [mul_pow,mul_pow] at htlow
    rw [mul_pow]
    nlinarith
  · have hbound (w:U×V) : bad w.1 w.2*(mean (fun z:Z=>F w.1 z*G w.2 z))^p ≤ 
        (ε/64)*t := by
      have hm:0 ≤ mean (fun z:Z=>F w.1 z*G w.2 z) := by unfold mean; exact div_nonneg (sum_nonneg (fun z _=>mul_nonneg (hF _ _) (hG _ _))) (Nat.cast_nonneg _)
      dsimp [bad]
      split_ifs with h
      · rw [one_mul]
        apply (pow_le_pow_left₀ hm h.le p).trans
        have hh:=mul_le_mul_of_nonneg_right (loss_pow he h1 hp) (pow_nonneg (show 0 ≤ a*b*β by positivity) p)
        simpa [mul_pow,t,p,mul_assoc] using hh
      · simp; positivity
    have hh:=mean_mono hbound
    have hconst : mean (fun _ : U×V => (ε/64)*t) = (ε/64)*t := by simp [mean]
    rw [hconst] at hh
    exact hh.trans_eq (by ring)
end GreenMidpointGridMean

namespace GreenMidpointGridMean
open Finset
open scoped BigOperators Classical
variable {U V Z P : Type*} [Fintype U] [Fintype V] [Fintype P]
noncomputable def incidence (R : U → Z → Prop) (u : U) (z : Z) : ℝ := if R u z then 1 else 0
noncomputable def fiberSet (R : U → Z → Prop) (w : P → Z) := univ.filter (fun u => ∀ j, R u (w j))
lemma fiber_product (R : U → Z → Prop) (w : P → Z) (u : U) :
    (∏ j, incidence R u (w j)) = if u ∈ fiberSet R w then 1 else 0 := by
  classical
  by_cases h : ∀ j, R u (w j)
  · simp [incidence,fiberSet,h]
  · obtain ⟨j,hj⟩ := not_forall.mp h
    rw [Finset.prod_eq_zero (mem_univ j) (by simp [incidence,hj])]
    simp [fiberSet,h]
theorem row_card (R : U → Z → Prop) (w : P → Z) :
    row (incidence R) w = ((fiberSet R w).card:ℝ)/(Fintype.card U) := by
  classical
  simp [row,mean,fiber_product]
theorem joint_card (R : U → Z → Prop) (S : V → Z → Prop) (H : U → V → Prop) (w : P → Z) :
    joint (incidence R) (incidence S) (incidence H) w =
      (((fiberSet R w ×ˢ fiberSet S w).filter (fun q => H q.1 q.2)).card:ℝ) /
        (Fintype.card (U×V)) := by
  classical
  unfold joint mean
  congr 1
  simp_rw [fiber_product]
  let T := (fiberSet R w ×ˢ fiberSet S w).filter (fun q => H q.1 q.2)
  have he (q:U×V) : incidence H q.1 q.2 * (if q.1 ∈ fiberSet R w then 1 else 0) *
      (if q.2 ∈ fiberSet S w then 1 else 0) = if q ∈ T then 1 else 0 := by
    by_cases h : H q.1 q.2 <;> by_cases h₁ : q.1 ∈ fiberSet R w <;> by_cases h₂ : q.2 ∈ fiberSet S w <;> simp [incidence,T,h,h₁,h₂]
  simp_rw [he]
  simp [T]
  congr 1
  ext q
  simp [and_assoc]
end GreenMidpointGridMean

namespace GreenMidpointGridMean
open Finset
open scoped Classical BigOperators
variable {G U V : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
lemma translate_incidence_mean (A : Finset G) (x : G) :
    mean (incidence (fun a z => z+a ∈ A) x) = (A.card:ℝ)/Fintype.card G := by
  classical
  unfold mean incidence
  have h := Equiv.sum_comp (Equiv.addRight x) (fun z => if z ∈ A then (1:ℝ) else 0)
  congr 1
  calc
    _ = ∑ z : G, (if (Equiv.addRight x) z ∈ A then (1:ℝ) else 0) := by
      apply sum_congr rfl; intro z _; by_cases hh : z+x ∈ A <;> simp [hh]
    _ = _ := by simpa [Finset.sum_ite] using h
lemma translate_cross_mean (A B : Finset G) (u v : G) :
    mean (fun z => incidence (fun x y => y+x ∈ A) u z * incidence (fun x y => y+x ∈ B) v z) =
    (((B.filter (fun y => y+(u-v) ∈ A)).card:ℝ)/(Fintype.card G)) := by
  classical
  unfold mean
  let f := fun y : G => if y+(u-v) ∈ A ∧ y ∈ B then (1:ℝ) else 0
  have he (y:G) : incidence (fun x y => y+x ∈ A) u y * incidence (fun x y => y+x ∈ B) v y = f (y+v) := by
    have hh : y+v+(u-v) = y+u := by abel
    simp only [f,hh,incidence]
    split_ifs <;> simp_all
  simp_rw [he]
  have hh := Equiv.sum_comp (Equiv.addRight v) f
  change (∑ z, f ((Equiv.addRight v) z))/(Fintype.card G:ℝ) = _
  rw [hh]
  simp [f]
  have hset : univ.filter (fun y : G => y+(u-v) ∈ A ∧ y ∈ B) = B.filter (fun y => y+(u-v) ∈ A) := by
    ext y; simp [and_comm]
  rw [hset]
end GreenMidpointGridMean

namespace GreenMidpointGridMean
open Finset Real
open scoped Classical BigOperators
variable {U V Z P : Type*} [Fintype U] [Fintype V] [Fintype Z] [Fintype P]
variable [Nonempty U] [Nonempty V] [Nonempty Z]
theorem fiber_rectangle (R : U → Z → Prop) (S : V → Z → Prop) {a b β ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hβ : 0 < β) (he : 0 < ε) (h1 : ε ≤ 1)
    (hp : 8*log (64/ε) ≤ (Fintype.card P:ℝ)*ε)
    (hr : ∀u, mean (incidence R u) = a*β) (hs : ∀v, mean (incidence S v) = b*β)
    (hm : ((1+ε)*(a*b*β))^(Fintype.card P) ≤ mean (fun w:U×V =>
      (mean (fun z : Z => incidence R w.1 z * incidence S w.2 z))^(Fintype.card P))) :
    ∃ X : Finset U, ∃ Y : Finset V,
      a^(Fintype.card P)/4*Fintype.card U ≤ X.card ∧
      b^(Fintype.card P)/4*Fintype.card V ≤ Y.card ∧
      (((X ×ˢ Y).filter (fun w => mean (fun z => incidence R w.1 z * incidence S w.2 z)
        < (1+3*ε/4)*(a*b*β))).card:ℝ) ≤ (ε/16)*X.card*Y.card := by
  classical
  let H := fun (u:U) (v:V) => mean (fun z => incidence R u z * incidence S v z) < (1+3*ε/4)*(a*b*β)
  obtain ⟨w,hx,hy,hbad⟩ := asymmetric_gain (incidence R) (incidence S) ha hb hβ he h1 hp
    (fun u z => by simp [incidence]; split_ifs <;> norm_num)
    (fun v z => by simp [incidence]; split_ifs <;> norm_num) hr hs hm
  change joint (incidence R) (incidence S) (incidence H) w ≤ _ at hbad
  rw [joint_card,row_card,row_card] at hbad
  rw [row_card] at hx hy
  have hu : (0:ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  have hv : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  refine ⟨fiberSet R w,fiberSet S w,(le_div_iff₀ hu).mp hx,(le_div_iff₀ hv).mp hy,?_⟩
  rw [Fintype.card_prod,Nat.cast_mul] at hbad
  have hh := (div_le_iff₀ (mul_pos hu hv)).mp hbad
  dsimp [H] at hh
  convert hh using 1 <;> first | field_simp | congr 2
end GreenMidpointGridMean

namespace GreenMidpointGridMean
open Finset Real
open scoped Classical BigOperators
variable {U V G P : Type*} [Fintype U] [Fintype V] [Fintype G] [Fintype P]
variable [Nonempty U] [Nonempty V] [AddCommGroup G] [DecidableEq G]
noncomputable def edgeMean (A B : Finset G) (x:G) :=
  (((B.filter (fun y => y+x ∈ A)).card:ℝ)/(Fintype.card G))
theorem translate_rectangle (A B : Finset G) (u : U → G) (v : V → G) {a b β ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hβ : 0 < β) (he : 0 < ε) (h1 : ε ≤ 1)
    (hp : 8*log (64/ε) ≤ (Fintype.card P:ℝ)*ε)
    (hA : (A.card:ℝ)/Fintype.card G=a*β) (hB : (B.card:ℝ)/Fintype.card G=b*β)
    (hm : ((1+ε)*(a*b*β))^(Fintype.card P) ≤ mean (fun w:U×V =>
      (edgeMean A B (u w.1-v w.2))^(Fintype.card P))) :
    ∃ X : Finset U, ∃ Y : Finset V,
      a^(Fintype.card P)/4*Fintype.card U ≤ X.card ∧
      b^(Fintype.card P)/4*Fintype.card V ≤ Y.card ∧
      (((X ×ˢ Y).filter (fun w => edgeMean A B (u w.1-v w.2)
        < (1+3*ε/4)*(a*b*β))).card:ℝ) ≤ (ε/16)*X.card*Y.card := by
  classical
  let R := fun i z => z+u i ∈ A
  let S := fun i z => z+v i ∈ B
  have hr (i:U) : mean (incidence R i) = a*β := (translate_incidence_mean A (u i)).trans hA
  have hs (j:V) : mean (incidence S j) = b*β := (translate_incidence_mean B (v j)).trans hB
  have hh (i:U) (j:V) : mean (fun z=>incidence R i z * incidence S j z) = edgeMean A B (u i-v j) :=
    translate_cross_mean A B (u i) (v j)
  obtain ⟨X,Y,hx,hy,hz⟩ := fiber_rectangle R S ha hb hβ he h1 hp hr hs (by simpa only [hh] using hm)
  exact ⟨X,Y,hx,hy,by simpa only [hh] using hz⟩
end GreenMidpointGridMean

namespace GreenMidpointCentered
open Finset Real GreenMidpointGridMean
open scoped Classical BigOperators
variable {G U V : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype U] [Fintype V]
variable [Nonempty U] [Nonempty V]
theorem edge_as_raw (A T B : Finset G) {a t β : ℝ} (ha : 0 < a) (ht : 0 < t) (hB : B.Nonempty)
    (hβ : (B.card:ℝ)/Fintype.card G=β) (z:G) :
    edgeMean A T z = (a*t*β)*raw A T B a t z := by
  have hb : (B.card:ℝ) ≠ 0 := by exact_mod_cast hB.card_pos.ne'
  have hn : (Fintype.card G:ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G).ne'
  unfold edgeMean raw
  rw [ov_filter,←hβ]
  have he (y:G) : y+z=z+y := add_comm _ _
  simp_rw [he]
  field_simp
theorem raw_rectangle (A T B : Finset G) (u:U→G) (v:V→G) {a t β ε : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hb : B.Nonempty) (hβ : (B.card:ℝ)/Fintype.card G=β)
    (hA : (A.card:ℝ)=a*B.card) (hT : (T.card:ℝ)=t*B.card) (he : 0 < ε) (h1 : ε ≤ 1)
    {p:ℕ} (hp : 8*log (64/ε) ≤ (p:ℝ)*ε)
    (hm : (1+ε)^p ≤ mean (fun w:U×V => raw A T B a t (u w.1-v w.2)^p)) :
    ∃ X : Finset U, ∃ Y : Finset V,
      a^p/4*Fintype.card U ≤ X.card ∧ t^p/4*Fintype.card V ≤ Y.card ∧
      (((X ×ˢ Y).filter (fun w => raw A T B a t (u w.1-v w.2) < 1+3*ε/4)).card:ℝ) ≤ 
        (ε/16)*X.card*Y.card := by
  classical
  have hβpos : 0 < β := by rw [←hβ]; exact div_pos (by exact_mod_cast hb.card_pos) (by exact_mod_cast Fintype.card_pos)
  have hscale : 0 < a*t*β := by positivity
  have hAr : (A.card:ℝ)/Fintype.card G=a*β := by rw [hA,←hβ]; ring
  have hTr : (T.card:ℝ)/Fintype.card G=t*β := by rw [hT,←hβ]; ring
  have heq := edge_as_raw A T B ha ht hb hβ
  have hm' : ((1+ε)*(a*t*β))^p ≤ mean (fun w:U×V => edgeMean A T (u w.1-v w.2)^p) := by
    simp_rw [heq,mul_pow]
    rw [fiber_scale]
    simpa only [mul_pow,mul_comm] using mul_le_mul_of_nonneg_left hm (pow_nonneg hscale.le p)
  obtain ⟨X,Y,hx,hy,hbad⟩ := translate_rectangle (P:=Fin p) A T u v ha ht hβpos he h1
    (by simpa using hp) hAr hTr (by simpa using hm')
  refine ⟨X,Y,by simpa using hx,by simpa using hy,?_⟩
  have hh (w:U×V) : edgeMean A T (u w.1-v w.2) < (1+3*ε/4)*(a*t*β) ↔
      raw A T B a t (u w.1-v w.2) < 1+3*ε/4 := by rw [heq,mul_comm (1+3*ε/4)]; exact mul_lt_mul_iff_of_pos_left hscale
  simpa only [hh] using hbad
end GreenMidpointCentered

namespace GreenMidpointOrdered
open GreenMidpointGridMean Finset
open scoped BigOperators Classical
variable {G:Type*} [AddCommGroup G] [DecidableEq G]
noncomputable def liftSet (A:Finset G) (S:Finset (↥A)) := S.map (Function.Embedding.subtype (· ∈ A))
omit [AddCommGroup G] [DecidableEq G] in
lemma liftSet_card (A:Finset G) (S:Finset (↥A)) : (liftSet A S).card=S.card := card_map _
omit [AddCommGroup G] [DecidableEq G] in
lemma liftSet_sub (A:Finset G) (S:Finset (↥A)) : liftSet A S ⊆ A := by
  intro z hz
  obtain ⟨a,_,rfl⟩:=mem_map.mp hz
  exact a.2
end GreenMidpointOrdered

namespace GreenMidpointCentered
open Finset Real GreenMidpointGridMean GreenMidpointOrdered
open scoped Classical BigOperators
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
lemma filter_product_count {U V : Type*} (S : Finset U) (T : Finset V) (h : U→V→Prop) :
    (((S×ˢT).filter (fun w=>h w.1 w.2)).card:ℝ) =
      ∑ i ∈ S,∑ j ∈ T, if h i j then (1:ℝ) else 0 := by
  classical
  calc
    _ = ∑ w ∈ S×ˢT, (if h w.1 w.2 then (1:ℝ) else 0) := by simp
    _ = _ := Finset.sum_product ..
theorem ambient_rectangle (A T B X Y : Finset G) (hx : X.Nonempty) (hy : Y.Nonempty) (x:G) {a t β ε : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hb : B.Nonempty) (hβ : (B.card:ℝ)/Fintype.card G=β)
    (hA : (A.card:ℝ)=a*B.card) (hT : (T.card:ℝ)=t*B.card) (he : 0 < ε) (h1 : ε ≤ 1)
    {p:ℕ} (hp : 8*log (64/ε) ≤ (p:ℝ)*ε)
    (hm : (1+ε)^p ≤ mean (fun w : (↥X)×(↥Y) => raw A T B a t (x+(w.1:G)-(w.2:G))^p)) :
    ∃ S ⊆ X, ∃ U ⊆ Y, a^p/4*X.card ≤ S.card ∧ t^p/4*Y.card ≤ U.card ∧
      (∑ i ∈ S,∑ j ∈ U, if raw A T B a t (x+i-j) < 1+3*ε/4 then (1:ℝ) else 0) ≤ (ε/16)*S.card*U.card := by
  classical
  let : Nonempty (↥X) := hx.to_subtype
  let : Nonempty (↥Y) := hy.to_subtype
  obtain ⟨S,U,hs,hu,hbad⟩ := raw_rectangle A T B (fun i : ↥X => x+i.1) (fun j : ↥Y => j.1)
    ha ht hb hβ hA hT he h1 hp hm
  refine ⟨liftSet X S,liftSet_sub _ _,liftSet Y U,liftSet_sub _ _,?_,?_,?_⟩
  · simpa only [liftSet_card,Fintype.card_coe] using hs
  · simpa only [liftSet_card,Fintype.card_coe] using hu
  have hnum := filter_product_count S U (fun i j => raw A T B a t (x+i.1-j.1) < 1+3*ε/4)
  have hh := hnum.ge.trans hbad
  simp only [liftSet,card_map,Finset.sum_map,Function.Embedding.subtype_apply]
  apply le_trans _ hh
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  split_ifs with h
  · exact if_pos (by exact h)
  · exact if_neg (by exact h)
end GreenMidpointCentered

namespace GreenMidpointGridMean
open Finset
open scoped Classical BigOperators
variable {U V G : Type*} [Fintype U] [Fintype V] [Nonempty U] [Nonempty V] [AddCommGroup G]
theorem fix_outer_weak (f : G→ℝ) (u : U→G) (v : V→G) {b : ℝ}
    (h : b ≤ mean (fun w : (U×V)×(U×V) => f ((u w.1.1+v w.1.2)-(u w.2.1+v w.2.2)))) :
    ∃ a : U, ∃ d : V, b ≤ mean (fun w : V×U => f ((u a+v w.1)-(u w.2+v d))) := by
  let e : ((U×V)×(U×V)) ≃ ((U×V)×(V×U)) :=
    ⟨fun w => ((w.1.1,w.2.2),(w.1.2,w.2.1)),fun w => ((w.1.1,w.2.1),(w.2.2,w.1.2)),fun _=>rfl,fun _=>rfl⟩
  let g := fun (a:U×V) (w:V×U) => f ((u a.1+v w.1)-(u w.2+v a.2))
  have hh := mean_equiv e (fun w : (U×V)×(V×U) => g w.1 w.2)
  have hv : b ≤ mean (fun a : U×V => mean (g a)) :=
    h.trans_eq (hh.trans (mean_product_nested g))
  obtain ⟨a,_,ha⟩ := (univ : Finset (U×V)).exists_max_image (fun a=>mean (g a)) univ_nonempty
  have hu := mean_mono (fun z : U×V => ha z (mem_univ _))
  have he : mean (fun _ : U×V => mean (g a)) = mean (g a) := by simp [mean]
  exact ⟨a.1,a.2,hv.trans (hu.trans_eq he)⟩
end GreenMidpointGridMean

namespace GreenMidpointCentered
open Finset Real GreenMidpointGridMean
open scoped Classical BigOperators
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
theorem extract_weak (A T B X Y : Finset G) (hx : X.Nonempty) (hy : Y.Nonempty) (x : G)
    {a t β ε:ℝ} (ha:0 < a) (ht:0 < t) (hb:B.Nonempty) (hβ:(B.card:ℝ)/Fintype.card G=β)
    (hA:(A.card:ℝ)=a*B.card) (hT:(T.card:ℝ)=t*B.card) (he:0 < ε) (h1:ε ≤ 1)
    {p:ℕ} (hp : 8*log (64/ε) ≤ (p:ℝ)*ε)
    (hm : (1+ε)^p ≤ mean (fun w : ((↥Y)×(↥X))×((↥Y)×(↥X)) =>
      raw A T B a t (x+((w.1.1:G)+w.1.2)-((w.2.1:G)+w.2.2))^p)) :
    ∃ z : G, ∃ S ⊆ X, ∃ U ⊆ Y, a^p/4*X.card ≤ S.card ∧ t^p/4*Y.card ≤ U.card ∧
      (∑ i ∈ S,∑ j ∈ U, if raw A T B a t (z+i-j) < 1+3*ε/4 then (1:ℝ) else 0) ≤ (ε/16)*S.card*U.card := by
  classical
  let : Nonempty (↥X) := hx.to_subtype
  let : Nonempty (↥Y) := hy.to_subtype
  have h := fix_outer_weak (fun q:G=>raw A T B a t (x+q)^p) (fun u:↥Y=>u.1) (fun v:↥X=>v.1)
    (by simpa only [←add_sub_assoc] using hm)
  obtain ⟨y,v,hv⟩ := h
  let z := x+y.1-v.1
  have heq (w:(↥X)×(↥Y)) : x+((y.1+w.1.1)-(w.2.1+v.1)) = z+w.1.1-w.2.1 := by dsimp [z]; abel
  refine ⟨z,ambient_rectangle A T B X Y hx hy z ha ht hb hβ hA hT he h1 hp ?_⟩
  simpa only [heq] using hv
end GreenMidpointCentered

namespace GreenMidpointGridMean
open Finset Real
open scoped BigOperators Classical
variable {X : Type*} [Fintype X] [Nonempty X]
lemma power_perturb (f g : X → ℝ) {b δ : ℝ} (hb : 0 < b) (hδ : 0 ≤ δ)
    (hg : ∀ x, 0 ≤ g x) (h : ∀ x, |f x| ≤ g x + δ) (q : ℕ) :
    mean (fun x => |f x|^q) ≤ (1+δ/b)^q * mean (fun x => (g x)^q) + (b+δ)^q := by
  have he (x : X) : |f x|^q ≤ (1+δ/b)^q * (g x)^q + (b+δ)^q := by
    by_cases hh : b ≤ g x
    · have hd := mul_le_mul_of_nonneg_left hh (div_nonneg hδ hb.le)
      have hh' : |f x| ≤ (1+δ/b)*g x := by
        rw [div_mul_cancel₀ _ hb.ne'] at hd
        linarith [h x]
      have hv := pow_le_pow_left₀ (abs_nonneg _) hh' q
      rw [mul_pow] at hv
      exact hv.trans
        (le_add_of_nonneg_right (by positivity))
    · exact (pow_le_pow_left₀ (abs_nonneg _) ((h x).trans (by linarith)) q).trans
        (le_add_of_nonneg_left (mul_nonneg (by positivity) (pow_nonneg (hg x) q)))
  have hh := mean_mono he
  unfold mean at hh ⊢
  have hc : (Fintype.card X:ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card X).ne'
  simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul,add_div,mul_div_assoc,
    mul_div_cancel_left₀ _ hc] at hh
  convert hh using 1
end GreenMidpointGridMean

namespace GreenMidpointGridMean
open Real Finset
open scoped BigOperators Classical
variable {X : Type*} [Fintype X] [Nonempty X]
theorem perturb_survives (f g : X → ℝ) {η δ : ℝ} (hη : 0 < η) (h1 : η ≤ 1)
    (hδ : 0 ≤ δ) (hsmall : δ ≤ η/8) (hg : ∀x,0 ≤ g x)
    (h : ∀ x, |f x| ≤ g x+δ) {q : ℕ} (hq : 8 ≤ q*η)
    (hm : (1+η)^q ≤ mean (fun x => |f x|^q)) :
    (1+η/4)^q ≤ mean (fun x => g x^q) := by
  have htop : (1+δ/(1/2))*(1+η/4) ≤ 1+3*η/4 := by
    nlinarith [mul_le_mul_of_nonneg_right hsmall hη.le,mul_nonneg hη.le (sub_nonneg.mpr h1)]
  have hgap : (1+3*η/4)*(1+η/8) ≤ 1+η := by
    nlinarith [mul_nonneg hη.le (sub_nonneg.mpr h1)]
  have htwo : 2 ≤ (1+η/8)^q := by
    have hh := one_add_mul_le_pow (show -(2:ℝ) ≤ η/8 by linarith) q
    nlinarith
  have hratio := pow_le_pow_left₀ (by positivity) hgap q
  rw [mul_pow] at hratio
  have hhalf := (mul_le_mul_of_nonneg_left htwo (by positivity : 0 ≤ (1+3*η/4)^q)).trans hratio
  have hb := power_perturb f g (by norm_num : 0 < (1/2:ℝ)) hδ hg h q
  by_contra! hh
  have hu := mul_lt_mul_of_pos_left hh (show 0 < (1+δ/(1/2))^q by positivity)
  rw [←mul_pow] at hu
  have hmono := pow_le_pow_left₀ (by positivity) htop q
  have hcost := pow_le_pow_left₀ (by positivity : 0 ≤ 1/2+δ) (by linarith : 1/2+δ ≤ 1+3*η/4) q
  linarith
end GreenMidpointGridMean

namespace GreenMidpointCentered
open Finset GreenMidpointGridMean
open scoped Classical BigOperators
variable {G Ω : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype Ω] [Nonempty Ω]
theorem centered_to_raw (D B : Finset G) (a : ℝ) (v : Ω→G) {η δ : ℝ}
    (hη : 0 < η) (h1 : η ≤ 1) (hδ : 0 ≤ δ) (hsmall : δ ≤ η/8)
    (hclose : ∀ u v' : Ω, |cov D D B a a (v u-v v')-(raw D D B a a (v u-v v')-1)| ≤ δ)
    {q : ℕ} (hq : 8 ≤ q*η)
    (hm : (1+η)^q ≤ mean (fun w : Ω×Ω => (1+cov D D B a a (v w.1-v w.2))^q)) :
    (1+η/4)^q ≤ mean (fun w : Ω×Ω => (raw D D B a a (v w.1-v w.2))^q) := by
  let f := fun w : Ω×Ω => 1+cov D D B a a (v w.1-v w.2)
  let g := fun w : Ω×Ω => raw D D B a a (v w.1-v w.2)
  have hgn (w : Ω×Ω) : 0 ≤ g w := by
    dsimp [g,raw]
    rw [ov_filter]
    exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_self_nonneg a) (Nat.cast_nonneg _))
  refine perturb_survives f g hη h1 hδ hsmall hgn ?_ hq ?_
  · intro w
    have hh := abs_le.mp (hclose w.1 w.2)
    have hz := hgn w
    change |1+_| ≤ _+δ
    apply abs_le.mpr
    dsimp [g] at hz ⊢
    constructor <;> linarith
  · apply hm.trans
    apply mean_mono
    intro w
    exact (le_abs_self _).trans_eq (abs_pow _ q)
end GreenMidpointCentered

namespace GreenMidpointCentered
open Finset Real GreenMidpointGridMean
open scoped Classical BigOperators
variable {G Ω : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype Ω] [Nonempty Ω]
theorem auto_boost (A B : Finset G) (a : ℝ) (v : Ω→G) {η δ : ℝ} (hη : 0 < η) (h1 : η ≤ 1)
    (hδ : 0 ≤ δ) (hsmall : δ ≤ η/64) {p : ℕ} (hp : 64 ≤ p*η)
    (hclose : ∀ i j : Ω, |cov A A B a a (v i-v j)-(raw A A B a a (v i-v j)-1)| ≤ δ)
    (hm : η^p ≤ mean (fun w : Ω×Ω => cov A A B a a (v w.1-v w.2)^p)) :
    ∃ k : ℕ, 1 ≤ k ∧ (k:ℝ) ≤ 5/η ∧
      (1+η/32)^(k*p) ≤ mean (fun w : Ω×Ω => raw A A B a a (v w.1-v w.2)^(k*p)) := by
  obtain ⟨k,hk,hu,h⟩ := cov_boost A B a v hη h1 p hm
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hq : 8 ≤ ((k*p:ℕ):ℝ)*(η/8) := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hk' (by positivity : 0 ≤ p*η)]
  have hh := centered_to_raw A B a v (by positivity : 0 < η/8) (by linarith) hδ (by linarith) hclose hq h
  exact ⟨k,hk,hu,by simpa only [show η/8/4=η/32 by ring] using hh⟩
end GreenMidpointCentered

namespace GreenMidpointCentered
open Finset Real GreenMidpointGridMean
open scoped Classical BigOperators
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
theorem boost_extract (A B X Y : Finset G) (hx:X.Nonempty) (hy:Y.Nonempty) {a η δ:ℝ}
    (ha:0 < a) (hb:B.Nonempty) (hA:(A.card:ℝ)=a*B.card) (hη:0 < η) (h1:η ≤ 1) (hδ:0 ≤ δ) (hd:δ ≤ η/64)
    {p:ℕ} (hp:64 ≤ p*η) (hlog:8*log (64/(η/32)) ≤ p*(η/32))
    (hclose:∀ (i j : (↥Y)×(↥X)), let z := ((i.1:G)+i.2)-((j.1:G)+j.2)
      |cov A A B a a z-(raw A A B a a z-1)| ≤ δ)
    (hm:η^p ≤ mean (fun w : ((↥Y)×(↥X))×((↥Y)×(↥X)) =>
      cov A A B a a (((w.1.1:G)+w.1.2)-((w.2.1:G)+w.2.2))^p)) :
    ∃ q:ℕ, (q:ℝ) ≤ 5/η*p ∧ ∃ z:G, ∃ S ⊆ X, ∃ U ⊆ Y,
      a^q/4*X.card ≤ S.card ∧ a^q/4*Y.card ≤ U.card ∧
      (∑ i ∈ S,∑ j ∈ U, if raw A A B a a (z+i-j) < 1+3*(η/32)/4 then (1:ℝ) else 0) ≤ ((η/32)/16)*S.card*U.card := by
  classical
  let : Nonempty (↥X) := hx.to_subtype
  let : Nonempty (↥Y) := hy.to_subtype
  let v := fun w : (↥Y)×(↥X) => (w.1:G)+w.2
  obtain ⟨k,hk,hu,h⟩ := auto_boost A B a v hη h1 hδ hd hp hclose hm
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hq : 8*log (64/(η/32)) ≤ ((k*p:ℕ):ℝ)*(η/32) := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hk' (by positivity : 0 ≤ p*(η/32))]
  refine ⟨k*p,by simpa using mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg p),?_⟩
  apply extract_weak A A B X Y hx hy 0 ha ha hb rfl hA hA (by positivity) (by linarith) hq
  simpa only [zero_add,v] using h
end GreenMidpointCentered
namespace GreenMidpointBohr
open Finset Real
open scoped BigOperators Classical
variable {N:ℕ} [NeZero N]
theorem select_pair (F:Finset (ZMod N)) (hf:F.Nonempty) {r:ℝ} (hr:0 < r) :
    ∃ R s : ℝ, 0 < R ∧ 0 < s ∧ s ≤ R ∧ regular F R ∧ regular F s ∧
      r/(4000000*(F.card:ℝ)^2) ≤ s ∧ R ≤ r/(1000*F.card) ∧
      ∀ (x:box F s) (y:box F R), (x:ZMod N)+y ∈ box F ((100*(F.card:ℝ))⁻¹*r/2) := by
  have hd : (0:ℝ) < F.card := by exact_mod_cast hf.card_pos
  have hd1 : (1:ℝ) ≤ F.card := by exact_mod_cast hf.card_pos
  obtain ⟨R,hRL,hRU,hreg⟩ := regular_dilate F hf (show 0 < r/(1000*F.card) by positivity)
  have hR : 0 < R := lt_of_lt_of_le (by positivity) hRL
  obtain ⟨s,hsL,hsU,hsreg⟩ := regular_dilate F hf (show 0 < R/(1000*F.card) by positivity)
  have hs : 0 < s := lt_of_lt_of_le (by positivity) hsL
  have hdK : 1 ≤ 1000*(F.card:ℝ) := by linarith
  have hsR : s ≤ R := hsU.trans (div_le_self hR.le hdK)
  refine ⟨R,s,hR,hs,hsR,hreg,hsreg,?_,hRU,?_⟩
  · have hR' : r ≤ 2*R*(1000*F.card) := (div_le_iff₀ (by positivity)).mp (by linarith only [hRL])
    have hs' : R ≤ 2*s*(1000*F.card) := (div_le_iff₀ (by positivity)).mp (by linarith only [hsL])
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [hR',mul_le_mul_of_nonneg_right hs' hd.le]
  · intro x y
    apply box_mono F _ (box_add x.property y.property)
    have hh := (le_div_iff₀ (by positivity)).mp hRU
    have h := mul_le_mul_of_nonneg_right hsR hd.le
    rw [show (100*(F.card:ℝ))⁻¹*r/2=r/(200*F.card) by ring]
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [hh,h,mul_nonneg hR.le hd.le]
end GreenMidpointBohr
namespace GreenMidpointCosts
open Real
theorem moment_parameter {η L : ℝ} (hη:0 < η) (h1:η ≤ 1) (hL:0 ≤ L) :
    ∃ p:ℕ, Even p ∧ 4 ≤ p ∧ L ≤ p*log 2 ∧ 64 ≤ p*(η/4) ∧
      8*log (64/(η/128)) ≤ p*(η/128) ∧
      (p:ℝ) ≤ 4*L+4096*log (8192/η)/η+6 := by
  let c := 2*L+1024*log (8192/η)/η+2
  have hn : 1 ≤ log (8192/η) := by
    have h2 := Real.log_two_gt_d9
    have h := log_le_log (by norm_num : 0 < (4:ℝ)) (show 4 ≤ 8192/η from (le_div_iff₀ hη).mpr (by linarith))
    rw [show (4:ℝ)=2^2 by norm_num,log_pow] at h
    norm_num at h; linarith
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let n := ⌈c⌉₊
  have hlo : c ≤ n := Nat.le_ceil _
  have hup : (n:ℝ) < c+1 := Nat.ceil_lt_add_one hc
  have hratio : 1 ≤ log (8192/η)/η := (le_div_iff₀ hη).mpr (by linarith)
  have hnc : 1024*log (8192/η)/η ≤ n := by dsimp [c] at hlo; linarith
  have hn' := (div_le_iff₀ hη).mp hnc
  refine ⟨2*n,⟨n,by omega⟩,?_,?_,?_,?_,?_⟩
  · have h : (2:ℝ) ≤ n := by dsimp [c] at hlo; linarith [div_nonneg (show 0 ≤ 1024*log (8192/η) by positivity) hη.le]
    exact_mod_cast (show 4 ≤ 2*(n:ℝ) by linarith)
  · push_cast
    have hh : 1/2 ≤ log (2:ℝ) := by linarith [Real.log_two_gt_d9]
    have h := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg n)
    dsimp [c] at hlo
    linarith [div_nonneg (show 0 ≤ 1024*log (8192/η) by positivity) hη.le]
  · push_cast; linarith
  · rw [show 64/(η/128)=8192/η by ring]
    push_cast; linarith
  · push_cast; dsimp [c] at hup
    rw [mul_div_assoc] at hup ⊢
    linarith [div_nonneg (show 0 ≤ log (8192/η) by linarith) hη.le]
end GreenMidpointCosts
namespace GreenMidpointCosts
open Real
theorem up_parameter {L η : ℝ} (hL:0 ≤ L) (hη:0 < η) (h1:η ≤ 1) :
    ∃p:ℕ, Even p ∧ 4 ≤ p ∧ 4*L ≤ p*η ∧ 32 ≤ p*η ∧
      8*log (64/(η/8)) ≤ p*(η/8) ∧
      (p:ℝ) ≤ 16*L/η+4096*log (8192/η)/η+6 := by
  have hl := log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))
  obtain ⟨p,he,hp,hS,hm,ht,hu⟩ := moment_parameter hη h1 (by positivity : 0 ≤ 4*L/η)
  have hs := hS.trans (by nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg p)] : (p:ℝ)*log 2 ≤ p)
  have hcompare : 64/(η/8) ≤ 64/(η/128) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have ht' := log_le_log (by positivity) hcompare
  refine ⟨p,he,hp,(div_le_iff₀ hη).mp hs,by linarith,?_,?_⟩
  · nlinarith [mul_nonneg (Nat.cast_nonneg p) hη.le]
  · convert hu using 1; ring
end GreenMidpointCosts
namespace GreenMidpointBohr
open Finset Real GreenMidpointCentered GreenMidpointGridMean GreenMidpointCosts
open scoped Classical BigOperators
variable {N:ℕ} [NeZero N]
theorem up_packet (F:Finset (ZMod N)) (hf:F.Nonempty) {r η L a v:ℝ} (hr:0 < r) (hreg:regular F r)
    (A V B S : Finset (ZMod N)) (hS:S ⊆ box F r) (hs:S.Nonempty) (hb:B.Nonempty)
    (ha:0 < a) (hv:0 < v) (hA:(A.card:ℝ)=a*B.card) (hV:(V.card:ℝ)=v*B.card) (hη:0 < η) (h1:η ≤ 1)
    (hgap:(1+η)*a ≤ pairDensity S V A) (hL:0 ≤ L) (hlog:log (((box F r).card:ℝ)/S.card) ≤ L) :
    ∃ R s:ℝ, 0 < R ∧ 0 < s ∧ s ≤ R ∧ regular F R ∧ regular F s ∧
      r/(4000000*(F.card:ℝ)^2) ≤ s ∧ R ≤ r/(1000*F.card) ∧
      ∃ p:ℕ, (p:ℝ) ≤ 16*L/η+4096*log (8192/η)/η+6 ∧
      ∃ z:ZMod N,∃ X ⊆ box F R,∃ Y ⊆ box F s,
        a^p/4*(box F R).card ≤ X.card ∧ v^p/4*(box F s).card ≤ Y.card ∧
        (∑ i ∈ X,∑ j ∈ Y, if raw A V B a v (z+i-j) < 1+3*(η/8)/4 then (1:ℝ) else 0) ≤ ((η/8)/16)*X.card*Y.card := by
  obtain ⟨R,s,hR,hs',hsR,hRR,hrs,hfloor,hcap,hsum⟩ := select_pair F hf hr
  obtain ⟨p,he,hp,hlocal,hlarge,hcost,hup⟩ := up_parameter hL hη h1
  refine ⟨R,s,hR,hs',hsR,hRR,hrs,hfloor,hcap,p,hup,?_⟩
  let X := box F R
  let Y := box F s
  have hnX : X.Nonempty := card_pos.mp (box_pos F hR.le)
  have hnY : Y.Nonempty := card_pos.mp (box_pos F hs'.le)
  let : Nonempty (↥X) := hnX.to_subtype
  let : Nonempty (↥Y) := hnY.to_subtype
  let w := fun i : (↥Y)×(↥X) => (i.1:ZMod N)+i.2
  let e := (100*(F.card:ℝ))⁻¹
  have hd : (0:ℝ) < F.card := by exact_mod_cast hf.card_pos
  have hc : 100*(F.card:ℝ)*e ≤ 1 := by dsimp [e]; rw [mul_inv_cancel₀ (by positivity)]
  obtain ⟨x,_,hh⟩ := detect_up_cross F hr (show 0 ≤ e by dsimp [e]; positivity) le_rfl hc hreg A V B S hS hs hb ha hv
    hV.symm hη h1 hgap w (fun i => hsum i.1 i.2) (by omega : 0 < p) he (by linarith) hlarge
  apply extract_weak A V B X Y hnX hnY x ha hv hb rfl hA hV (by positivity) (by linarith) hcost
  simpa only [w,←add_sub_assoc] using hh.le
end GreenMidpointBohr
namespace GreenMidpointBohr
open Finset GreenMidpointCentered
open scoped BigOperators Classical
variable {N : ℕ} [NeZero N]
theorem regular_overlap (F : Finset (ZMod N)) {r e : ℝ} (hr : 0 < r) (he : 0 ≤ e)
    (hsmall : e ≤ (100*(F.card:ℝ))⁻¹) (hreg : regular F r) {z : ZMod N} (hz : z ∈ box F (e*r)) :
    (1-100*(F.card:ℝ)*e)*(box F r).card ≤ ov (box F r) (box F r) z := by
  have hh := (hreg (-e) (by simpa [abs_neg,abs_of_nonneg he] using hsmall)).1
  rw [abs_neg,abs_of_nonneg he] at hh
  rw [ov_filter]
  apply hh.trans
  exact_mod_cast card_le_card (show box F ((1+ -e)*r) ⊆ (box F r).filter (fun y => z+y ∈ box F r) by
    intro y hy
    refine mem_filter.mpr ⟨box_mono F (by nlinarith [mul_nonneg he hr.le]) hy,?_⟩
    have h := box_add hz hy
    rwa [show e*r+(1+ -e)*r=r by ring] at h)
end GreenMidpointBohr
namespace GreenMidpointBohr
open Finset GreenMidpointCentered
open scoped Classical BigOperators
variable {N : ℕ} [NeZero N]
theorem bohr_center_error (F : Finset (ZMod N)) {r e a t δ : ℝ} (hr : 0 < r) (he : 0 ≤ e)
    (hsmall : e ≤ (100*(F.card:ℝ))⁻¹) (hreg : regular F r)
    (D T : Finset (ZMod N)) (hd : D ⊆ box F r) (ht : T ⊆ box F r)
    (ha : 0 < a) (ht' : 0 < t) (had : a*(box F r).card=D.card) (hat : t*(box F r).card=T.card)
    (hl : 100*(F.card:ℝ)*e ≤ δ)
    (hu : 100*(F.card:ℝ)*e/a+100*(F.card:ℝ)*e/t ≤ δ)
    {z : ZMod N} (hz : z ∈ box F (e*r)) :
    |cov D T (box F r) a t z - (ov D T z/(a*t*((box F r).card:ℝ))-1)| ≤ δ := by
  have hh := center_error D T (box F r) hd ht (card_pos.mp (box_pos F hr.le))
    ha ht' had hat z (regular_overlap F hr he hsmall hreg hz)
  exact abs_le.mpr ⟨(neg_le_neg hl).trans hh.1, hh.2.trans hu⟩
end GreenMidpointBohr
namespace GreenMidpointBohr
open Finset Real GreenMidpointCentered
open scoped Classical BigOperators
variable {N:ℕ} [NeZero N]
theorem local_tolerance (F:Finset (ZMod N)) (hf:F.Nonempty) {R r a t η : ℝ}
    (hR:0 < R) (hr:0 ≤ r) (ha:0 < a) (ht:0 < t) (hη:0 < η) (hη1:η ≤ 1) (ha1:a ≤ 1)
    (hs : r ≤ η*(min a t)*R/(100000*(F.card:ℝ))) (hreg:regular F R)
    (A T : Finset (ZMod N)) (hA:A ⊆ box F R) (hT:T ⊆ box F R)
    (hada:a*(box F R).card=A.card) (hadt:t*(box F R).card=T.card) :
    ∀ z ∈ box F r, |cov A T (box F R) a t z-
      (ov A T z/(a*t*((box F R).card:ℝ))-1)| ≤ η/256 := by
  have hd : (0:ℝ) < F.card := by exact_mod_cast hf.card_pos
  have hd' : (0:ℝ) < 100000*F.card := by positivity
  have h := (le_div_iff₀ hd').mp hs
  let e := r/R
  have he : 0 ≤ e := div_nonneg hr hR.le
  have hE : e*R=r := div_mul_cancel₀ _ hR.ne'
  have hmin : 100000*(F.card:ℝ)*e ≤ η*min a t := by
    apply (mul_le_mul_iff_of_pos_right hR).mp
    calc
      _ = r*(100000*F.card) := by rw [mul_assoc,hE]; ring
      _ ≤ _ := h
  have h₁ := mul_le_mul_of_nonneg_left (min_le_left a t) hη.le
  have h₂ := mul_le_mul_of_nonneg_left (min_le_right a t) hη.le
  have h₃ := mul_le_mul hη1 ha1 ha.le zero_le_one
  have hsmall : e ≤ (100*(F.card:ℝ))⁻¹ := by
    rw [inv_eq_one_div]; apply (le_div_iff₀ (by positivity)).mpr
    linarith only [hmin,h₁,h₃]
  have hv : 100*(F.card:ℝ)*e ≤ η/256 := by
    nlinarith [hmin.trans h₁,mul_le_mul_of_nonneg_left ha1 hη.le]
  have hu₁ : 100*(F.card:ℝ)*e/a ≤ η/1000 := (div_le_iff₀ ha).mpr (by linarith only [hmin,h₁])
  have hu₂ : 100*(F.card:ℝ)*e/t ≤ η/1000 := (div_le_iff₀ ht).mpr (by linarith only [hmin,h₂])
  intro z hz
  exact bohr_center_error F hR he hsmall hreg A T hA hT ha ht hada hadt hv (by linarith) (by simpa only [hE] using hz)
end GreenMidpointBohr
namespace GreenMidpointBohr
open Finset Real GreenMidpointCentered GreenMidpointGridMean GreenMidpointCosts
open scoped Classical BigOperators
variable {N:ℕ} [NeZero N]
theorem signed_packet (F:Finset (ZMod N)) (hf:F.Nonempty) {r R₀ η L a v:ℝ}
    (hr:0 < r) (hreg:regular F r) (hR₀:0 < R₀) (hreg₀:regular F R₀)
    (A V S : Finset (ZMod N)) (hS:S ⊆ box F r) (hs:S.Nonempty)
    (hA:A ⊆ box F R₀) (hV:V ⊆ box F R₀) (ha:0 < a) (ha1:a ≤ 1) (hv:0 < v) (hv1:v ≤ 1)
    (hAden:(A.card:ℝ)=a*(box F R₀).card) (hVden:(V.card:ℝ)=v*(box F R₀).card)
    (hη:0 < η) (h1:η ≤ 1) (hsep:r ≤ η*min a v*R₀/(100000*(F.card:ℝ)))
    (hgap:η*a ≤ |pairDensity S V A-a|) (hL:0 ≤ L) (hlog:log (((box F r).card:ℝ)/S.card) ≤ L) :
    ∃ R s:ℝ, 0 < R ∧ 0 < s ∧ s ≤ R ∧ regular F R ∧ regular F s ∧
      r/(4000000*(F.card:ℝ)^2) ≤ s ∧ R ≤ r/(1000*F.card) ∧
      ∃ (D:Finset (ZMod N)) (b:ℝ), (D=A ∧ b=a ∨ D=V ∧ b=v) ∧
      ∃ q:ℕ,(q:ℝ) ≤ (20/η)*(4*L+4096*log (8192/η)/η+6) ∧
      ∃ z:ZMod N,∃ X ⊆ box F R,∃ Y ⊆ box F s,
        b^q/4*(box F R).card ≤ X.card ∧ b^q/4*(box F s).card ≤ Y.card ∧
        (∑ i ∈ X,∑ j ∈ Y, if raw D D (box F R₀) b b (z+i-j) < 1+3*(η/128)/4 then (1:ℝ) else 0) ≤ ((η/128)/16)*X.card*Y.card := by
  obtain ⟨R,s,hR,hs',hsR,hRR,hrs,hfloor,hcap,hsum⟩ := select_pair F hf hr
  obtain ⟨p,he,hp,hlog',hlarge,hcost,hup⟩ := moment_parameter hη h1 hL
  refine ⟨R,s,hR,hs',hsR,hRR,hrs,hfloor,hcap,?_⟩
  let X := box F R
  let Y := box F s
  let B := box F R₀
  have hnX : X.Nonempty := card_pos.mp (box_pos F hR.le)
  have hnY : Y.Nonempty := card_pos.mp (box_pos F hs'.le)
  have hnB : B.Nonempty := card_pos.mp (box_pos F hR₀.le)
  let : Nonempty (↥X) := hnX.to_subtype
  let : Nonempty (↥Y) := hnY.to_subtype
  let w := fun i : (↥Y)×(↥X) => (i.1:ZMod N)+i.2
  let e := (100*(F.card:ℝ))⁻¹
  have hd : (0:ℝ) < F.card := by exact_mod_cast hf.card_pos
  have hd1 : (1:ℝ) ≤ F.card := by exact_mod_cast hf.card_pos
  have hc : 100*(F.card:ℝ)*e ≤ 1 := by dsimp [e]; rw [mul_inv_cancel₀ (by positivity)]
  have hsep' (b:ℝ) (hm:min a v ≤ b) : r ≤ η*b*R₀/(100000*F.card) :=
    hsep.trans (by gcongr)
  have hdif (i j:(↥Y)×(↥X)) : w i - w j ∈ box F r := by
    have h := box_add (hsum i.1 i.2) (box_neg (hsum j.1 j.2))
    rw [←sub_eq_add_neg] at h
    apply box_mono F _ h
    change e*r/2+e*r/2 ≤ r
    have he' : e ≤ 1 := by dsimp [e]; apply inv_le_one_of_one_le₀; linarith
    nlinarith [mul_le_mul_of_nonneg_right he' hr.le]
  have herr := local_tolerance F hf hR₀ hr.le ha hv hη h1 ha1 hsep hreg₀ A V hA hV hAden.symm hVden.symm
  have h := detect_signed_strong F hr (show 0 ≤ e by dsimp [e]; positivity) le_rfl hc hreg A V B S hS hs hnB ha hv hVden.symm hη
    (by linarith : η/256 ≤ η/4) hgap (fun z hz=>herr z (hS hz)) w (fun i=>hsum i.1 i.2) hp he (hlog.trans hlog')
  have go (D:Finset (ZMod N)) (b:ℝ) (hb:0 < b) (hb1:b ≤ 1) (hbden:(D.card:ℝ)=b*B.card) (hsub:D ⊆ B) (hm:min a v ≤ b)
      (hmom:(η/4)^p < mean (fun u:((↥Y)×(↥X))×((↥Y)×(↥X))=>cov D D B b b (w u.1-w u.2)^p)) :
      ∃ q:ℕ,(q:ℝ) ≤ (20/η)*(4*L+4096*log (8192/η)/η+6) ∧
      ∃ z:ZMod N,∃ Z ⊆ X,∃ U ⊆ Y,b^q/4*X.card ≤ Z.card ∧ b^q/4*Y.card ≤ U.card ∧
        (∑ i ∈ Z,∑ j ∈ U, if raw D D B b b (z+i-j) < 1+3*(η/128)/4 then (1:ℝ) else 0) ≤ ((η/128)/16)*Z.card*U.card := by
    have hsame := local_tolerance F hf hR₀ hr.le hb hb hη h1 hb1 (by simpa only [min_self] using hsep' b hm)
      hreg₀ D D hsub hsub hbden.symm hbden.symm
    have heq : η/4/32=η/128 := by ring
    obtain ⟨q,hq,hrect⟩ := boost_extract D B X Y hnX hnY hb hnB hbden (by positivity : 0 < η/4) (by linarith)
      (by positivity : 0 ≤ η/256) (by linarith) hlarge (by simpa only [heq] using hcost)
      (fun i j=>hsame _ (hdif i j)) hmom.le
    refine ⟨q,hq.trans ?_,by simpa only [heq] using hrect⟩
    rw [show 5/(η/4)=20/η by ring]
    exact mul_le_mul_of_nonneg_left hup (by positivity)
  rcases h with h|h
  · exact ⟨A,a,Or.inl ⟨rfl,rfl⟩,go A a ha ha1 hAden hA (min_le_left _ _) h⟩
  · exact ⟨V,v,Or.inr ⟨rfl,rfl⟩,go V v hv hv1 hVden hV (min_le_right _ _) h⟩
end GreenMidpointBohr
namespace GreenMidpointCosts
theorem desk_gap {κ α a v t : ℝ} (hκ:0 < κ) (hκ1:κ ≤ 1) (hα:0 < α)
    (ha:(1-κ/1024)*α ≤ a) (hahi:a ≤ (1+κ/1024)*α) (hv:(1-κ/1024)*α ≤ v) :
    α/2 ≤ min a v ∧ (a+κ*α ≤ t → (1+3*κ/4)*a ≤ t) ∧
    (κ*α ≤ |t-a| → (3*κ/4)*a ≤ |t-a|) := by
  have hκα := mul_le_mul_of_nonneg_right hκ1 hα.le
  have hb:a ≤ 4*α/3 := by nlinarith
  have hc := mul_le_mul_of_nonneg_left hb hκ.le
  exact ⟨le_min (by nlinarith) (by nlinarith),fun h => by nlinarith,fun h => by nlinarith⟩
theorem desk_separation {r R c k d f α m:ℝ} (hc:0 < c) (hα:0 < α) (hR:0 < R)
    (hk:1 ≤ k) (hd:0 < d) (hf:0 < f) (hf2:f ≤ 2*d) (hm:α/2 ≤ m)
    (hr:r ≤ ((1/1000000000:ℝ)*c*α/(k^5*d))*R) :
    r ≤ (3*(c/k^4)/4)*m*R/(100000*f) := by
  have hk0:0 < k := by linarith
  apply hr.trans
  apply (le_div_iff₀ (by positivity)).mpr
  field_simp
  have hm0:0 < m := by linarith
  have h := mul_le_mul_of_nonneg_left hf2 hα.le
  have h' := mul_le_mul_of_nonneg_left hm hd.le
  have h'' := mul_le_mul_of_nonneg_right hk (show 0 ≤ m*d by positivity)
  nlinarith [mul_pos hm0 hd]
end GreenMidpointCosts
namespace GreenMidpointCosts
open Real
lemma normalized_log {α:ℝ} (hα:0 < α) (h1:α ≤ 1) : 1 ≤ 2*log (2/α) := by
  have hh := Real.log_le_log (by norm_num : 0 < (2:ℝ)) ((le_div_iff₀ hα).mpr (by linarith) : 2 ≤ 2/α)
  linarith [Real.log_two_gt_d9]
lemma inverse_signal_logs {c k : ℝ} (hc:0 < c) (hc1:c ≤ 1) (hk:1 ≤ k) :
    log (1/(3*(c/k^4)/4)) ≤ (4+log (2/c))*k ∧
    1/(3*(c/k^4)/4) ≤ (2/c)*k^4 := by
  have hk0:0 < k := by linarith
  have hlog : 0 ≤ log (2/c) := log_nonneg ((one_le_div hc).mpr (by linarith))
  have hcap : 1/(3*(c/k^4)/4) ≤ (2/c)*k^4 := by
    apply (div_le_iff₀ (by positivity)).mpr
    field_simp; nlinarith [pow_pos hk0 4]
  refine ⟨?_,hcap⟩
  have hh := log_le_log (by positivity) hcap
  rw [log_mul (by positivity) (by positivity),log_pow] at hh
  have hl := log_le_sub_one_of_pos hk0
  have h := mul_le_mul_of_nonneg_left hk hlog
  nlinarith
end GreenMidpointCosts
namespace GreenMidpointCosts
open Real
lemma log_factor {p b C k L : ℝ} (hC:1 ≤ C) (hk:1 ≤ k) (hL:1 ≤ L)
    (_hp:0 ≤ p) (hb:0 ≤ b) {m n u v : ℕ}
    (hp':p ≤ C*k^m*L^n) (hb':b ≤ C*k^u*L^v) :
    4*(log 8+log 3+(log 4+p*b))+2 ≤ 128*C^2*k^(m+u)*L^(n+v) ∧
    1+log 3+(log 4+p*b) ≤ 128*C^2*k^(m+u)*L^(n+v) := by
  have hC0:0 ≤ C := by linarith
  have hk0:0 ≤ k := by linarith
  have hL0:0 ≤ L := by linarith
  have hprod := mul_le_mul hp' hb' hb (by positivity)
  have he : C*k^m*L^n*(C*k^u*L^v)=C^2*k^(m+u)*L^(n+v) := by rw [pow_add,pow_add]; ring
  rw [he] at hprod
  have hbase : 1 ≤ C^2*k^(m+u)*L^(n+v) := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC) (one_le_pow₀ hk)) (one_le_pow₀ hL)
  have h8 := log_le_sub_one_of_pos (by norm_num : 0 < (8:ℝ))
  have h3 := log_le_sub_one_of_pos (by norm_num : 0 < (3:ℝ))
  have h4 := log_le_sub_one_of_pos (by norm_num : 0 < (4:ℝ))
  constructor <;> linarith
lemma smoothing_log_factor {a b c C k L : ℝ} (hC:1 ≤ C) (hk:1 ≤ k) (hL:1 ≤ L) {m n:ℕ}
    (ha:a ≤ C*k^m*L^n) (hb:b ≤ C*k^m*L^n) (hc:c ≤ C*k^m*L^n) :
    4*(log 32+c+(a+b)/2)+2 ≤ 256*C*k^m*L^n := by
  have hbase:1 ≤ C*k^m*L^n := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hk)) (one_le_pow₀ hL)
  have h := log_le_sub_one_of_pos (by norm_num : 0 < (32:ℝ))
  linarith
end GreenMidpointCosts
namespace GreenMidpointCosts
theorem upward_rank {d x y l z C k L : ℝ} (hC:0 ≤ C) (_hk:0 ≤ k) (hL:0 ≤ L)
    (_hx:0 ≤ x) (hy:0 ≤ y) (hz:0 ≤ z) (hl:0 ≤ l)
    (h:x ≤ C*k^16*L^4) (h':y ≤ C*k^10*L^3)
    (hl':l ≤ C*k^6*L^2) (hz':z ≤ C*k^8)
    (hd:d ≤ 10^10*x*l^2*y*z) :
    d ≤ (10^10*C^5)*k^46*L^11 := by
  calc
    _ ≤ _ := hd
    _ ≤ 10^10*(C*k^16*L^4)*(C*k^6*L^2)^2*(C*k^10*L^3)*(C*k^8) := by gcongr
    _ = _ := by ring
theorem signed_rank {d x y l z C k L : ℝ} (hC:0 ≤ C) (hk:1 ≤ k) (hL:1 ≤ L)
    (_hx:0 ≤ x) (hy:0 ≤ y) (hz:0 ≤ z) (hl:0 ≤ l)
    (h:x ≤ C*k^11*L^3) (h':y ≤ C*k^11*L^3)
    (hl':l ≤ C*k*L) (hz':z ≤ C*k^8)
    (hd:d ≤ 10^10*x*l^2*y*z) :
    d ≤ (10^10*C^5)*k^46*L^11 := by
  have hk0:0 ≤ k := by linarith
  have hL0:0 ≤ L := by linarith
  calc
    _ ≤ _ := hd
    _ ≤ 10^10*(C*k^11*L^3)*(C*k*L)^2*(C*k^11*L^3)*(C*k^8) := by gcongr
    _ = (10^10*C^5)*k^32*L^8 := by ring
    _ ≤ _ := by gcongr <;> norm_num
end GreenMidpointCosts
namespace GreenMidpointCosts
open Real
theorem radius_loss {r s r' ε a v d l D : ℝ} (hr:0 < r) (hε:0 < ε) (ha:0 < a) (hv:0 < v)
    (hd:0 < d) (hl:0 < l) (hD:0 < D)
    (hs : r/(4000000*d^2) ≤ s) (hy : ε*sqrt (a*v)/16*s/(20000000000*d^3*l*D) ≤ r') :
    r*exp (-(log (1280000000000000000:ℝ)+5*log d+log l+log D+log (1/ε)+(log (1/a)+log (1/v))/2)) ≤ r' := by
  let w := ε*sqrt (a*v)/(1280000000000000000*d^5*l*D)
  have hw : 0 < w := by dsimp [w]; positivity
  have hlog : log w =
      -(log (1280000000000000000:ℝ)+5*log d+log l+log D+log (1/ε)+(log (1/a)+log (1/v))/2) := by
    dsimp [w]
    rw [log_div (by positivity) (by positivity),log_mul hε.ne' (by positivity),
      log_sqrt (mul_nonneg ha.le hv.le),log_mul ha.ne' hv.ne',log_mul (by positivity) hD.ne',
      log_mul (by positivity) hl.ne',log_mul (by norm_num) (by positivity),log_pow]
    simp only [one_div,log_inv]
    ring
  rw [←hlog,exp_log hw]
  have hmul := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ ε*sqrt (a*v)/16)
  have hh := div_le_div_of_nonneg_right hmul (show 0 ≤ 20000000000*d^3*l*D by positivity)
  apply le_trans _ (hh.trans hy)
  dsimp [w]
  apply le_of_eq
  field_simp; ring
end GreenMidpointCosts
namespace GreenMidpointCosts
theorem packet_cost {C k L A B E J p q:ℝ} (hC:1 ≤ C) (hk:1 ≤ k) (hL:1 ≤ L)
    (_hA:0 ≤ A) (hB:0 ≤ B) (hE:0 ≤ E) (hJ:0 ≤ J)
    (ha:A ≤ C*k^6*L^2) (hb:B ≤ C*k^7*L^2) (he:E ≤ C*k^4) (hj:J ≤ C*k)
    (hp:p ≤ 16*A*E+4096*J*E+6) (hq:q ≤ 20*E*(4*B+4096*J*E+6)) :
    p ≤ 5000*C^2*k^10*L^2 ∧ q ≤ 100000*C^3*k^11*L^2 := by
  have hC0:0 ≤ C := by linarith
  have hk0:0 ≤ k := by linarith
  have hL0:0 ≤ L := by linarith
  have h₁ := mul_le_mul ha he hE (by positivity)
  have h₂ := mul_le_mul hj he hE (by positivity)
  have h₃ : C*k*(C*k^4) ≤ C^2*k^7*L^2 := by
    calc
      _ = C^2*k^5*1 := by ring
      _ ≤ _ := by gcongr <;> norm_num [abs_of_nonneg hL0]; assumption
  have h₄ : C^2*k^7*L^2 ≤ C^2*k^10*L^2 := by gcongr; norm_num
  have h₅ : 1 ≤ C^2*k^7*L^2 := by apply one_le_mul_of_one_le_of_one_le _ (one_le_pow₀ hL); exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC) (one_le_pow₀ hk)
  have h₆ : C*k^7*L^2 ≤ C^2*k^7*L^2 := by gcongr; nlinarith [sq_nonneg (C-1)]
  have hbr : 4*B+4096*J*E+6 ≤ 5000*(C^2*k^7*L^2) := by linarith [hb.trans h₆,h₂.trans h₃]
  constructor
  · nlinarith [h₂.trans (h₃.trans h₄),h₅.trans h₄]
  · calc
      _ ≤ _ := hq
      _ ≤ 20*(C*k^4)*(5000*(C^2*k^7*L^2)) := by gcongr
      _ = _ := by ring
end GreenMidpointCosts
namespace GreenMidpointCosts
open Real
theorem rank_log {x C k L:ℝ} (hx:0 < x) (hC:0 < C) (hk:0 < k) (hL:0 < L) {m n:ℕ}
    (h:x ≤ C*k^m*L^n) : log x ≤ log C+m*log k+n*log L := by
  have hh := log_le_log hx h
  rwa [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow,log_pow] at hh
theorem width_cost {A C k L t d l D ε a v:ℝ} (hC:1 ≤ C) (hk:1 ≤ k) (hL:1 ≤ L) (ht:0 ≤ t)
    (hd:log d ≤ t) (hl:log l ≤ C+46*log k+11*log L)
    (hD:log D ≤ C+46*log k+11*log L) (he:log (1/ε) ≤ C*k)
    (ha:log (1/a) ≤ C*k^6*L^2) (hv:log (1/v) ≤ C*k^6*L^2)
    (hA:A ≤ C) : A+5*log d+log l+log D+log (1/ε)+(log (1/a)+log (1/v))/2
 ≤ 150*C*(k*t+k^6*L^2) := by
  have hk0:0 < k := by linarith
  have hL0:0 < L := by linarith
  have hc0:0 < C := by linarith
  have hkp:k ≤ k^6 := by simpa using (pow_le_pow_right₀ hk (show 1 ≤ 6 by decide))
  have hLp:L ≤ L^2 := by nlinarith [mul_nonneg hL0.le (sub_nonneg.mpr hL)]
  have hbase:1 ≤ k^6*L^2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hk) (one_le_pow₀ hL)
  have hbig : k^6*L^2 ≤ C*(k^6*L^2) := by nlinarith [mul_nonneg (sub_nonneg.mpr hC) (show 0 ≤ k^6*L^2 by positivity)]
  have hk' : k ≤ k^6*L^2 := hkp.trans (by nlinarith [mul_nonneg (show 0 ≤ k^6 by positivity) (sub_nonneg.mpr (one_le_pow₀ hL (n:=2)))])
  have hL' : L ≤ k^6*L^2 := hLp.trans (by nlinarith [mul_nonneg (show 0 ≤ L^2 by positivity) (sub_nonneg.mpr (one_le_pow₀ hk (n:=6)))])
  have h₁ := mul_le_mul_of_nonneg_left hbase hc0.le
  have h₂ := mul_le_mul_of_nonneg_left hk' hc0.le
  have h₃ := mul_le_mul_of_nonneg_right hk ht
  have h₄ := mul_le_mul_of_nonneg_right hC (show 0 ≤ k*t by positivity)
  nlinarith [log_le_sub_one_of_pos hk0,log_le_sub_one_of_pos hL0]
end GreenMidpointCosts
namespace GreenMidpointCosts
theorem recover_gain {α κ a x : ℝ} (hα:0 < α) (hκ:0 < κ) (h1:κ ≤ 1)
    (ha:(1-κ/1024)*α ≤ a) (hx:(1+(3*κ/4)/512)*a ≤ x) :
    (1+κ/4096)*α ≤ x := by
  have hn : 0 ≤ 1+(3*κ/4)/512 := by positivity
  have hmul := mul_le_mul_of_nonneg_left ha hn
  have hh : 1+κ/4096 ≤ (1+(3*κ/4)/512)*(1-κ/1024) := by
    nlinarith [mul_nonneg hκ.le (sub_nonneg.mpr h1)]
  exact (mul_le_mul_of_nonneg_right hh hα.le).trans (by simpa only [mul_assoc] using hmul.trans hx)
theorem relative_gap {α κ a x : ℝ} (hα:0 < α) (hκ:0 < κ) (h1:κ ≤ 1) (ha:a ≤ (1+κ/1024)*α)
    (hx:κ*α ≤ |x-a|) : (3*κ/4)*a ≤ |x-a| := by
  have hh : 3*κ/4*(1+κ/1024) ≤ κ := by nlinarith [mul_nonneg hκ.le (sub_nonneg.mpr h1)]
  have hscale := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 3*κ/4)
  calc
    _ ≤ 3*κ/4*((1+κ/1024)*α) := hscale
    _ = (3*κ/4*(1+κ/1024))*α := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hh hα.le).trans hx
end GreenMidpointCosts
namespace GreenMidpointCosts
open Real
theorem signal_costs {c k η:ℝ} (hc:0 < c) (hk:1 ≤ k) (hh:0 < η)
    (hinv:1/η ≤ (2/c)*k^4) (hlog:log (1/η) ≤ (4+log (2/c))*k)
    {C:ℝ} (hC:9000+|log (2/c)|+2/c ≤ C) :
    log (8192/η) ≤ C*k ∧ 1/η ≤ C*k^4 ∧
    ∀ w:ℝ, 1 ≤ w → w ≤ 128 → log (1/(η/w)) ≤ C*k ∧ 1/(η/w)^2 ≤ (128*C)^2*k^8 := by
  have hk0:0 < k := by linarith
  have hnon:0 < 2/c := by positivity
  have hc':2/c ≤ C := by linarith [abs_nonneg (log (2/c))]
  have hinv' := hinv.trans (mul_le_mul_of_nonneg_right hc' (by positivity))
  have hclog : 8196+log (2/c) ≤ C := by linarith [le_abs_self (log (2/c))]
  have hlarge := mul_le_mul_of_nonneg_right hclog hk0.le
  have hconst := mul_le_mul_of_nonneg_left hk (show (0:ℝ) ≤ 8192 by norm_num)
  have hu : log (8192/η) ≤ C*k := by
    rw [log_div (by norm_num) hh.ne']
    rw [one_div,log_inv] at hlog
    linarith [log_le_sub_one_of_pos (by norm_num : 0 < (8192:ℝ))]
  refine ⟨hu,hinv',?_⟩
  intro w hw hw'
  have hw0:0 < w := by linarith
  have hh' : 1/(η/w)=w*(1/η) := by field_simp
  constructor
  · apply le_trans _ hu
    apply log_le_log (by positivity)
    rw [hh',←div_eq_mul_one_div]
    exact div_le_div_of_nonneg_right (by linarith) hh.le
  · rw [←one_div_pow,hh']
    have h := mul_le_mul hw' hinv' (by positivity) (by norm_num)
    calc
      _ ≤ (128*(C*k^4))^2 := by gcongr
      _ = _ := by ring
end GreenMidpointCosts
namespace GreenMidpointCosts
open Real
theorem quantified_up_rank {C k L p a v ε d l:ℝ} (hC:1 ≤ C) (hk:1 ≤ k) (hL:1 ≤ L)
    (hp:0 ≤ p) (ha:0 ≤ a) (hv:0 ≤ v) (hε:0 < ε) (hl:0 ≤ l)
    (hp':p ≤ C*k^10*L^2) (ha':a ≤ C*L) (hv':v ≤ C*k^6*L^2)
    (he':1/ε^2 ≤ C*k^8) (hl':l ≤ C*k^6*L^2)
    (hd:d ≤ 10^10*(4*(log 8+log 3+(log 4+p*v))+2)*l^2*(1+log 3+(log 4+p*a))/ε^2) :
    d ≤ (10^10*(128*C^2)^5)*k^46*L^11 := by
  have hc0 : 0 < C := by linarith
  have hk0 : 0 ≤ k := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hC' : C ≤ 128*C^2 := by nlinarith [sq_nonneg (C-1)]
  have hx := (log_factor hC hk hL hp hv hp' hv').1
  have hy := (log_factor hC hk hL hp ha hp' (show a ≤ C*k^0*L^1 by simpa using ha')).2
  have hxl : 0 ≤ 4*(log 8+log 3+(log 4+p*v))+2 := by positivity
  have hyl : 0 ≤ 1+log 3+(log 4+p*a) := by positivity
  apply upward_rank (by positivity) hk0 hL0 hxl hyl (by positivity : 0 ≤ 1/ε^2) hl
    (by simpa only [Nat.reduceAdd] using hx) (by simpa only [Nat.reduceAdd] using hy)
    (hl'.trans (by gcongr)) (he'.trans (by gcongr))
  simpa only [div_eq_mul_inv,one_mul,one_div] using hd
theorem quantified_signed_rank {C k L p a ε d l:ℝ} (hC:1 ≤ C) (hk:1 ≤ k) (hL:1 ≤ L)
    (hp:0 ≤ p) (ha:0 ≤ a) (hε:0 < ε) (hl:0 ≤ l)
    (hp':p ≤ C*k^11*L^2) (ha':a ≤ C*L) (he':1/ε^2 ≤ C*k^8) (hl':l ≤ C*k*L)
    (hd:d ≤ 10^10*(4*(log 8+log 3+(log 4+p*a))+2)*l^2*(1+log 3+(log 4+p*a))/ε^2) :
    d ≤ (10^10*(128*C^2)^5)*k^46*L^11 := by
  have hc0 : 0 < C := by linarith
  have hk0 : 0 ≤ k := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hC' : C ≤ 128*C^2 := by nlinarith [sq_nonneg (C-1)]
  have hxy := log_factor hC hk hL hp ha hp' (show a ≤ C*k^0*L^1 by simpa using ha')
  have hxl : 0 ≤ 4*(log 8+log 3+(log 4+p*a))+2 := by positivity
  have hyl : 0 ≤ 1+log 3+(log 4+p*a) := by positivity
  apply signed_rank (by positivity) hk hL hxl hyl (by positivity : 0 ≤ 1/ε^2) hl
    (by simpa only [Nat.reduceAdd] using hxy.1) (by simpa only [Nat.reduceAdd] using hxy.2)
    (hl'.trans (by gcongr)) (he'.trans (by gcongr))
  simpa only [div_eq_mul_inv,one_mul,one_div] using hd
end GreenMidpointCosts
namespace GreenMidpointCosts
open Real
lemma density_floor_log {a L : ℝ} (h:exp (-L) ≤ a) : log (1/a) ≤ L := by
  have h' := log_le_log (exp_pos _) h
  rw [log_exp] at h'
  rw [one_div,log_inv]
  linarith
lemma density_near_log {a α κ : ℝ} (hα:0 < α) (hκ:κ ≤ 1) (h:(1-κ/1024)*α ≤ a) :
    log (1/a) ≤ log (2/α) := by
  have h' : α/2 ≤ a := (by nlinarith [mul_le_mul_of_nonneg_right hκ hα.le] : α/2 ≤ (1-κ/1024)*α).trans h
  apply log_le_log (by have : 0 < a := (by positivity : 0 < α/2).trans_le h'; positivity)
  apply (div_le_div_iff₀ ((by positivity : 0 < α/2).trans_le h') hα).mpr
  linarith
end GreenMidpointCosts
namespace GreenMidpointCosts
open Real
theorem edge_costs {C k L E J A B:ℝ} (hC:1 ≤ C) (hk:1 ≤ k) (hL:1 ≤ L)
    (hE:0 < E) (hJ:0 ≤ J) (ha:0 ≤ A) (hb:0 ≤ B)
    (he:E ≤ C*k^4) (hj:J ≤ C*k) (ha':A ≤ C*k^6*L^2) (hb':B ≤ C*k^7*L^2) :
    16*A*E+4096*J*E+6 ≤ 5000*C^2*k^10*L^2 ∧
    20*E*(4*B+4096*J*E+6) ≤ 100000*C^3*k^11*L^2 :=
  packet_cost hC hk hL ha hb hE.le hJ ha' hb' he hj le_rfl le_rfl
theorem plus_one_cost {x C k L:ℝ} (hC:1 ≤ C) (hk:1 ≤ k) (hL:1 ≤ L) {m n:ℕ}
    (h:x ≤ C*k^m*L^n) : x+1 ≤ (2*C)*k^m*L^n := by
  have h1:1 ≤ C*k^m*L^n := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hk)) (one_le_pow₀ hL)
  linarith
theorem desk_width_scale {C k d α L:ℝ} (hC:0 ≤ C) (hk:0 ≤ k) (hd:1 ≤ d) (hα:0 < α) (hα1:α ≤ 1)
    (hL:L=2*log (2/α)) :
    C*(k*log (2*d/α)+k^6*L^2) ≤ 4*C*(k*log (2*d/α)+k^6*log (2/α)^2) := by
  rw [hL]
  have hpos:0 ≤ log (2*d/α) := log_nonneg ((le_div_iff₀ hα).mpr (by linarith))
  nlinarith [mul_nonneg (mul_nonneg hC hk) hpos]
theorem desk_rank_scale {C k α L:ℝ} (hL:L=2*log (2/α)) :
    C*k^46*L^11=(2048*C)*k^46*log (2/α)^11 := by rw [hL]; ring
end GreenMidpointCosts

namespace GreenMidpointCosts
open Real
theorem desk_inputs {C C₀ k α :ℝ} (hC:1 ≤ C) (hC₀:1 ≤ C₀) (hC':C₀ ≤ C)
    (hk:1 ≤ k) (hα:0 < α) (ha:α ≤ 1) :
    let L:=2*log (2/α)
    let A:=C₀*k^6*log (2/α)^2
    let B:=C₀*k^6*log k*log (2/α)^2
    1 ≤ L ∧ 0 ≤ A ∧ A ≤ C*k^6*L^2 ∧ 0 ≤ B ∧ B ≤ C*k^7*L^2 := by
  have hL:=normalized_log hα ha
  have hk0:0 < k := by linarith
  have hc0:0 ≤ C₀ := by linarith
  have hαlog:0 ≤ log (2/α) := by linarith
  have hklog:=log_nonneg hk
  have hklog' : log k ≤ k := by linarith [log_le_sub_one_of_pos hk0]
  dsimp
  refine ⟨hL,by positivity,?_,by positivity,?_⟩
  · have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC' (show 0 ≤ k^6 by positivity)) (sq_nonneg (log (2/α)))
    nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ C by linarith) (show 0 ≤ k^6 by positivity)) (sq_nonneg (log (2/α)))]
  · calc
      _ ≤ C*k^6*k*(2*log (2/α))^2 := by gcongr; linarith
      _ = _ := by ring
theorem box_ratio_log {s b M:ℝ} (_hs:0 < s) (_hb:0 < b) (h:exp (-M) ≤ s/b) :
    log (b/s) ≤ M := by
  have hh:=density_floor_log h
  simpa only [one_div,inv_div] using hh
end GreenMidpointCosts

namespace GreenMidpointCosts
open Real
lemma monomial_le {C k L : ℝ} (hC:0 ≤ C) (hk:1 ≤ k) (hL:1 ≤ L) {m n M P:ℕ}
    (hm:m ≤ M) (hn:n ≤ P) : C*k^m*L^n ≤ C*k^M*L^P := by
  have hk0:0 ≤ k := by linarith
  have hL0:0 ≤ L := by linarith
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk hm) hC)
    (pow_le_pow_right₀ hL hn) (by positivity) (by positivity)
theorem rank_bound_up {p a v ε C k L d l:ℝ}
    (hC:1 ≤ C) (hk:1 ≤ k) (hL:1 ≤ L) (hp:0 ≤ p) (ha:0 ≤ a) (hv:0 ≤ v) (hε:0 < ε) (hl:0 ≤ l)
    (hp':p ≤ C*k^10*L^2) (ha':a ≤ C*L) (hv':v ≤ C*k^6*L^2) (he':1/ε^2 ≤ C*k^8)
    (helog:log (1/ε) ≤ C*k)
    (hl':l ≤ 4*(log 32+log (1/ε)+(a+v)/2)+2)
    (hd:d ≤ 10^10*(4*(log 8+log 3+(log 4+p*v))+2)*l^2*(1+log 3+(log 4+p*a))/ε^2) :
    let U:=256*C
    let B:=10^10*(128*U^2)^5
    d ≤ B*k^46*L^11 ∧ l ≤ B*k^46*L^11 := by
  let U:=256*C
  let B:ℝ:=10^10*(128*U^2)^5
  have hc0:0 ≤ C := by linarith
  have hk0:0 ≤ k := by linarith
  have hL0:0 ≤ L := by linarith
  have hU:1 ≤ U := by dsimp [U]; linarith
  have hCU:C ≤ U := by dsimp [U]; linarith
  have hau:a ≤ C*k^6*L^2 := ha'.trans (by simpa using monomial_le hc0 hk hL (show 0 ≤ 6 by decide) (show 1 ≤ 2 by decide))
  have heu:log (1/ε) ≤ C*k^6*L^2 := helog.trans (by simpa using monomial_le hc0 hk hL (show 1 ≤ 6 by decide) (show 0 ≤ 2 by decide))
  have hlU:l ≤ U*k^6*L^2 := hl'.trans (smoothing_log_factor hC hk hL hau hv' heu)
  have hUB:U ≤ B := by
    dsimp [B]
    have h:U ≤ U^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hU) (show 0 ≤ U by linarith)]
    have h':1 ≤ 128*U^2 := by nlinarith [sq_nonneg (U-1)]
    have h'' := pow_le_pow_right₀ h' (show 1 ≤ 5 by decide)
    rw [pow_one] at h''
    nlinarith
  exact ⟨quantified_up_rank hU hk hL hp ha hv hε hl (hp'.trans (by gcongr)) (ha'.trans (by gcongr))
    (hv'.trans (by gcongr)) (he'.trans (by gcongr)) hlU hd,
    hlU.trans ((monomial_le (by linarith : 0 ≤ U) hk hL (show 6 ≤ 46 by decide) (show 2 ≤ 11 by decide)).trans (by gcongr))⟩
end GreenMidpointCosts

namespace GreenMidpointCosts
open Real
theorem rank_bound_signed {p a ε C k L d l:ℝ}
    (hC:1 ≤ C) (hk:1 ≤ k) (hL:1 ≤ L) (hp:0 ≤ p) (ha:0 ≤ a) (hε:0 < ε) (hl:0 ≤ l)
    (hp':p ≤ C*k^11*L^2) (ha':a ≤ C*L) (he':1/ε^2 ≤ C*k^8)
    (helog:log (1/ε) ≤ C*k)
    (hl':l ≤ 4*(log 32+log (1/ε)+(a+a)/2)+2)
    (hd:d ≤ 10^10*(4*(log 8+log 3+(log 4+p*a))+2)*l^2*(1+log 3+(log 4+p*a))/ε^2) :
    let U:=256*C
    let B:=10^10*(128*U^2)^5
    d ≤ B*k^46*L^11 ∧ l ≤ B*k^46*L^11 := by
  let U:=256*C
  let B:ℝ:=10^10*(128*U^2)^5
  have hc0:0 ≤ C := by linarith
  have hk0:0 ≤ k := by linarith
  have hL0:0 ≤ L := by linarith
  have hU:1 ≤ U := by dsimp [U]; linarith
  have hCU:C ≤ U := by dsimp [U]; linarith
  have hau:a ≤ C*k^1*L^1 := ha'.trans (by simpa using monomial_le hc0 hk hL (show 0 ≤ 1 by decide) (show 1 ≤ 1 by decide))
  have heu:log (1/ε) ≤ C*k^1*L^1 := helog.trans (by simpa using monomial_le hc0 hk hL (show 1 ≤ 1 by decide) (show 0 ≤ 1 by decide))
  have hlU:l ≤ U*k^1*L^1 := hl'.trans (smoothing_log_factor hC hk hL hau hau heu)
  have hUB:U ≤ B := by
    dsimp [B]
    have h:U ≤ U^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hU) (show 0 ≤ U by linarith)]
    have h':1 ≤ 128*U^2 := by nlinarith [sq_nonneg (U-1)]
    have h'' := pow_le_pow_right₀ h' (show 1 ≤ 5 by decide)
    rw [pow_one] at h''
    nlinarith
  exact ⟨quantified_signed_rank hU hk hL hp ha hε hl (hp'.trans (by gcongr)) (ha'.trans (by gcongr))
    (he'.trans (by gcongr)) (by simpa using hlU) hd,
    hlU.trans ((monomial_le (by linarith : 0 ≤ U) hk hL (show 1 ≤ 46 by decide) (show 1 ≤ 11 by decide)).trans (by gcongr))⟩
end GreenMidpointCosts

namespace GreenMidpointCosts
open Real
theorem uniform_budget {c C₀:ℝ} (hc:0 < c) (hc1:c ≤ 1) (hC₀:1 ≤ C₀) :
    ∃ C:ℝ,1 ≤ C ∧ C₀ ≤ C ∧ ∀ k α:ℝ,1 ≤ k → 0 < α → α ≤ 1 →
      let η:=3*(c/k^4)/4
      let L:=2*log (2/α)
      let A:=C₀*k^6*log (2/α)^2
      let B:=C₀*k^6*log k*log (2/α)^2
      1 ≤ L ∧ 0 ≤ A ∧ 0 ≤ B ∧ A ≤ C*k^6*L^2 ∧
      16*A/η+4096*log (8192/η)/η+6 ≤ C*k^10*L^2 ∧
      (20/η)*(4*B+4096*log (8192/η)/η+6) ≤ C*k^11*L^2 ∧
      ∀ w:ℝ,1 ≤ w → w ≤ 128 → log (1/(η/w)) ≤ C*k ∧ 1/(η/w)^2 ≤ C*k^8 := by
  let U:=9000+|log (2/c)|+2/c+C₀
  have hc':0 < 2/c := by positivity
  have hU:1 ≤ U := by dsimp [U]; linarith [abs_nonneg (log (2/c))]
  have hcU:C₀ ≤ U := by dsimp [U]; linarith [abs_nonneg (log (2/c))]
  let C:=100000*U^3
  have hU2 : U ≤ U^2 := by simpa using (pow_le_pow_right₀ hU (show 1 ≤ 2 by decide))
  have hU3 : U^2 ≤ U^3 := pow_le_pow_right₀ hU (by decide)
  have hU0 : 0 ≤ U := by linarith
  have hUC:U ≤ C := by dsimp [C]; nlinarith
  refine ⟨C,hU.trans hUC,hcU.trans hUC,?_⟩
  intro k α hk hα hα1
  let η:=3*(c/k^4)/4
  let L:=2*log (2/α)
  let A:=C₀*k^6*log (2/α)^2
  let B:=C₀*k^6*log k*log (2/α)^2
  have hk0:0 < k := by linarith
  have hη:0 < η := by dsimp [η]; positivity
  have hη1:η ≤ 1 := by
    have hh:1 ≤ k^4 := one_le_pow₀ hk
    have hdiv:c/k^4 ≤ 1 := (div_le_one₀ (pow_pos hk0 4)).mpr (hc1.trans hh)
    dsimp [η]; linarith
  obtain ⟨hL,hA,hAc,hB,hBc⟩ := desk_inputs hU hC₀ hcU hk hα hα1
  obtain ⟨hlog,hinv⟩ := inverse_signal_logs hc hc1 hk
  obtain ⟨hJ,hE,hw⟩ := signal_costs hc hk hη hinv hlog (show 9000+|log (2/c)|+2/c ≤ U by dsimp [U]; linarith)
  have hJ0 : 0 ≤ log (8192/η) := log_nonneg ((le_div_iff₀ hη).mpr (by linarith))
  obtain ⟨hp,hq⟩ := edge_costs hU hk hL (by positivity : 0 < 1/η) hJ0 hA hB hE hJ hAc hBc
  refine ⟨hL,hA,hB,hAc.trans ?_,?_,?_,?_⟩
  · gcongr
  · change 16*A/η+4096*log (8192/η)/η+6 ≤ C*k^10*L^2
    have hcoef:5000*U^2 ≤ C := by dsimp [C]; nlinarith
    have h : 16*A*(1/η)+4096*log (8192/η)*(1/η)+6 ≤ C*k^10*L^2 :=
      hp.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (by positivity)) (sq_nonneg L))
    simpa only [div_eq_mul_inv,one_mul] using h
  · change (20/η)*(4*B+4096*log (8192/η)/η+6) ≤ C*k^11*L^2
    change 20*(1/η)*(4*B+4096*log (8192/η)*(1/η)+6) ≤ C*k^11*L^2 at hq
    simpa only [div_eq_mul_inv,one_mul] using hq
  · intro w hw1 hw128
    obtain ⟨h₁,h₂⟩ := hw w hw1 hw128
    exact ⟨h₁.trans (by gcongr),h₂.trans (by gcongr; dsimp [C]; nlinarith)⟩
end GreenMidpointCosts

namespace GreenMidpointCosts
open Real
theorem shared_width_budget {C:ℝ} (hC:1 ≤ C) :
    let B:=10^10*(128*(256*C)^2)^5
    ∃ M:ℝ,1 ≤ M ∧ C ≤ M ∧ 1 ≤ B ∧ B ≤ M ∧ log (2*B) ≤ M ∧ log (1280000000000000000:ℝ) ≤ M := by
  let B:ℝ:=10^10*(128*(256*C)^2)^5
  have h':1 ≤ 128*(256*C)^2 := by nlinarith [sq_nonneg (C-1)]
  have hB:1 ≤ B := by dsimp [B]; nlinarith [one_le_pow₀ h' (n:=5)]
  let M:=max C (max B (max (log (2*B)) (log (1280000000000000000:ℝ))))
  have hCM:C ≤ M:=le_max_left ..
  have hBM:B ≤ M:=(le_max_left ..).trans (le_max_right ..)
  refine ⟨M,hC.trans hCM,hCM,hB,hBM,?_,?_⟩
  · exact ((le_max_left ..).trans (le_max_right ..)).trans (le_max_right ..)
  · exact ((le_max_right ..).trans (le_max_right ..)).trans (le_max_right ..)
end GreenMidpointCosts


namespace GreenMidpointBohr
open Finset Erdos142Spectrum GreenMidpointCentered
open scoped Classical BigOperators
variable {N : ℕ} [NeZero N]
lemma cyclic_mass_sub_le (A B : Finset (ZMod N)) (ψ : AddChar (ZMod N) ℂ) :
    ‖mass A ψ-mass B ψ‖ ≤ (A \ B).card+(B \ A).card := by
  have hA := Finset.sum_sdiff (Finset.inter_subset_left (s₁:=A) (s₂:=B)) (f:=fun x => ψ x)
  have hB := Finset.sum_sdiff (Finset.inter_subset_right (s₁:=A) (s₂:=B)) (f:=fun x => ψ x)
  have he₁ : A \ (A∩B)=A \ B := by ext; simp
  have he₂ : B \ (A∩B)=B \ A := by ext; simp
  rw [he₁] at hA; rw [he₂] at hB
  have he : mass A ψ-mass B ψ=mass (A \ B) ψ-mass (B \ A) ψ := by unfold mass; rw [← hA,← hB]; abel
  rw [he]; exact (norm_sub_le _ _).trans (add_le_add (mass_le_card _ _) (mass_le_card _ _))

omit [NeZero N] in
lemma shift_inter_card (B : Finset (ZMod N)) (z : ZMod N) :
    ((B.image (·+z))∩B).card = (B.filter (fun y => z+y ∈ B)).card := by
  have he : (B.filter (fun y => z+y ∈ B)).image (·+z) = B.image (·+z) ∩ B := by
    ext w
    constructor
    · intro hw
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
      exact mem_inter.mpr ⟨mem_image.mpr ⟨y,(mem_filter.mp hy).1,rfl⟩,by simpa [add_comm] using (mem_filter.mp hy).2⟩
    · intro hw
      obtain ⟨h₁,h₂⟩ := mem_inter.mp hw
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h₁
      exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,by simpa [add_comm] using h₂⟩,rfl⟩
  rw [←he,card_image_iff.mpr (fun _ _ _ _ h => add_right_cancel h)]
theorem physical_period (F : Finset (ZMod N)) {r e : ℝ} (hr : 0 < r) (he : 0 ≤ e)
    (hsmall : e ≤ (100*(F.card:ℝ))⁻¹) (hreg : regular F r) {z : ZMod N} (hz : z ∈ box F (e*r))
    (ψ : AddChar (ZMod N) ℂ) (hm : ((box F r).card:ℝ)/8 < ‖mass (box F r) ψ‖) :
    ‖ψ z-1‖ ≤ 1600*(F.card:ℝ)*e := by
  let B := box F r
  let S := B.image (·+z)
  have hs : S.card=B.card := card_image_iff.mpr (fun _ _ _ _ h => add_right_cancel h)
  have hi := regular_overlap F hr he hsmall hreg hz
  rw [ov_filter,←shift_inter_card] at hi
  change (1-100*(F.card:ℝ)*e)*B.card ≤ ((S∩B).card:ℝ) at hi
  have h₁ := card_sdiff_add_card_inter S B
  have h₂ := card_sdiff_add_card_inter B S
  rw [inter_comm B S] at h₂
  have hbound := cyclic_mass_sub_le S B ψ
  change (B.card:ℝ)/8 < ‖mass B ψ‖ at hm
  have hshift : mass S ψ=mass B ψ*ψ z := by
    simp only [S,mass,Finset.sum_image (fun _ _ _ _ h => add_right_cancel h),AddChar.map_add_eq_mul,Finset.sum_mul]
  have hz' : mass S ψ - mass B ψ = mass B ψ*(ψ z-1) := by rw [hshift]; ring
  rw [hz',norm_mul] at hbound
  have h₁' : ((S\B).card:ℝ)+((S∩B).card:ℝ) = B.card := by exact_mod_cast h₁.trans hs
  have h₂' : ((B\S).card:ℝ)+((S∩B).card:ℝ) = B.card := by exact_mod_cast h₂
  have hb : (0:ℝ) < B.card := by exact_mod_cast box_pos F hr.le
  have hh := mul_le_mul_of_nonneg_right hm.le (norm_nonneg (ψ z-1))
  have hh' : (B.card:ℝ)/8*‖ψ z-1‖ ≤ ((S \ B).card:ℝ)+((B \ S).card:ℝ) := by
    exact hh.trans hbound
  apply (le_of_mul_le_mul_left (a:=(B.card:ℝ)) _ hb)
  linarith only [hh',hi,h₁',h₂']
end GreenMidpointBohr

namespace GreenMidpointBohr
open Finset Real Erdos142Spectrum
open scoped Classical BigOperators
variable {N : ℕ} [NeZero N]
theorem physical_chang (A B : Finset (ZMod N)) (F : Finset (ZMod N)) {r : ℝ} (hr : 0 < r)
    (hreg : regular F r) {k : ℕ} (hk : 0 < k) (ha : 0 < A.card)
    (hbudget : 16*log ((B.card:ℝ)/A.card) < (1/2:ℝ)^2*k)
    (hbuffer : ∀ a ∈ A, ∀ w : Fin k → box F r, a-(∑ i,(w i : ZMod N)) ∈ B) :
    ∃ L : Finset (AddChar (ZMod N) ℂ), L.card < k ∧
      ∀ {e s : ℝ}, 0 ≤ e → e ≤ (100*(F.card:ℝ))⁻¹ → 0 ≤ s →
      ∀ z ∈ box F (e*r), z ∈ bohr L s → ∀ ψ ∈ spectrum A (1/2), ‖ψ z-1‖ ≤ 1600*F.card*e+2*L.card*s := by
  obtain ⟨L,hL,hnear⟩ := smoothed_cover A B (box F r) k ha (box_pos F hr.le) hk hbudget hbuffer
  refine ⟨L,hL,?_⟩
  intro e s he hsmall hs z hz hzL ψ hψ
  apply near_span_period hs hzL _ (hnear ψ hψ)
  intro χ hχ
  exact physical_period F hr he hsmall hreg hz χ (by change (1/8:ℝ)*(box F r).card < _ at hχ; linarith)
end GreenMidpointBohr

namespace GreenMidpointBohr
open Real Finset Erdos142Spectrum Erdos142Sampling
open scoped Classical Pointwise
variable {N : ℕ} [NeZero N]
theorem physical_relative (A P W : Finset (ZMod N)) (ha : A.Nonempty)
    (F : Finset (ZMod N)) {r : ℝ} (hr : 0 ≤ r) {K j q d : ℕ} (hK : 0 < K) (hj : 2 ≤ j) (hq : 0 < q)
    (hd : 64*(log 4+((j*q^2:ℕ):ℝ)*log (K:ℝ)) < d)
    {y : ℝ} (hy : 0 < y) (hyreg : regular F y) (B : Finset (ZMod N))
    (hbsize : (B.card:ℝ) ≤ 2*(box F r).card)
    (hbuf : ∀ x ∈ box F r, ∀ w : Fin d → box F y, x-(∑ i,(w i : ZMod N)) ∈ B)
    (hadd : (A+box F r).card ≤ K*A.card) :
    ∃ T : Finset (ZMod N), ∃ L : Finset (AddChar (ZMod N) ℂ), 0 < T.card ∧ L.card < d ∧ T ⊆ box F (2*r) ∧
      (∀ t ∈ T,∀ D ⊆ W,(∀ x ∈ D,x+t ∈ W) →
        (∑ x ∈ D, |convolution A P (x+t)-convolution A P x|^j) ≤ 8*W.card*(2*exp 1/(q:ℝ))^j) ∧
      ∀ {e w : ℝ}, 0 ≤ e → e ≤ (100*(F.card:ℝ))⁻¹ → 0 ≤ w →
        ∀ z ∈ box F (e*y),z ∈ bohr L w → ∀ ψ ∈ spectrum T (1/2), ‖ψ z-1‖ ≤ 1600*F.card*e+2*L.card*w := by
  classical
  let R := box F r
  let k := j*q^2
  have hA := Finset.card_pos.mpr ha
  have hR : R.Nonempty := card_pos.mp (box_pos F hr)
  have hRc := Finset.card_pos.mpr hR
  obtain ⟨U,hUR,hcount,hper⟩ := window_periods A P R W ha hR hj hq
  have hcan : R.card ≤ 2*K^k*U.card := by
    have hp := Nat.pow_le_pow_left hadd k
    rw [mul_pow] at hp
    change A.card^k*R.card ≤ 2*(A+R).card^k*U.card at hcount
    apply Nat.le_of_mul_le_mul_left (c:=A.card^k) _ (pow_pos hA k)
    nlinarith only [hcount,Nat.mul_le_mul_right U.card hp]
  have hU : 0 < U.card := by
    by_contra! h
    have hz : U.card=0 := by omega
    rw [hz,mul_zero] at hcan; omega
  have hUr : (0:ℝ) < U.card := by exact_mod_cast hU
  have hRr : (0:ℝ) < R.card := by exact_mod_cast hRc
  have hKr : (0:ℝ) < K := by exact_mod_cast hK
  have hratio : (2*R.card:ℝ)/U.card ≤ 4*(K:ℝ)^k := by
    apply (div_le_iff₀ hUr).mpr
    have hh : (R.card:ℝ) ≤ 2*(K:ℝ)^k*U.card := by exact_mod_cast hcan
    linarith only [hh]
  have hlog := Real.log_le_log (div_pos (by positivity : 0 < 2*(R.card:ℝ)) hUr) hratio
  rw [Real.log_mul (by norm_num) (pow_pos hKr _).ne',Real.log_pow] at hlog
  have hk : 16*log ((2*R.card:ℝ)/U.card) < (1/2:ℝ)^2*d := by
    change 64*(log 4+(k:ℝ)*log (K:ℝ)) < d at hd
    nlinarith only [hd,hlog]
  have hd₀ : 0 < d := by
    have hsub : (U.card:ℝ) ≤ R.card := by exact_mod_cast Finset.card_le_card hUR
    have hnon : 0 ≤ log ((2*R.card:ℝ)/U.card) := Real.log_nonneg ((one_le_div hUr).mpr (by linarith))
    by_contra! h; have hz : d=0 := by omega
    rw [hz,Nat.cast_zero,mul_zero] at hk; linarith
  have hBpos : (0:ℝ) < B.card := by
    obtain ⟨u,hu⟩ := card_pos.mp hU
    let zeroY : box F y := ⟨0,mem_filter.mpr ⟨mem_univ _,by simp [phase,hy.le]⟩⟩
    exact_mod_cast (card_pos.mpr ⟨_,hbuf u (hUR hu) (fun _ => zeroY)⟩)
  have hratioB := log_le_log (div_pos hBpos hUr) (div_le_div_of_nonneg_right hbsize hUr.le)
  obtain ⟨L,hL,hlocal⟩ := physical_chang U B F hy hyreg hd₀ hU (by linarith) (fun x hx => hbuf x (hUR hx))
  obtain ⟨u,hu⟩ := Finset.card_pos.mp hU
  let T := U.image (fun x => x-u)
  have hT : T.card=U.card := Finset.card_image_iff.mpr (fun _ _ _ _ h => sub_left_inj.mp h)
  refine ⟨T,L,hT ▸ hU,hL,?_,?_,?_⟩
  · intro t ht; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
    simpa only [sub_eq_add_neg,two_mul] using box_add (hUR hx) (box_neg (hUR hu))
  · intro t ht; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht; exact hper x hx u hu
  · intro e w he hsmall hw z hz hzL ψ hψ
    have hm : ‖mass T ψ‖=‖mass U ψ‖ := by
      change ‖mass (U.image (fun x => x-u)) ψ‖=_
      unfold mass
      rw [Finset.sum_image (fun _ _ _ _ h => sub_left_inj.mp h)]
      simp only [sub_eq_add_neg,AddChar.map_add_eq_mul,← Finset.sum_mul,norm_mul,ψ.norm_apply,mul_one]
    have hs : ψ ∈ spectrum U (1/2) := by
      have hh := (Finset.mem_filter.mp hψ).2
      change (1/2:ℝ)*T.card ≤ ‖mass T ψ‖ at hh
      rw [hm,hT] at hh
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩
    exact hlocal he hsmall hw z hz hzL ψ hs
end GreenMidpointBohr

namespace GreenMidpointBohr
open Finset Real
open scoped Classical BigOperators
variable {N : ℕ} [NeZero N]
lemma box_zero {F : Finset (ZMod N)} {r : ℝ} (hr : 0 ≤ r) : (0:ZMod N) ∈ box F r := by
  exact mem_filter.mpr ⟨mem_univ _,fun a _ => by simpa [phase] using hr⟩
lemma sum_box {I : Type*} (F : Finset (ZMod N)) (S : Finset I) (f : I→ZMod N) {r : ℝ}
    (hf : ∀i ∈ S, f i ∈ box F r) : ∑ i ∈ S, f i ∈ box F (S.card*r) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (box_zero (F:=F) (r:=0) (by norm_num))
  | @insert i S hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact box_add (hf _ (mem_insert_self _ _)) (ih (fun j hj=>hf j (mem_insert_of_mem hj)))
theorem physical_buffer (F : Finset (ZMod N)) {r y : ℝ} {k : ℕ} (hr : 0 < r) (hy : 0 ≤ y)
    (hF : F.Nonempty) (hreg : regular F r) (hk : (k:ℝ)*y ≤ r/(100*(F.card:ℝ))) :
    ∃ B : Finset (ZMod N), (B.card:ℝ) ≤ 2*(box F r).card ∧
      ∀ x ∈ box F r, ∀ w : Fin k → box F y, x-(∑ i,(w i : ZMod N)) ∈ B := by
  let e := (k:ℝ)*y/r
  have hd : (0:ℝ) < F.card := by exact_mod_cast hF.card_pos
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hsmall : e ≤ (100*(F.card:ℝ))⁻¹ := (div_le_iff₀ hr).mpr (by simpa only [div_eq_mul_inv,mul_comm r] using hk)
  have hu := (hreg e (by simpa [abs_of_nonneg he] using hsmall)).2
  rw [abs_of_nonneg he] at hu
  have h1 := mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ 100*(F.card:ℝ))
  rw [mul_inv_cancel₀ (by positivity)] at h1
  refine ⟨box F ((1+e)*r),hu.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)),?_⟩
  intro x hx w
  have h := sum_box F univ (fun i => (w i:ZMod N)) (fun i _ => (w i).property)
  have heq : (1+e)*r = r+k*y := by dsimp [e]; field_simp
  rw [heq,sub_eq_add_neg]
  apply box_add hx (box_neg _)
  simpa using h
end GreenMidpointBohr

namespace Erdos142SpectralWalk
open Finset Complex Erdos142Spectrum
open scoped ComplexConjugate Classical
variable {G : Type*} [Fintype G] [AddCommGroup G]
theorem walk_period_geometric (A B T : Finset G) (ha : 0 < A.card) (ht : 0 < T.card) (l : ℕ) {ε : ℝ} (he : 0 ≤ ε)
    (hl : 2*(1/2:ℝ)^l ≤ ε) {z : G} (hz : ∀ ψ ∈ spectrum T (1/2), ‖ψ z-1‖ ≤ ε) (x : G) :
    (A.card:ℝ)*‖walk T (density A B) l (x+z)-walk T (density A B) l x‖ ≤ ε*(Real.sqrt A.card*Real.sqrt B.card) := by
  have hc : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hTr : (0:ℝ) < T.card := by exact_mod_cast ht
  have hmul (ψ : AddChar G ℂ) : ‖multiplier T ψ‖ ≤ 1 := by
    rw [multiplier,norm_div,Complex.norm_natCast]
    apply (div_le_iff₀ hTr).mpr; simpa [mass,ψ.norm_apply] using norm_sum_le T (fun t => ψ t)
  have hweight (ψ : AddChar G ℂ) : ‖ψ z-1‖*‖multiplier T ψ‖^l ≤ ε := by
    by_cases hh : ψ ∈ spectrum T (1/2)
    · simpa using mul_le_mul (hz ψ hh) (pow_le_one₀ (norm_nonneg _) (hmul ψ)) (pow_nonneg (norm_nonneg _) l) he
    · have hs : ‖mass T ψ‖<(1/2)*T.card := by
        by_contra! h; exact hh (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      have hw : ‖multiplier T ψ‖ ≤ 1/2 := by rw [multiplier,norm_div,Complex.norm_natCast]; exact (div_le_iff₀ hTr).mpr hs.le
      have hchar : ‖ψ z-1‖ ≤ 2 := by convert norm_sub_le (ψ z) (1:ℂ) using 1; norm_num [ψ.norm_apply]
      exact (mul_le_mul hchar (pow_le_pow_left₀ (norm_nonneg _) hw _) (pow_nonneg (norm_nonneg _) _) (by norm_num)).trans hl
  let F := walk T (density A B) l
  have hrep : (Fintype.card G:ℂ)*A.card*(F (x+z)-F x) =
      ∑ ψ : AddChar G ℂ, (ψ x*mass A ψ*conj (mass B ψ))*((ψ z-1)*(multiplier T ψ)^l) := by
    rw [mul_sub,walk_invert _ _ _ ha ht,walk_invert _ _ _ ha ht,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro ψ _; rw [AddChar.map_add_eq_mul]; ring
  have hnorm := congrArg norm hrep
  simp only [norm_mul,Complex.norm_natCast] at hnorm
  have htriangle := norm_sum_le (univ : Finset (AddChar G ℂ)) (fun ψ => (ψ x*mass A ψ*conj (mass B ψ))*((ψ z-1)*(multiplier T ψ)^l))
  rw [← hnorm] at htriangle
  have hcap := Finset.sum_le_sum (s:=univ) (fun ψ _ => show
    ‖(ψ x*mass A ψ*conj (mass B ψ))*((ψ z-1)*(multiplier T ψ)^l)‖ ≤ ε*(‖mass A ψ‖*‖mass B ψ‖) by
      simp only [norm_mul,ψ.norm_apply,one_mul,Complex.norm_conj,norm_pow]
      simpa only [mul_comm ε] using mul_le_mul_of_nonneg_left (hweight ψ) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  rw [←Finset.mul_sum] at hcap
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset (AddChar G ℂ)) (fun ψ => ‖mass A ψ‖) (fun ψ => ‖mass B ψ‖)
  rw [mass_parseval,mass_parseval,Real.sqrt_mul hc.le,Real.sqrt_mul hc.le] at hcs
  have heq : Real.sqrt (Fintype.card G)*Real.sqrt A.card*(Real.sqrt (Fintype.card G)*Real.sqrt B.card) =
      Fintype.card G*(Real.sqrt A.card*Real.sqrt B.card) := by
    calc
      _ = (Real.sqrt (Fintype.card G))^2*(Real.sqrt A.card*Real.sqrt B.card) := by ring
      _ = _ := by rw [Real.sq_sqrt hc.le]
  rw [heq] at hcs
  apply (mul_le_mul_iff_of_pos_left hc).mp
  nlinarith only [htriangle.trans (hcap.trans (mul_le_mul_of_nonneg_left hcs he))]
end Erdos142SpectralWalk

namespace GreenMidpointBohr
open Real Finset Erdos142Spectrum Erdos142Sampling
open scoped Classical Pointwise
variable {N : ℕ} [NeZero N]
end GreenMidpointBohr



namespace GreenMidpointBohr
open Finset Real Erdos142Spectrum GreenMidpointCharacter
open scoped Classical BigOperators
variable {N : ℕ} [NeZero N]
noncomputable def frequencies (L : Finset (AddChar (ZMod N) ℂ)) : Finset (ZMod N) :=
  L.map (AddChar.zmodAddEquiv.symm.toEmbedding)
lemma frequencies_card (L : Finset (AddChar (ZMod N) ℂ)) : (frequencies L).card=L.card := card_map _
theorem canonical_periods (L : Finset (AddChar (ZMod N) ℂ)) {r : ℝ} {x : ZMod N}
    (hx : x ∈ box (frequencies L) r) : x ∈ bohr L (2*Real.pi*r) := by
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  intro ψ hψ
  let a : ZMod N := AddChar.zmodAddEquiv.symm ψ
  have ha : a ∈ frequencies L := mem_map.mpr ⟨ψ,hψ,rfl⟩
  have hp := (mem_filter.mp hx).2 a ha
  have he : AddChar.zmodAddEquiv a=ψ := AddChar.zmodAddEquiv.apply_symm_apply ψ
  rw [←he]
  apply (norm_character_sub_one a x).trans
  exact mul_le_mul_of_nonneg_left (by simpa [phase_as_abs] using hp) (by positivity)
end GreenMidpointBohr

namespace GreenMidpointBohr
open Finset Real Erdos142Spectrum
open scoped BigOperators Classical
variable {N : ℕ} [NeZero N]
theorem extend_by_spectrum (F : Finset (ZMod N)) (hF : F.Nonempty) (L : Finset (AddChar (ZMod N) ℂ))
    {e w : ℝ} (he : 0 < e) (hw : 0 < w) (P : ZMod N → Prop)
    (hp : ∀ z ∈ box F e,z ∈ bohr L w → P z) :
    ∃ F' : Finset (ZMod N), F ⊆ F' ∧ F'.card ≤ F.card+L.card ∧
      ∃ r : ℝ, min e (w/(2*π))/2 ≤ r ∧ r ≤ min e (w/(2*π)) ∧ regular F' r ∧
        ∀ z ∈ box F' r, P z := by
  let F' := F∪frequencies L
  have hsub : F ⊆ F' := subset_union_left
  have hcard : F'.card ≤ F.card+L.card := by simpa only [F',frequencies_card] using card_union_le F (frequencies L)
  have hs : 0 < min e (w/(2*π)) := lt_min he (by positivity)
  obtain ⟨r,hlo,hhi,hreg⟩ := regular_dilate F' (hF.mono hsub) hs
  refine ⟨F',hsub,hcard,r,hlo,hhi,hreg,?_⟩
  intro z hz
  have hx := (box_union_freq F (frequencies L) r)
  change z ∈ box (F∪frequencies L) r at hz
  rw [hx] at hz
  obtain ⟨hzF,hzL⟩ := mem_inter.mp hz
  apply hp z (box_mono F (hhi.trans (min_le_left _ _)) hzF)
  apply Erdos142Spectrum.bohr_mono L _ (canonical_periods L hzL)
  have hh := (le_div_iff₀ (by positivity : 0 < 2*π)).mp (hhi.trans (min_le_right _ _))
  linarith
end GreenMidpointBohr

namespace GreenMidpointCosts
open Real
end GreenMidpointCosts

namespace Erdos142RectTransfer
open Finset Real Erdos142Sampling
open scoped Classical BigOperators
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
end Erdos142RectTransfer

namespace GreenMidpointBohr
open Finset Real Erdos142Spectrum Erdos142Sampling Erdos142RectTransfer GreenMidpointCosts
open scoped Classical Pointwise
variable {N : ℕ} [NeZero N]
end GreenMidpointBohr

namespace Erdos142RectTransfer
open Finset Real Erdos142Sampling
open scoped Classical BigOperators
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
noncomputable def crossCorr (A T : Finset G) (Q:ℝ) (t d:G) := Q/((A.card:ℝ)*T.card)*(∑a ∈ T,flagSet A (a+(t+d)))
end Erdos142RectTransfer

namespace GreenMidpointBohr
open Finset Real Erdos142Spectrum Erdos142Sampling Erdos142RectTransfer GreenMidpointCosts
open scoped Classical Pointwise
variable {N : ℕ} [NeZero N]
end GreenMidpointBohr

namespace GreenMidpointBohr
open Finset Real Erdos142Sampling Erdos142Spectrum
open scoped Classical Pointwise
variable {N:ℕ} [NeZero N]
theorem physical_pick (A P D W : Finset (ZMod N)) (ha : A.Nonempty) (hDpos : 0 < D.card) (F : Finset (ZMod N))
    {r s e v w ε η κ : ℝ} (hr : 0 ≤ r) (he : 0 ≤ e) (_hv : 0 ≤ v) (hw : 0 ≤ w)
    (hη : 0 ≤ η) {K j q d l : ℕ} (hK : 0 < K) (hj : 2 ≤ j) (hq : 0 < q)
    (hd : 64*(log 4+((j*q^2:ℕ):ℝ)*log (K:ℝ)) < d)
    {y₀ : ℝ} (hy₀ : 0 < y₀) (hreg : regular F y₀) (B : Finset (ZMod N))
    (hbsize : (B.card:ℝ) ≤ 2*(box F r).card)
    (hbuf : ∀ x ∈ box F r, ∀ w : Fin d → box F y₀, x-(∑ i,(w i : ZMod N)) ∈ B)
    (hadd : (A+box F r).card ≤ K*A.card) (hD : D ⊆ box F s)
    (hW : box F (s+e+(l:ℝ)*(2*r)) ⊆ W)
    (hshell : e/y₀ ≤ (100*(F.card:ℝ))⁻¹) (hsmall : 1600*F.card*(e/y₀) ≤ v)
    (hspec : v+2*d*w ≤ ε)
    (hbase : (1-κ:ℝ)*D.card ≤ ∑ x ∈ D,convolution A P x)
    (herror : 8*(W.card:ℝ)*((l:ℝ)*(2*exp 1/q))^j ≤ D.card*η^j) :
    ∃ T : Finset (ZMod N), ∃ L : Finset (AddChar (ZMod N) ℂ), 0 < T.card ∧ L.card < d ∧
      (∀ z ∈ box F e,z ∈ bohr L w → ∀ ψ ∈ spectrum T (1/2),‖ψ z-1‖ ≤ ε) ∧
      ∃ u:ZMod N,1-κ-η ≤ realWalk T (Erdos142RectTransfer.flagSet P) l u := by
  obtain ⟨T,L,hT,hL,hTr,hnear,hper⟩ := physical_relative A P W ha F hr hK hj hq hd hy₀ hreg B hbsize hbuf hadd
  let f := convolution A P
  let g := realWalk T f l
  let C (i : ℕ) := box F (s+e+(i:ℝ)*(2*r))
  have hCW (i : ℕ) (hi : i ≤ l) : C i ⊆ W := (box_mono F (by
    have h' : (i:ℝ) ≤ l := by exact_mod_cast hi
    nlinarith only [mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ 2*r)])).trans hW
  have hnext i (x : ZMod N) (hx : x ∈ C i) t (ht : t ∈ T) : x+t ∈ C (i+1) := by
    have hh := box_add hx (hTr ht)
    dsimp [C] at hh ⊢
    convert hh using 2; push_cast; ring
  have hcost i (hi : i < l) t (ht : t ∈ T) :=
    hnear t ht (C i) (hCW i hi.le) (fun x hx => hCW (i+1) (by omega) (hnext i x hx t ht))
  have hmoment := window_walk C T hT f j l (by omega) (fun i _ => hnext i) hcost
  rw [mul_pow] at herror
  have htotal : (∑ x ∈ C 0,|g x-f x|^j) ≤ D.card*η^j := by
    change (∑ x ∈ C 0,|g x-f x|^j) ≤ _ at hmoment
    nlinarith only [hmoment,herror]
  have hC₀ : C 0=box F (s+e) := by simp [C]
  rw [hC₀] at htotal
  have h₀ : D ⊆ box F (s+e) := hD.trans (box_mono F (by linarith))
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg h₀ (fun x _ _ => pow_nonneg (abs_nonneg (g x-f x)) j)
  have h₁ := sum_abs_cap D (fun x => g x-f x) (by omega : 0 < j) hη (hsub.trans htotal)
  refine ⟨T,L,hT,hL,?_,?_⟩
  · intro z hz hzL ψ hψ
    have hh := hper (div_nonneg he hy₀.le) hshell hw z (by rwa [div_mul_cancel₀ _ hy₀.ne']) hzL ψ hψ
    have hc : (L.card:ℝ) ≤ d := by exact_mod_cast hL.le
    nlinarith only [hh,hspec,hsmall,mul_le_mul_of_nonneg_right hc hw]
  · obtain ⟨u,_,hu⟩ := (univ : Finset (ZMod N)).exists_max_image (realWalk T (Erdos142RectTransfer.flagSet P) l) univ_nonempty
    refine ⟨u,?_⟩
    let M := realWalk T (Erdos142RectTransfer.flagSet P) l u
    have hAc : (0:ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr ha
    have hDc : (0:ℝ) < D.card := by exact_mod_cast hDpos
    have hg x : g x ≤ M := by
      change realWalk T (convolution A P) l x ≤ M
      rw [Erdos142RectTransfer.walk_conv]; apply (div_le_iff₀ hAc).mpr
      have hh := Finset.sum_le_sum (s:=A) (fun a _ => hu (x+a) (mem_univ _))
      simpa only [Finset.sum_const,nsmul_eq_mul,mul_comm] using hh
    have hcap := Finset.sum_le_sum (s:=D) (fun x _ => hg x)
    have hdiff := Finset.sum_le_sum (s:=D) (fun x _ => show f x-g x ≤ |g x-f x| by linarith only [neg_le_abs (g x-f x)])
    rw [Finset.sum_sub_distrib] at hdiff
    simp only [Finset.sum_const,nsmul_eq_mul] at hcap
    change (1-κ:ℝ)*D.card ≤ ∑ x ∈ D,f x at hbase
    apply (mul_le_mul_iff_of_pos_right hDc).mp
    change (1-κ-η)*(D.card:ℝ) ≤ M*D.card
    nlinarith only [hbase,h₁,hdiff,hcap]
end GreenMidpointBohr

namespace Erdos142RectTransfer
open Finset Real Erdos142Spectrum Erdos142Sampling
open scoped Classical Pointwise
variable {G:Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
lemma cross_densifies (A V Z T : Finset G) (hA : 0 < A.card) (hV : 0 < V.card) (hT : 0 < T.card)
    (Q : ℝ) (hQ : 0 ≤ Q) (x t : G) (l : ℕ) {γ : ℝ} (hz : ∀ z ∈ Z,γ ≤ realWalk T (crossCorr A V Q t) l (x+z)) :
    ∃ u : G,γ*Z.card*A.card ≤ Q*smooth A Z u := by
  obtain ⟨u,_,hu⟩ := (univ : Finset G).exists_max_image (smooth A Z) univ_nonempty
  refine ⟨u,?_⟩
  have hAr : (0:ℝ) < A.card := by exact_mod_cast hA
  have hVr : (0:ℝ) < V.card := by exact_mod_cast hV
  let bound := Q/A.card*smooth A Z u
  have hsum (p : G) : (∑ z ∈ Z,crossCorr A V Q t (p+z)) ≤ bound := by
    unfold crossCorr
    rw [← Finset.mul_sum,Finset.sum_comm]
    have he a : (∑ z ∈ Z,flagSet A (a+(t+(p+z))))=smooth A Z (a+t+p) := by
      apply Finset.sum_congr rfl; intro z _; congr 1; abel
    simp_rw [he]
    have hh := Finset.sum_le_sum (s:=V) (fun a _ => hu (a+t+p) (mem_univ _))
    simp only [Finset.sum_const,nsmul_eq_mul] at hh
    apply (mul_le_mul_of_nonneg_left hh (div_nonneg hQ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))).trans
    apply le_of_eq; dsimp [bound]; field_simp
  have hb := walk_mono T hsum l x
  rw [walk_sum_shifts,walk_const T hT] at hb
  have hl := (Finset.sum_le_sum hz).trans hb
  simp only [Finset.sum_const,nsmul_eq_mul] at hl
  have hf := mul_le_mul_of_nonneg_right hl hAr.le
  dsimp [bound] at hf
  field_simp at hf
  nlinarith only [hf]
end Erdos142RectTransfer

namespace Erdos142RectTransfer
open Real Finset Erdos142Spectrum Erdos142Sampling
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
omit [Fintype G] in
lemma cross_eq (A V:Finset G) (Q:ℝ) (t x:G) :
    crossCorr A V Q t x = (Q/A.card)*convolution V A (t+x) := by
  unfold crossCorr; rw [conv_eq_avg]
  simp_rw [add_comm (t+x)]; ring
theorem cross_walk_period (A V T : Finset G) (ha : 0 < A.card) (hv : 0 < V.card) (ht : 0 < T.card)
    {Q ε δ : ℝ} (hQ : 0 ≤ Q) (he : 0 ≤ ε) (t:G) (l:ℕ) (hl : 2*(1/2:ℝ)^l ≤ ε)
    {z:G} (hz : ∀ ψ ∈ spectrum T (1/2),‖ψ z-1‖ ≤ ε)
    (hband : Q*ε*(sqrt V.card*sqrt A.card) ≤ (A.card:ℝ)*V.card*δ) (x:G) :
    |realWalk T (crossCorr A V Q t) l (x+z)-realWalk T (crossCorr A V Q t) l x| ≤ δ := by
  have hAr : (0:ℝ) < A.card := by exact_mod_cast ha
  have hVr : (0:ℝ) < V.card := by exact_mod_cast hv
  have h : crossCorr A V Q t = fun u => (Q/A.card)*convolution V A (t+u) := funext (cross_eq A V Q t)
  rw [h,walk_scale_shift,walk_scale_shift,←mul_sub,abs_mul,abs_of_nonneg (div_nonneg hQ hAr.le)]
  have hh := Erdos142SpectralWalk.walk_period_geometric V A T hv ht l he hl hz (t+x)
  rw [←complex_walk,←complex_walk,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hh
  rw [←add_assoc]
  have hh' := mul_le_mul_of_nonneg_left hh hQ
  apply (mul_le_mul_iff_of_pos_left (mul_pos hAr hVr)).mp
  calc
    _ = Q*((V.card:ℝ)*|realWalk T (convolution V A) l ((t+x)+z)-realWalk T (convolution V A) l (t+x)|) := by field_simp
    _ ≤ Q*(ε*(sqrt V.card*sqrt A.card)) := hh'
    _ ≤ _ := by linarith only [hband]
end Erdos142RectTransfer

namespace Erdos142RectTransfer
open Finset Real Erdos142Spectrum Erdos142Sampling
open scoped Classical BigOperators
variable {G:Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
theorem cross_walk_gain (A V P Z T : Finset G) (ha:0 < A.card) (hv:0 < V.card) (ht:0 < T.card)
    {Q ε σ : ℝ} (hQ:0 < Q) (he:0 < ε) (h1:ε ≤ 1) (hσ:0 ≤ σ) (t u:G) (l:ℕ)
    (hdec : 2*(1/2:ℝ)^l ≤ σ)
    (hband : Q*σ*(sqrt V.card*sqrt A.card) ≤ (A.card:ℝ)*V.card*(ε/16))
    (hpop : ∀ x ∈ P,1+3*ε/4 ≤ crossCorr A V Q t x)
    (hpeak : 1-ε/8 ≤ realWalk T (flagSet P) l u)
    (hspec : ∀z ∈ Z,∀ ψ ∈ spectrum T (1/2),‖ψ z-1‖ ≤ σ) :
    ∃ v:G, (1+ε/4)*Z.card*A.card ≤ Q*smooth A Z v := by
  have hmaj (x:G) : (1+3*ε/4)*flagSet P x ≤ crossCorr A V Q t x := by
    by_cases hx:x ∈ P
    · simpa [flagSet,hx] using hpop x hx
    · rw [show flagSet P x=0 by simp [flagSet,hx],mul_zero]
      unfold crossCorr
      apply mul_nonneg (div_nonneg hQ.le (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
      apply sum_nonneg; intro a _; unfold flagSet; split <;> norm_num
  have hmid := walk_mono T hmaj l u
  have heq : (fun x:G => (1+3*ε/4)*flagSet P x)=(fun x => (1+3*ε/4)*flagSet P (0+x)) := by simp
  rw [heq,walk_scale_shift,zero_add] at hmid
  apply cross_densifies A V Z T ha hv ht Q hQ.le u t l
  intro z hz
  have hh := cross_walk_period A V T ha hv ht hQ.le hσ t l hdec (hspec z hz) hband u
  have hbase := mul_le_mul_of_nonneg_left hpeak (by positivity : 0 ≤ 1+3*ε/4)
  nlinarith [hbase.trans hmid,(abs_le.mp hh).1,mul_nonneg he.le (sub_nonneg.mpr h1)]
end Erdos142RectTransfer

namespace GreenMidpointBohr
open Finset Real Erdos142Spectrum Erdos142Sampling Erdos142RectTransfer GreenMidpointCosts
open scoped Classical Pointwise
variable {N : ℕ} [NeZero N]
theorem sharp_increment (A V S T P W : Finset (ZMod N)) (F : Finset (ZMod N)) (hF:F.Nonempty)
    {Q ε r s e y σ : ℝ} (hQ : 0 < Q) (hε : 0 < ε) (h1 : ε ≤ 1) (hσ : 0 < σ) (hr : 0 < r) (he : 0 < e) (hy : 0 < y)
    (ha : 0 < A.card) (hV : 0 < V.card) (hS : 0 < S.card) (hT : 0 < T.card) {j q l d K H : ℕ}
    (hj : 2 ≤ j) (hq : 0 < q) (hK : 0 < K)
    (hrank : 64*(log 4+((j*q^2:ℕ):ℝ)*log K) < d)
    (hsize : 8*(H:ℝ) ≤ (2:ℝ)^j) (hdec : 2*(1/2:ℝ)^l ≤ σ)
    (hbudget : 768*(l:ℝ) ≤ ε*q)
    (hreg : regular F r) (hregY : regular F y) (hbuf : (d:ℝ)*y ≤ r/(100*F.card))
    (hadd : (S+box F r).card ≤ K*S.card) (hsub : T ⊆ box F s)
    (hwin : box F (s+e+(l:ℝ)*(2*r)) ⊆ W)
    (hband : Q*σ*(sqrt V.card*sqrt A.card) ≤ (A.card:ℝ)*V.card*(ε/16)) (hW : W.card ≤ H*T.card)
    (hshell : e/y ≤ (100*(F.card:ℝ))⁻¹) (hsmall : 1600*F.card*(e/y) ≤ σ/2)
    (t:ZMod N) (hpop : ∀ x ∈ P, 1+3*ε/4 ≤ crossCorr A V Q t x)
    (hbase : (1-ε/16)*((S.card:ℝ)*T.card) ≤ pairSum S T (flagSet P) 0) :
    ∃ F' : Finset (ZMod N), F ⊆ F' ∧ F'.card ≤ F.card+d ∧
      ∃ r' : ℝ, min e (σ/(4*(d+1))/(2*π))/2 ≤ r' ∧ r' ≤ e ∧ regular F' r' ∧
        ∃ u : ZMod N, (1+ε/4)*(box F' r').card*A.card ≤ Q*smooth A (box F' r') u := by
  classical
  let D := T.image (fun x=>-x)
  have hDc : D.card=T.card := card_image_iff.mpr (fun _ _ _ _ h=>neg_injective h)
  have hDs : D ⊆ box F s := by
    intro x hx; obtain ⟨v,hv,rfl⟩ := mem_image.mp hx; exact box_neg (hsub hv)
  have hKr : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hk0 : (0:ℝ) < K := by exact_mod_cast hK
  have hWr : (W.card:ℝ) ≤ H*D.card := by rw [hDc]; exact_mod_cast hW
  have herr : 8*(W.card:ℝ)*((l:ℝ)*(2*exp 1/q))^j ≤ D.card*(ε/64)^j := by
    have hqr : (0:ℝ) < q := by exact_mod_cast hq
    have hsmall' : (l:ℝ)*(2*exp 1/q) ≤ ε/128 := by
      rw [←mul_div_assoc]
      apply (div_le_iff₀ hqr).mpr
      nlinarith [mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le (Nat.cast_nonneg l)]
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsmall' j) (show 0 ≤ 8*(W.card:ℝ) by positivity)).trans
    rw [show ε/128=(1/2:ℝ)*(ε/64) by ring,mul_pow,←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [div_pow,one_pow,←mul_div_assoc,mul_one]
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [mul_le_mul_of_nonneg_right hsize (Nat.cast_nonneg D.card : (0:ℝ) ≤ D.card)])
  let w := σ/(4*(d+1))
  have hw : 0 < w := by dsimp [w]; positivity
  have hspec : σ/2+2*d*w ≤ σ := by
    dsimp [w]; field_simp; nlinarith [mul_nonneg hσ.le (Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  obtain ⟨B,hB,hshift⟩ := physical_buffer F hr hy.le hF hreg hbuf
  have hsR : (0:ℝ) < S.card := by exact_mod_cast hS
  have hbase' : (1-ε/16)*D.card ≤ ∑ x ∈ D,convolution S P x := by
    have hzero : (∑ x ∈ D,convolution S P x) = pairSum S T (flagSet P) 0/S.card := by
      simpa only [add_zero] using rect_convolution S T P 0
    rw [hzero,hDc]; apply (le_div_iff₀ hsR).mpr; linarith only [hbase]
  obtain ⟨R,L,hR,hL,hper,u,hu⟩ := physical_pick S P D W (card_pos.mp hS) (hDc ▸ hT) F hr.le he.le (by positivity) hw.le
    (by positivity) hK hj hq hrank hy hregY B hB hshift hadd hDs hwin hshell hsmall hspec hbase' herr
  let ok := fun z => ∀ ψ ∈ spectrum R (1/2),‖ψ z-1‖ ≤ σ
  obtain ⟨F',hFF,hcard,r',hlo,hhi,hreg',hz⟩ := extend_by_spectrum F hF L he hw ok hper
  refine ⟨F',hFF,hcard.trans (Nat.add_le_add_left hL.le _),r',hlo,hhi.trans (min_le_left _ _),hreg',?_⟩
  apply cross_walk_gain A V P (box F' r') R ha hV hR hQ hε h1 hσ.le t u l hdec hband hpop _ hz
  linarith only [hu,hε.le]
end GreenMidpointBohr

namespace GreenMidpointCosts
open Real
lemma density_cost {u X S : ℝ} (hu : 0 < u) (h1:u ≤ 1) (hx:0 ≤ X) (hs:u*X ≤ S) :
    ∃ K : ℕ, 0 < K ∧ 2*X ≤ K*S ∧ log K ≤ log 3+log (1/u) := by
  let K := ⌈2/u⌉₊
  have hk : 0 < K := Nat.ceil_pos.mpr (by positivity)
  have hlo : 2/u ≤ K := Nat.le_ceil _
  have hhi : (K:ℝ) < 2/u+1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨K,hk,?_,?_⟩
  · have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ hu).mp hlo) hx
    have hh' := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg K)
    linarith
  · have hcap : (K:ℝ) ≤ 3/u := by
      apply (le_div_iff₀ hu).mpr
      have hh := mul_le_mul_of_nonneg_right hhi.le hu.le
      rw [add_mul,div_mul_cancel₀ _ hu.ne',one_mul] at hh
      linarith
    have hh := log_le_log (by exact_mod_cast hk) hcap
    rw [log_div (by norm_num) hu.ne'] at hh
    rw [one_div,log_inv]; linarith
end GreenMidpointCosts

namespace GreenMidpointCosts
open Real
lemma binary_budget {u : ℝ} (hu : 2 ≤ u) :
    ∃ n : ℕ, 2 ≤ n ∧ u ≤ (2:ℝ)^n ∧ (n:ℝ) ≤ 4*log u+2 := by
  let n := ⌈2*log u⌉₊+1
  have hlog : 1/2 ≤ log u := (by linarith [Real.log_two_gt_d9] : (1/2:ℝ) ≤ log 2).trans
    (log_le_log (by norm_num) hu)
  have hh : 2*log u ≤ (⌈2*log u⌉₊:ℝ) := Nat.le_ceil _
  have hceil := Nat.ceil_lt_add_one (by linarith : 0 ≤ 2*log u)
  have hn : (n:ℝ)=(⌈2*log u⌉₊:ℝ)+1 := by simp [n]
  have hn2 : (2:ℝ) ≤ n := by linarith
  refine ⟨n,by exact_mod_cast hn2,?_,by linarith⟩
  apply (log_le_log_iff (by linarith) (by positivity)).mp
  rw [log_pow]
  have h2 := Real.log_two_gt_d9.le
  nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n)]
end GreenMidpointCosts

namespace GreenMidpointCosts
open Real
theorem density_band {Q A V a t ε : ℝ} (hQ : 0 < Q) (ha : 0 < a) (ht : 0 < t)
    (hA : A=a*Q) (hV : V=t*Q) :
    Q*(ε*sqrt (a*t)/16)*(sqrt V*sqrt A) = A*V*(ε/16) := by
  rw [hA,hV,sqrt_mul ha.le,sqrt_mul ht.le,sqrt_mul ha.le]
  calc
    _ = Q*ε/16*(sqrt a)^2*(sqrt t)^2*(sqrt Q)^2 := by ring
    _ = _ := by rw [sq_sqrt ha.le,sq_sqrt ht.le,sq_sqrt hQ.le]; ring
theorem smoothing_exponent {a t ε : ℝ} (ha : 0 < a) (hat : a ≤ 1) (ht : 0 < t) (htt : t ≤ 1)
    (he : 0 < ε) (h1 : ε ≤ 1) :
    ∃ l : ℕ, 2 ≤ l ∧ 2*(1/2:ℝ)^l ≤ ε*sqrt (a*t)/16 ∧
      (l:ℝ) ≤ 4*(log 32+log (1/ε)+(log (1/a)+log (1/t))/2)+2 := by
  have hprod : 0 < a*t := mul_pos ha ht
  have hroot : 0 < sqrt (a*t) := sqrt_pos.mpr hprod
  have hroot1 : sqrt (a*t) ≤ 1 := by
    apply (sqrt_le_iff).mpr
    exact ⟨zero_le_one,by nlinarith [mul_le_mul hat htt ht.le zero_le_one]⟩
  have hs : 0 < ε*sqrt (a*t) := mul_pos he hroot
  obtain ⟨l,hl,hpow,hcost⟩ := binary_budget (u:=32/(ε*sqrt (a*t))) ((le_div_iff₀ hs).mpr
    (by nlinarith [mul_le_mul h1 hroot1 hroot.le zero_le_one]))
  refine ⟨l,hl,?_,?_⟩
  · rw [div_pow,one_pow,←mul_div_assoc,mul_one]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith [(div_le_iff₀ hs).mp hpow]
  · rw [log_div (by norm_num) hs.ne',log_mul he.ne' hroot.ne',log_sqrt hprod.le,log_mul ha.ne' ht.ne'] at hcost
    simp only [one_div,log_inv]
    linarith
end GreenMidpointCosts

namespace GreenMidpointCosts
open Real
theorem select_dimension {K H l : ℕ} (hK:0 < K) (hH:0 < H) (hl:0 < l) {ε : ℝ} (he:0 < ε) (h1:ε ≤ 1) :
    ∃ j q d:ℕ, 2 ≤ j ∧ 0 < q ∧ 8*(H:ℝ) ≤ (2:ℝ)^j ∧ 768*(l:ℝ) ≤ ε*q ∧
      64*(log 4+((j*q^2:ℕ):ℝ)*log K) < d ∧
      (d:ℝ) ≤ 10^10*(4*log (8*(H:ℝ))+2)*(l:ℝ)^2*(1+log K)/ε^2 := by
  have hk' : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hh' : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  obtain ⟨j,hj,hsj,huj⟩ := binary_budget (by linarith : (2:ℝ) ≤ 8*H)
  let q := ⌈768*(l:ℝ)/ε⌉₊
  have hq : 0 < q := Nat.ceil_pos.mpr (by positivity)
  have hlq : 768*(l:ℝ)/ε ≤ q := Nat.le_ceil _
  have huq : (q:ℝ) < 768*l/ε+1 := Nat.ceil_lt_add_one (by positivity)
  let D : ℝ := 64*(log 4+((j*q^2:ℕ):ℝ)*log K)
  have hlog : 0 ≤ log (K:ℝ) := log_nonneg hk'
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hd := Nat.le_ceil D
  have hud := Nat.ceil_lt_add_one hD
  refine ⟨j,q,⌈D⌉₊+1,hj,hq,hsj,?_,?_,?_⟩
  · simpa only [mul_comm ε] using (div_le_iff₀ he).mp hlq
  · change D < ((⌈D⌉₊+1:ℕ):ℝ); push_cast; linarith
  have hqε : (q:ℝ)*ε ≤ 769*l := by
    have h := mul_le_mul_of_nonneg_right huq.le he.le
    rw [add_mul,div_mul_cancel₀ _ he.ne',one_mul] at h
    linarith
  have hsq := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) he.le) hqε 2
  rw [mul_pow,mul_pow] at hsq
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have H1 : 1 ≤ (4*log (8*(H:ℝ))+2)*(l:ℝ)^2 := one_le_mul_of_one_le_of_one_le (hj'.trans huj) (one_le_pow₀ hl')
  have hprod := mul_le_mul huj hsq (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by linarith : 0 ≤ 4*log (8*(H:ℝ))+2)
  have hprod' := mul_le_mul_of_nonneg_right hprod hlog
  have hlog4 := log_le_sub_one_of_pos (by norm_num : 0 < (4:ℝ))
  have hhD : ((⌈D⌉₊+1:ℕ):ℝ) ≤ D+2 := by push_cast; linarith
  apply (le_div_iff₀ (sq_pos_of_pos he)).mpr
  have hhD' := mul_le_mul_of_nonneg_right hhD (sq_nonneg ε)
  apply hhD'.trans
  dsimp [D]
  push_cast
  have herr : ε^2 ≤ 1 := by simpa using pow_le_pow_left₀ he.le h1 2
  have hle := mul_le_mul hlog4 herr (sq_nonneg _) (by norm_num : (0:ℝ) ≤ 4-1)
  have hpos := mul_nonneg (by linarith : 0 ≤ 4*log (8*(H:ℝ))+2) (mul_nonneg (sq_nonneg (l:ℝ)) hlog)
  nlinarith only [hprod',H1,herr,hle,hpos]
end GreenMidpointCosts

namespace GreenMidpointBohr
open Finset Real
open scoped Classical Pointwise BigOperators
variable {N:ℕ} [NeZero N]
lemma sum_subset_box (F:Finset (ZMod N)) (S:Finset (ZMod N)) {r h:ℝ} (hS:S ⊆ box F r) :
    S + box F h ⊆ box F (r+h) := by
  intro z hz
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hz
  exact box_add (hS ha) hb
lemma regular_outer (F:Finset (ZMod N)) {r h:ℝ} (hr:0 < r) (hh:0 ≤ h) (hF:F.Nonempty)
    (hreg:regular F r) (hsmall:h ≤ r/(100*F.card)) :
    ((box F (r+h)).card:ℝ) ≤ 2*(box F r).card := by
  have hd : (0:ℝ) < F.card := by exact_mod_cast hF.card_pos
  have he : 0 ≤ h/r := div_nonneg hh hr.le
  have he' : h/r ≤ (100*(F.card:ℝ))⁻¹ := (div_le_iff₀ hr).mpr (by simpa only [div_eq_mul_inv,mul_comm r] using hsmall)
  have hh' := (hreg (h/r) (by simpa [abs_of_nonneg he] using he')).2
  rw [show (1+h/r)*r=r+h by field_simp,abs_of_nonneg he] at hh'
  have hcap := mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ 100*(F.card:ℝ))
  rw [mul_inv_cancel₀ (by positivity)] at hcap
  exact hh'.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
theorem sampling_geometry (F:Finset (ZMod N)) (hf:F.Nonempty) {R s σ:ℝ} (hs:0 < s) (hsR:s ≤ R)
    (hσ:0 < σ) (hσ1:σ ≤ 1) (hR:regular F R) (hsreg:regular F s) (l d:ℕ) :
    ∃ r y e:ℝ, 0 < r ∧ 0 < y ∧ 0 < e ∧ regular F r ∧ regular F y ∧
      (d:ℝ)*y ≤ r/(100*F.card) ∧ e/y ≤ (100*(F.card:ℝ))⁻¹ ∧ 1600*F.card*(e/y) ≤ σ/2 ∧
      ((box F (R+r)).card:ℝ) ≤ 2*(box F R).card ∧
      ((box F (s+e+(l:ℝ)*(2*r))).card:ℝ) ≤ 2*(box F s).card ∧
      σ*s/(10000000000*(F.card:ℝ)^3*(l+1)*(d+1)) ≤ e ∧ e ≤ s := by
  have hd : (0:ℝ) < F.card := by exact_mod_cast hf.card_pos
  have hd1 : (1:ℝ) ≤ F.card := by exact_mod_cast hf.card_pos
  let r₀ := s/(1000*F.card*(l+1))
  obtain ⟨r,hrL,hrU,hrreg⟩ := regular_dilate F hf (show 0 < r₀ by dsimp [r₀]; positivity)
  have hr : 0 < r := lt_of_lt_of_le (by dsimp [r₀]; positivity) hrL
  let y₀ := r/(200*F.card*(d+1))
  obtain ⟨y,hyL,hyU,hyreg⟩ := regular_dilate F hf (show 0 < y₀ by dsimp [y₀]; positivity)
  have hy : 0 < y := lt_of_lt_of_le (by dsimp [y₀]; positivity) hyL
  let e := σ*y/(3200*F.card)
  have he : 0 < e := by dsimp [e]; positivity
  have hrC := (le_div_iff₀ (by positivity)).mp hrU
  have hyC := (le_div_iff₀ (by positivity)).mp hyU
  have heC : e/y=σ/(3200*F.card) := by dsimp [e]; field_simp
  refine ⟨r,y,e,hr,hy,he,hrreg,hyreg,?_,?_,?_,?_,?_,?_,?_⟩
  · apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg (mul_nonneg hd.le hy.le) (Nat.cast_nonneg d)]
  · rw [heC,inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hσ1 hd.le]
  · rw [heC]; field_simp; nlinarith
  · apply regular_outer F (hs.trans_le hsR) hr.le hf hR ((le_div_iff₀ (by positivity)).mpr ?_)
    nlinarith [mul_nonneg (mul_nonneg hr.le hd.le) (Nat.cast_nonneg l)]
  · rw [add_assoc]
    apply regular_outer F hs (by positivity) hf hsreg ((le_div_iff₀ (by positivity)).mpr ?_)
    have he' : e ≤ y := by dsimp [e]; apply (div_le_iff₀ (by positivity)).mpr; nlinarith [mul_le_mul_of_nonneg_right hσ1 hy.le,mul_le_mul_of_nonneg_right hd1 hy.le]
    have hy' : y ≤ r := by nlinarith [mul_le_mul_of_nonneg_right hd1 hy.le,mul_nonneg (mul_nonneg hd.le hy.le) (Nat.cast_nonneg d)]
    have ha := mul_le_mul_of_nonneg_right (he'.trans hy') hd.le
    nlinarith [mul_nonneg (mul_nonneg hr.le hd.le) (Nat.cast_nonneg l)]
  · dsimp [e]
    have hrL' : s ≤ 2*r*(1000*(F.card:ℝ)*(l+1)) := by
      apply (div_le_iff₀ (by positivity)).mp
      change r₀ ≤ 2*r; linarith
    have hyL' : r ≤ 2*y*(200*(F.card:ℝ)*(d+1)) := by
      apply (div_le_iff₀ (by positivity)).mp
      change y₀ ≤ 2*y; linarith
    have hh := hrL'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hyL' (by norm_num : (0:ℝ) ≤ 2)) (by positivity))
    have hh' := mul_le_mul_of_nonneg_left hh hσ.le
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hh' hd.le,mul_nonneg (mul_nonneg hσ.le hy.le) (show 0 ≤ (F.card:ℝ)^3*(l+1)*(d+1) by positivity)]
  · have he' : e ≤ y := by dsimp [e]; apply (div_le_iff₀ (by positivity)).mpr; nlinarith [mul_le_mul_of_nonneg_right hσ1 hy.le,mul_le_mul_of_nonneg_right hd1 hy.le]
    have hy' : y ≤ r := by nlinarith [mul_le_mul_of_nonneg_right hd1 hy.le,mul_nonneg (mul_nonneg hd.le hy.le) (Nat.cast_nonneg d)]

    exact (he'.trans hy').trans (by nlinarith [mul_le_mul_of_nonneg_right hd1 hr.le,mul_nonneg (mul_nonneg hr.le hd.le) (Nat.cast_nonneg l)])
end GreenMidpointBohr

namespace GreenMidpointCosts
open Real
theorem final_radius {σ s e r d L D : ℝ} (hσ : 0 < σ) (hs : 0 < s) (hs1 : s ≤ 1)
    (hd : 1 ≤ d) (hl : 1 ≤ L) (hD : 1 ≤ D)
    (he : σ*s/(10000000000*d^3*L*D) ≤ e)
    (hr : min e (σ/(4*D)/(2*π))/2 ≤ r) :
    σ*s/(20000000000*d^3*L*D) ≤ r := by
  have hd' : 0 < d := by linarith
  have hl' : 0 < L := by linarith
  have hD' : 0 < D := by linarith
  have h1 : 1 ≤ d^3*L := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd) hl
  have haux : σ*s/(10000000000*d^3*L*D) ≤ σ/(4*D)/(2*π) := by
    rw [div_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hu := mul_le_mul hs1 Real.pi_lt_four.le Real.pi_pos.le zero_le_one
    have hu' := mul_le_mul_of_nonneg_left hu (mul_nonneg hσ.le hD'.le)
    have hlo := mul_le_mul_of_nonneg_left h1 (mul_nonneg hσ.le hD'.le)
    nlinarith
  have hmin := le_min he haux
  apply le_trans _ hr
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  convert hmin using 1; field_simp; ring
end GreenMidpointCosts

namespace GreenMidpointBohr
open Real Finset GreenMidpointCosts Erdos142RectTransfer
open scoped Classical Pointwise BigOperators
variable {N : ℕ} [NeZero N]
set_option maxHeartbeats 1200000 in
theorem popular_increment (A V B S T P : Finset (ZMod N)) (F : Finset (ZMod N)) (hF:F.Nonempty)
    {R s ε a v α₁ α₂ : ℝ} (hs:0 < s) (hsR:s ≤ R) (hs1:s ≤ 1) (hR:regular F R) (hsreg:regular F s)
    (hε:0 < ε) (hε1:ε ≤ 1) (ha:0 < a) (ha1:a ≤ 1) (hv:0 < v) (hv1:v ≤ 1)
    (h₁:0 < α₁) (h₁1:α₁ ≤ 1) (h₂:0 < α₂) (h₂1:α₂ ≤ 1) (hB:B.Nonempty)
    (hA:(A.card:ℝ)=a*B.card) (hV:(V.card:ℝ)=v*B.card)
    (hS:S ⊆ box F R) (hT:T ⊆ box F s) (hSnum:α₁*(box F R).card ≤ S.card) (hTnum:α₂*(box F s).card ≤ T.card)
    (t:ZMod N) (hpop:∀ z ∈ P, 1+3*ε/4 ≤ crossCorr A V B.card t z)
    (hbase:(1-ε/16)*((S.card:ℝ)*T.card) ≤ pairSum S T (flagSet P) 0) :
    ∃ (F' : Finset (ZMod N)) (d l : ℕ) (r' : ℝ),
      F ⊆ F' ∧ F'.card ≤ F.card+d ∧ regular F' r' ∧ r' ≤ 1 ∧
      (d:ℝ) ≤ 10^10*(4*(log 8+log 3+log (1/α₂))+2)*(l:ℝ)^2*(1+log 3+log (1/α₁))/ε^2 ∧
      (l:ℝ) ≤ 4*(log 32+log (1/ε)+(log (1/a)+log (1/v))/2)+2 ∧
      ε*sqrt (a*v)/16*s/(20000000000*(F.card:ℝ)^3*(l+1)*(d+1)) ≤ r' ∧
      ∃ u:ZMod N,(1+ε/4)*(box F' r').card*A.card ≤ (B.card:ℝ)*smooth A (box F' r') u := by
  classical
  have hQ : (0:ℝ) < B.card := by exact_mod_cast hB.card_pos
  have ha' : 0 < A.card := by exact_mod_cast (show (0:ℝ) < A.card by rw [hA]; positivity)
  have hv' : 0 < V.card := by exact_mod_cast (show (0:ℝ) < V.card by rw [hV]; positivity)
  have hXR : (0:ℝ) < (box F R).card := by exact_mod_cast box_pos F (hs.trans_le hsR).le
  have hYs : (0:ℝ) < (box F s).card := by exact_mod_cast box_pos F hs.le
  have hS' : 0 < S.card := by exact_mod_cast (mul_pos h₁ hXR).trans_le hSnum
  have hT' : 0 < T.card := by exact_mod_cast (mul_pos h₂ hYs).trans_le hTnum
  obtain ⟨K,hK,hKsize,hKl⟩ := density_cost h₁ h₁1 hXR.le hSnum
  obtain ⟨H,hH,hHsize,hHl⟩ := density_cost h₂ h₂1 hYs.le hTnum
  obtain ⟨l,hl,hdec,hlog⟩ := smoothing_exponent ha ha1 hv hv1 hε hε1
  obtain ⟨j,q,d,hj,hq,hsize,hbgt,hd,hdup⟩ := select_dimension hK hH (by omega : 0 < l) hε hε1
  let σ := ε*sqrt (a*v)/16
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hroot : sqrt (a*v) ≤ 1 := (sqrt_le_iff).mpr ⟨zero_le_one,by nlinarith [mul_le_mul ha1 hv1 hv.le zero_le_one]⟩
  have hσ1 : σ ≤ 1 := by dsimp [σ]; nlinarith [mul_le_mul hε1 hroot (sqrt_nonneg _) zero_le_one]
  obtain ⟨r,y,e,hr,hy,he,hrreg,hyreg,hbuf,hshell,hsmall,hout,hwindow,hwidth,hes⟩ :=
    sampling_geometry F hF hs hsR hσ hσ1 hR hsreg l d
  have hadd : (S+box F r).card ≤ K*S.card := by
    exact_mod_cast (show ((S+box F r).card:ℝ) ≤ K*S.card from
      (Nat.cast_le.mpr (card_le_card (sum_subset_box F S hS))).trans (hout.trans hKsize))
  let W := box F (s+e+(l:ℝ)*(2*r))
  have hW : W.card ≤ H*T.card := by exact_mod_cast hwindow.trans hHsize
  have hbnd := density_band hQ ha hv hA hV (ε:=ε)
  obtain ⟨F',hsub,hcard,r',hrlo,hrhi,hreg,u,hu⟩ := sharp_increment A V S T P W F hF hQ hε hε1 hσ hr he hy ha' hv' hS' hT'
    hj hq hK hd hsize hdec hbgt hrreg hyreg hbuf hadd hT (Subset.rfl) hbnd.le hW hshell hsmall t hpop hbase
  refine ⟨F',d,l,r',hsub,hcard,hreg,hrhi.trans (hes.trans hs1),hdup.trans ?_,hlog,?_,u,hu⟩
  · apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    rw [log_mul (by norm_num) (by exact_mod_cast hH.ne' : (H:ℝ)≠0)]
    have hK0 : 0 ≤ 1+log (K:ℝ) := add_nonneg zero_le_one (log_nonneg (by exact_mod_cast hK))
    have hH0 : 0 ≤ log (H:ℝ) := log_nonneg (by exact_mod_cast hH : (1:ℝ) ≤ H)
    have hx : 0 ≤ log (8:ℝ) := log_nonneg (by norm_num)
    have hh : 4*(log 8+log (H:ℝ))+2 ≤ 4*(log 8+log 3+log (1/α₂))+2 := by linarith only [hHl]
    have hpos : 0 ≤ 4*(log 8+log 3+log (1/α₂))+2 := by linarith only [hh,hH0,hx]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 10^10)) (sq_nonneg (l:ℝ)))
      (by linarith only [hKl]) hK0 (by positivity)
  · apply final_radius hσ hs hs1 (by exact_mod_cast hF.card_pos) (by linarith only [Nat.cast_nonneg l (α:=ℝ)]) (by linarith only [Nat.cast_nonneg d (α:=ℝ)]) hwidth hrlo
end GreenMidpointBohr


namespace GreenMidpointCentered
open Finset Real Erdos142RectTransfer
open scoped Classical BigOperators
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
theorem cross_normalize (A V B : Finset G) {a v : ℝ} (ha:0 < a) (hv:0 < v) (hb:B.Nonempty)
    (hA:(A.card:ℝ)=a*B.card) (hV:(V.card:ℝ)=v*B.card) (x z:G) :
    crossCorr A V B.card x z = raw A V B a v (x+z) := by
  have hc : (0:ℝ) < B.card := by exact_mod_cast hb.card_pos
  unfold crossCorr raw
  rw [ov_flag_sum,hA,hV]
  have he (y:G) : flagSet A (y+(x+z)) = if x+z+y ∈ A then (1:ℝ) else 0 := by
    by_cases h:x+z+y ∈ A <;> simp [flagSet,add_comm y (x+z),h]
  simp_rw [he]
  field_simp
end GreenMidpointCentered
namespace Erdos142RectTransfer
open Finset Real
open scoped Classical BigOperators
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
omit [Fintype G] in
theorem popular_base (S T E : Finset G) (f:G→ℝ) {ε : ℝ}
    (hE : ∀ i ∈ S,∀j ∈ T,i-j ∈ E)
    (hbad : (∑ i ∈ S,∑ j ∈ T,if f (i-j) < 1+3*ε/4 then (1:ℝ) else 0) ≤ (ε/16)*S.card*T.card) :
    ∃ P ⊆ E, (∀ z ∈ P,1+3*ε/4 ≤ f z) ∧
      (1-ε/16)*((S.card:ℝ)*T.card) ≤ pairSum S T (flagSet P) 0 := by
  let P := E.filter (fun z => 1+3*ε/4 ≤ f z)
  refine ⟨P,filter_subset _ _,fun z hz=>(mem_filter.mp hz).2,?_⟩
  have hpair (i:G) (hi:i ∈ S) (j:G) (hj:j ∈ T) :
      flagSet P (i-j)+(if f (i-j) < 1+3*ε/4 then (1:ℝ) else 0)=1 := by
    by_cases h:f (i-j) < 1+3*ε/4
    · simp [P,flagSet,h,not_le.mpr h]
    · simp [P,flagSet,h,le_of_not_gt h,hE i hi j hj]
  have hh : pairSum S T (flagSet P) 0+(∑i ∈ S,∑j ∈ T,if f (i-j) < 1+3*ε/4 then (1:ℝ) else 0)=S.card*T.card := by
    unfold pairSum
    simp only [zero_add]
    rw [Finset.sum_comm,←sum_add_distrib]
    have hi (i:G) (hi:i ∈ S) : (∑j ∈ T,flagSet P (i-j))+(∑j ∈ T,if f (i-j) < 1+3*ε/4 then (1:ℝ) else 0)=T.card := by
      rw [←sum_add_distrib,sum_congr rfl (fun j hj=>hpair i hi j hj)]
      simp
    rw [sum_congr rfl hi]; simp
  linarith only [hh,hbad]
end Erdos142RectTransfer

namespace GreenMidpointCosts
open Real
private lemma extracted_size_log {a : ℝ} (ha:0 < a) (h1:a ≤ 1) (p:ℕ) :
    0 < a^p/4 ∧ a^p/4 ≤ 1 ∧ log (1/(a^p/4)) = log 4 + p*log (1/a) := by
  refine ⟨by positivity,?_,?_⟩
  · have h:=pow_le_one₀ ha.le h1 (n:=p); linarith
  · rw [one_div,log_inv,log_div (pow_pos ha _).ne' (by norm_num),log_pow,one_div,log_inv]
    ring
end GreenMidpointCosts
namespace GreenMidpointBohr
open Finset Real GreenMidpointCentered Erdos142RectTransfer GreenMidpointCosts
open scoped Classical BigOperators
variable {N:ℕ} [NeZero N]
theorem rectangle_increment (A V B S T : Finset (ZMod N)) (F:Finset (ZMod N)) (hF:F.Nonempty)
    {R s ε a v : ℝ} (hs:0 < s) (hsR:s ≤ R) (hs1:s ≤ 1) (hR:regular F R) (hsreg:regular F s)
    (hε:0 < ε) (h1:ε ≤ 1) (ha:0 < a) (ha1:a ≤ 1) (hv:0 < v) (hv1:v ≤ 1) (hB:B.Nonempty)
    (hA:(A.card:ℝ)=a*B.card) (hV:(V.card:ℝ)=v*B.card)
    {p:ℕ} (hS:S ⊆ box F R) (hT:T ⊆ box F s)
    (hSnum:a^p/4*(box F R).card ≤ S.card) (hTnum:v^p/4*(box F s).card ≤ T.card)
    (x:ZMod N)
    (hbad:(∑ i ∈ S,∑ j ∈ T, if raw A V B a v (x+i-j) < 1+3*ε/4 then (1:ℝ) else 0) ≤ (ε/16)*S.card*T.card) :
    ∃ (F':Finset (ZMod N)) (d l:ℕ) (r':ℝ),
      F ⊆ F' ∧ F'.card ≤ F.card+d ∧ regular F' r' ∧ r' ≤ 1 ∧
      (d:ℝ) ≤ 10^10*(4*(log 8+log 3+(log 4+p*log (1/v)))+2)*(l:ℝ)^2*(1+log 3+(log 4+p*log (1/a)))/ε^2 ∧
      (l:ℝ) ≤ 4*(log 32+log (1/ε)+(log (1/a)+log (1/v))/2)+2 ∧
      ε*sqrt (a*v)/16*s/(20000000000*(F.card:ℝ)^3*(l+1)*(d+1)) ≤ r' ∧
      ∃ u:ZMod N,(1+ε/4)*(box F' r').card*A.card ≤ (B.card:ℝ)*smooth A (box F' r') u := by
  have hcorr (z:ZMod N) := cross_normalize A V B ha hv hB hA hV x z
  obtain ⟨P,_,hpop,hbase⟩ := popular_base S T univ (crossCorr A V B.card x)
    (fun _ _ _ _ => mem_univ _) (by simpa only [hcorr,←add_sub_assoc] using hbad)
  obtain ⟨h₁,h₁1,hlog₁⟩ := extracted_size_log ha ha1 p
  obtain ⟨h₂,h₂1,hlog₂⟩ := extracted_size_log hv hv1 p
  have h := popular_increment A V B S T P F hF hs hsR hs1 hR hsreg hε h1 ha ha1 hv hv1 h₁ h₁1 h₂ h₂1 hB
    hA hV hS hT hSnum hTnum x hpop hbase
  simpa only [hlog₁,hlog₂] using h
end GreenMidpointBohr

namespace GreenMidpointBohr
open Finset Real
open scoped BigOperators Classical
variable {N:ℕ} [NeZero N]
omit [NeZero N] in
theorem extend_delta (F D : Finset (ZMod N)) (h : F ⊆ D) {n:ℕ} (hc:D.card ≤ F.card+n) :
    ∃ Δ : Finset (ZMod N), F∪Δ=D ∧ Δ.card ≤ n := by
  refine ⟨D\F,?_,?_⟩
  · ext x; simp only [mem_union,mem_sdiff]; constructor
    · rintro (hx|⟨hx,_⟩) <;> first | exact h hx | exact hx
    · intro hx; by_cases hh:x ∈ F <;> simp [hh,hx]
  · rw [card_sdiff_of_subset h]; omega
omit [NeZero N] in
theorem shift_density_eq (A B : Finset (ZMod N)) (u : ZMod N) :
    Erdos142RectTransfer.smooth A B u = ((A.image (·-u)∩B).card:ℝ) := by
  classical
  unfold Erdos142RectTransfer.smooth Erdos142RectTransfer.flagSet
  simp
  congr 1
  ext x
  simp only [mem_filter,mem_inter,mem_image]
  constructor
  · rintro ⟨hx,hA⟩
    exact ⟨⟨u+x,hA,by abel⟩,hx⟩
  · rintro ⟨⟨a,ha,rfl⟩,hx⟩
    exact ⟨hx,by simpa [add_comm] using ha⟩
end GreenMidpointBohr


namespace GreenMidpointBohr
open Finset Real GreenMidpointCosts Erdos142RectTransfer
open scoped Classical BigOperators
variable {N : ℕ} [NeZero N]
theorem desk_gain (F : Finset (ZMod N)) (r : ℝ) (hr : 0 ≤ r)
    (A B : Finset (ZMod N)) (hB:B.Nonempty) (u : ZMod N)
    {a α κ ε : ℝ} (ha:0 < a) (hα:0 < α) (hκ:0 < κ) (hκ1:κ ≤ 1)
    (hA:(A.card:ℝ)=a*B.card) (hnear:(1-κ/1024)*α ≤ a) (he:3*κ/4/128 ≤ ε)
    (h:(1+ε/4)*(box F r).card*A.card ≤ (B.card:ℝ)*smooth A (box F r) u) :
    (1+κ/4096)*α ≤ ((A.image (·-u) ∩ box F r).card:ℝ)/(box F r).card := by
  have hQ : (0:ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hX : (0:ℝ) < (box F r).card := by exact_mod_cast box_pos F hr
  rw [hA,shift_density_eq] at h
  apply recover_gain hα hκ hκ1 hnear
  apply (le_div_iff₀ hX).mpr
  apply (le_of_mul_le_mul_left _ hQ)
  apply le_trans _ h
  have hfactor := mul_le_mul_of_nonneg_right (show 1+3*κ/4/512 ≤ 1+ε/4 by linarith) (show 0 ≤ a*(box F r).card*B.card by positivity)
  linarith only [hfactor]
end GreenMidpointBohr

namespace GreenMidpointBohr
open Finset Real GreenMidpointCentered Erdos142RectTransfer
open scoped Classical BigOperators
variable {N:ℕ} [NeZero N]
theorem increment_from_packet (F:Finset (ZMod N)) (hf:F.Nonempty)
    {r R s ε a v:ℝ} (hr:0 < r) (hr1:r ≤ 1) (hs:0 < s) (hsR:s ≤ R)
    (hRreg:regular F R) (hsreg:regular F s)
    (hfloor:r/(4000000*(F.card:ℝ)^2) ≤ s) (hcap:R ≤ r/(1000*F.card))
    (hε:0 < ε) (h1:ε ≤ 1) (ha:0 < a) (ha1:a ≤ 1) (hv:0 < v) (hv1:v ≤ 1)
    (A V B : Finset (ZMod N)) (hB:B.Nonempty)
    (hA:(A.card:ℝ)=a*B.card) (hV:(V.card:ℝ)=v*B.card) (p:ℕ)
    (hp:∃ z:ZMod N,∃ X ⊆ box F R,∃ Y ⊆ box F s,
      a^p/4*(box F R).card ≤ X.card ∧ v^p/4*(box F s).card ≤ Y.card ∧
      (∑ i ∈ X,∑ j ∈ Y, if raw A V B a v (z+i-j) < 1+3*ε/4 then (1:ℝ) else 0) ≤ (ε/16)*X.card*Y.card) :
    ∃ (Δ:Finset (ZMod N)) (d l:ℕ) (r':ℝ) (u:ZMod N),
      Δ.card ≤ d ∧ 0 < r' ∧ r' ≤ 1 ∧ regular (F∪Δ) r' ∧
      (d:ℝ) ≤ 10^10*(4*(log 8+log 3+(log 4+p*log (1/v)))+2)*(l:ℝ)^2*(1+log 3+(log 4+p*log (1/a)))/ε^2 ∧
      (l:ℝ) ≤ 4*(log 32+log (1/ε)+(log (1/a)+log (1/v))/2)+2 ∧
      r*exp (-(log (1280000000000000000:ℝ)+5*log F.card+log (l+1:ℝ)+log (d+1:ℝ)+log (1/ε)+(log (1/a)+log (1/v))/2)) ≤ r' ∧
      (1+ε/4)*(box (F∪Δ) r').card*A.card ≤ (B.card:ℝ)*smooth A (box (F∪Δ) r') u := by
  have hf1:(1:ℝ) ≤ F.card := by exact_mod_cast hf.card_pos
  have hf0:(0:ℝ) < F.card := by linarith
  have hs1:s ≤ 1 := hsR.trans (hcap.trans ((div_le_self hr.le (by linarith)).trans hr1))
  obtain ⟨z,X,hX,Y,hY,hx,hy,hh⟩ := hp
  obtain ⟨D,d,l,r',hFD,hDc,hreg,hrhi,hd,hl,hwidth,u,hu⟩ :=
    rectangle_increment A V B X Y F hf hs hsR hs1 hRreg hsreg hε h1 ha ha1 hv hv1 hB hA hV hX hY hx hy z hh
  obtain ⟨Δ,hΔ,hcard⟩ := extend_delta F D hFD hDc
  have hh' := GreenMidpointCosts.radius_loss hr hε ha hv hf0 (by positivity : 0 < (l:ℝ)+1) (by positivity : 0 < (d:ℝ)+1) hfloor hwidth
  rw [←hΔ] at hu hreg
  exact ⟨Δ,d,l,r',u,hcard,lt_of_lt_of_le (by positivity) hh',hrhi,hreg,hd,hl,hh',hu⟩
end GreenMidpointBohr


namespace GreenMidpointBohr
open Finset Real GreenMidpointCentered GreenMidpointCosts
open scoped Classical BigOperators
variable {N:ℕ} [NeZero N]
def localGain (F:Finset (ZMod N)) (A:Finset (ZMod N)) (r α κ ε a v:ℝ) (p:ℕ) : Prop :=
  ∃ (Δ:Finset (ZMod N)) (d l:ℕ) (r':ℝ) (u:ZMod N),
    Δ.card ≤ d ∧ 0 < r' ∧ r' ≤ 1 ∧ regular (F∪Δ) r' ∧
    (d:ℝ) ≤ 10^10*(4*(log 8+log 3+(log 4+p*log (1/v)))+2)*(l:ℝ)^2*(1+log 3+(log 4+p*log (1/a)))/ε^2 ∧
    (l:ℝ) ≤ 4*(log 32+log (1/ε)+(log (1/a)+log (1/v))/2)+2 ∧
    r*exp (-(log (1280000000000000000:ℝ)+5*log F.card+log (l+1:ℝ)+log (d+1:ℝ)+log (1/ε)+(log (1/a)+log (1/v))/2)) ≤ r' ∧
    (1+κ/4096)*α ≤ ((A.image (·-u) ∩ box (F∪Δ) r').card:ℝ)/(box (F∪Δ) r').card
theorem gain_from_up (F:Finset (ZMod N)) (hf:F.Nonempty) {r κ L a v α:ℝ} (hr:0 < r) (hr1:r ≤ 1)
    (hreg:regular F r) (A V B S:Finset (ZMod N)) (hS:S ⊆ box F r) (hs:S.Nonempty) (hb:B.Nonempty)
    (ha:0 < a) (ha1:a ≤ 1) (hv:0 < v) (hv1:v ≤ 1) (hA:(A.card:ℝ)=a*B.card) (hV:(V.card:ℝ)=v*B.card)
    (hα:0 < α) (hκ:0 < κ) (hκ1:κ ≤ 1) (hnear:(1-κ/1024)*α ≤ a)
    (hgap:(1+3*κ/4)*a ≤ pairDensity S V A) (hL:0 ≤ L) (hlog:log (((box F r).card:ℝ)/S.card) ≤ L) :
    let η:=3*κ/4
    ∃ p:ℕ,(p:ℝ) ≤ 16*L/η+4096*log (8192/η)/η+6 ∧ localGain F A r α κ (η/8) a v p := by
  let η:=3*κ/4
  have hη:0 < η := by dsimp [η]; positivity
  have hη1:η ≤ 1 := by dsimp [η]; linarith
  obtain ⟨R,s,hR,hs',hsR,hRR,hrs,hfloor,hcap,p,hp,hrect⟩ :=
    up_packet F hf hr hreg A V B S hS hs hb ha hv hA hV hη hη1 hgap hL hlog
  obtain ⟨Δ,d,l,r',u,hd,hr',hr1',hreg',hrank,hl,hwidth,hu⟩ :=
    increment_from_packet F hf hr hr1 hs' hsR hRR hrs hfloor hcap (by positivity : 0 < η/8) (by linarith)
      ha ha1 hv hv1 A V B hb hA hV p hrect
  exact ⟨p,hp,Δ,d,l,r',u,hd,hr',hr1',hreg',hrank,hl,hwidth,
    desk_gain _ _ hr'.le A B hb u ha hα hκ hκ1 hA hnear (by dsimp [η]; linarith) hu⟩
end GreenMidpointBohr

namespace GreenMidpointBohr
open Finset Real GreenMidpointCentered GreenMidpointCosts
open scoped Classical BigOperators
variable {N:ℕ} [NeZero N]
theorem gain_from_signed (F:Finset (ZMod N)) (hf:F.Nonempty) {r R₀ κ L a v α:ℝ} (hr:0 < r) (hr1:r ≤ 1)
    (hreg:regular F r) (hR₀:0 < R₀) (hreg₀:regular F R₀)
    (A V S:Finset (ZMod N)) (hS:S ⊆ box F r) (hs:S.Nonempty) (hA':A ⊆ box F R₀) (hV':V ⊆ box F R₀)
    (ha:0 < a) (ha1:a ≤ 1) (hv:0 < v) (hv1:v ≤ 1) (hA:(A.card:ℝ)=a*(box F R₀).card) (hV:(V.card:ℝ)=v*(box F R₀).card)
    (hα:0 < α) (hκ:0 < κ) (hκ1:κ ≤ 1) (hnear:(1-κ/1024)*α ≤ a) (hne':(1-κ/1024)*α ≤ v)
    (hsep:r ≤ (3*κ/4)*min a v*R₀/(100000*(F.card:ℝ)))
    (hgap:(3*κ/4)*a ≤ |pairDensity S V A-a|) (hL:0 ≤ L) (hlog:log (((box F r).card:ℝ)/S.card) ≤ L) :
    let η:=3*κ/4
    ∃ p:ℕ,(p:ℝ) ≤ (20/η)*(4*L+4096*log (8192/η)/η+6) ∧
      (localGain F A r α κ (η/128) a a p ∨ localGain F V r α κ (η/128) v v p) := by
  let η:=3*κ/4
  have hη:0 < η := by dsimp [η]; positivity
  have hη1:η ≤ 1 := by dsimp [η]; linarith
  let B:=box F R₀
  have hb:B.Nonempty := card_pos.mp (box_pos F hR₀.le)
  obtain ⟨R,s,hR,hs',hsR,hRR,hrs,hfloor,hcap,D,b,hwhich,p,hp,hrect⟩ :=
    signed_packet F hf hr hreg hR₀ hreg₀ A V S hS hs hA' hV' ha ha1 hv hv1 hA hV hη hη1 hsep hgap hL hlog
  have go (hb0:0 < b) (hb1:b ≤ 1) (hD:(D.card:ℝ)=b*B.card) (hne:(1-κ/1024)*α ≤ b) : localGain F D r α κ (η/128) b b p := by
    obtain ⟨Δ,d,l,r',u,hd,hr',hr1',hreg',hrank,hl,hwidth,hu⟩ :=
      increment_from_packet F hf hr hr1 hs' hsR hRR hrs hfloor hcap (by positivity : 0 < η/128) (by linarith)
        hb0 hb1 hb0 hb1 D D B hb hD hD p hrect
    exact ⟨Δ,d,l,r',u,hd,hr',hr1',hreg',hrank,hl,hwidth,
      desk_gain _ _ hr'.le D B hb u hb0 hα hκ hκ1 hD hne le_rfl hu⟩
  refine ⟨p,hp,?_⟩
  rcases hwhich with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl (go ha ha1 hA hnear)
  · exact Or.inr (go hv hv1 hV hne')
end GreenMidpointBohr

namespace GreenMidpointBohr
open Finset Real GreenMidpointCosts
open scoped Classical BigOperators
variable {N:ℕ} [NeZero N]
def boundedGain (F:Finset (ZMod N)) (A:Finset (ZMod N)) (r α κ k L t C:ℝ) : Prop :=
  ∃ Δ:Finset (ZMod N),∃ r':ℝ,∃ u:ZMod N,
    0 < r' ∧ r' ≤ 1 ∧ regular (F∪Δ) r' ∧ (Δ.card:ℝ) ≤ C*k^46*L^11 ∧
    r*exp (-(C*(k*t+k^6*L^2))) ≤ r' ∧
    (1+κ/4096)*α ≤ ((A.image (·-u) ∩ box (F∪Δ) r').card:ℝ)/(box (F∪Δ) r').card
theorem gain_cost (F:Finset (ZMod N)) (A:Finset (ZMod N)) {r α κ ε a v C k L t M:ℝ}
    {p:ℕ} (hr:0 < r) (hC:1 ≤ C) (hk:1 ≤ k) (hL:1 ≤ L) (ht:0 ≤ t)
    (hM:1 ≤ M) (hc:C ≤ M) (hMC:log (2*C) ≤ M)
    (hF:log F.card ≤ t) (hε:log (1/ε) ≤ M*k)
    (ha:log (1/a) ≤ M*k^6*L^2) (hv:log (1/v) ≤ M*k^6*L^2)
    (hA:log (1280000000000000000:ℝ) ≤ M)
    (h:localGain F A r α κ ε a v p)
    (hrank:∀ (d l:ℕ),
      (d:ℝ) ≤ 10^10*(4*(log 8+log 3+(log 4+p*log (1/v)))+2)*(l:ℝ)^2*(1+log 3+(log 4+p*log (1/a)))/ε^2 →
      (l:ℝ) ≤ 4*(log 32+log (1/ε)+(log (1/a)+log (1/v))/2)+2 →
      (d:ℝ) ≤ C*k^46*L^11 ∧ (l:ℝ) ≤ C*k^46*L^11) :
    boundedGain F A r α κ k L t (150*M) := by
  obtain ⟨Δ,d,l,r',u,hΔ,hr',hr1,hreg,hd,hl,hwidth,hgain⟩ := h
  obtain ⟨hD,hL'⟩ := hrank d l hd hl
  have hk0:0 < k := by linarith
  have hL0:0 < L := by linarith
  have hC0:0 < C := by linarith
  have go (x:ℕ) (hx:(x:ℝ) ≤ C*k^46*L^11) : log ((x:ℝ)+1) ≤ M+46*log k+11*log L := by
    have hh := rank_log (by positivity : 0 < (x:ℝ)+1) (by positivity : 0 < 2*C) hk0 hL0 (plus_one_cost hC hk hL hx)
    push_cast at hh
    linarith
  refine ⟨Δ,r',u,hr',hr1,hreg,(Nat.cast_le.mpr hΔ).trans (hD.trans ?_),?_,hgain⟩
  · gcongr; linarith
  · apply le_trans _ hwidth
    apply mul_le_mul_of_nonneg_left _ hr.le
    apply exp_le_exp.mpr
    exact neg_le_neg (width_cost hM hk hL ht hF (go l hL') (go d hD) hε ha hv hA)
end GreenMidpointBohr

namespace GreenMidpointBohr
open Finset Real GreenMidpointCosts
open scoped Classical BigOperators
variable {N:ℕ} [NeZero N]
theorem desk_output (F:Finset (ZMod N)) (A:Finset (ZMod N)) {r α c k d C:ℝ}
    (hr:0 < r) (hα:0 < α) (hα1:α ≤ 1) (hk:1 ≤ k) (hd:1 ≤ d) (hc:0 < c) (hC:1 ≤ C)
    (h:boundedGain F A r α (c/k^4) k (2*log (2/α)) (log (2*d/α)) C) :
    ∃ Δ:Finset (ZMod N),∃ r':ℝ,∃ u:ZMod N,
      0 < r' ∧ r' ≤ 1 ∧ regular (F∪Δ) r' ∧ (Δ.card:ℝ) ≤ (2048*C)*k^46*log (2/α)^11 ∧
      r*exp (-((2048*C)*(k*log (2*d/α)+k^6*log (2/α)^2))) ≤ r' ∧
      (1+(c/4096)*k^(-5:ℤ))*α ≤ ((A.image (·-u) ∩ box (F∪Δ) r').card:ℝ)/(box (F∪Δ) r').card := by
  obtain ⟨Δ,r',u,hr',hr1,hreg,hrank,hw,hgain⟩ := h
  have hk0:0 < k := by linarith
  have hc0:0 ≤ C := by linarith
  have hlog:0 ≤ log (2*d/α) := log_nonneg ((le_div_iff₀ hα).mpr (by linarith))
  have hw' := desk_width_scale hc0 hk0.le hd hα hα1 (rfl : 2*log (2/α)=_)
  refine ⟨Δ,r',u,hr',hr1,hreg,?_,?_,?_⟩
  · simpa only [desk_rank_scale (rfl : 2*log (2/α)=_)] using hrank
  · apply le_trans _ hw
    apply mul_le_mul_of_nonneg_left _ hr.le
    apply exp_le_exp.mpr
    apply neg_le_neg
    exact hw'.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · apply le_trans _ hgain
    apply mul_le_mul_of_nonneg_right _ hα.le
    rw [zpow_neg]
    have hp:=pow_le_pow_right₀ hk (show 4 ≤ 5 by decide)
    have hdiv:=one_div_le_one_div_of_le (pow_pos hk0 4) hp
    simp only [one_div] at hdiv
    rw [show c/k^4/4096=c/4096*(k^4)⁻¹ by ring]
    exact add_le_add (le_refl 1) (mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ c/4096))
end GreenMidpointBohr

namespace GreenMidpointBohr
open Finset Real GreenMidpointCosts
open scoped Classical BigOperators
variable {N:ℕ} [NeZero N]
omit [NeZero N] in
theorem ratio_data {S B:Finset (ZMod N)} (h:S.Nonempty) (hB:B.Nonempty) (hsub:S ⊆ B) :
    let x:ℝ:=S.card/(B.card:ℝ)
    0 < x ∧ x ≤ 1 ∧ (S.card:ℝ)=x*B.card := by
  have hs:(0:ℝ) < S.card := by exact_mod_cast h.card_pos
  have hb:(0:ℝ) < B.card := by exact_mod_cast hB.card_pos
  exact ⟨div_pos hs hb,(div_le_one₀ hb).mpr (Nat.cast_le.mpr (card_le_card hsub)),(div_mul_cancel₀ _ hb.ne').symm⟩
theorem box_desk (F:Finset (ZMod N)) (r:ℝ) :
    (univ.filter fun x:ZMod N => ∀γ ∈ F,min (((γ*x).val:ℝ)/N) (1-((γ*x).val:ℝ)/N) ≤ r)=box F r := by
  classical
  simp only [box,phase_eq]
end GreenMidpointBohr

namespace GreenMidpointBohr
open Finset Real GreenMidpointCosts
open scoped Classical BigOperators
variable {N:ℕ} [NeZero N]
theorem bound_up_gain (F:Finset (ZMod N)) (A:Finset (ZMod N)) {r α κ ε a v C k L t M:ℝ}
    {p:ℕ} (hr:0 < r) (hC:1 ≤ C) (hk:1 ≤ k) (hL:1 ≤ L) (ht:0 ≤ t)
    (hM:1 ≤ M) (hCM:C ≤ M) (hB:1 ≤ 10^10*(128*(256*C)^2)^5) (hBM:10^10*(128*(256*C)^2)^5 ≤ M)
    (hlogB:log (2*(10^10*(128*(256*C)^2)^5)) ≤ M) (hlogR:log (1280000000000000000:ℝ) ≤ M)
    (hF:log F.card ≤ t) (hε:0 < ε) (he:1/ε^2 ≤ C*k^8) (helog:log (1/ε) ≤ C*k)
    (ha0:0 ≤ log (1/a)) (hv0:0 ≤ log (1/v)) (ha:log (1/a) ≤ C*L) (hv:log (1/v) ≤ C*k^6*L^2)
    (hp:(p:ℝ) ≤ C*k^10*L^2) (h:localGain F A r α κ ε a v p) :
    boundedGain F A r α κ k L t (150*M) := by
  have hc0:0 ≤ C := by linarith
  have hk0:0 ≤ k := by linarith
  have hL0:0 ≤ L := by linarith
  have hbig: C*L ≤ C*k^6*L^2 := by simpa using monomial_le hc0 hk hL (show 0 ≤ 6 by decide) (show 1 ≤ 2 by decide)
  apply gain_cost F A hr hB hk hL ht hM hBM hlogB hF (helog.trans (by gcongr))
    ((ha.trans hbig).trans (by gcongr)) (hv.trans (by gcongr)) hlogR h
  intro d l hd hl
  exact rank_bound_up hC hk hL (Nat.cast_nonneg _) ha0 hv0 hε (Nat.cast_nonneg _) hp ha hv he helog hl hd
theorem bound_signed_gain (F:Finset (ZMod N)) (A:Finset (ZMod N)) {r α κ ε a C k L t M:ℝ}
    {p:ℕ} (hr:0 < r) (hC:1 ≤ C) (hk:1 ≤ k) (hL:1 ≤ L) (ht:0 ≤ t)
    (hM:1 ≤ M) (hCM:C ≤ M) (hB:1 ≤ 10^10*(128*(256*C)^2)^5) (hBM:10^10*(128*(256*C)^2)^5 ≤ M)
    (hlogB:log (2*(10^10*(128*(256*C)^2)^5)) ≤ M) (hlogR:log (1280000000000000000:ℝ) ≤ M)
    (hF:log F.card ≤ t) (hε:0 < ε) (he:1/ε^2 ≤ C*k^8) (helog:log (1/ε) ≤ C*k)
    (ha0:0 ≤ log (1/a)) (ha:log (1/a) ≤ C*L) (hp:(p:ℝ) ≤ C*k^11*L^2) (h:localGain F A r α κ ε a a p) :
    boundedGain F A r α κ k L t (150*M) := by
  have hc0:0 ≤ C := by linarith
  have hk0:0 ≤ k := by linarith
  have hL0:0 ≤ L := by linarith
  have hbig: C*L ≤ C*k^6*L^2 := by simpa using monomial_le hc0 hk hL (show 0 ≤ 6 by decide) (show 1 ≤ 2 by decide)
  have hla:log (1/a) ≤ M*k^6*L^2 := (ha.trans hbig).trans (by gcongr)
  apply gain_cost F A hr hB hk hL ht hM hBM hlogB hF (helog.trans (by gcongr)) hla hla hlogR h
  intro d l hd hl
  exact rank_bound_signed hC hk hL (Nat.cast_nonneg _) ha0 hε (Nat.cast_nonneg _) hp ha he helog hl hd
end GreenMidpointBohr

namespace GreenMidpointBohr
open Finset Real GreenMidpointCentered GreenMidpointCosts
open scoped Classical BigOperators
def UniformH2 : Prop :=
  ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ ≤ 1 ∧ ∀ c₀ C₀ : ℝ, 0 < c₀ → c₀ ≤ 1 → 1 ≤ C₀ →
  ∃ c₂ C₂ : ℝ, 0 < c₂ ∧ c₂ ≤ 1 ∧ 1 ≤ C₂ ∧
  ∀ (N : ℕ) [NeZero N], Odd N → ∀ k d : ℕ, 2 ≤ k → 1 ≤ d → ∀ α : ℝ, 0 < α → α ≤ 1 →
  let B (Γ : Finset (ZMod N)) (ρ : ℝ) := univ.filter fun x => ∀ γ ∈ Γ,
    min (((γ * x).val : ℝ) / N) (1 - ((γ * x).val : ℝ) / N) ≤ ρ
  let reg (Γ : Finset (ZMod N)) (ρ : ℝ) := Γ.Nonempty ∧ 0 < ρ ∧ ρ ≤ 1 ∧
    ∀ ε : ℝ, |ε| ≤ (100 * (Γ.card : ℝ))⁻¹ →
      (1 - 100 * (Γ.card : ℝ) * |ε|) * (B Γ ρ).card ≤ (B Γ ((1 + ε) * ρ)).card ∧
      ((B Γ ((1 + ε) * ρ)).card : ℝ) ≤ (1 + 100 * (Γ.card : ℝ) * |ε|) * (B Γ ρ).card
  ∀ (Γ : Finset (ZMod N)) (ρ₁ ρ₂ : ℝ), Γ.card ≤ 2 * d → reg Γ ρ₁ → reg Γ ρ₂ →
  ρ₁ ≤ (s₀ * c₀ * α / ((k : ℝ) ^ 5 * d)) * ρ₂ →
  ∀ S T D : Finset (ZMod N),
  let γ := c₀ / 1024 * (k : ℝ) ^ (-4 : ℤ)
  let μD : ℝ := (D.card : ℝ) / (B Γ ρ₂).card
  let cST : ℝ := (∑ s ∈ S, ∑ t ∈ T, if s + t ∈ D then (1 : ℝ) else 0) / ((S.card : ℝ) * T.card)
  let e := exp (-C₀ * (k : ℝ) ^ 6 * log (2 / α) ^ 2)
  S ⊆ B Γ ρ₁ → S.Nonempty → T ⊆ B Γ ρ₂ → T.Nonempty → D ⊆ B Γ ρ₂ → D.Nonempty →
  (1 - γ) * α ≤ μD → μD ≤ (1 + γ) * α →
  ((e ≤ (S.card : ℝ) / (B Γ ρ₁).card ∧ e ≤ (T.card : ℝ) / (B Γ ρ₂).card ∧
    μD + c₀ * (k : ℝ) ^ (-4 : ℤ) * α ≤ cST) ∨
   (exp (-C₀ * (k : ℝ) ^ 6 * log k * log (2 / α) ^ 2) ≤ (S.card : ℝ) / (B Γ ρ₁).card ∧
    (1 - γ) * α ≤ (T.card : ℝ) / (B Γ ρ₂).card ∧ c₀ * (k : ℝ) ^ (-4 : ℤ) * α ≤ |cST - μD|)) →
  ∃ (Δ : Finset (ZMod N)) (ρ' : ℝ) (y : ZMod N),
    reg (Γ ∪ Δ) ρ' ∧ (Δ.card : ℝ) ≤ C₂ * (k : ℝ) ^ 46 * log (2 / α) ^ 11 ∧
    ρ₁ * exp (-C₂ * (k * log (2 * d / α) + (k : ℝ) ^ 6 * log (2 / α) ^ 2)) ≤ ρ' ∧
    ((1 + c₂ * (k : ℝ) ^ (-5 : ℤ)) * α ≤ ((D.image (· - y) ∩ B (Γ ∪ Δ) ρ').card : ℝ) / (B (Γ ∪ Δ) ρ').card ∨
     (1 + c₂ * (k : ℝ) ^ (-5 : ℤ)) * α ≤ ((T.image (· - y) ∩ B (Γ ∪ Δ) ρ').card : ℝ) / (B (Γ ∪ Δ) ρ').card)

theorem uniform_H2 : UniformH2 := by
  refine ⟨1/1000000000,by norm_num,by norm_num,?_⟩
  intro c C₀ hc hc1 hC₀
  obtain ⟨C,hC,hCC₀,hbudget⟩ := uniform_budget hc hc1 hC₀
  obtain ⟨M,hM,hCM,hB,hBM,hlogB,hlogR⟩ := shared_width_budget hC
  refine ⟨c/4096,2048*(150*M),by positivity,by linarith,by linarith,?_⟩
  intro N inst hodd k d hk hd α hα hα1
  try dsimp only
  simp only [box_desk]
  intro F r R hFd hreg hregR hsep S T D
  try dsimp only
  intro hS hs hT ht hD hDne hnear hhi hcase
  obtain ⟨hf,hr,hr1,hreg⟩ := hreg
  obtain ⟨_,hR,hR1,hregR⟩ := hregR
  change regular F r at hreg
  change regular F R at hregR
  let B:=box F R
  let X:=box F r
  let a:ℝ:=D.card/(B.card:ℝ)
  let v:ℝ:=T.card/(B.card:ℝ)
  let κ:=c/(k:ℝ)^4
  let η:=3*κ/4
  let L:=2*log (2/α)
  let L₁:=C₀*(k:ℝ)^6*log (2/α)^2
  let L₂:=C₀*(k:ℝ)^6*log k*log (2/α)^2
  let τ:=log (2*(d:ℝ)/α)
  have hk1:1 ≤ (k:ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hd1:1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hk0:0 < (k:ℝ) := by linarith
  have hd0:0 < (d:ℝ) := by linarith
  have hκ:0 < κ := by dsimp [κ]; positivity
  have hκ1:κ ≤ 1 := (div_le_one₀ (pow_pos hk0 4)).mpr (hc1.trans (one_le_pow₀ hk1))
  have hη:0 < η := by dsimp [η]; positivity
  have hneg:(k:ℝ)^(-4:ℤ)=((k:ℝ)^4)⁻¹ := by norm_num [zpow_neg]
  have hγ:c/1024*(k:ℝ)^(-4:ℤ)=κ/1024 := by rw [hneg]; dsimp [κ]; ring
  have hκeq:c*(k:ℝ)^(-4:ℤ)=κ := by rw [hneg]; rfl
  rw [hγ] at hnear hhi
  simp only [hγ,hκeq] at hcase
  change (1-κ/1024)*α ≤ a at hnear
  change a ≤ (1+κ/1024)*α at hhi
  have hb:B.Nonempty := card_pos.mp (box_pos F hR.le)
  have hx:X.Nonempty := card_pos.mp (box_pos F hr.le)
  obtain ⟨ha,ha1,hA⟩ := ratio_data hDne hb hD
  obtain ⟨hv,hv1,hV⟩ := ratio_data ht hb hT
  have ha0:0 ≤ log (1/a) := log_nonneg ((one_le_div ha).mpr ha1)
  have hv0:0 ≤ log (1/v) := log_nonneg ((one_le_div hv).mpr hv1)
  obtain ⟨hL,hL₁,hL₂,hL₁C,hpbound,hqbound,hebound⟩ := hbudget k α hk1 hα hα1
  have hlA:log (1/a) ≤ C*L := by
    have hh:=density_near_log hα hκ1 hnear
    nlinarith only [hh,mul_le_mul_of_nonneg_right hC (show 0 ≤ L by linarith),show L=2*log (2/α) by rfl,hL]
  have hF0:0 < (F.card:ℝ) := by exact_mod_cast hf.card_pos
  have hFd':(F.card:ℝ) ≤ 2*(d:ℝ) := by exact_mod_cast hFd
  have hF':log F.card ≤ τ := by
    apply log_le_log hF0
    apply (le_div_iff₀ hα).mpr
    exact (mul_le_of_le_one_right hF0.le hα1).trans hFd'
  have ht0:0 ≤ τ := log_nonneg ((le_div_iff₀ hα).mpr (by linarith))
  have finish (A:Finset (ZMod N)) (hg:boundedGain F A r α κ k L τ (150*M)) :=
    desk_output F A hr hα hα1 hk1 hd1 hc (by linarith : 1 ≤ 150*M) hg
  have final (A:Finset (ZMod N)) (hA':A=D ∨ A=T) (hg:boundedGain F A r α κ k L τ (150*M)) :
      ∃ (Δ:Finset (ZMod N)) (r':ℝ) (y:ZMod N),
      ((F∪Δ).Nonempty ∧ 0 < r' ∧ r' ≤ 1 ∧ regular (F∪Δ) r') ∧
      (Δ.card:ℝ) ≤ 2048*(150*M)*(k:ℝ)^46*log (2/α)^11 ∧
      r*exp (-(2048*(150*M)*((k:ℝ)*τ+(k:ℝ)^6*log (2/α)^2))) ≤ r' ∧
      ((1+c/4096*(k:ℝ)^(-5:ℤ))*α ≤ ((D.image (·-y)∩box (F∪Δ) r').card:ℝ)/(box (F∪Δ) r').card ∨
       (1+c/4096*(k:ℝ)^(-5:ℤ))*α ≤ ((T.image (·-y)∩box (F∪Δ) r').card:ℝ)/(box (F∪Δ) r').card) := by
    obtain ⟨Δ,r',y,hr',hr1',hreg',hrank,hw,hh⟩ := finish A hg
    refine ⟨Δ,r',y,⟨hf.mono (subset_union_left ..),hr',hr1',hreg'⟩,hrank,hw,?_⟩
    rcases hA' with rfl|rfl
    · exact Or.inl hh
    · exact Or.inr hh
  simp only [neg_mul]
  rcases hcase with ⟨hSmin,hTmin,hgap⟩|⟨hSmin,hvnear,hgap⟩
  · have hSmin' : exp (-L₁) ≤ (S.card:ℝ)/X.card := by simpa only [L₁,X,neg_mul] using hSmin
    have hTmin' : exp (-L₁) ≤ v := by simpa only [L₁,v,B,neg_mul] using hTmin
    have hls:=box_ratio_log (by exact_mod_cast hs.card_pos : 0 < (S.card:ℝ)) (by exact_mod_cast hx.card_pos : 0 < (X.card:ℝ)) hSmin'
    have hxgap := (desk_gap hκ hκ1 hα hnear hhi hnear).2.1 hgap
    obtain ⟨p,hp,hg⟩ := gain_from_up F hf hr hr1 hreg D T B S hS hs hb ha ha1 hv hv1 hA hV hα hκ hκ1 hnear hxgap hL₁ hls
    obtain ⟨hel,he⟩:=hebound 8 (by norm_num) (by norm_num)
    exact final D (Or.inl rfl) (bound_up_gain F D hr hC hk1 hL ht0 hM hCM hB hBM hlogB hlogR hF'
      (by positivity : 0 < η/8) he hel ha0 hv0 hlA ((density_floor_log hTmin').trans hL₁C) (hp.trans hpbound) hg)
  · change (1-κ/1024)*α ≤ v at hvnear
    have hsmall:=desk_separation hc hα hR hk1 hd0 hF0 hFd' (desk_gap (t:=pairDensity S T D) hκ hκ1 hα hnear hhi hvnear).1 hsep
    have hxgap:η*a ≤ |pairDensity S T D-a| := relative_gap hα hκ hκ1 hhi hgap
    have hSmin' : exp (-L₂) ≤ (S.card:ℝ)/X.card := by simpa only [L₂,X,neg_mul] using hSmin
    have hls:=box_ratio_log (by exact_mod_cast hs.card_pos : 0 < (S.card:ℝ)) (by exact_mod_cast hx.card_pos : 0 < (X.card:ℝ)) hSmin'
    obtain ⟨p,hp,hg⟩ := gain_from_signed F hf hr hr1 hreg hR hregR D T S hS hs hD hT ha ha1 hv hv1 hA hV hα hκ hκ1 hnear hvnear hsmall hxgap hL₂ hls
    obtain ⟨hel,he⟩:=hebound 128 (by norm_num) (by norm_num)
    have hlV:log (1/v) ≤ C*L := by
      have hh:=density_near_log hα hκ1 hvnear
      nlinarith only [hh,mul_le_mul_of_nonneg_right hC (show 0 ≤ L by linarith),show L=2*log (2/α) by rfl,hL]
    rcases hg with h|h
    · exact final D (Or.inl rfl) (bound_signed_gain F D hr hC hk1 hL ht0 hM hCM hB hBM hlogB hlogR hF'
        (by positivity : 0 < η/128) he hel ha0 hlA (hp.trans hqbound) h)
    · exact final T (Or.inr rfl) (bound_signed_gain F T hr hC hk1 hL ht0 hM hCM hB hBM hlogB hlogR hF'
        (by positivity : 0 < η/128) he hel hv0 hlV (hp.trans hqbound) h)
end GreenMidpointBohr

theorem OMA.solution : OMA.R_Green2_green_2_lower_bound_sanders_R1_H2_R1.H2 := by
  exact GreenMidpointBohr.uniform_H2
