import OMAReductions.R_mo_453695_R1

-- Step mo-453695.R1.H2: hypothesis H2 of reduction mo-453695.R1 = the second component (under the binders L hL) of the
-- root statement OMA.S_mo_453695.main. The body below is the ACCEPTED root proof proofs/mo-453695.lean vendored
-- verbatim, with only its final theorem renamed (OMA.solution -> oma_root_main_mo_453695); all credit to its author.
-- Assembled by @poyih (Claude Code, claude-opus-5-5).
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic

namespace OMA.Mo453695Proof

open Finset PowerSeries OMA.S_mo_453695
open scoped PowerSeries

private theorem cat_coeff (n : ℕ) : coeff n catalanInt = (catalan n : ℤ) := by
  simp [catalanInt,coeff_map]

private theorem cat_rec : catalanInt^2 * X + 1 = catalanInt := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℤ)) catalanSeries_sq_mul_X_add_one
  simpa only [catalanInt,map_add,map_mul,map_pow,map_one,map_X] using h

private noncomputable def Y : PowerSeries ℤ := X*catalanInt

private theorem Y_hasSubst : HasSubst Y :=
  HasSubst.of_constantCoeff_zero' (by simp [Y])

private theorem cat_inv : (1-Y)*catalanInt = 1 := by
  rw [sub_mul,one_mul,Y]
  have h : X*catalanInt*catalanInt = catalanInt^2*X := by ring
  rw [h]
  exact sub_eq_iff_eq_add.2 (by simpa [add_comm] using cat_rec.symm)

private theorem subst_choose (j : ℕ) :
    (mk (fun u => ((j+u).choose j : ℤ))).subst Y = catalanInt^(j+1) := by
  have h := congrArg (substAlgHom Y_hasSubst) (mk_add_choose_mul_one_sub_pow_eq_one ℤ j)
  rw [map_mul, map_pow, map_sub, map_one] at h
  simp only [coe_substAlgHom, subst_X Y_hasSubst] at h
  exact left_inv_eq_right_inv h (by rw [← mul_pow, cat_inv, one_pow])

private theorem coeff_expand (m j : ℕ) :
    coeff m (catalanInt^(j+1)) =
      ∑ u ∈ range (m+1), ((j+u).choose u : ℤ)*coeff (m-u) (catalanInt^u) := by
  rw [← subst_choose, coeff_subst' Y_hasSubst]
  have hf : Function.support (fun u : ℕ =>
      coeff u (mk (fun v => ((j+v).choose j : ℤ))) • coeff m (Y^u)) ⊆ ↑(range (m+1)) := by
    intro u hu
    by_contra hn
    have hmu : ¬u ≤ m := by simpa [mem_range, Nat.lt_succ_iff] using hn
    have hz : coeff m (Y^u) = 0 := by simp [Y,mul_pow,coeff_X_pow_mul',hmu]
    exact hu (by simp [hz])
  rw [finsum_eq_sum_of_support_subset _ hf]
  apply sum_congr rfl
  intro u hu
  have hum : u ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hu)
  rw [coeff_mk, Nat.choose_symm_add, smul_eq_mul]
  simp [Y,mul_pow,coeff_X_pow_mul',hum]

private theorem triangle_coeff (L : ℕ → ℕ → ℕ) (hL : Satisfies L) (n : ℕ) :
    ∀ j : ℕ, (L (n+j) j : ℤ) = coeff n (catalanInt^(j+1)) := by
  refine Nat.strong_induction_on n ?_
  intro n ih j
  cases n with
  | zero =>
    have hc : constantCoeff catalanInt = 1 := by
      rw [←coeff_zero_eq_constantCoeff_apply, cat_coeff]
      simp
    simp [hL.1, coeff_zero_eq_constantCoeff_apply, hc]
  | succ n =>
    have hl : L (n+1+j) j = ∑ p ∈ range (n+1), (j+p+1).choose (p+1)*L n p := by
      simpa only [show n+1+j=n+j+1 by omega] using hL.2 n j
    rw [hl,Nat.cast_sum,coeff_expand,
      sum_range_succ' (fun u => ((j+u).choose u : ℤ)*coeff (n+1-u) (catalanInt^u)) (n+1)]
    simp only [Nat.choose_zero_right,Int.natCast_one,one_mul,pow_zero,
      Nat.sub_zero,coeff_one,show n+1 ≠ 0 by omega,ite_false,
      add_zero]
    apply sum_congr rfl
    intro p hp
    have hpn : p ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hp)
    have hi := ih (n-p) (by omega) p
    rw [Nat.sub_add_cancel hpn] at hi
    rw [Nat.cast_mul, hi, show j+p+1=j+(p+1) by omega,
      show n+1-(p+1)=n-p by omega]

end OMA.Mo453695Proof

open Finset PowerSeries OMA.Mo453695Proof OMA.S_mo_453695 in
theorem oma_root_main_mo_453695 : type_of% @OMA.S_mo_453695.main := by
  intro L hL
  refine ⟨triangle_coeff L hL,?_⟩
  intro n
  have hstep : L (n+1) 0 = ∑ j ∈ range (n+1), L n j := by
    simpa using hL.2 n 0
  have he := triangle_coeff L hL (n+1) 0
  simp only [Nat.add_zero,zero_add,pow_one,cat_coeff] at he
  rw [←hstep]
  exact_mod_cast he

theorem OMA.solution : OMA.R_mo_453695_R1.H2 := by
  intro L hL
  exact (oma_root_main_mo_453695 L hL).2
