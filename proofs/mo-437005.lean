import OMAStatements.S_mo_437005
import Mathlib
open OMA.S_mo_437005 Filter

theorem OMA.solution : type_of% @OMA.S_mo_437005.main := by
  classical
  intro U hU ⟨H, hfin, hcount⟩
  letI : H.FiniteIndex := hfin
  letI : Countable H := hcount
  haveI : Finite (Ambient U ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  haveI : Countable (Ambient U) := Countable.of_equiv _
    (Subgroup.groupEquivQuotientProdSubgroup (s := H)).symm
  let f (x : ℝ) : StarZ U := Germ.ofFun (fun n : ℕ => ⌊(n:ℝ)*x⌋)
  have hf : Function.Injective f := by
    intro x y he
    have ev := Germ.coe_eq.mp he
    by_contra hn
    obtain ⟨k,hk⟩ := exists_nat_gt (1 / |x-y|)
    have hd : 0 < |x-y| := abs_pos.mpr (sub_ne_zero.mpr hn)
    obtain ⟨n,heq,hnk⟩ := (ev.and ((eventually_ge_atTop k).filter_mono hU)).exists
    have hp : 1 < (n:ℝ)*|x-y| := (div_lt_iff₀ hd).mp (lt_of_lt_of_le hk (by exact_mod_cast hnk))
    change ⌊(n:ℝ)*x⌋ = ⌊(n:ℝ)*y⌋ at heq
    have h1 := Int.lt_floor_add_one ((n:ℝ)*x)
    have h2 := Int.lt_floor_add_one ((n:ℝ)*y)
    have h3 := Int.floor_le ((n:ℝ)*x)
    have h4 := Int.floor_le ((n:ℝ)*y)
    rw [heq] at h1 h3
    rcases le_total y x with hl|hl
    · rw [abs_of_nonneg (sub_nonneg.mpr hl)] at hp
      linarith only [hp,h1,h4]
    · rw [abs_of_nonpos (sub_nonpos.mpr hl)] at hp
      linarith only [hp,h2,h3]
  let m (z : StarZ U) : Ambient U := ⟨!![1,z;0,1], by simp [Matrix.det_fin_two]⟩
  have hm : Function.Injective m := by
    intro x y e
    exact ((Matrix.SpecialLinearGroup.ext_iff _ _).mp e) 0 1
  have hc : Countable ℝ := (hm.comp hf).countable
  exact not_countable hc
