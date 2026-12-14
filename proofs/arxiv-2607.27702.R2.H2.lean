import OMAReductions.R_arxiv_2607_27702_R2

-- Credit: @JohannesDav

open PowerSeries OMA.S_arxiv_2607_27702

abbrev PS := PowerSeries ℚ

noncomputable abbrev Qbig :=
  Algebra.adjoin ℚ ({eisenstein 1 (-24),eisenstein 3 240,eisenstein 5 (-504)} : Set PS)

private lemma Icc_filter_dvd (n : ℕ) :
    (Finset.Icc 1 n).filter (fun i => i ∣ n) = n.divisors := by
  ext i
  simp only [Finset.mem_filter,Finset.mem_Icc,Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h,h'⟩,hd⟩
    exact ⟨hd,by omega⟩
  · rintro ⟨hd,hn⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega),Nat.le_of_dvd (by omega) hd⟩,hd⟩

section
namespace SchurCoefficients
open PowerSeries OMA.S_arxiv_2607_27702

theorem coeff_first_mac (n : ℕ) :
    coeff n (macMahon 1) = ∑ d ∈ n.divisors, (d:ℚ) := by
  classical
  simp only [macMahon,coeff_mk,Finset.powersetCard_one,Finset.sum_map,Function.Embedding.coeFn_mk,
    Finset.prod_singleton,map_sum,macMahonVariable]
  rw [← Finset.sum_filter,Icc_filter_dvd,Nat.sum_div_divisors]

theorem mac_one_eisen : C (24:ℚ)*macMahon 1 = 1-eisenstein 1 (-24) := by
  ext n
  rw [coeff_C_mul,coeff_first_mac,map_sub]
  by_cases hn : n=0
  · subst n
    simp [eisenstein]
  · simp [eisenstein,hn,coeff_one]

theorem mac_one_quasi : macMahon 1 ∈ Qbig := by
  let M := Qbig
  have he : eisenstein 1 (-24) ∈ M := Algebra.subset_adjoin (by simp)
  have h := M.smul_mem (M.sub_mem M.one_mem he) (1/24:ℚ)
  change (1/24:ℚ) • (1-eisenstein 1 (-24)) ∈ M at h
  rw [← mac_one_eisen] at h
  convert h using 1
  rw [Algebra.smul_def]
  change macMahon 1 = C (1/24:ℚ)*(C (24:ℚ)*macMahon 1)
  rw [← mul_assoc,← map_mul]
  norm_num
end SchurCoefficients
end

section
open PowerSeries Finset OMA.S_arxiv_2607_27702
namespace SchurKernel

noncomputable def v : PS := X * (invOneSubPow ℚ 2).val

theorem coeff_v (n : ℕ) : coeff n v = n := by
  cases n with
  | zero => simp [v]
  | succ n =>
    rw [v,coeff_succ_X_mul,invOneSubPow_val_succ_eq_mk_add_choose]
    simp [Nat.add_comm]

theorem var_expand (m : ℕ) (hm : m≠0) : macMahonVariable m = expand m hm v := by
  ext n
  simp only [macMahonVariable,coeff_mk,coeff_expand,coeff_v]

theorem v_pow (k : ℕ) : v^k = X^k * (invOneSubPow ℚ (2*k)).val := by
  induction k with
  | zero => simp [invOneSubPow_zero]
  | succ k ih =>
    rw [pow_succ,ih,Nat.mul_succ,invOneSubPow_add,Units.val_mul,pow_succ,v]
    ring

theorem coeff_pow_generic (r n : ℕ) :
    coeff n (v^(r+1)) = ((n+r).choose (2*r+1):ℚ) := by
  rw [v_pow,coeff_X_pow_mul']
  have he : 2*(r+1) = (2*r+1)+1 := by omega
  rw [he,invOneSubPow_val_succ_eq_mk_add_choose]
  split_ifs with h
  · rw [coeff_mk]
    congr 2
    omega
  · simp [Nat.choose_eq_zero_of_lt (show n+r < 2*r+1 by omega)]

end SchurKernel
end

section
open PowerSeries Finset OMA.S_arxiv_2607_27702
namespace SchurNewton

noncomputable def elem (s : Finset ℕ) (r : ℕ) : PS :=
  ∑ t ∈ s.powersetCard r, ∏ i ∈ t, macMahonVariable i

theorem elem_zero (s : Finset ℕ) : elem s 0 = 1 := by simp [elem]

private theorem prod_high {j i : ℕ} {t : Finset ℕ} (hi : i∈t) (hj : j < i) :
    coeff j (∏ m ∈ t, macMahonVariable m) = 0 := by
  rw [← mul_prod_erase _ _ hi,coeff_mul]
  apply sum_eq_zero
  intro p hp
  have e := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hlt : p.1 < i := by omega
  simp [macMahonVariable,Nat.div_eq_of_lt hlt]

theorem trunc_elem {j n : ℕ} (h : j≤n) (r : ℕ) :
    coeff j (elem (Icc 1 n) r) = coeff j (macMahon r) := by
  simp only [elem,macMahon,coeff_mk,map_sum]
  symm
  refine sum_subset ?_ ?_
  · intro t ht
    obtain ⟨hs,hr⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨fun x hx => Icc_subset_Icc_right h (hs hx),hr⟩
  · intro t ht hj
    have ⟨hs,hr⟩ := mem_powersetCard.mp ht
    have hns : ¬ t ⊆ Icc 1 j := fun h' => hj (mem_powersetCard.mpr ⟨h',hr⟩)
    obtain ⟨i,hit,hij⟩ := Finset.not_subset.mp hns
    have hi := mem_Icc.mp (hs hit)
    exact prod_high hit (by simp only [mem_Icc,not_and] at hij; exact lt_of_not_ge (hij hi.1))

def same (n : ℕ) (a b : PS) : Prop := ∀ j≤n, coeff j a = coeff j b
theorem same_mul {n} {a b c d : PS} (ha : same n a b) (hc : same n c d) :
    same n (a*c) (b*d) := by
  intro j hj
  simp only [coeff_mul]
  apply sum_congr rfl
  intro p hp
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [ha _ (by omega),hc _ (by omega)]

noncomputable def ps (k : ℕ) : PS :=
  PowerSeries.mk fun n => coeff n (∑ i ∈ Icc 1 n, (macMahonVariable i)^k)

theorem ps_coeff (r n : ℕ) :
    coeff n (ps (r+1)) = ∑ d ∈ n.divisors, ((d+r).choose (2*r+1):ℚ) := by
  simp only [ps,coeff_mk,map_sum]
  calc
    _ = ∑ m ∈ Icc 1 n, if m ∣ n then (((n/m+r).choose (2*r+1)):ℚ) else 0 := by
      apply sum_congr rfl
      intro i hi
      have hn : i ≠ 0 := by have := (mem_Icc.mp hi).1; omega
      rw [SchurKernel.var_expand i hn,← map_pow,coeff_expand,SchurKernel.coeff_pow_generic]
    _ = _ := by
      rw [← sum_filter,Icc_filter_dvd]
      exact Nat.sum_div_divisors n (fun d => ((d+r).choose (2*r+1):ℚ))

end SchurNewton
end

section
open PowerSeries Finset OMA.S_arxiv_2607_27702
namespace SchurKernel
noncomputable section

theorem odd_binom_rec (r n : ℕ) :
    (2*(r:ℚ)+2)*(2*r+3)*((n+r+1).choose (2*r+3):ℚ) =
      ((n:ℚ)^2 - ((r:ℚ)+1)^2)*((n+r).choose (2*r+1):ℚ) := by
  by_cases h : r+1≤n
  · have h₁ := Nat.descFactorial_eq_factorial_mul_choose (n+r+1) (2*r+3)
    have h₂ := Nat.descFactorial_eq_factorial_mul_choose (n+r) (2*r+1)
    rw [Nat.succ_descFactorial_succ,Nat.descFactorial_succ,h₂,
      Nat.factorial_succ (2*r+2),Nat.factorial_succ (2*r+1)] at h₁
    have hh : (n+r+1:ℚ)*(↑(n+r-(2*r+1):ℕ)*(((2*r+1).factorial:ℚ)*((n+r).choose (2*r+1):ℚ))) =
      (2*r+3)*((2*r+2)*((2*r+1).factorial:ℚ))*((n+r+1).choose (2*r+3):ℚ) := by exact_mod_cast h₁
    rw [Nat.cast_sub (by omega)] at hh
    push_cast at hh
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2*r+1)) : ((2*r+1).factorial:ℚ) ≠ 0)
    linear_combination -hh
  · simp [Nat.choose_eq_zero_of_lt (show n+r+1<2*r+3 by omega),
      Nat.choose_eq_zero_of_lt (show n+r<2*r+1 by omega)]

theorem odd_binom_poly (r : ℕ) : ∃ P : Polynomial ℚ, ∀ n : ℕ,
    ((n+r).choose (2*r+1):ℚ) = n*P.eval ((n:ℚ)^2) := by
  induction r with
  | zero => exact ⟨1,fun n => by simp⟩
  | succ r ih =>
    obtain ⟨P,hP⟩ := ih
    refine ⟨Polynomial.C (((2*(r:ℚ)+2)*(2*r+3))⁻¹) *
      (Polynomial.X - Polynomial.C ((r+1:ℚ)^2)) * P,?_⟩
    intro n
    simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_sub,Polynomial.eval_X]
    have h := odd_binom_rec r n
    rw [hP n] at h
    change ((n+r+1).choose (2*r+3):ℚ) = _
    field_simp
    linear_combination h

theorem binom_into_moments (r : ℕ) : ∃ (s : Finset ℕ) (a : ℕ → ℚ), ∀ n : ℕ,
    ((n+r).choose (2*r+1):ℚ) = ∑ j ∈ s, (a j)*(n:ℚ)^(2*j+1) := by
  obtain ⟨P,hP⟩ := odd_binom_poly r
  refine ⟨P.support,P.coeff,fun n => ?_⟩
  rw [hP,Polynomial.eval_eq_sum,Polynomial.sum_def,Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [pow_succ (n:ℚ) (2*j),pow_mul]
  ring

end
end SchurKernel
end

section
/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck

The evaluation map and its surjectivity proof in this section are adapted from
https://github.com/leanprover-community/mathlib4/blob/83bb7b9e3d8cd79484ef78712ad10b9d16523bf3/Mathlib/NumberTheory/ModularForms/LevelOne/GradedRing.lean#L138-L203
For the project's pinned mathlib, the declarations are in a separate namespace
and the graded identity for multiplication by the discriminant is proved locally.
-/
noncomputable section
open UpperHalfPlane ModularForm ModularFormClass EisensteinSeries MatrixGroups
namespace SchurModular
def evalE₄E₆ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] DirectSum ℤ (ModularForm 𝒮ℒ) :=
  MvPolynomial.aeval ![DirectSum.of (ModularForm 𝒮ℒ) 4 E₄, DirectSum.of (ModularForm 𝒮ℒ) 6 E₆]

/-- `evalE₄E₆` sends `X 0` to `E₄`, in weight `4` of the graded ring `⨁ k, ModularForm 𝒮ℒ k`. -/
@[simp]
lemma evalE₄E₆_X_zero : evalE₄E₆ (MvPolynomial.X 0) = DirectSum.of (ModularForm 𝒮ℒ) 4 E₄ :=
  MvPolynomial.aeval_X _ 0

/-- `evalE₄E₆` sends `X 1` to `E₆`, in weight `6` of the graded ring `⨁ k, ModularForm 𝒮ℒ k`. -/
@[simp]
lemma evalE₄E₆_X_one : evalE₄E₆ (MvPolynomial.X 1) = DirectSum.of (ModularForm 𝒮ℒ) 6 E₆ :=
  MvPolynomial.aeval_X _ 1

private def discriminantPoly : MvPolynomial (Fin 2) ℂ :=
  (1 / 1728 : ℂ) • (MvPolynomial.X 0 ^ 3 - MvPolynomial.X 1 ^ 2)

private lemma evalE₄E₆_discriminantPoly : evalE₄E₆ discriminantPoly =
    DirectSum.of (ModularForm 𝒮ℒ) 12 CuspForm.discriminant := by
  simp [discriminantPoly, discriminant_eq_E₄_cube_sub_E₆_sq_graded]

private lemma discriminant_mem_range : DirectSum.of (ModularForm 𝒮ℒ) 12 CuspForm.discriminant ∈
    evalE₄E₆.range :=
  ⟨discriminantPoly, evalE₄E₆_discriminantPoly⟩

private lemma exists_mem_range_coeff_zero_eq_one {k : ℕ} (hk : Even k) (h2 : k ≠ 2) :
    ∃ m : ModularForm 𝒮ℒ k, DirectSum.of _ _ m ∈ evalE₄E₆.range ∧ (qExpansion 1 m).coeff 0 = 1 := by
  -- Take `m = E₄ ^ a * E₆ ^ b` with `4 * a + 6 * b = k`: here `b = 1` exactly when
  -- `k ≡ 2 [MOD 4]`, and then `k ≠ 2` gives `1 ≤ k / 4`.
  rw [Nat.even_iff] at hk
  obtain ⟨a, b, hab⟩ : ∃ a b : ℕ, 4 * a + 6 * b = k := ⟨k / 4 - k % 4 / 2, k % 4 / 2, by lia⟩
  -- `E₄ ^ a * E₆ ^ b` has degree `a • 4 + b • 6 = k`, so it is its own weight-`k` component.
  have h : DirectSum.of _ (k : ℤ) (evalE₄E₆ (.X 0 ^ a * .X 1 ^ b) k) =
      evalE₄E₆ (.X 0 ^ a * .X 1 ^ b) := by
    rw [map_mul, map_pow, map_pow, evalE₄E₆_X_zero, evalE₄E₆_X_one, DirectSum.ofPow,
      DirectSum.ofPow, DirectSum.of_mul_of, show (k : ℤ) = a • 4 + b • 6 by lia,
      DirectSum.of_eq_same]
  refine ⟨evalE₄E₆ (.X 0 ^ a * .X 1 ^ b) k, h.symm ▸ ⟨_, rfl⟩, ?_⟩
  -- Transport along `qExpansionRingHom`; both Eisenstein series have constant term `1`.
  rw [← qExpansionRingHom_apply one_pos one_mem_strictPeriods_SL, h]
  simpa using
    congr($(E_qExpansion_coeff_zero _ ⟨2, rfl⟩) ^ a * $(E_qExpansion_coeff_zero _ ⟨3, rfl⟩) ^ b)

private lemma cuspForm_eq_discriminant_mul {k : ℤ} (f : CuspForm 𝒮ℒ k) :
    DirectSum.of (ModularForm 𝒮ℒ) k (f : ModularForm 𝒮ℒ k) =
      DirectSum.of (ModularForm 𝒮ℒ) 12 CuspForm.discriminant * DirectSum.of (ModularForm 𝒮ℒ) (k-12) (CuspForm.discriminantEquiv f) := by
  rw [DirectSum.of_mul_of]
  have he : 12+(k-12) = k := by omega
  have congrWeight {a b : ℤ} (hab : a=b) (u : ModularForm 𝒮ℒ a) (v : ModularForm 𝒮ℒ b)
      (hval : ∀ z, u z=v z) : DirectSum.of (ModularForm 𝒮ℒ) a u = DirectSum.of _ b v := by
    subst b
    exact congrArg _ (DFunLike.ext _ _ hval)
  apply congrWeight he.symm
  exact fun z => (ModularForm.discriminant_mul_discriminantEquiv_apply f z).symm

private lemma directSum_of_mem_range (k : ℤ) (f : ModularForm 𝒮ℒ k) :
    DirectSum.of _ k f ∈ evalE₄E₆.range := by
  induction k using Int.strongRec (m := 0) with
  | lt k hk => simp [rank_zero_iff_forall_zero.mp (levelOne_neg_weight_rank_zero hk) f]
  | ge k hk ih =>
    lift k to ℕ using hk
    by_cases hodd : Odd k
    · simp [levelOne_odd_weight_eq_zero hodd.natCast f]
    obtain rfl | h2 := eq_or_ne k 2
    · simp [rank_zero_iff_forall_zero.mp levelOne_weight_two_rank_zero f]
    -- `f` minus its constant term times `m` is a cusp form `g`, and `g` is `Δ` times the form
    -- `g / Δ` of weight `k - 12`, which lies in the range by `ih`.
    obtain ⟨m, hm, hm1⟩ := exists_mem_range_coeff_zero_eq_one (Nat.not_odd_iff_even.mp hodd) h2
    obtain ⟨g, hg⟩ := sub_smul_isCuspForm f m hm1
    rw [← sub_add_cancel f ((qExpansion 1 f).coeff 0 • m), ← hg, map_add, DirectSum.of_smul,
      CuspForm.toModularFormₗ_eq_coe, cuspForm_eq_discriminant_mul]
    exact add_mem (mul_mem discriminant_mem_range (ih _ (by lia) _)) (Subalgebra.smul_mem _ hm _)

/-- The evaluation homomorphism `evalE₄E₆` is surjective: every element of the graded ring
`⨁ k, ModularForm 𝒮ℒ k`, i.e. every finite sum of level-1 modular forms of possibly different
weights, is a polynomial in `E₄` and `E₆`. -/
theorem evalE₄E₆_surjective : Function.Surjective evalE₄E₆ := fun x ↦
  evalE₄E₆.mem_range.mp <| DirectSum.induction_on x (zero_mem _) directSum_of_mem_range
    fun _ _ ↦ add_mem

end SchurModular
end
end

section
open PowerSeries
namespace SchurDescent
noncomputable section

private def retract (L : ℂ →ₗ[ℚ] ℚ) (s : PowerSeries ℂ) : PS :=
  PowerSeries.mk fun n => L (coeff n s)

private lemma retract_mul (L : ℂ →ₗ[ℚ] ℚ) (s : PowerSeries ℂ) (h : PS) :
    retract L (s * map (algebraMap ℚ ℂ) h) = retract L s * h := by
  ext n
  simp only [retract,coeff_mk,coeff_mul,map_sum,coeff_map]
  apply Finset.sum_congr rfl
  intro p hp
  rw [mul_comm,← Algebra.smul_def,L.map_smul]
  simp [mul_comm]

theorem descend {f a b : PS} (P : MvPolynomial (Fin 2) ℂ)
    (hP : (MvPolynomial.aeval ![map (algebraMap ℚ ℂ) a,map (algebraMap ℚ ℂ) b]) P =
      map (algebraMap ℚ ℂ) f) : f ∈ Algebra.adjoin ℚ {a,b} := by
  let I := Algebra.linearMap ℚ ℂ
  obtain ⟨L,hL⟩ := I.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (Rat.cast_injective (α:=ℂ)))
  have hret : retract L (map (algebraMap ℚ ℂ) f) = f := by
    ext n
    simp only [retract,coeff_mk,coeff_map]
    exact LinearMap.congr_fun hL (coeff n f)
  have hmem (p : MvPolynomial (Fin 2) ℂ) :
      retract L ((MvPolynomial.aeval ![map (algebraMap ℚ ℂ) a,map (algebraMap ℚ ℂ) b]) p)
        ∈ Algebra.adjoin ℚ {a,b} := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.aeval_C]
      have eq : retract L (algebraMap ℂ (PowerSeries ℂ) c) = C (L c) := by
        ext n
        rw [retract,coeff_mk]
        change L (coeff n (C c)) = coeff n (C (L c))
        by_cases hn : n=0 <;> simp [coeff_C,hn]
      rw [eq]
      exact (Algebra.adjoin ℚ {a,b}).algebraMap_mem (L c)
    | add p q hp hq =>
      rw [map_add]
      have eq (x y) : retract L (x+y) = retract L x + retract L y := by ext; simp [retract]
      rw [eq]
      exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul,MvPolynomial.aeval_X]
      fin_cases i
      · change retract L (_ * map (algebraMap ℚ ℂ) a) ∈ _
        rw [retract_mul]
        exact mul_mem hp (Algebra.subset_adjoin (by simp))
      · change retract L (_ * map (algebraMap ℚ ℂ) b) ∈ _
        rw [retract_mul]
        exact mul_mem hp (Algebra.subset_adjoin (by simp))
  simpa only [hP,hret] using hmem P
end
end SchurDescent
end

section
open SchurCoefficients
open PowerSeries UpperHalfPlane ModularForm ModularFormClass EisensteinSeries MatrixGroups
open OMA.S_arxiv_2607_27702
namespace SchurModular
noncomputable section

private def qHom : DirectSum ℤ (ModularForm 𝒮ℒ) →ₐ[ℂ] PowerSeries ℂ :=
  { qExpansionRingHom 1 one_pos one_mem_strictPeriods_SL with
    commutes' := by
      intro c
      change qExpansionRingHom 1 one_pos one_mem_strictPeriods_SL ((algebraMap ℂ _) c) = _
      rw [Algebra.algebraMap_eq_smul_one,DirectSum.one_def,← DirectSum.of_smul,qExpansionRingHom_apply]
      change qExpansion 1 (c • (1 : ModularForm 𝒮ℒ 0)) = _
      rw [ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,ModularForm.qExpansion_one,
        Algebra.algebraMap_eq_smul_one] }

private theorem map_eis4 : map (algebraMap ℚ ℂ) (eisenstein 3 240) = qExpansion 1 E₄ := by
  ext m
  rw [coeff_map,eisenstein,coeff_mk,E_qExpansion_coeff (k:=4) (by decide) ⟨2,rfl⟩]
  by_cases hm : m=0 <;> norm_num [hm,show bernoulli 4 = -1/30 by decide +kernel,ArithmeticFunction.sigma_apply]

private theorem map_eis6 : map (algebraMap ℚ ℂ) (eisenstein 5 (-504)) = qExpansion 1 E₆ := by
  ext m
  rw [coeff_map,eisenstein,coeff_mk,E_qExpansion_coeff (k:=6) (by decide) ⟨3,rfl⟩]
  by_cases hm : m=0 <;> norm_num [hm,show bernoulli 6 = 1/42 by decide +kernel,ArithmeticFunction.sigma_apply]

private theorem qHom_eval : qHom.comp evalE₄E₆ =
    (MvPolynomial.aeval ![map (algebraMap ℚ ℂ) (eisenstein 3 240),map (algebraMap ℚ ℂ) (eisenstein 5 (-504))]) := by
  ext i : 1
  fin_cases i <;> simp [map_eis4,map_eis6,qHom,evalE₄E₆]

theorem rational_qexp {k : ℤ} (F : ModularForm 𝒮ℒ k) (g : PS)
    (hg : map (algebraMap ℚ ℂ) g = qExpansion 1 F) :
    g ∈ Algebra.adjoin ℚ {eisenstein 3 240,eisenstein 5 (-504)} := by
  obtain ⟨P,hP⟩ := evalE₄E₆_surjective (DirectSum.of _ k F)
  apply SchurDescent.descend P
  rw [← qHom_eval,AlgHom.comp_apply,hP,hg]
  exact qExpansionRingHom_apply one_pos one_mem_strictPeriods_SL k F

noncomputable def moment (j : ℕ) : PS :=
  PowerSeries.mk fun m => ∑ d ∈ m.divisors, (d:ℚ)^j

theorem moment_mem_aux (j : ℕ) : moment (2*(j+1)+1) ∈
    Algebra.adjoin ℚ ({eisenstein 3 240,eisenstein 5 (-504)} : Set PS) := by
  let M := Algebra.adjoin ℚ ({eisenstein 3 240,eisenstein 5 (-504)} : Set PS)
  let k := 2*(j+1)+2
  let c := -(2*(k:ℚ)/bernoulli k)
  have hk : 3≤k := by dsimp [k]; omega
  have hev : Even k := ⟨j+2, by dsimp [k]; omega⟩
  have hbn : bernoulli k ≠ 0 := by
    intro hzero
    have he : 2*(j+2) = k := by dsimp [k]; omega
    have hz := riemannZeta_two_mul_nat (k:=j+2) (by omega)
    have hn : riemannZeta (2*((j+2:ℕ):ℂ)) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by simp; nlinarith [Nat.cast_nonneg (α:=ℝ) j])
    apply hn
    simpa [he,hzero] using hz
  have hc : c ≠ 0 := by dsimp [c]; exact neg_ne_zero.mpr (div_ne_zero (by positivity) hbn)
  have hq : map (algebraMap ℚ ℂ) (1+C c*moment (k-1)) = qExpansion 1 (E hk) := by
    ext m
    rw [coeff_map,map_add,coeff_C_mul,moment,coeff_mk,E_qExpansion_coeff hk hev m]
    by_cases hm : m=0
    · simp [hm]
    · simp [hm,coeff_one,c,ArithmeticFunction.sigma_apply]
  have h := M.smul_mem (M.sub_mem (rational_qexp (E hk) _ hq) M.one_mem) c⁻¹
  change _ ∈ M
  have he : 2*(j+1)+1 = k-1 := by dsimp [k]
  rw [he]
  convert h using 1
  simp only [add_sub_cancel_left, Algebra.smul_def]
  change moment (k-1) = C c⁻¹ * (C c * moment (k-1))
  rw [← mul_assoc,← map_mul,inv_mul_cancel₀ hc,map_one,one_mul]

theorem odd_moment_mem (j : ℕ) : moment (2*j+1) ∈ Qbig := by
  cases j with
  | zero =>
    have he : moment 1 = macMahon 1 := by ext n; simp [moment,coeff_first_mac]
    simpa [he] using mac_one_quasi
  | succ j =>
    exact Algebra.adjoin_mono
      (by intro s h; simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h ⊢; tauto) (moment_mem_aux j)
end
end SchurModular
end

section
namespace SchurNewton
open PowerSeries Finset OMA.S_arxiv_2607_27702



/-- Newton's identities for elementary symmetric functions of a finite set of
MacMahon variables. -/
theorem finite_newton (s : Finset ℕ) (k : ℕ) :
    (k:(PS))*elem s k = (-1)^(k+1) *
      ∑ a ∈ (antidiagonal k).filter (fun a => a.1 < k),
        (-1)^a.1 * elem s a.1 * ∑ i ∈ s, (macMahonVariable i)^a.2 := by
  classical
  let f (i : s) := macMahonVariable i.val
  let ev := MvPolynomial.aeval (R := ℚ) f
  have he (r : ℕ) : ev (MvPolynomial.esymm s ℚ r) = elem s r := by
    rw [show ev (MvPolynomial.esymm s ℚ r) =
      ((univ : Finset s).val.map f).esymm r from MvPolynomial.aeval_esymm_eq_multiset_esymm s ℚ r f]
    rw [← s.attach_eq_univ]
    change (s.val.attach.map (fun x => macMahonVariable x.val)).esymm r = _
    rw [Multiset.attach_map_val', Finset.esymm_map_val]
    rfl
  have hp (r : ℕ) : ev (MvPolynomial.psum s ℚ r) = ∑ i ∈ s, (macMahonVariable i)^r := by
    simp only [ev, MvPolynomial.psum,map_sum,map_pow,MvPolynomial.aeval_X]
    rw [← s.attach_eq_univ]
    exact Finset.sum_attach s (fun i : ℕ => (macMahonVariable i)^r)
  have hn := congrArg ev (MvPolynomial.mul_esymm_eq_sum s ℚ k)
  simpa only [map_mul,map_natCast,map_pow,map_neg,map_one,map_sum,he,hp] using hn

private theorem trunc_ps {n j : ℕ} (hj : j ≤ n) (k : ℕ) (hk : 0 < k) :
    coeff j (∑ i ∈ Icc 1 n, (macMahonVariable i)^k) = coeff j (ps k) := by
  simp only [ps, coeff_mk, map_sum]
  symm
  apply sum_subset (Icc_subset_Icc_right hj)
  intro i hi hij
  have hi' := mem_Icc.mp hi
  have hij' : j < i := by by_contra! hn; exact hij (mem_Icc.mpr ⟨hi'.1,hn⟩)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [pow_succ,coeff_mul]
  apply sum_eq_zero
  intro p hp
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hp' : p.2 < i := by omega
  simp [macMahonVariable, Nat.div_eq_of_lt hp']

private theorem same_refl (n : ℕ) (f : (PS)) : same n f f := fun _ _ => rfl

private theorem same_sum {α : Type*} (s : Finset α) (n : ℕ) (a b : α → (PS))
    (h : ∀ i ∈ s, same n (a i) (b i)) :
    same n (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  intro j hj
  simp only [map_sum]
  exact sum_congr rfl fun i hi => h i hi j hj

/-- Each coefficient of the infinite-variable identity already occurs in the
ordinary identity for the variables of index at most its degree. -/
theorem infinite_newton (k : ℕ) :
    (k:(PS))*macMahon k = (-1)^(k+1) *
      ∑ a ∈ (antidiagonal k).filter (fun a => a.1 < k),
        (-1)^a.1 * macMahon a.1 * ps a.2 := by
  ext n
  let s := Icc 1 n
  have he (r : ℕ) : same n (elem s r) (macMahon r) := fun _ hj => trunc_elem hj r
  rw [← (same_mul (same_refl n (k:(PS))) (he k)) n le_rfl, finite_newton]
  refine same_mul (same_refl n _) (same_sum _ _ _ _ ?_) n le_rfl
  rintro ⟨i,j⟩ h
  have hm := Finset.mem_filter.mp h
  have hk := Finset.HasAntidiagonal.mem_antidiagonal.mp hm.1
  have hlt := hm.2
  change i<k at hlt
  change i+j=k at hk
  exact same_mul (same_mul (same_refl n _) (he i)) fun _ hn => trunc_ps hn j (by omega)

/-- A rational subalgebra containing all positive MacMahon power sums contains
every elementary MacMahon series. -/
theorem macMahon_mem_of_ps_mem (M : Subalgebra ℚ (PS)) (hp : ∀ k : ℕ, 0 < k → ps k ∈ M)
    (r : ℕ) : macMahon r ∈ M := by
  induction r using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k = 0
    · subst k
      have hz : macMahon 0 = 1 := by
        ext n
        rw [← trunc_elem (le_refl n), elem_zero]
      rw [hz]
      exact M.one_mem
    have hmem : (k:(PS))*macMahon k ∈ M := by
      rw [infinite_newton]
      apply M.mul_mem (M.pow_mem (M.neg_mem M.one_mem) _)
      apply M.sum_mem
      rintro ⟨i,j⟩ h
      obtain ⟨hm, hi⟩ := mem_filter.mp h
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hm
      change i<k at hi
      change i+j=k at hsum
      exact M.mul_mem (M.mul_mem (M.pow_mem (M.neg_mem M.one_mem) _) (ih i hi)) (hp j (by omega))
    have h := M.mul_mem (M.algebraMap_mem (k:ℚ)⁻¹) hmem
    rw [← mul_assoc, ← map_natCast (algebraMap ℚ (PS)) k, ← map_mul,
      inv_mul_cancel₀ (by exact_mod_cast hk), map_one, one_mul] at h
    exact h

end SchurNewton
end

section
open PowerSeries Finset OMA.S_arxiv_2607_27702
namespace SchurQuasi

private theorem ps_as_moment (r : ℕ) :
    ∃ (s : Finset ℕ) (a : ℕ → ℚ),
      SchurNewton.ps (r+1) = ∑ j ∈ s,C (a j)*SchurModular.moment (2*j+1) := by
  obtain ⟨s,a,ha⟩ := SchurKernel.binom_into_moments r
  refine ⟨s,a,?_⟩
  ext n
  rw [SchurNewton.ps_coeff r n]
  simp only [coeff_mk,map_sum,coeff_C_mul,SchurModular.moment]
  simp_rw [ha,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem all_mac_quasi (r : ℕ) : macMahon r ∈ Qbig := by
  let M := Qbig
  apply SchurNewton.macMahon_mem_of_ps_mem M _ r
  intro k hk
  obtain ⟨s,a,hs⟩ := ps_as_moment (k-1)
  rw [Nat.sub_add_cancel hk] at hs
  rw [hs]
  exact M.sum_mem (fun j _ => M.mul_mem (M.algebraMap_mem (a j)) (SchurModular.odd_moment_mem j))

end SchurQuasi


open SchurCoefficients
open PowerSeries Finset OMA.S_arxiv_2607_27702
namespace SchurKernel
theorem binom_three (n : ℕ) : (n:ℚ)^3 = n+6*((n+1).choose 3:ℚ) := by
  cases n with
  | zero => norm_num [Nat.choose]
  | succ n =>
    have h := Nat.descFactorial_eq_factorial_mul_choose (n+2) 3
    norm_num [Nat.descFactorial_succ,Nat.factorial_succ] at h
    have hh : (n:ℚ)*((n+1)*(n+2)) = 6*((n+2).choose 3:ℚ) := by exact_mod_cast h
    push_cast
    linear_combination hh

theorem binom_five (n : ℕ) : (n:ℚ)^5 = n+30*((n+1).choose 3:ℚ)+120*((n+2).choose 5:ℚ) := by
  have hc := binom_three n
  cases n with
  | zero => norm_num [Nat.choose]
  | succ n =>
    cases n with
    | zero => norm_num [Nat.choose]
    | succ n =>
      have h := Nat.descFactorial_eq_factorial_mul_choose (n+4) 5
      norm_num [Nat.descFactorial_succ,Nat.factorial_succ] at h
      rw [show n+4-3=n+1 by omega,show n+4-2=n+2 by omega] at h
      have hh : (n:ℚ)*((n+1)*((n+2)*((n+3)*(n+4)))) = 120*((n+4).choose 5:ℚ) := by exact_mod_cast h
      push_cast at hc ⊢
      linear_combination 5*hc + hh

end SchurKernel
open PowerSeries Finset OMA.S_arxiv_2607_27702 SchurNewton
namespace SchurLambert
noncomputable section

def G := Subring.closure (Set.range fun r : ℕ => macMahon (r+1))

theorem ps_mem (k : ℕ) (hk : 0<k) : ps k ∈ G := by
  have a0 : macMahon 0=1 := by
    ext n
    rw [← trunc_elem (le_refl n),elem_zero]
  have am (r : ℕ) : macMahon r ∈ G := by
    cases r with
    | zero => rw [a0]; exact G.one_mem
    | succ r => exact Subring.subset_closure ⟨r,rfl⟩
  induction k using Nat.strong_induction_on with
  | h k ih =>
    let t := (antidiagonal k).filter (fun a => a.1 < k)
    let F (a : ℕ × ℕ) := (-1:PS)^a.1 * macMahon a.1 * ps a.2
    have hsum : ∑ a ∈ t, F a ∈ G := by
      have hmem := G.mul_mem (G.pow_mem (G.neg_mem G.one_mem) (k+1))
        (G.mul_mem (natCast_mem G k) (am k))
      rw [infinite_newton,← mul_assoc,← pow_add,Even.neg_one_pow ⟨k+1,rfl⟩,one_mul] at hmem
      exact hmem
    have pairmem : (0,k) ∈ t := mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp),hk⟩
    have htail : ∑ a ∈ t.erase (0,k), F a ∈ G := by
      apply G.sum_mem
      rintro ⟨i,j⟩ hij
      have hh := mem_erase.mp hij
      have hpair := mem_filter.mp hh.2
      have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hpair.1
      have hl := hpair.2
      change i+j=k at he
      change i<k at hl
      have hi : i ≠ 0 := by intro e; subst i; simp_all
      exact G.mul_mem (G.mul_mem (G.pow_mem (G.neg_mem G.one_mem) _) (am i)) (ih j (by omega) (by omega))
    have hg := G.sub_mem hsum htail
    rw [sum_erase_eq_sub pairmem,sub_sub_cancel] at hg
    simpa [F,a0] using hg

def lambert (f : ℕ → ℚ) : PS := PowerSeries.mk fun n => ∑ d ∈ n.divisors, f d

theorem ps_lambert (r : ℕ) : ps (r+1) =
    lambert fun d => ((d+r).choose (2*r+1):ℚ) := by
  ext n
  simp only [ps_coeff,lambert,coeff_mk]

end
end SchurLambert

open SchurLambert SchurNewton
namespace SchurNewton
private theorem coeff_nat_mul (n k : ℕ) (f : PS) :
    coeff n ((k:PS)*f) = (k:ℚ)*coeff n f := by
  rw [← map_natCast C k,coeff_C_mul]

private theorem coeff_num_mul (n k : ℕ) [k.AtLeastTwo] (f : PS) :
    coeff n (ofNat(k)*f) = (ofNat(k):ℚ)*coeff n f := by
  simpa only [Nat.cast_ofNat] using coeff_nat_mul n (ofNat(k)) f


private theorem sigma35 (n : ℕ) :
    (∑ d ∈ n.divisors, (d:ℚ)^3) = coeff n (macMahon 1) + 6*coeff n (ps 2) ∧
    (∑ d ∈ n.divisors, (d:ℚ)^5) = coeff n (macMahon 1) + 30*coeff n (ps 2) + 120*coeff n (ps 3) := by
  rw [show 2=1+1 by decide,ps_lambert 1,ps_lambert 2]
  simp only [coeff_first_mac,lambert,coeff_mk,Finset.mul_sum,← Finset.sum_add_distrib]
  exact ⟨sum_congr rfl (fun d _ => SchurKernel.binom_three d),sum_congr rfl (fun d _ => SchurKernel.binom_five d)⟩
theorem eisen_four : eisenstein 3 240 = 1+240*(macMahon 1+6*ps 2) := by
  ext n
  rw [map_add,coeff_num_mul n 240,map_add,coeff_num_mul n 6,← (sigma35 n).1,eisenstein,coeff_mk]
  by_cases hn : n=0 <;> simp [hn,coeff_one]

theorem eisen_six : eisenstein 5 (-504) = 1-504*(macMahon 1+30*ps 2+120*ps 3) := by
  ext n
  rw [map_sub,coeff_num_mul n 504,map_add,map_add,coeff_num_mul n 30,coeff_num_mul n 120,← (sigma35 n).2,eisenstein,coeff_mk]
  by_cases hn : n=0 <;> simp [hn,coeff_one]

end SchurNewton

private theorem eisen_in_ring :
    ({eisenstein 1 (-24),eisenstein 3 240,eisenstein 5 (-504)} : Set (PS)) ⊆ G := by
  have g1 : macMahon 1 ∈ G := Subring.subset_closure ⟨0,rfl⟩
  have gP2 := ps_mem 2 (by decide)
  have gP3 := ps_mem 3 (by decide)
  have h24 : (C (24:ℚ) : PS)=24 := by norm_cast
  have hE2 : eisenstein 1 (-24) = 1-24*macMahon 1 := by rw [← h24,mac_one_eisen]; ring
  rintro f (rfl|rfl|rfl)
  · rw [hE2]
    exact G.sub_mem G.one_mem (G.mul_mem (ofNat_mem ..) g1)
  · rw [eisen_four]
    exact G.add_mem G.one_mem (G.mul_mem (ofNat_mem ..) (G.add_mem g1 (G.mul_mem (ofNat_mem ..) gP2)))
  · rw [eisen_six]
    exact G.sub_mem G.one_mem (G.mul_mem (ofNat_mem ..)
      (G.add_mem (G.add_mem g1 (G.mul_mem (ofNat_mem ..) gP2)) (G.mul_mem (ofNat_mem ..) gP3)))

open PowerSeries
namespace SchurBridge

private theorem clear_closure {S : Set (PS)} {f : PS}
    (hf : f ∈ Algebra.adjoin ℚ S) :
    ∃ n : ℕ, 0 < n ∧ (n : PS) * f ∈ Subring.closure S := by
  let G := Subring.closure S
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact ⟨1, by decide, by simpa using Subring.subset_closure hx⟩
  | algebraMap q =>
    refine ⟨q.den, q.den_pos, ?_⟩
    have h : (q.den : ℚ) * q = q.num := by rw [mul_comm, Rat.mul_den_eq_num]
    have e := congrArg (algebraMap ℚ (PS)) h
    rw [map_mul, map_natCast, map_intCast] at e
    rw [e]
    exact intCast_mem G _
  | add x y hx hy ix iy =>
    obtain ⟨m, hm, hmx⟩ := ix
    obtain ⟨n, hn, hny⟩ := iy
    refine ⟨m*n, Nat.mul_pos hm hn, ?_⟩
    convert G.add_mem (G.mul_mem (natCast_mem G n) hmx) (G.mul_mem (natCast_mem G m) hny) using 1
    push_cast
    ring
  | mul x y hx hy ix iy =>
    obtain ⟨m, hm, hmx⟩ := ix
    obtain ⟨n, hn, hny⟩ := iy
    refine ⟨m*n, Nat.mul_pos hm hn, ?_⟩
    convert G.mul_mem hmx hny using 1
    push_cast
    ring

private theorem approximate_closure (M : Subalgebra ℚ (PS))
    (G : Subring (PS)) (n : ℕ) {S : Set (PS)}
    (approx : ∀ x ∈ S, ∃ y ∈ M, y ∈ G ∧ ∃ g ∈ G, x = y + (n : PS)*g)
    {f : PS} (hf : f ∈ Subring.closure S) :
    ∃ y ∈ M, y ∈ G ∧ ∃ g ∈ G, f = y + (n : PS)*g := by
  induction hf using Subring.closure_induction with
  | mem x hx => exact approx x hx
  | zero => exact ⟨0, M.zero_mem, G.zero_mem, 0, G.zero_mem, by simp⟩
  | one => exact ⟨1, M.one_mem, G.one_mem, 0, G.zero_mem, by simp⟩
  | add x y hx hy ix iy =>
    obtain ⟨a, ha, ga, b, hb, rfl⟩ := ix
    obtain ⟨c, hc, gc, d, hd, rfl⟩ := iy
    exact ⟨a+c, M.add_mem ha hc, G.add_mem ga gc, b+d, G.add_mem hb hd, by ring⟩
  | neg x hx ix =>
    obtain ⟨a, ha, ga, b, hb, rfl⟩ := ix
    exact ⟨-a, M.neg_mem ha, G.neg_mem ga, -b, G.neg_mem hb, by ring⟩
  | mul x y hx hy ix iy =>
    obtain ⟨a, ha, ga, b, hb, rfl⟩ := ix
    obtain ⟨c, hc, gc, d, hd, rfl⟩ := iy
    refine ⟨a*c, M.mul_mem ha hc, G.mul_mem ga gc, a*d+b*c+(n : PS)*b*d, ?_, by ring⟩
    exact G.add_mem (G.add_mem (G.mul_mem ga hd) (G.mul_mem hb gc))
      (G.mul_mem (G.mul_mem (natCast_mem G n) hb) hd)

theorem decompose_mixed (M : Subalgebra ℚ (PS))
    (G : Subring (PS)) (S : Set (PS))
    (approx : ∀ n : ℕ, 0 < n → ∀ x ∈ S, ∃ y ∈ M, y ∈ G ∧
      ∃ g ∈ G, x = y + (n : PS)*g)
    {f : PS} (hQ : f ∈ Algebra.adjoin ℚ S) :
    ∃ y ∈ M, ∃ g ∈ G, f = y + g := by
  obtain ⟨n, hn, hnf⟩ := clear_closure hQ
  obtain ⟨y, hM, _, g, hg, he⟩ := approximate_closure M G n (approx n hn) hnf
  have hdiff : (n : PS)*(f-g) = y := by rw [mul_sub, he]; ring
  have hM' := M.smul_mem hM (1/(n : ℚ))
  have hscale : (1/(n : ℚ)) • y = f - g := by
    rw [← hdiff, Algebra.smul_def, ← mul_assoc]
    have heq : algebraMap ℚ (PS) (1/(n : ℚ)) * (n : PS) = 1 := by
      rw [← map_natCast (algebraMap ℚ (PS)), ← map_mul]
      simp [Nat.ne_of_gt hn]
    rw [heq, one_mul]
  rw [hscale] at hM'
  exact ⟨f-g,hM',g,hg,by ring⟩

end SchurBridge
open PowerSeries Finset OMA.S_arxiv_2607_27702

namespace SchurApprox
noncomputable section

def multiplier (r : ℕ) : ℤ :=
  (-1)^r * ((2*r+1).choose r : ℤ) * (r+1)

private theorem factorial_identity (r : ℕ) :
    (2*r+1).choose r * (r+1) * r.factorial^2 = (2*r+1).factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (n:=2*r+1) (k:=r) (by omega)
  rw [show 2*r+1-r=r+1 by omega, Nat.factorial_succ] at h
  convert h using 1; ring

theorem multiplier_rec (r : ℕ) :
    (multiplier (r+1):ℚ) * ((r:ℚ)+1)^2 =
    -(multiplier r:ℚ) * (2*r+2)*(2*r+3) := by
  have a := factorial_identity r
  have b := factorial_identity (r+1)
  rw [show 2*(r+1)+1=(2*r+2)+1 by omega, Nat.factorial_succ (2*r+2),
    Nat.factorial_succ (2*r+1),← a, Nat.factorial_succ r] at b
  have b' : ((2*r+3).choose (r+1):ℚ)*(r+2)*(((r:ℚ)+1)*(r.factorial:ℚ))^2 =
      (2*r+3)*(2*r+2)*(((2*r+1).choose r:ℚ)*(r+1)*(r.factorial:ℚ)^2) := by
    rw [← mul_assoc (2*r+2+1) (2*r+1+1)] at b
    exact_mod_cast b
  unfold multiplier
  push_cast
  rw [pow_succ]
  apply mul_right_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)) :
    (r.factorial:ℚ)^2 ≠ 0)
  simp only [show 2*(r+1)+1=2*r+3 by omega]
  linear_combination -(-1:ℚ)^r * b'

theorem adjusted_kernel (r : ℕ) : ∃ P : Polynomial ℚ, ∀ n : ℕ,
    (multiplier r : ℚ)*((n+r).choose (2*r+1):ℚ) =
      (n:ℚ) + (n:ℚ)^3*P.eval ((n:ℚ)^2) := by
  induction r with
  | zero => exact ⟨0,fun n => by simp [multiplier]⟩
  | succ r ih =>
    obtain ⟨P, hP⟩ := ih
    let c : ℚ := ((r:ℚ)+1)^2
    refine ⟨P - Polynomial.C c⁻¹*(1+Polynomial.X*P),fun n => ?_⟩
    have hrec := SchurKernel.odd_binom_rec r n
    have hL := multiplier_rec r
    have hn := hP n
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C]
    have hc : c ≠ 0 := by dsimp [c]; positivity
    apply mul_left_cancel₀ hc
    simp only [show n+(r+1)=n+r+1 by omega, show 2*(r+1)+1=2*r+3 by omega]
    calc
      _ = ((multiplier (r+1):ℚ)*((r:ℚ)+1)^2)*((n+r+1).choose (2*r+3):ℚ) := by dsimp [c]; ring
      _ = -(multiplier r:ℚ)*(((2*(r:ℚ)+2)*(2*r+3))*((n+r+1).choose (2*r+3):ℚ)) := by rw [hL]; ring
      _ = (c-(n:ℚ)^2)*((multiplier r:ℚ)*((n+r).choose (2*r+1):ℚ)) := by rw [hrec]; dsimp [c]; ring
      _ = _ := by rw [hn]; field_simp; ring
end
end SchurApprox
open PowerSeries Finset OMA.S_arxiv_2607_27702
open UpperHalfPlane ModularForm ModularFormClass EisensteinSeries MatrixGroups
open SchurModular SchurLambert SchurNewton
namespace SchurApprox
noncomputable section

abbrev Modular := Algebra.adjoin ℚ ({eisenstein 3 240,eisenstein 5 (-504)} : Set (PS))

theorem higher_moment_mem (j : ℕ) : moment (2*(j+1)+1) ∈ Modular :=
  SchurModular.moment_mem_aux j

theorem cubic_lambert_mem (P : Polynomial ℚ) :
    lambert (fun d => (d:ℚ)^3 * P.eval ((d:ℚ)^2)) ∈ Modular := by
  have eq : lambert (fun d => (d:ℚ)^3 * P.eval ((d:ℚ)^2)) =
      ∑ j ∈ P.support, C (P.coeff j)*moment (2*(j+1)+1) := by
    ext n
    simp only [lambert,coeff_mk,map_sum,coeff_C_mul,moment]
    simp_rw [Polynomial.eval_eq_sum,Polynomial.sum_def,Finset.mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro d _
    rw [show 2*(j+1)+1=2*j+3 by omega,pow_add,pow_mul]
    ring
  rw [eq]
  exact Modular.sum_mem fun j _ => Modular.mul_mem (Modular.algebraMap_mem _) (higher_moment_mem j)

end
end SchurApprox

open PowerSeries Finset SchurLambert SchurNewton
open OMA.S_arxiv_2607_27702
namespace SchurApprox
noncomputable section

theorem adjust_eisenstein (r : ℕ) :
    eisenstein 1 (-24) + 24*(multiplier r:PS)*ps (r+1) ∈ Modular := by
  obtain ⟨P,hP⟩ := adjusted_kernel r
  let L := lambert (fun d => (d:ℚ)^3 * P.eval ((d:ℚ)^2))
  have hL : L ∈ Modular := cubic_lambert_mem P
  have h : (multiplier r : PS)*ps (r+1) = macMahon 1 + L := by
    rw [ps_lambert, ← map_intCast (C : ℚ →+* PS)]
    ext n
    simp only [coeff_C_mul,map_add,coeff_first_mac,L,lambert,coeff_mk]
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    exact sum_congr rfl fun d _ => hP d
  have he := mac_one_eisen
  rw [show C (24:ℚ) = (24:PS) by norm_cast] at he
  have eq : eisenstein 1 (-24) + 24*(multiplier r:PS)*ps (r+1) = 1+24*L := by
    rw [mul_assoc, h]
    linear_combination he
  rw [eq]
  exact Modular.add_mem Modular.one_mem (Modular.mul_mem (ofNat_mem ..) hL)

theorem approximate_eisenstein (m : ℕ) (hm : 0 < m) :
    ∃ y ∈ Modular, y ∈ G ∧ ∃ g ∈ G,
      eisenstein 1 (-24) = y + (m:PS)*g := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let b : ℤ := (-1)^r * ((2*r+1).choose r:ℤ)
  have hp := ps_mem (r+1) (by omega)
  have he : eisenstein 1 (-24) ∈ G := eisen_in_ring (by simp)
  have hL : (multiplier r:PS) = (b:PS)*(r+1) := by simp [multiplier,b]
  refine ⟨_, adjust_eisenstein r, G.add_mem he (G.mul_mem (G.mul_mem (ofNat_mem ..)
    (intCast_mem G _)) hp), -(24:PS)*(b:PS)*ps (r+1), ?_, ?_⟩
  · exact G.mul_mem (G.mul_mem (G.neg_mem (ofNat_mem ..)) (intCast_mem G _)) hp
  · rw [hL]
    push_cast
    ring

end
end SchurApprox

open PowerSeries OMA.S_arxiv_2607_27702 SchurLambert
namespace SchurApprox
noncomputable section

theorem additive_decomposition (f : PS) :
    f ∈ Qbig ↔ ∃ y ∈ Modular, ∃ g ∈ G, f = y + g := by
  let S : Set (PS) := {eisenstein 1 (-24),eisenstein 3 240,eisenstein 5 (-504)}
  let Q := Algebra.adjoin ℚ S
  have hMQ : Modular ≤ Q := Algebra.adjoin_mono (by
    intro x hx
    simp only [S,Set.mem_insert_iff,Set.mem_singleton_iff] at hx ⊢
    tauto)
  have hGQ : G ≤ Q.toSubring := Subring.closure_le.mpr
    (by rintro _ ⟨r,rfl⟩; exact SchurQuasi.all_mac_quasi _)
  constructor
  · intro hf
    have hmem : f ∈ Q := hf
    apply SchurBridge.decompose_mixed Modular G S _ hmem
    intro m hm x hx
    have hxG := eisen_in_ring hx
    rcases (show x = eisenstein 1 (-24) ∨ x = eisenstein 3 240 ∨ x = eisenstein 5 (-504) by simpa [S] using hx) with h | h | h
    · subst x; exact approximate_eisenstein m hm
    · subst x; exact ⟨_, Algebra.subset_adjoin (by simp),hxG,0,G.zero_mem,by simp⟩
    · subst x; exact ⟨_, Algebra.subset_adjoin (by simp),hxG,0,G.zero_mem,by simp⟩
  · rintro ⟨y,hy,g,hg,rfl⟩
    exact Q.add_mem (hMQ hy) (hGQ hg)
end
end SchurApprox

theorem OMA.solution : OMA.R_arxiv_2607_27702_R2.H2 := SchurApprox.additive_decomposition
