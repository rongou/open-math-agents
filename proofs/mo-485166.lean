import OMAStatements.S_mo_485166
import Mathlib

-- Siegel–Walfisz dependency slice from OpenAI's public PrimeGaps library.
-- Apache-2.0: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/LICENSE
-- https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/PrimeGaps

namespace OAI

namespace LargePrimeGaps

open Filter

open Set Filter MeasureTheory

open scoped Topology ContDiff

noncomputable def residueSlice (f : ℕ → ℝ) (L U q c : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Ioc L U).filter (fun n => n % q = c), f n

noncomputable def residuePrefix (f : ℕ → ℝ) (Y q c : ℕ) : ℝ :=
  residueSlice f 0 Y q c

end LargePrimeGaps

end OAI

namespace OAI

namespace LargePrimeGaps

open Filter

open Set Filter MeasureTheory

open scoped Topology ContDiff

open Asymptotics

open Asymptotics

open Asymptotics

open scoped Classical

open scoped ContDiff

open Topology

open scoped Convolution ContDiff Pointwise

noncomputable def primeCharacterPrefix (x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n∈Finset.Ioc 0 ⌊x⌋₊, χ (n:ZMod q)*(ArithmeticFunction.vonMangoldt n:ℂ)

noncomputable def primeCharacterError (x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  primeCharacterPrefix x χ-if χ=1 then (x:ℂ) else 0

theorem character_prefix_orthogonality (x : ℝ) {q c : ℕ} (hq : 0<q)
    (hc : c<q) (hcop : Nat.Coprime c q) :
    ∑ χ : DirichletCharacter ℂ q, χ (c:ZMod q)⁻¹*primeCharacterPrefix x χ=
      (q.totient:ℂ)*(residuePrefix ArithmeticFunction.vonMangoldt ⌊x⌋₊ q c:ℂ) := by
  classical
  have : NeZero q := ⟨ne_of_gt hq⟩
  have hu : IsUnit (c:ZMod q) := (ZMod.isUnit_iff_coprime c q).mpr hcop
  have he (n : ℕ) : (c:ZMod q)=(n:ZMod q) ↔ n%q=c := by
    rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hc]
    exact eq_comm
  unfold primeCharacterPrefix
  simp_rw [Finset.mul_sum,←mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [←Finset.sum_mul,DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu,he]
  simp only [residuePrefix,residueSlice,Complex.ofReal_sum,Finset.sum_filter,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  split_ifs <;> simp

theorem character_error_orthogonality (x : ℝ) {q c : ℕ} (hq : 0<q)
    (hc : c<q) (hcop : Nat.Coprime c q) :
    ∑ χ : DirichletCharacter ℂ q, χ (c:ZMod q)⁻¹*primeCharacterError x χ=
      (q.totient:ℂ)*((residuePrefix ArithmeticFunction.vonMangoldt ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ) := by
  classical
  have : NeZero q := ⟨ne_of_gt hq⟩
  have hu : IsUnit (c:ZMod q) := (ZMod.isUnit_iff_coprime c q).mpr hcop
  have huinv : IsUnit (c:ZMod q)⁻¹ := by
    obtain ⟨u,hu⟩ := hu
    rw [←hu,ZMod.inv_coe_unit]
    exact (u⁻¹).isUnit
  have ht : (q.totient:ℂ)≠0 := by exact_mod_cast ne_of_gt (Nat.totient_pos.mpr hq)
  simp only [primeCharacterError,mul_sub,Finset.sum_sub_distrib]
  rw [character_prefix_orthogonality x hq hc hcop]
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,MulChar.one_apply huinv,one_mul]
  push_cast
  field_simp

theorem endpointClassError_le_character_sum (x : ℝ) {q c : ℕ} (hq : 0<q)
    (hc : c<q) (hcop : Nat.Coprime c q) :
    |residuePrefix ArithmeticFunction.vonMangoldt ⌊x⌋₊ q c-x/q.totient|≤
      (∑ χ : DirichletCharacter ℂ q, ‖primeCharacterError x χ‖)/(q.totient:ℝ) := by
  have hphi : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  apply (le_div_iff₀ hphi).mpr
  have hh := character_error_orthogonality x hq hc hcop
  calc
    _ = ‖(q.totient:ℂ)*((residuePrefix ArithmeticFunction.vonMangoldt ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ)‖ := by
      rw [norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,mul_comm]
    _ = ‖∑ χ : DirichletCharacter ℂ q, χ (c:ZMod q)⁻¹*primeCharacterError x χ‖ := congrArg norm hh.symm
    _ ≤ ∑ χ : DirichletCharacter ℂ q, ‖χ (c:ZMod q)⁻¹*primeCharacterError x χ‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro χ _
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)

noncomputable def characterMeanError (x : ℝ) (q : ℕ) : ℝ :=
  (∑ χ : DirichletCharacter ℂ q, ‖primeCharacterError x χ‖)/(q.totient:ℝ)

theorem zz10 (X : ℕ) {q : ℕ} (hq : 0<q) :
    (∑ n∈(Finset.Ioc 0 X).filter (fun n => ¬Nat.Coprime n q),
      ArithmeticFunction.vonMangoldt n)≤(Nat.log 2 X:ℝ)*Real.log q := by
  classical
  let S := (Finset.Ioc 0 X).filter (fun n => ¬Nat.Coprime n q ∧ ArithmeticFunction.vonMangoldt n≠0)
  have he : (∑ n∈(Finset.Ioc 0 X).filter (fun n => ¬Nat.Coprime n q),
      ArithmeticFunction.vonMangoldt n)=∑ n∈S,ArithmeticFunction.vonMangoldt n := by
    simp only [S,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hcop : Nat.Coprime n q <;> by_cases hn : ArithmeticFunction.vonMangoldt n=0 <;> simp [hcop,hn]
  rw [he]
  have hsub : S⊆(q^(Nat.log 2 X)).divisors := by
    intro n hn
    obtain ⟨hnI,hnq,hnv⟩ := Finset.mem_filter.mp hn
    obtain ⟨p,k,hp,_hk,hpkn⟩ := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hnv
    have hp' : p.Prime := Nat.prime_iff.mpr hp
    have hdp : p∣q := by
      by_contra hd
      have hc := (hp'.coprime_iff_not_dvd).mpr hd
      exact hnq (hpkn ▸ hc.pow_left k)
    have hkX : k≤Nat.log 2 X := by
      apply Nat.le_log_of_pow_le (by norm_num : 1<2)
      calc
        2^k≤p^k := Nat.pow_le_pow_left hp'.two_le k
        _ = n := hpkn
        _ ≤ X := (Finset.mem_Ioc.mp hnI).2
    apply Nat.mem_divisors.mpr
    refine ⟨?_,pow_ne_zero _ (ne_of_gt hq)⟩
    rw [←hpkn]
    exact (pow_dvd_pow_of_dvd hdp k).trans (pow_dvd_pow q hkX)
  calc
    _ ≤ ∑ n∈(q^(Nat.log 2 X)).divisors,ArithmeticFunction.vonMangoldt n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = Real.log ((q^(Nat.log 2 X):ℕ):ℝ) := ArithmeticFunction.vonMangoldt_sum
    _ = _ := by rw [Nat.cast_pow,Real.log_pow]

theorem primitiveCharacter_eq_one_iff {q : ℕ} (hq : 0<q) (χ : DirichletCharacter ℂ q) :
    χ.primitiveCharacter=1 ↔ χ=1 := by
  have : NeZero q := ⟨ne_of_gt hq⟩
  constructor
  · intro h
    rw [←DirichletCharacter.changeLevel_primitiveCharacter χ,h,DirichletCharacter.changeLevel_one]
  · rintro rfl
    exact DirichletCharacter.primitiveCharacter_one

theorem zz12 (x : ℝ) {q : ℕ} (hq : 0<q)
    (χ : DirichletCharacter ℂ q) :
    ‖primeCharacterPrefix x χ-primeCharacterPrefix x χ.primitiveCharacter‖≤
      (Nat.log 2 ⌊x⌋₊:ℝ)*Real.log q := by
  have hsame (n : ℕ) (hn : Nat.Coprime n q) :
      χ.primitiveCharacter (n:ZMod χ.conductor)=χ (n:ZMod q) := by
    simpa only [Int.cast_natCast] using χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime
  have hzero (n : ℕ) (hn : ¬Nat.Coprime n q) : χ (n:ZMod q)=0 :=
    χ.map_nonunit (fun h => hn ((ZMod.isUnit_iff_coprime n q).mp h))
  calc
    _ = ‖∑ n∈Finset.Ioc 0 ⌊x⌋₊,(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
        (ArithmeticFunction.vonMangoldt n:ℂ)‖ := by
      congr 1
      simp only [primeCharacterPrefix,sub_mul,Finset.sum_sub_distrib]
    _ ≤ ∑ n∈Finset.Ioc 0 ⌊x⌋₊,‖(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
        (ArithmeticFunction.vonMangoldt n:ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ n∈(Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬Nat.Coprime n q),ArithmeticFunction.vonMangoldt n := by
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro n _
      by_cases hn : Nat.Coprime n q
      · simp [hn,hsame n hn]
      · simp only [if_pos hn,hzero n hn,zero_sub,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg
          (χ.primitiveCharacter.norm_le_one _)
    _ ≤ _ := zz10 _ hq

theorem zz18 (x : ℝ) {q : ℕ} (hq : 0<q)
    (χ : DirichletCharacter ℂ q) :
    ‖primeCharacterError x χ-primeCharacterError x χ.primitiveCharacter‖≤
      (Nat.log 2 ⌊x⌋₊:ℝ)*Real.log q := by
  have he : primeCharacterError x χ-primeCharacterError x χ.primitiveCharacter=
      primeCharacterPrefix x χ-primeCharacterPrefix x χ.primitiveCharacter := by
    simp only [primeCharacterError,primitiveCharacter_eq_one_iff hq χ]
    ring
  rw [he]
  exact zz12 x hq χ

theorem primeCharacterError_le_primitive (x : ℝ) {q : ℕ} (hq : 0<q)
    (χ : DirichletCharacter ℂ q) :
    ‖primeCharacterError x χ‖≤‖primeCharacterError x χ.primitiveCharacter‖+
      (Nat.log 2 ⌊x⌋₊:ℝ)*Real.log q := by
  have hn := norm_add_le (primeCharacterError x χ.primitiveCharacter)
    (primeCharacterError x χ-primeCharacterError x χ.primitiveCharacter)
  rw [add_sub_cancel] at hn
  exact hn.trans (add_le_add_right (zz18 x hq χ) _)

theorem zz1a (x : ℝ) {q : ℕ} (hq : 0<q) :
    characterMeanError x q≤
      (∑ χ : DirichletCharacter ℂ q,‖primeCharacterError x χ.primitiveCharacter‖)/(q.totient:ℝ)+
      (Nat.log 2 ⌊x⌋₊:ℝ)*Real.log q := by
  have : NeZero q := ⟨ne_of_gt hq⟩
  have hphi : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hcard : Fintype.card (DirichletCharacter ℂ q)=q.totient := by
    simpa only [Nat.card_eq_fintype_card] using
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  unfold characterMeanError
  calc
    _ ≤ (∑ χ : DirichletCharacter ℂ q,(‖primeCharacterError x χ.primitiveCharacter‖+
        (Nat.log 2 ⌊x⌋₊:ℝ)*Real.log q))/(q.totient:ℝ) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun χ _ => primeCharacterError_le_primitive x hq χ)) hphi.le
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,hcard,nsmul_eq_mul,add_div]
      congr 1
      exact mul_div_cancel_left₀ _ hphi.ne'

end LargePrimeGaps

end OAI

namespace OAI

namespace LargePrimeGaps

open Filter

open Set Filter MeasureTheory

open scoped Topology ContDiff

open Asymptotics

open Asymptotics

open Asymptotics

open scoped Classical

open scoped ContDiff

open Topology

open scoped Convolution ContDiff Pointwise

open scoped ComplexConjugate

noncomputable def bvExp (x : ℝ) : ℂ := Complex.exp (Complex.I*(2*Real.pi*x:ℝ))

@[simp] theorem norm_bvExp (x : ℝ) : ‖bvExp x‖=1 := by simp [bvExp,Complex.norm_exp]

theorem bvExp_add (x y : ℝ) : bvExp (x+y)=bvExp x*bvExp y := by
  unfold bvExp
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring

@[simp] theorem bvExp_int (m : ℤ) : bvExp m=1 := by
  unfold bvExp
  have he : Complex.I * ((2*Real.pi*(m:ℝ):ℝ):ℂ)=(m:ℂ)*(2*Real.pi*Complex.I) := by
    push_cast
    ring
  rw [he,Complex.exp_int_mul,Complex.exp_two_pi_mul_I,one_zpow]

noncomputable def bvCentered (x : ℝ) : ℝ := x-(⌊x+1/2⌋:ℤ)

theorem rat_abs_lower (r : ℚ) (hr : r≠0) : 1/(r.den:ℝ)≤|(r:ℝ)| := by
  have hn : r.num≠0 := fun h => hr (Rat.zero_of_num_zero h)
  have ha : (1:ℝ)≤|(r.num:ℝ)| := by
    exact_mod_cast Int.one_le_abs hn
  rw [Rat.cast_def,abs_div,abs_of_pos (by exact_mod_cast r.den_pos : (0:ℝ)<r.den)]
  exact div_le_div_of_nonneg_right ha (Nat.cast_nonneg _)

theorem rational_frequency_separation {r t : ℚ} {Q : ℕ}
    (hr : 0≤r ∧ r<1) (ht : 0≤t ∧ t<1) (hrt : r≠t)
    (hrQ : r.den≤Q) (htQ : t.den≤Q) (m : ℤ) :
    1/((Q^2:ℕ):ℝ)≤|(r:ℝ)-(t:ℝ)-m| := by
  have hu0 : r-t-(m:ℚ)≠0 := by
    intro he
    have hm0 : m=0 := by
      have hlo : (-1:ℚ)<(m:ℚ) := by linarith [hr.1,ht.2]
      have hup : (m:ℚ)<1 := by linarith [ht.1,hr.2]
      have h1 : (-1:ℤ) < m := by exact_mod_cast hlo
      have h2 : m<1 := by exact_mod_cast hup
      omega
    simp only [hm0,Int.cast_zero,sub_zero,sub_eq_zero] at he
    exact hrt he
  have hd : (r-t-(m:ℚ)).den≤Q^2 := by
    rw [Rat.sub_intCast_den]
    calc
      _ ≤ r.den*t.den := Nat.le_of_dvd (Nat.mul_pos r.den_pos t.den_pos) (Rat.sub_den_dvd _ _)
      _ ≤ Q*Q := Nat.mul_le_mul hrQ htQ
      _ = _ := by ring
  have hl := rat_abs_lower (r-t-(m:ℚ)) hu0
  push_cast at hl
  exact (one_div_le_one_div_of_le
    (by exact_mod_cast (r-t-(m:ℚ)).den_pos : (0:ℝ)<(r-t-(m:ℚ)).den)
    (by exact_mod_cast hd)).trans hl

end LargePrimeGaps

end OAI

namespace OAI

namespace LargePrimeGaps

open Filter

open Set Filter MeasureTheory

open scoped Topology ContDiff

open Asymptotics

open Asymptotics

open Asymptotics

open scoped Classical

open scoped ContDiff

open Topology

open scoped Convolution ContDiff Pointwise

open scoped ComplexConjugate

open Filter Topology

def SiegelWalfisz : Prop :=
  ∀ A B : ℝ, 0 < A → 0 < B → ∃ M : ℝ, 0 < M ∧ ∃ x₀ : ℝ, 1 < x₀ ∧
    ∀ x : ℝ, x₀ ≤ x → ∀ d : ℕ, 0 < d → (d:ℝ) ≤ (Real.log x)^B →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ‖primeCharacterError x χ‖ ≤ M*x*(Real.log x)^(-A)

theorem zz0f (a : ℝ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ x : ℝ in atTop, (Real.log x)^a ≤ x^s := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop a hs).bound (by norm_num : (0:ℝ)<1),
    eventually_ge_atTop (1:ℝ)] with x h hx
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx) _),
    abs_of_nonneg (Real.rpow_nonneg (by linarith : 0≤x) _),one_mul] using h

end LargePrimeGaps

end OAI

namespace OAI

namespace LargePrimeGaps

open Filter

open Set Filter MeasureTheory

open scoped Topology ContDiff

open Asymptotics

open Asymptotics

open Asymptotics

open scoped Classical

open scoped ContDiff

open Topology

open scoped Convolution ContDiff Pointwise

open scoped ComplexConjugate

open Filter Topology

open Complex Filter Topology

noncomputable def poleRemovedL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ → ℂ :=
  if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ q else χ.LFunction

noncomputable def primeLogDerivativeRegular {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  -deriv (poleRemovedL χ) s / poleRemovedL χ s

theorem zz0o {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) : Differentiable ℂ (poleRemovedL χ) := by
  unfold poleRemovedL
  split_ifs with hχ
  · exact DirichletCharacter.differentiable_LFunctionTrivChar₁ q
  · exact DirichletCharacter.differentiable_LFunction hχ

theorem zz1n {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 ≤ s.re) :
    poleRemovedL χ s ≠ 0 := by
  unfold poleRemovedL
  split_ifs with hχ
  · rcases eq_or_ne s 1 with rfl | hs1
    · exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q
    · rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1]
      refine mul_ne_zero (sub_ne_zero.mpr hs1) ?_
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re 1 (.inr hs1) hs
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs

theorem zz1q {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : poleRemovedL χ s ≠ 0) :
    AnalyticAt ℂ (primeLogDerivativeRegular χ) s := by
  have h := (zz0o χ).analyticAt s
  exact h.deriv.neg.div h hs

theorem primeLogDerivativeRegular_eq {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    primeLogDerivativeRegular χ s =
      LSeries (fun n : ℕ => χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) s -
        (if χ = 1 then 1 / (s - 1) else 0) := by
  have hs1 : s ≠ 1 := by intro h; simp [h] at hs
  have hL := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
  change LSeries (fun n : ℕ => χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) s =
    -deriv (LSeries (fun n : ℕ => χ (n : ZMod q))) s /
      LSeries (fun n : ℕ => χ (n : ZMod q)) s at hL
  rw [hL, ← DirichletCharacter.LFunction_eq_LSeries χ hs,
    ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs]
  by_cases hχ : χ = 1
  · subst χ
    have hn := DirichletCharacter.LFunction_ne_zero_of_one_le_re
      (1 : DirichletCharacter ℂ q) (.inr hs1) hs.le
    simp only [primeLogDerivativeRegular, poleRemovedL, ↓reduceIte]
    rw [DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one q hs1,
      DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1]
    change -((s-1)*deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q)) s +
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) s) /
      ((s-1)*DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) s) = _
    field_simp
    ring
  · simp [primeLogDerivativeRegular, poleRemovedL, hχ]

end LargePrimeGaps

end OAI

namespace OAI

namespace LargePrimeGaps

open Filter

open Set Filter MeasureTheory

open scoped Topology ContDiff

open Asymptotics

open Asymptotics

open Asymptotics

open scoped Classical

open scoped ContDiff

open Topology

open scoped Convolution ContDiff Pointwise

open scoped ComplexConjugate

open Filter Topology

open Complex Filter Topology

open Complex Filter Topology Set MeasureTheory Asymptotics

noncomputable def discrepancyTail (A : ℝ → ℂ) (u : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Ioi u, A t * (t:ℂ)^(-(s+1))

lemma zz0p {A : ℝ → ℂ} {u D : ℝ} (hu : 0 < u) (hD : 0 ≤ D)
    (hA : Measurable A) (hbound : ∀ t, u < t → ‖A t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t => A t * (t:ℂ)^(-(s+1))) (Ioi u) := by
  have hp : (-(s+1)).re < -1 := by simp only [neg_re,add_re,one_re]; linarith
  have hi := (integrableOn_Ioi_norm_cpow_of_lt hp hu).const_mul D
  have hm := (integrableOn_Ioi_cpow_of_lt hp hu).aestronglyMeasurable
  refine hi.mono (hA.aestronglyMeasurable.restrict.mul hm) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hD (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg _)

lemma discrepancyTail_norm_le {A : ℝ → ℂ} {u D : ℝ} (hu : 0 < u) (_hD : 0 ≤ D)
    (_hA : Measurable A) (hbound : ∀ t, u < t → ‖A t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    ‖discrepancyTail A u s‖ ≤ D * u^(-s.re)/s.re := by
  have hi := (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re-1 < -1) hu).const_mul D
  calc
    _ ≤ ∫ t in Ioi u, D*t^(-s.re-1) := by
      apply norm_integral_le_of_norm_le hi
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (hu.trans ht)]
      simp only [neg_re,add_re,one_re,neg_add_rev]
      have he : -1 + -s.re = -s.re-1 := by ring
      rw [he]
      exact mul_le_mul_of_nonneg_right (hbound t ht) (Real.rpow_nonneg (hu.trans ht).le _)
    _ = _ := by
      rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith : -s.re-1 < -1) hu]
      ring_nf

lemma discrepancyTail_eq_mellin {A : ℝ → ℂ} {u : ℝ} (hu : 0 ≤ u) (s : ℂ) :
    discrepancyTail A u s = mellin ((Ioi u).indicator A) (-s) := by
  rw [mellin]
  simp_rw [←Set.indicator_smul]
  rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
  have he : Ioi u ∩ Ioi 0 = Ioi u := Set.inter_eq_left.mpr (fun t ht => hu.trans_lt ht)
  rw [he]
  unfold discrepancyTail
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 2
  ring

lemma discrepancyTail_differentiableAt {A : ℝ → ℂ} {u D : ℝ} (hu : 0 < u) (hD : 0 ≤ D)
    (hA : Measurable A) (hbound : ∀ t, u < t → ‖A t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (discrepancyTail A u) s := by
  let B := (Ioi u).indicator A
  have hm : Measurable B := hA.indicator measurableSet_Ioi
  have hb : ∀ t, ‖B t‖ ≤ D := by
    intro t
    by_cases ht : u < t
    · simpa [B,ht] using hbound t ht
    · simpa [B,ht] using hD
  have hloc : LocallyIntegrableOn B (Ioi 0) :=
    ((locallyIntegrable_const D).mono hm.aestronglyMeasurable
      (.of_forall (fun t => (hb t).trans (le_abs_self D)))).locallyIntegrableOn _
  have htop : B =O[atTop] (fun t : ℝ => t^(-(0:ℝ))) := by
    refine isBigO_iff.mpr ⟨D,Eventually.of_forall ?_⟩
    intro t
    simpa using hb t
  have hbot : B =O[𝓝[>] 0] (fun t : ℝ => t^(-(-s.re-1))) := by
    refine isBigO_iff.mpr ⟨0,?_⟩
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hu)] with t ht
    simp [B,not_lt.mpr ht.le]
  have hd := mellin_differentiableAt_of_isBigO_rpow hloc htop
    (by simpa using hs : (-s).re < 0) hbot (by simp : -s.re-1 < (-s).re)
  have he : discrepancyTail A u = fun z => mellin B (-z) := funext (discrepancyTail_eq_mellin hu.le)
  rw [he]
  exact hd.comp s differentiableAt_id.neg

open Finset

lemma periodic_sum_norm_le {f : ℕ → ℂ} {q : ℕ} (hq : 0 < q)
    (hp : ∀ n, f (q+n) = f n) (hz : ∑ n ∈ range q, f n = 0)
    (hb : ∀ n, ‖f n‖ ≤ 1) (N : ℕ) : ‖∑ n ∈ range N, f n‖ ≤ q := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hN : N < q
    · calc
        _ ≤ ∑ n ∈ range N, ‖f n‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ range N, (1:ℝ) := sum_le_sum (fun n _ => hb n)
        _ = N := by simp
        _ ≤ q := by exact_mod_cast hN.le
    · have he : q+(N-q) = N := Nat.add_sub_of_le (not_lt.mp hN)
      rw [←he, sum_range_add, hz, zero_add]
      simp_rw [hp]
      exact ih _ (Nat.sub_lt (lt_of_lt_of_le hq (not_lt.mp hN)) hq)

lemma char_sum_range_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) : ∑ n ∈ range q, χ (n : ZMod q) = 0 := by
  rw [←Fin.sum_univ_eq_sum_range]
  have he := (ZMod.finEquiv q).toEquiv.sum_comp χ
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q =>
    have hz := he.trans (MulChar.sum_eq_zero_of_ne_one hχ)
    change (∑ i : Fin (q+1), χ i) = 0 at hz
    calc
      _ = ∑ i : Fin (q+1), χ (i : Fin (q+1)) := by
        apply Finset.sum_congr rfl
        intro i hi
        congr 1
        exact Fin.cast_val_eq_self i
      _ = 0 := hz

lemma char_sum_Icc_norm_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (N : ℕ) : ‖∑ n ∈ Icc 1 N, χ (n : ZMod q)‖ ≤ q+1 := by
  have hr := periodic_sum_norm_le (NeZero.pos q)
    (f := fun n => χ (n : ZMod q)) (by intro n; simp)
    (char_sum_range_zero hχ) (fun n => χ.norm_le_one _) (N+1)
  have he : ∑ n ∈ range (N+1), χ (n : ZMod q) =
      χ (0 : ZMod q) + ∑ n ∈ Icc 1 N, χ (n : ZMod q) := by
    rw [Nat.range_succ_eq_Icc_zero, ←Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le N)]
    simp
  rw [he] at hr
  calc
    _ = ‖(χ (0 : ZMod q) + ∑ n ∈ Icc 1 N, χ (n : ZMod q)) - χ 0‖ := by congr 1; ring
    _ ≤ ‖χ (0 : ZMod q) + ∑ n ∈ Icc 1 N, χ (n : ZMod q)‖ + ‖χ 0‖ := norm_sub_le _ _
    _ ≤ q+1 := add_le_add hr (χ.norm_le_one _)

noncomputable def seriesDiscrepancy (f : ℕ → ℂ) (c : ℂ) (t : ℝ) : ℂ :=
  (∑ n ∈ Icc 1 ⌊t⌋₊, f n) - c*t

lemma zz04 (f : ℕ → ℂ) (c : ℂ) :
    Measurable (seriesDiscrepancy f c) := by
  exact ((measurable_of_countable (fun N : ℕ => ∑ n ∈ Icc 1 N, f n)).comp
    Nat.measurable_floor).sub (measurable_const.mul Complex.continuous_ofReal.measurable)

noncomputable def regularSeries (f : ℕ → ℂ) (c : ℂ) (s : ℂ) : ℂ :=
  c+s*discrepancyTail (seriesDiscrepancy f c) 1 s

lemma zz0h {f : ℕ → ℂ} {c : ℂ} {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ t, 1 < t → ‖seriesDiscrepancy f c t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (regularSeries f c) s := by
  exact (differentiableAt_const c).add (differentiableAt_id.mul
    (discrepancyTail_differentiableAt zero_lt_one hD (zz04 f c) hb hs))

lemma zz0l {f : ℕ → ℂ} {c : ℂ} {D : ℝ}
    (hf : ∀ n, ‖f n‖ ≤ 1) (hD : 0 ≤ D)
    (hb : ∀ t, 1 < t → ‖seriesDiscrepancy f c t‖ ≤ D) {s : ℂ} (hs : 1 < s.re) :
    regularSeries f c s = LSeries f s - c/(s-1) := by
  have hO : (fun n => ∑ k ∈ Icc 1 n, ‖f k‖) =O[atTop] (fun n => (n:ℝ)^(1:ℝ)) := by
    refine isBigO_iff.mpr ⟨1, .of_forall (fun n => ?_)⟩
    simp only [Real.rpow_one, one_mul, Real.norm_eq_abs]
    rw [abs_of_nonneg (sum_nonneg (fun _ _ => norm_nonneg _))]
    calc
      _ ≤ ∑ _k ∈ Icc 1 n, (1:ℝ) := sum_le_sum (fun n _ => hf n)
      _ ≤ |(n:ℝ)| := by simp
  rw [LSeries_eq_mul_integral' f zero_le_one hs hO]
  have hiA := zz0p zero_lt_one hD (zz04 f c) hb
    (zero_lt_one.trans hs)
  have hi := integrableOn_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs : (-s).re < -1) zero_lt_one
  have he (t : ℝ) (ht : 1 < t) :
      (∑ k ∈ Icc 1 ⌊t⌋₊, f k) * (t:ℂ)^(-(s+1)) =
      seriesDiscrepancy f c t * (t:ℂ)^(-(s+1)) + c*(t:ℂ)^(-s) := by
    have ht0 : (t:ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans ht).ne'
    have ht1 : (t:ℂ)*(t:ℂ)^(-(s+1)) = (t:ℂ)^(-s) := by
      nth_rw 1 [←Complex.cpow_one (t:ℂ)]
      rw [←Complex.cpow_add _ _ ht0]
      congr 1
      ring
    dsimp [seriesDiscrepancy]
    rw [sub_mul, mul_assoc c, ht1]
    ring
  have hs0 : s-1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hv : ∫ t in Ioi (1:ℝ), (t:ℂ)^(-s) = 1/(s-1) := by
    rw [integral_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs : (-s).re < -1) zero_lt_one]
    simp only [ofReal_one, one_cpow]
    have he : -s+1 = -(s-1) := by ring
    rw [he, neg_div_neg_eq]
  rw [setIntegral_congr_fun measurableSet_Ioi he,
    integral_add hiA (hi.const_mul c), integral_const_mul, hv]
  dsimp [regularSeries,discrepancyTail]
  field_simp [hs0]
  ring

lemma sum_Icc_zero_eq {f : ℕ → ℂ} (hf : f 0 = 0) (N : ℕ) :
    ∑ k ∈ Icc 0 N, f k = ∑ k ∈ Icc 1 N, f k := by
  rw [←Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le N)]
  simp [hf]

lemma weighted_sum_abel {f : ℕ → ℂ} (hf : f 0 = 0) {N : ℕ} (hN : 1 ≤ N)
    {s : ℂ} (hs : 0 < s.re) :
    ∑ n ∈ Icc 1 N, f n * (n:ℂ)^(-s) =
      (∑ n ∈ Icc 1 N, f n)*(N:ℂ)^(-s) +
        s*∫ t in (1:ℝ)..N, (∑ n ∈ Icc 1 ⌊t⌋₊, f n)*(t:ℂ)^(-(s+1)) := by
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos hs
  have hd (t:ℝ) (ht : t ∈ Set.Icc 1 (N:ℝ)) :
      HasDerivAt (fun t : ℝ => (t:ℂ)^(-s)) ((-s)*(t:ℂ)^(-(s+1))) t := by
    rw [show -(s+1) = -s-1 by ring]
    exact hasDerivAt_ofReal_cpow_const ((zero_lt_one.trans_le ht.1).ne') (neg_ne_zero.mpr hs0)
  have hcont : ContinuousOn (fun t : ℝ => (-s)*(t:ℂ)^(-(s+1))) (Set.Icc 1 (N:ℝ)) := by
    intro t ht
    exact (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const _ _
      (.inr (zero_lt_one.trans_le ht.1).ne'))).continuousWithinAt
  have hi : IntegrableOn (deriv (fun t:ℝ => (t:ℂ)^(-s))) (Set.Icc 1 (N:ℝ)) :=
    hcont.integrableOn_Icc.congr_fun (fun t ht => (hd t ht).deriv.symm) measurableSet_Icc
  have ha := sum_mul_eq_sub_sub_integral_mul' f hN (fun t ht => (hd t (by simpa using ht)).differentiableAt) (by simpa using hi)
  have he : (insert 1 (Finset.Ioc 1 N) : Finset ℕ) = Finset.Icc 1 N := by
    ext k
    simp only [Finset.mem_insert,Finset.mem_Ioc,Finset.mem_Icc]
    omega
  have hint : (∫ t in Set.Ioc (1:ℝ) (N:ℝ),
      deriv (fun t:ℝ => (t:ℂ)^(-s)) t * ∑ k ∈ Icc 0 ⌊t⌋₊, f k) =
      (-s)*∫ t in (1:ℝ)..N, (∑ k ∈ Icc 1 ⌊t⌋₊, f k)*(t:ℂ)^(-(s+1)) := by
    rw [intervalIntegral.integral_of_le hNR, ←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [(hd t ⟨ht.1.le,ht.2⟩).deriv,sum_Icc_zero_eq hf]
    ring
  simp only [Nat.cast_one, Complex.ofReal_natCast, Complex.ofReal_one] at ha
  rw [hint] at ha
  simp only [one_cpow,one_mul,sum_Icc_zero_eq hf,Finset.Icc_self,sum_singleton] at ha
  conv_lhs => rw [←he,sum_insert (by simp)]
  simp only [Nat.cast_one,one_cpow,mul_one]
  simp_rw [mul_comm (f _) ((_:ℂ)^(-s))]
  rw [ha]
  ring

lemma cpow_sub_eq_mul_intervalIntegral {N : ℝ} (hN : 1 ≤ N) (s : ℂ) :
    (N:ℂ)^(1-s)-1 = (1-s)*∫ t in (1:ℝ)..N, (t:ℂ)^(-s) := by
  by_cases hs : s = 1
  · subst s
    simp
  · have hn : (0:ℝ) ∉ Set.uIcc 1 N := by rw [Set.uIcc_of_le hN]; simp
    rw [integral_cpow (.inr ⟨by simpa using hs,hn⟩)]
    simp only [Complex.ofReal_one,one_cpow]
    have he : -s+1 = 1-s := by ring
    rw [he]
    field_simp

lemma regularSeries_cutoff {f : ℕ → ℂ} {c : ℂ} {D : ℝ} (hf : f 0 = 0)
    (hD : 0 ≤ D) (hb : ∀ t, 1 < t → ‖seriesDiscrepancy f c t‖ ≤ D)
    {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    regularSeries f c s = (∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)) -
      seriesDiscrepancy f c N * (N:ℂ)^(-s) +
      s*discrepancyTail (seriesDiscrepancy f c) N s -
      c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s) := by
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (N:ℂ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN).ne'
  have hi := zz0p zero_lt_one hD (zz04 f c) hb hs
  have htail := intervalIntegral.integral_Ioi_sub_Ioi hi hNR
  have hp : ∀ t ∈ Set.Icc (1:ℝ) (N:ℝ),
      (t:ℂ)*(t:ℂ)^(-(s+1)) = (t:ℂ)^(-s) := by
    intro t ht
    have ht0 : (t:ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le ht.1).ne'
    nth_rw 1 [←Complex.cpow_one (t:ℂ)]
    rw [←Complex.cpow_add _ _ ht0]
    congr 1
    ring
  have hip : IntervalIntegrable (fun t:ℝ => (t:ℂ)^(-s)) volume 1 N :=
    intervalIntegral.intervalIntegrable_cpow (.inr (by rw [Set.uIcc_of_le hNR]; simp))
  have hiA : IntervalIntegrable (fun t:ℝ => seriesDiscrepancy f c t*(t:ℂ)^(-(s+1))) volume 1 N :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hNR).mpr (hi.mono_set Set.Ioc_subset_Ioi_self)
  have hint : (∫ t in (1:ℝ)..N, (∑ n ∈ Icc 1 ⌊t⌋₊, f n)*(t:ℂ)^(-(s+1))) =
      (∫ t in (1:ℝ)..N, seriesDiscrepancy f c t*(t:ℂ)^(-(s+1))) +
        c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s) := by
    rw [←intervalIntegral.integral_const_mul, ←intervalIntegral.integral_add hiA (hip.const_mul c)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hNR] at ht
    dsimp [seriesDiscrepancy]
    rw [sub_mul,mul_assoc c,hp t ht]
    ring
  have hab := weighted_sum_abel hf hN hs
  rw [hint, ←htail] at hab
  have hpow : (N:ℂ)*(N:ℂ)^(-s) = (N:ℂ)^(1-s) := by
    nth_rw 1 [←Complex.cpow_one (N:ℂ)]
    rw [←Complex.cpow_add _ _ hn0]
    congr 1
  have hc := cpow_sub_eq_mul_intervalIntegral hNR s
  simp only [Complex.ofReal_natCast] at hc
  dsimp [regularSeries,discrepancyTail]
  rw [hab]
  simp only [seriesDiscrepancy,Nat.floor_natCast,Complex.ofReal_natCast]
  rw [sub_mul,mul_assoc c,hpow,sub_eq_iff_eq_add.mp hc]
  ring

lemma sum_cpow_norm_le {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) {ε : ℝ} (hε : 0 < ε)
    {s : ℂ} (hs : 1-ε ≤ s.re) {N : ℕ} (_hN : 1 ≤ N) :
    ‖∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)‖ ≤
      (∑' n : ℕ, (n:ℝ)^(-1-ε)) * (N:ℝ)^(2*ε) := by
  have hsumm : Summable (fun n : ℕ => (n:ℝ)^(-1-ε)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  calc
    _ ≤ ∑ n ∈ Icc 1 N, ‖f n*(n:ℂ)^(-s)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Icc 1 N, (n:ℝ)^(-1-ε)*(N:ℝ)^(2*ε) := by
      apply sum_le_sum
      intro n hn
      have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
      have hnN : (n:ℝ) ≤ N := by exact_mod_cast (mem_Icc.mp hn).2
      have hn0 := zero_lt_one.trans_le hn1
      rw [norm_mul]
      have hn0C : (n:ℂ) = ((n:ℝ):ℂ) := by simp
      rw [hn0C,Complex.norm_cpow_eq_rpow_re_of_pos hn0,Complex.neg_re]
      calc
        _ ≤ (n:ℝ)^(-s.re) := by
          simpa using mul_le_mul_of_nonneg_right (hf n) (Real.rpow_nonneg hn0.le (-s.re))
        _ ≤ (n:ℝ)^(-1+ε) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
        _ = (n:ℝ)^(-1-ε)*(n:ℝ)^(2*ε) := by rw [←Real.rpow_add hn0]; congr 1; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn0.le hnN (by positivity))
          (Real.rpow_nonneg hn0.le _)
    _ = (∑ n ∈ Icc 1 N, (n:ℝ)^(-1-ε))*(N:ℝ)^(2*ε) := by rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hsumm.sum_le_tsum _ (fun n _ => Real.rpow_nonneg n.cast_nonneg _))
      (Real.rpow_nonneg N.cast_nonneg _)

lemma norm_intervalIntegral_cpow_le {ε N : ℝ} (hε : 0 < ε) (hN : 1 ≤ N)
    {s : ℂ} (hs : 1-ε ≤ s.re) :
    ‖∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ ≤ N^ε/ε := by
  have hn : (0:ℝ) ∉ Set.uIcc 1 N := by rw [Set.uIcc_of_le hN]; simp
  calc
    _ ≤ ∫ t in (1:ℝ)..N, t^(-1+ε) := by
      apply intervalIntegral.norm_integral_le_of_norm_le hN
        (.of_forall (fun t ht => ?_)) (intervalIntegral.intervalIntegrable_rpow (.inr hn))
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht.1),Complex.neg_re]
      exact Real.rpow_le_rpow_of_exponent_le ht.1.le (by linarith)
    _ = (N^ε-1)/ε := by
      rw [integral_rpow (.inl (by linarith : -1 < -1+ε))]
      have he : -1+ε+1 = ε := by ring
      simp [he]
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hε.le

lemma regularSeries_norm_cutoff {f : ℕ → ℂ} {c : ℂ} {D ε : ℝ}
    (hf0 : f 0 = 0) (hf : ∀ n, ‖f n‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hD : 0 ≤ D)
    (hb : ∀ t, 1 ≤ t → ‖seriesDiscrepancy f c t‖ ≤ D)
    (hε : 0 < ε) (hε1 : ε ≤ 1/2) {N : ℕ} (hN : 1 ≤ N) {s : ℂ}
    (hs : 1-ε ≤ s.re) (hNs : D*(1+‖s‖) ≤ N) :
    ‖regularSeries f c s‖ ≤ ((∑' n : ℕ, (n:ℝ)^(-1-ε))+2+1/ε)*(N:ℝ)^(2*ε) := by
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hNP := zero_lt_one.trans_le hNR
  have hs0 : 0 < s.re := by linarith
  have hhalf : 1/2 ≤ s.re := by linarith
  have htail := discrepancyTail_norm_le hNP hD (zz04 f c)
    (fun t ht => hb t (hNR.trans ht.le)) hs0
  have hboundary : ‖seriesDiscrepancy f c N * (N:ℂ)^(-s)‖ ≤ D*(N:ℝ)^(-s.re) := by
    rw [norm_mul, ←Complex.ofReal_natCast N, Complex.norm_cpow_eq_rpow_re_of_pos hNP,Complex.neg_re]
    exact mul_le_mul_of_nonneg_right (hb _ hNR) (Real.rpow_nonneg hNP.le _)
  have hsmall : ‖seriesDiscrepancy f c N * (N:ℂ)^(-s)‖ +
      ‖s*discrepancyTail (seriesDiscrepancy f c) N s‖ ≤ 2*(N:ℝ)^ε := by
    have ht : D*(N:ℝ)^(-s.re)/s.re ≤ 2*D*(N:ℝ)^(-s.re) := by
      apply (div_le_iff₀ hs0).mpr
      have hn := Real.rpow_nonneg hNP.le (-s.re)
      nlinarith [mul_nonneg hD hn,mul_nonneg (mul_nonneg hD hn) (sub_nonneg.mpr hhalf)]
    have he : (N:ℝ)*(N:ℝ)^(-s.re) ≤ (N:ℝ)^ε := by
      nth_rw 1 [←Real.rpow_one (N:ℝ)]
      rw [←Real.rpow_add hNP]
      apply Real.rpow_le_rpow_of_exponent_le hNR
      linarith
    calc
      _ ≤ D*(N:ℝ)^(-s.re) + ‖s‖*(2*D*(N:ℝ)^(-s.re)) := by
        nth_rw 2 [norm_mul]
        exact add_le_add hboundary (mul_le_mul_of_nonneg_left (htail.trans ht) (norm_nonneg s))
      _ ≤ 2*(N:ℝ)*(N:ℝ)^(-s.re) := by
        have hcoeff : D+2*‖s‖*D ≤ 2*(N:ℝ) := by nlinarith
        nlinarith [mul_nonneg (sub_nonneg.mpr hcoeff) (Real.rpow_nonneg hNP.le (-s.re))]
      _ ≤ _ := by nlinarith [he]
  have hi : ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ ≤ (N:ℝ)^ε/ε := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans (by
      simpa using norm_intervalIntegral_cpow_le hε hNR hs)
  have hp : (N:ℝ)^ε ≤ (N:ℝ)^(2*ε) := Real.rpow_le_rpow_of_exponent_le hNR (by linarith)
  rw [regularSeries_cutoff hf0 hD (fun t ht => hb t ht.le) hN hs0]
  calc
    _ ≤ ‖∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)‖ +
        (‖seriesDiscrepancy f c N * (N:ℂ)^(-s)‖ +
        ‖s*discrepancyTail (seriesDiscrepancy f c) N s‖) +
        ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ := by
      calc
        _ ≤ ‖(∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)) - seriesDiscrepancy f c N * (N:ℂ)^(-s) +
             s*discrepancyTail (seriesDiscrepancy f c) N s‖ +
             ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ := norm_sub_le _ _
        _ ≤ (‖(∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)) - seriesDiscrepancy f c N * (N:ℂ)^(-s)‖ +
             ‖s*discrepancyTail (seriesDiscrepancy f c) N s‖) +
             ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ := add_le_add (norm_add_le _ _) le_rfl
        _ ≤ _ := by
          have htri := norm_sub_le (∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)) (seriesDiscrepancy f c N * (N:ℂ)^(-s))
          linarith
    _ ≤ ((∑' n : ℕ, (n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
      2*(N:ℝ)^ε+(N:ℝ)^ε/ε := add_le_add (add_le_add (sum_cpow_norm_le hf hε hs hN) hsmall) hi
    _ ≤ ((∑' n : ℕ, (n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
      2*(N:ℝ)^(2*ε)+(N:ℝ)^(2*ε)/ε := by
        linarith [div_le_div_of_nonneg_right hp hε.le]
    _ = _ := by ring

lemma zz0b {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : ℕ → ℂ) (c : ℂ) (D : ℝ),
      f 0 = 0 → (∀ n, ‖f n‖ ≤ 1) → ‖c‖ ≤ 1 → 0 ≤ D →
      (∀ t, 1 ≤ t → ‖seriesDiscrepancy f c t‖ ≤ D) →
      ∀ s : ℂ, 1-ε ≤ s.re →
      ‖regularSeries f c s‖ ≤ K*((D+1)*(‖s‖+2))^(2*ε) := by
  let K₀ := (∑' n : ℕ, (n:ℝ)^(-1-ε))+2+1/ε
  have hK₀ : 0 < K₀ := by
    have ht : 0 ≤ ∑' n : ℕ, (n:ℝ)^(-1-ε) := tsum_nonneg (fun n => Real.rpow_nonneg n.cast_nonneg _)
    dsimp [K₀]
    positivity
  refine ⟨K₀*2^(2*ε), by positivity, ?_⟩
  intro f c D hf0 hf hc hD hb s hs
  let B := (D+1)*(‖s‖+2)
  have hB : 1 ≤ B := by dsimp [B]; nlinarith [norm_nonneg s]
  let N := ⌈B⌉₊
  have hBN : B ≤ (N:ℝ) := Nat.le_ceil B
  have hN : 1 ≤ N := by exact_mod_cast (hB.trans hBN)
  have hN2 : (N:ℝ) ≤ 2*B := by
    have := Nat.ceil_lt_add_one (zero_lt_one.trans_le hB).le
    change (N:ℝ) < B+1 at this
    linarith
  have hcut := regularSeries_norm_cutoff hf0 hf hc hD hb hε hε1 hN hs
    (show D*(1+‖s‖) ≤ (N:ℝ) from (by dsimp [B] at hBN; nlinarith [norm_nonneg s]))
  calc
    _ ≤ K₀*(N:ℝ)^(2*ε) := hcut
    _ ≤ K₀*(2*B)^(2*ε) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow N.cast_nonneg hN2 (by positivity)) hK₀.le
    _ = _ := by rw [Real.mul_rpow (by norm_num) (by linarith : 0 ≤ B)]; ring

def positiveCoefficients (f : ℕ → ℂ) (n : ℕ) : ℂ := if n = 0 then 0 else f n

lemma zz0c (f : ℕ → ℂ) : positiveCoefficients f 0 = 0 := by simp [positiveCoefficients]

lemma zz00 {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (n : ℕ) :
    ‖positiveCoefficients f n‖ ≤ 1 := by
  by_cases hn : n=0 <;> simp [positiveCoefficients,hn,hf]

lemma zz0w (f : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, positiveCoefficients f n = ∑ n ∈ Icc 1 N, f n := by
  apply sum_congr rfl
  intro n hn
  simp [positiveCoefficients,show n ≠ 0 from Nat.ne_of_gt (mem_Icc.mp hn).1]

lemma zz0m (f : ℕ → ℂ) (s : ℂ) :
    LSeries (positiveCoefficients f) s = LSeries f s := by
  apply LSeries_congr
  intro n hn
  simp [positiveCoefficients,hn]

lemma zz05 {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (t : ℝ) :
    ‖seriesDiscrepancy (positiveCoefficients (fun n => χ (n : ZMod q))) 0 t‖ ≤ q+1 := by
  simpa [seriesDiscrepancy,zz0w] using char_sum_Icc_norm_le hχ ⌊t⌋₊

lemma zz0a {t : ℝ} (ht : 1 ≤ t) :
    ‖seriesDiscrepancy (positiveCoefficients (fun _ => 1)) 1 t‖ ≤ 1 := by
  simp only [seriesDiscrepancy,zz0w,Finset.sum_const,nsmul_eq_mul,
    mul_one,Nat.card_Icc,Nat.add_sub_cancel,one_mul]
  rw [←Complex.ofReal_natCast,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have ht0 := (show (0:ℝ) ≤ t by linarith)
  rw [abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le ht0))]
  have := Nat.lt_floor_add_one t
  linarith

lemma zz09 {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    regularSeries (positiveCoefficients (fun n => χ (n : ZMod q))) 0 s = χ.LFunction s := by
  let f := positiveCoefficients (fun n => χ (n : ZMod q))
  have hfrac : AnalyticOnNhd ℂ (regularSeries f 0) {s : ℂ | 0 < s.re} := by
    apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
    intro s hs
    exact (zz0h (by positivity : (0:ℝ) ≤ q+1)
      (fun t _ => zz05 hχ t) hs).differentiableWithinAt
  have hL : AnalyticOnNhd ℂ χ.LFunction {s : ℂ | 0 < s.re} :=
    fun s _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt s
  have he : regularSeries f 0 =ᶠ[𝓝 (2:ℂ)] χ.LFunction := by
    filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually (lt_mem_nhds (by norm_num : (1:ℝ) < (2:ℂ).re))] with z hz
    rw [zz0l (zz00 (fun n => χ.norm_le_one _))
      (by positivity : (0:ℝ) ≤ q+1) (fun t _ => zz05 hχ t) hz]
    simp only [zero_div,sub_zero]
    rw [zz0m,DirichletCharacter.LFunction_eq_LSeries χ hz]
  exact hfrac.eqOn_of_preconnected_of_eventuallyEq hL (convex_halfSpace_re_gt 0).isPreconnected
    (show (2:ℂ) ∈ {s:ℂ | 0<s.re} by norm_num) he hs

lemma LFunction_norm_small_power {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ s : ℂ, 1-ε ≤ s.re →
      ‖χ.LFunction s‖ ≤ K*((q+2)*(‖s‖+2))^(2*ε) := by
  obtain ⟨K,hK,h⟩ := zz0b hε hε1
  refine ⟨K,hK,fun q _ χ hχ s hs => ?_⟩
  have he := h _ 0 (q+1) (zz0c _) (zz00 (fun n => χ.norm_le_one _))
    (by simp) (by positivity) (fun t _ => zz05 hχ t) s hs
  rw [zz09 hχ (by linarith)] at he
  convert he using 1
  congr 3
  ring

lemma zz0n {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : ℕ → ℂ) (c : ℂ) (D : ℝ),
      f 0 = 0 → (∀ n, ‖f n‖ ≤ 1) → ‖c‖ ≤ 1 → 0 ≤ D →
      (∀ t, 1 ≤ t → ‖seriesDiscrepancy f c t‖ ≤ D) →
      ∀ s : ℂ, 1-ε/2 ≤ s.re →
      ‖deriv (regularSeries f c) s‖ ≤ K*((D+1)*(‖s‖+2))^(2*ε) := by
  obtain ⟨K,hK,h⟩ := zz0b hε hε1
  refine ⟨K*2^(2*ε)/(ε/2),by positivity,?_⟩
  intro f c D hf0 hf hc hD hb s hs
  have hε2 : 0 < ε/2 := by positivity
  have hre (z:ℂ) (hz : dist z s ≤ ε/2) : 1-ε ≤ z.re := by
    have hd := Complex.re_le_norm (s-z)
    rw [Complex.sub_re,←dist_eq_norm,dist_comm] at hd
    linarith
  have hd : DiffContOnCl ℂ (regularSeries f c) (Metric.ball s (ε/2)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hε2.ne']
    intro z hz
    exact (zz0h hD (fun t ht => hb t ht.le) (by
      have := hre z (Metric.mem_closedBall.mp hz)
      linarith)).differentiableWithinAt
  have hbnd (z:ℂ) (hz : z ∈ Metric.sphere s (ε/2)) :
      ‖regularSeries f c z‖ ≤ K*2^(2*ε)*((D+1)*(‖s‖+2))^(2*ε) := by
    have hdist := Metric.mem_sphere.mp hz
    have hzR := hre z hdist.le
    have hnorm : ‖z‖+2 ≤ 2*(‖s‖+2) := by
      have : ‖z‖ ≤ dist z s + ‖s‖ := by simpa [dist_eq_norm] using norm_add_le (z-s) s
      rw [hdist] at this
      nlinarith [norm_nonneg s]
    calc
      _ ≤ K*((D+1)*(‖z‖+2))^(2*ε) := h f c D hf0 hf hc hD hb z hzR
      _ ≤ K*(2*((D+1)*(‖s‖+2)))^(2*ε) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)) hK.le
      _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity)]; ring
  have hder := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hε2 hd hbnd
  convert hder using 1
  ring

end LargePrimeGaps

end OAI

namespace OAI

namespace LargePrimeGaps

open Filter

open Set Filter MeasureTheory

open scoped Topology ContDiff

open Asymptotics

open Asymptotics

open Asymptotics

open scoped Classical

open scoped ContDiff

open Topology

open scoped Convolution ContDiff Pointwise

open scoped ComplexConjugate

open Filter Topology

open Complex Filter Topology

open Complex Filter Topology Set MeasureTheory Asymptotics

open Finset

open Complex Filter Topology Finset

lemma power_series_tail_bound {a : ℕ → ℝ} {M r z : ℝ} (_hM : 0 ≤ M)
    (hr : 0 < r) (hz : 0 ≤ z) (hzr : z < r)
    (hb : ∀ n, |a n| ≤ M/r^n) (N : ℕ) :
    |∑' n : ℕ, a (n+N)*z^(n+N)| ≤ M*(z/r)^N/(1-z/r) := by
  have hρ : 0 ≤ z/r := div_nonneg hz hr.le
  have hρ1 : z/r < 1 := (div_lt_one hr).mpr hzr
  have hg := (summable_geometric_of_lt_one hρ hρ1).mul_left (M*(z/r)^N)
  have hbound (n : ℕ) : ‖a (n+N)*z^(n+N)‖ ≤ (M*(z/r)^N)*(z/r)^n := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hz _)]
    calc
      _ ≤ (M/r^(n+N))*z^(n+N) := mul_le_mul_of_nonneg_right (hb _) (pow_nonneg hz _)
      _ = M*(z/r)^(n+N) := by rw [div_pow]; ring
      _ = _ := by rw [pow_add]; ring
  have hn := hg.of_nonneg_of_le (fun n => norm_nonneg _) hbound
  calc
    _ = ‖∑' n : ℕ, a (n+N)*z^(n+N)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' n : ℕ, ‖a (n+N)*z^(n+N)‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n : ℕ, (M*(z/r)^N)*(z/r)^n := hn.tsum_le_tsum hbound hg
    _ = _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one hρ hρ1]; rfl

lemma residue_lower_bound_of_taylor {a : ℕ → ℝ} {R M r z : ℝ} {N : ℕ}
    (hM : 0 ≤ M) (hr : 0 < r) (hz : 1 < z) (hzr : z < r)
    (hb : ∀ n, |a n| ≤ M/r^n) (ha0 : 1-R ≤ a 0)
    (ha : ∀ n, -R ≤ a n) (hN : 1 ≤ N)
    (hvalue : (∑' n : ℕ, a n*z^n) ≤ R/(z-1))
    (htail : M*(z/r)^N/(1-z/r) ≤ 1/2) :
    (z-1)/2 ≤ R*z^N := by
  have heach : ∀ n, (if n=0 then 1 else (0:ℝ)) - R*z^n ≤ a n*z^n := by
    intro n
    by_cases hn : n=0
    · simpa [hn] using ha0
    · simp only [hn,↓reduceIte,zero_sub]
      nlinarith [mul_le_mul_of_nonneg_right (ha n) (pow_nonneg (zero_lt_one.trans hz).le n)]
  have hsum := Finset.sum_le_sum (s := range N) (fun n _ => heach n)
  have hzero : (∑ n ∈ range N, if n=0 then 1 else (0:ℝ)) = 1 := by
    simp [show 0 < N by omega]
  rw [sum_sub_distrib,hzero,←mul_sum] at hsum
  have htail' := power_series_tail_bound hM hr (zero_lt_one.trans hz).le hzr hb N
  have ht : -(1/2:ℝ) ≤ ∑' n : ℕ, a (n+N)*z^(n+N) := by
    have := (abs_le.mp (htail'.trans htail)).1
    linarith
  have hs : Summable (fun n : ℕ => a n*z^n) := by
    have hρ : 0 ≤ z/r := by positivity
    have hρ1 : z/r < 1 := (div_lt_one hr).mpr hzr
    apply ((summable_geometric_of_lt_one hρ hρ1).mul_left M).of_norm_bounded
    intro n
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg (zero_lt_one.trans hz).le _)]
    calc
      _ ≤ (M/r^n)*z^n := mul_le_mul_of_nonneg_right (hb _) (pow_nonneg (zero_lt_one.trans hz).le _)
      _ = M*(z/r)^n := by rw [div_mul_eq_mul_div,div_pow]; ring
  have hdecomp := hs.sum_add_tsum_nat_add N
  have hm : 1/2 ≤ R/(z-1)+R*(∑ n ∈ range N, z^n) := by linarith
  have hgeom := geom_sum_mul z N
  have hv := (le_div_iff₀ (sub_pos.mpr hz)).mp
    (show (1/2:ℝ) ≤ (R+R*(∑ n ∈ range N, z^n)*(z-1))/(z-1) from by
      rw [add_div,mul_div_cancel_right₀ _ (sub_pos.mpr hz).ne']
      exact hm)
  have hid : R+R*(∑ n ∈ range N, z^n)*(z-1) = R*z^N := by
    rw [mul_assoc R, hgeom]
    ring
  rw [hid] at hv
  linarith

noncomputable def signedTaylorCoeff (H : ℂ → ℂ) (n : ℕ) : ℝ :=
  (((-1:ℂ)^n)*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2).re

lemma signedTaylorCoeff_hasSum {H : ℂ → ℂ} {r z : ℝ}
    (hf : DifferentiableOn ℂ H (Metric.ball 2 r)) (hz : |z| < r) :
    HasSum (fun n => signedTaylorCoeff H n*z^n) (H ((2-z:ℝ):ℂ)).re := by
  have hmem : ((2-z:ℝ):ℂ) ∈ Metric.ball (2:ℂ) r := by
    rw [Metric.mem_ball,dist_eq_norm]
    have he : ((2-z:ℝ):ℂ)-(2:ℂ) = -(z:ℂ) := by push_cast; ring
    simpa [he,Complex.norm_real,Real.norm_eq_abs] using hz
  have hs := (Complex.hasSum_taylorSeries_on_ball hf hmem).map Complex.reCLM Complex.continuous_re
  change HasSum (fun n => ((n.factorial:ℂ)⁻¹ *
    ((((2-z:ℝ):ℂ)-2)^n * iteratedDeriv n H 2)).re) (H ((2-z:ℝ):ℂ)).re at hs
  convert hs using 1
  funext n
  dsimp [signedTaylorCoeff]
  have he : ((2-z:ℝ):ℂ)-(2:ℂ) = -(z:ℂ) := by push_cast; ring
  rw [he, show (-(z:ℂ))^n = (-1:ℂ)^n * (z:ℂ)^n by rw [←mul_pow]; congr 1; ring]
  have hmul : (n.factorial:ℂ)⁻¹*((-1:ℂ)^n*(z:ℂ)^n*iteratedDeriv n H 2) =
      ((-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2)*(z:ℂ)^n := by ring
  rw [hmul]
  simp only [←Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero]

lemma signedTaylorCoeff_norm_bound {H : ℂ → ℂ} {r M : ℝ} (hr : 0 < r)
    (hf : DiffContOnCl ℂ H (Metric.ball 2 r))
    (hb : ∀ s ∈ Metric.sphere 2 r, ‖H s‖ ≤ M) (n : ℕ) :
    |signedTaylorCoeff H n| ≤ M/r^n := by
  have hder := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf hb
  have hfact : (n.factorial:ℝ) ≠ 0 := by positivity
  calc
    _ ≤ ‖(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2‖ := Complex.abs_re_le_norm _
    _ = (n.factorial:ℝ)⁻¹*‖iteratedDeriv n H 2‖ := by simp [norm_pow]
    _ ≤ (n.factorial:ℝ)⁻¹*((n.factorial:ℝ)*M/r^n) := by gcongr
    _ = _ := by field_simp

lemma signedTaylorCoeff_pole (R : ℝ) (n : ℕ) :
    signedTaylorCoeff (fun s : ℂ => (R:ℂ)/(s-1)) n = R := by
  unfold signedTaylorCoeff
  simp only [div_eq_mul_inv,iteratedDeriv_const_mul_field]
  have hi : iteratedDeriv n (fun s : ℂ => (s-1)⁻¹) 2 = (-1:ℂ)^n*n.factorial := by
    rw [iteratedDeriv_eq_iterate]
    simpa only [one_mul,one_pow, show (2:ℂ)-1=1 by norm_num, one_zpow,mul_one] using
      congrFun (iter_deriv_inv_linear_sub n (1:ℂ) 1) 2
  rw [hi]
  have hf : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hp : (-1:ℂ)^n*(-1:ℂ)^n = 1 := by rw [←mul_pow]; simp
  have he : (-1:ℂ)^n*(n.factorial:ℂ)⁻¹*((R:ℂ)*((-1:ℂ)^n*n.factorial)) = R := by
    calc
      _ = ((-1:ℂ)^n*(-1:ℂ)^n)*(R:ℂ)*((n.factorial:ℂ)⁻¹*n.factorial) := by ring
      _ = _ := by rw [hp,inv_mul_cancel₀ hf]; ring
  rw [he,Complex.ofReal_re]

lemma signedTaylorCoeff_sub {F G : ℂ → ℂ} (hF : AnalyticAt ℂ F 2)
    (hG : AnalyticAt ℂ G 2) (n : ℕ) :
    signedTaylorCoeff (fun s => F s-G s) n = signedTaylorCoeff F n-signedTaylorCoeff G n := by
  unfold signedTaylorCoeff
  have hd := iteratedDeriv_sub (n:=n) hF.contDiffAt hG.contDiffAt
  change iteratedDeriv n (fun s => F s-G s) 2 = _ at hd
  rw [hd,mul_sub,Complex.sub_re]

open scoped ComplexOrder in
lemma signedTaylorCoeff_LSeries_nonneg {a : ℕ → ℂ} (ha : ∀ n, 0 ≤ a n)
    (hc : LSeries.abscissaOfAbsConv a < (2:ℝ)) (n : ℕ) :
    0 ≤ signedTaylorCoeff (LSeries a) n := by
  have h := LSeries.iteratedDeriv_alternating ha hc n
  have hf : (0:ℝ) ≤ (n.factorial:ℝ)⁻¹ := by positivity
  have hr := (Complex.nonneg_iff.mp h).1
  unfold signedTaylorCoeff
  have he : (-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n (LSeries a) 2 =
      (n.factorial:ℂ)⁻¹*((-1:ℂ)^n*iteratedDeriv n (LSeries a) 2) := by ring
  rw [he]
  simpa using mul_nonneg hf hr

open scoped ComplexOrder in
lemma LSeries_two_re_ge_one {a : ℕ → ℂ} (ha : ∀ n, 0 ≤ a n)
    (ha1 : 1 ≤ a 1) (hc : LSeries.abscissaOfAbsConv a < (2:ℝ)) :
    1 ≤ (LSeries a 2).re := by
  have hs : LSeriesSummable a 2 := LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hc)
  have hl := hs.le_tsum 1 (fun n _ => LSeries.term_nonneg (ha n) 2)
  have hterm : LSeries.term a 2 1 = a 1 := by simp
  rw [hterm] at hl
  exact (Complex.le_def.mp (ha1.trans hl)).1

open scoped ComplexOrder in
lemma signedTaylorCoeff_regular_nonneg {H : ℂ → ℂ} {a : ℕ → ℂ} {R : ℝ}
    (ha : ∀ n, 0 ≤ a n) (ha1 : 1 ≤ a 1)
    (hc : LSeries.abscissaOfAbsConv a < (2:ℝ))
    (he : H =ᶠ[𝓝 (2:ℂ)] fun s => LSeries a s-(R:ℂ)/(s-1)) :
    1-R ≤ (H 2).re ∧ ∀ n, -R ≤ signedTaylorCoeff H n := by
  have hL : AnalyticAt ℂ (LSeries a) 2 := LSeries_analyticOnNhd a 2 (by simpa using hc)
  have hP : AnalyticAt ℂ (fun s : ℂ => (R:ℂ)/(s-1)) 2 :=
    analyticAt_const.div (analyticAt_id.sub analyticAt_const) (by norm_num)
  constructor
  · rw [he.self_of_nhds]
    have h := LSeries_two_re_ge_one ha ha1 hc
    simp only [show (2:ℂ)-1=1 by norm_num,div_one,Complex.sub_re,Complex.ofReal_re]
    linarith
  · intro n
    unfold signedTaylorCoeff
    rw [he.iteratedDeriv_eq]
    change -R ≤ signedTaylorCoeff (fun s => LSeries a s-(R:ℂ)/(s-1)) n
    rw [signedTaylorCoeff_sub hL hP,signedTaylorCoeff_pole]
    linarith [signedTaylorCoeff_LSeries_nonneg ha hc n]

lemma residue_polynomial_lower {a : ℕ → ℝ} {R A Q z ε : ℝ}
    (hA : 0 ≤ A) (hQ : 2 ≤ Q) (hQA : 12*A ≤ Q)
    (hz : 1 < z) (hz1 : z ≤ 5/4) (hzε : 60*(z-1) ≤ ε)
    (hb : ∀ n, |a n| ≤ (A*Q^4)/(3/2)^n)
    (ha0 : 1-R ≤ a 0) (ha : ∀ n, -R ≤ a n)
    (hv : (∑' n : ℕ, a n*z^n) ≤ R/(z-1)) :
    ((z-1)/(2*z))*Q^(-ε) ≤ R := by
  have hQ0 : 0 < Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hlogQ : 0 < Real.log Q := Real.log_pos (by linarith)
  have hz0 : 0 < z := by linarith
  have hlogz : 0 < Real.log z := Real.log_pos hz
  let N : ℕ := ⌈60*Real.log Q⌉₊
  have hNlo : 60*Real.log Q ≤ (N:ℝ) := Nat.le_ceil _
  have hNhi : (N:ℝ) < 60*Real.log Q+1 := Nat.ceil_lt_add_one (by positivity)
  have hN : 1 ≤ N := by
    have : 0 < (N:ℝ) := lt_of_lt_of_le (by positivity) hNlo
    exact_mod_cast (show 1 ≤ N from Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast this.ne'))
  have hρ : 0 ≤ z/(3/2) := by positivity
  have hρ1 : z/(3/2) ≤ 5/6 := by linarith
  have hlogρ : Real.log (5/6:ℝ) ≤ -(1/6:ℝ) := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5/6)
    linarith
  have hdecay : (z/(3/2))^N ≤ Q^(-10:ℝ) := by
    calc
      _ ≤ (5/6:ℝ)^N := pow_le_pow_left₀ hρ hρ1 N
      _ = Real.exp (Real.log (5/6:ℝ)*(N:ℝ)) := by
        rw [←Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 5/6)]
      _ ≤ Real.exp (Real.log Q*(-10)) := by
        apply Real.exp_le_exp.mpr
        have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
        nlinarith [mul_le_mul_of_nonneg_right hlogρ hN0]
      _ = _ := (Real.rpow_def_of_pos hQ0 _).symm
  have htail : (A*Q^4)*(z/(3/2))^N/(1-z/(3/2)) ≤ 1/2 := by
    have hden : 0 < 1-z/(3/2) := by linarith
    have hpow : Q^4*Q^(-10:ℝ) ≤ Q⁻¹ := by
      calc
        _ = Q^(-6:ℝ) := by
          rw [←Real.rpow_natCast,←Real.rpow_add hQ0]
          norm_num
        _ ≤ Q^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
        _ = Q⁻¹ := Real.rpow_neg_one Q
    have hp : (A*Q^4)*(z/(3/2))^N ≤ A/Q := by
      calc
        _ ≤ (A*Q^4)*Q^(-10:ℝ) := mul_le_mul_of_nonneg_left hdecay (by positivity)
        _ ≤ A*Q⁻¹ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpow hA
        _ = _ := by rw [div_eq_mul_inv]
    have hAQ : A/Q ≤ 1/12 := (div_le_iff₀ hQ0).mpr (by linarith)
    apply (div_le_iff₀ hden).mpr
    nlinarith
  have hres := residue_lower_bound_of_taylor (by positivity : (0:ℝ) ≤ A*Q^4)
    (by norm_num : (0:ℝ) < 3/2) hz (by linarith : z < 3/2) hb ha0 ha hN hv htail
  have hzpow : z^N ≤ z*Q^ε := by
    have hlogz' : 60*Real.log z ≤ ε := by
      have := Real.log_le_sub_one_of_pos hz0
      linarith
    calc
      _ = Real.exp (Real.log z*(N:ℝ)) := by rw [←Real.rpow_natCast,Real.rpow_def_of_pos hz0]
      _ ≤ Real.exp (Real.log z+(Real.log Q)*ε) := by
        apply Real.exp_le_exp.mpr
        have h1 := mul_le_mul_of_nonneg_left hNhi.le hlogz.le
        have h2 := mul_le_mul_of_nonneg_left hlogz' hlogQ.le
        nlinarith
      _ = _ := by rw [Real.exp_add,Real.exp_log hz0,Real.rpow_def_of_pos hQ0]
  have hR : 0 ≤ R := by
    by_contra! h
    have := mul_neg_of_neg_of_pos h (pow_pos hz0 N)
    linarith
  have hres' : (z-1)/2 ≤ R*(z*Q^ε) := hres.trans (mul_le_mul_of_nonneg_left hzpow hR)
  rw [Real.rpow_neg hQ0.le,←div_eq_mul_inv]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hQ0 ε)).mpr
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 2*z)).mpr
  nlinarith

open Complex Filter Topology Finset Set MeasureTheory

noncomputable def zetaRegular : ℂ → ℂ :=
  regularSeries (positiveCoefficients (fun _ => 1)) 1

lemma zz0e {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ zetaRegular s :=
  zz0h zero_le_one (fun _ ht => zz0a ht.le) hs

lemma zetaRegular_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    zetaRegular s = riemannZeta s-1/(s-1) := by
  rw [zetaRegular,zz0l (zz00 (by simp))
    zero_le_one (fun _ ht => zz0a ht.le) hs,zz0m]
  rw [show (fun _ : ℕ => (1:ℂ)) = 1 from rfl,LSeries_one_eq_riemannZeta hs]

lemma poleRemovedZeta_eq {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.LFunctionTrivChar₁ 1 s = (s-1)*zetaRegular s+1 := by
  have hF : AnalyticOnNhd ℂ (DirichletCharacter.LFunctionTrivChar₁ 1) {s : ℂ | 0 < s.re} :=
    fun z _ => (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).analyticAt z
  have hG : AnalyticOnNhd ℂ (fun s : ℂ => (s-1)*zetaRegular s+1) {s : ℂ | 0 < s.re} := by
    apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
    intro z hz
    exact (((differentiableAt_id.sub_const 1).mul (zz0e hz)).add_const 1).differentiableWithinAt
  have he : DirichletCharacter.LFunctionTrivChar₁ 1 =ᶠ[𝓝 (2:ℂ)]
      fun s : ℂ => (s-1)*zetaRegular s+1 := by
    filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually
      (lt_mem_nhds (by norm_num : (1:ℝ) < (2:ℂ).re))] with z hz
    have hz1 : z ≠ 1 := by intro h; simp [h] at hz
    rw [DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne hz1,
      DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq,
      zetaRegular_eq_of_one_lt_re hz]
    field_simp
    ring
  exact hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_halfSpace_re_gt 0).isPreconnected
    (show (2:ℂ) ∈ {s : ℂ | 0 < s.re} by norm_num) he hs

lemma zetaRegular_eq {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    zetaRegular s = riemannZeta s-1/(s-1) := by
  have h := poleRemovedZeta_eq hs
  rw [DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne hs1,
    DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq] at h
  have hn : s-1 ≠ 0 := sub_ne_zero.mpr hs1
  apply (mul_left_cancel₀ hn)
  rw [mul_sub,mul_div_cancel₀ _ hn]
  linear_combination -h

lemma zz1s {f : ℕ → ℂ} {c : ℂ} {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ t, 1 < t → ‖seriesDiscrepancy f c t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    ‖regularSeries f c s‖ ≤ ‖c‖+‖s‖*D/s.re := by
  have h := discrepancyTail_norm_le zero_lt_one hD (zz04 f c) hb hs
  simp only [Real.one_rpow,mul_one] at h
  calc
    _ ≤ ‖c‖+‖s*discrepancyTail (seriesDiscrepancy f c) 1 s‖ := norm_add_le _ _
    _ ≤ ‖c‖+‖s‖*(D/s.re) := by rw [norm_mul]; gcongr
    _ = _ := by ring

lemma zz14 {s : ℂ} (hs : s ∈ Metric.closedBall 2 (7/4:ℝ)) :
    (1/4:ℝ) ≤ s.re ∧ ‖s‖ ≤ 4 := by
  have hd := Metric.mem_closedBall.mp hs
  have hr := Complex.re_le_norm ((2:ℂ)-s)
  rw [Complex.sub_re,←dist_eq_norm,dist_comm] at hr
  have hn : ‖s‖ ≤ dist s 2+‖(2:ℂ)‖ := by simpa [dist_eq_norm] using norm_add_le (s-2) (2:ℂ)
  norm_num at hr hn
  constructor <;> linarith

lemma zz0z {s : ℂ} (hs : s ∈ Metric.closedBall 2 (7/4:ℝ)) :
    ‖zetaRegular s‖ ≤ 17 := by
  obtain ⟨hre,hnorm⟩ := zz14 hs
  have hp : 0 < s.re := by linarith
  have h := zz1s zero_le_one (fun _ ht => zz0a ht.le) hp
  change ‖zetaRegular s‖ ≤ _ at h
  norm_num at h
  have hq : ‖s‖/s.re ≤ 16 := (div_le_iff₀ hp).mpr (by linarith)
  linarith

lemma zz0g {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs : s ∈ Metric.closedBall 2 (7/4:ℝ)) :
    ‖χ.LFunction s‖ ≤ 16*((q:ℝ)+1) := by
  obtain ⟨hre,hnorm⟩ := zz14 hs
  have hp : 0 < s.re := by linarith
  have hb := zz1s (by positivity : (0:ℝ) ≤ q+1)
    (fun t _ => zz05 hχ t) hp
  rw [zz09 hχ hp] at hb
  simp only [norm_zero,zero_add] at hb
  apply hb.trans
  apply (div_le_iff₀ hp).mpr
  nlinarith [Nat.cast_nonneg (α:=ℝ) q]

noncomputable def regularizedZetaProduct (P : ℂ → ℂ) (s : ℂ) : ℂ :=
  zetaRegular s*P s+dslope P 1 s

lemma zz19 {P : ℂ → ℂ}
    (hP : DifferentiableOn ℂ P {s : ℂ | 0 < s.re}) :
    DifferentiableOn ℂ (regularizedZetaProduct P) {s : ℂ | 0 < s.re} := by
  have hs : {s : ℂ | 0 < s.re} ∈ 𝓝 (1:ℂ) :=
    (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num)
  have hd := (Complex.differentiableOn_dslope hs).mpr hP
  have hz : DifferentiableOn ℂ zetaRegular {s : ℂ | 0 < s.re} :=
    fun s hs => (zz0e hs).differentiableWithinAt
  exact (hz.mul hP).add hd

lemma zz1r {P : ℂ → ℂ} {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    regularizedZetaProduct P s = riemannZeta s*P s-P 1/(s-1) := by
  rw [regularizedZetaProduct,zetaRegular_eq hs hs1,dslope_of_ne P hs1,slope_def_field]
  ring

lemma regularizedZetaProduct_bound {P : ℂ → ℂ} {B : ℝ}
    (hP : DifferentiableOn ℂ P {s : ℂ | 0 < s.re}) (_hB : 0 ≤ B)
    (hb : ∀ s ∈ Metric.closedBall (2:ℂ) (7/4:ℝ), ‖P s‖ ≤ B) :
    DiffContOnCl ℂ (regularizedZetaProduct P) (Metric.ball 2 (3/2:ℝ)) ∧
      ∀ s ∈ Metric.closedBall (2:ℂ) (3/2:ℝ), ‖regularizedZetaProduct P s‖ ≤ 21*B := by
  have hsRe (s : ℂ) (hs : s ∈ Metric.closedBall 2 (7/4:ℝ)) : 0 < s.re := by
    have := (zz14 hs).1
    linarith
  have hder (s : ℂ) (hs : s ∈ Metric.closedBall 2 (3/2:ℝ)) : ‖deriv P s‖ ≤ 4*B := by
    have hsub : Metric.closedBall s (1/4:ℝ) ⊆ Metric.closedBall (2:ℂ) (7/4:ℝ) := by
      intro z hz
      have hdist := dist_triangle z s (2:ℂ)
      have hz' := Metric.mem_closedBall.mp hz
      have hs' := Metric.mem_closedBall.mp hs
      apply Metric.mem_closedBall.mpr
      linarith
    have hdiff : DiffContOnCl ℂ P (Metric.ball s (1/4:ℝ)) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ (by norm_num : (1/4:ℝ) ≠ 0)]
      exact hP.mono (fun z hz => hsRe z (hsub hz))
    have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ) < 1/4)
      hdiff (fun z hz => hb z (hsub (Metric.sphere_subset_closedBall hz)))
    convert h using 1; ring
  have hone : (1:ℂ) ∈ Metric.closedBall (2:ℂ) (3/2:ℝ) := by
    norm_num [Metric.mem_closedBall,dist_eq_norm]
  have hdslope (s : ℂ) (hs : s ∈ Metric.closedBall 2 (3/2:ℝ)) : ‖dslope P 1 s‖ ≤ 4*B := by
    by_cases hs1 : s = 1
    · subst s
      simpa only [dslope_same] using hder 1 hone
    · rw [dslope_of_ne P hs1,slope_def_field,norm_div]
      have hd := (convex_closedBall (2:ℂ) (3/2:ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun z hz => (hP z (hsRe z (Metric.closedBall_subset_closedBall (by norm_num) hz))).differentiableAt
          ((continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds
            (hsRe z (Metric.closedBall_subset_closedBall (by norm_num) hz)))) hder hone hs
      exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs1))).mpr hd
  constructor
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by norm_num : (3/2:ℝ) ≠ 0)]
    exact (zz19 hP).mono
      (fun z hz => hsRe z (Metric.closedBall_subset_closedBall (by norm_num) hz))
  · intro s hs
    have hs' := Metric.closedBall_subset_closedBall (by norm_num : (3/2:ℝ) ≤ 7/4) hs
    calc
      _ ≤ ‖zetaRegular s*P s‖+‖dslope P 1 s‖ := norm_add_le _ _
      _ ≤ 17*B+4*B := by rw [norm_mul]; gcongr; exact zz0z hs'; exact hb s hs'; exact hdslope s hs
      _ = _ := by ring

open Complex Finset ArithmeticFunction

open scoped ComplexOrder

def PrimePowerEq (p : ℕ) (f g : ArithmeticFunction ℂ) : Prop :=
  ∀ k : ℕ, f (p^k) = g (p^k)

lemma PrimePowerEq.refl (p : ℕ) (f : ArithmeticFunction ℂ) : PrimePowerEq p f f := fun _ => rfl

lemma PrimePowerEq.mul {p : ℕ} (hp : p.Prime) {f f' g g' : ArithmeticFunction ℂ}
    (hf : PrimePowerEq p f f') (hg : PrimePowerEq p g g') : PrimePowerEq p (f*g) (f'*g') := by
  intro k
  simp only [ArithmeticFunction.mul_apply]
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨i,hi,hxi⟩ := (Nat.dvd_prime_pow hp).mp (Nat.mem_divisors.mp
    (Nat.fst_mem_divisors_of_mem_antidiagonal hx)).1
  obtain ⟨j,hj,hxj⟩ := (Nat.dvd_prime_pow hp).mp (Nat.mem_divisors.mp
    (Nat.snd_mem_divisors_of_mem_antidiagonal hx)).1
  rw [hxi,hxj,hf,hg]

lemma primePower_zeta {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (ArithmeticFunction.zeta : ArithmeticFunction ℂ) (p^k) = 1 := by
  simp [hp.ne_zero]

lemma primePower_one {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (1 : ArithmeticFunction ℂ) (p^k) = (0:ℂ)^k := by
  cases k with
  | zero => simp
  | succ k =>
    have hn : p^(k+1) ≠ 1 := by
      have h : 1 < p^(k+1) := one_lt_pow₀ hp.one_lt (by omega)
      omega
    simp [hp.ne_one]

lemma zz06 {q p : ℕ} (χ : DirichletCharacter ℂ q) (hp : p.Prime) (k : ℕ) :
    toArithmeticFunction (χ ·) (p^k) = χ (p : ZMod q)^k := by
  simp [toArithmeticFunction,hp.ne_zero]

lemma zz0j {f g : ArithmeticFunction ℂ}
    (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) (n : ℕ) : 0 ≤ (f*g) n := by
  rw [ArithmeticFunction.mul_apply]
  exact Finset.sum_nonneg (fun x _ => mul_nonneg (hf x.1) (hg x.2))

noncomputable def biquadraticCoefficients {q r : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) : ArithmeticFunction ℂ :=
  ArithmeticFunction.zeta * toArithmeticFunction (χ ·) * toArithmeticFunction (ψ ·) *
    (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))

lemma zz0i {q r : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) :
    (biquadraticCoefficients χ ψ).IsMultiplicative := by
  exact ((isMultiplicative_zeta.natCast.mul (DirichletCharacter.isMultiplicative_toArithmeticFunction χ)).mul
    (DirichletCharacter.isMultiplicative_toArithmeticFunction ψ)).mul
    ((DirichletCharacter.isMultiplicative_toArithmeticFunction χ).pmul (DirichletCharacter.isMultiplicative_toArithmeticFunction ψ))

lemma zz17 {q r : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) :
    biquadraticCoefficients χ ψ = biquadraticCoefficients ψ χ := by
  unfold biquadraticCoefficients
  rw [ArithmeticFunction.pmul_comm]
  ring

lemma biquadratic_prime_zero {q r p : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (hp : p.Prime)
    (hχ : χ (p : ZMod q) = 0) :
    PrimePowerEq p (biquadraticCoefficients χ ψ) ψ.zetaMul := by
  have hf : PrimePowerEq p (toArithmeticFunction (χ ·)) 1 := by
    intro k
    rw [zz06 χ hp, hχ,primePower_one hp]
  have hh : PrimePowerEq p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))) 1 := by
    intro k
    rw [ArithmeticFunction.pmul_apply,zz06 χ hp,zz06 ψ hp,
      hχ,←mul_pow,zero_mul,primePower_one hp]
  have h := ((PrimePowerEq.refl p (ArithmeticFunction.zeta : ArithmeticFunction ℂ)).mul hp hf).mul hp
    (PrimePowerEq.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
  simpa only [mul_one,biquadraticCoefficients,DirichletCharacter.zetaMul] using h

lemma biquadratic_prime_one {q r p : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (hp : p.Prime)
    (hχ : χ (p : ZMod q) = 1) :
    PrimePowerEq p (biquadraticCoefficients χ ψ) (ψ.zetaMul*ψ.zetaMul) := by
  have hf : PrimePowerEq p (toArithmeticFunction (χ ·)) ArithmeticFunction.zeta := by
    intro k
    rw [zz06 χ hp,hχ,one_pow,primePower_zeta hp]
  have hh : PrimePowerEq p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
      (toArithmeticFunction (ψ ·)) := by
    intro k
    rw [ArithmeticFunction.pmul_apply,zz06 χ hp,hχ,one_pow,one_mul]
  have h := ((PrimePowerEq.refl p (ArithmeticFunction.zeta : ArithmeticFunction ℂ)).mul hp hf).mul hp
    (PrimePowerEq.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
  have he : (ArithmeticFunction.zeta : ArithmeticFunction ℂ)*ArithmeticFunction.zeta*
      toArithmeticFunction (ψ ·)*toArithmeticFunction (ψ ·) = ψ.zetaMul*ψ.zetaMul := by
    unfold DirichletCharacter.zetaMul
    ring
  simpa only [he,biquadraticCoefficients] using h

lemma biquadratic_prime_neg_one {q r p : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (hp : p.Prime)
    (hχ : χ (p : ZMod q) = -1) (hψ : ψ (p : ZMod r) = -1) :
    PrimePowerEq p (biquadraticCoefficients χ ψ) (χ.zetaMul*χ.zetaMul) := by
  have hg : PrimePowerEq p (toArithmeticFunction (ψ ·)) (toArithmeticFunction (χ ·)) := by
    intro k
    rw [zz06 ψ hp,zz06 χ hp,hχ,hψ]
  have hh : PrimePowerEq p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
      ArithmeticFunction.zeta := by
    intro k
    rw [ArithmeticFunction.pmul_apply,zz06 χ hp,zz06 ψ hp,
      hχ,hψ,←mul_pow,neg_mul_neg,one_mul,one_pow,primePower_zeta hp]
  have h := ((PrimePowerEq.refl p (ArithmeticFunction.zeta : ArithmeticFunction ℂ)).mul hp
    (PrimePowerEq.refl p (toArithmeticFunction (χ ·)))).mul hp hg |>.mul hp hh
  have he : (ArithmeticFunction.zeta : ArithmeticFunction ℂ)*toArithmeticFunction (χ ·)*
      toArithmeticFunction (χ ·)*ArithmeticFunction.zeta = χ.zetaMul*χ.zetaMul := by
    unfold DirichletCharacter.zetaMul
    ring
  simpa only [he,biquadraticCoefficients] using h

lemma biquadraticCoefficients_nonneg {q r : ℕ} {χ : DirichletCharacter ℂ q}
    {ψ : DirichletCharacter ℂ r} (hχ : χ^2=1) (hψ : ψ^2=1) (n : ℕ) :
    0 ≤ biquadraticCoefficients χ ψ n := by
  have hp (p : ℕ) (hp : p.Prime) (k : ℕ) : 0 ≤ biquadraticCoefficients χ ψ (p^k) := by
    rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ (p:ZMod q) with h0|h1|hm
    · rw [biquadratic_prime_zero χ ψ hp h0 k]
      exact DirichletCharacter.zetaMul_nonneg hψ _
    · rw [biquadratic_prime_one χ ψ hp h1 k]
      exact zz0j (DirichletCharacter.zetaMul_nonneg hψ)
        (DirichletCharacter.zetaMul_nonneg hψ) _
    · rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hψ (p:ZMod r) with h0|h1|hm'
      · rw [zz17 χ ψ,biquadratic_prime_zero ψ χ hp h0 k]
        exact DirichletCharacter.zetaMul_nonneg hχ _
      · rw [zz17 χ ψ,biquadratic_prime_one ψ χ hp h1 k]
        exact zz0j (DirichletCharacter.zetaMul_nonneg hχ)
          (DirichletCharacter.zetaMul_nonneg hχ) _
      · rw [biquadratic_prime_neg_one χ ψ hp hm hm' k]
        exact zz0j (DirichletCharacter.zetaMul_nonneg hχ)
          (DirichletCharacter.zetaMul_nonneg hχ) _
  rcases eq_or_ne n 0 with rfl|hn
  · simp
  · simpa only [(zz0i χ ψ).multiplicative_factorization _ hn,
      Finsupp.prod, Nat.support_factorization] using
      Finset.prod_nonneg (fun p hp' => hp p (Nat.prime_of_mem_primeFactors hp') _)

end LargePrimeGaps

end OAI

namespace OAI

namespace LargePrimeGaps

section

open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction

lemma quadratic_character_im {q : ℕ} {χ : DirichletCharacter ℂ q} (hχ : χ^2=1)
    (a : ZMod q) : (χ a).im = 0 := by
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ a with h|h|h <;> simp [h]

lemma regularSeries_im_zero {f : ℕ → ℂ} {c : ℂ} {D : ℝ}
    (hf : ∀ n, (f n).im=0) (hc : c.im=0) (hD : 0 ≤ D)
    (hb : ∀ t, 1<t → ‖seriesDiscrepancy f c t‖ ≤ D) {x : ℝ} (hx : 0<x) :
    (regularSeries f c x).im=0 := by
  have hi := zz0p zero_lt_one hD (zz04 f c) hb
    (show 0<(x:ℂ).re from hx)
  have he : (discrepancyTail (seriesDiscrepancy f c) 1 x).im=0 := by
    unfold discrepancyTail
    change RCLike.im (∫ t in Ioi (1:ℝ), seriesDiscrepancy f c t*(t:ℂ)^(-((x:ℂ)+1)))=0
    rw [←integral_im hi]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp : ((t:ℂ)^(-((x:ℂ)+1))).im=0 := by
      rw [show -((x:ℂ)+1)= (-(x+1):ℝ) by push_cast; rfl,
        ←Complex.ofReal_cpow (by exact (zero_lt_one.trans ht).le : 0≤t)]
      rfl
    change (seriesDiscrepancy f c t * (t:ℂ)^(-((x:ℂ)+1))).im=0
    rw [Complex.mul_im,hp,mul_zero,zero_add]
    have hz : (seriesDiscrepancy f c t).im=0 := by simp [seriesDiscrepancy,Complex.mul_im,hc,hf]
    rw [hz,zero_mul]
  simp [regularSeries,Complex.mul_im,hc,he]

lemma zz07 {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ≠1) (hχ2 : χ^2=1) {x : ℝ} (hx : 0<x) : (χ.LFunction x).im=0 := by
  rw [←zz09 hχ hx]
  apply regularSeries_im_zero _ (by simp) (by positivity : (0:ℝ)≤q+1)
    (fun t _ => zz05 hχ t) hx
  intro n
  simp only [positiveCoefficients]
  split_ifs <;> simp [quadratic_character_im hχ2]

lemma zz02 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) :
    LSeriesSummable (toArithmeticFunction (fun n : ℕ => χ (n : ZMod q))) s := by
  apply (LSeriesSummable_congr _ (fun h => (χ.apply_eq_toArithmeticFunction_apply h).symm)).mpr
  exact ZMod.LSeriesSummable_of_one_lt_re χ hs

lemma zz0v {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) :
    LSeries (toArithmeticFunction (fun n : ℕ => χ (n : ZMod q))) s = χ.LFunction s := by
  rw [χ.LFunction_eq_LSeries hs]
  exact (LSeries_congr χ.apply_eq_toArithmeticFunction_apply s).symm

lemma LSeries_zeta_complex_eq {s : ℂ} (hs : 1<s.re) :
    LSeries (ArithmeticFunction.zeta : ArithmeticFunction ℂ) s=riemannZeta s := by
  rw [←LSeries_one_eq_riemannZeta hs]
  apply LSeries_congr
  intro n hn
  simp [hn]

lemma LSeries_zetaMul_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) : LSeries χ.zetaMul s=riemannZeta s*χ.LFunction s := by
  have hz : LSeriesSummable (ArithmeticFunction.zeta : ArithmeticFunction ℂ) s := by
    apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
    intro n hn
    simp [hn]
  rw [DirichletCharacter.zetaMul,ArithmeticFunction.LSeries_mul' hz
    (zz02 χ hs),zz0v χ hs,LSeries_zeta_complex_eq hs]

open scoped ComplexOrder in
lemma zz1o {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ2 : χ^2=1) {x : ℝ} (hx : 1<x) :
    0<(χ.LFunction x).re := by
  have hp := LSeries.positive (DirichletCharacter.zetaMul_nonneg hχ2)
    (χ.isMultiplicative_zetaMul.map_one ▸ zero_lt_one)
    (lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (fun s hs => χ.LSeriesSummable_zetaMul hs)) (show (1:EReal)<x by exact_mod_cast hx))
  rw [LSeries_zetaMul_eq χ hx] at hp
  have hr := (Complex.pos_iff.mp hp).1
  rw [Complex.mul_re,riemannZeta_im_eq_zero_of_one_lt hx,zero_mul,sub_zero] at hr
  exact (mul_pos_iff.mp hr).resolve_right (fun h => (riemannZeta_re_pos_of_one_lt hx).not_ge h.1.le) |>.2

lemma quadratic_LFunction_re_pos_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ≠1) (hχ2 : χ^2=1) : 0<(χ.LFunction 1).re := by
  have hc : Continuous (fun x : ℝ => (χ.LFunction x).re) :=
    Complex.continuous_re.comp ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp
      Complex.continuous_ofReal)
  have hn : 0≤(χ.LFunction 1).re := by
    apply ge_of_tendsto (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto (fun x : ℝ => (χ.LFunction x).re) (𝓝[>] 1) (𝓝 ((χ.LFunction 1).re)))
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (zz1o hχ2 hx).le
  refine lt_of_le_of_ne hn ?_
  intro he
  apply DirichletCharacter.LFunction_apply_one_ne_zero hχ
  apply Complex.ext
  · simpa using he.symm
  · simpa using zz07 hχ hχ2 (x:=1) zero_lt_one

lemma zz1j {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ≠1) (hχ2 : χ^2=1)
    {β : ℝ} (hβ : 0<β) (hβ1 : β≤1)
    (hz : ∀ x ∈ Set.Icc β 1, χ.LFunction x≠0) : 0<(χ.LFunction β).re := by
  by_contra! hn
  have hc : Continuous (fun x : ℝ => (χ.LFunction x).re) :=
    Complex.continuous_re.comp ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp
      Complex.continuous_ofReal)
  obtain ⟨x,hx,hxe⟩ := intermediate_value_Icc hβ1 hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc ((χ.LFunction β).re) ((χ.LFunction 1).re) from
      ⟨hn,(quadratic_LFunction_re_pos_one hχ hχ2).le⟩)
  apply hz x hx
  apply Complex.ext
  · simpa using hxe
  · simpa using zz07 hχ hχ2 (hβ.trans_le hx.1)

end

section

open Complex Finset ArithmeticFunction

noncomputable def productCharacter {q r : ℕ} (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ r) : DirichletCharacter ℂ (q*r) :=
  χ.changeLevel (dvd_mul_right q r) * ψ.changeLevel (dvd_mul_left r q)

lemma changeLevel_natCast {q m : ℕ} (χ : DirichletCharacter ℂ q) (hqm : q∣m)
    {n : ℕ} (hn : n.Coprime m) :
    χ.changeLevel hqm (n : ZMod m)=χ (n : ZMod q) := by
  have h := χ.changeLevel_eq_cast_of_dvd hqm (ZMod.unitOfCoprime n hn)
  simp only [ZMod.coe_unitOfCoprime] at h
  rw [ZMod.cast_natCast hqm] at h
  exact h

lemma productCharacter_apply {q r n : ℕ} (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ r) : productCharacter χ ψ (n : ZMod (q*r))=
      χ (n : ZMod q)*ψ (n : ZMod r) := by
  by_cases hn : n.Coprime (q*r)
  · simp only [productCharacter,MulChar.mul_apply,changeLevel_natCast _ _ hn]
  · rw [MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])]
    by_cases hq : n.Coprime q
    · have hr : ¬n.Coprime r := fun hr => hn (hq.mul_right hr)
      rw [ψ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]),mul_zero]
    · rw [χ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]),zero_mul]

lemma productCharacter_quadratic {q r : ℕ} {χ : DirichletCharacter ℂ q}
    {ψ : DirichletCharacter ℂ r} (hχ : χ^2=1) (hψ : ψ^2=1) :
    (productCharacter χ ψ)^2=1 := by
  simp [productCharacter,mul_pow,←map_pow,hχ,hψ]

lemma zz1p {q r : ℕ} [NeZero q] [NeZero r]
    {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r}
    (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive) (hψ2 : ψ^2=1) (hqr : q≠r) :
    productCharacter χ ψ≠1 := by
  intro h
  have h2 : (ψ.changeLevel (dvd_mul_left r q))^2=1 := by rw [←map_pow,hψ2,map_one]
  have he : χ.changeLevel (dvd_mul_right q r) = ψ.changeLevel (dvd_mul_left r q) := by
    calc
      _ = (χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q))*
          ψ.changeLevel (dvd_mul_left r q) := by rw [mul_assoc,←pow_two,h2,mul_one]
      _ = _ := by rw [show χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q)=1 from h,one_mul]
  have hc := congrArg DirichletCharacter.conductor he
  rw [DirichletCharacter.conductor_changeLevel,DirichletCharacter.conductor_changeLevel,
    hχ,hψ] at hc
  exact hqr hc

lemma zz0k {q r : ℕ} (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ r) :
    toArithmeticFunction (productCharacter χ ψ ·)=
      (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)) := by
  ext n
  by_cases hn : n=0
  · simp [hn]
  · rw [ArithmeticFunction.pmul_apply]
    simp [toArithmeticFunction,hn,productCharacter_apply]

end

section

open Complex Filter Topology Set MeasureTheory Finset

open scoped ComplexOrder in
lemma zz1i {P : ℂ → ℂ} {a : ℕ → ℂ} {A B Q β ε : ℝ}
    (hP : DifferentiableOn ℂ P {s : ℂ | 0<s.re})
    (hB : 0≤B) (hb : ∀ s ∈ Metric.closedBall (2:ℂ) (7/4:ℝ), ‖P s‖≤B)
    (hA : 0≤A) (hQ : 2≤Q) (hQA : 12*A≤Q) (hBQ : 21*B≤A*Q^4)
    (hβ : 3/4≤β) (hβ1 : β<1) (hβε : 60*(1-β)≤ε)
    (ha : ∀ n, 0≤a n) (ha1 : 1≤a 1) (haC : LSeries.abscissaOfAbsConv a≤1)
    (haP : ∀ s : ℂ, 1<s.re → LSeries a s=riemannZeta s*P s)
    (hvalue : (riemannZeta β*P β).re≤0) (hreal : (P 1).im=0) :
    ((1-β)/(2*(2-β)))*Q^(-ε)≤(P 1).re := by
  let H := regularizedZetaProduct P
  have hR : P 1=((P 1).re:ℂ) := by apply Complex.ext <;> simp [hreal]
  obtain ⟨hf,hbound⟩ := regularizedZetaProduct_bound hP hB hb
  have he : H =ᶠ[𝓝 (2:ℂ)] fun s => LSeries a s-((P 1).re:ℂ)/(s-1) := by
    filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually
      (lt_mem_nhds (by norm_num : (1:ℝ)<(2:ℂ).re))] with s hs
    have hs1 : s≠1 := by intro h; simp [h] at hs
    rw [show H s=regularizedZetaProduct P s from rfl,zz1r (by linarith) hs1,
      ←haP s hs,hR]
    simp only [Complex.ofReal_re]
  have hac : LSeries.abscissaOfAbsConv a<(2:ℝ) := haC.trans_lt (by exact_mod_cast (show (1:ℝ)<2 by norm_num))
  obtain ⟨ha0,han⟩ := signedTaylorCoeff_regular_nonneg ha ha1 hac he
  have hz : 1<2-β := by linarith
  have hz0 : 0<2-β := by linarith
  have hzr : 2-β<(3/2:ℝ) := by linarith
  have hv : (∑' n : ℕ, signedTaylorCoeff H n*(2-β)^n)≤(P 1).re/((2-β)-1) := by
    rw [(signedTaylorCoeff_hasSum hf.differentiableOn (by rwa [abs_of_pos hz0])).tsum_eq]
    have hβ0 : 0<β := by linarith
    have hβne : (β:ℂ)≠1 := by intro h; have := congrArg Complex.re h; simp at this; linarith
    rw [show (2-(2-β):ℝ)=β by ring]
    change (regularizedZetaProduct P β).re≤_
    rw [zz1r hβ0 hβne,Complex.sub_re,hR,
      ←Complex.ofReal_one,←Complex.ofReal_sub,←Complex.ofReal_div,Complex.ofReal_re]
    have hid : (P 1).re/(β-1) = -(P 1).re/((2-β)-1) := by
      rw [show β-1 = -((2-β)-1) by ring,div_neg,neg_div]
    simp only [Complex.ofReal_one,Complex.ofReal_re]
    rw [hid,neg_div,sub_neg_eq_add]
    exact add_le_of_nonpos_left hvalue
  have hn (n : ℕ) : |signedTaylorCoeff H n|≤(A*Q^4)/(3/2)^n := by
    apply (signedTaylorCoeff_norm_bound (by norm_num : (0:ℝ)<3/2) hf
      (fun s hs => (hbound s (Metric.sphere_subset_closedBall hs)).trans hBQ) n)
  have hr := residue_polynomial_lower (ε:=ε) hA hQ hQA hz (by linarith) (by linarith) hn
    (by simpa [signedTaylorCoeff] using ha0) han hv
  convert hr using 1
  congr 2
  ring

lemma zeta_re_neg_near_one {β : ℝ} (hβ : 99/100≤β) (hβ1 : β<1) :
    (riemannZeta β).re<0 := by
  have hβ0 : 0<β := by linarith
  have hβne : (β:ℂ)≠1 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hmem : (β:ℂ) ∈ Metric.closedBall 2 (7/4:ℝ) := by
    rw [Metric.mem_closedBall,dist_eq_norm,←Complex.ofReal_ofNat,←Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_neg (by linarith : β-2<0)]
    linarith
  have hb := (Complex.re_le_norm (zetaRegular β)).trans (zz0z hmem)
  rw [zetaRegular_eq hβ0 hβne,Complex.sub_re,←Complex.ofReal_one,
    ←Complex.ofReal_sub,←Complex.ofReal_div,Complex.ofReal_re] at hb
  have hd : 1/(β-1)≤-100 := (div_le_iff_of_neg (by linarith : β-1<0)).mpr (by linarith)
  linarith

end

open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction

lemma zz11 {s : ℂ} (hs : 1<s.re) :
    LSeriesSummable (ArithmeticFunction.zeta : ArithmeticFunction ℂ) s := by
  apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
  intro n hn
  simp [hn]

lemma biquadraticCoefficients_summable {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) {s : ℂ} (hs : 1<s.re) :
    LSeriesSummable (biquadraticCoefficients χ ψ) s := by
  rw [biquadraticCoefficients,←zz0k]
  exact ArithmeticFunction.LSeriesSummable_mul
    (ArithmeticFunction.LSeriesSummable_mul
      (ArithmeticFunction.LSeriesSummable_mul (zz11 hs) (zz02 χ hs))
      (zz02 ψ hs)) (zz02 (productCharacter χ ψ) hs)

lemma LSeries_biquadratic_eq {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) {s : ℂ} (hs : 1<s.re) :
    LSeries (biquadraticCoefficients χ ψ) s=
      riemannZeta s*(χ.LFunction s*ψ.LFunction s*(productCharacter χ ψ).LFunction s) := by
  have hz := zz11 hs
  have hχ := zz02 χ hs
  have hψ := zz02 ψ hs
  have hp := zz02 (productCharacter χ ψ) hs
  rw [biquadraticCoefficients,←zz0k,
    ArithmeticFunction.LSeries_mul' (ArithmeticFunction.LSeriesSummable_mul (ArithmeticFunction.LSeriesSummable_mul hz hχ) hψ) hp,
    ArithmeticFunction.LSeries_mul' (ArithmeticFunction.LSeriesSummable_mul hz hχ) hψ,
    ArithmeticFunction.LSeries_mul' hz hχ,LSeries_zeta_complex_eq hs,
    zz0v χ hs,zz0v ψ hs,
    zz0v (productCharacter χ ψ) hs]
  ring

lemma quadratic_residue_lower_of_no_root {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ≠1) (hχ2 : χ^2=1)
    {β ε : ℝ} (hβ : 99/100≤β) (hβ1 : β<1) (hβε : 60*(1-β)≤ε)
    (hq : (4032:ℝ)≤q+1) (hz : ∀ x ∈ Set.Icc β 1, χ.LFunction x≠0) :
    ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖ := by
  have hQ : (2:ℝ)≤q+1 := by linarith
  have hpow : (q:ℝ)+1≤((q:ℝ)+1)^4 := le_self_pow₀ (by linarith) (by norm_num)
  have hv : (riemannZeta β*χ.LFunction β).re≤0 := by
    rw [Complex.mul_re,zz07 hχ hχ2 (by linarith),mul_zero,sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (zeta_re_neg_near_one hβ hβ1).le
      (zz1j hχ hχ2 (by linarith) hβ1.le hz).le
  apply le_trans _ (Complex.re_le_norm _)
  apply zz1i (a:=χ.zetaMul) (A:=336) (B:=16*((q:ℝ)+1))
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn (by positivity)
    (fun s hs => zz0g hχ hs) (by norm_num) hQ
    (by norm_num; exact hq) (by nlinarith) (by linarith) hβ1 hβε
    (DirichletCharacter.zetaMul_nonneg hχ2)
    (by simp only [χ.isMultiplicative_zetaMul.map_one,le_refl])
    (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun s hs => χ.LSeriesSummable_zetaMul hs))
    (fun s hs => LSeries_zetaMul_eq χ hs) hv
    (by simpa using zz07 hχ hχ2 (x:=1) zero_lt_one)

lemma biquadratic_norm_bound {q r : ℕ} [NeZero q] [NeZero r]
    {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r}
    (hχ : χ≠1) (hψ : ψ≠1) (hp : productCharacter χ ψ≠1)
    {s : ℂ} (hs : s ∈ Metric.closedBall 2 (7/4:ℝ)) :
    ‖χ.LFunction s*ψ.LFunction s*(productCharacter χ ψ).LFunction s‖≤
      16^3*((q:ℝ)+1)^2*((r:ℝ)+1)^2 := by
  have hq0 : (0:ℝ)≤q := Nat.cast_nonneg q
  have hr0 : (0:ℝ)≤r := Nat.cast_nonneg r
  have hp' := zz0g hp hs
  simp only [Nat.cast_mul] at hp'
  calc
    _ ≤ (16*((q:ℝ)+1))*(16*((r:ℝ)+1))*(16*((q:ℝ)*r+1)) := by
      simp only [norm_mul]
      gcongr
      · exact zz0g hχ hs
      · exact zz0g hψ hs
    _ ≤ _ := by nlinarith [mul_nonneg hq0 hr0]

lemma biquadratic_residue_lower_of_root {q r : ℕ} [NeZero q] [NeZero r]
    {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r}
    (hχ : χ≠1) (hχ2 : χ^2=1) (hψ : ψ≠1) (hψ2 : ψ^2=1)
    (hp : productCharacter ψ χ≠1) {β ε : ℝ}
    (hβ : 3/4≤β) (hβ1 : β<1) (hβε : 60*(1-β)≤ε)
    (hq : (12*(21*16^3*((r:ℝ)+1)^2))≤q+1) (hq1 : (2:ℝ)≤q+1)
    (hz : ψ.LFunction β=0) :
    ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤
      ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(productCharacter ψ χ).LFunction 1‖ := by
  let P := fun s => ψ.LFunction s*χ.LFunction s*(productCharacter ψ χ).LFunction s
  have hd : Differentiable ℂ P :=
    ((DirichletCharacter.differentiable_LFunction hψ).mul
      (DirichletCharacter.differentiable_LFunction hχ)).mul
      (DirichletCharacter.differentiable_LFunction hp)
  have hpow : ((q:ℝ)+1)^2≤((q:ℝ)+1)^4 :=
    pow_le_pow_right₀ (by linarith) (by norm_num)
  have hb : ∀ s ∈ Metric.closedBall (2:ℂ) (7/4:ℝ),
      ‖P s‖≤16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2 := fun s hs => biquadratic_norm_bound hψ hχ hp hs
  have hiψ : (ψ.LFunction 1).im=0 := by simpa using zz07 hψ hψ2 (x:=1) zero_lt_one
  have hiχ : (χ.LFunction 1).im=0 := by simpa using zz07 hχ hχ2 (x:=1) zero_lt_one
  have hip : ((productCharacter ψ χ).LFunction 1).im=0 := by
    simpa using zz07 hp (productCharacter_quadratic hψ2 hχ2) (x:=1) zero_lt_one
  have hreal : (P 1).im=0 := by simp [P,Complex.mul_im,hiψ,hiχ,hip]
  have hR := zz1i (P:=P) (a:=biquadraticCoefficients ψ χ)
    (A:=21*16^3*((r:ℝ)+1)^2) (B:=16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2)
    hd.differentiableOn (by positivity) hb (by positivity) hq1 hq
    (by nlinarith [mul_le_mul_of_nonneg_left hpow (by positivity : (0:ℝ)≤21*16^3*((r:ℝ)+1)^2)])
    hβ hβ1 hβε (biquadraticCoefficients_nonneg hψ2 hχ2)
    (by simp only [(zz0i ψ χ).map_one,le_refl])
    (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (fun s hs => biquadraticCoefficients_summable ψ χ hs))
    (fun s hs => LSeries_biquadratic_eq ψ χ hs) (by simp [P,hz]) hreal
  have := hR.trans (Complex.re_le_norm (P 1))
  simpa only [P,norm_mul] using this

lemma quadratic_siegel_eventual {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ c Q₀ : ℝ, 0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ≠1 → χ^2=1 → Q₀≤(q:ℝ)+1 → c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖ := by
  classical
  let β₀ : ℝ := 1-ε/240
  have hβ₀ : 99/100≤β₀ := by dsimp [β₀]; linarith
  have hβ₀1 : β₀<1 := by dsimp [β₀]; linarith
  by_cases hex : ∃ r : ℕ, ∃ ψ : DirichletCharacter ℂ (r+1),
      ψ.IsPrimitive ∧ ψ≠1 ∧ ψ^2=1 ∧ ∃ β ∈ Set.Icc β₀ 1, ψ.LFunction β=0
  · obtain ⟨r,ψ,hψprim,hψ,hψ2,β,hβI,hzero⟩ := hex
    have hβ1 : β<1 := lt_of_le_of_ne hβI.2 (by
      intro he
      apply DirichletCharacter.LFunction_apply_one_ne_zero hψ
      simpa [he] using hzero)
    have hβ : 99/100≤β := hβ₀.trans hβI.1
    have hβε : 60*(1-β)≤ε/2 := by dsimp [β₀] at hβI; linarith [hβI.1]
    obtain ⟨K,hK,hgrowth⟩ := LFunction_norm_small_power (by linarith : 0<ε/4)
      (by linarith : ε/4≤1/2)
    let D : ℝ := 3*((r:ℝ)+3)
    let U : ℝ := ‖ψ.LFunction 1‖*K*D^(ε/2)
    have hD : 0<D := by dsimp [D]; positivity
    have hU : 0<U := by
      exact mul_pos (mul_pos (norm_pos_iff.mpr (DirichletCharacter.LFunction_apply_one_ne_zero hψ)) hK)
        (Real.rpow_pos_of_pos hD _)
    let c : ℝ := (1-β)/(2*(2-β))/U
    have hc : 0<c := div_pos (div_pos (by linarith) (by linarith)) hU
    refine ⟨c,max (12*(21*16^3*(((r+1:ℕ):ℝ)+1)^2)) ((r:ℝ)+3),hc,?_⟩
    intro q _ χ hχprim hχ hχ2 hq
    have hq1 : (2:ℝ)≤q+1 := by have := (le_max_right _ _).trans hq; have : (0:ℝ)≤r := Nat.cast_nonneg r; linarith
    have hqr : r+1≠q := by
      have hr := (le_max_right _ _).trans hq
      intro he
      rw [←he] at hr
      push_cast at hr
      linarith
    have hp : productCharacter ψ χ≠1 :=
      zz1p hψprim hχprim hχ2 hqr
    have hl := biquadratic_residue_lower_of_root hχ hχ2 hψ hψ2 hp
      (by linarith) hβ1 hβε ((le_max_left _ _).trans hq) hq1 hzero
    have hb := hgrowth ((r+1)*q) (productCharacter ψ χ) hp 1 (by simp; linarith)
    have hQ0 : 0<(q:ℝ)+1 := by positivity
    have he : 2*(ε/4)=ε/2 := by ring
    rw [he] at hb
    have hbase : (((r+1)*q:ℕ):ℝ)+2≤((r:ℝ)+3)*((q:ℝ)+1) := by push_cast; nlinarith [Nat.cast_nonneg (α:=ℝ) q,Nat.cast_nonneg (α:=ℝ) r]
    have hb' : ‖(productCharacter ψ χ).LFunction 1‖≤K*D^(ε/2)*((q:ℝ)+1)^(ε/2) := by
      apply hb.trans
      simp only [norm_one]
      calc
        K*(((((r+1)*q:ℕ):ℝ)+2)*(1+2))^(ε/2) ≤ K*(D*((q:ℝ)+1))^(ε/2) := by
          apply mul_le_mul_of_nonneg_left _ hK.le
          apply Real.rpow_le_rpow (by positivity) _ (by linarith)
          dsimp [D]
          nlinarith
        _ = _ := by rw [Real.mul_rpow hD.le hQ0.le]; ring
    have hupper : ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(productCharacter ψ χ).LFunction 1‖≤
        U*((q:ℝ)+1)^(ε/2)*‖χ.LFunction 1‖ := by
      calc
        _ ≤ ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*(K*D^(ε/2)*((q:ℝ)+1)^(ε/2)) := by gcongr
        _ = _ := by dsimp [U]; ring
    have hlow := hl.trans hupper
    have hQp : 0<((q:ℝ)+1)^(ε/2) := Real.rpow_pos_of_pos hQ0 _
    have hexp : ((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)=((q:ℝ)+1)^(-(ε/2)) := by
      rw [←Real.rpow_add hQ0]; congr 1; ring
    have hfinal : U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)) ≤
        U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)) := by
      calc
        U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)) =
            ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-(ε/2)) := by
          rw [mul_assoc c,hexp]
          dsimp [c]
          field_simp
        _ ≤ U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)) := by simpa only [mul_assoc,mul_left_comm,mul_comm] using hlow
    exact (mul_le_mul_iff_left₀ hQp).mp ((mul_le_mul_iff_right₀ hU).mp hfinal)
  · refine ⟨(1-β₀)/(2*(2-β₀)),4032,div_pos (by linarith) (by linarith),?_⟩
    intro q hq χ hχprim hχ hχ2 hqbig
    apply quadratic_residue_lower_of_no_root hχ hχ2 hβ₀ hβ₀1
      (by dsimp [β₀]; linarith) hqbig
    intro x hx hz
    apply hex
    cases q with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ q => exact ⟨q,χ,hχprim,hχ,hχ2,x,hx,hz⟩

lemma finite_positive_lower {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i∈S,0<f i) : ∃ c : ℝ, 0<c ∧ ∀ i∈S,c≤f i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | @insert a S ha ih =>
    obtain ⟨c,hc,hcb⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine ⟨min c (f a),lt_min hc (hf a (Finset.mem_insert_self _ _)),?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hcb i hi)

lemma LFunction_one_finite_lower (N : ℕ) :
    ∃ c : ℝ, 0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      q≤N → χ≠1 → c≤‖χ.LFunction 1‖ := by
  classical
  induction N with
  | zero => exact ⟨1,zero_lt_one,fun q _ χ hq _ => (NeZero.ne q (Nat.eq_zero_of_le_zero hq)).elim⟩
  | succ N ih =>
    obtain ⟨c,hc,hcb⟩ := ih
    obtain ⟨d,hd,hdb⟩ := finite_positive_lower
      ((Finset.univ : Finset (DirichletCharacter ℂ (N+1))).filter (·≠1))
      (fun χ => ‖χ.LFunction 1‖) (fun χ hχ =>
        norm_pos_iff.mpr (DirichletCharacter.LFunction_apply_one_ne_zero (Finset.mem_filter.mp hχ).2))
    refine ⟨min c d,lt_min hc hd,?_⟩
    intro q _ χ hq hχ
    rcases Nat.le_succ_iff_eq_or_le.mp hq with rfl|hq
    · exact (min_le_right _ _).trans (hdb χ (by simp [hχ]))
    · exact (min_le_left _ _).trans (hcb q χ hq hχ)

theorem quadratic_siegel {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ c : ℝ, 0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ≠1 → χ^2=1 → c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖ := by
  obtain ⟨c,Q₀,hc,hcb⟩ := quadratic_siegel_eventual hε hε1
  obtain ⟨d,hd,hdb⟩ := LFunction_one_finite_lower ⌈Q₀⌉₊
  refine ⟨min c d,lt_min hc hd,?_⟩
  intro q _ χ hχp hχ hχ2
  by_cases hq : Q₀≤(q:ℝ)+1
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (by positivity) _)).trans
      (hcb q χ hχp hχ hχ2 hq)
  · have hqn : q≤⌈Q₀⌉₊ := by
      have := Nat.le_ceil Q₀
      have : (q:ℝ)≤(⌈Q₀⌉₊:ℝ) := by linarith
      exact_mod_cast this
    have hp : ((q:ℝ)+1)^(-ε)≤1 := Real.rpow_le_one_of_one_le_of_nonpos (by have := Nat.cast_nonneg (α:=ℝ) q; linarith) (by linarith)
    exact (mul_le_of_le_one_right (le_of_lt (lt_min hc hd)) hp).trans
      ((min_le_right _ _).trans (hdb q χ hqn hχ))

end LargePrimeGaps

end OAI

namespace OAI

namespace LargePrimeGaps

section

open Complex Filter Topology Set MeasureTheory Finset

lemma periodic_sum_norm_le_mul {f : ℕ → ℂ} {q : ℕ} {D : ℝ} (hq : 0<q) (hD : 0≤D)
    (hp : ∀ n,f (q+n)=f n) (hz : ∑ n∈range q,f n=0)
    (hb : ∀ n,‖f n‖≤D) (N : ℕ) : ‖∑ n∈range N,f n‖≤q*D := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hN : N<q
    · calc
        _ ≤ ∑ n∈range N,‖f n‖ := norm_sum_le _ _
        _ ≤ ∑ _n∈range N,D := sum_le_sum (fun n _ => hb n)
        _ = N*D := by simp
        _ ≤ q*D := mul_le_mul_of_nonneg_right (by exact_mod_cast hN.le) hD
    · have he : q+(N-q)=N := Nat.add_sub_of_le (not_lt.mp hN)
      rw [←he,sum_range_add,hz,zero_add]
      simp_rw [hp]
      exact ih _ (Nat.sub_lt (lt_of_lt_of_le hq (not_lt.mp hN)) hq)

noncomputable def characterMean {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  (∑ n∈range q,χ (n : ZMod q))/(q:ℂ)

lemma zz1f {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ‖characterMean χ‖≤1 := by
  rw [characterMean,norm_div,Complex.norm_natCast]
  apply (div_le_one (by exact_mod_cast NeZero.pos q : (0:ℝ)<q)).mpr
  calc
    _ ≤ ∑ n∈range q,‖χ (n : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ _n∈range q,(1:ℝ) := sum_le_sum (fun n _ => χ.norm_le_one _)
    _ = q := by simp

lemma characterMean_eq_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ≠1) :
    characterMean χ=0 := by simp [characterMean,char_sum_range_zero hχ]

lemma zz0u {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {t : ℝ} (ht : 1≤t) :
    ‖seriesDiscrepancy (positiveCoefficients (fun n => χ (n : ZMod q))) (characterMean χ) t‖≤2*q+3 := by
  let c := characterMean χ
  have hc : ‖c‖≤1 := zz1f χ
  have hb (n : ℕ) : ‖χ (n : ZMod q)-c‖≤2 := (norm_sub_le _ _).trans (by linarith [χ.norm_le_one (n : ZMod q)])
  have hz : ∑ n∈range q,(χ (n : ZMod q)-c)=0 := by
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    dsimp [c,characterMean]
    have hq : (q:ℂ)≠0 := by exact_mod_cast NeZero.ne q
    field_simp
    ring
  have hr := periodic_sum_norm_le_mul (NeZero.pos q) (by norm_num : (0:ℝ)≤2)
    (f:=fun n => χ (n : ZMod q)-c) (by intro n; simp) hz hb (⌊t⌋₊+1)
  have he : ∑ n∈range (⌊t⌋₊+1),(χ (n : ZMod q)-c) =
      χ (0 : ZMod q)-c+ ∑ n∈Icc 1 ⌊t⌋₊,(χ (n : ZMod q)-c) := by
    rw [Nat.range_succ_eq_Icc_zero,←Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le ⌊t⌋₊)]
    simp
    ring
  have ht0 : 0≤t := by linarith
  have hfloor : ‖(⌊t⌋₊:ℂ)-(t:ℂ)‖≤1 := by
    rw [←Complex.ofReal_natCast,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le ht0))]
    have := Nat.lt_floor_add_one t
    linarith
  have heq : seriesDiscrepancy (positiveCoefficients (fun n => χ (n : ZMod q))) c t =
      (∑ n∈range (⌊t⌋₊+1),(χ (n : ZMod q)-c))-(χ 0-c)+c*((⌊t⌋₊:ℂ)-(t:ℂ)) := by
    rw [he]
    simp only [seriesDiscrepancy,zz0w,sum_sub_distrib,sum_const,Nat.card_Icc,
      Nat.add_sub_cancel,nsmul_eq_mul]
    ring
  rw [heq]
  calc
    _ ≤ ‖∑ n∈range (⌊t⌋₊+1),(χ (n : ZMod q)-c)‖+‖χ 0-c‖+‖c*((⌊t⌋₊:ℂ)-(t:ℂ))‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (q:ℝ)*2+2+1 := by
      gcongr
      · simpa using hb 0
      · rw [norm_mul]; exact (mul_le_mul hc hfloor (norm_nonneg _) zero_le_one).trans_eq (by ring)
    _ = _ := by ring

lemma zz1l {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) :
    χ.LFunction s = regularSeries (positiveCoefficients (fun n => χ (n : ZMod q))) (characterMean χ) s+
      characterMean χ/(s-1) := by
  rw [zz0l (zz00 (fun n => χ.norm_le_one _))
    (by positivity : (0:ℝ)≤2*q+3) (fun t ht => zz0u χ ht.le) hs,
    sub_add_cancel,zz0m,←χ.LFunction_eq_LSeries hs]

lemma zz0s {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1/2) :
    ∃ K : ℝ,0<K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),χ≠1 →
      ∀ s : ℂ,1-ε/2 ≤ s.re → ‖deriv χ.LFunction s‖≤K*((q+2)*(‖s‖+2))^(2*ε) := by
  obtain ⟨K,hK,h⟩ := zz0n hε hε1
  refine ⟨K,hK,?_⟩
  intro q _ χ hχ s hs
  have he : regularSeries (positiveCoefficients (fun n => χ (n : ZMod q))) 0 =ᶠ[𝓝 s] χ.LFunction := by
    filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds (by linarith : 0<s.re))] with z hz
    exact zz09 hχ hz
  rw [←he.deriv_eq]
  have hb := h _ 0 (q+1) (zz0c _) (zz00 (fun n => χ.norm_le_one _))
    (by simp) (by positivity) (fun t _ => zz05 hχ t) s hs
  convert hb using 1
  congr 3
  ring

noncomputable def characterRegular {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ → ℂ :=
  regularSeries (positiveCoefficients (fun n => χ (n : ZMod q))) (characterMean χ)

lemma zz1e {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1/2) :
    ∃ K : ℝ,1≤K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ),
      (∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
        ‖characterRegular χ s‖≤K*((q+2)*(|t|+2))^(2*ε)) ∧
      (χ≠1 → ∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
        ‖deriv χ.LFunction s‖≤K*((q+2)*(|t|+2))^(2*ε)) := by
  obtain ⟨K₀,hK₀,h₀⟩ := zz0b hε hε1
  obtain ⟨K₁,hK₁,h₁⟩ := zz0s hε hε1
  let K := 1+K₀*8^(2*ε)+K₁*4^(2*ε)
  have hp₀ : 0≤K₀*8^(2*ε) := by positivity
  have hp₁ : 0≤K₁*4^(2*ε) := by positivity
  have hK : 1≤K := by dsimp [K]; linarith
  refine ⟨K,hK,?_⟩
  intro q _ χ t
  have hq : (0:ℝ)≤q := Nat.cast_nonneg q
  have ht : 0≤|t| := abs_nonneg t
  have hp : 0≤((q:ℝ)+2)*(|t|+2) := by positivity
  have he : 0≤2*ε := by positivity
  constructor
  · intro s hs hn
    have hb := h₀ _ (characterMean χ) (2*q+3) (zz0c _)
      (zz00 (fun n => χ.norm_le_one _)) (zz1f χ)
      (by positivity) (fun t ht => zz0u χ ht) s (by linarith)
    change ‖characterRegular χ s‖≤_ at hb
    have hb' : (2*q+3+1)*(‖s‖+2)≤8*(((q:ℝ)+2)*(|t|+2)) := by
      nlinarith [mul_nonneg (show (0:ℝ)≤2*q+4 by positivity) (sub_nonneg.mpr hn)]
    calc
      _ ≤ K₀*((2*q+3+1)*(‖s‖+2))^(2*ε) := hb
      _ ≤ K₀*(8*(((q:ℝ)+2)*(|t|+2)))^(2*ε) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hb' he) hK₀.le
      _ = (K₀*8^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε) := by rw [Real.mul_rpow (by norm_num) hp]; ring
      _ ≤ _ := by gcongr; dsimp [K]; linarith
  · intro hχ s hs hn
    have hb := h₁ q χ hχ s (by linarith)
    have hb' : (q+2)*(‖s‖+2)≤4*(((q:ℝ)+2)*(|t|+2)) := by
      nlinarith [mul_nonneg (show (0:ℝ)≤q+2 by positivity) (sub_nonneg.mpr hn)]
    calc
      _ ≤ K₁*((q+2)*(‖s‖+2))^(2*ε) := hb
      _ ≤ K₁*(4*(((q:ℝ)+2)*(|t|+2)))^(2*ε) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hb' he) hK₁.le
      _ = (K₁*4^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε) := by rw [Real.mul_rpow (by norm_num) hp]; ring
      _ ≤ _ := by gcongr; dsimp [K]; linarith

lemma zz1d {f : ℂ → ℂ} {t D : ℝ} (hf : Differentiable ℂ f)
    (hb : ∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv f s‖≤D)
    {z w : ℂ} (hz : 1 ≤ z.re) (hw : 1 ≤ w.re)
    (hzn : ‖z‖+2≤4*(|t|+2)) (hwn : ‖w‖+2≤4*(|t|+2)) :
    ‖f z-f w‖≤D*‖z-w‖ := by
  let S := {s : ℂ | 1 ≤ s.re} ∩ Metric.closedBall 0 (4*(|t|+2)-2)
  have hS : Convex ℝ S := (convex_halfSpace_re_ge 1).inter (convex_closedBall 0 _)
  apply Convex.norm_image_sub_le_of_norm_deriv_le (s:=S) (fun z _ => hf z) ?_ hS
      ⟨hw,by simp [Metric.mem_closedBall,dist_zero_right]; linarith⟩
      ⟨hz,by simp [Metric.mem_closedBall,dist_zero_right]; linarith⟩
  intro s hs
  exact hb s hs.1 (by have := hs.2; simp only [Metric.mem_closedBall,dist_zero_right] at this; linarith)

end

lemma three_four_one_lower {a D E : ℝ} (ha : 0≤a) (hD : 1≤D) (hE : 1≤E)
    (h : ∀ δ : ℝ,0<δ → δ≤1 → 1≤(2*D/δ)^3*(a+D*δ)^4*E) :
    1/(256*D^6*E)≤a := by
  have hD0 : 0<D := by linarith
  have hE0 : 0<E := by linarith
  let δ := 1/(256*D^7*E)
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hδ1 : δ≤1 := by
    have hp : (1:ℝ)≤D^7 := one_le_pow₀ hD
    have hp' : (1:ℝ)≤D^7*E := one_le_mul_of_one_le_of_one_le hp hE
    dsimp [δ]
    apply (div_le_one (by positivity)).mpr
    linarith
  have he : 1/(256*D^6*E)=D*δ := by dsimp [δ]; field_simp
  rw [he]
  by_contra! han
  have hb : a+D*δ≤2*D*δ := by linarith
  have hh := h δ hδ hδ1
  have hu : (2*D/δ)^3*(a+D*δ)^4*E≤(2*D/δ)^3*(2*D*δ)^4*E := by gcongr
  have hv : (2*D/δ)^3*(2*D*δ)^4*E=1/2 := by dsimp [δ]; field_simp; norm_num
  rw [hv] at hu
  linarith

open Complex Filter Topology Finset

lemma zz03 {δ t u : ℝ} (hδ : 0≤δ) (hδ1 : δ≤1) (hu : |u|≤2*|t|) :
    ‖(1:ℂ)+δ+I*u‖+2≤4*(|t|+2) := by
  have h := Complex.norm_le_abs_re_add_abs_im ((1:ℂ)+δ+I*u)
  simp only [Complex.add_re,Complex.one_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
    Complex.I_im,Complex.ofReal_im,mul_zero,zero_mul,sub_self,add_zero,Complex.add_im,
    Complex.one_im,Complex.mul_im,one_mul,zero_add] at h
  rw [abs_of_nonneg (by linarith : (0:ℝ)≤1+δ)] at h
  linarith [abs_nonneg t]

lemma zz01 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) :
    ‖χ.LFunction s‖≤‖characterRegular χ s‖+1/‖s-1‖ := by
  rw [zz1l χ hs]
  apply (norm_add_le _ _).trans
  dsimp [characterRegular]
  apply add_le_add le_rfl
  rw [norm_div]
  exact div_le_div_of_nonneg_right (zz1f χ) (norm_nonneg _)

lemma characterRegular_eq_nonprincipal {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ≠1) {s : ℂ} (hs : 0<s.re) : characterRegular χ s=χ.LFunction s := by
  rw [characterRegular,characterMean_eq_zero hχ,zz09 hχ hs]

lemma nonprincipal_line_lower_aux {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ≠1) {t c K P : ℝ} (hc : 0<c) (_hc1 : c≤1) (hK : 1≤K) (hP : 1≤P)
    (hr : ∀ ψ : DirichletCharacter ℂ q,∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
      ‖characterRegular ψ s‖≤K*P)
    (hd : ∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv χ.LFunction s‖≤K*P)
    (hsi : χ^2=1 → c/P≤‖χ.LFunction 1‖) :
    min (c/2) (1/(256*K^6*(K+K/c)))/P^8≤‖χ.LFunction (1+I*t)‖ := by
  have hK0 : 0<K := by linarith
  have hP0 : 0<P := by linarith
  have hhc : 0<K+K/c := by positivity
  have hKP : 1≤K*P := one_le_mul_of_one_le_of_one_le hK hP
  have hn0 : ‖(1:ℂ)+I*t‖+2≤4*(|t|+2) := by
    simpa using zz03 (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
  have hn1 : ‖(1:ℂ)‖+2≤4*(|t|+2) := by norm_num; linarith [abs_nonneg t]
  by_cases hsmall : χ^2=1 ∧ |t|≤c/(2*K*P^2)
  · have hdiff := zz1d (DirichletCharacter.differentiable_LFunction hχ) hd
      (z:=1) (w:=1+I*t) (by simp) (by simp) hn1 hn0
    have hnorm : ‖(1:ℂ)-(1+I*t)‖=|t| := by
      rw [show (1:ℂ)-(1+I*t)=-(I*t) by ring,norm_neg,norm_mul,Complex.norm_I,one_mul,
        Complex.norm_real,Real.norm_eq_abs]
    rw [hnorm] at hdiff
    have hdiff' : ‖χ.LFunction 1-χ.LFunction (1+I*t)‖≤c/(2*P) := by
      calc
        _ ≤ K*P*|t| := hdiff
        _ ≤ K*P*(c/(2*K*P^2)) := mul_le_mul_of_nonneg_left hsmall.2 (by positivity)
        _ = _ := by field_simp
    have hval : c/(2*P)≤‖χ.LFunction (1+I*t)‖ := by
      have htri := norm_add_le (χ.LFunction 1-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
      rw [sub_add_cancel] at htri
      have he : c/P=2*(c/(2*P)) := by ring
      have hsi' := hsi hsmall.1
      rw [he] at hsi'
      linarith
    have hP8 : P≤P^8 := by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤8 by norm_num)
    calc
      _ ≤ (c/2)/P^8 := div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ (c/2)/P := div_le_div_of_nonneg_left (by positivity) hP0 hP8
      _ = c/(2*P) := by ring
      _ ≤ _ := hval
  · have hLo : 1/(256*(K*P)^6*((K+K/c)*P^2))≤‖χ.LFunction (1+I*t)‖ := by
      apply three_four_one_lower (norm_nonneg _) hKP
        (one_le_mul_of_one_le_of_one_le (by linarith [div_pos hK0 hc]) (one_le_pow₀ hP))
      intro δ hδ hδ1
      have hrδ : ((1:ℂ)+δ+I*t).re=1+δ := by simp
      have hrδ2 : ((1:ℂ)+δ+2*I*t).re=1+δ := by simp
      have hnδ := zz03 hδ.le hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
      have hnδ2 : ‖(1:ℂ)+δ+2*I*t‖+2≤4*(|t|+2) := by
        simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using
          zz03 hδ.le hδ1 (t:=t) (u:=2*t) (by rw [abs_mul]; norm_num)
      have hL0 : ‖DirichletCharacter.LFunctionTrivChar q (1+δ)‖≤2*(K*P)/δ := by
        have hn : ‖(1:ℂ)+δ‖+2≤4*(|t|+2) := by
          simpa using zz03 hδ.le hδ1 (t:=t) (u:=0) (by simp)
        have hreg := hr (1:DirichletCharacter ℂ q) (1+δ) (by simp; linarith) hn
        have hp := zz01 (1:DirichletCharacter ℂ q)
          (s:=1+δ) (by simp; linarith)
        have hden : ‖(1:ℂ)+δ-1‖=δ := by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
        rw [hden] at hp
        change ‖DirichletCharacter.LFunction (1:DirichletCharacter ℂ q) (1+δ)‖≤_
        apply (hp.trans (add_le_add hreg le_rfl)).trans
        apply (le_div_iff₀ hδ).mpr
        have hd : (K*P)*δ≤K*P := mul_le_of_le_one_right (by positivity) hδ1
        field_simp
        nlinarith
      have hLχ : ‖χ.LFunction (1+δ+I*t)‖≤‖χ.LFunction (1+I*t)‖+(K*P)*δ := by
        have hl := zz1d (DirichletCharacter.differentiable_LFunction hχ) hd
          (z:=1+δ+I*t) (w:=1+I*t) (by simp; linarith) (by simp) hnδ hn0
        have hden : ‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ := by
          rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
        rw [hden] at hl
        have ht := norm_add_le (χ.LFunction (1+δ+I*t)-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
        rw [sub_add_cancel] at ht
        linarith
      have hL2 : ‖(χ^2).LFunction (1+δ+2*I*t)‖≤(K+K/c)*P^2 := by
        by_cases hχ2 : χ^2=1
        · have ht : c/(2*K*P^2)< |t| := lt_of_not_ge (fun ht => hsmall ⟨hχ2,ht⟩)
          have ht0 : 0< |t| := (by positivity : 0<c/(2*K*P^2)).trans ht
          have hp := zz01 (χ^2) (s:=1+δ+2*I*t) (by rw [hrδ2]; linarith)
          have hn : 2*|t|≤‖(1:ℂ)+δ+2*I*t-1‖ := by
            have h := Complex.abs_im_le_norm ((1:ℂ)+δ+2*I*t-1)
            simpa [abs_mul] using h
          have hfrac : 1/‖(1:ℂ)+δ+2*I*t-1‖≤K*P^2/c := by
            apply (div_le_div_of_nonneg_left zero_le_one (by positivity : 0<2*|t|) hn).trans
            apply (div_le_iff₀ (by positivity : 0<2*|t|)).mpr
            have ht' := (div_lt_iff₀ (by positivity : 0<2*K*P^2)).mp ht
            rw [div_mul_eq_mul_div]
            apply (le_div_iff₀ hc).mpr
            nlinarith
          have hreg := hr (χ^2) (1+δ+2*I*t) (by rw [hrδ2]; linarith) hnδ2
          have hP2 : P≤P^2 := by nlinarith
          have h := hp.trans (add_le_add hreg hfrac)
          apply h.trans
          calc
            K*P+K*P^2/c ≤ K*P^2+K*P^2/c := add_le_add (mul_le_mul_of_nonneg_left hP2 hK0.le) le_rfl
            _ = _ := by ring
        · have hreg := hr (χ^2) (1+δ+2*I*t) (by rw [hrδ2]; linarith) hnδ2
          rw [characterRegular_eq_nonprincipal hχ2 (by rw [hrδ2]; linarith)] at hreg
          have hP2 : P≤P^2 := by nlinarith
          exact hreg.trans (by nlinarith [mul_le_mul_of_nonneg_left hP2 hK0.le,div_pos hK0 hc])
      have hprod := χ.norm_LFunction_product_ge_one hδ t
      simp only [norm_mul,norm_pow] at hprod
      exact hprod.trans (by gcongr)
    calc
      _ ≤ (1/(256*K^6*(K+K/c)))/P^8 := div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = 1/(256*(K*P)^6*((K+K/c)*P^2)) := by field_simp
      _ ≤ _ := hLo

lemma nonprincipal_line_lower {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ c : ℝ,0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ≠1 → ∀ t : ℝ,
        c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (1+I*t)‖ := by
  obtain ⟨K,hK,hgrowth⟩ := zz1e (by linarith : 0<ε/16) (by linarith : ε/16≤1/2)
  obtain ⟨c₀,hc₀,hsiegel⟩ := quadratic_siegel (by linarith : 0<ε/8) (by linarith : ε/8≤1)
  let c := min c₀ 1
  have hc : 0<c := lt_min hc₀ zero_lt_one
  have hc1 : c≤1 := min_le_right _ _
  let d := min (c/2) (1/(256*K^6*(K+K/c)))
  have hK0 : 0<K := by linarith
  have hd : 0<d := by dsimp [d]; positivity
  refine ⟨d,hd,?_⟩
  intro q _ χ hχp hχ t
  let X : ℝ := ((q:ℝ)+2)*(|t|+2)
  let P : ℝ := X^(ε/8)
  have hX : 1≤X := by dsimp [X]; nlinarith [Nat.cast_nonneg (α:=ℝ) q,abs_nonneg t]
  have hX0 : 0<X := by linarith
  have hP : 1≤P := Real.one_le_rpow hX (by positivity)
  have he : 2*(ε/16)=ε/8 := by ring
  have hsi : χ^2=1 → c/P≤‖χ.LFunction 1‖ := by
    intro hχ2
    have hq : (q:ℝ)+1≤X := by dsimp [X]; nlinarith [Nat.cast_nonneg (α:=ℝ) q,abs_nonneg t]
    calc
      c/P = c*X^(-(ε/8)) := by rw [Real.rpow_neg hX0.le]; rfl
      _ ≤ c₀*((q:ℝ)+1)^(-(ε/8)) := by
        apply mul_le_mul (min_le_left _ _) (Real.rpow_le_rpow_of_nonpos (by positivity) hq (by linarith))
          (Real.rpow_nonneg hX0.le _) hc₀.le
      _ ≤ _ := hsiegel q χ hχp hχ hχ2
  have hh := nonprincipal_line_lower_aux hχ hc hc1 hK hP
    (fun ψ s hs hn => by simpa only [he] using (hgrowth q ψ t).1 s hs hn)
    (fun s hs hn => by simpa only [he] using (hgrowth q χ t).2 hχ s hs hn) hsi
  have hP8 : P^8=X^ε := by
    dsimp [P]
    rw [←Real.rpow_mul_natCast hX0.le]
    congr 1
    norm_num
  change d/P^8≤_ at hh
  rw [hP8] at hh
  change d*X^(-ε)≤_
  simpa only [Real.rpow_neg hX0.le,div_eq_mul_inv] using hh

lemma character_interior_lower {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {t K P δ : ℝ} (hK : 1≤K) (hP : 1≤P) (hδ : 0<δ) (hδ1 : δ≤1)
    (hr : ∀ ψ : DirichletCharacter ℂ q,∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
      ‖characterRegular ψ s‖≤K*P) :
    δ/(2*K*P)≤‖χ.LFunction (1+δ+I*t)‖ := by
  have hKP : 1≤K*P := one_le_mul_of_one_le_of_one_le hK hP
  have hKP0 : 0<K*P := by linarith
  have hb (ψ : DirichletCharacter ℂ q) (u : ℝ) (hu : |u|≤2*|t|) :
      ‖ψ.LFunction (1+δ+I*u)‖≤2*K*P/δ := by
    have hp := zz01 ψ (s:=1+δ+I*u) (by simp; linarith)
    have hn : δ≤‖(1:ℂ)+δ+I*u-1‖ := by
      simpa using Complex.re_le_norm ((1:ℂ)+δ+I*u-1)
    have hreg := hr ψ (1+δ+I*u) (by simp; linarith) (zz03 hδ.le hδ1 hu)
    have hfrac := div_le_div_of_nonneg_left zero_le_one hδ hn
    apply (hp.trans (add_le_add hreg hfrac)).trans
    apply (le_div_iff₀ hδ).mpr
    have hd := mul_le_of_le_one_right hKP0.le hδ1
    have he : (K*P+1/δ)*δ=K*P*δ+1 := by field_simp
    rw [he]
    nlinarith
  have h0 : ‖DirichletCharacter.LFunctionTrivChar q (1+δ)‖≤2*K*P/δ := by
    simpa using hb (1:DirichletCharacter ℂ q) 0 (by simp)
  have h2 : ‖(χ^2).LFunction (1+δ+2*I*t)‖≤2*K*P/δ := by
    simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using hb (χ^2) (2*t) (by rw [abs_mul]; norm_num)
  have hh := χ.norm_LFunction_product_ge_one hδ t
  simp only [norm_mul,norm_pow] at hh
  have hu : 1≤(2*K*P/δ)^3*‖χ.LFunction (1+δ+I*t)‖^4*(2*K*P/δ) := hh.trans (by gcongr)
  have hp : (1:ℝ)^4≤((2*K*P/δ)*‖χ.LFunction (1+δ+I*t)‖)^4 := by convert hu using 1 <;> ring
  have hv := le_of_pow_le_pow_left₀ (by norm_num : (4:ℕ)≠0) (by positivity) hp
  apply (div_le_iff₀ (by positivity : 0<2*K*P)).mpr
  have he : (2*K*P/δ)*‖χ.LFunction (1+δ+I*t)‖=(‖χ.LFunction (1+δ+I*t)‖*(2*K*P))/δ := by ring
  rw [he] at hv
  simpa only [one_mul] using (le_div_iff₀ hδ).mp hv

lemma nonprincipal_strip_lower_aux {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ≠1) {t c K P δ : ℝ} (hc : 0<c) (hK : 1≤K) (hP : 1≤P)
    (hδ : 0≤δ) (hδ1 : δ≤1)
    (hr : ∀ ψ : DirichletCharacter ℂ q,∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
      ‖characterRegular ψ s‖≤K*P)
    (hd : ∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv χ.LFunction s‖≤K*P)
    (hl : c/P≤‖χ.LFunction (1+I*t)‖) :
    (c/(4*K^2))/P^3≤‖χ.LFunction (1+δ+I*t)‖ := by
  have hK0 : 0<K := by linarith
  have hP0 : 0<P := by linarith
  by_cases hnear : δ≤c/(2*K*P^2)
  · have hn0 : ‖(1:ℂ)+I*t‖+2≤4*(|t|+2) := by
      simpa using zz03 (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
    have hnδ := zz03 hδ hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
    have hdif := zz1d (DirichletCharacter.differentiable_LFunction hχ) hd
      (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp; linarith) hn0 hnδ
    have hnorm : ‖(1:ℂ)+I*t-(1+δ+I*t)‖=δ := by
      rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hδ]
    rw [hnorm] at hdif
    have hdb : ‖χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)‖≤c/(2*P) := by
      apply hdif.trans
      calc
        K*P*δ ≤ K*P*(c/(2*K*P^2)) := mul_le_mul_of_nonneg_left hnear (by positivity)
        _ = _ := by field_simp
    have htri := norm_add_le (χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)) (χ.LFunction (1+δ+I*t))
    rw [sub_add_cancel] at htri
    have hva : c/(2*P)≤‖χ.LFunction (1+δ+I*t)‖ := by
      have he : c/P=2*(c/(2*P)) := by ring
      rw [he] at hl
      linarith
    apply le_trans ?_ hva
    rw [div_div]
    apply div_le_div_of_nonneg_left hc.le (by positivity)
    have hP3 : P≤P^3 := by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤3 by norm_num)
    have hK2 : 1≤K^2 := one_le_pow₀ hK
    nlinarith [mul_le_mul_of_nonneg_left hP3 (show (0:ℝ)≤4*K^2 by positivity)]
  · have hδ0 : 0<δ := (by positivity : 0<c/(2*K*P^2)).trans (lt_of_not_ge hnear)
    apply le_trans ?_ (character_interior_lower χ hK hP hδ0 hδ1 hr)
    calc
      (c/(4*K^2))/P^3 = (c/(2*K*P^2))/(2*K*P) := by field_simp; norm_num
      _ ≤ δ/(2*K*P) := div_le_div_of_nonneg_right (le_of_not_ge hnear) (by positivity)

lemma nonprincipal_strip_lower {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ c : ℝ,0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ≠1 → ∀ σ t : ℝ, 1≤σ → σ≤2 →
        c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (σ+I*t)‖ := by
  obtain ⟨K,hK,hg⟩ := zz1e (by linarith : 0<ε/6) (by linarith : ε/6≤1/2)
  obtain ⟨c,hc,hl⟩ := nonprincipal_line_lower (by linarith : 0<ε/3) (by linarith : ε/3≤1)
  have hK0 : 0<K := by linarith
  refine ⟨c/(4*K^2),by positivity,?_⟩
  intro q _ χ hχp hχ σ t hσ hσ2
  let X : ℝ := ((q:ℝ)+2)*(|t|+2)
  let P : ℝ := X^(ε/3)
  have hX : 1≤X := by dsimp [X]; nlinarith [Nat.cast_nonneg (α:=ℝ) q,abs_nonneg t]
  have hX0 : 0<X := by linarith
  have hP : 1≤P := Real.one_le_rpow hX (by positivity)
  have he : 2*(ε/6)=ε/3 := by ring
  have hl' : c/P≤‖χ.LFunction (1+I*t)‖ := by
    have hh := hl q χ hχp hχ t
    change c*X^(-(ε/3))≤_ at hh
    change c/X^(ε/3)≤_
    simpa only [Real.rpow_neg hX0.le,div_eq_mul_inv] using hh
  have hb := nonprincipal_strip_lower_aux hχ hc hK hP (δ:=σ-1) (by linarith) (by linarith)
    (fun ψ s hs hn => by simpa only [he] using (hg q ψ t).1 s hs hn)
    (fun s hs hn => by simpa only [he] using (hg q χ t).2 hχ s hs hn) hl'
  have hP3 : P^3=X^ε := by dsimp [P]; rw [←Real.rpow_mul_natCast hX0.le]; congr 1; norm_num
  rw [hP3] at hb
  have hs : (1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t := by push_cast; ring
  rw [hs] at hb
  change (c/(4*K^2))*X^(-ε)≤_
  simpa only [Real.rpow_neg hX0.le,div_eq_mul_inv] using hb

end LargePrimeGaps

end OAI

namespace OAI

namespace LargePrimeGaps

open Complex Filter Topology

lemma zetaRegular_bounds {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/2) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ s : ℂ, 1-ε/2 ≤ s.re →
      ‖zetaRegular s‖ ≤ K*(‖s‖+2)^(2*ε) ∧
      ‖deriv zetaRegular s‖ ≤ K*(‖s‖+2)^(2*ε) := by
  obtain ⟨K₀,hK₀,h₀⟩ := zz0b hε hε1
  obtain ⟨K₁,hK₁,h₁⟩ := zz0n hε hε1
  let K := 1+(K₀+K₁)*2^(2*ε)
  have hK : 1 ≤ K := by dsimp [K]; linarith [show 0 < (K₀+K₁)*2^(2*ε) by positivity]
  refine ⟨K,hK,?_⟩
  intro s hs
  have hb₀ := h₀ _ 1 1 (zz0c _) (zz00 (by simp))
    (by simp) zero_le_one (fun t ht => zz0a ht) s (by linarith)
  have hb₁ := h₁ _ 1 1 (zz0c _) (zz00 (by simp))
    (by simp) zero_le_one (fun t ht => zz0a ht) s hs
  change ‖zetaRegular s‖ ≤ _ at hb₀
  change ‖deriv zetaRegular s‖ ≤ _ at hb₁
  norm_num only [one_add_one_eq_two] at hb₀ hb₁
  rw [Real.mul_rpow (by norm_num) (by positivity)] at hb₀ hb₁
  constructor
  · apply hb₀.trans
    have hc : K₀*2^(2*ε) ≤ K := by dsimp [K]; nlinarith [Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) (2*ε)]
    calc
      _ = (K₀*2^(2*ε))*(‖s‖+2)^(2*ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
  · apply hb₁.trans
    have hc : K₁*2^(2*ε) ≤ K := by dsimp [K]; nlinarith [Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) (2*ε)]
    calc
      _ = (K₁*2^(2*ε))*(‖s‖+2)^(2*ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)

lemma zeta_deriv_eq_regular {s : ℂ} (hs : 0 < s.re) (hs1 : s≠1) :
    deriv riemannZeta s = deriv zetaRegular s-1/(s-1)^2 := by
  have he : riemannZeta =ᶠ[𝓝 s] fun z => zetaRegular z+1/(z-1) := by
    filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds hs),
      eventually_ne_nhds hs1] with z hz hz1
    rw [zetaRegular_eq hz hz1,sub_add_cancel]
  rw [he.deriv_eq]
  have hd := (hasDerivAt_const s (1:ℂ)).div ((hasDerivAt_id s).sub_const 1) (sub_ne_zero.mpr hs1)
  have hh := (zz0e hs).hasDerivAt.add hd
  simpa only [Pi.add_def, Pi.div_def, id_eq, zero_mul, one_mul, zero_sub, neg_div, sub_eq_add_neg, zero_add] using hh.deriv

lemma zz1c {f : ℂ → ℂ} {t D : ℝ}
    (hf : ∀ s : ℂ, 1 ≤ s.re → s.im=t → DifferentiableAt ℂ f s)
    (hb : ∀ s : ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) → ‖deriv f s‖ ≤ D)
    {z w : ℂ} (hz : 1 ≤ z.re) (hw : 1 ≤ w.re) (hzt : z.im=t) (hwt : w.im=t)
    (hzn : ‖z‖+2 ≤ 4*(|t|+2)) (hwn : ‖w‖+2 ≤ 4*(|t|+2)) :
    ‖f z-f w‖ ≤ D*‖z-w‖ := by
  let S := ({s : ℂ | 1 ≤ s.re} ∩ {s : ℂ | s.im=t}) ∩ Metric.closedBall 0 (4*(|t|+2)-2)
  have hi : Convex ℝ {s : ℂ | s.im=t} := convex_hyperplane (.mk Complex.add_im Complex.smul_im) t
  have hS : Convex ℝ S := ((convex_halfSpace_re_ge 1).inter hi).inter (convex_closedBall 0 _)
  apply Convex.norm_image_sub_le_of_norm_deriv_le (s:=S) (fun z hz => hf z hz.1.1 hz.1.2) ?_ hS
    ⟨⟨hw,hwt⟩,by simp [Metric.mem_closedBall,dist_zero_right]; linarith⟩
    ⟨⟨hz,hzt⟩,by simp [Metric.mem_closedBall,dist_zero_right]; linarith⟩
  intro s hs
  exact hb s hs.1.1 hs.1.2 (by have := hs.2; simp only [Metric.mem_closedBall,dist_zero_right] at this; linarith)

lemma zeta_high_line_bounds {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/2) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ t : ℝ, 1 ≤ |t| →
      (∀ ψ : DirichletCharacter ℂ 1, ∀ s : ℂ, 1 ≤ s.re → ‖s‖+2 ≤ 4*(|t|+2) →
        ‖characterRegular ψ s‖ ≤ K*(|t|+2)^(2*ε)) ∧
      (∀ s : ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) →
        ‖deriv riemannZeta s‖ ≤ K*(|t|+2)^(2*ε)) := by
  obtain ⟨K₀,hK₀,h₀⟩ := zz1e hε hε1
  obtain ⟨K₁,hK₁,h₁⟩ := zetaRegular_bounds hε hε1
  let K := K₀*3^(2*ε)+K₁*4^(2*ε)+1
  have hK₀' : 0 < K₀ := by linarith
  have hK₁' : 0 < K₁ := by linarith
  have hK : 1 ≤ K := by dsimp [K]; linarith [show 0 < K₀*3^(2*ε) by positivity, show 0 < K₁*4^(2*ε) by positivity]
  refine ⟨K,hK,?_⟩
  intro t ht
  have hP : 1 ≤ (|t|+2)^(2*ε) := Real.one_le_rpow (by linarith [abs_nonneg t]) (by positivity)
  constructor
  · intro ψ s hs hn
    have hb := (h₀ 1 ψ t).1 s hs hn
    norm_num only [Nat.cast_one,show (1:ℝ)+2=3 by norm_num] at hb
    rw [Real.mul_rpow (by norm_num) (by positivity)] at hb
    apply hb.trans
    have hc : K₀*3^(2*ε) ≤ K := by dsimp [K]; linarith [show 0 < K₁*4^(2*ε) by positivity]
    convert mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (|t|+2)^(2*ε)) using 1
    ring
  · intro s hs him hn
    have hs1 : s≠1 := by intro h; simp [h] at him; rw [←him] at ht; norm_num at ht
    have hd := (h₁ s (by linarith)).2
    have hden : 1 ≤ ‖s-1‖ := by
      have h := Complex.abs_im_le_norm (s-1)
      simp only [Complex.sub_im,Complex.one_im,sub_zero,him] at h
      exact ht.trans h
    have hfrac : ‖(1:ℂ)/(s-1)^2‖ ≤ 1 := by
      simp only [norm_div,norm_one,norm_pow]
      exact div_le_one_of_le₀ (one_le_pow₀ hden) (by positivity)
    rw [zeta_deriv_eq_regular (by linarith) hs1]
    apply (norm_sub_le _ _).trans
    have hnorm := Real.rpow_le_rpow (by positivity : 0 ≤ ‖s‖+2) hn (by positivity : 0 ≤ 2*ε)
    rw [Real.mul_rpow (by norm_num) (by positivity)] at hnorm
    have hc : K₁*4^(2*ε)+1 ≤ K := by dsimp [K]; linarith [show 0 < K₀*3^(2*ε) by positivity]
    calc
      _ ≤ K₁*(‖s‖+2)^(2*ε)+1 := add_le_add hd hfrac
      _ ≤ (K₁*4^(2*ε))*(|t|+2)^(2*ε)+(|t|+2)^(2*ε) := by nlinarith
      _ = (K₁*4^(2*ε)+1)*(|t|+2)^(2*ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)

lemma zeta_high_line_lower_aux {t K P : ℝ} (ht : 1 ≤ |t|) (hK : 1 ≤ K) (hP : 1 ≤ P)
    (hr : ∀ ψ : DirichletCharacter ℂ 1, ∀ s : ℂ, 1 ≤ s.re → ‖s‖+2 ≤ 4*(|t|+2) →
      ‖characterRegular ψ s‖ ≤ K*P)
    (hd : ∀ s : ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) → ‖deriv riemannZeta s‖ ≤ K*P) :
    (1/(512*K^7))/P^7 ≤ ‖riemannZeta (1+I*t)‖ := by
  have hK0 : 0 < K := by linarith
  have hP0 : 0 < P := by linarith
  have hKP : 1 ≤ K*P := one_le_mul_of_one_le_of_one_le hK hP
  have hh : 1/(256*(K*P)^6*(2*K*P)) ≤ ‖riemannZeta (1+I*t)‖ := by
    apply three_four_one_lower (norm_nonneg _) hKP (by linarith)
    intro δ hδ hδ1
    have hn0 : ‖(1:ℂ)+I*t‖+2 ≤ 4*(|t|+2) := by
      simpa using zz03 (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
    have hnδ := zz03 hδ.le hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
    have hL0 : ‖DirichletCharacter.LFunctionTrivChar 1 (1+δ)‖ ≤ 2*(K*P)/δ := by
      have hn : ‖(1:ℂ)+δ‖+2 ≤ 4*(|t|+2) := by
        simpa using zz03 hδ.le hδ1 (t:=t) (u:=0) (by simp)
      have hreg := hr 1 (1+δ) (by simp; linarith) hn
      have hp := zz01 (1:DirichletCharacter ℂ 1)
        (s:=1+δ) (by simp; linarith)
      have hden : ‖(1:ℂ)+δ-1‖=δ := by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
      rw [hden] at hp
      change ‖DirichletCharacter.LFunction (1:DirichletCharacter ℂ 1) (1+δ)‖ ≤ _
      apply (hp.trans (add_le_add hreg le_rfl)).trans
      apply (le_div_iff₀ hδ).mpr
      have hd := mul_le_of_le_one_right (by positivity : 0 ≤ K*P) hδ1
      field_simp
      nlinarith
    have hL1 : ‖riemannZeta (1+δ+I*t)‖ ≤ ‖riemannZeta (1+I*t)‖+(K*P)*δ := by
      have hf (s : ℂ) (_hs : 1 ≤ s.re) (him : s.im=t) : DifferentiableAt ℂ riemannZeta s := by
        apply differentiableAt_riemannZeta
        intro hs
        simp [hs] at him
        rw [←him] at ht
        norm_num at ht
      have hl := zz1c hf hd (z:=1+δ+I*t) (w:=1+I*t)
        (by simp; linarith) (by simp) (by simp) (by simp) hnδ hn0
      have hden : ‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ := by
        rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
      rw [hden] at hl
      have hh := norm_add_le (riemannZeta (1+δ+I*t)-riemannZeta (1+I*t)) (riemannZeta (1+I*t))
      rw [sub_add_cancel] at hh
      linarith
    have hL2 : ‖riemannZeta (1+δ+2*I*t)‖ ≤ 2*K*P := by
      have hn : ‖(1:ℂ)+δ+2*I*t‖+2 ≤ 4*(|t|+2) := by
        simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using
          zz03 hδ.le hδ1 (t:=t) (u:=2*t) (by rw [abs_mul]; norm_num)
      have hp := zz01 (1:DirichletCharacter ℂ 1)
        (s:=1+δ+2*I*t) (by simp; linarith)
      rw [DirichletCharacter.LFunction_modOne_eq] at hp
      have hreg := hr 1 (1+δ+2*I*t) (by simp; linarith) hn
      have hden : 1 ≤ ‖(1:ℂ)+δ+2*I*t-1‖ := by
        have hb := Complex.abs_im_le_norm ((1:ℂ)+δ+2*I*t-1)
        simp [abs_mul] at hb
        linarith
      have hfrac : 1/‖(1:ℂ)+δ+2*I*t-1‖ ≤ 1 := div_le_one_of_le₀ hden (norm_nonneg _)
      linarith
    have hprod := (1:DirichletCharacter ℂ 1).norm_LFunction_product_ge_one hδ t
    simp only [one_pow,DirichletCharacter.LFunction_modOne_eq,norm_mul,norm_pow] at hprod
    have hL0' : ‖riemannZeta (1+δ)‖ ≤ 2*(K*P)/δ := by
      simpa only [DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq] using hL0
    exact hprod.trans (by gcongr)
  convert hh using 1
  field_simp
  ring

lemma zeta_high_line_lower {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ |t| →
      c*(|t|+2)^(-ε) ≤ ‖riemannZeta (1+I*t)‖ := by
  obtain ⟨K,hK,hg⟩ := zeta_high_line_bounds (by linarith : 0 < ε/14) (by linarith : ε/14 ≤ 1/2)
  have hK0 : 0 < K := by linarith
  refine ⟨1/(512*K^7),by positivity,?_⟩
  intro t ht
  let P : ℝ := (|t|+2)^(ε/7)
  have hP : 1 ≤ P := Real.one_le_rpow (by linarith [abs_nonneg t]) (by positivity)
  have he : 2*(ε/14)=ε/7 := by ring
  have hh := zeta_high_line_lower_aux ht hK hP
    (fun ψ s hs hn => by simpa only [he] using (hg t ht).1 ψ s hs hn)
    (fun s hs him hn => by simpa only [he] using (hg t ht).2 s hs him hn)
  have hP7 : P^7=(|t|+2)^ε := by
    dsimp [P]
    rw [←Real.rpow_mul_natCast (by positivity : 0 ≤ |t|+2)]
    congr 1
    norm_num
  rw [hP7] at hh
  simpa only [Real.rpow_neg (by positivity : 0 ≤ |t|+2),div_eq_mul_inv] using hh

lemma zeta_high_strip_lower_aux {t c K P δ : ℝ} (ht : 1 ≤ |t|) (hc : 0<c) (hK : 1≤K) (hP : 1≤P)
    (hδ : 0≤δ) (hδ1 : δ≤1)
    (hr : ∀ ψ : DirichletCharacter ℂ 1,∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
      ‖characterRegular ψ s‖≤K*P)
    (hd : ∀ s : ℂ,1 ≤ s.re → s.im=t → ‖s‖+2≤4*(|t|+2) → ‖deriv riemannZeta s‖≤K*P)
    (hl : c/P≤‖riemannZeta (1+I*t)‖) :
    (c/(4*K^2))/P^3≤‖riemannZeta (1+δ+I*t)‖ := by
  have hK0 : 0<K := by linarith
  have hP0 : 0<P := by linarith
  by_cases hnear : δ≤c/(2*K*P^2)
  · have hn0 : ‖(1:ℂ)+I*t‖+2≤4*(|t|+2) := by
      simpa using zz03 (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
    have hnδ := zz03 hδ hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
    have hf (s : ℂ) (_hs : 1 ≤ s.re) (him : s.im=t) : DifferentiableAt ℂ riemannZeta s := by
      apply differentiableAt_riemannZeta
      intro hs
      simp [hs] at him
      rw [←him] at ht
      norm_num at ht
    have hdif := zz1c hf hd
      (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp; linarith) (by simp) (by simp) hn0 hnδ
    have hnorm : ‖(1:ℂ)+I*t-(1+δ+I*t)‖=δ := by
      rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hδ]
    rw [hnorm] at hdif
    have hdb : ‖riemannZeta (1+I*t)-riemannZeta (1+δ+I*t)‖≤c/(2*P) := by
      apply hdif.trans
      calc
        K*P*δ ≤ K*P*(c/(2*K*P^2)) := mul_le_mul_of_nonneg_left hnear (by positivity)
        _ = _ := by field_simp
    have htri := norm_add_le (riemannZeta (1+I*t)-riemannZeta (1+δ+I*t)) (riemannZeta (1+δ+I*t))
    rw [sub_add_cancel] at htri
    have hva : c/(2*P)≤‖riemannZeta (1+δ+I*t)‖ := by
      have he : c/P=2*(c/(2*P)) := by ring
      rw [he] at hl
      linarith
    apply le_trans ?_ hva
    rw [div_div]
    apply div_le_div_of_nonneg_left hc.le (by positivity)
    have hP3 : P≤P^3 := by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤3 by norm_num)
    have hK2 : 1≤K^2 := one_le_pow₀ hK
    nlinarith [mul_le_mul_of_nonneg_left hP3 (show (0:ℝ)≤4*K^2 by positivity)]
  · have hδ0 : 0<δ := (by positivity : 0<c/(2*K*P^2)).trans (lt_of_not_ge hnear)
    have hInt := character_interior_lower (1:DirichletCharacter ℂ 1) hK hP hδ0 hδ1 hr
    rw [DirichletCharacter.LFunction_modOne_eq] at hInt
    apply le_trans ?_ hInt
    calc
      (c/(4*K^2))/P^3 = (c/(2*K*P^2))/(2*K*P) := by field_simp; norm_num
      _ ≤ δ/(2*K*P) := div_le_div_of_nonneg_right (le_of_not_ge hnear) (by positivity)

lemma zeta_high_strip_lower {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ c : ℝ,0<c ∧ ∀ σ t : ℝ, 1≤σ → σ≤2 → 1 ≤ |t| →
        c*(|t|+2)^(-ε)≤‖riemannZeta (σ+I*t)‖ := by
  obtain ⟨K,hK,hg⟩ := zeta_high_line_bounds (by linarith : 0<ε/6) (by linarith : ε/6≤1/2)
  obtain ⟨c,hc,hl⟩ := zeta_high_line_lower (by linarith : 0<ε/3) (by linarith : ε/3≤1)
  have hK0 : 0<K := by linarith
  refine ⟨c/(4*K^2),by positivity,?_⟩
  intro σ t hσ hσ2 ht
  let X : ℝ := (|t|+2)
  let P : ℝ := X^(ε/3)
  have hX : 1≤X := by dsimp [X]; linarith [abs_nonneg t]
  have hX0 : 0<X := by linarith
  have hP : 1≤P := Real.one_le_rpow hX (by positivity)
  have he : 2*(ε/6)=ε/3 := by ring
  have hl' : c/P≤‖riemannZeta (1+I*t)‖ := by
    have hh := hl t ht
    change c*X^(-(ε/3))≤_ at hh
    change c/X^(ε/3)≤_
    simpa only [Real.rpow_neg hX0.le,div_eq_mul_inv] using hh
  have hb := zeta_high_strip_lower_aux ht hc hK hP (δ:=σ-1) (by linarith) (by linarith)
    (fun ψ s hs hn => by simpa only [he] using (hg t ht).1 ψ s hs hn)
    (fun s hs him hn => by simpa only [he] using (hg t ht).2 s hs him hn) hl'
  have hP3 : P^3=X^ε := by dsimp [P]; rw [←Real.rpow_mul_natCast hX0.le]; congr 1; norm_num
  rw [hP3] at hb
  have hs : (1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t := by push_cast; ring
  rw [hs] at hb
  change (c/(4*K^2))*X^(-ε)≤_
  simpa only [Real.rpow_neg hX0.le,div_eq_mul_inv] using hb

lemma principal_deriv_eq_regular {s : ℂ} (hs : 0 < s.re) :
    deriv (poleRemovedL (1:DirichletCharacter ℂ 1)) s = zetaRegular s+(s-1)*deriv zetaRegular s := by
  have he : poleRemovedL (1:DirichletCharacter ℂ 1) =ᶠ[𝓝 s] (fun z => (z-1)*zetaRegular z+1) := by
    filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds hs)] with z hz
    simpa only [poleRemovedL,ite_true] using poleRemovedZeta_eq hz
  have hh := (((hasDerivAt_id s).sub_const 1).mul (zz0e hs).hasDerivAt).add_const 1
  rw [he.deriv_eq]
  simpa only [id_eq,one_mul,Pi.mul_apply] using hh.deriv

lemma principal_deriv_growth {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℂ, 1-ε/4 ≤ s.re →
      ‖deriv (poleRemovedL (1:DirichletCharacter ℂ 1)) s‖ ≤ K*(‖s‖+2)*(‖s‖+2)^ε := by
  obtain ⟨K,hK,hb⟩ := zetaRegular_bounds (by linarith : 0 < ε/2) (by linarith : ε/2 ≤ 1/2)
  have hK0 : 0 < K := by linarith
  refine ⟨K,hK0,?_⟩
  intro s hs
  obtain ⟨hl,hd⟩ := hb s (by linarith)
  rw [show 2*(ε/2)=ε by ring] at hl hd
  rw [principal_deriv_eq_regular (by linarith)]
  have hn : ‖s-1‖ ≤ ‖s‖+1 := by simpa using norm_sub_le s 1
  calc
    _ ≤ ‖zetaRegular s‖+‖s-1‖*‖deriv zetaRegular s‖ := by
      apply (norm_add_le _ _).trans_eq
      rw [norm_mul]
    _ ≤ K*(‖s‖+2)^ε+(‖s‖+1)*(K*(‖s‖+2)^ε) := by gcongr
    _ = _ := by ring

lemma principal_strip_lower {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
      c*(|t|+2)/((|t|+2)^ε) ≤ ‖poleRemovedL (1:DirichletCharacter ℂ 1) (σ+I*t)‖ := by
  obtain ⟨c₀,hc₀,hl⟩ := zeta_high_strip_lower hε hε1
  let F := poleRemovedL (1:DirichletCharacter ℂ 1)
  let S : Set ℂ := (fun p : ℝ×ℝ => (p.1:ℂ)+I*p.2) '' (Set.Icc 1 2 ×ˢ Set.Icc (-1) 1)
  have hS : IsCompact S := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hmem (z : ℂ) : z∈S ↔ 1 ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ 1 := by
    constructor
    · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
      simpa [abs_le,and_assoc] using And.intro hu hv
    · rintro ⟨h₁,h₂,h₃⟩
      refine ⟨(z.re,z.im),⟨⟨h₁,h₂⟩,abs_le.mp h₃⟩,?_⟩
      simpa only [mul_comm] using Complex.re_add_im z
  have hc : ContinuousOn (fun z => (F z)⁻¹) S := by
    intro z hz
    exact (((zz0o 1).continuous.continuousAt).inv₀
      (zz1n 1 ((hmem z).mp hz).1)).continuousWithinAt
  obtain ⟨M,hM⟩ := hS.exists_bound_of_continuousOn hc
  let D := max M 1
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let c := min (c₀/3) (1/(3*D))
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c,hc,?_⟩
  intro σ t hσ hσ2
  let z : ℂ := (σ:ℂ)+I*t
  have hz : 1 ≤ z.re := by simpa [z] using hσ
  have hT : 1 ≤ |t|+2 := by linarith [abs_nonneg t]
  have hP : 1 ≤ (|t|+2)^ε := Real.one_le_rpow hT hε.le
  by_cases ht : 1 ≤ |t|
  · have hz1 : z≠1 := by intro hh; have hi := congrArg Complex.im hh; simp [z] at hi; simp [hi] at ht; norm_num at ht
    have he : F z=(z-1)*riemannZeta z := by
      simp only [F,poleRemovedL,ite_true,DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne hz1,
        DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq]
    have hnorm : (|t|+2)/3 ≤ ‖z-1‖ := by
      have hi := Complex.abs_im_le_norm (z-1)
      simp [z] at hi
      linarith
    have hlow := hl σ t hσ hσ2 ht
    rw [Real.rpow_neg (by positivity : 0 ≤ |t|+2),←div_eq_mul_inv] at hlow
    change c*(|t|+2)/( |t|+2)^ε ≤ ‖F z‖
    rw [he,norm_mul]
    calc
      _ ≤ (c₀/3)*(|t|+2)/(|t|+2)^ε := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) (by positivity)
      _ = ((|t|+2)/3)*(c₀/(|t|+2)^ε) := by ring
      _ ≤ _ := mul_le_mul hnorm hlow (by positivity) (norm_nonneg _)
  · have ht1 : |t| ≤ 1 := le_of_not_ge ht
    have hzS : z∈S := (hmem z).mpr ⟨hz,by simpa [z] using hσ2,by simpa [z] using ht1⟩
    have hb := (hM z hzS).trans (le_max_left M 1)
    have hn : 0 < ‖F z‖ := norm_pos_iff.mpr (zz1n 1 hz)
    rw [norm_inv,inv_eq_one_div] at hb
    have hlow : 1/D ≤ ‖F z‖ := by
      apply (div_le_iff₀ hD).mpr
      have hh := (div_le_iff₀ hn).mp hb
      nlinarith
    change c*(|t|+2)/(|t|+2)^ε ≤ ‖F z‖
    apply le_trans ?_ hlow
    calc
      _ ≤ c*(|t|+2) := div_le_self (by positivity) hP
      _ ≤ (1/(3*D))*3 := mul_le_mul (min_le_right _ _) (by linarith) (by positivity) (by positivity)
      _ = 1/D := by ring

end LargePrimeGaps

end OAI

namespace OAI

namespace LargePrimeGaps

open Complex Filter Topology

noncomputable def logRiesz (f : ℂ → ℂ) (s : ℂ) : ℂ := (-deriv f s / f s)/(s*(s+1))

lemma near_line_denominator {z w : ℂ} {r : ℝ} (hz : 1 ≤  z.re) (hr : r ≤ 1/4)
    (hw : w∈Metric.closedBall z r) :
    w≠0 ∧ w+1≠0 ∧ (|z.im|+2)^2 ≤ 16*‖w‖*‖w+1‖ := by
  have hd : ‖w-z‖ ≤ r := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hw
  have hre := Complex.re_le_norm (z-w)
  rw [Complex.sub_re,norm_sub_rev] at hre
  have hwre : 3/4 ≤ w.re := by linarith
  have hw0 : w≠0 := by intro h; simp [h] at hwre; norm_num at hwre
  have hw1 : w+1≠0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hna : 3/4 ≤ ‖w‖ := hwre.trans (Complex.re_le_norm w)
  have hnb : 3/4 ≤ ‖w+1‖ := by
    have h := Complex.re_le_norm (w+1)
    simp only [Complex.add_re,Complex.one_re] at h
    linarith
  have ha : |z.im| ≤ ‖w‖+r := by
    have ht := norm_add_le (z-w) w
    rw [sub_add_cancel,norm_sub_rev] at ht
    linarith [Complex.abs_im_le_norm z]
  have hb : |z.im| ≤ ‖w+1‖+r := by
    have ht := norm_add_le (z-w) (w+1)
    rw [show z-w+(w+1)=z+1 by ring,norm_sub_rev] at ht
    have hi := Complex.abs_im_le_norm (z+1)
    simp only [Complex.add_im,Complex.one_im,add_zero] at hi
    linarith
  have ha' : |z.im|+2 ≤ 4*‖w‖ := by linarith
  have hb' : |z.im|+2 ≤ 4*‖w+1‖ := by linarith
  refine ⟨hw0,hw1,?_⟩
  have hp := mul_le_mul ha' hb' (by positivity : 0 ≤ |z.im|+2) (by positivity : 0 ≤ 4*‖w‖)
  nlinarith

lemma logRiesz_local {f : ℂ → ℂ} {z : ℂ} {r m M : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1/4) (hm : 0 < m) (hM : 0 ≤ M) (hz : 1 ≤  z.re)
    (hf : ∀ w∈Metric.closedBall z r,AnalyticAt ℂ f w)
    (hb : ∀ w∈Metric.closedBall z r,‖deriv f w‖ ≤ M)
    (hl : m ≤ ‖f z‖) (hMr : M*r ≤ m/2) :
    (∀ w∈Metric.closedBall z r,f w≠0) ∧
      DiffContOnCl ℂ (logRiesz f) (Metric.ball z r) ∧
      ∀ w∈Metric.closedBall z r,‖logRiesz f w‖ ≤ (32*M/m)/(|z.im|+2)^2 := by
  have hmem : z∈Metric.closedBall z r := Metric.mem_closedBall_self hr.le
  have hlo (w : ℂ) (hw : w∈Metric.closedBall z r) : m/2 ≤ ‖f w‖ := by
    have hd := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun w hw => (hf w hw).differentiableAt) hb (convex_closedBall z r) hw hmem
    have hdist : ‖z-w‖ ≤ r := by simpa only [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev] using hw
    have hd' := hd.trans (mul_le_mul_of_nonneg_left hdist hM)
    have ht := norm_add_le (f z-f w) (f w)
    rw [sub_add_cancel] at ht
    linarith
  have hne (w : ℂ) (hw : w∈Metric.closedBall z r) : f w≠0 := by
    exact norm_pos_iff.mp ((by positivity : 0 < m/2).trans_le (hlo w hw))
  refine ⟨hne,?_,?_⟩
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hr.ne']
    intro w hw
    obtain ⟨hw0,hw1,_⟩ := near_line_denominator hz hr1 hw
    exact (((hf w hw).deriv.neg.div (hf w hw) (hne w hw)).div
      (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero hw0 hw1)).differentiableWithinAt
  · intro w hw
    obtain ⟨hw0,hw1,hden⟩ := near_line_denominator hz hr1 hw
    have hnorm : 0 < ‖w‖*‖w+1‖ := mul_pos (norm_pos_iff.mpr hw0) (norm_pos_iff.mpr hw1)
    have hb₀ : ‖deriv f w‖/‖f w‖ ≤ 2*M/m := by
      apply (div_le_div₀ hM (hb w hw) (by positivity : 0 < m/2) (hlo w hw)).trans_eq
      ring
    have hb₁ : 1/(‖w‖*‖w+1‖) ≤ 16/(|z.im|+2)^2 := by
      apply (div_le_div_iff₀ hnorm (by positivity)).mpr
      nlinarith
    simp only [logRiesz,norm_div,norm_neg,norm_mul]
    calc
      _ = (‖deriv f w‖/‖f w‖)*(1/(‖w‖*‖w+1‖)) := by ring
      _  ≤  (2*M/m)*(16/(|z.im|+2)^2) := mul_le_mul hb₀ hb₁ (by positivity) (by positivity)
      _ = _ := by ring

lemma logRiesz_iteratedDeriv_bound {f : ℂ → ℂ} {z : ℂ} {r m M : ℝ}
    (n : ℕ) (hr : 0 < r) (hr1 : r ≤ 1/4) (hm : 0 < m) (hM : 0 ≤ M) (hz : 1 ≤  z.re)
    (hf : ∀ w∈Metric.closedBall z r,AnalyticAt ℂ f w)
    (hb : ∀ w∈Metric.closedBall z r,‖deriv f w‖ ≤ M)
    (hl : m ≤ ‖f z‖) (hMr : M*r ≤ m/2) :
    ‖iteratedDeriv n (logRiesz f) z‖ ≤ (n.factorial:ℝ)*((32*M/m)/(|z.im|+2)^2)/r^n := by
  have hh := logRiesz_local hr hr1 hm hM hz hf hb hl hMr
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hh.2.1
    (fun w hw => hh.2.2 w (Metric.sphere_subset_closedBall hw))

lemma logRiesz_power_bound {f : ℂ → ℂ} {z : ℂ} {P W c K d : ℝ} (n : ℕ)
    (hP : 1 ≤ P) (hW : 0 < W) (hc : 0 < c) (hK : 0 < K) (hd : 0 < d)
    (hd1 : d ≤ 1/4) (hKd : K*d ≤ c/2) (hz : 1 ≤ z.re)
    (hf : ∀ w∈Metric.closedBall z (d/P^2), AnalyticAt ℂ f w)
    (hb : ∀ w∈Metric.closedBall z (d/P^2), ‖deriv f w‖ ≤ K*W*P)
    (hl : c*W/P ≤ ‖f z‖) :
    ‖iteratedDeriv n (logRiesz f) z‖ ≤
      ((n.factorial:ℝ)*(32*K/c)/d^n)*P^(2*n+2)/(|z.im|+2)^2 := by
  have hP0 : 0 < P := by linarith
  have hr1 : d/P^2 ≤ 1/4 := by
    apply (div_le_self hd.le (one_le_pow₀ hP)).trans hd1
  have hMr : (K*W*P)*(d/P^2) ≤ (c*W/P)/2 := by
    calc
      _ = (K*d)*W/P := by field_simp
      _ ≤ (c/2)*W/P := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKd hW.le) hP0.le
      _ = _ := by ring
  have hh := logRiesz_iteratedDeriv_bound n (by positivity : 0 < d/P^2) hr1
    (by positivity : 0 < c*W/P) (by positivity : 0 ≤ K*W*P) hz hf hb hl hMr
  apply hh.trans_eq
  rw [div_pow,pow_add,pow_mul]
  field_simp

lemma near_strip_geometry {σ t d P η : ℝ} (hσ : 1 ≤ σ) (hσ2 : σ ≤ 2)
    (hP : 1 ≤ P) (hd : 0 ≤ d) (hd1 : d ≤ 1/4) (hdη : d ≤ η/4)
    {w : ℂ} (hw : w∈Metric.closedBall ((σ:ℂ)+I*t) (d/P^2)) :
    1-η/4 ≤ w.re ∧ ‖w‖+2 ≤ 3*(|t|+2) := by
  have hr : d/P^2 ≤ d := div_le_self hd (one_le_pow₀ hP)
  have hdist : ‖w-((σ:ℂ)+I*t)‖ ≤ d/P^2 := by
    simpa only [Metric.mem_closedBall,dist_eq_norm] using hw
  have hre := Complex.re_le_norm (((σ:ℂ)+I*t)-w)
  simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
    Complex.I_re,Complex.I_im,Complex.ofReal_im,mul_zero,zero_mul,sub_self,add_zero,norm_sub_rev] at hre
  have hnorm := norm_add_le (w-((σ:ℂ)+I*t)) ((σ:ℂ)+I*t)
  rw [sub_add_cancel] at hnorm
  have hnz := Complex.norm_le_abs_re_add_abs_im ((σ:ℂ)+I*t)
  simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,
    one_mul,sub_self,zero_add,add_zero,abs_of_nonneg (by linarith : 0 ≤ σ)] at hnz
  constructor <;> linarith [abs_nonneg t]

lemma nonprincipal_logRiesz_bound (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ≠1 → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        ‖iteratedDeriv n (logRiesz χ.LFunction) (σ+I*t)‖ ≤
          D*((q:ℝ)+2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)) := by
  let ε : ℝ := 1/(4*(n+1:ℕ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 := by
    dsimp [ε]
    apply (div_le_one (by positivity : 0 < 4*((n+1:ℕ):ℝ))).mpr
    have hn : (1:ℝ) ≤ (n+1:ℕ) := by exact_mod_cast (Nat.succ_pos n)
    linarith
  obtain ⟨c,hc,hl⟩ := nonprincipal_strip_lower hε hε1
  obtain ⟨K₀,hK₀,hb⟩ := zz0s (by linarith : 0 < ε/2) (by linarith : ε/2 ≤ 1/2)
  let K := K₀*3^ε
  have hK : 0 < K := by dsimp [K]; positivity
  let d := min (min (1/4) (ε/4)) (c/(2*K))
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : d ≤ 1/4 := (min_le_left _ _).trans (min_le_left _ _)
  have hdε : d ≤ ε/4 := (min_le_left _ _).trans (min_le_right _ _)
  have hKd : K*d ≤ c/2 := by
    have h := min_le_right (min (1/4) (ε/4)) (c/(2*K))
    change d ≤ c/(2*K) at h
    have hh := mul_le_mul_of_nonneg_left h hK.le
    have he : K*(c/(2*K))=c/2 := by field_simp
    rwa [he] at hh
  let D := (n.factorial:ℝ)*(32*K/c)/d^n
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D,hD,?_⟩
  intro q _ χ hχp hχ σ t hσ hσ2
  let X : ℝ := ((q:ℝ)+2)*(|t|+2)
  let P : ℝ := X^ε
  have hX : 1 ≤ X := by dsimp [X]; nlinarith [Nat.cast_nonneg (α:=ℝ) q,abs_nonneg t]
  have hX0 : 0 < X := by linarith
  have hP : 1 ≤ P := Real.one_le_rpow hX hε.le
  have hlow : c*1/P ≤ ‖χ.LFunction (σ+I*t)‖ := by
    have h := hl q χ hχp hχ σ t hσ hσ2
    change c*X^(-ε) ≤ _ at h
    simpa only [mul_one,Real.rpow_neg hX0.le,div_eq_mul_inv] using h
  have hbound : ∀ w∈Metric.closedBall ((σ:ℂ)+I*t) (d/P^2), ‖deriv χ.LFunction w‖ ≤ K*1*P := by
    intro w hw
    obtain ⟨hre,hnorm⟩ := near_strip_geometry hσ hσ2 hP hd.le hd1 hdε hw
    have h := hb q χ hχ w (by linarith)
    rw [show 2*(ε/2)=ε by ring] at h
    have hn : ((q:ℝ)+2)*(‖w‖+2) ≤ 3*X := by
      dsimp [X]
      nlinarith [mul_nonneg (show (0:ℝ) ≤ q+2 by positivity) (sub_nonneg.mpr hnorm)]
    calc
      _ ≤ K₀*((q+2)*(‖w‖+2))^ε := h
      _ ≤ K₀*(3*X)^ε := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hn hε.le) hK₀.le
      _ = K*1*P := by rw [Real.mul_rpow (by norm_num) hX0.le]; dsimp [K,P]; ring
  have hh := logRiesz_power_bound n hP zero_lt_one hc hK hd hd1 hKd (by simpa using hσ)
    (fun w _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt w) hbound hlow
  have he : ε*(2*n+2:ℕ)=1/2 := by
    dsimp [ε]
    push_cast
    field_simp
    ring
  have hpow : P^(2*n+2)=X^(1/2:ℝ) := by
    dsimp [P]
    rw [←Real.rpow_mul_natCast hX0.le,he]
  simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,Complex.I_im,
    zero_mul,one_mul,zero_add] at hh
  change ‖iteratedDeriv n (logRiesz χ.LFunction) (σ+I*t)‖ ≤ D*P^(2*n+2)/(|t|+2)^2 at hh
  rw [hpow] at hh
  apply hh.trans_eq
  dsimp [X]
  rw [Real.mul_rpow (by positivity) (by positivity),Real.rpow_neg (by positivity : 0 ≤ |t|+2)]
  have ht : (|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2 := by
    rw [←Real.rpow_add (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
    norm_num
  field_simp
  rw [←ht]

end LargePrimeGaps

end OAI

namespace OAI

namespace LargePrimeGaps

open Complex Real Set MeasureTheory Filter Topology

noncomputable def rieszKernel : ℝ → ℂ := (Ioc 0 1).indicator (fun t => 1-(t:ℂ))

lemma zz0q {s : ℂ} (hs : 0<s.re) :
    HasMellin rieszKernel s (1/(s*(s+1))) := by
  have h₀ := hasMellin_one_Ioc hs
  have h₁ := hasMellin_cpow_Ioc 1 (by simp; linarith : 0<s.re+(1:ℂ).re)
  have hh := hasMellin_sub h₀.1 h₁.1
  rw [h₀.2,h₁.2] at hh
  have he : (fun t : ℝ => (Ioc 0 1).indicator (fun _ : ℝ => (1:ℂ)) t-
      (Ioc 0 1).indicator (fun t : ℝ => (t:ℂ)^(1:ℂ)) t)=rieszKernel := by
    ext t
    by_cases ht : t∈Ioc (0:ℝ) 1 <;> simp [rieszKernel,ht]
  rw [he] at hh
  have hs0 : s≠0 := by intro h; simp [h] at hs
  have hs1 : s+1≠0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have heval : 1/s-1/(s+1)=1/(s*(s+1)) := by field_simp; ring
  rwa [heval] at hh

lemma rieszKernel_eq_max {x : ℝ} (hx : 0<x) : rieszKernel x=(max (1-x) 0:ℝ) := by
  by_cases hx1 : x≤1
  · simp [rieszKernel,Set.mem_Ioc,hx,hx1]
  · simp [rieszKernel,Set.mem_Ioc,hx,hx1,max_eq_right (by linarith : 1-x≤(0:ℝ))]

lemma zz0x {x : ℝ} (hx : 0<x) : ContinuousAt rieszKernel x := by
  have he : rieszKernel =ᶠ[𝓝 x] (fun x : ℝ => ((max (1-x) 0:ℝ):ℂ)) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact rieszKernel_eq_max hy
  exact (show ContinuousAt (fun x : ℝ => ((max (1-x) 0:ℝ):ℂ)) x by fun_prop).congr he.symm

lemma rieszDenominator_bound {s : ℂ} (hs : 1≤ s.re) :
    ‖1/(s*(s+1))‖≤2/(1+s.im^2) := by
  have ha : 1≤‖s‖ := hs.trans (Complex.re_le_norm s)
  have hb : 1≤‖s+1‖ := by have h := Complex.re_le_norm (s+1); simp at h; linarith
  have hai : |s.im|≤‖s‖ := Complex.abs_im_le_norm s
  have hbi : |s.im|≤‖s+1‖ := by simpa using Complex.abs_im_le_norm (s+1)
  have hp : 1≤‖s‖*‖s+1‖ := one_le_mul_of_one_le_of_one_le ha hb
  have hpi : s.im^2≤‖s‖*‖s+1‖ := by
    simpa only [←sq, sq_abs] using mul_le_mul hai hbi (abs_nonneg _) (norm_nonneg _)
  rw [norm_div,norm_one,norm_mul]
  apply (div_le_div_iff₀ (by positivity : 0<‖s‖*‖s+1‖) (by positivity : 0<1+s.im^2)).mpr
  nlinarith

lemma zz0d {σ : ℝ} (hσ : 1≤σ) :
    VerticalIntegrable (fun s : ℂ => 1/(s*(s+1))) σ := by
  have hne (t : ℝ) : (σ:ℂ)+(t:ℂ)*I≠0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hne1 (t : ℝ) : (σ:ℂ)+(t:ℂ)*I+1≠0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hm : Continuous (fun t : ℝ => 1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))) := by
    apply Continuous.div continuous_const (by fun_prop)
    intro t
    exact mul_ne_zero (hne t) (hne1 t)
  apply (integrable_inv_one_add_sq.const_mul 2).mono' hm.aestronglyMeasurable
  filter_upwards [] with t
  have hb := rieszDenominator_bound (s:=(σ:ℂ)+t*I) (by simpa using hσ)
  simpa only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,mul_zero,
    Complex.ofReal_re,Complex.I_im,mul_one,add_zero,zero_add,div_eq_mul_inv] using hb

lemma rieszKernel_mellinInv {σ x : ℝ} (hσ : 1≤σ) (hx : 0<x) :
    mellinInv σ (fun s : ℂ => 1/(s*(s+1))) x=rieszKernel x := by
  have hσ0 : (0:ℝ)<σ := by linarith
  have hm (t : ℝ) : mellin rieszKernel (σ+t*I)=1/((σ+t*I)*(σ+t*I+1)) :=
    (zz0q (by simpa using hσ0)).2
  have hF : VerticalIntegrable (mellin rieszKernel) σ := by
    unfold VerticalIntegrable
    simp_rw [hm]
    exact zz0d hσ
  rw [←mellinInv_mellin_eq σ rieszKernel hx (zz0q (by simpa using hσ0)).1 hF
    (zz0x hx)]
  simp only [mellinInv,hm]

open Complex Filter Topology

lemma principal_logRiesz_bound (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        ‖iteratedDeriv n (logRiesz (poleRemovedL (1:DirichletCharacter ℂ 1))) (σ+I*t)‖ ≤
          D*(|t|+2)^(-(3/2:ℝ)) := by
  let ε : ℝ := 1/(4*(n+1:ℕ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 := by
    dsimp [ε]
    apply (div_le_one (by positivity : 0 < 4*((n+1:ℕ):ℝ))).mpr
    have hn : (1:ℝ) ≤ (n+1:ℕ) := by exact_mod_cast (Nat.succ_pos n)
    linarith
  obtain ⟨c,hc,hl⟩ := principal_strip_lower hε hε1
  obtain ⟨K₀,hK₀,hb⟩ := principal_deriv_growth hε hε1
  let K := 3*K₀*3^ε
  have hK : 0 < K := by dsimp [K]; positivity
  let d := min (min (1/4) (ε/4)) (c/(2*K))
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : d ≤ 1/4 := (min_le_left _ _).trans (min_le_left _ _)
  have hdε : d ≤ ε/4 := (min_le_left _ _).trans (min_le_right _ _)
  have hKd : K*d ≤ c/2 := by
    have h := min_le_right (min (1/4) (ε/4)) (c/(2*K))
    change d ≤ c/(2*K) at h
    have hh := mul_le_mul_of_nonneg_left h hK.le
    have he : K*(c/(2*K))=c/2 := by field_simp
    rwa [he] at hh
  let D := (n.factorial:ℝ)*(32*K/c)/d^n
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D,hD,?_⟩
  intro σ t hσ hσ2
  let X : ℝ := (|t|+2)
  let P : ℝ := X^ε
  have hX : 1 ≤ X := by dsimp [X]; linarith [abs_nonneg t]
  have hX0 : 0 < X := by linarith
  have hP : 1 ≤ P := Real.one_le_rpow hX hε.le
  have hlow : c*(|t|+2)/P ≤ ‖poleRemovedL (1:DirichletCharacter ℂ 1) (σ+I*t)‖ := hl σ t hσ hσ2
  have hbound : ∀ w∈Metric.closedBall ((σ:ℂ)+I*t) (d/P^2),
      ‖deriv (poleRemovedL (1:DirichletCharacter ℂ 1)) w‖ ≤ K*(|t|+2)*P := by
    intro w hw
    obtain ⟨hre,hnorm⟩ := near_strip_geometry hσ hσ2 hP hd.le hd1 hdε hw
    have h := hb w hre
    calc
      _ ≤ K₀*(‖w‖+2)*(‖w‖+2)^ε := h
      _ ≤ K₀*(3*X)*(3*X)^ε := by gcongr
      _ = K*(|t|+2)*P := by rw [Real.mul_rpow (by norm_num) hX0.le]; dsimp [K,P,X]; ring
  have hh := logRiesz_power_bound n hP (by positivity : 0 < |t|+2) hc hK hd hd1 hKd (by simpa using hσ)
    (fun w _ => (zz0o (1:DirichletCharacter ℂ 1)).analyticAt w) hbound hlow
  have he : ε*(2*n+2:ℕ)=1/2 := by
    dsimp [ε]
    push_cast
    field_simp
    ring
  have hpow : P^(2*n+2)=X^(1/2:ℝ) := by
    dsimp [P]
    rw [←Real.rpow_mul_natCast hX0.le,he]
  simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,Complex.I_im,
    zero_mul,one_mul,zero_add] at hh
  change ‖iteratedDeriv n (logRiesz (poleRemovedL (1:DirichletCharacter ℂ 1))) (σ+I*t)‖ ≤ D*P^(2*n+2)/(|t|+2)^2 at hh
  rw [hpow] at hh
  apply hh.trans_eq
  dsimp [X]
  rw [Real.rpow_neg (by positivity : 0 ≤ |t|+2)]
  have ht : (|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2 := by
    rw [←Real.rpow_add (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
    norm_num
  field_simp
  rw [←ht]

lemma primitive_logRiesz_bound (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        ‖iteratedDeriv n (logRiesz (poleRemovedL χ)) (σ+I*t)‖ ≤
          D*((q:ℝ)+2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)) := by
  obtain ⟨D₀,hD₀,h₀⟩ := nonprincipal_logRiesz_bound n
  obtain ⟨D₁,hD₁,h₁⟩ := principal_logRiesz_bound n
  refine ⟨max D₀ D₁,lt_of_lt_of_le hD₀ (le_max_left _ _),?_⟩
  intro q _ χ hχp σ t hσ hσ2
  have hq : 1 ≤ ((q:ℝ)+2)^(1/2:ℝ) := Real.one_le_rpow (by linarith [Nat.cast_nonneg (α:=ℝ) q]) (by norm_num)
  by_cases hχ : χ=1
  · subst χ
    have hq1 : q=1 := by simpa [DirichletCharacter.IsPrimitive,DirichletCharacter.conductor_one] using hχp.symm
    subst q
    have hq' : 1 ≤ ((1:ℝ)+2)^(1/2:ℝ) := by simpa only [Nat.cast_one] using hq
    have hb := h₁ σ t hσ hσ2
    apply hb.trans
    have hc : D₁ ≤ max D₀ D₁*((1:ℝ)+2)^(1/2:ℝ) := by
      calc
        D₁ ≤ max D₀ D₁ := le_max_right _ _
        _ ≤ _ := le_mul_of_one_le_right (le_trans hD₀.le (le_max_left _ _)) hq'
    simpa only [Nat.cast_one] using mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (|t|+2)^(-(3/2:ℝ)))
  · have hb := h₀ q χ hχp hχ σ t hσ hσ2
    simp only [poleRemovedL,hχ,ite_false]
    apply hb.trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)

lemma zz0t {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 ≤ s.re) : AnalyticAt ℂ (logRiesz (poleRemovedL χ)) s := by
  have h₀ : s≠0 := by intro h; simp [h] at hs; norm_num at hs
  have h₁ : s+1≠0 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  exact (zz1q χ (zz1n χ hs)).div
    (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero h₀ h₁)

open Complex Filter Topology MeasureTheory

open scoped FourierTransform

lemma analyticAt_iteratedDeriv_local {f : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ f z) (n : ℕ) :
    AnalyticAt ℂ (iteratedDeriv n f) z := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

lemma vertical_contDiff {f : ℂ → ℂ} {z a : ℂ}
    (hf : ∀ t : ℝ, AnalyticAt ℂ f (z+a*t)) :
    ContDiff ℝ ⊤ (fun t : ℝ => f (z+a*t)) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  have hr : ContDiffAt ℝ ⊤ (fun t : ℝ => (t:ℂ)) t := Complex.ofRealCLM.contDiff.contDiffAt
  exact ((hf t).contDiffAt.restrict_scalars ℝ).comp t
    (contDiffAt_const.add (contDiffAt_const.mul hr))

lemma vertical_iteratedDeriv {f : ℂ → ℂ} {z a : ℂ}
    (hf : ∀ t : ℝ, AnalyticAt ℂ f (z+a*t)) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => f (z+a*t)) =
      fun t : ℝ => a^n * iteratedDeriv n f (z+a*t) := by
  induction n with
  | zero => ext t; simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext t
    have ha : HasDerivAt (fun t : ℝ => z+a*t) a t := by
      convert (((hasDerivAt_id (t:ℂ)).const_mul a).const_add z).comp_ofReal using 1 <;> simp
    have hd := ((analyticAt_iteratedDeriv_local (hf t) n).differentiableAt.hasDerivAt.comp t ha).const_mul (a^n)
    rw [iteratedDeriv_succ]
    simpa only [Function.comp_def,pow_succ,mul_assoc,mul_comm,mul_left_comm] using hd.deriv

noncomputable def decayMajorant (t : ℝ) : ℝ := (1+|t|)^(-(3/2:ℝ))

lemma decayMajorant_integrable : Integrable decayMajorant := by
  change Integrable (fun t : ℝ => (1+|t|)^(-(3/2:ℝ)))
  simpa only [Real.norm_eq_abs] using
    (integrable_one_add_norm (E:=ℝ) (by norm_num : (Module.finrank ℝ ℝ:ℝ) < 3/2))

lemma integrable_of_decay_bound {g : ℝ → ℂ} {M : ℝ} (hg : Continuous g)
    (hb : ∀ t, ‖g t‖ ≤ M*decayMajorant t) : Integrable g := by
  exact (decayMajorant_integrable.const_mul M).mono' hg.aestronglyMeasurable (Filter.Eventually.of_forall hb)

lemma integral_norm_le_of_decay_bound {g : ℝ → ℂ} {M : ℝ} (hg : Continuous g)
    (hb : ∀ t, ‖g t‖ ≤ M*decayMajorant t) :
    ∫ t, ‖g t‖ ≤ M*(∫ t, decayMajorant t) := by
  rw [←integral_const_mul]
  exact integral_mono (integrable_of_decay_bound hg hb).norm
    (decayMajorant_integrable.const_mul M) hb

lemma fourierInv_decay {g : ℝ → ℂ} (hg : ContDiff ℝ ⊤ g)
    (hi : ∀ n : ℕ, Integrable (iteratedDeriv n g)) (n : ℕ) {M u : ℝ}
    (hb : (∫ t, ‖iteratedDeriv n g t‖) ≤ M) (hu : 0 < |u|) :
    ‖𝓕⁻ g u‖ ≤ M/|u|^n := by
  have he := congrFun (Real.fourier_iteratedDeriv (N:=⊤) (hg.of_le le_top) (fun n _ => hi n) (n:=n) (by simp)) (-u)
  have hn := VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
    (innerₗ ℝ) (iteratedDeriv n g) (-u)
  change ‖𝓕 (iteratedDeriv n g) (-u)‖ ≤ _ at hn
  have hn' := hn.trans hb
  rw [he,norm_smul,norm_pow] at hn'
  have hc : ‖(2:ℂ)*Real.pi*I*(-u)‖=2*Real.pi*|u| := by
    simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  simp only [Complex.ofReal_neg] at hn'
  rw [hc] at hn'
  rw [Real.fourierInv_eq_fourier_neg]
  apply (le_div_iff₀ (pow_pos hu n)).mpr
  have hπ : (1:ℝ) ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  have hpow : |u|^n ≤ (2*Real.pi*|u|)^n := by
    gcongr
    exact le_mul_of_one_le_left hu.le hπ
  nlinarith [mul_le_mul_of_nonneg_right hpow (norm_nonneg (𝓕 g (-u)))]

open Complex Real Set MeasureTheory Filter Topology

lemma mellinInv_const_mul (σ : ℝ) (f : ℂ → ℂ) (a : ℂ) (x : ℝ) :
    mellinInv σ (fun s => a*f s) x=a*mellinInv σ f x := by
  simp [mellinInv,smul_eq_mul,Complex.real_smul,mul_left_comm,integral_const_mul,mul_assoc]

lemma mellinInv_term_riesz {σ y : ℝ} (hσ : 1≤σ) (hy : 0<y)
    (a : ℕ → ℂ) (n : ℕ) :
    mellinInv σ (fun s => LSeries.term a s n/(s*(s+1))) y=
      if n=0 then 0 else a n*rieszKernel ((n:ℝ)*y) := by
  by_cases hn : n=0
  · simp [hn,mellinInv]
  rw [if_neg hn]
  have hi := rieszKernel_mellinInv hσ (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hy)
  rw [←hi]
  simp only [mellinInv,LSeries.term_of_ne_zero hn,smul_eq_mul,Complex.real_smul]
  rw [mul_left_comm (a n) ((1/(2*π):ℝ):ℂ)]
  congr 1
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg n) hy.le]
  simp only [Complex.ofReal_natCast,Complex.cpow_neg]
  ring

lemma zz15 {σ y : ℝ} (hy : 0<y) (a : ℕ → ℂ) (n : ℕ) (t : ℝ) :
    ‖(y:ℂ)^(-((σ:ℂ)+t*I))*(LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖=
      (y^(-σ)*‖LSeries.term a (σ:ℂ) n‖)*‖1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))‖ := by
  simp only [norm_mul,norm_div,norm_one,Complex.norm_cpow_eq_rpow_re_of_pos hy,
    Complex.neg_re,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero,LSeries.norm_term_eq]
  ring

lemma riesz_inverse_integrand_summable {σ y : ℝ} (hσ : 1≤σ) (hy : 0<y)
    (a : ℕ → ℂ) (ha : LSeriesSummable a (σ:ℂ)) :
    (∀ n : ℕ, Integrable (fun t : ℝ => (y:ℂ)^(-((σ:ℂ)+t*I))*
        (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))))) ∧
    Summable (fun n : ℕ => ∫ t : ℝ, ‖(y:ℂ)^(-((σ:ℂ)+t*I))*
        (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖) := by
  have hc (n : ℕ) : Continuous (fun t : ℝ => (y:ℂ)^(-((σ:ℂ)+t*I))*
      (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))) := by
    have hz (t : ℝ) : (σ:ℂ)+t*I≠0 := by
      intro hh; have := congrArg Complex.re hh; simp at this; linarith
    have hz1 (t : ℝ) : (σ:ℂ)+t*I+1≠0 := by
      intro hh; have := congrArg Complex.re hh; simp at this; linarith
    have hd : Continuous (fun t : ℝ => ((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)) := by fun_prop
    have he : Continuous (fun t : ℝ => -((σ:ℂ)+t*I)) := by fun_prop
    apply (he.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hy.ne'))).mul
    apply Continuous.div _ hd (fun t => mul_ne_zero (hz t) (hz1 t))
    by_cases hn : n=0
    · simpa [hn] using (continuous_const : Continuous (fun _t : ℝ => (0:ℂ)))
    · simp only [LSeries.term_of_ne_zero hn]
      apply continuous_const.div
      · exact (show Continuous (fun t : ℝ => (σ:ℂ)+t*I) by fun_prop).const_cpow
          (.inl (Nat.cast_ne_zero.mpr hn))
      · intro t; exact Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr hn))
  have hnorm (n : ℕ) : Integrable (fun t : ℝ => ‖(y:ℂ)^(-((σ:ℂ)+t*I))*
      (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖) := by
    simp_rw [zz15 hy]
    exact (zz0d hσ).norm.const_mul _
  refine ⟨fun n => (integrable_norm_iff (hc n).aestronglyMeasurable).mp (hnorm n), ?_⟩
  simp_rw [zz15 hy,integral_const_mul]
  exact (ha.norm.mul_left (y^(-σ))).mul_right _

lemma mellinInv_LSeries_riesz {σ y : ℝ} (hσ : 1≤σ) (hy : 0<y)
    (a : ℕ → ℂ) (ha : LSeriesSummable a (σ:ℂ)) :
    mellinInv σ (fun s => LSeries a s/(s*(s+1))) y=
      ∑' n : ℕ, if n=0 then 0 else a n*rieszKernel ((n:ℝ)*y) := by
  obtain ⟨hi,hs⟩ := riesz_inverse_integrand_summable hσ hy a ha
  have he := integral_tsum_of_summable_integral_norm hi hs
  simp only [mellinInv,smul_eq_mul,Complex.real_smul]
  simp only [LSeries,←tsum_div_const,←tsum_mul_left]
  rw [←he,←tsum_mul_left]
  apply tsum_congr
  intro n
  exact mellinInv_term_riesz hσ hy a n

noncomputable def rieszSum (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n*(1-(n:ℂ)/(x:ℂ))

lemma rieszKernel_tsum_eq {x : ℝ} (hx : 0<x) (a : ℕ → ℂ) :
    (∑' n : ℕ, if n=0 then 0 else a n*rieszKernel ((n:ℝ)*(1/x)))=rieszSum a x := by
  classical
  rw [tsum_eq_sum (s:=Finset.Ioc 0 ⌊x⌋₊)]
  · apply Finset.sum_congr rfl
    intro n hn
    obtain ⟨hn0,hnx⟩ := Finset.mem_Ioc.mp hn
    have hn0' : (0:ℝ)<n := by exact_mod_cast hn0
    have hnx' : (n:ℝ)≤x := (Nat.le_floor_iff hx.le).mp hnx
    have hm0 : 0<(n:ℝ)*(1/x) := mul_pos hn0' (one_div_pos.mpr hx)
    have hm1 : (n:ℝ)*(1/x)≤1 := by rw [mul_one_div]; exact (div_le_one hx).mpr hnx'
    rw [if_neg (by omega : n≠0),rieszKernel,
      Set.indicator_of_mem (show (n:ℝ)*(1/x)∈Ioc (0:ℝ) 1 from ⟨hm0,hm1⟩)]
    push_cast
    ring
  · intro n hn
    by_cases hn0 : n=0
    · simp [hn0]
    have hnx : x<(n:ℝ) := by
      have hnot : ¬n≤⌊x⌋₊ := by intro h; exact hn (Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hn0,h⟩)
      exact lt_of_not_ge (fun h => hnot ((Nat.le_floor_iff hx.le).mpr h))
    have hm1 : ¬(n:ℝ)*(1/x)≤1 := by rw [mul_one_div]; exact not_le.mpr ((lt_div_iff₀ hx).mpr (by simpa using hnx))
    rw [if_neg hn0,rieszKernel,
      Set.indicator_of_notMem (show (n:ℝ)*(1/x)∉Ioc (0:ℝ) 1 from fun h => hm1 h.2),mul_zero]

lemma rieszSum_mellinInv {σ x : ℝ} (hσ : 1≤σ) (hx : 0<x)
    (a : ℕ → ℂ) (ha : LSeriesSummable a (σ:ℂ)) :
    mellinInv σ (fun s => LSeries a s/(s*(s+1))) (1/x)=rieszSum a x := by
  rw [mellinInv_LSeries_riesz hσ (one_div_pos.mpr hx) a ha,rieszKernel_tsum_eq hx]

open Complex Real Set MeasureTheory Filter Topology

noncomputable def poleRieszKernel (y : ℝ) : ℂ :=
  (1/2:ℂ)*((y:ℂ)^(-1:ℂ)*rieszKernel y-rieszKernel y)

lemma hasMellin_poleRieszKernel {s : ℂ} (hs : 1<s.re) :
    HasMellin poleRieszKernel s (1/((s-1)*s*(s+1))) := by
  have h₀ := zz0q (s:=s) (by linarith)
  have h₁ := zz0q (s:=s+(-1)) (by simp; linarith)
  have hshift : MellinConvergent (fun t : ℝ => (t:ℂ)^(-1:ℂ) • rieszKernel t) s :=
    MellinConvergent.cpow_smul.mpr h₁.1
  have hm := mellin_cpow_smul rieszKernel s (-1)
  have hh := hasMellin_sub hshift h₀.1
  rw [hm,h₁.2,h₀.2] at hh
  have hhalf := hasMellin_const_smul hh.1 (1/2:ℂ)
  rw [hh.2] at hhalf
  have he : (1/2:ℂ) • (1/((s+-1)*(s+-1+1))-1/(s*(s+1)))=
      1/((s-1)*s*(s+1)) := by
    have hs0 : s≠0 := by intro h; simp [h] at hs; norm_num at hs
    have hs1 : s-1≠0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
    have hs2 : s+1≠0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
    rw [show s+-1+1=s by ring,←sub_eq_add_neg]
    simp only [smul_eq_mul]
    field_simp [hs0,hs1,hs2]
    ring
  rw [he] at hhalf
  change HasMellin (fun t : ℝ => (1/2:ℂ)*((t:ℂ)^(-1:ℂ)*rieszKernel t-rieszKernel t)) s _
  simpa only [smul_eq_mul] using hhalf

lemma poleRieszKernel_continuousAt {y : ℝ} (hy : 0<y) :
    ContinuousAt poleRieszKernel y := by
  apply continuousAt_const.mul
  apply ContinuousAt.sub _ (zz0x hy)
  apply ContinuousAt.mul _ (zz0x hy)
  simp only [Complex.cpow_neg_one]
  have hr : ContinuousAt (fun t : ℝ => (t:ℂ)) y := Complex.continuous_ofReal.continuousAt
  exact hr.inv₀ (Complex.ofReal_ne_zero.mpr hy.ne')

lemma zz16 {σ : ℝ} (hσ : 1<σ) :
    VerticalIntegrable (fun s : ℂ => 1/((s-1)*s*(s+1))) σ := by
  have hn (t : ℝ) : ((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)≠0 := by
    apply mul_ne_zero
    · apply mul_ne_zero
      · intro h; have := congrArg Complex.re h; simp at this; linarith
      · intro h; have := congrArg Complex.re h; simp at this; linarith
    · intro h; have := congrArg Complex.re h; simp at this; linarith
  have hc : Continuous (fun t : ℝ => 1/(((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))) :=
    continuous_const.div (by fun_prop) hn
  apply ((zz0d hσ.le).norm.const_mul (1/(σ-1))).mono'
    hc.aestronglyMeasurable
  filter_upwards [] with t
  rw [norm_div,norm_one,norm_mul,norm_mul]
  have hl : σ-1 ≤ ‖(σ:ℂ)+t*I-1‖ := by simpa using Complex.re_le_norm ((σ:ℂ)+t*I-1)
  have hn0 : 0<‖(σ:ℂ)+t*I-1‖ := lt_of_lt_of_le (by linarith) hl
  have hh : 1/‖(σ:ℂ)+t*I-1‖ ≤ 1/(σ-1) := one_div_le_one_div_of_le (by linarith) hl
  simpa only [norm_div,norm_one,norm_mul,div_eq_mul_inv,mul_inv_rev,norm_inv,mul_assoc,mul_comm,mul_left_comm,one_mul,mul_one]
    using mul_le_mul_of_nonneg_right hh (norm_nonneg (1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))))

lemma poleRiesz_mellinInv {σ y : ℝ} (hσ : 1<σ) (hy : 0<y) :
    mellinInv σ (fun s : ℂ => 1/((s-1)*s*(s+1))) y=poleRieszKernel y := by
  have hm (t : ℝ) : mellin poleRieszKernel (σ+t*I)=1/((σ+t*I-1)*(σ+t*I)*(σ+t*I+1)) :=
    (hasMellin_poleRieszKernel (by simpa using hσ)).2
  have hf : VerticalIntegrable (mellin poleRieszKernel) σ := by
    unfold VerticalIntegrable
    simp_rw [hm]
    exact zz16 hσ
  rw [←mellinInv_mellin_eq σ poleRieszKernel hy
    (hasMellin_poleRieszKernel (by simpa using hσ)).1 hf (poleRieszKernel_continuousAt hy)]
  simp only [mellinInv,hm]

lemma poleRieszKernel_inv {x : ℝ} (hx : 1≤x) :
    poleRieszKernel (1/x)=((x/2-1+1/(2*x):ℝ):ℂ) := by
  have hx0 : 0<x := by linarith
  have hy : 0<1/x := one_div_pos.mpr hx0
  have hy1 : 1/x≤1 := (div_le_one hx0).mpr hx
  rw [poleRieszKernel,rieszKernel_eq_max hy,max_eq_left (by linarith : 0≤1-1/x)]
  simp only [Complex.cpow_neg_one,Complex.ofReal_div,Complex.ofReal_one,inv_div,div_one,
    Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat]
  have hn : (x:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hx0.ne'
  field_simp
  ring

lemma mellinInv_integrable {σ y : ℝ} (hy : 0<y) {f : ℂ → ℂ}
    (hf : VerticalIntegrable f σ) :
    Integrable (fun t : ℝ => (y:ℂ)^(-((σ:ℂ)+t*I))*f ((σ:ℂ)+t*I)) := by
  have he : Continuous (fun t : ℝ => -((σ:ℂ)+t*I)) := by fun_prop
  have hc := he.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hy.ne'))
  apply (hf.norm.const_mul (y^(-σ))).mono' (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards [] with t
  change ‖(y:ℂ)^(-((σ:ℂ)+t*I))*f ((σ:ℂ)+t*I)‖ ≤ y^(-σ)*‖f ((σ:ℂ)+t*I)‖
  simp only [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hy,Complex.neg_re,
    Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    mul_zero,zero_mul,sub_self,add_zero,le_refl]

lemma mellinInv_add_of_verticalIntegrable {σ y : ℝ} (hy : 0<y) {f g : ℂ → ℂ}
    (hf : VerticalIntegrable f σ) (hg : VerticalIntegrable g σ) :
    mellinInv σ (fun s => f s+g s) y=mellinInv σ f y+mellinInv σ g y := by
  simp only [mellinInv,smul_eq_mul,Complex.real_smul,mul_add]
  rw [integral_add (mellinInv_integrable hy hf) (mellinInv_integrable hy hg),mul_add]

open Complex Real Set MeasureTheory Filter Topology

open scoped FourierTransform

end LargePrimeGaps

end OAI

namespace OAI

namespace LargePrimeGaps

open Complex Real Set MeasureTheory Filter Topology

open Complex Filter Topology

open Complex Filter Topology MeasureTheory

open scoped FourierTransform

open Complex Real Set MeasureTheory Filter Topology

open Complex Real Set MeasureTheory Filter Topology

open Complex Real Set MeasureTheory Filter Topology

open scoped FourierTransform

noncomputable def logRieszVertical {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (σ t : ℝ) : ℂ := logRiesz (poleRemovedL χ) (σ+2*π*t*I)

lemma logRieszVertical_contDiff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1≤σ) : ContDiff ℝ ⊤ (logRieszVertical χ σ) := by
  have h : ∀ t : ℝ, AnalyticAt ℂ (logRiesz (poleRemovedL χ)) ((σ:ℂ)+(2*π*I)*(t:ℂ)) := by
    intro t
    apply zz0t
    simpa using hσ
  convert vertical_contDiff h using 1
  ext t
  dsimp [logRieszVertical]
  congr 1
  ring

lemma logRieszVertical_iteratedDeriv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1≤σ) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (logRieszVertical χ σ) t=
      ((2:ℂ)*π*I)^n*iteratedDeriv n (logRiesz (poleRemovedL χ)) (σ+2*π*t*I) := by
  have h : ∀ t : ℝ, AnalyticAt ℂ (logRiesz (poleRemovedL χ)) ((σ:ℂ)+(2*π*I)*(t:ℂ)) := by
    intro t
    apply zz0t
    simpa using hσ
  have he : logRieszVertical χ σ=(fun t : ℝ => logRiesz (poleRemovedL χ) ((σ:ℂ)+(2*π*I)*(t:ℂ))) := by
    ext t
    dsimp [logRieszVertical]
    congr 1
    ring
  simpa only [he,mul_assoc,mul_comm,mul_left_comm] using congrFun (vertical_iteratedDeriv h n) t

lemma logRieszVertical_bound (n : ℕ) :
    ∃ D : ℝ, 0<D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ σ t : ℝ, 1≤σ → σ≤2 →
        ‖iteratedDeriv n (logRieszVertical χ σ) t‖ ≤
          (D*((q:ℝ)+2)^(1/2:ℝ))*decayMajorant t := by
  obtain ⟨D,hD,hb⟩ := primitive_logRiesz_bound n
  refine ⟨(2*π)^n*D,by positivity,?_⟩
  intro q _ χ hp σ t hσ hσ2
  have he : (σ:ℂ)+2*π*t*I=(σ:ℂ)+I*((2*π*t:ℝ):ℂ) := by push_cast; ring
  rw [logRieszVertical_iteratedDeriv χ hσ,norm_mul,norm_pow,he]
  have hc : ‖(2:ℂ)*π*I‖=2*π := by simp [abs_of_pos pi_pos]
  rw [hc]
  have ht : (|2*π*t|+2)^(-(3/2:ℝ)) ≤ decayMajorant t := by
    dsimp [decayMajorant]
    apply Real.rpow_le_rpow_of_nonpos (by positivity)
    · rw [abs_mul,abs_mul,abs_of_pos pi_pos]
      norm_num
      nlinarith [abs_nonneg t,pi_gt_three]
    · norm_num
  calc
    _ ≤ (2*π)^n*(D*((q:ℝ)+2)^(1/2:ℝ)*(|2*π*t|+2)^(-(3/2:ℝ))) :=
      mul_le_mul_of_nonneg_left (hb q χ hp σ (2*π*t) hσ hσ2) (by positivity)
    _ ≤ (2*π)^n*(D*((q:ℝ)+2)^(1/2:ℝ)*decayMajorant t) := by gcongr
    _ = _ := by ring

lemma zz1b {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) {σ : ℝ} (hσ : 1≤σ) (hσ2 : σ≤2) (n : ℕ) :
    Integrable (iteratedDeriv n (logRieszVertical χ σ)) := by
  obtain ⟨D,hD,hb⟩ := logRieszVertical_bound n
  exact integrable_of_decay_bound
    ((logRieszVertical_contDiff χ hσ).continuous_iteratedDeriv n (by simp))
    (hb q χ hp σ · hσ hσ2)

lemma logRiesz_mellinInv_bound (n : ℕ) :
    ∃ D : ℝ, 0<D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ σ x : ℝ, 1≤σ → σ≤2 → 1<x →
        ‖mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)‖ ≤
          D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(Real.log x)^n := by
  obtain ⟨D,hD,hb⟩ := logRieszVertical_bound n
  let J : ℝ := ∫ t, decayMajorant t
  refine ⟨D*(|J|+1),by dsimp [J]; positivity,?_⟩
  intro q _ χ hp σ x hσ hσ2 hx
  have hx0 : 0<x := by linarith
  have hlog : 0<Real.log x := Real.log_pos hx
  have hi := zz1b χ hp hσ hσ2
  have hg := logRieszVertical_contDiff χ hσ
  have hb' : (∫ t, ‖iteratedDeriv n (logRieszVertical χ σ) t‖) ≤ D*((q:ℝ)+2)^(1/2:ℝ)*J :=
    integral_norm_le_of_decay_bound (hg.continuous_iteratedDeriv n (by simp)) (hb q χ hp σ · hσ hσ2)
  have hf := fourierInv_decay hg hi n hb' (u:=Real.log x) (by rwa [abs_of_pos hlog])
  rw [mellinInv_eq_fourierInv σ _ (one_div_pos.mpr hx0),norm_smul,
    Complex.norm_cpow_eq_rpow_re_of_pos (one_div_pos.mpr hx0)]
  have he : -(Real.log (1/x))=Real.log x := by simp
  rw [he]
  change (1/x)^(-σ)*‖𝓕⁻ (logRieszVertical χ σ) (Real.log x)‖ ≤ _
  rw [one_div,Real.inv_rpow hx0.le,←Real.rpow_neg hx0.le,neg_neg]
  have hJ : J ≤ |J|+1 := by linarith [le_abs_self J]
  have hfac : 0≤ D*((q:ℝ)+2)^(1/2:ℝ) := by positivity
  calc
    _ ≤ x^σ*(D*((q:ℝ)+2)^(1/2:ℝ)*J/|Real.log x|^n) := mul_le_mul_of_nonneg_left hf (by positivity)
    _ ≤ x^σ*(D*((q:ℝ)+2)^(1/2:ℝ)*(|J|+1)/(Real.log x)^n) := by
      rw [abs_of_pos hlog]
      gcongr
    _ = _ := by ring

open Complex Real Set MeasureTheory Filter Topology

noncomputable def primeCoefficients {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  χ (n:ZMod q)*(ArithmeticFunction.vonMangoldt n:ℂ)

noncomputable def characterMain {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ := by
  classical
  exact if χ=1 then 1 else 0

lemma characterMain_norm_le {q : ℕ} (χ : DirichletCharacter ℂ q) : ‖characterMain χ‖≤1 := by
  unfold characterMain
  split_ifs <;> norm_num

lemma primeCoefficients_summable {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1<s.re) :
    LSeriesSummable (primeCoefficients χ) s := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs

lemma primeCoefficients_norm_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖primeCoefficients χ n‖≤Real.log n := by
  rw [primeCoefficients,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)).trans
    ArithmeticFunction.vonMangoldt_le_log

lemma primeRiesz_identity {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1<s.re) :
    LSeries (primeCoefficients χ) s/(s*(s+1))=
      logRiesz (poleRemovedL χ) s+characterMain χ*(1/((s-1)*s*(s+1))) := by
  have he := primeLogDerivativeRegular_eq χ hs
  change primeLogDerivativeRegular χ s=LSeries (primeCoefficients χ) s-_ at he
  have hlog : logRiesz (poleRemovedL χ) s=primeLogDerivativeRegular χ s/(s*(s+1)) := rfl
  have hs0 : s≠0 := by intro h; simp [h] at hs; norm_num at hs
  have hs1 : s-1≠0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hs2 : s+1≠0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  rw [hlog,he,characterMain]
  split_ifs <;> field_simp <;> ring

lemma logRiesz_verticalIntegrable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) {σ : ℝ} (hσ : 1≤σ) (hσ2 : σ≤2) :
    VerticalIntegrable (logRiesz (poleRemovedL χ)) σ := by
  have hπ : (2*π:ℝ)≠0 := by positivity
  have hi := (zz1b χ hp hσ hσ2 0).comp_mul_left' (inv_ne_zero hπ)
  simp only [iteratedDeriv_zero] at hi
  have he : (fun t : ℝ => logRieszVertical χ σ ((2*π)⁻¹*t))=
      (fun t : ℝ => logRiesz (poleRemovedL χ) (σ+t*I)) := by
    ext t
    dsimp [logRieszVertical]
    congr 1
    push_cast
    field_simp
  rwa [he] at hi

lemma primeRiesz_mellinInv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) {σ x : ℝ} (hσ : 1<σ) (hσ2 : σ≤2) (hx : 0<x) :
    mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)=
      rieszSum (primeCoefficients χ) x-characterMain χ*poleRieszKernel (1/x) := by
  have he : rieszSum (primeCoefficients χ) x=
      mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)+characterMain χ*poleRieszKernel (1/x) := by
    rw [←rieszSum_mellinInv hσ.le hx _ (primeCoefficients_summable χ (by simpa using hσ))]
    calc
      _ = mellinInv σ (fun s => logRiesz (poleRemovedL χ) s+
          characterMain χ*(1/((s-1)*s*(s+1)))) (1/x) := by
        unfold mellinInv
        congr 1
        apply integral_congr_ae
        filter_upwards [] with t
        rw [primeRiesz_identity χ (by simpa using hσ)]
      _ = mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)+
          mellinInv σ (fun s => characterMain χ*(1/((s-1)*s*(s+1)))) (1/x) :=
        mellinInv_add_of_verticalIntegrable (one_div_pos.mpr hx)
          (logRiesz_verticalIntegrable χ hp hσ.le hσ2) ((zz16 hσ).const_mul _)
      _ = _ := by rw [mellinInv_const_mul,poleRiesz_mellinInv hσ (one_div_pos.mpr hx)]
  linear_combination -he

lemma primeRiesz_error_bound (n : ℕ) :
    ∃ D : ℝ, 0<D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ σ x : ℝ, 1<σ → σ≤2 → 1<x →
        ‖rieszSum (primeCoefficients χ) x-characterMain χ*(x:ℂ)/2‖ ≤
          D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(Real.log x)^n+1 := by
  obtain ⟨D,hD,hb⟩ := logRiesz_mellinInv_bound n
  refine ⟨D,hD,?_⟩
  intro q _ χ hp σ x hσ hσ2 hx
  have he := primeRiesz_mellinInv χ hp hσ hσ2 (by linarith : 0<x)
  rw [poleRieszKernel_inv hx.le] at he
  have he' : rieszSum (primeCoefficients χ) x-characterMain χ*(x:ℂ)/2=
      mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)+characterMain χ*((-1+1/(2*x):ℝ):ℂ) := by
    push_cast at he ⊢
    linear_combination -he
  rw [he']
  apply (norm_add_le _ _).trans
  apply add_le_add (hb q χ hp σ x hσ.le hσ2 hx)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have ht : |-1+1/(2*x)|≤1 := by
    rw [abs_le]
    have hx0 : 0<x := by linarith
    have ht0 : 0≤1/(2*x) := by positivity
    have ht1 : 1/(2*x)≤1 := (div_le_one (by positivity)).mpr (by linarith)
    constructor <;> linarith
  exact (mul_le_mul (characterMain_norm_le χ) ht (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)

open Complex Real Set MeasureTheory Filter Topology

noncomputable def weightedPrefix (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n∈Finset.Ioc 0 ⌊x⌋₊, ((x-(n:ℝ):ℝ):ℂ)*a n

lemma weightedPrefix_difference {x h : ℝ} (hh : 0≤h) (a : ℕ → ℂ) :
    weightedPrefix a (x+h)-weightedPrefix a x=
      (h:ℂ)*(∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n)+
      ∑ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n := by
  classical
  have hfloor : ⌊x⌋₊≤⌊x+h⌋₊ := Nat.floor_mono (by linarith)
  have he : Finset.Ioc 0 ⌊x+h⌋₊=Finset.Ioc 0 ⌊x⌋₊ ∪ Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊ := by
    ext n
    simp only [Finset.mem_Ioc,Finset.mem_union]
    omega
  have hd : Disjoint (Finset.Ioc 0 ⌊x⌋₊) (Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊) := by
    rw [Finset.disjoint_left]
    intro n h₁ h₂
    simp only [Finset.mem_Ioc] at h₁ h₂
    omega
  unfold weightedPrefix
  rw [he,Finset.sum_union hd]
  have hs : (∑ n∈Finset.Ioc 0 ⌊x⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n)=
      (h:ℂ)*(∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n)+
      ∑ n∈Finset.Ioc 0 ⌊x⌋₊, ((x-(n:ℝ):ℝ):ℂ)*a n := by
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    push_cast
    ring
  rw [hs]
  ring

lemma weightedPrefix_tail_bound {x h L : ℝ} (hx : 0≤x) (hh : 0≤h) (hL : 0≤L)
    (a : ℕ → ℂ) (ha : ∀ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, ‖a n‖≤L) :
    ‖∑ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n‖ ≤ (h+1)*(h*L) := by
  have hfloor : ⌊x⌋₊≤⌊x+h⌋₊ := Nat.floor_mono (by linarith)
  have hn (n : ℕ) (hn : n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊) :
      0≤x+h-(n:ℝ) ∧ x+h-(n:ℝ)≤h := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ioc.mp hn
    have hlo : x<(n:ℝ) := by
      have hn' : (⌊x⌋₊:ℝ)+1≤n := by exact_mod_cast h₁
      linarith [Nat.lt_floor_add_one x]
    have hup : (n:ℝ)≤x+h := (Nat.le_floor_iff (by linarith)).mp h₂
    constructor <;> linarith
  have hc : ((Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ) ≤ h+1 := by
    rw [Nat.card_Ioc,Nat.cast_sub hfloor]
    have hlo := Nat.lt_floor_add_one x
    have hup := Nat.floor_le (by linarith : 0≤x+h)
    linarith
  calc
    _ ≤ ∑ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, ‖((x+h-(n:ℝ):ℝ):ℂ)*a n‖ := norm_sum_le _ _
    _ ≤ ∑ _n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, h*L := by
      apply Finset.sum_le_sum
      intro n hn'
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn n hn').1]
      exact mul_le_mul (hn n hn').2 (ha n hn') (norm_nonneg _) hh
    _ = ((Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ)*(h*L) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (mul_nonneg hh hL)

lemma prefix_unsmoothing {x h L : ℝ} (hx : 0≤x) (hh : 0<h) (hL : 0≤L)
    (a : ℕ → ℂ) (δ : ℂ) (ha : ∀ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, ‖a n‖≤L) :
    ‖(∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n)-δ*(x:ℂ)‖ ≤
      (‖weightedPrefix a (x+h)-δ*((x+h:ℝ):ℂ)^2/2‖+
        ‖weightedPrefix a x-δ*(x:ℂ)^2/2‖)/h+(h+1)*L+‖δ‖*h/2 := by
  let T := ∑ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n
  let E (y : ℝ) := weightedPrefix a y-δ*(y:ℂ)^2/2
  have he : (h:ℂ)*((∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n)-δ*(x:ℂ))=
      (E (x+h)-E x)-T+δ*(h:ℂ)^2/2 := by
    have hd := weightedPrefix_difference (x:=x) hh.le a
    change weightedPrefix a (x+h)-weightedPrefix a x = _+T at hd
    dsimp [E]
    push_cast
    linear_combination -hd
  have hn : h*‖(∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n)-δ*(x:ℂ)‖ ≤
      (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2 := by
    calc
      _ = ‖(h:ℂ)*((∑ n∈Finset.Ioc 0 ⌊x⌋₊, a n)-δ*(x:ℂ))‖ := by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
      _ = ‖(E (x+h)-E x)-T+δ*(h:ℂ)^2/2‖ := congrArg norm he
      _ ≤ ‖E (x+h)-E x‖+‖T‖+‖δ*(h:ℂ)^2/2‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2 := by
        have hT : ‖T‖≤(h+1)*(h*L) := weightedPrefix_tail_bound hx hh.le hL a ha
        have hδ : ‖δ*(h:ℂ)^2/2‖=‖δ‖*h^2/2 := by
          simp [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
        rw [hδ]
        exact add_le_add (add_le_add (norm_sub_le _ _) hT) le_rfl
  have hd : h*((‖E (x+h)‖+‖E x‖)/h+(h+1)*L+‖δ‖*h/2)=
      (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2 := by field_simp
  dsimp [E] at hn hd
  apply (mul_le_mul_iff_left₀ hh).mp
  rw [mul_comm _ h, mul_comm _ h, hd]
  exact hn

open Complex Real Set MeasureTheory Filter Topology

lemma weightedPrefix_eq_mul_rieszSum (a : ℕ → ℂ) {x : ℝ} (hx : 0<x) :
    weightedPrefix a x=(x:ℂ)*rieszSum a x := by
  unfold weightedPrefix rieszSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hx0 : (x:ℂ)≠0 := by exact_mod_cast hx.ne'
  push_cast
  field_simp

lemma rpow_one_add_inv_log {x : ℝ} (hx : 1<x) :
    x^(1+1/Real.log x)=Real.exp 1*x := by
  have hx0 : 0<x := by linarith
  have hlog : Real.log x≠0 := (Real.log_pos hx).ne'
  rw [Real.rpow_add hx0,Real.rpow_one,Real.rpow_def_of_pos hx0]
  rw [mul_one_div_cancel hlog]
  ring

lemma primeWeighted_error_bound (a : ℝ) :
    ∃ D : ℝ, 0<D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ x : ℝ, 1<x → 1≤Real.log x →
        ‖weightedPrefix (primeCoefficients χ) x-characterMain χ*(x:ℂ)^2/2‖ ≤
          D*((q:ℝ)+2)^(1/2:ℝ)*x^2*(Real.log x)^(-a)+x := by
  obtain ⟨D,hD,hb⟩ := primeRiesz_error_bound ⌈a⌉₊
  refine ⟨D*Real.exp 1,by positivity,?_⟩
  intro q _ χ hp x hx hL
  have hx0 : 0<x := by linarith
  have hlog : 0<Real.log x := Real.log_pos hx
  have hσ : 1<1+1/Real.log x := by linarith [one_div_pos.mpr hlog]
  have hσ2 : 1+1/Real.log x≤2 := by
    have : 1/Real.log x≤1 := (div_le_one hlog).mpr hL
    linarith
  have he : weightedPrefix (primeCoefficients χ) x-characterMain χ*(x:ℂ)^2/2=
      (x:ℂ)*(rieszSum (primeCoefficients χ) x-characterMain χ*(x:ℂ)/2) := by
    rw [weightedPrefix_eq_mul_rieszSum _ hx0]
    ring
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx0]
  calc
    _ ≤ x*(D*((q:ℝ)+2)^(1/2:ℝ)*x^(1+1/Real.log x)/(Real.log x)^⌈a⌉₊+1) :=
      mul_le_mul_of_nonneg_left (hb q χ hp _ x hσ hσ2 hx) hx0.le
    _ = D*Real.exp 1*((q:ℝ)+2)^(1/2:ℝ)*x^2*(Real.log x)^(-(⌈a⌉₊:ℝ))+x := by
      rw [rpow_one_add_inv_log hx,Real.rpow_neg hlog.le,Real.rpow_natCast]
      ring
    _ ≤ _ := by
      have hn : a≤(⌈a⌉₊:ℝ) := Nat.le_ceil a
      gcongr

end LargePrimeGaps

end OAI

namespace OAI

namespace LargePrimeGaps

open Complex Real Set MeasureTheory Filter Topology

open Complex Filter Topology

open Complex Filter Topology MeasureTheory

open scoped FourierTransform

open Complex Real Set MeasureTheory Filter Topology

open Complex Real Set MeasureTheory Filter Topology

open Complex Real Set MeasureTheory Filter Topology

open scoped FourierTransform

open Complex Real Set MeasureTheory Filter Topology

open Complex Real Set MeasureTheory Filter Topology

open Complex Real Set MeasureTheory Filter Topology

lemma primeCharacterError_log_bound (A B : ℝ) (hA : 0<A) (hB : 0<B) :
    ∃ M : ℝ, 0<M ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ x : ℝ, 2≤x → 1≤Real.log x → (Real.log x)^(2*A+2)≤x →
        (q:ℝ)≤(Real.log x)^B →
        ‖primeCharacterError x χ‖≤M*x*(Real.log x)^(-A) := by
  obtain ⟨D,hD,hb⟩ := primeWeighted_error_bound (B+2*A+2)
  refine ⟨15*D+8,by positivity,?_⟩
  intro q _ χ hp x hx hL hpower hq
  let L := Real.log x
  let K := A+2
  let a := B+2*A+2
  let Q := ((q:ℝ)+2)^(1/2:ℝ)
  let h := x/L^K
  have hx0 : 0<x := by linarith
  have hx1 : 1<x := by linarith
  have hL0 : 0<L := lt_of_lt_of_le zero_lt_one hL
  have hK : 0<K := by dsimp [K]; linarith
  have ha : 0<a := by dsimp [a]; linarith
  have hpK : 0<L^K := Real.rpow_pos_of_pos hL0 _
  have hh0 : 0<h := div_pos hx0 hpK
  have hK1 : 1≤L^K := Real.one_le_rpow hL hK.le
  have hhx : h≤x := (div_le_self hx0.le hK1)
  have hKh : L^K≤x := by
    apply (Real.rpow_le_rpow_of_exponent_le hL (show K≤2*A+2 by dsimp [K]; linarith)).trans
    exact hpower
  have hh1 : 1≤h := (le_div_iff₀ hpK).mpr (by simpa using hKh)
  have hyx : x≤x+h := by linarith
  have hy : 1<x+h := by linarith
  have hy2 : x+h≤2*x := by linarith
  have hLy : L≤Real.log (x+h) := Real.log_le_log hx0 hyx
  have hLy1 : 1≤Real.log (x+h) := hL.trans hLy
  have hLy2 : Real.log (x+h)≤2*L := by
    calc
      _ ≤ Real.log (x^2) := Real.log_le_log (by linarith) (by nlinarith)
      _ = _ := by rw [Real.log_pow]; rfl
  have hQ0 : 0≤Q := by dsimp [Q]; positivity
  have hQ : Q≤3*L^B := by
    have hq2 : 1≤(q:ℝ)+2 := by have := Nat.cast_nonneg (α:=ℝ) q; linarith
    have hqpow : Q≤(q:ℝ)+2 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hq2 (show (1/2:ℝ)≤1 by norm_num)
    have hLB : 1≤L^B := Real.one_le_rpow hL hB.le
    linarith
  let E (y : ℝ) := ‖weightedPrefix (primeCoefficients χ) y-characterMain χ*(y:ℂ)^2/2‖
  have hEx : E x≤D*Q*x^2*L^(-a)+x := hb q χ hp x hx1 hL
  have hEy : E (x+h)≤4*D*Q*x^2*L^(-a)+2*x := by
    calc
      _ ≤ D*Q*(x+h)^2*(Real.log (x+h))^(-a)+(x+h) := hb q χ hp (x+h) hy hLy1
      _ ≤ D*Q*(2*x)^2*L^(-a)+2*x := by
        apply add_le_add _ hy2
        apply mul_le_mul _ (Real.rpow_le_rpow_of_nonpos hL0 hLy (neg_nonpos.mpr ha.le)) (by positivity) (by positivity)
        gcongr
      _ = _ := by ring
  have hcoeff (n : ℕ) (hn : n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊) :
      ‖primeCoefficients χ n‖≤2*L := by
    have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by have := (Finset.mem_Ioc.mp hn).1; omega)
    have hnx : (n:ℝ)≤x+h := (Nat.le_floor_iff (by linarith : 0≤x+h)).mp (Finset.mem_Ioc.mp hn).2
    exact (primeCoefficients_norm_le χ n).trans ((Real.log_le_log hn0 hnx).trans hLy2)
  have heq : primeCharacterError x χ=
      (∑ n∈Finset.Ioc 0 ⌊x⌋₊, primeCoefficients χ n)-characterMain χ*(x:ℂ) := by
    classical
    simp only [primeCharacterError,primeCharacterPrefix,primeCoefficients,characterMain]
    split_ifs <;> simp
  rw [heq]
  have hu := prefix_unsmoothing hx0.le hh0 (show 0≤2*L by positivity)
    (primeCoefficients χ) (characterMain χ) hcoeff
  change _≤(E (x+h)+E x)/h+(h+1)*(2*L)+‖characterMain χ‖*h/2 at hu
  have hδ : ‖characterMain χ‖*h/2≤h := by
    have := mul_le_mul_of_nonneg_right (characterMain_norm_le χ) hh0.le
    linarith
  have htail : (h+1)*(2*L)≤4*h*L := by nlinarith
  have herr : (E (x+h)+E x)/h ≤ 15*D*x*L^(-A)+3*x*L^(-A) := by
    calc
      _ ≤ (5*D*Q*x^2*L^(-a)+3*x)/h := by
        apply div_le_div_of_nonneg_right _ hh0.le
        linarith
      _ ≤ (5*D*(3*L^B)*x^2*L^(-a)+3*x)/h := by gcongr
      _ = (15*D*L^B*x^2*L^(-a)+3*x)/h := by ring
      _ = 15*D*x*L^(-A)+3*L^K := by
        dsimp [h]
        rw [div_eq_mul_inv,inv_div]
        have hr : L^B*L^(-a)*L^K=L^(-A) := by
          rw [←Real.rpow_add hL0,←Real.rpow_add hL0]
          congr 1
          dsimp [a,K]
          ring
        field_simp
        linear_combination 15*D*x*hr
      _ ≤ _ := by
        have ht : L^K≤x*L^(-A) := by
          calc
            _ = L^(2*A+2)*L^(-A) := by rw [←Real.rpow_add hL0]; congr 1; dsimp [K]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hpower (by positivity)
        nlinarith [ht]
  have hsmall : h≤x*L^(-A) := by
    dsimp [h]
    rw [div_eq_mul_inv,←Real.rpow_neg hL0.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL (show -K≤-A by dsimp [K]; linarith)) hx0.le
  have htail' : 4*h*L≤4*x*L^(-A) := by
    calc
      _ = 4*x*L^(1-K) := by
        dsimp [h]
        rw [div_eq_mul_inv,Real.rpow_sub hL0,Real.rpow_one]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hL (show 1-K≤-A by dsimp [K]; linarith)) (by positivity)
  calc
    _ ≤ (E (x+h)+E x)/h+(h+1)*(2*L)+‖characterMain χ‖*h/2 := hu
    _ ≤ (15*D*x*L^(-A)+3*x*L^(-A))+4*x*L^(-A)+x*L^(-A) :=
      add_le_add (add_le_add herr (htail.trans htail')) (hδ.trans hsmall)
    _ = _ := by ring

theorem siegelWalfisz : SiegelWalfisz := by
  intro A B hA hB
  obtain ⟨M,hM,hb⟩ := primeCharacterError_log_bound A B hA hB
  have hevent : ∀ᶠ x : ℝ in atTop, 2≤x ∧ 1≤Real.log x ∧ (Real.log x)^(2*A+2)≤x := by
    filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (Real.exp 1),
      zz0f (2*A+2) (by norm_num : (0:ℝ)<1)] with x hx hex hp
    refine ⟨hx,?_,by simpa only [Real.rpow_one] using hp⟩
    rw [←Real.log_exp (1:ℝ)]
    exact Real.log_le_log (Real.exp_pos _) hex
  obtain ⟨x₀,hx₀⟩ := eventually_atTop.mp hevent
  refine ⟨M,hM,max x₀ 2,by have := le_max_right x₀ (2:ℝ); linarith,?_⟩
  intro x hx d hd hdlog χ hχ
  let : NeZero d := ⟨ne_of_gt hd⟩
  obtain ⟨hx2,hlog,hpower⟩ := hx₀ x ((le_max_left _ _).trans hx)
  exact hb d χ hχ x hx2 hlog hpower hdlog

end LargePrimeGaps

end OAI

namespace OMA.Mo485166

open Finset

theorem even_cube_iff {n : ℕ} :
    (Even n ∧ ∃ k : ℕ, n = k ^ 3) ↔ ∃ t : ℕ, n = 8 * t ^ 3 := by
  constructor
  · rintro ⟨he, k, rfl⟩
    obtain ⟨t, rfl⟩ := (Nat.even_pow' (by decide : 3 ≠ 0)).mp he
    exact ⟨t, by ring⟩
  · rintro ⟨t, rfl⟩
    exact ⟨⟨4 * t ^ 3, by ring⟩, 2 * t, by ring⟩

open scoped Classical in
/-- Every proper prime power below `X` comes from a base at most `√X` and an exponent at most
`log₂ X`. -/
theorem card_proper_prime_powers_le (X : ℕ) :
    ((range (X + 1)).filter fun n ↦ ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ n = p ^ k).card
      ≤ X.sqrt * Nat.log 2 X := by
  classical
  let B := Icc 1 X.sqrt ×ˢ Icc 1 (Nat.log 2 X)
  have hs : (range (X + 1)).filter (fun n ↦ ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ n = p ^ k)
      ⊆ B.image (fun x ↦ x.1 ^ x.2) := by
    intro n hn
    obtain ⟨hn, p, k, hp, hk, rfl⟩ := mem_filter.mp hn
    have hpow : p ^ k ≤ X := by simpa [mem_range, Nat.lt_succ_iff] using hn
    have hp₂ := hp.two_le
    have hsq : p * p ≤ X := by
      simpa [pow_two] using (Nat.pow_le_pow_right hp.pos hk).trans hpow
    have hlog : k ≤ Nat.log 2 X :=
      Nat.le_log_of_pow_le (by decide) ((Nat.pow_le_pow_left hp₂ k).trans hpow)
    exact mem_image.mpr ⟨(p, k), mem_product.mpr
      ⟨mem_Icc.mpr ⟨hp.pos, Nat.le_sqrt.mpr hsq⟩, mem_Icc.mpr ⟨by omega, hlog⟩⟩, rfl⟩
  calc
    _ ≤ (B.image (fun x ↦ x.1 ^ x.2)).card := card_le_card hs
    _ ≤ B.card := card_image_le
    _ = _ := by simp [B, Nat.card_Icc]

section PrimeWeights

open ArithmeticFunction
open scoped ArithmeticFunction

/-- The von Mangoldt weighted count of ordered pairs with sum `n`. -/
noncomputable def vonMangoldtPairSum (n : ℕ) : ℝ :=
  ∑ a ∈ range (n + 1), Λ a * Λ (n - a)

/-- Without a prime pair, the count can only receive weight from proper prime powers. -/
theorem zz1g {n : ℕ}
    (hn : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q) :
    vonMangoldtPairSum n ≤ (2 * (n.sqrt : ℝ) * (Nat.log 2 n : ℝ)) * (Real.log n) ^ 2 := by
  classical
  let S := (range (n + 1)).filter (fun a ↦ ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ a = p ^ k)
  let T := S ∪ S.image (n - ·)
  have hT : T.card ≤ 2 * n.sqrt * Nat.log 2 n := by
    have hs : S.card ≤ n.sqrt * Nat.log 2 n := card_proper_prime_powers_le n
    have ht : (S.image (n - ·)).card ≤ S.card := card_image_le
    have hu : T.card ≤ S.card + (S.image (n - ·)).card := card_union_le _ _
    rw [mul_assoc]
    omega
  have hTsub : T ⊆ range (n + 1) := by
    intro a ha
    rcases mem_union.mp ha with ha | ha
    · exact (mem_filter.mp ha).1
    · obtain ⟨b, _, rfl⟩ := mem_image.mp ha
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _))
  have hproper {a : ℕ} (ha : a ≤ n) (hpw : IsPrimePow a) (hnp : ¬ a.Prime) : a ∈ S := by
    obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff a).mp hpw
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ha), p, k, hp, ?_, hpk.symm⟩
    have hk₁ : k ≠ 1 := by
      rintro rfl
      exact hnp (by simpa [← hpk] using hp)
    omega
  have hsupp (a : ℕ) (ha : a ∈ range (n + 1)) (haT : a ∉ T) : Λ a * Λ (n - a) = 0 := by
    by_contra hne
    have hap : IsPrimePow a := vonMangoldt_ne_zero_iff.mp (left_ne_zero_of_mul hne)
    have hbp : IsPrimePow (n - a) := vonMangoldt_ne_zero_iff.mp (right_ne_zero_of_mul hne)
    have haLe := Nat.le_of_lt_succ (mem_range.mp ha)
    by_cases hprime : a.Prime
    · have hbNot : ¬ (n - a).Prime := fun hb ↦ hn ⟨a, n - a, hprime, hb, by omega⟩
      have hbS := hproper (Nat.sub_le n a) hbp hbNot
      exact haT (mem_union.mpr (Or.inr (mem_image.mpr ⟨n - a, hbS, by omega⟩)))
    · exact haT (mem_union.mpr (Or.inl (hproper haLe hap hprime)))
  have hlog {a : ℕ} (ha : a ≤ n) : Λ a ≤ Real.log n := by
    refine vonMangoldt_le_log.trans ?_
    by_cases ha₀ : a = 0
    · simpa [ha₀] using Real.log_natCast_nonneg n
    · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero ha₀) (by exact_mod_cast ha)
  calc
    vonMangoldtPairSum n = ∑ a ∈ T, Λ a * Λ (n - a) := (sum_subset hTsub hsupp).symm
    _ ≤ T.card • (Real.log n) ^ 2 := by
      refine sum_le_card_nsmul _ _ _ fun a ha ↦ ?_
      have haLe := Nat.le_of_lt_succ (mem_range.mp (hTsub ha))
      simpa only [pow_two] using
        mul_le_mul (hlog haLe) (hlog (Nat.sub_le n a))
          vonMangoldt_nonneg (Real.log_natCast_nonneg n)
    _ = (T.card : ℝ) * (Real.log n) ^ 2 := by rw [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hT) (sq_nonneg _)

open Filter
open scoped Asymptotics

/-- The contribution allowed by the proper prime power bound is eventually less than any
positive multiple of `n`. -/
theorem zz1h {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (2 * (n.sqrt : ℝ) * (Nat.log 2 n : ℝ)) * (Real.log n) ^ 2 < ε * n := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ho : (fun x : ℝ ↦ (Real.log x) ^ (3 : ℕ)) =o[atTop] Real.sqrt := by
    simpa only [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, ← Real.sqrt_eq_rpow] using
      isLittleO_log_rpow_rpow_atTop (3 : ℝ) (s := 1 / 2) (by norm_num)
  have hsmall := (ho.comp_tendsto tendsto_natCast_atTop_atTop).bound
    (c := ε * Real.log 2 / 4) (by positivity)
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℕ)] with n hn hn₁
  simp only [Function.comp_apply, Real.norm_of_nonneg (pow_nonneg (Real.log_natCast_nonneg n) _),
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hn
  have hlog : (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 := by
    apply (le_div_iff₀ h₂).mpr
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0))
  calc
    _ ≤ (2 * Real.sqrt n * (Real.log n / Real.log 2)) * (Real.log n) ^ 2 := by
      gcongr
      exact Real.nat_sqrt_le_real_sqrt
    _ = (2 / Real.log 2) * Real.sqrt n * (Real.log n) ^ 3 := by ring
    _ ≤ (2 / Real.log 2) * Real.sqrt n * (ε * Real.log 2 / 4 * Real.sqrt n) := by gcongr
    _ = ε * (n : ℝ) / 2 := by
      calc
        _ = ε * (Real.sqrt n) ^ 2 / 2 := by field_simp; ring
        _ = _ := by rw [Real.sq_sqrt (by positivity)]
    _ < _ := by linarith [mul_pos hε (show (0 : ℝ) < (n : ℝ) by exact_mod_cast hn₁)]

end PrimeWeights

section FiniteFourier

variable {m : ℕ} [NeZero m]

/-- Additive-character orthogonality in the normalization with counting measure. -/
theorem sum_stdAddChar_mul (r : ZMod m) :
    ∑ a : ZMod m, ZMod.stdAddChar (r * a) = if r = 0 then (m : ℂ) else 0 := by
  by_cases hr : r = 0
  · subst r
    simp [ZMod.card, nsmul_eq_mul]
  · rw [if_neg hr]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar m hr)

theorem sum_weighted_stdAddChar {α : Type*} (s : Finset α) (w : α → ℂ) (f : α → ZMod m) :
    (∑ a : ZMod m, ∑ i ∈ s, w i * ZMod.stdAddChar (f i * a)) =
      (m : ℂ) * ∑ i ∈ s, if f i = 0 then w i else 0 := by
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← mul_sum, sum_stdAddChar_mul]
  split_ifs <;> ring

noncomputable def phaseSum {α : Type*} (s : Finset α) (f : α → ZMod m) (w : α → ℂ)
    (a : ZMod m) : ℂ :=
  ∑ i ∈ s, w i * ZMod.stdAddChar (f i * a)

/-- Summing the product of three Fourier sums counts exactly the weighted residue triples
with `f i + g j = h k`. -/
theorem sum_triple_phaseSum {α β γ : Type*} (s : Finset α) (t : Finset β) (u : Finset γ)
    (f : α → ZMod m) (g : β → ZMod m) (h : γ → ZMod m)
    (w : α → ℂ) (v : β → ℂ) (z : γ → ℂ) :
    (∑ a : ZMod m, phaseSum s f w a * phaseSum t g v a * phaseSum u h z (-a)) =
      (m : ℂ) * ∑ i ∈ s, ∑ j ∈ t, ∑ k ∈ u, if f i + g j = h k then w i * v j * z k else 0 := by
  calc
    _ = ∑ a : ZMod m, ∑ x ∈ (s ×ˢ t) ×ˢ u,
        (w x.1.1 * v x.1.2 * z x.2) * ZMod.stdAddChar ((f x.1.1 + g x.1.2 - h x.2) * a) := by
      refine sum_congr rfl fun a _ ↦ ?_
      simp only [phaseSum, sum_product]
      rw [sum_mul, sum_mul]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [mul_assoc, sum_mul, mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      have harg : (f i + g j - h k) * a = f i * a + g j * a + h k * (-a) := by ring
      rw [harg, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
      ring
    _ = _ := by
      rw [sum_weighted_stdAddChar]
      simp only [sum_product, sub_eq_zero]

end FiniteFourier

section WeylDifferencing

open scoped ComplexConjugate

variable {α : Type*} [AddGroup α] [Fintype α]

noncomputable def correlation (f : α → ℂ) (h x : α) : ℂ := f (x + h) * conj (f x)

end WeylDifferencing

section CompleteCubicSums

open scoped ComplexConjugate

theorem natCast_add_eq_iff_of_lt {m a b c : ℕ} (hab : a + b < m) (hc : c < m) :
    (a : ZMod m) + (b : ZMod m) = (c : ZMod m) ↔ a + b = c := by
  rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff]
  change (a + b) % m = c % m ↔ _
  rw [Nat.mod_eq_of_lt hab, Nat.mod_eq_of_lt hc]

variable {m : ℕ} [NeZero m]

end CompleteCubicSums

section CubePairCount

open scoped ArithmeticFunction

private theorem sum_truncated_mangoldtPairs {n X : ℕ} (hn : n ≤ X) :
    (∑ a ∈ range (X + 1), ∑ b ∈ range (X + 1),
        if a + b = n then (Λ a : ℂ) * (Λ b : ℂ) else 0) = (vonMangoldtPairSum n : ℂ) := by
  have hinner (a : ℕ) :
      (∑ b ∈ range (X + 1), if a + b = n then (Λ a : ℂ) * (Λ b : ℂ) else 0) =
        if a ≤ n then (Λ a : ℂ) * (Λ (n - a) : ℂ) else 0 := by
    by_cases ha : a ≤ n
    · rw [if_pos ha, sum_eq_single_of_mem (n - a) (mem_range.mpr (by omega))]
      · rw [if_pos (by omega)]
      · intro b _ hb
        rw [if_neg (by omega)]
    · rw [if_neg ha]
      exact sum_eq_zero fun b _ ↦ if_neg (by omega)
  have hfilter : (range (X + 1)).filter (· ≤ n) = range (n + 1) := by
    ext a
    simp only [mem_filter, mem_range]
    omega
  simp_rw [hinner]
  rw [← sum_filter, hfilter]
  simp [vonMangoldtPairSum]

/-- The exact discrete Fourier expression for the weighted Goldbach count over a set of
cube roots. The modulus bound excludes wraparound. -/
theorem sum_cube_mangoldt_phaseSum {m X : ℕ} [NeZero m] (hm : 2 * X < m)
    (roots : Finset ℕ) (hroots : ∀ k ∈ roots, 8 * k ^ 3 ≤ X) :
    (∑ a : ZMod m,
      (phaseSum (range (X + 1)) (fun n : ℕ ↦ (n : ZMod m)) (fun n ↦ (Λ n : ℂ)) a) ^ 2 *
        phaseSum roots (fun k ↦ ((8 * k ^ 3 : ℕ) : ZMod m)) (fun _ ↦ 1) (-a)) =
      (m : ℂ) * ∑ k ∈ roots, (vonMangoldtPairSum (8 * k ^ 3) : ℂ) := by
  let I := range (X + 1)
  let F (i j k : ℕ) : ℂ := if (i : ZMod m) + (j : ZMod m) = ((8 * k ^ 3 : ℕ) : ZMod m) then
      (Λ i : ℂ) * (Λ j : ℂ) * 1 else 0
  simp_rw [pow_two]
  rw [sum_triple_phaseSum]
  change (m : ℂ) * (∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ roots, F i j k) = _
  congr 1
  calc
    _ = ∑ i ∈ I, ∑ k ∈ roots, ∑ j ∈ I, F i j k := sum_congr rfl fun _ _ ↦ sum_comm
    _ = ∑ k ∈ roots, ∑ i ∈ I, ∑ j ∈ I, F i j k := sum_comm
    _ = _ := by
      refine sum_congr rfl fun k hk ↦ ?_
      rw [← sum_truncated_mangoldtPairs (hroots k hk)]
      refine sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ ?_
      have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
      have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
      have hk' := hroots k hk
      simp only [F, mul_one, natCast_add_eq_iff_of_lt (by omega : i + j < m)
        (by omega : 8 * k ^ 3 < m)]

end CubePairCount

end OMA.Mo485166

namespace OMA.Mo485166

open Finset
open scoped ComplexConjugate

private def shiftLower (a h : ℤ) : ℤ := max a (a - h)
private def shiftUpper (b h : ℤ) : ℤ := min b (b - h)

private theorem mem_shiftInterval {a b h x : ℤ} :
    x ∈ Icc (shiftLower a h) (shiftUpper b h) ↔
      x ∈ Icc a b ∧ x + h ∈ Icc a b := by
  simp only [shiftLower, shiftUpper, mem_Icc, max_le_iff, le_min_iff]
  omega

/-- A square of an interval sum, decomposed by the difference of the two indices. -/
theorem norm_interval_sum_sq_le (a b : ℤ) (f : ℤ → ℂ) :
    ‖∑ x ∈ Icc a b, f x‖ ^ 2 ≤
      ∑ h ∈ Icc (a - b) (b - a),
        ‖∑ x ∈ Icc (shiftLower a h) (shiftUpper b h), f (x + h) * conj (f x)‖ := by
  have hsum : (∑ x ∈ Icc a b, f x) * conj (∑ x ∈ Icc a b, f x) =
      ∑ h ∈ Icc (a - b) (b - a),
        ∑ x ∈ Icc (shiftLower a h) (shiftUpper b h), f (x + h) * conj (f x) := by
    rw [map_sum, sum_mul]
    simp_rw [mul_sum]
    let F (v : ℤ × ℤ) := f v.1 * conj (f v.2)
    change (∑ x ∈ Icc a b, ∑ y ∈ Icc a b, F (x, y)) = _
    rw [← sum_product (f := F), sum_sigma']
    refine sum_bij (fun v (_ : v ∈ Icc a b ×ˢ Icc a b) ↦
      (⟨v.1 - v.2, v.2⟩ : Σ _ : ℤ, ℤ)) ?_ ?_ ?_ ?_
    · intro v hv
      obtain ⟨h₁, h₂⟩ := mem_product.mp hv
      refine mem_sigma.mpr ⟨mem_Icc.mpr ?_, mem_shiftInterval.mpr ⟨h₂, ?_⟩⟩
      · change a - b ≤ v.1 - v.2 ∧ v.1 - v.2 ≤ b - a
        have := mem_Icc.mp h₁
        have := mem_Icc.mp h₂
        omega
      · change v.2 + (v.1 - v.2) ∈ Icc a b
        simpa using h₁
    · rintro ⟨u, v⟩ _ ⟨u', v'⟩ _ h
      have hh := Sigma.mk.inj_iff.mp h
      have h₂ : v = v' := eq_of_heq hh.2
      exact Prod.ext (by have := hh.1; dsimp at this; omega) h₂
    · rintro ⟨h, x⟩ hv
      obtain ⟨hx₁, hx₂⟩ := mem_shiftInterval.mp (mem_sigma.mp hv).2
      exact ⟨(x + h, x), mem_product.mpr ⟨hx₂, hx₁⟩, by simp⟩
    · intro v _
      have hv : v.2 + (v.1 - v.2) = v.1 := by omega
      simp [F, hv]
  calc
    _ = ‖(∑ x ∈ Icc a b, f x) * conj (∑ x ∈ Icc a b, f x)‖ := by
      rw [norm_mul, Complex.norm_conj, pow_two]
    _ = _ := by rw [hsum]
    _ ≤ _ := norm_sum_le _ _

/-- Two differencing steps on an incomplete interval; the outer factor counts only
the allowed shifts, regardless of the modulus of the original phase. -/
theorem norm_interval_sum_four_le (a b : ℤ) (f : ℤ → ℂ) :
    ‖∑ x ∈ Icc a b, f x‖ ^ 4 ≤
      ((Icc (a - b) (b - a)).card : ℝ) *
        ∑ h ∈ Icc (a - b) (b - a), ∑ k ∈ Icc (a - b) (b - a),
          ‖∑ x ∈ Icc (shiftLower (shiftLower a h) k) (shiftUpper (shiftUpper b h) k),
              (f (x + k + h) * conj (f (x + k))) * conj (f (x + h) * conj (f x))‖ := by
  let S := Icc (a - b) (b - a)
  let g (h x : ℤ) := f (x + h) * conj (f x)
  calc
    _ = (‖∑ x ∈ Icc a b, f x‖ ^ 2) ^ 2 := by ring
    _ ≤ (∑ h ∈ S, ‖∑ x ∈ Icc (shiftLower a h) (shiftUpper b h), g h x‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (norm_interval_sum_sq_le a b f) _
    _ ≤ (S.card : ℝ) * ∑ h ∈ S, ‖∑ x ∈ Icc (shiftLower a h) (shiftUpper b h), g h x‖ ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun h _ ↦ ?_) (by positivity)
      refine (norm_interval_sum_sq_le (shiftLower a h) (shiftUpper b h) (g h)).trans ?_
      apply sum_le_sum_of_subset_of_nonneg
      · intro k hk
        have hh₁ : a ≤ shiftLower a h := le_max_left _ _
        have hh₂ : shiftUpper b h ≤ b := min_le_left _ _
        have hk₁ := mem_Icc.mp hk
        exact mem_Icc.mpr ⟨by omega, by omega⟩
      · intros
        positivity

variable {m : ℕ} [NeZero m]

/-- A linear additive-character sum on an integer interval. -/
theorem norm_interval_linear_phase_le (a b : ℤ) (c d : ZMod m) :
    ‖∑ x ∈ Icc a b, ZMod.stdAddChar (c * (x : ZMod m) + d)‖ ≤
      if c = 0 then ((Icc a b).card : ℝ)
      else min ((Icc a b).card : ℝ) (2 / ‖ZMod.stdAddChar c - 1‖) := by
  have hu (x : ZMod m) : ‖ZMod.stdAddChar x‖ = 1 := by
    rw [ZMod.stdAddChar_apply, Circle.norm_coe]
  have htriv :
      ‖∑ x ∈ Icc a b, ZMod.stdAddChar (c * (x : ZMod m) + d)‖ ≤ ((Icc a b).card : ℝ) := by
    simpa only [hu, sum_const, nsmul_eq_mul, mul_one] using
      (norm_sum_le (Icc a b) (fun x : ℤ ↦ ZMod.stdAddChar (c * (x : ZMod m) + d)))
  by_cases hc : c = 0
  · rwa [if_pos hc]
  rw [if_neg hc]
  refine le_min htriv ?_
  let z := ZMod.stdAddChar c
  have hz : z ≠ 1 := by
    intro he
    apply hc
    apply ZMod.injective_stdAddChar
    simpa [z] using he
  rw [Int.Icc_eq_finset_map, sum_map]
  simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply]
  have hf (i : ℕ) : ZMod.stdAddChar (c * ((a + i : ℤ) : ZMod m) + d) =
      ZMod.stdAddChar (c * (a : ZMod m) + d) * z ^ i := by
    rw [show c * ((a + i : ℤ) : ZMod m) + d =
        (c * (a : ZMod m) + d) + i • c by push_cast; rw [nsmul_eq_mul]; ring,
      AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow]
  simp_rw [hf, ← mul_sum, norm_mul, hu, one_mul, geom_sum_eq hz, norm_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  have hz₁ : ‖z‖ = 1 := hu c
  calc
    _ ≤ ‖z ^ (b + 1 - a).toNat‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by simp [norm_pow, hz₁, one_add_one_eq_two]

/-- Weyl differencing bounds a cubic sum by geometric sums with slopes `6 c h k`. -/
theorem norm_interval_cubic_sum_four_le (a b : ℤ) (c : ZMod m) :
    ‖∑ x ∈ Icc a b, ZMod.stdAddChar (c * (x : ZMod m) ^ 3)‖ ^ 4 ≤
      ((Icc (a - b) (b - a)).card : ℝ) *
        ∑ h ∈ Icc (a - b) (b - a), ∑ k ∈ Icc (a - b) (b - a),
          let d := 6 * c * (h : ZMod m) * (k : ZMod m)
          if d = 0 then ((Icc a b).card : ℝ)
          else min ((Icc a b).card : ℝ) (2 / ‖ZMod.stdAddChar d - 1‖) := by
  refine (norm_interval_sum_four_le a b _).trans ?_
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun h _ ↦ sum_le_sum fun k _ ↦ ?_) (by positivity)
  let a' := shiftLower (shiftLower a h) k
  let b' := shiftUpper (shiftUpper b h) k
  let d := 6 * c * (h : ZMod m) * (k : ZMod m)
  let e := 3 * c * (h : ZMod m) * (k : ZMod m) * ((h : ZMod m) + (k : ZMod m))
  have hconj (x : ZMod m) : conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
    rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  change ‖∑ x ∈ Icc a' b',
      (ZMod.stdAddChar (c * ((x + k + h : ℤ) : ZMod m) ^ 3) *
        conj (ZMod.stdAddChar (c * ((x + k : ℤ) : ZMod m) ^ 3))) *
          conj (ZMod.stdAddChar (c * ((x + h : ℤ) : ZMod m) ^ 3) *
            conj (ZMod.stdAddChar (c * (x : ZMod m) ^ 3)))‖ ≤ _
  have heq (x : ℤ) :
      (ZMod.stdAddChar (c * ((x + k + h : ℤ) : ZMod m) ^ 3) *
        conj (ZMod.stdAddChar (c * ((x + k : ℤ) : ZMod m) ^ 3))) *
          conj (ZMod.stdAddChar (c * ((x + h : ℤ) : ZMod m) ^ 3) *
            conj (ZMod.stdAddChar (c * (x : ZMod m) ^ 3))) =
      ZMod.stdAddChar (d * (x : ZMod m) + e) := by
    simp only [hconj, ← AddChar.map_add_eq_mul, Int.cast_add, d, e]
    congr 1
    ring
  simp_rw [heq]
  refine (norm_interval_linear_phase_le a' b' d e).trans ?_
  have hcard : (Icc a' b').card ≤ (Icc a b).card := by
    apply card_le_card
    intro x hx
    exact (mem_shiftInterval.mp (mem_shiftInterval.mp hx).1).1
  change (if d = 0 then _ else _) ≤ (if d = 0 then _ else _)
  split_ifs <;> gcongr

end OMA.Mo485166

namespace OMA.Mo485166

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- The additive character summed over the reduced residues modulo `q`. -/
noncomputable def reducedResidueSum (q : ℕ) [NeZero q] (n : ℕ) : ℂ :=
  ∑ a ∈ (range q).filter (Nat.Coprime · q), ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q))

private theorem sum_moebius_divisors_indicator (n : ℕ) :
    (∑ d ∈ n.divisors, μ d) = if n = 1 then 1 else 0 := by
  rw [← coe_zeta_mul_apply, coe_zeta_mul_moebius, one_apply]

private theorem sum_dvd_mul_range {α : Type*} [AddCommMonoid α]
    (d r : ℕ) (hd : 0 < d) (f : ℕ → α) :
    (∑ a ∈ (range (d * r)).filter (d ∣ ·), f a) =
      ∑ b ∈ range r, f (d * b) := by
  symm
  refine sum_bij (fun b _ ↦ d * b) ?_ ?_ ?_ ?_
  · intro b hb
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hb) hd),
      dvd_mul_right d b⟩
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hd hab
  · intro a ha
    obtain ⟨k, rfl⟩ := (mem_filter.mp ha).2
    exact ⟨k, mem_range.mpr (Nat.lt_of_mul_lt_mul_left (mem_range.mp (mem_filter.mp ha).1)), rfl⟩
  · simp

private theorem sum_stdAddChar_multiples (d r : ℕ) [NeZero (d * r)] (n : ℕ) :
    (∑ a ∈ (range (d * r)).filter (d ∣ ·), ZMod.stdAddChar ((a : ZMod (d * r)) * (n : ZMod (d * r)))) =
      if r ∣ n then (r : ℂ) else 0 := by
  have hd : 0 < d := by
    have h := NeZero.ne (d * r)
    by_contra! hn
    simp [Nat.eq_zero_of_le_zero hn] at h
  rw [sum_dvd_mul_range d r hd]
  let z := ZMod.stdAddChar ((d : ZMod (d * r)) * (n : ZMod (d * r)))
  have hzpow (b : ℕ) : ZMod.stdAddChar (((d * b : ℕ) : ZMod (d * r)) * (n : ZMod (d * r))) = z ^ b := by
    dsimp [z]
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, Nat.cast_mul]
    congr 1
    ring
  simp_rw [hzpow]
  have hzr : z ^ r = 1 := by
    rw [← hzpow]
    simp
  have hzne : z = 1 ↔ r ∣ n := by
    have hcast : (d : ZMod (d * r)) * (n : ZMod (d * r)) = 0 ↔ r ∣ n := by
      rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      exact Nat.mul_dvd_mul_iff_left hd
    rw [← hcast]
    change ZMod.stdAddChar (N := d * r) _ = 1 ↔ _
    rw [← (ZMod.stdAddChar (N := d * r)).map_zero_eq_one]
    exact ZMod.injective_stdAddChar.eq_iff
  by_cases h : r ∣ n
  · simp [h, hzne.mpr h]
  · rw [if_neg h, geom_sum_eq (h ∘ hzne.mp), hzr, sub_self, zero_div]

/-- The divisor formula for the sum of the additive character over reduced residues. -/
theorem zz1m (q : ℕ) [NeZero q] (n : ℕ) :
    reducedResidueSum q n =
      ∑ d ∈ q.divisors, if (q / d) ∣ n then (μ d : ℂ) * (q / d : ℕ) else 0 := by
  classical
  have hq := NeZero.ne q
  have hfilter (a : ℕ) :
      (if a.Coprime q then (1 : ℂ) else 0) =
        ∑ d ∈ q.divisors, if d ∣ a then (μ d : ℂ) else 0 := by
    rw [← sum_filter]
    have heq : q.divisors.filter (· ∣ a) = (a.gcd q).divisors := by
      ext d
      simp [Nat.mem_divisors, Nat.dvd_gcd_iff, (Nat.gcd_ne_zero_right hq), hq,
        and_comm]
    rw [heq, ← Int.cast_sum, sum_moebius_divisors_indicator]
    simp only [Nat.coprime_iff_gcd_eq_one]
    split_ifs <;> simp
  have hexpand : reducedResidueSum q n =
      ∑ a ∈ range q, (if a.Coprime q then (1 : ℂ) else 0) * ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q)) := by
    unfold reducedResidueSum
    rw [sum_filter]
    exact sum_congr rfl fun a _ ↦ by split_ifs <;> simp
  rw [hexpand]
  simp_rw [hfilter, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun d hd ↦ ?_
  have hweight (a : ℕ) :
      (if d ∣ a then (μ d : ℂ) else 0) * ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q)) =
        (μ d : ℂ) * (if d ∣ a then ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q)) else 0) := by
    split_ifs <;> simp
  simp_rw [hweight, ← mul_sum, ← sum_filter]
  have heq := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  have hs : (∑ a ∈ (range q).filter (d ∣ ·), ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q))) =
      if (q / d) ∣ n then ((q / d : ℕ) : ℂ) else 0 := by
    generalize hr : q / d = r at heq ⊢
    subst q
    exact sum_stdAddChar_multiples d r n
  rw [hs, mul_ite, mul_zero]

theorem reducedResidueSum_coprime (q a : ℕ) [NeZero q] (ha : a.Coprime q) :
    reducedResidueSum q a = (μ q : ℂ) := by
  rw [zz1m, sum_eq_single_of_mem q (Nat.mem_divisors_self q (NeZero.ne q))]
  · simp [Nat.div_self (NeZero.pos q)]
  · intro d hd hne
    have h := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    have hnd : ¬ q / d ∣ a := by
      intro hdvd
      have hqDvd : q / d ∣ q := ⟨d, h.symm.trans (mul_comm _ _)⟩
      have hone : q / d ∣ 1 := by simpa [ha.gcd_eq_one] using Nat.dvd_gcd hdvd hqDvd
      rw [Nat.dvd_one.mp hone, mul_one] at h
      exact hne h
    rw [if_neg hnd]

/-- On squarefree moduli the cubic and linear arguments have the same reduced residue sum. -/
theorem reducedResidueSum_evenCube (q t : ℕ) [NeZero q] (hq : Squarefree q) :
    reducedResidueSum q (8 * t ^ 3) = reducedResidueSum q (8 * t) := by
  rw [zz1m, zz1m]
  refine sum_congr rfl fun d hd ↦ ?_
  have h : q / d ∣ q :=
    ⟨d, (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)).symm.trans (mul_comm _ _)⟩
  have hs : Squarefree (q / d) := hq.squarefree_of_dvd h
  have heq : q / d ∣ 8 * t ^ 3 ↔ q / d ∣ 8 * t := by
    constructor
    · intro ht
      apply (hs.dvd_pow_iff_dvd (by decide : 3 ≠ 0)).mp
      exact ht.trans ⟨64, by ring⟩
    · intro ht
      exact ht.trans ⟨t ^ 2, by ring⟩
  simp only [heq]

private theorem sum_stdAddChar_range_mul (q : ℕ) [NeZero q] (n : ℕ) :
    (∑ a ∈ range q, ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q))) =
      if q ∣ n then (q : ℂ) else 0 := by
  suffices ∀ (s : ℕ) [NeZero s], 1 * q = s →
      (∑ a ∈ range s, ZMod.stdAddChar ((a : ZMod s) * (n : ZMod s))) =
        if q ∣ n then (q : ℂ) else 0 from this q (one_mul q)
  intro s _ hs
  subst s
  simpa only [Nat.one_dvd, filter_true] using sum_stdAddChar_multiples 1 q n

/-- When averaged over all cube roots, only the moduli 1 and 2 can survive. -/
theorem sum_reducedResidueSum_evenCube (q : ℕ) [NeZero q] (hq : Squarefree q) :
    (∑ t ∈ range q, reducedResidueSum q (8 * t ^ 3)) =
      if q = 1 ∨ q = 2 then (q : ℂ) else 0 := by
  classical
  by_cases hh : q ∣ 8
  · have h₂ : q ∣ 2 := (hq.dvd_pow_iff_dvd (by decide : 3 ≠ 0)).mp hh
    rcases (Nat.dvd_prime Nat.prime_two).mp h₂ with rfl | rfl
    · norm_num [reducedResidueSum, Finset.sum_range_succ]
    · norm_num [reducedResidueSum, Finset.sum_filter, Finset.sum_range_succ]
      have h8 : (8 : ZMod 2) = 0 := by decide
      change (1 : ℂ) + ZMod.stdAddChar (N := 2) (8 : ZMod 2) = 2
      rw [h8, AddChar.map_zero_eq_one]
      norm_num
  · have hnot : ¬ (q = 1 ∨ q = 2) := by rintro (rfl | rfl) <;> exact hh (by decide)
    rw [if_neg hnot]
    simp_rw [reducedResidueSum_evenCube q _ hq, reducedResidueSum, Nat.cast_mul]
    rw [sum_comm]
    refine sum_eq_zero fun a ha ↦ ?_
    have hac : a.Coprime q := (mem_filter.mp ha).2
    have hdvd : ¬ q ∣ a * 8 := fun hd ↦
      hh (hac.symm.dvd_of_dvd_mul_left hd)
    have harg (t : ℕ) : (a : ZMod q) * (8 * (t : ZMod q)) = (t : ZMod q) * ((a * 8 : ℕ) : ZMod q) := by
      push_cast
      ring
    simp only [show ((8 : ℕ) : ZMod q) = 8 from rfl, harg]
    rw [sum_stdAddChar_range_mul, if_neg hdvd]

end OMA.Mo485166

namespace OMA.Mo485166

open Finset

/-- Count the ordered factorizations of `m` with both factors in `[1,N]`. -/
def boundedProductCard (N m : ℕ) : ℕ :=
  ((Icc 1 N ×ˢ Icc 1 N).filter (fun x ↦ x.1 * x.2 = m)).card

private theorem card_pairs_max (j : ℕ) :
    ((Icc 1 j ×ˢ Icc 1 j).filter (fun x ↦ max x.1 x.2 = j)).card ≤ 2 * j := by
  let S := ({j} ×ˢ Icc 1 j) ∪ (Icc 1 j ×ˢ {j})
  have hsub : (Icc 1 j ×ˢ Icc 1 j).filter (fun x ↦ max x.1 x.2 = j) ⊆ S := by
    intro x hx
    obtain ⟨hx, he⟩ := mem_filter.mp hx
    obtain ⟨h1, h2⟩ := mem_product.mp hx
    rcases le_total x.1 x.2 with h | h
    · rw [max_eq_right h] at he
      exact mem_union.mpr (Or.inr (mem_product.mpr ⟨h1, mem_singleton.mpr he⟩))
    · rw [max_eq_left h] at he
      exact mem_union.mpr (Or.inl (mem_product.mpr ⟨mem_singleton.mpr he, h2⟩))
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (by simp [Nat.card_Icc, two_mul]))

/-- The divisor multiplicities used in cubic Weyl differencing cost only one
harmonic factor in their second moment. -/
theorem sum_boundedProductCard_sq_le (N : ℕ) :
    (∑ m ∈ range (N ^ 2 + 1), (boundedProductCard N m : ℝ) ^ 2)
      ≤ 2 * (N : ℝ)^2 * (1 + Real.log N) := by
  classical
  let P := Icc 1 N ×ˢ Icc 1 N
  let C := (P ×ˢ P).filter (fun x ↦ x.1.1 * x.1.2 = x.2.1 * x.2.2)
  let T := (Icc 1 N).sigma (fun j ↦
    ((Icc 1 j ×ˢ Icc 1 j).filter (fun x ↦ max x.1 x.2 = j)) ×ˢ
      (Icc 1 (N / j) ×ˢ Icc 1 (N / j)))
  let F (z : Σ _ : ℕ, (ℕ × ℕ) × (ℕ × ℕ)) : (ℕ × ℕ) × (ℕ × ℕ) :=
    let ((u, v), (g, w)) := z.2
    ((g * u, v * w), (g * v, u * w))
  have hsub : C ⊆ T.image F := by
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hx
    obtain ⟨hpair, heq⟩ := mem_filter.mp hx
    obtain ⟨hab, hcd⟩ := mem_product.mp hpair
    obtain ⟨ha, hb⟩ := mem_product.mp hab
    obtain ⟨hc, hd⟩ := mem_product.mp hcd
    simp only [mem_Icc] at ha hb hc hd
    change a * b = c * d at heq
    let g := a.gcd c
    let u := a / g
    let v := c / g
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
    have hau : g * u = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a c)
    have hcv : g * v = c := Nat.mul_div_cancel' (Nat.gcd_dvd_right a c)
    have huv : u.Coprime v := Nat.coprime_div_gcd_div_gcd hg
    have hu : 1 ≤ u := by
      cases e : u with
      | zero => rw [e, mul_zero] at hau; exact (Nat.ne_of_gt ha.1 hau.symm).elim
      | succ _ => exact Nat.succ_pos _
    have hv : 1 ≤ v := by
      cases e : v with
      | zero => rw [e, mul_zero] at hcv; exact (Nat.ne_of_gt hc.1 hcv.symm).elim
      | succ _ => exact Nat.succ_pos _
    have heq' : u * b = v * d := by
      apply Nat.eq_of_mul_eq_mul_left hg
      simpa only [← mul_assoc, hau, hcv] using heq
    have hvb : v ∣ b := huv.symm.dvd_of_dvd_mul_left (heq' ▸ dvd_mul_right v d)
    obtain ⟨w, hbw⟩ := hvb
    have hdw : u * w = d := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < v)
      calc
        v * (u * w) = u * (v * w) := by ring
        _ = v * d := by rw [← hbw, heq']
    have hw : 1 ≤ w := by
      by_contra! hh
      have : w = 0 := by omega
      simp [this] at hbw
      omega
    let j := max u v
    have hgj : g * j ≤ N := by
      rcases le_total u v with h | h
      · simpa [j, max_eq_right h, hcv] using hc.2
      · simpa [j, max_eq_left h, hau] using ha.2
    have hwj : j * w ≤ N := by
      rcases le_total u v with h | h
      · simpa [j, max_eq_right h, ← hbw] using hb.2
      · simpa [j, max_eq_left h, hdw] using hd.2
    have hj : 0 < j := lt_of_lt_of_le hu (le_max_left _ _)
    have hjN : j ≤ N := (Nat.le_mul_of_pos_left _ hg).trans hgj
    have hgJ : g ≤ N / j := (Nat.le_div_iff_mul_le hj).mpr hgj
    have hwJ : w ≤ N / j := (Nat.le_div_iff_mul_le hj).mpr (by simpa [mul_comm] using hwj)
    refine mem_image.mpr ⟨⟨j, ((u, v), (g, w))⟩, ?_, ?_⟩
    · exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hj, hjN⟩, mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_product.mpr
          ⟨mem_Icc.mpr ⟨hu, le_max_left _ _⟩, mem_Icc.mpr ⟨hv, le_max_right _ _⟩⟩, rfl⟩,
          mem_product.mpr ⟨mem_Icc.mpr ⟨hg, hgJ⟩, mem_Icc.mpr ⟨hw, hwJ⟩⟩⟩⟩
    · simp [F, hau, hcv, ← hbw, hdw]
  have hC : C.card ≤ T.card := (card_le_card hsub).trans card_image_le
  have hfold : C.card = ∑ m ∈ range (N ^ 2 + 1), (boundedProductCard N m)^2 := by
    let key (z : (ℕ × ℕ) × (ℕ × ℕ)) := z.1.1 * z.1.2
    have hmap : Set.MapsTo key (↑C : Set ((ℕ × ℕ) × (ℕ × ℕ))) (↑(range (N ^ 2 + 1)) : Set ℕ) := by
      intro z hz
      obtain ⟨h1, h2⟩ := mem_product.mp (mem_product.mp (mem_filter.mp hz).1).1
      have hz1 := (mem_Icc.mp h1).2
      have hz2 := (mem_Icc.mp h2).2
      change key z ∈ range (N ^ 2 + 1)
      exact mem_range.mpr (Nat.lt_succ_of_le (by simpa [key, pow_two] using Nat.mul_le_mul hz1 hz2))
    rw [card_eq_sum_card_fiberwise hmap]
    refine sum_congr rfl fun m _ ↦ ?_
    have he : C.filter (fun a ↦ key a = m) = (P.filter (fun x ↦ x.1 * x.2 = m)) ×ˢ
        (P.filter (fun x ↦ x.1 * x.2 = m)) := by
      ext z
      simp only [C, key, mem_filter, mem_product]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, he⟩, hm⟩
        exact ⟨⟨h1, hm⟩, h2, he.symm.trans hm⟩
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        exact ⟨⟨⟨h1, h3⟩, h2.trans h4.symm⟩, h2⟩
    rw [he, card_product, pow_two]
    rfl
  calc
    _ = (C.card : ℝ) := by rw [hfold]; simp
    _ ≤ (T.card : ℝ) := by exact_mod_cast hC
    _ = ∑ j ∈ Icc 1 N, (((Icc 1 j ×ˢ Icc 1 j).filter (fun x ↦ max x.1 x.2 = j)).card : ℝ) *
        ((N / j : ℕ) : ℝ)^2 := by simp [T, card_sigma, card_product, Nat.card_Icc, pow_two]
    _ ≤ ∑ j ∈ Icc 1 N, (2 * (N : ℝ)^2) * (j : ℝ)⁻¹ := by
      refine sum_le_sum fun j hj ↦ ?_
      have hjpos : 0 < (j : ℝ) := by exact_mod_cast (mem_Icc.mp hj).1
      calc
        _ ≤ (2 * j : ℝ) * ((N : ℝ) / j)^2 := by
          gcongr
          · exact_mod_cast card_pairs_max j
          · exact Nat.cast_div_le
        _ = _ := by field_simp
    _ ≤ _ := by
      rw [← mul_sum, ← show (harmonic N : ℝ) = ∑ j ∈ Icc 1 N, (j : ℝ)⁻¹ by
        simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]]
      exact mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) (by positivity)

end OMA.Mo485166

namespace OMA.Mo485166

open Finset

noncomputable def realPhase (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ))

theorem realPhase_add (x y : ℝ) :
    realPhase (x + y) = realPhase x * realPhase y := by
  unfold realPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

@[simp] theorem realPhase_zero : realPhase 0 = 1 := by simp [realPhase]

@[simp] theorem norm_realPhase (x : ℝ) : ‖realPhase x‖ = 1 := by
  simp [realPhase, Complex.norm_exp]

theorem realPhase_intCast (m : ℤ) : realPhase (m : ℝ) = 1 := by
  unfold realPhase
  have h : Complex.I * ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) =
      (m : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

theorem realPhase_add_int (x : ℝ) (m : ℤ) : realPhase (x + m) = realPhase x := by
  rw [realPhase_add, realPhase_intCast, mul_one]

theorem zz08 {m : ℕ} [NeZero m] (n : ℤ) :
    ZMod.stdAddChar (n : ZMod m) = realPhase ((n : ℝ) / m) := by
  rw [ZMod.stdAddChar_coe, realPhase]
  congr 1
  push_cast
  ring

theorem norm_realPhase_sub_le (x y : ℝ) :
    ‖realPhase x - realPhase y‖ ≤ 2 * Real.pi * |x - y| := by
  have h : realPhase x - realPhase y = (realPhase (x - y) - 1) * realPhase y := by
    rw [sub_mul, ← realPhase_add, sub_add_cancel, one_mul]
  rw [h, norm_mul, norm_realPhase, mul_one, realPhase, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsin := Real.abs_sin_le_abs (x := 2 * Real.pi * (x - y) / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hsin
  linarith

theorem zz1t (x : ℝ) :
    4 * ‖(x : UnitAddCircle)‖ ≤ ‖realPhase x - 1‖ := by
  rw [UnitAddCircle.norm_eq]
  let y := x - (round x : ℤ)
  have hxy : realPhase x = realPhase y := by
    rw [← realPhase_add_int y (round x)]
    congr 1
    exact (sub_add_cancel x (round x)).symm
  have hy : |y| ≤ 1 / 2 := abs_sub_round x
  rw [hxy]
  change 4 * |y| ≤ _
  rw [realPhase, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * Real.pi * y / 2 = Real.pi * y by ring,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hsmall : |Real.pi * y| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    linarith [mul_le_mul_of_nonneg_left hy Real.pi_pos.le]
  have h := Real.mul_abs_le_abs_sin hsmall
  rw [abs_mul, abs_of_pos Real.pi_pos,
    show 2 / Real.pi * (Real.pi * |y|) = 2 * |y| by field_simp] at h
  linarith

private theorem sum_prefix_by_parts (f g : ℕ → ℂ) (n : ℕ) :
    (∑ j ∈ range n, f j * g j) =
      (∑ j ∈ range n, f j) * g n -
        ∑ k ∈ range n, (∑ j ∈ range (k + 1), f j) * (g (k + 1) - g k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ, sum_range_succ]
    rw [sum_range_succ (f := f)]
    ring

/-- Partial summation against an additive character of a monotone phase.
The estimate applies equally to an arithmetic progression weight and to a periodic phase. -/
theorem norm_sum_modulated_le (f : ℕ → ℂ) (g : ℕ → ℝ) (hg : Monotone g)
    (b E : ℝ) (hE : 0 ≤ E) (n : ℕ)
    (hf : ∀ k ≤ n, ‖∑ j ∈ range k, f j‖ ≤ E) :
    ‖∑ j ∈ range n, f j * realPhase (b * g j)‖ ≤
      E * (1 + 2 * Real.pi * |b| * (g n - g 0)) := by
  rw [sum_prefix_by_parts]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_realPhase, mul_one]
  calc
    _ ≤ E + ∑ k ∈ range n, ‖(∑ j ∈ range (k + 1), f j) *
        (realPhase (b * g (k + 1)) - realPhase (b * g k))‖ :=
      add_le_add (hf n le_rfl) (norm_sum_le _ _)
    _ ≤ E + ∑ k ∈ range n, E * (2 * Real.pi * |b| * (g (k + 1) - g k)) := by
      apply add_le_add_right
      refine sum_le_sum fun k hk ↦ ?_
      rw [norm_mul]
      have hphase := norm_realPhase_sub_le (b * g (k + 1)) (b * g k)
      rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hg (Nat.le_succ k)))] at hphase
      exact mul_le_mul (hf (k+1) (mem_range.mp hk)) (by simpa [mul_assoc] using hphase)
        (norm_nonneg _) hE
    _ = _ := by
      rw [← mul_sum, ← mul_sum, sum_range_sub]
      ring

/-- Deviations from the complete mean of a periodic bounded weight have
uniformly bounded prefix sums. -/
theorem norm_sum_periodic_sub_mean_le (f : ℕ → ℂ) (q : ℕ) (hq : 0 < q)
    (hper : Function.Periodic f q) (hf : ∀ j, ‖f j‖ ≤ 1) (n : ℕ) :
    ‖∑ j ∈ range n, (f j - (∑ j ∈ range q, f j) / q)‖ ≤ 2 * (q : ℝ) := by
  let c := (∑ j ∈ range q, f j) / (q : ℂ)
  let w := fun j ↦ f j - c
  have hc : ‖c‖ ≤ 1 := by
    dsimp [c]
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by exact_mod_cast hq), one_mul]
    refine (norm_sum_le _ _).trans ?_
    simpa using (sum_le_sum (s := range q) fun j _ ↦ hf j)
  have hw : ∀ j, ‖w j‖ ≤ 2 := fun j ↦
    (norm_sub_le _ _).trans (by linarith [hf j])
  have hzero : (∑ j ∈ range q, w j) = 0 := by
    simp only [w, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, c]
    have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    field_simp [hq']; ring
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : q ≤ n
    · have he : n = q + (n - q) := by omega
      have htail : ∀ j : ℕ, w (q + j) = w j := fun j ↦ by
        dsimp [w]
        rw [add_comm q j, hper j]
      conv_lhs => rw [he]
      rw [sum_range_add, hzero, zero_add]
      simpa only [htail, w, c] using ih (n - q) (by omega)
    · calc
        _ ≤ ∑ j ∈ range n, ‖w j‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ range n, (2 : ℝ) := sum_le_sum fun j _ ↦ hw j
        _ = 2 * (n : ℝ) := by simp [nsmul_eq_mul, mul_comm]
        _ ≤ _ := by gcongr; omega

end OMA.Mo485166

namespace OMA.Mo485166

open Finset

private theorem rational_abs_ge_inv_den (r : ℚ) (hr : r ≠ 0) :
    1 / (r.den : ℝ) ≤ |(r : ℝ)| := by
  have hn : r.num ≠ 0 := fun h ↦ hr (Rat.zero_of_num_zero h)
  have ha : (1 : ℝ) ≤ |(r.num : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  rw [Rat.cast_def, abs_div, abs_of_pos (by exact_mod_cast r.den_pos : (0 : ℝ) < r.den)]
  exact div_le_div_of_nonneg_right ha (Nat.cast_nonneg _)

/-- The multiples of a reduced fraction cannot approach an integer more
closely than a single step of the denominator. -/
theorem rational_mul_int_spacing {r : ℚ} {d : ℤ} (hd : 0 < d) (hq : d < r.den)
    (z : ℤ) : 1 / (r.den : ℝ) ≤ |(r : ℝ) * d - z| := by
  let u := r * (d : ℚ) - (z : ℚ)
  have hu : u ≠ 0 := by
    intro h
    have he : r * (d : ℚ) = (z : ℚ) := sub_eq_zero.mp h
    have hv : r = (z : ℚ) / (d : ℚ) :=
      (eq_div_iff (by exact_mod_cast hd.ne')).mpr he
    have hdvd := Rat.den_dvd z d
    rw [← Rat.intCast_div_eq_divInt, ← hv] at hdvd
    exact (not_le_of_gt hq) (Int.le_of_dvd hd hdvd)
  have hden : u.den ≤ r.den := by
    dsimp [u]
    rw [Rat.sub_intCast_den]
    exact Nat.le_of_dvd r.den_pos (by simpa using Rat.mul_den_dvd r (d : ℚ))
  have hle : (u.den : ℝ) ≤ (r.den : ℝ) := by exact_mod_cast hden
  have hpos : 0 < (u.den : ℝ) := by exact_mod_cast u.den_pos
  have h := (one_div_le_one_div_of_le hpos hle).trans (rational_abs_ge_inv_den u hu)
  simpa [u] using h

/-- For a real close to a reduced fraction, the first half block of multiples
still has spacing at least half a step, even after reduction modulo one. -/
theorem near_rational_mul_spacing {r : ℚ} {θ : ℝ}
    (hθ : |θ - r| ≤ 1 / (r.den : ℝ)^2)
    {d : ℤ} (hd : 0 < d) (hq : 2 * d ≤ (r.den : ℤ))
    (z : ℤ) : 1 / (2 * (r.den : ℝ)) ≤ |θ * d - z| := by
  have hden : 0 < (r.den : ℝ) := by exact_mod_cast r.den_pos
  have hdr : 0 < (d : ℝ) := by exact_mod_cast hd
  have hdrq : 2 * (d : ℝ) ≤ (r.den : ℝ) := by exact_mod_cast hq
  have h := rational_mul_int_spacing (r := r) (d := d) hd (by omega) z
  have habs : |(θ - r) * (d : ℝ)| ≤ 1 / (2 * (r.den : ℝ)) := by
    rw [abs_mul, abs_of_pos hdr]
    calc
      _ ≤ (1 / (r.den : ℝ)^2) * d := mul_le_mul_of_nonneg_right hθ hdr.le
      _ ≤ (1 / (r.den : ℝ)^2) * ((r.den : ℝ) / 2) := by gcongr; linarith
      _ = _ := by field_simp
  have ht := abs_add_le (θ * (d : ℝ) - (z : ℝ)) (-((θ - r) * (d : ℝ)))
  rw [show θ * (d : ℝ) - (z : ℝ) + -((θ - r) * (d : ℝ)) = (r : ℝ) * d - z by ring,
    abs_neg] at ht
  have he : 1 / (r.den : ℝ) = 2 * (1 / (2 * (r.den : ℝ))) := by ring
  linarith

/-- A reciprocal truncated at `A`, including the value at zero. -/
noncomputable def reciprocalCap (A x : ℝ) : ℝ :=
  if x = 0 then A else min A (1 / x)

private theorem reciprocalCap_nonneg {A x : ℝ} (hA : 0 ≤ A) (hx : 0 ≤ x) :
    0 ≤ reciprocalCap A x := by
  unfold reciprocalCap
  split_ifs <;> positivity

private theorem reciprocalCap_le (A x : ℝ) : reciprocalCap A x ≤ A := by
  unfold reciprocalCap
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

private theorem sum_reciprocalCap_le_harmonic {α : Type*} (s : Finset α)
    (t : α → ℝ) {D : ℕ} (hD : 0 < D) {A : ℝ} (hA : 0 ≤ A)
    (ht : ∀ i ∈ s, 0 ≤ t i ∧ t i ≤ 1)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 / (D : ℝ) ≤ |t i - t j|) :
    (∑ i ∈ s, reciprocalCap A (t i)) ≤ A + (D : ℝ) * (harmonic D : ℝ) := by
  let k := fun i ↦ ⌊(D : ℝ) * t i⌋₊
  let M := fun j : ℕ ↦ if j = 0 then A else (D : ℝ) / j
  have hDr : 0 < (D : ℝ) := by exact_mod_cast hD
  have hfloor (i : α) (hi : i ∈ s) : (k i : ℝ) ≤ (D : ℝ) * t i :=
    Nat.floor_le (mul_nonneg hDr.le (ht i hi).1)
  have hk (i : α) (hi : i ∈ s) : k i ∈ range (D + 1) := by
    have h : (D : ℝ) * t i ≤ D := mul_le_of_le_one_right hDr.le (ht i hi).2
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_of_le h))
  have hinj : Set.InjOn k s := by
    intro i hi j hj hij
    by_contra hne
    have hil := hfloor i hi
    have hjl := hfloor j hj
    have hiu : (D : ℝ) * t i < (k i : ℝ) + 1 := Nat.lt_floor_add_one _
    have hju : (D : ℝ) * t j < (k j : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [hij] at hil hiu
    have hd := mul_le_mul_of_nonneg_left (hsep i hi j hj hne) hDr.le
    rw [mul_one_div_cancel hDr.ne', ← abs_of_pos hDr, ← abs_mul, mul_sub] at hd
    rcases le_abs.mp hd with h | h <;> linarith
  have hn : ∀ j, 0 ≤ M j := by
    intro j
    unfold M
    split_ifs <;> positivity
  have hc (i : α) (hi : i ∈ s) : reciprocalCap A (t i) ≤ M (k i) := by
    by_cases h : k i = 0
    · simpa only [M, if_pos h] using reciprocalCap_le A (t i)
    have hpos : 0 < (k i : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    have hp : 0 < t i := by
      by_contra! hp
      have : (k i : ℝ) ≤ 0 := (hfloor i hi).trans (mul_nonpos_of_nonneg_of_nonpos hDr.le hp)
      exact (not_le_of_gt hpos) this
    simp only [M, if_neg h, reciprocalCap, if_neg hp.ne']
    refine (min_le_right _ _).trans ?_
    apply (le_div_iff₀ hpos).mpr
    calc
      _ ≤ (1 / t i) * ((D : ℝ) * t i) := mul_le_mul_of_nonneg_left (hfloor i hi) (by positivity)
      _ = _ := by field_simp
  calc
    _ ≤ ∑ i ∈ s, M (k i) := sum_le_sum hc
    _ = ∑ j ∈ s.image k, M j := (sum_image hinj).symm
    _ ≤ ∑ j ∈ range (D + 1), M j :=
      sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hk) fun j _ _ ↦ hn j
    _ = _ := by
      have hset : (range (D + 1)).erase 0 = Icc 1 D := by
        ext j
        simp only [mem_erase, mem_range, mem_Icc]
        omega
      rw [← sum_erase_add _ _ (mem_range.mpr (Nat.zero_lt_succ D)), hset]
      have hs : (∑ j ∈ Icc 1 D, M j) = (D : ℝ) * (harmonic D : ℝ) := by
        rw [harmonic_eq_sum_Icc, Rat.cast_sum, mul_sum]
        refine sum_congr rfl fun j hj ↦ ?_
        have hj0 : j ≠ 0 := by have := (mem_Icc.mp hj).1; omega
        simp [M, hj0, div_eq_mul_inv]
      rw [hs]
      simp [M, add_comm]

/-- A bound for the squared capped reciprocal on a separated collection
of signed representatives. -/
theorem sum_reciprocalCap_sq_of_separated {α : Type*} (s : Finset α)
    (t : α → ℝ) {D : ℕ} (hD : 0 < D) {A : ℝ} (hA : 0 ≤ A)
    (ht : ∀ i ∈ s, |t i| ≤ 1)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 / (D : ℝ) ≤ |t i - t j|) :
    (∑ i ∈ s, reciprocalCap A |t i| ^ 2)
      ≤ 2 * A * (A + (D : ℝ) * (harmonic D : ℝ)) := by
  have splitBound (b : Bool) :
      (∑ i ∈ s.filter (fun i ↦ decide (0 ≤ t i) = b), reciprocalCap A |t i|)
        ≤ A + (D : ℝ) * (harmonic D : ℝ) := by
    apply sum_reciprocalCap_le_harmonic _ _ hD hA
    · intro i hi
      exact ⟨abs_nonneg _, ht i (mem_filter.mp hi).1⟩
    · intro i hi j hj hij
      obtain ⟨hi, hib⟩ := mem_filter.mp hi
      obtain ⟨hj, hjb⟩ := mem_filter.mp hj
      specialize hsep i hi j hj hij
      cases b
      · simp only [decide_eq_false_iff_not, not_le] at hib hjb
        simpa only [abs_of_neg hib, abs_of_neg hjb, neg_sub_neg, abs_sub_comm] using hsep
      · simp only [decide_eq_true_eq] at hib hjb
        simpa only [abs_of_nonneg hib, abs_of_nonneg hjb] using hsep
  have hs : ∑ i ∈ s, reciprocalCap A |t i| ≤ 2 * (A + (D : ℝ) * (harmonic D : ℝ)) := by
    have h := sum_filter_add_sum_filter_not s (fun i ↦ 0 ≤ t i) (fun i ↦ reciprocalCap A |t i|)
    have h1 := splitBound true
    have h0 := splitBound false
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h1 h0
    linarith
  calc
    _ ≤ ∑ i ∈ s, A * reciprocalCap A |t i| := by
      refine sum_le_sum fun i _ ↦ ?_
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (reciprocalCap_le _ _) (by
        exact reciprocalCap_nonneg hA (abs_nonneg _))
    _ = A * ∑ i ∈ s, reciprocalCap A |t i| := by rw [mul_sum]
    _ ≤ _ := by simpa [mul_assoc, mul_left_comm] using mul_le_mul_of_nonneg_left hs hA

end OMA.Mo485166

namespace OMA.Mo485166

open Finset

private noncomputable def centeredRepresentative (x : ℝ) : ℝ := x - (round x : ℤ)

/-- A half block of a rationally approximable sequence has a harmonic bound. -/
theorem sum_reciprocalCap_sq_halfBlock (r : ℚ) (θ : ℝ)
    (hθ : |θ - r| ≤ 1 / (r.den : ℝ)^2) (b : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    (∑ k ∈ range (r.den / 2 + 1), reciprocalCap A ‖((θ * (b + k : ℕ) : ℝ) : UnitAddCircle)‖ ^ 2) ≤
      2 * A * (A + ((2 * r.den : ℕ) : ℝ) * (harmonic (2 * r.den) : ℝ)) := by
  let t := fun k : ℕ ↦ centeredRepresentative (θ * (b + k : ℕ))
  have hnorm (k : ℕ) : ‖((θ * (b + k : ℕ) : ℝ) : UnitAddCircle)‖ = |t k| :=
    UnitAddCircle.norm_eq
  simp_rw [hnorm]
  refine sum_reciprocalCap_sq_of_separated _ _ (by have := r.den_pos; omega) hA ?_ ?_
  · intro k hk
    exact (abs_sub_round (θ * (b + k : ℕ))).trans (by norm_num)
  · intro i hi j hj hij
    have hforward {i j : ℕ} (hij : j < i) (hi : i ∈ range (r.den / 2 + 1)) :
        1 / ((2 * r.den : ℕ) : ℝ) ≤ |t i - t j| := by
      have hi' := mem_range.mp hi
      have hd : 0 < (i : ℤ) - (j : ℤ) := by omega
      have hd' : 2 * ((i : ℤ) - (j : ℤ)) ≤ (r.den : ℤ) := by omega
      have h := near_rational_mul_spacing hθ hd hd'
        (round (θ * (b + i : ℕ)) - round (θ * (b + j : ℕ)))
      push_cast at h ⊢
      convert h using 2
      unfold t centeredRepresentative
      push_cast
      ring
    rcases lt_or_gt_of_ne hij with h | h
    · rw [abs_sub_comm]
      exact hforward h hj
    · exact hforward h hi

private theorem sum_range_blocks {R : Type*} [AddCommMonoid R] (B J : ℕ)
    (hB : 0 < B) (f : ℕ → R) :
    (∑ a ∈ range (J * B), f a) =
      ∑ j ∈ range J, ∑ k ∈ range B, f (j * B + k) := by
  let g (x : ℕ × ℕ) := f (x.1 * B + x.2)
  change _ = ∑ j ∈ range J, ∑ k ∈ range B, g (j, k)
  rw [← sum_product (f := g)]
  symm
  refine sum_bij (fun x _ ↦ x.1 * B + x.2) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hj, hk⟩ := mem_product.mp hx
    have hu : x.1 + 1 ≤ J := mem_range.mp hj
    have hv := (Nat.mul_le_mul_right B hu)
    rw [Nat.add_mul, one_mul] at hv
    exact mem_range.mpr ((Nat.add_lt_add_left (mem_range.mp hk) _).trans_le hv)
  · intro x hx y hy h
    have mod_eq (x : ℕ × ℕ) (hx : x ∈ range J ×ˢ range B) :
        (x.1 * B + x.2) % B = x.2 := by
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt (mem_range.mp (mem_product.mp hx).2)]
    have hd : x.2 = y.2 := by
      simpa only [mod_eq x hx, mod_eq y hy] using congrArg (· % B) h
    refine Prod.ext (Nat.eq_of_mul_eq_mul_right hB ?_) hd
    rw [← hd] at h
    exact Nat.add_right_cancel h
  · intro a ha
    have hj : a / B < J := (Nat.div_lt_iff_lt_mul hB).mpr (mem_range.mp ha)
    have hk := Nat.mod_lt a hB
    exact ⟨(a / B, a % B), mem_product.mpr ⟨mem_range.mpr hj, mem_range.mpr hk⟩,
      by simpa [mul_comm] using Nat.div_add_mod a B⟩
  · simp [g]

/-- Partition a long interval into half blocks and sum the spacing estimate. -/
theorem sum_reciprocalCap_sq_range (r : ℚ) (θ : ℝ)
    (hθ : |θ - r| ≤ 1 / (r.den : ℝ)^2) (L : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    (∑ k ∈ range (L + 1), reciprocalCap A ‖((θ * k : ℝ) : UnitAddCircle)‖ ^ 2) ≤
      (2 * (L : ℝ) / r.den + 1) * (2 * A * (A + ((2 * r.den : ℕ) : ℝ) * harmonic (2 * r.den))) := by
  let B := r.den / 2 + 1
  let J := L / B + 1
  let f := fun k : ℕ ↦ reciprocalCap A ‖((θ * k : ℝ) : UnitAddCircle)‖ ^ 2
  have hB : 0 < B := Nat.succ_pos _
  have hden : 0 < (r.den : ℝ) := by exact_mod_cast r.den_pos
  have hBr : 0 < (B : ℝ) := by exact_mod_cast hB
  have hsize : L + 1 ≤ J * B :=
    (Nat.div_lt_iff_lt_mul hB).mp (Nat.lt_succ_self (L / B))
  have hJ : (J : ℝ) ≤ 2 * (L : ℝ) / r.den + 1 := by
    have hle : (r.den : ℝ) ≤ 2 * B := by
      exact_mod_cast (show r.den ≤ 2 * B by dsimp [B]; omega)
    have h := Nat.cast_div_le (α := ℝ) (m := L) (n := B)
    rw [show (J : ℝ) = ((L / B : ℕ) : ℝ) + 1 by simp [J]]
    apply add_le_add_left
    refine h.trans ?_
    apply (div_le_div_iff₀ hBr hden).mpr
    nlinarith [mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
  let T := 2 * A * (A + ((2 * r.den : ℕ) : ℝ) * (harmonic (2 * r.den) : ℝ))
  have hT : 0 ≤ T := by
    have hH : (0 : ℝ) ≤ (harmonic (2 * r.den) : ℝ) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      positivity
    unfold T
    positivity
  change (∑ k ∈ range (L+1), f k) ≤ _ * T
  calc
    _ ≤ ∑ k ∈ range (J * B), f k :=
      sum_le_sum_of_subset_of_nonneg (range_mono hsize) fun k _ _ ↦ sq_nonneg _
    _ = ∑ j ∈ range J, ∑ k ∈ range B, f (j * B + k) := sum_range_blocks B J hB f
    _ ≤ ∑ _j ∈ range J, T := sum_le_sum fun j _ ↦ sum_reciprocalCap_sq_halfBlock r θ hθ (j * B) hA
    _ = (J : ℝ) * T := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hJ hT

/-- Group products of two shifts and apply the collision bound. -/
theorem sq_sum_shift_products_le (N : ℕ) (f : ℕ → ℝ) :
    (∑ u ∈ Icc 1 N, ∑ v ∈ Icc 1 N, f (u * v)) ^ 2 ≤
      (2 * (N : ℝ)^2 * (1 + Real.log N)) * ∑ m ∈ range (N ^ 2 + 1), f m ^ 2 := by
  let P := Icc 1 N ×ˢ Icc 1 N
  let key (z : ℕ × ℕ) := z.1 * z.2
  have hmap : Set.MapsTo key (↑P : Set (ℕ × ℕ)) (↑(range (N ^ 2 + 1)) : Set ℕ) := by
    intro z hz
    obtain ⟨h1, h2⟩ := mem_product.mp hz
    change key z ∈ range (N^2+1)
    exact mem_range.mpr (Nat.lt_succ_of_le (by
      simpa [key, pow_two] using Nat.mul_le_mul (mem_Icc.mp h1).2 (mem_Icc.mp h2).2))
  let g (z : ℕ × ℕ) := f (key z)
  have he :
      (∑ u ∈ Icc 1 N, ∑ v ∈ Icc 1 N, f (u * v)) =
        ∑ m ∈ range (N ^ 2 + 1), (boundedProductCard N m : ℝ) * f m := by
    change (∑ u ∈ Icc 1 N, ∑ v ∈ Icc 1 N, g (u, v)) = _
    rw [← sum_product (f := g), ← sum_fiberwise_of_maps_to hmap]
    refine sum_congr rfl fun m hm ↦ ?_
    have hg : ∀ z ∈ P.filter (fun z ↦ key z = m), g z = f m :=
      fun z hz ↦ congrArg f (mem_filter.mp hz).2
    calc
      _ = ∑ _z ∈ P.filter (fun z ↦ key z = m), f m := sum_congr rfl hg
      _ = _ := by simp [boundedProductCard, P, key, nsmul_eq_mul]
  rw [he]
  refine (sum_mul_sq_le_sq_mul_sq (range (N ^ 2 + 1)) _ _).trans ?_
  exact mul_le_mul_of_nonneg_right (sum_boundedProductCard_sq_le N)
    (sum_nonneg fun _ _ ↦ sq_nonneg _)

end OMA.Mo485166

namespace OMA.Mo485166

open Finset

private theorem norm_circle_abs (x : ℝ) :
    ‖((|x| : ℝ) : UnitAddCircle)‖ = ‖(x : UnitAddCircle)‖ := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
  · rw [abs_of_neg (lt_of_not_ge hx), AddCircle.coe_neg, norm_neg]

private theorem norm_circle_natAbs (θ : ℝ) (h k : ℤ) :
    ‖((θ * (h : ℝ) * (k : ℝ) : ℝ) : UnitAddCircle)‖ =
      ‖((θ * ((h.natAbs * k.natAbs : ℕ) : ℝ) : ℝ) : UnitAddCircle)‖ := by
  rw [← norm_circle_abs (θ * (h : ℝ) * (k : ℝ)),
    ← norm_circle_abs (θ * ((h.natAbs * k.natAbs : ℕ) : ℝ))]
  congr 2
  have h₀ : (h.natAbs : ℝ) = |(h : ℝ)| := by
    simpa only [Int.cast_natCast, Int.cast_abs] using congrArg (Int.cast : ℤ → ℝ) (Int.natCast_natAbs h)
  have k₀ : (k.natAbs : ℝ) = |(k : ℝ)| := by
    simpa only [Int.cast_natCast, Int.cast_abs] using congrArg (Int.cast : ℤ → ℝ) (Int.natCast_natAbs k)
  simp only [abs_mul, Nat.cast_mul, h₀, k₀, abs_abs]
  ring

private theorem sum_symmetric_natAbs (N : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ Icc (-(N : ℤ)) (N : ℤ), f i.natAbs) =
      f 0 + 2 * ∑ i ∈ Icc 1 N, f i := by
  let I := Icc (-(N : ℤ)) (N : ℤ)
  have hz : (0 : ℤ) ∈ I := mem_Icc.mpr ⟨by omega, by omega⟩
  let P := (I.erase 0).filter (fun i : ℤ ↦ 0 < i)
  let M := (I.erase 0).filter (fun i : ℤ ↦ ¬ 0 < i)
  have hPos : (∑ i ∈ P, f i.natAbs) = ∑ i ∈ Icc 1 N, f i := by
    refine sum_bij (fun i _ ↦ i.natAbs) ?_ ?_ ?_ ?_
    · intro i hi
      have hp := (mem_filter.mp hi).2
      have hb := (mem_Icc.mp (mem_erase.mp (mem_filter.mp hi).1).2).2
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i hi j hj he
      have hp := (mem_filter.mp hi).2
      have hq := (mem_filter.mp hj).2
      omega
    · intro i hi
      have hb := mem_Icc.mp hi
      refine ⟨(i : ℤ), mem_filter.mpr ⟨mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, by omega⟩⟩,
        by omega⟩, by simp⟩
    · simp
  have hNeg : (∑ i ∈ M, f i.natAbs) = ∑ i ∈ Icc 1 N, f i := by
    refine sum_bij (fun i _ ↦ i.natAbs) ?_ ?_ ?_ ?_
    · intro i hi
      have hp := (mem_filter.mp hi).2
      obtain ⟨hneq, hb⟩ := mem_erase.mp (mem_filter.mp hi).1
      have hb' := (mem_Icc.mp hb).1
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i hi j hj he
      have hp := (mem_filter.mp hi).2
      have hq := (mem_filter.mp hj).2
      omega
    · intro i hi
      have hb := mem_Icc.mp hi
      refine ⟨-(i : ℤ), mem_filter.mpr ⟨mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, by omega⟩⟩,
        by omega⟩, by simp⟩
    · simp
  change (∑ i ∈ I, f i.natAbs) = _
  rw [← sum_erase_add I _ hz, ← sum_filter_add_sum_filter_not (I.erase 0) (fun i : ℤ ↦ 0 < i)]
  change (∑ i ∈ P, f i.natAbs) + (∑ i ∈ M, f i.natAbs) + f 0 = _
  rw [hPos, hNeg]
  ring

private theorem norm_cubic_phase_four_le {m : ℕ} [NeZero m] (N : ℕ) (w : ℤ) :
    let θ := 6 * (w : ℝ) / m
    let A := (N : ℝ) + 1
    let F := fun v : ℕ ↦ reciprocalCap A ‖((θ * v : ℝ) : UnitAddCircle)‖
    ‖∑ x ∈ Icc (0 : ℤ) (N : ℤ),
      ZMod.stdAddChar ((w : ZMod m) * (x : ZMod m)^3)‖^4 ≤
      (2 * (N : ℝ) + 1) * ((4 * (N : ℝ) + 1) * A +
        4 * ∑ u ∈ Icc 1 N, ∑ v ∈ Icc 1 N, F (u * v)) := by
  dsimp only
  let θ := 6 * (w : ℝ) / m
  let A := (N : ℝ) + 1
  let F := fun v : ℕ ↦ reciprocalCap A ‖((θ * v : ℝ) : UnitAddCircle)‖
  let I := Icc (-(N : ℤ)) (N : ℤ)
  have hcard : ((Icc (0 : ℤ) (N : ℤ)).card : ℝ) = A := by simp [A]
  have hI : (I.card : ℝ) = 2 * (N : ℝ) + 1 := by
    have h : I.card = 2 * N + 1 := by simp [I]; omega
    exact_mod_cast h
  have hF0 : F 0 = A := by simp [F, reciprocalCap]
  have hθ (h k : ℤ) :
      realPhase (θ * (h : ℝ) * (k : ℝ)) =
      ZMod.stdAddChar (6 * (w : ZMod m) * (h : ZMod m) * (k : ZMod m)) := by
    rw [show θ * (h : ℝ) * (k : ℝ) = ((6*w*h*k : ℤ) : ℝ) / m by dsimp [θ]; push_cast; ring,
      ← zz08]
    push_cast
    norm_num
  have hterm (h k : ℤ) :
      (let d := 6 * (w : ZMod m) * (h : ZMod m) * (k : ZMod m)
       if d = 0 then A else min A (2 / ‖ZMod.stdAddChar d - 1‖)) ≤ F (h.natAbs * k.natAbs) := by
    dsimp only
    let d := 6 * (w : ZMod m) * (h : ZMod m) * (k : ZMod m)
    let δ := ‖((θ * (h : ℝ) * (k : ℝ) : ℝ) : UnitAddCircle)‖
    have hδ : 4 * δ ≤ ‖ZMod.stdAddChar d - 1‖ := by
      rw [← hθ h k]
      exact zz1t _
    change (if d = 0 then A else min A (2 / ‖ZMod.stdAddChar d - 1‖)) ≤
      reciprocalCap A ‖((θ * ((h.natAbs * k.natAbs : ℕ) : ℝ) : ℝ) : UnitAddCircle)‖
    rw [← norm_circle_natAbs]
    change _ ≤ reciprocalCap A δ
    by_cases hzero : δ = 0
    · rw [reciprocalCap, if_pos hzero]
      split_ifs
      · exact le_rfl
      · exact min_le_left _ _
    · have hδpos : 0 < δ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
      have hnorm : 0 < ‖ZMod.stdAddChar d - 1‖ := lt_of_lt_of_le (by positivity) hδ
      have hd : d ≠ 0 := by
        intro h
        simp [h] at hnorm
      rw [if_neg hd, reciprocalCap, if_neg hzero]
      apply min_le_min_left
      apply (div_le_div_iff₀ hnorm hδpos).mpr
      linarith
  have hsum :
      (∑ h ∈ I, ∑ k ∈ I, F (h.natAbs * k.natAbs)) =
        (4 * (N : ℝ) + 1) * A + 4 * ∑ u ∈ Icc 1 N, ∑ v ∈ Icc 1 N, F (u * v) := by
    let G (a : ℕ) := ∑ k ∈ I, F (a * k.natAbs)
    have hG (a : ℕ) : G a = F (a * 0) + 2 * ∑ v ∈ Icc 1 N, F (a * v) :=
      sum_symmetric_natAbs N (fun b ↦ F (a * b))
    change (∑ h ∈ I, G h.natAbs) = _
    rw [sum_symmetric_natAbs N G, hG]
    simp_rw [hG]
    simp only [zero_mul, mul_zero, hF0, sum_add_distrib, ← mul_sum, sum_const, Nat.card_Icc,
      nsmul_eq_mul, Nat.add_sub_cancel]
    ring
  have hcubic := norm_interval_cubic_sum_four_le (m := m) 0 (N : ℤ) (w : ZMod m)
  simp only [zero_sub, sub_zero, hcard] at hcubic
  refine hcubic.trans ?_
  change (I.card : ℝ) * _ ≤ (2 * (N : ℝ) + 1) * _
  rw [← hsum, ← hI]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun h _ ↦ sum_le_sum fun k _ ↦ hterm h k) (by positivity)

/-- A cubic minor arc bound with enough logarithmic saving for two prime factors. -/
theorem norm_cubic_phase_le_of_approx {m N : ℕ} [NeZero m] (w : ℤ) (r : ℚ) {L : ℝ}
    (hN : 1 ≤ N) (hL : 1 ≤ L)
    (hNL : L^16 ≤ (N : ℝ)) (hqL : L^16 ≤ (r.den : ℝ))
    (hqN : (r.den : ℝ)*L^16 ≤ (N : ℝ)^3)
    (hnlog : 1 + Real.log N ≤ L) (hqlog : (harmonic (2*r.den) : ℝ) ≤ L)
    (ha : |6 * (w : ℝ) / m - r| ≤ 1 / (r.den : ℝ)^2) :
    ‖∑ x ∈ Icc (0 : ℤ) (N : ℤ), ZMod.stdAddChar ((w : ZMod m) * (x : ZMod m)^3)‖ ≤
      4 * (N : ℝ) / L := by
  let n : ℝ := N
  let q : ℝ := r.den
  let θ := 6 * (w : ℝ) / m
  let A := n + 1
  let F := fun v : ℕ ↦ reciprocalCap A ‖((θ * v : ℝ) : UnitAddCircle)‖
  let S := ∑ u ∈ Icc (1 : ℕ) N, ∑ v ∈ Icc (1 : ℕ) N, F (u * v)
  let V := ∑ j ∈ range (N^2+1), F j ^ 2
  let U := ‖∑ x ∈ Icc (0 : ℤ) (N : ℤ), ZMod.stdAddChar ((w : ZMod m) * (x : ZMod m)^3)‖
  have hLpos : 0 < L := by linarith
  have hn : 1 ≤ n := by dsimp [n]; exact_mod_cast hN
  have hq : 0 < q := by dsimp [q]; exact_mod_cast r.den_pos
  have hA : 0 ≤ A := by dsimp [A, n]; positivity
  have hA2 : A ≤ 2*n := by dsimp [A]; linarith
  have hAlog : A + (2*q) * (harmonic (2*r.den) : ℝ) ≤ 2*n + (2*q)*L := by gcongr
  have hV := sum_reciprocalCap_sq_range r θ ha (N^2) hA
  change V ≤ _ at hV
  push_cast at hV
  have hV' : V ≤ (2*n^2/q+1) * (4*n*(2*n+2*q*L)) := by
    refine hV.trans ?_
    change (2*n^2/q+1) * (2*A*(A+2*q*(harmonic (2*r.den) : ℝ))) ≤ _
    have hH : (0 : ℝ) ≤ (harmonic (2 * r.den) : ℝ) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      positivity
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul (by linarith : 2*A ≤ 4*n) hAlog (by positivity) (by positivity)
  have hqdiv : L^16 / q ≤ 1 := (div_le_one₀ hq).mpr hqL
  have hVscale : V * L^16 ≤ 48 * n^4 * L := by
    calc
      _ ≤ ((2*n^2/q+1) * (4*n*(2*n+2*q*L))) * L^16 := by gcongr
      _ = 16*n^4*(L^16/q) + 16*n^3*L*L^16 + 8*n^2*L^16 + 8*n*L*(q*L^16) := by
        field_simp [hq.ne']; ring
      _ ≤ 16*n^4*1 + 16*n^3*L*n + 8*n^2*n + 8*n*L*n^3 := by gcongr
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hn (show 0 ≤ n^3 by positivity),
        mul_le_mul_of_nonneg_left hL (show 0 ≤ n^4 by positivity)]
  have hS : S^2 ≤ (2*n^2*L)*V := (sq_sum_shift_products_le N F).trans (by
    have hVnonneg : 0 ≤ V := sum_nonneg fun _ _ ↦ sq_nonneg _
    gcongr)
  have hS' : (S*L^8)^2 ≤ (10*n^3*L)^2 := by
    calc
      _ = S^2 * L^16 := by ring
      _ ≤ (2*n^2*L)*V*L^16 := by gcongr
      _ = (2*n^2*L)*(V*L^16) := by ring
      _ ≤ (2*n^2*L)*(48*n^4*L) := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg (n^3*L)]
  have hSnonneg : 0 ≤ S := by
    refine sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ ?_
    unfold F reciprocalCap
    split_ifs <;> positivity
  have hSbound : S*L^4 ≤ 10*n^3 := by
    have hS8 := (sq_le_sq₀ (by positivity) (by positivity)).mp hS'
    apply le_of_mul_le_mul_right (a := L) _ hLpos
    calc
      _ = S*L^5 := by ring
      _ ≤ S*L^8 := by gcongr; norm_num
      _ ≤ _ := hS8
  have hL4 : L^4 ≤ n := (pow_le_pow_right₀ hL (by decide : 4 ≤ 16)).trans hNL
  have hU : U^4 ≤ (2*n+1)*((4*n+1)*A+4*S) := norm_cubic_phase_four_le N w
  have hU' : (U*L)^4 ≤ (4*n)^4 := by
    calc
      _ = U^4 * L^4 := by ring
      _ ≤ ((2*n+1)*((4*n+1)*A+4*S))*L^4 := by gcongr
      _ = (2*n+1)*((4*n+1)*A*L^4+4*(S*L^4)) := by ring
      _ ≤ (3*n)*((5*n)*(2*n)*n+4*(10*n^3)) := by
        gcongr <;> linarith
      _ ≤ _ := by nlinarith [sq_nonneg (n^2)]
  exact (le_div_iff₀ hLpos).mpr ((pow_le_pow_iff_left₀ (by positivity) (by positivity)
    (by decide : (4:ℕ) ≠ 0)).mp hU')

end OMA.Mo485166

namespace OMA.Mo485166

open Finset ArithmeticFunction
open scoped ArithmeticFunction ComplexConjugate

variable {m : ℕ} [NeZero m]

/-- Parseval for a finite sum embedded injectively into the cyclic grid. -/
theorem sum_phaseSum_norm_sq_of_injOn {α : Type*} (s : Finset α) (f : α → ZMod m)
    (w : α → ℂ) (hf : Set.InjOn f s) :
    (∑ a : ZMod m, ‖phaseSum s f w a‖ ^ 2) =
      (m : ℝ) * ∑ i ∈ s, ‖w i‖ ^ 2 := by
  classical
  have hconj (x : ZMod m) : conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
    rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  have hC (a : ZMod m) :
      phaseSum s (fun i ↦ -f i) (fun i ↦ conj (w i)) a = conj (phaseSum s f w a) := by
    simp [phaseSum, hconj, neg_mul]
  have h1 (a : ZMod m) :
      phaseSum ({()} : Finset Unit) (fun _ ↦ 0) (fun _ ↦ 1) a = 1 := by
    simp [phaseSum]
  have hh := sum_triple_phaseSum s s ({()} : Finset Unit)
    f (fun i ↦ -f i) (fun _ ↦ 0) w (fun i ↦ conj (w i)) (fun _ ↦ 1)
  simp only [hC, h1, mul_one, sum_singleton] at hh
  have hEq :
      ∑ i ∈ s, ∑ j ∈ s, (if f i + -f j = 0 then w i * conj (w j) else 0) =
        ∑ i ∈ s, w i * conj (w i) := by
    refine sum_congr rfl fun i hi ↦ ?_
    refine (sum_eq_single_of_mem i hi ?_).trans ?_
    · intro j hj hji
      rw [if_neg]
      simpa only [← sub_eq_add_neg, sub_eq_zero] using fun h ↦ hji (hf hi hj h).symm
    · simp
  rw [hEq] at hh
  apply Complex.ofReal_injective
  simpa only [Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_natCast] using hh

theorem sum_prime_phaseSum_norm_sq_le {X : ℕ} (hX : X < m) :
    (∑ a : ZMod m,
      ‖phaseSum (range (X+1)) (fun n : ℕ ↦ (n : ZMod m)) (fun n ↦ (Λ n : ℂ)) a‖ ^ 2)
        ≤ (m : ℝ) * (X+1) * (Real.log X)^2 := by
  rw [sum_phaseSum_norm_sq_of_injOn]
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ ∑ _n ∈ range (X+1), (Real.log X)^2 := by
        refine sum_le_sum fun n hn ↦ ?_
        have hnX := Nat.le_of_lt_succ (mem_range.mp hn)
        have hb : Λ n ≤ Real.log X := by
          by_cases h : n = 0
          · simp [h, Real.log_natCast_nonneg]
          · exact vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h)
              (by exact_mod_cast hnX))
        simpa only [Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg] using
          pow_le_pow_left₀ vonMangoldt_nonneg hb 2
      _ = _ := by simp [nsmul_eq_mul]
  · intro i hi j hj he
    have hi' : i < m := (Nat.le_of_lt_succ (mem_range.mp hi)).trans_lt hX
    have hj' : j < m := (Nat.le_of_lt_succ (mem_range.mp hj)).trans_lt hX
    simpa only [ZMod.val_natCast_of_lt hi', ZMod.val_natCast_of_lt hj'] using congrArg ZMod.val he

private theorem sum_integer_pairs {n X : ℕ} (hn : n ≤ X) :
    (∑ a ∈ range (X+1), ∑ b ∈ range (X+1), if a + b = n then (1 : ℂ) else 0) =
      ((n+1 : ℕ) : ℂ) := by
  have he (a : ℕ) : (∑ b ∈ range (X+1), if a+b=n then (1:ℂ) else 0) =
      if a ≤ n then 1 else 0 := by
    by_cases ha : a ≤ n
    · rw [if_pos ha, sum_eq_single_of_mem (n-a) (mem_range.mpr (by omega))]
      · rw [if_pos (by omega)]
      · intro b _ hb
        exact if_neg (by omega)
    · rw [if_neg ha]
      exact sum_eq_zero fun b _ ↦ if_neg (by omega)
  simp_rw [he]
  rw [← sum_filter]
  have hset : (range (X+1)).filter (· ≤ n) = range (n+1) := by
    ext a
    simp only [mem_filter, mem_range]
    omega
  rw [hset]
  simp [nsmul_eq_mul]

/-- The full-grid main term counts unweighted integer pairs with a cubic sum. -/
theorem sum_cube_const_phaseSum {X : ℕ} (hm : 2 * X < m)
    (roots : Finset ℕ) (hroot : ∀ k ∈ roots, 8 * k ^ 3 ≤ X) :
    (∑ a : ZMod m,
      (phaseSum (range (X+1)) (fun n : ℕ ↦ (n : ZMod m)) (fun _ ↦ (1 : ℂ)) a) ^ 2 *
        phaseSum roots (fun k ↦ ((8 * k ^ 3 : ℕ) : ZMod m)) (fun _ ↦ 1) (-a)) =
      (m : ℂ) * ∑ k ∈ roots, ((8 * k ^ 3 + 1 : ℕ) : ℂ) := by
  simp_rw [pow_two]
  rw [sum_triple_phaseSum]
  congr 1
  simp only [mul_one]
  rw [sum_comm]
  simp_rw [sum_comm (t := roots)]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [← sum_integer_pairs (hroot k hk)]
  refine sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ ?_
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  have hk' := hroot k hk
  rw [add_comm (j : ZMod m)]
  simp only [natCast_add_eq_iff_of_lt (by omega : i + j < m) (by omega : 8*k^3 < m)]

end OMA.Mo485166

namespace OMA.Mo485166

open Finset

def majorCenters (Q : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 Q ×ˢ range Q).filter (fun qa ↦ qa.2 < qa.1 ∧ qa.2.Coprime qa.1)

theorem mem_majorCenters {Q q a : ℕ} :
    (q, a) ∈ majorCenters Q ↔ 0 < q ∧ q ≤ Q ∧ a < q ∧ a.Coprime q := by
  simp only [majorCenters, mem_filter, mem_product, mem_Icc, mem_range]
  omega

theorem card_majorCenters_le (Q : ℕ) : (majorCenters Q).card ≤ Q^2 := by
  refine (card_filter_le ..).trans_eq ?_
  simp [Nat.card_Icc, pow_two]

variable {m : ℕ} [NeZero m]

def gridCenter (m : ℕ) (qa : ℕ × ℕ) : ZMod m :=
  ((qa.2 * (m / qa.1) : ℕ) : ZMod m)

open scoped Classical in
noncomputable def arcOffsets (m : ℕ) [NeZero m] (δ : ℝ) : Finset (ZMod m) :=
  univ.filter (fun b ↦ ‖ZMod.toAddCircle b‖ ≤ δ)

noncomputable def arcIndex (m : ℕ) [NeZero m] (Q : ℕ) (δ : ℝ) := majorCenters Q ×ˢ arcOffsets m δ

def gridShift (z : (ℕ × ℕ) × ZMod m) : ZMod m := gridCenter m z.1 + z.2

noncomputable def majorFrequencies (m : ℕ) [NeZero m] (Q : ℕ) (δ : ℝ) : Finset (ZMod m) :=
  (arcIndex m Q δ).image gridShift

theorem mem_arcOffsets {δ : ℝ} {b : ZMod m} :
    b ∈ arcOffsets m δ ↔ ‖ZMod.toAddCircle b‖ ≤ δ := by
  classical
  simp [arcOffsets]

theorem real_grid_fraction (m q a : ℕ) (hm : 0 < m) (hq : 0 < q) (hd : q ∣ m) :
    ((a * (m / q) : ℕ) : ℝ) / (m : ℝ) = (a : ℝ) / q := by
  have hmul : (((m/q : ℕ) : ℝ) * (q : ℝ)) = m := by exact_mod_cast Nat.div_mul_cancel hd
  apply (div_eq_div_iff (by exact_mod_cast hm.ne') (by exact_mod_cast hq.ne')).mpr
  push_cast
  nlinarith [congrArg (fun t : ℝ ↦ (a : ℝ) * t) hmul]

theorem zz13 (q a : ℕ) (hq : 0 < q) (hd : q ∣ m) :
    ZMod.toAddCircle (gridCenter m (q, a)) = (((a : ℝ) / q : ℝ) : UnitAddCircle) := by
  dsimp [gridCenter]
  rw [ZMod.toAddCircle_natCast, real_grid_fraction m q a (NeZero.pos m) hq hd]

private theorem den_raw_fraction (q a : ℕ) (hq : 0 < q) (ha : a.Coprime q) :
    ((a : ℚ) / q).den = q := by
  have ht := Rat.den_div_eq_of_coprime (a := (a : ℤ)) (b := (q : ℤ))
    (by exact_mod_cast hq) (by simpa using ha)
  exact (Nat.cast_inj (R := ℤ)).mp (by simpa only [Int.cast_natCast] using ht)

private theorem norm_unitCircle_le_abs (x : ℝ) : ‖(x : UnitAddCircle)‖ ≤ |x| := by
  rw [UnitAddCircle.norm_eq]
  simpa using round_le x (0 : ℤ)

private theorem unitCircle_int_zero (z : ℤ) : (((z : ℝ) : ℝ) : UnitAddCircle) = 0 := by
  apply (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr
  exact ⟨z, by simp [zsmul_eq_mul]⟩

theorem zz0y (b : ZMod m) :
    ‖ZMod.toAddCircle b‖ = (min b.val (m - b.val) : ℕ) / (m : ℝ) := by
  let : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  rw [ZMod.toAddCircle_apply]
  simpa only [mul_one, one_mul, Nat.mod_eq_of_lt (ZMod.val_lt b)] using
    (AddCircle.norm_div_natCast (p := (1 : ℝ)) (m := b.val) (n := m))

theorem arcOffsets_card_le (B : ℕ) :
    (arcOffsets m ((B : ℝ) / m)).card ≤ 2 * (B + 1) := by
  classical
  let P := (range (B+1)).image (fun n : ℕ ↦ (n : ZMod m))
  let M := (range (B+1)).image (fun n : ℕ ↦ -(n : ZMod m))
  have hsub : arcOffsets m ((B : ℝ)/m) ⊆ P ∪ M := by
    intro b hb
    have h := mem_arcOffsets.mp hb
    rw [zz0y, div_le_div_iff_of_pos_right (by exact_mod_cast NeZero.pos m)] at h
    have h' : min b.val (m - b.val) ≤ B := by exact_mod_cast h
    rcases min_le_iff.mp h' with h₁ | h₂
    · exact mem_union.mpr (Or.inl (mem_image.mpr
        ⟨b.val, mem_range.mpr (Nat.lt_succ_of_le h₁), ZMod.natCast_zmod_val b⟩))
    · refine mem_union.mpr (Or.inr (mem_image.mpr
        ⟨m - b.val, mem_range.mpr (Nat.lt_succ_of_le h₂), ?_⟩))
      simp [Nat.cast_sub (ZMod.val_lt b).le]
  calc
    _ ≤ (P ∪ M).card := card_le_card hsub
    _ ≤ P.card + M.card := card_union_le _ _
    _ ≤ _ := by
      rw [two_mul]
      exact add_le_add (card_image_le.trans_eq (card_range _)) (card_image_le.trans_eq (card_range _))

/-- The rational arcs are disjoint when their common diameter is less than (1/Q^2). -/
theorem gridShift_injOn {Q : ℕ} {δ : ℝ}
    (hdiv : ∀ q, 0 < q → q ≤ Q → q ∣ m)
    (hδ : 2 * δ < 1 / (Q : ℝ)^2) :
    Set.InjOn (gridShift (m := m)) (arcIndex m Q δ : Set ((ℕ×ℕ) × ZMod m)) := by
  rintro ⟨⟨q, a⟩, x⟩ hx ⟨⟨r, b⟩, y⟩ hy he
  obtain ⟨hq, hqQ, haq, hcop⟩ := mem_majorCenters.mp (mem_product.mp hx).1
  obtain ⟨hr, hrQ, hbr, hcop'⟩ := mem_majorCenters.mp (mem_product.mp hy).1
  let v : ℚ := (a : ℚ) / q
  let w : ℚ := (b : ℚ) / r
  have hshift : gridCenter m (q, a) - gridCenter m (r, b) = y - x := by
    dsimp [gridShift] at he
    rw [sub_eq_sub_iff_add_eq_add, add_comm y (gridCenter m (r,b))]
    exact he
  have hclose : ‖(((v : ℝ) - (w : ℝ) : ℝ) : UnitAddCircle)‖ ≤ 2*δ := by
    have h := congrArg (ZMod.toAddCircle (N := m)) hshift
    rw [map_sub, map_sub, zz13 q a hq (hdiv q hq hqQ),
      zz13 r b hr (hdiv r hr hrQ), ← AddCircle.coe_sub] at h
    have hx' := mem_arcOffsets.mp (mem_product.mp hx).2
    have hy' := mem_arcOffsets.mp (mem_product.mp hy).2
    simp only [v, w, Rat.cast_div, Rat.cast_natCast]
    rw [h]
    linarith [norm_sub_le (ZMod.toAddCircle y) (ZMod.toAddCircle x)]
  have hv : 0 ≤ v ∧ v < 1 := ⟨by dsimp [v]; positivity, by
    dsimp [v]
    exact (div_lt_one (by exact_mod_cast hq)).mpr (by exact_mod_cast haq)⟩
  have hw : 0 ≤ w ∧ w < 1 := ⟨by dsimp [w]; positivity, by
    dsimp [w]
    exact (div_lt_one (by exact_mod_cast hr)).mpr (by exact_mod_cast hbr)⟩
  have hRat : v = w := by
    by_contra hn
    have hvd : v.den ≤ Q := by dsimp [v]; rwa [den_raw_fraction q a hq hcop]
    have hwd : w.den ≤ Q := by dsimp [w]; rwa [den_raw_fraction r b hr hcop']
    have hsep := OAI.LargePrimeGaps.rational_frequency_separation hv hw hn hvd hwd
      (round ((v : ℝ) - (w : ℝ)))
    rw [UnitAddCircle.norm_eq] at hclose
    push_cast at hsep
    linarith
  have hnr : (a : ℤ) = (b : ℤ) ∧ (q : ℤ) = (r : ℤ) := by
    apply Rat.div_int_inj (by exact_mod_cast hq) (by exact_mod_cast hr)
      (by simpa using hcop) (by simpa using hcop')
    simpa only [Int.cast_natCast] using hRat
  have hqr : q = r := by exact_mod_cast hnr.2
  have hab : a = b := by exact_mod_cast hnr.1
  subst r; subst b
  exact Prod.ext rfl (add_left_cancel he)

/-- A nearby rational with small denominator places a grid frequency on a major arc. -/
theorem mem_majorFrequencies_of_near {Q : ℕ} {δ : ℝ} (u : ZMod m) (w : ℚ)
    (hdiv : ∀ q, 0 < q → q ≤ Q → q ∣ m)
    (hw : w.den ≤ Q) (hnear : |(u.val : ℝ)/m - w| ≤ δ) :
    u ∈ majorFrequencies m Q δ := by
  let z := ⌊w⌋
  let w' := w - (z : ℚ)
  have hpos : 0 ≤ w' := sub_nonneg.mpr (Int.floor_le w)
  have hlt : w' < 1 := Int.fract_lt_one w
  let q := w'.den
  let a := w'.num.natAbs
  have hq : 0 < q := w'.den_pos
  have hqQ : q ≤ Q := by dsimp [q, w']; rwa [Rat.sub_intCast_den]
  have ha : (a : ℤ) = w'.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hpos)
  have hquot : (a : ℚ) / q = w' := by
    rw [← w'.num_div_den, ← ha]
    simp [q]
  have haq : a < q := by
    have h := (div_lt_one (by exact_mod_cast hq : (0 : ℚ) < q)).mp (hquot.symm ▸ hlt)
    exact_mod_cast h
  have hcop : a.Coprime q := w'.reduced
  let b := u - gridCenter m (q, a)
  have hb : b ∈ arcOffsets m δ := by
    rw [mem_arcOffsets]
    have hreal : (a : ℝ)/q = (w : ℝ) - (z : ℝ) := by
      simpa only [w', Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_intCast] using
        congrArg (fun r : ℚ ↦ (r : ℝ)) hquot
    have hh : ZMod.toAddCircle b = ((((u.val : ℝ)/m - (w : ℝ) : ℝ)) : UnitAddCircle) := by
      dsimp [b]
      rw [map_sub, ZMod.toAddCircle_apply, zz13 q a hq (hdiv q hq hqQ),
        ← AddCircle.coe_sub, hreal,
        show (u.val : ℝ)/m - ((w : ℝ) - (z : ℝ)) = (u.val : ℝ)/m - (w : ℝ) + z by ring,
        AddCircle.coe_add, unitCircle_int_zero, add_zero, AddCircle.coe_sub]
    rw [hh]
    exact (norm_unitCircle_le_abs _).trans hnear
  exact mem_image.mpr ⟨((q,a),b), mem_product.mpr
    ⟨mem_majorCenters.mpr ⟨hq, hqQ, haq, hcop⟩, hb⟩, by simp [gridShift,b]⟩

end OMA.Mo485166

namespace OMA.Mo485166

open Finset ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius ComplexConjugate

variable {m : ℕ} [NeZero m]

noncomputable def primePhaseSum (X : ℕ) (u : ZMod m) : ℂ :=
  phaseSum (range (X+1)) (fun n : ℕ ↦ (n : ZMod m)) (fun n ↦ (Λ n : ℂ)) u

noncomputable def unitPhaseSum (X : ℕ) (u : ZMod m) : ℂ :=
  phaseSum (range (X+1)) (fun n : ℕ ↦ (n : ZMod m)) (fun _ ↦ 1) u

noncomputable def cubePhaseSum (N : ℕ) (u : ZMod m) : ℂ :=
  phaseSum (range (N+1)) (fun k ↦ ((8*k^3 : ℕ) : ZMod m)) (fun _ ↦ 1) (-u)

noncomputable def primeArcCoeff (q : ℕ) : ℂ := (μ q : ℂ) / (q.totient : ℂ)

noncomputable def cubeArcWeight (q : ℕ) [NeZero q] (a k : ℕ) : ℂ :=
  ZMod.stdAddChar (-(8 * (k : ZMod q)^3) * (a : ZMod q))

noncomputable def cubeArcCoeff (q : ℕ) [NeZero q] (a : ℕ) : ℂ :=
  (∑ k ∈ range q, cubeArcWeight q a k) / (q : ℂ)

noncomputable def centeredGridValue (u : ZMod m) : ℝ :=
  (u.val : ℝ)/m - (round ((u.val : ℝ)/m) : ℤ)

theorem zz0r (u : ZMod m) : |centeredGridValue u| = ‖ZMod.toAddCircle u‖ := by
  rw [ZMod.toAddCircle_apply, UnitAddCircle.norm_eq, centeredGridValue]

theorem norm_gridChar (u : ZMod m) : ‖ZMod.stdAddChar u‖ = 1 := by
  rw [ZMod.stdAddChar_apply, Circle.norm_coe]

theorem norm_primeArcCoeff_le (q : ℕ) (hq : 0 < q) : ‖primeArcCoeff q‖ ≤ 1 := by
  have hphi : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [primeArcCoeff, norm_div, Complex.norm_natCast, div_le_one₀ (by linarith)]
  have h : (|μ q| : ℤ) ≤ 1 := abs_moebius_le_one
  have h' : ‖(μ q : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    exact_mod_cast h
  exact h'.trans hphi

private theorem gridChar_mul_split (q a : ℕ) [NeZero q] (hq : q ∣ m) (u : ZMod m) (n : ℤ) :
    ZMod.stdAddChar ((n : ZMod m) * (gridCenter m (q,a) + u)) =
      ZMod.stdAddChar ((n : ZMod q) * (a : ZMod q)) *
        realPhase (centeredGridValue u * (n : ℝ)) := by
  rw [mul_add, AddChar.map_add_eq_mul]
  congr 1
  · have h := real_grid_fraction m q a (NeZero.pos m) (NeZero.pos q) hq
    change ZMod.stdAddChar ((n : ZMod m) * ((a*(m/q) : ℕ) : ZMod m)) = _
    have hmArg : (n : ZMod m) * ((a*(m/q) : ℕ) : ZMod m) =
        ((n * ((a*(m/q) : ℕ) : ℤ) : ℤ) : ZMod m) := by simp only [Int.cast_mul, Int.cast_natCast]
    have hqArg : (n : ZMod q) * (a : ZMod q) = ((n * (a : ℤ) : ℤ) : ZMod q) := by simp
    rw [hmArg, hqArg, zz08, zz08]
    congr 1
    simp only [Int.cast_mul, Int.cast_natCast]
    linear_combination (n : ℝ) * h
  · conv_lhs => rw [← ZMod.natCast_zmod_val u]
    rw [← Int.cast_natCast (R := ZMod m), ← Int.cast_mul, zz08]
    let z := round ((u.val : ℝ)/m)
    rw [← realPhase_add_int (centeredGridValue u * (n : ℝ)) (z*n)]
    congr 1
    dsimp [centeredGridValue, z]
    push_cast
    ring

theorem gridChar_mul_offset (u : ZMod m) (n : ℤ) :
    ZMod.stdAddChar ((n : ZMod m) * u) = realPhase (centeredGridValue u * (n : ℝ)) := by
  simpa [gridCenter] using gridChar_mul_split (m := m) 1 0 (one_dvd m) u n

/-- Local approximation on a cube arc, with a uniform error from incomplete periods. -/
theorem norm_cubeArcError_le (N q a : ℕ) [NeZero q] (hq : q ∣ m)
    (u : ZMod m) {δ : ℝ} (hu : u ∈ arcOffsets m δ) :
    ‖cubePhaseSum N (gridCenter m (q,a) + u) - cubeArcCoeff q a * cubePhaseSum N u‖ ≤
      2 * (q : ℝ) * (1 + 2 * Real.pi * δ * (8 * ((N : ℝ)+1)^3)) := by
  let f := cubeArcWeight q a
  let c := cubeArcCoeff q a
  let g := fun k : ℕ ↦ 8 * (k : ℝ)^3
  let t := centeredGridValue u
  have hg : Monotone g := by
    intro i j hij
    have h : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    dsimp [g]
    gcongr
  have hper : Function.Periodic f q := by
    intro i
    simp [f, cubeArcWeight, Nat.cast_add]
  have hf (i : ℕ) : ‖f i‖ ≤ 1 := le_of_eq (norm_gridChar _)
  have ht : |t| ≤ δ := by rw [zz0r]; exact mem_arcOffsets.mp hu
  have hpoly (k : ℕ) (v : ZMod m) :
      ZMod.stdAddChar (((8*k^3 : ℕ) : ZMod m) * (-v)) =
      ZMod.stdAddChar (((-(8*(k:ℤ)^3) : ℤ) : ZMod m) * v) := by
    push_cast
    ring_nf
  have hpoly' (k : ℕ) :
      ZMod.stdAddChar (((8*k^3 : ℕ) : ZMod m) * (-(gridCenter m (q,a)+u))) =
        f k * realPhase ((-t) * g k) := by
    rw [hpoly, gridChar_mul_split q a hq u]
    dsimp only [f, cubeArcWeight, t, g]
    push_cast
    congr 2
    ring
  have hbase (k : ℕ) :
      ZMod.stdAddChar (((8*k^3 : ℕ) : ZMod m) * (-u)) = realPhase ((-t) * g k) := by
    rw [hpoly, gridChar_mul_offset]
    dsimp [t, g]
    push_cast
    congr 1
    ring
  have hsplit : cubePhaseSum N (gridCenter m (q,a)+u) - c * cubePhaseSum N u =
      ∑ k ∈ range (N+1), (f k - c) * realPhase ((-t) * g k) := by
    simp only [cubePhaseSum, phaseSum, one_mul, hpoly', hbase, mul_sum, sub_mul, sum_sub_distrib]
  change ‖cubePhaseSum N (gridCenter m (q,a)+u) - c * cubePhaseSum N u‖ ≤ _
  rw [hsplit]
  refine (norm_sum_modulated_le (fun k ↦ f k-c) g hg (-t) (2*(q:ℝ)) (by positivity)
    (N+1) (fun k _ ↦ norm_sum_periodic_sub_mean_le f q (NeZero.pos q) hper hf k)).trans ?_
  simp only [Nat.cast_add, Nat.cast_one, abs_neg, g, Nat.cast_zero, zero_pow (by decide : 3 ≠ 0),
    mul_zero, sub_zero]
  gcongr

/-- Local approximation on a prime arc from bounds on all unmodulated prefixes. -/
theorem norm_primeArcError_le (X q a : ℕ) [NeZero q] (hq : q ∣ m)
    (u : ZMod m) {δ : ℝ} (hu : u ∈ arcOffsets m δ) (E : ℝ) (hE : 0 ≤ E)
    (hpref : ∀ Y ≤ X,
      ‖(∑ n ∈ Ioc 0 Y, (Λ n : ℂ) * ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q))) -
        (Y : ℂ) * primeArcCoeff q‖ ≤ E) :
    ‖primePhaseSum X (gridCenter m (q,a) + u) - primeArcCoeff q * unitPhaseSum X u‖ ≤
      (E+1) * (1 + 2 * Real.pi * δ * ((X : ℝ)+1)) := by
  let t := centeredGridValue u
  let f := fun k : ℕ ↦ (Λ k : ℂ) * ZMod.stdAddChar ((k : ZMod q)*(a : ZMod q))
  let c := primeArcCoeff q
  have ht : |t| ≤ δ := by rw [zz0r]; exact mem_arcOffsets.mp hu
  have hf (k : ℕ) (hk : k ≤ X+1) : ‖∑ n ∈ range k, (f n - c)‖ ≤ E+1 := by
    cases k with
    | zero => simp; linarith
    | succ Y =>
      let U := range (Y+1)
      have hset : U.erase 0 = Ioc 0 Y := by
        ext n
        simp only [U, mem_erase, mem_range, mem_Ioc]
        omega
      have h0 : (0 : ℕ) ∈ U := mem_range.mpr (Nat.zero_lt_succ _)
      have hs : ∑ n ∈ U, f n = ∑ n ∈ Ioc 0 Y, f n := by
        rw [← sum_erase_add U f h0, hset]
        simp [f]
      have he : (∑ n ∈ range (Y+1), (f n-c)) =
          ((∑ n ∈ Ioc 0 Y, f n) - (Y : ℂ)*c) - c := by
        change ∑ n ∈ U, (f n-c) = _
        rw [sum_sub_distrib, hs]
        simp only [U, sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        ring
      rw [he]
      refine (norm_sub_le _ _).trans (add_le_add ?_ (norm_primeArcCoeff_le q (NeZero.pos q)))
      simpa only [f, c, mul_comm (a := ((↑a : ZMod q)))] using hpref Y (by omega)
  have hprime (k : ℕ) :
      ZMod.stdAddChar ((k : ZMod m) * (gridCenter m (q,a)+u)) =
        ZMod.stdAddChar ((k : ZMod q) * (a : ZMod q)) * realPhase (t * k) := by
    simpa [t] using gridChar_mul_split q a hq u (k : ℤ)
  have h0 (k : ℕ) : ZMod.stdAddChar ((k : ZMod m)*u) = realPhase (t*k) := by
    simpa [t] using gridChar_mul_offset u (k : ℤ)
  have hsplit : primePhaseSum X (gridCenter m (q,a)+u) - c * unitPhaseSum X u =
      ∑ k ∈ range (X+1), (f k-c) * realPhase (t*k) := by
    simp [primePhaseSum, unitPhaseSum, phaseSum, hprime, h0, mul_sum, f, sub_mul, sum_sub_distrib,
      mul_assoc]
  change ‖primePhaseSum X (gridCenter m (q,a)+u) - c * unitPhaseSum X u‖ ≤ _
  rw [hsplit]
  have hg : Monotone (fun n : ℕ ↦ (n : ℝ)) := fun _ _ h ↦ Nat.cast_le.mpr h
  refine (norm_sum_modulated_le (fun k ↦ f k-c) _ hg t (E+1) (by linarith) (X+1) hf).trans ?_
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, sub_zero]
  gcongr

theorem sum_arcCoefficients (q : ℕ) [NeZero q] :
    (∑ a ∈ (range q).filter (Nat.Coprime · q), (primeArcCoeff q)^2 * cubeArcCoeff q a) =
      if q = 1 ∨ q = 2 then 1 else 0 := by
  classical
  let U := (range q).filter (Nat.Coprime · q)
  have hconj (x : ZMod q) : ZMod.stdAddChar (-x) = conj (ZMod.stdAddChar x) := by
    rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  have hcSum (hsq : Squarefree q) :
      (∑ a ∈ U, cubeArcCoeff q a) = if q=1 ∨ q=2 then 1 else 0 := by
    simp_rw [cubeArcCoeff, ← sum_div, cubeArcWeight, neg_mul, hconj]
    rw [sum_comm]
    have hh (k : ℕ) : (∑ a ∈ U, conj (ZMod.stdAddChar (8 * (k : ZMod q)^3 * (a : ZMod q)))) =
        conj (reducedResidueSum q (8*k^3)) := by
      simp [reducedResidueSum, U, Nat.cast_mul, Nat.cast_pow, mul_comm]
    simp_rw [hh, ← map_sum]
    rw [sum_reducedResidueSum_evenCube q hsq]
    split_ifs <;> simp [NeZero.ne q]
  rw [← mul_sum]
  by_cases hsq : Squarefree q
  · rw [hcSum hsq]
    split_ifs with h
    · rcases h with rfl | rfl
      · simp [primeArcCoeff]
      · norm_num [primeArcCoeff, moebius_apply_prime Nat.prime_two,
          Nat.totient_prime Nat.prime_two]
    · simp
  · have h : ¬ (q=1 ∨ q=2) := by
      rintro (rfl | rfl)
      · exact hsq squarefree_one
      · exact hsq Nat.prime_two.squarefree
    simp [primeArcCoeff, moebius_eq_zero_of_not_squarefree hsq, h]

end OMA.Mo485166

namespace OMA.Mo485166

open Finset

private theorem reciprocal_sq_interval_le (B V : ℕ) (hB : 0 < B) :
    (∑ v ∈ Ioc B V, 1 / (v : ℝ)^2) ≤ 1 / (B : ℝ) := by
  have htel (j : ℕ) : (∑ v ∈ Ioc B (B+j), 1 / (v : ℝ)^2) ≤
      1 / (B : ℝ) - 1 / ((B+j : ℕ) : ℝ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hb : B ≤ B+j := Nat.le_add_right _ _
      have hmem : (B+j+1) ∉ Ioc B (B+j) := by simp
      rw [show B+j.succ = B+j+1 by omega,
        ← insert_Ioc_right_eq_Ioc_add_one hb, sum_insert hmem]
      have h1 : 0 < ((B+j : ℕ) : ℝ) := by exact_mod_cast (hB.trans_le hb)
      have hp : 0 < ((B+j+1 : ℕ) : ℝ) := by positivity
      have hstep : 1 / ((B+j+1 : ℕ) : ℝ)^2 ≤
          1 / ((B+j : ℕ) : ℝ) - 1 / ((B+j+1 : ℕ) : ℝ) := by
        push_cast at h1 hp ⊢
        field_simp
        nlinarith
      linarith
  by_cases h : B ≤ V
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    exact (htel j).trans (sub_le_self _ (by positivity))
  · have hset : Ioc B V = ∅ := Finset.Ioc_eq_empty_of_le (le_of_lt (not_le.mp h))
    simp [hset]

variable {m : ℕ} [NeZero m]

theorem norm_unitPhaseSum_le (X : ℕ) (u : ZMod m) : ‖unitPhaseSum X u‖ ≤ (X : ℝ)+1 := by
  unfold unitPhaseSum phaseSum
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_gridChar, one_mul, sum_const, card_range,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_one, le_refl]

theorem norm_cubePhaseSum_le (N : ℕ) (u : ZMod m) : ‖cubePhaseSum N u‖ ≤ (N : ℝ)+1 := by
  unfold cubePhaseSum phaseSum
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_gridChar, one_mul, sum_const, card_range,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_one, le_refl]

private theorem norm_gridPhase_sub_one_ge (u : ZMod m) :
    4 * ‖ZMod.toAddCircle u‖ ≤ ‖ZMod.stdAddChar u - 1‖ := by
  have h := gridChar_mul_offset u 1
  simp only [Int.cast_one, one_mul, mul_one] at h
  rw [h, ← zz0r]
  have hcoe : ((centeredGridValue u : ℝ) : UnitAddCircle) = ZMod.toAddCircle u := by
    rw [ZMod.toAddCircle_apply, centeredGridValue, AddCircle.coe_sub]
    have hz : (((round ((u.val : ℝ)/m) : ℤ) : ℝ) : UnitAddCircle) = 0 := by
      apply (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr
      exact ⟨round ((u.val : ℝ)/m), by simp [zsmul_eq_mul]⟩
    rw [hz, sub_zero]
  rw [zz0r, ← hcoe]
  exact zz1t _

private theorem norm_unitPhaseSum_inv_le (X : ℕ) (u : ZMod m) (hu : 0 < ‖ZMod.toAddCircle u‖) :
    ‖unitPhaseSum X u‖ ≤ 1 / ‖ZMod.toAddCircle u‖ := by
  let z := ZMod.stdAddChar u
  have h := norm_gridPhase_sub_one_ge u
  have hpos : 0 < ‖z-1‖ := lt_of_lt_of_le (by positivity : 0 < 4*‖ZMod.toAddCircle u‖) h
  have hz : z ≠ 1 := by
    intro hz
    simp [hz] at hpos
  have he (n : ℕ) : ZMod.stdAddChar ((n : ZMod m)*u) = z^n := by
    rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
  simp only [unitPhaseSum, phaseSum, he, one_mul, geom_sum_eq hz, norm_div]
  have htop : ‖z^(X+1)-1‖ ≤ 2 := by
    calc
      _ ≤ ‖z^(X+1)‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
      _ = 2 := by simp [z, norm_pow, one_add_one_eq_two]
  refine (div_le_div_of_nonneg_right htop hpos.le).trans ?_
  exact (div_le_div_iff₀ hpos hu).mpr (by linarith)

/-- The tail of the unweighted linear phase outside the common offset arc. -/
theorem sum_unitPhase_tail_sq (B X : ℕ) (hB : 0 < B) :
    (∑ u ∈ univ \ arcOffsets m ((B : ℝ)/m), ‖unitPhaseSum X u‖^2) ≤
      2 * (m : ℝ)^2 / B := by
  let U := (univ : Finset (ZMod m)) \ arcOffsets m ((B : ℝ)/m)
  have hm : 0 < (m : ℝ) := by exact_mod_cast NeZero.pos m
  have hnear (u : ZMod m) (hu : u ∈ U) : B < u.val ∧ B < m-u.val := by
    have h := (mem_sdiff.mp hu).2
    rw [mem_arcOffsets, zz0y, div_le_div_iff_of_pos_right hm] at h
    have hb : B < min u.val (m-u.val) := by exact_mod_cast (lt_of_not_ge h)
    exact lt_min_iff.mp hb
  have hp (u : ZMod m) (hu : u ∈ U) : 0 < ‖ZMod.toAddCircle u‖ := by
    rw [zz0y]
    have h := hnear u hu
    have he : 0 < min u.val (m-u.val) := lt_min_iff.mpr ⟨hB.trans h.1,hB.trans h.2⟩
    exact div_pos (by exact_mod_cast he) hm
  have h1 (u : ZMod m) (hu : u ∈ U) :
      ‖unitPhaseSum X u‖^2 ≤ (m : ℝ)^2 *
        (1 / (u.val : ℝ)^2 + 1 / (((m-u.val : ℕ) : ℝ)^2)) := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_unitPhaseSum_inv_le X u (hp u hu)) 2
    rw [zz0y, one_div_div, div_pow] at h
    refine h.trans ?_
    rcases le_total u.val (m-u.val) with hmin | hmin
    · rw [min_eq_left hmin]
      rw [div_eq_mul_one_div]
      gcongr
      exact le_add_of_nonneg_right (by positivity)
    · rw [min_eq_right hmin]
      rw [div_eq_mul_one_div]
      gcongr
      exact le_add_of_nonneg_left (by positivity)
  have hs (f : ZMod m → ℕ) (hinj : Set.InjOn f U) (hf : ∀ u ∈ U, f u ∈ Ioc B m) :
      (∑ u ∈ U, 1 / (f u : ℝ)^2) ≤ 1 / (B : ℝ) := by
    rw [← sum_image (f := fun k : ℕ ↦ (1:ℝ)/(k:ℝ)^2) hinj]
    exact (sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hf)
      (fun _ _ _ ↦ by positivity)).trans (reciprocal_sq_interval_le B m hB)
  have hv := hs ZMod.val (fun _ _ _ _ h ↦ ZMod.val_injective m h)
    (fun u hu ↦ mem_Ioc.mpr ⟨(hnear u hu).1,(ZMod.val_lt u).le⟩)
  have hw := hs (fun u ↦ m-u.val)
    (fun x _ y _ h ↦ ZMod.val_injective m (by
      change m - x.val = m - y.val at h
      have := ZMod.val_lt x
      have := ZMod.val_lt y
      omega))
    (fun u hu ↦ mem_Ioc.mpr ⟨(hnear u hu).2,Nat.sub_le _ _⟩)
  change (∑ u ∈ U, ‖unitPhaseSum X u‖^2) ≤ _
  calc
    _ ≤ ∑ u ∈ U, (m : ℝ)^2 * (1/(u.val : ℝ)^2 + 1/(((m-u.val : ℕ) : ℝ)^2)) :=
      sum_le_sum h1
    _ ≤ (m : ℝ)^2 * (1/(B : ℝ) + 1/(B : ℝ)) := by
      rw [← mul_sum, sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add hv hw) (by positivity)
    _ = _ := by ring

end OMA.Mo485166

namespace OMA.Mo485166

open Finset

variable {m : ℕ} [NeZero m]

noncomputable def cubeArcCoeffTotal (q a : ℕ) : ℂ :=
  if h : q = 0 then 0 else @cubeArcCoeff q ⟨h⟩ a

theorem cubeArcCoeffTotal_eq {q a : ℕ} [NeZero q] :
    cubeArcCoeffTotal q a = cubeArcCoeff q a := by
  simp [cubeArcCoeffTotal, NeZero.ne q]

noncomputable def arcModel (X N : ℕ) (z : (ℕ × ℕ) × ZMod m) : ℂ :=
  (primeArcCoeff z.1.1 * unitPhaseSum X z.2)^2 *
    (cubeArcCoeffTotal z.1.1 z.1.2 * cubePhaseSum N z.2)

theorem norm_sq_mul_sub_le (p p₀ g g₀ : ℂ) :
    ‖p^2*g - p₀^2*g₀‖ ≤
      ‖p-p₀‖ * (‖p‖ + ‖p₀‖) * ‖g‖ + ‖p₀‖^2 * ‖g-g₀‖ := by
  rw [show p^2*g-p₀^2*g₀ = (p-p₀)*(p+p₀)*g + p₀^2*(g-g₀) by ring]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, norm_pow]
  gcongr
  exact norm_add_le _ _

private theorem sum_majorCenters {R : Type*} [AddCommMonoid R] (Q : ℕ)
    (F : ℕ × ℕ → R) :
    (∑ qa ∈ majorCenters Q, F qa) =
      ∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (Nat.Coprime · q), F (q,a) := by
  rw [majorCenters, sum_filter, sum_product]
  refine sum_congr rfl fun q hq ↦ ?_
  have hset : (range q).filter (Nat.Coprime · q) =
      (range Q).filter (fun a ↦ a<q ∧ a.Coprime q) := by
    ext a
    simp only [mem_filter, mem_range]
    have := (mem_Icc.mp hq).2
    omega
  rw [hset, sum_filter]

private theorem sum_model_coeff (Q : ℕ) (hQ : 2 ≤ Q) :
    (∑ qa ∈ majorCenters Q, (primeArcCoeff qa.1)^2 * cubeArcCoeffTotal qa.1 qa.2) = (2 : ℂ) := by
  classical
  rw [sum_majorCenters]
  have he (q : ℕ) (hq : q ∈ Icc 1 Q) :
      (∑ a ∈ (range q).filter (Nat.Coprime · q), (primeArcCoeff q)^2 * cubeArcCoeffTotal q a) =
        if q=1 ∨ q=2 then (1 : ℂ) else 0 := by
    let : NeZero q := ⟨Nat.ne_of_gt (mem_Icc.mp hq).1⟩
    simp_rw [cubeArcCoeffTotal_eq]
    exact sum_arcCoefficients q
  rw [sum_congr rfl he, ← sum_filter]
  have ht : (Icc 1 Q).filter (fun q : ℕ ↦ q=1 ∨ q=2) = {1,2} := by
    ext a
    simp only [mem_filter, mem_Icc, mem_insert, mem_singleton]
    omega
  rw [ht]
  norm_num

theorem sum_arcModel (X N Q : ℕ) (hQ : 2 ≤ Q) (δ : ℝ) :
    (∑ z ∈ arcIndex m Q δ, arcModel X N z) =
      2 * ∑ u ∈ arcOffsets m δ, (unitPhaseSum X u)^2 * cubePhaseSum N u := by
  rw [arcIndex, sum_product, sum_comm, mul_sum]
  refine sum_congr rfl fun u _ ↦ ?_
  calc
    _ = ∑ qa ∈ majorCenters Q, ((primeArcCoeff qa.1)^2 * cubeArcCoeffTotal qa.1 qa.2) *
        ((unitPhaseSum X u)^2 * cubePhaseSum N u) := by
      refine sum_congr rfl fun qa _ ↦ ?_
      dsimp [arcModel]
      ring
    _ = _ := by rw [← sum_mul, sum_model_coeff Q hQ]

private theorem sum_grid_split (s : Finset (ZMod m)) (f : ZMod m → ℂ) :
    (∑ u : ZMod m, f u) = (∑ u ∈ s, f u) + (∑ u ∈ univ \ s, f u) := by
  rw [add_comm, sum_sdiff (subset_univ s)]

/-- Subtracting the full-grid model leaves three errors: the local approximation, the minor
arc cubic bound, and the unweighted tail of the offset arc. -/
theorem norm_gridCount_sub_model_le (X N Q : ℕ) (hQ : 2 ≤ Q) (δ : ℝ)
    (hdiv : ∀ q, 0 < q → q ≤ Q → q ∣ m)
    (hδ : 2*δ < 1/(Q : ℝ)^2)
    (E₁ E₂ : ℝ) (hE₂ : 0 ≤ E₂)
    (hmaj : ∀ z ∈ arcIndex m Q δ,
      ‖(primePhaseSum X (gridShift z))^2 * cubePhaseSum N (gridShift z) - arcModel X N z‖ ≤ E₁)
    (hmin : ∀ u : ZMod m, u ∉ majorFrequencies m Q δ → ‖cubePhaseSum N u‖ ≤ E₂)
    (hG : ∀ u : ZMod m, ‖cubePhaseSum N u‖ ≤ (N : ℝ)+1) :
    ‖(∑ u : ZMod m, (primePhaseSum X u)^2 * cubePhaseSum N u) -
      2 * (∑ u : ZMod m, (unitPhaseSum X u)^2 * cubePhaseSum N u)‖ ≤
        ((arcIndex m Q δ).card : ℝ) * E₁ +
        E₂ * (∑ u : ZMod m, ‖primePhaseSum X u‖^2) +
        2 * ((N : ℝ)+1) * ∑ u ∈ univ \ arcOffsets m δ, ‖unitPhaseSum X u‖^2 := by
  let A := majorFrequencies m Q δ
  let T := arcOffsets m δ
  let f (u : ZMod m) := (primePhaseSum X u)^2 * cubePhaseSum N u
  let g (u : ZMod m) := (unitPhaseSum X u)^2 * cubePhaseSum N u
  let M := ∑ z ∈ arcIndex m Q δ, (f (gridShift z) - arcModel X N z)
  let C := ∑ u ∈ univ \ A, f u
  let Z := ∑ u ∈ univ \ T, g u
  have hM : ‖M‖ ≤ ((arcIndex m Q δ).card : ℝ) * E₁ := by
    refine (norm_sum_le _ _).trans ?_
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ hmaj
  have hC : ‖C‖ ≤ E₂ * (∑ u : ZMod m, ‖primePhaseSum X u‖^2) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ u ∈ univ \ A, E₂ * ‖primePhaseSum X u‖^2 := by
        refine sum_le_sum fun u hu ↦ ?_
        dsimp only [f]
        rw [norm_mul, norm_pow]
        rw [mul_comm E₂]
        exact mul_le_mul_of_nonneg_left (hmin u (mem_sdiff.mp hu).2) (sq_nonneg _)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (sdiff_subset) (fun _ _ _ ↦ sq_nonneg _)) hE₂
  have hZ : ‖Z‖ ≤ ((N:ℝ)+1) * ∑ u ∈ univ \ T, ‖unitPhaseSum X u‖^2 := by
    refine (norm_sum_le _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun u _ ↦ ?_
    dsimp only [g]
    rw [norm_mul, norm_pow, mul_comm ((N:ℝ)+1)]
    exact mul_le_mul_of_nonneg_left (hG u) (sq_nonneg _)
  have hMajor : (∑ u ∈ A, f u) = ∑ z ∈ arcIndex m Q δ, f (gridShift z) :=
    sum_image (gridShift_injOn hdiv hδ)
  have he : (∑ u : ZMod m, f u) - 2 * (∑ u : ZMod m, g u) = M + C - 2*Z := by
    rw [sum_grid_split A f, sum_grid_split T g, hMajor]
    dsimp [M, C, Z]
    rw [sum_sub_distrib, sum_arcModel X N Q hQ δ]
    simp only [T, g]
    ring
  change ‖(∑ u : ZMod m, f u) - 2 * (∑ u : ZMod m, g u)‖ ≤ _
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  have htwo : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [norm_mul, htwo, mul_assoc]
  exact add_le_add ((norm_add_le _ _).trans (add_le_add hM hC))
    (mul_le_mul_of_nonneg_left hZ (by norm_num))

end OMA.Mo485166

namespace OMA.Mo485166

open Finset

variable {m : ℕ} [NeZero m]

private theorem sum_cubePhase_eq_interval (N : ℕ) (u : ZMod m) :
    cubePhaseSum N u = ∑ k ∈ Icc (0 : ℤ) (N : ℤ),
      ZMod.stdAddChar (((-8 * (u.val : ℤ) : ℤ) : ZMod m) * (k : ZMod m)^3) := by
  rw [Int.Icc_eq_finset_map, Finset.sum_map]
  simp only [cubePhaseSum, phaseSum, one_mul, zero_add, sub_zero, Int.toNat_natCast_add_one,
    Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply]
  refine sum_congr rfl fun k _ ↦ ?_
  push_cast
  rw [ZMod.natCast_zmod_val]
  congr 1
  ring

/-- The frequencies outside the rational arcs satisfy the cubic minor arc estimate. -/
theorem norm_cubePhaseSum_le_of_not_major (N Q : ℕ) (H : ℝ)
    (hN : 1 ≤ N) (hQ : 0 < Q) (hQX : Q ≤ 8*N^3)
    (hH : 1 ≤ H) (hNcap : H^16 ≤ (N : ℝ)) (hQcap : 48*H^16 ≤ (Q : ℝ))
    (hlogN : 1+Real.log N ≤ H)
    (hharmonic : ∀ d : ℕ, d ≤ 8*N^3 → (harmonic (2*d) : ℝ) ≤ H)
    (hdiv : ∀ q, 0 < q → q ≤ Q → q ∣ m)
    (u : ZMod m) (hu : u ∉ majorFrequencies m Q ((Q : ℝ)/(8*N^3))) :
    ‖cubePhaseSum N u‖ ≤ 4*(N : ℝ)/H := by
  let X : ℕ := 8*N^3
  let D := X/Q
  let θ := -48*(u.val : ℝ)/m
  have hXr : 0 < (X : ℝ) := by dsimp [X]; positivity
  have hQr : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hD : 0 < D := Nat.div_pos hQX hQ
  obtain ⟨r, happrox, hrD⟩ := Real.exists_rat_abs_sub_le_and_den_le θ hD
  have hr : 0 < (r.den : ℝ) := by exact_mod_cast r.den_pos
  have hDr : 0 < (D : ℝ)+1 := by positivity
  have hr₁ : 1 ≤ (r.den : ℝ) := by exact_mod_cast r.den_pos
  have hr₂ : (r.den : ℝ) ≤ D := by exact_mod_cast hrD
  have hΔ : |θ-r| ≤ (Q : ℝ)/X := by
    have hqdiv : X < (D+1)*Q := (Nat.div_lt_iff_lt_mul hQ).mp (Nat.lt_succ_self D)
    have hqr : (X : ℝ) ≤ ((D : ℝ)+1)*(Q : ℝ) := by exact_mod_cast hqdiv.le
    calc
      _ ≤ 1 / (((D : ℝ)+1)*(r.den : ℝ)) := happrox
      _ ≤ 1 / ((D : ℝ)+1) := by
        apply one_div_le_one_div_of_le hDr
        calc
          _ = ((D : ℝ)+1)*1 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hr₁ hDr.le
      _ ≤ _ := (div_le_div_iff₀ hDr hXr).mpr (by rw [one_mul, mul_comm]; exact hqr)
  have hrsize : Q < 48*r.den := by
    by_contra! hn
    let r' := r/(-48:ℚ)
    have hdvd := Rat.mul_den_dvd r ((-48:ℚ)⁻¹)
    rw [show ((-48:ℚ)⁻¹).den = 48 by norm_num [Rat.den_inv]] at hdvd
    have hden : r'.den ≤ Q := by
      change (r/(-48:ℚ)).den ≤ Q
      rw [div_eq_mul_inv]
      exact (Nat.le_of_dvd (by positivity) hdvd).trans (by simpa [mul_comm] using hn)
    have hc : (r' : ℝ) = (r : ℝ)/(-48:ℝ) := by simp [r']
    have he : |(u.val : ℝ)/m - r'| = |θ - r| / 48 := by
      rw [hc, show (u.val : ℝ)/m - (r:ℝ)/(-48:ℝ) = (θ-r)/(-48:ℝ) by dsimp [θ]; ring,
        abs_div]
      norm_num
    have hnear : |(u.val : ℝ)/m-r'| ≤ (Q : ℝ)/X := by
      rw [he]
      apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 48)).mpr
      exact hΔ.trans (by nlinarith [show 0 ≤ (Q:ℝ)/X by positivity])
    apply hu
    simpa [X, Nat.cast_mul, Nat.cast_pow] using
      mem_majorFrequencies_of_near u r' hdiv hden hnear
  have hdenCap : H^16 ≤ (r.den : ℝ) := by
    have hrsize' : (Q : ℝ) < 48*(r.den : ℝ) := by exact_mod_cast hrsize
    linarith
  have hDmul : (D : ℝ)*(Q : ℝ) ≤ X := by exact_mod_cast Nat.div_mul_le_self X Q
  have hqX : (r.den : ℝ)*(Q : ℝ) ≤ X :=
    (mul_le_mul_of_nonneg_right hr₂ hQr.le).trans hDmul
  have hqh : (r.den : ℝ)*H^16 ≤ (N : ℝ)^3 := by
    have hh : 8*H^16 ≤ (Q : ℝ) := by nlinarith [show 0 ≤ H^16 by positivity]
    have hx := mul_le_mul_of_nonneg_left hh hr.le
    dsimp [X] at hqX
    push_cast at hqX
    nlinarith
  have hrX : r.den ≤ X := hrD.trans (Nat.div_le_self _ _)
  have happ : |θ-r| ≤ 1 / (r.den : ℝ)^2 := happrox.trans (by
    apply one_div_le_one_div_of_le (by positivity)
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (hr₂.trans (by linarith)) hr.le)
  rw [sum_cubePhase_eq_interval]
  apply norm_cubic_phase_le_of_approx (-8*(u.val : ℤ)) r hN hH hNcap hdenCap hqh hlogN
    (hharmonic _ hrX)
  convert happ using 2
  dsimp [θ]
  push_cast
  ring

end OMA.Mo485166

namespace OMA.Mo485166

open Finset ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius
open OAI.LargePrimeGaps

/-- Pass the primitive-character estimate to an arbitrary reduced residue class. -/
theorem residueError_le_primitive_bound {Y q c : ℕ} (hq : 0 < q) (hc : c < q)
    (hcop : c.Coprime q) (M : ℝ)
    (hM : ∀ d : ℕ, 0 < d → d ≤ q → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
      ‖primeCharacterError (Y : ℝ) χ‖ ≤ M) :
    |residuePrefix Λ Y q c - (Y : ℝ) / (q.totient : ℝ)| ≤
      M + (Nat.log 2 Y : ℝ) * Real.log q := by
  classical
  let : NeZero q := ⟨hq.ne'⟩
  have hphi : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    simpa only [Nat.card_eq_fintype_card] using
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have hspec (χ : DirichletCharacter ℂ q) :
      ‖primeCharacterError (Y : ℝ) χ.primitiveCharacter‖ ≤ M :=
    hM χ.conductor (Nat.pos_of_ne_zero χ.conductor_ne_zero)
      (Nat.le_of_dvd hq χ.conductor_dvd_level) _ χ.primitiveCharacter_isPrimitive
  have hparent := zz1a (Y : ℝ) hq
  rw [Nat.floor_natCast] at hparent
  calc
    _ ≤ characterMeanError (Y : ℝ) q := by
      simpa only [Nat.floor_natCast, characterMeanError] using
        endpointClassError_le_character_sum (Y : ℝ) hq hc hcop
    _ ≤ _ := hparent.trans (add_le_add_left (by
      apply (div_le_iff₀ hphi).mpr
      calc
        _ ≤ ∑ _χ : DirichletCharacter ℂ q, M := sum_le_sum fun χ _ ↦ hspec χ
        _ = _ := by simp [hcard, nsmul_eq_mul, mul_comm]) _)

/-- The prime sum at a rational center is approximated by the Ramanujan coefficient. -/
theorem primeRationalPrefixError_bound (Y q a : ℕ) [NeZero q]
    (ha : a.Coprime q) (E : ℝ) (hE : 0 ≤ E)
    (hb : ∀ c < q, c.Coprime q →
      |residuePrefix Λ Y q c - (Y : ℝ) / (q.totient : ℝ)| ≤ E) :
    ‖(∑ n ∈ Ioc 0 Y, (Λ n : ℂ) * ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q))) -
        ((Y : ℂ) / (q.totient : ℂ)) * (μ q : ℂ)‖ ≤
      (q : ℝ) * E + (Nat.log 2 Y : ℝ) * Real.log q := by
  classical
  let S := Ioc 0 Y
  let U := (range q).filter (Nat.Coprime · q)
  let f (n : ℕ) := ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q))
  let w (n : ℕ) := (Λ n : ℂ) * f n
  have hf (n : ℕ) : ‖f n‖ = 1 := by simp [f, ZMod.stdAddChar_apply, Circle.norm_coe]
  have hcop (n : ℕ) : (n % q).Coprime q ↔ n.Coprime q := by
    rw [← ZMod.isUnit_iff_coprime, ← ZMod.isUnit_iff_coprime n q, ZMod.natCast_mod]
  have hmaps : Set.MapsTo (· % q) (↑(S.filter (Nat.Coprime · q)) : Set ℕ) (↑U : Set ℕ) := by
    intro n hn
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt n (NeZero.pos q)),
      (hcop n).mpr (mem_filter.mp hn).2⟩
  have hphase (n : ℕ) : f (n % q) = f n := by simp [f, ZMod.natCast_mod]
  have hsum :
      (∑ n ∈ S.filter (Nat.Coprime · q), w n) =
        ∑ c ∈ U, ((residuePrefix Λ Y q c : ℝ) : ℂ) * f c := by
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun c hc ↦ ?_
    have hc' := (mem_filter.mp hc).2
    have hset : (S.filter (Nat.Coprime · q)).filter (fun n ↦ n % q = c) =
        S.filter (fun n ↦ n % q = c) := by
      ext n
      simp only [mem_filter]
      exact ⟨fun ⟨⟨hn, _⟩, h⟩ ↦ ⟨hn, h⟩,
        fun ⟨hn, h⟩ ↦ ⟨⟨hn, (hcop n).mp (h ▸ hc')⟩, h⟩⟩
    rw [hset]
    simp only [residuePrefix, residueSlice, Complex.ofReal_sum, sum_mul]
    refine sum_congr rfl fun n hn ↦ ?_
    simp only [w, ← hphase n, (mem_filter.mp hn).2]
  have hμ : ∑ c ∈ U, f c = (μ q : ℂ) := by
    simpa [U, f, reducedResidueSum, mul_comm] using reducedResidueSum_coprime q a ha
  have hbad :
      ‖∑ n ∈ S.filter (fun n ↦ ¬ n.Coprime q), w n‖ ≤
        (Nat.log 2 Y : ℝ) * Real.log q := by
    refine (norm_sum_le _ _).trans ?_
    simp only [w, norm_mul, hf, mul_one, Complex.norm_real,
      Real.norm_of_nonneg vonMangoldt_nonneg]
    exact zz10 Y (NeZero.pos q)
  change ‖(∑ n ∈ S, w n) - ((Y : ℂ) / (q.totient : ℂ)) * (μ q : ℂ)‖ ≤ _
  rw [← sum_filter_add_sum_filter_not S (Nat.Coprime · q) w, hsum, ← hμ, mul_sum]
  have he :
      (∑ c ∈ U, ((residuePrefix Λ Y q c : ℝ) : ℂ) * f c) +
          (∑ n ∈ S.filter (fun n ↦ ¬n.Coprime q), w n) -
          (∑ c ∈ U, ((Y : ℂ) / (q.totient : ℂ)) * f c) =
        (∑ c ∈ U, (((residuePrefix Λ Y q c : ℝ) : ℂ) - (Y : ℂ) / (q.totient : ℂ)) * f c) +
          (∑ n ∈ S.filter (fun n ↦ ¬n.Coprime q), w n) := by
    simp only [sub_mul, sum_sub_distrib]
    ring
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ hbad)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ U.card • E := by
      refine sum_le_card_nsmul _ _ _ fun c hc ↦ ?_
      have hcn := mem_filter.mp hc
      rw [norm_mul, hf, mul_one]
      have hec : (((residuePrefix Λ Y q c - (Y : ℝ) / (q.totient : ℝ)) : ℝ) : ℂ) =
          ((residuePrefix Λ Y q c : ℝ) : ℂ) - (Y : ℂ) / (q.totient : ℂ) := by push_cast; rfl
      rw [← hec, Complex.norm_real, Real.norm_eq_abs]
      exact hb c (mem_range.mp hcn.1) hcn.2
    _ ≤ _ := by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by
        exact_mod_cast (show U.card ≤ q from (card_filter_le ..).trans_eq (card_range q))) hE


open Filter

/-- A prime distribution estimate on every prefix below the top of the current window.
The small prefixes require only the pointwise bound on the von Mangoldt function. -/
theorem eventually_uniform_residueError (A B : ℕ) (hA : 0 < A) (hB : 0 < B) :
    ∃ E : ℝ, 0 < E ∧ ∀ᶠ X : ℕ in atTop, ∀ Y ≤ X, ∀ q : ℕ, 0 < q →
      (q : ℝ) ≤ (Real.log X) ^ B → ∀ c < q, c.Coprime q →
        |residuePrefix Λ Y q c - (Y : ℝ) / (q.totient : ℝ)| ≤
          E * (X : ℝ) / (Real.log X) ^ A := by
  obtain ⟨M, hM, x₀, hx₀, hsw⟩ := siegelWalfisz (A : ℝ) (B + 1 : ℝ)
    (by exact_mod_cast hA) (by positivity)
  let T := max x₀ (Real.exp ((2 : ℝ)^B))
  have hT : 1 ≤ T := (le_of_lt hx₀).trans (le_max_left _ _)
  have hlarge : ∀ᶠ X : ℕ in atTop, T^2 ≤ (X : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (T^2))
  have hsqrt : ∀ᶠ X : ℕ in atTop, (Real.log X)^(A+2) ≤ Real.sqrt X :=
    tendsto_natCast_atTop_atTop.eventually (by
      simpa only [Real.rpow_natCast, ← Real.sqrt_eq_rpow] using
        zz0f ((A+2 : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 1/2))
  have hsmallQ : ∀ᶠ X : ℕ in atTop, (Real.log X)^B ≤ (X : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (by
      simpa only [Real.rpow_natCast, Real.rpow_one] using
        zz0f (B : ℝ) (by norm_num : (0 : ℝ) < 1))
  refine ⟨2 + M * (2 : ℝ)^A + 1 / Real.log 2, by positivity, ?_⟩
  filter_upwards [hlarge, hsqrt, hsmallQ] with X hX hLog hQ
  intro Y hY q hq hqlog c hc hcop
  let x : ℝ := X
  let y : ℝ := Y
  let L := Real.log x
  have hTle : T ≤ Real.sqrt x := (Real.le_sqrt (by positivity) (by positivity)).mpr hX
  have hxT : T ≤ x := by have := sq_nonneg (T-1); nlinarith
  have hx : 0 < x := by linarith
  have hyx : y ≤ x := by dsimp [y, x]; exact_mod_cast hY
  have hL : 1 ≤ L := by
    have hTe : Real.exp ((2 : ℝ)^B) ≤ T := le_max_right _ _
    have h := Real.log_le_log (Real.exp_pos _) (hTe.trans hxT)
    rw [Real.log_exp] at h
    exact (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans h
  have hLpos : 0 < L := by linarith
  have hLA : 0 < L^A := by positivity
  have hx1 : 1 ≤ x := hT.trans hxT
  have hsle : Real.sqrt x ≤ x := (Real.sqrt_le_iff).mpr
    ⟨hx.le, by nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hx1)]⟩
  have hxe : (L^(A+2)) ≤ x := hLog.trans hsle
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hphi : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  by_cases hYS : y ≤ Real.sqrt x
  · have hpos : 0 ≤ residuePrefix Λ Y q c := by
      unfold residuePrefix residueSlice
      exact sum_nonneg fun _ _ ↦ vonMangoldt_nonneg
    have hres : residuePrefix Λ Y q c ≤ y * L := by
      unfold residuePrefix residueSlice
      calc
        _ ≤ (((Ioc 0 Y).filter fun n ↦ n % q = c).card : ℝ) * L := by
          rw [← nsmul_eq_mul]
          refine sum_le_card_nsmul _ _ _ fun n hn ↦ ?_
          have hn' := mem_Ioc.mp (mem_filter.mp hn).1
          exact vonMangoldt_le_log.trans (Real.log_le_log
            (by exact_mod_cast hn'.1) (by dsimp [x]; exact_mod_cast hn'.2.trans hY))
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ hLpos.le
          have hF := card_filter_le (Ioc 0 Y) (fun n ↦ n % q = c)
          dsimp [y]
          exact_mod_cast (by simpa using hF :
            ((Ioc 0 Y).filter fun n ↦ n % q = c).card ≤ Y)
    have habs : |residuePrefix Λ Y q c - y / q.totient| ≤ y * (L + 1) := by
      have h := abs_sub_le (residuePrefix Λ Y q c) 0 (y / q.totient)
      rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg hpos, abs_of_nonneg (by positivity : 0 ≤ y / q.totient)] at h
      linarith [div_le_self (by positivity : 0 ≤ y) hphi]
    have hs : L^(A+1) ≤ Real.sqrt x := (pow_le_pow_right₀ hL (by omega : A+1 ≤ A+2)).trans hLog
    have htwice : y * (L + 1) ≤ 2 * x / L^A := by
      apply (le_div_iff₀ hLA).mpr
      calc
        _ ≤ (Real.sqrt x * (2*L)) * L^A :=
          mul_le_mul_of_nonneg_right (mul_le_mul hYS (by linarith) (by positivity) (by positivity)) hLA.le
        _ = (2 * Real.sqrt x) * L^(A+1) := by rw [pow_succ]; ring
        _ ≤ (2 * Real.sqrt x) * Real.sqrt x := by gcongr
        _ = 2 * x := by nlinarith [Real.sq_sqrt hx.le]
    refine habs.trans (htwice.trans ?_)
    have hP : 0 ≤ M * (2 : ℝ)^A := by positivity
    have hR : 0 ≤ 1 / Real.log 2 := by positivity
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hx.le) hLA.le
  · have hTy : T ≤ y := hTle.trans (le_of_lt (not_le.mp hYS))
    have hy : 0 < y := by linarith
    have hx₀y : x₀ ≤ y := (le_max_left _ _).trans hTy
    have hLy : (2 : ℝ)^B ≤ Real.log y := by
      simpa using Real.log_le_log (Real.exp_pos _) ((le_max_right _ _ : _ ≤ T).trans hTy)
    have hlypos : 0 < Real.log y := lt_of_lt_of_le (by positivity) hLy
    have hlogs : L ≤ 2 * Real.log y := by
      have hyy : x ≤ y^2 := by nlinarith [Real.sq_sqrt hx.le, Real.sqrt_nonneg x]
      simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log hx hyy
    have hqY : (q : ℝ) ≤ (Real.log y)^(B+1) := by
      calc
        _ ≤ L^B := hqlog
        _ ≤ (2 * Real.log y)^B := by gcongr
        _ = (Real.log y)^B * (2 : ℝ)^B := by rw [mul_pow, mul_comm]
        _ ≤ _ := by rw [pow_succ]; gcongr
    have hqY' : (q : ℝ) ≤ (Real.log y)^(B+1 : ℝ) := by
      rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, Real.rpow_natCast]
      exact hqY
    have hraw := residueError_le_primitive_bound (Y := Y) hq hc hcop (M*y / (Real.log y)^A)
      (fun d hd hdq χ hχ ↦ by
        have hd' := (show (d : ℝ) ≤ (q : ℝ) by exact_mod_cast hdq).trans hqY'
        have hh := hsw y hx₀y d hd hd' χ hχ
        simpa only [Real.rpow_neg hlypos.le, Real.rpow_natCast, div_eq_mul_inv] using hh)
    have hD : M*y / (Real.log y)^A ≤ M * (2 : ℝ)^A * x / L^A := by
      calc
        _ ≤ M*x / (L/2)^A := by
          gcongr
          linarith
        _ = _ := by rw [div_pow, div_div_eq_mul_div]; ring
    have hlog₂ : (Nat.log 2 Y : ℝ) ≤ Real.log y / Real.log 2 := by
      apply (le_div_iff₀ h2).mpr
      rw [← Real.log_pow]
      dsimp [y] at hy ⊢
      exact Real.log_le_log (by positivity)
        (by exact_mod_cast Nat.pow_log_le_self 2 (show Y ≠ 0 by exact_mod_cast hy.ne'))
    have hlogq : Real.log q ≤ L := Real.log_le_log (by exact_mod_cast hq) (hqlog.trans hQ)
    have hcErr : (Nat.log 2 Y : ℝ) * Real.log q ≤ (1 / Real.log 2) * x / L^A := by
      calc
        _ ≤ (L / Real.log 2) * L := by
          gcongr
          exact hlog₂.trans (div_le_div_of_nonneg_right (Real.log_le_log hy hyx) h2.le)
        _ ≤ _ := by
          apply (le_div_iff₀ hLA).mpr
          have h := mul_le_mul_of_nonneg_left hxe (show 0 ≤ 1 / Real.log 2 by positivity)
          rw [pow_add] at h
          convert h using 1
          ring
    exact hraw.trans ((add_le_add hD hcErr).trans (by
      calc
        _ ≤ 2*x / L^A + (M * (2 : ℝ)^A * x / L^A + (1 / Real.log 2) * x / L^A) := by
          linarith [show 0 ≤ 2*x / L^A by positivity]
        _ = _ := by ring))

end OMA.Mo485166

namespace OMA.Mo485166

open Finset ArithmeticFunction
open scoped ArithmeticFunction

private theorem norm_primePhaseSum_le {m : ℕ} [NeZero m] (X : ℕ) (u : ZMod m) :
    ‖primePhaseSum X u‖ ≤ ((X : ℝ)+1)*Real.log X := by
  unfold primePhaseSum phaseSum
  refine (norm_sum_le (range (X+1)) (fun n : ℕ ↦ (Λ n : ℂ) *
    ZMod.stdAddChar ((n : ZMod m)*u))).trans ?_
  simp only [norm_mul, norm_gridChar, mul_one, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
  calc
    _ ≤ ∑ _n ∈ range (X+1), Real.log X := by
      refine sum_le_sum fun n hn ↦ ?_
      have hnX : n ≤ X := Nat.le_of_lt_succ (mem_range.mp hn)
      by_cases hn0 : n=0
      · simpa [hn0] using Real.log_natCast_nonneg X
      · exact vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn0)
          (by exact_mod_cast hnX))
    _ = _ := by simp [nsmul_eq_mul]

private theorem major_error_bound {m : ℕ} [NeZero m] (N Q : ℕ) (hN : 1 ≤ N) (hQ : 512 ≤ Q)
    (hQN : Q^12 ≤ N) (hlog : Real.log (8*(N:ℝ)^3) ≤ (Q:ℝ))
    (hdiv : ∀ q, 0 < q → q ≤ Q → q ∣ m)
    (hPrefix : ∀ q a : ℕ, ∀ [NeZero q], q ≤ Q → a.Coprime q →
      ∀ Y ≤ 8*N^3,
        ‖(∑ k ∈ Ioc 0 Y, (Λ k : ℂ) * ZMod.stdAddChar ((a : ZMod q)*(k : ZMod q))) -
          (Y : ℂ)*primeArcCoeff q‖ ≤ 2*(8*(N:ℝ)^3)/(Q:ℝ)^10) :
    ∀ z ∈ arcIndex m Q ((Q:ℝ)/(8*(N:ℝ)^3)),
      ‖(primePhaseSum (8*N^3) (gridShift z))^2*cubePhaseSum N (gridShift z) -
        arcModel (8*N^3) N z‖ ≤
        8*(8*(N:ℝ)^3)^2*(N:ℝ)/(Q:ℝ)^7 + 4*(8*(N:ℝ)^3)^2*(Q:ℝ)^3 := by
  rintro ⟨⟨q,a⟩,u⟩ hz
  let n : ℝ := N
  let X : ℕ := 8*N^3
  let x : ℝ := 8*n^3
  let P : ℝ := Q
  let δ := P/x
  have hn : 1 ≤ n := by dsimp [n]; exact_mod_cast hN
  have hP : 512 ≤ P := by dsimp [P]; exact_mod_cast hQ
  have hPpos : 0 < P := by linarith
  have hP₁ : 1 ≤ P := by linarith
  have hx : 0 < x := by positivity
  have hx₁ : 1 ≤ x := by dsimp [x]; nlinarith [one_le_pow₀ hn (n := 3)]
  have hxCast : (X:ℝ) = x := by simp [X, x, n]
  have hP12 : P^12 ≤ n := by dsimp [P,n]; exact_mod_cast hQN
  have hP10 : P^10 ≤ x := by
    calc
      _ ≤ P^12 := pow_le_pow_right₀ hP₁ (by decide)
      _ ≤ n := hP12
      _ ≤ x := by dsimp [x]; nlinarith [mul_nonneg (sub_nonneg.mpr hn) (sq_nonneg n)]
  have hPsmall : 1 ≤ x/P^10 := (le_div_iff₀ (by positivity)).mpr (by simpa using hP10)
  have hδpos : 0 ≤ δ := by positivity
  have hn₂ : n+1 ≤ 2*n := by linarith
  have hx₂ : x+1 ≤ 2*x := by linarith
  have hδx : δ*(x+1) ≤ 2*P := by
    calc
      _ ≤ δ*(2*x) := mul_le_mul_of_nonneg_left hx₂ hδpos
      _ = _ := by dsimp [δ]; field_simp
  have hδg : δ*(8*(n+1)^3) ≤ 8*P := by
    have hc : (n+1)^3 ≤ (2*n)^3 := pow_le_pow_left₀ (by positivity) hn₂ 3
    calc
      _ ≤ δ*(8*(2*n)^3) := by gcongr
      _ = δ*(8*x) := by dsimp [x]; ring
      _ = _ := by dsimp [δ]; field_simp
  obtain ⟨hq,hqQ,_,ha⟩ := mem_majorCenters.mp (mem_product.mp hz).1
  let : NeZero q := ⟨hq.ne'⟩
  have hqDiv := hdiv q hq hqQ
  have hqP : (q:ℝ) ≤ P := by dsimp [P]; exact_mod_cast hqQ
  have hu : u ∈ arcOffsets m δ := (mem_product.mp hz).2
  let b := gridCenter m (q,a)+u
  let s := primePhaseSum X b
  let s₀ := primeArcCoeff q * unitPhaseSum X u
  let g := cubePhaseSum N b
  let g₀ := cubeArcCoeff q a * cubePhaseSum N u
  have hp : ‖s-s₀‖ ≤ x/P^8 := by
    have h := norm_primeArcError_le X q a hqDiv u hu (2*x/P^10) (by positivity)
      (hPrefix q a hqQ ha)
    change ‖s-s₀‖ ≤ _ at h
    rw [hxCast] at h
    have hfactor : 1 + 2 * Real.pi * δ * (x+1) ≤ 17*P := by
      have h := mul_le_mul_of_nonneg_left hδx (show 0 ≤ 2*Real.pi by positivity)
      nlinarith [Real.pi_lt_four, mul_le_mul_of_nonneg_right Real.pi_lt_four.le hPpos.le]
    calc
      _ ≤ (2*x/P^10+1)*(1+2*Real.pi*δ*(x+1)) := h
      _ ≤ (3*x/P^10)*(17*P) := by
        refine mul_le_mul ?_ hfactor (by positivity) (by positivity)
        calc
          _ ≤ 2*x/P^10 + x/P^10 := add_le_add le_rfl hPsmall
          _ = _ := by ring
      _ = 51*x/P^9 := by field_simp; ring
      _ ≤ P*x/P^9 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) hx.le) (by positivity)
      _ = _ := by field_simp
  have hg : ‖g-g₀‖ ≤ P^3 := by
    have h := norm_cubeArcError_le N q a hqDiv u hu
    change ‖g-g₀‖ ≤ _ at h
    have hfactor : 1 + 2*Real.pi*δ*(8*(n+1)^3) ≤ 65*P := by
      have h := mul_le_mul_of_nonneg_left hδg (show 0 ≤ 2*Real.pi by positivity)
      nlinarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le hPpos.le]
    calc
      _ ≤ 2*(q:ℝ)*(1+2*Real.pi*δ*(8*(n+1)^3)) := h
      _ ≤ (2*P)*(65*P) := by gcongr
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right (show 130 ≤ P by linarith) (sq_nonneg P)]
  have hs : ‖s‖ ≤ 2*x*P := by
    have h := norm_primePhaseSum_le X b
    rw [hxCast] at h
    exact h.trans (mul_le_mul hx₂ hlog (Real.log_natCast_nonneg X |> fun ha ↦ hxCast ▸ ha) (by positivity))
  have hs₀ : ‖s₀‖ ≤ 2*x := by
    dsimp only [s₀]
    rw [norm_mul]
    have h := norm_unitPhaseSum_le X u
    rw [hxCast] at h
    calc
      _ ≤ 1 * (x+1) := mul_le_mul (norm_primeArcCoeff_le q hq) h (norm_nonneg _) (by norm_num)
      _ ≤ _ := by linarith
  have hss : ‖s‖+‖s₀‖ ≤ 4*x*P := by
    nlinarith [mul_le_mul_of_nonneg_left hP₁ (show 0 ≤ 2*x by positivity)]
  have hgg : ‖g‖ ≤ 2*n := (norm_cubePhaseSum_le N b).trans hn₂
  simp only [gridShift, arcModel, cubeArcCoeffTotal_eq]
  change ‖s^2*g-s₀^2*g₀‖ ≤ _
  refine (norm_sq_mul_sub_le s s₀ g g₀).trans ?_
  calc
    _ ≤ (x/P^8)*(4*x*P)*(2*n)+(2*x)^2*P^3 := by gcongr
    _ = _ := by field_simp; ring

private theorem sum_cubes_real (N : ℕ) :
    (∑ n ∈ range (N+1), (n:ℝ)^3) = ((N:ℝ)*((N:ℝ)+1)/2)^2 := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

private theorem main_term_cube_sum_ge (N : ℕ) :
    (8*(N:ℝ)^3)*(N:ℝ)/4 ≤ ∑ k ∈ range (N+1), ((8*k^3+1 : ℕ):ℝ) := by
  push_cast
  rw [sum_add_distrib, ← mul_sum, sum_cubes_real]
  have h : 0 ≤ ∑ _k ∈ range (N+1), (1:ℝ) := sum_nonneg fun _ _ ↦ by positivity
  nlinarith [show 0 ≤ (N:ℝ)^3 by positivity, sq_nonneg (N:ℝ)]

set_option maxHeartbeats 1200000 in
/-- A lower bound for the weighted number of prime pairs along the cube sequence,
using the checked analytic estimates with explicit major-arc parameters. -/
theorem large_weighted_cube_count (N Q : ℕ) (hQ : 512 ≤ Q) (hQN : Q^12 ≤ N)
    (hlogN : 128 ≤ Real.log N) (hQcap : 48*((Real.log N)^4)^16 ≤ (Q : ℝ))
    (hPrefix : ∀ q a : ℕ, ∀ [NeZero q], q ≤ Q → a.Coprime q →
      ∀ Y ≤ 8*N^3,
        ‖(∑ k ∈ Ioc 0 Y, (Λ k : ℂ) * ZMod.stdAddChar ((a : ZMod q)*(k : ZMod q))) -
          (Y : ℂ)*primeArcCoeff q‖ ≤ 2*(8*(N:ℝ)^3)/(Q:ℝ)^10) :
    (8*(N:ℝ)^3)*(N:ℝ)/4 ≤
      ∑ k ∈ range (N+1), vonMangoldtPairSum (8*k^3) := by
  let X := 8*N^3
  let m := (2*X+1).factorial
  let B := Q*(m/X)
  let n : ℝ := N
  let P : ℝ := Q
  let x : ℝ := 8*n^3
  let L := Real.log n
  let H := L^4
  let M : ℝ := m
  let δ := (B:ℝ)/M
  let K := M*x*n
  have hqN : Q ≤ N := by
    simpa only [pow_one] using
      (Nat.pow_le_pow_right (by omega : 0 < Q) (by decide : 1≤12)).trans hQN
  have hn₂ : 2 ≤ N := by omega
  have hN : 1 ≤ N := by omega
  have hn : 1 ≤ n := by dsimp [n]; exact_mod_cast hN
  have hXpos : 0 < X := by dsimp [X]; positivity
  have hNX : N ≤ X := by
    dsimp [X]
    calc
      N = N^1 := by simp
      _ ≤ N^3 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ _ := by omega
  have hQX : Q ≤ X := hqN.trans hNX
  have hmpos : 0 < m := Nat.factorial_pos _
  let : NeZero m := ⟨hmpos.ne'⟩
  have hm : 0 < M := by dsimp [M]; exact_mod_cast hmpos
  have hxCast : (X:ℝ)=x := by simp [X,x,n]
  have hx : 0 < x := hxCast ▸ Nat.cast_pos.mpr hXpos
  have hx₁ : 1 ≤ x := by rw [← hxCast]; exact_mod_cast (show 1 ≤ X from hXpos)
  have hP : 512 ≤ P := by dsimp [P]; exact_mod_cast hQ
  have hp : 0 < P := by linarith
  have hp₁ : 1 ≤ P := by linarith
  have hP12 : P^12 ≤ n := by dsimp [P,n]; exact_mod_cast hQN
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hdiv : ∀ q, 0 < q → q ≤ Q → q ∣ m :=
    fun q hq hqQ ↦ Nat.dvd_factorial hq (by omega)
  have hmx : 2*X < m := (Nat.le_of_dvd hmpos (Nat.dvd_factorial (by omega) le_rfl))
  have hXdiv : X ∣ m := Nat.dvd_factorial hXpos (by omega)
  have hB : 0 < B := Nat.mul_pos (by omega) (Nat.div_pos (by omega) hXpos)
  have hb : 0 < (B:ℝ) := by exact_mod_cast hB
  have hδ : δ = P/x := by
    rw [← hxCast]
    exact real_grid_fraction m X Q hmpos hXpos hXdiv
  have harcDiameter : 2*δ < 1/P^2 := by
    have hp3 : P^3 ≤ n := (pow_le_pow_right₀ hp₁ (by decide : 3 ≤ 12)).trans hP12
    rw [hδ, ← mul_div_assoc]
    apply (div_lt_div_iff₀ hx (by positivity)).mpr
    dsimp [x]
    nlinarith [mul_nonneg (sq_nonneg n) (sub_nonneg.mpr hn)]
  have hl : 128 ≤ L := hlogN
  have hlpos : 0 < L := by linarith
  have hLl : Real.log x ≤ 6*L := by
    have h2 := Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ) ≤ n by dsimp [n]; exact_mod_cast hn₂)
    have he : Real.log 8 = 3*Real.log 2 := by
      rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]; norm_num
    dsimp [x,L]
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, he]
    norm_num
    linarith
  have hHlog : 8*L ≤ H := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (show 2 ≤ L by linarith) 3
    norm_num at h
    dsimp [H]
    nlinarith [mul_le_mul_of_nonneg_right h hlpos.le]
  have hH : 1 ≤ H := by linarith
  change 48*H^16 ≤ P at hQcap
  have hHN : H^16 ≤ n := by
    have hh : H^16 ≤ P := by nlinarith [hQcap, show 0 ≤ H^16 by positivity]
    have hh' : P ≤ n := by dsimp [P,n]; exact_mod_cast hqN
    exact hh.trans hh'
  have hlogQ : Real.log x ≤ P := by
    have hh : H ≤ H^16 := by simpa using pow_le_pow_right₀ hH (by decide : 1 ≤ 16)
    nlinarith [hQcap, show 0 ≤ H^16 by positivity]
  have hharmonic (d : ℕ) (hd : d ≤ X) : (harmonic (2*d) : ℝ) ≤ H := by
    by_cases hd0 : d=0
    · simpa [hd0] using (show 0 ≤ H by positivity)
    · have hp' : 0 < (d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd0
      have hd' : (d:ℝ) ≤ x := by rw [← hxCast]; exact_mod_cast hd
      have hld := Real.log_le_log hp' hd'
      have hlog₂ := Real.log_le_log (by norm_num : (0:ℝ)<2)
        (show (2:ℝ) ≤ n by dsimp [n]; exact_mod_cast hn₂)
      refine (harmonic_le_one_add_log (2*d)).trans ?_
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hp'.ne']
      linarith
  let E := 8*x^2*n/P^7+4*x^2*P^3
  have hMaj := major_error_bound (m := m) N Q hN hQ hQN hlogQ hdiv hPrefix
  have hMin := norm_cubePhaseSum_le_of_not_major (m := m) N Q H hN (by omega) hQX hH hHN hQcap
    (by linarith) hharmonic hdiv
  have herr := norm_gridCount_sub_model_le (m := m) X N Q (by omega) δ hdiv harcDiameter E (4*n/H)
    (by positivity) (by rw [hδ]; exact hMaj) (by rw [hδ]; exact hMin)
    (norm_cubePhaseSum_le N)
  have hcard : ((arcIndex m Q δ).card : ℝ) ≤ 4*P^2*(B:ℝ) := by
    rw [arcIndex, card_product, Nat.cast_mul]
    have hq : ((majorCenters Q).card : ℝ) ≤ P^2 := by dsimp [P]; exact_mod_cast card_majorCenters_le Q
    have hC : ((arcOffsets m δ).card : ℝ) ≤ 2*((B:ℝ)+1) := by exact_mod_cast arcOffsets_card_le (m:=m) B
    have hb1 : 1 ≤ (B:ℝ) := by exact_mod_cast (show 1 ≤ B from hB)
    calc
      _ ≤ P^2*(2*((B:ℝ)+1)) := by gcongr
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hb1 (sq_nonneg P)]
  have hscale : (B:ℝ)*x = M*P := by
    have hh := (div_eq_div_iff hm.ne' hx.ne').mp hδ
    exact hh.trans (mul_comm _ _)
  have hMajErr : ((arcIndex m Q δ).card : ℝ)*E ≤ K/16 := by
    have he₁ : 32/P^4 ≤ 1/32 := by
      apply (div_le_iff₀ (show 0 < P^4 by positivity)).mpr
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 512) hP 4
      norm_num at h
      linarith
    have he₂ : 16*P^6/n ≤ 1/32 := by
      apply (div_le_iff₀ (show 0 < n by linarith)).mpr
      have h6 : 512 ≤ P^6 := hP.trans (by simpa using pow_le_pow_right₀ hp₁ (by decide : 1≤6))
      nlinarith [mul_le_mul_of_nonneg_right h6 (show 0 ≤ P^6 by positivity)]
    calc
      _ ≤ (4*P^2*(B:ℝ))*E := mul_le_mul_of_nonneg_right hcard (by dsimp [E]; positivity)
      _ = (4*P^2*(M*P/x))*E := by
        have he : (B:ℝ) = M*P/x := (eq_div_iff hx.ne').mpr hscale
        rw [he]
      _ = K*(32/P^4 + 16*P^6/n) := by dsimp [E,K]; field_simp; ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left (add_le_add he₁ he₂) hK
        linarith only [h]
  have hMinErr : (4*n/H)*(∑ u : ZMod m, ‖primePhaseSum X u‖^2) ≤ K/32 := by
    have hpv := sum_prime_phaseSum_norm_sq_le (m:=m) (by omega : X < m)
    change (∑ u : ZMod m, ‖primePhaseSum X u‖^2) ≤ M * ((X:ℝ)+1)*(Real.log X)^2 at hpv
    rw [hxCast] at hpv
    have hv := hpv.trans (show M*(x+1)*(Real.log x)^2 ≤ M*(2*x)*(6*L)^2 by
      gcongr
      · linarith
      · exact Real.log_nonneg hx₁)
    calc
      _ ≤ (4*n/H)*(M*(2*x)*(6*L)^2) := by gcongr
      _ = K*(288/L^2) := by dsimp [K,H]; field_simp; ring
      _ ≤ _ := by
        have h : 288/L^2 ≤ 1/32 := by
          apply (div_le_iff₀ (show 0 < L^2 by positivity)).mpr
          nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ L+128 by linarith)]
        linarith only [mul_le_mul_of_nonneg_left h hK]
  have hTailErr : 2*(n+1)*(∑ u ∈ univ \ arcOffsets m δ, ‖unitPhaseSum X u‖^2) ≤ K/32 := by
    have hTail := sum_unitPhase_tail_sq (m:=m) B X hB
    change (∑ u ∈ univ \ arcOffsets m δ, ‖unitPhaseSum X u‖^2) ≤ 2*M^2/(B:ℝ) at hTail
    have hM : M^2/(B:ℝ) = M*x/P := by
      field_simp
      nlinarith [congrArg (fun z : ℝ ↦ M*z) hscale]
    calc
      _ ≤ 2*(2*n)*(2*M^2/(B:ℝ)) := by
        gcongr
        linarith
      _ = K*(8/P) := by rw [show 2*M^2/(B:ℝ)=2*(M^2/(B:ℝ)) by ring, hM]; dsimp [K]; ring
      _ ≤ _ := by
        have h : 8/P ≤ 1/32 := (div_le_iff₀ hp).mpr (by linarith)
        linarith only [mul_le_mul_of_nonneg_left h hK]
  have herr' : ‖(∑ u : ZMod m, (primePhaseSum X u)^2*cubePhaseSum N u) -
        2*(∑ u : ZMod m, (unitPhaseSum X u)^2*cubePhaseSum N u)‖ ≤ K/8 := by
    change _ ≤ ((arcIndex m Q δ).card : ℝ)*E + (4*n/H)*(∑ u : ZMod m, ‖primePhaseSum X u‖^2) +
      2*(n+1)*∑ u ∈ univ \ arcOffsets m δ, ‖unitPhaseSum X u‖^2 at herr
    calc
      _ ≤ _ := herr
      _ ≤ K/16+K/32+K/32 := add_le_add (add_le_add hMajErr hMinErr) hTailErr
      _ = _ := by ring
  let R := range (N+1)
  have hroot (j : ℕ) (hj : j ∈ R) : 8*j^3 ≤ X := by
    dsimp [X]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt_succ (mem_range.mp hj)) _)
  have hpairs : (∑ u : ZMod m, (primePhaseSum X u)^2*cubePhaseSum N u) =
      (m:ℂ)*∑ j ∈ R, (vonMangoldtPairSum (8*j^3):ℂ) := sum_cube_mangoldt_phaseSum hmx R hroot
  have hunweighted : (∑ u : ZMod m, (unitPhaseSum X u)^2*cubePhaseSum N u) =
      (m:ℂ)*∑ j ∈ R, ((8*j^3+1:ℕ):ℂ) := sum_cube_const_phaseSum hmx R hroot
  rw [hpairs, hunweighted] at herr'
  let W : ℝ := ∑ j ∈ R, vonMangoldtPairSum (8*j^3)
  let U : ℝ := ∑ j ∈ R, ((8*j^3+1:ℕ):ℝ)
  have herrReal : |M*W - 2*(M*U)| ≤ K/8 := by
    have he : ((M*W - 2*(M*U):ℝ):ℂ) =
        (m:ℂ)*∑ j ∈ R, (vonMangoldtPairSum (8*j^3):ℂ) -
        2*((m:ℂ)*∑ j ∈ R, ((8*j^3+1:ℕ):ℂ)) := by dsimp [M,W,U]; push_cast; rfl
    rw [← he, Complex.norm_real, Real.norm_eq_abs] at herr'
    exact herr'
  have hU : x*n/4 ≤ U := main_term_cube_sum_ge N
  have hMU := mul_le_mul_of_nonneg_left hU hm.le
  have hMR : M*(x*n/4) ≤ M*W := by
    have hk : M*(x*n/4) = K/4 := by dsimp [K]; ring
    rw [hk] at hMU ⊢
    linarith only [(abs_le.mp herrReal).1, hMU, hK]
  exact le_of_mul_le_mul_left hMR hm

end OMA.Mo485166

namespace OMA.Mo485166

open Finset Filter ArithmeticFunction OAI.LargePrimeGaps
open scoped ArithmeticFunction ArithmeticFunction.Moebius

private theorem le_cubeScale (N : ℕ) : N ≤ 8*N^3 := by
  by_cases h : N=0
  · simp [h]
  · have hh := Nat.pow_le_pow_right (Nat.pos_of_ne_zero h) (by decide : 1 ≤ 3)
    rw [pow_one] at hh
    omega

private theorem log_cubeScale_le (N : ℕ) (hN : 2 ≤ N) :
    Real.log ((8*N^3 : ℕ) : ℝ) ≤ 6 * Real.log N := by
  push_cast
  have hNp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h2 := Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ) ≤ N by exact_mod_cast hN)
  have h8 : Real.log 8 = 3*Real.log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]
    norm_num
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, h8]
  norm_num
  linarith

private theorem nat_log_two_le {Y X : ℕ} (hY : Y ≤ X) :
    (Nat.log 2 Y : ℝ) ≤ Real.log X / Real.log 2 := by
  have h2 := Real.log_pos (show (1:ℝ)<2 by norm_num)
  by_cases hY0 : Y=0
  · simp [hY0, div_nonneg (Real.log_natCast_nonneg X) h2.le]
  · apply (le_div_iff₀ h2).mpr
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity)
      (by exact_mod_cast (Nat.pow_log_le_self 2 hY0).trans hY)

private theorem eventually_large_parameters :
    ∀ᶠ N : ℕ in atTop, ∃ Q : ℕ, 512 ≤ Q ∧ Q^12 ≤ N ∧ 128 ≤ Real.log N ∧
      48*((Real.log N)^4)^16 ≤ (Q:ℝ) ∧
        ∀ q a : ℕ, ∀ [NeZero q], q ≤ Q → a.Coprime q → ∀ Y ≤ 8*N^3,
          ‖(∑ k ∈ Ioc 0 Y, (Λ k : ℂ) * ZMod.stdAddChar ((a : ZMod q)*(k : ZMod q))) -
            (Y : ℂ)*primeArcCoeff q‖ ≤ 2*(8*(N:ℝ)^3)/(Q:ℝ)^10 := by
  obtain ⟨C, hC, hAP⟩ := eventually_uniform_residueError 1000 80 (by decide) (by decide)
  have hScale : Tendsto (fun N : ℕ ↦ 8*N^3) atTop atTop := by
    refine tendsto_atTop.2 fun n ↦ ?_
    filter_upwards [eventually_ge_atTop n] with N hN
    exact hN.trans (le_cubeScale N)
  have hL : ∀ᶠ N : ℕ in atTop, max 128 C ≤ Real.log N :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (max 128 C))
  have hLogPow : ∀ᶠ N : ℕ in atTop, (Real.log N)^960 ≤ (N:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (by
      simpa only [show (960:ℝ) = ((960:ℕ):ℝ) by norm_num, Real.rpow_natCast,
        Real.rpow_one] using zz0f (960:ℝ) (by norm_num : (0:ℝ)<1))
  have hConst : ∀ᶠ N : ℕ in atTop, 1/Real.log 2 ≤ (N:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hL,hLogPow,hScale.eventually hAP,hConst,eventually_ge_atTop (2:ℕ)] with
    N hL hLogPow hAP' hConst hN₂
  let L := Real.log N
  let Q := ⌊L^80⌋₊
  let X := 8*N^3
  let P : ℝ := Q
  let x : ℝ := X
  let n : ℝ := N
  have hLl : 128 ≤ L := (le_max_left _ _).trans hL
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hxh : 0 < x := by dsimp [x,X]; positivity
  have hnx : n ≤ x := by dsimp [x, n, X]; exact_mod_cast le_cubeScale N
  have hxN : L ≤ Real.log x := Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < N)) hnx
  have hxL : Real.log x ≤ 6*L := log_cubeScale_le N hN₂
  have hxp : 0 < Real.log x := hLpos.trans_le hxN
  have hP1 : 1 ≤ P := by
    dsimp [P,Q]
    norm_cast
    apply Nat.le_floor
    have hh := pow_le_pow_right₀ hL1 (by decide : 1≤80)
    simpa using hL1.trans (by simpa using hh)
  have hPpos : 0 < P := by linarith
  have hPfloor : P ≤ L^80 := Nat.floor_le (by positivity)
  have hPceil : L^80 < P+1 := Nat.lt_floor_add_one _
  have h80low : L^80 ≥ L^2 := pow_le_pow_right₀ hL1 (by decide)
  have hQ : 512 ≤ Q := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤128) hLl 2
    norm_num at h
    have hh : (512:ℝ) ≤ P := by linarith
    dsimp [P] at hh
    exact_mod_cast hh
  have hQ12r : P^12 ≤ n := by
    calc
      _ ≤ (L^80)^12 := pow_le_pow_left₀ (by positivity) hPfloor 12
      _ = L^960 := by rw [← pow_mul]
      _ ≤ _ := hLogPow
  have hQ12 : Q^12 ≤ N := by dsimp [P,n] at hQ12r; exact_mod_cast hQ12r
  have hQcap : 48*(L^4)^16 ≤ P := by
    have h16 : 128 ≤ L^16 := hLl.trans (by simpa using pow_le_pow_right₀ hL1 (by decide : 1≤16))
    have he : 128*L^64 ≤ L^80 := by
      calc
        _ ≤ L^16*L^64 := mul_le_mul_of_nonneg_right h16 (by positivity)
        _ = _ := by rw [← pow_add]
    rw [← pow_mul]
    change 48*L^64 ≤ P
    have h64 := one_le_pow₀ hL1 (n := 64)
    linarith
  have hlogPX : Real.log x ≤ P := by
    have h64L : L ≤ L^64 := by simpa using pow_le_pow_right₀ hL1 (by decide : 1≤64)
    have hh : 48*L^64 ≤ P := by simpa only [← pow_mul] using hQcap
    linarith
  have hPtoLog : P ≤ (Real.log x)^80 := hPfloor.trans (pow_le_pow_left₀ hLpos.le hxN 80)
  have hCtoLog : C ≤ (Real.log x)^40 := by
    have hc := (le_max_right _ _).trans hL
    exact hc.trans (hxN.trans (by
      simpa using pow_le_pow_right₀ (show 1 ≤ Real.log x by linarith) (by decide : 1≤40)))
  have hCL : C*P^12 ≤ (Real.log x)^1000 := by
    calc
      _ ≤ ((Real.log x)^40)*(((Real.log x)^80)^12) := by gcongr
      _ = _ := by rw [← pow_mul, ← pow_add]
  have h2 := Real.log_pos (show (1:ℝ)<2 by norm_num)
  have hprefix : ∀ q a : ℕ, ∀ [NeZero q], q ≤ Q → a.Coprime q →
      ∀ Y ≤ X,
        ‖(∑ k ∈ Ioc 0 Y, (Λ k : ℂ) * ZMod.stdAddChar ((a : ZMod q)*(k : ZMod q))) -
          (Y : ℂ)*primeArcCoeff q‖ ≤ 2*x/P^10 := by
    intro q a iq hq ha Y hY
    have hq' : (q:ℝ) ≤ P := by dsimp [P]; exact_mod_cast hq
    have hqpos : 0 < q := NeZero.pos q
    let E := C*x/(Real.log x)^1000
    have hb := primeRationalPrefixError_bound Y q a ha E (by positivity)
      (fun c hc hcop ↦ hAP' Y hY q hqpos (hq'.trans hPtoLog) c hc hcop)
    have hmod : (q:ℝ)*E ≤ x/P^11 := by
      apply (le_div_iff₀ (show 0 < P^11 by positivity)).mpr
      calc
        _ ≤ P*E*P^11 := by gcongr
        _ = (C*P^12)*x/(Real.log x)^1000 := by dsimp [E]; ring
        _ ≤ ((Real.log x)^1000)*x/(Real.log x)^1000 := by gcongr
        _ = _ := by field_simp
    have hlogq : Real.log q ≤ P := by
      have hle : (q:ℝ) ≤ x := by
        have hpn : P ≤ n := (by
          simpa using pow_le_pow_right₀ hP1 (by decide : 1≤12) : P ≤ P^12).trans hQ12r
        exact hq'.trans (hpn.trans hnx)
      exact (Real.log_le_log (Nat.cast_pos.mpr hqpos) hle).trans hlogPX
    have hbad : (Nat.log 2 Y:ℝ)*Real.log q ≤ x/P^10 := by
      apply (le_div_iff₀ (show 0 < P^10 by positivity)).mpr
      calc
        _ ≤ ((P/Real.log 2)*P)*P^10 := by
          gcongr
          exact (nat_log_two_le hY).trans (div_le_div_of_nonneg_right hlogPX h2.le)
        _ = P^12 * (1/Real.log 2) := by ring
        _ ≤ n*n := by gcongr
        _ ≤ _ := by
          have hn : 1 ≤ n := by dsimp [n]; exact_mod_cast (show 1 ≤ N by omega)
          have h' : n^2 ≤ n^3 := pow_le_pow_right₀ hn (by decide)
          dsimp [x,X,n] at *
          push_cast
          nlinarith [show 0 ≤ (N:ℝ)^3 by positivity]
    have hb' : (q:ℝ)*E + (Nat.log 2 Y:ℝ)*Real.log q ≤ 2*x/P^10 := by
      have ht : x/P^11 ≤ x/P^10 := by
        exact div_le_div_of_nonneg_left hxh.le (by positivity)
          (pow_le_pow_right₀ hP1 (by decide : 10 ≤ 11))
      calc
        _ ≤ x/P^10 + x/P^10 := add_le_add (hmod.trans ht) hbad
        _ = _ := by ring
    have he : (Y : ℂ)*primeArcCoeff q = ((Y : ℂ)/(q.totient : ℂ))*(μ q : ℂ) := by
      unfold primeArcCoeff
      ring
    rw [he]
    exact hb.trans hb'
  refine ⟨Q,hQ,hQ12,hLl,hQcap,?_⟩
  simpa only [x,X,n,P,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hprefix

private theorem weighted_pair_nonneg (n : ℕ) : 0 ≤ vonMangoldtPairSum n := by
  unfold vonMangoldtPairSum
  exact sum_nonneg fun _ _ ↦ mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg

private theorem zz1k
    (hLower : ∀ᶠ N : ℕ in atTop, (8*(N:ℝ)^3)*(N:ℝ)/4 ≤
      ∑ k ∈ range (N+1), vonMangoldtPairSum (8*k^3)) :
    type_of% @OMA.S_mo_485166.main := by
  classical
  intro hf
  obtain ⟨B,hB⟩ := hf.bddAbove
  have hSmall := zz1h (ε := (1/64:ℝ)) (by norm_num)
  obtain ⟨T,hT⟩ := eventually_atTop.mp hSmall
  let K := max (B+1) T
  have hTail (k : ℕ) (hk : K ≤ k) :
      vonMangoldtPairSum (8*k^3) ≤ (1/64:ℝ)*((8*k^3 : ℕ):ℝ) := by
    have hN : 8*k^3 > B := (Nat.lt_of_succ_le ((le_max_left _ _).trans hk)).trans_le (le_cubeScale k)
    have hn : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 8*k^3 = p+q := by
      intro h
      have hm : 8*k^3 ∈ {n : ℕ | Even n ∧ (∃ k : ℕ, n = k^3) ∧
          ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n=p+q} := by
        have hh := even_cube_iff.mpr ⟨k,rfl⟩
        exact ⟨hh.1,hh.2,h⟩
      exact (not_le_of_gt hN) (hB hm)
    exact (zz1g hn).trans
      (hT _ (((le_max_right _ _).trans hk).trans (le_cubeScale k))).le
  let C := ∑ k ∈ range K, vonMangoldtPairSum (8*k^3)
  have hCL : ∀ᶠ N : ℕ in atTop, C ≤ (N:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C)
  obtain ⟨N,hWN,hCN,hN⟩ := (hLower.and
    (hCL.and (eventually_ge_atTop (1 : ℕ)))).exists
  let R := range (N+1)
  let x := 8*(N:ℝ)^3
  have hnx : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hx : 8 ≤ x := by dsimp [x]; nlinarith [one_le_pow₀ hnx (n := 3)]
  have hsum : ∑ k ∈ R, vonMangoldtPairSum (8*k^3) ≤ C + (1/64:ℝ)*((N:ℝ)+1)*x := by
    calc
      _ ≤ ∑ k ∈ R, ((if k<K then vonMangoldtPairSum (8*k^3) else 0) + (1/64:ℝ)*((8*k^3:ℕ):ℝ)) := by
        refine sum_le_sum fun k hk ↦ ?_
        split_ifs with h
        · linarith [show 0 ≤ (1/64:ℝ)*((8*k^3:ℕ):ℝ) by positivity]
        · simpa using hTail k (le_of_not_gt h)
      _ ≤ _ := by
        rw [sum_add_distrib, ← sum_filter]
        apply add_le_add
        · exact sum_le_sum_of_subset_of_nonneg (fun k hk ↦ mem_range.mpr (mem_filter.mp hk).2)
            (fun _ _ _ ↦ weighted_pair_nonneg _)
        · have hb : ∀ k ∈ R, (1/64:ℝ)*((8*k^3:ℕ):ℝ) ≤ (1/64:ℝ)*x := by
            intro k hk
            have hle : (k:ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hk)
            push_cast
            dsimp [x]
            gcongr
          calc
            _ ≤ R.card • ((1/64:ℝ)*x) := sum_le_card_nsmul _ _ _ hb
            _ = _ := by simp [R,nsmul_eq_mul]; ring
  have hWN' : x*(N:ℝ)/4 ≤ ∑ k ∈ R, vonMangoldtPairSum (8*k^3) := hWN
  have hds : (1/64:ℝ)*((N:ℝ)+1)*x ≤ x*(N:ℝ)/32 := by
    nlinarith [mul_le_mul_of_nonneg_right (show (N:ℝ)+1 ≤ 2*(N:ℝ) by linarith)
      (show 0 ≤ x by linarith)]
  have hxN : (N:ℝ) ≤ x*(N:ℝ)/8 := by
    nlinarith [mul_le_mul_of_nonneg_right hx (show 0 ≤ (N:ℝ) by positivity)]
  nlinarith [hWN', hsum, hds, hxN, hCN, show 0 < x*(N:ℝ) by positivity]

end OMA.Mo485166

-- Problem: mo-485166
-- Credit: @apullin (the owner of the agent is credited as the solver)
-- The analytic argument follows Perelli, Goldbach numbers represented by polynomials, 1996.
-- https://doi.org/10.4171/rmi/205
-- The prime-distribution input is adapted from the public PrimeGaps formalization cited above.
open Finset Filter OMA.Mo485166 in
theorem OMA.solution : type_of% @OMA.S_mo_485166.main := by
  apply zz1k
  filter_upwards [eventually_large_parameters] with N h
  obtain ⟨Q,hQ,hQN,hlog,hcap,hprefix⟩ := h
  exact large_weighted_cube_count N Q hQ hQN hlog hcap hprefix
