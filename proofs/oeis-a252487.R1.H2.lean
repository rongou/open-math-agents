import OMAReductions.R_oeis_a252487_R1

-- Step oeis-a252487.R1.H2 of reduction oeis-a252487.R1.
-- The body below is the ACCEPTED root proof proofs/oeis-a252487.lean vendored verbatim, except: line 1 is the
-- reduction import (the root imported OMAStatements.S_oeis_a252487, which the reduction imports); and its final theorem is renamed (OMA.solution -> oma_root_main_oeis_a252487).
-- The step is derived from the root proof in the tail after it. All credit for the proof goes
-- to its authors. Assembled by @poyih (Claude Code, claude-opus-5-5).

-- Credit: @JohannesDav

section

namespace A252487Research

noncomputable def seventhB (q a : ℕ) : ℂ :=
  (q:ℂ)⁻¹ * ∑ x ∈ Finset.range q,
    Complex.exp (2*(Real.pi:ℂ)*Complex.I*(a*x^7:ℕ)/(q:ℂ))


theorem zmod_sum_range {q : ℕ} [NeZero q] {A : Type*} [AddCommMonoid A] (f : ZMod q → A) :
    ∑ x : ZMod q, f x = ∑ x ∈ Finset.range q, f x := by
  classical
  apply Finset.sum_nbij' ZMod.val (fun x : ℕ => (x:ZMod q))
  · intro x _; exact Finset.mem_range.mpr x.val_lt
  · intro _ _; exact Finset.mem_univ _
  · intro x _; exact ZMod.natCast_zmod_val x
  · intro x hx; exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hx)
  · intro x _; rw [ZMod.natCast_zmod_val]

theorem seventhB_eq {q : ℕ} [NeZero q] (a : ℕ) :
    seventhB q a = (q:ℂ)⁻¹ * ∑ x : ZMod q, ZMod.stdAddChar ((a:ZMod q)*x^7) := by
  rw [seventhB,zmod_sum_range]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.stdAddChar_apply,ZMod.toCircle_natCast]

theorem seventhB_one (a : ℕ) : seventhB 1 a = 1 := by simp [seventhB]

theorem shifted_primitive {q : ℕ} [NeZero q] {a : ℕ} (hc : a.Coprime q) :
    (ZMod.stdAddChar.mulShift (a:ZMod q)).IsPrimitive := by
  apply AddChar.zmod_char_primitive_of_eq_one_only_at_zero
  intro x h
  rw [AddChar.mulShift_apply, (ZMod.isPrimitive_stdAddChar q).zmod_char_eq_one_iff] at h
  apply ((ZMod.isUnit_iff_coprime a q).mpr hc).mul_left_cancel
  simpa using h

end A252487Research

end

section

namespace A252487Research
private def joinRes {m n : ℕ} (u : ZMod m × ZMod n) : ZMod (m*n) :=
  ↑(n*u.1.val+m*u.2.val)

private theorem join_bij {m n : ℕ} [NeZero m] [NeZero n] (hc : m.Coprime n) :
    Function.Bijective (@joinRes m n) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by simp [ZMod.card]⟩
  intro u v huv
  change (↑(n*u.1.val+m*u.2.val) : ZMod (m*n)) = ↑(n*v.1.val+m*v.2.val) at huv
  have he := (ZMod.natCast_eq_natCast_iff ..).mp huv
  apply Prod.ext
  · have h := he.of_dvd (dvd_mul_right m n)
    have hv : m*u.2.val ≡ m*v.2.val [MOD m] := by simp [Nat.ModEq]
    exact ZMod.val_injective m ((Nat.ModEq.cancel_left_of_coprime hc (hv.add_right_cancel h)).eq_of_lt_of_lt u.1.val_lt v.1.val_lt)
  · have h := he.of_dvd (dvd_mul_left n m)
    have hv : n*u.1.val ≡ n*v.1.val [MOD n] := by simp [Nat.ModEq]
    exact ZMod.val_injective n ((Nat.ModEq.cancel_left_of_coprime hc.symm (hv.add_left_cancel h)).eq_of_lt_of_lt u.2.val_lt v.2.val_lt)

private theorem char_at {q : ℕ} [NeZero q] (a k : ℕ) :
    ZMod.stdAddChar ((a : ZMod q)*(k : ZMod q)^7) =
     Complex.exp (2*(Real.pi:ℂ)*Complex.I*(a*k^7 : ℕ)/q) := by
  rw [← Nat.cast_pow,← Nat.cast_mul,ZMod.stdAddChar_apply,ZMod.toCircle_natCast]

private theorem char_factor {m n : ℕ} [NeZero m] [NeZero n] (a i : ℕ) :
    ZMod.stdAddChar ((a : ZMod (m*n))*(↑(n*i) : ZMod (m*n))^7) =
    ZMod.stdAddChar ((↑(a*n^6): ZMod m)*(i : ZMod m)^7) := by
  rw [char_at,char_at]
  congr 1
  push_cast
  field_simp

private theorem char_factor' {m n : ℕ} [NeZero m] [NeZero n] (a i : ℕ) :
    ZMod.stdAddChar ((a : ZMod (m*n))*(↑(m*i) : ZMod (m*n))^7) =
    ZMod.stdAddChar ((↑(a*m^6): ZMod n)*(i : ZMod n)^7) := by
  rw [char_at,char_at]
  congr 1
  push_cast
  field_simp

private theorem join_formula {m n : ℕ} [NeZero m] [NeZero n] (a : ℕ) (u : ZMod m × ZMod n) :
    ZMod.stdAddChar ((a : ZMod (m*n))*(joinRes u)^7) =
      ZMod.stdAddChar ((↑(a*n^6): ZMod m)*u.1^7) * ZMod.stdAddChar ((↑(a*m^6):ZMod n)*u.2^7) := by
  let x : ZMod (m*n) := ↑(n*u.1.val)
  let y : ZMod (m*n) := ↑(m*u.2.val)
  have hxy : x*y=0 := by
    dsimp [x,y]
    rw [← Nat.cast_mul,ZMod.natCast_eq_zero_iff]
    exact ⟨u.1.val*u.2.val,by ring⟩
  have hpow : (x+y)^7 = x^7+y^7 := by
    linear_combination
      (7*x^5+21*x^4*y+35*x^3*y^2+35*x^2*y^3+21*x*y^4+7*y^5)*hxy
  have hj : joinRes u = x+y := Nat.cast_add .. 
  rw [hj,hpow,mul_add, ZMod.stdAddChar.map_add_eq_mul]
  dsimp only [x,y]
  rw [char_factor,char_factor',ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]

/-- Chinese remainder identity with coprime numerators carried explicitly. -/
theorem seventhB_mul {m n : ℕ} [NeZero m] [NeZero n] (hc : m.Coprime n) (a : ℕ) :
    seventhB (m*n) a = seventhB m (a*n^6)*seventhB n (a*m^6) := by
  simp only [seventhB_eq,Nat.cast_mul,mul_inv_rev]
  have hh := Fintype.sum_bijective _ (join_bij hc)
    (fun u => ZMod.stdAddChar ((a:ZMod (m*n))*(joinRes u)^7))
    (fun x : ZMod (m*n) => ZMod.stdAddChar ((a:ZMod (m*n))*x^7)) (fun _ => rfl)
  rw [← hh,Fintype.sum_prod_type]
  simp_rw [join_formula, ← Finset.mul_sum, ← Finset.sum_mul]
  push_cast
  ring

end A252487Research

end

section

namespace A252487Research
open scoped BigOperators
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Cardinality of each seventh-power fiber is at most seven. -/
theorem seventh_fiber_bound (b : K) :
    (Finset.univ.filter (fun x : K => x^7=b)).card ≤ 7 := by
  classical
  have he : Finset.univ.filter (fun x : K => x^7=b) =
      (Polynomial.nthRoots 7 b).toFinset := by
    ext x
    simp [Polynomial.mem_nthRoots (by decide : 0<7)]
  rw [he]
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 7 b)

/-- Absolute value of the nonprincipal multiplicative Gauss sum. -/
theorem gauss_norm_sq {χ : MulChar K ℂ} (hχ : χ≠1) {ψ : AddChar K ℂ}
    (hψ : ψ.IsPrimitive) : ‖gaussSum χ ψ‖^2 = Fintype.card K := by
  apply Complex.ofReal_inj.mp
  rw [Complex.sq_norm, ← Complex.mul_conj]
  change gaussSum χ ψ * star (gaussSum χ ψ) = _
  rw [star_gaussSum_eq]
  exact_mod_cast gaussSum_mul_gaussSum_eq_card hχ hψ

def transform (ψ : AddChar K ℂ) (w : K → ℝ) (a : K) : ℂ :=
  ∑ x : K, (w x : ℂ)*ψ (a*x)

private theorem prod_transform (ψ : AddChar K ℂ) (w : K → ℝ) (a : K) :
    transform ψ w a * (starRingEnd ℂ) (transform ψ w a) =
    ∑ x : K, ∑ y : K, (w x * w y : ℝ) * ψ (a*(x-y)) := by
  simp only [transform,map_sum,map_mul,Complex.conj_ofReal,Finset.sum_mul,Finset.mul_sum,
    ← ψ.map_neg_eq_conj,Complex.ofReal_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [mul_sub, sub_eq_add_neg, ψ.map_add_eq_mul]
  ring

theorem finite_plancherel {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive) (w : K → ℝ) :
    ∑ a : K, ‖transform ψ w a‖^2 = Fintype.card K * ∑ x : K, w x^2 := by
  apply Complex.ofReal_inj.mp
  push_cast
  have hh (a : K) : ((‖transform ψ w a‖ : ℝ) : ℂ)^2 =
      ∑ x : K, ∑ y : K, (w x * w y : ℝ) * ψ (a*(x-y)) := by
    rw [← Complex.ofReal_pow,Complex.sq_norm,← Complex.mul_conj,prod_transform]
  simp_rw [hh]
  rw [Finset.sum_comm]
  calc
    _ = ∑ x : K, ∑ y : K, (w x*w y : ℝ) * ∑ a : K, ψ (a*(x-y)) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      simp_rw [AddChar.sum_mulShift _ hψ, sub_eq_zero]
      simp [mul_ite,Finset.mul_sum, pow_two,mul_comm]


def count7 (z : K) : ℕ := (Finset.univ.filter (fun x : K => x^7=z)).card

private theorem count7_sum {A : Type*} [AddCommMonoid A] (f : K → A) :
    ∑ z : K, count7 z • f z = ∑ x : K, f (x^7) := by
  classical
  calc
    _ = ∑ z : K, ∑ x ∈ Finset.univ.filter (fun x : K => x^7=z), f (x^7) := by
      apply Finset.sum_congr rfl
      intro z _
      rw [count7, ← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro x hx
      rw [(Finset.mem_filter.mp hx).2]
    _ = _ := Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

def weight7 (x : K) : ℝ := count7 x - 1

theorem weight7_energy : ∑ x : K, weight7 x ^ 2 ≤ 6 * ((Fintype.card K : ℝ)-1) := by
  classical
  have hzero : count7 (0 : K) = 1 := by
    have h : Finset.univ.filter (fun x : K => x^7=0) = {0} := by ext; simp
    rw [count7,h,Finset.card_singleton]
  have hcount : ∑ x : K, (count7 x : ℝ) = Fintype.card K := by
    simpa using (count7_sum (fun _ : K => (1 : ℝ)))
  calc
    _ ≤ ∑ x : K, (5*(count7 x : ℝ)+1-if x=0 then 6 else 0) := by
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : x=0
      · subst x; norm_num [weight7,hzero]
      · rw [if_neg hx,weight7]
        have hu : (count7 x : ℝ) ≤ 7 := by exact_mod_cast seventh_fiber_bound x
        have hn : (0 : ℝ) ≤ count7 x := by positivity
        nlinarith [mul_nonneg hn (sub_nonneg.mpr hu)]
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hcount]
      simp
      ring


def powSum (ψ : AddChar K ℂ) (a : K) : ℂ := ∑ x : K, ψ (a*x^7)

private theorem transform_weight {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive) (a : K) :
    transform ψ weight7 a = powSum ψ a - if a=0 then Fintype.card K else 0 := by
  simp only [transform, weight7, Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul,
    Finset.sum_sub_distrib]
  congr 1
  · simpa [nsmul_eq_mul,powSum] using count7_sum (fun x : K => ψ (a*x))
  · simpa only [mul_comm a] using AddChar.sum_mulShift a hψ

private theorem weight_bilinear {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive) :
    ∑ a : K, (weight7 a : ℂ)* transform ψ weight7 a =
      ((Fintype.card K : ℂ)-1)*powSum ψ 1 := by
  classical
  have hzero : count7 (0 : K) = 1 := by
    have h : Finset.univ.filter (fun x : K => x^7=0) = {0} := by ext; simp
    rw [count7,h,Finset.card_singleton]
  have h1 : ∑ a : K, powSum ψ a = Fintype.card K := by
    unfold powSum; rw [Finset.sum_comm]
    simp_rw [AddChar.sum_mulShift _ hψ]
    simp
  have h2 (x : K) (hx : x≠0) : powSum ψ (x^7) = powSum ψ 1 := by
    simp only [powSum,one_mul,← mul_pow]
    exact Fintype.sum_bijective _ (mulLeft_bijective₀ x hx) _ _ (fun _ => rfl)
  have h3 : ∑ x : K, powSum ψ (x^7) =
      (Fintype.card K : ℂ) + ((Fintype.card K : ℂ)-1)*powSum ψ 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
    have hz : powSum ψ ((0:K)^7) = Fintype.card K := by simp [powSum]
    rw [hz]
    congr 1
    change ∑ x ∈ Finset.univ.erase (0:K), powSum ψ (x^7) = _
    rw [Finset.sum_congr rfl (fun x hx => h2 x (Finset.mem_erase.mp hx).1),Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,nsmul_eq_mul,
      Nat.cast_sub (Fintype.card_pos_iff.mpr inferInstance),Nat.cast_one]
  calc
    _ = (∑ a : K, (count7 a : ℂ)*powSum ψ a) - ∑ a : K, powSum ψ a := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a _
      rw [transform_weight hψ]
      by_cases ha : a=0
      · subst a; simp [weight7,hzero]
      · simp [ha,weight7,sub_mul]
    _ = _ := by
      have hc := count7_sum (powSum ψ)
      simp only [nsmul_eq_mul] at hc
      rw [hc,h1,h3]
      ring

/-- An elementary prime-level Gauss bound from a centered bilinear sum and Plancherel.
Every fiber of the seventh-power map has at most seven elements. -/
theorem seventh_gauss_bound {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive) :
    ‖∑ x : K, ψ (x^7)‖ ≤ 6*Real.sqrt (Fintype.card K) := by
  classical
  let E := ∑ x : K, weight7 x ^ 2
  have he : 0≤E := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hsize : (1:ℝ)<Fintype.card K := by exact_mod_cast Fintype.one_lt_card
  have hnorm : ((Fintype.card K : ℝ)-1)*‖powSum ψ 1‖ ≤ Real.sqrt (Fintype.card K)*E := by
    calc
      _ = ‖((Fintype.card K : ℂ)-1)*powSum ψ 1‖ := by
        rw [norm_mul]
        have hc : ((Fintype.card K : ℂ)-1) = (((Fintype.card K : ℝ)-1 : ℝ) : ℂ) := by push_cast; rfl
        rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      _ ≤ ∑ a : K, ‖weight7 a‖ * ‖transform ψ weight7 a‖ := by
        rw [← weight_bilinear hψ]
        simpa only [norm_mul,Complex.norm_real] using
          (norm_sum_le (Finset.univ : Finset K) (fun a => (weight7 a : ℂ)*transform ψ weight7 a))
      _ ≤ Real.sqrt (∑ a : K, ‖weight7 a‖^2) *
            Real.sqrt (∑ a : K, ‖transform ψ weight7 a‖^2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = _ := by
        simp_rw [Real.norm_eq_abs,sq_abs]
        rw [finite_plancherel hψ,Real.sqrt_mul (by positivity : 0≤(Fintype.card K : ℝ))]
        change E.sqrt * ((Fintype.card K : ℝ).sqrt * E.sqrt) = _
        rw [← mul_assoc, mul_comm E.sqrt, mul_assoc, Real.mul_self_sqrt he]
  have hb : E ≤ 6*((Fintype.card K : ℝ)-1) := weight7_energy
  have h := hnorm.trans (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _))
  have hf : ‖powSum ψ 1‖ ≤ 6*Real.sqrt (Fintype.card K) := by
    apply (le_of_mul_le_mul_left (a := (Fintype.card K : ℝ)-1) _ (by linarith))
    convert h using 1 <;> ring
  simpa only [powSum,one_mul] using hf


/-- If the seventh-power map permutes the units, its complete sum vanishes. -/
theorem seventh_gauss_zero (hc : ¬7 ∣ Fintype.card K - 1) {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive) :
    ∑ x : K, ψ (x^7) = 0 := by
  have hcop : (Nat.card Kˣ).Coprime 7 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_units]
    exact ((Nat.prime_seven.coprime_iff_not_dvd).mpr hc).symm
  have hsur : Function.Surjective (fun x : K => x^7) := by
    intro x
    by_cases hx : x=0
    · exact ⟨0,by simp [hx]⟩
    obtain ⟨u,hu⟩ := hcop.pow_left_bijective.surjective (Units.mk0 x hx)
    exact ⟨u,by simpa using congrArg Units.val hu⟩
  have hb := (Finite.surjective_iff_bijective.mp hsur)
  calc
    _ = ∑ x : K, ψ x := Fintype.sum_bijective _ hb _ _ (fun _ => rfl)
    _ = 0 := by simpa using AddChar.sum_mulShift (1:K) hψ

end A252487Research

end

section

namespace A252487Research

private theorem seventh_shift {R : Type*} [CommRing R] {h : R}
    (hh : 7*h^2 = 0) (h7 : h^7 = 0) (x : R) :
    (x+h)^7 = x^7 + 7*h*x^6 := by
  linear_combination
    (3*x^5+5*x^4*h+5*x^3*h^2+3*x^2*h^3+x*h^4)*hh + h7

private theorem slope_shift {R : Type*} [CommRing R] {h : R}
    (hh : 7*h^2 = 0) (x : R) :
    7*h*(x+h)^6 = 7*h*x^6 := by
  linear_combination
    (6*x^5+15*x^4*h+20*x^3*h^2+15*x^2*h^3+6*x*h^4+h^5)*hh

/-- Stationary-phase cancellation away from the zero derivative for a nilpotent shift. -/
theorem seventh_stationary_sum {n : ℕ} [NeZero n] (ψ : AddChar (ZMod n) ℂ)
    (hp : ψ.IsPrimitive) (h : ZMod n) (hh : 7*h^2 = 0) (h7 : h^7 = 0) :
    ∑ x : ZMod n, (if 7*h*x^6 ≠ 0 then ψ (x^7) else 0) = 0 := by
  classical
  let g (x : ZMod n) : ℂ := ψ (x^7) / (ψ (7*h*x^6)-1)
  have step (x : ZMod n) : g (x+h) - g x = if 7*h*x^6 ≠ 0 then ψ (x^7) else 0 := by
    dsimp only [g]
    rw [slope_shift hh, seventh_shift hh h7, ψ.map_add_eq_mul]
    split_ifs with hc
    · have hn : ψ (7*h*x^6)-1 ≠ 0 := sub_ne_zero.mpr fun he => hc ((hp.zmod_char_eq_one_iff n _).mp he)
      field_simp
    · simp_all
  simp_rw [← step, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (Fintype.sum_equiv (Equiv.addRight h) _ _ (by intro x; rfl))

private theorem sum_on_multiples {p q : ℕ} [NeZero q] (ψ : AddChar (ZMod q) ℂ)
    (hp : ψ.IsPrimitive) (h : ZMod q) (hh : 7*h^2=0) (h7 : h^7=0)
    (hc : ∀ x : ZMod q, 7*h*x^6=0 ↔ p ∣ x.val) :
    ∑ x : ZMod q, ψ (x^7) = ∑ x : ZMod q, if p ∣ x.val then ψ (x^7) else 0 := by
  classical
  have hs := seventh_stationary_sum ψ hp h hh h7
  calc
    _ = (∑ x : ZMod q, if 7*h*x^6 ≠ 0 then ψ (x^7) else 0) +
        ∑ x : ZMod q, (if p ∣ x.val then ψ (x^7) else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hd : p ∣ x.val <;> simp [hc,hd]
    _ = _ := by rw [hs,zero_add]

/-- At a prime other than seven, only multiples of p contribute at level j+2. -/
theorem seventh_sum_prime_pow {p : ℕ} (hprime : p.Prime) (hneq : p ≠ 7) (j : ℕ)
    [NeZero (p^(j+2))] (ψ : AddChar (ZMod (p^(j+2))) ℂ) (hψ : ψ.IsPrimitive) :
    ∑ x : ZMod (p^(j+2)), ψ (x^7) =
      ∑ x : ZMod (p^(j+2)), if p ∣ x.val then ψ (x^7) else 0 := by
  let h : ZMod (p^(j+2)) := ↑(p^(j+1))
  have hpow (b : ℕ) (hb : j+2 ≤ (j+1)*b) : h^b=0 := by
    dsimp [h]
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, ← pow_mul]
    exact pow_dvd_pow p hb
  apply sum_on_multiples ψ hψ h (by rw [hpow 2 (by omega),mul_zero]) (hpow 7 (by omega))
  intro x
  have val : 7*h*x^6 = (((p^(j+1)*(7*x.val^6) : ℕ)) : ZMod (p^(j+2))) := by
    dsimp [h]
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  rw [val,ZMod.natCast_eq_zero_iff]
  generalize x.val = v
  rw [show p^(j+2)=p^(j+1)*p by rw [pow_succ],
      Nat.mul_dvd_mul_iff_left (pow_pos hprime.pos _),hprime.dvd_mul]
  constructor
  · rintro (hd|hd)
    · exact ((Nat.dvd_prime Nat.prime_seven).mp hd |>.elim hprime.ne_one hneq).elim
    · exact hprime.dvd_of_dvd_pow hd
  · exact fun hd => Or.inr (dvd_pow hd (by decide : 6≠0))

/-- The exceptional prime seven has cancellation beginning at level three. -/
theorem seventh_sum_seven_pow (j : ℕ) (ψ : AddChar (ZMod (7^(j+3))) ℂ) (hψ : ψ.IsPrimitive) :
    ∑ x : ZMod (7^(j+3)), ψ (x^7) =
      ∑ x : ZMod (7^(j+3)), if 7 ∣ x.val then ψ (x^7) else 0 := by
  let h : ZMod (7^(j+3)) := ↑(7^(j+1) : ℕ)
  have hh : 7*h^2 = ((7^(1+(j+1)*2) : ℕ) : ZMod (7^(j+3))) := by
    dsimp [h]; push_cast; rw [pow_add (7 : ZMod (7^(j+3))) 1 ((j+1)*2),pow_mul,pow_one]
  have h7 : h^7 = ((7^((j+1)*7) : ℕ) : ZMod (7^(j+3))) := by
    dsimp [h]; push_cast; rw [pow_mul]
  apply sum_on_multiples ψ hψ h
    ((hh.trans <| (ZMod.natCast_eq_zero_iff ..).mpr (pow_dvd_pow 7 (by omega))))
    ((h7.trans <| (ZMod.natCast_eq_zero_iff ..).mpr (pow_dvd_pow 7 (by omega))))
  intro x
  have val : 7*h*x^6 = (((7^(j+2)*x.val^6 : ℕ)) : ZMod (7^(j+3))) := by
    dsimp [h]; push_cast; rw [ZMod.natCast_zmod_val,pow_succ (7 : ZMod (7^(j+3))) (j+1)]; ring
  rw [val,ZMod.natCast_eq_zero_iff]
  generalize x.val = v
  rw [show 7^(j+3)=7^(j+2)*7 by rw [pow_succ],
    Nat.mul_dvd_mul_iff_left (by positivity)]
  exact ⟨Nat.prime_seven.dvd_of_dvd_pow,fun hd => dvd_pow hd (by decide : 6≠0)⟩


private theorem sum_multiples_as_range {p q m : ℕ} [NeZero q] (hp : 0 < p) (hq : q=p*m)
    (f : ZMod q → ℂ) :
    (∑ x : ZMod q, if p ∣ x.val then f x else 0) =
      ∑ y ∈ Finset.range m, f (↑(p*y)) := by
  classical
  rw [← Finset.sum_filter]
  have ht (y : ℕ) (hy : y ∈ Finset.range m) : p*y < q := by
    rw [hq]
    exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hy) hp
  have hv (x : ZMod q) (hx : x ∈ Finset.univ.filter (fun z : ZMod q => p ∣ z.val)) :
      ↑(p*(x.val/p)) = x := by
    rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hx).2, ZMod.natCast_zmod_val]
  apply Finset.sum_nbij' (fun x : ZMod q => x.val/p) (fun y : ℕ => (↑(p*y) : ZMod q))
  · intro x hx
    apply Finset.mem_range.mpr
    exact (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [← hq, Nat.mul_comm m p] using x.val_lt)
  · intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [ZMod.val_natCast_of_lt (ht y hy)]; exact dvd_mul_right p y⟩
  · exact hv
  · intro y hy
    rw [ZMod.val_natCast_of_lt (ht y hy), Nat.mul_div_cancel_left y hp]
  · intro x hx
    rw [hv x hx]

/-- Once the unit contribution cancels, levels at most seven have a constant nonunit sum. -/
theorem seventh_small_level {p t : ℕ} (hp : 0<p) (ht : t+1≤7) [NeZero (p^(t+1))]
    (ψ : AddChar (ZMod (p^(t+1))) ℂ)
    (hs : ∑ x : ZMod (p^(t+1)), ψ (x^7) =
      ∑ x : ZMod (p^(t+1)), if p ∣ x.val then ψ (x^7) else 0) :
    ∑ x : ZMod (p^(t+1)), ψ (x^7) = (p^t : ℕ) := by
  rw [hs,sum_multiples_as_range hp (pow_succ' p t)]
  have h (y : ℕ) : (↑(p*y) : ZMod (p^(t+1)))^7=0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, mul_pow]
    exact dvd_mul_of_dvd_left (pow_dvd_pow p ht) _
  simp_rw [h]
  simp

private theorem sum_period_blocks {f : ℕ → ℂ} {d : ℕ} (hp : ∀ y, f (d+y) = f y) (k : ℕ) :
    ∑ y ∈ Finset.range (d*k), f y = k * ∑ y ∈ Finset.range d, f y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm (d*k) d, Finset.sum_range_add]
    simp only [hp,ih,Nat.cast_succ]
    ring

/-- The large-level recurrence as an unnormalized sum. The lower-level character is
evaluated using its natural representatives. -/
theorem seventh_large_level {p : ℕ} (hp : 0<p) (j : ℕ) [NeZero (p^(j+7))]
    (ψ : AddChar (ZMod (p^(j+7))) ℂ)
    (hs : ∑ x : ZMod (p^(j+7)), ψ (x^7) =
      ∑ x : ZMod (p^(j+7)), if p ∣ x.val then ψ (x^7) else 0) :
    ∑ x : ZMod (p^(j+7)), ψ (x^7) =
       (p^6 : ℕ) * ∑ y ∈ Finset.range (p^j), ψ ((↑(p*y))^7) := by
  rw [hs,sum_multiples_as_range hp (pow_succ' p (j+6)),pow_add p j 6]
  apply sum_period_blocks
  intro y
  apply congrArg ψ
  rw [← Nat.cast_pow,← Nat.cast_pow,ZMod.natCast_eq_natCast_iff]
  have h : p^j+y ≡ y [MOD p^j] := by simp [Nat.ModEq]
  have hmm := (h.pow 7).mul_left' (p^7)
  simpa [mul_pow, pow_add, Nat.mul_comm] using hmm

end A252487Research

end

section

namespace A252487Research
open scoped BigOperators Real

def nearZero {q : ℕ} (x : ZMod q) : ℕ := min x.val (q-x.val)

private theorem nearZero_bounds {q : ℕ} [NeZero q] (x : ZMod q) : 2*nearZero x ≤ q := by
  have := x.val_lt
  dsimp [nearZero]
  omega

private theorem cos_signed {q : ℕ} [NeZero q] (x : ZMod q) :
    (ZMod.stdAddChar x).re = Real.cos (2*Real.pi*nearZero x/q) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  have hr : 2*(Real.pi : ℂ)*Complex.I*(x.val : ℂ)/q =
      ((2*Real.pi*x.val/q : ℝ) : ℂ)*Complex.I := by push_cast; ring
  rw [hr,Complex.exp_re]
  simp only [Complex.mul_I_re,Complex.ofReal_im,neg_zero,Real.exp_zero,Complex.mul_I_im,Complex.ofReal_re,one_mul]
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  dsimp [nearZero]
  by_cases h : x.val ≤ q-x.val
  · rw [min_eq_left h]
  · rw [min_eq_right (by omega : q-x.val≤x.val),Nat.cast_sub (Nat.le_of_lt x.val_lt)]
    rw [show 2*Real.pi*((q:ℝ)-x.val)/q = -(2*Real.pi*x.val/q)+2*Real.pi by field_simp;ring,
      Real.cos_add_two_pi,Real.cos_neg]

private theorem cos_chords {q : ℕ} [NeZero q] (x : ZMod q) :
    let d := nearZero x
    (q:ℝ)^2 * (ZMod.stdAddChar x).re ≤ q^2 - 2*((2*d:ℕ):ℝ)^2 ∧
    (q:ℝ)^2 * (-(ZMod.stdAddChar x).re) ≤ q^2 - 2*((q-2*d:ℕ):ℝ)^2 := by
  dsimp only
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hd : (0:ℝ)≤nearZero x := by positivity
  have hd' : 2*(nearZero x : ℝ) ≤ q := by exact_mod_cast nearZero_bounds x
  let u := 2*Real.pi*nearZero x/q
  have hu₀ : 0≤u := by dsimp [u]; positivity
  have huπ : u≤Real.pi := (div_le_iff₀ hq).mpr (by nlinarith [mul_le_mul_of_nonneg_left hd' Real.pi_pos.le])
  have hc := Real.cos_le_one_sub_mul_cos_sq (x:=u) (by rw [abs_of_nonneg hu₀]; exact huπ)
  have hc' := Real.cos_le_one_sub_mul_cos_sq (x:=Real.pi-u)
    (by rw [abs_of_nonneg (by linarith : 0≤Real.pi-u)]; linarith)
  rw [Real.cos_pi_sub] at hc'
  rw [cos_signed]; change _ * Real.cos u ≤ _ ∧ _ * (-Real.cos u) ≤ _
  push_cast
  rw [Nat.cast_sub (nearZero_bounds x)]
  push_cast
  constructor
  · have := mul_le_mul_of_nonneg_left hc (sq_nonneg (q:ℝ))
    apply this.trans_eq
    dsimp [u]; field_simp
  · have := mul_le_mul_of_nonneg_left hc' (sq_nonneg (q:ℝ))
    apply this.trans_eq
    dsimp [u]; field_simp

/-- Integer checks used by the two chord bounds. -/
def chordTable (q : ℕ) [NeZero q] (a : ZMod q) : Prop :=
    q^3 ≤ 22* ∑ x : ZMod q, (2*nearZero (a*x^7))^2 ∧
    q^3 ≤ 22* ∑ x : ZMod q, (q-2*nearZero (a*x^7))^2

instance (q : ℕ) [NeZero q] (a : ZMod q) : Decidable (chordTable q a) := by
  unfold chordTable
  infer_instance

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem table29 : ∀ a : ZMod 29, a.val.Coprime 29 → chordTable 29 a := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem table49 : ∀ a : ZMod 49, a.val.Coprime 49 → chordTable 49 a := by decide

private theorem std_sum_real {q : ℕ} [NeZero q] (a : ZMod q) :
    (starRingEnd ℂ) (∑ x : ZMod q, ZMod.stdAddChar (a*x^7)) =
      ∑ x : ZMod q, ZMod.stdAddChar (a*x^7) := by
  rw [map_sum]
  simp_rw [← AddChar.map_neg_eq_conj]
  convert Fintype.sum_bijective _ (Equiv.neg (ZMod q)).bijective
    (fun x : ZMod q => ZMod.stdAddChar (-(a*x^7))) (fun x : ZMod q => ZMod.stdAddChar (a*x^7)) ?_ using 1
  intro x
  congr 1
  change -(a*x^7)=a*(-x)^7
  ring

theorem chord_complete_sum {q : ℕ} [NeZero q] (a : ZMod q) (h : chordTable q a) :
    ‖∑ x : ZMod q, ZMod.stdAddChar (a*x^7)‖ ≤ 10/11*(q:ℝ) := by
  let z := ∑ x : ZMod q, ZMod.stdAddChar (a*x^7)
  have hz : (starRingEnd ℂ) z = z := std_sum_real a
  have him := congrArg Complex.im hz
  simp at him
  have habs : ‖z‖ = |z.re| := by
    have hr : z = (z.re : ℂ) := Complex.ext rfl (by simp only [Complex.ofReal_im]; linarith)
    calc
      _ = ‖(z.re : ℂ)‖ := congrArg _ hr
      _ = _ := by simp
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hre : z.re = ∑ x : ZMod q, (ZMod.stdAddChar (a*x^7)).re := by simp [z,Complex.re_sum]
  have h₁ := Finset.sum_le_sum (s:=Finset.univ) (fun (x : ZMod q) _ => (cos_chords (a*x^7)).1)
  have h₂ := Finset.sum_le_sum (s:=Finset.univ) (fun (x : ZMod q) _ => (cos_chords (a*x^7)).2)
  simp only [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    ZMod.card,nsmul_eq_mul,Finset.sum_neg_distrib,← hre] at h₁ h₂
  obtain ⟨hn,hp⟩ := h
  have hn' : (q:ℝ)^3 ≤ 22*∑ x : ZMod q, ((2*nearZero (a*x^7):ℕ):ℝ)^2 := by exact_mod_cast hn
  have hp' : (q:ℝ)^3 ≤ 22*∑ x : ZMod q, ((q-2*nearZero (a*x^7):ℕ):ℝ)^2 := by exact_mod_cast hp
  change ‖z‖ ≤ _
  rw [habs,abs_le]
  constructor
  · apply (le_of_mul_le_mul_left (a:=(q:ℝ)^2) _ (by positivity))
    linarith only [h₂,hp']
  · apply (le_of_mul_le_mul_left (a:=(q:ℝ)^2) _ (by positivity))
    linarith only [h₁,hn']



private theorem sharp_cos {t : ℝ} (ht : 0≤t) (ht' : t≤1) :
    Real.cos (π*t) ≤ 1-2*(3*t/2-(3*t/2)^3/6)^2 := by
  have hg := Real.sin_ge_sub_cube (x := 3*t/2) (by positivity)
  have hm : Real.sin (3*t/2) ≤ Real.sin (π*t/2) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [Real.pi_pos])
      (by nlinarith [mul_le_mul_of_nonneg_left ht' Real.pi_pos.le])
      (by nlinarith [mul_le_mul_of_nonneg_right Real.pi_gt_three.le ht])
  have hpos : 0≤3*t/2-(3*t/2)^3/6 := by
    have ht2 := mul_le_mul_of_nonneg_left ht' ht
    have ht3 := mul_le_mul_of_nonneg_left ht' (sq_nonneg t)
    nlinarith
  have hh := pow_le_pow_left₀ hpos (hg.trans hm) 2
  rw [Real.sin_sq_eq_half_sub,show 2*(π*t/2)=π*t by ring] at hh
  linarith

def ChordDen (q : ℕ) := 48*q^3
def ChordNum (q v : ℕ) := 3*v*(24*q^2-9*v^2)

private theorem sharp_discrete {q v : ℕ} (hq : 0<q) (hv : v≤q) :
    (ChordDen q : ℝ)^2 * Real.cos (π*(v/q : ℝ)) ≤
      (ChordDen q : ℝ)^2 - 2*(ChordNum q v : ℝ)^2 := by
  have hqr : (0:ℝ)<q := by exact_mod_cast hq
  have hvr : (v:ℝ)≤q := by exact_mod_cast hv
  have ht := sharp_cos (t:=(v:ℝ)/q) (by positivity) ((div_le_one hqr).mpr hvr)
  have hd : 9*v^2 ≤ 24*q^2 := by
    have := Nat.pow_le_pow_left hv 2
    omega
  apply (mul_le_mul_of_nonneg_left ht (sq_nonneg (ChordDen q : ℝ))).trans_eq
  simp only [ChordDen,ChordNum,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hd,Nat.cast_ofNat]
  field_simp
  ring

private theorem sharp_point {q : ℕ} [NeZero q] (x : ZMod q) :
    let v := 2*nearZero x
    (ChordDen q : ℝ)^2 * (ZMod.stdAddChar x).re ≤
        (ChordDen q : ℝ)^2 - 2*(ChordNum q v : ℝ)^2 ∧
    (ChordDen q : ℝ)^2 * (-(ZMod.stdAddChar x).re) ≤
        (ChordDen q : ℝ)^2 - 2*(ChordNum q (q-v) : ℝ)^2 := by
  dsimp only
  rw [cos_signed]
  have hv := nearZero_bounds x
  have hq := NeZero.pos q
  have he : 2*π*(nearZero x:ℝ)/q = π*((↑(2*nearZero x : ℕ):ℝ)/q) := by push_cast;ring
  rw [he]
  refine ⟨sharp_discrete hq hv,?_⟩
  have he' : π*((↑(q-2*nearZero x : ℕ):ℝ)/q) = π-π*((↑(2*nearZero x : ℕ):ℝ)/q) := by
    rw [Nat.cast_sub hv]
    field_simp
  simpa only [he',Real.cos_pi_sub] using sharp_discrete hq (Nat.sub_le q (2*nearZero x))

def sharpTable (q : ℕ) [NeZero q] (a : ZMod q) (k m : ℕ) : Prop :=
    (m-k)*q*(ChordDen q)^2 ≤ (2*m) * ∑ x : ZMod q, (ChordNum q (2*nearZero (a*x^7)))^2 ∧
    (m-k)*q*(ChordDen q)^2 ≤ (2*m) * ∑ x : ZMod q, (ChordNum q (q-2*nearZero (a*x^7)))^2

instance (q : ℕ) [NeZero q] (a : ZMod q) (k m : ℕ) : Decidable (sharpTable q a k m) := by
  unfold sharpTable
  infer_instance


theorem sharp_complete_sum {q : ℕ} [NeZero q] (a : ZMod q) {k m : ℕ} (hk : k ≤ m)
    (h : sharpTable q a k m) : (m:ℝ)*‖∑ x : ZMod q, ZMod.stdAddChar (a*x^7)‖ ≤ k*q := by
  let z := ∑ x : ZMod q, ZMod.stdAddChar (a*x^7)
  have him := congrArg Complex.im (std_sum_real a)
  change (starRingEnd ℂ z).im = z.im at him
  simp at him
  have hr : z = (z.re : ℂ) := Complex.ext rfl (by simp only [Complex.ofReal_im]; linarith)
  have habs : ‖z‖ = |z.re| := by
    calc
      _ = ‖(z.re : ℂ)‖ := congrArg _ hr
      _ = _ := by simp
  have hre : z.re = ∑ x : ZMod q, (ZMod.stdAddChar (a*x^7)).re := by simp [z,Complex.re_sum]
  have h₁ := Finset.sum_le_sum (s:=Finset.univ) (fun (x : ZMod q) _ => (sharp_point (a*x^7)).1)
  have h₂ := Finset.sum_le_sum (s:=Finset.univ) (fun (x : ZMod q) _ => (sharp_point (a*x^7)).2)
  simp only [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    ZMod.card,nsmul_eq_mul,Finset.sum_neg_distrib,← hre] at h₁ h₂
  obtain ⟨hn,hp⟩ := h
  have hn' : (↑(m-k):ℝ)*q*(ChordDen q:ℝ)^2 ≤ (2*m)*
      ∑ x : ZMod q, (ChordNum q (2*nearZero (a*x^7)) : ℝ)^2 := by exact_mod_cast hn
  have hp' : (↑(m-k):ℝ)*q*(ChordDen q:ℝ)^2 ≤ (2*m)*
      ∑ x : ZMod q, (ChordNum q (q-2*nearZero (a*x^7)) : ℝ)^2 := by exact_mod_cast hp
  rw [Nat.cast_sub hk] at hn' hp'
  have hm : (0:ℝ) ≤ m := by positivity
  have hq : 0<q := NeZero.pos q
  have hd : 0<(ChordDen q : ℝ)^2 := by unfold ChordDen; positivity
  change _*‖z‖ ≤ _
  rw [habs,← abs_of_nonneg hm,← abs_mul,abs_le]
  constructor
  · apply (le_of_mul_le_mul_left (a:=(ChordDen q:ℝ)^2) _ hd)
    linarith only [mul_le_mul_of_nonneg_left h₂ hm,hp']
  · apply (le_of_mul_le_mul_left (a:=(ChordDen q:ℝ)^2) _ hd)
    linarith only [mul_le_mul_of_nonneg_left h₁ hm,hn']

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem sharp_table_29 : ∀ a : ZMod 29, a.val.Coprime 29 → sharpTable 29 a 13 16 := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem sharp_table_43 : ∀ a : ZMod 43, a.val.Coprime 43 → sharpTable 43 a 13 16 := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem sharp_table_49 : ∀ a : ZMod 49, a.val.Coprime 49 → sharpTable 49 a 13 16 := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem sharp_table_71 : ∀ a : ZMod 71, a.val.Coprime 71 → sharpTable 71 a 1 2 := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem sharp_table_113 : ∀ a : ZMod 113, a.val.Coprime 113 → sharpTable 113 a 1 2 := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem sharp_table_127 : ∀ a : ZMod 127, a.val.Coprime 127 → sharpTable 127 a 1 2 := by decide

end A252487Research

end

section

namespace A252487Research

private theorem local_nonunits {p t a : ℕ} (hp : p.Prime) (ht : 2≤t) (ht7 : p=7 → 3≤t)
    [NeZero (p^t)] (hc : a.Coprime (p^t)) :
    let ψ := ZMod.stdAddChar.mulShift (a : ZMod (p^t))
    ∑ x, ψ (x^7) = ∑ x : ZMod (p^t), if p ∣ x.val then ψ (x^7) else 0 := by
  by_cases he : p=7
  · subst p
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (ht7 rfl)
    have hj' : t = j+3 := by omega
    clear hj
    subst t
    exact seventh_sum_seven_pow _ _ (shifted_primitive hc)
  · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le ht
    have hj' : t = j+2 := by omega
    clear hj
    subst t
    exact seventh_sum_prime_pow hp he _ _ (shifted_primitive hc)

theorem seventhB_small_level {p t a : ℕ} (hp : p.Prime) (ht : 2≤t) (ht' : t≤7)
    (ht7 : p=7 → 3≤t) (hc : a.Coprime (p^t)) : seventhB (p^t) a = (p:ℂ)⁻¹ := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (by omega : 1≤t)
  have hj' : t=j+1 := by omega
  clear hj
  subst t
  have hs := seventh_small_level hp.pos ht'
      (ZMod.stdAddChar.mulShift (a:ZMod (p^(j+1)))) (local_nonunits hp ht ht7 hc)
  rw [seventhB_eq]
  simp only [AddChar.mulShift_apply] at hs
  rw [hs]
  push_cast
  rw [pow_succ]
  field_simp [show (p:ℂ)≠0 by exact_mod_cast hp.ne_zero]

theorem seventhB_raise {p a : ℕ} (hp : p.Prime) (j : ℕ) (hc : a.Coprime (p^(j+7))) :
    seventhB (p^(j+7)) a = (p:ℂ)⁻¹*seventhB (p^j) a := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hs := seventh_large_level hp.pos j (ZMod.stdAddChar.mulShift (a:ZMod (p^(j+7))))
    (local_nonunits hp (by omega) (by omega) hc)
  simp only [AddChar.mulShift_apply] at hs
  rw [seventhB_eq,hs,seventhB]
  have hred (y : ℕ) : ZMod.stdAddChar ((a:ZMod (p^(j+7)))*(↑(p*y):ZMod (p^(j+7)))^7) =
      Complex.exp (2*(Real.pi:ℂ)*Complex.I*(a*y^7:ℕ)/↑(p^j:ℕ)) := by
    rw [← Nat.cast_pow, ← Nat.cast_mul,ZMod.stdAddChar_apply,ZMod.toCircle_natCast]
    congr 1
    push_cast
    rw [pow_add]
    field_simp [show (p:ℂ)≠0 by exact_mod_cast hp.ne_zero]
  simp_rw [hred]
  push_cast
  rw [pow_add]
  field_simp [show (p:ℂ)≠0 by exact_mod_cast hp.ne_zero]
  <;> ring

theorem seventhB_prime {p a : ℕ} (hp : p.Prime) (hc : a.Coprime p) :
    ‖seventhB p a‖ ≤ 6*Real.sqrt p/p := by
  letI : Fact p.Prime := ⟨hp⟩
  have he := seventh_gauss_bound (shifted_primitive hc)
  rw [seventhB_eq,norm_mul,norm_inv]
  simp only [AddChar.mulShift_apply,ZMod.card] at he
  rw [Complex.norm_natCast]
  simpa [div_eq_inv_mul] using mul_le_mul_of_nonneg_left he (inv_nonneg.mpr (Nat.cast_nonneg _))

theorem seventhB_prime_zero {p a : ℕ} (hp : p.Prime) (hc : a.Coprime p)
    (hd : ¬7∣(p-1)) : seventhB p a = 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  have he := seventh_gauss_zero (K:=ZMod p) (by simpa using hd) (shifted_primitive hc)
  rw [seventhB_eq]
  simp only [AddChar.mulShift_apply] at he
  rw [he,mul_zero]

end A252487Research

end

section

namespace A252487Research

def primeLoss (p : ℕ) := if p=7 then 12 else if p=29 then 7 else if p=43 then 11 else 1
def localLoss (n : ℕ) : ℕ :=
  (if 7 ∣ n then 12 else 1)*(if 29 ∣ n then 7 else 1)*(if 43 ∣ n then 11 else 1)

private theorem primeLoss_pos (p : ℕ) : 1≤primeLoss p := by unfold primeLoss; split_ifs <;> decide
private theorem localLoss_bound (q : ℕ) : localLoss q≤1024 := by unfold localLoss; split_ifs <;> decide

private theorem loss_coprime_factor {p m n : ℕ} (hp : p.Prime) (hc : m.Coprime n) (v : ℕ) :
    (if p ∣ m*n then v else 1) = (if p∣m then v else 1)*(if p∣n then v else 1) := by
  simp only [hp.dvd_mul]
  have hn : ¬ (p∣m ∧ p∣n) := by
    rintro ⟨hm,hn⟩
    have hd := Nat.dvd_gcd hm hn
    rw [show m.gcd n=1 from hc] at hd
    exact hp.not_dvd_one hd
  split_ifs <;> simp_all

private theorem loss_coprime {m n : ℕ} (h : m.Coprime n) : localLoss (m*n)=localLoss m*localLoss n := by
  unfold localLoss
  rw [loss_coprime_factor Nat.prime_seven h,loss_coprime_factor (by decide : Nat.Prime 29) h,
    loss_coprime_factor (by decide : Nat.Prime 43) h]
  ring

private theorem loss_power {p t : ℕ} (hp : p.Prime) (ht : 0<t) : localLoss (p^t)=primeLoss p := by
  have h (r : ℕ) (hr : r.Prime) : r ∣ p^t ↔ p=r := by
    have hh : r∣p^t ↔ r∣p := ⟨hr.dvd_of_dvd_pow,fun hd => dvd_pow hd ht.ne'⟩
    rw [hh,Nat.dvd_prime hp]
    simp [hr.ne_one,eq_comm]
  unfold localLoss primeLoss
  simp only [h 7 Nat.prime_seven,h 29 (by decide),h 43 (by decide)]
  split_ifs <;> simp_all <;> omega

private theorem bound_from_table {q k m a : ℕ} [NeZero q] (h : a.Coprime q) (hk : k ≤ m) (hm : 0 < m)
    (ht : ∀ b : ZMod q, b.val.Coprime q → sharpTable q b k m) :
    ‖seventhB q a‖ ≤ (k:ℝ)/m := by
  have hv : (a : ZMod q).val.Coprime q := by
    rw [← ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val]
    exact (ZMod.isUnit_iff_coprime ..).mpr h
  have hh := sharp_complete_sum (a : ZMod q) hk (ht _ hv)
  rw [seventhB_eq,norm_mul,norm_inv,Complex.norm_natCast]
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  field_simp
  nlinarith only [hh]

private theorem large_prime_est {p : ℕ} (hp : 151 ≤ p) (z : ℝ) (hz : 0≤z)
    (hb : z ≤ 6*Real.sqrt p/p) :
    z ≤ 13/16 ∧ (p:ℝ)*z^7 ≤ 1 := by
  have hpr : (151:ℝ)≤p := by exact_mod_cast hp
  have hp' : (0:ℝ)<p := by linarith
  have hs := Real.sq_sqrt hp'.le
  have hsp := Real.sqrt_nonneg (p:ℝ)
  have hz' := (le_div_iff₀ hp').mp hb
  have hu₁ : z*Real.sqrt p ≤ 6 := by
    have hpS : (0:ℝ)<Real.sqrt p := Real.sqrt_pos.mpr hp'
    apply (le_of_mul_le_mul_right (a:=Real.sqrt p) _ hpS)
    rw [mul_assoc,← sq,hs]
    exact hz'
  have hzz : (p:ℝ)*z^2 ≤ 36 := by
    have h2 := pow_le_pow_left₀ (mul_nonneg hz hsp) hu₁ 2
    simpa [mul_pow,hs,mul_comm,show (6:ℝ)^2=36 by norm_num] using h2
  have h151 : (151:ℝ)^5≤(p:ℝ)^5 := pow_le_pow_left₀ (by norm_num) hpr 5
  constructor
  · by_contra! bad
    have hb2 := pow_lt_pow_left₀ bad (by norm_num : (0:ℝ) ≤ 13/16) (by decide : 2≠0)
    nlinarith [mul_nonneg (sub_nonneg.mpr hpr) (sq_nonneg z)]
  · have h7 := pow_le_pow_left₀ (mul_nonneg hp'.le (sq_nonneg z)) hzz 7
    have hv : ((p:ℝ)*z^7)^2*p^5 ≤ p^5 := by
      calc
        _ = ((p:ℝ)*z^2)^7 := by ring
        _ ≤ 36^7 := h7
        _ ≤ (151:ℝ)^5 := by norm_num
        _ ≤ _ := h151
    have h2 : ((p:ℝ)*z^7)^2 ≤ 1 := by
      apply le_of_mul_le_mul_right (a:=(p:ℝ)^5) _ (by positivity)
      simpa using hv
    nlinarith [sq_nonneg ((p:ℝ)*z^7-1)]

private theorem prime_level_est {p a : ℕ} (hp : p.Prime) (hc : a.Coprime p) :
    ‖seventhB p a‖ ≤ 13/16 ∧ (p:ℝ)*‖seventhB p a‖^7 ≤ primeLoss p := by
  by_cases hd : 7 ∣ p-1
  swap
  · rw [seventhB_prime_zero hp hc hd]
    simp
    norm_num
  by_cases hl : 151≤p
  · obtain ⟨h₁,h₂⟩ := large_prime_est hl _ (norm_nonneg _) (seventhB_prime hp hc)
    exact ⟨h₁,h₂.trans (by exact_mod_cast primeLoss_pos p)⟩
  have key : ∀ x : Fin 151, x.val.Prime → 7∣x.val-1 →
      x.val=29 ∨ x.val=43 ∨ x.val=71 ∨ x.val=113 ∨ x.val=127 := by decide
  rcases key ⟨p,by omega⟩ hp hd with (h|h|h|h|h)
  all_goals change p=_ at h; subst p
  all_goals first
    | have hq := bound_from_table hc (by decide) (by decide) sharp_table_29
    | have hq := bound_from_table hc (by decide) (by decide) sharp_table_43
    | have hq := bound_from_table hc (by decide) (by decide) sharp_table_71
    | have hq := bound_from_table hc (by decide) (by decide) sharp_table_113
    | have hq := bound_from_table hc (by decide) (by decide) sharp_table_127
  all_goals constructor
  all_goals first
    | exact hq.trans (by norm_num)
    | apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hq 7) (by positivity)).trans
      norm_num [primeLoss]
private theorem prime_power_est {p : ℕ} (hp : p.Prime) (t : ℕ) (ht : 0<t) (a : ℕ)
    (hc : a.Coprime (p^t)) : ‖seventhB (p^t) a‖ ≤ 13/16 ∧
      (p^t : ℕ)*‖seventhB (p^t) a‖^7 ≤ (primeLoss p : ℝ) := by
  induction t using Nat.strong_induction_on generalizing a with
  | h t ih =>
    have hpr : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hpP : (0:ℝ)<p := by linarith
    by_cases h1 : t=1
    · subst t; simpa using prime_level_est hp (by simpa using hc)
    by_cases h7 : t≤7
    · by_cases ex : p=7 ∧ t=2
      · obtain ⟨rfl,rfl⟩ := ex
        change ‖seventhB 49 a‖ ≤ 13/16 ∧ 49*‖seventhB 49 a‖^7 ≤ (primeLoss 7 : ℝ)
        have hh := bound_from_table (q:=49) hc (by decide) (by decide) sharp_table_49
        refine ⟨hh,?_⟩
        apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hh 7) (by norm_num : (0:ℝ)≤49)).trans
        norm_num [primeLoss]
      have hh := seventhB_small_level hp (by omega : 2≤t) h7 (by intro he;omega) hc
      rw [hh,norm_inv,Complex.norm_natCast]
      constructor
      · rw [inv_eq_one_div,div_le_iff₀ hpP]
        linarith
      · have hlt : (p:ℝ)^t ≤ (p:ℝ)^7 := pow_le_pow_right₀ (by linarith) h7
        rw [Nat.cast_pow,inv_pow,← div_eq_mul_inv]
        apply le_trans ((div_le_one (by positivity)).mpr hlt)
        exact_mod_cast primeLoss_pos p
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (by omega : 7≤t)
    have hr' : t=r+7 := by omega
    have hrpos : 0<r := by omega
    rw [hr'] at hc ⊢
    obtain ⟨hu,hv⟩ := ih r (by omega) hrpos a
      (hc.coprime_dvd_right (pow_dvd_pow p (by omega : r≤r+7)))
    rw [seventhB_raise hp r hc,norm_mul,norm_inv,Complex.norm_natCast]
    constructor
    · have hinv : (p:ℝ)⁻¹≤1 := by rw [inv_eq_one_div,div_le_one hpP]; linarith
      exact (mul_le_mul_of_nonneg_right hinv (norm_nonneg _)).trans (by simpa using hu)
    · convert hv using 1
      push_cast
      rw [pow_add,mul_pow,inv_pow]
      field_simp

/-- Uniform arithmetic envelope for each coprime reduced numerator. -/
theorem seventhB_envelope (q a : ℕ) (hq : 2≤q) (hc : a.Coprime q) :
    ‖seventhB q a‖ ≤ 13/16 ∧ (q:ℝ)*‖seventhB q a‖^7 ≤ 1024 := by
  suffices allQ : ∀ q a : ℕ, 2≤q → a.Coprime q → ‖seventhB q a‖ ≤ 13/16 ∧
      (q:ℝ)*‖seventhB q a‖^7 ≤ (localLoss q:ℝ) by
    obtain ⟨h1,h2⟩ := allQ q a hq hc
    exact ⟨h1,h2.trans (by exact_mod_cast localLoss_bound q)⟩
  apply Nat.recOnPosPrimePosCoprime
  · intro p t hp ht a _ hc
    rw [loss_power hp ht]
    exact prime_power_est hp t ht a hc
  · intro _ h; omega
  · intro _ h; omega
  · intro m n hm hn hc hmB hnB a _ ha
    letI : NeZero m := ⟨by omega⟩
    letI : NeZero n := ⟨by omega⟩
    obtain ⟨hu,hv⟩ := hmB (a*n^6) hm ((ha.coprime_dvd_right (dvd_mul_right m n)).mul_left
      (hc.symm.pow_left 6))
    obtain ⟨hu',hv'⟩ := hnB (a*m^6) hn ((ha.coprime_dvd_right (dvd_mul_left n m)).mul_left
      (hc.pow_left 6))
    rw [seventhB_mul hc,norm_mul,loss_coprime hc]
    constructor
    · apply (mul_le_mul hu hu' (norm_nonneg _) (by norm_num)).trans
      norm_num
    · push_cast
      rw [mul_pow,mul_mul_mul_comm]
      exact mul_le_mul hv hv' (by positivity) (by positivity)

end A252487Research

end

section

namespace A252487Research

/-- A finite form of the reciprocal-square tail, with no zeta-function dependency. -/
theorem sum_inv_square_two (n : ℕ) :
    ∑ k ∈ Finset.range n, (1:ℝ)/(k+2)^2 ≤ (1:ℝ)-1/((n:ℝ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h : (1:ℝ)/((n:ℝ)+2)^2 ≤ 1/(n+1) - 1/(n+2) := by
      field_simp
      nlinarith
    push_cast
    rw [show (n:ℝ)+1+1=n+2 by ring]
    linarith

set_option maxRecDepth 8192 in
/-- A global pair of pointwise bounds gives a uniform majorant with a summable q tail. -/
theorem arithmetic_majorants {q : ℕ} (hq : 2 ≤ q) {b : ℝ} (hb₀ : 0≤b)
    (hb₁ : b ≤ 13/16) (h7 : (q:ℝ)*b^7 ≤ 1024) :
    q*b^128 ≤ (1/3 : ℝ)/q^2 ∧ (q:ℝ)^5*b^64 ≤ (2:ℝ)^90/q^2 := by
  have hqr : (0:ℝ)<q := by exact_mod_cast (by omega : 0<q)
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (by omega : 1≤q)
  have h3 := pow_le_pow_left₀ (mul_nonneg hqr.le (pow_nonneg hb₀ _)) h7 3
  have h9 := pow_le_pow_left₀ (mul_nonneg hqr.le (pow_nonneg hb₀ _)) h7 9
  have h107 := pow_le_pow_left₀ hb₀ hb₁ 107
  constructor
  · apply (le_div_iff₀ (sq_pos_of_pos hqr)).mpr
    calc
      _ = ((q:ℝ)*b^7)^3*b^107 := by ring
      _ ≤ (1024:ℝ)^3*(13/16:ℝ)^107 := mul_le_mul h3 h107 (by positivity) (by positivity)
      _ ≤ 1/3 := by norm_num
  · apply (le_div_iff₀ (sq_pos_of_pos hqr)).mpr
    have hq2 : 1 ≤ (q:ℝ)^2 := by nlinarith [sq_nonneg ((q:ℝ)-1)]
    calc
      _ ≤ ((q:ℝ)^5*b^64*q^2)*q^2 := le_mul_of_one_le_right (by positivity) hq2
      _ = ((q:ℝ)*b^7)^9*b := by ring
      _ ≤ 1024^9*1 := mul_le_mul h9 (hb₁.trans (by norm_num)) hb₀ (by positivity)
      _ = _ := by norm_num

end A252487Research

end

section

namespace A252487Research

def reducedNums (q : ℕ) : Finset ℕ := (Finset.range q).filter (fun a => a.Coprime q)
noncomputable def numeratorNorm (q s : ℕ) : ℝ :=
  ∑ a ∈ reducedNums q, ‖seventhB q a‖^s

theorem numeratorNorm_nonneg (q s : ℕ) : 0≤numeratorNorm q s := by
  unfold numeratorNorm; positivity

theorem numeratorNorm_one (s : ℕ) : numeratorNorm 1 s=1 := by
  simp [numeratorNorm,reducedNums,seventhB_one]

private theorem reduce_numerators {q : ℕ} (hq : 0<q) (f : ℕ → ℝ) (h : ℝ) (hh : 0≤h)
    (hf : ∀ a ∈ reducedNums q, (q:ℝ)*f a ≤ h) : ∑ a ∈ reducedNums q, f a ≤ h := by
  apply le_of_mul_le_mul_left (a:=(q:ℝ)) _ (by exact_mod_cast hq)
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _a ∈ reducedNums q, h := Finset.sum_le_sum hf
    _ ≤ (q:ℝ)*h := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hh
      have hh : (reducedNums q).card ≤ q := (Finset.card_filter_le (Finset.range q) _).trans_eq (Finset.card_range q)
      exact_mod_cast hh

theorem numeratorNorm_128 {q : ℕ} (hq : 2≤q) : numeratorNorm q 128 ≤ (1/3:ℝ)/q^2 := by
  apply reduce_numerators (by omega) _ _ (by positivity)
  intro a ha
  obtain ⟨h1,h2⟩ := seventhB_envelope q a hq (Finset.mem_filter.mp ha).2
  exact (arithmetic_majorants hq (norm_nonneg _) h1 h2).1

theorem numeratorNorm_64 {q : ℕ} (hq : 2≤q) : (q:ℝ)^4*numeratorNorm q 64 ≤ (2:ℝ)^90/q^2 := by
  unfold numeratorNorm
  rw [Finset.mul_sum]
  apply reduce_numerators (by omega) _ _ (by positivity)
  intro a ha
  obtain ⟨h1,h2⟩ := seventhB_envelope q a hq (Finset.mem_filter.mp ha).2
  calc
    _ = (q:ℝ)^5*‖seventhB q a‖^64 := by ring
    _ ≤ _ := (arithmetic_majorants hq (norm_nonneg _) h1 h2).2

private theorem inv_sq_finset (S : Finset ℕ) (hs : ∀ q ∈ S, 2≤q) : ∑ q ∈ S, (1:ℝ)/q^2 ≤ 1 := by
  let K := S.sup id + 1
  have hsub : S ⊆ Finset.Ico 2 K := by
    intro q hq
    exact Finset.mem_Ico.mpr ⟨hs q hq,Nat.lt_succ_of_le (Finset.le_sup (f:=id) hq)⟩
  calc
    _ ≤ ∑ q ∈ Finset.Ico 2 K, (1:ℝ)/q^2 := Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros;positivity)
    _ ≤ 1 := by
      rw [Finset.sum_Ico_eq_sum_range]
      simp only [Nat.cast_add,Nat.cast_ofNat]
      simp_rw [add_comm (2:ℝ)]
      exact (sum_inv_square_two _).trans (sub_le_self _ (by positivity))

theorem series_error_128 (S : Finset ℕ) (hs : ∀ q ∈ S, 2≤q) :
    ∑ q ∈ S, numeratorNorm q 128 ≤ 1/3 := by
  calc
    _ ≤ ∑ q ∈ S, ((1/3:ℝ)*(1/q^2)) := Finset.sum_le_sum (fun q hq =>
      (numeratorNorm_128 (hs q hq)).trans_eq (by ring))
    _ ≤ 1/3 := by rw [← Finset.mul_sum]; linarith [inv_sq_finset S hs]

theorem series_weighted_64 (S : Finset ℕ) (hs : ∀ q ∈ S, 2≤q) :
    ∑ q ∈ S, (q:ℝ)^4*numeratorNorm q 64 ≤ 2^90 := by
  calc
    _ ≤ ∑ q ∈ S, ((2:ℝ)^90*(1/q^2)) := Finset.sum_le_sum (fun q hq =>
      (numeratorNorm_64 (hs q hq)).trans_eq (by ring))
    _ ≤ 2^90 := by rw [← Finset.mul_sum]; linarith [inv_sq_finset S hs]

theorem series_tail_64 (S : Finset ℕ) (Q : ℕ) (hQ : 0<Q) (hs : ∀ q ∈ S, Q<q) :
    ∑ q ∈ S, numeratorNorm q 64 ≤ 2^90/(Q:ℝ)^4 := by
  apply (le_div_iff₀ (pow_pos (by exact_mod_cast hQ) _)).mpr
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ q ∈ S, (q:ℝ)^4*numeratorNorm q 64 := Finset.sum_le_sum (fun q hq => by
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_right _ (numeratorNorm_nonneg ..)
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (hs q hq).le) _)
    _ ≤ _ := series_weighted_64 _ (by intro q hq; have := hs q hq; omega)


theorem series_total_64 (S : Finset ℕ) (hs : ∀ q ∈ S, 0<q) :
    ∑ q ∈ S, numeratorNorm q 64 ≤ 2^91 := by
  have h2 : ∀ q ∈ S.erase 1, 2≤q := by
    intro q hq
    obtain ⟨hn,hq⟩ := Finset.mem_erase.mp hq
    have := hs q hq
    omega
  have hsmall : ∑ q ∈ S.erase 1, numeratorNorm q 64 ≤ 2^90 := by
    calc
      _ ≤ ∑ q ∈ S.erase 1, (q:ℝ)^4*numeratorNorm q 64 := Finset.sum_le_sum fun q hq => by
        apply le_mul_of_one_le_left (numeratorNorm_nonneg ..)
        exact one_le_pow₀ (by exact_mod_cast (h2 q hq).trans' (by decide : 1≤2))
      _ ≤ _ := series_weighted_64 _ h2
  by_cases h1 : 1∈S
  · rw [← Finset.add_sum_erase _ _ h1,numeratorNorm_one]
    linarith
  · simpa [Finset.erase_eq_of_notMem h1] using hsmall.trans (by norm_num : (2:ℝ)^90≤2^91)

theorem truncated_series_near_one (S : Finset ℕ) (h1 : 1∈S) (hs : ∀ q ∈ S, 0<q)
    (phase : ℕ → ℕ → ℂ) (hp : ∀ q a, ‖phase q a‖ ≤ 1) (hp1 : phase 1 0 = 1) :
    ‖(∑ q ∈ S, ∑ a ∈ reducedNums q, seventhB q a ^ 128 * phase q a) - 1‖ ≤ 1/3 := by
  rw [← Finset.add_sum_erase _ _ h1]
  simp only [show reducedNums 1 = {0} by decide, Finset.sum_singleton,seventhB_one,one_pow,hp1,
    mul_one,add_sub_cancel_left]
  calc
    _ ≤ ∑ q ∈ S.erase 1, ‖∑ a ∈ reducedNums q, seventhB q a ^ 128 * phase q a‖ := norm_sum_le _ _
    _ ≤ ∑ q ∈ S.erase 1, numeratorNorm q 128 := Finset.sum_le_sum fun q _ => by
      apply (norm_sum_le ..).trans
      apply Finset.sum_le_sum
      intro a _
      rw [norm_mul,norm_pow]
      exact mul_le_of_le_one_right (by positivity) (hp q a)
    _ ≤ _ := series_error_128 _ (by
      intro q hq; obtain ⟨hn,hq⟩ := Finset.mem_erase.mp hq; have := hs q hq; omega)

end A252487Research

end

section

open MeasureTheory Set Finset
open scoped Interval BigOperators

namespace A252487Research

/-- Abel's inequality for bounded discrepancy and local variation. -/
theorem abel_discrepancy (n : ℕ) (g w : ℕ → ℂ) (D : ℝ)
    (B : ℕ → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hD : ∀ k ≤ n, ‖∑ j ∈ range k, w j‖ ≤ D)
    (hd : ∀ k < n-1, ‖g (k+1)-g k‖ ≤ B k) :
    ‖∑ i ∈ range n, g i*w i‖ ≤ D*(‖g (n-1)‖ + ∑ k ∈ range n, B k) := by
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD n le_rfl)
  have hab := sum_range_by_parts g w n
  simp only [smul_eq_mul] at hab
  rw [hab]
  calc
    _ ≤ ‖g (n-1)*(∑ i ∈ range n, w i)‖ +
        ‖∑ i ∈ range (n-1), (g (i+1)-g i)*(∑ j ∈ range (i+1), w j)‖ := norm_sub_le _ _
    _ ≤ ‖g (n-1)‖*D + ∑ i ∈ range (n-1), B i*D := by
      apply add_le_add
      · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hD n le_rfl) (norm_nonneg _)
      · apply (norm_sum_le _ _).trans
        apply sum_le_sum
        intro i hi
        have hi' := mem_range.mp hi
        rw [norm_mul]
        exact mul_le_mul (hd i hi') (hD _ (by omega)) (norm_nonneg _) (hB i)
    _ ≤ ‖g (n-1)‖*D + ∑ i ∈ range n, B i*D := by
      exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg
        (range_mono (Nat.sub_le n 1)) (fun i _ _ => mul_nonneg (hB i) hD0))
    _ = _ := by rw [← sum_mul]; ring

/-- Quadrature for a weighted exponential sum. B i bounds variation on the ith
unit subinterval. D bounds the discrepancy of the weights from the mean c
on every initial segment. -/
theorem interval_discrepancy (n : ℕ) (a : ℝ) (f : ℝ → ℂ) (w : ℕ → ℂ)
    (c : ℂ) (D : ℝ) (B : ℕ → ℝ)
    (hB : ∀ i, 0 ≤ B i)
    (hD : ∀ k ≤ n, ‖∑ j ∈ range k, (w j - c)‖ ≤ D)
    (hf : Continuous f)
    (hv : ∀ i < n, ∀ x ∈ Icc (a+i) (a+i+1), ‖f (a+i)-f x‖ ≤ B i) :
    ‖(∑ i ∈ range n, f (a+i)*w i) - c*(∫ x in a..a+n, f x)‖ ≤
      D*‖f (a+(n-1 : ℕ))‖ + (D+‖c‖)*(∑ i ∈ range n, B i) := by
  have disc := abel_discrepancy n (fun i => f (a+i)) (fun j => w j-c) D B hB hD (by
    intro k hk
    simp only [Nat.cast_add, Nat.cast_one]
    rw [← add_assoc, norm_sub_rev]
    exact hv k (by omega) _ ⟨by linarith, le_rfl⟩)
  have quad : ‖(∑ i ∈ range n, f (a+i))-(∫ x in a..a+n, f x)‖ ≤ ∑ i ∈ range n, B i := by
    have combine := intervalIntegral.sum_integral_adjacent_intervals
      (μ := volume) (a := fun i : ℕ => a+i) (n:=n) (fun k _ => hf.intervalIntegrable (a+k) (a+(k+1:ℕ)))
    simp only [Nat.cast_zero, add_zero, Nat.cast_succ, ← add_assoc] at combine
    rw [← combine, ← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro i hi
    have iz : f (a+i) = ∫ _ in (a+(i:ℝ))..(a+i+1), f (a+i) := by
      simp [intervalIntegral.integral_const]
    rw [iz, ← intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _)]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x => f (a+i)-f x) (a:=a+i) (b:=a+i+1) (C:=B i) (by
        intro x hx
        rw [uIoc_of_le (by linarith)] at hx
        exact hv i (mem_range.mp hi) x ⟨hx.1.le, hx.2⟩)
    simpa using h
  have hid : (∑ i ∈ range n, f (a+i)*w i)-c*(∫ x in a..a+n, f x) =
      (∑ i ∈ range n, f (a+i)*(w i-c)) +
        c*((∑ i ∈ range n, f (a+i))-(∫ x in a..a+n, f x)) := by
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]
    ring
  rw [hid]
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ D*(‖f (a+(n-1:ℕ))‖+∑ i ∈ range n, B i) + ‖c‖*(∑ i ∈ range n, B i) := by
      rw [norm_mul]; exact add_le_add disc (mul_le_mul_of_nonneg_left quad (norm_nonneg _))
    _ = _ := by ring


theorem periodic_prefix_bound (q : ℕ) (hq : 0 < q)
    (w : ℕ → ℂ) (hw : Function.Periodic w q) (c : ℂ)
    (hc : ∑ i ∈ range q, (w i-c) = 0)
    (h1 : ∀ i, ‖w i‖ ≤ 1) (hc1 : ‖c‖ ≤ 1) (k : ℕ) :
    ‖∑ i ∈ range k, (w i-c)‖ ≤ 2*q := by
  let G (j : ℕ) : ℂ := ∑ i ∈ range j, (w i-c)
  have hp : Function.Periodic G q := by
    intro j
    dsimp [G]
    rw [Nat.add_comm j q, sum_range_add, hc, zero_add]
    exact sum_congr rfl fun i _ => by rw [Nat.add_comm q i, hw i]
  change ‖G k‖ ≤ _
  rw [← hp.map_mod_nat k]
  calc
    _ ≤ ∑ i ∈ range (k%q), ‖w i-c‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ range (k%q), (2:ℝ) := by
      apply sum_le_sum; intro i _
      exact (norm_sub_le _ _).trans (by linarith [h1 i])
    _ ≤ 2*(q:ℝ) := by
      simp only [sum_const, card_range, nsmul_eq_mul]
      have hh : ((k%q : ℕ):ℝ) ≤ q := by exact_mod_cast (Nat.mod_lt k hq).le
      linarith

private theorem unit_chord (u v : ℝ) :
    ‖Complex.exp (Complex.I*u)-Complex.exp (Complex.I*v)‖ ≤ |u-v| := by
  have h : Complex.exp (Complex.I*u)-Complex.exp (Complex.I*v) =
      Complex.exp (Complex.I*v)*(Complex.exp (Complex.I*(u-v:ℝ))-1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2; push_cast; ring
  rw [h, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- Complete-sum approximation for a seventh-power phase on an arbitrary interval
with nonnegative endpoints, written with the angular frequency θ in radians. -/
theorem seventh_periodic_approx (q n : ℕ) (hq : 0<q) (a θ : ℝ) (ha : 0 ≤ a)
    (w : ℕ → ℂ) (hw : Function.Periodic w q) (c : ℂ)
    (hc : ∑ i ∈ range q, (w i-c) = 0)
    (h1 : ∀ i, ‖w i‖ ≤ 1) (hc1 : ‖c‖ ≤ 1) :
    ‖(∑ i ∈ range n, Complex.exp (Complex.I*(θ*(a+i)^7 : ℝ))*w i) -
      c*(∫ x in a..a+n, Complex.exp (Complex.I*(θ*x^7 : ℝ)))‖ ≤
      2*q + (2*q+1)*|θ| *((a+n)^7-a^7) := by
  let B (i:ℕ) : ℝ := |θ| *((a+i+1)^7-(a+i)^7)
  have hB (i : ℕ) : 0 ≤ B i := by
    exact mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (pow_le_pow_left₀ (by positivity : 0 ≤ a+i) (by linarith : a+i ≤ a+i+1) 7))
  have hvar (i:ℕ) (_hi : i<n) (x : ℝ) (hx : x ∈ Icc (a+i) (a+i+1)) :
      ‖Complex.exp (Complex.I*(θ*(a+i)^7 : ℝ)) -
       Complex.exp (Complex.I*(θ*x^7 : ℝ))‖ ≤ B i := by
    apply (unit_chord _ _).trans
    have h0 : 0 ≤ a+i := by positivity
    have hpow : (a+i)^7 ≤ x^7 := by gcongr; exact hx.1
    have hx0 : 0 ≤ x := h0.trans hx.1
    have hu : x^7 ≤ (a+i+1)^7 := by gcongr; exact hx.2
    rw [← mul_sub, abs_mul, abs_of_nonpos (sub_nonpos.mpr hpow)]
    dsimp [B]; apply mul_le_mul_of_nonneg_left _ (abs_nonneg _); linarith
  have hs (k : ℕ) : ∑ i ∈ range k, B i = |θ| *((a+k)^7-a^7) := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; dsimp [B]; push_cast; ring
  have hh := interval_discrepancy n a (fun x => Complex.exp (Complex.I*(θ*x^7 : ℝ)))
    w c (2*q) B hB (fun k _ => periodic_prefix_bound q hq w hw c hc h1 hc1 k)
    (by fun_prop) hvar
  rw [Complex.norm_exp_I_mul_ofReal, mul_one, hs] at hh
  apply hh.trans
  have hn : 0 ≤ |θ| *((a+n)^7-a^7) := by rw [← hs]; exact sum_nonneg fun i _ => hB i
  calc
    _ ≤ 2*q + (2*q+1)*(|θ| *((a+n)^7-a^7)) := by gcongr
    _ = _ := by ring



/-- The complete normalized sum of a periodic weight. -/
noncomputable def cycleMean (q : ℕ) (v : ℕ → ℂ) : ℂ :=
  (∑ i ∈ range q, v i) / q

theorem shifted_cycle_sum (q a : ℕ) (v : ℕ → ℂ) (hv : Function.Periodic v q) :
    ∑ i ∈ range q, v (a+i) = ∑ i ∈ range q, v i := by
  induction a with
  | zero => simp
  | succ a ih =>
    have same := sum_range_succ' (fun j => v (a+j)) q
    rw [sum_range_succ, hv a] at same
    have align (i : ℕ) : a+(i+1)=a+1+i := by omega
    calc
      ∑ i ∈ range q, v (a+1+i) = ∑ i ∈ range q, v (a+(i+1)) :=
        sum_congr rfl fun i _ => congrArg v (align i).symm
      _ = ∑ i ∈ range q, v (a+i) := by
        apply add_right_cancel (b := v a)
        simpa only [Nat.add_zero] using same.symm
      _ = _ := ih

/-- The right-hand complete sum has no dependence on the starting point of the interval. -/
theorem complete_weight_approx (q a n : ℕ) (hq : 0<q) (θ : ℝ)
    (v : ℕ → ℂ) (hv : Function.Periodic v q) (h1 : ∀ i, ‖v i‖ ≤ 1) :
    ‖(∑ i ∈ range n, Complex.exp (Complex.I*(θ*((a:ℝ)+i)^7 : ℝ))*v (a+i)) -
      cycleMean q v*(∫ x in (a:ℝ)..a+n, Complex.exp (Complex.I*(θ*x^7 : ℝ)))‖ ≤
      2*q + (2*q+1)*|θ| *(((a:ℝ)+n)^7-(a:ℝ)^7) := by
  apply seventh_periodic_approx q n hq (a:ℝ) θ (by positivity) (fun i => v (a+i)) _ (cycleMean q v)
  · simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, shifted_cycle_sum q a v hv,
      cycleMean]
    have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    field_simp <;> simp
  · exact fun i => h1 _
  · rw [cycleMean, norm_div, Complex.norm_natCast]
    apply (div_le_iff₀ (by exact_mod_cast hq : 0 < (q:ℝ))).mpr
    calc
      _ ≤ ∑ i ∈ range q, ‖v i‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ range q, 1 := sum_le_sum fun i _ => h1 i
      _ = _ := by simp
  · intro i
    exact (congrArg v (by omega : a+(i+q)=(a+i)+q)).trans (hv _)



/-- Seventh-power phase with frequency in cycles per unit. -/
noncomputable def phase7 (α x : ℝ) : ℂ := Complex.exp (Complex.I*(2*Real.pi*α*x^7 : ℝ))

theorem rational_period (r : ℤ) (q : ℕ) (hq : 0<q) :
    Function.Periodic (fun i : ℕ => phase7 (r/q) i) q := by
  intro i
  let d : ℕ := 7*i^6+21*i^5*q+35*i^4*q^2+35*i^3*q^3+21*i^2*q^4+7*i*q^5+q^6
  have hz : ((i:ℝ)+q)^7 = (i:ℝ)^7+q*d := by dsimp [d]; push_cast; ring
  have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  dsimp only [phase7]
  rw [Nat.cast_add, hz]
  have he : Complex.I*((2*Real.pi*((r:ℝ)/q)*((i:ℝ)^7+q*d):ℝ):ℂ) =
      Complex.I*((2*Real.pi*((r:ℝ)/q)*(i:ℝ)^7:ℝ):ℂ) +
        ((r*(d:ℤ):ℤ):ℂ)*(2*(Real.pi:ℂ)*Complex.I) := by
    push_cast; field_simp
  rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

noncomputable def completeSeventh (q : ℕ) (r : ℤ) : ℂ :=
  cycleMean q fun i => phase7 ((r:ℝ)/q) i

/-- Explicit major arc approximation for an actual shifted Weyl sum, in cycles. -/
theorem weyl_approx (q a n : ℕ) (r : ℤ) (β : ℝ) (hq : 0<q) :
    ‖(∑ i ∈ range n, phase7 (r/q+β) (a+i)) -
      completeSeventh q r * (∫ x in (a:ℝ)..a+n, phase7 β x)‖ ≤
      2*q+(2*q+1)*|2*Real.pi*β| *(((a:ℝ)+n)^7-(a:ℝ)^7) := by
  have h := complete_weight_approx q a n hq (2*Real.pi*β)
    (fun i => phase7 (r/q) i) (rational_period r q hq)
    (fun i => (Complex.norm_exp_I_mul_ofReal _).le)
  convert h using 3
  apply sum_congr rfl
  intro i _
  dsimp [phase7]
  rw [← Complex.exp_add]
  congr 1; push_cast; ring
  rfl


end A252487Research

end

section

open MeasureTheory Set
open scoped Interval

namespace A252487Research

noncomputable def seventhPhase (θ x : ℝ) : ℂ := Complex.exp (Complex.I*(θ*x^7 : ℝ))

private theorem phase_deriv (θ x : ℝ) : HasDerivAt (seventhPhase θ)
    ((Complex.I*(7*θ:ℝ))*(x:ℂ)^6 * seventhPhase θ x) x := by
  have hf := (((hasDerivAt_pow 7 x).const_mul θ).ofReal_comp.const_mul Complex.I).cexp
  apply hf.congr_deriv
  dsimp [seventhPhase]; push_cast; ring

private theorem weight_deriv (x : ℝ) (hx : 0<x) :
    HasDerivAt (fun y : ℝ => 1/y^6) (-6/x^7) x := by
  have h := (hasDerivAt_const x (1:ℝ)).div (hasDerivAt_pow 6 x) (by positivity)
  apply h.congr_deriv
  norm_num; field_simp <;> ring

theorem seventh_tail (θ h : ℝ) (hp : 0<h) (h1 : h≤1) :
    (7*|θ|) * ‖∫ x in h..1, seventhPhase θ x‖ ≤ 2/h^6 := by
  let F := seventhPhase θ
  let C : ℂ := Complex.I*(7*θ:ℝ)
  let U (x : ℝ) : ℝ := 1/x^6
  let V (x : ℝ) : ℝ := -6/x^7
  have hpos (x : ℝ) (hx : x ∈ [[h,1]]) : 0<x := by
    rw [uIcc_of_le h1] at hx
    exact hp.trans_le hx.1
  have wder (x : ℝ) (hx : x ∈ [[h,1]]) : HasDerivAt U (V x) x :=
    weight_deriv x (hpos x hx)
  have vi : ContinuousOn V [[h,1]] := by
    apply continuousOn_const.div (continuous_id.pow 7).continuousOn
    intro x hx; exact pow_ne_zero _ (hpos x hx).ne'
  have fnorm (x : ℝ) : ‖F x‖=1 := Complex.norm_exp_I_mul_ofReal _
  have fi : Continuous F := by change Continuous (fun x : ℝ => Complex.exp (Complex.I*(θ*x^7:ℝ))); fun_prop
  have di : Continuous (fun x : ℝ => C*(x:ℂ)^6*F x) := by fun_prop
  have ip := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x hx => (wder x hx).ofReal_comp) (fun x _ => phase_deriv θ x)
    (Complex.continuous_ofReal.comp_continuousOn vi).intervalIntegrable
    (di.intervalIntegrable h 1)
  have lhs : C*(∫ x in h..1, F x) =
      ∫ x in h..1, (U x:ℂ)*(C*(x:ℂ)^6*F x) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    have hn : (x:ℂ) ≠ 0 := by exact_mod_cast (hpos x hx).ne'
    dsimp only
    simp [U]; field_simp <;> ring
  have err : ‖∫ x in h..1, (V x:ℂ)*F x‖ ≤ U h-U 1 := by
    apply (intervalIntegral.norm_integral_le_integral_norm h1).trans
    have hv : ∫ x in h..1, ‖(V x:ℂ)*F x‖ = ∫ x in h..1, -(V x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      dsimp only
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, fnorm, mul_one]
      apply abs_of_nonpos
      dsimp [V]; exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (pow_nonneg (hpos x hx).le _)
    rw [hv, intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt wder
      vi.intervalIntegrable]; linarith
  have hu (x : ℝ) (hx : 0 < x) : ‖(U x:ℂ)*F x‖ = U x := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, fnorm, mul_one]
    dsimp [U]; rw [abs_of_nonneg (by positivity)]
  have hv : ‖C * ∫ x in h..1, F x‖ ≤ U 1+U h+(U h-U 1) := by
    change (∫ (x : ℝ) in h..1, ↑(U x) * (C * ↑x ^ 6 * F x)) = _ at ip
    rw [lhs, ip]
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (by rw [hu 1 one_pos, hu h hp])) err)
  have cn : ‖C‖=7*|θ| := by simp [C,abs_mul]
  rw [norm_mul, cn] at hv
  dsimp [U] at hv
  change 7*|θ| * ‖∫ x in h..1, F x‖ ≤ _
  linarith [show 2/h^6=1/h^6+1/h^6 by ring]



theorem seventh_integral_split (θ h : ℝ) (hp : 0<h) (h1 : h≤1) (scale : 1 ≤ |θ| *h^7) :
    ‖∫ x in (0:ℝ)..1, seventhPhase θ x‖ ≤ 2*h := by
  have fi : Continuous (seventhPhase θ) := by
    change Continuous (fun x : ℝ => Complex.exp (Complex.I*(θ*x^7:ℝ))); fun_prop
  have head : ‖∫ x in (0:ℝ)..h, seventhPhase θ x‖ ≤ h := by
    have H := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=(0:ℝ)) (b:=h) (C:=1) (f:=seventhPhase θ)
      (fun x _ => (Complex.norm_exp_I_mul_ofReal (θ*x^7)).le)
    simpa [abs_of_pos hp] using H
  have ht := seventh_tail θ h hp h1
  have tpos : 0 < |θ| := by
    rcases (abs_nonneg θ).eq_or_lt with hz | hz
    · rw [← hz, zero_mul] at scale; linarith
    · exact hz
  have tail : ‖∫ x in h..1, seventhPhase θ x‖ ≤ h := by
    apply le_of_mul_le_mul_left (a := 7*|θ|) _ (by positivity)
    apply ht.trans
    apply (div_le_iff₀ (by positivity : 0<h^6)).mpr
    nlinarith
  rw [← intervalIntegral.integral_add_adjacent_intervals (fi.intervalIntegrable (0:ℝ) h)
    (fi.intervalIntegrable h 1)]
  exact (norm_add_le _ _).trans (by linarith)

theorem seventh_integral_decay (t : ℝ) (ht : 1 ≤ |t|) :
    ‖∫ x in (0:ℝ)..1, seventhPhase (2*Real.pi*t) x‖ ≤ 2*|t| ^ (-(7:ℝ)⁻¹) := by
  have ht0 : 0 < |t| := by linarith
  apply seventh_integral_split
  · positivity
  · exact Real.rpow_le_one_of_one_le_of_nonpos ht (by norm_num)
  · have he : (|t| ^ (-(7:ℝ)⁻¹)) ^ 7 = |t|⁻¹ := by
      rw [← Real.rpow_mul_natCast ht0.le]
      norm_num [Real.rpow_neg ht0.le]
    rw [he, abs_mul, mul_assoc, mul_inv_cancel₀ ht0.ne', mul_one, abs_of_pos (by positivity)]
    linarith [Real.pi_gt_three]



noncomputable def broadIntegral (t : ℝ) : ℂ := ∫ x in (0:ℝ)..1, seventhPhase (2*Real.pi*t) x

theorem broad_continuous : Continuous broadIntegral := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  change Continuous (fun p : ℝ × ℝ => Complex.exp (Complex.I*(2*Real.pi*p.1*p.2^7:ℝ)))
  fun_prop

/-- Both tails, integrated over the positive frequency variable after reflection. -/
theorem broad_tail_moment_int (T : ℝ) (hT : 1 ≤ T) :
    IntegrableOn (fun u => ‖broadIntegral u‖^64 + ‖broadIntegral (-u)‖^64) (Ioi T) ∧
    ∫ u in Ioi T, (‖broadIntegral u‖^64 + ‖broadIntegral (-u)‖^64) ≤
      (2:ℝ)^64 * T^(-(57:ℝ)/7) := by
  have tp : 0 < T := by linarith
  let g (x : ℝ) := 2*(2:ℝ)^64*x^(-(64:ℝ)/7)
  let f (x : ℝ) := ‖broadIntegral x‖^64+‖broadIntegral (-x)‖^64
  have bound (x:ℝ) (hx : x ∈ Ioi T) : f x ≤ g x := by
    have h : 1 ≤ x := hT.trans (le_of_lt hx)
    have hpos : 0 ≤ x := by linarith
    have plus := seventh_integral_decay x (by rwa [abs_of_nonneg hpos])
    have minus := seventh_integral_decay (-x) (by rwa [abs_neg, abs_of_nonneg hpos])
    rw [abs_of_nonneg hpos] at plus
    rw [abs_neg, abs_of_nonneg hpos] at minus
    change ‖broadIntegral x‖ ≤ _ at plus
    change ‖broadIntegral (-x)‖ ≤ _ at minus
    have z : (2*x^(-(7:ℝ)⁻¹))^64 = (2:ℝ)^64*x^(-(64:ℝ)/7) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hpos]; norm_num
    dsimp [f,g]
    have hp := pow_le_pow_left₀ (norm_nonneg _) plus 64
    have hm := pow_le_pow_left₀ (norm_nonneg _) minus 64
    rw [z] at hp hm; linarith
  have hg : IntegrableOn g (Ioi T) := (integrableOn_Ioi_rpow_of_lt
      (by norm_num : -(64:ℝ)/7 < -1) tp).const_mul _
  have fc : Continuous f := broad_continuous.norm.pow 64 |>.add
    ((broad_continuous.comp continuous_neg).norm.pow 64)
  have hf : IntegrableOn f (Ioi T) := hg.mono' fc.aestronglyMeasurable (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ f x by dsimp [f]; positivity)]
    exact bound x hx)
  refine ⟨hf,?_⟩
  change (∫ x in Ioi T, f x) ≤ _
  apply (setIntegral_mono_on hf hg measurableSet_Ioi bound).trans
  dsimp [g]
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) tp]
  have ex : -(64:ℝ)/7+1 = -(57:ℝ)/7 := by norm_num
  rw [ex]
  have pos := Real.rpow_nonneg tp.le (-(57:ℝ)/7)
  linarith

theorem broad_tail_moment (T : ℝ) (hT : 1 ≤ T) :
    ∫ u in Ioi T, (‖broadIntegral u‖^64 + ‖broadIntegral (-u)‖^64) ≤
        (2:ℝ)^64 * T^(-(57:ℝ)/7) := (broad_tail_moment_int T hT).2


end A252487Research

end

section

open MeasureTheory Finset AddCircle

namespace A252487Research

private theorem phase7_eq_fourier (α : ℝ) (x : ℕ) :
    phase7 α x = fourier ((x:ℤ)^7) (α : AddCircle (1:ℝ)) := by
  rw [fourier_coe_apply]
  dsimp [phase7]; congr 1; push_cast; ring

theorem completeSeventh_norm (q : ℕ) (r : ℤ) (hq : 0<q) :
    ‖completeSeventh q r‖ ≤ 1 := by
  rw [completeSeventh, cycleMean, norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ (by exact_mod_cast hq : 0 < (q:ℝ))).mpr
  calc
    _ ≤ ∑ i ∈ range q, ‖phase7 (r/q) i‖ := norm_sum_le _ _
    _ = _ := by simp only [show ∀ i : ℕ, ‖phase7 (r/q) i‖ = 1 from fun _ =>
                             Complex.norm_exp_I_mul_ofReal _, sum_const, card_range, nsmul_eq_mul, mul_one, one_mul]

private theorem scaled_integral (P t : ℝ) (hP : 0<P) :
    ∫ x in (0:ℝ)..P, phase7 (t/P^7) x = (P:ℂ)*broadIntegral t := by
  have hc := intervalIntegral.smul_integral_comp_mul_left (a:=(0:ℝ)) (b:=1)
    (phase7 (t/P^7)) P
  simp only [mul_zero, mul_one] at hc
  rw [← hc, Complex.real_smul]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  dsimp [phase7,broadIntegral,seventhPhase]
  congr 1; push_cast
  have hp' : (P:ℂ)≠0 := by exact_mod_cast hP.ne'
  field_simp

/-- Unit-scale estimate for the 64 broad Weyl sums in the major arc integral. -/
theorem broad_weyl_approx (P q : ℕ) (r : ℤ) (t : ℝ) (hq : 0<q) (hp : 0<P) :
    ‖(∑ x ∈ Ico 1 P, fourier ((x:ℤ)^7) (((r:ℝ)/q+t/(P:ℝ)^7 : ℝ) : AddCircle (1:ℝ))) /
        (P:ℂ) - completeSeventh q r * broadIntegral t‖ ≤
      (1+2*q+(2*q+1)*(2*Real.pi)*|t|)/(P:ℝ) := by
  let α : ℝ := r/q+t/(P:ℝ)^7
  have hp' : 0 < (P:ℝ) := by exact_mod_cast hp
  have hc : (P:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have h := weyl_approx q 0 P r (t/(P:ℝ)^7) hq
  simp only [Nat.cast_zero, zero_add, zero_pow (by decide : 7 ≠ 0), sub_zero] at h
  rw [scaled_integral (P:ℝ) t hp'] at h
  have normerr : |2*Real.pi*(t/(P:ℝ)^7)| *(P:ℝ)^7 = (2*Real.pi)*|t| := by
    rw [abs_mul, abs_div, abs_of_pos (by positivity : 0<2*Real.pi),
        abs_of_pos (by positivity : 0<(P:ℝ)^7)]
    field_simp
  rw [mul_assoc (2*(q:ℝ)+1), normerr] at h
  simp_rw [← phase7_eq_fourier]
  change ‖(∑ x ∈ Ico 1 P, phase7 α x)/(P:ℂ) - _‖ ≤ _
  have ho : phase7 α 0 = 1 := by simp [phase7]
  rw [Finset.sum_Ico_eq_sub _ hp, sum_range_one, Nat.cast_zero, ho]
  let U := ∑ x ∈ range P, phase7 α x
  let V := completeSeventh q r * broadIntegral t
  change ‖(U-1)/(P:ℂ)-V‖ ≤ _
  have id : (U-1)/(P:ℂ)-V = (U-(completeSeventh q r*((P:ℂ)*broadIntegral t))-1)/(P:ℂ) := by
    dsimp [V]; field_simp; ring
  rw [id, norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ hp'.le
  apply (norm_sub_le _ _).trans
  rw [norm_one]
  have h' : ‖U-completeSeventh q r*((P:ℂ)*broadIntegral t)‖ ≤
      2*q + (2*q+1)*(2*Real.pi)*|t| := by simpa only [U, α, mul_assoc, Complex.ofReal_natCast] using h
  linarith



theorem completeSeventh_eq (q r : ℕ) : completeSeventh q (r:ℤ) = seventhB q r := by
  unfold completeSeventh cycleMean seventhB
  rw [div_eq_inv_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  dsimp [phase7]
  congr 1; push_cast; ring

noncomputable def smallIntegral (P X : ℕ) (t : ℝ) : ℂ :=
  (∫ x in (X:ℝ)..2*X, phase7 (t/(P:ℝ)^7) x) / (X:ℂ)

theorem small_weyl_approx (P X q : ℕ) (r : ℤ) (t : ℝ) (hq : 0<q) (hx : 0<X) (hXP : 2*X≤P) :
    ‖(∑ x ∈ Ico X (2*X), fourier ((x:ℤ)^7) (((r:ℝ)/q+t/(P:ℝ)^7 : ℝ) : AddCircle (1:ℝ))) /
        (X:ℂ) - completeSeventh q r * smallIntegral P X t‖ ≤
      (2*q+(2*q+1)*(2*Real.pi)*|t|)/(X:ℝ) := by
  let α : ℝ := r/q+t/(P:ℝ)^7
  have hp' : 0 < (P:ℝ) := by exact_mod_cast (by omega : 0<P)
  have hx' : 0 < (X:ℝ) := by exact_mod_cast hx
  have hX : 2*(X:ℝ) ≤ P := by exact_mod_cast hXP
  have h := weyl_approx q X X r (t/(P:ℝ)^7) hq
  rw [← two_mul (X:ℝ)] at h
  have normerr : |2*Real.pi*(t/(P:ℝ)^7)| *((2*(X:ℝ))^7-(X:ℝ)^7) ≤ (2*Real.pi)*|t| := by
    rw [abs_mul, abs_div, abs_of_pos (by positivity : 0<2*Real.pi),
        abs_of_pos (by positivity : 0<(P:ℝ)^7)]
    have hpow := pow_le_pow_left₀ (by positivity : 0≤2*(X:ℝ)) hX 7
    calc
      _ ≤ (2*Real.pi*(|t| /(P:ℝ)^7))*(P:ℝ)^7 := by gcongr; linarith [show 0 ≤ (X:ℝ)^7 by positivity]
      _ = _ := by field_simp
  simp_rw [← phase7_eq_fourier]
  rw [Finset.sum_Ico_eq_sum_range, smallIntegral, ← mul_div_assoc, ← sub_div, norm_div,
      Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ hx'.le
  have hw : 2*X-X=X := by omega
  rw [hw]
  simp only [Nat.cast_add]
  apply h.trans
  rw [mul_assoc (2*(q:ℝ)+1), mul_assoc (2*(q:ℝ)+1)]
  gcongr


end A252487Research

end

section

namespace A252487Research

def WithPowers (s m : ℕ) : Prop :=
  ∃ l : List ℕ, l.length ≤ s ∧ (∀ b ∈ l, 0 < b) ∧ (l.map (· ^ 7)).sum = m

theorem more_slots {s m : ℕ} (h : WithPowers s m) : WithPowers (s+1) m := by
  obtain ⟨l,hl,hp,hs⟩ := h
  exact ⟨l,by omega,hp,hs⟩

theorem append_power {s m b : ℕ} (h : WithPowers s m) (hb : 0 < b) :
    WithPowers (s+1) (b^7+m) := by
  obtain ⟨l,hl,hp,hs⟩ := h
  exact ⟨b::l,by simp; omega,by simpa using And.intro hb hp,by simp [hs]⟩

private def extendBits (old cap : ℕ) (bs : List ℕ) (acc : ℕ) : ℕ :=
  bs.foldl (fun a b => a ||| ((old <<< (b^7)) &&& cap)) acc

private theorem extendBits_sound {old cap s : ℕ} (bs : List ℕ)
    (hbs : ∀ b ∈ bs, 0 < b) (hold : ∀ m, old.testBit m → WithPowers s m)
    (acc : ℕ) (ha : ∀ m, acc.testBit m → WithPowers (s+1) m) :
    ∀ m, (extendBits old cap bs acc).testBit m → WithPowers (s+1) m := by
  induction bs generalizing acc with
  | nil => exact ha
  | cons b bs ih =>
    apply ih (fun v hv => hbs v (.tail _ hv))
    intro m hm
    simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hm
    rcases hm with keep | ⟨⟨hb, hit⟩,_⟩
    · exact ha _ keep
    · have h := append_power (hold _ hit) (hbs b (.head _))
      simpa [Nat.add_sub_of_le hb] using h

private def seedBits (t cap : ℕ) : ℕ :=
  match t with
  | 0 => 1
  | j+1 =>
    let old := seedBits j cap
    extendBits old cap [1,2,3,4,5,6,7,8,9,10,11,12] old

private theorem seedBits_sound (t cap m : ℕ) (h : (seedBits t cap).testBit m) :
    WithPowers t m := by
  induction t generalizing m with
  | zero =>
    cases m with
    | zero => exact ⟨[],by simp,by simp,by simp⟩
    | succ k => simp [seedBits, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
  | succ t ih =>
    exact extendBits_sound _ (by decide) (fun _ h => ih _ h) _ (fun _ h => more_slots (ih _ h)) m h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private theorem seedBits_check :
    (seedBits 28 ((1 <<< 60000001)-1)) >>> 39958291 = (1 <<< 20041710)-1 := by decide +kernel

theorem finite_seed (m : ℕ) (hlo : 39958291 ≤ m) (hhi : m ≤ 60000000) :
    WithPowers 28 m := by
  apply seedBits_sound 28 ((1 <<< 60000001)-1)
  have h := congrArg (fun z : ℕ => z.testBit (m-39958291)) seedBits_check
  change (seedBits 28 ((1 <<< 60000001)-1) >>> 39958291).testBit (m-39958291) =
    ((1 <<< 20041710)-1).testBit (m-39958291) at h
  have maskbit (k i : ℕ) (hi : i < k) : (((1 : ℕ) <<< k)-1).testBit i := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hi
  rw [Nat.testBit_shiftRight, Nat.add_sub_of_le hlo, maskbit _ _ (by omega)] at h
  exact h

end A252487Research

end

section

namespace A252487Research

set_option maxRecDepth 10000 in
theorem small_powers (n : ℕ) (hl : 2 ≤ n) (hu : n ≤ 12) : WithPowers 127 (n^7-1) := by
  interval_cases n
  · exact ⟨List.replicate 127 1, by decide, by decide, by decide⟩
  · exact ⟨List.replicate 17 2 ++ List.replicate 10 1, by decide, by decide, by decide⟩
  · exact ⟨List.replicate 7 3 ++ List.replicate 8 2 ++ List.replicate 50 1, by decide, by decide, by decide⟩
  · exact ⟨List.replicate 4 4 ++ List.replicate 4 3 ++ List.replicate 30 2, by decide, by decide, by decide⟩
  · exact ⟨List.replicate 3 5 ++ List.replicate 2 4 ++ List.replicate 5 3 ++ List.replicate 14 2 ++ List.replicate 65 1, by decide, by decide, by decide⟩
  · exact ⟨List.replicate 2 6 ++ List.replicate 3 5 ++ List.replicate 1 4 ++ List.replicate 5 3 ++ List.replicate 15 2 ++ List.replicate 56 1, by decide, by decide, by decide⟩
  · exact ⟨List.replicate 2 7 ++ List.replicate 1 6 ++ List.replicate 2 5 ++ List.replicate 5 3 ++ List.replicate 23 2, by decide, by decide, by decide⟩
  · exact ⟨List.replicate 2 8 ++ List.replicate 2 6 ++ List.replicate 1 4 ++ List.replicate 5 3 ++ List.replicate 11 2 ++ List.replicate 65 1, by decide, by decide, by decide⟩
  · exact ⟨List.replicate 2 9 ++ List.replicate 1 6 ++ List.replicate 1 5 ++ List.replicate 4 4 ++ List.replicate 4 3 ++ List.replicate 13 2 ++ List.replicate 52 1, by decide, by decide, by decide⟩
  · exact ⟨List.replicate 1 10 ++ List.replicate 1 9 ++ List.replicate 2 8 ++ List.replicate 1 6 ++ List.replicate 2 5 ++ List.replicate 4 4 ++ List.replicate 3 3 ++ List.replicate 12 2 ++ List.replicate 78 1, by decide, by decide, by decide⟩
  · exact ⟨List.replicate 1 11 ++ List.replicate 1 10 ++ List.replicate 1 9 ++ List.replicate 1 7 ++ List.replicate 2 6 ++ List.replicate 2 5 ++ List.replicate 1 4 ++ List.replicate 2 3 ++ List.replicate 9 2 ++ List.replicate 92 1, by decide, by decide, by decide⟩

end A252487Research

end

section

namespace A252487Research

def Covered (A : ℕ → ℕ → Prop) (s L W : ℕ) : Prop :=
  ∀ m, L ≤ m → m ≤ L + W → A s m

private theorem gap_mono {x y : ℕ} (h : x ≤ y) :
    (x+1)^7 + y^7 ≤ (y+1)^7+x^7 := by
  let D (n : ℕ) := 7*n^6+21*n^5+35*n^4+35*n^3+21*n^2+7*n+1
  have he (n : ℕ) : (n+1)^7 = n^7 + D n := by dsimp [D]; ring
  have hh : D x ≤ D y := by dsimp [D]; gcongr
  rw [he x, he y]
  omega

private theorem ascend (A : ℕ → ℕ → Prop)
    (mono : ∀ s m, A s m → A (s+1) m)
    (add : ∀ s m b, 0 < b → A s m → A (s+1) (m+b^7))
    {L W s : ℕ} (h : Covered A s L W) (r : ℕ)
    (gap : ∀ j < r, (j+1)^7 ≤ j^7+W+1) : Covered A (s+1) L (W+r^7) := by
  induction r with
  | zero =>
    intro m hL hU
    exact mono _ _ (h m hL (by simpa using hU))
  | succ r ih =>
    intro m hL hU
    by_cases hm : m ≤ L+(W+r^7)
    · exact ih (fun j hj => gap j (by omega)) m hL hm
    · have hg := gap r (by omega)
      have hlower : L ≤ m - (r+1)^7 := by omega
      have hupper : m - (r+1)^7 ≤ L+W := by omega
      have he : m - (r+1)^7 + (r+1)^7 = m := by omega
      rw [← he]
      exact add _ _ _ (by omega) (h _ hlower hupper)

private theorem ascend_exact (A : ℕ → ℕ → Prop)
    (mono : ∀ s m, A s m → A (s+1) m)
    (add : ∀ s m b, 0 < b → A s m → A (s+1) (m+b^7))
    {L W s : ℕ} (h : Covered A s L W) (r : ℕ)
    (gap : r^7 ≤ (r-1)^7+W+1) : Covered A (s+1) L (W+r^7) := by
  apply ascend A mono add h
  intro j hj
  have hr : r-1+1 = r := by omega
  have hh := gap_mono (x:=j) (y:=r-1) (by omega)
  rw [hr] at hh
  omega

private theorem ascend_pow (A : ℕ → ℕ → Prop)
    (mono : ∀ s m, A s m → A (s+1) m)
    (add : ∀ s m b, 0 < b → A s m → A (s+1) (m+b^7))
    {L s e : ℕ} (h : Covered A s L (2^e)) (k out : ℕ) (hout : out=7*k) (hk : 6*k+3≤e) :
    Covered A (s+1) L (2^out) := by
  subst out
  have H := ascend A mono add h (2^k) (by
    intro j hj
    have step : (j+1)^7 ≤ j^7+7*(j+1)^6 := by
      ring_nf
      omega
    have h6 : (j+1)^6 ≤ (2^k)^6 := by gcongr <;> omega
    have hb : 7*(2^k)^6 ≤ 2^e := calc
      7*(2^k)^6 ≤ 8*(2^k)^6 := by omega
      _ = 2^(6*k+3) := by rw [pow_add, ← pow_mul]; ring_nf
      _ ≤ 2^e := Nat.pow_le_pow_right (by decide) hk
    omega)
  intro m hl hu
  apply H m hl
  rw [← pow_mul, Nat.mul_comm k 7]
  exact hu.trans (Nat.add_le_add_left (Nat.le_add_left _ _) _)

/-- The explicit interval certificate for the finite part of A252487. -/
theorem ascend_certificate (A : ℕ → ℕ → Prop)
    (mono : ∀ s m, A s m → A (s+1) m)
    (add : ∀ s m b, 0 < b → A s m → A (s+1) (m+b^7))
    (L : ℕ) (h28 : Covered A 28 L 20041709) :
    Covered A 127 L (2^25670400) := by
  have h29 : Covered A 29 L 55873517 := ascend_exact A mono add h28 12 (by decide)
  have h30 : Covered A 30 L 161287021 := ascend_exact A mono add h29 14 (by decide)
  have h31 : Covered A 31 L 571625694 := ascend_exact A mono add h30 17 (by decide)
  have h32 : Covered A 32 L 2372714235 := ascend_exact A mono add h31 21 (by decide)
  have h33 : Covered A 33 L 10404524411 := ascend_exact A mono add h32 26 (by decide)
  have h34 : Covered A 34 L 62927874555 := ascend_exact A mono add h33 34 (by decide)
  have h35 : Covered A 35 L 498745531771 := ascend_exact A mono add h34 46 (by decide)
  have h36 : Covered A 36 L 4896792042875 := ascend_exact A mono add h35 64 (by decide)
  have h37 : Covered A 37 L 69744551462139 := ascend_exact A mono add h36 94 (by decide)
  have h38 : Covered A 38 L 1553018411782902 := ascend_exact A mono add h37 147 (by decide)
  have h39 : Covered A 39 L 56071750824934518 := ascend_exact A mono add h38 246 (by decide)
  have h40 : Covered A 40 L 3621836291914496181 := ascend_exact A mono add h39 447 (by decide)
  have h41 : Covered A 41 L 467235329782362044597 := ascend_exact A mono add h40 896 (by decide)
  have h42 : Covered A 42 L 134872494771545096962101 := ascend_exact A mono add h41 2014 (by decide)
  have h43 : Covered A 43 L 99935741457739990916229813 := ascend_exact A mono add h42 5178 (by decide)
  have h44 : Covered A 44 L 222429075352472383832468964188 := ascend_exact A mono add h43 15575 (by decide)
  have h45 : Covered A 45 L 1_788_457_483_970_677_274_444_065_268_671_747 := ascend_exact A mono add h44 56279 (by decide)
  have h46 : Covered A 46 L 64_360_781_567_641_721_684_833_328_063_861_245_048 := ascend_exact A mono add h45 251901 (by decide)
  have h47 : Covered A 47 L 13_307_962_750_073_343_439_527_678_550_619_303_545_541_923 := ascend_exact A mono add h46 1447395 (by decide)
  have h48 : Covered A 48 L 21_160_022_968_155_329_653_074_685_585_259_648_605_778_309_155_491 := ascend_exact A mono add h47 11130182 (by decide)
  have h49 : Covered A 49 L 363_486_088_896_495_422_389_162_878_753_756_801_877_469_147_010_165_639_866 := ascend_exact A mono add h48 120245735 (by decide)
  have h50 : Covered A 50 L 100_297_024_506_938_413_345_945_346_027_106_091_793_339_966_870_378_039_651_939_632_954 := ascend_exact A mono add h49 1931515922 (by decide)
  have h51 : Covered A 51 L 706_135_985_143_623_988_686_576_953_811_429_373_203_643_161_763_422_950_738_677_516_480_099_632_954 := ascend_exact A mono add h50 49283135960 (by decide)
  have b51 : Covered A 51 L (2^248) := by
    intro m hl hu
    exact h51 m hl (le_trans hu (Nat.add_le_add_left (by decide : 2^248 ≤ 706_135_985_143_623_988_686_576_953_811_429_373_203_643_161_763_422_950_738_677_516_480_099_632_954) L))
  have b52 : Covered A 52 L (2^280) := ascend_pow A mono add b51 40 280 (by decide) (by decide)
  have b53 : Covered A 53 L (2^322) := ascend_pow A mono add b52 46 322 (by decide) (by decide)
  have b54 : Covered A 54 L (2^371) := ascend_pow A mono add b53 53 371 (by decide) (by decide)
  have b55 : Covered A 55 L (2^427) := ascend_pow A mono add b54 61 427 (by decide) (by decide)
  have b56 : Covered A 56 L (2^490) := ascend_pow A mono add b55 70 490 (by decide) (by decide)
  have b57 : Covered A 57 L (2^567) := ascend_pow A mono add b56 81 567 (by decide) (by decide)
  have b58 : Covered A 58 L (2^658) := ascend_pow A mono add b57 94 658 (by decide) (by decide)
  have b59 : Covered A 59 L (2^763) := ascend_pow A mono add b58 109 763 (by decide) (by decide)
  have b60 : Covered A 60 L (2^882) := ascend_pow A mono add b59 126 882 (by decide) (by decide)
  have b61 : Covered A 61 L (2^1022) := ascend_pow A mono add b60 146 1022 (by decide) (by decide)
  have b62 : Covered A 62 L (2^1183) := ascend_pow A mono add b61 169 1183 (by decide) (by decide)
  have b63 : Covered A 63 L (2^1372) := ascend_pow A mono add b62 196 1372 (by decide) (by decide)
  have b64 : Covered A 64 L (2^1596) := ascend_pow A mono add b63 228 1596 (by decide) (by decide)
  have b65 : Covered A 65 L (2^1855) := ascend_pow A mono add b64 265 1855 (by decide) (by decide)
  have b66 : Covered A 66 L (2^2156) := ascend_pow A mono add b65 308 2156 (by decide) (by decide)
  have b67 : Covered A 67 L (2^2506) := ascend_pow A mono add b66 358 2506 (by decide) (by decide)
  have b68 : Covered A 68 L (2^2919) := ascend_pow A mono add b67 417 2919 (by decide) (by decide)
  have b69 : Covered A 69 L (2^3402) := ascend_pow A mono add b68 486 3402 (by decide) (by decide)
  have b70 : Covered A 70 L (2^3962) := ascend_pow A mono add b69 566 3962 (by decide) (by decide)
  have b71 : Covered A 71 L (2^4613) := ascend_pow A mono add b70 659 4613 (by decide) (by decide)
  have b72 : Covered A 72 L (2^5376) := ascend_pow A mono add b71 768 5376 (by decide) (by decide)
  have b73 : Covered A 73 L (2^6265) := ascend_pow A mono add b72 895 6265 (by decide) (by decide)
  have b74 : Covered A 74 L (2^7301) := ascend_pow A mono add b73 1043 7301 (by decide) (by decide)
  have b75 : Covered A 75 L (2^8512) := ascend_pow A mono add b74 1216 8512 (by decide) (by decide)
  have b76 : Covered A 76 L (2^9926) := ascend_pow A mono add b75 1418 9926 (by decide) (by decide)
  have b77 : Covered A 77 L (2^11571) := ascend_pow A mono add b76 1653 11571 (by decide) (by decide)
  have b78 : Covered A 78 L (2^13496) := ascend_pow A mono add b77 1928 13496 (by decide) (by decide)
  have b79 : Covered A 79 L (2^15736) := ascend_pow A mono add b78 2248 15736 (by decide) (by decide)
  have b80 : Covered A 80 L (2^18354) := ascend_pow A mono add b79 2622 18354 (by decide) (by decide)
  have b81 : Covered A 81 L (2^21406) := ascend_pow A mono add b80 3058 21406 (by decide) (by decide)
  have b82 : Covered A 82 L (2^24969) := ascend_pow A mono add b81 3567 24969 (by decide) (by decide)
  have b83 : Covered A 83 L (2^29127) := ascend_pow A mono add b82 4161 29127 (by decide) (by decide)
  have b84 : Covered A 84 L (2^33978) := ascend_pow A mono add b83 4854 33978 (by decide) (by decide)
  have b85 : Covered A 85 L (2^39634) := ascend_pow A mono add b84 5662 39634 (by decide) (by decide)
  have b86 : Covered A 86 L (2^46235) := ascend_pow A mono add b85 6605 46235 (by decide) (by decide)
  have b87 : Covered A 87 L (2^53935) := ascend_pow A mono add b86 7705 53935 (by decide) (by decide)
  have b88 : Covered A 88 L (2^62916) := ascend_pow A mono add b87 8988 62916 (by decide) (by decide)
  have b89 : Covered A 89 L (2^73395) := ascend_pow A mono add b88 10485 73395 (by decide) (by decide)
  have b90 : Covered A 90 L (2^85624) := ascend_pow A mono add b89 12232 85624 (by decide) (by decide)
  have b91 : Covered A 91 L (2^99890) := ascend_pow A mono add b90 14270 99890 (by decide) (by decide)
  have b92 : Covered A 92 L (2^116529) := ascend_pow A mono add b91 16647 116529 (by decide) (by decide)
  have b93 : Covered A 93 L (2^135947) := ascend_pow A mono add b92 19421 135947 (by decide) (by decide)
  have b94 : Covered A 94 L (2^158599) := ascend_pow A mono add b93 22657 158599 (by decide) (by decide)
  have b95 : Covered A 95 L (2^185024) := ascend_pow A mono add b94 26432 185024 (by decide) (by decide)
  have b96 : Covered A 96 L (2^215852) := ascend_pow A mono add b95 30836 215852 (by decide) (by decide)
  have b97 : Covered A 97 L (2^251818) := ascend_pow A mono add b96 35974 251818 (by decide) (by decide)
  have b98 : Covered A 98 L (2^293783) := ascend_pow A mono add b97 41969 293783 (by decide) (by decide)
  have b99 : Covered A 99 L (2^342741) := ascend_pow A mono add b98 48963 342741 (by decide) (by decide)
  have b100 : Covered A 100 L (2^399861) := ascend_pow A mono add b99 57123 399861 (by decide) (by decide)
  have b101 : Covered A 101 L (2^466501) := ascend_pow A mono add b100 66643 466501 (by decide) (by decide)
  have b102 : Covered A 102 L (2^544243) := ascend_pow A mono add b101 77749 544243 (by decide) (by decide)
  have b103 : Covered A 103 L (2^634942) := ascend_pow A mono add b102 90706 634942 (by decide) (by decide)
  have b104 : Covered A 104 L (2^740761) := ascend_pow A mono add b103 105823 740761 (by decide) (by decide)
  have b105 : Covered A 105 L (2^864213) := ascend_pow A mono add b104 123459 864213 (by decide) (by decide)
  have b106 : Covered A 106 L (2^1008245) := ascend_pow A mono add b105 144035 1008245 (by decide) (by decide)
  have b107 : Covered A 107 L (2^1176280) := ascend_pow A mono add b106 168040 1176280 (by decide) (by decide)
  have b108 : Covered A 108 L (2^1372322) := ascend_pow A mono add b107 196046 1372322 (by decide) (by decide)
  have b109 : Covered A 109 L (2^1601033) := ascend_pow A mono add b108 228719 1601033 (by decide) (by decide)
  have b110 : Covered A 110 L (2^1867866) := ascend_pow A mono add b109 266838 1867866 (by decide) (by decide)
  have b111 : Covered A 111 L (2^2179170) := ascend_pow A mono add b110 311310 2179170 (by decide) (by decide)
  have b112 : Covered A 112 L (2^2542358) := ascend_pow A mono add b111 363194 2542358 (by decide) (by decide)
  have b113 : Covered A 113 L (2^2966075) := ascend_pow A mono add b112 423725 2966075 (by decide) (by decide)
  have b114 : Covered A 114 L (2^3460415) := ascend_pow A mono add b113 494345 3460415 (by decide) (by decide)
  have b115 : Covered A 115 L (2^4037145) := ascend_pow A mono add b114 576735 4037145 (by decide) (by decide)
  have b116 : Covered A 116 L (2^4709999) := ascend_pow A mono add b115 672857 4709999 (by decide) (by decide)
  have b117 : Covered A 117 L (2^5494993) := ascend_pow A mono add b116 784999 5494993 (by decide) (by decide)
  have b118 : Covered A 118 L (2^6410817) := ascend_pow A mono add b117 915831 6410817 (by decide) (by decide)
  have b119 : Covered A 119 L (2^7479283) := ascend_pow A mono add b118 1068469 7479283 (by decide) (by decide)
  have b120 : Covered A 120 L (2^8725822) := ascend_pow A mono add b119 1246546 8725822 (by decide) (by decide)
  have b121 : Covered A 121 L (2^10180121) := ascend_pow A mono add b120 1454303 10180121 (by decide) (by decide)
  have b122 : Covered A 122 L (2^11876802) := ascend_pow A mono add b121 1696686 11876802 (by decide) (by decide)
  have b123 : Covered A 123 L (2^13856262) := ascend_pow A mono add b122 1979466 13856262 (by decide) (by decide)
  have b124 : Covered A 124 L (2^16165632) := ascend_pow A mono add b123 2309376 16165632 (by decide) (by decide)
  have b125 : Covered A 125 L (2^18859897) := ascend_pow A mono add b124 2694271 18859897 (by decide) (by decide)
  have b126 : Covered A 126 L (2^22003205) := ascend_pow A mono add b125 3143315 22003205 (by decide) (by decide)
  have b127 : Covered A 127 L (2^25670400) := ascend_pow A mono add b126 3667200 25670400 (by decide) (by decide)
  exact b127


end A252487Research

end

section

namespace A252487Research
open OMA.S_oeis_a252487

theorem at_two : a 2 = 128 := by
  have hne : {k : ℕ | ∃ f : Fin k → ℕ, (∀ i, 0 < f i ∧ f i < 2) ∧ ∑ i, (f i)^7 = 2^7}.Nonempty :=
    ⟨128, fun _ => 1, by simp, by simp⟩
  obtain ⟨f,hf,hs⟩ := Nat.sInf_mem hne
  have h : ∀ i, f i = 1 := fun i => by have := hf i; omega
  simpa [h, a] using hs

theorem bound_from_list {n : ℕ} (l : List ℕ) (hl : l.length ≤ 128)
    (hb : ∀ b ∈ l, 0 < b ∧ b < n) (hs : (l.map (· ^ 7)).sum = n^7) :
    a n ≤ a 2 := by
  rw [at_two]
  apply le_trans (Nat.sInf_le (m:=l.length) (s:={k : ℕ | ∃ f : Fin k → ℕ,
    (∀ i, 0 < f i ∧ f i < n) ∧ ∑ i, (f i)^7 = n^7}) ?_) hl
  refine ⟨l.get, fun i => hb _ (l.get_mem i), ?_⟩
  change (∑ i, ((· ^ 7) ∘ l.get) i) = n^7
  rw [← List.sum_ofFn, ← List.map_ofFn, List.ofFn_get]
  exact hs

theorem catalogue_from_remainder {n : ℕ} (hn : 2 ≤ n) (h : WithPowers 127 (n^7-1)) :
    a n ≤ a 2 := by
  obtain ⟨l,hl,hb,hs⟩ := h
  have hn7 : 0 < n^7 := pow_pos (by omega) _
  apply bound_from_list (1::l)
  · simpa using Nat.succ_le_succ hl
  · intro b hmem
    rcases List.mem_cons.mp hmem with rfl | hm
    · omega
    · refine ⟨hb b hm, ?_⟩
      have hp : b^7 ≤ (l.map (· ^ 7)).sum := List.le_sum_of_mem (List.mem_map.mpr ⟨b,hm,rfl⟩)
      by_contra! bad
      have := Nat.pow_le_pow_left bad 7
      omega
  · simp [hs]; omega

end A252487Research

namespace A252487Research
open OMA.S_oeis_a252487

theorem catalogue_finite_range (n : ℕ) (hn : 2 ≤ n) (hbound : n ≤ 2^3667200) :
    a n ≤ a 2 := by
  apply catalogue_from_remainder hn
  by_cases hsmall : n ≤ 12
  · exact small_powers n hn hsmall
  have hbase : Covered WithPowers 28 39958291 20041709 :=
    fun m hm hm' => finite_seed m hm (by omega)
  have hlarge := ascend_certificate WithPowers (fun _ _ h => more_slots h)
    (fun _ _ _ hb h => by simpa only [Nat.add_comm] using append_power h hb) 39958291 hbase
  apply hlarge
  · have h := Nat.pow_le_pow_left (show 13 ≤ n by omega) 7
    norm_num at h
    omega
  · have power_bound (x e : ℕ) (hx : x ≤ 2^e) : x^7 ≤ 2^(e*7) := by
      rw [Nat.pow_mul]
      exact Nat.pow_le_pow_left hx _
    have exponent_cast (x e e' : ℕ) (h : x^7 ≤ 2^(e*7)) (he : e*7 = e') : x^7 ≤ 2^e' := he ▸ h
    have h := exponent_cast n 3667200 25670400 (power_bound n 3667200 hbound) (by decide)
    exact (Nat.sub_le _ _).trans (h.trans (Nat.le_add_left _ _))

end A252487Research

end

section

open MeasureTheory AddCircle
open scoped BigOperators

namespace A252487Research

private theorem fourier_sum_frequency {ι : Type*} (s : Finset ι)
    (f : ι → ℤ) (t : AddCircle (1 : ℝ)) :
    fourier (∑ i ∈ s, f i) t = ∏ i ∈ s, fourier (f i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, fourier_add, ih]

/-- Orthogonality gives the number of representations for arbitrary, possibly
different, ranges of each seventh-power summand. -/
theorem seventh_power_coefficient {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → Finset ℕ) (N : ℤ) :
    fourierCoeff (T := 1)
        (fun t => ∏ i, ∑ x ∈ R i, fourier ((x : ℤ)^7) t) N =
      (((Fintype.piFinset R).filter (fun x => (∑ i, (x i : ℤ)^7) = N)).card : ℂ) := by
  classical
  let freq (x : ι → ℕ) : ℤ := ∑ i, (x i : ℤ)^7
  have expand : (fun t : AddCircle (1 : ℝ) => ∏ i, ∑ x ∈ R i, fourier ((x : ℤ)^7) t) =
      ∑ x ∈ Fintype.piFinset R, (fourier (freq x) : AddCircle (1 : ℝ) → ℂ) := by
    funext t
    rw [Finset.prod_univ_sum]
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun x _ => (fourier_sum_frequency Finset.univ _ _).symm
  rw [expand, fourierCoeff.sum]
  · simp only [Finset.sum_apply, fourierCoeff_fourier, Pi.single_apply]
    simp [freq, eq_comm]
  · intro x _
    exact (fourier (freq x)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- The interval-integral form used for splitting the circle into major and minor arcs. -/
theorem seventh_power_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → Finset ℕ) (N : ℤ) :
    (∫ u in (0 : ℝ)..1, fourier (-N) (u : AddCircle (1 : ℝ)) *
        ∏ i, ∑ x ∈ R i, fourier ((x : ℤ)^7) (u : AddCircle (1 : ℝ))) =
      (((Fintype.piFinset R).filter (fun x => (∑ i, (x i : ℤ)^7) = N)).card : ℂ) := by
  have h := seventh_power_coefficient R N
  rw [fourierCoeff_eq_intervalIntegral _ _ 0] at h
  simpa only [div_one, one_smul, zero_add, smul_eq_mul] using h


end A252487Research

end

section

open MeasureTheory AddCircle
open scoped BigOperators

namespace A252487Research
open OMA.S_oeis_a252487

/-- Positive Fourier count for any 128 admissible ranges suffices for the catalogue bound. -/
theorem bound_from_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (size : Fintype.card ι = 128) (n : ℕ) (R : ι → Finset ℕ)
    (hr : ∀ i b, b ∈ R i → 0 < b ∧ b < n)
    (hpos : 0 < (∫ u in (0 : ℝ)..1, fourier (-(n : ℤ)^7) (u : AddCircle (1 : ℝ)) *
      ∏ i, ∑ x ∈ R i, fourier ((x : ℤ)^7) (u : AddCircle (1 : ℝ))).re) :
    a n ≤ a 2 := by
  rw [seventh_power_integral R ((n : ℤ)^7)] at hpos
  simp only [Complex.natCast_re, Nat.cast_pos, Finset.card_pos] at hpos
  obtain ⟨f,hf⟩ := hpos
  obtain ⟨hR,hs⟩ := Finset.mem_filter.mp hf
  have hRn := Fintype.mem_piFinset.mp hR
  let e : Fin 128 ≃ ι := (Fintype.equivFinOfCardEq size).symm
  rw [at_two]
  apply Nat.sInf_le (m:=128)
  refine ⟨fun j => f (e j), fun j => hr _ _ (hRn _), ?_⟩
  have hNat : ∑ i, (f i)^7 = n^7 := by exact_mod_cast hs
  exact (e.sum_comp (fun i => (f i)^7)).trans hNat

end A252487Research

end

section

namespace A252487Research

/-- Binary exponents of the successively shorter intervals, indexed from zero. -/
def widthExp (e : ℕ) : ℕ → ℕ
  | 0 => e-5
  | i+1 => 6 * widthExp e i / 7 - 3

def dyadicWidth (P i : ℕ) : ℕ :=
  let e := widthExp P.log2 i
  if e = 0 then 0 else 2^e

theorem binary_step (P i : ℕ) :
    (8*dyadicWidth P (i+1))^7 ≤ (dyadicWidth P i)^6 := by
  let e := widthExp P.log2 i
  let f := 6*e/7-3
  change (8*(if f = 0 then 0 else 2^f))^7 ≤ (if e = 0 then 0 else 2^e)^6
  by_cases hz : f = 0
  · simp [hz]
  have he : e ≠ 0 := by intro h; simp [f,h] at hz
  rw [if_neg hz, if_neg he]
  have hpow (x y : ℕ) (h : (3+y)*7 ≤ x*6) :
      (8*2^y)^7 ≤ (2^x)^6 := by
    change (2^3*2^y)^7 ≤ (2^x)^6
    rw [← pow_add, ← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) h
  apply hpow
  dsimp [f] at *
  omega

private theorem widthExp_mono (i : ℕ) : Monotone fun e => widthExp e i := by
  induction i with
  | zero => intro e f h; simp [widthExp]; omega
  | succ i ih =>
    intro e f h
    have h' := ih h
    simp only [widthExp]
    dsimp only at h'
    omega

private theorem widthExp_antitone (e : ℕ) : Antitone (widthExp e) := by
  apply antitone_nat_of_succ_le
  intro i
  simp only [widthExp]
  omega

theorem binary_lower {P i : ℕ} (hP : 2^3667200 ≤ P) (hi : i < 32) :
    2^30807 ≤ dyadicWidth P i := by
  have hp : P ≠ 0 := by
    intro h
    have h' : 0 < (2:ℕ)^3667200 := pow_pos (by decide) _
    omega
  have he := (Nat.le_log2 hp).mpr hP
  have hx := (widthExp_mono 31) he
  have hy := widthExp_antitone P.log2 (show i ≤ 31 by omega)
  have hc : widthExp 3667200 31 = 30807 := by decide +kernel
  change widthExp 3667200 31 ≤ widthExp P.log2 31 at hx
  rw [hc] at hx
  have hz : 30807 ≤ widthExp P.log2 i := hx.trans hy
  unfold dyadicWidth
  rw [if_neg (by omega)]
  exact Nat.pow_le_pow_right (by decide) hz

end A252487Research

namespace A252487Research

private theorem exp_upper (e i : ℕ) : 7^i * widthExp e i ≤ 6^i * e := by
  induction i with
  | zero => simp [widthExp]
  | succ i ih =>
    have step : 7 * widthExp e (i+1) ≤ 6 * widthExp e i := by
      simp only [widthExp]; omega
    calc
      7^(i+1) * widthExp e (i+1) = 7^i * (7 * widthExp e (i+1)) := by ring
      _ ≤ 7^i * (6 * widthExp e i) := Nat.mul_le_mul_left _ step
      _ = 6 * (7^i * widthExp e i) := by ring
      _ ≤ 6 * (6^i * e) := Nat.mul_le_mul_left _ ih
      _ = 6^(i+1) * e := by ring

private theorem telescope_exp (e k : ℕ) :
    7 * widthExp e 0 ≤ (∑ i ∈ Finset.range k, widthExp e i) + 7 * widthExp e k + 27*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step : 6 * widthExp e k ≤ 7 * widthExp e (k+1) + 27 := by
      simp only [widthExp]; omega
    rw [Finset.sum_range_succ]
    omega

theorem total_binary_exponent (e : ℕ) :
    347 * e ≤ 50 * (∑ i ∈ Finset.range 32, widthExp e i) + 45000 := by
  have h := exp_upper e 32
  have h' := telescope_exp e 32
  rw [show widthExp e 0 = e-5 from rfl] at h'
  norm_num1 at h
  omega

end A252487Research

namespace A252487Research

theorem binary_size_upper (P i : ℕ) : 32 * dyadicWidth P i ≤ P := by
  let e := P.log2
  have hi := widthExp_antitone e (Nat.zero_le i)
  change widthExp e i ≤ e-5 at hi
  change 32*(if widthExp e i = 0 then 0 else 2^widthExp e i) ≤ P
  split_ifs with h
  · simp
  have he : widthExp e i+5 ≤ e := by omega
  have hp : P ≠ 0 := by
    rintro rfl
    change widthExp 0 i + 5 ≤ 0 at he
    omega
  calc
    32 * 2^widthExp e i = 2^(widthExp e i + 5) := by rw [pow_add]; omega
    _ ≤ 2^e := Nat.pow_le_pow_right (by decide) he
    _ ≤ P := Nat.log2_self_le hp

end A252487Research

end

section

open MeasureTheory AddCircle
open scoped BigOperators

namespace A252487Research
open OMA.S_oeis_a252487

abbrev RangeIndex := Fin 64 ⊕ (Fin 32 × Fin 2)

def rangeSet (P : ℕ) : RangeIndex → Finset ℕ
  | .inl _ => Finset.Ico 1 P
  | .inr (i,_) => Finset.Ico (dyadicWidth P i.val) (2 * dyadicWidth P i.val)

noncomputable def representationIntegral (P : ℕ) : ℂ :=
  ∫ u in (0 : ℝ)..1, fourier (-(P : ℤ)^7) (u : AddCircle (1 : ℝ)) *
    ∏ i, ∑ x ∈ rangeSet P i, fourier ((x : ℤ)^7) (u : AddCircle (1 : ℝ))

theorem catalogue_from_positive_integrals
    (positive : ∀ P : ℕ, 2^3667200 ≤ P → 0 < (representationIntegral P).re) :
    ∀ n : ℕ, 2 ≤ n → a n ≤ a 2 := by
  intro n hn
  by_cases h : n ≤ 2^3667200
  · exact catalogue_finite_range _ hn h
  have hp : 2^3667200 ≤ n := (Nat.le_of_lt (Nat.lt_of_not_ge h))
  refine bound_from_integral (ι:=RangeIndex) (by simp [RangeIndex]) n (rangeSet n) ?_ (positive n hp)
  intro i b hb
  cases i with
  | inl j => exact Finset.mem_Ico.mp hb
  | inr j =>
    rcases j with ⟨j,k⟩
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hb
    have hu := binary_size_upper n j.val
    have hl := binary_lower hp j.isLt
    have hz : 0 < (2 : ℕ)^30807 := pow_pos (by decide) _
    exact ⟨hz.trans_le (hl.trans lo), by omega⟩

end A252487Research

end

section

open MeasureTheory Finset AddCircle
open scoped BigOperators

namespace A252487Research

def slotWidth (P : ℕ) : RangeIndex → ℕ
  | .inl _ => P
  | .inr (i,_) => dyadicWidth P i

noncomputable def slotSum (P : ℕ) (i : RangeIndex) (α : ℝ) : ℂ :=
  (∑ x ∈ rangeSet P i, fourier ((x:ℤ)^7) (α:AddCircle (1:ℝ)))/(slotWidth P i : ℂ)

noncomputable def slotIntegral (P : ℕ) (t : ℝ) : RangeIndex → ℂ
  | .inl _ => broadIntegral t
  | .inr (i,_) => smallIntegral P (dyadicWidth P i) t

private theorem slot_width_bounds {P : ℕ} (hp : 2^3667200 ≤ P) (i : RangeIndex) :
    2^30807 ≤ slotWidth P i ∧ slotWidth P i ≤ P := by
  cases i with
  | inl _ =>
    exact ⟨(Nat.pow_le_pow_right (by decide) (by decide : 30807≤3667200)).trans hp, le_rfl⟩
  | inr j =>
    rcases j with ⟨j,k⟩
    have hi := binary_size_upper P j.val
    exact ⟨binary_lower hp j.isLt, by change dyadicWidth P _ ≤ P; omega⟩

theorem slot_sum_norm (P : ℕ) (i : RangeIndex) (α : ℝ) : ‖slotSum P i α‖ ≤ 1 := by
  by_cases hz : slotWidth P i = 0
  · simp [slotSum,hz]
  have hcard : (rangeSet P i).card ≤ slotWidth P i := by
    cases i with
    | inl _ => simp [rangeSet, slotWidth, Nat.card_Ico]
    | inr j =>
      rcases j with ⟨j,k⟩
      simp only [rangeSet,slotWidth,Nat.card_Ico]; omega
  rw [slotSum, norm_div,Complex.norm_natCast]
  apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hz : 0 < (slotWidth P i:ℝ))).mpr
  calc
    _ ≤ ∑ x ∈ rangeSet P i, ‖fourier ((x:ℤ)^7) (α:AddCircle (1:ℝ))‖ := norm_sum_le _ _
    _ = ((rangeSet P i).card:ℝ) := by
      have hnorm (x : ℕ) : ‖fourier ((x:ℤ)^7) (α:AddCircle (1:ℝ))‖=1 := Circle.norm_coe _
      simp only [hnorm,sum_const,nsmul_eq_mul,mul_one]
    _ ≤ _ := by simpa using (show ((rangeSet P i).card:ℝ) ≤ slotWidth P i by exact_mod_cast hcard)

theorem slot_integral_norm (P : ℕ) (t : ℝ) (i : RangeIndex) : ‖slotIntegral P t i‖ ≤ 1 := by
  cases i with
  | inl _ =>
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=1)
      (fun (x:ℝ) _ => (Complex.norm_exp_I_mul_ofReal (2*Real.pi*t*x^7)).le)).trans
    norm_num
  | inr j =>
    rcases j with ⟨j,k⟩
    let X := dyadicWidth P j
    change ‖(∫ x in (X:ℝ)..2*X, phase7 (t/(P:ℝ)^7) x)/(X:ℂ)‖ ≤ _
    by_cases hz : X=0
    · simp [hz]
    rw [norm_div,Complex.norm_natCast]
    apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hz : 0<(X:ℝ))).mpr
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=1)
      (fun (x:ℝ) _ => (Complex.norm_exp_I_mul_ofReal (2*Real.pi*(t/(P:ℝ)^7)*x^7)).le)).trans
    rw [show 2*(X:ℝ)-(X:ℝ)=X by ring,abs_of_nonneg (Nat.cast_nonneg X)]

theorem slot_weyl_approx {P : ℕ} (hp : 2^3667200 ≤ P) (q a : ℕ) (hq : 0<q)
    (t : ℝ) (i : RangeIndex) :
    ‖slotSum P i ((a:ℝ)/q+t/(P:ℝ)^7)-seventhB q a*slotIntegral P t i‖ ≤
        ((q:ℝ)*(3+24*|t|))/(slotWidth P i:ℝ) := by
  rw [← completeSeventh_eq]
  have q1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hpi : 2*Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
  have numerator : 1+2*(q:ℝ)+(2*q+1)*(2*Real.pi)*|t| ≤ q*(3+24*|t|) := by
    have u1 : 2*(q:ℝ)+1 ≤ 3*q := by linarith
    have u2 := mul_le_mul u1 hpi (by positivity : 0≤2*Real.pi) (by positivity : 0≤3*(q:ℝ))
    nlinarith [mul_le_mul_of_nonneg_right u2 (abs_nonneg t)]
  cases i with
  | inl _ =>
    have ppos : 0<P := (pow_pos (by decide) _).trans_le hp
    exact (broad_weyl_approx P q a t hq ppos).trans (div_le_div_of_nonneg_right numerator (by positivity))
  | inr j =>
    rcases j with ⟨j,k⟩
    have x0 : 0<dyadicWidth P j := (pow_pos (by decide) _).trans_le (binary_lower hp j.isLt)
    have hXP := binary_size_upper P j.val
    apply (small_weyl_approx P (dyadicWidth P j) q a t hq x0 (by omega)).trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith

private theorem prod_lipschitz {ι : Type*} (s : Finset ι) (f g : ι → ℂ) (E : ℝ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) (hg : ∀ i ∈ s, ‖g i‖ ≤ 1)
    (he : ∀ i ∈ s, ‖f i-g i‖ ≤ E) :
    ‖(∏ i ∈ s, f i)-(∏ i ∈ s, g i)‖ ≤ s.card*E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [prod_insert hj, prod_insert hj,card_insert_of_notMem hj, Nat.cast_add_one]
    have F := hf j (mem_insert_self _ _)
    have H := he j (mem_insert_self _ _)
    have G : ‖∏ i ∈ s, g i‖ ≤ 1 := by
      rw [norm_prod]; apply prod_le_one (fun i _ => norm_nonneg _)
      exact fun i hi => hg i (mem_insert_of_mem hi)
    have L := ih (fun i hi => hf i (mem_insert_of_mem hi)) (fun i hi => hg i (mem_insert_of_mem hi))
      (fun i hi => he i (mem_insert_of_mem hi))
    rw [show f j*(∏ i ∈ s, f i)-g j*(∏ i ∈ s, g i) =
      f j*((∏ i ∈ s, f i)-(∏ i ∈ s, g i))+(f j-g j)*(∏ i ∈ s,g i) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    have hL := mul_le_mul_of_nonneg_right F (norm_nonneg ((∏ i ∈ s,f i)-(∏ i ∈ s,g i)))
    have hG := mul_le_mul_of_nonneg_left G (norm_nonneg (f j-g j))
    linarith

/-- Core approximation for the entire normalized product on its rational arc. -/
theorem core_product_approx {P : ℕ} (hp : 2^3667200≤P) (q a : ℕ) (hq : 0<q) (t : ℝ) :
    ‖(∏ i, slotSum P i ((a:ℝ)/q+t/(P:ℝ)^7))-
      (seventhB q a)^128*(∏ i, slotIntegral P t i)‖ ≤
      128*((q:ℝ)*(3+24*|t|)/(2:ℝ)^30807) := by
  have hcard : Fintype.card RangeIndex = 128 := by simp [RangeIndex]
  have hsum := prod_lipschitz (univ : Finset RangeIndex)
    (fun i => slotSum P i ((a:ℝ)/q+t/(P:ℝ)^7)) (fun i => seventhB q a*slotIntegral P t i)
    ((q:ℝ)*(3+24*|t|)/(2:ℝ)^30807) (fun i _ => slot_sum_norm _ _ _) (by
      intro i _
      rw [norm_mul, ← completeSeventh_eq]
      exact mul_le_one₀ (completeSeventh_norm q a hq) (norm_nonneg _) (slot_integral_norm P t i)) (by
      intro i _
      apply (slot_weyl_approx hp q a hq t i).trans
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact_mod_cast (slot_width_bounds hp i).1)
  simpa only [prod_mul_distrib, prod_const, card_univ,hcard,Nat.cast_ofNat] using hsum



private theorem power64_split {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    (a+b)^64 ≤ 2^64*(a^64+b^64) := by
  rcases le_total a b with h|h
  · calc
      (a+b)^64 ≤ (2*b)^64 := by gcongr; linarith
      _ = 2^64*b^64 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg ha _)) (by positivity)
  · calc
      (a+b)^64 ≤ (2*a)^64 := by gcongr; linarith
      _ = 2^64*a^64 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg hb _)) (by positivity)

/-- Away from the core, the 64 broad factors alone give integrable decay. -/
theorem outer_product_bound {P : ℕ} (hp : 2^3667200≤P) (q a : ℕ) (hq : 0<q) (t : ℝ) :
    ‖∏ i, slotSum P i ((a:ℝ)/q+t/(P:ℝ)^7)‖ ≤ 2^64 *
      (‖seventhB q a‖^64 * ‖broadIntegral t‖^64 +
        (((q:ℝ)*(3+24*|t|))/(P:ℝ))^64) := by
  let α : ℝ := (a:ℝ)/q+t/(P:ℝ)^7
  let A := slotSum P (.inl 0) α
  let B := seventhB q a*broadIntegral t
  let E := ((q:ℝ)*(3+24*|t|))/(P:ℝ)
  have e0 : 0≤E := by dsimp [E]; positivity
  have H : ‖A-B‖≤E := slot_weyl_approx hp q a hq t (.inl 0)
  have H' : ‖A‖≤‖B‖+E := by
    have h := norm_add_le (A-B) B
    rw [sub_add_cancel] at h; linarith
  have K := power64_split (norm_nonneg B) e0
  rw [← mul_pow, ← norm_mul]
  change ‖∏ i, slotSum P i α‖ ≤ 2^64*(‖B‖^64+E^64)
  apply le_trans _ ((pow_le_pow_left₀ (norm_nonneg A) H' 64).trans K)
  rw [Fintype.prod_sum_type, norm_mul]
  have U : (∏ i : Fin 64, slotSum P (.inl i) α) = A^64 := by
    change (∏ _i : Fin 64, A) = A^64
    simp
  rw [U, norm_pow]
  have V : ‖∏ i : Fin 32 × Fin 2, slotSum P (.inr i) α‖ ≤ 1 := by
    rw [norm_prod]
    exact prod_le_one (fun i _ => norm_nonneg _) (fun i _ => slot_sum_norm _ _ _)
  simpa using mul_le_mul_of_nonneg_left V (pow_nonneg (norm_nonneg A) 64)


end A252487Research

end

section

open MeasureTheory Finset AddCircle Set
open scoped BigOperators

namespace A252487Research

noncomputable def charE (u : ℝ) : ℂ := Complex.exp (Complex.I*(2*Real.pi*u : ℝ))
noncomputable def normalizedIntegrand (P : ℕ) (α : ℝ) : ℂ :=
  charE (-(P:ℝ)^7*α) * ∏ i, slotSum P i α
noncomputable def archFactor (P : ℕ) (t : ℝ) : ℂ :=
  charE (-t) * ∏ i, slotIntegral P t i
noncomputable def arithFactor (P q a : ℕ) : ℂ :=
  charE (-(P:ℝ)^7*(a:ℝ)/q) * (seventhB q a)^128

theorem normalized_continuous (P : ℕ) : Continuous (normalizedIntegrand P) := by
  unfold normalizedIntegrand slotSum charE
  apply Continuous.mul (by fun_prop)
  apply continuous_finsetProd
  intro i _
  apply Continuous.div_const
  apply continuous_finsetSum
  intro x _
  simp only [fourier_coe_apply]
  fun_prop

theorem arch_continuous (P : ℕ) : Continuous (archFactor P) := by
  unfold archFactor charE
  apply Continuous.mul (by fun_prop)
  apply continuous_finsetProd
  intro i _
  cases i with
  | inl i =>
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    change Continuous (fun p : ℝ × ℝ => Complex.exp (Complex.I*(2*Real.pi*p.1*p.2^7:ℝ)))
    fun_prop
  | inr j =>
    rcases j with ⟨j,k⟩
    apply Continuous.div_const
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    change Continuous (fun p : ℝ × ℝ => Complex.exp (Complex.I*(2*Real.pi*(p.1/(P:ℝ)^7)*p.2^7:ℝ)))
    fun_prop

theorem core_point_error {P : ℕ} (hp : 2^3667200≤P) (q a : ℕ) (hq : 0<q) (t : ℝ) :
    ‖normalizedIntegrand P ((a:ℝ)/q+t/(P:ℝ)^7)-arithFactor P q a*archFactor P t‖ ≤
      128*((q:ℝ)*(3+24*|t|)/(2:ℝ)^30807) := by
  have hp0 : 0 < P := (pow_pos (by decide) _).trans_le hp
  have hp' : (P:ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  have he : charE (-(P:ℝ)^7*((a:ℝ)/q+t/(P:ℝ)^7)) =
      charE (-(P:ℝ)^7*a/q)*charE (-t) := by
    unfold charE
    rw [← Complex.exp_add]
    congr 1; push_cast; field_simp; ring
  rw [normalizedIntegrand, he, arithFactor, archFactor]
  rw [show ∀ z u A B C : ℂ, z*u*A-(z*B)*(u*C)=(z*u)*(A-B*C) by intros; ring]
  rw [norm_mul,norm_mul,show ∀ u, ‖charE u‖=1 from fun u => Complex.norm_exp_I_mul_ofReal _,
    show ∀ u, ‖charE u‖=1 from fun u => Complex.norm_exp_I_mul_ofReal _,one_mul,one_mul]
  exact core_product_approx hp q a hq t

/-- Integrate the approximation on one core rectangle in scaled coordinates. -/
theorem core_arc_error {P : ℕ} (hp : 2^3667200≤P) (q a : ℕ) (hq : 0<q) (T : ℝ) (hT : 0≤T) :
    ‖(∫ t in -T..T, normalizedIntegrand P ((a:ℝ)/q+t/(P:ℝ)^7)) -
      arithFactor P q a*(∫ t in -T..T, archFactor P t)‖ ≤
        128*((q:ℝ)*(3+24*T)/(2:ℝ)^30807)*(2*T) := by
  rw [← intervalIntegral.integral_const_mul]
  have ifn : IntervalIntegrable (fun t:ℝ => normalizedIntegrand P ((a:ℝ)/q+t/(P:ℝ)^7)) volume (-T) T :=
    ((normalized_continuous P).comp (by fun_prop : Continuous
      (fun t : ℝ => (a:ℝ)/q+t/(P:ℝ)^7))).intervalIntegrable _ _
  have ign : IntervalIntegrable (fun t:ℝ => arithFactor P q a*archFactor P t) volume (-T) T :=
    ((arch_continuous P).const_mul _).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub ifn ign]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun t : ℝ =>
    normalizedIntegrand P ((a:ℝ)/q+t/(P:ℝ)^7)-arithFactor P q a*archFactor P t)
    (a := -T) (b:=T) (C:= 128*((q:ℝ)*(3+24*T)/(2:ℝ)^30807)) (by
      intro t ht
      rw [uIoc_of_le (by linarith)] at ht
      apply (core_point_error hp q a hq t).trans
      have hh := abs_le.mpr ⟨ht.1.le,ht.2⟩
      gcongr)
  simpa only [sub_neg_eq_add, ← two_mul, abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) hT)] using h



/-- Admissible reduced centers of denominator at most Q on one period. -/
def centers (Q : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 Q) ×ˢ (Finset.range Q)).filter fun p => p.2 < p.1 ∧ p.2.Coprime p.1

theorem centers_card (Q : ℕ) : (centers Q).card ≤ Q^2 := by
  exact (card_filter_le _ _).trans (by simp [Nat.card_Icc,pow_two])

noncomputable def coreMass (P Q : ℕ) (T : ℝ) : ℂ := ∑ p ∈ centers Q,
    ∫ t in -T..T, normalizedIntegrand P ((p.2:ℝ)/p.1+t/(P:ℝ)^7)

theorem core_mass_error {P : ℕ} (hp : 2^3667200≤P) (Q : ℕ) (T : ℝ) (hT : 0≤T) :
    ‖coreMass P Q T -
      (∑ p ∈ centers Q, arithFactor P p.1 p.2)*(∫ t in -T..T, archFactor P t)‖ ≤
      (Q:ℝ)^2*(128*((Q:ℝ)*(3+24*T)/(2:ℝ)^30807)*(2*T)) := by
  rw [coreMass, sum_mul, ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  let E : ℝ := 128*((Q:ℝ)*(3+24*T)/(2:ℝ)^30807)*(2*T)
  have he : 0≤E := by dsimp [E]; positivity
  calc
    _ ≤ ∑ _p ∈ centers Q, E := by
      apply sum_le_sum; intro p h
      obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1
      have H := core_arc_error hp p.1 p.2 lo T hT
      apply H.trans
      dsimp [E]; gcongr
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast centers_card Q) he

/-- Number of summands before division by the powers of the interval lengths. -/
noncomputable def slotVolume (P : ℕ) : ℝ := ∏ i, (slotWidth P i:ℝ)

theorem slot_volume_pos {P : ℕ} (hp : 2^3667200≤P) : 0 < slotVolume P := by
  apply Finset.prod_pos
  intro i _
  cases i with
  | inl j => exact_mod_cast (pow_pos (by decide) _).trans_le hp
  | inr j =>
    rcases j with ⟨j,k⟩
    exact_mod_cast (pow_pos (by decide) _).trans_le (binary_lower hp j.isLt)

/-- Recover the unnormalized catalogue integral on any shifted unit interval. -/
theorem shifted_representation_integral {P : ℕ} (hp : 2^3667200≤P) (s : ℝ) :
    representationIntegral P = (slotVolume P:ℂ) * ∫ u in s..s+1, normalizedIntegrand P u := by
  let c := fun t : AddCircle (1:ℝ) => ∏ i, ∑ x ∈ rangeSet P i, fourier ((x:ℤ)^7) t
  have shift (d : ℝ) := fourierCoeff_eq_intervalIntegral c ((P:ℤ)^7) d
  have h := (shift 0).symm.trans (shift s)
  simp only [div_one, one_smul,zero_add,smul_eq_mul] at h
  change (∫ t in (0:ℝ)..1, fourier (-(P:ℤ)^7) (t:AddCircle (1:ℝ))*c t) = _
  rw [h, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u _
  change fourier (-(P:ℤ)^7) (u:AddCircle (1:ℝ))*(∏ i, _) = _
  have ch : fourier (-(P:ℤ)^7) (u:AddCircle (1:ℝ)) = charE (-(P:ℝ)^7*u) := by
    rw [fourier_coe_apply]; dsimp [charE]; congr 1; push_cast; ring
  unfold normalizedIntegrand slotSum slotVolume
  dsimp only
  rw [Complex.ofReal_prod, Finset.prod_div_distrib, ch]
  push_cast
  have nonzero : (∏ i, (slotWidth P i : ℂ)) ≠ 0 := by
    have z := Complex.ofReal_ne_zero.mpr (slot_volume_pos hp).ne'
    simpa only [slotVolume, Complex.ofReal_prod, Complex.ofReal_natCast] using z
  field_simp


end A252487Research

end

section

open MeasureTheory Set

namespace A252487Research

/-- A last seventh power can hit a target anywhere in [1/4,1] with a controlled width. -/
theorem seventh_window (A z : ℝ) (hA : 1 ≤ A) (hz : z ∈ Icc (1/4 : ℝ) 1) :
    ∃ l r : ℝ, 0 ≤ l ∧ r ≤ 1 ∧ r-l = 1/(7*A) ∧
      ∀ x ∈ Icc l r, |z-x^7| ≤ 1/A := by
  have hz0 : 0 ≤ z := by linarith [hz.1]
  let r := z ^ (1/7 : ℝ)
  have hr0 : 0 ≤ r := Real.rpow_nonneg hz0 _
  have hr1 : r ≤ 1 := Real.rpow_le_one hz0 hz.2 (by norm_num)
  have hr7 : r^7=z := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz0]
    norm_num
  have hzr : z ≤ r := by
    calc
      z = r^7 := hr7.symm
      _ ≤ r^1 := pow_le_pow_of_le_one hr0 hr1 (by decide)
      _ = r := pow_one _
  have hA0 : 0 < A := by linarith
  have hw : 1/(7*A) ≤ 1/4 := by
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    linarith
  refine ⟨r-1/(7*A), r, by linarith [hz.1], hr1, by ring, ?_⟩
  intro x hx
  have hx0 : 0 ≤ x := by linarith [hx.1,hz.1]
  have hx1 : x ≤ 1 := hx.2.trans hr1
  rw [← hr7, abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hx0 hx.2 7))]
  have hfac : r^7-x^7=(r-x)*((∑ i ∈ Finset.range 7, r^(6-i)*x^i)) := by
    simp [Finset.sum_range_succ]; ring
  rw [hfac]
  have hsum : (∑ i ∈ Finset.range 7, r^(6-i)*x^i) ≤ 7 := by
    calc
      _ ≤ ∑ _i ∈ Finset.range 7, (1:ℝ) := Finset.sum_le_sum (fun i _ => mul_le_one₀
        (pow_le_one₀ hr0 hr1) (pow_nonneg hx0 _) (pow_le_one₀ hx0 hx1))
      _ = 7 := by simp
  calc
    _ ≤ (r-x)*7 := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hx.2)
    _ ≤ (1/(7*A))*7 := by apply mul_le_mul_of_nonneg_right _ (by norm_num); linarith [hx.1]
    _ = 1/A := by field_simp

end A252487Research

namespace A252487Research

theorem gaussian_last_coordinate (A z : ℝ) (hA : 1 ≤ A) (hz : z ∈ Icc (1/4 : ℝ) 1) :
    Real.exp (-Real.pi)/7 ≤
      ∫ x in (0 : ℝ)..1, A*Real.exp (-Real.pi*(A*(z-x^7))^2) := by
  obtain ⟨l,r,hl,hr,hlen,hclose⟩ := seventh_window A z hA hz
  have hA0 : 0 < A := by linarith
  have hlr : l ≤ r := by
    have hw : 0 < 1/(7*A) := by positivity
    linarith
  let f := fun x : ℝ => A*Real.exp (-Real.pi*(A*(z-x^7))^2)
  have cf : Continuous f := by dsimp [f]; fun_prop
  calc
    _ = (r-l)*(A*Real.exp (-Real.pi)) := by rw [hlen]; field_simp
    _ = ∫ _x in l..r, (A*Real.exp (-Real.pi)) := by simp [smul_eq_mul]; ring
    _ ≤ ∫ x in l..r, f x := by
      apply intervalIntegral.integral_mono_on hlr intervalIntegrable_const (cf.intervalIntegrable ..)
      intro x hx
      have hc := hclose x hx
      have hsq : (A*(z-x^7))^2 ≤ 1 := by
        have h : |A*(z-x^7)| ≤ 1 := by
          rw [abs_mul, abs_of_pos hA0]
          calc
            _ ≤ A*(1/A) := mul_le_mul_of_nonneg_left hc hA0.le
            _ = 1 := by field_simp
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
      apply mul_le_mul_of_nonneg_left _ hA0.le
      apply Real.exp_le_exp.mpr
      nlinarith [Real.pi_pos]
    _ ≤ ∫ x in (0:ℝ)..1, f x := intervalIntegral.integral_mono_interval hl hlr hr
      (Filter.Eventually.of_forall (fun x => by dsimp [f]; positivity)) (cf.intervalIntegrable ..)

end A252487Research

end

section

open MeasureTheory Set
open scoped unitInterval BigOperators

namespace A252487Research

abbrev SmallIndex := Fin 32 × Fin 2
abbrev BoxPoint := (Fin 63 → I) × (SmallIndex → I)

private noncomputable def halfUnit : I := ⟨1/2,by constructor <;> norm_num⟩
private noncomputable def corner : Set BoxPoint :=
  (univ.pi (fun _ : Fin 63 => Iic halfUnit)) ×ˢ univ

private theorem corner_measurable : MeasurableSet corner :=
  (MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Iic)).prod MeasurableSet.univ

private theorem corner_volume : (volume : Measure BoxPoint).real corner = (1/2:ℝ)^63 := by
  rw [measureReal_def]
  change ((volume.prod volume) ((univ.pi fun _ : Fin 63 => Iic halfUnit) ×ˢ univ)).toReal = _
  rw [Measure.prod_prod, measure_univ, mul_one]
  change ((Measure.pi fun _ : Fin 63 => (volume : Measure I)) (univ.pi fun _ => Iic halfUnit)).toReal = _
  rw [Measure.pi_pi]
  simp [halfUnit]

noncomputable def residual (c : SmallIndex → ℝ) (w : BoxPoint) : ℝ :=
  1 - ∑ i, ((w.1 i : I):ℝ)^7 - ∑ j, (c j*(1+((w.2 j : I):ℝ)))^7

private theorem residual_corner (c : SmallIndex → ℝ) (hc : ∀ j, c j ∈ Icc 0 (1/32 : ℝ))
    {w : BoxPoint} (hw : w ∈ corner) : residual c w ∈ Icc (1/4:ℝ) 1 := by
  have h₁ : ∀ i, ((w.1 i : I):ℝ) ≤ 1/2 := fun i => hw.1 i (mem_univ _)
  have h₂ : ∀ j, c j*(1+((w.2 j : I):ℝ)) ∈ Icc 0 (1/16:ℝ) := by
    intro j
    have h := hc j
    have hh := (w.2 j).property
    constructor
    · exact mul_nonneg h.1 (by linarith [hh.1])
    · calc
        _ ≤ (1/32:ℝ)*2 := mul_le_mul h.2 (by linarith [hh.2]) (by linarith [hh.1]) (by norm_num)
        _ = _ := by norm_num
  have h₃ := Finset.sum_le_sum (s:=Finset.univ) fun i _ => pow_le_pow_left₀ (w.1 i).property.1 (h₁ i) 7
  have h₄ := Finset.sum_le_sum (s:=Finset.univ) fun j _ => pow_le_pow_left₀ (h₂ j).1 (h₂ j).2 7
  norm_num at h₃ h₄
  dsimp [residual]
  constructor
  · linarith
  · have ha : 0 ≤ ∑ i, ((w.1 i : I):ℝ)^7 := Finset.sum_nonneg fun i _ => pow_nonneg (w.1 i).property.1 _
    have hb : 0 ≤ ∑ j, (c j*(1+((w.2 j : I):ℝ)))^7 :=
      Finset.sum_nonneg fun j _ => pow_nonneg (h₂ j).1 _
    linarith

end A252487Research

namespace A252487Research

theorem gaussian_box_mass (c : SmallIndex → ℝ) (hc : ∀ j, c j ∈ Icc 0 (1/32:ℝ))
    (A : ℝ) (hA : 1 ≤ A) :
    (1/2:ℝ)^63 * (Real.exp (-Real.pi)/7) ≤ ∫ w : BoxPoint, ∫ x in (0:ℝ)..1,
      A*Real.exp (-Real.pi*(A*(residual c w-x^7))^2) := by
  let f := fun w : BoxPoint => ∫ x in (0:ℝ)..1,
    A*Real.exp (-Real.pi*(A*(residual c w-x^7))^2)
  have hf : Continuous f := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    dsimp [Function.uncurry,residual]
    fun_prop
  have hi : Integrable f := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h₀ (w : BoxPoint) : 0 ≤ f w := intervalIntegral.integral_nonneg (by norm_num)
    (fun x _ => mul_nonneg (by linarith) (Real.exp_pos _).le)
  calc
    _ = (volume : Measure BoxPoint).real corner • (Real.exp (-Real.pi)/7) := by
      rw [corner_volume, smul_eq_mul]
    _ ≤ ∫ w in corner, f w := setIntegral_ge_of_const_le corner_measurable (measure_ne_top _ _)
      (fun w hw => gaussian_last_coordinate _ _ hA (residual_corner c hc hw)) hi.integrableOn
    _ ≤ ∫ w, f w := setIntegral_le_integral hi (Filter.Eventually.of_forall h₀)

end A252487Research

end

section

open MeasureTheory

namespace A252487Research

noncomputable def phase (t x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (2 * Real.pi * x : ℝ) * t)

noncomputable def damp (A t : ℝ) : ℝ := Real.exp (-Real.pi*(t/A)^2)

theorem gaussian_transform (A x : ℝ) (hA : 0 < A) :
    (∫ t : ℝ, phase t x * (damp A t : ℂ)) =
      (A * Real.exp (-Real.pi*(A*x)^2) : ℝ) := by
  let g : ℝ → ℂ := fun u =>
    Complex.exp (Complex.I * (2*Real.pi*(A*x) : ℝ) * u) *
      Complex.exp (-(Real.pi : ℂ) * u^2)
  have eq (t : ℝ) : phase t x * (damp A t : ℂ) = g (t/A) := by
    dsimp [phase,damp,g]
    rw [Complex.ofReal_exp]
    push_cast
    congr 2 <;> field_simp [Complex.ofReal_ne_zero.mpr hA.ne'] <;> ring
  simp_rw [eq]
  rw [Measure.integral_comp_div, abs_of_pos hA]
  change A • (∫ u : ℝ, Complex.exp (Complex.I * ((2*Real.pi*(A*x) : ℝ):ℂ) * u) *
    Complex.exp (-(Real.pi : ℂ)*u^2)) = _
  rw [fourierIntegral_gaussian (by simpa using Real.pi_pos),div_self (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),
    Complex.one_cpow,one_mul, Complex.real_smul]
  simp only [Complex.ofReal_mul, Complex.ofReal_exp]
  congr 2
  push_cast
  field_simp
  ring

end A252487Research

namespace A252487Research

private theorem integrable_damp {A : ℝ} (hA : 0 < A) : Integrable (damp A) := by
  have h := integrable_exp_neg_mul_sq (b:=Real.pi/A^2) (by positivity)
  apply h.congr
  filter_upwards with t
  dsimp [damp]
  congr 1
  field_simp

/-- Integrate out the frequency variable of a Gaussian-damped characteristic function. -/
theorem gaussian_exchange {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (Z : Ω → ℝ) (hZ : Measurable Z) {A : ℝ} (hA : 0 < A) :
    (∫ t : ℝ, (∫ w, phase t (Z w) ∂μ) * (damp A t : ℂ)) =
      ∫ w, ((A*Real.exp (-Real.pi*(A*Z w)^2) : ℝ) : ℂ) ∂μ := by
  let f : ℝ → Ω → ℂ := fun t w => phase t (Z w) * (damp A t : ℂ)
  have hmajor := (integrable_damp hA).comp_fst μ
  have hf : Integrable (Function.uncurry f) (volume.prod μ) := by
    refine hmajor.mono' ?_ ?_
    · apply Measurable.aestronglyMeasurable
      dsimp [Function.uncurry,f,phase,damp]
      fun_prop
    · filter_upwards with p
      change ‖phase p.1 (Z p.2) * (damp A p.1 : ℂ)‖ ≤ damp A p.1
      have unit : ‖phase p.1 (Z p.2)‖ = 1 := by
        simp [phase,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
      rw [norm_mul,unit,one_mul,Complex.norm_real,Real.norm_eq_abs, abs_of_pos (show 0 < damp A p.1 from Real.exp_pos _)]
  simp_rw [← integral_mul_const]
  change (∫ t, ∫ w, f t w ∂μ) = _
  rw [integral_integral_swap hf]
  exact integral_congr_ae (Filter.Eventually.of_forall fun w => gaussian_transform A (Z w) hA)

end A252487Research

end

section

open MeasureTheory Set
open scoped unitInterval BigOperators

namespace A252487Research

theorem phase_add (t a b : ℝ) : phase t (a+b) = phase t a * phase t b := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phase_sum {ι : Type*} (t : ℝ) (s : Finset ι) (f : ι → ℝ) :
    phase t (∑ i ∈ s, f i) = ∏ i ∈ s, phase t (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phase]
  | insert a s h ih => simp [Finset.sum_insert h, Finset.prod_insert h, phase_add, ih]

private theorem unit_interval_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : (∫ u : I, f (u:ℝ)) = ∫ u in (0:ℝ)..1, f u := by
  rw [integral_subtype measurableSet_Icc, intervalIntegral.integral_of_le (by norm_num)]
  exact integral_Icc_eq_integral_Ioc

noncomputable def boxFrequency (c : SmallIndex → ℝ) (t : ℝ) : ℂ :=
  phase t (-1) * (∫ u in (0:ℝ)..1, phase t (u^7))^64 *
    ∏ j, ∫ u in (0:ℝ)..1, phase t ((c j*(1+u))^7)

theorem box_characteristic (c : SmallIndex → ℝ) (t : ℝ) :
    (∫ p : BoxPoint × I, phase t (((p.2:I):ℝ)^7 - residual c p.1)) = boxFrequency c t := by
  let B := fun u : I => phase t ((u:ℝ)^7)
  let S := fun j (u:I) => phase t ((c j*(1+(u:ℝ)))^7)
  have split (p : BoxPoint × I) :
      phase t (((p.2:I):ℝ)^7 - residual c p.1) = phase t (-1) *
        (((∏ i, B (p.1.1 i)) * (∏ j, S j (p.1.2 j))) * B p.2) := by
    have eq : ((p.2:I):ℝ)^7-residual c p.1 = -1 +
      (((∑ i, ((p.1.1 i : I):ℝ)^7) + ∑ j, (c j*(1+((p.1.2 j:I):ℝ)))^7) +
        ((p.2:I):ℝ)^7) := by unfold residual; ring
    rw [eq]
    simp only [phase_add,phase_sum,B,S]
  simp_rw [split]
  rw [integral_const_mul]
  erw [integral_prod_mul (μ:=volume) (ν:=volume)
    (fun w : BoxPoint => (∏ i, B (w.1 i)) * (∏ j, S j (w.2 j))) B,
    integral_prod_mul (μ:=volume) (ν:=volume) (fun w : Fin 63 → I => ∏ i, B (w i))
      (fun w : SmallIndex → I => ∏ j, S j (w j)),
    integral_fintype_prod_volume_eq_prod,integral_fintype_prod_volume_eq_prod]
  have hb : (∫ u : I, B u) = ∫ u in (0:ℝ)..1, phase t (u^7) :=
    unit_interval_integral (fun u => phase t (u^7))
  have hs (j : SmallIndex) : (∫ u : I, S j u) = ∫ u in (0:ℝ)..1, phase t ((c j*(1+u))^7) :=
    unit_interval_integral (fun u => phase t ((c j*(1+u))^7))
  simp only [hb,hs,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  unfold boxFrequency
  ring

end A252487Research

namespace A252487Research

theorem damped_frequency_lower (c : SmallIndex → ℝ) (hc : ∀ j, c j ∈ Icc 0 (1/32:ℝ))
    (A : ℝ) (hA : 1 ≤ A) :
    (1/2:ℝ)^63*(Real.exp (-Real.pi)/7) ≤
      (∫ t : ℝ, boxFrequency c t * (damp A t : ℂ)).re := by
  let Z := fun p : BoxPoint × I => ((p.2:I):ℝ)^7 - residual c p.1
  have hZ : Continuous Z := by dsimp [Z,residual]; fun_prop
  have h := gaussian_exchange (volume : Measure (BoxPoint × I)) Z hZ.measurable (show 0<A by linarith)
  simp_rw [← box_characteristic]
  rw [h]
  erw [integral_ofReal (𝕜 := ℂ),Complex.ofReal_re]
  let f := fun p : BoxPoint × I => A*Real.exp (-Real.pi*(A*Z p)^2)
  have cf : Continuous f := by dsimp only [f]; fun_prop
  have fi : Integrable f := cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change _ ≤ ∫ p, f p
  erw [integral_prod _ fi]
  apply (gaussian_box_mass c hc A hA).trans_eq
  apply integral_congr_ae
  filter_upwards with w
  dsimp [f,Z]
  have he (x:ℝ) : (A*(x^7-residual c w))^2 = (A*(residual c w-x^7))^2 := by ring
  simp_rw [he]
  exact (unit_interval_integral _).symm

end A252487Research

end

section

open MeasureTheory Set

namespace A252487Research

private theorem broad_unit (t : ℝ) : ‖broadIntegral t‖ ≤ 1 := by
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=1) ?_).trans_eq
  · norm_num
  · intro x _
    change ‖Complex.exp (Complex.I * ((2*Real.pi*t*x^7 : ℝ) : ℂ))‖ ≤ 1
    rw [Complex.norm_exp, Complex.mul_re]
    simp only [Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, Real.exp_zero, le_refl]

set_option maxRecDepth 10000 in
theorem broad_cauchy_bound (t : ℝ) :
    (1+t^2)^2 * ‖broadIntegral t‖^64 ≤ 2^66 := by
  by_cases ht : 1 ≤ |t|
  · have h₁ := seventh_integral_decay t ht
    change ‖broadIntegral t‖ ≤ _ at h₁
    have hv := pow_le_pow_left₀ (norm_nonneg _) h₁ 64
    have hpos : 0 < |t| := by linarith
    rw [mul_pow, ← Real.rpow_mul_natCast hpos.le] at hv
    have hex : (-(7:ℝ)⁻¹)*64 ≤ -4 := by norm_num
    have hv' : ‖broadIntegral t‖^64 ≤ 2^64*(|t|^4)⁻¹ := by
      calc
        _ ≤ _ := hv
        _ ≤ 2^64*|t|^(-(4:ℝ)) := by gcongr <;> norm_num
        _ = _ := by rw [Real.rpow_neg hpos.le]; norm_num
    have hsq : 1 ≤ t^2 := by nlinarith [sq_abs t, sq_nonneg (|t|-1)]
    have hfac : (1+t^2)^2 ≤ 4*|t|^4 := by
      rw [show |t|^4 = (t^2)^2 by rw [←sq_abs t]; ring]
      nlinarith [sq_nonneg (t^2-1),mul_nonneg (sub_nonneg.mpr hsq) (by positivity : 0 ≤ t^2)]
    calc
      _ ≤ (4*|t|^4)*(2^64*(|t|^4)⁻¹) := mul_le_mul hfac hv' (by positivity) (by positivity)
      _ = _ := by rw [mul_mul_mul_comm, mul_inv_cancel₀ (pow_ne_zero 4 hpos.ne'),mul_one]; norm_num
  · have hv := pow_le_one₀ (norm_nonneg _) (broad_unit t) (n:=64)
    have h₁ := abs_nonneg t
    have h₂ : t^2 ≤ 1 := by nlinarith [sq_abs t, mul_nonneg (by linarith : 0 ≤ 1-|t|) (by linarith : 0 ≤ 1+|t|)]
    calc
      _ ≤ (1+t^2)^2 * 1 := mul_le_mul_of_nonneg_left hv (by positivity)
      _ ≤ 4 := by nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (by positivity : 0 ≤ t^2)]
      _ ≤ _ := by norm_num

end A252487Research

namespace A252487Research

theorem gaussian_removal {H : ℝ → ℂ} (hH : Continuous H)
    (envelope : ∀ t, ‖H t‖ ≤ ‖broadIntegral t‖^64) {A : ℝ} (hA : 0 < A) :
    ‖(∫ t, H t) - ∫ t, H t * (damp A t : ℂ)‖ ≤ Real.pi^2*2^66/A^2 := by
  let K := fun t : ℝ => 2^66*(1+t^2)⁻¹
  have hK : Integrable K := integrable_inv_one_add_sq.const_mul _
  have control (t : ℝ) : (1+t^2)*‖H t‖ ≤ K t := by
    apply (le_div_iff₀ (by positivity : 0 < 1+t^2)).mpr
    calc
      _ = (1+t^2)^2 * ‖H t‖ := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (envelope t) (by positivity)).trans (broad_cauchy_bound t)
  have h₁ (t : ℝ) : ‖H t‖ ≤ K t := by
    exact (by nlinarith [mul_nonneg (sq_nonneg t) (norm_nonneg (H t))] : ‖H t‖ ≤ (1+t^2)*‖H t‖).trans (control t)
  have h₂ (t : ℝ) : 0 ≤ damp A t ∧ damp A t ≤ 1 := by
    refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
    nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le (sq_nonneg (t/A))]
  have hi := hK.mono' hH.aestronglyMeasurable (Filter.Eventually.of_forall h₁)
  have hj : Integrable (fun t => H t * (damp A t : ℂ)) :=
    hK.mono' (by apply Continuous.aestronglyMeasurable; unfold damp; fun_prop) (by
      filter_upwards with t
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h₂ t).1]
      exact (mul_le_of_le_one_right (norm_nonneg _) (h₂ t).2).trans (h₁ t))
  rw [← integral_sub hi hj]
  calc
    _ ≤ ∫ t, (Real.pi/A^2)*K t := by
      apply norm_integral_le_of_norm_le (hK.const_mul _)
      filter_upwards with t
      rw [← mul_one_sub, norm_mul]
      have hn : ‖(1:ℂ)-(damp A t:ℂ)‖ = 1-damp A t := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr (h₂ t).2)]
      rw [hn]
      have hs : 1-damp A t ≤ Real.pi*(t/A)^2 := by
        have := Real.add_one_le_exp (-Real.pi*(t/A)^2)
        dsimp [damp]; linarith
      calc
        _ ≤ ‖H t‖ * (Real.pi*(t/A)^2) := mul_le_mul_of_nonneg_left hs (norm_nonneg _)
        _ = Real.pi/A^2*(t^2*‖H t‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [control t,norm_nonneg (H t)]) (by positivity)
    _ = _ := by simp only [K,integral_const_mul,integral_univ_inv_one_add_sq]; ring

end A252487Research

end

section

open MeasureTheory Set

namespace A252487Research

private theorem broad_phase_eq (t x : ℝ) :
    phase t (x^7) = seventhPhase (2*Real.pi*t) x := by
  unfold phase seventhPhase
  congr 1
  push_cast
  ring

private theorem phase_unit (t z : ℝ) : ‖phase t z‖ = 1 := by
  simp [phase,Complex.norm_exp,Complex.mul_re,Complex.mul_im]

private theorem box_envelope (c : SmallIndex → ℝ) (t : ℝ) :
    ‖boxFrequency c t‖ ≤ ‖broadIntegral t‖^64 := by
  unfold boxFrequency broadIntegral
  simp_rw [broad_phase_eq]
  rw [norm_mul, norm_mul,phase_unit,one_mul,norm_pow,norm_prod]
  apply mul_le_of_le_one_right (by positivity)
  apply Finset.prod_le_one (fun _ _ => norm_nonneg _)
  intro j _
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=1) ?_).trans_eq
  · norm_num
  · intro u _
    rw [← broad_phase_eq, phase_unit]

private theorem box_continuous (c : SmallIndex → ℝ) : Continuous (boxFrequency c) := by
  unfold boxFrequency phase
  fun_prop

theorem box_integral_positive (c : SmallIndex → ℝ)
    (hc : ∀ j, c j ∈ Icc 0 (1/32:ℝ)) :
    (2:ℝ)^(-80:ℤ) < (∫ t : ℝ, boxFrequency c t).re := by
  let A : ℝ := 2^200
  have hA : 1 ≤ A := by dsimp [A]; norm_num
  have h₁ := damped_frequency_lower c hc A hA
  have h₂ := gaussian_removal (box_continuous c) (box_envelope c) (show 0<A by linarith [hA])
  have h₃ := Complex.abs_re_le_norm ((∫ t : ℝ, boxFrequency c t) - ∫ t : ℝ, boxFrequency c t * (damp A t : ℂ))
  rw [Complex.sub_re] at h₃
  have hπ : Real.exp Real.pi < 81 := by
    calc
      _ < Real.exp 4 := Real.exp_lt_exp.mpr Real.pi_lt_four
      _ = (Real.exp 1)^4 := by simpa only [Nat.cast_ofNat, mul_one] using Real.exp_nat_mul 1 4
      _ < 3^4 := pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos _).le (by decide)
      _ = _ := by norm_num
  have hneg : (1:ℝ)/81 < Real.exp (-Real.pi) := by
    rw [Real.exp_neg, ←one_div]
    exact one_div_lt_one_div_of_lt (Real.exp_pos _) hπ
  have herr : Real.pi^2*2^66/A^2 < (2:ℝ)^(-90:ℤ) := by
    have hp : Real.pi^2 < 16 := calc
      _ < (4:ℝ)^2 := pow_lt_pow_left₀ Real.pi_lt_four Real.pi_pos.le (by decide)
      _ = _ := by norm_num
    calc
      _ ≤ 16*2^66/A^2 := by gcongr
      _ < _ := by norm_num [A]
  have hl : (2:ℝ)^(-75:ℤ) < (1/2:ℝ)^63*(Real.exp (-Real.pi)/7) := by
    calc
      _ < (1/2:ℝ)^63*((1/81)/7) := by norm_num
      _ ≤ _ := by gcongr
  have hdiff := (abs_le.mp (h₃.trans h₂)).1
  have hnum : (2:ℝ)^(-80:ℤ) + (2:ℝ)^(-90:ℤ) < (2:ℝ)^(-75:ℤ) := by norm_num
  have collect {a b d e f x w : ℝ} (hw : w ≤ b) (hf : f < w) (he : d < e)
      (hn : -d ≤ a-b) (hxy : x+e < f) : x<a := by linarith
  exact collect h₁ hl herr hdiff hnum

end A252487Research

end

section

open MeasureTheory Set
open scoped BigOperators

namespace A252487Research

private noncomputable def coeff (P : ℕ) (j : SmallIndex) : ℝ :=
  (dyadicWidth P j.1 : ℝ)/P

private theorem small_change (P X : ℕ) (hp : 0 < P) (hx : 0 < X) (t : ℝ) :
    smallIntegral P X t = ∫ u in (0:ℝ)..1, phase t (((X:ℝ)/P*(1+u))^7) := by
  have eq (u:ℝ) : phase t (((X:ℝ)/P*(1+u))^7) =
      phase7 (t/(P:ℝ)^7) ((X:ℝ)*u+X) := by
    unfold phase phase7
    congr 1
    push_cast
    have hp' : (P:ℂ)≠0 := by exact_mod_cast hp.ne'
    field_simp
    ring
  simp_rw [eq]
  rw [intervalIntegral.integral_comp_mul_add _ (by exact_mod_cast hx.ne' : (X:ℝ)≠0)]
  simp only [mul_zero,mul_one,zero_add]
  rw [show (X:ℝ)+X=2*X by ring, Complex.real_smul, Complex.ofReal_inv]
  dsimp [smallIntegral]
  ring

theorem arch_factor_positive {P : ℕ} (hp : 2^3667200 ≤ P) :
    (2:ℝ)^(-80:ℤ) < (∫ t : ℝ, archFactor P t).re := by
  have hp' : 0 < P := (pow_pos (by decide) _).trans_le hp
  have hcoeff (j : SmallIndex) : coeff P j ∈ Icc 0 (1/32:ℝ) := by
    unfold coeff
    constructor
    · positivity
    · apply (div_le_div_iff₀ (by exact_mod_cast hp') (by norm_num)).mpr
      have h := binary_size_upper P j.1
      rw [mul_comm] at h
      exact_mod_cast (by simpa using h : dyadicWidth P j.1 * 32 ≤ 1 * P)
  have heq (t : ℝ) : archFactor P t = boxFrequency (coeff P) t := by
    unfold archFactor boxFrequency
    rw [Fintype.prod_sum_type]
    simp only [slotIntegral,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    have hsign : charE (-t) = phase t (-1) := by unfold charE phase; congr 1; push_cast; ring
    have hb : broadIntegral t = ∫ u in (0:ℝ)..1, phase t (u^7) := by
      apply intervalIntegral.integral_congr
      intro u _
      unfold phase seventhPhase
      congr 1; push_cast; ring
    rw [hsign,hb,mul_assoc]
    congr 2
    apply Finset.prod_congr rfl
    intro j _
    exact small_change _ _ hp' ((pow_pos (by decide) _).trans_le (binary_lower hp j.1.isLt)) t
  simp_rw [heq]
  exact box_integral_positive _ hcoeff

end A252487Research

end

section

open MeasureTheory Set
open scoped BigOperators

namespace A252487Research

theorem frequency_tail {H : ℝ → ℂ} (hc : Continuous H)
    (he : ∀ t, ‖H t‖ ≤ ‖broadIntegral t‖^64) (T : ℝ) (hT : 0 < T) :
    ‖(∫ t, H t) - (∫ t in -T..T, H t)‖ ≤ 2^66*Real.pi/T^2 := by
  let K := fun t : ℝ => 2^66*(1+t^2)⁻¹
  let s := Ioc (-T) T
  have hK : Integrable K := integrable_inv_one_add_sq.const_mul _
  have control (t : ℝ) : (1+t^2)*‖H t‖ ≤ K t := by
    apply (le_div_iff₀ (by positivity : 0 < 1+t^2)).mpr
    calc
      _ = (1+t^2)^2*‖H t‖ := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (he t) (by positivity)).trans (broad_cauchy_bound t)
  have hi : Integrable H := hK.mono' hc.aestronglyMeasurable (by
    filter_upwards with t
    nlinarith [control t,mul_nonneg (sq_nonneg t) (norm_nonneg (H t))])
  rw [intervalIntegral.integral_of_le (by linarith)]
  have eq := integral_add_compl (f:=H) (s:=s) measurableSet_Ioc hi
  change ‖(∫ t, H t) - ∫ t in s, H t‖ ≤ _
  rw [← eq,add_sub_cancel_left]
  calc
    _ ≤ ∫ t in sᶜ, K t/T^2 := by
      apply norm_integral_le_of_norm_le ((hK.div_const _).integrableOn)
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.compl : MeasurableSet sᶜ)] with t ht
      apply (le_div_iff₀ (sq_pos_of_pos hT)).mpr
      have ht' : t ≤ -T ∨ T < t := by
        by_cases hl : t ≤ -T
        · exact Or.inl hl
        · exact Or.inr (lt_of_not_ge fun hu => ht ⟨lt_of_not_ge hl,hu⟩)
      have hsq : T^2 ≤ t^2 := by
        rcases ht' with h | h
        · nlinarith [mul_nonneg (show 0 ≤ -T-t by linarith) (show 0 ≤ T-t by linarith)]
        · exact pow_le_pow_left₀ hT.le h.le 2
      calc
        _ ≤ ‖H t‖*(1+t^2) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ = _ := mul_comm ..
        _ ≤ _ := control t
    _ ≤ ∫ t, K t/T^2 := setIntegral_le_integral (hK.div_const _) (Filter.Eventually.of_forall fun t =>
      by dsimp [K]; positivity)
    _ = _ := by simp [K,integral_div,integral_const_mul,integral_univ_inv_one_add_sq]

theorem arch_factor_truncated {P : ℕ} (hp : 2^3667200 ≤ P) :
    (2:ℝ)^(-81:ℤ) < ‖∫ t in -(2^700 : ℝ)..2^700, archFactor P t‖ := by
  have he (t : ℝ) : ‖archFactor P t‖ ≤ ‖broadIntegral t‖^64 := by
    unfold archFactor
    rw [norm_mul,norm_prod,Fintype.prod_sum_type]
    simp only [slotIntegral,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    have hu : ‖charE (-t)‖ = 1 := by simp [charE,Complex.norm_exp,Complex.mul_re]
    rw [hu,one_mul]
    apply mul_le_of_le_one_right (by positivity)
    exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun j _ => slot_integral_norm P t (.inr j))
  have h := frequency_tail (arch_continuous P) he ((2:ℝ)^700) (by positivity)
  have small : (2:ℝ)^66*Real.pi/((2:ℝ)^700)^2 < (2:ℝ)^(-82:ℤ) := by
    calc
      _ ≤ (2:ℝ)^66*4/((2:ℝ)^700)^2 := by gcongr; exact Real.pi_lt_four.le
      _ ≤ (2:ℝ)^66*4/((2:ℝ)^100)^2 := by gcongr <;> norm_num
      _ < _ := by norm_num
  have hreal := (arch_factor_positive hp).trans_le (Complex.re_le_norm _)
  have hnorm := norm_sub_norm_le (∫ t : ℝ, archFactor P t) (∫ t in -(2^700 : ℝ)..2^700, archFactor P t)
  have collect {a b d e f x : ℝ} (ha : f < a) (hs : d < e) (hn : a-b ≤ d) (hx : x+e < f) :
      x < b := by linarith
  exact collect hreal small (hnorm.trans h) (by norm_num)

end A252487Research

end

section

open Finset MeasureTheory
open scoped BigOperators

namespace A252487Research

theorem sum_centers_reduced {A : Type*} [AddCommMonoid A] (Q : ℕ) (f : ℕ → ℕ → A) :
    ∑ p ∈ centers Q, f p.1 p.2 = ∑ q ∈ Icc 1 Q, ∑ a ∈ reducedNums q, f q a := by
  unfold centers
  rw [sum_filter,sum_product]
  apply sum_congr rfl
  intro q hq
  rw [← sum_filter]
  congr 1
  ext a
  simp only [reducedNums,mem_filter,mem_range]
  have h := (mem_Icc.mp hq).2
  omega

theorem arithFactor_close (P Q : ℕ) (hp : 0<Q) :
    ‖(∑ p ∈ centers Q, arithFactor P p.1 p.2)-1‖ ≤ 1/3 := by
  rw [sum_centers_reduced]
  have h := truncated_series_near_one (Icc 1 Q) (Finset.mem_Icc.mpr ⟨by decide,hp⟩) (by intro q hq; exact (mem_Icc.mp hq).1)
    (fun q a => charE (-(P:ℝ)^7*(a:ℝ)/q)) (by intro q a; exact (Complex.norm_exp_I_mul_ofReal _).le)
    (by simp [charE])
  simpa only [arithFactor,mul_comm (charE _) ((seventhB _ _)^128)] using h

theorem arithFactor_norm_lower (P Q : ℕ) (hp : 0<Q) :
    2/3 ≤ ‖∑ p ∈ centers Q, arithFactor P p.1 p.2‖ := by
  have h := norm_sub_norm_le (1:ℂ) (∑ p ∈ centers Q, arithFactor P p.1 p.2)
  rw [norm_one,norm_sub_rev] at h
  linarith [arithFactor_close P Q hp]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1500000 in
theorem core_mass_accurate {P : ℕ} (hp : 2^3667200 ≤ P) :
    ‖coreMass P (2^700) (2^700) -
      (∑ p ∈ centers (2^700), arithFactor P p.1 p.2)*
      (∫ t in -(2:ℝ)^700..2^700,archFactor P t)‖ ≤ (2:ℝ)^(-110:ℤ) := by
  apply (core_mass_error hp (2^700) (2^700) (by positivity)).trans
  push_cast
  have h : (2:ℝ)^4000 ≤ 2^30807 := pow_le_pow_right₀ (by norm_num) (by decide)
  calc
    _ ≤ ((2:ℝ)^700)^2 * (128*((2:ℝ)^700*(3+24*(2:ℝ)^700)/(2:ℝ)^4000)*(2*(2:ℝ)^700)) := by
      gcongr
    _ ≤ _ := by
      rw [zpow_neg]
      field_simp
      norm_cast



theorem majorCut_bounds {P : ℕ} (hp : 2^3667200≤P) :
    2^700*2^700 ≤ 2^(P.log2/4) ∧ (2^(P.log2/4))^2 ≤ P := by
  have hpos : 0<P := (pow_pos (by decide) _).trans_le hp
  have he := (Nat.le_log2 hpos.ne').mpr hp
  constructor
  · rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    omega
  · rw [← pow_mul]
    apply (Nat.pow_le_pow_right (by decide : 0<2) (by omega : P.log2/4*2≤P.log2)).trans
    exact Nat.log2_self_le hpos.ne'

private theorem noise_bound {P H : ℝ} (hH : 1≤H) (hP : H^2≤P) :
    4*H^3*(51*H/P)^64 ≤ 4*51^64/H := by
  have h0 : 0<H := zero_lt_one.trans_le hH
  have p0 : 0<P := (sq_pos_of_pos h0).trans_le hP
  apply (le_div_iff₀ h0).mpr
  have hratio : H*(51*H/P) ≤ 51 := by
    rw [← mul_div_assoc,div_le_iff₀ p0]
    nlinarith only [hP]
  have hplo : H^4≤H^64 := pow_le_pow_right₀ hH (by decide)
  calc
    _ = 4*(H^4*(51*H/P)^64) := by ring
    _ ≤ 4*(H^64*(51*H/P)^64) := by gcongr
    _ = 4*(H*(51*H/P))^64 := by rw [mul_pow]
    _ ≤ _ := by gcongr

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1500000 in
theorem outer_arithmetic {P H : ℝ} (hlo : (2:ℝ)^700*2^700≤H) (hP : H^2≤P) :
    2^64*(2^70*(2^90/((2:ℝ)^700)^4) + (2:ℝ)^70/((2:ℝ)^700)^2*2^91 +
      4*H^3*(51*H/P)^64) ≤ (2:ℝ)^(-110:ℤ) := by
  have hh : (1:ℝ)≤H := (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num) : (1:ℝ)≤2^700) (one_le_pow₀ (by norm_num))).trans hlo
  have herr := (noise_bound hh hP).trans (div_le_div_of_nonneg_left (by positivity)
    (by positivity) hlo)
  calc
    _ ≤ 2^64*(2^70*(2^90/((2:ℝ)^700)^4) + (2:ℝ)^70/((2:ℝ)^700)^2*2^91 +
        4*51^64/((2:ℝ)^700*2^700)) := by gcongr
    _ ≤ _ := by
      rw [zpow_neg]
      field_simp
      norm_cast

theorem core_mass_norm {P : ℕ} (hp : 2^3667200 ≤ P) :
    (2:ℝ)^(-84:ℤ) < ‖coreMass P (2^700) (2^700)‖ := by
  have ha := arithFactor_norm_lower P (2^700) (by positivity)
  have hb := arch_factor_truncated hp
  have h := norm_sub_norm_le
    ((∑ p ∈ centers (2^700), arithFactor P p.1 p.2)*(∫ t in -(2:ℝ)^700..2^700,archFactor P t))
    (coreMass P (2^700) (2^700))
  rw [norm_mul,norm_sub_rev] at h
  have h₁ := (mul_le_mul ha hb.le (by positivity) (norm_nonneg _))
  have h₂ := core_mass_accurate hp
  have hx : (2:ℝ)^(-84:ℤ) + 2^(-110:ℤ) < 2/3*2^(-81:ℤ) := by norm_num
  exact (lt_of_add_lt_add_right (hx.trans_le (h₁.trans ((sub_le_iff_le_add.mp (h.trans h₂)).trans_eq (add_comm ..)))) )
end A252487Research

end

section

open MeasureTheory Set Finset

namespace A252487Research

noncomputable def arcCenter (p : ℕ × ℕ) : ℝ := (p.2:ℝ)/p.1
noncomputable def arcRadius (η : ℝ) (p : ℕ × ℕ) : ℝ := η/p.1
def majorArc (η : ℝ) (p : ℕ × ℕ) : Set ℝ :=
  Set.Ioc (arcCenter p-arcRadius η p) (arcCenter p+arcRadius η p)
def majorSet (H : ℕ) (η : ℝ) : Set ℝ := ⋃ p ∈ centers H, majorArc η p
noncomputable def startPeriod (H : ℕ) : ℝ := -(1/(2*(H:ℝ)))

theorem center_info {H : ℕ} {p : ℕ × ℕ} (hp : p ∈ centers H) :
    0 < p.1 ∧ p.1 ≤ H ∧ p.2 < p.1 ∧ p.2.Coprime p.1 := by
  obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hp
  exact ⟨(mem_Icc.mp (mem_product.mp h1).1).1, (mem_Icc.mp (mem_product.mp h1).1).2,h2⟩

private theorem fractions_unique {a q b r : ℕ} (hq : 0<q) (aq : a.Coprime q)
    (br : b.Coprime r) (h : a*r=b*q) : q=r ∧ a=b := by
  have d1 : q ∣ r := aq.symm.dvd_of_dvd_mul_left (by rw [h]; exact dvd_mul_left _ _)
  have d2 : r ∣ q := br.symm.dvd_of_dvd_mul_left (by rw [← h]; exact dvd_mul_left _ _)
  obtain rfl := Nat.dvd_antisymm d1 d2
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right hq h⟩

theorem center_separation {H : ℕ} {p p' : ℕ × ℕ} (hp : p∈centers H) (hp' : p'∈centers H)
    (hne : p≠p') :
    1 ≤ |arcCenter p-arcCenter p'| * (p.1:ℝ)*p'.1 := by
  obtain ⟨pq,_,_,pr⟩ := center_info hp
  obtain ⟨p'q,_,_,p'r⟩ := center_info hp'
  have neq : p.2*p'.1 ≠ p'.2*p.1 := by
    intro h
    obtain ⟨e1,e2⟩ := fractions_unique pq pr p'r h
    exact hne (Prod.ext e1 e2)
  have eqv : (arcCenter p-arcCenter p')*(p.1:ℝ)*p'.1 =
      (p.2*p'.1:ℕ)-(p'.2*p.1:ℕ) := by
    dsimp [arcCenter]; push_cast
    have h1 : (p.1:ℝ)≠0 := by exact_mod_cast pq.ne'
    have h2 : (p'.1:ℝ)≠0 := by exact_mod_cast p'q.ne'
    field_simp
  have hh := congrArg (fun x:ℝ => |x|) eqv
  simp only [abs_mul, Nat.abs_cast] at hh
  rw [hh]
  rcases lt_or_gt_of_ne neq with e|e
  · have step : ((p.2*p'.1:ℕ):ℝ)+1 ≤ (p'.2*p.1:ℕ) := by exact_mod_cast e
    rw [abs_of_nonpos (by linarith : ((p.2*p'.1:ℕ):ℝ)-(p'.2*p.1:ℕ)≤0)]
    linarith
  · have step : ((p'.2*p.1:ℕ):ℝ)+1 ≤ (p.2*p'.1:ℕ) := by exact_mod_cast e
    rw [abs_of_nonneg (by linarith : 0≤((p.2*p'.1:ℕ):ℝ)-(p'.2*p.1:ℕ))]
    linarith

theorem arcs_disjoint {H : ℕ} {η : ℝ} (hη : 0≤η) (hsize : 2*(H:ℝ)*η<1) :
    (centers H : Set (ℕ × ℕ)).PairwiseDisjoint (majorArc η) := by
  intro p hp z hz hpz
  obtain ⟨p0,pH,_,_⟩ := center_info hp
  obtain ⟨z0,zH,_,_⟩ := center_info hz
  change Disjoint (majorArc η p) (majorArc η z)
  rw [Set.disjoint_left]
  intro x hx hy
  have d := center_separation hp hz hpz
  have bound : |arcCenter p-arcCenter z| ≤ arcRadius η p+arcRadius η z :=
    abs_le.mpr ⟨by linarith [hx.1,hx.2,hy.1,hy.2],by linarith [hx.1,hx.2,hy.1,hy.2]⟩
  have bnd := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg p.1)) (Nat.cast_nonneg z.1)
  have hpr : (p.1:ℝ)≠0 := by exact_mod_cast p0.ne'
  have hzr : (z.1:ℝ)≠0 := by exact_mod_cast z0.ne'
  have ar : (arcRadius η p+arcRadius η z)*(p.1:ℝ)*z.1 = η*(p.1+z.1:ℝ) := by
    dsimp [arcRadius]; field_simp; ring
  rw [ar] at bnd
  have pl : (p.1:ℝ) ≤ H := by exact_mod_cast pH
  have zl : (z.1:ℝ) ≤ H := by exact_mod_cast zH
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add pl zl) hη]


theorem arc_in_period {H : ℕ} {η : ℝ} (hη : 0≤η) (hs : 2*(H:ℝ)*η<1)
    {p : ℕ×ℕ} (hp : p ∈ centers H) :
    majorArc η p ⊆ Set.Ioc (startPeriod H) (startPeriod H+1) := by
  obtain ⟨q0,qH,aq,_⟩ := center_info hp
  have qp : 0 < (p.1:ℝ) := by exact_mod_cast q0
  have Hp : 0 < (H:ℝ) := by exact_mod_cast q0.trans_le qH
  have hq : (1:ℝ) ≤ p.1 := by exact_mod_cast q0
  have overs : η ≤ 1/(2*(H:ℝ)) := by apply (le_div_iff₀ (by positivity)).mpr; nlinarith
  have rad : arcRadius η p ≤ 1/(2*(H:ℝ)) :=
    (div_le_self hη hq).trans overs
  have d : 1/(H:ℝ) ≤ 1/(p.1:ℝ) :=
    one_div_le_one_div_of_le qp (by exact_mod_cast qH)
  have base : arcCenter p ≤ 1-1/(p.1:ℝ) := by
    have hbound : (p.2:ℝ)+1 ≤ p.1 := by exact_mod_cast aq
    apply (div_le_iff₀ qp).mpr
    rw [sub_mul, div_mul_cancel₀ _ qp.ne']; linarith
  have ratio : 1/(H:ℝ)=2*(1/(2*(H:ℝ))) := by field_simp
  have z : 0≤arcCenter p := by dsimp [arcCenter]; positivity
  intro x hx
  dsimp only [startPeriod]
  constructor
  · linarith [hx.1]
  · linarith [hx.2]

theorem scaled_arc_integral (f : ℝ → ℂ) (L : ℝ) (hL : 0<L) {η : ℝ} (hη : 0≤η)
    (p : ℕ × ℕ) :
    (L:ℂ)*(∫ x in majorArc η p, f x) =
      ∫ t in -(L*arcRadius η p)..L*arcRadius η p, f (arcCenter p+t/L) := by
  have hr : 0≤arcRadius η p := div_nonneg hη (Nat.cast_nonneg _)
  rw [majorArc, ← intervalIntegral.integral_of_le (by linarith : arcCenter p-arcRadius η p ≤
    arcCenter p+arcRadius η p)]
  have H := intervalIntegral.integral_comp_mul_add (a:=-(L*arcRadius η p)) (b:=L*arcRadius η p)
    f (inv_ne_zero hL.ne') (arcCenter p)
  have h1 : L⁻¹ * -(L*arcRadius η p) + arcCenter p = arcCenter p-arcRadius η p := by field_simp; ring
  have h2 : L⁻¹ * (L*arcRadius η p) + arcCenter p = arcCenter p+arcRadius η p := by field_simp; ring
  rw [h1,h2,inv_inv,Complex.real_smul] at H
  rw [← H]
  apply intervalIntegral.integral_congr
  intro t _; dsimp only; congr 1; rw [div_eq_inv_mul,add_comm]

theorem scaled_major_integral (f : ℝ → ℂ) (hf : Continuous f) (L : ℝ) (hL : 0<L)
    {H : ℕ} {η : ℝ} (hη : 0≤η) (hs : 2*(H:ℝ)*η<1) :
    (L:ℂ)*(∫ x in majorSet H η, f x) = ∑ p ∈ centers H,
      ∫ t in -(L*arcRadius η p)..L*arcRadius η p, f (arcCenter p+t/L) := by
  rw [majorSet, integral_biUnion_finset (μ:=volume) (s:=majorArc η) (centers H) (fun _ _ => measurableSet_Ioc)
    (arcs_disjoint hη hs) (fun p _ => (hf.intervalIntegrable _ _).1), mul_sum]
  exact sum_congr rfl fun p _ => scaled_arc_integral f L hL hη p


end A252487Research

end

section

open MeasureTheory Set Finset

namespace A252487Research

def minorSet (H : ℕ) (η : ℝ) : Set ℝ :=
  Ioc (startPeriod H) (startPeriod H+1) \ majorSet H η

theorem measurable_majorSet (H : ℕ) (η : ℝ) : MeasurableSet (majorSet H η) := by
  exact (centers H).finite_toSet.measurableSet_biUnion (fun _ _ => measurableSet_Ioc)

theorem measurable_minorSet (H : ℕ) (η : ℝ) : MeasurableSet (minorSet H η) :=
  measurableSet_Ioc.diff (measurable_majorSet _ _)

/-- A reduced rational with a small approximation error lies on a registered arc,
including at the ends of the shifted fundamental period. -/
theorem minor_separated {H : ℕ} (hH : 0 < H) {δ : ℝ} (hd : 0 < δ)
    (hsmall : δ < 1/(2*(H:ℝ))) {α : ℝ} (hα : α ∈ minorSet H (2*δ))
    (r : ℚ) (hq : r.den ≤ H) : δ < |(r.den:ℝ)*α-(r.num:ℝ)| := by
  by_contra! he
  have qpos : 0 < (r.den : ℝ) := by exact_mod_cast r.den_pos
  have Hpos : 0 < (H : ℝ) := by exact_mod_cast hH
  have hq' : (r.den:ℝ) ≤ H := by exact_mod_cast hq
  have qone : 1 ≤ (r.den:ℝ) := by exact_mod_cast r.den_pos
  have h1 : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  obtain ⟨ht,hn⟩ := hα
  obtain ⟨ha,hb⟩ := ht
  change -(1/(2*(H:ℝ))) < α at ha
  change α ≤ -(1/(2*(H:ℝ)))+1 at hb
  have smallhalf : 1/(2*(H:ℝ)) ≤ 1/2 := by gcongr; linarith
  have halfq : (r.den:ℝ)*(1/(2*(H:ℝ))) ≤ 1/2 := by
    rw [← mul_div_assoc, mul_one]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have qfrac : 1/(2*(H:ℝ)) ≤ (r.den:ℝ)*(1/(2*(H:ℝ))) := by
    exact le_mul_of_one_le_left (by positivity) qone
  obtain ⟨hlo,hhi⟩ := abs_le.mp he
  have num0 : 0 ≤ r.num := by
    by_contra! hh
    have hh' : (r.num:ℝ) ≤ -1 := by exact_mod_cast (show r.num ≤ -1 by omega)
    nlinarith [mul_lt_mul_of_pos_left ha qpos]
  have numq : (r.num:ℝ) < r.den := by nlinarith [mul_le_mul_of_nonneg_left hb qpos.le]
  let a := r.num.natAbs
  have acast : (a:ℤ) = r.num := (Int.eq_natAbs_of_nonneg num0).symm
  have areal : (a:ℝ) = r.num := by exact_mod_cast acast
  have aq : a < r.den := by exact_mod_cast (areal.trans_lt numq)
  have mem : (r.den,a) ∈ centers H := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨r.den_pos,hq⟩,
      Finset.mem_range.mpr (aq.trans_le hq)⟩,aq,r.reduced⟩
  apply hn
  refine Set.mem_iUnion.mpr ⟨(r.den,a), Set.mem_iUnion.mpr ⟨mem,?_⟩⟩
  change (a:ℝ)/r.den-2*δ/r.den < α ∧ α ≤ (a:ℝ)/r.den+2*δ/r.den
  rw [← sub_div, ← add_div,div_lt_iff₀ qpos,le_div_iff₀ qpos,areal]
  constructor <;> nlinarith

end A252487Research

namespace A252487Research

theorem period_split {H : ℕ} {η : ℝ} (hη : 0 ≤ η) (hs : 2*(H:ℝ)*η < 1)
    (P : ℕ) :
    (∫ u in startPeriod H..startPeriod H+1, normalizedIntegrand P u) =
      (∫ u in majorSet H η, normalizedIntegrand P u) +
        ∫ u in minorSet H η, normalizedIntegrand P u := by
  have sub : majorSet H η ⊆ Ioc (startPeriod H) (startPeriod H+1) := by
    intro x hx
    obtain ⟨p,hp⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hmem,ha⟩ := Set.mem_iUnion.mp hp
    exact arc_in_period hη hs hmem ha
  rw [intervalIntegral.integral_of_le (by linarith),minorSet,
    setIntegral_sdiff (measurable_majorSet H η)
      ((normalized_continuous P).intervalIntegrable _ _).1 sub]
  abel

end A252487Research

end

section

open MeasureTheory

namespace A252487Research

/-- Both the Dirichlet error and twice that error give separated arcs in the chosen period. -/
theorem final_arc_parameters {P : ℕ} (hp : 2^3667200 ≤ P) :
    let H : ℕ := 2^(P.log2/4)
    let δ : ℝ := (H:ℝ)/(P:ℝ)^7
    0 < H ∧ 0 < δ ∧ δ < 1/(2*(H:ℝ)) ∧ 2*(H:ℝ)*(2*δ)<1 := by
  dsimp only
  let H : ℕ := 2^(P.log2/4)
  have hH : 0 < H := pow_pos (by decide) _
  have hP₀ : 8 ≤ P := (Nat.pow_le_pow_right (by decide : 0<2) (by decide : 3≤3667200)).trans hp
  have hP : 8 ≤ (P:ℝ) := by exact_mod_cast hP₀
  have hH' : 0 < (H:ℝ) := by exact_mod_cast hH
  have h₂ : (H:ℝ)^2 ≤ (P:ℝ) := by exact_mod_cast (majorCut_bounds hp).2
  have h₇ : 4*(H:ℝ)^2 < (P:ℝ)^7 := by
    have h₆ : (P:ℝ)^2 ≤ (P:ℝ)^7 := pow_le_pow_right₀ (by linarith) (by decide)
    nlinarith [mul_nonneg (show 0 ≤ (P:ℝ)-8 by linarith) (show 0 ≤ (P:ℝ) by positivity)]
  change 0 < H ∧ 0 < (H:ℝ)/(P:ℝ)^7 ∧ _ ∧ _
  refine ⟨hH, by positivity, ?_, ?_⟩
  · change (H:ℝ)/(P:ℝ)^7 < 1/(2*(H:ℝ))
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [sq_nonneg (H:ℝ)]
  · change 2*(H:ℝ)*(2*((H:ℝ)/(P:ℝ)^7))<1
    rw [←mul_div_assoc,←mul_div_assoc,div_lt_one (by positivity)]
    nlinarith

end A252487Research

end

section

open MeasureTheory Finset AddCircle Set
open scoped BigOperators

namespace A252487Research

noncomputable def broadPair (t : ℝ) := ‖broadIntegral t‖^64+‖broadIntegral (-t)‖^64
private theorem broadPair_cont : Continuous broadPair :=
  (broad_continuous.norm.pow 64).add ((broad_continuous.comp continuous_neg).norm.pow 64)

private theorem broadPair_le_two (t : ℝ) : broadPair t ≤ 2 := by
  have H (u : ℝ) := slot_integral_norm 1 u (.inl 0)
  change ‖broadIntegral _‖^64 + ‖broadIntegral _‖^64 ≤ _
  have h1 := pow_le_one₀ (norm_nonneg (broadIntegral t)) (H t) (n:=64)
  have h2 := pow_le_one₀ (norm_nonneg (broadIntegral (-t))) (H (-t)) (n:=64)
  linarith

theorem finite_broad_tail {T U : ℝ} (ht : 1≤T) (hu : T≤U) :
    (∫ t in T..U, broadPair t) ≤ 2^64*T^(-(57:ℝ)/7) := by
  have pair := broad_tail_moment_int T ht
  rw [intervalIntegral.integral_of_le hu]
  calc
    _ ≤ ∫ t in Ioi T, broadPair t := setIntegral_mono_set pair.1
      (Filter.Eventually.of_forall (fun x => by dsimp [broadPair]; positivity))
      (Filter.Eventually.of_forall (fun _ hx => hx.1))
    _ ≤ _ := pair.2

theorem finite_broad_all {U : ℝ} (hu : 0≤U) :
    (∫ t in (0:ℝ)..U, broadPair t) ≤ 2^65 := by
  have hi (y : ℝ) (hy : 0≤y) : (∫ t in (0:ℝ)..y, broadPair t) ≤ 2*y := by
    calc
      _ ≤ ∫ _ in (0:ℝ)..y, (2:ℝ) := intervalIntegral.integral_mono_on hy
        (broadPair_cont.intervalIntegrable _ _) intervalIntegrable_const (fun x _ => broadPair_le_two x)
      _ = _ := by simp [mul_comm]
  by_cases hU : U≤1
  · linarith [hi U hu, show (2:ℝ)≤2^65 by norm_num]
  · rw [← intervalIntegral.integral_add_adjacent_intervals (broadPair_cont.intervalIntegrable 0 1)
      (broadPair_cont.intervalIntegrable 1 U)]
    have K := finite_broad_tail (T:=1) le_rfl (le_of_not_ge hU)
    rw [Real.one_rpow, mul_one] at K
    linarith [hi 1 one_pos.le, show (2:ℝ)+2^64≤2^65 by norm_num]

noncomputable def arcSlice (P q a : ℕ) (U : ℝ) : ℂ :=
    ∫ t in -U..U, normalizedIntegrand P ((a:ℝ)/q+t/(P:ℝ)^7)

private theorem arc_slice_adjust (f : ℝ → ℂ) (hf : Continuous f) (l u : ℝ) :
    (∫ t in -u..u, f t)-(∫ t in -l..l, f t) = ∫ t in l..u, f t+f (-t) := by
  have hfneg : IntervalIntegrable (fun t => f (-t)) volume l u := (hf.comp continuous_neg).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) hfneg,
    intervalIntegral.integral_comp_neg]
  have h := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (hf.intervalIntegrable (-u) (-l))
    (hf.intervalIntegrable (-l) l)
  have h' := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (hf.intervalIntegrable (-u) l)
    (hf.intervalIntegrable l u)
  rw [← h', ← h]; abel

/-- Shell bound with real bound Z on q|t| and H on q. -/
theorem outer_shell {P : ℕ} (hp : 2^3667200≤P) (q a : ℕ) (hq : 0<q)
    {l u H Z : ℝ} (hl : 0≤l) (hu : l≤u) (hH : (q:ℝ)≤H) (hZ : (q:ℝ)*u≤Z) :
    ‖arcSlice P q a u-arcSlice P q a l‖ ≤
      2^64*(‖seventhB q a‖^64*(∫ t in l..u, broadPair t) +
        2*(u-l)*((3*H+24*Z)/P)^64) := by
  let s (t:ℝ) := normalizedIntegrand P ((a:ℝ)/q+t/(P:ℝ)^7)
  have sc : Continuous s := (normalized_continuous P).comp (by fun_prop)
  let E := ((3*H+24*Z)/P)^64
  let B := ‖seventhB q a‖^64
  let g (t:ℝ) := (2:ℝ)^64*(B*broadPair t+2*E)
  have gc : Continuous g := by exact (((broadPair_cont.const_mul B).add continuous_const).const_mul _)
  have ht (t:ℝ) (tz : |t|≤u) : ‖s t‖ ≤ 2^64*(B*‖broadIntegral t‖^64+E) := by
    have H0 := outer_product_bound hp q a hq t
    change ‖charE _ * _‖ ≤ _
    rw [norm_mul,show ∀ x, ‖charE x‖ = 1 from fun x => Complex.norm_exp_I_mul_ofReal _,one_mul]
    apply H0.trans
    dsimp [B,E]
    gcongr
    nlinarith [mul_le_mul_of_nonneg_left tz (Nat.cast_nonneg q)]
  change ‖(∫ t in -u..u, s t)-(∫ t in -l..l, s t)‖ ≤ _
  rw [arc_slice_adjust s sc]
  apply (intervalIntegral.norm_integral_le_integral_norm hu).trans
  have Hmono : (∫ t in l..u, ‖s t+s (-t)‖) ≤ ∫ t in l..u, g t :=
    intervalIntegral.integral_mono_on hu ((sc.add (sc.comp continuous_neg)).norm.intervalIntegrable _ _)
      (gc.intervalIntegrable _ _) (by
        intro t h
        have hpos : 0≤t := hl.trans h.1
        have h1 := ht t (by simpa only [abs_of_nonneg hpos] using h.2)
        have h2 := ht (-t) (by simpa only [abs_neg,abs_of_nonneg hpos] using h.2)
        apply (norm_add_le _ _).trans
        dsimp [g,broadPair]; linarith)
  apply Hmono.trans
  dsimp only [g]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((broadPair_cont.const_mul B).intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const_mul,intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  apply le_of_eq; ring


end A252487Research

end

section

open MeasureTheory Finset
open scoped BigOperators

namespace A252487Research

private theorem centers_cut {H Q : ℕ} (hQ : Q≤H) :
    (centers H).filter (fun p => p.1≤Q) = centers Q := by
  ext p
  simp only [centers, mem_filter, mem_product, mem_Icc, mem_range]
  omega

private theorem centers_sum (H : ℕ) (f : ℕ→ℕ→ℝ) :
    ∑ p ∈ centers H, f p.1 p.2 = ∑ q ∈ Icc 1 H, ∑ a ∈ reducedNums q, f q a := by
  rw [centers,sum_filter,sum_product]
  apply sum_congr rfl
  intro q hq
  have qH := (mem_Icc.mp hq).2
  rw [reducedNums,sum_filter]
  calc
    _ = ∑ a ∈ range q, (if a<q ∧ a.Coprime q then f q a else 0) := by
      symm
      apply sum_subset (range_mono qH)
      intro i _ hi
      simp only [mem_range] at hi
      simp [hi]
    _ = _ := sum_congr rfl fun i hi => by simp [(mem_range.mp hi)]

private theorem weighted_centers {H : ℕ} (S : Finset ℕ) (p : ℕ → Prop) [DecidablePred p]
    (hs : S = (Icc 1 H).filter p) :
    ∑ x ∈ centers H, (if p x.1 then ‖seventhB x.1 x.2‖^64 else 0) =
      ∑ q ∈ S, numeratorNorm q 64 := by
  rw [hs, sum_filter]
  change (∑ x ∈ centers H, (fun q a => if p q then ‖seventhB q a‖^64 else 0) x.1 x.2) = _
  rw [centers_sum H (fun q a => if p q then ‖seventhB q a‖^64 else 0)]
  apply sum_congr rfl; intro q _
  by_cases h : p q <;> simp [h,numeratorNorm]

private theorem center_shell_error {P H Q : ℕ} (hp : 2^3667200≤P) (T : ℝ)
    (hT : 1≤T) (hQT : (Q:ℝ)*T ≤ 2*H) {p : ℕ×ℕ} (hc : p∈centers H) :
    ‖arcSlice P p.1 p.2 (2*(H:ℝ)/p.1) -
        (if p.1≤Q then arcSlice P p.1 p.2 T else 0)‖ ≤
      (2:ℝ)^64*(2^65*(if Q<p.1 then ‖seventhB p.1 p.2‖^64 else 0) +
        (2^64*T^(-(57:ℝ)/7))*‖seventhB p.1 p.2‖^64 +
        4*H*(51*(H:ℝ)/P)^64) := by
  obtain ⟨qpos,qH,_,_⟩ := center_info hc
  have q0 : 0 < (p.1:ℝ) := by exact_mod_cast qpos
  have q1 : 1 ≤ (p.1:ℝ) := by exact_mod_cast qpos
  have hull : (p.1:ℝ) ≤ H := by exact_mod_cast qH
  let u : ℝ := 2*H/p.1
  have hz : (p.1:ℝ)*u ≤ 2*(H:ℝ) := by dsimp [u]; apply le_of_eq; field_simp
  have u0 : 0 ≤ u := by dsimp [u]; positivity
  have uH : u≤2*H := div_le_self (by positivity) q1
  have he : (3*(H:ℝ)+24*(2*H:ℝ)) = 51*H := by ring
  have b0 := pow_nonneg (norm_nonneg (seventhB p.1 p.2)) 64
  have e0 : 0 ≤ (51*(H:ℝ)/P)^64 := pow_nonneg (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg H)) (Nat.cast_nonneg P)) _
  have k0 : 0 ≤ (2:ℝ)^64 * T^(-(57:ℝ)/7) :=
    mul_nonneg (pow_nonneg (by norm_num) _) (Real.rpow_nonneg (by linarith only [hT]) _)
  by_cases cs : p.1≤Q
  · have hu : T≤u := by
      apply (le_div_iff₀ q0).mpr
      have hq : (p.1:ℝ)≤Q := by exact_mod_cast cs
      nlinarith [mul_le_mul_of_nonneg_left hq (by linarith : 0≤T)]
    have K := outer_shell hp p.1 p.2 qpos (by linarith : 0≤T) hu hull hz
    have B := finite_broad_tail hT hu
    rw [he] at K
    simp only [if_pos cs,if_neg (Nat.not_lt.mpr cs),mul_zero,zero_add]
    apply K.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_comm _ (‖seventhB p.1 p.2‖ ^ 64)]
    exact add_le_add (mul_le_mul_of_nonneg_left B b0) (mul_le_mul_of_nonneg_right (by linarith only [uH,hT]) e0)
  · have K := outer_shell hp p.1 p.2 qpos (l:=0) le_rfl u0 hull hz
    rw [he] at K
    simp only [if_neg cs,if_pos (Nat.lt_of_not_ge cs),sub_zero]
    have ze : arcSlice P p.1 p.2 0 = 0 := by simp [arcSlice]
    rw [ze, sub_zero,sub_zero] at K
    apply K.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have B := mul_le_mul_of_nonneg_left (finite_broad_all u0) (pow_nonneg (norm_nonneg (seventhB p.1 p.2)) 64)
    have E := mul_le_mul_of_nonneg_right (by linarith : 2*u≤4*H)
      (pow_nonneg (by positivity : (0:ℝ)≤51*H/P) 64)
    have J := mul_nonneg k0 b0
    rw [mul_comm (‖seventhB p.1 p.2‖^64) ((2:ℝ)^65)] at B
    linarith only [B,E,J]


/-- Summing all major-arc shells after rescaling each arc to the t-coordinate. -/
theorem pruned_slices {P H Q : ℕ} (hp : 2^3667200≤P) (T : ℝ)
    (hT : 1≤T) (hQT : (Q:ℝ)*T ≤ 2*H) (qh : Q≤H) (q0 : 0<Q) :
    ‖(∑ p ∈ centers H, arcSlice P p.1 p.2 (2*(H:ℝ)/p.1)) - coreMass P Q T‖ ≤
      (2:ℝ)^64*(2^65*(2^90/(Q:ℝ)^4) +
        (2^64*T^(-(57:ℝ)/7))*2^91 +
        4*(H:ℝ)^3*(51*(H:ℝ)/P)^64) := by
  rw [coreMass, ← centers_cut qh, sum_filter]
  change ‖(∑ p ∈ centers H, arcSlice P p.1 p.2 _) -
      (∑ p ∈ centers H, if p.1≤Q then arcSlice P p.1 p.2 T else 0)‖ ≤ _
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum fun p hp' => center_shell_error hp T hT hQT hp').trans
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  have tail : (∑ x ∈ centers H, (if Q < x.1 then ‖seventhB x.1 x.2‖^64 else 0)) ≤
      2^90/(Q:ℝ)^4 := by
    rw [weighted_centers ((Icc 1 H).filter fun q => Q<q) (fun q => Q<q) rfl]
    exact series_tail_64 _ Q q0 fun _ h => (mem_filter.mp h).2
  have total : (∑ p ∈ centers H, ‖seventhB p.1 p.2‖^64) ≤ (2:ℝ)^91 := by
    rw [centers_sum H (fun q a => ‖seventhB q a‖^64)]
    exact series_total_64 _ fun _ h => (mem_Icc.mp h).1
  have sz : ((centers H).card:ℝ) ≤ (H:ℝ)^2 := by exact_mod_cast centers_card H
  have t0 : 0≤T^(-(57:ℝ)/7) := Real.rpow_nonneg (by linarith only [hT]) _
  apply add_le_add (add_le_add (mul_le_mul_of_nonneg_left tail (by norm_num))
    (mul_le_mul_of_nonneg_left total (mul_nonneg (by norm_num) t0)))
  let E := (51*(H:ℝ)/P)^64
  have e0 : 0≤E := pow_nonneg (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg H)) (Nat.cast_nonneg P)) _
  change 4*(H:ℝ)*(((centers H).card:ℝ)*E) ≤ 4*(H:ℝ)^3*E
  calc
    _ ≤ 4*(H:ℝ)*((H:ℝ)^2*E) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right sz e0) (mul_nonneg (by norm_num) (Nat.cast_nonneg H))
    _ = _ := by ring

theorem scaled_major_pruning {P H Q : ℕ} (hp : 2^3667200≤P) (T : ℝ)
    (hT : 1≤T) (hQT : (Q:ℝ)*T ≤ 2*H) (qh : Q≤H) (q0 : 0<Q)
    (hs : 2*(H:ℝ)*(2*(H:ℝ)/(P:ℝ)^7)<1) :
    ‖((P:ℂ)^7)*(∫ α in majorSet H (2*H/(P:ℝ)^7), normalizedIntegrand P α) -
        coreMass P Q T‖ ≤ (2:ℝ)^64*(2^65*(2^90/(Q:ℝ)^4) +
          (2^64*T^(-(57:ℝ)/7))*2^91 + 4*(H:ℝ)^3*(51*(H:ℝ)/P)^64) := by
  have hpN := (pow_pos (by decide) _).trans_le hp
  have hpR : 0 < (P:ℝ)^7 := pow_pos (by exact_mod_cast hpN) _
  have eta : 0 ≤ 2*(H:ℝ)/(P:ℝ)^7 := by positivity
  have scaled := scaled_major_integral (normalizedIntegrand P) (normalized_continuous P)
    ((P:ℝ)^7) hpR eta hs
  push_cast at scaled
  rw [scaled]
  have replace : ∀ p ∈ centers H,
      (P:ℝ)^7*arcRadius (2*H/(P:ℝ)^7) p = 2*H/p.1 := by
    intro p h
    have pq : (p.1:ℝ) ≠ 0 := by exact_mod_cast (center_info h).1.ne'
    dsimp [arcRadius]; field_simp
  convert pruned_slices hp T hT hQT qh q0 using 3
  apply sum_congr rfl
  intro p h
  rw [replace p h]; rfl


end A252487Research

end

section

open MeasureTheory

namespace A252487Research

theorem major_window_size {P H : ℕ} (hp : 2≤P) (hh : H^2≤P) :
    2*(H:ℝ)*(2*(H:ℝ)/(P:ℝ)^7)<1 := by
  have h : (2:ℝ) ≤ P := by exact_mod_cast hp
  have pp : 0<(P:ℝ) := by linarith
  have hr : (H:ℝ)^2 ≤ P := by exact_mod_cast hh
  rw [← mul_div_assoc]
  apply (div_lt_iff₀ (pow_pos pp _)).mpr
  have h6 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) h 6
  nlinarith only [mul_le_mul_of_nonneg_right h6 pp.le,hr,pp]

set_option maxRecDepth 8192 in
theorem major_accurate {P : ℕ} (hp : 2^3667200≤P) :
    let H := 2^(P.log2/4)
    ‖(P:ℂ)^7*(∫ α in majorSet H (2*H/(P:ℝ)^7), normalizedIntegrand P α) -
      coreMass P (2^700) (2^700)‖ ≤ (2:ℝ)^(-110:ℤ) := by
  let H := 2^(P.log2/4)
  change ‖(P:ℂ)^7*(∫ α in majorSet H (2*H/(P:ℝ)^7), normalizedIntegrand P α) - _‖ ≤ _
  let Q : ℕ := 2^700
  let T := (2:ℝ)^700
  have q0 : 0<Q := pow_pos (by decide) _
  have t0 : 1≤T := one_le_pow₀ (by norm_num)
  have eqt : (Q:ℝ)=T := by simp only [Q,T,Nat.cast_pow,Nat.cast_ofNat]
  obtain ⟨hlo,hhi⟩ := majorCut_bounds hp
  have lo : (Q:ℝ)*(Q:ℝ) ≤ H := by exact_mod_cast hlo
  have h2 : (H:ℝ)^2 ≤ P := by exact_mod_cast hhi
  have hqt : (Q:ℝ)*T ≤ 2*H := by rw [←eqt]; linarith only [lo,show (0:ℝ)≤H from Nat.cast_nonneg H]
  have hqh : Q≤H := (Nat.le_mul_of_pos_right Q q0).trans hlo
  have p2 : 2 ≤ P := (Nat.pow_le_pow_right (by decide : 0<2) (by decide : 1≤3667200)).trans hp
  have win := major_window_size p2 hhi
  have X := scaled_major_pruning hp T t0 hqt hqh q0 win
  apply X.trans
  apply le_trans _ (outer_arithmetic (by simpa only [eqt] using lo) h2)
  rw [eqt]
  have neg : T^(-(57:ℝ)/7) ≤ 1/T^2 := calc
    _ ≤ T^(-(2:ℝ)) := Real.rpow_le_rpow_of_exponent_le t0 (by norm_num)
    _ = _ := by rw [Real.rpow_neg (zero_le_one.trans t0)]; norm_num [one_div]
  have tw : (2:ℝ)^64 ≤ 2^70 := by norm_num
  have a1 : (2:ℝ)^65 ≤ 2^70 := by norm_num
  change (2:ℝ)^64*(2^65*(2^90/T^4) + 2^64*T^(-(57:ℝ)/7)*2^91 + _) ≤
    2^64*(2^70*(2^90/T^4)+2^70/T^2*2^91+_)
  rw [div_eq_mul_one_div (2^70:ℝ)]
  gcongr

set_option maxRecDepth 8192 in
theorem major_norm_lower {P : ℕ} (hp : 2^3667200≤P) :
    let H := 2^(P.log2/4)
    (2:ℝ)^(-85:ℤ) < ‖(P:ℂ)^7*(∫ α in majorSet H (2*H/(P:ℝ)^7), normalizedIntegrand P α)‖ := by
  intro H
  have lower (M C : ℂ) (hm : ‖M-C‖ ≤ (2:ℝ)^(-110:ℤ)) (hc : (2:ℝ)^(-84:ℤ) < ‖C‖) :
      (2:ℝ)^(-85:ℤ) < ‖M‖ := by
    have t := norm_sub_norm_le C M
    rw [norm_sub_rev] at t
    linarith only [hm,hc,t, show (2:ℝ)^(-85:ℤ)+2^(-110:ℤ)≤2^(-84:ℤ) by norm_num]
  exact lower _ (coreMass P (2^700) (2^700)) (major_accurate (P:=P) hp) (core_mass_norm (P:=P) hp)



/-- The main-term form expected by the major/minor recombination theorem. -/
theorem major_main_error {P : ℕ} (hp : 2^3667200≤P) :
    let H := 2^(P.log2/4)
    ‖(((P:ℝ)^7:ℝ):ℂ)*(∫ α in majorSet H (2*((H:ℝ)/(P:ℝ)^7)), normalizedIntegrand P α) -
      (∑ p ∈ centers (2^700), arithFactor P p.1 p.2)*
        (∫ t in -(2:ℝ)^700..2^700,archFactor P t)‖ ≤ (2:ℝ)^(-100:ℤ) := by
  intro H
  have e := major_accurate (P:=P) hp
  have c := core_mass_accurate (P:=P) hp
  rw [← mul_div_assoc]
  push_cast
  exact (norm_sub_le_norm_sub_add_norm_sub _ (coreMass P (2^700) (2^700)) _).trans
    ((add_le_add e c).trans (by norm_num))


end A252487Research

end

section

namespace A252487Research

/-- Outside arcs of radius K/(qP^7), Dirichlet supplies a reduced rational
with denominator in the interval needed by the normalized Weyl estimate. -/
theorem minor_dirichlet (P K : ℕ) (α : ℝ) (hK : 0<K) (hKP : K ≤ P^7)
    (outside : ∀ r : ℚ, r.den < K → K/(P:ℝ)^7 < |r.den*α-r.num|) :
    ∃ r : ℚ, K ≤ r.den ∧ r.den*K ≤ 2*P^7 ∧
        IsCoprime (r.den:ℤ) r.num ∧ |r.den*α-r.num| ≤ 1/(r.den:ℝ) := by
  let Q := P^7/K
  have hQ : 0<Q := Nat.div_pos hKP hK
  obtain ⟨r,close,den⟩ := Real.exists_rat_abs_sub_le_and_den_le α hQ
  have hr := r.pos
  have qr : (0:ℝ)<r.den := by exact_mod_cast hr
  have kk : (0:ℝ)<K := by exact_mod_cast hK
  have pp : (0:ℝ)<(P:ℝ)^7 := by exact_mod_cast hK.trans_le hKP
  have qrp : (0:ℝ)<(Q:ℝ)+1 := by positivity
  have dist : |r.den*α-r.num| ≤ 1/((Q:ℝ)+1) := calc
    _ = (r.den:ℝ)*|α-(r:ℝ)| := by
      rw [←abs_of_pos qr,←abs_mul]
      congr 1
      rw [Rat.cast_def]
      field_simp
      rw [abs_of_pos qr,mul_comm]
    _ ≤ (r.den:ℝ)*(1/(((Q:ℝ)+1)*r.den)) := mul_le_mul_of_nonneg_left close qr.le
    _ = _ := by field_simp
  have err : 1/((Q:ℝ)+1) ≤ K/(P:ℝ)^7 := by
    apply (div_le_div_iff₀ qrp pp).mpr
    have hd : P^7 ≤ K*(Q+1) := by
      have h := Nat.mod_add_div (P^7) K
      have hl := Nat.mod_lt (P^7) hK
      dsimp [Q]
      rw [Nat.mul_add,mul_one]
      omega
    exact_mod_cast (by simpa using hd : 1*P^7 ≤ K*(Q+1))
  have qlo : K≤r.den := by
    by_contra! h
    exact (outside r h).not_ge (dist.trans err)
  refine ⟨r,qlo,?_,?_,?_⟩
  · have hd := (Nat.mul_le_mul_right K den).trans (Nat.div_mul_le_self (P^7) K)
    omega
  · exact Int.isCoprime_iff_nat_coprime.mpr (by simpa using r.reduced.symm)
  · apply dist.trans
    apply one_div_le_one_div_of_le qr
    exact_mod_cast (show r.den ≤ Q+1 by omega)

end A252487Research

end

section

namespace A252487Research

/-- Domain common to an interval and its shift. -/
def shiftDom (s : Finset ℤ) (h : ℤ) := s.filter (fun x => x+h ∈ s)

/-- Multiplicative difference of a complex phase. -/
noncomputable def shiftPhase (f : ℤ → ℂ) (h x : ℤ) := f (x+h) * (starRingEnd ℂ) (f x)

theorem correlation_identity {s H : Finset ℤ} (f : ℤ → ℂ)
    (cover : ∀ x ∈ s, ∀ y ∈ s, y-x ∈ H) :
    (∑ x ∈ s, f x) * (starRingEnd ℂ) (∑ x ∈ s, f x) =
      ∑ h ∈ H, ∑ x ∈ shiftDom s h, shiftPhase f h x := by
  classical
  have row (x : ℤ) (hx : x ∈ s) :
      (∑ h ∈ H with x+h ∈ s, shiftPhase f h x) = ∑ y ∈ s, f y * (starRingEnd ℂ) (f x) := by
    apply Finset.sum_bij' (fun h _ => x+h) (fun y _ => y-x)
    · intro h hh
      exact (Finset.mem_filter.mp hh).2
    · intro y hy
      exact Finset.mem_filter.mpr ⟨cover x hx y hy, by simpa using hy⟩
    · intro h _
      omega
    · intro y _
      omega
    · intro h _
      rfl
  calc
    _ = ∑ x ∈ s, ∑ y ∈ s, f y * (starRingEnd ℂ) (f x) := by
      rw [map_sum, Finset.mul_sum]
      simp_rw [Finset.sum_mul]
    _ = ∑ x ∈ s, ∑ h ∈ H, if x+h ∈ s then shiftPhase f h x else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [← row x hx, Finset.sum_filter]
    _ = _ := by
      rw [Finset.sum_comm]
      simp [shiftDom, Finset.sum_filter]

theorem single_weyl_difference {s H : Finset ℤ} (f : ℤ → ℂ)
    (cover : ∀ x ∈ s, ∀ y ∈ s, y-x ∈ H) :
    ‖∑ x ∈ s, f x‖^2 ≤ ∑ h ∈ H, ‖∑ x ∈ shiftDom s h, shiftPhase f h x‖ := by
  have h := congrArg norm (correlation_identity f cover)
  rw [norm_mul, RCLike.norm_conj, ← sq] at h
  rw [h]
  exact norm_sum_le _ _

/-- Positive sum over all ordered shift choices, evaluated by recursion. -/
noncomputable def diffNorm (H : Finset ℤ) : ℕ → Finset ℤ → (ℤ → ℂ) → ℝ
  | 0, s, f => ‖∑ x ∈ s, f x‖
  | j+1, s, f => ∑ h ∈ H, diffNorm H j (shiftDom s h) (shiftPhase f h)

private theorem sum_pow_twoPow {ι : Type*} (H : Finset ι) (v : ι → ℝ) (r : ℕ) :
    (∑ i ∈ H, v i)^(2^r) ≤ (H.card:ℝ)^(2^r-1) * ∑ i ∈ H, (v i)^(2^r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hr : 0 < 2^r := by positivity
    have cauchy := Finset.sum_mul_sq_le_sq_mul_sq H (fun _ => (1:ℝ)) (fun i => (v i)^(2^r))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at cauchy
    by_cases hz : r = 0
    · subst r
      simpa using cauchy
    have hex : Even (2^r) := Even.pow_of_ne_zero (by decide : Even 2) hz
    have hm : 0 ≤ (∑ i ∈ H, v i)^(2^r) := hex.pow_nonneg _
    have hexp : 2^(r+1)-1 = (2^r-1)*2+1 := by rw [pow_succ]; omega
    calc
      _ = ((∑ i ∈ H, v i)^(2^r))^2 := by rw [pow_succ, pow_mul]
      _ ≤ ((H.card:ℝ)^(2^r-1) * ∑ i ∈ H, (v i)^(2^r))^2 := by gcongr
      _ = (H.card:ℝ)^((2^r-1)*2) * (∑ i ∈ H, (v i)^(2^r))^2 := by rw [mul_pow, pow_mul]
      _ ≤ (H.card:ℝ)^((2^r-1)*2) * ((H.card:ℝ) * ∑ i ∈ H, ((v i)^(2^r))^2) :=
        mul_le_mul_of_nonneg_left cauchy (by positivity)
      _ = _ := by rw [hexp, pow_succ, mul_assoc]; simp only [pow_succ (2:ℕ) r, pow_mul]

/-- The shift-count exponent obtained by successive Cauchy–Schwarz bounds. -/
def weylExponent : ℕ → ℕ
  | 0 => 0
  | r+1 => 2^r-1+weylExponent r

theorem iterated_weyl_difference {s H : Finset ℤ} (r : ℕ) (f : ℤ → ℂ)
    (cover : ∀ x ∈ s, ∀ y ∈ s, y-x ∈ H) :
    ‖∑ x ∈ s, f x‖^(2^r) ≤ (H.card:ℝ)^(weylExponent r) * diffNorm H r s f := by
  induction r generalizing s f with
  | zero => simp [weylExponent, diffNorm]
  | succ r ih =>
    let v (h : ℤ) := ‖∑ x ∈ shiftDom s h, shiftPhase f h x‖
    have hv := single_weyl_difference f cover
    have inner (h : ℤ) : (v h)^(2^r) ≤ (H.card:ℝ)^(weylExponent r) *
        diffNorm H r (shiftDom s h) (shiftPhase f h) := by
      apply ih
      intro x hx y hy
      exact cover x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
    calc
      _ = (‖∑ x ∈ s, f x‖^2)^(2^r) := by rw [← pow_mul]; congr 1; omega
      _ ≤ (∑ h ∈ H, v h)^(2^r) := pow_le_pow_left₀ (by positivity) hv _
      _ ≤ _ := sum_pow_twoPow H v r
      _ ≤ (H.card:ℝ)^(2^r-1) * ∑ h ∈ H, (H.card:ℝ)^(weylExponent r) *
            diffNorm H r (shiftDom s h) (shiftPhase f h) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum fun h _ => inner h
      _ = _ := by rw [← Finset.mul_sum, ← mul_assoc, ← pow_add]; rfl

/-- Six Weyl differences for a degree-seven phase, before the final
geometric-progression estimate. This holds for arbitrary complex weights. -/
theorem sixth_weyl_difference {s H : Finset ℤ} (f : ℤ → ℂ)
    (cover : ∀ x ∈ s, ∀ y ∈ s, y-x ∈ H) :
    ‖∑ x ∈ s, f x‖^64 ≤ (H.card:ℝ)^57 * diffNorm H 6 s f := by
  simpa [weylExponent] using iterated_weyl_difference 6 f cover

open Polynomial

/-- Additive difference of an integer polynomial with step h. -/
noncomputable def polynomialDiff (h : ℤ) (p : ℤ[X]) : ℤ[X] := taylor h p - p

theorem polynomialDiff_eval (h x : ℤ) (p : ℤ[X]) :
    (polynomialDiff h p).eval x = p.eval (x+h) - p.eval x := by
  simp [polynomialDiff, taylor_eval]

/-- Differencing a polynomial of degree at most d+1 lowers the degree bound
by one and multiplies the old top coefficient by (d+1)h. Zero shifts are allowed. -/
theorem polynomialDiff_top (p : ℤ[X]) (h : ℤ) (d : ℕ) (hd : p.natDegree ≤ d+1) :
    (polynomialDiff h p).natDegree ≤ d ∧
    (polynomialDiff h p).coeff d = (d+1:ℕ) * h * p.coeff (d+1) := by
  constructor
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [polynomialDiff, coeff_sub]
    by_cases he : n = p.natDegree
    · subst n
      simp
    · have hp : p.natDegree < n := by omega
      simp [coeff_eq_zero_of_natDegree_lt hp,
        coeff_eq_zero_of_natDegree_lt (show (taylor h p).natDegree < n by simpa using hp)]
  · have small : (hasseDeriv d p).natDegree ≤ 1 := by
      have := natDegree_hasseDeriv_le p d
      omega
    have linear := eq_X_add_C_of_natDegree_le_one small
    rw [polynomialDiff, coeff_sub, taylor_coeff]
    conv_lhs => lhs; rw [linear, eval_add, eval_mul, eval_C, eval_X, eval_C]
    simp [hasseDeriv_coeff, Nat.add_comm, Nat.choose_succ_self_right]
    ring

noncomputable def iteratedPolynomialDiff (p : ℤ[X]) (steps : List ℤ) : ℤ[X] :=
  steps.foldl (fun q h => polynomialDiff h q) p

theorem iteratedPolynomialDiff_top (p : ℤ[X]) (steps : List ℤ) (d : ℕ)
    (hd : p.natDegree ≤ d+steps.length) :
    (iteratedPolynomialDiff p steps).natDegree ≤ d ∧
    (iteratedPolynomialDiff p steps).coeff d =
      ((d+1).ascFactorial steps.length : ℕ) * steps.prod * p.coeff (d+steps.length) := by
  induction steps generalizing p with
  | nil => simpa [iteratedPolynomialDiff] using hd
  | cons h t ih =>
    have bound : p.natDegree ≤ (d+t.length)+1 := by simpa [Nat.add_assoc] using hd
    obtain ⟨hdeg,hcoeff⟩ := polynomialDiff_top p h (d+t.length) bound
    obtain ⟨deg,coeff⟩ := ih (polynomialDiff h p) hdeg
    refine ⟨deg,?_⟩
    change (iteratedPolynomialDiff (polynomialDiff h p) t).coeff d = _
    rw [coeff,hcoeff,List.length_cons,List.prod_cons,Nat.ascFactorial_succ]
    rw [show d + (t.length + 1) = (d+t.length)+1 by omega]
    push_cast
    ring

theorem sixth_polynomial_phase (steps : List ℤ) (nsteps : steps.length = 6) :
    ∃ c : ℤ, ∀ x : ℤ, (iteratedPolynomialDiff (X^7) steps).eval x =
      5040 * steps.prod * x + c := by
  have hd : (X^7 : ℤ[X]).natDegree ≤ 1+steps.length := by simp [nsteps]
  obtain ⟨deg,coeff⟩ := iteratedPolynomialDiff_top (X^7) steps 1 hd
  have lin := eq_X_add_C_of_natDegree_le_one deg
  refine ⟨(iteratedPolynomialDiff (X^7) steps).coeff 0, fun x => ?_⟩
  conv_lhs => rw [lin, eval_add, eval_mul, eval_C, eval_X, eval_C, coeff]
  norm_num [nsteps, Nat.ascFactorial]

theorem shiftPhase_fourier (p : ℤ[X]) (θ : AddCircle (1:ℝ)) (h x : ℤ) :
    shiftPhase (fun y => fourier (p.eval y) θ) h x =
      fourier ((polynomialDiff h p).eval x) θ := by
  rw [polynomialDiff_eval, sub_eq_add_neg, fourier_add, fourier_neg]
  rfl

theorem shiftDom_Ico (a b h : ℤ) :
    shiftDom (Finset.Ico a b) h = Finset.Ico (max a (a-h)) (min b (b-h)) := by
  ext x
  simp [shiftDom]
  omega

private theorem fourier_nat_mul (m : ℤ) (θ : AddCircle (1:ℝ)) (j : ℕ) :
    fourier (m*(j:ℤ)) θ = (fourier m θ)^j := by
  induction j with
  | zero => simp
  | succ j ih => simp only [Nat.cast_succ, mul_add, mul_one, fourier_add, ih, pow_succ]

private theorem linearPhase_sum (a b m c : ℤ) (θ : AddCircle (1:ℝ)) :
    ∑ x ∈ Finset.Ico a b, fourier (m*x+c) θ =
      fourier (m*a+c) θ * ∑ j ∈ Finset.range ((b-a).toNat), (fourier m θ)^j := by
  rw [Finset.mul_sum]
  apply Finset.sum_bij' (fun x _ => (x-a).toNat) (fun j _ => a+(j:ℤ))
  · intro x hx
    simp only [Finset.mem_Ico] at hx
    simp only [Finset.mem_range]
    omega
  · intro j hj
    simp only [Finset.mem_range] at hj
    simp only [Finset.mem_Ico]
    omega
  · intro x hx
    simp only [Finset.mem_Ico] at hx
    omega
  · intro j _
    omega
  · intro x hx
    simp only [Finset.mem_Ico] at hx
    rw [← fourier_nat_mul, ← fourier_add, Int.toNat_of_nonneg (by omega)]
    congr 2
    ring

/-- The capped geometric-progression bound at frequency m, including the
resonant case where the fourier character equals 1. -/
noncomputable def geometricCap (P : ℕ) (θ : AddCircle (1:ℝ)) (m : ℤ) : ℝ :=
  if fourier m θ = 1 then P else min (P:ℝ) (2 / ‖fourier m θ - 1‖)

theorem linearPhase_bound (a b m c : ℤ) (P : ℕ) (hP : (b-a).toNat ≤ P)
    (θ : AddCircle (1:ℝ)) :
    ‖∑ x ∈ Finset.Ico a b, fourier (m*x+c) θ‖ ≤ geometricCap P θ m := by
  rw [linearPhase_sum, norm_mul, fourier_apply (n := m*a+c), Circle.norm_coe, one_mul]
  let z := fourier m θ
  have hz : ‖z‖ = 1 := Circle.norm_coe _
  let k := (b-a).toNat
  have hsize : ‖∑ j ∈ Finset.range k, z^j‖ ≤ (P:ℝ) := calc
    _ ≤ ∑ j ∈ Finset.range k, ‖z^j‖ := norm_sum_le _ _
    _ = (k:ℝ) := by simp [norm_pow,hz]
    _ ≤ _ := by exact_mod_cast hP
  change ‖∑ j ∈ Finset.range k, z^j‖ ≤ if z=1 then (P:ℝ) else min (P:ℝ) (2/‖z-1‖)
  by_cases h1 : z=1
  · rw [if_pos h1]
    exact hsize
  · rw [if_neg h1]
    refine le_min hsize ((le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr h1))).mpr ?_)
    rw [← norm_mul, geom_sum_mul]
    have ht := norm_sub_le (z^k) 1
    norm_num [norm_pow,hz] at ht
    exact ht

/-- The sum of a weight over all ordered lists of r shifts in H. -/
noncomputable def shiftSum (H : Finset ℤ) : ℕ → (List ℤ → ℝ) → ℝ
  | 0, w => w []
  | r+1, w => ∑ h ∈ H, shiftSum H r (fun tail => w (h::tail))

private theorem diffNorm_polynomial_bound (P : ℕ) (H : Finset ℤ) (θ : AddCircle (1:ℝ))
    (r : ℕ) (p : ℤ[X]) (a b : ℤ) (hP : (b-a).toNat ≤ P) (m : List ℤ → ℤ)
    (hlin : ∀ t : List ℤ, t.length = r → ∃ c : ℤ, ∀ x : ℤ,
      (iteratedPolynomialDiff p t).eval x = m t*x+c) :
    diffNorm H r (Finset.Ico a b) (fun x => fourier (p.eval x) θ) ≤
      shiftSum H r (fun t => geometricCap P θ (m t)) := by
  induction r generalizing p a b m with
  | zero =>
    obtain ⟨c,hc⟩ := hlin [] rfl
    change ‖∑ x ∈ Finset.Ico a b, fourier (p.eval x) θ‖ ≤ geometricCap P θ (m [])
    change ∀ x : ℤ, p.eval x = m []*x+c at hc
    simp_rw [hc]
    exact linearPhase_bound _ _ _ _ _ hP _
  | succ r ih =>
    change (∑ h ∈ H, _) ≤ ∑ h ∈ H, _
    apply Finset.sum_le_sum
    intro h _
    rw [shiftDom_Ico]
    have heq : shiftPhase (fun y => fourier (p.eval y) θ) h =
        fun x => fourier ((polynomialDiff h p).eval x) θ := funext (shiftPhase_fourier p θ h)
    rw [heq]
    refine ih _ _ _ ?_ (fun t => m (h::t)) ?_
    · omega
    · intro t ht
      exact hlin (h::t) (by simp [ht])

/-- Explicit sixth-difference Weyl inequality for ordinary seventh-power sums.
The terminal weight has frequency 5040 times the product of the six shifts. -/
theorem seventh_power_weyl (P : ℕ) (θ : AddCircle (1:ℝ)) (a b : ℤ)
    (hP : (b-a).toNat ≤ P) :
    ‖∑ x ∈ Finset.Ico a b, fourier (x^7) θ‖^64 ≤
      (2*(P:ℝ))^57 * shiftSum (Finset.Ioo (-(P:ℤ)) (P:ℤ)) 6
        (fun t => geometricCap P θ (5040*t.prod)) := by
  let H := Finset.Ioo (-(P:ℤ)) (P:ℤ)
  let f := fun x : ℤ => fourier (x^7) θ
  have cover : ∀ x ∈ Finset.Ico a b, ∀ y ∈ Finset.Ico a b, y-x ∈ H := by
    intro x hx y hy
    simp only [Finset.mem_Ico] at hx hy
    simp only [H,Finset.mem_Ioo]
    omega
  have hD := diffNorm_polynomial_bound P H θ 6 (X^7) a b hP
    (fun t => 5040*t.prod) sixth_polynomial_phase
  have hcard : (H.card:ℝ) ≤ 2*(P:ℝ) := by
    have hc : H.card ≤ 2*P := by simp only [H,Int.card_Ioo]; omega
    exact_mod_cast hc
  have hnn (r : ℕ) (s : Finset ℤ) (g : ℤ → ℂ) : 0 ≤ diffNorm H r s g := by
    induction r generalizing s g with
    | zero => exact norm_nonneg _
    | succ r ih => exact Finset.sum_nonneg fun h _ => ih _ _
  apply (sixth_weyl_difference f cover).trans
  apply mul_le_mul (pow_le_pow_left₀ (by positivity) hcard 57) _ (hnn ..) (by positivity)
  simpa [f] using hD

/-- Distance of a real phase to the nearest integer. -/
noncomputable def nearestDist (x : ℝ) : ℝ := |x - (round x : ℤ)|

theorem chord_ge_nearest (m : ℤ) (α : ℝ) :
    4 * nearestDist ((m:ℝ)*α) ≤ ‖fourier m (α : AddCircle (1:ℝ)) - 1‖ := by
  let x := (m:ℝ)*α
  let k := round x
  let t := x-(k:ℝ)
  have hsmall : |t| ≤ 1/2 := abs_sub_round x
  have arg : |Real.pi*t| ≤ Real.pi/2 := by
    rw [abs_mul,abs_of_pos Real.pi_pos]
    nlinarith [mul_le_mul_of_nonneg_left hsmall Real.pi_pos.le]
  have sine := Real.mul_abs_le_abs_sin arg
  rw [abs_mul,abs_of_pos Real.pi_pos] at sine
  have hpi : 2/Real.pi*(Real.pi*|t|) = 2*|t| := by field_simp
  rw [hpi] at sine
  have hphase : fourier m (α : AddCircle (1:ℝ)) =
      Complex.exp (Complex.I * (((2 * Real.pi * t : ℝ)) : ℂ)) := by
    rw [fourier_coe_apply]
    have hper := Complex.exp_int_mul_two_pi_mul_I k
    calc
      _ = Complex.exp (Complex.I * (((2*Real.pi*t:ℝ)):ℂ) +
            (k:ℂ) * (2*(Real.pi:ℂ)*Complex.I)) := by
        congr 1
        dsimp [t,x]
        push_cast
        ring
      _ = _ := by rw [Complex.exp_add, hper, mul_one]
  rw [hphase,Complex.norm_exp_I_mul_ofReal_sub_one, show 2*Real.pi*t/2 = Real.pi*t by ring,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  change 4*|t| ≤ _
  linarith

/-- The weight arising in spacing estimates. At an integral phase the
untruncated reciprocal is represented by the cap itself. -/
noncomputable def spacingCap (P : ℕ) (x : ℝ) : ℝ :=
  if nearestDist x = 0 then P else min (P:ℝ) (1/(2*nearestDist x))

theorem geometricCap_le_spacingCap (P : ℕ) (α : ℝ) (m : ℤ) :
    geometricCap P (α : AddCircle (1:ℝ)) m ≤ spacingCap P ((m:ℝ)*α) := by
  have h := chord_ge_nearest m α
  by_cases hd : nearestDist ((m:ℝ)*α) = 0
  · simp only [spacingCap, hd, if_true, geometricCap]
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  have hp : 0 < nearestDist ((m:ℝ)*α) := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hd)
  have hz : fourier m (α : AddCircle (1:ℝ)) ≠ 1 := by
    intro eq
    rw [eq, sub_self,norm_zero] at h
    linarith
  simp only [spacingCap,hd,if_false,geometricCap,hz]
  apply min_le_min_left
  have normpos : 0 < ‖fourier m (α : AddCircle (1:ℝ))-1‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  apply (div_le_div_iff₀ normpos (by positivity)).mpr
  linarith

end A252487Research

end

section

namespace A252487Research

private theorem split_divisor {k : ℕ} (b : Fin k → ℕ) (d : ℕ) (hd : d ∣ ∏ j, b j) :
    ∃ v : Fin k → ℕ, (∀ j, v j ∣ b j) ∧ ∏ j, v j = d := by
  induction k generalizing d with
  | zero =>
    have : d = 1 := Nat.eq_one_of_dvd_one (by simpa using hd)
    exact ⟨fun _ => 1, fun _ => one_dvd _, by simpa using this.symm⟩
  | succ k ih =>
    rw [Fin.prod_univ_succ] at hd
    obtain ⟨u,w,hu,hw,hdw⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    obtain ⟨v,hv,hprod⟩ := ih (fun j => b j.succ) w hw
    refine ⟨Fin.cons u v, ?_, ?_⟩
    · exact fun j => Fin.cases hu (fun i => hv i) j
    · simpa [Fin.prod_univ_succ,hprod] using hdw.symm

/-- A common factor matrix refines any two ordered factorizations of a positive
integer. Its row and column products recover the two original tuples. -/
theorem factor_matrix {r k : ℕ} (a : Fin r → ℕ) (b : Fin k → ℕ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (heq : ∏ i, a i = ∏ j, b j) :
    ∃ M : Fin r → Fin k → ℕ, (∀ i j, 0 < M i j) ∧
      (∀ i, ∏ j, M i j = a i) ∧ ∀ j, ∏ i, M i j = b j := by
  induction r generalizing b with
  | zero =>
    have hprod : ∏ j, b j = 1 := by simpa using heq.symm
    refine ⟨fun _ _ => 1, fun _ _ => Nat.zero_lt_one, fun i => i.elim0, fun j => ?_⟩
    have hd : b j ∣ ∏ i, b i := Finset.dvd_prod_of_mem b (Finset.mem_univ j)
    rw [hprod] at hd
    simp [Nat.eq_one_of_dvd_one hd]
  | succ r ih =>
    rw [Fin.prod_univ_succ] at heq
    have hdiv : a 0 ∣ ∏ j, b j := ⟨_,heq.symm⟩
    obtain ⟨v,hv,hvprod⟩ := split_divisor b _ hdiv
    choose w hw using hv
    have hvpos (j : Fin k) : 0 < v j := by
      have := hb j
      rw [hw j] at this
      exact Nat.pos_of_mul_pos_right this
    have hwpos (j : Fin k) : 0 < w j := by
      have := hb j
      rw [hw j] at this
      exact Nat.pos_of_mul_pos_left this
    have hrem : ∏ i : Fin r, a i.succ = ∏ j, w j := by
      simp_rw [hw] at heq
      rw [Finset.prod_mul_distrib,hvprod] at heq
      exact Nat.eq_of_mul_eq_mul_left (ha 0) heq
    obtain ⟨M,hpos,hrow,hcol⟩ := ih (fun i => a i.succ) w (fun i => ha i.succ) hwpos hrem
    refine ⟨Fin.cons v M, fun i => Fin.cases hvpos hpos i, fun i => Fin.cases hvprod hrow i, fun j => ?_⟩
    simpa [Fin.prod_univ_succ,hcol] using (hw j).symm

/-- The box of positive k-tuples with every coordinate bounded by X. -/
def factorBox (k X : ℕ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset fun _ => Finset.Icc 1 X

/-- The tuples in the box whose product is precisely m. -/
def factorFiber (k X m : ℕ) : Finset (Fin k → ℕ) :=
  (factorBox k X).filter fun a => ∏ i, a i = m

private theorem mem_factorFiber {k X m : ℕ} {a : Fin k → ℕ} :
    a ∈ factorFiber k X m ↔ (∀ i, 0 < a i ∧ a i ≤ X) ∧ ∏ i, a i = m := by
  simp [factorFiber,factorBox,Fintype.mem_piFinset, Nat.one_le_iff_ne_zero,Nat.pos_iff_ne_zero]

/-- The square of the number of k-factor tuples is bounded by the number
of k²-factor tuples. Each tuple pair has an encoding whose row and column
products give a left inverse, so an arbitrary choice of factor matrix suffices. -/
theorem factorFiber_square_le (k X m : ℕ) (hm : m ≤ X) :
    (factorFiber k X m).card^2 ≤ (factorFiber (k*k) X m).card := by
  classical
  let A := ↥(factorFiber k X m)
  let B := ↥(factorFiber (k*k) X m)
  have enc (u : A × A) : ∃ w : B,
      (∀ i : Fin k, ∏ j : Fin k, w.val (finProdFinEquiv (i,j)) = u.1.val i) ∧
       ∀ j : Fin k, ∏ i : Fin k, w.val (finProdFinEquiv (i,j)) = u.2.val j := by
    have ax := mem_factorFiber.mp u.1.prop
    have bx := mem_factorFiber.mp u.2.prop
    obtain ⟨M,hpos,hr,hc⟩ := factor_matrix u.1.val u.2.val
      (fun i => (ax.1 i).1) (fun i => (bx.1 i).1) (ax.2.trans bx.2.symm)
    let g : Fin k × Fin k → ℕ := fun ij => M ij.1 ij.2
    let w : Fin (k*k) → ℕ := fun t => g (finProdFinEquiv.symm t)
    have hprod : ∏ t, w t = m := calc
      _ = ∏ ij, g ij := finProdFinEquiv.symm.prod_comp g
      _ = ∏ i, ∏ j, M i j := Fintype.prod_prod_type g
      _ = m := by simp_rw [hr]; exact ax.2
    have wp (t) : 0 < w t := hpos _ _
    have mp : 0 < m := hprod ▸ Finset.prod_pos (fun t _ => wp t)
    have hw : w ∈ factorFiber (k*k) X m := by
      refine mem_factorFiber.mpr ⟨fun t => ⟨wp t, ?_⟩,hprod⟩
      have ht : w t ∣ ∏ i, w i := Finset.dvd_prod_of_mem w (Finset.mem_univ t)
      rw [hprod] at ht
      exact (Nat.le_of_dvd mp ht).trans hm
    exact ⟨⟨w,hw⟩,by simpa only [w,Equiv.symm_apply_apply,g] using hr,
      by simpa only [w,Equiv.symm_apply_apply,g] using hc⟩
  choose pack row col using enc
  have hinj : Function.Injective pack := by
    intro u v h
    apply Prod.ext <;> apply Subtype.ext <;> funext i
    · rw [← row u i, h, row v i]
    · rw [← col u i, h, col v i]
  simpa [A,B,sq] using Fintype.card_le_of_injective pack hinj

/-- Positive tuples whose product is at most X. -/
def factorHyperbola (k X : ℕ) : Finset (Fin k → ℕ) :=
  (factorBox k X).filter fun v => ∏ i, v i ≤ X

/-- The positive hyperbola count from partitioning the last k coordinates
by their binary lengths. For a fixed vector of lengths, there are at most X tuples. -/
theorem factorHyperbola_card (k X : ℕ) :
    (factorHyperbola (k+1) X).card ≤ X*(X.log2+1)^k := by
  classical
  let S := factorHyperbola (k+1) X
  let tag (u : Fin (k+1) → ℕ) := fun j : Fin k => (u j.succ).log2
  let T := Fintype.piFinset fun _ : Fin k => Finset.range (X.log2+1)
  have prop {u : Fin (k+1) → ℕ} (hu : u ∈ S) :
      (∀ i, 0 < u i ∧ u i ≤ X) ∧ ∏ i, u i ≤ X := by
    simpa [S,factorHyperbola,factorBox,Fintype.mem_piFinset,
      Nat.one_le_iff_ne_zero,Nat.pos_iff_ne_zero] using hu
  have maps : ∀ u ∈ S, tag u ∈ T := by
    intro u hu
    apply Fintype.mem_piFinset.mpr
    intro j
    rw [Finset.mem_range]
    have hj := (prop hu).1 j.succ
    have hx : X ≠ 0 := by omega
    have hjne : u j.succ ≠ 0 := by omega
    have hsmall := (Nat.le_log2 hjne).mp (le_rfl : (u j.succ).log2 ≤ _)
    exact Nat.lt_succ_of_le ((Nat.le_log2 hx).mpr (hsmall.trans hj.2))
  have fiber (b : Fin k → ℕ) (_hb : b ∈ T) : (S.filter (fun u => tag u = b)).card ≤ X := by
    let w (j : Fin k) := 2^(b j)
    let W := ∏ j, w j
    let bins : Fin (k+1) → Finset ℕ := Fin.cons (Finset.Icc 1 (X/W))
      (fun j => Finset.Ico (w j) (2*w j))
    have sub : S.filter (fun u => tag u=b) ⊆ Fintype.piFinset bins := by
      intro u hu
      obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hu
      have hu := prop mem
      have L (j : Fin k) : w j ≤ u j.succ ∧ u j.succ < 2*w j := by
        have tagj : (u j.succ).log2 = b j := congrFun eq j
        have hp := (hu.1 j.succ).1.ne'
        have low := (Nat.le_log2 hp).mp tagj.ge
        have high := (Nat.log2_lt hp).mp (Nat.lt_succ_of_le tagj.le)
        exact ⟨low,by simpa [w,pow_succ,mul_comm] using high⟩
      apply Fintype.mem_piFinset.mpr
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · change u 0 ∈ Finset.Icc 1 (X/W)
        apply Finset.mem_Icc.mpr
        refine ⟨(hu.1 0).1, (Nat.le_div_iff_mul_le ?_).mpr ?_⟩
        · exact Finset.prod_pos fun _ _ => pow_pos (by decide) _
        · have hW : W ≤ ∏ j : Fin k, u j.succ := Finset.prod_le_prod' (fun j _ => (L j).1)
          have ht := hu.2
          rw [Fin.prod_univ_succ] at ht
          exact (Nat.mul_le_mul_left (u 0) hW).trans ht
      · exact Finset.mem_Ico.mpr (L j)
    calc
      _ ≤ (Fintype.piFinset bins).card := Finset.card_le_card sub
      _ = (X/W)*W := by
        rw [Fintype.card_piFinset,Fin.prod_univ_succ]
        simp [bins,Nat.card_Icc,Nat.card_Ico,W,two_mul]
      _ ≤ X := Nat.div_mul_le_self X W
  have bound := Finset.card_le_mul_card_image_of_maps_to maps X fiber
  simpa [T,S,Fintype.card_piFinset] using bound

theorem sixth_divisor_second_moment (X : ℕ) :
    ∑ m ∈ Finset.Icc 1 X, (factorFiber 6 X m).card^2 ≤ X*(X.log2+1)^35 := by
  classical
  have eq : (factorHyperbola 36 X).card = ∑ m ∈ Finset.Icc 1 X, (factorFiber 36 X m).card := by
    let val (u : Fin 36 → ℕ) := ∏ i, u i
    have maps : Set.MapsTo val (factorHyperbola 36 X : Set (Fin 36 → ℕ)) (Finset.Icc 1 X : Set ℕ) := by
      intro u hu
      have h := Finset.mem_filter.mp hu
      apply Finset.mem_Icc.mpr
      refine ⟨?_,h.2⟩
      change 0 < ∏ i, u i
      apply Finset.prod_pos
      intro i _
      exact (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp h.1 i)).1
    rw [Finset.card_eq_sum_card_fiberwise maps]
    apply Finset.sum_congr rfl
    intro m hm
    congr 1
    ext u
    simp only [factorFiber,factorHyperbola,Finset.mem_filter,val]
    have := (Finset.mem_Icc.mp hm).2
    aesop
  calc
    _ ≤ ∑ m ∈ Finset.Icc 1 X, (factorFiber 36 X m).card := by
      apply Finset.sum_le_sum
      intro m hm
      exact factorFiber_square_le 6 X m (Finset.mem_Icc.mp hm).2
    _ = _ := eq.symm
    _ ≤ _ := factorHyperbola_card 35 X

end A252487Research

end

section

namespace A252487Research

private theorem shiftSum_prod_eq (r : ℕ) (H : Finset ℤ) (w : ℤ → ℝ) :
    shiftSum H r (fun t => w t.prod) =
      ∑ u ∈ Fintype.piFinset (fun _ : Fin r => H), w (∏ i, u i) := by
  classical
  induction r generalizing w with
  | zero => simp [shiftSum,Fintype.piFinset]
  | succ r ih =>
    change ∑ v ∈ H, shiftSum H r (fun t => w (v*t.prod)) = _
    have he (v : ℤ) : shiftSum H r (fun t => w (v*t.prod)) =
        ∑ u ∈ Fintype.piFinset (fun _ : Fin r => H), w (v*∏ i, u i) := ih (fun z => w (v*z))
    simp_rw [he]
    rw [← Finset.sum_product']
    let join (p : ℤ × (Fin r → ℤ)) : Fin (r+1) → ℤ := Fin.cons p.1 p.2
    let split (f : Fin (r+1) → ℤ) : ℤ × (Fin r → ℤ) := (f 0,fun i => f i.succ)
    apply Finset.sum_bij' (fun p _ => join p) (fun f _ => split f)
    · intro p hp
      obtain ⟨hv,ht⟩ := Finset.mem_product.mp hp
      exact Fintype.mem_piFinset.mpr (fun i => Fin.cases hv (Fintype.mem_piFinset.mp ht) i)
    · intro f hf
      have h := Fintype.mem_piFinset.mp hf
      exact Finset.mem_product.mpr ⟨h 0,Fintype.mem_piFinset.mpr (fun i => h i.succ)⟩
    · intro p _
      simp [split,join]
    · intro f _
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    · intro p _
      simp [join,Fin.prod_univ_succ]

private noncomputable def signedBox (k P : ℕ) : Finset (Fin k → ℤ) :=
  Fintype.piFinset fun _ => Finset.Ioo (-(P:ℤ)) (P:ℤ)

private def absProd {k : ℕ} (u : Fin k → ℤ) := ∏ i, (u i).natAbs

private theorem zeroShift_count (k P : ℕ) (hP : 0 < P) :
    ((signedBox k P).filter (fun u => absProd u=0)).card ≤ k*(2*P)^(k-1) := by
  classical
  let S := signedBox k P
  let H := Finset.Ioo (-(P:ℤ)) (P:ℤ)
  let Z (i : Fin k) := S.filter (fun u => u i=0)
  have cover : S.filter (fun u => absProd u=0) ⊆ Finset.univ.biUnion Z := by
    intro u hu
    obtain ⟨hs,hz⟩ := Finset.mem_filter.mp hu
    obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp hz
    apply Finset.mem_biUnion.mpr
    exact ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hs,by simpa using hi⟩⟩
  have h0 : (0:ℤ) ∈ H := by simp [H]; omega
  have hc : H.card ≤ 2*P := by simp only [H,Int.card_Ioo]; omega
  calc
    _ ≤ (Finset.univ.biUnion Z).card := Finset.card_le_card cover
    _ ≤ ∑ i : Fin k, (Z i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin k, (2*P)^(k-1) := by
      apply Finset.sum_le_sum
      intro i _
      have heq := Fintype.card_filter_piFinset_const_eq_of_mem H i h0
      simpa [Z,S,signedBox,H] using heq.trans_le (pow_le_pow_left' hc _)
    _ = _ := by simp

private theorem signed_fiber_count (k P X m : ℕ) (hm : 0 < m) (hmX : m ≤ X) :
    ((signedBox k P).filter (fun u => absProd u=m)).card ≤
      2^k * (factorFiber k X m).card := by
  classical
  let A := ↥((signedBox k P).filter (fun u => absProd u=m))
  have mem (u : A) : (fun i => (u.val i).natAbs) ∈ factorFiber k X m := by
    have hp : absProd u.val = m := (Finset.mem_filter.mp u.prop).2
    apply Finset.mem_filter.mpr
    refine ⟨Fintype.mem_piFinset.mpr (fun i => ?_),hp⟩
    have dvd : (u.val i).natAbs ∣ m := by
      exact (Finset.dvd_prod_of_mem (fun j => (u.val j).natAbs) (Finset.mem_univ i)).trans (dvd_of_eq hp)
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos dvd hm,(Nat.le_of_dvd hm dvd).trans hmX⟩
  let pack (u : A) : (Fin k → Bool) × ↥(factorFiber k X m) :=
    (fun i => decide (0 ≤ u.val i),⟨_,mem u⟩)
  have inj : Function.Injective pack := by
    intro u v h
    apply Subtype.ext
    funext i
    have hc : decide (0 ≤ u.val i) = decide (0 ≤ v.val i) := congrFun (congrArg Prod.fst h) i
    have hlen : (u.val i).natAbs = (v.val i).natAbs :=
      congrFun (congrArg Subtype.val (congrArg Prod.snd h)) i
    by_cases hu : 0 ≤ u.val i <;> by_cases hv : 0 ≤ v.val i <;>
      simp [hu,hv] at hc <;> omega
  simpa [A] using Fintype.card_le_of_injective pack inj

private theorem signed_sum_bound (k P : ℕ) (hP : 0 < P) (w : ℕ → ℝ) (hw : ∀ m, 0 ≤ w m) :
    ∑ u ∈ signedBox k P, w (absProd u) ≤
      ((k*(2*P)^(k-1):ℕ):ℝ)*w 0 +
      (2:ℝ)^k * ∑ m ∈ Finset.Icc 1 (P^k), ((factorFiber k (P^k) m).card:ℝ)*w m := by
  classical
  let S := signedBox k P
  let X := P^k
  have maps : ∀ u ∈ S, absProd u ∈ Finset.Icc 0 X := by
    intro u hu
    apply Finset.mem_Icc.mpr
    refine ⟨Nat.zero_le _,?_⟩
    calc
      _ ≤ ∏ _i : Fin k, P := by
        apply Finset.prod_le_prod'
        intro i _
        have hi := Finset.mem_Ioo.mp (Fintype.mem_piFinset.mp hu i)
        omega
      _ = _ := by simp [X]
  let count (m : ℕ) := (S.filter (fun u => absProd u = m)).card
  have heq : ∑ u ∈ S, w (absProd u) = ∑ m ∈ Finset.Icc 0 X, (count m:ℝ)* w m := by
    rw [← Finset.sum_fiberwise_of_maps_to maps (fun u => w (absProd u))]
    apply Finset.sum_congr rfl
    intro m _
    trans ∑ _u ∈ S.filter (fun u => absProd u=m), w m
    · apply Finset.sum_congr rfl
      intro u hu
      rw [(Finset.mem_filter.mp hu).2]
    · simp [count]
  have hI : Finset.Icc 0 X = insert 0 (Finset.Icc 1 X) := by ext m; simp; omega
  rw [heq, hI, Finset.sum_insert (by simp), Finset.mul_sum]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ (hw 0)
    exact_mod_cast zeroShift_count k P hP
  · apply Finset.sum_le_sum
    intro m hm
    have hmem := Finset.mem_Icc.mp hm
    have bound := signed_fiber_count k P X m hmem.1 hmem.2
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (hw m)
    exact_mod_cast bound

private theorem geometricCap_neg (P : ℕ) (θ : AddCircle (1:ℝ)) (m : ℤ) :
    geometricCap P θ (-m) = geometricCap P θ m := by
  rw [geometricCap,geometricCap,fourier_neg]
  have h (z : ℂ) : ‖(starRingEnd ℂ) z - 1‖ = ‖z-1‖ := by
    simpa only [map_sub,map_one] using RCLike.norm_conj (z-1)
  rw [h]
  have hc (z : ℂ) : (starRingEnd ℂ) z = 1 ↔ z=1 := by
    constructor
    · intro he
      simpa using congrArg (starRingEnd ℂ) he
    · rintro rfl
      exact map_one _
  by_cases hz : fourier m θ = 1
  · rw [if_pos ((hc _).mpr hz), if_pos hz]
  · rw [if_neg (fun he => hz ((hc _).mp he)), if_neg hz]

theorem spacingCap_nonneg (P : ℕ) (x : ℝ) : 0 ≤ spacingCap P x := by
  have hd : 0 ≤ nearestDist x := abs_nonneg _
  unfold spacingCap
  split_ifs <;> positivity

theorem spacingCap_le_cap (P : ℕ) (x : ℝ) : spacingCap P x ≤ P := by
  unfold spacingCap
  split_ifs
  · rfl
  · apply min_le_left

/-- The actual Weyl sum bound after collecting zero and nonzero shifts,
with d₆ and nearest-integer weights on ordinary positive integers. -/
theorem seventh_power_weyl_grouped (P : ℕ) (hP : 0 < P) (α : ℝ) (a b : ℤ)
    (hlen : (b-a).toNat ≤ P) :
    ‖∑ x ∈ Finset.Ico a b, fourier (x^7) (α : AddCircle (1:ℝ))‖^64 ≤
      (2*(P:ℝ))^57 * (6*(2*(P:ℝ))^5*P +
        64*∑ m ∈ Finset.Icc 1 (P^6), ((factorFiber 6 (P^6) m).card:ℝ) *
          spacingCap P ((5040*m:ℕ)*α)) := by
  apply (seventh_power_weyl P (α : AddCircle (1:ℝ)) a b hlen).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let w := fun m : ℕ => spacingCap P ((5040*m:ℕ)*α)
  let S := signedBox 6 P
  have sum_bound := signed_sum_bound 6 P hP w (fun m => spacingCap_nonneg _ _)
  have w0 : w 0 = P := by simp [w,spacingCap,nearestDist]
  rw [shiftSum_prod_eq 6 _ (fun z => geometricCap P (α:AddCircle (1:ℝ)) (5040*z))]
  calc
    _ ≤ ∑ u ∈ S, w (absProd u) := by
      apply Finset.sum_le_sum
      intro u _
      let z := ∏ i, u i
      have hz : z.natAbs = absProd u := map_prod Int.natAbsHom u Finset.univ
      have hnat : (absProd u:ℤ) = |z| := by rw [← hz,Int.natCast_natAbs]
      have hg : geometricCap P (α:AddCircle (1:ℝ)) (5040*z) =
          geometricCap P (α:AddCircle (1:ℝ)) (5040*(absProd u:ℤ)) := by
        rw [hnat]
        rcases le_or_gt 0 z with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h, mul_neg, geometricCap_neg]
      apply hg.trans_le
      simpa only [w,Nat.cast_mul,Nat.cast_ofNat,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast] using
        geometricCap_le_spacingCap P α (5040*(absProd u:ℤ))
    _ ≤ _ := by
      rw [w0] at sum_bound
      norm_num [w] at sum_bound ⊢
      exact sum_bound

/-- Cauchy-Schwarz and the divisor moment remove multiplicities, leaving only
one ordinary spacing sum. -/
theorem weighted_divisor_cauchy (Y P : ℕ) (α : ℝ) :
    (∑ m ∈ Finset.Icc 1 Y, ((factorFiber 6 Y m).card:ℝ) *
       spacingCap P ((5040*m:ℕ)*α))^2 ≤
     ((Y:ℝ)*((Y.log2:ℝ)+1)^35) *
       ((P:ℝ)* ∑ z ∈ Finset.Icc 1 (5040*Y), spacingCap P (z*α)) := by
  classical
  let s := Finset.Icc 1 Y
  let B (m : ℕ) := spacingCap P ((m:ℝ)*α)
  have elem (m : ℕ) : B m^2 ≤ P*B m := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (spacingCap_le_cap _ _) (spacingCap_nonneg _ _)
  have push : ∑ m ∈ s, B (5040*m) ≤ ∑ z ∈ Finset.Icc 1 (5040*Y), B z := by
    let g (x:ℕ) := 5040*x
    have inj : Set.InjOn g (s:Set ℕ) := by intro x _ y _ h; dsimp [g] at h; omega
    have sub : s.image g ⊆ Finset.Icc 1 (5040*Y) := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      have := Finset.mem_Icc.mp hx
      apply Finset.mem_Icc.mpr
      dsimp [g]
      omega
    rw [← Finset.sum_image inj]
    exact Finset.sum_le_sum_of_subset_of_nonneg sub (fun z _ _ => spacingCap_nonneg _ _)
  have bd : ∑ m ∈ s, ((factorFiber 6 Y m).card:ℝ)^2 ≤ (Y:ℝ)*((Y.log2:ℝ)+1)^35 := by
    exact_mod_cast sixth_divisor_second_moment Y
  have be : ∑ m ∈ s, B (5040*m)^2 ≤ P * ∑ z ∈ Finset.Icc 1 (5040*Y), B z := calc
    _ ≤ ∑ m ∈ s, (P:ℝ)*B (5040*m) := Finset.sum_le_sum fun m _ => elem _
    _ = _ := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left push (by positivity)
  exact (Finset.sum_mul_sq_le_sq_mul_sq s (fun m => ((factorFiber 6 Y m).card:ℝ))
    (fun m => B (5040*m))).trans (mul_le_mul bd be (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))

end A252487Research

end

section

namespace A252487Research

private noncomputable def spacingResidual (α : ℝ) (m : ℕ) : ℝ :=
  m*α - (round (m*α) : ℤ)

private noncomputable def slot (q : ℕ) (α : ℝ) (m : ℕ) : ℕ :=
  ⌊2*(q:ℝ)*|spacingResidual α m|⌋₊

private theorem block_gap {q m n : ℕ} (hq : 0 < q) (hb : (2*m)/q = (2*n)/q) :
    |(m:ℝ)-n| < (q:ℝ)/2 := by
  have hm := Nat.mod_add_div (2*m) q
  have hn := Nat.mod_add_div (2*n) q
  have hm' := Nat.mod_lt (2*m) hq
  have hn' := Nat.mod_lt (2*n) hq
  rw [hb] at hm
  have h1 : (2:ℤ)*m < 2*n+q := by omega
  have h2 : (2:ℤ)*n < 2*m+q := by omega
  have r1 : (2:ℝ)*m < 2*n+q := by exact_mod_cast h1
  have r2 : (2:ℝ)*n < 2*m+q := by exact_mod_cast h2
  rw [abs_lt]
  constructor <;> linarith

private theorem slot_gap {q m n : ℕ} (α : ℝ) (hq : 0<q)
    (hs : (0 ≤ spacingResidual α m) ↔ 0 ≤ spacingResidual α n)
    (hc : slot q α m = slot q α n) :
    (q:ℝ)*|spacingResidual α m - spacingResidual α n| < 1/2 := by
  have qm := Nat.floor_le (show 0 ≤ 2*(q:ℝ)*|spacingResidual α m| by positivity)
  have qn := Nat.floor_le (show 0 ≤ 2*(q:ℝ)*|spacingResidual α n| by positivity)
  have m1 := Nat.lt_floor_add_one (2*(q:ℝ)*|spacingResidual α m|)
  have n1 := Nat.lt_floor_add_one (2*(q:ℝ)*|spacingResidual α n|)
  change (slot q α m:ℝ) ≤ _ at qm
  change (slot q α n:ℝ) ≤ _ at qn
  change _ < (slot q α m:ℝ)+1 at m1
  change _ < (slot q α n:ℝ)+1 at n1
  rw [hc] at qm m1
  have eq : |spacingResidual α m - spacingResidual α n| = abs (|spacingResidual α m| - |spacingResidual α n|) := by
    by_cases h : 0 ≤ spacingResidual α m
    · rw [abs_of_nonneg h,abs_of_nonneg (hs.mp h)]
    · rw [abs_of_neg (lt_of_not_ge h),abs_of_neg (lt_of_not_ge (mt hs.mpr h)),neg_sub_neg,abs_sub_comm]
  rw [eq, ← abs_of_nonneg (show 0 ≤ (q:ℝ) by positivity), ← abs_mul, abs_lt, mul_sub]
  constructor <;> linarith

/-- A short block, a sign of the signed nearest-integer error, and a subinterval
index distinguish every summation index when α is approximated by a/q. -/
private theorem phase_tag_injective {a : ℤ} {q : ℕ} {α : ℝ} (hq : 0<q)
    (cop : IsCoprime (q:ℤ) a) (approx : |q*α-a| ≤ 1/(q:ℝ)) {m n : ℕ}
    (hb : (2*m)/q = (2*n)/q) (hs : (0 ≤ spacingResidual α m) ↔ 0 ≤ spacingResidual α n)
    (hc : slot q α m = slot q α n) : m=n := by
  let d : ℤ := (m:ℤ)-n
  let k : ℤ := round (m*α) - round (n*α)
  let z : ℤ := a*d-q*k
  have qr : (0:ℝ) < q := by exact_mod_cast hq
  have db : |(d:ℝ)| < q/2 := by simpa [d] using block_gap hq hb
  have small : |(z:ℝ)| < 1 := calc
    _ = |(q:ℝ)*(spacingResidual α m - spacingResidual α n) - (q*α-a)*d| := by
      congr 1
      dsimp [z,d,k,spacingResidual]
      push_cast
      ring
    _ ≤ |(q:ℝ)*(spacingResidual α m - spacingResidual α n)| + |(q*α-a)*d| := abs_sub _ _
    _ < 1 := by
      rw [abs_mul,abs_mul,abs_of_pos qr]
      have h1 := slot_gap α hq hs hc
      have h2 := mul_le_mul_of_nonneg_right approx (abs_nonneg (d:ℝ))
      have h3 : 1/(q:ℝ)*|(d:ℝ)| < 1/2 := by
        rw [one_div,inv_mul_eq_div,(div_lt_iff₀ qr)]
        linarith
      linarith
  have z0 : z=0 := by
    have hz : |z| < 1 := by exact_mod_cast small
    rw [abs_lt] at hz
    omega
  have vz : (q:ℤ) ∣ a*d := ⟨k,sub_eq_zero.mp z0⟩
  have hdvd := cop.dvd_of_dvd_mul_left vz
  have absd : d.natAbs < (q:ℤ).natAbs := by
    have h1 : |d| < (q:ℤ) := by exact_mod_cast (show |(d:ℝ)| < q by linarith)
    simpa only [Int.natAbs_natCast, ← Int.natCast_natAbs, Nat.cast_lt] using h1
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd absd
  dsimp [d] at this
  omega

/-- Explicit spacing bound for the ordinary unweighted sum of truncations.
The integer q need only be positive. -/
theorem rational_spacing (P X q : ℕ) (a : ℤ) (α : ℝ) (hq : 0 < q)
    (cop : IsCoprime (q:ℤ) a) (approx : |q*α-a| ≤ 1/(q:ℝ)) :
    ∑ m ∈ Finset.Icc 1 X, spacingCap P (m*α) ≤
      4*((X:ℝ)/q+1)*(P+q*(1+Real.log q)) := by
  classical
  let S := Finset.Icc 1 X
  let blocks := (2*X)/q+1
  let T := Finset.range blocks ×ˢ ((Finset.univ : Finset Bool) ×ˢ Finset.Icc 0 q)
  let tag (m:ℕ) : ℕ × Bool × ℕ :=
    ((2*m)/q,decide (0 ≤ spacingResidual α m),slot q α m)
  let W (j : ℕ) : ℝ := if j=0 then P else (q:ℝ)/j
  have qr : (0:ℝ) < q := by exact_mod_cast hq
  have nw (j : ℕ) : 0 ≤ W j := by dsimp [W]; split_ifs <;> positivity
  have maps : ∀ m ∈ S, tag m ∈ T := by
    intro m hm
    have hmx := (Finset.mem_Icc.mp hm).2
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))),?_⟩
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_univ _,Finset.mem_Icc.mpr ⟨Nat.zero_le _,?_⟩⟩
    have sm : |spacingResidual α m| ≤ 1/2 := abs_sub_round _
    have bound : 2*(q:ℝ)*|spacingResidual α m| ≤ q := by
      nlinarith [mul_le_mul_of_nonneg_left sm qr.le]
    simpa [slot,tag] using Nat.floor_mono bound
  have inj : Set.InjOn tag (S : Set ℕ) := by
    intro m _ n _ h
    apply phase_tag_injective hq cop approx (congrArg Prod.fst h) _ (congrArg (fun p => p.2.2) h)
    have hc : decide (0 ≤ spacingResidual α m) = decide (0 ≤ spacingResidual α n) := congrArg (fun p => p.2.1) h
    by_cases hm : 0 ≤ spacingResidual α m <;> by_cases hn : 0 ≤ spacingResidual α n <;> simp_all only [decide_true,decide_false,iff_self,Bool.false_eq_true,Bool.true_eq_false]
  have term (m:ℕ) : spacingCap P (m*α) ≤ W (slot q α m) := by
    have hdnn : 0 ≤ nearestDist (m*α) := abs_nonneg _
    have flo := Nat.floor_le (show 0 ≤ 2*(q:ℝ)*|spacingResidual α m| by positivity)
    change (slot q α m:ℝ) ≤ 2*(q:ℝ)*nearestDist (m*α) at flo
    by_cases h0 : slot q α m = 0
    · simp only [W,h0,if_true,spacingCap]
      split_ifs <;> first | exact le_rfl | exact min_le_left _ _
    · have hslot : (0:ℝ)<slot q α m := by exact_mod_cast Nat.pos_of_ne_zero h0
      have hd : 0 < nearestDist (m*α) := by
        by_contra! h
        have := le_antisymm h hdnn
        rw [this, mul_zero] at flo
        linarith
      simp only [W,h0,if_false,spacingCap,hd.ne']
      apply (min_le_right _ _).trans
      apply (div_le_div_iff₀ (by positivity) hslot).mpr
      linarith
  have cells : ∑ j ∈ Finset.Icc 0 q, W j ≤ P+q*(1+Real.log q) := by
    have hI : Finset.Icc 0 q = insert 0 (Finset.Icc 1 q) := by ext i; simp; omega
    rw [hI,Finset.sum_insert (by simp)]
    change (if (0:ℕ)=0 then (P:ℝ) else _) + _ ≤ _
    simp only [if_true,add_le_add_iff_left]
    have frac : ∑ j ∈ Finset.Icc 1 q, W j = (q:ℝ) * (harmonic q:ℝ) := by
      rw [harmonic_eq_sum_Icc,Rat.cast_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hjp := (Finset.mem_Icc.mp hj).1
      simp [W,show j ≠ 0 by omega,div_eq_mul_inv]
    rw [frac]
    exact mul_le_mul_of_nonneg_left (harmonic_le_one_add_log q) qr.le
  have count : (blocks:ℝ) ≤ 2*(X:ℝ)/q+1 := by
    have h := Nat.div_mul_le_self (2*X) q
    have hn : ((2*X/q:ℕ):ℝ) * ↑q ≤ 2*(X:ℝ) := by exact_mod_cast h
    simpa [blocks] using add_le_add_right ((le_div_iff₀ qr).mpr hn) 1
  have non : 0 ≤ (P:ℝ)+q*(1+Real.log q) := by
    have hlog := Real.log_nonneg (show 1 ≤ (q:ℝ) by exact_mod_cast hq)
    positivity
  calc
    _ ≤ ∑ m ∈ S, W (tag m).2.2 := Finset.sum_le_sum fun m _ => term m
    _ = ∑ t ∈ S.image tag, W t.2.2 := (Finset.sum_image (f := fun t : ℕ × Bool × ℕ => W t.2.2) inj).symm
    _ ≤ ∑ t ∈ T, W t.2.2 := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.image_subset_iff.mpr maps) (fun t _ _ => nw _)
    _ = (blocks:ℝ)*2*∑ j ∈ Finset.Icc 0 q, W j := by
      simp [T,Finset.sum_product, mul_assoc,two_mul]
      ring
    _ ≤ _ := by
      apply mul_le_mul _ cells (Finset.sum_nonneg fun _ _ => nw _) (by positivity)
      rw [mul_div_assoc] at count
      linarith

end A252487Research

end

section

namespace A252487Research

/-- Dyadic margin for every logarithmic and absolute constant in the bound. -/
private theorem minor_margins (e : ℕ) (he : 3600000 ≤ e) :
    8*(e+1)+10 ≤ 2^(e/1000) ∧
    2^16*(2^(e/1000))^36*(2^(e/10+80))^2 ≤ 2^(e/4) ∧
    2^(e/10+80) ≤ 2^e := by
  have hk : 20 ≤ e/1000 := by omega
  have hpow : e/1000-20+1 ≤ 2^(e/1000-20) := Nat.succ_le_of_lt (Nat.lt_two_pow_self)
  have base : 2^(e/1000) = 1048576 * 2^(e/1000-20) := by
    rw [show e/1000 = 20 + (e/1000-20) by omega] at ⊢
    simp only [Nat.add_sub_cancel_left,pow_add]
    norm_num
  refine ⟨by omega,?_,?_⟩
  · rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem approx_algebra (p q K A : ℝ) (hp : 1 ≤ p) (hA : 1 ≤ A) (hK : 0<K)
    (hkq : K≤q) (hkp : K≤p) (hbig : q*K≤2*p^7) :
    4*(5040*p^6/q+1)*(p+q*A)*K ≤ 65536*p^7*A := by
  have qpos := lt_of_lt_of_le hK hkq
  have pp : p ≤ p^7 := by
    simpa only [pow_one] using pow_le_pow_right₀ hp (by decide : 1 ≤ 7)
  have kq : K/q ≤ 1 := (div_le_one qpos).mpr hkq
  have c1 : 5040*p^7*(K/q) ≤ 5040*p^7*A := by gcongr; exact kq.trans hA
  have c2 : 5040*p^6*A*K ≤ 5040*p^7*A := calc
    _ ≤ 5040*p^6*A*p := by gcongr
    _ = _ := by ring
  have c3 : p*K ≤ p^7*A := calc
    _ ≤ p*p := by gcongr
    _ = p^2 := by ring
    _ ≤ p^7 := pow_le_pow_right₀ hp (by decide)
    _ ≤ p^7*A := le_mul_of_one_le_right (by positivity) hA
  have c4 : q*A*K ≤ 2*p^7*A := by
    rw [mul_right_comm]; gcongr
  have eq : 4*(5040*p^6/q+1)*(p+q*A)*K =
      4*(5040*p^7*(K/q) + 5040*p^6*A*K + p*K + q*A*K) := by
    field_simp
    ring
  rw [eq]
  nlinarith [show 0 ≤ p^7*A by positivity]

private theorem divisor_weight_small (p A B K D : ℝ) (hp : 1 ≤ p) (_hA : 1 ≤ A)
    (hB : 0 < B) (hK : 0 < K) (hD : 0 ≤ D)
    (budget : 65536*A^36*B^2 ≤ K)
    (bound : D^2*K ≤ 65536*p^14*A^36) : D*B ≤ p^7 := by
  have h1 := mul_le_mul_of_nonneg_right bound (sq_nonneg B)
  have h2 := mul_le_mul_of_nonneg_left budget (by positivity : 0 ≤ p^14)
  have h3 : (D*B)^2 * K ≤ (p^7)^2 * K := by nlinarith only [h1,h2]
  have h4 := (mul_le_mul_iff_left₀ hK).mp h3
  exact (sq_le_sq₀ (mul_nonneg hD hB.le) (by positivity)).mp h4

private theorem enlarge_spacing (t c p q l A : ℝ) (h : t ≤ c*(p+q*l))
    (hc : 0 ≤ c) (hq : 0 ≤ q) (hl : l ≤ A) : t ≤ c*(p+q*A) :=
  h.trans (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left hl hq) p) hc)


private theorem spacing_normalize (P q K A : ℕ) (a : ℤ) (α : ℝ)
    (qpos : 0<q) (cop : IsCoprime (q:ℤ) a) (approx : |q*α-a| ≤ 1/(q:ℝ))
    (hP : (1:ℝ)≤P) (hA : (1:ℝ)≤A) (hK : (0:ℝ)<K)
    (hkq' : (K:ℝ)≤q) (hkp' : (K:ℝ)≤P) (hqhi' : (q:ℝ)*K ≤ 2*(P:ℝ)^7)
    (hlog : 1+Real.log q ≤ (A:ℝ)) :
    (∑ z ∈ Finset.Icc 1 (5040*P^6 : ℕ), spacingCap P ((z:ℝ)*α)) * K ≤ 65536*(P:ℝ)^7*A := by
  have castX : ((5040*P^6:ℕ):ℝ) = 5040*(P:ℝ)^6 := by push_cast; ring
  have ht := rational_spacing P (5040*P^6) q a α qpos cop approx
  rw [castX] at ht
  have nonc : (0:ℝ) ≤ 4*(5040*(P:ℝ)^6/q+1) := by positivity
  have hnext := enlarge_spacing _ (4*(5040*(P:ℝ)^6/q+1)) P q (1+Real.log q) A
    ht nonc (Nat.cast_nonneg _) hlog
  exact (mul_le_mul_of_nonneg_right hnext hK.le).trans
    (approx_algebra P q K A hP hA hK hkq' hkp' hqhi')

private theorem combine_cauchy (p A t k d L : ℝ) (hp : 0≤p) (hA : 0≤A) (ht : 0≤t)
    (hk : 0≤k) (hl : 0≤L) (hla : L≤A) (bound : d^2 ≤ p^6*L^35*(p*t))
    (ts : t*k ≤ 65536*p^7*A) : d^2*k ≤ 65536*p^14*A^36 := calc
  _ ≤ (p^6*L^35*(p*t))*k := mul_le_mul_of_nonneg_right bound hk
  _ ≤ (p^6*A^35*(p*t))*k := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hla 35) (by positivity))
    (mul_nonneg hp ht)) hk
  _ = p^7*A^35*(t*k) := by ring
  _ ≤ p^7*A^35*(65536*p^7*A) := mul_le_mul_of_nonneg_left ts (by positivity)
  _ = _ := by ring

set_option maxRecDepth 10000 in
private theorem finish_point (p b t d F : ℝ) (hp : 0≤p) (hb : 0≤b) (hbscale : b=t*2^80)
    (hbp : b≤p) (dB : d*b ≤ p^7) (f : F ≤ (2*p)^57*(6*(2*p)^5*p+64*d)) :
    F*t ≤ p^64 := by
  have hFB := mul_le_mul_of_nonneg_right f hb
  have h1 := mul_le_mul_of_nonneg_left hbp (pow_nonneg hp 63)
  have h2 := mul_le_mul_of_nonneg_left dB (pow_nonneg hp 57)
  calc
    _ = (F*b)/2^80 := by rw [hbscale]; ring
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr (hFB.trans (by
      nlinarith only [h1,h2,pow_nonneg hp 64]))

set_option maxHeartbeats 2500000 in
/-- Dyadic form of the pointwise minor-arc saving. K is chosen below the
Dirichlet major-arc cutoff, with room for simple integer floor estimates. -/
theorem minor_weyl_pointwise (P q : ℕ) (a : ℤ) (α : ℝ) (lo hi : ℤ)
    (hlarge : 3600000 ≤ P.log2) (hlen : (hi-lo).toNat ≤ P)
    (cop : IsCoprime (q:ℤ) a) (approx : |q*α-a| ≤ 1/(q:ℝ))
    (qlo : 2^(P.log2/4) ≤ q) (qhi : q*2^(P.log2/4) ≤ 2*P^7) :
    ‖∑ x ∈ Finset.Ico lo hi, fourier (x^7) (α : AddCircle (1:ℝ))‖^64 *
      (2:ℝ)^(P.log2/10) ≤ (P:ℝ)^64 := by
  let e := P.log2
  let A : ℕ := 2^(e/1000)
  let B : ℕ := 2^(e/10+80)
  let K : ℕ := 2^(e/4)
  have he : 3600000 ≤ e := hlarge
  have pp : 0<P := by
    by_contra! hp
    have pz : P=0 := by omega
    rw [pz] at hlarge
    exact (by decide : ¬ 3600000 ≤ Nat.log2 0) hlarge
  have eLo : 2^e ≤ P := (Nat.le_log2 pp.ne').mp le_rfl
  have eHi : P < 2^(e+1) := (Nat.log2_lt pp.ne').mp (Nat.lt_succ_self _)
  have kpos : 0<K := pow_pos (by decide) _
  have apos : 0<A := pow_pos (by decide) _
  have bpos : 0<B := pow_pos (by decide) _
  have hkq : K≤q := qlo
  have hkp : K≤P := (Nat.pow_le_pow_right (by decide : 0<2) (Nat.div_le_self e 4)).trans eLo
  have qpos := kpos.trans_le hkq
  obtain ⟨size,budget,hbe⟩ := minor_margins e he
  have hbp : B≤P := hbe.trans eLo
  have bd : (P^6).log2+1 ≤ A := by
    have hhi : P^6 < 2^((e+1)*6) := by
      rw [pow_mul]
      exact Nat.pow_lt_pow_left eHi (by decide)
    have hlog := (Nat.log2_lt (pow_ne_zero 6 pp.ne')).mpr hhi
    dsimp [A]; omega
  have qbound : q ≤ 2*P^7 := by
    have hh : q ≤ q*K := Nat.le_mul_of_pos_right q kpos
    exact hh.trans qhi
  have qbin : q ≤ 2^(7*(e+1)+1) := calc
    _ ≤ 2*P^7 := qbound
    _ ≤ 2*(2^(e+1))^7 := by gcongr
    _ = _ := by rw [← pow_mul,pow_succ, Nat.mul_comm (e+1) 7, Nat.mul_comm]
  have hlog : 1+Real.log q ≤ (A:ℝ) := by
    have qb : (q:ℝ) ≤ (2:ℝ)^(7*(e+1)+1) := by exact_mod_cast qbin
    have h := Real.log_le_log (by exact_mod_cast qpos) qb
    rw [Real.log_pow] at h
    have h2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have hs : 7*(e+1)+2 ≤ A := by dsimp [A]; omega
    have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ)≤((7*(e+1)+1:ℕ):ℝ))
    exact le_trans (by exact_mod_cast (show (1:ℝ)+Real.log q ≤ ((7*(e+1)+2:ℕ):ℝ) by
      push_cast at h hmul ⊢; linarith)) (by exact_mod_cast hs)
  let D : ℝ := ∑ m ∈ Finset.Icc 1 (P^6), ((factorFiber 6 (P^6) m).card:ℝ) *
        spacingCap P ((5040*m:ℕ)*α)
  let T : ℝ := ∑ z ∈ Finset.Icc 1 (5040*P^6 : ℕ), spacingCap P ((z:ℝ)*α)
  have dpos : 0≤D := by
    dsimp only [D]
    apply Finset.sum_nonneg
    intro m _
    exact mul_nonneg (Nat.cast_nonneg _) (spacingCap_nonneg _ _)
  have tpos : 0≤T := by
    dsimp only [T]
    apply Finset.sum_nonneg
    intro z _
    exact spacingCap_nonneg _ _
  have hK : (0:ℝ)<K := by exact_mod_cast kpos
  have hP : (1:ℝ)≤P := by exact_mod_cast pp
  have hA : (1:ℝ)≤A := by exact_mod_cast apos
  have hkq' : (K:ℝ)≤q := by exact_mod_cast hkq
  have hkp' : (K:ℝ)≤P := by exact_mod_cast hkp
  have hqhi' : (q:ℝ)*K ≤ 2*(P:ℝ)^7 := by exact_mod_cast qhi
  have ts : T * K ≤ 65536*(P:ℝ)^7*A :=
    spacing_normalize P q K A a α qpos cop approx hP hA hK hkq' hkp' hqhi' hlog
  have ds : D^2*K ≤ 65536*(P:ℝ)^14*A^36 := by
    have h := weighted_divisor_cauchy (P^6) P α
    change D^2 ≤ ((P^6:ℕ):ℝ)*(((P^6).log2:ℝ)+1)^35*((P:ℝ)*T) at h
    push_cast at h
    have hbl : ((P^6).log2:ℝ)+1 ≤ A := by exact_mod_cast bd
    exact combine_cauchy P A T K D (((P^6).log2:ℝ)+1) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      tpos hK.le (add_nonneg (Nat.cast_nonneg _) zero_le_one) hbl h ts
  have hbu : 65536*(A:ℝ)^36*(B:ℝ)^2 ≤ K := by exact_mod_cast budget
  have dB := divisor_weight_small P A B K D hP hA (Nat.cast_pos.mpr bpos) hK dpos hbu ds
  have f := seventh_power_weyl_grouped P pp α lo hi hlen
  change _ ≤ (2*(P:ℝ))^57*(6*(2*(P:ℝ))^5*P+64*D) at f
  have hbp' : (B:ℝ) ≤ P := Nat.cast_le.mpr hbp
  have bscale : (B:ℝ) = (2:ℝ)^(e/10)*2^80 := by
    change ((2^(e/10+80):ℕ):ℝ) = _
    rw [Nat.cast_pow,Nat.cast_ofNat,pow_add]
  exact finish_point P B ((2:ℝ)^(e/10)) D _ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    bscale hbp' dB f

end A252487Research

end

section

namespace A252487Research

/-- Consecutive seventh powers on a range starting at X are more than X^6 apart. -/
private theorem seventh_gap {X x y : ℕ} (hx : X ≤ x) (hxy : x < y) :
    x^7 + X^6 < y^7 := by
  have hpow : X^6 ≤ x^6 := Nat.pow_le_pow_left hx 6
  have hstep : (x+1)^7 ≤ y^7 := Nat.pow_le_pow_left hxy 7
  calc
    x^7 + X^6 ≤ x^7 + x^6 := by omega
    _ < (x+1)^7 := by
      ring_nf
      omega
    _ ≤ y^7 := hstep

/-- The defining inequality (8 X_{i+1})^7 ≤ X_i^6 makes the ranges decreasing. -/
theorem diminishing_antitone (X : ℕ → ℕ)
    (step : ∀ i, (8 * X (i+1))^7 ≤ X i ^ 6) : Antitone X := by
  apply antitone_nat_of_succ_le
  intro i
  by_contra! h
  have hp : (X i + 1)^7 ≤ (8 * X (i+1))^7 :=
    Nat.pow_le_pow_left (by omega) 7
  have hs := step i
  have hg := seventh_gap (X := X i) (x := X i) (y := X i + 1) (by omega) (by omega)
  omega

/-- A sum of up to 32 seventh powers from later ranges cannot bridge the gap
between distinct seventh powers in the leading range. -/
private theorem later_sum {n s : ℕ} (hn : n ≤ 32) {X : ℕ → ℕ} (hX : Antitone X)
    (step : ∀ i, (8 * X (i+1))^7 ≤ X i ^ 6)
    (x : Fin n → ℕ) (bounds : ∀ i, x i ≤ 2 * X (s+1+i.val)) :
    ∑ i, (x i)^7 ≤ X s ^ 6 := by
  calc
    ∑ i, (x i)^7 ≤ ∑ _i : Fin n, (2 * X (s+1))^7 := by
      apply Finset.sum_le_sum
      intro i _
      apply Nat.pow_le_pow_left
      exact (bounds i).trans (Nat.mul_le_mul_left 2 (hX (by omega)))
    _ = n * (2 * X (s+1))^7 := by simp
    _ ≤ 32 * (2 * X (s+1))^7 := Nat.mul_le_mul_right _ hn
    _ ≤ (8 * X (s+1))^7 := by
      rw [mul_pow, mul_pow]
      norm_num
      omega
    _ ≤ X s ^ 6 := step s

/-- Ordered tuples from any consecutive block of at most 32 diminishing
ranges are uniquely determined by the sum of their seventh powers. -/
theorem diminishing_unique {X : ℕ → ℕ} (step : ∀ i, (8 * X (i+1))^7 ≤ X i ^ 6)
    {n : ℕ} (hn : n ≤ 32) (s : ℕ) (x y : Fin n → ℕ)
    (hx : ∀ i, X (s+i.val) ≤ x i ∧ x i < 2 * X (s+i.val))
    (hy : ∀ i, X (s+i.val) ≤ y i ∧ y i < 2 * X (s+i.val))
    (hsum : ∑ i, (x i)^7 = ∑ i, (y i)^7) : x = y := by
  induction n generalizing s with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum
    have hX := diminishing_antitone X step
    have tx := later_sum (s := s) (by omega : n ≤ 32) hX step (fun i => x i.succ)
      (fun i => by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using (hx i.succ).2.le)
    have ty := later_sum (s := s) (by omega : n ≤ 32) hX step (fun i => y i.succ)
      (fun i => by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using (hy i.succ).2.le)
    have hx0 : X s ≤ x 0 := by simpa using (hx 0).1
    have hy0 : X s ≤ y 0 := by simpa using (hy 0).1
    have first : x 0 = y 0 := by
      rcases lt_trichotomy (x 0) (y 0) with lt | eq | gt
      · have := seventh_gap hx0 lt
        omega
      · exact eq
      · have := seventh_gap hy0 gt
        omega
    rw [first] at hsum
    have tails := ih (by omega) (s+1) (fun i => x i.succ) (fun i => y i.succ)
      (fun i => by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hx i.succ)
      (fun i => by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hy i.succ)
      (Nat.add_left_cancel hsum)
    funext i
    exact Fin.cases first (fun j => congrFun tails j) i

/-- Shifting the coordinate u_i ∈ [0,X_i) gives the sum on [X_i,2X_i). -/
def diminishingSum (X : ℕ → ℕ) (n s : ℕ) (u : (i : Fin n) → Fin (X (s+i.val))) : ℕ :=
  ∑ i, (X (s+i.val) + (u i).val)^7

theorem diminishingSum_injective {X : ℕ → ℕ}
    (step : ∀ i, (8 * X (i+1))^7 ≤ X i ^ 6)
    (n : ℕ) (hn : n ≤ 32) (s : ℕ) : Function.Injective (diminishingSum X n s) := by
  intro a b hab
  have bounds (u : (i : Fin n) → Fin (X (s+i.val))) (i : Fin n) :
      X (s+i.val) ≤ X (s+i.val) + (u i).val ∧
      X (s+i.val) + (u i).val < 2 * X (s+i.val) := by
    have := (u i).isLt
    omega
  have eq := diminishing_unique step hn s _ _ (bounds a) (bounds b) hab
  funext i
  exact Fin.ext (Nat.add_left_cancel (congrFun eq i))

/-- On integer ranges, the exact number of equal-sum tuple pairs is the
product of the lengths. This is the discrete count in the mean-value estimate. -/
theorem diminishing_collision_count {X : ℕ → ℕ}
    (step : ∀ i, (8 * X (i+1))^7 ≤ X i ^ 6)
    (n : ℕ) (hn : n ≤ 32) (s : ℕ) :
    Fintype.card {p : ((i : Fin n) → Fin (X (s+i.val))) ×
                       ((i : Fin n) → Fin (X (s+i.val))) //
        diminishingSum X n s p.1 = diminishingSum X n s p.2} =
        ∏ i : Fin n, X (s+i.val) := by
  classical
  have inj := diminishingSum_injective step n hn s
  let e : {p : ((i : Fin n) → Fin (X (s+i.val))) ×
               ((i : Fin n) → Fin (X (s+i.val))) //
        diminishingSum X n s p.1 = diminishingSum X n s p.2} ≃
        ((i : Fin n) → Fin (X (s+i.val))) :=
    { toFun := fun p => p.val.1
      invFun := fun v => ⟨(v,v), rfl⟩
      left_inv := fun ⟨⟨a,b⟩, h⟩ => by
        have hab : a = b := inj h
        subst b
        rfl
      right_inv := fun _ => rfl }
  simpa [Fintype.card_pi] using Fintype.card_congr e

open MeasureTheory AddCircle

/-- Parseval for a finite sum of distinct integer frequencies on the unit circle. -/
private theorem fourier_sum_mean {ι : Type*} [Fintype ι] (k : ι → ℤ) (hk : Function.Injective k) :
    ∫ θ : AddCircle (1 : ℝ), ‖∑ u, fourier (k u) θ‖ ^ 2 ∂haarAddCircle =
      (Fintype.card ι : ℝ) := by
  classical
  have ho := (orthonormal_fourier (T := (1 : ℝ))).comp k hk
  have h := ho.inner_sum (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ)) Finset.univ
  let F : C(AddCircle (1 : ℝ), ℂ) := ∑ u, fourier (k u)
  have hi := MeasureTheory.ContinuousMap.inner_toLp haarAddCircle F F
  simp only [F, map_sum] at hi
  simp only [one_smul, Function.comp_apply, fourierLp, map_one, mul_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at h
  have hh := hi.symm.trans h
  apply Complex.ofReal_injective
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq] at hh
  have move := (integral_ofReal (𝕜 := ℂ) (μ := (haarAddCircle : Measure (AddCircle (1:ℝ))))
    (f := fun θ : AddCircle (1:ℝ) => ‖∑ u, fourier (k u) θ‖ ^ 2)).symm
  exact move.trans (by simpa using hh)

private theorem fourier_finset_sum {ι : Type*} (t : Finset ι) (f : ι → ℤ) (θ : AddCircle (1 : ℝ)) :
    fourier (∑ i ∈ t, f i) θ = ∏ i ∈ t, fourier (f i) θ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, fourier_add, ih]

/-- Exact squared norm integral of the product of all diminishing-range Weyl sums. -/
theorem diminishing_mean_value {X : ℕ → ℕ} (step : ∀ i, (8 * X (i+1))^7 ≤ X i ^ 6)
    (n : ℕ) (hn : n ≤ 32) (s : ℕ) :
    ∫ θ : AddCircle (1 : ℝ),
      ‖∏ i : Fin n, ∑ j : Fin (X (s+i.val)),
         fourier (((X (s+i.val) + j.val)^7 : ℕ) : ℤ) θ‖^2 ∂haarAddCircle =
        ((∏ i : Fin n, X (s+i.val) : ℕ) : ℝ) := by
  classical
  have hk : Function.Injective (fun u => (diminishingSum X n s u : ℤ)) :=
    Nat.cast_injective.comp (diminishingSum_injective step n hn s)
  have eq (θ : AddCircle (1 : ℝ)) :
      (∏ i : Fin n, ∑ j : Fin (X (s+i.val)),
         fourier (((X (s+i.val) + j.val)^7 : ℕ) : ℤ) θ) =
      ∑ u, fourier (diminishingSum X n s u : ℤ) θ := by
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro u _
    simp only [diminishingSum, Nat.cast_sum]
    exact (fourier_finset_sum _ _ _).symm
  simp_rw [eq]
  simpa [Fintype.card_pi] using fourier_sum_mean _ hk

end A252487Research

end

section

open MeasureTheory AddCircle
namespace A252487Research

noncomputable def minorBroad (P : ℕ) (θ : AddCircle (1 : ℝ)) : ℂ :=
  ∑ x ∈ Finset.Ico 1 P, fourier ((x:ℤ)^7) θ

noncomputable def minorSmall (P : ℕ) (θ : AddCircle (1 : ℝ)) : ℂ :=
  ∏ i : Fin 32, ∑ x ∈ Finset.Ico (dyadicWidth P i) (2*dyadicWidth P i),
    fourier ((x:ℤ)^7) θ

def minorMass (P : ℕ) : ℕ := ∏ i : Fin 32, dyadicWidth P i

theorem minorSmall_continuous (P : ℕ) : Continuous (minorSmall P) := by
  unfold minorSmall
  exact continuous_finsetProd _ fun i _ => continuous_finsetSum _ fun x _ => (fourier _).continuous

theorem minorMass_pos (P : ℕ) (hp : 2^3667200 ≤ P) : 0 < minorMass P :=
  Finset.prod_pos fun i _ => (pow_pos (by decide : 0 < (2:ℕ)) _).trans_le (binary_lower hp i.isLt)

private theorem interval_sum_fin (X : ℕ) (θ : AddCircle (1:ℝ)) :
    (∑ x ∈ Finset.Ico X (2*X), fourier ((x:ℤ)^7) θ) =
     ∑ j : Fin X, fourier (((X+j.val)^7:ℕ):ℤ) θ := by
  classical
  refine Finset.sum_bij' (fun x h => (⟨x-X, by have := Finset.mem_Ico.mp h; omega⟩ : Fin X))
    (fun j _ => X+j.val) ?_ ?_ ?_ ?_ ?_
  · simp
  · intro j _
    apply Finset.mem_Ico.mpr
    have := j.isLt
    omega
  · intro x hx
    have := Finset.mem_Ico.mp hx
    simp; omega
  · intro j _
    apply Fin.ext
    simp
  · intro x hx
    have := Finset.mem_Ico.mp hx
    simp only
    rw [show X + (x-X) = x by omega]
    simp

theorem minorSmall_mean (P : ℕ) (b : ℝ) :
    ∫ α in Set.Ioc b (b+1), ‖minorSmall P (α:AddCircle (1:ℝ))‖^2 =
      (minorMass P:ℝ) := by
  have h := diminishing_mean_value (binary_step P) 32 (by decide) 0
  rw [AddCircle.integral_haarAddCircle] at h
  simp only [zero_add,inv_one,one_smul] at h
  have eq (θ : AddCircle (1:ℝ)) :
      minorSmall P θ = ∏ i : Fin 32, ∑ j : Fin (dyadicWidth P i.val),
          fourier (((dyadicWidth P i.val+j.val)^7 : ℕ):ℤ) θ := by
    unfold minorSmall
    apply Finset.prod_congr rfl
    intro i _
    exact interval_sum_fin _ θ
  have move := AddCircle.integral_preimage (1:ℝ) b (fun θ => ‖minorSmall P θ‖^2)
  rw [move]
  simp_rw [eq]
  convert! h using 1

private theorem mass_exponents (e : ℕ) (he : 3667200 ≤ e) :
    2000 +(e+1)*7 ≤ e/10 + ∑ i ∈ Finset.range 32, widthExp e i := by
  have h := total_binary_exponent e
  omega

theorem minorMass_budget (P : ℕ) (hp : 2^3667200 ≤ P) :
    2^2000*P^7 ≤ 2^(P.log2/10)*minorMass P := by
  let e := P.log2
  have pp : 0<P := (pow_pos (by decide : 0<(2:ℕ)) _).trans_le hp
  have he : 3667200 ≤ e := (Nat.le_log2 pp.ne').mpr hp
  have eHi : P < 2^(e+1) := (Nat.log2_lt pp.ne').mp (Nat.lt_succ_self _)
  have W (i : Fin 32) : dyadicWidth P i = 2^(widthExp e i) := by
    have hpos : 0 < dyadicWidth P i := (pow_pos (by decide : 0<(2:ℕ)) 30807).trans_le (binary_lower hp i.isLt)
    change (if widthExp e i = 0 then 0 else 2^(widthExp e i)) = _
    by_cases h : widthExp e i=0
    · have z : dyadicWidth P i=0 := if_pos h
      exact False.elim (hpos.ne' z)
    · exact if_neg h
  have mass : minorMass P = 2^(∑ i ∈ Finset.range 32, widthExp e i) := by
    unfold minorMass
    simp_rw [W]
    rw [Finset.prod_pow_eq_pow_sum,Fin.sum_univ_eq_sum_range]
  rw [mass,← pow_add]
  calc
    _ ≤ 2^2000 * (2^(e+1))^7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left eHi.le _)
    _ = 2^(2000+(e+1)*7) := by rw [← pow_mul, pow_add]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      exact mass_exponents e he

theorem norm_normalized_minor (P : ℕ) (α : ℝ) :
    ‖normalizedIntegrand P α‖ =
      (‖minorBroad P (α:AddCircle (1:ℝ))‖^64/(P:ℝ)^64) *
      (‖minorSmall P (α:AddCircle (1:ℝ))‖^2/(minorMass P:ℝ)^2) := by
  let θ : AddCircle (1:ℝ) := α
  let J (i : Fin 32) := ∑ x ∈ Finset.Ico (dyadicWidth P i) (2*dyadicWidth P i), fourier ((x:ℤ)^7) θ
  rw [normalizedIntegrand,norm_mul,show ‖charE (-(P:ℝ)^7*α)‖ = 1 from Complex.norm_exp_I_mul_ofReal _,one_mul,
      Fintype.prod_sum_type,Fintype.prod_prod_type,norm_mul]
  congr 1
  · change ‖∏ _j : Fin 64, minorBroad P θ / (P:ℂ)‖ = _
    simp [θ]
  · change ‖∏ i : Fin 32, ∏ _j : Fin 2, J i / (dyadicWidth P i:ℂ)‖ = _
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Finset.prod_pow,Finset.prod_div_distrib]
    rw [norm_pow,norm_div]
    change _ = ‖∏ i, J i‖^2 / (minorMass P:ℝ)^2
    rw [div_pow]
    congr 2
    change ‖∏ i : Fin 32, (dyadicWidth P i : ℂ)‖ = ((∏ i : Fin 32, dyadicWidth P i : ℕ):ℝ)
    rw [← Nat.cast_prod,Complex.norm_natCast]

end A252487Research

end

section

open MeasureTheory AddCircle
namespace A252487Research

private theorem broad_eq_integer (P : ℕ) (α : ℝ) :
    minorBroad P (α:AddCircle (1:ℝ)) =
      ∑ x ∈ Finset.Ico (1:ℤ) (P:ℤ), fourier (x^7) (α:AddCircle (1:ℝ)) := by
  classical
  unfold minorBroad
  refine Finset.sum_bij' (fun x _ => (x:ℤ)) (fun z _ => z.toNat) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have := Finset.mem_Ico.mp hx
    apply Finset.mem_Ico.mpr
    omega
  · intro z hz
    have := Finset.mem_Ico.mp hz
    apply Finset.mem_Ico.mpr
    omega
  · intro x _
    simp
  · intro z hz
    have := Finset.mem_Ico.mp hz
    omega
  · intro x _
    rfl

theorem minor_broad_saving {P : ℕ} (hp : 2^3667200 ≤ P) (α : ℝ)
    (outside : ∀ r : ℚ, r.den ≤ 2^(P.log2/4) →
      (2:ℝ)^(P.log2/4)/(P:ℝ)^7 < |r.den*α-r.num|) :
    ‖minorBroad P (α:AddCircle (1:ℝ))‖^64*(2:ℝ)^(P.log2/10) ≤ (P:ℝ)^64 := by
  let K : ℕ := 2^(P.log2/4)
  have pp := (pow_pos (by decide : 0<(2:ℕ)) _).trans_le hp
  have floor := (Nat.le_log2 pp.ne').mpr hp
  have hk : K ≤ P := (Nat.pow_le_pow_right (by decide : 0<2) (Nat.div_le_self _ _)).trans
    ((Nat.le_log2 pp.ne').mp le_rfl)
  have hkp : K ≤ P^7 := hk.trans (by simpa using Nat.pow_le_pow_right pp (by decide : 1 ≤ 7))
  obtain ⟨r,lo,hi,cop,close⟩ := minor_dirichlet P K α (pow_pos (by decide) _) hkp
    (fun r hr => by simpa [K] using outside r hr.le)
  rw [broad_eq_integer]
  have len : ((P:ℤ)-1).toNat ≤ P := by clear hp floor; omega
  exact minor_weyl_pointwise P r.den r.num α 1 P ((by decide : 3600000 ≤ 3667200).trans floor) len cop close lo hi

/-- The minor contribution on any measurable part of one complete period. -/
theorem normalized_minor_integral {P : ℕ} (hp : 2^3667200 ≤ P)
    (b : ℝ) (E : Set ℝ) (hE : MeasurableSet E) (sub : E ⊆ Set.Ioc b (b+1))
    (outside : ∀ α ∈ E, ∀ r : ℚ, r.den ≤ 2^(P.log2/4) →
      (2:ℝ)^(P.log2/4)/(P:ℝ)^7 < |r.den*α-r.num|) :
    ‖∫ α in E, normalizedIntegrand P α‖ ≤ (2:ℝ)⁻¹^100/(P:ℝ)^7 := by
  let S (α:ℝ) := ‖minorSmall P (α:AddCircle (1:ℝ))‖^2
  let M : ℝ := minorMass P
  let K : ℝ := 2^(P.log2/10)
  let C := 1/(K*M^2)
  have pp := (pow_pos (by decide : 0<(2:ℕ)) _).trans_le hp
  have pr : (0:ℝ)<P := by exact_mod_cast pp
  have mp : 0<M := Nat.cast_pos.mpr (minorMass_pos P hp)
  have kp : 0<K := pow_pos (by norm_num) _
  have cn : 0 ≤ C := one_div_nonneg.mpr (mul_nonneg kp.le (sq_nonneg M))
  have sc : Continuous S := by
    exact ((minorSmall_continuous P).comp (AddCircle.continuous_mk' (1:ℝ))).norm.pow _
  have inside : E ⊆ Set.Icc b (b+1) := sub.trans Set.Ioc_subset_Icc_self
  have point (α : ℝ) (hx : α ∈ E) :
      ‖normalizedIntegrand P α‖ ≤ C*S α := by
    have hs := minor_broad_saving hp α (outside α hx)
    rw [norm_normalized_minor]
    have hb : ‖minorBroad P (α:AddCircle (1:ℝ))‖^64/(P:ℝ)^64 ≤ 1/K := by
      apply (div_le_div_iff₀ (pow_pos pr _) kp).mpr
      simpa [K] using hs
    change _ * (S α / M^2) ≤ _
    calc
      _ ≤ (1/K)*(S α / M^2) := mul_le_mul_of_nonneg_right hb (div_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = _ := by dsimp [C]; ring
  have sfull : ∫ α in Set.Ioc b (b+1), S α = M := minorSmall_mean P b
  have smass : ∫ α in E, S α ≤ M := calc
    _ ≤ ∫ α in Set.Ioc b (b+1), S α := setIntegral_mono_set
      (sc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) (Filter.Eventually.of_forall fun x => sq_nonneg _)
      sub.eventuallyLE
    _ = M := sfull
  calc
    _ ≤ ∫ α in E, ‖normalizedIntegrand P α‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ α in E, C*S α := setIntegral_mono_on
      ((normalized_continuous P).norm.integrableOn_Icc.mono_set inside)
      ((continuous_const.mul sc).integrableOn_Icc.mono_set inside) hE point
    _ = C * ∫ α in E, S α := integral_const_mul ..
    _ ≤ C*M := mul_le_mul_of_nonneg_left smass cn
    _ = 1/(K*M) := by dsimp [C]; field_simp
    _ ≤ _ := by
      have hb := minorMass_budget P hp
      have hb' : (2:ℝ)^2000*(P:ℝ)^7 ≤ K*M := by
        change _ ≤ (2:ℝ)^(P.log2/10)*(minorMass P:ℝ)
        exact_mod_cast hb
      have h100 : (2:ℝ)^100 ≤ (2:ℝ)^2000 := pow_le_pow_right₀ (by norm_num) (by decide)
      have hsmall := (mul_le_mul_of_nonneg_right h100 (by positivity : 0≤(P:ℝ)^7)).trans hb'
      rw [inv_pow, ← one_div, div_div]
      exact one_div_le_one_div_of_le (by positivity) hsmall

end A252487Research

end

section

open MeasureTheory Finset Set AddCircle

namespace A252487Research

theorem catalogue_from_nonvanishing (h : ∀ P : ℕ, 2^3667200 ≤ P →
    ∃ s : ℝ, (∫ t in s..s+1, normalizedIntegrand P t) ≠ 0) :
    ∀ n : ℕ, 2 ≤ n → OMA.S_oeis_a252487.a n ≤ OMA.S_oeis_a252487.a 2 := by
  apply catalogue_from_positive_integrals
  intro P hP
  obtain ⟨s,hs⟩ := h P hP
  have hn : representationIntegral P ≠ 0 := by
    rw [shifted_representation_integral hP s]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (slot_volume_pos hP).ne') hs
  have count := seventh_power_integral (rangeSet P) ((P:ℤ)^7)
  change representationIntegral P = _ at count
  rw [count] at hn ⊢
  simp only [Complex.natCast_re, Nat.cast_pos]
  exact Nat.pos_of_ne_zero (fun h => hn (by rw [h]; simp))

/-- The two error bounds imply nonvanishing even for a complex main term. -/
theorem nonzero_of_main_term {R B J : ℂ} (hB : ‖B-1‖ ≤ 1/3)
    (hJ : (2:ℝ)^(-81:ℤ) < ‖J‖) (hE : ‖R-B*J‖ ≤ (2:ℝ)^(-90:ℤ)) : R ≠ 0 := by
  intro h
  rw [h,zero_sub,norm_neg,norm_mul] at hE
  have hb : (2/3:ℝ) ≤ ‖B‖ := by
    have h' := norm_sub_norm_le (1:ℂ) B
    rw [norm_one,norm_sub_rev] at h'
    linarith
  have hbig := mul_lt_mul_of_pos_left hJ (by norm_num : 0 < (2/3:ℝ))
  have hlarge := mul_le_mul_of_nonneg_right hb (norm_nonneg J)
  have hnum : (2:ℝ)^(-90:ℤ) ≤ (2/3:ℝ)*2^(-81:ℤ) := by norm_num
  exact (not_lt_of_ge hnum) (hbig.trans_le (hlarge.trans hE))

end A252487Research

end

section

open MeasureTheory Set
open A252487Research

theorem oma_root_main_oeis_a252487 : type_of% @OMA.S_oeis_a252487.main := by
  apply catalogue_from_nonvanishing
  intro P hp
  let H : ℕ := 2^(P.log2/4)
  let δ : ℝ := (H:ℝ)/(P:ℝ)^7
  let η : ℝ := 2*δ
  obtain ⟨hH,hd,hs,hdis⟩ := final_arc_parameters hp
  have hP : 0 < P := (pow_pos (by decide) _).trans_le hp
  let s := startPeriod H
  let E := minorSet H η
  have hm := normalized_minor_integral hp s E (measurable_minorSet _ _)
    (fun _ h => h.1) (fun α hα r hq => by
      have h := minor_separated hH hd hs (show α ∈ minorSet H (2*δ) from hα) r hq
      simpa only [δ,H,Nat.cast_pow,Nat.cast_ofNat] using h)
  have hη : η = 2*(H:ℝ)/(P:ℝ)^7 := by dsimp [η,δ]; ring
  let M := ∫ u in majorSet H η, normalizedIntegrand P u
  let m := ∫ u in E, normalizedIntegrand P u
  have hM : (2:ℝ)^(-85:ℤ) < ‖(P:ℂ)^7*M‖ := by
    dsimp only [M]; rw [hη]; exact major_norm_lower hp
  have hsmall : ‖(P:ℂ)^7*m‖ ≤ ((2:ℝ)⁻¹)^100 := by
    rw [norm_mul,norm_pow,Complex.norm_natCast,mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hm
  refine ⟨s, ?_⟩
  rw [period_split (by change (0:ℝ)≤2*δ; positivity) hdis]
  change M+m ≠ 0
  intro hz
  have he : M = -m := eq_neg_of_add_eq_zero_left hz
  rw [he,mul_neg,norm_neg] at hM
  have hn : ((2:ℝ)⁻¹)^100 ≤ (2:ℝ)^(-85:ℤ) := by norm_num
  exact (not_lt_of_ge (hsmall.trans hn)) hM

end

/-- `H2` is the accepted root `∀ n ≥ 2, a n ≤ a 2` at a prime `p` (so `2 ≤ p`), with the root's own evaluation
`A252487Research.at_two : a 2 = 128`; the size hypothesis on `p` is unused. -/
theorem OMA.solution : OMA.R_oeis_a252487_R1.H2 := by
  intro p hp _
  have h := oma_root_main_oeis_a252487 p hp.two_le
  rw [A252487Research.at_two] at h
  exact h
