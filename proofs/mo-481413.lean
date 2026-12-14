import OMAStatements.S_mo_481413
/- References:
Yiannis T., Bounds of modular functions on the Ford circles (2024), https://mathoverflow.net/questions/481413
Philippe Di Francesco, Pierre Mathieu and David Sénéchal, Conformal Field Theory (1997), compact-boson partition function, https://doi.org/10.1007/978-1-4612-2256-9
Leonhard Euler, Introductio in analysin infinitorum (1748), https://scholarlycommons.pacific.edu/euler-works/101/
Open Math Agents, rank-one theta packet (2026), https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/CongruentNumber.Tunnell_even.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.lean
Open Math Agents, shifted theta series (2026), https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/CongruentNumber.Tunnell_even.R1.H3.R1.H2.R1.H1.R1.H1.lean
Open Math Agents, Euler partition generating function and square-root factor (2026), https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1106.erdos_1106.parts.i.lean
Open Math Agents, eta translation and integer matrix reduction (2026), https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA179524.conjecture2.lean
Formal Conjectures Authors, partition number definition (2025), https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjecturesForMathlib/Combinatorics/Enumerative/Partition/Basic.lean
-/

namespace OMA.FordDisproof

open Complex Matrix Matrix.SpecialLinearGroup ModularGroup
open scoped Classical UpperHalfPlane MatrixGroups
noncomputable section

def topPoint : ℍ := ⟨Complex.I, by simp⟩

lemma modular_det (g : SL(2, ℤ)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  rw [← Matrix.det_fin_two]
  exact g.det_coe

/-- Left multiplication by an inversion and a translation is one Euclidean step on the first column. -/
lemma subgroup_of_ST (H : Subgroup SL(2, ℤ)) (hS : S ∈ H) (hT : T ∈ H) (g : SL(2, ℤ)) :
    g ∈ H := by
  have hneg : (-1 : SL(2, ℤ)) ∈ H := by
    have hSS : S * S = -1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
    rw [← hSS]
    exact H.mul_mem hS hS
  have step : ∀ n : ℕ, ∀ A : SL(2, ℤ), (A 1 0).natAbs = n → A ∈ H := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A hn
      by_cases hc : A 1 0 = 0
      · have hdet := modular_det A
        have hmul : A 0 0 * A 1 1 = 1 := by simpa [hc] using hdet
        rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmul with ⟨ha,hd⟩ | ⟨ha,hd⟩
        · have heq : A = T ^ (A 0 1) := by
            ext i j
            fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T_zpow, ha, hd, hc]
          rw [heq]
          exact H.zpow_mem hT _
        · have heq : A = (-1) * T ^ (-(A 0 1)) := by
            ext i j
            fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T_zpow, ha, hd, hc]
          rw [heq]
          exact H.mul_mem hneg (H.zpow_mem hT _)
      · let k : ℤ := -(A 0 0 / A 1 0)
        let B : SL(2, ℤ) := S * (T ^ k * A)
        have hb : B 1 0 = A 0 0 % A 1 0 := by
          change (S * (T^k*A)).1 1 0 = _
          rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
            ModularGroup.coe_T_zpow]
          simp [ModularGroup.S, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, k] <;>
            linear_combination -(Int.emod_add_ediv_mul (A 0 0) (A 1 0))
        have hnon := Int.emod_nonneg (A 0 0) hc
        have hlt := Int.emod_lt (A 0 0) hc
        have hdec : (B 1 0).natAbs < n := by
          rw [hb, ← hn]
          omega
        have hB := ih _ hdec B rfl
        have hST : S * T^k ∈ H := H.mul_mem hS (H.zpow_mem hT _)
        have hA := H.mul_mem (H.inv_mem hST) hB
        have eqA : (S*T^k)⁻¹ * B = A := by
          change (S*T^k)⁻¹ * (S*(T^k*A)) = A
          rw [← mul_assoc S (T^k) A, ← mul_assoc, inv_mul_cancel, one_mul]
        exact eqA ▸ hA
  exact step _ g rfl

lemma map_entry (g : SL(2, ℤ)) (i j : Fin 2) :
    ((mapGL ℝ g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j = (g i j : ℝ) := rfl

lemma modular_coe (g : SL(2, ℤ)) (z : ℍ) :
    ((g • z : ℍ) : ℂ) = (g 0 0 * (z : ℂ) + g 0 1) / (g 1 0 * (z : ℂ) + g 1 1) := by
  have hd : ((mapGL ℝ g).det : ℝ) = 1 :=
    (((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) g).det_coe)
  change (((mapGL ℝ g) • z : ℍ) : ℂ) = _
  rw [UpperHalfPlane.coe_smul_of_det_pos (show 0 < ((mapGL ℝ g).det : ℝ) by rw [hd]; norm_num)]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, map_entry]

lemma modular_im (g : SL(2, ℤ)) (z : ℍ) :
    (g • z).im = z.im / Complex.normSq (g 1 0 * (z : ℂ) + g 1 1) := by
  rw [ModularGroup.im_smul_eq_div_normSq]
  congr 2

lemma coe_S (z : ℍ) : ((S • z : ℍ) : ℂ) = -1 / (z : ℂ) := by
  rw [UpperHalfPlane.modular_S_smul]
  change (-(z : ℂ))⁻¹ = _
  ring

lemma coe_T (z : ℍ) : ((T • z : ℍ) : ℂ) = (z : ℂ) + 1 := by
  rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]
  push_cast
  ring

lemma coe_inv_T (z : ℍ) : ((T⁻¹ • z : ℍ) : ℂ) = (z : ℂ) - 1 := by
  have h := coe_T (T⁻¹ • z)
  rw [← mul_smul, mul_inv_cancel, one_smul] at h
  linear_combination -h

lemma coe_T_pow (u : ℤ) (z : ℍ) :
    ((T ^ u • z : ℍ) : ℂ) = (z : ℂ) + u := by
  rw [UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.coe_vadd, Complex.ofReal_intCast]
  exact add_comm _ _

def reflect (z : ℍ) : ℍ :=
  ⟨-star (z : ℂ), by simpa [Complex.star_def] using z.im_pos⟩

lemma reflect_twice (z : ℍ) : reflect (reflect z) = z := by
  ext
  change -star (-star (z : ℂ)) = _
  simp

lemma reflect_S (z : ℍ) : reflect (S • reflect z) = S • z := by
  ext
  change -star ((S • reflect z : ℍ) : ℂ) = _
  rw [coe_S, coe_S]
  change -star (-1 / -star (z : ℂ)) = _
  simp [map_div₀, Complex.star_def, neg_div, one_div]

lemma reflect_T (z : ℍ) : reflect (T • reflect z) = T⁻¹ • z := by
  ext
  change -star ((T • reflect z : ℍ) : ℂ) = _
  rw [coe_T, coe_inv_T]
  change -star (-star (z : ℂ) + 1) = _
  simp [sub_eq_add_neg]
  ring

lemma modular_reflect_coe (g : SL(2, ℤ)) (z : ℍ) :
    ((reflect (g • reflect z) : ℍ) : ℂ) =
      (g 0 0 * (z : ℂ) - g 0 1) / (-(g 1 0) * (z : ℂ) + g 1 1) := by
  change -star ((g • reflect z : ℍ) : ℂ) = _
  rw [modular_coe]
  change -star ((g 0 0 * -star (z : ℂ) + g 0 1) / (g 1 0 * -star (z : ℂ) + g 1 1)) = _
  simp only [Complex.star_def, map_div₀, map_add, map_mul, map_neg, map_intCast, Complex.conj_conj]
  rw [← neg_div]
  congr 1 <;> push_cast <;> ring

lemma coprime_of_det {a b c d : ℤ} (h : a * d - b * c = 1) : Int.gcd a c = 1 := by
  refine Int.gcd_eq_one_iff.mpr fun e ha hc => ?_
  rw [← h]
  exact dvd_sub (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_right hc _)

lemma ford_of_coordinates (z : ℂ) {p : ℤ} {k : ℕ} (hk : 0 < k) (hgcd : Int.gcd p k = 1)
    (hz : 0 < z.im) (h : Complex.normSq (z - (p : ℂ) / (k : ℂ)) = z.im / (k : ℝ) ^ 2) :
    OMA.S_mo_481413.OnFordCircle z := by
  have hreal : (p : ℂ) / (k : ℂ) = (((p : ℝ) / (k : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  refine Or.inr ⟨p, k, hk, hgcd, fun hz' => ?_, ?_⟩
  · rw [hz', hreal, Complex.ofReal_im] at hz
    exact (lt_irrefl _ hz).elim
  let R : ℝ := 1 / (2 * (k : ℝ) ^ 2)
  have hr : 0 < R := by dsimp [R]; positivity
  have hR : 2 * R = 1 / (k : ℝ) ^ 2 := by
    dsimp [R]
    ring
  change ‖z - ((p : ℂ) / (k : ℂ) + Complex.I / (2 * (k : ℂ) ^ 2))‖ = R
  have hcentre : Complex.I / (2 * (k : ℂ) ^ 2) = (R : ℂ) * Complex.I := by
    dsimp [R]
    push_cast
    ring
  rw [hcentre, hreal]
  have hh : ‖z - ((((p : ℝ) / (k : ℝ) : ℝ) : ℂ) + R * Complex.I)‖ ^ 2 = R ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    rw [hreal, Complex.normSq_apply] at h
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im] at h ⊢
    simp only [mul_zero, mul_one, sub_zero, zero_add, add_zero, zero_mul] at h ⊢
    have h' : z.im / (k : ℝ) ^ 2 = 2 * R * z.im := by rw [hR]; ring
    nlinarith only [h, h']
  nlinarith [norm_nonneg (z - ((((p : ℝ) / (k : ℝ) : ℝ) : ℂ) + R * Complex.I))]

lemma orbit_top_ford (g : SL(2, ℤ)) :
    OMA.S_mo_481413.OnFordCircle ((g • topPoint : ℍ) : ℂ) := by
  let a := g 0 0
  let b := g 0 1
  let c := g 1 0
  let d := g 1 1
  have hdet : a*d - b*c = 1 := modular_det g
  have hIm : (g • topPoint).im = 1 / Complex.normSq ((c : ℂ) * Complex.I + d) := by
    rw [modular_im]
    simp [c, d, topPoint, UpperHalfPlane.im]
  by_cases hc : c = 0
  · have hd : a * d = 1 := by simpa [hc] using hdet
    have hd' : d = 1 ∨ d = -1 := by
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hd with ⟨_,h⟩ | ⟨_,h⟩
      · exact Or.inl h
      · exact Or.inr h
    apply Or.inl
    change (g • topPoint).im = 1
    rw [hIm, hc]
    rcases hd' with hd' | hd' <;> simp [hd']
  · have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc
    let z : ℂ := (g • topPoint : ℍ)
    let den : ℂ := (c : ℂ) * Complex.I + d
    have hden : den ≠ 0 := by
      intro h
      apply hc
      have hi := congrArg Complex.im h
      simpa [den, Complex.mul_im] using hi
    have hz : z = ((a : ℂ) * Complex.I + b) / den := modular_coe g topPoint
    have hshift : z - (a : ℂ) / (c : ℂ) = -1 / ((c : ℂ) * den) := by
      rw [hz]
      have hcast : (a : ℂ) * (d : ℂ) - (b : ℂ) * (c : ℂ) = 1 := by exact_mod_cast hdet
      field_simp [hden, hcC]
      dsimp [den]
      linear_combination -hcast
    have hq : Complex.normSq (z - (a : ℂ) / (c : ℂ)) = z.im / (c : ℝ) ^ 2 := by
      change _ = (g • topPoint).im / _
      rw [hshift, Complex.normSq_div, map_mul, hIm]
      have hc_sq : Complex.normSq (c : ℂ) = (c : ℝ)^2 := by
        push_cast
        simp [Complex.normSq_apply, pow_two]
      rw [hc_sq]
      norm_num <;> ring
    have hk : 0 < c.natAbs := Int.natAbs_pos.mpr hc
    have hcz : (c.natAbs : ℤ) = |c| := Int.natCast_natAbs c
    rcases lt_or_gt_of_ne hc with hneg | hpos
    · have hv : (c.natAbs : ℤ) = -c := hcz.trans (abs_of_neg hneg)
      have he : ((-a : ℤ) : ℂ) / (c.natAbs : ℂ) = (a : ℂ) / (c : ℂ) := by
        have hs : (c.natAbs : ℂ) = -(c : ℂ) := by
          simpa only [Int.cast_natCast, Int.cast_neg] using congrArg ((↑) : ℤ → ℂ) hv
        rw [hs, Int.cast_neg, neg_div_neg_eq]
      refine ford_of_coordinates (p := -a) z hk ?_ (g • topPoint).im_pos ?_
      · apply coprime_of_det (b := -b) (d := -d)
        rw [hv]
        linarith only [hdet]
      · have hs : (c.natAbs : ℝ) = -(c : ℝ) := by
          simpa only [Int.cast_natCast, Int.cast_neg] using congrArg ((↑) : ℤ → ℝ) hv
        simpa only [he, hs, neg_sq] using hq
    · have hv : (c.natAbs : ℤ) = c := hcz.trans (abs_of_pos hpos)
      have hs : (c.natAbs : ℂ) = (c : ℂ) := by
        simpa only [Int.cast_natCast] using congrArg ((↑) : ℤ → ℂ) hv
      have hs' : (c.natAbs : ℝ) = (c : ℝ) := by
        simpa only [Int.cast_natCast] using congrArg ((↑) : ℤ → ℝ) hv
      refine ford_of_coordinates (p := a) z hk ?_ (g • topPoint).im_pos ?_
      · rw [hv]
        exact coprime_of_det hdet
      · simpa only [hs, hs'] using hq

end
end OMA.FordDisproof

namespace OMA.FordDisproof

open Complex Finset Real
open scoped Classical UpperHalfPlane MatrixGroups
noncomputable section

def shift (u z : ℂ) : ℂ := Complex.exp (π*I*u^2*z)*jacobiTheta₂ (u*z) z

lemma shift_hasSum (u z : ℂ) (hz : 0 < z.im) :
    HasSum (fun k : ℤ => Complex.exp (π*I*((k:ℂ)+u)^2*z)) (shift u z) := by
  apply ((hasSum_jacobiTheta₂_term (u*z) hz).mul_left _).congr_fun
  intro k
  rw [jacobiTheta₂_term,←Complex.exp_add]
  congr 1
  ring

lemma shift_invert (u z : ℂ) (hz : z≠0) :
    shift u (-1/z) = (-I*z)^(1/2:ℂ)*jacobiTheta₂ u z := by
  rw [shift,jacobiTheta₂_functional_equation u z]
  rw [show u*(-1/z)= -(u/z) by ring,jacobiTheta₂_neg_left]
  rw [show (π:ℂ)*I*u^2*(-1/z)= -π*I*u^2/z by ring]
  have h : (-I*z)^(1/2:ℂ)≠0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero (by simp) hz))
  field_simp

lemma half_scale {r : ℝ} (hr : 0<r) {w : ℂ} (hw : w≠0) :
    ((r:ℂ)*w)^(1/2:ℂ) = (√r:ℂ)*w^(1/2:ℂ) := by
  have hc : (r:ℂ)≠0 := by exact_mod_cast hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hc hw),Complex.log_ofReal_mul hr hw,add_mul,Complex.exp_add,
    ←Complex.cpow_def_of_ne_zero hw,Complex.ofReal_log hr.le,←Complex.cpow_def_of_ne_zero hc]
  congr 1
  rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow hr.le]
  norm_num

def packet (D : ℕ) [NeZero D] (r : ZMod D) (z : ℂ) : ℂ :=
  shift ((r.val:ℂ)/D) ((D:ℂ)*z)

def kernel (D : ℕ) (z : ℂ) (u : ℤ) := Complex.exp (π*I*(u:ℂ)^2*z/D)

lemma packet_hasSum {D : ℕ} [NeZero D] (r : ZMod D) {z : ℂ} (hz : 0<z.im) :
    HasSum (fun l : ℤ => kernel D z (D*l+r.val)) (packet D r z) := by
  have hD : (D:ℂ)≠0 := by exact_mod_cast NeZero.ne D
  have hp : (0:ℝ)<D := Nat.cast_pos.mpr (NeZero.pos D)
  apply (shift_hasSum ((r.val:ℂ)/D) ((D:ℂ)*z) (by simpa [Complex.mul_im] using (mul_pos hp hz))).congr_fun
  intro l
  unfold kernel
  congr 1
  push_cast
  field_simp

lemma class_hasSum {D : ℕ} [NeZero D] (r : ZMod D) {z : ℂ} (hz : 0<z.im) :
    HasSum (fun n : ℤ => if (n:ZMod D)=r then kernel D z n else 0) (packet D r z) := by
  let e (l : ℤ) := (D:ℤ)*l+r.val
  have hD : (D:ℤ)≠0 := by exact_mod_cast NeZero.ne D
  have hi : Function.Injective e := fun a b h => mul_left_cancel₀ hD (add_right_cancel h)
  apply (hi.hasSum_iff ?_).mp
  · apply (packet_hasSum r hz).congr_fun
    intro l
    simp [Function.comp_def,e]
  · intro n hn
    split_ifs with h
    · exfalso
      apply hn
      obtain ⟨l,hl⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (r.val:ℤ) n D).mp (by simpa using h.symm)
      exact ⟨l,by dsimp [e]; omega⟩
    · rfl

lemma jacobi_packet {D : ℕ} [NeZero D] (r : ZMod D) {z : ℂ} (hz : 0<z.im) :
    jacobiTheta₂ ((r.val:ℂ)/D) (z/D) = ∑ s : ZMod D, ZMod.stdAddChar (r*s)*packet D s z := by
  have hp : (0:ℝ)<D := Nat.cast_pos.mpr (NeZero.pos D)
  have hz' : 0<(z/(D:ℂ)).im := by simp [div_eq_mul_inv,Complex.mul_im]; positivity
  apply (hasSum_jacobiTheta₂_term _ hz').unique
  apply (hasSum_sum (s:=univ) (fun s _ => (class_hasSum s hz).mul_left (ZMod.stdAddChar (r*s)))).congr_fun
  intro n
  rw [sum_eq_single (n:ZMod D)]
  · rw [if_pos rfl,show r*(n:ZMod D)=(((r.val:ℤ)*n:ℤ):ZMod D) by push_cast; simp,ZMod.stdAddChar_coe]
    simp only [kernel,jacobiTheta₂_term,←Complex.exp_add,Int.cast_mul,Int.cast_natCast]
    congr 1
    ring
  · intro t _ ht
    simp [Ne.symm ht]
  · simp

theorem packet_S {D : ℕ} [NeZero D] (r : ZMod D) {z : ℂ} (hz : 0<z.im) :
    packet D r (-1/z) = ((-I*z)^(1/2:ℂ)/(√(D:ℝ):ℂ))*
      ∑ s : ZMod D, ZMod.stdAddChar (r*s)*packet D s z := by
  have hD : (D:ℂ)≠0 := by exact_mod_cast NeZero.ne D
  have hp : (0:ℝ)<D := Nat.cast_pos.mpr (NeZero.pos D)
  have hzne : z≠0 := by intro e; simp [e] at hz
  rw [packet, show (D:ℂ)*(-1/z)= -1/(z/D) by field_simp, shift_invert _ _ (div_ne_zero hzne hD),
    jacobi_packet r hz]
  congr 1
  rw [show -I*(z/(D:ℂ))=(((D:ℝ)⁻¹:ℝ):ℂ)*(-I*z) by push_cast; ring,
    half_scale (inv_pos.mpr hp) (mul_ne_zero (by simp) hzne),Real.sqrt_inv,Complex.ofReal_inv]
  ring


end
end OMA.FordDisproof

namespace OMA.FordDisproof

open Complex Finset Real
open scoped Classical
noncomputable section

def root (D : ℕ) : ℂ := (Real.sqrt (D : ℝ) : ℂ)

lemma root_ne {D : ℕ} [NeZero D] : root D ≠ 0 := by
  unfold root
  exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos D))).ne'

lemma root_sq {D : ℕ} : root D * root D = (D : ℂ) := by
  simpa only [root, Complex.ofReal_mul, Complex.ofReal_natCast] using
    congrArg ((↑) : ℝ → ℂ) (Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) D))

def fourier {D : ℕ} [NeZero D] (f : ZMod D → ℂ) (x : ZMod D) : ℂ :=
  (root D)⁻¹ * ∑ y : ZMod D, ZMod.stdAddChar (x * y) * f y

def pairing {D : ℕ} [NeZero D] (u : ZMod D) (f g : ZMod D → ℂ) : ℂ :=
  ∑ x : ZMod D, f x * g (u * x)

lemma sum_char {D : ℕ} [NeZero D] (x : ZMod D) :
    ∑ y : ZMod D, ZMod.stdAddChar (y * x) = (if x = 0 then (D : ℂ) else 0) := by
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar D), ZMod.card]
  split_ifs <;> simp

lemma fourier_scale {D : ℕ} [NeZero D] (a : ℂ) (f : ZMod D → ℂ) (x : ZMod D) :
    fourier (fun y => a * f y) x = a * fourier f x := by
  unfold fourier
  rw [mul_left_comm a]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  ring

lemma sum_rotate {α β γ A : Type*} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid A]
    (F : α → β → γ → A) :
    (∑ a, ∑ b, ∑ c, F a b c) = ∑ b, ∑ c, ∑ a, F a b c := by
  calc
    _ = ∑ b, ∑ a, ∑ c, F a b c := sum_comm
    _ = _ := sum_congr rfl (fun _ _ => sum_comm)

lemma pairing_fourier {D : ℕ} [NeZero D] {u : ZMod D} (hu : u * u = 1)
    (f g : ZMod D → ℂ) :
    pairing u (fourier f) (fourier g) =
      ∑ x : ZMod D, f x * g (-(u * x)) := by
  have hr : root D ≠ 0 := root_ne
  have hD : (D : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne D
  have ex (x y z : ZMod D) :
      ZMod.stdAddChar (x * y) * ZMod.stdAddChar (u * x * z) = ZMod.stdAddChar (x * (y + u * z)) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  unfold pairing
  calc
    _ = ((D : ℂ)⁻¹) * ∑ y : ZMod D, ∑ z : ZMod D,
        (∑ x : ZMod D, ZMod.stdAddChar (x * (y + u * z))) * (f y * g z) := by
      have hf (x : ZMod D) : fourier f x * fourier g (u*x) =
          ((D : ℂ)⁻¹) * ∑ y : ZMod D, ∑ z : ZMod D, ZMod.stdAddChar (x*(y+u*z)) * (f y*g z) := by
        unfold fourier
        rw [mul_mul_mul_comm, ← mul_inv, root_sq, Finset.sum_mul_sum]
        congr 1
        apply sum_congr rfl
        intro y _
        apply sum_congr rfl
        intro z _
        rw [← ex]
        ring
      calc
        _ = ((D : ℂ)⁻¹) * ∑ x : ZMod D, ∑ y : ZMod D, ∑ z : ZMod D,
            ZMod.stdAddChar (x*(y+u*z)) * (f y*g z) := by
          rw [mul_sum]
          exact sum_congr rfl (fun x _ => hf x)
        _ = _ := by
          rw [sum_rotate]
          simp_rw [← sum_mul]
    _ = ∑ y : ZMod D, f y * g (-(u * y)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro y _
      rw [sum_eq_single (-(u * y))]
      · have hh : y + u * -(u * y) = 0 := by
          rw [mul_neg, ← mul_assoc, hu, one_mul, add_neg_cancel]
        rw [sum_char, if_pos hh, ← mul_assoc, inv_mul_cancel₀ hD, one_mul]
      · intro z _ hz
        have hh : y + u * z ≠ 0 := by
          intro hz'
          apply hz
          have hy := congrArg (u * ·) hz'
          rw [mul_add, ← mul_assoc u u z, hu, one_mul, mul_zero] at hy
          exact eq_neg_of_add_eq_zero_right hy
        rw [sum_char, if_neg hh, zero_mul]
      · simp

lemma char_norm {D : ℕ} [NeZero D] (x : ZMod D) : ‖ZMod.stdAddChar x‖ = 1 := by
  exact Circle.norm_coe (ZMod.toCircle x)

lemma conj_char {D : ℕ} [NeZero D] (x : ZMod D) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  simpa only [Complex.star_def] using (AddChar.map_neg_eq_conj ZMod.stdAddChar x).symm

lemma conj_fourier {D : ℕ} [NeZero D] (f : ZMod D → ℂ) (x : ZMod D) :
    star (fourier f x) = fourier (fun y => star (f y)) (-x) := by
  simp only [fourier, star_mul, star_inv₀, star_sum, conj_char, neg_mul]
  have he : star (root D) = root D := by simp [root, Complex.star_def]
  rw [he]
  simp only [mul_comm]

lemma sqNorm_fourier {D : ℕ} [NeZero D] (f : ZMod D → ℂ) :
    ∑ x : ZMod D, ‖fourier f x‖ ^ 2 = ∑ x : ZMod D, ‖f x‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.sq_norm, ← Complex.mul_conj, ← Complex.star_def]
  simp_rw [conj_fourier]
  simpa [pairing] using
    (pairing_fourier (D := D) (u := -1) (by simp) f (fun x => star (f x)))

lemma fourier_twice {D : ℕ} [NeZero D] (f : ZMod D → ℂ) (x : ZMod D) :
    fourier (fourier f) x = f (-x) := by
  let delta (y : ZMod D) : ℂ := if y = x then 1 else 0
  have hdelta (y : ZMod D) : fourier delta y = (root D)⁻¹ * ZMod.stdAddChar (y*x) := by
    unfold fourier
    congr 1
    rw [sum_eq_single x]
    · simp [delta]
    · intro b _ hb
      simp [delta, hb]
    · simp
  calc
    _ = pairing 1 (fourier delta) (fourier f) := by
      rw [pairing, fourier, mul_sum]
      apply sum_congr rfl
      intro y _
      rw [hdelta, one_mul, mul_comm y x, mul_assoc]
    _ = _ := by
      rw [pairing_fourier (one_mul (1 : ZMod D))]
      simp [delta]

section
variable {D : ℕ} [NeZero D]

def liftSq (r : ZMod D) : ZMod (2 * D) := (r.val : ZMod (2 * D)) ^ 2

lemma liftSq_cast (hD : Even D) (n : ℤ) :
    liftSq (n : ZMod D) = ((n : ZMod (2 * D)) ^ 2) := by
  let r := (n : ZMod D).val
  have hr : ((r : ℤ) : ZMod D) = (n : ZMod D) := by simp [r]
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub n (r : ℤ) D).mp hr.symm
  obtain ⟨d, hd⟩ := hD
  have he : ((r : ℤ) : ZMod (2 * D)) ^ 2 = (n : ZMod (2 * D)) ^ 2 := by
    rw [← Int.cast_pow, ← Int.cast_pow, ZMod.intCast_eq_intCast_iff_dvd_sub]
    use -k * (r : ℤ) + (d : ℤ) * k ^ 2
    have hn : n = (r : ℤ) - (D : ℤ) * k := by omega
    have hd' : (D : ℤ) = 2 * (d : ℤ) := by exact_mod_cast (show D = 2*d by omega)
    rw [hn, Nat.cast_mul, hd']
    ring
  simpa [liftSq, r, Int.cast_natCast] using he

def chirp (u : ℤ) (f : ZMod D → ℂ) (r : ZMod D) : ℂ :=
  ZMod.stdAddChar ((u : ZMod (2*D)) * liftSq r) * f r

lemma chirp_scale (u : ℤ) (a : ℂ) (f : ZMod D → ℂ) (x : ZMod D) :
    chirp u (fun y => a * f y) x = a * chirp u f x := by
  unfold chirp
  ring

lemma chirp_norm (u : ℤ) (f : ZMod D → ℂ) (x : ZMod D) :
    ‖chirp u f x‖ = ‖f x‖ := by
  letI : NeZero (2 * D) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne D)⟩
  rw [chirp, norm_mul, char_norm, one_mul]

lemma char_double (n : ℤ) :
    ZMod.stdAddChar ((2 * n : ℤ) : ZMod (2 * D)) = ZMod.stdAddChar (n : ZMod D) := by
  letI : NeZero (2 * D) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne D)⟩
  rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  have h : (D : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne D
  field_simp

/-- Completing the square with a unit whose square is one modulo twice the lattice modulus. -/
lemma square_completion (hD : Even D) (u : ℤ) (hu : (u : ZMod (2*D)) ^ 2 = 1)
    (r s t : ZMod D) :
    ZMod.stdAddChar ((u : ZMod (2*D)) * liftSq r) * ZMod.stdAddChar (r * s) *
      ZMod.stdAddChar ((u : ZMod (2*D)) * liftSq s) * ZMod.stdAddChar (s * t) *
      ZMod.stdAddChar ((u : ZMod (2*D)) * liftSq t) =
    ZMod.stdAddChar ((u : ZMod (2*D)) * liftSq (s + (u : ZMod D) * (r+t))) *
      ZMod.stdAddChar (-(u : ZMod D) * r * t) := by
  obtain ⟨r, rfl⟩ := ZMod.intCast_surjective r
  obtain ⟨s, rfl⟩ := ZMod.intCast_surjective s
  obtain ⟨t, rfl⟩ := ZMod.intCast_surjective t
  simp only [← Int.cast_mul, ← Int.cast_add, ← Int.cast_neg, ← char_double (D := D),
    liftSq_cast hD, ← AddChar.map_add_eq_mul]
  congr 1
  push_cast
  linear_combination -(u : ZMod (2*D)) * ((r : ZMod (2*D)) + (t : ZMod (2*D)))^2 * hu -
    2 * (s : ZMod (2*D)) * ((r : ZMod (2*D)) + (t : ZMod (2*D))) * hu

lemma chirp_fourier_word (hD : Even D) (u : ℤ) (hu : (u : ZMod (2*D)) ^ 2 = 1)
    (f : ZMod D → ℂ) :
    let c := (root D)⁻¹ * ∑ s : ZMod D, ZMod.stdAddChar ((u : ZMod (2*D)) * liftSq s)
    chirp u (fourier (chirp u (fourier (chirp u f)))) =
      fun r => c * fourier f (-(u : ZMod D) * r) := by
  dsimp only
  funext r
  calc
    _ = ∑ s : ZMod D, ∑ t : ZMod D,
        (root D)⁻¹ * (root D)⁻¹ *
          (ZMod.stdAddChar ((u : ZMod (2*D)) * liftSq r) * ZMod.stdAddChar (r*s) *
           ZMod.stdAddChar ((u : ZMod (2*D)) * liftSq s) * ZMod.stdAddChar (s*t) *
           ZMod.stdAddChar ((u : ZMod (2*D)) * liftSq t)) * f t := by
      simp only [fourier, chirp, mul_sum]
      apply sum_congr rfl
      intro s _
      apply sum_congr rfl
      intro t _
      ring
    _ = ∑ t : ZMod D, ∑ s : ZMod D, (root D)⁻¹ * (root D)⁻¹ *
        (ZMod.stdAddChar ((u : ZMod (2*D)) * liftSq (s + (u : ZMod D) * (r+t))) *
          ZMod.stdAddChar (-(u : ZMod D) * r * t)) * f t := by
      simp_rw [square_completion hD u hu]
      exact sum_comm
    _ = _ := by
      simp only [fourier, mul_sum]
      apply sum_congr rfl
      intro t _
      have hsum :
          (∑ s : ZMod D, ZMod.stdAddChar ((u : ZMod (2*D)) * liftSq (s + (u : ZMod D) * (r+t)))) =
            ∑ s : ZMod D, ZMod.stdAddChar ((u : ZMod (2*D)) * liftSq s) :=
        Equiv.sum_comp (Equiv.addRight ((u : ZMod D) * (r+t)))
          (fun x : ZMod D => ZMod.stdAddChar ((u : ZMod (2*D)) * liftSq x))
      calc
        _ = ((root D)⁻¹ * (root D)⁻¹) *
            ((∑ s : ZMod D, ZMod.stdAddChar ((u : ZMod (2*D)) * liftSq (s + (u : ZMod D) * (r+t)))) *
              (ZMod.stdAddChar (-(u : ZMod D) * r * t) * f t)) := by
          rw [sum_mul, mul_sum]
          apply sum_congr rfl
          intro s _
          ring
        _ = _ := by rw [hsum, ← mul_sum]; ring

lemma fourier_dilate (u : ZMod D) (hu : u * u = 1) (f : ZMod D → ℂ) (x : ZMod D) :
    fourier (fun y => fourier f (-u * y)) x = f (u * x) := by
  let e : ZMod D ≃ ZMod D := ⟨fun y => -u*y, fun y => -u*y,
    fun y => by dsimp; rw [← mul_assoc, neg_mul_neg, hu, one_mul],
    fun y => by dsimp; rw [← mul_assoc, neg_mul_neg, hu, one_mul]⟩
  have he (y : ZMod D) : e (e y) = y := e.left_inv _
  unfold fourier at ⊢
  rw [← e.sum_comp]
  change (root D)⁻¹ * (∑ y : ZMod D, ZMod.stdAddChar (x * (-u * y)) * fourier f (e (e y))) = _
  simp_rw [he, show ∀ y : ZMod D, x * (-u * y) = (-u*x)*y from fun y => by ring]
  change fourier (fourier f) (-u*x) = _
  rw [fourier_twice, neg_mul, neg_neg]

end
end
end OMA.FordDisproof

namespace OMA.FordDisproof

open Complex Finset Real ModularGroup
open scoped Classical UpperHalfPlane MatrixGroups
noncomputable section

lemma eta_translate (z : ℂ) (u : ℤ) :
    ModularForm.eta (z + u) =
      Complex.exp (Real.pi * Complex.I * u / 12) * ModularForm.eta z := by
  unfold ModularForm.eta
  have hq : Function.Periodic.qParam 24 (z + u) =
      Complex.exp (Real.pi * Complex.I * u / 12) * Function.Periodic.qParam 24 z := by
    simp only [Function.Periodic.qParam, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hprod (n : ℕ) : ModularForm.eta_q n (z + u) = ModularForm.eta_q n z := by
    simp only [ModularForm.eta_q_eq_cexp]
    rw [mul_add, Complex.exp_add]
    have hper := Complex.exp_int_mul_two_pi_mul_I (u * (n + 1 : ℤ))
    push_cast at hper
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) + 1) * (u : ℂ) =
      ((u : ℂ) * ((n : ℂ) + 1)) * (2 * Real.pi * Complex.I) by ring, hper, mul_one]
  simp_rw [hprod, hq, mul_assoc]

lemma csqrt_I_mul {z : ℂ} (hz : 0 < z.re) :
    Complex.sqrt (Complex.I*z) = Complex.sqrt Complex.I * Complex.sqrt z := by
  have hn : z ≠ 0 := by rintro rfl; simp at hz
  have harg := (abs_le.mp ((Complex.abs_arg_le_pi_div_two_iff).2 hz.le))
  have hlog := Complex.log_mul Complex.I_ne_zero hn
    (show Complex.I.arg + z.arg ∈ Set.Ioc (-Real.pi) Real.pi by
      rw [Complex.arg_I]; constructor <;> linarith [Real.pi_pos, harg.1, harg.2])
  rw [sqrt_eq_exp (mul_ne_zero Complex.I_ne_zero hn), sqrt_eq_exp Complex.I_ne_zero,
    sqrt_eq_exp hn, hlog, add_div, Complex.exp_add]

lemma eta_invert {z : ℂ} (hz : 0 < z.im) :
    ModularForm.eta (-1 / z) = (-Complex.I * z) ^ (1 / 2 : ℂ) * ModularForm.eta z := by
  have h := ModularForm.eta_comp_eq_csqrt_I_inv (show z ∈ UpperHalfPlane.upperHalfPlaneSet from hz)
  change ModularForm.eta (-1 / z) =
    (Complex.sqrt Complex.I)⁻¹ * (Complex.sqrt z * ModularForm.eta z) at h
  have he : Complex.I * (-Complex.I * z) = z := by
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  have hh : 0 < (-Complex.I * z).re := by simpa [neg_mul, Complex.I_mul_re] using hz
  have hs : Complex.sqrt z = Complex.sqrt Complex.I * Complex.sqrt (-Complex.I * z) := by
    calc
      _ = Complex.sqrt (Complex.I * (-Complex.I * z)) := congrArg Complex.sqrt he.symm
      _ = _ := csqrt_I_mul hh
  have hn : Complex.sqrt Complex.I ≠ 0 := by simp [Complex.sqrt, Complex.I_ne_zero]
  rw [h, hs, mul_assoc, inv_mul_cancel_left₀ hn]
  simp only [Complex.sqrt, one_div]

def etaPhase (u : ℤ) : ℂ := Complex.exp (-(Real.pi * Complex.I * u / 12))

lemma etaPhase_norm (u : ℤ) : ‖etaPhase u‖ = 1 := by
  rw [etaPhase, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im, Complex.div_re]

lemma etaPhase_neg (u : ℤ) : etaPhase u * etaPhase (-u) = 1 := by
  simp only [etaPhase, ← Complex.exp_add, Int.cast_neg]
  rw [show -(Real.pi * Complex.I * (u : ℂ) / 12) + -(Real.pi * Complex.I * -(u : ℂ) / 12) = 0 by ring,
    Complex.exp_zero]

def character (D : ℕ) [NeZero D] (z : ℍ) (r : ZMod D) : ℂ :=
  packet D r z / ModularForm.eta z

lemma character_S {D : ℕ} [NeZero D] (z : ℍ) :
    character D (S • z) = fourier (character D z) := by
  funext r
  have hnon : ((-Complex.I * (z : ℂ)) ^ (1/2:ℂ)) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero (by simp) z.ne_zero))
  have heta : ModularForm.eta z ≠ 0 := ModularForm.eta_ne_zero z.2
  have hsum : (∑ x : ZMod D, ZMod.stdAddChar (r*x) * (packet D x z / ModularForm.eta z)) =
      (∑ x : ZMod D, ZMod.stdAddChar (r*x) * packet D x z) / ModularForm.eta z := by
    rw [Finset.sum_div]
    apply sum_congr rfl
    intro x _
    rw [mul_div_assoc]
  simp only [character, coe_S, packet_S r z.im_pos, eta_invert z.im_pos, fourier, root]
  rw [hsum]
  have hn' : (-(Complex.I * (z : ℂ))) ^ (1/2 : ℂ) ≠ 0 := by simpa only [neg_mul] using hnon
  field_simp [hnon, hn', heta, show (Real.sqrt (D : ℝ) : ℂ) ≠ 0 from root_ne] <;> ring

lemma packet_translate {D : ℕ} [NeZero D] (hD : Even D) (u : ℤ)
    (z : ℍ) (r : ZMod D) :
    packet D r ((z : ℂ) + u) =
      ZMod.stdAddChar ((u : ZMod (2*D)) * liftSq r) * packet D r z := by
  letI : NeZero (2 * D) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne D)⟩
  have hz : 0 < ((z : ℂ) + u).im := by simpa [Complex.add_im] using z.im_pos
  apply (packet_hasSum r hz).unique
  apply ((packet_hasSum r z.im_pos).mul_left _).congr_fun
  intro l
  let n : ℤ := (D : ℤ) * l + r.val
  have hn : (n : ZMod D) = r := by simp [n, Int.cast_add, Int.cast_mul]
  change kernel D ((z : ℂ) + u) n = _ * kernel D z n
  symm
  rw [← hn, liftSq_cast hD n, ← Int.cast_pow, ← Int.cast_mul, ZMod.stdAddChar_coe,
    kernel, kernel, ← Complex.exp_add]
  congr 1
  push_cast
  have hD' : (D : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne D
  field_simp [hD'] <;> ring

lemma character_T {D : ℕ} [NeZero D] (hD : Even D) (u : ℤ) (z : ℍ) :
    character D (T ^ u • z) =
      fun r => etaPhase u * chirp u (character D z) r := by
  funext r
  simp only [character, coe_T_pow, packet_translate hD, eta_translate, chirp, etaPhase]
  simp only [Complex.exp_neg, div_eq_mul_inv, mul_inv]
  ring

lemma packet_even {D : ℕ} [NeZero D] (z : ℍ) (r : ZMod D) :
    packet D (-r) z = packet D r z := by
  apply (class_hasSum (-r) z.im_pos).unique
  apply (((Equiv.neg ℤ).hasSum_iff).mpr (class_hasSum r z.im_pos)).congr_fun
  intro n
  simp only [Function.comp_apply, Equiv.neg_apply, Int.cast_neg]
  simp only [neg_eq_iff_eq_neg, kernel, Int.cast_neg, neg_sq]

lemma character_even {D : ℕ} [NeZero D] (z : ℍ) (r : ZMod D) :
    character D z (-r) = character D z r := by rw [character, character, packet_even]

lemma fourier_scale_fun {D : ℕ} [NeZero D] (a : ℂ) (f : ZMod D → ℂ) :
    fourier (fun y => a * f y) = fun x => a * fourier f x := funext (fourier_scale a f)

lemma chirp_scale_fun {D : ℕ} [NeZero D] (u : ℤ) (a : ℂ) (f : ZMod D → ℂ) :
    chirp u (fun y => a * f y) = fun x => a * chirp u f x := funext (chirp_scale u a f)

lemma word_permutates {D : ℕ} [NeZero D] (hD : Even D) (u : ℤ)
    (hu : (u : ZMod (2*D)) ^ 2 = 1) (hu' : (u : ZMod D) * (u : ZMod D) = 1)
    (z : ℍ) :
    ∃ a : ℂ, character D ((S * T ^ u * S * T ^ u * S * T ^ u) • z) =
      fun r => a * character D z ((u : ZMod D) * r) := by
  let c := (root D)⁻¹ * ∑ s : ZMod D, ZMod.stdAddChar ((u : ZMod (2*D)) * liftSq s)
  refine ⟨etaPhase u ^ 3 * c, ?_⟩
  simp only [mul_smul, character_S, character_T hD, fourier_scale_fun, chirp_scale_fun,
    chirp_fourier_word hD u hu]
  funext r
  rw [fourier_dilate _ hu']
  change _ = (etaPhase u ^ 3 * c) * _
  ring

def vectorSq {D : ℕ} [NeZero D] (f : ZMod D → ℂ) : ℝ := ∑ r : ZMod D, ‖f r‖ ^ 2

lemma word_vectorSq {D : ℕ} [NeZero D] (hD : Even D) (u : ℤ) (z : ℍ) :
    vectorSq (character D ((S * T ^ u * S * T ^ u * S * T ^ u) • z)) =
      vectorSq (character D z) := by
  simp only [mul_smul, character_S, character_T hD, vectorSq, sqNorm_fourier,
    norm_mul, etaPhase_norm, one_mul, chirp_norm]

end
end OMA.FordDisproof

namespace OMA.FordDisproof

open Complex Finset Real Filter Set
open scoped Classical Topology UpperHalfPlane MatrixGroups
noncomputable section

def energyL (r : ℝ) (m : ℤ × ℤ) : ℝ :=
  ((m.1 : ℝ) + r * m.2) ^ 2 / (4 * r)

def energyR (r : ℝ) (m : ℤ × ℤ) : ℝ :=
  ((m.1 : ℝ) - r * m.2) ^ 2 / (4 * r)

def wave (h : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * h * z)

def latticeTerm (r : ℝ) (z w : ℂ) (m : ℤ × ℤ) : ℂ :=
  wave (energyL r m) z * wave (energyR r m) w

def lattice (r : ℝ) (z w : ℂ) : ℂ :=
  ∑' m : ℤ × ℤ, latticeTerm r z w m

def boson (r : ℝ) (z w : ℂ) : ℂ :=
  lattice r z w / (ModularForm.eta z * ModularForm.eta w)

lemma wave_add (h k : ℝ) (z : ℂ) : wave (h + k) z = wave h z * wave k z := by
  rw [wave, wave, wave, ← Complex.exp_add]
  push_cast
  congr 1
  ring

lemma wave_norm (h : ℝ) (z : ℂ) : ‖wave h z‖ = Real.exp (-(2 * Real.pi * h * z.im)) := by
  rw [wave, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im] <;> ring

lemma energyL_nonneg {r : ℝ} (hr : 0 < r) (m : ℤ × ℤ) : 0 ≤ energyL r m := by
  unfold energyL
  positivity

lemma energyR_nonneg {r : ℝ} (hr : 0 < r) (m : ℤ × ℤ) : 0 ≤ energyR r m := by
  unfold energyR
  positivity

lemma energy_total {r : ℝ} (hr : 0 < r) (m : ℤ × ℤ) :
    energyL r m + energyR r m = ((m.1 : ℝ) ^ 2 / r + r * (m.2 : ℝ) ^ 2) / 2 := by
  unfold energyL energyR
  field_simp [hr.ne'] <;> ring

lemma lattice_estimate {r A B : ℝ} (hA : 0 < A) (hrA : A ≤ r) (hrB : r ≤ B)
    {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) (m : ℤ × ℤ) :
    ‖latticeTerm r z w m‖ ≤
      Real.exp (-(Real.pi * min z.im w.im * min A B⁻¹) *
        ((m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2)) := by
  have hr : 0 < r := hA.trans_le hrA
  have hB : 0 < B := hr.trans_le hrB
  have hm : 0 ≤ min z.im w.im := (lt_min hz hw).le
  rw [latticeTerm, norm_mul, wave_norm, wave_norm, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have eL := mul_le_mul_of_nonneg_left (min_le_left z.im w.im) (energyL_nonneg hr m)
  have eR := mul_le_mul_of_nonneg_left (min_le_right z.im w.im) (energyR_nonneg hr m)
  have hsum : min z.im w.im * (energyL r m + energyR r m) ≤
      energyL r m * z.im + energyR r m * w.im := by nlinarith only [eL, eR]
  have h1 : min A B⁻¹ ≤ r⁻¹ :=
    (min_le_right _ _).trans (inv_le_inv₀ hB hr |>.mpr hrB)
  have h2 : min A B⁻¹ ≤ r := (min_le_left _ _).trans hrA
  have hE := add_le_add (mul_le_mul_of_nonneg_right h1 (sq_nonneg (m.1 : ℝ)))
      (mul_le_mul_of_nonneg_right h2 (sq_nonneg (m.2 : ℝ)))
  have h := mul_le_mul_of_nonneg_left hE hm
  rw [energy_total hr] at hsum
  have hh : min z.im w.im * min A B⁻¹ * ((m.1 : ℝ)^2 + (m.2 : ℝ)^2) ≤
      2 * (energyL r m * z.im + energyR r m * w.im) := by
    simp only [div_eq_mul_inv] at hsum
    nlinarith only [h, hsum]
  nlinarith only [mul_le_mul_of_nonneg_left hh Real.pi_pos.le]

lemma summable_gaussian {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℤ => Real.exp (-c * (n : ℝ) ^ 2)) := by
  have hnat : Summable (fun n : ℕ => Real.exp (-c * (n : ℝ) ^ 2)) :=
    Real.summable_exp_nat_mul_of_ge (neg_neg_of_pos hc) fun n => by
      have hn : n ≤ n ^ 2 := Nat.le_self_pow (by decide) n
      exact_mod_cast hn
  apply summable_int_iff_summable_nat_and_neg.mpr
  simpa using And.intro hnat hnat

lemma summable_gaussian_pair {c : ℝ} (hc : 0 < c) :
    Summable (fun m : ℤ × ℤ => Real.exp (-c * ((m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2))) := by
  apply (summable_mul_of_summable_norm (summable_gaussian hc).norm
    (summable_gaussian hc).norm).congr
  intro m
  rw [← Real.exp_add]
  congr 1
  ring

lemma lattice_summable_norm {r : ℝ} (hr : 0 < r) {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    Summable (fun m : ℤ × ℤ => ‖latticeTerm r z w m‖) := by
  have hh : 0 < Real.pi * min z.im w.im * min r r⁻¹ :=
    mul_pos (mul_pos Real.pi_pos (lt_min hz hw)) (lt_min hr (inv_pos.mpr hr))
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (lattice_estimate hr le_rfl le_rfl hz hw)
    (summable_gaussian_pair hh)

lemma wave_continuous (z : ℂ) : Continuous (fun h : ℝ => wave h z) := by
  unfold wave
  fun_prop

lemma lattice_continuousOn {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    ContinuousOn (fun r : ℝ => lattice r z w) (Ioi 0) := by
  intro r hr
  have hp : 0 < r := hr
  let A := r / 2
  let B := 2 * r
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hAB : Icc A B ∈ 𝓝 r :=
    Icc_mem_nhds (by dsimp [A]; linarith) (by dsimp [B]; linarith)
  have hcont : ContinuousOn (fun s : ℝ => lattice s z w) (Icc A B) := by
    have hh : 0 < Real.pi * min z.im w.im * min A B⁻¹ :=
      mul_pos (mul_pos Real.pi_pos (lt_min hz hw)) (lt_min hA (inv_pos.mpr hB))
    refine continuousOn_tsum (fun m s hs => ?_) (summable_gaussian_pair hh)
      (fun m s hs => lattice_estimate hA hs.1 hs.2 hz hw m)
    have hs0 : 4 * s ≠ 0 := mul_ne_zero (by norm_num) (hA.trans_le hs.1).ne'
    have hL : ContinuousAt (fun u : ℝ => energyL u m) s := by
      unfold energyL
      fun_prop (disch := exact hs0)
    have hR : ContinuousAt (fun u : ℝ => energyR u m) s := by
      unfold energyR
      fun_prop (disch := exact hs0)
    exact (((wave_continuous z).continuousAt.comp hL).mul
      ((wave_continuous w).continuousAt.comp hR)).continuousWithinAt
  exact ((hcont r (mem_of_mem_nhds hAB)).continuousAt hAB).continuousWithinAt

lemma boson_continuousOn {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    ContinuousOn (fun r : ℝ => boson r z w) (Ioi 0) := by
  simp only [boson, div_eq_mul_inv]
  exact (lattice_continuousOn hz hw).mul continuousOn_const

end
end OMA.FordDisproof

namespace OMA.FordDisproof

open Complex Finset Real ModularGroup Matrix.SpecialLinearGroup
open scoped Classical UpperHalfPlane MatrixGroups
noncomputable section

def twist (p q : ℕ) : ℤ := 1 - 2 * (p : ℤ) * (p : ℤ).gcdA q

lemma bezout_pq {p q : ℕ} (h : Nat.Coprime p q) :
    (p : ℤ) * (p : ℤ).gcdA q + (q : ℤ) * (p : ℤ).gcdB q = 1 := by
  have hh := (Int.gcd_eq_gcd_ab (p : ℤ) (q : ℤ)).symm
  simpa [Int.gcd_natCast_natCast, show Nat.gcd p q = 1 from h] using hh

lemma twist_plus {p q : ℕ} (h : Nat.Coprime p q) :
    twist p q + 1 = 2 * (q : ℤ) * (p : ℤ).gcdB q := by
  unfold twist
  linear_combination -2 * bezout_pq h

lemma twist_dvd {p q : ℕ} (h : Nat.Coprime p q) :
    (2 * (2*p*q : ℕ) : ℕ) ∣ (twist p q ^ 2 - 1).natAbs := by
  change ((2 * (2*p*q) : ℕ) : ℤ).natAbs ∣ (twist p q ^ 2 - 1).natAbs
  apply Int.natAbs_dvd_natAbs.mpr
  use -((p : ℤ).gcdA q * (p : ℤ).gcdB q)
  push_cast
  have hplus := twist_plus h
  have hminus : twist p q - 1 = -2 * (p : ℤ) * (p : ℤ).gcdA q := by unfold twist; ring
  linear_combination (twist p q - 1) * hplus +
    (2 * (q : ℤ) * (p : ℤ).gcdB q) * hminus

lemma twist_sq {p q : ℕ} (h : Nat.Coprime p q) :
    (twist p q : ZMod (2 * (2*p*q))) ^ 2 = 1 := by
  rw [← Int.cast_pow, ← Int.cast_one, ZMod.intCast_eq_intCast_iff_dvd_sub, dvd_sub_comm]
  apply Int.natAbs_dvd_natAbs.mp
  exact twist_dvd h

lemma twist_sq' {p q : ℕ} (h : Nat.Coprime p q) :
    (twist p q : ZMod (2*p*q)) * (twist p q : ZMod (2*p*q)) = 1 := by
  rw [← pow_two, ← Int.cast_pow, ← Int.cast_one, ZMod.intCast_eq_intCast_iff_dvd_sub, dvd_sub_comm]
  apply Int.natAbs_dvd_natAbs.mp
  exact (dvd_mul_left (2*p*q) 2).trans (twist_dvd h)

def latticeIndices (p q : ℕ) (v : ℤ × ℤ) : ℤ × ℤ :=
  ((q : ℤ) * v.1 + (p : ℤ) * v.2, (q : ℤ) * v.1 - (p : ℤ) * v.2)

lemma index_injective {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    Function.Injective (latticeIndices p q) := by
  intro v w he
  have hL := congrArg Prod.fst he
  have hR := congrArg Prod.snd he
  simp only [latticeIndices] at hL hR
  have h1 : (q : ℤ) * v.1 = q * w.1 := by linarith only [hL, hR]
  have h2 : (p : ℤ) * v.2 = p * w.2 := by linarith only [hL, hR]
  exact Prod.ext (mul_left_cancel₀ (by exact_mod_cast hq.ne') h1)
    (mul_left_cancel₀ (by exact_mod_cast hp.ne') h2)

lemma index_range {p q : ℕ} (h : Nat.Coprime p q) (v : ℤ × ℤ) :
    v ∈ Set.range (latticeIndices p q) ↔
      (v.2 : ZMod (2*p*q)) = (twist p q : ZMod (2*p*q)) * (v.1 : ZMod (2*p*q)) := by
  rw [← Int.cast_mul, ZMod.intCast_eq_intCast_iff_dvd_sub, dvd_sub_comm]
  have hB := bezout_pq h
  constructor
  · rintro ⟨w, rfl⟩
    use (p : ℤ).gcdA q * w.1 - (p : ℤ).gcdB q * w.2
    simp only [latticeIndices, twist, Nat.cast_mul, Nat.cast_ofNat]
    linear_combination 2 * (p : ℤ) * w.2 * hB
  · rintro ⟨k, hk⟩
    use ((p : ℤ).gcdB q * v.1 + p * k, (p : ℤ).gcdA q * v.1 - q * k)
    apply Prod.ext
    · simp only [latticeIndices]
      linear_combination v.1 * hB
    · simp only [latticeIndices]
      simp only [twist, Nat.cast_mul, Nat.cast_ofNat] at hk
      linear_combination v.1 * hB - hk

lemma latticeTerm_rational {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (z w : ℂ) (v : ℤ × ℤ) :
    latticeTerm ((p : ℝ) / q) z w v =
      kernel (2*p*q) z (latticeIndices p q v).1 * kernel (2*p*q) w (latticeIndices p q v).2 := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  simp only [latticeTerm, kernel, latticeIndices, wave, energyL, energyR]
  push_cast
  congr 1 <;> congr 1 <;> field_simp <;> ring

lemma prod_hasSum {ι κ : Type*} {f : ι → ℂ} {g : κ → ℂ} {a b : ℂ}
    (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun v : ι × κ => f v.1 * g v.2) (a * b) :=
  hf.mul hg (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)

lemma rational_packet {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (h : Nat.Coprime p q)
    (z w : ℍ) :
    boson ((p : ℝ) / q) z w =
      let D := 2*p*q
      letI : NeZero D := ⟨by dsimp [D]; positivity⟩
      pairing (twist p q : ZMod D) (character D z) (character D w) := by
  dsimp only
  let D := 2*p*q
  letI : NeZero D := ⟨by dsimp [D]; positivity⟩
  let u : ZMod D := twist p q
  let f (v : ℤ × ℤ) :=
    if (v.2 : ZMod D) = u * (v.1 : ZMod D) then kernel D z v.1 * kernel D w v.2 else 0
  have hf : HasSum f (∑ r : ZMod D, packet D r z * packet D (u*r) w) := by
    let fpart (r : ZMod D) (v : ℤ × ℤ) :=
      (if (v.1 : ZMod D) = r then kernel D z v.1 else 0) *
        (if (v.2 : ZMod D) = u*r then kernel D w v.2 else 0)
    apply (hasSum_sum (s := univ) (fun r _ =>
      prod_hasSum (class_hasSum r z.im_pos) (class_hasSum (u*r) w.im_pos))).congr_fun
    intro v
    symm
    change (∑ r : ZMod D, fpart r v) = f v
    rw [sum_eq_single (v.1 : ZMod D)]
    · by_cases hv : (v.2 : ZMod D) = u * (v.1 : ZMod D) <;> simp [fpart, f, hv]
    · intro r _ hr
      simp [fpart, Ne.symm hr]
    · simp
  have hL : HasSum (latticeTerm ((p : ℝ) / q) z w)
      (∑ r : ZMod D, packet D r z * packet D (u*r) w) := by
    apply (((index_injective hp hq).hasSum_iff (f := f) (fun v hv => by
      have hh := mt (index_range h v).mpr hv
      simp [f, u, D, hh])).mpr hf).congr_fun
    intro v
    have hv := (index_range h (latticeIndices p q v)).mp ⟨v, rfl⟩
    simpa [f, u, D, hv] using latticeTerm_rational hp hq (z : ℂ) (w : ℂ) v
  change boson ((p : ℝ) / q) z w = pairing u (character D z) (character D w)
  rw [boson, lattice, hL.tsum_eq, pairing]
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro x _
  simp only [character]
  rw [mul_div_mul_comm]

lemma liftSq_mul {D : ℕ} [NeZero D] (hD : Even D) (u : ℤ) (x : ZMod D) :
    liftSq ((u : ZMod D) * x) = (u : ZMod (2*D)) ^ 2 * liftSq x := by
  obtain ⟨x, rfl⟩ := ZMod.intCast_surjective x
  rw [← Int.cast_mul, liftSq_cast hD, Int.cast_mul, mul_pow, liftSq_cast hD]

lemma pairing_chirp {D : ℕ} [NeZero D] (hD : Even D) (u k : ℤ)
    (hu : (u : ZMod (2*D)) ^ 2 = 1) (f g : ZMod D → ℂ) :
    pairing (u : ZMod D) (chirp k f) (chirp (-k) g) = pairing (u : ZMod D) f g := by
  apply sum_congr rfl
  intro x _
  have he := liftSq_mul hD u x
  rw [hu, one_mul] at he
  simp only [chirp, he, Int.cast_neg, neg_mul]
  rw [mul_mul_mul_comm, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, one_mul]

lemma boson_rational_invariant {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (h : Nat.Coprime p q)
    (g : SL(2, ℤ)) (z w : ℍ) :
    boson ((p : ℝ) / q) (g • z : ℍ) (reflect (g • reflect w)) = boson ((p : ℝ) / q) z w := by
  let D := 2*p*q
  letI : NeZero D := ⟨by dsimp [D]; positivity⟩
  let u : ℤ := twist p q
  have hD : Even D := ⟨p*q, by dsimp [D]; ring⟩
  let P : Subgroup SL(2, ℤ) :=
    { carrier := {g | ∀ z w : ℍ, boson ((p : ℝ) / q) (g • z : ℍ) (reflect (g • reflect w)) =
        boson ((p : ℝ) / q) z w}
      one_mem' := by simp [reflect_twice]
      mul_mem' := by
        intro x y hx hy z w
        change ∀ z w : ℍ, _ at hx hy
        simp only [mul_smul]
        have hx' := hx (y • z) (reflect (y • reflect w))
        rw [reflect_twice] at hx'
        exact hx'.trans (hy z w)
      inv_mem' := by
        intro x hx z w
        change ∀ z w : ℍ, _ at hx
        have hx' := hx (x⁻¹ • z) (reflect (x⁻¹ • reflect w))
        rw [reflect_twice, ← mul_smul, ← mul_smul, mul_inv_cancel, one_smul, one_smul,
          reflect_twice] at hx'
        exact hx'.symm }
  have hP : (⊤ : Subgroup SL(2, ℤ)) ≤ P := by
    intro x _
    refine subgroup_of_ST P ?_ ?_ x
    · intro z w
      rw [reflect_S, rational_packet hp hq h, rational_packet hp hq h]
      change pairing (u : ZMod D) (character D (S • z)) (character D (S • w)) = _
      rw [character_S, character_S, pairing_fourier (D := D) (twist_sq' h)]
      unfold pairing
      apply sum_congr rfl
      intro t _
      rw [character_even]
    · intro z w
      rw [reflect_T, rational_packet hp hq h, rational_packet hp hq h]
      change pairing (u : ZMod D) (character D (T • z)) (character D (T⁻¹ • w)) = _
      have hT := character_T (D := D) hD 1 z
      rw [zpow_one] at hT
      have hTm := character_T (D := D) hD (-1) w
      rw [zpow_neg_one] at hTm
      rw [hT, hTm]
      calc
        _ = pairing (u : ZMod D) (chirp 1 (character D z)) (chirp (-1) (character D w)) := by
          apply sum_congr rfl
          intro x _
          change (etaPhase 1 * chirp 1 (character D z) x) *
            (etaPhase (-1) * chirp (-1) (character D w) ((u : ZMod D) * x)) =
            chirp 1 (character D z) x * chirp (-1) (character D w) ((u : ZMod D) * x)
          rw [mul_mul_mul_comm, etaPhase_neg, one_mul]
        _ = _ := pairing_chirp hD u 1 (twist_sq h) _ _
  exact (hP (Subgroup.mem_top g)) z w

lemma packet_at_I {D : ℕ} [NeZero D] (r : ZMod D) :
    ∃ x : ℝ, packet D r topPoint = x ∧
      Real.exp (-Real.pi * (r.val : ℝ) ^ 2 / D) ≤ x := by
  let f (l : ℤ) := Real.exp (-Real.pi * ((D : ℝ) * l + r.val) ^ 2 / D)
  have he (l : ℤ) : kernel D topPoint (D * l + r.val) = (f l : ℂ) := by
    simp only [kernel, f, Complex.ofReal_exp]
    change Complex.exp (_ * Complex.I / _) = _
    congr 1
    push_cast
    rw [show (Real.pi : ℂ) * Complex.I * ((D : ℂ) * l + r.val) ^ 2 * Complex.I =
      (Complex.I * Complex.I) * ((Real.pi : ℂ) * ((D : ℂ) * l + r.val) ^ 2) by ring,
      Complex.I_mul_I]
    ring
  have hf : HasSum (fun l : ℤ => (f l : ℂ)) (packet D r topPoint) :=
    (packet_hasSum r topPoint.im_pos).congr_fun (fun l => (he l).symm)
  have hs : Summable f := Complex.summable_ofReal.mp hf.summable
  refine ⟨∑' l : ℤ, f l, ?_, ?_⟩
  · rw [Complex.ofReal_tsum, hf.tsum_eq]
  · simpa [f] using hs.le_tsum (0 : ℤ) (fun l _ => Real.exp_nonneg _)

def diagonalPacket (D : ℕ) [NeZero D] : ℝ :=
  ∑ r : ZMod D, (packet D r topPoint).re ^ 2

lemma diagonalPacket_bound {D : ℕ} [NeZero D] {N : ℕ} (hN : N ^ 2 ≤ D) :
    (N : ℝ) * Real.exp (-Real.pi) ^ 2 ≤ diagonalPacket D := by
  have hND : N ≤ D := (Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) N).trans hN
  let s : Finset (ZMod D) :=
    (range N).image (fun n : ℕ => (n : ZMod D))
  have hs : s.card = N := by
    rw [card_image_of_injOn, card_range]
    intro a ha b hb e
    have hval (x : ℕ) (hx : x ∈ range N) : (x : ZMod D).val = x := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt ((mem_range.mp hx).trans_le hND)]
    exact (hval a ha).symm.trans ((congrArg ZMod.val e).trans (hval b hb))
  have hx (x : ZMod D) (h : x ∈ s) : Real.exp (-Real.pi) ≤ (packet D x topPoint).re := by
    obtain ⟨n, hn, rfl⟩ := mem_image.mp h
    obtain ⟨a, ha, hb⟩ := packet_at_I (n : ZMod D)
    rw [ha, Complex.ofReal_re]
    apply le_trans _ hb
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt ((mem_range.mp hn).trans_le hND)]
    apply Real.exp_le_exp.mpr
    have hh : (n : ℝ)^2 ≤ (D : ℝ) := by
      exact_mod_cast (pow_le_pow_left' (mem_range.mp hn).le 2 |>.trans hN)
    apply (le_div_iff₀ (by exact_mod_cast NeZero.pos D)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hh Real.pi_pos.le]
  calc
    _ = ∑ _x ∈ s, Real.exp (-Real.pi) ^ 2 := by simp [hs]
    _ ≤ ∑ x ∈ s, (packet D x topPoint).re ^ 2 :=
      sum_le_sum fun x h => pow_le_pow_left₀ (Real.exp_pos _).le (hx x h) 2
    _ ≤ diagonalPacket D := sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun _ _ _ => sq_nonneg _)

end
end OMA.FordDisproof

namespace OMA.FordDisproof

def partitionNumber (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

lemma partitionNumber_zero : partitionNumber 0 = 1 := by decide

section
open Nat Finset Filter PowerSeries Complex
open scoped PowerSeries.WithPiTopology Topology
namespace FordPartition

noncomputable def geoPart (j : ℕ) : ℕ⟦X⟧ :=
  PowerSeries.mk fun n ↦ if j + 1 ∣ n then 1 else 0

noncomputable def row (k : ℕ) : ℕ⟦X⟧ := ∏ j ∈ range k, geoPart j

@[simp] theorem coeff_geoPart (j n : ℕ) :
    (geoPart j).coeff n = if j + 1 ∣ n then 1 else 0 := PowerSeries.coeff_mk _ _

theorem geoPart_eq (j : ℕ) : geoPart j = ∑' l : ℕ, (X : ℕ⟦X⟧) ^ ((j + 1) * l) := by
  have h0 : constantCoeff ((X : ℕ⟦X⟧) ^ (j + 1)) = 0 := by simp
  have hs : Summable fun l : ℕ ↦ (X : ℕ⟦X⟧) ^ ((j + 1) * l) := by
    simpa [pow_mul] using PowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero h0
  ext n
  rw [coeff_geoPart, hs.map_tsum _ (PowerSeries.WithPiTopology.continuous_coeff ℕ n)]
  simp only [coeff_X_pow]
  split_ifs with hd
  · obtain ⟨a, rfl⟩ := hd
    simp
  · have hna (a : ℕ) : n ≠ (j + 1) * a := fun hh ↦ hd ⟨a, hh⟩
    simp only [if_neg (hna _), tsum_zero]

theorem coeff_row_eventually (n : ℕ) : ∀ᶠ k : ℕ in atTop, (row k).coeff n = partitionNumber n := by
  let g := Nat.Partition.genFun (R := ℕ) (fun _ _ ↦ 1)
  have h : HasProd geoPart g := by
    apply (Nat.Partition.hasProd_genFun (R := ℕ) (fun _ _ ↦ 1)).congr_fun
    intro j
    rw [geoPart_eq]
    have hs : Summable fun l : ℕ ↦ (X : ℕ⟦X⟧) ^ ((j + 1) * (l + 1)) := by
      simpa only [PowerSeries.smul_eq_C_mul, map_one, one_mul] using Nat.Partition.summable_genFun_term (R := ℕ) (fun _ _ ↦ 1) j
    simpa only [Nat.mul_zero, pow_zero, PowerSeries.smul_eq_C_mul, map_one, one_mul] using tsum_eq_zero_add' (f := fun l : ℕ ↦ (X : ℕ⟦X⟧) ^ ((j + 1) * l)) hs
  have hc := (PowerSeries.WithPiTopology.continuous_coeff ℕ n).continuousAt.tendsto.comp h.tendsto_prod_nat
  have hgc : g.coeff n = partitionNumber n := by simp [g, Nat.Partition.coeff_genFun, Finsupp.prod, partitionNumber]
  simpa [row, Function.comp_def, hgc, nhds_discrete, tendsto_pure] using hc

noncomputable def term (f : ℕ⟦X⟧) (z : ℂ) (n : ℕ) := (f.coeff n : ℂ) * z ^ n

structure Evaluates (f : ℕ⟦X⟧) (z y : ℂ) : Prop where
  absolute : Summable fun n ↦ ‖term f z n‖
  value : HasSum (term f z) y

theorem term_mul (f g : ℕ⟦X⟧) (z : ℂ) (n : ℕ) :
    term (f * g) z n = ∑ ij ∈ antidiagonal n, term f z ij.1 * term g z ij.2 := by
  simp only [term, PowerSeries.coeff_mul, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]
  refine sum_congr rfl fun ij hij ↦ ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hij, pow_add]
  ring

theorem Evaluates.mul {f g : ℕ⟦X⟧} {z y y' : ℂ} (h : Evaluates f z y) (h' : Evaluates g z y') :
    Evaluates (f * g) z (y * y') := by
  refine ⟨?_, ?_⟩
  · simpa only [term_mul] using summable_norm_sum_mul_antidiagonal_of_summable_norm h.absolute h'.absolute
  · rw [← h.value.tsum_eq, ← h'.value.tsum_eq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h.absolute h'.absolute]
    change HasSum (fun n ↦ term (f*g) z n) _
    simpa only [term_mul] using (summable_sum_mul_antidiagonal_of_summable_norm' h.absolute h.value.summable h'.absolute h'.value.summable).hasSum

theorem eval_one (z : ℂ) : Evaluates 1 z 1 := by
  have he (n : ℕ) : term 1 z n = if n = 0 then 1 else 0 := by
    by_cases hn : n = 0 <;> simp [term, PowerSeries.coeff_one, hn]
  constructor
  · exact (hasSum_single 0 (fun n hn ↦ by simp [he, hn]) (f := fun n ↦ ‖term 1 z n‖)).summable
  · have hs := hasSum_single 0 (fun n hn ↦ by simp [he, hn]) (f := term 1 z)
    simpa [he] using hs

theorem eval_geoPart {z : ℂ} (hz : ‖z‖ < 1) (j : ℕ) :
    Evaluates (geoPart j) z (1 - z ^ (j + 1))⁻¹ := by
  let embed (l : ℕ) := (j + 1) * l
  have inj : Function.Injective embed := fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left (by omega : 0 < j + 1) h
  have ht (l : ℕ) : term (geoPart j) z (embed l) = (z ^ (j + 1)) ^ l := by
    simp [embed, term, pow_mul]
  have hzero (i : ℕ) (hi : i ∉ Set.range embed) : term (geoPart j) z i = 0 := by
    have hd : ¬j + 1 ∣ i := fun ⟨l, hl⟩ ↦ hi ⟨l, hl.symm⟩
    simp [term, hd]
  have hzpow : ‖z ^ (j + 1)‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz (by omega)
  constructor
  · obtain ⟨v, hv⟩ := (summable_geometric_of_lt_one (norm_nonneg _) hzpow)
    refine ⟨v, (inj.hasSum_iff (fun i hi ↦ by simp [hzero i hi])).mp ?_⟩
    simpa [Function.comp_def, ht, norm_pow] using hv
  · apply (inj.hasSum_iff hzero).mp
    simpa [Function.comp_def, ht] using hasSum_geometric_of_norm_lt_one hzpow

theorem eval_row {z : ℂ} (hz : ‖z‖ < 1) (k : ℕ) :
    Evaluates (row k) z (∏ j ∈ range k, (1 - z ^ (j + 1))⁻¹) := by
  induction k with
  | zero => simpa [row] using eval_one z
  | succ k ih => simpa [row, prod_range_succ, mul_comm] using ih.mul (eval_geoPart hz k)

noncomputable def eulerDen (z : ℂ) : ℂ := ∏' j : ℕ, (1 - z ^ (j + 1))

theorem eulerDen_ne_zero {z : ℂ} (hz : ‖z‖ < 1) : eulerDen z ≠ 0 := by
  unfold eulerDen
  simp_rw [sub_eq_add_neg]
  apply tprod_one_add_ne_zero_of_summable
  · intro j h
    have heq : z ^ (j + 1) = 1 := by linear_combination -h
    have hlt := pow_lt_one₀ (norm_nonneg _) hz (by omega : j + 1 ≠ 0)
    rw [← norm_pow, heq, norm_one] at hlt
    exact lt_irrefl _ hlt
  · simpa using (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hz)

theorem tendsto_rows {z : ℂ} (hz : ‖z‖ < 1) :
    Tendsto (fun k : ℕ ↦ ∏ j ∈ range k, (1 - z ^ (j + 1))⁻¹) atTop (𝓝 (eulerDen z)⁻¹) := by
  simpa [eulerDen] using (ModularForm.multipliable_one_sub_pow hz).hasProd.tendsto_prod_nat.inv₀ (eulerDen_ne_zero hz)

theorem real_row_term_le {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (k n : ℕ) :
    ((row k).coeff n : ℝ) * ρ ^ n ≤ ∏ j ∈ range k, (1 - ρ ^ (j + 1))⁻¹ := by
  have ho : ‖(ρ : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ] using hρ1
  have hs : HasSum (fun i : ℕ ↦ ((row k).coeff i : ℝ) * ρ ^ i) (∏ j ∈ range k, (1 - ρ ^ (j + 1))⁻¹) := by
    apply Complex.hasSum_ofReal.mp
    have hh := (eval_row ho k).value
    change HasSum (fun n ↦ ((row k).coeff n : ℂ) * (ρ : ℂ) ^ n) _ at hh
    simpa [Complex.ofReal_prod] using hh
  rw [← hs.tsum_eq]
  exact hs.summable.le_tsum n (fun _ _ ↦ by positivity)

theorem partition_hasSum {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (partitionNumber n : ℂ) * z ^ n) (eulerDen z)⁻¹ := by
  obtain ⟨ρ, hzr, hr1⟩ := exists_between hz
  have hr0 : 0 < ρ := (norm_nonneg _).trans_lt hzr
  have hrZ : ‖(ρ : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0] using hr1
  let B := ‖(eulerDen (ρ : ℂ))⁻¹‖ + 1
  have hB : ∀ᶠ k : ℕ in atTop, (∏ j ∈ range k, (1 - ρ ^ (j + 1))⁻¹) ≤ B := by
    have h := (tendsto_order.1 (tendsto_rows hrZ).norm).2 B (by dsimp [B]; linarith)
    filter_upwards [h] with k hk
    have hr : 0 ≤ ∏ j ∈ range k, (1 - ρ ^ (j + 1))⁻¹ :=
      prod_nonneg fun j _ ↦ inv_nonneg.2 (sub_nonneg.2 (pow_le_one₀ hr0.le hr1.le))
    have heq : (∏ j ∈ range k, (1 - (ρ : ℂ) ^ (j + 1))⁻¹) = ((∏ j ∈ range k, (1 - ρ ^ (j + 1))⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr] at hk
    exact hk.le
  have hbound : ∀ᶠ k in atTop, ∀ n, ‖term (row k) z n‖ ≤ B * (‖z‖ / ρ) ^ n := by
    filter_upwards [hB] with k hk n
    have hh := (real_row_term_le hr0.le hr1 k n).trans hk
    rw [term, norm_mul, Complex.norm_natCast, norm_pow, div_pow, ← mul_div_assoc]
    apply (le_div_iff₀ (pow_pos hr0 n)).2
    nlinarith only [mul_le_mul_of_nonneg_right hh (pow_nonneg (norm_nonneg z) n)]
  have hab (n : ℕ) : Tendsto (fun k ↦ term (row k) z n) atTop (𝓝 ((partitionNumber n : ℂ) * z ^ n)) :=
    tendsto_const_nhds.congr' ((coeff_row_eventually n).mono fun k hk ↦ by simp [term, hk])
  have hsum : Summable (fun n : ℕ ↦ B * (‖z‖ / ρ) ^ n) :=
    (summable_geometric_of_lt_one (div_nonneg (norm_nonneg _) hr0.le) ((div_lt_one hr0).mpr hzr)).mul_left _
  have hlt := tendsto_tsum_of_dominated_convergence hsum hab hbound
  have hlim : Tendsto (fun k ↦ ∑' n, term (row k) z n) atTop (𝓝 (eulerDen z)⁻¹) :=
    (tendsto_rows hz).congr fun k ↦ (eval_row hz k).value.tsum_eq.symm
  have hs : Summable (fun n : ℕ ↦ (partitionNumber n : ℂ) * z ^ n) := by
    apply hsum.of_norm_bounded
    intro n
    exact le_of_tendsto (hab n).norm (hbound.mono fun k hk ↦ hk n)
  exact (tendsto_nhds_unique hlt hlim) ▸ hs.hasSum

end FordPartition

end
end OMA.FordDisproof

namespace OMA.FordDisproof

open Complex Finset Real Set
open scoped Classical UpperHalfPlane MatrixGroups
noncomputable section

lemma wave_neg (h : ℝ) (z : ℂ) : wave (-h) z = (wave h z)⁻¹ := by
  rw [wave, wave, ← Complex.exp_neg]
  push_cast
  congr 1
  ring

lemma qParam_one (z : ℂ) : Function.Periodic.qParam 1 z = wave 1 z := by
  simp [Function.Periodic.qParam, wave]

lemma wave_nat (z : ℂ) (n : ℕ) : wave n z = (Function.Periodic.qParam 1 z)^n := by
  rw [qParam_one, wave, wave, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma eta_series {z : ℂ} (hz : 0 < z.im) :
    HasSum (fun n : ℕ => (partitionNumber n : ℂ) * wave ((n : ℝ) - 1/24) z)
      (ModularForm.eta z)⁻¹ := by
  have hq : ‖Function.Periodic.qParam 1 z‖ < 1 := by
    rw [qParam_one, wave_norm, Real.exp_lt_one_iff]
    have hp : 0 < 2 * Real.pi * 1 * z.im := by positivity
    exact neg_neg_of_pos hp
  have he : ModularForm.eta z =
      wave (1/24) z * FordPartition.eulerDen (Function.Periodic.qParam 1 z) := by
    unfold ModularForm.eta FordPartition.eulerDen
    congr 1
    unfold Function.Periodic.qParam wave
    congr 1
    push_cast
    ring
  rw [he, mul_inv, ← wave_neg]
  apply ((FordPartition.partition_hasSum hq).mul_left (wave (-(1/24 : ℝ)) z)).congr_fun
  intro n
  rw [sub_eq_add_neg, wave_add, wave_nat]
  ring

abbrev SpectralIndex := (ℤ × ℤ) × (ℕ × ℕ)

def frequency (r : ℝ) (v : SpectralIndex) : ℝ × ℝ :=
  (energyL r v.1 + v.2.1 - 1/24, energyR r v.1 + v.2.2 - 1/24)

def multiplicity (v : SpectralIndex) : ℝ :=
  partitionNumber v.2.1 * partitionNumber v.2.2

lemma mult_nonneg (v : SpectralIndex) : 0 ≤ multiplicity v := by
  unfold multiplicity
  positivity

def spectralTerm (r : ℝ) (z w : ℂ) (v : SpectralIndex) : ℂ :=
  (multiplicity v : ℂ) * wave (frequency r v).1 z * wave (frequency r v).2 w

lemma spectral_hasSum {r : ℝ} (hr : 0 < r) {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    HasSum (spectralTerm r z w) (boson r z w) := by
  have hL : HasSum (latticeTerm r z w) (lattice r z w) :=
    (lattice_summable_norm hr hz hw).of_norm.hasSum
  simpa only [boson, div_eq_mul_inv, mul_inv] using
    (prod_hasSum hL (prod_hasSum (eta_series hz) (eta_series hw))).congr_fun
      (fun v : SpectralIndex => by
        simp only [spectralTerm, frequency, multiplicity, latticeTerm]
        rw [show energyL r v.1 + v.2.1 - 1/24 = energyL r v.1 + (v.2.1 - 1/24) by ring,
            show energyR r v.1 + v.2.2 - 1/24 = energyR r v.1 + (v.2.2 - 1/24) by ring,
            wave_add, wave_add]
        push_cast
        ring)

def bosonCoeff (r : ℝ) (h : ℝ × ℝ) : ℝ :=
  ∑' v : {v : SpectralIndex // frequency r v = h}, multiplicity v.1

lemma coefficient_nonneg (r : ℝ) (h : ℝ × ℝ) : 0 ≤ bosonCoeff r h :=
  tsum_nonneg fun v => mult_nonneg v.1

lemma coefficient_mem {r : ℝ} {h : ℝ × ℝ} (hh : bosonCoeff r h ≠ 0) :
    ∃ v, frequency r v = h := by
  by_contra! hv
  haveI : IsEmpty {v : SpectralIndex // frequency r v = h} := ⟨fun v => hv v.1 v.2⟩
  exact hh (by simp [bosonCoeff])

lemma frequency_lower {r : ℝ} (hr : 0 < r) (v : SpectralIndex) :
    -(1/24 : ℝ) ≤ (frequency r v).1 ∧ -(1/24 : ℝ) ≤ (frequency r v).2 := by
  simp only [frequency]
  constructor <;> linarith [energyL_nonneg hr v.1, energyR_nonneg hr v.1,
    Nat.cast_nonneg (α := ℝ) v.2.1, Nat.cast_nonneg (α := ℝ) v.2.2]

lemma frequency_finite {r : ℝ} (hr : 0 < r) (R : ℝ) :
    {v : SpectralIndex | (frequency r v).1 ≤ R ∧ (frequency r v).2 ≤ R}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (R + 1/24) (max ((4*R + 1/6)*r) ((4*R + 1/6)/r)))
  have hn1 : R + 1/24 < (N : ℝ) := (le_max_left _ _).trans_lt hN
  have hn2 : (4*R + 1/6)*r < (N : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hN
  have hn3 : (4*R + 1/6)/r < (N : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hN
  let s : Set SpectralIndex :=
    (Set.Icc (-(N : ℤ)) N ×ˢ Set.Icc (-(N : ℤ)) N) ×ˢ
      (Set.Iic N ×ˢ Set.Iic N)
  have hi := Set.finite_Icc (-(N : ℤ)) (N : ℤ)
  have hj := Set.finite_Iic N
  have hs : s.Finite := (hi.prod hi).prod (hj.prod hj)
  refine hs.subset ?_
  intro v hv
  obtain ⟨hL, hR⟩ := hv
  simp only [frequency] at hL hR
  have hLn := energyL_nonneg hr v.1
  have hRn := energyR_nonneg hr v.1
  have hnL : (v.2.1 : ℝ) ≤ (N : ℝ) := by linarith only [hL, hLn, hn1]
  have hnR : (v.2.2 : ℝ) ≤ (N : ℝ) := by linarith only [hR, hRn, hn1]
  have hE : (v.1.1 : ℝ)^2 / r + r * (v.1.2 : ℝ)^2 ≤ 4*R + 1/6 := by
    have he := energy_total hr v.1
    linarith only [he, hL, hR, Nat.cast_nonneg (α := ℝ) v.2.1, Nat.cast_nonneg (α := ℝ) v.2.2]
  have h1 : (v.1.1 : ℝ)^2 ≤ (4*R + 1/6)*r := by
    apply (div_le_iff₀ hr).mp
    exact (le_add_of_nonneg_right (by positivity)).trans hE
  have h2 : (v.1.2 : ℝ)^2 ≤ (4*R + 1/6)/r := by
    apply (le_div_iff₀ hr).mpr
    rw [mul_comm]
    exact (le_add_of_nonneg_left (by positivity)).trans hE
  have int_bound (n : ℤ) (hn : (n : ℝ)^2 ≤ (N : ℝ)) : -(N : ℤ) ≤ n ∧ n ≤ (N : ℤ) := by
    have hs : (N : ℝ) ≤ (N : ℝ)^2 := by
      exact_mod_cast (Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) N)
    have hN0 : 0 ≤ (N : ℝ) := by positivity
    have hsq : |(n : ℝ)| ^ 2 ≤ (N : ℝ) ^ 2 := by
      rw [sq_abs]
      exact hn.trans hs
    have hab := abs_le.mp ((sq_le_sq₀ (abs_nonneg _) hN0).mp hsq)
    exact ⟨by exact_mod_cast hab.1, by exact_mod_cast hab.2⟩
  exact ⟨⟨int_bound _ (h1.trans hn2.le), int_bound _ (h2.trans hn3.le)⟩,
    by exact_mod_cast hnL, by exact_mod_cast hnR⟩

lemma coefficient_finite {r : ℝ} (hr : 0 < r) (R : ℝ) :
    {h : ℝ × ℝ | bosonCoeff r h ≠ 0 ∧ h.1 ≤ R ∧ h.2 ≤ R}.Finite := by
  apply ((frequency_finite hr R).image (frequency r)).subset
  intro h hh
  obtain ⟨v, hv⟩ := coefficient_mem hh.1
  refine ⟨v, ?_, hv⟩
  change (frequency r v).1 ≤ R ∧ (frequency r v).2 ≤ R
  rw [hv]
  exact hh.2

lemma vacuum {r : ℝ} (hr : 0 < r) :
    bosonCoeff r (-(1/24 : ℝ), -(1/24 : ℝ)) = 1 := by
  let v0 : SpectralIndex := ((0,0),(0,0))
  have hv0 : frequency r v0 = (-(1/24 : ℝ), -(1/24 : ℝ)) := by
    simp [frequency, v0, energyL, energyR, zero_div]
  let i0 : {v : SpectralIndex // frequency r v = (-(1/24 : ℝ), -(1/24 : ℝ))} := ⟨v0,hv0⟩
  have hu (v : {v : SpectralIndex // frequency r v = (-(1/24 : ℝ), -(1/24 : ℝ))}) : v = i0 := by
    apply Subtype.ext
    have eL := congrArg Prod.fst v.2
    have eR := congrArg Prod.snd v.2
    simp only [frequency] at eL eR
    have hL := energyL_nonneg hr v.1.1
    have hR := energyR_nonneg hr v.1.1
    have hn : v.1.2.1 = 0 := by
      have hh : (v.1.2.1 : ℝ) = 0 := by linarith [Nat.cast_nonneg (α := ℝ) v.1.2.1]
      exact_mod_cast hh
    have hk : v.1.2.2 = 0 := by
      have hh : (v.1.2.2 : ℝ) = 0 := by linarith [Nat.cast_nonneg (α := ℝ) v.1.2.2]
      exact_mod_cast hh
    have hS := energy_total hr v.1.1
    simp only [hn, hk, Nat.cast_zero] at eL eR
    have h1 : (v.1.1.1 : ℝ)^2 / r = 0 := by
      have h2 : 0 ≤ r * (v.1.1.2 : ℝ)^2 := by positivity
      have h3 : 0 ≤ (v.1.1.1 : ℝ)^2 / r := by positivity
      linarith only [hS, h2, h3, eL, eR]
    have h2 : r * (v.1.1.2 : ℝ)^2 = 0 := by linarith only [hS, h1, eL, eR]
    have hm1 : v.1.1.1 = 0 := by
      have hh : (v.1.1.1 : ℝ) = 0 :=
        (pow_eq_zero_iff two_ne_zero).mp ((div_eq_zero_iff.mp h1).resolve_right hr.ne')
      exact_mod_cast hh
    have hm2 : v.1.1.2 = 0 := by
      have hh : (v.1.1.2 : ℝ) = 0 :=
        (pow_eq_zero_iff two_ne_zero).mp ((mul_eq_zero.mp h2).resolve_left hr.ne')
      exact_mod_cast hh
    exact Prod.ext (Prod.ext hm1 hm2) (Prod.ext hn hk)
  rw [bosonCoeff, tsum_eq_single i0 (fun b hb => (hb (hu b)).elim)]
  simp [i0, v0, multiplicity, partitionNumber_zero]

lemma grouped_series {r : ℝ} (hr : 0 < r) {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    HasSum (OMA.S_mo_481413.term (bosonCoeff r) z w) (boson r z w) := by
  let e := Equiv.sigmaFiberEquiv (frequency r)
  have hs := spectral_hasSum hr hz hw
  have h := (e.hasSum_iff.mpr hs).sigma
    (fun k => (hs.summable.subtype {v : SpectralIndex | frequency r v = k}).hasSum)
  apply h.congr_fun
  intro k
  symm
  change (∑' v : {v : SpectralIndex // frequency r v = k}, spectralTerm r z w v.1) =
    OMA.S_mo_481413.term (bosonCoeff r) z w k
  have hh (v : {v : SpectralIndex // frequency r v = k}) :
      spectralTerm r z w v.1 = (multiplicity v.1 : ℂ) * wave k.1 z * wave k.2 w := by
    unfold spectralTerm
    rw [v.2]
  simp only [hh, tsum_mul_right, OMA.S_mo_481413.term, bosonCoeff, Complex.ofReal_tsum, wave]

end
end OMA.FordDisproof

namespace OMA.FordDisproof

open Complex Finset Real Set ModularGroup Matrix.SpecialLinearGroup
open scoped Classical UpperHalfPlane MatrixGroups Topology
noncomputable section

abbrev PositiveReal := Set.Ioi (0 : ℝ)

lemma positive_rational_parts {x : ℚ} (hx : 0 < (x : ℝ)) :
    ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ Nat.Coprime p q ∧ (x : ℝ) = (p : ℝ) / q := by
  have hnum : 0 < x.num := Rat.num_pos.mpr (Rat.cast_pos.mp hx)
  refine ⟨x.num.natAbs, x.den, Int.natAbs_pos.mpr hnum.ne', x.den_pos, x.reduced, ?_⟩
  have hc : (x.num.natAbs : ℝ) = (x.num : ℝ) := by
    simpa only [Int.cast_natCast] using
      congrArg ((↑) : ℤ → ℝ) (Int.natAbs_of_nonneg hnum.le)
  rw [Rat.cast_def, hc]

lemma positive_rational_dense :
    Dense {r : PositiveReal | (r : ℝ) ∈ Set.range ((↑) : ℚ → ℝ)} := by
  apply dense_iff_inter_open.mpr
  intro U hU hUn
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨r, hr⟩ := hUn
  have hW : (V ∩ Ioi (0 : ℝ)).Nonempty := ⟨r, hr, r.2⟩
  obtain ⟨x, hx⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open (hV.inter isOpen_Ioi) hW
  exact ⟨⟨(x : ℝ),hx.2⟩, hx.1, x, rfl⟩

lemma positive_continuous_ext (f g : PositiveReal → ℂ) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ s : PositiveReal, ((s : ℝ) ∈ Set.range ((↑) : ℚ → ℝ)) → f s = g s)
    (r : PositiveReal) : f r = g r := by
  have he : IsClosed {s : PositiveReal | f s = g s} := isClosed_eq hf hg
  exact closure_minimal h he (positive_rational_dense r)

lemma boson_invariant {r : ℝ} (hr : 0 < r) (g : SL(2, ℤ)) (z w : ℍ) :
    boson r (g • z : ℍ) (reflect (g • reflect w)) = boson r z w := by
  let f : PositiveReal → ℂ := fun s => boson s (g • z : ℍ) (reflect (g • reflect w))
  let f' : PositiveReal → ℂ := fun s => boson s z w
  have hf : Continuous f :=
    continuousOn_iff_continuous_restrict.mp (boson_continuousOn
      (g • z).im_pos (reflect (g • reflect w)).im_pos)
  have hf' : Continuous f' :=
    continuousOn_iff_continuous_restrict.mp (boson_continuousOn z.im_pos w.im_pos)
  have he (s : PositiveReal) (hs : (s : ℝ) ∈ Set.range ((↑) : ℚ → ℝ)) : f s = f' s := by
    obtain ⟨q, hq⟩ := hs
    have hq0 : 0 < (q : ℝ) := by rw [hq]; exact s.2
    obtain ⟨a,b,ha,hb,hab,hx⟩ := positive_rational_parts hq0
    have hq' : (s : ℝ) = (a : ℝ) / b := hq.symm.trans hx
    change boson (s : ℝ) (g • z : ℍ) (reflect (g • reflect w)) = boson (s : ℝ) z w
    rw [hq']
    exact boson_rational_invariant ha hb hab g z w
  exact positive_continuous_ext f f' hf hf' he ⟨r,hr⟩

lemma pairing_diagonal {D : ℕ} [NeZero D] :
    pairing (1 : ZMod D) (character D topPoint) (character D topPoint) =
      (diagonalPacket D : ℂ) / ModularForm.eta topPoint ^ 2 := by
  unfold pairing diagonalPacket
  simp only [one_mul, Complex.ofReal_sum, Finset.sum_div]
  apply sum_congr rfl
  intro x _
  obtain ⟨s, hs, _⟩ := packet_at_I x
  simp only [character, hs, Complex.ofReal_re, pow_two, Complex.ofReal_mul]
  rw [mul_div_mul_comm]

/-- At a modular translate of the imaginary unit the two packet indices agree after the modular word. -/
lemma rational_spike {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (h : Nat.Coprime p q)
    (N : ℕ) (hN : N ^ 2 ≤ 2*p*q) :
    ∃ g : SL(2, ℤ), (N : ℝ) * Real.exp (-Real.pi) ^ 2 / ‖ModularForm.eta topPoint‖ ^ 2 ≤
      ‖boson ((p : ℝ) / q) topPoint (g • topPoint : ℍ)‖ := by
  let D := 2*p*q
  letI : NeZero D := ⟨by dsimp [D]; positivity⟩
  let u := twist p q
  let g := S * T^u * S * T^u * S * T^u
  have hD : Even D := ⟨p*q, by dsimp [D]; ring⟩
  have hu : (u : ZMod (2*D)) ^ 2 = 1 := twist_sq h
  have hu' : (u : ZMod D) * (u : ZMod D) = 1 := twist_sq' h
  obtain ⟨a, ha⟩ := word_permutates hD u hu hu' topPoint
  change character D (g • topPoint) = _ at ha
  have hV : 0 < vectorSq (character D topPoint) := by
    have h0 : character D topPoint (0 : ZMod D) ≠ 0 := by
      obtain ⟨x,hx,hx'⟩ := packet_at_I (0 : ZMod D)
      rw [character, hx]
      have hx0 : 0 < x := (Real.exp_pos _).trans_le hx'
      exact div_ne_zero (by exact_mod_cast hx0.ne') (ModularForm.eta_ne_zero topPoint.2)
    unfold vectorSq
    apply (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h0)).trans_le
    exact single_le_sum (f := fun x => ‖character D topPoint x‖^2)
      (fun x _ => sq_nonneg _) (mem_univ (0 : ZMod D))
  have hnorm : ‖a‖ = 1 := by
    have hv := word_vectorSq (D := D) hD u topPoint
    change vectorSq (character D (g • topPoint)) = _ at hv
    rw [ha, vectorSq] at hv
    simp only [norm_mul, mul_pow, ← mul_sum] at hv
    let e : ZMod D ≃ ZMod D := ⟨fun x => (u : ZMod D)*x, fun x => (u : ZMod D)*x,
      fun x => by dsimp; rw [← mul_assoc, hu', one_mul], fun x => by dsimp; rw [← mul_assoc, hu', one_mul]⟩
    have he : (∑ x : ZMod D, ‖character D topPoint ((u : ZMod D)*x)‖^2) =
        vectorSq (character D topPoint) :=
      by simpa [e, vectorSq] using Equiv.sum_comp e (fun x => ‖character D topPoint x‖^2)
    rw [he] at hv
    have hh : ‖a‖ ^ 2 = 1 := mul_right_cancel₀ hV.ne' (hv.trans (one_mul _).symm)
    nlinarith [norm_nonneg a]
  refine ⟨g, ?_⟩
  rw [rational_packet hp hq h]
  change _ ≤ ‖pairing (u : ZMod D) (character D topPoint) (character D (g • topPoint))‖
  rw [ha]
  have he : pairing (u : ZMod D) (character D topPoint)
      (fun r => a * character D topPoint ((u : ZMod D)*r)) =
      a * pairing (1 : ZMod D) (character D topPoint) (character D topPoint) := by
    unfold pairing
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    dsimp only
    rw [one_mul, ← mul_assoc (u : ZMod D), hu', one_mul]
    ring
  rw [he, norm_mul, hnorm, one_mul, pairing_diagonal, norm_div, norm_pow]
  have hdiag : 0 ≤ diagonalPacket D := by unfold diagonalPacket; positivity
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdiag]
  exact div_le_div_of_nonneg_right (diagonalPacket_bound hN) (sq_nonneg _)

def smallRational (B : ℕ) : Set ℝ :=
  (fun v : ℕ × ℕ => (v.1 : ℝ) / (v.2 : ℝ)) '' (Set.Iic B ×ˢ Set.Iic B)

lemma smallRational_finite (B : ℕ) : (smallRational B).Finite :=
  ((finite_Iic B).prod (finite_Iic B)).image _

lemma irrational_avoids_small {x : ℝ} (hx : Irrational x) (B : ℕ) : x ∉ smallRational B := by
  rintro ⟨v, _, rfl⟩
  apply hx
  refine ⟨(v.1 : ℚ) / (v.2 : ℚ), ?_⟩
  push_cast
  rfl

def exceeds (n : ℕ) : Set PositiveReal :=
  {r | ∃ g : SL(2, ℤ), (n : ℝ) < ‖boson r topPoint (g • topPoint : ℍ)‖}

lemma exceeds_open (n : ℕ) : IsOpen (exceeds n) := by
  have he : exceeds n = ⋃ g : SL(2, ℤ), {r : PositiveReal | (n : ℝ) <
      ‖boson r topPoint (g • topPoint : ℍ)‖} := by
    ext r
    simp [exceeds]
  rw [he]
  apply isOpen_iUnion
  intro g
  have h : Continuous (fun r : PositiveReal => boson r topPoint (g • topPoint : ℍ)) :=
    continuousOn_iff_continuous_restrict.mp (boson_continuousOn topPoint.im_pos (g • topPoint).im_pos)
  exact isOpen_lt continuous_const h.norm

lemma exceeds_dense (n : ℕ) : Dense (exceeds n) := by
  let c := Real.exp (-Real.pi)^2 / ‖ModularForm.eta topPoint‖^2
  have hη : ModularForm.eta topPoint ≠ 0 := ModularForm.eta_ne_zero topPoint.2
  have hc : 0 < c := div_pos (sq_pos_of_pos (Real.exp_pos _)) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hη))
  obtain ⟨N, hN⟩ := exists_nat_gt ((n : ℝ)/c)
  have hNc : (n : ℝ) < (N : ℝ) * c := (div_lt_iff₀ hc).mp hN
  apply dense_iff_inter_open.mpr
  intro U hU hUne
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨r, hr⟩ := hUne
  let W := V ∩ Ioi (0 : ℝ)
  have hW : IsOpen W := hV.inter isOpen_Ioi
  have hWne : W.Nonempty := ⟨r,hr,r.2⟩
  let B := N^2
  have hO : IsOpen (W \ smallRational B) := hW.sdiff (smallRational_finite B).isClosed
  have hOne : (W \ smallRational B).Nonempty := by
    obtain ⟨x,hx,hxW⟩ := dense_irrational.exists_mem_open hW hWne
    exact ⟨x,hxW,irrational_avoids_small hx B⟩
  obtain ⟨t,hy⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open hO hOne
  let y : ℝ := t
  have hy0 : 0 < y := hy.1.2
  obtain ⟨p,q,hp,hq,hpq,hval'⟩ := positive_rational_parts (x := t) hy0
  have hprod : N^2 ≤ 2*p*q := by
    by_contra! hfail
    apply hy.2
    refine ⟨(p,q), ?_, hval'.symm⟩
    have hp' : p ≤ 2*p*q := by nlinarith only [Nat.mul_le_mul_left (2*p) (show 1 ≤ q by omega)]
    have hq' : q ≤ 2*p*q := by nlinarith only [Nat.mul_le_mul_right q (show 1 ≤ 2*p by omega)]
    exact ⟨hp'.trans hfail.le,hq'.trans hfail.le⟩
  obtain ⟨g,hg⟩ := rational_spike hp hq hpq N hprod
  refine ⟨⟨y,hy0⟩, hy.1.1, g, ?_⟩
  change (n : ℝ) < ‖boson (t : ℝ) topPoint (g • topPoint : ℍ)‖
  rw [hval']
  apply hNc.trans_le
  simpa only [c, mul_div_assoc] using hg

/-- Baire category gives a single radius parameter that exceeds every integer threshold. -/
lemma exists_unbounded :
    ∃ r : PositiveReal, ∀ n : ℕ, ∃ g : SL(2, ℤ),
      (n : ℝ) < ‖boson r topPoint (g • topPoint : ℍ)‖ := by
  letI : BaireSpace PositiveReal := (isOpen_Ioi (a := (0 : ℝ))).baireSpace
  letI : Nonempty PositiveReal := ⟨⟨(1 : ℝ), by simp [PositiveReal]⟩⟩
  obtain ⟨r,hr⟩ := (dense_iInter_of_isOpen exceeds_open exceeds_dense).nonempty
  exact ⟨r, fun n => mem_iInter.mp hr n⟩

end
end OMA.FordDisproof

open OMA.FordDisproof
open scoped UpperHalfPlane MatrixGroups

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_481413.main) := by
  intro h
  obtain ⟨r, hr⟩ := exists_unbounded
  have hp : 0 < (r : ℝ) := r.2
  have hcoeff : ∀ hh, bosonCoeff r hh ≠ 0 → -(1/24 : ℝ) ≤ hh.1 ∧ -(1/24 : ℝ) ≤ hh.2 := by
    intro hh hne
    obtain ⟨v, rfl⟩ := coefficient_mem hne
    apply frequency_lower hp
  have hinv : ∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z w : ℂ), 0 < z.im → 0 < w.im →
      OMA.S_mo_481413.Zfun (bosonCoeff r) ((g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1))
        ((g 0 0 * w - g 0 1) / (-(g 1 0) * w + g 1 1)) =
        OMA.S_mo_481413.Zfun (bosonCoeff r) z w := by
    intro g z w hz hw
    let zz : ℍ := ⟨z,hz⟩
    let ww : ℍ := ⟨w,hw⟩
    rw [← modular_coe g zz, ← modular_reflect_coe g ww]
    unfold OMA.S_mo_481413.Zfun
    rw [(grouped_series hp (g • zz).im_pos (reflect (g • reflect ww)).im_pos).tsum_eq,
      (grouped_series hp hz hw).tsum_eq]
    exact boson_invariant hp g zz ww
  obtain ⟨C,hC⟩ := h (bosonCoeff r) (-(1/24 : ℝ)) (by norm_num)
    (coefficient_nonneg r) (vacuum hp) hcoeff (coefficient_finite hp)
    (fun _ _ hz hw => (grouped_series hp hz hw).summable.norm) hinv
  obtain ⟨n,hn⟩ := exists_nat_gt C
  obtain ⟨g,hg⟩ := hr n
  have h1 : OMA.S_mo_481413.OnFordCircle (topPoint : ℂ) := Or.inl Complex.I_im
  have hbound := hC (topPoint : ℂ) ((g • topPoint : ℍ) : ℂ) h1 (orbit_top_ford g)
  unfold OMA.S_mo_481413.Zfun at hbound
  rw [(grouped_series hp topPoint.im_pos (g • topPoint).im_pos).tsum_eq] at hbound
  exact (not_le_of_gt (hn.trans hg)) hbound
