import OMAStatements.S_mo_334320
import Mathlib

-- Problem: mo-334320
-- Upstream: https://mathoverflow.net/questions/334320
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)







namespace OMA.Aux_mo_334320
open OMA.S_mo_334320

lemma root_ode (e A q h y u : ℝ → ℝ) (t C : ℝ)
    (he : HasDerivAt e ((e t ^ 2 - A t)/12) t)
    (hq : HasDerivAt q (e t * q t / 6 - C * A t + (C - 1/6) * q t ^ 2) t)
    (hh : HasDerivAt h (q t * h t) t)
    (hy : HasDerivAt y (y t * (e t - q t) / 12) t)
    (hq0 : q t ≠ 0) (hh0 : h t ≠ 0) (hh1 : 1 - h t ≠ 0)
    (hrel : A t * (1 - h t) = q t ^ 2)
    (hu : u =ᶠ[nhds t] (fun s => (y s * (e s - q s) / 12) / (q s * h s))) :
    ∃ u' : ℝ, HasDerivAt u u' t ∧
      hypODE (1/12) (C - 1/12) 1 (h t) (y t) (u t) (u' / (q t * h t)) = 0 := by
  let ep := (e t ^ 2 - A t)/12
  let qp := e t * q t / 6 - C * A t + (C - 1/6) * q t ^ 2
  let yp := y t * (e t - q t) / 12
  let hp := q t * h t
  let N := y t * (e t - q t) / 12
  let D := q t * h t
  let Np := (yp * (e t - q t) + y t * (ep - qp)) / 12
  let Dp := qp * h t + q t * hp
  have hn : HasDerivAt (fun s => y s * (e s - q s) / 12) Np t := by
    have H := (hy.mul (he.sub hq)).div_const 12
    exact H
  have hd : HasDerivAt (fun s => q s * h s) Dp t := hq.mul hh
  have hD : D ≠ 0 := mul_ne_zero hq0 hh0
  have hud : HasDerivAt u ((Np * D - N * Dp) / D ^ 2) t :=
    (hn.div hd hD).congr_of_eventuallyEq hu
  refine ⟨_, hud, ?_⟩
  rw [hu.eq_of_nhds]
  have hA : A t = q t ^ 2 / (1 - h t) := (eq_div_iff hh1).2 hrel
  dsimp [Np, Dp, N, D, ep, qp, yp, hp]
  rw [hA]
  unfold hypODE
  field_simp [hq0, hh0, hh1]; ring

lemma q4_deriv (e A B : ℝ → ℝ) (t : ℝ)
    (hA : HasDerivAt A ((e t * A t - B t)/3) t)
    (hB : HasDerivAt B ((e t * B t - A t ^ 2)/2) t)
    (hA0 : A t ≠ 0) :
    HasDerivAt (fun s => B s / A s)
      (e t * (B t / A t) / 6 - (1/2) * A t + (1/2 - 1/6) * (B t / A t)^2) t := by
  apply (hB.div hA hA0).congr_deriv
  field_simp [hA0]; ring

lemma x_deriv (e A B : ℝ → ℝ) (t : ℝ)
    (hA : HasDerivAt A ((e t * A t - B t)/3) t)
    (hB : HasDerivAt B ((e t * B t - A t ^ 2)/2) t)
    (hA0 : A t ≠ 0) :
    HasDerivAt (fun s => 1 - B s ^ 2 / A s ^ 3)
      ((B t / A t) * (1 - B t ^ 2 / A t ^ 3)) t := by
  apply (((hB.pow 2).div (hA.pow 3) (pow_ne_zero 3 hA0)).const_sub 1).congr_deriv
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub]
  field_simp [hA0]; ring

lemma q6_deriv (e A B : ℝ → ℝ) (t : ℝ)
    (hA : HasDerivAt A ((e t * A t - B t)/3) t)
    (hB : HasDerivAt B ((e t * B t - A t ^ 2)/2) t)
    (hB0 : B t ≠ 0) :
    HasDerivAt (fun s => A s ^ 2 / B s)
      (e t * (A t ^ 2 / B t) / 6 - (2/3) * A t + (2/3 - 1/6) * (A t ^ 2 / B t)^2) t := by
  apply ((hA.pow 2).div hB hB0).congr_deriv
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub]
  field_simp [hB0]; ring

lemma z_deriv (e A B : ℝ → ℝ) (t : ℝ)
    (hA : HasDerivAt A ((e t * A t - B t)/3) t)
    (hB : HasDerivAt B ((e t * B t - A t ^ 2)/2) t)
    (hB0 : B t ≠ 0) :
    HasDerivAt (fun s => 1 - A s ^ 3 / B s ^ 2)
      ((A t ^ 2 / B t) * (1 - A t ^ 3 / B t ^ 2)) t := by
  apply (((hA.pow 3).div (hB.pow 2) (pow_ne_zero 2 hB0)).const_sub 1).congr_deriv
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub]
  field_simp [hB0]; ring

lemma root4_deriv (e A B y y' : ℝ → ℝ) (t : ℝ)
    (hA : HasDerivAt A ((e t * A t - B t)/3) t)
    (hy : HasDerivAt y (y' t) t)
    (hpow : ∀ s, y s ^ 4 = A s) (hA0 : A t ≠ 0) :
    y' t = y t * (e t - B t / A t) / 12 := by
  have heq : y ^ 4 = A := funext hpow
  have hd := hy.pow 4
  rw [heq] at hd
  have h := hd.unique hA
  norm_num at h
  have hy0 : y t ≠ 0 := by
    intro hz
    apply hA0
    rw [← hpow t, hz]
    norm_num
  rw [← hpow t] at h ⊢
  field_simp [hy0]
  linear_combination 3 * h

lemma root6_deriv (e A B y y' : ℝ → ℝ) (t : ℝ)
    (hB : HasDerivAt B ((e t * B t - A t ^ 2)/2) t)
    (hy : HasDerivAt y (y' t) t)
    (hpow : ∀ s, y s ^ 6 = B s) (hB0 : B t ≠ 0) :
    y' t = y t * (e t - A t ^ 2 / B t) / 12 := by
  have heq : y ^ 6 = B := funext hpow
  have hd := hy.pow 6
  rw [heq] at hd
  have h := hd.unique hB
  norm_num at h
  have hy0 : y t ≠ 0 := by
    intro hz
    apply hB0
    rw [← hpow t, hz]
    norm_num
  rw [← hpow t] at h ⊢
  field_simp [hy0]
  linear_combination 2 * h

lemma ram4 (e A B y y' : ℝ → ℝ) (t : ℝ)
    (he : ∀ s, HasDerivAt e ((e s ^ 2 - A s)/12) s)
    (hA : ∀ s, HasDerivAt A ((e s * A s - B s)/3) s)
    (hB : ∀ s, HasDerivAt B ((e s * B s - A s ^ 2)/2) s)
    (hy : ∀ s, HasDerivAt y (y' s) s)
    (hpow : ∀ s, y s ^ 4 = A s)
    (hA0 : A t ≠ 0) (hB0 : B t ≠ 0) (hdiff : A t ^ 3 - B t ^ 2 ≠ 0) :
    let x : ℝ → ℝ := fun s => 1 - B s ^ 2 / A s ^ 3
    let y1 : ℝ → ℝ := fun s => y' s / ((B s / A s) * x s)
    HasDerivAt x ((B t / A t) * x t) t ∧
    ∃ y1' : ℝ, HasDerivAt y1 y1' t ∧
      hypODE (1/12) (5/12) 1 (x t) (y t) (y1 t) (y1' / ((B t / A t) * x t)) = 0 := by
  dsimp only
  let q : ℝ → ℝ := fun s => B s / A s
  let x : ℝ → ℝ := fun s => 1 - B s ^ 2 / A s ^ 3
  let u : ℝ → ℝ := fun s => y' s / (q s * x s)
  change HasDerivAt x (q t * x t) t ∧
    ∃ u' : ℝ, HasDerivAt u u' t ∧
      hypODE (1/12) (5/12) 1 (x t) (y t) (u t) (u' / (q t * x t)) = 0
  have hx : HasDerivAt x (q t * x t) t := x_deriv e A B t (hA t) (hB t) hA0
  refine ⟨hx, ?_⟩
  have hq0 : q t ≠ 0 := div_ne_zero hB0 hA0
  have hx0 : x t ≠ 0 := by
    intro hz
    dsimp [x] at hz
    field_simp [hA0] at hz
    apply hdiff
    linarith
  have hx1 : 1 - x t ≠ 0 := by
    dsimp [x]
    rw [sub_sub_cancel]
    exact div_ne_zero (pow_ne_zero _ hB0) (pow_ne_zero _ hA0)
  have hrel : A t * (1 - x t) = q t ^ 2 := by
    dsimp [x, q]
    field_simp [hA0]
    ring
  have hyt : HasDerivAt y (y t * (e t - q t)/12) t := by
    apply (hy t).congr_deriv
    exact root4_deriv e A B y y' t (hA t) (hy t) hpow hA0
  have hu : u =ᶠ[nhds t] (fun s => (y s * (e s - q s) / 12) / (q s * x s)) := by
    filter_upwards [(hA t).continuousAt.eventually_ne hA0] with s hs
    dsimp [u, q]
    rw [root4_deriv e A B y y' s (hA s) (hy s) hpow hs]
  have H := root_ode e A q x y u t (1/2) (he t)
    (q4_deriv e A B t (hA t) (hB t) hA0) hx hyt hq0 hx0 hx1 hrel hu
  convert H using 1
  norm_num

lemma ram6 (e A B y y' : ℝ → ℝ) (t : ℝ)
    (he : ∀ s, HasDerivAt e ((e s ^ 2 - A s)/12) s)
    (hA : ∀ s, HasDerivAt A ((e s * A s - B s)/3) s)
    (hB : ∀ s, HasDerivAt B ((e s * B s - A s ^ 2)/2) s)
    (hy : ∀ s, HasDerivAt y (y' s) s)
    (hpow : ∀ s, y s ^ 6 = B s)
    (hA0 : A t ≠ 0) (hB0 : B t ≠ 0) (hdiff : A t ^ 3 - B t ^ 2 ≠ 0) :
    let x : ℝ → ℝ := fun s => 1 - B s ^ 2 / A s ^ 3
    let z : ℝ → ℝ := fun s => 1 - A s ^ 3 / B s ^ 2
    let y1 : ℝ → ℝ := fun s => y' s / ((A s ^ 2 / B s) * z s)
    z t = x t / (x t - 1) ∧
    HasDerivAt z ((A t ^ 2 / B t) * z t) t ∧
    ∃ y1' : ℝ, HasDerivAt y1 y1' t ∧
      hypODE (1/12) (7/12) 1 (z t) (y t) (y1 t) (y1' / ((A t ^ 2 / B t) * z t)) = 0 := by
  dsimp only
  let q : ℝ → ℝ := fun s => A s ^ 2 / B s
  let z : ℝ → ℝ := fun s => 1 - A s ^ 3 / B s ^ 2
  let u : ℝ → ℝ := fun s => y' s / (q s * z s)
  refine ⟨?_, ?_⟩
  · have H : 1 - B t ^ 2 / A t ^ 3 - 1 = -(B t ^ 2 / A t ^ 3) := by ring
    rw [H]
    field_simp [hA0, hB0]
    ring
  change HasDerivAt z (q t * z t) t ∧
    ∃ u' : ℝ, HasDerivAt u u' t ∧
      hypODE (1/12) (7/12) 1 (z t) (y t) (u t) (u' / (q t * z t)) = 0
  have hz : HasDerivAt z (q t * z t) t := z_deriv e A B t (hA t) (hB t) hB0
  refine ⟨hz, ?_⟩
  have hq0 : q t ≠ 0 := div_ne_zero (pow_ne_zero _ hA0) hB0
  have hz0 : z t ≠ 0 := by
    intro hzero
    dsimp [z] at hzero
    field_simp [hB0] at hzero
    apply hdiff
    linarith
  have hz1 : 1 - z t ≠ 0 := by
    dsimp [z]
    rw [sub_sub_cancel]
    exact div_ne_zero (pow_ne_zero _ hA0) (pow_ne_zero _ hB0)
  have hrel : A t * (1 - z t) = q t ^ 2 := by
    dsimp [z, q]
    field_simp [hB0]
    ring
  have hyt : HasDerivAt y (y t * (e t - q t)/12) t := by
    apply (hy t).congr_deriv
    exact root6_deriv e A B y y' t (hB t) (hy t) hpow hB0
  have hu : u =ᶠ[nhds t] (fun s => (y s * (e s - q s) / 12) / (q s * z s)) := by
    filter_upwards [(hB t).continuousAt.eventually_ne hB0] with s hs
    dsimp [u, q]
    rw [root6_deriv e A B y y' s (hB s) (hy s) hpow hs]
  have H := root_ode e A q z y u t (2/3) (he t)
    (q6_deriv e A B t (hA t) (hB t) hB0) hz hyt hq0 hz0 hz1 hrel hu
  convert H using 1
  norm_num

noncomputable def pfWeight (a s : ℝ) : ℝ := Real.exp (-a * Real.log (1 - s))
noncomputable def pfArg (s : ℝ) : ℝ := s / (s - 1)

lemma sub_one_deriv (z : ℝ) : HasDerivAt (fun s : ℝ => 1 - s) (-1) z :=
  (hasDerivAt_id z).const_sub 1

lemma weight_deriv (a z : ℝ) (hz : 1 - z ≠ 0) :
    HasDerivAt (pfWeight a) (a * pfWeight a z / (1-z)) z := by
  apply ((((sub_one_deriv z).log hz).const_mul (-a)).exp).congr_deriv
  unfold pfWeight
  ring

lemma arg_deriv (z : ℝ) (hz : 1 - z ≠ 0) :
    HasDerivAt pfArg (-1 / (1-z)^2) z := by
  have hz' : z - 1 ≠ 0 := by
    intro H
    apply hz
    linarith
  apply ((hasDerivAt_id z).div ((hasDerivAt_id z).sub_const 1) hz').congr_deriv
  change (1 * (z-1) - z * 1) / (z-1)^2 = _
  field_simp [hz, hz']
  ring

lemma weight1_deriv (a z : ℝ) (hz : 1 - z ≠ 0) :
    HasDerivAt (fun s => a * pfWeight a s / (1-s))
      (a * (a+1) * pfWeight a z / (1-z)^2) z := by
  apply (((weight_deriv a z hz).const_mul a).div (sub_one_deriv z) hz).congr_deriv
  field_simp [hz]
  ring

lemma arg1_deriv (z : ℝ) (hz : 1 - z ≠ 0) :
    HasDerivAt (fun s : ℝ => -1 / (1-s)^2) (-2 / (1-z)^3) z := by
  apply ((hasDerivAt_const z (-1 : ℝ)).div ((sub_one_deriv z).pow 2)
    (pow_ne_zero 2 hz)).congr_deriv
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp [hz]
  ring

noncomputable def pfFirst (a : ℝ) (F F' : ℝ → ℝ) (z : ℝ) : ℝ :=
    (a * pfWeight a z / (1-z)) * F (pfArg z) +
    pfWeight a z * (F' (pfArg z) * (-1 / (1-z)^2))

lemma pf_first (a : ℝ) (F F' : ℝ → ℝ)
    (hF : ∀ s, HasDerivAt F (F' s) s) (z : ℝ) (hz : 1-z ≠ 0) :
    HasDerivAt (pfaffTransform a F) (pfFirst a F F' z) z :=
  (weight_deriv a z hz).mul ((hF (pfArg z)).comp z (arg_deriv z hz))

lemma pf_second (a : ℝ) (F F' F'' : ℝ → ℝ)
    (hF : ∀ s, HasDerivAt F (F' s) s)
    (hF' : ∀ s, HasDerivAt F' (F'' s) s) (z : ℝ) (hz : 1-z ≠ 0) :
    HasDerivAt (pfFirst a F F')
      (pfWeight a z *
        (a*(a+1)*F (pfArg z)/(1-z)^2 -
          2*(a+1)*F' (pfArg z)/(1-z)^3 + F'' (pfArg z)/(1-z)^4)) z := by
  have H := ((weight1_deriv a z hz).mul ((hF (pfArg z)).comp z (arg_deriv z hz))).add
    ((weight_deriv a z hz).mul
      (((hF' (pfArg z)).comp z (arg_deriv z hz)).mul (arg1_deriv z hz)))
  apply H.congr_deriv
  simp only [Pi.mul_apply, Function.comp_apply]
  field_simp [hz]
  ring

lemma pfaff_identity (a b c z : ℝ) (F F' F'' : ℝ → ℝ)
    (hF : ∀ s, HasDerivAt F (F' s) s)
    (hF' : ∀ s, HasDerivAt F' (F'' s) s) (hz : z < 1)
    (hode : hypODE a b c (z / (z - 1)) (F (z / (z - 1)))
      (F' (z / (z - 1))) (F'' (z / (z - 1))) = 0) :
    hypODE a (c-b) c z (pfaffTransform a F z)
      (deriv (pfaffTransform a F) z) (deriv (deriv (pfaffTransform a F)) z) = 0 := by
  have hn : 1-z ≠ 0 := sub_ne_zero.mpr (ne_of_gt hz)
  have hn' : z-1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hz)
  have hderiv : deriv (pfaffTransform a F) =ᶠ[nhds z] pfFirst a F F' := by
    filter_upwards [(sub_one_deriv z).continuousAt.eventually_ne hn] with s hs
    exact (pf_first a F F' hF s hs).deriv
  have hd2 := (pf_second a F F' F'' hF hF' z hn).congr_of_eventuallyEq hderiv
  rw [(pf_first a F F' hF z hn).deriv, hd2.deriv]
  change _ = (0 : ℝ)
  change hypODE a b c (pfArg z) (F (pfArg z)) (F' (pfArg z)) (F'' (pfArg z)) = 0 at hode
  calc
    _ = -(pfWeight a z / (1-z)) *
        hypODE a b c (pfArg z) (F (pfArg z)) (F' (pfArg z)) (F'' (pfArg z)) := by
          unfold hypODE pfFirst
          change z * (1-z) * _ + (c-(a+(c-b)+1)*z)*_ - a*(c-b)*
            (pfWeight a z * F (pfArg z)) = _
          have H : pfArg z = -z/(1-z) := by
            unfold pfArg
            field_simp [hn, hn']
            ring
          rw [H]
          field_simp [hn]
          ring
    _ = 0 := by rw [hode, mul_zero]

lemma poch_succ (a : ℝ) (n : ℕ) :
    poch a (n+1) = poch a n * (a+(n:ℝ)) := by
  unfold poch
  rw [Finset.prod_range_succ]

lemma coeff_zero (a b c : ℝ) : hypCoeff a b c 0 = 1 := by
  simp [hypCoeff, poch]

lemma coeff_recur (a b c : ℝ) (hc : ∀ n : ℕ, c + (n : ℝ) ≠ 0) (n : ℕ) :
    ((n:ℝ)+1) * (c+(n:ℝ)) * hypCoeff a b c (n+1) =
    (a+(n:ℝ)) * (b+(n:ℝ)) * hypCoeff a b c n := by
  have hpoch : poch c n ≠ 0 := by
    unfold poch
    apply Finset.prod_ne_zero_iff.mpr
    intro k _
    exact hc k
  have hfact : (n.factorial:ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero n
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  unfold hypCoeff
  simp only [poch_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp [hpoch, hfact, hc n, hn]

lemma coeff_unique (a b c : ℝ) (u : ℕ → ℝ) (hc : ∀ n : ℕ, c + (n : ℝ) ≠ 0) :
    ((u 0 = 1 ∧
        ∀ n : Nat, ((n : ℝ) + 1) * (c + (n : ℝ)) * u (n + 1) =
          (a + (n : ℝ)) * (b + (n : ℝ)) * u n) ↔
        ∀ n : Nat, u n = hypCoeff a b c n) := by
  constructor
  · rintro ⟨h0, h⟩ n
    induction n with
    | zero => rw [coeff_zero, h0]
    | succ n ih =>
      have hn : (n:ℝ)+1 ≠ 0 := by positivity
      apply mul_left_cancel₀ (mul_ne_zero hn (hc n))
      rw [h n, coeff_recur a b c hc n, ih]
  · intro h
    constructor
    · rw [h 0, coeff_zero]
    · intro n
      rw [h (n+1), h n]
      exact coeff_recur a b c hc n

end OMA.Aux_mo_334320

theorem OMA.solution : type_of% @OMA.S_mo_334320.main := by
  open OMA.Aux_mo_334320 OMA.S_mo_334320 in
  refine ⟨ram4, ram6, ?_, coeff_unique, ?_, ?_, ?_, ?_⟩
  · intro a b c F F' F'' z hF hF' hz hode
    exact OMA.Aux_mo_334320.pfaff_identity a b c z F F' F'' hF hF' hz hode
  all_goals norm_num [OMA.S_mo_334320.hypCoeff, OMA.S_mo_334320.poch, Finset.prod_range_succ]
