import OMAStatements.S_mo_445490
import Mathlib

namespace OMA.MO445490

theorem hd_ratio (u v x : ℂ) (hx : x ≠ v) :
    HasDerivAt (fun x => (x - u) / (x - v)) ((u - v) / (x - v) ^ 2) x := by
  have h := ((hasDerivAt_id' x).sub_const u).div ((hasDerivAt_id' x).sub_const v) (sub_ne_zero.mpr hx)
  exact h.congr_deriv (by ring)

theorem hd_pow (u v a x : ℂ) (hu : x ≠ u) (hv : x ≠ v) (hs : (x - u) / (x - v) ∈ Complex.slitPlane) :
    HasDerivAt (fun x => ((x - u) / (x - v)) ^ a)
      (((x - u) / (x - v)) ^ a * (a / (x - u) - a / (x - v))) x := by
  have h := (hd_ratio u v x hv).cpow_const (c := a) hs
  have h0 : (x - u) / (x - v) ≠ 0 := Complex.slitPlane_ne_zero hs
  rw [Complex.cpow_sub _ _ h0, Complex.cpow_one] at h
  refine h.congr_deriv ?_
  have hu' : x - u ≠ 0 := sub_ne_zero.mpr hu
  have hv' : x - v ≠ 0 := sub_ne_zero.mpr hv
  generalize ((x - u) / (x - v)) ^ a = R
  field_simp
  ring

theorem hd_cdiv (a w x : ℂ) (hx : x ≠ w) :
    HasDerivAt (fun x => a / (x - w)) (-(a / (x - w) ^ 2)) x := by
  have h := (hasDerivAt_const x a).div ((hasDerivAt_id' x).sub_const w) (sub_ne_zero.mpr hx)
  exact h.congr_deriv (by ring)

theorem hd_cdiv2 (c w x : ℂ) (hx : x ≠ w) :
    HasDerivAt (fun x => c / (x - w) ^ 2) (-2 * c / (x - w) ^ 3) x := by
  have hx' : x - w ≠ 0 := sub_ne_zero.mpr hx
  have h := (hasDerivAt_const x c).div (((hasDerivAt_id' x).sub_const w).pow 2) (pow_ne_zero 2 hx')
  refine h.congr_deriv ?_
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem hd_T (α β δ x : ℂ) (hab : α ≠ β) (hx : x ≠ δ) :
    HasDerivAt (fun x => (x - α) / (β - α) * (β - δ) / (x - δ))
      ((β - δ) / (β - α) * (α - δ) / (x - δ) ^ 2) x := by
  have hba : β - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have hx' : x - δ ≠ 0 := sub_ne_zero.mpr hx
  have h := ((((hasDerivAt_id' x).sub_const α).div_const (β - α)).mul_const (β - δ)).div
    ((hasDerivAt_id' x).sub_const δ) hx'
  refine h.congr_deriv ?_
  field_simp
  ring

theorem hd_p (α β γ δ x : ℂ) :
    HasDerivAt (OMA.S_mo_445490.pPoly α β γ δ)
      ((x - β) * (x - γ) * (x - δ) + (x - α) * (x - γ) * (x - δ) + (x - α) * (x - β) * (x - δ)
        + (x - α) * (x - β) * (x - γ)) x := by
  have h := ((((hasDerivAt_id' x).sub_const α).mul ((hasDerivAt_id' x).sub_const β)).mul
    ((hasDerivAt_id' x).sub_const γ)).mul ((hasDerivAt_id' x).sub_const δ)
  exact h.congr_deriv (by simp only [Pi.mul_apply]; ring)

set_option maxHeartbeats 4000000 in
theorem id1 (α β γ δ a1 a2 b1 b2 c1 c2 d1 z : ℂ)
    (hab : α ≠ β) (hac : α ≠ γ) (had : α ≠ δ) (hbc : β ≠ γ) (hbd : β ≠ δ) (hcd : γ ≠ δ)
    (hza : z ≠ α) (hzb : z ≠ β) (hzc : z ≠ γ) (hzd : z ≠ δ) :
    let d2 := 2 - (a1 + a2 + b1 + b2 + c1 + c2 + d1)
    let T := (z - α) / (β - α) * (β - δ) / (z - δ)
    let A := (γ - α) / (β - α) * (β - δ) / (γ - δ)
    let T1 := (β - δ) / (β - α) * (α - δ) / (z - δ) ^ 2
    let T2 := -2 * ((β - δ) / (β - α) * (α - δ)) / (z - δ) ^ 3
    let L := a1 / (z - α) + b1 / (z - β) + c1 / (z - γ) - (a1 + b1 + c1) / (z - δ)
    let P := (1 - a1 - a2) / (z - α) + (1 - b1 - b2) / (z - β) + (1 - c1 - c2) / (z - γ) + (1 - d1 - d2) / (z - δ)
    let aH := a1 + b1 + c1 + d1
    let bH := a1 + b1 + c1 + d2
    let gH := 1 + a1 - a2
    let dH := 1 + b1 - b2
    (2 * L + P) * T1 + T2 = T1 ^ 2 * (gH / T + dH / (T - 1) + (aH + bH - gH - dH + 1) / (T - A)) := by
  intro d2 T A T1 T2 L P aH bH gH dH
  have h1 : β - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have h2 : z - δ ≠ 0 := sub_ne_zero.mpr hzd
  have h3 : z - α ≠ 0 := sub_ne_zero.mpr hza
  have h4 : z - β ≠ 0 := sub_ne_zero.mpr hzb
  have h5 : z - γ ≠ 0 := sub_ne_zero.mpr hzc
  have h6 : γ - δ ≠ 0 := sub_ne_zero.mpr hcd
  have h7 : β - δ ≠ 0 := sub_ne_zero.mpr hbd
  have h8 : α - δ ≠ 0 := sub_ne_zero.mpr had
  have hT1' : T - 1 = (z - β) * (α - δ) / ((β - α) * (z - δ)) := by
    simp only [T]; field_simp; ring
  have hTA : T - A = (β - δ) * (z - γ) * (α - δ) / ((β - α) * (z - δ) * (γ - δ)) := by
    simp only [T, A]; field_simp; ring
  have hT : T = (z - α) * (β - δ) / ((β - α) * (z - δ)) := by
    simp only [T]; field_simp
  rw [hT1', hTA, hT]
  simp only [L, P, T1, T2, aH, bH, gH, dH, d2]
  field_simp
  ring

set_option maxHeartbeats 8000000 in
theorem id2 (α β γ δ a1 a2 b1 b2 c1 c2 d1 z : ℂ)
    (hab : α ≠ β) (hac : α ≠ γ) (had : α ≠ δ) (hbc : β ≠ γ) (hbd : β ≠ δ) (hcd : γ ≠ δ)
    (hza : z ≠ α) (hzb : z ≠ β) (hzc : z ≠ γ) (hzd : z ≠ δ) :
    let d2 := 2 - (a1 + a2 + b1 + b2 + c1 + c2 + d1)
    let T := (z - α) / (β - α) * (β - δ) / (z - δ)
    let A := (γ - α) / (β - α) * (β - δ) / (γ - δ)
    let T1 := (β - δ) / (β - α) * (α - δ) / (z - δ) ^ 2
    let L := a1 / (z - α) + b1 / (z - β) + c1 / (z - γ) - (a1 + b1 + c1) / (z - δ)
    let L1 := -(a1 / (z - α) ^ 2 + b1 / (z - β) ^ 2 + c1 / (z - γ) ^ 2 - (a1 + b1 + c1) / (z - δ) ^ 2)
    let P := (1 - a1 - a2) / (z - α) + (1 - b1 - b2) / (z - β) + (1 - c1 - c2) / (z - γ) + (1 - d1 - d2) / (z - δ)
    let p := (z - α) * (z - β) * (z - γ) * (z - δ)
    let Q := (a1 * a2 * ((α - β) * (α - γ) * (α - δ)) / (z - α) + b1 * b2 * ((β - α) * (β - γ) * (β - δ)) / (z - β)
      + c1 * c2 * ((γ - α) * (γ - β) * (γ - δ)) / (z - γ) + d1 * d2 * ((δ - α) * (δ - β) * (δ - γ)) / (z - δ)) / p
    let aH := a1 + b1 + c1 + d1
    let bH := a1 + b1 + c1 + d2
    let q := -(a1+b1)*(a2+b2-1)*(β-δ)^2/((α-β)*(γ-δ)) + (a1*a2*(γ-α)+(β-δ)*(-a1*a2-a1*b2+a1-a2*b1+b1))/(γ-δ)
      + (β-δ)*(a1*a2+a1*b2-a1+a2*b1+b1*b2-b1+c1*c2-d1*d2)/(α-β) - a1*a2-a1*c2+a1-a2*c1 - c1*c2*(γ-δ)/(α-β)+c1
    L1 + L ^ 2 + P * L + Q = T1 ^ 2 * ((aH * bH * T - q) / (T * (T - 1) * (T - A))) := by
  intro d2 T A T1 L L1 P p Q aH bH q
  have h1 : β - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have h1' : α - β ≠ 0 := sub_ne_zero.mpr hab
  have h2 : z - δ ≠ 0 := sub_ne_zero.mpr hzd
  have h3 : z - α ≠ 0 := sub_ne_zero.mpr hza
  have h4 : z - β ≠ 0 := sub_ne_zero.mpr hzb
  have h5 : z - γ ≠ 0 := sub_ne_zero.mpr hzc
  have h6 : γ - δ ≠ 0 := sub_ne_zero.mpr hcd
  have h7 : β - δ ≠ 0 := sub_ne_zero.mpr hbd
  have h8 : α - δ ≠ 0 := sub_ne_zero.mpr had
  have hT1' : T - 1 = (z - β) * (α - δ) / ((β - α) * (z - δ)) := by
    simp only [T]; field_simp; ring
  have hTA : T - A = (β - δ) * (z - γ) * (α - δ) / ((β - α) * (z - δ) * (γ - δ)) := by
    simp only [T, A]; field_simp; ring
  have hT : T = (z - α) * (β - δ) / ((β - α) * (z - δ)) := by
    simp only [T]; field_simp
  rw [hT1', hTA, hT]
  simp only [L, L1, P, p, Q, T1, aH, bH, q, d2]
  field_simp
  ring

end OMA.MO445490

theorem OMA.solution : type_of% @OMA.S_mo_445490.main := by
  intro α β γ δ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ hab hac had hbc hbd hcd hsum y U hU hyU hheun z hs1 hs2 hs3 hTz
  have hd2 : d₂ = 2 - (a₁ + a₂ + b₁ + b₂ + c₁ + c₂ + d₁) := by linear_combination hsum
  subst hd2
  have h01 := Complex.slitPlane_ne_zero hs1
  have h02 := Complex.slitPlane_ne_zero hs2
  have h03 := Complex.slitPlane_ne_zero hs3
  have hza : z ≠ α := by intro h; apply h01; rw [h, sub_self, zero_div]
  have hzd : z ≠ δ := by intro h; apply h01; rw [h, sub_self, div_zero]
  have hzb : z ≠ β := by intro h; apply h02; rw [h, sub_self, zero_div]
  have hzc : z ≠ γ := by intro h; apply h03; rw [h, sub_self, zero_div]
  -- derivative of the prefactor
  have hf : ∀ x, x ≠ α → x ≠ β → x ≠ γ → x ≠ δ → (x - α) / (x - δ) ∈ Complex.slitPlane →
      (x - β) / (x - δ) ∈ Complex.slitPlane → (x - γ) / (x - δ) ∈ Complex.slitPlane →
      HasDerivAt (fun x => ((x - α) / (x - δ)) ^ a₁ * ((x - β) / (x - δ)) ^ b₁ * ((x - γ) / (x - δ)) ^ c₁)
        (((x - α) / (x - δ)) ^ a₁ * ((x - β) / (x - δ)) ^ b₁ * ((x - γ) / (x - δ)) ^ c₁ *
          (a₁ / (x - α) + b₁ / (x - β) + c₁ / (x - γ) - (a₁ + b₁ + c₁) / (x - δ))) x := by
    intro x h1 h2 h3 h4 h5 h6 h7
    have e1 := OMA.MO445490.hd_pow α δ a₁ x h1 h4 h5
    have e2 := OMA.MO445490.hd_pow β δ b₁ x h2 h4 h6
    have e3 := OMA.MO445490.hd_pow γ δ c₁ x h3 h4 h7
    exact ((e1.mul e2).mul e3).congr_deriv (by simp only [Pi.mul_apply]; ring)
  have hL : ∀ x, x ≠ α → x ≠ β → x ≠ γ → x ≠ δ →
      HasDerivAt (fun x => a₁ / (x - α) + b₁ / (x - β) + c₁ / (x - γ) - (a₁ + b₁ + c₁) / (x - δ))
        (-(a₁ / (x - α) ^ 2 + b₁ / (x - β) ^ 2 + c₁ / (x - γ) ^ 2 - (a₁ + b₁ + c₁) / (x - δ) ^ 2)) x := by
    intro x h1 h2 h3 h4
    exact ((((OMA.MO445490.hd_cdiv a₁ α x h1).add (OMA.MO445490.hd_cdiv b₁ β x h2)).add (OMA.MO445490.hd_cdiv c₁ γ x h3)).sub
      (OMA.MO445490.hd_cdiv (a₁ + b₁ + c₁) δ x h4)).congr_deriv (by ring)
  have hyT : ∀ x, x ≠ δ → (x - α) / (β - α) * (β - δ) / (x - δ) ∈ U →
      HasDerivAt (fun x => y ((x - α) / (β - α) * (β - δ) / (x - δ)))
        (deriv y ((x - α) / (β - α) * (β - δ) / (x - δ)) * ((β - δ) / (β - α) * (α - δ) / (x - δ) ^ 2)) x := by
    intro x h4 hx
    exact (hyU.differentiableAt (hU.mem_nhds hx)).hasDerivAt.comp x (OMA.MO445490.hd_T α β δ x hab h4)
  have hdyT : ∀ x, x ≠ δ → (x - α) / (β - α) * (β - δ) / (x - δ) ∈ U →
      HasDerivAt (fun x => deriv y ((x - α) / (β - α) * (β - δ) / (x - δ)))
        (deriv (deriv y) ((x - α) / (β - α) * (β - δ) / (x - δ)) * ((β - δ) / (β - α) * (α - δ) / (x - δ) ^ 2)) x := by
    intro x h4 hx
    exact ((hyU.deriv hU).differentiableAt (hU.mem_nhds hx)).hasDerivAt.comp x (OMA.MO445490.hd_T α β δ x hab h4)
  have hw : ∀ x, x ≠ α → x ≠ β → x ≠ γ → x ≠ δ → (x - α) / (x - δ) ∈ Complex.slitPlane →
      (x - β) / (x - δ) ∈ Complex.slitPlane → (x - γ) / (x - δ) ∈ Complex.slitPlane →
      (x - α) / (β - α) * (β - δ) / (x - δ) ∈ U →
      HasDerivAt (fun x => ((x - α) / (x - δ)) ^ a₁ * ((x - β) / (x - δ)) ^ b₁ * ((x - γ) / (x - δ)) ^ c₁
          * y ((x - α) / (β - α) * (β - δ) / (x - δ)))
        (((x - α) / (x - δ)) ^ a₁ * ((x - β) / (x - δ)) ^ b₁ * ((x - γ) / (x - δ)) ^ c₁ *
          ((a₁ / (x - α) + b₁ / (x - β) + c₁ / (x - γ) - (a₁ + b₁ + c₁) / (x - δ))
            * y ((x - α) / (β - α) * (β - δ) / (x - δ))
            + (β - δ) / (β - α) * (α - δ) / (x - δ) ^ 2 * deriv y ((x - α) / (β - α) * (β - δ) / (x - δ)))) x := by
    intro x h1 h2 h3 h4 h5 h6 h7 h8
    exact ((hf x h1 h2 h3 h4 h5 h6 h7).mul (hyT x h4 h8)).congr_deriv (by ring)
  have hev : ∀ᶠ x in nhds z, x ≠ α ∧ x ≠ β ∧ x ≠ γ ∧ x ≠ δ ∧ (x - α) / (x - δ) ∈ Complex.slitPlane ∧
      (x - β) / (x - δ) ∈ Complex.slitPlane ∧ (x - γ) / (x - δ) ∈ Complex.slitPlane ∧
      (x - α) / (β - α) * (β - δ) / (x - δ) ∈ U := by
    have c1 := (OMA.MO445490.hd_ratio α δ z hzd).continuousAt
    have c2 := (OMA.MO445490.hd_ratio β δ z hzd).continuousAt
    have c3 := (OMA.MO445490.hd_ratio γ δ z hzd).continuousAt
    have cT := (OMA.MO445490.hd_T α β δ z hab hzd).continuousAt
    filter_upwards [eventually_ne_nhds hza, eventually_ne_nhds hzb, eventually_ne_nhds hzc,
      eventually_ne_nhds hzd, c1.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds hs1),
      c2.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds hs2),
      c3.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds hs3),
      cT.preimage_mem_nhds (hU.mem_nhds hTz)] with x h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  have hdeq : deriv (fun x => ((x - α) / (x - δ)) ^ a₁ * ((x - β) / (x - δ)) ^ b₁ * ((x - γ) / (x - δ)) ^ c₁
          * y ((x - α) / (β - α) * (β - δ) / (x - δ))) =ᶠ[nhds z]
      (fun x => ((x - α) / (x - δ)) ^ a₁ * ((x - β) / (x - δ)) ^ b₁ * ((x - γ) / (x - δ)) ^ c₁ *
          ((a₁ / (x - α) + b₁ / (x - β) + c₁ / (x - γ) - (a₁ + b₁ + c₁) / (x - δ))
            * y ((x - α) / (β - α) * (β - δ) / (x - δ))
            + (β - δ) / (β - α) * (α - δ) / (x - δ) ^ 2 * deriv y ((x - α) / (β - α) * (β - δ) / (x - δ)))) :=
    hev.mono fun x hx => (hw x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1 hx.2.2.2.2.2.1
    hx.2.2.2.2.2.2.1 hx.2.2.2.2.2.2.2).deriv
  have hw' := (hf z hza hzb hzc hzd hs1 hs2 hs3).mul
    (((hL z hza hzb hzc hzd).mul (hyT z hzd hTz)).add
      ((OMA.MO445490.hd_cdiv2 ((β - δ) / (β - α) * (α - δ)) δ z hzd).mul (hdyT z hzd hTz)))
  have hw'' : HasDerivAt (fun x => ((x - α) / (x - δ)) ^ a₁ * ((x - β) / (x - δ)) ^ b₁ * ((x - γ) / (x - δ)) ^ c₁ *
          ((a₁ / (x - α) + b₁ / (x - β) + c₁ / (x - γ) - (a₁ + b₁ + c₁) / (x - δ))
            * y ((x - α) / (β - α) * (β - δ) / (x - δ))
            + (β - δ) / (β - α) * (α - δ) / (x - δ) ^ 2 * deriv y ((x - α) / (β - α) * (β - δ) / (x - δ)))) _ z := hw'
  have hdd := hdeq.deriv_eq
  rw [hw''.deriv] at hdd
  simp only [Pi.mul_apply, Pi.add_apply] at hdd
  have hd1 := (hw z hza hzb hzc hzd hs1 hs2 hs3 hTz).deriv
  have hp : ∀ x0, deriv (OMA.S_mo_445490.pPoly α β γ δ) x0 =
      (x0 - β) * (x0 - γ) * (x0 - δ) + (x0 - α) * (x0 - γ) * (x0 - δ) + (x0 - α) * (x0 - β) * (x0 - δ)
        + (x0 - α) * (x0 - β) * (x0 - γ) := fun x0 => (OMA.MO445490.hd_p α β γ δ x0).deriv
  have hH := hheun _ hTz
  unfold OMA.S_mo_445490.heunOp OMA.S_mo_445490.qPost at hH
  unfold OMA.S_mo_445490.fuchsOp
  rw [hdd, hd1, hp α, hp β, hp γ, hp δ]
  unfold OMA.S_mo_445490.pPoly
  have e1 := OMA.MO445490.id1 α β γ δ a₁ a₂ b₁ b₂ c₁ c₂ d₁ z hab hac had hbc hbd hcd hza hzb hzc hzd
  have e2 := OMA.MO445490.id2 α β γ δ a₁ a₂ b₁ b₂ c₁ c₂ d₁ z hab hac had hbc hbd hcd hza hzb hzc hzd
  simp only [] at e1 e2
  beta_reduce
  linear_combination
    (((z - α) / (z - δ)) ^ a₁ * ((z - β) / (z - δ)) ^ b₁ * ((z - γ) / (z - δ)) ^ c₁
      * deriv y ((z - α) / (β - α) * (β - δ) / (z - δ))) * e1
    + (((z - α) / (z - δ)) ^ a₁ * ((z - β) / (z - δ)) ^ b₁ * ((z - γ) / (z - δ)) ^ c₁
      * y ((z - α) / (β - α) * (β - δ) / (z - δ))) * e2
    + (((z - α) / (z - δ)) ^ a₁ * ((z - β) / (z - δ)) ^ b₁ * ((z - γ) / (z - δ)) ^ c₁
      * ((β - δ) / (β - α) * (α - δ) / (z - δ) ^ 2) ^ 2) * hH
