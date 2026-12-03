import OMAStatements.S_mo_355513
namespace FelixPoncelet
open OMA.S_mo_355513
open Coeff
noncomputable section

variable (q : Coeff)
private theorem discr (s : ℂ) :
    q.N s ^ 2 - 4*q.L s*q.M s = q.h*s^3+q.I*s^2+q.J*s+q.K := by
  unfold N L M h I J K
  ring

private theorem eq_scaled (hh : q.h ≠ 0) (s v : ℂ) :
    q.cubic.toAffine.Equation (q.h*s) (q.h*v) ↔ v^2 = q.N s^2 - 4*q.L s*q.M s := by
  rw [q.cubic.toAffine.equation_iff, discr]
  change (q.h*v)^2 + 0*(q.h*s)*(q.h*v) + 0*(q.h*v) =
    (q.h*s)^3 + q.I*(q.h*s)^2 + (q.h*q.J)*(q.h*s) + q.h^2*q.K ↔ _
  constructor
  · intro he
    apply (mul_right_inj' (pow_ne_zero 2 hh)).mp
    linear_combination he
  · intro he
    linear_combination q.h^2*he

private theorem finite_identity (s t : ℂ) (ht : q.L s*t^2 + q.N s*t + q.M s = 0) :
    (2*q.L s*t+q.N s)^2 = q.N s^2 - 4*q.L s*q.M s := by
  linear_combination 4*q.L s * ht

private theorem back_point (hh : q.h ≠ 0) (P : q.cubic.toAffine.Point) :
    q.incident (q.decode P) ∧ q.encode (q.decode P) = q.coords P := by
  cases P with
  | zero => exact ⟨rfl,rfl⟩
  | some x y hp =>
    let s := x/q.h
    let v := y/q.h
    have hx : q.h*s=x := by dsimp [s]; field_simp
    have hy : q.h*v=y := by dsimp [v]; field_simp
    have hv : v^2 = q.N s^2 - 4*q.L s*q.M s :=
      (eq_scaled q hh s v).mp (hx ▸ hy ▸ hp.1)
    change q.incident (some s, _) ∧ q.encode (some s, _) = some (x,y)
    by_cases hl : q.L s ≠ 0
    · simp only [show x/q.h=s from rfl, show y/q.h=v from rfl, if_pos hl, incident, encode]
      refine ⟨?_, ?_⟩
      · field_simp
        linear_combination hv
      · have ht : 2*q.L s*((v-q.N s)/(2*q.L s))+q.N s=v := by field_simp; ring
        rw [ht, hx, hy]
    · have hz : q.L s=0 := not_ne_iff.mp hl
      have hv2 : v=q.N s ∨ v= -q.N s := by
        apply sq_eq_sq_iff_eq_or_eq_neg.mp
        simpa [hz] using hv
      by_cases hvn : v= -q.N s
      · simp only [show x/q.h=s from rfl, show y/q.h=v from rfl, if_neg hl, if_pos hvn,
          incident, encode]
        refine ⟨hz, ?_⟩
        rw [← hx, ← hy, hvn, mul_neg]
      · have hpos := hv2.resolve_right hvn
        have hn : q.N s≠0 := by intro he; apply hvn; simp [hpos,he]
        simp only [show x/q.h=s from rfl, show y/q.h=v from rfl, if_neg hl, if_neg hvn,
          incident, encode]
        simp only [hz, mul_zero, zero_mul, zero_add]
        refine ⟨?_, ?_⟩
        · field_simp; ring
        · rw [hx, ← hy, hpos]

private theorem from_flag [q.cubic.IsElliptic] (hh : q.h ≠ 0)
    (hf : ∀ s, q.L s = 0 → q.N s = 0 → q.M s ≠ 0)
    (z : FlagCoord) (hz : q.incident z) :
    ∃ P : q.cubic.toAffine.Point, q.coords P = q.encode z ∧ q.decode P = z := by
  rcases z with ⟨_|s, _|t⟩
  · exact ⟨.zero,rfl,rfl⟩
  · cases hz
  · change q.L s = 0 at hz
    have hv : (-q.N s)^2 = q.N s^2-4*q.L s*q.M s := by rw [hz]; ring
    have he := (eq_scaled q hh s (-q.N s)).mpr hv
    let P : q.cubic.toAffine.Point := .mk he
    refine ⟨P, ?_, ?_⟩
    · change some (_, q.h * -q.N s) = some (_, -(q.h*q.N s))
      rw [mul_neg]
    · have hs : q.h*s/q.h=s := by field_simp
      have hv' : q.h*(-q.N s)/q.h= -q.N s := by field_simp
      simp only [P, WeierstrassCurve.Affine.Point.mk, decode, hs, hv']
      simp [hz]
  · change q.L s*t^2 + q.N s*t + q.M s = 0 at hz
    let v := 2*q.L s*t+q.N s
    have he := (eq_scaled q hh s v).mpr (finite_identity q s t hz)
    let P : q.cubic.toAffine.Point := .mk he
    refine ⟨P,rfl,?_⟩
    have hs : q.h*s/q.h=s := by field_simp
    have hv : q.h*v/q.h=v := by field_simp
    simp only [P, WeierstrassCurve.Affine.Point.mk, decode, hs, hv]
    by_cases hl : q.L s ≠ 0
    · simp only [if_pos hl, Prod.mk.injEq, true_and, Option.some.injEq]
      dsimp [v]
      field_simp
      ring
    · have h0 := not_ne_iff.mp hl
      have hn : q.N s ≠ 0 := by
        intro hn
        apply hf s h0 hn
        simpa [h0, hn] using hz
      have hv' : v ≠ -q.N s := by
        dsimp [v]; rw [h0]; simp only [mul_zero,zero_mul,zero_add]
        intro hn'; apply hn; linear_combination hn'/2
      simp only [if_neg hl, if_neg hv', Prod.mk.injEq, true_and, Option.some.injEq]
      field_simp
      rw [h0] at hz
      linear_combination -hz

private theorem coords_inj : Function.Injective q.coords := by
  intro p r he
  cases p <;> cases r <;> simp_all [coords]

end
end FelixPoncelet

open OMA.S_mo_355513 FelixPoncelet in
theorem OMA.solution : type_of% @OMA.S_mo_355513.main := by
  classical
  intro q inst ha he hf
  have hh : q.h ≠ 0 := by simp [Coeff.h, ha, he]
  let E : {z : Coeff.FlagCoord // q.incident z} ≃ q.cubic.toAffine.Point :=
    { toFun := fun z => (from_flag q hh hf z.1 z.2).choose
      invFun := fun P => ⟨q.decode P,(back_point q hh P).1⟩
      left_inv := fun z => Subtype.ext (from_flag q hh hf z.1 z.2).choose_spec.2
      right_inv := fun P => coords_inj q <|
        (from_flag q hh hf _ (back_point q hh P).1).choose_spec.1.trans (back_point q hh P).2 }
  refine ⟨E, fun z => (from_flag q hh hf z.1 z.2).choose_spec.1, fun _ => rfl, ?_⟩
  intro z₁ z₂ z₃
  let P := E z₁ - E z₂ + E z₃
  have hch : third q (third q (E z₁) (E z₃)) (E z₂) = P := by
    unfold third P
    abel
  dsimp only
  rw [hch]
  refine ⟨(back_point q hh P).1, (back_point q hh P).2, ?_⟩
  intro z hz hrep
  obtain ⟨Q, hQ, hback⟩ := from_flag q hh hf z hz
  have hqp : Q=P := coords_inj q (hQ.trans hrep)
  exact hback.symm.trans (congrArg q.decode hqp)
