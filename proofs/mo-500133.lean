import OMAStatements.S_mo_500133
import Mathlib
open OMA.S_mo_500133 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_500133.main := by
  intro K _ _ _
  classical
  rintro ⟨F, A, hinj, hmul⟩
  let p : P K := ∑ i : Fin 4, X i ^ 3
  have hp : p.IsHomogeneous 3 := by
    apply IsHomogeneous.sum
    intro i hi
    exact (isHomogeneous_X K i).pow 3
  let f : SmoothCubic K := ⟨p, hp, by
    intro v hv _
    have hn : ∃ i, v i ≠ 0 := by
      by_contra! h
      exact hv (funext h)
    obtain ⟨i, hi⟩ := hn
    refine ⟨i, ?_⟩
    have hd : pderiv i p = 3 * X i ^ 2 := by
      simp [p, map_sum, pderiv_X, Pi.single_apply, mul_ite, Finset.sum_ite_eq']
    rw [hd]
    simp [hi]⟩
  let mk (s : Equiv.Perm (Fin 4)) : CubicArrow f f :=
    ⟨LinearEquiv.funCongrLeft K K s, 1, by
      intro v
      simp only [f, p, map_sum, map_pow, eval_X, Units.val_one, one_mul]
      exact Equiv.sum_comp s (fun i => v i ^ 3)⟩
  let s : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let t : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  let T := mk s
  let U := mk t
  let W := mk (Equiv.trans t s)
  let Z := mk (Equiv.trans s t)
  have hw : W.val = T.val.trans U.val := by ext v i; rfl
  have hz : Z.val = U.val.trans T.val := by ext v i; rfl
  have he : A f f W = A f f Z := by
    apply Subtype.ext
    rw [hmul f T U W hw, hmul f U T Z hz, mul_comm]
  obtain ⟨c, hc⟩ := hinj f f W Z he
  let v : V K := fun i => if i = 1 then 1 else 0
  have h := congrFun (hc v) 0
  change v (s (t 0)) = (c : K) * v (t (s 0)) at h
  simpa [v, show s (t 0) = 1 by decide, show t (s 0) ≠ 1 by decide] using h
