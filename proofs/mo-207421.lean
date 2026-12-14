import OMAStatements.S_mo_207421
import Mathlib

open Set Filter Topology

private lemma cramer (a b c A B C x y : ℝ) (hd : a * B - A * b ≠ 0) :
    (a*x+b*y+c=0 ∧ A*x+B*y+C=0) ↔
      x = (b*C-B*c)/(a*B-A*b) ∧ y = (A*c-a*C)/(a*B-A*b) := by
  rw [eq_div_iff hd, eq_div_iff hd]
  exact ⟨fun ⟨h,g⟩ => ⟨by linear_combination B*h-b*g, by linear_combination a*g-A*h⟩,
    fun ⟨h,g⟩ => ⟨mul_right_cancel₀ hd (by linear_combination a*h+b*g),
      mul_right_cancel₀ hd (by linear_combination A*h+B*g)⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_207421.main := by
  intro I _ _ a b c A B C h hA hB hC _ D R K dense
  have ca : Continuous (fun t : I => a t) := ContinuousOn.restrict fun t ht => (h t ht).1.continuousWithinAt
  have cb : Continuous (fun t : I => b t) := ContinuousOn.restrict fun t ht => (h t ht).2.1.continuousWithinAt
  have cc : Continuous (fun t : I => c t) := ContinuousOn.restrict fun t ht => (h t ht).2.2.continuousWithinAt
  have cA : Continuous (fun t : I => A t) := hA.restrict
  have cB : Continuous (fun t : I => B t) := hB.restrict
  have cC : Continuous (fun t : I => C t) := hC.restrict
  have cD : Continuous D := (ca.mul cB).sub (cA.mul cb)
  have cK : Continuous K := by
    have v : Continuous (Subtype.val : R → I) := continuous_subtype_val
    exact ((((cb.mul cC).sub (cB.mul cc)).comp v).div (cD.comp v) (·.property)).prodMk
      ((((cA.mul cc).sub (ca.mul cC)).comp v).div (cD.comp v) (·.property))
  have eqK (E : I → ℝ × ℝ) (t : R) :
      (a t.val * (E t.val).1 + b t.val * (E t.val).2 + c t.val = 0 ∧
       A t.val * (E t.val).1 + B t.val * (E t.val).2 + C t.val = 0) ↔ E t.val = K t := by
    rw [cramer _ _ _ _ _ _ _ _ t.property, Prod.ext_iff]
  constructor
  · rintro ⟨E, ⟨cE,hE⟩, _⟩ t _
    refine ⟨E t, ?_⟩
    rw [← funext (fun r : R => (eqK E r).mp (hE r.val))]
    exact cE.continuousAt.tendsto.comp tendsto_comap
  · intro limits
    have di := dense.isDenseInducing_val
    let E := di.extend K
    have cE : Continuous E := by
      apply di.continuous_extend
      intro t
      by_cases ht : D t = 0
      · exact limits t ht
      · let r : R := ⟨t,ht⟩
        exact ⟨K r, (Topology.IsInducing.subtypeVal.nhds_eq_comap r) ▸ cK.continuousAt (x := r)⟩
    have onR : ∀ r : R, E r.val = K r := di.extend_eq cK
    have vanish (u v w : I → ℝ) (hu : Continuous u) (hv : Continuous v) (hw : Continuous w)
        (hr : ∀ r : R, u r.val * (E r.val).1 + v r.val * (E r.val).2 + w r.val = 0) :
        ∀ t, u t * (E t).1 + v t * (E t).2 + w t = 0 :=
      fun t => congrFun (di.dense.equalizer (((hu.mul cE.fst).add (hv.mul cE.snd)).add hw) continuous_const (funext hr)) t
    refine ⟨E, ⟨cE, fun t => ⟨?_, ?_⟩⟩, ?_⟩
    · exact vanish _ _ _ ca cb cc (fun r => ((eqK E r).mpr (onR r)).1) t
    · exact vanish _ _ _ cA cB cC (fun r => ((eqK E r).mpr (onR r)).2) t
    · rintro F ⟨cF,hF⟩
      exact di.dense.equalizer cF cE (funext fun r => ((eqK F r).mp (hF r.val)).trans (onR r).symm)
