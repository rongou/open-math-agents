import OMAStatements.S_mo_77454
import Mathlib

-- Problem: mo-77454
-- Upstream: https://mathoverflow.net/questions/77454
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_77454
open OMA.S_mo_77454
open Finset

private def fiberSet {n : ℕ} (c : Fin n → Fin 4) (T : Finset (Fin 4)) :
    Finset (Fin n) := univ.filter (fun x => c x ∈ T)

private theorem fiberImage {n : ℕ} {c : Fin n → Fin 4} (hc : Function.Surjective c)
    (T : Finset (Fin 4)) : (fiberSet c T).image c = T := by
  ext y
  simp only [mem_image, fiberSet, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    obtain ⟨x, rfl⟩ := hc y
    exact ⟨x, hy, rfl⟩

private theorem halfSum {n : ℕ} (c : Fin n → Fin 4) (hc : Function.Surjective c)
    (i j k l : Fin n) :
    keelHalfSum c i j k l =
    ((univ : Finset (Fin 4)).powerset.filter
      (fun T => c i ∈ T ∧ c j ∈ T ∧ c k ∉ T ∧ c l ∉ T)).sum
        (fun T => fCurveWeight T.card) := by
  classical
  unfold keelHalfSum
  rw [← Finset.sum_filter_add_sum_filter_not
    (s := univ.powerset.filter (fun S => i ∈ S ∧ j ∈ S ∧ k ∉ S ∧ l ∉ S))
    (p := fun S => S = fiberSet c (S.image c)) (f := fCurvePairing c)]
  have hz : ((univ.powerset.filter (fun S => i ∈ S ∧ j ∈ S ∧ k ∉ S ∧ l ∉ S)).filter
      (fun S => ¬ S = fiberSet c (S.image c))).sum (fCurvePairing c) = 0 := by
    apply Finset.sum_eq_zero
    intro S hS
    simp only [mem_filter] at hS
    exact if_neg hS.2
  rw [hz, add_zero]
  symm
  apply Finset.sum_bij (fun T _ => fiberSet c T)
  · intro T hT
    simp only [mem_filter, mem_powerset, subset_univ, true_and] at hT ⊢
    rw [fiberImage hc]
    exact ⟨by simpa [fiberSet] using hT, rfl⟩
  · intro T hT U hU he
    simpa only [fiberImage hc] using congrArg (fun S => S.image c) he
  · intro S hS
    simp only [mem_filter, mem_powerset, subset_univ, true_and] at hS
    refine ⟨S.image c, ?_, hS.2.symm⟩
    simp only [mem_filter, mem_powerset, subset_univ, true_and]
    have he (x : Fin n) : x ∈ S ↔ c x ∈ S.image c := by
      conv_lhs => rw [hS.2]
      simp [fiberSet]
    simpa only [← he] using hS.1
  · intro T _
    change fCurveWeight T.card = (if fiberSet c T = fiberSet c ((fiberSet c T).image c) then fCurveWeight ((fiberSet c T).image c).card else 0)
    rw [fiberImage hc, if_pos rfl]

private theorem colorIdentity (a b c d : Fin 4) :
    ((univ : Finset (Fin 4)).powerset.filter
      (fun T => a ∈ T ∧ b ∈ T ∧ c ∉ T ∧ d ∉ T)).sum
        (fun T => fCurveWeight T.card) =
    ((univ : Finset (Fin 4)).powerset.filter
      (fun T => a ∈ T ∧ c ∈ T ∧ b ∉ T ∧ d ∉ T)).sum
        (fun T => fCurveWeight T.card) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

private theorem keel_general (n : ℕ) (c : Fin n → Fin 4) (hc : Function.Surjective c)
    (i j k l : Fin n) :
    keelHalfSum c i j k l = keelHalfSum c i k j l := by
  rw [halfSum c hc, halfSum c hc]
  exact colorIdentity _ _ _ _


private def bd (a b : Fin 5) (h : a < b := by decide) : BDiv5 := ⟨(a,b), h⟩

private theorem allBD : (univ : Finset BDiv5) =
    {bd 0 1, bd 0 2, bd 0 3, bd 0 4, bd 1 2, bd 1 3, bd 1 4, bd 2 3, bd 2 4, bd 3 4} := by decide

private theorem eval_add (v w : BDiv5 → ℤ) (q : BDiv5) :
    fCurveEval5 (v + w) q = fCurveEval5 v q + fCurveEval5 w q := by
  simp only [fCurveEval5, Pi.add_apply, add_mul, sum_add_distrib]

private theorem eval_smul (z : ℤ) (v : BDiv5 → ℤ) (q : BDiv5) :
    fCurveEval5 (z • v) q = z * fCurveEval5 v q := by
  simp only [fCurveEval5, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_sum]

private def evalMap : (BDiv5 → ℤ) →ₗ[ℤ] (BDiv5 → ℤ) where
  toFun := fCurveEval5
  map_add' v w := funext (eval_add v w)
  map_smul' z v := funext (eval_smul z v)

private theorem rel_eval (a b c d : Fin 5)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (q : BDiv5) : fCurveEval5 (keelRel5 a b c d) q = 0 := by
  revert c d q
  fin_cases a <;> fin_cases b
  all_goals first | contradiction | clear hab; decide

private theorem sub_le : keelSubmodule5 ≤ evalMap.ker := by
  apply Submodule.span_le.mpr
  rintro v ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,rfl⟩
  change fCurveEval5 (keelRel5 a b c d) = 0
  funext q
  exact rel_eval a b c d hab hac had hbc hbd hcd q

private def Phi : PicM05 →ₗ[ℤ] (BDiv5 → ℤ) := keelSubmodule5.liftQ evalMap sub_le

private theorem rel_mem (a b c d : Fin 5)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    keelRel5 a b c d ∈ keelSubmodule5 :=
  Submodule.subset_span ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,rfl⟩

private def r01 := keelRel5 1 0 2 4
private def r02 := keelRel5 2 0 1 4
private def r03 := keelRel5 0 3 1 4
private def r13 := keelRel5 1 3 2 4
private def r23 := keelRel5 2 3 1 4

private def elim (v : BDiv5 → ℤ) : BDiv5 → ℤ :=
    (v (bd 0 1) + v (bd 0 3)) • r01 + v (bd 0 2) • r02 +
    v (bd 0 3) • r03 + v (bd 1 3) • r13 + v (bd 2 3) • r23

private theorem elim_mem (v : BDiv5 → ℤ) : elim v ∈ keelSubmodule5 := by
  have h01 : r01 ∈ keelSubmodule5 := rel_mem _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h02 : r02 ∈ keelSubmodule5 := rel_mem _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h03 : r03 ∈ keelSubmodule5 := rel_mem _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h13 : r13 ∈ keelSubmodule5 := rel_mem _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h23 : r23 ∈ keelSubmodule5 := rel_mem _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  unfold elim
  exact keelSubmodule5.add_mem (keelSubmodule5.add_mem (keelSubmodule5.add_mem
    (keelSubmodule5.add_mem (keelSubmodule5.smul_mem _ h01) (keelSubmodule5.smul_mem _ h02))
    (keelSubmodule5.smul_mem _ h03)) (keelSubmodule5.smul_mem _ h13)) (keelSubmodule5.smul_mem _ h23)


private theorem eval_five_mem (v : BDiv5 → ℤ)
    (h04 : fCurveEval5 v (bd 0 4) = 0)
    (h14 : fCurveEval5 v (bd 1 4) = 0)
    (h24 : fCurveEval5 v (bd 2 4) = 0)
    (h34 : fCurveEval5 v (bd 3 4) = 0)
    (h12 : fCurveEval5 v (bd 1 2) = 0) :
    v ∈ keelSubmodule5 := by
  have he : v = elim v := by
    funext p
    have hp : p ∈ (univ : Finset BDiv5) := mem_univ _
    rw [allBD] at hp
    simp only [mem_insert, mem_singleton] at hp
    simp +decide [fCurveEval5, allBD, intMatrix5, bd] at h04 h14 h24 h34 h12
    rcases hp with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp <;>
      subst p <;>
      simp +decide [elim, r01, r02, r03, r13, r23, keelRel5, bdivIndicator, bd] <;>
      omega
  rw [he]
  exact elim_mem v

private theorem eval_zero_mem (v : BDiv5 → ℤ) (h : fCurveEval5 v = 0) :
    v ∈ keelSubmodule5 :=
  eval_five_mem v (congrFun h _) (congrFun h _) (congrFun h _) (congrFun h _) (congrFun h _)

private theorem Phi_inj : Function.Injective Phi := by
  intro x y h
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ y
  apply (Submodule.Quotient.eq _).mpr
  apply eval_zero_mem
  change evalMap (v - w) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr h

private def coord (v : BDiv5 → ℤ) : Fin 5 → ℤ :=
  Fin.cases (v (bd 0 4) + v (bd 3 4) + v (bd 1 2))
    (fun i => v ⟨(i.castSucc, 4), i.isLt⟩)

private def coordLin : (BDiv5 → ℤ) →ₗ[ℤ] (Fin 5 → ℤ) where
  toFun := coord
  map_add' v w := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [coord]; ring
    · rfl
  map_smul' z v := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [coord, mul_add]
    · rfl

private def PsiMap : PicM05 →ₗ[ℤ] (Fin 5 → ℤ) := coordLin.comp Phi

private theorem Psi_inj : Function.Injective PsiMap := by
  intro x y h
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have hz : PsiMap (Submodule.Quotient.mk (v - w)) = 0 := by
    change (PsiMap.comp keelSubmodule5.mkQ) (v - w) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr h
  change coord (fCurveEval5 (v - w)) = 0 at hz
  have h0 := congrFun hz 0
  have h1 := congrFun hz 1
  have h2 := congrFun hz 2
  have h3 := congrFun hz 3
  have h4 := congrFun hz 4
  change fCurveEval5 (v - w) (bd 0 4) + fCurveEval5 (v - w) (bd 3 4) +
    fCurveEval5 (v - w) (bd 1 2) = 0 at h0
  change fCurveEval5 (v - w) (bd 0 4) = 0 at h1
  change fCurveEval5 (v - w) (bd 1 4) = 0 at h2
  change fCurveEval5 (v - w) (bd 2 4) = 0 at h3
  change fCurveEval5 (v - w) (bd 3 4) = 0 at h4
  apply (Submodule.Quotient.eq _).mpr
  exact eval_five_mem _ h1 h2 h3 h4 (by omega)

private def basisVec : Fin 5 → (BDiv5 → ℤ) :=
  Fin.cases kapranovH5 (fun i => -bdivIndicator i.castSucc 4)

private theorem basis_eval (i j : Fin 5) :
    coord (fCurveEval5 (basisVec i)) j = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> decide

private theorem Psi_surj : Function.Surjective PsiMap := by
  intro x
  refine ⟨∑ i : Fin 5, x i • Submodule.Quotient.mk (basisVec i), ?_⟩
  rw [map_sum]
  funext j
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change (∑ i : Fin 5, x i * coord (fCurveEval5 (basisVec i)) j) = x j
  simp [basis_eval]

private noncomputable def Psi : PicM05 ≃ₗ[ℤ] (Fin 5 → ℤ) :=
  LinearEquiv.ofBijective PsiMap ⟨Psi_inj, Psi_surj⟩

private theorem H_distinct :
    Submodule.Quotient.mk (p := keelSubmodule5) kapranovH5 ≠
      Submodule.Quotient.mk (p := keelSubmodule5) (kapranovH5 + bdivIndicator 0 4) := by
  intro h
  have he := congrArg (fun x => Phi x (bd 0 4)) h
  change fCurveEval5 kapranovH5 (bd 0 4) =
    fCurveEval5 (kapranovH5 + bdivIndicator 0 4) (bd 0 4) at he
  have hn : fCurveEval5 kapranovH5 (bd 0 4) ≠
    fCurveEval5 (kapranovH5 + bdivIndicator 0 4) (bd 0 4) := by decide
  exact hn he


private abbrev sameFiber (q : BDiv5) (x y : Fin 5) : Prop :=
  x = y ∨ (x = q.1.1 ∧ y = q.1.2) ∨ (x = q.1.2 ∧ y = q.1.1)

private theorem sameFiber_iff (q : BDiv5) (c : Fin 5 → Fin 4)
    (hc : Function.Surjective c) (hq : c q.1.1 = c q.1.2) (x y : Fin 5) :
    c x = c y ↔ sameFiber q x y := by
  have hne : q.1.1 ≠ q.1.2 := ne_of_lt q.2
  let s := (univ : Finset (Fin 5)).erase q.1.2
  have hs : s.image c = univ := by
    apply eq_univ_of_forall
    intro z
    obtain ⟨w, rfl⟩ := hc z
    by_cases hw : w = q.1.2
    · subst w
      exact mem_image.mpr ⟨q.1.1, by simp [s, hne], hq⟩
    · exact mem_image.mpr ⟨w, by simp [s, hw], rfl⟩
  have hcard : (s.image c).card = s.card := by
    rw [hs]
    simp [s]
  have hi := injOn_of_card_image_eq hcard
  constructor
  · intro h
    by_cases hx : x = q.1.2
    · subst x
      by_cases hy : y = q.1.2
      · exact Or.inl hy.symm
      · have he := hi (show q.1.1 ∈ s by simp [s, hne])
          (show y ∈ s by simp [s, hy]) (hq.trans h)
        exact Or.inr (Or.inr ⟨rfl, he.symm⟩)
    · by_cases hy : y = q.1.2
      · subst y
        have he := hi (show x ∈ s by simp [s, hx])
          (show q.1.1 ∈ s by simp [s, hne]) (h.trans hq.symm)
        exact Or.inr (Or.inl ⟨he, rfl⟩)
      · exact Or.inl (hi (show x ∈ s by simp [s, hx]) (show y ∈ s by simp [s, hy]) h)
  · rintro (rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · rfl
    · exact hq
    · exact hq.symm

private theorem finiteSpecialization (p q : BDiv5) :
    (if (∀ x : Fin 5, (x = p.1.1 ∨ x = p.1.2) ↔
        sameFiber q x p.1.1 ∨ sameFiber q x p.1.2)
      then fCurveWeight (if sameFiber q p.1.1 p.1.2 then 1 else 2) else 0)
      = intMatrix5 p q := by
  fin_cases p <;> fin_cases q <;> decide

private theorem specialization (p q : BDiv5) (c : Fin 5 → Fin 4)
    (hc : Function.Surjective c) (hq : c q.1.1 = c q.1.2) :
    fCurvePairing c ({p.1.1, p.1.2} : Finset (Fin 5)) = intMatrix5 p q := by
  have hsat : ({p.1.1, p.1.2} : Finset (Fin 5)) =
      univ.filter (fun x => c x ∈ ({p.1.1, p.1.2} : Finset (Fin 5)).image c) ↔
      (∀ x : Fin 5, (x = p.1.1 ∨ x = p.1.2) ↔
        sameFiber q x p.1.1 ∨ sameFiber q x p.1.2) := by
    rw [Finset.ext_iff]
    simp only [mem_insert, mem_singleton, mem_filter, mem_univ, true_and,
      image_insert, image_singleton, sameFiber_iff q c hc hq]
  have hcard : (({p.1.1, p.1.2} : Finset (Fin 5)).image c).card =
      if sameFiber q p.1.1 p.1.2 then 1 else 2 := by
    rw [image_insert, image_singleton]
    by_cases he : c p.1.1 = c p.1.2
    · have hf := (sameFiber_iff q c hc hq _ _).mp he
      simp [he, hf]
    · have hf : ¬ sameFiber q p.1.1 p.1.2 := fun h => he ((sameFiber_iff q c hc hq _ _).mpr h)
      simp [he, hf]
  unfold fCurvePairing
  rw [hcard]
  simp only [hsat]
  exact finiteSpecialization p q

end OMA.Aux_mo_77454

open OMA.S_mo_77454 OMA.Aux_mo_77454 in
theorem OMA.solution : type_of% @OMA.S_mo_77454.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n c hc i j k l _ _ _ _ _ _
    exact keel_general n c hc i j k l
  · exact ⟨Phi, fun _ => rfl, Phi_inj⟩
  · refine ⟨Psi, fun v => ⟨rfl, fun i => ?_⟩⟩
    rfl
  · refine ⟨H_distinct, ?_, ?_, ?_⟩
    · decide
    · decide
    · decide
  · exact specialization
