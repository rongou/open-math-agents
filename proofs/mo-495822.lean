import OMAStatements.S_mo_495822

open OMA.S_mo_495822
open scoped unitInterval

namespace OMA.P_mo_495822

theorem lift_homotopic {X : Type} [TopologicalSpace X]
    (p r : C(X, AddCircle (1 : ℝ))) (u : C(X, ℝ))
    (h : ∀ x, p x - r x = (u x : AddCircle (1 : ℝ))) : p.Homotopic r := by
  refine ⟨{ toFun := fun z => (((1 - (z.1 : ℝ)) * u z.2 : ℝ) : AddCircle (1 : ℝ)) + r z.2
            continuous_toFun := ?_
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · exact ((AddCircle.continuous_mk' (1 : ℝ)).comp
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (u.continuous.comp continuous_snd))).add (r.continuous.comp continuous_snd)
  · intro x
    change (((1 - 0) * u x : ℝ) : AddCircle (1 : ℝ)) + r x = p x
    rw [sub_zero, one_mul, ← h x, sub_add_cancel]
  · intro x
    change (((1 - 1) * u x : ℝ) : AddCircle (1 : ℝ)) + r x = r x
    rw [sub_self, zero_mul, AddCircle.coe_zero, zero_add]

def glue {Y W V Z : Type} [TopologicalSpace W] [TopologicalSpace V]
    [TopologicalSpace Z] {b : Y → W} {c : Y → V}
    (l : W → Z) (r : V → Z) (hl : Continuous l) (hr : Continuous r)
    (h : ∀ y, l (b y) = r (c y)) : C(JoinSpace b c, Z) where
  toFun := Quot.lift (Sum.elim l r) (by rintro _ _ ⟨y, rfl, rfl⟩; exact h y)
  continuous_toFun := continuous_quot_lift _ (hl.sumElim hr)

def descend {M Z : Type} [TopologicalSpace M] [TopologicalSpace Z]
    {f : M ≃ₜ M} (F : C(M × I, Z)) (h : ∀ x, F (x, 0) = F (f x, 1)) :
    C(Torus f, Z) where
  toFun := Quot.lift F (by rintro _ _ ⟨x, rfl, rfl⟩; exact h x)
  continuous_toFun := continuous_quot_lift _ F.continuous

theorem seam_eq {Y W V : Type} (b : Y → W) (c : Y → V) (y : Y) :
    left b c (b y) = right b c (c y) := Quot.sound ⟨y, rfl, rfl⟩

end OMA.P_mo_495822

open OMA.P_mo_495822

theorem OMA.solution : type_of% @OMA.S_mo_495822.main := by
  refine ⟨?_, fun X _ p r u h => lift_homotopic p r u h⟩
  intro M N W V _ _ _ _ f g a b c d A B e ha hd hc hb hea heb
  have hleft : Continuous (left b c) := continuous_quot_mk.comp continuous_inl
  have hright : Continuous (right b c) := continuous_quot_mk.comp continuous_inr
  have hW : Continuous (fun w => B (right d a (e w))) :=
    B.continuous.comp ((continuous_quot_mk.comp continuous_inr).comp e.continuous)
  have hV : Continuous (fun v => B (left d a v)) :=
    B.continuous.comp (continuous_quot_mk.comp continuous_inl)
  have hq : Continuous (q g) := continuous_quot_mk
  have hB (x : M) : B (right d a (e (a x))) = B (left d a (d (f x))) := by
    rw [hea x, seam_eq d a (f x)]
  constructor
  · let F := glue (fun w => q g (B (right d a (e w))))
        (fun v => q g (B (left d a v))) (hq.comp hW) (hq.comp hV) (by
          intro y
          rw [heb y, hb (g y), hc y]
          exact (Quot.sound (r := ends g) ⟨y, rfl, rfl⟩).symm)
    let G : C(M × I, Torus g) := ⟨fun z => F (A.symm z), F.continuous.comp A.symm.continuous⟩
    have hG (x : M) : G (x, 0) = G (f x, 1) := by
      change F (A.symm (x, 0)) = F (A.symm (f x, 1))
      rw [← ha x, ← hd (f x)]
      simp only [A.symm_apply_apply]
      exact congrArg (q g) (hB x)
    refine ⟨descend G hG, ?_, ?_⟩
    · intro w
      change F (A.symm (A (left b c w))) = _
      rw [A.symm_apply_apply]
      rfl
    · intro v
      change F (A.symm (A (right b c v))) = _
      rw [A.symm_apply_apply]
      rfl
  · intro k kw kv
    let F := glue
      (fun w => ((B (right d a (e w))).2 : ℝ) - (A (left b c w)).2)
      (fun v => ((B (left d a v)).2 : ℝ) + 1 - (A (right b c v)).2)
      ((continuous_subtype_val.comp hW.snd).sub
        (continuous_subtype_val.comp (A.continuous.comp hleft).snd))
      (((continuous_subtype_val.comp hV.snd).add continuous_const).sub
        (continuous_subtype_val.comp (A.continuous.comp hright).snd))
      (by
        intro y
        rw [heb y, hb (g y), hc y, seam_eq b c y]
        change 1 - _ = (0 : ℝ) + 1 - _
        rw [zero_add])
    let G : C(M × I, ℝ) := ⟨fun z => F (A.symm z), F.continuous.comp A.symm.continuous⟩
    have hG (x : M) : G (x, 0) = G (f x, 1) := by
      change F (A.symm (x, 0)) = F (A.symm (f x, 1))
      conv_lhs => rw [← ha x, A.symm_apply_apply]
      conv_rhs => rw [← hd (f x), A.symm_apply_apply]
      change ((B (right d a (e (a x)))).2 : ℝ) - (A (left b c (a x))).2 =
        ((B (left d a (d (f x)))).2 : ℝ) + 1 - (A (right b c (d (f x)))).2
      rw [ha x, hd (f x), hB x]
      change _ - (0 : ℝ) = _ + 1 - (1 : ℝ)
      rw [sub_zero, add_sub_cancel_right]
    apply lift_homotopic _ _ (descend G hG)
    intro t
    induction t using Quot.inductionOn with
    | _ z =>
      obtain ⟨s, rfl⟩ := A.surjective z
      induction s using Quot.inductionOn with
      | _ s =>
        cases s with
        | inl w =>
          change proj g (k (q f (A (left b c w)))) - proj f (q f (A (left b c w))) =
            (F (A.symm (A (left b c w))) : AddCircle (1 : ℝ))
          rw [kw, A.symm_apply_apply]
          exact (AddCircle.coe_sub (1 : ℝ) _ _).symm
        | inr v =>
          change proj g (k (q f (A (right b c v)))) - proj f (q f (A (right b c v))) =
            (F (A.symm (A (right b c v))) : AddCircle (1 : ℝ))
          rw [kv, A.symm_apply_apply]
          change _ = ((((B (left d a v)).2 : ℝ) + 1 - (A (right b c v)).2 : ℝ) : AddCircle (1 : ℝ))
          rw [AddCircle.coe_sub, AddCircle.coe_add_period]
          rfl
