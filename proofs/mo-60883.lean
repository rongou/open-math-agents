import OMAStatements.S_mo_60883
import Mathlib

/-!
The hypothesis forces the centered coordinates to be nowhere zero on the chart preimage.
Indeed, if both germs `a`, `b` lie in the kernel of the evaluation ring homomorphism
`ev : R → ℂ` of the stalk `R`, then `R² / R (-b, a)` is not isomorphic to `R`: writing
`r1, r2` for the images of the two basis vectors under an isomorphism `φ`, the vector
`(r2, -r1)` is killed, hence is a multiple of `(-b, a)`, so `ev r1 = ev r2 = 0`, while
surjectivity gives `s r1 + t r2 = 1`. So the line spanned by the centered coordinates is a
smooth lift, with the coordinates themselves as a nonvanishing smooth representative.
-/

open scoped Manifold ContDiff in
theorem OMA.solution : type_of% @OMA.S_mo_60883.main := by
  intro d M N _ _ _ _ _ _ _ _ _ _ p f hf h
  have key : ∀ (R : Type) [CommRing R] (a b : R) (ev : R →+* ℂ), ev a = 0 → ev b = 0 →
      (OMA.S_mo_60883.PullbackIdealStalk a b ≃ₗ[R] R) → False := by
    intro R _ a b ev ha hb φ
    have hL : ∃ r1 r2 : R, ∀ x y : R,
        φ ((Submodule.span R {((-b, a) : R × R)}).mkQ (x, y)) = x * r1 + y * r2 := by
      refine ⟨φ ((Submodule.span R {((-b, a) : R × R)}).mkQ (1, 0)),
        φ ((Submodule.span R {((-b, a) : R × R)}).mkQ (0, 1)), fun x y => ?_⟩
      have hxy : ((x, y) : R × R) = x • ((1, 0) : R × R) + y • ((0, 1) : R × R) :=
        Prod.ext (by simp) (by simp)
      rw [hxy, map_add, map_smul, map_smul, map_add, map_smul, map_smul, smul_eq_mul,
        smul_eq_mul]
    obtain ⟨r1, r2, hL⟩ := hL
    have h0 : φ ((Submodule.span R {((-b, a) : R × R)}).mkQ (r2, -r1)) = 0 := by
      rw [hL]
      ring
    have hmem : ((r2, -r1) : R × R) ∈ Submodule.span R {((-b, a) : R × R)} :=
      (Submodule.Quotient.mk_eq_zero _).1 (φ.map_eq_zero_iff.1 h0)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
    have h1 : c * -b = r2 := congrArg Prod.fst hc
    have h2 : c * a = -r1 := congrArg Prod.snd hc
    have e2 : ev r2 = 0 := by
      rw [← h1, map_mul, map_neg, hb, neg_zero, mul_zero]
    have e1 : ev r1 = 0 := by
      have h3 : r1 = -(c * a) := by rw [h2, neg_neg]
      rw [h3, map_neg, map_mul, ha, mul_zero, neg_zero]
    obtain ⟨q, hq⟩ := φ.surjective 1
    obtain ⟨⟨s, t⟩, rfl⟩ := Submodule.mkQ_surjective _ q
    rw [hL] at hq
    have h4 := congrArg ev hq
    rw [map_add, map_mul, map_mul, e1, e2, mul_zero, mul_zero, add_zero, map_one] at h4
    exact zero_ne_one h4
  have hne : ∀ x : OMA.S_mo_60883.chartPreimage p f hf.1,
      OMA.S_mo_60883.centeredCoordinates p f x ≠ 0 := by
    intro x h0
    obtain ⟨φ⟩ := h x
    refine key _ _ _
      (smoothSheafCommRing.eval (OMA.S_mo_60883.realModel d) 𝓘(ℝ, ℂ) M ℂ (x : M)) ?_ ?_ φ
    · refine Eq.trans (smoothSheafCommRing.eval_germ _ (x : M) x.2 _) ?_
      exact congrArg Prod.fst h0
    · refine Eq.trans (smoothSheafCommRing.eval_germ _ (x : M) x.2 _) ?_
      exact congrArg Prod.snd h0
  change ∃ line : OMA.S_mo_60883.chartPreimage p f hf.1 → Submodule ℂ (ℂ × ℂ), _
  refine ⟨fun x => Submodule.span ℂ {OMA.S_mo_60883.centeredCoordinates p f x},
    fun x => Submodule.mem_span_singleton_self _, fun x => ⟨⊤, trivial, ?_⟩⟩
  refine ⟨⟨fun y => OMA.S_mo_60883.centeredCoordinates p f y.1, ?_⟩,
    fun y => ⟨hne y.1, rfl⟩⟩
  exact (OMA.S_mo_60883.smoothCenteredCoordinates p f hf).contMDiff.comp contMDiff_subtype_val
