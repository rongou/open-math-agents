import OMAStatements.S_mo_317687
import Mathlib

namespace OMA.P317687

lemma X_ne_C (c : ℚ) : (RatFunc.X : RatFunc ℚ) ≠ RatFunc.C c := by
  intro h
  have := congrArg RatFunc.intDegree h
  rw [RatFunc.intDegree_X, RatFunc.intDegree_C] at this
  exact one_ne_zero this

lemma ne_negX : ¬∃ c, (-RatFunc.X : RatFunc ℚ) = RatFunc.C c := by
  rintro ⟨c, hc⟩
  apply X_ne_C (-c)
  rw [map_neg, ← hc, neg_neg]

lemma ne_twoX : ¬∃ c, (2 - RatFunc.X : RatFunc ℚ) = RatFunc.C c := by
  rintro ⟨c, hc⟩
  apply X_ne_C (2 - c)
  rw [map_sub, ← hc, map_ofNat]
  ring

noncomputable def E (q : RatFunc ℚ) (h : ¬∃ c, q = RatFunc.C c) :=
  @RatFunc.algEquivOfTranscendental ℚ (RatFunc ℚ) _ _ (RatFunc.instAlgebraOfPolynomial ℚ ℚ) q
      (RatFunc.transcendental_of_ne_C q h)

noncomputable def sub (q : RatFunc ℚ) (h : ¬∃ c, q = RatFunc.C c) :
    RatFunc ℚ →+* RatFunc ℚ where
  toFun x := ((E q h x : _) : RatFunc ℚ)
  map_one' := by rw [map_one]; rfl
  map_mul' x y := by rw [map_mul]; rfl
  map_zero' := by rw [map_zero]; rfl
  map_add' x y := by rw [map_add]; rfl

lemma sub_X (q : RatFunc ℚ) (h : ¬∃ c, q = RatFunc.C c) : sub q h RatFunc.X = q :=
  @RatFunc.algEquivOfTranscendental_X ℚ (RatFunc ℚ) _ _ (RatFunc.instAlgebraOfPolynomial ℚ ℚ) q
    (RatFunc.transcendental_of_ne_C q h)

lemma fix_adj (φ : RatFunc ℚ →ₐ[ℚ] RatFunc ℚ) (a : RatFunc ℚ) (ha : φ a = a) :
    ∀ y ∈ IntermediateField.adjoin ℚ ({a} : Set (RatFunc ℚ)), φ y = y := by
  intro y hy
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff ℚ y).mp hy
  rw [map_div₀, ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply, ha]

end OMA.P317687

open OMA.P317687 in
theorem OMA.solution : type_of% @OMA.S_mo_317687.main := by
  set F := IntermediateField.adjoin ℚ ({RatFunc.X ^ 2} : Set (RatFunc ℚ)) ⊓
        IntermediateField.adjoin ℚ ({(RatFunc.X - 1) ^ 2} : Set (RatFunc ℚ)) with hFdef
  by_contra hF
  let σ : RatFunc ℚ →ₐ[ℚ] RatFunc ℚ := (sub _ ne_negX).toRatAlgHom
  let τ : RatFunc ℚ →ₐ[ℚ] RatFunc ℚ := (sub _ ne_twoX).toRatAlgHom
  have σX : σ RatFunc.X = -RatFunc.X := sub_X _ _
  have τX : τ RatFunc.X = 2 - RatFunc.X := sub_X _ _
  let φ := τ.comp σ
  have hσ : σ (RatFunc.X ^ 2) = RatFunc.X ^ 2 := by
    rw [map_pow, σX]; ring
  have hτ : τ ((RatFunc.X - 1) ^ 2) = (RatFunc.X - 1) ^ 2 := by
    rw [map_pow, map_sub, map_one, τX]; ring
  have hfix : ∀ y ∈ F, φ y = y := by
    intro y hy
    have h1 := fix_adj σ _ hσ y hy.1
    have h2 := fix_adj τ _ hτ y hy.2
    simp only [φ, AlgHom.comp_apply, h1, h2]
  have hφX : φ RatFunc.X = RatFunc.X - 2 := by
    simp only [φ, AlgHom.comp_apply, σX, map_neg, τX]
    ring
  let F' : @IntermediateField ℚ (RatFunc ℚ) _ _ (RatFunc.instAlgebraOfPolynomial ℚ ℚ) :=
    @Subfield.toIntermediateField ℚ (RatFunc ℚ) _ _ (RatFunc.instAlgebraOfPolynomial ℚ ℚ)
      F.toSubfield (fun x => by rw [eq_ratCast]; exact SubfieldClass.ratCast_mem F.toSubfield x)
  have hF' : F' ≠ ⊥ := by
    intro h
    apply hF
    rw [eq_bot_iff]
    intro y hy
    have hy' : y ∈ F' := hy
    rw [h] at hy'
    obtain ⟨r, rfl⟩ :=
      (@IntermediateField.mem_bot ℚ _ (RatFunc ℚ) _ (RatFunc.instAlgebraOfPolynomial ℚ ℚ) y).mp hy'
    rw [eq_ratCast]
    exact IntermediateField.mem_bot.mpr ⟨r, eq_ratCast _ r⟩
  let ψ : RatFunc ℚ →ₐ[F'] RatFunc ℚ :=
    { φ.toRingHom with
      commutes' := fun r => hfix r.1 r.2 }
  have hψ : ∀ y, ψ y = φ y := fun y => rfl
  have hpow : ∀ n : ℕ, (ψ ^ n) RatFunc.X = RatFunc.X - 2 * (n : RatFunc ℚ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, AlgHom.mul_apply, hψ, hφX, map_sub, ih, map_ofNat]
      push_cast; ring
  have hI : IsIntegral F' (RatFunc.X : RatFunc ℚ) :=
    (RatFunc.IntermediateField.isAlgebraic_X hF').isIntegral
  have : FiniteDimensional F' (IntermediateField.adjoin F' {(RatFunc.X : RatFunc ℚ)}) :=
    IntermediateField.adjoin.finiteDimensional hI
  have htop : FiniteDimensional F' (⊤ : IntermediateField F' (RatFunc ℚ)) := by
    rw [← RatFunc.IntermediateField.adjoin_X F']; infer_instance
  have : FiniteDimensional F' (RatFunc ℚ) :=
    (IntermediateField.topEquiv (F := F') (E := RatFunc ℚ)).toLinearEquiv.finiteDimensional
  have hinj : Function.Injective (fun n : ℕ => ψ ^ n) := by
    intro m n hmn
    have := congrArg (fun f : RatFunc ℚ →ₐ[F'] RatFunc ℚ => f RatFunc.X) hmn
    simp only [hpow] at this
    have h2 : (2 : RatFunc ℚ) * m = 2 * n := by linear_combination -this
    have h3 : ((m : ℕ) : RatFunc ℚ) = n := by
      have h20 : (2 : RatFunc ℚ) ≠ 0 := two_ne_zero
      exact mul_left_cancel₀ h20 h2
    exact_mod_cast h3
  exact not_injective_infinite_finite _ hinj
