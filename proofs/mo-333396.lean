import OMAStatements.S_mo_333396

open OMA.S_mo_333396

private noncomputable def conjMA (n : ℕ) :
    MonoidAlgebra ℂ (FreeMonoid (NHGen n)) →+* MonoidAlgebra ℂ (FreeMonoid (NHGen n)) :=
  MonoidAlgebra.liftNCRingHom
    ((MonoidAlgebra.singleOneRingHom (R := ℂ) (M := FreeMonoid (NHGen n))).comp (starRingEnd ℂ))
    (MonoidAlgebra.of ℂ (FreeMonoid (NHGen n)))
    (fun c w => by
      simp [Commute, SemiconjBy, MonoidAlgebra.singleOneRingHom, MonoidAlgebra.of_apply,
        MonoidAlgebra.single_mul_single])

private lemma conjMA_single (n : ℕ) (w : FreeMonoid (NHGen n)) (c : ℂ) :
    conjMA n (MonoidAlgebra.single w c) = MonoidAlgebra.single w (starRingEnd ℂ c) := by
  simp [conjMA, MonoidAlgebra.liftNCRingHom_single, MonoidAlgebra.singleOneRingHom,
    MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single]

private lemma conjMA_single_one (n : ℕ) (w : FreeMonoid (NHGen n)) :
    conjMA n (MonoidAlgebra.single w 1) = MonoidAlgebra.single w 1 := by
  simp [conjMA_single]

private lemma conjMA_invol (n : ℕ) (a : MonoidAlgebra ℂ (FreeMonoid (NHGen n))) :
    conjMA n (conjMA n a) = a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single w c => simp [conjMA_single]

private lemma conjMA_coeff (n : ℕ) (a : MonoidAlgebra ℂ (FreeMonoid (NHGen n)))
    (w : FreeMonoid (NHGen n)) :
    (conjMA n a).coeff w = starRingEnd ℂ (a.coeff w) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single u c =>
    rw [conjMA_single]
    by_cases h : u = w
    · subst h; simp
    · simp [MonoidAlgebra.coeff_single, h]

private lemma conjMA_preserves_rel (n : ℕ) {a b : MonoidAlgebra ℂ (FreeMonoid (NHGen n))}
    (h : NHRel n a b) :
    RingQuot.mkRingHom (NHRel n) (conjMA n a) = RingQuot.mkRingHom (NHRel n) (conjMA n b) := by
  have hfix : conjMA n a = a ∧ conjMA n b = b := by
    cases h with
    | y_comm r s => simp [conjMA_single_one]
    | psi_sq r => simp [conjMA_single_one]
    | psi_comm r s _ => simp [conjMA_single_one]
    | psi_braid r s _ => simp [conjMA_single_one]
    | psi_y_comm r s _ _ => simp [conjMA_single_one]
    | y_psi_sub r r0 r1 _ _ => simp [conjMA_single_one]
    | psi_y_sub r r0 r1 _ _ => simp [conjMA_single_one]
  rw [hfix.1, hfix.2]
  exact RingQuot.mkRingHom_rel h

theorem OMA.solution : type_of% @OMA.S_mo_333396.main := by
  intro n
  let f : RingQuot (NHRel n) →+* RingQuot (NHRel n) :=
    RingQuot.lift
      ⟨(RingQuot.mkRingHom (NHRel n)).comp (conjMA n), fun a b hab => conjMA_preserves_rel n hab⟩
  have hf_mk : ∀ a : MonoidAlgebra ℂ (FreeMonoid (NHGen n)),
      f (RingQuot.mkRingHom (NHRel n) a) = RingQuot.mkRingHom (NHRel n) (conjMA n a) := by
    intro a
    exact RingQuot.lift_mkRingHom_apply _ _ a
  have hf_invol : ∀ x : RingQuot (NHRel n), f (f x) = x := by
    intro x
    rcases RingQuot.mkRingHom_surjective (NHRel n) x with ⟨a, rfl⟩
    rw [hf_mk, hf_mk, conjMA_invol]
  let φ : RingQuot (NHRel n) ≃+* RingQuot (NHRel n) :=
    { toFun := f
      invFun := f
      left_inv := hf_invol
      right_inv := hf_invol
      map_mul' := f.map_mul
      map_add' := f.map_add }
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro c x
    change f (RingQuot.mkRingHom (NHRel n) (MonoidAlgebra.single 1 c) * x) =
      RingQuot.mkRingHom (NHRel n) (MonoidAlgebra.single 1 (starRingEnd ℂ c)) * f x
    rw [map_mul, hf_mk, conjMA_single]
  · intro d a ha
    refine ⟨conjMA n a, fun w hw => ha w ?_, hf_mk a⟩
    rw [conjMA_coeff] at hw
    intro h0
    exact hw (by simp [h0])
  · intro x
    exact hf_invol x
