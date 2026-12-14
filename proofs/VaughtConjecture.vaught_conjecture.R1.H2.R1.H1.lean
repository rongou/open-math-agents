import OMAReductions.R_VaughtConjecture_vaught_conjecture_R1_H2_R1

-- Step VaughtConjecture.vaught_conjecture.R1.H2.R1.H1: hypothesis H1 of reduction VaughtConjecture.vaught_conjecture.R1.H2.R1
-- Credit: @MatEE404
-- H1 := ∀ {L : FirstOrder.Language.{0,0}}, Countable L.Symbols → ∀ (T : L.Theory) (n : ℕ), lift.{1} #(T.CompleteType (Fin n)) ≤ numberOfCountableModels.{0,0,0} T * ℵ₀

open FirstOrder FirstOrder.Language VaughtConjecture Cardinal
open scoped Cardinal

noncomputable section

namespace VaughtTypeCount

/-- Countable models of `T` with carriers in `Type`. -/
abbrev CModels {L : FirstOrder.Language.{0, 0}} (T : L.Theory) :=
  {M : T.ModelType.{0, 0, 0} // Countable M.Carrier}

/-- Isomorphism classes of countable models, as counted by `numberOfCountableModels`. -/
abbrev CClasses {L : FirstOrder.Language.{0, 0}} (T : L.Theory) :=
  Quotient (Setoid.comap
    (fun (M : CModels T) ↦ CategoryTheory.Bundled.mk M.val.Carrier M.val.struc)
    equivSetoid)

variable {L : FirstOrder.Language.{0, 0}} {T : L.Theory} {n : ℕ} (p : T.CompleteType (Fin n))

/-- Downward Löwenheim–Skolem: the theory of a complete type has a countable model. -/
theorem exists_countable_model (hL : Countable L.Symbols) : Nonempty (CModels p.toTheory) := by
  haveI := hL
  obtain ⟨M0⟩ := p.isMaximal.1
  by_cases hM : Infinite M0
  · have h2 : Cardinal.lift.{0} L[[Fin n]].card ≤ Cardinal.lift.{0} ℵ₀ := by
      rw [lift_id, lift_id]
      exact (Cardinal.mk_le_aleph0 : #(L[[Fin n]].Symbols) ≤ ℵ₀)
    obtain ⟨N, hN⟩ := Theory.exists_model_card_eq ⟨M0, hM⟩ ℵ₀ le_rfl h2
    exact ⟨⟨N, Cardinal.mk_le_aleph0_iff.mp hN.le⟩⟩
  · haveI : Finite M0 := not_infinite_iff_finite.mp hM
    exact ⟨⟨M0, inferInstance⟩⟩

/-- The reduct of a model of the type's theory. -/
def fgModel (M : CModels p.toTheory) : CModels T :=
  ⟨(M.val.subtheoryModel p.subset).reduct (L.lhomWithConstants (Fin n)), M.property⟩

/-- The named tuple in the reduct. -/
def fgTuple (M : CModels p.toTheory) : Fin n → (fgModel p M).val :=
  fun i => (L.con i : M.val)

theorem typeOf_fgTuple (M : CModels p.toTheory) :
    T.typeOf (fgTuple p M) = p := by
  apply SetLike.ext
  intro φ
  rw [Theory.CompleteType.mem_typeOf]
  have h := @Formula.realize_equivSentence_symm_con L (M.val : Type) (fgModel p M).val.struc
    (Fin n) M.val.struc (@LHom.isExpansionOn_reduct _ _ (L.lhomWithConstants (Fin n)) _ M.val.struc) φ
  exact h.trans ((p.isMaximal.isComplete.realize_sentence_iff φ M.val).trans
    (p.isMaximal.mem_iff_models φ).symm)

theorem typeOf_push {M N : CModels T} (e : M.val ≃[L] N.val)
    (a : Fin n → M.val) : T.typeOf (e ∘ a) = T.typeOf a := by
  apply SetLike.ext
  intro φ
  rw [Theory.CompleteType.mem_typeOf, Theory.CompleteType.mem_typeOf]
  exact StrongHomClass.realize_formula e (Formula.equivSentence.symm φ)

/-- Every complete type is realized in the chosen representative of some countable model class. -/
theorem realized (hL : Countable L.Symbols) :
    ∃ q : CClasses T, ∃ a : Fin n → q.out.val, T.typeOf a = p := by
  obtain ⟨M⟩ := exists_countable_model p hL
  let q : CClasses T := Quotient.mk'' (fgModel p M)
  refine ⟨q, ?_⟩
  have h : Quotient.mk'' (fgModel p M) = (Quotient.mk'' q.out : CClasses T) :=
    (Quotient.out_eq q).symm
  obtain ⟨e⟩ := Quotient.exact h
  exact ⟨e ∘ fgTuple p M, (typeOf_push e _).trans (typeOf_fgTuple p M)⟩

theorem count (hL : Countable L.Symbols) (T : L.Theory) (n : ℕ) :
    lift.{1} #(T.CompleteType (Fin n)) ≤ numberOfCountableModels.{0, 0, 0} T * ℵ₀ := by
  classical
  choose q a ha using fun p : T.CompleteType (Fin n) => realized p hL
  let F : T.CompleteType (Fin n) → Σ c : CClasses T, (Fin n → c.out.val) := fun p => ⟨q p, a p⟩
  let G : (Σ c : CClasses T, (Fin n → c.out.val)) → T.CompleteType (Fin n) :=
    fun x => T.typeOf x.2
  have hinj : Function.Injective F := Function.LeftInverse.injective (g := G) (fun p => ha p)
  have h1 := Cardinal.lift_mk_le_lift_mk_of_injective hinj
  rw [Cardinal.lift_uzero, Cardinal.mk_sigma] at h1
  refine h1.trans ?_
  let f : CClasses T → Cardinal.{0} := fun c => #(Fin n → c.out.val)
  change Cardinal.sum f ≤ _
  have hf : (⨆ c, Cardinal.lift.{1} (f c)) ≤ ℵ₀ := by
    refine ciSup_le' fun c => Cardinal.lift_le_aleph0.mpr ?_
    haveI : Countable c.out.val.Carrier := c.out.property
    exact Cardinal.mk_le_aleph0
  have h3 : #(CClasses T) * (⨆ c, Cardinal.lift.{1} (f c)) ≤ #(CClasses T) * ℵ₀ :=
    mul_le_mul_right hf _
  have h4 := Cardinal.sum_le_lift_mk_mul_iSup_lift f
  rw [Cardinal.lift_uzero] at h4
  exact h4.trans h3

end VaughtTypeCount

end

theorem OMA.solution : OMA.R_VaughtConjecture_vaught_conjecture_R1_H2_R1.H1 := by
  intro L hL T n
  exact VaughtTypeCount.count hL T n
