import OMAStatements.S_mo_485558
import Mathlib
open OMA.S_mo_485558

set_option maxHeartbeats 1000000 in
/-- (1a) post-composition with an injective map is injective; (1b) take R' = R for one direction
and cancel the injective ι for the other; (1c) evaluating h ∘ μ = (a, b) on x ⊗ 1 and 1 ⊗ x gives
h = a and h = b, while for a = b the map a itself works (check on pure tensors). (2a) after the
generic separatedness map, both pullbacks become the restriction of γ to K' ⊗_K K' along the two
inclusions, which agree on K; (2b) descend γ' using (2a), and compare over K' using that all
R-algebra maps out of R agree; uniqueness is injectivity of I(R) → I(R'). (3) a unit u' with
u' = t in K' forces t to be a unit of R' (injectivity), hence of R by locality. -/
theorem OMA.solution : type_of% @OMA.S_mo_485558.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R R' A _ _ _ ι hι a b
    constructor
    · intro h
      ext x
      exact hι (RingHom.congr_fun h x)
    · rintro rfl
      rfl
  · intro R K S A _ _ _ _ j f
    constructor
    · intro h a b h1 h2
      exact ⟨R, inferInstance, RingHom.id R, fun _ _ h => h, by rw [h a b h1 h2]⟩
    · intro h a b h1 h2
      obtain ⟨R', _, ι, hι, he⟩ := h a b h1 h2
      ext x
      exact hι (RingHom.congr_fun he x)
  · intro S A R _ _ _ _ _ a b
    have key : ∀ h : A →ₐ[S] R, h.comp (Algebra.TensorProduct.lmul' S) =
        Algebra.TensorProduct.lift a b (fun _ _ => Commute.all _ _) → h = a ∧ h = b := by
      intro h hh
      constructor
      · ext x
        have := congrArg (fun φ => φ (x ⊗ₜ[S] (1 : A))) hh
        simpa using this
      · ext x
        have := congrArg (fun φ => φ ((1 : A) ⊗ₜ[S] x)) hh
        simpa using this
    refine ⟨⟨?_, ?_⟩, fun h hh => (key h hh).1⟩
    · rintro ⟨h, hh⟩
      obtain ⟨h1, h2⟩ := key h hh
      exact h1.symm.trans h2
    · rintro rfl
      refine ⟨a, ?_⟩
      apply Algebra.TensorProduct.ext'
      intro x y
      simp
  · intro R R' K K' _ _ _ _ _ _ _ _ _ _ _ I hdesc hsep hinj γ
    have hL : (tensorSquareMap R R' K K').comp
        (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := R') (B := R')) =
        ((Algebra.TensorProduct.includeLeft (R := K) (S := K) (A := K') (B := K')).restrictScalars
          R).comp (IsScalarTower.toAlgHom R R' K') :=
      AlgHom.ext fun x => by simp [tensorSquareMap]
    have hR : (tensorSquareMap R R' K K').comp
        (Algebra.TensorProduct.includeRight (R := R) (A := R') (B := R')) =
        ((Algebra.TensorProduct.includeRight (R := K) (A := K') (B := K')).restrictScalars
          R).comp (IsScalarTower.toAlgHom R R' K') :=
      AlgHom.ext fun x => by simp [tensorSquareMap]
    have hKK : ((Algebra.TensorProduct.includeLeft (R := K) (S := K) (A := K')
        (B := K')).restrictScalars R).comp (IsScalarTower.toAlgHom R K K') =
        ((Algebra.TensorProduct.includeRight (R := K) (A := K') (B := K')).restrictScalars
          R).comp (IsScalarTower.toAlgHom R K K') := by
      refine AlgHom.ext fun k => ?_
      show (algebraMap K K' k) ⊗ₜ[K] (1 : K') = (1 : K') ⊗ₜ[K] (algebraMap K K' k)
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    have p2a : ∀ γ' : I.obj R',
        I.map (IsScalarTower.toAlgHom R R' K') γ' = I.map (IsScalarTower.toAlgHom R K K') γ →
        I.map (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := R') (B := R')) γ' =
          I.map (Algebra.TensorProduct.includeRight (R := R) (A := R') (B := R')) γ' := by
      intro γ' hγ'
      refine hsep ?_
      rw [← I.map_comp, ← I.map_comp, hL, hR, I.map_comp, I.map_comp, hγ', ← I.map_comp,
        ← I.map_comp, hKK]
    refine ⟨p2a, ⟨?_, ?_⟩, fun γ₀ γ₁ h => hdesc.1 h⟩
    · rintro ⟨γ', hγ'⟩
      obtain ⟨γ₀, h0⟩ := hdesc.2 γ' (p2a γ' hγ')
      refine ⟨γ₀, hinj ?_⟩
      rw [← I.map_comp, ← hγ', ← h0, ← I.map_comp]
      congr 1
      exact Subsingleton.elim _ _
    · rintro ⟨γ₀, h0⟩
      refine ⟨I.map (Algebra.ofId R R') γ₀, ?_⟩
      rw [← h0, ← I.map_comp, ← I.map_comp]
      congr 1
      exact Subsingleton.elim _ _
  · intro R K _ _ _ _ hRK t ht0 hnu γ
    refine ⟨⟨(1 : Rˣ)⟩, ?_⟩
    intro R' K' _ _ _ _ _ _ _ _ _ _ hR'K'
    refine ⟨⟨(1 : R'ˣ)⟩, ?_⟩
    rintro ⟨u, hu'⟩
    let u' : R'ˣ := u
    have hv := congrArg Units.val hu'
    change algebraMap R' K' (u' : R') = algebraMap K K' (algebraMap R K t) at hv
    rw [← IsScalarTower.algebraMap_apply R K K', IsScalarTower.algebraMap_apply R R' K'] at hv
    have hu := hR'K' hv
    have hunit : IsUnit (algebraMap R R' t) := hu ▸ u'.isUnit
    exact hnu (IsUnit.of_map (algebraMap R R') t hunit)
