import OMAStatements.S_mo_302735

open OMA.S_mo_302735

section

variable {ι : Type*} (N : Submodule ℤ (Free ι))

private noncomputable def descend : stabilizer N →+* Module.End ℤ (Free ι ⧸ N) where
  toFun f := N.mapQ N f.val f.property
  map_zero' := N.mapQ_zero N _
  map_one' := N.mapQ_id _
  map_add' f g := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := N.mkQ_surjective y
    exact N.mkQ.map_add (f.val x) (g.val x)
  map_mul' f g := N.mapQ_comp N N g.val f.val g.property f.property

private theorem descend_mkQ (f : stabilizer N) (x : Free ι) :
    descend N f (N.mkQ x) = N.mkQ (f.val x) :=
  rfl

private theorem descend_surjective : Function.Surjective (descend N) := by
  intro g
  obtain ⟨f, hf⟩ :=
    Module.projective_lifting_property N.mkQ (g.comp N.mkQ) N.mkQ_surjective
  have hcomp (x : Free ι) : N.mkQ (f x) = g (N.mkQ x) := LinearMap.congr_fun hf x
  have hzero (x : Free ι) : N.mkQ x = 0 ↔ x ∈ N := Submodule.Quotient.mk_eq_zero N
  have hstable : f ∈ stabilizer N := by
    intro x hx
    exact (hzero (f x)).mp (by rw [hcomp, (hzero x).mpr hx, map_zero])
  refine ⟨⟨f, hstable⟩, LinearMap.ext fun y => ?_⟩
  obtain ⟨x, rfl⟩ := N.mkQ_surjective y
  exact hcomp x

private theorem mem_descend_ker (f : stabilizer N) :
    f ∈ RingHom.ker (descend N) ↔ ∀ x, f.val x ∈ N := by
  rw [RingHom.mem_ker, DFunLike.ext_iff, N.mkQ_surjective.forall]
  simp only [descend_mkQ, LinearMap.zero_apply]
  exact forall_congr' fun _ => Submodule.Quotient.mk_eq_zero N

end

theorem OMA.solution : type_of% @OMA.S_mo_302735.main := by
  intro R _
  constructor
  · rintro ⟨A, _, ⟨e⟩⟩
    let p : Free A →ₗ[ℤ] A := Finsupp.linearCombination ℤ id
    let N := LinearMap.ker p
    let q : (Free A ⧸ N) ≃ₗ[ℤ] A :=
      p.quotKerEquivOfSurjective (Finsupp.linearCombination_id_surjective ℤ A)
    let d := descend N
    refine ⟨A, N, RingHom.ker d, inferInstance, mem_descend_ker N, ⟨?_⟩⟩
    exact e.trans ((addMonoidEndRingEquivInt A).trans
      (q.conjRingEquiv.symm.trans (d.quotientKerEquivOfSurjective (descend_surjective N)).symm))
  · rintro ⟨ι, N, I, _, hI, ⟨e⟩⟩
    let d := descend N
    have h : I = RingHom.ker d :=
      Ideal.ext fun f => (hI f).trans (mem_descend_ker N f).symm
    refine ⟨Free ι ⧸ N, inferInstance, ⟨?_⟩⟩
    exact e.trans ((Ideal.quotEquivOfEq h).trans
      ((d.quotientKerEquivOfSurjective (descend_surjective N)).trans
        (addMonoidEndRingEquivInt (Free ι ⧸ N)).symm))
