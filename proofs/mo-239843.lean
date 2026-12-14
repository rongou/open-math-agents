import OMAStatements.S_mo_239843

open OMA.S_mo_239843
open scoped TensorProduct

namespace OMA.P_mo_239843

def contract {A B N : Type} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup N] [Module A N] (r : B →ₗ[A] A) : B ⊗[A] N →ₗ[A] N :=
  (TensorProduct.lid A N).toLinearMap.comp (r.rTensor N)

@[simp] lemma contract_tmul {A B N : Type} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup N] [Module A N] (r : B →ₗ[A] A) (b : B) (n : N) :
    contract r (b ⊗ₜ[A] n) = r b • n := rfl

lemma unit_val {A B C : Type} [CommRing A] [CommRing B] [Algebra A B]
    [CommRing C] [Algebra A C] (D : TruncatedCosimplicialAlg A B C)
    (N : Type) [AddCommGroup N] [Module A N] (n : N) :
    (unitMap D N n).val = baseChangeMap A B N n := rfl

end OMA.P_mo_239843

open OMA.P_mo_239843

theorem OMA.solution : type_of% @OMA.S_mo_239843.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A _ B C _ _ _ _ D N _ _
    constructor
    · intro ⟨hi, hs⟩
      refine ⟨fun x y e => hi (Subtype.ext e), ?_⟩
      ext x
      constructor
      · rintro ⟨m, rfl⟩
        exact (unitMap D N m).property
      · intro hx
        obtain ⟨m, hm⟩ := hs ⟨x, hx⟩
        exact ⟨m, congrArg Subtype.val hm⟩
    · rintro ⟨hi, hs⟩
      refine ⟨fun x y e => hi (congrArg Subtype.val e), ?_⟩
      intro x
      have hx : x.val ∈ LinearMap.range (baseChangeMap A B N) := hs.symm ▸ x.property
      obtain ⟨m, hm⟩ := hx
      exact ⟨m, Subtype.ext hm⟩
  · intro A _ B C _ _ _ _ D hi N _ _
    intro x y e
    exact hi N (Subtype.ext e)
  · intro A _ B C _ _ _ _ D r h hr h1 h0
    have hr1 : r 1 = 1 := by simpa using hr 1
    have hi : IsUniversallyInjective A B := by
      intro N _ _ x y e
      have he := congrArg (contract (N := N) r) e
      simpa [baseChangeMap, hr1] using he
    refine ⟨hi, ?_⟩
    intro N _ _
    refine ⟨fun x y e => hi N (congrArg Subtype.val e), ?_⟩
    intro x
    have hh (z : B ⊗[A] N) :
        h.rTensor N (cosimplicialDiff D N z) =
          z - baseChangeMap A B N (contract r z) := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul b n =>
        simp [cosimplicialDiff, baseChangeMap, h1, h0, Algebra.algebraMap_eq_smul_one,
          TensorProduct.smul_tmul, TensorProduct.tmul_smul]
      | add u v hu hv => simp [hu, hv, sub_add_sub_comm]
    have hk := hh x.val
    rw [LinearMap.mem_ker.mp x.property, map_zero] at hk
    exact ⟨contract r x.val, Subtype.ext (sub_eq_zero.mp hk.symm).symm⟩
  · intro A B N _ _ _ _ _ _ _ D r hr
    let c := D.c.restrictScalars A
    let p : B ⊗[A] N →ₗ[A] N := contract r
    let q : N →ₗ[A] N := p.comp c
    let ins : B ⊗[A] N →ₗ[A] B ⊗[A] (B ⊗[A] N) :=
      (TensorProduct.assoc A B B N).toLinearMap.comp
        (LinearMap.rTensor N ((LinearMap.lTensor B (Algebra.linearMap A B)).comp
          (TensorProduct.rid A B).symm.toLinearMap))
    have hins (b : B) (n : N) : ins (b ⊗ₜ[A] n) = b ⊗ₜ[A] ((1 : B) ⊗ₜ[A] n) := by
      simp [ins]
    have hc (n : N) : c.lTensor B (c n) = ins (c n) := D.cocycle n
    have hleft (z : B ⊗[A] N) :
        contract r (c.lTensor B z) = c (p z) := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul b n => simp [p]
      | add u v hu hv => simp [hu, hv]
    have hright (z : B ⊗[A] N) :
        contract r (ins z) = (1 : B) ⊗ₜ[A] p z := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul b n => simp [hins, p, TensorProduct.tmul_smul]
      | add u v hu hv => simp [hu, hv, TensorProduct.tmul_add]
    have hq (n : N) : q n ∈ descendedSubmodule D := by
      change c (p (c n)) = (1 : B) ⊗ₜ[A] p (c n)
      rw [← hleft, hc, hright]
    let Q : N →ₗ[A] descendedSubmodule D := q.codRestrict _ hq
    have hmid (z : B ⊗[A] N) :
        p.lTensor B (ins z) = z := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul b n => simp [hins, p, hr]
      | add u v hu hv => simp [hu, hv]
    have hmid' (z : B ⊗[A] N) :
        p.lTensor B (c.lTensor B z) = q.lTensor B z := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul b n => rfl
      | add u v hu hv => simp [hu, hv]
    have hfix (n : N) : q.lTensor B (c n) = c n := by
      rw [← hmid', hc, hmid]
    let inv : N →ₗ[A] B ⊗[A] descendedSubmodule D := (Q.lTensor B).comp c
    have hcomp (b : B) (n : descendedSubmodule D) :
        descentComparison D (b ⊗ₜ[A] n) = b • n.val := rfl
    have hmul (z : B ⊗[A] N) :
        descentComparison D (Q.lTensor B z) = actionMul A B N (q.lTensor B z) := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul b n => rfl
      | add u v hu hv => simp [hu, hv]
    have hsur (n : N) : descentComparison D (inv n) = n := by
      change descentComparison D (Q.lTensor B (c n)) = n
      rw [hmul, hfix]
      exact D.mul_c n
    have hinv (z : B ⊗[A] descendedSubmodule D) : inv (descentComparison D z) = z := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul b n =>
        rw [hcomp]
        change Q.lTensor B (D.c (b • n.val)) = _
        rw [map_smul]
        have he : D.c n.val = (1 : B) ⊗ₜ[A] n.val := n.property
        rw [he]
        have hQ : Q n.val = n := by
          apply Subtype.ext
          change p (c n.val) = n.val
          change p (D.c n.val) = n.val
          simp [he, p, hr]
        simp [TensorProduct.smul_tmul', hQ]
      | add u v hu hv => simp [hu, hv]
    exact ⟨fun x y e => by rw [← hinv x, ← hinv y, e], fun n => ⟨inv n, hsur n⟩⟩
