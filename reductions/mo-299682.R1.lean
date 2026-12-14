import OMAStatements.S_mo_299682

-- Credit: @bigdegenenergy
namespace OMA.R_mo_299682_R1

open OMA.S_mo_299682 Polynomial

/-- Smoothness and localization of the given affine presentation. -/
def H1 : Prop :=
  f.natDegree = 5 ∧ f.Separable ∧ g.Separable ∧
    principalOverlap leftChart (⟨X, 0⟩ : A) ∧
    principalOverlap rightChart (⟨X, 0⟩ : B)

/-- Local certificates for the two rank-one modifications. -/
def H2 : Prop := Nonempty (Modification lineF true) ∧ Nonempty (Modification lineG false)

/-- Base-coordinate inversion transports the flags; their ideals are the parameter ideals. -/
def H3 : Prop :=
  Nonempty (ChartIso downParF downParG) ∧
    (∀ p : P, Polynomial.toLaurentAlg p ∈ leftBase 1 ↔ p.coeff 0 = 0) ∧
    (∀ p : P, reverseChart p ∈ rightBase (-1) ↔ p.coeff 0 = 0)

/-- The test line detects a difference in global sections. -/
def H4 : Prop :=
  (∃ v : testSections lineF (endUpper (upper lineF)), v ≠ 0) ∧
    (∀ v : testSections lineF (endUpper (upper lineG)), v = 0)

section

private theorem transport (S : Charted Cₒ Cₒ) (T U : Charted Cₒ (EndMatrix Cₒ))
    (e : ChartIso T U) : Nonempty (testSections S T ≃ₗ[ℂ] testSections S U) := by
  have hh : ∀ M, e.overlap M ∈ testSections S U ↔ M ∈ testSections S T := by
    intro M
    change ((∀ q ∈ S.left, q • e.overlap M ∈ U.left) ∧
      (∀ q ∈ S.right, q • e.overlap M ∈ U.right)) ↔
      ((∀ q ∈ S.left, q • M ∈ T.left) ∧ (∀ q ∈ S.right, q • M ∈ T.right))
    simp only [← map_smul, e.left_iff, e.right_iff]
  let E := e.overlap.restrictScalars ℂ
  refine ⟨E.ofSubmodules _ _ ?_⟩
  ext M
  constructor
  · rintro ⟨N, hN, rfl⟩
    exact (hh N).2 hN
  · intro hM
    have he : e.overlap (E.symm M) = M := E.apply_symm_apply M
    exact ⟨E.symm M, (hh _).1 (by rw [he]; exact hM), he⟩

private theorem clears {Q : Type} [CommRing Q] [Algebra ℂ Q]
    (r : Q →ₐ[ℂ] Cₒ) (x : Q) (h : principalOverlap r x) (v : Cₒ) :
    ∃ (n : ℕ) (a : Q), v * r x ^ n = r a := by
  letI : Algebra Q Cₒ := r.toRingHom.toAlgebra
  letI : IsLocalization.Away x Cₒ := h
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (Submonoid.powers x) v
  obtain ⟨n, hn⟩ := b.property
  change v * r (b : Q) = r a at hab
  rw [← hn, map_pow] at hab
  exact ⟨n, a, hab⟩

private theorem activeChart {S T : Submodule ℂ Cₒ} {x y : Cₒ} (le : S ≤ T)
    (q : BranchQuotient S T x y) (U : Submodule ℂ Cₒ) :
    ∃ e : ExactChart (vectorLattice S U) (vectorLattice T U) ℂ,
      ∀ v, e.quotient v = q.fiber ⟨v.val 0, v.property.1⟩ := by
  let pr : vectorLattice T U →ₗ[ℂ] T :=
    { toFun := fun v => ⟨v.val 0, v.property.1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have lift_pr (a : T) : ∃ v, pr v = a := by
    let v : Index → Cₒ := fun i => if i = 0 then a.val else 0
    have hv : v ∈ vectorLattice T U := by
      change v 0 ∈ T ∧ v 1 ∈ U
      exact ⟨by simpa [v] using a.property, by simp [v]⟩
    exact ⟨⟨v,hv⟩, Subtype.ext (by simp [pr, v])⟩
  refine ⟨⟨fun _ h => ⟨le h.1, h.2⟩, q.fiber.comp pr, ?_, ?_⟩, fun _ => rfl⟩
  · intro v
    change q.fiber (pr v) = 0 ↔ v ∈ Set.range _
    rw [q.fiber_neg, q.exact]
    constructor
    · intro hv
      exact ⟨⟨v.val, ⟨hv, v.property.2⟩⟩, rfl⟩
    · rintro ⟨w, hw⟩
      have hw' : w.val = v.val := congrArg Subtype.val hw
      change v.val 0 ∈ S
      rw [← hw']
      exact w.property.1
  · intro c
    obtain ⟨a, ha⟩ := q.onto c
    obtain ⟨v, hv⟩ := lift_pr a
    exact ⟨v, by change q.fiber (pr v) = c; rw [hv, q.fiber_neg, ha]⟩

private theorem emptyChart {V : Type} [AddCommGroup V] [Module ℂ V]
    (S : Submodule ℂ V) : Nonempty (ExactChart S S EmptyFiber) := by
  refine ⟨⟨le_rfl, 0, ?_, ?_⟩⟩
  · intro v
    exact ⟨fun _ => ⟨v, rfl⟩, fun _ => rfl⟩
  · intro c
    exact ⟨0, Subsingleton.elim _ _⟩

private theorem exactF (m : Modification lineF true) :
    ∃ e : GluedExact lineF ℂ EmptyFiber, ∀ v : (upper lineF).left,
      e.left.quotient v = m.quotient.fiber ⟨v.val 0, v.property.1⟩ := by
  obtain ⟨a, ha⟩ := activeChart m.left_inclusion m.quotient lineO.left
  obtain ⟨b⟩ := emptyChart pullback.right
  obtain ⟨c⟩ := emptyChart (⊤ : Submodule ℂ (Index → Cₒ))
  refine ⟨⟨a, b, c, fun _ => rfl, fun _ => rfl, ?_, ?_⟩, ha⟩
  · intro v hv
    exact (ha ⟨deckVector v.val,hv⟩).trans
      ((m.quotient.deck_neg ⟨v.val 0,v.property.1⟩ (show deck (v.val 0) ∈ lineF.left from hv.1)).trans
        (congrArg Neg.neg (ha v).symm))
  · intro v hv
    exact Subsingleton.elim _ _

private theorem exactG (m : Modification lineG false) :
    ∃ e : GluedExact lineG EmptyFiber ℂ, ∀ v : (upper lineG).right,
      e.right.quotient v = m.quotient.fiber ⟨v.val 0, v.property.1⟩ := by
  obtain ⟨a⟩ := emptyChart pullback.left
  obtain ⟨b, hb⟩ := activeChart m.right_inclusion m.quotient lineO.right
  obtain ⟨c⟩ := emptyChart (⊤ : Submodule ℂ (Index → Cₒ))
  refine ⟨⟨a, b, c, fun _ => rfl, fun _ => rfl, ?_, ?_⟩, hb⟩
  · intro v hv
    exact Subsingleton.elim _ _
  · intro v hv
    exact (hb ⟨deckVector v.val,hv⟩).trans
      ((m.quotient.deck_neg ⟨v.val 0,v.property.1⟩ (show deck (v.val 0) ∈ lineG.right from hv.1)).trans
        (congrArg Neg.neg (hb v).symm))

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_299682.main := by
  rintro ⟨d, sf, sg, hl, hr⟩ ⟨⟨mF⟩, ⟨mG⟩⟩ ⟨⟨par⟩, fl, fr⟩ ⟨hnz, hz⟩
  obtain ⟨eF, heF⟩ := exactF mF
  obtain ⟨eG, heG⟩ := exactG mG
  refine ⟨d, sf, sg, hl, hr, ⟨{
    F := lineF
    G := lineG
    sequenceF := mF
    sequenceG := mG
    gluedF := eF
    gluedG := eG
    negativeF := heF
    negativeG := heG
    clearsLeft := ?_
    clearsRight := ?_
    ordinary := ⟨LinearEquiv.refl _ _, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
    parabolic := par
    leftFlag := fl
    rightFlag := fr
    functorial := fun e => (transport lineF _ _ e).some
    nontrivialSections := hnz
    vanishingSections := hz
    upstairs := ?_ }⟩⟩
  · intro v
    obtain ⟨n, a, ha⟩ := clears leftChart (⟨X, 0⟩ : A) hl v
    refine ⟨n, ⟨(a.re, a.im), ?_⟩⟩
    have hx : leftChart (⟨X, 0⟩ : A) = transition 1 := by
      apply QuadraticAlgebra.ext <;> simp [leftChart, chartMap, transition]
    rw [hx] at ha
    simpa [leftChart, chartMap, chartLineMap] using ha.symm
  · intro v
    obtain ⟨n, a, ha⟩ := clears rightChart (⟨X, 0⟩ : B) hr v
    refine ⟨n, ⟨(a.re, a.im), ?_⟩⟩
    have hx : rightChart (⟨X, 0⟩ : B) = transition (-1) := by
      apply QuadraticAlgebra.ext <;> simp [rightChart, chartMap, transition, reverseChart]
    rw [hx] at ha
    simpa [rightChart, chartMap, chartLineMap] using ha.symm
  · rintro ⟨e⟩
    obtain ⟨v, hv⟩ := hnz
    obtain ⟨E⟩ := transport lineF _ _ e
    exact hv (E.injective ((hz (E v)).trans E.map_zero.symm))

end

end OMA.R_mo_299682_R1
