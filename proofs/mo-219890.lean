import OMAStatements.S_mo_219890

open OMA.S_mo_219890
open Filter Topology Set

theorem OMA.solution : type_of% @OMA.S_mo_219890.main := by
  classical
  intro n G iG iT iT2 iC iCh iM iL H hH Y iY iA iS b hb
  have hmem (g : G) : g * (b (coset H g))⁻¹ ∈ H := by
    apply QuotientGroup.rightRel_apply.mp
    apply Quotient.exact
    exact hb (coset H g)
  let r : G → H := fun g => ⟨g * (b (coset H g))⁻¹, hmem g⟩
  have hr (g : G) : (r g).val * b (coset H g) = g := by
    simp [r, mul_assoc]
  have hcos (q : Cosets H) (h : H) : coset H (h.val * b q) = q := by
    trans coset H (b q)
    · symm
      apply Quotient.sound
      apply QuotientGroup.rightRel_apply.mpr
      simp [mul_assoc]
    · exact hb q
  have hrep (q : Cosets H) (h : H) : r (h.val * b q) = h := by
    apply Subtype.ext
    change (h.val * b q) * (b (coset H (h.val * b q)))⁻¹ = h.val
    rw [hcos]
    simp [mul_assoc]
  have hmaps (f : EquivariantMaps H Y) (K : Set G) (U : Set Y) :
      MapsTo f.val K U ↔
      ∀ (q : Cosets H) (h : H), h.val * b q ∈ K → h • f.val (b q) ∈ U := by
    constructor
    · intro hf q h hk
      rw [← f.property h (b q)]
      exact hf hk
    · intro hf g hg
      have hh := hf (coset H g) (r g) (by rwa [hr])
      rwa [← f.property, hr] at hh
  constructor
  · intro y
    let v : G → Y := fun g => r g • y (coset H g)
    have hv (q : Cosets H) (h : H) : v (h.val * b q) = h • y q := by
      change r (h.val * b q) • y (coset H (h.val * b q)) = _
      rw [hrep, hcos]
    have hpre (U : Set Y) :
        v ⁻¹' U = {g : G | ∃ (q : Cosets H) (h : H),
          g = h.val * b q ∧ h • y q ∈ U} := by
      ext g
      constructor
      · intro hg
        exact ⟨coset H g, r g, (hr g).symm, hg⟩
      · rintro ⟨q, h, rfl, hh⟩
        change v (h.val * b q) ∈ U
        rwa [hv]
    have hval (q : Cosets H) : v (b q) = y q := by
      simpa using hv q 1
    have heq (f : EquivariantMaps H Y) (hf : ∀ q, f.val (b q) = y q)
        (g : G) : f.val g = v g := by
      calc
        f.val g = f.val ((r g).val * b (coset H g)) := by rw [hr]
        _ = r g • f.val (b (coset H g)) := f.property _ _
        _ = v g := by rw [hf]
    constructor
    · rintro ⟨f, hf, _⟩ U hU
      rw [← hpre]
      have e : v = ⇑f.val := funext (fun g => (heq f hf g).symm)
      rw [e]
      exact f.val.continuous.isOpen_preimage U hU
    · intro ho
      have hc : Continuous v := continuous_def.mpr (fun U hU => by rw [hpre]; exact ho U hU)
      have ha (h : H) (g : G) : v (h.val * g) = h • v g := by
        calc
          v (h.val * g) = v ((h * r g).val * b (coset H g)) := by
            change v (h.val * g) = v ((h.val * (r g).val) * b (coset H g))
            rw [mul_assoc, hr]
          _ = (h * r g) • y (coset H g) := hv _ _
          _ = h • v g := mul_smul _ _ _
      let f : EquivariantMaps H Y := ⟨⟨v, hc⟩, ha⟩
      refine ⟨f, hval, ?_⟩
      intro z hz
      apply Subtype.ext
      apply ContinuousMap.ext
      exact heq z hz
  · intro T l F f
    rw [tendsto_subtype_rng, ContinuousMap.tendsto_nhds_compactOpen]
    simp only [hmaps]
