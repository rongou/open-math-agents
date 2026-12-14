import OMAStatements.S_mo_474055
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_474055.main := by
  intro X P _ _ _ _
  constructor
  · rintro ⟨R, hR, htr, f, hsurj, hiff⟩
    have hD : IsClosed {x : X | R x x} :=
      hR.preimage (continuous_id.prodMk continuous_id)
    haveI : CompactSpace {x : X // R x x} := isCompact_iff_compactSpace.mp hD.isCompact
    letI t : TopologicalSpace P := TopologicalSpace.coinduced f inferInstance
    have hcont : Continuous f := continuous_coinduced_rng
    have hR1 : IsClosed {xa : {x : X // R x x} × {x : X // R x x} | R xa.1.1 xa.2.1} :=
      hR.preimage ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
    have hR2 : IsClosed {xa : {x : X // R x x} × {x : X // R x x} | R xa.2.1 xa.1.1} :=
      hR.preimage ((continuous_subtype_val.comp continuous_snd).prodMk
        (continuous_subtype_val.comp continuous_fst))
    have hclmap : ∀ A : Set {x : X // R x x}, IsClosed A → IsClosed (f '' A) := by
      intro A hA
      rw [isClosed_coinduced]
      have hT : IsClosed {xa : {x : X // R x x} × {x : X // R x x} |
          xa.2 ∈ A ∧ R xa.1.1 xa.2.1 ∧ R xa.2.1 xa.1.1} :=
        (hA.preimage continuous_snd).inter (hR1.inter hR2)
      have heq : f ⁻¹' (f '' A) = Prod.fst '' {xa : {x : X // R x x} × {x : X // R x x} |
          xa.2 ∈ A ∧ R xa.1.1 xa.2.1 ∧ R xa.2.1 xa.1.1} := by
        ext x
        constructor
        · rintro ⟨a, ha, hfa⟩
          exact ⟨(x, a), ⟨ha, (hiff x a).mpr hfa.ge, (hiff a x).mpr hfa.le⟩, rfl⟩
        · rintro ⟨⟨x', a⟩, ⟨ha, h1, h2⟩, rfl⟩
          exact ⟨a, ha, le_antisymm ((hiff a x').mp h2) ((hiff x' a).mp h1)⟩
      rw [heq]
      exact (hT.isCompact.image continuous_fst).isClosed
    have hle : IsClosed {uv : P × P | uv.1 ≤ uv.2} := by
      rw [← isOpen_compl_iff, isOpen_prod_iff]
      intro p q hpq
      obtain ⟨x0, rfl⟩ := hsurj p
      obtain ⟨y0, rfl⟩ := hsurj q
      have hK : ∀ z : {x : X // R x x}, IsCompact (f ⁻¹' {f z}) := by
        intro z
        have h1 := hclmap {z} isClosed_singleton
        rw [Set.image_singleton] at h1
        exact (h1.preimage hcont).isCompact
      have hsub : (f ⁻¹' {f x0}) ×ˢ (f ⁻¹' {f y0}) ⊆
          {xa : {x : X // R x x} × {x : X // R x x} | R xa.1.1 xa.2.1}ᶜ := by
        rintro ⟨x, y⟩ ⟨hx, hy⟩ hxy
        have hx' : f x = f x0 := hx
        have hy' : f y = f y0 := hy
        apply hpq
        show f x0 ≤ f y0
        rw [← hx', ← hy']
        exact (hiff x y).mp hxy
      obtain ⟨U, V, hU, hV, hKU, hKV, hUV⟩ :=
        generalized_tube_lemma (hK x0) (hK y0) hR1.isOpen_compl hsub
      refine ⟨(f '' Uᶜ)ᶜ, (f '' Vᶜ)ᶜ, (hclmap _ hU.isClosed_compl).isOpen_compl,
        (hclmap _ hV.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
      · rintro ⟨x, hx, hfx⟩
        exact hx (hKU hfx)
      · rintro ⟨y, hy, hfy⟩
        exact hy (hKV hfy)
      · rintro ⟨p', q'⟩ ⟨hp', hq'⟩ hle'
        obtain ⟨x, rfl⟩ := hsurj p'
        obtain ⟨y, rfl⟩ := hsurj q'
        have hxU : x ∈ U := by
          by_contra h
          exact hp' ⟨x, h, rfl⟩
        have hyV : y ∈ V := by
          by_contra h
          exact hq' ⟨y, h, rfl⟩
        exact hUV (Set.mk_mem_prod hxU hyV) ((hiff x y).mpr hle')
    haveI : OrderClosedTopology P := ⟨hle⟩
    exact ⟨{x : X | R x x}, t, hD, inferInstance, hle, f, hcont, hsurj⟩
  · rintro ⟨D, t, hD, hT2, hcl, f, hf, hsurj⟩
    letI := t
    haveI : CompactSpace D := isCompact_iff_compactSpace.mp hD.isCompact
    refine ⟨fun x y => x ∈ D ∧ y ∈ D ∧ ∀ (hx : x ∈ D) (hy : y ∈ D), f ⟨x, hx⟩ ≤ f ⟨y, hy⟩,
      ?_, ?_, ?_⟩
    · have h1 : IsClosed {ab : D × D | f ab.1 ≤ f ab.2} := hcl.preimage (hf.prodMap hf)
      have h2 := (h1.isCompact.image (f := fun ab : D × D => ((ab.1 : X), (ab.2 : X)))
        (by fun_prop)).isClosed
      convert h2 using 1
      ext ⟨x, y⟩
      constructor
      · rintro ⟨hx, hy, h⟩
        exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), h hx hy, rfl⟩
      · rintro ⟨⟨a, b⟩, hab, heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨a.2, b.2, fun _ _ => hab⟩
    · intro x y z hxy hyz
      exact ⟨hxy.1, hyz.2.1, fun hx hz => le_trans (hxy.2.2 hx hxy.2.1) (hyz.2.2 hyz.1 hz)⟩
    · refine ⟨fun x => f ⟨x.1, x.2.1⟩, ?_, ?_⟩
      · intro p
        obtain ⟨d, rfl⟩ := hsurj p
        exact ⟨⟨d.1, d.2, d.2, fun _ _ => le_refl _⟩, rfl⟩
      · intro x y
        exact ⟨fun h => h.2.2 _ _, fun h => ⟨x.2.1, y.2.1, fun _ _ => h⟩⟩
