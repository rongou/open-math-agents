import OMAStatements.S_mo_506801

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_506801.main := by
  intro C D E _ _ _ p q _ hqp hpres hfib_es hfib_ff
  have : p.EssSurj := ⟨fun d => hfib_es d⟩
  have : p.Full := ⟨fun {c₁ c₂} g => by
    obtain ⟨c', hc', α, hα_cart, hα_eq⟩ := hqp (q.obj (p.obj c₁)) c₂ (q.map g)
    have hα_q : OMA.S_mo_506801.IsLocallyCartesian q (p.map α) := hpres α hα_cart
    have hg_eq : q.map g = eqToHom hc'.symm ≫ q.map (p.map α) := by
      change q.map g = eqToHom hc'.symm ≫ (p ⋙ q).map α
      rw [hα_eq, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
    obtain ⟨v, ⟨hv_q, hv_comp⟩, _⟩ := hα_q (p.obj c₁) hc'.symm g hg_eq
    obtain ⟨u, hu_eq, _⟩ := hfib_ff hc'.symm v hv_q
    exact ⟨u ≫ α, by rw [p.map_comp, hu_eq, hv_comp]⟩⟩
  have : p.Faithful := ⟨fun {c₁ c₂} f₁ f₂ hfeq => by
    obtain ⟨c', hc', α, hα_cart, hα_eq⟩ := hqp (q.obj (p.obj c₁)) c₂ (q.map (p.map f₁))
    have hf₁_eq : (p ⋙ q).map f₁ = eqToHom hc'.symm ≫ (p ⋙ q).map α := by
      rw [hα_eq, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
      rfl
    have hf₂_eq : (p ⋙ q).map f₂ = eqToHom hc'.symm ≫ (p ⋙ q).map α := by
      change q.map (p.map f₂) = _
      rw [← hfeq]
      exact hf₁_eq
    obtain ⟨u₁, ⟨hu₁_q, hu₁_comp⟩, _⟩ := hα_cart c₁ hc'.symm f₁ hf₁_eq
    obtain ⟨u₂, ⟨hu₂_q, hu₂_comp⟩, _⟩ := hα_cart c₁ hc'.symm f₂ hf₂_eq
    have hα_q : OMA.S_mo_506801.IsLocallyCartesian q (p.map α) := hpres α hα_cart
    have hg_eq : q.map (p.map f₁) = eqToHom hc'.symm ≫ q.map (p.map α) := hf₁_eq
    obtain ⟨v, _, hv_uniq⟩ := hα_q (p.obj c₁) hc'.symm (p.map f₁) hg_eq
    have hp₁ : p.map u₁ = v := hv_uniq (p.map u₁) ⟨hu₁_q, by rw [← p.map_comp, hu₁_comp]⟩
    have hp₂ : p.map u₂ = v := hv_uniq (p.map u₂) ⟨hu₂_q, by rw [← p.map_comp, hu₂_comp, hfeq]⟩
    obtain ⟨u, _, hu_uniq⟩ := hfib_ff hc'.symm v (by rw [← hp₁]; exact hu₁_q)
    have hu₁₂ : u₁ = u₂ := (hu_uniq u₁ hp₁).trans (hu_uniq u₂ hp₂).symm
    rw [← hu₁_comp, ← hu₂_comp, hu₁₂]⟩
  exact ⟨inferInstance, inferInstance, inferInstance⟩
