import OMAStatements.S_mo_446913

open OMA.S_mo_446913

theorem OMA.solution : type_of% @OMA.S_mo_446913.main := by
  intro X Y _ _ n _hn x y q hq hb hfib f g hf hg h
  have h1 := congrFun h (Quotient.mk _ (⟨q, hb⟩ : GenLoop (Fin n) X x))
  simp only [induced, Quotient.map_mk] at h1
  obtain ⟨F⟩ := Quotient.exact h1
  let s := Function.surjInv hq.surjective
  have hs : ∀ w, q (s w) = w := Function.surjInv_eq hq.surjective
  let G : unitInterval × X → Y := fun p => F (p.1, s p.2)
  have key : ∀ t z, G (t, q z) = F (t, z) := by
    intro t z
    change F (t, s (q z)) = F (t, z)
    rcases hfib (s (q z)) z (hs (q z)) with e | ⟨ha, hz⟩
    · rw [e]
    · rw [F.eq_fst t ha, F.eq_fst t hz]
      change f (q (s (q z))) = f (q z)
      rw [hs]
  have hcont : Continuous G := by
    apply hq.continuous_lift_prod_right
    have : (fun p : unitInterval × (Fin n → unitInterval) => G (p.1, q p.2)) = fun p => F p := by
      funext p
      exact key p.1 p.2
    rw [this]
    exact F.continuous
  refine ⟨⟨⟨G, hcont⟩, ?_, ?_⟩⟩
  · intro w
    obtain ⟨z, rfl⟩ := hq.surjective w
    change G (0, q z) = f (q z)
    rw [key]
    simp
  · intro w
    obtain ⟨z, rfl⟩ := hq.surjective w
    change G (1, q z) = g (q z)
    rw [key]
    simp
