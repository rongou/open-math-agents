import OMAStatements.S_mo_280136
import Mathlib.Tactic

/-- Each part is a direct computation from linearity of the given maps and the stated identities. -/
theorem OMA.solution : type_of% @OMA.S_mo_280136.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro k M Y _ _ _ _ _ dM dY hM hY
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro σ f m
      simp only [map_sub, map_zsmul, hY, hM, map_zero, smul_zero, sub_zero, neg_smul]
      abel
    · intro f
      simp [sub_eq_zero]
    · intro f g h
      simp [neg_smul, sub_neg_eq_add]
  · intro X A M T _ _ _ _ dX εX dA εA dM actR actL ten hε hdd hdε hMM hdact hεact hdL
    dsimp only
    refine ⟨?_, ?_⟩
    · intro x m
      simp [hdd, hdε, hε, hMM]
    · intro x a m
      simp only [hdact, hεact, hdL, map_add, AddMonoidHom.add_apply]
      abel
  · intro I J A _ B _ X _ M _ Y _ dX εX dM dY actX actML actMR actY
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro Φ ⟨h1, h2, h3⟩
      refine ⟨?_, ?_, ?_⟩
      · intro a a' b x α m
        simpa using h1 a a' b x α m
      · intro a b b' x m β
        simpa using h2 a b b' x m β
      · intro a b x m
        simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [h3]
        abel
    · rintro Ψ ⟨h1, h2, h3⟩
      refine ⟨?_, ?_, ?_⟩
      · intro a a' b x α m
        simpa using h1 a a' b x α m
      · intro a b b' x m β
        simpa using h2 a b b' x m β
      · intro a b x m
        simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [h3]
        abel
    · intro Φ
      rfl
    · intro Ψ
      rfl
  · intro I J a₀ A _ B _ M _ Y _ idA compA dA εA dM dY actML actMR actY hid hML hcomp hMR hdA hεA hdM
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro Φ ⟨h1, h2, h3⟩
      refine ⟨fun b b' m β => h2 a₀ b b' (idA a₀) m β, fun b m => ?_⟩
      rw [h3, hdA, hεA]
      simp
    · rintro g ⟨g1, g2⟩
      refine ⟨?_, ?_, ?_⟩
      · intro a a' b α γ m
        simp [hcomp]
      · intro a b b' α m β
        simp [hMR, g1]
      · intro a b α m
        simp [g2, hdM]
    · rintro Φ ⟨h1, -, -⟩
      funext a b
      ext α m
      simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.coe_comp, Function.comp_apply]
      rw [← h1, hid]
    · intro g
      funext b
      ext m
      simp [hML]
  · intro k M Y Z _ _ _ _ _ _ _ dM dY dZ p hp
    dsimp only
    intro σ f m
    simp [hp, map_sub, map_zsmul]
  · intro E F _ _ dE dF P hE hF hP hsurj hacyc
    refine ⟨?_, ?_⟩
    · intro z hz
      obtain ⟨e0, rfl⟩ := hsurj z
      obtain ⟨e', he'1, he'2⟩ := hacyc (dE e0) (hE e0) (by rw [← hP]; exact hz)
      exact ⟨e0 - e', by rw [map_sub, he'2, sub_self], by rw [map_sub, he'1, sub_zero]⟩
    · rintro e he ⟨w, hw⟩
      obtain ⟨e1, rfl⟩ := hsurj w
      obtain ⟨e', he'1, he'2⟩ := hacyc (e - dE e1) (by rw [map_sub, he, hE, sub_zero])
        (by rw [map_sub, hw, hP, sub_self])
      exact ⟨e' + e1, by rw [map_add, he'2, sub_add_cancel]⟩
