import OMAStatements.S_mo_308539

open OMA.S_mo_308539

theorem OMA.solution : type_of% @OMA.S_mo_308539.main := by
  intro G _ α s hs c hc
  have cen : ∀ (z : Z G) (g : G), g * (z : G) = (z : G) * g :=
    fun z g => Subgroup.mem_center_iff.mp z.2 g
  have zc : ∀ a b : Z G, a * b = b * a := fun a b => Subtype.ext (cen b a)
  have memZ : ∀ g : G, g ∈ Z G ↔ π g = 1 := fun g => (QuotientGroup.eq_one_iff g).symm
  constructor
  · rintro ⟨F, hF⟩
    have he : (Z G).map (F : G →* G) = Z G :=
      (Subgroup.characteristic_iff_map_eq.mp inferInstance) F
    let β : Q G ≃* Q G := QuotientGroup.congr (Z G) (Z G) F he
    have hβ : ∀ g : G, π (F g) = β (π g) := fun g => rfl
    have mem : ∀ x : Q G, F (s x) * (s (β x))⁻¹ ∈ Z G := by
      intro x
      rw [memZ, map_mul, map_inv, hβ, hs, hs, mul_inv_cancel]
    obtain ⟨u, hu⟩ : ∃ u : Q G → Z G, ∀ x, F (s x) = (u x : G) * s (β x) :=
      ⟨fun x => ⟨F (s x) * (s (β x))⁻¹, mem x⟩, fun x => by simp⟩
    refine ⟨β, u, fun x y => ?_⟩
    apply Subtype.ext
    simp only [Subgroup.coe_mul]
    rw [← hF]
    apply mul_right_cancel (b := s (β (x * y)))
    calc F (c x y : G) * (u (x * y) : G) * s (β (x * y))
        = F (c x y : G) * F (s (x * y)) := by rw [mul_assoc, ← hu]
      _ = F (s x) * F (s y) := by rw [← map_mul, ← hc, map_mul]
      _ = (u x : G) * s (β x) * ((u y : G) * s (β y)) := by rw [hu, hu]
      _ = (u x : G) * (u y : G) * (s (β x) * s (β y)) := by
          rw [mul_assoc (u x : G), ← mul_assoc (s (β x)), cen (u y) (s (β x))]; group
      _ = (u x : G) * (u y : G) * (c (β x) (β y) : G) * s (β (x * y)) := by
          rw [hc, map_mul β]; group
  · rintro ⟨β, t, ht⟩
    have memz : ∀ g : G, g * (s (π g))⁻¹ ∈ Z G := by
      intro g
      rw [memZ, map_mul, map_inv, hs, mul_inv_cancel]
    obtain ⟨z, hz⟩ : ∃ z : G → Z G, ∀ g, g = (z g : G) * s (π g) :=
      ⟨fun g => ⟨g * (s (π g))⁻¹, memz g⟩, fun g => by simp⟩
    have pz : ∀ a : Z G, π (a : G) = 1 := fun a => (memZ _).mp a.2
    have key : ∀ g h : G, z (g * h) = z g * z h * c (π g) (π h) := by
      intro g h
      apply Subtype.ext
      simp only [Subgroup.coe_mul]
      have e1 := hz (g * h)
      rw [map_mul] at e1
      apply mul_right_cancel (b := s (π g * π h))
      rw [← e1, mul_assoc _ (c (π g) (π h) : G), ← hc]
      calc g * h = (z g : G) * s (π g) * ((z h : G) * s (π h)) := by rw [← hz g, ← hz h]
        _ = (z g : G) * (s (π g) * (z h : G)) * s (π h) := by group
        _ = (z g : G) * ((z h : G) * s (π g)) * s (π h) := by rw [cen (z h) (s (π g))]
        _ = (z g : G) * (z h : G) * (s (π g) * s (π h)) := by group
    let f : G → G := fun g => ((α (z g) * t (π g) : Z G) : G) * s (β (π g))
    have hzz : ∀ g h : G, α (z (g * h)) * t (π (g * h)) =
        α (z g) * t (π g) * (α (z h) * t (π h)) * c (β (π g)) (β (π h)) := by
      intro g h
      rw [key, map_mul, map_mul, map_mul π, mul_assoc, ht]
      calc α (z g) * α (z h) * (t (π g) * t (π h) * c (β (π g)) (β (π h)))
          = α (z g) * (α (z h) * t (π g)) * t (π h) * c (β (π g)) (β (π h)) := by
            simp only [mul_assoc]
        _ = α (z g) * (t (π g) * α (z h)) * t (π h) * c (β (π g)) (β (π h)) := by
            rw [zc (α (z h))]
        _ = _ := by simp only [mul_assoc]
    have fmul : ∀ g h, f (g * h) = f g * f h := by
      intro g h
      show ((α (z (g * h)) * t (π (g * h)) : Z G) : G) * s (β (π (g * h))) =
        ((α (z g) * t (π g) : Z G) : G) * s (β (π g)) *
          (((α (z h) * t (π h) : Z G) : G) * s (β (π h)))
      rw [hzz, map_mul π, map_mul β, Subgroup.coe_mul, mul_assoc, ← hc]
      have e := cen (α (z h) * t (π h)) (s (β (π g)))
      calc _ = ((α (z g) * t (π g) : Z G) : G) * ((α (z h) * t (π h) : Z G) : G) *
              (s (β (π g)) * s (β (π h))) := rfl
        _ = ((α (z g) * t (π g) : Z G) : G) *
              (s (β (π g)) * ((α (z h) * t (π h) : Z G) : G)) * s (β (π h)) := by
            rw [e]; group
        _ = _ := by group
    let fh : G →* G := MonoidHom.mk' f fmul
    have fz : ∀ w : Z G, f w = α w := by
      intro w
      have p1 : π (w : G) = 1 := pz w
      have s1 : s 1 = (c 1 1 : G) := by
        have h := hc 1 1
        rw [mul_one] at h
        exact mul_right_cancel h
      have zw : z w = w * (c 1 1)⁻¹ := by
        apply Subtype.ext
        have h := hz (w : G)
        rw [p1, s1] at h
        simp only [Subgroup.coe_mul, Subgroup.coe_inv]
        exact (eq_mul_inv_of_mul_eq h.symm)
      have a1 : α (c 1 1) = t 1 * c 1 1 := by
        have h := ht 1 1
        rw [mul_one, map_one, zc (α (c 1 1)), mul_assoc] at h
        exact mul_left_cancel h
      show ((α (z w) * t (π (w : G)) : Z G) : G) * s (β (π (w : G))) = α w
      rw [p1, map_one, s1, zw, map_mul, map_inv, a1]
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      group
    have pf : ∀ g, π (f g) = β (π g) := by
      intro g
      show π (((α (z g) * t (π g) : Z G) : G) * s (β (π g))) = β (π g)
      rw [map_mul, pz, one_mul, hs]
    have inj : Function.Injective fh := by
      rw [injective_iff_map_eq_one]
      intro g hg
      have h1 : π g = 1 := by
        have := pf g
        change f g = 1 at hg
        rw [hg, map_one] at this
        exact β.injective (by rw [← this, map_one])
      have gm : g ∈ Z G := (memZ g).mpr h1
      have h2 := fz ⟨g, gm⟩
      change f g = 1 at hg
      rw [hg] at h2
      have h3 : α ⟨g, gm⟩ = 1 := Subtype.ext h2.symm
      rw [map_eq_one_iff α α.injective] at h3
      exact congrArg Subtype.val h3
    have surj : Function.Surjective fh := by
      intro w
      let g0 := s (β.symm (π w))
      have hk : (f g0)⁻¹ * w ∈ Z G := by
        rw [memZ, map_mul, map_inv, pf, hs, MulEquiv.apply_symm_apply, inv_mul_cancel]
      refine ⟨g0 * (α.symm ⟨_, hk⟩ : G), ?_⟩
      change f (g0 * (α.symm ⟨_, hk⟩ : G)) = w
      rw [fmul, fz, MulEquiv.apply_symm_apply]
      simp
    exact ⟨MulEquiv.ofBijective fh ⟨inj, surj⟩, fun w => fz w⟩
