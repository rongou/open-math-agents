import OMAStatements.S_mo_481541

namespace OMA.Mo481541

/-- The rationals admitting an integer denominator congruent to 1 modulo 3. -/
private def localAtThree : AddSubgroup ℚ where
  carrier := {x | ∃ m a : ℤ, (1 + 3 * (m : ℚ)) * x = (a : ℚ)}
  zero_mem' := ⟨0, 0, by norm_num⟩
  add_mem' := by
    rintro x y ⟨m, a, hx⟩ ⟨n, b, hy⟩
    refine ⟨m + n + 3 * m * n, (1 + 3 * n) * a + (1 + 3 * m) * b, ?_⟩
    push_cast
    calc
      _ = (1 + 3 * (n : ℚ)) * ((1 + 3 * (m : ℚ)) * x) +
          (1 + 3 * (m : ℚ)) * ((1 + 3 * (n : ℚ)) * y) := by ring
      _ = _ := by rw [hx, hy]
  neg_mem' := by
    rintro x ⟨m, a, hx⟩
    exact ⟨m, -a, by simpa using congrArg Neg.neg hx⟩

private abbrev C := ↥localAtThree

private def incl : ℤ →+ C where
  toFun a := ⟨a, ⟨0, a, by norm_num⟩⟩
  map_zero' := by apply Subtype.ext; simp
  map_add' a b := by apply Subtype.ext; simp

private def embed : ℤ × C →+ (Fin 2 → ℚ) where
  toFun p := ![(p.1 : ℚ), (p.2 : ℚ)]
  map_zero' := by
    funext j
    fin_cases j <;> simp
  map_add' p q := by
    funext j
    fin_cases j <;> simp

private theorem embed_injective : Function.Injective embed := by
  intro p q h
  refine Prod.ext (Int.cast_injective (α := ℚ) ?_) (Subtype.ext ?_)
  · exact congrFun h 0
  · exact congrFun h 1

private def inject : ℤ →+ ℤ × C where
  toFun a := (-3 * a, incl a)
  map_zero' := by simp
  map_add' a b := by simp [mul_add]

private def project : ℤ × C →+ C where
  toFun p := incl p.1 + (3 : ℤ) • p.2
  map_zero' := by simp
  map_add' p q := by simp [smul_add, add_add_add_comm]

private theorem inject_injective : Function.Injective inject := by
  intro a b h
  have hfst : -3 * a = -3 * b := congrArg Prod.fst h
  omega

private theorem project_surjective : Function.Surjective project := by
  intro x
  obtain ⟨m, a, h⟩ := x.property
  refine ⟨(a, (-m) • x), Subtype.ext ?_⟩
  change (a : ℚ) + (3 : ℤ) • ((-m : ℤ) • (x : ℚ)) = (x : ℚ)
  simp only [zsmul_eq_mul, Int.cast_neg, Int.cast_ofNat]
  linarith

private theorem project_exact (p : ℤ × C) :
    (∃ a : ℤ, inject a = p) ↔ project p = 0 := by
  constructor
  · rintro ⟨a, rfl⟩
    apply Subtype.ext
    change ((-3 * a : ℤ) : ℚ) + (3 : ℤ) • (a : ℚ) = 0
    push_cast [zsmul_eq_mul]
    ring
  · obtain ⟨b, x⟩ := p
    intro h
    have hz : (b : ℚ) + 3 * (x : ℚ) = 0 := by
      simpa only [project, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddSubgroup.coe_add,
        AddSubgroup.coe_zsmul, incl, zsmul_eq_mul, Int.cast_ofNat, AddSubgroup.coe_zero]
        using congrArg Subtype.val h
    obtain ⟨m, a, ha⟩ := x.property
    have hx : ((a + m * b : ℤ) : ℚ) = (x : ℚ) := by
      push_cast
      linear_combination -ha + (m : ℚ) * hz
    refine ⟨a + m * b, Prod.ext ?_ (Subtype.ext hx)⟩
    change -3 * (a + m * b) = b
    exact_mod_cast (show (-3 : ℚ) * ((a + m * b : ℤ) : ℚ) = (b : ℚ) by
      rw [hx]
      linarith)

private theorem hom_to_int_at_one (h : C →+ ℤ) : h (incl 1) = 0 := by
  let a := h (incl 1)
  let d : ℤ := 1 + 3 * a
  have hd : (d : ℚ) ≠ 0 := by
    have hd' : d ≠ 0 := by dsimp [d]; omega
    exact_mod_cast hd'
  let y : C := ⟨(d : ℚ)⁻¹, ⟨a, 1, by
    change (1 + 3 * (a : ℚ)) * (d : ℚ)⁻¹ = (1 : ℚ)
    rw [← show (d : ℚ) = 1 + 3 * (a : ℚ) by simp [d]]
    exact mul_inv_cancel₀ hd⟩⟩
  have hy : d • y = incl 1 := by
    apply Subtype.ext
    change d • (d : ℚ)⁻¹ = ((1 : ℤ) : ℚ)
    simpa only [zsmul_eq_mul, Int.cast_one] using mul_inv_cancel₀ hd
  have hm : d * h y = a := by
    simpa only [map_zsmul, zsmul_eq_mul, Int.cast_id] using congrArg h hy
  have hunit : d * (1 - 3 * h y) = 1 := by
    calc
      _ = d - 3 * (d * h y) := by ring
      _ = 1 := by rw [hm]; dsimp [d]; ring
  change a = 0
  have hd' := Int.mul_eq_one_iff_eq_one_or_neg_one.mp hunit
  rcases hd' with ⟨hpos, _⟩ | ⟨hneg, _⟩
  · dsimp [d] at hpos
    omega
  · dsimp [d] at hneg
    omega

private theorem project_has_no_section (s : C →+ ℤ × C)
    (hs : project.comp s = AddMonoidHom.id C) : False := by
  have hf : (s (incl 1)).1 = 0 :=
    hom_to_int_at_one ((AddMonoidHom.fst ℤ C).comp s)
  let x := (s (incl 1)).2
  have he : project (s (incl 1)) = incl 1 := DFunLike.congr_fun hs (incl 1)
  have he' : (3 : ℚ) * (x : ℚ) = 1 := by
    have he'' := congrArg Subtype.val he
    change (((s (incl 1)).1 : ℤ) : ℚ) + (3 : ℤ) • (x : ℚ) = ((1 : ℤ) : ℚ) at he''
    simpa [hf, zsmul_eq_mul] using he''
  obtain ⟨m, a, ha⟩ := x.property
  have hab : (1 : ℚ) + 3 * (m : ℚ) = 3 * (a : ℚ) := by
    linear_combination (1 + 3 * (m : ℚ)) * (-he') + 3 * ha
  have hInt : (1 : ℤ) + 3 * m = 3 * a := by exact_mod_cast hab
  omega

end OMA.Mo481541

open OMA.Mo481541 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_481541.main) := by
  intro h
  let e : (ℤ × C) ≃+ embed.range := AddMonoidHom.ofInjective embed_injective
  let f := e.toAddMonoidHom.comp inject
  let g := project.comp e.symm.toAddMonoidHom
  have hf : Function.Injective f := e.injective.comp inject_injective
  have hg : Function.Surjective g := project_surjective.comp e.symm.surjective
  have hex : f.range = g.ker := by
    ext b
    rw [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
    change (∃ a, e (inject a) = b) ↔ project (e.symm b) = 0
    rw [← project_exact]
    simp only [AddEquiv.eq_symm_apply]
  obtain ⟨s, hs⟩ := h 2 embed.range ℤ C f g hf hg hex ⟨e.symm⟩
  exact project_has_no_section (e.symm.toAddMonoidHom.comp s) hs
