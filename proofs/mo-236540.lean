import OMAStatements.S_mo_236540
import Mathlib

-- Problem: mo-236540
-- Upstream: https://mathoverflow.net/questions/236540
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_236540

open OMA.S_mo_236540

theorem coeff_zero (L : ComplexLattice) (a b : ℤ)
    (h : (a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂ = 0) : a = 0 ∧ b = 0 := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.intCast_re,
    Complex.intCast_im, zero_mul, sub_zero, Complex.zero_re, Complex.add_im,
    add_zero, Complex.zero_im] at hr hi
  have ha : (a : ℝ) * (L.ω₁.re * L.ω₂.im - L.ω₁.im * L.ω₂.re) = 0 := by
    linear_combination L.ω₂.im * hr - L.ω₂.re * hi
  have hb : (b : ℝ) * (L.ω₁.re * L.ω₂.im - L.ω₁.im * L.ω₂.re) = 0 := by
    linear_combination L.ω₁.re * hi - L.ω₁.im * hr
  exact ⟨by exact_mod_cast (mul_eq_zero.mp ha).resolve_right L.nondeg,
    by exact_mod_cast (mul_eq_zero.mp hb).resolve_right L.nondeg⟩

theorem w1_ne (L : ComplexLattice) : L.ω₁ ≠ 0 := by
  intro h
  obtain ⟨hh, _⟩ := coeff_zero L 1 0 (by simp [h])
  omega

theorem w1_mem (L : ComplexLattice) : L.ω₁ ∈ L.points :=
  ⟨1, 0, by simp⟩

theorem w2_mem (L : ComplexLattice) : L.ω₂ ∈ L.points :=
  ⟨0, 1, by simp⟩

theorem hom_iff (L M : ComplexLattice) (α : ℂ) :
    α ∈ IsogenyHom L M ↔ α * L.ω₁ ∈ M.points ∧ α * L.ω₂ ∈ M.points := by
  constructor
  · intro h
    exact ⟨h _ (w1_mem L), h _ (w2_mem L)⟩
  · rintro ⟨h1, h2⟩ z ⟨a, b, rfl⟩
    have h := M.points.add_mem (M.points.zsmul_mem h1 a) (M.points.zsmul_mem h2 b)
    convert h using 1
    simp only [zsmul_eq_mul]
    ring

noncomputable def pairMap (L : ComplexLattice) : (ℤ × ℤ) →ₗ[ℤ] L.points :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun p => ⟨(p.1 : ℂ) * L.ω₁ + (p.2 : ℂ) * L.ω₂, p.1, p.2, rfl⟩
      map_zero' := by ext; simp
      map_add' := by intro p q; apply Subtype.ext; change (↑(p.1 + q.1) : ℂ) * L.ω₁ + ↑(p.2 + q.2) * L.ω₂ = _; push_cast; ring }

theorem pairMap_inj (L : ComplexLattice) : Function.Injective (pairMap L) := by
  intro p q h
  have h' := congrArg (fun x : L.points => (x : ℂ)) h
  change (p.1 : ℂ) * L.ω₁ + (p.2 : ℂ) * L.ω₂ =
    (q.1 : ℂ) * L.ω₁ + (q.2 : ℂ) * L.ω₂ at h'
  obtain ⟨h1, h2⟩ := coeff_zero L (p.1 - q.1) (p.2 - q.2) (by push_cast; linear_combination h')
  exact Prod.ext (by omega) (by omega)

noncomputable def pairEquiv (L : ComplexLattice) : (ℤ × ℤ) ≃ₗ[ℤ] L.points :=
  LinearEquiv.ofBijective (pairMap L) ⟨pairMap_inj L, by
    rintro ⟨z, a, b, rfl⟩
    exact ⟨(a,b), rfl⟩⟩

instance pointsFinite (L : ComplexLattice) : Module.Finite ℤ L.points :=
  Module.Finite.of_surjective (pairEquiv L).toLinearMap (pairEquiv L).surjective

theorem points_rank (L : ComplexLattice) : Module.finrank ℤ L.points = 2 := by
  rw [← (pairEquiv L).finrank_eq, Module.finrank_prod, Module.finrank_self]

noncomputable def evalHom (L M : ComplexLattice) : IsogenyHom L M →ₗ[ℤ] M.points :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun α => ⟨(α : ℂ) * L.ω₁, α.property _ (w1_mem L)⟩
      map_zero' := by apply Subtype.ext; simp
      map_add' := by intro x y; apply Subtype.ext; exact add_mul _ _ _ }

theorem evalHom_inj (L M : ComplexLattice) : Function.Injective (evalHom L M) := by
  intro x y h
  apply Subtype.ext
  exact mul_right_cancel₀ (w1_ne L) (congrArg (fun z : M.points => (z : ℂ)) h)

noncomputable def endEquiv (L : ComplexLattice) : EndRing L ≃ₗ[ℤ] IsogenyHom L L :=
  { toFun := fun x => ⟨x.val, x.property⟩
    invFun := fun x => ⟨x.val, x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

instance homFinite (L M : ComplexLattice) : Module.Finite ℤ (IsogenyHom L M) :=
  Module.Finite.of_injective (evalHom L M) (evalHom_inj L M)

instance homFree (L M : ComplexLattice) : Module.Free ℤ (IsogenyHom L M) :=
  Module.free_iff_isTorsionFree.mpr inferInstance

instance endFinite (L : ComplexLattice) : Module.Finite ℤ (EndRing L) :=
  Module.Finite.of_injective (endEquiv L).toLinearMap (endEquiv L).injective

theorem end_free_rank (L : ComplexLattice) :
    Module.Free ℤ (EndRing L) ∧
      (Module.finrank ℤ (EndRing L) = 1 ∨ Module.finrank ℤ (EndRing L) = 2) := by
  refine ⟨Module.free_iff_isTorsionFree.mpr inferInstance, ?_⟩
  have h := LinearMap.finrank_le_finrank_of_injective (evalHom_inj L L)
  rw [points_rank, ← (endEquiv L).finrank_eq] at h
  have hpos : 0 < Module.finrank ℤ (EndRing L) := Module.finrank_pos
  omega

theorem abstract_rank (E : Type) [Ring E] [Module.Free ℤ E] [Module.Finite ℤ E]
    (hE : Module.finrank ℤ E = 2)
    (H : Type) [AddCommGroup H] [Module.IsTorsionFree ℤ H]
    (f : E →ₗ[ℤ] H) (g : H →ₗ[ℤ] E) (d : ℕ) (hd : 0 < d)
    (hf : ∀ x, g (f x) = (d : ℤ) • x) (hg : ∀ x, f (g x) = (d : ℤ) • x) :
    Module.Free ℤ H ∧ Module.finrank ℤ H = 2 ∧
      Nonempty (H ≃ₗ[ℤ] (Fin 2 → ℤ)) ∧ Function.Injective g ∧
      ∀ x, (d : ℤ) • x ∈ LinearMap.range g := by
  have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have fi : Function.Injective f := by
    intro x y he
    have hh : (d : ℤ) • (x - y) = 0 := by rw [smul_sub, ← hf, ← hf, he, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_left hd')
  have gi : Function.Injective g := by
    intro x y he
    have hh : (d : ℤ) • (x - y) = 0 := by rw [smul_sub, ← hg, ← hg, he, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_left hd')
  let : Module.Finite ℤ H := Module.Finite.of_injective g gi
  let : Module.Free ℤ H := Module.free_iff_isTorsionFree.mpr inferInstance
  have h := le_antisymm (LinearMap.finrank_le_finrank_of_injective gi)
    (LinearMap.finrank_le_finrank_of_injective fi)
  rw [hE] at h
  refine ⟨inferInstance, h, ?_, gi, fun x => ⟨f x, hf x⟩⟩
  classical
  exact ⟨((Module.finBasis ℤ H).reindex (Fin.castOrderIso h).toEquiv).equivFun⟩

end OMA.Aux_mo_236540

namespace OMA.Aux_mo_236540

open OMA.S_mo_236540

theorem dual_exists (L M : ComplexLattice) (h : IsogenyHom L M ≠ ⊥) :
    ∃ (α β : ℂ) (d : ℕ), α ∈ IsogenyHom L M ∧ β ∈ IsogenyHom M L ∧
      0 < d ∧ β * α = (d : ℂ) ∧ α * β = (d : ℂ) := by
  obtain ⟨α, hα, hα0⟩ := (Submodule.ne_bot_iff _).mp h
  obtain ⟨⟨a,b,ha⟩, ⟨c,e,hc⟩⟩ := (hom_iff L M α).mp hα
  let D : ℤ := a * e - b * c
  have hD1 : (D : ℂ) * M.ω₁ = α * ((e : ℂ) * L.ω₁ - (b : ℂ) * L.ω₂) := by
    dsimp [D]
    push_cast
    linear_combination -(e : ℂ) * ha + (b : ℂ) * hc
  have hD2 : (D : ℂ) * M.ω₂ = α * ((a : ℂ) * L.ω₂ - (c : ℂ) * L.ω₁) := by
    dsimp [D]
    push_cast
    linear_combination -(a : ℂ) * hc + (c : ℂ) * ha
  have hD : D ≠ 0 := by
    intro hh
    rw [hh, Int.cast_zero, zero_mul] at hD1 hD2
    have hz1 := (mul_eq_zero.mp hD1.symm).resolve_left hα0
    have hz2 := (mul_eq_zero.mp hD2.symm).resolve_left hα0
    obtain ⟨he, hb⟩ := coeff_zero L e (-b) (by push_cast; linear_combination hz1)
    obtain ⟨hc', ha'⟩ := coeff_zero L (-c) a (by push_cast; linear_combination hz2)
    have hb' : b = 0 := by omega
    rw [ha', hb'] at ha
    simp only [Int.cast_zero, zero_mul, add_zero] at ha
    exact (mul_eq_zero.mp ha).elim hα0 (w1_ne L)
  let d : ℕ := (D * D).toNat
  have hpos : 0 < D * D := mul_self_pos.mpr hD
  have hdint : (d : ℤ) = D * D := Int.toNat_of_nonneg hpos.le
  have hd : 0 < d := by omega
  have hdC : (d : ℂ) = (D : ℂ) * (D : ℂ) := by exact_mod_cast hdint
  let β : ℂ := (d : ℂ) / α
  have hβa : β * α = (d : ℂ) := div_mul_cancel₀ _ hα0
  have hβa' : α * β = (d : ℂ) := by rw [mul_comm, hβa]
  refine ⟨α, β, d, hα, (hom_iff M L β).mpr ⟨?_, ?_⟩, hd, hβa, hβa'⟩
  · refine ⟨D * e, -(D * b), ?_⟩
    apply mul_left_cancel₀ hα0
    rw [← mul_assoc, hβa', hdC]
    push_cast
    linear_combination (D : ℂ) * hD1
  · refine ⟨-(D * c), D * a, ?_⟩
    apply mul_left_cancel₀ hα0
    rw [← mul_assoc, hβa', hdC]
    push_cast
    linear_combination (D : ℂ) * hD2

noncomputable def postHom (L M : ComplexLattice) (α : ℂ) (hα : α ∈ IsogenyHom L M) :
    EndRing L →ₗ[ℤ] IsogenyHom L M :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun x => ⟨α * (x : ℂ), fun z hz => by
        rw [mul_assoc]
        exact hα _ (x.property _ hz)⟩
      map_zero' := by apply Subtype.ext; exact mul_zero _
      map_add' := by intro x y; apply Subtype.ext; exact mul_add _ _ _ }

noncomputable def preHom (L M : ComplexLattice) (β : ℂ) (hβ : β ∈ IsogenyHom M L) :
    IsogenyHom L M →ₗ[ℤ] EndRing L :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun x => ⟨β * (x : ℂ), fun z hz => by
        rw [mul_assoc]
        exact hβ _ (x.property _ hz)⟩
      map_zero' := by apply Subtype.ext; exact mul_zero _
      map_add' := by intro x y; apply Subtype.ext; exact mul_add _ _ _ }

theorem ordinary_hom (L M : ComplexLattice) (hL : IsOrdinaryLattice L)
    (h : IsogenyHom L M ≠ ⊥) :
    Module.finrank ℤ (IsogenyHom L M) = 2 ∧
      Nonempty (IsogenyHom L M ≃ₗ[ℤ] (Fin 2 → ℤ)) := by
  obtain ⟨α, β, d, hα, hβ, hd, hβα, hαβ⟩ := dual_exists L M h
  let : Module.Free ℤ (EndRing L) := (end_free_rank L).1
  have ha (x : EndRing L) : preHom L M β hβ (postHom L M α hα x) = (d : ℤ) • x := by
    apply Subtype.ext
    change β * (α * (x : ℂ)) = ((d : ℤ) • (x : ℂ))
    rw [← mul_assoc, hβα, zsmul_eq_mul, Int.cast_natCast]
  have hb (x : IsogenyHom L M) : postHom L M α hα (preHom L M β hβ x) = (d : ℤ) • x := by
    apply Subtype.ext
    change α * (β * (x : ℂ)) = ((d : ℤ) • (x : ℂ))
    rw [← mul_assoc, hαβ, zsmul_eq_mul, Int.cast_natCast]
  obtain ⟨_, hr, he, _, _⟩ := abstract_rank (EndRing L) hL (IsogenyHom L M)
    (postHom L M α hα) (preHom L M β hβ) d hd ha hb
  exact ⟨hr, he⟩

theorem bot_rank (L M : ComplexLattice) (h : IsogenyHom L M = ⊥) :
    Module.finrank ℤ (IsogenyHom L M) = 0 := by
  rw [h]
  exact Module.finrank_zero_of_subsingleton

theorem ordinary_cases (L M : ComplexLattice) (hL : IsOrdinaryLattice L) :
    Module.Free ℤ (IsogenyHom L M) ∧
    (IsogenyHom L M = ⊥ → Module.finrank ℤ (IsogenyHom L M) = 0) ∧
    (IsogenyHom L M ≠ ⊥ → Module.finrank ℤ (IsogenyHom L M) = 2 ∧
      Nonempty (IsogenyHom L M ≃ₗ[ℤ] (Fin 2 → ℤ))) ∧
    (Module.finrank ℤ (IsogenyHom L M) = 0 ∨ Module.finrank ℤ (IsogenyHom L M) = 2) := by
  refine ⟨inferInstance, bot_rank L M, ordinary_hom L M hL, ?_⟩
  by_cases h : IsogenyHom L M = ⊥
  · exact Or.inl (bot_rank L M h)
  · exact Or.inr (ordinary_hom L M hL h).1

end OMA.Aux_mo_236540

namespace OMA.Aux_mo_236540

open OMA.S_mo_236540

noncomputable def rect (r : ℝ) (hr : r ≠ 0) : ComplexLattice :=
  ⟨1, (r : ℂ) * Complex.I, by simpa [Complex.mul_im] using hr⟩

theorem rect_square (r : ℝ) (hr : r ≠ 0) (n : ℤ) (hn : r ^ 2 = (n : ℝ)) :
    (rect r hr).ω₂ * (rect r hr).ω₂ = -(n : ℂ) := by
  have hh : (r : ℂ) ^ 2 = (n : ℂ) := by exact_mod_cast hn
  change ((r : ℂ) * Complex.I) * ((r : ℂ) * Complex.I) = _
  calc
    _ = (r : ℂ)^2 * (Complex.I * Complex.I) := by ring
    _ = _ := by rw [hh, Complex.I_mul_I]; ring

theorem rect_ordinary (r : ℝ) (hr : r ≠ 0) (n : ℤ) (hn : r ^ 2 = (n : ℝ)) :
    IsOrdinaryLattice (rect r hr) := by
  let L := rect r hr
  have hw : L.ω₁ = 1 := rfl
  have hs : L.ω₂ * L.ω₂ = -(n : ℂ) := rect_square r hr n hn
  have he : Function.Surjective (evalHom L L) := by
    rintro ⟨z, a, b, hz⟩
    have hm : z ∈ IsogenyHom L L := by
      apply (hom_iff L L z).mpr
      constructor
      · rw [hw, mul_one]
        exact ⟨a, b, hz⟩
      · refine ⟨-b*n, a, ?_⟩
        rw [hz, hw, mul_one, add_mul, mul_assoc, hs]
        push_cast
        ring
    refine ⟨⟨z, hm⟩, ?_⟩
    apply Subtype.ext
    change z * L.ω₁ = z
    rw [hw, mul_one]
  have h := LinearMap.finrank_le_finrank_of_surjective he
  have h' := LinearMap.finrank_le_finrank_of_injective (evalHom_inj L L)
  rw [points_rank, ← (endEquiv L).finrank_eq] at h h'
  exact le_antisymm h' h

noncomputable def L1 : ComplexLattice := rect 1 one_ne_zero
noncomputable def L2 : ComplexLattice := rect 2 (by norm_num)
noncomputable def L3 : ComplexLattice := rect (Real.sqrt 2) (by positivity)

theorem ordinary1 : IsOrdinaryLattice L1 := rect_ordinary 1 one_ne_zero 1 (by norm_num)
theorem ordinary2 : IsOrdinaryLattice L2 := rect_ordinary 2 (by norm_num) 4 (by norm_num)
theorem ordinary3 : IsOrdinaryLattice L3 := rect_ordinary _ (by positivity) 2 (by
  push_cast
  exact Real.sq_sqrt (by norm_num))

theorem L1w1 : L1.ω₁ = 1 := rfl
theorem L2w1 : L2.ω₁ = 1 := rfl
theorem L3w1 : L3.ω₁ = 1 := rfl
theorem L1w2 : L1.ω₂ = Complex.I := by simp [L1, rect]
theorem L2w2 : L2.ω₂ = 2 * Complex.I := by simp [L2, rect]
theorem L3w2 : L3.ω₂ = (Real.sqrt 2 : ℂ) * Complex.I := rfl

theorem distinct_ends : (EndRing L1 : Set ℂ) ≠ (EndRing L2 : Set ℂ) := by
  have hi : Complex.I ∈ IsogenyHom L1 L1 := by
    apply (hom_iff L1 L1 _).mpr
    rw [L1w1, L1w2, mul_one, Complex.I_mul_I]
    constructor
    · exact ⟨0, 1, by rw [L1w2]; simp⟩
    · exact ⟨-1, 0, by rw [L1w1]; simp⟩
  intro he
  have hh : Complex.I ∈ (EndRing L2 : Set ℂ) := by
    rw [← he]
    exact hi
  have hm : Complex.I ∈ IsogenyHom L2 L2 := hh
  obtain ⟨a, b, h⟩ := ((hom_iff L2 L2 _).mp hm).1
  rw [L2w1, L2w2, mul_one, mul_one] at h
  have hi' := congrArg Complex.im h
  simp [Complex.add_im, Complex.mul_im, Complex.mul_re] at hi'
  have hkR : ((1 : ℤ) : ℝ) = ((b * 2 : ℤ) : ℝ) := by push_cast; linarith
  have hk : (1 : ℤ) = b * 2 := Int.cast_injective hkR
  omega

theorem hom12 : IsogenyHom L1 L2 ≠ ⊥ := by
  apply (Submodule.ne_bot_iff _).mpr
  refine ⟨2, (hom_iff L1 L2 _).mpr ⟨?_, ?_⟩, by norm_num⟩
  · refine ⟨2, 0, ?_⟩
    rw [L1w1, L2w1]
    norm_num
  · refine ⟨0, 1, ?_⟩
    rw [L1w2, L2w2]
    simp

theorem irrational_coeff (a b : ℤ) (h : (a : ℝ) = (b : ℝ) * Real.sqrt 2) :
    a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hb
    apply irrational_sqrt_two.ne_rational a b
    have hbr : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    apply (eq_div_iff hbr).mpr
    rw [mul_comm]
    exact h.symm
  subst b
  exact ⟨by exact_mod_cast (show (a : ℝ) = 0 by simpa using h), rfl⟩

theorem hom13 : IsogenyHom L1 L3 = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro α hα
  obtain ⟨⟨a,b,h1⟩,⟨c,d,h2⟩⟩ := (hom_iff L1 L3 α).mp hα
  rw [L1w1, L3w1, L3w2, mul_one, mul_one] at h1
  rw [L1w2, L3w1, L3w2, mul_one] at h2
  have h2' : (a : ℂ) * Complex.I - (b : ℂ) * (Real.sqrt 2 : ℂ) =
      (c : ℂ) + (d : ℂ) * ((Real.sqrt 2 : ℂ) * Complex.I) := by
    rw [h1, add_mul, mul_assoc, mul_assoc, Complex.I_mul_I] at h2
    linear_combination h2
  have hre := congrArg Complex.re h2'
  have him := congrArg Complex.im h2'
  simp [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.add_re] at hre
  simp [Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_im] at him
  obtain ⟨ha, _⟩ := irrational_coeff a d him
  have hc : (c : ℝ) = ((-b : ℤ) : ℝ) * Real.sqrt 2 := by
    push_cast
    linarith
  obtain ⟨_, hb⟩ := irrational_coeff c (-b) hc
  have hb' : b = 0 := by omega
  simp [ha, hb'] at h1
  exact h1

end OMA.Aux_mo_236540

theorem OMA.solution : type_of% @OMA.S_mo_236540.main := by
  open OMA.Aux_mo_236540 in
  refine ⟨?_, end_free_rank, dual_exists, ?_, ?_, ?_⟩
  · intro E _ _ _ hE H _ _ f g d hd hf hg
    exact abstract_rank E hE H f g d hd hf hg
  · intro L M hL _
    exact ordinary_cases L M hL
  · exact ⟨L1, L2, ordinary1, ordinary2, distinct_ends, (ordinary_hom L1 L2 ordinary1 hom12).1⟩
  · exact ⟨L1, L3, ordinary1, ordinary3, bot_rank L1 L3 hom13⟩
