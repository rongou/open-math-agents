import OMAStatements.S_mo_233276

namespace OMA.Mo233276Proof

open OMA.S_mo_233276

private theorem short_exp (t : ℂ) (v : Column) :
    x t v = v + t • raiseShort v + (t^2 / 2) • raiseShort (raiseShort v) := by
  rcases v with ⟨a,b,c,d,e,f,g⟩
  simp only [x, Equiv.coe_fn_mk, shortStep, raiseShort, Prod.smul_mk, Prod.mk_add_mk,
    smul_eq_mul, Prod.mk.injEq]
  and_intros <;> ring

private theorem long_exp (t : ℂ) (v : Column) :
    y t v = v + t • raiseLong v + (t^2 / 2) • raiseLong (raiseLong v) := by
  rcases v with ⟨a,b,c,d,e,f,g⟩
  simp [y, longStep, raiseLong, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]

private theorem range_exp (z : ℂ → Equiv.Perm Column) (E : Column → Column)
    (h : ∀ t v, z t v = v + t • E v + (t^2 / 2) • E (E v)) :
    Set.range z = rootElements E := by
  ext u
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, h t⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, Equiv.ext fun v => (h t v).trans (ht v).symm⟩

private def longHom : Multiplicative ℂ →* Equiv.Perm Column where
  toFun t := y t.toAdd
  map_one' := by
    apply Equiv.ext
    rintro ⟨a,b,c,d,e,f,g⟩
    change longStep 0 (a,b,c,d,e,f,g) = (a,b,c,d,e,f,g)
    simp [longStep]
  map_mul' s t := by
    apply Equiv.ext
    rintro ⟨a,b,c,d,e,f,g⟩
    change longStep (s.toAdd + t.toAdd) (a,b,c,d,e,f,g) =
      longStep s.toAdd (longStep t.toAdd (a,b,c,d,e,f,g))
    simp [longStep, add_mul, add_comm, add_left_comm]

private theorem longHom_inj : Function.Injective longHom := by
  intro s t h
  have hc := congrArg (fun u : Equiv.Perm Column => (u (0,0,1,0,0,0,0)).2.1) h
  change (0 : ℂ) + s.toAdd * 1 = 0 + t.toAdd * 1 at hc
  exact Multiplicative.toAdd.injective (by simpa using hc)

private theorem long_range : longHom.range = radicalA1 := by
  apply le_antisymm
  · rintro _ ⟨t, rfl⟩
    exact Subgroup.subset_closure ⟨t.toAdd, rfl⟩
  · rw [radicalA1, Subgroup.closure_le]
    rintro _ ⟨t, rfl⟩
    exact ⟨Multiplicative.ofAdd t, rfl⟩

private noncomputable def longEquiv : Multiplicative ℂ ≃* radicalA1 :=
  (MonoidHom.ofInjective longHom_inj).trans (MulEquiv.subgroupCongr long_range)

private def br {G : Type*} [Group G] (a b : G) : G := a * b * a⁻¹ * b⁻¹

private def shortGen : radicalG2 :=
  ⟨x 1, Subgroup.subset_closure (Or.inl ⟨1, rfl⟩)⟩

private def longGen : radicalG2 :=
  ⟨y 1, Subgroup.subset_closure (Or.inr ⟨1, rfl⟩)⟩

private theorem step_x (t : ℂ) (v : Column) : x t v = shortStep t v := rfl
private theorem step_y (t : ℂ) (v : Column) : y t v = longStep t v := rfl
private theorem inv_x (t : ℂ) (v : Column) : (x t)⁻¹ v = shortStep (-t) v := rfl
private theorem inv_y (t : ℂ) (v : Column) : (y t)⁻¹ v = longStep (-t) v := rfl

private theorem obstruction :
    br shortGen longGen * br shortGen (br shortGen longGen) ≠
      br shortGen (br shortGen longGen) * br shortGen longGen := by
  intro h
  have hc := congrArg (fun u : radicalG2 => (u.val (0,0,0,0,0,0,1)).2.1) h
  change
    (((br (x 1) (y 1)) * br (x 1) (br (x 1) (y 1))) (0,0,0,0,0,0,1)).2.1 =
    ((br (x 1) (br (x 1) (y 1)) * (br (x 1) (y 1))) (0,0,0,0,0,0,1)).2.1 at hc
  norm_num [br, mul_inv_rev, Equiv.Perm.mul_apply, step_x, step_y, inv_x, inv_y,
    shortStep, longStep] at hc

private theorem br_in_ker {G : Type*} [Group G] (f : G →* radicalA1)
    (a b : G) : f (br a b) = 1 := by
  have h : f a * f b = f b * f a := by
    apply longEquiv.symm.injective
    simp only [map_mul]
    exact mul_comm _ _
  simp only [br, map_mul, map_inv, h]
  group

private theorem ker_comm {A : Type} [CommGroup A] {φ : radicalA1 →* MulAut A}
    {p q : SemidirectProduct A radicalA1 φ}
    (hp : SemidirectProduct.rightHom p = 1) (hq : SemidirectProduct.rightHom q = 1) :
    p * q = q * p := by
  have hp' : p ∈ (SemidirectProduct.rightHom (φ := φ)).ker := hp
  have hq' : q ∈ (SemidirectProduct.rightHom (φ := φ)).ker := hq
  rw [← SemidirectProduct.range_inl_eq_ker_rightHom] at hp' hq'
  obtain ⟨a, rfl⟩ := hp'
  obtain ⟨b, rfl⟩ := hq'
  rw [← map_mul, ← map_mul, mul_comm]

end OMA.Mo233276Proof

open OMA.S_mo_233276 OMA.Mo233276Proof in
theorem OMA.solution : type_of% @OMA.S_mo_233276.main := by
  refine ⟨?_, ?_, ?_, ⟨longEquiv, fun _ => rfl⟩, ?_⟩
  · rintro ⟨a,b,c,d,e,f,g⟩
    simp [raiseShort, raiseLong]
  · rw [radicalG2, range_exp x raiseShort short_exp, range_exp y raiseLong long_exp]
  · rw [radicalA1, range_exp y raiseLong long_exp]
  · rintro A _ φ ⟨F⟩
    apply obstruction
    apply F.injective
    simp only [map_mul]
    exact ker_comm
      (br_in_ker (SemidirectProduct.rightHom.comp F.toMonoidHom) shortGen longGen)
      (br_in_ker (SemidirectProduct.rightHom.comp F.toMonoidHom) shortGen
        (br shortGen longGen))
