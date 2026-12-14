import OMAStatements.S_mo_457481
import Mathlib

namespace OMA.W203

theorem shear_surj (F : Set (ℝ × ℝ)) (a y : ℝ) :
    ∃ x : ℝ, x + Metric.infDist (x, y) F / 2 = a := by
  set D := Metric.infDist ((a, y) : ℝ × ℝ) F with hD
  have hD0 : 0 ≤ D := Metric.infDist_nonneg
  have hc : Continuous (fun x : ℝ => x + Metric.infDist ((x, y) : ℝ × ℝ) F / 2) := by
    have := (Metric.continuous_infDist_pt (α := ℝ × ℝ) F).comp
      (continuous_id.prodMk continuous_const : Continuous fun x : ℝ => ((x, y) : ℝ × ℝ))
    exact continuous_id.add (this.div_const 2)
  have h1 : Metric.infDist ((a - D, y) : ℝ × ℝ) F ≤ D + D := by
    have := Metric.infDist_le_infDist_add_dist (x := ((a - D, y) : ℝ × ℝ)) (y := ((a, y) : ℝ × ℝ))
      (s := F)
    have hd : dist ((a - D, y) : ℝ × ℝ) (a, y) = D := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp [abs_of_nonneg hD0, hD0]
    linarith
  have hab : a - D ≤ a := by linarith
  have := intermediate_value_Icc hab hc.continuousOn
  have hmem : a ∈ Set.Icc ((a - D) + Metric.infDist ((a - D, y) : ℝ × ℝ) F / 2)
      (a + Metric.infDist ((a, y) : ℝ × ℝ) F / 2) := by
    constructor <;> linarith
  obtain ⟨x, _, hx⟩ := this hmem
  exact ⟨x, hx⟩

theorem shear_anti (F : Set (ℝ × ℝ)) (p q : ℝ × ℝ) :
    dist p q ≤ 2 * dist ((p.1 + Metric.infDist p F / 2, p.2) : ℝ × ℝ)
      (q.1 + Metric.infDist q F / 2, q.2) := by
  have e1 := Metric.infDist_le_infDist_add_dist (x := p) (y := q) (s := F)
  have e2 := Metric.infDist_le_infDist_add_dist (x := q) (y := p) (s := F)
  rw [dist_comm q p] at e2
  have hpq : dist p q = max |p.1 - q.1| |p.2 - q.2| := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  rw [hpq] at e1 e2 ⊢
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  simp only
  set u := p.1 - q.1
  set v := p.2 - q.2
  set e := Metric.infDist p F - Metric.infDist q F with he
  have hE : |e| ≤ max |u| |v| := by rw [abs_le]; constructor <;> linarith
  have hx : p.1 + Metric.infDist p F / 2 - (q.1 + Metric.infDist q F / 2) = u + e / 2 := by
    rw [he]; ring
  rw [hx]
  rcases le_total |u| |v| with h | h
  · rw [max_eq_right h]
    have := le_max_right |u + e / 2| |v|
    have := abs_nonneg v
    linarith
  · rw [max_eq_left h] at hE ⊢
    have h3 : |u| ≤ |u + e / 2| + |e| / 2 := by
      have := abs_sub (u + e / 2) (e / 2)
      have h4 : u + e / 2 - e / 2 = u := by ring
      rw [h4, abs_div, abs_two] at this
      exact this
    have := le_max_left |u + e / 2| |v|
    linarith

noncomputable def shear (F : Set (ℝ × ℝ)) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := by
  let g : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 + Metric.infDist p F / 2, p.2)
  have hinj : Function.Injective g := by
    intro p q h
    have := shear_anti F p q
    have h' : dist (g p) (g q) = 0 := by rw [h, dist_self]
    have : dist p q ≤ 0 := by simpa [g, h'] using this
    exact dist_le_zero.1 this
  have hsurj : Function.Surjective g := by
    intro r
    obtain ⟨x, hx⟩ := shear_surj F r.1 r.2
    exact ⟨(x, r.2), Prod.ext hx rfl⟩
  let e := Equiv.ofBijective g ⟨hinj, hsurj⟩
  have hc : Continuous g := by
    have := Metric.continuous_infDist_pt (α := ℝ × ℝ) F
    exact (continuous_fst.add (this.div_const 2)).prodMk continuous_snd
  have hci : Continuous e.symm := by
    have : LipschitzWith 2 e.symm := by
      refine LipschitzWith.of_dist_le_mul fun a b => ?_
      have := shear_anti F (e.symm a) (e.symm b)
      have ha : g (e.symm a) = a := e.apply_symm_apply a
      have hb : g (e.symm b) = b := e.apply_symm_apply b
      simp only [g] at ha hb
      rw [ha, hb] at this
      simpa using this
    exact this.continuous
  exact { toEquiv := e, continuous_toFun := hc, continuous_invFun := hci }

theorem shear_apply (F : Set (ℝ × ℝ)) (p : ℝ × ℝ) :
    shear F p = (p.1 + Metric.infDist p F / 2, p.2) := rfl

theorem shear_snd (F : Set (ℝ × ℝ)) (p : ℝ × ℝ) : (shear F p).2 = p.2 := rfl

theorem shear_fix (F : Set (ℝ × ℝ)) (hF : IsClosed F) (hne : F.Nonempty) (p : ℝ × ℝ) :
    shear F p = p ↔ p ∈ F := by
  rw [shear_apply, hF.mem_iff_infDist_zero hne]
  constructor
  · intro h
    have := congrArg Prod.fst h
    simp only at this
    linarith
  · intro h
    rw [h]
    simp

noncomputable def vshear (F : Set (ℝ × ℝ)) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
  (Homeomorph.prodComm ℝ ℝ).trans ((shear (Prod.swap ⁻¹' F)).trans (Homeomorph.prodComm ℝ ℝ))

theorem vshear_apply (F : Set (ℝ × ℝ)) (p : ℝ × ℝ) :
    vshear F p = Prod.swap (shear (Prod.swap ⁻¹' F) (Prod.swap p)) := rfl

theorem vshear_fst (F : Set (ℝ × ℝ)) (p : ℝ × ℝ) : (vshear F p).1 = p.1 := rfl

theorem vshear_fix (F : Set (ℝ × ℝ)) (hF : IsClosed F) (hne : F.Nonempty) (p : ℝ × ℝ) :
    vshear F p = p ↔ p ∈ F := by
  have hF' : IsClosed (Prod.swap ⁻¹' F) := hF.preimage continuous_swap
  have hne' : (Prod.swap ⁻¹' F).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨Prod.swap x, by simpa using hx⟩
  rw [vshear_apply]
  have := shear_fix _ hF' hne' (Prod.swap p)
  constructor
  · intro h
    have h2 : shear (Prod.swap ⁻¹' F) (Prod.swap p) = Prod.swap p := by
      have := congrArg Prod.swap h
      simpa using this
    simpa using this.1 h2
  · intro h
    rw [this.2 (by simpa using h)]
    simp

open OMA.S_mo_457481 in
def hor : Subgroup OriginGroup where
  carrier := {g | ∀ p : Plane, ((g : Plane ≃ₜ Plane) p).2 = p.2}
  mul_mem' := by
    intro a b ha hb p
    show ((a : Plane ≃ₜ Plane) ((b : Plane ≃ₜ Plane) p)).2 = p.2
    rw [ha, hb]
  one_mem' := fun p => rfl
  inv_mem' := by
    intro a ha p
    have := ha (((a : Plane ≃ₜ Plane)).symm p)
    rw [Homeomorph.apply_symm_apply] at this
    exact this.symm

open OMA.S_mo_457481 in
def ver : Subgroup OriginGroup where
  carrier := {g | ∀ p : Plane, ((g : Plane ≃ₜ Plane) p).1 = p.1}
  mul_mem' := by
    intro a b ha hb p
    show ((a : Plane ≃ₜ Plane) ((b : Plane ≃ₜ Plane) p)).1 = p.1
    rw [ha, hb]
  one_mem' := fun p => rfl
  inv_mem' := by
    intro a ha p
    have := ha (((a : Plane ≃ₜ Plane)).symm p)
    rw [Homeomorph.apply_symm_apply] at this
    exact this.symm

open OMA.S_mo_457481 in
theorem key (U : Subgroup OriginGroup) (hU : galoisClosure U = U)
    (W : Subgroup OriginGroup) (h : Plane ≃ₜ Plane)
    (hfix : ∀ p, h p = p ↔ p ∈ MulAction.fixedPoints U Plane)
    (hW : ∀ h0 : h ∈ MulAction.stabilizer (Plane ≃ₜ Plane) (0 : Plane),
      (⟨h, h0⟩ : OriginGroup) ∈ W) :
    galoisClosure (U ⊓ W) = U := by
  have h0F : (0 : Plane) ∈ MulAction.fixedPoints U Plane := fun g => g.1.2
  have h0 : h ∈ MulAction.stabilizer (Plane ≃ₜ Plane) (0 : Plane) := (hfix 0).2 h0F
  have hG : (⟨h, h0⟩ : OriginGroup) ∈ U := by
    rw [← hU]
    rw [galoisClosure, mem_fixingSubgroup_iff]
    intro y hy
    exact (hfix y).2 hy
  have hfp : MulAction.fixedPoints (↥(U ⊓ W)) Plane = MulAction.fixedPoints U Plane := by
    ext x
    constructor
    · intro hx
      have := hx ⟨⟨h, h0⟩, hG, hW h0⟩
      exact (hfix x).1 this
    · intro hx g
      exact hx ⟨g.1, g.2.1⟩
  rw [galoisClosure, hfp]
  exact hU

open OMA.S_mo_457481 in
theorem aux : ∀ U : Subgroup OriginGroup, galoisClosure U = U →
    sInf {V : Subgroup OriginGroup | V ≤ U ∧ galoisClosure V = U} = ⊥ := by
  intro U hU
  set F := MulAction.fixedPoints U Plane with hFdef
  have hFc : IsClosed F := by
    have : F = ⋂ g : U, {x : Plane | ((g : OriginGroup) : Plane ≃ₜ Plane) x = x} := by
      ext x; simp only [hFdef, MulAction.mem_fixedPoints, Set.mem_iInter, Set.mem_ofPred_eq]
      rfl
    rw [this]
    exact isClosed_iInter fun g => isClosed_eq (Homeomorph.continuous _) continuous_id
  have hFne : F.Nonempty := ⟨0, fun g => g.1.2⟩
  have k1 := key U hU hor (shear F) (shear_fix F hFc hFne) (fun _ p => shear_snd F p)
  have k2 := key U hU ver (vshear F) (vshear_fix F hFc hFne) (fun _ p => vshear_fst F p)
  rw [eq_bot_iff]
  refine le_trans (le_inf (sInf_le ⟨inf_le_left, k1⟩) (sInf_le ⟨inf_le_left, k2⟩)) ?_
  intro g hg
  rw [Subgroup.mem_bot]
  have a := hg.1.2
  have b := hg.2.2
  apply Subtype.ext
  apply Homeomorph.ext
  intro p
  exact Prod.ext (b p) (a p)

end OMA.W203

theorem OMA.solution : type_of% @OMA.S_mo_457481.main := OMA.W203.aux
