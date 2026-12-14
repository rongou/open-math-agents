import OMAStatements.S_mo_503463

open OMA.S_mo_503463

namespace MO503463

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

abbrev DualClosed (C : PointedCone ℝ V) : Prop :=
  ∀ x : V, x ∈ C ↔ ∀ f : V →ₗ[ℝ] ℝ, (∀ z ∈ C, 0 ≤ f z) → 0 ≤ f x

abbrev Sharp (C : PointedCone ℝ V) : Prop :=
  ∀ y ∈ C, y ≠ (0 : V) → -y ∉ C

variable {C F : PointedCone ℝ V} {x y : V}

lemma lastParameter (hd : DualClosed C) (hs : Sharp C)
    (hx : x ∈ C) (hy : y ∈ C) (hn : y ≠ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ x - t • y ∈ C ∧
      ∀ e : ℝ, 0 < e → x - (t + e) • y ∉ C := by
  classical
  let S : Set ℝ := {t | 0 ≤ t ∧ x - t • y ∈ C}
  have h0 : (0 : ℝ) ∈ S := ⟨le_rfl, by simpa only [zero_smul, sub_zero] using hx⟩
  have quotBound (f : V →ₗ[ℝ] ℝ) (hf : ∀ z ∈ C, 0 ≤ f z) (hp : 0 < f y)
      (t : ℝ) (ht : t ∈ S) : t ≤ f x / f y := by
    apply (le_div_iff₀ hp).2
    simpa only [map_sub, f.map_smul, smul_eq_mul, sub_nonneg] using
      hf (x - t • y) ht.2
  obtain ⟨f, hf, hp⟩ :
      ∃ f : V →ₗ[ℝ] ℝ, (∀ z ∈ C, 0 ≤ f z) ∧ 0 < f y := by
    by_contra h
    apply hs y hy hn
    apply (hd (-y)).2
    intro g hg
    rw [map_neg, neg_nonneg]
    exact le_of_not_gt fun hg' => h ⟨g, hg, hg'⟩
  have hb : BddAbove S := ⟨f x / f y, by
    intro t ht
    exact quotBound f hf hp t ht⟩
  have hT : 0 ≤ sSup S := le_csSup hb h0
  refine ⟨sSup S, hT, (hd _).2 ?_, ?_⟩
  · intro g hg
    rw [map_sub, g.map_smul, smul_eq_mul, sub_nonneg]
    rcases eq_or_lt_of_le (hg y hy) with hz | hpos
    · rw [← hz, mul_zero]
      exact hg x hx
    · exact (le_div_iff₀ hpos).1 (csSup_le (s := S) ⟨0, h0⟩ (quotBound g hg hpos))
  · intro e he hm
    have ht : sSup S + e ∈ S := ⟨add_nonneg hT he.le, hm⟩
    linarith only [he, le_csSup hb ht]

def face (C : PointedCone ℝ V) (x : V) : PointedCone ℝ V where
  carrier := {z | z ∈ C ∧ ∃ a : ℝ, 0 ≤ a ∧ a • x - z ∈ C}
  zero_mem' := ⟨C.zero_mem, 0, le_rfl, by simpa only [zero_smul, sub_zero] using C.zero_mem⟩
  add_mem' := by
    rintro u v ⟨hu, a, ha, hau⟩ ⟨hv, b, hb, hbv⟩
    refine ⟨C.add_mem hu hv, a + b, add_nonneg ha hb, ?_⟩
    rw [add_smul, show a • x + b • x - (u + v) = (a • x - u) + (b • x - v) by abel]
    exact C.add_mem hau hbv
  smul_mem' := by
    rintro ⟨c, hc⟩ v ⟨hv, a, ha, hav⟩
    change c • v ∈ C ∧ ∃ b : ℝ, 0 ≤ b ∧ b • x - c • v ∈ C
    refine ⟨PointedCone.smul_mem C hc hv, c * a, mul_nonneg hc ha, ?_⟩
    rw [mul_smul, ← smul_sub]
    exact PointedCone.smul_mem C hc hav

lemma face_isFace (C : PointedCone ℝ V) (x : V) : (face C x).IsFaceOf C := by
  apply PointedCone.IsFaceOf.of_mem_of_add_mem_left
  · intro z hz
    exact hz.1
  · rintro u v hu hv ⟨_, a, ha, hm⟩
    refine ⟨hu, a, ha, ?_⟩
    rw [show a • x - u = (a • x - (u + v)) + v by abel]
    exact C.add_mem hm hv

lemma self_mem_face (hx : x ∈ C) : x ∈ face C x :=
  ⟨hx, 1, zero_le_one, by simpa only [one_smul, sub_self] using C.zero_mem⟩

lemma face_le (hF : F.IsFaceOf C) (hx : x ∈ F) : face C x ≤ F := by
  rintro z ⟨hz, a, ha, hm⟩
  exact hF.mem_of_add_mem_right hm hz
    (by simpa only [sub_add_cancel] using PointedCone.smul_mem F ha hx)

lemma descend (hd : DualClosed C) (hs : Sharp C) (hF : F.IsFaceOf C)
    (hx : x ∈ F) (hy : y ∈ F) (hn : y ≠ 0) :
    ∃ (G : PointedCone ℝ V) (t : ℝ),
      G.IsFaceOf C ∧ G < F ∧ 0 ≤ t ∧ x - t • y ∈ G := by
  obtain ⟨t, ht, hz, hmax⟩ := lastParameter hd hs (hF.le hx) (hF.le hy) hn
  have hzF : x - t • y ∈ F :=
    hF.mem_of_add_mem_left hz (PointedCone.smul_mem C ht (hF.le hy))
      (by simpa only [sub_add_cancel] using hx)
  refine ⟨face C (x - t • y), t, face_isFace C _, lt_of_le_not_ge (face_le hF hzF) ?_,
    ht, self_mem_face hz⟩
  intro h
  obtain ⟨_, a, ha, hm⟩ := h hy
  rcases eq_or_lt_of_le ha with he | hp
  · subst a
    exact hs y (hF.le hy) hn (by simpa only [zero_smul, zero_sub] using hm)
  · apply hmax a⁻¹ (inv_pos.mpr hp)
    have hscale := PointedCone.smul_mem C (inv_nonneg.mpr ha) hm
    rw [smul_sub, inv_smul_smul₀ hp.ne'] at hscale
    simpa only [add_smul, sub_sub] using hscale

lemma marking (F : PointedCone ℝ V) :
    ∃ y ∈ F, (∃ z ∈ F, z ≠ (0 : V)) → y ≠ 0 := by
  by_cases h : ∃ z ∈ F, z ≠ (0 : V)
  · obtain ⟨z, hz, hn⟩ := h
    exact ⟨z, hz, fun _ => hn⟩
  · exact ⟨0, F.zero_mem, fun e => (h e).elim⟩

lemma finiteHull (hf : {F : PointedCone ℝ V | F.IsFaceOf C}.Finite)
    (hd : DualClosed C) (hs : Sharp C) :
    ∃ s : Finset V, PointedCone.hull ℝ (s : Set V) = C := by
  classical
  choose p hp hpn using (marking (V := V))
  let A : Set (PointedCone ℝ V) := {F | F.IsFaceOf C}
  have hA : A.Finite := hf
  have hS : (p '' A).Finite := hA.image p
  refine ⟨hS.toFinset, ?_⟩
  rw [hS.coe_toFinset]
  let K := PointedCone.hull ℝ (p '' A)
  change K = C
  apply le_antisymm
  · apply Submodule.span_le.2
    rintro z ⟨F, hF, rfl⟩
    exact (show F.IsFaceOf C from hF).le (hp F)
  · have wf : A.WellFoundedOn (· < ·) := hA.wellFoundedOn
    -- CHECK: Set.WellFoundedOn.induction
    refine wf.induction (P := fun F => F ≤ K)
      (show C ∈ A from PointedCone.IsFaceOf.refl C) ?_
    intro F hF ih x hx
    by_cases h : x = 0
    · subst x
      exact K.zero_mem
    have hpK : p F ∈ K :=
      PointedCone.subset_hull (R := ℝ) (s := p '' A) ⟨F, hF, rfl⟩
    obtain ⟨G, t, hG, hlt, ht, hz⟩ :=
      descend hd hs (show F.IsFaceOf C from hF) hx (hp F) (hpn F ⟨x, hx, h⟩)
    have hzK : x - t • p F ∈ K := (ih G hG hlt) hz
    simpa only [sub_add_cancel] using K.add_mem hzK (PointedCone.smul_mem K ht hpK)

end MO503463

theorem OMA.solution : type_of% @OMA.S_mo_503463.main := by
  intro V _ _ C hf hd hs
  exact MO503463.finiteHull hf hd hs
