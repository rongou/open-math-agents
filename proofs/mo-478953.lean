import OMAStatements.S_mo_478953

/-!
# A connected self-normalizing subgroup which is not closed

Ian Gershon Teixeira asked whether a connected subgroup of a real Lie group is
closed whenever the quotient of its normalizer by the subgroup is finite.

Take the invertible complex affine transformations, and restrict both coefficients
to a proper dense connected subfield whose punctured field is also connected.
Conjugating translation by one and dilation by two recovers both coefficients
of a normalizing affine map. Thus the subgroup is its own normalizer.

The field construction, included here, chooses algebraically independent points
in every closed separator of the complex plane and reserves one generator outside
the field. For earlier work on connected subfields see Jean Dieudonné, “Sur les
corps topologiques connexes”, C. R. Acad. Sci. Paris 221 (1945), 396–398.

Source: https://mathoverflow.net/questions/478953
-/


noncomputable section
namespace AffineSubfield
structure Aff where
  scale : ℂˣ
  shift : ℂ

theorem Aff.ext {x y : Aff} (hs : x.scale = y.scale) (ht : x.shift = y.shift) : x = y := by
  cases x
  cases y
  simp_all

noncomputable instance : Mul Aff := ⟨fun f g => ⟨f.scale * g.scale, ↑f.scale * g.shift + f.shift⟩⟩
instance : One Aff := ⟨⟨1,0⟩⟩
noncomputable instance : Inv Aff := ⟨fun f => ⟨f.scale⁻¹, -((f.scale : ℂ)⁻¹ * f.shift)⟩⟩
@[simp] theorem scale_mul (x y : Aff) : (x*y).scale = x.scale*y.scale := rfl
@[simp] theorem shift_mul (x y : Aff) : (x*y).shift = ↑x.scale*y.shift+x.shift := rfl
@[simp] theorem scale_one : (1:Aff).scale = 1 := rfl
@[simp] theorem shift_one : (1:Aff).shift = 0 := rfl
@[simp] theorem scale_inv (x : Aff) : x⁻¹.scale = x.scale⁻¹ := rfl
@[simp] theorem shift_inv (x : Aff) : x⁻¹.shift = -((x.scale:ℂ)⁻¹*x.shift) := rfl

noncomputable instance : Group Aff where
  mul_assoc f g h := by apply Aff.ext <;> simp [mul_assoc] <;> ring
  one_mul f := by apply Aff.ext <;> simp
  mul_one f := by apply Aff.ext <;> simp
  inv_mul_cancel f := by apply Aff.ext <;> simp [Units.val_inv_eq_inv_val]

def fieldGroup (F : Subfield ℂ) : Subgroup Aff where
  carrier := {f | (f.scale : ℂ) ∈ F ∧ f.shift ∈ F}
  one_mem' := ⟨F.one_mem, F.zero_mem⟩
  mul_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    exact ⟨F.mul_mem hx hy,F.add_mem (F.mul_mem hx hy') hx'⟩
  inv_mem' := by
    rintro x ⟨hx,hy⟩
    refine ⟨?_,F.neg_mem (F.mul_mem (F.inv_mem hx) hy)⟩
    simpa [Units.val_inv_eq_inv_val] using F.inv_mem hx

private def translate : Aff := ⟨1,1⟩
private noncomputable def double : Aff := ⟨Units.mk0 2 (by norm_num),0⟩

private theorem conj_shift (f h : Aff) :
    (f*h*f⁻¹).shift = ↑f.scale * h.shift + (1-(h.scale:ℂ))*f.shift := by
  simp only [shift_mul, scale_mul, Units.val_mul, shift_inv]
  field_simp [f.scale.ne_zero]
  ring

theorem normalizer_fieldGroup (F : Subfield ℂ) : Subgroup.normalizer (fieldGroup F) = fieldGroup F := by
  apply le_antisymm _ (Subgroup.le_normalizer)
  intro f hf
  have ht : translate ∈ fieldGroup F := ⟨F.one_mem,F.one_mem⟩
  have hd : double ∈ fieldGroup F := ⟨(show (2:ℂ) ∈ F by simpa using F.add_mem F.one_mem F.one_mem),F.zero_mem⟩
  have ht' := (Subgroup.mem_normalizer_iff.mp hf translate).mp ht
  have hd' := (Subgroup.mem_normalizer_iff.mp hf double).mp hd
  change (↑(f*translate*f⁻¹).scale : ℂ) ∈ F ∧ (f*translate*f⁻¹).shift ∈ F at ht'
  change (↑(f*double*f⁻¹).scale : ℂ) ∈ F ∧ (f*double*f⁻¹).shift ∈ F at hd'
  refine ⟨?_,?_⟩
  · have ht0 := ht'.2
    rw [conj_shift] at ht0
    simpa [translate] using ht0
  · have hd0 := hd'.2
    rw [conj_shift] at hd0
    change (f.scale : ℂ)*0 + (1-2)*f.shift ∈ F at hd0
    have hy : -f.shift ∈ F := by convert hd0 using 1 <;> ring
    simpa using F.neg_mem hy

end AffineSubfield
end


noncomputable section
open Set
namespace AffineSubfield

/-- A dense set that hits every closed separator in an ambient space is preconnected. -/
theorem preconnected_of_meets_separators {X : Type*} [TopologicalSpace X] {s : Set X}
    (hd : Dense s)
    (hits : ∀ u v : Set X, IsOpen u → IsOpen v → u.Nonempty → v.Nonempty → Disjoint u v →
      ∃ x ∈ s, x ∉ u ∪ v) : IsPreconnected s := by
  intro u v hu hv hcover hsu hsv
  by_cases hempty : Disjoint u v
  · obtain ⟨x,hx,h⟩ := hits u v hu hv (hsu.mono inter_subset_right)
      (hsv.mono inter_subset_right) hempty
    exact (h (hcover hx)).elim
  · have hn : (u ∩ v).Nonempty := Set.not_disjoint_iff_nonempty_inter.mp hempty
    obtain ⟨x,hxs,hxu⟩ := hd.exists_mem_open (hu.inter hv) hn
    exact ⟨x,hxs,hxu⟩

/-- A single choice of nonzero points in the separators suffices for both
connectivity assertions used by the affine group construction. -/
theorem field_parts_connected {F : Subfield ℂ} (denseF : Dense ((F : Set ℂ) \ {0}))
    (hits : ∀ u v : Set ℂ, IsOpen u → IsOpen v → u.Nonempty → v.Nonempty → Disjoint u v →
      ∃ x ∈ (F : Set ℂ) \ {0}, x ∉ u ∪ v) :
    IsConnected (F : Set ℂ) ∧ IsConnected ((F : Set ℂ) \ {0}) := by
  refine ⟨⟨⟨0,F.zero_mem⟩,preconnected_of_meets_separators (denseF.mono sdiff_subset) ?_⟩,
      ⟨⟨1,F.one_mem,by simp⟩,preconnected_of_meets_separators denseF hits⟩⟩
  intro u v hu hv un vn hd
  obtain ⟨x,hx,hn⟩ := hits u v hu hv un vn hd
  exact ⟨x,hx.1,hn⟩
end AffineSubfield
end


noncomputable section
open Set Topology
namespace AffineSubfield

def coords (f : Aff) : ℂ × ℂ := (f.scale,f.shift)
noncomputable instance : TopologicalSpace Aff := TopologicalSpace.induced coords inferInstance

theorem embedCoords : IsEmbedding coords := by
  apply Function.Injective.isEmbedding_induced
  intro x y h
  apply Aff.ext
  · apply Units.ext
    exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

instance : T2Space Aff := embedCoords.t2Space
instance : SecondCountableTopology Aff := embedCoords.isInducing.secondCountableTopology

theorem coords_field (F : Subfield ℂ) : coords '' (fieldGroup F : Set Aff) =
    ((F : Set ℂ) \ {0}) ×ˢ (F : Set ℂ) := by
  ext ⟨x,y⟩
  constructor
  · rintro ⟨f,hf,h⟩
    rcases hf with ⟨hx,hy⟩
    change ((f.scale : ℂ),f.shift) = (x,y) at h
    cases h
    exact ⟨⟨hx,f.scale.ne_zero⟩,hy⟩
  · rintro ⟨⟨hx,hn⟩,hy⟩
    exact ⟨⟨Units.mk0 x hn,y⟩,⟨hx,hy⟩,rfl⟩

theorem connected_field_group (F : Subfield ℂ) (hF : IsConnected (F : Set ℂ))
    (hU : IsConnected ((F : Set ℂ) \ {0})) : IsConnected (fieldGroup F : Set Aff) := by
  refine ⟨⟨1,(fieldGroup F).one_mem⟩,embedCoords.isInducing.isPreconnected_image.mp ?_⟩
  rw [coords_field]
  exact (hU.prod hF).isPreconnected

def translation (b : ℂ) : Aff := ⟨1,b⟩

theorem translation_continuous : Continuous translation := by
  apply embedCoords.isInducing.continuous_iff.mpr
  exact continuous_const.prodMk continuous_id

theorem nonclosed_field_group (F : Subfield ℂ) (hF : Dense (F : Set ℂ)) (h : F ≠ ⊤) :
    ¬ IsClosed (fieldGroup F : Set Aff) := by
  intro hc
  have he : translation ⁻¹' (fieldGroup F : Set Aff) = (F : Set ℂ) := by
    ext x
    change ((1:ℂ) ∈ F ∧ x ∈ F) ↔ x ∈ F
    simp
  have hcF := he ▸ hc.preimage translation_continuous
  have hall := hF.closure_eq
  rw [hcF.closure_eq] at hall
  exact h (SetLike.coe_injective (show (F : Set ℂ) = (⊤ : Subfield ℂ) from hall))

end AffineSubfield
end


noncomputable section
/-
The two-segment argument adapts Mathlib.Analysis.Normed.Module.Connected,
Copyright 2023 Sébastien Gouëzel, Apache 2.0. The cardinal estimate works for
all sets strictly smaller than the continuum, including uncountable sets.
-/
open Set Metric
open scoped Convex Cardinal
namespace AffineSubfield

private theorem small_compl_nonempty {X : Type} (hsz : Cardinal.mk X = Cardinal.continuum)
    {s : Set X} (hs : Cardinal.mk s < Cardinal.continuum) : sᶜ.Nonempty := by
  by_contra h
  have e : s = univ := Set.eq_univ_of_forall fun x => by
    by_contra hx
    exact h ⟨x,hx⟩
  rw [e, Cardinal.mk_univ, hsz] at hs
  exact lt_irrefl _ hs

private theorem mk_indices_le_of_disjoint {T V : Type} {s : Set V} (f : T → Set V)
    (hsub : ∀ t, f t ⊆ s) (hd : Pairwise (fun t u => Disjoint (f t) (f u))) :
    Cardinal.mk {t : T | (f t).Nonempty} ≤ Cardinal.mk s := by
  classical
  let pick (t : {t : T | (f t).Nonempty}) : s := ⟨t.property.choose, hsub t t.property.choose_spec⟩
  apply Cardinal.mk_le_of_injective (f := pick)
  intro a b hab
  by_contra h
  have hd' := Set.disjoint_left.mp (hd (fun e => h (Subtype.ext e)))
  apply hd' a.property.choose_spec
  have eq' : a.property.choose = b.property.choose := congrArg Subtype.val hab
  exact eq' ▸ b.property.choose_spec

theorem pathConnected_compl_small {s : Set ℂ} (hs : Cardinal.mk s < Cardinal.continuum) :
    IsPathConnected sᶜ := by
  have h : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two
  obtain ⟨a,ha⟩ := small_compl_nonempty Cardinal.mk_complex hs
  refine ⟨a, ha, ?_⟩
  intro b hb
  rcases eq_or_ne a b with rfl | hab
  · exact JoinedIn.refl ha
  /- Assume `b ≠ a`. Write `a = c - x` and `b = c + x` for some nonzero `x`. Choose `y` which
  is linearly independent from `x`. Then the segments joining `a = c - x` to `c + ty` are pairwise
  disjoint for varying `t` (except for the endpoint `a`) so fewer than continuum many of them can
  intersect `s`. In the same way, there are fewer than continuum many `t`s for which the segment
  from `b = c + x` to `c + ty` intersects `s`. Choosing `t` outside of these exceptional sets,
  one gets a path in the complement of `s` from `a` to `z = c + ty` and then to `b`.
  -/
  let c := (2 : ℝ)⁻¹ • (a + b)
  let x := (2 : ℝ)⁻¹ • (b - a)
  have Ia : c - x = a := by
    simp only [c, x]
    module
  have Ib : c + x = b := by
    simp only [c, x]
    module
  have x_ne_zero : x ≠ 0 := by simpa [x] using sub_ne_zero.2 hab.symm
  obtain ⟨y, hy⟩ : ∃ y, LinearIndependent ℝ ![x, y] :=
    exists_linearIndependent_pair_of_one_lt_rank h x_ne_zero
  have A : Cardinal.mk {t : ℝ | ([c + x -[ℝ] c + t • y] ∩ s).Nonempty} ≤ Cardinal.mk s := by
    apply mk_indices_le_of_disjoint _ (fun t ↦ inter_subset_right)
    intro t t' htt'
    apply disjoint_iff_inter_eq_empty.2
    have N : {c + x} ∩ s = ∅ := by
      simpa only [singleton_inter_eq_empty, mem_compl_iff, Ib] using hb
    rw [inter_assoc, inter_comm s, inter_assoc, inter_self, ← inter_assoc, ← subset_empty_iff, ← N]
    apply inter_subset_inter_left
    apply Eq.subset
    apply segment_inter_eq_endpoint_of_linearIndependent_of_ne hy htt'.symm
  have B : Cardinal.mk {t : ℝ | ([c - x -[ℝ] c + t • y] ∩ s).Nonempty} ≤ Cardinal.mk s := by
    apply mk_indices_le_of_disjoint _ (fun t ↦ inter_subset_right)
    intro t t' htt'
    apply disjoint_iff_inter_eq_empty.2
    have N : {c - x} ∩ s = ∅ := by
      simpa only [singleton_inter_eq_empty, mem_compl_iff, Ia] using ha
    rw [inter_assoc, inter_comm s, inter_assoc, inter_self, ← inter_assoc, ← subset_empty_iff, ← N]
    apply inter_subset_inter_left
    rw [sub_eq_add_neg _ x]
    apply Eq.subset
    apply segment_inter_eq_endpoint_of_linearIndependent_of_ne _ htt'.symm
    convert! hy.units_smul ![-1, 1]
    simp [← List.ofFn_inj]
  obtain ⟨t, ht⟩ : Set.Nonempty ({t : ℝ | ([c + x -[ℝ] c + t • y] ∩ s).Nonempty}
      ∪ {t : ℝ | ([c - x -[ℝ] c + t • y] ∩ s).Nonempty})ᶜ := small_compl_nonempty Cardinal.mk_real ((Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum (A.trans_lt hs) (B.trans_lt hs)))
  let z := c + t • y
  simp only [compl_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, not_nonempty_iff_eq_empty]
    at ht
  have JA : JoinedIn sᶜ a z := by
    apply JoinedIn.of_segment_subset
    rw [subset_compl_iff_disjoint_right, disjoint_iff_inter_eq_empty]
    convert! ht.2
    exact Ia.symm
  have JB : JoinedIn sᶜ b z := by
    apply JoinedIn.of_segment_subset
    rw [subset_compl_iff_disjoint_right, disjoint_iff_inter_eq_empty]
    convert! ht.1
    exact Ib.symm
  exact JA.trans JB.symm
end AffineSubfield
end


noncomputable section
open Set
open scoped Cardinal
namespace AffineSubfield

abbrev Cut := {p : TopologicalSpace.Opens ℂ × TopologicalSpace.Opens ℂ //
    (p.1 : Set ℂ).Nonempty ∧ (p.2 : Set ℂ).Nonempty ∧
    Disjoint (p.1 : Set ℂ) (p.2 : Set ℂ)}

def boundary (c : Cut) : Set ℂ := ((c.val.1 : Set ℂ) ∪ (c.val.2 : Set ℂ))ᶜ

theorem boundary_large (c : Cut) : Cardinal.continuum ≤ Cardinal.mk (boundary c) := by
  by_contra! h
  have connected := (pathConnected_compl_small h).isConnected.isPreconnected
  have hb : (boundary c)ᶜ = (c.val.1 : Set ℂ) ∪ (c.val.2 : Set ℂ) := compl_compl _
  rw [hb] at connected
  obtain ⟨u, hu⟩ := c.property.1
  obtain ⟨v, hv⟩ := c.property.2.1
  obtain ⟨x, _, hx, hy⟩ := connected _ _ c.val.1.isOpen c.val.2.isOpen (Subset.rfl)
    ⟨u, Or.inl hu, hu⟩ ⟨v, Or.inr hv, hv⟩
  exact Set.disjoint_left.mp c.property.2.2 hx hy

theorem mk_complex_opens_le : Cardinal.mk (TopologicalSpace.Opens ℂ) ≤ Cardinal.continuum := by
  obtain ⟨b,hb⟩ := TopologicalSpace.exists_seq_basis ℂ
  let code (u : TopologicalSpace.Opens ℂ) : Set ℕ := {i | b i ⊆ u}
  rw [← Cardinal.mk_set_nat]
  apply Cardinal.mk_le_of_injective (f := code)
  intro u v huv
  apply SetLike.coe_injective
  apply hb.eq_of_forall_subset_iff u.isOpen v.isOpen
  rintro _ ⟨i,rfl⟩
  exact Set.ext_iff.mp huv i

theorem mk_cut_le : Cardinal.mk Cut ≤ Cardinal.continuum := by
  apply (Cardinal.mk_subtype_le _).trans
  rw [Cardinal.mk_prod, ← Cardinal.continuum_mul_self]
  simpa only [Cardinal.lift_id] using mul_le_mul' mk_complex_opens_le mk_complex_opens_le

theorem exists_outside_small (c : Cut) {s : Set ℂ} (hs : Cardinal.mk s < Cardinal.continuum) :
    ∃ z ∈ boundary c, z ∉ s := by
  by_contra! h
  exact (not_le_of_gt hs) ((boundary_large c).trans (Cardinal.mk_le_mk_of_subset h))

end AffineSubfield
end


noncomputable section
open Set
open scoped Cardinal
namespace AffineSubfield

/-- A family chosen successively outside the algebraic closure of its predecessors
is algebraically independent. It suffices to remove the largest element from each
finite support. -/
theorem independent_of_earlier {ι : Type} [LinearOrder ι] (f : ι → ℂ)
    (h : ∀ i, Transcendental (IntermediateField.adjoin ℚ (f '' Iio i)) (f i)) :
    AlgebraicIndependent ℚ f := by
  classical
  apply algebraicIndependent_of_finite_type
  intro t ht
  suffices hfin : ∀ s : Finset ι, AlgebraicIndepOn ℚ f (s : Set ι) by
    simpa only [Set.Finite.coe_toFinset] using hfin ht.toFinset
  intro s
  induction s using Finset.induction_on_max with
  | empty =>
    rw [Finset.coe_empty]
    exact algebraicIndependent_empty_type_iff.mpr (algebraMap ℚ ℂ).injective
  | insert i s hlt ih =>
    rw [Finset.coe_insert]
    apply ih.insert
    intro alg
    refine h i (IsAlgebraic.tower_top_of_subalgebra_le (B :=
      (IntermediateField.adjoin ℚ (f '' Iio i)).toSubalgebra) ?_ alg)
    apply Algebra.adjoin_le
    rintro _ ⟨j,hj,rfl⟩
    exact IntermediateField.subset_adjoin _ _ ⟨j,hlt j hj,rfl⟩

theorem algebraic_forbidden_small {s : Set ℂ} (hs : Cardinal.mk s < Cardinal.continuum) :
    Cardinal.mk {z : ℂ | IsAlgebraic (IntermediateField.adjoin ℚ s) z} < Cardinal.continuum := by
  have hQ : Cardinal.mk ℚ < Cardinal.continuum :=
    Cardinal.mk_le_aleph0.trans_lt Cardinal.aleph0_lt_continuum
  have hfield := (IntermediateField.cardinalMk_adjoin_le ℚ s).trans_lt
    (max_lt (max_lt hQ hs) Cardinal.aleph0_lt_continuum)
  exact (Algebraic.cardinalMk_le_max (IntermediateField.adjoin ℚ s) ℂ).trans_lt
    (max_lt hfield Cardinal.aleph0_lt_continuum)

theorem choose_large_sets {ι : Type} (hι : Cardinal.mk ι ≤ Cardinal.continuum)
    (sets : ι → Set ℂ) (hsets : ∀ i, Cardinal.continuum ≤ Cardinal.mk (sets i)) :
    ∃ f : ι → ℂ, (∀ i, f i ∈ sets i) ∧ AlgebraicIndependent ℚ f := by
  classical
  obtain ⟨order, wf, hord⟩ := Cardinal.exists_ord_eq_type_lt ι
  let step (i : ι) (old : (j : ι) → j < i → ℂ) :
      ∃ z ∈ sets i, Transcendental
        (IntermediateField.adjoin ℚ (range fun j : Iio i => old j j.property)) z := by
    let s := range fun j : Iio i => old j j.property
    have hs : Cardinal.mk s < Cardinal.continuum :=
      Cardinal.mk_range_le.trans_lt ((Cardinal.mk_Iio_lt i hord).trans_le hι)
    by_contra! hall
    apply (not_le_of_gt (algebraic_forbidden_small hs))
    exact (hsets i).trans (Cardinal.mk_le_mk_of_subset (fun z hz => by
      simpa [Transcendental, s] using hall z hz))
  let f : ι → ℂ := wellFounded_lt.fix fun i old => (step i old).choose
  have spec (i : ι) : f i ∈ sets i ∧
      Transcendental (IntermediateField.adjoin ℚ (f '' Iio i)) (f i) := by
    have h := (step i (fun j _ => f j)).choose_spec
    have eqn : f i = (step i (fun j _ => f j)).choose :=
      WellFounded.fix_eq wellFounded_lt _ i
    rw [eqn]
    have he : f '' Iio i = range (fun j : Iio i => f j) := by
      ext z
      exact ⟨fun ⟨j,hj,hz⟩ => ⟨⟨j,hj⟩,hz⟩, fun ⟨j,hz⟩ => ⟨j,j.2,hz⟩⟩
    rw [he]
    exact h
  exact ⟨f,fun i => (spec i).1,independent_of_earlier f fun i => (spec i).2⟩

end AffineSubfield
end


noncomputable section
open Set Metric
open scoped Cardinal IntermediateField.algebraAdjoinAdjoin
namespace AffineSubfield

private theorem dense_of_cut_hits {s : Set ℂ} (h : ∀ c : Cut, (s ∩ boundary c).Nonempty) :
    Dense s := by
  apply dense_iff_inter_open.mpr
  rintro U hU ⟨a,ha⟩
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hU a ha
  have half : 0 < r / 2 := half_pos hr
  have outside : (closedBall a (r/2))ᶜ.Nonempty := by
    refine ⟨a + (r:ℂ),?_⟩
    change ¬ dist (a + (r:ℂ)) a ≤ r/2
    rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    linarith
  let c : Cut := ⟨(⟨ball a (r/2), isOpen_ball⟩, ⟨(closedBall a (r/2))ᶜ,
    isClosed_closedBall.isOpen_compl⟩), ⟨a,mem_ball_self half⟩,outside,
    Set.disjoint_left.mpr fun _ hi hj => hj (ball_subset_closedBall hi)⟩
  obtain ⟨z,hz,hzc⟩ := h c
  have hzclosed : z ∈ closedBall a (r/2) := by
    by_contra hbad
    exact hzc (Or.inr hbad)
  exact ⟨z,hsub ((closedBall_subset_ball (by linarith : r/2 < r)) hzclosed),hz⟩

/-- The underlying field construction uses algebraically independent points in
plane separators. A distinguished generator is reserved outside the field. -/
theorem exists_connected_field : ∃ F : Subfield ℂ, F ≠ ⊤ ∧ Dense (F : Set ℂ) ∧
    IsConnected (F : Set ℂ) ∧ IsConnected ((F : Set ℂ) \ {0}) := by
  classical
  let sets : Option Cut → Set ℂ := fun o => o.elim univ boundary
  have hcard : Cardinal.mk (Option Cut) ≤ Cardinal.continuum := by
    rw [Cardinal.mk_option]
    calc
      Cardinal.mk Cut + 1 ≤ Cardinal.continuum + 1 := add_le_add_left mk_cut_le 1
      _ = _ := Cardinal.continuum_add_nat 1
  have big : ∀ o, Cardinal.continuum ≤ Cardinal.mk (sets o) := by
    rintro (_ | c)
    · simpa [sets, Cardinal.mk_complex]
    · exact boundary_large c
  obtain ⟨f,hf,ind⟩ := choose_large_sets hcard sets big
  let indices : Set (Option Cut) := {none}ᶜ
  let generators := f '' indices
  let E := IntermediateField.adjoin ℚ generators
  let F := E.toSubfield
  have omitted : f none ∉ F := by
    intro hm
    have tr := ind.transcendental_adjoin (s := indices) (i := none) (by simp [indices])
    let x : IntermediateField.adjoin ℚ generators := ⟨f none,hm⟩
    exact tr ((Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin ℚ generators) x).algebraMap
      (A := ℂ))
  have hits (c : Cut) : (((F : Set ℂ) \ {0}) ∩ boundary c).Nonempty := by
    refine ⟨f (some c),⟨IntermediateField.subset_adjoin ℚ generators
      ⟨some c,by simp [indices],rfl⟩,?_⟩,hf (some c)⟩
    intro he
    have tr := ind.transcendental (some c)
    exact tr ((show f (some c) = 0 from he) ▸ isAlgebraic_zero)
  have hd := dense_of_cut_hits hits
  refine ⟨F,fun e => omitted (e ▸ Subfield.mem_top _),hd.mono sdiff_subset,field_parts_connected hd ?_⟩
  intro u v hu hv hun hvn huv
  let c : Cut := ⟨(⟨u,hu⟩,⟨v,hv⟩),hun,hvn,huv⟩
  exact hits c
end AffineSubfield
end


noncomputable section
open Set Topology
open scoped Manifold ContDiff
namespace AffineSubfield

abbrev dim := Module.finrank ℝ (ℂ × ℂ)
abbrev Model := EuclideanSpace ℝ (Fin dim)
noncomputable def lin : (ℂ × ℂ) ≃L[ℝ] Model := toEuclidean
def chart : Aff → Model := lin ∘ coords

theorem openCoords : IsOpenEmbedding coords := by
  refine ⟨embedCoords,?_⟩
  have he : range coords = {z : ℂ × ℂ | z.1 ≠ 0} := by
    ext ⟨a,b⟩
    constructor
    · rintro ⟨f,h⟩
      change a ≠ 0
      have ha : (f.scale:ℂ) = a := congrArg Prod.fst h
      exact ha ▸ f.scale.ne_zero
    · intro ha
      exact ⟨⟨Units.mk0 a ha,b⟩,rfl⟩
  rw [he]
  exact isOpen_ne_fun continuous_fst continuous_const

theorem openChart : IsOpenEmbedding chart := lin.toHomeomorph.isOpenEmbedding.comp openCoords

noncomputable instance : ChartedSpace Model Aff := openChart.singletonChartedSpace
instance : IsManifold (𝓡 dim) ∞ Aff := openChart.isManifold_singleton

private theorem chart_smooth : ContMDiff (𝓡 dim) (𝓡 dim) ∞ chart :=
  contMDiff_isOpenEmbedding openChart

private theorem coords_smooth : ContMDiff (𝓡 dim) 𝓘(ℝ, ℂ × ℂ) ∞ coords := by
  have h := lin.symm.contDiff.contMDiff.comp chart_smooth
  simpa [Function.comp_def, chart] using h

private theorem scale_smooth : ContMDiff (𝓡 dim) 𝓘(ℝ,ℂ) ∞ (fun f : Aff => (f.scale : ℂ)) :=
  (contDiff_fst (𝕜 := ℝ) (E := ℂ) (F := ℂ)).contMDiff.comp coords_smooth
private theorem shift_smooth : ContMDiff (𝓡 dim) 𝓘(ℝ,ℂ) ∞ Aff.shift :=
  (contDiff_snd (𝕜 := ℝ) (E := ℂ) (F := ℂ)).contMDiff.comp coords_smooth

instance : LieGroup (𝓡 dim) ∞ Aff where
  contMDiff_mul := by
    apply ContMDiff.of_comp_isOpenEmbedding openChart
    apply lin.contDiff.contMDiff.comp
    change ContMDiff ((𝓡 dim).prod (𝓡 dim)) 𝓘(ℝ, ℂ × ℂ) ∞
      (fun p : Aff × Aff => ((p.1.scale:ℂ) * (p.2.scale:ℂ),
        (p.1.scale:ℂ) * p.2.shift + p.1.shift))
    have cm : ContMDiff 𝓘(ℝ,ℂ × ℂ) 𝓘(ℝ,ℂ) ∞ (fun p : ℂ × ℂ => p.1 * p.2) :=
      contDiff_mul.contMDiff
    exact (cm.comp ((scale_smooth.comp contMDiff_fst).prodMk_space
      (scale_smooth.comp contMDiff_snd))).prodMk_space
      ((cm.comp ((scale_smooth.comp contMDiff_fst).prodMk_space
      (shift_smooth.comp contMDiff_snd))).add (shift_smooth.comp contMDiff_fst))
  contMDiff_inv := by
    apply ContMDiff.of_comp_isOpenEmbedding openChart
    apply lin.contDiff.contMDiff.comp
    have h : ContMDiff (𝓡 dim) 𝓘(ℝ,ℂ) ∞ (fun f : Aff => (f.scale : ℂ)⁻¹) := by
      intro f
      exact (contDiffAt_inv (𝕜 := ℝ) f.scale.ne_zero).contMDiffAt.comp f (scale_smooth f)
    have cm : ContMDiff 𝓘(ℝ,ℂ × ℂ) 𝓘(ℝ,ℂ) ∞ (fun p : ℂ × ℂ => p.1 * p.2) :=
      contDiff_mul.contMDiff
    apply (h.prodMk_space ((cm.comp (h.prodMk_space shift_smooth)).neg)).congr
    intro f
    exact Prod.ext (Units.val_inv_eq_inv_val f.scale) rfl

end AffineSubfield
end


open scoped Manifold ContDiff
open AffineSubfield

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478953.main) := by
  intro claim
  obtain ⟨F, proper, denseF, connectedF, connectedUnits⟩ := exists_connected_field
  have fin : Finite (Subgroup.normalizer (fieldGroup F) ⧸
      (fieldGroup F).subgroupOf (Subgroup.normalizer (fieldGroup F))) := by
    rw [normalizer_fieldGroup, Subgroup.subgroupOf_self]
    letI := QuotientGroup.subsingleton_quotient_top (G := fieldGroup F)
    infer_instance
  exact nonclosed_field_group F denseF proper (claim dim Aff (fieldGroup F)
    (connected_field_group F connectedF connectedUnits) fin)
