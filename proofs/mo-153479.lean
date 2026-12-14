import OMAStatements.S_mo_153479

namespace OMA.Mo153479Proof

abbrev X := ℕ × Set ℕ
abbrev A := X → ℚ
abbrev B := ℕ ⊕ Set ℕ
abbrev R := Aᵐᵒᵖ
abbrev E := Rᵐᵒᵖ

lemma exists_mask (I : Submodule A A) (s : Finset A) (hs : ∀ a ∈ s, a ∈ I) :
    ∃ e ∈ I, ∀ a ∈ s, e * a = a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, I.zero_mem, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨e, he, hef⟩ := ih (fun b hb => hs b (Finset.mem_insert_of_mem hb))
    let f : A := (fun x => (a x)⁻¹) * a
    have hf : f ∈ I := I.smul_mem _ (hs a (Finset.mem_insert_self a s))
    have hfa : f * a = a := by
      funext x
      change ((a x)⁻¹ * a x) * a x = a x
      by_cases hx : a x = 0 <;> simp [hx]
    refine ⟨e + f - f * e, I.sub_mem (I.add_mem he hf) (I.smul_mem f he), ?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with hba | hb
    · subst b
      have heq : f * e * a = e * (f * a) := by ac_rfl
      simp only [sub_mul, add_mul, heq, hfa, add_sub_cancel_left]
    · have heq : f * e * b = f * (e * b) := mul_assoc _ _ _
      simp only [sub_mul, add_mul, heq, hef b hb, add_sub_cancel_right]

lemma semi (I : Submodule A A) (hI : I.FG) : Module.Projective A I := by
  classical
  obtain ⟨s, hs⟩ := hI
  obtain ⟨e, he, hef⟩ := exists_mask I s (fun a ha => hs ▸ Submodule.subset_span ha)
  let f : A →ₗ[A] A := (LinearMap.id : A →ₗ[A] A).smulRight e
  let g : A →ₗ[A] I := f.codRestrict I (fun a => I.smul_mem a he)
  have hfix : I ≤ LinearMap.ker (f - LinearMap.id) := by
    rw [← hs]
    apply Submodule.span_le.mpr
    intro a ha
    apply LinearMap.mem_ker.mpr
    change a * e - a = 0
    rw [mul_comm, hef a ha, sub_self]
  apply Module.Projective.of_split I.subtype g
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  have h := LinearMap.mem_ker.mp (hfix a.property)
  exact sub_eq_zero.mp h

lemma transport_semi : OMA.S_mo_153479.RightSemihereditary R := by
  intro I hI
  let w := (RingEquiv.opOp A).symm
  have : RingHomInvPair (↑w : E →+* A) (↑w.symm : A →+* E) := RingHomInvPair.of_ringEquiv w
  have : RingHomInvPair (↑w.symm : A →+* E) (↑w : E →+* A) := RingHomInvPair.of_ringEquiv_symm w
  let e := w.toSemilinearEquiv
  have := semi (I.map e.toLinearMap) (hI.map e.toLinearMap)
  exact Module.Projective.of_equiv (e.submoduleMap I).symm

noncomputable def band {ι : Type} (p : X → ι) (i : ι) : A := by
  classical
  exact fun x => if p x = i then 1 else 0

noncomputable def gen : B → A := Sum.elim (band Prod.fst) (band Prod.snd)

noncomputable def comb : (B →₀ A) →ₗ[A] A := Finsupp.linearCombination A gen

noncomputable abbrev J := comb.range

noncomputable def elt (b : B) : J :=
  ⟨gen b, ⟨Finsupp.single b 1, by simp [comb]⟩⟩

lemma eval_comb {ι : Type} (v : ι → A) (l : ι →₀ A) (x : X) :
    (Finsupp.linearCombination A v l) x = ∑ i ∈ l.support, l i x * v i x := by
  simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, smul_eq_mul]

lemma crossing (U : B → Finset B) :
    ∃ n c, Sum.inr c ∉ U (Sum.inl n) ∧ Sum.inl n ∉ U (Sum.inr c) := by
  classical
  let T (n : ℕ) : Set (Set ℕ) := Sum.inr ⁻¹' (↑(U (Sum.inl n)) : Set B)
  have hT (n : ℕ) : (T n).Finite := (U (Sum.inl n)).finite_toSet.preimage Sum.inr_injective.injOn
  have hc : ∃ c, c ∉ ⋃ n, T n := by
    by_contra! h
    have he : (⋃ n, T n) = Set.univ := Set.eq_univ_of_forall h
    have : Countable (Set ℕ) := Set.countable_univ_iff.mp
      (he ▸ Set.countable_iUnion (fun n => (hT n).countable))
    obtain ⟨f, hf⟩ := Countable.exists_injective_nat (Set ℕ)
    exact Function.cantor_injective f hf
  obtain ⟨c, hc⟩ := hc
  let W : Set ℕ := Sum.inl ⁻¹' (↑(U (Sum.inr c)) : Set B)
  have hW : W.Finite := (U (Sum.inr c)).finite_toSet.preimage Sum.inl_injective.injOn
  obtain ⟨n, hn⟩ := hW.exists_notMem
  exact ⟨n, c, fun h => hc (Set.mem_iUnion.mpr ⟨n, h⟩), hn⟩

lemma J_not_projective : ¬ Module.Projective A J := by
  classical
  intro h
  obtain ⟨s, hs⟩ := Module.projective_lifting_property comb.rangeRestrict
    (LinearMap.id : J →ₗ[A] J) comb.surjective_rangeRestrict
  obtain ⟨n, c, hc, hn⟩ := crossing (fun b => (s (elt b)).support)
  let x : X := (n, c)
  let d : A := band id x
  let r : J := elt (Sum.inl n)
  let t : J := elt (Sum.inr c)
  have hdt : d • r = d • t := by
    apply Subtype.ext
    funext y
    change d y * gen (Sum.inl n) y = d y * gen (Sum.inr c) y
    by_cases hy : y = x
    · subst y
      simp [x, gen, band, d]
    · simp [d, band, hy]
  have he (b : B) : s r b x = s t b x := by
    have h' := congrArg (fun v : J => s v b x) hdt
    simpa [d, band, Finsupp.smul_apply, Pi.smul_apply, smul_eq_mul] using h'
  have hz₁ : s r (Sum.inl n) x = 0 := by
    rw [he (Sum.inl n)]
    have hz : s t (Sum.inl n) = 0 := Finsupp.notMem_support_iff.mp hn
    rw [hz]
    rfl
  have hz₂ : s r (Sum.inr c) = 0 := Finsupp.notMem_support_iff.mp hc
  have hzero : comb (s r) x = 0 := by
    rw [comb, eval_comb]
    apply Finset.sum_eq_zero
    intro b _
    cases b with
    | inl m =>
      by_cases hm : n = m
      · subst m
        simp [hz₁]
      · simp [gen, band, x, hm]
    | inr e =>
      by_cases hh : c = e
      · subst e
        simp [hz₂]
      · simp [gen, band, x, hh]
  have hone : comb (s r) x = 1 := by
    have h' := congrArg (fun f : J →ₗ[A] J => (f r : A) x) hs
    change comb (s r) x = gen (Sum.inl n) x at h'
    simpa [gen, band, x] using h'
  exact one_ne_zero (hone.symm.trans hzero)

noncomputable abbrev part {ι : Type} (p : X → ι) := (Finsupp.linearCombination A (band p)).range

lemma recover {ι : Type} (p : X → ι) (l : ι →₀ A) (x : X) :
    (Finsupp.linearCombination A (band p) l) x = l (p x) x := by
  classical
  rw [eval_comb]
  by_cases h : p x ∈ l.support
  · rw [Finset.sum_eq_single_of_mem (p x) h]
    · simp [band]
    · intro j hj hne
      simp [band, Ne.symm hne]
  · have hz : l (p x) = 0 := Finsupp.notMem_support_iff.mp h
    rw [hz]
    apply Finset.sum_eq_zero
    intro j hj
    have hne : p x ≠ j := fun hh => h (hh ▸ hj)
    simp [band, hne]

noncomputable def repr {ι : Type} (p : X → ι) (a : part p) : ι →₀ A := by
  classical
  let f := Finsupp.linearCombination A (band p)
  let l := (LinearMap.mem_range.mp a.property).choose
  have hl : f l = (a : A) := (LinearMap.mem_range.mp a.property).choose_spec
  refine Finsupp.onFinset l.support (fun i => band p i * (a : A)) ?_
  intro i hi
  by_contra hn
  apply hi
  have hz : l i = 0 := Finsupp.notMem_support_iff.mp hn
  funext x
  change band p i x * (a : A) x = 0
  rw [← hl, recover]
  by_cases hx : p x = i <;> simp [band, hx, hz]

lemma repr_eval {ι : Type} (p : X → ι) (a : part p) (i : ι) :
    repr p a i = band p i * (a : A) := by
  simp [repr]

lemma part_proj {ι : Type} (p : X → ι) : Module.Projective A (part p) := by
  let g : part p →ₗ[A] (ι →₀ A) :=
    { toFun := repr p
      map_add' := by
        intro a b
        apply Finsupp.ext
        intro i
        simp [repr_eval, mul_add]
      map_smul' := by
        intro r a
        apply Finsupp.ext
        intro i
        simp [repr_eval, smul_eq_mul, mul_left_comm] }
  apply Module.Projective.of_split g (Finsupp.linearCombination A (band p)).rangeRestrict
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  funext x
  change (Finsupp.linearCombination A (band p) (repr p a)) x = (a : A) x
  simp [recover, repr_eval, band, Pi.mul_apply]

lemma J_eq : J = part Prod.fst ⊔ part Prod.snd := by
  change (Finsupp.linearCombination A gen).range =
    (Finsupp.linearCombination A (band Prod.fst)).range ⊔
      (Finsupp.linearCombination A (band Prod.snd)).range
  simp only [Finsupp.range_linearCombination, ← Submodule.span_union]
  congr 1
  ext a
  constructor
  · rintro ⟨b, rfl⟩
    cases b with
    | inl n => exact Or.inl ⟨n, rfl⟩
    | inr c => exact Or.inr ⟨c, rfl⟩
  · rintro (⟨n, rfl⟩ | ⟨c, rfl⟩)
    · exact ⟨Sum.inl n, rfl⟩
    · exact ⟨Sum.inr c, rfl⟩

lemma pack (C D : Submodule A A) [Module.Projective A C] [Module.Projective A D]
    (h : ¬ Module.Projective A ↥(C ⊔ D)) :
    ∃ F S : Submodule A (A × A), F.FG ∧ Module.Projective A S ∧
      ¬ Module.Projective A ↥(F ⊔ S) := by
  let δ := (LinearMap.id : A →ₗ[A] A).prod (-LinearMap.id)
  let F := δ.range
  let S := C.prod D
  refine ⟨F, S, Submodule.fg_range δ, ?_, ?_⟩
  · let e : (C × D) ≃ₗ[A] S :=
      { toFun := fun z => ⟨(z.1, z.2), z.1.property, z.2.property⟩
        invFun := fun z => (⟨z.val.1, z.property.1⟩, ⟨z.val.2, z.property.2⟩)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact Module.Projective.of_equiv' e
  · intro hp
    apply h
    let f := LinearMap.fst A A A + LinearMap.snd A A A
    have hf (x : A × A) (hx : x ∈ F ⊔ S) : f x ∈ C ⊔ D := by
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨a, rfl⟩ := LinearMap.mem_range.mp hy
      change f (δ a + z) ∈ C ⊔ D
      rw [map_add]
      have hδ : f (δ a) = 0 := by change a + -a = 0; simp
      rw [hδ, zero_add]
      exact Submodule.mem_sup.mpr ⟨z.1, hz.1, z.2, hz.2, rfl⟩
    let g := f.restrict hf
    let i := LinearMap.inl A A A
    have hi (x : A) (hx : x ∈ C ⊔ D) : i x ∈ F ⊔ S := by
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
      refine Submodule.mem_sup.mpr ⟨δ b, ⟨b, rfl⟩, (a,b), ⟨ha,hb⟩, ?_⟩
      apply Prod.ext
      · change b + a = a + b
        exact add_comm _ _
      · change -b + b = 0
        simp
    apply Module.Projective.of_split (i.restrict hi) g
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    change (a : A) + 0 = a
    simp

lemma counterexample : ∃ F S : Submodule A (A × A), F.FG ∧ Module.Projective A S ∧
    ¬ Module.Projective A ↥(F ⊔ S) := by
  have := part_proj Prod.fst
  have := part_proj Prod.snd
  apply pack (part Prod.fst) (part Prod.snd)
  rw [← J_eq]
  exact J_not_projective

end OMA.Mo153479Proof

open OMA.Mo153479Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_153479.main) := by
  intro h
  obtain ⟨F, S, hf, hs, hfs⟩ := counterexample
  let w := RingEquiv.opOp A
  have : RingHomInvPair (↑w : A →+* E) (↑w.symm : E →+* A) := RingHomInvPair.of_ringEquiv w
  have : RingHomInvPair (↑w.symm : E →+* A) (↑w : A →+* E) := RingHomInvPair.of_ringEquiv_symm w
  let e : (A × A) ≃ₛₗ[(↑w : A →+* E)] (E × E) :=
    { toAddEquiv := w.toAddEquiv.prodCongr w.toAddEquiv
      map_smul' := by
        intro a x
        exact Prod.ext (w.map_mul a x.1) (w.map_mul a x.2) }
  have hp := h R transport_semi (E × E)
    (F.map e.toLinearMap) (S.map e.toLinearMap) (hf.map e.toLinearMap)
    (Module.Projective.of_equiv (e.submoduleMap S))
  rw [← Submodule.map_sup] at hp
  exact hfs (Module.Projective.of_equiv (e.submoduleMap (F ⊔ S)).symm)
