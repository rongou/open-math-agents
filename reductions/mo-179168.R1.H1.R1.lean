import OMAReductions.R_mo_179168_R1

-- Credit: @Deldor14
-- The parent reduction separates finite avoidance from compactness.

namespace OMA.R_mo_179168_R1_H1_R1

/-- Boundary case. In a simple arrangement of minimum support five, it suffices
to find two coincident forbidden scalars on a five-point support. -/
def H1 : Prop :=
  ∀ (K V : Type) [Field K] [Fintype K] [DecidableEq K] [AddCommGroup V] [Module K V]
    (I : Finset V) (A B : Set V), Fintype.card K = 5 →
    (I : Set V) ⊆ A ∪ B → LinearIndepOn K id A → LinearIndepOn K id B →
    (∀ x ∈ I, ∀ y ∈ I, ∀ t : K, t ≠ 0 → x = t • y → x = y) →
    (∀ h : V →ₗ[K] K, (∃ x ∈ I, h x ≠ 0) → 5 ≤ (I.filter (fun x => h x ≠ 0)).card) →
    ∀ g : V →ₗ[K] K, (I.filter (fun x => g x ≠ 0)).card = 5 →
    (∀ x ∈ I, g x ≠ 0 → ∀ y ∈ I, g y ≠ 0 → x ≠ y →
      let w := (g x)⁻¹ • x - (g y)⁻¹ • y
      let Z := (↑(I.filter (fun z => g z = 0)) : Set V)
      w ∈ Submodule.span K (A ∩ Z) ∨ w ∈ Submodule.span K (B ∩ Z)) →
    (∃ h : V →ₗ[K] K, ∀ x ∈ I, g x = 0 → h x ≠ 0) →
    ∃ f : V →ₗ[K] K, (∀ x ∈ I, g x = 0 → f x ≠ 0) ∧
      ¬ Set.InjOn (fun x => f x / g x) (↑(I.filter (fun x => g x ≠ 0)) : Set V)

/-- Dense case. All directions which see the arrangement see at least six
distinct projective representatives. -/
def H2 : Prop :=
  ∀ (K V : Type) [Field K] [Fintype K] [DecidableEq K] [AddCommGroup V] [Module K V]
    (I : Finset V) (A B : Set V), Fintype.card K = 5 →
    (I : Set V) ⊆ A ∪ B → LinearIndepOn K id A → LinearIndepOn K id B →
    (∀ x ∈ I, ∀ y ∈ I, ∀ t : K, t ≠ 0 → x = t • y → x = y) →
    (∀ h : V →ₗ[K] K, (∃ x ∈ I, h x ≠ 0) → 6 ≤ (I.filter (fun x => h x ≠ 0)).card) →
    ∃ f : V →ₗ[K] K, ∀ x ∈ I, f x ≠ 0

/-- On the pencil of forms f - t g the only forbidden scalars are the
ratios f(x)/g(x) at the points outside the kernel of g. -/
lemma pencil_avoid {K V : Type} [Field K] [Fintype K] [DecidableEq K] [AddCommGroup V]
    [Module K V] (I : Finset V) (f g : V →ₗ[K] K)
    (hz : ∀ x ∈ I, g x = 0 → f x ≠ 0)
    (hcard : ((I.filter (fun x => g x ≠ 0)).image (fun x => f x / g x)).card < Fintype.card K) :
    ∃ h : V →ₗ[K] K, ∀ x ∈ I, h x ≠ 0 := by
  classical
  let bad := (I.filter (fun x => g x ≠ 0)).image (fun x => f x / g x)
  obtain ⟨t, ht⟩ : ∃ t : K, t ∉ bad := by
    by_contra! h
    have hu : bad = Finset.univ := Finset.eq_univ_of_forall h
    change bad.card < Fintype.card K at hcard
    simp [hu] at hcard
  refine ⟨f - t • g, fun x hx => ?_⟩
  change f x - t * g x ≠ 0
  by_cases hg : g x = 0
  · simpa [hg] using hz x hx hg
  · intro he
    apply ht
    exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hg⟩,
      (div_eq_iff hg).mpr (sub_eq_zero.mp he)⟩

lemma finite_avoidance (boundary : H1) (dense : H2)
    {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    (hk : Fintype.card K = 5) (A B : Set V)
    (ha : LinearIndepOn K id A) (hb : LinearIndepOn K id B)
    (I : Finset V) (hI : (I : Set V) ⊆ A ∪ B) :
    ∃ f : V →ₗ[K] K, ∀ x ∈ I, f x ≠ 0 := by
  classical
  let goal (n : ℕ) := ∀ (W : Type) [AddCommGroup W] [Module K W]
    (J : Finset W), J.card = n → ∀ A B : Set W, (J : Set W) ⊆ A ∪ B →
    LinearIndepOn K id A → LinearIndepOn K id B →
    ∃ f : W →ₗ[K] K, ∀ x ∈ J, f x ≠ 0
  have allSizes (n : ℕ) : goal n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro W _ _ J hj U T hJ hU hT
      by_cases simple : ∀ x ∈ J, ∀ y ∈ J, ∀ t : K, t ≠ 0 → x = t • y → x = y
      case neg =>
        push Not at simple
        obtain ⟨x, hx, y, hy, t, ht, he, hxy⟩ := simple
        obtain ⟨f, hf⟩ := ih _ (Finset.card_lt_card (Finset.erase_ssubset hx) |>.trans_eq hj)
          W (J.erase x) rfl U T (fun z hz => hJ (Finset.mem_of_mem_erase hz)) hU hT
        refine ⟨f, fun z hz => ?_⟩
        by_cases ze : z = x
        · subst z
          have hfy := hf y (Finset.mem_erase.mpr ⟨Ne.symm hxy, hy⟩)
          rw [he, map_smul]
          exact mul_ne_zero ht hfy
        · exact hf z (Finset.mem_erase.mpr ⟨ze, hz⟩)
      have kernelStep (g : W →ₗ[K] K) (hg : ∃ x ∈ J, g x ≠ 0) :
          ∃ f : W →ₗ[K] K, ∀ x ∈ J, g x = 0 → f x ≠ 0 := by
        obtain ⟨z, hz, hn⟩ := hg
        let S := J.filter (fun x => g x = 0)
        have hs : S ⊂ J := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
          intro he
          have : z ∈ S := he.symm ▸ hz
          exact hn (Finset.mem_filter.mp this).2
        obtain ⟨f, hf⟩ := ih _ ((Finset.card_lt_card hs).trans_eq hj) W S rfl U T
          (fun z hz => hJ (Finset.mem_filter.mp hz).1) hU hT
        exact ⟨f, fun x hx he => hf x (Finset.mem_filter.mpr ⟨hx, he⟩)⟩
      by_cases five : ∀ h : W →ₗ[K] K, (∃ x ∈ J, h x ≠ 0) →
          5 ≤ (J.filter (fun x => h x ≠ 0)).card
      case neg =>
        push Not at five
        obtain ⟨g, active, low⟩ := five
        obtain ⟨f, hf⟩ := kernelStep g active
        apply pencil_avoid J f g hf
        exact lt_of_le_of_lt Finset.card_image_le (hk.symm ▸ low)
      by_cases six : ∀ h : W →ₗ[K] K, (∃ x ∈ J, h x ≠ 0) →
          6 ≤ (J.filter (fun x => h x ≠ 0)).card
      · exact dense K W J U T hk hJ hU hT simple six
      push Not at six
      obtain ⟨g, active, low⟩ := six
      have ge := five g active
      have eq5 : (J.filter (fun x => g x ≠ 0)).card = 5 := by omega
      let Z := J.filter (fun z => g z = 0)
      let U₀ := U ∩ (Z : Set W)
      let T₀ := T ∩ (Z : Set W)
      have makeCollision : ∃ f : W →ₗ[K] K, (∀ x ∈ J, g x = 0 → f x ≠ 0) ∧
          ¬ Set.InjOn (fun x => f x / g x) (↑(J.filter (fun x => g x ≠ 0)) : Set W) := by
        by_cases tight : ∀ x ∈ J, g x ≠ 0 → ∀ y ∈ J, g y ≠ 0 → x ≠ y →
          (g x)⁻¹ • x - (g y)⁻¹ • y ∈ Submodule.span K U₀ ∨
          (g x)⁻¹ • x - (g y)⁻¹ • y ∈ Submodule.span K T₀
        · exact boundary K W J U T hk hJ hU hT simple five g eq5 tight (kernelStep g active)
        push Not at tight
        obtain ⟨x, hx, hgx, y, hy, hgy, hxy, hu, ht⟩ := tight
        let w := (g x)⁻¹ • x - (g y)⁻¹ • y
        let L := Submodule.span K ({w} : Set W)
        have iu : LinearIndepOn K id (L.mkQ '' U₀) :=
          (hU.mono (show U₀ ⊆ U from Set.inter_subset_left)).image
            (by rw [Submodule.ker_mkQ]; exact Submodule.disjoint_span_singleton_of_notMem hu)
        have it : LinearIndepOn K id (L.mkQ '' T₀) :=
          (hT.mono (show T₀ ⊆ T from Set.inter_subset_left)).image
            (by rw [Submodule.ker_mkQ]; exact Submodule.disjoint_span_singleton_of_notMem ht)
        let Q := Z.image L.mkQ
        have hQ : Q.card < n := by
          apply lt_of_le_of_lt Finset.card_image_le
          rw [← hj]
          apply Finset.card_lt_card
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
          intro he
          have hxZ : x ∈ Z := he.symm ▸ hx
          exact hgx (Finset.mem_filter.mp hxZ).2
        have coverQ : (Q : Set (W ⧸ L)) ⊆ (L.mkQ '' U₀) ∪ (L.mkQ '' T₀) := by
          intro z hz
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
          rcases hJ (Finset.mem_filter.mp hv).1 with h | h
          · exact Or.inl ⟨v, ⟨h, hv⟩, rfl⟩
          · exact Or.inr ⟨v, ⟨h, hv⟩, rfl⟩
        obtain ⟨e, he⟩ := ih _ hQ (W ⧸ L) Q rfl _ _ coverQ iu it
        let f := e.comp L.mkQ
        refine ⟨f, fun z hz hgz => he _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hz,hgz⟩)), ?_⟩
        have hw : w ∈ L := Submodule.subset_span (by simp)
        have fw : f w = 0 := by
          change e (L.mkQ w) = 0
          rw [show L.mkQ w = 0 from (Submodule.Quotient.mk_eq_zero L).mpr hw, map_zero]
        have hratio : f x / g x = f y / g y := by
          simpa [w, map_sub, map_smul, smul_eq_mul, div_eq_inv_mul, sub_eq_zero] using fw
        intro hinj
        exact hxy (hinj (Finset.mem_filter.mpr ⟨hx,hgx⟩) (Finset.mem_filter.mpr ⟨hy,hgy⟩) hratio)
      obtain ⟨f, hf, collision⟩ := makeCollision
      apply pencil_avoid J f g hf
      have ne := mt Finset.card_image_iff.mp collision
      have le := Finset.card_image_le (s := J.filter (fun x => g x ≠ 0)) (f := fun x => f x / g x)
      omega
  exact allSizes I.card V I rfl A B hI ha hb

theorem main : H1 → H2 → OMA.R_mo_179168_R1.H1 := by
  classical
  intro boundary dense K V _ _ _ _ A B hk ha hb ia ib
  let I := (ha.union hb).toFinset
  have he : (I : Set V) = A ∪ B := Set.Finite.coe_toFinset _
  obtain ⟨f, hf⟩ := finite_avoidance boundary dense hk A B ia ib I he.subset
  exact ⟨f.domRestrict (Submodule.span K (A ∪ B)), fun x hx =>
    hf x (show x ∈ (I : Set V) from he.symm ▸ hx)⟩

end OMA.R_mo_179168_R1_H1_R1
