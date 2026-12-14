import OMAStatements.S_mo_293911

namespace OMA.S_mo_293911

section Proofs

universe u

variable {k A H : Type u} [Field k] [Ring A] [Algebra k A]
  [AddCommGroup H] [Module k H] [Module A H] [IsScalarTower k A H]
  {B : ℕ → Type u} [∀ q, AddCommGroup (B q)] [∀ q, Module k (B q)]
  {E : ℕ → ℕ → ℕ → Type u} [∀ r p q, AddCommGroup (E r p q)] [∀ r p q, Module k (E r p q)]

/-! ### Filtration monotonicity -/

private theorem F_antitone_le {gA : GradedAlgebra k A} (gH : FilteredGradedModule gA H)
    {p₁ p₂ n : ℕ} (hle : p₁ ≤ p₂) : gH.F p₂ n ≤ gH.F p₁ n := by
  induction hle with
  | refl => exact le_rfl
  | @step m _ ih => exact le_trans (gH.F_antitone m n) ih

private theorem algMap_smul (c : k) (x : H) : algebraMap k A c • x = c • x := by
  rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]

private theorem elem_mem_F0 {gA : GradedAlgebra k A} {gH : FilteredGradedModule gA H}
    (B_H : HomogeneousBasis gH) {q : ℕ} (i : {i : B_H.ι // B_H.bdeg i = q}) :
    B_H.elem i.1 ∈ gH.F 0 q := by
  have h := B_H.elem_mem i.1
  rw [i.2, ← gH.F_zero] at h
  exact h

private theorem sum_comm_finset {α β M : Type*} [AddCommMonoid M]
    (s : Finset α) (t : Finset β) (f : α → β → M) :
    (∑ a ∈ s, ∑ b ∈ t, f a b) = ∑ b ∈ t, ∑ a ∈ s, f a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_insert ha]

private theorem linearMap_sum_apply {R M N ι : Type*} [Semiring R]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
    (s : Finset ι) (f : ι → M →ₗ[R] N) (x : M) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, LinearMap.add_apply, ih, Finset.sum_insert hi]

/-! ### Properties of `toPage` -/

private theorem toPage_surj {gA : GradedAlgebra k A} (SS : SerreSSBase gA B E)
    (p q : ℕ) :
    ∀ (r : ℕ) (hr : 2 ≤ r)
      (hzero : ∀ s (hs2 : 2 ≤ s) (_hsr : s < r) (hsq : s ≤ q + 1), SS.d s p q hs2 hsq = 0),
      Function.Surjective (toPage SS p q r hr hzero)
  | 0, hr, _ => absurd hr (by omega)
  | 1, hr, _ => absurd hr (by omega)
  | 2, _, _ => Function.surjective_id
  | r + 3, _, hzero => by
    unfold toPage
    have ih := toPage_surj SS p q (r + 2) (by omega)
      (fun s hs2 hsr hsq => hzero s hs2 (by omega) hsq)
    split_ifs with hq
    · intro y
      rcases SS.step_surj (r + 2) p q (by omega) hq y with ⟨⟨x, hx⟩, hxy⟩
      rcases ih x with ⟨w, rfl⟩
      refine ⟨w, ?_⟩
      simpa using hxy
    · exact (SS.step_hi_surj (r + 2) p q (by omega) (by omega)).comp ih

private theorem toPage_zero_inj {gA : GradedAlgebra k A} (SS : SerreSSBase gA B E)
    (q : ℕ) :
    ∀ (r : ℕ) (hr : 2 ≤ r)
      (hzero : ∀ s (hs2 : 2 ≤ s) (_hsr : s < r) (hsq : s ≤ q + 1), SS.d s 0 q hs2 hsq = 0),
      Function.Injective (toPage SS 0 q r hr hzero)
  | 0, hr, _ => absurd hr (by omega)
  | 1, hr, _ => absurd hr (by omega)
  | 2, _, _ => Function.injective_id
  | r + 3, _, hzero => by
    unfold toPage
    have ih := toPage_zero_inj SS q (r + 2) (by omega)
      (fun s hs2 hsr hsq => hzero s hs2 (by omega) hsq)
    split_ifs with hq
    · intro x y hxy
      have h1 := SS.step_zero_inj (r + 2) q (by omega) hq hxy
      have h2 : toPage SS 0 q (r + 2) (by omega)
          (fun s hs2 hsr hsq => hzero s hs2 (by omega) hsq) x =
        toPage SS 0 q (r + 2) (by omega)
          (fun s hs2 hsr hsq => hzero s hs2 (by omega) hsq) y :=
        congrArg Subtype.val h1
      exact ih h2
    · exact (SS.step_hi_zero_inj (r + 2) q (by omega) (by omega)).comp ih

private theorem toPage_actE {gA : GradedAlgebra k A} (SS : SerreSSBase gA B E)
    (p q : ℕ) :
    ∀ (r : ℕ) (hr : 2 ≤ r)
      (hz0 : ∀ s (hs2 : 2 ≤ s) (_hsr : s < r) (hsq : s ≤ q + 1), SS.d s 0 q hs2 hsq = 0)
      (hzp : ∀ s (hs2 : 2 ≤ s) (_hsr : s < r) (hsq : s ≤ q + 1), SS.d s p q hs2 hsq = 0)
      (a : gA.deg p) (x : E 2 0 q),
      toPage SS p q r hr hzp (SS.actE 2 p q a x) =
        SS.actE r p q a (toPage SS 0 q r hr hz0 x)
  | 0, hr, _, _, _, _ => absurd hr (by omega)
  | 1, hr, _, _, _, _ => absurd hr (by omega)
  | 2, _, _, _, _, _ => rfl
  | r + 3, _, hz0, hzp, a, x => by
    unfold toPage
    have ih := toPage_actE SS p q (r + 2) (by omega)
      (fun s hs2 hsr hsq => hz0 s hs2 (by omega) hsq)
      (fun s hs2 hsr hsq => hzp s hs2 (by omega) hsq) a x
    split_ifs with hq
    · change SS.step (r + 2) p q (by omega) hq ⟨toPage SS p q (r + 2) (by omega) _ (SS.actE 2 p q a x), _⟩ =
        SS.actE (r + 3) p q a (SS.step (r + 2) 0 q (by omega) hq ⟨toPage SS 0 q (r + 2) (by omega) _ x, _⟩)
      have hsub : (⟨toPage SS p q (r + 2) (by omega)
          (fun s hs2 hsr hsq => hzp s hs2 (by omega) hsq) (SS.actE 2 p q a x),
          by
            change SS.d (r + 2) p q (by omega) hq _ = 0
            rw [hzp (r + 2) (by omega) (by omega) hq]; rfl⟩ :
          LinearMap.ker (SS.d (r + 2) p q (by omega) hq)) =
        ⟨SS.actE (r + 2) p q a (toPage SS 0 q (r + 2) (by omega)
          (fun s hs2 hsr hsq => hz0 s hs2 (by omega) hsq) x),
          SS.d_actE_eq_zero (r + 2) p q (by omega) hq a _ (by
            change SS.d (r + 2) 0 q (by omega) hq _ = 0
            rw [hz0 (r + 2) (by omega) (by omega) hq]; rfl)⟩ := Subtype.ext ih
      rw [hsub]
      exact SS.step_actE (r + 2) p q (by omega) hq a
        ⟨toPage SS 0 q (r + 2) (by omega) (fun s hs2 hsr hsq => hz0 s hs2 (by omega) hsq) x,
         by change SS.d (r + 2) 0 q (by omega) hq _ = 0; rw [hz0 (r + 2) (by omega) (by omega) hq]; rfl⟩
    · change SS.step_hi (r + 2) p q (by omega) (by omega)
          (toPage SS p q (r + 2) (by omega) _ (SS.actE 2 p q a x)) =
        SS.actE (r + 3) p q a (SS.step_hi (r + 2) 0 q (by omega) (by omega)
          (toPage SS 0 q (r + 2) (by omega) _ x))
      rw [ih]
      exact SS.step_hi_actE (r + 2) p q (by omega) (by omega) a _

private theorem toPage_kill_im {gA : GradedAlgebra k A} (SS : SerreSSBase gA B E)
    {r q : ℕ} (hr : 2 ≤ r) (hq : r ≤ q + 1) (y : E r 0 q) (w : E 2 r (q + 1 - r)) :
    ∀ (R : ℕ) (hR : r < R)
      (hzero : ∀ s (hs2 : 2 ≤ s) (_hsr : s < R) (hsq : s ≤ q + 1 - r + 1),
        SS.d s r (q + 1 - r) hs2 hsq = 0),
      toPage SS r (q + 1 - r) r hr
        (fun s hs2 hsr hsq => hzero s hs2 (lt_trans hsr hR) hsq) w = SS.d r 0 q hr hq y →
      toPage SS r (q + 1 - r) R (by omega) hzero w = 0
  | 0, hR, _, _ => absurd hR (by omega)
  | 1, hR, _, _ => absurd hR (by omega)
  | 2, hR, _, _ => absurd hR (by omega)
  | R + 3, hR, hzero, hw => by
    unfold toPage
    by_cases hEq : R + 2 = r
    · subst hEq
      split_ifs with hnext
      · change SS.step (R + 2) (R + 2) (q + 1 - (R + 2)) hr hnext
            ⟨toPage SS (R + 2) (q + 1 - (R + 2)) (R + 2) hr _ w, _⟩ = 0
        have hsub : (⟨toPage SS (R + 2) (q + 1 - (R + 2)) (R + 2) hr
            (fun s hs2 hsr hsq => hzero s hs2 (by omega) hsq) w,
            by
              change SS.d (R + 2) (R + 2) (q + 1 - (R + 2)) hr hnext _ = 0
              rw [hzero (R + 2) hr (by omega) hnext]; rfl⟩ :
            LinearMap.ker (SS.d (R + 2) (R + 2) (q + 1 - (R + 2)) hr hnext)) =
          ⟨SS.d (R + 2) 0 q hr hq y, by
            change SS.d (R + 2) (R + 2) (q + 1 - (R + 2)) hr hnext _ = 0
            rw [hzero (R + 2) hr (by omega) hnext]; rfl⟩ := Subtype.ext hw
        rw [hsub]
        exact SS.step_kill_im (R + 2) q hr hq y hnext _
      · change SS.step_hi (R + 2) (R + 2) (q + 1 - (R + 2)) hr (by omega)
            (toPage SS (R + 2) (q + 1 - (R + 2)) (R + 2) hr _ w) = 0
        rw [hw]
        exact SS.step_hi_kill_im (R + 2) q hr hq y (by omega)
    · have hlt : r < R + 2 := by omega
      have ih := toPage_kill_im SS hr hq y w (R + 2) hlt
        (fun s hs2 hsr hsq => hzero s hs2 (by omega) hsq) hw
      split_ifs with hnext
      · change SS.step (R + 2) r (q + 1 - r) (by omega) hnext
            ⟨toPage SS r (q + 1 - r) (R + 2) (by omega) _ w, _⟩ = 0
        have hsub : (⟨toPage SS r (q + 1 - r) (R + 2) (by omega)
            (fun s hs2 hsr hsq => hzero s hs2 (by omega) hsq) w,
            by
              change SS.d (R + 2) r (q + 1 - r) (by omega) hnext _ = 0
              rw [hzero (R + 2) (by omega) (by omega) hnext]; rfl⟩ :
            LinearMap.ker (SS.d (R + 2) r (q + 1 - r) (by omega) hnext)) = 0 :=
          Subtype.ext ih
        rw [hsub, map_zero]
      · change SS.step_hi (R + 2) r (q + 1 - r) (by omega) (by omega)
            (toPage SS r (q + 1 - r) (R + 2) (by omega) _ w) = 0
        rw [ih, map_zero]

/-! ### Edge map on a permanent-cycle row -/

private noncomputable def edgeEquiv {gA : GradedAlgebra k A} {gH : FilteredGradedModule gA H}
    (SS : ProductSerreSS gH B E) (q : ℕ)
    (hz0 : ∀ s (hs2 : 2 ≤ s) (_hsr : s < q + 2) (hsq : s ≤ q + 1),
      SS.base.d s 0 q hs2 hsq = 0) :
    B q ≃ₗ[k] E (q + 2) 0 q :=
  let f : B q →ₗ[k] E (q + 2) 0 q :=
    (toPage SS.base 0 q (q + 2) (by omega) hz0).comp (SS.base.prodE2 0 q ⟨1, gA.one_mem⟩)
  let e : B q ≃ E (q + 2) 0 q := Equiv.ofBijective f
    ⟨(toPage_zero_inj SS.base q (q + 2) (by omega) hz0).comp (SS.base.prodE2_zero_bijective q).1,
     (toPage_surj SS.base 0 q (q + 2) (by omega) hz0).comp (SS.base.prodE2_zero_bijective q).2⟩
  { toEquiv := e
    map_add' := f.map_add'
    map_smul' := f.map_smul' }

private noncomputable def edgeMap {gA : GradedAlgebra k A} {gH : FilteredGradedModule gA H}
    (SS : ProductSerreSS gH B E) (q : ℕ)
    (hz0 : ∀ s (hs2 : 2 ≤ s) (_hsr : s < q + 2) (hsq : s ≤ q + 1),
      SS.base.d s 0 q hs2 hsq = 0) :
    gH.F 0 q →ₗ[k] B q :=
  (edgeEquiv SS q hz0).symm.toLinearMap.comp (SS.grProj 0 q)

private theorem edgeMap_spec {gA : GradedAlgebra k A} {gH : FilteredGradedModule gA H}
    (SS : ProductSerreSS gH B E) (q : ℕ)
    (hz0 : ∀ s (hs2 : 2 ≤ s) (_hsr : s < q + 2) (hsq : s ≤ q + 1),
      SS.base.d s 0 q hs2 hsq = 0) (h : gH.F 0 q) :
    toPage SS.base 0 q (q + 2) (by omega) hz0
      (SS.base.prodE2 0 q ⟨1, gA.one_mem⟩ (edgeMap SS q hz0 h)) = SS.grProj 0 q h :=
  (edgeEquiv SS q hz0).apply_symm_apply (SS.grProj 0 q h)

private theorem edgeMap_surj {gA : GradedAlgebra k A} {gH : FilteredGradedModule gA H}
    (SS : ProductSerreSS gH B E) (q : ℕ)
    (hz0 : ∀ s (hs2 : 2 ≤ s) (_hsr : s < q + 2) (hsq : s ≤ q + 1),
      SS.base.d s 0 q hs2 hsq = 0) :
    Function.Surjective (edgeMap SS q hz0) :=
  (edgeEquiv SS q hz0).symm.surjective.comp (SS.grProj_surj 0 q)

private theorem edgeMap_eq_zero_iff {gA : GradedAlgebra k A} {gH : FilteredGradedModule gA H}
    (SS : ProductSerreSS gH B E) (q : ℕ)
    (hz0 : ∀ s (hs2 : 2 ≤ s) (_hsr : s < q + 2) (hsq : s ≤ q + 1),
      SS.base.d s 0 q hs2 hsq = 0) (h : gH.F 0 q) :
    edgeMap SS q hz0 h = 0 ↔ h.1 ∈ gH.F 1 q := by
  change edgeMap SS q hz0 h = 0 ↔ h.1 ∈ gH.F (0 + 1) (q + 0)
  rw [← SS.grProj_ker 0 q h]
  constructor
  · intro he
    have hsp := edgeMap_spec SS q hz0 h
    rw [he, map_zero, map_zero] at hsp
    exact hsp.symm
  · intro hg
    have hsp := edgeMap_spec SS q hz0 h
    rw [hg] at hsp
    have hinj : Function.Injective (fun b : B q =>
        toPage SS.base 0 q (q + 2) (by omega) hz0 (SS.base.prodE2 0 q ⟨1, gA.one_mem⟩ b)) :=
      (toPage_zero_inj SS.base q (q + 2) (by omega) hz0).comp (SS.base.prodE2_zero_bijective q).1
    exact hinj (by dsimp only; rw [hsp, map_zero, map_zero])

private noncomputable def bElem {gA : GradedAlgebra k A} {gH : FilteredGradedModule gA H}
    (B_H : HomogeneousBasis gH) (SS : ProductSerreSS gH B E) (q : ℕ)
    (hz0 : ∀ s (hs2 : 2 ≤ s) (_hsr : s < q + 2) (hsq : s ≤ q + 1),
      SS.base.d s 0 q hs2 hsq = 0)
    (i : {i : B_H.ι // B_H.bdeg i = q}) : B q :=
  edgeMap SS q hz0 ⟨B_H.elem i.1, elem_mem_F0 B_H i⟩

private theorem grProj_prod_bElem {gA : GradedAlgebra k A} {gH : FilteredGradedModule gA H}
    (B_H : HomogeneousBasis gH) (SS : ProductSerreSS gH B E)
    (p q : ℕ) (a : gA.deg p) (i : {i : B_H.ι // B_H.bdeg i = q})
    (hz0 : ∀ s (hs2 : 2 ≤ s) (_hsr : s < q + 2) (hsq : s ≤ q + 1),
      SS.base.d s 0 q hs2 hsq = 0)
    (hzp : ∀ s (hs2 : 2 ≤ s) (_hsr : s < q + p + 2) (hsq : s ≤ q + 1),
      SS.base.d s p q hs2 hsq = 0) :
    SS.grProj p q ⟨a.1 • B_H.elem i.1,
      gH.F_smul a.2 (elem_mem_F0 B_H i)⟩ =
      toPage SS.base p q (q + p + 2) (by omega) hzp
        (SS.base.prodE2 p q a (bElem B_H SS q hz0 i)) :=
  SS.grProj_prod p q a ⟨B_H.elem i.1, elem_mem_F0 B_H i⟩
    (bElem B_H SS q hz0 i) hz0 hzp (edgeMap_spec SS q hz0 _).symm

/-! ### Spanning of `B q` and `E_2^{p,q}` by `bElem` on permanent-cycle rows -/

private theorem bElem_span {gA : GradedAlgebra k A} {gH : FilteredGradedModule gA H}
    (B_H : HomogeneousBasis gH) (SS : ProductSerreSS gH B E) (q : ℕ)
    (hz0 : ∀ s (hs2 : 2 ≤ s) (_hsr : s < q + 2) (hsq : s ≤ q + 1),
      SS.base.d s 0 q hs2 hsq = 0) (y : B q) :
    ∃ (s : Finset {i : B_H.ι // B_H.bdeg i = q})
      (c : {i : B_H.ι // B_H.bdeg i = q} → k),
      y = ∑ i ∈ s, c i • bElem B_H SS q hz0 i := by
  classical
  rcases edgeMap_surj SS q hz0 y with ⟨h, rfl⟩
  have hdeg : h.1 ∈ gH.deg q := gH.F_le_deg 0 q h.2
  rcases B_H.span_deg q h.1 hdeg with ⟨s₀, a, ha, hsum⟩
  have hterm_mem : ∀ i ∈ s₀, a i • B_H.elem i ∈ gH.F 0 q := by
    intro i hi
    rcases ha i hi with ⟨hle, ha_deg⟩
    have hsm := gH.F_smul ha_deg (show B_H.elem i ∈ gH.F 0 (B_H.bdeg i) by
      rw [gH.F_zero]; exact B_H.elem_mem i)
    have hadd : B_H.bdeg i + (q - B_H.bdeg i) = q := Nat.add_sub_of_le hle
    rw [hadd] at hsm
    exact F_antitone_le gH (Nat.zero_le _) hsm
  have hsum_sub : h = ∑ i ∈ s₀.attach, ⟨a i.1 • B_H.elem i.1, hterm_mem i.1 i.2⟩ := by
    apply Subtype.ext
    rw [hsum, Submodule.coe_sum]
    simpa using (Finset.sum_attach s₀ (fun i => a i • B_H.elem i)).symm
  rw [hsum_sub, map_sum]
  let s : Finset {i : B_H.ι // B_H.bdeg i = q} := s₀.subtype (fun i => B_H.bdeg i = q)
  let c : {i : B_H.ι // B_H.bdeg i = q} → k := fun i =>
    if hi : i.1 ∈ s₀ then
      have ha0 : a i.1 ∈ gA.deg 0 := by
        have h1 := (ha i.1 hi).2
        rw [i.2, Nat.sub_self] at h1
        exact h1
      Classical.choose (gA.connected (a i.1) ha0)
    else 0
  refine ⟨s, c, ?_⟩
  have hzero_lt : ∀ i ∈ s₀.attach, B_H.bdeg i.1 ≠ q →
      edgeMap SS q hz0 ⟨a i.1 • B_H.elem i.1, hterm_mem i.1 i.2⟩ = 0 := by
    intro i _ hne
    rw [edgeMap_eq_zero_iff]
    rcases ha i.1 i.2 with ⟨hle, ha_deg⟩
    have hpos : 1 ≤ q - B_H.bdeg i.1 := by omega
    have hsm := gH.F_smul ha_deg (show B_H.elem i.1 ∈ gH.F 0 (B_H.bdeg i.1) by
      rw [gH.F_zero]; exact B_H.elem_mem i.1)
    have hadd : B_H.bdeg i.1 + (q - B_H.bdeg i.1) = q := Nat.add_sub_of_le hle
    rw [hadd] at hsm
    exact F_antitone_le gH hpos hsm
  rw [← Finset.sum_filter_of_ne (p := fun i => B_H.bdeg i.1 = q)
    (fun i hi hnz => by by_contra hne; exact hnz (hzero_lt i hi hne))]
  refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_subtype.mpr i.2
  · intro i₁ _ i₂ _ hEq
    have hv := congrArg Subtype.val hEq
    exact Subtype.ext hv
  · intro j hj
    have hj0 : j.1 ∈ s₀ := Finset.mem_subtype.mp hj
    exact ⟨⟨j.1, hj0⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, j.2⟩, rfl⟩
  · intro i hi
    have hdeg_eq : B_H.bdeg i.1 = q := (Finset.mem_filter.mp hi).2
    have ha0 : a i.1 ∈ gA.deg 0 := by
      have h1 := (ha i.1 i.2).2
      rw [hdeg_eq, Nat.sub_self] at h1
      exact h1
    have hc_spec : a i.1 = algebraMap k A (c ⟨i.1, hdeg_eq⟩) := by
      dsimp only [c]
      rw [dif_pos i.2]
      exact Classical.choose_spec (gA.connected (a i.1) ha0)
    have hsub_eq : (⟨a i.1 • B_H.elem i.1, hterm_mem i.1 i.2⟩ : gH.F 0 q) =
        c ⟨i.1, hdeg_eq⟩ • ⟨B_H.elem i.1, by rw [gH.F_zero, ← hdeg_eq]; exact B_H.elem_mem i.1⟩ := by
      apply Subtype.ext
      change a i.1 • B_H.elem i.1 = c ⟨i.1, hdeg_eq⟩ • B_H.elem i.1
      rw [hc_spec, algMap_smul]
    rw [hsub_eq, map_smul]
    rfl

private theorem prodE2_span_bElem {gA : GradedAlgebra k A} {gH : FilteredGradedModule gA H}
    (B_H : HomogeneousBasis gH) (SS : ProductSerreSS gH B E) (p q : ℕ)
    (hz0 : ∀ s (hs2 : 2 ≤ s) (_hsr : s < q + 2) (hsq : s ≤ q + 1),
      SS.base.d s 0 q hs2 hsq = 0) (w : E 2 p q) :
    ∃ (s : Finset {i : B_H.ι // B_H.bdeg i = q})
      (x : {i : B_H.ι // B_H.bdeg i = q} → gA.deg p),
      w = ∑ i ∈ s, SS.base.prodE2 p q (x i) (bElem B_H SS q hz0 i) := by
  classical
  rcases SS.base.prodE2_span p q w with ⟨n, a, y, rfl⟩
  let s_j : Fin n → Finset {i : B_H.ι // B_H.bdeg i = q} := fun j =>
    Classical.choose (bElem_span B_H SS q hz0 (y j))
  let c_j : Fin n → ({i : B_H.ι // B_H.bdeg i = q} → k) := fun j =>
    Classical.choose (Classical.choose_spec (bElem_span B_H SS q hz0 (y j)))
  have hy_spec : ∀ j, y j = ∑ i ∈ s_j j, c_j j i • bElem B_H SS q hz0 i := fun j =>
    Classical.choose_spec (Classical.choose_spec (bElem_span B_H SS q hz0 (y j)))
  let s : Finset {i : B_H.ι // B_H.bdeg i = q} := Finset.univ.biUnion s_j
  let x : {i : B_H.ι // B_H.bdeg i = q} → gA.deg p := fun i =>
    ∑ j : Fin n, if i ∈ s_j j then c_j j i • a j else 0
  refine ⟨s, x, ?_⟩
  calc ∑ j : Fin n, SS.base.prodE2 p q (a j) (y j)
      = ∑ j : Fin n, ∑ i ∈ s_j j, SS.base.prodE2 p q (c_j j i • a j) (bElem B_H SS q hz0 i) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hy_spec j, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, map_smul, LinearMap.smul_apply]
    _ = ∑ j : Fin n, ∑ i ∈ s,
          SS.base.prodE2 p q (if i ∈ s_j j then c_j j i • a j else 0) (bElem B_H SS q hz0 i) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_subset (Finset.subset_biUnion_of_mem s_j (Finset.mem_univ j))]
        · refine Finset.sum_congr rfl fun i hi => by rw [if_pos hi]
        · intro i _ hi; rw [if_neg hi, map_zero, LinearMap.zero_apply]
    _ = ∑ i ∈ s, ∑ j : Fin n,
          SS.base.prodE2 p q (if i ∈ s_j j then c_j j i • a j else 0) (bElem B_H SS q hz0 i) :=
        sum_comm_finset Finset.univ s _
    _ = ∑ i ∈ s, SS.base.prodE2 p q (x i) (bElem B_H SS q hz0 i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [x]
        rw [map_sum, linearMap_sum_apply]

/-! ### Descending filtration lemma -/

private theorem filtration_span_lower {gA : GradedAlgebra k A} {gH : FilteredGradedModule gA H}
    (B_H : HomogeneousBasis gH) (SS : ProductSerreSS gH B E)
    (q_bound : ℕ)
    (hbelow : ∀ (q' : ℕ), q' < q_bound →
      ∀ (r p : ℕ) (hr : 2 ≤ r) (hq' : r ≤ q' + 1), SS.base.d r p q' hr hq' = 0) :
    ∀ (m : ℕ) (n p : ℕ), n + 1 - p = m → (p ≤ n → n - p < q_bound) →
      ∀ (u : H), u ∈ gH.F p n →
        ∃ (t : Finset B_H.ι) (c : B_H.ι → A),
          (∀ j ∈ t, p ≤ n ∧ B_H.bdeg j ≤ n - p) ∧ u = ∑ j ∈ t, c j • B_H.elem j
  | 0, n, p, hm, _, u, hu => by
    have hge : n + 1 ≤ p := by omega
    have hu0 : u = 0 := gH.F_top_bot n u (F_antitone_le gH hge hu)
    exact ⟨∅, fun _ => 0, fun _ h => absurd h (Finset.notMem_empty _), by simp [hu0]⟩
  | m + 1, n, p, hm, hlt, u, hu => by
    classical
    have hpn : p ≤ n := by omega
    let q'' : ℕ := n - p
    have hqp : q'' + p = n := Nat.sub_add_cancel hpn
    have hq''lt : q'' < q_bound := hlt hpn
    have hz0 : ∀ s (hs2 : 2 ≤ s) (_hsr : s < q'' + 2) (hsq : s ≤ q'' + 1),
        SS.base.d s 0 q'' hs2 hsq = 0 := fun s hs2 _ hsq => hbelow q'' hq''lt s 0 hs2 hsq
    have hzp : ∀ s (hs2 : 2 ≤ s) (_hsr : s < q'' + p + 2) (hsq : s ≤ q'' + 1),
        SS.base.d s p q'' hs2 hsq = 0 := fun s hs2 _ hsq => hbelow q'' hq''lt s p hs2 hsq
    have hu' : u ∈ gH.F p (q'' + p) := by rwa [hqp]
    rcases toPage_surj SS.base p q'' (q'' + p + 2) (by omega) hzp (SS.grProj p q'' ⟨u, hu'⟩) with
      ⟨w, hw⟩
    rcases prodE2_span_bElem B_H SS p q'' hz0 w with ⟨s₁, x, rfl⟩
    let u₁ : H := ∑ i ∈ s₁, (x i).1 • B_H.elem i.1
    have hu₁_mem : u₁ ∈ gH.F p (q'' + p) := by
      refine Submodule.sum_mem _ fun i _ => ?_
      exact gH.F_smul (x i).2 (elem_mem_F0 B_H i)
    have hgr_u₁ : SS.grProj p q'' ⟨u₁, hu₁_mem⟩ = SS.grProj p q'' ⟨u, hu'⟩ := by
      have hsub_u₁ : (⟨u₁, hu₁_mem⟩ : gH.F p (q'' + p)) =
          ∑ i ∈ s₁, ⟨(x i).1 • B_H.elem i.1,
            gH.F_smul (x i).2 (elem_mem_F0 B_H i)⟩ := by
        apply Subtype.ext
        simp [u₁]
      rw [hsub_u₁, map_sum, ← hw, map_sum]
      refine Finset.sum_congr rfl fun i _ => grProj_prod_bElem B_H SS p q'' (x i) i hz0 hzp
    have hdiff_mem : u - u₁ ∈ gH.F (p + 1) n := by
      have hdiff_p : u - u₁ ∈ gH.F p (q'' + p) := Submodule.sub_mem _ hu' hu₁_mem
      have hgr0 : SS.grProj p q'' ⟨u - u₁, hdiff_p⟩ = 0 := by
        have hsub : (⟨u - u₁, hdiff_p⟩ : gH.F p (q'' + p)) =
            ⟨u, hu'⟩ - ⟨u₁, hu₁_mem⟩ := rfl
        rw [hsub, map_sub, hgr_u₁, sub_self]
      have hmem : u - u₁ ∈ gH.F (p + 1) (q'' + p) := (SS.grProj_ker p q'' ⟨u - u₁, hdiff_p⟩).mp hgr0
      rwa [hqp] at hmem
    rcases filtration_span_lower B_H SS q_bound hbelow m n (p + 1) (by omega)
      (fun h => by have := hlt hpn; omega) (u - u₁) hdiff_mem with ⟨t₂, c₂, ht₂, hdiff_eq⟩
    let t₁ : Finset B_H.ι := s₁.image Subtype.val
    let c₁ : B_H.ι → A := fun j =>
      if hj : B_H.bdeg j = q'' then (x ⟨j, hj⟩).1 else 0
    have hu₁_eq : u₁ = ∑ j ∈ t₁, c₁ j • B_H.elem j := by
      dsimp only [u₁, t₁]
      rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [c₁]
      rw [dif_pos i.2]
    let t : Finset B_H.ι := t₁ ∪ t₂
    let c : B_H.ι → A := fun j =>
      (if j ∈ t₁ then c₁ j else 0) + (if j ∈ t₂ then c₂ j else 0)
    refine ⟨t, c, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_union.mp hj with hj₁ | hj₂
      · rcases Finset.mem_image.mp hj₁ with ⟨i, _, rfl⟩
        exact ⟨hpn, le_of_eq i.2⟩
      · have := ht₂ j hj₂
        exact ⟨hpn, by omega⟩
    · have hsum_c : ∑ j ∈ t, c j • B_H.elem j =
          (∑ j ∈ t₁, c₁ j • B_H.elem j) + (∑ j ∈ t₂, c₂ j • B_H.elem j) := by
        simp only [c, add_smul, Finset.sum_add_distrib]
        congr 1
        · rw [← Finset.sum_subset Finset.subset_union_left]
          · refine Finset.sum_congr rfl fun j hj => by rw [if_pos hj]
          · intro j _ hj; rw [if_neg hj, zero_smul]
        · rw [← Finset.sum_subset Finset.subset_union_right]
          · refine Finset.sum_congr rfl fun j hj => by rw [if_pos hj]
          · intro j _ hj; rw [if_neg hj, zero_smul]
      rw [hsum_c, ← hu₁_eq, ← hdiff_eq, add_sub_cancel]

/-! ### Collapse at `E_2` -/

private theorem ss_collapses {gA : GradedAlgebra k A} {gH : FilteredGradedModule gA H}
    (B_H : HomogeneousBasis gH) (SS : ProductSerreSS gH B E) :
    ∀ (r p q : ℕ) (hr : 2 ≤ r) (hq : r ≤ q + 1), SS.base.d r p q hr hq = 0 := by
  classical
  by_contra hne
  have hexQ : ∃ q : ℕ, ∃ (r p : ℕ) (hr : 2 ≤ r) (hq : r ≤ q + 1), SS.base.d r p q hr hq ≠ 0 := by
    push Not at hne
    rcases hne with ⟨r, p, q, hr, hq, hnz⟩
    exact ⟨q, r, p, hr, hq, hnz⟩
  let q : ℕ := Nat.find hexQ
  have hq_spec : ∃ (r p : ℕ) (hr : 2 ≤ r) (hq : r ≤ q + 1), SS.base.d r p q hr hq ≠ 0 :=
    Nat.find_spec hexQ
  have hbelow : ∀ (q' : ℕ), q' < q →
      ∀ (r p : ℕ) (hr : 2 ≤ r) (hq' : r ≤ q' + 1), SS.base.d r p q' hr hq' = 0 := by
    intro q' hq'lt r p hr hq'
    by_contra hnz
    exact Nat.find_min hexQ hq'lt ⟨r, p, hr, hq', hnz⟩
  have hexR : ∃ r : ℕ, ∃ (p : ℕ) (hr : 2 ≤ r) (hq : r ≤ q + 1), SS.base.d r p q hr hq ≠ 0 :=
    hq_spec
  let r₀ : ℕ := Nat.find hexR
  rcases Nat.find_spec hexR with ⟨p₀, hr₀, hq₀, hdnz⟩
  have hbefore : ∀ (s : ℕ) (hs2 : 2 ≤ s), s < r₀ → ∀ (p : ℕ) (hsq : s ≤ q + 1),
      SS.base.d s p q hs2 hsq = 0 := by
    intro s hs2 hslt p hsq
    by_contra hnz
    exact Nat.find_min hexR hslt ⟨p, hs2, hsq, hnz⟩
  -- Step B: Find a nonzero differential out of column 0 on page r₀, row q
  have hexY0 : ∃ y₀ : E r₀ 0 q, SS.base.d r₀ 0 q hr₀ hq₀ y₀ ≠ 0 := by
    by_contra hall0
    push Not at hall0
    apply hdnz
    ext z
    have hzp0 : ∀ s (hs2 : 2 ≤ s) (_hsr : s < r₀) (hsq : s ≤ q + 1),
        SS.base.d s p₀ q hs2 hsq = 0 := fun s hs2 hsr hsq => hbefore s hs2 hsr p₀ hsq
    have hz00 : ∀ s (hs2 : 2 ≤ s) (_hsr : s < r₀) (hsq : s ≤ q + 1),
        SS.base.d s 0 q hs2 hsq = 0 := fun s hs2 hsr hsq => hbefore s hs2 hsr 0 hsq
    rcases toPage_surj SS.base p₀ q r₀ hr₀ hzp0 z with ⟨w, rfl⟩
    rcases SS.base.prodE2_span p₀ q w with ⟨n, a, b, rfl⟩
    simp only [map_sum, LinearMap.zero_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← SS.base.actE_E2 p₀ q (a j) (b j), toPage_actE SS.base p₀ q r₀ hr₀ hz00 hzp0]
    exact SS.base.d_actE_eq_zero r₀ p₀ q hr₀ hq₀ (a j) _ (hall0 _)
  rcases hexY0 with ⟨y₀, hy₀⟩
  -- Step C: Lift d_{r₀}(y₀) ∈ E_{r₀}^{r₀, q'} to h ∈ F^{r₀} H^{q+1} and prove h ∈ F^{r₀+1} H^{q+1}
  let q' : ℕ := q + 1 - r₀
  have hq'lt : q' < q := by omega
  have hr₀q' : q' + r₀ = q + 1 := Nat.sub_add_cancel hq₀
  have hzr₀ : ∀ s (hs2 : 2 ≤ s) (_hsr : s < r₀) (hsq : s ≤ q' + 1),
      SS.base.d s r₀ q' hs2 hsq = 0 := fun s hs2 _ hsq => hbelow q' hq'lt s r₀ hs2 hsq
  have hzr₀_inf : ∀ s (hs2 : 2 ≤ s) (_hsr : s < q' + r₀ + 2) (hsq : s ≤ q' + 1),
      SS.base.d s r₀ q' hs2 hsq = 0 := fun s hs2 _ hsq => hbelow q' hq'lt s r₀ hs2 hsq
  have hz0' : ∀ s (hs2 : 2 ≤ s) (_hsr : s < q' + 2) (hsq : s ≤ q' + 1),
      SS.base.d s 0 q' hs2 hsq = 0 := fun s hs2 _ hsq => hbelow q' hq'lt s 0 hs2 hsq
  rcases toPage_surj SS.base r₀ q' r₀ hr₀ hzr₀ (SS.base.d r₀ 0 q hr₀ hq₀ y₀) with ⟨w₀, hw₀⟩
  rcases prodE2_span_bElem B_H SS r₀ q' hz0' w₀ with ⟨s, x, hw₀_eq⟩
  let h : H := ∑ i ∈ s, (x i).1 • B_H.elem i.1
  have hh_mem : h ∈ gH.F r₀ (q' + r₀) := by
    refine Submodule.sum_mem _ fun i _ => ?_
    exact gH.F_smul (x i).2 (elem_mem_F0 B_H i)
  have hgr_h : SS.grProj r₀ q' ⟨h, hh_mem⟩ = 0 := by
    have hsub_h : (⟨h, hh_mem⟩ : gH.F r₀ (q' + r₀)) =
        ∑ i ∈ s, ⟨(x i).1 • B_H.elem i.1,
          gH.F_smul (x i).2 (elem_mem_F0 B_H i)⟩ := by
      apply Subtype.ext
      simp [h]
    rw [hsub_h, map_sum]
    have h1 : ∑ i ∈ s, SS.grProj r₀ q' ⟨(x i).1 • B_H.elem i.1,
          gH.F_smul (x i).2 (elem_mem_F0 B_H i)⟩ =
        toPage SS.base r₀ q' (q' + r₀ + 2) (by omega) hzr₀_inf w₀ := by
      rw [hw₀_eq, map_sum]
      exact Finset.sum_congr rfl fun i _ => grProj_prod_bElem B_H SS r₀ q' (x i) i hz0' hzr₀_inf
    rw [h1]
    exact toPage_kill_im SS.base hr₀ hq₀ y₀ w₀ (q' + r₀ + 2) (by omega) hzr₀_inf hw₀
  have hh_next : h ∈ gH.F (r₀ + 1) (q + 1) := by
    have hmem : h ∈ gH.F (r₀ + 1) (q' + r₀) := (SS.grProj_ker r₀ q' ⟨h, hh_mem⟩).mp hgr_h
    rwa [hr₀q'] at hmem
  -- Step D: Express h in terms of basis elements of degree < q'
  rcases filtration_span_lower B_H SS q hbelow (q + 2 - (r₀ + 1)) (q + 1) (r₀ + 1)
    rfl (fun _ => by omega) h hh_next with ⟨t, c, ht, hh_eq⟩
  -- Step E: Linear independence forces x i = 0 for all i ∈ s, contradicting d_{r₀}(y₀) ≠ 0
  let s_val : Finset B_H.ι := s.image Subtype.val
  have hdisj : Disjoint s_val t := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rcases Finset.mem_image.mp hj1 with ⟨i, _, rfl⟩
    have hle := (ht i.1 hj2).1
    have hlt := (ht i.1 hj2).2
    have heq := i.2
    have hq₀' : r₀ ≤ q + 1 := hq₀
    have hr₀' : 2 ≤ r₀ := hr₀
    dsimp only [q'] at hlt heq
    omega
  let coeff : B_H.ι → A := fun j =>
    if hj : B_H.bdeg j = q' then (x ⟨j, hj⟩).1 else - c j
  have hlin0 : ∑ j ∈ s_val ∪ t, coeff j • B_H.elem j = 0 := by
    rw [Finset.sum_union hdisj]
    have h1 : ∑ j ∈ s_val, coeff j • B_H.elem j = h := by
      dsimp only [s_val, h]
      rw [Finset.sum_image (fun _ _ _ _ he => Subtype.ext he)]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [coeff]
      rw [dif_pos i.2]
    have h2 : ∑ j ∈ t, coeff j • B_H.elem j = - h := by
      rw [hh_eq, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : B_H.bdeg j ≠ q' := by
        have hle := (ht j hj).1
        have hlt := (ht j hj).2
        have hq₀' : r₀ ≤ q + 1 := hq₀
        have hr₀' : 2 ≤ r₀ := hr₀
        dsimp only [q'] at hlt ⊢
        omega
      dsimp only [coeff]
      rw [dif_neg hne, neg_smul]
    rw [h1, h2, add_neg_cancel]
  have hx0 : ∀ i ∈ s, x i = 0 := by
    intro i hi
    have hmem : i.1 ∈ s_val ∪ t := Finset.mem_union_left t (Finset.mem_image_of_mem Subtype.val hi)
    have h0 := B_H.linIndep (s_val ∪ t) coeff hlin0 i.1 hmem
    dsimp only [coeff] at h0
    rw [dif_pos i.2] at h0
    exact Subtype.ext h0
  have hw0_zero : w₀ = 0 := by
    rw [hw₀_eq]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [hx0 i hi, map_zero, LinearMap.zero_apply]
  rw [hw0_zero, map_zero] at hw₀
  exact hy₀ hw₀.symm

/-! ### Fiber basis from edge images after collapse -/

private theorem fiber_basis {gA : GradedAlgebra k A} {gH : FilteredGradedModule gA H}
    (B_H : HomogeneousBasis gH) (SS : ProductSerreSS gH B E)
    (hcol : ∀ (r p q : ℕ) (hr : 2 ≤ r) (hq : r ≤ q + 1), SS.base.d r p q hr hq = 0) :
    ∃ (b : ∀ q : ℕ, {i : B_H.ι // B_H.bdeg i = q} → B q),
      (∀ (q : ℕ) (y : B q),
        ∃ (s : Finset {i : B_H.ι // B_H.bdeg i = q})
          (c : {i : B_H.ι // B_H.bdeg i = q} → k),
          y = ∑ i ∈ s, c i • b q i) ∧
      (∀ (q : ℕ) (s : Finset {i : B_H.ι // B_H.bdeg i = q})
        (c : {i : B_H.ι // B_H.bdeg i = q} → k),
        (∑ i ∈ s, c i • b q i) = 0 → ∀ i ∈ s, c i = 0) := by
  classical
  have hz0 : ∀ q s (hs2 : 2 ≤ s) (_hsr : s < q + 2) (hsq : s ≤ q + 1),
      SS.base.d s 0 q hs2 hsq = 0 := fun q s hs2 _ hsq => hcol s 0 q hs2 hsq
  let b : ∀ q : ℕ, {i : B_H.ι // B_H.bdeg i = q} → B q := fun q i =>
    bElem B_H SS q (hz0 q) i
  refine ⟨b, fun q y => bElem_span B_H SS q (hz0 q) y, ?_⟩
  intro q s c hsum0
  let h : H := ∑ i ∈ s, algebraMap k A (c i) • B_H.elem i.1
  have hh_mem : h ∈ gH.F 0 q := by
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [algMap_smul]
    exact Submodule.smul_mem _ _ (elem_mem_F0 B_H i)
  have hedge0 : edgeMap SS q (hz0 q) ⟨h, hh_mem⟩ = 0 := by
    have hsub : (⟨h, hh_mem⟩ : gH.F 0 q) =
        ∑ i ∈ s, c i • ⟨B_H.elem i.1, elem_mem_F0 B_H i⟩ := by
      apply Subtype.ext
      simp only [h, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change algebraMap k A (c i) • B_H.elem i.1 = c i • B_H.elem i.1
      rw [algMap_smul]
    rw [hsub, map_sum]
    simp only [map_smul]
    exact hsum0
  have hh_F1 : h ∈ gH.F 1 q := (edgeMap_eq_zero_iff SS q (hz0 q) ⟨h, hh_mem⟩).mp hedge0
  rcases filtration_span_lower B_H SS q (fun q' _ r p hr hq' => hcol r p q' hr hq')
    (q + 1 - 1) q 1 rfl (fun h1 => by omega) h hh_F1 with ⟨t, d, ht, hh_eq⟩
  let s_val : Finset B_H.ι := s.image Subtype.val
  have hdisj : Disjoint s_val t := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rcases Finset.mem_image.mp hj1 with ⟨i, _, rfl⟩
    have h1 := (ht i.1 hj2).1
    have h2 := (ht i.1 hj2).2
    have heq := i.2
    omega
  let coeff : B_H.ι → A := fun j =>
    if hj : B_H.bdeg j = q then algebraMap k A (c ⟨j, hj⟩) else - d j
  have hlin0 : ∑ j ∈ s_val ∪ t, coeff j • B_H.elem j = 0 := by
    rw [Finset.sum_union hdisj]
    have h1 : ∑ j ∈ s_val, coeff j • B_H.elem j = h := by
      dsimp only [s_val, h]
      rw [Finset.sum_image (fun _ _ _ _ he => Subtype.ext he)]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [coeff]
      rw [dif_pos i.2]
    have h2 : ∑ j ∈ t, coeff j • B_H.elem j = - h := by
      rw [hh_eq, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : B_H.bdeg j ≠ q := by
        have h1 := (ht j hj).1
        have h2 := (ht j hj).2
        omega
      dsimp only [coeff]
      rw [dif_neg hne, neg_smul]
    rw [h1, h2, add_neg_cancel]
  intro i hi
  have hmem : i.1 ∈ s_val ∪ t := Finset.mem_union_left t (Finset.mem_image_of_mem Subtype.val hi)
  have h0 := B_H.linIndep (s_val ∪ t) coeff hlin0 i.1 hmem
  dsimp only [coeff] at h0
  rw [dif_pos i.2] at h0
  by_contra hc_nz
  have h1 : (1 : A) = 0 := by
    have hmul := congrArg (fun z : A => algebraMap k A (c i)⁻¹ * z) h0
    simp only [mul_zero, ← map_mul, inv_mul_cancel₀ hc_nz, map_one] at hmul
    exact hmul
  exact gA.one_ne_zero h1

end Proofs

end OMA.S_mo_293911

theorem OMA.solution : type_of% @OMA.S_mo_293911.main := by
  intro k A H _ _ _ _ _ _ _ B _ _ E _ _ gA gH B_H SS
  have hcol := OMA.S_mo_293911.ss_collapses B_H SS
  exact ⟨hcol, OMA.S_mo_293911.fiber_basis B_H SS hcol⟩
