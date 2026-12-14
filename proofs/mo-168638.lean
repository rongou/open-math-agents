import OMAStatements.S_mo_168638

open OMA.S_mo_168638

namespace OMA.P_mo_168638

open MvPolynomial
open scoped MonomialOrder

section OrderAndSpan

private noncomputable def modKeyPot {n r : ℕ} (m : MonomialOrder (Fin n))
    (a : (Fin n →₀ ℕ) × Fin r) : Fin r ×ₗ m.syn :=
  toLex (a.2, m.toSyn a.1)

private noncomputable def modKeyTop {n r : ℕ} (m : MonomialOrder (Fin n))
    (a : (Fin n →₀ ℕ) × Fin r) : m.syn ×ₗ Fin r :=
  toLex (m.toSyn a.1, a.2)

private lemma modKeyPot_injective {n r : ℕ} (m : MonomialOrder (Fin n)) :
    Function.Injective (modKeyPot (r := r) m) := by
  intro a b h
  have h' : (a.2, m.toSyn a.1) = (b.2, m.toSyn b.1) := toLex.injective h
  have h1 : a.1 = b.1 := m.toSyn.injective (Prod.ext_iff.mp h').2
  have h2 : a.2 = b.2 := (Prod.ext_iff.mp h').1
  exact Prod.ext h1 h2

private lemma modKeyTop_injective {n r : ℕ} (m : MonomialOrder (Fin n)) :
    Function.Injective (modKeyTop (r := r) m) := by
  intro a b h
  have h' : (m.toSyn a.1, a.2) = (m.toSyn b.1, b.2) := toLex.injective h
  have h1 : a.1 = b.1 := m.toSyn.injective (Prod.ext_iff.mp h').1
  have h2 : a.2 = b.2 := (Prod.ext_iff.mp h').2
  exact Prod.ext h1 h2

private lemma modMonomialLt_pot_iff {n r : ℕ} (m : MonomialOrder (Fin n))
    (a b : (Fin n →₀ ℕ) × Fin r) :
    modMonomialLt m ModuleOrderKind.pot a b ↔ modKeyPot m a < modKeyPot m b := by
  simp [modMonomialLt, modKeyPot, Prod.Lex.toLex_lt_toLex]

private lemma modMonomialLe_pot_iff {n r : ℕ} (m : MonomialOrder (Fin n))
    (a b : (Fin n →₀ ℕ) × Fin r) :
    modMonomialLe m ModuleOrderKind.pot a b ↔ modKeyPot m a ≤ modKeyPot m b := by
  rw [modMonomialLe, modMonomialLt_pot_iff, le_iff_lt_or_eq, (modKeyPot_injective m).eq_iff]

private lemma modMonomialLt_top_iff {n r : ℕ} (m : MonomialOrder (Fin n))
    (a b : (Fin n →₀ ℕ) × Fin r) :
    modMonomialLt m ModuleOrderKind.top a b ↔ modKeyTop m a < modKeyTop m b := by
  simp [modMonomialLt, modKeyTop, Prod.Lex.toLex_lt_toLex, m.toSyn.injective.eq_iff]

private lemma modMonomialLe_top_iff {n r : ℕ} (m : MonomialOrder (Fin n))
    (a b : (Fin n →₀ ℕ) × Fin r) :
    modMonomialLe m ModuleOrderKind.top a b ↔ modKeyTop m a ≤ modKeyTop m b := by
  rw [modMonomialLe, modMonomialLt_top_iff, le_iff_lt_or_eq, (modKeyTop_injective m).eq_iff]

private lemma mem_vecSupport_iff {K : Type*} [CommRing K] {n r : ℕ}
    (v : Fin r → MvPolynomial (Fin n) K) (s : (Fin n →₀ ℕ) × Fin r) :
    s ∈ vecSupport v ↔ (v s.2).coeff s.1 ≠ 0 := by
  classical
  simp only [vecSupport, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image,
    mem_support_iff, true_and]
  constructor
  · rintro ⟨i, α, hα, rfl⟩
    exact hα
  · intro h
    exact ⟨s.2, s.1, h, rfl⟩

private lemma vecSupport_eq_empty_iff {K : Type*} [CommRing K] {n r : ℕ}
    (v : Fin r → MvPolynomial (Fin n) K) :
    vecSupport v = ∅ ↔ v = 0 := by
  rw [Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h
    ext i α
    have hs := h (α, i)
    rw [mem_vecSupport_iff] at hs
    simpa using not_not.mp hs
  · rintro rfl s hs
    rw [mem_vecSupport_iff] at hs
    simp at hs

private lemma exists_modLeadingMonomial {K : Type*} [CommRing K] {n r : ℕ}
    (m : MonomialOrder (Fin n)) (kind : ModuleOrderKind)
    {v : Fin r → MvPolynomial (Fin n) K} (hv : v ≠ 0) :
    ∃ tv, IsModLeadingMonomial m kind v tv := by
  have hne : (vecSupport v).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (mt (vecSupport_eq_empty_iff v).mp hv)
  cases kind with
  | pot =>
    obtain ⟨tv, hmem, hmax⟩ := Finset.exists_max_image (vecSupport v) (modKeyPot m) hne
    refine ⟨tv, hmem, fun s hs => ?_⟩
    rw [modMonomialLe_pot_iff]
    exact hmax s hs
  | top =>
    obtain ⟨tv, hmem, hmax⟩ := Finset.exists_max_image (vecSupport v) (modKeyTop m) hne
    refine ⟨tv, hmem, fun s hs => ?_⟩
    rw [modMonomialLe_top_iff]
    exact hmax s hs

private lemma modMonomialLe_add_left {n r : ℕ} (m : MonomialOrder (Fin n)) (kind : ModuleOrderKind)
    (α : Fin n →₀ ℕ) {a b : (Fin n →₀ ℕ) × Fin r}
    (hab : modMonomialLe m kind a b) :
    modMonomialLe m kind (α + a.1, a.2) (α + b.1, b.2) := by
  cases kind with
  | pot =>
    rw [modMonomialLe_pot_iff] at hab ⊢
    simp only [modKeyPot, Prod.Lex.toLex_le_toLex, map_add] at hab ⊢
    rcases hab with (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, add_le_add_right h2 _⟩
  | top =>
    rw [modMonomialLe_top_iff] at hab ⊢
    simp only [modKeyTop, Prod.Lex.toLex_le_toLex, map_add] at hab ⊢
    rcases hab with (h | ⟨h1, h2⟩)
    · exact Or.inl (add_lt_add_right h _)
    · exact Or.inr ⟨congrArg (m.toSyn α + ·) h1, h2⟩

private lemma modMonomialLt_of_le_of_ne {n r : ℕ} (m : MonomialOrder (Fin n))
    (kind : ModuleOrderKind) {a b : (Fin n →₀ ℕ) × Fin r}
    (hle : modMonomialLe m kind a b) (hne : a ≠ b) :
    modMonomialLt m kind a b := by
  rcases hle with h | rfl
  · exact h
  · exact absurd rfl hne

private lemma modMonomialLt_wf {n r : ℕ} (m : MonomialOrder (Fin n)) (kind : ModuleOrderKind) :
    WellFounded (modMonomialLt (r := r) m kind) := by
  cases kind with
  | pot =>
    have h := InvImage.wf (modKeyPot (r := r) m) (wellFounded_lt (α := Fin r ×ₗ m.syn))
    refine Subrelation.wf ?_ h
    intro a b hab
    exact (modMonomialLt_pot_iff m a b).mp hab
  | top =>
    have h := InvImage.wf (modKeyTop (r := r) m) (wellFounded_lt (α := m.syn ×ₗ Fin r))
    refine Subrelation.wf ?_ h
    intro a b hab
    exact (modMonomialLt_top_iff m a b).mp hab

private theorem span_eq_of_groebner {K : Type*} [Field K] {n r : ℕ}
    (m : MonomialOrder (Fin n)) (kind : ModuleOrderKind)
    (M : Submodule (MvPolynomial (Fin n) K) (Fin r → MvPolynomial (Fin n) K))
    (G : Finset (Fin r → MvPolynomial (Fin n) K))
    (hG_sub : (↑G : Set (Fin r → MvPolynomial (Fin n) K)) ⊆ (M : Set _))
    (hG_lead : ∀ v ∈ M, ∀ tv, IsModLeadingMonomial m kind v tv →
      ∃ g ∈ G, ∃ tg, IsModLeadingMonomial m kind g tg ∧ modMonomialDvd tg tv) :
    Submodule.span (MvPolynomial (Fin n) K) (↑G : Set _) = M := by
  apply le_antisymm
  · exact Submodule.span_le.mpr hG_sub
  · intro v hv
    by_cases hv0 : v = 0
    · subst hv0; exact Submodule.zero_mem _
    obtain ⟨tv, htv⟩ := exists_modLeadingMonomial m kind hv0
    have key : ∀ tv' : (Fin n →₀ ℕ) × Fin r, ∀ w ∈ M,
        IsModLeadingMonomial m kind w tv' →
        w ∈ Submodule.span (MvPolynomial (Fin n) K) (↑G : Set _) := by
      intro tv'
      induction tv' using (modMonomialLt_wf m kind).induction with
      | h tv' ih =>
        intro w hw htw
        obtain ⟨g, hgG, tg, htg, hdvd⟩ := hG_lead w hw tv' htw
        rcases hdvd with ⟨htg_idx, htg_exp⟩
        let α : Fin n →₀ ℕ := tv'.1 - tg.1
        have hα : α + tg.1 = tv'.1 := tsub_add_cancel_of_le htg_exp
        have hgi_ne : (g tg.2).coeff tg.1 ≠ 0 := by
          rw [← mem_vecSupport_iff]; exact htg.1
        let c : K := (w tv'.2).coeff tv'.1 / (g tg.2).coeff tg.1
        let w' : Fin r → MvPolynomial (Fin n) K := w - (monomial α c) • g
        have hw'M : w' ∈ M :=
          M.sub_mem hw (M.smul_mem _ (hG_sub hgG))
        have hw'_at_tv : (w' tv'.2).coeff tv'.1 = 0 := by
          simp only [w', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, coeff_sub]
          rw [← htg_idx, ← hα, coeff_monomial_mul]
          simp only [c]
          rw [div_mul_cancel₀ _ hgi_ne, htg_idx, hα, sub_self]
        have hw'span : w' ∈ Submodule.span (MvPolynomial (Fin n) K) (↑G : Set _) := by
          by_cases hw'0 : w' = 0
          · rw [hw'0]; exact Submodule.zero_mem _
          obtain ⟨tw', htw'⟩ := exists_modLeadingMonomial m kind hw'0
          have hlt : modMonomialLt m kind tw' tv' := by
            apply modMonomialLt_of_le_of_ne m kind
            · have hmem := htw'.1
              rw [mem_vecSupport_iff] at hmem
              simp only [w', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, coeff_sub] at hmem
              by_cases h1 : (w tw'.2).coeff tw'.1 ≠ 0
              · exact htw.2 tw' ((mem_vecSupport_iff w tw').mpr h1)
              · have h2 : (monomial α c * g tw'.2).coeff tw'.1 ≠ 0 := by
                  intro h0
                  apply hmem
                  simp [not_not.mp h1, h0]
                rw [coeff_monomial_mul'] at h2
                split_ifs at h2 with hle
                · have hg2 : (g tw'.2).coeff (tw'.1 - α) ≠ 0 := by
                    intro h0; apply h2; simp [h0]
                  have hgmem : (tw'.1 - α, tw'.2) ∈ vecSupport g :=
                    (mem_vecSupport_iff g (tw'.1 - α, tw'.2)).mpr hg2
                  have hgle := modMonomialLe_add_left m kind α (htg.2 _ hgmem)
                  rw [add_tsub_cancel_of_le hle, hα, htg_idx] at hgle
                  exact hgle
                · exact absurd rfl h2
            · intro heq
              have hmem := htw'.1
              rw [heq, mem_vecSupport_iff] at hmem
              exact hmem hw'_at_tv
          exact ih tw' hlt w' hw'M htw'
        have hsmul : (monomial α c) • g ∈ Submodule.span (MvPolynomial (Fin n) K) (↑G : Set _) :=
          Submodule.smul_mem _ _ (Submodule.subset_span hgG)
        have hadd : w = w' + (monomial α c) • g := by simp [w']
        rw [hadd]
        exact Submodule.add_mem _ hw'span hsmul
    exact key tv v hv htv

end OrderAndSpan

section IdealOrder

private def xVar {n r : ℕ} (a : Fin n) : Fin (n + r) := Fin.castAdd r a
private def yVar {n r : ℕ} (i : Fin r) : Fin (n + r) := Fin.natAdd n i

private lemma xVar_injective {n r : ℕ} : Function.Injective (xVar (n := n) (r := r)) :=
  Fin.castAdd_injective n r

private noncomputable def splitEquiv (n r : ℕ) :
    (Fin (n + r) →₀ ℕ) ≃+ (Fin n →₀ ℕ) × (Fin r →₀ ℕ) :=
  (Finsupp.domCongr finSumFinEquiv.symm).trans Finsupp.sumFinsuppAddEquivProdFinsupp

private noncomputable def xPart {n r : ℕ} (γ : Fin (n + r) →₀ ℕ) : Fin n →₀ ℕ :=
  (splitEquiv n r γ).1

private noncomputable def yPart {n r : ℕ} (γ : Fin (n + r) →₀ ℕ) : Fin r →₀ ℕ :=
  (splitEquiv n r γ).2

private lemma splitEquiv_monotone {n r : ℕ} : Monotone (splitEquiv n r) := by
  intro a b hab
  simp only [splitEquiv, AddEquiv.coe_trans, Function.comp_apply]
  constructor
  · intro i
    simp only [Finsupp.fst_sumFinsuppAddEquivProdFinsupp, Finsupp.domCongr_apply,
      Finsupp.equivMapDomain_apply]
    exact hab _
  · intro j
    simp only [Finsupp.snd_sumFinsuppAddEquivProdFinsupp, Finsupp.domCongr_apply,
      Finsupp.equivMapDomain_apply]
    exact hab _

private lemma splitEquiv_le_iff {n r : ℕ} {a b : Fin (n + r) →₀ ℕ} :
    a ≤ b ↔ xPart a ≤ xPart b ∧ yPart a ≤ yPart b := by
  constructor
  · intro h; exact splitEquiv_monotone h
  · rintro ⟨hx, hy⟩ k
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
    cases s with
    | inl i =>
      have := hx i
      simpa [xPart, splitEquiv] using this
    | inr j =>
      have := hy j
      simpa [yPart, splitEquiv] using this

private lemma xPart_add {n r : ℕ} (a b : Fin (n + r) →₀ ℕ) :
    xPart (a + b) = xPart a + xPart b := by
  simp [xPart, map_add]

private lemma yPart_add {n r : ℕ} (a b : Fin (n + r) →₀ ℕ) :
    yPart (a + b) = yPart a + yPart b := by
  simp [yPart, map_add]

private lemma xPart_le_xPart {n r : ℕ} {a b : Fin (n + r) →₀ ℕ} (h : a ≤ b) :
    xPart a ≤ xPart b :=
  (splitEquiv_monotone h).1

private lemma yPart_le_yPart {n r : ℕ} {a b : Fin (n + r) →₀ ℕ} (h : a ≤ b) :
    yPart a ≤ yPart b :=
  (splitEquiv_monotone h).2

private lemma splitEquiv_single_yVar {n r : ℕ} (i : Fin r) :
    splitEquiv n r (Finsupp.single (yVar i) 1) = (0, Finsupp.single i 1) := by
  ext k
  · simp only [splitEquiv, AddEquiv.trans_apply, Finsupp.fst_sumFinsuppAddEquivProdFinsupp,
      Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, Finsupp.zero_apply]
    rw [Finsupp.single_eq_of_ne]
    intro h
    have := congrArg finSumFinEquiv.symm h
    simp [yVar, finSumFinEquiv] at this
  · simp [splitEquiv, yVar, Finsupp.single_apply]

private lemma xPart_mapDomain_xVar {n r : ℕ} (α : Fin n →₀ ℕ) :
    xPart (Finsupp.mapDomain (xVar (r := r)) α) = α := by
  induction α using Finsupp.induction with
  | zero => simp [xPart]
  | single_add a k α _ _ ih =>
    simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single, xPart_add, ih]
    congr 1
    ext x
    simp [xPart, splitEquiv, xVar, Finsupp.single_apply]

private lemma yPart_mapDomain_xVar {n r : ℕ} (α : Fin n →₀ ℕ) :
    yPart (Finsupp.mapDomain (xVar (r := r)) α) = 0 := by
  induction α using Finsupp.induction with
  | zero => simp [yPart]
  | single_add a k α _ _ ih =>
    simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single, yPart_add, ih, add_zero]
    ext j
    simp only [yPart, splitEquiv, AddEquiv.trans_apply, Finsupp.snd_sumFinsuppAddEquivProdFinsupp,
      Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, Finsupp.zero_apply]
    rw [Finsupp.single_eq_of_ne]
    intro h
    have := congrArg finSumFinEquiv.symm h
    simp [xVar, finSumFinEquiv] at this

private lemma splitEquiv_symm_zero_eq {n r : ℕ} (α : Fin n →₀ ℕ) :
    (splitEquiv n r).symm (α, 0) = Finsupp.mapDomain xVar α := by
  apply (splitEquiv n r).injective
  rw [AddEquiv.apply_symm_apply]
  apply Prod.ext
  · exact (xPart_mapDomain_xVar α).symm
  · exact (yPart_mapDomain_xVar α).symm

private lemma eq_splitEquiv_symm {n r : ℕ} (γ : Fin (n + r) →₀ ℕ) :
    γ = (splitEquiv n r).symm (xPart γ, yPart γ) :=
  ((splitEquiv n r).symm_apply_apply γ).symm

private lemma degree_splitEquiv_symm {n r : ℕ} (α : Fin n →₀ ℕ) (β : Fin r →₀ ℕ) :
    ((splitEquiv n r).symm (α, β)).degree = α.degree + β.degree := by
  let γ := (splitEquiv n r).symm (α, β)
  have hγx : ∀ a : Fin n, γ (finSumFinEquiv (Sum.inl a)) = α a := by
    intro a
    have := congrArg (fun f : Fin n →₀ ℕ => f a)
      (congrArg Prod.fst ((splitEquiv n r).apply_symm_apply (α, β)))
    simpa [γ, splitEquiv] using this
  have hγy : ∀ b : Fin r, γ (finSumFinEquiv (Sum.inr b)) = β b := by
    intro b
    have := congrArg (fun f : Fin r →₀ ℕ => f b)
      (congrArg Prod.snd ((splitEquiv n r).apply_symm_apply (α, β)))
    simpa [γ, splitEquiv] using this
  have hdeg : ∀ {τ : Type} [Fintype τ] (f : τ →₀ ℕ), f.degree = ∑ x : τ, f x := fun f => by
    rw [Finsupp.degree_apply]
    exact Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => Finsupp.notMem_support_iff.mp hx)
  have h1 : γ.degree = ∑ x : Fin (n + r), γ x := hdeg γ
  have h2 : α.degree = ∑ x : Fin n, α x := hdeg α
  have h3 : β.degree = ∑ x : Fin r, β x := hdeg β
  change γ.degree = α.degree + β.degree
  rw [h1, h2, h3, Fintype.sum_equiv finSumFinEquiv.symm _
    (fun s => γ (finSumFinEquiv s)) (fun k => by simp), Fintype.sum_sum_type]
  congr 1
  · exact Fintype.sum_congr _ _ hγx
  · exact Fintype.sum_congr _ _ hγy

private lemma degree_eq_add_parts {n r : ℕ} (γ : Fin (n + r) →₀ ℕ) :
    γ.degree = (xPart γ).degree + (yPart γ).degree := by
  conv_lhs => rw [eq_splitEquiv_symm γ]
  exact degree_splitEquiv_symm (xPart γ) (yPart γ)

private lemma eq_single_of_le_single_ne_zero {r : ℕ} {β : Fin r →₀ ℕ} {i : Fin r}
    (hle : β ≤ Finsupp.single i 1) (hne : β ≠ 0) :
    β = Finsupp.single i 1 := by
  have hbi : β i ≠ 0 := by
    intro h0
    apply hne
    ext j
    by_cases hj : j = i
    · subst hj; exact h0
    · have := hle j
      simp [Finsupp.single_apply, hj] at this
      exact this
  have h1 : β i ≤ 1 := by simpa using hle i
  have hbi1 : β i = 1 := by omega
  ext j
  by_cases hj : j = i
  · subst hj; simp [hbi1]
  · have := hle j
    simp [Finsupp.single_apply, hj] at this
    simp [Finsupp.single_apply, hj, this]

private structure ModSyn (N : ℕ) where
  toFinsupp : Fin N →₀ ℕ

private lemma modSyn_injective {N : ℕ} : Function.Injective (ModSyn.toFinsupp (N := N)) := by
  rintro ⟨a⟩ ⟨b⟩ h; cases h; rfl

private noncomputable instance {N : ℕ} : AddCommMonoid (ModSyn N) where
  add := fun x y => ⟨x.toFinsupp + y.toFinsupp⟩
  add_assoc := fun _ _ _ => congrArg ModSyn.mk (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add := fun _ => congrArg ModSyn.mk (zero_add _)
  add_zero := fun _ => congrArg ModSyn.mk (add_zero _)
  nsmul := fun k x => ⟨k • x.toFinsupp⟩
  nsmul_zero := fun _ => congrArg ModSyn.mk (zero_nsmul _)
  nsmul_succ := fun _ _ => congrArg ModSyn.mk (succ_nsmul _ _)
  add_comm := fun _ _ => congrArg ModSyn.mk (add_comm _ _)

private noncomputable def lexMonomialOrder {N : ℕ} {α β : Type*}
    [AddCommMonoid α] [LinearOrder α] [IsOrderedCancelAddMonoid α] [WellFoundedLT α]
    [AddCommMonoid β] [LinearOrder β] [IsOrderedCancelAddMonoid β] [WellFoundedLT β]
    (e : (Fin N →₀ ℕ) ≃+ α × β) (he : Monotone e) :
    MonomialOrder.{0, 0} (Fin N) :=
  letI lo : LinearOrder (ModSyn N) :=
    LinearOrder.lift' (fun x : ModSyn N => toLex (e x.toFinsupp))
      (fun x y h => modSyn_injective (e.injective (toLex.injective h)))
  { syn := ModSyn N
    addCommMonoidSyn := inferInstance
    linearOrderSyn := lo
    isOrderedAddMonoid_syn :=
      { add_le_add_left := by
          intro a b hab c
          change toLex (e (a.toFinsupp + c.toFinsupp)) ≤ toLex (e (b.toFinsupp + c.toFinsupp))
          change toLex (e a.toFinsupp) ≤ toLex (e b.toFinsupp) at hab
          simp only [map_add, Prod.Lex.toLex_le_toLex] at hab ⊢
          rcases hab with h | ⟨h1, h2⟩
          · exact Or.inl (by simpa using add_lt_add_right h (e c.toFinsupp).1)
          · exact Or.inr ⟨by simp [h1], by simpa using add_le_add_right h2 (e c.toFinsupp).2⟩ }
    toSyn :=
      { toFun := fun x => ⟨x⟩
        invFun := fun x => x.toFinsupp
        left_inv := fun _ => rfl
        right_inv := fun ⟨_⟩ => rfl
        map_add' := fun _ _ => rfl }
    toSyn_monotone := by
      intro a b hab
      change toLex (e a) ≤ toLex (e b)
      have h := he hab
      simp only [Prod.Lex.toLex_le_toLex]
      by_cases h1 : (e a).1 = (e b).1
      · exact Or.inr ⟨h1, h.2⟩
      · exact Or.inl (lt_of_le_of_ne h.1 h1)
    wellFoundedLT_syn :=
      ⟨by
        have hwf := InvImage.wf (fun x : ModSyn N => toLex (e x.toFinsupp))
          (wellFounded_lt (α := α ×ₗ β))
        refine Subrelation.wf ?_ hwf
        intro x y hxy
        exact hxy⟩ }

private lemma lexMonomialOrder_le_iff {N : ℕ} {α β : Type*}
    [AddCommMonoid α] [LinearOrder α] [IsOrderedCancelAddMonoid α] [WellFoundedLT α]
    [AddCommMonoid β] [LinearOrder β] [IsOrderedCancelAddMonoid β] [WellFoundedLT β]
    (e : (Fin N →₀ ℕ) ≃+ α × β) (he : Monotone e) (a b : Fin N →₀ ℕ) :
    a ≼[lexMonomialOrder e he] b ↔ toLex (e a) ≤ toLex (e b) :=
  Iff.rfl

private noncomputable def potEquiv (n r : ℕ) (m : MonomialOrder (Fin n)) :
    (Fin (n + r) →₀ ℕ) ≃+ Colex (Fin r →₀ ℕ) × m.syn where
  toFun := fun γ => (toColex (yPart γ), m.toSyn (xPart γ))
  invFun := fun p => (splitEquiv n r).symm (m.toSyn.symm p.2, ofColex p.1)
  left_inv := fun γ => by simp [xPart, yPart]
  right_inv := fun p => Prod.ext (by simp [yPart]) (by simp [xPart])
  map_add' := fun _ _ => Prod.ext (by simp [yPart_add]) (by simp [xPart_add, map_add])

private noncomputable def topEquiv (n r : ℕ) (m : MonomialOrder (Fin n)) :
    (Fin (n + r) →₀ ℕ) ≃+ m.syn × Colex (Fin r →₀ ℕ) where
  toFun := fun γ => (m.toSyn (xPart γ), toColex (yPart γ))
  invFun := fun p => (splitEquiv n r).symm (m.toSyn.symm p.1, ofColex p.2)
  left_inv := fun γ => by simp [xPart, yPart]
  right_inv := fun p => Prod.ext (by simp [xPart]) (by simp [yPart])
  map_add' := fun _ _ => Prod.ext (by simp [xPart_add, map_add]) (by simp [yPart_add])

private noncomputable def modToIdealOrder {n : ℕ} (m : MonomialOrder (Fin n))
    (kind : ModuleOrderKind) (r : ℕ) : MonomialOrder.{0, 0} (Fin (n + r)) :=
  match kind with
  | ModuleOrderKind.pot =>
    lexMonomialOrder (potEquiv n r m)
      (fun a b hab => ⟨Finsupp.toColex_monotone (yPart_le_yPart hab),
        m.toSyn_monotone (xPart_le_xPart hab)⟩)
  | ModuleOrderKind.top =>
    lexMonomialOrder (topEquiv n r m)
      (fun a b hab => ⟨m.toSyn_monotone (xPart_le_xPart hab),
        Finsupp.toColex_monotone (yPart_le_yPart hab)⟩)

private lemma modToIdealOrder_le_single {n r : ℕ} (m : MonomialOrder (Fin n))
    (kind : ModuleOrderKind) (α β : Fin n →₀ ℕ) (i j : Fin r) :
    (splitEquiv n r).symm (α, Finsupp.single i 1) ≼[modToIdealOrder m kind r]
      (splitEquiv n r).symm (β, Finsupp.single j 1) ↔
    modMonomialLe m kind (α, i) (β, j) := by
  cases kind with
  | pot =>
    rw [modToIdealOrder]
    refine (lexMonomialOrder_le_iff _ _ _ _).trans ?_
    simp only [potEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk, xPart, yPart, AddEquiv.apply_symm_apply,
      Prod.Lex.toLex_le_toLex, Finsupp.Colex.single_lt_iff, EmbeddingLike.apply_eq_iff_eq,
      Finsupp.single_left_inj one_ne_zero]
    rw [modMonomialLe, modMonomialLt]
    constructor
    · rintro (h | ⟨rfl, h⟩)
      · exact Or.inl (Or.inl h)
      · rcases eq_or_lt_of_le h with h' | h'
        · exact Or.inr (Prod.ext (m.toSyn.injective h') rfl)
        · exact Or.inl (Or.inr ⟨rfl, h'⟩)
    · rintro ((h | ⟨rfl, h⟩) | h)
      · exact Or.inl h
      · exact Or.inr ⟨rfl, le_of_lt h⟩
      · cases h; exact Or.inr ⟨rfl, le_rfl⟩
  | top =>
    rw [modToIdealOrder]
    refine (lexMonomialOrder_le_iff _ _ _ _).trans ?_
    simp only [topEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk, xPart, yPart, AddEquiv.apply_symm_apply,
      Prod.Lex.toLex_le_toLex, Finsupp.Colex.single_le_iff, EmbeddingLike.apply_eq_iff_eq]
    rw [modMonomialLe, modMonomialLt]
    constructor
    · rintro (h | ⟨rfl, h⟩)
      · exact Or.inl (Or.inl h)
      · rcases eq_or_lt_of_le h with rfl | h'
        · exact Or.inr rfl
        · exact Or.inl (Or.inr ⟨rfl, h'⟩)
    · rintro ((h | ⟨rfl, h⟩) | h)
      · exact Or.inl h
      · exact Or.inr ⟨rfl, le_of_lt h⟩
      · cases h; exact Or.inr ⟨rfl, le_rfl⟩

end IdealOrder

section Part1

private noncomputable def liftX {K : Type*} [CommRing K] {n r : ℕ} :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin (n + r)) K :=
  MvPolynomial.rename xVar

private noncomputable def modToPoly {K : Type*} [CommRing K] {n r : ℕ}
    (v : Fin r → MvPolynomial (Fin n) K) : MvPolynomial (Fin (n + r)) K :=
  ∑ i : Fin r, liftX (v i) * X (yVar i)

private noncomputable def polyToMod {K : Type*} [CommRing K] {n r : ℕ}
    (g : MvPolynomial (Fin (n + r)) K) (i : Fin r) : MvPolynomial (Fin n) K :=
  letI := Classical.decEq K
  ∑ γ ∈ g.support, if yPart γ = Finsupp.single i 1 then monomial (xPart γ) (g.coeff γ) else 0

private lemma coeff_liftX_mul_X_yVar {K : Type*} [CommRing K] {n r : ℕ}
    (p : MvPolynomial (Fin n) K) (i : Fin r) (γ : Fin (n + r) →₀ ℕ) :
    (liftX p * X (yVar i)).coeff γ =
      if yPart γ = Finsupp.single i 1 then p.coeff (xPart γ) else 0 := by
  have hX : (X (yVar i) : MvPolynomial (Fin (n + r)) K) = monomial (Finsupp.single (yVar i) 1) 1 := by
    rw [← pow_one (X (yVar i)), X_pow_eq_monomial]
  rw [mul_comm, hX, coeff_monomial_mul']
  by_cases hle : Finsupp.single (yVar i) 1 ≤ γ
  · rw [if_pos hle, one_mul]
    by_cases hyeq : yPart γ = Finsupp.single i 1
    · rw [if_pos hyeq]
      have hsplit : γ - Finsupp.single (yVar i) 1 = Finsupp.mapDomain xVar (xPart γ) := by
        apply (splitEquiv n r).injective
        rw [← splitEquiv_symm_zero_eq, AddEquiv.apply_symm_apply]
        have hadd : (γ - Finsupp.single (yVar i) 1) + Finsupp.single (yVar i) 1 = γ :=
          tsub_add_cancel_of_le hle
        have hmap := congrArg (splitEquiv n r) hadd
        rw [map_add, splitEquiv_single_yVar] at hmap
        apply Prod.ext
        · have := congrArg Prod.fst hmap; simpa [xPart] using this
        · have h2 := congrArg Prod.snd hmap
          dsimp only [yPart] at hyeq
          simp only [Prod.snd_add] at h2
          rw [hyeq] at h2
          exact add_right_cancel (b := Finsupp.single i 1) (h2.trans (zero_add _).symm)
      rw [hsplit, liftX, coeff_rename_mapDomain _ xVar_injective]
    · rw [if_neg hyeq, liftX]
      apply coeff_rename_eq_zero
      intro α hα
      exfalso
      apply hyeq
      have hadd : (γ - Finsupp.single (yVar i) 1) + Finsupp.single (yVar i) 1 = γ :=
        tsub_add_cancel_of_le hle
      have hy : yPart γ = yPart (Finsupp.mapDomain xVar α + Finsupp.single (yVar i) 1) := by
        rw [hα, hadd]
      rw [yPart_add, yPart_mapDomain_xVar, zero_add] at hy
      rw [hy]
      exact congrArg Prod.snd (splitEquiv_single_yVar i)
  · rw [if_neg hle]
    by_cases hyeq : yPart γ = Finsupp.single i 1
    · exfalso
      apply hle
      rw [splitEquiv_le_iff]
      have h1 := splitEquiv_single_yVar (n := n) i
      change (xPart (Finsupp.single (yVar i) 1), yPart (Finsupp.single (yVar i) 1)) =
        (0, Finsupp.single i 1) at h1
      have hx0 : xPart (Finsupp.single (yVar i) 1) = 0 := congrArg Prod.fst h1
      have hy0 : yPart (Finsupp.single (yVar i) 1) = Finsupp.single i 1 := congrArg Prod.snd h1
      rw [hx0, hy0, hyeq]
      exact ⟨bot_le, le_rfl⟩
    · rw [if_neg hyeq]

private lemma coeff_modToPoly {K : Type*} [CommRing K] {n r : ℕ}
    (v : Fin r → MvPolynomial (Fin n) K) (γ : Fin (n + r) →₀ ℕ) :
    (modToPoly v).coeff γ =
      ∑ i : Fin r, if yPart γ = Finsupp.single i 1 then (v i).coeff (xPart γ) else 0 := by
  simp only [modToPoly, coeff_sum, coeff_liftX_mul_X_yVar]

private lemma coeff_modToPoly_single {K : Type*} [CommRing K] {n r : ℕ}
    (v : Fin r → MvPolynomial (Fin n) K) (α : Fin n →₀ ℕ) (i : Fin r) :
    (modToPoly v).coeff ((splitEquiv n r).symm (α, Finsupp.single i 1)) = (v i).coeff α := by
  rw [coeff_modToPoly]
  have hx : xPart ((splitEquiv n r).symm (α, Finsupp.single i 1)) = α := by
    simp [xPart]
  have hy : yPart ((splitEquiv n r).symm (α, Finsupp.single i 1)) = Finsupp.single i 1 := by
    simp [yPart]
  rw [hx, hy, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [if_neg]
    intro heq
    exact hj (Finsupp.single_left_injective one_ne_zero heq).symm
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma coeff_polyToMod {K : Type*} [CommRing K] {n r : ℕ}
    (g : MvPolynomial (Fin (n + r)) K) (i : Fin r) (α : Fin n →₀ ℕ) :
    (polyToMod g i).coeff α = g.coeff ((splitEquiv n r).symm (α, Finsupp.single i 1)) := by
  classical
  simp only [polyToMod, coeff_sum]
  let γ0 := (splitEquiv n r).symm (α, Finsupp.single i 1)
  have hsum : ∀ γ ∈ g.support,
      (if yPart γ = Finsupp.single i 1 then monomial (xPart γ) (g.coeff γ) else 0).coeff α =
      if γ = γ0 then g.coeff γ0 else 0 := by
    intro γ _
    by_cases hy : yPart γ = Finsupp.single i 1
    · rw [if_pos hy, coeff_monomial]
      by_cases hx : xPart γ = α
      · have hγ : γ = γ0 := by
          apply (splitEquiv n r).injective
          rw [AddEquiv.apply_symm_apply]
          exact Prod.ext hx hy
        rw [if_pos hx, if_pos hγ, hγ]
      · rw [if_neg hx, if_neg]
        intro hγ
        apply hx
        rw [hγ]
        simp [γ0, xPart]
    · rw [if_neg hy, coeff_zero]
      rw [if_neg]
      intro hγ
      apply hy
      rw [hγ]
      simp [γ0, yPart]
  rw [Finset.sum_congr rfl hsum]
  by_cases hmem : γ0 ∈ g.support
  · rw [Finset.sum_eq_single γ0]
    · simp [γ0]
    · intro γ _ hne; simp [hne]
    · intro h; exact absurd hmem h
  · rw [Finset.sum_eq_zero]
    · exact (notMem_support_iff.mp hmem).symm
    · intro γ hγ
      have hne : γ ≠ γ0 := fun h => hmem (h ▸ hγ)
      simp [hne]

private lemma polyToMod_zero {K : Type*} [CommRing K] {n r : ℕ} :
    polyToMod (0 : MvPolynomial (Fin (n + r)) K) = 0 := by
  ext i α; simp [coeff_polyToMod]

private lemma polyToMod_add {K : Type*} [CommRing K] {n r : ℕ}
    (f g : MvPolynomial (Fin (n + r)) K) :
    polyToMod (f + g) = polyToMod f + polyToMod g := by
  ext i α; simp [coeff_polyToMod]

private lemma polyToMod_modToPoly {K : Type*} [CommRing K] {n r : ℕ}
    (v : Fin r → MvPolynomial (Fin n) K) :
    polyToMod (modToPoly v) = v := by
  ext i α
  rw [coeff_polyToMod, coeff_modToPoly_single]

private lemma modToPoly_zero {K : Type*} [CommRing K] {n r : ℕ} :
    modToPoly (0 : Fin r → MvPolynomial (Fin n) K) = 0 := by
  simp [modToPoly]

private lemma modToPoly_add {K : Type*} [CommRing K] {n r : ℕ}
    (v w : Fin r → MvPolynomial (Fin n) K) :
    modToPoly (v + w) = modToPoly v + modToPoly w := by
  simp [modToPoly, Finset.sum_add_distrib, add_mul]

private lemma modToPoly_smul {K : Type*} [CommRing K] {n r : ℕ}
    (p : MvPolynomial (Fin n) K) (v : Fin r → MvPolynomial (Fin n) K) :
    modToPoly (p • v) = liftX p * modToPoly v := by
  simp [modToPoly, Finset.mul_sum, mul_assoc]

private lemma modToPoly_mem_ideal {K : Type*} [Field K] {n r : ℕ}
    (S : Finset (Fin r → MvPolynomial (Fin n) K))
    (I : Ideal (MvPolynomial (Fin (n + r)) K))
    (hS : ∀ v ∈ S, modToPoly v ∈ I)
    {v : Fin r → MvPolynomial (Fin n) K}
    (hv : v ∈ Submodule.span (MvPolynomial (Fin n) K) (↑S : Set _)) :
    modToPoly v ∈ I := by
  let N : Submodule (MvPolynomial (Fin n) K) (Fin r → MvPolynomial (Fin n) K) :=
    { carrier := { w | modToPoly w ∈ I }
      zero_mem' := by simp [modToPoly_zero, I.zero_mem]
      add_mem' := fun ha hb => by simp [modToPoly_add, I.add_mem ha hb]
      smul_mem' := fun p w hw => by simp [modToPoly_smul, I.mul_mem_left _ hw] }
  exact (Submodule.span_le (p := N)).mpr (fun w hw => hS w hw) hv

private lemma one_le_degree_of_ne_zero {r : ℕ} {β : Fin r →₀ ℕ} (h : β ≠ 0) :
    1 ≤ β.degree := by
  obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr h
  have hpos : 1 ≤ β j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
  have hle : β j ≤ β.degree := by
    rw [Finsupp.degree_apply]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj
  exact hpos.trans hle

private def GoodIdeal {K : Type*} [Field K] {n r : ℕ}
    (M : Submodule (MvPolynomial (Fin n) K) (Fin r → MvPolynomial (Fin n) K)) :
    Ideal (MvPolynomial (Fin (n + r)) K) where
  carrier := { f | (∀ γ ∈ f.support, yPart γ ≠ 0) ∧ polyToMod f ∈ M }
  zero_mem' := by simp [polyToMod_zero]
  add_mem' := by
    rintro f g ⟨hf1, hf2⟩ ⟨hg1, hg2⟩
    refine ⟨fun γ hγ => ?_, ?_⟩
    · rcases Finset.mem_union.mp (support_add hγ) with h | h
      · exact hf1 γ h
      · exact hg1 γ h
    · rw [polyToMod_add]
      exact M.add_mem hf2 hg2
  smul_mem' := by
    intro p f ⟨hf1, hf2⟩
    have hmon : ∀ δ : Fin (n + r) →₀ ℕ, ∀ c : K,
        (∀ γ ∈ (monomial δ c * f).support, yPart γ ≠ 0) ∧
        polyToMod (monomial δ c * f) ∈ M := by
      intro δ c
      constructor
      · intro γ hγ
        rw [mem_support_iff, coeff_monomial_mul'] at hγ
        split_ifs at hγ with hle
        · have hfmem : γ - δ ∈ f.support := by
            rw [mem_support_iff]
            intro h0; apply hγ; simp [h0]
          have hadd : δ + (γ - δ) = γ := add_tsub_cancel_of_le hle
          rw [← hadd, yPart_add]
          intro h0
          apply hf1 (γ - δ) hfmem
          exact (add_eq_zero.mp h0).2
        · exact absurd rfl hγ
      · by_cases hyδ : yPart δ = 0
        · have heq : polyToMod (monomial δ c * f) = (monomial (xPart δ) c) • polyToMod f := by
            ext i α
            simp only [coeff_polyToMod, Pi.smul_apply, smul_eq_mul]
            rw [coeff_monomial_mul', coeff_monomial_mul', coeff_polyToMod]
            split_ifs with h1 h2 h2
            · refine congrArg (fun x => c * f.coeff x) ?_
              apply (splitEquiv n r).injective
              have hsub : (splitEquiv n r) ((splitEquiv n r).symm (α, Finsupp.single i 1) - δ) =
                  (α - xPart δ, Finsupp.single i 1) := by
                have hadd : ((splitEquiv n r).symm (α, Finsupp.single i 1) - δ) + δ =
                    (splitEquiv n r).symm (α, Finsupp.single i 1) := tsub_add_cancel_of_le h1
                have hm := congrArg (splitEquiv n r) hadd
                rw [map_add, AddEquiv.apply_symm_apply] at hm
                apply Prod.ext
                · have := congrArg Prod.fst hm
                  ext k
                  have hk := congrArg (fun f : Fin n →₀ ℕ => f k) this
                  simpa [xPart] using Nat.eq_sub_of_add_eq hk
                · have h2 := congrArg Prod.snd hm
                  dsimp only [yPart] at hyδ
                  rw [Prod.snd_add, hyδ, add_zero] at h2
                  exact h2
              rw [hsub, AddEquiv.apply_symm_apply]
            · exfalso; apply h2
              have := xPart_le_xPart h1
              simpa [xPart] using this
            · exfalso; apply h1
              rw [splitEquiv_le_iff]
              exact ⟨by simpa [xPart] using h2, by rw [hyδ]; exact bot_le⟩
            · rfl
          rw [heq]
          exact M.smul_mem _ hf2
        · have hzero : polyToMod (monomial δ c * f) = 0 := by
            ext i α
            rw [coeff_polyToMod, Pi.zero_apply, coeff_zero, coeff_monomial_mul']
            split_ifs with hle
            · by_contra hne
              have hfmem : (splitEquiv n r).symm (α, Finsupp.single i 1) - δ ∈ f.support := by
                rw [mem_support_iff]
                intro h0; apply hne; simp [h0]
              have hyf : yPart ((splitEquiv n r).symm (α, Finsupp.single i 1) - δ) ≠ 0 :=
                hf1 _ hfmem
              have hadd : δ + ((splitEquiv n r).symm (α, Finsupp.single i 1) - δ) =
                  (splitEquiv n r).symm (α, Finsupp.single i 1) := add_tsub_cancel_of_le hle
              have hyadd := congrArg yPart hadd
              rw [yPart_add] at hyadd
              simp only [yPart, AddEquiv.apply_symm_apply] at hyadd
              have hdeg := congrArg Finsupp.degree hyadd
              rw [map_add] at hdeg
              have hd1 : 1 ≤ (yPart δ).degree := one_le_degree_of_ne_zero hyδ
              have hd2 : 1 ≤ (yPart ((splitEquiv n r).symm (α, Finsupp.single i 1) - δ)).degree :=
                one_le_degree_of_ne_zero hyf
              have hdeg2 : (yPart δ).degree +
                  (yPart ((splitEquiv n r).symm (α, Finsupp.single i 1) - δ)).degree = 1 := by
                simpa [yPart, Finsupp.degree_single] using hdeg
              omega
            · rfl
          rw [hzero]
          exact M.zero_mem
    have hp : p = ∑ δ ∈ p.support, monomial δ (p.coeff δ) := p.as_sum
    have hmul : p * f = ∑ δ ∈ p.support, monomial δ (p.coeff δ) * f := by
      conv_lhs => rw [hp]
      rw [Finset.sum_mul]
    change (∀ γ ∈ (p * f).support, yPart γ ≠ 0) ∧ polyToMod (p * f) ∈ M
    rw [hmul]
    constructor
    · intro γ hγ
      have hsup : γ ∈ p.support.biUnion (fun δ => (monomial δ (p.coeff δ) * f).support) :=
        support_sum hγ
      rw [Finset.mem_biUnion] at hsup
      obtain ⟨δ, _, hδ⟩ := hsup
      exact (hmon δ (p.coeff δ)).1 γ hδ
    · have hsum_mod : polyToMod (∑ δ ∈ p.support, monomial δ (p.coeff δ) * f) =
          ∑ δ ∈ p.support, polyToMod (monomial δ (p.coeff δ) * f) := by
        ext i α
        simp [coeff_polyToMod, coeff_sum]
      rw [hsum_mod]
      exact Submodule.sum_mem M (fun δ _ => (hmon δ (p.coeff δ)).2)

private lemma isHomogeneous_modToPoly {K : Type*} [CommRing K] {n r k : ℕ}
    {v : Fin r → MvPolynomial (Fin n) K} (hv : IsHomogeneousVec v k) :
    (modToPoly v).IsHomogeneous (k + 1) := by
  apply IsHomogeneous.sum
  intro i _
  apply IsHomogeneous.mul
  · exact (IsHomogeneous.rename_isHomogeneous_iff xVar_injective).mpr (hv i)
  · exact isHomogeneous_X K (yVar i)

private lemma isHomogeneousVec_polyToMod {K : Type*} [CommRing K] {n r k : ℕ}
    {g : MvPolynomial (Fin (n + r)) K} (hg : g.IsHomogeneous k)
    (h1 : ∃ γ ∈ g.support, (yPart γ).degree = 1) :
    1 ≤ k ∧ IsHomogeneousVec (polyToMod g) (k - 1) := by
  obtain ⟨γ0, hγ0, hdeg0⟩ := h1
  have hk0 : k = γ0.degree := by
    have h0 := (hg (mem_support_iff.mp hγ0)).symm
    change k = Finsupp.weight (fun _ => 1) γ0 at h0
    rwa [← Finsupp.degree_eq_weight_one] at h0
  have hk1 : 1 ≤ k := by
    rw [hk0, degree_eq_add_parts, hdeg0]
    omega
  refine ⟨hk1, fun i => ?_⟩
  intro α hα
  have hmem : (splitEquiv n r).symm (α, Finsupp.single i 1) ∈ g.support := by
    rw [mem_support_iff, ← coeff_polyToMod]
    exact hα
  have hd := hg (mem_support_iff.mp hmem)
  change Finsupp.weight (fun _ => 1) ((splitEquiv n r).symm (α, Finsupp.single i 1)) = k at hd
  rw [← Finsupp.degree_eq_weight_one, degree_splitEquiv_symm, Finsupp.degree_single] at hd
  change Finsupp.weight (fun _ => 1) α = k - 1
  rw [← Finsupp.degree_eq_weight_one]
  omega

private lemma vecTotalDegree_le_of_isHomogeneousVec {K : Type*} [CommRing K] {n r k : ℕ}
    {v : Fin r → MvPolynomial (Fin n) K} (hv : IsHomogeneousVec v k) :
    vecTotalDegree v ≤ k := by
  apply Finset.sup_le
  intro i _
  exact (hv i).totalDegree_le

private theorem part1 :
    ∀ (K : Type) [Field K] (B : ℕ → ℕ → ℕ),
      HasIdealGroebnerDegreeBound K B →
      ∀ (n r d : ℕ) (m : MonomialOrder (Fin n)) (kind : ModuleOrderKind)
        (S : Finset (Fin r → MvPolynomial (Fin n) K)),
        (∀ v ∈ S, ∃ k ≤ d, IsHomogeneousVec v k) →
        ∃ G : Finset (Fin r → MvPolynomial (Fin n) K),
          IsHomogeneousModuleGroebnerBasis m kind
            (Submodule.span (MvPolynomial (Fin n) K) (↑S : Set _))
            G (B (n + r) (max (d + 1) 2) - 1) := by
  classical
  intro K _ B hB n r d m kind S hS
  let M : Submodule (MvPolynomial (Fin n) K) (Fin r → MvPolynomial (Fin n) K) :=
    Submodule.span (MvPolynomial (Fin n) K) (↑S : Set _)
  let S_quad : Finset (MvPolynomial (Fin (n + r)) K) :=
    (Finset.univ.product (Finset.univ : Finset (Fin r))).image
      (fun ij => X (yVar ij.1) * X (yVar ij.2))
  let S_ideal : Finset (MvPolynomial (Fin (n + r)) K) :=
    S.image modToPoly ∪ S_quad
  have hS_ideal : ∀ f ∈ S_ideal, ∃ k ≤ max (d + 1) 2, f.IsHomogeneous k := by
    intro f hf
    rcases Finset.mem_union.mp hf with hf1 | hf2
    · rw [Finset.mem_image] at hf1
      obtain ⟨v, hvS, rfl⟩ := hf1
      obtain ⟨k, hkd, hvk⟩ := hS v hvS
      exact ⟨k + 1, le_trans (Nat.add_le_add_right hkd 1) (le_max_left _ _),
        isHomogeneous_modToPoly hvk⟩
    · rw [Finset.mem_image] at hf2
      obtain ⟨ij, _, rfl⟩ := hf2
      refine ⟨2, le_max_right _ _, ?_⟩
      exact (isHomogeneous_X K (yVar ij.1)).mul (isHomogeneous_X K (yVar ij.2))
  let M_ord := modToIdealOrder m kind r
  obtain ⟨G_ideal, hG_sub_I, _, hG_hom_I, hG_lead_I⟩ :=
    hB (n + r) (max (d + 1) 2) M_ord S_ideal hS_ideal
  let I := Ideal.span (↑S_ideal : Set (MvPolynomial (Fin (n + r)) K))
  have hI_good : I ≤ GoodIdeal M := by
    rw [Ideal.span_le]
    intro f hf
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hf) with hf1 | hf2
    · rw [Finset.mem_image] at hf1
      obtain ⟨v, hvS, rfl⟩ := hf1
      refine ⟨fun γ hγ => ?_, ?_⟩
      · rw [mem_support_iff, coeff_modToPoly] at hγ
        intro hy0
        apply hγ
        apply Finset.sum_eq_zero
        intro i _
        rw [hy0, if_neg]
        intro h0
        have := congrArg (fun f : Fin r →₀ ℕ => f i) h0
        simp at this
      · rw [polyToMod_modToPoly]
        exact Submodule.subset_span hvS
    · rw [Finset.mem_image] at hf2
      obtain ⟨ij, _, rfl⟩ := hf2
      have hmon : (X (yVar ij.1) * X (yVar ij.2) : MvPolynomial (Fin (n + r)) K) =
          monomial (Finsupp.single (yVar ij.1) 1 + Finsupp.single (yVar ij.2) 1) 1 := by
        rw [← pow_one (X (yVar ij.1)), ← pow_one (X (yVar ij.2)),
          X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul]
      refine ⟨fun γ hγ => ?_, ?_⟩
      · rw [hmon, mem_support_iff, coeff_monomial] at hγ
        split_ifs at hγ with heq
        · rw [← heq, yPart_add]
          have h1 := congrArg Prod.snd (splitEquiv_single_yVar (n := n) ij.1)
          change yPart (Finsupp.single (yVar ij.1) 1) = Finsupp.single ij.1 1 at h1
          rw [h1]
          intro h0
          have := congrArg (fun f : Fin r →₀ ℕ => f ij.1) (add_eq_zero.mp h0).1
          simp at this
        · exact absurd rfl hγ
      · have hzero : polyToMod (X (yVar ij.1) * X (yVar ij.2) : MvPolynomial (Fin (n + r)) K) = 0 := by
          ext i α
          rw [coeff_polyToMod, Pi.zero_apply, coeff_zero, hmon, coeff_monomial, if_neg]
          intro heq
          have hy := congrArg yPart heq
          rw [yPart_add] at hy
          have h1 := congrArg Prod.snd (splitEquiv_single_yVar (n := n) ij.1)
          have h2 := congrArg Prod.snd (splitEquiv_single_yVar (n := n) ij.2)
          change yPart (Finsupp.single (yVar ij.1) 1) = Finsupp.single ij.1 1 at h1
          change yPart (Finsupp.single (yVar ij.2) 1) = Finsupp.single ij.2 1 at h2
          rw [h1, h2] at hy
          have hys : yPart ((splitEquiv n r).symm (α, Finsupp.single i 1)) = Finsupp.single i 1 := by
            simp [yPart]
          rw [hys] at hy
          have hdeg := congrArg Finsupp.degree hy
          rw [map_add, Finsupp.degree_single, Finsupp.degree_single, Finsupp.degree_single] at hdeg
          omega
        rw [hzero]
        exact M.zero_mem
  let G_mod : Finset (Fin r → MvPolynomial (Fin n) K) :=
    (G_ideal.filter (fun g => g ≠ 0 ∧ (yPart (M_ord.degree g)).degree = 1)).image polyToMod
  have hG_mod_sub : (↑G_mod : Set (Fin r → MvPolynomial (Fin n) K)) ⊆ (M : Set _) := by
    intro u hu
    rw [Finset.mem_coe, Finset.mem_image] at hu
    obtain ⟨g, hg, rfl⟩ := hu
    have hgI : g ∈ I := hG_sub_I (Finset.mem_coe.mpr (Finset.mem_filter.mp hg).1)
    exact (hI_good hgI).2
  have hG_mod_hom : ∀ u ∈ G_mod,
      (∃ k ≤ B (n + r) (max (d + 1) 2) - 1, IsHomogeneousVec u k) ∧
      vecTotalDegree u ≤ B (n + r) (max (d + 1) 2) - 1 := by
    intro u hu
    rw [Finset.mem_image] at hu
    obtain ⟨g, hg, rfl⟩ := hu
    rw [Finset.mem_filter] at hg
    rcases hg with ⟨hgG, hg0, hdeg1⟩
    obtain ⟨k, hkB, hgk⟩ := hG_hom_I g hgG
    have hmem_deg : M_ord.degree g ∈ g.support := (M_ord.degree_mem_support_iff g).mpr hg0
    obtain ⟨hk1, hhom⟩ := isHomogeneousVec_polyToMod hgk ⟨M_ord.degree g, hmem_deg, hdeg1⟩
    have hkd : k - 1 ≤ B (n + r) (max (d + 1) 2) - 1 := Nat.sub_le_sub_right hkB 1
    exact ⟨⟨k - 1, hkd, hhom⟩, le_trans (vecTotalDegree_le_of_isHomogeneousVec hhom) hkd⟩
  have hG_mod_lead : ∀ v ∈ M, ∀ tv, IsModLeadingMonomial m kind v tv →
      ∃ u ∈ G_mod, ∃ tu, IsModLeadingMonomial m kind u tu ∧ modMonomialDvd tu tv := by
    intro v hv tv htv
    have hvI : modToPoly v ∈ I :=
      modToPoly_mem_ideal S I (fun w hw => Ideal.subset_span (Finset.mem_coe.mpr
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hw)))) hv
    have hv_nz : modToPoly v ≠ 0 := by
      intro h0
      have hcoeff := congrArg (fun f => f.coeff ((splitEquiv n r).symm (tv.1, Finsupp.single tv.2 1))) h0
      rw [coeff_modToPoly_single, coeff_zero] at hcoeff
      have hmem := htv.1
      rw [mem_vecSupport_iff] at hmem
      exact hmem hcoeff
    have hdeg_v : M_ord.degree (modToPoly v) = (splitEquiv n r).symm (tv.1, Finsupp.single tv.2 1) := by
      apply M_ord.toSyn.injective
      apply le_antisymm
      · exact (M_ord.degree_le_iff).mpr (fun δ hδ => by
          rw [mem_support_iff, coeff_modToPoly] at hδ
          have hex : ∃ i, yPart δ = Finsupp.single i 1 ∧ (v i).coeff (xPart δ) ≠ 0 := by
            by_contra hno
            push Not at hno
            apply hδ
            apply Finset.sum_eq_zero
            intro i _
            split_ifs with hy
            · exact hno i hy
            · rfl
          obtain ⟨i, hy, hc⟩ := hex
          have hδ_eq : δ = (splitEquiv n r).symm (xPart δ, Finsupp.single i 1) := by
            conv_lhs => rw [eq_splitEquiv_symm δ, hy]
          rw [hδ_eq, modToIdealOrder_le_single]
          exact htv.2 (xPart δ, i) ((mem_vecSupport_iff v (xPart δ, i)).mpr hc))
      · apply M_ord.le_degree
        rw [mem_support_iff, coeff_modToPoly_single]
        exact (mem_vecSupport_iff v tv).mp htv.1
    obtain ⟨g, hgG, hg0, hdeg_le⟩ := hG_lead_I (modToPoly v) hvI hv_nz
    rw [hdeg_v] at hdeg_le
    have hgI : g ∈ I := hG_sub_I (Finset.mem_coe.mpr hgG)
    have hmem_deg : M_ord.degree g ∈ g.support := (M_ord.degree_mem_support_iff g).mpr hg0
    have hy_ne : yPart (M_ord.degree g) ≠ 0 := (hI_good hgI).1 _ hmem_deg
    have hy_le : yPart (M_ord.degree g) ≤ Finsupp.single tv.2 1 := by
      have := yPart_le_yPart hdeg_le
      simpa [yPart] using this
    have hy_eq : yPart (M_ord.degree g) = Finsupp.single tv.2 1 :=
      eq_single_of_le_single_ne_zero hy_le hy_ne
    have hdeg1 : (yPart (M_ord.degree g)).degree = 1 := by
      rw [hy_eq, Finsupp.degree_single]
    have hu_mem : polyToMod g ∈ G_mod := by
      rw [Finset.mem_image]
      exact ⟨g, Finset.mem_filter.mpr ⟨hgG, hg0, hdeg1⟩, rfl⟩
    let tg : (Fin n →₀ ℕ) × Fin r := (xPart (M_ord.degree g), tv.2)
    have hdeg_g : M_ord.degree g = (splitEquiv n r).symm (tg.1, Finsupp.single tg.2 1) := by
      conv_lhs => rw [eq_splitEquiv_symm (M_ord.degree g), hy_eq]
    refine ⟨polyToMod g, hu_mem, tg, ?_, ?_⟩
    · constructor
      · rw [mem_vecSupport_iff, coeff_polyToMod, ← hdeg_g]
        exact (M_ord.coeff_degree_ne_zero_iff).mpr hg0
      · intro s hs
        rw [mem_vecSupport_iff, coeff_polyToMod] at hs
        have hs_mem : (splitEquiv n r).symm (s.1, Finsupp.single s.2 1) ∈ g.support :=
          mem_support_iff.mpr hs
        have hle := M_ord.le_degree hs_mem
        rw [hdeg_g, modToIdealOrder_le_single] at hle
        exact hle
    · refine ⟨rfl, ?_⟩
      have := xPart_le_xPart hdeg_le
      simpa [tg, xPart] using this
  exact ⟨G_mod, hG_mod_sub, span_eq_of_groebner m kind M G_mod hG_mod_sub hG_mod_lead,
    hG_mod_hom, hG_mod_lead⟩

end Part1

section Part2

private noncomputable def homogVec {K : Type*} [CommRing K] {n r : ℕ}
    (k : ℕ) (v : Fin r → MvPolynomial (Fin n) K) : Fin r → MvPolynomial (Fin n) K :=
  fun i => homogeneousComponent k (v i)

private lemma coeff_homogeneousComponent_mul {K : Type*} [CommRing K] {σ : Type*}
    (p q : MvPolynomial σ K) (k : ℕ) (α : σ →₀ ℕ) :
    (homogeneousComponent k (p * q)).coeff α =
      ∑ j ∈ Finset.range (k + 1),
        (homogeneousComponent j p * homogeneousComponent (k - j) q).coeff α := by
  classical
  rw [coeff_homogeneousComponent]
  simp only [coeff_mul, coeff_homogeneousComponent]
  rw [Finset.sum_comm]
  split_ifs with hα
  · apply Finset.sum_congr rfl
    intro βγ hβγ
    have hdeg : βγ.1.degree + βγ.2.degree = k := by
      have := Finset.mem_antidiagonal.mp hβγ
      rw [← map_add, this, hα]
    have hle : βγ.1.degree ≤ k := by omega
    rw [Finset.sum_eq_single βγ.1.degree]
    · have h2 : βγ.2.degree = k - βγ.1.degree := by omega
      simp [h2]
    · intro j _ hj
      simp [Ne.symm hj]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hmem
  · symm
    apply Finset.sum_eq_zero
    intro βγ hβγ
    apply Finset.sum_eq_zero
    intro j hj
    have hdeg : βγ.1.degree + βγ.2.degree = α.degree := by
      have := Finset.mem_antidiagonal.mp hβγ
      rw [← map_add, this]
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    split_ifs with h1 h2 <;> simp_all

private lemma homogVec_smul {K : Type*} [CommRing K] {n r : ℕ}
    (k : ℕ) (p : MvPolynomial (Fin n) K) (v : Fin r → MvPolynomial (Fin n) K) :
    homogVec k (p • v) =
      ∑ j ∈ Finset.range (k + 1), (homogeneousComponent j p) • homogVec (k - j) v := by
  ext i α
  simp only [homogVec, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, coeff_sum]
  exact coeff_homogeneousComponent_mul p (v i) k α

private lemma homogVec_mem_of_mem {K : Type*} [Field K] {n r : ℕ}
    (S : Finset (Fin r → MvPolynomial (Fin n) K))
    (hS : ∀ v ∈ S, ∃ k, IsHomogeneousVec v k)
    {w : Fin r → MvPolynomial (Fin n) K}
    (hw : w ∈ Submodule.span (MvPolynomial (Fin n) K) (↑S : Set _)) :
    ∀ k : ℕ, homogVec k w ∈ Submodule.span (MvPolynomial (Fin n) K) (↑S : Set _) := by
  let M : Submodule (MvPolynomial (Fin n) K) (Fin r → MvPolynomial (Fin n) K) :=
    Submodule.span (MvPolynomial (Fin n) K) (↑S : Set _)
  let H : Submodule (MvPolynomial (Fin n) K) (Fin r → MvPolynomial (Fin n) K) :=
    { carrier := { u | ∀ k : ℕ, homogVec k u ∈ M }
      zero_mem' := fun k => by
        have h0 : homogVec k (0 : Fin r → MvPolynomial (Fin n) K) = 0 := by
          ext i α; simp [homogVec]
        rw [h0]; exact M.zero_mem
      add_mem' := fun {a b} ha hb k => by
        have hadd : homogVec k (a + b) = homogVec k a + homogVec k b := by
          ext i α; simp [homogVec]
        rw [hadd]; exact M.add_mem (ha k) (hb k)
      smul_mem' := fun p u hu k => by
        rw [homogVec_smul]
        exact Submodule.sum_mem M (fun j _ => M.smul_mem _ (hu (k - j))) }
  have hle : M ≤ H := by
    rw [Submodule.span_le]
    intro v hvS k
    obtain ⟨kv, hvk⟩ := hS v hvS
    by_cases hkv : k = kv
    · have heq : homogVec k v = v := by
        ext i α
        simp [homogVec, homogeneousComponent_eq_self (hvk i), hkv]
      rw [heq]; exact Submodule.subset_span hvS
    · have heq : homogVec k v = 0 := by
        ext i α
        simp [homogVec, homogeneousComponent_of_mem (hvk i), hkv]
      rw [heq]; exact M.zero_mem
  exact hle hw

private lemma fin1_eq_single (α : Fin 1 →₀ ℕ) : α = Finsupp.single 0 (α 0) :=
  Finsupp.ext fun i => by fin_cases i; simp

private lemma fin1_degree_eq (α : Fin 1 →₀ ℕ) : α.degree = α 0 := by
  conv_lhs => rw [fin1_eq_single α]
  simp

private lemma X0_pow_eq_monomial {K : Type*} [CommRing K] (k : ℕ) :
    ((X (0 : Fin 1) : MvPolynomial (Fin 1) K) ^ k) = monomial (Finsupp.single 0 k) 1 :=
  X_pow_eq_monomial

private lemma fin1_homogeneousComponent_eq {K : Type*} [CommRing K]
    (p : MvPolynomial (Fin 1) K) (j : ℕ) :
    homogeneousComponent j p = C (p.coeff (Finsupp.single 0 j)) * (X (0 : Fin 1) ^ j) := by
  ext α
  rw [coeff_homogeneousComponent, X0_pow_eq_monomial, mul_comm, coeff_monomial_mul',
    fin1_degree_eq α]
  by_cases h : α 0 = j
  · have hα : α = Finsupp.single 0 j := by rw [fin1_eq_single α, h]
    rw [if_pos h, if_pos (le_of_eq hα.symm), hα]
    simp [coeff_C]
  · rw [if_neg h]
    split_ifs with hle
    · have hne : α - Finsupp.single 0 j ≠ 0 := by
        intro heq
        have := congrArg (fun f : Fin 1 →₀ ℕ => f 0) heq
        simp at this
        have hle0 : j ≤ α 0 := by simpa using hle 0
        omega
      simp [coeff_C, hne.symm]
    · rfl

private lemma homogVec_smul_of_isHomogeneousVec {K : Type*} [CommRing K] {n r m kv : ℕ}
    (p : MvPolynomial (Fin n) K) {v : Fin r → MvPolynomial (Fin n) K}
    (hv : IsHomogeneousVec v kv) (hk : kv ≤ m) :
    homogVec m (p • v) = (homogeneousComponent (m - kv) p) • v := by
  rw [homogVec_smul]
  have hterm : ∀ j ∈ Finset.range (m + 1),
      (homogeneousComponent j p) • homogVec (m - j) v =
        if j = m - kv then (homogeneousComponent (m - kv) p) • v else 0 := by
    intro j hj
    have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    split_ifs with heq
    · subst heq
      have hsub : m - (m - kv) = kv := Nat.sub_sub_self hk
      rw [hsub]
      congr 1
      ext i α
      simp [homogVec, homogeneousComponent_eq_self (hv i)]
    · have hneq : m - j ≠ kv := by omega
      have hv0 : homogVec (m - j) v = 0 := by
        ext i α
        simp [homogVec, homogeneousComponent_of_mem (hv i), hneq]
      rw [hv0, smul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  rw [if_pos (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le m kv)))]

private lemma homogVec_shift_down {K : Type*} [Field K] {r d m : ℕ}
    (S : Finset (Fin r → MvPolynomial (Fin 1) K))
    (hS : ∀ v ∈ S, ∃ k ≤ d, IsHomogeneousVec v k)
    {u : Fin r → MvPolynomial (Fin 1) K}
    (huM : u ∈ Submodule.span (MvPolynomial (Fin 1) K) (↑S : Set _))
    (hum : IsHomogeneousVec u m) (hdm : d ≤ m) :
    ∃ u' ∈ Submodule.span (MvPolynomial (Fin 1) K) (↑S : Set _),
      IsHomogeneousVec u' d ∧ u = ((X (0 : Fin 1) : MvPolynomial (Fin 1) K) ^ (m - d)) • u' := by
  classical
  obtain ⟨c, hc_eq⟩ := Submodule.mem_span_finset'.mp huM
  let kv : S → ℕ := fun a => Classical.choose (hS a.1 a.2)
  have hkv_le : ∀ a : S, kv a ≤ d := fun a => (Classical.choose_spec (hS a.1 a.2)).1
  have hkv_hom : ∀ a : S, IsHomogeneousVec a.1 (kv a) :=
    fun a => (Classical.choose_spec (hS a.1 a.2)).2
  let u' : Fin r → MvPolynomial (Fin 1) K :=
    ∑ a : S, (C ((c a).coeff (Finsupp.single 0 (m - kv a))) * X (0 : Fin 1) ^ (d - kv a)) • a.1
  refine ⟨u', ?_, ?_, ?_⟩
  · exact Submodule.sum_mem _ (fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span a.2))
  · intro i
    simp only [u', Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply IsHomogeneous.sum
    intro a _
    have hmul := (isHomogeneous_C_mul_X_pow ((c a).coeff (Finsupp.single 0 (m - kv a)))
      (0 : Fin 1) (d - kv a)).mul (hkv_hom a i)
    rwa [Nat.sub_add_cancel (hkv_le a)] at hmul
  · have hu_comp : homogVec m u = u := by
      ext i α
      simp [homogVec, homogeneousComponent_eq_self (hum i)]
    have hsum_comp : homogVec m (∑ a : S, c a • a.1) =
        ∑ a : S, homogVec m (c a • a.1) := by
      ext i α
      simp [homogVec, Finset.sum_apply, coeff_sum]
    rw [← hu_comp, ← hc_eq, hsum_comp]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro a _
    have hka : kv a ≤ m := (hkv_le a).trans hdm
    rw [homogVec_smul_of_isHomogeneousVec (c a) (hkv_hom a) hka]
    rw [fin1_homogeneousComponent_eq]
    have hexp : m - kv a = (m - d) + (d - kv a) := by have := hkv_le a; omega
    rw [hexp, pow_add, smul_smul, mul_left_comm]

private def HasPivot {K : Type*} [Field K] {r : ℕ}
    (M : Submodule (MvPolynomial (Fin 1) K) (Fin r → MvPolynomial (Fin 1) K))
    (i : Fin r) (k : ℕ) : Prop :=
  ∃ u ∈ M, IsHomogeneousVec u k ∧ u i ≠ 0 ∧ ∀ j : Fin r, i < j → u j = 0

private lemma isModLeadingMonomial_fin1_homog {K : Type*} [Field K] {r k : ℕ}
    (m : MonomialOrder (Fin 1)) (kind : ModuleOrderKind)
    {u : Fin r → MvPolynomial (Fin 1) K} {i : Fin r}
    (hk : IsHomogeneousVec u k) (hi : u i ≠ 0) (hzero : ∀ j : Fin r, i < j → u j = 0) :
    IsModLeadingMonomial m kind u (Finsupp.single 0 k, i) := by
  constructor
  · rw [mem_vecSupport_iff]
    intro h0
    apply hi
    ext α
    rw [coeff_zero]
    by_cases hα : α = Finsupp.single 0 k
    · subst hα; exact h0
    · apply (hk i).coeff_eq_zero
      rw [fin1_degree_eq α]
      intro hd
      apply hα
      rw [fin1_eq_single α, hd]
  · intro s hs
    rw [mem_vecSupport_iff] at hs
    have hsj_le : s.2 ≤ i := by
      by_contra hlt
      rw [not_le] at hlt
      exact hs (by simp [hzero s.2 hlt])
    have hs1_eq : s.1 = Finsupp.single 0 k := by
      by_contra hne
      apply hs
      apply (hk s.2).coeff_eq_zero
      rw [fin1_degree_eq s.1]
      intro hd
      apply hne
      rw [fin1_eq_single s.1, hd]
    have hs_eq : s = (Finsupp.single 0 k, s.2) := Prod.ext hs1_eq rfl
    rw [hs_eq]
    cases kind with
    | pot =>
      rw [modMonomialLe, modMonomialLt]
      rcases eq_or_lt_of_le hsj_le with h | h
      · exact Or.inr (Prod.ext rfl h)
      · exact Or.inl (Or.inl h)
    | top =>
      rw [modMonomialLe, modMonomialLt]
      rcases eq_or_lt_of_le hsj_le with h | h
      · exact Or.inr (Prod.ext rfl h)
      · exact Or.inl (Or.inr ⟨rfl, h⟩)

private theorem part2 :
    ∀ (K : Type) [Field K] (r d : ℕ) (m : MonomialOrder (Fin 1)) (kind : ModuleOrderKind)
      (S : Finset (Fin r → MvPolynomial (Fin 1) K)),
      (∀ v ∈ S, ∃ k ≤ d, IsHomogeneousVec v k) →
      ∃ G : Finset (Fin r → MvPolynomial (Fin 1) K),
        G.card ≤ r ∧
        IsHomogeneousModuleGroebnerBasis m kind
          (Submodule.span (MvPolynomial (Fin 1) K) (↑S : Set _)) G d := by
  classical
  intro K _ r d m kind S hS
  let M : Submodule (MvPolynomial (Fin 1) K) (Fin r → MvPolynomial (Fin 1) K) :=
    Submodule.span (MvPolynomial (Fin 1) K) (↑S : Set _)
  let P : Finset (Fin r) := Finset.univ.filter (fun i => ∃ k ≤ d, HasPivot M i k)
  let kPick : Fin r → ℕ := fun i =>
    if h : ∃ k ≤ d, HasPivot M i k then Nat.find h else 0
  let gPick : Fin r → (Fin r → MvPolynomial (Fin 1) K) := fun i =>
    if h : ∃ k ≤ d, HasPivot M i k then Classical.choose (Nat.find_spec h).2 else 0
  have hkPick_le : ∀ i ∈ P, kPick i ≤ d := by
    intro i hi
    have h : ∃ k ≤ d, HasPivot M i k := (Finset.mem_filter.mp hi).2
    simp only [kPick, dif_pos h]
    exact (Nat.find_spec h).1
  have hgPick_spec : ∀ i ∈ P,
      gPick i ∈ M ∧ IsHomogeneousVec (gPick i) (kPick i) ∧
      gPick i i ≠ 0 ∧ ∀ j : Fin r, i < j → gPick i j = 0 := by
    intro i hi
    have h : ∃ k ≤ d, HasPivot M i k := (Finset.mem_filter.mp hi).2
    simp only [kPick, gPick, dif_pos h]
    exact Classical.choose_spec (Nat.find_spec h).2
  let G : Finset (Fin r → MvPolynomial (Fin 1) K) := P.image gPick
  have hG_card : G.card ≤ r := by
    calc G.card ≤ P.card := Finset.card_image_le
      _ ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_filter_le _ _
      _ = r := Finset.card_fin r
  have hG_sub : (↑G : Set (Fin r → MvPolynomial (Fin 1) K)) ⊆ (M : Set _) := by
    intro g hg
    rw [Finset.mem_coe, Finset.mem_image] at hg
    obtain ⟨i, hiP, rfl⟩ := hg
    exact (hgPick_spec i hiP).1
  have hG_hom : ∀ g ∈ G, (∃ k ≤ d, IsHomogeneousVec g k) ∧ vecTotalDegree g ≤ d := by
    intro g hg
    rw [Finset.mem_image] at hg
    obtain ⟨i, hiP, rfl⟩ := hg
    have hki := hkPick_le i hiP
    have hgi := (hgPick_spec i hiP).2.1
    exact ⟨⟨kPick i, hki, hgi⟩, le_trans (vecTotalDegree_le_of_isHomogeneousVec hgi) hki⟩
  have hG_lead : ∀ v ∈ M, ∀ tv, IsModLeadingMonomial m kind v tv →
      ∃ g ∈ G, ∃ tg, IsModLeadingMonomial m kind g tg ∧ modMonomialDvd tg tv := by
    intro v hv tv htv
    let u := homogVec (tv.1 0) v
    have huM : u ∈ M :=
      homogVec_mem_of_mem S (fun w hw => let ⟨k, _, h⟩ := hS w hw; ⟨k, h⟩) hv (tv.1 0)
    have huhom : IsHomogeneousVec u (tv.1 0) :=
      fun j => homogeneousComponent_isHomogeneous (tv.1 0) (v j)
    have hui_ne : u tv.2 ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : MvPolynomial (Fin 1) K => p.coeff tv.1) h0
      simp only [u, homogVec, coeff_homogeneousComponent, fin1_degree_eq tv.1, if_true,
        coeff_zero] at hc
      exact (mem_vecSupport_iff v tv).mp htv.1 hc
    have hu_zero : ∀ j : Fin r, tv.2 < j → u j = 0 := by
      intro j hj
      ext α
      rw [coeff_zero]
      simp only [u, homogVec, coeff_homogeneousComponent, fin1_degree_eq α]
      split_ifs with hα
      · have hα_eq : α = tv.1 := by rw [fin1_eq_single α, hα, ← fin1_eq_single tv.1]
        by_contra hne
        have hmem : (tv.1, j) ∈ vecSupport v := by
          rw [mem_vecSupport_iff, ← hα_eq]
          exact hne
        have hle := htv.2 (tv.1, j) hmem
        cases kind with
        | pot =>
          rcases hle with (h | h)
          · rcases h with hlt | ⟨h1, _⟩
            · exact absurd hj (not_lt_of_gt hlt)
            · exact absurd hj (not_lt_of_ge (le_of_eq h1))
          · exact absurd hj (not_lt_of_ge (le_of_eq (congrArg Prod.snd h)))
        | top =>
          rcases hle with (h | h)
          · rcases h with hlt | ⟨_, h2⟩
            · exact absurd hlt (lt_irrefl _)
            · exact absurd hj (not_lt_of_gt h2)
          · exact absurd hj (not_lt_of_ge (le_of_eq (congrArg Prod.snd h)))
      · rfl
    have hpiv : HasPivot M tv.2 (tv.1 0) := ⟨u, huM, huhom, hui_ne, hu_zero⟩
    have hex_d : ∃ k ≤ d, HasPivot M tv.2 k := by
      by_cases hle : tv.1 0 ≤ d
      · exact ⟨tv.1 0, hle, hpiv⟩
      · rw [not_le] at hle
        obtain ⟨u', hu'M, hu'd, hu_eq⟩ := homogVec_shift_down S hS huM huhom (le_of_lt hle)
        refine ⟨d, le_rfl, u', hu'M, hu'd, ?_, ?_⟩
        · intro h0
          apply hui_ne
          rw [hu_eq, Pi.smul_apply, h0, smul_zero]
        · intro j hj
          have h0 := hu_zero j hj
          rw [hu_eq, Pi.smul_apply, smul_eq_mul] at h0
          have hpow : (X (0 : Fin 1) : MvPolynomial (Fin 1) K) ^ (tv.1 0 - d) ≠ 0 := by
            rw [X0_pow_eq_monomial]
            simp
          exact (mul_eq_zero.mp h0).resolve_left hpow
    have hiP : tv.2 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex_d⟩
    have hki_le : kPick tv.2 ≤ tv.1 0 := by
      by_cases hle : tv.1 0 ≤ d
      · simp only [kPick, dif_pos hex_d]
        exact Nat.find_min' hex_d ⟨hle, hpiv⟩
      · exact (hkPick_le tv.2 hiP).trans (le_of_not_ge hle)
    refine ⟨gPick tv.2, Finset.mem_image_of_mem _ hiP, (Finsupp.single 0 (kPick tv.2), tv.2), ?_, ?_⟩
    · have hspec := hgPick_spec tv.2 hiP
      exact isModLeadingMonomial_fin1_homog m kind hspec.2.1 hspec.2.2.1 hspec.2.2.2
    · refine ⟨rfl, ?_⟩
      intro z
      fin_cases z
      simpa using hki_le
  exact ⟨G, hG_card, hG_sub, span_eq_of_groebner m kind M G hG_sub hG_lead, hG_hom, hG_lead⟩

end Part2

end OMA.P_mo_168638

theorem OMA.solution : type_of% @OMA.S_mo_168638.main :=
  ⟨OMA.P_mo_168638.part1, OMA.P_mo_168638.part2⟩
