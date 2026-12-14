import OMAStatements.S_mo_291405

open OMA.S_mo_291405

namespace OMA.P_mo_291405

lemma flip_comm {n : ℕ} (g : SignedPerm n) (x : Atom n) :
    g.val (flip n x) = flip n (g.val x) := by
  have hc := Subgroup.mem_centralizer_iff.mp g.prop (flip n) (Set.mem_singleton _)
  have h := congrArg (fun p : Equiv.Perm (Atom n) => p x) hc
  simp only [Equiv.Perm.mul_apply] at h
  exact h.symm

lemma g_true {n : ℕ} (g : SignedPerm n) (i : Fin n) :
    g.val (i, true) = ((g.val (i, false)).1, !(g.val (i, false)).2) :=
  flip_comm g (i, false)

lemma g_apply {n : ℕ} (g : SignedPerm n) (i : Fin n) (c : Bool) :
    g.val (i, c) = ((g.val (i, false)).1, xor (g.val (i, false)).2 c) := by
  cases c
  · simp
  · rw [g_true]; simp

lemma ref_inv {n k : ℕ} (row : Fin n → Fin k) (signed : Fin k → Bool) (g : SignedPerm n) :
    IsTabloid row signed (g • reference row signed) := by
  have hs : ∀ x, g.val.symm x = (g⁻¹).val x := fun x => rfl
  have key : ∀ i c, (g • reference row signed) (i, c) =
      (row ((g⁻¹).val (i, false)).1,
        if signed (row ((g⁻¹).val (i, false)).1) then xor ((g⁻¹).val (i, false)).2 c else false) := by
    intro i c
    show reference row signed (g.val.symm (i, c)) = _
    rw [hs, g_apply]
    rfl
  set σ : Fin n → Fin n := fun i => ((g⁻¹).val (i, false)).1 with hσdef
  have hinj : Function.Injective σ := by
    intro i i' h
    have h2 := g_apply g⁻¹ i (xor ((g⁻¹).val (i, false)).2 ((g⁻¹).val (i', false)).2)
    have h3 : (g⁻¹).val (i, xor ((g⁻¹).val (i, false)).2 ((g⁻¹).val (i', false)).2) =
        (g⁻¹).val (i', false) := by
      rw [h2]
      apply Prod.ext
      · exact h
      · simp
    have := (g⁻¹).val.injective h3
    exact (Prod.ext_iff.mp this).1
  have hbij : Function.Bijective σ := Finite.injective_iff_bijective.mp hinj
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rw [key i false, key i true]
    refine ⟨rfl, ?_⟩
    cases hsg : signed (row ((g⁻¹).val (i, false)).1) <;> simp [hsg]
  · have e1 : ∀ i, ((g • reference row signed) (i, false)).1 = row (σ i) := by
      intro i; rw [key i false]
    simp only [e1]
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr ((Equiv.ofBijective σ hbij).subtypeEquiv (fun i => Iff.rfl))

lemma tab_in_orbit {n k : ℕ} (row : Fin n → Fin k) (signed : Fin k → Bool)
    (t : Labels n k) (ht : IsTabloid row signed t) :
    ∃ g : SignedPerm n, g • reference row signed = t := by
  obtain ⟨h1, h2⟩ := ht
  set f : Fin n → Fin k := fun i => (t (i, false)).1 with hfdef
  have hF : ∀ j, Fintype.card {x // f x = j} = Fintype.card {x // row x = j} := by
    intro j
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact h2 j
  let F : ∀ j, {x // f x = j} ≃ {x // row x = j} := fun j => Fintype.equivOfCardEq (hF j)
  let σ : Fin n ≃ Fin n := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight F).trans (Equiv.sigmaFiberEquiv row))
  have hσ : ∀ i, row (σ i) = f i := fun i => (F (f i) ⟨i, rfl⟩).2
  let s : Fin n → Bool := fun i => (t (i, false)).2
  let h : Equiv.Perm (Atom n) :=
    { toFun := fun x => (σ x.1, xor (s x.1) x.2)
      invFun := fun y => (σ.symm y.1, xor (s (σ.symm y.1)) y.2)
      left_inv := by intro x; simp
      right_inv := by intro y; simp }
  have hmem : h ∈ Subgroup.centralizer ({flip n} : Set (Equiv.Perm (Atom n))) := by
    rw [Subgroup.mem_centralizer_iff]
    intro p hp
    rw [Set.mem_singleton_iff] at hp
    subst hp
    ext x
    · rfl
    · show (!(xor (s x.1) x.2)) = xor (s x.1) (!x.2)
      simp
  refine ⟨(⟨h, hmem⟩ : SignedPerm n)⁻¹, ?_⟩
  funext x
  obtain ⟨i, c⟩ := x
  show reference row signed (σ i, xor (s i) c) = t (i, c)
  obtain ⟨hi1, hi2⟩ := h1 i
  simp only [reference]
  rw [hσ]
  cases c
  · apply Prod.ext
    · rfl
    · cases hsg : signed (f i)
      · simp only [hfdef] at hsg
        rw [hsg] at hi2
        simp [hi2.1]
      · simp [s]
  · apply Prod.ext
    · exact hi1
    · cases hsg : signed (f i)
      · simp only [hfdef] at hsg
        rw [hsg] at hi2
        simp [hi2.2]
      · simp only [hfdef] at hsg
        rw [hsg] at hi2
        simp only [if_pos rfl] at hi2
        rw [hi2]
        simp [s]

end OMA.P_mo_291405

theorem OMA.solution : type_of% @OMA.S_mo_291405.main := by
  intro n k row signed H
  refine ⟨fun g => ?_, ?_⟩
  · show g ∈ MulAction.stabilizer (SignedPerm n) (reference row signed) ↔ _
    rw [MulAction.mem_stabilizer_iff]
    constructor
    · intro hg i
      have h1 := congrFun hg (g.val (i, false))
      change reference row signed (g.val.symm (g.val (i, false))) = _ at h1
      rw [Equiv.symm_apply_apply] at h1
      obtain ⟨ha, hb⟩ := Prod.ext_iff.mp h1
      simp only [reference] at ha hb
      refine ⟨ha.symm, fun hs => ?_⟩
      rw [← ha, hs] at hb
      simpa using hb.symm
    · intro hg
      suffices hy : ∀ y, reference row signed y = reference row signed (g.val y) by
        funext x
        show reference row signed (g.val.symm x) = _
        have := hy (g.val.symm x)
        rw [Equiv.apply_symm_apply] at this
        exact this
      intro y
      obtain ⟨i, c⟩ := y
      obtain ⟨h1, h2⟩ := hg i
      rw [OMA.P_mo_291405.g_apply g i c]
      revert h1 h2
      generalize g.val (i, false) = p
      obtain ⟨j, b⟩ := p
      intro h1 h2
      simp only at h1 h2
      simp only [reference]
      rw [h1]
      cases hsg : signed (row i)
      · simp
      · simp [h2 hsg]
  · have horb : ∀ t, t ∈ MulAction.orbit (SignedPerm n) (reference row signed) ↔
        IsTabloid row signed t := by
      intro t
      rw [MulAction.mem_orbit_iff]
      constructor
      · rintro ⟨g, rfl⟩
        exact OMA.P_mo_291405.ref_inv row signed g
      · exact OMA.P_mo_291405.tab_in_orbit row signed t
    refine ⟨(MulAction.orbitEquivQuotientStabilizer (SignedPerm n)
      (reference row signed)).symm.trans (Equiv.subtypeEquivRight horb), ?_⟩
    intro g q
    induction q using QuotientGroup.induction_on with
    | H g' =>
      rw [MulAction.Quotient.smul_coe]
      simp only [Equiv.trans_apply, Equiv.subtypeEquivRight_apply_coe]
      exact mul_smul g g' (reference row signed)
