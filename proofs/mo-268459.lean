import OMAStatements.S_mo_268459

open OMA.S_mo_268459

namespace OMA.P_mo_268459

private def submoduleMapEquiv {R : Type} [Ring R]
    {V W : Type} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (e : V ≃ₗ[R] W) (N : Submodule R V) : N ≃ₗ[R] N.map e.toLinearMap where
  toFun x := ⟨e x.1, ⟨x.1, x.2, rfl⟩⟩
  invFun y := ⟨e.symm y.1, by
    rcases y.2 with ⟨x, hx, hxy⟩
    simpa [← hxy] using hx⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_add' x y := Subtype.ext (e.map_add x.1 y.1)
  map_smul' r x := Subtype.ext (e.map_smul r x.1)

private lemma hasStdFilt_of_equiv {R : Type} [Ring R] {ι : Type}
    (M : ι → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] :
    ∀ (L : List ι) {V W : Type} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W],
      (V ≃ₗ[R] W) → HasStdFilt R M L V → HasStdFilt R M L W
  | [], _, _, _, _, _, _, e, hV =>
      ⟨fun x y => e.symm.injective (@Subsingleton.elim _ hV (e.symm x) (e.symm y))⟩
  | _ :: rest, _, _, _, _, _, _, e, hV => by
      rcases hV with ⟨N, ⟨eN⟩, hrest⟩
      refine ⟨N.map e.toLinearMap, ⟨(submoduleMapEquiv e N).symm.trans eN⟩, ?_⟩
      exact hasStdFilt_of_equiv M rest (Submodule.Quotient.equiv N (N.map e.toLinearMap) e rfl) hrest

private def comapSubtypeEquiv {R : Type} [Ring R]
    {V : Type} [AddCommGroup V] [Module R V]
    {N₁ N₂ : Submodule R V} (hle : N₁ ≤ N₂) :
    (N₁.comap N₂.subtype) ≃ₗ[R] N₁ where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, hle y.2⟩, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def mapSubtypeEquiv {R : Type} [Ring R]
    {V : Type} [AddCommGroup V] [Module R V]
    (N₂ : Submodule R V) (B : Submodule R N₂) :
    B ≃ₗ[R] B.map N₂.subtype :=
  LinearEquiv.ofBijective
    { toFun := fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    ⟨by
      intro x y h
      have h1 : x.1.1 = y.1.1 := congrArg (fun z : B.map N₂.subtype => z.1) h
      exact Subtype.ext (Subtype.ext h1),
     by
      rintro ⟨v, ⟨x, hx, rfl⟩⟩
      exact ⟨⟨x, hx⟩, rfl⟩⟩

private noncomputable def thirdIso {R : Type} [Ring R]
    {V : Type} [AddCommGroup V] [Module R V]
    {N₁ N₂ : Submodule R V} (hle : N₁ ≤ N₂) :
    ((V ⧸ N₁) ⧸ (N₂.map N₁.mkQ)) ≃ₗ[R] (V ⧸ N₂) :=
  let g : (V ⧸ N₁) →ₗ[R] (V ⧸ N₂) :=
    Submodule.liftQ N₁ N₂.mkQ (by
      intro x hx
      simp only [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hle hx)
  let f : ((V ⧸ N₁) ⧸ (N₂.map N₁.mkQ)) →ₗ[R] (V ⧸ N₂) :=
    Submodule.liftQ (N₂.map N₁.mkQ) g (by
      rintro _ ⟨x, hx, rfl⟩
      simp only [LinearMap.mem_ker, g, Submodule.liftQ_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact hx)
  LinearEquiv.ofBijective f
    ⟨by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro q hq
      rcases Submodule.mkQ_surjective (N₂.map N₁.mkQ) q with ⟨q1, rfl⟩
      rcases Submodule.mkQ_surjective N₁ q1 with ⟨v, rfl⟩
      simp only [LinearMap.mem_ker, f, g, Submodule.liftQ_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero] at hq
      simp only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨v, hq, rfl⟩,
     by
      intro q
      rcases Submodule.mkQ_surjective N₂ q with ⟨v, rfl⟩
      exact ⟨(N₂.map N₁.mkQ).mkQ (N₁.mkQ v), rfl⟩⟩

private noncomputable def subquotIso {R : Type} [Ring R]
    {V : Type} [AddCommGroup V] [Module R V]
    {N₁ N₂ : Submodule R V} :
    (N₂ ⧸ (N₁.comap N₂.subtype)) ≃ₗ[R] (N₂.map N₁.mkQ) :=
  let g : N₂ →ₗ[R] (N₂.map N₁.mkQ) :=
    { toFun := fun x => ⟨N₁.mkQ x.1, ⟨x.1, x.2, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (N₁.mkQ.map_add x.1 y.1)
      map_smul' := fun r x => Subtype.ext (N₁.mkQ.map_smul r x.1) }
  let f : (N₂ ⧸ (N₁.comap N₂.subtype)) →ₗ[R] (N₂.map N₁.mkQ) :=
    Submodule.liftQ (N₁.comap N₂.subtype) g (by
      intro x hx
      simp only [LinearMap.mem_ker, g, LinearMap.coe_mk, AddHom.coe_mk]
      apply Subtype.ext
      simp only [Submodule.mkQ_apply, Submodule.coe_zero, Submodule.Quotient.mk_eq_zero]
      exact hx)
  LinearEquiv.ofBijective f
    ⟨by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro q hq
      rcases Submodule.mkQ_surjective (N₁.comap N₂.subtype) q with ⟨x, rfl⟩
      simp only [LinearMap.mem_ker, f, g] at hq
      have hval : N₁.mkQ x.1 = 0 := congrArg Subtype.val hq
      simp only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hval
      simp only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hval,
     by
      rintro ⟨_, ⟨x, hx, rfl⟩⟩
      exact ⟨(N₁.comap N₂.subtype).mkQ ⟨x, hx⟩, rfl⟩⟩

private noncomputable def kerQuotEquiv {R : Type} [Ring R]
    {V W : Type} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (φ : V →ₗ[R] W) (N : Submodule R V) (hN : N ≤ LinearMap.ker φ) :
    ((LinearMap.ker φ) ⧸ (N.comap (LinearMap.ker φ).subtype)) ≃ₗ[R]
      LinearMap.ker (N.liftQ φ hN) :=
  let g : LinearMap.ker φ →ₗ[R] LinearMap.ker (N.liftQ φ hN) :=
    { toFun := fun x => ⟨N.mkQ x.1, by
        simp only [LinearMap.mem_ker]
        exact x.2⟩
      map_add' := fun x y => Subtype.ext (N.mkQ.map_add x.1 y.1)
      map_smul' := fun r x => Subtype.ext (N.mkQ.map_smul r x.1) }
  let f : ((LinearMap.ker φ) ⧸ (N.comap (LinearMap.ker φ).subtype)) →ₗ[R]
      LinearMap.ker (N.liftQ φ hN) :=
    Submodule.liftQ (N.comap (LinearMap.ker φ).subtype) g (by
      intro x hx
      simp only [LinearMap.mem_ker, g, LinearMap.coe_mk, AddHom.coe_mk]
      apply Subtype.ext
      simp only [Submodule.mkQ_apply, Submodule.coe_zero, Submodule.Quotient.mk_eq_zero]
      exact hx)
  LinearEquiv.ofBijective f
    ⟨by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro q hq
      rcases Submodule.mkQ_surjective (N.comap (LinearMap.ker φ).subtype) q with ⟨x, rfl⟩
      simp only [LinearMap.mem_ker, f, g] at hq
      have hval : N.mkQ x.1 = 0 := congrArg Subtype.val hq
      simp only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hval
      simp only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hval,
     by
      rintro ⟨q, hq⟩
      rcases Submodule.mkQ_surjective N q with ⟨v, rfl⟩
      simp only [LinearMap.mem_ker] at hq
      exact ⟨(N.comap (LinearMap.ker φ).subtype).mkQ ⟨v, hq⟩, rfl⟩⟩

private noncomputable def kerEquivQuotOfBij {R : Type} [Ring R]
    {V W : Type} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (φ : V →ₗ[R] W) (N : Submodule R V)
    (hbij : Function.Bijective (φ.comp N.subtype)) :
    LinearMap.ker φ ≃ₗ[R] (V ⧸ N) :=
  LinearEquiv.ofBijective (N.mkQ.comp (LinearMap.ker φ).subtype)
    ⟨by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
      have h0 : (φ.comp N.subtype) ⟨x.1, hx⟩ = (φ.comp N.subtype) 0 := by
        simp only [LinearMap.comp_apply, Submodule.coe_subtype, map_zero]
        exact x.2
      have hval := congrArg Subtype.val (hbij.1 h0)
      exact Subtype.ext hval,
     by
      intro q
      rcases Submodule.mkQ_surjective N q with ⟨v, rfl⟩
      rcases hbij.2 (φ v) with ⟨n, hn⟩
      refine ⟨⟨v - n.1, ?_⟩, ?_⟩
      · simp only [LinearMap.mem_ker, map_sub]
        have hn' : φ n.1 = φ v := hn
        rw [hn', sub_self]
      · simp only [LinearMap.comp_apply, Submodule.coe_subtype, Submodule.mkQ_apply]
        rw [Submodule.Quotient.eq]
        have hsub : v - n.1 - v = -n.1 := by
          rw [sub_eq_add_neg, sub_eq_add_neg, add_right_comm, add_neg_cancel, zero_add]
        rw [hsub]
        exact N.neg_mem n.2⟩

private lemma swap_adj {R : Type} [Ring R] {ι : Type} (le : ι → ι → Prop)
    (M : ι → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (h_ext1_split :
      ∀ (lam nu : ι), ¬ (le lam nu ∧ lam ≠ nu) →
        ∀ (E : Type) [AddCommGroup E] [Module R E] (A : Submodule R E),
          Nonempty (A ≃ₗ[R] M nu) → Nonempty ((E ⧸ A) ≃ₗ[R] M lam) →
          ∃ (B : Submodule R E), Nonempty (B ≃ₗ[R] M lam) ∧ Nonempty ((E ⧸ B) ≃ₗ[R] M nu))
    {lam nu : ι} (hnot : ¬ (le lam nu ∧ lam ≠ nu))
    {rest : List ι} {V : Type} [AddCommGroup V] [Module R V]
    (hV : HasStdFilt R M (nu :: lam :: rest) V) :
    HasStdFilt R M (lam :: nu :: rest) V := by
  rcases hV with ⟨N₁, ⟨eN₁⟩, Q, ⟨eQ⟩, hrest⟩
  let N₂ : Submodule R V := Q.comap N₁.mkQ
  have hle12 : N₁ ≤ N₂ := by
    intro x hx
    change N₁.mkQ x ∈ Q
    have h0 : N₁.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero N₁).mpr hx
    rw [h0]
    exact Q.zero_mem
  have hmapQ : N₂.map N₁.mkQ = Q := by
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hq
      rcases Submodule.mkQ_surjective N₁ q with ⟨v, rfl⟩
      exact ⟨v, hq, rfl⟩
  let A : Submodule R N₂ := N₁.comap N₂.subtype
  have eA : A ≃ₗ[R] M nu := (comapSubtypeEquiv hle12).trans eN₁
  have eQeq : (N₂.map N₁.mkQ) ≃ₗ[R] Q := LinearEquiv.ofEq _ _ hmapQ
  have eEA : (N₂ ⧸ A) ≃ₗ[R] M lam := (subquotIso.trans eQeq).trans eQ
  rcases h_ext1_split lam nu hnot N₂ A ⟨eA⟩ ⟨eEA⟩ with ⟨B, ⟨eB⟩, ⟨eEB⟩⟩
  let N₁' : Submodule R V := B.map N₂.subtype
  have hle1'2 : N₁' ≤ N₂ := by
    rintro _ ⟨x, _, rfl⟩
    exact x.2
  have hcomapB : N₁'.comap N₂.subtype = B := by
    ext x
    constructor
    · rintro ⟨y, hy, hyx⟩
      have hxy : y = x := Subtype.ext hyx
      simpa [← hxy] using hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  have eN₁' : N₁' ≃ₗ[R] M lam := (mapSubtypeEquiv N₂ B).symm.trans eB
  let Q' : Submodule R (V ⧸ N₁') := N₂.map N₁'.mkQ
  have eQ' : Q' ≃ₗ[R] M nu :=
    (subquotIso.symm.trans
      (Submodule.Quotient.equiv (N₁'.comap N₂.subtype) B (LinearEquiv.refl R N₂)
        (by simpa [Submodule.map_id] using hcomapB))).trans eEB
  have hrest_N₂ : HasStdFilt R M rest (V ⧸ N₂) := by
    have e1 : ((V ⧸ N₁) ⧸ Q) ≃ₗ[R] ((V ⧸ N₁) ⧸ (N₂.map N₁.mkQ)) :=
      Submodule.Quotient.equiv Q (N₂.map N₁.mkQ) (LinearEquiv.refl R (V ⧸ N₁))
        (by simpa [Submodule.map_id] using hmapQ.symm)
    exact hasStdFilt_of_equiv M rest (e1.trans (thirdIso hle12)) hrest
  have hrest' : HasStdFilt R M rest ((V ⧸ N₁') ⧸ Q') :=
    hasStdFilt_of_equiv M rest (thirdIso hle1'2).symm hrest_N₂
  exact ⟨N₁', ⟨eN₁'⟩, Q', ⟨eQ'⟩, hrest'⟩

private lemma pull_maximal_to_front {R : Type} [Ring R] {ι : Type} (le : ι → ι → Prop)
    (M : ι → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (h_trans : ∀ x y z, le x y → le y z → le x z)
    (h_antisymm : ∀ x y, le x y → le y x → x = y)
    (h_ext1_split :
      ∀ (lam nu : ι), ¬ (le lam nu ∧ lam ≠ nu) →
        ∀ (E : Type) [AddCommGroup E] [Module R E] (A : Submodule R E),
          Nonempty (A ≃ₗ[R] M nu) → Nonempty ((E ⧸ A) ≃ₗ[R] M lam) →
          ∃ (B : Submodule R E), Nonempty (B ≃ₗ[R] M lam) ∧ Nonempty ((E ⧸ B) ≃ₗ[R] M nu)) :
    ∀ (L : List ι) (V : Type) [AddCommGroup V] [Module R V],
      L ≠ [] → HasStdFilt R M L V →
      ∃ lam ∈ L, (∀ nu ∈ L, ¬ (le lam nu ∧ lam ≠ nu)) ∧
        ∃ rest : List ι, rest.length + 1 = L.length ∧ HasStdFilt R M (lam :: rest) V
  | [], _, _, _, hne, _ => (hne rfl).elim
  | [a], V, _, _, _, hV => by
      refine ⟨a, by simp, ?_, [], rfl, hV⟩
      intro nu hnu
      simp only [List.mem_singleton] at hnu
      rintro ⟨_, hne⟩
      exact hne hnu.symm
  | a :: b :: tail, V, _, _, _, hV => by
      rcases hV with ⟨N₁, ⟨eN₁⟩, htail⟩
      rcases pull_maximal_to_front le M h_trans h_antisymm h_ext1_split
          (b :: tail) (V ⧸ N₁) (by simp) htail with
        ⟨lam, hlam_mem, hlam_max, rest', hlen', hfilt'⟩
      have h_al : HasStdFilt R M (a :: lam :: rest') V := ⟨N₁, ⟨eN₁⟩, hfilt'⟩
      by_cases hlt : le lam a ∧ lam ≠ a
      · refine ⟨a, by simp, ?_, lam :: rest', ?_, h_al⟩
        · intro nu hnu h_anu
          rcases List.mem_cons.mp hnu with rfl | hnu_tail
          · exact h_anu.2 rfl
          · have h_lnu : le lam nu := h_trans lam a nu hlt.1 h_anu.1
            have h_lne : lam ≠ nu := by
              intro hEq
              subst hEq
              exact hlt.2 (h_antisymm lam a hlt.1 h_anu.1)
            exact hlam_max nu hnu_tail ⟨h_lnu, h_lne⟩
        · simp only [List.length_cons] at hlen' ⊢
          omega
      · refine ⟨lam, List.mem_cons_of_mem a hlam_mem, ?_, a :: rest', ?_,
          swap_adj le M h_ext1_split hlt h_al⟩
        · intro nu hnu
          rcases List.mem_cons.mp hnu with rfl | hnu_tail
          · exact hlt
          · exact hlam_max nu hnu_tail
        · simp only [List.length_cons] at hlen' ⊢
          omega

private lemma maximal_sub_dichotomy {R : Type} [Ring R] {ι : Type} (le : ι → ι → Prop)
    (M : ι → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (h_trans : ∀ x y z, le x y → le y z → le x z)
    (h_antisymm : ∀ x y, le x y → le y x → x = y)
    (h_hom_le : ∀ lam mu (f : M lam →ₗ[R] M mu), f ≠ 0 → le lam mu)
    (h_end_bij : ∀ mu (f : M mu →ₗ[R] M mu), f ≠ 0 → Function.Bijective f)
    (h_surj_dom :
      ∀ (L : List ι) (V : Type) [AddCommGroup V] [Module R V] (mu : ι) (φ : V →ₗ[R] M mu),
        HasStdFilt R M L V → Function.Surjective φ → ∃ nu ∈ L, le mu nu)
    {L : List ι} {V : Type} [AddCommGroup V] [Module R V]
    {lam mu : ι} (N : Submodule R V) (φ : V →ₗ[R] M mu)
    (hV : HasStdFilt R M L V) (hsurj : Function.Surjective φ)
    (hlam_max : ∀ nu ∈ L, ¬ (le lam nu ∧ lam ≠ nu))
    (eN : N ≃ₗ[R] M lam) :
    (lam ≠ mu → N ≤ LinearMap.ker φ) ∧
    (¬ (N ≤ LinearMap.ker φ) → lam = mu ∧ Nonempty (LinearMap.ker φ ≃ₗ[R] V ⧸ N)) := by
  let f : M lam →ₗ[R] M mu := φ.comp (N.subtype.comp eN.symm.toLinearMap)
  have hf_zero_iff : f = 0 ↔ N ≤ LinearMap.ker φ := by
    constructor
    · intro hf0 x hx
      change φ x = 0
      have hx0 : f (eN ⟨x, hx⟩) = 0 := by rw [hf0]; rfl
      simpa [f] using hx0
    · intro hle
      ext y
      change φ (eN.symm y).1 = 0
      exact hle (eN.symm y).2
  have h_notle_eq : ¬ (N ≤ LinearMap.ker φ) → lam = mu := by
    intro hnot
    have hfne : f ≠ 0 := fun hf0 => hnot (hf_zero_iff.mp hf0)
    have hlm : le lam mu := h_hom_le lam mu f hfne
    rcases h_surj_dom L V mu φ hV hsurj with ⟨nu, hnu, hmn⟩
    have hln : le lam nu := h_trans lam mu nu hlm hmn
    have hln_eq : lam = nu := by
      by_contra hne
      exact hlam_max nu hnu ⟨hln, hne⟩
    subst hln_eq
    exact h_antisymm lam mu hlm hmn
  constructor
  · intro hne
    by_contra hnot
    exact hne (h_notle_eq hnot)
  · intro hnot
    have hEq : lam = mu := h_notle_eq hnot
    refine ⟨hEq, ?_⟩
    subst hEq
    have hfne : f ≠ 0 := fun hf0 => hnot (hf_zero_iff.mp hf0)
    have hfbij : Function.Bijective f := h_end_bij lam f hfne
    have hbijN : Function.Bijective (φ.comp N.subtype) := by
      have hcomp : φ.comp N.subtype = f.comp eN.toLinearMap := by
        ext x
        simp [f]
      rw [hcomp]
      exact hfbij.comp eN.bijective
    exact ⟨kerEquivQuotOfBij φ N hbijN⟩

private lemma ker_hasStdFilt_aux {R : Type} [Ring R] {ι : Type} (le : ι → ι → Prop)
    (M : ι → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (h_trans : ∀ x y z, le x y → le y z → le x z)
    (h_antisymm : ∀ x y, le x y → le y x → x = y)
    (h_nontriv : ∀ i, Nontrivial (M i))
    (h_hom_le : ∀ lam mu (f : M lam →ₗ[R] M mu), f ≠ 0 → le lam mu)
    (h_end_bij : ∀ mu (f : M mu →ₗ[R] M mu), f ≠ 0 → Function.Bijective f)
    (h_ext1_split :
      ∀ (lam nu : ι), ¬ (le lam nu ∧ lam ≠ nu) →
        ∀ (E : Type) [AddCommGroup E] [Module R E] (A : Submodule R E),
          Nonempty (A ≃ₗ[R] M nu) → Nonempty ((E ⧸ A) ≃ₗ[R] M lam) →
          ∃ (B : Submodule R E), Nonempty (B ≃ₗ[R] M lam) ∧ Nonempty ((E ⧸ B) ≃ₗ[R] M nu))
    (h_surj_dom :
      ∀ (L : List ι) (V : Type) [AddCommGroup V] [Module R V] (mu : ι) (φ : V →ₗ[R] M mu),
        HasStdFilt R M L V → Function.Surjective φ → ∃ nu ∈ L, le mu nu) :
    ∀ (n : ℕ) (L : List ι) (V : Type) [AddCommGroup V] [Module R V] (mu : ι) (φ : V →ₗ[R] M mu),
      L.length = n → HasStdFilt R M L V → Function.Surjective φ →
      ∃ L' : List ι, L'.length + 1 = L.length ∧ HasStdFilt R M L' (LinearMap.ker φ)
  | 0, L, V, _, _, mu, φ, hlen, hV, hsurj => by
      have hLnil : L = [] := List.eq_nil_of_length_eq_zero hlen
      subst hLnil
      rcases (h_nontriv mu).exists_pair_ne with ⟨y1, y2, hy⟩
      rcases hsurj y1 with ⟨x1, rfl⟩
      rcases hsurj y2 with ⟨x2, rfl⟩
      exact (hy (congrArg φ (@Subsingleton.elim _ hV x1 x2))).elim
  | n + 1, L, V, _, _, mu, φ, hlen, hV, hsurj => by
      have hLne : L ≠ [] := by
        intro hnil
        rw [hnil] at hlen
        simp at hlen
      rcases pull_maximal_to_front le M h_trans h_antisymm h_ext1_split L V hLne hV with
        ⟨lam, _, hlam_max, rest, hrest_len, hfilt⟩
      rcases hfilt with ⟨N, ⟨eN⟩, hrest_filt⟩
      by_cases hNle : N ≤ LinearMap.ker φ
      · let φbar : (V ⧸ N) →ₗ[R] M mu := N.liftQ φ hNle
        have hsurj_bar : Function.Surjective φbar := by
          intro y
          rcases hsurj y with ⟨v, rfl⟩
          exact ⟨N.mkQ v, rfl⟩
        have hlen_rest : rest.length = n := by omega
        rcases ker_hasStdFilt_aux le M h_trans h_antisymm h_nontriv h_hom_le h_end_bij
            h_ext1_split h_surj_dom n rest (V ⧸ N) mu φbar hlen_rest hrest_filt hsurj_bar with
          ⟨L', hL'_len, hL'_filt⟩
        refine ⟨lam :: L', by simp [List.length_cons]; omega, ?_⟩
        refine ⟨N.comap (LinearMap.ker φ).subtype,
          ⟨(comapSubtypeEquiv hNle).trans eN⟩, ?_⟩
        exact hasStdFilt_of_equiv M L' (kerQuotEquiv φ N hNle).symm hL'_filt
      · have hdich := maximal_sub_dichotomy le M h_trans h_antisymm h_hom_le h_end_bij
          h_surj_dom N φ hV hsurj hlam_max eN
        rcases hdich.2 hNle with ⟨_, ⟨eK⟩⟩
        exact ⟨rest, hrest_len, hasStdFilt_of_equiv M rest eK.symm hrest_filt⟩

private lemma sl2_counterexample :
    (∀ v : Fin 5 → ℤ, sl2OpB (sl2OpA v) = 0) ∧
    Function.Surjective sl2Proj ∧
    (∀ v : Fin 5 → ℤ, sl2Proj (sl2OpA v) = sl2M0OpA (sl2Proj v) ∧ sl2Proj (sl2OpB v) = 0) ∧
    sl2SubN ≤ LinearMap.ker sl2Proj ∧
    (∀ v ∈ sl2SubN, sl2OpA v ∈ sl2SubN ∧ sl2OpB v ∈ sl2SubN) ∧
    (∀ v ∈ LinearMap.ker sl2Proj, sl2OpA v ∈ LinearMap.ker sl2Proj ∧ sl2OpB v ∈ LinearMap.ker sl2Proj) ∧
    ¬ ∃ e : LinearMap.ker sl2Proj ≃ₗ[ℤ] (Fin 5 → ℤ) ⧸ sl2SubN,
        (∀ x : LinearMap.ker sl2Proj,
           e ⟨sl2OpA x.1, by
             have hx := x.2
             simp only [LinearMap.mem_ker, sl2Proj, sl2OpA, LinearMap.coe_mk, AddHom.coe_mk] at hx ⊢
             funext i
             match i with
             | 0 => rfl
             | 1 => exact congrFun hx 0⟩ =
           Submodule.liftQ sl2SubN (sl2SubN.mkQ.comp sl2OpA) (by
             intro v hv
             simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
               Submodule.Quotient.mk_eq_zero]
             rcases hv with ⟨_, hv3, _⟩
             exact ⟨rfl, rfl, hv3⟩) (e x)) ∧
        (∀ x : LinearMap.ker sl2Proj,
           e ⟨sl2OpB x.1, by
             simp only [LinearMap.mem_ker, sl2Proj, sl2OpB, LinearMap.coe_mk, AddHom.coe_mk]
             funext i
             match i with
             | 0 | 1 => rfl⟩ =
           Submodule.liftQ sl2SubN (sl2SubN.mkQ.comp sl2OpB) (by
             intro v _
             simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
               Submodule.Quotient.mk_eq_zero]
             exact ⟨rfl, rfl, rfl⟩) (e x)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    funext i
    match i with
    | 0 | 1 | 2 | 3 | 4 => rfl
  · intro w
    refine ⟨fun i => match i with | 3 => w 0 | 4 => w 1 | _ => 0, ?_⟩
    funext i
    match i with
    | 0 | 1 => rfl
  · intro v
    constructor
    · funext i
      match i with
      | 0 | 1 => rfl
    · funext i
      match i with
      | 0 | 1 => rfl
  · rintro v ⟨_, hv3, hv4⟩
    simp only [LinearMap.mem_ker, sl2Proj, LinearMap.coe_mk, AddHom.coe_mk]
    funext i
    match i with
    | 0 => exact hv3
    | 1 => exact hv4
  · rintro v ⟨_, hv3, _⟩
    exact ⟨⟨rfl, rfl, hv3⟩, ⟨rfl, rfl, rfl⟩⟩
  · intro v hv
    simp only [LinearMap.mem_ker, sl2Proj, sl2OpA, sl2OpB, LinearMap.coe_mk, AddHom.coe_mk] at hv ⊢
    constructor
    · funext i
      match i with
      | 0 => rfl
      | 1 => exact congrFun hv 0
    · funext i
      match i with
      | 0 | 1 => rfl
  · rintro ⟨e, ha, hb⟩
    let x0 : LinearMap.ker sl2Proj :=
      ⟨fun i => match i with | 0 => 1 | _ => 0, by
        simp only [LinearMap.mem_ker, sl2Proj, LinearMap.coe_mk, AddHom.coe_mk]
        funext i
        match i with
        | 0 | 1 => rfl⟩
    let bx0 : LinearMap.ker sl2Proj :=
      ⟨sl2OpB x0.1, by
        simp only [LinearMap.mem_ker, sl2Proj, sl2OpB, LinearMap.coe_mk, AddHom.coe_mk]
        funext i
        match i with
        | 0 | 1 => rfl⟩
    let abx0 : LinearMap.ker sl2Proj :=
      ⟨sl2OpA bx0.1, by
        have hx := bx0.2
        simp only [LinearMap.mem_ker, sl2Proj, sl2OpA, LinearMap.coe_mk, AddHom.coe_mk] at hx ⊢
        funext i
        match i with
        | 0 => rfl
        | 1 => exact congrFun hx 0⟩
    have h1 := ha bx0
    have h2 := hb x0
    have h_eq : e abx0 = 0 := by
      rw [h1, h2]
      rcases Submodule.mkQ_surjective sl2SubN (e x0) with ⟨v, hv⟩
      rw [← hv]
      simp only [Submodule.liftQ_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact ⟨rfl, rfl, rfl⟩
    have h0 : abx0 = 0 := e.injective (by rw [h_eq, map_zero])
    have hcoord : abx0.1 2 = 0 := congrFun (congrArg Subtype.val h0) 2
    have hone : abx0.1 2 = 1 := rfl
    rw [hone] at hcoord
    exact one_ne_zero hcoord

private theorem main_proof : type_of% @OMA.S_mo_268459.main := by
  refine ⟨?_, sl2_counterexample⟩
  intro R _ ι le M _ _ h_trans h_antisymm h_nontriv h_hom_le h_end_bij h_ext1_split h_surj_dom
  refine ⟨?_, ?_, ?_⟩
  · exact pull_maximal_to_front le M h_trans h_antisymm h_ext1_split
  · intro L V _ _ mu φ hV hsurj
    exact ker_hasStdFilt_aux le M h_trans h_antisymm h_nontriv h_hom_le h_end_bij
      h_ext1_split h_surj_dom L.length L V mu φ rfl hV hsurj
  · intro L V _ _ lam mu N φ hV hsurj _ hlam_max ⟨eN⟩
    exact maximal_sub_dichotomy le M h_trans h_antisymm h_hom_le h_end_bij h_surj_dom
      N φ hV hsurj hlam_max eN

end OMA.P_mo_268459

theorem OMA.solution : type_of% @OMA.S_mo_268459.main := OMA.P_mo_268459.main_proof
