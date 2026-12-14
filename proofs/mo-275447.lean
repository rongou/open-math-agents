import OMAStatements.S_mo_275447

/- Crux. For every finite-dimensional semisimple complex Lie algebra L,
every pair of involutive complex Lie automorphisms θ and η of L, and every
d : SatakeData θ, assume η h = θ h for every h in d.cartan and η x = x
for every x in the root space of each simple root of d.base that vanishes
on d.torus. Then there is an h in d.cartan with θ h = -h such that for
every function α : d.cartan → ℂ and every x in the α root space,
η (θ x) = Complex.exp (α h) • x. -/

open LieAlgebra LieModule LieSubalgebra Module Set Function
open LieAlgebra.IsKilling

namespace OMA.S_mo_275447.Work

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsSemisimple ℂ L]
variable {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]

private lemma rootSpace_le_of_nonzero_mem {α : Weight ℂ H L} (ha : α.IsNonZero) {x : L}
    (hx : x ∈ rootSpace H α) (hx0 : x ≠ 0) {S : LieSubalgebra ℂ L} (hxS : x ∈ S) :
    ∀ y ∈ rootSpace H α, y ∈ S := by
  intro y hy
  have hx' : (⟨x, hx⟩ : rootSpace H α) ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' ⟨x, hx⟩ hx').mp
      (finrank_rootSpace_eq_one α ha) ⟨y, hy⟩
  have h := congrArg (fun z : rootSpace H α => (z : L)) hc
  change c • x = y at h
  rw [← h]
  exact S.smul_mem c hxS

private lemma rootSpace_add_mem {S : LieSubalgebra ℂ L} (α β γ : Weight ℂ H L)
    (ha : α.IsNonZero) (hg : γ.IsNonZero)
    (hadd : (γ : H → ℂ) = α + β)
    (hβ : ∀ x ∈ rootSpace H β, x ∈ S)
    (hα : ∀ x ∈ rootSpace H α, x ∈ S) :
    ∀ x ∈ rootSpace H γ, x ∈ S := by
  let n := chainTopCoeff α β
  have hn₀ : 0 < n := by
    have hn := ((rootSpace_zsmul_add_ne_bot_iff α β ha (1 : ℤ)).mp
      (by simpa only [one_smul, ← hadd] using γ.genWeightSpace_ne_bot)).1
    exact_mod_cast hn
  have hn : n ≤ chainLength α β := chainTopCoeff_le_chainLength α β
  obtain ⟨x, hx, hx0⟩ := (chainTop α β).exists_ne_zero
  obtain ⟨h, e, f, ht, he, hf⟩ := exists_isSl2Triple_of_weight_isNonZero ha
  obtain rfl := ht.h_eq_coroot ha he hf
  have prim : ht.HasPrimitiveVectorWith x (chainLength α β : ℂ) :=
    have he' := lie_mem_genWeightSpace_of_mem_genWeightSpace he hx
    ⟨hx0, (chainLength_smul _ _ hx).symm, by rwa [genWeightSpace_add_chainTop _ _ ha] at he'⟩
  let F := toEnd ℂ L L f
  have h₁ : (F ^ n) x ∈ rootSpace H β := by
    have hh := toEnd_pow_apply_mem hf hx n
    rwa [smul_neg, coe_chainTop', neg_add_cancel_left] at hh
  have h₂ : (F ^ (n - 1)) x ∈ rootSpace H γ := by
    have hh := toEnd_pow_apply_mem hf hx (n - 1)
    rw [smul_neg, coe_chainTop', ← add_assoc, ← sub_eq_neg_add,
      ← Nat.cast_smul_eq_nsmul ℤ, ← Nat.cast_smul_eq_nsmul ℤ, ← sub_smul] at hh
    have hcast : (n : ℤ) - ((n - 1 : ℕ) : ℤ) = 1 := by omega
    rwa [hcast, one_smul, ← hadd] at hh
  have hy : (F ^ (n - 1)) x ≠ 0 :=
    prim.pow_toEnd_f_ne_zero_of_eq_nat rfl (by omega)
  have hb := S.lie_mem (hα e he) (hβ _ h₁)
  have hpow := prim.lie_e_pow_succ_toEnd_f (n - 1)
  have hs : n - 1 + 1 = n := by omega
  rw [hs] at hpow
  change ⁅e, (F ^ n) x⁆ ∈ S at hb
  rw [hpow] at hb
  apply rootSpace_le_of_nonzero_mem hg h₂ hy
  have hc : ((↑(n - 1 : ℕ) : ℂ) + 1) = (n : ℂ) := by exact_mod_cast hs
  rw [hc] at hb
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hdc : (chainLength α β : ℂ) ≠ (↑(n - 1 : ℕ) : ℂ) := by
    exact_mod_cast (show chainLength α β ≠ n - 1 by omega)
  exact (S.toSubmodule.smul_mem_iff (mul_ne_zero hnc (sub_ne_zero.mpr hdc))).mp hb

set_option maxHeartbeats 800000 in
private lemma lieSpan_simple_root_vectors (b : (rootSystem H).Base)
    (e f : b.support → L)
    (he : ∀ i, e i ∈ rootSpace H i.1.1)
    (hf : ∀ i, f i ∈ rootSpace H (-i.1.1))
    (ht : ∀ i, IsSl2Triple (coroot i.1.1 : L) (e i) (f i)) :
    lieSpan ℂ L (range e ∪ range f) = ⊤ := by
  classical
  let S := lieSpan ℂ L (range e ∪ range f)
  let C := b.toCoweightBasis
  have hhe : ∀ i, e i ∈ S := fun i => subset_lieSpan (Or.inl (mem_range_self i))
  have hhf : ∀ i, f i ∈ S := fun i => subset_lieSpan (Or.inr (mem_range_self i))
  have hH : H ≤ S := by
    have hc : range (fun i => (C i : L)) ⊆ S := by
      rintro _ ⟨i, rfl⟩
      change (C i : L) ∈ S
      simpa only [C, RootPairing.Base.toCoweightBasis_apply, rootSystem_coroot_apply,
        ← (ht i).lie_e_f] using S.lie_mem (hhe i) (hhf i)
    intro x hx
    have hs : (⟨x, hx⟩ : H) ∈ Submodule.span ℂ (range C) := by rw [C.span_eq]; trivial
    have hm := Submodule.mem_map_of_mem (f := H.toSubmodule.subtype) hs
    rw [Submodule.map_span, ← range_comp] at hm
    exact (Submodule.span_le.mpr hc) hm
  let Q (i : H.root) : Prop :=
    (∀ x ∈ rootSpace H i.1, x ∈ S) ∧ (∀ x ∈ rootSpace H (-i.1), x ∈ S)
  have hQ (i : H.root) : Q i := by
    refine b.induction_add i ?_ ?_ ?_
    · intro j hj
      have hn : ((rootSystem H).reflectionPerm j j).1 = -j.1 := by
        ext x
        have hh : (rootSystem H).root ((rootSystem H).reflectionPerm j j) =
            -(rootSystem H).root j := by
          rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
        simpa only [rootSystem_root_apply, LinearMap.neg_apply, Weight.toLinear_apply,
          Weight.coe_neg, Pi.neg_apply] using
          LinearMap.congr_fun hh x
      dsimp only [Q] at hj ⊢
      rw [hn, Weight.coe_neg, neg_neg]
      exact hj.symm
    · intro j hj
      exact ⟨rootSpace_le_of_nonzero_mem (H.isNonZero_coe_root j) (he ⟨j, hj⟩)
        (ht ⟨j, hj⟩).e_ne_zero (hhe _),
        rootSpace_le_of_nonzero_mem (H.isNonZero_coe_root j).neg (hf ⟨j, hj⟩)
          (ht ⟨j, hj⟩).f_ne_zero (hhf _)⟩
    · intro j k l h hj hk
      have h₁ : (l.1 : H → ℂ) = k.1 + j.1 := by
        funext z
        simpa [add_comm] using LinearMap.congr_fun h z
      have h₂ : (↑(-l.1) : H → ℂ) = (-k.1 : Weight ℂ H L) + (-j.1 : Weight ℂ H L) := by
        simp only [Weight.coe_neg, h₁, neg_add]
      exact ⟨rootSpace_add_mem k.1 j.1 l.1 (H.isNonZero_coe_root k) (H.isNonZero_coe_root l)
        h₁ hj.1 (rootSpace_le_of_nonzero_mem (H.isNonZero_coe_root k) (he ⟨k, hk⟩)
          (ht ⟨k, hk⟩).e_ne_zero (hhe _)),
        rootSpace_add_mem (-k.1) (-j.1) (-l.1) (H.isNonZero_coe_root k).neg
          (H.isNonZero_coe_root l).neg h₂ hj.2
          (rootSpace_le_of_nonzero_mem (H.isNonZero_coe_root k).neg (hf ⟨k, hk⟩)
            (ht ⟨k, hk⟩).f_ne_zero (hhf _))⟩
  apply top_unique
  change (⊤ : Submodule ℂ L) ≤ S.toSubmodule
  rw [← LieSubmodule.iSup_toSubmodule_eq_top.mpr (iSup_genWeightSpace_eq_top' ℂ H L)]
  apply iSup_le
  intro α x hx
  by_cases hα : α.IsZero
  · apply hH
    change x ∈ (rootSpace H α).toSubmodule at hx
    rw [hα.eq, rootSpace_zero_eq] at hx
    exact (LieSubalgebra.mem_toLieSubmodule (K := H) x).mp ((LieSubmodule.mem_toSubmodule H.toLieSubmodule).mp hx)
  · exact (hQ ⟨α, by simpa [LieSubalgebra.root, Weight.IsNonZero] using hα⟩).1 x hx



set_option maxHeartbeats 800000 in
private lemma exists_basis_of_root_base {ι : Type*} [Fintype ι]
    (b : (rootSystem H).Base) (u : ι ≃ b.support)
    (A : Matrix ι ι ℤ) (hA : A.Nondegenerate)
    (hpair : ∀ i j, (A i j : ℂ) = (rootSystem H).pairing (u i) (u j)) :
    ∃ d : LieAlgebra.Basis ι H, d.A = A ∧ ∀ i, d.h i = (coroot (u i).1.1 : L) ∧
      d.e i ∈ rootSpace H (u i).1.1 ∧ d.f i ∈ rootSpace H (-(u i).1.1) := by
  classical
  have htr (i : b.support) : ∃ e f : L, IsSl2Triple (coroot i.1.1 : L) e f ∧
      e ∈ rootSpace H i.1.1 ∧ f ∈ rootSpace H (-i.1.1) := by
    have hi := H.isNonZero_coe_root i.1
    obtain ⟨h, e, f, t, he, hf⟩ := exists_isSl2Triple_of_weight_isNonZero hi
    exact ⟨e, f, t.h_eq_coroot hi he hf ▸ t, he, hf⟩
  choose e f ht he hf using htr
  let C := b.toCoweightBasis
  have hC (i : b.support) : C i = coroot i.1.1 :=
    (RootPairing.Base.toCoweightBasis_apply b i).trans (rootSystem_coroot_apply H _)
  have hhi : LinearIndependent ℂ (fun i : ι => (coroot (u i).1.1 : L)) := by
    have hh := (linearIndependent_equiv u).mpr C.linearIndependent
    have hh' : LinearIndependent ℂ (H.toSubmodule.subtype ∘ (C ∘ u)) :=
      hh.map' H.toSubmodule.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    rw [show H.toSubmodule.subtype ∘ (C ∘ u) = (fun i : ι => (coroot (u i).1.1 : L)) from
      funext fun i => congrArg Subtype.val (hC (u i))] at hh'
    exact hh'
  have hcartan : H = lieSpan ℂ L (range fun i : ι => (coroot (u i).1.1 : L)) := by
    apply le_antisymm
    · intro x hx
      have hs : (⟨x, hx⟩ : H) ∈ Submodule.span ℂ (range C) := by rw [C.span_eq]; trivial
      have hm := Submodule.mem_map_of_mem (f := H.toSubmodule.subtype) hs
      rw [Submodule.map_span, ← range_comp] at hm
      have hr : range (H.toSubmodule.subtype ∘ C) = range (fun i : ι => (coroot (u i).1.1 : L)) := by
        rw [← u.surjective.range_comp (H.toSubmodule.subtype ∘ C)]
        exact congrArg range (funext fun i => congrArg Subtype.val (hC (u i)))
      rw [hr] at hm
      exact submodule_span_le_lieSpan hm
    · exact lieSpan_le.mpr (by rintro _ ⟨i, rfl⟩; exact (coroot _).property)
  refine ⟨{
    A := A
    h := fun i => coroot (u i).1.1
    e := e ∘ u
    f := f ∘ u
    cartan_eq_lieSpan := hcartan
    span_ef := by
      rw [u.surjective.range_comp e, u.surjective.range_comp f]
      exact lieSpan_simple_root_vectors b e f he hf ht
    linInd := hhi
    nondegen := hA
    sl2 := fun i => ht (u i)
    lie_h_h := fun i j => congrArg Subtype.val (trivial_lie_zero H H (coroot _) (coroot _))
    lie_h_e := fun i j => by
      have hh := lie_eq_smul_of_mem_rootSpace (he (u i)) (coroot (u j).1.1)
      change ⁅(coroot (u j).1.1 : L), e (u i)⁆ = A i j • e (u i)
      change ⁅(coroot (u j).1.1 : L), e (u i)⁆ = _ at hh
      rw [hh, ← rootSystem_pairing_apply, ← hpair, Int.cast_smul_eq_zsmul]
    lie_h_f := fun i j => by
      have hh := lie_eq_smul_of_mem_rootSpace (hf (u i)) (coroot (u j).1.1)
      change ⁅(coroot (u j).1.1 : L), f (u i)⁆ = -A i j • f (u i)
      change ⁅(coroot (u j).1.1 : L), f (u i)⁆ = _ at hh
      rw [hh, Pi.neg_apply, ← rootSystem_pairing_apply, ← hpair, ← Int.cast_neg,
        Int.cast_smul_eq_zsmul]
    lie_e_f_ne := fun i j hij => by
      have ht' := lie_mem_genWeightSpace_of_mem_genWeightSpace (he (u i)) (hf (u j))
      by_contra hne
      let χ : Weight ℂ H L := ⟨_, fun hh => hne ((LieSubmodule.eq_bot_iff _).mp hh _ ht')⟩
      have hχ : χ.IsNonZero := by
        intro hh
        have hh' := hh.eq
        change (↑(u i).1.1 : H → ℂ) + -⇑(u j).1.1 = 0 at hh'
        have hij' : (u i).1.1 = (u j).1.1 :=
          DFunLike.coe_injective (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hh'))
        exact hij (u.injective (Subtype.ext (Subtype.ext hij')))
      exact b.sub_notMem_range_root (u i).property (u j).property
        ⟨⟨χ, by simpa [LieSubalgebra.root, Weight.IsNonZero] using hχ⟩,
          by ext x; simp [χ, sub_eq_add_neg]⟩
    }, rfl, fun i => ⟨rfl, he (u i), hf (u i)⟩⟩

private lemma ideal_eq_bot_of_disjoint_cartan (I : LieIdeal ℂ L)
    (hI : ∀ x ∈ I, x ∈ H → x = 0) : I = ⊥ := by
  have hR : I.restr H = ⊥ := by
    rw [lieIdeal_eq_inf_cartan_sup_biSup_rootSpace, sup_eq_bot_iff]
    constructor
    · exact (LieSubmodule.eq_bot_iff _).mpr fun x hx => hI x hx.1 hx.2
    · apply bot_unique
      refine iSup₂_le fun α hα => ?_
      have hcor : (coroot α.1 : L) = 0 :=
        hI _ (I.corootSubmodule_le hα (coe_coroot_mem_corootSubmodule α.1)) (coroot α.1).property
      have hzero : coroot α.1 = 0 := Subtype.ext hcor
      have hc := root_apply_coroot (H.isNonZero_coe_root α)
      rw [hzero, map_zero] at hc
      exact (two_ne_zero hc.symm).elim
  exact (LieSubmodule.eq_bot_iff _).mpr fun x hx =>
    (LieSubmodule.eq_bot_iff _).mp hR x (show x ∈ I.restr H from hx)

private lemma subdirect_fst_injective (S : LieSubalgebra ℂ (L × L))
    (D : LieSubalgebra ℂ S) [D.IsCartanSubalgebra]
    (p : S →ₗ⁅ℂ⁆ L) (hp : ∀ x, p x = (x : L × L).1)
    (q : S →ₗ⁅ℂ⁆ L) (hq : ∀ x, q x = (x : L × L).2)
    (hqs : Surjective q)
    (hDq : ∀ x ∈ D, q x ∈ H)
    (hDp : ∀ x ∈ D, p x = 0 → x = 0) : Injective p := by
  let J := p.ker.map q
  have hJ : J = ⊥ := by
    apply ideal_eq_bot_of_disjoint_cartan (H := H)
    intro y hy hyH
    obtain ⟨⟨x, hx⟩, rfl⟩ := LieIdeal.mem_map_of_surjective hqs hy
    have hx' : p x = 0 := LieHom.mem_ker.mp hx
    have hDx : x ∈ D := by
      rw [← (inferInstance : D.IsCartanSubalgebra).self_normalizing, D.mem_normalizer_iff]
      intro z hz
      suffices ⁅x, z⁆ = 0 by simp [this]
      apply Subtype.ext
      apply Prod.ext
      · change ⁅(x : L × L).1, (z : L × L).1⁆ = 0
        simp [← hp, hx']
      · change ⁅(x : L × L).2, (z : L × L).2⁆ = 0
        simp only [← hq]
        exact congrArg Subtype.val (trivial_lie_zero H H ⟨q x, hyH⟩ ⟨q z, hDq z hz⟩)
    simp [hDp x hDx hx']
  apply (injective_iff_map_eq_zero p).mpr
  intro x hx
  have hy : q x ∈ J := LieIdeal.mem_map (LieHom.mem_ker.mpr hx)
  rw [hJ] at hy
  apply Subtype.ext
  exact Prod.ext ((hp x).symm.trans hx) ((hq x).symm.trans ((LieSubmodule.mem_bot _).mp hy))

set_option maxHeartbeats 800000 in
private lemma basis_lift {ι : Type*} [Fintype ι] {H₁ H₂ : LieSubalgebra ℂ L}
    (b₁ : LieAlgebra.Basis ι H₁) (b₂ : LieAlgebra.Basis ι H₂)
    (hA : b₁.A = b₂.A) : ∃ g : L ≃ₗ⁅ℂ⁆ L,
      ∀ i, g (b₁.h i) = b₂.h i ∧ g (b₁.e i) = b₂.e i ∧ g (b₁.f i) = b₂.f i := by
  classical
  let E (i : ι) := (b₁.e i, b₂.e i)
  let F (i : ι) := (b₁.f i, b₂.f i)
  let S := lieSpan ℂ (L × L) (range E ∪ range F)
  let e (i : ι) : S := ⟨E i, subset_lieSpan (Or.inl (mem_range_self i))⟩
  let f (i : ι) : S := ⟨F i, subset_lieSpan (Or.inr (mem_range_self i))⟩
  let h (i : ι) : S := ⁅e i, f i⁆
  have hval (i : ι) : (h i : L × L) = (b₁.h i, b₂.h i) :=
    Prod.ext (b₁.sl2 i).lie_e_f (b₂.sl2 i).lie_e_f
  let p := (LieHom.fst ℂ L L).comp S.incl
  let q := (LieHom.snd ℂ L L).comp S.incl
  let D := lieSpan ℂ S (range h)
  have hmap (r : (L × L) →ₗ⁅ℂ⁆ L) {K : LieSubalgebra ℂ L} (b' : LieAlgebra.Basis ι K)
      (hrE : ∀ i, r (E i) = b'.e i) (hrF : ∀ i, r (F i) = b'.f i) :
      Surjective (r.comp S.incl) := by
    have ht : S.map r = ⊤ := by
      dsimp only [S]
      rw [map_lieSpan, image_union, ← range_comp, ← range_comp]
      change lieSpan ℂ L (range (fun i => r (E i)) ∪ range (fun i => r (F i))) = ⊤
      rw [funext hrE, funext hrF, b'.span_ef]
    intro x
    obtain ⟨y, hy, rfl⟩ := (LieSubalgebra.mem_map r S x).mp (show x ∈ S.map r by rw [ht]; trivial)
    exact ⟨⟨y, hy⟩, rfl⟩
  have hps : Surjective p := hmap (LieHom.fst ℂ L L) b₁ (fun _ => rfl) (fun _ => rfl)
  have hqs : Surjective q := hmap (LieHom.snd ℂ L L) b₂ (fun _ => rfl) (fun _ => rfl)
  have hph (i : ι) : p (h i) = b₁.h i := congrArg Prod.fst (hval i)
  have hqh (i : ι) : q (h i) = b₂.h i := congrArg Prod.snd (hval i)
  let b : LieAlgebra.Basis ι D :=
    { A := b₁.A
      h := h
      e := e
      f := f
      cartan_eq_lieSpan := rfl
      span_ef := by
        have hh : (Subtype.val : S → L × L) ⁻¹' (range E ∪ range F) = range e ∪ range f := by
          ext x
          simp only [mem_preimage, mem_union, mem_range, e, f]
          exact or_congr (exists_congr fun i => ⟨fun hh => Subtype.ext hh, fun hh => congrArg Subtype.val hh⟩)
            (exists_congr fun i => ⟨fun hh => Subtype.ext hh, fun hh => congrArg Subtype.val hh⟩)
        rw [← hh]
        exact lieSpan_lieSpan_coe_preimage
      linInd := LinearIndependent.of_comp p.toLinearMap (show LinearIndependent ℂ (p ∘ h) by
        rw [show p ∘ h = b₁.h from funext hph]
        exact b₁.linInd)
      nondegen := b₁.nondegen
      sl2 := fun i =>
        { h_ne_zero := fun hh => (b₁.sl2 i).h_ne_zero (by simpa [hph] using congrArg p hh)
          lie_e_f := rfl
          lie_h_e_nsmul := Subtype.ext (by
            change ⁅(h i : L × L), E i⁆ = 2 • E i
            rw [hval]
            exact Prod.ext (b₁.sl2 i).lie_h_e_nsmul (b₂.sl2 i).lie_h_e_nsmul)
          lie_h_f_nsmul := Subtype.ext (by
            change ⁅(h i : L × L), F i⁆ = -(2 • F i)
            rw [hval]
            exact Prod.ext (b₁.sl2 i).lie_h_f_nsmul (b₂.sl2 i).lie_h_f_nsmul) }
      lie_h_h := fun i j => Subtype.ext (by
        change ⁅(h i : L × L), (h j : L × L)⁆ = 0
        rw [hval, hval]
        exact Prod.ext (b₁.lie_h_h i j) (b₂.lie_h_h i j))
      lie_h_e := fun i j => Subtype.ext (by
        change ⁅(h j : L × L), E i⁆ = b₁.A i j • E i
        rw [hval]
        exact Prod.ext (b₁.lie_h_e i j) (hA ▸ b₂.lie_h_e i j))
      lie_h_f := fun i j => Subtype.ext (by
        change ⁅(h j : L × L), F i⁆ = -b₁.A i j • F i
        rw [hval]
        exact Prod.ext (b₁.lie_h_f i j) (hA ▸ b₂.lie_h_f i j))
      lie_e_f_ne := fun i j hij => Subtype.ext
        (Prod.ext (b₁.lie_e_f_ne i j hij) (b₂.lie_e_f_ne i j hij)) }
  letI := b.isCartanSubalgebra
  letI := b₂.isCartanSubalgebra
  have hDq : D.map q = H₂ := by
    dsimp only [D]
    rw [map_lieSpan, ← range_comp]
    change lieSpan ℂ L (range (fun i => q (h i))) = H₂
    rw [funext hqh, ← b₂.cartan_eq_lieSpan]
  have hDp : ∀ x ∈ D, p x = 0 → x = 0 := by
    have hd := Submodule.range_ker_disjoint (f := p.toLinearMap) (v := h)
      (show LinearIndependent ℂ (p ∘ h) by rw [show p ∘ h = b₁.h from funext hph]; exact b₁.linInd)
    rw [← b.coe_cartan_eq_span] at hd
    exact fun x hx hp0 => Submodule.disjoint_def.mp hd x hx (LinearMap.mem_ker.mpr hp0)
  let P := LieEquiv.ofBijective p
    ⟨subdirect_fst_injective S D p (fun _ => rfl) q (fun _ => rfl) hqs
      (fun x hx => hDq ▸ (LieSubalgebra.mem_map q D _).mpr ⟨x, hx, rfl⟩) hDp, hps⟩
  let r := q.comp P.symm.toLieHom
  have hrs : Surjective r := hqs.comp P.symm.surjective
  let g := LieEquiv.ofBijective r ⟨LinearMap.injective_iff_surjective.mpr hrs, hrs⟩
  have hg (x : S) : g (p x) = q x := by
    change q (P.symm (P x)) = q x
    rw [P.symm_apply_apply]
  exact ⟨g, fun i => ⟨by simpa only [hph, hqh] using hg (h i), hg (e i), hg (f i)⟩⟩



private lemma lift_root_base_match {H₁ H₂ : LieSubalgebra ℂ L}
    [H₁.IsCartanSubalgebra] [H₂.IsCartanSubalgebra]
    (b₁ : (rootSystem H₁).Base) (b₂ : (rootSystem H₂).Base)
    (f : b₁.support ≃ b₂.support)
    (hf : ∀ i j : b₁.support, (rootSystem H₁).pairing i j =
      (rootSystem H₂).pairing (f i) (f j)) :
    ∃ g : L ≃ₗ⁅ℂ⁆ L, H₁.map g.toLieHom = H₂ ∧
      ∀ i : b₁.support, g (coroot i.1.1 : L) = (coroot (f i).1.1 : L) := by
  classical
  let A := b₁.cartanMatrix
  have hA := b₁.cartanMatrix_nondegenerate
  have h₁ (i j : b₁.support) : (A i j : ℂ) = (rootSystem H₁).pairing i j :=
    b₁.algebraMap_cartanMatrixIn_apply ℤ i j
  obtain ⟨d₁, hd₁, hr₁⟩ := exists_basis_of_root_base b₁ (Equiv.refl _) A hA h₁
  obtain ⟨d₂, hd₂, hr₂⟩ := exists_basis_of_root_base b₂ f A hA
    (fun i j => (h₁ i j).trans (hf i j))
  obtain ⟨g, hg⟩ := basis_lift d₁ d₂ (hd₁.trans hd₂.symm)
  have hgH : H₁.map g.toLieHom = H₂ := by
    rw [d₁.cartan_eq_lieSpan, d₂.cartan_eq_lieSpan, map_lieSpan, ← range_comp]
    exact congrArg (lieSpan ℂ L ∘ range) (funext fun i => (hg i).1)
  exact ⟨g, hgH, fun i => by
    simpa only [(hr₁ i).1, (hr₂ i).1, Equiv.refl_apply] using (hg i).1⟩

private lemma ad_injective : Injective (ad ℂ L) := by
  intro x y h
  apply LieDerivation.injective_ad_of_center_eq_bot (center_eq_bot ℂ L)
  apply LieDerivation.ext
  intro z
  change ((LieDerivation.ad ℂ L x : L →ₗ[ℂ] L) z) =
    ((LieDerivation.ad ℂ L y : L →ₗ[ℂ] L) z)
  rw [LieDerivation.coe_ad_apply_eq_ad_apply, LieDerivation.coe_ad_apply_eq_ad_apply, h]

private lemma ad_commute_iff (x y : L) : Commute (ad ℂ L x) (ad ℂ L y) ↔ ⁅x, y⁆ = 0 := by
  letI : LieRing (Module.End ℂ L) := LieRing.ofAssociativeRing
  rw [commute_iff_lie_eq, ← LieHom.map_lie, ← map_zero (ad ℂ L), ad_injective.eq_iff]

open Module.End in
set_option maxHeartbeats 800000 in
private lemma exists_ad_jordan_parts (x : L) :
    ∃ n s : L, x = n + s ∧ IsNilpotent (ad ℂ L n) ∧ (ad ℂ L s).IsSemisimple ∧
      ad ℂ L n ∈ Algebra.adjoin ℂ {ad ℂ L x} ∧
      ad ℂ L s ∈ Algebra.adjoin ℂ {ad ℂ L x} := by
  let X := lieSpan ℂ L {x}
  haveI : IsLieAbelian X := isLieAbelian_lieSpan_iff.mpr <| by
    rintro y hy z hz
    have hy' : y = x := hy
    have hz' : z = x := hz
    simp [hy', hz']
  let x' : X := ⟨x, subset_lieSpan (mem_singleton x)⟩
  obtain ⟨N, hN₀, S, hS₀, hN, hS, hNS⟩ := (ad ℂ L x).exists_isNilpotent_isSemisimple
  have hComm := Algebra.commute_of_mem_adjoin_self hS₀
  have hNil : IsNilpotent (ad ℂ L x - S) := by rwa [hNS, add_sub_cancel_right]
  have scalar {α : X → ℂ} {y : L} (hy : y ∈ rootSpace X α) : S y = α x' • y := by
    have hy' : y ∈ (ad ℂ L x).maxGenEigenspace (α x') :=
      genWeightSpace_le_genWeightSpaceOf L x' α hy
    rw [maxGenEigenspace_eq] at hy'
    exact apply_eq_of_mem_of_comm_of_isFinitelySemisimple_of_isNil hy'
      hComm hS.isFinitelySemisimple hNil
  have bracket (y z : L) (α β : X → ℂ) (hy : y ∈ rootSpace X α) (hz : z ∈ rootSpace X β) :
      S ⁅y, z⁆ = ⁅S y, z⁆ + ⁅y, S z⁆ := by
    have h := mapsTo_toEnd_genWeightSpace_add_of_mem_rootSpace ℂ L X L α β hy hz
    change ⁅y, z⁆ ∈ rootSpace X (α + β) at h
    rw [scalar h, scalar hy, scalar hz, smul_lie, lie_smul, ← add_smul, Pi.add_apply]
  have derivation (y z : L) : S ⁅y, z⁆ = ⁅S y, z⁆ + ⁅y, S z⁆ := by
    have hy : y ∈ ⨆ α : X → ℂ, rootSpace X α := by simp [iSup_genWeightSpace_eq_top]
    have hz : z ∈ ⨆ α : X → ℂ, rootSpace X α := by simp [iSup_genWeightSpace_eq_top]
    induction hy using LieSubmodule.iSup_induction' with
    | mem α y hy =>
      induction hz using LieSubmodule.iSup_induction' with
      | mem β z hz => exact bracket y z α β hy hz
      | zero => simp
      | add _ _ _ _ h h' => simp only [lie_add, map_add, h, h']; abel
    | zero => simp
    | add _ _ _ _ h h' => simp only [add_lie, map_add, h, h']; abel
  let D : LieDerivation ℂ L L := ⟨S, fun y z => by
    rw [derivation, sub_eq_add_neg, ← lie_skew (S y) z, add_comm]⟩
  obtain ⟨s, hs⟩ := LieDerivation.IsKilling.exists_eq_ad D
  have hS' : ad ℂ L s = S := by
    rw [← LieDerivation.coe_ad_apply_eq_ad_apply, hs]
  have hN' : ad ℂ L (x - s) = N := by rw [map_sub, hS', hNS, add_sub_cancel_right]
  exact ⟨x - s, s, (sub_add_cancel x s).symm, hN' ▸ hN, hS' ▸ hS, hN' ▸ hN₀, hS' ▸ hS₀⟩

private lemma ad_jordan_parts_anti (θ : L ≃ₗ⁅ℂ⁆ L) {x n s : L} (hx : θ x = -x)
    (hns : x = n + s) (hn : IsNilpotent (ad ℂ L n)) (hs : (ad ℂ L s).IsSemisimple)
    (hcomm : ⁅n, s⁆ = 0) : θ n = -n ∧ θ s = -s := by
  let c := θ.toLinearEquiv.conjAlgEquiv ℂ
  have hc (y : L) : c (ad ℂ L y) = ad ℂ L (θ y) := conj_ad_apply θ y
  have hn' : IsNilpotent (ad ℂ L (θ n)) := hc n ▸ hn.map c
  have hs' : (ad ℂ L (θ s)).IsSemisimple := by
    rw [← hc]
    refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero hs.minpoly_squarefree ?_
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  have hcomm' : ⁅θ n, θ s⁆ = 0 := by rw [← θ.map_lie, hcomm, map_zero]
  have heq : ad ℂ L (θ n) + ad ℂ L (θ s) = -ad ℂ L n + -ad ℂ L s := by
    calc
      _ = ad ℂ L (θ x) := by rw [hns, map_add θ, map_add]
      _ = _ := by rw [hx, map_neg, hns, map_add, neg_add]
  have h := Module.End.isNilpotent_isSemisimple_unique hn' hs' hn.neg
    (Module.End.isSemisimple_neg.mpr hs) ((ad_commute_iff _ _).mpr hcomm')
    (((ad_commute_iff _ _).mpr hcomm).neg_left.neg_right) heq
  simpa only [← map_neg, ad_injective.eq_iff] using h


variable {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]

private lemma killing_zero_of_nilpotent_commute {x y : L}
    (hn : IsNilpotent (ad ℂ L y)) (hxy : ⁅x, y⁆ = 0) : killingForm ℂ L x y = 0 := by
  rw [killingForm_apply_apply, ← Module.End.mul_eq_comp]
  exact (LinearMap.isNilpotent_trace_of_isNilpotent
    ((ad_commute_iff x y).mpr hxy |>.isNilpotent_mul_left hn)).eq_zero

set_option maxHeartbeats 800000 in
private lemma minus_centralizer_le_torus (θ : L ≃ₗ⁅ℂ⁆ L) (hθ : Involutive θ)
    (A : Submodule ℂ L) (hAH : A ≤ H.toSubmodule)
    (hA : IsToralInMinusEigenspace θ A)
    (hmax : ∀ B : Submodule ℂ L, IsToralInMinusEigenspace θ B → A ≤ B → B ≤ A)
    {x : L} (hx : ∀ a : A, ⁅(a : L), x⁆ = 0) (hxθ : θ x = -x) :
    x ∈ A := by
  let B := killingForm ℂ L
  let Z (y : L) : Prop := ∀ a : A, ⁅(a : L), y⁆ = 0
  let Y (y : L) : Prop := Z y ∧ θ y = -y
  have hZA : ∀ a ∈ A, Y a := fun a ha => ⟨fun b => hA.2 b ⟨a, ha⟩, (hA.1 ⟨a, ha⟩).1⟩
  have hSymm (y z : L) : B y z = B z y := traceForm_comm ℂ L L y z
  have hZnondeg (y : L) (hy : Z y) (h : ∀ z, Z z → B y z = 0) : y = 0 := by
    apply (killingForm_nondegenerate ℂ L).1
    intro z
    have hz : z ∈ ⨆ α : H → ℂ, rootSpace H α := by
      rw [iSup_genWeightSpace_eq_top]; trivial
    induction hz using LieSubmodule.iSup_induction' with
    | mem α z hz =>
      by_cases ha : ∀ a : A, α ⟨a, hAH a.property⟩ = 0
      · exact h z fun a => by
          have hh := lie_eq_smul_of_mem_rootSpace hz (⟨a, hAH a.property⟩ : H)
          change ⁅(a : L), z⁆ = _ at hh
          simpa only [ha a, zero_smul] using hh
      · push_neg at ha
        obtain ⟨a, ha⟩ := ha
        have hh := lie_eq_smul_of_mem_rootSpace hz (⟨a, hAH a.property⟩ : H)
        change ⁅(a : L), z⁆ = _ at hh
        have hInv : B ⁅(a : L), y⁆ z = -B y ⁅(a : L), z⁆ :=
          traceForm_apply_lie_apply' ℂ L L a y z
        rw [hy a, B.map_zero, LinearMap.zero_apply, hh, map_smul, smul_eq_mul] at hInv
        exact (mul_eq_zero.mp (neg_eq_zero.mp hInv.symm)).resolve_left ha
    | zero => simp
    | add _ _ _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  have hθZ (y : L) (hy : Z y) : Z (θ y) := by
    intro a
    have hh := congrArg θ (hy a)
    rw [θ.map_lie, (hA.1 a).1, neg_lie, map_zero, neg_eq_zero] at hh
    exact hh
  have hYnondeg (y : L) (hy : Y y) (h : ∀ z, Y z → B y z = 0) : y = 0 := by
    apply hZnondeg y hy.1
    intro z hz
    have hyz : Y (z - θ z) :=
      ⟨fun a => by rw [lie_sub, hz a, hθZ z hz a, sub_zero],
        by rw [map_sub, hθ z, neg_sub]⟩
    have hh : B (θ y) (θ z) = B y z := killingForm_of_equiv_apply θ y z
    rw [hy.2, B.map_neg, LinearMap.neg_apply, neg_eq_iff_eq_neg] at hh
    have hh' := h _ hyz
    rw [map_sub, hh] at hh'
    linear_combination (1/2 : ℂ) * hh'
  have decom (y : L) (hy : Y y) :
      ∃ n s, Y n ∧ s ∈ A ∧ y = n + s ∧ IsNilpotent (ad ℂ L n) := by
    obtain ⟨n, s, heq, hn, hs, hn₀, hs₀⟩ := exists_ad_jordan_parts y
    have hnZ : Z n := fun a => (ad_commute_iff _ _).mp <|
      Algebra.commute_of_mem_adjoin_singleton_of_commute hn₀
        ((ad_commute_iff _ _).mpr (hy.1 a))
    have hsZ : Z s := fun a => (ad_commute_iff _ _).mp <|
      Algebra.commute_of_mem_adjoin_singleton_of_commute hs₀
        ((ad_commute_iff _ _).mpr (hy.1 a))
    have hns : ⁅n, s⁆ = 0 := (ad_commute_iff _ _).mp
      (Algebra.commute_of_mem_adjoin_singleton_of_commute hs₀
        (Algebra.commute_of_mem_adjoin_self hn₀).symm)
    obtain ⟨hnθ, hsθ⟩ := ad_jordan_parts_anti θ hy.2 heq hn hs hns
    refine ⟨n, s, ⟨hnZ, hnθ⟩, ?_, heq, hn⟩
    let U := A ⊔ Submodule.span ℂ {s}
    have hU (z : U) : ∃ (a : A) (c : ℂ), (z : L) = a + c • s := by
      obtain ⟨a, ha, w, hw, h⟩ := Submodule.mem_sup.mp z.property
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      exact ⟨⟨a, ha⟩, c, h.symm⟩
    have hT : IsToralInMinusEigenspace θ U := by
      constructor
      · intro z
        obtain ⟨a, c, ha⟩ := hU z
        rw [ha, map_add, map_smul, (hA.1 a).1, hsθ, smul_neg, neg_add]
        have hcomm := (ad_commute_iff _ _).mpr (hsZ a)
        have hadd : ad ℂ L ((a : L) + c • s) = ad ℂ L a + c • ad ℂ L s := by
          rw [map_add, map_smul]
        rw [hadd]
        exact ⟨rfl, (hA.1 a).2.add_of_commute (hcomm.smul_right c)
          (Module.End.IsSemisimple_smul c hs)⟩
      · intro u v
        obtain ⟨a, c, ha⟩ := hU u
        obtain ⟨b, d, hb⟩ := hU v
        have hs' : ⁅s, (b : L)⁆ = 0 := by rw [← lie_skew, hsZ b, neg_zero]
        simp only [ha, hb, add_lie, lie_add, lie_smul, smul_lie, hA.2 a b, hsZ a, hs',
          lie_self, smul_zero, add_zero]
    exact hmax U hT le_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self s))
  have orthog (n : L) (hn : Z n) (hnil : IsNilpotent (ad ℂ L n)) (a : L) (ha : a ∈ A) :
      B a n = 0 := killing_zero_of_nilpotent_commute hnil (hn ⟨a, ha⟩)
  have hAnon (a : L) (ha : a ∈ A) (h : ∀ b ∈ A, B a b = 0) : a = 0 := by
    apply hYnondeg a (hZA a ha)
    intro y hy
    obtain ⟨n, s, hn, hs, rfl, hnil⟩ := decom y hy
    rw [map_add, orthog n hn.1 hnil a ha, h s hs, add_zero]
  have nil (y : L) (hy : Y y) (ho : ∀ a ∈ A, B y a = 0) : IsNilpotent (ad ℂ L y) := by
    obtain ⟨n, s, hn, hs, rfl, hnil⟩ := decom y hy
    have hs' : s = 0 := hAnon s hs fun a ha => by
      simpa only [B.map_add, LinearMap.add_apply, hSymm n a, orthog n hn.1 hnil a ha, zero_add]
        using ho a ha
    simpa [hs'] using hnil
  have hW (n : L) (hy : Y n) (ho : ∀ a ∈ A, B n a = 0) : n = 0 := by
    apply hYnondeg n hy
    intro y hy'
    obtain ⟨m, s, hm, hs, rfl, hn⟩ := decom y hy'
    have h₀ : B n n = 0 := killing_zero_of_nilpotent_commute (nil n hy ho) (lie_self n)
    have h₁ : B m m = 0 := killing_zero_of_nilpotent_commute hn (lie_self m)
    have hnm : Y (n + m) :=
      ⟨fun a => by simp [lie_add, hy.1 a, hm.1 a], by rw [map_add, hy.2, hm.2, neg_add]⟩
    have hnmn : IsNilpotent (ad ℂ L (n + m)) := nil _ hnm fun a ha => by
      simp only [B.map_add, LinearMap.add_apply, ho a ha, hSymm m a, orthog m hm.1 hn a ha, zero_add]
    have h₂ : B (n + m) (n + m) = 0 := killing_zero_of_nilpotent_commute hnmn (lie_self _)
    rw [B.map_add, LinearMap.add_apply, map_add, map_add, h₀, h₁, hSymm m n] at h₂
    rw [map_add, ho s hs, add_zero]
    linear_combination (1/2 : ℂ) * h₂
  obtain ⟨n, s, hn, hs, rfl, hnil⟩ := decom x ⟨hx, hxθ⟩
  rw [hW n hn (fun a ha => (hSymm n a).trans (orthog n hn.1 hnil a ha)), zero_add]
  exact hs

private lemma satake_centralizer_sub_mem {θ : L ≃ₗ⁅ℂ⁆ L} (hθ : Involutive θ)
    (d : SatakeData θ) {x : L}
    (hx : ∀ a : d.torus, ⁅(a : L), x⁆ = 0) :
    x - θ x ∈ d.torus.map d.cartan.toSubmodule.subtype := by
  letI := d.isCartan
  refine minus_centralizer_le_torus (H := d.cartan) θ hθ _
    (Submodule.map_subtype_le d.cartan.toSubmodule d.torus) d.toral d.maximal ?_ ?_
  · rintro ⟨z, hz⟩
    obtain ⟨a, ha, eq⟩ := Submodule.mem_map.mp hz
    subst z
    have ht := congrArg θ (hx ⟨a, ha⟩)
    have hθa := (d.toral.1 ⟨_, Submodule.mem_map_of_mem ha⟩).1
    change θ (a : L) = -(a : L) at hθa
    rw [θ.map_lie, hθa, neg_lie, map_zero, neg_eq_zero] at ht
    change ⁅(a : L), x - θ x⁆ = 0
    rw [lie_sub, hx ⟨a, ha⟩, ht, sub_zero]
  · rw [map_sub, hθ x, neg_sub]

private lemma satake_stabilizes_cartan {θ : L ≃ₗ⁅ℂ⁆ L} (hθ : Involutive θ)
    (d : SatakeData θ) {x : L} (hx : x ∈ d.cartan) : θ x ∈ d.cartan := by
  letI := d.isCartan
  have h := satake_centralizer_sub_mem hθ d (x := x) fun a =>
    congrArg Subtype.val (trivial_lie_zero d.cartan d.cartan a ⟨x, hx⟩)
  have h' : x - θ x ∈ d.cartan :=
    Submodule.map_subtype_le d.cartan.toSubmodule d.torus h
  simpa only [sub_sub_cancel] using d.cartan.sub_mem hx h'

private lemma satake_fixes_centralizer_bracket {θ : L ≃ₗ⁅ℂ⁆ L} (hθ : Involutive θ)
    (d : SatakeData θ) {x y : L}
    (hx : ∀ a : d.torus, ⁅(a : L), x⁆ = 0)
    (hy : ∀ a : d.torus, ⁅(a : L), y⁆ = 0) :
    θ ⁅x, y⁆ = ⁅x, y⁆ := by
  obtain ⟨a, ha, hx'⟩ := Submodule.mem_map.mp (satake_centralizer_sub_mem hθ d hx)
  obtain ⟨b, hb, hy'⟩ := Submodule.mem_map.mp (satake_centralizer_sub_mem hθ d hy)
  change (a : L) = x - θ x at hx'
  change (b : L) = y - θ y at hy'
  have heq : θ x = x - a := by rw [hx', sub_sub_cancel]
  have heq' : θ y = y - b := by rw [hy', sub_sub_cancel]
  have hb' : ⁅x, (b : L)⁆ = 0 := by rw [← lie_skew, hx ⟨b, hb⟩, neg_zero]
  have hab : ⁅(a : L), (b : L)⁆ = 0 :=
    d.toral.2 ⟨_, Submodule.mem_map_of_mem ha⟩ ⟨_, Submodule.mem_map_of_mem hb⟩
  rw [θ.map_lie, heq, heq', sub_lie, lie_sub, lie_sub, hb', hy ⟨a, ha⟩, hab,
    sub_zero, sub_self, sub_zero]

private lemma satake_stabilizes_cartan_map {θ : L ≃ₗ⁅ℂ⁆ L} (hθ : Involutive θ)
    (d : SatakeData θ) : d.cartan.map θ.toLieHom = d.cartan := by
  ext x
  rw [LieSubalgebra.mem_map]
  refine ⟨?_, fun hx => ⟨θ x, satake_stabilizes_cartan hθ d hx, hθ x⟩⟩
  rintro ⟨y, hy, rfl⟩
  exact satake_stabilizes_cartan hθ d hy

private lemma satake_fixes_rootSpace_of_vanishes {θ : L ≃ₗ⁅ℂ⁆ L} (hθ : Involutive θ)
    (d : SatakeData θ) :
    letI := d.isCartan
    ∀ (α : Weight ℂ d.cartan L), α.IsNonZero → (∀ a : d.torus, α a = 0) →
      ∀ x ∈ rootSpace d.cartan α, θ x = x := by
  letI := d.isCartan
  intro α hα hvan x hx
  let h := coroot α
  have hH : ∀ a : d.torus, ⁅(a : L), (h : L)⁆ = 0 := fun a =>
    congrArg Subtype.val (trivial_lie_zero d.cartan d.cartan a h)
  have hxZ : ∀ a : d.torus, ⁅(a : L), x⁆ = 0 := by
    intro a
    have hb := lie_eq_smul_of_mem_rootSpace hx (a : d.cartan)
    change ⁅(a : L), x⁆ = α a • x at hb
    rwa [hvan a, zero_smul] at hb
  have hb := satake_fixes_centralizer_bracket hθ d hH hxZ
  have hm := lie_eq_smul_of_mem_rootSpace hx h
  change ⁅(h : L), x⁆ = α h • x at hm
  rw [show α h = 2 from root_apply_coroot hα] at hm
  rw [hm, map_smul] at hb
  exact (smul_right_inj (show (2 : ℂ) ≠ 0 by norm_num)).mp hb

private noncomputable def cartanEquivAlong {H K : LieSubalgebra ℂ L}
    (g : L ≃ₗ⁅ℂ⁆ L) (hg : H.map g.toLieHom = K) : H ≃ₗ[ℂ] K :=
  ((H.equivMapOfInjective g.toLieHom g.injective).toLinearEquiv).trans
    (LinearEquiv.ofEq _ _ (congrArg LieSubalgebra.toSubmodule hg))

private lemma cartanEquivAlong_apply {H K : LieSubalgebra ℂ L}
    (g : L ≃ₗ⁅ℂ⁆ L) (hg : H.map g.toLieHom = K) (h : H) :
    (cartanEquivAlong g hg h : L) = g h := rfl

private lemma rootSpace_transport {H K : LieSubalgebra ℂ L} [H.IsCartanSubalgebra] [K.IsCartanSubalgebra]
    (g : L ≃ₗ⁅ℂ⁆ L) (hg : H.map g.toLieHom = K) (α : Module.Dual ℂ H)
    {x : L} (hx : x ∈ rootSpace H α) :
    g x ∈ rootSpace K (α.comp (cartanEquivAlong g hg).symm.toLinearMap) := by
  apply (mem_genWeightSpace L _ _).mpr
  intro k
  let E := cartanEquivAlong g hg
  let h := E.symm k
  have hh : (k : L) = g h := by
    rw [← E.apply_symm_apply k]
    exact cartanEquivAlong_apply g hg _
  have hb := lie_eq_smul_of_mem_rootSpace hx h
  change ⁅(h : L), x⁆ = α h • x at hb
  have hg₁ : ⁅k, g x⁆ = α h • g x := by
    change ⁅(k : L), g x⁆ = _
    rw [hh, ← g.map_lie, hb, map_smul]
  refine ⟨1, ?_⟩
  simpa only [pow_one, LinearMap.sub_apply, LieModule.toEnd_apply_apply,
    LinearMap.smul_apply, Module.End.one_apply, LinearMap.id_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    sub_eq_zero] using hg₁

private lemma root_eval_along_match {H K : LieSubalgebra ℂ L} [H.IsCartanSubalgebra] [K.IsCartanSubalgebra]
    (b : (rootSystem H).Base) (c : (rootSystem K).Base)
    (f : b.support ≃ c.support)
    (g : L ≃ₗ⁅ℂ⁆ L) (hg : H.map g.toLieHom = K)
    (hf : ∀ i : b.support, g (coroot i.1.1 : L) = (coroot (f i).1.1 : L))
    (hp : ∀ i j : b.support, (rootSystem H).pairing i j = (rootSystem K).pairing (f i) (f j))
    (i : b.support) :
    ((rootSystem K).root (f i)).comp (cartanEquivAlong g hg).toLinearMap =
      (rootSystem H).root i := by
  apply b.toCoweightBasis.ext
  intro j
  rw [RootPairing.Base.toCoweightBasis_apply, rootSystem_coroot_apply]
  have hj : cartanEquivAlong g hg (coroot j.1.1) = coroot (f j).1.1 :=
    Subtype.ext ((cartanEquivAlong_apply g hg _).trans (hf j))
  change (rootSystem K).root (f i) (cartanEquivAlong g hg (coroot j.1.1)) = _
  rw [hj]
  exact (hp i j).symm

private lemma involutive_nat_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ι → ℕ)
    (h : ∀ i k, ∑ j, a i j * a j k = if i = k then 1 else 0) :
    ∃ p : ι → ι, Involutive p ∧ ∀ i j, a i j = if p i = j then 1 else 0 := by
  have mul_zero_off (i k : ι) (hik : i ≠ k) (j : ι) : a i j * a j k = 0 := by
    have hh := h i k
    rw [if_neg hik] at hh
    exact Nat.eq_zero_of_le_zero <| hh ▸
      Finset.single_le_sum (s := Finset.univ) (f := fun j => a i j * a j k)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have row (i : ι) : ∃ j : ι, ∀ k : ι, a i k = if j = k then 1 else 0 := by
    have hh := h i i
    rw [if_pos rfl] at hh
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show ∑ j, a i j * a j i ≠ 0 by rw [hh]; decide)
    have hji : a j i ≠ 0 := fun he => hj (by rw [he, mul_zero])
    have hi (k : ι) (hk : j ≠ k) : a i k = 0 :=
      (mul_eq_zero.mp (mul_zero_off j k hk i)).resolve_left hji
    have hprod : a i j * a j i = 1 := by
      rw [← hh]
      symm
      apply Finset.sum_eq_single j
      · intro k _ hk
        rw [hi k hk.symm, zero_mul]
      · simp
    have hij : a i j = 1 := Nat.eq_one_of_dvd_one ⟨a j i, hprod.symm⟩
    refine ⟨j, fun k => ?_⟩
    by_cases hk : j = k
    · subst k
      rw [if_pos rfl, hij]
    · rw [if_neg hk, hi k hk]
  choose p hp using row
  refine ⟨p, ?_, hp⟩
  intro i
  have hh := h i i
  rw [if_pos rfl, Finset.sum_eq_single (p i)] at hh
  · by_contra hi
    rw [hp i (p i), if_pos rfl, hp (p i) i, if_neg hi, mul_zero] at hh
    exact Nat.zero_ne_one hh
  · intro j _ hj
    rw [hp i j, if_neg hj.symm, zero_mul]
  · simp

private lemma unipotent_eq_id_of_finite_spanning {ι V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Basis ι ℂ V) (R : Set V) (hR : R.Finite) (hb : ∀ i, b i ∈ R)
    (u : V →ₗ[ℂ] V) (huR : MapsTo u R R)
    (hu : ∀ v, u (u v - v) = u v - v) : u = LinearMap.id := by
  letI : Finite R := hR
  apply b.ext
  intro i
  let v := b i
  have hmem (n : ℕ) : u^[n] v ∈ R := huR.iterate n (hb i)
  have hiter (n : ℕ) : u^[n] v = v + n • (u v - v) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply', ih, map_add, map_nsmul, hu, succ_nsmul]
      abel
  obtain ⟨m, n, hne, h⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => (⟨u^[n] v, hmem n⟩ : R))
  have h' : u^[m] v = u^[n] v := congrArg Subtype.val h
  rw [hiter, hiter, add_left_cancel_iff, ← Nat.cast_smul_eq_nsmul ℂ,
    ← Nat.cast_smul_eq_nsmul ℂ, ← sub_eq_zero, ← sub_smul] at h'
  have hscalar : (m : ℂ) - (n : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast hne)
  exact sub_eq_zero.mp ((smul_eq_zero.mp h').resolve_left hscalar)

private noncomputable def dualCartanAction {H K : LieSubalgebra ℂ L}
    (g : L ≃ₗ⁅ℂ⁆ L) (hg : H.map g.toLieHom = K) :
    Module.Dual ℂ H →ₗ[ℂ] Module.Dual ℂ K where
  toFun α := α.comp (cartanEquivAlong g hg).symm.toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma dualCartanAction_eval {H K : LieSubalgebra ℂ L}
    (g : L ≃ₗ⁅ℂ⁆ L) (hg : H.map g.toLieHom = K) (α : Module.Dual ℂ H) (k : K) :
    dualCartanAction g hg α k = α ((cartanEquivAlong g hg).symm k) := rfl

private lemma dualCartanAction_maps_roots {H K : LieSubalgebra ℂ L}
    [H.IsCartanSubalgebra] [K.IsCartanSubalgebra]
    (g : L ≃ₗ⁅ℂ⁆ L) (hg : H.map g.toLieHom = K) :
    MapsTo (dualCartanAction g hg) (range (rootSystem H).root) (range (rootSystem K).root) := by
  rintro _ ⟨i, rfl⟩
  obtain ⟨x, hx, hx0⟩ := i.1.exists_ne_zero
  have hm := rootSpace_transport g hg ((rootSystem H).root i) hx
  let β := dualCartanAction g hg ((rootSystem H).root i)
  let w : Weight ℂ K L := ⟨β, fun hb => hx0 (g.injective
    ((LieSubmodule.eq_bot_iff _).mp hb _ hm |>.trans g.map_zero.symm))⟩
  have hw : (w : Module.Dual ℂ K) = β := by ext; rfl
  have hn : w.IsNonZero := by
    apply Weight.coe_toLinear_ne_zero_iff.mp
    rw [hw]
    intro hb
    have hh : (rootSystem H).root i = 0 := by
      ext h
      have he := LinearMap.congr_fun hb (cartanEquivAlong g hg h)
      simpa [β, dualCartanAction_eval] using he
    exact (Weight.coe_toLinear_ne_zero_iff.mpr (H.isNonZero_coe_root i)) hh
  exact ⟨⟨w, by simpa [LieSubalgebra.root, Weight.IsNonZero] using hn⟩, hw⟩

private lemma cartanEquivAlong_symm_apply_of_involutive {θ : L ≃ₗ⁅ℂ⁆ L}
    (hθ : Involutive θ) (d : SatakeData θ) (h : d.cartan) :
    ((cartanEquivAlong θ (satake_stabilizes_cartan_map hθ d)).symm h : L) = θ h := by
  apply hθ.injective
  rw [hθ]
  exact (cartanEquivAlong_apply θ _ _).symm.trans
    (congrArg Subtype.val ((cartanEquivAlong θ (satake_stabilizes_cartan_map hθ d)).apply_symm_apply h))

private lemma dualCartanAction_satake_involutive {θ : L ≃ₗ⁅ℂ⁆ L}
    (hθ : Involutive θ) (d : SatakeData θ) :
    Involutive (dualCartanAction θ (satake_stabilizes_cartan_map hθ d)) := by
  intro α
  ext h
  simp only [dualCartanAction_eval]
  congr 1
  apply Subtype.ext
  rw [cartanEquivAlong_symm_apply_of_involutive hθ d, cartanEquivAlong_symm_apply_of_involutive hθ d, hθ]

private lemma dualCartanAction_satake_fix_of_vanishes {θ : L ≃ₗ⁅ℂ⁆ L}
    (hθ : Involutive θ) (d : SatakeData θ) (α : Module.Dual ℂ d.cartan)
    (ha : ∀ a : d.torus, α a = 0) :
    dualCartanAction θ (satake_stabilizes_cartan_map hθ d) α = α := by
  letI := d.isCartan
  ext h
  rw [dualCartanAction_eval]
  let h' := (cartanEquivAlong θ (satake_stabilizes_cartan_map hθ d)).symm h
  suffices α (h - h') = 0 by
    rw [map_sub, sub_eq_zero] at this
    exact this.symm
  have hdiff := satake_centralizer_sub_mem hθ d (x := (h : L)) fun a =>
    congrArg Subtype.val (trivial_lie_zero d.cartan d.cartan a h)
  obtain ⟨a, ha', heq⟩ := Submodule.mem_map.mp hdiff
  have he : a = h - h' := Subtype.ext (by
    change (a : L) = (h : L) - (h' : L)
    rwa [cartanEquivAlong_symm_apply_of_involutive hθ d])
  rw [← he]
  exact ha ⟨a, ha'⟩

private lemma dualCartanAction_satake_eval_torus {θ : L ≃ₗ⁅ℂ⁆ L}
    (hθ : Involutive θ) (d : SatakeData θ) (α : Module.Dual ℂ d.cartan) (a : d.torus) :
    dualCartanAction θ (satake_stabilizes_cartan_map hθ d) α a = -α a := by
  rw [dualCartanAction_eval, ← map_neg]
  congr 1
  apply Subtype.ext
  rw [cartanEquivAlong_symm_apply_of_involutive hθ d]
  exact (d.toral.1 ⟨_, Submodule.mem_map_of_mem a.2⟩).1

private lemma satake_signed_positive {θ : L ≃ₗ⁅ℂ⁆ L} (hθ : Involutive θ)
    (d : SatakeData θ) :
    letI := d.isCartan
    ∀ i : d.base.support, d.restrictedRoot i ≠ 0 → ∃ a : d.base.support → ℕ,
      -(dualCartanAction θ (satake_stabilizes_cartan_map hθ d) ((rootSystem d.cartan).root i)) =
        ∑ j, a j • (rootSystem d.cartan).root j := by
  classical
  letI := d.isCartan
  intro i hi
  let R := rootSystem d.cartan
  let T := dualCartanAction θ (satake_stabilizes_cartan_map hθ d)
  have hR : -(T (R.root i)) ∈ range R.root :=
    R.neg_mem_range_root_iff.mpr (dualCartanAction_maps_roots θ _ (mem_range_self _))
  obtain ⟨k, hk⟩ := hR
  obtain ⟨a, _, ha⟩ := d.base.exists_root_eq_sum_nat_or_neg k
  have hsum : (∑ j : d.base.support, a j • R.root j) =
      ∑ j ∈ d.base.support, a j • R.root j :=
    Finset.sum_coe_sort d.base.support (fun j => a j • R.root j)
  rw [← hsum] at ha
  refine ⟨fun j => a j, ?_⟩
  rcases ha with ha | ha
  · exact hk.symm.trans ha
  · exfalso
    obtain ⟨x, hx⟩ := d.compatible
    have hex (j : d.base.support) (hj : d.restrictedRoot j ≠ 0) :
        ∃ y : d.torus, R.root j y ≠ 0 := by
      by_contra! hh
      apply hj
      ext y
      exact hh y
    have hpos : 0 < (R.root i x).re := hx i (hex i hi)
    have hnn (j : d.base.support) : 0 ≤ (R.root j x).re := by
      by_cases hj : d.restrictedRoot j = 0
      · have he : R.root j x = 0 := LinearMap.congr_fun hj x
        simp [he]
      · exact (hx j (hex j hj)).le
    have hh := congrArg (Module.Dual.eval ℂ d.cartan (x : d.cartan)) (hk.symm.trans ha)
    have hval : (∑ j : d.base.support, a j • R.root j) x =
        ∑ j : d.base.support, a j • R.root j x := by
      simpa only [Module.Dual.eval_apply, map_nsmul] using
        map_sum (Module.Dual.eval ℂ d.cartan (x : d.cartan))
          (fun j : d.base.support => a j • R.root j) Finset.univ
    change -T (R.root i) x = -((∑ j : d.base.support, a j • R.root j) x) at hh
    rw [hval, show T (R.root i) x = -R.root i x from
      dualCartanAction_satake_eval_torus hθ d _ x, neg_neg] at hh
    have hnon : 0 ≤ ((∑ j : d.base.support, a j • R.root j x) : ℂ).re := by
      change 0 ≤ Complex.reAddGroupHom (∑ j : d.base.support, a j • R.root j x)
      rw [map_sum Complex.reAddGroupHom]
      exact Finset.sum_nonneg fun j _ => by
        rw [map_nsmul]
        exact nsmul_nonneg (hnn j) _
    rw [hh, Complex.neg_re] at hpos
    linarith

private lemma white_coordinate_product {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℂ V] (b : Basis ι ℂ V) (W : ι → Prop) [DecidablePred W]
    (T : V →ₗ[ℂ] V) (hT : Involutive T) (a : {i // W i} → ι → ℕ)
    (hw : ∀ i, T (b i.1) = ∑ j, a i j • b j)
    (hb : ∀ i, ¬ W i → T (b i) = -b i) :
    ∀ i k : {i // W i}, ∑ j : {i // W i}, a i j.1 * a j k.1 = if i = k then 1 else 0 := by
  classical
  intro i k
  have hcoord (j : ι) : (b.coord k.1) (T (b j)) = if hj : W j then (a ⟨j, hj⟩ k.1 : ℂ) else 0 := by
    split
    · rename_i hj
      rw [hw ⟨j, hj⟩, map_sum]
      simp [map_nsmul, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
    · rename_i hj
      have hne : k.1 ≠ j := fun he => hj (he ▸ k.2)
      rw [hb j hj, map_neg]
      simp [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, hne, Ne.symm hne]
  have h := congrArg (b.coord k.1) (hT (b i.1))
  change b.coord k.1 (T (T (b i.1))) = b.coord k.1 (b i.1) at h
  rw [hw i, map_sum, map_sum] at h
  simp only [map_nsmul, hcoord, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply] at h
  have hsum : ∑ j : ι, a i j • (if hj : W j then (a ⟨j, hj⟩ k.1 : ℂ) else 0) =
      ∑ j : {i // W i}, (a i j.1 : ℂ) * (a j k.1 : ℂ) := by
    have heq : (∑ j : ι, a i j • (if hj : W j then (a ⟨j, hj⟩ k.1 : ℂ) else 0)) =
        (∑ j : {i // W i}, a i j.1 • (if hj : W j.1 then (a ⟨j.1, hj⟩ k.1 : ℂ) else 0)) +
        (∑ j : {i // ¬ W i}, a i j.1 • (if hj : W j.1 then (a ⟨j.1, hj⟩ k.1 : ℂ) else 0)) :=
      (Fintype.sum_subtype_add_sum_subtype W
        (fun j => a i j • (if hj : W j then (a ⟨j, hj⟩ k.1 : ℂ) else 0))).symm
    have hp (j : {i // W i}) : W j.1 := j.2
    have hn (j : {i // ¬ W i}) : ¬ W j.1 := j.2
    simpa only [hp, hn, dite_true, dite_false, Subtype.coe_eta, nsmul_zero,
      nsmul_eq_mul, mul_zero, Finset.sum_const_zero, add_zero] using heq
  rw [hsum] at h
  have heq : i.1 = k.1 ↔ i = k := Subtype.ext_iff.symm
  simp only [heq] at h
  by_cases hij : i = k
  · simp only [if_pos hij] at h ⊢
    exact_mod_cast h
  · simp only [if_neg hij] at h ⊢
    exact_mod_cast h

private lemma satake_arrow_permutation {θ : L ≃ₗ⁅ℂ⁆ L} (hθ : Involutive θ)
    (d : SatakeData θ) :
    letI := d.isCartan
    let b := d.base.toWeightBasis
    let T := -dualCartanAction θ (satake_stabilizes_cartan_map hθ d)
    let W := {i : d.base.support // d.restrictedRoot i ≠ 0}
    letI : DecidableEq W := Classical.decEq W
    ∃ p : W → W, Involutive p ∧
      (∀ i j : W, b.coord j.1 (T (b i.1)) = if p i = j then 1 else 0) ∧
      (∀ i : W, ∀ h : d.cartan, (∀ j, d.restrictedRoot j = 0 → b j h = 0) →
        T (b i.1) h = b (p i).1 h) ∧
      ∀ i j : W, d.arrow i.1 j.1 ↔ i ≠ j ∧ p i = j := by
  classical
  letI := d.isCartan
  let b := d.base.toWeightBasis
  let S := dualCartanAction θ (satake_stabilizes_cartan_map hθ d)
  let T := -S
  let W := {i : d.base.support // d.restrictedRoot i ≠ 0}
  have hT : Involutive T := by
    intro α
    change -S (-S α) = α
    rw [map_neg, neg_neg]
    exact dualCartanAction_satake_involutive hθ d α
  have hb (i : d.base.support) (hi : ¬ d.restrictedRoot i ≠ 0) : T (b i) = -b i := by
    change -S (b i) = -b i
    congr 1
    exact dualCartanAction_satake_fix_of_vanishes hθ d (b i) fun a => by
      rw [RootPairing.Base.toWeightBasis_apply]
      exact LinearMap.congr_fun (not_not.mp hi) a
  have he (i : W) : ∃ a : d.base.support → ℕ, T (b i.1) = ∑ j, a j • b j := by
    simpa only [b, T, S, LinearMap.neg_apply, RootPairing.Base.toWeightBasis_apply] using satake_signed_positive hθ d i.1 i.2
  choose a ha using he
  obtain ⟨p, hp, hmat⟩ := involutive_nat_matrix (fun i j : W => a i j.1)
    (white_coordinate_product b (fun i => d.restrictedRoot i ≠ 0) T hT a ha hb)
  have hcoord (i j : W) : b.coord j.1 (T (b i.1)) = if p i = j then 1 else 0 := by
    rw [ha, map_sum]
    simp only [map_nsmul, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
    rw [Finset.sum_eq_single j.1]
    · rw [if_pos rfl, nsmul_eq_mul, mul_one, hmat i j]
      split <;> simp
    · intro k _ hk
      rw [if_neg hk, nsmul_zero]
    · simp
  have heval (i : W) (h : d.cartan) (hz : ∀ j, d.restrictedRoot j = 0 → b j h = 0) :
      T (b i.1) h = b (p i).1 h := by
    rw [ha]
    change (Module.Dual.eval ℂ d.cartan h) (∑ j, a i j • b j) = _
    rw [map_sum, Finset.sum_eq_single (p i).1]
    · rw [map_nsmul, hmat i (p i), if_pos rfl, one_nsmul]
      rfl
    · intro j _ hj
      by_cases hwhite : d.restrictedRoot j = 0
      · rw [map_nsmul, Module.Dual.eval_apply, hz j hwhite, nsmul_zero]
      · have hne : p i ≠ (⟨j, hwhite⟩ : W) := fun h => hj (congrArg Subtype.val h).symm
        have hj' := hmat i ⟨j, hwhite⟩
        rw [if_neg hne] at hj'
        rw [map_nsmul, hj', zero_nsmul]
    · simp
  refine ⟨p, hp, ?_, heval, fun i j => ?_⟩
  · intro i j
    by_cases h : p i = j
    · simpa only [if_pos h] using hcoord i j
    · simpa only [if_neg h] using hcoord i j
  constructor
  · rintro ⟨hne, _, heq⟩
    refine ⟨fun h => hne (congrArg Subtype.val h), ?_⟩
    have hfix : S (b i.1 - b j.1) = b i.1 - b j.1 :=
      dualCartanAction_satake_fix_of_vanishes hθ d _ fun x => by
        rw [LinearMap.sub_apply, RootPairing.Base.toWeightBasis_apply, RootPairing.Base.toWeightBasis_apply]
        exact sub_eq_zero.mpr (LinearMap.congr_fun heq x)
    have hcv : b.coord j.1 (T (b i.1) - T (b j.1)) =
        b.coord j.1 (b j.1 - b i.1) := by
      rw [← map_sub]
      change b.coord j.1 (-S (b i.1 - b j.1)) = _
      rw [hfix, neg_sub]
    simp only [map_sub, hcoord, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply,
      if_pos rfl, if_neg hne, sub_zero] at hcv
    by_contra h
    rw [if_neg h, zero_sub] at hcv
    split at hcv <;> norm_num at hcv
  · rintro ⟨hne, hij⟩
    refine ⟨fun h => hne (Subtype.ext h), i.2, ?_⟩
    ext x
    change (rootSystem d.cartan).root i.1 x = (rootSystem d.cartan).root j.1 x
    rw [← d.base.toWeightBasis_apply i.1, ← d.base.toWeightBasis_apply j.1]
    have ht := heval i (x : d.cartan) (fun j h => by
      rw [RootPairing.Base.toWeightBasis_apply]
      exact LinearMap.congr_fun h x)
    change -S (b i.1) x = b (p i).1 x at ht
    rwa [show S (b i.1) x = -b i.1 x from dualCartanAction_satake_eval_torus hθ d _ x,
      neg_neg, hij] at ht

private lemma coincide_of_agree_modulo_fixed {ι V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Basis ι ℂ V) (R : Set V) (hR : R.Finite) (hb : ∀ i, b i ∈ R)
    (N : Submodule ℂ V) (S T : V →ₗ[ℂ] V)
    (hS : Involutive S) (hSr : MapsTo S R R) (hTr : MapsTo T R R)
    (hSf : ∀ v ∈ N, S v = v) (hTf : ∀ v ∈ N, T v = v)
    (hmod : ∀ i, T (b i) - S (b i) ∈ N) : S = T := by
  let U := S.comp T
  have hmod' (v : V) : T v - S v ∈ N := by
    have hh : ∀ v : V, v ∈ Submodule.span ℂ (range b) → T v - S v ∈ N := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        exact hmod i
      | zero => simp
      | add x y _ _ hx hy =>
        rw [map_add, map_add, add_sub_add_comm]
        exact N.add_mem hx hy
      | smul c x _ hx =>
        rw [map_smul, map_smul, ← smul_sub]
        exact N.smul_mem c hx
    exact hh v (by rw [b.span_eq]; trivial)
  have hU : U = LinearMap.id := by
    apply unipotent_eq_id_of_finite_spanning b R hR hb U (hSr.comp hTr)
    intro v
    have hh : U v - v = S (T v - S v) := by
      rw [map_sub, hS v]
      rfl
    rw [hh, hSf _ (hmod' v)]
    change S (T (T v - S v)) = _
    rw [hTf _ (hmod' v), hSf _ (hmod' v)]
  ext v
  have hv := congrFun (congrArg DFunLike.coe hU) v
  change S (T v) = v at hv
  rw [← hS (T v), hv]

private lemma mem_span_black_of_white_coord_zero {ι V : Type*} [Fintype ι]
    [AddCommGroup V] [Module ℂ V] (b : Basis ι ℂ V) (W : ι → Prop) (v : V)
    (hw : ∀ i, W i → b.coord i v = 0) :
    v ∈ Submodule.span ℂ (b '' {i | ¬ W i}) := by
  classical
  rw [← b.sum_repr v]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : W i
  · rw [show b.repr v i = 0 from hw i hi, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)

private lemma fixes_span_black_of_fixes_black {ι V : Type*}
    [AddCommGroup V] [Module ℂ V] (b : Basis ι ℂ V) (W : ι → Prop) (S : V →ₗ[ℂ] V)
    (hb : ∀ i, ¬ W i → S (b i) = b i) {v : V} (hv : v ∈ Submodule.span ℂ (b '' {i | ¬ W i})) :
    S v = v := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact hb i hi
  | zero => simp
  | add x y _ _ hx hy => simp [map_add, hx, hy]
  | smul c x _ hx => simp [map_smul, hx]

private lemma liespan_ext {s : Set L} (hs : lieSpan ℂ L s = ⊤)
    {g k : L ≃ₗ⁅ℂ⁆ L} (h : EqOn g k s) : g = k := by
  ext x
  let A : LieSubalgebra ℂ L :=
    { carrier := {x | g x = k x}
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb
        change g a = k a at ha
        change g b = k b at hb
        simp [map_add, ha, hb]
      smul_mem' := by
        intro c a ha
        change g a = k a at ha
        simp [map_smul, ha]
      lie_mem' := by
        intro a b ha hb
        change g a = k a at ha
        change g b = k b at hb
        simp only [mem_setOf_eq, g.map_lie, k.map_lie, ha, hb] }
  have hx : x ∈ lieSpan ℂ L s := by rw [hs]; trivial
  exact (lieSpan_le (K := A)).mpr h hx

private lemma exists_expCartan (h : H) :
    ∃ g : L ≃ₗ⁅ℂ⁆ L, ∀ (α : H → ℂ) (x : L), x ∈ rootSpace H α →
      g x = Complex.exp (α h) • x := by
  classical
  let W := fun α : H → ℂ => (rootSpace H α).toSubmodule
  have hds : DirectSum.IsInternal W := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (LieSubmodule.iSupIndep_toSubmodule.mpr <| iSupIndep_genWeightSpace ℂ H L)
    (LieSubmodule.iSup_toSubmodule_eq_top.mpr <| iSup_genWeightSpace_eq_top ℂ H L)
  letI := hds.chooseDecomposition
  let E (k : H) : L →ₗ[ℂ] L :=
    (DirectSum.toModule ℂ (H → ℂ) L (fun α => Complex.exp (α k) • (W α).subtype)).comp
      (DirectSum.decomposeLinearEquiv W).toLinearMap
  have hE (k : H) (α : H → ℂ) (x : L) (hx : x ∈ rootSpace H α) :
      E k x = Complex.exp (α k) • x := by
    change x ∈ W α at hx
    change DirectSum.toModule ℂ (H → ℂ) L _ (DirectSum.decompose W x) = _
    rw [DirectSum.decompose_of_mem W hx]
    exact DirectSum.toModule_lof ℂ _ _
  have bracket (y z : L) (α β : H → ℂ)
      (hy : y ∈ rootSpace H α) (hz : z ∈ rootSpace H β) :
      E h ⁅y, z⁆ = ⁅E h y, E h z⁆ := by
    have hb := mapsTo_toEnd_genWeightSpace_add_of_mem_rootSpace ℂ L H L α β hy hz
    change ⁅y, z⁆ ∈ rootSpace H (α + β) at hb
    rw [hE h _ _ hb, hE h _ _ hy, hE h _ _ hz, smul_lie, lie_smul, smul_smul,
      Pi.add_apply, Complex.exp_add]
  have hLie (y z : L) : E h ⁅y, z⁆ = ⁅E h y, E h z⁆ := by
    have hy : y ∈ ⨆ α : H → ℂ, rootSpace H α := by rw [iSup_genWeightSpace_eq_top]; trivial
    have hz : z ∈ ⨆ α : H → ℂ, rootSpace H α := by rw [iSup_genWeightSpace_eq_top]; trivial
    induction hy using LieSubmodule.iSup_induction' with
    | mem α y hy =>
      induction hz using LieSubmodule.iSup_induction' with
      | mem β z hz => exact bracket y z α β hy hz
      | zero => simp
      | add _ _ _ _ h h' => simp only [lie_add, map_add, h, h']
    | zero => simp
    | add _ _ _ _ h h' => simp only [add_lie, map_add, h, h']
  have hinv (k : H) (x : L) : E (-k) (E k x) = x := by
    have hx : x ∈ ⨆ α : H → ℂ, rootSpace H α := by rw [iSup_genWeightSpace_eq_top]; trivial
    induction hx using LieSubmodule.iSup_induction' with
    | mem α x hx =>
      by_cases hx0 : x = 0
      · simp [hx0]
      have heval : α (-k) = -α k := by
        let a : Weight ℂ H L :=
          ⟨α, fun hh => hx0 ((LieSubmodule.eq_bot_iff _).mp hh _ hx)⟩
        exact map_neg (a : Module.Dual ℂ H) k
      rw [hE k _ _ hx, map_smul, hE (-k) _ _ hx, heval, smul_smul, ← Complex.exp_add,
        add_neg_cancel, Complex.exp_zero, one_smul]
    | zero => simp
    | add _ _ _ _ h h' => simp only [map_add, h, h']
  let g : L ≃ₗ[ℂ] L := LinearEquiv.ofLinear (E h) (E (-h))
    (by ext x; simpa using hinv (-h) x) (by ext x; exact hinv h x)
  exact ⟨{ g with map_lie' := fun {x y} => hLie x y }, hE h⟩

private lemma exists_cartan_of_root_values (b : (rootSystem H).Base)
    (a : b.support → ℂ) : ∃ h : H, ∀ i : b.support, (rootSystem H).root i h = a i := by
  classical
  let B := b.toWeightBasis
  let D := Module.evalEquiv ℂ H
  let h := D.symm (B.dualBasis.equivFun.symm a)
  refine ⟨h, fun i => ?_⟩
  have he := Module.apply_evalEquiv_symm_apply (R := ℂ) (M := H) (B i) (B.dualBasis.equivFun.symm a)
  have hv := congrFun (B.dualBasis.equivFun.apply_symm_apply a) i
  rw [Basis.dualBasis_equivFun] at hv
  rw [show (rootSystem H).root i = B i from (b.toWeightBasis_apply i).symm]
  exact he.trans hv

private lemma rootSpace_preserved_of_fixes_cartan (g : L ≃ₗ⁅ℂ⁆ L)
    (hg : ∀ h : H, g h = h) (α : H → ℂ) {x : L} (hx : x ∈ rootSpace H α) :
    g x ∈ rootSpace H α := by
  apply (mem_genWeightSpace L _ _).mpr
  intro h
  have hh := lie_eq_smul_of_mem_rootSpace hx h
  change ⁅(h : L), x⁆ = α h • x at hh
  have heq : ⁅h, g x⁆ = α h • g x := by
    change ⁅(h : L), g x⁆ = _
    rw [← hg h, ← g.map_lie]
    rw [hh, map_smul]
  exact ⟨1, by simpa only [pow_one, LinearMap.sub_apply, LieModule.toEnd_apply_apply,
    LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero] using heq⟩

private lemma exists_cartan_log (b : (rootSystem H).Base) (g : L ≃ₗ⁅ℂ⁆ L)
    (hg : ∀ h : H, g h = h) :
    ∃ h : H, (∀ (α : H → ℂ) (x : L), x ∈ rootSpace H α →
        g x = Complex.exp (α h) • x) ∧
      (∀ i : b.support, Complex.log (Complex.exp ((rootSystem H).root i h)) =
        (rootSystem H).root i h) ∧
      ∀ i : b.support, (∀ x ∈ rootSpace H i.1.1, g x = x) → (rootSystem H).root i h = 0 := by
  classical
  obtain ⟨d, _, hd⟩ := exists_basis_of_root_base b (Equiv.refl _)
    b.cartanMatrix b.cartanMatrix_nondegenerate (b.algebraMap_cartanMatrixIn_apply ℤ)
  simp only [Equiv.refl_apply] at hd
  have he (i : b.support) : d.e i ≠ 0 := (d.sl2 i).e_ne_zero
  have hf (i : b.support) : d.f i ≠ 0 := (d.sl2 i).f_ne_zero
  have scalars (i : b.support) :
      ∃ c : ℂ, c ≠ 0 ∧ g (d.e i) = c • d.e i ∧ g (d.f i) = c⁻¹ • d.f i := by
    have hline (α : Weight ℂ H L) (hα : α.IsNonZero) (x : L) (hx : x ∈ rootSpace H α)
        (hx0 : x ≠ 0) : ∃ c : ℂ, g x = c • x := by
      have hx' : (⟨x, hx⟩ : rootSpace H α) ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' ⟨x, hx⟩ hx').mp
        (finrank_rootSpace_eq_one α hα) ⟨g x, rootSpace_preserved_of_fixes_cartan g hg α hx⟩
      exact ⟨c, (congrArg (fun z : rootSpace H α => (z : L)) hc).symm⟩
    have hα := H.isNonZero_coe_root i.1
    have hβ : (-i.1.1 : Weight ℂ H L).IsNonZero := by simpa using hα
    obtain ⟨c, hc⟩ := hline _ hα _ (hd i).2.1 (he i)
    obtain ⟨c', hc'⟩ := hline _ hβ _ (hd i).2.2 (hf i)
    have ht := (d.sl2 i).lie_e_f
    have hcor : g (d.h i) = d.h i := (hd i).1 ▸ hg (coroot i.1.1)
    have hp := congrArg g ht
    rw [g.map_lie, hc, hc', smul_lie, lie_smul, smul_smul, ht, hcor] at hp
    have hp' : (c * c') • d.h i = (1 : ℂ) • d.h i := by simpa using hp
    have hm := (smul_left_inj (d.sl2 i).h_ne_zero).mp hp'
    have hc0 : c ≠ 0 := fun h => by rw [h, zero_mul] at hm; exact zero_ne_one hm
    refine ⟨c, hc0, hc, ?_⟩
    rw [hc', ← inv_mul_cancel_left₀ hc0 c', hm, mul_one]
  choose c hc0 hc hc' using scalars
  obtain ⟨h, hh⟩ := exists_cartan_of_root_values b (fun i => Complex.log (c i))
  obtain ⟨E, hE⟩ := exists_expCartan h
  have heq : g = E := by
    apply liespan_ext d.span_ef
    rintro y (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · have heval : i.1.1 h = Complex.log (c i) := hh i
      rw [hc i, hE _ _ (hd i).2.1, heval, Complex.exp_log (hc0 i)]
    · have heval : (-(i.1.1 : H → ℂ)) h = -Complex.log (c i) := by
        change -i.1.1 h = _
        rw [show i.1.1 h = Complex.log (c i) from hh i]
      rw [hc' i, hE _ _ (hd i).2.2, heval, Complex.exp_neg, Complex.exp_log (hc0 i)]
  refine ⟨h, heq.symm ▸ hE, fun i => by rw [hh, Complex.exp_log (hc0 i)], fun i hi => ?_⟩
  have hp : c i • d.e i = (1 : ℂ) • d.e i := by
    rw [one_smul, ← hc i, hi _ (hd i).2.1]
  rw [hh, (smul_left_inj (he i)).mp hp, Complex.log_one]


private lemma satake_agrees_after_lift {θ τ : L ≃ₗ⁅ℂ⁆ L}
    (hθ : Involutive θ) (hτ : Involutive τ) (d : SatakeData θ) (e : SatakeData τ)
    (f : d.base.support ≃ e.base.support) (g : L ≃ₗ⁅ℂ⁆ L)
    (hgH : d.cartan.map g.toLieHom = e.cartan)
    (hg : letI := d.isCartan; letI := e.isCartan
      ∀ i : d.base.support, g (coroot i.1.1 : L) = (coroot (f i).1.1 : L))
    (hpair : letI := d.isCartan; letI := e.isCartan
      ∀ i j : d.base.support, (rootSystem d.cartan).pairing i j =
        (rootSystem e.cartan).pairing (f i) (f j))
    (hblack : ∀ i : d.base.support, d.restrictedRoot i = 0 ↔ e.restrictedRoot (f i) = 0)
    (harrow : ∀ i j : d.base.support, d.arrow i j ↔ e.arrow (f i) (f j)) :
    let η := (g.trans τ).trans g.symm
    Involutive η ∧ (∀ h : d.cartan, η h = θ h) ∧
      (letI := d.isCartan
        ∀ i : d.base.support, d.restrictedRoot i = 0 →
          ∀ x ∈ rootSpace d.cartan i.1.1, η x = x) := by
  classical
  letI := d.isCartan
  letI := e.isCartan
  let η := (g.trans τ).trans g.symm
  have hη (x : L) : η (η x) = x := by
    change g.symm (τ (g (g.symm (τ (g x))))) = x
    rw [g.apply_symm_apply, hτ, g.symm_apply_apply]
  have hηH : d.cartan.map η.toLieHom = d.cartan := by
    have hm (x : L) (hx : x ∈ d.cartan) : η x ∈ d.cartan := by
      have hxg : g x ∈ e.cartan := by
        rw [← hgH, LieSubalgebra.mem_map]
        exact ⟨x, hx, rfl⟩
      have ht := satake_stabilizes_cartan hτ e hxg
      rw [← hgH, LieSubalgebra.mem_map] at ht
      obtain ⟨y, hy, hey⟩ := ht
      change g.symm (τ (g x)) ∈ d.cartan
      change g y = τ (g x) at hey
      rwa [← hey, g.symm_apply_apply]
    ext x
    rw [LieSubalgebra.mem_map]
    refine ⟨?_, fun hx => ⟨η x, hm _ hx, hη x⟩⟩
    rintro ⟨y, hy, rfl⟩
    exact hm y hy
  let hθH := satake_stabilizes_cartan_map hθ d
  let hτH := satake_stabilizes_cartan_map hτ e
  let S := dualCartanAction θ hθH
  let T := dualCartanAction η hηH
  let U := dualCartanAction τ hτH
  let P := dualCartanAction g hgH
  let E := cartanEquivAlong g hgH
  let A := cartanEquivAlong η hηH
  let B := cartanEquivAlong τ hτH
  let b := d.base.toWeightBasis
  let c := e.base.toWeightBasis
  have hP (i : d.base.support) : P (b i) = c (f i) := by
    apply LinearMap.ext
    intro y
    have hh := LinearMap.congr_fun (root_eval_along_match d.base e.base f g hgH hg hpair i) (E.symm y)
    change (rootSystem e.cartan).root (f i) (E (E.symm y)) =
      (rootSystem d.cartan).root i (E.symm y) at hh
    rw [E.apply_symm_apply] at hh
    change b i (E.symm y) = c (f i) y
    simpa only [b, c, RootPairing.Base.toWeightBasis_apply] using hh.symm
  have hPinj : Injective P := by
    intro α β hab
    apply LinearMap.ext
    intro x
    have hh := LinearMap.congr_fun hab (E x)
    change α (E.symm (E x)) = β (E.symm (E x)) at hh
    rwa [E.symm_apply_apply] at hh
  have hPT (v : Module.Dual ℂ d.cartan) : P (T v) = U (P v) := by
    have hAE (x : d.cartan) : B (E x) = E (A x) := by
      apply Subtype.ext
      simp only [B, A, E, cartanEquivAlong_apply]
      change τ (g x) = g (g.symm (τ (g x)))
      rw [g.apply_symm_apply]
    apply LinearMap.ext
    intro y
    change v (A.symm (E.symm y)) = v (E.symm (B.symm y))
    congr 1
    apply E.injective
    apply B.injective
    calc
      B (E (A.symm (E.symm y))) = y := by
        rw [hAE, A.apply_symm_apply, E.apply_symm_apply]
      _ = B (E (E.symm (B.symm y))) := by
        rw [E.apply_symm_apply, B.apply_symm_apply]
  have hcoord (j : d.base.support) (v : Module.Dual ℂ d.cartan) :
      c.coord (f j) (P v) = b.coord j v := by
    suffices (c.coord (f j)).comp P = b.coord j from LinearMap.congr_fun this v
    apply b.ext
    intro i
    change c.coord (f j) (P (b i)) = b.coord j (b i)
    rw [hP]
    simp only [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, f.injective.eq_iff]
  let W := {i : d.base.support // d.restrictedRoot i ≠ 0}
  let V := {i : e.base.support // e.restrictedRoot i ≠ 0}
  let F : W ≃ V :=
    { toFun := fun i => ⟨f i.1, fun h => i.2 ((hblack i.1).mpr h)⟩
      invFun := fun j => ⟨f.symm j.1, fun h => j.2 (by
        simpa only [f.apply_symm_apply] using (hblack (f.symm j.1)).mp h)⟩
      left_inv := fun i => Subtype.ext (f.symm_apply_apply i.1)
      right_inv := fun j => Subtype.ext (f.apply_symm_apply j.1) }
  obtain ⟨p, _, hpc, _, hpa⟩ := satake_arrow_permutation hθ d
  obtain ⟨q, _, hqc, _, hqa⟩ := satake_arrow_permutation hτ e
  have ha (i j : W) : (i ≠ j ∧ p i = j) ↔ (F i ≠ F j ∧ q (F i) = F j) :=
    (hpa i j).symm.trans ((harrow i.1 j.1).trans (hqa (F i) (F j)))
  have hpq (i : W) : q (F i) = F (p i) := by
    by_cases hi : i = p i
    · by_contra hn
      let j := F.symm (q (F i))
      have hj : F j = q (F i) := F.apply_symm_apply _
      have hne : F i ≠ F j := by
        rw [hj]
        exact Ne.symm (by simpa only [← hi] using hn)
      have hh := (ha i j).mpr ⟨hne, hj.symm⟩
      exact hh.1 (hi.trans hh.2)
    · exact ((ha i (p i)).mp ⟨hi, rfl⟩).2
  have hSb (i : d.base.support) (hi : d.restrictedRoot i = 0) : S (b i) = b i :=
    dualCartanAction_satake_fix_of_vanishes hθ d (b i) fun a => by
      rw [show b i = (rootSystem d.cartan).root i from d.base.toWeightBasis_apply i]
      exact LinearMap.congr_fun hi a
  have hTb (i : d.base.support) (hi : d.restrictedRoot i = 0) : T (b i) = b i := by
    apply hPinj
    rw [hPT, hP]
    apply dualCartanAction_satake_fix_of_vanishes hτ e (c (f i))
    intro a
    rw [show c (f i) = (rootSystem e.cartan).root (f i) from e.base.toWeightBasis_apply (f i)]
    exact LinearMap.congr_fun ((hblack i).mp hi) a
  let N := Submodule.span ℂ (b '' {i | ¬ d.restrictedRoot i ≠ 0})
  have hmod (i : d.base.support) : T (b i) - S (b i) ∈ N := by
    apply mem_span_black_of_white_coord_zero b (fun i => d.restrictedRoot i ≠ 0)
    intro j hj
    by_cases hi : d.restrictedRoot i = 0
    · rw [hTb i hi, hSb i hi, sub_self, map_zero]
    · let iw : W := ⟨i, hi⟩
      let jw : W := ⟨j, hj⟩
      have hsc := hpc iw jw
      have htc := hqc (F iw) (F jw)
      change b.coord j (-S (b i)) = _ at hsc
      change c.coord (f j) (-U (c (f i))) = _ at htc
      have he : c.coord (f j) (-U (c (f i))) = b.coord j (-T (b i)) := by
        rw [← hP i, ← hPT, ← map_neg P, hcoord]
      rw [hpq] at htc
      have hiff : F (p iw) = F jw ↔ p iw = jw := F.injective.eq_iff
      have hh : b.coord j (-T (b i)) = b.coord j (-S (b i)) := by
        by_cases hij : p iw = jw
        · rw [if_pos hij] at hsc
          rw [if_pos (hiff.mpr hij)] at htc
          exact he.symm.trans (htc.trans hsc.symm)
        · rw [if_neg hij] at hsc
          rw [if_neg (fun h => hij (hiff.mp h))] at htc
          exact he.symm.trans (htc.trans hsc.symm)
      rw [map_neg, map_neg, neg_inj] at hh
      rw [map_sub, hh, sub_self]
  have hST : S = T := by
    refine coincide_of_agree_modulo_fixed b (range (rootSystem d.cartan).root) (finite_range _)
      (fun i => ⟨i.1, (d.base.toWeightBasis_apply i).symm⟩) N S T
      (dualCartanAction_satake_involutive hθ d)
      (dualCartanAction_maps_roots θ hθH) (dualCartanAction_maps_roots η hηH) ?_ ?_ hmod
    · intro v hv
      exact fixes_span_black_of_fixes_black b (fun i => d.restrictedRoot i ≠ 0) S
        (fun i hi => hSb i (not_not.mp hi)) hv
    · intro v hv
      exact fixes_span_black_of_fixes_black b (fun i => d.restrictedRoot i ≠ 0) T
        (fun i hi => hTb i (not_not.mp hi)) hv
  refine ⟨hη, ?_, ?_⟩
  · intro x
    let C := cartanEquivAlong θ hθH
    have hh (y : d.cartan) : A.symm y = C.symm y := by
      apply (Module.evalEquiv ℂ d.cartan).injective
      apply LinearMap.ext
      intro v
      change T v y = S v y
      rw [hST]
    have he := congrArg C (hh (A x))
    rw [A.symm_apply_apply, C.apply_symm_apply] at he
    exact (congrArg Subtype.val he).symm
  · intro i hi x hx
    have hx' : x ∈ rootSpace d.cartan (b i) := by
      rw [show b i = (rootSystem d.cartan).root i from d.base.toWeightBasis_apply i]
      exact hx
    have hy := rootSpace_transport g hgH (b i) hx'
    change g x ∈ rootSpace e.cartan (P (b i)) at hy
    rw [hP, show c (f i) = (rootSystem e.cartan).root (f i) from e.base.toWeightBasis_apply (f i)] at hy
    have hfix := satake_fixes_rootSpace_of_vanishes hτ e (f i).1.1
      (e.cartan.isNonZero_coe_root (f i).1) (fun a => LinearMap.congr_fun ((hblack i).mp hi) a) (g x) hy
    change g.symm (τ (g x)) = x
    rw [hfix, g.symm_apply_apply]

private lemma residual_conjugacy {θ η : L ≃ₗ⁅ℂ⁆ L}
    (hθ : Involutive θ) (hη : Involutive η) (d : SatakeData θ)
    (hcartan : ∀ h : d.cartan, η h = θ h)
    (hblack : letI := d.isCartan
      ∀ i : d.base.support, d.restrictedRoot i = 0 →
        ∀ x ∈ rootSpace d.cartan i.1.1, η x = x) :
    ∃ σ : L ≃ₗ⁅ℂ⁆ L, ∀ x : L, σ (θ x) = η (σ x) := by
  classical
  letI := d.isCartan
  let hθH := satake_stabilizes_cartan_map hθ d
  let C := cartanEquivAlong θ hθH
  let S := dualCartanAction θ hθH
  let b := d.base.toWeightBasis
  let δ := θ.trans η
  have hδH (h : d.cartan) : δ h = h := by
    change η (θ h) = h
    rw [← cartanEquivAlong_apply θ hθH h, hcartan, cartanEquivAlong_apply, hθ h]
  obtain ⟨h, hδ, hlog, hvan⟩ := exists_cartan_log d.base δ hδH
  have hprincipal (i : d.base.support) : Complex.log (Complex.exp (b i h)) = b i h := by
    simpa only [b, RootPairing.Base.toWeightBasis_apply] using hlog i
  have hz (i : d.base.support) (hi : d.restrictedRoot i = 0) : b i h = 0 := by
    rw [show b i = (rootSystem d.cartan).root i from d.base.toWeightBasis_apply i]
    apply hvan i
    intro x hx
    change η (θ x) = x
    rw [satake_fixes_rootSpace_of_vanishes hθ d _ (d.cartan.isNonZero_coe_root i.1)
      (fun a => LinearMap.congr_fun hi a) x hx, hblack i hi x hx]
  have hexp (i : d.base.support) :
      Complex.exp (S (b i) h) = (Complex.exp (b i h))⁻¹ := by
    obtain ⟨x, hx, hx0⟩ := i.1.1.exists_ne_zero
    have hx' : x ∈ rootSpace d.cartan (b i) := by
      rw [show b i = (rootSystem d.cartan).root i from d.base.toWeightBasis_apply i]
      exact hx
    have ht := rootSpace_transport θ hθH (b i) hx'
    change θ x ∈ rootSpace d.cartan (S (b i)) at ht
    have he : δ (θ (δ x)) = θ x := by
      change η (θ (θ (η (θ x)))) = θ x
      rw [hθ, hη]
    rw [hδ _ _ hx', map_smul, map_smul, hδ _ _ ht, smul_smul] at he
    have hm : Complex.exp (b i h) * Complex.exp (S (b i) h) = 1 :=
      (smul_left_inj (show θ x ≠ 0 from fun hh => hx0 (θ.injective (hh.trans θ.map_zero.symm)))).mp
        (he.trans (one_smul ℂ (θ x)).symm)
    calc
      _ = (Complex.exp (b i h))⁻¹ * (Complex.exp (b i h) * Complex.exp (S (b i) h)) :=
        (inv_mul_cancel_left₀ (Complex.exp_ne_zero _) _).symm
      _ = _ := by rw [hm, mul_one]
  obtain ⟨p, _, _, hp, _⟩ := satake_arrow_permutation hθ d
  have hanti (i : d.base.support) : S (b i) h = -b i h := by
    by_cases hi : d.restrictedRoot i = 0
    · have hfix := dualCartanAction_satake_fix_of_vanishes hθ d (b i) fun a => by
        rw [show b i = (rootSystem d.cartan).root i from d.base.toWeightBasis_apply i]
        exact LinearMap.congr_fun hi a
      change S (b i) = b i at hfix
      rw [hfix, hz i hi, neg_zero]
    · let j := p ⟨i, hi⟩
      have he := hp ⟨i, hi⟩ h hz
      change -S (b i) h = b j.1 h at he
      have he' : S (b i) h = -b j.1 h := by
        rw [← he, neg_neg]
      -- Compare the exponentials before taking principal logarithms.
      have hji : b j.1 h = b i h := by
        have hh := hexp i
        rw [he', Complex.exp_neg] at hh
        have hh' := congrArg Complex.log (inv_injective hh)
        rwa [hprincipal, hprincipal] at hh'
      rw [he', hji]
  have hC : C.symm h = -h := by
    apply (Module.evalEquiv ℂ d.cartan).injective
    apply b.ext
    intro i
    change S (b i) h = b i (-h)
    rw [map_neg, hanti]
  let k : d.cartan := (2 : ℂ)⁻¹ • h
  obtain ⟨σ, hσ⟩ := exists_expCartan k
  refine ⟨σ, fun x => ?_⟩
  have hx : x ∈ ⨆ α : d.cartan → ℂ, rootSpace d.cartan α := by
    rw [iSup_genWeightSpace_eq_top]
    trivial
  induction hx using LieSubmodule.iSup_induction' with
  | mem α x hx =>
    by_cases hx0 : x = 0
    · simp [hx0]
    let a : Weight ℂ d.cartan L :=
      ⟨α, fun hh => hx0 ((LieSubmodule.eq_bot_iff _).mp hh _ hx)⟩
    let β := S (a : Module.Dual ℂ d.cartan)
    have ht : θ x ∈ rootSpace d.cartan β := rootSpace_transport θ hθH _ hx
    have hβ : β h = -(a : Module.Dual ℂ d.cartan) h := by
      change (a : Module.Dual ℂ d.cartan) (C.symm h) = _
      rw [hC, map_neg]
    have hk : β k = α k + β h := by
      change β ((2 : ℂ)⁻¹ • h) = (a : Module.Dual ℂ d.cartan) ((2 : ℂ)⁻¹ • h) + β h
      rw [map_smul, map_smul, hβ, smul_eq_mul, smul_eq_mul]
      ring
    have he : η (θ (θ x)) = Complex.exp (β h) • θ x := hδ _ _ ht
    rw [hθ] at he
    calc
      σ (θ x) = Complex.exp (β k) • θ x := hσ _ _ ht
      _ = Complex.exp (α k + β h) • θ x := by rw [hk]
      _ = η (σ x) := by rw [Complex.exp_add, mul_smul, hσ _ _ hx, map_smul η, he]
  | zero => simp
  | add _ _ _ _ hx hy => simp only [map_add, hx, hy]

end OMA.S_mo_275447.Work

open OMA.S_mo_275447 OMA.S_mo_275447.Work in
theorem OMA.solution : type_of% @OMA.S_mo_275447.main := by
  intro L _ _ _ _ θ τ hθ hτ h
  obtain ⟨d, e, f, hpair, hblack, harrow⟩ := h
  letI := d.isCartan
  letI := e.isCartan
  obtain ⟨g, hgH, hg⟩ := lift_root_base_match d.base e.base f hpair
  obtain ⟨hη, hcartan, hroots⟩ :=
    satake_agrees_after_lift hθ.2 hτ.2 d e f g hgH hg hpair hblack harrow
  obtain ⟨s, hs⟩ := residual_conjugacy hθ.2 hη d hcartan hroots
  let σ := s.trans g
  refine ⟨σ, ?_⟩
  ext x
  have hh := congrArg g (hs (σ.symm x))
  change σ (θ (σ.symm x)) = g (g.symm (τ (σ (σ.symm x)))) at hh
  rw [g.apply_symm_apply, σ.apply_symm_apply] at hh
  exact hh.symm
