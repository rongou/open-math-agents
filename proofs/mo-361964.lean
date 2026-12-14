import OMAStatements.S_mo_361964

open OMA.S_mo_361964 CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u v w

namespace OMA.P_mo_361964

lemma adm (A : CommRingCat.{u}) : IsAdmissible A ⊥ := by
  letI : UniformSpace A := ⊥
  haveI : DiscreteUniformity A := inferInstance
  haveI : DiscreteTopology A := inferInstance
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · infer_instance
  · infer_instance
  · rw [IsUniformAddGroup.rightUniformSpace_eq]
    infer_instance
  · intro U hU h0
    exact ⟨⊥, isOpen_discrete _, by simpa using h0⟩
  · exact ⟨⊥, isOpen_discrete _, fun J _ => ⟨1, by simp⟩⟩

abbrev k := ULift.{u} (ZMod 2)
abbrev K := CommRingCat.of k.{u}
abbrev N := ULift.{u} ℕ
abbrev P := CommRingCat.of (N.{u} → k.{u})
abbrev J0 := (Finset ℕ)ᵒᵖ
instance : Category.{0} (ULift.{v} J0) := uliftCategory _
abbrev J := ULiftHom.{w} (ULift.{v} J0)
abbrev idx (j : J.{v,w}) : Finset ℕ := j.objDown.down.unop
abbrev ix (s : Finset ℕ) : J.{v,w} := ULiftHom.objUp (ULift.up (op s))
abbrev D : J.{v,w} ⥤ CommRingCat.{u} where
  obj j := CommRingCat.of (ULift.{u} (idx j) → k.{u})
  map f := CommRingCat.ofHom (RingHom.pi fun i => Pi.evalRingHom _ ⟨⟨i.down, leOfHom f.down.unop i.down.property⟩⟩)
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev c : Cone D.{u,v,w} where
  pt := P.{u}
  π := { app j := CommRingCat.ofHom (RingHom.pi fun i => Pi.evalRingHom _ (ULift.up i.down.val))
         naturality := by intros; rfl }

def coord (b : Cone D.{u,v,w}) (n : ℕ) : b.pt →+* k.{u} :=
  (Pi.evalRingHom _ ⟨⟨n, Finset.mem_singleton_self n⟩⟩).comp (b.π.app (ix {n})).hom

lemma coord_eq (b : Cone D.{u,v,w}) (j : J.{v,w}) (i : idx j) (a : b.pt) :
    coord b i.val a = (b.π.app j).hom a ⟨i⟩ := by
  let f : j ⟶ ix ({i.val} : Finset ℕ) := ⟨(homOfLE (Finset.singleton_subset_iff.mpr i.property)).op⟩
  have e := b.w f
  exact (congrArg (fun g : b.pt ⟶ D.{u,v,w}.obj (ix.{v,w} {i.val}) => g.hom a ⟨⟨i.val, Finset.mem_singleton_self _⟩⟩) e).symm

lemma lim : IsAdmissibleLimit c.{u,v,w} ⊥ := by
  refine ⟨adm _, fun j V => by trivial, ?_⟩
  intro b tb hb hp
  letI : TopologicalSpace b.pt := tb
  letI : IsTopologicalRing b.pt := hb.topologicalRing
  letI : TopologicalSpace P.{u} := ⊥
  letI : DiscreteTopology P.{u} := ⟨rfl⟩
  let g : b.pt ⟶ P.{u} := CommRingCat.ofHom (RingHom.pi (fun n => coord b n.down))
  obtain ⟨I, hI, hpow⟩ := hb.idealOfDefinition
  have hk : ∀ a ∈ I, g.hom a = 0 := by
    intro a ha
    funext n
    let q := coord b n.down
    have ho : IsOpen (RingHom.ker q : Set b.pt) := by
      exact hp (ix {n.down}) {z | z ⟨⟨n.down, Finset.mem_singleton_self n.down⟩⟩ = 0}
    obtain ⟨m, hm⟩ := hpow (RingHom.ker q) ho
    have hmem := hm (Ideal.pow_mem_pow ha m)
    change q (a ^ m) = 0 at hmem
    rw [map_pow] at hmem
    exact eq_zero_of_pow_eq_zero hmem
  have hg : Continuous g.hom := by
    apply continuous_of_continuousAt_zero g.hom.toAddMonoidHom
    rw [ContinuousAt, map_zero, nhds_discrete P.{u}, Filter.tendsto_pure]
    exact Filter.mem_of_superset (hI.mem_nhds I.zero_mem) (fun a ha => hk a ha)
  refine ⟨g, ⟨hg, ?_⟩, ?_⟩
  · intro j
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    funext i
    exact coord_eq b j i.down a
  · intro f hf
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    funext n
    exact congrArg (fun k : b.pt ⟶ D.{u,v,w}.obj (ix.{v,w} {n.down}) => k.hom a ⟨⟨n.down, Finset.mem_singleton_self n.down⟩⟩) (hf.2 (ix {n.down}))

noncomputable abbrev X : Scheme.{u} := ∐ (fun _ : N.{u} => Spec K.{u})
noncomputable abbrev σ : X.{u} ⟶ Spec P.{u} := sigmaSpec (fun _ : N.{u} => K.{u})
noncomputable abbrev F : AffinePresheaf.{u} where
  obj R := Spec R ⟶ X.{u}
  map f := ↾fun g => Spec.map f ≫ g
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro g
    change Spec.map (𝟙 _) ≫ g = g
    simp
  map_comp _ _ := by
    apply ConcreteCategory.hom_ext
    intro g
    change Spec.map (_ ≫ _) ≫ g = _ ≫ _ ≫ g
    rw [Spec.map_comp, Category.assoc]

noncomputable def chart (n : N.{u}) : Spf K.{u} ⊥ ⟶ F.{u} where
  app R := ↾fun f => Spec.map f.val ≫ Sigma.ι (fun _ : N.{u} => Spec K.{u}) n
  naturality := by
    intro R S f
    apply ConcreteCategory.hom_ext
    intro g
    change Spec.map (g.val ≫ f) ≫ _ = Spec.map f ≫ Spec.map g.val ≫ _
    rw [Spec.map_comp, Category.assoc]

lemma chart_pull (n : N.{u}) (R : CommRingCat.{u}) (x : Spec R ⟶ X.{u}) :
    OpenPullback (chart n) x (x ⁻¹' Set.range (Sigma.ι (fun _ : N.{u} => Spec K.{u}) n)) := by
  let i := Sigma.ι (fun _ : N.{u} => Spec K.{u}) n
  refine ⟨i.isOpenEmbedding.isOpen_range.preimage x.continuous, ?_⟩
  intro S f
  constructor
  · rintro ⟨g, hg⟩ p ⟨q, rfl⟩
    exact ⟨Spec.map g.val q, by
      have h := congrArg (fun k : Spec S ⟶ X.{u} => k q) hg
      exact h⟩
  · intro h
    have h' : Set.range (Spec.map f ≫ x) ⊆ Set.range i := by
      rintro _ ⟨q, rfl⟩
      exact h ⟨q, rfl⟩
    let l := IsOpenImmersion.lift i (Spec.map f ≫ x) h'
    refine ⟨⟨Spec.preimage l, fun V => by trivial⟩, ?_⟩
    change Spec.map (Spec.preimage l) ≫ i = _
    rw [Spec.map_preimage, IsOpenImmersion.lift_fac]
    rfl

lemma formal : IsFormalScheme F.{u} := by
  constructor
  · haveI : Scheme.Spec.{u}.IsCoverDense Scheme.zariskiTopology := by
      constructor
      intro Y
      apply Scheme.zariskiTopology.superset_covering _ Y.affineCover.mem_grothendieckTopology
      rintro Z _ ⟨W, f, g, hg, rfl⟩
      cases hg
      exact ⟨⟨op _, f, _, rfl⟩⟩
    rw [isSheaf_iff_isSheaf_of_type]
    change Presieve.IsSheaf affineZariski (Scheme.Spec.op ⋙ yoneda.obj X.{u})
    exact Scheme.Spec.op_comp_isSheaf_of_isSheaf_type affineZariski
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (J := Scheme.zariskiTopology) (yoneda.obj X.{u}))
  · intro R x p
    change Spec R ⟶ X.{u} at x
    obtain ⟨n, q, hq⟩ := (sigmaOpenCover (fun _ : N.{u} => Spec K.{u})).exists_eq (x p)
    have hm : x p ∈ Set.range (Sigma.ι (fun _ : N.{u} => Spec K.{u}) n) := ⟨q, hq⟩
    refine ⟨K.{u}, ⊥, chart n, _, adm _, ⟨?_, fun S y => ⟨_, chart_pull n S y⟩⟩, chart_pull n R x, hm⟩
    intro S a b hab
    apply Subtype.ext
    apply Spec.map_injective
    exact (cancel_mono (Sigma.ι (fun _ : N.{u} => Spec K.{u}) n)).mp hab

noncomputable def leg (j : J.{v,w}) : Spec (D.{u,v,w}.obj j) ⟶ X.{u} :=
  inv (sigmaSpec (fun _ : ULift.{u} (idx j) => K.{u})) ≫
    Sigma.desc (fun i : ULift.{u} (idx j) => Sigma.ι (fun _ : N.{u} => Spec K.{u}) (ULift.up i.down.val))

lemma leg_comp (j : J.{v,w}) : leg.{u,v,w} j ≫ σ = Spec.map (c.{u,v,w}.π.app j) := by
  apply (cancel_epi (sigmaSpec (fun _ : ULift.{u} (idx j) => K.{u}))).mp
  simp only [leg, Category.assoc, IsIso.hom_inv_id_assoc]
  apply Sigma.hom_ext
  intro i
  simp only [Category.assoc, Sigma.ι_desc_assoc, ι_sigmaSpec, ι_sigmaSpec_assoc, ← Spec.map_comp]
  rfl

noncomputable abbrev s : Cocone (D.{u,v,w}.op ⋙ coyoneda) where
  pt := F.{u}
  ι := { app j := (coyonedaEquiv (F := F.{u}) (X := D.obj j.unop)).symm (leg j.unop)
         naturality := by
           intro i j f
           apply NatTrans.ext
           funext R
           apply ConcreteCategory.hom_ext
           intro g
           change Spec.map (D.map f.unop ≫ g) ≫ leg j.unop = Spec.map g ≫ leg i.unop
           rw [Spec.map_comp, Category.assoc]
           congr 1
           apply (cancel_mono σ.{u}).mp
           rw [Category.assoc, leg_comp, leg_comp, ← Spec.map_comp, c.w f.unop] }

end OMA.P_mo_361964

open OMA.P_mo_361964

theorem counterexample : ¬ (type_of% @OMA.S_mo_361964.main.{u,v,w}) := by
  intro h
  obtain ⟨f, hf, -⟩ := h J.{v,w} D.{u,v,w} c.{u,v,w} ⊥ lim s formal
  let x : Spec P.{u} ⟶ X.{u} := f.app P.{u} ⟨𝟙 _, fun V => by trivial⟩
  have hx (j : J.{v,w}) : Spec.map (c.π.app j) ≫ x = leg j := by
    have e := congrArg (fun t => coyonedaEquiv t) (hf (op j))
    rw [coyonedaEquiv_comp, spectrumLeg, Equiv.apply_symm_apply] at e
    change f.app (D.obj j) ⟨c.π.app j, _⟩ = leg j at e
    have nat := ConcreteCategory.congr_hom (f.naturality (c.π.app j))
      (⟨𝟙 _, fun V => by trivial⟩ : (Spf P.{u} ⊥).obj P.{u})
    change f.app (D.obj j) ⟨𝟙 _ ≫ c.π.app j, _⟩ = Spec.map (c.π.app j) ≫ x at nat
    simp only [Category.id_comp] at nat
    exact nat.symm.trans e
  have hi : x ≫ σ = 𝟙 _ := by
    let r := Spec.preimage (x ≫ σ)
    have hr (j : J.{v,w}) : r ≫ c.π.app j = c.π.app j := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_preimage, ← Category.assoc, hx, leg_comp]
    have he : r = 𝟙 _ := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro a
      funext n
      exact congrArg (fun k : P.{u} ⟶ D.{u,v,w}.obj (ix.{v,w} {n.down}) => k.hom a ⟨⟨n.down, Finset.mem_singleton_self n.down⟩⟩) (hr (ix {n.down}))
    rw [← Spec.map_preimage (x ≫ σ), ← show r = Spec.preimage (x ≫ σ) from rfl, he, Spec.map_id]
  have hj : σ ≫ x = 𝟙 _ := by
    apply (cancel_mono σ.{u}).mp
    rw [Category.assoc, hi, Category.comp_id, Category.id_comp]
  have hs : Function.Surjective x := fun p => ⟨σ p, by
    exact congrArg (fun g : X.{u} ⟶ X.{u} => g p) hj⟩
  haveI : CompactSpace X.{u} := hs.compactSpace x.continuous
  let U : N.{u} → Set X.{u} := fun n => Set.range (Sigma.ι (fun _ : N.{u} => Spec K.{u}) n)
  have hU : (Set.univ : Set X.{u}) ⊆ ⋃ n, U n := by
    exact (sigmaOpenCover (fun _ : N.{u} => Spec K.{u})).iUnion_range.symm.le
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U
    (fun n => (Sigma.ι (fun _ : N.{u} => Spec K.{u}) n).isOpenEmbedding.isOpen_range) hU
  obtain ⟨n, hn⟩ := Set.infinite_univ.exists_notMem_finset t
  let p : PrimeSpectrum K.{u} := ⟨⊥, Ideal.bot_prime⟩
  have hm := ht (Set.mem_univ ((Sigma.ι (fun _ : N.{u} => Spec K.{u}) n) p))
  obtain ⟨m, hm, q, hq⟩ := Set.mem_iUnion₂.mp hm
  have e := (sigmaι_eq_iff (fun _ : N.{u} => Spec K.{u}) m n q p).mp hq
  have emn : m = n := congrArg Sigma.fst e
  exact hn.2 (emn ▸ hm)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_361964.main) := counterexample
