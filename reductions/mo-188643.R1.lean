import OMAStatements.S_mo_188643

/-!
The finite criterion asks whether the finite p-groups of uniformly bounded subgroup rank
generate the pseudovariety of all finite p-groups. A section is a quotient of a subgroup.

The open-normal refinement in the converse adapts Mathlib's
`ProfiniteGrp.closedSubgroup_eq_sInf_open`.
-/

namespace OMA.R_mo_188643_R1

open OMA.S_mo_188643
open Filter Set Topology
open scoped Pointwise

universe u v

/-- Every subgroup admits a generating set of size at most `k`. -/
private def AlgebraicRankLE (k : ℕ) (P : Type u) [Group P] : Prop :=
  ∀ H : Subgroup P, ∃ s : Finset H, s.card ≤ k ∧ Subgroup.closure (s : Set H) = ⊤

/-- Every finite p-group is a quotient of a subgroup of a finite product of bounded-rank
finite p-groups. -/
private def FiniteSections (p k : ℕ) : Prop :=
  ∀ (Q : Type u) [Group Q] [Finite Q], IsPGroup p Q →
    ∃ (m : ℕ) (P : Fin m → Type u) (_groups : ∀ j, Group (P j)),
      ∃ _ : ∀ j, Finite (P j),
      (∀ j, IsPGroup p (P j) ∧ AlgebraicRankLE k (P j)) ∧
        ∃ (L : Subgroup (∀ j, P j)) (q : L →* Q), Function.Surjective q

private theorem finiteProP {p : ℕ} [Fact p.Prime] {P : Type u} [Group P] [Finite P]
    [TopologicalSpace P] [DiscreteTopology P] (hp : IsPGroup p P) : IsProP p P := by
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  intro N hN _
  let := hN
  exact (hp.to_quotient N).exists_card_eq

private theorem piPGroup {p m : ℕ} {P : Fin m → Type u} [∀ j, Group (P j)]
    (hp : ∀ j, IsPGroup p (P j)) : IsPGroup p (∀ j, P j) := by
  classical
  intro x
  choose n hn using fun j => hp j (x j)
  refine ⟨∑ j, n j, ?_⟩
  ext j
  change x j ^ p ^ (∑ j, n j) = 1
  have hle : n j ≤ ∑ i, n i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  rw [hd, pow_add p, pow_mul, hn j, one_pow]

private theorem rankOfInjection {k : ℕ} {A : Type u} {B : Type v} [Group A] [Group B]
    (i : A →* B) (hi : Function.Injective i) (h : AlgebraicRankLE k B) :
    AlgebraicRankLE k A := by
  classical
  intro K
  let f := i.subgroupMap K
  let e : K ≃* K.map i := MulEquiv.ofBijective f
    ⟨fun a b hab => Subtype.ext (hi (congrArg Subtype.val hab)), i.subgroupMap_surjective K⟩
  obtain ⟨s, hs, hgen⟩ := h (K.map i)
  refine ⟨s.map e.symm.toEquiv.toEmbedding, by simpa using hs, ?_⟩
  rw [Finset.coe_map]
  change Subgroup.closure (Set.image (⇑e.symm.toMonoidHom) (s : Set (K.map i))) = ⊤
  rw [← e.symm.toMonoidHom.map_closure, hgen, Subgroup.map_top_of_surjective _ e.symm.surjective]

private theorem liftFiniteSections {p k : ℕ} (h : FiniteSections.{0} p k) :
    FiniteSections.{u} p k := by
  intro Q _ _ hQ
  letI := Fintype.ofFinite Q
  let : Small.{0} Q := Small.mk' (Fintype.equivFin Q)
  let eQ : Shrink.{0} Q ≃* Q := Shrink.mulEquiv
  obtain ⟨m, P, _, _, hP, L, q, hq⟩ :=
    h (Shrink.{0} Q) (hQ.of_injective eQ.toMonoidHom eQ.injective)
  let P' (j : Fin m) : Type u := ULift.{u} (P j)
  let e : (∀ j, P' j) ≃* (∀ j, P j) := MulEquiv.piCongrRight fun _ => MulEquiv.ulift
  let eL := e.symm.subgroupMap L
  refine ⟨m, P', fun _ => inferInstance, fun _ => inferInstance, ?_, L.map e.symm.toMonoidHom,
    eQ.toMonoidHom.comp (q.comp eL.symm.toMonoidHom),
    eQ.surjective.comp (hq.comp eL.symm.surjective)⟩
  intro j
  let ej : P' j ≃* P j := MulEquiv.ulift
  exact ⟨(hP j).1.of_injective ej.toMonoidHom ej.injective,
    rankOfInjection ej.toMonoidHom ej.injective (hP j).2⟩

private theorem rankOfAlgebraicRank {k : ℕ} {P : Type u} [Group P] [TopologicalSpace P]
    [IsTopologicalGroup P] (h : AlgebraicRankLE k P) :
    ClosedSubgroupRankLE k P := by
  intro K _
  obtain ⟨s, hs, hgen⟩ := h K
  refine ⟨s, hs, ?_⟩
  rw [hgen]
  exact le_antisymm le_top (Subgroup.le_topologicalClosure ⊤)

private theorem separate {p k : ℕ} [Fact p.Prime] {F : Type u} [Group F]
    [TopologicalSpace F] [IsTopologicalGroup F] (hF : IsProP p F) (hfree : IsFreeProP p F)
    (hsection : FiniteSections.{u} p k)
    (x : F) (hx : x ≠ 1) :
    ∃ (N : Subgroup F) (hN : N.Normal), IsOpen (N : Set F) ∧ x ∉ N ∧
      QuotientClosedSubgroupRankLE k N hN := by
  classical
  let := hF.compact
  let := hF.t2
  let := hF.totallyDisconnected
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (U := ({x} : Set F)ᶜ) isClosed_singleton.isOpen_compl (by simpa [eq_comm] using hx)
  let Q := F ⧸ V.toSubgroup
  have hxV : x ∉ V.toSubgroup := fun h => (hV h) rfl
  obtain ⟨n, hn⟩ := hF.index_open_normal V.toSubgroup inferInstance V.isOpen
  let : Finite Q := Subgroup.finiteIndex_iff_finite_quotient.mp
    (Subgroup.finiteIndex_iff.mpr (hn ▸ pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  let : DiscreteTopology Q := QuotientGroup.discreteTopology V.isOpen
  have hpQ : IsPGroup p Q := IsPGroup.of_card hn
  obtain ⟨m, P, groups, finite, hp, L, q, hq⟩ := hsection Q hpQ
  let : TopologicalSpace L := ⊥
  let : DiscreteTopology L := ⟨rfl⟩
  let : IsTopologicalGroup L := ⟨⟩
  have hpL : IsPGroup p L := (piPGroup fun j => (hp j).1).to_subgroup L
  obtain ⟨b, hb, _, universal⟩ := hfree
  let π : F →* Q := QuotientGroup.mk' V.toSubgroup
  choose lift hlift using hq
  let y : ℕ → L := fun i => if π (b i) = 1 then 1 else lift (π (b i))
  have hy (i : ℕ) : q (y i) = π (b i) := by
    by_cases h : π (b i) = 1 <;> simp [y, h, hlift]
  have hπ : Continuous π := QuotientGroup.continuous_mk
  have hbq : Tendsto (fun i => π (b i)) atTop (𝓝 (1 : Q)) := by
    change Tendsto ((π : F → Q) ∘ b) atTop (𝓝 (1 : Q))
    simpa only [map_one] using hπ.continuousAt.tendsto.comp hb
  have hy' : Tendsto y atTop (𝓝 (1 : L)) := by
    rw [nhds_discrete] at hbq ⊢
    apply tendsto_pure.mpr
    filter_upwards [tendsto_pure.mp hbq] with i hi
    simp [y, hi]
  obtain ⟨f, ⟨hf, hfb⟩, _⟩ := universal L (finiteProP hpL) y hy'
  have hqcont : Continuous q := continuous_of_discreteTopology
  have hcomp : q.comp f = π := by
    obtain ⟨g, _, hunique⟩ := universal Q (finiteProP hpQ) (fun i => π (b i)) hbq
    exact (hunique _ ⟨hqcont.comp hf, fun i => by simp [hfb, hy]⟩).trans
      (hunique _ ⟨QuotientGroup.continuous_mk, fun _ => rfl⟩).symm
  have hfx : f x ≠ 1 := by
    intro he
    apply hxV
    apply (QuotientGroup.eq_one_iff x).mp
    change π x = 1
    rw [← hcomp]
    simp [he]
  have hex : ∃ j, (f x : ∀ j, P j) j ≠ 1 := by
    by_contra! hn
    exact hfx (Subtype.ext (funext hn))
  obtain ⟨j, hj⟩ := hex
  let f₀ : F →* P j := (Pi.evalMonoidHom P j).comp (L.subtype.comp f)
  let N := f₀.ker
  let : TopologicalSpace (P j) := ⊥
  let : DiscreteTopology (P j) := ⟨rfl⟩
  have hjcont : Continuous (fun z : L => (z : ∀ i, P i) j) := continuous_of_discreteTopology
  have hf₀ : Continuous f₀ := hjcont.comp hf
  have hNOpen : IsOpen (N : Set F) := (isOpen_discrete ({1} : Set (P j))).preimage hf₀
  refine ⟨N, inferInstance, hNOpen, hj, ?_⟩
  let e : F ⧸ N ≃* f₀.range := QuotientGroup.quotientKerEquivRange f₀
  exact rankOfAlgebraicRank (rankOfInjection (f₀.range.subtype.comp e.toMonoidHom)
    (Subtype.val_injective.comp e.injective) (hp j).2)

private theorem rankOfDiscreteQuotient {k : ℕ} {A B : Type u} [Group A] [Group B]
    [TopologicalSpace A] [TopologicalSpace B] [DiscreteTopology B] [IsTopologicalGroup A]
    [IsTopologicalGroup B] (f : A →* B) (hf : Continuous f) (hsurj : Function.Surjective f)
    (hr : ClosedSubgroupRankLE k A) : AlgebraicRankLE k B := by
  classical
  intro K
  let L := K.comap f
  let g : L →* K := (f.comp L.subtype).codRestrict K fun a => a.2
  have hg : Continuous g := (hf.comp continuous_subtype_val).subtype_mk _
  have hgs : Function.Surjective g := by
    intro x
    obtain ⟨a, ha⟩ := hsurj x
    have haL : a ∈ L := by
      change f a ∈ K
      rw [ha]
      exact x.2
    exact ⟨⟨a, haL⟩, Subtype.ext ha⟩
  obtain ⟨s, hs, hgen⟩ := hr L ((isClosed_discrete (K : Set B)).preimage hf)
  refine ⟨s.image g, (Finset.card_image_le).trans hs, ?_⟩
  have htop := hgs.denseRange.topologicalClosure_map_subgroup hg hgen
  rw [Finset.coe_image, ← MonoidHom.map_closure]
  apply top_unique
  rw [← htop]
  exact Subgroup.topologicalClosure_minimal _ le_rfl (isClosed_discrete _)

private theorem refineClosed {p k : ℕ} [Fact p.Prime] {F : Type u} [Group F]
    [TopologicalSpace F] [IsTopologicalGroup F] (hF : IsProP p F)
    (N : Subgroup F) [N.Normal] (hN : IsClosed (N : Set F))
    (hr : QuotientClosedSubgroupRankLE k N inferInstance) {x : F} (hx : x ∉ N) :
    ∃ (M : OpenNormalSubgroup F), x ∉ M ∧ AlgebraicRankLE k (F ⧸ M.toSubgroup) := by
  let := hF.compact
  let := hF.t2
  let := hF.totallyDisconnected
  let U : Set F := (x • (N : Set F))ᶜ
  have hU : IsOpen U := ((Homeomorph.mulLeft x).isClosedMap _ hN).isOpen_compl
  have h1 : 1 ∈ U := by
    refine Set.mem_compl (fun ⟨a, ha, (he : x * a = 1)⟩ => hx ?_)
    rw [← inv_eq_iff_mul_eq_one] at he
    exact inv_mem_iff.mp (he ▸ ha)
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU h1
  let M : OpenNormalSubgroup F :=
    { toSubgroup := W.toSubgroup ⊔ N
      isOpen' := Subgroup.isOpen_mono le_sup_left W.isOpen }
  have hxM : x ∉ M := by
    intro h
    obtain ⟨a, ha, b, hb, he⟩ := Subgroup.mem_sup_of_normal_left.mp
      (show x ∈ W.toSubgroup ⊔ N from h)
    rw [← eq_mul_inv_iff_mul_eq] at he
    exact hW (he ▸ ha) (mem_leftCoset x (inv_mem_iff.mpr hb))
  have hle : N ≤ M.toSubgroup.comap (MonoidHom.id F) := le_sup_right
  let f := QuotientGroup.map N M.toSubgroup (MonoidHom.id F) hle
  have hf : Continuous f := (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr
    (QuotientGroup.continuous_mk (N := M.toSubgroup))
  have hfs : Function.Surjective f := QuotientGroup.map_surjective_of_surjective N _ _
    QuotientGroup.mk_surjective hle
  let : DiscreteTopology (F ⧸ M.toSubgroup) := QuotientGroup.discreteTopology M.isOpen
  exact ⟨M, hxM, rankOfDiscreteQuotient f hf hfs hr⟩

private theorem freeSurjectsFinite {p : ℕ} [Fact p.Prime] {F Q : Type u} [Group F] [Group Q]
    [Finite Q] [TopologicalSpace F] [IsTopologicalGroup F] [TopologicalSpace Q]
    [DiscreteTopology Q] [IsTopologicalGroup Q] (hF : IsFreeProP p F) (hQ : IsPGroup p Q) :
    ∃ f : F →* Q, Continuous f ∧ Function.Surjective f := by
  classical
  let := Fintype.ofFinite Q
  let e := Fintype.equivFin Q
  let y (n : ℕ) : Q := if h : n < Fintype.card Q then e.symm ⟨n, h⟩ else 1
  have hy : Tendsto y atTop (𝓝 (1 : Q)) := by
    rw [nhds_discrete, tendsto_pure]
    filter_upwards [eventually_ge_atTop (Fintype.card Q)] with n hn
    simp [y, Nat.not_lt.mpr hn]
  obtain ⟨b, _, _, uprop⟩ := hF
  obtain ⟨f, ⟨hf, heval⟩, _⟩ := uprop Q (finiteProP hQ) y hy
  refine ⟨f, hf, fun z => ⟨b (e z), ?_⟩⟩
  rw [heval]
  simp [y, (e z).isLt]

/-- If the original family exists for one countable free pro-p group, every finite p-group is a
section of a finite product with that same rank bound. -/
theorem finiteSections_of_separatingFamily {p k : ℕ} (hp : p.Prime) {F : Type u} [Group F]
    [TopologicalSpace F] [IsTopologicalGroup F] (hF : IsProP p F) (hfree : IsFreeProP p F)
    (S : Set (Subgroup F)) (hN : ∀ N ∈ S, N.Normal) (hC : ∀ N ∈ S, IsClosed (N : Set F))
    (hInf : sInf S = ⊥) (hRank : ∀ N ∈ S, ∀ h : N.Normal, QuotientClosedSubgroupRankLE k N h) :
    FiniteSections.{u} p k := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let := hF.compact
  intro Q _ _ hQ
  let : TopologicalSpace Q := ⊥
  let : DiscreteTopology Q := ⟨rfl⟩
  let : IsTopologicalGroup Q := ⟨⟩
  obtain ⟨f, hf, hfs⟩ := freeSurjectsFinite hfree hQ
  let I := {M : OpenNormalSubgroup F // AlgebraicRankLE k (F ⧸ M.toSubgroup)}
  let C (i : I) : Set F := (i.1 : Set F)ᶜ
  have hcover : ((f.ker : Set F)ᶜ) ⊆ ⋃ i, C i := by
    intro x hx
    have hs : ∃ N ∈ S, x ∉ N := by
      by_contra! hs
      have hb : x ∈ (⊥ : Subgroup F) := hInf ▸ Subgroup.mem_sInf.mpr hs
      exact hx (show f x = 1 by simpa using congrArg f (Subgroup.mem_bot.mp hb))
    obtain ⟨N, hNS, hxN⟩ := hs
    let := hN N hNS
    obtain ⟨M, hxM, hrM⟩ := refineClosed hF N (hC N hNS) (hRank N hNS inferInstance) hxN
    exact Set.mem_iUnion.mpr ⟨⟨M, hrM⟩, hxM⟩
  have hcompact : IsCompact ((f.ker : Set F)ᶜ) :=
    ((isOpen_discrete ({1} : Set Q)).preimage hf).isClosed_compl.isCompact
  obtain ⟨s, hs⟩ := hcompact.elim_finite_subcover C (fun i => i.1.toOpenSubgroup.isClosed.isOpen_compl)
    hcover
  let e : s ≃ Fin s.card := Fintype.equivFinOfCardEq (Fintype.card_coe s)
  let i (j : Fin s.card) : I := (e.symm j : s)
  let M (j : Fin s.card) := (i j).1
  let P (j : Fin s.card) := F ⧸ (M j).toSubgroup
  let π : F →* (∀ j, P j) := MonoidHom.pi fun j => QuotientGroup.mk' (M j).toSubgroup
  have hker : π.ker ≤ f.ker := by
    intro x hx
    by_contra h
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hs h)
    obtain ⟨has, hnot⟩ := Set.mem_iUnion.mp ha
    let j := e ⟨a, has⟩
    have heq : i j = a := congrArg Subtype.val (e.symm_apply_apply ⟨a, has⟩)
    apply hnot
    rw [← heq]
    exact (QuotientGroup.eq_one_iff x).mp (congrFun (MonoidHom.mem_ker.mp hx) j)
  let q : π.range →* Q := (QuotientGroup.lift π.ker f hker).comp
    (QuotientGroup.quotientKerEquivRange π).symm.toMonoidHom
  have hq : Function.Surjective q :=
    (QuotientGroup.lift_surjective_of_surjective π.ker f hfs hker).comp
      (QuotientGroup.quotientKerEquivRange π).symm.surjective
  have hpow (j : Fin s.card) : ∃ n, (M j).toSubgroup.index = p ^ n :=
    hF.index_open_normal (M j).toSubgroup inferInstance (M j).isOpen
  have hfin (j : Fin s.card) : Finite (P j) := by
    obtain ⟨n, hn⟩ := hpow j
    exact Subgroup.finiteIndex_iff_finite_quotient.mp
      (Subgroup.finiteIndex_iff.mpr (hn ▸ pow_ne_zero _ hp.ne_zero))
  refine ⟨s.card, P, fun _ => inferInstance, hfin, ?_, π.range, q, hq⟩
  intro j
  obtain ⟨n, hn⟩ := hpow j
  exact ⟨IsPGroup.of_card hn, (i j).2⟩

/-- At the prime two, every finite 2-group is a section of a finite product of finite
2-groups whose subgroup ranks have a common bound. -/
def H1 : Prop :=
  ∃ k : ℕ, ∀ (Q : Type) [Group Q] [Finite Q], IsPGroup 2 Q →
    ∃ (m : ℕ) (P : Fin m → Type) (_groups : ∀ j, Group (P j)),
      ∃ _ : ∀ j, Finite (P j),
      (∀ j, IsPGroup 2 (P j) ∧ ∀ K : Subgroup (P j),
        ∃ s : Finset K, s.card ≤ k ∧ Subgroup.closure (s : Set K) = ⊤) ∧
      ∃ (L : Subgroup (∀ j, P j)) (q : L →* Q), Function.Surjective q

/-- At each odd prime, every finite p-group is a section of a finite product of finite
p-groups whose subgroup ranks have a common bound depending only on the prime. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → ∃ k : ℕ,
    ∀ (Q : Type) [Group Q] [Finite Q], IsPGroup p Q →
      ∃ (m : ℕ) (P : Fin m → Type) (_groups : ∀ j, Group (P j)),
        ∃ _ : ∀ j, Finite (P j),
        (∀ j, IsPGroup p (P j) ∧ ∀ K : Subgroup (P j),
          ∃ s : Finset K, s.card ≤ k ∧ Subgroup.closure (s : Set K) = ⊤) ∧
        ∃ (L : Subgroup (∀ j, P j)) (q : L →* Q), Function.Surjective q

theorem main : H1 → H2 → type_of% @OMA.S_mo_188643.main := by
  intro htwo hodd p hp F _ _ _ hF hfree
  let : Fact p.Prime := ⟨hp⟩
  have h : ∃ k : ℕ, FiniteSections.{0} p k := by
    rcases eq_or_ne p 2 with rfl | hne
    · exact htwo
    · exact hodd p hp hne
  obtain ⟨k, hk⟩ := h
  let S : Set (Subgroup F) := {N | ∃ hN : N.Normal, IsOpen (N : Set F) ∧
    QuotientClosedSubgroupRankLE k N hN}
  refine ⟨k, S, fun N hN => hN.1, ?_, ?_, fun N hN hn => hN.2.2⟩
  · intro N hN
    exact (⟨N, hN.2.1⟩ : OpenSubgroup F).isClosed
  · refine le_antisymm ?_ bot_le
    intro x hx
    by_contra hx'
    obtain ⟨N, hn, ho, hnot, hrank⟩ := separate hF hfree (liftFiniteSections hk) x (by simpa using hx')
    exact hnot (sInf_le (show N ∈ S from ⟨hn, ho, hrank⟩) hx)

end OMA.R_mo_188643_R1
