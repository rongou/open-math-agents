import OMAReductions.R_arxiv_2309_16252_R3_H2_R1

-- Credit: @Ethant35
/-!
# From two-generator Frattini covers to uniform words in every finite quotient

Author: Ethan

Assume simple two-generation, bounded conjugate generation over the
semisimple quotient, and a fixed finitely generated perfect source for
two-generator Frattini covers of products of pairwise nonisomorphic
nonabelian simple groups. These imply the uniform finite-quotient word test.

Lift the diagonal subgroup taking one copy per simple isomorphism type.
Conjugates by the original generators distinguish repeated coordinates.
Bounded conjugate generation then reaches the entire group. Taking finite
free products realizes the conjugates simultaneously. Words for this
perfect source descend unchanged to each open normal quotient.

The third hypothesis still requires a new result. No bound on the
nilpotency class of the Frattini kernel is assumed.
-/
namespace OMA.R_arxiv_2309_16252_R3_H2_R1_H3_R1

open Function Monoid

variable {Γ G Q : Type} [Group Γ] [Group G] [Group Q]

theorem copies_span (n : ℕ) (Γ : Type) [Group Γ] :
    (⨆ i : Fin n, (CoprodI.of (M := fun _ : Fin n => Γ) (i := i)).range) = ⊤ := by
  rw [← CoprodI.range_eq_iSup (fun _ : Fin n => Γ), CoprodI.lift_of']
  exact MonoidHom.range_eq_top.mpr surjective_id

theorem copies_fg (n : ℕ) (fg : Group.FG Γ) :
    Group.FG (CoprodI (fun _ : Fin n => Γ)) := by
  obtain ⟨s, hs, fs⟩ := Group.fg_iff.mp fg
  let f (i : Fin n) := CoprodI.of (M := fun _ : Fin n => Γ) (i := i)
  refine Group.fg_iff.mpr ⟨⋃ i, f i '' s, ?_, Set.finite_iUnion fun i => fs.image (f i)⟩
  apply top_unique
  rw [← copies_span n Γ]
  refine iSup_le fun i => ?_
  change (f i).range ≤ _
  rw [MonoidHom.range_eq_map, ← hs, MonoidHom.map_closure]
  exact Subgroup.closure_mono (Set.subset_iUnion (fun j => f j '' s) i)

theorem copies_perfect (n : ℕ) (hp : commutator Γ = ⊤) :
    commutator (CoprodI (fun _ : Fin n => Γ)) = ⊤ := by
  apply top_unique
  rw [← copies_span n Γ]
  refine iSup_le fun i => ?_
  let f := CoprodI.of (M := fun _ : Fin n => Γ) (i := i)
  change f.range ≤ _
  rw [MonoidHom.range_eq_map, ← hp, map_commutator_eq, commutator_def]
  exact Subgroup.commutator_mono le_top le_top

theorem copies_onto {m : ℕ} (f : Fin m → Γ →* G)
    (hf : (⨆ i, (f i).range) = ⊤) :
    ∃ p : CoprodI (fun _ : Fin m => Γ) →* G, Surjective p := by
  refine ⟨CoprodI.lift (M := fun _ : Fin m => Γ) f, MonoidHom.range_eq_top.mp ?_⟩
  rw [CoprodI.range_eq_iSup, hf]

/-- Choose a subgroup minimal among those mapping onto the prescribed subgroup. -/
theorem minimal_lift [Finite G] (p : G →* Q) (onto : Surjective p) (D : Subgroup Q) :
    ∃ L : Subgroup G, L.map p = D ∧
      ∀ K : Subgroup L, K.map (p.comp L.subtype) = D → K = ⊤ := by
  let A : Set (Subgroup G) := {L | L.map p = D}
  have hA : A.Nonempty := ⟨D.comap p, by
    change (D.comap p).map p = D
    rw [Subgroup.map_comap_eq, MonoidHom.range_eq_top.mpr onto, top_inf_eq]⟩
  obtain ⟨L, hL, hmin⟩ := (Set.toFinite A).exists_minimal hA
  refine ⟨L, hL, fun K hk => Subgroup.map_subtype_inj.mp ?_⟩
  rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
  exact le_antisymm (Subgroup.map_subtype_le K) (hmin (show K.map L.subtype ∈ A from
    (K.map_map p L.subtype).trans hk) (Subgroup.map_subtype_le K))

theorem minimal_kernel {p : G →* Q}
    (hmin : ∀ K : Subgroup G, K.map p = p.range → K = ⊤) :
    p.ker ≤ frattini G := by
  simp only [frattini, Order.radical, le_iInf_iff]
  intro M hM
  by_contra hm
  have he : M ⊔ p.ker = ⊤ := hM.2 _ (lt_of_le_not_ge le_sup_left (fun h => hm (le_trans le_sup_right h)))
  have hmap : M.map p = p.range := by
    have h := congrArg (Subgroup.map p) he
    rw [Subgroup.map_sup, (Subgroup.map_eq_bot_iff p.ker).mpr le_rfl, sup_bot_eq,
      ← MonoidHom.range_eq_map] at h
    exact h
  exact hM.1 (hmin M hmap)

theorem minimal_perfect {p : G →* Q}
    (hmin : ∀ K : Subgroup G, K.map p = p.range → K = ⊤)
    (hp : ⁅p.range, p.range⁆ = p.range) : commutator G = ⊤ :=
  hmin _ (by rw [map_commutator_eq, hp])

theorem minimal_generators {p : G →* Q}
    (hmin : ∀ K : Subgroup G, K.map p = p.range → K = ⊤)
    (a b : Q) (hp : Subgroup.closure ({a,b} : Set Q) = p.range) :
    ∃ s : Finset G, s.card ≤ 2 ∧ Subgroup.closure (s : Set G) = ⊤ := by
  classical
  obtain ⟨x, hx⟩ : a ∈ p.range := hp ▸ Subgroup.subset_closure (by simp)
  obtain ⟨y, hy⟩ : b ∈ p.range := hp ▸ Subgroup.subset_closure (by simp)
  refine ⟨{x,y}, (Finset.card_insert_le ..).trans (by simp), hmin _ ?_⟩
  rw [MonoidHom.map_closure]
  simpa [Set.image_insert_eq, Set.image_singleton, hx, hy] using hp

section Product

variable {I : Type} {S : I → Type} [∀ i, Group (S i)]

/-- Intersecting other coordinate kernels preserves a full projection:
the intersection contains their commutator, whose image is still full. -/
theorem independent_factor (π : ∀ i, G →* S i)
    (hp : ∀ i, commutator (S i) = ⊤)
    (hs : ∀ i, Surjective (π i))
    (hsep : ∀ i j, i ≠ j → (π j).ker.map (π i) = ⊤)
    (i : I) (s : Finset I) (hi : i ∉ s) :
    (⨅ j ∈ s, (π j).ker).map (π i) = ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using Subgroup.map_top_of_surjective (π i) (hs i)
  | @insert j s _ ih =>
    have hij : i ≠ j := fun e => hi (e ▸ Finset.mem_insert_self j s)
    have hnot : i ∉ s := fun h => hi (Finset.mem_insert_of_mem h)
    let K := ⨅ k ∈ s, (π k).ker
    have hK : K.map (π i) = ⊤ := ih hnot
    have hn : K.Normal :=
      Subgroup.normal_iInf_normal fun k => Subgroup.normal_iInf_normal fun _ => inferInstance
    have h := Subgroup.map_mono (f := π i) (Subgroup.commutator_le_inf (π j).ker K)
    rw [Subgroup.map_commutator, hsep i j hij, hK, ← commutator_def, hp] at h
    simpa only [Finset.iInf_insert] using top_unique h

theorem independent_onto (π : ∀ i, G →* S i)
    (hp : ∀ i, commutator (S i) = ⊤)
    (hs : ∀ i, Surjective (π i))
    (hsep : ∀ i j, i ≠ j → (π j).ker.map (π i) = ⊤)
    (s : Finset I) (x : ∀ i, S i) :
    ∃ g, ∀ i ∈ s, π i g = x i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨g, hg⟩ := ih
    have hx : x i * (π i g)⁻¹ ∈ (⨅ j ∈ s, (π j).ker).map (π i) := by
      rw [independent_factor π hp hs hsep i s hi]
      exact Subgroup.mem_top _
    obtain ⟨a, ha, he⟩ := hx
    refine ⟨a * g, fun j hj => ?_⟩
    rw [map_mul]
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [he, inv_mul_cancel_right]
    · have hj' : a ∈ (π j).ker := Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp ha j) hj
      rw [MonoidHom.mem_ker.mp hj', one_mul, hg j hj]

theorem full_product [Finite I] [∀ i, IsSimpleGroup (S i)]
    (π : ∀ i, G →* S i)
    (hp : ∀ i, commutator (S i) = ⊤)
    (hs : ∀ i, Surjective (π i))
    (hsep : ∀ i j, i ≠ j → ¬ (π j).ker ≤ (π i).ker) :
    Surjective (MonoidHom.pi π) := by
  classical
  let _ := Fintype.ofFinite I
  have sep (i j : I) (h : i ≠ j) : (π j).ker.map (π i) = ⊤ := by
    have hn : (π j).ker.Normal := inferInstance
    exact (IsSimpleGroup.eq_bot_or_eq_top_of_normal _ (hn.map _ (hs i))).resolve_left
      (fun e => hsep i j h ((Subgroup.map_eq_bot_iff _).mp e))
  intro x
  obtain ⟨g, hg⟩ := independent_onto π hp hs sep Finset.univ x
  exact ⟨g, funext fun i => hg i (Finset.mem_univ _)⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/arxiv-2309.16252.R1.lean#L28-L32 (via LTS Wiki)
theorem product_perfect [Finite I] (hp : ∀ i, commutator (S i) = ⊤) :
    commutator (∀ i, S i) = ⊤ := by
  have p := Subgroup.commutator_pi_pi_of_finite (fun i ↦ (⊤ : Subgroup (S i)))
    (fun i ↦ (⊤ : Subgroup (S i)))
  simpa only [Subgroup.pi_top, ← commutator_def, hp] using p

end Product

theorem simple_conjugation [IsSimpleGroup Q] (hp : commutator Q = ⊤) {a b : Q}
    (h : ∀ x : Q, a * x * a⁻¹ = b * x * b⁻¹) : a = b := by
  have hz : Subgroup.center Q = ⊥ := by
    apply (IsSimpleGroup.eq_bot_or_eq_top_of_normal _ inferInstance).resolve_right
    intro ht
    exact top_ne_bot (hp.symm.trans ((commutator_eq_bot_iff_center_eq_top Q).mpr ht))
  have hc : b⁻¹ * a ∈ Subgroup.center Q := by
    apply Subgroup.mem_center_iff.mpr
    intro x
    have e := congrArg (fun z => b⁻¹ * z * a) (h x)
    simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using e.symm
  rw [hz, Subgroup.mem_bot, inv_mul_eq_one] at hc
  exact hc.symm

theorem agree_on_subgroup {f g : G →* Q} {K : Subgroup G}
    (hd : ∀ x : Q, ∃ t ∈ K, f t = x ∧ g t = x)
    (hk : (g.comp K.subtype).ker ≤ (f.comp K.subtype).ker) :
    ∀ t ∈ K, f t = g t := by
  intro t ht
  obtain ⟨a, ha, hfa, hga⟩ := hd (g t)
  have e : (g.comp K.subtype) ⟨t, ht⟩ = (g.comp K.subtype) ⟨a, ha⟩ := hga.symm
  exact (show f t = f a from ((f.comp K.subtype).eq_iff).mpr
    (hk (((g.comp K.subtype).eq_iff).mp e))).trans hfa

theorem separate_copies [IsSimpleGroup Q] (hp : commutator Q = ⊤)
    {f g : G →* Q} {K : Subgroup G} {s : Set G} (hs : Subgroup.closure s = ⊤)
    (hd : ∀ x : Q, ∃ t ∈ K, f t = x ∧ g t = x ∧ ∀ u ∈ s, u * t * u⁻¹ ∈ K)
    (hne : f ≠ g) : ¬ (g.comp K.subtype).ker ≤ (f.comp K.subtype).ker := by
  intro hk
  have he := agree_on_subgroup (fun x => by
    obtain ⟨t, ht, hf, hg, _⟩ := hd x
    exact ⟨t, ht, hf, hg⟩) hk
  apply hne
  apply MonoidHom.eq_of_eqOn_dense hs
  intro u hu
  apply simple_conjugation hp
  intro x
  obtain ⟨t, _, hf, hg, hconj⟩ := hd x
  have e := he _ (hconj u hu)
  rwa [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, hf, hg] at e

section Diagonal

variable {I : Type} {S : I → Type} [∀ i, Group (S i)] {J : I → Type}

theorem diagonal_generates [Finite I] [∀ i, Finite (J i)] [∀ i, IsSimpleGroup (S i)]
    (hp : ∀ i, commutator (S i) = ⊤)
    (p : G →* (∀ a : Σ i, J i, S a.1)) (onto : Surjective p)
    (K : Subgroup G) (s : Set G) (hs : Subgroup.closure s = ⊤)
    (hd : ∀ x : ∀ i, S i, ∃ t ∈ K, (∀ i j, p t ⟨i, j⟩ = x i) ∧
      ∀ u ∈ s, u * t * u⁻¹ ∈ K) :
    K.map p = ⊤ := by
  classical
  let π (a : Σ i, J i) := (Pi.evalMonoidHom (fun b : Σ i, J i => S b.1) a).comp p
  let ψ (a : Σ i, J i) := (π a).comp K.subtype
  have hψ (a : Σ i, J i) : Surjective (ψ a) := by
    intro x
    obtain ⟨t, ht, he, _⟩ := hd (Pi.mulSingle a.1 x)
    exact ⟨⟨t, ht⟩, (he a.1 a.2).trans (Pi.mulSingle_eq_same a.1 x)⟩
  have sep : ∀ a b : Σ i, J i, a ≠ b → ¬ (ψ b).ker ≤ (ψ a).ker := by
    rintro ⟨i, j⟩ ⟨k, l⟩ hne
    obtain ⟨x, hx⟩ := exists_ne (1 : S i)
    by_cases e : i = k
    · subst k
      apply separate_copies (hp i) hs
      · intro y
        obtain ⟨t, ht, he, hc⟩ := hd (Pi.mulSingle i y)
        exact ⟨t, ht, (he i j).trans (Pi.mulSingle_eq_same i y),
          (he i l).trans (Pi.mulSingle_eq_same i y), hc⟩
      · intro heq
        obtain ⟨t, ht⟩ := onto (Pi.mulSingle ⟨i,j⟩ x)
        have e1 := DFunLike.congr_fun heq t
        change p t ⟨i,j⟩ = p t ⟨i,l⟩ at e1
        rw [ht, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne (Ne.symm hne)] at e1
        exact hx e1
    · intro hk
      obtain ⟨t, ht, he, _⟩ := hd (Pi.mulSingle i x)
      have hker : (⟨t, ht⟩ : K) ∈ (ψ ⟨k,l⟩).ker :=
        MonoidHom.mem_ker.mpr ((he k l).trans (Pi.mulSingle_eq_of_ne (Ne.symm e) x))
      exact hx (((he i j).trans (Pi.mulSingle_eq_same i x)).symm.trans
        (MonoidHom.mem_ker.mp (hk hker)))
  have hfull : Surjective (p.comp K.subtype) :=
    full_product (S := fun a : Σ i, J i => S a.1) ψ (fun a => hp a.1) hψ sep
  rw [← Subgroup.range_subtype K, ← MonoidHom.range_comp]
  exact MonoidHom.range_eq_top.mpr hfull

end Diagonal

theorem iso_of_included_kernels {A B : Type} [Group A] [Group B]
    [IsSimpleGroup B] [Nontrivial A] (f : G →* A) (g : G →* B)
    (hf : Surjective f) (hg : Surjective g) (hk : g.ker ≤ f.ker) :
    Nonempty (B ≃* A) := by
  let k : B →* A := g.liftOfSurjective hg ⟨f, hk⟩
  have eq (x : G) : k (g x) = f x :=
    g.liftOfRightInverse_comp_apply (surjInv hg) (rightInverse_surjInv hg) ⟨f, hk⟩ x
  have onto : Surjective k := by
    intro a
    obtain ⟨x, rfl⟩ := hf a
    exact ⟨g x, eq x⟩
  have inj : Injective k := by
    apply (MonoidHom.ker_eq_bot_iff k).mp
    apply (IsSimpleGroup.eq_bot_or_eq_top_of_normal _ inferInstance).resolve_right
    intro e
    obtain ⟨a, ha⟩ := exists_ne (1 : A)
    obtain ⟨b, rfl⟩ := onto a
    exact ha (MonoidHom.mem_ker.mp (e.symm ▸ Subgroup.mem_top b))
  exact ⟨MulEquiv.ofBijective k ⟨inj, onto⟩⟩

/-- Distinct simple factors can share the same two generator slots. -/
theorem pair_for_product {I : Type} [Finite I] {S : I → Type} [∀ i, Group (S i)]
    [∀ i, IsSimpleGroup (S i)] (hp : ∀ i, commutator (S i) = ⊤)
    (hdis : ∀ i j, i ≠ j → ¬ Nonempty (S i ≃* S j))
    (hpairs : ∀ i, ∃ x y : S i, Subgroup.closure ({x,y} : Set (S i)) = ⊤) :
    ∃ a b : (∀ i, S i), Subgroup.closure ({a,b} : Set (∀ i, S i)) = ⊤ := by
  choose a b h using hpairs
  let L := Subgroup.closure ({a,b} : Set (∀ i, S i))
  let π (i : I) := (Pi.evalMonoidHom S i).comp L.subtype
  have hs (i : I) : Surjective (π i) := by
    apply MonoidHom.range_eq_top.mp
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
    dsimp only [L]
    rw [MonoidHom.map_closure, Set.image_pair]
    exact h i
  have sep (i j : I) (hij : i ≠ j) (hk : (π j).ker ≤ (π i).ker) : False :=
    hdis j i hij.symm (iso_of_included_kernels (π i) (π j) (hs i) (hs j) hk)
  have onto : Surjective L.subtype := full_product π hp hs sep
  exact ⟨a,b,(Subgroup.range_subtype L).symm.trans (MonoidHom.range_eq_top.mpr onto)⟩

section Lift

variable {I : Type} [Finite I] {S : I → Type} [∀ i, Group (S i)]
    {J : I → Type} [∀ i, Nonempty (J i)]

theorem lift_diagonal [Finite G] (hp : ∀ i, commutator (S i) = ⊤)
    (pair : ∃ a b : (∀ i, S i), Subgroup.closure ({a,b} : Set (∀ i, S i)) = ⊤)
    (p : G →* (∀ a : Σ i, J i, S a.1)) (onto : Surjective p) :
    ∃ L : Subgroup G, commutator L = ⊤ ∧
      (∃ s : Finset L, s.card ≤ 2 ∧ Subgroup.closure (s : Set L) = ⊤) ∧
      (∃ q : L →* (∀ i, S i), Surjective q ∧ q.ker ≤ frattini L) ∧
      ∀ x : ∀ i, S i, ∃ t ∈ L, ∀ i j, p t ⟨i,j⟩ = x i := by
  classical
  let δ : (∀ i, S i) →* (∀ a : Σ i, J i, S a.1) :=
    MonoidHom.pi fun a => Pi.evalMonoidHom S a.1
  obtain ⟨L,hL,hmin⟩ := minimal_lift p onto δ.range
  let r := p.comp L.subtype
  have hr : r.range = δ.range := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype, hL]
  have hmin' (K : Subgroup L) (h : K.map r = r.range) : K = ⊤ :=
    hmin K (h.trans hr)
  have hperf : ⁅r.range,r.range⁆ = r.range := by
    rw [hr, ← map_commutator_eq, product_perfect hp, ← MonoidHom.range_eq_map]
  obtain ⟨a,b,hab⟩ := pair
  have hgen : Subgroup.closure ({δ a, δ b} : Set (∀ a : Σ i, J i, S a.1)) = r.range := by
    rw [hr, ← Set.image_pair, ← MonoidHom.map_closure, hab, ← MonoidHom.range_eq_map]
  have hd (x : ∀ i, S i) : ∃ t ∈ L, ∀ i j, p t ⟨i,j⟩ = x i := by
    have hm : δ x ∈ L.map p := hL.symm ▸ (show δ x ∈ δ.range from ⟨x, rfl⟩)
    obtain ⟨t, ht, he⟩ := hm
    exact ⟨t, ht, fun i j => congrFun he ⟨i,j⟩⟩
  refine ⟨L, minimal_perfect hmin' hperf, minimal_generators hmin' _ _ hgen, ?_, hd⟩
  let j (i : I) := Classical.choice (inferInstance : Nonempty (J i))
  let q : L →* (∀ i, S i) :=
    MonoidHom.pi fun i => (Pi.evalMonoidHom (fun a : Σ i, J i => S a.1) ⟨i, j i⟩).comp r
  refine ⟨q, ?_, le_trans ?_ (minimal_kernel hmin')⟩
  · intro x
    obtain ⟨t, ht, he⟩ := hd x
    exact ⟨⟨t, ht⟩, funext fun i => he i (j i)⟩
  · intro t ht
    have ht' : r t ∈ δ.range := hr ▸ (show r t ∈ r.range from ⟨t, rfl⟩)
    obtain ⟨x, hx⟩ := ht'
    have eq : q t = x := funext fun i => (congrFun hx ⟨i, j i⟩).symm
    have hx' : x = 1 := eq.symm.trans (MonoidHom.mem_ker.mp ht)
    exact MonoidHom.mem_ker.mpr (hx.symm.trans (by rw [hx', map_one]))

end Lift

/-- Take conjugates of a covered subgroup, retaining a bounded generator list. -/
theorem conjugate_family (L : Subgroup G) (t : Finset G)
    (hs : ∃ s : Finset L, s.card ≤ 2 ∧ Subgroup.closure (s : Set L) = ⊤) :
    ∃ K : Subgroup G,
      (∃ v : Finset G, v.card ≤ t.card * 2 ∧ Subgroup.closure (v : Set G) = K) ∧
      (∀ u ∈ t, ∀ x ∈ L, u * x * u⁻¹ ∈ K) ∧
      (∀ n : ℕ, t.card ≤ n → 1 ∈ t → ∀ f : Γ →* G, f.range = L →
        ∃ q : CoprodI (fun _ : Fin n => Γ) →* G, q.range = K) := by
  classical
  obtain ⟨s, hs, hgen⟩ := hs
  let c (u : G) := (MulAut.conj u).toMonoidHom
  let K := ⨆ u : t, L.map (c u)
  let P (a : G × L) := c a.1 a.2
  let v := (t ×ˢ s).image P
  have hconj (u : G) (hu : u ∈ t) (x : G) (hx : x ∈ L) : c u x ∈ K :=
    (le_iSup (fun y : t => L.map (c y)) ⟨u,hu⟩ : L.map (c u) ≤ K) ⟨x,hx,rfl⟩
  refine ⟨K, ⟨v, ?_, ?_⟩, hconj, ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    exact Nat.mul_le_mul_left _ hs
  · apply le_antisymm
    · apply (Subgroup.closure_le _).mpr
      intro x hx
      obtain ⟨⟨u,y⟩,huy,rfl⟩ := Finset.mem_image.mp hx
      exact hconj u (Finset.mem_product.mp huy).1 y.val y.property
    · refine iSup_le fun u => ?_
      have he : L.map (c u) = Subgroup.closure ((c u).comp L.subtype '' (s : Set L)) := by
        rw [← MonoidHom.map_closure, hgen, ← MonoidHom.range_eq_map, MonoidHom.range_comp,
          Subgroup.range_subtype]
      rw [he]
      apply Subgroup.closure_mono
      rintro _ ⟨y,hy,rfl⟩
      exact Finset.mem_image.mpr ⟨(u.val, y), Finset.mem_product.mpr ⟨u.property,hy⟩,rfl⟩
  · intro n hn ht f hf
    obtain ⟨e : t ↪ Fin n⟩ := Embedding.nonempty_of_card_le
      (by simpa using hn : Fintype.card t ≤ Fintype.card (Fin n))
    let w := extend e (fun x : t => x) (fun _ => (⟨1,ht⟩ : t))
    let a (i : Fin n) := (c (w i)).comp f
    refine ⟨CoprodI.lift (M := fun _ : Fin n => Γ) a, ?_⟩
    rw [CoprodI.range_eq_iSup]
    have ha (i : Fin n) : (a i).range = L.map (c (w i)) := by
      rw [MonoidHom.range_comp, hf]
    apply le_antisymm
    · exact iSup_le fun i => (ha i).le.trans (le_iSup (fun u : t => L.map (c u)) (w i))
    · refine iSup_le fun u => le_trans ?_ (le_iSup (fun i => (a i).range) (e u))
      rw [ha, show w (e u) = u from e.injective.extend_apply _ _ u]

theorem conjugate_cover {m : ℕ} {K : Subgroup G} (f : Γ →* G) (hf : f.range = K)
    (c : Fin m → G) (hc : (⨆ i, K.map (MulAut.conj (c i)).toMonoidHom) = ⊤) :
    ∃ q : CoprodI (fun _ : Fin m => Γ) →* G, Surjective q := by
  apply copies_onto (fun i => (MulAut.conj (c i)).toMonoidHom.comp f)
  simpa only [MonoidHom.range_comp, hf] using hc

/-- Two-generation of finite nonabelian simple groups.
See Burness, Simple groups, generation and probabilistic methods, Theorem 2.1. -/
def H1 : Prop :=
  ∀ (A : Type) [Group A] [Finite A] [IsSimpleGroup A], commutator A = ⊤ →
    ∃ a b : A, Subgroup.closure ({a,b} : Set A) = ⊤

/-- The bounded conjugate generation theorem for finite perfect groups,
with their semisimple quotient displayed by isomorphism type.
See Nikolov and Segal, arXiv:1102.3037, Theorem 1.1 and the discussion of G₀. -/
def H2 : Prop :=
  ∀ d r : ℕ, 2 ≤ d → 2 ≤ r → ∃ m : ℕ,
    ∀ (G : Type) [Group G] [Finite G], commutator G = ⊤ →
    (∃ s : Finset G, s.card ≤ d ∧ Subgroup.closure (s : Set G) = ⊤) →
    ∃ (I : Type) (_ : Finite I) (S : I → Type) (_ : ∀ i, Group (S i))
      (_ : ∀ i, Finite (S i)) (_ : ∀ i, IsSimpleGroup (S i))
      (J : I → Type) (_ : ∀ i, Finite (J i)) (_ : ∀ i, Nonempty (J i))
      (p : G →* (∀ a : Σ i, J i, S a.1)),
      (∀ i, commutator (S i) = ⊤) ∧ (∀ i j, i ≠ j → ¬ Nonempty (S i ≃* S j)) ∧
      Surjective p ∧ ∀ K : Subgroup G, K.map p = ⊤ →
        (∃ v : Finset G, v.card ≤ r ∧ Subgroup.closure (v : Set G) = K) →
          ∃ c : Fin m → G, (⨆ i, K.map (MulAut.conj (c i)).toMonoidHom) = ⊤

/-- The remaining discrete universality problem, restricted to two-generated
Frattini extensions of products with no repeated simple factors. -/
def H3 : Prop :=
  ∃ (Γ : Type) (_ : Group Γ), Group.FG Γ ∧ commutator Γ = ⊤ ∧
    ∀ (L : Type) [Group L] [Finite L], commutator L = ⊤ →
    (∃ s : Finset L, s.card ≤ 2 ∧ Subgroup.closure (s : Set L) = ⊤) →
    (∃ (I : Type) (_ : Finite I) (S : I → Type) (_ : ∀ i, Group (S i))
      (_ : ∀ i, Finite (S i)) (_ : ∀ i, IsSimpleGroup (S i)),
      (∀ i, commutator (S i) = ⊤) ∧ (∀ i j, i ≠ j → ¬ Nonempty (S i ≃* S j)) ∧
      ∃ q : L →* (∀ i, S i), Surjective q ∧ q.ker ≤ frattini L) →
      ∃ f : Γ →* L, Surjective f

theorem universal (pairs : H1) (bounded : H2) (restricted : H3) :
    ∀ d : ℕ, 2 ≤ d →
    ∃ (Γ : Type) (_ : Group Γ), Group.FG Γ ∧ commutator Γ = ⊤ ∧
      ∀ (H : Type) [Group H] [Finite H], commutator H = ⊤ →
        (∃ s : Finset H, s.card ≤ d ∧ Subgroup.closure (s : Set H) = ⊤) →
        ∃ f : Γ →* H, Function.Surjective f := by
  classical
  intro d hd
  obtain ⟨Γ, gΓ, fg, perf, cover⟩ := restricted
  obtain ⟨m, hm⟩ := bounded d ((d+1)*2) hd (by omega)
  let A := CoprodI (fun _ : Fin (d+1) => Γ)
  refine ⟨CoprodI (fun _ : Fin m => A), inferInstance, copies_fg m (copies_fg (d+1) fg),
    copies_perfect m (copies_perfect (d+1) perf), ?_⟩
  intro G _ _ hG gen
  obtain ⟨I,fi,S,gS,fS,sim,J,fJ,nJ,p,hp,dist,onto,conjugates⟩ := hm G hG gen
  have pair := pair_for_product hp dist (fun i => pairs (S i) (hp i))
  obtain ⟨L, hperf, hgen, hq, diag⟩ := lift_diagonal hp pair p onto
  obtain ⟨f,hf⟩ := cover L hperf hgen ⟨I,fi,S,gS,fS,sim,hp,dist,hq⟩
  obtain ⟨s, hs, hcl⟩ := gen
  let t := insert (1 : G) s
  have ht : t.card ≤ d+1 := (Finset.card_insert_le ..).trans (Nat.succ_le_succ hs)
  have one : (1 : G) ∈ t := Finset.mem_insert_self ..
  obtain ⟨K, ⟨v,hv,hv'⟩, hK, cov⟩ := conjugate_family (Γ := Γ) L t hgen
  have full : K.map p = ⊤ := by
    apply diagonal_generates hp p onto K s hcl
    intro x
    obtain ⟨y,hy,he⟩ := diag x
    exact ⟨y, by simpa using hK 1 one y hy, he, fun u hu =>
      hK u (Finset.mem_insert_of_mem hu) y hy⟩
  obtain ⟨c,hc⟩ := conjugates K full ⟨v,hv.trans (Nat.mul_le_mul_right 2 ht),hv'⟩
  obtain ⟨g,hg⟩ := cov (d+1) ht one (L.subtype.comp f) (by
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr hf, ← MonoidHom.range_eq_map,
      Subgroup.range_subtype])
  exact conjugate_cover g hg c hc

/-- A single finite list of ordinary derived words for all images of the source. -/
theorem source_words (fg : Group.FG Γ) (hp : commutator Γ = ⊤) :
    ∃ (n : ℕ) (w : Fin n → commutator (FreeGroup (Fin n)))
      (p : FreeGroup (Fin n) →* Γ), Surjective p ∧
        ∀ i, p (FreeGroup.of i) = p (w i).val := by
  classical
  obtain ⟨α, fin, f, hf⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp fg
  obtain ⟨n, ⟨e⟩⟩ := fin.exists_equiv_fin α
  let p := f.comp (FreeGroup.freeGroupCongr e).symm.toMonoidHom
  have hs : Surjective p := hf.comp (FreeGroup.freeGroupCongr e).symm.surjective
  have full : (commutator (FreeGroup (Fin n))).map p = ⊤ := by
    rw [map_commutator_eq, MonoidHom.range_eq_top.mpr hs, ← commutator_def, hp]
  have step (i : Fin n) : ∃ z : commutator (FreeGroup (Fin n)), p (FreeGroup.of i) = p z.val := by
    have ht : p (FreeGroup.of i) ∈ (commutator (FreeGroup (Fin n))).map p := by
      rw [full]
      exact Subgroup.mem_top _
    obtain ⟨x, hx, he⟩ := ht
    exact ⟨⟨x, hx⟩, he.symm⟩
  choose w hw using step
  exact ⟨n,w,p,hs,hw⟩

/-- An open normal quotient is discrete, so all its elements are hit by
the abstract subgroup generated by a dense finite generating set. -/
theorem project_generators (P : ProfiniteGrp.{0}) (s : Finset P)
    (h : Dense (Subgroup.closure (s : Set P) : Set P)) (U : OpenNormalSubgroup P) :
    ∃ t : Finset (P ⧸ U.toSubgroup), t.card ≤ s.card ∧
      Subgroup.closure (t : Set (P ⧸ U.toSubgroup)) = ⊤ := by
  classical
  let p := QuotientGroup.mk' U.toSubgroup
  let _ : DiscreteTopology (P ⧸ U.toSubgroup) :=
    QuotientGroup.discreteTopology U.toOpenSubgroup.isOpen
  refine ⟨s.image p, Finset.card_image_le, ?_⟩
  rw [Finset.coe_image, ← MonoidHom.map_closure]
  let L := Subgroup.closure (s : Set P)
  have hc : Continuous p := QuotientGroup.continuous_mk
  have closed : IsClosed (p ⁻¹' (L.map p : Set (P ⧸ U.toSubgroup))) :=
    (isClosed_discrete _).preimage hc
  have sub : (L : Set P) ⊆ p ⁻¹' (L.map p : Set (P ⧸ U.toSubgroup)) :=
    fun x hx => ⟨x, hx, rfl⟩
  apply top_unique
  intro y _
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective U.toSubgroup y
  exact (closure_minimal sub closed) (h x)

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2309_16252_R3_H2_R1.H3 := by
  classical
  intro two bounded restricted P gen hp
  obtain ⟨s, hs⟩ := gen
  obtain ⟨A, gA, fg, perf, cov⟩ := universal two bounded restricted (s.card + 2) (by omega)
  obtain ⟨n, w, f, hf, hw⟩ := source_words fg perf
  refine ⟨n, Finset.univ.image w, ?_⟩
  intro U
  let _ : DiscreteTopology (P ⧸ U.toSubgroup) :=
    QuotientGroup.discreteTopology U.toOpenSubgroup.isOpen
  obtain ⟨t, ht, hcl⟩ := project_generators P s hs U
  have hq : commutator (P ⧸ U.toSubgroup) = ⊤ := by
    let _ : Group.IsPerfect P := ⟨hp⟩
    exact Group.IsPerfect.commutator_eq_top
  obtain ⟨g,hg⟩ := cov (P ⧸ U.toSubgroup) hq ⟨t, by omega, hcl⟩
  let q (i : Fin n) := g (f (FreeGroup.of i))
  have eq : FreeGroup.lift q = g.comp f := FreeGroup.ext_hom _ _ fun _ => FreeGroup.lift_apply_of
  refine ⟨q, ?_, fun i => ⟨w i, Finset.mem_image_of_mem w (Finset.mem_univ i), ?_⟩⟩
  · rw [eq]
    exact hg.comp hf
  · rw [eq]
    exact congrArg g (hw i).symm

end OMA.R_arxiv_2309_16252_R3_H2_R1_H3_R1
