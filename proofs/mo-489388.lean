import OMAStatements.S_mo_489388

open CategoryTheory CategoryTheory.Limits Opposite Set Filter Topology TopologicalSpace
namespace OMA489388
abbrev Cantor := ℕ → Bool
abbrev CS : LightProfinite := LightProfinite.of Cantor
abbrev J := coherentTopology LightProfinite.{0}

lemma min_cover {T : Type} [TopologicalSpace T] [CompactSpace T]
    (p : T → Cantor) (hp : Continuous p) (hs : Function.Surjective p) :
    ∃ F : Set T, IsClosed F ∧ p '' F = univ ∧
      ∀ G : Set T, IsClosed G → p '' G = univ → G ⊆ F → F ⊆ G := by
  classical
  let A : Set (Set T) := { F | IsClosed F ∧ p '' F = univ }
  obtain ⟨F, hF⟩ := zorn_superset A (by
    intro c hc hchain
    refine ⟨⋂₀ c, ⟨isClosed_sInter fun G hG => (hc hG).1, ?_⟩, fun G hG => sInter_subset_of_mem hG⟩
    apply eq_univ_of_forall
    intro x
    obtain rfl | hcne := c.eq_empty_or_nonempty
    · simpa using hs x
    letI : Nonempty c := hcne.to_subtype
    let K : c → Set T := fun G => G.1 ∩ p ⁻¹' {x}
    have hK (G : c) : IsClosed (K G) := (hc G.2).1.inter (isClosed_singleton.preimage hp)
    obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K
      (fun G H => by
        rcases hchain.total G.2 H.2 with hh | hh
        · exact ⟨G, fun _ hy => hy, fun _ hy => ⟨hh hy.1, hy.2⟩⟩
        · exact ⟨H, fun _ hy => ⟨hh hy.1, hy.2⟩, fun _ hy => hy⟩)
      (fun G => by
        have h : x ∈ p '' G.1 := (hc G.2).2.symm ▸ mem_univ x
        obtain ⟨y, hy, rfl⟩ := h
        exact ⟨y, hy, rfl⟩) (fun G => (hK G).isCompact) hK
    exact ⟨y, mem_sInter.mpr fun G hG => (mem_iInter.mp hy ⟨G,hG⟩).1,
      (mem_iInter.mp hy (Classical.choice inferInstance)).2⟩)
  exact ⟨F, hF.1.1, hF.1.2, fun G hc hs hg => hF.2 ⟨hc, hs⟩ hg⟩

def MinimalCover {T : Type} [TopologicalSpace T] (p : T → Cantor) :=
  ∀ F : Set T, IsClosed F → p '' F = univ → F = univ

lemma shrink {T : LightProfinite} (p : T ⟶ CS) (hs : Function.Surjective p) :
    ∃ (T' : LightProfinite) (i : T' ⟶ T),
      Function.Surjective (i ≫ p : T' ⟶ CS) ∧ MinimalCover (i ≫ p : T' ⟶ CS) := by
  obtain ⟨F,hF,himg,hmin⟩ := min_cover p p.hom.hom.continuous hs
  letI : CompactSpace F := isCompact_iff_compactSpace.mp hF.isCompact
  let i : LightProfinite.of F ⟶ T := CompHausLike.ofHom _ ⟨Subtype.val, continuous_subtype_val⟩
  refine ⟨LightProfinite.of F, i, ?_, ?_⟩
  · intro x
    obtain ⟨t,ht,rfl⟩ := show x ∈ p '' F from himg.symm ▸ mem_univ x
    exact ⟨⟨t,ht⟩,rfl⟩
  · intro G hG hGimg
    have hclosed : IsClosed (Subtype.val '' G) := hF.isClosedEmbedding_subtypeVal.isClosedMap _ hG
    have himg' : p '' (Subtype.val '' G) = univ := by rw [image_image]; exact hGimg
    have he : F ⊆ Subtype.val '' G := hmin _ hclosed himg' (by rintro _ ⟨t,_,rfl⟩; exact t.2)
    apply eq_univ_of_forall
    intro t
    obtain ⟨u,hu,hut⟩ := he t.2
    exact (Subtype.ext hut : u = t) ▸ hu

lemma whole_fiber {T : Type} [TopologicalSpace T] {p : T → Cantor}
    (hm : MinimalCover p) {U : Set T} (ho : IsOpen U) (hne : U.Nonempty) :
    ((p '' Uᶜ)ᶜ).Nonempty := by
  by_contra h
  apply hne.ne_empty
  have he : p '' Uᶜ = univ := eq_univ_of_forall (fun x => not_not.mp (fun hx => h ⟨x,hx⟩))
  have he' := congrArg (fun s : Set T => sᶜ) (hm _ ho.isClosed_compl he)
  simpa using he'

lemma dense_single {T : LightProfinite} (p : T ⟶ CS) (hs : Function.Surjective p) (hm : MinimalCover p) :
    Dense {x : Cantor | ∀ a b : T, p a = x → p b = x → a = b} := by
  classical
  obtain ⟨B,hB,hBc,hBb⟩ := (isTopologicalBasis_isClopen (X := T)).exists_countable
  letI : Countable B := hBc.to_subtype
  let V (U : B) : Set Cantor := (p '' (U.1 : Set T) ∩ p '' U.1ᶜ)ᶜ
  have hc (U : B) : IsClopen U.1 := hB U.2
  have hOpen (U : B) : IsOpen (V U) :=
    (((hc U).1.isCompact.image p.hom.hom.continuous).isClosed.inter
      (((hc U).2.isClosed_compl.isCompact.image p.hom.hom.continuous).isClosed)).isOpen_compl
  have hd (U : B) : Dense (V U) := by
    apply dense_iff_inter_open.mpr
    intro W hW hne
    by_contra hh
    have hw : W ⊆ p '' U.1 ∩ p '' U.1ᶜ := by
      intro x hx
      by_contra h
      exact hh ⟨x, hx, h⟩
    obtain ⟨x,hx⟩ := hne
    obtain ⟨a,ha,ha'⟩ := (hw hx).1
    let L : Set T := U.1 ∩ p ⁻¹' W
    obtain ⟨y,hy⟩ := whole_fiber hm ((hc U).2.inter (hW.preimage p.hom.hom.continuous))
      (show L.Nonempty from ⟨a,ha,show p a ∈ W from ha'.symm ▸ hx⟩)
    by_cases hyw : y ∈ W
    · obtain ⟨b,hb,rfl⟩ := (hw hyw).2
      exact hy ⟨b, fun h => hb h.1, rfl⟩
    · obtain ⟨b,hb⟩ := hs y
      exact hy ⟨b, fun h => hyw (hb ▸ (show p b ∈ W from h.2)), hb⟩
  apply (dense_iInter_of_isOpen hOpen hd).mono
  intro x hx a b ha hb
  by_contra hab
  obtain ⟨U,hU,haU,hsub⟩ := hBb.exists_subset_of_mem_open (show a ∈ ({b} : Set T)ᶜ from hab) isClosed_singleton.isOpen_compl
  exact (mem_iInter.mp hx ⟨U,hU⟩) ⟨⟨a,haU,ha⟩,⟨b,fun h => (hsub h) rfl,hb⟩⟩

lemma tendsto_flip (d : Cantor) : Tendsto (fun k => Function.update d k (!d k)) atTop (𝓝 d) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop i] with k hk
  simp [Function.update_of_ne (show i ≠ k by omega)]

lemma cantor_no_single (d : Cantor) : ¬ IsOpen ({d} : Set Cantor) := by
  intro h
  have h' := (tendsto_flip d).eventually_mem (h.mem_nhds (mem_singleton d))
  obtain ⟨k,hk⟩ := h'.exists
  have he := congrFun (show Function.update d k (!d k) = d from hk) k
  simpa using he

lemma centers (D : Set Cantor) (hD : Dense D) : ∃ d : ℕ → Cantor,
    Function.Injective d ∧ (∀ n, d n ∈ D) ∧ ∀ N, Dense (d '' Ici N) := by
  classical
  letI : Nonempty D := hD.nonempty.to_subtype
  let v : ℕ → Cantor := fun n => (denseSeq D n).1
  let s := range v
  have hd : Dense s := by
    apply dense_iff_inter_open.mpr
    intro U hU hUne
    obtain ⟨x,hxU,hxD⟩ := hD.inter_open_nonempty U hU hUne
    obtain ⟨y,hy,⟨n,rfl⟩⟩ := (denseRange_denseSeq D).inter_open_nonempty (Subtype.val ⁻¹' U)
      (hU.preimage continuous_subtype_val) ⟨⟨x,hxD⟩,hxU⟩
    exact ⟨v n,hy,mem_range_self n⟩
  have hsi : s.Infinite := by
    intro hf
    have he := hd.closure_eq
    rw [hf.isClosed.closure_eq] at he
    exact (Set.infinite_univ : (univ : Set Cantor).Infinite) (he ▸ hf)
  letI : Countable s := (Set.countable_range v).to_subtype
  letI : Encodable s := Encodable.ofCountable s
  letI : Infinite s := hsi.to_subtype
  letI : Denumerable s := Denumerable.ofEncodableOfInfinite s
  let e := (Denumerable.eqv s).symm
  let d : ℕ → Cantor := fun n => (e n).1
  have hi : Function.Injective d := Subtype.val_injective.comp e.injective
  refine ⟨d, hi, fun n => ?_, fun N => ?_⟩
  · obtain ⟨j,hj⟩ := (e n).2
    rw [show d n = v j from hj.symm]
    exact (denseSeq D j).2
  have hd' : DenseRange d := by
    change Dense (range d)
    convert hd using 1
    ext x; exact ⟨fun ⟨n, hn⟩ => hn ▸ (e n).2, fun hx => ⟨e.symm ⟨x,hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)⟩⟩
  let A := d '' Iio N
  have hfin : A.Finite := (Set.finite_lt_nat N).image _
  apply dense_iff_inter_open.mpr
  intro U hU hUne
  have hne : (U \ A).Nonempty := by
    by_contra hh
    have hsub : U ⊆ A := by
      intro x hx
      by_contra h
      exact hh ⟨x,hx,h⟩
    obtain ⟨x,hx⟩ := hUne
    have he : U \ (A \ {x}) = {x} := by
      ext y
      constructor
      · rintro ⟨hy,hyn⟩
        by_contra h
        exact hyn ⟨hsub hy,h⟩
      · rintro rfl
        exact ⟨hx,fun h => h.2 rfl⟩
    exact cantor_no_single x (he ▸ hU.sdiff (hfin.subset sdiff_subset).isClosed)
  obtain ⟨y,⟨hyU,hyA⟩,⟨n,rfl⟩⟩ := hd'.inter_open_nonempty _ (hU.sdiff hfin.isClosed) hne
  refine ⟨d n, hyU, ⟨n, ?_, rfl⟩⟩
  exact show N ≤ n from le_of_not_gt (fun (hh : n < N) => hyA ⟨n, hh, rfl⟩)

def DiffAt (d x : Cantor) (k : ℕ) : Prop := (∀ i : Fin k, x i = d i) ∧ x k ≠ d k

def bit (k : ℕ) : Bool := k % 2 == 1

def val (b : Bool) : ℤ := if b then 1 else 0

lemma open_diff (d : Cantor) (k : ℕ) : IsOpen {x | DiffAt d x k} := by
  have h : {x | DiffAt d x k} = (⋂ i : Fin k, {x : Cantor | x i = d i}) ∩ {x : Cantor | x k ≠ d k} := by
    ext x; simp [DiffAt]
  rw [h]
  have h1 (i : Fin k) : IsOpen {x : Cantor | x i = d i} :=
    (isOpen_discrete ({d i} : Set Bool)).preimage (show Continuous (fun x : Cantor => x (i : ℕ)) from continuous_apply _)
  exact (isOpen_iInter_of_finite h1).inter
    ((isClosed_singleton.preimage (show Continuous (fun x : Cantor => x k) from continuous_apply _)).isOpen_compl)

lemma flip_diff (d : Cantor) (k : ℕ) : DiffAt d (Function.update d k (!d k)) k := by
  constructor
  · intro i; simp [Function.update_of_ne (Nat.ne_of_lt i.isLt)]
  · simp

lemma unique_diff {d x : Cantor} {i j : ℕ} (hi : DiffAt d x i) (hj : DiffAt d x j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (hi.2 (hj.1 ⟨i,h⟩))
  · exact h
  · exact False.elim (hj.2 (hi.1 ⟨j,h⟩))

lemma exists_diff {d x : Cantor} (h : x ≠ d) : ∃ k, DiffAt d x k := by
  classical
  have he : ∃ k, x k ≠ d k := by contrapose! h; exact funext h
  exact ⟨Nat.find he, fun i => not_not.mp (Nat.find_min he i.isLt), Nat.find_spec he⟩

def graph (d : ℕ → Cantor) : Set (Cantor × Cantor) :=
  {u | ∀ n k, DiffAt (d n) u.1 k → u.2 n = bit k}

lemma rel_closed {T : Type} [TopologicalSpace T] {V : Type} [TopologicalSpace V] [T1Space V]
    (x : T → Cantor) (y : T → V) (hx : Continuous x) (hy : Continuous y) (d : Cantor) (v : ℕ → V) :
    IsClosed {t | ∀ k, DiffAt d (x t) k → y t = v k} := by
  have h : {t | ∀ k, DiffAt d (x t) k → y t = v k} =
      ⋂ k, (x ⁻¹' {s | DiffAt d s k})ᶜ ∪ y ⁻¹' {v k} := by ext t; simp [imp_iff_not_or]
  rw [h]
  exact isClosed_iInter fun k => ((open_diff d k).preimage hx).isClosed_compl.union (isClosed_singleton.preimage hy)

lemma graph_closed (d : ℕ → Cantor) : IsClosed (graph d) := by
  have h : graph d = ⋂ n, {u : Cantor × Cantor | ∀ k, DiffAt (d n) u.1 k → u.2 n = bit k} := by
    ext u; simp [graph]
  rw [h]
  exact isClosed_iInter fun n => rel_closed Prod.fst (fun u : Cantor × Cantor => u.2 n) continuous_fst
    ((continuous_apply n).comp continuous_snd) (d n) bit

lemma graph_surj (d : ℕ → Cantor) (x : Cantor) : ∃ b, (x,b) ∈ graph d := by
  classical
  let b n := if h : x ≠ d n then bit (Classical.choose (exists_diff h)) else false
  refine ⟨b, fun n k hk => ?_⟩
  have hn : x ≠ d n := fun he => hk.2 (congrFun he k)
  dsimp [b]
  rw [dif_pos hn, unique_diff (Classical.choose_spec (exists_diff hn)) hk]

lemma graph_eventually {d : ℕ → Cantor} (hd : Function.Injective d)
    {x b b' : Cantor} (h : (x,b) ∈ graph d) (h' : (x,b') ∈ graph d) :
    ∃ N : ℕ, ∀ n ≥ N, b n = b' n := by
  have he n (hn : x ≠ d n) : b n = b' n := by
    obtain ⟨k,hk⟩ := exists_diff hn
    exact (h n k hk).trans (h' n k hk).symm
  by_cases hn : ∃ n, x = d n
  · obtain ⟨i,hi⟩ := hn
    exact ⟨i+1, fun n hn => he n (fun eq => by have := hd (hi.symm.trans eq); omega)⟩
  · exact ⟨0, fun n _ => he n (fun eq => hn ⟨n,eq⟩)⟩

lemma obstruction {T : LightProfinite} (p : T ⟶ CS) (hp : Function.Surjective p) (hm : MinimalCover p)
    (d : ℕ → Cantor) (ds : ∀ n a b, p a = d n → p b = d n → a = b)
    (dd : ∀ N, Dense (d '' Ici N)) (y : ℕ → C(T, ℤ))
    (hy : ∀ t : T, ∃ N : ℕ, ∀ n ≥ N, ∀ k, DiffAt (d n) (p t) k → y n t = val (bit k)) : False := by
  let F (N : ℕ) : Set T := {t | ∀ n ≥ N, ∀ k, DiffAt (d n) (p t) k → y n t = val (bit k)}
  have hF (N : ℕ) : IsClosed (F N) := by
    have he : F N = ⋂ n : Ici N, {t : T | ∀ k, DiffAt (d n) (p t) k → y n t = val (bit k)} := by
      ext t; simp only [F, mem_setOf_eq, mem_iInter, Subtype.forall, mem_Ici]
    rw [he]
    exact isClosed_iInter fun n => rel_closed p (y n) p.hom.hom.continuous (y n).continuous (d n) (val ∘ bit)
  have hU : ⋃ N, F N = univ := eq_univ_of_forall (fun t => mem_iUnion.mpr (hy t))
  letI : Nonempty T := ⟨(hp (fun _ => false)).choose⟩
  obtain ⟨N,hNe⟩ := nonempty_interior_of_iUnion_of_closed hF hU
  let O := interior (F N)
  have ho : IsOpen (p '' (Oᶜ : Set T))ᶜ := ((isOpen_interior.isClosed_compl.isCompact.image p.hom.hom.continuous).isClosed).isOpen_compl
  obtain ⟨x,hxn,⟨n,hn,rfl⟩⟩ := (dd N).inter_open_nonempty _ ho (whole_fiber hm isOpen_interior hNe)
  obtain ⟨t,ht⟩ := hp (d n)
  have hto : t ∈ O := by by_contra ht'; exact hxn ⟨t,ht',ht⟩
  let U : Set T := O ∩ (fun t' => y n t') ⁻¹' {y n t}
  have hUopen : IsOpen U := isOpen_interior.inter ((isOpen_discrete _).preimage (y n).continuous)
  have htU : t ∈ U := ⟨hto,rfl⟩
  let V := (p '' Uᶜ)ᶜ
  have hV : V ∈ 𝓝 (d n) := by
    refine ((hUopen.isClosed_compl.isCompact.image p.hom.hom.continuous).isClosed.isOpen_compl).mem_nhds ?_
    rintro ⟨t',ht',he⟩
    exact ht' ((ds n t t' ht he) ▸ htU)
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((tendsto_flip (d n)).eventually_mem hV)
  have hh (k : ℕ) (hk : K ≤ k) : y n t = val (bit k) := by
    obtain ⟨a,ha⟩ := hp (Function.update (d n) k (!(d n) k))
    have haU : a ∈ U := by
      by_contra h
      exact hK k hk ⟨a,h,ha⟩
    exact (show y n a = y n t from haU.2).symm.trans
      (interior_subset haU.1 n hn k (ha ▸ flip_diff (d n) k))
  have h0 := hh (2*K) (by omega)
  have h1 := hh (2*K+1) (by omega)
  have he : val (bit (2*K)) = val (bit (2*K+1)) := h0.symm.trans h1
  simp [bit, val, show (2*K) % 2 = 0 by omega, show (2*K+1) % 2 = 1 by omega] at he

noncomputable abbrev freeP := lightProfiniteToLightCondSet ⋙ LightCondensed.free ℤ

noncomputable def sect (S : LightProfinite) (X : LightCondMod ℤ) :
    (freeP.obj S ⟶ X) ≃ (X.obj.obj (op S) : Type) :=
  ((LightCondensed.freeForgetAdjunction ℤ).homEquiv S.toCondensed X).trans J.yonedaEquiv

lemma sect_pre {S T : LightProfinite} {X : LightCondMod ℤ} (f : T ⟶ S) (g : freeP.obj S ⟶ X) :
    sect T X (freeP.map f ≫ g) = X.obj.map f.op (sect S X g) := by
  let adj := LightCondensed.freeForgetAdjunction ℤ
  exact (congrArg J.yonedaEquiv (adj.homEquiv_naturality_left (J.yoneda.map f) g)).trans
    (J.yonedaEquiv_naturality (adj.homEquiv _ _ g) f).symm

lemma sect_post {S : LightProfinite} {X Y : LightCondMod ℤ} (g : freeP.obj S ⟶ X) (f : X ⟶ Y) :
    sect S Y (g ≫ f) = f.hom.app (op S) (sect S X g) := by
  let adj := LightCondensed.freeForgetAdjunction ℤ
  exact congrArg J.yonedaEquiv (adj.homEquiv_naturality_right g f)

lemma descent {E B : LightProfinite} (π : E ⟶ B) (hπ : Function.Surjective π)
    {Q : LightCondMod ℤ} (x : Q.obj.obj (op E))
    (hx : Q.obj.map (pullback.fst π π).op x = Q.obj.map (pullback.snd π π).op x) :
    ∃ s : Q.obj.obj (op B), Q.obj.map π.op s = x := by
  letI : EffectiveEpi π := (LightProfinite.effectiveEpi_iff_surjective π).2 hπ
  let X := (LightCondensed.forget ℤ).obj Q
  have h := (LightCondensed.equalizerCondition X).bijective_mapToEqualizer_pullback π
  obtain ⟨s, hs⟩ := h.2 ⟨x, hx⟩
  exact ⟨s, congrArg Subtype.val hs⟩

lemma section_lift {P M Q : LightCondMod ℤ} [Projective P] {T : LightProfinite}
    (f : P ⟶ freeP.obj CS) (p : T ⟶ CS) (g : freeP.obj T ⟶ P) (hg : freeP.map p = g ≫ f)
    (q : M ⟶ Q) [Epi q] (x : Q.obj.obj (op CS)) :
    ∃ y : M.obj.obj (op T), q.hom.app (op T) y = Q.obj.map p.op x := by
  let a := (sect CS Q).symm x
  obtain ⟨b,hb⟩ := Projective.factors (f ≫ a) q
  refine ⟨sect T M (g ≫ b), ?_⟩
  rw [← sect_post, Category.assoc, hb, ← Category.assoc, ← hg, sect_pre]
  exact congrArg (Q.obj.map p.op) ((sect CS Q).apply_symm_apply x)

lemma section_top {E : LightProfinite} (π : E ⟶ CS) (hs : Function.Surjective π)
    {M Q W : LightCondMod ℤ} (q : M ⟶ Q) (incl : Q ⟶ W)
    (inj : ∀ S : LightProfiniteᵒᵖ, Function.Injective (incl.hom.app S))
    (a : M.obj.obj (op E))
    (he : ∀ (L : LightProfinite) (r s : L ⟶ E), r ≫ π = s ≫ π →
      W.obj.map r.op (incl.hom.app (op E) (q.hom.app (op E) a)) =
        W.obj.map s.op (incl.hom.app (op E) (q.hom.app (op E) a))) :
    ∃ x : Q.obj.obj (op CS), Q.obj.map π.op x = q.hom.app (op E) a := by
  apply descent π hs
  apply inj
  rw [LightCondMod.hom_naturality_apply, LightCondMod.hom_naturality_apply]
  exact he _ _ _ pullback.condition

lemma compare {E T : LightProfinite} (π : E ⟶ CS) (p : T ⟶ CS)
    {M Q W : LightCondMod ℤ} (q : M ⟶ Q) (incl : Q ⟶ W)
    (a : M.obj.obj (op E)) (y : M.obj.obj (op T))
    (x : Q.obj.obj (op CS))
    (ha : Q.obj.map π.op x = q.hom.app (op E) a)
    (hy : q.hom.app (op T) y = Q.obj.map p.op x)
    {L : LightProfinite} (r : L ⟶ T) (s : L ⟶ E) (h : r ≫ p = s ≫ π) :
    W.obj.map r.op (incl.hom.app (op T) (q.hom.app (op T) y)) =
      W.obj.map s.op (incl.hom.app (op E) (q.hom.app (op E) a)) := by
  rw [← LightCondMod.hom_naturality_apply ℤ incl r.op _, ← LightCondMod.hom_naturality_apply ℤ incl s.op _, hy, ← ha]
  congr 1
  have H : Q.obj.map (r ≫ p).op x = Q.obj.map (s ≫ π).op x := congrArg (fun m : L ⟶ CS => Q.obj.map m.op x) h
  simpa only [op_comp, Functor.map_comp, ModuleCat.comp_apply] using H

noncomputable def moduleSheaf (F : LightProfiniteᵒᵖ ⥤ ModuleCat ℤ) (X : LightCondSet)
    (E : F ⋙ CategoryTheory.forget (ModuleCat ℤ) ≅ X.obj) : LightCondMod ℤ := by
  letI : PreservesFiniteProducts (F ⋙ CategoryTheory.forget (ModuleCat ℤ)) := ⟨fun _ => preservesLimitsOfShape_of_natIso E.symm⟩
  exact LightCondensed.ofSheafForgetLightProfinite F
    (regularTopology.equalizerCondition_of_natIso E.symm (LightCondensed.equalizerCondition X))

noncomputable def seqP : LightProfiniteᵒᵖ ⥤ ModuleCat ℤ where
  obj S := ModuleCat.of ℤ (ℕ → C(↑(unop S), ℤ))
  map {S T} f := ModuleCat.ofHom {
    toFun := fun x n => (x n).comp f.unop.hom.hom
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  map_id := by intro S; ext x n t; rfl
  map_comp := by intro S T U f g; ext x n t; rfl

noncomputable def seqM : LightCondMod ℤ := by
  let X : LightCondSet := topCatToLightCondSet.obj (TopCat.of (ℕ → ℤ))
  exact moduleSheaf seqP X (NatIso.ofComponents (fun S => Equiv.toIso {
    toFun := fun x => (show C(↑(unop S), ℕ → ℤ) from ⟨fun s n => x n s, continuous_pi fun n => (x n).continuous⟩)
    invFun := fun x n => let x' : C(↑(unop S), ℕ → ℤ) := x; ⟨fun s => x' s n, (continuous_apply n).comp x'.continuous⟩
    left_inv := by intro x; rfl
    right_inv := by intro x; rfl }) (by intros; rfl))

abbrev EventuallyEqSeq (x y : ℕ → ℤ) := ∃ N : ℕ, ∀ n ≥ N, x n = y n

noncomputable def tails : Submodule ℤ (ℕ → ℤ) where
  carrier := {x | EventuallyEqSeq x 0}
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨i, hi⟩ ⟨j, hj⟩
    exact ⟨max i j, fun n hn => by change x n + y n = 0; rw [hi n (by omega), hj n (by omega)]; rfl⟩
  smul_mem' := by
    rintro c x ⟨i, hi⟩
    exact ⟨i, fun n hn => by change c • x n = 0; rw [hi n hn]; simp⟩

abbrev A := (ℕ → ℤ) ⧸ tails

noncomputable def allP : LightProfiniteᵒᵖ ⥤ ModuleCat ℤ where
  obj S := ModuleCat.of ℤ (↑(unop S) → A)
  map f := ModuleCat.ofHom {
    toFun := fun x s => x (f.unop s)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  map_id := by intro S; ext x s; rfl
  map_comp := by intro S T U f g; ext x s; rfl

noncomputable def allM : LightCondMod ℤ := by
  letI : TopologicalSpace A := ⊤
  let X : LightCondSet := topCatToLightCondSet.obj (TopCat.of A)
  exact moduleSheaf allP X (NatIso.ofComponents (fun S => Equiv.toIso {
    toFun := fun x => (show C(↑(unop S), A) from ⟨x, continuous_top⟩)
    invFun := fun x => let x' : C(↑(unop S), A) := x; fun t => x' t
    left_inv := by intro x; rfl
    right_inv := by intro x; rfl }) (by intros; rfl))

noncomputable def ev : seqM ⟶ allM := ⟨{
  app := fun S => ModuleCat.ofHom {
    toFun := fun x s => tails.mkQ (fun n => x n s)
    map_add' := by intros; exact funext fun _ => map_add tails.mkQ _ _
    map_smul' := by intros; exact funext fun _ => map_smul tails.mkQ _ _ }
  naturality := by intros; ext x; rfl }⟩

noncomputable def quo : LightCondMod ℤ := image ev
noncomputable def q : seqM ⟶ quo := factorThruImage ev
noncomputable def incl : quo ⟶ allM := image.ι ev
lemma q_epi : Epi q := inferInstanceAs (Epi (factorThruImage ev))
lemma incl_injective (S : LightProfiniteᵒᵖ) : Function.Injective (incl.hom.app S) := by
  apply (ModuleCat.mono_iff_injective _).1
  letI : Mono incl := inferInstanceAs (Mono (image.ι ev))
  change Mono (((sheafToPresheaf J (ModuleCat ℤ)) ⋙ (evaluation _ _).obj S).map incl)
  infer_instance

lemma incl_q_apply (S : LightProfinite) (x : seqM.obj.obj (op S)) (s : S) :
    (incl.hom.app (op S) (q.hom.app (op S) x) : S → A) s = tails.mkQ (fun n => x n s) := by
  have h : q ≫ incl = ev := image.fac ev
  exact congrArg (fun f : seqM ⟶ allM => (f.hom.app (op S) x : S → A) s) h

lemma tails_eq (x y : ℕ → ℤ) : tails.mkQ x = tails.mkQ y ↔ EventuallyEqSeq x y := by
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  change (∃ N : ℕ, ∀ n ≥ N, x n - y n = 0) ↔ _
  simp only [sub_eq_zero]

lemma makes_section {E : LightProfinite} (π : E ⟶ CS) (hs : Function.Surjective π)
    (a : ℕ → C(E, ℤ))
    (ha : ∀ e e' : E, π e = π e' → EventuallyEqSeq (fun n => a n e) (fun n => a n e')) :
    ∃ x : quo.obj.obj (op CS), quo.obj.map π.op x = q.hom.app (op E) a := by
  apply section_top π hs q incl incl_injective a
  intro L r s he
  change (fun t : L => (incl.hom.app (op E) (q.hom.app (op E) a) : E → A) (r t)) =
    (fun t : L => (incl.hom.app (op E) (q.hom.app (op E) a) : E → A) (s t))
  funext t
  exact (incl_q_apply E a (r t)).trans <|
    (tails_eq _ _).2 (ha _ _ (ConcreteCategory.congr_hom he t)) |>.trans (incl_q_apply E a (s t)).symm

lemma compare_at {E T : LightProfinite} (π : E ⟶ CS) (p : T ⟶ CS)
    (a : ℕ → C(E, ℤ)) (y : ℕ → C(T, ℤ)) (x : quo.obj.obj (op CS))
    (ha : quo.obj.map π.op x = q.hom.app (op E) a)
    (hy : q.hom.app (op T) y = quo.obj.map p.op x)
    (t : T) (e : E) (hte : p t = π e) : EventuallyEqSeq (fun n => y n t) (fun n => a n e) := by
  let L := LightProfinite.of PUnit
  let r : L ⟶ T := CompHausLike.const L t
  let s : L ⟶ E := CompHausLike.const L e
  have he : r ≫ p = s ≫ π := by ext u k; exact congrFun hte k
  have hc := compare π p q incl a y x ha hy r s he
  have h : (incl.hom.app (op T) (q.hom.app (op T) y) : T → A) t =
      (incl.hom.app (op E) (q.hom.app (op E) a) : E → A) e :=
    congrFun (show (_ : L → A) = _ from hc) PUnit.unit
  exact (tails_eq _ _).1 ((incl_q_apply T y t).symm.trans (h.trans (incl_q_apply E a e)))

lemma project_data [EnoughProjectives (LightCondMod ℤ)] :
    ∃ (P : LightCondMod ℤ) (_ : Projective P) (T : LightProfinite) (p : T ⟶ CS),
      Function.Surjective p ∧ ∃ (f : P ⟶ freeP.obj CS) (g : freeP.obj T ⟶ P), freeP.map p = g ≫ f := by
  obtain ⟨a⟩ := EnoughProjectives.presentation (freeP.obj CS)
  letI : Epi a.f := a.epi
  obtain ⟨T,p,g,hp,hg⟩ := LightCondMod.factorsThru_lightProfinite_epi_of_epi ℤ a.f (𝟙 _)
  exact ⟨a.p, a.projective, T, p, (LightProfinite.epi_iff_surjective p).1 hp, a.f, g, by simpa using hg⟩

set_option maxHeartbeats 800000 in
lemma cover_impossible {P : LightCondMod ℤ} [Projective P] {T : LightProfinite}
    (p : T ⟶ CS) (hp : Function.Surjective p) (hm : MinimalCover p)
    (f : P ⟶ freeP.obj CS) (g : freeP.obj T ⟶ P) (hg : freeP.map p = g ≫ f) : False := by
  obtain ⟨d,hd,ds,dd⟩ := centers _ (dense_single p hp hm)
  letI : CompactSpace (graph d) := isCompact_iff_compactSpace.mp (graph_closed d).isCompact
  let E := LightProfinite.of (graph d)
  let π : E ⟶ CS := CompHausLike.ofHom _ ⟨fun e => e.1.1, continuous_fst.comp continuous_subtype_val⟩
  have hπ : Function.Surjective π := by
    intro x
    obtain ⟨b,hb⟩ := graph_surj d x
    exact ⟨⟨(x,b),hb⟩,rfl⟩
  have hv : Continuous val := continuous_of_discreteTopology
  let a : ℕ → C(E, ℤ) := fun n => ⟨fun e => val (e.1.2 n),
    hv.comp ((show Continuous (fun b : Cantor => b n) from continuous_apply n).comp
      (continuous_snd.comp (continuous_subtype_val : Continuous (Subtype.val : graph d → Cantor × Cantor))))⟩
  obtain ⟨x,hx⟩ := makes_section π hπ a (by
    intro e e' he
    have he' : e.1.1 = e'.1.1 := he
    have h : (e.1.1,e'.1.2) ∈ graph d := he'.symm ▸ e'.2
    obtain ⟨N,hN⟩ := graph_eventually hd e.2 h
    exact ⟨N, fun n hn => congrArg val (hN n hn)⟩)
  letI : Epi q := q_epi
  obtain ⟨y,hy⟩ := section_lift f p g hg q x
  apply obstruction p hp hm d ds dd y
  intro t
  obtain ⟨b,hb⟩ := graph_surj d (p t)
  let e : E := ⟨(p t,b),hb⟩
  obtain ⟨N,hN⟩ := compare_at π p a y x hx hy t e rfl
  exact ⟨N, fun n hn k hk => (hN n hn).trans (congrArg val (hb n k hk))⟩

end OMA489388

open OMA489388

theorem OMA.solution : type_of% @OMA.S_mo_489388.main := by
  intro h
  letI : EnoughProjectives (LightCondMod ℤ) := h
  obtain ⟨P,hP,T₀,p₀,hp₀,f,g₀,hg₀⟩ := project_data
  letI : Projective P := hP
  obtain ⟨T,i,hp,hm⟩ := shrink p₀ hp₀
  apply cover_impossible (i ≫ p₀) hp hm f (freeP.map i ≫ g₀)
  rw [Functor.map_comp, hg₀, Category.assoc]