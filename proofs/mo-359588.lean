import OMAStatements.S_mo_359588

open Set TopologicalSpace Filter Topology

namespace OMA.TreeSpace

abbrev Fine := ℕ → Bool
abbrev fineTopo : TopologicalSpace Fine := inferInstance
abbrev cyl (x : Fine) (n : ℕ) := PiNat.cylinder x n

def cover (U : Set Fine) (n : ℕ) : Prop :=
  ∀ ⦃x y : Fine⦄, x ∈ U → y ∈ cyl x n → y ∈ U

def cut (n : ℕ) (x : Fine) : Fine := fun i => if i < n then x i else false

def level (n : ℕ) : Set Fine := Set.range (cut n)

theorem level_finite (n : ℕ) : (level n).Finite := by
  let extn : (Fin n → Bool) → Fine := fun a i => if h : i < n then a ⟨i,h⟩ else false
  apply (Set.finite_range extn).subset
  rintro _ ⟨x, rfl⟩
  exact ⟨fun i => x i, by funext i; by_cases h : i < n <;> simp [extn, cut, h]⟩

theorem cut_level {n m : ℕ} (h : n ≤ m) (x : Fine) : cut n x ∈ level m := by
  use cut n x
  funext i
  by_cases hi : i < m
  · simp [cut, hi]
  · have hn : ¬ i < n := by omega
    simp [cut, hi, hn]

def Edge (x y : Fine) : Prop := ∃ (n : ℕ) (z : Fine),
  (x = cut n z ∧ y = cut (n+1) z) ∨ (y = cut n z ∧ x = cut (n+1) z)

theorem edge_cases {x y : Fine} (h : Edge x y) (m : ℕ) :
    y ∈ cyl x m ∨ (x ∈ level m ∧ y ∈ level m) := by
  obtain ⟨n,z,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := h
  all_goals
    by_cases hm : m ≤ n
    · left
      intro i hi
      have h₁ : i < n := by omega
      have h₂ : i < n+1 := by omega
      simp [cut, h₁, h₂]
    · right
      exact ⟨cut_level (by omega) _, cut_level (by omega) _⟩

theorem fine_basis {s : Set Fine} {x : Fine} (hs : IsOpen s) (hx : x ∈ s) :
    ∃ n, cyl x n ⊆ s := by
  obtain ⟨v, ⟨y, n, rfl⟩, hv, hvs⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => Bool)).exists_subset_of_mem_open hx hs
  refine ⟨n, ?_⟩
  change PiNat.cylinder x n ⊆ s
  rwa [PiNat.mem_cylinder_iff_eq.mp hv]

theorem cyl_open (x : Fine) (n : ℕ) : IsOpen (cyl x n) :=
  PiNat.isOpen_cylinder (fun _ : ℕ => Bool) x n

theorem cyl_closed (x : Fine) (n : ℕ) : IsClosed (cyl x n) := by
  change IsClosed (PiNat.cylinder x n)
  rw [PiNat.cylinder_eq_pi]
  exact isClosed_set_pi fun i _ => isClosed_singleton

theorem cyl_cover (x : Fine) {n m : ℕ} (h : n ≤ m) : cover (cyl x n) m := by
  intro a b ha hb i hi
  exact (hb i (hi.trans_le h)).trans (ha i hi)

theorem cyl_not_finite (x : Fine) (n : ℕ) : ¬ (cyl x n).Finite := by
  let g (k : ℕ) : Fine := fun i => if i < n then x i else decide (i = n+k)
  have hg : Function.Injective g := by
    intro k l h
    have h' := congrFun h (n+k)
    have hn : ¬ n+k < n := by omega
    simpa [g, hn] using h'
  intro h
  have h' : (Set.range g).Finite := h.subset (by
    rintro _ ⟨k,rfl⟩ i hi
    simp [g,hi])
  exact Set.infinite_univ.not_finite (by simpa only [Set.preimage_range] using h'.preimage hg.injOn)

def Open (U : Set Fine) : Prop := IsOpen U ∧
  ∀ ⦃x y : Fine⦄, x ∈ U → Edge x y → IsOpen (insert y U)

abbrev coarse : TopologicalSpace Fine where
  IsOpen := Open
  isOpen_univ := by
    refine ⟨isOpen_univ, ?_⟩
    intro x y hx he
    rw [insert_eq_of_mem (mem_univ y)]
    exact isOpen_univ
  isOpen_inter := by
    intro U V hU hV
    refine ⟨hU.1.inter hV.1, ?_⟩
    intro x y hx he
    rw [insert_inter_distrib]
    exact (hU.2 hx.1 he).inter (hV.2 hx.2 he)
  isOpen_sUnion := by
    intro S hS
    refine ⟨isOpen_sUnion fun U hU => (hS U hU).1, ?_⟩
    intro x y hx he
    obtain ⟨U,hU,hx⟩ := mem_sUnion.mp hx
    have h : insert y (⋃₀ S) = insert y U ∪ ⋃₀ S := by
      ext a
      have hsub : a ∈ U → a ∈ ⋃₀ S := fun ha => mem_sUnion.mpr ⟨U,hU,ha⟩
      simp only [mem_insert_iff, mem_union]
      tauto
    rw [h]
    exact ((hS U hU).2 hx he).union (isOpen_sUnion fun V hV => (hS V hV).1)

theorem id_cont : @Continuous Fine Fine fineTopo coarse id :=
  (@continuous_def Fine Fine fineTopo coarse id).mpr fun _ hs => (show Open _ from hs).1

theorem compact : @CompactSpace Fine coarse := by
  apply @CompactSpace.mk Fine coarse
  have h := @IsCompact.image Fine Fine fineTopo coarse (univ : Set Fine) id isCompact_univ id_cont
  simpa only [Set.image_id] using h

theorem tOne : @T1Space Fine coarse := by
  refine @T1Space.mk Fine coarse (fun x => ?_)
  apply (@isOpen_compl_iff Fine {x} coarse).mp
  change Open ({x}ᶜ : Set Fine)
  refine ⟨isClosed_singleton.isOpen_compl, ?_⟩
  intro a b _ _
  by_cases h : b = x
  · subst b
    have h' : insert x ({x}ᶜ : Set Fine) = univ := by
      ext a
      simp only [mem_insert_iff, mem_compl_iff, mem_singleton_iff, mem_univ, iff_true]
      exact em (a = x)
    rw [h']
    exact isOpen_univ
  · rw [insert_eq_of_mem (show b ∈ ({x}ᶜ : Set Fine) from h)]
    exact isClosed_singleton.isOpen_compl

theorem patch_open {V F : Set Fine} (hV : IsOpen V) (hF : F.Finite)
    (hn : ∀ ⦃a b⦄, a ∈ V \ F → Edge a b → b ∈ V) : Open (V \ F) := by
  refine ⟨hV.sdiff hF.isClosed, ?_⟩
  intro a b ha he
  have hb := hn ha he
  have eq : insert b (V \ F) = V \ (F \ {b}) := by
    ext z
    by_cases h : z = b
    · subst z
      simp [hb]
    · simp [h]
  rw [eq]
  exact hV.sdiff (hF.subset sdiff_subset).isClosed

def cross (V : Set Fine) : Set Fine := {a | a ∈ V ∧ ∃ b, Edge a b ∧ b ∉ V}

theorem cross_level {V : Set Fine} {n : ℕ} (hV : cover V n) : cross V ⊆ level n := by
  rintro a ⟨ha,b,he,hb⟩
  rcases edge_cases he n with h | h
  · exact (hb (hV ha h)).elim
  · exact h.1

theorem open_cross_patch {V A : Set Fine} {l : ℕ} (hV : IsOpen V) (hc : cover V l)
    (hA : A ⊆ level l) : Open (V \ (A ∪ cross V)) := by
  refine patch_open hV ((level_finite l).subset (union_subset hA (cross_level hc))) ?_
  intro a b ha he
  by_contra hb
  exact ha.2 (Or.inr ⟨ha.1,b,he,hb⟩)

theorem neighborhoods {S : Set Fine} {x : Fine} (hS : Open S) (hx : x ∈ S) :
    ∃ (V A : Set Fine) (l : ℕ), IsOpen V ∧ IsClosed V ∧ cover V l ∧ A ⊆ level l ∧
      x ∈ V \ (A ∪ cross V) ∧ (V \ A) ⊆ S ∧ (∀ a ∈ A, Edge x a) := by
  classical
  obtain ⟨m,hm⟩ := fine_basis hS.1 hx
  let D : Set Fine := {y | y ∈ level m ∧ Edge x y}
  have hD : D.Finite := (level_finite m).subset fun _ hy => hy.1
  letI := hD.fintype
  have ex : ∀ y : D, ∃ n, cyl y.val n ⊆ insert y.val S := fun y =>
    fine_basis (hS.2 hx y.property.2) (mem_insert _ _)
  choose k hk using ex
  let V := cyl x m ∪ ⋃ y : D, cyl y.val (k y)
  let l := max m (Finset.univ.sup k)
  have ml : m ≤ l := le_max_left _ _
  have kl (y : D) : k y ≤ l := (Finset.le_sup (f := k) (Finset.mem_univ y)).trans (le_max_right _ _)
  have xV : x ∈ V := Or.inl (PiNat.self_mem_cylinder _ _)
  have hn (y : Fine) (he : Edge x y) : y ∈ V := by
    rcases edge_cases he m with h | h
    · exact Or.inl h
    · exact Or.inr (mem_iUnion.mpr ⟨⟨y,h.2,he⟩,PiNat.self_mem_cylinder _ _⟩)
  refine ⟨V,D \ S,l, (cyl_open ..).union (isOpen_iUnion fun y => cyl_open ..),
    (cyl_closed ..).union (isClosed_iUnion_of_finite fun y => cyl_closed ..), ?_, ?_,
    ⟨xV, ?_⟩, ?_, fun a ha => ha.1.2⟩
  · intro a b ha hb
    rcases ha with ha | ha
    · exact Or.inl (cyl_cover x ml ha hb)
    · obtain ⟨y,hy⟩ := mem_iUnion.mp ha
      exact Or.inr (mem_iUnion.mpr ⟨y,cyl_cover y.val (kl y) hy hb⟩)
  · rintro a ⟨⟨⟨z,rfl⟩,_⟩,_⟩
    exact cut_level ml z
  · rintro (ha | ⟨_,y,he,hy⟩)
    · exact ha.2 hx
    · exact hy (hn y he)
  · rintro a ⟨ha,hnot⟩
    rcases ha with ha | ha
    · exact hm ha
    · obtain ⟨y,hy⟩ := mem_iUnion.mp ha
      rcases mem_insert_iff.mp (hk y hy) with rfl | ha
      · by_contra h
        exact hnot ⟨y.property,h⟩
      · exact ha

theorem patch_compact {V A : Set Fine} {x : Fine} (hV : IsClosed V)
    (hx : x ∈ V \ A) (he : ∀ a ∈ A, Edge x a) : @IsCompact Fine coarse (V \ A) := by
  classical
  apply @isCompact_of_finite_subcover Fine coarse
  intro ι U hU hsub
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hsub hx)
  have hext : IsOpen (U i₀ ∪ A) := by
    have eq : U i₀ ∪ A = U i₀ ∪ ⋃ a : A, insert a.val (U i₀) := by
      ext a
      simp only [mem_union, mem_iUnion, mem_insert_iff]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr ⟨⟨a,h⟩,Or.inl rfl⟩
      · rintro (h | ⟨b,rfl | h⟩)
        · exact Or.inl h
        · exact Or.inr b.property
        · exact Or.inl h
    rw [eq]
    exact (show Open _ from hU i₀).1.union (isOpen_iUnion fun a =>
      (show Open _ from hU i₀).2 hi₀ (he a.val a.property))
  let W (i : ι) := if i = i₀ then U i ∪ A else U i
  have hWo : ∀ i, IsOpen (W i) := by
    intro i
    by_cases hi : i = i₀
    · subst i
      simpa [W] using hext
    · simpa [W, hi] using (show Open _ from hU i).1
  have hWU (i : ι) : U i ⊆ W i := by
    intro a ha
    by_cases hi : i = i₀
    · subst i
      simp [W, ha]
    · simp [W, hi, ha]
  have hcover : V ⊆ ⋃ i, W i := by
    intro a ha
    by_cases h : a ∈ A
    · exact mem_iUnion.mpr ⟨i₀, by simp [W, h]⟩
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (hsub ⟨ha,h⟩)
      exact mem_iUnion.mpr ⟨i,hWU i hi⟩
  obtain ⟨t, ht⟩ := hV.isCompact.elim_finite_subcover W hWo hcover
  refine ⟨t, ?_⟩
  intro a ha
  obtain ⟨i,hi⟩ := mem_iUnion.mp (ht ha.1)
  obtain ⟨hit, hiW⟩ := mem_iUnion.mp hi
  refine mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hit, ?_⟩⟩
  by_cases h : i = i₀
  · subst i
    simpa [W, ha.2] using hiW
  · simpa [W, h] using hiW

theorem local_compact : @LocallyCompactSpace Fine coarse := by
  refine @LocallyCompactSpace.mk Fine coarse (fun x N hN => ?_)
  obtain ⟨S, hSN, hS, hx⟩ := (@mem_nhds_iff Fine coarse x N).mp hN
  obtain ⟨V,A,l,hV,hVc,hc,hA,hx',hsub,he⟩ := neighborhoods hS hx
  have hO := open_cross_patch hV hc hA
  have hdiff : V \ (A ∪ cross V) ⊆ V \ A := fun _ hz => ⟨hz.1, fun h => hz.2 (Or.inl h)⟩
  have hx'' := hdiff hx'
  exact ⟨V \ A, (@mem_nhds_iff Fine coarse x _).mpr ⟨_,hdiff,hO,hx'⟩,
    hsub.trans hSN, patch_compact hVc hx'' he⟩

def small (n : ℕ) : Set (Set Fine) :=
  (fun p : Set Fine × Set Fine => cut n ⁻¹' p.1 \ p.2) '' ((𝒫 (level n)) ×ˢ (𝒫 (level n)))

theorem small_finite (n : ℕ) : (small n).Finite :=
  (((level_finite n).powerset).prod (level_finite n).powerset).image _

theorem small_mem {V F : Set Fine} {n : ℕ} (hV : cover V n) (hF : F ⊆ level n) :
    V \ F ∈ small n := by
  refine ⟨(V ∩ level n,F), ⟨inter_subset_right, hF⟩, ?_⟩
  have eq : cut n ⁻¹' (V ∩ level n) = V := by
    ext x
    change (cut n x ∈ V ∧ cut n x ∈ level n) ↔ x ∈ V
    have hx : cut n x ∈ cyl x n := fun i hi => by simp [cut,hi]
    exact ⟨fun h => hV h.1 ((PiNat.mem_cylinder_comm _ _ _).mp hx),
      fun h => ⟨hV h hx,⟨x,rfl⟩⟩⟩
  change cut n ⁻¹' (V ∩ level n) \ F = V \ F
  rw [eq]

def basis : Set (Set Fine) := (⋃ n, small n) ∩ {S | Open S}

theorem second : @SecondCountableTopology Fine coarse := by
  have hB : @IsTopologicalBasis Fine coarse basis := by
    apply @isTopologicalBasis_of_isOpen_of_nhds Fine coarse
    · exact fun _ h => h.2
    · intro x S hx hS
      obtain ⟨V,A,l,hV,_,hc,hA,hx',hsub,_⟩ := neighborhoods hS hx
      refine ⟨V \ (A ∪ cross V), ⟨mem_iUnion.mpr ⟨l,small_mem hc (union_subset hA (cross_level hc))⟩,
        open_cross_patch hV hc hA⟩,hx',?_⟩
      exact fun a ha => hsub ⟨ha.1, fun hn => ha.2 (Or.inl hn)⟩
  exact @IsTopologicalBasis.secondCountableTopology Fine coarse basis hB
    ((Set.countable_iUnion fun n => (small_finite n).countable).mono inter_subset_left)

theorem pi_basis {U : Set Fine} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ W : Set Fine, Open W ∧ W.Nonempty ∧ W ⊆ U := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨n,hn⟩ := fine_basis hU hx
  let V := cyl x n
  refine ⟨V \ level n, patch_open (cyl_open ..) (level_finite n) ?_, ?_, sdiff_subset.trans hn⟩
  · intro a b ha he
    rcases edge_cases he n with h | h
    · exact cyl_cover x le_rfl ha.1 h
    · exact (ha.2 h.1).elim
  · by_contra h
    exact cyl_not_finite x n ((level_finite n).subset fun a ha => by
      by_contra hn'
      exact h ⟨a,ha,hn'⟩)

theorem baire : @BaireSpace Fine coarse := by
  refine @BaireSpace.mk Fine coarse (fun f ho hd => ?_)
  have hdf (n : ℕ) : Dense (f n) := dense_iff_inter_open.mpr (by
    intro U hU hne
    obtain ⟨W,hW,hWne,hWU⟩ := pi_basis hU hne
    obtain ⟨a,ha,haf⟩ := (@dense_iff_inter_open Fine coarse _).mp (hd n) W hW hWne
    exact ⟨a,hWU ha,haf⟩)
  have h := dense_iInter_of_isOpen_nat (fun n => (show Open _ from ho n).1) hdf
  exact (@dense_iff_inter_open Fine coarse _).mpr fun U hU hne =>
    h.inter_open_nonempty U (show Open _ from hU).1 hne

theorem edge_values {f : Fine → ℝ} (hf : @Continuous Fine ℝ coarse inferInstance f)
    {x y : Fine} (he : Edge x y) : f x = f y := by
  by_contra hne
  obtain ⟨U,V,hU,hV,hx,hy,hdis⟩ := t2_separation hne
  have hp := (@continuous_def Fine ℝ coarse inferInstance f).mp hf
  have hO : Open (f ⁻¹' U) := hp U hU
  have hP : Open (f ⁻¹' V) := hp V hV
  obtain ⟨n,hn⟩ := fine_basis ((hO.2 hx he).inter hP.1) ⟨mem_insert _ _,hy⟩
  refine cyl_not_finite y n ((Set.finite_singleton y).subset ?_)
  intro z hz
  obtain ⟨hz₁,hz₂⟩ := hn hz
  rcases mem_insert_iff.mp hz₁ with rfl | hz₁
  · exact mem_singleton _
  · exact (Set.disjoint_left.mp hdis hz₁ hz₂).elim

theorem constant {f : Fine → ℝ} (hf : @Continuous Fine ℝ coarse inferInstance f) (x : Fine) :
    f x = f (fun _ => false) := by
  have hcuts (n : ℕ) : f (cut n x) = f (fun _ => false) := by
    induction n with
    | zero => rfl
    | succ n ih => exact (edge_values hf ⟨n,x,Or.inr ⟨rfl,rfl⟩⟩).trans ih
  have hf' : Continuous f := continuous_def.mpr fun S hS =>
    (show Open _ from (@continuous_def Fine ℝ coarse inferInstance f).mp hf S hS).1
  by_contra hn
  let U := f ⁻¹' {f (fun _ => false)}ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl.preimage hf'
  obtain ⟨n,hsub⟩ := fine_basis hU (show x ∈ U from hn)
  exact (show cut n x ∈ U from hsub (fun i hi => by simp [cut, hi])) (hcuts n)

end OMA.TreeSpace

open OMA.TreeSpace in
theorem OMA.solution : type_of% @OMA.S_mo_359588.main := by
  intro h
  letI : TopologicalSpace Fine := coarse
  haveI : CompactSpace Fine := compact
  haveI : T1Space Fine := tOne
  haveI : LocallyCompactSpace Fine := local_compact
  haveI : SecondCountableTopology Fine := second
  haveI : BaireSpace Fine := baire
  haveI : Nontrivial Fine := ⟨⟨fun _ => false, fun _ => true,
    fun he => Bool.noConfusion (congrFun he 0)⟩⟩
  obtain ⟨f,hf,x,y,hxy⟩ := h Fine
  exact hxy ((constant hf x).trans (constant hf y).symm)