import OMAStatements.S_mo_483983

open OMA.S_mo_483983 Function Set
namespace OMA

abbrev ConeIso {A B : Type*} [PartialOrder A] [PartialOrder B] (a : A) (b : B) :=
  Set.Iic a ≃o Set.Iic b

def ConeNear (A B : Type*) [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B] : Prop :=
  ∀ b : B, b ≠ ⊥ → ∃ a : A, ∃ c ≤ b, c ≠ ⊥ ∧ Nonempty (ConeIso a c)

lemma coneDensity {A B : Type*} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
    (h : ForcesSameExtension A B) : ConeNear A B := by
  classical
  intro b hb
  obtain ⟨f, hf⟩ := h
  let v (r : B → A) := ⨅ x : B, bihimp (f (r x)) x
  have hv : (⨆ r, v r) = ⊤ := hf
  have ex : ∃ r, b ⊓ v r ≠ ⊥ := by
    by_contra! hn
    apply hb
    calc
      b = b ⊓ (⨆ r, v r) := by rw [hv, inf_top_eq]
      _ = ⨆ r, b ⊓ v r := inf_iSup_eq _ _
      _ = ⊥ := by simp [hn]
  obtain ⟨r, hr⟩ := ex
  let c := b ⊓ v r
  have he (x : B) : c ⊓ f (r x) = c ⊓ x := by
    have hc : c ≤ bihimp (f (r x)) x := inf_le_right.trans (iInf_le _ x)
    unfold bihimp at hc
    have h1 : c ⊓ f (r x) ≤ x := le_himp_iff.mp (hc.trans inf_le_right)
    have h2 : c ⊓ x ≤ f (r x) := le_himp_iff.mp (hc.trans inf_le_left)
    exact le_antisymm (le_inf inf_le_left h1) (le_inf inf_le_left h2)
  let k : A := ⨆ x : {x : A // c ⊓ f x = ⊥}, (x : A)
  have hk : c ⊓ f k = ⊥ := by
    dsimp only [k]
    rw [map_iSup, inf_iSup_eq]
    exact iSup_eq_bot.mpr fun i => i.property
  have kernel {x : A} (hx : c ⊓ f x = ⊥) : x ≤ k := le_iSup (fun x : {x : A // c ⊓ f x = ⊥} => (x : A)) ⟨x, hx⟩
  have hle {x y : A} (hx : x ≤ kᶜ) (hxy : c ⊓ f x ≤ c ⊓ f y) : x ≤ y := by
    have hxy' : c ⊓ f x ≤ f y := hxy.trans inf_le_right
    have hd : c ⊓ f (x \ y) = ⊥ := by
      rw [_root_.sdiff_eq, map_inf, map_compl, ← inf_assoc]
      exact bot_unique ((inf_le_inf_right _ hxy').trans_eq inf_compl_eq_bot)
    have hdk : x \ y ≤ k := kernel hd
    have hd' : x \ y = ⊥ := bot_unique ((le_inf hdk (sdiff_le.trans hx)).trans_eq inf_compl_eq_bot)
    exact sdiff_eq_bot_iff.mp hd'
  have htop : c ⊓ f kᶜ = c := by
    rw [map_compl, ← _root_.sdiff_eq, sdiff_eq_self_iff_disjoint, disjoint_iff_inf_le, inf_comm, hk]
  let g : Set.Iic kᶜ → Set.Iic c := fun x => ⟨c ⊓ f x, inf_le_left⟩
  have hsur : Function.Surjective g := by
    intro x
    refine ⟨⟨r x ⊓ kᶜ, inf_le_right⟩, Subtype.ext ?_⟩
    change c ⊓ f (r x ⊓ kᶜ) = _
    rw [map_inf, inf_comm (f (r x)), ← inf_assoc, htop, he, inf_eq_right.mpr x.property]
  refine ⟨kᶜ, c, inf_le_left, hr, ⟨⟨Equiv.ofBijective g ⟨?_, hsur⟩, ?_⟩⟩⟩
  · intro x y hxy
    exact Subtype.ext (le_antisymm (hle x.property (le_of_eq (congrArg Subtype.val hxy)))
      (hle y.property (le_of_eq (congrArg Subtype.val hxy.symm))))
  · intro x y
    refine ⟨hle x.property, fun hxy => inf_le_inf_left _ (inf_eq_left.mp ?_)⟩
    rw [← map_inf, inf_eq_left.mpr (show x.1 ≤ y.1 from hxy)]

noncomputable def cutCone {A B : Type*} [PartialOrder A] [PartialOrder B]
    {a : A} {b : B} (e : ConeIso a b) {x : A} (hx : x ≤ a) :
    ConeIso x (e ⟨x,hx⟩).1 where
  toFun y := ⟨(e ⟨y.1, y.2.trans hx⟩).1, e.monotone (show (⟨y.1, y.2.trans hx⟩ : Set.Iic a) ≤ ⟨x,hx⟩ from y.2)⟩
  invFun y := ⟨(e.symm ⟨y.1, y.2.trans (e ⟨x,hx⟩).2⟩).1, by
    have h := e.symm.monotone (show (⟨y.1, y.2.trans (e ⟨x,hx⟩).2⟩ : Set.Iic b) ≤ e ⟨x,hx⟩ from y.2)
    have hh : e.symm ⟨y.1, y.2.trans (e ⟨x,hx⟩).2⟩ ≤ (⟨x,hx⟩ : Set.Iic a) := by simpa only [e.symm_apply_apply] using h
    exact hh⟩
  left_inv y := by
    apply Subtype.ext
    have h := congrArg (fun z : Set.Iic a => z.1) (e.symm_apply_apply ⟨y.1, y.2.trans hx⟩)
    exact h
  right_inv y := by
    apply Subtype.ext
    have h := congrArg (fun z : Set.Iic b => z.1) (e.apply_symm_apply ⟨y.1, y.2.trans (e ⟨x,hx⟩).2⟩)
    exact h
  map_rel_iff' := by
    intro y z
    exact e.le_iff_le

lemma nzIic {A B : Type*} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
    {a : A} {b : B} (e : ConeIso a b) (h : a ≠ ⊥) : b ≠ ⊥ := by
  intro he
  apply h
  have he' : (⊤ : Set.Iic b) = ⊥ := Subtype.ext he
  have hx : (⊤ : Set.Iic a) = ⊥ := e.injective (e.map_top.trans (he'.trans e.map_bot.symm))
  exact congrArg Subtype.val hx

lemma nzCone {A B : Type*} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
    {a : A} {b : B} (e : ConeIso a b) : a ≠ ⊥ ↔ b ≠ ⊥ := ⟨nzIic e,nzIic e.symm⟩

noncomputable def bunch {A I : Type*} [CompleteBooleanAlgebra A] (f : I → A)
    (hf : Pairwise (Disjoint on f)) : Set.Iic (⨆ i, f i) ≃o ((i : I) → Set.Iic (f i)) where
  toFun x i := ⟨x.1 ⊓ f i, inf_le_right⟩
  invFun x := ⟨⨆ i, (x i).1, iSup_mono fun i => (x i).2⟩
  left_inv x := Subtype.ext (by simp only [← inf_iSup_eq, inf_eq_left.mpr x.property])
  right_inv x := by
    funext i
    apply Subtype.ext
    change (⨆ j, (x j).1) ⊓ f i = (x i).1
    rw [iSup_inf_eq]
    refine le_antisymm (iSup_le fun j => ?_) ?_
    · by_cases e : j = i
      · subst j; exact inf_le_left
      · exact ((hf e).mono_left (x j).2).eq_bot.le.trans bot_le
    · exact (inf_eq_left.mpr (x i).2).symm.le.trans (le_iSup (fun j => (x j).1 ⊓ f i) i)
  map_rel_iff' := by
    intro x y
    change (∀ i, x.1 ⊓ f i ≤ y.1 ⊓ f i) ↔ x.1 ≤ y.1
    constructor
    · intro h
      calc
        x.1 = ⨆ i, x.1 ⊓ f i := by rw [← inf_iSup_eq, inf_eq_left.mpr x.2]
        _ ≤ y.1 := iSup_le fun i => (h i).trans inf_le_left
    · exact fun h i => inf_le_inf_right _ h

noncomputable def bunchIso {A B I : Type*} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
    (f : I → A) (g : I → B) (hf : Pairwise (Disjoint on f)) (hg : Pairwise (Disjoint on g))
    (e : ∀ i, ConeIso (f i) (g i)) : ConeIso (⨆ i, f i) (⨆ i, g i) := by
  let p : ((i : I) → Set.Iic (f i)) ≃o ((i : I) → Set.Iic (g i)) :=
    { toFun := fun x i => e i (x i)
      invFun := fun x i => (e i).symm (x i)
      left_inv := fun x => funext fun i => (e i).symm_apply_apply (x i)
      right_inv := fun x => funext fun i => (e i).apply_symm_apply (x i)
      map_rel_iff' := fun {x y} => ⟨fun h i => (e i).le_iff_le.mp (h i), fun h i => (e i).monotone (h i)⟩ }
  exact (bunch f hf).trans (p.trans (bunch g hg).symm)

lemma splitOrder {A I : Type*} [CompleteBooleanAlgebra A] [LinearOrder I] [WellFoundedLT I]
    (f : I → A) : let d (i : I) := f i \ (⨆ j : {j // j < i}, f j.1)
    (⨆ i, d i) = (⨆ i, f i) ∧ Pairwise (Disjoint on d) := by
  let d (i : I) := f i \ (⨆ j : {j // j < i}, f j.1)
  change (⨆ i, d i) = (⨆ i, f i) ∧ Pairwise (Disjoint on d)
  refine ⟨le_antisymm (iSup_mono fun _ => sdiff_le) (iSup_le ?_), ?_⟩
  · intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have h (x : A) (y : A) : x ≤ (x \ y) ⊔ y := by
        rw [sdiff_sup_self]
        exact le_sup_left
      apply (h _ _).trans
      exact sup_le (le_iSup d i) (iSup_le fun j => ih j j.2)
  · have aux (i j : I) (h : i < j) : Disjoint (d i) (d j) := by
      let z := ⨆ k : {k // k < j}, f k.1
      have hi : d i ≤ z := sdiff_le.trans (le_iSup (fun k : {k // k < j} => f k.1) ⟨i,h⟩)
      have hj : d j ≤ zᶜ := by change f j \ z ≤ zᶜ; rw [_root_.sdiff_eq]; exact inf_le_right
      exact disjoint_compl_right.mono hi hj
    intro i j h
    exact (lt_or_gt_of_ne h).elim (aux i j) (fun hn => (aux j i hn).symm)

lemma zornPieces {X : Type*} (good : X → Prop) (r : X → X → Prop) {s : Set X}
    (hs : ∀ x ∈ s, good x) (hr : s.Pairwise r) :
    ∃ t : Set X, s ⊆ t ∧ Maximal (fun u => (∀ x ∈ u, good x) ∧ u.Pairwise r) t := by
  apply zorn_subset_nonempty {u : Set X | (∀ x ∈ u, good x) ∧ u.Pairwise r} _ s ⟨hs, hr⟩
  intro c hc hchain _
  refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun u hu => subset_sUnion_of_mem hu⟩
  · intro a ha
    obtain ⟨u, hu, hau⟩ := mem_sUnion.mp ha
    exact (hc hu).1 a hau
  · intro a ha b hb hab
    obtain ⟨u, hu, hau⟩ := mem_sUnion.mp ha
    obtain ⟨v, hv, hbv⟩ := mem_sUnion.mp hb
    obtain h | h := hchain.total hu hv
    · exact (hc hv).2 (h hau) hbv hab
    · exact (hc hu).2 hau (h hbv) hab

lemma memPieces {X : Type*} {good : X → Prop} {r : X → X → Prop} {t : Set X}
    (ht : Maximal (fun u => (∀ x ∈ u, good x) ∧ u.Pairwise r) t)
    (sym : ∀ {x y}, r x y → r y x) {x : X} (hx : good x) (hr : ∀ y ∈ t, r x y) : x ∈ t := by
  classical
  have hin : (∀ y ∈ insert x t, good y) ∧ (insert x t).Pairwise r := by
    constructor
    · intro y hy
      rcases mem_insert_iff.mp hy with rfl | hy
      · exact hx
      · exact ht.1.1 y hy
    · intro a ha b hb hab
      rcases mem_insert_iff.mp ha with hax | ha
      · rcases mem_insert_iff.mp hb with hbx | hb
        · exact (hab (hax.trans hbx.symm)).elim
        · exact hax.symm ▸ hr b hb
      · rcases mem_insert_iff.mp hb with hbx | hb
        · exact hbx.symm ▸ sym (hr a ha)
        · exact ht.1.2 ha hb hab
  exact (ht.2 hin (subset_insert x t)) (mem_insert x t)

lemma fillPieces {A B : Type*} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
    {a₀ : A} {b₀ : B} (e₀ : ConeIso a₀ b₀)
    (h : ∀ b : B, b ≤ b₀ᶜ → b ≠ ⊥ → ∃ a ≤ a₀, ∃ c ≤ b, c ≠ ⊥ ∧ Nonempty (ConeIso a c)) :
    ∃ (T : Set (A × B)), let a := fun i : T => i.1.1; let b := fun i : T => i.1.2
        (⨆ i, a i) = a₀ ∧ (⨆ i, b i) = ⊤ ∧ Pairwise (Disjoint on b) ∧
        ∀ i, Nonempty (ConeIso (a i) (b i)) := by
  let good (p : A × B) := p.1 ≤ a₀ ∧ Nonempty (ConeIso p.1 p.2)
  let r (p q : A × B) := Disjoint p.2 q.2
  let s : Set (A × B) := {(a₀,b₀)}
  have hs : ∀ p ∈ s, good p := by
    intro p hp
    have : p = (a₀,b₀) := hp
    subst p
    exact ⟨le_rfl, ⟨e₀⟩⟩
  obtain ⟨T, hst, ht⟩ := zornPieces good r hs (Set.pairwise_singleton _ _)
  have h₀ : (a₀,b₀) ∈ T := hst rfl
  let a := fun i : T => i.1.1
  let b := fun i : T => i.1.2
  have hb₀ : b₀ ≤ ⨆ i, b i := le_iSup b ⟨_,h₀⟩
  refine ⟨T, le_antisymm (iSup_le fun i => (ht.1.1 i i.2).1) (le_iSup a ⟨_,h₀⟩), ?_, ?_, fun i => (ht.1.1 i i.2).2⟩
  · by_contra hn
    let z := ⨆ i, b i
    have hnz : zᶜ ≠ ⊥ := fun h => hn (compl_eq_bot.mp h)
    obtain ⟨x,hx,y,hy,hyn,he⟩ := h zᶜ (compl_le_compl hb₀) hnz
    have hp : (x,y) ∈ T := memPieces ht (fun h => Disjoint.symm h) ⟨hx,he⟩ (fun q hq =>
      disjoint_compl_left.mono hy (le_iSup b ⟨q,hq⟩))
    exact hyn (disjoint_self.mp (disjoint_compl_left.mono hy ((le_iSup b ⟨_,hp⟩) : y ≤ z)))
  · intro i j hij
    exact ht.1.2 i.2 j.2 (fun h => hij (Subtype.ext h))

lemma commonPieces {A B : Type*} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
    (nearAB : ConeNear A B) (nearBA : ConeNear B A) :
    ∃ a₀ : A, ∃ b₀ : B, ∃ _e₀ : ConeIso a₀ b₀,
      (∀ b : B, b ≤ b₀ᶜ → b ≠ ⊥ → ∃ a ≤ a₀, ∃ c ≤ b, c ≠ ⊥ ∧ Nonempty (ConeIso a c)) ∧
      (∀ a : A, a ≤ a₀ᶜ → a ≠ ⊥ → ∃ x ≤ a₀, ∃ c ≤ a, c ≠ ⊥ ∧ Nonempty (ConeIso x c)) := by
  classical
  let good (p : A × B) := Nonempty (ConeIso p.1 p.2)
  let r (p q : A × B) := Disjoint p.1 q.1 ∧ Disjoint p.2 q.2
  obtain ⟨T, _, ht⟩ := zornPieces good r (s := ∅) (by simp) (by simp)
  let a := fun i : T => i.1.1
  let b := fun i : T => i.1.2
  let a₀ := ⨆ i, a i
  let b₀ := ⨆ i, b i
  have hpair : ∀ ⦃i j : T⦄, i ≠ j → r i.1 j.1 := fun {i j} h => ht.1.2 i.2 j.2 (fun e => h (Subtype.ext e))
  let e₀ : ConeIso a₀ b₀ := bunchIso a b (fun _ _ h => (hpair h).1) (fun _ _ h => (hpair h).2)
    (fun i => (ht.1.1 i i.2).some)
  have impossible {x : A} {y : B} (he : ConeIso x y) (hx : x ≤ a₀ᶜ) (hy : y ≤ b₀ᶜ) (hn : x ≠ ⊥) : False := by
    have hp : (x,y) ∈ T := memPieces ht (fun h => ⟨h.1.symm,h.2.symm⟩) ⟨he⟩ (fun q hq =>
      ⟨disjoint_compl_left.mono hx (le_iSup a ⟨q,hq⟩), disjoint_compl_left.mono hy (le_iSup b ⟨q,hq⟩)⟩)
    exact hn (disjoint_self.mp (disjoint_compl_left.mono hx ((le_iSup a ⟨_,hp⟩) : x ≤ a₀)))
  refine ⟨a₀,b₀,e₀,?_,?_⟩
  · intro q hq hqn
    obtain ⟨x,y,hy,hyn,⟨e⟩⟩ := nearAB q hqn
    have hn : x ⊓ a₀ ≠ ⊥ := by
      intro hh
      exact impossible e ((disjoint_iff.mpr hh).le_compl_right) (hy.trans hq) ((nzCone e).mpr hyn)
    let f := cutCone e (x := x ⊓ a₀) inf_le_left
    exact ⟨x ⊓ a₀, inf_le_right, _, (e ⟨x ⊓ a₀,inf_le_left⟩).2.trans hy, (nzCone f).mp hn, ⟨f⟩⟩
  · intro q hq hqn
    obtain ⟨y,x,hx,hxn,⟨e⟩⟩ := nearBA q hqn
    have hn : y ⊓ b₀ ≠ ⊥ := by
      intro hh
      exact impossible e.symm (hx.trans hq) ((disjoint_iff.mpr hh).le_compl_right) hxn
    let f := cutCone e (x := y ⊓ b₀) inf_le_left
    let g := cutCone e₀.symm (x := y ⊓ b₀) inf_le_right
    exact ⟨_, (e₀.symm ⟨y ⊓ b₀,inf_le_right⟩).2, _, (e ⟨y ⊓ b₀,inf_le_left⟩).2.trans hx,
      (nzCone f).mp hn, ⟨g.symm.trans f⟩⟩

lemma cuts {A I : Type*} [CompleteBooleanAlgebra A] [LinearOrder I] [WellFoundedLT I]
    (f : I → A) (hf : Antitone f) (hz : ∃ i, f i = ⊥) :
    ∃ d : I → A, (⨆ i, d i) = ⊤ ∧ Pairwise (Disjoint on d) ∧
      ∀ i j, d j ≤ f i ∨ Disjoint (d j) (f i) := by
  let p (i : I) := (f i)ᶜ
  let d (i : I) := p i \ (⨆ j : {j // j < i}, p j.1)
  obtain ⟨hs,hd⟩ := splitOrder p
  refine ⟨d, hs.trans ?_, hd, ?_⟩
  · obtain ⟨i,hi⟩ := hz
    exact top_unique ((show p i = ⊤ by simp [p,hi]).ge.trans (le_iSup p i))
  · intro i j
    by_cases hh : i < j
    · left
      let z := ⨆ k : {k // k < j}, p k.1
      have h : (f i)ᶜ ≤ z := le_iSup (fun k : {k // k < j} => p k.1) ⟨i,hh⟩
      change p j \ z ≤ f i
      rw [_root_.sdiff_eq]
      exact inf_le_right.trans (by simpa only [compl_compl] using compl_le_compl h)
    · right
      exact disjoint_compl_left.mono sdiff_le (hf (le_of_not_gt hh))

structure RowIndex (B : Type*) where
  val : Set B

lemma rows {A B I : Type*} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
    (a : I → A) (b : I → B) (hb : Pairwise (Disjoint on b)) (hbs : (⨆ i, b i) = ⊤)
    (e : ∀ i, ConeIso (a i) (b i)) :
    ∃ (f : RowIndex B → A) (g : RowIndex B → B) (d : RowIndex B → A),
      (⨆ i, f i) = (⨆ i, a i) ∧ (⨆ i, g i) = ⊤ ∧ Pairwise (Disjoint on g) ∧
      (∀ i, Nonempty (ConeIso (f i) (g i))) ∧ (⨆ i, d i) = ⊤ ∧ Pairwise (Disjoint on d) ∧
      ∀ i j, d j ≤ f i ∨ Disjoint (d j) (f i) := by
  classical
  obtain ⟨oI, wfI⟩ := exists_wellFoundedLT I
  let p (q : B) (i : I) : A := ((e i).symm ⟨q ⊓ b i, inf_le_right⟩).1
  let F (q : B) : A := ⨆ i, p q i
  have hF : Monotone F := by
    intro x y h
    exact iSup_mono fun i => (e i).symm.monotone (show (⟨x ⊓ b i, inf_le_right⟩ : Set.Iic (b i)) ≤ ⟨y ⊓ b i, inf_le_right⟩ from inf_le_inf_right _ h)
  have hFtop : F ⊤ = ⨆ i, a i := by
    change (⨆ i, p ⊤ i) = _
    congr 1
    funext i
    have h : (⟨(⊤ : B) ⊓ b i, inf_le_right⟩ : Set.Iic (b i)) = ⊤ := Subtype.ext (top_inf_eq (b i))
    exact congrArg Subtype.val ((congrArg (e i).symm h).trans (e i).symm.map_top)
  have hFbot : F ⊥ = ⊥ := by
    apply iSup_eq_bot.mpr
    intro i
    have h : (⟨(⊥ : B) ⊓ b i, inf_le_right⟩ : Set.Iic (b i)) = ⊥ := Subtype.ext (bot_inf_eq (b i))
    exact congrArg Subtype.val ((congrArg (e i).symm h).trans (e i).symm.map_bot)
  let d (q : B) (i : I) := p q i \ (⨆ j : {j // j < i}, p q j.1)
  have hd (q : B) (i : I) : d q i ≤ a i := sdiff_le.trans ((e i).symm ⟨q ⊓ b i, inf_le_right⟩).2
  let u (q : B) (i : I) : B := (e i ⟨d q i,hd q i⟩).1
  let G (q : B) := ⨆ i, u q i
  have hG : ∀ q, G q ≤ q := by
    intro q
    apply iSup_le
    intro i
    have h := (e i).monotone (show (⟨d q i,hd q i⟩ : Set.Iic (a i)) ≤ (e i).symm ⟨q ⊓ b i, inf_le_right⟩ from sdiff_le)
    rw [OrderIso.apply_symm_apply] at h
    exact (show u q i ≤ q ⊓ b i from h).trans inf_le_left
  have hFG (q : B) : Nonempty (ConeIso (F q) (G q)) := by
    obtain ⟨hds, hdd⟩ := splitOrder (p q)
    have hh : Pairwise (Disjoint on u q) := fun i j h => (hb h).mono (e i ⟨d q i,hd q i⟩).2 (e j ⟨d q j,hd q j⟩).2
    have z := bunchIso (d q) (u q) hdd hh (fun i => cutCone (e i) (hd q i))
    change (⨆ i, d q i) = F q at hds
    rw [← hds]
    exact ⟨z⟩
  have hGzero {q : B} (hq : G q = ⊥) : q = ⊥ := by
    obtain ⟨eq⟩ := hFG q
    have hFq : F q = ⊥ := not_not.mp (fun h => nzIic eq h hq)
    have hp (i : I) : p q i = ⊥ := iSup_eq_bot.mp hFq i
    have hqb (i : I) : q ⊓ b i = ⊥ := by
      have hh : (e i).symm ⟨q ⊓ b i, inf_le_right⟩ = ⊥ := Subtype.ext (hp i)
      have h' := congrArg (e i) hh
      rw [OrderIso.apply_symm_apply, (e i).map_bot] at h'
      exact congrArg Subtype.val h'
    calc
      q = q ⊓ (⨆ i, b i) := by rw [hbs, inf_top_eq]
      _ = ⨆ i, q ⊓ b i := inf_iSup_eq _ _
      _ = ⊥ := iSup_eq_bot.mpr hqb
  obtain ⟨o, wf⟩ := exists_wellFoundedLT (RowIndex B)
  let Q : RowIndex B → B := WellFoundedLT.fix (fun (k : RowIndex B) rec => (⨆ j : {j // j < k}, G (rec j.1 j.2))ᶜ)
  have hQ (k : RowIndex B) : Q k = (⨆ j : {j // j < k}, G (Q j.1))ᶜ := WellFoundedLT.fix_eq _ k
  let g (k : RowIndex B) := G (Q k)
  let f (k : RowIndex B) := F (Q k)
  have gDis (i j : RowIndex B) (h : i < j) : Disjoint (g i) (g j) := by
    have hj : g j ≤ (⨆ k : {k // k < j}, g k.1)ᶜ := (hG (Q j)).trans_eq (hQ j)
    exact disjoint_compl_right.mono (le_iSup (fun k : {k // k < j} => g k.1) ⟨i,h⟩) hj
  have hgp : Pairwise (Disjoint on g) := by
    intro i j h
    exact (lt_or_gt_of_ne h).elim (gDis i j) (fun hn => (gDis j i hn).symm)
  have ez : ∃ k, g k = ⊥ := by
    by_contra! hn
    have hin : Injective g := by
      intro i j he
      by_contra hne
      have hd : Disjoint (g i) (g j) := hgp hne
      exact hn i (disjoint_self.mp (he ▸ hd : Disjoint (g i) (g i)))
    have hin' : Injective (fun s : Set B => g ⟨s⟩) := fun _ _ he => congrArg RowIndex.val (hin he)
    have hh := Cardinal.mk_le_of_injective hin'
    rw [Cardinal.mk_set] at hh
    exact (not_le_of_gt (Cardinal.cantor (Cardinal.mk B))) hh
  obtain ⟨k,hk⟩ := ez
  have hkQ := hGzero hk
  have hgs : (⨆ i, g i) = ⊤ := by
    have h : (⨆ j : {j // j < k}, g j.1) = ⊤ := compl_eq_bot.mp ((hQ k).symm.trans hkQ)
    exact top_unique (h.ge.trans (iSup_le fun j => le_iSup g j.1))
  have hanti : Antitone Q := by
    intro i j h
    rw [hQ i, hQ j]
    exact compl_le_compl (iSup_le fun k => le_iSup (fun l : {l // l < j} => g l.1) ⟨k.1,k.2.trans_le h⟩)
  have hnon : (Set.univ : Set (RowIndex B)).Nonempty := ⟨⟨∅⟩,mem_univ _⟩
  let m := (wellFounded_lt : WellFounded ((· < ·) : RowIndex B → RowIndex B → Prop)).min univ hnon
  have hm (j : RowIndex B) : ¬j < m :=
    (wellFounded_lt : WellFounded ((· < ·) : RowIndex B → RowIndex B → Prop)).not_lt_min univ (mem_univ j)
  have hmQ : Q m = ⊤ := by
    rw [hQ]
    have hh : (⨆ j : {j // j < m}, g j.1) = ⊥ := iSup_eq_bot.mpr fun j => (hm _ j.2).elim
    rw [hh, compl_bot]
  obtain ⟨d', hds, hdd, hstable⟩ := cuts f (hF.comp_antitone hanti) ⟨k,(congrArg F hkQ).trans hFbot⟩
  refine ⟨f,g,d',?_,hgs,hgp,fun i => hFG _,hds,hdd,hstable⟩
  exact le_antisymm (hFtop ▸ iSup_le fun i => hF le_top) ((hFtop.symm.trans (congrArg F hmQ).symm).le.trans (le_iSup f m))

lemma maxOfCover {B I : Type*} [CompleteBooleanAlgebra B] (x : I → B)
    (hx : (⨆ i, x i) = ⊤) (hd : Pairwise (Disjoint on x)) :
    IsLotteryAntichain {b : NonzeroConditions B | ∃ i, x i = (b : B)} := by
  classical
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab hnd
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := hb
    have hn : i ≠ j := by
      intro h
      subst j
      exact hab (Subtype.ext (hi.symm.trans hj))
    exact hnd (hi ▸ hj ▸ hd hn)
  · intro t ht hi
    apply Subset.antisymm hi
    intro b hb
    by_contra hn
    apply b.2
    have hz : ∀ i, (b : B) ⊓ x i = ⊥ := by
      intro i
      by_cases hn' : x i = ⊥
      · rw [hn',inf_bot_eq]
      · let a : NonzeroConditions B := ⟨x i,hn'⟩
        have ha : a ∈ {b : NonzeroConditions B | ∃ i, x i = (b : B)} := ⟨i,rfl⟩
        have hh : b ≠ a := fun he => hn (he ▸ ha)
        exact (not_not.mp (ht hb (hi ha) hh)).eq_bot
    calc
      (b : B) = (b : B) ⊓ (⨆ i, x i) := by rw [hx,inf_top_eq]
      _ = ⨆ i, (b : B) ⊓ x i := inf_iSup_eq _ _
      _ = ⊥ := iSup_eq_bot.mpr hz

lemma partitionTransfer {A B I J : Type*} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
    (f : I → A) (g : I → B) (c : J → A) (hfc : (⨆ i, f i) = (⨆ j, c j))
    (hgs : (⨆ i, g i) = ⊤) (hgd : Pairwise (Disjoint on g)) (hcd : Pairwise (Disjoint on c))
    (e : ∀ i, ConeIso (f i) (g i)) (stable : ∀ i j, c j ≤ f i ∨ Disjoint (c j) (f i)) :
    ∃ t : Set (NonzeroConditions B), IsLotteryAntichain t ∧
      (∀ b ∈ t, ∃ j, c j ≠ ⊥ ∧ Nonempty (ConeIso (c j) (b : B))) ∧
      (∀ j, c j ≠ ⊥ → ∃ b ∈ t, Nonempty (ConeIso (c j) (b : B))) := by
  classical
  let u (i : I) (j : J) : Set.Iic (f i) := ⟨c j ⊓ f i, inf_le_right⟩
  let v (i : I) (j : J) : Set.Iic (g i) := e i (u i j)
  let x (k : I × J) : B := (v k.1 k.2).1
  have hx (i : I) : (⨆ j, (v i j).1) = g i := by
    have hu : (⨆ j, u i j) = ⊤ := by
      apply top_unique
      have heq : (⨆ j, (u i j).1) = f i := by
        change (⨆ j, c j ⊓ f i) = f i
        rw [← iSup_inf_eq, ← hfc, inf_eq_right.mpr (le_iSup f i)]
      change f i ≤ ((⨆ j, u i j) : Set.Iic (f i)).1
      exact heq.ge.trans (iSup_le fun j => (le_iSup (u i) j : u i j ≤ ⨆ k, u i k))
    have hv : (⨆ j, v i j) = ⊤ := by
      rw [← (e i).map_iSup, hu, (e i).map_top]
    apply le_antisymm (iSup_le fun j => (v i j).2)
    have hle : (⨆ j, (v i j).1) ≤ g i := iSup_le fun j => (v i j).2
    have huv : (⨆ j, v i j) ≤ (⟨_,hle⟩ : Set.Iic (g i)) := iSup_le fun j => le_iSup (fun j => (v i j).1) j
    rw [hv] at huv
    exact huv
  have hxs : (⨆ k, x k) = ⊤ := by
    apply top_unique
    rw [← hgs]
    apply iSup_le
    intro i
    rw [← hx i]
    exact iSup_le fun j => le_iSup x (i,j)
  have hxd : Pairwise (Disjoint on x) := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ h
    by_cases hi : i = i'
    · subst i'
      have hj : j ≠ j' := fun e => h (congrArg (Prod.mk i) e)
      have hn : u i j ⊓ u i j' = ⊥ := Subtype.ext (((hcd hj).mono inf_le_left inf_le_left).eq_bot)
      have hv : v i j ⊓ v i j' = ⊥ := by
        change e i (u i j) ⊓ e i (u i j') = _
        rw [← (e i).map_inf, hn, (e i).map_bot]
      exact disjoint_iff.mpr (congrArg Subtype.val hv)
    · exact (hgd hi).mono (v i j).2 (v i' j').2
  let t : Set (NonzeroConditions B) := {b | ∃ k, x k = (b : B)}
  refine ⟨t,maxOfCover x hxs hxd,?_,?_⟩
  · intro b hb
    obtain ⟨⟨i,j⟩,he⟩ := hb
    let ec : ConeIso (c j ⊓ f i) (x (i,j)) := cutCone (e i) (x := c j ⊓ f i) inf_le_right
    have hnb : x (i,j) ≠ ⊥ := by rw [he]; exact b.2
    have hn : c j ⊓ f i ≠ ⊥ := (nzCone ec).mpr hnb
    have hcf : c j ⊓ f i = c j := (stable i j).elim inf_eq_left.mpr (fun hd => (hn hd.eq_bot).elim)
    have hh : Nonempty (ConeIso (c j ⊓ f i) (b : B)) := by rw [← he]; exact ⟨ec⟩
    rw [hcf] at hn hh
    exact ⟨j, hn, hh⟩
  · intro j hj
    have hex : ∃ i, c j ≤ f i := by
      by_contra! hn
      apply hj
      calc
        c j = c j ⊓ (⨆ i, f i) := (inf_eq_left.mpr (hfc ▸ le_iSup c j)).symm
        _ = ⨆ i, c j ⊓ f i := inf_iSup_eq _ _
        _ = ⊥ := iSup_eq_bot.mpr fun i => ((stable i j).resolve_left (hn i)).eq_bot
    obtain ⟨i,hi⟩ := hex
    let ec : ConeIso (c j ⊓ f i) (x (i,j)) := cutCone (e i) (x := c j ⊓ f i) inf_le_right
    have hcf : c j ⊓ f i = c j := inf_eq_left.mpr hi
    have hnon : c j ⊓ f i ≠ ⊥ := by rwa [hcf]
    have hn : x (i,j) ≠ ⊥ := (nzCone ec).mp hnon
    have he : Nonempty (ConeIso (c j ⊓ f i) (x (i,j))) := ⟨ec⟩
    rw [hcf] at he
    exact ⟨⟨x (i,j),hn⟩,⟨(i,j),rfl⟩,he⟩

lemma intersectPartitions {A I J : Type*} [CompleteBooleanAlgebra A]
    (a₀ : A) (d : I → A) (e : J → A) (hds : (⨆ i, d i) = ⊤) (hes : (⨆ j, e j) = ⊤)
    (hdd : Pairwise (Disjoint on d)) (hed : Pairwise (Disjoint on e)) :
    let c (k : I × J) := a₀ ⊓ d k.1 ⊓ e k.2
    (⨆ k, c k) = a₀ ∧ Pairwise (Disjoint on c) := by
  let c (k : I × J) := a₀ ⊓ d k.1 ⊓ e k.2
  change (⨆ k, c k) = a₀ ∧ Pairwise (Disjoint on c)
  refine ⟨le_antisymm (iSup_le fun i => inf_le_left.trans inf_le_left) ?_,?_⟩
  · calc
      a₀ = ⨆ i, a₀ ⊓ d i := by rw [← inf_iSup_eq, hds, inf_top_eq]
      _ ≤ ⨆ k, c k := iSup_le fun i => by
        calc
          a₀ ⊓ d i = ⨆ j, c (i,j) := by change _ = (⨆ j, (a₀ ⊓ d i) ⊓ e j); rw [← inf_iSup_eq, hes, inf_top_eq]
          _ ≤ _ := iSup_le fun j => le_iSup c (i,j)
  · rintro ⟨i,j⟩ ⟨i',j'⟩ hh
    by_cases hi : i = i'
    · subst i'
      exact (hed (fun h => hh (congrArg (Prod.mk i) h))).mono inf_le_right inf_le_right
    · exact (hdd hi).mono (inf_le_left.trans inf_le_right) (inf_le_left.trans inf_le_right)
end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_483983.main) := by
  classical
  intro h
  apply h
  intro A B _ _ _ _ hAB hBA
  obtain ⟨a₀,b₀,e₀,ha,hb⟩ := OMA.commonPieces (OMA.coneDensity hAB) (OMA.coneDensity hBA)
  obtain ⟨U, hau, hbu, hdu, heu⟩ := OMA.fillPieces e₀ ha
  obtain ⟨V, hav, hbv, hdv, hev⟩ := OMA.fillPieces (OrderIso.refl (Set.Iic a₀)) hb
  obtain ⟨fB,gB,dB,hfB,hgB,hgdB,heB,hdB,hddB,hsB⟩ := OMA.rows _ _ hdu hbu (fun i => (heu i).some)
  obtain ⟨fA,gA,dA,hfA,hgA,hgdA,heA,hdA,hddA,hsA⟩ := OMA.rows _ _ hdv hbv (fun i => (hev i).some)
  let c (k : OMA.RowIndex A × OMA.RowIndex B) := a₀ ⊓ dA k.1 ⊓ dB k.2
  have hc : (⨆ k, c k) = a₀ ∧ Pairwise (Disjoint on c) := OMA.intersectPartitions a₀ dA dB hdA hdB hddA hddB
  have hstA (i : OMA.RowIndex A) (k : OMA.RowIndex A × OMA.RowIndex B) : c k ≤ fA i ∨ Disjoint (c k) (fA i) := by
    have hk : c k ≤ dA k.1 := inf_le_left.trans inf_le_right
    exact (hsA i k.1).imp (hk.trans) (fun h => h.mono_left hk)
  have hstB (i : OMA.RowIndex B) (k : OMA.RowIndex A × OMA.RowIndex B) : c k ≤ fB i ∨ Disjoint (c k) (fB i) := by
    have hk : c k ≤ dB k.2 := inf_le_right
    exact (hsB i k.2).imp (hk.trans) (fun h => h.mono_left hk)
  obtain ⟨s,hs,hs',hs''⟩ := OMA.partitionTransfer fA gA c (hfA.trans (hav.trans hc.1.symm)) hgA hgdA hc.2 (fun i => (heA i).some) hstA
  obtain ⟨t,ht,ht',ht''⟩ := OMA.partitionTransfer fB gB c (hfB.trans (hau.trans hc.1.symm)) hgB hgdB hc.2 (fun i => (heB i).some) hstB
  refine ⟨s,t,hs,ht,?_,?_⟩
  · intro a ha
    obtain ⟨k,hk,⟨e⟩⟩ := hs' a ha
    obtain ⟨b,hb,⟨e'⟩⟩ := ht'' k hk
    exact ⟨b,hb,⟨e.symm.trans e'⟩⟩
  · intro b hb
    obtain ⟨k,hk,⟨e⟩⟩ := ht' b hb
    obtain ⟨a,ha,⟨e'⟩⟩ := hs'' k hk
    exact ⟨a,ha,⟨e'.symm.trans e⟩⟩
