import OMAStatements.S_mo_513289

namespace OMA.S_mo_513289

variable {L M : Type*} [Order.Frame L] [Order.Frame M]

lemma right_sInf {α β : Type*} [CompleteLattice α] [CompleteLattice β]
    {l : α → β} {r : β → α} (h : GaloisConnection l r) (T : Set β) :
    r (sInf T) = sInf (r '' T) := by
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨y, hy, rfl⟩
    exact h.monotone_u (sInf_le hy)
  · apply (h _ _).mp
    apply le_sInf
    intro y hy
    exact (h _ _).mpr (sInf_le (Set.mem_image_of_mem r hy))

abbrev carrier (U : DissolutionOpens L) : Set L := (OrderDual.ofDual U).1

lemma carrier_ok (U : DissolutionOpens L) : IsSublocale (carrier U) := (OrderDual.ofDual U).2

lemma sublocale_ext {U V : DissolutionOpens L} (h : carrier U = carrier V) : U = V := Subtype.ext h

abbrev mkSub (S : Set L) (h : IsSublocale S) : DissolutionOpens L := OrderDual.toDual ⟨S, h⟩

lemma gen_sub (A : Set L) : A ⊆ carrier (generatedSublocale A) := by
  intro x hx S _ hS
  exact hS hx

lemma le_gen {A : Set L} {U : DissolutionOpens L} : U ≤ generatedSublocale A ↔ A ⊆ carrier U := by
  change carrier (generatedSublocale A) ⊆ carrier U ↔ _
  refine ⟨fun h => (gen_sub A).trans h, ?_⟩
  intro h x hx
  exact hx _ (carrier_ok U) h

lemma gen_self (U : DissolutionOpens L) : generatedSublocale (carrier U) = U :=
  le_antisymm (gen_sub _) (le_gen.mpr Set.Subset.rfl)

def meetHull (A : Set L) : Set L := {x | ∃ T : Set L, T ⊆ A ∧ sInf T = x}

lemma meetHull_base {A : Set L} : A ⊆ meetHull A := by
  intro x hx
  exact ⟨{x}, Set.singleton_subset_iff.mpr hx, sInf_singleton⟩

lemma meetHull_iff {A : Set L} {x : L} :
    x ∈ meetHull A ↔ sInf {y | y ∈ A ∧ x ≤ y} = x := by
  refine ⟨?_, fun h => ⟨_, fun _ hy => hy.1, h⟩⟩
  rintro ⟨T, hT, rfl⟩
  exact le_antisymm (sInf_le_sInf fun y hy => ⟨hT hy, sInf_le hy⟩) (le_sInf fun y hy => hy.2)

lemma meetHull_ok {A : Set L} (hA : ∀ a b : L, b ∈ A → (a ⇨ b) ∈ A) :
    IsSublocale (meetHull A) := by
  constructor
  · intro T hT
    apply meetHull_iff.mpr
    apply le_antisymm _ (le_sInf fun _ hy => hy.2)
    apply le_sInf
    intro t ht
    rw [← meetHull_iff.mp (hT ht)]
    exact sInf_le_sInf fun y hy => ⟨hy.1, (sInf_le ht).trans hy.2⟩
  · rintro a b ⟨T, hT, rfl⟩
    refine ⟨(fun t => a ⇨ t) '' T, ?_, (right_sInf (gc_inf_himp (a := a)) T).symm⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hA a y (hT hy)

lemma carrier_gen_eq_meetHull {A : Set L} (hA : ∀ a b : L, b ∈ A → (a ⇨ b) ∈ A) :
    carrier (generatedSublocale A) = meetHull A := by
  apply Set.Subset.antisymm
  · exact (le_gen (U := mkSub _ (meetHull_ok hA))).mpr meetHull_base
  · rintro x ⟨T, hT, rfl⟩
    exact (carrier_ok _).1 T (hT.trans (gen_sub _))

lemma carrier_gen_eq_hull (A : Set L) : carrier (generatedSublocale A) = implicationMeetHull A := by
  let B : Set L := {z | ∃ a b : L, b ∈ A ∧ z = (a ⇨ b)}
  have hB : ∀ a b : L, b ∈ B → (a ⇨ b) ∈ B := by
    rintro a _ ⟨c, b, hb, rfl⟩
    exact ⟨a ⊓ c, b, hb, himp_himp _ _ _⟩
  change carrier (generatedSublocale A) = meetHull B
  rw [← carrier_gen_eq_meetHull hB]
  congr 1
  apply le_antisymm <;> apply le_gen.mpr
  · rintro _ ⟨a, b, hb, rfl⟩
    exact (carrier_ok _).2 a b (gen_sub _ hb)
  · intro x hx
    exact gen_sub B ⟨⊤, x, hx, top_himp.symm⟩

def dsup (S : Set (DissolutionOpens L)) : DissolutionOpens L :=
  mkSub {x | ∀ U ∈ S, x ∈ carrier U} (by
    constructor
    · intro T hT U hU
      exact (carrier_ok U).1 T (fun _ hx => hT hx U hU)
    · intro a b hb U hU
      exact (carrier_ok U).2 a b (hb U hU))

instance dissolutionLattice : CompleteLattice (DissolutionOpens L) where
  sup U V := dsup {U, V}
  inf := dissolutionMeet
  sSup := dsup
  sInf S := generatedSublocale {x | ∃ U ∈ S, x ∈ carrier U}
  top := dsup Set.univ
  bot := dsup ∅
  le_sup_left := fun _ _ _ hx => hx _ (by simp)
  le_sup_right := fun _ _ _ hx => hx _ (by simp)
  sup_le := by
    intro U V W hU hV x hx Z hZ
    rcases Set.mem_insert_iff.mp hZ with rfl | hZ
    · exact hU hx
    · obtain rfl := Set.mem_singleton_iff.mp hZ
      exact hV hx
  inf_le_left := fun _ _ _ hx => gen_sub _ (Or.inl hx)
  inf_le_right := fun _ _ _ hx => gen_sub _ (Or.inr hx)
  le_inf := fun _ _ _ h₁ h₂ => le_gen.mpr (Set.union_subset h₁ h₂)
  isLUB_sSup S := ⟨fun _ h _ hx => hx _ h, fun _ h _ hx _ hU => h hU hx⟩
  isGLB_sInf S := ⟨fun U h _ hx => gen_sub _ ⟨U, h, hx⟩,
    fun _ h => le_gen.mpr (by rintro x ⟨U, hU, hx⟩; exact h hU hx)⟩
  le_top := fun _ _ hx => hx _ (Set.mem_univ _)
  bot_le := fun _ _ _ _ h => False.elim h

lemma inf_carrier (U V : DissolutionOpens L) :
    carrier (U ⊓ V) = meetHull (carrier U ∪ carrier V) := by
  apply carrier_gen_eq_meetHull
  intro a b hb
  exact hb.elim (fun h => Or.inl ((carrier_ok U).2 a b h)) (fun h => Or.inr ((carrier_ok V).2 a b h))

lemma mem_inf_carrier {U V : DissolutionOpens L} {x : L} :
    x ∈ carrier (U ⊓ V) ↔ ∃ u ∈ carrier U, ∃ v ∈ carrier V, u ⊓ v = x := by
  rw [inf_carrier]
  constructor
  · rintro ⟨T, hT, rfl⟩
    refine ⟨sInf (T ∩ carrier U), (carrier_ok U).1 _ (fun _ h => h.2),
      sInf (T ∩ carrier V), (carrier_ok V).1 _ (fun _ h => h.2), ?_⟩
    rw [← sInf_union]
    congr 1
    ext y
    exact ⟨fun h => h.elim And.left And.left, fun h => (hT h).elim (fun hu => Or.inl ⟨h, hu⟩) (fun hv => Or.inr ⟨h, hv⟩)⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    refine ⟨{u, v}, ?_, by rw [sInf_insert, sInf_singleton]⟩
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl | hy
    · exact Or.inl hu
    · rw [Set.mem_singleton_iff.mp hy]
      exact Or.inr hv

def nucleusAt (U : DissolutionOpens L) (x : L) : L := sInf {y | y ∈ carrier U ∧ x ≤ y}

lemma nucleus_mem (U : DissolutionOpens L) (x : L) : nucleusAt U x ∈ carrier U :=
  (carrier_ok U).1 _ (fun _ hy => hy.1)

lemma le_nucleus (U : DissolutionOpens L) (x : L) : x ≤ nucleusAt U x :=
  le_sInf (fun _ hy => hy.2)

lemma mem_inf_nucleus {U V : DissolutionOpens L} {x : L} :
    x ∈ carrier (U ⊓ V) ↔ (nucleusAt U x ⇨ x) ∈ carrier V := by
  rw [mem_inf_carrier]
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    have h : nucleusAt U (u ⊓ v) ≤ u := sInf_le ⟨hu, inf_le_left⟩
    rw [himp_inf_distrib, himp_eq_top_iff.mpr h, top_inf_eq]
    exact (carrier_ok V).2 _ v hv
  · intro h
    exact ⟨_, nucleus_mem U x, _, h, by rw [inf_himp, inf_eq_right.mpr (le_nucleus U x)]⟩

lemma mem_dSup {S : Set (DissolutionOpens L)} {x : L} :
    x ∈ carrier (sSup S) ↔ ∀ V ∈ S, x ∈ carrier V := Iff.rfl

lemma mem_diSup {ι : Sort*} {g : ι → DissolutionOpens L} {x : L} :
    x ∈ carrier (⨆ i, g i) ↔ ∀ i, x ∈ carrier (g i) := by
  change x ∈ carrier (sSup (Set.range g)) ↔ _
  simp only [mem_dSup, Set.forall_mem_range]

lemma mem_dsup_pair {U V : DissolutionOpens L} {x : L} :
    x ∈ carrier (U ⊔ V) ↔ x ∈ carrier U ∧ x ∈ carrier V := by
  change (∀ Z ∈ ({U, V} : Set (DissolutionOpens L)), x ∈ carrier Z) ↔ _
  simp only [Set.forall_mem_insert, Set.mem_singleton_iff, forall_eq]

instance dissolutionFrame : Order.Frame (DissolutionOpens L) :=
  Order.Frame.ofMinimalAxioms ⟨by
    intro U S
    apply le_of_eq
    apply sublocale_ext
    ext x
    simp only [mem_inf_nucleus, mem_dSup, mem_diSup]⟩

def dclosed (a : L) : DissolutionOpens L :=
  mkSub (Set.Ici a) ⟨fun _ hT => le_sInf hT, fun _ _ hb => hb.trans le_himp⟩

def dopen (a : L) : DissolutionOpens L :=
  mkSub {x | a ⇨ x = x} (by
    constructor
    · intro T hT
      apply le_antisymm _ le_himp
      apply le_sInf
      intro y hy
      have hc : GaloisConnection (fun x => a ⊓ x) (fun x => a ⇨ x) := gc_inf_himp
      exact (hc.monotone_u (sInf_le hy)).trans_eq (hT hy)
    · intro b x hx
      change a ⇨ (b ⇨ x) = b ⇨ x
      rw [himp_left_comm, show (a ⇨ x) = x from hx])

lemma carrier_top {x : L} : x ∈ carrier (⊤ : DissolutionOpens L) ↔ x = ⊤ := by
  constructor
  · intro h
    exact h (dclosed ⊤) trivial |>.antisymm le_top |>.symm
  · rintro rfl U _
    simpa only [sInf_empty] using (carrier_ok U).1 ∅ (Set.empty_subset _)

lemma dcompl (a : L) : IsCompl (dclosed a) (dopen a) := by
  apply IsCompl.of_eq <;> apply sublocale_ext <;> ext x
  · rw [mem_inf_carrier]
    refine ⟨fun _ _ h => False.elim h, fun _ => ?_⟩
    exact ⟨a ⊔ x, le_sup_left, a ⇨ x, himp_idem, by
      rw [inf_comm, inf_sup_left, himp_inf_self, inf_eq_right.mpr le_himp, sup_eq_right.mpr inf_le_left]⟩
  · rw [mem_dsup_pair, carrier_top]
    change a ≤ x ∧ a ⇨ x = x ↔ x = ⊤
    exact ⟨fun h => h.2.symm.trans (himp_eq_top_iff.mpr h.1), by rintro rfl; simp⟩

lemma dclosed_nucleus (a x : L) : nucleusAt (dclosed a) x = a ⊔ x := by
  exact le_antisymm (sInf_le ⟨le_sup_left, le_sup_right⟩)
    (le_sInf fun _ h => sup_le h.1 h.2)

lemma dissolution_basis (U : DissolutionOpens L) :
    U = ⨆ b : L, dclosed (nucleusAt U b) ⊓ dopen b := by
  apply sublocale_ext
  ext x
  simp only [mem_diSup]
  constructor
  · intro hx b
    apply mem_inf_carrier.mpr
    refine ⟨nucleusAt U b ⊔ x, le_sup_left, b ⇨ x, himp_idem, ?_⟩
    have h : nucleusAt U b ≤ (b ⇨ x) ⇨ x := sInf_le
      ⟨(carrier_ok U).2 _ _ hx, le_himp_himp⟩
    rw [inf_comm, inf_sup_left, inf_eq_right.mpr le_himp]
    apply sup_eq_right.mpr
    rw [inf_comm]
    exact le_himp_iff.mp h
  · intro h
    have hx := h x
    rw [mem_inf_nucleus, dclosed_nucleus, sup_eq_left.mpr (le_nucleus U x)] at hx
    change x ⇨ (nucleusAt U x ⇨ x) = (nucleusAt U x ⇨ x) at hx
    rw [himp_himp, inf_eq_left.mpr (le_nucleus U x), himp_self] at hx
    have heq : nucleusAt U x = x := (himp_eq_top_iff.mp hx.symm).antisymm (le_nucleus U x)
    exact heq ▸ nucleus_mem U x

def principal (b : L) : DissolutionOpens L :=
  mkSub (Set.range fun a : L => a ⇨ b) (by
    constructor
    · intro T hT
      have ant : Antitone (fun x : L => x ⇨ b) := by
        intro x y h
        exact le_himp_iff.mpr ((inf_le_inf_left _ h).trans himp_inf_le)
      refine ⟨sInf T ⇨ b, le_antisymm (le_sInf ?_) le_himp_himp⟩
      intro y hy
      obtain ⟨a, rfl⟩ := hT hy
      exact (ant (ant (sInf_le hy))).trans (ant le_himp_himp)
    · rintro a _ ⟨c, rfl⟩
      exact ⟨a ⊓ c, (himp_himp _ _ _).symm⟩)

lemma le_principal {U : DissolutionOpens L} {b : L} : U ≤ principal b ↔ b ∈ carrier U := by
  refine ⟨fun h => h ⟨⊤, top_himp⟩, ?_⟩
  rintro h _ ⟨a, rfl⟩
  exact (carrier_ok U).2 a b h

lemma inf_principals (A : Set L) : sInf (principal '' A) = generatedSublocale A := by
  apply le_antisymm
  · apply le_gen.mpr
    intro b hb
    exact le_principal.mp (sInf_le (Set.mem_image_of_mem principal hb))
  · apply le_sInf
    rintro _ ⟨b, hb, rfl⟩
    exact le_principal.mpr (gen_sub _ hb)

lemma direct_gc (f : FrameHom M L) : GaloisConnection f (directImage f) := by
  intro b x
  refine ⟨fun h => le_sSup h, ?_⟩
  intro h
  have hbf : f b ≤ f (directImage f x) := by
    calc
      f b = f (b ⊓ directImage f x) := congrArg f (inf_eq_left.mpr h).symm
      _ = f b ⊓ f (directImage f x) := map_inf f _ _
      _ ≤ _ := inf_le_right
  apply hbf.trans
  change f (sSup _) ≤ x
  rw [map_sSup]
  apply sSup_le
  rintro _ ⟨y, hy, rfl⟩
  exact hy

lemma stable_ok (f : FrameHom M L) {B : Set M} (hB : IsSublocale B) :
    IsSublocale (stablePreimage f B) := by
  constructor
  · intro T hT a
    rw [right_sInf (gc_inf_himp (a := a)) T, right_sInf (direct_gc f)]
    apply hB.1
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact hT ht a
  · intro a b hb c
    rw [himp_himp]
    exact hb (c ⊓ a)

abbrev gmap (f : FrameHom M L) := dissolutionInverseImage f

lemma g_carrier (f : FrameHom M L) (U : DissolutionOpens M) :
    carrier (gmap f U) = stablePreimage f (carrier U) := by
  exact congrArg carrier (gen_self (mkSub _ (stable_ok f (carrier_ok U))))

lemma g_mono (f : FrameHom M L) : Monotone (gmap f) := by
  intro U V h
  change carrier (gmap f V) ⊆ carrier (gmap f U)
  rw [g_carrier, g_carrier]
  exact fun _ hx a => h (hx a)

lemma g_iSup (f : FrameHom M L) {ι : Sort*} (V : ι → DissolutionOpens M) :
    gmap f (⨆ i, V i) = ⨆ i, gmap f (V i) := by
  apply sublocale_ext
  ext x
  simp only [g_carrier, mem_diSup, stablePreimage, Set.mem_ofPred_eq]
  exact ⟨fun h i a => h a i, fun h a i => h i a⟩

lemma g_sup (f : FrameHom M L) (V W : DissolutionOpens M) :
    gmap f (V ⊔ W) = gmap f V ⊔ gmap f W := by
  apply sublocale_ext
  ext x
  simp only [g_carrier, mem_dsup_pair, stablePreimage, Set.mem_ofPred_eq]
  exact forall_and

lemma g_bot (f : FrameHom M L) : gmap f ⊥ = ⊥ := by
  apply sublocale_ext
  ext x
  rw [g_carrier]
  refine ⟨fun _ _ h => False.elim h, fun _ _ _ h => False.elim h⟩

lemma criterion_shape (f : FrameHom M L) (A : Set M) :
    carrier (sInf (gmap f '' (principal '' A))) = implicationMeetHull
      {x : L | ∃ b ∈ A, x ∈ stablePreimage f (Set.range (fun a : M => a ⇨ b))} := by
  change carrier (generatedSublocale {x | ∃ U ∈ gmap f '' (principal '' A), x ∈ carrier U}) = _
  rw [carrier_gen_eq_hull]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, hx⟩
    exact ⟨b, hb, g_carrier f (principal b) ▸ hx⟩
  · rintro ⟨b, hb, hx⟩
    exact ⟨_, Set.mem_image_of_mem _ (Set.mem_image_of_mem _ hb), (g_carrier f (principal b)).symm ▸ hx⟩

lemma criterion_inf (f : FrameHom M L) : opensCriterion f ↔
    ∀ S : Set (DissolutionOpens M), gmap f (sInf S) = sInf (gmap f '' S) := by
  have reform (A : Set M) :
      stablePreimage f (implicationMeetHull A) = implicationMeetHull
        {x : L | ∃ b ∈ A, x ∈ stablePreimage f (Set.range (fun a : M => a ⇨ b))} ↔
        gmap f (generatedSublocale A) = sInf (gmap f '' (principal '' A)) := by
    rw [← carrier_gen_eq_hull, ← g_carrier, ← criterion_shape]
    exact ⟨sublocale_ext, congrArg carrier⟩
  constructor
  · intro h S
    let A : Set M := {b | ∃ U ∈ S, b ∈ carrier U}
    change gmap f (generatedSublocale A) = _
    rw [(reform A).mp (h A)]
    apply le_antisymm
    · apply le_sInf
      rintro _ ⟨U, hU, rfl⟩
      rw [← (reform A).mp (h A)]
      exact g_mono f (sInf_le hU)
    · apply le_sInf
      rintro _ ⟨_, ⟨b, ⟨U, hU, hb⟩, rfl⟩, rfl⟩
      exact (sInf_le (Set.mem_image_of_mem _ hU)).trans (g_mono f (le_principal.mpr hb))
  · intro h A
    apply (reform A).mpr
    rw [← inf_principals A, h]

lemma frob_compl {α β : Type*} [DistribLattice α] [BoundedOrder α]
    [DistribLattice β] [BoundedOrder β]
    {l : α → β} {g : β → α} (gc : GaloisConnection l g)
    (U : α) {V W : β} (h : IsCompl V W) (hg : IsCompl (g V) (g W)) :
    l (U ⊓ g V) = l U ⊓ V := by
  apply le_antisymm
  · exact le_inf (gc.monotone_l inf_le_left) ((gc _ _).mpr inf_le_right)
  · have hsplit : U = (U ⊓ g V) ⊔ (U ⊓ g W) := by
      rw [← inf_sup_left, hg.sup_eq_top, inf_top_eq]
    have hl : l U = l (U ⊓ g V) ⊔ l (U ⊓ g W) :=
      (congrArg l hsplit).trans gc.l_sup
    have hw : l (U ⊓ g W) ≤ W := (gc _ _).mpr inf_le_right
    calc
      l U ⊓ V = (l (U ⊓ g V) ⊓ V) ⊔ (l (U ⊓ g W) ⊓ V) := by rw [← inf_sup_right, ← hl]
      _ ≤ l (U ⊓ g V) := sup_le inf_le_left
        ((inf_le_inf_right V hw).trans (h.symm.inf_eq_bot.le.trans bot_le))

lemma general_solution (f : FrameHom M L) : IsDissolutionOpen f ↔ opensCriterion f := by
  rw [criterion_inf]
  constructor
  · rintro ⟨l, gc, _⟩ S
    exact right_sInf gc S
  · intro hi
    let l (U : DissolutionOpens L) : DissolutionOpens M := sInf {V | U ≤ gmap f V}
    have gc : GaloisConnection l (gmap f) := by
      intro U V
      have hh : U ≤ gmap f (l U) := by
        change U ≤ gmap f (sInf {W | U ≤ gmap f W})
        rw [hi]
        apply le_sInf
        rintro _ ⟨W, hW, rfl⟩
        exact hW
      exact ⟨fun h => hh.trans (g_mono f h), fun h => sInf_le h⟩
    refine ⟨l, gc, ?_⟩
    intro U V
    change l (U ⊓ gmap f V) = l U ⊓ V
    have hC (W : DissolutionOpens M) (hW : IsComplemented W) :
        l (U ⊓ gmap f W) = l U ⊓ W := by
      obtain ⟨Z, hZ⟩ := hW
      refine frob_compl gc U hZ (IsCompl.of_eq ?_ ?_)
      · have hpair : gmap f '' ({W, Z} : Set (DissolutionOpens M)) = {gmap f W, gmap f Z} := by
          ext Q
          simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨T, rfl | rfl, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨W, Or.inl rfl, rfl⟩
            · exact ⟨Z, Or.inr rfl, rfl⟩
        simpa only [hpair, sInf_pair, hZ.inf_eq_bot, g_bot]
          using (hi ({W, Z} : Set (DissolutionOpens M))).symm
      · rw [← g_sup, hZ.sup_eq_top, gc.u_top]
    let B (b : M) := dclosed (nucleusAt V b) ⊓ dopen b
    have hB (b : M) : IsComplemented (B b) :=
      IsComplemented.inf ⟨_, dcompl _⟩ ⟨_, (dcompl _).symm⟩
    calc
      l (U ⊓ gmap f V) = l (⨆ b, U ⊓ gmap f (B b)) := by
        rw [← inf_iSup_eq, ← g_iSup, ← show V = ⨆ b, B b from dissolution_basis V]
      _ = ⨆ b, l (U ⊓ gmap f (B b)) := gc.l_iSup
      _ = ⨆ b, l U ⊓ B b := by simp only [hC _ (hB _)]
      _ = l U ⊓ V := by rw [← inf_iSup_eq, ← show V = ⨆ b, B b from dissolution_basis V]

end OMA.S_mo_513289

theorem OMA.solution : type_of% @OMA.S_mo_513289.main := by
  constructor
  · intro L M _ _ f
    exact OMA.S_mo_513289.general_solution f
  · intro X Y _ _ _ _ _ _ f
    exact OMA.S_mo_513289.general_solution (TopologicalSpace.Opens.comap f)