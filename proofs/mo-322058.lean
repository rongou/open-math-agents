import OMAStatements.S_mo_322058

open Set Topology Filter unitInterval

namespace OMA.Mo322058

open OMA.S_mo_322058

def R (x y : Pt) : Prop := x = y ∨ y.level < x.level

lemma rr (x : Pt) : R x x := Or.inl rfl

lemma rt {x y z : Pt} (h : R x y) (k : R y z) : R x z := by
  rcases h with rfl | h
  · exact k
  rcases k with rfl | k
  · exact Or.inr h
  · exact Or.inr (k.trans h)

lemma up_open (x : Pt) : IsOpen {y | R x y} := by
  intro y hy z hz
  exact rt hy (Or.inr hz)

lemma spec_pt {x y : Pt} : x ⤳ y ↔ R y x := by
  rw [specializes_iff_forall_open]
  refine ⟨fun h => h _ (up_open y) (rr y), ?_⟩
  intro h s hs hy
  rcases h with rfl | h
  · exact hy
  · exact hs y hy x h

lemma bottom_contractible {A : Type} [TopologicalSpace A] (c : A) (hc : ∀ x : A, x ⤳ c) :
    ContractibleSpace A := by
  classical
  rw [contractible_iff_id_nullhomotopic]
  let s : Set (I × A) := {z | z.1 = 1}
  have hs : IsClosed s := isClosed_singleton.preimage continuous_fst
  refine ⟨c, ⟨{ toFun := s.piecewise (fun _ => c) Prod.snd,
                 continuous_toFun := hs.continuous_piecewise_of_specializes
                   continuous_const continuous_snd (fun z => hc z.2),
                 map_zero_left := fun x => ?_,
                 map_one_left := fun x => ?_ }⟩⟩
  · simp [s, Set.piecewise]
  · simp [s, Set.piecewise]

lemma top_contractible {A : Type} [TopologicalSpace A] (c : A) (hc : ∀ x : A, c ⤳ x) :
    ContractibleSpace A := by
  classical
  rw [contractible_iff_id_nullhomotopic]
  let s : Set (I × A) := {z | z.1 = 0}
  have hs : IsClosed s := isClosed_singleton.preimage continuous_fst
  refine ⟨c, ⟨{ toFun := s.piecewise Prod.snd (fun _ => c),
                 continuous_toFun := hs.continuous_piecewise_of_specializes
                   continuous_snd continuous_const (fun z => hc z.2),
                 map_zero_left := fun x => ?_,
                 map_one_left := fun x => ?_ }⟩⟩
  · simp [s, Set.piecewise]
  · simp [s, Set.piecewise]

lemma spec_false (p : Prop) : p ⤳ False := by
  rw [specializes_iff_nhds, nhds_false]
  exact le_top

lemma prop_contractible : ContractibleSpace Prop := bottom_contractible False spec_false

lemma prop_strong : StronglyLocallyContractibleSpace Prop := by
  constructor
  intro p
  rw [Filter.hasBasis_iff]
  intro U
  refine ⟨?_, fun ⟨V, hV, hVU⟩ => Filter.mem_of_superset hV.1 hVU⟩
  intro hU
  by_cases hp : p
  · have h : p = True := eq_true hp
    subst p
    have hm : True ∈ U := mem_of_mem_nhds hU
    have hsub : ({True} : Set Prop) ⊆ U := singleton_subset_iff.mpr hm
    refine ⟨{True}, ⟨isOpen_singleton_true.mem_nhds (mem_singleton _), ?_⟩, hsub⟩
    have : Nonempty ({True} : Set Prop) := ⟨⟨True, mem_singleton _⟩⟩
    have : Subsingleton ({True} : Set Prop) := ⟨fun x y => Subtype.ext
      ((mem_singleton_iff.mp x.property).trans (mem_singleton_iff.mp y.property).symm)⟩
    infer_instance
  · have h : p = False := eq_false hp
    subst p
    have hfull : U = univ := by simpa only [nhds_false, Filter.mem_top] using hU
    subst U
    have hc : ContractibleSpace (univ : Set Prop) :=
      bottom_contractible ⟨False, mem_univ _⟩ (fun x => (subtype_specializes_iff _ _).mpr (spec_false x.val))
    exact ⟨univ, ⟨hU, hc⟩, Subset.rfl⟩

lemma prop_open {s : Set Prop} (h : False ∈ s → True ∈ s) : IsOpen s := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  by_cases h' : p
  · have he : p = True := eq_true h'
    subst p
    simpa [nhds_true] using hp
  · have he : p = False := eq_false h'
    subst p
    rw [nhds_false, Filter.mem_top]
    apply eq_univ_of_forall
    intro q
    by_cases hq : q
    · rw [eq_true hq]; exact h hp
    · rwa [eq_false hq]

def a : Pt := ⟨2, 0⟩
def b : Pt := ⟨2, 1⟩
def c : Pt := ⟨1, 1⟩
def d : Pt := ⟨1, 0⟩
def e : Pt := ⟨0, 0⟩

lemma phi_cont : Continuous phi := by
  apply continuous_Prop.mpr
  change ∀ p, phi p → ∀ q : Pt, q.level < p.level → phi q
  intro p hp q hq
  apply Or.inl
  rcases hp with hp | rfl
  · rw [hp] at hq
    exact (Fin.not_lt_zero _ hq).elim
  · change q.level < (1 : Fin 3) at hq
    omega

lemma phi_open : IsOpenMap phi := by
  intro s hs
  apply prop_open
  rintro ⟨p, hp, he⟩
  refine ⟨e, ?_, eq_true (Or.inl rfl)⟩
  apply hs p hp e
  change (0 : Fin 3) < p.level
  have hn : p.level ≠ 0 := fun hl => of_eq_false he (Or.inl hl)
  exact lt_of_le_of_ne (Fin.zero_le _) hn.symm

lemma phi_closed : IsClosedMap phi := by
  intro s hs
  constructor
  apply prop_open
  intro hf ht
  obtain ⟨x, hx, he⟩ := ht
  apply hf
  refine ⟨a, ?_, eq_false (show ¬ phi a by unfold phi a; decide)⟩
  by_contra ha
  have hop : ∀ p ∈ sᶜ, ∀ q : Pt, q.level < p.level → q ∈ sᶜ := hs.isOpen_compl
  apply (hop a ha x ?_) hx
  change x.level < (2 : Fin 3)
  rcases of_eq_true he with h | rfl
  · rw [h]; decide
  · decide

lemma phi_proper : IsProperMap phi :=
  isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨phi_cont, phi_closed, fun _ => (Set.toFinite _).isCompact⟩

lemma true_center (x : Pt) : phi x → R d x := by
  rcases x with ⟨l, i⟩
  fin_cases l <;> fin_cases i <;> unfold phi R <;> decide

lemma false_center (x : Pt) : ¬ phi x → R x c := by
  rcases x with ⟨l, i⟩
  fin_cases l <;> fin_cases i <;> unfold phi R <;> decide

lemma phi_fibers (p : Prop) : ContractibleSpace (phi ⁻¹' {p}) := by
  by_cases hp : p
  · have he : p = True := eq_true hp
    subst p
    apply bottom_contractible (⟨d, eq_true (Or.inr rfl)⟩ : phi ⁻¹' {True})
    intro x
    apply (subtype_specializes_iff _ _).mpr
    apply spec_pt.mpr
    exact true_center x.val (of_eq_true x.property)
  · have he : p = False := eq_false hp
    subst p
    apply top_contractible (⟨c, eq_false (show ¬ phi c by unfold phi c; decide)⟩ : phi ⁻¹' {False})
    intro x
    apply (subtype_specializes_iff _ _).mpr
    apply spec_pt.mpr
    exact false_center x.val (of_eq_false x.property)

lemma fixed_of_level_le {x y : Pt} (h : R x y) (hr : x.level ≤ y.level) : y = x := by
  rcases h with h | h
  · exact h.symm
  · exact (not_lt_of_ge hr h).elim

lemma level_lt_of_pair {x y z : Pt} (hr : y.level = z.level) (hn : y ≠ z)
    (hy : R x y) (hz : R x z) : y.level < x.level := by
  rcases hy with rfl | h
  · rcases hz with h | h
    · exact (hn h).elim
    · simpa only [hr] using h
  · exact h

def Preserves (g : Pt → Pt) : Prop := ∀ ⦃x y⦄, R x y → R (g x) (g y)

lemma preserves_of_cont {g : Pt → Pt} (hg : Continuous g) : Preserves g := by
  intro x y h
  apply spec_pt.mp
  exact (spec_pt.mpr h).map hg

lemma fixes_up {g : Pt → Pt} (hg : Preserves g) (hu : ∀ x, R x (g x)) : ∀ x, g x = x := by
  have bot (x : Pt) (hx : x.level = 0) : g x = x :=
    fixed_of_level_le (hu x) (by rw [hx]; exact Fin.zero_le _)
  have step (x : Pt) (k : Fin 3) (hk : k < x.level)
      (hle : (x.level : Nat) ≤ (k : Nat) + 1)
      (hfix : ∀ y : Pt, y.level = k → g y = y) : g x = x := by
    let y : Pt := ⟨k, 0⟩
    let z : Pt := ⟨k, 1⟩
    have hy : R (g x) y := hfix y rfl ▸ hg (Or.inr hk : R x y)
    have hz : R (g x) z := hfix z rfl ▸ hg (Or.inr hk : R x z)
    have hn : y ≠ z := fun h => (by decide : (0 : Fin 2) ≠ 1) (congrArg Pt.idx h)
    have hlt := level_lt_of_pair (y := y) (z := z) rfl hn hy hz
    change k < (g x).level at hlt
    exact fixed_of_level_le (hu x) (by omega)
  have mid (x : Pt) (hx : x.level = 1) : g x = x :=
    step x 0 (by rw [hx]; decide) (by rw [hx]; decide) bot
  have top (x : Pt) (hx : x.level = 2) : g x = x :=
    step x 1 (by rw [hx]; decide) (by rw [hx]; decide) mid
  intro x
  have hh : x.level = 0 ∨ x.level = 1 ∨ x.level = 2 := by omega
  rcases hh with h | h | h
  · exact bot x h
  · exact mid x h
  · exact top x h

def flip (x : Pt) : Pt := ⟨x.level.rev, x.idx⟩

@[simp] lemma flip_flip (x : Pt) : flip (flip x) = x := by cases x; simp [flip]

lemma flip_R {x y : Pt} (h : R x y) : R (flip y) (flip x) := by
  rcases h with rfl | h
  · exact rr _
  · exact Or.inr (Fin.rev_lt_rev.mpr h)

lemma fixes_down {g : Pt → Pt} (hg : Preserves g) (hd : ∀ x, R (g x) x) : ∀ x, g x = x := by
  let f := fun x => flip (g (flip x))
  have hf : Preserves f := fun _ _ h => flip_R (hg (flip_R h))
  have hu (x : Pt) : R x (f x) := by simpa [f] using flip_R (hd (flip x))
  intro x
  simpa [f] using congrArg flip (fixes_up hf hu (flip x))

lemma pt_not_contractible : ¬ ContractibleSpace Pt := by
  intro h
  obtain ⟨p, ⟨H⟩⟩ := id_nullhomotopic Pt
  have hc (t : I) : Preserves (fun x => H (t, x)) :=
    preserves_of_cont (H.continuous.comp (continuous_const.prodMk continuous_id))
  let U (t : I) : Set I := ⋂ x : Pt, {s | R (H (t, x)) (H (s, x))}
  have hu (t : I) : IsOpen (U t) :=
    isOpen_iInter_of_finite (fun x => (up_open (H (t, x))).preimage
      (H.continuous.comp (continuous_id.prodMk continuous_const)))
  have hmem {t s : I} : s ∈ U t ↔ ∀ x, R (H (t, x)) (H (s, x)) := mem_iInter
  let S : Set I := {t | ∀ x, H (t, x) = x}
  have ho : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    apply Filter.mem_of_superset ((hu t).mem_nhds (hmem.mpr (fun x => rr _)))
    intro s hs
    apply fixes_up (hc s)
    intro x
    have h' := hmem.mp hs x
    rw [ht x] at h'
    exact h'
  have hcl : IsClosed S := by
    constructor
    rw [isOpen_iff_mem_nhds]
    intro t ht
    apply Filter.mem_of_superset ((hu t).mem_nhds (hmem.mpr (fun x => rr _)))
    intro s hs hsid
    apply ht
    apply fixes_down (hc t)
    intro x
    have h' := hmem.mp hs x
    rw [hsid x] at h'
    exact h'
  have hzero : 0 ∈ S := fun x => by simp
  have hone : (1 : I) ∈ S := by
    rw [IsClopen.eq_univ ⟨hcl, ho⟩ ⟨0, hzero⟩]
    trivial
  have ha : p = a := by simpa using hone a
  have hb : p = b := by simpa using hone b
  exact (show a ≠ b by decide) (ha.symm.trans hb)

end OMA.Mo322058

open OMA.Mo322058 in
theorem OMA.solution : type_of% @OMA.S_mo_322058.main := by
  let h := prop_strong
  exact ⟨phi_cont, phi_open, phi_proper, prop_contractible,
    @StronglyLocallyContractibleSpace.locallyContractible Prop _ h, h, phi_fibers,
    pt_not_contractible⟩
