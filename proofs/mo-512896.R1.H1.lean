import OMAReductions.R_mo_512896_R1
import Mathlib

/-!
Kunen's weak P-point theorem on the Stone remainder, localized to an infinite set.
We use Simon's finite-prefix presentation of the independent linked matrix.
For each sequence of subsets, either exclude a finite intersection, or add a
continuum of sets whose sufficiently large intersections refine that sequence
modulo finite sets. This handles all sequences before passing to an ultrafilter.

Sources
* K. Kunen, Weak P-points in N* (1980).
* J. L. Verner, Ultrafilters and Independent Systems, section 2.1, Theorem 2.13
  and Lemmas 2.15–16, https://ktiml.mff.cuni.cz/~verner/download/ultrafilters_and_independent_systems.pdf
-/

namespace OMA.WeakPPoint
open Set Filter Topology Cardinal

abbrev Label := ℕ → Bool
abbrev Word (k : ℕ) := Fin k → Bool
abbrev Table (k : ℕ) := Word k → Finset (Word k)
abbrev Code := Σ k : ℕ, Table k
abbrev Test := ℕ → Set ℕ

def pref (k : ℕ) (a : Label) : Word k := fun i => a i.val

lemma separate (I : Finset Label) :
    ∀ᶠ k in atTop, Set.InjOn (pref k) (↑I : Set Label) := by
  have h : ∀ᶠ k in atTop, ∀ x ∈ I, ∀ y ∈ I, pref k x = pref k y → x = y := by
    refine I.eventually_all.mpr fun x _ => I.eventually_all.mpr fun y _ => ?_
    by_cases e : x = y
    · exact Eventually.of_forall fun _ _ => e
    have : ∃ j, x j ≠ y j := by
      by_contra! h
      exact e (funext h)
    obtain ⟨j, hj⟩ := this
    exact (eventually_gt_atTop j).mono fun k hk he =>
      False.elim (hj (congrFun he ⟨j, hk⟩))
  exact h.mono fun _ h' _ hx _ hy => h' _ hx _ hy

/-- An assigned finite set in each of finitely many independent columns. -/
def Fits (d : Code) (J : Finset Label) (R : Label → Finset Label) : Prop :=
  ∀ j ∈ J, d.2 (pref d.1 j) = (R j).image (pref d.1)

/-- F can still realize each finite assignment away from the discarded columns B. -/
def Good (e : Code → ℕ) (F : Filter ℕ) (B : Set Label) : Prop :=
  ∀ A ∈ F, ∀ J : Finset Label, (∀ j ∈ J, j ∉ B) →
    ∀ R : Label → Finset Label, ∃ d : Code, e d ∈ A ∧ Fits d J R

def start (e : Code → ℕ) : Filter ℕ :=
  Filter.map e (Filter.comap (fun d : Code => d.1) atTop)

lemma good_start (e : Code → ℕ) (B : Set Label) : Good e (start e) B := by
  classical
  intro A hA J _ R
  obtain ⟨T, hT, hsub⟩ := mem_comap.mp (mem_map.mp hA)
  obtain ⟨k, hk, hkT⟩ := ((separate J).and (show ∀ᶠ i in atTop, i ∈ T from hT)).exists
  let f : Word k → Label := fun w =>
    if h : ∃ j ∈ J, pref k j = w then h.choose else fun _ => false
  let q : Table k := fun w => (R (f w)).image (pref k)
  refine ⟨⟨k, q⟩, hsub (show k ∈ T from hkT), ?_⟩
  intro j hj
  have h : ∃ i ∈ J, pref k i = pref k j := ⟨j, hj, rfl⟩
  have hf : f (pref k j) = j := by
    simp only [f, dif_pos h]
    exact hk h.choose_spec.1 hj h.choose_spec.2
  change (R (f (pref k j))).image (pref k) = _
  rw [hf]

lemma start_avoids {e : Code → ℕ} (he : Function.Injective e) (x : ℕ) :
    {y | y ≠ x} ∈ start e := by
  apply mem_map.mpr
  apply mem_comap.mpr
  by_cases hx : ∃ d, e d = x
  · obtain ⟨d, rfl⟩ := hx
    refine ⟨{n | d.1 < n}, eventually_gt_atTop d.1, ?_⟩
    intro z hz heq
    exact (ne_of_gt (show d.1 < z.1 from hz)) (congrArg Sigma.fst (he heq))
  · exact ⟨univ, univ_mem, fun z _ eq => hx ⟨z, eq⟩⟩

def upto (U : Test) (n : ℕ) : Set ℕ := {x | ∀ i ≤ n, x ∈ U i}

/-- The chosen word has a row entry. Its row cardinality determines the required prefix. -/
def bucket (e : Code → ℕ) (U : Test) (j : Label) (a : Label) : Set ℕ :=
  {x | ∃ d : Code, e d = x ∧ pref d.1 a ∈ d.2 (pref d.1 j) ∧
    x ∈ upto U (d.2 (pref d.1 j)).card}

def Works (e : Code → ℕ) (U : Test) (F : Filter ℕ) (B : Set Label) : Prop :=
  ∀ A ∈ F, ∀ J : Finset Label, (∀ j ∈ J, j ∉ B) →
    ∀ R : Label → Finset Label, ∀ n : ℕ,
      ∃ d : Code, e d ∈ A ∧ Fits d J R ∧ e d ∈ upto U n

lemma good_add {e : Code → ℕ} {U : Test} {F : Filter ℕ} {B : Set Label}
    (h : Works e U F B) (j : Label) (hj : j ∉ B) :
    Good e (F ⊓ generate (range (bucket e U j))) (insert j B) := by
  classical
  intro A hA J hJ R
  obtain ⟨D, hD, E, hE, rfl⟩ := mem_inf_iff.mp hA
  obtain ⟨s, ⟨hs, hs'⟩, hsE⟩ := (hasBasis_generate _).mem_iff.mp hE
  rw [← image_univ] at hs'
  obtain ⟨t, _, ht, rfl⟩ := hs.exists_subset_finite_image_eq hs'
  let I := ht.toFinset
  let R' := fun l => if l = j then I else R l
  have hJ' : ∀ l ∈ insert j J, l ∉ B := by
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl
    · exact hj
    · exact fun hb => hJ _ hl (Or.inr hb)
  obtain ⟨d, hd, hd', hdU⟩ := h D hD _ hJ' R' I.card
  have hval : d.2 (pref d.1 j) = I.image (pref d.1) := by
    simpa [R'] using hd' j (Finset.mem_insert_self _ _)
  refine ⟨d, ⟨hd, hsE ?_⟩, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    refine ⟨d, rfl, ?_, ?_⟩
    · rw [hval]
      exact Finset.mem_image_of_mem _ (ht.mem_toFinset.mpr ha)
    · intro i hi
      rw [hval] at hi
      exact hdU i (le_trans hi Finset.card_image_le)
  · intro l hl
    have hne : l ≠ j := fun e' => hJ _ hl (Or.inl e')
    simpa [R', hne] using hd' l (Finset.mem_insert_of_mem hl)

/-- A failed finite test gives the exact columns to discard to exclude that test. -/
lemma good_exclude {e : Code → ℕ} {U : Test} {F : Filter ℕ} {B : Set Label}
    (g : Good e F B) (h : ¬ Works e U F B) :
    ∃ (n : ℕ) (K : Finset Label),
      Good e (F ⊓ 𝓟 (upto U n)ᶜ) (B ∪ ↑K) := by
  classical
  unfold Works at h
  push Not at h
  obtain ⟨A, hA, J, hJ, R, n, bad⟩ := h
  refine ⟨n, J, ?_⟩
  intro E hE K hK S
  have h' : ∀ l ∈ J ∪ K, l ∉ B := by
    intro l hl
    rcases Finset.mem_union.mp hl with hl | hl
    · exact hJ _ hl
    · exact fun hb => hK l hl (Or.inl hb)
  let T := fun l => if l ∈ J then R l else S l
  obtain ⟨d, ⟨hdA, hdE⟩, hfit⟩ := g _ (inter_mem hA (mem_inf_principal.mp hE)) _ h' T
  have hj : Fits d J R := by
    intro l hl
    simpa [T, hl] using hfit l (Finset.mem_union_left _ hl)
  refine ⟨d, hdE (bad d hdA hj), ?_⟩
  intro l hl
  have hn : l ∉ J := fun hlj => hK _ hl (Or.inr hlj)
  simpa [T, hn] using hfit l (Finset.mem_union_right _ hl)

abbrev Action := Filter ℕ × Finset Label

def StepOK (e : Code → ℕ) (U : Test) (F : Filter ℕ) (B : Set Label)
    (a : Action) : Prop :=
  a.1 ≤ F ∧ Good e a.1 (B ∪ ↑a.2) ∧
  ((∃ n, (upto U n)ᶜ ∈ a.1) ∨ (∃ j, ∀ x, bucket e U j x ∈ a.1))

lemma mk_label : #Label = 𝔠 := by
  simp [Label, two_power_aleph0]

lemma step_exists {e : Code → ℕ} (U : Test) {F : Filter ℕ} {B : Set Label}
    (g : Good e F B) (hb : #B < 𝔠) : ∃ a : Action, StepOK e U F B a := by
  classical
  by_cases h : Works e U F B
  · have : ∃ j, j ∉ B := by
      by_contra! h'
      have eq : B = Set.univ := univ_subset_iff.mp (fun j _ => h' j)
      rw [eq, mk_univ, mk_label] at hb
      exact lt_irrefl _ hb
    obtain ⟨j, hj⟩ := this
    refine ⟨⟨F ⊓ generate (range (bucket e U j)), {j}⟩, inf_le_left, ?_, Or.inr ?_⟩
    · simpa [union_comm] using good_add h j hj
    · exact ⟨j, fun x => mem_inf_of_right (mem_generate_of_mem ⟨x, rfl⟩)⟩
  · obtain ⟨n, K, hk⟩ := good_exclude g h
    exact ⟨⟨F ⊓ 𝓟 (upto U n)ᶜ, K⟩, inf_le_left, hk,
      Or.inl ⟨n, mem_inf_of_right (mem_principal_self _)⟩⟩

noncomputable def nextAction (e : Code → ℕ) (U : Test) (F : Filter ℕ) (B : Set Label) :
    Action := Classical.epsilon (StepOK e U F B)

abbrev Index := (𝔠 : Cardinal.{0}).ord.ToType

lemma enumeration : Nonempty (Index ≃ Test) := by
  apply Cardinal.eq.mp
  unfold Index Test
  rw [Cardinal.mk_ord_toType]
  simp [mk_set, two_power_aleph0, continuum_power_aleph0]

def previous (e : Code → ℕ) {L : Type} (a : L → Action) :=
  start e ⊓ ⨅ i : L, (a i).1

def removed {L : Type} (a : L → Action) : Set Label :=
  ⋃ i : L, (↑(a i).2 : Set Label)

/-- Fewer than continuum many prior steps, each using finitely many columns. -/
lemma fresh {i : Index} (a : Iio i → Action) : #(removed a) < 𝔠 := by
  have hi : #(Iio i) < 𝔠 := by
    simpa [Index] using (mk_Iio_lt i (by simp [Index]))
  refine (mk_iUnion_le (fun j : Iio i => (↑(a j).2 : Set Label))).trans_lt ?_
  apply mul_lt_of_lt aleph0_lt_continuum.le hi
  refine lt_of_le_of_lt (ciSup_le' ?_) aleph0_lt_continuum
  intro j
  exact mk_le_aleph0

noncomputable def actions (e : Code → ℕ) (u : Index → Test) : Index → Action :=
  wellFounded_lt.fix fun i rec =>
    let hist : Iio i → Action := fun j => rec j.val j.property
    nextAction e (u i) (previous e hist) (removed hist)

def history (a : Index → Action) (i : Index) : Iio i → Action :=
  fun j => a j.val

lemma actions_eq (e : Code → ℕ) (u : Index → Test) (i : Index) :
    actions e u i = nextAction e (u i) (previous e (history (actions e u) i))
      (removed (history (actions e u) i)) := by
  conv => lhs; unfold actions; rw [WellFounded.fix_eq]
  rfl

lemma good_previous {e : Code → ℕ} {u : Index → Test} {a : Index → Action}
    {S : Set Index} (hS : ∀ i ∈ S, ∀ j : Index, j < i → j ∈ S)
    (h : ∀ i ∈ S, StepOK e (u i) (previous e (history a i)) (removed (history a i)) (a i)) :
    Good e (previous e (fun i : S => a i.val)) (removed (fun i : S => a i.val)) := by
  classical
  have anti : Antitone (fun i : S => (a i.val).1) := by
    intro i j hij
    rcases lt_or_eq_of_le hij with lt | rfl
    · exact (h j.val j.property).1.trans
        (inf_le_right.trans (iInf_le _ (⟨i.val, lt⟩ : Iio j.val)))
    · exact le_rfl
  intro A hA J hJ R
  obtain ⟨D, hD, E, hE, rfl⟩ := mem_inf_iff.mp hA
  by_cases hne : Nonempty S
  · have dir : Directed (· ≥ ·) (fun i : S => (a i.val).1) := by
      exact fun i j => ⟨max i j, anti (le_max_left _ _), anti (le_max_right _ _)⟩
    obtain ⟨i, hi⟩ := (mem_iInf_of_directed dir E).mp hE
    have h' := h i.val i.property
    have hD' : D ∈ (a i.val).1 := h'.1 (mem_inf_of_left hD)
    refine h'.2.1 _ (inter_mem hD' hi) _ ?_ R
    intro l hl hes
    apply hJ l hl
    rcases hes with hes | hes
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hes
      exact mem_iUnion.mpr ⟨⟨k.val, hS _ i.property k.val k.property⟩, hk⟩
    · exact mem_iUnion.mpr ⟨i, hes⟩
  · have : IsEmpty S := not_nonempty_iff.mp hne
    have hE' : E = Set.univ := by simpa [iInf_of_empty] using hE
    rw [hE', inter_univ]
    exact good_start _ _ _ hD J hJ R

lemma actions_ok (e : Code → ℕ) (u : Index → Test) (i : Index) :
    StepOK e (u i) (previous e (history (actions e u) i))
      (removed (history (actions e u) i)) (actions e u i) := by
  refine wellFounded_lt.induction (C := fun k : Index =>
    StepOK e (u k) (previous e (history (actions e u) k))
      (removed (history (actions e u) k)) (actions e u k)) i ?_
  · intro i ih
    have g : Good e (previous e (history (actions e u) i)) (removed (history (actions e u) i)) :=
      good_previous (u := u) (S := Iio i) (a := actions e u)
        (fun _ hj _ hk => lt_trans hk hj) (fun j hj => ih j hj)
    rw [actions_eq e u i]
    exact Classical.epsilon_spec (step_exists (u i) g (fresh _))

lemma exists_full (e : Code → ℕ) :
    ∃ p : Ultrafilter ℕ, (p : Filter ℕ) ≤ start e ∧
      ∀ U : Test, (∀ i, U i ∈ p) → ∃ j, ∀ a, bucket e U j a ∈ p := by
  obtain ⟨u⟩ := enumeration
  let a := actions e u
  let H := fun i : (Set.univ : Set Index) => a i.val
  let F := previous e H
  have g : Good e F (removed H) :=
    good_previous (S := Set.univ) (a := a) (u := u)
      (fun _ _ _ _ => trivial) (fun i _ => actions_ok _ _ i)
  have : F.NeBot := by
    apply neBot_iff.mpr
    intro h
    obtain ⟨d, hd, _⟩ := g ∅ (by rw [h]; exact mem_bot) ∅
      (fun j hj => False.elim (Finset.notMem_empty _ hj)) (fun _ => ∅)
    exact hd
  obtain ⟨p, hp⟩ := Ultrafilter.exists_le F
  refine ⟨p, hp.trans inf_le_left, ?_⟩
  intro U hU
  obtain ⟨i, rfl⟩ := u.surjective U
  have hpi : (p : Filter ℕ) ≤ (a i).1 :=
    hp.trans (inf_le_right.trans (iInf_le _ (⟨i, trivial⟩ : (Set.univ : Set Index))))
  rcases (actions_ok e u i).2.2 with ⟨n, hn⟩ | ⟨j, hj⟩
  · have hmem : upto (u i) n ∈ p := by
      have h : ∀ᶠ x in (p : Filter ℕ), ∀ k ∈ Finset.range (n+1), x ∈ (u i) k :=
        (Finset.range (n+1)).eventually_all.mpr fun k _ => hU k
      exact h.mono fun _ hx k hk => hx k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    exact False.elim (Ultrafilter.compl_mem_iff_notMem.mp (hpi hn) hmem)
  · exact ⟨j, fun x => hpi (hj x)⟩

/-- A free ultrafilter missing the ith test belongs to only finitely many buckets. -/
lemma bucket_bound {e : Code → ℕ} (he : Function.Injective e) (U : Test) (j : Label)
    {p : Ultrafilter ℕ} (hp : ∀ x, p ≠ pure x)
    (i : ℕ) (hi : U i ∉ p) : {a | bucket e U j a ∈ p}.Finite := by
  classical
  by_contra hinf
  obtain ⟨I, hI, hc⟩ := Set.Infinite.exists_subset_card_eq hinf (i + 1)
  obtain ⟨m, hm⟩ := eventually_atTop.mp (separate I)
  let E : Set ℕ := ⋃ k ∈ Set.Iio m, Set.range (fun q : Table k => e ⟨k,q⟩)
  have hE : E.Finite := (Set.finite_Iio m).biUnion fun _ _ => finite_range _
  have hp' : (p : Filter ℕ) ≤ cofinite :=
    p.le_cofinite_or_eq_pure.resolve_right (fun ⟨x, hx⟩ => hp x hx)
  have hE' : ∀ᶠ x in (p : Filter ℕ), x ∉ E :=
    hp' (mem_cofinite.mpr (by simpa using hE : Eᶜᶜ.Finite))
  have hb : ∀ᶠ x in (p : Filter ℕ), ∀ a ∈ I, x ∈ bucket e U j a :=
    I.eventually_all.mpr fun _ ha => hI ha
  have hu : ∀ᶠ x in (p : Filter ℕ), x ∉ U i := Ultrafilter.compl_mem_iff_notMem.mpr hi
  obtain ⟨x, hx, hxb, hxu⟩ := (hE'.and (hb.and hu)).exists
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < I.card by omega)
  obtain ⟨d, hd, _, hd'⟩ := hxb a ha
  have hmd : m ≤ d.1 := by
    by_contra! h
    exact hx (mem_iUnion.mpr ⟨d.1, mem_iUnion.mpr ⟨h, ⟨d.2, hd⟩⟩⟩)
  have hsub : I.image (pref d.1) ⊆ d.2 (pref d.1 j) := by
    refine Finset.image_subset_iff.mpr fun b hb' => ?_
    obtain ⟨d', hd'', hdb, _⟩ := hxb b hb'
    obtain rfl := he (hd''.trans hd.symm)
    exact hdb
  have hl := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn (hm d.1 hmd), hc] at hl
  exact hxu (hd' i (by omega))

theorem weakP (data : Set ℕ) (hd : data.Infinite) :
    ∃ p : Ultrafilter ℕ, data ∈ p ∧ (∀ x, p ≠ pure x) ∧
      ∀ S : Set (Ultrafilter ℕ), S.Countable →
        (∀ q ∈ S, ∀ x, q ≠ pure x) → p ∉ S → p ∉ closure S := by
  classical
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat Code
  let e : Code → ℕ := fun d => (hd.natEmbedding data (f d)).val
  have he : Function.Injective e :=
    Subtype.val_injective.comp ((hd.natEmbedding data).injective.comp hf)
  obtain ⟨p, hp, hpu⟩ := exists_full e
  have hpd : data ∈ p := hp (mem_map.mpr (mem_comap.mpr
    ⟨Set.univ, univ_mem, fun d _ => (hd.natEmbedding data (f d)).property⟩))
  refine ⟨p, hpd, ?_, ?_⟩
  · intro x hx
    have hn : {y | y ≠ x} ∈ p := hp (start_avoids he x)
    rw [hx] at hn
    exact hn rfl
  intro S hS hfree hn hcl
  have hne : S.Nonempty := by
    by_contra! h
    simp [h] at hcl
  obtain ⟨q, rfl⟩ := hS.exists_eq_range hne
  have hsep (i : ℕ) : ∃ A : Set ℕ, A ∈ p ∧ A ∉ q i := by
    by_contra! bad
    have eq : q i = p := Ultrafilter.eq_of_le fun {A} h => bad A h
    exact hn ⟨i, eq⟩
  choose U hU hq using hsep
  obtain ⟨j, hj⟩ := hpu U hU
  have hsmall : (⋃ i, {a | bucket e U j a ∈ q i}).Countable :=
    countable_iUnion fun i =>
      (bucket_bound he U j (hfree (q i) ⟨i,rfl⟩) i (hq i)).countable
  have hlarge : (Set.univ : Set Label) ⊆ ⋃ i, {a | bucket e U j a ∈ q i} := by
    intro a _
    obtain ⟨v, hv, i, rfl⟩ := mem_closure_iff.mp hcl _
      (ultrafilter_isOpen_basic (bucket e U j a)) (hj a)
    exact mem_iUnion.mpr ⟨i,hv⟩
  have : Countable Label := countable_univ_iff.mp (hsmall.mono hlarge)
  exact (not_le_of_gt aleph0_lt_continuum) (mk_label ▸ (mk_le_aleph0 (α := Label)))

end OMA.WeakPPoint

theorem OMA.solution : OMA.R_mo_512896_R1.H1 := by
  exact OMA.WeakPPoint.weakP
