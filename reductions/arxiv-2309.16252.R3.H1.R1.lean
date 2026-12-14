import OMAReductions.R_arxiv_2309_16252_R3

/-!
# A finite density criterion for Nikolov’s profinite conjecture B1

Credit: @Eloitor

The two inputs concern finite groups only. H1 is the common cover theorem
of Pagano and Shusterman (arXiv:2609.30200, Proposition 7.6). H2 follows
with c = 1 from Nikolov and Segal, On finitely generated profinite groups I,
Theorem 1.7 (Annals of Mathematics 165, 2007). Here any uniform positive
density suffices, by the disjoint translates argument in diameter.

For each finite collection of targets choose generators via a common cover.
Compactness gives simultaneous markings. On any finite block of coordinates,
each word agrees with a product of at most c(2k+1) commutators of words.
This property extends to the closed diagonal group by compactness of the
bounded products. Thus the group is abstractly perfect. This argument does
not assert that the dense subgroup of ordinary words is itself perfect.

Related work on the width criterion: LTS Wiki b5021d411272fe9db9ce.
-/

namespace OMA.R_arxiv_2309_16252_R3_H1_R1

open Function
open scoped Pointwise commutatorElement

/-- Pagano and Shusterman, Proposition 7.6. This is also the statement of
the solved step arxiv-2309.16252.R1.H1.R2.H1. -/
def H1 : Prop := ∀ d : ℕ, 2 ≤ d →
  let C := {G : FiniteGrp.{0} // commutator G = ⊤ ∧
    ∃ s : Finset G, s.card ≤ d ∧ Subgroup.closure (s : Set G) = ⊤}
  ∀ A B : C, ∃ D : C, (∃ f : D.val →* A.val, Function.Surjective f) ∧
    ∃ g : D.val →* B.val, Function.Surjective g

/-- Positive density of a bounded product of commutators. -/
def H2 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ k c : ℕ, ∀ (G : Type) [Group G] [Finite G],
    commutator G = ⊤ →
    (∃ s : Finset G, s.card ≤ d ∧ Subgroup.closure (s : Set G) = ⊤) →
    Nat.card G ≤ c * (commutatorSet G ^ k).ncard

variable {A B : Type} [Group A] [Group B] {d : ℕ}

-- Finset to tuple argument adapted from FiniteCommonCover.tuple_iff_finset by @csjune.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2309.16252.R1.H1.R2.H1.lean
lemma free_cover (h : ∃ s : Finset A, s.card ≤ d ∧ Subgroup.closure (s : Set A) = ⊤) :
    ∃ f : FreeGroup (Fin d) →* A, Surjective f := by
  classical
  obtain ⟨s, hs, hg⟩ := h
  obtain ⟨e : s ↪ Fin d⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card s ≤ Fintype.card (Fin d) by simpa using hs)
  let w := Function.extend e (fun x : s => (x : A)) (fun _ => (1 : A))
  refine ⟨FreeGroup.lift w, FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr ?_⟩
  apply top_unique
  rw [← hg]
  apply Subgroup.closure_mono
  intro x hx
  exact ⟨e ⟨x, hx⟩, e.injective.extend_apply _ _ ⟨x, hx⟩⟩

lemma finite_mark (f : FreeGroup (Fin d) →* A) (hf : Surjective f) :
    ∃ s : Finset A, s.card ≤ d ∧ Subgroup.closure (s : Set A) = ⊤ := by
  classical
  obtain ⟨w, rfl⟩ := FreeGroup.lift.surjective f
  refine ⟨Finset.univ.image w, ?_, ?_⟩
  · simpa using (Finset.card_image_le (s := Finset.univ) (f := w))
  · simpa using FreeGroup.lift_surjective_iff_closure_range_eq_top.mp hf

lemma lift_product (f : A →* B) (hf : Surjective f) (n : ℕ) :
    f '' (commutatorSet A ^ n) = commutatorSet B ^ n := by
  rw [Set.image_pow]
  congr 1
  ext b
  constructor
  · rintro ⟨_, ⟨x, y, rfl⟩, rfl⟩
    exact ⟨f x, f y, (map_commutatorElement f x y).symm⟩
  · rintro ⟨u, v, rfl⟩
    obtain ⟨x, rfl⟩ := hf u
    obtain ⟨y, rfl⟩ := hf v
    exact ⟨_, ⟨x, y, rfl⟩, map_commutatorElement f x y⟩

lemma map_product (f : A →* B) (n : ℕ) :
    f '' (commutatorSet A ^ n) ⊆ commutatorSet B ^ n := by
  rw [Set.image_pow]
  apply Set.pow_subset_pow_left
  rintro _ ⟨_, ⟨x, y, rfl⟩, rfl⟩
  exact ⟨f x, f y, (map_commutatorElement f x y).symm⟩

lemma product_mem (n : ℕ) : commutatorSet A ^ n ⊆ (commutator A : Set A) := by
  induction n with
  | zero =>
    rw [pow_zero]
    rintro _ (rfl : _ = (1 : A))
    exact Subgroup.one_mem _
  | succ n ih =>
    rw [pow_succ]
    rintro _ ⟨x, hx, _, ⟨y, z, rfl⟩, rfl⟩
    exact (commutator A).mul_mem (ih hx) (Subgroup.commutator_mem_commutator
      (Subgroup.mem_top y) (Subgroup.mem_top z))

lemma compact_products [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A]
    (n : ℕ) : IsCompact (commutatorSet A ^ n) := by
  have hc : IsCompact (commutatorSet A) := by
    have eq : commutatorSet A = Set.range (fun p : A × A => ⁅p.1, p.2⁆) := by
      ext x
      simp only [commutatorSet_def, Set.mem_ofPred_eq, Set.mem_range, Prod.exists]
    rw [eq]
    apply isCompact_range
    simp only [commutatorElement_def]
    fun_prop
  induction n with
  | zero => rw [pow_zero]; exact isCompact_singleton
  | succ n ih => rw [pow_succ]; exact ih.mul hc


/-- In a Cayley graph with symmetric generating set containing the identity,
a ball missing a vertex has a nonempty next sphere. -/
lemma next_sphere (S : Set A) (one : 1 ∈ S) (symm : ∀ a ∈ S, a⁻¹ ∈ S)
    (gen : Subgroup.closure S = ⊤) (r : ℕ) {z : A} (hz : z ∉ S ^ r) :
    ∃ a ∈ S ^ (r + 1), a ∉ S ^ r := by
  by_contra! h
  rw [pow_succ] at h
  apply hz
  have hm : z ∈ Subgroup.closure S := by rw [gen]; trivial
  exact Subgroup.closure_induction_right (p := fun x _ => x ∈ S ^ r)
    (Set.one_mem_pow one)
    (fun x _ y hy hx => h _ ⟨x, hx, y, hy, rfl⟩)
    (fun x _ y hy hx => h _ ⟨x, hx, y⁻¹, symm y hy, rfl⟩) hm

lemma inv_ball (S : Set A) (symm : ∀ a ∈ S, a⁻¹ ∈ S) (k : ℕ) :
    ∀ a ∈ S ^ k, a⁻¹ ∈ S ^ k := by
  induction k with
  | zero =>
    rw [pow_zero]
    rintro _ (rfl : _ = (1 : A))
    rw [inv_one]
    rfl
  | succ k ih =>
    intro a ha
    rw [pow_succ] at ha
    obtain ⟨x, hx, y, hy, rfl⟩ := ha
    rw [mul_inv_rev, pow_succ']
    exact ⟨y⁻¹, symm y hy, x⁻¹, ih x hx, rfl⟩

/-- If the ball of radius k has density at least 1/c, the diameter is at
most c(2k+1). Each new layer of thickness 2k+1 contains a disjoint translate
of the original ball until the whole group has been reached. -/
lemma diameter [Finite A] (S : Set A) (one : 1 ∈ S) (symm : ∀ a ∈ S, a⁻¹ ∈ S)
    (gen : Subgroup.closure S = ⊤) (k c : ℕ)
    (dense : Nat.card A ≤ c * (S ^ k).ncard) (z : A) : z ∈ S ^ (c * (2*k+1)) := by
  have grow (j : ℕ) (hz : z ∉ S ^ (j * (2*k+1))) :
      1 + j * (S ^ k).ncard ≤ (S ^ (j * (2*k+1))).ncard := by
    induction j with
    | zero => simp [show (1 : Set A) = {1} from rfl]
    | succ j ih =>
      let r := j * (2*k+1)
      have step : (j+1) * (2*k+1) = r + k + 1 + k := by
        rw [Nat.succ_mul]
        unfold r
        omega
      rw [step] at hz ⊢
      have miss : z ∉ S ^ (r+k) :=
        fun h => hz (Set.pow_subset_pow_right one (by omega) h)
      have prev := ih (fun h => miss (Set.pow_subset_pow_right one (show r ≤ r+k by omega) h))
      obtain ⟨a, ha, far⟩ := next_sphere S one symm gen (r+k) miss
      let T := (fun b => a*b) '' (S ^ k)
      have hdis : Disjoint (S ^ r) T := by
        apply Set.disjoint_left.mpr
        rintro _ hx ⟨b, hb, rfl⟩
        apply far
        rw [pow_add]
        exact ⟨a*b, hx, b⁻¹, inv_ball S symm k b hb, mul_inv_cancel_right a b⟩
      have hin : S ^ r ∪ T ⊆ S ^ (r+k+1+k) := by
        refine Set.union_subset (Set.pow_subset_pow_right one (by omega)) ?_
        rw [pow_add]
        rintro _ ⟨b, hb, rfl⟩
        exact ⟨a, ha, b, hb, rfl⟩
      have count := Set.ncard_le_ncard hin
      have size : T.ncard = (S ^ k).ncard :=
        Set.ncard_image_of_injective _ (fun _ _ h => mul_left_cancel h)
      rw [Set.ncard_union_eq hdis, size] at count
      rw [Nat.succ_mul, ← Nat.add_assoc]
      exact (Nat.add_le_add_right prev _).trans count
  by_contra hz
  have h := (grow c hz).trans (Set.ncard_le_card _)
  omega

lemma finite_width (density : H2) (hd : 2 ≤ d) :
    ∃ n : ℕ, ∀ (G : Type) [Group G] [Finite G], commutator G = ⊤ →
      (∃ s : Finset G, s.card ≤ d ∧ Subgroup.closure (s : Set G) = ⊤) →
      ∀ x : G, x ∈ commutatorSet G ^ n := by
  obtain ⟨k, c, bound⟩ := density d hd
  refine ⟨c * (2*k+1), ?_⟩
  intro G _ _ hp hg
  refine diameter _ (one_mem_commutatorSet G) ?_ ((commutator_eq_closure G).symm.trans hp)
    k c (bound G hp hg)
  rintro _ ⟨x, y, rfl⟩
  rw [commutatorElement_inv]
  exact ⟨y, x, rfl⟩

/-- In a product of finite sets, a condition determined on a finite set
of coordinates is closed. This allows different witnesses at each stage. -/
lemma compatible {I : Type} {X : I → Type} [∀ i, Finite (X i)]
    (C : Finset I → Set (∀ i, X i)) (ne : ∀ s, (C s).Nonempty)
    (mono : Antitone C)
    (locality : ∀ s x y, x ∈ C s → (∀ i ∈ s, x i = y i) → y ∈ C s) :
    ∃ x, ∀ s, x ∈ C s := by
  classical
  let : ∀ i, TopologicalSpace (X i) := fun _ => ⊥
  let : ∀ i, DiscreteTopology (X i) := fun _ => ⟨rfl⟩
  have closed (s : Finset I) : IsClosed (C s) := by
    apply isClosed_of_closure_subset
    intro x hx
    let u : ∀ i, Set (X i) := fun i => {x i}
    have ho : IsOpen ((s : Set I).pi u) :=
      isOpen_set_pi s.finite_toSet fun i _ => isOpen_discrete _
    obtain ⟨y, hy, hc⟩ := mem_closure_iff.mp hx _ ho (fun i _ => rfl)
    exact locality s y x hc hy
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    C mono.directed_ge ne (fun s => (closed s).isCompact) closed
  exact ⟨x, Set.mem_iInter.mp hx⟩

lemma product_approx {I : Type} {X : I → Type} [∀ i, TopologicalSpace (X i)]
    {K : Set (∀ i, X i)} (hK : IsClosed K) (x : ∀ i, X i)
    (h : ∀ s : Finset I, ∃ y ∈ K, ∀ i ∈ s, y i = x i) : x ∈ K := by
  apply hK.closure_eq.subset
  apply mem_closure_iff.mpr
  intro U hU hxu
  obtain ⟨s, u, hu, hsub⟩ := isOpen_pi_iff.mp hU x hxu
  obtain ⟨y, hy, he⟩ := h s
  refine ⟨y, hsub ?_, hy⟩
  intro i hi
  rw [he i hi]
  exact (hu i hi).2

/-- Choose a marking for each target. On every finite block, each word
agrees with a product of n commutators of words. The new words need not
agree between blocks. -/
lemma mark_all (pair : H1) (density : H2) (hd : 2 ≤ d) {I : Type}
    (G : I → FiniteGrp.{0})
    (ok : ∀ i, commutator (G i) = ⊤ ∧
      ∃ s : Finset (G i), s.card ≤ d ∧ Subgroup.closure (s : Set (G i)) = ⊤) :
    ∃ (n : ℕ) (x : ∀ i, FreeGroup (Fin d) →* G i), (∀ i, Surjective (x i)) ∧
      ∀ (s : Finset I) (w : FreeGroup (Fin d)), ∃ v ∈ commutatorSet (FreeGroup (Fin d)) ^ n,
        ∀ i ∈ s, x i v = x i w := by
  classical
  let F := FreeGroup (Fin d)
  let C := {T : FiniteGrp.{0} // commutator T = ⊤ ∧
    ∃ t : Finset T, t.card ≤ d ∧ Subgroup.closure (t : Set T) = ⊤}
  have joint (s : Finset I) :
      ∃ D : C, ∀ i ∈ s, ∃ p : D.val →* G i, Surjective p := by
    induction s using Finset.induction_on with
    | empty =>
      have h : commutator PUnit = ⊤ := Subsingleton.elim _ _
      exact ⟨⟨FiniteGrp.of PUnit, h, finite_mark (A := PUnit) (d := d) 1
        (fun y => ⟨1, Subsingleton.elim _ _⟩)⟩, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨D, hp⟩ := ih
      obtain ⟨E, ⟨q, hq⟩, r⟩ := pair d hd D ⟨G i, ok i⟩
      refine ⟨E, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact r
      obtain ⟨p, h⟩ := hp j h
      exact ⟨p.comp q, h.comp hq⟩
  obtain ⟨n, bound⟩ := finite_width density hd
  let good (s : Finset I) : Set (∀ i, F →* G i) :=
    {x | (∀ i ∈ s, Surjective (x i)) ∧
      ∀ w : F, ∃ v ∈ commutatorSet F ^ n, ∀ i ∈ s, x i v = x i w}
  have ne (s : Finset I) : (good s).Nonempty := by
    obtain ⟨D, hD⟩ := joint s
    choose! p hp using hD
    obtain ⟨f, hf⟩ := free_cover D.property.2
    refine ⟨fun i => (p i).comp f, fun i hi => (hp i hi).comp hf, fun w => ?_⟩
    have hw := bound D.val D.property.1 D.property.2 (f w)
    rw [← lift_product f hf] at hw
    obtain ⟨v, hv, he⟩ := hw
    exact ⟨v, hv, fun i _ => congrArg (p i) he⟩
  have mono : Antitone good := by
    intro s t h x hx
    refine ⟨fun i hi => hx.1 i (h hi), fun w => ?_⟩
    obtain ⟨v, hv, he⟩ := hx.2 w
    exact ⟨v, hv, fun i hi => he i (h hi)⟩
  have loc : ∀ s x y, x ∈ good s → (∀ i ∈ s, x i = y i) → y ∈ good s := by
    intro s x y hx eq
    refine ⟨fun i hi => eq i hi ▸ hx.1 i hi, fun w => ?_⟩
    obtain ⟨v, hv, he⟩ := hx.2 w
    exact ⟨v, hv, fun i hi => by rw [← eq i hi]; exact he i hi⟩
  let : ∀ i, Finite (F →* G i) := fun i =>
    Finite.of_equiv (Fin d → G i) FreeGroup.lift
  obtain ⟨x, hx⟩ := compatible good ne mono loc
  exact ⟨n, x, fun i => (hx {i}).1 i (by simp), fun s => (hx s).2⟩

/-- Close the diagonal image in the product. Compactness of the bounded
commutator products upgrades agreement on finite blocks to equality. -/
lemma close_marking {I : Type} {G : I → Type} [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (n : ℕ) (x : ∀ i, FreeGroup (Fin d) →* G i) (onto : ∀ i, Surjective (x i))
    (approx : ∀ (s : Finset I) (w : FreeGroup (Fin d)),
      ∃ v ∈ commutatorSet (FreeGroup (Fin d)) ^ n, ∀ i ∈ s, x i v = x i w) :
    ∃ P : ProfiniteGrp.{0},
      (∃ t : Finset P, t.card ≤ d ∧ Dense (Subgroup.closure (t : Set P) : Set P)) ∧
      (∀ a : P, a ∈ commutatorSet P ^ n) ∧
      ∀ i, ∃ f : P →* G i, @Continuous P (G i) _ ⊥ f ∧ Surjective f := by
  classical
  let : ∀ i, TopologicalSpace (G i) := fun _ => ⊥
  let : ∀ i, DiscreteTopology (G i) := fun _ => ⟨rfl⟩
  let f := MonoidHom.pi x
  let P := f.range.topologicalClosure
  let : CompactSpace P := isCompact_iff_compactSpace.mp
    f.range.isClosed_topologicalClosure.isCompact
  let g : FreeGroup (Fin d) →* P :=
    f.codRestrict P fun w => f.range.le_topologicalClosure (show f w ∈ f.range from ⟨w, rfl⟩)
  refine ⟨ProfiniteGrp.of P, ?_, ?_, ?_⟩
  · let t := fun i : Fin d => g (FreeGroup.of i)
    refine ⟨Finset.univ.image t, ?_, ?_⟩
    · simpa using (Finset.card_image_le (s := Finset.univ) (f := t))
    change Dense (Subgroup.closure (↑(Finset.univ.image t) : Set P) : Set P)
    have ht : Subgroup.closure (↑(Finset.univ.image t) : Set P) = g.range := by
      have he : FreeGroup.lift t = g := FreeGroup.ext_hom _ _ (fun i => FreeGroup.lift_apply_of)
      simpa [he] using (FreeGroup.range_lift_eq_closure (f := t)).symm
    rw [ht]
    intro a
    apply closure_subtype.mpr
    apply closure_mono _ (show a.val ∈ closure (f.range : Set (∀ i, G i)) from a.property)
    rintro _ ⟨w, rfl⟩
    exact ⟨g w, ⟨w, rfl⟩, rfl⟩
  · change ∀ a : P, a ∈ commutatorSet P ^ n
    let K := P.subtype '' (commutatorSet P ^ n)
    have hK : IsClosed K := ((compact_products n).image
      (show Continuous P.subtype from continuous_subtype_val)).isClosed
    have h : (f.range : Set (∀ i, G i)) ⊆ K := by
      rintro _ ⟨w, rfl⟩
      apply product_approx hK
      intro s
      obtain ⟨v, hv, he⟩ := approx s w
      exact ⟨f v, ⟨g v, map_product g n ⟨v, hv, rfl⟩, rfl⟩, he⟩
    intro a
    obtain ⟨b, hb, he⟩ := closure_minimal h hK a.property
    exact (show b = a from Subtype.ext he) ▸ hb
  · intro i
    refine ⟨(Pi.evalMonoidHom G i).comp P.subtype, ?_, ?_⟩
    · exact (continuous_apply i).comp continuous_subtype_val
    · intro y
      obtain ⟨w, hw⟩ := onto i y
      exact ⟨g w, hw⟩

/-- Use only a small index type, even though the statement quantifies over
all finite groups in Type. Any eligible target is isomorphic to such a quotient. -/
theorem main : H1 → H2 → OMA.R_arxiv_2309_16252_R3.H1 := by
  intro pair density d hd
  let F := FreeGroup (Fin d)
  let I := {N : FiniteIndexNormalSubgroup F // commutator (F ⧸ N.toSubgroup) = ⊤}
  let G (i : I) := FiniteGrp.of (F ⧸ i.val.toSubgroup)
  have ok (i : I) : commutator (G i) = ⊤ ∧
      ∃ s : Finset (G i), s.card ≤ d ∧ Subgroup.closure (s : Set (G i)) = ⊤ :=
    ⟨i.property, finite_mark _ (QuotientGroup.mk'_surjective i.val.toSubgroup)⟩
  obtain ⟨n, x, onto, approx⟩ := mark_all pair density hd G ok
  obtain ⟨P, ⟨t, _, dense⟩, bounded, proj⟩ :=
    close_marking (G := fun i => ↥(G i)) n x onto approx
  refine ⟨P, ⟨t, dense⟩, top_unique (fun a _ => product_mem n (bounded a)), ?_⟩
  intro H _ _ hp hg
  obtain ⟨f, hf⟩ := free_cover hg
  let e := QuotientGroup.quotientKerEquivOfSurjective f hf
  have perf : commutator (F ⧸ f.ker) = ⊤ := by
    have h := map_commutator_eq H e.symm.toMonoidHom
    rw [hp, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top.mpr e.symm.surjective] at h
    exact h.symm
  let i : I := ⟨FiniteIndexNormalSubgroup.ofSubgroup f.ker, perf⟩
  obtain ⟨p, hc, hsurj⟩ := proj i
  refine ⟨e.toMonoidHom.comp p, ?_, e.surjective.comp hsurj⟩
  let : TopologicalSpace (FreeGroup (Fin d) ⧸ f.ker) := ⊥
  let : DiscreteTopology (FreeGroup (Fin d) ⧸ f.ker) := ⟨rfl⟩
  let : TopologicalSpace H := ⊥
  exact (show Continuous e from continuous_of_discreteTopology).comp hc

end OMA.R_arxiv_2309_16252_R3_H1_R1
