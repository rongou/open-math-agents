import OMAStatements.S_mo_369344

/-!
MathOverflow 369344. Free abelian groups on CW complexes and Serre fibrations.
Source: https://mathoverflow.net/questions/369344 (qqqqqqw).
The source had no posted answers or comments when checked.

We work with the stated word topology throughout. A compact family of cycles is
covered by finitely many coefficient lists with letters in a finite union of closed
cells. The key compactness argument is noEscape: a sequence escaping locally on
each word space would have closed tails with empty intersection. This also gives
continuity of addition on compact parameter spaces without a global assumption
on the product topology.

For the local section we keep the coefficient lists, including possible redundant
letters. A pattern assigns a cell to each letter and a rank to each of its scalar
coordinates. A simplex parametrizes the sorted scalar values by normalized gaps
between consecutive values, with endpoints -1 and 1. Its closed word chart lifts
tautologically. We use cost D^2 + n, where D is the sum of cell dimensions with
multiplicities and n is the number of intermediate ranks, at most D.

On a face, a coordinate reaching the cube boundary lowers D. Otherwise the loss
of a distinct scalar value lowers n. The lemma retile handles both cases even for
arbitrary continuous attaching maps. Choose patterns of least cost for nonzero
cycles. Reassigning scalar values simultaneously on all open cells preserves
quotient equality because a subcomplex contains the closed cell of each of its
points. A value absent from another presentation of the same cycle could be
sent to -1 while fixing the other presentation, contradicting minimality.
Thus overlapping selected interiors have the same scalar values at the overlap,
which yields injective parametrizations and equality of the two strata.

The simplex boundary retracts from a neighborhood by subtracting the minimum
gap and renormalizing. In attachLift the old lift on the boundary corrects the
tautological lift by a kernel element, extended using this retraction. The chart
is closed, so the corrected lift descends. Finite induction gives a section near
zero on each compact family. Finally liftCompact subdivides time uniformly and
adds lifts of successive increments to the prescribed initial lift.
-/
open Topology Set
namespace OMA.S_mo_369344

section
variable {E B : Type*} [AddCommGroup E] [AddCommGroup B]
  [TopologicalSpace E] [TopologicalSpace B]

/-- A local section is needed only on the compact family of increments. -/
private theorem liftCompact {D : Type*} [TopologicalSpace D] [CompactSpace D]
    (p : E →+ B)
    (add : ∀ g h : D × unitInterval → E, Continuous g → Continuous h → Continuous (fun z => g z + h z))
    (sub : ∀ g h : (unitInterval × unitInterval) × D → B, Continuous g → Continuous h →
      Continuous (fun z => g z - h z))
    (sec : ∀ K : Set B, IsCompact K → 0 ∈ K →
      ∃ (U : Set B) (s : B → E), IsOpen U ∧ 0 ∈ U ∧ s 0 = 0 ∧
        ContinuousOn s (U ∩ K) ∧ ∀ y ∈ U ∩ K, p (s y) = y)
    (f : C(D,E)) (H : C(D × unitInterval,B)) (h : ∀ x, p (f x) = H (x, 0)) :
    ∃ L : C(D × unitInterval,E), (∀ x, L (x, 0) = f x) ∧ (∀ z, p (L z) = H z) := by
  let d : (unitInterval × unitInterval) × D → B := fun z => H (z.2, z.1.2) - H (z.2, z.1.1)
  have hd : Continuous d := sub _ _ (by fun_prop) (by fun_prop)
  obtain ⟨U,s,ho,hz,hs,hc,hp⟩ := sec (insert 0 (range d))
    ((isCompact_range hd).insert 0) (mem_insert _ _)
  have cover (t : unitInterval) : ∃ V : Set unitInterval, IsOpen V ∧ t ∈ V ∧
      ∀ a ∈ V, ∀ b ∈ V, ∀ x, d ((a,b),x) ∈ U := by
    obtain ⟨W,_,hw,_,ht,hx,hwx⟩ := generalized_tube_lemma
      (isCompact_singleton (x := (t,t))) (isCompact_univ (X := D)) (ho.preimage hd)
      (by rintro ⟨q,x⟩ ⟨hq,_⟩; change q ∈ ({(t,t)} : Set (unitInterval × unitInterval)) at hq
          obtain rfl : q = (t,t) := hq
          simpa [d] using hz)
    obtain ⟨V,T,hv,ht',ha,hb,hh⟩ := generalized_tube_lemma
      (isCompact_singleton (x := t)) (isCompact_singleton (x := t)) hw
      (by simpa using ht)
    exact ⟨V ∩ T,hv.inter ht',⟨ha (mem_singleton _),hb (mem_singleton _)⟩,
      fun _ h₁ _ h₂ x => hwx ⟨hh ⟨h₁.1,h₂.2⟩,hx (mem_univ x)⟩⟩
  choose V hv hm hall using cover
  obtain ⟨t,ht,mono,⟨N,hN⟩,hV⟩ := exists_monotone_Icc_subset_open_cover_unitInterval hv
    (fun x _ => mem_iUnion.mpr ⟨x,hm x⟩)
  have step (n : ℕ) : ∃ L : D × unitInterval → E, Continuous L ∧ (∀ x, L (x,0) = f x) ∧
      ∀ z, p (L z) = H (z.1,min z.2 (t n)) := by
    induction n with
    | zero =>
      refine ⟨fun z => f z.1, f.continuous.comp continuous_fst,fun _ => rfl,fun z => ?_⟩
      rw [ht, min_eq_right (show (0 : unitInterval) ≤ z.2 from z.2.property.1),h]
    | succ n ih =>
      obtain ⟨L,hL,h0,hq⟩ := ih
      obtain ⟨i,hi⟩ := hV n
      let k : D × unitInterval → (unitInterval × unitInterval) × D := fun z => ((min z.2 (t n),min z.2 (t (n+1))),z.1)
      have hk : Continuous k := by unfold k; fun_prop
      have mk : MapsTo (d ∘ k) univ (U ∩ insert 0 (range d)) := by
        intro z _
        refine ⟨?_,mem_insert_of_mem _ (mem_range_self (k z))⟩
        change H (z.1,min z.2 (t (n+1))) - H (z.1,min z.2 (t n)) ∈ U
        rcases le_total z.2 (t n) with he | he
        · rw [min_eq_left he,min_eq_left (he.trans (mono (Nat.le_succ n))),sub_self]
          exact hz
        · rw [min_eq_right he]
          exact hall i _ (hi (left_mem_Icc.mpr (mono (Nat.le_succ n)))) _
            (hi ⟨le_min he (mono (Nat.le_succ n)),min_le_right _ _⟩) z.1
      refine ⟨fun z => L z + s (d (k z)),add _ _ hL
        (continuousOn_univ.mp (hc.comp (hd.comp hk).continuousOn mk)),?_,?_⟩
      · intro x
        simp [h0,d,k,hs]
      · intro z
        rw [map_add,hq,hp (d (k z)) (mk (mem_univ z))]
        simp [d,k]
  obtain ⟨L,hL,h0,hq⟩ := step N
  refine ⟨⟨L,hL⟩,h0,fun z => ?_⟩
  change p (L z) = _
  rw [hq,hN N le_rfl,min_eq_left (show z.2 ≤ (1 : unitInterval) from z.2.property.2)]

end

open Filter FreeAbelianGroup
variable {X : Type*} [TopologicalSpace X] [T2Space X]

private theorem specializePoints {A J : Type*} [TopologicalSpace A] [Finite J]
    {Y : Set X} (hy : IsClosed Y) (x : J → A → X) (hx : ∀ i, Continuous (x i)) (a : A) :
    ∀ᶠ b in 𝓝 a, ∃ r : X → X, MapsTo r Y Y ∧ ∀ i, r (x i b) = x i a := by
  classical
  have sep : ∀ᶠ b in 𝓝 a, ∀ i j, x i b = x j b → x i a = x j a := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : x i a = x j a
    · exact Eventually.of_forall fun _ _ => h
    · exact ((isClosed_eq (hx i) (hx j)).isOpen_compl.eventually_mem h).mono
        fun _ hn he => (hn he).elim
  have hit : ∀ᶠ b in 𝓝 a, ∀ i, x i b ∈ Y → x i a ∈ Y := by
    refine eventually_all.mpr fun i => ?_
    by_cases h : x i a ∈ Y
    · exact Eventually.of_forall fun _ _ => h
    · exact ((hy.preimage (hx i)).isOpen_compl.eventually_mem h).mono
        fun _ hn he => (hn he).elim
  filter_upwards [sep, hit] with b hs ht
  let r : X → X := fun z => if h : ∃ i, x i b = z then x h.choose a else z
  refine ⟨r,?_,fun i => ?_⟩
  · intro z hz
    unfold r
    split
    next h => exact ht _ (h.choose_spec.symm ▸ hz)
    next => exact hz
  · unfold r
    rw [dif_pos (show ∃ j, x j b = x i b from ⟨i,rfl⟩)]
    exact hs _ _ (Exists.choose_spec (show ∃ j, x j b = x i b from ⟨i,rfl⟩))

private def Stable (Y : Set X) (N : AddSubgroup (FreeAbelianGroup X)) : Prop :=
  ∀ r : X → X, MapsTo r Y Y → N ≤ N.comap (FreeAbelianGroup.lift (of ∘ r))

omit [TopologicalSpace X] [T2Space X] in
private theorem stableGenerated (Y : Set X) : Stable Y (generatedBy Y) := by
  intro r hr
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨x,hx,rfl⟩
  change FreeAbelianGroup.lift (of ∘ r) (of x) ∈ generatedBy Y
  rw [lift_apply_of]
  exact AddSubgroup.subset_closure ⟨r x,hr hx,rfl⟩

private theorem closedRelation {Y : Set X} (hy : IsClosed Y)
    {N : AddSubgroup (FreeAbelianGroup X)} (hn : Stable Y N)
    {A : Type*} [TopologicalSpace A] {n m : ℕ}
    (x : A → Fin n → X) (y : A → Fin m → X)
    (k : A → Fin n → ℤ) (l : A → Fin m → ℤ)
    (hx : Continuous x) (hy' : Continuous y) (hk : Continuous k) (hl : Continuous l) :
    IsClosed {a | evalWord ⟨n,x a,k a⟩ - evalWord ⟨m,y a,l a⟩ ∈ N} := by
  rw [isClosed_iff_frequently]
  intro a ha
  let w : Fin n ⊕ Fin m → A → X := Sum.elim (fun i z => x z i) (fun i z => y z i)
  have hw : ∀ i, Continuous (w i) := by
    rintro (i|i)
    · exact (continuous_apply i).comp hx
    · exact (continuous_apply i).comp hy'
  have ek : ∀ᶠ b in 𝓝 a, k b = k a := (hk.continuousAt (x := a)).eventually ((isOpen_discrete ({k a} : Set _)).eventually_mem (mem_singleton _))
  have el : ∀ᶠ b in 𝓝 a, l b = l a := (hl.continuousAt (x := a)).eventually ((isOpen_discrete ({l a} : Set _)).eventually_mem (mem_singleton _))
  obtain ⟨b,hb,⟨r,hr,he⟩,hk',hl'⟩ :=
    (ha.and_eventually ((specializePoints hy w hw a).and (ek.and el))).exists
  have h := hn r hr hb
  change FreeAbelianGroup.lift (of ∘ r) (evalWord ⟨n,x b,k b⟩ - evalWord ⟨m,y b,l b⟩) ∈ N at h
  have ex (i : Fin n) : r (x b i) = x a i := he (.inl i)
  have ey (i : Fin m) : r (y b i) = y a i := he (.inr i)
  simpa only [mem_ofPred_eq,evalWord,map_sub,map_sum,map_zsmul,lift_apply_of,
    Function.comp_apply,ex,ey,hk',hl'] using h

private abbrev Words (X : Type*) := Σ n : ℕ, (Fin n → X) × (Fin n → ℤ)

omit [TopologicalSpace X] [T2Space X] in
private theorem wordSurj : Function.Surjective (evalWord (X := X)) := by
  intro z
  induction z using FreeAbelianGroup.induction_on with
  | zero =>
    exact ⟨⟨0,Fin.elim0,Fin.elim0⟩,by simp [evalWord]⟩
  | of x => exact ⟨⟨1,fun _ => x,fun _ => 1⟩,by simp [evalWord]⟩
  | neg x _ => exact ⟨⟨1,fun _ => x,fun _ => -1⟩,by simp [evalWord]⟩
  | add x y hx hy =>
    obtain ⟨⟨n,u,k⟩,rfl⟩ := hx
    obtain ⟨⟨m,v,l⟩,rfl⟩ := hy
    exact ⟨⟨n+m,Fin.append u v,Fin.append k l⟩,by
      simp [evalWord, Fin.sum_univ_add, Fin.append_left, Fin.append_right]⟩

section
variable {B : Type*} [AddCommGroup B] [TopologicalSpace B]
    (p : FreeAbelianGroup X →+ B)

private theorem closedChart {Y : Set X} (hy : IsClosed Y) (hn : Stable Y p.ker)
    (hq : IsQuotientMap (p ∘ evalWord (X := X)))
    {D : Type*} [TopologicalSpace D] [CompactSpace D] {m : ℕ}
    (y : D → Fin m → X) (l : D → Fin m → ℤ) (hy' : Continuous y) (hl : Continuous l) :
    IsClosedMap (fun d => p (evalWord ⟨m,y d,l d⟩)) := by
  intro s hs
  rw [hq.isCoinducing.eq_coinduced,isClosed_coinduced,isClosed_sigma_iff]
  intro n
  let R : Set (((Fin n → X) × (Fin n → ℤ)) × D) := {z | evalWord ⟨n,z.1⟩ - evalWord ⟨m,y z.2,l z.2⟩ ∈ p.ker}
  have hr : IsClosed R := closedRelation hy hn (fun z : ((Fin n → X) × (Fin n → ℤ)) × D => z.1.1)
    (y ∘ Prod.snd) (fun z => z.1.2) (l ∘ Prod.snd) (by fun_prop)
    (hy'.comp continuous_snd) (by fun_prop) (hl.comp continuous_snd)
  convert isClosedMap_fst_of_compactSpace _ (hr.inter (hs.preimage continuous_snd)) using 1
  ext a
  constructor
  · rintro ⟨d,hd,he⟩
    refine ⟨(a,d),⟨?_,hd⟩,rfl⟩
    exact AddMonoidHom.mem_ker.mpr (by rw [map_sub]; exact sub_eq_zero.mpr he.symm)
  · rintro ⟨⟨b,d⟩,⟨h,hd⟩,rfl⟩
    refine ⟨d,hd,?_⟩
    change evalWord ⟨n,b⟩ - evalWord ⟨m,y d,l d⟩ ∈ p.ker at h
    rw [AddMonoidHom.mem_ker,map_sub,sub_eq_zero] at h
    exact h.symm

private theorem wordT1 {Y : Set X} (hy : IsClosed Y) (hn : Stable Y p.ker)
    (hq : IsQuotientMap (p ∘ evalWord (X := X))) : T1Space B := by
  constructor
  intro b
  obtain ⟨⟨m,y,l⟩,rfl⟩ := hq.surjective b
  have hc := closedChart p hy hn hq (fun _ : Unit => y) (fun _ => l)
    continuous_const continuous_const univ isClosed_univ
  simpa [Function.comp] using hc

end

/-- A sequence in a compact set cannot escape locally on every word space. -/
private theorem noEscape {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [T1Space B] {q : A → B} (hq : IsQuotientMap q) {K : Set B} (hk : IsCompact K)
    (u : ℕ → B) (hu : ∀ i, u i ∈ K)
    (he : ∀ a, ∃ n : ℕ, ∀ᶠ b in 𝓝 a, ∀ i ≥ n, q b ≠ u i) : False := by
  let T : ℕ → Set B := fun n => u '' Ici n
  have ht (n) : IsClosed (T n) := by
    rw [hq.isCoinducing.eq_coinduced,isClosed_coinduced,isClosed_iff_frequently]
    intro a ha
    obtain ⟨m,hm⟩ := he a
    have hc : IsClosed (q ⁻¹' (u '' Ico n m)) :=
      ((Set.finite_Ico n m).image u).isClosed.preimage hq.continuous
    have hmem := (isClosed_iff_frequently.mp hc) a (by
      apply (ha.and_eventually hm).mono
      rintro b ⟨⟨i,hi,hb⟩,h⟩
      exact ⟨i,⟨hi,lt_of_not_ge fun hge => h i hge hb.symm⟩,hb⟩)
    exact image_mono Ico_subset_Ici_self hmem
  have hu' : K ⊆ ⋃ n, (T n)ᶜ := by
    intro y _
    obtain ⟨a,rfl⟩ := hq.surjective y
    obtain ⟨n,hn⟩ := he a
    refine mem_iUnion.mpr ⟨n,?_⟩
    rintro ⟨i,hi,hi'⟩
    exact hn.self_of_nhds i hi hi'.symm
  obtain ⟨n,hn⟩ := hk.elim_directed_cover _ (fun n => (ht n).isOpen_compl) hu'
    (fun i j => ⟨max i j,compl_subset_compl.mpr (image_mono (Ici_subset_Ici.mpr (le_max_left _ _))),
      compl_subset_compl.mpr (image_mono (Ici_subset_Ici.mpr (le_max_right _ _)))⟩)
  exact hn (hu n) ⟨n,mem_Ici.mpr le_rfl,rfl⟩

section
variable [CWComplex (univ : Set X)]
private abbrev Cell (X : Type*) [TopologicalSpace X] [CWComplex (univ : Set X)] :=
  Σ n, RelCWComplex.cell (univ : Set X) n

omit [T2Space X] in
private theorem finiteHits (c : ℕ ↪ Cell X) (x : ℕ → X)
    (hx : ∀ i, x i ∈ RelCWComplex.openCell (c i).1 (c i).2)
    (n : ℕ) (j : RelCWComplex.cell (univ : Set X) n) :
    (x ⁻¹' RelCWComplex.closedCell n j).Finite := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨F,hF⟩ := RelCWComplex.mapsTo n j
    have base : (x ⁻¹' RelCWComplex.openCell n j).Finite := by
      apply Set.Subsingleton.finite
      have eq (i) (hi : x i ∈ RelCWComplex.openCell n j) : c i = ⟨n,j⟩ := by
        by_contra h
        exact Set.disjoint_left.mp (RelCWComplex.pairwiseDisjoint
          (mem_univ (c i)) (mem_univ (⟨n,j⟩ : Cell X)) h) (hx i) hi
      exact fun a ha b hb => c.injective ((eq a ha).trans (eq b hb).symm)
    have rest : (⋃ m ∈ Iio n, ⋃ k ∈ F m, x ⁻¹' RelCWComplex.closedCell m k).Finite :=
      (Set.finite_Iio n).biUnion fun m hm => (F m).finite_toSet.biUnion fun k _ => ih m hm k
    apply (base.union rest).subset
    rintro i ⟨v,hv,he⟩
    rcases (Metric.mem_closedBall.mp hv).eq_or_lt with hv' | hv'
    · right
      have h := hF (Metric.mem_sphere.mpr hv')
      rw [he] at h
      rcases h with h | h
      · exact False.elim h
      obtain ⟨m,hm⟩ := mem_iUnion.mp h
      obtain ⟨hm,hk⟩ := mem_iUnion.mp hm
      obtain ⟨k,hk⟩ := mem_iUnion.mp hk
      obtain ⟨hk,hi⟩ := mem_iUnion.mp hk
      exact mem_iUnion₂.mpr ⟨m,hm,mem_iUnion₂.mpr ⟨k,hk,hi⟩⟩
    · exact Or.inl ⟨v,Metric.mem_ball.mpr hv',he⟩

private theorem tailClosed (c : ℕ ↪ Cell X) (x : ℕ → X)
    (hx : ∀ i, x i ∈ RelCWComplex.openCell (c i).1 (c i).2) (m : ℕ) :
    IsClosed (x '' Ici m) := by
  apply RelCWComplex.closed' (C := (univ : Set X)) _ (subset_univ _)
  refine ⟨fun n j => ?_, by simp⟩
  apply Set.Finite.isClosed
  apply ((finiteHits c x hx n j).image x).subset
  rintro _ ⟨⟨i,_,rfl⟩,hi⟩
  exact ⟨i,hi,rfl⟩
end

private abbrev Shape := Σ n : ℕ, Fin n → ℤ

omit [T2Space X] in
private theorem finiteShapes {B : Type*} [TopologicalSpace B] [T1Space B]
    {q : Words X → B} (hq : IsQuotientMap q) {K : Set B} (hk : IsCompact K) :
    ∃ S : Set Shape, S.Finite ∧ ∀ b ∈ K, ∃ s ∈ S, ∃ y, q ⟨s.1,y,s.2⟩ = b := by
  obtain ⟨e,he⟩ := Countable.exists_injective_nat Shape
  by_contra! bad
  have h (n : ℕ) := bad (e ⁻¹' Iic n) ((Set.finite_Iic n).preimage he.injOn)
  choose u hu he' using h
  apply noEscape hq hk u hu
  rintro ⟨m,y,l⟩
  refine ⟨e ⟨m,l⟩,?_⟩
  rw [← isOpenMap_sigmaMk.map_nhds_eq continuous_sigmaMk.continuousAt, eventually_map]
  have hl : ∀ᶠ b in 𝓝 (y,l), b.2 = l :=
    continuous_snd.continuousAt.eventually ((isOpen_discrete {l}).eventually_mem (mem_singleton _))
  filter_upwards [hl] with b hb i hi
  rcases b with ⟨z,r⟩
  change r = l at hb
  subst r
  exact he' i ⟨m,l⟩ hi z

private def Needed {B : Type*} (q : Words X → B) (b : B) (x : X) : Prop :=
  ∀ w, q w = b → x ∈ range w.2.1

private theorem compactSupport [CWComplex (univ : Set X)]
    {B : Type*} [TopologicalSpace B] [T1Space B]
    {q : Words X → B} (hq : IsQuotientMap q) {K : Set B} (hk : IsCompact K) :
    ∃ C : Set X, IsCompact C ∧ ∀ b ∈ K, ∀ x, Needed q b x → x ∈ C := by
  let S := {j : Cell X | ∃ x ∈ RelCWComplex.openCell j.1 j.2, ∃ b ∈ K, Needed q b x}
  have hf : S.Finite := by
    by_contra hinf
    let e := Set.Infinite.natEmbedding S hinf
    let c : ℕ ↪ Cell X := e.trans (Function.Embedding.subtype _)
    have h (i : ℕ) : ∃ x ∈ RelCWComplex.openCell (c i).1 (c i).2, ∃ b ∈ K, Needed q b x :=
      (e i).property
    choose x hx u hu hneed using h
    apply noEscape hq hk u hu
    rintro ⟨m,y,l⟩
    have hfin (j : Fin m) : {i | x i = y j}.Finite := by
      obtain ⟨n,hn⟩ := mem_iUnion.mp
        (show y j ∈ ⋃ n, ⋃ k : RelCWComplex.cell (univ : Set X) n,
          RelCWComplex.openCell n k by rw [CWComplex.iUnion_openCell_eq_complex]; trivial)
      obtain ⟨k,hk⟩ := mem_iUnion.mp hn
      apply (finiteHits c x hx n k).subset
      intro i hi
      exact CWComplex.openCell_subset_closedCell n k ((show x i = y j from hi).symm ▸ hk)
    obtain ⟨N,hN⟩ := (Set.finite_iUnion hfin).bddAbove
    refine ⟨N+1,?_⟩
    rw [← isOpenMap_sigmaMk.map_nhds_eq continuous_sigmaMk.continuousAt, eventually_map]
    have avoid : ∀ᶠ z in 𝓝 (y,l), ∀ j, z.1 j ∉ x '' Ici (N+1) := by
      refine eventually_all.mpr fun j => ?_
      refine (((continuous_apply j).comp continuous_fst).continuousAt (x := (y,l))).eventually (p := fun v => v ∉ x '' Ici (N+1)) ?_
      apply (tailClosed c x hx (N+1)).isOpen_compl.eventually_mem
      rintro ⟨i,hi,he⟩
      exact (Nat.not_succ_le_self N) (le_trans hi (hN (mem_iUnion.mpr ⟨j,he⟩)))
    filter_upwards [avoid] with z hz i hi he
    obtain ⟨j,hj⟩ := hneed i ⟨m,z⟩ he
    exact hz j ⟨i,hi,hj.symm⟩
  refine ⟨⋃ j ∈ S, RelCWComplex.closedCell j.1 j.2,
    hf.isCompact_biUnion (fun _ _ => CWComplex.isCompact_closedCell),?_⟩
  intro b hb x hx
  obtain ⟨n,hn⟩ := mem_iUnion.mp
    (show x ∈ ⋃ n, ⋃ k : RelCWComplex.cell (univ : Set X) n,
      RelCWComplex.openCell n k by rw [CWComplex.iUnion_openCell_eq_complex]; trivial)
  obtain ⟨k,hk⟩ := mem_iUnion.mp hn
  exact mem_iUnion₂.mpr ⟨⟨n,k⟩,⟨x,hk,b,hb,hx⟩,CWComplex.openCell_subset_closedCell n k hk⟩

omit [TopologicalSpace X] [T2Space X] in
private theorem restrictPoints {B : Type*} [AddCommGroup B]
    {p : FreeAbelianGroup X →+ B} {Y : Set X} (hn : Stable Y p.ker)
    {b : B} {C : Set X} (hc : ∀ x, Needed (p ∘ evalWord) b x → x ∈ C)
    (a : X) (ha : a ∈ C) (hay : ∀ x ∈ Y, a ∈ Y)
    {n : ℕ} (k : Fin n → ℤ)
    (s : Set X) (hs : s.Finite) (y : Fin n → X)
    (hy : ∀ i, y i ∈ C ∪ s) (he : p (evalWord ⟨n,y,k⟩) = b) :
    ∃ z : Fin n → X, (∀ i, z i ∈ C) ∧ p (evalWord ⟨n,z,k⟩) = b := by
  classical
  induction s,hs using Set.Finite.induction_on generalizing y with
  | empty => exact ⟨y,by simpa using hy,he⟩
  | @insert x s _ _ ih =>
    by_cases h : x ∈ C
    · apply ih y _ he
      intro i
      rcases hy i with hi | hi | hi
      · exact Or.inl hi
      · exact Or.inl ((show y i = x from hi).symm ▸ h)
      · exact Or.inr hi
    have h' : ¬ Needed (p ∘ evalWord) b x := fun hx => h (hc x hx)
    unfold Needed at h'
    push Not at h'
    obtain ⟨⟨m,z,l⟩,hz,hz'⟩ := h'
    let r : X → X := fun t => if t = x then a else t
    have hr : MapsTo r Y Y := by
      intro t ht
      by_cases e : t = x
      · simpa [r,e] using hay t ht
      · simpa [r,e] using ht
    have fix (i : Fin m) : r (z i) = z i :=
      if_neg (fun e => hz' ⟨i,e⟩)
    apply ih (r ∘ y)
    · intro i
      by_cases e : y i = x
      · simpa [r,e] using (show a ∈ C ∪ s from Or.inl ha)
      · simpa [r,e] using hy i
    · change p (evalWord ⟨m,z,l⟩) = b at hz
      have H : evalWord ⟨n,y,k⟩ - evalWord ⟨m,z,l⟩ ∈ p.ker := by
        rw [AddMonoidHom.mem_ker,map_sub,he,hz,sub_self]
      have H' := hn r hr H
      change p (FreeAbelianGroup.lift (of ∘ r) (_ - _)) = 0 at H'
      rw [map_sub,map_sub,sub_eq_zero] at H'
      rw [← hz]
      simpa only [evalWord,map_sum,map_zsmul,lift_apply_of,Function.comp_apply,fix] using H'

private theorem compactWords [CWComplex (univ : Set X)]
    {B : Type*} [AddCommGroup B] [TopologicalSpace B]
    {p : FreeAbelianGroup X →+ B} {Y : Set X} (hy : IsClosed Y) (hn : Stable Y p.ker)
    (hq : IsQuotientMap (p ∘ evalWord (X := X))) {K : Set B} (hk : IsCompact K) :
    ∃ (C : Set X) (S : Set Shape), IsCompact C ∧ S.Finite ∧
      ∀ b ∈ K, ∃ s ∈ S, ∃ z : Fin s.1 → X, (∀ i, z i ∈ C) ∧ p (evalWord ⟨s.1,z,s.2⟩) = b := by
  let := wordT1 p hy hn hq
  obtain ⟨S,hS,hs⟩ := finiteShapes hq hk
  obtain ⟨C,hC,hc⟩ := compactSupport hq hk
  rcases isEmpty_or_nonempty X with hem | hne
  · refine ⟨C,S,hC,hS,?_⟩
    intro b hb
    obtain ⟨s,h,y,he⟩ := hs b hb
    exact ⟨s,h,y,fun i => isEmptyElim (y i),he⟩
  obtain ⟨a,ha⟩ : ∃ a : X, ∀ x ∈ Y, a ∈ Y := by
    by_cases h : Y.Nonempty
    · exact ⟨h.choose,fun _ _ => h.choose_spec⟩
    · exact ⟨hne.some,fun x hx => (h ⟨x,hx⟩).elim⟩
  refine ⟨insert a C,S,hC.insert a,hS,?_⟩
  intro b hb
  obtain ⟨s,h,y,he⟩ := hs b hb
  exact ⟨s,h,restrictPoints hn (fun x hx => mem_insert_of_mem _ (hc b hb x hx))
    a (mem_insert _ _) ha s.2 (range y) (finite_range _) y (fun i => Or.inr (mem_range_self i)) he⟩

section
variable {B : Type*} [AddCommGroup B] [TopologicalSpace B]
    {p : FreeAbelianGroup X →+ B}

private abbrev Chart (C : Set X) (s : Shape) := Fin s.1 → C

private def chartWord (C : Set X) (s : Shape) (z : Chart C s) : Words X :=
  ⟨s.1,fun i => z i,s.2⟩

omit [T2Space X] in
private theorem contChart (C : Set X) (s : Shape) : Continuous (chartWord C s) :=
  continuous_sigmaMk.comp ((continuous_pi fun i => continuous_subtype_val.comp
    (continuous_apply i)).prodMk continuous_const)

private theorem properChart {Y : Set X} (hy : IsClosed Y) (hn : Stable Y p.ker)
    (hq : IsQuotientMap (p ∘ evalWord (X := X)))
    (C : Set X) [CompactSpace C] (s : Shape) :
    IsProperMap ((p ∘ evalWord) ∘ chartWord C s) := by
  let := wordT1 p hy hn hq
  have hc := hq.continuous.comp (contChart C s)
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨hc,?_,
    fun _ => (isClosed_singleton.preimage hc).isCompact⟩
  exact closedChart p hy hn hq (fun z : Chart C s => fun i => (z i : X)) (fun _ => s.2)
    (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)) continuous_const

private theorem compactAdd [CWComplex (univ : Set X)]
    {Y : Set X} (hy : IsClosed Y) (hn : Stable Y p.ker)
    (hq : IsQuotientMap (p ∘ evalWord (X := X)))
    {D : Type*} [TopologicalSpace D] [CompactSpace D]
    (g h : D → B) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun z => g z + h z) := by
  obtain ⟨C,S,hC,hS,hs⟩ := compactWords hy hn hq
    ((isCompact_range hg).union (isCompact_range hh))
  let := isCompact_iff_compactSpace.mp hC
  let q := p ∘ evalWord (X := X)
  let f (s : Shape) := q ∘ chartWord C s
  have hrep (b) (hb : b ∈ range g ∪ range h) : ∃ s ∈ S, b ∈ range (f s) := by
    obtain ⟨s,hs,z,hz,he⟩ := hs b hb
    exact ⟨s,hs,fun i => ⟨z i,hz i⟩,he⟩
  rw [continuous_iff_isClosed]
  intro F hF
  let R (s t : Shape) := Prod.map (f s) (f t) ''
    {z : Chart C s × Chart C t | f s z.1 + f t z.2 ∈ F}
  have hr (s t : Shape) : IsClosed (R s t) := by
    apply ((properChart hy hn hq C s).prodMap (properChart hy hn hq C t)).isClosedMap
    apply hF.preimage
    let x : Chart C s × Chart C t → Fin s.1 → X := fun z i => z.1 i
    let y : Chart C s × Chart C t → Fin t.1 → X := fun z i => z.2 i
    have hx : Continuous x := by unfold x; fun_prop
    have hy' : Continuous y := by unfold y; fun_prop
    have hc : Continuous (fun z => q ⟨s.1+t.1,Fin.append (x z) (y z),Fin.append s.2 t.2⟩) :=
      hq.continuous.comp (continuous_sigmaMk.comp
        (((Fin.continuous_append _ _).comp (hx.prodMk hy')).prodMk continuous_const))
    simpa [q,f,chartWord,evalWord,Fin.sum_univ_add,Fin.append_left,Fin.append_right,x,y] using hc
  have hu := hS.isClosed_biUnion (fun s _ => hS.isClosed_biUnion (fun t _ => hr s t))
  convert hu.preimage (hg.prodMk hh) using 1
  ext z
  constructor
  · intro hz
    obtain ⟨s,hs,a,ha⟩ := hrep (g z) (Or.inl (mem_range_self _))
    obtain ⟨t,ht,b,hb⟩ := hrep (h z) (Or.inr (mem_range_self _))
    refine mem_iUnion₂.mpr ⟨s,hs,mem_iUnion₂.mpr ⟨t,ht,(a,b),?_,Prod.ext ha hb⟩⟩
    change f s a + f t b ∈ F
    rwa [ha,hb]
  · intro hz
    obtain ⟨s,_,hs⟩ := mem_iUnion₂.mp hz
    obtain ⟨t,_,⟨a,b⟩,hab,he⟩ := mem_iUnion₂.mp hs
    change g z + h z ∈ F
    change (f s a,f t b) = (g z,h z) at he
    rw [← (Prod.mk.inj he).1,← (Prod.mk.inj he).2]
    exact hab

end

omit [T2Space X] in
private theorem negWord {B : Type*} [AddCommGroup B] [TopologicalSpace B]
    {p : FreeAbelianGroup X →+ B} (hq : IsQuotientMap (p ∘ evalWord (X := X))) :
    Continuous (fun b : B => -b) := by
  rw [hq.continuous_iff,continuous_sigma_iff]
  intro n
  have hc : Continuous (fun z : (Fin n → X) × (Fin n → ℤ) =>
      p (evalWord ⟨n,z.1,-z.2⟩)) :=
    hq.continuous.comp (continuous_sigmaMk.comp (continuous_fst.prodMk continuous_snd.neg))
  simpa [evalWord,Finset.sum_neg_distrib] using hc

local instance wordTopology : TopologicalSpace (FreeAbelianGroup X) :=
  TopologicalSpace.coinduced (evalWord (X := X)) inferInstance

omit [T2Space X] in
private theorem wordQuot : IsQuotientMap (evalWord (X := X)) :=
  ⟨⟨rfl⟩,wordSurj⟩

private theorem addFree [CWComplex (univ : Set X)]
    {D : Type*} [TopologicalSpace D] [CompactSpace D]
    (g h : D → FreeAbelianGroup X) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun z => g z + h z) := by
  apply compactAdd (p := AddMonoidHom.id _) (Y := (∅ : Set X)) isClosed_empty _ wordQuot g h hg hh
  rw [AddMonoidHom.ker_eq_bot _ Function.injective_id]
  exact fun _ _ => bot_le

private def SectionAtZero (Y : Set X) : Prop :=
  ∀ K : Set (FreeAbelianGroup X ⧸ generatedBy Y), IsCompact K → 0 ∈ K →
    ∃ (U : Set (FreeAbelianGroup X ⧸ generatedBy Y))
      (s : (FreeAbelianGroup X ⧸ generatedBy Y) → FreeAbelianGroup X),
      IsOpen U ∧ 0 ∈ U ∧ s 0 = 0 ∧ ContinuousOn s (U ∩ K) ∧
        ∀ y ∈ U ∩ K, QuotientAddGroup.mk' (generatedBy Y) (s y) = y

private theorem serreOfSection [CWComplex (univ : Set X)]
    (Y : CWComplex.Subcomplex (univ : Set X)) (hs : SectionAtZero (Y : Set X)) :
    IsSerreFibration (QuotientAddGroup.mk' (generatedBy (Y : Set X))) := by
  let p := QuotientAddGroup.mk' (generatedBy (Y : Set X))
  have hq : IsQuotientMap p := QuotientAddGroup.isQuotientMap_mk _
  have hw := hq.comp wordQuot
  have hn : Stable (Y : Set X) p.ker := by
    unfold p
    rw [QuotientAddGroup.ker_mk']
    exact stableGenerated _
  refine ⟨hq.continuous,fun n f H he => liftCompact p addFree ?_ hs f H he⟩
  intro g h hg hh
  simp only [sub_eq_add_neg]
  exact compactAdd (CWComplex.Subcomplex.closed Y) hn hw g _ hg ((negWord hw).comp hh)

section
variable {B : Type*} [AddCommGroup B] [TopologicalSpace B]
    (p : FreeAbelianGroup X →+ B)

private def LocalLift (A : Set B) : Prop :=
  ∃ (L U : Set B) (s : B → FreeAbelianGroup X),
    IsClosed L ∧ L ⊆ A ∧ IsOpen U ∧ 0 ∈ U ∧ U ∩ A ⊆ L ∧
      s 0 = 0 ∧ ContinuousOn s L ∧ ∀ y ∈ L, p (s y) = y

omit [T2Space X] in
private theorem startLift [T1Space B] : LocalLift p {0} := by
  refine ⟨{0},univ,fun _ => 0,isClosed_singleton,Subset.rfl,isOpen_univ,mem_univ _,
    inter_subset_right,rfl,continuousOn_const,?_⟩
  rintro _ rfl
  exact map_zero p

omit [T2Space X] [AddCommGroup B] in
private theorem descendClosed {D : Type*} [TopologicalSpace D] {f : D → B}
    (hf : IsClosedMap f) {V : Set D} (hv : IsClosed V)
    {s : B → FreeAbelianGroup X} (hs : ContinuousOn (s ∘ f) V) :
    ContinuousOn s (f '' V) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let g : V → (f '' V) := fun x => ⟨f x,mem_image_of_mem f x.property⟩
  have hg : IsClosedMap g := (hf.comp hv.isClosedMap_subtype_val).codRestrict _
  have hsur : Function.Surjective g := by
    rintro ⟨y,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  rw [continuous_iff_isClosed]
  intro F hF
  have hc := (continuousOn_iff_continuous_domRestrict.mp hs)
  rw [← Set.image_preimage_eq ((f '' V).domRestrict s ⁻¹' F) hsur]
  exact hg _ (hF.preimage hc)

private theorem addOn [CWComplex (univ : Set X)]
    {D : Type*} [TopologicalSpace D] {V : Set D} (hv : IsCompact V)
    {g h : D → FreeAbelianGroup X} (hg : ContinuousOn g V) (hh : ContinuousOn h V) :
    ContinuousOn (fun d => g d + h d) V := by
  let := isCompact_iff_compactSpace.mp hv
  rw [continuousOn_iff_continuous_domRestrict] at *
  exact addFree _ _ hg hh

private theorem attachLift [T1Space B] [CWComplex (univ : Set X)] {A : Set B}
    (ha : LocalLift p A) (hz : (0 : B) ∈ A)
    {D : Type*} [TopologicalSpace D] [CompactSpace D] [T2Space D]
    (f : D → B) (hf : Continuous f) (hcl : IsClosedMap f)
    (w : D → FreeAbelianGroup X) (hw : Continuous w) (hp : ∀ d, p (w d) = f d)
    (hi : InjOn f (f ⁻¹' A)ᶜ)
    (O : Set D) (ho : IsOpen O) (hcov : f ⁻¹' A ⊆ O)
    (r : D → D) (hr : ContinuousOn r O) (hm : MapsTo r O (f ⁻¹' A))
    (he : EqOn r id (f ⁻¹' A)) : LocalLift p (A ∪ range f) := by
  classical
  obtain ⟨L,U,s,hl,hla,hu,h0,huL,hs,hc,hps⟩ := ha
  have hzL := huL (show (0 : B) ∈ U ∩ A from ⟨h0,hz⟩)
  let W := O ∩ (f ∘ r) ⁻¹' U
  have hW : IsOpen W := (hf.comp_continuousOn hr).isOpen_inter_preimage ho hu
  have hsub : f ⁻¹' {(0 : B)} ⊆ W := by
    intro d hd
    have hd' : f d = 0 := hd
    have hda : d ∈ f ⁻¹' A := by change f d ∈ A; rwa [hd']
    refine ⟨hcov hda,?_⟩
    change f (r d) ∈ U
    rw [he hda,id_eq,hd']
    exact h0
  obtain ⟨V,hv,hv0,hvw⟩ := normal_exists_closure_subset
    (show IsClosed (f ⁻¹' {(0 : B)}) from isClosed_singleton.preimage hf) hW hsub
  let T := closure V
  have ht : IsClosed T := isClosed_closure
  have hto : T ⊆ O := hvw.trans inter_subset_left
  have htl : MapsTo (f ∘ r) T L := fun d hd => huL ⟨(hvw hd).2,hm (hto hd)⟩
  let g := fun d => w d + (s (f (r d)) + -w (r d))
  have cg : ContinuousOn g T := by
    have cn : Continuous (fun x : FreeAbelianGroup X => -x) :=
      negWord (p := AddMonoidHom.id _) wordQuot
    exact addOn ht.isCompact hw.continuousOn (addOn ht.isCompact
      (hc.comp ((hf.comp_continuousOn hr).mono hto) htl)
      ((cn.comp hw).comp_continuousOn (hr.mono hto)))
  have agree (d) (hd : f d ∈ A) : g d = s (f d) := by
    simp only [g,he (show d ∈ f ⁻¹' A from hd),id_eq]
    abel
  have ext (b : B) : ∃ e : FreeAbelianGroup X, (b ∈ L → e = s b) ∧
      ∀ d ∈ T, f d = b → e = g d := by
    by_cases hb : b ∈ A
    · refine ⟨s b,fun _ => rfl,?_⟩
      rintro d _ rfl
      exact (agree d hb).symm
    by_cases h : b ∈ f '' T
    · obtain ⟨d,hd,rfl⟩ := h
      refine ⟨g d,fun h => (hb (hla h)).elim,?_⟩
      intro e _ he'
      exact congrArg g (hi hb (show f e ∉ A by rwa [he']) he'.symm)
    exact ⟨0,fun h => (hb (hla h)).elim,fun d hd he' => (h ⟨d,hd,he'⟩).elim⟩

  choose t htL htT using ext
  refine ⟨L ∪ f '' T,U ∩ (f '' Vᶜ)ᶜ,t,hl.union (hcl _ ht),
    union_subset_union hla (image_subset_range _ _),
    hu.inter (hcl _ hv.isClosed_compl).isOpen_compl,⟨h0,?_⟩,?_,
    (htL _ hzL).trans hs,?_,?_⟩
  · rintro ⟨d,hd,hfd⟩
    exact hd (hv0 hfd)
  · rintro b ⟨⟨bu,bv⟩,ba|⟨d,rfl⟩⟩
    · exact Or.inl (huL ⟨bu,ba⟩)
    · exact Or.inr ⟨d,subset_closure (by by_contra hn; exact bv ⟨d,hn,rfl⟩),rfl⟩
  · exact (hc.congr (fun b hb => htL b hb)).union_of_isClosed
      (descendClosed hcl ht (cg.congr (fun d hd => htT _ d hd rfl))) hl (hcl _ ht)
  · rintro b (hb|⟨d,hd,rfl⟩)
    · rw [htL b hb,hps _ hb]
    · rw [htT _ d hd rfl]
      simp only [g,map_add,map_neg,hp,hps _ (show f (r d) ∈ L from htl hd),add_neg_cancel,add_zero]

end

section
variable {B : Type*} [AddCommGroup B] [TopologicalSpace B]
    (p : FreeAbelianGroup X →+ B)

/-- A piece of the base parametrized injectively away from a retractable boundary. -/
private def Piece (S R : Set B) : Prop :=
  ∃ (D : Type) (_ : TopologicalSpace D) (_ : CompactSpace D) (_ : T2Space D)
    (f : D → B) (w : D → FreeAbelianGroup X) (F O : Set D) (r : D → D),
    Continuous f ∧ IsClosedMap f ∧ Continuous w ∧ (∀ d, p (w d) = f d) ∧
    InjOn f Fᶜ ∧ f '' Fᶜ = S ∧ MapsTo f F R ∧ IsOpen O ∧ F ⊆ O ∧
    ContinuousOn r O ∧ MapsTo r O F ∧ EqOn r id F

private theorem addPiece [T1Space B] [CWComplex (univ : Set X)]
    {S R A : Set B} (hs : Piece p S R) (ha : LocalLift p A) (hz : 0 ∈ A)
    (hr : R ⊆ A) (hd : Disjoint S A) : LocalLift p (A ∪ S) := by
  obtain ⟨D,t,c,h,f,w,F,O,r,hf,hcl,hw,hp,hi,he,hm,ho,hcov,hc,hmap,hfix⟩ := hs
  have hF : f ⁻¹' A = F := by
    ext d
    constructor
    · intro h
      by_contra hn
      exact Set.disjoint_left.mp hd (he ▸ mem_image_of_mem f (show d ∈ Fᶜ from hn)) h
    · exact fun h => hr (hm h)
  have heq : A ∪ S = A ∪ range f := by
    rw [← he]
    refine le_antisymm (union_subset_union_right A (image_subset_range _ _)) ?_
    refine union_subset subset_union_left ?_
    rintro _ ⟨d,rfl⟩
    by_cases h : d ∈ F
    · exact Or.inl (hr (hm h))
    · exact Or.inr ⟨d,h,rfl⟩
  rw [heq]
  exact attachLift p ha hz f hf hcl w hw hp (by rwa [hF]) O ho (by rwa [hF])
    r hc (by rwa [hF]) (by rwa [hF])

private theorem finitePieces [T1Space B] [CWComplex (univ : Set X)]
    (J : Set (Set B)) (hj : J.Finite) (rank : Set B → ℕ)
    (h0 : ∀ S ∈ J, (0 : B) ∉ S)
    (hd : J.PairwiseDisjoint id)
    (hc : ∀ S ∈ J, Piece p S (insert 0 (⋃ T ∈ {T ∈ J | rank T < rank S}, T))) :
    LocalLift p (insert 0 (⋃₀ J)) := by
  classical
  induction J using (measure (fun M : Set (Set B) => M.ncard)).wf.induction with
  | _ J ih =>
    rcases J.eq_empty_or_nonempty with he | hne
    · subst J
      simpa using startLift p
    obtain ⟨S,hS,hmax⟩ := Set.Finite.exists_maximalFor rank J hj hne
    let J' := J \ {S}
    have hsub : J' ⊆ J := sdiff_subset
    have hss : J' ⊂ J := ⟨hsub,fun h => (h hS).2 rfl⟩
    have hlt (T) (ht : T ∈ J') : rank T ≤ rank S := le_of_not_gt fun h =>
      h.not_ge (hmax ht.1 h.le)
    have heq (T) (ht : T ∈ J) (hts : rank T ≤ rank S) :
        {U ∈ J | rank U < rank T} = {U ∈ J' | rank U < rank T} := by
      ext U
      exact ⟨fun h => ⟨⟨h.1,fun e => (h.2.trans_le hts).ne (congrArg rank e)⟩,h.2⟩,
        fun h => ⟨h.1.1,h.2⟩⟩
    have ha : LocalLift p (insert 0 (⋃₀ J')) := by
      apply ih J' (Set.ncard_lt_ncard hss hj) (hj.subset hsub)
      · exact fun T ht => h0 T ht.1
      · exact fun _ ht _ hu hne => hd (hsub ht) (hsub hu) hne
      · intro T ht
        rw [← heq T ht.1 (hlt T ht)]
        exact hc T ht.1
    have eq : insert 0 (⋃₀ J) = insert 0 (⋃₀ J') ∪ S := by
      have e : J = insert S J' := (insert_sdiff_self_of_mem hS).symm
      conv => lhs; rw [e,sUnion_insert]
      rw [union_comm S,insert_union]
    rw [eq]
    apply addPiece p (hc S hS) ha (mem_insert _ _)
    · rw [heq S hS le_rfl]
      apply insert_subset_insert
      exact iUnion₂_subset fun T ht => subset_sUnion_of_mem ht.1
    · rw [Set.disjoint_left]
      rintro b hb (h|h)
      · exact h0 S hS ((show b = 0 from h) ▸ hb)
      obtain ⟨T,ht,hb'⟩ := mem_sUnion.mp h
      exact Set.disjoint_left.mp (hd hS ht.1 (fun e => ht.2 e.symm)) hb hb'

end

private abbrev Simplex (n : ℕ) := ↥(stdSimplex ℝ (Fin (n+1)))
private def Faces (n : ℕ) : Set (Simplex n) := {x | ∃ i, x.val i = 0}

private theorem simplexCollar (n : ℕ) :
    ∃ (O : Set (Simplex n)) (r : Simplex n → Simplex n), IsOpen O ∧ Faces n ⊆ O ∧
      ContinuousOn r O ∧ MapsTo r O (Faces n) ∧ EqOn r id (Faces n) := by
  classical
  let m (x : Simplex n) := Finset.univ.inf' Finset.univ_nonempty x.val
  have cm : Continuous m :=
    by
      have h := Continuous.finset_inf' (f := fun i (x : Simplex n) => x.val i) Finset.univ_nonempty
        (fun i _ => (continuous_apply i).comp continuous_subtype_val)
      exact h.congr (fun x => Finset.inf'_apply _ _ x)
  let d (x : Simplex n) := ∑ i, (x.val i - m x)
  have cd : Continuous d := continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).sub cm
  have hmin (x : Simplex n) (i) : m x ≤ x.val i :=
    Finset.inf'_le _ (Finset.mem_univ i)
  have hm (x : Simplex n) (hx : x ∈ Faces n) : m x = 0 := by
    obtain ⟨i,hi⟩ := hx
    exact le_antisymm ((hmin x i).trans_eq hi) (Finset.le_inf' _ _ fun j _ => x.property.1 j)
  have hd (x : Simplex n) (hx : x ∈ Faces n) : d x = 1 := by
    simpa [d,hm x hx] using x.property.2
  let O := {x | 0 < d x}
  have hO : Faces n ⊆ O := fun x hx => show 0 < d x by rw [hd x hx]; norm_num
  let r : Simplex n → Simplex n := fun x =>
    if h : 0 < d x then
      ⟨fun i => (x.val i - m x) / d x,
        fun i => div_nonneg (sub_nonneg.mpr (hmin x i)) h.le,
        by rw [← Finset.sum_div]; exact div_self h.ne'⟩
    else x
  refine ⟨O,r,isOpen_lt continuous_const cd,hO,?_,?_,?_⟩
  · rw [Topology.IsInducing.continuousOn_iff IsInducing.subtypeVal]
    have hh : ContinuousOn (fun x : Simplex n => fun i => (x.val i - m x) / d x) O := by
      apply continuousOn_pi.mpr
      intro i
      exact ((((continuous_apply i).comp continuous_subtype_val).sub cm).continuousOn).div
        cd.continuousOn (fun x hx => ne_of_gt hx)
    exact hh.congr (fun x hx => by simp only [Function.comp_apply,r,dif_pos (show 0 < d x from hx)])
  · intro x hx
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x.val
    exact ⟨i,by simp [r,show 0 < d x from hx,show m x = x.val i from hi]⟩
  · intro x hx
    apply Subtype.ext
    funext i
    simp [r,hd x hx,hm x hx]

private def Stratified (Y : Set X) : Prop :=
  ∀ K : Set (FreeAbelianGroup X ⧸ generatedBy Y), IsCompact K →
    ∃ (J : Set (Set (FreeAbelianGroup X ⧸ generatedBy Y))) (rank : Set _ → ℕ),
      J.Finite ∧ K ⊆ insert 0 (⋃₀ J) ∧ (∀ S ∈ J, (0 : FreeAbelianGroup X ⧸ generatedBy Y) ∉ S) ∧
      J.PairwiseDisjoint id ∧ ∀ S ∈ J, Piece (QuotientAddGroup.mk' (generatedBy Y)) S
        (insert 0 (⋃ T ∈ {T ∈ J | rank T < rank S}, T))

private theorem serreOfStrata [CWComplex (univ : Set X)]
    (Y : CWComplex.Subcomplex (univ : Set X)) (h : Stratified (Y : Set X)) :
    IsSerreFibration (QuotientAddGroup.mk' (generatedBy (Y : Set X))) := by
  let p := QuotientAddGroup.mk' (generatedBy (Y : Set X))
  have hq : IsQuotientMap p := QuotientAddGroup.isQuotientMap_mk _
  have hn : Stable (Y : Set X) p.ker := by
    unfold p
    rw [QuotientAddGroup.ker_mk']
    exact stableGenerated _
  let := wordT1 p (CWComplex.Subcomplex.closed Y) hn (hq.comp wordQuot)
  apply serreOfSection Y
  intro K hk _
  obtain ⟨J,rank,hj,hk',h0,hd,hc⟩ := h K hk
  obtain ⟨L,U,s,_,_,hu,hz,hL,hs,hcont,hp⟩ := finitePieces p J hj rank h0 hd hc
  have sub : U ∩ K ⊆ L := fun _ hy => hL ⟨hy.1,hk' hy.2⟩
  exact ⟨U,s,hu,hz,hs,hcont.mono sub,fun y hy => hp y (sub hy)⟩

private theorem wordPiece {B : Type*} [TopologicalSpace B] [AddCommGroup B]
    {p : FreeAbelianGroup X →+ B} {Y : Set X} (hy : IsClosed Y) (hn : Stable Y p.ker)
    (hq : IsQuotientMap (p ∘ evalWord (X := X))) {m n : ℕ} (k : Fin m → ℤ)
    (x : Simplex n → Fin m → X) (hx : Continuous x)
    (R : Set B)
    (hi : InjOn (fun z => p (evalWord ⟨m,x z,k⟩)) (Faces n)ᶜ)
    (hf : MapsTo (fun z => p (evalWord ⟨m,x z,k⟩)) (Faces n) R) :
    Piece p ((fun z => p (evalWord ⟨m,x z,k⟩)) '' (Faces n)ᶜ) R := by
  obtain ⟨O,r,ho,hcov,hr,hm,he⟩ := simplexCollar n
  have hc : Continuous (fun z => (⟨m,x z,k⟩ : Words X)) :=
    continuous_sigmaMk.comp (hx.prodMk continuous_const)
  exact ⟨Simplex n,inferInstance,inferInstance,inferInstance,
    fun z => p (evalWord ⟨m,x z,k⟩),fun z => evalWord ⟨m,x z,k⟩,Faces n,O,r,
    hq.continuous.comp hc,closedChart p hy hn hq x (fun _ => k) hx continuous_const,
    wordQuot.continuous.comp hc,fun _ => rfl,hi,rfl,hf,ho,hcov,hr,hm,he⟩

section
variable [CWComplex (univ : Set X)]
private def meets (C : Set X) : Set (Cell X) :=
  {j | ∃ x ∈ RelCWComplex.openCell j.1 j.2, x ∈ C}

private theorem finiteMeets {C : Set X} (hc : IsCompact C) : (meets C).Finite := by
  by_contra hinf
  let e := Set.Infinite.natEmbedding (meets C) hinf
  let c : ℕ ↪ Cell X := e.trans (Function.Embedding.subtype _)
  have h (i : ℕ) : ∃ x ∈ RelCWComplex.openCell (c i).1 (c i).2, x ∈ C := (e i).property
  choose x hx hu using h
  apply noEscape (IsQuotientMap.id (X := X)) hc x hu
  intro a
  obtain ⟨n,hn⟩ := mem_iUnion.mp
    (show a ∈ ⋃ n, ⋃ k : RelCWComplex.cell (univ : Set X) n,
      RelCWComplex.openCell n k by rw [CWComplex.iUnion_openCell_eq_complex]; trivial)
  obtain ⟨k,hk⟩ := mem_iUnion.mp hn
  obtain ⟨N,hN⟩ := (finiteHits c x hx n k).bddAbove
  refine ⟨N+1,?_⟩
  have ha : a ∉ x '' Ici (N+1) := by
    rintro ⟨i,hi,rfl⟩
    exact (Nat.not_succ_le_self N) (le_trans hi (hN (CWComplex.openCell_subset_closedCell n k hk)))
  filter_upwards [(tailClosed c x hx (N+1)).isOpen_compl.eventually_mem ha] with b hb i hi he
  exact hb ⟨i,hi,he.symm⟩

private def OnCells (J : Set (Cell X)) : Set X :=
  ⋃ j ∈ J, RelCWComplex.openCell j.1 j.2

private def Sealed (J : Set (Cell X)) : Prop :=
  ∀ j ∈ J, RelCWComplex.closedCell j.1 j.2 ⊆ OnCells J

omit [T2Space X] in
private theorem cellsMono {J K : Set (Cell X)} (h : J ⊆ K) :
    OnCells J ⊆ OnCells K :=
  iUnion₂_subset fun j hj => subset_iUnion₂_of_subset j (h hj) Subset.rfl

omit [T2Space X] in
private theorem oneCell (n : ℕ) (j : RelCWComplex.cell (univ : Set X) n) :
    ∃ J : Set (Cell X), J.Finite ∧ Sealed J ∧ (⟨n,j⟩ : Cell X) ∈ J := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨F,hF⟩ := RelCWComplex.mapsTo n j
    have step (m) (hm : m < n) (k : RelCWComplex.cell (univ : Set X) m) := ih m hm k
    choose L hL hs hl using step
    let J : Set (Cell X) := insert ⟨n,j⟩ (⋃ m : Fin n, ⋃ k ∈ F m, L m m.isLt k)
    have sub (m) (hm : m < n) (k) (hk : k ∈ F m) : L m hm k ⊆ J := by
      intro u hu
      exact Or.inr (mem_iUnion.mpr ⟨⟨m,hm⟩,mem_iUnion₂.mpr ⟨k,hk,hu⟩⟩)
    have fin : J.Finite := by
      apply Set.Finite.insert
      apply Set.finite_iUnion
      intro m
      exact (F m).finite_toSet.biUnion fun k _ => hL m m.isLt k
    refine ⟨J,fin,?_,mem_insert _ _⟩
    intro u hu
    rcases hu with he | hu
    · obtain rfl : u = (⟨n,j⟩ : Cell X) := he
      rintro x ⟨v,hv,rfl⟩
      rcases (Metric.mem_closedBall.mp hv).eq_or_lt with hv' | hv'
      · rcases hF (Metric.mem_sphere.mpr hv') with h | h
        · exact False.elim h
        obtain ⟨m,hm,h⟩ := mem_iUnion₂.mp h
        obtain ⟨k,hk,h⟩ := mem_iUnion₂.mp h
        exact cellsMono (sub m hm k hk) (hs m hm k _ (hl m hm k) h)
      · exact mem_iUnion₂.mpr ⟨⟨n,j⟩,mem_insert _ _,v,Metric.mem_ball.mpr hv',rfl⟩
    · obtain ⟨⟨m,hm⟩,h⟩ := mem_iUnion.mp hu
      obtain ⟨k,hk,h⟩ := mem_iUnion₂.mp h
      exact (hs m hm k u h).trans (cellsMono (sub m hm k hk))

private theorem finiteCarrier {C : Set X} (hc : IsCompact C) :
    ∃ J : Set (Cell X), J.Finite ∧ Sealed J ∧ C ⊆ OnCells J := by
  have h (j : Cell X) := oneCell j.1 j.2
  choose L hL hs hl using h
  let J := ⋃ j ∈ meets C, L j
  have sub (j) (hj : j ∈ meets C) : L j ⊆ J := subset_iUnion₂_of_subset j hj Subset.rfl
  refine ⟨J,(finiteMeets hc).biUnion (fun j _ => hL j),?_,?_⟩
  · intro u hu
    obtain ⟨j,hj,h⟩ := mem_iUnion₂.mp hu
    exact (hs j u h).trans (cellsMono (sub j hj))
  · intro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp
      (show x ∈ ⋃ n, ⋃ k : RelCWComplex.cell (univ : Set X) n,
        RelCWComplex.openCell n k by rw [CWComplex.iUnion_openCell_eq_complex]; trivial)
    obtain ⟨k,hk⟩ := mem_iUnion.mp hn
    exact mem_iUnion₂.mpr ⟨⟨n,k⟩,sub ⟨n,k⟩ ⟨x,hk,hx⟩ (hl _),hk⟩
end

section
variable {n : ℕ}

private def knots (z : Simplex n) (i : Fin (n+2)) : ℝ :=
  2 * (∑ j ∈ Finset.range i.val, if h : j < n+1 then z.val ⟨j,h⟩ else 0) - 1

private theorem knotsCont (i : Fin (n+2)) : Continuous (fun z : Simplex n => knots z i) := by
  unfold knots
  refine (continuous_const.mul (continuous_finsetSum _ fun j _ => ?_)).sub continuous_const
  by_cases h : j < n+1
  · simp only [dif_pos h]
    exact (continuous_apply _).comp continuous_subtype_val
  · simp only [dif_neg h]
    exact continuous_const

private theorem knotsFirst (z : Simplex n) : knots z 0 = -1 := by simp [knots]

private theorem knotsLast (z : Simplex n) : knots z (Fin.last _) = 1 := by
  unfold knots
  rw [Fin.val_last,← Finset.sum_fin_eq_sum_range z.val,z.property.2]
  norm_num

private theorem knotsDiff (z : Simplex n) (i : Fin (n+1)) :
    knots z i.succ - knots z i.castSucc = 2 * z.val i := by
  simp only [knots,Fin.val_succ,Finset.sum_range_succ,Fin.val_castSucc,dif_pos i.isLt,Fin.eta]
  ring

private theorem knotsMono (z : Simplex n) : Monotone (knots z) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  linarith [knotsDiff z i,z.property.1 i]

private theorem knotsStrict (z : Simplex n) : StrictMono (knots z) ↔ z ∉ Faces n := by
  rw [Fin.strictMono_iff_lt_succ]
  constructor
  · rintro h ⟨i,hi⟩
    linarith [knotsDiff z i,h i]
  · intro h i
    have hpos := lt_of_le_of_ne (z.property.1 i) (fun e => h ⟨i,e.symm⟩)
    linarith [knotsDiff z i]

private theorem knotsInj : Function.Injective (knots (n := n)) := by
  intro a b e
  apply Subtype.ext
  funext i
  have h := knotsDiff a i
  rw [e] at h
  linarith [knotsDiff b i]

private theorem knotsOnto (v : Fin (n+2) → ℝ) (hv : StrictMono v)
    (h0 : v 0 = -1) (h1 : v (Fin.last _) = 1) :
    ∃ z : Simplex n, z ∉ Faces n ∧ knots z = v := by
  let a : ℕ → ℝ := fun i => if h : i < n+2 then v ⟨i,h⟩ else 0
  let d (i : ℕ) := (a (i+1) - a i) / 2
  have hd (i : Fin (n+1)) : d i.val = (v i.succ - v i.castSucc) / 2 := by
    simp only [d,a,dif_pos (show i.val+1 < n+2 by omega),dif_pos (show i.val < n+2 by omega)]
    rfl
  have hp (i : Fin (n+1)) : 0 < d i.val := by
    rw [hd]
    exact div_pos (sub_pos.mpr (hv Fin.castSucc_lt_succ)) (by norm_num)
  have hs : ∑ i : Fin (n+1), d i.val = 1 := by
    rw [Fin.sum_univ_eq_sum_range d]
    unfold d
    rw [← Finset.sum_div,Finset.sum_range_sub]
    have e : a (n+1) = 1 := by simpa [a,Fin.last] using h1
    have e' : a 0 = -1 := by simpa [a] using h0
    rw [e,e']
    norm_num
  let z : Simplex n := ⟨fun i => d i.val,fun i => (hp i).le,hs⟩
  refine ⟨z,?_,?_⟩
  · rintro ⟨i,hi⟩
    exact (hp i).ne' hi
  · funext i
    induction i using Fin.induction with
    | zero => rw [knotsFirst,h0]
    | succ i ih =>
      have e : z.val i = (v i.succ - v i.castSucc) / 2 := hd i
      linarith [knotsDiff z i]

end

private theorem sortKnots (T : Finset ℝ) (h0 : (-1 : ℝ) ∈ T) (h1 : (1 : ℝ) ∈ T)
    (hb : ∀ t ∈ T, -1 ≤ t ∧ t ≤ 1) :
    ∃ n, ∃ z : Simplex n, z ∉ Faces n ∧ range (knots z) = ↑T := by
  have hcard : 2 ≤ T.card := by
    have h : ({-1,1} : Finset ℝ) ⊆ T := by
      intro a ha
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl|rfl <;> assumption
    simpa [show (-1 : ℝ) ≠ 1 by norm_num] using Finset.card_le_card h
  let n := T.card - 2
  have he : T.card = n+2 := by unfold n; omega
  let v := T.orderEmbOfFin he
  have hv : range v = ↑T := Finset.range_orderEmbOfFin T he
  have hv0 : v 0 = -1 := by
    obtain ⟨i,hi⟩ := show (-1 : ℝ) ∈ range v by rw [hv]; exact h0
    exact le_antisymm ((v.monotone (Fin.zero_le i)).trans_eq hi)
      (hb _ (T.orderEmbOfFin_mem he _)).1
  have hv1 : v (Fin.last _) = 1 := by
    obtain ⟨i,hi⟩ := show (1 : ℝ) ∈ range v by rw [hv]; exact h1
    exact le_antisymm (hb _ (T.orderEmbOfFin_mem he _)).2
      (hi.symm.trans_le (v.monotone (Fin.le_last i)))
  obtain ⟨z,hz,ez⟩ := knotsOnto v v.strictMono hv0 hv1
  exact ⟨n,z,hz,ez.symm ▸ hv⟩

private theorem knotsUnique {n : ℕ} {z w : Simplex n} (hz : z ∉ Faces n)
    (hw : w ∉ Faces n) (he : range (knots z) = range (knots w)) : z = w := by
  classical
  let T := Finset.univ.image (knots z)
  have hc : T.card = n+2 := by
    rw [Finset.card_image_of_injective _ ((knotsStrict z).mpr hz).injective,Finset.card_univ,Fintype.card_fin]
  apply knotsInj
  have hT : ↑T = range (knots z) := by simp [T]
  have f (v : Simplex n) (hv : v ∉ Faces n) (e : range (knots v) = ↑T) :
      knots v = T.orderEmbOfFin hc := by
    apply Finset.orderEmbOfFin_unique hc _ ((knotsStrict v).mpr hv)
    intro i
    change knots v i ∈ (↑T : Set ℝ)
    rw [← e]
    exact mem_range_self _
  exact (f z hz hT.symm).trans (f w hw (he.symm.trans hT.symm)).symm

section
variable [CWComplex (univ : Set X)]
private abbrev Atom (X : Type*) [TopologicalSpace X] [CWComplex (univ : Set X)] :=
  Σ c : Cell X, Fin c.1 → ℝ

private def readPoint (a : Atom X) : X := RelCWComplex.map a.1.1 a.1.2 a.2
private def inside (a : Atom X) : Prop := a.2 ∈ Metric.ball 0 1

omit [T2Space X] in
private theorem atomExists (x : X) : ∃ a : Atom X, inside a ∧ readPoint a = x := by
  obtain ⟨n,hn⟩ := mem_iUnion.mp
    (show x ∈ ⋃ n, ⋃ k : RelCWComplex.cell (univ : Set X) n,
      RelCWComplex.openCell n k by rw [CWComplex.iUnion_openCell_eq_complex]; trivial)
  obtain ⟨k,v,hv,he⟩ := mem_iUnion.mp hn
  exact ⟨⟨⟨n,k⟩,v⟩,hv,he⟩

private noncomputable def atom (x : X) := (atomExists x).choose

omit [T2Space X] in
private theorem atomIn (x : X) : inside (atom x) := (atomExists x).choose_spec.1

omit [T2Space X] in
private theorem atomEq (x : X) : readPoint (atom x) = x := (atomExists x).choose_spec.2

omit [T2Space X] in
private theorem atomUnique {a : Atom X} (ha : inside a) : atom (readPoint a) = a := by
  suffices ∀ b : Atom X, inside b → readPoint b = readPoint a → b = a from
    this _ (atomIn _) (atomEq _)
  rcases a with ⟨c,v⟩
  rintro ⟨d,w⟩ hb he
  have eq : d = c := by
    by_contra h
    exact Set.disjoint_left.mp (RelCWComplex.pairwiseDisjoint
      (mem_univ d) (mem_univ c) h) ⟨w,hb,he⟩ ⟨v,ha,rfl⟩
  subst d
  have ew : w = v := (RelCWComplex.map c.1 c.2).injOn
    (by rw [RelCWComplex.source_eq]; exact hb) (by rw [RelCWComplex.source_eq]; exact ha) he
  rw [ew]

omit [T2Space X] in
private theorem cellOf {c : Cell X} {x : X}
    (hx : x ∈ RelCWComplex.openCell c.1 c.2) : (atom x).1 = c := by
  obtain ⟨v,hv,rfl⟩ := hx
  exact congrArg Sigma.fst (atomUnique (a := (⟨c,v⟩ : Atom X)) hv)

omit [T2Space X] in
private theorem dimDrop (n : ℕ) (j : RelCWComplex.cell (univ : Set X) n)
    (v : Fin n → ℝ) (hv : v ∈ Metric.closedBall 0 1) :
    (atom (RelCWComplex.map n j v)).1.1 ≤ n ∧
    ((atom (RelCWComplex.map n j v)).1.1 = n → v ∈ Metric.ball 0 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases (Metric.mem_closedBall.mp hv).eq_or_lt with h | h
    · obtain ⟨F,hF⟩ := RelCWComplex.mapsTo n j
      rcases hF (Metric.mem_sphere.mpr h) with he | he
      · exact False.elim he
      obtain ⟨m,hm,he⟩ := mem_iUnion₂.mp he
      obtain ⟨k,_,w,hw,he⟩ := mem_iUnion₂.mp he
      rw [← he]
      have hl := (ih m hm k w hw).1.trans_lt hm
      exact ⟨hl.le,fun e => (hl.ne e).elim⟩
    · have hc := cellOf (c := (⟨n,j⟩ : Cell X)) (x := RelCWComplex.map n j v)
        ⟨v,Metric.mem_ball.mpr h,rfl⟩
      rw [hc]
      exact ⟨le_rfl,fun _ => Metric.mem_ball.mpr h⟩

private theorem cellClosedY (Y : CWComplex.Subcomplex (univ : Set X)) (x : X) (hx : x ∈ Y) :
    RelCWComplex.closedCell (atom x).1.1 (atom x).1.2 ⊆ (Y : Set X) := by
  rw [← CWComplex.closure_openCell_eq_closedCell]
  apply closure_minimal _ (CWComplex.Subcomplex.closed Y)
  change x ∈ (Y : Set X) at hx
  rw [← CWComplex.Subcomplex.union (E := Y)] at hx ⊢
  obtain ⟨n,j,h⟩ := mem_iUnion₂.mp hx
  rw [cellOf (c := (⟨n,j.val⟩ : Cell X)) h]
  exact subset_iUnion₂_of_subset n j Subset.rfl

private noncomputable def move (g : ℝ → ℝ) (x : X) : X :=
  readPoint ⟨(atom x).1,g ∘ (atom x).2⟩

private theorem moveY (Y : CWComplex.Subcomplex (univ : Set X))
    (g : ℝ → ℝ) (hg : ∀ t, |t| < 1 → |g t| ≤ 1) : MapsTo (move g) (Y : Set X) Y := by
  intro x hx
  apply cellClosedY Y x hx
  refine ⟨g ∘ (atom x).2,?_,rfl⟩
  have h := atomIn x
  rw [inside,Metric.mem_ball,dist_zero_right,pi_norm_lt_iff zero_lt_one] at h
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  exact fun i => hg _ (h i)

omit [T2Space X] in
private theorem moveInside {a : Atom X} (ha : inside a) (g : ℝ → ℝ) :
    move g (readPoint a) = readPoint ⟨a.1,g ∘ a.2⟩ := by
  unfold move
  rw [atomUnique ha]

private abbrev Base (Y : Set X) := FreeAbelianGroup X ⧸ generatedBy Y
private abbrev project (Y : Set X) := QuotientAddGroup.mk' (generatedBy Y)

private theorem moveEqual (Y : CWComplex.Subcomplex (univ : Set X))
    (g : ℝ → ℝ) (hg : ∀ t, |t| < 1 → |g t| ≤ 1)
    {n m : ℕ} {x : Fin n → X} {y : Fin m → X} {k : Fin n → ℤ} {l : Fin m → ℤ}
    (he : project (Y : Set X) (evalWord ⟨n,x,k⟩) = project (Y : Set X) (evalWord ⟨m,y,l⟩)) :
    project (Y : Set X) (evalWord ⟨n,move g ∘ x,k⟩) =
    project (Y : Set X) (evalWord ⟨m,move g ∘ y,l⟩) := by
  have h : evalWord ⟨n,x,k⟩ - evalWord ⟨m,y,l⟩ ∈ generatedBy (Y : Set X) :=
    QuotientAddGroup.eq_iff_sub_mem.mp he
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  have H := stableGenerated (Y : Set X) _ (moveY Y g hg) h
  change FreeAbelianGroup.lift (of ∘ move g) (_ - _) ∈ generatedBy (Y : Set X) at H
  simpa only [evalWord,map_sub,map_sum,map_zsmul,lift_apply_of,Function.comp_apply] using H

private structure Pattern (X : Type*) [TopologicalSpace X] [CWComplex (univ : Set X)] where
  s : Shape
  c : Fin s.1 → Cell X
  n : ℕ
  slot : ∀ i, Fin (c i).1 → Fin (n+2)
  good : ∀ i j, slot i j ≠ 0 ∧ slot i j ≠ Fin.last _

namespace Pattern
variable (P : Pattern X)
private def point (z : Simplex P.n) (i : Fin P.s.1) : X :=
  readPoint ⟨P.c i,knots z ∘ P.slot i⟩
private def value (Y : Set X) (z : Simplex P.n) : Base Y :=
  project Y (evalWord ⟨P.s.1,P.point z,P.s.2⟩)
private def stratum (Y : Set X) := P.value Y '' (Faces P.n)ᶜ
private def weight := ∑ i, (P.c i).1
private def cost := P.weight ^ 2 + P.n

omit [T2Space X] in
private theorem closedVec (z : Simplex P.n) (i : Fin P.s.1) :
    knots z ∘ P.slot i ∈ Metric.closedBall (0 : Fin (P.c i).1 → ℝ) 1 := by
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  exact abs_le.mpr ⟨(knotsFirst z).symm.trans_le (knotsMono z (Fin.zero_le _)),
    (knotsMono z (Fin.le_last _)).trans_eq (knotsLast z)⟩

omit [T2Space X] in
private theorem openVec {z : Simplex P.n} (hz : z ∉ Faces P.n) (i : Fin P.s.1) :
    inside (⟨P.c i,knots z ∘ P.slot i⟩ : Atom X) := by
  rw [inside,Metric.mem_ball,dist_zero_right,pi_norm_lt_iff zero_lt_one]
  intro j
  have h := (knotsStrict z).mpr hz
  exact abs_lt.mpr ⟨(knotsFirst z).symm.trans_lt (h (lt_of_le_of_ne (Fin.zero_le _) (P.good i j).1.symm)),
    (h (lt_of_le_of_ne (Fin.le_last _) (P.good i j).2)).trans_eq (knotsLast z)⟩

omit [T2Space X] in
private theorem cont : Continuous P.point := by
  apply continuous_pi
  intro i
  exact (RelCWComplex.continuousOn (P.c i).1 (P.c i).2).comp_continuous
    (continuous_pi fun j => knotsCont (P.slot i j)) (fun z => P.closedVec z i)

omit [T2Space X] in
private theorem movePoint {z : Simplex P.n} (hz : z ∉ Faces P.n) (g : ℝ → ℝ) :
    move g ∘ P.point z = fun i => readPoint (⟨P.c i,g ∘ knots z ∘ P.slot i⟩ : Atom X) := by
  funext i
  exact moveInside (P.openVec hz i) g

end Pattern
end

section
variable [CWComplex (univ : Set X)]
private def Admissible (S : Set Shape) (J : Set (Cell X)) (P : Pattern X) : Prop :=
  P.s ∈ S ∧ (∀ i, P.c i ∈ J) ∧ P.n ≤ P.weight

private def scalars {m : ℕ} (x : Fin m → X) : Set ℝ :=
  insert (-1) (insert 1 (range (fun a : Σ i, Fin (atom (x i)).1.1 => (atom (x a.1)).2 a.2)))

private theorem rangeBound {A : Type*} [Finite A] {f : A → ℝ} :
    (range f).ncard ≤ Nat.card A := by
  simpa only [Set.image_univ,Set.ncard_univ] using (Set.ncard_image_le (s := univ) (f := f))

private theorem fullRange {A : Type*} [Finite A] {f : A → ℝ}
    (h : (range f).ncard = Nat.card A) : Function.Injective f := by
  rw [← Set.injOn_univ]
  apply (Set.ncard_image_iff (Set.finite_univ : (univ : Set A).Finite)).mp
  simpa using h

omit [T2Space X] in
private theorem recode {S : Set Shape} {J : Set (Cell X)}
    (s : Shape) (hs : s ∈ S) (x : Fin s.1 → X) (hx : ∀ i, x i ∈ OnCells J) :
    ∃ P : Pattern X, Admissible S J P ∧ P.weight = ∑ i, (atom (x i)).1.1 ∧
      P.n + 2 = (scalars x).ncard ∧ ∃ z : Simplex P.n, z ∉ Faces P.n ∧
      ∀ Y : Set X, P.value Y z = project Y (evalWord ⟨s.1,x,s.2⟩) := by
  classical
  let c := fun i => (atom (x i)).1
  have hc (i) : c i ∈ J := by
    obtain ⟨j,hj,h⟩ := mem_iUnion₂.mp (hx i)
    unfold c
    rwa [cellOf (c := j) h]
  have bound (i) (j : Fin (c i).1) : |(atom (x i)).2 j| < 1 := by
    have h := atomIn (x i)
    rw [inside,Metric.mem_ball,dist_zero_right,pi_norm_lt_iff zero_lt_one] at h
    exact h j
  have ht : (scalars x).Finite := ((finite_range _).insert _).insert _
  obtain ⟨n,z,hz,he⟩ := sortKnots ht.toFinset (by simp [scalars]) (by simp [scalars]) (by
    intro t ht'
    rw [Set.Finite.mem_toFinset] at ht'
    rcases ht' with rfl | rfl | ⟨⟨i,j⟩,rfl⟩
    · norm_num
    · norm_num
    · exact abs_le.mp (bound i j).le)
  rw [ht.coe_toFinset] at he
  have hn : n+2 = (scalars x).ncard := by
    rw [← he,Set.ncard_range_of_injective ((knotsStrict z).mpr hz).injective,
      Nat.card_fin]
  have hle : n ≤ ∑ i, (c i).1 := by
    have h := Set.ncard_insert_le (-1 : ℝ) (insert 1 (range
      (fun a : Σ i, Fin (c i).1 => (atom (x a.1)).2 a.2)))
    have h' := Set.ncard_insert_le (1 : ℝ) (range
      (fun a : Σ i, Fin (c i).1 => (atom (x a.1)).2 a.2))
    have h'' := rangeBound (f := fun a : Σ i, Fin (c i).1 => (atom (x a.1)).2 a.2)
    rw [Nat.card_eq_fintype_card,Fintype.card_sigma] at h''
    simp only [Fintype.card_fin] at h''
    unfold scalars at hn
    dsimp [c] at *
    omega
  have code (i) (j : Fin (c i).1) : ∃ a, knots z a = (atom (x i)).2 j := by
    apply show (atom (x i)).2 j ∈ range (knots z) from ?_
    rw [he]
    exact Or.inr (Or.inr ⟨⟨i,j⟩,rfl⟩)
  choose l hl using code
  have good (i) (j : Fin (c i).1) : l i j ≠ 0 ∧ l i j ≠ Fin.last _ := by
    have h := abs_lt.mp (bound i j)
    rw [← hl i j] at h
    constructor
    · intro e
      rw [e,knotsFirst] at h
      exact lt_irrefl _ h.1
    · intro e
      rw [e,knotsLast] at h
      exact lt_irrefl _ h.2
  let P : Pattern X := ⟨s,c,n,l,good⟩
  have hp : P.point z = x := by
    funext i
    have eq : knots z ∘ l i = (atom (x i)).2 := funext (hl i)
    change readPoint (⟨(atom (x i)).1,knots z ∘ l i⟩ : Atom X) = x i
    rw [eq]
    exact atomEq _
  refine ⟨P,⟨hs,hc,hle⟩,rfl,hn,z,hz,fun Y => ?_⟩
  unfold Pattern.value
  rw [hp]
  

variable {S : Set Shape} {J : Set (Cell X)}

private def Pattern.place (P : Pattern X) (Y : Set X) (v : Fin (P.n+2) → ℝ) : Base Y :=
  project Y (evalWord ⟨P.s.1,fun i => readPoint (⟨P.c i,v ∘ P.slot i⟩ : Atom X),P.s.2⟩)

omit [T2Space X] in
private theorem retile (hj : Sealed J) (Y : Set X) {P : Pattern X} (hp : Admissible S J P)
    (v : Fin (P.n+2) → ℝ) (h0 : v 0 = -1) (h1 : v (Fin.last _) = 1)
    (hv : ∀ i, |v i| ≤ 1) :
    ∃ Q : Pattern X, Admissible S J Q ∧ P.place Y v ∈ Q.stratum Y ∧
      Q.cost ≤ P.cost ∧ (P.cost ≤ Q.cost → Function.Injective v) := by
  let x (i : Fin P.s.1) := readPoint (⟨P.c i,v ∘ P.slot i⟩ : Atom X)
  have hcl (i) : v ∘ P.slot i ∈ Metric.closedBall (0 : Fin (P.c i).1 → ℝ) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun j => hv _
  have hx (i) : x i ∈ OnCells J := hj _ (hp.2.1 i) ⟨_,hcl i,rfl⟩
  obtain ⟨Q,hq,hw,hn,z,hz,he⟩ := recode P.s hp.1 x hx
  refine ⟨Q,hq,⟨z,hz,he Y⟩,?_⟩
  have le (i) : (atom (x i)).1.1 ≤ (P.c i).1 :=
    (dimDrop _ (P.c i).2 _ (hcl i)).1
  have hle : Q.weight ≤ P.weight := by
    rw [hw]
    exact Finset.sum_le_sum (fun i _ => le i)
  rcases hle.eq_or_lt with e | lt
  · have eq (i) : (atom (x i)).1.1 = (P.c i).1 := by
      by_contra h
      have hh : (∑ j, (atom (x j)).1.1) < ∑ j, (P.c j).1 :=
        Finset.sum_lt_sum (fun j _ => le j) ⟨i,Finset.mem_univ _,lt_of_le_of_ne (le i) h⟩
      exact hh.ne (hw.symm.trans e)
    have inside' (i) : inside (⟨P.c i,v ∘ P.slot i⟩ : Atom X) :=
      (dimDrop _ (P.c i).2 _ (hcl i)).2 (eq i)
    have sub : scalars x ⊆ range v := by
      rintro t (rfl|rfl|⟨⟨i,j⟩,rfl⟩)
      · exact ⟨0,h0⟩
      · exact ⟨Fin.last _,h1⟩
      · change (atom (x i)).2 j ∈ range v
        revert j
        unfold x
        rw [atomUnique (inside' i)]
        exact fun j => ⟨P.slot i j,rfl⟩
    have a := Set.ncard_le_ncard sub
    have b := rangeBound (f := v)
    rw [Nat.card_fin] at b
    unfold Pattern.cost
    rw [e]
    refine ⟨by omega,fun h => ?_⟩
    exact fullRange (by rw [Nat.card_fin]; omega)
  · have h := hq.2.2
    unfold Pattern.cost
    have h1' : Q.weight ^ 2 + Q.n < P.weight ^ 2 := by nlinarith
    exact ⟨by omega,by intro h; omega⟩

omit [T2Space X] in
private theorem finiteAdmissible (hs : S.Finite) (hj : J.Finite) :
    {P : Pattern X | Admissible S J P}.Finite := by
  let A (s : Shape) (c : Fin s.1 → Cell X) (n : ℕ) : Set (Pattern X) :=
    {P | ∃ l : ∀ i, Fin (c i).1 → Fin (n+2), ∃ h, P = ⟨s,c,n,l,h⟩}
  have fa (s : Shape) (c : Fin s.1 → Cell X) (n) : (A s c n).Finite := by
    let slots := {l : ∀ i, Fin (c i).1 → Fin (n+2) |
      ∀ i j, l i j ≠ 0 ∧ l i j ≠ Fin.last _}
    apply (Set.finite_range (fun l : slots => (⟨s,c,n,l.val,l.property⟩ : Pattern X))).subset
    rintro P ⟨l,h,rfl⟩
    exact ⟨⟨l,h⟩,rfl⟩
  have h : (⋃ s ∈ S, ⋃ c ∈ {c : Fin s.1 → Cell X | ∀ i, c i ∈ J},
      ⋃ n ∈ Iic (∑ i, (c i).1), A s c n).Finite :=
    hs.biUnion fun s _ => (Set.Finite.pi' (fun _ => hj)).biUnion fun c _ =>
      (Set.finite_Iic _).biUnion fun n _ => fa s c n
  apply h.subset
  rintro P ⟨h1,h2,h3⟩
  exact mem_iUnion₂.mpr ⟨P.s,h1,mem_iUnion₂.mpr ⟨P.c,h2,
    mem_iUnion₂.mpr ⟨P.n,h3,P.slot,P.good,rfl⟩⟩⟩

private theorem knotsBound {n} (z : Simplex n) (i) : |knots z i| ≤ 1 :=
  abs_le.mpr ⟨(knotsFirst z).symm.trans_le (knotsMono z (Fin.zero_le _)),
    (knotsMono z (Fin.le_last _)).trans_eq (knotsLast z)⟩

private def Acts (g : ℝ → ℝ) : Prop :=
  g (-1) = -1 ∧ g 1 = 1 ∧ ∀ t, |t| ≤ 1 → |g t| ≤ 1

private theorem actsBetween {n} {z : Simplex n} (hz : z ∉ Faces n) (w : Simplex n) :
    ∃ g, Acts g ∧ g ∘ knots z = knots w := by
  let g := knots w ∘ Function.invFun (knots z)
  have he : g ∘ knots z = knots w := by
    funext i
    exact congrArg (knots w) (Function.leftInverse_invFun ((knotsStrict z).mpr hz).injective i)
  refine ⟨g,⟨?_,?_,fun t _ => knotsBound w _⟩,he⟩
  · exact (congrArg g (knotsFirst z).symm).trans ((congrFun he 0).trans (knotsFirst w))
  · exact (congrArg g (knotsLast z).symm).trans ((congrFun he _).trans (knotsLast w))

variable (Y : CWComplex.Subcomplex (univ : Set X))

private theorem transport {P Q : Pattern X} {z : Simplex P.n} {w : Simplex Q.n}
    (hz : z ∉ Faces P.n) (hw : w ∉ Faces Q.n)
    (he : P.value (Y : Set X) z = Q.value (Y : Set X) w) {g} (hg : Acts g) :
    P.place (Y : Set X) (g ∘ knots z) = Q.place (Y : Set X) (g ∘ knots w) := by
  have h := moveEqual Y g (fun t ht => hg.2.2 t ht.le)
    (n := P.s.1) (m := Q.s.1) (x := P.point z) (y := Q.point w) (k := P.s.2) (l := Q.s.2) he
  rw [P.movePoint hz,Q.movePoint hw] at h
  exact h

private theorem actsZero {P : Pattern X} {z : Simplex P.n} (hz : z ∉ Faces P.n)
    (he : P.value (Y : Set X) z = 0) (w : Simplex P.n) : P.value (Y : Set X) w = 0 := by
  obtain ⟨g,hg,eg⟩ := actsBetween hz w
  have h := moveEqual Y g (fun t ht => hg.2.2 t ht.le)
    (n := P.s.1) (m := 0) (x := P.point z) (y := Fin.elim0) (k := P.s.2) (l := Fin.elim0)
    (by simpa [Pattern.value,evalWord] using he)
  rw [P.movePoint hz] at h
  change P.place (Y : Set X) (g ∘ knots z) = _ at h
  rw [eg] at h
  exact h.trans (by simp [evalWord])

private def LeastAt (Y : Set X) (S : Set Shape) (J : Set (Cell X)) (P : Pattern X)
    (b : Base Y) : Prop :=
  ∀ Q, Admissible S J Q → b ∈ Q.stratum Y → P.cost ≤ Q.cost

private def Selected (Y : Set X) (S : Set Shape) (J : Set (Cell X)) (P : Pattern X) : Prop :=
  Admissible S J P ∧ ∃ b ∈ P.stratum Y, b ≠ 0 ∧ LeastAt Y S J P b

private theorem leastEverywhere (hj : Sealed J) {P : Pattern X} (hp : Selected (Y : Set X) S J P)
    {z : Simplex P.n} (hz : z ∉ Faces P.n) :
    P.value (Y : Set X) z ≠ 0 ∧ LeastAt (Y : Set X) S J P (P.value (Y : Set X) z) := by
  obtain ⟨_,b,⟨z',hz',rfl⟩,hne,hmin⟩ := hp
  refine ⟨fun h => hne (actsZero Y hz h z'),?_⟩
  rintro Q hq ⟨w,hw,he⟩
  obtain ⟨g,hg,eg⟩ := actsBetween hz z'
  have h := transport Y (P := P) (Q := Q) hz hw he.symm hg
  rw [eg] at h
  obtain ⟨R,hr,hb,hle,_⟩ := retile hj (Y : Set X) hq (g ∘ knots w)
    (by simp [knotsFirst,hg.1]) (by simp [knotsLast,hg.2.1])
    (fun i => hg.2.2 _ (knotsBound w i))
  rw [← h] at hb
  exact (hmin R hr hb).trans hle

private theorem requiredKnots (hj : Sealed J) {P Q : Pattern X} (hp : Selected (Y : Set X) S J P)
    {z : Simplex P.n} {w : Simplex Q.n} (hz : z ∉ Faces P.n) (hw : w ∉ Faces Q.n)
    (he : P.value (Y : Set X) z = Q.value (Y : Set X) w) : range (knots z) ⊆ range (knots w) := by
  classical
  rintro _ ⟨i,rfl⟩
  by_contra h
  let g : ℝ → ℝ := fun t => if t = knots z i then -1 else t
  have fix (j) : g (knots w j) = knots w j := if_neg (fun e => h ⟨j,e⟩)
  have hg : Acts g := by
    refine ⟨?_,?_,?_⟩
    · simpa only [knotsFirst] using fix 0
    · simpa only [knotsLast] using fix (Fin.last _)
    · intro t ht
      unfold g
      split
      · norm_num
      · exact ht
  have e := transport Y (P := P) (Q := Q) hz hw he hg
  rw [show g ∘ knots w = knots w from funext fix] at e
  obtain ⟨R,hr,hb,_,hinj⟩ := retile hj (Y : Set X) hp.1 (g ∘ knots z)
    (by simp [knotsFirst,hg.1]) (by simp [knotsLast,hg.2.1])
    (fun j => hg.2.2 _ (knotsBound z j))
  have e' : P.place (Y : Set X) (g ∘ knots z) = P.value (Y : Set X) z := e.trans he.symm
  rw [e'] at hb
  have inj := hinj ((leastEverywhere Y hj hp hz).2 R hr hb)
  have ei : i = 0 := inj (by
    change g (knots z i) = g (knots z 0)
    rw [knotsFirst,hg.1]
    simp [g])
  exact h ⟨0,by rw [ei,knotsFirst,knotsFirst]⟩

private theorem transferKnots {n m : ℕ} (e : n = m)
    {z t : Simplex n} {w : Simplex m} (hz : z ∉ Faces n) (ht : t ∉ Faces n)
    (hw : w ∉ Faces m) (he : range (knots z) = range (knots w))
    {g : ℝ → ℝ} (eg : g ∘ knots z = knots t) :
    ∃ u : Simplex m, u ∉ Faces m ∧ g ∘ knots w = knots u := by
  subst m
  rw [← knotsUnique hz hw he]
  exact ⟨t,ht,eg⟩

private theorem uniqueZ (hj : Sealed J) {P : Pattern X} (hp : Selected (Y : Set X) S J P) :
    InjOn (P.value (Y : Set X)) (Faces P.n)ᶜ := by
  intro z hz w hw he
  exact knotsUnique hz hw (Subset.antisymm
    (requiredKnots Y hj hp hz hw he) (requiredKnots Y hj hp hw hz he.symm))

private theorem sameStratum (hj : Sealed J) {P Q : Pattern X}
    (hp : Selected (Y : Set X) S J P) (hq : Selected (Y : Set X) S J Q)
    {b : Base (Y : Set X)} (h : b ∈ P.stratum (Y : Set X)) (k : b ∈ Q.stratum (Y : Set X)) :
    P.stratum (Y : Set X) ⊆ Q.stratum (Y : Set X) := by
  obtain ⟨z,hz,rfl⟩ := h
  obtain ⟨w,hw,e⟩ := k
  have he := Subset.antisymm (requiredKnots Y hj hp hz hw e.symm)
    (requiredKnots Y hj hq hw hz e)
  have hc := congrArg Set.ncard he
  rw [Set.ncard_range_of_injective ((knotsStrict z).mpr hz).injective,
    Set.ncard_range_of_injective ((knotsStrict w).mpr hw).injective,
    Nat.card_fin,Nat.card_fin] at hc
  have hn : P.n = Q.n := by omega
  rintro _ ⟨t,ht,rfl⟩
  obtain ⟨g,hg,eg⟩ := actsBetween (show z ∉ Faces P.n from hz) t
  have eq := transport Y (P := P) (Q := Q) hz hw e.symm hg
  rw [eg] at eq
  suffices ∃ u : Simplex Q.n, u ∉ Faces Q.n ∧ g ∘ knots w = knots u by
    obtain ⟨u,hu,eu⟩ := this
    rw [eu] at eq
    exact ⟨u,hu,eq.symm⟩
  exact transferKnots hn hz ht hw he eg

private def Family (Y : Set X) (S : Set Shape) (J : Set (Cell X)) :=
  (fun P : Pattern X => P.stratum Y) '' {P | Selected Y S J P}

omit [T2Space X] in
private theorem chooseBest (hs : S.Finite) (hj : J.Finite) {Y : Set X}
    {P : Pattern X} (hp : Admissible S J P) {b : Base Y} (hb : b ∈ P.stratum Y) (hn : b ≠ 0) :
    ∃ Q, Selected Y S J Q ∧ b ∈ Q.stratum Y ∧ Q.cost ≤ P.cost := by
  let M := {Q : Pattern X | Admissible S J Q ∧ b ∈ Q.stratum Y}
  have hfin : M.Finite := (finiteAdmissible hs hj).subset (fun _ h => h.1)
  obtain ⟨Q,⟨ha,hq⟩,hm⟩ := Set.Finite.exists_minimalFor Pattern.cost M hfin ⟨P,hp,hb⟩
  have hl : LeastAt Y S J Q b := fun R hr he => le_of_not_gt fun h =>
    h.not_ge (hm (show R ∈ M from ⟨hr,he⟩) h.le)
  exact ⟨Q,⟨ha,b,hq,hn,hl⟩,hq,hl P hp hb⟩

omit [T2Space X] in
private theorem faceLower (hs : S.Finite) (hj : J.Finite) (hseal : Sealed J)
    {P : Pattern X} (hp : Admissible S J P)
    {z : Simplex P.n} (hz : z ∈ Faces P.n) (hne : P.value (Y : Set X) z ≠ 0) :
    ∃ Q, Selected (Y : Set X) S J Q ∧ P.value (Y : Set X) z ∈ Q.stratum (Y : Set X) ∧ Q.cost < P.cost := by
  obtain ⟨R,hr,hb,hl,hi⟩ := retile hseal (Y : Set X) hp (knots z) (knotsFirst _) (knotsLast _) (knotsBound _)
  obtain ⟨Q,hq,hm,hc⟩ := chooseBest hs hj hr hb hne
  refine ⟨Q,hq,hm,hc.trans_lt (lt_of_le_of_ne hl ?_)⟩
  intro e
  exact (knotsStrict z).mp ((knotsMono z).strictMono_of_injective (hi e.ge)) hz

private theorem buildStrata : Stratified (Y : Set X) := by
  classical
  intro K hk
  let p := project (Y : Set X)
  have hq : IsQuotientMap p := QuotientAddGroup.isQuotientMap_mk _
  have hn : Stable (Y : Set X) p.ker := by
    unfold p project
    rw [QuotientAddGroup.ker_mk']
    exact stableGenerated _
  have hw := hq.comp wordQuot
  have hy := CWComplex.Subcomplex.closed Y
  obtain ⟨C,S,hC,hs,represent⟩ := compactWords hy hn hw hk
  obtain ⟨J,hj,hseal,hsub⟩ := finiteCarrier hC
  let F := Family (Y : Set X) S J
  have hf : F.Finite :=
    ((finiteAdmissible hs hj).subset (show {P | Selected (Y : Set X) S J P} ⊆ _ from
      fun _ h => h.1)).image _
  have rep (T : Set (Base (Y : Set X))) (ht : T ∈ F) : ∃ P : Pattern X, Selected (Y : Set X) S J P ∧ P.stratum (Y : Set X) = T := ht
  let rank := fun T : Set (Base (Y : Set X)) => if h : T ∈ F then (rep T h).choose.cost else 0
  have hrank (P : Pattern X) (hp : Selected (Y : Set X) S J P) : rank (P.stratum (Y : Set X)) = P.cost := by
    have ht : P.stratum (Y : Set X) ∈ F := ⟨P,hp,rfl⟩
    unfold rank
    rw [dif_pos ht]
    let Q := (rep _ ht).choose
    obtain ⟨hq,he⟩ : Selected (Y : Set X) S J Q ∧ Q.stratum (Y : Set X) = P.stratum (Y : Set X) := (rep _ ht).choose_spec
    obtain ⟨b,hb,_,hm⟩ := hp.2
    obtain ⟨d,hd,_,hl⟩ := hq.2
    exact le_antisymm (hl P hp.1 (he ▸ hd)) (hm Q hq.1 (he.symm ▸ hb))
  refine ⟨F,rank,hf,?_,?_,?_,?_⟩
  · intro b hb
    by_cases e : b = 0
    · exact Or.inl e
    obtain ⟨s,h,x,hx,hb'⟩ := represent b hb
    obtain ⟨P,hp,_,_,z,hz,he⟩ := recode s h x (fun i => hsub (hx i))
    have hmem : b ∈ P.stratum (Y : Set X) := ⟨z,hz,(he (Y : Set X)).trans hb'⟩
    obtain ⟨Q,hQ,hbQ,_⟩ := chooseBest hs hj hp hmem e
    exact Or.inr (mem_sUnion.mpr ⟨Q.stratum (Y : Set X),⟨Q,hQ,rfl⟩,hbQ⟩)
  · rintro _ ⟨P,hp,rfl⟩ ⟨z,hz,he⟩
    exact (leastEverywhere Y hseal hp hz).1 he
  · rintro _ ⟨P,hp,rfl⟩ _ ⟨Q,hQ,rfl⟩ hne
    apply Set.disjoint_left.mpr
    intro b hb hb'
    exact hne (Subset.antisymm (sameStratum Y hseal hp hQ hb hb')
      (sameStratum Y hseal hQ hp hb' hb))
  · rintro _ ⟨P,hp,rfl⟩
    apply wordPiece hy hn hw P.s.2 P.point P.cont _ (uniqueZ Y hseal hp)
    intro z hz
    by_cases h : P.value (Y : Set X) z = 0
    · exact Or.inl h
    obtain ⟨Q,hQ,hb,hl⟩ := faceLower Y hs hj hseal hp.1 hz h
    refine Or.inr (mem_iUnion₂.mpr ⟨Q.stratum (Y : Set X),⟨⟨Q,hQ,rfl⟩,?_⟩,hb⟩)
    rwa [hrank Q hQ,hrank P hp]
end

end OMA.S_mo_369344

open OMA.S_mo_369344 in
theorem OMA.solution : type_of% @OMA.S_mo_369344.main := by
  intro X t h c Y
  exact serreOfStrata Y (buildStrata Y)
