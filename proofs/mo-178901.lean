import OMAStatements.S_mo_178901
import Mathlib.Tactic

namespace OMA.Mo178901Proof

open OMA.S_mo_178901

universe u

private theorem quot_exact {X : Sort*} {R : X → X → Prop}
    (hR : Equivalence R) {a b : X} (h : Quot.mk R a = Quot.mk R b) : R a b := by
  let s : Setoid X := ⟨R, hR⟩
  exact @Quotient.exact X s a b h

private theorem coh_exact (C : CochainComplex.{u}) (n : ℕ) {a b : Cocycle C n}
    (h : cohomologyMk C n a = cohomologyMk C n b) : Cohomologous C n a b := by
  apply quot_exact _ h
  constructor
  · intro x
    change IsCoboundary C n (x.val - x.val)
    rw [sub_self]
    cases n with
    | zero => rfl
    | succ n => exact ⟨0, map_zero _⟩
  · intro x y hxy
    change IsCoboundary C n (y.val - x.val)
    rw [← neg_sub]
    cases n with
    | zero => exact neg_eq_zero.mpr hxy
    | succ n =>
      obtain ⟨w, hw⟩ := hxy
      exact ⟨-w, by rw [map_neg, hw]⟩
  · intro x y z hxy hyz
    change IsCoboundary C n (x.val - z.val)
    rw [← sub_add_sub_cancel x.val y.val z.val]
    cases n with
    | zero =>
      change (x.val - y.val) + (y.val - z.val) = 0
      rw [show x.val - y.val = 0 from hxy, show y.val - z.val = 0 from hyz, add_zero]
    | succ n =>
      obtain ⟨w, hw⟩ := hxy
      obtain ⟨v, hv⟩ := hyz
      exact ⟨w + v, by rw [map_add, hw, hv]⟩

private theorem dec_abut (C : CochainComplex.{u}) (F : CochainFiltration C)
    (p : ℤ) (n : ℕ) (c : Cohomology C n) :
    abutmentFiltration C (decFiltration C F) p n c ↔
      abutmentFiltration C F (p + (n : ℤ)) n c := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz.1, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, ⟨hz, by rw [show C.d n z.val = 0 from z.property]; exact F.zero_mem _ _⟩, rfl⟩

private theorem dec_bij (C : CochainComplex.{u}) (F : CochainFiltration C)
    (r : ℕ) (hr : 1 ≤ r) (p : ℤ) (n : ℕ) :
    Function.Bijective (decSpectralPageMap C F r hr p n) := by
  let P := p + (n : ℤ)
  have cyc (x : C.obj n) : IsSpectralCycle C F (r + 1) P n x →
      IsSpectralCycle C (decFiltration C F) r p n x := by
    intro hx
    refine ⟨⟨hx.1, F.antitone (by dsimp [P]; omega) hx.2⟩, ?_⟩
    refine ⟨?_, ?_⟩
    · convert hx.2 using 1 <;> dsimp [P] <;> omega
    · rw [C.d_comp_d]
      exact F.zero_mem _ _
  let inv : SpectralPage C F (r + 1) P n → SpectralPage C (decFiltration C F) r p n :=
    Quot.lift (fun x : SpectralCycle C F (r + 1) P n => spectralMk _ _ _ _ _ ⟨x.val, cyc x.val x.property⟩)
      (fun x y h => Quot.sound (by
        have hd : F.mem (P + ((r + 1 : ℕ) : ℤ)) (n + 1) (C.d n (x.val - y.val)) := by
          rw [map_sub, sub_eq_add_neg]
          exact F.add_mem x.property.2 (F.neg_mem y.property.2)
        cases n with
        | zero =>
          change F.mem (P + 1) 0 (x.val - y.val) at h
          refine ⟨?_, F.antitone (by dsimp [P]; omega) hd⟩
          change F.mem ((p + 1) + (0 : ℤ)) 0 (x.val - y.val)
          simpa [P] using h
        | succ m =>
          obtain ⟨a, w, ha, hw, he⟩ := h
          have hd' : C.d (m + 1) (x.val - y.val) = C.d (m + 1) a := by
            rw [he, map_add, C.d_comp_d, add_zero]
          rw [hd'] at hd
          have hw' : F.mem P (m + 1) (C.d m w) := by
            have hh : C.d m w = (x.val - y.val) - a := by
              rw [he, add_comm a, add_sub_cancel_right]
            rw [hh, sub_eq_add_neg (x.val - y.val)]
            exact F.add_mem (by
              rw [sub_eq_add_neg]
              exact F.add_mem x.property.1 (F.neg_mem y.property.1))
              (F.neg_mem (F.antitone (by omega) ha))
          refine ⟨a, w, ⟨?_, F.antitone (by dsimp [P]; omega) hd⟩,
            ⟨?_, F.antitone (by dsimp [P]; omega) hw'⟩, he⟩
          · convert ha using 1 <;> dsimp [P] <;> omega
          · convert hw using 1 <;> dsimp [P] <;> omega))
  exact ⟨Function.LeftInverse.injective
    (show Function.LeftInverse inv (decSpectralPageMap C F r hr p n) from fun a => Quot.inductionOn a (fun _ => rfl)),
    Function.RightInverse.surjective
      (show Function.RightInverse inv (decSpectralPageMap C F r hr p n) from fun a => Quot.inductionOn a (fun _ => rfl))⟩

private theorem np_zero {G : Type u} [AddCommGroup G] (i : ℕ) :
    negPow i (0 : G) = 0 := by
  simp [negPow]

private theorem np_map {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    (i : ℕ) (f : G →+ H) (x : G) :
    f (negPow i x) = negPow i (f x) := by
  unfold negPow
  split_ifs <;> simp

private theorem np_np {G : Type u} [AddCommGroup G] (i : ℕ) (x : G) :
    negPow i (negPow i x) = x := by
  unfold negPow
  split_ifs <;> simp

private theorem diff_h (A : Bicomplex.{u}) {n : ℕ} (x : TotObj A n) (i j : ℕ)
    (h : i + j = n)
    (hz : ∀ l : ℕ, ∀ e : i + 1 + l = n, l + 1 = j → x (i + 1) l e = 0) :
    totDiff A n x (i + 1) j (by omega) = A.dh i j (x i j h) := by
  cases j with
  | zero => rfl
  | succ j =>
    change A.dh i (j + 1) (x i (j + 1) _) +
      negPow (i + 1) (A.dv (i + 1) j (x (i + 1) j _)) = _
    rw [hz j _ rfl, map_zero, np_zero, add_zero]

private theorem diff_v (A : Bicomplex.{u}) {n : ℕ} (x : TotObj A n) (i j : ℕ)
    (h : i + j = n)
    (hz : ∀ l : ℕ, ∀ e : l + (j + 1) = n, l + 1 = i → x l (j + 1) e = 0) :
    totDiff A n x i (j + 1) (by omega) = negPow i (A.dv i j (x i j h)) := by
  cases i with
  | zero => rfl
  | succ i =>
    change A.dh i (j + 1) (x i (j + 1) _) +
      negPow (i + 1) (A.dv (i + 1) j (x (i + 1) j _)) = _
    rw [hz i _ rfl, map_zero, zero_add]

private theorem dec_components (A : Bicomplex.{u}) (k : ℤ) (n : ℕ) (x : TotObj A n) :
    (decFiltration (totalComplex A) (secondFiltration A)).mem (-k) n x ↔
      ∀ i j (h : i + j = n),
        ((i : ℤ) = k → A.dh i j (x i j h) = 0) ∧ (k < (i : ℤ) → x i j h = 0) := by
  constructor
  · intro hx i j h
    refine ⟨?_, fun hi => hx.1 i j h (by omega)⟩
    intro hi
    have hd := hx.2 (i + 1) j (by omega) (by omega)
    change totDiff A n x (i + 1) j _ = 0 at hd
    rw [diff_h A x i j h (fun l e hl => hx.1 (i + 1) l e (by omega))] at hd
    exact hd
  · intro hx
    refine ⟨fun i j h hj => (hx i j h).2 (by omega), ?_⟩
    intro i j h hj
    have hi : k < (i : ℤ) := by omega
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j =>
        change A.dv 0 j (x 0 j _) = 0
        rw [(hx 0 j _).2 hi, map_zero]
    | succ i =>
      have hh : A.dh i j (x i j (by omega)) = 0 := by
        by_cases he : (i : ℤ) = k
        · exact (hx i j _).1 he
        · rw [(hx i j _).2 (by omega), map_zero]
      change totDiff A n x (i + 1) j _ = 0
      rw [diff_h A x i j (by omega) (fun l e _ => (hx (i + 1) l e).2 hi), hh]

private theorem canon_image (A : Bicomplex.{u}) (k : ℤ) (n : ℕ) (x : TotObj A n) :
    (decFiltration (totalComplex A) (secondFiltration A)).mem (-k) n x ↔
      ∃ y : TotObj (canonTruncBicomplex A k) n,
        (totalComplexMap (canonTruncIncl A k)).f n y = x := by
  rw [dec_components]
  constructor
  · intro h
    exact ⟨fun i j e => ⟨x i j e, h i j e⟩, rfl⟩
  · rintro ⟨y, rfl⟩ i j e
    exact (y i j e).property

private theorem total_inj {A B : Bicomplex.{u}} (φ : BicomplexMap A B)
    (hφ : ∀ i j, Function.Injective (φ.f i j)) (n : ℕ) :
    Function.Injective ((totalComplexMap φ).f n) := by
  intro x y he
  funext i j e
  exact hφ i j (congrFun (congrFun (congrFun he i) j) e)

private theorem abut_image {C D : CochainComplex.{u}} (φ : CochainMap D C)
    (F : CochainFiltration C) (p : ℤ) (n : ℕ) (c : Cohomology C n)
    (hi : Function.Injective (φ.f (n + 1)))
    (hr : ∀ x, F.mem p n x ↔ ∃ y, φ.f n y = x) :
    abutmentFiltration C F p n c ↔ ∃ c', cohomologyMap φ n c' = c := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨y, hy⟩ := (hr z.val).mp hz
    refine ⟨cohomologyMk D n ⟨y, hi ?_⟩, ?_⟩
    · rw [φ.comm, hy, map_zero]
      exact z.property
    · exact congrArg (cohomologyMk C n) (Subtype.ext hy)
  · rintro ⟨c', hc'⟩
    induction c' using Quot.inductionOn with
    | _ y =>
      refine ⟨⟨φ.f n y.val, ?_⟩, (hr _).mpr ⟨y.val, rfl⟩, hc'⟩
      change C.d n (φ.f n y.val) = 0
      rw [← φ.comm, show D.d n y.val = 0 from y.property, map_zero]

private theorem canon_abut (A : Bicomplex.{u}) (p : ℤ) (n : ℕ)
    (c : Cohomology (totalComplex A) n) :
    abutmentFiltration (totalComplex A) (secondFiltration A) p n c ↔
      ∃ c' : Cohomology (totalComplex (canonTruncBicomplex A ((n : ℤ) - p))) n,
        cohomologyMap (totalComplexMap (canonTruncIncl A ((n : ℤ) - p))) n c' = c := by
  have h := dec_abut (totalComplex A) (secondFiltration A) (-((n : ℤ) - p)) n c
  rw [show -((n : ℤ) - p) + (n : ℤ) = p by omega] at h
  rw [← h]
  exact abut_image _ _ _ _ _ (total_inj _ (fun _ _ _ _ h => Subtype.ext h) _) (canon_image A _ n)

private theorem total_range {A B : Bicomplex.{u}} (φ : BicomplexMap A B)
    {n : ℕ} (x : TotObj B n) :
    (∃ y : TotObj A n, (totalComplexMap φ).f n y = x) ↔
      ∀ i j (h : i + j = n), ∃ y, φ.f i j y = x i j h := by
  classical
  constructor
  · rintro ⟨y, rfl⟩ i j h
    exact ⟨y i j h, rfl⟩
  · intro h
    refine ⟨fun i j e => Classical.choose (h i j e), ?_⟩
    funext i j e
    exact Classical.choose_spec (h i j e)

private theorem functor_comp {G H J : Type u} [AddCommGroup G] [AddCommGroup H] [AddCommGroup J]
    (T : AdditiveFunctor.{u}) (g : H →+ J) (f : G →+ H) (x : T.obj G) :
    T.map g (T.map f x) = T.map (g.comp f) x := (T.map_comp g f x).symm

private theorem functor_zero_comp {G H J : Type u} [AddCommGroup G] [AddCommGroup H]
    [AddCommGroup J] (T : AdditiveFunctor.{u}) (g : H →+ J) (f : G →+ H)
    (h : ∀ x, g (f x) = 0) (x : T.obj G) : T.map g (T.map f x) = 0 := by
  rw [functor_comp, show g.comp f = 0 from AddMonoidHom.ext h]
  exact T.map_zero x

private theorem functor_id_comp {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    (T : AdditiveFunctor.{u}) (g : H →+ G) (f : G →+ H)
    (h : ∀ x, g (f x) = x) (x : T.obj G) : T.map g (T.map f x) = x := by
  rw [functor_comp, show g.comp f = AddMonoidHom.id G from AddMonoidHom.ext h]
  exact T.map_id x

private theorem functor_split {G H J : Type u} [AddCommGroup G] [AddCommGroup H]
    [AddCommGroup J] (T : AdditiveFunctor.{u}) (f : H →+ G) (g : G →+ H)
    (d : G →+ J) (s : J →+ G) (h : ∀ x, f (g x) + s (d x) = x) (x : T.obj G) :
    T.map f (T.map g x) + T.map s (T.map d x) = x := by
  rw [functor_comp, functor_comp, ← T.map_add,
    show addHom (f.comp g) (s.comp d) = AddMonoidHom.id G from AddMonoidHom.ext h]
  exact T.map_id x

private theorem mapped_naive (A : Bicomplex.{u}) (T : AdditiveFunctor.{u}) (p : ℤ) (i j : ℕ) :
    ∃ g : T.obj (A.obj i j) →+ T.obj (NaiveTruncObj A p i j),
      (∀ y, g (T.map ((naiveTruncIncl A p).f i j) y) = y) ∧
      ∀ x, ((i : ℤ) < p → x = 0) ↔ ∃ y, T.map ((naiveTruncIncl A p).f i j) y = x := by
  let f := (naiveTruncIncl A p).f i j
  by_cases hi : (i : ℤ) < p
  · have hf : ∀ y, f y = 0 := fun y => y.property hi
    have hz : ∀ y : T.obj (NaiveTruncObj A p i j), y = 0 := by
      intro y
      have hh : AddMonoidHom.id (NaiveTruncObj A p i j) = 0 :=
        AddMonoidHom.ext (fun x => Subtype.ext (hf x))
      exact (T.map_id y).symm.trans (hh ▸ T.map_zero y)
    refine ⟨0, fun y => (hz y).symm, fun x => ?_⟩
    constructor
    · intro h
      exact ⟨0, (map_zero _).trans (h hi).symm⟩
    · rintro ⟨y, rfl⟩ _
      exact (congrArg (T.map f) (hz y)).trans (map_zero (T.map f))
  · let g : A.obj i j →+ NaiveTruncObj A p i j :=
      { toFun := fun x => ⟨x, fun h => (hi h).elim⟩
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    refine ⟨T.map g, fun y => functor_id_comp T g f (fun _ => rfl) y, fun x => ?_⟩
    exact ⟨fun _ => ⟨T.map g x, functor_id_comp T f g (fun _ => rfl) x⟩,
      fun _ h => (hi h).elim⟩

private theorem mapped_canon {K : CochainComplex.{u}} (CE : CartanEilenbergResolution K)
    (T : AdditiveFunctor.{u}) (k : ℤ) (i j : ℕ) :
    ∃ g : T.obj (CE.L.obj i j) →+ T.obj (CanonTruncObj CE.L k i j),
      (∀ y, g (T.map ((canonTruncIncl CE.L k).f i j) y) = y) ∧
      ∀ x, (((i : ℤ) = k → T.map (CE.L.dh i j) x = 0) ∧ (k < (i : ℤ) → x = 0)) ↔
        ∃ y, T.map ((canonTruncIncl CE.L k).f i j) y = x := by
  let f := (canonTruncIncl CE.L k).f i j
  by_cases hi : k < (i : ℤ)
  · have hf : ∀ y, f y = 0 := fun y => y.property.2 hi
    have hz : ∀ y : T.obj (CanonTruncObj CE.L k i j), y = 0 := by
      intro y
      have hh : AddMonoidHom.id (CanonTruncObj CE.L k i j) = 0 :=
        AddMonoidHom.ext (fun x => Subtype.ext (hf x))
      exact (T.map_id y).symm.trans (hh ▸ T.map_zero y)
    refine ⟨0, fun y => (hz y).symm, fun x => ?_⟩
    constructor
    · intro h
      exact ⟨0, (map_zero _).trans (h.2 hi).symm⟩
    · rintro ⟨y, rfl⟩
      exact ⟨fun h => (by omega : False).elim, fun _ => by exact (congrArg (T.map f) (hz y)).trans (map_zero (T.map f))⟩
  · by_cases he : (i : ℤ) = k
    · let g : CE.L.obj i j →+ CanonTruncObj CE.L k i j :=
        { toFun := fun x => ⟨(CE.splitRetract i j x).val,
            fun _ => (CE.splitRetract i j x).property, fun h => (hi h).elim⟩
          map_zero' := Subtype.ext (congrArg (fun z : HorizCocycle CE.L i j => z.val) (map_zero (CE.splitRetract i j)))
          map_add' := fun x y => Subtype.ext (congrArg (fun z : HorizCocycle CE.L i j => z.val) (map_add (CE.splitRetract i j) x y)) }
      have hgf (y : CanonTruncObj CE.L k i j) : g (f y) = y :=
        Subtype.ext (congrArg (fun z : HorizCocycle CE.L i j => z.val) (CE.retract_incl i j ⟨y.val, y.property.1 he⟩))
      refine ⟨T.map g, fun y => functor_id_comp T g f hgf y, fun x => ?_⟩
      constructor
      · intro hx
        have h := functor_split T f g (CE.L.dh i j) (CE.splitSection i j) (CE.split_decomp i j) x
        rw [hx.1 he, map_zero, add_zero] at h
        exact ⟨T.map g x, h⟩
      · rintro ⟨y, rfl⟩
        exact ⟨fun _ => functor_zero_comp T (CE.L.dh i j) f (fun z => z.property.1 he) y,
          fun h => (hi h).elim⟩
    · let g : CE.L.obj i j →+ CanonTruncObj CE.L k i j :=
        { toFun := fun x => ⟨x, fun h => (he h).elim, fun h => (hi h).elim⟩
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      exact ⟨T.map g, fun y => functor_id_comp T g f (fun _ => rfl) y,
        fun x => ⟨fun _ => ⟨T.map g x, functor_id_comp T f g (fun _ => rfl) x⟩,
          fun _ => ⟨fun h => (he h).elim, fun h => (hi h).elim⟩⟩⟩

private theorem mapped_naive_abut (A : Bicomplex.{u}) (T : AdditiveFunctor.{u}) (p : ℤ)
    (n : ℕ) (c : Cohomology (totalComplex (mapBicomplex T A)) n) :
    abutmentFiltration _ (firstFiltration (mapBicomplex T A)) p n c ↔
      ∃ c', cohomologyMap (totalComplexMap (mapBicomplexMap T (naiveTruncIncl A p))) n c' = c := by
  apply abut_image
  · apply total_inj
    intro i j
    obtain ⟨g, hg, _⟩ := mapped_naive A T p i j
    exact (show Function.LeftInverse g _ from hg).injective
  · intro x
    change (firstFiltration (mapBicomplex T A)).mem p n x ↔
      ∃ y : TotObj (mapBicomplex T (naiveTruncBicomplex A p)) n,
        (totalComplexMap (mapBicomplexMap T (naiveTruncIncl A p))).f n y = x
    refine Iff.trans ?_ (total_range _ x).symm
    exact ⟨fun h i j e => (Classical.choose_spec (mapped_naive A T p i j)).2 _ |>.mp (h i j e),
      fun h i j e => (Classical.choose_spec (mapped_naive A T p i j)).2 _ |>.mpr (h i j e)⟩

private theorem mapped_canon_abut {K : CochainComplex.{u}} (CE : CartanEilenbergResolution K)
    (T : AdditiveFunctor.{u}) (p : ℤ) (n : ℕ) (c : Cohomology (totalComplex (mapBicomplex T CE.L)) n) :
    abutmentFiltration _ (secondFiltration (mapBicomplex T CE.L)) p n c ↔
      ∃ c', cohomologyMap (totalComplexMap
        (mapBicomplexMap T (canonTruncIncl CE.L ((n : ℤ) - p)))) n c' = c := by
  let A := mapBicomplex T CE.L
  let k := (n : ℤ) - p
  have h := dec_abut (totalComplex A) (secondFiltration A) (-k) n c
  rw [show -k + (n : ℤ) = p by dsimp [k]; omega] at h
  rw [← h]
  apply abut_image
  · apply total_inj
    intro i j
    obtain ⟨g, hg, _⟩ := mapped_canon CE T k i j
    exact (show Function.LeftInverse g _ from hg).injective
  · intro x
    change (decFiltration (totalComplex A) (secondFiltration A)).mem (-k) n x ↔
      ∃ y : TotObj (mapBicomplex T (canonTruncBicomplex CE.L k)) n,
        (totalComplexMap (mapBicomplexMap T (canonTruncIncl CE.L k))).f n y = x
    refine (dec_components A k n x).trans (Iff.trans ?_ (total_range _ x).symm)
    exact ⟨fun h i j e => (Classical.choose_spec (mapped_canon CE T k i j)).2 _ |>.mp (h i j e),
      fun h i j e => (Classical.choose_spec (mapped_canon CE T k i j)).2 _ |>.mpr (h i j e)⟩

private def rowInc (A : Bicomplex.{u}) (i j : ℕ) : HorizCocycle A i j →+ A.obj i j where
  toFun := Subtype.val
  map_zero' := rfl
  map_add' _ _ := rfl

private def rowQuot (A : Bicomplex.{u}) (i j : ℕ) :
    HorizCocycle A i j →+ Cohomology (horizRow A j) i where
  toFun := cohomologyMk (horizRow A j) i
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem ce_degree {K : CochainComplex.{u}} (CE : CartanEilenbergResolution K)
    (T : AdditiveFunctor.{u}) (q j : ℕ) :
    Function.Bijective ((ceHorizCohomMap CE T q).f j) := by
  let A := CE.L
  let B := mapBicomplex T A
  let inc := rowInc A q j
  let π := rowQuot A q j
  let R := CE.splitRetract q j
  let s := CE.cohomSection q j
  let P := π.comp R
  have hs : ∀ c, P (s c) = c := by
    intro c
    let z : HorizCocycle A q j := ⟨s c, CE.cohomSection_dh q j c⟩
    change π (R z.val) = c
    rw [CE.retract_incl]
    exact CE.cohomSection_right_inv q j c
  have ha (x : Cocycle (horizRow B j) q) :
      T.map inc (T.map R x.val) = x.val := by
    have h := functor_split T inc R (A.dh q j) (CE.splitSection q j) (CE.split_decomp q j) x.val
    have hx : T.map (A.dh q j) x.val = 0 := x.property
    rw [hx, map_zero, add_zero] at h
    exact h
  let inv : Cohomology (horizRow B j) q → T.obj (Cohomology (horizRow A j) q) :=
    Quot.lift (fun x : Cocycle (horizRow B j) q => T.map P x.val) (fun x y h => by
      apply eq_of_sub_eq_zero
      refine (map_sub (T.map P) x.val y.val).symm.trans ?_
      cases q with
      | zero =>
        change x.val - y.val = 0 at h
        rw [h]
        exact map_zero (T.map P)
      | succ q =>
        obtain ⟨w, hw⟩ := h
        change T.map (A.dh q j) w = x.val - y.val at hw
        rw [← hw]
        apply functor_zero_comp
        intro a
        let z : HorizCocycle A (q + 1) j := ⟨A.dh q j a, A.dh_dh q j a⟩
        change π (R z.val) = 0
        rw [CE.retract_incl]
        apply Quot.sound
        exact ⟨a, (sub_zero _).symm⟩)
  constructor
  · apply Function.LeftInverse.injective (g := inv)
    intro x
    exact functor_id_comp T P s hs x
  · intro c
    induction c using Quot.inductionOn with
    | _ x =>
      refine ⟨T.map P x.val, ?_⟩
      change cohomologyMk (horizRow B j) q ⟨T.map s (T.map P x.val), _⟩ =
        cohomologyMk (horizRow B j) q x
      have hh : T.map P x.val = T.map π (T.map R x.val) := T.map_comp _ _ _
      cases q with
      | zero =>
        have he : inc = s.comp π := by
          ext z
          have hz := coh_exact (horizRow A j) 0 (CE.cohomSection_right_inv 0 j (π z))
          exact (eq_of_sub_eq_zero (show s (π z) - z.val = 0 from hz)).symm
        apply congrArg (cohomologyMk (horizRow B j) 0)
        apply Subtype.ext
        change T.map s (T.map P x.val) = x.val
        rw [hh, functor_comp, ← he]
        exact ha x
      | succ q =>
        let t := CE.cohom_split_coboundary q j
        have he : inc = addHom (s.comp π) ((A.dh q j).comp t) :=
          AddMonoidHom.ext (CE.cohom_split_eq q j)
        have h := ha x
        rw [he, T.map_add, T.map_comp, T.map_comp, ← hh] at h
        apply Quot.sound
        refine ⟨-T.map t (T.map R x.val), ?_⟩
        change T.map (A.dh q j) (-T.map t (T.map R x.val)) = T.map s (T.map P x.val) - (show T.obj (A.obj (q + 1) j) from x.val)
        rw [map_neg]
        exact (sub_add_cancel_left _ _).symm.trans (congrArg (fun z => T.map s (T.map P x.val) - z) h)

private theorem cohom_bij {C D : CochainComplex.{u}} (φ : CochainMap C D)
    (hφ : ∀ n, Function.Bijective (φ.f n)) (n : ℕ) :
    Function.Bijective (cohomologyMap φ n) := by
  have liftZ (z : Cocycle D n) : ∃ w : Cocycle C n, φ.f n w.val = z.val := by
    obtain ⟨w, hw⟩ := (hφ n).2 z.val
    refine ⟨⟨w, (hφ (n + 1)).1 ?_⟩, hw⟩
    rw [φ.comm, hw, map_zero]
    exact z.property
  constructor
  · intro a b hab
    revert hab
    refine Quot.inductionOn a (fun x => Quot.inductionOn b (fun y h => ?_))
    have hh := coh_exact D n h
    apply Quot.sound
    cases n with
    | zero =>
      change φ.f 0 x.val - φ.f 0 y.val = 0 at hh
      exact sub_eq_zero.mpr ((hφ 0).1 (eq_of_sub_eq_zero hh))
    | succ n =>
      obtain ⟨w, hw⟩ := hh
      obtain ⟨v, hv⟩ := (hφ n).2 w
      refine ⟨v, (hφ (n + 1)).1 ?_⟩
      rw [φ.comm, hv, map_sub]
      exact hw
  · intro y
    refine Quot.inductionOn y (fun z => ?_)
    obtain ⟨w, hw⟩ := liftZ z
    exact ⟨cohomologyMk C n w, congrArg (cohomologyMk D n) (Subtype.ext hw)⟩

private def spot (A : Bicomplex.{u}) (i j : ℕ) (x : A.obj i j) : TotObj A (i + j) :=
  fun a b _ => if h : a = i ∧ b = j then h.1.symm ▸ h.2.symm ▸ x else 0

private theorem spot_at (A : Bicomplex.{u}) (i j : ℕ) (x : A.obj i j) :
    spot A i j x i j rfl = x := by
  simp [spot]

private theorem spot_off (A : Bicomplex.{u}) {i j : ℕ} (x : A.obj i j)
    {a b : ℕ} (e : a + b = i + j) (h : b ≠ j) : spot A i j x a b e = 0 := by
  simp [spot, h]

private theorem diff_before (A : Bicomplex.{u}) {n b : ℕ} (x : TotObj A n)
    (hx : (secondFiltration A).mem (b : ℤ) n x) :
    (secondFiltration A).mem (b : ℤ) (n + 1) (totDiff A n x) :=
  (secondFiltration A).d_mem hx

private theorem diff_edge (A : Bicomplex.{u}) {n b : ℕ} (x : TotObj A n)
    (hx : (secondFiltration A).mem (b : ℤ) n x)
    (i : ℕ) (e : i + b = n + 1)
    (hh : ∀ a (h : a + b = n), a + 1 = i → A.dh a b (x a b h) = 0) :
    totDiff A n x i b e = 0 := by
  cases i with
  | zero =>
    cases b with
    | zero => omega
    | succ b =>
      change A.dv 0 b (x 0 b _) = 0
      rw [hx 0 b _ (by omega), map_zero]
  | succ i =>
    exact (diff_h A x i b (by omega) (fun l h hl => hx (i + 1) l h (by omega))).trans (hh i _ rfl)

private theorem diff_next (A : Bicomplex.{u}) {n : ℕ} (x : TotObj A n)
    (a b : ℕ) (h : a + b = n) :
    totDiff A n x a (b + 1) (by omega) =
      (match a, h with
       | 0, _ => 0
       | a + 1, h => A.dh a (b + 1) (x a (b + 1) (by omega))) +
        negPow a (A.dv a b (x a b h)) := by
  cases a with
  | zero => exact (zero_add _).symm
  | succ a => rfl

private theorem edge_cycle (A : Bicomplex.{u}) (p q : ℕ)
    (x : SpectralCycle (totalComplex A) (secondFiltration A) 2 (p : ℤ) (q + p)) :
    A.dh q p (x.val q p rfl) = 0 := by
  have hd := x.property.2 (q + 1) p (by omega) (by omega)
  exact (diff_h A x.val q p rfl (fun l e hl => x.property.1 (q + 1) l e (by omega))).symm.trans hd

private theorem e2_read (A : Bicomplex.{u}) (p q : ℕ)
    (x : SpectralCycle (totalComplex A) (secondFiltration A) 2 (p : ℤ) (q + p)) :
    ∃ z : Cocycle (horizCohomComplex A q) p,
      z.val = cohomologyMk (horizRow A p) q ⟨x.val q p rfl, edge_cycle A p q x⟩ ∧
      secondSpectralE2Map A p q (spectralMk _ _ _ _ _ x) = cohomologyMk _ _ z := by
  have h : IsCocycle (horizCohomComplex A q) p
      (cohomologyMk (horizRow A p) q ⟨x.val q p rfl, edge_cycle A p q x⟩) := by
    change cohomologyMk (horizRow A (p + 1)) q ⟨A.dv q p (x.val q p rfl), _⟩ =
      cohomologyMk (horizRow A (p + 1)) q ⟨0, map_zero _⟩
    apply Quot.sound
    have hd := x.property.2 q (p + 1) (by omega) (by omega)
    change totDiff A (q + p) x.val q (p + 1) _ = 0 at hd
    rw [diff_next A x.val q p rfl] at hd
    cases q with
    | zero =>
      change (0 : A.obj 0 (p + 1)) + A.dv 0 p (x.val 0 p _) = 0 at hd
      change A.dv 0 p (x.val 0 p _) - 0 = 0
      simpa only [zero_add, sub_zero] using hd
    | succ q =>
      change A.dh q (p + 1) (x.val q (p + 1) _) +
        negPow (q + 1) (A.dv (q + 1) p (x.val (q + 1) p _)) = 0 at hd
      refine ⟨negPow (q + 1) (-x.val q (p + 1) (by omega)), ?_⟩
      change A.dh q (p + 1) (negPow (q + 1) (-x.val q (p + 1) _)) =
        A.dv (q + 1) p (x.val (q + 1) p _) - 0
      rw [np_map, map_neg, sub_zero, show -A.dh q (p + 1) (x.val q (p + 1) _) =
        negPow (q + 1) (A.dv (q + 1) p (x.val (q + 1) p _)) by
          exact (eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hd)).symm, np_np]
  exact ⟨⟨_, h⟩, rfl, rfl⟩


private def pairObj (A : Bicomplex.{u}) (q p : ℕ) (u : A.obj q p)
    (v : ∀ l, l + 1 = q → A.obj l (p + 1)) : TotObj A (q + p) :=
  fun i j h => if e : j = p + 1 then e.symm ▸ v i (by omega) else spot A q p u i j h

private theorem pair_at (A : Bicomplex.{u}) (q p : ℕ) (u : A.obj q p) (v) :
    pairObj A q p u v q p rfl = u := by
  unfold pairObj
  rw [dif_neg (by omega)]
  exact spot_at A q p u

private theorem pair_next (A : Bicomplex.{u}) (q p : ℕ) (u : A.obj q p) (v)
    (l : ℕ) (h : l + 1 = q) :
    pairObj A q p u v l (p + 1) (by omega) = v l h := by
  simp [pairObj]

private theorem pair_mem (A : Bicomplex.{u}) (q p : ℕ) (u : A.obj q p) (v) :
    (secondFiltration A).mem (p : ℤ) (q + p) (pairObj A q p u v) := by
  intro i j e hj
  unfold pairObj
  rw [dif_neg (by omega)]
  exact spot_off A u e (by omega)

private theorem pair_edge (A : Bicomplex.{u}) (q p : ℕ) (u : A.obj q p) (v)
    (hu : A.dh q p u = 0) (i : ℕ) (e : i + p = q + p + 1) :
    totDiff A (q + p) (pairObj A q p u v) i p e = 0 := by
  apply diff_edge A _ (pair_mem A q p u v)
  intro a ha _
  have ea : a = q := by omega
  subst a
  exact (congrArg (A.dh q p) (pair_at A q p u v)).trans hu

private theorem pair_diff_next (A : Bicomplex.{u}) (q p : ℕ) (u : A.obj q p) (v) :
    totDiff A (q + p) (pairObj A q p u v) q (p + 1) (by omega) =
      (match q, v with
       | 0, _ => 0
       | l + 1, v => A.dh l (p + 1) (v l rfl)) +
        negPow q (A.dv q p u) := by
  rw [diff_next A _ q p rfl, pair_at]
  cases q with
  | zero => rfl
  | succ q =>
    change A.dh q (p + 1) (pairObj A (q + 1) p u v q (p + 1) _) +
      negPow (q + 1) (A.dv (q + 1) p u) = _
    rw [pair_next A (q + 1) p u v q rfl]

private theorem e2_surj (A : Bicomplex.{u}) (p q : ℕ) :
    Function.Surjective (secondSpectralE2Map A p q) := by
  intro c
  refine Quot.inductionOn c (fun z => ?_)
  have rep : ∃ u : Cocycle (horizRow A p) q, cohomologyMk _ _ u = z.val :=
    Quot.inductionOn z.val (fun x => ⟨x, rfl⟩)
  obtain ⟨u, hu⟩ := rep
  have hd : (horizCohomComplex A q).d p (cohomologyMk _ _ u) = 0 := by
    rw [hu]
    exact z.property
  let U : A.obj q p := u.val
  have hb : IsCoboundary (horizRow A (p + 1)) q (A.dv q p U - (0 : A.obj q (p + 1))) :=
    coh_exact (horizRow A (p + 1)) q hd
  have ex : ∃ v : ∀ l, l + 1 = q → A.obj l (p + 1),
      totDiff A (q + p) (pairObj A q p U v) q (p + 1) (by omega) = 0 := by
    cases q with
    | zero =>
      refine ⟨fun l h => (by omega : False).elim, ?_⟩
      rw [pair_diff_next]
      change (0 : A.obj 0 (p + 1)) + A.dv 0 p U = 0
      change A.dv 0 p U - 0 = 0 at hb
      exact (zero_add _).trans (by simpa only [sub_zero] using hb)
    | succ q =>
      obtain ⟨w, hw⟩ := hb
      change A.obj q (p + 1) at w
      change A.dh q (p + 1) w = _ at hw
      have hw' : A.dh q (p + 1) w = A.dv (q + 1) p U := hw.trans (sub_zero _)
      refine ⟨fun l h => (show q = l by omega) ▸ (-negPow (q + 1) w), ?_⟩
      rw [pair_diff_next]
      change A.dh q (p + 1) (-negPow (q + 1) w) + negPow (q + 1) (A.dv (q + 1) p U) = 0
      rw [map_neg, np_map, hw', neg_add_cancel]
  obtain ⟨v, hv⟩ := ex
  let x : SpectralCycle (totalComplex A) (secondFiltration A) 2 (p : ℤ) (q + p) :=
    ⟨pairObj A q p u.val v, pair_mem A q p U v, by
      intro i j e hj
      change totDiff A (q + p) (pairObj A q p u.val v) i j e = 0
      rcases lt_trichotomy j p with h | he | h
      · exact diff_before A _ (pair_mem A q p u.val v) i j e (by omega)
      · subst j
        exact pair_edge A q p U v u.property i e
      · have ej : j = p + 1 := by omega
        subst j
        have ei : i = q := by omega
        subst i
        exact hv⟩
  obtain ⟨y, hy, hm⟩ := e2_read A p q x
  refine ⟨spectralMk _ _ _ _ _ x, hm.trans (congrArg (cohomologyMk _ _) (Subtype.ext ?_))⟩
  exact hy.trans ((congrArg (cohomologyMk _ _) (Subtype.ext (pair_at A q p U v))).trans hu)

private theorem boundary_from (A : Bicomplex.{u}) (m p : ℕ) (x : TotObj A (m + 1))
    (w : TotObj A m)
    (hw : (secondFiltration A).mem ((p : ℤ) - 2 + 1) m w)
    (he : ∀ i j (e : i + j = m + 1), j ≤ p → totDiff A m w i j e = x i j e) :
    IsSpectralBoundary (totalComplex A) (secondFiltration A) 2 (p : ℤ) (m + 1) x := by
  refine ⟨x - totDiff A m w, w, ?_, hw, ?_⟩
  · intro i j e hj
    change x i j e - totDiff A m w i j e = 0
    rw [he i j e (by omega), sub_self]
  · exact (sub_add_cancel x (totDiff A m w)).symm

private theorem e2_boundary_zero (A : Bicomplex.{u}) (q : ℕ) (x : TotObj A (q + 0))
    (h : IsCoboundary (horizRow A 0) q (x q 0 rfl)) :
    IsSpectralBoundary (totalComplex A) (secondFiltration A) 2 0 (q + 0) x := by
  cases q with
  | zero =>
    intro i j e _
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst i
    subst j
    exact h
  | succ q =>
    obtain ⟨w, hw⟩ := h
    apply boundary_from A q 0 x (spot A q 0 w)
    · intro i j e hj
      omega
    · intro i j e hj
      have hj' : j = 0 := by omega
      subst j
      have hi : i = q + 1 := by omega
      subst i
      change A.dh q 0 (spot A q 0 w q 0 rfl) = x (q + 1) 0 rfl
      exact (congrArg (A.dh q 0) (spot_at A q 0 w)).trans hw

private theorem e2_boundary_succ (A : Bicomplex.{u}) (q p : ℕ)
    (x : SpectralCycle (totalComplex A) (secondFiltration A) 2 ((p + 1 : ℕ) : ℤ) (q + (p + 1)))
    (t : Cocycle (horizRow A p) q)
    (h : IsCoboundary (horizRow A (p + 1)) q
      (A.dv q p t.val - x.val q (p + 1) rfl)) :
    IsSpectralBoundary (totalComplex A) (secondFiltration A) 2 ((p + 1 : ℕ) : ℤ)
      (q + (p + 1)) x.val := by
  let T0 : A.obj q p := t.val
  let X0 : A.obj q (p + 1) := x.val q (p + 1) rfl
  change IsCoboundary (horizRow A (p + 1)) q (A.dv q p T0 - X0) at h
  let u := negPow q T0
  have hu : A.dh q p u = 0 := by
    change A.dh q p (negPow q T0) = 0
    rw [np_map, show A.dh q p T0 = 0 from t.property, np_zero]
  have hv : negPow q (A.dv q p u) = A.dv q p T0 := by
    change negPow q (A.dv q p (negPow q T0)) = A.dv q p T0
    rw [np_map, np_np]
  have ex : ∃ v : ∀ l, l + 1 = q → A.obj l (p + 1),
      totDiff A (q + p) (pairObj A q p u v) q (p + 1) (by omega) = X0 := by
    cases q with
    | zero =>
      refine ⟨fun l hl => (by omega : False).elim, ?_⟩
      exact (pair_diff_next A 0 p u _).trans ((zero_add _).trans (hv.trans (eq_of_sub_eq_zero h)))
    | succ q =>
      obtain ⟨w, hw⟩ := h
      change A.obj q (p + 1) at w
      change A.dh q (p + 1) w = _ at hw
      refine ⟨fun l hl => (show q = l by omega) ▸ (-w), ?_⟩
      refine (pair_diff_next A (q + 1) p u _).trans ?_
      change A.dh q (p + 1) (-w) + negPow (q + 1) (A.dv (q + 1) p u) = X0
      rw [map_neg, hw, hv]
      abel
  obtain ⟨v, hve⟩ := ex
  apply boundary_from A (q + p) (p + 1) x.val (pairObj A q p u v)
  · intro i j e hj
    exact pair_mem A q p u v i j e (by omega)
  · intro i j e hj
    rcases lt_trichotomy j p with hlt | heq | hgt
    · exact (diff_before A _ (pair_mem A q p u v) i j e (by omega)).trans
        (x.property.1 i j e (by omega)).symm
    · subst j
      exact (pair_edge A q p u v hu i e).trans (x.property.1 i p e (by omega)).symm
    · have hje : j = p + 1 := by omega
      subst j
      have hie : i = q := by omega
      subst i
      exact hve

private theorem e2_inj (A : Bicomplex.{u}) (p q : ℕ) :
    Function.Injective (secondSpectralE2Map A p q) := by
  let f := secondSpectralE2Map A p q
  suffices ker : ∀ a, f a = 0 → a = 0 by
    intro a b hab
    apply eq_of_sub_eq_zero
    apply ker
    rw [map_sub, hab, sub_self]
  intro a
  refine Quot.inductionOn a (fun x hx => ?_)
  obtain ⟨z, hz, hm⟩ := e2_read A p q x
  have hh : cohomologyMk (horizCohomComplex A q) p z = 0 := hm.symm.trans hx
  have hb : IsCoboundary (horizCohomComplex A q) p
      (z.val - 0) := coh_exact _ _ hh
  apply Quot.sound
  change IsSpectralBoundary (totalComplex A) (secondFiltration A) 2 (p : ℤ)
    (q + p) (x.val - 0)
  rw [sub_zero]
  cases p with
  | zero =>
    have h0 : cohomologyMk (horizRow A 0) q ⟨x.val q 0 rfl, edge_cycle A 0 q x⟩ = 0 :=
      hz.symm.trans (eq_of_sub_eq_zero hb)
    have h1 : IsCoboundary (horizRow A 0) q (x.val q 0 rfl - (0 : A.obj q 0)) :=
      coh_exact _ _ h0
    exact e2_boundary_zero A q x.val (by simpa only [sub_zero] using h1)
  | succ p =>
    obtain ⟨b, hb⟩ := hb
    induction b using Quot.inductionOn with
    | _ t =>
      have h0 : cohomologyMk (horizRow A (p + 1)) q ⟨A.dv q p t.val, by
          change A.dh q (p + 1) (A.dv q p t.val) = 0
          exact (A.dh_dv q p t.val).trans ((congrArg (A.dv (q + 1) p) t.property).trans (map_zero _))⟩ =
          cohomologyMk (horizRow A (p + 1)) q ⟨x.val q (p + 1) rfl, edge_cycle A (p + 1) q x⟩ :=
        hb.trans ((sub_zero _).trans hz)
      exact e2_boundary_succ A q p x t (coh_exact _ _ h0)

end OMA.Mo178901Proof

open OMA.Mo178901Proof in
theorem OMA.solution : type_of% @OMA.S_mo_178901.main :=
  ⟨dec_abut, dec_bij, canon_image, canon_abut,
    fun _ CE => mapped_naive_abut CE.L,
    fun _ CE => mapped_canon_abut CE,
    fun A p q => ⟨e2_inj A p q, e2_surj A p q⟩,
    fun _ CE T p q => cohom_bij _ (ce_degree CE T q) p⟩
