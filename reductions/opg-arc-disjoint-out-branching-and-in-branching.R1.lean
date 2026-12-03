import OMAStatements.S_opg_arc_disjoint_out_branching_and_in_branching

namespace OMA.R_opg_arc_disjoint_out_branching_and_in_branching_R1

open OMA.S_opg_arc_disjoint_out_branching_and_in_branching

private def steps {V : Type*} (R : V → V → Prop) (u : V) : ℕ → V → Prop
  | 0, v => u = v
  | n + 1, v => ∃ w, steps R u n w ∧ R w v

theorem liftOut {V : Type} (D : Digraph V) (u : V) (A : Set (V × V))
    (sub : ∀ p ∈ A, D.Adj p.1 p.2)
    (reach : ∀ v, Relation.ReflTransGen (fun x y => (x,y) ∈ A) u v) :
    ∃ B ⊆ A, IsOutBranching D u B := by
  classical
  let R : V → V → Prop := fun x y => (x,y) ∈ A
  have available (v : V) : ∃ n, steps R u n v := by
    induction reach v with
    | refl => exact ⟨0, rfl⟩
    | tail _ h ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, _, hn, h⟩
  let dist (v : V) := Nat.find (available v)
  have distSpec (v : V) : steps R u (dist v) v := Nat.find_spec (available v)
  have pred (v : V) (hv : v ≠ u) : ∃ w, R w v ∧ dist w < dist v := by
    have hh := distSpec v
    cases eq : dist v with
    | zero =>
      rw [eq] at hh
      exact (hv hh.symm).elim
    | succ n =>
      rw [eq] at hh
      obtain ⟨w, hn, ha⟩ := hh
      refine ⟨w, ha, ?_⟩
      have hw : dist w ≤ n := Nat.find_min' (available w) hn
      omega
  let p (v : V) : V := if h : v ≠ u then Classical.choose (pred v h) else u
  have ps {v : V} (h : v ≠ u) : R (p v) v ∧ dist (p v) < dist v := by
    simp only [p, dif_pos h]
    exact Classical.choose_spec (pred v h)
  let B : Set (V × V) := {e | e.2 ≠ u ∧ e.1 = p e.2}
  have hBA : B ⊆ A := by
    rintro ⟨a,b⟩ ⟨hb, ha⟩
    change a = p b at ha
    subst a
    exact (ps hb).1
  refine ⟨B, hBA, ?_, ?_, ?_, ?_⟩
  · exact fun e he => sub e (hBA he)
  · exact fun a ha => ha.1 rfl
  · intro v hv
    exact ⟨p v, ⟨hv, rfl⟩, fun _ h => h.2⟩
  · have aux : ∀ n v, dist v = n → Relation.ReflTransGen (fun x y => (x,y) ∈ B) u v := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro v eq
        by_cases hv : v = u
        · subst v
          exact .refl
        · exact .tail (ih (dist (p v)) (eq ▸ (ps hv).2) (p v) rfl) ⟨hv, rfl⟩
    exact fun v => aux (dist v) v rfl


theorem liftIn {V : Type} (D : Digraph V) (v : V) (A : Set (V × V))
    (sub : ∀ p ∈ A, D.Adj p.1 p.2)
    (reach : ∀ u, Relation.ReflTransGen (fun x y => (x,y) ∈ A) u v) :
    ∃ B ⊆ A, IsInBranching D v B := by
  let D' : Digraph V := ⟨fun x y => D.Adj y x⟩
  let A' : Set (V × V) := Prod.swap ⁻¹' A
  have hsub : ∀ p ∈ A', D'.Adj p.1 p.2 := fun p hp => sub p.swap hp
  have hreach (u : V) : Relation.ReflTransGen (fun x y => (x,y) ∈ A') v u :=
    (Relation.reflTransGen_swap).mpr (reach u)
  obtain ⟨B', hB', hD', hr', hp', hpath'⟩ := liftOut D' v A' hsub hreach
  let B : Set (V × V) := Prod.swap ⁻¹' B'
  exact ⟨B, fun e he => hB' he, fun e he => hD' e.swap he, hr',
    hp', fun u => Relation.reflTransGen_swap.mp (hpath' u)⟩

theorem project {W V : Type} (E : Digraph W) (D : Digraph V) (f : W → V)
    (onto : Function.Surjective f)
    (mapArc : ∀ x y, E.Adj x y → f x = f y ∨ D.Adj (f x) (f y))
    (uniqueArc : ∀ x y x' y', E.Adj x y → E.Adj x' y' → f x ≠ f y →
      f x = f x' → f y = f y' → x = x' ∧ y = y')
    (u v : W) (B C : Set (W × W)) (hb : IsOutBranching E u B)
    (hc : IsInBranching E v C) (hbc : Disjoint B C) :
    ∃ A I : Set (V × V), IsOutBranching D (f u) A ∧ IsInBranching D (f v) I ∧ Disjoint A I := by
  classical
  let pushed (J : Set (W × W)) : Set (V × V) :=
    {e | e.1 ≠ e.2 ∧ ∃ x y, (x,y) ∈ J ∧ f x = e.1 ∧ f y = e.2}
  have hsub (J : Set (W × W)) (hJ : ∀ e ∈ J, E.Adj e.1 e.2) :
      ∀ e ∈ pushed J, D.Adj e.1 e.2 := by
    rintro ⟨a,b⟩ ⟨he, x, y, hxy, rfl, rfl⟩
    exact (mapArc x y (hJ (x,y) hxy)).resolve_left he
  have hreach (J : Set (W × W)) {a b : W}
      (h : Relation.ReflTransGen (fun x y => (x,y) ∈ J) a b) :
      Relation.ReflTransGen (fun x y => (x,y) ∈ pushed J) (f a) (f b) := by
    induction h with
    | refl => exact .refl
    | @tail z w h hw hi =>
      by_cases eq : f z = f w
      · simpa only [eq] using hi
      · exact .tail hi ⟨eq, z, w, hw, rfl, rfl⟩
  obtain ⟨A, ha, hA⟩ := liftOut D (f u) (pushed B) (hsub B hb.1) (fun x => by
    obtain ⟨w, rfl⟩ := onto x
    exact hreach B (hb.2.2.2 w))
  obtain ⟨I, hi, hI⟩ := liftIn D (f v) (pushed C) (hsub C hc.1) (fun x => by
    obtain ⟨w, rfl⟩ := onto x
    exact hreach C (hc.2.2.2 w))
  refine ⟨A, I, hA, hI, Set.disjoint_left.mpr ?_⟩
  rintro e hae hie
  obtain ⟨hneq, x, y, hxy, hx, hy⟩ := ha hae
  obtain ⟨_, x', y', hxy', hx', hy'⟩ := hi hie
  have hne : f x ≠ f y := by simpa only [hx,hy] using hneq
  obtain ⟨rfl,rfl⟩ := uniqueArc x y x' y' (hb.1 (x,y) hxy) (hc.1 (x',y') hxy')
    hne (hx.trans hx'.symm) (hy.trans hy'.symm)
  exact Set.disjoint_left.mp hbc hxy hxy'


private theorem outsideImage {X Y : Type*} [Fintype X] [DecidableEq Y]
    (f : X → Y) (inj : Function.Injective f) (U : Finset Y)
    (small : U.card < Fintype.card X) : ∃ x, f x ∉ U := by
  classical
  by_contra! h
  have sub : Finset.univ.image f ⊆ U := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    exact h x
  have bound := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj, Finset.card_univ] at bound
  omega

private theorem allAfter {m : ℕ} [NeZero m] {a : ZMod m} {P : ZMod m → Prop}
    (first : P a) (next : ∀ i, P i → P (i+1)) : ∀ j, P j := by
  intro j
  have aux (n : ℕ) : P (a + n) := by
    induction n with
    | zero => simpa using first
    | succ n ih => simpa only [Nat.cast_succ, ← add_assoc] using next _ ih
  have eq : ((j-a).val : ZMod m) = j - a := ZMod.natCast_zmod_val _
  convert aux (j-a).val using 1
  rw [eq]
  abel

theorem fiber {m k : ℕ} [NeZero m] (T : Finset ((ZMod m × Fin k) × (ZMod m × Fin k)))
    (hsmall : T.card < k) (hperiod : T.card < m) :
    ∀ s t : ZMod m × Fin k,
      Relation.ReflTransGen (fun x y => y.1 = x.1 + 1 ∧ (x,y) ∉ T) s t := by
  classical
  intro s t
  let R : (ZMod m × Fin k) → (ZMod m × Fin k) → Prop :=
    fun x y => y.1 = x.1 + 1 ∧ (x,y) ∉ T
  change Relation.ReflTransGen R s t
  obtain ⟨clean, hclean⟩ := outsideImage (fun i : ZMod m => i) (fun _ _ h => h)
    (T.image fun p => p.1.1) (by
      exact (Finset.card_image_le.trans_lt hperiod).trans_eq (ZMod.card m).symm)
  have any (i : ZMod m) : ∃ x : Fin k, Relation.ReflTransGen R s (i,x) := by
    apply allAfter (a := s.1) (P := fun j => ∃ x : Fin k, Relation.ReflTransGen R s (j,x))
    · exact ⟨s.2, by cases s; exact .refl⟩
    · intro j hj
      obtain ⟨x, hx⟩ := hj
      obtain ⟨y, hy⟩ := outsideImage (fun y : Fin k => ((j,x),(j+1,y)))
        (fun _ _ h => congrArg (fun p => p.2.2) h) T (by simpa using hsmall)
      exact ⟨y, .tail hx ⟨rfl, hy⟩⟩
  obtain ⟨x, hx⟩ := any clean
  suffices h : ∀ i (y : Fin k), Relation.ReflTransGen R s (i,y) from h t.1 t.2
  apply allAfter (a := clean+1) (P := fun i => ∀ y : Fin k, Relation.ReflTransGen R s (i,y))
  · intro y
    apply Relation.ReflTransGen.tail hx
    exact ⟨rfl, fun he => hclean (Finset.mem_image.mpr ⟨_, he, rfl⟩)⟩
  · intro j hj y
    obtain ⟨z, hz⟩ := outsideImage (fun z : Fin k => ((j,z),(j+1,y)))
      (fun _ _ h => congrArg (fun p => p.1.2) h) T (by simpa using hsmall)
    exact .tail (hj z) ⟨rfl,hz⟩


private abbrev Lift (V : Type) (m k : ℕ) := V × (ZMod m × Fin k)

private def layeredLift {V : Type} (D : Digraph V) {m k : ℕ}
    (port : Fin k) (label : V × V → ZMod m) : Digraph (Lift V m k) where
  Adj x y := y.2.1 = x.2.1 + 1 ∧
    (x.1 = y.1 ∨ (D.Adj x.1 y.1 ∧ x.2.1 = label (x.1,y.1) ∧ x.2.2 = port ∧ y.2.2 = port))

private theorem strongLift {V : Type} (D : Digraph V) {m k : ℕ} [NeZero m]
    (port : Fin k) (label : V × V → ZMod m) (hkm : k ≤ m) (hD : IsArcStrong D k) :
    IsArcStrong (layeredLift D port label) k := by
  classical
  intro T hT x y
  let E := layeredLift D port label
  let R := fun x y : Lift V m k => E.Adj x y ∧ (x,y) ∉ T
  change Relation.ReflTransGen R x y
  let Q := T.image (fun (p : Lift V m k × Lift V m k) => (p.1.2,p.2.2))
  have localPath (a : V) (s t : ZMod m × Fin k) :
      Relation.ReflTransGen R (a,s) (a,t) := by
    have hh := fiber Q (Finset.card_image_le.trans_lt hT)
      ((Finset.card_image_le.trans_lt hT).trans_le hkm) s t
    induction hh with
    | refl => exact .refl
    | @tail c d _ hh ih =>
      exact .tail ih ⟨⟨hh.1, Or.inl rfl⟩, fun h => hh.2
        (Finset.mem_image.mpr ⟨_, h, rfl⟩)⟩
  let T' := T.image (fun (p : Lift V m k × Lift V m k) => (p.1.1,p.2.1))
  have hwalk := hD T' (Finset.card_image_le.trans_lt hT) x.1 y.1
  let rep : V → Lift V m k := fun a => (a, 0, port)
  have hmap {a b : V} (hh : Relation.ReflTransGen (fun c d => D.Adj c d ∧ (c,d) ∉ T') a b) :
      Relation.ReflTransGen R (rep a) (rep b) := by
    induction hh with
    | refl => exact .refl
    | @tail c d _ hcd ih =>
      let i := label (c,d)
      have one : R (c,i,port) (d,i+1,port) :=
        ⟨⟨rfl, Or.inr ⟨hcd.1,rfl,rfl,rfl⟩⟩, fun h => hcd.2 (Finset.mem_image.mpr ⟨_,h,rfl⟩)⟩
      exact ih.trans (((localPath c (0,port) (i,port)).tail one).trans
        (localPath d (i+1,port) (0,port)))
  exact (localPath x.1 x.2 (0,port)).trans ((hmap hwalk).trans
    (localPath y.1 (0,port) y.2))


private lemma degreeBounds {X : Type*} [Fintype X] {k : ℕ} {S : Set X}
    (f : Fin k → X) (hf : Function.Injective f) (sub : Set.range f ⊆ S)
    (small : (S \ Set.range f).Subsingleton) : k ≤ S.ncard ∧ S.ncard ≤ k + 1 := by
  have card : (Set.range f).ncard = k := by
    rw [Set.ncard_range_of_injective hf, Nat.card_eq_fintype_card, Fintype.card_fin]
  have le := Set.ncard_le_one_iff_subsingleton.mpr small
  have decomp := Set.ncard_sdiff_add_ncard_of_subset sub
  omega

private lemma outBounds {V : Type} [Fintype V] (D : Digraph V) {m k : ℕ} [NeZero m]
    (port : Fin k) (label : V × V → ZMod m) (inj : Function.Injective label)
    (x : Lift V m k) :
    let S := {y | (layeredLift D port label).Adj x y}
    k ≤ S.ncard ∧ S.ncard ≤ k + 1 := by
  dsimp only
  let f : Fin k → Lift V m k := fun t => (x.1, x.2.1+1, t)
  apply degreeBounds f (fun _ _ h => congrArg (fun p => p.2.2) h)
  · rintro y ⟨q, rfl⟩
    exact ⟨rfl, Or.inl rfl⟩
  · rintro y ⟨⟨hy, hxy | ⟨_, cy, _, py⟩⟩, hfy⟩ z ⟨⟨hz, hxz | ⟨_, cz, _, pz⟩⟩, hfz⟩
    · exact (hfy ⟨y.2.2, Prod.ext hxy (Prod.ext hy.symm rfl)⟩).elim
    · exact (hfy ⟨y.2.2, Prod.ext hxy (Prod.ext hy.symm rfl)⟩).elim
    · exact (hfz ⟨z.2.2, Prod.ext hxz (Prod.ext hz.symm rfl)⟩).elim
    · exact Prod.ext (congrArg Prod.snd (inj (cy.symm.trans cz)))
        (Prod.ext (hy.trans hz.symm) (py.trans pz.symm))

private lemma inBounds {V : Type} [Fintype V] (D : Digraph V) {m k : ℕ} [NeZero m]
    (port : Fin k) (label : V × V → ZMod m) (inj : Function.Injective label)
    (x : Lift V m k) :
    let S := {y | (layeredLift D port label).Adj y x}
    k ≤ S.ncard ∧ S.ncard ≤ k + 1 := by
  dsimp only
  let f : Fin k → Lift V m k := fun t => (x.1, x.2.1-1, t)
  apply degreeBounds f (fun _ _ h => congrArg (fun p => p.2.2) h)
  · rintro y ⟨q, rfl⟩
    exact ⟨(sub_add_cancel _ _).symm, Or.inl rfl⟩
  · rintro y ⟨⟨hy, hxy | ⟨_, cy, py, _⟩⟩, hfy⟩ z ⟨⟨hz, hxz | ⟨_, cz, pz, _⟩⟩, hfz⟩
    · exact (hfy ⟨y.2.2, Prod.ext hxy.symm (Prod.ext (sub_eq_of_eq_add hy) rfl)⟩).elim
    · exact (hfy ⟨y.2.2, Prod.ext hxy.symm (Prod.ext (sub_eq_of_eq_add hy) rfl)⟩).elim
    · exact (hfz ⟨z.2.2, Prod.ext hxz.symm (Prod.ext (sub_eq_of_eq_add hz) rfl)⟩).elim
    · have same : y.2.1 = z.2.1 := add_right_cancel (hy.symm.trans hz)
      have samePair : (y.1,x.1) = (z.1,x.1) := inj (cy.symm.trans (same.trans cz))
      have sameFiber : y.1 = z.1 := congrArg (fun p : V × V => p.1) samePair
      exact Prod.ext sameFiber (Prod.ext same (py.trans pz.symm))

private lemma totalDegreeBound {V : Type} [Fintype V] (D : Digraph V) {m k : ℕ} [NeZero m]
    (port : Fin k) (label : V × V → ZMod m) (inj : Function.Injective label)
    (parity : ZMod m →+* ZMod 2) (evenLabels : ∀ p, parity (label p) = 0)
    (x : Lift V m k) :
    let E := layeredLift D port label
    {y | E.Adj x y}.ncard + {y | E.Adj y x}.ncard ≤ 2 * k + 1 := by
  dsimp only
  by_cases xa : parity x.2.1 = 0
  · have noIn : ∀ y, (layeredLift D port label).Adj y x → y.1 = x.1 := by
      rintro y ⟨next, same | ⟨_, z, _, _⟩⟩
      · exact same
      · have next' := congrArg parity next
        rw [map_add, map_one, z, evenLabels, zero_add, xa] at next'
        exact (zero_ne_one next').elim
    let f : Fin k → Lift V m k := fun t => (x.1, x.2.1-1, t)
    have sub : {y | (layeredLift D port label).Adj y x} ⊆ Set.range f := by
      intro y hy
      exact ⟨y.2.2, Prod.ext (noIn y hy).symm
        (Prod.ext (sub_eq_of_eq_add hy.1) rfl)⟩
    have bound := Set.ncard_le_ncard sub
    rw [Set.ncard_range_of_injective (show Function.Injective f from
      fun _ _ h => congrArg (fun p => p.2.2) h), Nat.card_eq_fintype_card, Fintype.card_fin] at bound
    have est := (outBounds D port label inj x).2
    omega
  · have noOut : ∀ y, (layeredLift D port label).Adj x y → x.1 = y.1 := by
      rintro y ⟨_, same | ⟨_, z, _, _⟩⟩
      · exact same
      · exact (xa ((congrArg parity z).trans (evenLabels _))).elim
    let f : Fin k → Lift V m k := fun t => (x.1, x.2.1+1, t)
    have sub : {y | (layeredLift D port label).Adj x y} ⊆ Set.range f := by
      intro y hy
      exact ⟨y.2.2, Prod.ext (noOut y hy) (Prod.ext hy.1.symm rfl)⟩
    have bound := Set.ncard_le_ncard sub
    rw [Set.ncard_range_of_injective (show Function.Injective f from
      fun _ _ h => congrArg (fun p => p.2.2) h), Nat.card_eq_fintype_card, Fintype.card_fin] at bound
    have est := (inBounds D port label inj x).2
    omega


/-- Threshold restricted to almost regular cyclically layered digraphs. -/
private def LayeredThreshold (L : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∀ (V : Type) [Fintype V] (D : Digraph V), IsArcStrong D k →
    (∃ (m : ℕ) (label : V → ZMod m),
      4 ≤ m ∧ L ≤ m ∧ k ≤ m ∧ Even m ∧
      ∀ x y, D.Adj x y → label y = label x + 1) →
    (∀ x, let d := {y | D.Adj x y}.ncard; k ≤ d ∧ d ≤ k + 1) →
    (∀ x, let d := {y | D.Adj y x}.ncard; k ≤ d ∧ d ≤ k + 1) →
    (∀ x, {y | D.Adj x y}.ncard + {y | D.Adj y x}.ncard ≤ 2 * k + 1) →
    ∀ u v : V, ∃ B C : Set (V × V), IsOutBranching D u B ∧ IsInBranching D v C ∧ Disjoint B C

private theorem equivalent (L : ℕ) : LayeredThreshold L ↔
    (type_of% @OMA.S_opg_arc_disjoint_out_branching_and_in_branching.main) := by
  classical
  constructor
  · rintro ⟨k, hk, hs⟩
    refine ⟨k, ?_⟩
    intro V _ D hsD u v
    let count := Fintype.card (V × V)
    let m := 2 * (k + count + L + 2)
    have hm : 0 < m := by dsimp [m]; omega
    let neZero : NeZero m := ⟨hm.ne'⟩
    let port : Fin k := ⟨0, hk⟩
    let index := Fintype.equivFin (V × V)
    let label (p : V × V) : ZMod m := ((2 * (index p).val : ℕ) : ZMod m)
    have labelInj : Function.Injective label := by
      intro a b eq
      apply index.injective
      apply Fin.ext
      have aa := (index a).isLt
      have bb := (index b).isLt
      change ((2 * (index a).val : ℕ) : ZMod m) = ((2 * (index b).val : ℕ) : ZMod m) at eq
      rw [ZMod.natCast_eq_natCast_iff',
        Nat.mod_eq_of_lt (show 2 * (index a).val < m by dsimp [m,count]; omega),
        Nat.mod_eq_of_lt (show 2 * (index b).val < m by dsimp [m,count]; omega)] at eq
      omega
    let E := layeredLift D port label
    have hfour : 4 ≤ m := by dsimp [m]; omega
    have hL : L ≤ m := by dsimp [m]; omega
    have hkm : k ≤ m := by dsimp [m]; omega
    have hmdiv : 2 ∣ m := dvd_mul_right _ _
    let parity : ZMod m →+* ZMod 2 := ZMod.castHom hmdiv _
    have evenLabels (p : V × V) : parity (label p) = 0 := by
      dsimp only [label]
      rw [map_natCast]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_right _ _)
    obtain ⟨B,C,hB,hC,hBC⟩ := hs (Lift V m k) E (strongLift D port label hkm hsD)
      ⟨m, fun x => x.2.1, hfour, hL, hkm, ⟨k + count + L + 2, by dsimp [m]; omega⟩,
       fun x y hxy => hxy.1⟩
      (outBounds D port label labelInj) (inBounds D port label labelInj)
      (totalDegreeBound D port label labelInj parity evenLabels) (u,0,port) (v,0,port)
    apply project E D Prod.fst (fun x => ⟨(x,0,port),rfl⟩) ?_ ?_ (u,0,port) (v,0,port)
      B C hB hC hBC
    · rintro x y ⟨_, h | ⟨a, _, _, _⟩⟩
      · exact Or.inl h
      · exact Or.inr a
    · rintro x y x' y' ⟨xy, h | ⟨_, ax, bx, byy⟩⟩ ⟨xy', h' | ⟨_, ax', bx', by'⟩⟩ ne e f
      · exact (ne h).elim
      · exact (ne h).elim
      · exact (ne (e.trans (h'.trans f.symm))).elim
      · have sameLabel := congrArg label (Prod.ext e f : (x.1,y.1) = (x'.1,y'.1))
        have same : x.2.1 = x'.2.1 := ax.trans (sameLabel.trans ax'.symm)
        exact ⟨Prod.ext e (Prod.ext same (bx.trans bx'.symm)),
          Prod.ext f (Prod.ext (xy.trans ((congrArg (·+1) same).trans xy'.symm)) (byy.trans by'.symm))⟩
  · rintro ⟨k, hk⟩
    refine ⟨k + 1, by omega, ?_⟩
    intro V _ D hD _ _ _ _ u v
    exact hk V D (fun T hT => hD T (by omega)) u v

/-- Closed cyclic layering, with exactly the same width parameter in the degree bounds. -/
private def LayeredWidth {V : Type} (D : Digraph V) (w : ℕ) : Prop :=
    (∃ (m : ℕ) (label : V → ZMod m), 4 ≤ m ∧ w ≤ m ∧ Even m ∧
      ∀ x y, D.Adj x y → label y = label x + 1) ∧
    (∀ x, let d := {y | D.Adj x y}.ncard; w ≤ d ∧ d ≤ w + 1) ∧
    (∀ x, let d := {y | D.Adj y x}.ncard; w ≤ d ∧ d ≤ w + 1) ∧
    (∀ x, {y | D.Adj x y}.ncard + {y | D.Adj y x}.ncard ≤ 2 * w + 1)

/-- The common-root problem on layered nearly regular digraphs. The connectivity requirement
is independent of the width, so the two thresholds can be used simultaneously. -/
def H1 : Prop :=
  ∃ k : ℕ, ∀ (V : Type) [Fintype V] (D : Digraph V) (w : ℕ), k ≤ w →
    IsArcStrong D w → LayeredWidth D w → ∀ u : V,
      ∃ B C : Set (V × V), IsOutBranching D u B ∧ IsInBranching D u C ∧ Disjoint B C

/-- Root transfer on the same family: once every common-root pair exists, obtain pairs
with different prescribed roots under a uniform connectivity threshold. -/
def H2 : Prop :=
  ∃ k : ℕ, ∀ (V : Type) [Fintype V] (D : Digraph V) (w : ℕ), k ≤ w →
    IsArcStrong D w → LayeredWidth D w →
    (∀ x : V, ∃ B C : Set (V × V), IsOutBranching D x B ∧ IsInBranching D x C ∧ Disjoint B C) →
    ∀ u v : V, u ≠ v →
      ∃ B C : Set (V × V), IsOutBranching D u B ∧ IsInBranching D v C ∧ Disjoint B C

theorem main : H1 → H2 → type_of% @OMA.S_opg_arc_disjoint_out_branching_and_in_branching.main := by
  rintro ⟨k₁, h₁⟩ ⟨k₂, h₂⟩
  apply (equivalent 4).mp
  let k := 1 + k₁ + k₂
  have hk₁ : k₁ ≤ k := by dsimp [k]; omega
  have hk₂ : k₂ ≤ k := by dsimp [k]; omega
  refine ⟨k, by dsimp [k]; omega, ?_⟩
  rintro V _ D hD ⟨m, label, h₄, _, hkm, heven, hstep⟩ hout hin hsum u v
  have hw : LayeredWidth D k := ⟨⟨m, label, h₄, hkm, heven, hstep⟩, hout, hin, hsum⟩
  have localPairs := h₁ V D k hk₁ hD hw
  by_cases same : u = v
  · subst v
    exact localPairs u
  · exact h₂ V D k hk₂ hD hw localPairs u v same

end OMA.R_opg_arc_disjoint_out_branching_and_in_branching_R1
