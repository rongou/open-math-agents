import OMAStatements.S_arxiv_2310_02647
import Mathlib

namespace OMA.P_arxiv_2310_02647

open OMA.S_arxiv_2310_02647
open scoped Classical

/-! ### Part 1: Basic DDS constructions and prequotient closure properties -/

private lemma ddsHom_ext {X Y : DDS} {f g : DDSHom X Y} (h : ∀ x, f.toFun x = g.toFun x) :
    f = g := by
  cases f; cases g; simp only [DDSHom.mk.injEq]; exact funext h

private lemma ddsHom_iterate {X Y : DDS} (f : DDSHom X Y) (n : ℕ) (x : X.carrier) :
    f.toFun (X.step^[n] x) = Y.step^[n] (f.toFun x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, f.comm]

private def ddsHomId (X : DDS) : DDSHom X X where
  toFun := id
  comm _ := rfl

private def ddsHomComp {X Y Z : DDS} (g : DDSHom Y Z) (f : DDSHom X Y) : DDSHom X Z where
  toFun x := g.toFun (f.toFun x)
  comm x := by rw [f.comm, g.comm]

private def ddsHomToUnit (X : DDS) : DDSHom X ddsUnit where
  toFun _ := PUnit.unit
  comm _ := rfl

private def ddsHomFst (X Y : DDS) : DDSHom (ddsProd X Y) X where
  toFun p := p.1
  comm _ := rfl

private def ddsHomSnd (X Y : DDS) : DDSHom (ddsProd X Y) Y where
  toFun p := p.2
  comm _ := rfl

private def ddsHomInl {I : Type} (F : I → DDS) (i : I) : DDSHom (F i) (ddsCoprod F) where
  toFun x := ⟨i, x⟩
  comm _ := rfl

private def ddsHomStepIter (X : DDS) (n : ℕ) : DDSHom X X where
  toFun := X.step^[n]
  comm x := (Function.iterate_succ_apply X.step n x).symm.trans (Function.iterate_succ_apply' X.step n x)

private lemma ddsIso_refl (X : DDS) : DDSIso X X :=
  ⟨ddsHomId X, ddsHomId X, fun _ => rfl, fun _ => rfl⟩

private lemma ddsIso_symm {X Y : DDS} (h : DDSIso X Y) : DDSIso Y X := by
  rcases h with ⟨f, g, hfg, hgf⟩
  exact ⟨g, f, hgf, hfg⟩

private lemma ddsIso_of_equiv {X Y : DDS} (e : X.carrier ≃ Y.carrier)
    (he : ∀ x, e (X.step x) = Y.step (e x)) : DDSIso X Y := by
  refine ⟨⟨e, he⟩, ⟨e.symm, ?_⟩, e.symm_apply_apply, e.apply_symm_apply⟩
  intro y
  apply e.injective
  rw [e.apply_symm_apply, he, e.apply_symm_apply]

/-- Binary coproduct `X ∐ Y` as a small coproduct indexed by `Bool`. -/
private abbrev ddsSum (X Y : DDS) : DDS where
  carrier := X.carrier ⊕ Y.carrier
  step := Sum.map X.step Y.step

private lemma ddsSum_iso_coprod (X Y : DDS) :
    DDSIso (ddsCoprod (fun b : Bool => if b then Y else X)) (ddsSum X Y) := by
  refine ddsIso_of_equiv
    { toFun := fun ⟨b, x⟩ => match b, x with
        | false, x => Sum.inl x
        | true, y => Sum.inr y
      invFun := fun s => match s with
        | Sum.inl x => ⟨false, x⟩
        | Sum.inr y => ⟨true, y⟩
      left_inv := fun ⟨b, x⟩ => by cases b <;> rfl
      right_inv := fun s => by cases s <;> rfl } ?_
  rintro ⟨b, x⟩; cases b <;> rfl

/-- Generative order `X ≤_gen Y` (Definition 4.9 of arXiv:2310.02647): every prequotient
containing `Y` also contains `X`. -/
private def GenLe (X Y : DDS) : Prop :=
  ∀ P : DDS → Prop, IsPrequotient P → P Y → P X

private lemma genLe_refl (X : DDS) : GenLe X X := fun _ _ h => h

private lemma preq_iso {P : DDS → Prop} (hP : IsPrequotient P) {X Y : DDS}
    (h : DDSIso X Y) (hX : P X) : P Y := hP.1 X Y h hX

private lemma preq_unit {P : DDS → Prop} (hP : IsPrequotient P) : P ddsUnit := hP.2.1

private lemma preq_prod {P : DDS → Prop} (hP : IsPrequotient P) {X Y : DDS}
    (hX : P X) (hY : P Y) : P (ddsProd X Y) := hP.2.2.1 X Y hX hY

private lemma preq_eq {P : DDS → Prop} (hP : IsPrequotient P) {X Y : DDS}
    (f g : DDSHom X Y) (hX : P X) (hY : P Y) : P (ddsEq f g) := hP.2.2.2.1 X Y f g hX hY

private lemma preq_coprod {P : DDS → Prop} (hP : IsPrequotient P) {I : Type}
    (F : I → DDS) (hF : ∀ i, P (F i)) : P (ddsCoprod F) := hP.2.2.2.2.1 I F hF

private lemma preq_coeq {P : DDS → Prop} (hP : IsPrequotient P) {X Y : DDS}
    (f g : DDSHom X Y) (hX : P X) (hY : P Y) : P (ddsCoeq f g) := hP.2.2.2.2.2 X Y f g hX hY

private lemma preq_sum {P : DDS → Prop} (hP : IsPrequotient P) {X Y : DDS}
    (hX : P X) (hY : P Y) : P (ddsSum X Y) := by
  refine preq_iso hP (ddsSum_iso_coprod X Y) (preq_coprod hP _ ?_)
  intro b; cases b <;> assumption

/-- Retracts are preserved by every prequotient (Lemma 4.13 of arXiv:2310.02647). -/
private lemma preq_retract {P : DDS → Prop} (hP : IsPrequotient P) {A X : DDS}
    (i : DDSHom A X) (r : DDSHom X A) (hri : ∀ a, r.toFun (i.toFun a) = a) (hX : P X) : P A := by
  have heq : P (ddsEq (ddsHomComp i r) (ddsHomId X)) := preq_eq hP _ _ hX hX
  refine preq_iso hP ?_ heq
  refine ⟨⟨fun x => r.toFun x.1, fun x => r.comm x.1⟩,
    ⟨fun a => ⟨i.toFun a, by simp [ddsHomComp, ddsHomId, hri]⟩, fun a => Subtype.ext (i.comm a)⟩,
    ?_, ?_⟩
  · rintro ⟨x, hx⟩
    exact Subtype.ext hx
  · intro a
    exact hri a

private lemma genLe_of_retract {A X : DDS} (i : DDSHom A X) (r : DDSHom X A)
    (hri : ∀ a, r.toFun (i.toFun a) = a) : GenLe A X :=
  fun _ hP hX => preq_retract hP i r hri hX

/-- Direct summands of a coproduct are preserved by every prequotient (Lemma 4.11). -/
private lemma preq_coprod_mem {P : DDS → Prop} (hP : IsPrequotient P) {I : Type}
    (F : I → DDS) (hC : P (ddsCoprod F)) (i₀ : I) : P (F i₀) := by
  let U : DDS := ddsCoprod (fun _ : I => ddsUnit)
  have hU : P U := preq_coprod hP _ (fun _ => preq_unit hP)
  let f : DDSHom (ddsCoprod F) U := ⟨fun p => ⟨p.1, PUnit.unit⟩, fun _ => rfl⟩
  let g : DDSHom (ddsCoprod F) U := ⟨fun _ => ⟨i₀, PUnit.unit⟩, fun _ => rfl⟩
  have hE : P (ddsEq f g) := preq_eq hP f g hC hU
  refine preq_iso hP ?_ hE
  refine ⟨⟨fun p => cast (by
      have h1 : p.1.1 = i₀ := congrArg Sigma.fst p.2
      rw [h1]) p.1.2, ?_⟩,
    ⟨fun x => ⟨⟨i₀, x⟩, rfl⟩, fun _ => rfl⟩, ?_, ?_⟩
  · rintro ⟨⟨i, x⟩, h⟩
    have hi : i = i₀ := congrArg Sigma.fst h
    subst hi
    rfl
  · rintro ⟨⟨i, x⟩, h⟩
    have hi : i = i₀ := congrArg Sigma.fst h
    subst hi
    rfl
  · intro x; rfl

/-- Pullbacks are preserved by every prequotient. -/
private abbrev ddsPullback {X Y Z : DDS} (f : DDSHom X Z) (g : DDSHom Y Z) : DDS where
  carrier := { p : X.carrier × Y.carrier // f.toFun p.1 = g.toFun p.2 }
  step p := ⟨(X.step p.1.1, Y.step p.1.2), by dsimp only; rw [f.comm, g.comm, p.2]⟩

private lemma preq_pullback {P : DDS → Prop} (hP : IsPrequotient P) {X Y Z : DDS}
    (f : DDSHom X Z) (g : DDSHom Y Z) (hX : P X) (hY : P Y) (hZ : P Z) :
    P (ddsPullback f g) := by
  have hE : P (ddsEq (ddsHomComp f (ddsHomFst X Y)) (ddsHomComp g (ddsHomSnd X Y))) :=
    preq_eq hP _ _ (preq_prod hP hX hY) hZ
  refine preq_iso hP ?_ hE
  exact ddsIso_refl _

/-- Pushouts are preserved by every prequotient. -/
private abbrev ddsPushout {Z X Y : DDS} (f : DDSHom Z X) (g : DDSHom Z Y) : DDS :=
  ddsCoeq
    (⟨fun z => Sum.inl (f.toFun z), fun z => by simp [ddsSum, f.comm]⟩ : DDSHom Z (ddsSum X Y))
    (⟨fun z => Sum.inr (g.toFun z), fun z => by simp [ddsSum, g.comm]⟩ : DDSHom Z (ddsSum X Y))

private lemma preq_pushout {P : DDS → Prop} (hP : IsPrequotient P) {Z X Y : DDS}
    (f : DDSHom Z X) (g : DDSHom Z Y) (hZ : P Z) (hX : P X) (hY : P Y) :
    P (ddsPushout f g) :=
  preq_coeq hP _ _ hZ (preq_sum hP hX hY)

/-- Connectedness of a discrete dynamical system (Definition 2.6 of arXiv:2310.02647). -/
private def IsConn (X : DDS) : Prop :=
  Nonempty X.carrier ∧ ∀ x y : X.carrier, ∃ m n : ℕ, X.step^[m] x = X.step^[n] y

/-- Connected-component equivalence relation on `X.carrier`. -/
private def connRel (X : DDS) (x y : X.carrier) : Prop :=
  ∃ m n : ℕ, X.step^[m] x = X.step^[n] y

private lemma connRel_equiv (X : DDS) : Equivalence (connRel X) where
  refl x := ⟨0, 0, rfl⟩
  symm := fun ⟨m, n, h⟩ => ⟨n, m, h.symm⟩
  trans := by
    rintro x y z ⟨m₁, n₁, h1⟩ ⟨m₂, n₂, h2⟩
    refine ⟨m₂ + m₁, n₁ + n₂, ?_⟩
    rw [Function.iterate_add_apply, h1, ← Function.iterate_add_apply, Nat.add_comm m₂ n₁,
      Function.iterate_add_apply, h2, ← Function.iterate_add_apply]

private def connSetoid (X : DDS) : Setoid X.carrier :=
  ⟨connRel X, connRel_equiv X⟩

/-- The `c`-th connected component of `X`. -/
private abbrev connComp (X : DDS) (c : Quotient (connSetoid X)) : DDS where
  carrier := { x : X.carrier // Quotient.mk (connSetoid X) x = c }
  step x := ⟨X.step x.1, (Quotient.sound (s := connSetoid X) ⟨0, 1, rfl⟩).trans x.2⟩

private lemma connComp_isConn (X : DDS) (c : Quotient (connSetoid X)) : IsConn (connComp X c) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    exact ⟨⟨x, rfl⟩⟩
  · rintro ⟨x, hx⟩ ⟨y, hy⟩
    have hxy : connRel X x y := Quotient.exact (hx.trans hy.symm)
    rcases hxy with ⟨m, n, h⟩
    refine ⟨m, n, Subtype.ext ?_⟩
    have hiter : ∀ k (z : (connComp X c).carrier), ((connComp X c).step^[k] z).1 = X.step^[k] z.1 :=
      fun n u => ddsHom_iterate (Y := X) ⟨Subtype.val, fun _ => rfl⟩ n u
    change ((connComp X c).step^[m] ⟨x, hx⟩).1 = ((connComp X c).step^[n] ⟨y, hy⟩).1
    rw [hiter, hiter]; exact h

/-- Every DDS is isomorphic to the coproduct of its connected components. -/
private lemma dds_iso_coprod_connComp (X : DDS) :
    DDSIso X (ddsCoprod (connComp X)) := by
  refine ddsIso_of_equiv
    { toFun := fun x => ⟨Quotient.mk (connSetoid X) x, ⟨x, rfl⟩⟩
      invFun := fun p => p.2.1
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨c, ⟨x, rfl⟩⟩; rfl } ?_
  intro x
  have hq : Quotient.mk (connSetoid X) (X.step x) = Quotient.mk (connSetoid X) x :=
    Quotient.sound ⟨0, 1, rfl⟩
  refine Sigma.ext hq ?_
  have h1 : ∀ (c : Quotient (connSetoid X)) (hc : Quotient.mk (connSetoid X) (X.step x) = c)
      (h : c = Quotient.mk (connSetoid X) x),
      HEq (⟨X.step x, hc⟩ : (connComp X c).carrier)
        (⟨X.step x, hq⟩ : (connComp X (Quotient.mk (connSetoid X) x)).carrier) := by
    rintro _ hc rfl; rfl
  exact h1 _ rfl hq

private lemma preq_iff_connComp {P : DDS → Prop} (hP : IsPrequotient P) (X : DDS) :
    P X ↔ ∀ c : Quotient (connSetoid X), P (connComp X c) := by
  constructor
  · intro hX c
    exact preq_coprod_mem hP (connComp X) (preq_iso hP (dds_iso_coprod_connComp X) hX) c
  · intro hc
    exact preq_iso hP (ddsIso_symm (dds_iso_coprod_connComp X)) (preq_coprod hP (connComp X) hc)

/-! ### Part 2: Canonical systems, `(ℕ, succ)`, `T_{∞, b}`, and basic generative order -/

/-- The free discrete dynamical system `(ℕ, succ)`. -/
private abbrev ddsNat : DDS where
  carrier := ℕ
  step := Nat.succ

/-- The infinite-tail canonical system `T_{∞, b}`. -/
private abbrev canonTInf (b : ℕ) : DDS where
  carrier := ℕ ⊕ ZMod b
  step
    | Sum.inl 0 => Sum.inr 0
    | Sum.inl (k + 1) => Sum.inl k
    | Sum.inr z => Sum.inr (z + 1)

/-- Every DDS is generated by `(ℕ, succ)` (Example 2.2 / Lemma 5.2). -/
private lemma genLe_ddsNat (X : DDS) : GenLe X ddsNat := by
  intro P hP hN
  let U : DDS := ddsCoprod (fun _ : X.carrier => ddsNat)
  have hU : P U := preq_coprod hP _ (fun _ => hN)
  let f : DDSHom U U := ⟨fun p => ⟨p.1, Nat.succ p.2⟩, fun _ => rfl⟩
  let g : DDSHom U U := ⟨fun p => ⟨X.step p.1, p.2⟩, fun _ => rfl⟩
  have hQ : P (ddsCoeq f g) := preq_coeq hP f g hU hU
  refine preq_iso hP ?_ hQ
  let π : U.carrier → X.carrier := fun p => X.step^[p.2] p.1
  have hπ_resp : ∀ a b : U.carrier, (∃ u : U.carrier, f.toFun u = a ∧ g.toFun u = b) → π a = π b := by
    rintro _ _ ⟨⟨x, n⟩, rfl, rfl⟩
    simp only [π, f, g, Function.iterate_succ_apply]
  let rel := fun y₁ y₂ : U.carrier => ∃ u : U.carrier, f.toFun u = y₁ ∧ g.toFun u = y₂
  let toX : (ddsCoeq f g).carrier → X.carrier := Quot.lift π hπ_resp
  let fromX : X.carrier → (ddsCoeq f g).carrier := fun x => Quot.mk rel ⟨x, 0⟩
  refine ⟨⟨toX, ?_⟩, ⟨fromX, ?_⟩, ?_, ?_⟩
  · intro q
    refine Quot.inductionOn q (fun ⟨x, n⟩ => ?_)
    change X.step^[n + 1] x = X.step (X.step^[n] x)
    exact Function.iterate_succ_apply' X.step n x
  · intro x
    change Quot.mk rel ⟨X.step x, 0⟩ = Quot.mk rel ⟨x, 1⟩
    exact (Quot.sound ⟨⟨x, 0⟩, rfl, rfl⟩).symm
  · intro q
    refine Quot.inductionOn q (fun p => ?_)
    have haux : ∀ (m : ℕ) (x : X.carrier),
        Quot.mk rel ⟨X.step^[m] x, 0⟩ = Quot.mk rel ⟨x, m⟩ := by
      intro m
      induction m with
      | zero => intro x; rfl
      | succ m ih =>
        intro x
        rw [Function.iterate_succ_apply]
        calc Quot.mk rel ⟨X.step^[m] (X.step x), 0⟩
            = Quot.mk rel ⟨X.step x, m⟩ := ih (X.step x)
          _ = Quot.mk rel ⟨x, m + 1⟩ := (Quot.sound ⟨⟨x, m⟩, rfl, rfl⟩).symm
    exact haux p.2 p.1
  · intro x; rfl

/-- `(ℕ, succ) ≤_gen T_{∞, 0}` via the flip automorphism equalizer (Lemma 5.2). -/
private lemma genLe_ddsNat_canonTInf_zero : GenLe ddsNat (canonTInf 0) := by
  intro P hP hT
  let flip : DDSHom (canonTInf 0) (canonTInf 0) :=
    { toFun := fun s => match s with
        | Sum.inl k => Sum.inr ((-(k : ℤ) - 1 : ℤ) : ZMod 0)
        | Sum.inr z =>
            let z' : ℤ := z
            if z' < 0 then Sum.inl (-z' - 1).toNat else Sum.inr z
      comm := by
        intro s
        cases s with
        | inl k =>
          cases k with
          | zero =>
            change Sum.inr (0 : ℤ) = (canonTInf 0).step (Sum.inr (-1 : ℤ))
            rfl
          | succ k =>
            change Sum.inr (-(k : ℤ) - 1) = Sum.inr ((-(↑(k + 1) : ℤ) - 1) + 1)
            congr 1; push_cast; ring
        | inr z =>
          let z' : ℤ := z
          dsimp only [canonTInf]
          by_cases hz : z' < 0
          · by_cases hz1 : z' + 1 < 0
            · have hpos : (-z' - 1).toNat = (-(z' + 1) - 1).toNat + 1 := by omega
              change (if z' + 1 < 0 then Sum.inl (-(z' + 1) - 1).toNat else Sum.inr (z' + 1)) =
                (canonTInf 0).step (if z' < 0 then Sum.inl (-z' - 1).toNat else Sum.inr z')
              rw [if_pos hz1, if_pos hz, hpos]; rfl
            · have hzeq : z' = -1 := by omega
              change (if z' + 1 < 0 then Sum.inl (-(z' + 1) - 1).toNat else Sum.inr (z' + 1)) =
                (canonTInf 0).step (if z' < 0 then Sum.inl (-z' - 1).toNat else Sum.inr z')
              rw [if_neg hz1, if_pos hz, hzeq]; rfl
          · have hz1 : ¬ (z' + 1 < 0) := by omega
            change (if z' + 1 < 0 then Sum.inl (-(z' + 1) - 1).toNat else Sum.inr (z' + 1)) =
              (canonTInf 0).step (if z' < 0 then Sum.inl (-z' - 1).toNat else Sum.inr z')
            rw [if_neg hz1, if_neg hz]; rfl }
  have hE : P (ddsEq flip (ddsHomId (canonTInf 0))) := preq_eq hP flip _ hT hT
  refine preq_iso hP ?_ hE
  refine ⟨⟨fun p => match hp : p.1 with
        | Sum.inl _ => False.elim (by
            have h := p.2
            rw [hp] at h
            simp [flip, ddsHomId] at h)
        | Sum.inr z => (z : ℤ).toNat, ?_⟩,
    ⟨fun n => ⟨Sum.inr ((n : ℤ) : ZMod 0), by
      have hn : ¬ ((n : ℤ) < 0) := by omega
      change (if (n : ℤ) < 0 then Sum.inl (-(n : ℤ) - 1).toNat else Sum.inr (n : ℤ)) = Sum.inr (n : ℤ)
      rw [if_neg hn]⟩, fun n => by
      apply Subtype.ext; change Sum.inr (((n + 1 : ℕ) : ℤ)) = Sum.inr ((n : ℤ) + 1); push_cast; rfl⟩, ?_, ?_⟩
  · rintro ⟨s, hs⟩
    cases s with
    | inl k => simp [flip, ddsHomId] at hs
    | inr z =>
      let z' : ℤ := z
      have hge : 0 ≤ z' := by
        by_contra hlt
        push Not at hlt
        change (if z' < 0 then Sum.inl (-z' - 1).toNat else Sum.inr z') = Sum.inr z' at hs
        rw [if_pos hlt] at hs
        exact Sum.inl_ne_inr hs
      change (z' + 1).toNat = z'.toNat + 1
      omega
  · rintro ⟨s, hs⟩
    cases s with
    | inl k => simp [flip, ddsHomId] at hs
    | inr z =>
      let z' : ℤ := z
      have hge : 0 ≤ z' := by
        by_contra hlt
        push Not at hlt
        change (if z' < 0 then Sum.inl (-z' - 1).toNat else Sum.inr z') = Sum.inr z' at hs
        rw [if_pos hlt] at hs
        exact Sum.inl_ne_inr hs
      apply Subtype.ext
      change Sum.inr ((z'.toNat : ℤ)) = Sum.inr z'
      congr 1; omega
  · intro n
    change ((n : ℤ)).toNat = n
    omega

/-- `canonTInf b` is the filtered colimit of `canonT a b` over `a : ℕ`. -/
private lemma genLe_canonTInf_of_all {P : DDS → Prop} (hP : IsPrequotient P) (b : ℕ)
    (h : ∀ a : ℕ, P (canonT a b)) : P (canonTInf b) := by
  let U : DDS := ddsCoprod (fun a : ℕ => canonT a b)
  have hU : P U := preq_coprod hP _ h
  let incl : ∀ a : ℕ, DDSHom (canonT a b) (canonT (a + 1) b) := fun a =>
    { toFun := fun s => match s with
        | Sum.inl ⟨k, hk⟩ => Sum.inl ⟨k, Nat.lt_succ_of_lt hk⟩
        | Sum.inr z => Sum.inr z
      comm := by
        intro s
        cases s with
        | inl k =>
          rcases k with ⟨k, hk⟩
          cases k <;> rfl
        | inr z => rfl }
  let f : DDSHom U U := ⟨fun p => ⟨p.1 + 1, (incl p.1).toFun p.2⟩, fun p => by
    dsimp [U, ddsCoprod]
    rw [(incl p.1).comm]⟩
  let g : DDSHom U U := ddsHomId U
  have hQ : P (ddsCoeq f g) := preq_coeq hP f g hU hU
  refine preq_iso hP ?_ hQ
  let π : U.carrier → (canonTInf b).carrier := fun p => match p.2 with
    | Sum.inl k => Sum.inl k.1
    | Sum.inr z => Sum.inr z
  have hπ_resp : ∀ u v : U.carrier, (∃ w : U.carrier, f.toFun w = u ∧ g.toFun w = v) → π u = π v := by
    rintro _ _ ⟨⟨a, s⟩, rfl, rfl⟩
    cases s with
    | inl k => rfl
    | inr z => rfl
  let rel := fun y₁ y₂ : U.carrier => ∃ w : U.carrier, f.toFun w = y₁ ∧ g.toFun w = y₂
  let toInf : (ddsCoeq f g).carrier → (canonTInf b).carrier := Quot.lift π hπ_resp
  let fromInf : (canonTInf b).carrier → (ddsCoeq f g).carrier
    | Sum.inl k => Quot.mk rel ⟨k + 1, Sum.inl ⟨k, Nat.lt_succ_self k⟩⟩
    | Sum.inr z => Quot.mk rel ⟨0, Sum.inr z⟩
  have hstep_eq : ∀ (a : ℕ) (s : (canonT a b).carrier),
      Quot.mk rel ⟨a + 1, (incl a).toFun s⟩ = Quot.mk rel ⟨a, s⟩ :=
    fun a s => Quot.sound ⟨⟨a, s⟩, rfl, rfl⟩
  have hshift_inr : ∀ (a : ℕ) (z : ZMod b),
      Quot.mk rel ⟨a, Sum.inr z⟩ = Quot.mk rel ⟨0, Sum.inr z⟩ := by
    intro a z
    induction a with
    | zero => rfl
    | succ a ih => exact (hstep_eq a (Sum.inr z)).trans ih
  have hshift_inl : ∀ (a k : ℕ) (hk : k < a),
      Quot.mk rel ⟨a, Sum.inl ⟨k, hk⟩⟩ =
      Quot.mk rel ⟨k + 1, Sum.inl ⟨k, Nat.lt_succ_self k⟩⟩ := by
    intro a
    induction a with
    | zero => intro k hk; omega
    | succ a ih =>
      intro k hk
      by_cases hka : k < a
      · exact (hstep_eq a (Sum.inl ⟨k, hka⟩)).trans (ih k hka)
      · have hkeq : k = a := by omega
        subst hkeq; rfl
  refine ⟨⟨toInf, ?_⟩, ⟨fromInf, ?_⟩, ?_, ?_⟩
  · intro q
    refine Quot.inductionOn q (fun ⟨a, s⟩ => ?_)
    cases s with
    | inl k => rcases k with ⟨k, hk⟩; cases k <;> rfl
    | inr z => rfl
  · intro s
    cases s with
    | inl k =>
      cases k with
      | zero =>
        change Quot.mk rel ⟨0, Sum.inr 0⟩ = Quot.mk rel ⟨1, Sum.inr 0⟩
        exact (hshift_inr 1 0).symm
      | succ k =>
        change Quot.mk rel ⟨k + 1, Sum.inl ⟨k, Nat.lt_succ_self k⟩⟩ =
          Quot.mk rel ⟨k + 2, Sum.inl ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩⟩
        exact (hstep_eq (k + 1) (Sum.inl ⟨k, Nat.lt_succ_self k⟩)).symm
    | inr z => rfl
  · intro q
    refine Quot.inductionOn q (fun ⟨a, s⟩ => ?_)
    cases s with
    | inl k => exact (hshift_inl a k.1 k.2).symm
    | inr z => exact (hshift_inr a z).symm
  · intro s
    cases s <;> rfl

/-- Period of an element `x` in `X`: least `b > 0` with `∃ a, f^[a + b] x = f^[a] x`, else `0`. -/
private noncomputable def elemPeriod (X : DDS) (x : X.carrier) : ℕ :=
  open Classical in
  if h : ∃ b : ℕ, 0 < b ∧ ∃ a : ℕ, X.step^[a + b] x = X.step^[a] x then
    Nat.find h
  else 0

private lemma elemPeriod_step (X : DDS) (x : X.carrier) :
    elemPeriod X (X.step x) = elemPeriod X x := by
  have hiff : ∀ b : ℕ,
      (0 < b ∧ ∃ a : ℕ, X.step^[a + b] (X.step x) = X.step^[a] (X.step x)) ↔
      (0 < b ∧ ∃ a : ℕ, X.step^[a + b] x = X.step^[a] x) := by
    intro b
    constructor
    · rintro ⟨hb, a, ha⟩
      refine ⟨hb, a + 1, ?_⟩
      rw [Nat.add_right_comm, Function.iterate_succ_apply, Function.iterate_succ_apply]
      exact ha
    · rintro ⟨hb, a, ha⟩
      refine ⟨hb, a, ?_⟩
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply',
        ← Function.iterate_succ_apply, Function.iterate_succ_apply', ha]
  unfold elemPeriod
  split_ifs with h1 h2 h2
  · exact Nat.find_congr' (hiff _)
  · exfalso; rcases h1 with ⟨b, hb⟩; exact h2 ⟨b, (hiff b).mp hb⟩
  · exfalso; rcases h2 with ⟨b, hb⟩; exact h1 ⟨b, (hiff b).mpr hb⟩
  · rfl

private lemma elemPeriod_iterate (X : DDS) (n : ℕ) (x : X.carrier) :
    elemPeriod X (X.step^[n] x) = elemPeriod X x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', elemPeriod_step, ih]

private lemma elemPeriod_eq_of_conn {X : DDS} (hX : IsConn X) (x y : X.carrier) :
    elemPeriod X x = elemPeriod X y := by
  rcases hX.2 x y with ⟨m, n, h⟩
  rw [← elemPeriod_iterate X m x, h, elemPeriod_iterate X n y]

private lemma elemPeriod_dvd_iff {X : DDS} (x : X.carrier) {m n : ℕ}
    (h : X.step^[m] x = X.step^[n] x) :
    ((elemPeriod X x : ℤ) ∣ ((m : ℤ) - (n : ℤ))) := by
  wlog hle : n ≤ m generalizing m n
  · exact (dvd_sub_comm).1 (this h.symm (by omega))
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  push_cast; simp only [add_sub_cancel_left]
  unfold elemPeriod
  split_ifs with hex
  · obtain ⟨hb, a, ha⟩ := Nat.find_spec hex
    have h1 := Function.IsPeriodicPt.apply_iterate (f := X.step) (n := Nat.find hex) (x := X.step^[a] x)
      (by rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Function.iterate_add_apply, add_comm]; exact ha) n
    have h2 := Function.IsPeriodicPt.apply_iterate (f := X.step) (n := d) (x := X.step^[n] x)
      (by rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Function.iterate_add_apply, add_comm]; exact h) a
    rw [← Function.iterate_add_apply] at h1 h2; rw [add_comm] at h1
    have := Nat.find_min' hex ⟨Nat.gcd_pos_of_pos_left _ hb, a + n, by rw [add_comm, Function.iterate_add_apply]; exact h1.gcd h2⟩
    exact Int.natCast_dvd_natCast.2 ((Nat.le_antisymm (Nat.gcd_le_left _ hb) this) ▸ Nat.gcd_dvd_right _ _)
  · by_cases hd : d = 0
    · simp [hd]
    · exact absurd ⟨d, Nat.pos_of_ne_zero hd, n, h⟩ hex

private lemma elemPeriod_spec (X : DDS) (x : X.carrier) :
    ∃ a, X.step^[a + elemPeriod X x] x = X.step^[a] x := by
  unfold elemPeriod; split_ifs with h
  · exact (Nat.find_spec h).2
  · exact ⟨0, rfl⟩

private lemma per_dvd {α : Type*} {F : ℤ → α} {b : ℤ} (h : ∀ k, F (k + b) = F k) {k₁ k₂ : ℤ}
    (hd : b ∣ k₁ - k₂) : F k₁ = F k₂ := by
  obtain ⟨t, ht⟩ := hd
  rw [show k₁ = k₂ + t * b by linarith]; exact Function.Periodic.int_mul h t k₂

private lemma exists_level {X : DDS} (hX : IsConn X) (x₀ : X.carrier) {b : ℕ} (hb : elemPeriod X x₀ = b) :
    ∃ ℓ : X.carrier → ZMod b, (∀ x m n, X.step^[m] x = X.step^[n] x₀ → ℓ x = n - m) ∧
      ∀ x t, ℓ (X.step^[t] x) = ℓ x + t := by
  subst hb
  choose M N hMN using fun x => hX.2 x x₀
  have H : ∀ x m n, X.step^[m] x = X.step^[n] x₀ →
      ((N x : ℕ) : ZMod (elemPeriod X x₀)) - (M x : ℕ) = n - m := fun x m n h => by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (elemPeriod_dvd_iff x₀ (m := M x + n) (n := m + N x) (by
      rw [Function.iterate_add_apply, ← h, ← Function.iterate_add_apply, Nat.add_comm,
        Function.iterate_add_apply, hMN, ← Function.iterate_add_apply]))
    push_cast at this; linear_combination -this
  refine ⟨fun x => ((N x : ℕ) : ZMod (elemPeriod X x₀)) - (M x : ℕ), H, fun x t => ?_⟩
  dsimp only; rw [H _ (M x) (N x + t) (by rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hMN,
    ← Function.iterate_add_apply, add_comm])]
  push_cast; ring

private lemma iter_inj0 {X : DDS} (hX : IsConn X) {x₀ : X.carrier} (hb0 : elemPeriod X x₀ = 0)
    (x : X.carrier) {m n : ℕ} (h : X.step^[m] x = X.step^[n] x) : m = n := by
  have := elemPeriod_dvd_iff x h
  rw [elemPeriod_eq_of_conn hX x x₀, hb0, Nat.cast_zero, zero_dvd_iff] at this; omega

/-- Lemma 5.3 of arXiv:2310.02647: for any connected `X` with period `b`, `canonT 0 b ≤_gen X`. -/
private lemma genLe_eventual_image {X : DDS} (hX : IsConn X) (x₀ : X.carrier) :
    GenLe (canonT 0 (elemPeriod X x₀)) X := by
  intro P hP hPX
  set b := elemPeriod X x₀
  let U : DDS := ddsCoprod (fun _ : ℤ => X)
  have hU : P U := preq_coprod hP _ (fun _ => hPX)
  let f : DDSHom U U := ⟨fun p => ⟨p.1 + 1, p.2⟩, fun _ => rfl⟩
  let g : DDSHom U U := ⟨fun p => ⟨p.1, X.step p.2⟩, fun _ => rfl⟩
  have hQ : P (ddsCoeq f g) := preq_coeq hP f g hU hU
  refine preq_iso hP ?_ hQ
  -- Map `Q → canonT 0 b` (`ZMod b`): for `(k, x)`, pick `m, n` with `f^m x = f^n x₀`, send to `(k + n - m : ZMod b)`
  obtain ⟨ℓ, hℓ, -⟩ := exists_level hX x₀ rfl
  let toZ : U.carrier → (canonT 0 b).carrier := fun p => Sum.inr ((p.1 : ZMod b) + ℓ p.2)
  have htoZ_eq : ∀ (k : ℤ) (x : X.carrier) (m n : ℕ), X.step^[m] x = X.step^[n] x₀ →
      toZ ⟨k, x⟩ = Sum.inr ((k + (n : ℤ) - (m : ℤ) : ℤ) : ZMod b) := fun k x m n h => by
    simp only [toZ, hℓ x m n h]; push_cast; ring_nf
  have htoZ_resp : ∀ u v : U.carrier, (∃ w, f.toFun w = u ∧ g.toFun w = v) → toZ u = toZ v := by
    rintro _ _ ⟨⟨k, x⟩, rfl, rfl⟩
    rcases hX.2 (X.step x) x₀ with ⟨m, n, hmn⟩
    have h1 : X.step^[m + 1] x = X.step^[n] x₀ := by
      rw [Function.iterate_succ_apply]; exact hmn
    rw [htoZ_eq (k + 1) x (m + 1) n h1, htoZ_eq k (X.step x) m n hmn]
    congr 1; push_cast; ring_nf
  let toT : (ddsCoeq f g).carrier → (canonT 0 b).carrier := Quot.lift toZ htoZ_resp
  have hq_step : ∀ (k : ℤ) (x : X.carrier),
      Quot.mk (fun y₁ y₂ => ∃ w, f.toFun w = y₁ ∧ g.toFun w = y₂) ⟨k + 1, x⟩ =
      Quot.mk _ ⟨k, X.step x⟩ := fun k x => Quot.sound ⟨⟨k, x⟩, rfl, rfl⟩
  have hq_iter : ∀ (m : ℕ) (k : ℤ) (x : X.carrier),
      Quot.mk (fun y₁ y₂ => ∃ w, f.toFun w = y₁ ∧ g.toFun w = y₂) ⟨k + (m : ℤ), x⟩ =
      Quot.mk _ ⟨k, X.step^[m] x⟩ := by
    intro m
    induction m with
    | zero => intro k x; simp
    | succ m ih =>
      intro k x
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, hq_step, ih, Function.iterate_succ_apply]
  have hq_mod : ∀ (k₁ k₂ : ℤ), ((b : ℤ) ∣ k₁ - k₂) →
      Quot.mk (fun y₁ y₂ => ∃ w, f.toFun w = y₁ ∧ g.toFun w = y₂) ⟨k₁, x₀⟩ =
      Quot.mk _ ⟨k₂, x₀⟩ := by
    obtain ⟨a, ha⟩ := elemPeriod_spec X x₀
    refine fun k₁ k₂ => per_dvd (F := fun k => Quot.mk _ (⟨k, x₀⟩ : U.carrier)) fun k => ?_
    have h1 := hq_iter (a + b) (k - a) x₀
    rwa [ha, ← hq_iter a, show k - a + ((a + b : ℕ) : ℤ) = k + b by push_cast; ring, sub_add_cancel] at h1
  let fromT : (canonT 0 b).carrier → (ddsCoeq f g).carrier
    | Sum.inl k => Fin.elim0 k
    | Sum.inr z => Quot.mk _ ⟨ZMod.valMinAbs z, x₀⟩
  have hfromT_int : ∀ k : ℤ, fromT (Sum.inr (k : ZMod b)) = Quot.mk _ ⟨k, x₀⟩ := by
    intro k
    dsimp only [fromT]
    apply hq_mod
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, ZMod.coe_valMinAbs, sub_self]
  refine ⟨⟨toT, ?_⟩, ⟨fromT, ?_⟩, ?_, ?_⟩
  · intro q
    refine Quot.inductionOn q (fun ⟨k, x⟩ => ?_)
    rcases hX.2 x x₀ with ⟨m, n, hmn⟩
    have h1 : X.step^[m] (X.step x) = X.step^[n + 1] x₀ := by
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hmn, Function.iterate_succ_apply']
    change toZ ⟨k, X.step x⟩ = (canonT 0 b).step (toZ ⟨k, x⟩)
    rw [htoZ_eq k (X.step x) m (n + 1) h1, htoZ_eq k x m n hmn]
    dsimp only [canonT]; congr 1; push_cast; ring
  · intro s
    cases s with
    | inl k => exact Fin.elim0 k
    | inr z =>
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective z
      change fromT (Sum.inr ((k : ZMod b) + 1)) = (ddsCoeq f g).step (fromT (Sum.inr (k : ZMod b)))
      rw [show ((k : ZMod b) + 1) = (((k + 1 : ℤ)) : ZMod b) by push_cast; rfl,
        hfromT_int (k + 1), hfromT_int k]
      exact hq_step k x₀
  · intro q
    refine Quot.inductionOn q (fun ⟨k, x⟩ => ?_)
    rcases hX.2 x x₀ with ⟨m, n, hmn⟩
    change fromT (toZ ⟨k, x⟩) = Quot.mk _ (⟨k, x⟩ : U.carrier)
    rw [htoZ_eq k x m n hmn, hfromT_int]
    let rel := fun y₁ y₂ : U.carrier => ∃ w, f.toFun w = y₁ ∧ g.toFun w = y₂
    calc Quot.mk rel ⟨k + (n : ℤ) - (m : ℤ), x₀⟩
        = Quot.mk rel ⟨(k - (m : ℤ)) + (n : ℤ), x₀⟩ := by
            congr 1; apply Sigma.ext; · ring
            · rfl
      _ = Quot.mk rel ⟨k - (m : ℤ), X.step^[n] x₀⟩ := hq_iter n (k - m) x₀
      _ = Quot.mk rel ⟨k - (m : ℤ), X.step^[m] x⟩ := by rw [hmn]
      _ = Quot.mk rel ⟨(k - (m : ℤ)) + (m : ℤ), x⟩ := (hq_iter m (k - m) x).symm
      _ = Quot.mk rel ⟨k, x⟩ := by
            congr 1; apply Sigma.ext; · ring
            · rfl
  · intro s
    cases s with
    | inl k => exact Fin.elim0 k
    | inr z =>
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective z
      change toT (fromT (Sum.inr (k : ZMod b))) = Sum.inr (k : ZMod b)
      rw [hfromT_int k]
      change toZ ⟨k, x₀⟩ = Sum.inr (k : ZMod b)
      rw [htoZ_eq k x₀ 0 0 rfl]
      simp

/-! ### Part 2b: Decomposition, Monotonicity, and LCM for `canonT` -/

private lemma canonT_step_iterate_inr (a b n : ℕ) (z : ZMod b) :
    (canonT a b).step^[n] (Sum.inr z) = Sum.inr (z + (n : ZMod b)) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    change (canonT a b).step^[n] (Sum.inr (z + 1)) = _
    rw [ih (z + 1)]
    congr 1; push_cast; ring

private lemma canonT_step_iterate_inl_le (a b : ℕ) {k n : ℕ} (hk : k < a) (hn : n ≤ k) :
    (canonT a b).step^[n] (Sum.inl ⟨k, hk⟩) = Sum.inl ⟨k - n, by omega⟩ := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    have hk' : k = (k - 1) + 1 := by omega
    rw [Function.iterate_succ_apply]
    have hstep : (canonT a b).step (Sum.inl ⟨k, hk⟩) = Sum.inl ⟨k - 1, by omega⟩ := by
      cases k with
      | zero => omega
      | succ k' => rfl
    rw [hstep, ih (by omega) (by omega)]
    congr 1; ext; dsimp; omega

private lemma canonT_step_iterate_inl_gt (a b : ℕ) {k n : ℕ} (hk : k < a) (hn : k < n) :
    (canonT a b).step^[n] (Sum.inl ⟨k, hk⟩) = Sum.inr ((n - (k + 1) : ℕ) : ZMod b) := by
  have h1 : n = (n - (k + 1)) + (k + 1) := by omega
  conv_lhs => rw [h1]
  rw [Function.iterate_add_apply, show k + 1 = 1 + k by omega, Function.iterate_add_apply,
    canonT_step_iterate_inl_le a b hk (le_refl k)]
  have hsub : k - k = 0 := Nat.sub_self k
  have h0 : (canonT a b).step^[1] (Sum.inl ⟨k - k, by omega⟩) = Sum.inr (0 : ZMod b) := by
    simp only [hsub, Function.iterate_one]
  rw [h0, canonT_step_iterate_inr, zero_add]

private lemma canonT_isConn (a b : ℕ) : IsConn (canonT a b) := by
  refine ⟨⟨Sum.inr 0⟩, ?_⟩
  have hreach : ∀ s : (canonT a b).carrier, ∃ m n : ℕ,
      (canonT a b).step^[m] s = (canonT a b).step^[n] (Sum.inr 0) := by
    intro s
    cases s with
    | inl k =>
      refine ⟨k.1 + 1, 0, ?_⟩
      rw [canonT_step_iterate_inl_gt a b k.2 (Nat.lt_succ_self k.1)]
      simp
    | inr z =>
      by_cases hb : b = 0
      · subst hb
        let z' : ℤ := z
        have hz : ∃ m n : ℕ, z' + (m : ℤ) = (n : ℤ) := by
          by_cases h0 : 0 ≤ z'
          · exact ⟨0, z'.toNat, by omega⟩
          · exact ⟨(-z').toNat, 0, by omega⟩
        rcases hz with ⟨m, n, hmn⟩
        refine ⟨m, n, ?_⟩
        rw [canonT_step_iterate_inr, canonT_step_iterate_inr, zero_add]
        exact congrArg Sum.inr hmn
      · have : NeZero b := ⟨hb⟩
        refine ⟨0, z.val, ?_⟩
        rw [canonT_step_iterate_inr, canonT_step_iterate_inr]
        simp
  intro x y
  rcases hreach x with ⟨m₁, n₁, h1⟩
  rcases hreach y with ⟨m₂, n₂, h2⟩
  exact (connRel_equiv (canonT a b)).trans ⟨m₁, n₁, h1⟩ ⟨n₂, m₂, h2.symm⟩

private lemma elemPeriod_canonT_zero (a b : ℕ) :
    elemPeriod (canonT a b) (Sum.inr 0) = b := by
  by_cases hb : b = 0
  · subst hb
    unfold elemPeriod
    rw [dif_neg]
    rintro ⟨d, hd, c, hc⟩
    rw [canonT_step_iterate_inr, canonT_step_iterate_inr] at hc
    have h1 : (0 : ℤ) + ((c + d : ℕ) : ℤ) = (0 : ℤ) + (c : ℤ) := Sum.inr.inj hc
    omega
  · have hb_pos : 0 < b := Nat.pos_of_ne_zero hb
    have hex : ∃ d : ℕ, 0 < d ∧ ∃ c : ℕ,
        (canonT a b).step^[c + d] (Sum.inr 0) = (canonT a b).step^[c] (Sum.inr 0) := by
      refine ⟨b, hb_pos, 0, ?_⟩
      rw [canonT_step_iterate_inr, canonT_step_iterate_inr]
      simp
    unfold elemPeriod
    rw [dif_pos hex]
    refine le_antisymm (Nat.find_min' hex ⟨hb_pos, 0, by
      rw [canonT_step_iterate_inr, canonT_step_iterate_inr]; simp⟩) ?_
    rcases Nat.find_spec hex with ⟨hd_pos, c, hc⟩
    rw [canonT_step_iterate_inr, canonT_step_iterate_inr] at hc
    have h1 : (((c + Nat.find hex : ℕ) : ZMod b)) = ((c : ℕ) : ZMod b) := by
      simpa using Sum.inr.inj hc
    have h2 : ((Nat.find hex : ℕ) : ZMod b) = 0 := by
      rw [Nat.cast_add] at h1
      exact add_left_cancel (a := (c : ZMod b)) (by simpa using h1)
    have hdvd : b ∣ Nat.find hex := (ZMod.natCast_eq_zero_iff _ _).mp h2
    exact Nat.le_of_dvd hd_pos hdvd

private lemma genLe_canonT_zero_b (a b : ℕ) : GenLe (canonT 0 b) (canonT a b) := by
  have h := genLe_eventual_image (canonT_isConn a b) (Sum.inr 0)
  rwa [elemPeriod_canonT_zero a b] at h

/-- `canonT a 1 ≤_gen canonT a b` via pushout collapsing the core `canonT 0 b` to `ddsUnit`. -/
private lemma genLe_canonT_a_one (a b : ℕ) : GenLe (canonT a 1) (canonT a b) := by
  intro P hP hTab
  have hT0b : P (canonT 0 b) := genLe_canonT_zero_b a b P hP hTab
  let incl : DDSHom (canonT 0 b) (canonT a b) :=
    { toFun := fun s => match s with
        | Sum.inl k => Fin.elim0 k
        | Sum.inr z => Sum.inr z
      comm := fun s => by cases s with | inl k => exact Fin.elim0 k | inr z => rfl }
  have hPush : P (ddsPushout incl (ddsHomToUnit (canonT 0 b))) :=
    preq_pushout hP incl (ddsHomToUnit (canonT 0 b)) hT0b hTab (preq_unit hP)
  refine preq_iso hP ?_ hPush
  let π : (ddsSum (canonT a b) ddsUnit).carrier → (canonT a 1).carrier
    | Sum.inl (Sum.inl k) => Sum.inl k
    | Sum.inl (Sum.inr _) => Sum.inr 0
    | Sum.inr _ => Sum.inr 0
  have hπ_resp : ∀ u v, (∃ z : (canonT 0 b).carrier,
      Sum.inl (incl.toFun z) = u ∧ Sum.inr PUnit.unit = v) → π u = π v := by
    rintro _ _ ⟨z, rfl, rfl⟩
    cases z with
    | inl k => exact Fin.elim0 k
    | inr z => rfl
  let toA1 : (ddsPushout incl (ddsHomToUnit (canonT 0 b))).carrier → (canonT a 1).carrier :=
    Quot.lift π hπ_resp
  let fromA1 : (canonT a 1).carrier → (ddsPushout incl (ddsHomToUnit (canonT 0 b))).carrier
    | Sum.inl k => Quot.mk _ (Sum.inl (Sum.inl k))
    | Sum.inr _ => Quot.mk _ (Sum.inr PUnit.unit)
  refine ⟨⟨toA1, ?_⟩, ⟨fromA1, ?_⟩, ?_, ?_⟩
  · intro q
    refine Quot.inductionOn q (fun s => ?_)
    cases s with
    | inl s =>
      cases s with
      | inl k => rcases k with ⟨k, hk⟩; cases k <;> rfl
      | inr z => exact congrArg Sum.inr (Subsingleton.elim _ _)
    | inr u => exact congrArg Sum.inr (Subsingleton.elim _ _)
  · intro s
    cases s with
    | inl k =>
      rcases k with ⟨k, hk⟩
      cases k with
      | zero =>
        change Quot.mk _ (Sum.inr PUnit.unit) = Quot.mk _ (Sum.inl (Sum.inr (0 : ZMod b)))
        exact (Quot.sound ⟨Sum.inr 0, rfl, rfl⟩).symm
      | succ k => rfl
    | inr z => rfl
  · intro q
    refine Quot.inductionOn q (fun s => ?_)
    cases s with
    | inl s =>
      cases s with
      | inl k => rfl
      | inr z => exact (Quot.sound ⟨Sum.inr z, rfl, rfl⟩).symm
    | inr u => cases u; rfl
  · intro s
    cases s with
    | inl k => rfl
    | inr z => exact congrArg Sum.inr (Subsingleton.elim _ _)

/-- `canonT a b ≤_gen canonT a 1 × canonT 0 b` via explicit retraction (Lemma 5.5). -/
private lemma genLe_canonT_prod (a b : ℕ) :
    GenLe (canonT a b) (ddsProd (canonT a 1) (canonT 0 b)) := by
  let i : DDSHom (canonT a b) (ddsProd (canonT a 1) (canonT 0 b)) :=
    { toFun := fun s => match s with
        | Sum.inl k => (Sum.inl k, Sum.inr (-((k.1 + 1 : ℕ) : ZMod b)))
        | Sum.inr z => (Sum.inr 0, Sum.inr z)
      comm := by
        intro s
        cases s with
        | inl k =>
          rcases k with ⟨k, hk⟩
          cases k with
          | zero =>
            simp [canonT, ddsProd]
          | succ k =>
            simp only [canonT, ddsProd, Prod.mk.injEq, true_and, Sum.inr.injEq]
            push_cast; ring
        | inr z =>
          simp only [canonT, ddsProd, Prod.mk.injEq, Sum.inr.injEq, and_true]
          exact Subsingleton.elim _ _ }
  let r : DDSHom (ddsProd (canonT a 1) (canonT 0 b)) (canonT a b) :=
    { toFun := fun p => match p.1, p.2 with
        | Sum.inl k, Sum.inr z =>
            open Classical in
            if z = -((k.1 + 1 : ℕ) : ZMod b) then Sum.inl k else Sum.inr z
        | Sum.inr _, Sum.inr z => Sum.inr z
        | _, Sum.inl k => Fin.elim0 k
      comm := by
        rintro ⟨s1, s2⟩
        cases s2 with
        | inl k => exact Fin.elim0 k
        | inr z =>
          cases s1 with
          | inr u => rfl
          | inl k =>
            rcases k with ⟨k, hk⟩
            cases k with
            | zero =>
              dsimp only [canonT, ddsProd]
              by_cases hz : z = -((0 + 1 : ℕ) : ZMod b)
              · rw [if_pos hz]
                have hz1 : z + 1 = 0 := by rw [hz]; push_cast; ring
                change Sum.inr (z + 1) = Sum.inr (0 : ZMod b)
                rw [hz1]
              · rw [if_neg hz]
            | succ k =>
              dsimp only [canonT, ddsProd]
              have hiff : z + 1 = -((k + 1 : ℕ) : ZMod b) ↔ z = -((k + 1 + 1 : ℕ) : ZMod b) := by
                constructor <;> intro h <;> push_cast at h ⊢ <;> linear_combination h
              by_cases hz : z = -((k + 1 + 1 : ℕ) : ZMod b)
              · rw [if_pos hz, if_pos (hiff.mpr hz)]
              · rw [if_neg hz, if_neg (mt hiff.mp hz)] }
  refine genLe_of_retract i r ?_
  intro s
  cases s with
  | inl k =>
    change (if (-((k.1 + 1 : ℕ) : ZMod b)) = (-((k.1 + 1 : ℕ) : ZMod b)) then Sum.inl k else _) = Sum.inl k
    rw [if_pos rfl]
  | inr z => rfl

/-- `canonT a₁ 1 ≤_gen canonT a₂ 1` whenever `a₁ ≤ a₂` via equalizer of `step^[a₁]` and `const (inr 0)`. -/
private lemma genLe_canonT_height {a₁ a₂ : ℕ} (h : a₁ ≤ a₂) :
    GenLe (canonT a₁ 1) (canonT a₂ 1) := by
  intro P hP hT2
  let f : DDSHom (canonT a₂ 1) (canonT a₂ 1) := ddsHomStepIter (canonT a₂ 1) a₁
  let g : DDSHom (canonT a₂ 1) (canonT a₂ 1) :=
    ⟨fun _ => Sum.inr 0, fun _ => congrArg Sum.inr (Subsingleton.elim _ _)⟩
  have hE : P (ddsEq f g) := preq_eq hP f g hT2 hT2
  refine preq_iso hP ?_ hE
  have hmem : ∀ s : (canonT a₂ 1).carrier,
      f.toFun s = g.toFun s ↔ (match s with | Sum.inl k => k.1 < a₁ | Sum.inr _ => True) := by
    intro s
    cases s with
    | inr z =>
      simp only [f, g, ddsHomStepIter, iff_true]
      rw [canonT_step_iterate_inr]
      exact congrArg Sum.inr (Subsingleton.elim (α := ZMod 1) _ _)
    | inl k =>
      dsimp only [f, g, ddsHomStepIter]
      by_cases hk : k.1 < a₁
      · rw [canonT_step_iterate_inl_gt a₂ 1 k.2 hk]
        simp only [hk, iff_true]
        exact congrArg Sum.inr (Subsingleton.elim _ _)
      · rw [canonT_step_iterate_inl_le a₂ 1 k.2 (by omega)]
        simp [hk]
  refine ⟨⟨fun p => match hp : p.1 with
        | Sum.inl k => Sum.inl ⟨k.1, by
            have h1 := (hmem p.1).mp p.2
            rw [hp] at h1; exact h1⟩
        | Sum.inr z => Sum.inr z, ?_⟩,
    ⟨fun s => match s with
        | Sum.inl k => ⟨Sum.inl ⟨k.1, lt_of_lt_of_le k.2 h⟩, (hmem _).mpr k.2⟩
        | Sum.inr z => ⟨Sum.inr z, (hmem _).mpr trivial⟩, ?_⟩, ?_, ?_⟩
  · rintro ⟨s, hs⟩
    cases s with
    | inr z => rfl
    | inl k => rcases k with ⟨k, hk⟩; cases k <;> rfl
  · intro s
    cases s with
    | inr z => rfl
    | inl k => rcases k with ⟨k, hk⟩; cases k <;> rfl
  · rintro ⟨s, hs⟩
    cases s with
    | inr z => rfl
    | inl k => rfl
  · intro s
    cases s with
    | inr z => rfl
    | inl k => rfl

/-- `canonT 0 b₁ ≤_gen canonT 0 b₂` whenever `b₁ ∣ b₂` via coequalizer of `step^[b₁]` and `id`. -/
private lemma genLe_canonT_period {b₁ b₂ : ℕ} (hdvd : b₁ ∣ b₂) :
    GenLe (canonT 0 b₁) (canonT 0 b₂) := by
  by_cases hb1 : b₁ = 0
  · subst hb1
    have hb2 : b₂ = 0 := zero_dvd_iff.mp hdvd
    subst hb2
    exact genLe_refl _
  · intro P hP hT2
    let f : DDSHom (canonT 0 b₂) (canonT 0 b₂) := ddsHomStepIter (canonT 0 b₂) b₁
    let g : DDSHom (canonT 0 b₂) (canonT 0 b₂) := ddsHomId (canonT 0 b₂)
    have hQ : P (ddsCoeq f g) := preq_coeq hP f g hT2 hT2
    refine preq_iso hP ?_ hQ
    let π : (canonT 0 b₂).carrier → (canonT 0 b₁).carrier
      | Sum.inl k => Fin.elim0 k
      | Sum.inr z => Sum.inr (ZMod.castHom hdvd (ZMod b₁) z)
    have hπ_resp : ∀ u v, (∃ w, f.toFun w = u ∧ g.toFun w = v) → π u = π v := by
      rintro _ _ ⟨w, rfl, rfl⟩
      cases w with
      | inl k => exact Fin.elim0 k
      | inr z =>
        dsimp only [π, f, g, ddsHomStepIter, ddsHomId]
        rw [canonT_step_iterate_inr]
        dsimp only
        congr 1
        rw [map_add, map_natCast, ZMod.natCast_self, add_zero]
    let toB1 : (ddsCoeq f g).carrier → (canonT 0 b₁).carrier := Quot.lift π hπ_resp
    have hq_mod : ∀ (k₁ k₂ : ℤ), ((b₁ : ℤ) ∣ k₁ - k₂) →
        Quot.mk (fun y₁ y₂ => ∃ w, f.toFun w = y₁ ∧ g.toFun w = y₂) (Sum.inr (k₁ : ZMod b₂)) =
        Quot.mk _ (Sum.inr (k₂ : ZMod b₂)) := fun k₁ k₂ =>
      per_dvd (F := fun k : ℤ => Quot.mk _ (Sum.inr (k : ZMod b₂))) fun k => by
        simp only [Int.cast_add, Int.cast_natCast]; exact Quot.sound ⟨Sum.inr k, by
          dsimp only [f, ddsHomStepIter]; rw [canonT_step_iterate_inr], rfl⟩
    let fromB1 : (canonT 0 b₁).carrier → (ddsCoeq f g).carrier
      | Sum.inl k => Fin.elim0 k
      | Sum.inr z => Quot.mk _ (Sum.inr ((ZMod.valMinAbs z : ℤ) : ZMod b₂))
    have hfromB1_int : ∀ k : ℤ, fromB1 (Sum.inr (k : ZMod b₁)) = Quot.mk _ (Sum.inr (k : ZMod b₂)) := by
      intro k
      dsimp only [fromB1]
      apply hq_mod
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, ZMod.coe_valMinAbs, sub_self]
    refine ⟨⟨toB1, ?_⟩, ⟨fromB1, ?_⟩, ?_, ?_⟩
    · intro q
      refine Quot.inductionOn q (fun s => ?_)
      cases s with
      | inl k => exact Fin.elim0 k
      | inr z =>
        change Sum.inr (ZMod.castHom hdvd (ZMod b₁) (z + 1)) =
          Sum.inr (ZMod.castHom hdvd (ZMod b₁) z + 1)
        rw [map_add, map_one]
    · intro s
      cases s with
      | inl k => exact Fin.elim0 k
      | inr z =>
        obtain ⟨k, rfl⟩ := ZMod.intCast_surjective z
        change fromB1 (Sum.inr ((k : ZMod b₁) + 1)) = (ddsCoeq f g).step (fromB1 (Sum.inr (k : ZMod b₁)))
        rw [show ((k : ZMod b₁) + 1) = (((k + 1 : ℤ)) : ZMod b₁) by push_cast; rfl,
          hfromB1_int (k + 1), hfromB1_int k]
        change Quot.mk _ (Sum.inr (((k + 1 : ℤ)) : ZMod b₂)) = Quot.mk _ (Sum.inr ((k : ZMod b₂) + 1))
        push_cast; rfl
    · intro q
      refine Quot.inductionOn q (fun s => ?_)
      cases s with
      | inl k => exact Fin.elim0 k
      | inr z =>
        obtain ⟨k, rfl⟩ := ZMod.intCast_surjective z
        change fromB1 (Sum.inr (ZMod.castHom hdvd (ZMod b₁) (k : ZMod b₂))) =
          Quot.mk _ (Sum.inr (k : ZMod b₂))
        rw [map_intCast, hfromB1_int k]
    · intro s
      cases s with
      | inl k => exact Fin.elim0 k
      | inr z =>
        obtain ⟨k, rfl⟩ := ZMod.intCast_surjective z
        change toB1 (fromB1 (Sum.inr (k : ZMod b₁))) = Sum.inr (k : ZMod b₁)
        rw [hfromB1_int k]
        change Sum.inr (ZMod.castHom hdvd (ZMod b₁) (k : ZMod b₂)) = Sum.inr (k : ZMod b₁)
        rw [map_intCast]

/-- Proposition 5.6: `(a, b) ↦ canonT a b` is order-preserving from `ℕ × ℕ^div` to `GenLe`. -/
private lemma genLe_canonT_mono {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ ≤ a₂) (hb : b₁ ∣ b₂) :
    GenLe (canonT a₁ b₁) (canonT a₂ b₂) := by
  intro P hP hT2
  have h1 : P (canonT a₁ 1) :=
    genLe_canonT_height ha P hP (genLe_canonT_a_one a₂ b₂ P hP hT2)
  have h2 : P (canonT 0 b₁) :=
    genLe_canonT_period hb P hP (genLe_canonT_zero_b a₂ b₂ P hP hT2)
  exact genLe_canonT_prod a₁ b₁ P hP (preq_prod hP h1 h2)

/-- Binary join preservation: `canonT 0 (lcm b₁ b₂) ≤_gen canonT 0 b₁ × canonT 0 b₂` (Lemma 5.10). -/
private lemma genLe_canonT_lcm (b₁ b₂ : ℕ) :
    GenLe (canonT 0 (Nat.lcm b₁ b₂)) (ddsProd (canonT 0 b₁) (canonT 0 b₂)) := by
  by_cases h1 : b₁ = 0
  · subst h1
    rw [Nat.lcm_zero_left]
    refine genLe_of_retract
      ⟨fun s => match s with
          | Sum.inl k => Fin.elim0 k
          | Sum.inr z => let z' : ℤ := z; (Sum.inr z, Sum.inr (z' : ZMod b₂)),
        fun s => by cases s with | inl k => exact Fin.elim0 k | inr z =>
          let z' : ℤ := z
          change (Sum.inr (z' + 1 : ℤ), Sum.inr (((z' + 1 : ℤ) : ZMod b₂))) =
            (Sum.inr (z' + 1 : ℤ), Sum.inr ((z' : ZMod b₂) + 1))
          simp only [Int.cast_add, Int.cast_one]⟩
      (ddsHomFst _ _) (fun s => by cases s with | inl k => exact Fin.elim0 k | inr z => rfl)
  · by_cases h2 : b₂ = 0
    · subst h2
      rw [Nat.lcm_zero_right]
      refine genLe_of_retract
        ⟨fun s => match s with
            | Sum.inl k => Fin.elim0 k
            | Sum.inr z => let z' : ℤ := z; (Sum.inr (z' : ZMod b₁), Sum.inr z),
          fun s => by cases s with | inl k => exact Fin.elim0 k | inr z =>
            let z' : ℤ := z
            change (Sum.inr (((z' + 1 : ℤ) : ZMod b₁)), Sum.inr (z' + 1 : ℤ)) =
              (Sum.inr ((z' : ZMod b₁) + 1), Sum.inr (z' + 1 : ℤ))
            simp only [Int.cast_add, Int.cast_one]⟩
        (ddsHomSnd _ _) (fun s => by cases s with | inl k => exact Fin.elim0 k | inr z => rfl)
    · intro P hP hProd
      let L := Nat.lcm b₁ b₂
      let c0 : Quotient (connSetoid (ddsProd (canonT 0 b₁) (canonT 0 b₂))) :=
        Quotient.mk _ (Sum.inr 0, Sum.inr 0)
      have hComp : P (connComp (ddsProd (canonT 0 b₁) (canonT 0 b₂)) c0) :=
        (preq_iff_connComp hP _).mp hProd c0
      have hd1 : b₁ ∣ L := Nat.dvd_lcm_left b₁ b₂
      have hd2 : b₂ ∣ L := Nat.dvd_lcm_right b₁ b₂
      have hL_pos : 0 < L := Nat.pos_of_ne_zero (Nat.lcm_ne_zero h1 h2)
      have : NeZero b₁ := ⟨h1⟩
      have : NeZero b₂ := ⟨h2⟩
      have : NeZero L := ⟨Nat.ne_of_gt hL_pos⟩
      have hprod_iter : ∀ k (x : (canonT 0 b₁).carrier) (y : (canonT 0 b₂).carrier),
          (ddsProd (canonT 0 b₁) (canonT 0 b₂)).step^[k] (x, y) =
          ((canonT 0 b₁).step^[k] x, (canonT 0 b₂).step^[k] y) := fun k x y =>
        Prod.ext (ddsHom_iterate (ddsHomFst _ _) k (x, y)) (ddsHom_iterate (ddsHomSnd _ _) k (x, y))
      let emb : (canonT 0 L).carrier → (connComp (ddsProd (canonT 0 b₁) (canonT 0 b₂)) c0).carrier
        | Sum.inl k => Fin.elim0 k
        | Sum.inr z =>
            ⟨(Sum.inr (ZMod.castHom hd1 (ZMod b₁) z), Sum.inr (ZMod.castHom hd2 (ZMod b₂) z)), by
              apply Quotient.sound
              refine ⟨0, z.val, ?_⟩
              rw [Function.iterate_zero_apply, hprod_iter, canonT_step_iterate_inr, canonT_step_iterate_inr, zero_add, zero_add]
              have h1 : ZMod.castHom hd1 (ZMod b₁) z = (z.val : ZMod b₁) := by
                rw [← map_natCast (ZMod.castHom hd1 (ZMod b₁)), ZMod.natCast_zmod_val]
              have h2 : ZMod.castHom hd2 (ZMod b₂) z = (z.val : ZMod b₂) := by
                rw [← map_natCast (ZMod.castHom hd2 (ZMod b₂)), ZMod.natCast_zmod_val]
              rw [h1, h2]⟩
      have hemb_inj : Function.Injective emb := by
        intro s₁ s₂ heq
        cases s₁ with
        | inl k => exact Fin.elim0 k
        | inr z₁ =>
          cases s₂ with
          | inl k => exact Fin.elim0 k
          | inr z₂ =>
            have hval := congrArg Subtype.val heq
            have hfst : ZMod.castHom hd1 (ZMod b₁) z₁ = ZMod.castHom hd1 (ZMod b₁) z₂ :=
              Sum.inr.inj (congrArg Prod.fst hval)
            have hsnd : ZMod.castHom hd2 (ZMod b₂) z₁ = ZMod.castHom hd2 (ZMod b₂) z₂ :=
              Sum.inr.inj (congrArg Prod.snd hval)
            have hsub1 : ZMod.castHom hd1 (ZMod b₁) (z₁ - z₂) = 0 := by rw [map_sub, hfst, sub_self]
            have hsub2 : ZMod.castHom hd2 (ZMod b₂) (z₁ - z₂) = 0 := by rw [map_sub, hsnd, sub_self]
            have hdvd1 : b₁ ∣ (z₁ - z₂).val := by
              rw [← ZMod.natCast_eq_zero_iff]
              simpa [map_natCast] using (by rw [ZMod.natCast_zmod_val]; exact hsub1 : ZMod.castHom hd1 (ZMod b₁) ((z₁ - z₂).val : ZMod L) = 0)
            have hdvd2 : b₂ ∣ (z₁ - z₂).val := by
              rw [← ZMod.natCast_eq_zero_iff]
              simpa [map_natCast] using (by rw [ZMod.natCast_zmod_val]; exact hsub2 : ZMod.castHom hd2 (ZMod b₂) ((z₁ - z₂).val : ZMod L) = 0)
            have hdvdL : L ∣ (z₁ - z₂).val := Nat.lcm_dvd hdvd1 hdvd2
            have hzero : z₁ - z₂ = 0 := by
              rw [← ZMod.natCast_zmod_val (z₁ - z₂), ZMod.natCast_eq_zero_iff]
              exact hdvdL
            exact congrArg Sum.inr (sub_eq_zero.mp hzero)
      have hemb_surj : Function.Surjective emb := by
        rintro ⟨⟨p1, p2⟩, hp⟩
        cases p1 with
        | inl k => exact Fin.elim0 k
        | inr z₁ =>
          cases p2 with
          | inl k => exact Fin.elim0 k
          | inr z₂ =>
            have hrel : connRel (ddsProd (canonT 0 b₁) (canonT 0 b₂)) (Sum.inr z₁, Sum.inr z₂) (Sum.inr 0, Sum.inr 0) :=
              Quotient.exact hp
            rcases hrel with ⟨m, n, hmn⟩
            rw [hprod_iter, hprod_iter, canonT_step_iterate_inr, canonT_step_iterate_inr,
              canonT_step_iterate_inr, canonT_step_iterate_inr, zero_add, zero_add] at hmn
            have hz1 : z₁ = ((n : ℤ) - (m : ℤ) : ZMod b₁) := by
              have := Sum.inr.inj (congrArg Prod.fst hmn)
              push_cast; linear_combination this
            have hz2 : z₂ = ((n : ℤ) - (m : ℤ) : ZMod b₂) := by
              have := Sum.inr.inj (congrArg Prod.snd hmn)
              push_cast; linear_combination this
            refine ⟨Sum.inr (((n : ℤ) - (m : ℤ) : ℤ) : ZMod L), ?_⟩
            apply Subtype.ext
            simp only [emb, Int.cast_sub, Int.cast_natCast, hz1, hz2]
            rw [map_sub, map_natCast, map_natCast, map_sub, map_natCast, map_natCast]
      let hEquiv := Equiv.ofBijective emb ⟨hemb_inj, hemb_surj⟩
      refine preq_iso hP (ddsIso_symm (ddsIso_of_equiv hEquiv ?_)) hComp
      intro s
      cases s with
      | inl k => exact Fin.elim0 k
      | inr z =>
        apply Subtype.ext
        change (Sum.inr (ZMod.castHom hd1 (ZMod b₁) (z + 1)), Sum.inr (ZMod.castHom hd2 (ZMod b₂) (z + 1))) =
          (Sum.inr (ZMod.castHom hd1 (ZMod b₁) z + 1), Sum.inr (ZMod.castHom hd2 (ZMod b₂) z + 1))
        rw [map_add, map_one, map_add, map_one]

private lemma genLe_canonT_join (a₁ b₁ a₂ b₂ : ℕ) {P : DDS → Prop} (hP : IsPrequotient P)
    (h1 : P (canonT a₁ b₁)) (h2 : P (canonT a₂ b₂)) :
    P (canonT (max a₁ a₂) (Nat.lcm b₁ b₂)) := by
  have hmax : P (canonT (max a₁ a₂) 1) := by
    rcases le_total a₁ a₂ with hle | hle
    · rw [max_eq_right hle]; exact genLe_canonT_a_one a₂ b₂ P hP h2
    · rw [max_eq_left hle]; exact genLe_canonT_a_one a₁ b₁ P hP h1
  have hlcm : P (canonT 0 (Nat.lcm b₁ b₂)) :=
    genLe_canonT_lcm b₁ b₂ P hP
      (preq_prod hP (genLe_canonT_zero_b a₁ b₁ P hP h1) (genLe_canonT_zero_b a₂ b₂ P hP h2))
  exact genLe_canonT_prod (max a₁ a₂) (Nat.lcm b₁ b₂) P hP (preq_prod hP hmax hlcm)

/-! ### Part 3: Core, Height Filtration, and Surjectivity (Proposition 5.7) -/

/-- A core of a connected DDS `X` with period `b` is an injective DDS morphism `γ : canonT 0 b → X`
(whose image is a cycle of length `b` if `b > 0`, or a bi-infinite orbit `(ℤ, +1)` if `b = 0`).
When `γ` exists and `X` is connected, every `x ∈ X` eventually hits `range γ`. -/
private lemma core_eventually_hit {X : DDS} (hX : IsConn X) {b : ℕ}
    (γ : DDSHom (canonT 0 b) X) (x : X.carrier) :
    ∃ n : ℕ, ∃ z : ZMod b, X.step^[n] x = γ.toFun (Sum.inr z) := by
  rcases hX.2 x (γ.toFun (Sum.inr 0)) with ⟨m, n, hmn⟩
  refine ⟨m, (n : ZMod b), ?_⟩
  rw [hmn, ← ddsHom_iterate, canonT_step_iterate_inr, zero_add]

/-- Height of `x` relative to a core `γ : canonT 0 b → X`: least `n` with `f^[n] x ∈ range γ`. -/
private noncomputable def heightRel {X : DDS} (hX : IsConn X) {b : ℕ}
    (γ : DDSHom (canonT 0 b) X) (x : X.carrier) : ℕ :=
  open Classical in
  Nat.find (core_eventually_hit hX γ x)

private lemma heightRel_spec {X : DDS} (hX : IsConn X) {b : ℕ}
    (γ : DDSHom (canonT 0 b) X) (x : X.carrier) :
    ∃ z : ZMod b, X.step^[heightRel hX γ x] x = γ.toFun (Sum.inr z) := by
  unfold heightRel
  exact Nat.find_spec (core_eventually_hit hX γ x)

private lemma heightRel_le_of_hit {X : DDS} (hX : IsConn X) {b : ℕ}
    (γ : DDSHom (canonT 0 b) X) (x : X.carrier) {n : ℕ} {z : ZMod b}
    (h : X.step^[n] x = γ.toFun (Sum.inr z)) : heightRel hX γ x ≤ n := by
  unfold heightRel
  exact Nat.find_min' (core_eventually_hit hX γ x) ⟨z, h⟩

private lemma heightRel_eq_zero_iff {X : DDS} (hX : IsConn X) {b : ℕ}
    (γ : DDSHom (canonT 0 b) X) (x : X.carrier) :
    heightRel hX γ x = 0 ↔ ∃ z : ZMod b, x = γ.toFun (Sum.inr z) := by
  constructor
  · intro h0
    have hs := heightRel_spec hX γ x
    rw [h0] at hs
    exact hs
  · rintro ⟨z, hz⟩
    exact Nat.eq_zero_of_le_zero (heightRel_le_of_hit hX γ x (n := 0) hz)

private lemma heightRel_step {X : DDS} (hX : IsConn X) {b : ℕ}
    (γ : DDSHom (canonT 0 b) X) (x : X.carrier) :
    heightRel hX γ (X.step x) = heightRel hX γ x - 1 := by
  by_cases h0 : heightRel hX γ x = 0
  · rcases (heightRel_eq_zero_iff hX γ x).mp h0 with ⟨z, rfl⟩
    rw [h0, Nat.zero_sub, heightRel_eq_zero_iff]
    exact ⟨z + 1, (γ.comm (Sum.inr z)).symm⟩
  · have hpos : 0 < heightRel hX γ x := Nat.pos_of_ne_zero h0
    set k := heightRel hX γ x - 1
    have hkeq : heightRel hX γ x = k + 1 := by omega
    refine le_antisymm ?_ ?_
    · rcases heightRel_spec hX γ x with ⟨z, hz⟩
      rw [hkeq, Function.iterate_succ_apply] at hz
      exact heightRel_le_of_hit hX γ (X.step x) hz
    · by_contra hlt
      push Not at hlt
      rcases heightRel_spec hX γ (X.step x) with ⟨z, hz⟩
      have h1 : X.step^[heightRel hX γ (X.step x) + 1] x = γ.toFun (Sum.inr z) := by
        rw [Function.iterate_succ_apply]; exact hz
      have hle := heightRel_le_of_hit hX γ x h1
      omega

/-- Core coordinate `coreCoord hX γ x : ZMod b` at which `x` enters the core `γ`
(well-defined when `γ` is injective). -/
private noncomputable def coreCoord {X : DDS} (hX : IsConn X) {b : ℕ}
    (γ : DDSHom (canonT 0 b) X) (x : X.carrier) : ZMod b :=
  open Classical in
  Classical.choose (heightRel_spec hX γ x)

private lemma coreCoord_spec {X : DDS} (hX : IsConn X) {b : ℕ}
    (γ : DDSHom (canonT 0 b) X) (x : X.carrier) :
    X.step^[heightRel hX γ x] x = γ.toFun (Sum.inr (coreCoord hX γ x)) :=
  Classical.choose_spec (heightRel_spec hX γ x)

private lemma coreCoord_eq_of_inj {X : DDS} (hX : IsConn X) {b : ℕ}
    (γ : DDSHom (canonT 0 b) X) (hγ : Function.Injective γ.toFun)
    (x : X.carrier) {z : ZMod b} (hz : X.step^[heightRel hX γ x] x = γ.toFun (Sum.inr z)) :
    coreCoord hX γ x = z :=
  Sum.inr.inj (hγ ((coreCoord_spec hX γ x).symm.trans hz))

private lemma coreCoord_step_of_pos {X : DDS} (hX : IsConn X) {b : ℕ}
    (γ : DDSHom (canonT 0 b) X) (hγ : Function.Injective γ.toFun)
    (x : X.carrier) (hpos : 0 < heightRel hX γ x) :
    coreCoord hX γ (X.step x) = coreCoord hX γ x := by
  apply coreCoord_eq_of_inj hX γ hγ
  rw [heightRel_step]
  have h1 : heightRel hX γ x - 1 + 1 = heightRel hX γ x := by omega
  have h2 := coreCoord_spec hX γ x
  rw [← h1, Function.iterate_succ_apply] at h2
  exact h2

private lemma coreCoord_step_of_zero {X : DDS} (hX : IsConn X) {b : ℕ}
    (γ : DDSHom (canonT 0 b) X) (hγ : Function.Injective γ.toFun)
    (x : X.carrier) (h0 : heightRel hX γ x = 0) :
    coreCoord hX γ (X.step x) = coreCoord hX γ x + 1 := by
  apply coreCoord_eq_of_inj hX γ hγ
  rw [heightRel_step, h0, Nat.zero_sub, Function.iterate_zero_apply]
  have h2 := coreCoord_spec hX γ x
  rw [h0, Function.iterate_zero_apply] at h2
  conv_lhs => rw [h2, ← γ.comm]

/-- If `X` is connected with an injective core `γ : canonT 0 b → X` and every element has
height `≤ a`, then:
1. If some element has height `a`, `canonT a b ≤_gen X` (explicit retraction!).
2. `X ≤_gen canonT a b` (explicit coequalizer of `canonT 0 b ∐ ∐_x canonT (height x) b`!). -/
private lemma genLe_canonT_of_max_height {X : DDS} (hX : IsConn X) {a b : ℕ}
    (γ : DDSHom (canonT 0 b) X) (hγ : Function.Injective γ.toFun)
    (hle : ∀ x : X.carrier, heightRel hX γ x ≤ a)
    (xMax : X.carrier) (hMax : heightRel hX γ xMax = a) :
    GenLe (canonT a b) X := by
  -- Shift `γ` so `coreCoord xMax = 0`
  let z₀ := coreCoord hX γ xMax
  let γ' : DDSHom (canonT 0 b) X :=
    { toFun := fun s => match s with
        | Sum.inl k => Fin.elim0 k
        | Sum.inr z => γ.toFun (Sum.inr (z + z₀))
      comm := fun s => by
        cases s with
        | inl k => exact Fin.elim0 k
        | inr z =>
          change γ.toFun (Sum.inr ((z + 1) + z₀)) = X.step (γ.toFun (Sum.inr (z + z₀)))
          rw [← γ.comm]; congr 2; ring }
  have hγ' : Function.Injective γ'.toFun := by
    intro s₁ s₂ heq
    cases s₁ with
    | inl k => exact Fin.elim0 k
    | inr z₁ =>
      cases s₂ with
      | inl k => exact Fin.elim0 k
      | inr z₂ =>
        have h1 : z₁ + z₀ = z₂ + z₀ := Sum.inr.inj (hγ heq)
        exact congrArg Sum.inr (add_right_cancel h1)
  have hrange : ∀ x, (∃ z, x = γ'.toFun (Sum.inr z)) ↔ (∃ z, x = γ.toFun (Sum.inr z)) := by
    intro x; constructor
    · rintro ⟨z, hz⟩; exact ⟨z + z₀, hz⟩
    · rintro ⟨z, hz⟩; exact ⟨z - z₀, by dsimp [γ']; rwa [sub_add_cancel]⟩
  have hht_eq : ∀ x, heightRel hX γ' x = heightRel hX γ x := by
    intro x
    unfold heightRel
    apply Nat.find_congr'
    intro n
    exact hrange (X.step^[n] x)
  have hz0 : coreCoord hX γ' xMax = 0 := by
    apply coreCoord_eq_of_inj hX γ' hγ'
    rw [hht_eq]
    have hs := coreCoord_spec hX γ xMax
    dsimp [γ']; simpa [z₀] using hs
  -- Inclusion `i : canonT a b → X`
  let i : DDSHom (canonT a b) X :=
    { toFun := fun s => match s with
        | Sum.inl ⟨k, hk⟩ => X.step^[a - 1 - k] xMax
        | Sum.inr z => γ'.toFun (Sum.inr z)
      comm := by
        intro s
        cases s with
        | inl k =>
          rcases k with ⟨k, hk⟩
          cases k with
          | zero =>
            dsimp only [canonT]
            have h1 : (a - 1 - 0).succ = a := by omega
            have hs := coreCoord_spec hX γ' xMax
            rw [hht_eq, hMax, hz0] at hs
            rw [← Function.iterate_succ_apply' X.step, h1, hs]
          | succ k =>
            dsimp only [canonT]
            rw [← Function.iterate_succ_apply' X.step]
            congr 1; omega
        | inr z => exact γ'.comm (Sum.inr z) }
  -- Retraction `r : X → canonT a b`
  let r : DDSHom X (canonT a b) :=
    { toFun := fun x =>
        open Classical in
        let hx := heightRel hX γ' x
        if h0 : hx = 0 then
          Sum.inr (coreCoord hX γ' x)
        else if coreCoord hX γ' x = 0 then
          Sum.inl ⟨hx - 1, by have := hle x; rw [← hht_eq] at this; omega⟩
        else
          Sum.inr (coreCoord hX γ' x - (hx : ZMod b))
      comm := by
        intro x
        dsimp only
        have hstep_ht : heightRel hX γ' (X.step x) = heightRel hX γ' x - 1 := heightRel_step hX γ' x
        by_cases h0 : heightRel hX γ' x = 0
        · have h0' : heightRel hX γ' (X.step x) = 0 := by omega
          rw [dif_pos h0, dif_pos h0', coreCoord_step_of_zero hX γ' hγ' x h0]
        · have hpos : 0 < heightRel hX γ' x := Nat.pos_of_ne_zero h0
          rw [dif_neg h0]
          have hcs : coreCoord hX γ' (X.step x) = coreCoord hX γ' x :=
            coreCoord_step_of_pos hX γ' hγ' x hpos
          by_cases h1 : heightRel hX γ' x = 1
          · have h0' : heightRel hX γ' (X.step x) = 0 := by omega
            rw [dif_pos h0']
            by_cases hc : coreCoord hX γ' x = 0
            · rw [if_pos hc]
              have hsub : heightRel hX γ' x - 1 = 0 := by omega
              simp only [hsub, hcs, hc]
            · rw [if_neg hc]
              dsimp only [canonT]
              rw [hcs, h1]; congr 1; push_cast; ring
          · have h0' : heightRel hX γ' (X.step x) ≠ 0 := by omega
            rw [dif_neg h0', hcs]
            by_cases hc : coreCoord hX γ' x = 0
            · rw [if_pos hc, if_pos hc]
              set m := heightRel hX γ' x - 2
              have hm1 : heightRel hX γ' x - 1 = m + 1 := by omega
              have hm2 : heightRel hX γ' (X.step x) - 1 = m := by omega
              simp only [hm1, hm2]
            · rw [if_neg hc, if_neg hc]
              dsimp only [canonT]
              congr 1
              have hcast : ((heightRel hX γ' x : ℕ) : ZMod b) =
                  ((heightRel hX γ' (X.step x) : ℕ) : ZMod b) + 1 := by
                have : heightRel hX γ' x = heightRel hX γ' (X.step x) + 1 := by omega
                rw [this]; push_cast; rfl
              rw [hcast]; ring }
  refine genLe_of_retract i r ?_
  intro s
  cases s with
  | inr z =>
    dsimp only [i, r]
    have h0 : heightRel hX γ' (γ'.toFun (Sum.inr z)) = 0 :=
      (heightRel_eq_zero_iff hX γ' _).mpr ⟨z, rfl⟩
    rw [dif_pos h0]
    congr 1
    apply coreCoord_eq_of_inj hX γ' hγ'
    rw [h0, Function.iterate_zero_apply]
  | inl k =>
    rcases k with ⟨k, hk⟩
    dsimp only [i, r]
    have hht_iter : ∀ m, m ≤ a → heightRel hX γ' (X.step^[m] xMax) = a - m := by
      intro m
      induction m with
      | zero => intro _; rw [Function.iterate_zero_apply, hht_eq, hMax, Nat.sub_zero]
      | succ m ih =>
        intro hm
        rw [Function.iterate_succ_apply', heightRel_step, ih (by omega)]
        omega
    have hhtk : heightRel hX γ' (X.step^[a - 1 - k] xMax) = k + 1 := by
      rw [hht_iter (a - 1 - k) (by omega)]; omega
    have hne0 : heightRel hX γ' (X.step^[a - 1 - k] xMax) ≠ 0 := by omega
    have hcc : coreCoord hX γ' (X.step^[a - 1 - k] xMax) = 0 := by
      apply coreCoord_eq_of_inj hX γ' hγ'
      rw [hhtk, ← Function.iterate_add_apply, show (k + 1) + (a - 1 - k) = a by omega]
      have hs := coreCoord_spec hX γ' xMax
      rwa [hht_eq, hMax, hz0] at hs
    rw [dif_neg hne0, if_pos hcc]
    congr 1; ext; dsimp; omega

/-- If `X` is connected with an injective core `γ : canonT 0 b → X` and every element has
height `≤ a`, then `X ≤_gen canonT a b`. -/
private lemma genLe_of_bounded_height {X : DDS} (hX : IsConn X) {a b : ℕ}
    (γ : DDSHom (canonT 0 b) X) (hγ : Function.Injective γ.toFun)
    (hle : ∀ x : X.carrier, heightRel hX γ x ≤ a) :
    GenLe X (canonT a b) := by
  intro P hP hTab
  -- For each `x ∈ X`, `h_x := heightRel hX γ x ≤ a`, so `P (canonT h_x b)`
  have hTh : ∀ x : X.carrier, P (canonT (heightRel hX γ x) b) := fun x =>
    genLe_canonT_mono (hle x) (dvd_refl b) P hP hTab
  have hT0 : P (canonT 0 b) := genLe_canonT_mono (Nat.zero_le a) (dvd_refl b) P hP hTab
  -- Canonical morphism `ψ x : canonT h_x b → X` sending the tip to `x` and `inr z` to `γ(z + coreCoord x)`
  let ψ : ∀ x : X.carrier, DDSHom (canonT (heightRel hX γ x) b) X := fun x =>
    { toFun := fun s => match s with
        | Sum.inl ⟨k, hk⟩ => X.step^[heightRel hX γ x - 1 - k] x
        | Sum.inr z => γ.toFun (Sum.inr (z + coreCoord hX γ x))
      comm := by
        intro s
        cases s with
        | inl k =>
          rcases k with ⟨k, hk⟩
          cases k with
          | zero =>
            dsimp only [canonT]
            rw [← Function.iterate_succ_apply' X.step,
              show (heightRel hX γ x - 1 - 0).succ = heightRel hX γ x by omega,
              coreCoord_spec, zero_add]
          | succ k =>
            dsimp only [canonT]
            rw [← Function.iterate_succ_apply' X.step]
            congr 1; omega
        | inr z =>
          change γ.toFun (Sum.inr ((z + 1) + coreCoord hX γ x)) =
            X.step (γ.toFun (Sum.inr (z + coreCoord hX γ x)))
          rw [← γ.comm]; congr 2; ring }
  -- Step inclusion `ι x : canonT (h_{f x}) b → canonT h_x b`
  let ι : ∀ x : X.carrier, DDSHom (canonT (heightRel hX γ (X.step x)) b) (canonT (heightRel hX γ x) b) :=
    fun x =>
      { toFun := fun s => match s with
          | Sum.inl ⟨k, hk⟩ => Sum.inl ⟨k, by rw [heightRel_step] at hk; omega⟩
          | Sum.inr z =>
              if heightRel hX γ x = 0 then Sum.inr (z + 1) else Sum.inr z
        comm := by
          intro s
          cases s with
          | inl k =>
            rcases k with ⟨k, hk⟩
            have hne0 : heightRel hX γ x ≠ 0 := by rw [heightRel_step] at hk; omega
            cases k with
            | zero => dsimp only [canonT]; rw [if_neg hne0]
            | succ k => rfl
          | inr z =>
            dsimp only [canonT]
            split_ifs <;> rfl }
  -- Build `U := canonT 0 b ∐ ∐_x canonT h_x b` and `R := (∐_x canonT 0 b) ∐ (∐_x canonT h_{f x} b)`
  let U : DDS := ddsSum (canonT 0 b) (ddsCoprod (fun x : X.carrier => canonT (heightRel hX γ x) b))
  let R : DDS := ddsSum
    (ddsCoprod (fun _ : X.carrier => canonT 0 b))
    (ddsCoprod (fun x : X.carrier => canonT (heightRel hX γ (X.step x)) b))
  have hU : P U := preq_sum hP hT0 (preq_coprod hP _ hTh)
  have hR : P R := preq_sum hP (preq_coprod hP _ (fun _ => hT0)) (preq_coprod hP _ (fun x => hTh (X.step x)))
  let f : DDSHom R U :=
    { toFun := fun r => match r with
        | Sum.inl ⟨x, Sum.inl k⟩ => Fin.elim0 k
        | Sum.inl ⟨x, Sum.inr z⟩ => Sum.inr ⟨x, Sum.inr z⟩
        | Sum.inr ⟨x, s⟩ => Sum.inr ⟨X.step x, s⟩
      comm := by
        intro r
        rcases r with ⟨x, s⟩ | ⟨x, s⟩
        · cases s with | inl k => exact Fin.elim0 k | inr z => rfl
        · rfl }
  let g : DDSHom R U :=
    { toFun := fun r => match r with
        | Sum.inl ⟨x, Sum.inl k⟩ => Fin.elim0 k
        | Sum.inl ⟨x, Sum.inr z⟩ => Sum.inl (Sum.inr (z + coreCoord hX γ x))
        | Sum.inr ⟨x, s⟩ => Sum.inr ⟨x, (ι x).toFun s⟩
      comm := by
        intro r
        rcases r with ⟨x, s⟩ | ⟨x, s⟩
        · cases s with
          | inl k => exact Fin.elim0 k
          | inr z =>
            change Sum.inl (Sum.inr ((z + 1) + coreCoord hX γ x)) =
              Sum.inl (Sum.inr ((z + coreCoord hX γ x) + 1))
            congr 2; ring
        · dsimp only [R, U, ddsSum, ddsCoprod, Sum.map]
          exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq ((ι x).comm s))) }
  have hQ : P (ddsCoeq f g) := preq_coeq hP f g hR hU
  refine preq_iso hP ?_ hQ
  let π : U.carrier → X.carrier
    | Sum.inl s => γ.toFun s
    | Sum.inr ⟨x, s⟩ => (ψ x).toFun s
  have hπ_resp : ∀ u v, (∃ r : R.carrier, f.toFun r = u ∧ g.toFun r = v) → π u = π v := by
    rintro _ _ ⟨r, rfl, rfl⟩
    rcases r with ⟨x, s⟩ | ⟨x, s⟩
    · cases s with
      | inl k => exact Fin.elim0 k
      | inr z => rfl
    · cases s with
      | inl k =>
        rcases k with ⟨k, hk⟩
        dsimp only [π, f, g, ψ, ι]
        have hstep := heightRel_step hX γ x
        have hne0 : heightRel hX γ x ≠ 0 := by omega
        rw [← Function.iterate_succ_apply]
        congr 1; omega
      | inr z =>
        dsimp only [π, f, g, ψ, ι]
        by_cases h0 : heightRel hX γ x = 0
        · rw [if_pos h0, coreCoord_step_of_zero hX γ hγ x h0]
          congr 2; ring
        · rw [if_neg h0, coreCoord_step_of_pos hX γ hγ x (Nat.pos_of_ne_zero h0)]
  let toX : (ddsCoeq f g).carrier → X.carrier := Quot.lift π hπ_resp
  let tip : ∀ x : X.carrier, U.carrier := fun x =>
    if h0 : heightRel hX γ x = 0 then Sum.inl (Sum.inr (coreCoord hX γ x))
    else Sum.inr ⟨x, Sum.inl ⟨heightRel hX γ x - 1, by omega⟩⟩
  let fromX : X.carrier → (ddsCoeq f g).carrier := fun x => Quot.mk _ (tip x)
  have hq_core : ∀ (x : X.carrier) (z : ZMod b),
      Quot.mk (fun y₁ y₂ => ∃ r, f.toFun r = y₁ ∧ g.toFun r = y₂) (Sum.inr ⟨x, Sum.inr z⟩) =
      Quot.mk _ (Sum.inl (Sum.inr (z + coreCoord hX γ x))) :=
    fun x z => Quot.sound ⟨Sum.inl ⟨x, Sum.inr z⟩, rfl, rfl⟩
  have hq_step : ∀ (x : X.carrier) (s : (canonT (heightRel hX γ (X.step x)) b).carrier),
      Quot.mk (fun y₁ y₂ => ∃ r, f.toFun r = y₁ ∧ g.toFun r = y₂) (Sum.inr ⟨X.step x, s⟩) =
      Quot.mk _ (Sum.inr ⟨x, (ι x).toFun s⟩) :=
    fun x s => Quot.sound ⟨Sum.inr ⟨x, s⟩, rfl, rfl⟩
  have hπ_tip : ∀ x : X.carrier, π (tip x) = x := by
    intro x
    dsimp only [tip]
    by_cases h0 : heightRel hX γ x = 0
    · rw [dif_pos h0]
      have hs := coreCoord_spec hX γ x
      rw [h0, Function.iterate_zero_apply] at hs
      exact hs.symm
    · rw [dif_neg h0]
      dsimp only [π, ψ]
      rw [Nat.sub_self, Function.iterate_zero_apply]
  have hq_inl : ∀ (d : ℕ) (x : X.carrier) (k : ℕ) (hk : k < heightRel hX γ x),
      heightRel hX γ x - 1 - k = d →
      Quot.mk (fun y₁ y₂ => ∃ r, f.toFun r = y₁ ∧ g.toFun r = y₂) (Sum.inr ⟨x, Sum.inl ⟨k, hk⟩⟩) =
      fromX (X.step^[d] x) := by
    intro d
    induction d with
    | zero =>
      intro x k hk hd
      have hk_eq : k = heightRel hX γ x - 1 := by omega
      have hne0 : heightRel hX γ x ≠ 0 := by omega
      dsimp only [fromX, tip]
      rw [Function.iterate_zero_apply, dif_neg hne0]
      exact congrArg (Quot.mk _) (congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (congrArg Sum.inl (Fin.ext hk_eq)))))
    | succ d ih =>
      intro x k hk hd
      have hk' : k < heightRel hX γ (X.step x) := by rw [heightRel_step]; omega
      have hd' : heightRel hX γ (X.step x) - 1 - k = d := by rw [heightRel_step]; omega
      let rel := fun y₁ y₂ : U.carrier => ∃ r, f.toFun r = y₁ ∧ g.toFun r = y₂
      calc Quot.mk rel (Sum.inr ⟨x, Sum.inl ⟨k, hk⟩⟩)
          = Quot.mk rel (Sum.inr ⟨X.step x, Sum.inl ⟨k, hk'⟩⟩) := (hq_step x (Sum.inl ⟨k, hk'⟩)).symm
        _ = fromX (X.step^[d] (X.step x)) := ih (X.step x) k hk' hd'
        _ = fromX (X.step^[d + 1] x) := by rw [Function.iterate_succ_apply]
  refine ⟨⟨toX, ?_⟩, ⟨fromX, ?_⟩, ?_, ?_⟩
  · intro q
    refine Quot.inductionOn q (fun u => ?_)
    cases u with
    | inl s => exact γ.comm s
    | inr p => exact (ψ p.1).comm p.2
  · intro x
    let rel := fun y₁ y₂ : U.carrier => ∃ r, f.toFun r = y₁ ∧ g.toFun r = y₂
    dsimp only [fromX, tip]
    by_cases h0 : heightRel hX γ x = 0
    · have h0' : heightRel hX γ (X.step x) = 0 := by rw [heightRel_step, h0]
      rw [dif_pos h0, dif_pos h0', coreCoord_step_of_zero hX γ hγ x h0]; rfl
    · rw [dif_neg h0]
      by_cases h1 : heightRel hX γ x = 1
      · have h0' : heightRel hX γ (X.step x) = 0 := by rw [heightRel_step, h1]
        rw [dif_pos h0', coreCoord_step_of_pos hX γ hγ x (by omega)]
        have hsub : heightRel hX γ x - 1 = 0 := by omega
        change Quot.mk rel (Sum.inl (Sum.inr (coreCoord hX γ x))) =
          Quot.mk rel (Sum.inr ⟨x, (canonT (heightRel hX γ x) b).step (Sum.inl ⟨heightRel hX γ x - 1, by omega⟩)⟩)
        have hstep0 : (canonT (heightRel hX γ x) b).step (Sum.inl ⟨heightRel hX γ x - 1, by omega⟩) = Sum.inr 0 := by
          simp only [hsub, canonT]
        rw [hstep0, hq_core x 0, zero_add]
      · have h0' : heightRel hX γ (X.step x) ≠ 0 := by rw [heightRel_step]; omega
        rw [dif_neg h0']
        have hstep_k : (canonT (heightRel hX γ x) b).step (Sum.inl ⟨heightRel hX γ x - 1, by omega⟩) =
            Sum.inl ⟨heightRel hX γ (X.step x) - 1, by rw [heightRel_step]; omega⟩ := by
          set m := heightRel hX γ x - 2
          have hm1 : heightRel hX γ x - 1 = m + 1 := by omega
          have hm2 : heightRel hX γ (X.step x) - 1 = m := by rw [heightRel_step]; omega
          simp only [hm1, hm2, canonT]
        change Quot.mk rel (Sum.inr ⟨X.step x, Sum.inl ⟨heightRel hX γ (X.step x) - 1, by rw [heightRel_step]; omega⟩⟩) =
          Quot.mk rel (Sum.inr ⟨x, (canonT (heightRel hX γ x) b).step (Sum.inl ⟨heightRel hX γ x - 1, by omega⟩)⟩)
        rw [hstep_k]
        exact hq_step x (Sum.inl ⟨heightRel hX γ (X.step x) - 1, by rw [heightRel_step]; omega⟩)
  · intro q
    refine Quot.inductionOn q (fun u => ?_)
    cases u with
    | inl s =>
      cases s with
      | inl k => exact Fin.elim0 k
      | inr z =>
        change fromX (γ.toFun (Sum.inr z)) = Quot.mk _ (Sum.inl (Sum.inr z))
        dsimp only [fromX, tip]
        have h0 : heightRel hX γ (γ.toFun (Sum.inr z)) = 0 :=
          (heightRel_eq_zero_iff hX γ _).mpr ⟨z, rfl⟩
        have hcc : coreCoord hX γ (γ.toFun (Sum.inr z)) = z := by
          apply coreCoord_eq_of_inj hX γ hγ; rw [h0, Function.iterate_zero_apply]
        rw [dif_pos h0, hcc]
    | inr p =>
      rcases p with ⟨x, s⟩
      cases s with
      | inl k => exact (hq_inl (heightRel hX γ x - 1 - k.1) x k.1 k.2 rfl).symm
      | inr z =>
        change fromX (γ.toFun (Sum.inr (z + coreCoord hX γ x))) = Quot.mk _ (Sum.inr ⟨x, Sum.inr z⟩)
        rw [hq_core x z]
        dsimp only [fromX, tip]
        have h0 : heightRel hX γ (γ.toFun (Sum.inr (z + coreCoord hX γ x))) = 0 :=
          (heightRel_eq_zero_iff hX γ _).mpr ⟨z + coreCoord hX γ x, rfl⟩
        have hcc : coreCoord hX γ (γ.toFun (Sum.inr (z + coreCoord hX γ x))) = z + coreCoord hX γ x := by
          apply coreCoord_eq_of_inj hX γ hγ; rw [h0, Function.iterate_zero_apply]
        rw [dif_pos h0, hcc]
  · intro x; exact hπ_tip x

/-- Height-bounded sub-DDS `X_n := { x ∈ X | heightRel hX γ x ≤ n }` for a connected `X` with core `γ`. -/
private abbrev heightSub {X : DDS} (hX : IsConn X) {b : ℕ}
    (γ : DDSHom (canonT 0 b) X) (n : ℕ) : DDS where
  carrier := { x : X.carrier // heightRel hX γ x ≤ n }
  step x := ⟨X.step x.1, by rw [heightRel_step]; omega⟩

private lemma heightSub_isConn {X : DDS} (hX : IsConn X) {b : ℕ}
    (γ : DDSHom (canonT 0 b) X) (n : ℕ) : IsConn (heightSub hX γ n) := by
  have h0 : heightRel hX γ (γ.toFun (Sum.inr 0)) ≤ n := by
    rw [(heightRel_eq_zero_iff hX γ _).mpr ⟨0, rfl⟩]; exact Nat.zero_le n
  refine ⟨⟨⟨γ.toFun (Sum.inr 0), h0⟩⟩, ?_⟩
  intro x y
  rcases hX.2 x.1 y.1 with ⟨m, k, hmk⟩
  refine ⟨m, k, Subtype.ext ?_⟩
  have hiter : ∀ t (u : (heightSub hX γ n).carrier), ((heightSub hX γ n).step^[t] u).1 = X.step^[t] u.1 :=
    fun n u => ddsHom_iterate (Y := X) ⟨Subtype.val, fun _ => rfl⟩ n u
  rw [hiter, hiter]; exact hmk

/-- Lemma 5.4 (Height filtration): for a connected `X` with injective core `γ : canonT 0 b → X`
and `b = elemPeriod X x₀`, `P X ↔ ∀ n, P (heightSub hX γ n)` for every prequotient `P`. -/
private lemma preq_iff_heightSub {X : DDS} (hX : IsConn X) (x₀ : X.carrier)
    (γ : DDSHom (canonT 0 (elemPeriod X x₀)) X) (hγ : Function.Injective γ.toFun)
    {P : DDS → Prop} (hP : IsPrequotient P) :
    P X ↔ ∀ n : ℕ, P (heightSub hX γ n) := by
  constructor
  · intro hPX n
    have hT0 : P (canonT 0 (elemPeriod X x₀)) := genLe_eventual_image hX x₀ P hP hPX
    -- `heightSub hX γ n` is the pullback of `γ : canonT 0 b → X` along `X.step^[n] : X → X`!
    have hPull : P (ddsPullback (ddsHomStepIter X n) γ) := preq_pullback hP _ _ hPX hT0 hPX
    refine preq_iso hP ?_ hPull
    have hpull_mem : ∀ x : X.carrier, heightRel hX γ x ≤ n ↔ ∃ s : (canonT 0 (elemPeriod X x₀)).carrier, X.step^[n] x = γ.toFun s := by
      intro x; constructor
      · intro hle
        rcases heightRel_spec hX γ x with ⟨z, hz⟩
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
        refine ⟨Sum.inr (z + (d : ZMod (elemPeriod X x₀))), ?_⟩
        rw [hd, Nat.add_comm _ d, Function.iterate_add_apply, hz, ← ddsHom_iterate, canonT_step_iterate_inr]
      · rintro ⟨s, hs⟩
        cases s with
        | inl k => exact Fin.elim0 k
        | inr z => exact heightRel_le_of_hit hX γ x hs
    let toSub : (ddsPullback (ddsHomStepIter X n) γ).carrier → (heightSub hX γ n).carrier :=
      fun p => ⟨p.1.1, (hpull_mem p.1.1).mpr ⟨p.1.2, p.2⟩⟩
    let fromSub : (heightSub hX γ n).carrier → (ddsPullback (ddsHomStepIter X n) γ).carrier :=
      fun x =>
        open Classical in
        ⟨(x.1, Classical.choose ((hpull_mem x.1).mp x.2)), Classical.choose_spec ((hpull_mem x.1).mp x.2)⟩
    refine ⟨⟨toSub, fun _ => rfl⟩, ⟨fromSub, ?_⟩, ?_, ?_⟩
    · intro x
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · apply hγ
        have h1 := Classical.choose_spec ((hpull_mem (X.step x.1)).mp ((heightSub hX γ n).step x).2)
        have h2 := Classical.choose_spec ((hpull_mem x.1).mp x.2)
        dsimp only [fromSub, ddsPullback]
        rw [← h1, γ.comm, ← h2, ← Function.iterate_succ_apply, Function.iterate_succ_apply']
    · rintro ⟨⟨x, s⟩, hxs⟩
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · apply hγ
        exact (Classical.choose_spec ((hpull_mem x).mp ((hpull_mem x).mpr ⟨s, hxs⟩))).symm.trans hxs
    · intro x; rfl
  · intro hall
    -- Filtered colimit `colim_n (heightSub hX γ n) ≅ X`
    let U : DDS := ddsCoprod (fun n : ℕ => heightSub hX γ n)
    have hU : P U := preq_coprod hP _ hall
    let f : DDSHom U U := ⟨fun p => ⟨p.1 + 1, ⟨p.2.1, Nat.le_succ_of_le p.2.2⟩⟩, fun _ => rfl⟩
    let g : DDSHom U U := ddsHomId U
    have hQ : P (ddsCoeq f g) := preq_coeq hP f g hU hU
    refine preq_iso hP ?_ hQ
    let π : U.carrier → X.carrier := fun p => p.2.1
    have hπ_resp : ∀ u v, (∃ w, f.toFun w = u ∧ g.toFun w = v) → π u = π v := by
      rintro _ _ ⟨⟨n, x⟩, rfl, rfl⟩; rfl
    let toX : (ddsCoeq f g).carrier → X.carrier := Quot.lift π hπ_resp
    let fromX : X.carrier → (ddsCoeq f g).carrier := fun x =>
      Quot.mk _ ⟨heightRel hX γ x, ⟨x, le_refl _⟩⟩
    have hq_shift : ∀ (n m : ℕ) (x : X.carrier) (hm : heightRel hX γ x ≤ m) (hmn : m ≤ n),
        Quot.mk (fun y₁ y₂ => ∃ w, f.toFun w = y₁ ∧ g.toFun w = y₂) ⟨n, ⟨x, le_trans hm hmn⟩⟩ =
        Quot.mk _ ⟨m, ⟨x, hm⟩⟩ := by
      intro n
      induction n with
      | zero =>
        intro m x hm hmn
        have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmn
        subst hm0; rfl
      | succ n ih =>
        intro m x hm hmn
        by_cases hlt : m ≤ n
        · exact (Quot.sound ⟨⟨n, ⟨x, le_trans hm hlt⟩⟩, rfl, rfl⟩).trans (ih m x hm hlt)
        · have heq : m = n + 1 := by omega
          subst heq; rfl
    refine ⟨⟨toX, ?_⟩, ⟨fromX, ?_⟩, ?_, ?_⟩
    · intro q; refine Quot.inductionOn q (fun _ => rfl)
    · intro x
      dsimp only [fromX]
      have hle : heightRel hX γ (X.step x) ≤ heightRel hX γ x := by rw [heightRel_step]; omega
      exact (hq_shift (heightRel hX γ x) (heightRel hX γ (X.step x)) (X.step x) (le_refl _) hle).symm
    · intro q
      refine Quot.inductionOn q (fun ⟨n, ⟨x, hx⟩⟩ => ?_)
      exact (hq_shift n (heightRel hX γ x) x (le_refl _) hx).symm
    · intro x; rfl

/-- Complete characterization of connected `X` WITH an injective core `γ : canonT 0 b → X`:
for any prequotient `P`, `P X ↔ ∀ x ∈ X, P (canonT (heightRel hX γ x) b)`. -/
private lemma preq_iff_of_core {X : DDS} (hX : IsConn X) (x₀ : X.carrier)
    (γ : DDSHom (canonT 0 (elemPeriod X x₀)) X) (hγ : Function.Injective γ.toFun)
    {P : DDS → Prop} (hP : IsPrequotient P) :
    P X ↔ ∀ x : X.carrier, P (canonT (heightRel hX γ x) (elemPeriod X x₀)) := by
  rw [preq_iff_heightSub hX x₀ γ hγ hP]
  let hγ_sub : ∀ n : ℕ, DDSHom (canonT 0 (elemPeriod X x₀)) (heightSub hX γ n) := fun n =>
    { toFun := fun s => ⟨γ.toFun s, by
        cases s with
        | inl k => exact Fin.elim0 k
        | inr z => rw [(heightRel_eq_zero_iff hX γ _).mpr ⟨z, rfl⟩]; exact Nat.zero_le n⟩
      comm := fun s => Subtype.ext (γ.comm s) }
  have hγ_sub_inj : ∀ n : ℕ, Function.Injective (hγ_sub n).toFun := fun n s₁ s₂ h =>
    hγ (congrArg Subtype.val h)
  have hht_sub : ∀ (n : ℕ) (x : (heightSub hX γ n).carrier),
      heightRel (heightSub_isConn hX γ n) (hγ_sub n) x = heightRel hX γ x.1 := by
    intro n x
    unfold heightRel
    apply Nat.find_congr'
    intro k
    have hiter : ∀ t (u : (heightSub hX γ n).carrier), ((heightSub hX γ n).step^[t] u).1 = X.step^[t] u.1 :=
      fun n u => ddsHom_iterate (Y := X) ⟨Subtype.val, fun _ => rfl⟩ n u
    constructor
    · rintro ⟨z, hz⟩; exact ⟨z, by rw [← hiter]; exact congrArg Subtype.val hz⟩
    · rintro ⟨z, hz⟩; exact ⟨z, Subtype.ext (by rw [hiter]; exact hz)⟩
  constructor
  · intro hSub x
    set n := heightRel hX γ x
    have hx_mem : heightRel hX γ x ≤ n := le_refl n
    let x' : (heightSub hX γ n).carrier := ⟨x, hx_mem⟩
    exact genLe_canonT_of_max_height (heightSub_isConn hX γ n) (hγ_sub n) (hγ_sub_inj n)
      (fun u => by rw [hht_sub]; exact u.2) x' (by rw [hht_sub]) P hP (hSub n)
  · intro hall n
    -- Let `S := { m ≤ n | ∃ x : heightSub n, heightRel x = m }`, which is nonempty finite -> has max `a ≤ n`!
    let S : Finset ℕ :=
      open Classical in
      (Finset.range (n + 1)).filter (fun m => ∃ x : (heightSub hX γ n).carrier, heightRel hX γ x.1 = m)
    have h0_mem : 0 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.zero_lt_succ n, ⟨γ.toFun (Sum.inr 0), by
        rw [(heightRel_eq_zero_iff hX γ _).mpr ⟨0, rfl⟩]; exact Nat.zero_le n⟩,
        (heightRel_eq_zero_iff hX γ _).mpr ⟨0, rfl⟩⟩
    have hS_ne : S.Nonempty := ⟨0, h0_mem⟩
    let a := S.max' hS_ne
    have ha_mem : a ∈ S := Finset.max'_mem S hS_ne
    rcases (Finset.mem_filter.mp ha_mem).2 with ⟨xMax, hxMax⟩
    have ha_le : ∀ u : (heightSub hX γ n).carrier, heightRel (heightSub_isConn hX γ n) (hγ_sub n) u ≤ a := by
      intro u
      rw [hht_sub]
      apply Finset.le_max' S
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le u.2, u, rfl⟩
    have hP_a : P (canonT a (elemPeriod X x₀)) := by
      rw [← hxMax]; exact hall xMax.1
    exact genLe_of_bounded_height (heightSub_isConn hX γ n) (hγ_sub n) (hγ_sub_inj n) ha_le P hP hP_a

/-- Every connected `X` with positive period `b > 0` admits an injective core `γ : canonT 0 b → X`. -/
private lemma exists_core_of_pos_period {X : DDS} (_hX : IsConn X) (x₀ : X.carrier)
    (hb : 0 < elemPeriod X x₀) :
    ∃ γ : DDSHom (canonT 0 (elemPeriod X x₀)) X, Function.Injective γ.toFun := by
  set b := elemPeriod X x₀
  have hex : ∃ d : ℕ, 0 < d ∧ ∃ a : ℕ, X.step^[a + d] x₀ = X.step^[a] x₀ := by
    by_contra h
    have : elemPeriod X x₀ = 0 := by unfold elemPeriod; rw [dif_neg h]
    omega
  have hb_eq : b = Nat.find hex := by unfold b elemPeriod; rw [dif_pos hex]
  rcases (by rw [hb_eq]; exact Nat.find_spec hex : 0 < b ∧ ∃ a, X.step^[a + b] x₀ = X.step^[a] x₀) with ⟨_, a, ha⟩
  set c₀ := X.step^[a] x₀
  have hc₀_per : X.step^[b] c₀ = c₀ := by
    dsimp only [c₀]
    rw [← Function.iterate_add_apply, Nat.add_comm b a]; exact ha
  have hc₀_mod : ∀ m : ℕ, X.step^[m] c₀ = X.step^[m % b] c₀ := by
    intro m
    have hdiv : m = b * (m / b) + m % b := (Nat.div_add_mod m b).symm
    have hmul : ∀ q : ℕ, X.step^[b * q] c₀ = c₀ := by
      intro q
      induction q with
      | zero => rfl
      | succ q ih =>
        rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply, ih, hc₀_per]
    conv_lhs => rw [hdiv, Nat.add_comm, Function.iterate_add_apply, hmul]
  have : NeZero b := ⟨Nat.ne_of_gt hb⟩
  let γ : DDSHom (canonT 0 b) X :=
    { toFun := fun s => match s with
        | Sum.inl k => Fin.elim0 k
        | Sum.inr z => X.step^[z.val] c₀
      comm := by
        intro s
        cases s with
        | inl k => exact Fin.elim0 k
        | inr z =>
          change X.step^[(z + 1).val] c₀ = X.step (X.step^[z.val] c₀)
          rw [← Function.iterate_succ_apply' X.step, hc₀_mod (z.val + 1)]
          have hval : (z + 1).val = (z.val + 1) % b := by
            rw [ZMod.val_add, ← Nat.cast_one, ZMod.val_natCast, Nat.add_mod_mod]
          rw [hval] }
  refine ⟨γ, ?_⟩
  intro s₁ s₂ heq
  cases s₁ with
  | inl k => exact Fin.elim0 k
  | inr z₁ =>
    cases s₂ with
    | inl k => exact Fin.elim0 k
    | inr z₂ =>
      have hiter : X.step^[z₁.val] c₀ = X.step^[z₂.val] c₀ := heq
      have hper_c : elemPeriod X c₀ = b := elemPeriod_iterate X a x₀
      have hdvd : ((b : ℤ) ∣ ((z₁.val : ℤ) - (z₂.val : ℤ))) := by
        have h0 := elemPeriod_dvd_iff c₀ hiter
        rwa [hper_c] at h0
      have h1lt : z₁.val < b := ZMod.val_lt z₁
      have h2lt : z₂.val < b := ZMod.val_lt z₂
      have hval_eq : z₁.val = z₂.val := by
        rcases hdvd with ⟨k, hk⟩
        have hk0 : k = 0 := by nlinarith
        have hzero : (z₁.val : ℤ) - (z₂.val : ℤ) = 0 := by rw [hk, hk0, mul_zero]
        omega
      exact congrArg Sum.inr (ZMod.val_injective b hval_eq)

/-- Any morphism `α : canonT 0 0 → X` into a connected DDS of period `0` is automatically injective. -/
private lemma hom_from_Z_inj {X : DDS} (hX : IsConn X) (x₀ : X.carrier)
    (hb0 : elemPeriod X x₀ = 0) (α : DDSHom (canonT 0 0) X) :
    Function.Injective α.toFun := by
  intro s₁ s₂ heq
  cases s₁ with
  | inl k => exact Fin.elim0 k
  | inr z₁ =>
    cases s₂ with
    | inl k => exact Fin.elim0 k
    | inr z₂ =>
      let z₁' : ℤ := z₁
      let z₂' : ℤ := z₂
      have heq' : α.toFun (Sum.inr (z₁' : ZMod 0)) = α.toFun (Sum.inr (z₂' : ZMod 0)) := heq
      have hmain : ∀ a b : ℤ, a ≤ b → α.toFun (Sum.inr (a : ZMod 0)) = α.toFun (Sum.inr (b : ZMod 0)) → a = b := by
        intro a b hle hab
        set d := (b - a).toNat
        have hb : b = a + (d : ℤ) := by omega
        have hiter : X.step^[d] (α.toFun (Sum.inr (a : ZMod 0))) = α.toFun (Sum.inr (a : ZMod 0)) := by
          rw [← ddsHom_iterate, canonT_step_iterate_inr 0 0 d (a : ZMod 0)]
          have hcast : (show ZMod 0 from a) + (d : ZMod 0) = (show ZMod 0 from b) := by
            change a + (d : ℤ) = b; exact hb.symm
          rw [hcast]; exact hab.symm
        have hdvd := elemPeriod_dvd_iff (α.toFun (Sum.inr (a : ZMod 0))) (m := d) (n := 0) hiter
        rw [elemPeriod_eq_of_conn hX _ x₀, hb0, Nat.cast_zero, zero_dvd_iff] at hdvd
        have hd0 : d = 0 := by omega
        omega
      by_cases hle : z₁' ≤ z₂'
      · exact congrArg Sum.inr (hmain z₁' z₂' hle heq')
      · exact congrArg Sum.inr (hmain z₂' z₁' (by omega) heq'.symm).symm

/-- Subcase 3a: if a connected DDS `X` of period `0` has two morphisms `α, β : canonT 0 0 → X`
with distinct ranges, then `ddsNat ≤_gen X` (hence `X` generates ALL of `Set^ℕ`!). -/
private lemma genLe_ddsNat_of_two_Z {X : DDS} (hX : IsConn X) (x₀ : X.carrier)
    (hb0 : elemPeriod X x₀ = 0) (α β : DDSHom (canonT 0 0) X)
    (hne : Set.range α.toFun ≠ Set.range β.toFun) :
    GenLe ddsNat X := by
  -- Shift `β` so `α 0` and `β 0` meet at some `m : ℕ`
  rcases hX.2 (α.toFun (Sum.inr 0)) (β.toFun (Sum.inr 0)) with ⟨m, n, hmn⟩
  let shift : ZMod 0 := (n : ZMod 0) - (m : ZMod 0)
  let β' : DDSHom (canonT 0 0) X :=
    { toFun := fun s => match s with
        | Sum.inl k => Fin.elim0 k
        | Sum.inr z => β.toFun (Sum.inr (z + shift))
      comm := fun s => by
        cases s with
        | inl k => exact Fin.elim0 k
        | inr z =>
          change β.toFun (Sum.inr ((z + 1) + shift)) = X.step (β.toFun (Sum.inr (z + shift)))
          rw [← β.comm]; congr 2; ring }
  have hmeet : α.toFun (Sum.inr (m : ZMod 0)) = β'.toFun (Sum.inr (m : ZMod 0)) := by
    have h1 : α.toFun (Sum.inr (m : ZMod 0)) = X.step^[m] (α.toFun (Sum.inr 0)) := by
      rw [← ddsHom_iterate, canonT_step_iterate_inr 0 0 m 0, zero_add]
    have h2 : β'.toFun (Sum.inr (m : ZMod 0)) = X.step^[n] (β.toFun (Sum.inr 0)) := by
      dsimp only [β', shift]
      have heq : (m : ZMod 0) + ((n : ZMod 0) - (m : ZMod 0)) = (n : ZMod 0) := by ring
      rw [heq, ← ddsHom_iterate, canonT_step_iterate_inr 0 0 n 0, zero_add]
    rw [h1, h2, hmn]
  have hrange_β' : Set.range β'.toFun = Set.range β.toFun := by
    ext x; constructor
    · rintro ⟨s, rfl⟩
      cases s with | inl k => exact Fin.elim0 k | inr z => exact ⟨Sum.inr (z + shift), rfl⟩
    · rintro ⟨s, rfl⟩
      cases s with | inl k => exact Fin.elim0 k | inr z => exact ⟨Sum.inr (z - shift), by dsimp [β']; rw [sub_add_cancel]⟩
  have hdiff : ∃ d : ℕ, 0 < d ∧ α.toFun (Sum.inr ((m : ZMod 0) - (d : ZMod 0))) ≠ β'.toFun (Sum.inr ((m : ZMod 0) - (d : ZMod 0))) := by
    by_contra hall
    push Not at hall
    apply hne
    rw [← hrange_β']
    have heq_fn : α.toFun = β'.toFun := by
      funext s
      cases s with
      | inl k => exact Fin.elim0 k
      | inr z =>
        let z' : ℤ := z
        by_cases hz : z' < (m : ℤ)
        · set d := ((m : ℤ) - z').toNat
          have hd : 0 < d := by omega
          have hz_eq : z = (m : ZMod 0) - (d : ZMod 0) := by change z' = (m : ℤ) - (d : ℤ); omega
          rw [hz_eq]; exact hall d hd
        · set d := (z' - (m : ℤ)).toNat
          have hz_eq : z = (m : ZMod 0) + (d : ZMod 0) := by change z' = (m : ℤ) + (d : ℤ); omega
          rw [hz_eq]
          have h1 : α.toFun (Sum.inr ((m : ZMod 0) + (d : ZMod 0))) = X.step^[d] (α.toFun (Sum.inr (m : ZMod 0))) := by
            rw [← ddsHom_iterate, canonT_step_iterate_inr 0 0 d (m : ZMod 0)]
          have h2 : β'.toFun (Sum.inr ((m : ZMod 0) + (d : ZMod 0))) = X.step^[d] (β'.toFun (Sum.inr (m : ZMod 0))) := by
            rw [← ddsHom_iterate, canonT_step_iterate_inr 0 0 d (m : ZMod 0)]
          rw [h1, h2, hmeet]
    rw [heq_fn]
  -- Pick the LEAST `d > 0` where `α (m - d) ≠ β' (m - d)`
  let d₀ := Nat.find hdiff
  have hd₀_spec : 0 < d₀ ∧ α.toFun (Sum.inr ((m : ZMod 0) - (d₀ : ZMod 0))) ≠ β'.toFun (Sum.inr ((m : ZMod 0) - (d₀ : ZMod 0))) :=
    Nat.find_spec hdiff
  let z0 : ZMod 0 := (m : ZMod 0) - ((d₀ - 1 : ℕ) : ZMod 0)
  have heq_z0 : α.toFun (Sum.inr z0) = β'.toFun (Sum.inr z0) := by
    by_cases hd1 : d₀ = 1
    · have hz0 : z0 = (m : ZMod 0) := by dsimp only [z0]; rw [hd1]; simp
      rw [hz0]; exact hmeet
    · have hpos : 0 < d₀ - 1 := by omega
      have hlt : d₀ - 1 < d₀ := by omega
      by_contra hne'
      exact Nat.find_min hdiff hlt ⟨hpos, hne'⟩
  have hne_prev : α.toFun (Sum.inr (z0 - 1)) ≠ β'.toFun (Sum.inr (z0 - 1)) := by
    have hprev : z0 - 1 = (m : ZMod 0) - (d₀ : ZMod 0) := by
      have h1 : 1 ≤ d₀ := hd₀_spec.1
      change ((m : ℤ) - ((d₀ - 1 : ℕ) : ℤ)) - 1 = (m : ℤ) - (d₀ : ℤ)
      omega
    rw [hprev]; exact hd₀_spec.2
  -- Shift both `α` and `β'` by `z0`: their equalizer on `canonT 0 0` is `{ k : ℤ | 0 ≤ k } ≅ ddsNat`!
  let α₁ : DDSHom (canonT 0 0) X :=
    { toFun := fun s => match s with | Sum.inl k => Fin.elim0 k | Sum.inr z => α.toFun (Sum.inr (z + z0))
      comm := fun s => by cases s with | inl k => exact Fin.elim0 k | inr z =>
        change α.toFun (Sum.inr ((z + 1) + z0)) = X.step (α.toFun (Sum.inr (z + z0)))
        rw [← α.comm]; congr 2; ring }
  let β₁ : DDSHom (canonT 0 0) X :=
    { toFun := fun s => match s with | Sum.inl k => Fin.elim0 k | Sum.inr z => β'.toFun (Sum.inr (z + z0))
      comm := fun s => by cases s with | inl k => exact Fin.elim0 k | inr z =>
        change β'.toFun (Sum.inr ((z + 1) + z0)) = X.step (β'.toFun (Sum.inr (z + z0)))
        rw [← β'.comm]; congr 2; ring }
  have heq_iff : ∀ z' : ℤ, α₁.toFun (Sum.inr (Int.cast z')) = β₁.toFun (Sum.inr (Int.cast z')) ↔ 0 ≤ z' := by
    intro z'
    let z : ZMod 0 := Int.cast z'
    change α₁.toFun (Sum.inr z) = β₁.toFun (Sum.inr z) ↔ 0 ≤ z'
    constructor
    · intro h
      by_contra hlt
      push Not at hlt
      set t := (-1 - z').toNat
      have ht : z + (t : ZMod 0) = (-1 : ZMod 0) := by
        change z' + (t : ℤ) = -1; omega
      have h1 : α₁.toFun (Sum.inr (-1 : ZMod 0)) = β₁.toFun (Sum.inr (-1 : ZMod 0)) := by
        have ha : α₁.toFun (Sum.inr (z + (t : ZMod 0))) = X.step^[t] (α₁.toFun (Sum.inr z)) := by
          rw [← ddsHom_iterate, canonT_step_iterate_inr 0 0 t z]
        have hb : β₁.toFun (Sum.inr (z + (t : ZMod 0))) = X.step^[t] (β₁.toFun (Sum.inr z)) := by
          rw [← ddsHom_iterate, canonT_step_iterate_inr 0 0 t z]
        rw [← ht, ha, hb, h]
      dsimp only [α₁, β₁] at h1
      have h2 : (-1 : ZMod 0) + z0 = z0 - 1 := by ring
      rw [h2] at h1
      exact hne_prev h1
    · intro hge
      set t := z'.toNat
      have ht : z = (t : ZMod 0) := by change z' = (t : ℤ); omega
      rw [ht]
      have ha : α₁.toFun (Sum.inr (t : ZMod 0)) = X.step^[t] (α₁.toFun (Sum.inr 0)) := by
        rw [← ddsHom_iterate, canonT_step_iterate_inr 0 0 t 0, zero_add]
      have hb : β₁.toFun (Sum.inr (t : ZMod 0)) = X.step^[t] (β₁.toFun (Sum.inr 0)) := by
        rw [← ddsHom_iterate, canonT_step_iterate_inr 0 0 t 0, zero_add]
      rw [ha, hb]
      dsimp only [α₁, β₁]; rw [zero_add, heq_z0]
  intro P hP hPX
  have hT0 : P (canonT 0 0) := by
    have h := genLe_eventual_image hX x₀ P hP hPX
    rwa [hb0] at h
  have hE : P (ddsEq α₁ β₁) := preq_eq hP α₁ β₁ hT0 hPX
  refine preq_iso hP ?_ hE
  refine ⟨⟨fun p => match p.1 with | Sum.inl k => Fin.elim0 k | Sum.inr z => (z : ℤ).toNat, ?_⟩,
    ⟨fun n => ⟨Sum.inr (Int.cast (n : ℤ)), (heq_iff (n : ℤ)).mpr (Int.natCast_nonneg n)⟩,
      fun n => Subtype.ext (by change Sum.inr (((n + 1 : ℕ) : ℤ)) = Sum.inr ((n : ℤ) + 1); push_cast; rfl)⟩, ?_, ?_⟩
  · rintro ⟨s, hs⟩
    cases s with
    | inl k => exact Fin.elim0 k
    | inr z =>
      let z' : ℤ := z
      have hge : 0 ≤ z' := (heq_iff z').mp hs
      change (z' + 1).toNat = z'.toNat + 1
      omega
  · rintro ⟨s, hs⟩
    cases s with
    | inl k => exact Fin.elim0 k
    | inr z =>
      let z' : ℤ := z
      have hge : 0 ≤ z' := (heq_iff z').mp hs
      apply Subtype.ext
      change Sum.inr ((z'.toNat : ℤ)) = Sum.inr z'
      congr 1; omega
  · intro n; change ((n : ℤ)).toNat = n; omega

/-- Subcase 3b: if a connected DDS `X` of period `0` has NO morphism `canonT 0 0 → X`,
then `ddsNat ≤_gen X` (via well-founded weight `w`, equalizer trimming, pushout, and retract). -/
private lemma genLe_ddsNat_of_no_Z {X : DDS} (hX : IsConn X) (x₀ : X.carrier)
    (hb0 : elemPeriod X x₀ = 0) (hno : IsEmpty (DDSHom (canonT 0 0) X)) :
    GenLe ddsNat X := by
  have hinj := iter_inj0 hX hb0
  obtain ⟨ℓ, -, hℓ⟩ : ∃ ℓ : X.carrier → ℤ, (∀ x m n, X.step^[m] x = X.step^[n] x₀ → ℓ x = n - m) ∧
      ∀ x t, ℓ (X.step^[t] x) = ℓ x + t := exists_level hX x₀ hb0
  have hmono : ∀ {x : X.carrier} {a b : ℕ}, (∃ y, X.step^[a] y = x) → b ≤ a → ∃ y, X.step^[b] y = x :=
    fun {x a b} ⟨y, hy⟩ hba => ⟨X.step^[a - b] y, by rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hba, hy]⟩
  -- Step 1: `fun y x => X.step y = x` is well-founded
  have hwf : WellFounded (fun y x : X.carrier => X.step y = x) := ⟨fun x => by
    by_contra h
    obtain ⟨seq, -, hstep_seq⟩ := not_acc_iff_exists_descending_chain.1 h
    exact hno.false
      { toFun := fun s => match s with
          | Sum.inl k => Fin.elim0 k
          | Sum.inr z =>
              let z' : ℤ := z
              if 0 ≤ z' then X.step^[z'.toNat] (seq 0) else seq (-z').toNat
        comm := by
          intro s
          cases s with
          | inl k => exact Fin.elim0 k
          | inr z =>
            let z' : ℤ := z
            change (if 0 ≤ z' + 1 then X.step^[(z' + 1).toNat] (seq 0) else seq (-(z' + 1)).toNat) =
              X.step (if 0 ≤ z' then X.step^[z'.toNat] (seq 0) else seq (-z').toNat)
            by_cases hz : 0 ≤ z'
            · rw [if_pos hz, if_pos (by omega), show (z' + 1).toNat = z'.toNat + 1 by omega,
                Function.iterate_succ_apply']
            · by_cases hz1 : 0 ≤ z' + 1
              · rw [if_neg hz, if_pos hz1, show z' = -1 by omega]
                exact (hstep_seq 0).symm
              · rw [if_neg hz, if_neg hz1, show (-z').toNat = (-(z' + 1)).toNat + 1 by omega]
                exact (hstep_seq _).symm }⟩
  -- Step 2: for each `n` some point has a backward chain of length exactly `n`
  have hexact : ∀ n, ∃ z, (∃ y, X.step^[n] y = z) ∧ ¬∃ y, X.step^[n + 1] y = z := by
    intro n
    by_contra! H
    exact (fun x => hwf.induction x (C := fun x => ¬∃ y, X.step^[n] y = x) fun x ih hx => by
      obtain ⟨y, hy⟩ := H x hx
      exact ih _ (by rw [← hy, Function.iterate_succ_apply']) ⟨y, rfl⟩) _ ⟨x₀, rfl⟩
  intro P hP hPX
  have hT0 : P (canonT 0 0) := by
    have h := genLe_eventual_image hX x₀ P hP hPX
    rwa [hb0] at h
  by_cases hdirect : ∃ z n, (∃ y, X.step^[n] y = z) ∧ ∀ t, ¬∃ y, X.step^[n + t + 1] y = X.step^[t] z
  · obtain ⟨z, n, ⟨z₀, rfl⟩, hz⟩ := hdirect
    have hle : ∀ u, ℓ z₀ ≤ ℓ u := fun u => by
      obtain ⟨m, k, h⟩ := hX.2 u z₀
      have h1 := hℓ u m; have h2 := hℓ z₀ k
      rw [h, h2] at h1
      have : m ≤ k := by_contra fun hmk => hz k (hmono (a := m + n) ⟨u, by
        rw [← Function.iterate_add_apply, Nat.add_comm m n, Function.iterate_add_apply, h,
          ← Function.iterate_add_apply, Nat.add_comm]⟩ (by omega))
      omega
    exact preq_retract hP ⟨fun t => X.step^[t] z₀, fun t => Function.iterate_succ_apply' _ t z₀⟩
      ⟨fun u => (ℓ u - ℓ z₀).toNat, fun u => by
        have h1 := hle u; have h2 := hℓ u 1
        change (ℓ (X.step^[1] u) - ℓ z₀).toNat = (ℓ u - ℓ z₀).toNat + 1
        omega⟩
      (fun t => by
        have h2 := hℓ z₀ t
        change (ℓ (X.step^[t] z₀) - ℓ z₀).toNat = t
        omega) hPX
  · push Not at hdirect
    refine genLe_ddsNat_canonTInf_zero P hP (genLe_canonTInf_of_all hP 0 fun n => ?_)
    obtain ⟨z, ⟨z', hz'⟩, hzn1⟩ := hexact n
    have hex := hdirect z n ⟨z', hz'⟩
    have ht₀ : Nat.find hex ≠ 0 := fun h => hzn1 (by
      have := Nat.find_spec hex; rwa [h, Nat.add_zero, Function.iterate_zero_apply] at this)
    obtain ⟨y', hy'⟩ := Nat.find_spec hex
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero ht₀
    rw [ht] at hy'
    set x := X.step^[t] z
    set m := n + t with hm
    have hxm1 : ¬∃ y, X.step^[m + 1] y = x := Nat.find_min hex (show t < Nat.find hex by omega)
    obtain ⟨x', hx'⟩ : ∃ y, X.step^[m] y = x :=
      ⟨z', show X.step^[n + t] z' = X.step^[t] z by rw [Nat.add_comm, Function.iterate_add_apply, hz']⟩
    let y := X.step^[m + 1] y'
    have hy_step : X.step y = X.step x := by
      rw [← Function.iterate_succ_apply' X.step (m + 1), ← Function.iterate_succ_apply' X.step t, ← hy']; rfl
    have hy_ne_x : y ≠ x := fun h => hxm1 ⟨y', h⟩
    let ySeq : ℕ → X.carrier := fun d => X.step^[m - d] (X.step y')
    let xSeq : ℕ → X.carrier := fun d => X.step^[m - d] x'
    have hySeq0 : ySeq 0 = y := by
      simp only [ySeq, Nat.sub_zero, y]; rw [Function.iterate_succ_apply]
    have hxSeq0 : xSeq 0 = x := by simp only [xSeq, Nat.sub_zero, hx']
    have hySeq_step : ∀ i < m, X.step (ySeq (i + 1)) = ySeq i := fun i hi => by
      simp only [ySeq]; rw [← Function.iterate_succ_apply' X.step, show (m - (i + 1)).succ = m - i by omega]
    have hxSeq_step : ∀ i < m, X.step (xSeq (i + 1)) = xSeq i := fun i hi => by
      simp only [xSeq]; rw [← Function.iterate_succ_apply' X.step, show (m - (i + 1)).succ = m - i by omega]
    have hSx_bound : ∀ (z : X.carrier) (d : ℕ), X.step^[d] z = x → d ≤ m :=
      fun z d hd => by_contra fun h => hxm1 (hmono ⟨z, hd⟩ (by omega))
    have hSx_uniq : ∀ (z : X.carrier) (d₁ d₂ : ℕ), X.step^[d₁] z = x → X.step^[d₂] z = x → d₁ = d₂ :=
      fun z d₁ d₂ h1 h2 => hinj z (h1.trans h2.symm)
    have hfx_not_Sx : ∀ d : ℕ, X.step^[d] (X.step x) ≠ x := fun d hd =>
      absurd (hinj x (m := d + 1) (n := 0) (by rwa [Function.iterate_succ_apply])) (by omega)
    have hxSeq_iter : ∀ d ≤ m, X.step^[d] (xSeq d) = x := fun d hd => by
      simp only [xSeq]; rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hd, hx']
    have hySeq_not_Sx : ∀ d ≤ m, ∀ r : ℕ, X.step^[r] (ySeq d) ≠ x := fun d hd r hr => by
      simp only [ySeq] at hr
      rw [← Function.iterate_add_apply] at hr
      have h2 := hinj _ (show X.step^[m + 1] (X.step y') = X.step^[r + (m - d) + 1] (X.step y') by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hr, ← hy_step, ← Function.iterate_succ_apply])
      rw [show r + (m - d) = m by omega, ← Function.iterate_succ_apply] at hr
      exact hy_ne_x hr
    -- Define endomorphism `g : X → X` keeping `X'` fixed and mapping `z ∈ S_x` (at depth `d`) to `ySeq d`
    let g : DDSHom X X :=
      { toFun := fun z =>
          open Classical in
          if h : ∃ d : ℕ, X.step^[d] z = x then ySeq (Classical.choose h) else z
        comm := by
          intro z
          by_cases hz : ∃ d : ℕ, X.step^[d] z = x
          · rw [dif_pos hz]
            generalize hd_eq : Classical.choose hz = d
            have hd : X.step^[d] z = x := by rw [← hd_eq]; exact Classical.choose_spec hz
            have hdm : d ≤ m := hSx_bound z d hd
            cases d with
            | zero =>
              have hzx : z = x := hd
              subst hzx
              have hnot : ¬ ∃ d' : ℕ, X.step^[d'] (X.step x) = x := fun ⟨d', hd'⟩ => hfx_not_Sx d' hd'
              rw [dif_neg hnot, hySeq0, hy_step]
            | succ d =>
              have hfz : ∃ d' : ℕ, X.step^[d'] (X.step z) = x :=
                ⟨d, by rwa [← Function.iterate_succ_apply]⟩
              rw [dif_pos hfz]
              have hd'_eq : Classical.choose hfz = d :=
                hSx_uniq (X.step z) _ d (Classical.choose_spec hfz) (by rwa [← Function.iterate_succ_apply])
              rw [hd'_eq, hySeq_step d (by omega)]
          · rw [dif_neg hz]
            have hnot : ¬ ∃ d' : ℕ, X.step^[d'] (X.step z) = x := by
              rintro ⟨d', hd'⟩
              exact hz ⟨d' + 1, by rw [Function.iterate_succ_apply]; exact hd'⟩
            rw [dif_neg hnot] }
    -- Equalizer `X' := ddsEq g id` consists exactly of `{ z | ¬ ∃ d, f^[d] z = x }`
    let X' : DDS := ddsEq g (ddsHomId X)
    have hX'_P : P X' := preq_eq hP g (ddsHomId X) hPX hPX
    have hX'_mem : ∀ z : X.carrier, g.toFun z = z ↔ ¬ ∃ d : ℕ, X.step^[d] z = x := by
      intro z; constructor
      · intro hg hz
        dsimp only [g] at hg
        rw [dif_pos hz] at hg
        set d := Classical.choose hz
        have hd := Classical.choose_spec hz
        have hdm : d ≤ m := hSx_bound z d hd
        exact hySeq_not_Sx d hdm d (by rw [hg]; exact hd)
      · intro hnot
        dsimp only [g]; rw [dif_neg hnot]
    -- Morphism `φ : X' → canonT 0 0` sending `f x` to `0`
    let φ : DDSHom X' (canonT 0 0) :=
      ⟨fun u => Sum.inr (ℓ u.1 - ℓ (X.step x)), fun u => by
        change Sum.inr (ℓ (X.step^[1] u.1) - ℓ (X.step x)) = Sum.inr (ℓ u.1 - ℓ (X.step x) + 1)
        rw [hℓ]; push_cast; ring_nf⟩
    have hφfx : ∀ h, φ.toFun ⟨X.step x, h⟩ = Sum.inr (0 : ℤ) := fun _ => congrArg Sum.inr (sub_self _)
    -- Form pushout `Y := ddsPushout incl φ`
    let incl : DDSHom X' X := ⟨fun u => u.1, fun _ => rfl⟩
    let Y : DDS := ddsPushout incl φ
    have hY_P : P Y := preq_pushout hP incl φ hX'_P hPX hT0
    -- Retract `canonT (m + 1) 0` from `Y`!
    let toT : (ddsSum X (canonT 0 0)).carrier → (canonT (m + 1) 0).carrier
      | Sum.inl z =>
          open Classical in
          if h : ∃ d : ℕ, X.step^[d] z = x then
            Sum.inl ⟨Classical.choose h, Nat.lt_succ_of_le (hSx_bound z _ (Classical.choose_spec h))⟩
          else
            match φ.toFun ⟨z, (hX'_mem z).mpr h⟩ with
            | Sum.inl k => Fin.elim0 k
            | Sum.inr k => Sum.inr k
      | Sum.inr (Sum.inl k) => Fin.elim0 k
      | Sum.inr (Sum.inr k) => Sum.inr k
    have htoT_resp : ∀ u v, (∃ w : X'.carrier, Sum.inl w.1 = u ∧ Sum.inr (φ.toFun w) = v) → toT u = toT v := by
      rintro _ _ ⟨w, rfl, rfl⟩
      have hnot : ¬ ∃ d : ℕ, X.step^[d] w.1 = x := (hX'_mem w.1).mp w.2
      dsimp only [toT]
      rw [dif_neg hnot]
    let rY : DDSHom Y (canonT (m + 1) 0) :=
      { toFun := Quot.lift toT htoT_resp
        comm := by
          intro q
          refine Quot.inductionOn q (fun s => ?_)
          cases s with
          | inr t =>
            cases t with | inl k => exact Fin.elim0 k | inr k => rfl
          | inl z =>
            change toT (Sum.inl (X.step z)) = (canonT (m + 1) 0).step (toT (Sum.inl z))
            dsimp only [toT]
            by_cases hz : ∃ d : ℕ, X.step^[d] z = x
            · rw [dif_pos hz]
              have hd := Classical.choose_spec hz
              have hdm : Classical.choose hz ≤ m := hSx_bound z _ hd
              rcases Nat.eq_zero_or_pos (Classical.choose hz) with hd0 | hdpos
              · have hzx : z = x := by rwa [hd0, Function.iterate_zero_apply] at hd
                subst hzx
                have hnot : ¬ ∃ d' : ℕ, X.step^[d'] (X.step x) = x := fun ⟨d', hd'⟩ => hfx_not_Sx d' hd'
                rw [dif_neg hnot, hφfx ((hX'_mem _).mpr hnot)]
                have hsub : (⟨Classical.choose hz, Nat.lt_succ_of_le (hSx_bound x _ (Classical.choose_spec hz))⟩ : Fin (m + 1)) =
                    ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hd0
                rw [hsub]; rfl
              · set d := Classical.choose hz - 1
                have hds : Classical.choose hz = d.succ := by omega
                have hfz : ∃ d' : ℕ, X.step^[d'] (X.step z) = x :=
                  ⟨d, by rw [← Function.iterate_succ_apply, ← hds]; exact hd⟩
                rw [dif_pos hfz]
                have hd'_eq : Classical.choose hfz = d :=
                  hSx_uniq (X.step z) _ d (Classical.choose_spec hfz) (by rw [← Function.iterate_succ_apply, ← hds]; exact hd)
                have hsub : (⟨Classical.choose hz, Nat.lt_succ_of_le (hSx_bound z _ (Classical.choose_spec hz))⟩ : Fin (m + 1)) =
                    ⟨d.succ, by omega⟩ := Fin.ext hds
                rw [hsub]
                exact congrArg Sum.inl (Fin.ext hd'_eq)
            · rw [dif_neg hz]
              have hnot : ¬ ∃ d' : ℕ, X.step^[d'] (X.step z) = x := by
                rintro ⟨d', hd'⟩; exact hz ⟨d' + 1, by rw [Function.iterate_succ_apply]; exact hd'⟩
              rw [dif_neg hnot]
              have hcomm := φ.comm ⟨z, (hX'_mem z).mpr hz⟩
              change φ.toFun ⟨X.step z, (hX'_mem _).mpr hnot⟩ = (canonT 0 0).step (φ.toFun ⟨z, (hX'_mem z).mpr hz⟩) at hcomm
              rw [hcomm] }
    let iY : DDSHom (canonT (m + 1) 0) Y :=
      { toFun := fun s => match s with
          | Sum.inl ⟨k, hk⟩ => Quot.mk _ (Sum.inl (xSeq k))
          | Sum.inr k => Quot.mk _ (Sum.inr (Sum.inr k))
        comm := by
          intro s
          cases s with
          | inr k => rfl
          | inl k =>
            rcases k with ⟨k, hk⟩
            cases k with
            | zero =>
              dsimp only [canonT]
              have hnot : ¬ ∃ d' : ℕ, X.step^[d'] (X.step x) = x := fun ⟨d', hd'⟩ => hfx_not_Sx d' hd'
              let fx' : X'.carrier := ⟨X.step x, (hX'_mem _).mpr hnot⟩
              change Quot.mk _ (Sum.inr (Sum.inr (0 : ℤ))) = Quot.mk _ (Sum.inl (X.step (xSeq 0)))
              rw [hxSeq0, ← hφfx fx'.2]
              exact (Quot.sound ⟨fx', rfl, rfl⟩).symm
            | succ k =>
              change Quot.mk _ (Sum.inl (xSeq k)) = Quot.mk _ (Sum.inl (X.step (xSeq (k + 1))))
              rw [hxSeq_step k (by omega)] }
    have hPm1 : P (canonT (m + 1) 0) := preq_retract hP iY rY (fun s => by
      cases s with
      | inr k => rfl
      | inl k =>
        rcases k with ⟨k, hk⟩
        change toT (Sum.inl (xSeq k)) = Sum.inl ⟨k, hk⟩
        dsimp only [toT]
        have hmem : ∃ d : ℕ, X.step^[d] (xSeq k) = x := ⟨k, hxSeq_iter k (by omega)⟩
        rw [dif_pos hmem]
        congr 1; ext; dsimp
        exact hSx_uniq (xSeq k) _ k (Classical.choose_spec hmem) (hxSeq_iter k (by omega))) hY_P
    exact genLe_canonT_mono (by omega : n ≤ m + 1) (dvd_refl 0) P hP hPm1

/-! ### Part 4: Concrete Quotients (`primeQuotient` & `eventualBijQuotient`) and Main Theorem -/

/-- Prime-power divisibility for `Nat.lcm`. -/
private lemma prime_pow_dvd_lcm_iff {p k a b : ℕ} (hp : Nat.Prime p) (ha : 0 < a) (hb : 0 < b) :
    p ^ k ∣ Nat.lcm a b ↔ p ^ k ∣ a ∨ p ^ k ∣ b := by
  constructor
  · intro h
    have hlcm_ne : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero (Nat.ne_of_gt ha) (Nat.ne_of_gt hb)
    have hv := (hp.pow_dvd_iff_le_factorization hlcm_ne).mp h
    rw [Nat.factorization_lcm (Nat.ne_of_gt ha) (Nat.ne_of_gt hb), Finsupp.sup_apply, le_sup_iff] at hv
    rcases hv with h1 | h2
    · exact Or.inl ((hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt ha)).mpr h1)
    · exact Or.inr ((hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hb)).mpr h2)
  · rintro (h | h)
    · exact dvd_trans h (Nat.dvd_lcm_left a b)
    · exact dvd_trans h (Nat.dvd_lcm_right a b)

/-- Proposition 3.9: `primeQuotient α` is a quotient topos (`IsQuotient`). -/
private lemma primeQuotient_isQuotient (α : Option ℕ → WithTop ℕ) :
    IsQuotient (primeQuotient α) := by
  have hiter_add : ∀ {X : DDS} {x : X.carrier} {a b : ℕ},
      X.step^[a + b] x = X.step^[a] x → ∀ {a' b' : ℕ}, a ≤ a' → b ∣ b' →
        X.step^[a' + b'] x = X.step^[a'] x := by
    intro X x a b hab a' b' ha hdvd
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le ha
    rcases hdvd with ⟨q, rfl⟩
    have hstep : ∀ k : ℕ, X.step^[a + t + b * k] x = X.step^[a + t] x := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc X.step^[a + t + b * (k + 1)] x
            = X.step^[t + b * k + (a + b)] x := by congr 1; ring
          _ = X.step^[t + b * k] (X.step^[a + b] x) := Function.iterate_add_apply _ _ _ _
          _ = X.step^[t + b * k] (X.step^[a] x) := by rw [hab]
          _ = X.step^[a + t + b * k] x := by rw [← Function.iterate_add_apply]; congr 1; ring
          _ = X.step^[a + t] x := ih
    exact hstep q
  have hPreq : IsPrequotient (primeQuotient α) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- Isomorphism
      rintro X Y ⟨f, g, hfg, hgf⟩ hX y
      rcases hX (g.toFun y) with ⟨a, b, hb, ha, hp, hstep⟩
      refine ⟨a, b, hb, ha, hp, ?_⟩
      have h1 := congrArg f.toFun hstep
      rw [ddsHom_iterate, ddsHom_iterate, hgf] at h1
      exact h1
    · -- Unit
      intro _
      refine ⟨0, 1, Nat.zero_lt_one, by simp, ?_, rfl⟩
      intro p hp k hk
      have hk0 : k = 0 := by
        by_contra hne
        have hgt : 1 < p ^ k := one_lt_pow₀ hp.one_lt hne
        exact not_le_of_gt hgt (Nat.le_of_dvd Nat.zero_lt_one hk)
      subst hk0; simp
    · -- Binary product
      rintro X Y hX hY ⟨x, y⟩
      rcases hX x with ⟨a₁, b₁, hb₁, ha₁, hp₁, hs₁⟩
      rcases hY y with ⟨a₂, b₂, hb₂, ha₂, hp₂, hs₂⟩
      refine ⟨max a₁ a₂, Nat.lcm b₁ b₂, Nat.pos_of_ne_zero (Nat.lcm_ne_zero (Nat.ne_of_gt hb₁) (Nat.ne_of_gt hb₂)),
        ?_, ?_, ?_⟩
      · rcases le_total a₁ a₂ with h | h
        · rw [max_eq_right h]; exact ha₂
        · rw [max_eq_left h]; exact ha₁
      · intro p hp k hk
        rcases (prime_pow_dvd_lcm_iff hp hb₁ hb₂).mp hk with h1 | h2
        · exact hp₁ p hp k h1
        · exact hp₂ p hp k h2
      · have hpi : ∀ n (u : X.carrier) (v : Y.carrier),
            (ddsProd X Y).step^[n] (u, v) = (X.step^[n] u, Y.step^[n] v) := fun n u v =>
          Prod.ext (ddsHom_iterate (ddsHomFst _ _) n (u, v)) (ddsHom_iterate (ddsHomSnd _ _) n (u, v))
        rw [hpi, hpi]
        exact Prod.ext (hiter_add hs₁ (le_max_left _ _) (Nat.dvd_lcm_left _ _))
          (hiter_add hs₂ (le_max_right _ _) (Nat.dvd_lcm_right _ _))
    · -- Equalizer
      rintro X Y f g hX _ ⟨x, hx⟩
      rcases hX x with ⟨a, b, hb, ha, hp, hs⟩
      refine ⟨a, b, hb, ha, hp, Subtype.ext ?_⟩
      have hiter : ∀ n (u : (ddsEq f g).carrier), ((ddsEq f g).step^[n] u).1 = X.step^[n] u.1 :=
        fun n u => ddsHom_iterate (Y := X) ⟨Subtype.val, fun _ => rfl⟩ n u
      rw [hiter, hiter]; exact hs
    · -- Small coproduct
      rintro I F hF ⟨i, x⟩
      rcases hF i x with ⟨a, b, hb, ha, hp, hs⟩
      refine ⟨a, b, hb, ha, hp, ?_⟩
      have hiter : ∀ n (u : (F i).carrier), (ddsCoprod F).step^[n] ⟨i, u⟩ = ⟨i, (F i).step^[n] u⟩ :=
        fun n u => (ddsHom_iterate (ddsHomInl F i) n u).symm
      rw [hiter, hiter, hs]
    · -- Coequalizer
      rintro X Y f g _ hY q
      refine Quot.inductionOn q (fun y => ?_)
      rcases hY y with ⟨a, b, hb, ha, hp, hs⟩
      refine ⟨a, b, hb, ha, hp, ?_⟩
      have hiter : ∀ n (u : Y.carrier), (ddsCoeq f g).step^[n] (Quot.mk _ u) = Quot.mk _ (Y.step^[n] u) :=
        fun n u => (ddsHom_iterate (Y := ddsCoeq f g) ⟨Quot.mk _, fun _ => rfl⟩ n u).symm
      rw [hiter, hiter, hs]
  refine ⟨hPreq, fun X => ?_⟩
  let R : DDS :=
    { carrier := { x : X.carrier // ∃ a b : ℕ, 0 < b ∧ (a : WithTop ℕ) ≤ α none ∧
        (∀ p : ℕ, Nat.Prime p → ∀ k : ℕ, p ^ k ∣ b → (k : WithTop ℕ) ≤ α (some p)) ∧
        X.step^[a + b] x = X.step^[a] x }
      step := fun x => ⟨X.step x.1, by
        rcases x.2 with ⟨a, b, hb, ha, hp, hs⟩
        refine ⟨a, b, hb, ha, hp, ?_⟩
        rw [← Function.iterate_succ_apply, Function.iterate_succ_apply',
          ← Function.iterate_succ_apply, Function.iterate_succ_apply', hs]⟩ }
  let ε : DDSHom R X := ⟨fun x => x.1, fun _ => rfl⟩
  have hR : primeQuotient α R := by
    rintro ⟨x, a, b, hb, ha, hp, hs⟩
    refine ⟨a, b, hb, ha, hp, Subtype.ext ?_⟩
    have hiter : ∀ n (u : R.carrier), (R.step^[n] u).1 = X.step^[n] u.1 :=
      fun n u => ddsHom_iterate (Y := X) ⟨Subtype.val, fun _ => rfl⟩ n u
    rw [hiter, hiter]; exact hs
  refine ⟨R, ε, hR, fun Y hY φ => ?_⟩
  let ψ : DDSHom Y R :=
    { toFun := fun y => ⟨φ.toFun y, by
        rcases hY y with ⟨a, b, hb, ha, hp, hs⟩
        refine ⟨a, b, hb, ha, hp, ?_⟩
        rw [← ddsHom_iterate, ← ddsHom_iterate, hs]⟩
      comm := fun y => Subtype.ext (φ.comm y) }
  refine ⟨ψ, fun _ => rfl, fun ψ' hψ' => ddsHom_ext (fun y => Subtype.ext (hψ' y))⟩

/-- Helper: if `X ∈ eventualBijQuotient a`, then `X.step^[k]` is injective on `Im(X.step^[a])`
and `X.step^[k]` maps `Im(X.step^[a])` onto `Im(X.step^[a])` for every `k : ℕ`. -/
private lemma eventualBij_iter_inj {a : ℕ} {X : DDS} (hX : eventualBijQuotient a X) :
    ∀ k : ℕ, ∀ x₁ x₂ : X.carrier, X.step^[a + k] x₁ = X.step^[a + k] x₂ → X.step^[a] x₁ = X.step^[a] x₂ := by
  intro k
  induction k with
  | zero => intro x₁ x₂ h; simpa using h
  | succ k ih =>
    intro x₁ x₂ h
    have h1 : X.step^[a + 1] (X.step^[k] x₁) = X.step^[a + 1] (X.step^[k] x₂) := by
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
        show a + 1 + k = a + (k + 1) by omega]; exact h
    have h2 := hX.1 _ _ h1
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at h2
    exact ih _ _ h2

private lemma eventualBij_iter_surj {a : ℕ} {X : DDS} (hX : eventualBijQuotient a X) :
    ∀ k : ℕ, ∀ x : X.carrier, ∃ y : X.carrier, X.step^[a + k] y = X.step^[a] x := by
  intro k
  induction k with
  | zero => intro x; exact ⟨x, rfl⟩
  | succ k ih =>
    intro x
    obtain ⟨y, hy⟩ := ih x
    obtain ⟨z, hz⟩ := hX.2 y
    refine ⟨z, ?_⟩
    calc X.step^[a + (k + 1)] z
        = X.step^[k] (X.step^[a + 1] z) := by rw [← Function.iterate_add_apply]; congr 1; omega
      _ = X.step^[k] (X.step^[a] y) := by rw [hz]
      _ = X.step^[a + k] y := by rw [← Function.iterate_add_apply]; congr 1; omega
      _ = X.step^[a] x := hy

/-- Proposition 3.12: `eventualBijQuotient a` is a quotient topos (`IsQuotient`). -/
private lemma eventualBijQuotient_isQuotient (a : ℕ) :
    IsQuotient (eventualBijQuotient a) := by
  have hPreq : IsPrequotient (eventualBijQuotient a) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- Isomorphism
      rintro X Y ⟨f, g, hfg, hgf⟩ hX
      constructor
      · intro y₁ y₂ h
        have h1 := congrArg g.toFun h
        rw [ddsHom_iterate, ddsHom_iterate] at h1
        have h2 := hX.1 _ _ h1
        have h3 := congrArg f.toFun h2
        rw [ddsHom_iterate, ddsHom_iterate, hgf, hgf] at h3
        exact h3
      · intro y
        obtain ⟨x, hx⟩ := hX.2 (g.toFun y)
        refine ⟨f.toFun x, ?_⟩
        rw [← ddsHom_iterate, hx, ddsHom_iterate, hgf]
    · -- Unit
      exact ⟨fun _ _ _ => rfl, fun _ => ⟨PUnit.unit, rfl⟩⟩
    · -- Product
      rintro X Y hX hY
      have hpi : ∀ n (u : X.carrier) (v : Y.carrier),
          (ddsProd X Y).step^[n] (u, v) = (X.step^[n] u, Y.step^[n] v) := fun n u v =>
        Prod.ext (ddsHom_iterate (ddsHomFst _ _) n (u, v)) (ddsHom_iterate (ddsHomSnd _ _) n (u, v))
      constructor
      · rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
        rw [hpi, hpi] at h ⊢
        exact Prod.ext (hX.1 _ _ (congrArg Prod.fst h)) (hY.1 _ _ (congrArg Prod.snd h))
      · rintro ⟨x, y⟩
        obtain ⟨x', hx'⟩ := hX.2 x
        obtain ⟨y', hy'⟩ := hY.2 y
        exact ⟨(x', y'), by rw [hpi, hpi, hx', hy']⟩
    · -- Equalizer
      rintro X Y f g hX hY
      have hiter : ∀ n (u : (ddsEq f g).carrier), ((ddsEq f g).step^[n] u).1 = X.step^[n] u.1 :=
        fun n u => ddsHom_iterate (Y := X) ⟨Subtype.val, fun _ => rfl⟩ n u
      constructor
      · intro u₁ u₂ h
        apply Subtype.ext
        rw [hiter, hiter]
        exact hX.1 u₁.1 u₂.1 (by simpa [hiter] using congrArg Subtype.val h)
      · intro u
        obtain ⟨w, hw⟩ := eventualBij_iter_surj hX (a + 1) u.1
        have hy_mem : f.toFun (X.step^[a] w) = g.toFun (X.step^[a] w) := by
          have h1 : Y.step^[a + (a + 1)] (f.toFun w) = Y.step^[a + (a + 1)] (g.toFun w) := by
            rw [← ddsHom_iterate, ← ddsHom_iterate, hw, ddsHom_iterate, ddsHom_iterate, u.2]
          have h2 := eventualBij_iter_inj hY (a + 1) (f.toFun w) (g.toFun w) h1
          rwa [← ddsHom_iterate, ← ddsHom_iterate] at h2
        refine ⟨⟨X.step^[a] w, hy_mem⟩, Subtype.ext ?_⟩
        rw [hiter, hiter, ← Function.iterate_add_apply, show a + 1 + a = a + (a + 1) by omega]
        exact hw
    · -- Small coproduct
      rintro I F hF
      have hiter : ∀ n (i : I) (u : (F i).carrier), (ddsCoprod F).step^[n] ⟨i, u⟩ = ⟨i, (F i).step^[n] u⟩ :=
        fun n i u => (ddsHom_iterate (ddsHomInl F i) n u).symm
      constructor
      · rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ h
        rw [hiter, hiter] at h ⊢
        have hi : i₁ = i₂ := congrArg Sigma.fst h
        subst hi
        exact Sigma.ext rfl (heq_of_eq ((hF i₁).1 x₁ x₂ (eq_of_heq (Sigma.mk.inj h).2)))
      · rintro ⟨i, x⟩
        obtain ⟨y, hy⟩ := (hF i).2 x
        exact ⟨⟨i, y⟩, by rw [hiter, hiter, hy]⟩
    · -- Coequalizer
      rintro X Y f g hX hY
      let rel : Y.carrier → Y.carrier → Prop := fun y₁ y₂ => ∃ x : X.carrier, f.toFun x = y₁ ∧ g.toFun x = y₂
      have hiter : ∀ n (u : Y.carrier), (ddsCoeq f g).step^[n] (Quot.mk rel u) = Quot.mk rel (Y.step^[n] u) :=
        fun n u => (ddsHom_iterate (Y := ddsCoeq f g) ⟨Quot.mk _, fun _ => rfl⟩ n u).symm
      constructor
      · intro q₁ q₂ h
        refine Quot.inductionOn q₁ (fun y₁ => Quot.inductionOn q₂ (fun y₂ h => ?_)) h
        rw [hiter, hiter] at h ⊢
        -- Use `EqvGen rel (Y.step^[a+1] y₁) (Y.step^[a+1] y₂)` to deduce `Quot.mk rel (Y.step^[a] y₁) = Quot.mk rel (Y.step^[a] y₂)`
        have heqv : Relation.EqvGen rel (Y.step^[a + 1] y₁) (Y.step^[a + 1] y₂) := Quot.eq.mp h
        -- Key lifting lemma: for any `z₁, z₂`, if `EqvGen rel z₁ z₂`, then for any `u₁, u₂` with
        -- `Y.step^[a + 1] u₁ = Y.step^[a] z₁` and `Y.step^[a + 1] u₂ = Y.step^[a] z₂`,
        -- `Quot.mk rel (Y.step^[a] u₁) = Quot.mk rel (Y.step^[a] u₂)`!
        have hlift : ∀ z₁ z₂ : Y.carrier, Relation.EqvGen rel z₁ z₂ →
            ∀ u₁ u₂ : Y.carrier, Y.step^[a + 1] (Y.step^[a] u₁) = Y.step^[a] z₁ →
              Y.step^[a + 1] (Y.step^[a] u₂) = Y.step^[a] z₂ →
              Quot.mk rel (Y.step^[a] u₁) = Quot.mk rel (Y.step^[a] u₂) := by
          intro z₁ z₂ hrel
          induction hrel with
          | refl z =>
            intro u₁ u₂ h1 h2
            have heq : Y.step^[a + (a + 1)] u₁ = Y.step^[a + (a + 1)] u₂ :=
              calc Y.step^[a + (a + 1)] u₁
                  = Y.step^[a + 1] (Y.step^[a] u₁) := by rw [Nat.add_comm a (a + 1), Function.iterate_add_apply]
                _ = Y.step^[a] z := h1
                _ = Y.step^[a + 1] (Y.step^[a] u₂) := h2.symm
                _ = Y.step^[a + (a + 1)] u₂ := by rw [← Function.iterate_add_apply, Nat.add_comm (a + 1) a]
            rw [eventualBij_iter_inj hY (a + 1) u₁ u₂ heq]
          | symm z₁ z₂ _ ih =>
            intro u₁ u₂ h1 h2; exact (ih u₂ u₁ h2 h1).symm
          | trans z₁ z₂ z₃ _ _ ih1 ih2 =>
            intro u₁ u₃ h1 h3
            obtain ⟨u₂, hu₂⟩ := eventualBij_iter_surj hY (a + 1) z₂
            have h2 : Y.step^[a + 1] (Y.step^[a] u₂) = Y.step^[a] z₂ := by
              rw [← Function.iterate_add_apply, show a + 1 + a = a + (a + 1) by omega]; exact hu₂
            exact (ih1 u₁ u₂ h1 h2).trans (ih2 u₂ u₃ h2 h3)
          | rel z₁ z₂ hr =>
            rcases hr with ⟨x, rfl, rfl⟩
            intro u₁ u₂ h1 h2
            obtain ⟨w, hw⟩ := eventualBij_iter_surj hX (a + 1) x
            have hfw : Y.step^[a + (a + 1)] u₁ = Y.step^[a + (a + 1)] (f.toFun w) :=
              calc Y.step^[a + (a + 1)] u₁
                  = Y.step^[a + 1] (Y.step^[a] u₁) := by rw [Nat.add_comm a (a + 1), Function.iterate_add_apply]
                _ = Y.step^[a] (f.toFun x) := h1
                _ = f.toFun (X.step^[a] x) := (ddsHom_iterate f a x).symm
                _ = f.toFun (X.step^[a + (a + 1)] w) := by rw [hw]
                _ = Y.step^[a + (a + 1)] (f.toFun w) := ddsHom_iterate f (a + (a + 1)) w
            have hgw : Y.step^[a + (a + 1)] u₂ = Y.step^[a + (a + 1)] (g.toFun w) :=
              calc Y.step^[a + (a + 1)] u₂
                  = Y.step^[a + 1] (Y.step^[a] u₂) := by rw [Nat.add_comm a (a + 1), Function.iterate_add_apply]
                _ = Y.step^[a] (g.toFun x) := h2
                _ = g.toFun (X.step^[a] x) := (ddsHom_iterate g a x).symm
                _ = g.toFun (X.step^[a + (a + 1)] w) := by rw [hw]
                _ = Y.step^[a + (a + 1)] (g.toFun w) := ddsHom_iterate g (a + (a + 1)) w
            rw [eventualBij_iter_inj hY (a + 1) u₁ (f.toFun w) hfw,
              eventualBij_iter_inj hY (a + 1) u₂ (g.toFun w) hgw,
              ← ddsHom_iterate, ← ddsHom_iterate]
            exact Quot.sound ⟨X.step^[a] w, rfl, rfl⟩
        exact hlift _ _ heqv y₁ y₂
          (by rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_comm])
          (by rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_comm])
      · intro q
        refine Quot.inductionOn q (fun y => ?_)
        obtain ⟨y', hy'⟩ := hY.2 y
        exact ⟨Quot.mk rel y', by rw [hiter, hiter, hy']⟩
  -- Right adjoint `R_a(X)` = pairs `(x, s : ℤ → X)` with `∀ k, X.step (s k) = s (k + 1)` and `X.step^[a] x = s 0`
  refine ⟨hPreq, fun X => ?_⟩
  let R : DDS :=
    { carrier := { p : X.carrier × (ℤ → X.carrier) // (∀ k : ℤ, X.step (p.2 k) = p.2 (k + 1)) ∧ X.step^[a] p.1 = p.2 0 }
      step := fun p => ⟨(X.step p.1.1, fun k => p.1.2 (k + 1)), ⟨fun k => p.2.1 (k + 1), by
        dsimp only
        rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', p.2.2, p.2.1 0]⟩⟩ }
  have hR_iter : ∀ (n : ℕ) (p : R.carrier),
      (R.step^[n] p).1 = (X.step^[n] p.1.1, fun k => p.1.2 (k + (n : ℤ))) := by
    intro n
    induction n with
    | zero => intro p; simp
    | succ n ih =>
      intro p
      rw [Function.iterate_succ_apply, ih]
      apply Prod.ext
      · exact (Function.iterate_succ_apply X.step n p.1.1).symm
      · funext k; dsimp only [R]; exact congrArg p.1.2 (by push_cast; ring)
  have hR_eb : eventualBijQuotient a R := by
    constructor
    · intro p₁ p₂ h
      have hv := congrArg Subtype.val h
      rw [hR_iter, hR_iter] at hv
      have hseq : ∀ k : ℤ, p₁.1.2 k = p₂.1.2 k := by
        intro k
        have hfun := congrFun (congrArg Prod.snd hv) (k - ((a + 1 : ℕ) : ℤ))
        simpa using hfun
      apply Subtype.ext
      rw [hR_iter, hR_iter]
      apply Prod.ext
      · rw [p₁.2.2, p₂.2.2, hseq 0]
      · funext k; exact hseq _
    · intro p
      -- Preimage of `R.step^[a] p` under `R.step^[a+1]` is `(p.1.2 (-a - 1), fun k => p.1.2 (k - 1))`!
      have hseq_iter : ∀ (n : ℕ) (k : ℤ), X.step^[n] (p.1.2 k) = p.1.2 (k + (n : ℤ)) := by
        intro n
        induction n with
        | zero => intro k; simp
        | succ n ih =>
          intro k
          rw [Function.iterate_succ_apply, p.2.1 k, ih (k + 1)]
          exact congrArg p.1.2 (by push_cast; ring)
      let q : R.carrier := ⟨(p.1.2 (-(a : ℤ) - 1), fun k => p.1.2 (k - 1)),
        ⟨fun k => by rw [p.2.1 (k - 1)]; exact congrArg p.1.2 (by ring), by
          rw [hseq_iter a (-(a : ℤ) - 1)]; exact congrArg p.1.2 (by ring)⟩⟩
      refine ⟨q, Subtype.ext ?_⟩
      rw [hR_iter, hR_iter]
      apply Prod.ext
      · dsimp only [q]
        rw [hseq_iter (a + 1) (-(a : ℤ) - 1), p.2.2]
        exact congrArg p.1.2 (by push_cast; ring)
      · funext k; dsimp only [q]; exact congrArg p.1.2 (by push_cast; ring)
  let ε : DDSHom R X := ⟨fun p => p.1.1, fun _ => rfl⟩
  refine ⟨R, ε, hR_eb, fun Y hY φ => ?_⟩
  -- For `Y ∈ eventualBijQuotient a`, every `y ∈ Y` has a unique bi-infinite orbit `orb y : ℤ → Y`
  -- with `orb y 0 = Y.step^[a] y`, `∀ k, Y.step (orb y k) = orb y (k + 1)`, and `∀ k, orb y k ∈ Im(Y.step^[a])`
  have horb_ex : ∀ y : Y.carrier, ∃ t : ℤ → Y.carrier,
      t 0 = Y.step^[a] y ∧ (∀ k : ℤ, Y.step (t k) = t (k + 1)) ∧ (∀ k : ℤ, ∃ w : Y.carrier, Y.step^[a] w = t k) := by
    intro y
    -- Backward orbit from `Y.step^[a] y`
    have hback : ∀ n : ℕ, ∃ w : Y.carrier, Y.step^[a + n] w = Y.step^[a] y := fun n =>
      eventualBij_iter_surj hY n y
    let t : ℤ → Y.carrier := fun k =>
      open Classical in
      if 0 ≤ k then Y.step^[k.toNat] (Y.step^[a] y)
      else Y.step^[a] (Classical.choose (hback (-k).toNat))
    refine ⟨t, by simp [t], ?_, ?_⟩
    · intro k
      dsimp only [t]
      by_cases hk : 0 ≤ k
      · have hk1 : 0 ≤ k + 1 := by omega
        rw [if_pos hk, if_pos hk1, show (k + 1).toNat = k.toNat + 1 by omega, Function.iterate_succ_apply']
      · by_cases hk1 : 0 ≤ k + 1
        · have hkeq : k = -1 := by omega
          rw [if_neg hk, if_pos hk1, hkeq]
          simp only [neg_add_cancel, Int.toNat_zero, Function.iterate_zero_apply, neg_neg, Int.toNat_one]
          have hs := Classical.choose_spec (hback 1)
          rw [← Function.iterate_succ_apply' Y.step]
          exact hs
        · rw [if_neg hk, if_neg hk1]
          have h1 := Classical.choose_spec (hback (-k).toNat)
          have h2 := Classical.choose_spec (hback (-(k + 1)).toNat)
          have heq : Y.step^[a + (-(k + 1)).toNat] (Y.step (Classical.choose (hback (-k).toNat))) =
              Y.step^[a + (-(k + 1)).toNat] (Classical.choose (hback (-(k + 1)).toNat)) := by
            rw [← Function.iterate_succ_apply,
              show (a + (-(k + 1)).toNat).succ = a + (-k).toNat by omega,
              h1, h2]
          have hinj := eventualBij_iter_inj hY (-(k + 1)).toNat _ _ heq
          rwa [← Function.iterate_succ_apply, Function.iterate_succ_apply'] at hinj
    · intro k
      dsimp only [t]
      by_cases hk : 0 ≤ k
      · rw [if_pos hk]
        exact ⟨Y.step^[k.toNat] y, by rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]⟩
      · rw [if_neg hk]
        exact ⟨Classical.choose (hback (-k).toNat), rfl⟩
  let orb : Y.carrier → ℤ → Y.carrier := fun y => Classical.choose (horb_ex y)
  have horb_spec : ∀ y, orb y 0 = Y.step^[a] y ∧ (∀ k : ℤ, Y.step (orb y k) = orb y (k + 1)) ∧
      (∀ k : ℤ, ∃ w : Y.carrier, Y.step^[a] w = orb y k) := fun y => Classical.choose_spec (horb_ex y)
  have horb_uniq : ∀ (y : Y.carrier) (t : ℤ → Y.carrier),
      t 0 = Y.step^[a] y → (∀ k : ℤ, Y.step (t k) = t (k + 1)) →
      (∀ k : ℤ, ∃ w : Y.carrier, Y.step^[a] w = t k) → ∀ k : ℤ, t k = orb y k := by
    intro y t ht0 htstep htim k
    have ht_iter : ∀ (n : ℕ) (m : ℤ), Y.step^[n] (t m) = t (m + (n : ℤ)) := by
      intro n; induction n with
      | zero => intro m; simp
      | succ n ih => intro m; rw [Function.iterate_succ_apply, htstep m, ih (m + 1)]; congr 1; push_cast; ring
    have ho_iter : ∀ (n : ℕ) (m : ℤ), Y.step^[n] (orb y m) = orb y (m + (n : ℤ)) := by
      intro n; induction n with
      | zero => intro m; simp
      | succ n ih => intro m; rw [Function.iterate_succ_apply, (horb_spec y).2.1 m, ih (m + 1)]; congr 1; push_cast; ring
    by_cases hk : 0 ≤ k
    · set n := k.toNat
      have hn : k = (n : ℤ) := by omega
      rw [hn, show (n : ℤ) = 0 + (n : ℤ) by ring, ← ht_iter, ← ho_iter, ht0, (horb_spec y).1]
    · set n := (-k).toNat
      have hn : k + (n : ℤ) = 0 := by omega
      obtain ⟨w₁, hw₁⟩ := htim k
      obtain ⟨w₂, hw₂⟩ := (horb_spec y).2.2 k
      have heq : Y.step^[a + n] w₁ = Y.step^[a + n] w₂ := by
        rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_add_apply,
          hw₁, hw₂, ht_iter, ho_iter, hn, ht0, (horb_spec y).1]
      rw [← hw₁, ← hw₂]
      exact eventualBij_iter_inj hY n w₁ w₂ heq
  let ψ : DDSHom Y R :=
    { toFun := fun y => ⟨(φ.toFun y, fun k => φ.toFun (orb y k)),
        ⟨fun k => by rw [← φ.comm, (horb_spec y).2.1 k],
         by dsimp only; rw [← ddsHom_iterate, (horb_spec y).1]⟩⟩
      comm := by
        intro y
        apply Subtype.ext
        apply Prod.ext
        · exact φ.comm y
        · funext k
          dsimp only [R]
          congr 1
          exact horb_uniq (Y.step y) (fun m => orb y (m + 1))
            (by rw [← (horb_spec y).2.1 0, (horb_spec y).1, ← Function.iterate_succ_apply' Y.step, Function.iterate_succ_apply])
            (fun m => (horb_spec y).2.1 (m + 1))
            (fun m => (horb_spec y).2.2 (m + 1)) k |>.symm }
  refine ⟨ψ, fun _ => rfl, fun ψ' hψ' => ddsHom_ext (fun y => ?_)⟩
  apply Subtype.ext
  apply Prod.ext
  · exact hψ' y
  · funext k
    -- Show `(ψ' y).1.2 k = φ (orb y k)` by shifting `k` using `ψ'.comm`!
    have hψ'_iter : ∀ (n : ℕ) (u : Y.carrier) (m : ℤ), (ψ'.toFun (Y.step^[n] u)).1.2 m = (ψ'.toFun u).1.2 (m + (n : ℤ)) := by
      intro n
      induction n with
      | zero => intro u m; simp
      | succ n ih =>
        intro u m
        rw [Function.iterate_succ_apply, ih (Y.step u) m]
        have hc := congrFun (congrArg Prod.snd (congrArg Subtype.val (ψ'.comm u))) (m + (n : ℤ))
        dsimp only [R] at hc
        rw [hc]; exact congrArg (ψ'.toFun u).1.2 (by push_cast; ring)
    have hψ'_neg : ∀ (n : ℕ) (u : Y.carrier) (m : ℤ), (ψ'.toFun u).1.2 m = (ψ'.toFun (Y.step^[n] u)).1.2 (m - (n : ℤ)) := by
      intro n u m
      rw [hψ'_iter n u (m - (n : ℤ)), sub_add_cancel]
    -- Write `orb y k = Y.step^[a] w` and compare at `0`!
    have h0_eq : ∀ u : Y.carrier, (ψ'.toFun u).1.2 0 = φ.toFun (Y.step^[a] u) := by
      intro u
      have hε : (ψ'.toFun u).1.1 = φ.toFun u := hψ' u
      rw [← (ψ'.toFun u).2.2, hε, ← ddsHom_iterate]
    have ho_iter : ∀ (n : ℕ) (m : ℤ), Y.step^[n] (orb y m) = orb y (m + (n : ℤ)) := by
      intro n; induction n with
      | zero => intro m; simp
      | succ n ih => intro m; rw [Function.iterate_succ_apply, (horb_spec y).2.1 m, ih (m + 1)]; congr 1; push_cast; ring
    by_cases hk : 0 ≤ k
    · set n := k.toNat
      have hn : k = (n : ℤ) := by omega
      change (ψ'.toFun y).1.2 k = φ.toFun (orb y k)
      conv_lhs => rw [hn, show (n : ℤ) = 0 + (n : ℤ) by ring]
      rw [← hψ'_iter n y 0, h0_eq,
        ← Function.iterate_add_apply, Nat.add_comm a n, Function.iterate_add_apply,
        ← (horb_spec y).1, ho_iter, zero_add, ← hn]
    · set n := (-k).toNat
      have hn : k = -(n : ℤ) := by omega
      obtain ⟨w, hw⟩ := (horb_spec y).2.2 k
      have hwn : Y.step^[a] (Y.step^[n] w) = Y.step^[a] y := by
        rw [← Function.iterate_add_apply, Nat.add_comm a n, Function.iterate_add_apply, hw, ho_iter,
          show k + (n : ℤ) = 0 by omega, (horb_spec y).1]
      have hψ'_eq_a : (ψ'.toFun (Y.step^[n] w)).1.2 = (ψ'.toFun y).1.2 := by
        have h1 : R.step^[a] (ψ'.toFun (Y.step^[n] w)) = R.step^[a] (ψ'.toFun y) := by
          rw [← ddsHom_iterate, ← ddsHom_iterate, hwn]
        have h2 := congrFun (congrArg Prod.snd (congrArg Subtype.val h1))
        funext m
        have h3 := h2 (m - (a : ℤ))
        rw [hR_iter, hR_iter] at h3
        simpa using h3
      change (ψ'.toFun y).1.2 k = φ.toFun (orb y k)
      rw [← hψ'_eq_a]
      conv_lhs => rw [hn, show -(n : ℤ) = 0 - (n : ℤ) by ring]
      rw [← hψ'_neg n w 0, h0_eq, hw]

/-- Membership of `canonT a b` in `eventualBijQuotient A` iff `a ≤ A`. -/
private lemma canonT_mem_eventualBij_iff (A a b : ℕ) :
    eventualBijQuotient A (canonT a b) ↔ a ≤ A := by
  constructor
  · intro hEB
    by_contra hlt
    push Not at hlt
    -- `Sum.inl ⟨A, hlt⟩` and `Sum.inr (-1)`? Wait: even simpler!
    -- Compare `Sum.inl ⟨A, hlt⟩` (whose `step^[A]` is `inl 0`, `step^[A+1]` is `inr 0`)
    -- with `Sum.inr (-((A + 1 : ℕ) : ZMod b))` (whose `step^[A]` is `inr (-1)`, `step^[A+1]` is `inr 0`)!
    have h1 : (canonT a b).step^[A + 1] (Sum.inl ⟨A, hlt⟩) = Sum.inr (0 : ZMod b) := by
      rw [canonT_step_iterate_inl_gt a b hlt (Nat.lt_succ_self A)]; simp
    have h2 : (canonT a b).step^[A + 1] (Sum.inr (-((A + 1 : ℕ) : ZMod b))) = Sum.inr (0 : ZMod b) := by
      rw [canonT_step_iterate_inr, neg_add_cancel]
    have heq := hEB.1 _ _ (h1.trans h2.symm)
    rw [canonT_step_iterate_inl_le a b hlt (le_refl A), canonT_step_iterate_inr] at heq
    exact Sum.inl_ne_inr heq
  · intro hle
    have him : ∀ s : (canonT a b).carrier, ∃ z : ZMod b, (canonT a b).step^[A] s = Sum.inr z := by
      intro s
      cases s with
      | inr z => exact ⟨z + (A : ZMod b), canonT_step_iterate_inr a b A z⟩
      | inl k =>
        exact ⟨((A - (k.1 + 1) : ℕ) : ZMod b), canonT_step_iterate_inl_gt a b k.2 (by omega)⟩
    constructor
    · intro s₁ s₂ h
      obtain ⟨z₁, hz₁⟩ := him s₁
      obtain ⟨z₂, hz₂⟩ := him s₂
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hz₁, hz₂] at h
      have hz : z₁ + 1 = z₂ + 1 := Sum.inr.inj h
      rw [hz₁, hz₂, add_right_cancel hz]
    · intro s
      obtain ⟨z, hz⟩ := him s
      refine ⟨Sum.inr (z - ((A + 1 : ℕ) : ZMod b)), ?_⟩
      rw [canonT_step_iterate_inr, hz]; congr 1; ring

/-- Membership of `canonT a b` in `primeQuotient α` iff `0 < b`, `a ≤ α none`, and
`∀ p prime, ∀ k, p^k ∣ b → k ≤ α (some p)`. -/
private lemma canonT_mem_primeQuotient_iff (α : Option ℕ → WithTop ℕ) (a b : ℕ) :
    primeQuotient α (canonT a b) ↔
      0 < b ∧ (a : WithTop ℕ) ≤ α none ∧
      ∀ p : ℕ, Nat.Prime p → ∀ k : ℕ, p ^ k ∣ b → (k : WithTop ℕ) ≤ α (some p) := by
  constructor
  · intro hPQ
    -- Test on `Sum.inr 0` for `b`
    rcases hPQ (Sum.inr 0) with ⟨a₀, b₀, hb₀, _, hp₀, hs₀⟩
    rw [canonT_step_iterate_inr, canonT_step_iterate_inr] at hs₀
    have hb_pos : 0 < b := by
      by_contra h0
      have hb0 : b = 0 := by omega
      subst hb0
      have h1 : (0 : ℤ) + ((a₀ + b₀ : ℕ) : ℤ) = (0 : ℤ) + (a₀ : ℤ) := Sum.inr.inj hs₀
      omega
    have hb_dvd : b ∣ b₀ := by
      have h1 : ((a₀ + b₀ : ℕ) : ZMod b) = ((a₀ : ℕ) : ZMod b) := by simpa using Sum.inr.inj hs₀
      rw [Nat.cast_add] at h1
      have h2 : ((b₀ : ℕ) : ZMod b) = 0 := add_left_cancel (a := (a₀ : ZMod b)) (by simpa using h1)
      exact (ZMod.natCast_eq_zero_iff b₀ b).mp h2
    have ha_le : (a : WithTop ℕ) ≤ α none := by
      cases a with
      | zero => simp
      | succ a' =>
        rcases hPQ (Sum.inl ⟨a', Nat.lt_succ_self a'⟩) with ⟨a₁, b₁, hb₁, ha₁, _, hs₁⟩
        have ha1_ge : a' + 1 ≤ a₁ := by
          by_contra hlt
          push Not at hlt
          conv_rhs at hs₁ => rw [canonT_step_iterate_inl_le (a' + 1) b (Nat.lt_succ_self a') (by omega)]
          by_cases hgt : a' < a₁ + b₁
          · rw [canonT_step_iterate_inl_gt (a' + 1) b (Nat.lt_succ_self a') hgt] at hs₁
            exact Sum.inr_ne_inl hs₁
          · rw [canonT_step_iterate_inl_le (a' + 1) b (Nat.lt_succ_self a') (by omega)] at hs₁
            have hfin := congrArg Fin.val (Sum.inl.inj hs₁)
            dsimp at hfin; omega
        exact le_trans (WithTop.coe_le_coe.mpr ha1_ge) ha₁
    refine ⟨hb_pos, ha_le, fun p hp k hk => hp₀ p hp k (dvd_trans hk hb_dvd)⟩
  · rintro ⟨hb_pos, ha_le, hp_le⟩ s
    refine ⟨a, b, hb_pos, ha_le, hp_le, ?_⟩
    cases s with
    | inr z =>
      rw [canonT_step_iterate_inr, canonT_step_iterate_inr, Nat.cast_add, ZMod.natCast_self, add_zero]
    | inl k =>
      rw [canonT_step_iterate_inl_gt a b k.2 (by omega), canonT_step_iterate_inl_gt a b k.2 (by omega)]
      congr 1
      have hsub : a + b - (k.1 + 1) = (a - (k.1 + 1)) + b := by omega
      rw [hsub, Nat.cast_add, ZMod.natCast_self, add_zero]

private lemma preq_iff_of_core_zero {X : DDS} (hX : IsConn X) (x₀ : X.carrier)
    (hb0 : elemPeriod X x₀ = 0) (γ : DDSHom (canonT 0 0) X) (hγ : Function.Injective γ.toFun)
    {P : DDS → Prop} (hP : IsPrequotient P) :
    P X ↔ ∀ x : X.carrier, P (canonT (heightRel hX γ x) 0) := by
  have h : ∀ (b : ℕ) (hb : elemPeriod X x₀ = b) (γ : DDSHom (canonT 0 b) X),
      Function.Injective γ.toFun → (P X ↔ ∀ x : X.carrier, P (canonT (heightRel hX γ x) b)) := by
    intro b hb
    subst hb
    intro γ hγ
    exact preq_iff_of_core hX x₀ γ hγ hP
  exact h 0 hb0 γ hγ

/-- Fundamental classification of any prequotient `P` from its ideal `I_P = {(a, b) | P (canonT a b)}`. -/
private lemma preq_classification (P : DDS → Prop) (hP : IsPrequotient P) :
    (∀ X : DDS, P X) ∨
    (∃ A : ℕ, ∀ X : DDS, P X ↔ eventualBijQuotient A X) ∨
    (∃ α : Option ℕ → WithTop ℕ, ∀ X : DDS, P X ↔ primeQuotient α X) := by
  -- Helper: any two prequotients agreeing on all `canonT a b` are equal!
  have heq_of_canonT : ∀ (Q₁ Q₂ : DDS → Prop), IsPrequotient Q₁ → IsPrequotient Q₂ →
      (∀ a b : ℕ, Q₁ (canonT a b) ↔ Q₂ (canonT a b)) → ∀ X : DDS, Q₁ X ↔ Q₂ X := by
    intro Q₁ Q₂ hQ₁ hQ₂ hagree X
    rw [preq_iff_connComp hQ₁, preq_iff_connComp hQ₂]
    apply forall_congr'
    intro c
    set Y := connComp X c
    have hY : IsConn Y := connComp_isConn X c
    obtain ⟨y₀⟩ := hY.1
    by_cases hb : 0 < elemPeriod Y y₀
    · obtain ⟨γ, hγ⟩ := exists_core_of_pos_period hY y₀ hb
      rw [preq_iff_of_core hY y₀ γ hγ hQ₁, preq_iff_of_core hY y₀ γ hγ hQ₂]
      exact forall_congr' (fun y => hagree _ _)
    · have hb0 : elemPeriod Y y₀ = 0 := by omega
      by_cases hcore : ∃ α : DDSHom (canonT 0 0) Y, ∀ β : DDSHom (canonT 0 0) Y, Set.range β.toFun = Set.range α.toFun
      · rcases hcore with ⟨γ, _⟩
        have hγ : Function.Injective γ.toFun := hom_from_Z_inj hY y₀ hb0 γ
        rw [preq_iff_of_core_zero hY y₀ hb0 γ hγ hQ₁, preq_iff_of_core_zero hY y₀ hb0 γ hγ hQ₂]
        exact forall_congr' (fun y => hagree _ _)
      · -- No unique core ⇒ `ddsNat ≤_gen Y` ⇒ `Q Y ↔ ∀ a b, Q (canonT a b)`!
        have hgen : GenLe ddsNat Y := by
          by_cases hex : Nonempty (DDSHom (canonT 0 0) Y)
          · rcases hex with ⟨α⟩
            push Not at hcore
            obtain ⟨β, hβ⟩ := hcore α
            exact genLe_ddsNat_of_two_Z hY y₀ hb0 α β hβ.symm
          · exact genLe_ddsNat_of_no_Z hY y₀ hb0 (not_nonempty_iff.mp hex)
        have hiff : ∀ (Q : DDS → Prop), IsPrequotient Q → (Q Y ↔ ∀ a : ℕ, Q (canonT a 0)) := by
          intro Q hQ; constructor
          · intro hQY a; exact genLe_ddsNat (canonT a 0) Q hQ (hgen Q hQ hQY)
          · intro hall; exact genLe_ddsNat Y Q hQ (genLe_ddsNat_canonTInf_zero Q hQ (genLe_canonTInf_of_all hQ 0 hall))
        rw [hiff Q₁ hQ₁, hiff Q₂ hQ₂]
        exact forall_congr' (fun a => hagree a 0)
  by_cases h00 : P (canonT 0 0)
  · -- Case 1: `(0, 0) ∈ I_P`
    by_cases hunb : ∀ a : ℕ, P (canonT a 0)
    · left
      intro X
      exact genLe_ddsNat X P hP (genLe_ddsNat_canonTInf_zero P hP (genLe_canonTInf_of_all hP 0 hunb))
    · right; left
      push Not at hunb
      set a_bad := Nat.find hunb
      have hbad_pos : 0 < a_bad := by
        by_contra h0
        have ha0 : a_bad = 0 := by omega
        have hspec : ¬ P (canonT a_bad 0) := Nat.find_spec hunb
        rw [ha0] at hspec; exact hspec h00
      refine ⟨a_bad - 1, heq_of_canonT P (eventualBijQuotient (a_bad - 1)) hP
        (eventualBijQuotient_isQuotient (a_bad - 1)).1 (fun a b => ?_)⟩
      rw [canonT_mem_eventualBij_iff]
      constructor
      · intro hPab
        by_contra hgt
        push Not at hgt
        have hPa1 : P (canonT a_bad 1) :=
          genLe_canonT_height (by omega) P hP (genLe_canonT_a_one a b P hP hPab)
        have hPa0 : P (canonT a_bad 0) := genLe_canonT_prod a_bad 0 P hP (preq_prod hP hPa1 h00)
        exact Nat.find_spec hunb hPa0
      · intro hle
        have hgood : P (canonT (a_bad - 1) 0) := by
          by_contra hnot
          exact Nat.find_min hunb (show a_bad - 1 < a_bad by omega) hnot
        exact genLe_canonT_mono hle (dvd_zero b) P hP hgood
  · -- Case 2: `(0, 0) ∉ I_P`, construct `α : Option ℕ → WithTop ℕ`
    right; right
    let α : Option ℕ → WithTop ℕ
      | none => ⨆ (a : { a : ℕ // P (canonT a 1) }), (a.1 : WithTop ℕ)
      | some p => ⨆ (k : { k : ℕ // P (canonT 0 (p ^ k)) }), (k.1 : WithTop ℕ)
    refine ⟨α, heq_of_canonT P (primeQuotient α) hP (primeQuotient_isQuotient α).1 (fun a b => ?_)⟩
    rw [canonT_mem_primeQuotient_iff]
    constructor
    · intro hPab
      have hb_pos : 0 < b := by
        by_contra h0
        have hb0 : b = 0 := by omega
        subst hb0
        exact h00 (genLe_canonT_zero_b a 0 P hP hPab)
      have ha_le : (a : WithTop ℕ) ≤ α none := by
        have hPa1 : P (canonT a 1) := genLe_canonT_a_one a b P hP hPab
        exact le_iSup (fun s : { a : ℕ // P (canonT a 1) } => (s.1 : WithTop ℕ)) ⟨a, hPa1⟩
      have hp_le : ∀ p : ℕ, Nat.Prime p → ∀ k : ℕ, p ^ k ∣ b → (k : WithTop ℕ) ≤ α (some p) := by
        intro p _ k hk
        have hPpk : P (canonT 0 (p ^ k)) := genLe_canonT_mono (Nat.zero_le a) hk P hP hPab
        exact le_iSup (fun s : { k : ℕ // P (canonT 0 (p ^ k)) } => (s.1 : WithTop ℕ)) ⟨k, hPpk⟩
      exact ⟨hb_pos, ha_le, hp_le⟩
    · rintro ⟨hb_pos, ha_le, hp_le⟩
      -- Show `P (canonT a 1)` from `(a : WithTop ℕ) ≤ α none`
      have hPa1 : P (canonT a 1) := by
        by_cases ha0 : a = 0
        · subst ha0
          refine preq_iso hP ?_ (preq_unit hP)
          exact ddsIso_of_equiv
            { toFun := fun _ => Sum.inr 0
              invFun := fun _ => PUnit.unit
              left_inv := fun u => by cases u; rfl
              right_inv := fun s => by cases s with | inl k => exact Fin.elim0 k | inr z => exact congrArg Sum.inr (Subsingleton.elim _ _) }
            (fun _ => rfl)
        · have hlt : ((a - 1 : ℕ) : WithTop ℕ) < α none :=
            lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (show a - 1 < a by omega)) ha_le
          obtain ⟨⟨a', ha'⟩, hgt⟩ : ∃ s : { a : ℕ // P (canonT a 1) }, ((a - 1 : ℕ) : WithTop ℕ) < (s.1 : WithTop ℕ) := by
            by_contra hall
            push Not at hall
            exact not_lt_of_ge (iSup_le hall) hlt
          have hgt' : a - 1 < a' := WithTop.coe_lt_coe.mp hgt
          have ha_le' : a ≤ a' := by omega
          exact genLe_canonT_height ha_le' P hP ha'
      -- Show `P (canonT 0 b)` by strong induction on `b > 0` using prime powers and `genLe_canonT_lcm`!
      have hP0b : P (canonT 0 b) := by
        have hP01 : P (canonT 0 1) := genLe_canonT_zero_b 0 1 P hP
          (genLe_canonT_height (Nat.zero_le a) P hP hPa1)
        have hprime_pow : ∀ p : ℕ, Nat.Prime p → ∀ k : ℕ, p ^ k ∣ b → P (canonT 0 (p ^ k)) := by
          intro p hp k hk
          by_cases hk0 : k = 0
          · subst hk0; simpa using hP01
          · have hlt : ((k - 1 : ℕ) : WithTop ℕ) < α (some p) :=
              lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (show k - 1 < k by omega)) (hp_le p hp k hk)
            obtain ⟨⟨k', hk'⟩, hgt⟩ : ∃ s : { k : ℕ // P (canonT 0 (p ^ k)) }, ((k - 1 : ℕ) : WithTop ℕ) < (s.1 : WithTop ℕ) := by
              by_contra hall
              push Not at hall
              exact not_lt_of_ge (iSup_le hall) hlt
            have hgt' : k - 1 < k' := WithTop.coe_lt_coe.mp hgt
            have hk_le' : k ≤ k' := by omega
            exact genLe_canonT_period (Nat.pow_dvd_pow p hk_le') P hP hk'
        -- Write `b` as `lcm` of its prime-power factors `p ^ (b.factorization p)` for `p ∈ b.primeFactors`!
        have hb_ne : b ≠ 0 := Nat.ne_of_gt hb_pos
        have hlcm_finset : ∀ S : Finset ℕ, (∀ p ∈ S, p ∈ b.primeFactors) →
            P (canonT 0 (S.lcm (fun p => p ^ b.factorization p))) := by
          intro S
          induction S using Finset.induction_on with
          | empty => intro _; simpa using hP01
          | insert p S hpS ih =>
            intro hsub
            rw [Finset.lcm_insert]
            have hp_mem : p ∈ b.primeFactors := hsub p (Finset.mem_insert_self p S)
            have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp_mem
            have hp_dvd : p ^ b.factorization p ∣ b := Nat.ordProj_dvd b p
            have h1 := hprime_pow p hp_prime (b.factorization p) hp_dvd
            have h2 := ih (fun q hq => hsub q (Finset.mem_insert_of_mem hq))
            exact genLe_canonT_lcm _ _ P hP (preq_prod hP h1 h2)
        have hS := hlcm_finset b.primeFactors (fun _ h => h)
        have hdvd_b : b ∣ b.primeFactors.lcm (fun p => p ^ b.factorization p) := by
          have hlcm_ne : b.primeFactors.lcm (fun p => p ^ b.factorization p) ≠ 0 := by
            intro hzero
            have h0 := Finset.lcm_eq_zero_iff.mp hzero
            rcases h0 with ⟨p, hp, hp0⟩
            exact (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero) hp0
          rw [← Nat.factorization_le_iff_dvd hb_ne hlcm_ne]
          intro p
          by_cases hp : p ∈ b.primeFactors
          · have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
            have hle := Finset.dvd_lcm hp (f := fun q => q ^ b.factorization q)
            exact (hp_prime.pow_dvd_iff_le_factorization hlcm_ne).mp hle
          · have : b.factorization p = 0 := Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
            rw [this]; exact Nat.zero_le _
        exact genLe_canonT_period hdvd_b P hP hS
      exact genLe_canonT_prod a b P hP (preq_prod hP hPa1 hP0b)

/-- Construct the quotient corresponding to any ideal `I` of `ℕ × ℕ^div`. -/
private lemma exists_quotient_of_ideal (I : Set (ℕ × ℕ)) (hI : IsIdealNN I) :
    ∃ (P : DDS → Prop), IsQuotient P ∧ ∀ a b : ℕ, (a, b) ∈ I ↔ P (canonT a b) := by
  by_cases h00 : (0, 0) ∈ I
  · by_cases hall : ∀ a : ℕ, (a, 0) ∈ I
    · refine ⟨fun _ => True, ?_, fun a b => ?_⟩
      · refine ⟨⟨fun _ _ _ _ => trivial, trivial, fun _ _ _ _ => trivial,
          fun _ _ _ _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ _ _ => trivial⟩,
          fun X => ⟨X, ddsHomId X, trivial, fun _ _ φ => ⟨φ, fun _ => rfl, fun _ h => ddsHom_ext h⟩⟩⟩
      · simp only [iff_true]
        exact hI.2.1 (a, b) (a, 0) ⟨le_refl a, dvd_zero b⟩ (hall a)
    · push Not at hall
      set a_bad := Nat.find hall
      have hpos : 0 < a_bad := by
        by_contra h0
        have ha0 : a_bad = 0 := by omega
        have hs : (a_bad, 0) ∉ I := Nat.find_spec hall
        rw [ha0] at hs; exact hs h00
      refine ⟨eventualBijQuotient (a_bad - 1), eventualBijQuotient_isQuotient (a_bad - 1), fun a b => ?_⟩
      rw [canonT_mem_eventualBij_iff]
      constructor
      · intro hab
        by_contra hgt
        push Not at hgt
        have hjoin := hI.2.2 (a, b) (0, 0) hab h00
        simp only [Nat.max_zero, Nat.lcm_zero_right] at hjoin
        exact Nat.find_spec hall (hI.2.1 (a_bad, 0) (a, 0) ⟨by omega, dvd_refl 0⟩ hjoin)
      · intro hle
        have hgood : (a_bad - 1, 0) ∈ I := by
          by_contra hnot
          exact Nat.find_min hall (show a_bad - 1 < a_bad by omega) hnot
        exact hI.2.1 (a, b) (a_bad - 1, 0) ⟨hle, dvd_zero b⟩ hgood
  · let α : Option ℕ → WithTop ℕ
      | none => ⨆ (a : { a : ℕ // (a, 1) ∈ I }), (a.1 : WithTop ℕ)
      | some p => ⨆ (k : { k : ℕ // (0, p ^ k) ∈ I }), (k.1 : WithTop ℕ)
    refine ⟨primeQuotient α, primeQuotient_isQuotient α, fun a b => ?_⟩
    rw [canonT_mem_primeQuotient_iff]
    constructor
    · intro hab
      have hb_pos : 0 < b := by
        by_contra h0
        have hb0 : b = 0 := by omega
        subst hb0
        exact h00 (hI.2.1 (0, 0) (a, 0) ⟨Nat.zero_le a, dvd_refl 0⟩ hab)
      have ha_le : (a : WithTop ℕ) ≤ α none :=
        le_iSup (fun s : { a : ℕ // (a, 1) ∈ I } => (s.1 : WithTop ℕ))
          ⟨a, hI.2.1 (a, 1) (a, b) ⟨le_refl a, one_dvd b⟩ hab⟩
      have hp_le : ∀ p : ℕ, Nat.Prime p → ∀ k : ℕ, p ^ k ∣ b → (k : WithTop ℕ) ≤ α (some p) :=
        fun p _ k hk =>
          le_iSup (fun s : { k : ℕ // (0, p ^ k) ∈ I } => (s.1 : WithTop ℕ))
            ⟨k, hI.2.1 (0, p ^ k) (a, b) ⟨Nat.zero_le a, hk⟩ hab⟩
      exact ⟨hb_pos, ha_le, hp_le⟩
    · rintro ⟨hb_pos, ha_le, hp_le⟩
      have ha1 : (a, 1) ∈ I := by
        by_cases ha0 : a = 0
        · subst ha0; exact hI.1
        · have hlt : ((a - 1 : ℕ) : WithTop ℕ) < α none :=
            lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (show a - 1 < a by omega)) ha_le
          obtain ⟨⟨a', ha'⟩, hgt⟩ : ∃ s : { a : ℕ // (a, 1) ∈ I }, ((a - 1 : ℕ) : WithTop ℕ) < (s.1 : WithTop ℕ) := by
            by_contra hall
            push Not at hall
            exact not_lt_of_ge (iSup_le hall) hlt
          have hgt' : a - 1 < a' := WithTop.coe_lt_coe.mp hgt
          exact hI.2.1 (a, 1) (a', 1) ⟨by omega, dvd_refl 1⟩ ha'
      have h0b : (0, b) ∈ I := by
        have hprime_pow : ∀ p : ℕ, Nat.Prime p → ∀ k : ℕ, p ^ k ∣ b → (0, p ^ k) ∈ I := by
          intro p hp k hk
          by_cases hk0 : k = 0
          · subst hk0; simpa using hI.1
          · have hlt : ((k - 1 : ℕ) : WithTop ℕ) < α (some p) :=
              lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (show k - 1 < k by omega)) (hp_le p hp k hk)
            obtain ⟨⟨k', hk'⟩, hgt⟩ : ∃ s : { k : ℕ // (0, p ^ k) ∈ I }, ((k - 1 : ℕ) : WithTop ℕ) < (s.1 : WithTop ℕ) := by
              by_contra hall
              push Not at hall
              exact not_lt_of_ge (iSup_le hall) hlt
            have hgt' : k - 1 < k' := WithTop.coe_lt_coe.mp hgt
            exact hI.2.1 (0, p ^ k) (0, p ^ k')
              ⟨le_refl 0, Nat.pow_dvd_pow p (by omega)⟩ hk'
        have hb_ne : b ≠ 0 := Nat.ne_of_gt hb_pos
        have hlcm_finset : ∀ S : Finset ℕ, (∀ p ∈ S, p ∈ b.primeFactors) →
            (0, S.lcm (fun p => p ^ b.factorization p)) ∈ I := by
          intro S
          induction S using Finset.induction_on with
          | empty => intro _; simpa using hI.1
          | insert p S hpS ih =>
            intro hsub
            rw [Finset.lcm_insert]
            have hp_mem : p ∈ b.primeFactors := hsub p (Finset.mem_insert_self p S)
            have h1 := hprime_pow p (Nat.prime_of_mem_primeFactors hp_mem) (b.factorization p) (Nat.ordProj_dvd b p)
            have h2 := ih (fun q hq => hsub q (Finset.mem_insert_of_mem hq))
            change (0, Nat.lcm (p ^ b.factorization p) (S.lcm (fun p => p ^ b.factorization p))) ∈ I
            simpa using hI.2.2 _ _ h1 h2
        have hS := hlcm_finset b.primeFactors (fun _ h => h)
        have hdvd_b : b ∣ b.primeFactors.lcm (fun p => p ^ b.factorization p) := by
          have hlcm_ne : b.primeFactors.lcm (fun p => p ^ b.factorization p) ≠ 0 := by
            intro hzero
            rcases Finset.lcm_eq_zero_iff.mp hzero with ⟨p, hp, hp0⟩
            exact (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero) hp0
          rw [← Nat.factorization_le_iff_dvd hb_ne hlcm_ne]
          intro p
          by_cases hp : p ∈ b.primeFactors
          · exact ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hlcm_ne).mp
              (Finset.dvd_lcm hp (f := fun q => q ^ b.factorization q))
          · have : b.factorization p = 0 := Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
            rw [this]; exact Nat.zero_le _
        exact hI.2.1 (0, b) _ ⟨le_refl 0, hdvd_b⟩ hS
      have hjoin := hI.2.2 (a, 1) (0, b) ha1 h0b
      simpa using hjoin

/-- Order reflection: if two prequotients satisfy `∀ a b, P (canonT a b) → Q (canonT a b)`, then
`∀ X, P X → Q X`. -/
private lemma preq_le_of_canonT_le {P Q : DDS → Prop} (hP : IsPrequotient P) (hQ : IsPrequotient Q)
    (h : ∀ a b : ℕ, P (canonT a b) → Q (canonT a b)) : ∀ X : DDS, P X → Q X := by
  intro X hPX
  rw [preq_iff_connComp hP] at hPX
  rw [preq_iff_connComp hQ]
  intro c
  set Y := connComp X c
  have hY : IsConn Y := connComp_isConn X c
  have hPY : P Y := hPX c
  obtain ⟨y₀⟩ := hY.1
  by_cases hb : 0 < elemPeriod Y y₀
  · obtain ⟨γ, hγ⟩ := exists_core_of_pos_period hY y₀ hb
    rw [preq_iff_of_core hY y₀ γ hγ hP] at hPY
    rw [preq_iff_of_core hY y₀ γ hγ hQ]
    intro y; exact h _ _ (hPY y)
  · have hb0 : elemPeriod Y y₀ = 0 := by omega
    by_cases hcore : ∃ α : DDSHom (canonT 0 0) Y, ∀ β : DDSHom (canonT 0 0) Y, Set.range β.toFun = Set.range α.toFun
    · rcases hcore with ⟨γ, _⟩
      have hγ : Function.Injective γ.toFun := hom_from_Z_inj hY y₀ hb0 γ
      rw [preq_iff_of_core_zero hY y₀ hb0 γ hγ hP] at hPY
      rw [preq_iff_of_core_zero hY y₀ hb0 γ hγ hQ]
      intro y; exact h _ _ (hPY y)
    · have hgen : GenLe ddsNat Y := by
        by_cases hex : Nonempty (DDSHom (canonT 0 0) Y)
        · rcases hex with ⟨α⟩
          push Not at hcore
          obtain ⟨β, hβ⟩ := hcore α
          exact genLe_ddsNat_of_two_Z hY y₀ hb0 α β hβ.symm
        · exact genLe_ddsNat_of_no_Z hY y₀ hb0 (not_nonempty_iff.mp hex)
      have hall : ∀ a : ℕ, Q (canonT a 0) := fun a => h a 0 (genLe_ddsNat (canonT a 0) P hP (hgen P hP hPY))
      exact genLe_ddsNat Y Q hQ (genLe_ddsNat_canonTInf_zero Q hQ (genLe_canonTInf_of_all hQ 0 hall))

private lemma main_proof :
    (∀ P : DDS → Prop, IsPrequotient P ↔ IsQuotient P) ∧
    (∀ P : DDS → Prop, IsPrequotient P →
      (∀ X : DDS, P X) ∨
      (∃ a : ℕ, ∀ X : DDS, P X ↔ eventualBijQuotient a X) ∨
      (∃ α : Option ℕ → WithTop ℕ, ∀ X : DDS, P X ↔ primeQuotient α X)) ∧
    (∃ toIdeal : { P : DDS → Prop // IsQuotient P } → { I : Set (ℕ × ℕ) // IsIdealNN I },
      Function.Bijective toIdeal ∧
      (∀ P : { P : DDS → Prop // IsQuotient P }, ∀ ab : ℕ × ℕ,
        ab ∈ (toIdeal P).1 ↔ P.1 (canonT ab.1 ab.2)) ∧
      (∀ P Q : { P : DDS → Prop // IsQuotient P },
        (∀ X : DDS, P.1 X → Q.1 X) ↔ (toIdeal P).1 ⊆ (toIdeal Q).1)) := by
  have h1 : ∀ P : DDS → Prop, IsPrequotient P ↔ IsQuotient P := by
    intro P; constructor
    · intro hP
      rcases preq_classification P hP with hall | ⟨a, ha⟩ | ⟨α, hα⟩
      · have hEq : P = fun _ => True := funext (fun X => propext ⟨fun _ => trivial, fun _ => hall X⟩)
        rw [hEq]
        exact ⟨⟨fun _ _ _ _ => trivial, trivial, fun _ _ _ _ => trivial,
          fun _ _ _ _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ _ _ => trivial⟩,
          fun X => ⟨X, ddsHomId X, trivial, fun _ _ φ => ⟨φ, fun _ => rfl, fun _ h => ddsHom_ext h⟩⟩⟩
      · have hEq : P = eventualBijQuotient a := funext (fun X => propext (ha X))
        rw [hEq]; exact eventualBijQuotient_isQuotient a
      · have hEq : P = primeQuotient α := funext (fun X => propext (hα X))
        rw [hEq]; exact primeQuotient_isQuotient α
    · exact fun hQ => hQ.1
  refine ⟨h1, preq_classification, ?_⟩
  let toIdeal : { P : DDS → Prop // IsQuotient P } → { I : Set (ℕ × ℕ) // IsIdealNN I } := fun P =>
    ⟨{ ab : ℕ × ℕ | P.1 (canonT ab.1 ab.2) }, by
      refine ⟨?_, ?_, ?_⟩
      · refine preq_iso P.2.1 ?_ (preq_unit P.2.1)
        exact ddsIso_of_equiv
          { toFun := fun _ => Sum.inr 0
            invFun := fun _ => PUnit.unit
            left_inv := fun u => by cases u; rfl
            right_inv := fun s => by cases s with | inl k => exact Fin.elim0 k | inr z => exact congrArg Sum.inr (Subsingleton.elim _ _) }
          (fun _ => rfl)
      · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨ha, hb⟩ h2
        exact genLe_canonT_mono ha hb P.1 P.2.1 h2
      · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h1 h2
        exact genLe_canonT_join a₁ b₁ a₂ b₂ P.2.1 h1 h2⟩
  refine ⟨toIdeal, ⟨?_, ?_⟩, fun _ _ => Iff.rfl, ?_⟩
  · -- Injectivity
    intro P Q hPQ
    have hset : (toIdeal P).1 = (toIdeal Q).1 := congrArg Subtype.val hPQ
    apply Subtype.ext
    funext X
    apply propext
    constructor
    · exact preq_le_of_canonT_le P.2.1 Q.2.1 (fun a b h => by
        change (a, b) ∈ (toIdeal Q).1; rw [← hset]; exact h) X
    · exact preq_le_of_canonT_le Q.2.1 P.2.1 (fun a b h => by
        change (a, b) ∈ (toIdeal P).1; rw [hset]; exact h) X
  · -- Surjectivity
    rintro ⟨I, hI⟩
    obtain ⟨P, hPQ, hPI⟩ := exists_quotient_of_ideal I hI
    refine ⟨⟨P, hPQ⟩, Subtype.ext ?_⟩
    ext ⟨a, b⟩
    exact (hPI a b).symm
  · -- Order-isomorphism
    intro P Q
    constructor
    · intro hPQ ⟨a, b⟩ hab; exact hPQ (canonT a b) hab
    · intro hsub; exact preq_le_of_canonT_le P.2.1 Q.2.1 (fun a b hab => show (a, b) ∈ (toIdeal Q).1 from hsub hab)

end OMA.P_arxiv_2310_02647

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_02647.main :=
  OMA.P_arxiv_2310_02647.main_proof
