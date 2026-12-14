import OMAStatements.S_mo_300503

/-!
# Constructive Proof of MathOverflow 300503

Proves `OMA.S_mo_300503.main` purely constructively (zero `Classical.choice`, zero warnings):
1. Five Lemma for abelian groups + homotopical deduction of excision from Fact 1 without
   Mayer-Vietoris (Section 1).
2. Hausdorff non-cofibration counterexample `OnePointNat` (`ℕ ∪ {∞}`) answering Question 2
   negatively for every connected `T_1` interval space `I` with `t₀ ≠ t₁` (Section 2).
3. Direct chain homotopy equivalence `MappingCone(i) ≃ Q` for every degreewise
   split-injective chain map `i : C → D`, plus a non-chain-split witness (Section 3).
4. Concrete 1-periodic `𝔽₂`-chain-complex model (`ChF2` over `F2Code`) providing both the
   non-degenerate positive excision witness and the non-homotopy-pushout negative witness
   (Section 4).
-/

namespace OMA.S_mo_300503.Proof

open OMA.S_mo_300503

/-! ## Section 0: Abelian Group Helpers -/

private theorem ab_neg_zero (A : AbGroup) : A.neg A.zero = A.zero := by
  have h := A.add_neg A.zero
  rw [A.zero_add] at h
  exact h

private theorem ab_neg_add (A : AbGroup) (x : A.Carrier) : A.add (A.neg x) x = A.zero := by
  rw [A.add_comm, A.add_neg]

private theorem ab_add_left_cancel (A : AbGroup) {a b c : A.Carrier}
    (h : A.add a b = A.add a c) : b = c := by
  have h1 := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, ← A.add_assoc, ab_neg_add, A.zero_add, A.zero_add] at h1
  exact h1

private theorem ab_add_right_cancel (A : AbGroup) {a b c : A.Carrier}
    (h : A.add a c = A.add b c) : a = b := by
  rw [A.add_comm a c, A.add_comm b c] at h
  exact ab_add_left_cancel A h

private theorem ab_eq_of_sub_eq_zero (A : AbGroup) {a b : A.Carrier}
    (h : A.add a (A.neg b) = A.zero) : a = b := by
  have h1 := congrArg (fun z => A.add z b) h
  rw [A.zero_add, A.add_assoc, ab_neg_add, A.add_zero] at h1
  exact h1

private theorem ab_neg_neg (A : AbGroup) (a : A.Carrier) : A.neg (A.neg a) = a := by
  apply ab_add_left_cancel A (a := A.neg a)
  rw [A.add_neg, ab_neg_add]

private theorem ab_neg_distrib (A : AbGroup) (a b : A.Carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  apply ab_add_left_cancel A (a := A.add a b)
  rw [A.add_neg, A.add_assoc, ← A.add_assoc b (A.neg a) (A.neg b),
      A.add_comm b (A.neg a), A.add_assoc (A.neg a) b (A.neg b),
      A.add_neg, A.add_zero, A.add_neg]

private theorem ab_map_neg {A B : AbGroup} (f : AbHom A B) (x : A.Carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  apply ab_add_left_cancel B (a := f.toFun x)
  rw [← f.map_add, A.add_neg, f.map_zero, B.add_neg]

private theorem ab_iso_of_comm_square {A B C D : AbGroup}
    (f : AbHom A B) (g : AbHom C D) (u : AbHom A C) (v : AbHom B D)
    (hcomm : ∀ x, g.toFun (u.toFun x) = v.toFun (f.toFun x))
    (hu : IsAbIso u) (hv : IsAbIso v) (hg : IsAbIso g) :
    IsAbIso f := by
  constructor
  · intro x y hxy
    apply hu.1
    apply hg.1
    rw [hcomm x, hcomm y, hxy]
  · intro b
    rcases hg.2 (v.toFun b) with ⟨c, hc⟩
    rcases hu.2 c with ⟨a, ha⟩
    refine ⟨a, hv.1 _ _ ?_⟩
    rw [← hcomm a, ha, hc]

/-! ## Section 1: Clause 1 (Five Lemma and Homotopical Deduction of Excision) -/

/-- The Five Lemma for abelian groups (purely constructive, bijective homomorphisms). -/
private theorem five_lemma
    {A1 A2 A3 A4 A5 B1 B2 B3 B4 B5 : AbGroup}
    (a1 : AbHom A1 A2) (a2 : AbHom A2 A3) (a3 : AbHom A3 A4) (a4 : AbHom A4 A5)
    (b1 : AbHom B1 B2) (b2 : AbHom B2 B3) (b3 : AbHom B3 B4) (b4 : AbHom B4 B5)
    (f1 : AbHom A1 B1) (f2 : AbHom A2 B2) (f3 : AbHom A3 B3)
    (f4 : AbHom A4 B4) (f5 : AbHom A5 B5)
    (ha2 : ExactAt a1 a2) (ha3 : ExactAt a2 a3) (ha4 : ExactAt a3 a4)
    (hb2 : ExactAt b1 b2) (hb3 : ExactAt b2 b3) (hb4 : ExactAt b3 b4)
    (hc1 : ∀ x, f2.toFun (a1.toFun x) = b1.toFun (f1.toFun x))
    (hc2 : ∀ x, f3.toFun (a2.toFun x) = b2.toFun (f2.toFun x))
    (hc3 : ∀ x, f4.toFun (a3.toFun x) = b3.toFun (f3.toFun x))
    (hc4 : ∀ x, f5.toFun (a4.toFun x) = b4.toFun (f4.toFun x))
    (hf1 : IsAbIso f1) (hf2 : IsAbIso f2) (hf4 : IsAbIso f4) (hf5 : IsAbIso f5) :
    IsAbIso f3 := by
  constructor
  · intro x y hxy
    let d := A3.add x (A3.neg y)
    have hfd : f3.toFun d = B3.zero := by
      dsimp [d]; rw [f3.map_add, ab_map_neg, hxy, B3.add_neg]
    have ha3d : a3.toFun d = A4.zero := by
      apply hf4.1
      rw [hc3 d, hfd, b3.map_zero, f4.map_zero]
    rcases ha3.2 d ha3d with ⟨u, hu⟩
    have hb2u : b2.toFun (f2.toFun u) = B3.zero := by
      rw [← hc2 u, hu, hfd]
    rcases hb2.2 (f2.toFun u) hb2u with ⟨v1, hv1⟩
    rcases hf1.2 v1 with ⟨u1, hu1⟩
    have hu_eq : u = a1.toFun u1 := by
      apply hf2.1
      rw [hc1 u1, hu1, hv1]
    have hd0 : d = A3.zero := by
      rw [← hu, hu_eq, ha2.1 u1]
    exact ab_eq_of_sub_eq_zero A3 hd0
  · intro z
    rcases hf4.2 (b3.toFun z) with ⟨w4, hw4⟩
    have ha4w : a4.toFun w4 = A5.zero := by
      apply hf5.1
      rw [hc4 w4, hw4, hb4.1 z, f5.map_zero]
    rcases ha4.2 w4 ha4w with ⟨x3, hx3⟩
    let r := B3.add z (B3.neg (f3.toFun x3))
    have hb3r : b3.toFun r = B4.zero := by
      dsimp [r]
      rw [b3.map_add, ab_map_neg, ← hc3 x3, hx3, hw4, B4.add_neg]
    rcases hb3.2 r hb3r with ⟨y2, hy2⟩
    rcases hf2.2 y2 with ⟨x2, hx2⟩
    refine ⟨A3.add x3 (a2.toFun x2), ?_⟩
    rw [f3.map_add, hc2 x2, hx2, hy2]
    dsimp [r]
    rw [B3.add_comm (f3.toFun x3), B3.add_assoc, ab_neg_add, B3.add_zero]

private theorem clause1a_rel_weq_iso
    (S : HomotopySpaceCat) (C : HoCofiberData S) (H : HomologyTheory S C)
    (P Q : SpacePair S) (α : PairMor P Q)
    (htot : S.IsWeakEquiv α.onTotal) (hsub : S.IsWeakEquiv α.onSub)
    (n : Int) : IsAbIso (H.HrelMap n α) := by
  let m : Int := n - 1
  have hmn : m + 1 = n := Int.sub_add_cancel n 1
  rw [← hmn]
  exact five_lemma
    (H.Hmap (m + 1) P.incl) (H.jMap (m + 1) P) (H.boundary m P) (H.Hmap m P.incl)
    (H.Hmap (m + 1) Q.incl) (H.jMap (m + 1) Q) (H.boundary m Q) (H.Hmap m Q.incl)
    (H.Hmap (m + 1) α.onSub) (H.Hmap (m + 1) α.onTotal) (H.HrelMap (m + 1) α)
    (H.Hmap m α.onSub) (H.Hmap m α.onTotal)
    (H.exact_at_total (m + 1) P) (H.exact_at_rel m P) (H.exact_at_sub m P)
    (H.exact_at_total (m + 1) Q) (H.exact_at_rel m Q) (H.exact_at_sub m Q)
    (fun x => by rw [← H.Hmap_comp, ← H.Hmap_comp, α.comm])
    (fun x => H.jMap_nat (m + 1) α x)
    (fun x => H.boundary_nat m α x)
    (fun x => by rw [← H.Hmap_comp, ← H.Hmap_comp, α.comm])
    (H.weq_iso (m + 1) α.onSub hsub)
    (H.weq_iso (m + 1) α.onTotal htot)
    (H.weq_iso m α.onSub hsub)
    (H.weq_iso m α.onTotal htot)

private theorem clause1b_excision
    (S : HomotopySpaceCat) (C : HoCofiberData S) (H : HomologyTheory S C)
    {W U V X : S.Obj} (f : S.Hom W U) (g : S.Hom W V) (i : S.Hom U X) (j : S.Hom V X)
    (hpo : S.IsHoPushout f g i j) :
    let α : PairMor ⟨V, W, g⟩ ⟨X, U, i⟩ := ⟨j, f, (S.hopo_comm hpo).symm⟩
    S.IsWeakEquiv (C.map α) ∧ ∀ n : Int, IsAbIso (H.HrelMap n α) := by
  intro α
  have hpaste :
      S.IsHoPushout (S.comp (C.toCone U) f) g
        (C.coneToCofib ⟨X, U, i⟩) (S.comp (C.toCofib ⟨X, U, i⟩) j) :=
    S.hopo_paste hpo (C.isHoPushout ⟨X, U, i⟩)
  have hcone_weq : S.IsWeakEquiv (C.coneMap f) := by
    have hcomp : S.comp (S.toPt (C.cone U)) (C.coneMap f) = S.toPt (C.cone W) := S.toPt_unique _
    exact S.weq_two_of_three_left (hcomp.symm ▸ C.cone_contractible W) (C.cone_contractible U)
  have hweq : S.IsWeakEquiv (C.map α) :=
    S.hopo_unique (C.coneMap f) (C.map α) hcone_weq (C.coneMap_comm f)
      (C.isHoPushout ⟨V, W, g⟩) hpaste
      (C.map_coneToCofib α) (C.map_toCofib α)
  refine ⟨hweq, fun n => ?_⟩
  let β : PairMor ⟨C.cofib ⟨V, W, g⟩, C.cone W, C.coneToCofib ⟨V, W, g⟩⟩
                  ⟨C.cofib ⟨X, U, i⟩, C.cone U, C.coneToCofib ⟨X, U, i⟩⟩ :=
    ⟨C.map α, C.coneMap f, C.map_coneToCofib α⟩
  have hβ_iso : IsAbIso (H.HrelMap n β) :=
    clause1a_rel_weq_iso S C H _ _ β hweq hcone_weq n
  exact ab_iso_of_comm_square
    (H.HrelMap n α) (H.HrelMap n β) (H.cofibIso n ⟨V, W, g⟩) (H.cofibIso n ⟨X, U, i⟩)
    (fun x => H.cofibIso_nat n α x)
    (H.cofibIso_isIso n ⟨V, W, g⟩)
    (H.cofibIso_isIso n ⟨X, U, i⟩)
    hβ_iso

/-! ## Section 2: Clause 2 (Hausdorff Non-Cofibration Counterexample `OnePointNat`) -/

private def OnePointNat : TopSpace where
  Carrier := Option Nat
  IsOpen := fun U => U none → ∃ N : Nat, ∀ n : Nat, N ≤ n → U (some n)
  isOpen_univ := fun _ => ⟨0, fun _ _ => trivial⟩
  isOpen_inter := fun hU hV h => by
    rcases hU h.1 with ⟨N1, hN1⟩
    rcases hV h.2 with ⟨N2, hN2⟩
    refine ⟨Nat.max N1 N2, fun n hn => ⟨hN1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn),
                                         hN2 n (Nat.le_trans (Nat.le_max_right N1 N2) hn)⟩⟩
  isOpen_sUnion := fun F hF h => by
    rcases h with ⟨i, hi⟩
    rcases hF i hi with ⟨N, hN⟩
    exact ⟨N, fun n hn => ⟨i, hN n hn⟩⟩

private theorem onePointNat_isOpen_singleton (n : Nat) :
    OnePointNat.IsOpen (fun x => x = some n) := fun h => by cases h

private theorem onePointNat_isOpen_ne_some (n : Nat) :
    OnePointNat.IsOpen (fun x => x ≠ some n) := fun _ =>
  ⟨n + 1, fun m hm hEq => by
    injection hEq with hmn
    exact Nat.not_succ_le_self n (hmn ▸ hm)⟩

private theorem onePointNat_hausdorff : IsHausdorff OnePointNat := by
  intro x y hxy
  cases x with
  | none =>
    cases y with
    | none => exact False.elim (hxy rfl)
    | some n =>
      exact ⟨fun z => z ≠ some n, fun z => z = some n,
        onePointNat_isOpen_ne_some n, onePointNat_isOpen_singleton n,
        (fun h => by cases h), rfl, fun _ h => h.1 h.2⟩
  | some m =>
    cases y with
    | none =>
      exact ⟨fun z => z = some m, fun z => z ≠ some m,
        onePointNat_isOpen_singleton m, onePointNat_isOpen_ne_some m,
        rfl, (fun h => by cases h), fun _ h => h.2 h.1⟩
    | some n =>
      exact ⟨fun z => z = some m, fun z => z = some n,
        onePointNat_isOpen_singleton m, onePointNat_isOpen_singleton n,
        rfl, rfl, fun _ h => hxy (h.1.symm.trans h.2)⟩

private theorem clause2_non_cofibration :
    ∃ (X : TopSpace) (A U : X.Carrier → Prop),
      IsHausdorff X ∧
      (∃ u, U u) ∧
      (∀ x, InClosure U x → InInterior A x) ∧
      (∀ x, U x → A x) ∧
      (∀ (I : TopSpace) (t0 t1 : I.Carrier),
        IsConnected I → IsT1 I → t0 ≠ t1 →
        ¬ HasCofibRetraction (A := subTop X A) (fun a => U a.1) I t0) := by
  let A : OnePointNat.Carrier → Prop := fun _ => True
  let U : OnePointNat.Carrier → Prop := fun x => x = none
  refine ⟨OnePointNat, A, U, onePointNat_hausdorff, ⟨none, rfl⟩,
    (fun x _ => ⟨fun _ => True, OnePointNat.isOpen_univ, trivial, fun _ _ => trivial⟩),
    (fun _ _ => trivial), ?_⟩
  intro I t0 t1 hConn hT1 h01 hRet
  let Atop := subTop OnePointNat A
  let T : (prodTop Atop I).Carrier → Prop := fun p => p.2 = t0 ∨ p.1.1 = none
  rcases hRet with ⟨r, hr⟩
  have hslice_open : ∀ (a : Atop.Carrier) (W : (prodTop Atop I).Carrier → Prop),
      (prodTop Atop I).IsOpen W →
      I.IsOpen (fun t => W (r.toFun (a, t)).1) := by
    intro a W hW
    have hsubW : (subTop (prodTop Atop I) T).IsOpen (fun q => W q.1) :=
      ⟨W, hW, fun _ => ⟨fun h => h, fun h => h⟩⟩
    have hrW : (prodTop Atop I).IsOpen (fun p => W (r.toFun p).1) := r.continuous hsubW
    let idx := {V : I.Carrier → Prop // I.IsOpen V ∧ ∀ t, V t → W (r.toFun (a, t)).1}
    have heq : (fun t => W (r.toFun (a, t)).1) = (fun t => ∃ s : idx, s.1 t) := by
      funext t
      apply propext
      constructor
      · intro ht
        rcases hrW (a, t) ht with ⟨U0, V0, _, hV0, ha0, ht0, hsub0⟩
        exact ⟨⟨V0, hV0, fun t' ht' => hsub0 a t' ha0 ht'⟩, ht0⟩
      · intro ⟨s, hst⟩
        exact s.2.2 t hst
    rw [heq]
    exact I.isOpen_sUnion (fun s : idx => s.1) (fun s => s.2.1)
  have hconst_n : ∀ (n : Nat) (t : I.Carrier), (r.toFun (⟨some n, trivial⟩, t)).1.2 = t0 := by
    intro n t
    let pn : Atop.Carrier := ⟨some n, trivial⟩
    let W1 : (prodTop Atop I).Carrier → Prop := fun q => q.1.1 = some n
    let W2 : (prodTop Atop I).Carrier → Prop := fun q => q.1.1 ≠ some n
    have hW1 : (prodTop Atop I).IsOpen W1 := fun q hq =>
      ⟨fun a => a.1 = some n, fun _ => True,
        ⟨fun x => x = some n, onePointNat_isOpen_singleton n, fun _ => ⟨fun h => h, fun h => h⟩⟩,
        I.isOpen_univ, hq, trivial, fun _ _ ha _ => ha⟩
    have hW2 : (prodTop Atop I).IsOpen W2 := fun q hq =>
      ⟨fun a => a.1 ≠ some n, fun _ => True,
        ⟨fun x => x ≠ some n, onePointNat_isOpen_ne_some n, fun _ => ⟨fun h => h, fun h => h⟩⟩,
        I.isOpen_univ, hq, trivial, fun _ _ ha _ => ha⟩
    have hU1 : I.IsOpen (fun s => W1 (r.toFun (pn, s)).1) := hslice_open pn W1 hW1
    have hU2 : I.IsOpen (fun s => W2 (r.toFun (pn, s)).1) := hslice_open pn W2 hW2
    have hcover : ∀ s : I.Carrier, W1 (r.toFun (pn, s)).1 ∨ W2 (r.toFun (pn, s)).1 := by
      intro s
      cases h : (r.toFun (pn, s)).1.1.1 with
      | none => exact Or.inr (fun he => by dsimp [W1] at he; rw [h] at he; cases he)
      | some m =>
        rcases Decidable.em (m = n) with rfl | hmn
        · exact Or.inl h
        · exact Or.inr (fun he => by dsimp [W1] at he; rw [h] at he; exact hmn (by injection he))
    have hne1 : ∃ s, W1 (r.toFun (pn, s)).1 := by
      refine ⟨t0, ?_⟩
      have hrt := hr (pn, t0) (Or.inl rfl)
      dsimp [W1]
      rw [hrt]
    have hW1t : W1 (r.toFun (pn, t)).1 := by
      rcases hcover t with h1 | h2
      · exact h1
      · exact False.elim (hConn _ _ hU1 hU2 hcover (fun _ h => h.2 h.1) hne1 ⟨t, h2⟩)
    rcases (r.toFun (pn, t)).2 with ht0 | hnone
    · exact ht0
    · dsimp [W1] at hW1t
      rw [hnone] at hW1t
      cases hW1t
  let Wopen : (prodTop Atop I).Carrier → Prop := fun q => q.2 ≠ t0
  have hWopen : (prodTop Atop I).IsOpen Wopen := fun q hq =>
    ⟨fun _ => True, fun s => s ≠ t0, Atop.isOpen_univ, hT1 t0, trivial, hq, fun _ _ _ hb => hb⟩
  have hrW : (prodTop Atop I).IsOpen (fun p => Wopen (r.toFun p).1) :=
    r.continuous ⟨Wopen, hWopen, fun _ => ⟨fun h => h, fun h => h⟩⟩
  have hbase : Wopen (r.toFun (⟨none, trivial⟩, t1)).1 := by
    have hrt := hr (⟨none, trivial⟩, t1) (Or.inr rfl)
    dsimp [Wopen]
    rw [hrt]
    exact fun h => h01 h.symm
  rcases hrW (⟨none, trivial⟩, t1) hbase with ⟨Ua, Vi, hUa, _, hnoneUa, ht1Vi, hsub⟩
  rcases hUa with ⟨U0, hU0, hUeq⟩
  have hU0none : U0 none := (hUeq ⟨none, trivial⟩).mp hnoneUa
  rcases hU0 hU0none with ⟨N, hN⟩
  have hUN : Ua ⟨some N, trivial⟩ := (hUeq ⟨some N, trivial⟩).mpr (hN N (Nat.le_refl N))
  have hne_t0 : (r.toFun (⟨some N, trivial⟩, t1)).1.2 ≠ t0 := hsub ⟨some N, trivial⟩ t1 hUN ht1Vi
  exact hne_t0 (hconst_n N t1)

/-! ## Section 3: Clause 3 (Direct Chain Homotopy Equivalence `MappingCone(i) ≃ Q`) -/

private def coneSection (E : SplitExactChainSeq) : NatChainMap E.Q (MappingCone E.i) where
  f := fun n =>
    match n with
    | 0 => E.s 0
    | k + 1 => {
        toFun := fun z =>
          ((E.s (k + 1)).toFun z,
           (E.C.obj k).neg ((E.r k).toFun ((E.D.d k).toFun ((E.s (k + 1)).toFun z))))
        map_zero := by
          apply Prod.ext
          · exact (E.s (k + 1)).map_zero
          · change (E.C.obj k).neg ((E.r k).toFun ((E.D.d k).toFun ((E.s (k + 1)).toFun (E.Q.obj (k + 1)).zero))) =
                   (E.C.obj k).zero
            rw [(E.s (k + 1)).map_zero, (E.D.d k).map_zero, (E.r k).map_zero, ab_neg_zero]
        map_add := fun z1 z2 => by
          apply Prod.ext
          · exact (E.s (k + 1)).map_add z1 z2
          · change (E.C.obj k).neg ((E.r k).toFun ((E.D.d k).toFun ((E.s (k + 1)).toFun ((E.Q.obj (k + 1)).add z1 z2)))) =
                   (E.C.obj k).add
                     ((E.C.obj k).neg ((E.r k).toFun ((E.D.d k).toFun ((E.s (k + 1)).toFun z1))))
                     ((E.C.obj k).neg ((E.r k).toFun ((E.D.d k).toFun ((E.s (k + 1)).toFun z2))))
            rw [(E.s (k + 1)).map_add, (E.D.d k).map_add, (E.r k).map_add, ab_neg_distrib]
      }
  comm := fun n z => by
    cases n with
    | zero =>
      change (E.D.obj 0).add
               ((E.D.d 0).toFun ((E.s 1).toFun z))
               ((E.i.f 0).toFun ((E.C.obj 0).neg ((E.r 0).toFun ((E.D.d 0).toFun ((E.s 1).toFun z))))) =
             (E.s 0).toFun ((E.Q.d 0).toFun z)
      have hqd : (E.Q.d 0).toFun z = (E.q.f 0).toFun ((E.D.d 0).toFun ((E.s 1).toFun z)) := by
        rw [← E.q.comm 0 ((E.s 1).toFun z), E.q_comp_s 1 z]
      rw [hqd, ab_map_neg]
      let y := (E.D.d 0).toFun ((E.s 1).toFun z)
      have hdec := E.decomp 0 y
      apply ab_add_left_cancel (E.D.obj 0) (a := (E.i.f 0).toFun ((E.r 0).toFun y))
      rw [(E.D.obj 0).add_comm y, ← (E.D.obj 0).add_assoc, (E.D.obj 0).add_neg,
          (E.D.obj 0).zero_add, hdec]
    | succ k =>
      apply Prod.ext
      · change (E.D.obj (k + 1)).add
                 ((E.D.d (k + 1)).toFun ((E.s (k + 2)).toFun z))
                 ((E.i.f (k + 1)).toFun ((E.C.obj (k + 1)).neg
                   ((E.r (k + 1)).toFun ((E.D.d (k + 1)).toFun ((E.s (k + 2)).toFun z))))) =
               (E.s (k + 1)).toFun ((E.Q.d (k + 1)).toFun z)
        have hqd : (E.Q.d (k + 1)).toFun z =
            (E.q.f (k + 1)).toFun ((E.D.d (k + 1)).toFun ((E.s (k + 2)).toFun z)) := by
          rw [← E.q.comm (k + 1) ((E.s (k + 2)).toFun z), E.q_comp_s (k + 2) z]
        rw [hqd, ab_map_neg]
        let y := (E.D.d (k + 1)).toFun ((E.s (k + 2)).toFun z)
        have hdec := E.decomp (k + 1) y
        apply ab_add_left_cancel (E.D.obj (k + 1)) (a := (E.i.f (k + 1)).toFun ((E.r (k + 1)).toFun y))
        rw [(E.D.obj (k + 1)).add_comm y, ← (E.D.obj (k + 1)).add_assoc,
            (E.D.obj (k + 1)).add_neg, (E.D.obj (k + 1)).zero_add, hdec]
      · change (E.C.obj k).neg ((E.C.d k).toFun ((E.C.obj (k + 1)).neg
                 ((E.r (k + 1)).toFun ((E.D.d (k + 1)).toFun ((E.s (k + 2)).toFun z))))) =
               (E.C.obj k).neg ((E.r k).toFun ((E.D.d k).toFun ((E.s (k + 1)).toFun ((E.Q.d (k + 1)).toFun z))))
        rw [ab_map_neg, ab_neg_neg]
        let y := (E.D.d (k + 1)).toFun ((E.s (k + 2)).toFun z)
        have hqd : (E.Q.d (k + 1)).toFun z = (E.q.f (k + 1)).toFun y := by
          rw [← E.q.comm (k + 1) ((E.s (k + 2)).toFun z), E.q_comp_s (k + 2) z]
        have h1 : (E.D.d k).toFun ((E.i.f (k + 1)).toFun ((E.r (k + 1)).toFun y)) =
                  (E.D.obj k).neg ((E.D.d k).toFun ((E.s (k + 1)).toFun ((E.q.f (k + 1)).toFun y))) := by
          have hdy : (E.D.d k).toFun y = (E.D.obj k).zero := E.D.d_comp_d k ((E.s (k + 2)).toFun z)
          have hdec := congrArg (E.D.d k).toFun (E.decomp (k + 1) y)
          rw [(E.D.d k).map_add, hdy] at hdec
          apply ab_add_right_cancel (E.D.obj k)
            (c := (E.D.d k).toFun ((E.s (k + 1)).toFun ((E.q.f (k + 1)).toFun y)))
          rw [hdec, ab_neg_add]
        have h2 : (E.i.f k).toFun ((E.C.d k).toFun ((E.r (k + 1)).toFun y)) =
                  (E.D.obj k).neg ((E.D.d k).toFun ((E.s (k + 1)).toFun ((E.Q.d (k + 1)).toFun z))) := by
          rw [← E.i.comm k ((E.r (k + 1)).toFun y), h1, hqd]
        have h3 := congrArg (E.r k).toFun h2
        rw [E.r_comp_i k, ab_map_neg] at h3
        exact h3

private def coneHomotopy (E : SplitExactChainSeq) :
    NatChainHomotopy (NatChainMap.comp (coneSection E) (coneToCofiber E))
                     (NatChainMap.id (MappingCone E.i)) where
  h := fun n =>
    match n with
    | 0 => {
        toFun := fun y => ((E.D.obj 1).zero, (E.r 0).toFun y)
        map_zero := Prod.ext rfl (E.r 0).map_zero
        map_add := fun y1 y2 =>
          Prod.ext ((E.D.obj 1).zero_add _).symm ((E.r 0).map_add y1 y2)
      }
    | k + 1 => {
        toFun := fun p => ((E.D.obj (k + 2)).zero, (E.r (k + 1)).toFun p.1)
        map_zero := Prod.ext rfl (E.r (k + 1)).map_zero
        map_add := fun p1 p2 =>
          Prod.ext ((E.D.obj (k + 2)).zero_add _).symm ((E.r (k + 1)).map_add p1.1 p2.1)
      }
  eq_zero := fun y => by
    change (E.D.obj 0).add
             ((E.s 0).toFun ((E.q.f 0).toFun y))
             ((E.D.obj 0).add ((E.D.d 0).toFun (E.D.obj 1).zero) ((E.i.f 0).toFun ((E.r 0).toFun y))) = y
    rw [(E.D.d 0).map_zero, (E.D.obj 0).zero_add, (E.D.obj 0).add_comm]
    exact E.decomp 0 y
  eq_succ := fun n p => by
    cases n with
    | zero =>
      apply Prod.ext
      · change (E.D.obj 1).add
                 ((E.s 1).toFun ((E.q.f 1).toFun p.1))
                 ((E.D.obj 1).add
                   ((E.D.obj 1).add ((E.D.d 1).toFun (E.D.obj 2).zero) ((E.i.f 1).toFun ((E.r 1).toFun p.1)))
                   (E.D.obj 1).zero) = p.1
        rw [(E.D.d 1).map_zero, (E.D.obj 1).zero_add, (E.D.obj 1).add_zero, (E.D.obj 1).add_comm]
        exact E.decomp 1 p.1
      · change (E.C.obj 0).add
                 ((E.C.obj 0).neg ((E.r 0).toFun ((E.D.d 0).toFun ((E.s 1).toFun ((E.q.f 1).toFun p.1)))))
                 ((E.C.obj 0).add
                   ((E.C.obj 0).neg ((E.C.d 0).toFun ((E.r 1).toFun p.1)))
                   ((E.r 0).toFun ((E.D.obj 0).add ((E.D.d 0).toFun p.1) ((E.i.f 0).toFun p.2)))) = p.2
        have hdecomp_d : (E.D.d 0).toFun ((E.s 1).toFun ((E.q.f 1).toFun p.1)) =
            (E.D.obj 0).add ((E.D.d 0).toFun p.1)
              ((E.D.obj 0).neg ((E.i.f 0).toFun ((E.C.d 0).toFun ((E.r 1).toFun p.1)))) := by
          have h := congrArg (E.D.d 0).toFun (E.decomp 1 p.1)
          rw [(E.D.d 0).map_add, E.i.comm 0 ((E.r 1).toFun p.1)] at h
          apply ab_add_left_cancel (E.D.obj 0) (a := (E.i.f 0).toFun ((E.C.d 0).toFun ((E.r 1).toFun p.1)))
          rw [h, (E.D.obj 0).add_comm ((E.D.d 0).toFun p.1), ← (E.D.obj 0).add_assoc,
              (E.D.obj 0).add_neg, (E.D.obj 0).zero_add]
        rw [hdecomp_d, (E.r 0).map_add, ab_map_neg, E.r_comp_i 0,
            ab_neg_distrib, ab_neg_neg, (E.r 0).map_add, E.r_comp_i 0]
        let A := E.C.obj 0
        let a := (E.r 0).toFun ((E.D.d 0).toFun p.1)
        let b := (E.C.d 0).toFun ((E.r 1).toFun p.1)
        show A.add (A.add (A.neg a) b) (A.add (A.neg b) (A.add a p.2)) = p.2
        rw [A.add_assoc, ← A.add_assoc b (A.neg b), A.add_neg, A.zero_add,
            ← A.add_assoc (A.neg a) a p.2, ab_neg_add, A.zero_add]
    | succ k =>
      apply Prod.ext
      · change (E.D.obj (k + 2)).add
                 ((E.s (k + 2)).toFun ((E.q.f (k + 2)).toFun p.1))
                 ((E.D.obj (k + 2)).add
                   ((E.D.obj (k + 2)).add ((E.D.d (k + 2)).toFun (E.D.obj (k + 3)).zero)
                     ((E.i.f (k + 2)).toFun ((E.r (k + 2)).toFun p.1)))
                   (E.D.obj (k + 2)).zero) = p.1
        rw [(E.D.d (k + 2)).map_zero, (E.D.obj (k + 2)).zero_add, (E.D.obj (k + 2)).add_zero,
            (E.D.obj (k + 2)).add_comm]
        exact E.decomp (k + 2) p.1
      · change (E.C.obj (k + 1)).add
                 ((E.C.obj (k + 1)).neg ((E.r (k + 1)).toFun
                   ((E.D.d (k + 1)).toFun ((E.s (k + 2)).toFun ((E.q.f (k + 2)).toFun p.1)))))
                 ((E.C.obj (k + 1)).add
                   ((E.C.obj (k + 1)).neg ((E.C.d (k + 1)).toFun ((E.r (k + 2)).toFun p.1)))
                   ((E.r (k + 1)).toFun ((E.D.obj (k + 1)).add
                     ((E.D.d (k + 1)).toFun p.1) ((E.i.f (k + 1)).toFun p.2)))) = p.2
        have hdecomp_d : (E.D.d (k + 1)).toFun ((E.s (k + 2)).toFun ((E.q.f (k + 2)).toFun p.1)) =
            (E.D.obj (k + 1)).add ((E.D.d (k + 1)).toFun p.1)
              ((E.D.obj (k + 1)).neg ((E.i.f (k + 1)).toFun ((E.C.d (k + 1)).toFun ((E.r (k + 2)).toFun p.1)))) := by
          have h := congrArg (E.D.d (k + 1)).toFun (E.decomp (k + 2) p.1)
          rw [(E.D.d (k + 1)).map_add, E.i.comm (k + 1) ((E.r (k + 2)).toFun p.1)] at h
          apply ab_add_left_cancel (E.D.obj (k + 1))
            (a := (E.i.f (k + 1)).toFun ((E.C.d (k + 1)).toFun ((E.r (k + 2)).toFun p.1)))
          rw [h, (E.D.obj (k + 1)).add_comm ((E.D.d (k + 1)).toFun p.1),
              ← (E.D.obj (k + 1)).add_assoc, (E.D.obj (k + 1)).add_neg, (E.D.obj (k + 1)).zero_add]
        rw [hdecomp_d, (E.r (k + 1)).map_add, ab_map_neg, E.r_comp_i (k + 1),
            ab_neg_distrib, ab_neg_neg, (E.r (k + 1)).map_add, E.r_comp_i (k + 1)]
        let A := E.C.obj (k + 1)
        let a := (E.r (k + 1)).toFun ((E.D.d (k + 1)).toFun p.1)
        let b := (E.C.d (k + 1)).toFun ((E.r (k + 2)).toFun p.1)
        show A.add (A.add (A.neg a) b) (A.add (A.neg b) (A.add a p.2)) = p.2
        rw [A.add_assoc, ← A.add_assoc b (A.neg b), A.add_neg, A.zero_add,
            ← A.add_assoc (A.neg a) a p.2, ab_neg_add, A.zero_add]

private theorem clause3a_cone_equiv (E : SplitExactChainSeq) :
    IsChainHomotopyEquiv (coneToCofiber E) := by
  refine ⟨coneSection E, ?_, ⟨coneHomotopy E⟩⟩
  intro n z
  cases n with
  | zero => exact E.q_comp_s 0 z
  | succ k => exact E.q_comp_s (k + 1) z

private def ZeroAbGroup : AbGroup where
  Carrier := Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_zero := fun _ => rfl
  add_neg := fun _ => rfl
  add_comm := fun _ _ => rfl

private def zeroHom (A B : AbGroup) : AbHom A B where
  toFun := fun _ => B.zero
  map_zero := rfl
  map_add := fun _ _ => (B.zero_add B.zero).symm

private abbrev nonSplitWitness : SplitExactChainSeq where
  C := {
    obj := fun | 0 => IntAbGroup | _ + 1 => ZeroAbGroup
    d := fun _ => zeroHom _ _
    d_comp_d := fun _ _ => rfl
  }
  D := {
    obj := fun | 0 => IntAbGroup | 1 => IntAbGroup | _ + 2 => ZeroAbGroup
    d := fun | 0 => AbHom.id IntAbGroup | _ + 1 => zeroHom _ _
    d_comp_d := fun | 0, _ => rfl | _ + 1, _ => rfl
  }
  Q := {
    obj := fun | 0 => ZeroAbGroup | 1 => IntAbGroup | _ + 2 => ZeroAbGroup
    d := fun _ => zeroHom _ _
    d_comp_d := fun _ _ => rfl
  }
  i := {
    f := fun | 0 => AbHom.id IntAbGroup | _ + 1 => zeroHom _ _
    comm := fun | 0, _ => rfl | _ + 1, _ => rfl
  }
  q := {
    f := fun | 0 => zeroHom _ _ | 1 => AbHom.id IntAbGroup | _ + 2 => zeroHom _ _
    comm := fun | 0, _ => rfl | 1, _ => rfl | _ + 2, _ => rfl
  }
  r := fun | 0 => AbHom.id IntAbGroup | _ + 1 => zeroHom _ _
  s := fun | 0 => zeroHom _ _ | 1 => AbHom.id IntAbGroup | _ + 2 => zeroHom _ _
  q_comp_i := fun | 0, _ => rfl | 1, _ => rfl | _ + 2, _ => rfl
  r_comp_i := fun | 0, _ => rfl | _ + 1, _ => rfl
  q_comp_s := fun | 0, _ => rfl | 1, _ => rfl | _ + 2, _ => rfl
  r_comp_s := fun | 0, _ => rfl | _ + 1, _ => rfl
  decomp := fun
    | 0, y => Int.add_zero y
    | 1, y => Int.zero_add y
    | _ + 2, _ => rfl

private theorem clause3b_non_split :
    ∃ E : SplitExactChainSeq,
      (¬ ∃ τ : NatChainMap E.Q E.D, ∀ n z, (E.q.f n).toFun ((τ.f n).toFun z) = z) ∧
      IsChainHomotopyEquiv (coneToCofiber E) := by
  refine ⟨nonSplitWitness, ?_, clause3a_cone_equiv nonSplitWitness⟩
  intro ⟨τ, hτ⟩
  let oneQ : (nonSplitWitness.Q.obj 1).Carrier := (1 : Int)
  have h1 : (τ.f 1).toFun oneQ = (1 : Int) := hτ 1 oneQ
  have hcomm := τ.comm 0 oneQ
  have h0 : (τ.f 0).toFun (nonSplitWitness.Q.obj 0).zero = (0 : Int) := (τ.f 0).map_zero
  change (τ.f 1).toFun oneQ = (τ.f 0).toFun (nonSplitWitness.Q.obj 0).zero at hcomm
  rw [h1, h0] at hcomm
  cases hcomm

/-! ## Section 4: Clause 4 (Concrete 1-Periodic `𝔽₂`-Chain-Complex Homology Model) -/

private def F2AbGroup : AbGroup where
  Carrier := Bool
  zero := false
  add := xor
  neg := fun b => b
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  zero_add := fun a => by cases a <;> rfl
  add_zero := fun a => by cases a <;> rfl
  add_neg := fun a => by cases a <;> rfl
  add_comm := fun a b => by cases a <;> cases b <;> rfl

/-- Universe-0 codes for finite-dimensional `𝔽₂`-vector spaces (with `neg = id`, `x + x = 0`). -/
private inductive F2Code : Type where
  | zero : F2Code
  | one : F2Code
  | prod : F2Code → F2Code → F2Code

private def F2Code.ab : F2Code → AbGroup
  | .zero => ZeroAbGroup
  | .one => F2AbGroup
  | .prod a b => prodAbGroup a.ab b.ab

private theorem F2Code.neg_eq_id : ∀ (c : F2Code) (x : c.ab.Carrier), c.ab.neg x = x
  | .zero, _ => rfl
  | .one, _ => rfl
  | .prod a b, p => Prod.ext (F2Code.neg_eq_id a p.1) (F2Code.neg_eq_id b p.2)

private theorem F2Code.add_self (c : F2Code) (x : c.ab.Carrier) : c.ab.add x x = c.ab.zero := by
  have h := c.ab.add_neg x
  rw [F2Code.neg_eq_id c x] at h
  exact h

/-- A 1-periodic `𝔽₂`-chain complex `(V, d)` with `d ∘ d = 0`. -/
private structure ChF2Obj : Type where
  code : F2Code
  d : AbHom code.ab code.ab
  dd : ∀ x, d.toFun (d.toFun x) = code.ab.zero

private structure ChF2Hom (A B : ChF2Obj) : Type where
  f : AbHom A.code.ab B.code.ab
  comm : ∀ x, B.d.toFun (f.toFun x) = f.toFun (A.d.toFun x)

private theorem ChF2Hom.ext {A B : ChF2Obj} {u v : ChF2Hom A B}
    (h : ∀ x, u.f.toFun x = v.f.toFun x) : u = v := by
  cases u with
  | mk fu cu =>
    cases v with
    | mk fv cv =>
      have hf : fu = fv := by
        cases fu; cases fv; congr; funext x; exact h x
      subst hf; rfl

private def ChF2Hom.id (A : ChF2Obj) : ChF2Hom A A where
  f := AbHom.id A.code.ab
  comm := fun _ => rfl

private def ChF2Hom.comp {A B C : ChF2Obj} (g : ChF2Hom B C) (f : ChF2Hom A B) : ChF2Hom A C where
  f := AbHom.comp g.f f.f
  comm := fun x => by
    change C.d.toFun (g.f.toFun (f.f.toFun x)) = g.f.toFun (f.f.toFun (A.d.toFun x))
    rw [g.comm, f.comm]

private def ChF2Pt : ChF2Obj where
  code := .zero
  d := zeroHom ZeroAbGroup ZeroAbGroup
  dd := fun _ => rfl

private def ChF2ToPt (A : ChF2Obj) : ChF2Hom A ChF2Pt where
  f := zeroHom A.code.ab ZeroAbGroup
  comm := fun _ => rfl

/-- Cycles `Z(A) = {x // d x = 0}` and homology `H(A) = Z(A) / im(d)` of `A : ChF2Obj`. -/
private def ChF2Cycle (A : ChF2Obj) : Type :=
  { x : A.code.ab.Carrier // A.d.toFun x = A.code.ab.zero }

private def chF2Rel (A : ChF2Obj) (x y : ChF2Cycle A) : Prop :=
  ∃ z : A.code.ab.Carrier, A.d.toFun z = A.code.ab.add x.1 y.1

private abbrev ChF2HCarrier (A : ChF2Obj) : Type :=
  Quot (chF2Rel A)

private def chF2ZeroCycle (A : ChF2Obj) : ChF2Cycle A :=
  ⟨A.code.ab.zero, A.d.map_zero⟩

private def chF2AddCycle (A : ChF2Obj) (x y : ChF2Cycle A) : ChF2Cycle A :=
  ⟨A.code.ab.add x.1 y.1, by rw [A.d.map_add, x.2, y.2, A.code.ab.zero_add]⟩

private theorem chF2Rel_refl (A : ChF2Obj) (x : ChF2Cycle A) : chF2Rel A x x :=
  ⟨A.code.ab.zero, by rw [A.d.map_zero, F2Code.add_self]⟩

private theorem chF2Rel_symm (A : ChF2Obj) {x y : ChF2Cycle A} (h : chF2Rel A x y) :
    chF2Rel A y x := by
  rcases h with ⟨z, hz⟩
  exact ⟨z, by rw [hz, A.code.ab.add_comm]⟩

private theorem chF2Rel_trans (A : ChF2Obj) {x y z : ChF2Cycle A}
    (h1 : chF2Rel A x y) (h2 : chF2Rel A y z) : chF2Rel A x z := by
  rcases h1 with ⟨u, hu⟩
  rcases h2 with ⟨v, hv⟩
  refine ⟨A.code.ab.add u v, ?_⟩
  rw [A.d.map_add, hu, hv, A.code.ab.add_assoc, ← A.code.ab.add_assoc y.1 y.1 z.1,
      F2Code.add_self, A.code.ab.zero_add]

private theorem chF2Rel_eqv (A : ChF2Obj) {x y : ChF2Cycle A}
    (h : Quot.mk (chF2Rel A) x = Quot.mk (chF2Rel A) y) : chF2Rel A x y := by
  have hlift : ∀ q : Quot (chF2Rel A), q = Quot.mk (chF2Rel A) y →
      Quot.lift (fun a => chF2Rel A a y)
        (fun a b hab => propext ⟨fun hay => chF2Rel_trans A (chF2Rel_symm A hab) hay,
                                 fun hby => chF2Rel_trans A hab hby⟩) q := by
    intro q hq; rw [hq]; exact chF2Rel_refl A y
  exact hlift (Quot.mk (chF2Rel A) x) h

private def chF2Add (A : ChF2Obj) : ChF2HCarrier A → ChF2HCarrier A → ChF2HCarrier A :=
  Quot.lift₂
    (fun x y => Quot.mk (chF2Rel A) (chF2AddCycle A x y))
    (fun a b1 b2 hb => Quot.sound (by
      rcases hb with ⟨z, hz⟩
      refine ⟨z, ?_⟩
      dsimp [chF2AddCycle]
      rw [hz, A.code.ab.add_assoc, ← A.code.ab.add_assoc b1.1 a.1 b2.1,
          A.code.ab.add_comm b1.1 a.1, A.code.ab.add_assoc a.1 b1.1 b2.1,
          ← A.code.ab.add_assoc a.1 a.1, F2Code.add_self, A.code.ab.zero_add]))
    (fun a1 a2 b ha => Quot.sound (by
      rcases ha with ⟨z, hz⟩
      refine ⟨z, ?_⟩
      dsimp [chF2AddCycle]
      rw [hz, A.code.ab.add_assoc, ← A.code.ab.add_assoc b.1 a2.1 b.1,
          A.code.ab.add_comm b.1 a2.1, A.code.ab.add_assoc a2.1 b.1 b.1,
          F2Code.add_self, A.code.ab.add_zero]))

private abbrev ChF2H (A : ChF2Obj) : AbGroup where
  Carrier := ChF2HCarrier A
  zero := Quot.mk (chF2Rel A) (chF2ZeroCycle A)
  add := chF2Add A
  neg := fun x => x
  add_assoc := fun a b c => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    exact congrArg (Quot.mk (chF2Rel A)) (Subtype.ext (A.code.ab.add_assoc x.1 y.1 z.1))
  zero_add := fun a => by
    induction a using Quot.ind with | _ x =>
    exact congrArg (Quot.mk (chF2Rel A)) (Subtype.ext (A.code.ab.zero_add x.1))
  add_zero := fun a => by
    induction a using Quot.ind with | _ x =>
    exact congrArg (Quot.mk (chF2Rel A)) (Subtype.ext (A.code.ab.add_zero x.1))
  add_neg := fun a => by
    induction a using Quot.ind with | _ x =>
    exact congrArg (Quot.mk (chF2Rel A)) (Subtype.ext (F2Code.add_self A.code x.1))
  add_comm := fun a b => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    exact congrArg (Quot.mk (chF2Rel A)) (Subtype.ext (A.code.ab.add_comm x.1 y.1))

private def ChF2HMap {A B : ChF2Obj} (φ : ChF2Hom A B) : AbHom (ChF2H A) (ChF2H B) where
  toFun := Quot.lift
    (fun x => Quot.mk (chF2Rel B) ⟨φ.f.toFun x.1, by rw [φ.comm, x.2, φ.f.map_zero]⟩)
    (fun x y hxy => Quot.sound (by
      rcases hxy with ⟨z, hz⟩
      exact ⟨φ.f.toFun z, by rw [φ.comm, hz, φ.f.map_add]⟩))
  map_zero := congrArg (Quot.mk (chF2Rel B)) (Subtype.ext φ.f.map_zero)
  map_add := fun a b => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    exact congrArg (Quot.mk (chF2Rel B)) (Subtype.ext (φ.f.map_add x.1 y.1))

private theorem ChF2HMap_id (A : ChF2Obj) (x : (ChF2H A).Carrier) :
    (ChF2HMap (ChF2Hom.id A)).toFun x = x := by
  induction x using Quot.ind with | _ _ => rfl

private theorem ChF2HMap_comp {A B C : ChF2Obj} (g : ChF2Hom B C) (f : ChF2Hom A B)
    (x : (ChF2H A).Carrier) :
    (ChF2HMap (ChF2Hom.comp g f)).toFun x = (ChF2HMap g).toFun ((ChF2HMap f).toFun x) := by
  induction x using Quot.ind with | _ _ => rfl

/-- Algebraic mapping cone `Cone(f)` of a chain map `f : A → X` in `ChF2`. -/
private def chF2Cone {A X : ChF2Obj} (f : ChF2Hom A X) : ChF2Obj where
  code := .prod X.code A.code
  d := {
    toFun := fun p => (X.code.ab.add (X.d.toFun p.1) (f.f.toFun p.2), A.d.toFun p.2)
    map_zero := Prod.ext (by change X.code.ab.add (X.d.toFun X.code.ab.zero) (f.f.toFun A.code.ab.zero) = X.code.ab.zero; rw [X.d.map_zero, f.f.map_zero, X.code.ab.zero_add]) A.d.map_zero
    map_add := fun p q => Prod.ext (by
      change X.code.ab.add (X.d.toFun (X.code.ab.add p.1 q.1)) (f.f.toFun (A.code.ab.add p.2 q.2)) =
             X.code.ab.add (X.code.ab.add (X.d.toFun p.1) (f.f.toFun p.2))
                           (X.code.ab.add (X.d.toFun q.1) (f.f.toFun q.2))
      rw [X.d.map_add, f.f.map_add]
      let G := X.code.ab
      rw [G.add_assoc, ← G.add_assoc (X.d.toFun q.1) (f.f.toFun p.2),
          G.add_comm (X.d.toFun q.1) (f.f.toFun p.2),
          G.add_assoc (f.f.toFun p.2) (X.d.toFun q.1), ← G.add_assoc])
      (A.d.map_add p.2 q.2)
  }
  dd := fun p => Prod.ext (by
    change X.code.ab.add (X.d.toFun (X.code.ab.add (X.d.toFun p.1) (f.f.toFun p.2)))
                         (f.f.toFun (A.d.toFun p.2)) = X.code.ab.zero
    rw [X.d.map_add, X.dd p.1, X.code.ab.zero_add, f.comm p.2, F2Code.add_self])
    (A.dd p.2)

private def chF2ToCone {A X : ChF2Obj} (f : ChF2Hom A X) : ChF2Hom X (chF2Cone f) where
  f := {
    toFun := fun x => (x, A.code.ab.zero)
    map_zero := rfl
    map_add := fun _ _ => Prod.ext rfl (A.code.ab.zero_add _).symm
  }
  comm := fun x => Prod.ext (by
    change X.code.ab.add (X.d.toFun x) (f.f.toFun A.code.ab.zero) = X.d.toFun x
    rw [f.f.map_zero, X.code.ab.add_zero]) A.d.map_zero

private def chF2ConeMap {A X B Y : ChF2Obj} (f : ChF2Hom A X) (g : ChF2Hom B Y)
    (u : ChF2Hom X Y) (v : ChF2Hom A B) (hcomm : ChF2Hom.comp u f = ChF2Hom.comp g v) :
    ChF2Hom (chF2Cone f) (chF2Cone g) where
  f := {
    toFun := fun p => (u.f.toFun p.1, v.f.toFun p.2)
    map_zero := Prod.ext u.f.map_zero v.f.map_zero
    map_add := fun p q => Prod.ext (u.f.map_add p.1 q.1) (v.f.map_add p.2 q.2)
  }
  comm := fun p => Prod.ext (by
    change Y.code.ab.add (Y.d.toFun (u.f.toFun p.1)) (g.f.toFun (v.f.toFun p.2)) =
           u.f.toFun (X.code.ab.add (X.d.toFun p.1) (f.f.toFun p.2))
    have hcv : u.f.toFun (f.f.toFun p.2) = g.f.toFun (v.f.toFun p.2) :=
      congrArg (fun h => h.f.toFun p.2) hcomm
    rw [u.f.map_add, u.comm p.1, hcv]) (v.comm p.2)

private def chF2Boundary {A X : ChF2Obj} (f : ChF2Hom A X) : AbHom (ChF2H (chF2Cone f)) (ChF2H A) where
  toFun := Quot.lift
    (fun p => Quot.mk (chF2Rel A) ⟨p.1.2, congrArg Prod.snd p.2⟩)
    (fun p q hpq => Quot.sound (by
      rcases hpq with ⟨z, hz⟩
      exact ⟨z.2, congrArg Prod.snd hz⟩))
  map_zero := rfl
  map_add := fun a b => by
    induction a using Quot.ind with | _ _ =>
    induction b using Quot.ind with | _ _ => rfl

/-- Exactness of the mapping-cone long exact sequence in `ChF2`. -/
private theorem chF2_exact_total {A X : ChF2Obj} (f : ChF2Hom A X) :
    ExactAt (ChF2HMap f) (ChF2HMap (chF2ToCone f)) := by
  constructor
  · intro q
    induction q using Quot.ind with | _ a =>
    apply Quot.sound
    refine ⟨(X.code.ab.zero, a.1), ?_⟩
    apply Prod.ext
    · change X.code.ab.add (X.d.toFun X.code.ab.zero) (f.f.toFun a.1) =
             X.code.ab.add (f.f.toFun a.1) X.code.ab.zero
      rw [X.d.map_zero, X.code.ab.zero_add, X.code.ab.add_zero]
    · change A.d.toFun a.1 = A.code.ab.add A.code.ab.zero A.code.ab.zero
      rw [A.code.ab.zero_add]; exact a.2
  · intro q hq
    induction q using Quot.ind with | _ x =>
    rcases chF2Rel_eqv (chF2Cone f) hq with ⟨z, hz⟩
    have h1 : X.code.ab.add (X.d.toFun z.1) (f.f.toFun z.2) = X.code.ab.add x.1 X.code.ab.zero :=
      congrArg Prod.fst hz
    have h2 : A.d.toFun z.2 = A.code.ab.zero := by
      have h2' := congrArg Prod.snd hz
      change A.d.toFun z.2 = A.code.ab.add A.code.ab.zero A.code.ab.zero at h2'
      rw [A.code.ab.zero_add] at h2'
      exact h2'
    refine ⟨Quot.mk (chF2Rel A) ⟨z.2, h2⟩, Quot.sound ⟨z.1, ?_⟩⟩
    rw [X.code.ab.add_zero] at h1
    change X.d.toFun z.1 = X.code.ab.add (f.f.toFun z.2) x.1
    apply ab_add_right_cancel X.code.ab (c := f.f.toFun z.2)
    rw [h1, X.code.ab.add_comm (f.f.toFun z.2) x.1, X.code.ab.add_assoc, F2Code.add_self, X.code.ab.add_zero]

private theorem chF2_exact_rel {A X : ChF2Obj} (f : ChF2Hom A X) :
    ExactAt (ChF2HMap (chF2ToCone f)) (chF2Boundary f) := by
  constructor
  · intro q; induction q using Quot.ind with | _ _ => rfl
  · intro q hq
    induction q using Quot.ind with | _ p =>
    rcases chF2Rel_eqv A hq with ⟨b, hb⟩
    change A.d.toFun b = A.code.ab.add p.1.2 A.code.ab.zero at hb
    rw [A.code.ab.add_zero] at hb
    have hcyc : X.d.toFun (X.code.ab.add p.1.1 (f.f.toFun b)) = X.code.ab.zero := by
      have hp1 : X.code.ab.add (X.d.toFun p.1.1) (f.f.toFun p.1.2) = X.code.ab.zero :=
        congrArg Prod.fst p.2
      rw [X.d.map_add, f.comm b, hb, hp1]
    refine ⟨Quot.mk (chF2Rel X) ⟨X.code.ab.add p.1.1 (f.f.toFun b), hcyc⟩, Quot.sound ⟨(X.code.ab.zero, b), ?_⟩⟩
    apply Prod.ext
    · change X.code.ab.add (X.d.toFun X.code.ab.zero) (f.f.toFun b) =
             X.code.ab.add (X.code.ab.add p.1.1 (f.f.toFun b)) p.1.1
      rw [X.d.map_zero, X.code.ab.zero_add, X.code.ab.add_comm p.1.1 (f.f.toFun b),
          X.code.ab.add_assoc, F2Code.add_self, X.code.ab.add_zero]
    · change A.d.toFun b = A.code.ab.add A.code.ab.zero p.1.2
      rw [A.code.ab.zero_add, hb]

private theorem chF2_exact_sub {A X : ChF2Obj} (f : ChF2Hom A X) :
    ExactAt (chF2Boundary f) (ChF2HMap f) := by
  constructor
  · intro q
    induction q using Quot.ind with | _ p =>
    apply Quot.sound
    refine ⟨p.1.1, ?_⟩
    have hp1 : X.code.ab.add (X.d.toFun p.1.1) (f.f.toFun p.1.2) = X.code.ab.zero :=
      congrArg Prod.fst p.2
    change X.d.toFun p.1.1 = X.code.ab.add (f.f.toFun p.1.2) X.code.ab.zero
    rw [X.code.ab.add_zero]
    apply ab_add_right_cancel X.code.ab (c := f.f.toFun p.1.2)
    rw [hp1, F2Code.add_self]
  · intro q hq
    induction q using Quot.ind with | _ a =>
    rcases chF2Rel_eqv X hq with ⟨x, hx⟩
    change X.d.toFun x = X.code.ab.add (f.f.toFun a.1) X.code.ab.zero at hx
    rw [X.code.ab.add_zero] at hx
    have hcyc : (chF2Cone f).d.toFun (x, a.1) = (chF2Cone f).code.ab.zero :=
      Prod.ext (by change X.code.ab.add (X.d.toFun x) (f.f.toFun a.1) = X.code.ab.zero
                   rw [hx, F2Code.add_self]) a.2
    exact ⟨Quot.mk (chF2Rel (chF2Cone f)) ⟨(x, a.1), hcyc⟩, rfl⟩

/-- `Cone(id_A)` is acyclic: every element of `H(Cone(id_A))` equals `0`. -/
private theorem chF2_cone_id_acyclic (A : ChF2Obj) (q : (ChF2H (chF2Cone (ChF2Hom.id A))).Carrier) :
    q = (ChF2H (chF2Cone (ChF2Hom.id A))).zero := by
  induction q using Quot.ind with | _ p =>
  apply Quot.sound
  refine ⟨(A.code.ab.zero, p.1.1), ?_⟩
  have hp1 : A.code.ab.add (A.d.toFun p.1.1) p.1.2 = A.code.ab.zero := congrArg Prod.fst p.2
  have hp2 : A.d.toFun p.1.1 = p.1.2 := by
    apply ab_add_right_cancel A.code.ab (c := p.1.2)
    rw [hp1, F2Code.add_self]
  apply Prod.ext
  · change A.code.ab.add (A.d.toFun A.code.ab.zero) p.1.1 = A.code.ab.add p.1.1 A.code.ab.zero
    rw [A.d.map_zero, A.code.ab.zero_add, A.code.ab.add_zero]
  · change A.d.toFun p.1.1 = A.code.ab.add p.1.2 A.code.ab.zero
    rw [A.code.ab.add_zero, hp2]

private theorem chF2_pt_zero (q : (ChF2H ChF2Pt).Carrier) : q = (ChF2H ChF2Pt).zero := by
  induction q using Quot.ind with | _ _ => rfl

private theorem isAbIso_id (A : AbGroup) : IsAbIso (AbHom.id A) :=
  ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩

private theorem isAbIso_comp {A B C : AbGroup} {f : AbHom A B} {g : AbHom B C}
    (hf : IsAbIso f) (hg : IsAbIso g) : IsAbIso (AbHom.comp g f) :=
  ⟨fun _ _ h => hf.1 _ _ (hg.1 _ _ h),
   fun z => by rcases hg.2 z with ⟨y, rfl⟩; rcases hf.2 y with ⟨x, rfl⟩; exact ⟨x, rfl⟩⟩

private abbrev ChF2Cat : HomotopySpaceCat where
  Obj := ChF2Obj
  Hom := ChF2Hom
  id := ChF2Hom.id
  comp := ChF2Hom.comp
  id_comp := fun _ => ChF2Hom.ext fun _ => rfl
  comp_id := fun _ => ChF2Hom.ext fun _ => rfl
  comp_assoc := fun _ _ _ => ChF2Hom.ext fun _ => rfl
  pt := ChF2Pt
  toPt := ChF2ToPt
  toPt_unique := fun _ => ChF2Hom.ext fun _ => rfl
  IsWeakEquiv := fun f => IsAbIso (ChF2HMap f)
  weq_id := fun A =>
    ⟨fun x y h => by rw [ChF2HMap_id, ChF2HMap_id] at h; exact h,
     fun y => ⟨y, ChF2HMap_id A y⟩⟩
  weq_comp := fun hf hg =>
    ⟨fun x y h => by
      rw [ChF2HMap_comp, ChF2HMap_comp] at h
      exact hf.1 _ _ (hg.1 _ _ h),
     fun z => by
      rcases hg.2 z with ⟨y, hy⟩
      rcases hf.2 y with ⟨x, hx⟩
      exact ⟨x, by rw [ChF2HMap_comp, hx, hy]⟩⟩
  weq_two_of_three_left := fun hgf hg =>
    ⟨fun x y h => hgf.1 x y (by rw [ChF2HMap_comp, ChF2HMap_comp, h]),
     fun y => by
      rcases hgf.2 ((ChF2HMap _).toFun y) with ⟨x, hx⟩
      rw [ChF2HMap_comp] at hx
      exact ⟨x, hg.1 _ _ hx⟩⟩
  weq_two_of_three_right := fun hgf hf =>
    ⟨fun y1 y2 h => by
      rcases hf.2 y1 with ⟨x1, rfl⟩
      rcases hf.2 y2 with ⟨x2, rfl⟩
      have hx : x1 = x2 := hgf.1 x1 x2 (by rw [ChF2HMap_comp, ChF2HMap_comp, h])
      rw [hx],
     fun z => by
      rcases hgf.2 z with ⟨x, hx⟩
      rw [ChF2HMap_comp] at hx
      exact ⟨(ChF2HMap _).toFun x, hx⟩⟩
  IsHoPushout := fun f g i j =>
    ∃ hcomm : ChF2Hom.comp j g = ChF2Hom.comp i f,
      IsAbIso (ChF2HMap (chF2ConeMap g i j f hcomm))
  hopo_comm := fun hpo => hpo.1.symm
  hopo_paste := fun {_ _ _ _ _ _} {f g i j f' i' j'} hpo1 hpo2 => by
    rcases hpo1 with ⟨hc1, hb1⟩
    rcases hpo2 with ⟨hc2, hb2⟩
    have hc12 : ChF2Hom.comp (ChF2Hom.comp j' j) g = ChF2Hom.comp i' (ChF2Hom.comp f' f) := by
      apply ChF2Hom.ext; intro w
      have h1 := congrArg (fun h => h.f.toFun w) hc1
      have h2 := congrArg (fun h => h.f.toFun (f.f.toFun w)) hc2
      dsimp [ChF2Hom.comp, AbHom.comp] at h1 h2 ⊢
      rw [h1, h2]
    refine ⟨hc12, ?_⟩
    have hcm : chF2ConeMap g i' (ChF2Hom.comp j' j) (ChF2Hom.comp f' f) hc12 =
               ChF2Hom.comp (chF2ConeMap i i' j' f' hc2) (chF2ConeMap g i j f hc1) :=
      ChF2Hom.ext fun _ => rfl
    rw [hcm]
    exact ⟨fun x y h => by
        rw [ChF2HMap_comp, ChF2HMap_comp] at h
        exact hb1.1 _ _ (hb2.1 _ _ h),
      fun z => by
        rcases hb2.2 z with ⟨y, hy⟩
        rcases hb1.2 y with ⟨x, hx⟩
        exact ⟨x, by rw [ChF2HMap_comp, hx, hy]⟩⟩
  hopo_unique := fun {_ _ _ _ _ _} {f g i j f' i' j'} u φ hu huf hpo1 hpo2 hφi hφj => by
    rcases hpo1 with ⟨hc1, hb1⟩
    rcases hpo2 with ⟨hc2, hb2⟩
    have hc12 : ChF2Hom.comp (ChF2Hom.comp φ j) g = ChF2Hom.comp i' (ChF2Hom.comp u f) := by
      apply ChF2Hom.ext; intro w
      have hj := congrArg (fun h => h.f.toFun (g.f.toFun w)) hφj
      have hf := congrArg (fun h => h.f.toFun w) huf
      have h2 := congrArg (fun h => h.f.toFun w) hc2
      dsimp [ChF2Hom.comp, AbHom.comp] at hj hf h2 ⊢
      rw [hj, h2, ← hf]
    have hcm : chF2ConeMap g i' (ChF2Hom.comp φ j) (ChF2Hom.comp u f) hc12 =
               ChF2Hom.comp (chF2ConeMap i i' φ u hφi) (chF2ConeMap g i j f hc1) :=
      ChF2Hom.ext fun _ => rfl
    have hcm_eq : chF2ConeMap g i' (ChF2Hom.comp φ j) (ChF2Hom.comp u f) hc12 =
                  chF2ConeMap g i' j' f' hc2 := by
      apply ChF2Hom.ext; intro p
      have hj := congrArg (fun h => h.f.toFun p.1) hφj
      have hf := congrArg (fun h => h.f.toFun p.2) huf
      exact Prod.ext hj hf
    have hcone_iso : IsAbIso (ChF2HMap (chF2ConeMap i i' φ u hφi)) := by
      have hcomp_iso : IsAbIso (ChF2HMap (ChF2Hom.comp (chF2ConeMap i i' φ u hφi) (chF2ConeMap g i j f hc1))) := by
        rw [← hcm, hcm_eq]; exact hb2
      constructor
      · intro y1 y2 h
        rcases hb1.2 y1 with ⟨x1, rfl⟩
        rcases hb1.2 y2 with ⟨x2, rfl⟩
        have hx := hcomp_iso.1 x1 x2 (by rw [ChF2HMap_comp, ChF2HMap_comp, h])
        rw [hx]
      · intro z
        rcases hcomp_iso.2 z with ⟨x, hx⟩
        rw [ChF2HMap_comp] at hx
        exact ⟨(ChF2HMap (chF2ConeMap g i j f hc1)).toFun x, hx⟩
    exact five_lemma
      (chF2Boundary i) (ChF2HMap i) (ChF2HMap (chF2ToCone i)) (chF2Boundary i)
      (chF2Boundary i') (ChF2HMap i') (ChF2HMap (chF2ToCone i')) (chF2Boundary i')
      (ChF2HMap (chF2ConeMap i i' φ u hφi)) (ChF2HMap u) (ChF2HMap φ)
      (ChF2HMap (chF2ConeMap i i' φ u hφi)) (ChF2HMap u)
      (chF2_exact_sub i) (chF2_exact_total i) (chF2_exact_rel i)
      (chF2_exact_sub i') (chF2_exact_total i') (chF2_exact_rel i')
      (fun q => by induction q using Quot.ind with | _ _ => rfl)
      (fun q => by rw [← ChF2HMap_comp, ← ChF2HMap_comp, hφi])
      (fun q => by
        induction q using Quot.ind with | _ _ =>
        exact congrArg (Quot.mk (chF2Rel _)) (Subtype.ext (Prod.ext rfl u.f.map_zero)))
      (fun q => by induction q using Quot.ind with | _ _ => rfl)
      hcone_iso hu hcone_iso hu

private abbrev ChF2Cofib : HoCofiberData ChF2Cat where
  cone := fun A => chF2Cone (ChF2Hom.id A)
  toCone := fun A => chF2ToCone (ChF2Hom.id A)
  cone_contractible := fun A =>
    ⟨fun x y _ => (chF2_cone_id_acyclic A x).trans (chF2_cone_id_acyclic A y).symm,
     fun y => ⟨(ChF2H (chF2Cone (ChF2Hom.id A))).zero, (ChF2HMap (ChF2ToPt _)).map_zero.trans (chF2_pt_zero y).symm⟩⟩
  coneMap := fun f => chF2ConeMap (ChF2Hom.id _) (ChF2Hom.id _) f f rfl
  coneMap_comm := fun f => ChF2Hom.ext fun _ => Prod.ext rfl f.f.map_zero
  cofib := fun P => chF2Cone P.incl
  toCofib := fun P => chF2ToCone P.incl
  coneToCofib := fun P => chF2ConeMap (ChF2Hom.id P.sub) P.incl P.incl (ChF2Hom.id P.sub) rfl
  isHoPushout := fun P => by
    refine ⟨ChF2Hom.ext fun _ => rfl, ?_⟩
    -- `chF2ConeMap P.incl (coneToCofib P) (toCofib P) (toCone P.sub) _`:
    -- Apply Five Lemma to the LES of `P.incl` and `coneToCofib P`!
    -- Wait: `coneToCofib P : Cone(id A) → Cone(P.incl)` has `H(Cone(id A)) = 0`, so
    -- `jMap : H(Cone(P.incl)) → H(Cone(coneToCofib P))` is an iso!
    -- Check that the composite `Cone(P.incl) → Cone(coneToCofib P)` on homology equals `jMap`:
    let ψ := chF2ConeMap P.incl (chF2ConeMap (ChF2Hom.id P.sub) P.incl P.incl (ChF2Hom.id P.sub) rfl)
               (chF2ToCone P.incl) (chF2ToCone (ChF2Hom.id P.sub)) (ChF2Hom.ext fun _ => rfl)
    have hψ_eq : ∀ q : (ChF2H (chF2Cone P.incl)).Carrier,
        (ChF2HMap ψ).toFun q = (ChF2HMap (chF2ToCone (chF2ConeMap (ChF2Hom.id P.sub) P.incl P.incl (ChF2Hom.id P.sub) rfl))).toFun q := by
      intro q
      induction q using Quot.ind with | _ p =>
      apply Quot.sound
      -- `ψ (x, a) = ((x, 0), (a, 0))`, whereas `toCone (x, a) = ((x, a), (0, 0))`!
      -- Their difference is `((0, a), (a, 0)) = d((0, 0), (0, a))`!
      refine ⟨((P.total.code.ab.zero, P.sub.code.ab.zero), (P.sub.code.ab.zero, p.1.2)), ?_⟩
      apply Prod.ext
      · apply Prod.ext
        · change P.total.code.ab.add
                   (P.total.code.ab.add (P.total.d.toFun P.total.code.ab.zero) (P.incl.f.toFun P.sub.code.ab.zero))
                   (P.incl.f.toFun P.sub.code.ab.zero) =
                 P.total.code.ab.add p.1.1 p.1.1
          rw [P.total.d.map_zero, P.incl.f.map_zero, P.total.code.ab.zero_add,
              P.total.code.ab.zero_add, F2Code.add_self]
        · change P.sub.code.ab.add (P.sub.d.toFun P.sub.code.ab.zero) p.1.2 =
                 P.sub.code.ab.add P.sub.code.ab.zero p.1.2
          rw [P.sub.d.map_zero]
      · apply Prod.ext
        · change P.sub.code.ab.add (P.sub.d.toFun P.sub.code.ab.zero) p.1.2 =
                 P.sub.code.ab.add p.1.2 P.sub.code.ab.zero
          rw [P.sub.d.map_zero, P.sub.code.ab.zero_add, P.sub.code.ab.add_zero]
        · change P.sub.d.toFun p.1.2 = P.sub.code.ab.add P.sub.code.ab.zero P.sub.code.ab.zero
          rw [P.sub.code.ab.zero_add]
          exact congrArg Prod.snd p.2
    -- Now `chF2ToCone (coneToCofib P)` induces an iso on homology because `Cone(id P.sub)` is acyclic!
    let c2c := chF2ConeMap (ChF2Hom.id P.sub) P.incl P.incl (ChF2Hom.id P.sub) rfl
    have hj_iso : IsAbIso (ChF2HMap (chF2ToCone c2c)) := by
      constructor
      · intro x y hxy
        let d := (ChF2H (chF2Cone P.incl)).add x y
        have hjd : (ChF2HMap (chF2ToCone c2c)).toFun d = (ChF2H (chF2Cone c2c)).zero := by
          dsimp [d]
          rw [(ChF2HMap (chF2ToCone c2c)).map_add, hxy]
          exact (ChF2H (chF2Cone c2c)).add_neg _
        rcases (chF2_exact_total c2c).2 d hjd with ⟨a, ha⟩
        have ha0 : a = (ChF2H (chF2Cone (ChF2Hom.id P.sub))).zero := chF2_cone_id_acyclic P.sub a
        rw [ha0, (ChF2HMap c2c).map_zero] at ha
        exact ab_eq_of_sub_eq_zero (ChF2H (chF2Cone P.incl)) (show (ChF2H (chF2Cone P.incl)).add x y = (ChF2H (chF2Cone P.incl)).zero from ha.symm)
      · intro z
        have hbz : (chF2Boundary c2c).toFun z = (ChF2H (chF2Cone (ChF2Hom.id P.sub))).zero :=
          chF2_cone_id_acyclic P.sub _
        exact (chF2_exact_rel c2c).2 z hbz
    constructor
    · intro x y hxy
      rw [hψ_eq x, hψ_eq y] at hxy
      exact hj_iso.1 x y hxy
    · intro z
      rcases hj_iso.2 z with ⟨x, hx⟩
      exact ⟨x, (hψ_eq x).trans hx⟩
  map := fun α => chF2ConeMap _ _ α.onTotal α.onSub α.comm
  map_toCofib := fun {_ _} α => ChF2Hom.ext fun _ => Prod.ext rfl α.onSub.f.map_zero
  map_coneToCofib := fun α => ChF2Hom.ext fun p =>
    Prod.ext (congrArg (fun h => h.f.toFun p.1) α.comm) rfl

private abbrev ChF2Homology : HomologyTheory ChF2Cat ChF2Cofib where
  H := fun _ A => ChF2H A
  Hmap := fun _ {_ _} f => ChF2HMap f
  Hmap_id := fun _ A x => ChF2HMap_id A x
  Hmap_comp := fun _ {_ _ _} g f x => ChF2HMap_comp g f x
  Hrel := fun _ P => ChF2H (chF2Cone P.incl)
  HrelMap := fun _ {_ _} α => ChF2HMap (chF2ConeMap _ _ α.onTotal α.onSub α.comm)
  HrelMap_id := fun _ _ x => by induction x using Quot.ind with | _ _ => rfl
  HrelMap_comp := fun _ {_ _ _} _ _ x => by induction x using Quot.ind with | _ _ => rfl
  jMap := fun _ P => ChF2HMap (chF2ToCone P.incl)
  boundary := fun _ P => chF2Boundary P.incl
  jMap_nat := fun _ {_ _} α x => by
    induction x using Quot.ind with | _ _ =>
    exact congrArg (Quot.mk (chF2Rel _)) (Subtype.ext (Prod.ext rfl α.onSub.f.map_zero))
  boundary_nat := fun _ {_ _} _ x => by induction x using Quot.ind with | _ _ => rfl
  exact_at_total := fun _ P => chF2_exact_total P.incl
  exact_at_rel := fun _ P => chF2_exact_rel P.incl
  exact_at_sub := fun _ P => chF2_exact_sub P.incl
  weq_iso := fun _ {_ _} _ hf => hf
  cofibIso := fun _ P => ChF2HMap (chF2ToCone (ChF2Cofib.coneToCofib P))
  cofibIso_isIso := fun _ P => by
    let c2c := ChF2Cofib.coneToCofib P
    constructor
    · intro x y hxy
      let d := (ChF2H (chF2Cone P.incl)).add x y
      have hjd : (ChF2HMap (chF2ToCone c2c)).toFun d = (ChF2H (chF2Cone c2c)).zero := by
        dsimp [d]
        rw [(ChF2HMap (chF2ToCone c2c)).map_add, hxy]
        exact (ChF2H (chF2Cone c2c)).add_neg _
      rcases (chF2_exact_total c2c).2 d hjd with ⟨a, ha⟩
      have ha0 : a = (ChF2H (chF2Cone (ChF2Hom.id P.sub))).zero := chF2_cone_id_acyclic P.sub a
      rw [ha0, (ChF2HMap c2c).map_zero] at ha
      exact ab_eq_of_sub_eq_zero (ChF2H (chF2Cone P.incl)) (show (ChF2H (chF2Cone P.incl)).add x y = (ChF2H (chF2Cone P.incl)).zero from ha.symm)
    · intro z
      have hbz : (chF2Boundary c2c).toFun z = (ChF2H (chF2Cone (ChF2Hom.id P.sub))).zero :=
        chF2_cone_id_acyclic P.sub _
      exact (chF2_exact_rel c2c).2 z hbz
  cofibIso_nat := fun _ {_ _} α x => by
    induction x using Quot.ind with | _ _ =>
    exact congrArg (Quot.mk (chF2Rel _))
      (Subtype.ext (Prod.ext rfl (Prod.ext α.onSub.f.map_zero α.onSub.f.map_zero)))

/-- Single non-zero `𝔽₂` object with zero differential. -/
private def ChF2One : ChF2Obj where
  code := .one
  d := zeroHom F2AbGroup F2AbGroup
  dd := fun _ => rfl

private def chF2FromPt (A : ChF2Obj) : ChF2Hom ChF2Pt A where
  f := zeroHom ZeroAbGroup A.code.ab
  comm := fun _ => A.d.map_zero

private theorem clause4_witnesses :
    ∃ (S : HomotopySpaceCat) (C : HoCofiberData S) (H : HomologyTheory S C),
      (∃ (W U V X : S.Obj) (f : S.Hom W U) (g : S.Hom W V) (i : S.Hom U X) (j : S.Hom V X)
         (hpo : S.IsHoPushout f g i j),
        let α : PairMor ⟨V, W, g⟩ ⟨X, U, i⟩ := ⟨j, f, (S.hopo_comm hpo).symm⟩
        (∃ x : (H.Hrel 0 ⟨V, W, g⟩).Carrier, x ≠ (H.Hrel 0 ⟨V, W, g⟩).zero) ∧
        IsAbIso (H.HrelMap 0 α)) ∧
      (∃ (W' U' V' X' : S.Obj) (f' : S.Hom W' U') (g' : S.Hom W' V')
         (i' : S.Hom U' X') (j' : S.Hom V' X') (hcomm : S.comp j' g' = S.comp i' f'),
        ¬ S.IsHoPushout f' g' i' j' ∧
        ¬ IsAbIso (H.HrelMap 0 (⟨j', f', hcomm⟩ : PairMor ⟨V', W', g'⟩ ⟨X', U', i'⟩))) := by
  refine ⟨ChF2Cat, ChF2Cofib, ChF2Homology, ?_, ?_⟩
  · -- Positive witness: W = 0, U = 0, V = F2, X = F2, f = id 0, g = 0→F2, i = 0→F2, j = id F2
    have hpo : ChF2Cat.IsHoPushout (ChF2Hom.id ChF2Pt) (chF2FromPt ChF2One)
                 (chF2FromPt ChF2One) (ChF2Hom.id ChF2One) := by
      refine ⟨ChF2Hom.ext fun _ => rfl, ?_⟩
      exact ⟨fun x y h => by
               induction x using Quot.ind with | _ a =>
               induction y using Quot.ind with | _ b =>
               exact h,
             fun y => ⟨y, by induction y using Quot.ind with | _ _ => rfl⟩⟩
    refine ⟨ChF2Pt, ChF2Pt, ChF2One, ChF2One,
      ChF2Hom.id ChF2Pt, chF2FromPt ChF2One, chF2FromPt ChF2One, ChF2Hom.id ChF2One,
      hpo, ?_, (clause1b_excision ChF2Cat ChF2Cofib ChF2Homology _ _ _ _ hpo).2 0⟩
    refine ⟨Quot.mk (chF2Rel (chF2Cone (chF2FromPt ChF2One))) ⟨(true, ()), rfl⟩, ?_⟩
    intro heq
    rcases chF2Rel_eqv (chF2Cone (chF2FromPt ChF2One)) heq with ⟨z, hz⟩
    have h1 : false = true := congrArg Prod.fst hz
    cases h1
  · -- Negative witness: W' = 0, U' = 0, V' = 0, X' = F2, f' = id 0, g' = id 0, i' = 0→F2, j' = 0→F2
    have hcomm : ChF2Cat.comp (chF2FromPt ChF2One) (ChF2Hom.id ChF2Pt) =
                 ChF2Cat.comp (chF2FromPt ChF2One) (ChF2Hom.id ChF2Pt) := rfl
    have hnot_iso : ¬ IsAbIso (ChF2Homology.HrelMap 0
        (⟨chF2FromPt ChF2One, ChF2Hom.id ChF2Pt, hcomm⟩ :
          PairMor ⟨ChF2Pt, ChF2Pt, ChF2Hom.id ChF2Pt⟩ ⟨ChF2One, ChF2Pt, chF2FromPt ChF2One⟩)) := by
      intro hiso
      rcases hiso.2 (Quot.mk (chF2Rel (chF2Cone (chF2FromPt ChF2One))) ⟨(true, ()), rfl⟩) with ⟨x, hx⟩
      induction x using Quot.ind with | _ a =>
      rcases chF2Rel_eqv (chF2Cone (chF2FromPt ChF2One)) hx with ⟨z, hz⟩
      have h1 : false = true := congrArg Prod.fst hz
      cases h1
    refine ⟨ChF2Pt, ChF2Pt, ChF2Pt, ChF2One,
      ChF2Hom.id ChF2Pt, ChF2Hom.id ChF2Pt, chF2FromPt ChF2One, chF2FromPt ChF2One,
      hcomm, ?_, hnot_iso⟩
    intro hpo
    exact hnot_iso ((clause1b_excision ChF2Cat ChF2Cofib ChF2Homology _ _ _ _ hpo).2 0)

end OMA.S_mo_300503.Proof

theorem OMA.solution : type_of% @OMA.S_mo_300503.main :=
  ⟨⟨OMA.S_mo_300503.Proof.clause1a_rel_weq_iso,
    OMA.S_mo_300503.Proof.clause1b_excision⟩,
   OMA.S_mo_300503.Proof.clause2_non_cofibration,
   ⟨OMA.S_mo_300503.Proof.clause3a_cone_equiv,
    OMA.S_mo_300503.Proof.clause3b_non_split⟩,
   OMA.S_mo_300503.Proof.clause4_witnesses⟩
