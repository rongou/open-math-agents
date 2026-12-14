import OMAStatements.S_mo_292883
import Mathlib

namespace LabA
open OMA.S_mo_292883

theorem g_add_zero (A : AbGroup) (a : A.carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

theorem g_add_neg (A : AbGroup) (a : A.carrier) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.neg_add_cancel]

theorem g_neg_zero (A : AbGroup) : A.neg A.zero = A.zero := by
  have h := A.neg_add_cancel A.zero
  rw [g_add_zero] at h
  exact h

theorem g_sub_zero (A : AbGroup) (a : A.carrier) : A.sub a A.zero = a := by
  unfold AbGroup.sub
  rw [g_neg_zero, g_add_zero]

theorem g_sub_self (A : AbGroup) (a : A.carrier) : A.sub a a = A.zero := by
  unfold AbGroup.sub
  exact g_add_neg A a

theorem g_eq_of_sub (A : AbGroup) (a b : A.carrier) (h : A.sub a b = A.zero) : a = b := by
  have h1 : A.add (A.add a (A.neg b)) b = a := by
    rw [A.add_assoc, A.neg_add_cancel, g_add_zero]
  have h2 : A.add a (A.neg b) = A.zero := h
  rw [h2, A.zero_add] at h1
  exact h1.symm

theorem g_sub_add_sub (A : AbGroup) (a b c : A.carrier) :
    A.add (A.sub a b) (A.sub b c) = A.sub a c := by
  unfold AbGroup.sub
  rw [A.add_assoc, ← A.add_assoc (A.neg b), A.neg_add_cancel, A.zero_add]

theorem g_eq_neg_of_add (A : AbGroup) (a b : A.carrier) (h : A.add a b = A.zero) :
    a = A.neg b := by
  have h1 : A.add (A.add a b) (A.neg b) = a := by
    rw [A.add_assoc, g_add_neg, g_add_zero]
  rw [h, A.zero_add] at h1
  exact h1.symm

theorem g_neg_sub (A : AbGroup) (a b : A.carrier) : A.neg (A.sub a b) = A.sub b a := by
  have h : A.add (A.sub b a) (A.sub a b) = A.zero := by
    rw [g_sub_add_sub, g_sub_self]
  exact (g_eq_neg_of_add A _ _ h).symm

theorem g_sub_sub_self (A : AbGroup) (a b : A.carrier) : A.sub (A.sub a b) a = A.neg b := by
  unfold AbGroup.sub
  rw [A.add_comm a (A.neg b), A.add_assoc, g_add_neg, g_add_zero]

theorem h_map_sub {A B : AbGroup} (f : AbHom A B) (x y : A.carrier) :
    f.toFun (A.sub x y) = B.sub (f.toFun x) (f.toFun y) := by
  unfold AbGroup.sub
  rw [f.map_add, f.map_neg]

theorem d_d (C : CochainComplex) (k : Nat) (x : (C.obj k).carrier) :
    (C.d (k + 1)).toFun ((C.d k).toFun x) = (C.obj (k + 1 + 1)).zero :=
  C.d_comp_d k x

theorem rel0 {T N : CochainComplex} {kMap : CochainMap T N} {rMap : CochainMap N T}
    (H : RetractHomotopy T N kMap rMap) (x : (T.obj 0).carrier)
    (hd : (T.d 0).toFun x = (T.obj (0 + 1)).zero)
    (hk : (kMap.f 0).toFun x = (N.obj 0).zero) :
    x = (T.obj 0).zero := by
  have h := H.homotopy_zero x
  rw [hd, hk, (rMap.f 0).map_zero, (H.L 0).map_zero, g_sub_zero] at h
  exact h

theorem relS {T N : CochainComplex} {kMap : CochainMap T N} {rMap : CochainMap N T}
    (H : RetractHomotopy T N kMap rMap) (k : Nat) (x : (T.obj (k + 1)).carrier)
    (hd : (T.d (k + 1)).toFun x = (T.obj (k + 1 + 1)).zero)
    (hk : (kMap.f (k + 1)).toFun x = (N.obj (k + 1)).zero) :
    (T.d k).toFun ((H.L k).toFun x) = x := by
  have h := H.homotopy_succ k x
  rw [hd, hk, (rMap.f (k + 1)).map_zero, (H.L (k + 1)).map_zero, g_sub_zero, g_add_zero] at h
  exact h.symm

theorem part1 :
    ∀ (T N : CochainComplex) (kMap : CochainMap T N) (rMap : CochainMap N T)
        (H : RetractHomotopy T N kMap rMap),
        IsStrongHomotopy H →
        (∀ ω : RelCocycle T N kMap 0, ω.val = (T.obj 0).zero) ∧
        (∀ (k : Nat) (ω : RelCocycle T N kMap (k + 1)),
          (T.d k).toFun ((H.L k).toFun ω.val) = ω.val ∧
          (kMap.f k).toFun ((H.L k).toFun ω.val) = (N.obj k).zero) := by
  intro T N kMap rMap H hS
  refine ⟨?_, ?_⟩
  · intro ω
    exact rel0 H ω.val ω.property.1 ω.property.2
  · intro k ω
    exact ⟨relS H k ω.val ω.property.1 ω.property.2, hS k ω.val ω.property.2⟩

theorem rel_equiv (M N : CochainComplex) (ρ : CochainMap M N) (k : Nat) :
    Equivalence (RelCohomologous M N ρ k) := by
  cases k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro x
      show (M.obj 0).sub x.val x.val = (M.obj 0).zero
      exact g_sub_self _ _
    · intro x y h
      have h' : (M.obj 0).sub x.val y.val = (M.obj 0).zero := h
      show (M.obj 0).sub y.val x.val = (M.obj 0).zero
      rw [← g_neg_sub, h', g_neg_zero]
    · intro x y z h1 h2
      have h1' : (M.obj 0).sub x.val y.val = (M.obj 0).zero := h1
      have h2' : (M.obj 0).sub y.val z.val = (M.obj 0).zero := h2
      show (M.obj 0).sub x.val z.val = (M.obj 0).zero
      rw [← g_sub_add_sub _ x.val y.val z.val, h1', h2', (M.obj 0).zero_add]
  | succ k =>
    refine ⟨?_, ?_, ?_⟩
    · intro x
      refine ⟨(M.obj k).zero, (ρ.f k).map_zero, ?_⟩
      show (M.d k).toFun (M.obj k).zero = (M.obj (k + 1)).sub x.val x.val
      rw [(M.d k).map_zero, g_sub_self]
    · intro x y h
      obtain ⟨z, hz1, hz2⟩ := h
      have hz2' : (M.d k).toFun z = (M.obj (k + 1)).sub x.val y.val := hz2
      refine ⟨(M.obj k).neg z, ?_, ?_⟩
      · rw [(ρ.f k).map_neg, hz1, g_neg_zero]
      · show (M.d k).toFun ((M.obj k).neg z) = (M.obj (k + 1)).sub y.val x.val
        rw [(M.d k).map_neg, hz2', g_neg_sub]
    · intro x y w h1 h2
      obtain ⟨z1, ha1, hb1⟩ := h1
      obtain ⟨z2, ha2, hb2⟩ := h2
      have hb1' : (M.d k).toFun z1 = (M.obj (k + 1)).sub x.val y.val := hb1
      have hb2' : (M.d k).toFun z2 = (M.obj (k + 1)).sub y.val w.val := hb2
      refine ⟨(M.obj k).add z1 z2, ?_, ?_⟩
      · rw [(ρ.f k).map_add, ha1, ha2, (N.obj k).zero_add]
      · show (M.d k).toFun ((M.obj k).add z1 z2) = (M.obj (k + 1)).sub x.val w.val
        rw [(M.d k).map_add, hb1', hb2', g_sub_add_sub]

theorem rel_exact (M N : CochainComplex) (ρ : CochainMap M N) (k : Nat)
    (x y : RelCocycle M N ρ k)
    (h : Quot.mk (RelCohomologous M N ρ k) x = Quot.mk (RelCohomologous M N ρ k) y) :
    RelCohomologous M N ρ k x y :=
  (rel_equiv M N ρ k).eqvGen_iff.mp (Quot.eqvGen_exact h)

theorem p4_zero {U M N : CochainComplex} {iMap : CochainMap U M} {ρ : CochainMap M N}
    (Tb : TubularNeighborhood U M N iMap ρ) (y : (M.obj 0).carrier)
    (hρ : (ρ.f 0).toFun y = (N.obj 0).zero)
    (hl : (Tb.lMap.f (0 + 1)).toFun ((M.d 0).toFun y) = (Tb.T.obj (0 + 1)).zero) :
    ∃ ξ : (U.obj 0).carrier, (iMap.f 0).toFun ξ = y := by
  apply Tb.lift_zero_on_T 0 y
  apply rel0 Tb.H
  · rw [← Tb.lMap.comm_d, hl]
  · rw [Tb.factor_ρ, hρ]

theorem p4_succ {U M N : CochainComplex} {iMap : CochainMap U M} {ρ : CochainMap M N}
    (Tb : TubularNeighborhood U M N iMap ρ) (m : Nat) (y : (M.obj (m + 1)).carrier)
    (hρ : (ρ.f (m + 1)).toFun y = (N.obj (m + 1)).zero)
    (hl : (Tb.lMap.f (m + 1 + 1)).toFun ((M.d (m + 1)).toFun y) =
      (Tb.T.obj (m + 1 + 1)).zero) :
    ∃ (ξ : (U.obj (m + 1)).carrier) (γ : (M.obj m).carrier),
      (ρ.f m).toFun γ = (N.obj m).zero ∧
      (iMap.f (m + 1)).toFun ξ = (M.obj (m + 1)).sub y ((M.d m).toFun γ) := by
  have hd : (Tb.T.d (m + 1)).toFun ((Tb.lMap.f (m + 1)).toFun y) =
      (Tb.T.obj (m + 1 + 1)).zero := by
    rw [← Tb.lMap.comm_d, hl]
  have hk : (Tb.kMap.f (m + 1)).toFun ((Tb.lMap.f (m + 1)).toFun y) =
      (N.obj (m + 1)).zero := by
    rw [Tb.factor_ρ, hρ]
  have hβ1 : (Tb.T.d m).toFun ((Tb.H.L m).toFun ((Tb.lMap.f (m + 1)).toFun y)) =
      (Tb.lMap.f (m + 1)).toFun y :=
    relS Tb.H m ((Tb.lMap.f (m + 1)).toFun y) hd hk
  have hβ2 : (Tb.kMap.f m).toFun ((Tb.H.L m).toFun ((Tb.lMap.f (m + 1)).toFun y)) =
      (N.obj m).zero :=
    Tb.strong m ((Tb.lMap.f (m + 1)).toFun y) hk
  obtain ⟨γ, hγ⟩ := Tb.lMap_surj m ((Tb.H.L m).toFun ((Tb.lMap.f (m + 1)).toFun y))
  have hργ : (ρ.f m).toFun γ = (N.obj m).zero := by
    rw [← Tb.factor_ρ, hγ]
    exact hβ2
  have hz : (Tb.lMap.f (m + 1)).toFun ((M.obj (m + 1)).sub y ((M.d m).toFun γ)) =
      (Tb.T.obj (m + 1)).zero := by
    rw [h_map_sub, Tb.lMap.comm_d, hγ, hβ1]
    exact g_sub_self _ _
  obtain ⟨ξ, hξ⟩ := Tb.lift_zero_on_T (m + 1) _ hz
  exact ⟨ξ, γ, hργ, hξ⟩

theorem p4_all {U M N : CochainComplex} {iMap : CochainMap U M} {ρ : CochainMap M N}
    (Tb : TubularNeighborhood U M N iMap ρ) (j : Nat) (y : (M.obj j).carrier)
    (hρ : (ρ.f j).toFun y = (N.obj j).zero)
    (hl : (Tb.lMap.f (j + 1)).toFun ((M.d j).toFun y) = (Tb.T.obj (j + 1)).zero) :
    ∃ ξ : (U.obj j).carrier, (M.d j).toFun ((iMap.f j).toFun ξ) = (M.d j).toFun y := by
  cases j with
  | zero =>
    obtain ⟨ξ, hξ⟩ := p4_zero Tb y hρ hl
    exact ⟨ξ, by rw [hξ]⟩
  | succ m =>
    obtain ⟨ξ, γ, _, hξ⟩ := p4_succ Tb m y hρ hl
    refine ⟨ξ, ?_⟩
    rw [hξ, h_map_sub, d_d, g_sub_zero]

theorem surj_rep (S : ExcisionSystem) (k : Nat) (α : RelCocycle S.M S.N S.ρ k) :
    ∃ a : Cohomology S.U k,
      inducedExcisionMap S k a = Quot.mk (RelCohomologous S.M S.N S.ρ k) α := by
  cases k with
  | zero =>
    have hα1 : (S.M.d 0).toFun α.val = (S.M.obj (0 + 1)).zero := α.property.1
    have hα2 : (S.ρ.f 0).toFun α.val = (S.N.obj 0).zero := α.property.2
    have hl : (S.baseTubular.lMap.f (0 + 1)).toFun ((S.M.d 0).toFun α.val) =
        (S.baseTubular.T.obj (0 + 1)).zero := by
      rw [hα1, (S.baseTubular.lMap.f (0 + 1)).map_zero]
    obtain ⟨ξ, hξ⟩ := p4_zero S.baseTubular α.val hα2 hl
    have hdξ : (S.U.d 0).toFun ξ = (S.U.obj (0 + 1)).zero := by
      apply S.iMap_inj (0 + 1)
      rw [S.iMap.comm_d, hξ, hα1, (S.iMap.f (0 + 1)).map_zero]
    refine ⟨Quot.mk (Cohomologous S.U 0) ⟨ξ, hdξ⟩, ?_⟩
    show Quot.mk (RelCohomologous S.M S.N S.ρ 0) (inducedCocycleMap S 0 ⟨ξ, hdξ⟩) =
      Quot.mk (RelCohomologous S.M S.N S.ρ 0) α
    apply Quot.sound
    show (S.M.obj 0).sub ((S.iMap.f 0).toFun ξ) α.val = (S.M.obj 0).zero
    rw [hξ]
    exact g_sub_self _ _
  | succ m =>
    have hα1 : (S.M.d (m + 1)).toFun α.val = (S.M.obj (m + 1 + 1)).zero := α.property.1
    have hα2 : (S.ρ.f (m + 1)).toFun α.val = (S.N.obj (m + 1)).zero := α.property.2
    have hl : (S.baseTubular.lMap.f (m + 1 + 1)).toFun ((S.M.d (m + 1)).toFun α.val) =
        (S.baseTubular.T.obj (m + 1 + 1)).zero := by
      rw [hα1, (S.baseTubular.lMap.f (m + 1 + 1)).map_zero]
    obtain ⟨ξ, γ, hγ, hξ⟩ := p4_succ S.baseTubular m α.val hα2 hl
    have hdξ : (S.U.d (m + 1)).toFun ξ = (S.U.obj (m + 1 + 1)).zero := by
      apply S.iMap_inj (m + 1 + 1)
      rw [S.iMap.comm_d, hξ, h_map_sub, hα1, d_d, g_sub_zero,
        (S.iMap.f (m + 1 + 1)).map_zero]
    refine ⟨Quot.mk (Cohomologous S.U (m + 1)) ⟨ξ, hdξ⟩, ?_⟩
    show Quot.mk (RelCohomologous S.M S.N S.ρ (m + 1))
        (inducedCocycleMap S (m + 1) ⟨ξ, hdξ⟩) =
      Quot.mk (RelCohomologous S.M S.N S.ρ (m + 1)) α
    apply Quot.sound
    refine ⟨(S.M.obj m).neg γ, ?_, ?_⟩
    · rw [(S.ρ.f m).map_neg, hγ, g_neg_zero]
    · show (S.M.d m).toFun ((S.M.obj m).neg γ) =
        (S.M.obj (m + 1)).sub ((S.iMap.f (m + 1)).toFun ξ) α.val
      rw [(S.M.d m).map_neg, hξ, g_sub_sub_self]

theorem inj_rep (S : ExcisionSystem) (k : Nat) (η η' : Cocycle S.U k)
    (h : RelCohomologous S.M S.N S.ρ k (inducedCocycleMap S k η) (inducedCocycleMap S k η')) :
    Cohomologous S.U k η η' := by
  cases k with
  | zero =>
    have h' : (S.M.obj 0).sub ((S.iMap.f 0).toFun η.val) ((S.iMap.f 0).toFun η'.val) =
        (S.M.obj 0).zero := h
    have h2 : η.val = η'.val := S.iMap_inj 0 _ _ (g_eq_of_sub _ _ _ h')
    show (S.U.obj 0).sub η.val η'.val = (S.U.obj 0).zero
    rw [h2]
    exact g_sub_self _ _
  | succ j =>
    obtain ⟨y, hy1, hy2⟩ := h
    have hy2' : (S.M.d j).toFun y =
        (S.M.obj (j + 1)).sub ((S.iMap.f (j + 1)).toFun η.val)
          ((S.iMap.f (j + 1)).toFun η'.val) := hy2
    have hη : (S.U.d (j + 1)).toFun η.val = (S.U.obj (j + 1 + 1)).zero := η.property
    have hη' : (S.U.d (j + 1)).toFun η'.val = (S.U.obj (j + 1 + 1)).zero := η'.property
    have hζ : (S.U.d (j + 1)).toFun ((S.U.obj (j + 1)).sub η.val η'.val) =
        (S.U.obj (j + 1 + 1)).zero := by
      rw [h_map_sub, hη, hη', g_sub_self]
    have hiζ : (S.iMap.f (j + 1)).toFun ((S.U.obj (j + 1)).sub η.val η'.val) =
        (S.M.obj (j + 1)).sub ((S.iMap.f (j + 1)).toFun η.val)
          ((S.iMap.f (j + 1)).toFun η'.val) :=
      h_map_sub _ _ _
    obtain ⟨Tb, hTb⟩ :=
      S.shrinkingTubular (j + 1) ⟨(S.U.obj (j + 1)).sub η.val η'.val, hζ⟩
    have hTb' : (Tb.lMap.f (j + 1)).toFun
        ((S.iMap.f (j + 1)).toFun ((S.U.obj (j + 1)).sub η.val η'.val)) =
        (Tb.T.obj (j + 1)).zero := hTb
    have hl : (Tb.lMap.f (j + 1)).toFun ((S.M.d j).toFun y) = (Tb.T.obj (j + 1)).zero := by
      rw [hy2', ← hiζ]
      exact hTb'
    obtain ⟨ξ, hξ⟩ := p4_all Tb j y hy1 hl
    refine ⟨ξ, ?_⟩
    show (S.U.d j).toFun ξ = (S.U.obj (j + 1)).sub η.val η'.val
    apply S.iMap_inj (j + 1)
    rw [S.iMap.comm_d, hξ, hy2', hiζ]

theorem surj (S : ExcisionSystem) (k : Nat) :
    Function.Surjective (inducedExcisionMap S k) := by
  intro b
  refine Quot.inductionOn b ?_
  intro α
  exact surj_rep S k α

theorem inj (S : ExcisionSystem) (k : Nat) :
    Function.Injective (inducedExcisionMap S k) := by
  intro a b
  refine Quot.inductionOn a ?_
  intro η
  refine Quot.inductionOn b ?_
  intro η' h
  have h' : Quot.mk (RelCohomologous S.M S.N S.ρ k) (inducedCocycleMap S k η) =
      Quot.mk (RelCohomologous S.M S.N S.ρ k) (inducedCocycleMap S k η') := h
  exact Quot.sound (inj_rep S k η η' (rel_exact S.M S.N S.ρ k _ _ h'))

theorem part2 :
    ∀ (S : ExcisionSystem) (k : Nat), Function.Bijective (inducedExcisionMap S k) := by
  intro S k
  exact ⟨inj S k, surj S k⟩

end LabA

namespace LabB
open OMA.S_mo_292883

/-! Toolkit: three concrete groups, a few homomorphisms, three-term complexes. -/

/-- Equality of integer pairs from equality of the components. -/
theorem pair_eq {a b c d : Int} (h1 : a = c) (h2 : b = d) : (a, b) = (c, d) := by
  rw [h1, h2]

/-- The integers. -/
def zG : AbGroup where
  carrier := Int
  zero := 0
  add := fun a b => a + b
  neg := fun a => -a
  add_assoc := by
    intro (a : Int) (b : Int) (c : Int)
    show a + b + c = a + (b + c)
    omega
  zero_add := by
    intro (a : Int)
    show 0 + a = a
    omega
  add_comm := by
    intro (a : Int) (b : Int)
    show a + b = b + a
    omega
  neg_add_cancel := by
    intro (a : Int)
    show -a + a = 0
    omega

/-- Pairs of integers. -/
def zzG : AbGroup where
  carrier := Int × Int
  zero := (0, 0)
  add := fun p q => (p.1 + q.1, p.2 + q.2)
  neg := fun p => (-p.1, -p.2)
  add_assoc := by
    intro (a : Int × Int) (b : Int × Int) (c : Int × Int)
    show (a.1 + b.1 + c.1, a.2 + b.2 + c.2) = (a.1 + (b.1 + c.1), a.2 + (b.2 + c.2))
    exact pair_eq (by omega) (by omega)
  zero_add := by
    rintro ⟨a1, a2⟩
    show ((0 : Int) + a1, (0 : Int) + a2) = (a1, a2)
    exact pair_eq (by omega) (by omega)
  add_comm := by
    intro (a : Int × Int) (b : Int × Int)
    show (a.1 + b.1, a.2 + b.2) = (b.1 + a.1, b.2 + a.2)
    exact pair_eq (by omega) (by omega)
  neg_add_cancel := by
    intro (a : Int × Int)
    show (-a.1 + a.1, -a.2 + a.2) = ((0 : Int), (0 : Int))
    exact pair_eq (by omega) (by omega)

/-- The trivial group. -/
def uG : AbGroup where
  carrier := Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_comm := fun _ _ => rfl
  neg_add_cancel := fun _ => rfl

theorem neg_zero_eq (A : AbGroup) : A.neg A.zero = A.zero := by
  have h := A.neg_add_cancel A.zero
  rw [A.add_comm, A.zero_add] at h
  exact h

/-- The zero homomorphism. -/
def zeroHom (A B : AbGroup) : AbHom A B where
  toFun := fun _ => B.zero
  map_zero := rfl
  map_add := fun _ _ => (B.zero_add B.zero).symm
  map_neg := fun _ => (neg_zero_eq B).symm

/-- The identity homomorphism. -/
def idHom (A : AbGroup) : AbHom A A where
  toFun := fun x => x
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_neg := fun _ => rfl

/-- `n ↦ (n, 0)`. -/
def inlHom : AbHom zG zzG where
  toFun := fun (n : Int) => ((n, 0) : Int × Int)
  map_zero := rfl
  map_add := by
    intro (x : Int) (y : Int)
    show ((x + y, 0) : Int × Int) = (x + y, 0 + 0)
    exact pair_eq rfl (by omega)
  map_neg := by
    intro (x : Int)
    show ((-x, 0) : Int × Int) = (-x, -0)
    exact pair_eq rfl (by omega)

/-- `m ↦ (0, m)`. -/
def inrHom : AbHom zG zzG where
  toFun := fun (m : Int) => ((0, m) : Int × Int)
  map_zero := rfl
  map_add := by
    intro (x : Int) (y : Int)
    show ((0, x + y) : Int × Int) = (0 + 0, x + y)
    exact pair_eq (by omega) rfl
  map_neg := by
    intro (x : Int)
    show ((0, -x) : Int × Int) = (-0, -x)
    exact pair_eq (by omega) rfl

/-- `(n, c) ↦ n`. -/
def fstHom : AbHom zzG zG where
  toFun := fun (p : Int × Int) => p.1
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_neg := fun _ => rfl

/-- `(n, c) ↦ c`. -/
def sndHom : AbHom zzG zG where
  toFun := fun (p : Int × Int) => p.2
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_neg := fun _ => rfl

/-- `c ↦ (-c, c)`. -/
def antiHom : AbHom zG zzG where
  toFun := fun (c : Int) => ((-c, c) : Int × Int)
  map_zero := by
    show ((-0, 0) : Int × Int) = (0, 0)
    exact pair_eq (by omega) rfl
  map_add := by
    intro (x : Int) (y : Int)
    show ((-(x + y), x + y) : Int × Int) = (-x + -y, x + y)
    exact pair_eq (by omega) rfl
  map_neg := fun _ => rfl

/-- Objects of a complex concentrated in degrees 0, 1, 2. -/
def obj3 (A B C : AbGroup) : Nat → AbGroup
  | 0 => A
  | 1 => B
  | 2 => C
  | _ + 3 => uG

/-- Differentials of a complex concentrated in degrees 0, 1, 2. -/
def d3 {A B C : AbGroup} (f : AbHom A B) (g : AbHom B C) :
    (k : Nat) → AbHom (obj3 A B C k) (obj3 A B C (k + 1))
  | 0 => f
  | 1 => g
  | 2 => zeroHom C uG
  | _ + 3 => zeroHom uG uG

/-- The complex `A → B → C → 0 → 0 → ...`. -/
def cx3 {A B C : AbGroup} (f : AbHom A B) (g : AbHom B C)
    (h : ∀ x, g.toFun (f.toFun x) = C.zero) : CochainComplex where
  obj := obj3 A B C
  d := d3 f g
  d_comp_d := by
    intro k x
    match k, x with
    | 0, x => exact h x
    | 1, x => rfl
    | 2, x => rfl
    | k + 3, x => rfl

/-- Components of a map between three-term complexes. -/
def hom3 {A B C A' B' C' : AbGroup} (p : AbHom A A') (q : AbHom B B') (r : AbHom C C') :
    (k : Nat) → AbHom (obj3 A B C k) (obj3 A' B' C' k)
  | 0 => p
  | 1 => q
  | 2 => r
  | _ + 3 => zeroHom uG uG

/-- A cochain map between three-term complexes from two commuting squares. -/
def map3 {A B C A' B' C' : AbGroup} {f : AbHom A B} {g : AbHom B C}
    {h : ∀ x, g.toFun (f.toFun x) = C.zero} {f' : AbHom A' B'} {g' : AbHom B' C'}
    {h' : ∀ x, g'.toFun (f'.toFun x) = C'.zero}
    (p : AbHom A A') (q : AbHom B B') (r : AbHom C C')
    (hf : ∀ x, q.toFun (f.toFun x) = f'.toFun (p.toFun x))
    (hg : ∀ x, r.toFun (g.toFun x) = g'.toFun (q.toFun x)) :
    CochainMap (cx3 f g h) (cx3 f' g' h') where
  f := hom3 p q r
  comm_d := by
    intro k x
    match k, x with
    | 0, x => exact hf x
    | 1, x => exact hg x
    | 2, x => rfl
    | k + 3, x => rfl

/-- Components of a degree `-1` map on a three-term complex. -/
def L3 {A B C : AbGroup} (s : AbHom B A) (t : AbHom C B) :
    (k : Nat) → AbHom (obj3 A B C (k + 1)) (obj3 A B C k)
  | 0 => s
  | 1 => t
  | 2 => zeroHom uG C
  | _ + 3 => zeroHom uG uG

/-- The zero complex. -/
def unitCx : CochainComplex where
  obj := fun _ => uG
  d := fun _ => zeroHom uG uG
  d_comp_d := fun _ _ => rfl

/-- The map to the zero complex. -/
def toUnitMap (C : CochainComplex) : CochainMap C unitCx where
  f := fun k => zeroHom (C.obj k) uG
  comm_d := fun _ _ => rfl

/-- The map from the zero complex. -/
def fromUnitMap (C : CochainComplex) : CochainMap unitCx C where
  f := fun k => zeroHom uG (C.obj k)
  comm_d := fun k _ => ((C.d k).map_zero).symm

/-! Part 4: a retraction homotopy that is not strong. -/

/-- `Z → Z × Z → Z`, `n ↦ (n, 0)`, `(n, c) ↦ c`. -/
def T4 : CochainComplex := cx3 inlHom sndHom (fun _ => rfl)

/-- `Z → Z → 0`, the first map the identity. -/
def N4 : CochainComplex := cx3 (idHom zG) (zeroHom zG uG) (fun _ => rfl)

def k4 : CochainMap T4 N4 :=
  map3 (idHom zG) fstHom (zeroHom zG uG) (fun _ => rfl) (fun _ => rfl)

def r4 : CochainMap N4 T4 :=
  map3 (idHom zG) inlHom (zeroHom uG zG) (fun _ => rfl) (fun _ => rfl)

def H4 : RetractHomotopy T4 N4 k4 r4 where
  retract := by
    intro k x
    match k, x with
    | 0, x => rfl
    | 1, x => rfl
    | 2, x => rfl
    | k + 3, x => rfl
  L := L3 sndHom antiHom
  homotopy_zero := by
    intro ω
    have key : ∀ w : Int, w + -w = 0 := by
      intro w
      omega
    exact key ω
  homotopy_succ := by
    intro k ω
    match k, ω with
    | 0, ω =>
      have key : ∀ p : Int × Int,
          ((p.1 + -p.1, p.2 + -0) : Int × Int) = (p.2 + -p.2, 0 + p.2) := by
        intro p
        exact pair_eq (by omega) (by omega)
      exact key ω
    | 1, ω =>
      have key : ∀ w : Int, w + -0 = w + 0 := by
        intro w
        omega
      exact key ω
    | 2, ω => rfl
    | k + 3, ω => rfl

def w4 : RelCocycle T4 N4 k4 2 := ⟨(1 : Int), rfl, rfl⟩

theorem part4 :
    ∃ (T N : CochainComplex) (kMap : CochainMap T N) (rMap : CochainMap N T)
        (H : RetractHomotopy T N kMap rMap) (ω : RelCocycle T N kMap 2),
        (T.d 1).toFun ((H.L 1).toFun ω.val) = ω.val ∧
        (kMap.f 1).toFun ((H.L 1).toFun ω.val) ≠ (N.obj 1).zero ∧
        ¬ IsStrongHomotopy H := by
  refine ⟨T4, N4, k4, r4, H4, w4, rfl, ?_, ?_⟩
  · intro h
    have h' : (-1 : Int) = 0 := h
    exact absurd h' (by decide)
  · intro hs
    have h' : (-1 : Int) = 0 := hs 1 (1 : Int) rfl
    exact absurd h' (by decide)

/-! Part 3: an explicit excision system. -/

/-- `0 → Z → 0`. -/
def U3 : CochainComplex := cx3 (zeroHom uG zG) (zeroHom zG uG) (fun _ => rfl)

/-- `Z → Z × Z → 0`, `m ↦ (0, m)`. -/
def M3 : CochainComplex := cx3 inrHom (zeroHom zzG uG) (fun _ => rfl)

/-- Degree one: `u ↦ (u, 0)`. -/
def i3 : CochainMap U3 M3 :=
  map3 (zeroHom uG zG) inlHom (zeroHom uG uG) (fun _ => rfl) (fun _ => rfl)

/-- `Z → Z → 0`, the first map the identity. -/
def Tt3 : CochainComplex := cx3 (idHom zG) (zeroHom zG uG) (fun _ => rfl)

/-- Degree zero: the identity; degree one: `(a, b) ↦ b`. -/
def l3 : CochainMap M3 Tt3 :=
  map3 (idHom zG) sndHom (zeroHom uG uG) (fun _ => rfl) (fun _ => rfl)

def Hh3 : RetractHomotopy Tt3 unitCx (toUnitMap Tt3) (fromUnitMap Tt3) where
  retract := fun _ _ => rfl
  L := L3 (idHom zG) (zeroHom uG zG)
  homotopy_zero := by
    intro ω
    have key : ∀ w : Int, w + -0 = w := by
      intro w
      omega
    exact key ω
  homotopy_succ := by
    intro k ω
    match k, ω with
    | 0, ω =>
      have key : ∀ w : Int, w + -0 = w + 0 := by
        intro w
        omega
      exact key ω
    | 1, ω => rfl
    | 2, ω => rfl
    | k + 3, ω => rfl

def Tb3 : TubularNeighborhood U3 M3 unitCx i3 (toUnitMap M3) where
  T := Tt3
  lMap := l3
  kMap := toUnitMap Tt3
  rMap := fromUnitMap Tt3
  factor_ρ := fun _ _ => rfl
  lMap_surj := by
    intro k β
    match k, β with
    | 0, β => exact ⟨β, rfl⟩
    | 1, β =>
      have key : ∀ b : Int, ∃ p : Int × Int, p.2 = b := fun b => ⟨(0, b), rfl⟩
      exact key β
    | 2, β => exact ⟨(), rfl⟩
    | k + 3, β => exact ⟨(), rfl⟩
  lift_zero_on_T := by
    intro k ω h
    match k, ω, h with
    | 0, ω, h => exact ⟨(), h.symm⟩
    | 1, ω, h =>
      have key : ∀ p : Int × Int, p.2 = 0 → ∃ a : Int, ((a, 0) : Int × Int) = p := by
        rintro ⟨a, b⟩ hb
        have hb' : b = 0 := hb
        exact ⟨a, pair_eq rfl hb'.symm⟩
      exact key ω h
    | 2, ω, h => exact ⟨(), rfl⟩
    | k + 3, ω, h => exact ⟨(), rfl⟩
  H := Hh3
  strong := fun _ _ _ => rfl

def S3 : ExcisionSystem where
  U := U3
  M := M3
  N := unitCx
  iMap := i3
  ρ := toUnitMap M3
  iMap_inj := by
    intro k x y h
    match k, x, y, h with
    | 0, x, y, h => rfl
    | 1, x, y, h =>
      have key : ∀ a b : Int, ((a, 0) : Int × Int) = (b, 0) → a = b := by
        intro a b hab
        exact congrArg Prod.fst hab
      exact key x y h
    | 2, x, y, h => rfl
    | k + 3, x, y, h => rfl
  ρ_comp_iMap := fun _ _ => rfl
  baseTubular := Tb3
  shrinkingTubular := by
    intro k η
    match k, η with
    | 0, η => exact ⟨Tb3, rfl⟩
    | 1, η => exact ⟨Tb3, rfl⟩
    | 2, η => exact ⟨Tb3, rfl⟩
    | k + 3, η => exact ⟨Tb3, rfl⟩

def eta3 : Cocycle S3.U 1 := ⟨(1 : Int), rfl⟩

def alpha3 : RelCocycle S3.M S3.N S3.ρ 1 := ⟨((0 : Int), (1 : Int)), rfl, rfl⟩

theorem fst_eq_of_diff (p q : Int × Int) (y : Int)
    (h : ((0 : Int), y) = (p.1 + -q.1, p.2 + -q.2)) : p.1 = q.1 := by
  have h1 : (0 : Int) = p.1 + -q.1 := congrArg Prod.fst h
  omega

/-- First coordinate of a relative 1-cocycle of `M3`. -/
def relFst (x : RelCocycle S3.M S3.N S3.ρ 1) : Int := Prod.fst (x.val : Int × Int)

theorem relFst_resp (a b : RelCocycle S3.M S3.N S3.ρ 1)
    (hab : RelCohomologous S3.M S3.N S3.ρ 1 a b) : relFst a = relFst b := by
  obtain ⟨y, _, hy⟩ := hab
  exact fst_eq_of_diff a.val b.val y hy

/-- The first coordinate descends to relative cohomology. -/
def relFstQ : RelCohomology S3.M S3.N S3.ρ 1 → Int := Quot.lift relFst relFst_resp

theorem part3 :
    ∃ (S : ExcisionSystem) (η : Cocycle S.U 1) (α : RelCocycle S.M S.N S.ρ 1),
        inducedExcisionMap S 1 (Quot.mk (Cohomologous S.U 1) η) ≠
          zeroRelClass S.M S.N S.ρ 1 ∧
        ∀ ξ : (S.U.obj 1).carrier, (S.iMap.f 1).toFun ξ ≠ α.val := by
  refine ⟨S3, eta3, alpha3, ?_, ?_⟩
  · intro h
    have h1 : (1 : Int) = 0 := congrArg relFstQ h
    exact absurd h1 (by decide)
  · intro ξ h
    have key : ∀ a : Int, ((a, 0) : Int × Int) = (0, 1) → False := by
      intro a ha
      have h2 : (0 : Int) = 1 := congrArg Prod.snd ha
      exact absurd h2 (by decide)
    exact key ξ h

end LabB

namespace LabA

/-- The four parts: the relative primitive lemma, bijectivity of the excision map, and the two
explicit witness complexes. -/
theorem result : type_of% @OMA.S_mo_292883.main :=
  ⟨LabA.part1, LabA.part2, LabB.part3, LabB.part4⟩

end LabA

theorem OMA.solution : type_of% @OMA.S_mo_292883.main := LabA.result
