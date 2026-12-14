import OMAStatements.S_mo_95064
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finsupp.SMul
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.Int.Defs

open OMA.S_mo_95064

namespace OMA.P_mo_95064

universe u

/-! ### Basic RMod and modSum lemmas -/

lemma mod_cancel_self {R : Type u} [CommRing R] (M : RMod.{u} R) {x : M.Carrier}
    (hx : M.add x x = x) : x = M.zero := by
  calc
    x = M.add x M.zero := (M.add_zero x).symm
    _ = M.add x (M.add x (M.neg x)) := by rw [M.add_neg]
    _ = M.add (M.add x x) (M.neg x) := (M.add_assoc x x (M.neg x)).symm
    _ = M.add x (M.neg x) := by rw [hx]
    _ = M.zero := M.add_neg x

lemma mod_smul_zero {R : Type u} [CommRing R] (M : RMod.{u} R) (r : R) :
    M.smul r M.zero = M.zero := by
  apply mod_cancel_self M
  rw [← M.smul_add, M.add_zero]

lemma mod_zero_smul {R : Type u} [CommRing R] (M : RMod.{u} R) (x : M.Carrier) :
    M.smul 0 x = M.zero := by
  apply mod_cancel_self M
  rw [← M.add_smul, _root_.zero_add]

lemma mod_neg_unique {R : Type u} [CommRing R] (M : RMod.{u} R) {x y : M.Carrier}
    (h : M.add x y = M.zero) : y = M.neg x := by
  calc
    y = M.add M.zero y := (M.zero_add y).symm
    _ = M.add (M.add (M.neg x) x) y := by rw [M.add_comm (M.neg x) x, M.add_neg]
    _ = M.add (M.neg x) (M.add x y) := M.add_assoc _ _ _
    _ = M.add (M.neg x) M.zero := by rw [h]
    _ = M.neg x := M.add_zero _

lemma mod_neg_eq_neg_one_smul {R : Type u} [CommRing R] (M : RMod.{u} R) (x : M.Carrier) :
    M.smul (-1) x = M.neg x := by
  apply mod_neg_unique M
  calc
    M.add x (M.smul (-1) x) = M.add (M.smul 1 x) (M.smul (-1) x) := by rw [M.one_smul]
    _ = M.smul (1 + (-1)) x := (M.add_smul 1 (-1) x).symm
    _ = M.smul 0 x := by rw [_root_.add_neg_cancel]
    _ = M.zero := mod_zero_smul M x

lemma mod_neg_neg {R : Type u} [CommRing R] (M : RMod.{u} R) (x : M.Carrier) :
    M.neg (M.neg x) = x := by
  symm
  apply mod_neg_unique M
  rw [M.add_comm, M.add_neg]

lemma mod_neg_zero {R : Type u} [CommRing R] (M : RMod.{u} R) :
    M.neg M.zero = M.zero := by
  symm
  apply mod_neg_unique M
  exact M.zero_add M.zero

lemma mod_neg_add {R : Type u} [CommRing R] (M : RMod.{u} R) (x y : M.Carrier) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  symm
  apply mod_neg_unique M
  calc
    M.add (M.add x y) (M.add (M.neg x) (M.neg y))
      = M.add x (M.add y (M.add (M.neg x) (M.neg y))) := M.add_assoc _ _ _
    _ = M.add x (M.add (M.neg x) (M.add y (M.neg y))) := by
        rw [← M.add_assoc y, M.add_comm y (M.neg x), M.add_assoc]
    _ = M.add x (M.add (M.neg x) M.zero) := by rw [M.add_neg]
    _ = M.add x (M.neg x) := by rw [M.add_zero]
    _ = M.zero := M.add_neg x

lemma mod_smul_neg {R : Type u} [CommRing R] (M : RMod.{u} R) (r : R) (x : M.Carrier) :
    M.smul r (M.neg x) = M.neg (M.smul r x) := by
  apply mod_neg_unique M
  rw [← M.smul_add, M.add_neg, mod_smul_zero]

lemma mod_neg_smul {R : Type u} [CommRing R] (M : RMod.{u} R) (r : R) (x : M.Carrier) :
    M.smul (-r) x = M.neg (M.smul r x) := by
  apply mod_neg_unique M
  rw [← M.add_smul, _root_.add_neg_cancel, mod_zero_smul]

lemma mod_add_neg_cancel_right {R : Type u} [CommRing R] (M : RMod.{u} R) (x y : M.Carrier) :
    M.add (M.add x y) (M.neg y) = x := by
  rw [M.add_assoc, M.add_neg, M.add_zero]

lemma mod_sub_self_eq_zero {R : Type u} [CommRing R] (M : RMod.{u} R) (x y : M.Carrier) :
    M.add x (M.neg y) = M.zero ↔ x = y := by
  constructor
  · intro h
    calc
      x = M.add x M.zero := (M.add_zero x).symm
      _ = M.add x (M.add (M.neg y) y) := by rw [M.add_comm (M.neg y) y, M.add_neg]
      _ = M.add (M.add x (M.neg y)) y := (M.add_assoc _ _ _).symm
      _ = M.add M.zero y := by rw [h]
      _ = y := M.zero_add y
  · intro h
    rw [h, M.add_neg]

lemma omaRingHom_map_neg {R S : Type u} [CommRing R] [CommRing S] (ρ : OMA.S_mo_95064.RingHom R S) (r : R) :
    ρ.toFun (-r) = -(ρ.toFun r) := by
  have h : ρ.toFun r + ρ.toFun (-r) = 0 := by
    rw [← ρ.map_add, _root_.add_neg_cancel, ρ.map_zero]
  calc
    ρ.toFun (-r) = 0 + ρ.toFun (-r) := (_root_.zero_add _).symm
    _ = (-(ρ.toFun r) + ρ.toFun r) + ρ.toFun (-r) := by rw [_root_.neg_add_cancel]
    _ = -(ρ.toFun r) + (ρ.toFun r + ρ.toFun (-r)) := _root_.add_assoc _ _ _
    _ = -(ρ.toFun r) + 0 := by rw [h]
    _ = -(ρ.toFun r) := _root_.add_zero _

lemma RHom.map_zero {R : Type u} [CommRing R] {M N : RMod.{u} R} (f : RHom M N) :
    f.toFun M.zero = N.zero := by
  calc
    f.toFun M.zero = f.toFun (M.smul 0 M.zero) := by rw [mod_zero_smul]
    _ = N.smul 0 (f.toFun M.zero) := f.map_smul 0 M.zero
    _ = N.zero := mod_zero_smul N _

lemma RHom.map_neg {R : Type u} [CommRing R] {M N : RMod.{u} R} (f : RHom M N) (x : M.Carrier) :
    f.toFun (M.neg x) = N.neg (f.toFun x) := by
  rw [← mod_neg_eq_neg_one_smul, f.map_smul, mod_neg_eq_neg_one_smul]

lemma SemiLinear.map_zero {R S : Type u} [CommRing R] [CommRing S] {ρ : OMA.S_mo_95064.RingHom R S}
    {M : RMod.{u} R} {N : RMod.{u} S} (f : SemiLinear ρ M N) :
    f.toFun M.zero = N.zero := by
  calc
    f.toFun M.zero = f.toFun (M.smul 0 M.zero) := by rw [mod_zero_smul]
    _ = N.smul (ρ.toFun 0) (f.toFun M.zero) := f.map_smul 0 M.zero
    _ = N.smul 0 (f.toFun M.zero) := by rw [ρ.map_zero]
    _ = N.zero := mod_zero_smul N _

lemma SemiLinear.map_neg {R S : Type u} [CommRing R] [CommRing S] {ρ : OMA.S_mo_95064.RingHom R S}
    {M : RMod.{u} R} {N : RMod.{u} S} (f : SemiLinear ρ M N) (x : M.Carrier) :
    f.toFun (M.neg x) = N.neg (f.toFun x) := by
  rw [← mod_neg_eq_neg_one_smul, f.map_smul, omaRingHom_map_neg ρ 1, ρ.map_one, mod_neg_eq_neg_one_smul]

def RHom.id {R : Type u} [CommRing R] (M : RMod.{u} R) : RHom M M where
  toFun x := x
  map_add _ _ := rfl
  map_smul _ _ := rfl

def RHom.comp {R : Type u} [CommRing R] {M N P : RMod.{u} R}
    (g : RHom N P) (f : RHom M N) : RHom M P where
  toFun x := g.toFun (f.toFun x)
  map_add x y := by rw [f.map_add, g.map_add]
  map_smul r x := by rw [f.map_smul, g.map_smul]

def modAddCommGroup {R : Type u} [CommRing R] (M : RMod.{u} R) : AddCommGroup M.Carrier :=
  let _ : Zero M.Carrier := ⟨M.zero⟩
  let _ : Add M.Carrier := ⟨M.add⟩
  let _ : Neg M.Carrier := ⟨M.neg⟩
  { add := M.add
    add_assoc := M.add_assoc
    zero := M.zero
    zero_add := M.zero_add
    add_zero := M.add_zero
    nsmul := nsmulRec
    neg := M.neg
    zsmul := zsmulRec
    neg_add_cancel := fun x => by change M.add (M.neg x) x = M.zero; rw [M.add_comm, M.add_neg]
    add_comm := M.add_comm }

lemma modSum_congr {R : Type u} [CommRing R] (M : RMod.{u} R) :
    ∀ {m : Nat} {f g : Fin m → M.Carrier}, (∀ i, f i = g i) → modSum M f = modSum M g
  | 0, _, _, _ => rfl
  | _ + 1, f, g, h => by
    simp only [modSum]
    rw [modSum_congr M (fun i => h i.castSucc), h _]

lemma modSum_zero {R : Type u} [CommRing R] (M : RMod.{u} R) :
    ∀ {m : Nat}, modSum M (fun _ : Fin m => M.zero) = M.zero
  | 0 => rfl
  | _ + 1 => by
    simp only [modSum]
    rw [modSum_zero M, M.zero_add]

lemma modSum_add {R : Type u} [CommRing R] (M : RMod.{u} R) :
    ∀ {m : Nat} (f g : Fin m → M.Carrier),
      M.add (modSum M f) (modSum M g) = modSum M (fun i => M.add (f i) (g i))
  | 0, _, _ => M.zero_add M.zero
  | _ + 1, f, g => by
    simp only [modSum]
    have ih := modSum_add M (fun i => f i.castSucc) (fun i => g i.castSucc)
    calc
      M.add (M.add (modSum M (fun i => f i.castSucc)) (f _))
            (M.add (modSum M (fun i => g i.castSucc)) (g _))
        = M.add (M.add (modSum M (fun i => f i.castSucc)) (modSum M (fun i => g i.castSucc)))
                (M.add (f _) (g _)) := by
            rw [M.add_assoc, ← M.add_assoc (f _), M.add_comm (f _), M.add_assoc (modSum M _), ← M.add_assoc]
      _ = M.add (modSum M (fun i => M.add (f i.castSucc) (g i.castSucc))) (M.add (f _) (g _)) := by
            rw [ih]

lemma modSum_neg {R : Type u} [CommRing R] (M : RMod.{u} R) :
    ∀ {m : Nat} (f : Fin m → M.Carrier),
      M.neg (modSum M f) = modSum M (fun i => M.neg (f i))
  | 0, _ => mod_neg_zero M
  | _ + 1, f => by
    simp only [modSum]
    rw [mod_neg_add, modSum_neg M (fun i => f i.castSucc)]

lemma modSum_smul {R : Type u} [CommRing R] (M : RMod.{u} R) (r : R) :
    ∀ {m : Nat} (f : Fin m → M.Carrier),
      M.smul r (modSum M f) = modSum M (fun i => M.smul r (f i))
  | 0, _ => mod_smul_zero M r
  | _ + 1, f => by
    simp only [modSum]
    rw [M.smul_add, modSum_smul M r (fun i => f i.castSucc)]

lemma RHom.map_modSum {R : Type u} [CommRing R] {M N : RMod.{u} R} (φ : RHom M N) :
    ∀ {m : Nat} (f : Fin m → M.Carrier),
      φ.toFun (modSum M f) = modSum N (fun i => φ.toFun (f i))
  | 0, _ => RHom.map_zero φ
  | _ + 1, f => by
    simp only [modSum]
    rw [φ.map_add, RHom.map_modSum φ (fun i => f i.castSucc)]

lemma SemiLinear.map_modSum {R S : Type u} [CommRing R] [CommRing S] {ρ : OMA.S_mo_95064.RingHom R S}
    {M : RMod.{u} R} {N : RMod.{u} S} (φ : SemiLinear ρ M N) :
    ∀ {m : Nat} (f : Fin m → M.Carrier),
      φ.toFun (modSum M f) = modSum N (fun i => φ.toFun (f i))
  | 0, _ => SemiLinear.map_zero φ
  | _ + 1, f => by
    simp only [modSum]
    rw [φ.map_add, SemiLinear.map_modSum φ (fun i => f i.castSucc)]

lemma modSum_single {R : Type u} [CommRing R] (M : RMod.{u} R) :
    ∀ {m : Nat} (i : Fin m) (x : M.Carrier),
      modSum M (fun j : Fin m => if j = i then x else M.zero) = x
  | 0, i, _ => Fin.elim0 i
  | m + 1, i, x => by
    simp only [modSum]
    induction i using Fin.lastCases with
    | last =>
      have h0 : modSum M (fun j : Fin m => if j.castSucc = Fin.last m then x else M.zero) = M.zero := by
        rw [modSum_congr M (fun j => if_neg (Fin.castSucc_lt_last j).ne)]
        exact modSum_zero M
      rw [h0, M.zero_add, if_pos (by ext; rfl)]
    | cast k =>
      have hk : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ k.castSucc :=
        (Fin.castSucc_lt_last k).ne.symm
      rw [if_neg hk, M.add_zero]
      have hcongr : modSum M (fun j : Fin m => if j.castSucc = k.castSucc then x else M.zero) =
          modSum M (fun j : Fin m => if j = k then x else M.zero) := by
        apply modSum_congr M
        intro j
        simp [Fin.castSucc_inj]
      rw [hcongr, modSum_single M k x]

lemma modSum_append {R : Type u} [CommRing R] (M : RMod.{u} R) {m : Nat} (f : Fin m → M.Carrier) :
    ∀ {n : Nat} (g : Fin n → M.Carrier),
      M.add (modSum M f) (modSum M g) = modSum M (Fin.append f g)
  | 0, g => by
    rw [modSum, M.add_zero]
    apply modSum_congr M
    intro i
    change f i = Fin.append f g (Fin.castAdd 0 i)
    exact (Fin.append_left f g i).symm
  | n + 1, g => by
    have ih := modSum_append M f (fun k : Fin n => g k.castSucc)
    change M.add (modSum M f) (M.add (modSum M (fun k : Fin n => g k.castSucc)) (g ⟨n, Nat.lt_succ_self n⟩)) =
      M.add (modSum M (fun i : Fin (m + n) => Fin.append f g i.castSucc))
        (Fin.append f g ⟨m + n, Nat.lt_succ_self (m + n)⟩)
    have hlast : Fin.append f g ⟨m + n, Nat.lt_succ_self (m + n)⟩ = g ⟨n, Nat.lt_succ_self n⟩ := by
      have h1 : (⟨m + n, Nat.lt_succ_self (m + n)⟩ : Fin (m + (n + 1))) = Fin.natAdd m ⟨n, Nat.lt_succ_self n⟩ := by
        ext; simp
      rw [h1, Fin.append_right]
    have hcast : modSum M (fun i : Fin (m + n) => Fin.append f g i.castSucc) =
        modSum M (Fin.append f (fun k : Fin n => g k.castSucc)) := by
      apply modSum_congr M
      intro i
      cases i using Fin.addCases with
      | left a =>
        have h1 : (Fin.castAdd n a).castSucc = Fin.castAdd (n + 1) a := rfl
        rw [h1, Fin.append_left, Fin.append_left]
      | right b =>
        have h1 : (Fin.natAdd m b).castSucc = Fin.natAdd m b.castSucc := by ext; simp
        rw [h1, Fin.append_right, Fin.append_right]
    rw [← M.add_assoc, ih, hlast, hcast]

def stdBasis (R : Type u) [CommRing R] (n : Nat) (i : Fin n) : Fin n → R :=
  fun j => if j = i then 1 else 0

lemma modSum_freeMod_apply {R : Type u} [CommRing R] (n : Nat) :
    ∀ {m : Nat} (f : Fin m → Fin n → R) (j : Fin n),
      modSum (freeMod R n) f j = ∑ i : Fin m, f i j
  | 0, _, _ => by simp [modSum, freeMod]
  | _ + 1, f, j => by
    dsimp only [modSum]
    rw [Fin.sum_univ_castSucc]
    change modSum (freeMod R n) (fun i => f i.castSucc) j + f ⟨_, Nat.lt_succ_self _⟩ j = _
    rw [modSum_freeMod_apply n (fun i => f i.castSucc) j]
    rfl

lemma freeMod_eq_modSum_stdBasis {R : Type u} [CommRing R] (n : Nat) (v : Fin n → R) :
    v = modSum (freeMod R n) (fun i => (freeMod R n).smul (v i) (stdBasis R n i)) := by
  funext j
  rw [modSum_freeMod_apply n (fun i => (freeMod R n).smul (v i) (stdBasis R n i)) j]
  simp only [freeMod, stdBasis, mul_ite, mul_one, mul_zero]
  exact (Fintype.sum_ite_eq j v).symm

lemma coker_gen {R : Type u} [CommRing R] {M : RMod.{u} R} {m n : Nat}
    {f : RHom (freeMod R m) (freeMod R n)} {p : RHom (freeMod R n) M}
    (hp : IsCokerPres f p) (y : M.Carrier) :
    ∃ c : Fin n → R, y = modSum M (fun i => M.smul (c i) (p.toFun (stdBasis R n i))) := by
  obtain ⟨x, hx⟩ := hp.1 y
  refine ⟨x, ?_⟩
  conv_lhs => rw [← hx, freeMod_eq_modSum_stdBasis n x]
  rw [RHom.map_modSum p]
  apply modSum_congr M
  intro i
  rw [p.map_smul (x i) (stdBasis R n i)]

lemma coker_map_zero {R : Type u} [CommRing R] {M : RMod.{u} R} {m n : Nat}
    {f : RHom (freeMod R m) (freeMod R n)} {p : RHom (freeMod R n) M}
    (hp : IsCokerPres f p) (z : Fin m → R) :
    p.toFun (f.toFun z) = M.zero :=
  (hp.2 (f.toFun z)).2 ⟨z, rfl⟩

lemma RHom_ext_on_coker {R : Type u} [CommRing R] {M N : RMod.{u} R} {m n : Nat}
    {f : RHom (freeMod R m) (freeMod R n)} {p : RHom (freeMod R n) M}
    (hp : IsCokerPres f p) (h₁ h₂ : RHom M N)
    (heq : ∀ i : Fin n, h₁.toFun (p.toFun (stdBasis R n i)) = h₂.toFun (p.toFun (stdBasis R n i))) :
    ∀ y : M.Carrier, h₁.toFun y = h₂.toFun y := by
  intro y
  obtain ⟨c, rfl⟩ := coker_gen hp y
  rw [RHom.map_modSum h₁, RHom.map_modSum h₂]
  apply modSum_congr N
  intro i
  rw [h₁.map_smul, h₂.map_smul, heq i]

lemma SemiLinear_ext_on_coker {R S : Type u} [CommRing R] [CommRing S] {ρ : OMA.S_mo_95064.RingHom R S}
    {M : RMod.{u} R} {N : RMod.{u} S} {m n : Nat}
    {f : RHom (freeMod R m) (freeMod R n)} {p : RHom (freeMod R n) M}
    (hp : IsCokerPres f p) (h₁ h₂ : SemiLinear ρ M N)
    (heq : ∀ i : Fin n, h₁.toFun (p.toFun (stdBasis R n i)) = h₂.toFun (p.toFun (stdBasis R n i))) :
    ∀ y : M.Carrier, h₁.toFun y = h₂.toFun y := by
  intro y
  obtain ⟨c, rfl⟩ := coker_gen hp y
  rw [SemiLinear.map_modSum h₁, SemiLinear.map_modSum h₂]
  apply modSum_congr N
  intro i
  rw [h₁.map_smul, h₂.map_smul, heq i]

lemma Submod.modSum_mem {R : Type u} [CommRing R] {M : RMod.{u} R} (S : Submod M) :
    ∀ {m : Nat} (f : Fin m → M.Carrier), (∀ i, S.mem (f i)) → S.mem (modSum M f)
  | 0, _, _ => S.zero_mem
  | _ + 1, f, hf => S.add_mem (Submod.modSum_mem S (fun i => f i.castSucc) (fun i => hf i.castSucc)) (hf _)

lemma quotProj_eq_zero_iff {R : Type u} [CommRing R] (B : RMod.{u} R) (A : Submod B) (x : B.Carrier) :
    (quotProj B A).toFun x = (quotMod B A).zero ↔ A.mem x := by
  change Quotient.mk (quotSetoid B A) x = Quotient.mk (quotSetoid B A) B.zero ↔ A.mem x
  rw [Quotient.eq]
  change A.mem (B.add x (B.neg B.zero)) ↔ A.mem x
  rw [mod_neg_zero, B.add_zero]

lemma quotProj_eq_iff {R : Type u} [CommRing R] (B : RMod.{u} R) (A : Submod B) (x y : B.Carrier) :
    (quotProj B A).toFun x = (quotProj B A).toFun y ↔ A.mem (B.add x (B.neg y)) := by
  change Quotient.mk (quotSetoid B A) x = Quotient.mk (quotSetoid B A) y ↔ _
  exact Quotient.eq

lemma quotProj_surj {R : Type u} [CommRing R] (B : RMod.{u} R) (A : Submod B)
    (y : (quotMod B A).Carrier) : ∃ x : B.Carrier, (quotProj B A).toFun x = y :=
  Quotient.inductionOn y (fun x => ⟨x, rfl⟩)

lemma quot_lift_RHom {R : Type u} [CommRing R] (B : RMod.{u} R) (A : Submod B)
    {N : RMod.{u} R} (g : RHom B N) (hg : ∀ x, A.mem x → g.toFun x = N.zero) :
    ∃ gbar : RHom (quotMod B A) N, ∀ x, gbar.toFun ((quotProj B A).toFun x) = g.toFun x := by
  let f : (quotMod B A).Carrier → N.Carrier := Quotient.lift g.toFun (fun x y hxy => by
    have h0 : g.toFun (B.add x (B.neg y)) = N.zero := hg _ hxy
    rw [g.map_add, RHom.map_neg g] at h0
    exact (mod_sub_self_eq_zero N (g.toFun x) (g.toFun y)).1 h0)
  refine ⟨{
    toFun := f
    map_add := fun x y => Quotient.inductionOn₂ x y (fun a b => g.map_add a b)
    map_smul := fun r x => Quotient.inductionOn x (fun a => g.map_smul r a)
  }, fun _ => rfl⟩

/-! ### Part 1: Directed colimits and IsFinitelyPresented <-> IsCompactMod -/

lemma dirLim_map {R : Type u} [CommRing R] {I : Type u} (D : DirSystem.{u} R I)
    {i j : I} (hij : D.le i j) (a : (D.obj i).Carrier) :
    dirLimIn D j ((D.map hij).toFun a) = dirLimIn D i a := by
  apply Quotient.sound
  refine ⟨j, D.le_refl j, hij, D.map_id j _⟩

lemma dirLim_zero_eq {R : Type u} [CommRing R] {I : Type u} (D : DirSystem.{u} R I) (i j : I) :
    dirLimIn D i ((D.obj i).zero) = dirLimIn D j ((D.obj j).zero) := by
  obtain ⟨k, hik, hjk⟩ := D.directed i j
  apply Quotient.sound
  refine ⟨k, hik, hjk, ?_⟩
  rw [RHom.map_zero (D.map hik), RHom.map_zero (D.map hjk)]

lemma dirSystem_finite_upper {R : Type u} [CommRing R] {I : Type u} (D : DirSystem.{u} R I) :
    ∀ {k : Nat} (idx : Fin k → I), ∃ c : I, ∀ i : Fin k, D.le (idx i) c
  | 0, _ => let ⟨c⟩ := D.nonempty; ⟨c, fun i => Fin.elim0 i⟩
  | _ + 1, idx => by
    obtain ⟨c₀, hc₀⟩ := dirSystem_finite_upper D (fun i => idx i.castSucc)
    obtain ⟨c, hc₀c, hlc⟩ := D.directed c₀ (idx ⟨_, Nat.lt_succ_self _⟩)
    refine ⟨c, Fin.lastCases hlc (fun i => D.le_trans (hc₀ i) hc₀c)⟩

lemma dirSystem_finite_upper_above {R : Type u} [CommRing R] {I : Type u} (D : DirSystem.{u} R I)
    (a : I) : ∀ {k : Nat} (idx : Fin k → I), (∀ i, D.le a (idx i)) →
      ∃ c : I, D.le a c ∧ ∀ i : Fin k, D.le (idx i) c
  | 0, _, _ => ⟨a, D.le_refl a, fun i => Fin.elim0 i⟩
  | _ + 1, idx, h => by
    obtain ⟨c₀, hac₀, hc₀⟩ := dirSystem_finite_upper_above D a (fun i => idx i.castSucc) (fun i => h i.castSucc)
    obtain ⟨c, hc₀c, hlc⟩ := D.directed c₀ (idx ⟨_, Nat.lt_succ_self _⟩)
    exact ⟨c, D.le_trans hac₀ hc₀c, Fin.lastCases hlc (fun i => D.le_trans (hc₀ i) hc₀c)⟩

lemma dirLim_hom_add {R : Type u} [CommRing R] {I : Type u} (D : DirSystem.{u} R I)
    {F : RMod.{u} R} (g : F.Carrier → Quotient (dirLimSetoid D))
    (hadd : ∀ x y, ∃ (i : I) (a b : (D.obj i).Carrier),
      dirLimIn D i a = g x ∧ dirLimIn D i b = g y ∧
      dirLimIn D i ((D.obj i).add a b) = g (F.add x y))
    {c : I} {u v : (D.obj c).Carrier} {x y : F.Carrier}
    (hu : dirLimIn D c u = g x) (hv : dirLimIn D c v = g y) :
    dirLimIn D c ((D.obj c).add u v) = g (F.add x y) := by
  obtain ⟨i, a, b, ha, hb, hab⟩ := hadd x y
  have h1 : dirLimIn D i a = dirLimIn D c u := ha.trans hu.symm
  have h2 : dirLimIn D i b = dirLimIn D c v := hb.trans hv.symm
  obtain ⟨k₁, hik₁, hck₁, eq₁⟩ := Quotient.exact h1
  obtain ⟨k₂, hik₂, hck₂, eq₂⟩ := Quotient.exact h2
  obtain ⟨k, hk₁k, hk₂k⟩ := D.directed k₁ k₂
  rw [← hab]
  apply Quotient.sound
  refine ⟨k, D.le_trans hck₁ hk₁k, D.le_trans hik₁ hk₁k, ?_⟩
  rw [(D.map _).map_add, (D.map _).map_add]
  have e1 : (D.map (D.le_trans hck₁ hk₁k)).toFun u = (D.map (D.le_trans hik₁ hk₁k)).toFun a := by
    rw [← D.map_comp hck₁ hk₁k, ← D.map_comp hik₁ hk₁k, eq₁]
  have e2 : (D.map (D.le_trans hck₁ hk₁k)).toFun v = (D.map (D.le_trans hik₁ hk₁k)).toFun b := by
    have hck : D.le c k := D.le_trans hck₁ hk₁k
    have hik : D.le i k := D.le_trans hik₁ hk₁k
    have hck' : (D.map hck).toFun v = (D.map hk₂k).toFun ((D.map hck₂).toFun v) := by
      rw [D.map_comp]
    have hik' : (D.map hik).toFun b = (D.map hk₂k).toFun ((D.map hik₂).toFun b) := by
      rw [D.map_comp]
    rw [hck', hik', eq₂]
  rw [e1, e2]

lemma dirLim_hom_smul {R : Type u} [CommRing R] {I : Type u} (D : DirSystem.{u} R I)
    {F : RMod.{u} R} (g : F.Carrier → Quotient (dirLimSetoid D))
    (hsmul : ∀ r x, ∃ (i : I) (a : (D.obj i).Carrier),
      dirLimIn D i a = g x ∧ dirLimIn D i ((D.obj i).smul r a) = g (F.smul r x))
    {c : I} (r : R) {u : (D.obj c).Carrier} {x : F.Carrier}
    (hu : dirLimIn D c u = g x) :
    dirLimIn D c ((D.obj c).smul r u) = g (F.smul r x) := by
  obtain ⟨i, a, ha, hsa⟩ := hsmul r x
  obtain ⟨k, hik, hck, eq⟩ := Quotient.exact (ha.trans hu.symm)
  rw [← hsa]
  apply Quotient.sound
  refine ⟨k, hck, hik, ?_⟩
  rw [(D.map hck).map_smul, (D.map hik).map_smul, eq]

lemma dirLim_hom_zero {R : Type u} [CommRing R] {I : Type u} (D : DirSystem.{u} R I)
    {F : RMod.{u} R} (g : F.Carrier → Quotient (dirLimSetoid D))
    (hsmul : ∀ r x, ∃ (i : I) (a : (D.obj i).Carrier),
      dirLimIn D i a = g x ∧ dirLimIn D i ((D.obj i).smul r a) = g (F.smul r x))
    (c : I) :
    dirLimIn D c ((D.obj c).zero) = g F.zero := by
  obtain ⟨i, a, _, hsa⟩ := hsmul 0 F.zero
  rw [mod_zero_smul (D.obj i) a, mod_zero_smul F F.zero] at hsa
  rw [← hsa]
  exact dirLim_zero_eq D c i

lemma dirLim_hom_modSum {R : Type u} [CommRing R] {I : Type u} (D : DirSystem.{u} R I)
    {F : RMod.{u} R} (g : F.Carrier → Quotient (dirLimSetoid D))
    (hadd : ∀ x y, ∃ (i : I) (a b : (D.obj i).Carrier),
      dirLimIn D i a = g x ∧ dirLimIn D i b = g y ∧
      dirLimIn D i ((D.obj i).add a b) = g (F.add x y))
    (hsmul : ∀ r x, ∃ (i : I) (a : (D.obj i).Carrier),
      dirLimIn D i a = g x ∧ dirLimIn D i ((D.obj i).smul r a) = g (F.smul r x))
    (c : I) :
    ∀ {k : Nat} (u : Fin k → (D.obj c).Carrier) (x : Fin k → F.Carrier),
      (∀ j, dirLimIn D c (u j) = g (x j)) →
      dirLimIn D c (modSum (D.obj c) u) = g (modSum F x)
  | 0, _, _, _ => dirLim_hom_zero D g hsmul c
  | _ + 1, u, x, h => by
    simp only [modSum]
    exact dirLim_hom_add D g hadd
      (dirLim_hom_modSum D g hadd hsmul c (fun j => u j.castSucc) (fun j => x j.castSucc) (fun j => h j.castSucc))
      (h _)

lemma fp_imp_compact {R : Type u} [CommRing R] {F : RMod.{u} R} (hfp : IsFinitelyPresented F) :
    IsCompactMod F := by
  obtain ⟨m, n, f, p, hp⟩ := hfp
  intro I D
  constructor
  · intro g hadd hsmul
    have hex : ∀ j : Fin n, ∃ (i : I) (u : (D.obj i).Carrier),
        dirLimIn D i u = g (p.toFun (stdBasis R n j)) := by
      intro j
      obtain ⟨i, u, hu, _⟩ := hsmul 1 (p.toFun (stdBasis R n j))
      exact ⟨i, u, hu⟩
    let idx : Fin n → I := fun j => Classical.choose (hex j)
    obtain ⟨c₀, hc₀⟩ := dirSystem_finite_upper D idx
    let v : Fin n → (D.obj c₀).Carrier := fun j =>
      (D.map (hc₀ j)).toFun (Classical.choose (Classical.choose_spec (hex j)))
    have hv : ∀ j : Fin n, dirLimIn D c₀ (v j) = g (p.toFun (stdBasis R n j)) := by
      intro j
      dsimp only [v]
      rw [dirLim_map]
      exact (Classical.choose_spec (Classical.choose_spec (hex j)))
    let h₀ : RHom (freeMod R n) (D.obj c₀) :=
      { toFun := fun w => modSum (D.obj c₀) (fun j => (D.obj c₀).smul (w j) (v j))
        map_add := fun w₁ w₂ => by
          change modSum (D.obj c₀) (fun j => (D.obj c₀).smul (w₁ j + w₂ j) (v j)) = _
          rw [modSum_add (D.obj c₀)]
          apply modSum_congr (D.obj c₀)
          intro j
          exact (D.obj c₀).add_smul (w₁ j) (w₂ j) (v j)
        map_smul := fun r w => by
          change modSum (D.obj c₀) (fun j => (D.obj c₀).smul (r * w j) (v j)) = _
          rw [modSum_smul (D.obj c₀) r]
          apply modSum_congr (D.obj c₀)
          intro j
          exact (D.obj c₀).mul_smul r (w j) (v j) }
    have hg_h₀ : ∀ w : Fin n → R, dirLimIn D c₀ (h₀.toFun w) = g (p.toFun w) := by
      intro w
      conv_rhs => rw [freeMod_eq_modSum_stdBasis n w, RHom.map_modSum p]
      apply dirLim_hom_modSum D g hadd hsmul c₀
      intro j
      rw [p.map_smul (w j) (stdBasis R n j)]
      exact dirLim_hom_smul D g hsmul (w j) (hv j)
    have hrel_lim : ∀ l : Fin m, ∃ (k : I) (hck : D.le c₀ k),
        (D.map hck).toFun (h₀.toFun (f.toFun (stdBasis R m l))) = (D.obj k).zero := by
      intro l
      have h0 : dirLimIn D c₀ (h₀.toFun (f.toFun (stdBasis R m l))) = dirLimIn D c₀ ((D.obj c₀).zero) := by
        rw [hg_h₀ (f.toFun (stdBasis R m l)), coker_map_zero hp, dirLim_hom_zero D g hsmul c₀]
      obtain ⟨k, hck₁, hck₂, eq⟩ := Quotient.exact h0
      rw [RHom.map_zero (D.map hck₂)] at eq
      exact ⟨k, hck₁, eq⟩
    let idx₁ : Fin m → I := fun l => Classical.choose (hrel_lim l)
    have hidx₁ : ∀ l : Fin m, D.le c₀ (idx₁ l) := fun l => Classical.choose (Classical.choose_spec (hrel_lim l))
    obtain ⟨c, hc₀c, hc⟩ := dirSystem_finite_upper_above D c₀ idx₁ hidx₁
    let h₁ : RHom (freeMod R n) (D.obj c) := RHom.comp (D.map hc₀c) h₀
    have h₁_rel_basis : ∀ l : Fin m, h₁.toFun (f.toFun (stdBasis R m l)) = (D.obj c).zero := by
      intro l
      dsimp only [h₁, RHom.comp]
      have hspec := Classical.choose_spec (Classical.choose_spec (hrel_lim l))
      rw [← D.map_comp (hidx₁ l) (hc l), hspec, RHom.map_zero (D.map (hc l))]
    have h₁_rel : ∀ z : Fin m → R, h₁.toFun (f.toFun z) = (D.obj c).zero := by
      intro z
      rw [freeMod_eq_modSum_stdBasis m z, RHom.map_modSum f, RHom.map_modSum h₁]
      trans modSum (D.obj c) (fun _ : Fin m => (D.obj c).zero)
      · apply modSum_congr (D.obj c)
        intro l
        rw [f.map_smul (z l) (stdBasis R m l), h₁.map_smul (z l), h₁_rel_basis l, mod_smul_zero]
      · exact modSum_zero (D.obj c)
    have h₁_ker : ∀ w : Fin n → R, p.toFun w = F.zero → h₁.toFun w = (D.obj c).zero := by
      intro w hw
      obtain ⟨z, rfl⟩ := (hp.2 w).1 hw
      exact h₁_rel z
    let s : F.Carrier → Fin n → R := fun y => Classical.choose (hp.1 y)
    have hs : ∀ y, p.toFun (s y) = y := fun y => Classical.choose_spec (hp.1 y)
    let h : RHom F (D.obj c) :=
      { toFun := fun y => h₁.toFun (s y)
        map_add := fun x y => by
          have hp0 : p.toFun ((freeMod R n).add (s (F.add x y))
              ((freeMod R n).neg ((freeMod R n).add (s x) (s y)))) = F.zero := by
            rw [p.map_add (s (F.add x y)) ((freeMod R n).neg ((freeMod R n).add (s x) (s y))),
              RHom.map_neg p ((freeMod R n).add (s x) (s y)), p.map_add (s x) (s y), hs, hs, hs, F.add_neg]
          have h0 := h₁_ker _ hp0
          rw [h₁.map_add (s (F.add x y)) ((freeMod R n).neg ((freeMod R n).add (s x) (s y))),
            RHom.map_neg h₁ ((freeMod R n).add (s x) (s y)), h₁.map_add (s x) (s y)] at h0
          exact (mod_sub_self_eq_zero (D.obj c) (h₁.toFun (s (F.add x y)))
            ((D.obj c).add (h₁.toFun (s x)) (h₁.toFun (s y)))).1 h0
        map_smul := fun r x => by
          have hp0 : p.toFun ((freeMod R n).add (s (F.smul r x))
              ((freeMod R n).neg ((freeMod R n).smul r (s x)))) = F.zero := by
            rw [p.map_add (s (F.smul r x)) ((freeMod R n).neg ((freeMod R n).smul r (s x))),
              RHom.map_neg p ((freeMod R n).smul r (s x)), p.map_smul r (s x), hs, hs, F.add_neg]
          have h0 := h₁_ker _ hp0
          rw [h₁.map_add (s (F.smul r x)) ((freeMod R n).neg ((freeMod R n).smul r (s x))),
            RHom.map_neg h₁ ((freeMod R n).smul r (s x)), h₁.map_smul r (s x)] at h0
          exact (mod_sub_self_eq_zero (D.obj c) (h₁.toFun (s (F.smul r x)))
            ((D.obj c).smul r (h₁.toFun (s x)))).1 h0 }
    refine ⟨c, h, fun y => ?_⟩
    obtain ⟨w, rfl⟩ := hp.1 y
    have hp0 : p.toFun ((freeMod R n).add (s (p.toFun w)) ((freeMod R n).neg w)) = F.zero := by
      rw [p.map_add (s (p.toFun w)) ((freeMod R n).neg w), RHom.map_neg p w, hs, F.add_neg]
    have h0 := h₁_ker _ hp0
    rw [h₁.map_add (s (p.toFun w)) ((freeMod R n).neg w), RHom.map_neg h₁ w] at h0
    have heq : h.toFun (p.toFun w) = h₁.toFun w :=
      (mod_sub_self_eq_zero (D.obj c) (h₁.toFun (s (p.toFun w))) (h₁.toFun w)).1 h0
    rw [heq]
    dsimp only [h₁, RHom.comp]
    rw [dirLim_map D hc₀c, hg_h₀]
  · intro a g₁ g₂ hlim
    have heq : ∀ j : Fin n, ∃ (k : I) (hak : D.le a k),
        (D.map hak).toFun (g₁.toFun (p.toFun (stdBasis R n j))) =
        (D.map hak).toFun (g₂.toFun (p.toFun (stdBasis R n j))) := by
      intro j
      obtain ⟨k, h1, h2, eq⟩ := Quotient.exact (hlim (p.toFun (stdBasis R n j)))
      exact ⟨k, h1, eq⟩
    let idx : Fin n → I := fun j => Classical.choose (heq j)
    have hidx : ∀ j : Fin n, D.le a (idx j) := fun j => Classical.choose (Classical.choose_spec (heq j))
    obtain ⟨k, hak, hk⟩ := dirSystem_finite_upper_above D a idx hidx
    refine ⟨k, hak, ?_⟩
    apply RHom_ext_on_coker hp (RHom.comp (D.map hak) g₁) (RHom.comp (D.map hak) g₂)
    intro j
    dsimp only [RHom.comp]
    have hspec := Classical.choose_spec (Classical.choose_spec (heq j))
    rw [← D.map_comp (hidx j) (hk j), hspec, D.map_comp]

noncomputable def freeAllMod (R : Type u) [CommRing R] (α : Type u) : RMod.{u} R where
  Carrier := α →₀ R
  add f g := f + g
  zero := 0
  neg f := -f
  smul r f := r • f
  add_assoc := _root_.add_assoc
  zero_add := _root_.zero_add
  add_zero := _root_.add_zero
  add_neg := _root_.add_neg_cancel
  add_comm := _root_.add_comm
  one_smul _ := by ext a; simp
  mul_smul _ _ _ := by ext a; simp [mul_assoc]
  smul_add _ _ _ := by ext a; simp [mul_add]
  add_smul _ _ _ := by ext a; simp [add_mul]

lemma modSum_freeAll_apply {R : Type u} [CommRing R] {α : Type u} :
    ∀ {k : Nat} (g : Fin k → (α →₀ R)) (x : α),
      (show α →₀ R from modSum (freeAllMod R α) (fun l => g l)) x = ∑ l : Fin k, (g l) x
  | 0, _, _ => by simp [modSum, freeAllMod]
  | _ + 1, g, x => by
    dsimp only [modSum]
    rw [Fin.sum_univ_castSucc]
    change (show α →₀ R from modSum (freeAllMod R α) (fun l => g l.castSucc)) x +
      (g ⟨_, Nat.lt_succ_self _⟩) x = _
    rw [modSum_freeAll_apply (fun l => g l.castSucc) x]
    rfl

def evalF {R : Type u} [CommRing R] (F : RMod.{u} R) (v : F.Carrier →₀ R) : F.Carrier :=
  @Finsupp.sum F.Carrier R F.Carrier _ (modAddCommGroup F).toAddCommMonoid v (fun x r => F.smul r x)

lemma evalF_zero {R : Type u} [CommRing R] (F : RMod.{u} R) :
    evalF F 0 = F.zero := by
  dsimp only [evalF]
  exact @Finsupp.sum_zero_index _ _ _ _ (modAddCommGroup F).toAddCommMonoid _

lemma evalF_single {R : Type u} [CommRing R] (F : RMod.{u} R) (x : F.Carrier) (r : R) :
    evalF F (Finsupp.single x r) = F.smul r x := by
  dsimp only [evalF]
  exact @Finsupp.sum_single_index _ _ _ _ (modAddCommGroup F).toAddCommMonoid x r _ (mod_zero_smul F x)

lemma evalF_add {R : Type u} [CommRing R] (F : RMod.{u} R) (u v : F.Carrier →₀ R) :
    evalF F (u + v) = F.add (evalF F u) (evalF F v) := by
  dsimp only [evalF]
  exact @Finsupp.sum_add_index' _ _ _ _ (modAddCommGroup F).toAddCommMonoid u v _
    (fun x => mod_zero_smul F x) (fun x r s => F.add_smul r s x)

lemma evalF_smul {R : Type u} [CommRing R] (F : RMod.{u} R) (c : R) (v : F.Carrier →₀ R) :
    evalF F (c • v) = F.smul c (evalF F v) := by
  induction v using Finsupp.induction with
  | zero =>
    rw [_root_.smul_zero, evalF_zero, mod_smul_zero]
  | single_add a b f _ _ ih =>
    rw [_root_.smul_add, evalF_add, evalF_add, ih, Finsupp.smul_single, evalF_single, evalF_single,
      F.smul_add, smul_eq_mul, F.mul_smul]

def evalFHom {R : Type u} [CommRing R] (F : RMod.{u} R) : RHom (freeAllMod R F.Carrier) F where
  toFun := evalF F
  map_add := evalF_add F
  map_smul := evalF_smul F

structure FPIdx (R : Type u) [CommRing R] (F : RMod.{u} R) where
  gens : Finset F.Carrier
  rels : Finset (F.Carrier →₀ R)
  supp_sub : ∀ r ∈ rels, r.support ⊆ gens
  eval_zero : ∀ r ∈ rels, evalF F r = F.zero

noncomputable def freeSubMod {R : Type u} [CommRing R] (α : Type u) [DecidableEq α] (S : Finset α) : RMod.{u} R where
  Carrier := { v : α →₀ R // v.support ⊆ S }
  add u v := ⟨u.1 + v.1, Finsupp.support_add.trans (Finset.union_subset u.2 v.2)⟩
  zero := ⟨0, by simp⟩
  neg u := ⟨-u.1, by rw [Finsupp.support_neg]; exact u.2⟩
  smul r u := ⟨r • u.1, Finsupp.support_smul.trans u.2⟩
  add_assoc _ _ _ := Subtype.ext (_root_.add_assoc _ _ _)
  zero_add _ := Subtype.ext (_root_.zero_add _)
  add_zero _ := Subtype.ext (_root_.add_zero _)
  add_neg _ := Subtype.ext (_root_.add_neg_cancel _)
  add_comm _ _ := Subtype.ext (_root_.add_comm _ _)
  one_smul _ := Subtype.ext (_root_.one_smul _ _)
  mul_smul r s u := Subtype.ext (by ext a; simp [mul_assoc])
  smul_add r u v := Subtype.ext (by ext a; simp [mul_add])
  add_smul r s u := Subtype.ext (by ext a; simp [add_mul])

inductive SpanRels {R : Type u} [CommRing R] {α : Type u} (rels : Finset (α →₀ R)) :
    (α →₀ R) → Prop
  | zero : SpanRels rels 0
  | of {r : α →₀ R} : r ∈ rels → SpanRels rels r
  | add {u v : α →₀ R} : SpanRels rels u → SpanRels rels v → SpanRels rels (u + v)
  | smul (c : R) {u : α →₀ R} : SpanRels rels u → SpanRels rels (c • u)

lemma spanRels_mono {R : Type u} [CommRing R] {α : Type u} {r₁ r₂ : Finset (α →₀ R)}
    (hr : r₁ ⊆ r₂) {u : α →₀ R} (hu : SpanRels r₁ u) : SpanRels r₂ u := by
  induction hu with
  | zero => exact SpanRels.zero
  | of h => exact SpanRels.of (hr h)
  | add _ _ ih1 ih2 => exact SpanRels.add ih1 ih2
  | smul c _ ih => exact SpanRels.smul c ih

lemma spanRels_eval_zero {R : Type u} [CommRing R] (F : RMod.{u} R) {rels : Finset (F.Carrier →₀ R)}
    (hrels : ∀ r ∈ rels, evalF F r = F.zero) {u : F.Carrier →₀ R} (hu : SpanRels rels u) :
    evalF F u = F.zero := by
  induction hu with
  | zero => exact evalF_zero F
  | of h => exact hrels _ h
  | add _ _ ih1 ih2 => rw [evalF_add, ih1, ih2, F.zero_add]
  | smul c _ ih => rw [evalF_smul, ih, mod_smul_zero]

lemma spanRels_fin_comb {R : Type u} [CommRing R] {α : Type u} (rels : Finset (α →₀ R))
    {m : Nat} (eT : rels ≃ Fin m) {u : α →₀ R} (hu : SpanRels rels u) :
    ∃ z : Fin m → R, u = modSum (freeAllMod R α) (fun l => (freeAllMod R α).smul (z l) (eT.symm l).1) := by
  induction hu with
  | zero =>
    refine ⟨fun _ => 0, ?_⟩
    rw [modSum_congr (freeAllMod R α) (fun l => mod_zero_smul (freeAllMod R α) (eT.symm l).1)]
    exact (modSum_zero (freeAllMod R α)).symm
  | @of r hr =>
    refine ⟨fun l => if l = eT ⟨r, hr⟩ then 1 else 0, ?_⟩
    symm
    trans modSum (freeAllMod R α) (fun l => if l = eT ⟨r, hr⟩ then r else (freeAllMod R α).zero)
    · apply modSum_congr (freeAllMod R α)
      intro l
      dsimp only
      split_ifs with hl
      · subst hl; erw [if_pos rfl]; simp [freeAllMod]
      · erw [if_neg hl]; exact mod_zero_smul (freeAllMod R α) (eT.symm l).1
    · exact modSum_single (freeAllMod R α) (eT ⟨r, hr⟩) r
  | @add u v _ _ ih1 ih2 =>
    obtain ⟨z₁, hz₁⟩ := ih1
    obtain ⟨z₂, hz₂⟩ := ih2
    refine ⟨fun l => z₁ l + z₂ l, ?_⟩
    change (freeAllMod R α).add u v = _
    rw [hz₁, hz₂, modSum_add]
    apply modSum_congr (freeAllMod R α)
    intro l
    exact ((freeAllMod R α).add_smul (z₁ l) (z₂ l) _).symm
  | @smul c u _ ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨fun l => c * z l, ?_⟩
    change (freeAllMod R α).smul c u = _
    rw [hz, modSum_smul]
    apply modSum_congr (freeAllMod R α)
    intro l
    exact ((freeAllMod R α).mul_smul c (z l) _).symm

def relSubmod {R : Type u} [CommRing R] (F : RMod.{u} R) [DecidableEq F.Carrier] (i : FPIdx R F) :
    Submod (freeSubMod (R := R) F.Carrier i.gens) where
  mem u := SpanRels i.rels u.1
  zero_mem := SpanRels.zero
  add_mem := fun {u v} hu hv => SpanRels.add hu hv
  neg_mem := fun {u} hu => by
    have hneg : (-1 : R) • u.1 = -u.1 := by ext a; simp
    change SpanRels i.rels (-u.1)
    rw [← hneg]
    exact SpanRels.smul (-1) hu
  smul_mem := fun r {u} hu => SpanRels.smul r hu

lemma modSum_freeSub_apply {R : Type u} [CommRing R] {α : Type u} [DecidableEq α] (S : Finset α) :
    ∀ {k : Nat} (f : Fin k → (freeSubMod (R := R) α S).Carrier) (x : α),
      (modSum (freeSubMod (R := R) α S) f).1 x = ∑ j : Fin k, (f j).1 x
  | 0, _, _ => by simp [modSum, freeSubMod]
  | _ + 1, f, x => by
    rw [modSum, Fin.sum_univ_castSucc]
    change (modSum (freeSubMod (R := R) α S) (fun j => f j.castSucc)).1 x + (f ⟨_, Nat.lt_succ_self _⟩).1 x = _
    rw [modSum_freeSub_apply S (fun j => f j.castSucc) x]
    rfl

lemma compact_imp_fp {R : Type u} [CommRing R] {F : RMod.{u} R} (hcomp : IsCompactMod F) :
    IsFinitelyPresented F := by
  classical
  let D : DirSystem.{u} R (FPIdx R F) :=
    { le := fun i j => i.gens ⊆ j.gens ∧ i.rels ⊆ j.rels
      nonempty := ⟨⟨∅, ∅, by simp, by simp⟩⟩
      le_refl := fun _ => ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩
      le_trans := fun hij hjk => ⟨hij.1.trans hjk.1, hij.2.trans hjk.2⟩
      directed := fun i j =>
        ⟨⟨i.gens ∪ j.gens, i.rels ∪ j.rels,
          fun r hr => by
            rcases Finset.mem_union.1 hr with hr | hr
            · exact (i.supp_sub r hr).trans Finset.subset_union_left
            · exact (j.supp_sub r hr).trans Finset.subset_union_right,
          fun r hr => by
            rcases Finset.mem_union.1 hr with hr | hr
            · exact i.eval_zero r hr
            · exact j.eval_zero r hr⟩,
         ⟨Finset.subset_union_left, Finset.subset_union_left⟩,
         ⟨Finset.subset_union_right, Finset.subset_union_right⟩⟩
      obj := fun i => quotMod (freeSubMod F.Carrier i.gens) (relSubmod F i)
      map := fun {i j} hij =>
        { toFun := Quotient.lift (fun u => Quotient.mk _ ⟨u.1, u.2.trans hij.1⟩) (by
            intro u v huv
            apply Quotient.sound
            exact spanRels_mono hij.2 huv)
          map_add := fun x y => Quotient.inductionOn₂ x y (fun _ _ => rfl)
          map_smul := fun _ x => Quotient.inductionOn x (fun _ => rfl) }
      map_id := fun _ x => Quotient.inductionOn x (fun _ => rfl)
      map_comp := fun _ _ x => Quotient.inductionOn x (fun _ => rfl) }
  let π : ∀ i : FPIdx R F, RHom (D.obj i) F := fun i =>
    { toFun := Quotient.lift (fun u => evalF F u.1) (by
        intro u v huv
        have h0 : evalF F (u.1 + (-v.1)) = F.zero := spanRels_eval_zero F i.eval_zero huv
        have hneg : (-1 : R) • v.1 = -v.1 := by ext a; simp
        rw [evalF_add, ← hneg, evalF_smul, mod_neg_eq_neg_one_smul] at h0
        exact (mod_sub_self_eq_zero F (evalF F u.1) (evalF F v.1)).1 h0)
      map_add := fun x y => Quotient.inductionOn₂ x y (fun a b => evalF_add F a.1 b.1)
      map_smul := fun r x => Quotient.inductionOn x (fun a => evalF_smul F r a.1) }
  let Φ : Quotient (dirLimSetoid D) → F.Carrier :=
    Quotient.lift (fun p => (π p.1).toFun p.2) (by
      intro p q ⟨k, hpk, hqk, eq⟩
      have hcompat : ∀ (i j : FPIdx R F) (hij : D.le i j) (u : (D.obj i).Carrier),
          (π j).toFun ((D.map hij).toFun u) = (π i).toFun u :=
        fun _ _ _ u => Quotient.inductionOn u (fun _ => rfl)
      rw [← hcompat p.1 k hpk p.2, ← hcompat q.1 k hqk q.2, eq])
  let singIdx : F.Carrier → FPIdx R F := fun x => ⟨{x}, ∅, by simp, by simp⟩
  let singElem : ∀ x : F.Carrier, (D.obj (singIdx x)).Carrier := fun x =>
    Quotient.mk _ ⟨Finsupp.single x 1, Finsupp.support_single_subset⟩
  let g : F.Carrier → Quotient (dirLimSetoid D) := fun x => dirLimIn D (singIdx x) (singElem x)
  have hΦ_g : ∀ x : F.Carrier, Φ (g x) = x := by
    intro x
    change evalF F (Finsupp.single x 1) = x
    rw [evalF_single, F.one_smul]
  have hlim_eq : ∀ (i : FPIdx R F) (u : (D.obj i).Carrier),
      dirLimIn D i u = g ((π i).toFun u) := by
    intro i u
    refine Quotient.inductionOn u (fun ⟨v, hv⟩ => ?_)
    let x : F.Carrier := evalF F v
    let r : F.Carrier →₀ R := v - Finsupp.single x 1
    have hr_supp : r.support ⊆ i.gens ∪ {x} := by
      dsimp only [r]
      rw [sub_eq_add_neg]
      exact Finsupp.support_add.trans (Finset.union_subset
        (hv.trans Finset.subset_union_left)
        (by rw [Finsupp.support_neg]; exact Finsupp.support_single_subset.trans Finset.subset_union_right))
    have hr_eval : evalF F r = F.zero := by
      dsimp only [r]
      have hneg : (-1 : R) • (Finsupp.single x (1 : R)) = -(Finsupp.single x (1 : R)) := by ext a; simp
      rw [sub_eq_add_neg, evalF_add, ← hneg, evalF_smul,
        evalF_single, F.one_smul, mod_neg_eq_neg_one_smul]
      exact F.add_neg x
    let k : FPIdx R F :=
      ⟨i.gens ∪ {x}, insert r i.rels,
       fun t ht => by
         rcases Finset.mem_insert.1 ht with rfl | ht
         · exact hr_supp
         · exact (i.supp_sub t ht).trans Finset.subset_union_left,
       fun t ht => by
         rcases Finset.mem_insert.1 ht with rfl | ht
         · exact hr_eval
         · exact i.eval_zero t ht⟩
    have hik : D.le i k := ⟨Finset.subset_union_left, Finset.subset_insert r i.rels⟩
    have hsk : D.le (singIdx x) k := ⟨Finset.subset_union_right, Finset.empty_subset _⟩
    apply Quotient.sound
    refine ⟨k, hik, hsk, ?_⟩
    apply Quotient.sound
    change SpanRels k.rels (v + -(Finsupp.single x 1))
    rw [← sub_eq_add_neg]
    exact SpanRels.of (Finset.mem_insert_self r i.rels)
  have hg_add : ∀ x y, ∃ (i : FPIdx R F) (a b : (D.obj i).Carrier),
      dirLimIn D i a = g x ∧ dirLimIn D i b = g y ∧
      dirLimIn D i ((D.obj i).add a b) = g (F.add x y) := by
    intro x y
    let i : FPIdx R F := ⟨{x, y}, ∅, by simp, by simp⟩
    let a : (D.obj i).Carrier := Quotient.mk _ ⟨Finsupp.single x 1,
      Finsupp.support_single_subset.trans (by simp [i])⟩
    let b : (D.obj i).Carrier := Quotient.mk _ ⟨Finsupp.single y 1,
      Finsupp.support_single_subset.trans (by simp [i])⟩
    refine ⟨i, a, b, ?_, ?_, ?_⟩
    · rw [hlim_eq i a]; congr 1; change evalF F (Finsupp.single x 1) = x; rw [evalF_single, F.one_smul]
    · rw [hlim_eq i b]; congr 1; change evalF F (Finsupp.single y 1) = y; rw [evalF_single, F.one_smul]
    · rw [hlim_eq i ((D.obj i).add a b)]; congr 1
      change (π i).toFun ((D.obj i).add a b) = F.add x y
      rw [(π i).map_add]
      change F.add (evalF F (Finsupp.single x 1)) (evalF F (Finsupp.single y 1)) = F.add x y
      rw [evalF_single, evalF_single, F.one_smul, F.one_smul]
  have hg_smul : ∀ r x, ∃ (i : FPIdx R F) (a : (D.obj i).Carrier),
      dirLimIn D i a = g x ∧ dirLimIn D i ((D.obj i).smul r a) = g (F.smul r x) := by
    intro r x
    let i := singIdx x
    let a := singElem x
    refine ⟨i, a, rfl, ?_⟩
    rw [hlim_eq i ((D.obj i).smul r a)]; congr 1
    rw [(π i).map_smul]
    change F.smul r (evalF F (Finsupp.single x 1)) = F.smul r x
    rw [evalF_single, F.one_smul]
  obtain ⟨i, h, hh⟩ := (hcomp (FPIdx R F) D).1 g hg_add hg_smul
  have hsect : ∀ x : F.Carrier, (π i).toFun (h.toFun x) = x := by
    intro x
    calc
      (π i).toFun (h.toFun x) = Φ (dirLimIn D i (h.toFun x)) := rfl
      _ = Φ (g x) := by rw [hh x]
      _ = x := hΦ_g x
  let n : Nat := i.gens.card
  let eS : i.gens ≃ Fin n := i.gens.equivFin
  let m0 : Nat := i.rels.card
  let eT : i.rels ≃ Fin m0 := i.rels.equivFin
  let q₀ : RHom (freeMod R n) (freeSubMod F.Carrier i.gens) :=
    { toFun := fun v => modSum (freeSubMod F.Carrier i.gens) (fun j =>
        (freeSubMod F.Carrier i.gens).smul (v j)
          ⟨Finsupp.single (eS.symm j).1 1, Finsupp.support_single_subset.trans (by simp)⟩)
      map_add := fun v₁ v₂ => by
        change modSum (freeSubMod F.Carrier i.gens) (fun j =>
          (freeSubMod F.Carrier i.gens).smul (v₁ j + v₂ j)
            ⟨Finsupp.single (eS.symm j).1 1, Finsupp.support_single_subset.trans (by simp)⟩) = _
        rw [modSum_add (freeSubMod F.Carrier i.gens)]
        apply modSum_congr (freeSubMod F.Carrier i.gens)
        intro j
        exact (freeSubMod F.Carrier i.gens).add_smul (v₁ j) (v₂ j) _
      map_smul := fun r v => by
        change modSum (freeSubMod F.Carrier i.gens) (fun j =>
          (freeSubMod F.Carrier i.gens).smul (r * v j)
            ⟨Finsupp.single (eS.symm j).1 1, Finsupp.support_single_subset.trans (by simp)⟩) = _
        rw [modSum_smul (freeSubMod F.Carrier i.gens) r]
        apply modSum_congr (freeSubMod F.Carrier i.gens)
        intro j
        exact (freeSubMod F.Carrier i.gens).mul_smul r (v j) _ }
  let inv_q₀ : (freeSubMod F.Carrier i.gens).Carrier → (Fin n → R) :=
    fun u j => u.1 (eS.symm j).1
  have hinv_left : ∀ v : Fin n → R, inv_q₀ (q₀.toFun v) = v := by
    intro v
    funext j
    dsimp only [inv_q₀, q₀]
    rw [modSum_freeSub_apply]
    have hterm : ∀ l : Fin n,
        ((freeSubMod F.Carrier i.gens).smul (v l)
          ⟨Finsupp.single (eS.symm l).1 1, Finsupp.support_single_subset.trans (by simp)⟩).1
          (eS.symm j).1 = if l = j then v j else 0 := by
      intro l
      change (v l • Finsupp.single (eS.symm l).1 (1 : R)) (eS.symm j).1 = _
      rw [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
      split_ifs with h1 h2 h2
      · subst h2; exact mul_one _
      · exfalso; apply h2; exact eS.symm.injective (Subtype.ext h1)
      · exfalso; apply h1; rw [h2]
      · exact mul_zero _
    simp_rw [hterm]
    simp
  have hinv_right : ∀ u : (freeSubMod F.Carrier i.gens).Carrier, q₀.toFun (inv_q₀ u) = u := by
    intro u
    apply Subtype.ext
    apply Finsupp.ext
    intro x
    dsimp only [q₀, inv_q₀]
    rw [modSum_freeSub_apply]
    by_cases hx : x ∈ i.gens
    · have hterm : ∀ l : Fin n,
          ((freeSubMod F.Carrier i.gens).smul (u.1 (eS.symm l).1)
            ⟨Finsupp.single (eS.symm l).1 1, Finsupp.support_single_subset.trans (by simp)⟩).1 x =
            if l = eS ⟨x, hx⟩ then u.1 x else 0 := by
        intro l
        change (u.1 (eS.symm l).1 • Finsupp.single (eS.symm l).1 (1 : R)) x = _
        rw [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
        split_ifs with h1 h2 h2
        · subst h2; simp
        · exfalso; apply h2
          have hsub : eS.symm l = ⟨x, hx⟩ := Subtype.ext h1
          rw [← hsub, eS.apply_symm_apply]
        · exfalso; apply h1
          rw [h2, eS.symm_apply_apply]
        · exact mul_zero _
      simp_rw [hterm]
      simp
    · have hterm : ∀ l : Fin n,
          ((freeSubMod F.Carrier i.gens).smul (u.1 (eS.symm l).1)
            ⟨Finsupp.single (eS.symm l).1 1, Finsupp.support_single_subset.trans (by simp)⟩).1 x = 0 := by
        intro l
        change (u.1 (eS.symm l).1 • Finsupp.single (eS.symm l).1 (1 : R)) x = 0
        rw [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
        have hne : (eS.symm l).1 ≠ x := fun heq => hx (heq ▸ (eS.symm l).2)
        rw [if_neg hne, mul_zero]
      simp_rw [hterm]
      rw [Finset.sum_const_zero]
      symm
      exact Finsupp.notMem_support_iff.1 (fun hmem => hx (u.2 hmem))
  have hinv_add : ∀ u₁ u₂, inv_q₀ ((freeSubMod F.Carrier i.gens).add u₁ u₂) =
      (freeMod R n).add (inv_q₀ u₁) (inv_q₀ u₂) := fun _ _ => rfl
  have hinv_smul : ∀ r u, inv_q₀ ((freeSubMod F.Carrier i.gens).smul r u) =
      (freeMod R n).smul r (inv_q₀ u) := fun _ _ => rfl
  let q : RHom (freeMod R n) (D.obj i) := RHom.comp (quotProj (freeSubMod F.Carrier i.gens) (relSubmod F i)) q₀
  have hq_surj : ∀ y : (D.obj i).Carrier, ∃ v : Fin n → R, q.toFun v = y := by
    intro y
    obtain ⟨u, rfl⟩ := quotProj_surj _ _ y
    exact ⟨inv_q₀ u, congrArg (quotProj _ _).toFun (hinv_right u)⟩
  let relLift : RHom (freeMod R m0) (freeSubMod F.Carrier i.gens) :=
    { toFun := fun z => modSum (freeSubMod F.Carrier i.gens) (fun l =>
        (freeSubMod F.Carrier i.gens).smul (z l) ⟨(eT.symm l).1, i.supp_sub _ (eT.symm l).2⟩)
      map_add := fun z₁ z₂ => by
        change modSum (freeSubMod F.Carrier i.gens) (fun l =>
          (freeSubMod F.Carrier i.gens).smul (z₁ l + z₂ l) ⟨(eT.symm l).1, i.supp_sub _ (eT.symm l).2⟩) = _
        rw [modSum_add (freeSubMod F.Carrier i.gens)]
        apply modSum_congr (freeSubMod F.Carrier i.gens)
        intro l
        exact (freeSubMod F.Carrier i.gens).add_smul (z₁ l) (z₂ l) _
      map_smul := fun r z => by
        change modSum (freeSubMod F.Carrier i.gens) (fun l =>
          (freeSubMod F.Carrier i.gens).smul (r * z l) ⟨(eT.symm l).1, i.supp_sub _ (eT.symm l).2⟩) = _
        rw [modSum_smul (freeSubMod F.Carrier i.gens) r]
        apply modSum_congr (freeSubMod F.Carrier i.gens)
        intro l
        exact (freeSubMod F.Carrier i.gens).mul_smul r (z l) _ }
  let f₀ : RHom (freeMod R m0) (freeMod R n) :=
    { toFun := fun z => inv_q₀ (relLift.toFun z)
      map_add := fun z₁ z₂ => by rw [relLift.map_add, hinv_add]
      map_smul := fun r z => by rw [relLift.map_smul, hinv_smul] }
  have hq_ker : ∀ v : Fin n → R, q.toFun v = (D.obj i).zero ↔ ∃ z : Fin m0 → R, f₀.toFun z = v := by
    intro v
    constructor
    · intro hv
      dsimp only [q, RHom.comp] at hv ⊢
      rw [quotProj_eq_zero_iff] at hv
      obtain ⟨z, hz⟩ := spanRels_fin_comb i.rels eT hv
      refine ⟨z, ?_⟩
      have hrel : relLift.toFun z = q₀.toFun v := by
        apply Subtype.ext
        have h_lhs : (relLift.toFun z).1 =
            modSum (freeAllMod R F.Carrier) (fun l => (freeAllMod R F.Carrier).smul (z l) (eT.symm l).1) := by
          apply Finsupp.ext
          intro x
          dsimp only [relLift]
          rw [modSum_freeSub_apply]
          change _ = (show F.Carrier →₀ R from modSum (freeAllMod R F.Carrier)
            (fun l => (freeAllMod R F.Carrier).smul (z l) (eT.symm l).1)) x
          rw [modSum_freeAll_apply (fun l => (freeAllMod R F.Carrier).smul (z l) (eT.symm l).1) x]
          rfl
        exact h_lhs.trans hz.symm
      dsimp only [f₀]
      rw [hrel, hinv_left]
    · rintro ⟨z, rfl⟩
      dsimp only [q, RHom.comp, f₀]
      rw [hinv_right, quotProj_eq_zero_iff]
      change SpanRels i.rels (relLift.toFun z).1
      have hspan : ∀ {k : Nat} (g : Fin k → (freeSubMod F.Carrier i.gens).Carrier),
          (∀ l, SpanRels i.rels (g l).1) → SpanRels i.rels (modSum (freeSubMod F.Carrier i.gens) g).1 := by
        intro k g hg
        induction k with
        | zero => exact SpanRels.zero
        | succ _ ih => exact SpanRels.add (ih (fun l => g l.castSucc) (fun l => hg l.castSucc)) (hg _)
      apply hspan
      intro l
      exact SpanRels.smul (z l) (SpanRels.of (eT.symm l).2)
  let p : RHom (freeMod R n) F := RHom.comp (π i) q
  have hw_ex : ∀ j : Fin n, ∃ w : Fin n → R,
      q.toFun w = (D.obj i).add (q.toFun (stdBasis R n j))
        ((D.obj i).neg (h.toFun (p.toFun (stdBasis R n j)))) :=
    fun j => hq_surj _
  let ws : Fin n → Fin n → R := fun j => Classical.choose (hw_ex j)
  have hws : ∀ j : Fin n, q.toFun (ws j) = (D.obj i).add (q.toFun (stdBasis R n j))
      ((D.obj i).neg (h.toFun (p.toFun (stdBasis R n j)))) :=
    fun j => Classical.choose_spec (hw_ex j)
  let f : RHom (freeMod R (m0 + n)) (freeMod R n) :=
    { toFun := fun z => (freeMod R n).add
        (f₀.toFun (fun l => z (Fin.castAdd n l)))
        (modSum (freeMod R n) (fun j => (freeMod R n).smul (z (Fin.natAdd m0 j)) (ws j)))
      map_add := fun z₁ z₂ => by
        change (freeMod R n).add
          (f₀.toFun (fun l => (freeMod R (m0 + n)).add z₁ z₂ (Fin.castAdd n l)))
          (modSum (freeMod R n) (fun j => (freeMod R n).smul
            (z₁ (Fin.natAdd m0 j) + z₂ (Fin.natAdd m0 j)) (ws j))) = _
        have h1 : (fun l => (freeMod R (m0 + n)).add z₁ z₂ (Fin.castAdd n l)) =
            (freeMod R m0).add (fun l => z₁ (Fin.castAdd n l)) (fun l => z₂ (Fin.castAdd n l)) := rfl
        rw [h1, f₀.map_add (fun l => z₁ (Fin.castAdd n l)) (fun l => z₂ (Fin.castAdd n l))]
        have h2 : modSum (freeMod R n) (fun j => (freeMod R n).smul
            (z₁ (Fin.natAdd m0 j) + z₂ (Fin.natAdd m0 j)) (ws j)) =
            (freeMod R n).add
              (modSum (freeMod R n) (fun j => (freeMod R n).smul (z₁ (Fin.natAdd m0 j)) (ws j)))
              (modSum (freeMod R n) (fun j => (freeMod R n).smul (z₂ (Fin.natAdd m0 j)) (ws j))) := by
          rw [modSum_add]
          apply modSum_congr (freeMod R n)
          intro j
          exact (freeMod R n).add_smul (z₁ (Fin.natAdd m0 j)) (z₂ (Fin.natAdd m0 j)) (ws j)
        rw [h2]
        funext j
        change (f₀.toFun (fun l => z₁ (Fin.castAdd n l)) j + f₀.toFun (fun l => z₂ (Fin.castAdd n l)) j) +
            ((modSum (freeMod R n) fun j => (freeMod R n).smul (z₁ (Fin.natAdd m0 j)) (ws j)) j +
             (modSum (freeMod R n) fun j => (freeMod R n).smul (z₂ (Fin.natAdd m0 j)) (ws j)) j) =
          (f₀.toFun (fun l => z₁ (Fin.castAdd n l)) j +
            (modSum (freeMod R n) fun j => (freeMod R n).smul (z₁ (Fin.natAdd m0 j)) (ws j)) j) +
          (f₀.toFun (fun l => z₂ (Fin.castAdd n l)) j +
            (modSum (freeMod R n) fun j => (freeMod R n).smul (z₂ (Fin.natAdd m0 j)) (ws j)) j)
        simp only [_root_.add_assoc]
        rw [_root_.add_left_comm (f₀.toFun (fun l => z₂ (Fin.castAdd n l)) j)]
      map_smul := fun r z => by
        change (freeMod R n).add
          (f₀.toFun (fun l => (freeMod R (m0 + n)).smul r z (Fin.castAdd n l)))
          (modSum (freeMod R n) (fun j => (freeMod R n).smul (r * z (Fin.natAdd m0 j)) (ws j))) = _
        have h1 : (fun l => (freeMod R (m0 + n)).smul r z (Fin.castAdd n l)) =
            (freeMod R m0).smul r (fun l => z (Fin.castAdd n l)) := rfl
        rw [h1, f₀.map_smul r (fun l => z (Fin.castAdd n l)), (freeMod R n).smul_add, modSum_smul]
        congr 1
        apply modSum_congr (freeMod R n)
        intro j
        exact (freeMod R n).mul_smul r (z (Fin.natAdd m0 j)) (ws j) }
  refine ⟨m0 + n, n, f, p, ?_, ?_⟩
  · intro y
    obtain ⟨v, hv⟩ := hq_surj (h.toFun y)
    refine ⟨v, ?_⟩
    dsimp only [p, RHom.comp]
    rw [hv, hsect y]
  · intro v
    constructor
    · intro hpv
      have hqv : q.toFun v = modSum (D.obj i) (fun j => (D.obj i).smul (v j) (q.toFun (stdBasis R n j))) := by
        conv_lhs => rw [freeMod_eq_modSum_stdBasis n v, RHom.map_modSum q]
        apply modSum_congr (D.obj i)
        intro j
        exact q.map_smul (v j) (stdBasis R n j)
      have hhpv : h.toFun (p.toFun v) =
          modSum (D.obj i) (fun j => (D.obj i).smul (v j) (h.toFun (p.toFun (stdBasis R n j)))) := by
        conv_lhs => rw [freeMod_eq_modSum_stdBasis n v, RHom.map_modSum p, RHom.map_modSum h]
        apply modSum_congr (D.obj i)
        intro j
        rw [p.map_smul (v j) (stdBasis R n j), h.map_smul (v j)]
      have hsub : q.toFun ((freeMod R n).add v
          ((freeMod R n).neg (modSum (freeMod R n) (fun j => (freeMod R n).smul (v j) (ws j))))) =
          (D.obj i).zero := by
        rw [q.map_add v ((freeMod R n).neg _), RHom.map_neg q _, RHom.map_modSum q]
        have hsum_ws : modSum (D.obj i) (fun j => q.toFun ((freeMod R n).smul (v j) (ws j))) = q.toFun v := by
          trans modSum (D.obj i) (fun j => (D.obj i).add
            ((D.obj i).smul (v j) (q.toFun (stdBasis R n j)))
            ((D.obj i).neg ((D.obj i).smul (v j) (h.toFun (p.toFun (stdBasis R n j))))))
          · apply modSum_congr (D.obj i)
            intro j
            rw [q.map_smul (v j) (ws j), hws j, (D.obj i).smul_add, mod_smul_neg]
          · rw [← modSum_add (D.obj i), ← modSum_neg (D.obj i), ← hqv, ← hhpv, hpv, RHom.map_zero h,
              mod_neg_zero, (D.obj i).add_zero]
        rw [hsum_ws, (D.obj i).add_neg]
      obtain ⟨z₀, hz₀⟩ := (hq_ker _).1 hsub
      refine ⟨Fin.append z₀ v, ?_⟩
      dsimp only [f]
      have hleft : (fun l => Fin.append z₀ v (Fin.castAdd n l)) = z₀ :=
        funext (Fin.append_left z₀ v)
      have hright : (modSum (freeMod R n) fun j => (freeMod R n).smul (Fin.append z₀ v (Fin.natAdd m0 j)) (ws j)) =
          modSum (freeMod R n) fun j => (freeMod R n).smul (v j) (ws j) := by
        apply modSum_congr (freeMod R n)
        intro j
        rw [Fin.append_right]
      rw [hleft, hz₀, hright]
      funext j
      simp [freeMod]
    · rintro ⟨z, rfl⟩
      dsimp only [p, RHom.comp, f]
      rw [q.map_add (f₀.toFun (fun l => z (Fin.castAdd n l)))
        (modSum (freeMod R n) (fun j => (freeMod R n).smul (z (Fin.natAdd m0 j)) (ws j))), (π i).map_add]
      have hq0 : q.toFun (f₀.toFun (fun l => z (Fin.castAdd n l))) = (D.obj i).zero :=
        (hq_ker _).2 ⟨_, rfl⟩
      rw [hq0, RHom.map_zero (π i), F.zero_add, RHom.map_modSum q, RHom.map_modSum (π i)]
      trans modSum F (fun _ : Fin n => F.zero)
      · apply modSum_congr F
        intro j
        rw [q.map_smul (z (Fin.natAdd m0 j)) (ws j), (π i).map_smul (z (Fin.natAdd m0 j)), hws j,
          (π i).map_add, RHom.map_neg (π i), hsect]
        change F.smul (z (Fin.natAdd m0 j))
          (F.add (p.toFun (stdBasis R n j)) (F.neg (p.toFun (stdBasis R n j)))) = F.zero
        rw [F.add_neg, mod_smul_zero]
      · exact modSum_zero F

/-! ### Part 2: Epimorphism lifting -/

lemma epi_lifting {R : Type u} [CommRing R] (F N : RMod.{u} R) (φ : RHom N F)
    (hfp : IsFinitelyPresented F) (hsurj : ∀ y : F.Carrier, ∃ x : N.Carrier, φ.toFun x = y) :
    ∃ S : Submod N, IsFGSubmod S ∧ ∀ y : F.Carrier, ∃ x : N.Carrier, S.mem x ∧ φ.toFun x = y := by
  obtain ⟨m, n, f, p, hp⟩ := hfp
  let gens : Fin n → N.Carrier := fun i => Classical.choose (hsurj (p.toFun (stdBasis R n i)))
  have hgens : ∀ i : Fin n, φ.toFun (gens i) = p.toFun (stdBasis R n i) :=
    fun i => Classical.choose_spec (hsurj (p.toFun (stdBasis R n i)))
  let S : Submod N :=
    { mem := fun x => ∃ c : Fin n → R, x = modSum N (fun i => N.smul (c i) (gens i))
      zero_mem := ⟨fun _ => 0, by
        rw [modSum_congr N (fun i => mod_zero_smul N (gens i)), modSum_zero]⟩
      add_mem := fun ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ => ⟨fun i => c₁ i + c₂ i, by
        rw [hc₁, hc₂, modSum_add]
        apply modSum_congr N
        intro i
        exact (N.add_smul (c₁ i) (c₂ i) (gens i)).symm⟩
      neg_mem := fun ⟨c, hc⟩ => ⟨fun i => -c i, by
        rw [hc, modSum_neg]
        apply modSum_congr N
        intro i
        exact (mod_neg_smul N (c i) (gens i)).symm⟩
      smul_mem := fun r _ ⟨c, hc⟩ => ⟨fun i => r * c i, by
        rw [hc, modSum_smul]
        apply modSum_congr N
        intro i
        exact (N.mul_smul r (c i) (gens i)).symm⟩ }
  refine ⟨S, ⟨n, gens, fun i => ⟨fun j => if j = i then 1 else 0, by
    symm
    trans modSum N (fun j => if j = i then gens i else N.zero)
    · apply modSum_congr N
      intro j
      dsimp only
      split_ifs with hj
      · subst hj; exact N.one_smul (gens j)
      · exact mod_zero_smul N (gens j)
    · exact modSum_single N i (gens i)⟩, fun _ hx => hx⟩, ?_⟩
  intro y
  obtain ⟨c, rfl⟩ := coker_gen hp y
  refine ⟨modSum N (fun i => N.smul (c i) (gens i)), ⟨c, rfl⟩, ?_⟩
  rw [RHom.map_modSum φ]
  apply modSum_congr F
  intro i
  rw [φ.map_smul, hgens i]

/-! ### Part 3: Cohn's purity theorem & pure-split criterion -/

lemma cohn_purity {R : Type u} [CommRing R] (B : RMod.{u} R) (A : Submod B) :
    (IsPureSubmodule B A ↔
      ∀ (F : RMod.{u} R), IsFinitelyPresented F →
        ∀ g : RHom F (quotMod B A),
          ∃ h : RHom F B, ∀ x, (quotProj B A).toFun (h.toFun x) = g.toFun x) ∧
    (IsPureSubmodule B A → IsFinitelyPresented (quotMod B A) →
      ∃ s : RHom (quotMod B A) B, ∀ y, (quotProj B A).toFun (s.toFun y) = y) := by
  have hpure : IsPureSubmodule B A ↔
      ∀ (F : RMod.{u} R), IsFinitelyPresented F →
        ∀ g : RHom F (quotMod B A),
          ∃ h : RHom F B, ∀ x, (quotProj B A).toFun (h.toFun x) = g.toFun x := by
    constructor
    · intro hpure F ⟨m, n, f, p, hp⟩ g
      let b : Fin n → B.Carrier := fun j => Classical.choose (quotProj_surj B A (g.toFun (p.toFun (stdBasis R n j))))
      have hb : ∀ j : Fin n, (quotProj B A).toFun (b j) = g.toFun (p.toFun (stdBasis R n j)) :=
        fun j => Classical.choose_spec (quotProj_surj B A (g.toFun (p.toFun (stdBasis R n j))))
      let mat : Fin m → Fin n → R := fun i j => f.toFun (stdBasis R m i) j
      let a : Fin m → B.Carrier := fun i => modSum B (fun j => B.smul (mat i j) (b j))
      have ha : ∀ i : Fin m, A.mem (a i) := by
        intro i
        rw [← quotProj_eq_zero_iff B A]
        dsimp only [a]
        rw [RHom.map_modSum (quotProj B A)]
        calc
          modSum (quotMod B A) (fun j => (quotProj B A).toFun (B.smul (mat i j) (b j)))
            = modSum (quotMod B A) (fun j => (quotMod B A).smul (mat i j) (g.toFun (p.toFun (stdBasis R n j)))) := by
                apply modSum_congr (quotMod B A)
                intro j
                rw [(quotProj B A).map_smul, hb j]
          _ = g.toFun (p.toFun (modSum (freeMod R n) (fun j =>
                (freeMod R n).smul (f.toFun (stdBasis R m i) j) (stdBasis R n j)))) := by
                rw [RHom.map_modSum p, RHom.map_modSum g]
                apply modSum_congr (quotMod B A)
                intro j
                rw [p.map_smul (f.toFun (stdBasis R m i) j) (stdBasis R n j), g.map_smul (f.toFun (stdBasis R m i) j)]
          _ = g.toFun (p.toFun (f.toFun (stdBasis R m i))) := by
                exact congrArg (fun t => g.toFun (p.toFun t))
                  (freeMod_eq_modSum_stdBasis n (f.toFun (stdBasis R m i))).symm
          _ = (quotMod B A).zero := by
                rw [coker_map_zero hp, RHom.map_zero g]
      obtain ⟨a', ha'mem, ha'eq⟩ := hpure m n mat a ha ⟨b, fun _ => rfl⟩
      let c : Fin n → B.Carrier := fun j => B.add (b j) (B.neg (a' j))
      have hc_proj : ∀ j : Fin n, (quotProj B A).toFun (c j) = g.toFun (p.toFun (stdBasis R n j)) := by
        intro j
        rw [(quotProj B A).map_add, RHom.map_neg (quotProj B A), hb j]
        have h0 : (quotProj B A).toFun (a' j) = (quotMod B A).zero := (quotProj_eq_zero_iff B A _).2 (ha'mem j)
        rw [h0, mod_neg_zero, (quotMod B A).add_zero]
      let h₀ : RHom (freeMod R n) B :=
        { toFun := fun v => modSum B (fun j => B.smul (v j) (c j))
          map_add := fun v₁ v₂ => by
            change modSum B (fun j => B.smul (v₁ j + v₂ j) (c j)) = _
            rw [modSum_add B]
            apply modSum_congr B
            intro j
            exact B.add_smul (v₁ j) (v₂ j) (c j)
          map_smul := fun r v => by
            change modSum B (fun j => B.smul (r * v j) (c j)) = _
            rw [modSum_smul B r]
            apply modSum_congr B
            intro j
            exact B.mul_smul r (v j) (c j) }
      have h₀_rel_basis : ∀ i : Fin m, h₀.toFun (f.toFun (stdBasis R m i)) = B.zero := by
        intro i
        dsimp only [h₀, c]
        trans modSum B (fun j => B.add (B.smul (mat i j) (b j)) (B.neg (B.smul (mat i j) (a' j))))
        · apply modSum_congr B; intro j; rw [B.smul_add, mod_smul_neg]
        · rw [← modSum_add B, ← modSum_neg B]
          change B.add (a i) (B.neg (modSum B (fun j => B.smul (mat i j) (a' j)))) = B.zero
          rw [ha'eq i, B.add_neg]
      have h₀_ker : ∀ w : Fin n → R, p.toFun w = F.zero → h₀.toFun w = B.zero := by
        intro w hw
        obtain ⟨z, rfl⟩ := (hp.2 w).1 hw
        rw [freeMod_eq_modSum_stdBasis m z, RHom.map_modSum f, RHom.map_modSum h₀]
        trans modSum B (fun _ : Fin m => B.zero)
        · apply modSum_congr B
          intro i
          rw [f.map_smul (z i) (stdBasis R m i), h₀.map_smul (z i), h₀_rel_basis i, mod_smul_zero]
        · exact modSum_zero B
      let s : F.Carrier → Fin n → R := fun y => Classical.choose (hp.1 y)
      have hs : ∀ y, p.toFun (s y) = y := fun y => Classical.choose_spec (hp.1 y)
      let h : RHom F B :=
        { toFun := fun y => h₀.toFun (s y)
          map_add := fun x y => by
            have hp0 : p.toFun ((freeMod R n).add (s (F.add x y))
                ((freeMod R n).neg ((freeMod R n).add (s x) (s y)))) = F.zero := by
              rw [p.map_add (s (F.add x y)) ((freeMod R n).neg ((freeMod R n).add (s x) (s y))),
                RHom.map_neg p ((freeMod R n).add (s x) (s y)), p.map_add (s x) (s y), hs, hs, hs, F.add_neg]
            have h0 := h₀_ker _ hp0
            rw [h₀.map_add (s (F.add x y)) ((freeMod R n).neg ((freeMod R n).add (s x) (s y))),
              RHom.map_neg h₀ ((freeMod R n).add (s x) (s y)), h₀.map_add (s x) (s y)] at h0
            exact (mod_sub_self_eq_zero B (h₀.toFun (s (F.add x y)))
              (B.add (h₀.toFun (s x)) (h₀.toFun (s y)))).1 h0
          map_smul := fun r x => by
            have hp0 : p.toFun ((freeMod R n).add (s (F.smul r x))
                ((freeMod R n).neg ((freeMod R n).smul r (s x)))) = F.zero := by
              rw [p.map_add (s (F.smul r x)) ((freeMod R n).neg ((freeMod R n).smul r (s x))),
                RHom.map_neg p ((freeMod R n).smul r (s x)), p.map_smul r (s x), hs, hs, F.add_neg]
            have h0 := h₀_ker _ hp0
            rw [h₀.map_add (s (F.smul r x)) ((freeMod R n).neg ((freeMod R n).smul r (s x))),
              RHom.map_neg h₀ ((freeMod R n).smul r (s x)), h₀.map_smul r (s x)] at h0
            exact (mod_sub_self_eq_zero B (h₀.toFun (s (F.smul r x)))
              (B.smul r (h₀.toFun (s x)))).1 h0 }
      refine ⟨h, ?_⟩
      apply RHom_ext_on_coker hp (RHom.comp (quotProj B A) h) g
      intro j
      dsimp only [RHom.comp, h]
      have hp0 : p.toFun ((freeMod R n).add (s (p.toFun (stdBasis R n j)))
          ((freeMod R n).neg (stdBasis R n j))) = F.zero := by
        rw [p.map_add (s (p.toFun (stdBasis R n j))) ((freeMod R n).neg (stdBasis R n j)),
          RHom.map_neg p (stdBasis R n j), hs, F.add_neg]
      have h0 := h₀_ker _ hp0
      rw [h₀.map_add (s (p.toFun (stdBasis R n j))) ((freeMod R n).neg (stdBasis R n j)),
        RHom.map_neg h₀ (stdBasis R n j)] at h0
      rw [(mod_sub_self_eq_zero B _ _).1 h0]
      dsimp only [h₀]
      trans (quotProj B A).toFun (modSum B (fun k => if k = j then c j else B.zero))
      · congr 1
        apply modSum_congr B
        intro k
        dsimp only [stdBasis]
        split_ifs with hk
        · rw [hk, B.one_smul]
        · exact mod_zero_smul B (c k)
      · rw [modSum_single B j (c j), hc_proj j]
    · intro hlift m n mat a ha ⟨b, hb⟩
      let f : RHom (freeMod R m) (freeMod R n) :=
        { toFun := fun z j => ∑ i : Fin m, z i * mat i j
          map_add := fun z₁ z₂ => funext (fun j => by
            change ∑ i : Fin m, (z₁ i + z₂ i) * mat i j = _
            simp_rw [_root_.add_mul, Finset.sum_add_distrib]
            rfl)
          map_smul := fun r z => funext (fun j => by
            change ∑ i : Fin m, (r * z i) * mat i j = r * ∑ i : Fin m, z i * mat i j
            simp_rw [_root_.mul_assoc, Finset.mul_sum]) }
      let ImF : Submod (freeMod R n) :=
        { mem := fun x => ∃ z : Fin m → R, f.toFun z = x
          zero_mem := ⟨fun _ => 0, RHom.map_zero f⟩
          add_mem := fun ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ => ⟨(freeMod R m).add z₁ z₂, (f.map_add z₁ z₂).trans (by rw [hz₁, hz₂])⟩
          neg_mem := fun ⟨z, hz⟩ => ⟨(freeMod R m).neg z, (RHom.map_neg f z).trans (by rw [hz])⟩
          smul_mem := fun r _ ⟨z, hz⟩ => ⟨(freeMod R m).smul r z, (f.map_smul r z).trans (by rw [hz])⟩ }
      let F := quotMod (freeMod R n) ImF
      let p := quotProj (freeMod R n) ImF
      have hfp : IsFinitelyPresented F :=
        ⟨m, n, f, p, quotProj_surj _ _, fun x => quotProj_eq_zero_iff (freeMod R n) ImF x⟩
      let g₀ : RHom (freeMod R n) (quotMod B A) :=
        { toFun := fun v => (quotProj B A).toFun (modSum B (fun j => B.smul (v j) (b j)))
          map_add := fun v₁ v₂ => by
            change (quotProj B A).toFun (modSum B (fun j => B.smul (v₁ j + v₂ j) (b j))) = _
            rw [← (quotProj B A).map_add, modSum_add]
            congr 1
            apply modSum_congr B
            intro j
            exact B.add_smul (v₁ j) (v₂ j) (b j)
          map_smul := fun r v => by
            change (quotProj B A).toFun (modSum B (fun j => B.smul (r * v j) (b j))) = _
            rw [← (quotProj B A).map_smul, modSum_smul]
            congr 1
            apply modSum_congr B
            intro j
            exact B.mul_smul r (v j) (b j) }
      have hf_basis : ∀ i : Fin m, f.toFun (stdBasis R m i) = mat i := by
        intro i
        funext j
        dsimp only [f, stdBasis]
        simp
      have hg₀_ker : ∀ x : Fin n → R, ImF.mem x → g₀.toFun x = (quotMod B A).zero := by
        rintro x ⟨z, rfl⟩
        dsimp only [g₀]
        rw [quotProj_eq_zero_iff]
        have hf_eq : f.toFun z = modSum (freeMod R n) (fun i => (freeMod R n).smul (z i) (mat i)) := by
          funext j
          symm
          exact (modSum_freeMod_apply n (fun i => (freeMod R n).smul (z i) (mat i)) j).trans rfl
        have h1 : ∀ (k : Nat) (u : Fin k → Fin n → R),
            modSum B (fun j => B.smul ((modSum (freeMod R n) u) j) (b j)) =
            modSum B (fun i => modSum B (fun j => B.smul (u i j) (b j))) := by
          intro k u
          induction k with
          | zero =>
            simp only [modSum]
            trans modSum B (fun _ : Fin n => B.zero)
            · apply modSum_congr B; intro j; exact mod_zero_smul B (b j)
            · exact modSum_zero B
          | succ _ ih =>
            simp only [modSum]
            trans modSum B (fun j => B.add
              (B.smul (modSum (freeMod R n) (fun i => u i.castSucc) j) (b j))
              (B.smul (u ⟨_, Nat.lt_succ_self _⟩ j) (b j)))
            · apply modSum_congr B; intro j; exact B.add_smul _ _ _
            · rw [← modSum_add B, ih]
        have hsum : modSum B (fun j => B.smul (f.toFun z j) (b j)) =
            modSum B (fun i => B.smul (z i) (a i)) := by
          rw [hf_eq, h1 m (fun i => (freeMod R n).smul (z i) (mat i))]
          apply modSum_congr B
          intro i
          calc
            modSum B (fun j => B.smul ((freeMod R n).smul (z i) (mat i) j) (b j))
              = modSum B (fun j => B.smul (z i) (B.smul (mat i j) (b j))) := by
                  apply modSum_congr B
                  intro j
                  exact B.mul_smul (z i) (mat i j) (b j)
            _ = B.smul (z i) (modSum B (fun j => B.smul (mat i j) (b j))) := (modSum_smul B (z i) _).symm
            _ = B.smul (z i) (a i) := by rw [hb i]
        rw [hsum]
        exact Submod.modSum_mem A _ (fun i => A.smul_mem (z i) (ha i))
      obtain ⟨g, hg⟩ := quot_lift_RHom (freeMod R n) ImF g₀ hg₀_ker
      obtain ⟨h, hh⟩ := hlift F hfp g
      let b' : Fin n → B.Carrier := fun j => h.toFun (p.toFun (stdBasis R n j))
      let a' : Fin n → B.Carrier := fun j => B.add (b j) (B.neg (b' j))
      refine ⟨a', ?_, ?_⟩
      · intro j
        rw [← quotProj_eq_zero_iff B A, (quotProj B A).map_add, RHom.map_neg (quotProj B A)]
        have hproj : (quotProj B A).toFun (b' j) = (quotProj B A).toFun (b j) := by
          dsimp only [b']
          rw [hh]
          dsimp only [p]
          rw [hg (stdBasis R n j)]
          dsimp only [g₀]
          congr 1
          trans modSum B (fun k => if k = j then b j else B.zero)
          · apply modSum_congr B
            intro k
            dsimp only [stdBasis]
            split_ifs with hk
            · rw [hk, B.one_smul]
            · exact mod_zero_smul B (b k)
          · exact modSum_single B j (b j)
        rw [hproj, (quotMod B A).add_neg]
      · intro i
        have hb'0 : modSum B (fun j => B.smul (mat i j) (b' j)) = B.zero := by
          have h1 : modSum B (fun j => B.smul (mat i j) (b' j)) =
              h.toFun (p.toFun (f.toFun (stdBasis R m i))) := by
            conv_rhs => rw [hf_basis i, freeMod_eq_modSum_stdBasis n (mat i), RHom.map_modSum p, RHom.map_modSum h]
            apply modSum_congr B
            intro j
            rw [p.map_smul (mat i j) (stdBasis R n j), h.map_smul (mat i j)]
          rw [h1]
          have hp0 : p.toFun (f.toFun (stdBasis R m i)) = F.zero := by
            dsimp only [F, p]
            exact (quotProj_eq_zero_iff _ _ _).2 ⟨stdBasis R m i, rfl⟩
          rw [hp0, RHom.map_zero h]
        dsimp only [a']
        trans modSum B (fun j => B.add (B.smul (mat i j) (b j)) (B.neg (B.smul (mat i j) (b' j))))
        · apply modSum_congr B; intro j; rw [B.smul_add, mod_smul_neg]
        · rw [← modSum_add B, ← modSum_neg B, hb i, hb'0, mod_neg_zero, B.add_zero]
  refine ⟨hpure, ?_⟩
  intro h1 h2
  exact hpure.1 h1 (quotMod B A) h2 (RHom.id (quotMod B A))

/-! ### Part 4: Concentrated scheme hierarchy -/

lemma qcoh_dirSystem_finite_upper_all {X : AffineCoverScheme.{u}} {I : Type u}
    (D : QCohDirSystem.{u} X I) :
    ∀ {k : Nat} (idx : Fin k → I), ∃ b : I, ∀ m, D.le (idx m) b
  | 0, _ => let ⟨b⟩ := D.nonempty; ⟨b, fun m => Fin.elim0 m⟩
  | _ + 1, idx => by
    obtain ⟨b₀, hb₀⟩ := qcoh_dirSystem_finite_upper_all D (fun m => idx m.castSucc)
    obtain ⟨b, hb₀b, hlb⟩ := D.directed b₀ (idx ⟨_, Nat.lt_succ_self _⟩)
    exact ⟨b, Fin.lastCases hlb (fun m => D.le_trans (hb₀ m) hb₀b)⟩

lemma qcoh_dirSystem_finite_upper {X : AffineCoverScheme.{u}} {I : Type u}
    (D : QCohDirSystem.{u} X I) (a : I) :
    ∀ {k : Nat} (idx : Fin k → I), (∀ m, D.le a (idx m)) →
      ∃ b : I, D.le a b ∧ ∀ m, D.le (idx m) b
  | 0, _, _ => ⟨a, D.le_refl a, fun m => Fin.elim0 m⟩
  | _ + 1, idx, h => by
    obtain ⟨b₀, hab₀, hb₀⟩ := qcoh_dirSystem_finite_upper D a (fun m => idx m.castSucc) (fun m => h m.castSucc)
    obtain ⟨b, hb₀b, hlb⟩ := D.directed b₀ (idx ⟨_, Nat.lt_succ_self _⟩)
    exact ⟨b, D.le_trans hab₀ hb₀b, Fin.lastCases hlb (fun m => D.le_trans (hb₀ m) hb₀b)⟩

lemma qcoh_globally_imp_locally {X : AffineCoverScheme.{u}} (F : QCohSheaf.{u} X)
    (h : IsGloballyFP F) : IsLocallyFP F := by
  obtain ⟨m, n, f, p, hC, hO⟩ := h
  exact ⟨fun i => ⟨m, n, f.chart i, p.chart i, hC i⟩,
    fun i j => ⟨m, n, f.ov i j, p.ov i j, hO i j⟩⟩

lemma qcoh_locally_imp_categorically {X : AffineCoverScheme.{u}} (F : QCohSheaf.{u} X)
    (hloc : IsLocallyFP F) : IsCategoricallyFP F := by
  intro I D
  have hcC : ∀ i : Fin X.d, IsCompactMod (F.mod i) :=
    fun i => fp_imp_compact (hloc.1 i)
  have hcO : ∀ i j : Fin X.d, IsCompactMod (F.ov i j) :=
    fun i j => fp_imp_compact (hloc.2 i j)
  constructor
  · intro gC gO haddC hsmulC haddO hsmulO hrL hrR
    have hexC : ∀ i : Fin X.d, ∃ (a : I) (h : RHom (F.mod i) ((D.obj a).mod i)),
        ∀ x, dirLimIn (chartDirSystem D i) a (h.toFun x) = gC i x :=
      fun i => (hcC i I (chartDirSystem D i)).1 (gC i) (haddC i) (hsmulC i)
    have hexO : ∀ i j : Fin X.d, ∃ (a : I) (h : RHom (F.ov i j) ((D.obj a).ov i j)),
        ∀ x, dirLimIn (ovDirSystem D i j) a (h.toFun x) = gO i j x :=
      fun i j => (hcO i j I (ovDirSystem D i j)).1 (gO i j) (haddO i j) (hsmulO i j)
    have hexO_row : ∀ i : Fin X.d, ∃ b : I, ∀ j : Fin X.d, D.le (Classical.choose (hexO i j)) b :=
      fun i => qcoh_dirSystem_finite_upper_all D (fun j => Classical.choose (hexO i j))
    obtain ⟨cO, hcO_bound⟩ := qcoh_dirSystem_finite_upper_all D (fun i => Classical.choose (hexO_row i))
    obtain ⟨cC, hcC_bound⟩ := qcoh_dirSystem_finite_upper_all D (fun i => Classical.choose (hexC i))
    obtain ⟨c₀, hcCc₀, hcOc₀⟩ := D.directed cC cO
    have haC_c₀ : ∀ i : Fin X.d, D.le (Classical.choose (hexC i)) c₀ :=
      fun i => D.le_trans (hcC_bound i) hcCc₀
    have haO_c₀ : ∀ i j : Fin X.d, D.le (Classical.choose (hexO i j)) c₀ :=
      fun i j => D.le_trans (Classical.choose_spec (hexO_row i) j) (D.le_trans (hcO_bound i) hcOc₀)
    let hC₀ : ∀ i : Fin X.d, RHom (F.mod i) ((D.obj c₀).mod i) := fun i =>
      RHom.comp ((D.map (haC_c₀ i)).chart i) (Classical.choose (Classical.choose_spec (hexC i)))
    let hO₀ : ∀ i j : Fin X.d, RHom (F.ov i j) ((D.obj c₀).ov i j) := fun i j =>
      RHom.comp ((D.map (haO_c₀ i j)).ov i j) (Classical.choose (Classical.choose_spec (hexO i j)))
    have hgC₀ : ∀ i x, dirLimIn (chartDirSystem D i) c₀ ((hC₀ i).toFun x) = gC i x := by
      intro i x
      dsimp only [hC₀, RHom.comp]
      exact (@dirLim_map (X.R i) (X.ring i) I (chartDirSystem D i) _ c₀ (haC_c₀ i) _).trans
        (Classical.choose_spec (Classical.choose_spec (hexC i)) x)
    have hgO₀ : ∀ i j x, dirLimIn (ovDirSystem D i j) c₀ ((hO₀ i j).toFun x) = gO i j x := by
      intro i j x
      dsimp only [hO₀, RHom.comp]
      exact (@dirLim_map (X.Rov i j) (X.ringOv i j) I (ovDirSystem D i j) _ c₀ (haO_c₀ i j) _).trans
        (Classical.choose_spec (Classical.choose_spec (hexO i j)) x)
    let mC : Fin X.d → Nat := fun i => Classical.choose (hloc.1 i)
    let nC : Fin X.d → Nat := fun i => Classical.choose (Classical.choose_spec (hloc.1 i))
    let fC : ∀ i : Fin X.d, RHom (freeMod (X.R i) (mC i)) (freeMod (X.R i) (nC i)) :=
      fun i => Classical.choose (Classical.choose_spec (Classical.choose_spec (hloc.1 i)))
    let pC : ∀ i : Fin X.d, RHom (freeMod (X.R i) (nC i)) (F.mod i) :=
      fun i => Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc.1 i))))
    have hpC : ∀ i : Fin X.d, IsCokerPres (fC i) (pC i) :=
      fun i => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc.1 i))))
    have hL_gen : ∀ (i j : Fin X.d) (k : Fin (nC i)), ∃ (b : I) (hcb : D.le c₀ b),
        ((D.map hcb).ov i j).toFun (((D.obj c₀).rL i j).toFun ((hC₀ i).toFun ((pC i).toFun (stdBasis (X.R i) (nC i) k)))) =
        ((D.map hcb).ov i j).toFun ((hO₀ i j).toFun ((F.rL i j).toFun ((pC i).toFun (stdBasis (X.R i) (nC i) k)))) := by
      intro i j k
      let x := (pC i).toFun (stdBasis (X.R i) (nC i) k)
      obtain ⟨a, u, hua, hura⟩ := hrL i j x
      have hu_eq : dirLimIn (chartDirSystem D i) c₀ ((hC₀ i).toFun x) = dirLimIn (chartDirSystem D i) a u :=
        (hgC₀ i x).trans hua.symm
      obtain ⟨b₁, hc₀b₁, hab₁, eq₁⟩ := Quotient.exact hu_eq
      have eq₁' : ((D.map hc₀b₁).chart i).toFun ((hC₀ i).toFun x) = ((D.map hab₁).chart i).toFun u := eq₁
      have hov_eq : dirLimIn (ovDirSystem D i j) c₀ (((D.obj c₀).rL i j).toFun ((hC₀ i).toFun x)) =
          dirLimIn (ovDirSystem D i j) c₀ ((hO₀ i j).toFun ((F.rL i j).toFun x)) := by
        calc
          dirLimIn (ovDirSystem D i j) c₀ (((D.obj c₀).rL i j).toFun ((hC₀ i).toFun x))
            = dirLimIn (ovDirSystem D i j) b₁ (((D.map hc₀b₁).ov i j).toFun (((D.obj c₀).rL i j).toFun ((hC₀ i).toFun x))) :=
                (@dirLim_map (X.Rov i j) (X.ringOv i j) I (ovDirSystem D i j) c₀ b₁ hc₀b₁ _).symm
          _ = dirLimIn (ovDirSystem D i j) b₁ (((D.obj b₁).rL i j).toFun (((D.map hc₀b₁).chart i).toFun ((hC₀ i).toFun x))) := by
                rw [(D.map hc₀b₁).commL]
          _ = dirLimIn (ovDirSystem D i j) b₁ (((D.obj b₁).rL i j).toFun (((D.map hab₁).chart i).toFun u)) := by
                rw [eq₁']
          _ = dirLimIn (ovDirSystem D i j) b₁ (((D.map hab₁).ov i j).toFun (((D.obj a).rL i j).toFun u)) := by
                rw [(D.map hab₁).commL]
          _ = dirLimIn (ovDirSystem D i j) a (((D.obj a).rL i j).toFun u) :=
                @dirLim_map (X.Rov i j) (X.ringOv i j) I (ovDirSystem D i j) a b₁ hab₁ _
          _ = gO i j ((F.rL i j).toFun x) := hura
          _ = dirLimIn (ovDirSystem D i j) c₀ ((hO₀ i j).toFun ((F.rL i j).toFun x)) := (hgO₀ i j _).symm
      obtain ⟨b, hc₀b, hc₀b', eq₂⟩ := Quotient.exact hov_eq
      exact ⟨b, hc₀b, eq₂⟩
    have hR_gen : ∀ (i j : Fin X.d) (k : Fin (nC j)), ∃ (b : I) (hcb : D.le c₀ b),
        ((D.map hcb).ov i j).toFun (((D.obj c₀).rR i j).toFun ((hC₀ j).toFun ((pC j).toFun (stdBasis (X.R j) (nC j) k)))) =
        ((D.map hcb).ov i j).toFun ((hO₀ i j).toFun ((F.rR i j).toFun ((pC j).toFun (stdBasis (X.R j) (nC j) k)))) := by
      intro i j k
      let x := (pC j).toFun (stdBasis (X.R j) (nC j) k)
      obtain ⟨a, u, hua, hura⟩ := hrR i j x
      have hu_eq : dirLimIn (chartDirSystem D j) c₀ ((hC₀ j).toFun x) = dirLimIn (chartDirSystem D j) a u :=
        (hgC₀ j x).trans hua.symm
      obtain ⟨b₁, hc₀b₁, hab₁, eq₁⟩ := Quotient.exact hu_eq
      have eq₁' : ((D.map hc₀b₁).chart j).toFun ((hC₀ j).toFun x) = ((D.map hab₁).chart j).toFun u := eq₁
      have hov_eq : dirLimIn (ovDirSystem D i j) c₀ (((D.obj c₀).rR i j).toFun ((hC₀ j).toFun x)) =
          dirLimIn (ovDirSystem D i j) c₀ ((hO₀ i j).toFun ((F.rR i j).toFun x)) := by
        calc
          dirLimIn (ovDirSystem D i j) c₀ (((D.obj c₀).rR i j).toFun ((hC₀ j).toFun x))
            = dirLimIn (ovDirSystem D i j) b₁ (((D.map hc₀b₁).ov i j).toFun (((D.obj c₀).rR i j).toFun ((hC₀ j).toFun x))) :=
                (@dirLim_map (X.Rov i j) (X.ringOv i j) I (ovDirSystem D i j) c₀ b₁ hc₀b₁ _).symm
          _ = dirLimIn (ovDirSystem D i j) b₁ (((D.obj b₁).rR i j).toFun (((D.map hc₀b₁).chart j).toFun ((hC₀ j).toFun x))) := by
                rw [(D.map hc₀b₁).commR]
          _ = dirLimIn (ovDirSystem D i j) b₁ (((D.obj b₁).rR i j).toFun (((D.map hab₁).chart j).toFun u)) := by
                rw [eq₁']
          _ = dirLimIn (ovDirSystem D i j) b₁ (((D.map hab₁).ov i j).toFun (((D.obj a).rR i j).toFun u)) := by
                rw [(D.map hab₁).commR]
          _ = dirLimIn (ovDirSystem D i j) a (((D.obj a).rR i j).toFun u) :=
                @dirLim_map (X.Rov i j) (X.ringOv i j) I (ovDirSystem D i j) a b₁ hab₁ _
          _ = gO i j ((F.rR i j).toFun x) := hura
          _ = dirLimIn (ovDirSystem D i j) c₀ ((hO₀ i j).toFun ((F.rR i j).toFun x)) := (hgO₀ i j _).symm
      obtain ⟨b, hc₀b, hc₀b', eq₂⟩ := Quotient.exact hov_eq
      exact ⟨b, hc₀b, eq₂⟩
    have hL_ij : ∀ i j : Fin X.d, ∃ b : I, D.le c₀ b ∧ ∀ k : Fin (nC i),
        D.le (Classical.choose (hL_gen i j k)) b :=
      fun i j => qcoh_dirSystem_finite_upper D c₀ _ (fun k => Classical.choose (Classical.choose_spec (hL_gen i j k)))
    have hL_i : ∀ i : Fin X.d, ∃ b : I, D.le c₀ b ∧ ∀ j : Fin X.d,
        D.le (Classical.choose (hL_ij i j)) b :=
      fun i => qcoh_dirSystem_finite_upper D c₀ _ (fun j => (Classical.choose_spec (hL_ij i j)).1)
    obtain ⟨cL, hc₀cL, hcL⟩ :=
      qcoh_dirSystem_finite_upper D c₀ _ (fun i => (Classical.choose_spec (hL_i i)).1)
    have hR_ij : ∀ i j : Fin X.d, ∃ b : I, D.le c₀ b ∧ ∀ k : Fin (nC j),
        D.le (Classical.choose (hR_gen i j k)) b :=
      fun i j => qcoh_dirSystem_finite_upper D c₀ _ (fun k => Classical.choose (Classical.choose_spec (hR_gen i j k)))
    have hR_i : ∀ i : Fin X.d, ∃ b : I, D.le c₀ b ∧ ∀ j : Fin X.d,
        D.le (Classical.choose (hR_ij i j)) b :=
      fun i => qcoh_dirSystem_finite_upper D c₀ _ (fun j => (Classical.choose_spec (hR_ij i j)).1)
    obtain ⟨cR, hc₀cR, hcR⟩ :=
      qcoh_dirSystem_finite_upper D c₀ _ (fun i => (Classical.choose_spec (hR_i i)).1)
    obtain ⟨c, hcLc, hcRc⟩ := D.directed cL cR
    have hc₀c : D.le c₀ c := D.le_trans hc₀cL hcLc
    let hC : ∀ i : Fin X.d, RHom (F.mod i) ((D.obj c).mod i) :=
      fun i => RHom.comp ((D.map hc₀c).chart i) (hC₀ i)
    let hO : ∀ i j : Fin X.d, RHom (F.ov i j) ((D.obj c).ov i j) :=
      fun i j => RHom.comp ((D.map hc₀c).ov i j) (hO₀ i j)
    have hcommL : ∀ i j x, (hO i j).toFun ((F.rL i j).toFun x) =
        ((D.obj c).rL i j).toFun ((hC i).toFun x) := by
      intro i j
      let lhs : SemiLinear (X.resL i j) (F.mod i) ((D.obj c).ov i j) :=
        { toFun := fun x => (hO i j).toFun ((F.rL i j).toFun x)
          map_add := fun x y => by rw [(F.rL i j).map_add, (hO i j).map_add]
          map_smul := fun r x => by rw [(F.rL i j).map_smul, (hO i j).map_smul] }
      let rhs : SemiLinear (X.resL i j) (F.mod i) ((D.obj c).ov i j) :=
        { toFun := fun x => ((D.obj c).rL i j).toFun ((hC i).toFun x)
          map_add := fun x y => by rw [(hC i).map_add, ((D.obj c).rL i j).map_add]
          map_smul := fun r x => by rw [(hC i).map_smul, ((D.obj c).rL i j).map_smul] }
      apply SemiLinear_ext_on_coker (hpC i) lhs rhs
      intro k
      dsimp only [lhs, rhs, hO, hC, RHom.comp]
      rw [← (D.map hc₀c).commL i j]
      have hkc : D.le (Classical.choose (hL_gen i j k)) c :=
        D.le_trans ((Classical.choose_spec (hL_ij i j)).2 k)
          (D.le_trans ((Classical.choose_spec (hL_i i)).2 j) (D.le_trans (hcL i) hcLc))
      have hspec := Classical.choose_spec (Classical.choose_spec (hL_gen i j k))
      let hcb_le := Classical.choose (Classical.choose_spec (hL_gen i j k))
      rw [← (D.map_comp hcb_le hkc).2 i j, ← hspec, (D.map_comp hcb_le hkc).2 i j]
    have hcommR : ∀ i j x, (hO i j).toFun ((F.rR i j).toFun x) =
        ((D.obj c).rR i j).toFun ((hC j).toFun x) := by
      intro i j
      let lhs : SemiLinear (X.resR i j) (F.mod j) ((D.obj c).ov i j) :=
        { toFun := fun x => (hO i j).toFun ((F.rR i j).toFun x)
          map_add := fun x y => by rw [(F.rR i j).map_add, (hO i j).map_add]
          map_smul := fun r x => by rw [(F.rR i j).map_smul, (hO i j).map_smul] }
      let rhs : SemiLinear (X.resR i j) (F.mod j) ((D.obj c).ov i j) :=
        { toFun := fun x => ((D.obj c).rR i j).toFun ((hC j).toFun x)
          map_add := fun x y => by rw [(hC j).map_add, ((D.obj c).rR i j).map_add]
          map_smul := fun r x => by rw [(hC j).map_smul, ((D.obj c).rR i j).map_smul] }
      apply SemiLinear_ext_on_coker (hpC j) lhs rhs
      intro k
      dsimp only [lhs, rhs, hO, hC, RHom.comp]
      rw [← (D.map hc₀c).commR i j]
      have hkc : D.le (Classical.choose (hR_gen i j k)) c :=
        D.le_trans ((Classical.choose_spec (hR_ij i j)).2 k)
          (D.le_trans ((Classical.choose_spec (hR_i i)).2 j) (D.le_trans (hcR i) hcRc))
      have hspec := Classical.choose_spec (Classical.choose_spec (hR_gen i j k))
      let hcb_le := Classical.choose (Classical.choose_spec (hR_gen i j k))
      rw [← (D.map_comp hcb_le hkc).2 i j, ← hspec, (D.map_comp hcb_le hkc).2 i j]
    refine ⟨c, ⟨hC, hO, hcommL, hcommR⟩, ?_, ?_⟩
    · intro i x
      dsimp only [hC, RHom.comp]
      exact (@dirLim_map (X.R i) (X.ring i) I (chartDirSystem D i) c₀ c hc₀c ((hC₀ i).toFun x)).trans (hgC₀ i x)
    · intro i j x
      dsimp only [hO, RHom.comp]
      exact (@dirLim_map (X.Rov i j) (X.ringOv i j) I (ovDirSystem D i j) c₀ c hc₀c ((hO₀ i j).toFun x)).trans (hgO₀ i j x)
  · intro a h₁ h₂ hlimC hlimO
    have hbC : ∀ i : Fin X.d, ∃ (b : I) (hab : D.le a b),
        ∀ x, ((D.map hab).chart i).toFun ((h₁.chart i).toFun x) =
             ((D.map hab).chart i).toFun ((h₂.chart i).toFun x) :=
      fun i => (hcC i I (chartDirSystem D i)).2 a (h₁.chart i) (h₂.chart i) (hlimC i)
    have hbO : ∀ i j : Fin X.d, ∃ (b : I) (hab : D.le a b),
        ∀ x, ((D.map hab).ov i j).toFun ((h₁.ov i j).toFun x) =
             ((D.map hab).ov i j).toFun ((h₂.ov i j).toFun x) :=
      fun i j => (hcO i j I (ovDirSystem D i j)).2 a (h₁.ov i j) (h₂.ov i j) (hlimO i j)
    have hbO_row : ∀ i : Fin X.d, ∃ b : I, D.le a b ∧
        ∀ j : Fin X.d, D.le (Classical.choose (hbO i j)) b :=
      fun i => qcoh_dirSystem_finite_upper D a _ (fun j => Classical.choose (Classical.choose_spec (hbO i j)))
    obtain ⟨bO, habO, hbO_all⟩ :=
      qcoh_dirSystem_finite_upper D a _ (fun i => (Classical.choose_spec (hbO_row i)).1)
    obtain ⟨bC, habC, hbC_all⟩ :=
      qcoh_dirSystem_finite_upper D a _ (fun i => Classical.choose (Classical.choose_spec (hbC i)))
    obtain ⟨b, hbCb, hbOb⟩ := D.directed bC bO
    refine ⟨b, D.le_trans habC hbCb, ?_, ?_⟩
    · intro i x
      have hspec := Classical.choose_spec (Classical.choose_spec (hbC i)) x
      have hle := Classical.choose (Classical.choose_spec (hbC i))
      have hbc : D.le (Classical.choose (hbC i)) b := D.le_trans (hbC_all i) hbCb
      rw [← (D.map_comp hle hbc).1 i, hspec, (D.map_comp hle hbc).1 i]
    · intro i j x
      have hspec := Classical.choose_spec (Classical.choose_spec (hbO i j)) x
      have hle := Classical.choose (Classical.choose_spec (hbO i j))
      have hbc : D.le (Classical.choose (hbO i j)) b :=
        D.le_trans ((Classical.choose_spec (hbO_row i)).2 j) (D.le_trans (hbO_all i) hbOb)
      rw [← (D.map_comp hle hbc).2 i j, hspec, (D.map_comp hle hbc).2 i j]

/-! ### Part 5: Strict separation (locally FP and categorically FP, not globally FP) -/

def idRingHom (R : Type u) [CommRing R] : OMA.S_mo_95064.RingHom R R where
  toFun x := x
  map_zero := rfl
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl

def zeroMod (R : Type u) [CommRing R] : RMod.{u} R where
  Carrier := PUnit
  add _ _ := PUnit.unit
  zero := PUnit.unit
  neg _ := PUnit.unit
  smul _ _ := PUnit.unit
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_zero _ := rfl
  add_neg _ := rfl
  add_comm _ _ := rfl
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl

lemma zeroMod_isFP (R : Type u) [CommRing R] : IsFinitelyPresented (zeroMod R) := by
  refine ⟨0, 0, RHom.id (freeMod R 0), { toFun := fun _ => PUnit.unit, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }, ?_, ?_⟩
  · intro y; cases y; exact ⟨fun i => Fin.elim0 i, rfl⟩
  · intro x; constructor
    · intro _; exact ⟨x, rfl⟩
    · intro _; rfl

lemma freeMod1_isFP (R : Type u) [CommRing R] : IsFinitelyPresented (freeMod R 1) := by
  let f : RHom (freeMod R 0) (freeMod R 1) :=
    { toFun := fun _ _ => 0
      map_add := fun _ _ => funext (fun _ => (add_zero 0).symm)
      map_smul := fun _ _ => funext (fun _ => (mul_zero _).symm) }
  refine ⟨0, 1, f, RHom.id (freeMod R 1), ?_, ?_⟩
  · intro y; exact ⟨y, rfl⟩
  · intro x; constructor
    · intro hx; refine ⟨fun i => Fin.elim0 i, ?_⟩; funext i; exact (congrFun hx i).symm
    · rintro ⟨_, rfl⟩; rfl

lemma strict_separation :
    ∃ (X : AffineCoverScheme.{0}) (F : QCohSheaf.{0} X),
      IsLocallyFP F ∧ IsCategoricallyFP F ∧ ¬ IsGloballyFP F := by
  let X : AffineCoverScheme.{0} :=
    { d := 2
      R := fun _ => Int
      ring := fun _ => inferInstance
      Rov := fun _ _ => Int
      ringOv := fun _ _ => inferInstance
      resL := fun _ _ => idRingHom Int
      resR := fun _ _ => idRingHom Int }
  let F : QCohSheaf.{0} X :=
    { mod := fun i => if i.val = 0 then zeroMod Int else freeMod Int 1
      ov := fun _ _ => zeroMod Int
      rL := fun _ _ => { toFun := fun _ => PUnit.unit, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
      rR := fun _ _ => { toFun := fun _ => PUnit.unit, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl } }
  have hloc : IsLocallyFP F := by
    constructor
    · intro i
      rcases i with ⟨_ | _ | k, hk⟩
      · exact zeroMod_isFP Int
      · exact freeMod1_isFP Int
      · dsimp only [X] at hk; omega
    · intro _ _
      exact zeroMod_isFP Int
  have hcat : IsCategoricallyFP F := qcoh_locally_imp_categorically F hloc
  have hnot : ¬ IsGloballyFP F := by
    rintro ⟨m, n, f, p, hC, _⟩
    have hchart_eq : ∀ z : Fin m → Int, (f.chart 0).toFun z = (f.chart 1).toFun z := by
      intro z
      have hL := f.commL 0 1 z
      have hR := f.commR 0 1 z
      change (f.ov 0 1).toFun z = (f.chart 0).toFun z at hL
      change (f.ov 0 1).toFun z = (f.chart 1).toFun z at hR
      rw [← hL, hR]
    have h1 := hC 1
    have h0 := hC 0
    change @IsCokerPres Int _ (freeMod Int 1) m n (f.chart 1) (p.chart 1) at h1
    change @IsCokerPres Int _ (zeroMod Int) m n (f.chart 0) (p.chart 0) at h0
    obtain ⟨x, hx⟩ := h1.1 (fun _ => (1 : Int))
    have hpx_ne : (p.chart 1).toFun x ≠ (freeMod Int 1).zero := by
      rw [hx]
      intro hzero
      have h10 : (1 : Int) = 0 := congrFun hzero 0
      omega
    have hnot_im : ¬ ∃ z : Fin m → Int, (f.chart 1).toFun z = x := by
      intro him
      exact hpx_ne ((h1.2 x).2 him)
    have hp0 : (p.chart 0).toFun x = (zeroMod Int).zero := rfl
    obtain ⟨z, hz⟩ := (h0.2 x).1 hp0
    apply hnot_im
    exact ⟨z, (hchart_eq z).symm.trans hz⟩
  exact ⟨X, F, hloc, hcat, hnot⟩

end OMA.P_mo_95064

theorem OMA.solution : type_of% @OMA.S_mo_95064.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ F
    exact ⟨OMA.P_mo_95064.fp_imp_compact, OMA.P_mo_95064.compact_imp_fp⟩
  · intro R _ F N φ hfp hsurj
    exact OMA.P_mo_95064.epi_lifting F N φ hfp hsurj
  · intro R _ B A
    exact OMA.P_mo_95064.cohn_purity B A
  · intro X F
    exact ⟨OMA.P_mo_95064.qcoh_globally_imp_locally F,
      OMA.P_mo_95064.qcoh_locally_imp_categorically F⟩
  · exact OMA.P_mo_95064.strict_separation
