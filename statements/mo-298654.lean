import Mathlib.Algebra.Field.Basic

namespace OMA.S_mo_298654

/-! ### 1. K-Vector Spaces, Linear Maps, and Čech Cohomology on an Open Cover -/

/-- A vector space over a field `K` (bundled without extra Mathlib module imports). -/
structure KSpace.{u, v} (K : Type u) [Field K] where
  carrier : Type v
  instAddCommGroup : AddCommGroup carrier
  smul : K → carrier → carrier
  one_smul : ∀ x, smul 1 x = x
  mul_smul : ∀ a b x, smul (a * b) x = smul a (smul b x)
  smul_add : ∀ a x y, smul a (x + y) = smul a x + smul a y
  add_smul : ∀ a b x, smul (a + b) x = smul a x + smul b x

instance kSpaceAddCommGroup {K : Type*} [Field K] (V : KSpace K) :
    AddCommGroup V.carrier := V.instAddCommGroup

/-- A `K`-linear map between `KSpace K` objects. -/
structure KLin {K : Type*} [Field K] (V W : KSpace K) where
  toFun : V.carrier → W.carrier
  map_add : ∀ x y, toFun (x + y) = toFun x + toFun y
  map_smul : ∀ a x, toFun (V.smul a x) = W.smul a (toFun x)

/-- A `K`-vector space is one-dimensional if it is spanned by a single nonzero vector. -/
def IsOneDim {K : Type*} [Field K] (V : KSpace K) (v₀ : V.carrier) : Prop :=
  v₀ ≠ 0 ∧ ∀ v : V.carrier, ∃ c : K, v = V.smul c v₀

/-- A presheaf of `K`-vector spaces on an open cover indexed by `I`, recording sections
    on single opens `U_i`, double overlaps `U_{ij}`, and triple overlaps `U_{ijk}`
    together with compatible restriction maps. -/
structure CoverPresheaf.{u, v, w} (K : Type u) [Field K] (I : Type w) where
  sec1 : I → KSpace.{u, v} K
  sec2 : I → I → KSpace.{u, v} K
  sec3 : I → I → I → KSpace.{u, v} K
  r2L : ∀ i j, KLin (sec1 i) (sec2 i j)
  r2R : ∀ i j, KLin (sec1 j) (sec2 i j)
  r3_01 : ∀ i j k, KLin (sec2 i j) (sec3 i j k)
  r3_02 : ∀ i j k, KLin (sec2 i k) (sec3 i j k)
  r3_12 : ∀ i j k, KLin (sec2 j k) (sec3 i j k)
  compat_0 : ∀ i j k x,
    (r3_01 i j k).toFun ((r2L i j).toFun x) = (r3_02 i j k).toFun ((r2L i k).toFun x)
  compat_1 : ∀ i j k x,
    (r3_01 i j k).toFun ((r2R i j).toFun x) = (r3_12 i j k).toFun ((r2L j k).toFun x)
  compat_2 : ∀ i j k x,
    (r3_02 i j k).toFun ((r2R i k).toFun x) = (r3_12 i j k).toFun ((r2R j k).toFun x)

/-- A morphism of cover presheaves commuting with all restriction maps. -/
structure CoverMap {K : Type*} [Field K] {I : Type*}
    (A B : CoverPresheaf K I) where
  f1 : ∀ i, KLin (A.sec1 i) (B.sec1 i)
  f2 : ∀ i j, KLin (A.sec2 i j) (B.sec2 i j)
  f3 : ∀ i j k, KLin (A.sec3 i j k) (B.sec3 i j k)
  comm_r2L : ∀ i j x,
    (f2 i j).toFun ((A.r2L i j).toFun x) = (B.r2L i j).toFun ((f1 i).toFun x)
  comm_r2R : ∀ i j x,
    (f2 i j).toFun ((A.r2R i j).toFun x) = (B.r2R i j).toFun ((f1 j).toFun x)
  comm_r3_01 : ∀ i j k x,
    (f3 i j k).toFun ((A.r3_01 i j k).toFun x) = (B.r3_01 i j k).toFun ((f2 i j).toFun x)
  comm_r3_02 : ∀ i j k x,
    (f3 i j k).toFun ((A.r3_02 i j k).toFun x) = (B.r3_02 i j k).toFun ((f2 i k).toFun x)
  comm_r3_12 : ∀ i j k x,
    (f3 i j k).toFun ((A.r3_12 i j k).toFun x) = (B.r3_12 i j k).toFun ((f2 j k).toFun x)

/-- Exactness of `0 → A →[ι] B →[π] C → 0` on the cover `I` (with local liftings on `U_i`). -/
structure ShortExactCover {K : Type*} [Field K] {I : Type*}
    {A B C : CoverPresheaf K I} (ι : CoverMap A B) (π : CoverMap B C) : Prop where
  inj1 : ∀ i, Function.Injective (ι.f1 i).toFun
  inj2 : ∀ i j, Function.Injective (ι.f2 i j).toFun
  inj3 : ∀ i j k, Function.Injective (ι.f3 i j k).toFun
  exact1 : ∀ i y, (π.f1 i).toFun y = 0 ↔ ∃ x, (ι.f1 i).toFun x = y
  exact2 : ∀ i j y, (π.f2 i j).toFun y = 0 ↔ ∃ x, (ι.f2 i j).toFun x = y
  surj1 : ∀ i z, ∃ y, (π.f1 i).toFun y = z

/-- Čech 0-cochains `C^0(U, F)`. -/
def CechC0 {K : Type*} [Field K] {I : Type*} (F : CoverPresheaf K I) : Type _ :=
  ∀ i : I, (F.sec1 i).carrier

/-- Čech 1-cochains `C^1(U, F)`. -/
def CechC1 {K : Type*} [Field K] {I : Type*} (F : CoverPresheaf K I) : Type _ :=
  ∀ i j : I, (F.sec2 i j).carrier

/-- Čech 2-cochains `C^2(U, F)`. -/
def CechC2 {K : Type*} [Field K] {I : Type*} (F : CoverPresheaf K I) : Type _ :=
  ∀ i j k : I, (F.sec3 i j k).carrier

/-- Čech coboundary `d^0 : C^0(U, F) → C^1(U, F)`. -/
def cechD0 {K : Type*} [Field K] {I : Type*} (F : CoverPresheaf K I)
    (s : CechC0 F) : CechC1 F :=
  fun i j => (F.r2R i j).toFun (s j) - (F.r2L i j).toFun (s i)

/-- Čech coboundary `d^1 : C^1(U, F) → C^2(U, F)`. -/
def cechD1 {K : Type*} [Field K] {I : Type*} (F : CoverPresheaf K I)
    (c : CechC1 F) : CechC2 F :=
  fun i j k =>
    (F.r3_12 i j k).toFun (c j k) - (F.r3_02 i j k).toFun (c i k) +
      (F.r3_01 i j k).toFun (c i j)

/-- Zero-th Čech cohomology `H^0(U, F) = ker(d^0)` as a `K`-vector space. -/
def CechH0 {K : Type*} [Field K] {I : Type*} (F : CoverPresheaf K I) : KSpace K where
  carrier := { s : CechC0 F // ∀ i j, cechD0 F s i j = 0 }
  instAddCommGroup :=
    letI : Zero { s : CechC0 F // ∀ i j, cechD0 F s i j = 0 } :=
      ⟨⟨fun _ => 0, fun i j => by
        unfold cechD0 at *
        have hL : (F.r2L i j).toFun 0 = 0 := by
          have h := (F.r2L i j).map_add 0 0
          rw [add_zero] at h
          exact add_left_cancel (by rw [add_zero]; exact h.symm)
        have hR : (F.r2R i j).toFun 0 = 0 := by
          have h := (F.r2R i j).map_add 0 0
          rw [add_zero] at h
          exact add_left_cancel (by rw [add_zero]; exact h.symm)
        rw [hR, hL, sub_zero]⟩⟩
    letI : Add { s : CechC0 F // ∀ i j, cechD0 F s i j = 0 } :=
      ⟨fun u v => ⟨fun i => u.1 i + v.1 i, fun i j => by
        unfold cechD0 at *
        rw [(F.r2R i j).map_add, (F.r2L i j).map_add, add_sub_add_comm, u.2 i j, v.2 i j,
          add_zero]⟩⟩
    letI : Neg { s : CechC0 F // ∀ i j, cechD0 F s i j = 0 } :=
      ⟨fun u => ⟨fun i => -u.1 i, fun i j => by
        unfold cechD0 at *
        have hnegL : (F.r2L i j).toFun (-u.1 i) = -(F.r2L i j).toFun (u.1 i) := by
          have h0 : (F.r2L i j).toFun 0 = 0 := by
            have h := (F.r2L i j).map_add 0 0
            rw [add_zero] at h
            exact add_left_cancel (by rw [add_zero]; exact h.symm)
          have h := (F.r2L i j).map_add (-u.1 i) (u.1 i)
          rw [neg_add_cancel, h0] at h
          exact eq_neg_of_add_eq_zero_left h.symm
        have hnegR : (F.r2R i j).toFun (-u.1 j) = -(F.r2R i j).toFun (u.1 j) := by
          have h0 : (F.r2R i j).toFun 0 = 0 := by
            have h := (F.r2R i j).map_add 0 0
            rw [add_zero] at h
            exact add_left_cancel (by rw [add_zero]; exact h.symm)
          have h := (F.r2R i j).map_add (-u.1 j) (u.1 j)
          rw [neg_add_cancel, h0] at h
          exact eq_neg_of_add_eq_zero_left h.symm
        have hu := u.2 i j
        rw [hnegR, hnegL, sub_neg_eq_add, add_comm, ← sub_eq_add_neg, ← neg_sub, hu, neg_zero]⟩⟩
    { zero := 0
      add := (· + ·)
      nsmul := nsmulRec
      neg := Neg.neg
      zsmul := zsmulRec
      add_assoc := fun u v w => Subtype.ext (funext fun i => add_assoc (u.1 i) (v.1 i) (w.1 i))
      zero_add := fun u => Subtype.ext (funext fun i => zero_add (u.1 i))
      add_zero := fun u => Subtype.ext (funext fun i => add_zero (u.1 i))
      neg_add_cancel := fun u => Subtype.ext (funext fun i => neg_add_cancel (u.1 i))
      add_comm := fun u v => Subtype.ext (funext fun i => add_comm (u.1 i) (v.1 i)) }
  smul a u := ⟨fun i => (F.sec1 i).smul a (u.1 i), fun i j => by
    unfold cechD0 at *
    rw [(F.r2R i j).map_smul, (F.r2L i j).map_smul]
    have hsmul_sub : ∀ x y : (F.sec2 i j).carrier,
        (F.sec2 i j).smul a x - (F.sec2 i j).smul a y = (F.sec2 i j).smul a (x - y) := fun x y => by
      have h := (F.sec2 i j).smul_add a (x - y) y
      rw [sub_add_cancel] at h
      exact (eq_sub_of_add_eq h.symm).symm
    have hsmul0 : (F.sec2 i j).smul a 0 = 0 := by
      have h := (F.sec2 i j).smul_add a 0 0
      rw [add_zero] at h
      exact add_left_cancel (by rw [add_zero]; exact h.symm)
    rw [hsmul_sub, u.2 i j, hsmul0]⟩
  one_smul u := Subtype.ext (funext fun i => (F.sec1 i).one_smul (u.1 i))
  mul_smul a b u := Subtype.ext (funext fun i => (F.sec1 i).mul_smul a b (u.1 i))
  smul_add a u v := Subtype.ext (funext fun i => (F.sec1 i).smul_add a (u.1 i) (v.1 i))
  add_smul a b u := Subtype.ext (funext fun i => (F.sec1 i).add_smul a b (u.1 i))

/-- Čech 1-cocycles `Z^1(U, F) = ker(d^1)`. -/
def CechZ1 {K : Type*} [Field K] {I : Type*} (F : CoverPresheaf K I) : Type _ :=
  { c : CechC1 F // ∀ i j k, cechD1 F c i j k = 0 }

/-- Cohomologous relation on Čech 1-cocycles: `c₁ ~ c₂` iff `c₁ - c₂ = d^0(s)`. -/
def cechSetoid {K : Type*} [Field K] {I : Type*} (F : CoverPresheaf K I) :
    Setoid (CechZ1 F) where
  r c₁ c₂ := ∃ s : CechC0 F, ∀ i j, c₁.1 i j - c₂.1 i j = cechD0 F s i j
  iseqv :=
    { refl := fun c => ⟨fun _ => 0, fun i j => by
        unfold cechD0 at *
        have hL : (F.r2L i j).toFun 0 = 0 := by
          have h := (F.r2L i j).map_add 0 0
          rw [add_zero] at h
          exact add_left_cancel (by rw [add_zero]; exact h.symm)
        have hR : (F.r2R i j).toFun 0 = 0 := by
          have h := (F.r2R i j).map_add 0 0
          rw [add_zero] at h
          exact add_left_cancel (by rw [add_zero]; exact h.symm)
        rw [sub_self, hR, hL, sub_zero]⟩
      symm := fun {c₁ c₂} ⟨s, hs⟩ => ⟨fun i => -s i, fun i j => by
        unfold cechD0 at *
        have hnegL : (F.r2L i j).toFun (-s i) = -(F.r2L i j).toFun (s i) := by
          have h0 : (F.r2L i j).toFun 0 = 0 := by
            have h := (F.r2L i j).map_add 0 0
            rw [add_zero] at h
            exact add_left_cancel (by rw [add_zero]; exact h.symm)
          have h := (F.r2L i j).map_add (-s i) (s i)
          rw [neg_add_cancel, h0] at h
          exact eq_neg_of_add_eq_zero_left h.symm
        have hnegR : (F.r2R i j).toFun (-s j) = -(F.r2R i j).toFun (s j) := by
          have h0 : (F.r2R i j).toFun 0 = 0 := by
            have h := (F.r2R i j).map_add 0 0
            rw [add_zero] at h
            exact add_left_cancel (by rw [add_zero]; exact h.symm)
          have h := (F.r2R i j).map_add (-s j) (s j)
          rw [neg_add_cancel, h0] at h
          exact eq_neg_of_add_eq_zero_left h.symm
        rw [hnegR, hnegL, ← neg_sub (c₁.1 i j), hs i j, neg_sub, sub_neg_eq_add, add_comm, sub_eq_add_neg]⟩
      trans := fun {c₁ c₂ c₃} ⟨s, hs⟩ ⟨t, ht⟩ => ⟨fun i => s i + t i, fun i j => by
        unfold cechD0 at *
        rw [(F.r2R i j).map_add, (F.r2L i j).map_add, add_sub_add_comm, ← hs i j, ← ht i j,
          sub_add_sub_cancel]⟩ }

/-- First Čech cohomology `H^1(U, F) = Z^1(U, F) / B^1(U, F)` as a `K`-vector space. -/
def CechH1 {K : Type*} [Field K] {I : Type*} (F : CoverPresheaf K I) : KSpace K where
  carrier := Quotient (cechSetoid F)
  instAddCommGroup :=
    let z0 : CechZ1 F := ⟨fun _ _ => 0, fun i j k => by
      unfold cechD1 at *
      have h01 : (F.r3_01 i j k).toFun 0 = 0 := by
        have h := (F.r3_01 i j k).map_add 0 0; rw [add_zero] at h
        exact add_left_cancel (by rw [add_zero]; exact h.symm)
      have h02 : (F.r3_02 i j k).toFun 0 = 0 := by
        have h := (F.r3_02 i j k).map_add 0 0; rw [add_zero] at h
        exact add_left_cancel (by rw [add_zero]; exact h.symm)
      have h12 : (F.r3_12 i j k).toFun 0 = 0 := by
        have h := (F.r3_12 i j k).map_add 0 0; rw [add_zero] at h
        exact add_left_cancel (by rw [add_zero]; exact h.symm)
      rw [h12, h02, h01, sub_zero, add_zero]⟩
    let zadd (x y : CechZ1 F) : CechZ1 F := ⟨fun i j => x.1 i j + y.1 i j, fun i j k => by
      unfold cechD1 at *
      rw [(F.r3_12 i j k).map_add, (F.r3_02 i j k).map_add, (F.r3_01 i j k).map_add,
        add_sub_add_comm, add_add_add_comm]
      have hx := x.2 i j k; have hy := y.2 i j k; unfold cechD1 at hx hy
      rw [hx, hy, add_zero]⟩
    let zneg (x : CechZ1 F) : CechZ1 F := ⟨fun i j => -x.1 i j, fun i j k => by
      unfold cechD1 at *
      have hneg : ∀ {V W : KSpace K} (g : KLin V W) (v : V.carrier),
          g.toFun (-v) = -g.toFun v := fun g v => by
        have h0 : g.toFun 0 = 0 := by
          have h := g.map_add 0 0; rw [add_zero] at h
          exact add_left_cancel (by rw [add_zero]; exact h.symm)
        have h := g.map_add (-v) v
        rw [neg_add_cancel, h0] at h
        exact eq_neg_of_add_eq_zero_left h.symm
      have hx := x.2 i j k; unfold cechD1 at hx
      have h3 : ∀ a b c : (F.sec3 i j k).carrier, -a - -b + -c = -(a - b + c) := fun a b c => by
        rw [neg_add, neg_sub, sub_neg_eq_add, add_comm (-a), sub_eq_add_neg]
      rw [hneg, hneg, hneg, h3, hx, neg_zero]⟩
    letI : Zero (Quotient (cechSetoid F)) := ⟨Quotient.mk (cechSetoid F) z0⟩
    letI : Add (Quotient (cechSetoid F)) :=
      ⟨Quotient.lift₂ (fun x y => Quotient.mk (cechSetoid F) (zadd x y)) (by
        intro x₁ y₁ x₂ y₂ ⟨s, hs⟩ ⟨t, ht⟩
        apply Quotient.sound
        refine ⟨fun i => s i + t i, fun i j => ?_⟩
        unfold cechD0 at *
        dsimp only [zadd]
        rw [add_sub_add_comm, hs i j, ht i j, (F.r2R i j).map_add, (F.r2L i j).map_add, add_sub_add_comm])⟩
    letI : Neg (Quotient (cechSetoid F)) :=
      ⟨Quotient.lift (fun x => Quotient.mk (cechSetoid F) (zneg x)) (by
        intro x₁ x₂ ⟨s, hs⟩
        apply Quotient.sound
        refine ⟨fun i => -s i, fun i j => ?_⟩
        unfold cechD0 at *
        have hneg : ∀ {V W : KSpace K} (g : KLin V W) (v : V.carrier),
            g.toFun (-v) = -g.toFun v := fun g v => by
          have h0 : g.toFun 0 = 0 := by
            have h := g.map_add 0 0; rw [add_zero] at h
            exact add_left_cancel (by rw [add_zero]; exact h.symm)
          have h := g.map_add (-v) v
          rw [neg_add_cancel, h0] at h
          exact eq_neg_of_add_eq_zero_left h.symm
        dsimp only [zneg]
        have h2 : ∀ a b : (F.sec2 i j).carrier, -a - -b = -(a - b) := fun a b => by
          rw [neg_sub, sub_neg_eq_add, add_comm, sub_eq_add_neg]
        rw [hneg, hneg, h2, h2, hs i j])⟩
    { zero := 0
      add := (· + ·)
      nsmul := nsmulRec
      neg := Neg.neg
      zsmul := zsmulRec
      add_assoc := fun a b c => by
        induction a using Quotient.ind with | _ x =>
        induction b using Quotient.ind with | _ y =>
        induction c using Quotient.ind with | _ z =>
        exact congrArg (Quotient.mk (cechSetoid F))
          (Subtype.ext (funext fun i => funext fun j => add_assoc (x.1 i j) (y.1 i j) (z.1 i j)))
      zero_add := fun a => by
        induction a using Quotient.ind with | _ x =>
        exact congrArg (Quotient.mk (cechSetoid F))
          (Subtype.ext (funext fun i => funext fun j => zero_add (x.1 i j)))
      add_zero := fun a => by
        induction a using Quotient.ind with | _ x =>
        exact congrArg (Quotient.mk (cechSetoid F))
          (Subtype.ext (funext fun i => funext fun j => add_zero (x.1 i j)))
      neg_add_cancel := fun a => by
        induction a using Quotient.ind with | _ x =>
        exact congrArg (Quotient.mk (cechSetoid F))
          (Subtype.ext (funext fun i => funext fun j => neg_add_cancel (x.1 i j)))
      add_comm := fun a b => by
        induction a using Quotient.ind with | _ x =>
        induction b using Quotient.ind with | _ y =>
        exact congrArg (Quotient.mk (cechSetoid F))
          (Subtype.ext (funext fun i => funext fun j => add_comm (x.1 i j) (y.1 i j))) }
  smul a :=
    Quotient.lift
      (fun x => Quotient.mk (cechSetoid F) ⟨fun i j => (F.sec2 i j).smul a (x.1 i j), fun i j k => by
        unfold cechD1 at *
        rw [(F.r3_12 i j k).map_smul, (F.r3_02 i j k).map_smul, (F.r3_01 i j k).map_smul]
        have hsub : ∀ u v : (F.sec3 i j k).carrier,
            (F.sec3 i j k).smul a u - (F.sec3 i j k).smul a v =
            (F.sec3 i j k).smul a (u - v) := fun u v => by
          have h := (F.sec3 i j k).smul_add a (u - v) v
          rw [sub_add_cancel] at h
          exact (eq_sub_of_add_eq h.symm).symm
        have h0 : (F.sec3 i j k).smul a 0 = 0 := by
          have h := (F.sec3 i j k).smul_add a 0 0; rw [add_zero] at h
          exact add_left_cancel (by rw [add_zero]; exact h.symm)
        have hx := x.2 i j k; unfold cechD1 at hx
        rw [hsub, ← (F.sec3 i j k).smul_add, hx, h0]⟩)
      (by
        intro x₁ x₂ ⟨s, hs⟩
        apply Quotient.sound
        refine ⟨fun i => (F.sec1 i).smul a (s i), fun i j => ?_⟩
        unfold cechD0 at *
        rw [(F.r2R i j).map_smul, (F.r2L i j).map_smul]
        have hsub : ∀ u v : (F.sec2 i j).carrier,
            (F.sec2 i j).smul a u - (F.sec2 i j).smul a v =
            (F.sec2 i j).smul a (u - v) := fun u v => by
          have h := (F.sec2 i j).smul_add a (u - v) v
          rw [sub_add_cancel] at h
          exact (eq_sub_of_add_eq h.symm).symm
        rw [hsub, hsub, hs i j])
  one_smul x := by
    induction x using Quotient.ind with | _ c =>
    exact congrArg (Quotient.mk (cechSetoid F))
      (Subtype.ext (funext fun i => funext fun j => (F.sec2 i j).one_smul (c.1 i j)))
  mul_smul a b x := by
    induction x using Quotient.ind with | _ c =>
    exact congrArg (Quotient.mk (cechSetoid F))
      (Subtype.ext (funext fun i => funext fun j => (F.sec2 i j).mul_smul a b (c.1 i j)))
  smul_add a x y := by
    induction x using Quotient.ind with | _ c₁ =>
    induction y using Quotient.ind with | _ c₂ =>
    exact congrArg (Quotient.mk (cechSetoid F))
      (Subtype.ext (funext fun i => funext fun j => (F.sec2 i j).smul_add a (c₁.1 i j) (c₂.1 i j)))
  add_smul a b x := by
    induction x using Quotient.ind with | _ c =>
    exact congrArg (Quotient.mk (cechSetoid F))
      (Subtype.ext (funext fun i => funext fun j => (F.sec2 i j).add_smul a b (c.1 i j)))

/-- Induced `K`-linear map `H^0(U, A) → H^0(U, B)`. -/
def cechH0Map {K : Type*} [Field K] {I : Type*} {A B : CoverPresheaf K I}
    (φ : CoverMap A B) : KLin (CechH0 A) (CechH0 B) where
  toFun u := ⟨fun i => (φ.f1 i).toFun (u.1 i), fun i j => by
    unfold cechD0 at *
    have hsub : ∀ x y : (A.sec2 i j).carrier,
        (φ.f2 i j).toFun (x - y) = (φ.f2 i j).toFun x - (φ.f2 i j).toFun y := fun x y => by
      have h := (φ.f2 i j).map_add (x - y) y
      rw [sub_add_cancel] at h
      exact eq_sub_of_add_eq h.symm
    have h0 : (φ.f2 i j).toFun 0 = 0 := by
      have h := (φ.f2 i j).map_add 0 0; rw [add_zero] at h
      exact add_left_cancel (by rw [add_zero]; exact h.symm)
    have hu := u.2 i j; unfold cechD0 at hu
    rw [← φ.comm_r2R, ← φ.comm_r2L, ← hsub, hu, h0]⟩
  map_add u v := Subtype.ext (funext fun i => (φ.f1 i).map_add (u.1 i) (v.1 i))
  map_smul a u := Subtype.ext (funext fun i => (φ.f1 i).map_smul a (u.1 i))

/-- Induced `K`-linear map `H^1(U, A) → H^1(U, B)`. -/
def cechH1Map {K : Type*} [Field K] {I : Type*} {A B : CoverPresheaf K I}
    (φ : CoverMap A B) : KLin (CechH1 A) (CechH1 B) where
  toFun :=
    Quotient.lift
      (fun c => Quotient.mk (cechSetoid B) ⟨fun i j => (φ.f2 i j).toFun (c.1 i j), fun i j k => by
        unfold cechD1 at *
        have hsub : ∀ x y : (A.sec3 i j k).carrier,
            (φ.f3 i j k).toFun (x - y) = (φ.f3 i j k).toFun x - (φ.f3 i j k).toFun y := fun x y => by
          have h := (φ.f3 i j k).map_add (x - y) y
          rw [sub_add_cancel] at h
          exact eq_sub_of_add_eq h.symm
        have h0 : (φ.f3 i j k).toFun 0 = 0 := by
          have h := (φ.f3 i j k).map_add 0 0; rw [add_zero] at h
          exact add_left_cancel (by rw [add_zero]; exact h.symm)
        have hc := c.2 i j k; unfold cechD1 at hc
        rw [← φ.comm_r3_12, ← φ.comm_r3_02, ← φ.comm_r3_01, ← hsub, ← (φ.f3 i j k).map_add,
          hc, h0]⟩)
      (by
        intro c₁ c₂ ⟨s, hs⟩
        apply Quotient.sound
        refine ⟨fun i => (φ.f1 i).toFun (s i), fun i j => ?_⟩
        unfold cechD0 at *
        have hsub : ∀ x y : (A.sec2 i j).carrier,
            (φ.f2 i j).toFun (x - y) = (φ.f2 i j).toFun x - (φ.f2 i j).toFun y := fun x y => by
          have h := (φ.f2 i j).map_add (x - y) y
          rw [sub_add_cancel] at h
          exact eq_sub_of_add_eq h.symm
        rw [← φ.comm_r2R, ← φ.comm_r2L, ← hsub, ← hsub, hs i j])
  map_add x y := by
    induction x using Quotient.ind with | _ c₁ =>
    induction y using Quotient.ind with | _ c₂ =>
    exact congrArg (Quotient.mk (cechSetoid B))
      (Subtype.ext (funext fun i => funext fun j => (φ.f2 i j).map_add (c₁.1 i j) (c₂.1 i j)))
  map_smul a x := by
    induction x using Quotient.ind with | _ c =>
    exact congrArg (Quotient.mk (cechSetoid B))
      (Subtype.ext (funext fun i => funext fun j => (φ.f2 i j).map_smul a (c.1 i j)))

/-- Specification of the explicit Čech connecting homomorphism `δ : H^0(U, C) → H^1(U, A)`:
    for any global section `c ∈ H^0(U, C)` and any local lift `σ : C^0(U, B)` with
    `π_i(σ_i) = c_i`, `δ(c)` is the cohomology class of the unique 1-cocycle `α ∈ Z^1(U, A)`
    satisfying `ι_{ij}(α_{ij}) = r2R(σ_j) - r2L(σ_i) = (d^0 σ)_{ij}`. -/
def IsCechConnecting {K : Type*} [Field K] {I : Type*}
    {A B C : CoverPresheaf K I} (ι : CoverMap A B) (π : CoverMap B C)
    (δ : KLin (CechH0 C) (CechH1 A)) : Prop :=
  ∀ (c : (CechH0 C).carrier) (σ : CechC0 B),
    (∀ i, (π.f1 i).toFun (σ i) = c.1 i) →
    ∃ α : CechZ1 A,
      (∀ i j, (ι.f2 i j).toFun (α.1 i j) = cechD0 B σ i j) ∧
      δ.toFun c = Quotient.mk (cechSetoid A) α

/-! ### 2. Type `B_ℓ` Orthogonal Lie Algebra `so_{2ℓ+1}(K)` and `α_2`-Parabolic Non-Splitting -/

/-- Sum of `f : Fin n → K` over `0, 1, ..., n - 1` via structural recursion on `n`. -/
def finSum {K : Type*} [Field K] : ∀ {n : ℕ}, (Fin n → K) → K
  | 0, _ => 0
  | n + 1, f => finSum (fun i : Fin n => f i.castSucc) + f (Fin.last n)

/-- Anti-diagonal mirror index `2ℓ - a` on `Fin (2ℓ + 1)`. -/
def mirrorIdx (l : ℕ) (a : Fin (2 * l + 1)) : Fin (2 * l + 1) :=
  ⟨2 * l - a.1, by omega⟩

/-- The orthogonal Lie algebra `so_{2ℓ+1}(K)` preserving the split anti-diagonal bilinear form
    `J_{a, b} = δ_{a + b, 2ℓ}`: matrices `M` with `M(a, b) + M(2ℓ - b, 2ℓ - a) = 0`. -/
def SoOdd (K : Type*) [Field K] (l : ℕ) : Type _ :=
  { M : Fin (2 * l + 1) → Fin (2 * l + 1) → K //
    ∀ a b : Fin (2 * l + 1), M a b + M (mirrorIdx l b) (mirrorIdx l a) = 0 }

/-- Matrix multiplication on `Fin n → Fin n → K`. -/
def matMul {K : Type*} [Field K] {n : ℕ}
    (A B : Fin n → Fin n → K) (a b : Fin n) : K :=
  finSum (fun c : Fin n => A a c * B c b)

/-- Lie bracket `[A, B] = A B - B A` on `(2ℓ+1) × (2ℓ+1)` matrices. -/
def matBracket {K : Type*} [Field K] {n : ℕ}
    (A B : Fin n → Fin n → K) (a b : Fin n) : K :=
  matMul A B a b - matMul B A a b

/-- The `α_2`-grading weight on basis indices `Fin (2ℓ + 1)` of type `B_ℓ` (`ℓ ≥ 2`):
    `+1` on `{0, 1}`, `0` on `{2, ..., 2ℓ - 2}`, `-1` on `{2ℓ - 1, 2ℓ}`. -/
def alpha2Weight (l : ℕ) (a : Fin (2 * l + 1)) : ℤ :=
  if a.1 < 2 then 1
  else if a.1 < 2 * l - 1 then 0
  else -1

/-- The graded piece `g_d ⊂ so_{2ℓ+1}(K)` of `α_2`-degree `d`. -/
def HasGrade {K : Type*} [Field K] {l : ℕ} (d : ℤ) (M : SoOdd K l) : Prop :=
  ∀ a b : Fin (2 * l + 1), alpha2Weight l a - alpha2Weight l b ≠ d → M.1 a b = 0

/-- Projection from `g/p` onto the 1-dimensional top quotient `g_{-2}`
    (keeps only entries of `α_2`-degree `-2`). -/
def projDegNeg2 {K : Type*} [Field K] {l : ℕ}
    (Z : Fin (2 * l + 1) → Fin (2 * l + 1) → K) :
    Fin (2 * l + 1) → Fin (2 * l + 1) → K :=
  fun a b => if alpha2Weight l a - alpha2Weight l b = -2 then Z a b else 0

/-- The lowest-root basis element `E_{-θ} ∈ g_{-2} ⊂ so_{2ℓ+1}(K)` for `ℓ ≥ 2`,
    with `(2ℓ - 1, 0)`-entry `1` and `(2ℓ, 1)`-entry `-1`. -/
def lowestRootVec (K : Type*) [Field K] (l : ℕ) (hl : 2 ≤ l) : SoOdd K l :=
  ⟨fun a b =>
    if a.1 = 2 * l - 1 ∧ b.1 = 0 then 1
    else if a.1 = 2 * l ∧ b.1 = 1 then -1
    else 0,
   fun a b => by
    dsimp only [mirrorIdx]
    by_cases h1 : a.1 = 2 * l - 1 ∧ b.1 = 0
    · have h2 : 2 * l - b.1 = 2 * l ∧ 2 * l - a.1 = 1 := by omega
      have h2' : ¬ (2 * l - b.1 = 2 * l - 1 ∧ 2 * l - a.1 = 0) := by omega
      rw [if_pos h1, if_neg h2', if_pos h2, add_neg_cancel]
    · rw [if_neg h1]
      by_cases h2 : a.1 = 2 * l ∧ b.1 = 1
      · have h1' : 2 * l - b.1 = 2 * l - 1 ∧ 2 * l - a.1 = 0 := by omega
        rw [if_pos h2, if_pos h1', neg_add_cancel]
      · have h1' : ¬ (2 * l - b.1 = 2 * l - 1 ∧ 2 * l - a.1 = 0) := by omega
        have h2' : ¬ (2 * l - b.1 = 2 * l ∧ 2 * l - a.1 = 1) := by omega
        rw [if_neg h2, if_neg h1', if_neg h2', add_zero]⟩

/-- A `p`-invariant lift of `E_{-θ} ∈ g_{-2}` in `g/p` (equivalently, the image of `E_{-θ}`
    under a `p`-module splitting `g_{-2} → g/p` of `0 → g_{-1} → g/p → g_{-2} → 0`):
    an element `Z ∈ so_{2ℓ+1}(K)` with `projDegNeg2 Z = E_{-θ}` whose adjoint bracket
    with every `P ∈ g_1 ⊂ p` vanishes modulo `p` (i.e., `projNeg [P, Z] = 0`). -/
def IsParabolicInvariantLift {K : Type*} [Field K] {l : ℕ} (hl : 2 ≤ l)
    (Z : SoOdd K l) : Prop :=
  projDegNeg2 Z.1 = (lowestRootVec K l hl).1 ∧
  ∀ P : SoOdd K l, HasGrade 1 P → ∀ a b : Fin (2 * l + 1),
    alpha2Weight l a - alpha2Weight l b < 0 → matBracket P.1 Z.1 a b = 0

/-! ### 3. Main Theorem -/

/-- Complete algebraic and cohomological resolution of the explicit Čech connecting
    morphism and cohomology vanishing for `T_X(-1)` on `X = G/P_2` of type `B_ℓ`:
    1. (Explicit Čech Connecting Morphism & 6-Term Exactness) For any short exact sequence
       of cover presheaves `0 → A →[ι] B →[π] C → 0` with local lifts on `U_i`, there exists
       a unique `K`-linear connecting map `δ : H^0(U, C) → H^1(U, A)` satisfying the explicit
       cocycle formula `δ(c) = [ι⁻¹(d^0 σ)]` for every local lift `σ` of `c`, and the induced
       6-term sequence `0 → H^0(A) → H^0(B) → H^0(C) →[δ] H^1(A) → H^1(B) → H^1(C)` is exact
       at every term.
    2. (Borel-Weil-Bott Criterion for `δ`) When `H^0(A) = 0`, `H^1(C) = 0`, `H^0(C) = K·c₀`,
       and `H^1(A) = K·a₀`, `δ(c₀) = 0` iff `c₀` lifts to `H^0(B)`, and `δ(c₀) ≠ 0` iff
       `δ` is a `K`-linear bijection iff `H^0(B) = 0` and `H^1(B) = 0`.
    3. (Type `B_ℓ` Contact Non-Splitting) For every `ℓ ≥ 2` and every field `K` with `2 ≠ 0`,
       `g_{-2} ⊂ so_{2ℓ+1}(K)` is 1-dimensional spanned by `E_{-θ}`, yet there is NO
       `p`-invariant lift of `E_{-θ}` in `g/p` (since `[g_1, E_{-θ}] ≠ 0` in `g_{-1}`).
    4. (Non-Vanishing of `δ` and Vanishing of `H^0(T_X(-1)), H^1(T_X(-1))`) Consequently,
       for any short exact sequence of cover presheaves in the BWB setting of (2) where a
       global lift of `c₀` in `H^0(B)` induces a `p`-invariant lift of `E_{-θ}` in `g/p`
       (as for `0 → s_1(-1) → T_X(-1) → s_2/s_1(-1) → 0` on `X = G/P_2` of type `B_ℓ`),
       the Čech connecting map `δ` is a bijection and `H^0(B) = 0`, `H^1(B) = 0`. -/
theorem main :
    (∀ (K : Type*) [Field K] (I : Type*) (A B C : CoverPresheaf K I)
      (ι : CoverMap A B) (π : CoverMap B C),
      ShortExactCover ι π →
      ∃ δ : KLin (CechH0 C) (CechH1 A),
        IsCechConnecting ι π δ ∧
        (∀ δ' : KLin (CechH0 C) (CechH1 A), IsCechConnecting ι π δ' →
          ∀ c, δ'.toFun c = δ.toFun c) ∧
        Function.Injective (cechH0Map ι).toFun ∧
        (∀ b, (cechH0Map π).toFun b = 0 ↔ ∃ a, (cechH0Map ι).toFun a = b) ∧
        (∀ c, δ.toFun c = 0 ↔ ∃ b, (cechH0Map π).toFun b = c) ∧
        (∀ a, (cechH1Map ι).toFun a = 0 ↔ ∃ c, δ.toFun c = a) ∧
        (∀ b, (cechH1Map π).toFun b = 0 ↔ ∃ a, (cechH1Map ι).toFun a = b)) ∧
    (∀ (K : Type*) [Field K] (I : Type*) (A B C : CoverPresheaf K I)
      (ι : CoverMap A B) (π : CoverMap B C) (δ : KLin (CechH0 C) (CechH1 A))
      (c₀ : (CechH0 C).carrier) (a₀ : (CechH1 A).carrier),
      ShortExactCover ι π →
      IsCechConnecting ι π δ →
      (∀ a : (CechH0 A).carrier, a = 0) →
      (∀ c : (CechH1 C).carrier, c = 0) →
      IsOneDim (CechH0 C) c₀ →
      IsOneDim (CechH1 A) a₀ →
      (δ.toFun c₀ = 0 ↔ ∃ b : (CechH0 B).carrier, (cechH0Map π).toFun b = c₀) ∧
      (δ.toFun c₀ ≠ 0 ↔ Function.Bijective δ.toFun) ∧
      (Function.Bijective δ.toFun ↔
        (∀ b : (CechH0 B).carrier, b = 0) ∧ (∀ b : (CechH1 B).carrier, b = 0))) ∧
    (∀ (K : Type*) [Field K] (l : ℕ) (hl : 2 ≤ l), (2 : K) ≠ 0 →
      HasGrade (-2) (lowestRootVec K l hl) ∧
      (∀ Z : SoOdd K l, HasGrade (-2) Z →
        ∃ c : K, ∀ a b, Z.1 a b = c * (lowestRootVec K l hl).1 a b) ∧
      (¬ ∃ Z : SoOdd K l, IsParabolicInvariantLift hl Z)) ∧
    (∀ (K : Type*) [Field K] (l : ℕ) (hl : 2 ≤ l), (2 : K) ≠ 0 →
      ∀ (I : Type*) (A B C : CoverPresheaf K I)
        (ι : CoverMap A B) (π : CoverMap B C) (δ : KLin (CechH0 C) (CechH1 A))
        (c₀ : (CechH0 C).carrier) (a₀ : (CechH1 A).carrier),
        ShortExactCover ι π →
        IsCechConnecting ι π δ →
        (∀ a : (CechH0 A).carrier, a = 0) →
        (∀ c : (CechH1 C).carrier, c = 0) →
        IsOneDim (CechH0 C) c₀ →
        IsOneDim (CechH1 A) a₀ →
        ((∃ b : (CechH0 B).carrier, (cechH0Map π).toFun b = c₀) →
          ∃ Z : SoOdd K l, IsParabolicInvariantLift hl Z) →
        Function.Bijective δ.toFun ∧
        (∀ b : (CechH0 B).carrier, b = 0) ∧
        (∀ b : (CechH1 B).carrier, b = 0)) := by
  sorry

end OMA.S_mo_298654
