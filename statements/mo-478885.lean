import Mathlib.Data.ZMod.Basic

namespace OMA.S_mo_478885

/-! ### 1. The `p`-adic Integers `ℤ_p`, `p`-adic Modules, and Localization `M[1/p]` -/

/-- Transition ring homomorphism `ℤ/p^{s+1}ℤ → ℤ/p^sℤ`. -/
def zmodProj (p s : ℕ) : ZMod (p ^ (s + 1)) →+* ZMod (p ^ s) :=
  ZMod.castHom (pow_dvd_pow p (Nat.le_succ s)) (ZMod (p ^ s))

/-- The ring of `p`-adic integers `ℤ_p = lim_s ℤ/p^sℤ` as compatible sequences. -/
def PadicInt (p : ℕ) : Type :=
  { a : ∀ s : ℕ, ZMod (p ^ s) // ∀ s : ℕ, zmodProj p s (a (s + 1)) = a s }

instance padicIntCommRing (p : ℕ) : CommRing (PadicInt p) :=
  letI : Zero (PadicInt p) := ⟨⟨fun _ => 0, fun _ => map_zero _⟩⟩
  letI : One (PadicInt p) := ⟨⟨fun _ => 1, fun _ => map_one _⟩⟩
  letI : Add (PadicInt p) :=
    ⟨fun a b => ⟨fun s => a.1 s + b.1 s, fun s => by rw [map_add, a.2 s, b.2 s]⟩⟩
  letI : Neg (PadicInt p) :=
    ⟨fun a => ⟨fun s => -a.1 s, fun s => by rw [map_neg, a.2 s]⟩⟩
  letI : Mul (PadicInt p) :=
    ⟨fun a b => ⟨fun s => a.1 s * b.1 s, fun s => by rw [map_mul, a.2 s, b.2 s]⟩⟩
  { zero := 0
    one := 1
    add := (· + ·)
    neg := Neg.neg
    mul := (· * ·)
    sub := fun a b => ⟨fun s => a.1 s - b.1 s, fun s => by rw [map_sub, a.2 s, b.2 s]⟩
    sub_eq_add_neg := fun a b => Subtype.ext (funext fun s => sub_eq_add_neg (a.1 s) (b.1 s))
    nsmul := nsmulRec
    zsmul := zsmulRec
    npow := npowRec
    natCast := fun n => ⟨fun _ => (n : ZMod _), fun _ => map_natCast _ n⟩
    natCast_zero := Subtype.ext (funext fun _ => Nat.cast_zero)
    natCast_succ := fun n => Subtype.ext (funext fun _ => Nat.cast_succ n)
    intCast := fun z => ⟨fun _ => (z : ZMod _), fun _ => map_intCast _ z⟩
    intCast_ofNat := fun n => Subtype.ext (funext fun _ => Int.cast_natCast n)
    intCast_negSucc := fun n => Subtype.ext (funext fun _ => Int.cast_negSucc n)
    add_assoc := fun a b c => Subtype.ext (funext fun s => add_assoc (a.1 s) (b.1 s) (c.1 s))
    zero_add := fun a => Subtype.ext (funext fun s => zero_add (a.1 s))
    add_zero := fun a => Subtype.ext (funext fun s => add_zero (a.1 s))
    neg_add_cancel := fun a => Subtype.ext (funext fun s => neg_add_cancel (a.1 s))
    add_comm := fun a b => Subtype.ext (funext fun s => add_comm (a.1 s) (b.1 s))
    left_distrib := fun a b c => Subtype.ext (funext fun s => left_distrib (a.1 s) (b.1 s) (c.1 s))
    right_distrib := fun a b c => Subtype.ext (funext fun s => right_distrib (a.1 s) (b.1 s) (c.1 s))
    zero_mul := fun a => Subtype.ext (funext fun s => zero_mul (a.1 s))
    mul_zero := fun a => Subtype.ext (funext fun s => mul_zero (a.1 s))
    mul_assoc := fun a b c => Subtype.ext (funext fun s => mul_assoc (a.1 s) (b.1 s) (c.1 s))
    one_mul := fun a => Subtype.ext (funext fun s => one_mul (a.1 s))
    mul_one := fun a => Subtype.ext (funext fun s => mul_one (a.1 s))
    mul_comm := fun a b => Subtype.ext (funext fun s => mul_comm (a.1 s) (b.1 s)) }

/-- The element `p^k` in `ℤ_p`. -/
def pPow (p k : ℕ) : PadicInt p :=
  ((p ^ k : ℕ) : PadicInt p)

/-- A bundled `ℤ_p`-module. -/
structure PadicMod (p : ℕ) where
  carrier : Type*
  instAddCommGroup : AddCommGroup carrier
  smul : PadicInt p → carrier → carrier
  one_smul : ∀ x, smul 1 x = x
  mul_smul : ∀ r s x, smul (r * s) x = smul r (smul s x)
  smul_add : ∀ r x y, smul r (x + y) = smul r x + smul r y
  add_smul : ∀ r s x, smul (r + s) x = smul r x + smul s x

instance padicModAddCommGroup {p : ℕ} (M : PadicMod p) : AddCommGroup M.carrier :=
  M.instAddCommGroup

/-- A `ℤ_p`-linear homomorphism between `ℤ_p`-modules. -/
structure PadicHom {p : ℕ} (M N : PadicMod p) where
  toAddHom : M.carrier →+ N.carrier
  map_smul : ∀ r x, toAddHom (M.smul r x) = N.smul r (toAddHom x)

/-- Exactness of `A → B → C` at `B`. -/
def ExactAt {p : ℕ} {A B C : PadicMod p} (f : PadicHom A B) (g : PadicHom B C) : Prop :=
  ∀ b : B.carrier, g.toAddHom b = 0 ↔ ∃ a : A.carrier, f.toAddHom a = b

/-- A `ℤ_p`-module is `p`-power torsion if every element is killed by some `p^k`. -/
def IsPPowerTorsion {p : ℕ} (M : PadicMod p) : Prop :=
  ∀ x : M.carrier, ∃ k : ℕ, M.smul (pPow p k) x = 0

/-- The zero `ℤ_p`-module. -/
def zeroPadicMod (p : ℕ) : PadicMod p where
  carrier := PUnit
  instAddCommGroup :=
    letI : Zero PUnit := ⟨PUnit.unit⟩
    letI : Add PUnit := ⟨fun _ _ => PUnit.unit⟩
    letI : Neg PUnit := ⟨fun _ => PUnit.unit⟩
    { add := (· + ·)
      add_assoc := fun _ _ _ => rfl
      zero := 0
      zero_add := fun _ => rfl
      add_zero := fun _ => rfl
      nsmul := nsmulRec
      neg := Neg.neg
      zsmul := zsmulRec
      neg_add_cancel := fun _ => rfl
      add_comm := fun _ _ => rfl }
  smul _ _ := PUnit.unit
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl

/-- `ℤ/pℤ` as a `p`-power torsion `ℤ_p`-module via projection `ℤ_p → ℤ/pℤ`. -/
def zmodPadicMod (p : ℕ) : PadicMod p where
  carrier := ZMod p
  instAddCommGroup := inferInstance
  smul r x := ZMod.castHom (by rw [pow_one]) (ZMod p) (r.1 1) * x
  one_smul x := by
    change ZMod.castHom (by rw [pow_one]) (ZMod p) 1 * x = x
    rw [map_one, one_mul]
  mul_smul r s x := by
    change ZMod.castHom (by rw [pow_one]) (ZMod p) (r.1 1 * s.1 1) * x = _
    rw [map_mul, mul_assoc]
  smul_add r x y := mul_add _ x y
  add_smul r s x := by
    change ZMod.castHom (by rw [pow_one]) (ZMod p) (r.1 1 + s.1 1) * x = _
    rw [map_add, add_mul]

/-- The zero `ℤ_p`-homomorphism `0 → M`. -/
def zeroToPadicHom {p : ℕ} (M : PadicMod p) : PadicHom (zeroPadicMod p) M where
  toAddHom :=
    { toFun := fun _ => 0
      map_zero' := rfl
      map_add' := fun _ _ => (add_zero (0 : M.carrier)).symm }
  map_smul r _ := by
    show (0 : M.carrier) = M.smul r 0
    have h := M.smul_add r 0 0
    rw [add_zero] at h
    exact (add_left_cancel (by rw [add_zero]; exact h.symm)).symm

/-- The identity `ℤ_p`-homomorphism `M → M`. -/
def idPadicHom {p : ℕ} (M : PadicMod p) : PadicHom M M where
  toAddHom := AddMonoidHom.id M.carrier
  map_smul _ _ := rfl

/-- Equivalence relation defining the localization `M[1/p] = M ⊗_{ℤ_p} ℚ_p`. -/
def locPSetoid {p : ℕ} (M : PadicMod p) : Setoid (M.carrier × ℕ) where
  r x y := ∃ m : ℕ, M.smul (pPow p (m + y.2)) x.1 = M.smul (pPow p (m + x.2)) y.1
  iseqv :=
    { refl := fun _ => ⟨0, rfl⟩
      symm := fun ⟨m, hm⟩ => ⟨m, hm.symm⟩
      trans := fun {x y z} ⟨m₁, h₁⟩ ⟨m₂, h₂⟩ =>
        ⟨m₁ + m₂ + y.2, by
          have hp_mul : ∀ a b : ℕ, pPow p (a + b) = pPow p a * pPow p b := fun a b => by
            unfold pPow
            rw [pow_add, Nat.cast_mul]
          calc M.smul (pPow p (m₁ + m₂ + y.2 + z.2)) x.1
              = M.smul (pPow p (m₂ + z.2)) (M.smul (pPow p (m₁ + y.2)) x.1) := by
                  rw [← M.mul_smul, ← hp_mul]
                  congr 2; omega
            _ = M.smul (pPow p (m₂ + z.2)) (M.smul (pPow p (m₁ + x.2)) y.1) := by rw [h₁]
            _ = M.smul (pPow p (m₁ + x.2)) (M.smul (pPow p (m₂ + z.2)) y.1) := by
                  rw [← M.mul_smul, ← M.mul_smul, mul_comm]
            _ = M.smul (pPow p (m₁ + x.2)) (M.smul (pPow p (m₂ + y.2)) z.1) := by rw [h₂]
            _ = M.smul (pPow p (m₁ + m₂ + y.2 + x.2)) z.1 := by
                  rw [← M.mul_smul, ← hp_mul]
                  congr 2; omega⟩ }

/-- The localization `M[1/p] = M ⊗_{ℤ_p} ℚ_p` of a `ℤ_p`-module. -/
def locP {p : ℕ} (M : PadicMod p) : PadicMod p where
  carrier := Quotient (locPSetoid M)
  instAddCommGroup :=
    letI : Zero (Quotient (locPSetoid M)) := ⟨Quotient.mk (locPSetoid M) (0, 0)⟩
    letI : Add (Quotient (locPSetoid M)) :=
      ⟨Quotient.lift₂
        (fun x y => Quotient.mk (locPSetoid M)
          (M.smul (pPow p y.2) x.1 + M.smul (pPow p x.2) y.1, x.2 + y.2))
        (fun x₁ y₁ x₂ y₂ ⟨m₁, hx⟩ ⟨m₂, hy⟩ => Quotient.sound
          ⟨m₁ + m₂, by
            have hp_mul : ∀ a b : ℕ, pPow p (a + b) = pPow p a * pPow p b := fun a b => by
              unfold pPow; rw [pow_add, Nat.cast_mul]
            dsimp only
            rw [M.smul_add, M.smul_add]
            have h1 : M.smul (pPow p (m₁ + m₂ + (x₂.2 + y₂.2))) (M.smul (pPow p y₁.2) x₁.1) =
                M.smul (pPow p (m₁ + m₂ + (x₁.2 + y₁.2))) (M.smul (pPow p y₂.2) x₂.1) := by
              calc M.smul (pPow p (m₁ + m₂ + (x₂.2 + y₂.2))) (M.smul (pPow p y₁.2) x₁.1)
                  = M.smul (pPow p (m₂ + y₁.2 + y₂.2)) (M.smul (pPow p (m₁ + x₂.2)) x₁.1) := by
                      rw [← M.mul_smul, ← M.mul_smul, ← hp_mul, ← hp_mul]
                      congr 2; omega
                _ = M.smul (pPow p (m₂ + y₁.2 + y₂.2)) (M.smul (pPow p (m₁ + x₁.2)) x₂.1) := by
                      rw [hx]
                _ = M.smul (pPow p (m₁ + m₂ + (x₁.2 + y₁.2))) (M.smul (pPow p y₂.2) x₂.1) := by
                      rw [← M.mul_smul, ← M.mul_smul, ← hp_mul, ← hp_mul]
                      congr 2; omega
            have h2 : M.smul (pPow p (m₁ + m₂ + (x₂.2 + y₂.2))) (M.smul (pPow p x₁.2) y₁.1) =
                M.smul (pPow p (m₁ + m₂ + (x₁.2 + y₁.2))) (M.smul (pPow p x₂.2) y₂.1) := by
              calc M.smul (pPow p (m₁ + m₂ + (x₂.2 + y₂.2))) (M.smul (pPow p x₁.2) y₁.1)
                  = M.smul (pPow p (m₁ + x₁.2 + x₂.2)) (M.smul (pPow p (m₂ + y₂.2)) y₁.1) := by
                      rw [← M.mul_smul, ← M.mul_smul, ← hp_mul, ← hp_mul]
                      congr 2; omega
                _ = M.smul (pPow p (m₁ + x₁.2 + x₂.2)) (M.smul (pPow p (m₂ + y₁.2)) y₂.1) := by
                      rw [hy]
                _ = M.smul (pPow p (m₁ + m₂ + (x₁.2 + y₁.2))) (M.smul (pPow p x₂.2) y₂.1) := by
                      rw [← M.mul_smul, ← M.mul_smul, ← hp_mul, ← hp_mul]
                      congr 2; omega
            rw [h1, h2]⟩)⟩
    letI : Neg (Quotient (locPSetoid M)) :=
      ⟨Quotient.lift (fun x => Quotient.mk (locPSetoid M) (-x.1, x.2))
        (fun x y ⟨m, hxy⟩ => Quotient.sound ⟨m, by
          have hneg : ∀ (r : PadicInt p) (a : M.carrier), M.smul r (-a) = -M.smul r a := by
            intro r a
            have h0 : M.smul r 0 = 0 := by
              have h := M.smul_add r 0 0
              rw [add_zero] at h
              exact add_left_cancel (by rw [add_zero]; exact h.symm)
            have h := M.smul_add r a (-a)
            rw [add_neg_cancel, h0] at h
            exact eq_neg_of_add_eq_zero_right h.symm
          dsimp only
          rw [hneg, hneg, hxy]⟩)⟩
    { zero := 0
      add := (· + ·)
      nsmul := nsmulRec
      neg := Neg.neg
      zsmul := zsmulRec
      add_assoc := fun a b c => by
        induction a using Quotient.ind with | _ x =>
        induction b using Quotient.ind with | _ y =>
        induction c using Quotient.ind with | _ z =>
        apply Quotient.sound
        refine ⟨0, ?_⟩
        have hp_mul : ∀ u v : ℕ, pPow p (u + v) = pPow p u * pPow p v := fun u v => by
          unfold pPow; rw [pow_add, Nat.cast_mul]
        dsimp only
        rw [M.smul_add, M.smul_add, M.smul_add, M.smul_add, M.smul_add, M.smul_add, add_assoc]
        congr 1
        · rw [← M.mul_smul, ← M.mul_smul, ← M.mul_smul, ← hp_mul, ← hp_mul, ← hp_mul]
          congr 2; omega
        · congr 1
          · rw [← M.mul_smul, ← M.mul_smul, ← M.mul_smul, ← M.mul_smul,
              ← hp_mul, ← hp_mul, ← hp_mul, ← hp_mul]
            congr 2; omega
          · rw [← M.mul_smul, ← M.mul_smul, ← M.mul_smul, ← hp_mul, ← hp_mul, ← hp_mul]
            congr 2; omega
      zero_add := fun a => by
        induction a using Quotient.ind with | _ x =>
        apply Quotient.sound
        refine ⟨0, ?_⟩
        have h0 : ∀ r : PadicInt p, M.smul r 0 = 0 := fun r => by
          have h := M.smul_add r 0 0
          rw [add_zero] at h
          exact add_left_cancel (by rw [add_zero]; exact h.symm)
        have hp0 : pPow p 0 = 1 := by unfold pPow; simp
        dsimp only
        rw [h0, hp0, M.one_smul, zero_add, Nat.zero_add, zero_add]
      add_zero := fun a => by
        induction a using Quotient.ind with | _ x =>
        apply Quotient.sound
        refine ⟨0, ?_⟩
        have h0 : ∀ r : PadicInt p, M.smul r 0 = 0 := fun r => by
          have h := M.smul_add r 0 0
          rw [add_zero] at h
          exact add_left_cancel (by rw [add_zero]; exact h.symm)
        have hp0 : pPow p 0 = 1 := by unfold pPow; simp
        dsimp only
        rw [h0, add_zero, hp0, M.one_smul, Nat.add_zero]
      neg_add_cancel := fun a => by
        induction a using Quotient.ind with | _ x =>
        apply Quotient.sound
        refine ⟨0, ?_⟩
        have h0 : ∀ r : PadicInt p, M.smul r 0 = 0 := fun r => by
          have h := M.smul_add r 0 0
          rw [add_zero] at h
          exact add_left_cancel (by rw [add_zero]; exact h.symm)
        have hneg : ∀ (r : PadicInt p) (m : M.carrier), M.smul r (-m) = -M.smul r m := fun r m => by
          have h := M.smul_add r m (-m)
          rw [add_neg_cancel, h0] at h
          exact eq_neg_of_add_eq_zero_right h.symm
        dsimp only
        rw [hneg, neg_add_cancel, h0, h0]
      add_comm := fun a b => by
        induction a using Quotient.ind with | _ x =>
        induction b using Quotient.ind with | _ y =>
        apply Quotient.sound
        refine ⟨0, ?_⟩
        dsimp only
        rw [add_comm (M.smul (pPow p y.2) x.1), Nat.add_comm x.2 y.2] }
  smul r := Quotient.lift (fun x => Quotient.mk (locPSetoid M) (M.smul r x.1, x.2))
    (fun x y ⟨m, hxy⟩ => Quotient.sound ⟨m, by
      dsimp only
      rw [← M.mul_smul, ← M.mul_smul, mul_comm (pPow p (m + y.2)) r,
        mul_comm (pPow p (m + x.2)) r, M.mul_smul, M.mul_smul, hxy]⟩)
  one_smul a := by
    induction a using Quotient.ind with | _ x =>
    exact congrArg (Quotient.mk (locPSetoid M)) (Prod.ext (M.one_smul x.1) rfl)
  mul_smul r s a := by
    induction a using Quotient.ind with | _ x =>
    exact congrArg (Quotient.mk (locPSetoid M)) (Prod.ext (M.mul_smul r s x.1) rfl)
  smul_add r a b := by
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    apply congrArg (Quotient.mk (locPSetoid M))
    refine Prod.ext ?_ rfl
    dsimp only
    rw [M.smul_add, ← M.mul_smul, ← M.mul_smul, mul_comm r (pPow p y.2),
      mul_comm r (pPow p x.2), M.mul_smul, M.mul_smul]
  add_smul r s a := by
    induction a using Quotient.ind with | _ x =>
    apply Quotient.sound
    refine ⟨0, ?_⟩
    have hp_mul : ∀ u v : ℕ, pPow p (u + v) = pPow p u * pPow p v := fun u v => by
      unfold pPow; rw [pow_add, Nat.cast_mul]
    dsimp only
    rw [M.add_smul, M.smul_add, M.smul_add]
    congr 1
    · rw [← M.mul_smul, ← M.mul_smul, ← M.mul_smul, ← hp_mul]
      congr 3; omega
    · rw [← M.mul_smul, ← M.mul_smul, ← M.mul_smul, ← hp_mul]
      congr 3; omega

/-- Functorial action of localization `(-)[1/p]` on `ℤ_p`-homomorphisms. -/
def locPMap {p : ℕ} {M N : PadicMod p} (f : PadicHom M N) : PadicHom (locP M) (locP N) where
  toAddHom :=
    { toFun := Quotient.lift (fun x => Quotient.mk (locPSetoid N) (f.toAddHom x.1, x.2))
        (fun x y ⟨m, hxy⟩ => Quotient.sound ⟨m, by
          dsimp only
          rw [← f.map_smul, ← f.map_smul, hxy]⟩)
      map_zero' := congrArg (Quotient.mk (locPSetoid N)) (Prod.ext (map_zero f.toAddHom) rfl)
      map_add' := fun a b => by
        induction a using Quotient.ind with | _ x =>
        induction b using Quotient.ind with | _ y =>
        apply congrArg (Quotient.mk (locPSetoid N))
        exact Prod.ext (by dsimp only; rw [map_add, f.map_smul, f.map_smul]) rfl }
  map_smul r a := by
    induction a using Quotient.ind with | _ x =>
    exact congrArg (Quotient.mk (locPSetoid N)) (Prod.ext (f.map_smul r x.1) rfl)

/-! ### 2. Inverse Systems of `ℤ/p^sℤ`-Modules and Finite-Rank Künneth Comparison -/

/-- A `ℤ/p^sℤ`-module at level `s`. -/
structure LevelMod (p s : ℕ) where
  carrier : Type*
  instAddCommGroup : AddCommGroup carrier
  smul : ZMod (p ^ s) → carrier → carrier
  one_smul : ∀ x, smul 1 x = x
  mul_smul : ∀ r t x, smul (r * t) x = smul r (smul t x)
  smul_add : ∀ r x y, smul r (x + y) = smul r x + smul r y
  add_smul : ∀ r t x, smul (r + t) x = smul r x + smul t x

instance levelModAddCommGroup {p s : ℕ} (M : LevelMod p s) : AddCommGroup M.carrier :=
  M.instAddCommGroup

/-- An inverse system `{M_s}_{s ≥ 0}` of `ℤ/p^sℤ`-modules with compatible transition maps. -/
structure ModSys (p : ℕ) where
  obj : ∀ s : ℕ, LevelMod p s
  proj : ∀ s : ℕ, (obj (s + 1)).carrier →+ (obj s).carrier
  proj_smul : ∀ s r x, proj s ((obj (s + 1)).smul r x) = (obj s).smul (zmodProj p s r) (proj s x)

/-- The inverse limit `lim_s M_s` as a `ℤ_p`-module. -/
def invLim {p : ℕ} (M : ModSys p) : PadicMod p where
  carrier := { x : ∀ s : ℕ, (M.obj s).carrier // ∀ s : ℕ, M.proj s (x (s + 1)) = x s }
  instAddCommGroup :=
    letI : Zero { x : ∀ s : ℕ, (M.obj s).carrier // ∀ s : ℕ, M.proj s (x (s + 1)) = x s } :=
      ⟨⟨fun _ => 0, fun _ => map_zero _⟩⟩
    letI : Add { x : ∀ s : ℕ, (M.obj s).carrier // ∀ s : ℕ, M.proj s (x (s + 1)) = x s } :=
      ⟨fun x y => ⟨fun s => x.1 s + y.1 s, fun s => by rw [map_add, x.2 s, y.2 s]⟩⟩
    letI : Neg { x : ∀ s : ℕ, (M.obj s).carrier // ∀ s : ℕ, M.proj s (x (s + 1)) = x s } :=
      ⟨fun x => ⟨fun s => -x.1 s, fun s => by rw [map_neg, x.2 s]⟩⟩
    { zero := 0
      add := (· + ·)
      nsmul := nsmulRec
      neg := Neg.neg
      zsmul := zsmulRec
      add_assoc := fun x y z => Subtype.ext (funext fun s => add_assoc (x.1 s) (y.1 s) (z.1 s))
      zero_add := fun x => Subtype.ext (funext fun s => zero_add (x.1 s))
      add_zero := fun x => Subtype.ext (funext fun s => add_zero (x.1 s))
      neg_add_cancel := fun x => Subtype.ext (funext fun s => neg_add_cancel (x.1 s))
      add_comm := fun x y => Subtype.ext (funext fun s => add_comm (x.1 s) (y.1 s)) }
  smul r x := ⟨fun s => (M.obj s).smul (r.1 s) (x.1 s), fun s => by
    rw [M.proj_smul, r.2 s, x.2 s]⟩
  one_smul x := Subtype.ext (funext fun s => (M.obj s).one_smul (x.1 s))
  mul_smul r t x := Subtype.ext (funext fun s => (M.obj s).mul_smul (r.1 s) (t.1 s) (x.1 s))
  smul_add r x y := Subtype.ext (funext fun s => (M.obj s).smul_add (r.1 s) (x.1 s) (y.1 s))
  add_smul r t x := Subtype.ext (funext fun s => (M.obj s).add_smul (r.1 s) (t.1 s) (x.1 s))

/-- Finite direct sum `⨁_{i=0}^n (invLim (N (n - i)))^{d i}` as a `ℤ_p`-module,
    modeling `⨁_{i+j=n} (R^i f_* ℤ_p) ⊗_{ℤ_p} (R^j g_* ℤ_p)` when `R^i f_* ℤ/p^sℤ ≅ (ℤ/p^sℤ)^{d i}`. -/
def gradedFreeSum {p : ℕ} (n : ℕ) (d : ℕ → ℕ) (N : ℕ → ModSys p) : PadicMod p where
  carrier := ∀ i : Fin (n + 1), Fin (d i.1) → (invLim (N (n - i.1))).carrier
  instAddCommGroup :=
    letI : Zero (∀ i : Fin (n + 1), Fin (d i.1) → (invLim (N (n - i.1))).carrier) :=
      ⟨fun _ _ => 0⟩
    letI : Add (∀ i : Fin (n + 1), Fin (d i.1) → (invLim (N (n - i.1))).carrier) :=
      ⟨fun u v i j => u i j + v i j⟩
    letI : Neg (∀ i : Fin (n + 1), Fin (d i.1) → (invLim (N (n - i.1))).carrier) :=
      ⟨fun u i j => -u i j⟩
    { zero := 0
      add := (· + ·)
      nsmul := nsmulRec
      neg := Neg.neg
      zsmul := zsmulRec
      add_assoc := fun u v w => funext fun i => funext fun j => add_assoc (u i j) (v i j) (w i j)
      zero_add := fun u => funext fun i => funext fun j => zero_add (u i j)
      add_zero := fun u => funext fun i => funext fun j => add_zero (u i j)
      neg_add_cancel := fun u => funext fun i => funext fun j => neg_add_cancel (u i j)
      add_comm := fun u v => funext fun i => funext fun j => add_comm (u i j) (v i j) }
  smul r u i j := (invLim (N (n - i.1))).smul r (u i j)
  one_smul u := funext fun i => funext fun j => (invLim (N (n - i.1))).one_smul (u i j)
  mul_smul r t u := funext fun i => funext fun j => (invLim (N (n - i.1))).mul_smul r t (u i j)
  smul_add r u v := funext fun i => funext fun j => (invLim (N (n - i.1))).smul_add r (u i j) (v i j)
  add_smul r t u := funext fun i => funext fun j => (invLim (N (n - i.1))).add_smul r t (u i j)

/-- A compatible system of levelwise Künneth homomorphisms
    `κ_s : ⨁_{i=0}^n (N_{n-i, s})^{d_i} → P_s` (modeling Milne VI.8.5 at each level `ℤ/p^sℤ`). -/
structure LevelKunneth {p : ℕ} (n : ℕ) (d : ℕ → ℕ) (N : ℕ → ModSys p) (P : ModSys p) where
  κ : ∀ s : ℕ, (∀ i : Fin (n + 1), Fin (d i.1) → ((N (n - i.1)).obj s).carrier) →
    (P.obj s).carrier
  map_zero : ∀ s, κ s (fun _ _ => 0) = 0
  map_add : ∀ s u v, κ s (fun i j => u i j + v i j) = κ s u + κ s v
  map_smul : ∀ s r u,
    κ s (fun i j => ((N (n - i.1)).obj s).smul r (u i j)) = (P.obj s).smul r (κ s u)
  compat : ∀ s u,
    P.proj s (κ (s + 1) u) = κ s (fun i j => (N (n - i.1)).proj s (u i j))

/-- The induced `ℤ_p`-linear Künneth homomorphism on inverse limits. -/
def kunnethLim {p : ℕ} {n : ℕ} {d : ℕ → ℕ} {N : ℕ → ModSys p} {P : ModSys p}
    (K : LevelKunneth n d N P) :
    PadicHom (gradedFreeSum n d N) (invLim P) where
  toAddHom :=
    { toFun := fun u => ⟨fun s => K.κ s (fun i j => (u i j).1 s), fun s => by
        rw [K.compat s]
        congr 1
        funext i j
        exact (u i j).2 s⟩
      map_zero' := Subtype.ext (funext fun s => K.map_zero s)
      map_add' := fun u v => Subtype.ext (funext fun s => K.map_add s _ _) }
  map_smul r u := Subtype.ext (funext fun s => K.map_smul s (r.1 s) _)

/-! ### 3. Infinite-Rank Flat Counterexample (`Finsupp(ℕ, ℤ/p^sℤ)`) -/

/-- Finitely supported sequences `ℕ → ℤ/p^sℤ` (free `ℤ/p^sℤ`-module of countably infinite rank). -/
def InfFree (p s : ℕ) : Type :=
  { f : ℕ → ZMod (p ^ s) // ∃ B : ℕ, ∀ i : ℕ, B ≤ i → f i = 0 }

/-- Inverse limit `lim_s (⨁_{k ∈ ℕ} ℤ/p^sℤ)`. -/
def InfFreeLim (p : ℕ) : Type :=
  { u : ∀ s : ℕ, InfFree p s // ∀ s i, zmodProj p s ((u (s + 1)).1 i) = (u s).1 i }

/-- Finitely supported matrices `ℕ × ℕ → ℤ/p^sℤ`, modeling `(⨁_ℕ ℤ/p^sℤ) ⊗_{ℤ/p^sℤ} (⨁_ℕ ℤ/p^sℤ)`. -/
def InfFreeSq (p s : ℕ) : Type :=
  { F : ℕ → ℕ → ZMod (p ^ s) // ∃ B : ℕ, ∀ i j : ℕ, B ≤ i ∨ B ≤ j → F i j = 0 }

/-- Inverse limit `lim_s ((⨁_ℕ ℤ/p^sℤ) ⊗_{ℤ/p^sℤ} (⨁_ℕ ℤ/p^sℤ))`. -/
def InfFreeSqLim (p : ℕ) : Type :=
  { F : ∀ s : ℕ, InfFreeSq p s // ∀ s i j, zmodProj p s ((F (s + 1)).1 i j) = (F s).1 i j }

/-- Evaluation of a finite sum of pure tensors `∑_r u_r ⊗ v_r` in `InfFreeSqLim p`. -/
def evalTensorList (p : ℕ) (L : List (InfFreeLim p × InfFreeLim p)) : InfFreeSqLim p :=
  ⟨fun s =>
    ⟨fun i j => (L.map fun uv => (uv.1.1 s).1 i * (uv.2.1 s).1 j).sum, by
      induction L with
      | nil => exact ⟨0, fun _ _ _ => rfl⟩
      | cons uv rest ih =>
        rcases ih with ⟨B, hB⟩
        rcases (uv.1.1 s).2 with ⟨B₁, hB₁⟩
        rcases (uv.2.1 s).2 with ⟨B₂, hB₂⟩
        refine ⟨max B (max B₁ B₂), fun i j hij => ?_⟩
        simp only [List.map_cons, List.sum_cons]
        have hrest : (rest.map fun xy => (xy.1.1 s).1 i * (xy.2.1 s).1 j).sum = 0 :=
          hB i j (hij.elim (fun hi => Or.inl (le_trans (le_max_left _ _) hi))
            (fun hj => Or.inr (le_trans (le_max_left _ _) hj)))
        have hhead : (uv.1.1 s).1 i * (uv.2.1 s).1 j = 0 := by
          rcases hij with hi | hj
          · rw [hB₁ i (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hi), zero_mul]
          · rw [hB₂ j (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hj), mul_zero]
        rw [hhead, hrest, add_zero]⟩,
   fun s i j => by
    induction L with
    | nil => exact map_zero _
    | cons uv rest ih =>
      simp only [List.map_cons, List.sum_cons, map_add, map_mul, uv.1.2 s i, uv.2.2 s j, ih]⟩

/-- The compatible diagonal sequence `D_s(i, j) = p^i mod p^s` if `i = j < s` else `0`. -/
def diagElem (p : ℕ) : InfFreeSqLim p :=
  ⟨fun s =>
    ⟨fun i j => if i = j ∧ i < s then ((p ^ i : ℕ) : ZMod (p ^ s)) else 0,
     ⟨s, fun i j hij => by
        dsimp only
        rw [if_neg]
        rintro ⟨rfl, hlt⟩
        rcases hij with h | h <;> omega⟩⟩,
   fun s i j => by
    dsimp only
    by_cases h1 : i = j ∧ i < s + 1
    · rw [if_pos h1]
      by_cases h2 : i = j ∧ i < s
      · rw [if_pos h2]
        exact map_natCast _ (p ^ i)
      · rw [if_neg h2]
        have his : i = s := by omega
        subst his
        rw [map_natCast, ZMod.natCast_self]
    · rw [if_neg h1, if_neg (fun h2 => h1 ⟨h2.1, Nat.lt_succ_of_lt h2.2⟩), map_zero]⟩

/-! ### 4. Main Theorem -/

/-- Complete resolution of the `ℤ_ℓ`- and `ℚ_ℓ`-Künneth isomorphism question:
    1. (`ℤ_ℓ`-Künneth under Finite-Rank Flatness) Whenever `R^i f_* (ℤ/p^sℤ)` is free of finite
       rank `d_i` and Milne's levelwise Künneth maps `κ_s : ⨁_{i+j=n} (N_{j,s})^{d_i} → P_s`
       are compatible bijections for all `s`, the induced `ℤ_p`-linear Künneth map
       `kunnethLim K : ⨁_{i+j=n} (lim_s N_j)^{d_i} → lim_s P_s` is bijective (and so is its
       `ℚ_p`-localization `locPMap (kunnethLim K)`).
    2. (`ℚ_ℓ`-Künneth Without Flatness) Whenever `0 → K →[ι] P →[τ] T` is an exact sequence of
       `ℤ_p`-modules whose cokernel/Tor₁ obstruction `T` is `p`-power torsion, inverting `p`
       makes `locPMap ι : K[1/p] → P[1/p]` bijective automatically.
    3. (Necessity of Flatness over `ℤ_ℓ`, Sufficiency over `ℚ_ℓ`) For `p ≥ 2`, the inclusion
       `0 → ℤ/pℤ` has `p`-power torsion cokernel, fails to be surjective over `ℤ_p`, yet
       becomes bijective after inverting `p`.
    4. (Necessity of Finite Rank / Constructibility) For every prime `p`, even when every level
       is free (hence flat) over `ℤ/p^sℤ` of countably infinite rank, the canonical map from
       finite tensor sums `(lim_s ⨁_ℕ ℤ/p^sℤ) ⊗_{ℤ_p} (lim_s ⨁_ℕ ℤ/p^sℤ)` into
       `lim_s ((⨁_ℕ ℤ/p^sℤ) ⊗_{ℤ/p^sℤ} (⨁_ℕ ℤ/p^sℤ))` is not surjective (misses `diagElem p`). -/
theorem main :
    (∀ (p n : ℕ) (d : ℕ → ℕ) (N : ℕ → ModSys p) (P : ModSys p)
      (K : LevelKunneth n d N P),
      (∀ s : ℕ, Function.Bijective (K.κ s)) →
      Function.Bijective (kunnethLim K).toAddHom ∧
      Function.Bijective (locPMap (kunnethLim K)).toAddHom) ∧
    (∀ (p : ℕ) (K P T : PadicMod p) (ι : PadicHom K P) (τ : PadicHom P T),
      Function.Injective ι.toAddHom →
      ExactAt ι τ →
      IsPPowerTorsion T →
      Function.Bijective (locPMap ι).toAddHom) ∧
    (∀ p : ℕ, 2 ≤ p →
      Function.Injective (zeroToPadicHom (zmodPadicMod p)).toAddHom ∧
      ExactAt (zeroToPadicHom (zmodPadicMod p)) (idPadicHom (zmodPadicMod p)) ∧
      IsPPowerTorsion (zmodPadicMod p) ∧
      ¬ Function.Surjective (zeroToPadicHom (zmodPadicMod p)).toAddHom ∧
      Function.Bijective (locPMap (zeroToPadicHom (zmodPadicMod p))).toAddHom) ∧
    (∀ p : ℕ, Nat.Prime p →
      ¬ ∃ L : List (InfFreeLim p × InfFreeLim p), evalTensorList p L = diagElem p) := by
  sorry

end OMA.S_mo_478885
