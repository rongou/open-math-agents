import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs

namespace OMA.S_mo_397995

/-! ### 1. G-Modules and G-Equivariant Homomorphisms -/

/-- A discrete left `G`-module: an additive abelian group equipped with a `G`-action
    by group automorphisms. -/
structure GModule (G : Type*) [Group G] where
  carrier : Type*
  instAddCommGroup : AddCommGroup carrier
  act : G → carrier → carrier
  act_one : ∀ x, act 1 x = x
  act_mul : ∀ g h x, act (g * h) x = act g (act h x)
  act_add : ∀ g x y, act g (x + y) = act g x + act g y

instance gModuleAddCommGroup {G : Type*} [Group G] (M : GModule G) : AddCommGroup M.carrier :=
  M.instAddCommGroup

/-- A `G`-equivariant homomorphism of `G`-modules. -/
structure GHom {G : Type*} [Group G] (M N : GModule G) where
  toAddHom : M.carrier →+ N.carrier
  map_act : ∀ g x, toAddHom (M.act g x) = N.act g (toAddHom x)

/-- Identity `G`-module homomorphism. -/
def GHom.id {G : Type*} [Group G] (M : GModule G) : GHom M M where
  toAddHom := AddMonoidHom.id M.carrier
  map_act _ _ := rfl

/-- Composition of `G`-module homomorphisms. -/
def GHom.comp {G : Type*} [Group G] {M N P : GModule G}
    (ψ : GHom N P) (φ : GHom M N) : GHom M P where
  toAddHom := ψ.toAddHom.comp φ.toAddHom
  map_act g x := by
    show ψ.toAddHom (φ.toAddHom (M.act g x)) = P.act g (ψ.toAddHom (φ.toAddHom x))
    rw [φ.map_act, ψ.map_act]

/-- Exactness of `A → B → C` at `B`. -/
def ExactAt {G : Type*} [Group G] {A B C : GModule G}
    (f : GHom A B) (g : GHom B C) : Prop :=
  ∀ b : B.carrier, g.toAddHom b = 0 ↔ ∃ a : A.carrier, f.toAddHom a = b

/-- The zero `G`-module. -/
def zeroGMod.{u, v} (G : Type u) [Group G] : GModule.{u, v} G where
  carrier := PUnit.{v + 1}
  instAddCommGroup :=
    letI : Zero PUnit.{v + 1} := ⟨PUnit.unit⟩
    letI : Add PUnit.{v + 1} := ⟨fun _ _ => PUnit.unit⟩
    letI : Neg PUnit.{v + 1} := ⟨fun _ => PUnit.unit⟩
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
  act _ _ := PUnit.unit
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_add _ _ _ := rfl

/-- The integers `ℤ` as a trivial `G`-module (modeling `Pic(ℙ¹) ≅ ℤ`). -/
def intTrivGMod (G : Type*) [Group G] : GModule G where
  carrier := ℤ
  instAddCommGroup := inferInstance
  act _ z := z
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_add _ _ _ := rfl

/-- The kernel of a `G`-homomorphism, equipped with the induced `G`-module structure. -/
def KerGMod {G : Type*} [Group G] {M N : GModule G} (f : GHom M N) : GModule G where
  carrier := { x : M.carrier // f.toAddHom x = 0 }
  instAddCommGroup :=
    letI : Zero { x : M.carrier // f.toAddHom x = 0 } := ⟨⟨0, map_zero f.toAddHom⟩⟩
    letI : Add { x : M.carrier // f.toAddHom x = 0 } :=
      ⟨fun x y => ⟨x.1 + y.1, by rw [map_add, x.2, y.2, add_zero]⟩⟩
    letI : Neg { x : M.carrier // f.toAddHom x = 0 } :=
      ⟨fun x => ⟨-x.1, by rw [map_neg, x.2, neg_zero]⟩⟩
    { add := (· + ·)
      add_assoc := fun x y z => Subtype.ext (add_assoc x.1 y.1 z.1)
      zero := 0
      zero_add := fun x => Subtype.ext (zero_add x.1)
      add_zero := fun x => Subtype.ext (add_zero x.1)
      nsmul := nsmulRec
      neg := Neg.neg
      sub := fun x y => ⟨x.1 - y.1, by rw [map_sub, x.2, y.2, sub_self]⟩
      sub_eq_add_neg := fun x y => Subtype.ext (sub_eq_add_neg x.1 y.1)
      zsmul := zsmulRec
      neg_add_cancel := fun x => Subtype.ext (neg_add_cancel x.1)
      add_comm := fun x y => Subtype.ext (add_comm x.1 y.1) }
  act g x := ⟨M.act g x.1, by
    rw [f.map_act, x.2]
    have h := N.act_add g 0 0
    rw [add_zero] at h
    exact add_left_cancel (by rw [add_zero]; exact h.symm)⟩
  act_one x := Subtype.ext (M.act_one x.1)
  act_mul g h x := Subtype.ext (M.act_mul g h x.1)
  act_add g x y := Subtype.ext (M.act_add g x.1 y.1)

/-- Product of two `G`-modules. -/
def ProdGMod {G : Type*} [Group G] (M N : GModule G) : GModule G where
  carrier := M.carrier × N.carrier
  instAddCommGroup :=
    letI : Zero (M.carrier × N.carrier) := ⟨(0, 0)⟩
    letI : Add (M.carrier × N.carrier) := ⟨fun x y => (x.1 + y.1, x.2 + y.2)⟩
    letI : Neg (M.carrier × N.carrier) := ⟨fun x => (-x.1, -x.2)⟩
    { add := (· + ·)
      add_assoc := fun x y z => Prod.ext (add_assoc x.1 y.1 z.1) (add_assoc x.2 y.2 z.2)
      zero := 0
      zero_add := fun x => Prod.ext (zero_add x.1) (zero_add x.2)
      add_zero := fun x => Prod.ext (add_zero x.1) (add_zero x.2)
      nsmul := nsmulRec
      neg := Neg.neg
      sub := fun x y => (x.1 - y.1, x.2 - y.2)
      sub_eq_add_neg := fun x y => Prod.ext (sub_eq_add_neg x.1 y.1) (sub_eq_add_neg x.2 y.2)
      zsmul := zsmulRec
      neg_add_cancel := fun x => Prod.ext (neg_add_cancel x.1) (neg_add_cancel x.2)
      add_comm := fun x y => Prod.ext (add_comm x.1 y.1) (add_comm x.2 y.2) }
  act g x := (M.act g x.1, N.act g x.2)
  act_one x := Prod.ext (M.act_one _) (N.act_one _)
  act_mul g h x := Prod.ext (M.act_mul _ _ _) (N.act_mul _ _ _)
  act_add g x y := Prod.ext (M.act_add _ _ _) (N.act_add _ _ _)

/-! ### 2. Rationalization `M ⊗_ℤ ℚ` and Maximal Torsion-Free Quotient `M_free = M / M_tors` -/

/-- Positive natural numbers `ℕ₊`. -/
abbrev PosNat := { n : ℕ // 0 < n }

/-- Equivalence relation defining `M ⊗_ℤ ℚ ≅ S⁻¹ M` for `S = ℕ₊`. -/
def ratSetoid {G : Type*} [Group G] (M : GModule G) : Setoid (M.carrier × PosNat) where
  r x y := ∃ k : PosNat, (k.1 * y.2.1) • x.1 = (k.1 * x.2.1) • y.1
  iseqv :=
    { refl := fun _ => ⟨⟨1, Nat.zero_lt_one⟩, rfl⟩
      symm := fun ⟨k, hk⟩ => ⟨k, hk.symm⟩
      trans := fun {x y z} ⟨k₁, h₁⟩ ⟨k₂, h₂⟩ =>
        ⟨⟨k₁.1 * k₂.1 * y.2.1, Nat.mul_pos (Nat.mul_pos k₁.2 k₂.2) y.2.2⟩, by
          calc (k₁.1 * k₂.1 * y.2.1 * z.2.1) • x.1
              = (k₂.1 * z.2.1) • ((k₁.1 * y.2.1) • x.1) := by
                  rw [← mul_nsmul]; congr 1
                  simp only [Nat.mul_left_comm, Nat.mul_comm]
            _ = (k₂.1 * z.2.1) • ((k₁.1 * x.2.1) • y.1) := by rw [h₁]
            _ = (k₁.1 * x.2.1) • ((k₂.1 * z.2.1) • y.1) := by
                  rw [← mul_nsmul, ← mul_nsmul]; congr 1
                  simp only [Nat.mul_left_comm, Nat.mul_comm]
            _ = (k₁.1 * x.2.1) • ((k₂.1 * y.2.1) • z.1) := by rw [h₂]
            _ = (k₁.1 * k₂.1 * y.2.1 * x.2.1) • z.1 := by
                  rw [← mul_nsmul]; congr 1
                  simp only [Nat.mul_left_comm, Nat.mul_comm]⟩ }

/-- The rationalization `M ⊗_ℤ ℚ` as a `G`-module. -/
def ratGMod {G : Type*} [Group G] (M : GModule G) : GModule G where
  carrier := Quotient (ratSetoid M)
  instAddCommGroup :=
    letI : Zero (Quotient (ratSetoid M)) :=
      ⟨Quotient.mk (ratSetoid M) (0, ⟨1, Nat.zero_lt_one⟩)⟩
    letI : Add (Quotient (ratSetoid M)) := ⟨Quotient.lift₂
      (fun x y => Quotient.mk (ratSetoid M)
        (y.2.1 • x.1 + x.2.1 • y.1, ⟨x.2.1 * y.2.1, Nat.mul_pos x.2.2 y.2.2⟩))
      (fun x₁ y₁ x₂ y₂ ⟨k₁, hx⟩ ⟨k₂, hy⟩ => Quotient.sound
        ⟨⟨k₁.1 * k₂.1, Nat.mul_pos k₁.2 k₂.2⟩, by
          dsimp only
          rw [nsmul_add, nsmul_add]
          have h1 : (k₁.1 * k₂.1 * (x₂.2.1 * y₂.2.1)) • (y₁.2.1 • x₁.1) =
              (k₁.1 * k₂.1 * (x₁.2.1 * y₁.2.1)) • (y₂.2.1 • x₂.1) := by
            calc (k₁.1 * k₂.1 * (x₂.2.1 * y₂.2.1)) • (y₁.2.1 • x₁.1)
                = (k₂.1 * y₁.2.1 * y₂.2.1) • ((k₁.1 * x₂.2.1) • x₁.1) := by
                    rw [← mul_nsmul, ← mul_nsmul]; congr 1
                    simp only [Nat.mul_left_comm, Nat.mul_comm]
              _ = (k₂.1 * y₁.2.1 * y₂.2.1) • ((k₁.1 * x₁.2.1) • x₂.1) := by rw [hx]
              _ = (k₁.1 * k₂.1 * (x₁.2.1 * y₁.2.1)) • (y₂.2.1 • x₂.1) := by
                    rw [← mul_nsmul, ← mul_nsmul]; congr 1
                    simp only [Nat.mul_left_comm, Nat.mul_comm]
          have h2 : (k₁.1 * k₂.1 * (x₂.2.1 * y₂.2.1)) • (x₁.2.1 • y₁.1) =
              (k₁.1 * k₂.1 * (x₁.2.1 * y₁.2.1)) • (x₂.2.1 • y₂.1) := by
            calc (k₁.1 * k₂.1 * (x₂.2.1 * y₂.2.1)) • (x₁.2.1 • y₁.1)
                = (k₁.1 * x₁.2.1 * x₂.2.1) • ((k₂.1 * y₂.2.1) • y₁.1) := by
                    rw [← mul_nsmul, ← mul_nsmul]; congr 1
                    simp only [Nat.mul_left_comm, Nat.mul_comm]
              _ = (k₁.1 * x₁.2.1 * x₂.2.1) • ((k₂.1 * y₁.2.1) • y₂.1) := by rw [hy]
              _ = (k₁.1 * k₂.1 * (x₁.2.1 * y₁.2.1)) • (x₂.2.1 • y₂.1) := by
                    rw [← mul_nsmul, ← mul_nsmul]; congr 1
                    simp only [Nat.mul_left_comm, Nat.mul_comm]
          rw [h1, h2]⟩)⟩
    letI : Neg (Quotient (ratSetoid M)) := ⟨Quotient.lift (fun x => Quotient.mk (ratSetoid M) (-x.1, x.2))
      (fun x y ⟨k, hxy⟩ => Quotient.sound ⟨k, by
        have hneg : ∀ (n : ℕ) (a : M.carrier), n • (-a) = -(n • a) := by
          intro n a
          induction n with
          | zero => rw [zero_nsmul, zero_nsmul, neg_zero]
          | succ n ih => rw [succ_nsmul, succ_nsmul, ih, neg_add]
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
        refine ⟨⟨1, Nat.zero_lt_one⟩, ?_⟩
        dsimp only
        rw [Nat.one_mul, Nat.one_mul, nsmul_add, nsmul_add, nsmul_add, nsmul_add,
          nsmul_add, nsmul_add, add_assoc]
        congr 1
        · rw [← mul_nsmul, ← mul_nsmul, ← mul_nsmul]; congr 1
          simp only [Nat.mul_left_comm, Nat.mul_comm]
        · congr 1
          · rw [← mul_nsmul, ← mul_nsmul, ← mul_nsmul, ← mul_nsmul]; congr 1
            simp only [Nat.mul_left_comm, Nat.mul_comm]
          · rw [← mul_nsmul, ← mul_nsmul, ← mul_nsmul]; congr 1
            simp only [Nat.mul_left_comm, Nat.mul_comm]
      zero_add := fun a => by
        induction a using Quotient.ind with | _ x =>
        apply Quotient.sound
        refine ⟨⟨1, Nat.zero_lt_one⟩, ?_⟩
        dsimp only
        rw [nsmul_zero, zero_add, one_nsmul, Nat.one_mul, Nat.one_mul]
      add_zero := fun a => by
        induction a using Quotient.ind with | _ x =>
        apply Quotient.sound
        refine ⟨⟨1, Nat.zero_lt_one⟩, ?_⟩
        dsimp only
        rw [nsmul_zero, add_zero, one_nsmul, Nat.one_mul, Nat.one_mul, Nat.mul_one]
      neg_add_cancel := fun a => by
        induction a using Quotient.ind with | _ x =>
        apply Quotient.sound
        refine ⟨⟨1, Nat.zero_lt_one⟩, ?_⟩
        have hneg : ∀ (n : ℕ) (m : M.carrier), n • (-m) = -(n • m) := by
          intro n m
          induction n with
          | zero => rw [zero_nsmul, zero_nsmul, neg_zero]
          | succ n ih => rw [succ_nsmul, succ_nsmul, ih, neg_add]
        dsimp only
        rw [hneg, neg_add_cancel, nsmul_zero, nsmul_zero]
      add_comm := fun a b => by
        induction a using Quotient.ind with | _ x =>
        induction b using Quotient.ind with | _ y =>
        apply Quotient.sound
        refine ⟨⟨1, Nat.zero_lt_one⟩, ?_⟩
        dsimp only
        rw [add_comm (y.2.1 • x.1), Nat.mul_comm x.2.1 y.2.1] }
  act g := Quotient.lift (fun x => Quotient.mk (ratSetoid M) (M.act g x.1, x.2))
    (fun x y ⟨k, hxy⟩ => Quotient.sound ⟨k, by
      have hact : ∀ (n : ℕ) (a : M.carrier), M.act g (n • a) = n • M.act g a := by
        intro n a
        induction n with
        | zero =>
          rw [zero_nsmul, zero_nsmul]
          have h := M.act_add g 0 0
          rw [add_zero] at h
          exact add_left_cancel (by rw [add_zero]; exact h.symm)
        | succ n ih => rw [succ_nsmul, succ_nsmul, M.act_add, ih]
      dsimp only
      rw [← hact, ← hact, hxy]⟩)
  act_one a := by
    induction a using Quotient.ind with | _ x =>
    exact congrArg (Quotient.mk (ratSetoid M)) (Prod.ext (M.act_one x.1) rfl)
  act_mul g h a := by
    induction a using Quotient.ind with | _ x =>
    exact congrArg (Quotient.mk (ratSetoid M)) (Prod.ext (M.act_mul g h x.1) rfl)
  act_add g a b := by
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    have hact : ∀ (n : ℕ) (m : M.carrier), M.act g (n • m) = n • M.act g m := by
      intro n m
      induction n with
      | zero =>
        rw [zero_nsmul, zero_nsmul]
        have h := M.act_add g 0 0
        rw [add_zero] at h
        exact add_left_cancel (by rw [add_zero]; exact h.symm)
      | succ n ih => rw [succ_nsmul, succ_nsmul, M.act_add, ih]
    apply congrArg (Quotient.mk (ratSetoid M))
    exact Prod.ext (by dsimp only; rw [M.act_add, hact, hact]) rfl

/-- The canonical `G`-equivariant localization map `M → M ⊗_ℤ ℚ`, `m ↦ m ⊗ 1`. -/
def toRat {G : Type*} [Group G] (M : GModule G) : GHom M (ratGMod M) where
  toAddHom :=
    { toFun := fun m => Quotient.mk (ratSetoid M) (m, ⟨1, Nat.zero_lt_one⟩)
      map_zero' := rfl
      map_add' := fun x y => by
        apply Quotient.sound
        refine ⟨⟨1, Nat.zero_lt_one⟩, ?_⟩
        dsimp only
        simp only [Nat.mul_one, one_nsmul] }
  map_act _ _ := rfl

/-- Torsion equivalence relation on `M`: `x ~ y` iff `n • (x - y) = 0` for some `n > 0`. -/
def freeSetoid {G : Type*} [Group G] (M : GModule G) : Setoid M.carrier where
  r x y := ∃ n : PosNat, n.1 • (x - y) = 0
  iseqv :=
    { refl := fun x => ⟨⟨1, Nat.zero_lt_one⟩, by rw [sub_self, nsmul_zero]⟩
      symm := fun {x y} ⟨n, hn⟩ => ⟨n, by
        have hneg : ∀ (k : ℕ) (a : M.carrier), k • (-a) = -(k • a) := by
          intro k a
          induction k with
          | zero => rw [zero_nsmul, zero_nsmul, neg_zero]
          | succ k ih => rw [succ_nsmul, succ_nsmul, ih, neg_add]
        rw [← neg_sub x y, hneg, hn, neg_zero]⟩
      trans := fun {x y z} ⟨n₁, h₁⟩ ⟨n₂, h₂⟩ =>
        ⟨⟨n₁.1 * n₂.1, Nat.mul_pos n₁.2 n₂.2⟩, by
          have hsub : x - z = (x - y) + (y - z) := (sub_add_sub_cancel x y z).symm
          rw [hsub, nsmul_add]
          have ha : (n₁.1 * n₂.1) • (x - y) = 0 := by
            rw [mul_nsmul, h₁, nsmul_zero]
          have hb : (n₁.1 * n₂.1) • (y - z) = 0 := by
            rw [Nat.mul_comm, mul_nsmul, h₂, nsmul_zero]
          rw [ha, hb, add_zero]⟩ }

/-- The maximal torsion-free quotient `M_free = M / M_tors` as a `G`-module. -/
def freeGMod {G : Type*} [Group G] (M : GModule G) : GModule G where
  carrier := Quotient (freeSetoid M)
  instAddCommGroup :=
    letI : Zero (Quotient (freeSetoid M)) := ⟨Quotient.mk (freeSetoid M) 0⟩
    letI : Add (Quotient (freeSetoid M)) :=
      ⟨Quotient.lift₂ (fun x y => Quotient.mk (freeSetoid M) (x + y))
        (fun x₁ y₁ x₂ y₂ ⟨n₁, hx⟩ ⟨n₂, hy⟩ => Quotient.sound
          ⟨⟨n₁.1 * n₂.1, Nat.mul_pos n₁.2 n₂.2⟩, by
            have hsub : (x₁ + y₁) - (x₂ + y₂) = (x₁ - x₂) + (y₁ - y₂) := by
              rw [sub_eq_add_neg, neg_add, add_add_add_comm, ← sub_eq_add_neg, ← sub_eq_add_neg]
            rw [hsub, nsmul_add]
            have ha : (n₁.1 * n₂.1) • (x₁ - x₂) = 0 := by rw [mul_nsmul, hx, nsmul_zero]
            have hb : (n₁.1 * n₂.1) • (y₁ - y₂) = 0 := by
              rw [Nat.mul_comm, mul_nsmul, hy, nsmul_zero]
            rw [ha, hb, add_zero]⟩)⟩
    letI : Neg (Quotient (freeSetoid M)) :=
      ⟨Quotient.lift (fun x => Quotient.mk (freeSetoid M) (-x))
        (fun x y ⟨n, hxy⟩ => Quotient.sound ⟨n, by
          have hneg : ∀ (k : ℕ) (a : M.carrier), k • (-a) = -(k • a) := by
            intro k a
            induction k with
            | zero => rw [zero_nsmul, zero_nsmul, neg_zero]
            | succ k ih => rw [succ_nsmul, succ_nsmul, ih, neg_add]
          have hsub : -x - -y = -(x - y) := by
            rw [neg_sub, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
          rw [hsub, hneg, hxy, neg_zero]⟩)⟩
    { zero := 0
      add := (· + ·)
      nsmul := nsmulRec
      neg := Neg.neg
      zsmul := zsmulRec
      add_assoc := fun a b c => by
        induction a using Quotient.ind with | _ x =>
        induction b using Quotient.ind with | _ y =>
        induction c using Quotient.ind with | _ z =>
        exact congrArg (Quotient.mk (freeSetoid M)) (add_assoc x y z)
      zero_add := fun a => by
        induction a using Quotient.ind with | _ x =>
        exact congrArg (Quotient.mk (freeSetoid M)) (zero_add x)
      add_zero := fun a => by
        induction a using Quotient.ind with | _ x =>
        exact congrArg (Quotient.mk (freeSetoid M)) (add_zero x)
      neg_add_cancel := fun a => by
        induction a using Quotient.ind with | _ x =>
        exact congrArg (Quotient.mk (freeSetoid M)) (neg_add_cancel x)
      add_comm := fun a b => by
        induction a using Quotient.ind with | _ x =>
        induction b using Quotient.ind with | _ y =>
        exact congrArg (Quotient.mk (freeSetoid M)) (add_comm x y) }
  act g := Quotient.lift (fun x => Quotient.mk (freeSetoid M) (M.act g x))
    (fun x y ⟨n, hxy⟩ => Quotient.sound ⟨n, by
      have hact : ∀ (k : ℕ) (a : M.carrier), M.act g (k • a) = k • M.act g a := by
        intro k a
        induction k with
        | zero =>
          rw [zero_nsmul, zero_nsmul]
          have h := M.act_add g 0 0
          rw [add_zero] at h
          exact add_left_cancel (by rw [add_zero]; exact h.symm)
        | succ k ih => rw [succ_nsmul, succ_nsmul, M.act_add, ih]
      have hact_sub : M.act g x - M.act g y = M.act g (x - y) := by
        have h := M.act_add g (x - y) y
        rw [sub_add_cancel] at h
        exact (eq_sub_of_add_eq h.symm).symm
      rw [hact_sub, ← hact, hxy]
      have h0 := M.act_add g 0 0
      rw [add_zero] at h0
      exact add_left_cancel (by rw [add_zero]; exact h0.symm)⟩)
  act_one a := by
    induction a using Quotient.ind with | _ x =>
    exact congrArg (Quotient.mk (freeSetoid M)) (M.act_one x)
  act_mul g h a := by
    induction a using Quotient.ind with | _ x =>
    exact congrArg (Quotient.mk (freeSetoid M)) (M.act_mul g h x)
  act_add g a b := by
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    exact congrArg (Quotient.mk (freeSetoid M)) (M.act_add g x y)

/-- The canonical quotient `G`-homomorphism `M → M_free`. -/
def toFree {G : Type*} [Group G] (M : GModule G) : GHom M (freeGMod M) where
  toAddHom :=
    { toFun := Quotient.mk (freeSetoid M)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  map_act _ _ := rfl

/-- The canonical `G`-homomorphism `M_free → Ker(δ : M ⊗_ℤ ℚ → H²)` induced by `toRat M`
    whenever `δ ∘ toRat M = 0`. -/
def freeToKer {G : Type*} [Group G] (M H2 : GModule G) (δ : GHom (ratGMod M) H2)
    (hcomp : ∀ m : M.carrier, δ.toAddHom ((toRat M).toAddHom m) = 0) :
    GHom (freeGMod M) (KerGMod δ) where
  toAddHom :=
    { toFun := Quotient.lift (fun m => ⟨(toRat M).toAddHom m, hcomp m⟩)
        (fun x y ⟨n, hxy⟩ => Subtype.ext (Quotient.sound ⟨n, by
          have hneg : ∀ (k : ℕ) (a : M.carrier), k • (-a) = -(k • a) := by
            intro k a
            induction k with
            | zero => rw [zero_nsmul, zero_nsmul, neg_zero]
            | succ k ih => rw [succ_nsmul, succ_nsmul, ih, neg_add]
          dsimp only
          rw [Nat.mul_one, ← sub_eq_zero, sub_eq_add_neg, ← hneg, ← nsmul_add, ← sub_eq_add_neg]
          exact hxy⟩))
      map_zero' := Subtype.ext rfl
      map_add' := fun a b => by
        induction a using Quotient.ind with | _ x =>
        induction b using Quotient.ind with | _ y =>
        exact Subtype.ext (map_add (toRat M).toAddHom x y) }
  map_act g a := by
    induction a using Quotient.ind with | _ x =>
    exact Subtype.ext rfl

/-! ### 3. Non-Negative Cochain Complexes, Canonical Truncation `τ_{≤ 1}`, and Mapping Cone -/

/-- A non-negatively graded cochain complex of `G`-modules (modeling `Rπ_* μ_∞`, `Rπ_* 𝔾_m`). -/
structure NonnegComplex.{u, v} (G : Type u) [Group G] where
  obj : ℕ → GModule.{u, v} G
  d : ∀ n : ℕ, GHom (obj n) (obj (n + 1))
  d_comp_d : ∀ n x, (d (n + 1)).toAddHom ((d n).toAddHom x) = 0

/-- A cochain map between non-negative cochain complexes of `G`-modules. -/
structure CochainMap {G : Type*} [Group G] (A B : NonnegComplex G) where
  f : ∀ n : ℕ, GHom (A.obj n) (B.obj n)
  comm : ∀ n x, (B.d n).toAddHom ((f n).toAddHom x) = (f (n + 1)).toAddHom ((A.d n).toAddHom x)

/-- Degree-0 cohomology `H⁰(A) = Ker(d⁰)` as a `G`-module. -/
def cohom0 {G : Type*} [Group G] (A : NonnegComplex G) : GModule G :=
  KerGMod (A.d 0)

/-- Coboundary equivalence relation on `Z^{n+1}(A) = Ker(d^{n+1})`. -/
def cohomSuccSetoid {G : Type*} [Group G] (A : NonnegComplex G) (n : ℕ) :
    Setoid (KerGMod (A.d (n + 1))).carrier where
  r x y := ∃ w : (A.obj n).carrier, (A.d n).toAddHom w = x.1 - y.1
  iseqv :=
    { refl := fun x => ⟨0, by rw [map_zero, sub_self]⟩
      symm := fun {x y} ⟨w, hw⟩ => ⟨-w, by rw [map_neg, hw, neg_sub]⟩
      trans := fun {x y z} ⟨w₁, h₁⟩ ⟨w₂, h₂⟩ =>
        ⟨w₁ + w₂, by rw [map_add, h₁, h₂, sub_add_sub_cancel]⟩ }

/-- Degree-`(n + 1)` cohomology `H^{n+1}(A) = Z^{n+1}(A) / B^{n+1}(A)` as a `G`-module. -/
def cohomSucc {G : Type*} [Group G] (A : NonnegComplex G) (n : ℕ) : GModule G where
  carrier := Quotient (cohomSuccSetoid A n)
  instAddCommGroup :=
    letI : Zero (Quotient (cohomSuccSetoid A n)) := ⟨Quotient.mk (cohomSuccSetoid A n) 0⟩
    letI : Add (Quotient (cohomSuccSetoid A n)) :=
      ⟨Quotient.lift₂ (fun x y => Quotient.mk (cohomSuccSetoid A n) (x + y))
        (fun x₁ y₁ x₂ y₂ ⟨w₁, h₁⟩ ⟨w₂, h₂⟩ => Quotient.sound
          ⟨w₁ + w₂, by
            rw [map_add, h₁, h₂]
            show (x₁.1 - x₂.1) + (y₁.1 - y₂.1) = (x₁.1 + y₁.1) - (x₂.1 + y₂.1)
            rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, add_add_add_comm]⟩)⟩
    letI : Neg (Quotient (cohomSuccSetoid A n)) :=
      ⟨Quotient.lift (fun x => Quotient.mk (cohomSuccSetoid A n) (-x))
        (fun x y ⟨w, hw⟩ => Quotient.sound ⟨-w, by
          rw [map_neg, hw]
          show -(x.1 - y.1) = -x.1 - -y.1
          rw [neg_sub, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]⟩)⟩
    { zero := 0
      add := (· + ·)
      nsmul := nsmulRec
      neg := Neg.neg
      zsmul := zsmulRec
      add_assoc := fun a b c => by
        induction a using Quotient.ind with | _ x =>
        induction b using Quotient.ind with | _ y =>
        induction c using Quotient.ind with | _ z =>
        exact congrArg (Quotient.mk (cohomSuccSetoid A n)) (add_assoc x y z)
      zero_add := fun a => by
        induction a using Quotient.ind with | _ x =>
        exact congrArg (Quotient.mk (cohomSuccSetoid A n)) (zero_add x)
      add_zero := fun a => by
        induction a using Quotient.ind with | _ x =>
        exact congrArg (Quotient.mk (cohomSuccSetoid A n)) (add_zero x)
      neg_add_cancel := fun a => by
        induction a using Quotient.ind with | _ x =>
        exact congrArg (Quotient.mk (cohomSuccSetoid A n)) (neg_add_cancel x)
      add_comm := fun a b => by
        induction a using Quotient.ind with | _ x =>
        induction b using Quotient.ind with | _ y =>
        exact congrArg (Quotient.mk (cohomSuccSetoid A n)) (add_comm x y) }
  act g := Quotient.lift
    (fun x => Quotient.mk (cohomSuccSetoid A n) ((KerGMod (A.d (n + 1))).act g x))
    (fun x y ⟨w, hw⟩ => Quotient.sound ⟨(A.obj n).act g w, by
      rw [(A.d n).map_act, hw]
      have h := (A.obj (n + 1)).act_add g (x.1 - y.1) y.1
      rw [sub_add_cancel] at h
      exact eq_sub_of_add_eq h.symm⟩)
  act_one a := by
    induction a using Quotient.ind with | _ x =>
    exact congrArg (Quotient.mk (cohomSuccSetoid A n)) ((KerGMod (A.d (n + 1))).act_one x)
  act_mul g h a := by
    induction a using Quotient.ind with | _ x =>
    exact congrArg (Quotient.mk (cohomSuccSetoid A n)) ((KerGMod (A.d (n + 1))).act_mul g h x)
  act_add g a b := by
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    exact congrArg (Quotient.mk (cohomSuccSetoid A n)) ((KerGMod (A.d (n + 1))).act_add g x y)

/-- Induced map `H⁰(f) : H⁰(A) → H⁰(B)`. -/
def cohomMap0 {G : Type*} [Group G] {A B : NonnegComplex G} (f : CochainMap A B) :
    GHom (cohom0 A) (cohom0 B) where
  toAddHom :=
    { toFun := fun x => ⟨(f.f 0).toAddHom x.1, by rw [f.comm 0 x.1, x.2, map_zero]⟩
      map_zero' := Subtype.ext (map_zero (f.f 0).toAddHom)
      map_add' := fun x y => Subtype.ext (map_add (f.f 0).toAddHom x.1 y.1) }
  map_act g x := Subtype.ext ((f.f 0).map_act g x.1)

/-- Induced map `H^{n+1}(f) : H^{n+1}(A) → H^{n+1}(B)`. -/
def cohomMapSucc {G : Type*} [Group G] {A B : NonnegComplex G} (f : CochainMap A B) (n : ℕ) :
    GHom (cohomSucc A n) (cohomSucc B n) where
  toAddHom :=
    { toFun := Quotient.lift
        (fun x => Quotient.mk (cohomSuccSetoid B n)
          ⟨(f.f (n + 1)).toAddHom x.1, by rw [f.comm (n + 1) x.1, x.2, map_zero]⟩)
        (fun x y ⟨w, hw⟩ => Quotient.sound ⟨(f.f n).toAddHom w, by
          rw [f.comm n w, hw, map_sub]⟩)
      map_zero' := congrArg (Quotient.mk (cohomSuccSetoid B n))
        (Subtype.ext (map_zero (f.f (n + 1)).toAddHom))
      map_add' := fun a b => by
        induction a using Quotient.ind with | _ x =>
        induction b using Quotient.ind with | _ y =>
        exact congrArg (Quotient.mk (cohomSuccSetoid B n))
          (Subtype.ext (map_add (f.f (n + 1)).toAddHom x.1 y.1)) }
  map_act g a := by
    induction a using Quotient.ind with | _ x =>
    exact congrArg (Quotient.mk (cohomSuccSetoid B n))
      (Subtype.ext ((f.f (n + 1)).map_act g x.1))

/-- Canonical truncation `τ_{≤ 1} A` of a non-negative cochain complex:
    `(τ_{≤ 1} A)⁰ = A⁰`, `(τ_{≤ 1} A)¹ = Ker(d¹)`, `(τ_{≤ 1} A)^{n+2} = 0`. -/
def truncLe1.{u, v} {G : Type u} [Group G] (A : NonnegComplex.{u, v} G) :
    NonnegComplex.{u, v} G where
  obj n := match n with
    | 0 => A.obj 0
    | 1 => KerGMod (A.d 1)
    | _ + 2 => zeroGMod.{u, v} G
  d n := match n with
    | 0 =>
      { toAddHom :=
          { toFun := fun x => ⟨(A.d 0).toAddHom x, A.d_comp_d 0 x⟩
            map_zero' := Subtype.ext (map_zero (A.d 0).toAddHom)
            map_add' := fun x y => Subtype.ext (map_add (A.d 0).toAddHom x y) }
        map_act := fun g x => Subtype.ext ((A.d 0).map_act g x) }
    | _ + 1 =>
      { toAddHom :=
          { toFun := fun _ => PUnit.unit
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        map_act := fun _ _ => rfl }
  d_comp_d n _ := match n with
    | 0 => rfl
    | _ + 1 => rfl

/-- The canonical inclusion `τ_{≤ 1} A → A`. -/
def truncLe1Incl.{u, v} {G : Type u} [Group G] (A : NonnegComplex.{u, v} G) :
    CochainMap (truncLe1 A) A where
  f n := match n with
    | 0 => GHom.id (A.obj 0)
    | 1 =>
      { toAddHom :=
          { toFun := fun x => x.1
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        map_act := fun _ _ => rfl }
    | n + 2 =>
      { toAddHom :=
          { toFun := fun _ => 0
            map_zero' := rfl
            map_add' := fun _ _ => (add_zero 0).symm }
        map_act := fun g _ => by
          show (0 : (A.obj (n + 2)).carrier) = (A.obj (n + 2)).act g 0
          have h := (A.obj (n + 2)).act_add g 0 0
          rw [add_zero] at h
          exact (add_left_cancel (by rw [add_zero]; exact h.symm)).symm }
  comm n x := match n with
    | 0 => rfl
    | 1 => x.2
    | _ + 2 => map_zero _

/-- Functorial action of canonical truncation `τ_{≤ 1}` on cochain maps. -/
def truncLe1Map.{u, v} {G : Type u} [Group G] {A B : NonnegComplex.{u, v} G}
    (f : CochainMap A B) : CochainMap (truncLe1 A) (truncLe1 B) where
  f n := match n with
    | 0 => f.f 0
    | 1 =>
      { toAddHom :=
          { toFun := fun x => ⟨(f.f 1).toAddHom x.1, by rw [f.comm 1 x.1, x.2, map_zero]⟩
            map_zero' := Subtype.ext (map_zero (f.f 1).toAddHom)
            map_add' := fun x y => Subtype.ext (map_add (f.f 1).toAddHom x.1 y.1) }
        map_act := fun g x => Subtype.ext ((f.f 1).map_act g x.1) }
    | _ + 2 => GHom.id (zeroGMod.{u, v} G)
  comm n x := match n with
    | 0 => Subtype.ext (f.comm 0 x)
    | _ + 1 => rfl

/-- The shifted mapping cone `Cone(f)` in degrees `≥ 0`, with `(Cone f)ⁿ = Bⁿ × A^{n+1}`
    and differential `dⁿ(b, a) = (d_Bⁿ b + f^{n+1} a, -d_A^{n+1} a)`. -/
def coneNonneg.{u, v} {G : Type u} [Group G] {A B : NonnegComplex.{u, v} G}
    (f : CochainMap A B) : NonnegComplex.{u, v} G where
  obj n := ProdGMod (B.obj n) (A.obj (n + 1))
  d n :=
    { toAddHom :=
        { toFun := fun p => ((B.d n).toAddHom p.1 + (f.f (n + 1)).toAddHom p.2,
            -((A.d (n + 1)).toAddHom p.2))
          map_zero' := Prod.ext
            (by show (B.d n).toAddHom 0 + (f.f (n + 1)).toAddHom 0 = 0
                rw [map_zero, map_zero, add_zero])
            (by show -((A.d (n + 1)).toAddHom 0) = 0
                rw [map_zero, neg_zero])
          map_add' := fun p q => Prod.ext
            (by show (B.d n).toAddHom (p.1 + q.1) + (f.f (n + 1)).toAddHom (p.2 + q.2) =
                  ((B.d n).toAddHom p.1 + (f.f (n + 1)).toAddHom p.2) +
                  ((B.d n).toAddHom q.1 + (f.f (n + 1)).toAddHom q.2)
                rw [map_add, map_add, add_add_add_comm])
            (by show -((A.d (n + 1)).toAddHom (p.2 + q.2)) =
                  -((A.d (n + 1)).toAddHom p.2) + -((A.d (n + 1)).toAddHom q.2)
                rw [map_add, neg_add]) }
      map_act := fun g p => Prod.ext
        (by
          show (B.d n).toAddHom ((B.obj n).act g p.1) +
              (f.f (n + 1)).toAddHom ((A.obj (n + 1)).act g p.2) =
            (B.obj (n + 1)).act g ((B.d n).toAddHom p.1 + (f.f (n + 1)).toAddHom p.2)
          rw [(B.d n).map_act, (f.f (n + 1)).map_act, (B.obj (n + 1)).act_add])
        (by
          show -((A.d (n + 1)).toAddHom ((A.obj (n + 1)).act g p.2)) =
            (A.obj (n + 2)).act g (-((A.d (n + 1)).toAddHom p.2))
          rw [(A.d (n + 1)).map_act]
          have h0 : (A.obj (n + 2)).act g 0 = 0 := by
            have h := (A.obj (n + 2)).act_add g 0 0
            rw [add_zero] at h
            exact add_left_cancel (by rw [add_zero]; exact h.symm)
          have hneg := (A.obj (n + 2)).act_add g
            ((A.d (n + 1)).toAddHom p.2) (-((A.d (n + 1)).toAddHom p.2))
          rw [add_neg_cancel, h0] at hneg
          exact (eq_neg_of_add_eq_zero_right hneg.symm).symm) }
  d_comp_d n p := Prod.ext
    (by
      show (B.d (n + 1)).toAddHom ((B.d n).toAddHom p.1 + (f.f (n + 1)).toAddHom p.2) +
          (f.f (n + 2)).toAddHom (-((A.d (n + 1)).toAddHom p.2)) = 0
      rw [map_add, B.d_comp_d n p.1, zero_add, f.comm (n + 1) p.2, map_neg, add_neg_cancel])
    (by
      show -((A.d (n + 2)).toAddHom (-((A.d (n + 1)).toAddHom p.2))) = 0
      rw [map_neg, A.d_comp_d (n + 1) p.2, neg_zero, neg_zero])

/-- The degree-`(-1)` differential `d⁻¹ : A⁰ → (Cone f)⁰ = B⁰ × A¹`, `a ↦ (f⁰ a, -d_A⁰ a)`. -/
def coneDNeg1 {G : Type*} [Group G] {A B : NonnegComplex G} (f : CochainMap A B) :
    GHom (A.obj 0) ((coneNonneg f).obj 0) where
  toAddHom :=
    { toFun := fun a => ((f.f 0).toAddHom a, -((A.d 0).toAddHom a))
      map_zero' := Prod.ext (map_zero _)
        (by show -((A.d 0).toAddHom 0) = 0; rw [map_zero, neg_zero])
      map_add' := fun x y => Prod.ext (map_add _ _ _)
        (by show -((A.d 0).toAddHom (x + y)) = -((A.d 0).toAddHom x) + -((A.d 0).toAddHom y)
            rw [map_add, neg_add]) }
  map_act g a := Prod.ext ((f.f 0).map_act g a) (by
    show -((A.d 0).toAddHom ((A.obj 0).act g a)) = (A.obj 1).act g (-((A.d 0).toAddHom a))
    rw [(A.d 0).map_act]
    have h0 : (A.obj 1).act g 0 = 0 := by
      have h := (A.obj 1).act_add g 0 0
      rw [add_zero] at h
      exact add_left_cancel (by rw [add_zero]; exact h.symm)
    have hneg := (A.obj 1).act_add g ((A.d 0).toAddHom a) (-((A.d 0).toAddHom a))
    rw [add_neg_cancel, h0] at hneg
    exact (eq_neg_of_add_eq_zero_right hneg.symm).symm)

/-- Degree-`(-1)` cohomology `H⁻¹(Cone f) = Ker(d⁻¹)`. -/
def coneCohomNeg1 {G : Type*} [Group G] {A B : NonnegComplex G} (f : CochainMap A B) :
    GModule G :=
  KerGMod (coneDNeg1 f)

/-- Coboundary equivalence relation on `Z⁰(Cone f)` modulo `Im(d⁻¹)`. -/
def coneCohom0Setoid {G : Type*} [Group G] {A B : NonnegComplex G} (f : CochainMap A B) :
    Setoid (KerGMod ((coneNonneg f).d 0)).carrier where
  r x y := ∃ a : (A.obj 0).carrier, (coneDNeg1 f).toAddHom a = x.1 - y.1
  iseqv :=
    { refl := fun x => ⟨0, by rw [map_zero, sub_self]⟩
      symm := fun {x y} ⟨a, ha⟩ => ⟨-a, by rw [map_neg, ha, neg_sub]⟩
      trans := fun {x y z} ⟨a₁, h₁⟩ ⟨a₂, h₂⟩ =>
        ⟨a₁ + a₂, by rw [map_add, h₁, h₂, sub_add_sub_cancel]⟩ }

/-- Degree-`0` cohomology `H⁰(Cone f) = Z⁰(Cone f) / Im(d⁻¹)` as a `G`-module. -/
def coneCohom0 {G : Type*} [Group G] {A B : NonnegComplex G} (f : CochainMap A B) :
    GModule G where
  carrier := Quotient (coneCohom0Setoid f)
  instAddCommGroup :=
    letI : Zero (Quotient (coneCohom0Setoid f)) := ⟨Quotient.mk (coneCohom0Setoid f) 0⟩
    letI : Add (Quotient (coneCohom0Setoid f)) :=
      ⟨Quotient.lift₂ (fun x y => Quotient.mk (coneCohom0Setoid f) (x + y))
        (fun x₁ y₁ x₂ y₂ ⟨a₁, h₁⟩ ⟨a₂, h₂⟩ => Quotient.sound
          ⟨a₁ + a₂, by
            rw [map_add, h₁, h₂]
            show (x₁.1 - x₂.1) + (y₁.1 - y₂.1) = (x₁.1 + y₁.1) - (x₂.1 + y₂.1)
            rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, add_add_add_comm]⟩)⟩
    letI : Neg (Quotient (coneCohom0Setoid f)) :=
      ⟨Quotient.lift (fun x => Quotient.mk (coneCohom0Setoid f) (-x))
        (fun x y ⟨a, ha⟩ => Quotient.sound ⟨-a, by
          rw [map_neg, ha]
          show -(x.1 - y.1) = -x.1 - -y.1
          rw [neg_sub, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]⟩)⟩
    { zero := 0
      add := (· + ·)
      nsmul := nsmulRec
      neg := Neg.neg
      zsmul := zsmulRec
      add_assoc := fun a b c => by
        induction a using Quotient.ind with | _ x =>
        induction b using Quotient.ind with | _ y =>
        induction c using Quotient.ind with | _ z =>
        exact congrArg (Quotient.mk (coneCohom0Setoid f)) (add_assoc x y z)
      zero_add := fun a => by
        induction a using Quotient.ind with | _ x =>
        exact congrArg (Quotient.mk (coneCohom0Setoid f)) (zero_add x)
      add_zero := fun a => by
        induction a using Quotient.ind with | _ x =>
        exact congrArg (Quotient.mk (coneCohom0Setoid f)) (add_zero x)
      neg_add_cancel := fun a => by
        induction a using Quotient.ind with | _ x =>
        exact congrArg (Quotient.mk (coneCohom0Setoid f)) (neg_add_cancel x)
      add_comm := fun a b => by
        induction a using Quotient.ind with | _ x =>
        induction b using Quotient.ind with | _ y =>
        exact congrArg (Quotient.mk (coneCohom0Setoid f)) (add_comm x y) }
  act g := Quotient.lift
    (fun x => Quotient.mk (coneCohom0Setoid f) ((KerGMod ((coneNonneg f).d 0)).act g x))
    (fun x y ⟨a, ha⟩ => Quotient.sound ⟨(A.obj 0).act g a, by
      rw [(coneDNeg1 f).map_act, ha]
      have h := ((coneNonneg f).obj 0).act_add g (x.1 - y.1) y.1
      rw [sub_add_cancel] at h
      exact eq_sub_of_add_eq h.symm⟩)
  act_one a := by
    induction a using Quotient.ind with | _ x =>
    exact congrArg (Quotient.mk (coneCohom0Setoid f)) ((KerGMod ((coneNonneg f).d 0)).act_one x)
  act_mul g h a := by
    induction a using Quotient.ind with | _ x =>
    exact congrArg (Quotient.mk (coneCohom0Setoid f)) ((KerGMod ((coneNonneg f).d 0)).act_mul g h x)
  act_add g a b := by
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    exact congrArg (Quotient.mk (coneCohom0Setoid f)) ((KerGMod ((coneNonneg f).d 0)).act_add g x y)

/-- Degree-`(n + 1)` cohomology `H^{n+1}(Cone f)` for `n : ℕ`. -/
def coneCohomSucc {G : Type*} [Group G] {A B : NonnegComplex G} (f : CochainMap A B) (n : ℕ) :
    GModule G :=
  cohomSucc (coneNonneg f) n

/-! ### 4. Mapping-Cone Long Exact Sequence Maps and Truncation Comparison Maps -/

/-- Projection `H⁻¹(Cone f) → H⁰(A)`. -/
def coneProjNeg1 {G : Type*} [Group G] {A B : NonnegComplex G} (f : CochainMap A B) :
    GHom (coneCohomNeg1 f) (cohom0 A) where
  toAddHom :=
    { toFun := fun x => ⟨x.1, by
        have h := congrArg Prod.snd x.2
        dsimp [coneDNeg1] at h
        exact neg_eq_zero.mp h⟩
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  map_act _ _ := Subtype.ext rfl

/-- Inclusion `H⁰(B) → H⁰(Cone f)`, `b ↦ [(b, 0)]`. -/
def coneIncl0 {G : Type*} [Group G] {A B : NonnegComplex G} (f : CochainMap A B) :
    GHom (cohom0 B) (coneCohom0 f) where
  toAddHom :=
    { toFun := fun b => Quotient.mk (coneCohom0Setoid f)
        ⟨(b.1, 0), Prod.ext (by show (B.d 0).toAddHom b.1 + (f.f 1).toAddHom 0 = 0
                                rw [b.2, map_zero, add_zero])
          (by show -((A.d 1).toAddHom 0) = 0; rw [map_zero, neg_zero])⟩
      map_zero' := congrArg (Quotient.mk (coneCohom0Setoid f)) (Subtype.ext rfl)
      map_add' := fun _ _ => congrArg (Quotient.mk (coneCohom0Setoid f))
        (Subtype.ext (Prod.ext rfl (add_zero (0 : (A.obj 1).carrier)).symm)) }
  map_act g _ := congrArg (Quotient.mk (coneCohom0Setoid f))
    (Subtype.ext (Prod.ext rfl (by
      show (0 : (A.obj 1).carrier) = (A.obj 1).act g 0
      have h := (A.obj 1).act_add g 0 0
      rw [add_zero] at h
      exact (add_left_cancel (by rw [add_zero]; exact h.symm)).symm)))

/-- Projection `H⁰(Cone f) → H¹(A)`, `[(b, a)] ↦ [a]`. -/
def coneProj0 {G : Type*} [Group G] {A B : NonnegComplex G} (f : CochainMap A B) :
    GHom (coneCohom0 f) (cohomSucc A 0) where
  toAddHom :=
    { toFun := Quotient.lift
        (fun p => Quotient.mk (cohomSuccSetoid A 0)
          ⟨p.1.2, by
            have h := congrArg Prod.snd p.2
            dsimp [coneNonneg] at h
            exact neg_eq_zero.mp h⟩)
        (fun p q ⟨a, ha⟩ => Quotient.sound ⟨-a, by
          have h := congrArg Prod.snd ha
          dsimp [coneDNeg1] at h
          rw [map_neg]; exact h⟩)
      map_zero' := congrArg (Quotient.mk (cohomSuccSetoid A 0)) (Subtype.ext rfl)
      map_add' := fun x y => by
        induction x using Quotient.ind with | _ p =>
        induction y using Quotient.ind with | _ q =>
        exact congrArg (Quotient.mk (cohomSuccSetoid A 0)) (Subtype.ext rfl) }
  map_act g x := by
    induction x using Quotient.ind with | _ p =>
    exact congrArg (Quotient.mk (cohomSuccSetoid A 0)) (Subtype.ext rfl)

/-- Inclusion `H¹(B) → H¹(Cone f)`, `[b] ↦ [(b, 0)]`. -/
def coneIncl1 {G : Type*} [Group G] {A B : NonnegComplex G} (f : CochainMap A B) :
    GHom (cohomSucc B 0) (coneCohomSucc f 0) where
  toAddHom :=
    { toFun := Quotient.lift
        (fun b => Quotient.mk (cohomSuccSetoid (coneNonneg f) 0)
          ⟨(b.1, 0), Prod.ext (by show (B.d 1).toAddHom b.1 + (f.f 2).toAddHom 0 = 0
                                  rw [b.2, map_zero, add_zero])
            (by show -((A.d 2).toAddHom 0) = 0; rw [map_zero, neg_zero])⟩)
        (fun b₁ b₂ ⟨w, hw⟩ => Quotient.sound ⟨(w, 0), Prod.ext
          (by show (B.d 0).toAddHom w + (f.f 1).toAddHom 0 = b₁.1 - b₂.1
              rw [hw, map_zero, add_zero])
          (by show -((A.d 1).toAddHom 0) = 0 - 0
              rw [map_zero, neg_zero, sub_self])⟩)
      map_zero' := congrArg (Quotient.mk (cohomSuccSetoid (coneNonneg f) 0)) (Subtype.ext rfl)
      map_add' := fun x y => by
        induction x using Quotient.ind with | _ p =>
        induction y using Quotient.ind with | _ q =>
        exact congrArg (Quotient.mk (cohomSuccSetoid (coneNonneg f) 0))
          (Subtype.ext (Prod.ext rfl (add_zero (0 : (A.obj 2).carrier)).symm)) }
  map_act g x := by
    induction x using Quotient.ind with | _ b =>
    exact congrArg (Quotient.mk (cohomSuccSetoid (coneNonneg f) 0))
      (Subtype.ext (Prod.ext rfl (by
        show (0 : (A.obj 2).carrier) = (A.obj 2).act g 0
        have h := (A.obj 2).act_add g 0 0
        rw [add_zero] at h
        exact (add_left_cancel (by rw [add_zero]; exact h.symm)).symm)))

/-- Projection `H¹(Cone f) → H²(A)`, `[(b, a)] ↦ [a]`. -/
def coneProj1 {G : Type*} [Group G] {A B : NonnegComplex G} (f : CochainMap A B) :
    GHom (coneCohomSucc f 0) (cohomSucc A 1) where
  toAddHom :=
    { toFun := Quotient.lift
        (fun p => Quotient.mk (cohomSuccSetoid A 1)
          ⟨p.1.2, by
            have h := congrArg Prod.snd p.2
            dsimp [coneNonneg] at h
            exact neg_eq_zero.mp h⟩)
        (fun p q ⟨w, hw⟩ => Quotient.sound ⟨-w.2, by
          have h := congrArg Prod.snd hw
          dsimp [coneNonneg] at h
          rw [map_neg]; exact h⟩)
      map_zero' := congrArg (Quotient.mk (cohomSuccSetoid A 1)) (Subtype.ext rfl)
      map_add' := fun x y => by
        induction x using Quotient.ind with | _ p =>
        induction y using Quotient.ind with | _ q =>
        exact congrArg (Quotient.mk (cohomSuccSetoid A 1)) (Subtype.ext rfl) }
  map_act g x := by
    induction x using Quotient.ind with | _ p =>
    exact congrArg (Quotient.mk (cohomSuccSetoid A 1)) (Subtype.ext rfl)

/-- Canonical `G`-homomorphism `H⁰(τ_{≤ 1} A) → H⁰(A)`. -/
def truncCohom0 {G : Type*} [Group G] (A : NonnegComplex G) :
    GHom (cohom0 (truncLe1 A)) (cohom0 A) :=
  cohomMap0 (truncLe1Incl A)

/-- Canonical `G`-homomorphism `H¹(τ_{≤ 1} A) → H¹(A)`. -/
def truncCohom1 {G : Type*} [Group G] (A : NonnegComplex G) :
    GHom (cohomSucc (truncLe1 A) 0) (cohomSucc A 0) :=
  cohomMapSucc (truncLe1Incl A) 0

/-- Canonical comparison map `H⁰(Cone(τ_{≤ 1} f)) → H⁰(Cone f)`. -/
def coneTruncComp0 {G : Type*} [Group G] {A B : NonnegComplex G} (f : CochainMap A B) :
    GHom (coneCohom0 (truncLe1Map f)) (coneCohom0 f) where
  toAddHom :=
    { toFun := Quotient.lift
        (fun p => Quotient.mk (coneCohom0Setoid f)
          ⟨(p.1.1, p.1.2.1), Prod.ext
            (by
              have h := congrArg Prod.fst p.2
              dsimp [coneNonneg, truncLe1, truncLe1Map] at h
              exact congrArg Subtype.val h)
            (by
              show -((A.d 1).toAddHom p.1.2.1) = 0
              rw [p.1.2.2, neg_zero])⟩)
        (fun p q ⟨a, ha⟩ => Quotient.sound ⟨a, Prod.ext
          (by have h := congrArg Prod.fst ha; exact h)
          (by
            have h := congrArg Prod.snd ha
            dsimp [coneDNeg1, truncLe1] at h
            exact congrArg Subtype.val h)⟩)
      map_zero' := congrArg (Quotient.mk (coneCohom0Setoid f)) (Subtype.ext rfl)
      map_add' := fun x y => by
        induction x using Quotient.ind with | _ p =>
        induction y using Quotient.ind with | _ q =>
        exact congrArg (Quotient.mk (coneCohom0Setoid f)) (Subtype.ext rfl) }
  map_act g x := by
    induction x using Quotient.ind with | _ p =>
    exact congrArg (Quotient.mk (coneCohom0Setoid f)) (Subtype.ext rfl)

/-- Canonical comparison map `H¹(Cone(τ_{≤ 1} f)) → Ker(H¹(Cone f) → H²(A))`. -/
def coneTruncComp1ToKer {G : Type*} [Group G] {A B : NonnegComplex G} (f : CochainMap A B) :
    GHom (coneCohomSucc (truncLe1Map f) 0) (KerGMod (coneProj1 f)) where
  toAddHom :=
    { toFun := Quotient.lift
        (fun p => ⟨Quotient.mk (cohomSuccSetoid (coneNonneg f) 0)
          ⟨(p.1.1.1, 0), Prod.ext
            (by show (B.d 1).toAddHom p.1.1.1 + (f.f 2).toAddHom 0 = 0
                rw [p.1.1.2, map_zero, add_zero])
            (by show -((A.d 2).toAddHom 0) = 0; rw [map_zero, neg_zero])⟩,
          congrArg (Quotient.mk (cohomSuccSetoid A 1)) (Subtype.ext rfl)⟩)
        (fun p q ⟨w, hw⟩ => Subtype.ext (Quotient.sound ⟨(w.1, w.2.1), Prod.ext
          (by
            have h := congrArg Prod.fst hw
            dsimp [coneNonneg, truncLe1, truncLe1Map] at h
            exact congrArg Subtype.val h)
          (by
            show -((A.d 1).toAddHom w.2.1) = 0 - 0
            rw [w.2.2, neg_zero, sub_self])⟩))
      map_zero' := Subtype.ext (congrArg (Quotient.mk (cohomSuccSetoid (coneNonneg f) 0))
        (Subtype.ext rfl))
      map_add' := fun x y => by
        induction x using Quotient.ind with | _ p =>
        induction y using Quotient.ind with | _ q =>
        exact Subtype.ext (congrArg (Quotient.mk (cohomSuccSetoid (coneNonneg f) 0))
          (Subtype.ext (Prod.ext rfl (add_zero (0 : (A.obj 2).carrier)).symm))) }
  map_act g x := by
    induction x using Quotient.ind with | _ p =>
    exact Subtype.ext (congrArg (Quotient.mk (cohomSuccSetoid (coneNonneg f) 0))
      (Subtype.ext (Prod.ext rfl (by
        show (0 : (A.obj 2).carrier) = (A.obj 2).act g 0
        have h := (A.obj 2).act_add g 0 0
        rw [add_zero] at h
        exact (add_left_cancel (by rw [add_zero]; exact h.symm)).symm))))

/-- Canonical map `H¹(Cone(τ_{≤ 1} f)) → H¹(B)_free` induced by `toFree (cohomSucc B 0)`
    whenever `e₁ : H¹(Cone f) → H¹(B) ⊗_ℤ ℚ` identifies `coneIncl1 f` with `toRat`. -/
def coneTruncToFree {G : Type*} [Group G] {A B : NonnegComplex G} (f : CochainMap A B)
    (e₁ : GHom (coneCohomSucc f 0) (ratGMod (cohomSucc B 0)))
    (he₁_comm : ∀ b : (cohomSucc B 0).carrier,
      e₁.toAddHom ((coneIncl1 f).toAddHom b) = (toRat (cohomSucc B 0)).toAddHom b) :
    GHom (coneCohomSucc (truncLe1Map f) 0) (freeGMod (cohomSucc B 0)) where
  toAddHom :=
    { toFun := Quotient.lift
        (fun p => (toFree (cohomSucc B 0)).toAddHom (Quotient.mk (cohomSuccSetoid B 0) p.1.1))
        (fun p q ⟨w, hw⟩ => by
          have h1 : (B.d 0).toAddHom w.1 + (f.f 1).toAddHom w.2.1 = p.1.1.1 - q.1.1.1 := by
            have h := congrArg Prod.fst hw
            dsimp [coneNonneg, truncLe1, truncLe1Map] at h
            exact congrArg Subtype.val h
          let bp : (cohomSucc B 0).carrier := Quotient.mk (cohomSuccSetoid B 0) p.1.1
          let bq : (cohomSucc B 0).carrier := Quotient.mk (cohomSuccSetoid B 0) q.1.1
          have hdiff : bp - bq =
              (cohomMapSucc f 0).toAddHom (Quotient.mk (cohomSuccSetoid A 0) w.2) := by
            apply Quotient.sound
            refine ⟨w.1, ?_⟩
            show (B.d 0).toAddHom w.1 = (p.1.1.1 + -q.1.1.1) - (f.f 1).toAddHom w.2.1
            rw [← sub_eq_add_neg, ← h1, add_sub_cancel_right]
          have hcone0 : (coneIncl1 f).toAddHom (bp - bq) = 0 := by
            rw [hdiff]
            apply Quotient.sound
            refine ⟨(0, w.2.1), Prod.ext ?_ ?_⟩
            · show (B.d 0).toAddHom 0 + (f.f 1).toAddHom w.2.1 = (f.f 1).toAddHom w.2.1 - 0
              rw [map_zero, zero_add, sub_zero]
            · show -((A.d 1).toAddHom w.2.1) = 0 - 0
              rw [w.2.2, neg_zero, sub_self]
          have hrat0 : (toRat (cohomSucc B 0)).toAddHom (bp - bq) = 0 := by
            rw [← he₁_comm, hcone0, map_zero]
          change Quotient.mk (ratSetoid (cohomSucc B 0)) (bp - bq, ⟨1, Nat.zero_lt_one⟩) =
            Quotient.mk (ratSetoid (cohomSucc B 0)) (0, ⟨1, Nat.zero_lt_one⟩) at hrat0
          have hrel := Quotient.exact hrat0
          rcases hrel with ⟨k, hk⟩
          apply Quotient.sound
          refine ⟨k, ?_⟩
          dsimp only at hk
          rw [Nat.mul_one, nsmul_zero] at hk
          exact hk)
      map_zero' := rfl
      map_add' := fun x y => by
        induction x using Quotient.ind with | _ p =>
        induction y using Quotient.ind with | _ q =>
        rfl }
  map_act g x := by
    induction x using Quotient.ind with | _ p =>
    rfl

/-! ### 5. Main Theorem -/

/-- Complete resolution of both questions on obtaining the 6-term Galois-module exact sequence
    `0 → μ_∞ → k̄[X]* → k̄[X]* ⊗ ℚ → H¹(X̄, μ_∞) → Pic(X̄) → Pic(X̄)_free → 0`
    both directly from the Kummer exact sequence and via the derived mapping cone
    `D = Cone(τ_{≤ 1} Rπ_* μ_∞ → τ_{≤ 1} Rπ_* 𝔾_m)`:
    1. (Question 1 — Exactness and Kernel Identification) For any `G`-module `M` and exact sequence
       `H¹ → M → M ⊗ ℚ → H²`, `Ker(M → M ⊗ ℚ) = M_tors`, the canonical `G`-homomorphism
       `freeToKer : M_free → Ker(M ⊗ ℚ → H²)` is bijective (without assuming `H² = 0`), and
       `H¹ → M → M_free → 0` is exact at `M` and surjective onto `M_free`.
    2. (Question 1 — Refutation of `H² = 0` and `Pic ⊗ ℚ ≅ Pic_free`) For `M = ℤ` (modeling
       `Pic(ℙ¹) ≅ ℤ`), there is no bijective additive homomorphism `ℤ ⊗ ℚ → ℤ_free`, and in any
       exact sequence `ℤ → ℤ ⊗ ℚ → H²`, `H²` is necessarily nonzero.
    3. (Question 2 — Mapping Cone of Canonical Truncation `D = Cone(τ_{≤ 1} f)`) For any cochain
       map `f : A → B` of non-negative complexes of `G`-modules, `D = Cone(τ_{≤ 1} f)` has
       vanishing cohomology in degrees `≥ 2`, an exact mapping-cone long exact sequence
       `0 → H⁻¹(D) → H⁰(A) → H⁰(B) → H⁰(D) → H¹(A) → H¹(B) → H¹(D) → 0`, and canonical
       `G`-equivariant comparison isomorphisms `H⁰(D) ≃ H⁰(Cone f)` and
       `H¹(D) ≃ Ker(H¹(Cone f) → H²(A))`, eliminating any need for an explicit injective resolution.
    4. (Question 2 — Exact Identification with the 6-Term Sequence) Whenever `H⁰(f)` is injective
       and `Hⁱ(Cone f) ≃ Hⁱ(B) ⊗ ℚ` (`i = 0, 1`) compatibly with `Hⁱ(B) → Hⁱ(Cone f)`, we have
       `H⁻¹(D) = 0`, `H⁰(D) ≃ H⁰(B) ⊗ ℚ`, `H¹(D) ≃ H¹(B)_free`, and the resulting 6-term
       `G`-module sequence is exact at every term. -/
theorem main :
    (∀ (G : Type*) [Group G] (H1 M H2 : GModule G)
      (β : GHom H1 M) (δ : GHom (ratGMod M) H2),
      ExactAt β (toRat M) → ExactAt (toRat M) δ →
      (∀ m : M.carrier, (toRat M).toAddHom m = 0 ↔ ∃ n : PosNat, n.1 • m = 0) ∧
      (∀ hcomp : ∀ m : M.carrier, δ.toAddHom ((toRat M).toAddHom m) = 0,
        Function.Bijective (freeToKer M H2 δ hcomp).toAddHom) ∧
      ExactAt β (toFree M) ∧
      Function.Surjective (toFree M).toAddHom) ∧
    (∀ (G : Type*) [Group G],
      (¬ ∃ φ : (ratGMod (intTrivGMod G)).carrier →+ (freeGMod (intTrivGMod G)).carrier,
          Function.Bijective φ) ∧
      (∀ (H2 : GModule G) (δ : GHom (ratGMod (intTrivGMod G)) H2),
        ExactAt (toRat (intTrivGMod G)) δ → ∃ y : H2.carrier, y ≠ 0)) ∧
    (∀ (G : Type*) [Group G] (A B : NonnegComplex G) (f : CochainMap A B),
      Function.Injective (coneProjNeg1 (truncLe1Map f)).toAddHom ∧
      ExactAt (coneProjNeg1 (truncLe1Map f)) (cohomMap0 (truncLe1Map f)) ∧
      ExactAt (cohomMap0 (truncLe1Map f)) (coneIncl0 (truncLe1Map f)) ∧
      ExactAt (coneIncl0 (truncLe1Map f)) (coneProj0 (truncLe1Map f)) ∧
      ExactAt (coneProj0 (truncLe1Map f)) (cohomMapSucc (truncLe1Map f) 0) ∧
      ExactAt (cohomMapSucc (truncLe1Map f) 0) (coneIncl1 (truncLe1Map f)) ∧
      Function.Surjective (coneIncl1 (truncLe1Map f)).toAddHom ∧
      (∀ n : ℕ, ∀ x : (coneCohomSucc (truncLe1Map f) (n + 1)).carrier, x = 0) ∧
      Function.Bijective (truncCohom0 A).toAddHom ∧
      Function.Bijective (truncCohom1 A).toAddHom ∧
      Function.Bijective (coneTruncComp0 f).toAddHom ∧
      Function.Bijective (coneTruncComp1ToKer f).toAddHom) ∧
    (∀ (G : Type*) [Group G] (A B : NonnegComplex G) (f : CochainMap A B)
      (e₀ : GHom (coneCohom0 f) (ratGMod (cohom0 B)))
      (e₁ : GHom (coneCohomSucc f 0) (ratGMod (cohomSucc B 0))),
      Function.Injective (cohomMap0 f).toAddHom →
      Function.Bijective e₀.toAddHom →
      (∀ b : (cohom0 B).carrier,
        e₀.toAddHom ((coneIncl0 f).toAddHom b) = (toRat (cohom0 B)).toAddHom b) →
      Function.Bijective e₁.toAddHom →
      (∀ b : (cohomSucc B 0).carrier,
        e₁.toAddHom ((coneIncl1 f).toAddHom b) = (toRat (cohomSucc B 0)).toAddHom b) →
      (∀ x : (coneCohomNeg1 (truncLe1Map f)).carrier, x = 0) ∧
      Function.Bijective (e₀.comp (coneTruncComp0 f)).toAddHom ∧
      (∀ he₁_comm : ∀ b : (cohomSucc B 0).carrier,
          e₁.toAddHom ((coneIncl1 f).toAddHom b) = (toRat (cohomSucc B 0)).toAddHom b,
        Function.Bijective (coneTruncToFree f e₁ he₁_comm).toAddHom) ∧
      ExactAt (cohomMap0 f) (toRat (cohom0 B)) ∧
      ExactAt (cohomMapSucc f 0) (toFree (cohomSucc B 0)) ∧
      Function.Surjective (toFree (cohomSucc B 0)).toAddHom) := by
  sorry

end OMA.S_mo_397995
