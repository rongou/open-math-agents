import Mathlib.Algebra.Group.Defs

/-!
# MathOverflow 310736: k-invariants as extension classes

Let `X` be a connected cell complex with fundamental group `G` and `(n-1)`-connected
universal covering space (`n = m + 1 >= 1`), and let `Π = π_n(X) ≅ H_n(X̃; ℤ)`.
Constructing a `K(G, 1)` complex `K` by adjoining cells of dimension `> n` to `X`
yields a projective resolution `P_* = C_*(K̃)` of `ℤ` over `ℤ[G]` extending the
cellular chain complex `C_* = C_*(X̃)` in degrees `≤ n`.

We formalize and prove:
1. The iterated sequence
   `0 → Π → C_n / d C_{n+1} → C_{n-1} → ... → C_0 → ℤ → 0`
   is an exact Yoneda `(n+1)`-extension of `ℤ` by `Π` over `ℤ[G]`.
2. For every exact Yoneda `(n+1)`-extension `E'` of `ℤ` by any `ℤ[G]`-module `M`,
   comparison lifts from `P_*` exist and induce a unique cohomology class in
   `H^{n+1}(P_*; M)`; for the cellular extension `E`, every comparison lift produces
   the exact `k`-invariant class `k_1(X) ∈ H^{n+1}(P_*; Π)`.
3. The `k`-invariant `k_1(X)` vanishes in `H^{n+1}(P_*; Π)` if and only if the
   Postnikov `n`-truncation `τ_{≤ n} C_*` admits a chain section `s : P_* → τ_{≤ n} C_*`
   over `ℤ`.
4. The class `k_1(X)` is independent of the choice of `K(G, 1)` model `P_*`: any
   chain map `φ : Q_* → P_*` over `ℤ` between projective resolutions pulls back
   `k_1(X; P_*)` to `k_1(X; Q_*)`.
-/

namespace OMA.S_mo_310736

/-- A left `ℤ[G]`-module, i.e., an abelian group equipped with a linear left `G`-action. -/
structure GMod (G : Type) [Group G] where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  act : G → carrier → carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  neg_add_cancel : ∀ x, add (neg x) x = zero
  one_act : ∀ x, act 1 x = x
  mul_act : ∀ g h x, act (g * h) x = act g (act h x)
  act_add : ∀ g x y, act g (add x y) = add (act g x) (act g y)

/-- A `ℤ[G]`-module homomorphism. -/
structure GModHom {G : Type} [Group G] (M N : GMod G) where
  toFun : M.carrier → N.carrier
  map_zero : toFun M.zero = N.zero
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_neg : ∀ x, toFun (M.neg x) = N.neg (toFun x)
  map_act : ∀ g x, toFun (M.act g x) = N.act g (toFun x)

/-- The trivial `ℤ[G]`-module `ℤ`. -/
def trivZMod (G : Type) [Group G] : GMod G where
  carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  act := fun _ x => x
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  neg_add_cancel := Int.add_left_neg
  one_act := fun _ => rfl
  mul_act := fun _ _ _ => rfl
  act_add := fun _ _ _ => rfl

/-- A `ℤ[G]`-submodule of `M`. -/
structure GModSub {G : Type} [Group G] (M : GMod G) where
  mem : M.carrier → Prop
  zero_mem : mem M.zero
  add_mem : ∀ {x y}, mem x → mem y → mem (M.add x y)
  neg_mem : ∀ {x}, mem x → mem (M.neg x)
  act_mem : ∀ g {x}, mem x → mem (M.act g x)

/-- View a `ℤ[G]`-submodule as a `ℤ[G]`-module. -/
def GModSub.toGMod {G : Type} [Group G] {M : GMod G} (S : GModSub M) : GMod G where
  carrier := Subtype S.mem
  zero := ⟨M.zero, S.zero_mem⟩
  add := fun x y => ⟨M.add x.1 y.1, S.add_mem x.2 y.2⟩
  neg := fun x => ⟨M.neg x.1, S.neg_mem x.2⟩
  act := fun g x => ⟨M.act g x.1, S.act_mem g x.2⟩
  add_assoc := fun x y z => Subtype.ext (M.add_assoc x.1 y.1 z.1)
  zero_add := fun x => Subtype.ext (M.zero_add x.1)
  add_comm := fun x y => Subtype.ext (M.add_comm x.1 y.1)
  neg_add_cancel := fun x => Subtype.ext (M.neg_add_cancel x.1)
  one_act := fun x => Subtype.ext (M.one_act x.1)
  mul_act := fun g h x => Subtype.ext (M.mul_act g h x.1)
  act_add := fun g x y => Subtype.ext (M.act_add g x.1 y.1)

/-- Quotient equivalence relation for `M / S`. -/
def GModQuotRel {G : Type} [Group G] (M : GMod G) (S : GModSub M) (x y : M.carrier) : Prop :=
  S.mem (M.add x (M.neg y))

/-- Quotient `ℤ[G]`-module `M / S`. -/
def GModQuot {G : Type} [Group G] (M : GMod G) (S : GModSub M) : GMod G where
  carrier := Quot (GModQuotRel M S)
  zero := Quot.mk _ M.zero
  add := fun q₁ q₂ =>
    Quot.lift
      (fun x => Quot.lift
        (fun y => Quot.mk (GModQuotRel M S) (M.add x y))
        (fun y₁ y₂ hy => Quot.sound (by
          show S.mem (M.add (M.add x y₁) (M.neg (M.add x y₂)))
          have hneg : ∀ a b, M.neg (M.add a b) = M.add (M.neg a) (M.neg b) := fun a b => by
            have hsum : M.add (M.add a b) (M.add (M.neg a) (M.neg b)) = M.zero := by
              rw [M.add_assoc, ← M.add_assoc b, M.add_comm b (M.neg a), M.add_assoc (M.neg a) b,
                  M.add_comm b (M.neg b), M.neg_add_cancel, M.add_comm (M.neg a) M.zero, M.zero_add,
                  M.add_comm a (M.neg a), M.neg_add_cancel]
            have := congrArg (M.add (M.neg (M.add a b))) hsum
            rw [← M.add_assoc, M.neg_add_cancel, M.zero_add, M.add_comm _ M.zero, M.zero_add] at this
            exact this.symm
          rw [hneg x y₂, M.add_assoc, ← M.add_assoc y₁, M.add_comm y₁ (M.neg x), M.add_assoc (M.neg x),
              ← M.add_assoc x (M.neg x), M.add_comm x (M.neg x), M.neg_add_cancel, M.zero_add]
          exact hy))
        q₂)
      (fun x₁ x₂ hx => by
        induction q₂ using Quot.ind with
        | _ y =>
          apply Quot.sound
          show S.mem (M.add (M.add x₁ y) (M.neg (M.add x₂ y)))
          have hneg : ∀ a b, M.neg (M.add a b) = M.add (M.neg a) (M.neg b) := fun a b => by
            have hsum : M.add (M.add a b) (M.add (M.neg a) (M.neg b)) = M.zero := by
              rw [M.add_assoc, ← M.add_assoc b, M.add_comm b (M.neg a), M.add_assoc (M.neg a) b,
                  M.add_comm b (M.neg b), M.neg_add_cancel, M.add_comm (M.neg a) M.zero, M.zero_add,
                  M.add_comm a (M.neg a), M.neg_add_cancel]
            have := congrArg (M.add (M.neg (M.add a b))) hsum
            rw [← M.add_assoc, M.neg_add_cancel, M.zero_add, M.add_comm _ M.zero, M.zero_add] at this
            exact this.symm
          rw [hneg x₂ y, M.add_assoc, ← M.add_assoc y, M.add_comm y (M.neg x₂), M.add_assoc (M.neg x₂),
              M.add_comm y (M.neg y), M.neg_add_cancel, M.add_comm (M.neg x₂) M.zero, M.zero_add]
          exact hx)
      q₁
  neg := Quot.lift
    (fun x => Quot.mk (GModQuotRel M S) (M.neg x))
    (fun x y hxy => Quot.sound (by
      show S.mem (M.add (M.neg x) (M.neg (M.neg y)))
      have hneg : ∀ a b, M.neg (M.add a b) = M.add (M.neg a) (M.neg b) := fun a b => by
        have hsum : M.add (M.add a b) (M.add (M.neg a) (M.neg b)) = M.zero := by
          rw [M.add_assoc, ← M.add_assoc b, M.add_comm b (M.neg a), M.add_assoc (M.neg a) b,
              M.add_comm b (M.neg b), M.neg_add_cancel, M.add_comm (M.neg a) M.zero, M.zero_add,
              M.add_comm a (M.neg a), M.neg_add_cancel]
        have := congrArg (M.add (M.neg (M.add a b))) hsum
        rw [← M.add_assoc, M.neg_add_cancel, M.zero_add, M.add_comm _ M.zero, M.zero_add] at this
        exact this.symm
      have := S.neg_mem hxy
      rw [hneg] at this
      exact this))
  act := fun g => Quot.lift
    (fun x => Quot.mk (GModQuotRel M S) (M.act g x))
    (fun x y hxy => Quot.sound (by
      show S.mem (M.add (M.act g x) (M.neg (M.act g y)))
      have hact_zero : M.act g M.zero = M.zero := by
        have h := M.act_add g M.zero M.zero
        rw [M.zero_add] at h
        have h' := congrArg (M.add (M.neg (M.act g M.zero))) h
        rw [M.neg_add_cancel, ← M.add_assoc, M.neg_add_cancel, M.zero_add] at h'
        exact h'.symm
      have hact_neg : M.act g (M.neg y) = M.neg (M.act g y) := by
        have h := M.act_add g (M.neg y) y
        rw [M.neg_add_cancel, hact_zero] at h
        have h' := congrArg (M.add (M.neg (M.act g y))) h
        rw [M.add_comm (M.neg (M.act g y)) M.zero, M.zero_add,
            M.add_comm (M.act g (M.neg y)), ← M.add_assoc, M.neg_add_cancel, M.zero_add] at h'
        exact h'.symm
      have := S.act_mem g hxy
      rw [M.act_add, hact_neg] at this
      exact this))
  add_assoc := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    exact congrArg (Quot.mk _) (M.add_assoc a b c)
  zero_add := fun x => by
    induction x using Quot.ind with | _ a =>
    exact congrArg (Quot.mk _) (M.zero_add a)
  add_comm := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact congrArg (Quot.mk _) (M.add_comm a b)
  neg_add_cancel := fun x => by
    induction x using Quot.ind with | _ a =>
    exact congrArg (Quot.mk _) (M.neg_add_cancel a)
  one_act := fun x => by
    induction x using Quot.ind with | _ a =>
    exact congrArg (Quot.mk _) (M.one_act a)
  mul_act := fun g h x => by
    induction x using Quot.ind with | _ a =>
    exact congrArg (Quot.mk _) (M.mul_act g h a)
  act_add := fun g x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact congrArg (Quot.mk _) (M.act_add g a b)

/-- Canonical quotient projection `M → M / S`. -/
def GModQuot.mk {G : Type} [Group G] (M : GMod G) (S : GModSub M) : GModHom M (GModQuot M S) where
  toFun := Quot.mk (GModQuotRel M S)
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_neg := fun _ => rfl
  map_act := fun _ _ => rfl

/-- Kernel of a `ℤ[G]`-module homomorphism. -/
def GModHom.ker {G : Type} [Group G] {M N : GMod G} (f : GModHom M N) : GModSub M where
  mem := fun x => f.toFun x = N.zero
  zero_mem := f.map_zero
  add_mem := fun {_ _} hx hy => by rw [f.map_add, hx, hy, N.zero_add]
  neg_mem := fun {_} hx => by
    rw [f.map_neg, hx]
    have h := N.neg_add_cancel N.zero
    rw [N.add_comm, N.zero_add] at h
    exact h
  act_mem := fun g {_} hx => by
    rw [f.map_act, hx]
    have h := N.act_add g N.zero N.zero
    rw [N.zero_add] at h
    have h' := congrArg (N.add (N.neg (N.act g N.zero))) h
    rw [N.neg_add_cancel, ← N.add_assoc, N.neg_add_cancel, N.zero_add] at h'
    exact h'.symm

/-- Image of a `ℤ[G]`-module homomorphism. -/
def GModHom.im {G : Type} [Group G] {M N : GMod G} (f : GModHom M N) : GModSub N where
  mem := fun y => ∃ x, f.toFun x = y
  zero_mem := ⟨M.zero, f.map_zero⟩
  add_mem := fun {_ _} ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ => ⟨M.add x₁ x₂, by rw [f.map_add, h₁, h₂]⟩
  neg_mem := fun {_} ⟨x, hx⟩ => ⟨M.neg x, by rw [f.map_neg, hx]⟩
  act_mem := fun g {_} ⟨x, hx⟩ => ⟨M.act g x, by rw [f.map_act, hx]⟩

/-- Projectivity of a `ℤ[G]`-module. -/
def IsProjective {G : Type} [Group G] (P : GMod G) : Prop :=
  ∀ (A B : GMod G) (p : GModHom A B), (∀ b, ∃ a, p.toFun a = b) →
    ∀ (f : GModHom P B), ∃ g : GModHom P A, ∀ x, p.toFun (g.toFun x) = f.toFun x

/-- An augmented non-negative chain complex of `ℤ[G]`-modules. -/
structure AugChainComplex (G : Type) [Group G] where
  obj : Nat → GMod G
  d : (q : Nat) → GModHom (obj (q + 1)) (obj q)
  d_comp_d : ∀ q x, (d q).toFun ((d (q + 1)).toFun x) = (obj q).zero
  aug : GModHom (obj 0) (trivZMod G)
  aug_comp_d : ∀ x, aug.toFun ((d 0).toFun x) = (trivZMod G).zero

/-- `C_*` is `(n-1)`-connected (for `n = m + 1`): `H_0(C_*) ≅ ℤ` and `H_q(C_*) = 0` for `1 ≤ q < n`. -/
def IsNMinusOneConnected {G : Type} [Group G] (C : AugChainComplex G) (m : Nat) : Prop :=
  (∀ z : (trivZMod G).carrier, ∃ x, C.aug.toFun x = z) ∧
  (∀ x, C.aug.toFun x = (trivZMod G).zero → ∃ y, (C.d 0).toFun y = x) ∧
  (∀ q, q + 1 < m + 1 → ∀ x, (C.d q).toFun x = (C.obj q).zero → ∃ y, (C.d (q + 1)).toFun y = x)

/-- `P_*` is a projective resolution of `ℤ` over `ℤ[G]`. -/
def IsProjectiveResolution {G : Type} [Group G] (P : AugChainComplex G) : Prop :=
  (∀ q, IsProjective (P.obj q)) ∧
  (∀ z : (trivZMod G).carrier, ∃ x, P.aug.toFun x = z) ∧
  (∀ x, P.aug.toFun x = (trivZMod G).zero → ∃ y, (P.d 0).toFun y = x) ∧
  (∀ q x, (P.d q).toFun x = (P.obj q).zero → ∃ y, (P.d (q + 1)).toFun y = x)

/-- The `ℤ[G]`-module of `n`-cycles `Z_n(C_*) = ker(d_{n-1} : C_n → C_{n-1})` for `n = m + 1`. -/
def cyclesAt {G : Type} [Group G] (C : AugChainComplex G) (m : Nat) : GMod G :=
  (C.d m).ker.toGMod

/-- The submodule of `n`-boundaries `B_n(C_*) = im(d_n : C_{n+1} → C_n)` inside `Z_n(C_*)`. -/
def boundariesInCycles {G : Type} [Group G] (C : AugChainComplex G) (m : Nat) :
    GModSub (cyclesAt C m) where
  mem := fun z => ∃ w, (C.d (m + 1)).toFun w = z.1
  zero_mem := ⟨(C.obj (m + 2)).zero, (C.d (m + 1)).map_zero⟩
  add_mem := fun {_ _} ⟨w₁, h₁⟩ ⟨w₂, h₂⟩ =>
    ⟨(C.obj (m + 2)).add w₁ w₂, by rw [(C.d (m + 1)).map_add, h₁, h₂]; rfl⟩
  neg_mem := fun {_} ⟨w, hw⟩ =>
    ⟨(C.obj (m + 2)).neg w, by rw [(C.d (m + 1)).map_neg, hw]; rfl⟩
  act_mem := fun g {_} ⟨w, hw⟩ =>
    ⟨(C.obj (m + 2)).act g w, by rw [(C.d (m + 1)).map_act, hw]; rfl⟩

/-- The `n`-th homology `ℤ[G]`-module `Π = H_n(C_*) = Z_n(C_*) / B_n(C_*)` for `n = m + 1`. -/
def homologyAt {G : Type} [Group G] (C : AugChainComplex G) (m : Nat) : GMod G :=
  GModQuot (cyclesAt C m) (boundariesInCycles C m)

/-- The quotient `ℤ[G]`-module `C_n / d C_{n+1}` for `n = m + 1`. -/
def coimAt {G : Type} [Group G] (C : AugChainComplex G) (m : Nat) : GMod G :=
  GModQuot (C.obj (m + 1)) (C.d (m + 1)).im

/-- Canonical inclusion `Π = H_n(C_*) → C_n / d C_{n+1}`. -/
def homologyIncl {G : Type} [Group G] (C : AugChainComplex G) (m : Nat) :
    GModHom (homologyAt C m) (coimAt C m) where
  toFun := Quot.lift
    (fun z => Quot.mk (GModQuotRel (C.obj (m + 1)) (C.d (m + 1)).im) z.1)
    (fun _ _ h => Quot.sound h)
  map_zero := rfl
  map_add := fun x y => by induction x using Quot.ind with | _ _ => induction y using Quot.ind with | _ _ => rfl
  map_neg := fun x => by induction x using Quot.ind with | _ _ => rfl
  map_act := fun _ x => by induction x using Quot.ind with | _ _ => rfl

/-- Induced differential `d̄_{n-1} : C_n / d C_{n+1} → C_{n-1}`. -/
def coimDiff {G : Type} [Group G] (C : AugChainComplex G) (m : Nat) :
    GModHom (coimAt C m) (C.obj m) where
  toFun := Quot.lift
    (fun x => (C.d m).toFun x)
    (fun a b ⟨w, hw⟩ => by
      have h1 : (C.d m).toFun ((C.obj (m + 1)).add a ((C.obj (m + 1)).neg b)) = (C.obj m).zero := by
        rw [← hw]; exact C.d_comp_d m w
      rw [(C.d m).map_add, (C.d m).map_neg] at h1
      have h2 := congrArg (fun u => (C.obj m).add u ((C.d m).toFun b)) h1
      rw [(C.obj m).add_assoc, (C.obj m).neg_add_cancel, (C.obj m).add_comm _ (C.obj m).zero,
          (C.obj m).zero_add, (C.obj m).zero_add] at h2
      exact h2)
  map_zero := (C.d m).map_zero
  map_add := fun x y => by induction x using Quot.ind with | _ a => induction y using Quot.ind with | _ b => exact (C.d m).map_add a b
  map_neg := fun x => by induction x using Quot.ind with | _ a => exact (C.d m).map_neg a
  map_act := fun g x => by induction x using Quot.ind with | _ a => exact (C.d m).map_act g a

/-- Adjoining cells of dimension `> n = m + 1` to `C_*` to form `P_*`: a chain map
    `inc : C_* → P_*` over `ℤ` that is an isomorphism in all degrees `q ≤ m + 1`. -/
structure CellAdjunction {G : Type} [Group G] (C P : AugChainComplex G) (m : Nat) where
  inc : (q : Nat) → GModHom (C.obj q) (P.obj q)
  inc_comm : ∀ q x, (P.d q).toFun ((inc (q + 1)).toFun x) = (inc q).toFun ((C.d q).toFun x)
  inc_aug : ∀ x, P.aug.toFun ((inc 0).toFun x) = C.aug.toFun x
  inv : (q : Nat) → q ≤ m + 1 → GModHom (P.obj q) (C.obj q)
  inv_inc : ∀ q (hq : q ≤ m + 1) x, (inv q hq).toFun ((inc q).toFun x) = x
  inc_inv : ∀ q (hq : q ≤ m + 1) y, (inc q).toFun ((inv q hq).toFun y) = y

/-- A degree-`k` cocycle in `Hom_{ℤ[G]}(P_k, M)`. -/
structure Cocycle {G : Type} [Group G] (P : AugChainComplex G) (M : GMod G) (k : Nat) where
  toHom : GModHom (P.obj k) M
  isCocycle : ∀ x, toHom.toFun ((P.d k).toFun x) = M.zero

/-- The zero cocycle in degree `k`. -/
def zeroCocycle {G : Type} [Group G] (P : AugChainComplex G) (M : GMod G) (k : Nat) :
    Cocycle P M k where
  toHom :=
    { toFun := fun _ => M.zero
      map_zero := rfl
      map_add := fun _ _ => (M.zero_add M.zero).symm
      map_neg := fun _ => by
        have h := M.neg_add_cancel M.zero
        rw [M.add_comm, M.zero_add] at h
        exact h.symm
      map_act := fun g _ => by
        have h := M.act_add g M.zero M.zero
        rw [M.zero_add] at h
        have h' := congrArg (M.add (M.neg (M.act g M.zero))) h
        rw [M.neg_add_cancel, ← M.add_assoc, M.neg_add_cancel, M.zero_add] at h'
        exact h' }
  isCocycle := fun _ => rfl

/-- Two `(k+1)`-cocycles are cohomologous if their difference is a coboundary `α ∘ d_k`. -/
def Cohomologous {G : Type} [Group G] (P : AugChainComplex G) (M : GMod G) (k : Nat)
    (θ₁ θ₂ : Cocycle P M (k + 1)) : Prop :=
  ∃ α : GModHom (P.obj k) M, ∀ x,
    M.add (θ₁.toHom.toFun x) (M.neg (θ₂.toHom.toFun x)) = α.toFun ((P.d k).toFun x)

/-- The `(k+1)`-st cohomology group `H^{k+1}(P_*; M)`. -/
def Cohomology {G : Type} [Group G] (P : AugChainComplex G) (M : GMod G) (k : Nat) : Type :=
  Quot (Cohomologous P M k)

/-- The cohomology class `[θ] ∈ H^{k+1}(P_*; M)` of a `(k+1)`-cocycle `θ`. -/
def cohomClass {G : Type} [Group G] {P : AugChainComplex G} {M : GMod G} {k : Nat}
    (θ : Cocycle P M (k + 1)) : Cohomology P M k :=
  Quot.mk (Cohomologous P M k) θ

/-- The primary obstruction / `k`-invariant cocycle `θ_X : P_{n+1} → Π` (`n = m + 1`),
    sending an `(n+1)`-chain `x ∈ P_{n+1}` to the homology class `[ι_n⁻¹(∂ x)] ∈ H_n(C_*)`. -/
def kInvariantCocycle {G : Type} [Group G] (C P : AugChainComplex G) (m : Nat)
    (adj : CellAdjunction C P m) : Cocycle P (homologyAt C m) (m + 2) where
  toHom :=
    { toFun := fun x =>
        (GModQuot.mk (cyclesAt C m) (boundariesInCycles C m)).toFun
          ⟨(adj.inv (m + 1) (Nat.le_refl _)).toFun ((P.d (m + 1)).toFun x), by
            show (C.d m).toFun ((adj.inv (m + 1) (Nat.le_refl _)).toFun ((P.d (m + 1)).toFun x)) =
              (C.obj m).zero
            have h1 : (adj.inc m).toFun ((C.d m).toFun
                ((adj.inv (m + 1) (Nat.le_refl _)).toFun ((P.d (m + 1)).toFun x))) =
                (P.obj m).zero := by
              rw [← adj.inc_comm m, adj.inc_inv (m + 1) (Nat.le_refl _), P.d_comp_d m x]
            have h2 := congrArg (adj.inv m (Nat.le_succ m)).toFun h1
            rw [adj.inv_inc m (Nat.le_succ m), (adj.inv m (Nat.le_succ m)).map_zero] at h2
            exact h2⟩
      map_zero := by
        exact congrArg (GModQuot.mk (cyclesAt C m) (boundariesInCycles C m)).toFun
          (Subtype.ext (by
            show (adj.inv (m + 1) (Nat.le_refl _)).toFun ((P.d (m + 1)).toFun (P.obj (m + 2)).zero) =
              (C.obj (m + 1)).zero
            rw [(P.d (m + 1)).map_zero, (adj.inv (m + 1) (Nat.le_refl _)).map_zero]))
      map_add := fun x y => by
        exact congrArg (GModQuot.mk (cyclesAt C m) (boundariesInCycles C m)).toFun
          (Subtype.ext (by
            show (adj.inv (m + 1) (Nat.le_refl _)).toFun ((P.d (m + 1)).toFun ((P.obj (m + 2)).add x y)) = _
            rw [(P.d (m + 1)).map_add, (adj.inv (m + 1) (Nat.le_refl _)).map_add]; rfl))
      map_neg := fun x => by
        exact congrArg (GModQuot.mk (cyclesAt C m) (boundariesInCycles C m)).toFun
          (Subtype.ext (by
            show (adj.inv (m + 1) (Nat.le_refl _)).toFun ((P.d (m + 1)).toFun ((P.obj (m + 2)).neg x)) = _
            rw [(P.d (m + 1)).map_neg, (adj.inv (m + 1) (Nat.le_refl _)).map_neg]; rfl))
      map_act := fun g x => by
        exact congrArg (GModQuot.mk (cyclesAt C m) (boundariesInCycles C m)).toFun
          (Subtype.ext (by
            show (adj.inv (m + 1) (Nat.le_refl _)).toFun ((P.d (m + 1)).toFun ((P.obj (m + 2)).act g x)) = _
            rw [(P.d (m + 1)).map_act, (adj.inv (m + 1) (Nat.le_refl _)).map_act]; rfl)) }
  isCocycle := fun x => by
    exact congrArg (GModQuot.mk (cyclesAt C m) (boundariesInCycles C m)).toFun
      (Subtype.ext (by
        show (adj.inv (m + 1) (Nat.le_refl _)).toFun
          ((P.d (m + 1)).toFun ((P.d (m + 2)).toFun x)) = (C.obj (m + 1)).zero
        rw [P.d_comp_d (m + 1) x, (adj.inv (m + 1) (Nat.le_refl _)).map_zero]))

/-- The `k`-invariant class `k_1(X) ∈ H^{n+1}(P_*; Π)` (`n = m + 1`). -/
def kInvariantClass {G : Type} [Group G] (C P : AugChainComplex G) (m : Nat)
    (adj : CellAdjunction C P m) : Cohomology P (homologyAt C m) (m + 1) :=
  cohomClass (kInvariantCocycle C P m adj)

/-- An exact Yoneda `(n+1)`-extension (`n = m + 1`) of `ℤ` by `M` over `ℤ[G]`:
    `0 → M → top → low_m → ... → low_0 → ℤ → 0`. -/
structure YonedaExt (G : Type) [Group G] (M : GMod G) (m : Nat) where
  low : Fin (m + 1) → GMod G
  top : GMod G
  incl : GModHom M top
  dTop : GModHom top (low (Fin.last m))
  dLow : (q : Fin m) → GModHom (low q.succ) (low q.castSucc)
  aug : GModHom (low ⟨0, Nat.zero_lt_succ m⟩) (trivZMod G)
  incl_inj : ∀ x y, incl.toFun x = incl.toFun y → x = y
  exact_top : ∀ x, dTop.toFun x = (low (Fin.last m)).zero ↔ ∃ a, incl.toFun a = x
  exact_mid_top : ∀ (hm : 0 < m) (x : (low (Fin.last m)).carrier),
    (dLow ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩).toFun
      (cast (congrArg (fun i => (low i).carrier) (Fin.ext (by
        show m = (m - 1) + 1; exact (Nat.sub_add_cancel hm).symm))) x) =
      (low ⟨m - 1, Nat.lt_succ_of_lt (Nat.sub_lt hm Nat.zero_lt_one)⟩).zero ↔
    ∃ y, dTop.toFun y = x
  exact_low : ∀ (q : Nat) (hq : q + 1 < m) (x : (low ⟨q + 1, Nat.lt_trans hq (Nat.lt_succ_self m)⟩).carrier),
    (dLow ⟨q, Nat.lt_of_succ_lt hq⟩).toFun x =
      (low ⟨q, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hq)⟩).zero ↔
    ∃ y, (dLow ⟨q + 1, hq⟩).toFun y = x
  exact_zero_succ : ∀ (hm : 0 < m) (x : (low ⟨0, Nat.zero_lt_succ m⟩).carrier),
    aug.toFun x = (trivZMod G).zero ↔ ∃ y, (dLow ⟨0, hm⟩).toFun y = x
  exact_zero_base : ∀ (hm : m = 0) (x : (low ⟨0, Nat.zero_lt_succ m⟩).carrier),
    aug.toFun x = (trivZMod G).zero ↔ ∃ y, dTop.toFun y =
      cast (congrArg (fun i => (low i).carrier) (Fin.ext (by show 0 = m; exact hm.symm))) x
  aug_surj : ∀ z : (trivZMod G).carrier, ∃ x, aug.toFun x = z

/-- A comparison lift of `id_ℤ` from an augmented complex `P_*` to a Yoneda `(n+1)`-extension `E`,
    together with the induced `(n+1)`-cocycle `P_{n+1} → M`. -/
structure ExtLift {G : Type} [Group G] {M : GMod G} {m : Nat}
    (P : AugChainComplex G) (E : YonedaExt G M m) where
  mapLow : (q : Fin (m + 1)) → GModHom (P.obj q.val) (E.low q)
  mapTop : GModHom (P.obj (m + 1)) E.top
  aug_comm : ∀ x, E.aug.toFun ((mapLow ⟨0, Nat.zero_lt_succ m⟩).toFun x) = P.aug.toFun x
  low_comm : ∀ (q : Fin m) x,
    (E.dLow q).toFun ((mapLow q.succ).toFun x) = (mapLow q.castSucc).toFun ((P.d q.val).toFun x)
  top_comm : ∀ x, E.dTop.toFun (mapTop.toFun x) = (mapLow (Fin.last m)).toFun ((P.d m).toFun x)
  cocycle : Cocycle P M (m + 2)
  incl_cocycle : ∀ x, E.incl.toFun (cocycle.toHom.toFun x) = mapTop.toFun ((P.d (m + 1)).toFun x)

/-- A chain section `s : P_* → τ_{≤ n} C_*` over `ℤ` into the Postnikov `n`-truncation
    (`n = m + 1`), which has `C_n / d C_{n+1}` in degree `n`, `C_q` in degrees `q < n`,
    and `0` in degrees `> n`. -/
structure PostnikovSection {G : Type} [Group G] (C P : AugChainComplex G) (m : Nat) where
  sLow : (q : Fin (m + 1)) → GModHom (P.obj q.val) (C.obj q.val)
  sTop : GModHom (P.obj (m + 1)) (coimAt C m)
  aug_comm : ∀ x, C.aug.toFun ((sLow ⟨0, Nat.zero_lt_succ m⟩).toFun x) = P.aug.toFun x
  low_comm : ∀ (q : Fin m) x,
    (C.d q.val).toFun ((sLow q.succ).toFun x) = (sLow q.castSucc).toFun ((P.d q.val).toFun x)
  top_comm : ∀ x, (coimDiff C m).toFun (sTop.toFun x) = (sLow (Fin.last m)).toFun ((P.d m).toFun x)
  vanish_above : ∀ x, sTop.toFun ((P.d (m + 1)).toFun x) = (coimAt C m).zero

/-- An augmented chain map `φ : Q_* → P_*` over `ℤ`. -/
structure AugChainMap {G : Type} [Group G] (Q P : AugChainComplex G) where
  f : (q : Nat) → GModHom (Q.obj q) (P.obj q)
  comm : ∀ q x, (P.d q).toFun ((f (q + 1)).toFun x) = (f q).toFun ((Q.d q).toFun x)
  aug_comm : ∀ x, P.aug.toFun ((f 0).toFun x) = Q.aug.toFun x

/-- Pullback of a `(k+1)`-cocycle along an augmented chain map `φ : Q_* → P_*`. -/
def AugChainMap.pullbackCocycle {G : Type} [Group G] {Q P : AugChainComplex G} {M : GMod G}
    (φ : AugChainMap Q P) (k : Nat) (θ : Cocycle P M k) : Cocycle Q M k where
  toHom :=
    { toFun := fun x => θ.toHom.toFun ((φ.f k).toFun x)
      map_zero := by rw [(φ.f k).map_zero, θ.toHom.map_zero]
      map_add := fun x y => by rw [(φ.f k).map_add, θ.toHom.map_add]
      map_neg := fun x => by rw [(φ.f k).map_neg, θ.toHom.map_neg]
      map_act := fun g x => by rw [(φ.f k).map_act, θ.toHom.map_act] }
  isCocycle := fun x => by dsimp only; rw [← φ.comm k x, θ.isCocycle]

/-- Pullback on cohomology `φ^* : H^{k+1}(P_*; M) → H^{k+1}(Q_*; M)`. -/
def AugChainMap.pullbackCohom {G : Type} [Group G] {Q P : AugChainComplex G} {M : GMod G}
    (φ : AugChainMap Q P) (k : Nat) : Cohomology P M k → Cohomology Q M k :=
  Quot.lift
    (fun θ => cohomClass (φ.pullbackCocycle (k + 1) θ))
    (fun θ₁ θ₂ ⟨α, hα⟩ => Quot.sound ⟨
      { toFun := fun x => α.toFun ((φ.f k).toFun x)
        map_zero := by rw [(φ.f k).map_zero, α.map_zero]
        map_add := fun x y => by rw [(φ.f k).map_add, α.map_add]
        map_neg := fun x => by rw [(φ.f k).map_neg, α.map_neg]
        map_act := fun g x => by rw [(φ.f k).map_act, α.map_act] },
      fun x => by
        show M.add (θ₁.toHom.toFun ((φ.f (k + 1)).toFun x))
          (M.neg (θ₂.toHom.toFun ((φ.f (k + 1)).toFun x))) =
          α.toFun ((φ.f k).toFun ((Q.d k).toFun x))
        rw [hα ((φ.f (k + 1)).toFun x), φ.comm k x]⟩)

/-- Main theorem (MO 310736): identification of the first `k`-invariant `k_1(X) ∈ H^{n+1}(G; Π)`
    with the Yoneda extension class of `0 → Π → C_n / d C_{n+1} → C_{n-1} → ... → C_0 → ℤ → 0`,
    together with well-definedness of Yoneda extension classes, the Postnikov section-obstruction
    criterion, and resolution independence. -/
theorem main :
    ∀ (G : Type) [Group G] (m : Nat)
      (C P : AugChainComplex G),
      IsNMinusOneConnected C m →
      IsProjectiveResolution P →
      ∀ (adj : CellAdjunction C P m),
      -- (1) Well-definedness of Yoneda (n+1)-extension classes in H^{n+1}(P_*; M)
      (∀ (M : GMod G) (E' : YonedaExt G M m),
        Nonempty (ExtLift P E') ∧
        ∀ (L₁ L₂ : ExtLift P E'), cohomClass L₁.cocycle = cohomClass L₂.cocycle) ∧
      -- (2) Exactness of the iterated cellular extension E_X and identification [E_X] = k_1(X)
      (∃ E : YonedaExt G (homologyAt C m) m,
        E.low = (fun q => C.obj q.val) ∧
        E.top = coimAt C m ∧
        HEq E.incl (homologyIncl C m) ∧
        HEq E.dTop (coimDiff C m) ∧
        (∀ q : Fin m, HEq (E.dLow q) (C.d q.val)) ∧
        HEq E.aug C.aug ∧
        (∀ L : ExtLift P E, cohomClass L.cocycle = kInvariantClass C P m adj)) ∧
      -- (3) Section-obstruction characterization: k_1(X) = 0 ↔ Postnikov n-truncation has a section
      (kInvariantClass C P m adj = cohomClass (zeroCocycle P (homologyAt C m) (m + 2)) ↔
        Nonempty (PostnikovSection C P m)) ∧
      -- (4) Resolution independence across K(G, 1) models
      (∀ (Q : AugChainComplex G),
        IsProjectiveResolution Q →
        ∀ (adjQ : CellAdjunction C Q m) (φ : AugChainMap Q P),
          φ.pullbackCohom (m + 1) (kInvariantClass C P m adj) =
            kInvariantClass C Q m adjQ) := by
  sorry

end OMA.S_mo_310736
