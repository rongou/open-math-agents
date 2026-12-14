import Mathlib.Logic.Basic

/-!
# Bruhat decomposition over algebraically nonclosed fields (MO 282396)

Formalization of the Borel-Tits phenomenon (Remark 6.24(b)) for Bruhat double
cosets over a non-algebraically-closed field `k`: whether a `k`-defined double
coset `P n P` (with `P` a minimal `k`-parabolic subgroup of `G`) must contain a
`k`-point, when this obstruction vanishes, how it behaves for split-rank-1
intermediate parabolics `Q >= P`, and its minimal explicit realization via
`G = SL_2(H)` (Weyl group `S_4` and Grassmannian `Gr(2, 4)`):

1. **Borel-Tits characterization (Remark)**: A double coset `P n P` is
   `Gamma`-stable (`DoubleCosetDefinedOverK`) iff `gamma(n) in P n P` for all
   `gamma in Gamma`. Every double coset containing a `k`-point is defined over
   `k`. Under a Borel-Tits decomposition `G(k) = union_{w in W_k} P(k) w P(k)`,
   `P n P` contains a `k`-point iff `P n P = P w P` for some `w in W_k`.
2. **Sufficient conditions on the field / Galois action (Question 1)**:
   - Trivial Galois action (`k = k_s`): every `P n P` contains a `k`-point.
   - Vanishing Galois cohomology (`H^1(Gamma, P) = 1`): if `P n P` admits a
     1-cocycle shift in `P x P` and `HasTrivialH1 P`, then `P n P` contains a
     `k`-point.
3. **Reduction to split-rank-1 intermediate parabolics `Q >= P` (Question 2)**:
   - If every `k`-defined `P`-double coset in `G` has a `k`-point, the same
     holds inside every intermediate `k`-parabolic `Q >= P`.
   - For a split-rank-1 parabolic `Q` with `Q(k) = P(k) union P(k) s P(k)`, a
     `k`-defined `P`-double coset in `Q` contains a `k`-point iff it equals `P`
     or `P s P`.
4. **Concrete Weyl-group witness of Borel-Tits Remark 6.24(b) (Question 0)**:
   In the Weyl group `S_4` of `GL_4` with `P = S_2 x S_2` and the quaternionic
   Galois involution `gamma(pi) = c pi c^{-1}` (`c = (0 1)(2 3)`), the group
   already has split rank 1 (`S_4^Gamma = P^Gamma union P^Gamma s P^Gamma` with
   `s = (0 2)(1 3)`), yet the middle double coset `P (1 2) P` is `Gamma`-stable
   (defined over `k`) while containing NO `Gamma`-fixed point.
5. **Geometric `Gr(2, 4)` quaternionic obstruction (Answer 1)**:
   For the quaternionic semi-linear involution `tau(z1, z2, z3, z4) =
   (-conj z2, conj z1, -conj z4, conj z3)` on `Z[i]^4`, `tau^2 = -id` and no
   nonzero vector spans a `tau`-invariant line (`a * tau(v) = b * v` with
   `a != 0` is impossible). Hence the unique codimension-1 Schubert cell
   `{U in Gr(2, 4) | dim(U cap U_0) = 1}` has no rational points.
-/

namespace OMA.S_mo_282396

/-- Concrete group structure on a type `G`. -/
structure Grp (G : Type) where
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_left_inv : ∀ a, mul (inv a) a = one
  mul_right_inv : ∀ a, mul a (inv a) = one

/-- A group `G` equipped with a Galois group `Gamma` acting by group automorphisms. -/
structure GaloisGroup (G Gamma : Type) where
  grpG : Grp G
  grpGamma : Grp Gamma
  act : Gamma → G → G
  act_one : ∀ g, act grpGamma.one g = g
  act_mul : ∀ γ₁ γ₂ g, act (grpGamma.mul γ₁ γ₂) g = act γ₁ (act γ₂ g)
  act_op_one : ∀ γ, act γ grpG.one = grpG.one
  act_op_mul : ∀ γ a b, act γ (grpG.mul a b) = grpG.mul (act γ a) (act γ b)
  act_op_inv : ∀ γ a, act γ (grpG.inv a) = grpG.inv (act γ a)

/-- An element of `G` is a `k`-point if it is fixed by the Galois group `Gamma`. -/
def IsKPoint {G Gamma : Type} (GG : GaloisGroup G Gamma) (g : G) : Prop :=
  ∀ γ, GG.act γ g = g

/-- A `Gamma`-stable subgroup `P <= G` (modeling a minimal `k`-parabolic subgroup). -/
structure KParabolic {G Gamma : Type} (GG : GaloisGroup G Gamma) where
  mem : G → Prop
  one_mem : mem GG.grpG.one
  mul_mem : ∀ {a b}, mem a → mem b → mem (GG.grpG.mul a b)
  inv_mem : ∀ {a}, mem a → mem (GG.grpG.inv a)
  galois_stable : ∀ γ {a}, mem a → mem (GG.act γ a)

/-- Membership `x in P n P` in the double coset of `n`. -/
def InDoubleCoset {G Gamma : Type} {GG : GaloisGroup G Gamma}
    (P : KParabolic GG) (n x : G) : Prop :=
  ∃ p₁ p₂, P.mem p₁ ∧ P.mem p₂ ∧ x = GG.grpG.mul (GG.grpG.mul p₁ n) p₂

/-- The double coset `P n P` is defined over `k` (`Gamma`-stable as a subset of `G`). -/
def DoubleCosetDefinedOverK {G Gamma : Type} {GG : GaloisGroup G Gamma}
    (P : KParabolic GG) (n : G) : Prop :=
  ∀ γ x, InDoubleCoset P n x → InDoubleCoset P n (GG.act γ x)

/-- The double coset `P n P` contains a `k`-point `g in G(k)`. -/
def DoubleCosetHasKPoint {G Gamma : Type} {GG : GaloisGroup G Gamma}
    (P : KParabolic GG) (n : G) : Prop :=
  ∃ g, IsKPoint GG g ∧ InDoubleCoset P n g

/-- A Borel-Tits decomposition `G(k) = union_{w in W_k} P(k) w P(k)` indexed by `W_k <= G(k)`. -/
def HasBorelTitsDecomp {G Gamma : Type} {GG : GaloisGroup G Gamma}
    (P : KParabolic GG) (W_k : G → Prop) : Prop :=
  (∀ w, W_k w → IsKPoint GG w) ∧
  ∀ g, IsKPoint GG g →
    ∃ w p₁ p₂, W_k w ∧ P.mem p₁ ∧ IsKPoint GG p₁ ∧ P.mem p₂ ∧ IsKPoint GG p₂ ∧
      g = GG.grpG.mul (GG.grpG.mul p₁ w) p₂

/-- A Galois 1-cocycle `c : Gamma -> P` satisfying `c(gamma1 * gamma2) = c(gamma1) * gamma1(c(gamma2))`. -/
def IsOneCocycle {G Gamma : Type} {GG : GaloisGroup G Gamma}
    (P : KParabolic GG) (c : Gamma → G) : Prop :=
  (∀ γ, P.mem (c γ)) ∧
  ∀ γ₁ γ₂, c (GG.grpGamma.mul γ₁ γ₂) = GG.grpG.mul (c γ₁) (GG.act γ₁ (c γ₂))

/-- A 1-cocycle `c : Gamma -> P` is a 1-coboundary if `c(gamma) = a^{-1} * gamma(a)` for some `a in P`. -/
def IsCoboundary {G Gamma : Type} {GG : GaloisGroup G Gamma}
    (P : KParabolic GG) (c : Gamma → G) : Prop :=
  ∃ a, P.mem a ∧ ∀ γ, c γ = GG.grpG.mul (GG.grpG.inv a) (GG.act γ a)

/-- Vanishing of the first non-abelian Galois cohomology set `H^1(Gamma, P) = 1`. -/
def HasTrivialH1 {G Gamma : Type} {GG : GaloisGroup G Gamma}
    (P : KParabolic GG) : Prop :=
  ∀ c, IsOneCocycle P c → IsCoboundary P c

/-- A double coset `P n P` admits a 1-cocycle shift in `P x P` if `gamma(n) = c1(gamma)^{-1} n c2(gamma)`
    for 1-cocycles `c1, c2 : Gamma -> P`. -/
def AdmitsCocycleShift {G Gamma : Type} {GG : GaloisGroup G Gamma}
    (P : KParabolic GG) (n : G) : Prop :=
  ∃ c₁ c₂, IsOneCocycle P c₁ ∧ IsOneCocycle P c₂ ∧
    ∀ γ, GG.act γ n = GG.grpG.mul (GG.grpG.mul (GG.grpG.inv (c₁ γ)) n) (c₂ γ)

/-- An intermediate `k`-parabolic subgroup `Q` with `P <= Q <= G`. -/
structure IntermediateParabolic {G Gamma : Type} {GG : GaloisGroup G Gamma}
    (P : KParabolic GG) extends KParabolic GG where
  contains_P : ∀ {x}, P.mem x → mem x

/-- Split-rank-1 Borel-Tits decomposition `Q(k) = P(k) union P(k) s P(k)` for `Q >= P`. -/
def HasSplitRankOneDecomp {G Gamma : Type} {GG : GaloisGroup G Gamma}
    {P : KParabolic GG} (Q : IntermediateParabolic P) (s : G) : Prop :=
  IsKPoint GG s ∧ Q.mem s ∧ ¬ P.mem s ∧
  ∀ g, IsKPoint GG g → Q.mem g → InDoubleCoset P GG.grpG.one g ∨ InDoubleCoset P s g

/-! ### Concrete Witness 1: Weyl group `S_4` of `SL_2(H)` with `P = S_2 x S_2` -/

/-- Permutations of `Fin 4` (the symmetric group `S_4`). -/
structure Perm4 where
  toFun : Fin 4 → Fin 4
  invFun : Fin 4 → Fin 4
  left_inv : ∀ i, invFun (toFun i) = i
  right_inv : ∀ i, toFun (invFun i) = i

/-- Identity permutation in `S_4`. -/
def perm4Id : Perm4 where
  toFun := fun i => i
  invFun := fun i => i
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Composition of permutations in `S_4`. -/
def perm4Comp (a b : Perm4) : Perm4 where
  toFun := fun i => a.toFun (b.toFun i)
  invFun := fun i => b.invFun (a.invFun i)
  left_inv := fun i => by rw [a.left_inv, b.left_inv]
  right_inv := fun i => by rw [b.right_inv, a.right_inv]

/-- Inverse permutation in `S_4`. -/
def perm4Inv (a : Perm4) : Perm4 where
  toFun := a.invFun
  invFun := a.toFun
  left_inv := a.right_inv
  right_inv := a.left_inv

/-- The symmetric group `S_4` as a `Grp Perm4`. -/
def S4Grp : Grp Perm4 where
  one := perm4Id
  mul := perm4Comp
  inv := perm4Inv
  mul_assoc := fun _ _ _ => rfl
  one_mul := fun a => by cases a; rfl
  mul_one := fun a => by cases a; rfl
  mul_left_inv := fun a => by
    cases a with
    | mk f g hl hr =>
      have hf : (fun i => g (f i)) = (fun i => i) := funext hl
      have hg : (fun i => f (g i)) = (fun i => i) := funext hr
      dsimp [perm4Comp, perm4Inv, perm4Id]
      congr
  mul_right_inv := fun a => by
    cases a with
    | mk f g hl hr =>
      have hf : (fun i => f (g i)) = (fun i => i) := funext hr
      have hg : (fun i => g (f i)) = (fun i => i) := funext hl
      dsimp [perm4Comp, perm4Inv, perm4Id]
      congr

/-- The Galois group `Z / 2 Z` represented on `Bool` with `xor`. -/
def Z2Grp : Grp Bool where
  one := false
  mul := xor
  inv := id
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  one_mul := fun a => by cases a <;> rfl
  mul_one := fun a => by cases a <;> rfl
  mul_left_inv := fun a => by cases a <;> rfl
  mul_right_inv := fun a => by cases a <;> rfl

/-- The quaternionic involution `c = (0 1)(2 3)` in `S_4`. -/
def quatConj : Perm4 where
  toFun := fun i => match i with
    | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 2
  invFun := fun i => match i with
    | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 2
  left_inv := fun i => match i with
    | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
  right_inv := fun i => match i with
    | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl

/-- The split-rank-1 Weyl element `s = (0 2)(1 3)` in `S_4`. -/
def sSwap : Perm4 where
  toFun := fun i => match i with
    | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 1
  invFun := fun i => match i with
    | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 1
  left_inv := fun i => match i with
    | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
  right_inv := fun i => match i with
    | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl

/-- The middle Bruhat element `n = (1 2)` in `S_4`. -/
def nMid : Perm4 where
  toFun := fun i => match i with
    | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 3
  invFun := fun i => match i with
    | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 3
  left_inv := fun i => match i with
    | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
  right_inv := fun i => match i with
    | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl

/-- `S_4` equipped with the quaternionic `Z / 2 Z` Galois action `gamma(pi) = c pi c^{-1}`. -/
def S4Galois : GaloisGroup Perm4 Bool where
  grpG := S4Grp
  grpGamma := Z2Grp
  act := fun b π => if b then perm4Comp (perm4Comp quatConj π) quatConj else π
  act_one := fun _ => rfl
  act_mul := fun γ₁ γ₂ π => by
    cases γ₁ <;> cases γ₂
    · rfl
    · rfl
    · rfl
    · cases π with
      | mk f g hl hr =>
        have hcc : ∀ i, quatConj.toFun (quatConj.toFun i) = i := quatConj.left_inv
        have hcc' : ∀ i, quatConj.invFun (quatConj.invFun i) = i := quatConj.right_inv
        dsimp [Z2Grp, perm4Comp]
        have hf : f = (fun i => quatConj.toFun (quatConj.toFun (f (quatConj.toFun (quatConj.toFun i))))) := by
          funext i; rw [hcc, hcc]
        have hg : g = (fun i => quatConj.invFun (quatConj.invFun (g (quatConj.invFun (quatConj.invFun i))))) := by
          funext i; rw [hcc', hcc']
        congr
  act_op_one := fun γ => by
    cases γ
    · rfl
    · have hcc : ∀ i, quatConj.toFun (quatConj.toFun i) = i := quatConj.left_inv
      have hcc' : ∀ i, quatConj.invFun (quatConj.invFun i) = i := quatConj.right_inv
      dsimp [S4Grp, perm4Comp, perm4Id]
      have hf : (fun i => quatConj.toFun (quatConj.toFun i)) = (fun i => i) := funext hcc
      have hg : (fun i => quatConj.invFun (quatConj.invFun i)) = (fun i => i) := funext hcc'
      congr
  act_op_mul := fun γ a b => by
    cases γ
    · rfl
    · have hcc : ∀ i, quatConj.toFun (quatConj.toFun i) = i := quatConj.left_inv
      have hcc' : ∀ i, quatConj.invFun (quatConj.invFun i) = i := quatConj.right_inv
      dsimp [S4Grp, perm4Comp]
      have hf : (fun i => quatConj.toFun (a.toFun (b.toFun (quatConj.toFun i)))) =
                (fun i => quatConj.toFun (a.toFun (quatConj.toFun (quatConj.toFun (b.toFun (quatConj.toFun i)))))) := by
        funext i; rw [hcc]
      have hg : (fun i => quatConj.invFun (b.invFun (a.invFun (quatConj.invFun i)))) =
                (fun i => quatConj.invFun (b.invFun (quatConj.invFun (quatConj.invFun (a.invFun (quatConj.invFun i)))))) := by
        funext i; rw [hcc']
      congr
  act_op_inv := fun γ a => by
    cases γ
    · rfl
    · rfl

/-- The minimal parabolic Weyl subgroup `P = S_2 x S_2` preserving the block `{0, 1}`. -/
def P_S2xS2 : KParabolic S4Galois where
  mem := fun π => (π.toFun 0).val < 2 ∧ (π.toFun 1).val < 2
  one_mem := ⟨Nat.zero_lt_succ 1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
  mul_mem := fun {a b} ha hb => by
    constructor
    · dsimp [S4Galois, S4Grp, perm4Comp]
      match h0 : b.toFun 0 with
      | ⟨0, _⟩ => exact ha.1
      | ⟨1, _⟩ => exact ha.2
      | ⟨2, _⟩ => exact False.elim (Nat.not_lt_of_le (Nat.le_refl 2) (by rw [h0] at hb; exact hb.1))
      | ⟨3, _⟩ => exact False.elim (Nat.not_lt_of_le (Nat.le_succ 2) (by rw [h0] at hb; exact hb.1))
    · dsimp [S4Galois, S4Grp, perm4Comp]
      match h1 : b.toFun 1 with
      | ⟨0, _⟩ => exact ha.1
      | ⟨1, _⟩ => exact ha.2
      | ⟨2, _⟩ => exact False.elim (Nat.not_lt_of_le (Nat.le_refl 2) (by rw [h1] at hb; exact hb.2))
      | ⟨3, _⟩ => exact False.elim (Nat.not_lt_of_le (Nat.le_succ 2) (by rw [h1] at hb; exact hb.2))
  inv_mem := fun {a} ha => by
    have h01 : a.toFun 0 ≠ a.toFun 1 := by
      intro h
      have h' := congrArg a.invFun h
      rw [a.left_inv, a.left_inv] at h'
      cases h'
    have hsurj : (a.toFun 0 = 0 ∧ a.toFun 1 = 1) ∨ (a.toFun 0 = 1 ∧ a.toFun 1 = 0) := by
      match h0 : a.toFun 0, h1 : a.toFun 1 with
      | ⟨0, _⟩, ⟨0, _⟩ => exact False.elim (h01 (h0.trans h1.symm))
      | ⟨0, _⟩, ⟨1, _⟩ => exact Or.inl ⟨rfl, rfl⟩
      | ⟨1, _⟩, ⟨0, _⟩ => exact Or.inr ⟨rfl, rfl⟩
      | ⟨1, _⟩, ⟨1, _⟩ => exact False.elim (h01 (h0.trans h1.symm))
      | ⟨2, _⟩, _ => exact False.elim (Nat.not_lt_of_le (Nat.le_refl 2) (by rw [h0] at ha; exact ha.1))
      | ⟨3, _⟩, _ => exact False.elim (Nat.not_lt_of_le (Nat.le_succ 2) (by rw [h0] at ha; exact ha.1))
      | ⟨0, _⟩, ⟨2, _⟩ => exact False.elim (Nat.not_lt_of_le (Nat.le_refl 2) (by rw [h1] at ha; exact ha.2))
      | ⟨0, _⟩, ⟨3, _⟩ => exact False.elim (Nat.not_lt_of_le (Nat.le_succ 2) (by rw [h1] at ha; exact ha.2))
      | ⟨1, _⟩, ⟨2, _⟩ => exact False.elim (Nat.not_lt_of_le (Nat.le_refl 2) (by rw [h1] at ha; exact ha.2))
      | ⟨1, _⟩, ⟨3, _⟩ => exact False.elim (Nat.not_lt_of_le (Nat.le_succ 2) (by rw [h1] at ha; exact ha.2))
    rcases hsurj with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have hi0 : a.invFun 0 = 0 := (congrArg a.invFun h0.symm).trans (a.left_inv 0)
      have hi1 : a.invFun 1 = 1 := (congrArg a.invFun h1.symm).trans (a.left_inv 1)
      exact ⟨by dsimp [S4Galois, S4Grp, perm4Inv]; rw [hi0]; exact Nat.zero_lt_succ 1,
             by dsimp [S4Galois, S4Grp, perm4Inv]; rw [hi1]; exact Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
    · have hi0 : a.invFun 0 = 1 := (congrArg a.invFun h1.symm).trans (a.left_inv 1)
      have hi1 : a.invFun 1 = 0 := (congrArg a.invFun h0.symm).trans (a.left_inv 0)
      exact ⟨by dsimp [S4Galois, S4Grp, perm4Inv]; rw [hi0]; exact Nat.succ_lt_succ (Nat.zero_lt_succ 0),
             by dsimp [S4Galois, S4Grp, perm4Inv]; rw [hi1]; exact Nat.zero_lt_succ 1⟩
  galois_stable := fun γ {a} ha => by
    cases γ
    · exact ha
    · constructor
      · dsimp [S4Galois, perm4Comp, quatConj]
        match h1 : a.toFun 1 with
        | ⟨0, _⟩ => exact Nat.succ_lt_succ (Nat.zero_lt_succ 0)
        | ⟨1, _⟩ => exact Nat.zero_lt_succ 1
        | ⟨2, _⟩ => exact False.elim (Nat.not_lt_of_le (Nat.le_refl 2) (by rw [h1] at ha; exact ha.2))
        | ⟨3, _⟩ => exact False.elim (Nat.not_lt_of_le (Nat.le_succ 2) (by rw [h1] at ha; exact ha.2))
      · dsimp [S4Galois, perm4Comp, quatConj]
        match h0 : a.toFun 0 with
        | ⟨0, _⟩ => exact Nat.succ_lt_succ (Nat.zero_lt_succ 0)
        | ⟨1, _⟩ => exact Nat.zero_lt_succ 1
        | ⟨2, _⟩ => exact False.elim (Nat.not_lt_of_le (Nat.le_refl 2) (by rw [h0] at ha; exact ha.1))
        | ⟨3, _⟩ => exact False.elim (Nat.not_lt_of_le (Nat.le_succ 2) (by rw [h0] at ha; exact ha.1))

/-- `S_4` itself viewed as a split-rank-1 intermediate parabolic containing `P_S2xS2`. -/
def Q_full : IntermediateParabolic P_S2xS2 where
  mem := fun _ => True
  one_mem := trivial
  mul_mem := fun {_ _} _ _ => trivial
  inv_mem := fun {_} _ => trivial
  galois_stable := fun _ {_} _ => trivial
  contains_P := fun {_} _ => trivial

/-! ### Concrete Witness 2: Geometric `Gr(2, 4)` quaternionic obstruction over `Z[i]` -/

/-- Gaussian integers `Z[i]`, embedded in `Q(i) subset C`. -/
structure Qi where
  re : Int
  im : Int

/-- Zero in `Z[i]`. -/
def zeroQi : Qi := ⟨0, 0⟩

/-- Negation in `Z[i]`. -/
def negQi (z : Qi) : Qi := ⟨-z.re, -z.im⟩

/-- Complex conjugation in `Z[i]`. -/
def conjQi (z : Qi) : Qi := ⟨z.re, -z.im⟩

/-- Multiplication in `Z[i]`. -/
def mulQi (a b : Qi) : Qi := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩

/-- Four-dimensional coordinate space `Z[i]^4` (modeling `H^2` over `Q(i)`). -/
structure Qi4 where
  z1 : Qi
  z2 : Qi
  z3 : Qi
  z4 : Qi

/-- Zero vector in `Z[i]^4`. -/
def zeroQi4 : Qi4 := ⟨zeroQi, zeroQi, zeroQi, zeroQi⟩

/-- Negation in `Z[i]^4`. -/
def negQi4 (v : Qi4) : Qi4 := ⟨negQi v.z1, negQi v.z2, negQi v.z3, negQi v.z4⟩

/-- Scalar multiplication on `Z[i]^4`. -/
def smulQi4 (a : Qi) (v : Qi4) : Qi4 :=
  ⟨mulQi a v.z1, mulQi a v.z2, mulQi a v.z3, mulQi a v.z4⟩

/-- Quaternionic semi-linear involution `tau(z1, z2, z3, z4) = (-conj z2, conj z1, -conj z4, conj z3)`. -/
def quatTau (v : Qi4) : Qi4 :=
  ⟨negQi (conjQi v.z2), conjQi v.z1, negQi (conjQi v.z4), conjQi v.z3⟩

/-- Main theorem for MO 282396 (*Bruhat decomposition over algebraically nonclosed fields*):
    1. Borel-Tits characterization of `k`-defined double cosets and `k`-points;
    2. Sufficient conditions (`k = k_s` and vanishing `H^1(Gamma, P) = 1`);
    3. Descent to intermediate parabolics `Q >= P` and the split-rank-1 dichotomy;
    4. Concrete split-rank-1 Weyl-group witness (`S_4`, `P = S_2 x S_2`, `c = (0 1)(2 3)`)
       where `P (1 2) P` is `Gamma`-stable yet contains no `k`-point;
    5. Geometric `Gr(2, 4)` quaternionic obstruction (`tau^2 = -id` and no `tau`-invariant line). -/
theorem main :
    -- Part 1: Equivalence & Borel-Tits characterization (Remark)
    (∀ {G Gamma : Type} (GG : GaloisGroup G Gamma) (P : KParabolic GG) (n : G),
      (DoubleCosetDefinedOverK P n ↔ ∀ γ, InDoubleCoset P n (GG.act γ n)) ∧
      (DoubleCosetHasKPoint P n → DoubleCosetDefinedOverK P n)) ∧
    (∀ {G Gamma : Type} (GG : GaloisGroup G Gamma) (P : KParabolic GG) (W_k : G → Prop),
      HasBorelTitsDecomp P W_k →
      ∀ n, DoubleCosetHasKPoint P n ↔
        ∃ w, W_k w ∧ ∀ x, InDoubleCoset P n x ↔ InDoubleCoset P w x) ∧
    -- Part 2: Sufficient conditions on the field / Galois action (Question 1)
    (∀ {G Gamma : Type} (GG : GaloisGroup G Gamma) (P : KParabolic GG),
      (∀ γ g, GG.act γ g = g) → ∀ n, DoubleCosetHasKPoint P n) ∧
    (∀ {G Gamma : Type} (GG : GaloisGroup G Gamma) (P : KParabolic GG),
      HasTrivialH1 P → ∀ n, AdmitsCocycleShift P n → DoubleCosetHasKPoint P n) ∧
    -- Part 3: Intermediate parabolics Q >= P and split-rank-1 dichotomy (Question 2)
    (∀ {G Gamma : Type} (GG : GaloisGroup G Gamma) (P : KParabolic GG),
      (∀ n, DoubleCosetDefinedOverK P n → DoubleCosetHasKPoint P n) →
      ∀ (Q : IntermediateParabolic P) (n : G),
        Q.mem n → DoubleCosetDefinedOverK P n →
        ∃ g, IsKPoint GG g ∧ Q.mem g ∧ InDoubleCoset P n g) ∧
    (∀ {G Gamma : Type} (GG : GaloisGroup G Gamma) (P : KParabolic GG)
        (Q : IntermediateParabolic P) (s : G),
      HasSplitRankOneDecomp Q s →
      (∀ n, Q.mem n → DoubleCosetDefinedOverK P n →
        (DoubleCosetHasKPoint P n ↔
          InDoubleCoset P GG.grpG.one n ∨ InDoubleCoset P s n))) ∧
    -- Part 4: Concrete split-rank-1 Weyl-group witness of Borel-Tits Remark 6.24(b) (Question 0)
    (HasSplitRankOneDecomp Q_full sSwap ∧
      DoubleCosetDefinedOverK P_S2xS2 nMid ∧
      ¬ DoubleCosetHasKPoint P_S2xS2 nMid) ∧
    -- Part 5: Geometric Gr(2, 4) quaternionic obstruction (Answer 1)
    ((∀ v : Qi4, quatTau (quatTau v) = negQi4 v) ∧
      ∀ (v : Qi4) (a b : Qi), v ≠ zeroQi4 → a ≠ zeroQi →
        smulQi4 a (quatTau v) ≠ smulQi4 b v) := by
  sorry

end OMA.S_mo_282396
