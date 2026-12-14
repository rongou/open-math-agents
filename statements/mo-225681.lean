import Mathlib.Data.Int.Basic

/-!
# MathOverflow 225681: Homogeneous spaces of affine algebraic groups (Matsushima's Criterion)

Let `G` be a reductive algebraic group over an algebraically closed field `K` of characteristic
zero, and let `H ≤ G` be a closed subgroup. Can `G/H` be affine when `H` is not reductive?

The answer is **no** by **Matsushima's Criterion** (Matsushima 1960, Borel, Richardson 1977,
Cline–Parshall–Scott 1977): for a reductive group `G`, the homogeneous space `G/H` is affine if
and only if `H` is reductive. Via the Cline–Parshall–Scott characterization (`G/H` is affine iff
the induction functor `Ind_H^G` is exact), the proof is completely algebraic:

1. **Concrete Jantzen induction and Frobenius Reciprocity**: For any group homomorphism
   `ι : H → G` and `H`-module `M`, the induced `G`-module is
   `Ind_H^G(M) = { α : G → M | ∀ g h, α(g · ι(h)) = h⁻¹ · α(g) }`
   with left `G`-action `(g₁ · α)(g₂) = α(g₁⁻¹ · g₂)`. Its `G`-invariants are naturally
   isomorphic to `M^H` (`(Ind_H^G(M))^G ≅ M^H`).
2. **Sufficiency for any `G`**: If `H` is linearly reductive (taking `H`-invariants preserves
   split-surjective `H`-module maps), then `Ind_H^G` is exact (`G/H` is affine).
3. **Matsushima's Criterion**: If `G` is linearly reductive (taking `G`-invariants preserves
   surjective `G`-module maps), then `Ind_H^G` is exact (`G/H` is affine) **if and only if**
   `H` is linearly reductive. In particular, there is **no** non-reductive `H` with `G/H` affine.
4. **Explicit non-reductivity of the unipotent/Borel action**: The additive group `(ℤ, +)`
   acting unipotently on `ℤ × ℤ` by `n · (x, y) = (x + n·y, y)` fails to be linearly reductive
   (the split-surjective projection `(x, y) ↦ y` kills all invariants).
5. **Necessity of reductivity of `G`**: Without assuming `G` is reductive, `G/H` can be affine
   even when `H` is not linearly reductive (e.g., `G = H = (ℤ, +)` with `Ind_G^G` exact).
-/

namespace OMA.S_mo_225681

/-- An explicit group structure. -/
structure Grp where
  Carrier : Type
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c : Carrier, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : Carrier, mul one a = a
  mul_one : ∀ a : Carrier, mul a one = a
  inv_mul : ∀ a : Carrier, mul (inv a) a = one
  mul_inv : ∀ a : Carrier, mul a (inv a) = one

/-- A homomorphism of explicit groups. -/
structure GrpHom (H G : Grp) where
  toFun : H.Carrier → G.Carrier
  map_one : toFun H.one = G.one
  map_mul : ∀ a b : H.Carrier, toFun (H.mul a b) = G.mul (toFun a) (toFun b)

/-- A left `G`-module (action of `G` on a carrier type). -/
structure GMod (G : Grp) where
  Carrier : Type
  act : G.Carrier → Carrier → Carrier
  act_one : ∀ m : Carrier, act G.one m = m
  act_mul : ∀ g₁ g₂ : G.Carrier, ∀ m : Carrier, act (G.mul g₁ g₂) m = act g₁ (act g₂ m)

/-- A `G`-equivariant map between `G`-modules. -/
structure GModHom {G : Grp} (M N : GMod G) where
  toFun : M.Carrier → N.Carrier
  map_act : ∀ g : G.Carrier, ∀ m : M.Carrier, toFun (M.act g m) = N.act g (toFun m)

/-- Surjectivity of a `G`-module homomorphism. -/
def IsSurjHom {G : Grp} {M N : GMod G} (f : GModHom M N) : Prop :=
  ∀ y : N.Carrier, ∃ x : M.Carrier, f.toFun x = y

/-- Existence of a (not necessarily equivariant) section of a `G`-module homomorphism. -/
def IsSplitSurj {G : Grp} {M N : GMod G} (f : GModHom M N) : Prop :=
  ∃ sec : N.Carrier → M.Carrier, ∀ y : N.Carrier, f.toFun (sec y) = y

/-- The subtype of `G`-invariant elements `M^G`. -/
abbrev Invariants {G : Grp} (M : GMod G) : Type :=
  { m : M.Carrier // ∀ g : G.Carrier, M.act g m = m }

/-- The map induced on `G`-invariants by a `G`-module homomorphism. -/
def invMap {G : Grp} {M N : GMod G} (f : GModHom M N) (m : Invariants M) : Invariants N :=
  ⟨f.toFun m.1, fun g => by rw [← f.map_act, m.2 g]⟩

/-- Strong linear reductivity: taking `G`-invariants preserves all surjective `G`-module maps. -/
def IsLinearlyReductive (G : Grp) : Prop :=
  ∀ (M N : GMod G) (f : GModHom M N),
    IsSurjHom f → ∀ y : Invariants N, ∃ x : Invariants M, invMap f x = y

/-- Split linear reductivity: taking `H`-invariants preserves all split-surjective `H`-module maps. -/
def IsSplitLinearlyReductive (H : Grp) : Prop :=
  ∀ (M N : GMod H) (f : GModHom M N),
    IsSplitSurj f → ∀ y : Invariants N, ∃ x : Invariants M, invMap f x = y

/--
Jantzen's induced `G`-module `Ind_H^G(M)`:
functions `α : G → M` satisfying `h · α(g · ι(h)) = α(g)` for all `g ∈ G, h ∈ H`,
with left `G`-action `(g₁ · α)(g₂) = α(g₁⁻¹ · g₂)`.
-/
abbrev IndCarrier (G H : Grp) (ι : GrpHom H G) (M : GMod H) : Type :=
  { α : G.Carrier → M.Carrier //
    ∀ (h : H.Carrier) (g : G.Carrier), M.act h (α (G.mul g (ι.toFun h))) = α g }

/-- The left `G`-module structure on `Ind_H^G(M)`. -/
def indMod (G H : Grp) (ι : GrpHom H G) (M : GMod H) : GMod G where
  Carrier := IndCarrier G H ι M
  act g₁ α :=
    ⟨fun g₂ => α.1 (G.mul (G.inv g₁) g₂), fun h g₂ => by
      dsimp only
      rw [← G.mul_assoc]
      exact α.2 h (G.mul (G.inv g₁) g₂)⟩
  act_one α := by
    apply Subtype.ext
    funext g₂
    have hinv1 : G.inv G.one = G.one := by
      have h := congrArg (G.mul (G.inv G.one)) (G.mul_one G.one)
      rw [G.inv_mul] at h
      have h2 := congrArg (fun x => G.mul G.one x) (G.mul_inv G.one)
      rw [G.one_mul] at h2
      have h3 : G.mul G.one (G.inv G.one) = G.inv G.one := G.one_mul (G.inv G.one)
      exact h3.symm.trans (G.mul_inv G.one)
    dsimp only; rw [hinv1, G.one_mul]
  act_mul g₁ g₂ α := by
    apply Subtype.ext
    funext g₃
    have hinv_mul : G.inv (G.mul g₁ g₂) = G.mul (G.inv g₂) (G.inv g₁) := by
      have h1 : G.mul (G.mul g₁ g₂) (G.inv (G.mul g₁ g₂)) = G.one := G.mul_inv _
      have h2 : G.mul (G.mul g₁ g₂) (G.mul (G.inv g₂) (G.inv g₁)) = G.one := by
        rw [G.mul_assoc, ← G.mul_assoc g₂ (G.inv g₂) (G.inv g₁), G.mul_inv, G.one_mul, G.mul_inv]
      have h3 := congrArg (G.mul (G.inv (G.mul g₁ g₂))) (h1.trans h2.symm)
      rw [← G.mul_assoc (G.inv (G.mul g₁ g₂)) (G.mul g₁ g₂),
          ← G.mul_assoc (G.inv (G.mul g₁ g₂)) (G.mul g₁ g₂),
          G.inv_mul, G.one_mul, G.one_mul] at h3
      exact h3
    dsimp only; rw [hinv_mul, G.mul_assoc]

/-- Functorial action of `Ind_H^G` on an `H`-module homomorphism `f : M → N`. -/
def indMap (G H : Grp) (ι : GrpHom H G) {M N : GMod H} (f : GModHom M N) :
    GModHom (indMod G H ι M) (indMod G H ι N) where
  toFun α :=
    ⟨fun g => f.toFun (α.1 g), fun h g => by
      rw [← f.map_act, α.2 h g]⟩
  map_act _ _ := rfl

/--
Exactness of the induction functor `Ind_H^G` (the Cline–Parshall–Scott algebraic
characterization of affineness of the homogeneous space `G/H`).
-/
def IsExactInd (G H : Grp) (ι : GrpHom H G) : Prop :=
  ∀ (M N : GMod H) (f : GModHom M N), IsSplitSurj f → IsSurjHom (indMap G H ι f)

/-- The evaluation-at-identity Frobenius Reciprocity map `(Ind_H^G(M))^G → M^H`. -/
def frobEval (G H : Grp) (ι : GrpHom H G) (M : GMod H)
    (α : Invariants (indMod G H ι M)) : Invariants M :=
  ⟨α.1.1 G.one, fun h => by
    have hconst : α.1.1 (G.mul G.one (ι.toFun h)) = α.1.1 G.one := by
      let y := G.mul G.one (ι.toFun h)
      have hinv := congrArg (fun x => x.1 G.one) (α.2 (G.inv y))
      have hinv2 : G.inv (G.inv y) = y := by
        have h1 : G.mul (G.inv y) (G.inv (G.inv y)) = G.mul (G.inv y) y := by
          rw [G.mul_inv, G.inv_mul]
        have h2 := congrArg (G.mul y) h1
        rw [← G.mul_assoc y (G.inv y), ← G.mul_assoc y (G.inv y),
            G.mul_inv, G.one_mul, G.one_mul] at h2
        exact h2
      change α.1.1 (G.mul (G.inv (G.inv y)) G.one) = α.1.1 G.one at hinv
      rw [hinv2, G.mul_one] at hinv
      exact hinv
    have hact := α.1.2 h G.one
    rw [hconst] at hact
    exact hact⟩

/-- The constant-function inverse to Frobenius Reciprocity `M^H → (Ind_H^G(M))^G`. -/
def frobConst (G H : Grp) (ι : GrpHom H G) (M : GMod H)
    (m : Invariants M) : Invariants (indMod G H ι M) :=
  ⟨⟨fun _ => m.1, fun h _ => m.2 h⟩, fun _ => rfl⟩

/--
Main theorem for MathOverflow 225681 (Matsushima's Criterion):
1. **Frobenius Reciprocity**: `frobEval` and `frobConst` form a natural bijection
   `(Ind_H^G(M))^G ≅ M^H` commuting with `invMap (indMap f)` and `invMap f`.
2. **Sufficiency**: For any group `G` and `ι : H → G`, if `H` is split-linearly reductive,
   then `Ind_H^G` is exact (`G/H` is affine).
3. **Matsushima's Criterion**: If `G` is linearly reductive, then `Ind_H^G` is exact (`G/H` is
   affine) if and only if `H` is split-linearly reductive; in particular, no non-reductive
   subgroup `H` can have affine quotient `G/H`.
4. **Explicit unipotent counterexample**: There exists a group `U` (modeling the additive/Borel
   unipotent group) that is not split-linearly reductive, witnessed by a split-surjective
   `U`-module map that is not surjective on invariants.
5. **Necessity of reductivity of `G`**: There exist a non-reductive group `G` and subgroup `H`
   (specifically `G = H = U`) such that `Ind_H^G` is exact (`G/H` is affine) while `H` is not
   split-linearly reductive.
-/
theorem main :
    (∀ (G H : Grp) (ι : GrpHom H G) (M : GMod H),
      (∀ α, frobConst G H ι M (frobEval G H ι M α) = α) ∧
      (∀ m, frobEval G H ι M (frobConst G H ι M m) = m)) ∧
    (∀ (G H : Grp) (ι : GrpHom H G) (M N : GMod H) (f : GModHom M N)
       (α : Invariants (indMod G H ι M)),
      frobEval G H ι N (invMap (indMap G H ι f) α) = invMap f (frobEval G H ι M α)) ∧
    (∀ (G H : Grp) (ι : GrpHom H G),
      IsSplitLinearlyReductive H → IsExactInd G H ι) ∧
    (∀ (G H : Grp) (ι : GrpHom H G),
      IsLinearlyReductive G →
      (IsExactInd G H ι ↔ IsSplitLinearlyReductive H) ∧
      ¬ (¬ IsSplitLinearlyReductive H ∧ IsExactInd G H ι)) ∧
    (∃ (U : Grp) (M N : GMod U) (f : GModHom M N),
      IsSplitSurj f ∧
      (∃ y : Invariants N, ∀ x : Invariants M, invMap f x ≠ y) ∧
      ¬ IsSplitLinearlyReductive U) ∧
    (∃ (G H : Grp) (ι : GrpHom H G),
      ¬ IsSplitLinearlyReductive H ∧ IsExactInd G H ι) := by
  sorry

end OMA.S_mo_225681
