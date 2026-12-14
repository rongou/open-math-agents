import Mathlib.Algebra.Field.Defs
import Mathlib.GroupTheory.Perm.Basic

namespace OMA.S_mo_138054

/-!
# Natural Construction of Irreducible Representations of G ≀ S_n (mo-138054)

Given a finite group `G`, a natural number `n`, a field `k` of characteristic
zero, a complete family of Schur-irreducible representations `W_1, ..., W_r`
of `G`, and the Young-diagram families of Schur-irreducible representations
`S^lambda` of `S_m` for all `m <= n`, this statement formalizes the natural
Clifford-Macdonald-Specht construction of all irreducible representations of
the wreath product `G ≀ S_n = G^n ⋊ S_n`:

* Representations `V^Lambda` are indexed by `r`-tuples of Young diagrams
  (multipartitions) `Lambda = (lambda^(1), ..., lambda^(r))` of total size `n`,
  constructed by inducing `W^{tensor n_vec} tensor Inf(S^{lambda_vec})` from
  the inertia subgroup `G ≀ S_{n_vec}` to `G ≀ S_n`.
* Each `V^Lambda` satisfies the exact multinomial dimension formula, is
  irreducible with 1-dimensional endomorphism ring, and distinct multipartitions
  yield pairwise non-isomorphic representations.
* The sum of squares of dimensions equals `|G|^n * n! = |G ≀ S_n|`, and every
  finite-dimensional irreducible representation of `G ≀ S_n` is isomorphic to
  `V^Lambda` for a unique multipartition `Lambda`.
-/

/-- Zero vector in `Fin d -> k`. -/
def vZero {k : Type} [Field k] {d : Nat} : Fin d → k :=
  fun _ => 0

/-- Vector addition in `Fin d -> k`. -/
def vAdd {k : Type} [Field k] {d : Nat} (u v : Fin d → k) : Fin d → k :=
  fun i => u i + v i

/-- Scalar multiplication in `Fin d -> k`. -/
def vSmul {k : Type} [Field k] {d : Nat} (c : k) (v : Fin d → k) : Fin d → k :=
  fun i => c * v i

/-- Finite sum of natural numbers indexed by `Fin r`. -/
def natFinSum : ∀ {r : Nat}, (Fin r → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => natFinSum (fun i => f i.castSucc) + f (Fin.last _)

/-- Finite product of natural numbers indexed by `Fin r`. -/
def natFinProd : ∀ {r : Nat}, (Fin r → Nat) → Nat
  | 0, _ => 1
  | _ + 1, f => natFinProd (fun i => f i.castSucc) * f (Fin.last _)

/-- Factorial of a natural number. -/
def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

/-- The wreath product `G ≀ S_n = G^n ⋊ S_n`. -/
structure WreathProd (G : Type) (n : Nat) where
  /-- Base tuple in `G^n`. -/
  vec : Fin n → G
  /-- Permutation in `S_n`. -/
  perm : Equiv.Perm (Fin n)

instance instGroupWreathProd (G : Type) [Group G] (n : Nat) : Group (WreathProd G n) where
  one := ⟨fun _ => 1, 1⟩
  mul x y := ⟨fun i => x.vec i * y.vec (x.perm⁻¹ i), x.perm * y.perm⟩
  inv x := ⟨fun i => (x.vec (x.perm i))⁻¹, x.perm⁻¹⟩
  mul_assoc x y z := by
    cases x with | mk vx px =>
    cases y with | mk vy py =>
    cases z with | mk vz pz =>
    change WreathProd.mk (fun i => vx i * vy (px⁻¹ i) * vz ((px * py)⁻¹ i)) (px * py * pz) =
           WreathProd.mk (fun i => vx i * (vy (px⁻¹ i) * vz (py⁻¹ (px⁻¹ i)))) (px * (py * pz))
    congr 1
    · funext i; rw [mul_inv_rev, Equiv.Perm.mul_apply, mul_assoc]
  one_mul x := by
    cases x with | mk vx px =>
    change WreathProd.mk (fun i => 1 * vx ((1 : Equiv.Perm (Fin n))⁻¹ i)) (1 * px) = WreathProd.mk vx px
    congr 1
    · funext i; rw [inv_one, Equiv.Perm.one_apply, one_mul]
  mul_one x := by
    cases x with | mk vx px =>
    change WreathProd.mk (fun i => vx i * 1) (px * 1) = WreathProd.mk vx px
    congr 1
    · funext i; exact mul_one (vx i)
  inv_mul_cancel x := by
    cases x with | mk vx px =>
    change WreathProd.mk (fun i => (vx (px i))⁻¹ * vx ((px⁻¹)⁻¹ i)) (px⁻¹ * px) = WreathProd.mk (fun _ => 1) 1
    congr 1
    · funext i; rw [inv_inv]; exact inv_mul_cancel (vx (px i))
    · exact inv_mul_cancel px

/-- A finite-dimensional linear representation of a group `G` over a field `k`. -/
structure FinRep (G : Type) [Group G] (k : Type) [Field k] where
  /-- Dimension of the representation space `Fin dim -> k`. -/
  dim : Nat
  /-- Group action by linear transformations. -/
  act : G → (Fin dim → k) → (Fin dim → k)
  /-- Additivity of the action. -/
  act_add : ∀ g u v, act g (vAdd u v) = vAdd (act g u) (act g v)
  /-- Scalar homogeneity of the action. -/
  act_smul : ∀ g c v, act g (vSmul c v) = vSmul c (act g v)
  /-- Identity action. -/
  act_one : ∀ v, act 1 v = v
  /-- Action compatibility with group multiplication. -/
  act_mul : ∀ g h v, act (g * h) v = act g (act h v)

/-- A `G`-equivariant linear map between finite-dimensional representations. -/
structure RepHom {G : Type} [Group G] {k : Type} [Field k]
    (R S : FinRep G k) where
  /-- Underlying function. -/
  toFun : (Fin R.dim → k) → (Fin S.dim → k)
  /-- Additivity. -/
  map_add : ∀ u v, toFun (vAdd u v) = vAdd (toFun u) (toFun v)
  /-- Scalar homogeneity. -/
  map_smul : ∀ c v, toFun (vSmul c v) = vSmul c (toFun v)
  /-- `G`-equivariance. -/
  map_act : ∀ g v, toFun (R.act g v) = S.act g (toFun v)

/-- An isomorphism of finite-dimensional `G`-representations. -/
structure RepIso {G : Type} [Group G] {k : Type} [Field k]
    (R S : FinRep G k) extends RepHom R S where
  /-- Inverse map. -/
  invFun : (Fin S.dim → k) → (Fin R.dim → k)
  /-- Left inverse law. -/
  left_inv : ∀ v, invFun (toFun v) = v
  /-- Right inverse law. -/
  right_inv : ∀ w, toFun (invFun w) = w

/-- Irreducibility of a finite-dimensional representation: nonzero with no proper nontrivial invariant subspace. -/
def IsIrrep {G : Type} [Group G] {k : Type} [Field k] (R : FinRep G k) : Prop :=
  0 < R.dim ∧
  ∀ (P : (Fin R.dim → k) → Prop),
    P vZero →
    (∀ u v, P u → P v → P (vAdd u v)) →
    (∀ c v, P v → P (vSmul c v)) →
    (∀ g v, P v → P (R.act g v)) →
    (∀ v, P v → v = vZero) ∨ (∀ v, P v)

/-- A Young diagram (integer partition) of `m`. -/
structure Partition (m : Nat) where
  /-- Row lengths of the Young diagram in weakly decreasing order. -/
  parts : List Nat
  /-- Every row has positive length. -/
  pos : ∀ p ∈ parts, 0 < p
  /-- Row lengths are weakly decreasing. -/
  sorted : List.Pairwise (· ≥ ·) parts
  /-- Total number of boxes equals `m`. -/
  sum_eq : parts.sum = m

/-- An `r`-tuple of Young diagrams (multipartition) of total size `n`. -/
structure Multipartition (r n : Nat) where
  /-- Sizes of the `r` component Young diagrams. -/
  sizes : Fin r → Nat
  /-- Component sizes sum to `n`. -/
  sum_sizes : natFinSum sizes = n
  /-- Component Young diagram for each irreducible representation of `G`. -/
  diags : ∀ i : Fin r, Partition (sizes i)

/-- A complete Schur-irreducible family of representations of a finite group `G` of order `ordG`. -/
def IsCompleteIrrG (G : Type) [Group G] (ordG : Nat) (k : Type) [Field k]
    (r : Nat) (irrG : Fin r → FinRep G k) : Prop :=
  (∀ i, IsIrrep (irrG i)) ∧
  (∀ i (f : RepHom (irrG i) (irrG i)), ∃ c : k, ∀ v, f.toFun v = vSmul c v) ∧
  (∀ i j, i ≠ j → ∀ (f : RepHom (irrG i) (irrG j)) v, f.toFun v = vZero) ∧
  natFinSum (fun i => (irrG i).dim * (irrG i).dim) = ordG

/-- A complete Young-diagram family of Schur-irreducible representations of `S_m` for all `m <= n`. -/
def IsCompleteIrrSym (n : Nat) (k : Type) [Field k]
    (irrSym : ∀ (m : Nat), Partition m → FinRep (Equiv.Perm (Fin m)) k) : Prop :=
  (∀ m, m ≤ n → ∀ (lam : Partition m), IsIrrep (irrSym m lam)) ∧
  (∀ m, m ≤ n → ∀ (lam : Partition m) (f : RepHom (irrSym m lam) (irrSym m lam)),
    ∃ c : k, ∀ v, f.toFun v = vSmul c v) ∧
  (∀ m, m ≤ n → ∀ (lam mu : Partition m), lam ≠ mu →
    ∀ (f : RepHom (irrSym m lam) (irrSym m mu)) v, f.toFun v = vZero) ∧
  (∀ m, m ≤ n → ∃ l : List (Partition m),
    l.Nodup ∧ (∀ lam : Partition m, lam ∈ l) ∧
    (l.map (fun lam => (irrSym m lam).dim * (irrSym m lam).dim)).sum = natFact m)

/--
Main theorem (mo-138054): Natural construction and complete classification of
all irreducible representations of the wreath product `G ≀ S_n` indexed by
`r`-multipartitions (tuples of Young diagrams) of `n`, over any field `k` of
characteristic zero.
-/
theorem main :
    ∀ (G : Type) [Group G] (ordG : Nat) (enumG : Fin ordG → G),
      (∀ i j, enumG i = enumG j → i = j) →
      (∀ g : G, ∃ i, enumG i = g) →
      ∀ (n : Nat) (k : Type) [Field k],
        (∀ m : Nat, (m : k) = 0 → m = 0) →
        ∀ (r : Nat) (irrG : Fin r → FinRep G k),
          IsCompleteIrrG G ordG k r irrG →
          ∀ (irrSym : ∀ (m : Nat), Partition m → FinRep (Equiv.Perm (Fin m)) k),
            IsCompleteIrrSym n k irrSym →
            ∃ V : Multipartition r n → FinRep (WreathProd G n) k,
              -- 1. Multinomial dimension formula
              (∀ Λ : Multipartition r n,
                (V Λ).dim * natFinProd (fun i => natFact (Λ.sizes i)) =
                  natFact n * natFinProd (fun i =>
                    (irrG i).dim ^ (Λ.sizes i) *
                      (irrSym (Λ.sizes i) (Λ.diags i)).dim)) ∧
              -- 2. Irreducibility and Schur's lemma
              (∀ Λ : Multipartition r n, IsIrrep (V Λ)) ∧
              (∀ Λ : Multipartition r n, ∀ (f : RepHom (V Λ) (V Λ)),
                ∃ c : k, ∀ v, f.toFun v = vSmul c v) ∧
              -- 3. Pairwise non-isomorphism
              (∀ Λ Μ : Multipartition r n, Λ ≠ Μ →
                ∀ (f : RepHom (V Λ) (V Μ)) v, f.toFun v = vZero) ∧
              -- 4. Sum of squares equals |G ≀ S_n| = |G|^n * n!
              (∃ L : List (Multipartition r n),
                L.Nodup ∧ (∀ Λ : Multipartition r n, Λ ∈ L) ∧
                (L.map (fun Λ => (V Λ).dim * (V Λ).dim)).sum = ordG ^ n * natFact n) ∧
              -- 5. Completeness: every irrep of G ≀ S_n is isomorphic to a unique V^Lambda
              (∀ M : FinRep (WreathProd G n) k, IsIrrep M →
                ∃! Λ : Multipartition r n, Nonempty (RepIso (V Λ) M)) := by
  sorry

end OMA.S_mo_138054
