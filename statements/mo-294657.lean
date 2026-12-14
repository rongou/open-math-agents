import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Quotient.Defs

namespace OMA.S_mo_294657

/-!
# Higher Cycle Class Maps, Torsion Obstructions, and the Deligne Complex (MO 294657)

Formalization of the complete answer to MathOverflow 294657 ("Chern class map
and the exponential sequence"):

1. The r = 1 exponential sequence mechanism:
   For any exact sequence of abelian groups A -c-> H -alpha-> V where V is a
   C-vector space (modeling H^1(O_X^*) -> H^2(Z(1)) -> H^2(O_X)), the induced
   map coker(c) = H / im(c) -> V is injective; hence coker(c) is torsion-free
   and every torsion element of H lies in im(c).
2. Torsion obstruction for r >= 2 (negative answer to embedding coker(c^r_X)
   in any coherent cohomology group):
   Whenever a homomorphism c : A -> H has a torsion element h in H outside im(c)
   (as happens for c^r_X with r >= 2 via Atiyah-Hirzebruch / Totaro examples),
   coker(c) has a nonzero torsion element and therefore admits NO injective
   additive homomorphism into any C-vector space (in particular into no
   coherent cohomology group H^q(X, F)). Witnessed concretely by Z -> Z x Z/2Z.
3. Hodge-theoretic obstruction even modulo torsion (why H^{2r}(O_X) = H^{0,2r}
   is too small for r >= 2):
   Modeling a pure weight-2r Hodge decomposition H^{2r}(C) = bigoplus_{p=0}^{2r}
   H^{p, 2r-p} explicitly:
   - For r = 1, the Deligne quotient projection pi_{<1} coincides with the single
     coherent cohomology projection pi_{0, 2} onto H^{0, 2} = H^2(O_X), and a
     real class v lies in H^{1, 1} iff pi_{0, 2}(v) = 0.
   - For every r >= 2, there is an explicit conjugate-symmetric weight-2r Hodge
     structure with H^{0, 2r} = 0 and an explicit nonzero real class v whose
     projection to H^{0, 2r} vanishes, yet v is NOT a Hodge (r, r)-class (and
     its Deligne projection pi_{<r}(v) is nonzero at p = 1).
4. The higher exponential (Deligne) exactness mechanism:
   For any conjugate-symmetric integral-to-Hodge map iota : H_Z -> H^{2r}(C),
   the Hodge classes Hdg^r = { h | forall p != r, (iota h)_p = 0 } equal
   ker(pi_{<r} o iota), so H_Z / Hdg^r embeds injectively into the Deligne
   hypercohomology bigoplus_{p < r} H^{p, 2r-p} (which reduces to the single
   coherent cohomology group H^{0, 2} precisely when r = 1).
-/

/-- Pure weight-2r Hodge decomposition H^{2r}(C) = bigoplus_{p=0}^{2r} H^{p, 2r-p},
    where dim p is the Hodge number h^{p, 2r-p}. -/
abbrev HodgeSpace (r : ℕ) (dim : Fin (2 * r + 1) → ℕ) : Type :=
  (p : Fin (2 * r + 1)) → (Fin (dim p) → ℂ)

/-- Opposite Hodge index 2r - p in Fin (2r + 1). -/
def oppIndex {r : ℕ} (p : Fin (2 * r + 1)) : Fin (2 * r + 1) :=
  ⟨2 * r - p.val, Nat.lt_succ_of_le (Nat.sub_le (2 * r) p.val)⟩

/-- Real (conjugate-symmetric) class in a symmetric weight-2r Hodge decomposition
    with dim (2r - p) = dim p: the (2r - p, p)-component equals the complex
    conjugate of the (p, 2r - p)-component. -/
def IsRealHodgeClass {r : ℕ} {dim : Fin (2 * r + 1) → ℕ}
    (hsym : ∀ p : Fin (2 * r + 1), dim (oppIndex p) = dim p)
    (v : HodgeSpace r dim) : Prop :=
  ∀ (p : Fin (2 * r + 1)) (j : Fin (dim p)),
    v (oppIndex p) (Fin.cast (hsym p).symm j) = starRingEnd ℂ (v p j)

/-- A class v in H^{2r}(C) is a Hodge (r, r)-class: all components with p != r vanish. -/
def IsHodgeRRClass {r : ℕ} {dim : Fin (2 * r + 1) → ℕ} (v : HodgeSpace r dim) : Prop :=
  ∀ p : Fin (2 * r + 1), p.val ≠ r → v p = 0

/-- Projection pi_{0, 2r} onto the single coherent cohomology summand H^{0, 2r} = H^{2r}(O_X). -/
def projH02r {r : ℕ} {dim : Fin (2 * r + 1) → ℕ} (v : HodgeSpace r dim) :
    Fin (dim ⟨0, Nat.zero_lt_succ (2 * r)⟩) → ℂ :=
  v ⟨0, Nat.zero_lt_succ (2 * r)⟩

/-- Projection pi_{<r} onto the Deligne / Hodge-filtration quotient
    H^{2r}(C) / F^r H^{2r}(C) = bigoplus_{p < r} H^{p, 2r-p}. -/
def projDeligne {r : ℕ} {dim : Fin (2 * r + 1) → ℕ} (v : HodgeSpace r dim) :
    (p : Fin r) →
      (Fin (dim ⟨p.val, Nat.lt_trans p.isLt
        (Nat.lt_succ_of_le (Nat.le_mul_of_pos_left r (Nat.succ_pos 1)))⟩) → ℂ) :=
  fun p => v ⟨p.val, Nat.lt_trans p.isLt
    (Nat.lt_succ_of_le (Nat.le_mul_of_pos_left r (Nat.succ_pos 1)))⟩

/-- Subgroup of integral Hodge (r, r)-classes Hdg^r inside H_Z for an additive map
    iota : H_Z -> H^{2r}(C). -/
def hodgeSubgroup {H : Type} [AddCommGroup H] {r : ℕ} {dim : Fin (2 * r + 1) → ℕ}
    (iota : H →+ HodgeSpace r dim) : AddSubgroup H where
  carrier := { h | IsHodgeRRClass (iota h) }
  zero_mem' p _ := congrFun (map_zero iota) p
  add_mem' ha hb p hp :=
    Eq.trans (congrFun (map_add iota _ _) p)
      (Eq.trans (congrArg₂ HAdd.hAdd (ha p hp) (hb p hp)) (zero_add 0))
  neg_mem' ha p hp :=
    Eq.trans (congrFun (map_neg iota _) p)
      (Eq.trans (congrArg Neg.neg (ha p hp)) neg_zero)

/-- Multiplication-by-2 endomorphism of Z, whose cokernel is Z / 2Z. -/
def mulTwoHom : ℤ →+ ℤ where
  toFun k := 2 * k
  map_zero' := mul_zero 2
  map_add' a b := mul_add 2 a b

/-- Inclusion Z -> Z x (Z / 2Z) modeling a cycle map missing a 2-torsion Betti class. -/
def torsionWitnessMap : ℤ →+ ℤ × (ℤ ⧸ mulTwoHom.range) where
  toFun k := (k, 0)
  map_zero' := rfl
  map_add' _ _ := Prod.ext rfl (add_zero 0).symm

/-- Main theorem: complete answer to MO 294657 on higher cycle class maps,
    torsion obstructions, and the Deligne (higher exponential) exact sequence. -/
theorem main :
    -- Part 1: The r = 1 exponential sequence mechanism
    (∀ (A H V : Type) [AddCommGroup A] [AddCommGroup H] [AddCommGroup V] [Module ℂ V]
      (c : A →+ H) (α : H →+ V),
      (∀ h : H, h ∈ c.range ↔ α h = 0) →
      (∃ φ : (H ⧸ c.range) →+ V, Function.Injective φ) ∧
      (∀ (n : ℕ), 0 < n → ∀ x : H ⧸ c.range, n • x = 0 → x = 0) ∧
      (∀ (n : ℕ), 0 < n → ∀ h : H, n • h = 0 → h ∈ c.range)) ∧
    -- Part 2: Torsion obstruction for r >= 2 (no embedding into any coherent cohomology group)
    ((∀ (A H : Type) [AddCommGroup A] [AddCommGroup H] (c : A →+ H),
        (∃ (h : H) (n : ℕ), 0 < n ∧ n • h = 0 ∧ h ∉ c.range) →
        ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (φ : (H ⧸ c.range) →+ V),
          ¬ Function.Injective φ) ∧
      (∃ h : ℤ × (ℤ ⧸ mulTwoHom.range),
        (2 : ℕ) • h = 0 ∧ h ∉ torsionWitnessMap.range) ∧
      (∀ (V : Type) [AddCommGroup V] [Module ℂ V]
        (φ : ((ℤ × (ℤ ⧸ mulTwoHom.range)) ⧸ torsionWitnessMap.range) →+ V),
          ¬ Function.Injective φ)) ∧
    -- Part 3: Hodge-theoretic contrast between r = 1 and r >= 2 (modulo torsion)
    ((∀ (dim : Fin (2 * 1 + 1) → ℕ) (hsym : ∀ p : Fin (2 * 1 + 1), dim (oppIndex p) = dim p)
        (v : HodgeSpace 1 dim),
        IsRealHodgeClass hsym v →
        (IsHodgeRRClass v ↔ projH02r v = 0)) ∧
      (∀ (r : ℕ), 2 ≤ r →
        ∃ (dim : Fin (2 * r + 1) → ℕ)
          (hsym : ∀ p : Fin (2 * r + 1), dim (oppIndex p) = dim p)
          (v : HodgeSpace r dim),
          dim ⟨0, Nat.zero_lt_succ (2 * r)⟩ = 0 ∧
          IsRealHodgeClass hsym v ∧
          projH02r v = 0 ∧
          ¬ IsHodgeRRClass v ∧
          projDeligne v ≠ 0)) ∧
    -- Part 4: The higher exponential (Deligne) exactness mechanism for all r >= 1
    (∀ (r : ℕ) (dim : Fin (2 * r + 1) → ℕ)
      (hsym : ∀ p : Fin (2 * r + 1), dim (oppIndex p) = dim p)
      (H : Type) [AddCommGroup H] (iota : H →+ HodgeSpace r dim),
      (∀ h : H, IsRealHodgeClass hsym (iota h)) →
      (∀ h : H, h ∈ hodgeSubgroup iota ↔ projDeligne (iota h) = 0) ∧
      (∃ φ : (H ⧸ hodgeSubgroup iota) →+
          ((p : Fin r) →
            (Fin (dim ⟨p.val, Nat.lt_trans p.isLt
              (Nat.lt_succ_of_le (Nat.le_mul_of_pos_left r (Nat.succ_pos 1)))⟩) → ℂ)),
        Function.Injective φ)) := by
  sorry

end OMA.S_mo_294657
