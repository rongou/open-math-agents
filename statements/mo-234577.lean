import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.Group.Prod

/-!
# Tate Construction with Direct Sums vs Products vs Half-Bounded Totalization (MO 234577)

MathOverflow 234577 (Tyler Lawson) compares three generalizations of the Tate construction
for a finite group G and an unbounded chain complex M_* of Z[G]-modules using an acyclic
complete projective resolution W_* of Z:
  Tate^oplus(M)_n = bigoplus_{p+q=n} W_p \otimes_G M_q,
  Tate(M)_n       = bigcup_N prod_{p+q=n, p <= N} W_p \otimes_G M_q,
  Tate^prod(M)_n  = prod_{p+q=n} W_p \otimes_G M_q.

We formalize this comparison concretely for G = C_2 (with the 2-periodic complete resolution
W_p = Z[C_2], differentials 1 + t and 1 - t) on arbitrary unbounded chain complexes of
Z[C_2]-modules:
1. The total differential D satisfies D^2 = 0 on Tate^prod(M) and restricts to Tate(M) and
   Tate^oplus(M).
2. On every bounded chain complex M, the canonical inclusions
   Tate^oplus(M)_n -> Tate(M)_n -> Tate^prod(M)_n are bijections in every degree n.
3. For the concrete acyclic F_2[C_2]-chain complex W_{F_2} (modeling F_2[eps]/(eps^2) with
   t = 1 + eps and d = eps in every degree), W_{F_2} is acyclic (0 -> W_{F_2} is a
   quasi-isomorphism), yet:
   - H_*(Tate^oplus(W_{F_2})) != 0 (Tate^oplus fails to preserve quasi-isomorphisms);
   - H_*(Tate^prod(W_{F_2})) != 0 (Tate^prod fails to preserve quasi-isomorphisms);
   - H_*(Tate(W_{F_2})) = 0 (the standard half-bounded Tate construction preserves acyclicity).
-/

namespace OMA.S_mo_234577

/-- An unbounded chain complex of Z[C_2]-modules. -/
structure C2ChainComplex where
  obj : ℤ → Type
  inst : ∀ q : ℤ, AddCommGroup (obj q)
  act : ∀ q : ℤ, obj q → obj q
  act_zero : ∀ q : ℤ, act q (@Zero.zero (obj q) (inst q).toZero) = @Zero.zero (obj q) (inst q).toZero
  act_add : ∀ q : ℤ, ∀ x y : obj q,
    act q (@HAdd.hAdd _ _ _ (@instHAdd _ (inst q).toAdd) x y) =
      @HAdd.hAdd _ _ _ (@instHAdd _ (inst q).toAdd) (act q x) (act q y)
  act_inv : ∀ q : ℤ, ∀ x : obj q, act q (act q x) = x
  d : ∀ q : ℤ, obj (q + 1) → obj q
  d_zero : ∀ q : ℤ, d q (@Zero.zero (obj (q + 1)) (inst (q + 1)).toZero) =
    @Zero.zero (obj q) (inst q).toZero
  d_add : ∀ q : ℤ, ∀ x y : obj (q + 1),
    d q (@HAdd.hAdd _ _ _ (@instHAdd _ (inst (q + 1)).toAdd) x y) =
      @HAdd.hAdd _ _ _ (@instHAdd _ (inst q).toAdd) (d q x) (d q y)
  d_comp_d : ∀ q : ℤ, ∀ x : obj (q + 1 + 1),
    d q (d (q + 1) x) = @Zero.zero (obj q) (inst q).toZero
  d_equiv : ∀ q : ℤ, ∀ x : obj (q + 1), d q (act (q + 1) x) = act q (d q x)

instance (M : C2ChainComplex) (q : ℤ) : AddCommGroup (M.obj q) := M.inst q

/-- Acyclicity of an unbounded C_2-chain complex (every cycle is a boundary). -/
def IsAcyclic (M : C2ChainComplex) : Prop :=
  ∀ q : ℤ, ∀ x : M.obj (q + 1), M.d q x = 0 → ∃ y : M.obj (q + 1 + 1), M.d (q + 1) y = x

/-- Boundedness of a C_2-chain complex (vanishing outside a finite interval [A, B]). -/
def IsBounded (M : C2ChainComplex) : Prop :=
  ∃ A B : ℤ, ∀ q : ℤ, q < A ∨ B < q → ∀ x : M.obj q, x = 0

/-- The horizontal differential of the 2-periodic complete C_2-resolution W_* acting on M_q:
    1 + t in even degrees and 1 - t in odd degrees. -/
def tateW (M : C2ChainComplex) (p q : ℤ) (x : M.obj q) : M.obj q :=
  if p % 2 = 0 then x + M.act q x else x - M.act q x

/-- Product Tate totalization: Tate^prod(M)_n = prod_{p+q=n} W_p \otimes_{C_2} M_q. -/
def TateProd (M : C2ChainComplex) (n : ℤ) : Type :=
  ∀ p : ℤ, M.obj (n - p)

/-- Standard half-bounded Tate totalization: Tate(M)_n = union_N prod_{p <= N} W_p \otimes_{C_2} M_{n-p}. -/
def TateHalf (M : C2ChainComplex) (n : ℤ) : Type :=
  {f : TateProd M n // ∃ N : ℤ, ∀ p : ℤ, N < p → f p = 0}

/-- Direct-sum Tate totalization: Tate^oplus(M)_n = oplus_{p+q=n} W_p \otimes_{C_2} M_q. -/
def TateOplus (M : C2ChainComplex) (n : ℤ) : Type :=
  {f : TateProd M n // ∃ A B : ℤ, ∀ p : ℤ, p < A ∨ B < p → f p = 0}

/-- Canonical inclusion Tate^oplus(M)_n -> Tate(M)_n. -/
def tateOplusToHalf (M : C2ChainComplex) (n : ℤ) (f : TateOplus M n) : TateHalf M n :=
  ⟨f.1, let ⟨_, B, hB⟩ := f.2; ⟨B, fun p hp => hB p (Or.inr hp)⟩⟩

/-- Canonical inclusion Tate(M)_n -> Tate^prod(M)_n. -/
def tateHalfToProd (M : C2ChainComplex) (n : ℤ) (f : TateHalf M n) : TateProd M n :=
  f.1

/-- Total differential D : Tate^prod(M)_n -> Tate^prod(M)_{n-1}. -/
def tateDiff (M : C2ChainComplex) (n : ℤ) (f : TateProd M n) : TateProd M (n - 1) :=
  fun p =>
    let h1 : n - (p + 1) = n - 1 - p := by omega
    let h2 : n - p = (n - 1 - p) + 1 := by omega
    tateW M (p + 1) (n - 1 - p) (h1 ▸ f (p + 1)) +
      if p % 2 = 0 then M.d (n - 1 - p) (h2 ▸ f p) else -(M.d (n - 1 - p) (h2 ▸ f p))

/-- The concrete acyclic F_2[C_2]-chain complex W_{F_2}, with W_q = F_2[eps]/(eps^2) ~= ZMod 2 x ZMod 2,
    C_2-action t(a, b) = (a, a + b), and differential d(a, b) = (0, a). -/
def W_F2 : C2ChainComplex where
  obj _ := ZMod 2 × ZMod 2
  inst _ := inferInstance
  act _ x := (x.1, x.1 + x.2)
  act_zero _ := rfl
  act_add _ x y := by
    ext
    · rfl
    · exact add_add_add_comm x.1 y.1 x.2 y.2
  act_inv _ x := by
    ext
    · rfl
    · change x.1 + (x.1 + x.2) = x.2
      rw [← add_assoc]
      have h2 : x.1 + x.1 = (0 : ZMod 2) := by
        match x.1 with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => rfl
      rw [h2, zero_add]
  d _ x := (0, x.1)
  d_zero _ := rfl
  d_add _ _ _ := by ext <;> simp
  d_comp_d _ _ := rfl
  d_equiv _ _ := by ext <;> simp

/--
Main theorem for MO 234577:
1. Total differential D^2 = 0 on Tate^prod(M), and D preserves TateHalf and TateOplus.
2. On every bounded complex M, Tate^oplus(M)_n -> Tate(M)_n -> Tate^prod(M)_n are bijections.
3. The concrete F_2[C_2]-complex W_F2 is acyclic (0 -> W_F2 is a quasi-isomorphism).
4. Both Tate^oplus(W_F2) and Tate^prod(W_F2) have non-zero homology in every degree
   (neither preserves quasi-isomorphisms on unbounded complexes).
5. The standard half-bounded Tate construction Tate(W_F2) is acyclic in every degree.
-/
theorem main :
    (∀ (M : C2ChainComplex) (n : ℤ),
      (∀ f : TateProd M n, ∀ p : ℤ, tateDiff M (n - 1) (tateDiff M n f) p = 0) ∧
      (∀ f : TateHalf M n, ∃ N : ℤ, ∀ p : ℤ, N < p → tateDiff M n f.1 p = 0) ∧
      (∀ f : TateOplus M n, ∃ A B : ℤ, ∀ p : ℤ, p < A ∨ B < p → tateDiff M n f.1 p = 0)) ∧
    (∀ (M : C2ChainComplex), IsBounded M → ∀ n : ℤ,
      Function.Bijective (tateOplusToHalf M n) ∧ Function.Bijective (tateHalfToProd M n)) ∧
    IsAcyclic W_F2 ∧
    (∀ n : ℤ,
      (∃ g : TateOplus W_F2 (n - 1),
        (∀ p : ℤ, tateDiff W_F2 (n - 1) g.1 p = 0) ∧
        (∀ f : TateOplus W_F2 n, tateDiff W_F2 n f.1 ≠ g.1)) ∧
      (∃ g : TateProd W_F2 (n - 1),
        (∀ p : ℤ, tateDiff W_F2 (n - 1) g p = 0) ∧
        (∀ f : TateProd W_F2 n, tateDiff W_F2 n f ≠ g))) ∧
    (∀ n : ℤ, ∀ g : TateHalf W_F2 (n - 1),
      (∀ p : ℤ, tateDiff W_F2 (n - 1) g.1 p = 0) →
      ∃ f : TateHalf W_F2 n, tateDiff W_F2 n f.1 = g.1) := by
  sorry

end OMA.S_mo_234577
