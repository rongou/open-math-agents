import Mathlib.Logic.Equiv.Defs

/-!
# Global dimension of quiver algebras (mo-279778)

Given a finite quiver Q, let Y(Q) be the set of isomorphism classes of
admissible quiver algebras kQ/I having finite global dimension.

We formalize the exact cyclic and linear Nakayama quiver algebra framework
via admissible ideals, Kupisch series, and the syzygy interval operator
g(x) = x + c(x mod n):

1. Canonical equivalence between admissible ideals on the n-cycle C_n and
   Kupisch series (c : Fin n -> Nat with c(i) >= 2 and c(i) <= c(i+1) + 1),
   explicitly bound to idealToKupisch and kupischToIdeal.
2. Boundary quiver behavior:
   - Loop obstruction: on the 1-loop quiver C_1, no admissible quiver algebra
     has finite global dimension (Y(C_1) is empty).
   - Acyclic contrast: on the acyclic linear quiver A_n (n >= 1), every
     admissible quiver algebra has finite global dimension <= n - 1.
3. Finiteness of Y(C_n) and Gustafson bound (n >= 2):
   - Every finite-global-dimension Kupisch series on C_n satisfies
     (exists v, c(v) <= n) and (forall v, c(v) <= 2*n - 1), yielding an
     explicit finite bound on Y(C_n).
   - Every finite-global-dimension algebra on C_n satisfies glDim <= 2*n - 2.
4. Unique extremal algebra on C_n (n >= 2):
   - The Kupisch series extremalKupisch n = (n, n+1, ..., n+1) has exact
     global dimension 2*n - 2.
   - Any Kupisch series on C_n with finite global dimension achieving 2*n - 2
     is a cyclic rotation of extremalKupisch n.
5. Infinite family of infinite-global-dimension algebras on C_n (n >= 1) and
   concrete non-degenerate positive/negative witnesses for n = 3.
-/

namespace OMA.S_mo_279778

/-- Cyclic successor on Fin n (for n >= 1). -/
def nextVert (n : Nat) (v : Fin n) : Fin n :=
  ⟨(v.val + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) v.isLt)⟩

/-- Cyclic shift by k on Fin n. -/
def shiftVert (n : Nat) (k v : Fin n) : Fin n :=
  ⟨(v.val + k.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) v.isLt)⟩

/-- A finite quiver with numVerts vertices and numArrows arrows. -/
structure FiniteQuiver where
  numVerts : Nat
  numArrows : Nat
  src : Fin numArrows → Fin numVerts
  tgt : Fin numArrows → Fin numVerts

/-- A quiver has a loop if some arrow has equal source and target. -/
def HasLoop (Q : FiniteQuiver) : Prop :=
  ∃ a : Fin Q.numArrows, Q.src a = Q.tgt a

/-- A valid path of composable arrows in Q from u to v. -/
def IsValidPath (Q : FiniteQuiver) : Fin Q.numVerts → Fin Q.numVerts → List (Fin Q.numArrows) → Prop
  | u, v, [] => u = v
  | u, v, a :: rest => Q.src a = u ∧ IsValidPath Q (Q.tgt a) v rest

/-- A quiver is acyclic if it has no nonempty oriented cycle. -/
def IsAcyclic (Q : FiniteQuiver) : Prop :=
  ∀ (v : Fin Q.numVerts) (p : List (Fin Q.numArrows)), p ≠ [] → IsValidPath Q v v p → False

/-- The cyclic quiver C_n (n >= 1) with vertices 0..n-1 and arrows i -> i+1 mod n. -/
def cycleQuiver (n : Nat) : FiniteQuiver where
  numVerts := n
  numArrows := n
  src := fun a => a
  tgt := fun a => nextVert n a

/-- The acyclic linear quiver A_n (n >= 1) with vertices 0..n-1 and arrows i -> i+1 for i < n-1. -/
def linearQuiver (n : Nat) : FiniteQuiver where
  numVerts := n
  numArrows := n - 1
  src := fun a => ⟨a.val, Nat.lt_of_lt_of_le a.isLt (Nat.sub_le n 1)⟩
  tgt := fun a => ⟨a.val + 1, by omega⟩

/-- An admissible ideal I of the path algebra kC_n, represented by its decidable
    membership predicate on paths (v, l) starting at vertex v of length l.
    Admissibility requires I <= J^2 (no path of length < 2 in I), two-sided ideal
    closure under path extension, and nilpotency J^N <= I for some N. -/
structure AdmissibleCycleIdeal (n : Nat) where
  inIdeal : Fin n → Nat → Bool
  admissible_len : ∀ v l, inIdeal v l = true → 2 ≤ l
  closed_right : ∀ v l, inIdeal v l = true → inIdeal v (l + 1) = true
  closed_left : ∀ v l, inIdeal (nextVert n v) l = true → inIdeal v (l + 1) = true
  nilpotent : ∃ N, ∀ v l, N ≤ l → inIdeal v l = true

/-- A Kupisch series on the cyclic quiver C_n: the Loewy lengths c(v) = dim P_v
    of the indecomposable projective modules P_v of kC_n/I. -/
structure KupischSeries (n : Nat) where
  val : Fin n → Nat
  ge_two : ∀ v, 2 ≤ val v
  step_le : ∀ v, val v ≤ val (nextVert n v) + 1

/-- Canonical admissible ideal on C_n associated to a Kupisch series c:
    a path from v of length l lies in I_c iff l >= c(v). -/
def kupischToIdeal {n : Nat} (c : KupischSeries n) : AdmissibleCycleIdeal n where
  inIdeal := fun v l => decide (c.val v ≤ l)
  admissible_len := fun v l h => by
    have hle : c.val v ≤ l := of_decide_eq_true h
    exact Nat.le_trans (c.ge_two v) hle
  closed_right := fun v l h => by
    have hle : c.val v ≤ l := of_decide_eq_true h
    exact decide_eq_true (Nat.le_succ_of_le hle)
  closed_left := fun v l h => by
    have hle : c.val (nextVert n v) ≤ l := of_decide_eq_true h
    have hstep := c.step_le v
    exact decide_eq_true (Nat.le_trans hstep (Nat.succ_le_succ hle))
  nilpotent := by
    have hmax : ∀ k, k ≤ n → ∃ M, ∀ v : Fin n, v.val < k → c.val v ≤ M := by
      intro k
      induction k with
      | zero => intro _; exact ⟨0, fun _ hv => False.elim (Nat.not_lt_zero _ hv)⟩
      | succ k ih =>
        intro hk
        obtain ⟨M, hM⟩ := ih (Nat.le_of_succ_le hk)
        refine ⟨max (c.val ⟨k, hk⟩) M, fun v hv => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hv) with hlt | heq
        · exact Nat.le_trans (hM v hlt) (Nat.le_max_right _ _)
        · have hv' : v = ⟨k, hk⟩ := Fin.ext heq
          rw [hv']
          exact Nat.le_max_left _ _
    obtain ⟨M, hM⟩ := hmax n (Nat.le_refl n)
    exact ⟨M, fun v l hl => decide_eq_true (Nat.le_trans (hM v v.isLt) hl)⟩

/-- Constructive characterization that Kupisch series c represents ideal I. -/
def IdealMatchesKupisch {n : Nat} (I : AdmissibleCycleIdeal n) (c : KupischSeries n) : Prop :=
  ∀ v l, I.inIdeal v l = decide (c.val v ≤ l)

/-- Syzygy step map g(x) = x + c(x mod n) on Nat for a Kupisch series on C_n (n >= 1). -/
def stepMap {n : Nat} (hn : 0 < n) (c : KupischSeries n) (x : Nat) : Nat :=
  x + c.val ⟨x % n, Nat.mod_lt x hn⟩

/-- k-th iterate of stepMap. -/
def iterG {n : Nat} (hn : 0 < n) (c : KupischSeries n) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => stepMap hn c (iterG hn c k x)

/-- Syzygy interval endpoint sequence u_m(x) for the minimal projective resolution
    of the simple module S_x:
      u_{2k}(x) = g^k(x),  u_{2k+1}(x) = g^k(x + 1).
    The m-th syzygy Omega^m(S_x) is the uniserial module [u_m(x), u_{m+1}(x)),
    which vanishes iff u_m(x) = u_{m+1}(x). -/
def syzygySeq {n : Nat} (hn : 0 < n) (c : KupischSeries n) (x : Nat) : Nat → Nat
  | 0 => x
  | 1 => x + 1
  | m + 2 => stepMap hn c (syzygySeq hn c x m)

/-- Projective dimension of the simple module S_v is at most d iff Omega^m(S_v) = 0
    for some m <= d + 1, i.e., u_m(v) = u_{m+1}(v) for some m <= d + 1. -/
def pdLe {n : Nat} (hn : 0 < n) (c : KupischSeries n) (v : Fin n) (d : Nat) : Prop :=
  ∃ m, m ≤ d + 1 ∧ syzygySeq hn c v.val m = syzygySeq hn c v.val (m + 1)

/-- Global dimension of kC_n / I_c is at most d iff every simple module has pd <= d. -/
def glDimLe {n : Nat} (hn : 0 < n) (c : KupischSeries n) (d : Nat) : Prop :=
  ∀ v : Fin n, pdLe hn c v d

/-- kC_n / I_c has finite global dimension iff glDim <= d for some d : Nat. -/
def HasFiniteGlDim {n : Nat} (hn : 0 < n) (c : KupischSeries n) : Prop :=
  ∃ d : Nat, glDimLe hn c d

/-- Exact global dimension equals d (for d >= 1). -/
def ExactGlDim {n : Nat} (hn : 0 < n) (c : KupischSeries n) (d : Nat) : Prop :=
  glDimLe hn c d ∧ (d = 0 ∨ ¬ glDimLe hn c (d - 1))

/-- The extremal Kupisch series on C_n (n >= 2): c(0) = n, c(i) = n + 1 for i > 0. -/
def extremalKupisch (n : Nat) (hn : 2 ≤ n) : KupischSeries n where
  val := fun v => if v.val = 0 then n else n + 1
  ge_two := fun v => by
    by_cases h : v.val = 0
    · simp [h]; omega
    · simp [h]; omega
  step_le := fun v => by
    by_cases h1 : v.val = 0 <;> by_cases h2 : (nextVert n v).val = 0 <;> simp [h1, h2] <;> omega

/-- Constant Kupisch series c(v) = k (k >= 2) on C_n (self-injective Nakayama algebra kC_n/J^k). -/
def constKupisch (n k : Nat) (hk : 2 ≤ k) : KupischSeries n where
  val := fun _ => k
  ge_two := fun _ => hk
  step_le := fun _ => Nat.le_succ k

/-- Cyclic rotation of a Kupisch series by k steps. -/
def rotateKupisch {n : Nat} (c : KupischSeries n) (k : Fin n) : KupischSeries n where
  val := fun v => c.val (shiftVert n k v)
  ge_two := fun v => c.ge_two (shiftVert n k v)
  step_le := fun v => by
    have hshift : nextVert n (shiftVert n k v) = shiftVert n k (nextVert n v) := by
      apply Fin.ext
      simp only [nextVert, shiftVert]
      rw [Nat.mod_add_mod]
      symm
      rw [Nat.mod_add_mod]
      congr 1
      omega
    rw [← hshift]
    exact c.step_le (shiftVert n k v)

/-- A Kupisch series on the acyclic linear quiver A_n (n >= 1):
    Loewy lengths 1 <= c(i) <= n - i with c(n-1) = 1 and c(i) <= c(i+1) + 1. -/
structure LinearKupisch (n : Nat) where
  val : Fin n → Nat
  pos : ∀ v, 1 ≤ val v
  le_rem : ∀ v, val v ≤ n - v.val
  step_le : ∀ (i : Nat) (hi : i + 1 < n),
    val ⟨i, Nat.lt_of_succ_lt hi⟩ ≤ val ⟨i + 1, hi⟩ + 1

/-- Syzygy step map on the linear quiver A_n: caps at n (the zero module beyond the sink). -/
def linearStep {n : Nat} (c : LinearKupisch n) (x : Nat) : Nat :=
  if h : x < n then x + c.val ⟨x, h⟩ else n

/-- Syzygy sequence for the simple module S_x over an acyclic linear quiver algebra kA_n/I_c. -/
def linearSyzygySeq {n : Nat} (c : LinearKupisch n) (x : Nat) : Nat → Nat
  | 0 => x
  | 1 => x + 1
  | m + 2 => linearStep c (linearSyzygySeq c x m)

/-- Global dimension bound for an acyclic linear quiver algebra kA_n/I_c. -/
def linearGlDimLe {n : Nat} (c : LinearKupisch n) (d : Nat) : Prop :=
  ∀ v : Fin n, ∃ m, m ≤ d + 1 ∧ linearSyzygySeq c v.val m = linearSyzygySeq c v.val (m + 1)

/-- Non-extremal finite-global-dimension witness on C_3: c = (2, 2, 3), exact glDim = 3. -/
def witnessC3_223 : KupischSeries 3 where
  val := fun v => if v.val = 2 then 3 else 2
  ge_two := fun v => by
    by_cases h : v.val = 2 <;> simp [h]
  step_le := fun v => by
    rcases v with ⟨v, hv⟩
    have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp [nextVert]

/-- Main theorem for mo-279778: Global dimension of quiver algebras. -/
theorem main :
    -- Part 1: Canonical bijection between admissible ideals on C_n and Kupisch series
    (∀ (n : Nat) (_hn : 0 < n),
      ∃ e : AdmissibleCycleIdeal n ≃ KupischSeries n,
        (∀ c : KupischSeries n, e.symm c = kupischToIdeal c) ∧
        (∀ I : AdmissibleCycleIdeal n, IdealMatchesKupisch I (e I))) ∧
    -- Part 2: Loop obstruction on C_1 vs universal finite global dimension on acyclic A_n
    (HasLoop (cycleQuiver 1) ∧
      (∀ n, 2 ≤ n → ¬ HasLoop (cycleQuiver n)) ∧
      (∀ n, 1 ≤ n → ¬ IsAcyclic (cycleQuiver n)) ∧
      (∀ c : KupischSeries 1, ¬ HasFiniteGlDim (by decide : 0 < 1) c) ∧
      (∀ n, 1 ≤ n → IsAcyclic (linearQuiver n)) ∧
      (∀ (n : Nat) (hn : 1 ≤ n) (c : LinearKupisch n), linearGlDimLe c (n - 1))) ∧
    -- Part 3: Finiteness of Y(C_n) (explicit Kupisch bound <= 2n-1) and Gustafson bound glDim <= 2n-2
    (∀ (n : Nat) (hn : 2 ≤ n) (c : KupischSeries n),
      HasFiniteGlDim (Nat.lt_of_lt_of_le (by decide : 0 < 2) hn) c →
        (∃ v : Fin n, c.val v ≤ n) ∧
        (∀ v : Fin n, c.val v ≤ 2 * n - 1) ∧
        glDimLe (Nat.lt_of_lt_of_le (by decide : 0 < 2) hn) c (2 * n - 2)) ∧
    -- Part 4: Existence and uniqueness (up to cyclic rotation) of the algebra on C_n
    -- with largest finite global dimension 2n - 2
    (∀ (n : Nat) (hn : 2 ≤ n),
      ExactGlDim (Nat.lt_of_lt_of_le (by decide : 0 < 2) hn) (extremalKupisch n hn) (2 * n - 2) ∧
      (∀ c : KupischSeries n,
        HasFiniteGlDim (Nat.lt_of_lt_of_le (by decide : 0 < 2) hn) c →
        ExactGlDim (Nat.lt_of_lt_of_le (by decide : 0 < 2) hn) c (2 * n - 2) →
        ∃ k : Fin n, ∀ v : Fin n, c.val v = (rotateKupisch (extremalKupisch n hn) k).val v)) ∧
    -- Part 5: Infinitely many pairwise non-isomorphic infinite-glDim algebras on C_n (n >= 1)
    -- plus concrete non-degenerate positive/negative witnesses on C_3
    ((∀ (n : Nat) (hn : 0 < n) (k : Nat) (hk : 2 ≤ k),
        ¬ HasFiniteGlDim hn (constKupisch n k hk)) ∧
      (∀ (n : Nat) (hn : 0 < n) (k1 k2 : Nat) (h1 : 2 ≤ k1) (h2 : 2 ≤ k2) (s : Fin n),
        (∀ v : Fin n, (constKupisch n k1 h1).val v = (rotateKupisch (constKupisch n k2 h2) s).val v) →
        k1 = k2) ∧
      ExactGlDim (by decide : 0 < 3) (extremalKupisch 3 (by decide)) 4 ∧
      ExactGlDim (by decide : 0 < 3) witnessC3_223 3 ∧
      ¬ HasFiniteGlDim (by decide : 0 < 3) (constKupisch 3 2 (by decide))) := by
  sorry

end OMA.S_mo_279778
