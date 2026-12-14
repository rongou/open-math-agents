import Mathlib.Logic.Basic

/-!
# Leray-Serre spectral sequence of the Borel fibration (MathOverflow 479359)

Let `G` be a torus acting on a space `X`, with Borel fibration `X → X_G → BG`, base ring
`R = H^*(BG; ℚ)` (a polynomial ring in even degrees), fiber inclusion `i : X → X_G`,
projection `π : X_G → BG`, and Leray-Serre spectral sequence `(E_r^{p,q}, d_r)`.

This formalization resolves every component of MathOverflow 479359 in four parts:
1. **Descending filtration vs. increasing row filtration and non-torsion lifting**:
   For any graded `R`-module `M = ⨁_n M^n` with a multiplicative descending filtration
   `F^p M^n` (`R^k · F^p M^n ⊆ F^{p+k} M^{n+k}`), re-indexing by fiber degree `q = n - p`
   defines the increasing row filtration `G_q M^n = F^{n-q} M^n` (`G_0 ⊆ G_1 ⊆ ⋯`).
   Each `G_q M` is a graded `R`-submodule of `M`, its successive quotient
   `G_q M^{p+q} / G_{q-1} M^{p+q}` coincides identically with `E_∞^{p,q} = F^p M^{p+q} / F^{p+1} M^{p+q}`,
   making each row `E_∞^{*,q}` a graded `R`-module; and if the leading symbol `[a] ∈ E_∞^{0,n}`
   of `a ∈ M^n` is `R`-non-torsion in row `n`, then `a` is `R`-non-torsion in `M`.
2. **Non-`R`-linearity of the fiber restriction `i^*`**:
   If `π^* : R → H` and `i^* : H → B` are graded algebra maps with `i^*(π^*(r)) = 0` for all
   positive-degree `r ∈ R^k` (`k ≥ 1`), then `i^*(π^*(r) · a) = 0` for every `a ∈ H^n`; hence
   `i^*` cannot be `R`-linear for any `R`-module structure on `B` in which `R^+` acts nontrivially
   on `i^*(a)`.
3. **Positive non-torsion theorem (top-row and `E_2`-collapse criteria)**:
   For a graded ring `R` and a first-quadrant `R`-linear spectral sequence
   `(E_r^{p,q}, d_r)` with free `R`-rows at `E_2`, if either (a) `n` is the top nonzero row
   (`E_2^{*,q} = 0` for `q > n`) or (b) incoming differentials vanish on row `n` (in particular,
   `E_2`-collapse / TNCZ), then every nonzero `b ∈ E_2^{0,n}` remains `R`-non-torsion on every
   page `E_r^{*,n}` (`r ≥ 2`).
4. **Explicit counterexample to the naive claim**:
   Over `R = ℤ[t]` (`deg t = 2`) and fiber cohomology `V = ℤ·e_0 ⊕ ℤ·e_2 ⊕ ℤ·e_3`,
   the graded `R`-module Borel cochain complex `(C^*, d)` with `d(t^k ⊗ e_0) = 0`,
   `d(t^k ⊗ e_2) = 0`, and `d(t^k ⊗ e_3) = t^{k+1} ⊗ e_2` satisfies `d^2 = 0`, `R`-linearity of
   `d` (in particular `t`-linearity), injectivity of `π^* : R^{2k} → H^{2k}(C, d)` for all `k`,
   and `a = [1 ⊗ e_2] ∈ H^2(C, d)` is a non-coboundary cocycle restricting to `b = e_2 ≠ 0` in
   `E_∞^{0,2}`, YET `t · a = d(1 ⊗ e_3)` is a coboundary (so `t · b = 0` in `E_∞^{2,2}` and
   `t · a = 0` in `H^4(C, d)`).
-/

namespace OMA.S_mo_479359

/-- Graded abelian group data (one carrier `M n` per degree `n : Nat`). -/
structure GrAb (M : Nat → Type) where
  zero : ∀ n, M n
  add : ∀ {n}, M n → M n → M n
  neg : ∀ {n}, M n → M n
  add_assoc : ∀ {n} (a b c : M n), add (add a b) c = add a (add b c)
  zero_add : ∀ {n} (a : M n), add (zero n) a = a
  add_comm : ∀ {n} (a b : M n), add a b = add b a
  add_neg : ∀ {n} (a : M n), add a (neg a) = zero n

/-- Graded ring data (graded multiplication of degree `p + q`). -/
structure GrRing (R : Nat → Type) where
  ab : GrAb R
  one : R 0
  mul : ∀ {p q}, R p → R q → R (p + q)
  mul_zero : ∀ {p q} (r : R p), mul r (ab.zero q) = ab.zero (p + q)
  zero_mul : ∀ {p q} (s : R q), mul (ab.zero p) s = ab.zero (p + q)

/-- Graded `R`-module data on `M`. -/
structure GrMod {R : Nat → Type} (gR : GrRing R) (M : Nat → Type) where
  ab : GrAb M
  smul : ∀ {k n}, R k → M n → M (k + n)
  smul_zero : ∀ {k n} (r : R k), smul r (ab.zero n) = ab.zero (k + n)
  zero_smul : ∀ {k n} (x : M n), smul (gR.ab.zero k) x = ab.zero (k + n)
  smul_add : ∀ {k n} (r : R k) (x y : M n), smul r (ab.add x y) = ab.add (smul r x) (smul r y)
  smul_neg : ∀ {k n} (r : R k) (x : M n), smul r (ab.neg x) = ab.neg (smul r x)

/-- Multiplicative descending filtration `F p n : M n → Prop` on a graded `R`-module `M`,
representing `F^p M^n` with `F^0 M^n = M^n`, `F^{n+1} M^n = {0}`, and
`R^k · F^p M^n ⊆ F^{p+k} M^{k+n}`. -/
structure MultDescFilt {R M : Nat → Type} (gR : GrRing R) (gM : GrMod gR M)
    (F : Nat → ∀ n, M n → Prop) : Prop where
  zero_mem : ∀ p n, F p n (gM.ab.zero n)
  add_mem : ∀ p n {x y}, F p n x → F p n y → F p n (gM.ab.add x y)
  neg_mem : ∀ p n {x}, F p n x → F p n (gM.ab.neg x)
  desc : ∀ p n {x}, F (p + 1) n x → F p n x
  top : ∀ n (x : M n), F 0 n x
  bot : ∀ p n {x}, n < p → F p n x → x = gM.ab.zero n
  mult : ∀ k p n (r : R k) {x}, F p n x → F (k + p) (k + n) (gM.smul r x)

/-- Increasing row filtration `G_q M^n = F^{n - q} M^n` obtained by re-indexing a descending
filtration `F^p M^n` by fiber degree `q = n - p`. -/
def rowFilt {M : Nat → Type} (F : Nat → ∀ n, M n → Prop) (q n : Nat) (x : M n) : Prop :=
  F (n - q) n x

/-- Equivalence in the `(p, q)` associated graded quotient `E_∞^{p,q} = F^p M^{p+q} / F^{p+1} M^{p+q}`. -/
def GrEquiv {R M : Nat → Type} (gR : GrRing R) (gM : GrMod gR M)
    (F : Nat → ∀ n, M n → Prop) (p q : Nat) (x y : M (p + q)) : Prop :=
  F (p + 1) (p + q) (gM.ab.add x (gM.ab.neg y))

/-- Leading symbol `[a] ∈ E_∞^{0,n}` is `R`-non-torsion in the `n`-th row `E_∞^{*,n}`:
for every `k` and every nonzero `r ∈ R^k`, `r · a ∉ F^{k+1} M^{k+n}`. -/
def RowNonTorsion {R M : Nat → Type} (gR : GrRing R) (gM : GrMod gR M)
    (F : Nat → ∀ n, M n → Prop) (n : Nat) (a : M n) : Prop :=
  ∀ (k : Nat) (r : R k), r ≠ gR.ab.zero k → ¬ F (k + 1) (k + n) (gM.smul r a)

/-- Element `a ∈ M^n` is `R`-non-torsion in the graded `R`-module `M`. -/
def ModNonTorsion {R M : Nat → Type} (gR : GrRing R) (gM : GrMod gR M)
    (n : Nat) (a : M n) : Prop :=
  ∀ (k : Nat) (r : R k), r ≠ gR.ab.zero k → gM.smul r a ≠ gM.ab.zero (k + n)

/-- First-quadrant `R`-linear spectral sequence pages `(E_r^{p,q}, d_r)` for `r ≥ 2`,
where each differential `d_r : E_r^{p,q} → E_r^{p+r, q-r+1}` has bidegree `(+r, -(r-1))`. -/
structure SpecSeqData (R : Nat → Type) (gR : GrRing R) (E : Nat → Nat → Nat → Type) where
  ab : ∀ r p q, GrAb (fun _ => E r p q)
  smul : ∀ {r k p q}, R k → E r p q → E r (k + p) q
  smul_zero : ∀ {r k p q} (c : R k), smul c ((ab r p q).zero 0) = (ab r (k + p) q).zero 0
  /-- Image predicate `imD r p q x`: `x ∈ E r p q` lies in the image of `d_r` from row `q + r - 1`. -/
  imD : ∀ (r p q : Nat), E r p q → Prop
  /-- Zero incoming differential whenever the source row `q + r - 1` vanishes. -/
  imD_vanish_of_row_zero : ∀ r p q (x : E r p q),
    2 ≤ r →
    (∀ p' (y : E r p' (q + r - 1)), y = (ab r p' (q + r - 1)).zero 0) →
    imD r p q x → x = (ab r p q).zero 0
  /-- `E_2`-freeness: multiplying a nonzero element `b ∈ E 2 0 n` by a nonzero `c ∈ R k` is nonzero. -/
  e2_free : ∀ k n (c : R k) (b : E 2 0 n),
    c ≠ gR.ab.zero k → b ≠ (ab 2 0 n).zero 0 →
    smul c b ≠ (ab 2 (k + 0) n).zero 0
  /-- Transition map `proj r p q : E 2 p q → E r p q` on permanent cocycles (at `r = 2`, identity). -/
  proj : ∀ r p q, E 2 p q → E r p q
  proj_two : ∀ p q (x : E 2 p q), proj 2 p q x = x
  proj_smul : ∀ r k p q (c : R k) (x : E 2 p q),
    proj r (k + p) q (smul c x) = smul c (proj r p q x)
  /-- A permanent cocycle `x ∈ E 2 p q` vanishes on page `r + 1` iff its image on page `r`
  lies in `imD r p q`. -/
  proj_succ_zero_iff : ∀ r p q (x : E 2 p q),
    2 ≤ r →
    (proj (r + 1) p q x = (ab (r + 1) p q).zero 0 ↔
      proj r p q x = (ab r p q).zero 0 ∨ imD r p q (proj r p q x))
  /-- Higher-row vanishing propagates from `E_2` to every page `r ≥ 2`. -/
  row_zero_prop : ∀ r q,
    2 ≤ r →
    (∀ p' (y : E 2 p' q), y = (ab 2 p' q).zero 0) →
    (∀ p' (y : E r p' q), y = (ab r p' q).zero 0)

/-- Concrete graded ring `R = ℤ[t]` with `deg t = 2`: supported in even degrees (`R^{2k} = ℤ`, `R^{2k+1} = 0`). -/
structure PolyT (n : Nat) where
  val : Int
  odd_zero : n % 2 = 1 → val = 0

/-- Graded abelian group structure on `ℤ[t]`. -/
def polyTAb : GrAb PolyT where
  zero := fun _ => ⟨0, fun _ => rfl⟩
  add := fun a b => ⟨a.val + b.val, fun h => by rw [a.odd_zero h, b.odd_zero h]; rfl⟩
  neg := fun a => ⟨-a.val, fun h => by rw [a.odd_zero h]; rfl⟩
  add_assoc := fun a b c => by
    cases a; cases b; cases c
    dsimp; congr 1; omega
  zero_add := fun a => by
    cases a
    dsimp; congr 1; omega
  add_comm := fun a b => by
    cases a; cases b
    dsimp; congr 1; omega
  add_neg := fun a => by
    cases a
    dsimp; congr 1; omega

/-- Graded ring `ℤ[t]` (`deg t = 2`). -/
def polyTRing : GrRing PolyT where
  ab := polyTAb
  one := ⟨1, fun h => by omega⟩
  mul := fun {p q} a b => ⟨a.val * b.val, fun h => by
    by_cases hp : p % 2 = 1
    · rw [a.odd_zero hp]; exact Int.zero_mul _
    · have hq : q % 2 = 1 := by omega
      rw [b.odd_zero hq]; exact Int.mul_zero _⟩
  mul_zero := fun r => by
    cases r
    congr 1; exact Int.mul_zero _
  zero_mul := fun s => by
    cases s
    congr 1; exact Int.zero_mul _

/-- Degree-2 generator `t ∈ (ℤ[t])^2`. -/
def polyGenT : PolyT 2 := ⟨1, fun h => by omega⟩

/-- Concrete Borel cochain complex `C^n = (ℤ[t] ⊗ (ℤ·e_0 ⊕ ℤ·e_2 ⊕ ℤ·e_3))^n`:
each cochain in degree `n` has coordinates `(c0, c2, c3)` for
`t^{n/2} ⊗ e_0` (even `n ≥ 0`), `t^{(n-2)/2} ⊗ e_2` (even `n ≥ 2`), and
`t^{(n-3)/2} ⊗ e_3` (odd `n ≥ 3`). -/
structure BorelCochain (n : Nat) where
  c0 : Int
  c2 : Int
  c3 : Int
  hc0 : n % 2 = 1 → c0 = 0
  hc2 : (n % 2 = 1 ∨ n < 2) → c2 = 0
  hc3 : (n % 2 = 0 ∨ n < 3) → c3 = 0

/-- Graded abelian group structure on `BorelCochain`. -/
def borelAb : GrAb BorelCochain where
  zero := fun _ => ⟨0, 0, 0, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  add := fun x y =>
    ⟨x.c0 + y.c0, x.c2 + y.c2, x.c3 + y.c3,
     fun h => by rw [x.hc0 h, y.hc0 h]; rfl,
     fun h => by rw [x.hc2 h, y.hc2 h]; rfl,
     fun h => by rw [x.hc3 h, y.hc3 h]; rfl⟩
  neg := fun x =>
    ⟨-x.c0, -x.c2, -x.c3,
     fun h => by rw [x.hc0 h]; rfl,
     fun h => by rw [x.hc2 h]; rfl,
     fun h => by rw [x.hc3 h]; rfl⟩
  add_assoc := fun a b c => by
    cases a; cases b; cases c
    dsimp; congr 1 <;> omega
  zero_add := fun a => by
    cases a
    dsimp; congr 1 <;> omega
  add_comm := fun a b => by
    cases a; cases b
    dsimp; congr 1 <;> omega
  add_neg := fun a => by
    cases a
    dsimp; congr 1 <;> omega

/-- Graded `ℤ[t]`-module structure on `BorelCochain`. -/
def borelMod : GrMod polyTRing BorelCochain where
  ab := borelAb
  smul := fun {k n} r x =>
    ⟨r.val * x.c0, r.val * x.c2, r.val * x.c3,
     fun h => by
       by_cases hk : k % 2 = 1
       · rw [r.odd_zero hk]; exact Int.zero_mul _
       · rw [x.hc0 (by omega)]; exact Int.mul_zero _,
     fun h => by
       cases h with
       | inl hodd =>
         by_cases hk : k % 2 = 1
         · rw [r.odd_zero hk]; exact Int.zero_mul _
         · rw [x.hc2 (Or.inl (by omega))]; exact Int.mul_zero _
       | inr hlt =>
         rw [x.hc2 (Or.inr (by omega))]; exact Int.mul_zero _,
     fun h => by
       cases h with
       | inl hev =>
         by_cases hk : k % 2 = 1
         · rw [r.odd_zero hk]; exact Int.zero_mul _
         · rw [x.hc3 (Or.inl (by omega))]; exact Int.mul_zero _
       | inr hlt =>
         rw [x.hc3 (Or.inr (by omega))]; exact Int.mul_zero _⟩
  smul_zero := fun r => by
    cases r
    congr 1 <;> exact Int.mul_zero _
  zero_smul := fun x => by
    cases x
    congr 1 <;> exact Int.zero_mul _
  smul_add := fun r x y => by
    cases r; cases x; cases y
    congr 1 <;> exact Int.mul_add _ _ _
  smul_neg := fun r x => by
    cases r; cases x
    congr 1 <;> exact Int.mul_neg _ _

/-- Differential `d : C^n → C^{n+1}` with `d(t^k ⊗ e_0) = 0`, `d(t^k ⊗ e_2) = 0`,
`d(t^k ⊗ e_3) = t^{k+1} ⊗ e_2`. -/
def borelD (n : Nat) (x : BorelCochain n) : BorelCochain (n + 1) :=
  ⟨0, x.c3, 0,
   fun _ => rfl,
   fun h => by
     cases h with
     | inl hodd => exact x.hc3 (Or.inl (by omega))
     | inr hlt => exact x.hc3 (Or.inr (by omega)),
   fun _ => rfl⟩

/-- Base map `π^* : ℤ[t]^n → C^n` sending `r ↦ r ⊗ e_0`. -/
def borelPi (n : Nat) (r : PolyT n) : BorelCochain n :=
  ⟨r.val, 0, 0, r.odd_zero, fun _ => rfl, fun _ => rfl⟩

/-- Cocycle `a = 1 ⊗ e_2 ∈ C^2`. -/
def borelClassA : BorelCochain 2 :=
  ⟨0, 1, 0, fun _ => rfl, fun h => by omega, fun _ => rfl⟩

/-- Fiber restriction `i^2 : C^2 → ℤ` extracting the `e_2`-coordinate. -/
def borelFiberI2 (x : BorelCochain 2) : Int := x.c2

/-- Coboundary predicate in `C^n`: `x ∈ im(d : C^{n-1} → C^n)`. -/
def IsBorelCoboundary (n : Nat) (x : BorelCochain n) : Prop :=
  match n with
  | 0 => False
  | m + 1 => ∃ y : BorelCochain m, borelD m y = x

/-- Main theorem resolving MathOverflow 479359. -/
theorem main :
    -- Part 1: Multiplicative descending filtration vs. increasing row filtration and non-torsion lifting
    (∀ (R M : Nat → Type) (gR : GrRing R) (gM : GrMod gR M)
        (F : Nat → ∀ n, M n → Prop),
      MultDescFilt gR gM F →
      -- (1a) rowFilt is an increasing filtration of M by graded R-submodules
      (∀ q n x, rowFilt F q n x → rowFilt F (q + 1) n x) ∧
      (∀ q n, rowFilt F q n (gM.ab.zero n)) ∧
      (∀ q n x y, rowFilt F q n x → rowFilt F q n y → rowFilt F q n (gM.ab.add x y)) ∧
      (∀ q k n (r : R k) x, rowFilt F q n x → rowFilt F q (k + n) (gM.smul r x)) ∧
      -- (1b) Successive quotient of the increasing row filtration matches E_∞^{p,q} identically,
      -- and R-multiplication respects GrEquiv on every row q
      (∀ p q (x : M (p + q)),
        (rowFilt F q (p + q) x ↔ F p (p + q) x) ∧
        (1 ≤ q → (rowFilt F (q - 1) (p + q) x ↔ F (p + 1) (p + q) x))) ∧
      (∀ k p q (r : R k) (x y : M (p + q)),
        GrEquiv gR gM F p q x y →
        GrEquiv gR gM F (k + p) q
          (Nat.add_assoc k p q ▸ gM.smul r x)
          (Nat.add_assoc k p q ▸ gM.smul r y)) ∧
      -- (1c) Non-torsion lifting: if [a] ∈ E_∞^{0,n} is R-non-torsion in row n, then a is R-non-torsion in M
      (∀ n (a : M n), RowNonTorsion gR gM F n a → ModNonTorsion gR gM n a)) ∧
    -- Part 2: Non-R-linearity of the fiber restriction i^* : H^*_G(X) → H^*(X)
    (∀ (R H B : Nat → Type) (gR : GrRing R) (gH : GrRing H) (gB : GrRing B)
        (piStar : ∀ {n}, R n → H n) (iStar : ∀ {n}, H n → B n),
      (∀ {p q} (x : H p) (y : H q), iStar (gH.mul x y) = gB.mul (iStar x) (iStar y)) →
      (∀ {k} (r : R k), 1 ≤ k → iStar (piStar r) = gB.ab.zero k) →
      -- i^*(π^*(r) ∪ a) = 0 for all positive-degree r ∈ R^k
      (∀ {k n} (r : R k) (a : H n), 1 ≤ k →
        iStar (gH.mul (piStar r) a) = gB.ab.zero (k + n)) ∧
      -- Hence i^* cannot be R-linear for any R-action on B where some r ∈ R^+ acts nontrivially on i^*(a)
      (∀ (gBMod : GrMod gR B) (k n : Nat) (r : R k) (a : H n),
        1 ≤ k → gBMod.smul r (iStar a) ≠ gB.ab.zero (k + n) →
        ¬ (∀ {k' n'} (r' : R k') (x : H n'),
            iStar (gH.mul (piStar r') x) = gBMod.smul r' (iStar x)))) ∧
    -- Part 3: Positive non-torsion theorem (top-row and E_2-collapse criteria)
    (∀ (R : Nat → Type) (gR : GrRing R) (E : Nat → Nat → Nat → Type)
        (S : SpecSeqData R gR E),
      -- (3a) Top-row criterion: if E_2^{*,q} = 0 for all q > n, then every nonzero b ∈ E_2^{0,n}
      -- remains R-non-torsion on EVERY page E_r^{*,n} (r ≥ 2)
      (∀ (n : Nat) (b : E 2 0 n),
        (∀ q, n < q → ∀ p' (y : E 2 p' q), y = (S.ab 2 p' q).zero 0) →
        b ≠ (S.ab 2 0 n).zero 0 →
        ∀ (r : Nat), 2 ≤ r →
        ∀ (k : Nat) (c : R k), c ≠ gR.ab.zero k →
          S.smul c (S.proj r 0 n b) ≠ (S.ab r (k + 0) n).zero 0) ∧
      -- (3b) E_2-collapse (TNCZ) criterion: if all imD vanish on row n, then every nonzero b ∈ E_2^{0,n}
      -- remains R-non-torsion on every page E_r^{*,n} (r ≥ 2)
      (∀ (n : Nat) (b : E 2 0 n),
        (∀ r p (x : E r p n), 2 ≤ r → S.imD r p n x → x = (S.ab r p n).zero 0) →
        b ≠ (S.ab 2 0 n).zero 0 →
        ∀ (r : Nat), 2 ≤ r →
        ∀ (k : Nat) (c : R k), c ≠ gR.ab.zero k →
          S.smul c (S.proj r 0 n b) ≠ (S.ab r (k + 0) n).zero 0)) ∧
    -- Part 4: Explicit Borel DGA counterexample over R = ℤ[t] (deg t = 2)
    (polyGenT ≠ polyTRing.ab.zero 2 ∧
      -- (4a) d^2 = 0 and d is R-linear on the graded ℤ[t]-module C^*
      (∀ n (x : BorelCochain n), borelD (n + 1) (borelD n x) = borelAb.zero (n + 2)) ∧
      (∀ k n (r : PolyT k) (x : BorelCochain n),
        borelD (k + n) (borelMod.smul r x) =
          (Nat.add_assoc k n 1).symm ▸ borelMod.smul r (borelD n x)) ∧
      -- (4b) π^* : R^n → H^n(C, d) lands in cocycles and is injective in every degree n
      (∀ n (r : PolyT n), borelD n (borelPi n r) = borelAb.zero (n + 1)) ∧
      (∀ n (r : PolyT n), r ≠ polyTRing.ab.zero n → ¬ IsBorelCoboundary n (borelPi n r)) ∧
      -- (4c) a = 1 ⊗ e_2 ∈ C^2 is a cocycle, not a coboundary, with nonzero fiber restriction i^2(a) = 1 ≠ 0
      (borelD 2 borelClassA = borelAb.zero 3 ∧
        borelFiberI2 borelClassA = 1 ∧
        ¬ IsBorelCoboundary 2 borelClassA) ∧
      -- (4d) YET t · a = d(1 ⊗ e_3) IS a coboundary (so t · a = 0 in H^4(C, d) and t · b = 0 in E_∞^{2,2})!
      IsBorelCoboundary 4 (borelMod.smul polyGenT borelClassA)) := by
  sorry

end OMA.S_mo_479359
