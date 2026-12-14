import Mathlib.Data.Int.Basic

/-!
# Segre Classes of Reducible Projective Varieties (mo-250782)

This file formalizes the intersection-theoretic answer to MathOverflow 250782:
given a reducible projective variety `X = ⋃_i X_i ⊂ P^n` with smooth irreducible
components `X_i`, can the Segre class `s(X, P^n)` in the Chow ring
`A_*(P^n) ≅ Z[H]/(H^{n+1})` be determined from the Segre classes `s(X_i, P^n)`
of its components, and what additional data suffices to compute `s(X, P^n)`?

We formalize:
1. The Chow ring `A_*(P^n) ≅ Z[H]/(H^{n+1})`, exact unit inversion, and
   Aluffi's line-bundle twist operator `α ⊗ O(d)`.
2. Fulton's Segre classes `s(X, P^n)` and Fulton Chern classes `c_F(X)` for
   hypersurfaces and complete intersections, together with Aluffi's residual
   formula `s(D ∪ R, P^n) = s(D, P^n) + (1 + d H)^{-1} (s(R, P^n) ⊗ O(d))`.
3. The blow-up Chow ring `A_*(Bl_p P^n) ≅ Z[H, E]/(H^{n+1}, H E, E^{n+1})`,
   proper pushforward `π_*`, and Aluffi's blow-up residual Segre formula.
4. Negative answers (two skew vs. intersecting lines in `P^3`; Leobeth's two
   lines in `P^2` and general hypersurface failure of naive inclusion-exclusion;
   Aluffi's three coplanar vs. non-coplanar concurrent lines in `P^3`) and
   positive structural formulas (Aluffi's residual-divisor formula, Aluffi-Faber
   splayed intersection multiplicativity, birational invariance of point Segre
   classes, and the CSM / Milnor-class correction).
-/

namespace OMA.S_mo_250782

-- ============================================================================
-- Section 1: Projective Chow Ring A_*(P^n) ≅ Z[H]/(H^{n+1})
-- ============================================================================

/-- An element of `A_*(P^n) ≅ Z[H]/(H^{n+1})`, where `α ⟨k, _⟩` is the
coefficient of `H^k` (codimension `k`, dimension `n - k`). -/
def ChowClass (n : Nat) : Type := Fin (n + 1) → Int

/-- Exact finite sum over `Fin m` via `List.finRange`. -/
def finSumInt {m : Nat} (f : Fin m → Int) : Int :=
  (List.finRange m).foldl (fun acc i => acc + f i) 0

def chowZero (n : Nat) : ChowClass n := fun _ => 0

def chowOne (n : Nat) : ChowClass n := fun i => if i.1 = 0 then 1 else 0

def chowH (n : Nat) : ChowClass n := fun i => if i.1 = 1 then 1 else 0

def chowAdd {n : Nat} (α β : ChowClass n) : ChowClass n := fun i => α i + β i

def chowSub {n : Nat} (α β : ChowClass n) : ChowClass n := fun i => α i - β i

def chowSmul {n : Nat} (c : Int) (α : ChowClass n) : ChowClass n := fun i => c * α i

/-- Truncated Cauchy product in `Z[H]/(H^{n+1})`. -/
def chowMul {n : Nat} (α β : ChowClass n) : ChowClass n := fun k =>
  finSumInt (m := k.1 + 1) (fun j =>
    α ⟨j.1, Nat.lt_of_lt_of_le j.2 k.2⟩ *
    β ⟨k.1 - j.1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 j.1) k.2⟩)

def chowPow {n : Nat} (α : ChowClass n) : Nat → ChowClass n
  | 0 => chowOne n
  | k + 1 => chowMul α (chowPow α k)

/-- Exact inverse of a unipotent unit `1 + r` (with `r_0 = 0`) in
`Z[H]/(H^{n+1})`, computed via the finite geometric series `∑_{j=0}^n (-r)^j`. -/
def chowUnitInv {n : Nat} (α : ChowClass n) : ChowClass n :=
  let negR : ChowClass n := chowSub (chowOne n) α
  fun k => finSumInt (m := n + 1) (fun j => chowPow negR j.1 k)

/-- Exact inverse of `1 + d H` in `A_*(P^n)`. -/
def chowLinearInv (n : Nat) (d : Int) : ChowClass n :=
  chowUnitInv (chowAdd (chowOne n) (chowSmul d (chowH n)))

/-- Total Chern class of the tangent bundle `c(T P^n) = (1 + H)^{n+1}`. -/
def chowTangent (n : Nat) : ChowClass n :=
  chowPow (chowAdd (chowOne n) (chowH n)) (n + 1)

-- ============================================================================
-- Section 2: Aluffi's Line-Bundle Twist Operator
-- ============================================================================

/-- Aluffi's twist operator `α ⊗ O(d)` on `A_*(P^n)`, sending `H^k` to
`(H / (1 + d H))^k`. -/
def chowTwist (n : Nat) (d : Int) (α : ChowClass n) : ChowClass n :=
  let u : ChowClass n := chowMul (chowH n) (chowLinearInv n d)
  fun k => finSumInt (m := n + 1) (fun j => α j * chowPow u j.1 k)

-- ============================================================================
-- Section 3: Segre Classes, Fulton Classes, and Aluffi's Residual Formula
-- ============================================================================

/-- Segre class `s(D, P^n) = d H / (1 + d H)` of a degree-`d` hypersurface `D ⊂ P^n`. -/
def segreHypersurface (n : Nat) (d : Int) : ChowClass n :=
  chowMul (chowSmul d (chowH n)) (chowLinearInv n d)

/-- Segre class `s(X, P^n) = ∏_i (d_i H / (1 + d_i H))` of a regular complete
intersection `X ⊂ P^n` of multidegree `ds`. -/
def segreCompleteInt (n : Nat) : List Int → ChowClass n
  | [] => chowOne n
  | d :: ds => chowMul (segreHypersurface n d) (segreCompleteInt n ds)

/-- Fulton's canonical Chern class `c_F(X) = c(T P^n) ∩ s(X, P^n)`. -/
def fultonClass {n : Nat} (s : ChowClass n) : ChowClass n :=
  chowMul (chowTangent n) s

/-- Degree of the 0-dimensional Fulton class `∫_{P^n} c_F(X)` (virtual Euler
characteristic). -/
def virtualEuler {n : Nat} (s : ChowClass n) : Int :=
  fultonClass s ⟨n, Nat.lt_succ_self n⟩

/-- Naive inclusion-exclusion combination `s1 + s2 - s12`. -/
def naiveIE {n : Nat} (s1 s2 s12 : ChowClass n) : ChowClass n :=
  chowSub (chowAdd s1 s2) s12

/-- Aluffi's exact residual-divisor formula:
`s(D ∪ R, P^n) = s(D, P^n) + (1 + d H)^{-1} (s(R, P^n) ⊗ O(d))`. -/
def aluffiResidual (n : Nat) (d : Int) (sR : ChowClass n) : ChowClass n :=
  chowAdd (segreHypersurface n d) (chowMul (chowLinearInv n d) (chowTwist n d sR))

-- ============================================================================
-- Section 4: Blow-Up Chow Ring A_*(Bl_p P^n) and Pushforward
-- ============================================================================

/-- An element of `A_*(Bl_p P^n) ≅ Z[H, E] / (H^{n+1}, H E, E^{n+1})`.
`hPart ⟨k, _⟩` is the coefficient of `H^k` (`0 ≤ k ≤ n`), and
`ePart ⟨j, _⟩` is the coefficient of `E^{j+1}` (`0 ≤ j < n`). -/
structure BlChowClass (n : Nat) where
  hPart : ChowClass n
  ePart : Fin n → Int

def blZero (n : Nat) : BlChowClass n :=
  { hPart := chowZero n, ePart := fun _ => 0 }

def blOne (n : Nat) : BlChowClass n :=
  { hPart := chowOne n, ePart := fun _ => 0 }

def blE (n : Nat) : BlChowClass n :=
  { hPart := chowZero n, ePart := fun j => if j.1 = 0 then 1 else 0 }

def blAdd {n : Nat} (α β : BlChowClass n) : BlChowClass n :=
  { hPart := chowAdd α.hPart β.hPart
    ePart := fun j => α.ePart j + β.ePart j }

def blSub {n : Nat} (α β : BlChowClass n) : BlChowClass n :=
  { hPart := chowSub α.hPart β.hPart
    ePart := fun j => α.ePart j - β.ePart j }

def blSmul {n : Nat} (c : Int) (α : BlChowClass n) : BlChowClass n :=
  { hPart := chowSmul c α.hPart
    ePart := fun j => c * α.ePart j }

/-- Multiplication in `A_*(Bl_p P^n)` using `H E = 0`, `H^{n+1} = 0`, `E^{n+1} = 0`. -/
def blMul {n : Nat} (α β : BlChowClass n) : BlChowClass n :=
  { hPart := chowMul α.hPart β.hPart
    ePart := fun j =>
      α.hPart ⟨0, Nat.zero_lt_succ n⟩ * β.ePart j +
      α.ePart j * β.hPart ⟨0, Nat.zero_lt_succ n⟩ +
      finSumInt (m := j.1) (fun i =>
        α.ePart ⟨i.1, Nat.lt_trans i.2 j.2⟩ *
        β.ePart ⟨j.1 - 1 - i.1, Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)) j.2⟩) }

def blPow {n : Nat} (α : BlChowClass n) : Nat → BlChowClass n
  | 0 => blOne n
  | k + 1 => blMul α (blPow α k)

/-- Exact inverse of a unipotent unit `1 + r` in `A_*(Bl_p P^n)`. -/
def blUnitInv {n : Nat} (α : BlChowClass n) : BlChowClass n :=
  let negR : BlChowClass n := blSub (blOne n) α
  { hPart := fun k => finSumInt (m := n + 1) (fun j => (blPow negR j.1).hPart k)
    ePart := fun k => finSumInt (m := n + 1) (fun j => (blPow negR j.1).ePart k) }

/-- Exact inverse of `1 + m E` in `A_*(Bl_p P^n)`. -/
def blLinearEInv (n : Nat) (m : Int) : BlChowClass n :=
  blUnitInv (blAdd (blOne n) (blSmul m (blE n)))

/-- Twist operator `α ⊗ O(m E)` on `A_*(Bl_p P^n)`, dividing each codimension-`k`
component by `(1 + m E)^k`. -/
def blTwistE (n : Nat) (m : Int) (α : BlChowClass n) : BlChowClass n :=
  let invE : BlChowClass n := blLinearEInv n m
  let hTerm (k : Fin (n + 1)) : BlChowClass n :=
    blSmul (α.hPart k) (blMul { hPart := fun i => if i.1 = k.1 then 1 else 0, ePart := fun _ => 0 } (blPow invE k.1))
  let eTerm (j : Fin n) : BlChowClass n :=
    blSmul (α.ePart j) (blMul { hPart := chowZero n, ePart := fun i => if i.1 = j.1 then 1 else 0 } (blPow invE (j.1 + 1)))
  { hPart := fun i =>
      finSumInt (m := n + 1) (fun k => (hTerm k).hPart i) +
      finSumInt (m := n) (fun j => (eTerm j).hPart i)
    ePart := fun i =>
      finSumInt (m := n + 1) (fun k => (hTerm k).ePart i) +
      finSumInt (m := n) (fun j => (eTerm j).ePart i) }

/-- Proper pushforward `π_* : A_*(Bl_p P^n) → A_*(P^n)` with `π_*(H^k) = H^k`,
`π_*(E^k) = 0` for `1 ≤ k < n`, and `π_*(E^n) = (-1)^{n-1} H^n`. -/
def blPushforward {n : Nat} : BlChowClass n → ChowClass n :=
  match n with
  | 0 => fun α k => α.hPart k
  | m + 1 => fun α k =>
    if k.1 = m + 1 then
      α.hPart k + ((-1 : Int) ^ m) * α.ePart ⟨m, Nat.lt_succ_self m⟩
    else
      α.hPart k

/-- Blow-up residual Segre class in `A_*(P^n)` for a subscheme `X ⊂ P^n` whose
pullback to `Bl_p P^n` decomposes as `π^{-1}(X) = m E ∪ R`. -/
def blResidualSegre (n : Nat) (m : Int) (sR : BlChowClass n) : ChowClass n :=
  let sE : BlChowClass n := blMul (blSmul m (blE n)) (blLinearEInv n m)
  let rem : BlChowClass n := blMul (blLinearEInv n m) (blTwistE n m sR)
  blPushforward (blAdd sE rem)

/-- Segre class of the strict transform `L̃ ⊂ Bl_p P^n` of a line through `p`
(for `n ≥ 2`): `[L̃] = H^{n-1} + (-1)^{n-1} E^{n-1}` with trivial normal bundle. -/
def strictLineSegre (n : Nat) : BlChowClass n :=
  { hPart := fun i => if i.1 + 1 = n then 1 else 0
    ePart := fun j => if j.1 + 2 = n then (-1 : Int) ^ (n - 1) else 0 }

-- ============================================================================
-- Section 5: Main Theorem (mo-250782)
-- ============================================================================

theorem main :
    -- (1) Chow ring commutative ring laws, linear inversion, and Aluffi twist functoriality
    (∀ (n : Nat) (α β γ : ChowClass n) (d d1 d2 : Int),
      chowMul α β = chowMul β α ∧
      chowMul (chowMul α β) γ = chowMul α (chowMul β γ) ∧
      chowMul (chowOne n) α = α ∧
      chowMul (chowAdd (chowOne n) (chowSmul d (chowH n))) (chowLinearInv n d) = chowOne n ∧
      chowTwist n 0 α = α ∧
      chowTwist n d2 (chowTwist n d1 α) = chowTwist n (d1 + d2) α ∧
      chowTwist n d (chowMul α β) = chowMul (chowTwist n d α) (chowTwist n d β)) ∧
    -- (2) Negative answer (Part A): component Segre classes s(X_i, P^n) do NOT determine s(X, P^n)
    -- Two skew lines vs. two coplanar intersecting lines in P^3
    (let sL := segreCompleteInt 3 [1, 1]
     let sSkew := chowAdd sL sL
     let sInt := segreCompleteInt 3 [1, 2]
     sSkew ≠ sInt ∧
     ¬ ∃ F : ChowClass 3 → ChowClass 3 → ChowClass 3, F sL sL = sSkew ∧ F sL sL = sInt) ∧
    -- (3) Negative answer (Part B): naive inclusion-exclusion fails
    -- (3a) Leobeth's example of two intersecting lines in P^2 (plus blow-up agreement)
    (let sL1 := segreHypersurface 2 1
     let sPt := segreCompleteInt 2 [1, 1]
     let sUnion := segreHypersurface 2 2
     sUnion ≠ naiveIE sL1 sL1 sPt ∧
     sUnion ⟨2, by decide⟩ = -4 ∧
     naiveIE sL1 sL1 sPt ⟨2, by decide⟩ = -3 ∧
     blResidualSegre 2 2 (blSmul 2 (strictLineSegre 2)) = sUnion) ∧
    -- (3b) Universal hypersurface failure in every dimension n ≥ 2
    (∀ (n : Nat) (hn : 2 ≤ n) (d1 d2 : Int),
      d1 ≠ 0 → d2 ≠ 0 →
      segreHypersurface n (d1 + d2) ⟨2, Nat.lt_succ_of_le hn⟩ -
      naiveIE (segreHypersurface n d1) (segreHypersurface n d2) (segreCompleteInt n [d1, d2])
        ⟨2, Nat.lt_succ_of_le hn⟩ = -(d1 * d2) ∧
      segreHypersurface n (d1 + d2) ≠
      naiveIE (segreHypersurface n d1) (segreHypersurface n d2) (segreCompleteInt n [d1, d2])) ∧
    -- (4) Negative answer (Part C): even all component AND intersection Segre classes fail
    -- Aluffi's three coplanar vs. non-coplanar concurrent lines in P^3
    (let sCoplanar := segreCompleteInt 3 [1, 3]
     let sNonCoplanar := blResidualSegre 3 2 (blSmul 3 (strictLineSegre 3))
     sCoplanar ≠ sNonCoplanar ∧
     sCoplanar ⟨2, by decide⟩ = 3 ∧ sCoplanar ⟨3, by decide⟩ = -12 ∧
     sNonCoplanar ⟨2, by decide⟩ = 3 ∧ sNonCoplanar ⟨3, by decide⟩ = -10 ∧
     virtualEuler sCoplanar = 0 ∧ virtualEuler sNonCoplanar = 2) ∧
    -- (5) Positive answer (Part A): Aluffi's exact residual-divisor formula for hypersurface unions
    (∀ (n : Nat) (d1 d2 : Int),
      segreHypersurface n (d1 + d2) = aluffiResidual n d1 (segreHypersurface n d2)) ∧
    -- (6) Positive answer (Part B): Aluffi-Faber splayed intersection multiplicativity
    (∀ (n : Nat) (ds1 ds2 : List Int),
      segreCompleteInt n (ds1 ++ ds2) = chowMul (segreCompleteInt n ds1) (segreCompleteInt n ds2) ∧
      chowMul (fultonClass (segreCompleteInt n ds1)) (fultonClass (segreCompleteInt n ds2)) =
        chowMul (chowTangent n) (fultonClass (segreCompleteInt n (ds1 ++ ds2)))) ∧
    -- (7) Positive answer (Part C): birational invariance of the point Segre class on Bl_p P^n
    (∀ (n : Nat), 1 ≤ n →
      blResidualSegre n 1 (blZero n) = segreCompleteInt n (List.replicate n 1)) ∧
    -- (8) Positive answer (Part D): CSM inclusion-exclusion vs. Fulton class & Milnor class
    (let sL2 := segreHypersurface 2 1
     let sPt2 := segreCompleteInt 2 [1, 1]
     let csm2 := naiveIE (fultonClass sL2) (fultonClass sL2) (fultonClass sPt2)
     let cF2 := fultonClass (segreHypersurface 2 2)
     csm2 ⟨2, by decide⟩ = 3 ∧
     cF2 ⟨2, by decide⟩ = 2 ∧
     chowSub csm2 cF2 = sPt2) := by
  sorry

end OMA.S_mo_250782
