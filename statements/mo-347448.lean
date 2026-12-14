import Mathlib.Tactic.Ring

namespace OMA.S_mo_347448

/-!
# Nilpotent vs unstable elements in U(sl_2) (mo-347448)

Let sl_2 have standard basis {e, h, f} with [h, e] = 2e, [h, f] = -2f, [e, f] = h,
and let U = U(sl_2) be its universal enveloping algebra with standard filtration
U_0 ⊂ U_1 ⊂ U_2 ⊂ ... and PBW basis {e^i h^m f^j} for the ordering e < h < f.

An element Φ ∈ U is:
- nilpotent if π_n(Φ) is a nilpotent endomorphism on every irreducible
  finite-dimensional representation V_n (dim = n + 1) of sl_2;
- unstable if its PSL_2 = Aut(sl_2) orbit (implemented via the adjoint action
  of SL_2) meets span{e^i h^m f^j : j > i}.

Over any field K of characteristic zero:
1. Unstable implies nilpotent globally in U(sl_2).
2. In U_2, nilpotent and unstable are equivalent.
3. In U_3, the element e - 2fh + 2f - 4f^3 is nilpotent but not unstable.
-/

def finSum {K : Type*} [CommRing K] : {d : Nat} → (Fin d → K) → K
  | 0, _ => 0
  | _ + 1, f => finSum (fun i => f i.castSucc) + f (Fin.last _)

abbrev Mat (d : Nat) (K : Type*) := Fin d → Fin d → K

def matZero {d : Nat} {K : Type*} [CommRing K] : Mat d K :=
  fun _ _ => 0

def matOne {d : Nat} {K : Type*} [CommRing K] : Mat d K :=
  fun i j => if i = j then 1 else 0

def matAdd {d : Nat} {K : Type*} [CommRing K] (A B : Mat d K) : Mat d K :=
  fun i j => A i j + B i j

def matNeg {d : Nat} {K : Type*} [CommRing K] (A : Mat d K) : Mat d K :=
  fun i j => - A i j

def matSmul {d : Nat} {K : Type*} [CommRing K] (c : K) (A : Mat d K) : Mat d K :=
  fun i j => c * A i j

def matMul {d : Nat} {K : Type*} [CommRing K] (A B : Mat d K) : Mat d K :=
  fun i j => finSum (fun k => A i k * B k j)

def matPow {d : Nat} {K : Type*} [CommRing K] (A : Mat d K) : Nat → Mat d K
  | 0 => matOne
  | k + 1 => matMul (matPow A k) A

structure SL2 (K : Type*) [CommRing K] where
  a : K
  b : K
  c : K
  d : K
  det_eq : a * d - b * c = 1

inductive UExpr (K : Type*) where
  | const : K → UExpr K
  | genE : UExpr K
  | genH : UExpr K
  | genF : UExpr K
  | add : UExpr K → UExpr K → UExpr K
  | neg : UExpr K → UExpr K
  | mul : UExpr K → UExpr K → UExpr K

def repE (n : Nat) (K : Type*) [CommRing K] : Mat (n + 1) K :=
  fun i j => if i.val + 1 = j.val then ((j.val * (n + 1 - j.val) : Nat) : K) else 0

def repH (n : Nat) (K : Type*) [CommRing K] : Mat (n + 1) K :=
  fun i j => if i = j then ((n : K) - 2 * (i.val : K)) else 0

def repF (n : Nat) (K : Type*) [CommRing K] : Mat (n + 1) K :=
  fun i j => if i.val = j.val + 1 then 1 else 0

def evalRep {K : Type*} [CommRing K] (n : Nat) : UExpr K → Mat (n + 1) K
  | .const c => matSmul c matOne
  | .genE => repE n K
  | .genH => repH n K
  | .genF => repF n K
  | .add x y => matAdd (evalRep n x) (evalRep n y)
  | .neg x => matNeg (evalRep n x)
  | .mul x y => matMul (evalRep n x) (evalRep n y)

def IsNilpotent {K : Type*} [CommRing K] (x : UExpr K) : Prop :=
  ∀ n : Nat, ∃ k : Nat, matPow (evalRep n x) k = matZero

def sl2Act {K : Type*} [CommRing K] (g : SL2 K) : UExpr K → UExpr K
  | .const c => .const c
  | .genE =>
      .add (.add (.mul (.const (g.a * g.a)) .genE)
        (.mul (.const (-(g.a * g.c))) .genH))
        (.mul (.const (-(g.c * g.c))) .genF)
  | .genH =>
      .add (.add (.mul (.const (-(2 * g.a * g.b))) .genE)
        (.mul (.const (g.a * g.d + g.b * g.c)) .genH))
        (.mul (.const (2 * g.c * g.d)) .genF)
  | .genF =>
      .add (.add (.mul (.const (-(g.b * g.b))) .genE)
        (.mul (.const (g.b * g.d)) .genH))
        (.mul (.const (g.d * g.d)) .genF)
  | .add x y => .add (sl2Act g x) (sl2Act g y)
  | .neg x => .neg (sl2Act g x)
  | .mul x y => .mul (sl2Act g x) (sl2Act g y)

def mulPBWByE {K : Type*} [CommRing K] (l : List (K × Nat × Nat × Nat)) :
    List (K × Nat × Nat × Nat) :=
  l.map (fun (c, i, m, j) => (c, i + 1, m, j))

def mulPBWByH {K : Type*} [CommRing K] (l : List (K × Nat × Nat × Nat)) :
    List (K × Nat × Nat × Nat) :=
  l.flatMap (fun (c, i, m, j) => [(c, i, m + 1, j), (2 * (i : K) * c, i, m, j)])

def mulPBWFh {K : Type*} [CommRing K] (c : K) (i : Nat) :
    Nat → Nat → List (K × Nat × Nat × Nat)
  | 0, j => [(c, i, 0, j + 1)]
  | m + 1, j =>
      (mulPBWFh c i m j).flatMap (fun (c', i', m', j') =>
        [(c', i', m' + 1, j'), (2 * c', i', m', j')])

def mulPBWByF {K : Type*} [CommRing K] (l : List (K × Nat × Nat × Nat)) :
    List (K × Nat × Nat × Nat) :=
  l.flatMap (fun (c, i, m, j) =>
    match i with
    | 0 => mulPBWFh c 0 m j
    | i' + 1 =>
        mulPBWFh c (i' + 1) m j ++
        [(-((i' + 1 : Nat) : K) * c, i', m + 1, j),
         (-(((i' + 1) * i' : Nat) : K) * c, i', m, j)])

def iterPBW {K : Type*} (step : List (K × Nat × Nat × Nat) → List (K × Nat × Nat × Nat)) :
    Nat → List (K × Nat × Nat × Nat) → List (K × Nat × Nat × Nat)
  | 0, l => l
  | k + 1, l => step (iterPBW step k l)

def scalePBW {K : Type*} [CommRing K] (s : K) (l : List (K × Nat × Nat × Nat)) :
    List (K × Nat × Nat × Nat) :=
  l.map (fun (c, i, m, j) => (s * c, i, m, j))

def mulPBW {K : Type*} [CommRing K] (u v : List (K × Nat × Nat × Nat)) :
    List (K × Nat × Nat × Nat) :=
  u.flatMap (fun (c, i, m, j) =>
    scalePBW c (iterPBW mulPBWByE i (iterPBW mulPBWByH m (iterPBW mulPBWByF j v))))

def toPBW {K : Type*} [CommRing K] : UExpr K → List (K × Nat × Nat × Nat)
  | .const c => [(c, 0, 0, 0)]
  | .genE => [(1, 1, 0, 0)]
  | .genH => [(1, 0, 1, 0)]
  | .genF => [(1, 0, 0, 1)]
  | .add x y => toPBW x ++ toPBW y
  | .neg x => scalePBW (-1) (toPBW x)
  | .mul x y => mulPBW (toPBW x) (toPBW y)

def coeffOfPBW {K : Type*} [CommRing K] (l : List (K × Nat × Nat × Nat)) (i m j : Nat) : K :=
  l.foldr (fun (c, i', m', j') acc =>
    if i' = i ∧ m' = m ∧ j' = j then c + acc else acc) 0

def pbwCoeff {K : Type*} [CommRing K] (x : UExpr K) (i m j : Nat) : K :=
  coeffOfPBW (toPBW x) i m j

def InNegWeightSubspace {K : Type*} [CommRing K] (x : UExpr K) : Prop :=
  ∀ i m j : Nat, ¬ (j > i) → pbwCoeff x i m j = 0

def IsUnstable {K : Type*} [CommRing K] (x : UExpr K) : Prop :=
  ∃ g : SL2 K, InNegWeightSubspace (sl2Act g x)

def InFiltration {K : Type*} [CommRing K] (d : Nat) (x : UExpr K) : Prop :=
  ∀ i m j : Nat, i + m + j > d → pbwCoeff x i m j = 0

def u3Counterexample {K : Type*} [CommRing K] : UExpr K :=
  .add (.add (.add .genE (.mul (.const (-2)) (.mul .genF .genH)))
    (.mul (.const 2) .genF))
    (.mul (.const (-4)) (.mul .genF (.mul .genF .genF)))

theorem main :
    ∀ (K : Type) [Field K] [CharZero K],
      (∀ x : UExpr K, IsUnstable x → IsNilpotent x) ∧
      (∀ x : UExpr K, InFiltration 2 x → (IsNilpotent x ↔ IsUnstable x)) ∧
      (InFiltration 3 (u3Counterexample (K := K)) ∧
       IsNilpotent (u3Counterexample (K := K)) ∧
       ¬ IsUnstable (u3Counterexample (K := K))) := by
  sorry

end OMA.S_mo_347448
