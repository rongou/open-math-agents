import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Rat.Cast.Order

/-!
# Semistable Filtered Vector Spaces and Tannakian / Abelian Structure (MO 18538)

MathOverflow 18538 asks about the Faltings-Wustholz / Fujimori / Totaro category of semistable
rationally filtered finite-dimensional vector spaces (V, F), its abelian / Tannakian structure
for slope-zero objects, and specifically (in the Update) why the slope-zero requirement seems
to exclude almost all semistable single-filtered pairs (V, F).

We formalize the complete linear-algebraic structure over any field K:
1. Weight Shift & Slope-0 Normalization: shifting a filtration by c in Q (F[c]^q = F^{q - c})
   shifts its slope by +c and preserves semistability, so any semistable object can be normalized
   to slope 0 by shifting by -mu.
2. Single-Filtration Semistability Collapse (explaining MO 18538's Update): for a single
   filtration F on a nonzero finite-dimensional K-vector space V, semistability forces F to have
   a single jump at q0 = slope(V, F) (F^q = V for q <= q0 and F^q = 0 for q > q0). In particular,
   slope-0 semistable single-filtered vector spaces are all trivial (F^0 = V, F^{0+} = 0).
3. Abelian Category Foundation for Multi-Filtered Vector Spaces: for any filtered linear map
   T : (V, F_1, ..., F_r) -> (W, G_1, ..., G_r) between semistable multi-filtered vector spaces:
   - If slope(V) > slope(W), then T = 0.
   - If slope(V) = slope(W) = 0, then ker(T) (when nonzero) and range(T) (when nonzero) also
     have slope 0.
4. Concrete Non-Trivial Slope-0 Semistable & Strictly Stable Multi-Filtered Witnesses on K^2:
   - Two transverse line filtrations (L1, L2) on Fin 2 -> K give a non-trivial slope-0 semistable
     object.
   - Three pairwise transverse line filtrations (L1, L2, L3) on Fin 2 -> K give a strictly stable
     (simple) slope-0 object (every proper nonzero subspace W has slope(W) < 0).
-/

namespace OMA.S_mo_18538

/-- Degree of a decreasing Q-filtration F on a finite-dimensional K-vector space V
    evaluated along a strictly increasing list of rational jump indices qs:
      sum_k q_k * (dim F^{q_k} - dim F^{q_{k+1}}). -/
noncomputable def filDeg {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (F : ℚ → Submodule K V) : List ℚ → ℚ
  | [] => 0
  | [q] => q * (Module.finrank K (F q) : ℚ)
  | q :: q' :: qs =>
      q * ((Module.finrank K (F q) : ℚ) - (Module.finrank K (F q') : ℚ)) +
        filDeg F (q' :: qs)

/-- Induced subspace filtration F_W^q = W \cap F^q V on a subspace W <= V. -/
def subFil {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (W : Submodule K V) (F : ℚ → Submodule K V) : ℚ → Submodule K V :=
  fun q => W ⊓ F q

/-- Weight-shifted filtration F[c]^q = F^{q - c} for c in Q. -/
def shiftFil {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (c : ℚ) (F : ℚ → Submodule K V) : ℚ → Submodule K V :=
  fun q => F (q - c)

/-- Total degree of a family of filtrations Fs = [F_1, ..., F_r] along jump list qs. -/
noncomputable def multiDeg {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Fs : List (ℚ → Submodule K V)) (qs : List ℚ) : ℚ :=
  (Fs.map (fun F => filDeg F qs)).sum

/-- Slope M(W, Fs_W) = multiDeg(Fs_W, qs) / dim(W) of a subspace W <= V with induced filtrations. -/
noncomputable def multiSlope {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (W : Submodule K V) (Fs : List (ℚ → Submodule K V)) (qs : List ℚ) : ℚ :=
  multiDeg (Fs.map (subFil W)) qs / (Module.finrank K W : ℚ)

/-- Semistability: M(W, Fs_W) <= M(V, Fs) for every nonzero subspace W <= V. -/
def IsSemistable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Fs : List (ℚ → Submodule K V)) (qs : List ℚ) : Prop :=
  ∀ W : Submodule K V, W ≠ ⊥ → multiSlope W Fs qs ≤ multiSlope ⊤ Fs qs

/-- Validity of a decreasing filtration F on a strictly increasing jump list qs
    starting with F^{q_0} = top. -/
def IsValidFil {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (F : ℚ → Submodule K V) (qs : List ℚ) : Prop :=
  qs.Pairwise (· < ·) ∧ (∀ i j : ℚ, i ≤ j → F j ≤ F i) ∧ (∀ q : ℚ, qs.head? = some q → F q = ⊤)

/-- Three pairwise transverse 1-dimensional subspaces of K^2 = (Fin 2 -> K). -/
def line1 (K : Type*) [Field K] : Submodule K (Fin 2 → K) :=
  LinearMap.ker (LinearMap.proj (R := K) (φ := fun _ : Fin 2 => K) (1 : Fin 2))

def line2 (K : Type*) [Field K] : Submodule K (Fin 2 → K) :=
  LinearMap.ker (LinearMap.proj (R := K) (φ := fun _ : Fin 2 => K) (0 : Fin 2))

def line3 (K : Type*) [Field K] : Submodule K (Fin 2 → K) :=
  LinearMap.ker (LinearMap.proj (R := K) (φ := fun _ : Fin 2 => K) (0 : Fin 2) - LinearMap.proj (R := K) (φ := fun _ : Fin 2 => K) (1 : Fin 2))

/-- Standard balanced filtration jumping at -1 (codim 1) and +1 (dim 1) determined by a line L <= K^2. -/
def lineFil {K : Type*} [Field K] (L : Submodule K (Fin 2 → K)) :
    ℚ → Submodule K (Fin 2 → K) :=
  fun q => if q ≤ -1 then ⊤ else if q ≤ 1 then L else ⊥

/--
Main theorem for MO 18538:
1. Weight Shift & Slope-0 Normalization: shifting a valid single filtration F by c in Q shifts
   its slope by +c and preserves semistability.
2. Single-Filtration Semistability Collapse: every semistable single-filtered nonzero
   finite-dimensional vector space (V, F) has a single jump at q0 = slope(V, F) (F^q = top for
   q <= q0 and F^q = bot for q > q0).
3. Abelian Category Foundation: for any filtered linear map T : (V, Fs) -> (W, Gs) between
   semistable multi-filtered vector spaces:
   - slope(W, Gs) < slope(V, Fs) implies T = 0;
   - slope(V, Fs) = 0 and slope(W, Gs) = 0 imply that ker(T) (if nonzero) and range(T) (if nonzero)
     both have slope 0.
4. Concrete Multi-Filtered Slope-0 Witnesses on Fin 2 -> K:
   - [lineFil (line1 K), lineFil (line2 K)] is non-trivial, slope-0, and semistable;
   - [lineFil (line1 K), lineFil (line2 K), lineFil (line3 K)] is slope-0 and strictly stable.
-/
theorem main :
    (∀ {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
      (F : ℚ → Submodule K V) (qs : List ℚ) (c : ℚ),
      0 < Module.finrank K V → qs ≠ [] → IsValidFil F qs →
      multiSlope ⊤ [shiftFil c F] (qs.map (· + c)) = multiSlope ⊤ [F] qs + c ∧
      (IsSemistable [shiftFil c F] (qs.map (· + c)) ↔ IsSemistable [F] qs)) ∧
    (∀ {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
      (F : ℚ → Submodule K V) (qs : List ℚ),
      0 < Module.finrank K V → qs ≠ [] → IsValidFil F qs → IsSemistable [F] qs →
      ∃ q0 : ℚ, q0 ∈ qs ∧ multiSlope ⊤ [F] qs = q0 ∧
        (∀ q ∈ qs, q ≤ q0 → F q = ⊤) ∧
        (∀ q ∈ qs, q0 < q → F q = ⊥)) ∧
    (∀ {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
      [AddCommGroup W] [Module K W] [Module.Finite K W]
      (Fs : List (ℚ → Submodule K V)) (Gs : List (ℚ → Submodule K W)) (qs : List ℚ)
      (T : V →ₗ[K] W),
      0 < Module.finrank K V → 0 < Module.finrank K W → qs ≠ [] →
      (∀ F ∈ Fs, IsValidFil F qs) → (∀ G ∈ Gs, IsValidFil G qs) →
      List.Forall₂ (fun F G => ∀ q : ℚ, Submodule.map T (F q) ≤ G q) Fs Gs →
      IsSemistable Fs qs → IsSemistable Gs qs →
      (multiSlope ⊤ Gs qs < multiSlope ⊤ Fs qs → T = 0) ∧
      (multiSlope ⊤ Fs qs = 0 → multiSlope ⊤ Gs qs = 0 →
        (LinearMap.ker T ≠ ⊥ → multiSlope (LinearMap.ker T) Fs qs = 0) ∧
        (LinearMap.range T ≠ ⊥ → multiSlope (LinearMap.range T) Gs qs = 0))) ∧
    (∀ {K : Type} [Field K],
      let Fs2 := [lineFil (line1 K), lineFil (line2 K)]
      let Fs3 := [lineFil (line1 K), lineFil (line2 K), lineFil (line3 K)]
      multiSlope ⊤ Fs2 [-1, 1] = 0 ∧
      IsSemistable Fs2 [-1, 1] ∧
      lineFil (line1 K) 1 ≠ ⊤ ∧ lineFil (line1 K) 1 ≠ ⊥ ∧
      lineFil (line2 K) 1 ≠ ⊤ ∧ lineFil (line2 K) 1 ≠ ⊥ ∧
      multiSlope ⊤ Fs3 [-1, 1] = 0 ∧
      (∀ W : Submodule K (Fin 2 → K), W ≠ ⊥ → W ≠ ⊤ → multiSlope W Fs3 [-1, 1] < 0)) := by
  sorry

end OMA.S_mo_18538
