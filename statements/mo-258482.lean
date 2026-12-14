import Mathlib.Algebra.Ring.Defs

namespace OMA.S_mo_258482

/-!
# Derived Uniqueness of Local Algebras via Minimal Tilting Complexes (MO-258482)

Question 2 of MO-258482 asks for a characterization of finite-dimensional quiver algebras `A`
whose derived equivalence class `S_A` has cardinality `1`, citing local algebras as the
prototypical example.

By Rickard's Morita theory for derived categories, any algebra derived equivalent to `R` is
the endomorphism ring `End_{K^b(proj R)}(T)` of a tilting complex `T`. Over a local ring
`(R, m)` (or more generally any ring `R` with a proper left ideal `I` such that differentials
lie in `I`), we prove from first principles:
1. If a minimal bounded complex `T` of finite-rank free right `R`-modules has bottom degree `a`
   and top degree `b` with `a < b`, then there exists a non-null-homotopic chain map
   `T → T[b - a]`.
2. Consequently, any minimal bounded tilting complex `T` is concentrated in a single degree
   (`a = b`).
3. If in addition `T` has rank `1` (corresponding to an indecomposable tilting complex over a
   local algebra), then every null-homotopic chain endomorphism of `T` vanishes identically, and
   the derived endomorphism ring `End_{K^b(proj R)}(T)` is canonically isomorphic to `R`.
-/

/-- A proper left ideal `I` of a ring `R` (e.g. the unique maximal ideal of a local algebra). -/
def IsLeftIdeal {R : Type} [Ring R] (I : R → Prop) : Prop :=
  I 0 ∧
  (∀ a b : R, I a → I b → I (a + b)) ∧
  (∀ r a : R, I a → I (r * a)) ∧
  ¬ I 1

/-- Right `R`-linearity of a map between finite-rank free right `R`-modules `Fin m → R`. -/
def IsRightLin {R : Type} [Ring R] {m k : Nat} (g : (Fin m → R) → (Fin k → R)) : Prop :=
  (∀ u v : Fin m → R, ∀ j : Fin k, g (fun i => u i + v i) j = g u j + g v j) ∧
  (∀ u : Fin m → R, ∀ r : R, ∀ j : Fin k, g (fun i => u i * r) j = g u j * r)

/-- Reindexing a vector `Fin m₁ → R` along an equality `m₁ = m₂`. -/
def castVec {R : Type} {m₁ m₂ : Nat} (h : m₁ = m₂) (v : Fin m₁ → R) : Fin m₂ → R :=
  fun j => v ⟨j.1, h ▸ j.2⟩

/-- A cochain complex of finite-rank free right `R`-modules `(Fin (n i) → R, d i)`. -/
def IsComplex {R : Type} [Ring R] (n : Int → Nat)
    (d : ∀ i : Int, (Fin (n i) → R) → (Fin (n (i + 1)) → R)) : Prop :=
  (∀ i : Int, IsRightLin (d i)) ∧
  (∀ i : Int, ∀ v : Fin (n i) → R, ∀ j : Fin (n (i + 1 + 1)), d (i + 1) (d i v) j = 0)

/-- Minimality of a complex with respect to a proper left ideal `I`: every differential lands
in `I`-valued vectors. -/
def IsMinimal {R : Type} [Ring R] (I : R → Prop) (n : Int → Nat)
    (d : ∀ i : Int, (Fin (n i) → R) → (Fin (n (i + 1)) → R)) : Prop :=
  ∀ i : Int, ∀ v : Fin (n i) → R, ∀ j : Fin (n (i + 1)), I (d i v j)

/-- Support of the complex lies in the integer interval `[a, b]`. -/
def IsBoundedIn (n : Int → Nat) (a b : Int) : Prop :=
  ∀ i : Int, (i < a ∨ b < i) → n i = 0

/-- A degree-`k` chain map `f : T → T[k]` of right `R`-linear maps. -/
def IsChainMap {R : Type} [Ring R] (n : Int → Nat)
    (d : ∀ i : Int, (Fin (n i) → R) → (Fin (n (i + 1)) → R))
    (k : Int) (f : ∀ i : Int, (Fin (n i) → R) → (Fin (n (i + k)) → R)) : Prop :=
  (∀ i : Int, IsRightLin (f i)) ∧
  (∀ i : Int, ∀ v : Fin (n i) → R, ∀ j : Fin (n (i + 1 + k)),
    castVec (congrArg n (Int.add_right_comm i k 1)) (d (i + k) (f i v)) j =
      f (i + 1) (d i v) j)

/-- Null-homotopy of a degree-`k` chain map `f : T → T[k]`. -/
def IsNullHomotopic {R : Type} [Ring R] (n : Int → Nat)
    (d : ∀ i : Int, (Fin (n i) → R) → (Fin (n (i + 1)) → R))
    (k : Int) (f : ∀ i : Int, (Fin (n i) → R) → (Fin (n (i + k)) → R)) : Prop :=
  ∃ s : ∀ i : Int, (Fin (n i) → R) → (Fin (n (i + k - 1)) → R),
    (∀ i : Int, IsRightLin (s i)) ∧
    (∀ i : Int, ∀ v : Fin (n i) → R, ∀ j : Fin (n (i + k)),
      f i v j =
        castVec (congrArg n (Int.sub_add_cancel (i + k) 1)) (d (i + k - 1) (s i v)) j +
        castVec (congrArg n (by omega)) (s (i + 1) (d i v)) j)

/-- Self-orthogonality (tilting condition) `Hom_{K^b(proj R)}(T, T[k]) = 0` for all `k ≠ 0`. -/
def IsTilting {R : Type} [Ring R] (n : Int → Nat)
    (d : ∀ i : Int, (Fin (n i) → R) → (Fin (n (i + 1)) → R)) : Prop :=
  ∀ k : Int, k ≠ 0 →
    ∀ f : ∀ i : Int, (Fin (n i) → R) → (Fin (n (i + k)) → R),
      IsChainMap n d k f → IsNullHomotopic n d k f

/-- Derived uniqueness for local algebras: every minimal bounded tilting complex of free
right `R`-modules is concentrated in a single degree, and when rank `1`, its derived
endomorphism ring is isomorphic to `R`. -/
theorem main :
    ∀ {R : Type} [Ring R]
      (I : R → Prop) (n : Int → Nat)
      (d : ∀ i : Int, (Fin (n i) → R) → (Fin (n (i + 1)) → R))
      (a b : Int),
      IsLeftIdeal I →
      IsComplex n d →
      IsMinimal I n d →
      IsBoundedIn n a b →
      0 < n a →
      0 < n b →
      -- (1) Non-null-homotopic self-extension in degree `b - a` whenever `a < b`
      (a < b →
        ∃ f : ∀ i : Int, (Fin (n i) → R) → (Fin (n (i + (b - a))) → R),
          IsChainMap n d (b - a) f ∧ ¬ IsNullHomotopic n d (b - a) f) ∧
      -- (2) Minimal bounded tilting complexes are concentrated in a single degree
      (a ≤ b → IsTilting n d → a = b) ∧
      -- (3) Rank-1 minimal tilting complexes have derived endomorphism ring isomorphic to `R`
      (a ≤ b → IsTilting n d → n a = 1 →
        (∀ f : ∀ i : Int, (Fin (n i) → R) → (Fin (n (i + 0)) → R),
          IsNullHomotopic n d 0 f →
          ∀ i : Int, ∀ v : Fin (n i) → R, ∀ j : Fin (n (i + 0)), f i v j = 0) ∧
        ∃ ev : (∀ i : Int, (Fin (n i) → R) → (Fin (n (i + 0)) → R)) → R,
        ∃ sc : R → (∀ i : Int, (Fin (n i) → R) → (Fin (n (i + 0)) → R)),
          (∀ r : R, IsChainMap n d 0 (sc r)) ∧
          (∀ r : R, ev (sc r) = r) ∧
          (∀ f : ∀ i : Int, (Fin (n i) → R) → (Fin (n (i + 0)) → R),
            IsChainMap n d 0 f →
            ∀ i : Int, ∀ v : Fin (n i) → R, ∀ j : Fin (n (i + 0)),
              f i v j = sc (ev f) i v j) ∧
          ev (fun i v => castVec (congrArg n (Int.add_zero i).symm) v) = 1 ∧
          (∀ f g : ∀ i : Int, (Fin (n i) → R) → (Fin (n (i + 0)) → R),
            ev (fun i v j => f i v j + g i v j) = ev f + ev g) ∧
          (∀ f g : ∀ i : Int, (Fin (n i) → R) → (Fin (n (i + 0)) → R),
            IsChainMap n d 0 g →
            ev (fun i v => g i (castVec (congrArg n (Int.add_zero i)) (f i v))) =
              ev g * ev f)) := by
  sorry

end OMA.S_mo_258482
