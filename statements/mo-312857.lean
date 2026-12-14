import Mathlib

/-!
The equioriented A case with two indecomposable summands in
https://mathoverflow.net/questions/312857. Intervals are indexed from 0.
The vertex spaces are k on the support and zero elsewhere. Scalar coordinates
represent zero maps off the common support. Naturality is imposed for all
paths i ≤ j. The four Hom corners below are the actual endomorphism algebra
of a direct sum: its multiplication is vertexwise block-matrix multiplication.
-/

namespace OMA.S_mo_312857

abbrev Interval (n : ℕ) := (b : Fin n) × Fin (b.val + 1)

abbrev left {n : ℕ} (I : Interval n) : ℕ := I.2.val
abbrev right {n : ℕ} (I : Interval n) : ℕ := I.1.val

def Contains {n : ℕ} (I : Interval n) (t : ℕ) : Prop := left I ≤ t ∧ t ≤ right I
instance {n : ℕ} (I : Interval n) (t : ℕ) : Decidable (Contains I t) :=
  inferInstanceAs (Decidable (_ ∧ _))

def transition (k : Type*) [Field k] {n : ℕ} (I : Interval n) (s t : ℕ) : k :=
  if Contains I s ∧ Contains I t then 1 else 0

def IsMap (k : Type*) [Field k] {n : ℕ} (I J : Interval n) (f : ℕ → k) : Prop :=
  (∀ t, ¬(Contains I t ∧ Contains J t) → f t = 0) ∧
  ∀ s t, s ≤ t → transition k J s t * f s = f t * transition k I s t

def canonical (k : Type*) [Field k] {n : ℕ} (I J : Interval n) (t : ℕ) : k :=
  if Contains I t ∧ Contains J t then 1 else 0

def Line (k : Type*) [Field k] (g f : ℕ → k) : Prop := ∃ c : k, f = fun t => c * g t

/-- The four corners of End(I ⊕ J) are scalar identities on the diagonal,
a one-dimensional I→J corner and a zero J→I corner. With composition this is
the path algebra of a single arrow whose source is I. This orders each
connected hereditary two-summand basic module in exactly one way. -/
def OneArrowEnd (k : Type*) [Field k] {n : ℕ} (I J : Interval n) : Prop :=
  (∀ f, IsMap k I I f ↔ Line k (canonical k I I) f) ∧
  (∀ f, IsMap k J J f ↔ Line k (canonical k J J) f) ∧
  (∃ g : ℕ → k, g ≠ 0 ∧ ∀ f, IsMap k I J f ↔ Line k g f) ∧
  (∀ f, IsMap k J I f ↔ f = 0)

theorem main :
    ∀ (k : Type) [Field k] (m : ℕ),
      24 * Nat.card {p : Interval (m+1) × Interval (m+1) //
        p.1 ≠ p.2 ∧ OneArrowEnd k p.1 p.2} =
      m * (m+1) * (m+2) * (m+7) := by
  sorry

end OMA.S_mo_312857
