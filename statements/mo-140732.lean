import Mathlib.Data.Real.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# Maximally Archimedean Subgroups of a Surreal/Hahn Additive Group (MO 140732)

We model a set-sized surreal/Hahn additive group by `SurrealSeries := ℕ → ℝ`
(formal power series `∑_{n ≥ 0} r_n ω^{-n}`) equipped with the lexicographic order.
A subgroup is maximally Archimedean if it is Archimedean under the induced order and
not properly contained in any larger Archimedean subgroup.

We establish the complete picture for both the direct sum and the direct product:
1. Every nonzero `ℝ`-line `realLine v` is maximally Archimedean and isomorphic to `(ℝ, +)`.
2. Every additive-homomorphism graph `twistedArch ψ` (`r ↦ (r, ψ r, 0, ...)`) is also
   maximally Archimedean and isomorphic to `(ℝ, +)`, with distinct `ψ` yielding distinct subgroups.
3. Forgetting the order, both the monomial direct sum `ℕ →₀ ℝ` (whose canonical image in
   `SurrealSeries` is proper) and the direct sum over all `ℝ`-lines `RealLineSubgroup →₀ ℝ`
   are isomorphic as additive groups to `SurrealSeries`.
4. By contrast, because `|MaxArchSubgroup| ≥ |ℝ →+ ℝ| = 2^𝔠 > 𝔠 = |SurrealSeries|`,
   the direct sum over all maximally Archimedean subgroups `MaxArchSubgroup →₀ ℝ` is not
   isomorphic as an additive group to `SurrealSeries`.
5. Likewise, the direct products `RealLineSubgroup → ℝ` and `MaxArchSubgroup → ℝ` have
   cardinality at least `2^𝔠 > 𝔠` and are not isomorphic as additive groups to `SurrealSeries`.
-/

namespace OMA.S_mo_140732

abbrev SurrealSeries := ℕ → ℝ

def LexLt (f g : SurrealSeries) : Prop :=
  ∃ n : ℕ, (∀ k < n, f k = g k) ∧ f n < g n

def LexLe (f g : SurrealSeries) : Prop :=
  f = g ∨ LexLt f g

def IsArchimedeanSubgroup (H : AddSubgroup SurrealSeries) : Prop :=
  ∀ x ∈ H, ∀ y ∈ H, LexLt 0 x → ∃ n : ℕ, LexLe y (n • x)

def IsMaxArchimedean (H : AddSubgroup SurrealSeries) : Prop :=
  IsArchimedeanSubgroup H ∧
    ∀ K : AddSubgroup SurrealSeries, IsArchimedeanSubgroup K → H ≤ K → K = H

abbrev MaxArchSubgroup := { H : AddSubgroup SurrealSeries // IsMaxArchimedean H }

def realLine (v : SurrealSeries) : AddSubgroup SurrealSeries where
  carrier := { x | ∃ r : ℝ, x = r • v }
  zero_mem' := ⟨0, by ext n; simp⟩
  add_mem' := by
    rintro x y ⟨r, rfl⟩ ⟨s, rfl⟩
    exact ⟨r + s, by ext n; simp [add_mul]⟩
  neg_mem' := by
    rintro x ⟨r, rfl⟩
    exact ⟨-r, by ext n; simp⟩

abbrev RealLineSubgroup :=
  { H : AddSubgroup SurrealSeries // ∃ v : SurrealSeries, v ≠ 0 ∧ H = realLine v }

def twistedArch (ψ : ℝ →+ ℝ) : AddSubgroup SurrealSeries where
  carrier := { x | ∃ r : ℝ, x = fun n => if n = 0 then r else if n = 1 then ψ r else 0 }
  zero_mem' := ⟨0, by ext n; rcases n with _ | _ | n <;> simp⟩
  add_mem' := by
    rintro x y ⟨r, rfl⟩ ⟨s, rfl⟩
    refine ⟨r + s, ?_⟩
    ext n
    rcases n with _ | _ | n <;> simp
  neg_mem' := by
    rintro x ⟨r, rfl⟩
    refine ⟨-r, ?_⟩
    ext n
    rcases n with _ | _ | n <;> simp

theorem main :
    (∀ v : SurrealSeries, v ≠ 0 →
      IsMaxArchimedean (realLine v) ∧ Nonempty (realLine v ≃+ ℝ)) ∧
    (∀ ψ : ℝ →+ ℝ,
      IsMaxArchimedean (twistedArch ψ) ∧ Nonempty (twistedArch ψ ≃+ ℝ)) ∧
    Function.Injective twistedArch ∧
    (∃ g : SurrealSeries, ∀ f : ℕ →₀ ℝ, (fun n => f n) ≠ g) ∧
    Nonempty ((ℕ →₀ ℝ) ≃+ SurrealSeries) ∧
    Nonempty ((RealLineSubgroup →₀ ℝ) ≃+ SurrealSeries) ∧
    IsEmpty ((MaxArchSubgroup →₀ ℝ) ≃+ SurrealSeries) ∧
    IsEmpty ((RealLineSubgroup → ℝ) ≃+ SurrealSeries) ∧
    IsEmpty ((MaxArchSubgroup → ℝ) ≃+ SurrealSeries) := by
  sorry

end OMA.S_mo_140732
