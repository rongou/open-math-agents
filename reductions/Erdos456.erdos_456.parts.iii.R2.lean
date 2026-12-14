import FormalConjectures.ErdosProblems.«456»

/-!
# Second decomposition of Erdős Problem 456 (iii)

`Erdos456.erdos_456.parts.iii` says that infinitely many primes `q` satisfy
`∀ n, m n = q ↔ n = q - 1`, where `m n` is the least `k > 0` with `n ∣ φ(k)`. The first
reduction in the repository writes the whole reduction as a single bridge; this one separates the
two ingredients that the characterisation really has. The value `m (q - 1) = q` holds for every odd
prime `q`, which is a computation with `φ`. What remains is that infinitely many primes have `q` as
the unique preimage, which is the open part. Neither piece implies the other.
-/

namespace OMA.R_Erdos456_erdos_456_parts_iii_R2

open Erdos456

/-- The value at `q - 1`: for an odd prime `q`, the least `k > 0` with `q - 1 ∣ φ k` is `q`. -/
def H1 : Prop := ∀ q : ℕ, q.Prime → 3 ≤ q → m (q - 1) = q

/-- The open part: infinitely many primes occur as `m n` for a unique `n`, namely `n = q - 1`. -/
def H2 : Prop := {q : ℕ | q.Prime ∧ ∀ n : ℕ, m n = q → n = q - 1}.Infinite

theorem main : H1 → H2 → type_of% @Erdos456.erdos_456.parts.iii := by
  intro h1 h2
  refine Set.Infinite.mono ?_ (h2.sdiff (Finset.finite_toSet ({0, 1, 2} : Finset ℕ)))
  rintro q ⟨⟨hq, hquniq⟩, hqnotin⟩
  have hq3 : 3 ≤ q := by
    have h2le : 2 ≤ q := hq.two_le
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hqnotin
    omega
  refine ⟨hq, fun n => ⟨hquniq n, ?_⟩⟩
  rintro rfl
  exact h1 q hq hq3

end OMA.R_Erdos456_erdos_456_parts_iii_R2
