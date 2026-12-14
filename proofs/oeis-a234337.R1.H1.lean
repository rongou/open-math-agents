import OMAReductions.R_oeis_a234337_R1

namespace A234337Finite

/-- Each row gives `k` for the 37 values `n = 4, ..., 40` at its base. -/
private def witnesses : ℕ → List ℕ
  | 2 => [1, 1, 1, 1, 2, 1, 2, 1, 2, 1, 2, 3, 2, 1, 2, 3, 2, 1, 2,
          3, 4, 1, 2, 3, 4, 5, 2, 1, 2, 3, 4, 5, 6, 3, 2, 3, 4]
  | 3 => [1, 1, 1, 1, 2, 1, 2, 1, 2, 1, 2, 1, 1, 3, 2, 1, 8, 3, 2,
          3, 2, 1, 2, 3, 6, 9, 4, 1, 2, 3, 2, 1, 6, 7, 15, 5, 4]
  | 4 => [1, 1, 1, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 3, 2, 1, 2, 3, 2,
          5, 2, 3, 2, 1, 2, 5, 2, 3, 2, 5, 6, 5, 2, 1, 2, 3, 8]
  | _ => []

private def primeValues : List ℕ :=
  [3, 5, 7, 11, 17, 19, 23, 29, 31, 47, 53, 67, 71, 79, 83, 89, 107, 127, 251, 263,
   271, 809, 971, 1039, 1087, 1279, 2267, 4099, 4111, 4159, 5119, 6563, 6569, 6803,
   8191, 19763, 65551, 131071, 14526053]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem primeValues_prime {p : ℕ} (hp : p ∈ primeValues) : p.Prime := by
  simp only [primeValues, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def valid (b : ℕ) (i : Fin 37) : Prop :=
  let n := i.val + 4
  let k := (witnesses b).getD i.val 0
  0 < k ∧ k < n - 2 ∧ b ^ k + b ^ (Nat.totient (n - k) / 2) - 1 ∈ primeValues

private instance (b : ℕ) (i : Fin 37) : Decidable (valid b i) := by
  unfold valid
  infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
private theorem verified (b : ℕ) (hb : b = 2 ∨ b = 3 ∨ b = 4) :
    ∀ i : Fin 37, valid b i := by
  rcases hb with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

end A234337Finite

theorem OMA.solution : OMA.R_oeis_a234337_R1.H1 := by
  intro b hb n hn hbound
  let i : Fin 37 := ⟨n - 4, by omega⟩
  have hi : i.val + 4 = n := by dsimp [i]; omega
  have h := A234337Finite.verified b hb i
  unfold A234337Finite.valid at h
  rw [hi] at h
  exact ⟨(A234337Finite.witnesses b).getD i.val 0, h.1, h.2.1,
    A234337Finite.primeValues_prime h.2.2⟩
