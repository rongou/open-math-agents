import OMAStatements.S_oeis_a134492
open Nat

/-!
# A134492: disproof of the set equality

`fib 45 = 1134903170 = 10370 * 109441` is the perimeter of the Pythagorean triple
`109441 * (3145, 2928, 4297)`, but `45` is not a multiple of `6`, and `fib` is injective
on indices `≥ 2`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a134492.main) := by
  intro h
  have h45 : fib 45 = 1134903170 := by norm_num
  have hmem : fib 45 ∈ {x : ℕ | (∃ j : ℕ, x = fib j) ∧
      OMA.S_oeis_a134492.IsPythagoreanSum x} := by
    refine ⟨⟨45, rfl⟩, 3145 * 109441, 2928 * 109441, 4297 * 109441, ?_, ?_, ?_, ?_, ?_⟩
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · rw [h45]
  rw [← h] at hmem
  obtain ⟨n, hn, hfib⟩ := hmem
  have hinj := fib_add_two_strictMono.injective
  have h1 : (fun k => fib (k + 2)) 43 = (fun k => fib (k + 2)) (6 * n - 2) := by
    show fib (43 + 2) = fib (6 * n - 2 + 2)
    have e : 6 * n - 2 + 2 = 6 * n := by omega
    rw [e]
    exact hfib
  have h2 := hinj h1
  omega
