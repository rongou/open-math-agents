import OMAReductions.R_oeis_a317688_R1

-- Step oeis-a317688.R1.H1: hypothesis H1 of reduction oeis-a317688.R1
-- Credit: @ToshikiShimizu
-- 991 の桁 [1, 9, 9] の並べ替えは 199, 919, 991 で、すべて素数。桁 9 があるので repunit ではない。

theorem OMA.solution : OMA.R_oeis_a317688_R1.H1 := by
  have hd : Nat.digits 10 991 = [1, 9, 9] := by norm_num
  -- 並べ替えを列挙して、それぞれの素数性を確認する
  -- permutations' は構造的再帰なので decide で計算できる
  have hp : ([1, 9, 9] : List ℕ).permutations' =
      [[1, 9, 9], [9, 1, 9], [9, 9, 1], [1, 9, 9], [9, 1, 9], [9, 9, 1]] := by decide
  have key : ∀ l ∈ ([1, 9, 9] : List ℕ).permutations', (Nat.ofDigits 10 l).Prime := by
    rw [hp]
    intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [Nat.ofDigits]
  refine ⟨fun l hl => key l (List.mem_permutations'.2 (hd ▸ hl)), fun h => ?_⟩
  have := h 9 (by rw [hd]; simp)
  omega
