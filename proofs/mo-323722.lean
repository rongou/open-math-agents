import OMAStatements.S_mo_323722

/-!
Proof of mo-323722. Each interval contributes length `d₂ - d₁ + 1 ≥ 1`, so the total length `n`
is at least the number `m` of intervals, and `m ≥ 1` since `n ≥ 1`. Conversely take one interval
of length `n - m + 1` and `m - 1` intervals of length `1`.
-/

-- Forward: sum of fst ≤ sum of snd, then split on m and let simp_all and omega finish.
theorem OMA.solution : type_of% @OMA.S_mo_323722.main := fun n hn m => ⟨fun ⟨s, hc, h, e⟩ => by
    have := Multiset.sum_map_le_sum_map _ _ h
    cases m <;> simp_all <;> omega,
  fun _ => ⟨(0, n - m) ::ₘ .replicate (m - 1) 0, by simp; omega, by simp [Multiset.mem_replicate]; omega, by simp; omega⟩⟩
