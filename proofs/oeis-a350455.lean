import OMAStatements.S_oeis_a350455

open OMA.S_oeis_a350455 in

theorem OMA.solution : type_of% @OMA.S_oeis_a350455.main := by
  intro goldbach n hn
  obtain ⟨a, b, ha, hb, hab⟩ := goldbach (2 * n) (by omega) ⟨n, by omega⟩
  have witness (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hle : p ≤ q)
      (hsum : p + q = 2 * n) : row n ≠ [] := by
    apply List.ne_nil_of_mem (a := p * (2 * n - p))
    refine List.mem_filterMap.mpr ⟨p, List.mem_range'_1.mpr ⟨hp.two_le, by omega⟩, ?_⟩
    simp [show 2 * n - p = q by omega, hp, hq]
  exact (le_total a b).elim (fun h => witness a b ha hb h hab)
    (fun h => witness b a hb ha h (by omega))
