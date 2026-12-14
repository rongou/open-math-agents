import OMAStatements.S_arxiv_2210_10135

open OMA.S_arxiv_2210_10135

def col (a b : Fin 10) : Fin 3 :=
  ⟨5818773766761775612858636541691847736582832 / 3 ^ (10 * a.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩

def ok2 (a1 b1 a2 b2 : Fin 10) : Bool :=
  a1 != a2 && a1 != b2 && b1 != a2 && b1 != b2 && !(a1 < a2 && b2 < b1) && !(a2 < a1 && b1 < b2)

set_option synthInstance.maxSize 4096 in
lemma key : ∀ a1 b1 : Fin 10, a1 < b1 → ∀ a2 b2 : Fin 10, a2 < b2 →
    col a2 b2 = col a1 b1 → ok2 a1 b1 a2 b2 = true → ∀ a3 b3 : Fin 10, a3 < b3 →
    col a3 b3 = col a1 b1 → ok2 a1 b1 a3 b3 = true → ok2 a2 b2 a3 b3 = true → False := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_10135.main := fun h => by
  obtain ⟨e, _, hm, hc, hn⟩ := (h 3 3 (by omega) (by omega) col).1
  have hok (u v) (h : u ≠ v) : ok2 (e u).1 (e u).2 (e v).1 (e v).2 = true := by
    have d := hm.2 u v h; have := hn u v; have := hn v u
    simp [ok2, d.1, d.2.1, d.2.2.1, d.2.2.2]; omega
  exact key (e 0).1 (e 0).2 (hm.1 0) (e 1).1 (e 1).2 (hm.1 1) (by rw [hc 1, hc 0])
    (hok 0 1 (by decide)) (e 2).1 (e 2).2 (hm.1 2) (by rw [hc 2, hc 0])
    (hok 0 2 (by decide)) (hok 1 2 (by decide))
