import OMAStatements.S_oeis_a194828
open OMA.S_oeis_a194828

-- candidate is Admissible; simp only with not_lt reversed plus imp_not_comm brings first and Least to the same normal form,
-- so only the range bounds (from B) remain to be supplied by hand.
lemma B {n q} : Admissible n q → q < n := fun ⟨_, _, hp, _⟩ => by have := hp.pos; omega

lemma C {n q} : candidate n q ↔ Admissible n q := ⟨fun ⟨hq, _, hp⟩ => ⟨hq, _, hp, by have := hp.pos; omega⟩, fun ⟨_, _, _, _⟩ => by simp [candidate, *]⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a194828.main := fun n => decide_eq_true_iff.trans <| by
  simp only [Finset.mem_range, first, C, Record, Least, ← not_lt, imp_not_comm]
  exact ⟨fun ⟨a, b, q, _, hq, h⟩ => ⟨a, b, q, hq, fun m c d e r hr => h m d c e r (B hr.1) hr⟩, fun ⟨a, b, q, hq, h⟩ => ⟨a, b, q, B hq.1, hq, fun m d c e r _ => h m c d e r⟩⟩
