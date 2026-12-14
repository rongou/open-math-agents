import OMAStatements.S_mo_145689
open OMA.S_mo_145689

-- Structural induction; the quantifier cases rebuild the witness tuple with Fin.cons_self_tail.
theorem OMA.solution : type_of% @OMA.S_mo_145689.main := ⟨fun _ _ _ => Set.image_preimage, fun _ _ _ _ _ f => by
  induction f with
  | neg _ ih => exact (not_congr <| ih ·)
  | conj _ _ ih jh => exact fun e => and_congr (ih e) (jh e)
  | ex _ ih => exact fun e => ⟨fun ⟨⟨y, q⟩, hy, h⟩ => h ▸ ⟨_, (ih _).1 (Fin.cons_self_tail y ▸ hy)⟩, fun ⟨a, ha⟩ => ⟨(Fin.cases a e.1, e.2), (ih _).2 ha, rfl⟩⟩
  | exP _ ih => exact fun e => ⟨fun ⟨⟨y, q⟩, hy, h⟩ => h ▸ ⟨_, (ih _).1 (Fin.cons_self_tail q ▸ hy)⟩, fun ⟨s, hs⟩ => ⟨(e.1, Fin.cases s e.2), (ih _).2 hs, rfl⟩⟩
  | _ => intro; rfl⟩

