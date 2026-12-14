import OMAStatements.S_mo_40022

open OMA.S_mo_40022

namespace OMA.P_mo_40022

theorem tables_ext {n : ℕ} (s t : Tables n) (ha : s.add = t.add) (hm : s.mul = t.mul)
    (hz : s.zero = t.zero) (ho : s.one = t.one) : s = t := by
  cases s
  cases t
  simp only [Tables.mk.injEq]
  exact ⟨ha, hm, hz, ho⟩

theorem one_eq {n : ℕ} (s t : Tables n) (hs : IsDioid s) (ht : IsDioid t)
    (hm : s.mul = t.mul) : s.one = t.one := by
  unfold IsDioid at hs ht
  have e1 := (hs.2.2.2.2.1 t.one).1
  have e2 := (ht.2.2.2.2.1 s.one).2.1
  rw [hm] at e1
  exact e2.symm.trans e1

theorem part1 (n : ℕ) :
    Nat.card {t : Tables n // IsDioid t} ≤ (n ^ (n * n)) ^ 2 * n := by
  have h := Nat.card_le_card_of_injective
    (fun t : {t : Tables n // IsDioid t} =>
      ((t.1.add, t.1.mul, t.1.zero) :
        (Fin n × Fin n → Fin n) × (Fin n × Fin n → Fin n) × Fin n))
    (by
      intro s t h
      have ha : s.1.add = t.1.add := congrArg (fun p => p.1) h
      have hm : s.1.mul = t.1.mul := congrArg (fun p => p.2.1) h
      have hz : s.1.zero = t.1.zero := congrArg (fun p => p.2.2) h
      exact Subtype.ext (tables_ext s.1 t.1 ha hm hz (one_eq s.1 t.1 s.2 t.2 hm)))
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin] at h
  refine h.trans (le_of_eq ?_)
  ring

theorem part2 (n : ℕ) :
    Nat.card {t : Tables n // IsDioid t ∧ IsMaxAddition t} ≤
      n.factorial * (n ^ (n * n)) * n := by
  have h := Nat.card_le_card_of_injective
    (fun t : {t : Tables n // IsDioid t ∧ IsMaxAddition t} =>
      (((Classical.choose t.2.2 : Equiv.Perm (Fin n)), t.1.mul, t.1.zero) :
        Equiv.Perm (Fin n) × (Fin n × Fin n → Fin n) × Fin n))
    (by
      intro s t h
      have he : (Classical.choose s.2.2 : Equiv.Perm (Fin n)) = Classical.choose t.2.2 :=
        congrArg (fun p => p.1) h
      have hm : s.1.mul = t.1.mul := congrArg (fun p => p.2.1) h
      have hz : s.1.zero = t.1.zero := congrArg (fun p => p.2.2) h
      have hs := Classical.choose_spec s.2.2
      have ht := Classical.choose_spec t.2.2
      have ha : s.1.add = t.1.add := by
        funext ⟨x, y⟩
        rw [hs x y, ht x y, he]
      exact Subtype.ext (tables_ext s.1 t.1 ha hm hz (one_eq s.1 t.1 s.2.1 t.2.1 hm)))
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_perm] at h
  refine h.trans (le_of_eq ?_)
  ring

end OMA.P_mo_40022

theorem OMA.solution : type_of% @OMA.S_mo_40022.main := by
  intro n
  exact ⟨OMA.P_mo_40022.part1 n, OMA.P_mo_40022.part2 n⟩
