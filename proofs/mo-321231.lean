import OMAStatements.S_mo_321231

open OMA.S_mo_321231

namespace OMA.Mo321231

variable {P : Type} [PartialOrder P]

lemma dn_down {U : Set P} {p q : P} (h : q ≤ p) (hp : p ∈ dn U) :
    q ∈ dn U :=
  fun r hr => hp r (hr.trans h)

lemma dn_idem (U : Set P) : dn (dn U) = dn U := by
  ext p
  constructor
  · intro h q hq
    obtain ⟨r, hr, hr'⟩ := h q hq
    obtain ⟨s, hs, hs'⟩ := hr' r le_rfl
    exact ⟨s, hs.trans hr, hs'⟩
  · intro h q hq
    exact ⟨q, le_rfl, dn_down hq h⟩

lemma dn_empty : dn (∅ : Set P) = ∅ := by
  ext p
  constructor
  · intro h
    obtain ⟨r, _, hr⟩ := h p le_rfl
    exact hr
  · intro h
    exact h.elim

def regBot (P : Type) [PartialOrder P] : Reg P :=
  ⟨∅, dn_empty⟩

def regTop (P : Type) [PartialOrder P] : Reg P :=
  ⟨Set.univ, Set.eq_univ_of_forall (fun _ q _ => ⟨q, le_rfl, Set.mem_univ q⟩)⟩

def cone (p : P) : Reg P :=
  ⟨dn {q | q ≤ p}, dn_idem _⟩

lemma mem_cone (p : P) : p ∈ (cone p).val := by
  intro q hq
  exact ⟨q, le_rfl, hq⟩

lemma cones_disjoint (p q : P) (h : ∀ r : P, r ≤ p → r ≤ q → False) :
    (cone p).val ∩ (cone q).val = ∅ := by
  ext x
  constructor
  · intro hx
    obtain ⟨r, hrx, hrp⟩ := hx.1 x le_rfl
    obtain ⟨s, hsr, hsq⟩ := hx.2 r hrx
    exact h s (hsr.trans hrp) hsq
  · intro hx
    exact hx.elim

abbrev Interval := {p : ℚᵒᵈ × ℚ // OrderDual.ofDual p.1 < p.2}

def interval (a b : ℚ) (h : a < b) : Interval :=
  ⟨(OrderDual.toDual a, b), h⟩

lemma interval_split (x : Interval) :
    ∃ p q : Interval, p ≤ x ∧ q ≤ x ∧ (∀ r : Interval, r ≤ p → r ≤ q → False) := by
  let a := OrderDual.ofDual x.val.1
  let b := x.val.2
  have hab : a < b := x.property
  obtain ⟨m, ham, hmb⟩ := exists_between hab
  refine ⟨interval a m ham, interval m b hmb, ?_, ?_, ?_⟩
  · change a ≤ a ∧ m ≤ b
    exact ⟨le_rfl, hmb.le⟩
  · change a ≤ m ∧ b ≤ b
    exact ⟨ham.le, le_rfl⟩
  · intro r hrp hrq
    change (a ≤ OrderDual.ofDual r.val.1 ∧ r.val.2 ≤ m) at hrp
    change (m ≤ OrderDual.ofDual r.val.1 ∧ r.val.2 ≤ b) at hrq
    exact (not_lt_of_ge (hrp.2.trans hrq.1)) r.property

end OMA.Mo321231

open OMA.Mo321231

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321231.main) := by
  rintro ⟨F, _, _⟩
  let f : Fin 1 →o Interval := ⟨fun _ => interval 0 1 (by norm_num), fun _ _ _ => le_rfl⟩
  let I := F f
  let S : Set (Reg Interval) := {U | (0 : Fin 1) ∉ (I.obj U).val}
  have hbot : (I.obj (regBot Interval)).val = ∅ := by
    have h := I.join ∅ (regBot Interval) (by
      change ∅ = dn (⋃ U ∈ (∅ : Set (Reg Interval)), U.val)
      simp [dn_empty])
    simpa [dn_empty] using h
  have hdense : dn (⋃ U ∈ S, U.val) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x q hq
    obtain ⟨p, r, hp, hr, hpr⟩ := interval_split q
    have hempty := I.meet (cone p) (cone r) (regBot Interval) (cones_disjoint p r hpr).symm
    rw [hbot] at hempty
    by_cases h : (0 : Fin 1) ∈ (I.obj (cone p)).val
    · have h' : (0 : Fin 1) ∉ (I.obj (cone r)).val := by
        intro hr'
        have hh : (0 : Fin 1) ∈ (I.obj (cone p)).val ∩ (I.obj (cone r)).val := ⟨h, hr'⟩
        rw [← hempty] at hh
        exact hh
      exact ⟨r, hr, Set.mem_iUnion.2 ⟨cone r, Set.mem_iUnion.2 ⟨h', mem_cone r⟩⟩⟩
    · exact ⟨p, hp, Set.mem_iUnion.2 ⟨cone p, Set.mem_iUnion.2 ⟨h, mem_cone p⟩⟩⟩
  have hh := I.join S (regTop Interval) hdense.symm
  rw [I.top (regTop Interval) rfl] at hh
  have ht : (0 : Fin 1) ∈ dn (⋃ U ∈ S, (I.obj U).val) := by
    rw [← hh]
    exact Set.mem_univ _
  obtain ⟨i, _, hi⟩ := ht 0 le_rfl
  obtain ⟨U, hU⟩ := Set.mem_iUnion.1 hi
  obtain ⟨hUS, hiU⟩ := Set.mem_iUnion.1 hU
  have heq : i = 0 := Subsingleton.elim _ _
  subst i
  exact hUS hiU
