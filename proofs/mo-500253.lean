import OMAStatements.S_mo_500253

-- Crux
-- ∀ L : Cardinal.{u}, ℵ₀ ≤ L → ∀ e : Matrix L, ∃ r : Idx L, IsCofinal (good e r)

open Set Cardinal Order

universe u

namespace OMA.S_mo_500253

private theorem least_of_nonempty {α : Type*} [LinearOrder α] [WellFoundedLT α]
    {s : Set α} (hs : s.Nonempty) : ∃ a, IsLeast s a := by
  obtain ⟨a, ha, hmin⟩ := wellFounded_lt.has_min s hs
  exact ⟨a, ha, fun b hb => le_of_not_gt (hmin b hb)⟩

private theorem idx_succ_cof {L : Cardinal.{u}} (hL : ℵ₀ ≤ L) :
    Order.cof (Idx (succ L)) = succ L := by
  rw [Ordinal.cof_toType, (isRegular_succ hL).cof_ord]

private theorem idx_Iio_lt {c : Cardinal.{u}} (a : Idx c) : #(Iio a) < c := by
  simpa only [Idx, Cardinal.mk_ord_toType] using
    (Cardinal.mk_Iio_lt a (by simp [Idx]))

private theorem omega_tail_stationary {L : Cardinal.{u}} (hL : ℵ₀ ≤ L)
    (a : Idx (succ L)) : IsStationary (omegaPoints L ∩ Ioi a) := by
  classical
  letI : Nonempty (Idx (succ L)) := ⟨a⟩
  letI : NoMaxOrder (Idx (succ L)) := Cardinal.noMaxOrder (hL.trans (le_succ L))
  letI : OrderBot (Idx (succ L)) := WellFoundedLT.toOrderBot _
  letI := WellFoundedLT.conditionallyCompleteLinearOrderBot (Idx (succ L))
  intro C hC
  have next (b : Idx (succ L)) : ∃ c ∈ C, b < c := by
    obtain ⟨b', hb'⟩ := exists_gt b
    obtain ⟨c, hc, hbc⟩ := hC.isCofinal b'
    exact ⟨c, hc, hb'.trans_le hbc⟩
  choose f hf hfgt using next
  let g : ℕ → Idx (succ L) := Nat.rec (f a) (fun _ b => f b)
  have hg : StrictMono g := strictMono_nat_of_lt_succ (fun n => hfgt (g n))
  have hgC (n : ℕ) : g n ∈ C := by
    cases n with
    | zero => exact hf a
    | succ n => exact hf (g n)
  have hbd : BddAbove (range g) := by
    apply BddAbove.of_not_isCofinal
    intro h
    have hcount : #(range g) ≤ ℵ₀ := by
      simpa using (mk_range_le_lift (f := g))
    have hω : ℵ₀ < Order.cof (Idx (succ L)) := by
      rw [idx_succ_cof hL]
      exact hL.trans_lt (lt_succ L)
    exact hω.not_ge ((Order.cof_le h).trans hcount)
  let x := sSup (range g)
  have hlt (n : ℕ) : g n < x :=
    (hg (Nat.lt_succ_self n)).trans_le (le_csSup hbd (mem_range_self (n + 1)))
  let k (n : ℕ) : Iio x := ⟨g n, hlt n⟩
  have hk : StrictMono k := fun _ _ h => hg h
  have hkcof : IsCofinal (range k) := by
    intro y
    obtain ⟨_, ⟨n, rfl⟩, hyn⟩ :=
      (lt_csSup_iff hbd (range_nonempty g)).1 y.property
    exact ⟨k n, mem_range_self n, hyn.le⟩
  have hcof : Order.cof (Iio x) = ℵ₀ := by
    simpa [Order.cof_nat] using (Order.lift_cof_congr_of_strictMono hk hkcof).symm
  exact ⟨x, ⟨hcof, (hfgt a).trans (hlt 0)⟩,
    hC.csSup_mem (by rintro _ ⟨n, rfl⟩; exact hgC n) (range_nonempty g) hbd⟩

private theorem exists_cofinal_good_row (L : Cardinal.{u}) (hL : ℵ₀ ≤ L) (e : Matrix L) :
    ∃ r : Idx L, IsCofinal (good e r) := by
  classical
  have hreg := isRegular_succ hL
  have hrows : #(Idx L) < succ L := by
    simpa only [Idx, Cardinal.mk_ord_toType] using lt_succ L
  -- For a fixed column, the rows cover the stationary tail of countable-cofinality points.
  have hcover (a : Idx (succ L)) : ∃ r : Idx L, a ∈ good e r := by
    have hω : Order.cof (Idx (succ L)) ≠ ℵ₀ := by
      rw [idx_succ_cof hL]
      exact (hL.trans_lt (lt_succ L)).ne'
    have hι : Cardinal.lift.{u} #(Idx L) < Cardinal.lift.{u} (Order.cof (Idx (succ L))) := by
      simpa only [lift_id, idx_succ_cof hL] using hrows
    have hsubset : omegaPoints L ∩ Ioi a ⊆ ⋃ r, cell e r a := by
      intro x hx
      exact mem_iUnion.2 ⟨e x ⟨a, hx.2⟩, hx.1, hx.2, rfl⟩
    exact (isStationary_iUnion_iff hω hι).1 ((omega_tail_stationary hL a).mono hsubset)
  -- If every row were bounded, regularity would make the union too small to cover all columns.
  by_contra! h
  have hsmall (r : Idx L) : #(good e r) < succ L := by
    obtain ⟨x, hx⟩ := not_isCofinal_iff.1 (h r)
    exact (Cardinal.mk_le_mk_of_subset (t := Iio x) (fun a ha => hx a ha)).trans_lt (idx_Iio_lt x)
  have hall : (⋃ r, good e r) = Set.univ :=
    eq_univ_of_forall fun a => mem_iUnion.2 (hcover a)
  have hlt := (card_iUnion_lt_iff_forall_of_isRegular hreg hrows).2 hsmall
  rw [hall, mk_univ, Cardinal.mk_ord_toType] at hlt
  exact hlt.false

private theorem exists_least_sequence {K L : Cardinal.{u}} (hKL : K ≤ L)
    {s : Set (Idx (succ L))} (hs : IsCofinal s) (hL : ℵ₀ ≤ L) :
    ∃ a : Idx K → Idx (succ L),
      ∀ i, IsLeast {b | b ∈ s ∧ ∀ j < i, a j < b} (a i) := by
  classical
  have hstep (i : Idx K) (f : ∀ j < i, Idx (succ L)) :
      ∃ b, IsLeast {b | b ∈ s ∧ ∀ j (hj : j < i), f j hj < b} b := by
    let g : Iio i → Idx (succ L) := fun j => f j j.property
    have hg : ¬ IsCofinal (range g) := by
      intro h
      have hcof := (Order.cof_le h).trans (mk_range_le (f := g))
      rw [idx_succ_cof hL] at hcof
      exact ((idx_Iio_lt i).trans (hKL.trans_lt (lt_succ L))).not_ge hcof
    obtain ⟨x, hx⟩ := not_isCofinal_iff.1 hg
    obtain ⟨b, hb, hxb⟩ := hs x
    exact least_of_nonempty ⟨b, hb, fun j hj => (hx (g ⟨j, hj⟩) (mem_range_self _)).trans_le hxb⟩
  let step (i : Idx K) (f : ∀ j < i, Idx (succ L)) := (hstep i f).choose
  let a := WellFoundedLT.fix step
  refine ⟨a, fun i => ?_⟩
  rw [show a i = step i (fun j _ => a j) from WellFoundedLT.fix_eq step i]
  exact (hstep i (fun j _ => a j)).choose_spec

private theorem column_eq_of_mem_cell {L : Cardinal.{u}} {e : Matrix L} {r : Idx L}
    {a b x : Idx (succ L)} (ha : x ∈ cell e r a) (hb : x ∈ cell e r b) : a = b := by
  obtain ⟨_, ha, har⟩ := ha
  obtain ⟨_, hb, hbr⟩ := hb
  exact congrArg Subtype.val ((e x).injective (har.trans hbr.symm))

end OMA.S_mo_500253

open OMA.S_mo_500253 in
theorem OMA.solution : type_of% @OMA.S_mo_500253.main := by
  classical
  intro K L hK hKL
  have hL := hK.trans hKL
  constructor
  · refine ⟨fun x => Classical.choice ((Cardinal.le_def _ _).1 ?_)⟩
    simpa only [Idx, Cardinal.mk_ord_toType] using le_of_lt_succ (idx_Iio_lt x)
  intro e
  obtain ⟨r, hr⟩ := least_of_nonempty (s := {b | IsCofinal (good e b)})
    (exists_cofinal_good_row L hL e)
  obtain ⟨a, ha⟩ := exists_least_sequence hKL hr.1 hL
  letI : Nonempty (Idx K) := Cardinal.nonempty_ord_toType (aleph0_pos.trans_le hK).ne'
  obtain ⟨z, hz⟩ := least_of_nonempty (univ_nonempty (α := Idx K))
  have hainj : Function.Injective a :=
    (show StrictMono a from fun i j hij => (ha j).1.2 i hij).injective
  refine ⟨r, a, z, hr, ha, hz, ?_, ?_, ?_⟩
  · intro i
    exact (show IsStationary (cell e r (a i)) from (ha i).1.1).mono subset_union_left
  · intro i j hij
    refine disjoint_left.2 fun x hx hy => ?_
    rcases hx with hx | ⟨hiz, _, hx⟩ <;> rcases hy with hy | ⟨hjz, _, hy⟩
    · exact hij (hainj (column_eq_of_mem_cell hx hy))
    · exact hy i hx
    · exact hx j hy
    · exact hij (hiz.trans hjz.symm)
  · ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      rcases hi with hi | ⟨_, hi, _⟩
      · exact hi.1
      · exact hi
    · intro hx
      by_cases h : ∃ i, x ∈ cell e r (a i)
      · obtain ⟨i, hi⟩ := h
        exact mem_iUnion.2 ⟨i, Or.inl hi⟩
      · exact mem_iUnion.2 ⟨z, Or.inr ⟨rfl, hx, not_exists.1 h⟩⟩
