import OMAReductions.R_mo_263889_R1

/-!
The small Witt design in the given ATLAS coordinates.

The two short certificates below have different purposes. Words in the
generators witness transitivity at the first five levels of a stabilizer
chain. A table of 132 masks bounds the orbit of the base hexad from above.
Only invariance, unique completion of one five-set, and some incidences
on the complementary six points need to be checked on the table.
All finite checks are performed by the kernel.
-/

-- Credit: @sashaMSU
namespace SmallWitt
open OMA.S_mo_263889 (mathieu12 IsDesign aut)
open Set

private abbrev X := Fin 12
private abbrev Perm := Equiv.Perm X
private abbrev I := Fin 5
private abbrev pt (i : I) : X := i.castLE (by decide)
private def base : Set X := {0, 1, 2, 3, 4, 8}
private def blocks : Set (Set X) :=
  {b | ∃ σ : ↥mathieu12, (σ : Perm) '' base = b}

private def a : Perm :=
  Equiv.swap 0 3 * Equiv.swap 2 9 * Equiv.swap 4 10 * Equiv.swap 5 11
private def b : Perm :=
  (Equiv.swap 0 7 * Equiv.swap 7 8) * (Equiv.swap 1 2 * Equiv.swap 2 3) *
  (Equiv.swap 4 11 * Equiv.swap 11 10) * (Equiv.swap 5 9 * Equiv.swap 9 6)
private def gen (d : Fin 2) : Perm := if d = 0 then a else b

-- Lookup form of the action, for evaluating words.
private def letters : Array X := #[
  3, 1, 9, 0, 10, 11, 6, 7, 8, 2, 4, 5,
  7, 2, 3, 1, 11, 9, 5, 8, 0, 6, 4, 10]
private def step (d : Fin 2) (x : X) : X := letters[12*d.val+x.val]?.getD 0

set_option maxHeartbeats 1000000 in
private theorem step_eq : ∀ (d : Fin 2) (x : X), step d x = gen d x := by decide +kernel

private def word : List (Fin 2) → Perm
  | [] => 1
  | d :: ds => gen d * word ds

private def run : List (Fin 2) → X → X
  | [], x => x
  | d :: ds, x => step d (run ds x)

private theorem run_eq (ds : List (Fin 2)) (x : X) : run ds x = word ds x := by
  induction ds with
  | nil => rfl
  | cons d ds ih => rw [run, step_eq, ih, word]; rfl

private theorem word_mem (ds : List (Fin 2)) : word ds ∈ mathieu12 := by
  induction ds with
  | nil => exact mathieu12.one_mem
  | cons d ds ih =>
    apply mathieu12.mul_mem _ ih
    change gen d ∈ Subgroup.closure ({a,b} : Set Perm)
    apply Subgroup.subset_closure
    unfold gen
    split <;> simp

-- Row i, column x: a word fixing 0,...,i-1 and sending i to x for x ≥ i.
private def moves : Array (List (Fin 2)) := #[
  [], [1,0],
  [1,1,0], [0],
  [0,1,0,1,1,0,1,1,0], [1,1,0,1,1,0],
  [1,0,1,1,0], [1],
  [1,1], [0,1,1,0],
  [1,0,1,1,0,1,1,0], [0,1,1,0,1,1,0],
  [], [],
  [0,1,0,1,1,0,1,0,1,1,0,1,1,0,1], [1,0,1,0,1,1,0,1,1,0,1,1,0,1,0],
  [1,0,1,1,0,1,1,0,1,0], [1,1,0,1],
  [1,1,0,1,1,0,1,1,0,1,1,0,1,0], [1,0,1,1],
  [0,1,1,0,1,0,1,0,1,0,1,0,1,1,0,1,0], [1,0,1,0,1,0,1,1,0,1,0],
  [1,1,0,1,0,1,1,0,1,0], [0,1,1,0,1,0],
  [], [],
  [], [1,0,1,0,1,0,1,1,0,1,1,0,1,1,0,1,0,1,1,0,1,0,1,1],
  [1,1,0,1,0,1,0,1,0,1,1,0,1,0,1,1,0,1,1,0,1,0,1,0], [0,1,0,1,1,0,1,0,1,1,0],
  [0,1,1,0,1,0,1,0,1,1,0,1,1,0,1,0,1,1,0,1], [1,1,0,1,1,0,1,0,1,0,1,0,1,1,0,1,0,1,1,0],
  [1,0,1,0,1,1,0,1,1], [0,1,1,0,1,1,0,1,1,0,1,0,1,1,0,1,1,0,1,0,1,1,0,1,0],
  [1,0,1,1,0,1,1,0,1,0,1,1,0,1,1,0,1,1], [0,1,1,0,1,0,1,1,0,1,0,1,0,1,1,0,1,0,1,0,1,0],
  [], [],
  [], [],
  [1,1,0,1,1,0,1,0,1], [1,1,0,1,1,0,1,0,1,1,0,1,1,0,1,1,0,1,0,1,0,1,0,1,1,0,1,0,1],
  [1,1,0,1,1,0,1,0,1,1,0,1,0,1,0,1,0,1,1,0,1,0,1,1,0,1,1,0,1,1,0,1,1], [1,0,1,1,0,1,1,0,1,0,1,0,1,0,1,1,0,1,0,1],
  [1,0,1,1,0,1,1,0,1,0,1,1,0,1,0,1,0,1,1,0,1,0,1,1,0,1,1,0,1,1,0,1,1], [1,0,1,1,0,1,1,0,1,0,1,0,1,1],
  [1,0,1,0,1,0,1,0,1,1,0,1,0,1,1,0,1,1,0,1,1,0,1,1], [1,1,0,1,1,0,1,0,1,1,0,1,1,0,1,1,0,1,0,1,0,1,1],
  [], [],
  [], [],
  [], [1,0,1,1,0,1,0,1,1,0,1,0,1,0,1,1,0,1,1,0,1,0,1,0,1,0,1,1,0,1,1,0,1,0,1,1,0,1,0,1],
  [0,1,0,1,1,0,1,1,0,1,0,1,1,0,1,1,0,1,0,1,1,0,1,0,1,0], [0,1,0,1,0,1,0,1,0,1,1,0,1,1,0,1,0,1,0,1,1,0,1,1,0,1,1,0,1,0,1,1,0,1],
  [1,0,1,1,0,1,1,0,1,0,1,1,0,1,0,1,0,1,1,0,1,0,1,1,0,1,1,0,1,1,0,1,0,1,1,0,1,0,1], [0,1,1,0,1,1,0,1,0,1,1,0,1,0,1,0,1,1,0,1,0,1,0,1,1,0],
  [1,1,0,1,0,1,0,1,0,1,0,1,1,0,1,1,0,1,0,1,0,1,1,0,1,0,1,1,0,1,0,1,0,1,0,1,0,1,0], [1,1,0,1,0,1,1,0,1,0,1,0,1,0,1,1,0,1,1,0,1,0,1,0,1,1,0,1,1,0,1,1,0,1,1,0]]
private def route (i : I) (x : X) := moves[12*i.val+x.val]?.getD []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem routes : ∀ (i : I) (x : X), pt i ≤ x →
    run (route i x) (pt i) = x ∧
    ∀ j : I, j < i → run (route i x) (pt j) = pt j := by decide +kernel

-- One bit per point, with bit zero corresponding to point zero.
private abbrev J := Fin 132
private def masks : Array ℕ := #[
  0x11f, 0x70b, 0x88f, 0xd7, 0x2ab, 0x58e, 0x6ca, 0x9ac, 0x3c6, 0x393, 0x176, 0xba1,
  0x16d, 0x9c5, 0xf42, 0xa2d, 0x7c1, 0xb49, 0x3e8, 0x5a9, 0x475, 0x1dc, 0x1f1, 0x4e3,
  0x363, 0x999, 0xe58, 0xab8, 0x92b, 0xdc8, 0x8da, 0x3b4, 0x94e, 0x2e5, 0xd83, 0xc72,
  0xca5, 0x687, 0x533, 0xd26, 0xf84, 0x42f, 0xacc, 0x1ba, 0x595, 0xe34, 0x798, 0x29e,
  0xd1a, 0xa95, 0xb32, 0x61d, 0x559, 0xa1b, 0x56a, 0xb07, 0x953, 0xc17, 0x6ac, 0xe45,
  0x8b3, 0xcc6, 0x237, 0x32e, 0x4cd, 0x63a, 0xc9c, 0x35a, 0x27c, 0x4f8, 0xcaa, 0x2f2,
  0x53c, 0xe0e, 0x24f, 0x2d9, 0xa56, 0x6b1, 0x547, 0x867, 0xa6a, 0xcd1, 0x716, 0xb64,
  0xf11, 0x45e, 0xee, 0x9e2, 0x666, 0xc6c, 0xbd0, 0xbd, 0xdb0, 0x85d, 0x669, 0x653,
  0x83e, 0xac3, 0x725, 0xa71, 0x5e4, 0xd61, 0xe89, 0xb8a, 0x8f4, 0xe23, 0xb1c, 0xee0,
  0x339, 0x978, 0x5d2, 0x1a7, 0xf28, 0x6d4, 0xc4b, 0x770, 0xd0d, 0x935, 0x38d, 0x7b,
  0x4b6, 0xd54, 0x49b, 0x1cb, 0xaa6, 0xe92, 0xc39, 0x996, 0x74c, 0x7a2, 0x355, 0x8e9]
private def bit (j : J) (x : X) : Bool := (masks[j.val]?.getD 0).testBit x.val
private def row (j : J) : Set X := {x | bit j x = true}
private def nextA : Array J := #[
  1, 0, 4, 6, 2, 9, 3, 11, 8, 5, 14, 7,
  17, 18, 10, 15, 21, 12, 13, 25, 26, 16, 29, 30,
  32, 19, 20, 36, 28, 22, 23, 40, 24, 42, 43, 35,
  27, 47, 48, 50, 31, 53, 33, 34, 46, 45, 44, 37,
  38, 58, 39, 51, 52, 41, 56, 63, 54, 65, 49, 68,
  70, 71, 73, 55, 75, 57, 77, 78, 59, 81, 60, 61,
  84, 62, 74, 64, 88, 66, 67, 80, 79, 69, 82, 83,
  72, 95, 97, 87, 76, 99, 100, 102, 92, 94, 93, 85,
  105, 86, 106, 89, 90, 109, 91, 111, 107, 96, 98, 104,
  116, 101, 110, 103, 117, 113, 119, 121, 108, 112, 118, 114,
  125, 115, 122, 123, 124, 120, 126, 129, 130, 127, 128, 131]
private def nextB : Array J := #[
  2, 3, 5, 7, 8, 0, 10, 1, 12, 13, 15, 16,
  4, 19, 20, 6, 22, 23, 24, 9, 27, 28, 11, 31,
  33, 34, 35, 14, 37, 38, 39, 17, 41, 18, 44, 45,
  46, 21, 49, 51, 52, 47, 54, 55, 25, 26, 56, 32,
  57, 29, 59, 30, 60, 61, 62, 64, 36, 66, 67, 69,
  40, 72, 42, 74, 43, 76, 48, 79, 80, 50, 82, 83,
  53, 85, 86, 87, 89, 90, 91, 58, 88, 92, 93, 94,
  81, 96, 63, 98, 68, 65, 101, 103, 84, 70, 71, 104,
  73, 100, 75, 107, 108, 77, 110, 78, 112, 113, 114, 115,
  97, 105, 117, 118, 95, 109, 120, 99, 122, 102, 123, 124,
  106, 126, 127, 111, 128, 121, 125, 116, 119, 130, 131, 129]
private def nextRow (d : Fin 2) (j : J) : J :=
  (if d = 0 then nextA else nextB)[j.val]?.getD 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem moves_rows : ∀ (d : Fin 2) (j : J) (x : X),
    bit (nextRow d j) (step d x) = bit j x := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem first_row : ∀ j : J, (∀ i : I, bit j (pt i) = true) → j = 0 := by
  decide +kernel

-- For each i, the four points in {0,...,4} other than i induce a matching
-- on the six points outside the base hexad.
private def out (x : X) : Bool := decide (5 ≤ x.val ∧ x ≠ 8)
private def matchings : Array X := #[
  0, 1, 2, 3, 4, 11, 10, 9, 8, 7, 6, 5,
  0, 1, 2, 3, 4, 7, 11, 5, 8, 10, 9, 6,
  0, 1, 2, 3, 4, 6, 5, 10, 8, 11, 7, 9,
  0, 1, 2, 3, 4, 9, 7, 6, 8, 5, 11, 10,
  0, 1, 2, 3, 4, 10, 9, 11, 8, 6, 5, 7]
private def mate (i : I) (x : X) : X := matchings[12*i.val+x.val]?.getD 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem pairs : ∀ (j : J) (i : I),
    (∀ k : I, k ≠ i → bit j (pt k) = true) →
    ∀ x : X, out x = true → bit j x = true →
      bit j (mate i x) = true ∧
      ∀ y : X, out y = true → bit j y = true → y ≠ x → y = mate i x := by
  decide +kernel

private theorem mate_spec : ∀ (i : I) (x : X), out x = true →
    out (mate i x) = true ∧ mate i x ≠ x := by decide +kernel

private def walk (x : X) := mate 3 (mate 4 (mate 1 (mate 0 x)))

private theorem unique_fixed : ∀ x : X, out x = true → (walk x = x ↔ x = 5) := by
  decide +kernel

private theorem mates_cover : ∀ x : X, out x = true → x = 5 ∨ ∃ i : I, mate i 5 = x := by
  decide +kernel

-- Matching an arbitrary injection one point at a time proves five-transitivity.
private theorem align (v : I → X) (hv : Function.Injective v) :
    ∃ g : Perm, g ∈ mathieu12 ∧ ∀ i : I, g (pt i) = v i := by
  have aux (n : ℕ) (hn : n ≤ 5) :
      ∃ g : Perm, g ∈ mathieu12 ∧ ∀ i : I, i.val < n → g (pt i) = v i := by
    induction n with
    | zero => exact ⟨1, mathieu12.one_mem, fun i h => by omega⟩
    | succ n ih =>
      obtain ⟨g, hg, prev⟩ := ih (by omega)
      let i : I := ⟨n, hn⟩
      let x : X := g.symm (v i)
      have gx : g x = v i := g.apply_symm_apply _
      have hix : pt i ≤ x := by
        by_contra! h
        have hx : x.val < n := h
        let j : I := ⟨x.val, by omega⟩
        have hji : j = i := hv ((prev j hx).symm.trans gx)
        exact (ne_of_lt hx) (congrArg Fin.val hji)
      obtain ⟨hit, keep⟩ := routes i x hix
      refine ⟨g * word (route i x), mathieu12.mul_mem hg (word_mem _), ?_⟩
      intro j hj
      rw [Equiv.Perm.mul_apply, ← run_eq]
      by_cases hjn : j.val < n
      · rw [keep j hjn, prev j hjn]
      · have : j = i := Fin.ext (by change j.val = n; omega)
        rw [this, hit, gx]
  obtain ⟨g, hg, h⟩ := aux 5 le_rfl
  exact ⟨g, hg, fun i => h i i.isLt⟩

private theorem fixed_in_base (i : I) : pt i ∈ base := by
  simp only [base, mem_insert_iff, mem_singleton_iff]
  revert i
  decide

private theorem base_row : row 0 = base := by
  ext x
  simp only [row, mem_ofPred_eq, base, mem_insert_iff, mem_singleton_iff]
  revert x
  decide +kernel

-- On a finite family of sets, mapping the family into itself suffices.
private theorem auto_of_maps (C : Set (Set X)) (g : Perm)
    (h : ∀ s ∈ C, g '' s ∈ C) : g ∈ aut C := by
  change (fun s => g '' s) '' C = C
  have inj : Function.Injective (fun s => g '' s) := Set.image_injective.mpr g.injective
  apply Set.Finite.eq_of_subset_of_encard_le (Set.toFinite _)
  · rintro _ ⟨s, hs, rfl⟩
    exact h s hs
  · exact (inj.injOn.encard_image).ge

private theorem maps {C : Set (Set X)} {g : Perm} (hg : g ∈ aut C)
    {s : Set X} (hs : s ∈ C) : g '' s ∈ C := by
  change (fun s => g '' s) '' C = C at hg
  exact hg ▸ (show g '' s ∈ (fun t => g '' t) '' C from ⟨s, hs, rfl⟩)

private theorem image_mul (g h : Perm) (s : Set X) :
    (g * h) '' s = g '' (h '' s) := by
  rw [Set.image_image]
  rfl

private theorem acts : mathieu12 ≤ aut blocks := by
  intro g hg
  apply auto_of_maps
  rintro _ ⟨h, rfl⟩
  exact ⟨⟨g * (h : Perm), mathieu12.mul_mem hg h.property⟩, image_mul _ _ _⟩

private theorem base_block : base ∈ blocks :=
  ⟨1, Set.image_id _⟩

private theorem table_action : mathieu12 ≤ aut (Set.range row) := by
  have move (d : Fin 2) : gen d ∈ aut (Set.range row) := by
    apply auto_of_maps
    rintro _ ⟨j, rfl⟩
    refine ⟨nextRow d j, ?_⟩
    ext y
    obtain ⟨x, rfl⟩ := (gen d).surjective y
    rw [(gen d).injective.mem_set_image]
    change bit (nextRow d j) (gen d x) = true ↔ bit j x = true
    rw [← step_eq, moves_rows]
  change Subgroup.closure ({a,b} : Set Perm) ≤ _
  rw [Subgroup.closure_le]
  intro g hg
  rcases hg with rfl | hg
  · exact move 0
  · rw [Set.mem_singleton_iff] at hg
    rw [hg]
    exact move 1

private theorem in_table {s : Set X} (hs : s ∈ blocks) : ∃ j, row j = s := by
  obtain ⟨g, rfl⟩ := hs
  exact maps (table_action g.property) (show base ∈ Set.range row from ⟨0, base_row⟩)

private theorem base_unique {s : Set X} (hs : s ∈ blocks)
    (h : ∀ i : I, pt i ∈ s) : s = base := by
  obtain ⟨j, rfl⟩ := in_table hs
  rw [first_row j h, base_row]
private theorem transport_unique {s : Set X} (hs : s ∈ blocks)
    {g : Perm} (hg : g ∈ mathieu12) (h : ∀ i : I, g (pt i) ∈ s) :
    s = g '' base := by
  have hpre : g.symm '' s ∈ blocks := maps (acts (mathieu12.inv_mem hg)) hs
  have heq := base_unique hpre (fun i => ⟨g (pt i), h i, g.symm_apply_apply _⟩)
  rw [← heq, Set.image_image]
  simp

private theorem completion (s : Set X) (hs : s.encard = 5) :
    ∃! b, b ∈ blocks ∧ s ⊆ b := by
  obtain ⟨e⟩ := Finite.card_eq.mp (show Nat.card I = Nat.card ↥s by
    rw [Nat.card_coe_set_eq, Set.ncard_def, hs]
    simp [I])
  obtain ⟨g, hg, h⟩ := align (fun i => (e i : X)) (Subtype.val_injective.comp e.injective)
  refine ⟨g '' base, ⟨maps (acts hg) base_block, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
    exact ⟨pt i, fixed_in_base i, (h i).trans (congrArg Subtype.val hi)⟩
  · rintro b ⟨hb, hsb⟩
    apply transport_unique hb hg
    intro i
    rw [h]
    exact hsb (e i).property

private theorem pt_inj : Function.Injective pt :=
  fun _ _ h => Fin.ext (congrArg (fun x : X => x.val) h)

-- To reach a given flag, first move the distinguished point inside
-- the base block and then transport the whole block.
private theorem reach {s : Set X} (hs : s ∈ blocks) {x : X} (hx : x ∈ s) :
    ∃ g : Perm, g ∈ mathieu12 ∧ g 0 = x ∧ g '' base = s := by
  obtain ⟨σ, rfl⟩ := hs
  obtain ⟨u, hu, rfl⟩ := hx
  let t := Equiv.swap (0 : X) u
  obtain ⟨g, hg, h⟩ := align (fun i => t (pt i)) (t.injective.comp pt_inj)
  have h0 : g 0 = u := (h 0).trans (Equiv.swap_apply_left _ _)
  have stab : base = g '' base := by
    apply transport_unique base_block hg
    intro i
    rw [h]
    simp only [t, Equiv.swap_apply_def]
    split_ifs
    · exact hu
    · exact fixed_in_base 0
    · exact fixed_in_base i
  refine ⟨(σ : Perm) * g, mathieu12.mul_mem σ.property hg, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, h0]
  · rw [image_mul, ← stab]

private theorem design : IsDesign blocks := by
  refine ⟨?_, ?_, completion, ?_⟩
  · norm_num [X, ENat.card_eq_coe_fintype_card]
  · rintro _ ⟨σ, rfl⟩
    rw [(σ : Perm).injective.injOn.encard_image]
    have he : base = ↑({0, 1, 2, 3, 4, 8} : Finset X) := by simp [base]
    rw [he, Set.encard_coe_eq_coe_finsetCard]
    decide
  · intro b hb x hx c hc y hy
    obtain ⟨g, hg, gx, gb⟩ := reach hb hx
    obtain ⟨f, hf, fy, fc⟩ := reach hc hy
    refine ⟨f * g⁻¹, acts (mathieu12.mul_mem hf (mathieu12.inv_mem hg)), ?_, ?_⟩
    · rw [← gx, ← Equiv.Perm.mul_apply, mul_assoc, inv_mul_cancel, mul_one, fy]
    · rw [← gb, ← image_mul, mul_assoc, inv_mul_cancel, mul_one, fc]
private theorem outside (x : X) : out x = true ↔ x ∉ base := by
  simp only [base, mem_insert_iff, mem_singleton_iff]
  revert x
  decide

private theorem matching {s : Set X} (hs : s ∈ blocks) (i : I)
    (h : ∀ k : I, k ≠ i → pt k ∈ s) (x : X) (hx : out x = true) (hxs : x ∈ s) :
    mate i x ∈ s ∧
    ∀ y : X, out y = true → y ∈ s → y ≠ x → y = mate i x := by
  obtain ⟨j, rfl⟩ := in_table hs
  exact pairs j i h x hx hxs

-- A pointwise stabilizer of the first five points has to respect
-- each of the five matchings, including their labels.
private theorem rigid {g : Perm} (hg : g ∈ aut blocks)
    (fix : ∀ i : I, g (pt i) = pt i) : g = 1 := by
  have hb : g '' base = base := base_unique (maps hg base_block)
    (fun i => ⟨pt i, fixed_in_base i, fix i⟩)
  have hout (x : X) (hx : out x = true) : out (g x) = true := by
    apply (outside _).mpr
    rw [← hb, g.injective.mem_set_image]
    exact (outside x).mp hx
  have comm (i : I) (x : X) (hx : out x = true) :
      g (mate i x) = mate i (g x) := by
    let t := Equiv.swap (pt i) x
    obtain ⟨f, hf, h⟩ := align (fun k => t (pt k)) (t.injective.comp pt_inj)
    let s := f '' base
    have hs : s ∈ blocks := maps (acts hf) base_block
    have hxs : x ∈ s := ⟨pt i, fixed_in_base i, (h i).trans (Equiv.swap_apply_left _ _)⟩
    have h4 (k : I) (hk : k ≠ i) : pt k ∈ s := by
      have hkx : pt k ≠ x := fun he => (outside x).mp hx (he ▸ fixed_in_base k)
      exact ⟨pt k, fixed_in_base k, (h k).trans
        (Equiv.swap_apply_of_ne_of_ne (pt_inj.ne hk) hkx)⟩
    have hm := (matching hs i h4 x hx hxs).1
    have h4' (k : I) (hk : k ≠ i) : pt k ∈ g '' s := ⟨pt k, h4 k hk, fix k⟩
    exact (matching (maps hg hs) i h4' (g x) (hout x hx) ⟨x, hxs, rfl⟩).2
      _ (hout _ (mate_spec i x hx).1) ⟨_, hm, rfl⟩ (g.injective.ne (mate_spec i x hx).2)
  have h5 : g 5 = 5 := by
    apply (unique_fixed (g 5) (hout 5 (by decide))).mp
    unfold walk
    rw [← comm 0 5 (by decide), ← comm 1 _ (by decide), ← comm 4 _ (by decide),
        ← comm 3 _ (by decide)]
    exact congrArg g ((unique_fixed 5 (by decide)).mpr rfl)
  have allout (x : X) (hx : out x = true) : g x = x := by
    rcases mates_cover x hx with rfl | ⟨i, rfl⟩
    · exact h5
    · rw [comm i 5 (by decide), h5]
  have cases_base (x : X) (hx : x ∈ base) : x = 8 ∨ ∃ i : I, pt i = x := by
    simp only [base, mem_insert_iff, mem_singleton_iff] at hx
    revert x
    decide
  apply Equiv.ext
  intro x
  change g x = x
  by_cases hx : x ∈ base
  · rcases cases_base x hx with rfl | ⟨i, rfl⟩
    · have h8 : g 8 ∈ base := hb ▸ (show g 8 ∈ g '' base from ⟨8, hx, rfl⟩)
      rcases cases_base (g 8) h8 with e | ⟨i, hi⟩
      · exact e
      · exact hi.symm.trans (g.injective ((fix i).trans hi))
    · exact fix i
  · exact allout x ((outside x).mpr hx)

private theorem full : aut blocks = mathieu12 := by
  refine le_antisymm ?_ acts
  intro f hf
  obtain ⟨g, hg, h⟩ := align (fun i => f (pt i)) (f.injective.comp pt_inj)
  have hgf : g⁻¹ * f = 1 := by
    apply rigid ((aut blocks).mul_mem ((aut blocks).inv_mem (acts hg)) hf)
    intro i
    rw [Equiv.Perm.mul_apply, ← h]
    exact g.symm_apply_apply _
  rw [inv_mul_eq_one.mp hgf] at hg
  exact hg

end SmallWitt

theorem OMA.solution : OMA.R_mo_263889_R1.H3 := by
  exact ⟨SmallWitt.design, SmallWitt.full⟩
