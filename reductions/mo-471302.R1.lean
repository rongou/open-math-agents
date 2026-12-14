import OMAStatements.S_mo_471302

-- Credit: @bigdegenenergy

namespace OMA.R_mo_471302_R1

open OMA.S_mo_471302 (Cell Opening HasLine turn vacantInOpening stonesAfter CanForceWin)

/-- If the mover can extend three consecutive stones to an open four and the
opponent cannot win in one move, the mover can force a win. The offsets are
relative to the first stone of the three; offset 3 is the extension. -/
def H1 : Prop :=
  ∀ (opening : Opening) (first : Bool),
    (∀ c : Cell, vacantInOpening opening c →
      ¬ HasLine 5 (insert c (opening (!first) : Set Cell))) →
    (∃ (start : Cell) (dx dy : ℤ),
      ((dx = 1 ∧ (dy = -1 ∨ dy = 0 ∨ dy = 1)) ∨ (dx = 0 ∧ dy = 1)) ∧
      let p := fun j : ℤ => (start.1 + j * dx, start.2 + j * dy)
      (∀ j : Fin 3, p (j.val : ℤ) ∈ opening first) ∧
        vacantInOpening opening (p (-1)) ∧ vacantInOpening opening (p 3) ∧
        vacantInOpening opening (p 4)) →
    CanForceWin 5 opening first first

/-- The five-in-a-row remainder: admissible openings without a safe open-four
extension of this form. -/
def H2 : Prop :=
  ∀ (opening : Opening) (first : Bool),
    Disjoint (opening false) (opening true) →
    (∀ player : Bool, ¬ HasLine 5 (opening player : Set Cell)) →
    ¬ ((∀ c : Cell, vacantInOpening opening c →
          ¬ HasLine 5 (insert c (opening (!first) : Set Cell))) ∧
        (∃ (start : Cell) (dx dy : ℤ),
          ((dx = 1 ∧ (dy = -1 ∨ dy = 0 ∨ dy = 1)) ∨ (dx = 0 ∧ dy = 1)) ∧
          let p := fun j : ℤ => (start.1 + j * dx, start.2 + j * dy)
          (∀ j : Fin 3, p (j.val : ℤ) ∈ opening first) ∧
            vacantInOpening opening (p (-1)) ∧ vacantInOpening opening (p 3) ∧
            vacantInOpening opening (p 4))) →
    ∃ player : Bool, CanForceWin 5 opening first player

/-- The separate empty-board six-in-a-row remainder. -/
def H3 : Prop :=
  ∀ player : Bool, ¬ CanForceWin 6 (fun _ => ∅) false player

lemma fresh_cell (opening : Opening) (history : List Cell) :
    ∃ c, vacantInOpening opening c ∧ c ∉ history := by
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset
    (opening false ∪ opening true ∪ history.toFinset)
  have h : c ∉ opening false ∧ c ∉ opening true ∧ c ∉ history := by
    simpa only [Finset.mem_union, List.mem_toFinset, not_or, and_assoc] using hc
  refine ⟨c, ?_, h.2.2⟩
  intro player
  cases player
  · exact h.1
  · exact h.2.1

private theorem line_of_interval {stones : Set Cell} (start : Cell) (dx dy a : ℤ)
    (hdir : (dx = 1 ∧ (dy = -1 ∨ dy = 0 ∨ dy = 1)) ∨ (dx = 0 ∧ dy = 1))
    (h : ∀ t : ℤ, a ≤ t → t < a + 5 → (start.1 + t * dx, start.2 + t * dy) ∈ stones) :
    HasLine 5 stones := by
  refine ⟨(start.1 + a * dx, start.2 + a * dy), dx, dy, hdir, ?_⟩
  intro j
  have hj : (j.val : ℤ) < 5 := by exact_mod_cast j.isLt
  change (start.1 + a * dx + (j.val : ℤ) * dx,
    start.2 + a * dy + (j.val : ℤ) * dy) ∈ stones
  rw [show start.1 + a * dx + (j.val : ℤ) * dx = start.1 + (a + j.val) * dx by ring,
      show start.2 + a * dy + (j.val : ℤ) * dy = start.2 + (a + j.val) * dy by ring]
  exact h (a + j.val) (by omega) (by omega)

private theorem line_mono {k : ℕ} {s t : Set Cell} (hst : s ⊆ t) (hs : HasLine k s) :
    HasLine k t := by
  obtain ⟨start, dx, dy, hdir, h⟩ := hs
  exact ⟨start, dx, dy, hdir, fun j => hst (h j)⟩

private theorem open_three_wins : H1 := by
  classical
  intro opening first hsafe hfork
  obtain ⟨start, dx, dy, hdir, hstones, hleft, hthree, hright⟩ := hfork
  let p := fun j : ℤ => (start.1 + j * dx, start.2 + j * dy)
  change (∀ j : Fin 3, p (j.val : ℤ) ∈ opening first) at hstones
  change vacantInOpening opening (p (-1)) at hleft
  change vacantInOpening opening (p 3) at hthree
  change vacantInOpening opening (p 4) at hright
  have hp : Function.Injective p := by
    intro a b hab
    rcases hdir with ⟨hx, _⟩ | ⟨_, hy⟩
    · have he := congrArg Prod.fst hab
      change start.1 + a * dx = start.1 + b * dx at he
      simpa [hx] using he
    · have he := congrArg Prod.snd hab
      change start.2 + a * dy = start.2 + b * dy at he
      simpa [hy] using he
  let fallback := fun history => (fresh_cell opening history).choose
  have hfallback (history : List Cell) :
      vacantInOpening opening (fallback history) ∧ fallback history ∉ history :=
    (fresh_cell opening history).choose_spec
  let strategy : List Cell → Cell := fun history =>
    if history = [] then p 3
    else if p (-1) ∉ history then p (-1)
    else if p 4 ∉ history then p 4
    else fallback history
  refine ⟨strategy, ?_, ?_⟩
  · intro history _ _ _
    by_cases he : history = []
    · subst history
      simp [strategy, hthree]
    · by_cases hl : p (-1) ∈ history
      · by_cases hr : p 4 ∈ history
        · simpa [strategy, he, hl, hr] using hfallback history
        · simp [strategy, he, hl, hr, hright]
      · simp [strategy, he, hl, hleft]
  intro moves _ hv follows
  have hmove0 := follows 0 (by simp [turn])
  change moves 0 = strategy [] at hmove0
  have hmove0' : moves 0 = p 3 := by simpa [strategy] using hmove0
  have hmove2 := follows 2 (by simp [turn])
  change moves 2 = strategy [moves 0, moves 1] at hmove2
  have hl0 : p (-1) ≠ moves 0 := by
    intro he
    have := hp (he.trans hmove0')
    omega
  have hr0 : p 4 ≠ moves 0 := by
    intro he
    have := hp (he.trans hmove0')
    omega
  have hend : moves 2 = p (-1) ∨ moves 2 = p 4 := by
    by_cases hl1 : p (-1) = moves 1
    · have hr1 : p 4 ≠ moves 1 := by
        intro he
        have := hp (he.trans hl1.symm)
        omega
      exact Or.inr (by simpa [strategy, hl0, hl1, hr0, hr1] using hmove2)
    · exact Or.inl (by simpa [strategy, hl0, hl1] using hmove2)
  refine ⟨3, ?_, ?_⟩
  · have h0 : p 0 ∈ stonesAfter opening first moves 3 first :=
      Or.inl (hstones (0 : Fin 3))
    have h1 : p 1 ∈ stonesAfter opening first moves 3 first :=
      Or.inl (hstones (1 : Fin 3))
    have h2 : p 2 ∈ stonesAfter opening first moves 3 first :=
      Or.inl (hstones (2 : Fin 3))
    have h3 : p 3 ∈ stonesAfter opening first moves 3 first :=
      Or.inr ⟨0, by decide, by simp [turn], hmove0'⟩
    have hlast : moves 2 ∈ stonesAfter opening first moves 3 first :=
      Or.inr ⟨2, by decide, by simp [turn], rfl⟩
    rcases hend with hl | hr
    · apply line_of_interval start dx dy (-1) hdir
      intro t ht ht'
      change p t ∈ stonesAfter opening first moves 3 first
      interval_cases t
      · simpa only [hl] using hlast
      · exact h0
      · exact h1
      · exact h2
      · exact h3
    · apply line_of_interval start dx dy 0 hdir
      intro t ht ht'
      change p t ∈ stonesAfter opening first moves 3 first
      interval_cases t
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · simpa only [hr] using hlast
  · intro m hm hw
    apply hsafe (moves 1) (hv 1)
    apply line_mono _ hw
    intro c hc
    rcases hc with hc | ⟨i, hi, hturn, rfl⟩
    · exact Set.mem_insert_of_mem _ hc
    · have hi' : i = 1 := by
        have hne : i ≠ 0 := by
          rintro rfl
          cases first <;> simp [turn] at hturn
        omega
      subst i
      exact Set.mem_insert _ _

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_471302.main := by
  classical
  intro h1 h2 h3
  refine ⟨?_, h3⟩
  intro opening first hdisj hno
  by_cases hf :
      (∀ c : Cell, vacantInOpening opening c →
        ¬ HasLine 5 (insert c (opening (!first) : Set Cell))) ∧
      (∃ (start : Cell) (dx dy : ℤ),
        ((dx = 1 ∧ (dy = -1 ∨ dy = 0 ∨ dy = 1)) ∨ (dx = 0 ∧ dy = 1)) ∧
        let p := fun j : ℤ => (start.1 + j * dx, start.2 + j * dy)
        (∀ j : Fin 3, p (j.val : ℤ) ∈ opening first) ∧
          vacantInOpening opening (p (-1)) ∧ vacantInOpening opening (p 3) ∧
          vacantInOpening opening (p 4))
  · exact ⟨first, h1 opening first hf.1 hf.2⟩
  · exact h2 opening first hdisj hno hf

end OMA.R_mo_471302_R1
