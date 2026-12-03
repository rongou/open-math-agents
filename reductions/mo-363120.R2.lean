import OMAStatements.S_mo_363120

namespace OMA.R_mo_363120_R2
open OMA.S_mo_363120

def H1 : Prop := ∀ (size : ℕ) (start first : Square size),
  Even start.1.val → Even start.2.val → start.1.val + 4 ≤ start.2.val →
  ((first.1 = start.1 ∧ first.2.val = start.2.val + 1) ∨
   (first.1.val = start.1.val + 1 ∧ first.2 = start.2)) →
  Winning size first {start, first}

def H2 : Prop := ∀ (size : ℕ) (start first : Square size),
  Even start.1.val → Even start.2.val → start.1.val ≤ start.2.val → start.2.val < 2 * size →
  (start.1.val ≠ 2 ∨ start.2.val ≠ 2) →
  first.1.val + 1 = start.1.val → first.2.val + 1 = start.2.val →
  Winning size first {start, first}

private theorem mirror_move {size : ℕ} {first second : Square size}
    (move : Step first second) : Step first.swap second.swap := by
  rcases move with ⟨left, down⟩ | ⟨fixed, up⟩ | ⟨right, fixed⟩
  · exact Or.inl ⟨down, left⟩
  · exact Or.inr (Or.inr ⟨up, fixed⟩)
  · exact Or.inr (Or.inl ⟨fixed, right⟩)

private theorem mirror_win {size : ℕ} {first : Square size} {seen : Finset (Square size)}
    (win : Winning size first seen) : Winning size first.swap (seen.image Prod.swap) := by
  induction win with
  | @step first second seen move fresh replies ih =>
    refine Winning.step (q := second.swap) (mirror_move move) ?_ ?_
    · rintro member
      obtain ⟨point, included, equal⟩ := Finset.mem_image.mp member
      exact fresh ((Prod.swap_injective equal) ▸ included)
    · intro reply legal available
      have reverse : Step second reply.swap := by simpa using mirror_move legal
      have ok : reply.swap ∉ insert second seen := by
        intro member
        have mapped := Finset.mem_image_of_mem Prod.swap member
        apply available
        simpa [Finset.image_insert] using mapped
      simpa [Finset.image_insert] using ih reply.swap reverse ok

theorem right_wall {size : ℕ} (height : ℕ) : ∀ (first : Square size) (seen : Finset (Square size)),
    first.1.val + 1 = 2 * size → first.2.val = height →
    (∀ point ∈ seen, point.1.val = 2 * size → height < point.2.val) →
    (∀ point : Square size, point.1.val = 2 * size → point.2.val = height + 1 → point ∈ seen) →
    Winning size first seen := by
  induction height using Nat.strong_induction_on with
  | h height ih =>
    intro first seen near at_height clear sealed
    let wall : Square size := (⟨2 * size, by omega⟩, first.2)
    have wx : wall.1.val = 2 * size := rfl
    have wy : wall.2.val = height := at_height
    refine Winning.step (q := wall) (Or.inr (Or.inr ⟨by omega, rfl⟩)) ?_ ?_
    · exact fun member => (Nat.lt_irrefl height) (wy ▸ clear wall member wx)
    · intro reply legal available
      rcases legal with ⟨left, down⟩ | ⟨fixed, up⟩ | ⟨right, _⟩
      · apply ih reply.2.val (by omega) reply (insert reply (insert wall seen)) (by omega) rfl
        · intro point member on_wall
          rcases Finset.mem_insert.mp member with eq | member
          · subst point; omega
          · rcases Finset.mem_insert.mp member with eq | member
            · subst point; omega
            · have := clear point member on_wall; omega
        · intro point on_wall above
          have eq : point = wall := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
          simp [eq]
      · have on_wall : reply.1.val = 2 * size := (congrArg Fin.val fixed).trans wx
        exact False.elim (available (Finset.mem_insert_of_mem (sealed reply on_wall (by omega))))
      · have bound := reply.1.isLt
        omega

theorem right_diagonal {size : ℕ} {start first : Square size} (roof : start.1.val = 2 * size)
    (left : first.1.val + 1 = start.1.val) (down : first.2.val + 1 = start.2.val) :
    Winning size first {start, first} := by
  apply right_wall first.2.val first {start, first} (by omega) rfl
  · intro point member on_wall
    simp only [Finset.mem_insert, Finset.mem_singleton] at member
    rcases member with rfl | rfl <;> omega
  · intro point on_wall above
    have eq : point = start := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    simp [eq]

theorem climb {size : ℕ} (remaining : ℕ) : ∀ (anchor first : Square size) (seen : Finset (Square size)),
    2 * size - anchor.2.val = remaining →
    (anchor.2.val = anchor.1.val ∨ anchor.2.val = anchor.1.val + 2) →
    ((first.1 = anchor.1 ∧ first.2.val = anchor.2.val + 1) ∨
      (first.1.val = anchor.1.val + 1 ∧ first.2 = anchor.2)) →
    anchor ∈ seen →
    (∀ point ∈ seen, point = first ∨ (point.2.val ≤ anchor.2.val ∧
      (anchor.2.val = anchor.1.val + 2 → point.1.val < 2 * size))) →
    Winning size first seen := by
  induction remaining using Nat.strong_induction_on with
  | h remaining ih =>
    intro anchor first seen distance gap side marked past
    have bound := anchor.2.isLt
    by_cases roof : anchor.2.val = 2 * size
    · rcases side with ⟨_, up⟩ | ⟨right, fixed⟩
      · have cap := first.2.isLt; omega
      · have cap := first.1.isLt
        have near : first.1.val + 1 = 2 * size := by omega
        have fy := congrArg Fin.val fixed
        apply right_wall first.2.val first seen near rfl
        · intro point member on_wall
          rcases past point member with rfl | ⟨_, open_wall⟩
          · omega
          · have := open_wall (by omega); omega
        · intro point _ above
          have cap := point.2.isLt; omega
    · let next : Square size := (⟨anchor.1.val + 1, by omega⟩, ⟨anchor.2.val + 1, by omega⟩)
      have nx : next.1.val = anchor.1.val + 1 := rfl
      have ny : next.2.val = anchor.2.val + 1 := rfl
      have complete : Step first next := by
        rcases side with ⟨fixed, up⟩ | ⟨right, fixed⟩
        · exact Or.inr (Or.inr ⟨by rw [fixed, nx], Fin.ext (ny.trans up.symm)⟩)
        · exact Or.inr (Or.inl ⟨Fin.ext (nx.trans right.symm), by rw [fixed, ny]⟩)
      have unequal : next ≠ first := by
        intro eq
        have same_x := congrArg (fun point : Square size => point.1.val) eq
        have same_y := congrArg (fun point : Square size => point.2.val) eq
        rcases side with ⟨fixed, _⟩ | ⟨_, fixed⟩ <;> have := congrArg Fin.val fixed <;> omega
      refine Winning.step (q := next) complete ?_ ?_
      · intro included
        rcases past next included with eq | ⟨below, _⟩
        · exact unequal eq
        · omega
      · intro reply legal available
        rcases legal with ⟨left, down⟩ | sides
        · have returned : reply = anchor := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
          exact False.elim (available (returned ▸ Finset.mem_insert_of_mem marked))
        · apply ih (2 * size - next.2.val) (by omega) next reply (insert reply (insert next seen)) rfl
            (by omega) sides (by simp)
          intro point member
          rcases Finset.mem_insert.mp member with eq | member
          · exact Or.inl eq
          · right
            rcases Finset.mem_insert.mp member with rfl | member
            · exact ⟨le_rfl, fun _ => by omega⟩
            · rcases past point member with rfl | ⟨py, open_wall⟩
              · rcases side with ⟨fixed, up⟩ | ⟨right, fixed⟩ <;> have := congrArg Fin.val fixed <;> omega
              · exact ⟨by omega, fun close => open_wall (by omega)⟩

private theorem origin_up {size : ℕ} (big : 4 ≤ 2 * size) (first : Square size) (seen : Finset (Square size))
    (west : first.1.val = 0) (one : first.2.val = 1)
    (footprints : ∀ point ∈ seen, (point.1.val = point.2.val ∧ point.1.val ≤ 2) ∨
      point.1.val + point.2.val = 1) : Winning size first seen := by
  let anchor : Square size := (first.1, ⟨2, by omega⟩)
  have ax : anchor.1.val = 0 := west
  have ay : anchor.2.val = 2 := rfl
  refine Winning.step (q := anchor) (Or.inr (Or.inl ⟨rfl, by omega⟩)) ?_ ?_
  · intro member
    have := footprints anchor member
    omega
  · intro reply legal _
    rcases legal with ⟨left, _⟩ | side
    · omega
    · apply climb (2 * size - anchor.2.val) anchor reply (insert reply (insert anchor seen)) rfl
          (Or.inr (by omega)) side (by simp)
      intro point member
      rcases Finset.mem_insert.mp member with eq | member
      · exact Or.inl eq
      · right
        rcases Finset.mem_insert.mp member with rfl | member
        · exact ⟨le_rfl, fun _ => by omega⟩
        · have := footprints point member
          omega

theorem two_two {size : ℕ} (big : 4 ≤ 2 * size) (start first : Square size)
    (sx : start.1.val = 2) (sy : start.2.val = 2) (fx : first.1.val = 1) (fy : first.2.val = 1) :
    Winning size first {start, first} := by
  let origin : Square size := (⟨0, by omega⟩, ⟨0, by omega⟩)
  have ox : origin.1.val = 0 := rfl
  have oy : origin.2.val = 0 := rfl
  refine Winning.step (q := origin) (Or.inl ⟨by omega, by omega⟩) ?_ ?_
  · intro member
    simp only [Finset.mem_insert, Finset.mem_singleton] at member
    rcases member with eq | eq <;> have := congrArg (fun point : Square size => point.1.val) eq <;> omega
  · intro reply legal _
    have direction : (reply.1.val = 0 ∧ reply.2.val = 1) ∨ (reply.1.val = 1 ∧ reply.2.val = 0) := by
      rcases legal with ⟨left, _⟩ | ⟨fixed, up⟩ | ⟨right, fixed⟩
      · omega
      · exact Or.inl ⟨(congrArg Fin.val fixed).trans ox, by omega⟩
      · exact Or.inr ⟨by omega, (congrArg Fin.val fixed).trans oy⟩
    let seen := insert reply (insert origin ({start, first} : Finset (Square size)))
    have footprints : ∀ point ∈ seen, (point.1.val = point.2.val ∧ point.1.val ≤ 2) ∨
        point.1.val + point.2.val = 1 := by
      intro point member
      simp only [seen, Finset.mem_insert, Finset.mem_singleton] at member
      rcases member with rfl | rfl | rfl | rfl <;> omega
    rcases direction with ⟨west, one⟩ | ⟨one, south⟩
    · exact origin_up big reply seen west one footprints
    · have flipped := origin_up big reply.swap (seen.image Prod.swap) south one (by
        intro point member
        obtain ⟨old, prior, rfl⟩ := Finset.mem_image.mp member
        change (old.2.val = old.1.val ∧ old.2.val ≤ 2) ∨ old.2.val + old.1.val = 1
        have := footprints old prior
        omega)
      simpa [seen, Finset.image_insert] using mirror_win flipped

private theorem oriented (far : H1) (interior : H2) {size : ℕ} (start first : Square size)
    (xeven : Even start.1.val) (yeven : Even start.2.val) (ordered : start.1.val ≤ start.2.val)
    (move : Step start first) : Winning size first {start, first} := by
  rcases move with ⟨left, down⟩ | side
  · by_cases roof : start.2.val = 2 * size
    · have flipped := right_diagonal (start := start.swap) (first := first.swap) roof down left
      simpa [Finset.image_insert] using mirror_win flipped
    · by_cases special : start.1.val = 2 ∧ start.2.val = 2
      · have cap := start.2.isLt
        exact two_two (by omega) start first special.1 special.2 (by omega) (by omega)
      · exact interior size start first xeven yeven ordered (by have := start.2.isLt; omega)
          (by tauto) left down
  · by_cases wide : start.1.val + 4 ≤ start.2.val
    · exact far size start first xeven yeven wide side
    · have close : start.2.val = start.1.val ∨ start.2.val = start.1.val + 2 := by
        obtain ⟨horizontal, hx⟩ := xeven
        obtain ⟨vertical, hy⟩ := yeven
        omega
      apply climb (2 * size - start.2.val) start first {start, first} rfl close side (by simp)
      intro point member
      simp only [Finset.mem_insert, Finset.mem_singleton] at member
      rcases member with rfl | rfl
      · exact Or.inr ⟨le_rfl, fun _ => by have := point.2.isLt; omega⟩
      · exact Or.inl rfl

theorem main : H1 → H2 → type_of% @OMA.S_mo_363120.main := by
  intro far interior size start xeven yeven first move _
  by_cases ordered : start.1.val ≤ start.2.val
  · exact oriented far interior start first xeven yeven ordered move
  · have win := oriented far interior start.swap first.swap yeven xeven (Nat.le_of_not_ge ordered) (mirror_move move)
    simpa [Finset.image_insert] using mirror_win win

end OMA.R_mo_363120_R2
