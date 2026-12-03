import OMAStatements.S_oeis_a023393

/-!
# Disk packings in circles of radii 6 through 12

For each radius, it suffices to construct the conjectured packing and exclude one
additional disk. Any larger packing restricts to a packing with exactly one more disk.
-/

namespace OMA.R_oeis_a023393_R1

open OMA.S_oeis_a023393

private theorem max_of_next_obstruction {r k : ℕ} (attained : Packable r k)
    (obstruction : ¬ Packable r (k + 1)) : a r = k := by
  apply IsGreatest.csSup_eq
  refine ⟨attained, ?_⟩
  intro m hm
  by_contra! h
  obtain ⟨c, inside, separate⟩ := hm
  let embed : Fin (k + 1) → Fin m := fun i => ⟨i.val, by omega⟩
  have inj : Function.Injective embed := by
    intro i j hij
    exact Fin.ext (congrArg (fun z : Fin m => z.val) hij)
  exact obstruction ⟨fun i => c (embed i), fun i => inside (embed i),
    fun i j hij => separate (embed i) (embed j) (fun heq => hij (inj heq))⟩

/-- Construct the seven configurations attaining the proposed counts. -/
def H1 : Prop :=
  ∀ r k : ℕ, (r, k) ∈ ([(6, 27), (7, 38), (8, 50), (9, 64), (10, 80), (11, 98), (12, 118)] :
    List (ℕ × ℕ)) → Packable r k

/-- Exclude one extra disk at each of the seven radii. -/
def H2 : Prop :=
  ∀ r k : ℕ, (r, k) ∈ ([(6, 27), (7, 38), (8, 50), (9, 64), (10, 80), (11, 98), (12, 118)] :
    List (ℕ × ℕ)) → ¬ Packable r (k + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a023393.main := by
  intro lower upper
  exact ⟨max_of_next_obstruction (lower 6 27 (by decide)) (upper 6 27 (by decide)),
    max_of_next_obstruction (lower 7 38 (by decide)) (upper 7 38 (by decide)),
    max_of_next_obstruction (lower 8 50 (by decide)) (upper 8 50 (by decide)),
    max_of_next_obstruction (lower 9 64 (by decide)) (upper 9 64 (by decide)),
    max_of_next_obstruction (lower 10 80 (by decide)) (upper 10 80 (by decide)),
    max_of_next_obstruction (lower 11 98 (by decide)) (upper 11 98 (by decide)),
    max_of_next_obstruction (lower 12 118 (by decide)) (upper 12 118 (by decide))⟩

end OMA.R_oeis_a023393_R1
