import OMAStatements.S_mo_247891
import Mathlib
open OMA.S_mo_247891
private def take {X} (s : ℕ → X) (n) : Word X n := fun i => s i
private def extend {X} {n} (w : Word X n) (i : Fin n) : ℕ → X :=
  fun k => if h : k < n then w ⟨k,h⟩ else w i
private def forward {X Y} (f : Natural X Y) : Causal X Y :=
  ⟨fun s k => f.val (k+1) (take s (k+1)) ⟨k, by omega⟩, by
    intro n s t h i hi
    change f.val (i+1) (take s (i+1)) ⟨i, by omega⟩ =
      f.val (i+1) (take t (i+1)) ⟨i, by omega⟩
    have eq : take s (i+1) = take t (i+1) := by
      funext j
      exact h j (by omega)
    rw [eq]⟩
private def backward {X Y} (g : Causal X Y) : Natural X Y :=
  ⟨fun n w i => g.val (extend w i) i, by
    intro m n h w
    funext i
    apply g.property m
    · intro k hk
      simp [extend, restrict, hk, hk.trans_le h]
    · exact i.2⟩
private theorem back_forward {X Y} (f : Natural X Y) : backward (forward f) = f := by
  apply Subtype.ext
  funext n w i
  change f.val (i+1) (take (extend w i) (i+1)) ⟨i, by omega⟩ = f.val n w i
  have h : i+1 ≤ n := i.2
  have e : take (extend w i) (i+1) = restrict h w := by
    funext j
    simp [take, extend, restrict, j.2.trans_le h]
  rw [e, f.property (i+1) n h w]
  rfl
private theorem forward_back {X Y} (g : Causal X Y) : forward (backward g) = g := by
  apply Subtype.ext
  funext s k
  change g.val (extend (take s (k+1)) ⟨k, by omega⟩) k = g.val s k
  apply g.property (k+1)
  · intro i hi
    simp [extend, take, hi]
  · omega
theorem OMA.solution : type_of% @OMA.S_mo_247891.main := by
  intro X Y
  exact ⟨⟨forward, backward, back_forward, forward_back⟩⟩

