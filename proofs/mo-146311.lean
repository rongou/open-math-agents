import OMAStatements.S_mo_146311

open OMA.S_mo_146311

private lemma sympForm_zero_left (g : ℕ) (y : Fin (2 * g) → ℤ) :
    sympForm g (fun _ => 0) y = 0 := by
  unfold sympForm
  simp

private lemma dehnTwistAction_zero (g : ℕ) (s : ℤ) (c : Fin (2 * g) → ℤ) :
    dehnTwistAction g s c (fun _ => 0) = fun _ => 0 := by
  ext k
  simp [dehnTwistAction, sympForm_zero_left]

private lemma applyTwists_zero (g : ℕ) (twists : List (ℤ × (Fin (2 * g) → ℤ))) :
    applyTwists g twists (fun _ => 0) = fun _ => 0 := by
  induction twists with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨s, c⟩
    simp only [applyTwists, dehnTwistAction_zero, ih]

private lemma sympForm_dehnTwist (g : ℕ) (s : ℤ) (c x y : Fin (2 * g) → ℤ) :
    sympForm g (dehnTwistAction g s c x) (dehnTwistAction g s c y) = sympForm g x y := by
  unfold sympForm dehnTwistAction
  have hterm : ∀ i : Fin g,
      (x ⟨2 * i.val, by omega⟩ + s * sympForm g x c * c ⟨2 * i.val, by omega⟩) *
        (y ⟨2 * i.val + 1, by omega⟩ + s * sympForm g y c * c ⟨2 * i.val + 1, by omega⟩) -
      (x ⟨2 * i.val + 1, by omega⟩ + s * sympForm g x c * c ⟨2 * i.val + 1, by omega⟩) *
        (y ⟨2 * i.val, by omega⟩ + s * sympForm g y c * c ⟨2 * i.val, by omega⟩) =
      (x ⟨2 * i.val, by omega⟩ * y ⟨2 * i.val + 1, by omega⟩ -
       x ⟨2 * i.val + 1, by omega⟩ * y ⟨2 * i.val, by omega⟩) +
      s * sympForm g y c *
        (x ⟨2 * i.val, by omega⟩ * c ⟨2 * i.val + 1, by omega⟩ -
         x ⟨2 * i.val + 1, by omega⟩ * c ⟨2 * i.val, by omega⟩) -
      s * sympForm g x c *
        (y ⟨2 * i.val, by omega⟩ * c ⟨2 * i.val + 1, by omega⟩ -
         y ⟨2 * i.val + 1, by omega⟩ * c ⟨2 * i.val, by omega⟩) := by
    intro i
    ring
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  change sympForm g x y + s * sympForm g y c * sympForm g x c -
    s * sympForm g x c * sympForm g y c = sympForm g x y
  ring

theorem OMA.solution : type_of% @OMA.S_mo_146311.main := by
  intro g hg
  refine ⟨fun s c x y => sympForm_dehnTwist g s c x y, ?_⟩
  refine ⟨fun _ => 0, fun k => if k.val = 0 then 1 else 0, ?_, ?_⟩
  · intro h
    have h0 := congr_fun h ⟨0, by omega⟩
    simp at h0
  · intro twists h
    rw [applyTwists_zero] at h
    have h0 := congr_fun h ⟨0, by omega⟩
    simp at h0
