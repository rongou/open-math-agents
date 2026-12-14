import OMAStatements.S_mo_212760

open OMA.S_mo_212760

private def t {n : ℕ} (f : Cube n → ZMod 2) (I : Cube n) :=
  ∑ J ∈ I.powerset, f J

private theorem invert {n : ℕ} (I : Cube n) (f : Cube n → ZMod 2) :
    t (t f) I = f I := by
  classical
  induction I using Finset.induction_on generalizing f with
  | empty => simp [t]
  | @insert a I ha ih =>
    rw [t, Finset.sum_powerset_insert ha]
    have hsplit : ∀ J ∈ I.powerset, t f (insert a J) =
        t f J + t (fun K => f (insert a K)) J := by
      intro J hJ
      exact Finset.sum_powerset_insert (fun h => ha (Finset.mem_powerset.mp hJ h)) f
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    change t (t f) I +
      (t (t f) I + t (t (fun K => f (insert a K))) I) = _
    rw [ih, ih, ← add_assoc]
    have htwo : ∀ z : ZMod 2, z + z = 0 := by decide
    rw [htwo, zero_add]

private theorem groupFibers {n m : ℕ} (p : Cube n → Cube m) (s : Cube m → ZMod 2)
    (I : Cube n) : ∑ y : Cube m, fiberParity p I y * s y = t (s ∘ p) I := by
  classical
  unfold fiberParity t
  simp_rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp [Function.comp_def]

theorem OMA.solution : type_of% @OMA.S_mo_212760.main := by
  intro n m d p s
  simp_rw [groupFibers]
  constructor
  · rintro ⟨a, ha, he⟩ I hI
    have eqf : s ∘ p = t a := funext he
    rw [eqf, invert]
    exact ha I hI
  · intro h
    exact ⟨t (s ∘ p), h, fun I => (invert I (s ∘ p)).symm⟩
