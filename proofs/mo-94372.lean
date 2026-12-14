import OMAStatements.S_mo_94372
import Mathlib
open OMA.S_mo_94372
private abbrev aa (n : ℕ) : Alg n := ⟨Bool, fun x _ => decide (∀ j, x j = true)⟩
private abbrev pp (n : ℕ) : Alg n := ⟨Unit, fun _ _ => ()⟩
private abbrev ee (n : ℕ) : Alg n := ⟨Empty, fun x i => x i⟩
theorem OMA.solution : type_of% @OMA.S_mo_94372.main := by
  intro n hn c
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  letI : Nonempty (Fin n) := ⟨i⟩
  have hij : i ≠ j := by simp [i, j]
  refine ⟨aa n, pp n, ee n, fun _ => (), fun _ => true, fun _ => false, ?_, ?_, ?_, ?_, inferInstance, ⟨()⟩, inferInstance, ?_, ?_, ?_, ?_, rfl⟩
  · intro x s t
    simp only [aa, decide_eq_true_eq]; congr 1; exact propext forall_comm
  · intro x s t; rfl
  · intro x s t; rfl
  · exact Function.bijective_id
  · intro x s; simp [aa]
  · intro x s; simp [aa]
  · intro x y; simp
  · refine ⟨fun _ x s t => rfl, ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨y, Subsingleton.elim _ _⟩⟩, fun _ _ => rfl, ?_⟩
    intro B _ hB f hf
    let v : Fin n → Bool := fun k => decide (k = i)
    have hv : ¬ ∀ k, v k = true := by intro h; simpa [v, Ne.symm hij] using h j
    have eqv : (fun k => f (v k)) = (fun _ : Fin n => f false) := by
      apply hB.1
      funext s
      rw [← hf v s, ← hf (fun _ => false) s]
      simp [aa, hv]
    have eqf : f true = f false := by simpa [v] using congrFun eqv i
    refine ⟨fun _ => f false, ⟨?_, ?_⟩, ?_⟩
    · intro x s
      simpa [aa] using hf (fun _ => false) s
    · funext x; cases x <;> simp [eqf]
    · intro g hg; funext x; cases x; exact congrFun hg.2 false

