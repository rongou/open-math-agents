import OMAStatements.S_mo_90860

open OMA.S_mo_90860
open FirstOrder FirstOrder.Language

namespace OMA.P_mo_90860

def z (M : Type) [L.Structure M] : M :=
  Structure.funMap (L := L) (Sum.inl ⟨rfl⟩ : L.Functions 0) Fin.elim0

def p {M : Type} [L.Structure M] (a b : M) : M :=
  Structure.funMap (L := L) (Sum.inr ⟨rfl⟩ : L.Functions 2) ![a, b]

def m (M : Type) [L.Structure M] (x : M) : ℕ → M
  | 0 => z M
  | k + 1 => p (m M x k) x

lemma realize_zero {M : Type} [L.Structure M] {β : Type} (v : β → M) :
    (zero : L.Term β).realize v = z M := by
  simp only [zero, Term.realize, z]
  congr
  funext i
  exact Fin.elim0 i

lemma realize_add {M : Type} [L.Structure M] {β : Type} (s t : L.Term β) (v : β → M) :
    (add s t).realize v = p (s.realize v) (t.realize v) := by
  simp only [add, Term.realize, p]
  congr
  funext i
  fin_cases i <;> rfl

lemma realize_multiple {M : Type} [L.Structure M] {β : Type} (n : ℕ) (x : L.Term β)
    (v : β → M) : (multiple n x).realize v = m M (x.realize v) n := by
  induction n with
  | zero => simp only [multiple, m, realize_zero]
  | succ k ih => simp only [multiple, m, realize_add, ih]

lemma snoc_eq {M : Type} (x : M) : Fin.snoc (α := fun _ => M) (default : Fin 0 → M) x 0 = x := rfl

lemma realize_close {M : Type} [L.Structure M] (s t : L.Term (Empty ⊕ Fin 1)) :
    M ⊨ close s t ↔ ∀ x : M, s.realize (Sum.elim default (Fin.snoc default x))
      = t.realize (Sum.elim default (Fin.snoc default x)) := by
  unfold close Sentence.Realize Formula.Realize
  rw [BoundedFormula.realize_all]
  rfl

lemma realize_exponent {M : Type} [L.Structure M] (n : ℕ) :
    M ⊨ exponent n ↔ ∀ x : M, m M x n = z M := by
  unfold exponent
  rw [realize_close]
  simp only [realize_multiple, realize_zero, Term.realize, Sum.elim_inr, snoc_eq]

lemma realize_identity {M : Type} [L.Structure M] :
    M ⊨ identity ↔ ∀ x : M, p (z M) x = x := by
  unfold identity
  rw [realize_close]
  simp only [realize_add, realize_zero, Term.realize, Sum.elim_inr, snoc_eq]

lemma realize_triviality {M : Type} [L.Structure M] :
    M ⊨ triviality ↔ ∀ x : M, x = z M := by
  unfold triviality
  rw [realize_close]
  simp only [realize_zero, Term.realize, Sum.elim_inr, snoc_eq]

def str (M : Type) [Zero M] [Add M] : L.Structure M where
  funMap := fun {n} f xs =>
    Sum.elim (fun _ => (0 : M))
      (fun h => xs (Fin.cast h.down.symm 0) + xs (Fin.cast h.down.symm 1)) f
  RelMap := fun {n} r _ => Empty.elim r

lemma model_pair {M : Type} [L.Structure M] (a b : L.Sentence) (ha : M ⊨ a) (hb : M ⊨ b) :
    M ⊨ ({a, b} : L.Theory) := by
  rw [Theory.model_iff]
  intro φ hφ
  rcases hφ with h | h
  · rw [h]; exact ha
  · rw [Set.mem_singleton_iff] at h; rw [h]; exact hb

lemma z2_A2 : @Theory.Model L (ZMod 2) (str (ZMod 2)) A₂ := by
  letI := str (ZMod 2)
  apply model_pair
  · rw [realize_identity]; decide
  · rw [realize_exponent]; decide

lemma z2_not_e3 : ¬ @Sentence.Realize L (ZMod 2) (str (ZMod 2)) (exponent 3) := by
  letI := str (ZMod 2)
  rw [realize_exponent]; decide

end OMA.P_mo_90860

open OMA.P_mo_90860 in
theorem OMA.solution : type_of% @OMA.S_mo_90860.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    letI := str (ZMod 2)
    haveI := z2_A2
    haveI h1 : (ZMod 2) ⊨ A₁ := by rw [h]; infer_instance
    apply z2_not_e3
    exact Theory.realize_sentence_of_mem (T := A₁) (M := ZMod 2) (by simp [A₁])
  · letI := str Unit
    haveI : Unit ⊨ A₁ ∪ A₂ := by
      rw [Theory.model_iff]
      intro φ hφ
      simp only [A₁, A₂, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
      rcases hφ with (rfl | rfl) | (rfl | rfl)
      · rw [realize_identity]; intro x; exact Subsingleton.elim _ _
      · rw [realize_exponent]; intro x; exact Subsingleton.elim _ _
      · rw [realize_identity]; intro x; exact Subsingleton.elim _ _
      · rw [realize_exponent]; intro x; exact Subsingleton.elim _ _
    exact Theory.Model.isSatisfiable Unit
  · intro M _ _ _
    rw [Sentence.realize_iff, realize_triviality, realize_exponent]
    have h0 : ∀ x : M, p (z M) x = x :=
      realize_identity.1 (Theory.realize_sentence_of_mem (T := A₁) (M := M) (by simp [A₁]))
    have h3 : ∀ x : M, m M x 3 = z M :=
      (realize_exponent 3).1 (Theory.realize_sentence_of_mem (T := A₁) (M := M) (by simp [A₁]))
    constructor
    · intro ht x
      exact ht _
    · intro h2 x
      have e : p (m M x 2) x = z M := h3 x
      rw [h2 x, h0] at e
      exact e
  · intro M _ _ _
    rw [Sentence.realize_imp, realize_triviality, realize_exponent]
    intro ht x
    exact ht _
  · intro h
    letI := str (ZMod 2)
    haveI := z2_A2
    have e := h (ZMod 2)
    rw [Sentence.realize_imp, realize_exponent, realize_triviality] at e
    revert e
    decide
