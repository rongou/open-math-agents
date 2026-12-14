import OMAStatements.S_mo_380145

namespace OMA.S_mo_380145

lemma conv_cons (x y : Letter) (xs ys : List Letter) :
    convolution (x :: xs) (y :: ys) = (some x, some y) :: convolution xs ys := by
  simp [convolution, List.zipWithAll]

lemma conv_rep (k : ℕ) (x y : Letter) (xs ys : List Letter) :
    convolution (List.replicate k x ++ xs) (List.replicate k y ++ ys)
      = List.replicate k (some x, some y) ++ convolution xs ys := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, conv_cons, ih]

def U (i j : ℕ) : List Letter :=
  [.one] ++ List.replicate i .aInv ++ List.replicate j .bInv ++ [.one]
def V (i j : ℕ) : List Letter :=
  [.one] ++ List.replicate i .bInv ++ List.replicate j .aInv ++ [.one]

lemma U_mem (L : Language Letter) (h : ∀ m n : ℤ, normalForm m n ∈ L) (i j : ℕ) :
    U i j ∈ L := by
  have := h (-(i:ℤ)) (-(j:ℤ))
  convert this using 1
  simp [U, normalForm, power]
  cases i <;> cases j <;> simp

lemma V_mem (L : Language Letter) (h : ∀ m n : ℤ, normalForm m n ∈ L)
    (hi : ∀ w ∈ L, inverseWord w ∈ L) (i j : ℕ) : V i j ∈ L := by
  have := hi _ (h (j:ℤ) (i:ℤ))
  convert this using 1
  simp [V, normalForm, power, inverseWord, Letter.inv, List.map_replicate]

lemma val_U (i j : ℕ) : wordValue (U i j) = (-(i:ℤ), -(j:ℤ)) := by
  simp [U, wordValue, Letter.value, List.sum_replicate]

lemma val_V (i j : ℕ) : wordValue (V i j) = (-(j:ℤ), -(i:ℤ)) := by
  simp [V, wordValue, Letter.value, List.sum_replicate]

lemma conv_UV (i j : ℕ) : convolution (U i j) (V i j) =
    ((some .one, some .one) :: List.replicate i (some .aInv, some .bInv)) ++
      (List.replicate j (some .bInv, some .aInv) ++ [(some .one, some .one)]) := by
  simp only [U, V, conv_cons, List.cons_append, List.nil_append, List.append_assoc, conv_rep]
  simp [convolution, List.zipWithAll]

end OMA.S_mo_380145

open OMA.S_mo_380145 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_380145.main) := by
  rintro ⟨L, -, hnf, hinv, hM⟩
  obtain ⟨σ, _, M, hM⟩ := hM .one
  let f : ℕ → σ := fun i => M.evalFrom M.start
    ((some .one, some .one) :: List.replicate i (some .aInv, some .bInv))
  obtain ⟨i, j, hij, hf⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hacc : convolution (U j j) (V j j) ∈ M.accepts := by
    rw [hM]
    refine ⟨U_mem L hnf j j, V_mem L hnf hinv j j, ?_⟩
    rw [val_U, val_V]; simp [Letter.value]
  have hacc2 : convolution (U i j) (V i j) ∈ M.accepts := by
    rw [DFA.mem_accepts, DFA.eval, conv_UV, DFA.evalFrom_of_append]
    rw [DFA.mem_accepts, DFA.eval, conv_UV, DFA.evalFrom_of_append] at hacc
    change M.evalFrom (f i) _ ∈ _
    change M.evalFrom (f j) _ ∈ _ at hacc
    rwa [hf]
  rw [hM] at hacc2
  obtain ⟨-, -, h⟩ := hacc2
  rw [val_U, val_V] at h
  simp [Letter.value] at h
  omega
