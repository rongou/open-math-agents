import OMAStatements.S_mo_297841

-- Problem: Countable elementary sub-structure of the automorphism group of the binary rooted tree (MathOverflow 297841)
-- Constructs an explicit injective family (ℕ → Bool) → BinaryTreeAut of prefix-preserving involutions
-- and deduces ¬ Countable BinaryTreeAut by diagonalization.

namespace OMA.P_mo_297841

open OMA.S_mo_297841

private def flipAt (f : ℕ → Bool) : ℕ → List Bool → List Bool
  | _, [] => []
  | n, false :: xs => false :: flipAt f (n + 1) xs
  | _, true :: [] => [true]
  | n, true :: b :: xs => true :: (if f n then !b else b) :: xs

private lemma flipAt_involutive (f : ℕ → Bool) :
    ∀ (u : List Bool) (n : ℕ), flipAt f n (flipAt f n u) = u
  | [], _ => rfl
  | false :: xs, n => by
    simp only [flipAt, flipAt_involutive f xs (n + 1)]
  | true :: [], _ => rfl
  | true :: b :: xs, n => by
    cases h : f n <;> simp [flipAt, h]

private lemma flipAt_isPrefix (f : ℕ → Bool) :
    ∀ (u v : List Bool) (n : ℕ), u <+: v → flipAt f n u <+: flipAt f n v
  | [], v, n, _ => by
    simp [flipAt]
  | false :: xs, v, n, h => by
    rcases h with ⟨t, rfl⟩
    simp only [List.cons_append, flipAt]
    exact List.cons_prefix_cons.mpr ⟨rfl, flipAt_isPrefix f xs (xs ++ t) (n + 1) ⟨t, rfl⟩⟩
  | true :: [], v, n, h => by
    rcases h with ⟨t, rfl⟩
    cases t with
    | nil => simp [flipAt]
    | cons b ys =>
      simp only [List.cons_append, List.nil_append, flipAt]
      exact ⟨(if f n then !b else b) :: ys, rfl⟩
  | true :: b :: xs, v, n, h => by
    rcases h with ⟨t, rfl⟩
    simp only [List.cons_append, flipAt]
    exact ⟨t, rfl⟩

private def mkAut (f : ℕ → Bool) : BinaryTreeAut :=
  ⟨{ toFun := flipAt f 0
     invFun := flipAt f 0
     left_inv := fun u => flipAt_involutive f u 0
     right_inv := fun u => flipAt_involutive f u 0 },
   fun u v =>
     ⟨fun h => flipAt_isPrefix f u v 0 h,
      fun h => by
        have h' := flipAt_isPrefix f (flipAt f 0 u) (flipAt f 0 v) 0 h
        simpa [flipAt_involutive] using h'⟩⟩

private lemma flipAt_replicate (f : ℕ → Bool) :
    ∀ (n k : ℕ),
      flipAt f k (List.replicate n false ++ [true, false]) =
        List.replicate n false ++ [true, f (k + n)]
  | 0, k => by
    cases h : f k <;> simp [flipAt, h]
  | n + 1, k => by
    simp only [List.replicate_succ, List.cons_append, flipAt]
    rw [flipAt_replicate f n (k + 1)]
    have hadd : k + 1 + n = k + (n + 1) := by omega
    rw [hadd]

private lemma mkAut_injective : Function.Injective mkAut := by
  intro f g hfg
  funext n
  have hval : flipAt f 0 (List.replicate n false ++ [true, false]) =
      flipAt g 0 (List.replicate n false ++ [true, false]) := by
    have h1 := congrArg (fun a : BinaryTreeAut => a.1 (List.replicate n false ++ [true, false])) hfg
    simpa [mkAut] using h1
  rw [flipAt_replicate, flipAt_replicate, Nat.zero_add] at hval
  have h2 := List.append_cancel_left hval
  injection h2 with _ h3
  injection h3

end OMA.P_mo_297841

open OMA.S_mo_297841 OMA.P_mo_297841 in
theorem OMA.solution : type_of% @OMA.S_mo_297841.main := by
  refine ⟨?_, mkAut, mkAut_injective, fun f u => flipAt_involutive f u 0⟩
  intro hcount
  have : Countable BinaryTreeAut := hcount
  have : Nonempty BinaryTreeAut := ⟨mkAut (fun _ => false)⟩
  rcases exists_surjective_nat BinaryTreeAut with ⟨g, hg⟩
  let f : ℕ → Bool := fun n =>
    match ((g n).1 (List.replicate n false ++ [true, false])).drop (n + 1) with
    | b :: _ => !b
    | [] => true
  rcases hg (mkAut f) with ⟨k, hk⟩
  have hdrop : ((g k).1 (List.replicate k false ++ [true, false])).drop (k + 1) = [f k] := by
    rw [hk]
    change (flipAt f 0 (List.replicate k false ++ [true, false])).drop (k + 1) = [f k]
    rw [flipAt_replicate, Nat.zero_add]
    have hlen : (List.replicate k false ++ [true]).length = k + 1 := by simp
    have hsplit : List.replicate k false ++ [true, f k] =
        (List.replicate k false ++ [true]) ++ [f k] := by simp
    rw [hsplit, ← hlen, List.drop_left]
  have hfk : f k = !f k := by
    change (match ((g k).1 (List.replicate k false ++ [true, false])).drop (k + 1) with
      | b :: _ => !b
      | [] => true) = !f k
    rw [hdrop]
  cases h : f k <;> simp [h] at hfk
