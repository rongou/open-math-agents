import OMAStatements.S_oeis_a222955

/- Reversing the positions exchanges the two weighted sums. The denominator of
   the least-squares slope is positive as soon as there are two positions. -/
open Finset OMA.S_oeis_a222955

private lemma positions {n : ℕ} (w : Fin n → Fin 2) :
    posSum w = ∑ i, (i.val+1)*(w i).val := by
  rw [posSum, sum_filter]
  apply sum_congr rfl
  intro i _
  generalize w i = b
  fin_cases b <;> simp

private lemma backwards {n : ℕ} (w : Fin n → Fin 2) :
    posSum (reverse w) = ∑ i, ((Fin.rev i).val+1)*(w i).val := by
  rw [positions, ← Equiv.sum_comp Fin.revPerm (fun i : Fin n => (i.val+1)*((reverse w) i).val)]
  simp [reverse, Fin.revPerm]

private lemma partial_sums {n : ℕ} (w : Fin n → Fin 2) : psSum w = posSum (reverse w) := by
  simp only [psSum, sum_filter, backwards]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, filter_le_eq_Ici, Fin.card_Ici]
  congr 1
  rw [Fin.val_rev]
  have := i.isLt
  omega

private lemma moments (n : ℕ) :
    (∑ i : Fin n, ((i.val:ℚ)+1)) = (n:ℚ)*(n+1)/2 ∧
    (∑ i : Fin n, ((i.val:ℚ)+1)^2) = (n:ℚ)*(n+1)*(2*n+1)/6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    constructor
    · rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ, ih.1]; ring
    · rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ, ih.2]; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a222955.main := by
  intro n hn w
  constructor
  · have column : Good (fun i (_ : Fin 1) => w i) ↔ ZeroSlope (fun i => ((w i).val:ℚ)) :=
      ⟨fun h => h.2 0, fun h => ⟨fun _ => Or.inl rfl, fun _ => h⟩⟩
    rw [column, ZeroSlope]
    by_cases h : n=1
    · subst n
      have rev : reverse w = w := funext fun i => congrArg w (Subsingleton.elim (Fin.rev i) i)
      simp [rev]
    have npos : (0:ℚ)<n := by exact_mod_cast hn
    have ngt : (0:ℚ)<n-1 := by
      have : (1:ℚ)<n := by exact_mod_cast (show 1<n by omega)
      linarith
    let W : ℚ := ∑ i, ((w i).val : ℚ)
    have balance : (posSum w:ℚ) + posSum (reverse w) = (n+1)*W := by
      rw [positions, backwards]
      push_cast
      rw [← sum_add_distrib, show (n+1:ℚ)*W = ∑ i, (n+1)*((w i).val:ℚ) by apply mul_sum]
      apply sum_congr rfl
      intro i _
      have r : (i.val:ℚ) + (Fin.rev i).val + 1 = n := by
        exact_mod_cast (show i.val+(Fin.rev i).val+1=n by rw [Fin.val_rev]; have := i.isLt; omega)
      linear_combination ((w i).val:ℚ) * r
    have moment : (posSum w:ℚ) = ∑ i, ((i.val:ℚ)+1)*(w i).val := by rw [positions]; push_cast; rfl
    have factor : (n:ℚ)*(n*(n+1)*(2*n+1)/6) - (n*(n+1)/2)^2 = n^2*(n+1)*(n-1)/12 := by ring
    rw [or_iff_right h, lsSlope, (moments n).1, (moments n).2, ← moment, factor,
      div_eq_zero_iff, or_iff_left (by positivity : (n:ℚ)^2*(n+1)*(n-1)/12 ≠ 0)]
    change (n:ℚ)*posSum w - (n*(n+1)/2)*W = 0 ↔ _
    have num : (n:ℚ)*posSum w - (n*(n+1)/2)*W = n/2*((posSum w:ℚ)-posSum (reverse w)) := by
      linear_combination (n:ℚ)/2 * balance
    rw [num, mul_eq_zero, or_iff_right (by positivity : (n:ℚ)/2 ≠ 0), sub_eq_zero, Nat.cast_inj]
  · rw [partial_sums, partial_sums, show reverse (reverse w) = w by funext i; simp [reverse]]
    exact eq_comm
