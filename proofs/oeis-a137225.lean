import OMAStatements.S_oeis_a137225

namespace OMA.S_oeis_a137225

private def leastTernary : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => 3 * leastTernary n + 2

private lemma adjacent (n : ℕ) : leastTernary n < leastTernary (n + 1) ∧ leastTernary (n + 1) ≤ 3 * leastTernary n + 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change leastTernary (n + 1) < 3 * leastTernary n + 2 ∧ 3 * leastTernary n + 2 ≤ 3 * leastTernary (n + 1) + 1
    omega

private lemma digitSum : ∀ n, (Nat.digits 3 (leastTernary n)).sum = n
  | 0 => rfl
  | 1 => by decide
  | n + 2 => by
    have h : 0 < 3 * leastTernary n + 2 := by omega
    rw [leastTernary, Nat.digits_def' (by decide : 1 < 3) h, List.sum_cons,
      show (3 * leastTernary n + 2) % 3 = 2 by omega, show (3 * leastTernary n + 2) / 3 = leastTernary n by omega,
      digitSum n, Nat.add_comm]

private lemma least (x : ℕ) : leastTernary ((Nat.digits 3 x).sum) ≤ x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : 0 < x
    · have hq := ih (x / 3) (by omega)
      rw [Nat.digits_def' (by decide : 1 < 3) hx, List.sum_cons, Nat.add_comm]
      generalize (Nat.digits 3 (x / 3)).sum = n at hq ⊢
      have h1 := (adjacent n).2
      have h2 : leastTernary (n + 2) = 3 * leastTernary n + 2 := rfl
      have hm := Nat.mod_lt x (by decide : 0 < 3)
      have he := Nat.div_add_mod x 3
      rcases (show x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 by omega) with h | h | h <;>
        simp only [h, Nat.add_zero] <;> omega
    · have : x = 0 := by omega
      subst x
      exact Nat.le_refl 0

private lemma forms (m : ℕ) : leastTernary (2 * m) = 3 ^ m - 1 ∧ leastTernary (2 * m + 1) = 2 * 3 ^ m - 1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hp : 0 < 3 ^ m := by positivity
    rw [show 2 * (m + 1) = 2 * m + 2 by omega,
      show 2 * m + 2 + 1 = (2 * m + 1) + 2 by omega]
    simp only [leastTernary, pow_succ, ih.1, ih.2]
    omega

private lemma member (n : ℕ) : InA062318 (leastTernary n) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · exact ⟨m, Or.inl (forms m).1⟩
  · exact ⟨m, Or.inr (forms m).2⟩

theorem result (k : ℕ) : T k 3 = A062318 (k + 1) := by
  have hT : T k 3 = leastTernary k := by
    unfold T
    refine le_antisymm (Nat.sInf_le (digitSum k)) ?_
    have h := Nat.sInf_mem
      (⟨leastTernary k, digitSum k⟩ : {x : ℕ | (Nat.digits 3 x).sum = k}.Nonempty)
    have hs : (Nat.digits 3 (sInf {x : ℕ | (Nat.digits 3 x).sum = k})).sum = k := h
    simpa only [hs] using least (sInf {x : ℕ | (Nat.digits 3 x).sum = k})
  have hm : StrictMono leastTernary := strictMono_nat_of_lt_succ fun n => (adjacent n).1
  have hi := Set.infinite_of_injective_forall_mem (s := Set.ofPred InA062318) hm.injective member
  have hr : ∀ x, InA062318 x → x ∈ Set.range leastTernary := by
    rintro x ⟨m, rfl | rfl⟩
    · exact ⟨2 * m, (forms m).1⟩
    · exact ⟨2 * m + 1, (forms m).2⟩
  have htrue : (fun n => InA062318 (leastTernary n)) = fun _ => True := by
    funext n
    exact propext ⟨fun _ => trivial, fun _ => member n⟩
  rw [hT, A062318, Nat.add_sub_cancel]
  simpa only [htrue, Nat.nth_true] using
    Nat.nth_comp_of_strictMono (n := k) hm hr (fun h => (hi h).elim)

end OMA.S_oeis_a137225

theorem OMA.solution : type_of% @OMA.S_oeis_a137225.main :=
  fun k _ => OMA.S_oeis_a137225.result k
