import OMAStatements.S_oeis_a251715

namespace OMA.S_oeis_a251715

private theorem q0 (latest previous third : ℕ) (older : List ℕ)
    (hl : 0 < latest) (hp : 1 < previous) (hc : Nat.Coprime latest previous) :
    ∃ m, eligible (latest :: previous :: third :: older) latest previous m := by
  let terms := latest :: previous :: third :: older
  have hsum {x : ℕ} (hx : x ∈ terms) : x ≤ terms.sum :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) x hx
  obtain ⟨p, hp_bound, hp_prime⟩ := Nat.exists_infinite_primes (terms.sum + 4)
  have hl_bound : latest ≤ terms.sum := hsum (List.mem_cons_self)
  have hp_coprime : Nat.Coprime p latest :=
    hp_prime.coprime_iff_not_dvd.mpr fun hd => by
      have := Nat.le_of_dvd hl hd
      omega
  have hlarge : p ≤ previous * p := Nat.le_mul_of_pos_left _ (by omega)
  have hgcd : previous ∣ Nat.gcd (previous * p) previous :=
    Nat.dvd_gcd ⟨p, rfl⟩ (dvd_refl _)
  refine ⟨previous * p, by omega, ?_, Nat.coprime_mul_iff_left.mpr ⟨hc.symm, hp_coprime⟩, ?_⟩
  · intro hmem
    have := hsum hmem
    omega
  · exact lt_of_lt_of_le hp (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega)) hgcd)

private theorem q1 (latest previous third : ℕ) (older : List ℕ)
    (hl : 0 < latest) (hp : 1 < previous) (hc : Nat.Coprime latest previous) :
    eligible (latest :: previous :: third :: older) latest previous
      (next (latest :: previous :: third :: older)) := by
  classical
  have h := q0 latest previous third older hl hp hc
  simpa only [next, dif_pos h] using Nat.find_spec h

private theorem q2 (n : ℕ) :
    ∃ latest previous third older, history (n + 3) = latest :: previous :: third :: older ∧
      1 < latest ∧ 1 < previous ∧ Nat.Coprime latest previous := by
  induction n with
  | zero => exact ⟨3, 2, 1, [], rfl, by decide, by decide, by decide⟩
  | succ n ih =>
    obtain ⟨latest, previous, third, older, h, hl, hp, hc⟩ := ih
    have hs := q1 latest previous third older (by omega) hp hc
    refine ⟨next (latest :: previous :: third :: older), latest, previous, third :: older,
      ?_, lt_of_lt_of_le (by decide) hs.1, hl, hs.2.2.1⟩
    change history ((n + 3) + 1) = _
    rw [history, h]

private theorem q3 (n : ℕ) :
    0 < next (history n) ∧ next (history n) ∉ history n := by
  rcases n with _ | _ | _ | n
  · change 0 < 1 ∧ 1 ∉ ([] : List ℕ)
    decide
  · change 0 < 2 ∧ 2 ∉ ([1] : List ℕ)
    decide
  · change 0 < 3 ∧ 3 ∉ ([2, 1] : List ℕ)
    decide
  · obtain ⟨latest, previous, third, older, h, hl, hp, hc⟩ := q2 n
    rw [h]
    have hs := q1 latest previous third older (by omega) hp hc
    exact ⟨lt_of_lt_of_le (by decide) hs.1, hs.2.1⟩

private theorem q4 {i : ℕ} (hi : 0 < i) : 0 < yellowstone i := by
  cases i with
  | zero => omega
  | succ n => exact (q3 n).1

private theorem q5 {i n : ℕ} (hi : 0 < i) (hin : i ≤ n) :
    yellowstone i ∈ history n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases heq : i = n + 1
    · subst i
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (by omega))

private theorem q6 {i j : ℕ} (hi : 0 < i) (hij : i < j) :
    yellowstone i ≠ yellowstone j := by
  cases j with
  | zero => omega
  | succ n =>
    intro heq
    change yellowstone i = next (history n) at heq
    exact (q3 n).2 (heq ▸ q5 hi (by omega))

private theorem q7 : Set.InjOn yellowstone (Set.Ioi 0) := by
  intro i hi j hj heq
  rcases lt_trichotomy i j with hlt | he | hgt
  · exact (q6 hi hlt heq).elim
  · exact he
  · exact (q6 hj hgt heq.symm).elim

private theorem q8 (n : ℕ) : (prime n).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1)

private theorem q9 {n i : ℕ} (hi : i ∈ rowIndices n) :
    prime n * rowValue n i = yellowstone i :=
  Nat.mul_div_cancel' hi.2

private theorem q10
    (h : Set.BijOn yellowstone (Set.Ioi 0) (Set.Ioi 0)) (n : ℕ) :
    Set.BijOn (rowValue n) (rowIndices n) (Set.Ioi 0) := by
  have hp := (q8 n).pos
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    exact Nat.div_pos (Nat.le_of_dvd (h.1 hi.1) hi.2) hp
  · intro i hi j hj heq
    apply h.2.1 hi.1 hj.1
    rw [← q9 hi, ← q9 hj, heq]
  · intro m hm
    obtain ⟨i, hi, hvalue⟩ := h.2.2 (show 0 < prime n * m from Nat.mul_pos hp hm)
    refine ⟨i, ⟨hi, ⟨m, hvalue⟩⟩, ?_⟩
    exact (congrArg (fun x => x / prime n) hvalue).trans (Nat.mul_div_cancel_left m hp)

private theorem q11
    (h : ∀ n : ℕ, 0 < n → Set.BijOn (rowValue n) (rowIndices n) (Set.Ioi 0)) :
    Set.BijOn yellowstone (Set.Ioi 0) (Set.Ioi 0) := by
  refine ⟨fun _ hi => q4 hi, q7, ?_⟩
  intro m hm
  by_cases hone : m = 1
  · subst m
    exact ⟨1, Nat.zero_lt_one, rfl⟩
  · obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hone
    obtain ⟨k, _, hk⟩ := Nat.exists_lt_card_nth_eq (p := Nat.Prime) hp
    have hprime : prime (k + 1) = p := by simpa [prime] using hk
    have hquot : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm hd) hp.pos
    obtain ⟨i, hi, hvalue⟩ := (h (k + 1) (Nat.succ_pos k)).2.2 hquot
    refine ⟨i, hi.1, ?_⟩
    rw [← q9 hi, hvalue, hprime, Nat.mul_div_cancel' hd]

end OMA.S_oeis_a251715

theorem OMA.solution : type_of% @OMA.S_oeis_a251715.main := by
  constructor
  · intro h n _
    exact OMA.S_oeis_a251715.q10 h n
  · exact OMA.S_oeis_a251715.q11
