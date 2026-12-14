import OMAReductions.R_oeis_a179481_R1

/-!
Finite range of the record-position conjecture. The checker below evaluates the
registered map itself, and its soundness establishes exact least return times.
-/

namespace A179481.FiniteRange

open OMA.S_oeis_a179481

/-- Search for the first positive-time arrival at `start` with the given fuel. -/
private def firstReturn (g : ℕ → ℕ) (start : ℕ) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | fuel + 1, current =>
    let next := g current
    if next = start then some 1 else
      (firstReturn g start fuel next).map Nat.succ

private theorem firstReturn_correct (g : ℕ → ℕ) (start : ℕ) :
    ∀ fuel current r : ℕ, firstReturn g start fuel current = some r →
      0 < r ∧ g^[r] current = start ∧
      ∀ s : ℕ, 0 < s → s < r → g^[s] current ≠ start := by
  intro fuel
  induction fuel with
  | zero =>
    intro current r h
    simp [firstReturn] at h
  | succ fuel ih =>
    intro current r hr
    by_cases h : g current = start
    · have he : 1 = r := by simpa [firstReturn, h] using hr
      subst r
      refine ⟨by decide, ?_, ?_⟩
      · simpa only [Function.iterate_one] using h
      · intro s hs hlt
        omega
    · cases hnext : firstReturn g start fuel (g current) with
      | none => simp [firstReturn, h, hnext] at hr
      | some d =>
        have he : d.succ = r := by simpa [firstReturn, h, hnext] using hr
        subst r
        obtain ⟨hd, hreturn, hshort⟩ := ih (g current) d hnext
        refine ⟨Nat.succ_pos d, ?_, ?_⟩
        · simpa only [Function.iterate_succ_apply] using hreturn
        · intro s hs hlt
          cases s with
          | zero => omega
          | succ t =>
            rw [Function.iterate_succ_apply]
            by_cases ht : t = 0
            · simpa [ht] using h
            · exact hshort t (Nat.pos_of_ne_zero ht) (by omega)

private def stripTwos : ℕ → ℕ → ℕ
  | 0, x => x
  | fuel + 1, x =>
    if x % 2 = 0 then stripTwos fuel (x / 2) else x

private theorem stripTwos_eq_divMaxPow : ∀ fuel x : ℕ,
    x < 2 ^ fuel → stripTwos fuel x = Nat.divMaxPow x 2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro x hx
    rw [pow_zero] at hx
    have hzero : x = 0 := by omega
    subst x
    simp [stripTwos]
  | succ fuel ih =>
    intro x hx
    by_cases hmod : x % 2 = 0
    · have hsmall : x / 2 < 2 ^ fuel := by rw [pow_succ] at hx; omega
      have hmul : 2 * (x / 2) = x := by omega
      rw [stripTwos, if_pos hmod, ih _ hsmall]
      calc
        Nat.divMaxPow (x / 2) 2 = Nat.divMaxPow (2 * (x / 2)) 2 :=
          (Nat.divMaxPow_base_mul (by decide : (2 : ℕ) ≠ 0) (x / 2)).symm
        _ = Nat.divMaxPow x 2 := congrArg (fun t => Nat.divMaxPow t 2) hmul
    · have hnot : ¬ (2 : ℕ) ∣ x := fun hd => hmod (Nat.dvd_iff_mod_eq_zero.mp hd)
      rw [stripTwos, if_neg hmod]
      simpa only [Nat.snd_maxPowDvdDiv] using
        (congrArg Prod.snd (Nat.maxPowDvdDiv_of_not_dvd hnot)).symm

private def coachStep (n x : ℕ) : ℕ := stripTwos 10 (2 * n - 1 - x)

private theorem coachStep_eq (n : ℕ) (hn : n ≤ 500) : coachStep n = f n := by
  funext x
  let d := 2 * n - 1 - x
  have hd : d < 2 ^ 10 := by
    change 2 * n - 1 - x < 1024
    omega
  change stripTwos 10 d = d / 2 ^ d.factorization 2
  rw [stripTwos_eq_divMaxPow 10 d hd, Nat.factorization_def d Nat.prime_two]
  have h := congrArg (fun y : ℕ => y / 2 ^ padicValNat 2 d)
    (Nat.pow_padicValNat_mul_divMaxPow 2 d)
  have hpos : 0 < 2 ^ padicValNat 2 d := Nat.pow_pos (by decide)
  rw [Nat.mul_div_cancel_left _ hpos] at h
  exact h

private def computedPeriod (n : ℕ) : Option ℕ := firstReturn (coachStep n) 1 250 1

private theorem period_of_computed {n r : ℕ} (hn : n ≤ 500)
    (h : computedPeriod n = some r) : per n = r := by
  have h' : firstReturn (f n) 1 250 1 = some r := by
    simpa only [computedPeriod, coachStep_eq n hn] using h
  obtain ⟨hpos, hreturn, hshort⟩ := firstReturn_correct (f n) 1 250 1 r h'
  let R : Set ℕ := {p : ℕ | 0 < p ∧ (f n)^[p] 1 = 1}
  have hr : r ∈ R := ⟨hpos, hreturn⟩
  have hinf : sInf R ∈ R := Nat.sInf_mem ⟨r, hr⟩
  change sInf R = r
  refine le_antisymm (Nat.sInf_le hr) (le_of_not_gt ?_)
  exact fun hlt => hshort (sInf R) hinf.1 hlt hinf.2

/-- Strict-record indices. Their only role is to supply earlier witnesses. -/
private def recordIndices : List ℕ :=
  [2, 4, 6, 10, 12, 15, 19, 24, 27, 30, 34, 36, 40, 42, 51, 52, 54, 66, 70, 75,
   82, 84, 87, 90, 96, 99, 100, 106, 114, 120, 132, 135, 136, 147, 156, 159,
   174, 180, 184, 187, 190, 192, 195, 210, 222, 231, 232, 234, 240, 244, 246,
   252, 255, 262, 271, 274, 279, 282, 294, 300, 304, 307, 310, 324, 327, 330,
   339, 351, 355, 360, 372, 376, 379, 387, 394, 399, 411, 412, 414, 420, 427,
   430, 432, 439, 442, 444, 454, 471, 474, 484, 492, 496]

private def earlierIndex (n : ℕ) : ℕ :=
  (recordIndices.reverse.find? fun j => decide (j < n)).getD 0

private def periodAtMost : Option ℕ → Option ℕ → Bool
  | some a, some b => decide (a ≤ b)
  | _, _ => false

private def validRow (n : ℕ) : Prop :=
  n < 2 ∨ (2 * n - 1).Prime ∨
    2 ≤ earlierIndex n ∧ earlierIndex n < n ∧
    periodAtMost (computedPeriod n) (computedPeriod (earlierIndex n)) = true

private instance (n : ℕ) : Decidable (validRow n) := by
  unfold validRow
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem checkedBlocks (block : Fin 11) :
    ∀ i : Fin 50, 50 * block.val + i.val ≤ 500 → validRow (50 * block.val + i.val) := by
  fin_cases block <;> (
    intro i
    fin_cases i <;> decide +kernel)

private theorem checkedRow (n : ℕ) (hn : n ≤ 500) : validRow n := by
  let block : Fin 11 := ⟨n / 50, by omega⟩
  let index : Fin 50 := ⟨n % 50, Nat.mod_lt _ (by decide)⟩
  have he : 50 * block.val + index.val = n := by
    dsimp [block, index]
    omega
  simpa only [he] using checkedBlocks block index (by simpa only [he] using hn)

theorem finiteRange : OMA.R_oeis_a179481_R1.H1 := by
  intro n hn hupper hrecord
  rcases checkedRow n hupper with hsmall | hprime | hcomparison
  · omega
  · exact hprime
  · obtain ⟨hj, hjn, hle⟩ := hcomparison
    have hlt := hrecord (earlierIndex n) hj hjn
    cases hpn : computedPeriod n with
    | none => simp [hpn, periodAtMost] at hle
    | some pn =>
      cases hpj : computedPeriod (earlierIndex n) with
      | none => simp [hpn, hpj, periodAtMost] at hle
      | some pj =>
        have hab : pn ≤ pj := by simpa [hpn, hpj, periodAtMost] using hle
        rw [period_of_computed hupper hpn, period_of_computed (hjn.le.trans hupper) hpj] at hlt
        exact (Nat.not_lt_of_ge hab hlt).elim

end A179481.FiniteRange

theorem OMA.solution : OMA.R_oeis_a179481_R1.H1 :=
  A179481.FiniteRange.finiteRange
