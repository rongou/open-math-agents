import OMAReductions.R_oeis_a069198_R1

-- Reduction oeis-a069198.R1.H1.R1 of step oeis-a069198.R1.H1
-- Credit: @TheBeems

namespace OMA.R_oeis_a069198_R1_H1_R1

open OMA.S_oeis_a069198 Function

/-- A positive coprime periodic orbit starting at a minimum follows the divisor
blocks 1,3,3 and 1,2,3,3 at each jump, or is fixed at (1,1). -/
def H1 : Prop :=
  let F (q : ℕ × ℕ) : ℕ × ℕ := (q.2, step (q.2 + q.1))
  let divisor (q : ℕ × ℕ) : ℕ :=
    if 3 ∣ q.1 + q.2 then 3 else if 2 ∣ q.1 + q.2 then 2 else 1
  let G (q : ℕ × ℕ) : ℕ × ℕ :=
    if divisor (F q) = 3 then F (F (F q)) else F (F (F (F q)))
  let Good (q : ℕ × ℕ) : Prop :=
    (divisor q = 1 ∧ divisor (F q) = 3 ∧ divisor (F (F q)) = 3) ∨
    (divisor q = 1 ∧ divisor (F q) = 2 ∧ divisor (F (F q)) = 3 ∧
      divisor (F (F (F q))) = 3)
  ∀ x m p : ℕ, 0 < m → m ≤ x → x ≤ 2 * m → Nat.Coprime x m → 0 < p →
    (F^[p]) (x, m) = (x, m) →
    (∀ k : ℕ, m ≤ ((F^[k]) (x, m)).1 ∧ m ≤ ((F^[k]) (x, m)).2) →
    (x, m) = (1, 1) ∨ ∀ j : ℕ, Good ((G^[j]) (x, m))

/-- Along the orbit from (1,6), leave the initial weight level within a finite
number of block jumps. At level W the first coordinate is at most W/2,
and the second coordinate is uniquely determined by the first. -/
def H2 : Prop :=
  let F (q : ℕ × ℕ) : ℕ × ℕ := (q.2, step (q.2 + q.1))
  let divisor (q : ℕ × ℕ) : ℕ :=
    if 3 ∣ q.1 + q.2 then 3 else if 2 ∣ q.1 + q.2 then 2 else 1
  let G (q : ℕ × ℕ) : ℕ × ℕ :=
    if divisor (F q) = 3 then F (F (F q)) else F (F (F (F q)))
  let weight (q : ℕ × ℕ) : ℕ := 2 * q.1 + 3 * q.2
  ∀ n : ℕ,
    let q := (a (n + 1), a (n + 2))
    ∃ j : ℕ, j ≤ weight q / 2 + 1 ∧ weight ((G^[j]) q) ≠ weight q

-- The divisor identity and coprimality argument are adapted from
-- OMA.R_oeis_a069198_R2.main, already proved in the following source.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/reductions/oeis-a069198.R2.lean#L29-L69 (via LTS Wiki)
theorem step_factor (s : ℕ) : ∃ d : ℕ, d * step s = s ∧ d ≤ 3 := by
  unfold step
  split_ifs with h3 h2
  · exact ⟨3, Nat.mul_div_cancel' h3, le_rfl⟩
  · exact ⟨2, Nat.mul_div_cancel' h2, by decide⟩
  · exact ⟨1, Nat.one_mul s, by decide⟩

private theorem state_coprime (n : ℕ) : Nat.Coprime (a (n + 1)) (a (n + 2)) := by
  induction n with
  | zero => decide
  | succ n ih =>
    let x := a (n + 1)
    let y := a (n + 2)
    change Nat.Coprime y (step (y + x))
    apply Nat.coprime_iff_gcd_eq_one.mpr
    let g := Nat.gcd y (step (y + x))
    have hy : g ∣ y := Nat.gcd_dvd_left _ _
    have hz : g ∣ step (y + x) := Nat.gcd_dvd_right _ _
    obtain ⟨d, hd, _⟩ := step_factor (y + x)
    have hs : g ∣ y + x := by
      rw [← hd]
      exact dvd_mul_of_dvd_right hz d
    have hx : g ∣ x := by simpa using Nat.dvd_sub hs hy
    have hg : g ∣ Nat.gcd x y := Nat.dvd_gcd hx hy
    change Nat.Coprime x y at ih
    rw [ih.gcd_eq_one] at hg
    exact Nat.dvd_one.mp hg

-- The finite box argument uses the preimage method in the parent reduction.
private theorem state_collision (B : ℕ) (hB : ∀ n : ℕ, a n ≤ B) :
    ∃ i j : ℕ, i < j ∧ (a (i + 1), a (i + 2)) = (a (j + 1), a (j + 2)) := by
  let state (n : ℕ) : ℕ × ℕ := (a (n + 1), a (n + 2))
  change ∃ i j : ℕ, i < j ∧ state i = state j
  by_contra h
  have hinj : Function.Injective state := by
    intro i j hij
    rcases lt_trichotomy i j with hij' | hij' | hij'
    · exact (h ⟨i, j, hij', hij⟩).elim
    · exact hij'
    · exact (h ⟨j, i, hij', hij.symm⟩).elim
  let box := Set.Icc (0 : ℕ) B ×ˢ Set.Icc (0 : ℕ) B
  have hbox : box.Finite := (Set.finite_Icc 0 B).prod (Set.finite_Icc 0 B)
  have hf : (state ⁻¹' box).Finite := hbox.preimage hinj.injOn
  obtain ⟨N, hN⟩ := hf.bddAbove
  have hmem : N + 1 ∈ state ⁻¹' box :=
    ⟨⟨Nat.zero_le _, hB _⟩, ⟨Nat.zero_le _, hB _⟩⟩
  have hle : N + 1 ≤ N := hN hmem
  omega

theorem main : H1 → H2 → OMA.R_oeis_a069198_R1.H1 := by
  classical
  intro hClassify hAvoid
  let F (q : ℕ × ℕ) : ℕ × ℕ := (q.2, step (q.2 + q.1))
  let divisor (q : ℕ × ℕ) : ℕ :=
    if 3 ∣ q.1 + q.2 then 3 else if 2 ∣ q.1 + q.2 then 2 else 1
  let G (q : ℕ × ℕ) : ℕ × ℕ :=
    if divisor (F q) = 3 then F (F (F q)) else F (F (F (F q)))
  let Good (q : ℕ × ℕ) : Prop :=
    (divisor q = 1 ∧ divisor (F q) = 3 ∧ divisor (F (F q)) = 3) ∨
    (divisor q = 1 ∧ divisor (F q) = 2 ∧ divisor (F (F q)) = 3 ∧
      divisor (F (F (F q))) = 3)
  let weight (q : ℕ × ℕ) : ℕ := 2 * q.1 + 3 * q.2
  let state (n : ℕ) : ℕ × ℕ := (a (n + 1), a (n + 2))
  change ∀ x m p : ℕ, 0 < m → m ≤ x → x ≤ 2 * m → Nat.Coprime x m → 0 < p →
    (F^[p]) (x, m) = (x, m) →
    (∀ k : ℕ, m ≤ ((F^[k]) (x, m)).1 ∧ m ≤ ((F^[k]) (x, m)).2) →
    (x, m) = (1, 1) ∨ ∀ j : ℕ, Good ((G^[j]) (x, m)) at hClassify
  change ∀ n : ℕ, ∃ j : ℕ,
    j ≤ weight (state n) / 2 + 1 ∧ weight ((G^[j]) (state n)) ≠ weight (state n) at hAvoid

  have next_eq (q : ℕ × ℕ) :
      divisor q * (F q).2 = q.1 + q.2 := by
    change divisor q * step (q.2 + q.1) = q.1 + q.2
    rw [Nat.add_comm q.2 q.1]
    dsimp only [divisor]
    unfold step
    split_ifs with h3 h2
    · exact Nat.mul_div_cancel' h3
    · exact Nat.mul_div_cancel' h2
    · exact one_mul _

  have fst_F (q : ℕ × ℕ) : (F q).1 = q.2 := rfl

  have block_weight (q : ℕ × ℕ) (h : Good q) : weight (G q) = weight q := by
    have e₁ := next_eq q
    have e₂ := next_eq (F q)
    have e₃ := next_eq (F (F q))
    rw [fst_F] at e₂ e₃
    rcases h with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃, h₄⟩
    · rw [h₁] at e₁
      rw [h₂] at e₂
      rw [h₃] at e₃
      change weight (if divisor (F q) = 3 then F (F (F q)) else F (F (F (F q)))) = weight q
      rw [if_pos h₂]
      change 2 * (F (F q)).2 + 3 * (F (F (F q))).2 = 2 * q.1 + 3 * q.2
      omega
    · have e₄ := next_eq (F (F (F q)))
      rw [h₁] at e₁
      rw [h₂] at e₂
      rw [h₃] at e₃
      rw [h₄, fst_F] at e₄
      have hn : divisor (F q) ≠ 3 := by omega
      change weight (if divisor (F q) = 3 then F (F (F q)) else F (F (F (F q)))) = weight q
      rw [if_neg hn]
      change 2 * (F (F (F q))).2 + 3 * (F (F (F (F q)))).2 = 2 * q.1 + 3 * q.2
      omega

  have state_succ (n : ℕ) : state (n + 1) = F (state n) := rfl

  have iterate_state (n k : ℕ) : (F^[k]) (state n) = state (n + k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      simpa only [Nat.add_succ] using (state_succ (n + k)).symm

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/proofs/oeis-a069198.R2.H1.lean#L8-L10 (via LTS Wiki)
  let Bad (x y : ℕ) : Prop :=
    x = 0 ∨ y = 0 ∨ (x = 1 ∧ y = 1) ∨ (x = 2 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨
      (x = 3 ∧ y = 1) ∨ (x = 5 ∧ y = 1)

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/proofs/oeis-a069198.R2.H1.lean#L13-L16 (via LTS Wiki)
  have bad_back (x y : ℕ) (h : Bad y (step (x + y))) : Bad x y := by
    dsimp only [Bad] at h ⊢
    unfold step at h
    split_ifs at h <;> omega

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/proofs/oeis-a069198.R2.H1.lean#L18-L29 (via LTS Wiki)
  have not_bad (n : ℕ) : ¬ Bad (a (n + 1)) (a (n + 2)) := by
    induction n with
    | zero =>
      simp [Bad, a]
    | succ n ih =>
      intro h
      apply ih
      apply bad_back
      have e : a (n + 1 + 2) = step (a (n + 2) + a (n + 1)) := rfl
      rw [Nat.add_comm (a (n + 1)) (a (n + 2)), ← e]
      exact h

  change ∀ B : ℕ, ∃ n : ℕ, B < a n
  intro B
  by_contra! hB
  have hcoll : ∃ i j : ℕ, i < j ∧ state i = state j := state_collision B hB
  obtain ⟨i, j, hij, heq⟩ := hcoll
  let p := j - i
  have hp : 0 < p := by dsimp [p]; omega
  have hperiod (n : ℕ) (hn : i ≤ n) : state (n + p) = state n := by
    let k := n - i
    have hki : i + k = n := by dsimp [k]; omega
    have hkj : j + k = n + p := by dsimp [k, p]; omega
    calc
      state (n + p) = (F^[k]) (state j) := by rw [iterate_state, hkj]
      _ = (F^[k]) (state i) := congrArg (fun q => (F^[k]) q) heq.symm
      _ = state n := by rw [iterate_state, hki]
  have hex : ∃ m : ℕ, ∃ n ≥ i, (state n).2 = m := ⟨(state i).2, i, le_rfl, rfl⟩
  let m := Nat.find hex
  obtain ⟨n, hn, hmn⟩ := Nat.find_spec hex
  change (state n).2 = m at hmn
  have hsecond (u : ℕ) (hu : i ≤ u) : m ≤ (state u).2 :=
    Nat.find_min' hex ⟨u, hu, rfl⟩
  have hfirst (u : ℕ) (hu : i ≤ u) : m ≤ (state u).1 := by
    let v := u + p - 1
    have hv : v + 1 = u + p := by dsimp [v]; omega
    have hvi : i ≤ v := by dsimp [v]; omega
    calc
      m ≤ (state v).2 := hsecond v hvi
      _ = (state (v + 1)).1 := rfl
      _ = (state u).1 := by rw [hv, hperiod u hu]
  -- Move the chosen minimum forward by one period so its predecessor is on the tail.
  let t := n + p
  let u := t - 1
  let x := (state t).1
  have ht : i ≤ t := by dsimp [t]; omega
  have hu : i ≤ u := by dsimp [u, t]; omega
  have hut : u + 1 = t := by dsimp [u, t]; omega
  have hym : (state t).2 = m := by dsimp [t]; rw [hperiod n hn, hmn]
  have hpair : state t = (x, m) := Prod.ext rfl hym
  have hpositive : 0 < m := by
    apply Nat.pos_of_ne_zero
    intro hz
    exact not_bad t (Or.inr (Or.inl (hym.trans hz)))
  have hle : m ≤ x := hfirst t ht
  have hupper : x ≤ 2 * m := by
    have hprev := state_succ u
    rw [hut, hpair] at hprev
    have hx : x = (state u).2 := congrArg Prod.fst hprev
    have hm : m = step ((state u).2 + (state u).1) := congrArg Prod.snd hprev
    obtain ⟨d, hd, hdle⟩ := step_factor ((state u).2 + (state u).1)
    rw [← hm] at hd
    have hsum := Nat.mul_le_mul_right m hdle
    rw [hd, ← hx] at hsum
    have hmin := hfirst u hu
    omega
  have hcop : Nat.Coprime (state t).1 (state t).2 := state_coprime t
  rw [hpair] at hcop
  have hreturn : (F^[p]) (x, m) = (x, m) := by
    rw [← hpair, iterate_state, hperiod t ht]
  have hmin (k : ℕ) : m ≤ ((F^[k]) (x, m)).1 ∧ m ≤ ((F^[k]) (x, m)).2 := by
    rw [← hpair, iterate_state]
    exact ⟨hfirst (t + k) (by omega), hsecond (t + k) (by omega)⟩
  rcases hClassify x m p hpositive hle hupper hcop hp hreturn hmin with hfixed | hgood
  · exact not_bad t (Or.inr (Or.inr (Or.inl
      ⟨congrArg Prod.fst (hpair.trans hfixed), congrArg Prod.snd (hpair.trans hfixed)⟩)))
  · have hw (k : ℕ) : weight ((G^[k]) (x, m)) = weight (x, m) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', block_weight _ (hgood k), ih]
    obtain ⟨j, _, hj⟩ := hAvoid t
    change weight ((G^[j]) (state t)) ≠ weight (state t) at hj
    rw [hpair] at hj
    exact hj (hw j)

end OMA.R_oeis_a069198_R1_H1_R1
