import OMAReductions.R_oeis_a262922_R1


/-!
# Reduction oeis-a262922.R1.H1.R2 — the reset-free case, split by `gcd T 6`

Step `H1` of the merged reduction `R1` (`d` has no vanishing slope) is split
into the three remaining configurations:

* `H2`: `2 ∣ T`;
* `H3`: `3 ∣ T` and `¬ 2 ∣ T`;
* `H1`: `T.gcd 6 = 1` — PROVED in this file (see `coprime_case`), so this step
  is a theorem, not an assumption;
* and `main` derives `R1.H1` from all three.

The split is exhaustive: `2 ∤ T` and `3 ∤ T` give `T.gcd 6 = 1`.

## The coprime case

Fix a residue class `j`, put `A j := sequence R u (N+j)`, `δ j := (d j).val`,
`c := N+j+2`, and `g k := (sequence R u (N+j+k*T)).gcd (N+j+k*T+2)`.  Since
`sequence R u (N+j+k*T) = A j + k*δ j` and its successor is `A (j+1) + k*δ (j+1)`:

* an addition (`g k = 1`) forces, at two different `k`, `δ (j+1) = δ j + T` and
  then `A (j+1) = A j + N+j+2+R`;
* a division (`g k ≥ 2`) gives `A j + k*δ j = g k * (A (j+1) + k*δ (j+1))`.

Two additions together with one division are impossible: substituting the two
addition identities into the division identity gives
`(g k - 1)*A j + g k*(N+j+2+R) + k*((g k - 1)*δ j + g k*T) = 0`, a sum of
nonnegative terms with `(g k - 1)*A j > 0`.  Hence every class is eventually
additive or eventually divisive.

In the divisive case `g k = (A j + k*δ j)/(A (j+1) + k*δ (j+1))` for all large
`k`; consecutive such values differ by
`|δ j*A (j+1) - A j*δ (j+1)| / ((A (j+1)+k*δ (j+1))*(A (j+1)+(k+1)*δ (j+1)))`,
which is `< 1` for `k` large, so the integer sequence `g k` is eventually
constant `= g ≥ 2`.  Then `g ∣ N+j+k*T+2` for all large `k`, hence `g ∣ T` and
`g ∣ N+j+2`.  So `gcd(T, N+j+2) = 1` forces the class to be additive.

If `T.gcd 6 = 1`, take `x := 1 + q*T ≥ N+2` and `j := x - N - 2`; then
`N+j+i+2 = x+i` and `gcd(T, x+i) = gcd(T, 1+i) ∈ {1,1,1,1}` for `i = 0,1,2,3`
(`T` odd, `3 ∤ T`).  Hence classes `j, j+1, j+2, j+3` are eventually additive,
so for large `k` the four consecutive steps at `N+j+k*T` are additions:
`a(n+4) = a n + 4n + 14 + 4R`, contradicting the four-step bound
`2*a(n+4) ≤ a n + 6*(n+R+5)` of `R1` for `R ≥ 4`.

## Credit and provenance

This submission's contribution is the affine-class extension: the eventual-add/eventual-divide
dichotomy per residue class (`no_mixed`, `class_additive`), the constant-divisor argument inside
a class (`g | T` and `g | N+j+2`), and the assembly `main : H1 -> H2 -> H3 -> R1.H1`.

Reused earlier work, by path and with credit:
* `reductions/oeis-a262922.R1.lean` (merged): the recurrence bounds used here are restated
  privately (`one_step`, `contraction`, `odd_before`, `hit_even`, `four_step`, `positive`)
  because the originals are `private` there; `four_step` is exactly the merged four-step bound.
* `work/PeriodDiv6.lean` (project work file, 2026-12-07; related PR #208011):
  the constant-divisor lemma (a division class has a divisor dividing both the period and the
  offset) and the four-consecutive-additions contradiction are that file's argument,
transported here from the sequence level to the per-class affine progressions.
* The reset-free period must be even or divisible by three, and the surviving cases are exactly
  `2 | T` (this file's `H2`) and `3 | T` with `T` odd (this file's `H3`).

Credit: @MBimrose
-/

namespace OMA.R_oeis_a262922_R1_H1_R2

open OMA.S_oeis_a262922

private theorem one_step (R u n : ℕ) :
    sequence R u (n+1) ≤ sequence R u n + (n+2) + R := by
  rw [OMA.S_oeis_a262922.sequence]
  split
  · exact le_rfl
  · exact (Nat.div_le_self _ _).trans (by omega)

private theorem contraction {R u n : ℕ} (h : (sequence R u n).gcd (n+2) ≠ 1) :
    2 * sequence R u (n+1) ≤ sequence R u n := by
  rw [OMA.S_oeis_a262922.sequence, if_neg h]
  let g := (sequence R u n).gcd (n+2)
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have h2 : 2 ≤ g := by dsimp [g] at *; omega
  have hle := Nat.mul_le_mul_right (sequence R u n / g) h2
  exact hle.trans (by simpa only [Nat.mul_comm g] using Nat.div_mul_le_self (sequence R u n) g)

private theorem odd_before {a m : ℕ} (h : a.gcd m = 1) (hm : 2 ∣ m) : ¬ 2 ∣ a := by
  intro ha
  have h2 := Nat.dvd_gcd ha hm
  rw [h] at h2
  omega

private theorem hit_even {R u n : ℕ} (he : 2 ∣ n) :
    ¬ ((sequence R u n).gcd (n+2) = 1 ∧
       (sequence R u (n+1)).gcd (n+3) = 1 ∧
       (sequence R u (n+2)).gcd (n+4) = 1) := by
  rintro ⟨h0,h1,h2⟩
  have ha := odd_before h0 (by omega)
  have hc := odd_before h2 (by omega)
  have b : sequence R u (n+1) = sequence R u n + (n+2) + R := by
    rw [OMA.S_oeis_a262922.sequence, if_pos h0]
  have c : sequence R u (n+2) = sequence R u (n+1) + (n+3) + R := by
    rw [OMA.S_oeis_a262922.sequence, if_pos h1]
  omega

private theorem four_step (R u n : ℕ) :
    2 * sequence R u (n+4) ≤ sequence R u n + 6*(n+R+5) := by
  have b0 := one_step R u n
  have b1 := one_step R u (n+1)
  have b2 := one_step R u (n+2)
  have b3 := one_step R u (n+3)
  simp only [Nat.add_assoc, Nat.reduceAdd] at b0 b1 b2 b3
  by_cases h0 : (sequence R u n).gcd (n+2) = 1
  · by_cases h1 : (sequence R u (n+1)).gcd (n+3) = 1
    · by_cases h2 : (sequence R u (n+2)).gcd (n+4) = 1
      · have he : ¬ 2 ∣ n := fun he => hit_even he ⟨h0,h1,h2⟩
        have h3 : (sequence R u (n+3)).gcd (n+5) ≠ 1 :=
          fun h3 => hit_even (n:=n+1) (by omega) ⟨h1,h2,h3⟩
        have hc := contraction (n:=n+3) h3
        simp only [Nat.add_assoc, Nat.reduceAdd] at hc
        omega
      · have hc := contraction (n:=n+2) h2
        simp only [Nat.add_assoc, Nat.reduceAdd] at hc
        omega
    · have hc := contraction (n:=n+1) h1
      simp only [Nat.add_assoc, Nat.reduceAdd] at hc
      omega
  · have hc := contraction (n:=n) h0
    omega

private theorem positive {u : ℕ} (hu : 0 < u) (R n : ℕ) : 0 < sequence R u n := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    rw [OMA.S_oeis_a262922.sequence]
    split
    · omega
    · exact Nat.div_pos (Nat.le_of_dvd ih (Nat.gcd_dvd_left _ _))
        (Nat.gcd_pos_of_pos_right _ (by omega))


/-- The reset-free template with `2 ∣ T`. -/
def H2 : Prop :=
  ∀ R u T N : ℕ, 4 ≤ R → 0 < u → 0 < T → 2 ∣ T →
  ∀ d : ℕ → Fin (6*T+1), (
    (∀ n, d (n+T) = d n) ∧
    (∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val) ∧
    (∀ n, (d (n+1)).val = (d n).val+T ∨ 2*(d (n+1)).val ≤ (d n).val) ∧
    ∃ r < T, T ≤ (d r).val) →
    (∀ n, 0 < (d n).val) → False

/-- The reset-free template with `3 ∣ T` and `¬ 2 ∣ T`. -/
def H3 : Prop :=
  ∀ R u T N : ℕ, 4 ≤ R → 0 < u → 0 < T → ¬ 2 ∣ T → 3 ∣ T →
  ∀ d : ℕ → Fin (6*T+1), (
    (∀ n, d (n+T) = d n) ∧
    (∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val) ∧
    (∀ n, (d (n+1)).val = (d n).val+T ∨ 2*(d (n+1)).val ≤ (d n).val) ∧
    ∃ r < T, T ≤ (d r).val) →
    (∀ n, 0 < (d n).val) → False

/-- The reset-free template with `T` coprime to `6` — proved here. -/
def H1 : Prop :=
  ∀ R u T N : ℕ, 4 ≤ R → 0 < u → 0 < T → T.gcd 6 = 1 →
  ∀ d : ℕ → Fin (6*T+1), (
    (∀ n, d (n+T) = d n) ∧
    (∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val) ∧
    (∀ n, (d (n+1)).val = (d n).val+T ∨ 2*(d (n+1)).val ≤ (d n).val) ∧
    ∃ r < T, T ≤ (d r).val) →
    (∀ n, 0 < (d n).val) → False

set_option maxHeartbeats 4000000 in
theorem coprime_case : H1 := by
  intro R u T N hR hu hT hgcd d hd hpos
  obtain ⟨hper, hseq0, hstep0, hhigh⟩ := hd
  have hδper : ∀ n, (d (n+T)).val = (d n).val := fun n => by rw [hper n]
  have hδmul : ∀ n k, (d (n + k*T)).val = (d n).val := by
    intro n k
    induction k with
    | zero => simp
    | succ k ih =>
        have hidx : n + (k+1)*T = (n + k*T) + T := by ring
        rw [hidx, hδper, ih]
  have haff : ∀ n k, sequence R u (N+n+k*T) = sequence R u (N+n) + k*(d n).val := by
    intro n k
    induction k with
    | zero => simp
    | succ k ih =>
        have hidx : N + n + (k+1)*T = N + (n + k*T) + T := by ring
        have hidx2 : N + (n + k*T) = N + n + k*T := by ring
        calc sequence R u (N + n + (k+1)*T)
            = sequence R u (N + (n + k*T) + T) := by rw [hidx]
          _ = sequence R u (N + (n + k*T)) + (d (n + k*T)).val := hseq0 (n + k*T)
          _ = sequence R u (N + n + k*T) + (d (n + k*T)).val := by rw [hidx2]
          _ = (sequence R u (N + n) + k*(d n).val) + (d n).val := by rw [ih, hδmul n k]
          _ = sequence R u (N + n) + (k+1)*(d n).val := by ring
  have hsucc : ∀ j k, sequence R u (N+j+k*T+1) = sequence R u (N+(j+1)) + k*(d (j+1)).val := by
    intro j k
    have hidx : N+j+k*T+1 = N+(j+1)+k*T := by ring
    rw [hidx, haff (j+1) k]
  have hAddSeq : ∀ m, (sequence R u m).gcd (m+2) = 1 →
      sequence R u (m+1) = sequence R u m + (m+2) + R := by
    intro m h; rw [OMA.S_oeis_a262922.sequence, if_pos h]
  have hDivSeq : ∀ m, (sequence R u m).gcd (m+2) ≠ 1 →
      sequence R u (m+1) = sequence R u m / (sequence R u m).gcd (m+2) := by
    intro m h; rw [OMA.S_oeis_a262922.sequence, if_neg h]
  -- no class admits two addition steps and a division step
  have no_mixed : ∀ j k1 k2 k3 : ℕ, k1 ≠ k2 →
      (sequence R u (N+j+k1*T)).gcd (N+j+k1*T+2) = 1 →
      (sequence R u (N+j+k2*T)).gcd (N+j+k2*T+2) = 1 →
      (sequence R u (N+j+k3*T)).gcd (N+j+k3*T+2) ≠ 1 → False := by
    intro j k1 k2 k3 hne h1 h2 h3
    have e1 : sequence R u (N+(j+1)) + k1*(d (j+1)).val
        = sequence R u (N+j) + k1*(d j).val + (N+j+k1*T+2) + R := by
      have h := hAddSeq (N+j+k1*T) h1
      rw [hsucc j k1, haff j k1] at h
      exact h
    have e2 : sequence R u (N+(j+1)) + k2*(d (j+1)).val
        = sequence R u (N+j) + k2*(d j).val + (N+j+k2*T+2) + R := by
      have h := hAddSeq (N+j+k2*T) h2
      rw [hsucc j k2, haff j k2] at h
      exact h
    have hδ : (d (j+1)).val = (d j).val + T := by
      have hk : ((k1:ℤ) - (k2:ℤ)) ≠ 0 := by
        have : (k1:ℤ) ≠ (k2:ℤ) := by exact_mod_cast hne
        omega
      have hmain : ((k1:ℤ) - (k2:ℤ)) * (((d j).val:ℤ) + (T:ℤ) - ((d (j+1)).val:ℤ)) = 0 := by
        have h1' : ((sequence R u (N+(j+1)) : ℕ) : ℤ) + (k1:ℤ)*((d (j+1)).val:ℤ)
            = ((sequence R u (N+j) : ℕ) : ℤ) + (k1:ℤ)*((d j).val:ℤ)
              + ((N:ℤ)+j+(k1:ℤ)*(T:ℤ)+2) + (R:ℤ) := by
          have := e1
          push_cast at this ⊢
          linarith
        have h2' : ((sequence R u (N+(j+1)) : ℕ) : ℤ) + (k2:ℤ)*((d (j+1)).val:ℤ)
            = ((sequence R u (N+j) : ℕ) : ℤ) + (k2:ℤ)*((d j).val:ℤ)
              + ((N:ℤ)+j+(k2:ℤ)*(T:ℤ)+2) + (R:ℤ) := by
          have := e2
          push_cast at this ⊢
          linarith
        nlinarith only [h1', h2']
      have hX : ((d j).val:ℤ) + T - ((d (j+1)).val:ℤ) = 0 := by
        rcases mul_eq_zero.mp hmain with h | h
        · exact absurd h hk
        · exact h
      omega
    have hA : sequence R u (N+(j+1)) = sequence R u (N+j) + N+j+2+R := by
      rw [hδ, Nat.mul_add] at e1
      omega
    have h3g : (sequence R u (N+j+k3*T)).gcd (N+j+k3*T+2) ≠ 1 := h3
    have hdm := hDivSeq (N+j+k3*T) h3g
    have hmul : (sequence R u (N+j+k3*T)).gcd (N+j+k3*T+2) * sequence R u (N+j+k3*T+1)
        = sequence R u (N+j+k3*T) := by
      rw [hdm, Nat.mul_comm ((sequence R u (N+j+k3*T)).gcd (N+j+k3*T+2))]
      exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    have hp := Nat.gcd_pos_of_pos_right (sequence R u (N+j+k3*T)) (by omega : 0 < N+j+k3*T+2)
    have hg2 : 2 ≤ (sequence R u (N+j+k3*T)).gcd (N+j+k3*T+2) := by omega
    have hposA : 0 < sequence R u (N+j) := positive hu R (N+j)
    nlinarith [hmul, hsucc j k3, haff j k3, hA, hδ, hg2, hposA, hR,
      Nat.zero_le k3, Nat.zero_le (d j).val, Nat.zero_le N, Nat.zero_le j]
  -- eventually the steps of a class with `gcd (T, N+j+2) = 1` are all additions
  have key : ∀ j, T.gcd (N+j+2) = 1 →
      ∃ K, ∀ k ≥ K, (sequence R u (N+j+k*T)).gcd (N+j+k*T+2) = 1 := by
    intro j hgc
    by_cases hAdd : ∃ K, ∀ k ≥ K, (sequence R u (N+j+k*T)).gcd (N+j+k*T+2) = 1
    · exact hAdd
    · exfalso
      have hdiv_unb : ∀ K, ∃ k ≥ K, (sequence R u (N+j+k*T)).gcd (N+j+k*T+2) ≠ 1 := by
        intro K
        by_contra hno
        push_neg at hno
        exact hAdd ⟨K, hno⟩
      have hdiv_ev : ∃ K, ∀ k ≥ K, (sequence R u (N+j+k*T)).gcd (N+j+k*T+2) ≠ 1 := by
        by_contra hno
        push_neg at hno
        obtain ⟨k1, hk1a, hk1⟩ := hno 0
        obtain ⟨k2, hk2a, hk2⟩ := hno (k1+1)
        obtain ⟨k3, hk3a, hk3⟩ := hdiv_unb 0
        exact no_mixed j k1 k2 k3 (by omega) hk1 hk2 hk3
      obtain ⟨K0, hK0⟩ := hdiv_ev
      have hdiv_id : ∀ k, K0 ≤ k → sequence R u (N+j) + k*(d j).val
          = (sequence R u (N+j+k*T)).gcd (N+j+k*T+2)
            * (sequence R u (N+(j+1)) + k*(d (j+1)).val) := by
        intro k hk
        have hne1 := hK0 k hk
        have hdm := hDivSeq (N+j+k*T) hne1
        have hc : (sequence R u (N+j+k*T)).gcd (N+j+k*T+2) * sequence R u (N+j+k*T+1)
            = sequence R u (N+j+k*T) := by
          rw [hdm, Nat.mul_comm ((sequence R u (N+j+k*T)).gcd (N+j+k*T+2))]
          exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
        rw [hsucc j k] at hc
        exact (hc.trans (haff j k)).symm
      -- consecutive divisors agree, far out: a fixed difference over a growing denominator
      set Cn : ℕ := (d j).val * sequence R u (N+(j+1)) + (d (j+1)).val * sequence R u (N+j) with hCndef
      set K1 : ℕ := K0 + Cn + 2 with hK1def
      have hconst : ∀ k, K1 ≤ k →
          (sequence R u (N+j+(k+1)*T)).gcd (N+j+(k+1)*T+2)
            = (sequence R u (N+j+k*T)).gcd (N+j+k*T+2) := by
        intro k hk
        have hk0 : K0 ≤ k := by omega
        have hk1 : K0 ≤ k + 1 := by omega
        have e1 := hdiv_id k hk0
        have e2 := hdiv_id (k+1) hk1
        set A : ℤ := ((sequence R u (N+j) : ℕ) : ℤ) with hAdef
        set B : ℤ := ((sequence R u (N+(j+1)) : ℕ) : ℤ) with hBdef
        set D : ℤ := (((d j).val : ℕ) : ℤ) with hDdef
        set E : ℤ := (((d (j+1)).val : ℕ) : ℤ) with hEdef
        set gg : ℤ := (((sequence R u (N+j+k*T)).gcd (N+j+k*T+2) : ℕ) : ℤ) with hggdef
        set gg1 : ℤ := (((sequence R u (N+j+(k+1)*T)).gcd (N+j+(k+1)*T+2) : ℕ) : ℤ) with hgg1def
        have e1z : A + (k:ℤ)*D = gg * (B + (k:ℤ)*E) := by
          rw [hAdef, hBdef, hDdef, hEdef, hggdef]
          exact_mod_cast e1
        have e2z : A + ((k:ℤ)+1)*D = gg1 * (B + ((k:ℤ)+1)*E) := by
          rw [hAdef, hBdef, hDdef, hEdef, hgg1def]
          push_cast
          exact_mod_cast e2
        have hdiff : (gg1 - gg) * ((B + (k:ℤ)*E) * (B + ((k:ℤ)+1)*E)) = D*B - E*A := by
          have h := congrArg (fun t : ℤ => (B + (k:ℤ)*E) * t) e2z
          have h' := congrArg (fun t : ℤ => (B + ((k:ℤ)+1)*E) * t) e1z
          nlinarith only [h, h']
        have hBpos : 0 < B := by
          rw [hBdef]; exact_mod_cast positive hu R (N+(j+1))
        have hEpos : 0 < E := by
          rw [hEdef]; exact_mod_cast hpos (j+1)
        have hApos : 0 ≤ A := by rw [hAdef]; exact_mod_cast Nat.zero_le _
        have hDpos : 0 ≤ D := by rw [hDdef]; exact_mod_cast Nat.zero_le _
        have hkK : (k:ℤ) ≥ (Cn:ℤ) + 2 := by
          have h2 : Cn + 2 ≤ k := by omega
          exact_mod_cast h2
        have hCn : Cn = (d j).val * sequence R u (N+(j+1)) + (d (j+1)).val * sequence R u (N+j) := rfl
        have hABS : |D*B - E*A| ≤ D*B + E*A := by
          rw [abs_le]; constructor <;> nlinarith
        have hDEN : (B + (k:ℤ)*E) * (B + ((k:ℤ)+1)*E) > |D*B - E*A| := by
          have h1 : (B + (k:ℤ)*E) ≥ (k:ℤ) := by nlinarith
          have h2 : (B + ((k:ℤ)+1)*E) ≥ 1 := by nlinarith
          have hCnD : D*B + E*A ≤ (Cn:ℤ) := by
            rw [hCn]; push_cast [hAdef, hBdef, hDdef, hEdef]; ring_nf
            have : ((sequence R u (N+j) : ℕ) * (d (j+1)).val : ℕ) ≤ ((sequence R u (N+j) * (d (j+1)).val : ℕ) : ℤ) := by omega
            omega
          nlinarith only [h1, h2, hABS, hCnD, hkK]
        have hDENpos : (0:ℤ) < (B + (k:ℤ)*E) * (B + ((k:ℤ)+1)*E) := by
          have hk0 : (0:ℤ) ≤ (k:ℤ) := by exact_mod_cast Nat.zero_le k
          have hkE : (0:ℤ) ≤ (k:ℤ)*E := mul_nonneg hk0 (le_of_lt hEpos)
          have hkE2 : (0:ℤ) ≤ ((k:ℤ)+1)*E := mul_nonneg (by linarith) (le_of_lt hEpos)
          have h1 : (0:ℤ) < B + (k:ℤ)*E := by linarith
          have h2 : (0:ℤ) < B + ((k:ℤ)+1)*E := by linarith
          exact mul_pos h1 h2
        have hgg : gg1 - gg = 0 := by
          by_contra hne
          have h1 : (1:ℤ) ≤ |gg1 - gg| := Int.one_le_abs hne
          have h2 : |D*B - E*A| = |gg1 - gg| * |(B + (k:ℤ)*E) * (B + ((k:ℤ)+1)*E)| := by
            rw [← hdiff, abs_mul]
          have h3 : |(B + (k:ℤ)*E) * (B + ((k:ℤ)+1)*E)|
              = (B + (k:ℤ)*E) * (B + ((k:ℤ)+1)*E) := abs_of_nonneg (by nlinarith)
          rw [h3] at h2
          have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hDENpos)
          rw [one_mul] at hmul
          nlinarith only [hmul, h2, hDEN]
        have hfin : gg1 = gg := by omega
        rw [hggdef, hgg1def] at hfin
        exact_mod_cast hfin
      -- from the constant tail, the fixed divisor divides both T and N+j+2
      set g : ℕ := (sequence R u (N+j+K1*T)).gcd (N+j+K1*T+2) with hgdef
      have htail : ∀ k, K1 ≤ k → (sequence R u (N+j+k*T)).gcd (N+j+k*T+2) = g := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => rw [hgdef]
        | succ k hk ih => rw [hconst k hk, ih]
      have hgg2 : 2 ≤ g := by
        have hne := hK0 K1 (by omega)
        rw [hgdef]
        have hposg : 0 < (sequence R u (N+j+K1*T)).gcd (N+j+K1*T+2) :=
          Nat.gcd_pos_of_pos_right _ (by omega)
        omega
      have hdg : g ∣ (N+j+K1*T+2) := by
        rw [← htail K1 (by omega)]
        exact Nat.gcd_dvd_right _ _
      have hdg' : g ∣ (N+j+(K1+1)*T+2) := by
        rw [← htail (K1+1) (by omega)]
        exact Nat.gcd_dvd_right _ _
      have hdT : g ∣ T := by
        have h1 : N+j+(K1+1)*T+2 = T + (N+j+K1*T+2) := by ring
        rw [h1] at hdg'
        exact (Nat.dvd_add_iff_left hdg).mpr hdg'
      have hdc : g ∣ N+j+2 := by
        have h1 : N+j+K1*T+2 = (N+j+2) + K1*T := by ring
        rw [h1] at hdg
        have hmulT : g ∣ K1*T := Nat.dvd_trans hdT (dvd_mul_left T K1)
        exact (Nat.dvd_add_iff_left hmulT).mpr hdg
      have hggcd : g ∣ T.gcd (N+j+2) := Nat.dvd_gcd hdT hdc
      rw [hgc] at hggcd
      have hg1 : g ≤ 1 := Nat.le_of_dvd (by norm_num) hggcd
      omega
  -- T coprime to 6 gives four consecutive additive classes
  have h2dvd : T.gcd 2 = 1 := by
    have hd : T.gcd 2 ∣ T.gcd 6 :=
      Nat.dvd_gcd (Nat.gcd_dvd_left T 2) (Nat.dvd_trans (Nat.gcd_dvd_right T 2) (by norm_num))
    rw [hgcd] at hd
    have hpos : 0 < T.gcd 2 := Nat.gcd_pos_of_pos_left 2 hT
    exact Nat.le_antisymm (Nat.le_of_dvd (by norm_num) hd) hpos
  have h3dvd : T.gcd 3 = 1 := by
    have hd : T.gcd 3 ∣ T.gcd 6 :=
      Nat.dvd_gcd (Nat.gcd_dvd_left T 3) (Nat.dvd_trans (Nat.gcd_dvd_right T 3) (by norm_num))
    rw [hgcd] at hd
    have hpos : 0 < T.gcd 3 := Nat.gcd_pos_of_pos_left 3 hT
    exact Nat.le_antisymm (Nat.le_of_dvd (by norm_num) hd) hpos
  have h4dvd : T.gcd 4 = 1 := by
    have hodd : ¬ 2 ∣ T.gcd 4 := by
      intro h2
      have h2T : 2 ∣ T := Nat.dvd_trans h2 (Nat.gcd_dvd_left T 4)
      have h2g : 2 ∣ T.gcd 2 := Nat.dvd_gcd h2T (by norm_num)
      have hge : 2 ≤ T.gcd 2 := Nat.le_of_dvd (by norm_num) h2g
      omega
    have hdvd4 : T.gcd 4 ∣ 4 := Nat.gcd_dvd_right T 4
    have hle : T.gcd 4 ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd4
    have hpos4 : 0 < T.gcd 4 := Nat.gcd_pos_of_pos_left 4 hT
    interval_cases h : T.gcd 4 <;> omega
  have hx1 : ∃ q : ℕ, N + 2 ≤ 1 + q*T := ⟨N + 1, by nlinarith⟩
  obtain ⟨q, hq⟩ := hx1
  set x : ℕ := 1 + q*T with hxdef
  set j0 : ℕ := x - N - 2 with hj0def
  have hj0 : x = N + j0 + 2 := by omega
  have hcop : ∀ i ≤ 3, T.gcd (N + j0 + i + 2) = 1 := by
    intro i hi
    have hxi : N + j0 + i + 2 = x + i := by omega
    rw [hxi]
    have hxq : x + i = (1 + i) + q*T := by rw [hxdef]; ring
    rw [hxq, show T.gcd ((1+i) + q*T) = T.gcd (1+i) from Nat.gcd_add_mul_right_right T (1+i) q]
    interval_cases i
    · simpa using Nat.gcd_one_right T
    · simpa using h2dvd
    · simpa [show (1:ℕ)+1+1 = 3 by norm_num] using h3dvd
    · simpa [show (1:ℕ)+1+1+1 = 4 by norm_num] using h4dvd
  obtain ⟨K0', hK0'⟩ := key j0 (hcop 0 (by norm_num))
  obtain ⟨K1', hK1'⟩ := key (j0+1) (hcop 1 (by norm_num))
  obtain ⟨K2', hK2'⟩ := key (j0+2) (hcop 2 (by norm_num))
  obtain ⟨K3', hK3'⟩ := key (j0+3) (hcop 3 (by norm_num))
  set K : ℕ := K0' + K1' + K2' + K3' with hKdef
  set n : ℕ := N + j0 + K*T with hndef
  have hfour : ∀ i ≤ 3, (sequence R u (n+i)).gcd (n+i+2) = 1 := by
    intro i hi
    have hidx : N + (j0+i) + K*T = n + i := by omega
    interval_cases i
    · exact hK0' K (by omega) 
    · have := hK1' K (by omega); rwa [hidx] at this
    · have := hK2' K (by omega); rwa [hidx] at this
    · have := hK3' K (by omega); rwa [hidx] at this
  have hadd4 : ∀ i ≤ 3, sequence R u (n+i+1) = sequence R u (n+i) + (n+i+2) + R := by
    intro i hi
    exact hAddSeq (n+i) (hfour i hi)
  have hbig : sequence R u (n+4) = sequence R u n + 4*n + 14 + 4*R := by
    have e0 : sequence R u (n+1) = sequence R u n + (n+2) + R := by
      simpa using hadd4 0 (by norm_num)
    have e1 : sequence R u (n+2) = sequence R u (n+1) + (n+3) + R := by
      simpa using hadd4 1 (by norm_num)
    have e2 : sequence R u (n+3) = sequence R u (n+2) + (n+4) + R := by
      simpa using hadd4 2 (by norm_num)
    have e3 : sequence R u (n+4) = sequence R u (n+3) + (n+5) + R := by
      simpa using hadd4 3 (by norm_num)
    rw [e3, e2, e1, e0]
    ring
  have hfs := four_step R u n
  have hp := positive hu R n
  omega

/-- `T` odd and not divisible by `3` is coprime to `6`. -/
theorem gcd_six_of_odd_three {T : ℕ} (hT : 0 < T) (h2 : ¬ 2 ∣ T) (h3 : ¬ 3 ∣ T) :
    T.gcd 6 = 1 := by
  have h2c : Nat.Coprime T 2 := by
    rw [Nat.coprime_comm]
    exact (Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 2)).mpr h2
  have h3c : Nat.Coprime T 3 := by
    rw [Nat.coprime_comm]
    exact (Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 3)).mpr h3
  have h6 : Nat.Coprime T 6 := by
    rw [show (6:ℕ) = 2*3 by norm_num, Nat.coprime_mul_iff_right]
    exact ⟨h2c, h3c⟩
  exact h6

theorem main : H1 → H2 → H3 → OMA.R_oeis_a262922_R1.H1 := by
  intro h1 h2 h3 R u T N hR hu hT d hd hpos
  by_cases h2d : 2 ∣ T
  · exact h2 R u T N hR hu hT h2d d hd hpos
  · by_cases h3d : 3 ∣ T
    · exact h3 R u T N hR hu hT h2d h3d d hd hpos
    · exact h1 R u T N hR hu hT (gcd_six_of_odd_three hT h2d h3d) d hd hpos

end OMA.R_oeis_a262922_R1_H1_R2
