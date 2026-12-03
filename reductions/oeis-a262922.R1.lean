import OMAStatements.S_oeis_a262922
import Mathlib

/-!
# Bounded slopes for the gcd recurrence

Two consecutive even update times cannot both be coprime steps if the
intervening update is also coprime. Thus every four updates include a
division by at least two. The resulting linear bound makes the list of
possible slopes finite for each putative quasiperiod. Comparing adjacent
arithmetic progressions further shows that slopes can only increase by
the period or drop by at least half.

Source: OEIS A262922, conjecture for the recurrence with R at least four.
-/
namespace OMA.R_oeis_a262922_R1
open OMA.S_oeis_a262922

private theorem odd_before {a m : ℕ} (h : a.gcd m = 1) (hm : 2 ∣ m) : ¬ 2 ∣ a := by
  intro ha
  have h2 := Nat.dvd_gcd ha hm
  rw [h] at h2
  omega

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

private theorem growth (R u n : ℕ) : sequence R u n ≤ u + 6*(n+R+6) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 4 ≤ n
    · obtain ⟨k,rfl⟩ : ∃ k, n = k+4 := ⟨n-4,by omega⟩
      have h0 := ih k (by omega)
      have h4 := four_step R u k
      omega
    · have h0 : sequence R u 0 = u := rfl
      have h1 := one_step R u 0
      have h2 := one_step R u 1
      have h3 := one_step R u 2
      norm_num only [Nat.reduceAdd] at h1 h2 h3
      interval_cases n <;> omega

private theorem linear_progression {a : ℕ → ℕ} {T N x : ℕ}
    (h : ∀ n ≥ N, a (n+2*T) + a n = 2*a (n+T)) (hx : N ≤ x) (k : ℕ) :
    (a (x+k*T) : ℤ) = a x + (k : ℤ)*((a (x+T) : ℤ)-a x) := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k hk hk1 =>
    have h2 := h (x+k*T) (by omega)
    have e1 : x+k*T+T = x+(k+1)*T := by ring
    have e2 : x+k*T+2*T = x+(k+2)*T := by ring
    rw [e1,e2] at h2
    have eqz : (a (x+(k+2)*T):ℤ) + a (x+k*T) = 2*a (x+(k+1)*T) := by exact_mod_cast h2
    push_cast at *
    linarith

private theorem affine_growth {R u T N x : ℕ} (h : ∀ n ≥ N,
    sequence R u (n+2*T) + sequence R u n = 2*sequence R u (n+T)) (hx : N ≤ x) :
    let d := sequence R u (x+T) - sequence R u x
    (∀ k, sequence R u (x+k*T) = sequence R u x+k*d) ∧ d ≤ 6*T := by
  let a := sequence R u
  have hz := linear_progression h hx
  have mono : a x ≤ a (x+T) := by
    by_contra! hn
    have hd : (a (x+T) : ℤ)-a x ≤ -1 := by omega
    have hm := mul_le_mul_of_nonneg_left hd (show 0 ≤ (a x + 1 : ℤ) by positivity)
    have hz0 := hz (a x+1)
    change (a (x+(a x+1)*T):ℤ) = a x + ((a x+1:ℕ):ℤ)*((a (x+T):ℤ)-a x) at hz0
    push_cast at hz0
    have hp : (0:ℤ) ≤ a (x+(a x+1)*T) := by positivity
    linarith
  let d := a (x+T)-a x
  have steps (k : ℕ) : a (x+k*T) = a x+k*d := by
    have hh := hz k
    change (a (x+k*T):ℤ) = a x + (k:ℤ)*((a (x+T):ℤ)-a x) at hh
    rw [← Nat.cast_sub mono] at hh
    exact_mod_cast hh
  refine ⟨steps,?_⟩
  change d ≤ 6*T
  by_contra! hb
  let k := u+6*(x+R+6)+1
  have hge := Nat.mul_le_mul_left k (show 6*T+1 ≤ d by omega)
  have hg := growth R u (x+k*T)
  change a (x+k*T) ≤ _ at hg
  rw [steps k] at hg
  have hlarge : u+6*(x+R+6) < k := by dsimp [k]; omega
  nlinarith only [hg,hge,hlarge,Nat.zero_le (a x)]

private theorem slope_step {R u T x b c d e : ℕ}
    (hx : ∀ k, sequence R u (x+k*T) = b+k*d)
    (hy : ∀ k, sequence R u (x+1+k*T) = c+k*e) :
    e = d+T ∨ 2*e ≤ d := by
  by_contra! hn
  obtain ⟨hne,hgt⟩ := hn
  have eventual_add (k : ℕ) (hk : b < k) :
      c+k*e = b+k*d+(x+k*T+2)+R := by
    have hxy : x+k*T+1=x+1+k*T := by omega
    by_cases hg : (sequence R u (x+k*T)).gcd (x+k*T+2) = 1
    · have hh : sequence R u (x+k*T+1) = sequence R u (x+k*T)+(x+k*T+2)+R := by
        rw [OMA.S_oeis_a262922.sequence, if_pos hg]
      rwa [hxy, hy, hx] at hh
    · have hh := contraction (R:=R) (u:=u) (n:=x+k*T) hg
      rw [hxy,hy,hx] at hh
      have hm := Nat.mul_le_mul_left k (show d+1 ≤ 2*e by omega)
      nlinarith only [hh,hm,hk,Nat.zero_le c]
  have h1 := eventual_add (b+1) (by omega)
  have h2 := eventual_add (b+2) (by omega)
  exact hne (by nlinarith only [h1,h2])

private theorem positive {u : ℕ} (hu : 0 < u) (R n : ℕ) : 0 < sequence R u n := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    rw [OMA.S_oeis_a262922.sequence]
    split
    · omega
    · exact Nat.div_pos (Nat.le_of_dvd ih (Nat.gcd_dvd_left _ _))
        (Nat.gcd_pos_of_pos_right _ (by omega))

private theorem large_values {u : ℕ} (hu : 0 < u) (R N : ℕ) :
    ∃ n ≥ N, n ≤ sequence R u n := by
  by_contra! hb
  let a := sequence R u
  have drop (k : ℕ) : a (N+k+1) < a (N+k) := by
    have hh := hb (N+k+1) (by omega)
    by_cases hg : (a (N+k)).gcd (N+k+2)=1
    · change sequence R u ((N+k)+1) < _ at hh
      rw [OMA.S_oeis_a262922.sequence, if_pos hg] at hh
      omega
    · have hc := contraction (R:=R) (u:=u) (n:=N+k) hg
      have hp := positive hu R (N+k)
      change 2*a (N+k+1) ≤ a (N+k) at hc
      change 0 < a (N+k) at hp
      omega
  have descent (k : ℕ) : a (N+k)+k ≤ a N := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hh := drop k
      change a (N+k+1)+(k+1) ≤ a N
      omega
  have hh := descent (a N+1)
  omega

private theorem high_slope {R u T N : ℕ} (hu : 0 < u) (hT : 0 < T)
    (d : ℕ → Fin (6*T+1))
    (h : ∀ n k, sequence R u (N+n+k*T) = sequence R u (N+n)+k*(d n).val) :
    ∃ r < T, T ≤ (d r).val := by
  by_contra! low
  let B := ∑ r ∈ Finset.range T, sequence R u (N+r)
  obtain ⟨n,hn,ha⟩ := large_values hu R (N+(B+1)*T)
  let k := (n-N)/T
  let r := (n-N)%T
  have hr : r < T := Nat.mod_lt _ hT
  have hn' : n = N+r+k*T := by
    have hdiv := Nat.mod_add_div (n-N) T
    have hmul : (B+1)*T ≥ 0 := Nat.zero_le _
    dsimp [r,k]
    rw [Nat.mul_comm T] at hdiv
    omega
  have hk : B+1 ≤ k := (Nat.le_div_iff_mul_le hT).2 (by omega)
  have hb : sequence R u (N+r) ≤ B :=
    Finset.single_le_sum (f:=fun i => sequence R u (N+i))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hr)
  have hm := Nat.mul_le_mul_left k (show (d r).val+1 ≤ T from low r hr)
  rw [hn', h] at ha
  nlinarith only [ha,hb,hm,hk,Nat.zero_le (N+r)]

/-- Local conditions on the slopes of the affine progressions. -/
private def Template (R u T N : ℕ) (d : ℕ → Fin (6*T+1)) : Prop :=
  (∀ n, d (n+T) = d n) ∧
  (∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val) ∧
  (∀ n, (d (n+1)).val = (d n).val+T ∨ 2*(d (n+1)).val ≤ (d n).val) ∧
  ∃ r < T, T ≤ (d r).val

/-- All residue classes escape to infinity. -/
def H1 : Prop := ∀ R u T N : ℕ, 4 ≤ R → 0 < u → 0 < T →
  ∀ d : ℕ → Fin (6*T+1), (
    (∀ n, d (n+T) = d n) ∧
    (∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val) ∧
    (∀ n, (d (n+1)).val = (d n).val+T ∨ 2*(d (n+1)).val ≤ (d n).val) ∧
    ∃ r < T, T ≤ (d r).val) → (∀ n, 0 < (d n).val) → False

/-- A constant residue class coexists with a class of slope at least one
per original sequence index. -/
def H2 : Prop := ∀ R u T N : ℕ, 4 ≤ R → 0 < u → 0 < T →
  ∀ d : ℕ → Fin (6*T+1), (
    (∀ n, d (n+T) = d n) ∧
    (∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val) ∧
    (∀ n, (d (n+1)).val = (d n).val+T ∨ 2*(d (n+1)).val ≤ (d n).val) ∧
    ∃ r < T, T ≤ (d r).val) → (∃ n, (d n).val = 0) → False

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a262922.main := by
  intro h1 h2 R u hR hu hqp
  obtain ⟨T,N,hT,h⟩ := hqp
  let a := sequence R u
  let d (n : ℕ) : Fin (6*T+1) :=
    ⟨a (N+n+T)-a (N+n), Nat.lt_succ_of_le (affine_growth h (x:=N+n) (by omega)).2⟩
  have steps (n k : ℕ) : a (N+n+k*T) = a (N+n) + k*(d n).val :=
    (affine_growth h (x:=N+n) (by omega)).1 k
  have step (n : ℕ) : a (N+n+T) = a (N+n)+(d n).val := by
    simpa using steps n 1
  have template : Template R u T N d := by
    refine ⟨?_,step,?_,high_slope hu hT d steps⟩
    · intro n
      apply Fin.ext
      have hz := h (N+n) (by omega)
      change a (N+n+2*T) + a (N+n) = 2*a (N+n+T) at hz
      have ht : N+(n+T)+T=N+n+2*T := by omega
      have ht' : N+(n+T)=N+n+T := by omega
      dsimp only [d]
      rw [ht, ht']
      omega
    · intro n
      apply slope_step (R:=R) (u:=u) (x:=N+n) (b:=a (N+n)) (c:=a (N+(n+1)))
      · exact steps n
      · intro k
        simpa only [Nat.add_assoc] using steps (n+1) k
  by_cases hz : ∃ n, (d n).val = 0
  · exact h2 R u T N hR hu hT d template hz
  · exact h1 R u T N hR hu hT d template (fun n => Nat.pos_of_ne_zero (fun hn => hz ⟨n,hn⟩))

end OMA.R_oeis_a262922_R1
