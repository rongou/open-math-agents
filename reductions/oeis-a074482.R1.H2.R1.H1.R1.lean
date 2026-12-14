import OMAReductions.R_oeis_a074482_R1_H2_R1

/-! A finite growth test for A074482.
At positive index k put m = k+n and Q(k) = b n k / (m+1).
The mesh lemma below only needs Q at the two ends of a window. A deficit
forces an exact ray at one of J specified indices with a prescribed slope.
The open questions are about visits below a quadratic envelope and about
growth over finite intervals starting at such visits.
-/

namespace OMA.R_oeis_a074482_R1_H2_R1_H1_R1

open OMA.S_oeis_a074482

/-- Arbitrarily late visits below a quadratic envelope. -/
def H1 : Prop :=
  ∀ n : ℕ, 16 ≤ n → ∀ N : ℕ, ∃ k ≥ N, 8*(b n k/(k+n+1)+1) ≤ k+n

/-- At sufficiently late low starts there is a window with slow net growth.
No bound on the number of quotient changes inside the window is assumed. -/
def H2 : Prop :=
  ∀ n : ℕ, 16 ≤ n → ∃ N : ℕ, ∀ k ≥ N, 8*(b n k/(k+n+1)+1) ≤ k+n →
    ∃ J L : ℕ, 0 < J ∧ 4*(b n k/(k+n+1)+J)+4 ≤ k+n ∧ k+2*L*J+n+1 < 2^L ∧
      b n (k+2*L*J)/(k+2*L*J+n+1) < b n k/(k+n+1)+J

section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/proofs/oeis-a074482.R1.H2.R1.H2.lean#L17-L28 (via LTS Wiki)
private theorem rt_barrier {P t v : Nat} (ht : 4*P+4 ≤ t) (hv : P*(t+1) ≤ v) :
    P*(t+2) ≤ v+v%t := by
  rw [Nat.mul_add, Nat.mul_one] at hv
  rw [Nat.mul_add]
  by_cases large : P*t+t ≤ v
  · omega
  let r := v-P*t
  have hr : v = P*t+r := by dsimp [r]; omega
  have hrlt : r < t := by omega
  have hrem : v%t = r := by
    rw [hr, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrlt]
  omega

set_option maxHeartbeats 1000000 in
/-- On a long constant-quotient interval, both possible errors from a stable ray
grow by doubling. This uses the finite plateau argument from the A074482 desk
note 895232 by @amp2600 (2026-12-01), with the modulus written as `k+i+n`. -/
private theorem flat_hit (n k q L : ℕ) (hk : 1 ≤ k)
    (hsmall : 4*q+4 ≤ k+n) (hexp : k+n+2*L+1 < 2^L)
    (hflat : ∀ i : ℕ, i ≤ 2*L → b n (k+i) / (k+i+n+1) = q) :
    b n k = q*(k+n+1) := by
  let m (i : ℕ) := k+i+n
  let r (i : ℕ) := b n (k+i) % (m i+1)
  let u (i : ℕ) := m i+1-r i
  have hm_succ (i : ℕ) : m (i+1) = m i+1 := by
    dsimp [m]
    omega
  have hm_big (i : ℕ) : 4*q+4 ≤ m i := by
    dsimp [m]
    omega
  have hr (i : ℕ) : r i < m i+1 := Nat.mod_lt _ (Nat.succ_pos _)
  have hvalue (i : ℕ) (hi : i ≤ 2*L) :
      b n (k+i) = q*(m i+1)+r i := by
    have h := Nat.div_add_mod (b n (k+i)) (m i+1)
    have hq : b n (k+i) / (m i+1) = q := hflat i hi
    rw [hq, Nat.mul_comm (m i+1) q] at h
    exact h.symm
  have hrec (i : ℕ) : b n (k+(i+1)) = b n (k+i) + b n (k+i) % m i := by
    obtain ⟨j, hj⟩ : ∃ j : ℕ, k+i = j+1 := ⟨k+i-1, by omega⟩
    have hnext : k+(i+1) = j+2 := by omega
    simpa only [m, hnext, hj] using OMA.R_oeis_a074482_R1.b_succ n j
  have hmod (i : ℕ) (hi : i ≤ 2*L) : b n (k+i) % m i = (q+r i) % m i := by
    rw [hvalue i hi, Nat.mul_add q (m i) 1, Nat.mul_one, Nat.add_assoc,
      Nat.mul_add_mod_self_right]
  have hadvance (i : ℕ) (hi : i < 2*L) :
      q+r (i+1) = r i+(q+r i) % m i := by
    have h := hrec i
    rw [hmod i (by omega), hvalue (i+1) (by omega), hvalue i (by omega),
      hm_succ i, Nat.mul_add q (m i+1) 1, Nat.mul_one] at h
    omega
  have low (i : ℕ) (hi : i < 2*L) (hl : q+r i < m i) : r (i+1) = 2*r i := by
    have h := hadvance i hi
    rw [Nat.mod_eq_of_lt hl] at h
    omega
  have high (i : ℕ) (hi : i < 2*L) (hh : m i ≤ q+r i) :
      r (i+1)+m i = 2*r i := by
    have hcap := hr i
    have hbig := hm_big i
    have hlt : q+r i-m i < m i := by omega
    have hrem : (q+r i) % m i = q+r i-m i := calc
      _ = (1*m i+(q+r i-m i)) % m i := congrArg (fun x => x % m i) (by omega)
      _ = _ := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]
    have h := hadvance i hi
    rw [hrem] at h
    omega
  -- Returning to the lower branch would put its doubled remainder past the next modulus.
  have high_persists (i : ℕ) (hi : i+1 < 2*L) (hh : m i ≤ q+r i) :
      m (i+1) ≤ q+r (i+1) := by
    by_contra! hl
    have ha := high i (by omega) hh
    have hb := low (i+1) hi hl
    have hc := hr (i+1+1)
    have hd := hm_succ i
    have he := hm_succ (i+1)
    have hf := hm_big i
    omega
  have u_pos (i : ℕ) : 1 ≤ u i := by
    change 1 ≤ m i+1-r i
    have h := hr i
    omega
  have u_doubles (i : ℕ) (hi : i < 2*L) (hh : m i ≤ q+r i) :
      u (i+1) = 2*u i := by
    change m (i+1)+1-r (i+1) = 2*(m i+1-r i)
    have ha := high i hi hh
    have hb := hm_succ i
    have hc := hr i
    have hd := hr (i+1)
    omega
  have modulus_bound (i : ℕ) (hi : i ≤ 2*L) : m i+1 ≤ k+n+2*L+1 := by
    dsimp [m]
    omega
  have first_low (i : ℕ) (hi : i < L) : q+r i < m i := by
    by_contra! hh
    have grow (j : ℕ) (hj : j ≤ L) :
        (2 : ℕ)^j ≤ u (i+j) ∧ (j < L → m (i+j) ≤ q+r (i+j)) := by
      induction j with
      | zero =>
        exact ⟨by simpa only [pow_zero, Nat.add_zero] using u_pos i,
          fun _ => by simpa only [Nat.add_zero] using hh⟩
      | succ j ih =>
        obtain ⟨hg, hb⟩ := ih (by omega)
        have hhigh := hb (by omega)
        constructor
        · change (2 : ℕ)^(j+1) ≤ u (i+j+1)
          rw [u_doubles (i+j) (by omega) hhigh, pow_succ]
          omega
        · intro hj'
          change m (i+j+1) ≤ q+r (i+j+1)
          exact high_persists (i+j) (by omega) hhigh
    have hg := (grow L le_rfl).1
    have hb := modulus_bound (i+L) (by omega)
    have hu : u (i+L) ≤ m (i+L)+1 := by
      change m (i+L)+1-r (i+L) ≤ m (i+L)+1
      omega
    omega
  have hzero : r 0 = 0 := by
    by_contra hr0
    have grow (j : ℕ) (hj : j ≤ L) : (2 : ℕ)^j ≤ r j := by
      induction j with
      | zero =>
        rw [pow_zero]
        omega
      | succ j ih =>
        have hg := ih (by omega)
        have hlow := first_low j (by omega)
        change (2 : ℕ)^(j+1) ≤ r (j+1)
        rw [low j (by omega) hlow, pow_succ]
        omega
    have hg := grow L le_rfl
    have hb := modulus_bound L (by omega)
    have hc := hr L
    omega
  have h := hvalue 0 (Nat.zero_le _)
  simpa only [hzero, m, Nat.add_zero] using h

private theorem persist (n k P d : ℕ) (hk : 1 ≤ k)
    (hs : 4*P+4 ≤ k+n) (h : P ≤ b n k/(k+n+1)) :
    P ≤ b n (k+d)/(k+d+n+1) := by
  induction d with
  | zero => exact h
  | succ d ih =>
    have hv := (Nat.le_div_iff_mul_le (show 0 < k+d+n+1 by omega)).mp ih
    have hu := rt_barrier (P := P) (t := k+d+n) (by omega) hv
    have hsuc : b n (k+(d+1)) = b n (k+d) + b n (k+d) % (k+d+n) := by
      obtain ⟨j,hj⟩ : ∃ j : ℕ, k+d = j+1 := ⟨k+d-1, by omega⟩
      simpa only [show k+(d+1) = j+2 by omega, hj] using
        OMA.R_oeis_a074482_R1.b_succ n j
    apply (Nat.le_div_iff_mul_le (show 0 < k+(d+1)+n+1 by omega)).mpr
    rw [hsuc, show k+(d+1)+n+1 = k+d+n+2 by omega]
    exact hu

private theorem jump (n k P L : ℕ) (hk : 1 ≤ k) (hs : 4*(P+1)+4 ≤ k+n)
    (he : k+n+2*L+1 < 2^L) (h : P ≤ b n k/(k+n+1))
    (hm : b n k ≠ P*(k+n+1)) : P+1 ≤ b n (k+2*L)/(k+2*L+n+1) := by
  by_contra hbad
  apply hm
  apply flat_hit n k P L hk (by omega) he
  intro i hi
  apply Nat.le_antisymm
  · by_contra! hhi
    have hu := persist n (k+i) (P+1) (2*L-i) (by omega) (by omega) hhi
    rw [show k+i+(2*L-i) = k+2*L by omega] at hu
    exact hbad hu
  · exact persist n k P i hk (by omega) h

/-- Missing all J prescribed values forces at least J units of net growth. -/
theorem mesh_escape (n k q L J : ℕ) (hk : 1 ≤ k) (hq : q ≤ b n k/(k+n+1))
    (hs : 4*(q+J)+4 ≤ k+n) (he : k+2*L*J+n+1 < 2^L)
    (hm : ∀ i : ℕ, i < J → b n (k+2*L*i) ≠ (q+i)*(k+2*L*i+n+1)) :
    q+J ≤ b n (k+2*L*J)/(k+2*L*J+n+1) := by
  induction J with
  | zero => simpa only [Nat.mul_zero, Nat.add_zero] using hq
  | succ j ih =>
    rw [Nat.mul_succ (2*L) j] at he ⊢
    have hprev := ih (by omega) (by omega) (fun i hi => hm i (by omega))
    have hj := jump n (k+2*L*j) (q+j) L (by omega) (by omega) (by omega)
      hprev (hm j (by omega))
    simpa only [Nat.add_assoc] using hj

private theorem ray (n k q : ℕ) (hk : 1 ≤ k) (hs : q < k+n)
    (hh : b n k = q*(k+n+1)) :
    ∃ Q : ℕ, 0 < Q ∧ ∀ K : ℕ, ∃ i ≥ K, b n (i+1)/(i+1+n)=Q := by
  cases k with
  | zero => omega
  | succ j =>
    have hp : ∀ t : ℕ, 0 < b n (t+1) := by
      intro t
      induction t with
      | zero => exact Nat.zero_lt_one
      | succ t ih =>
        rw [OMA.R_oeis_a074482_R1.b_succ]
        omega
    have hq : 0 < q := by
      by_contra! h
      have hz : q = 0 := by omega
      rw [hz, Nat.zero_mul] at hh
      exact (ne_of_gt (hp j)) hh
    rw [Nat.mul_add, Nat.mul_one] at hh
    have htail := OMA.R_oeis_a074482_R1.stable n j q hs hh
    refine ⟨q,hq,?_⟩
    intro K
    refine ⟨j+K,by omega,?_⟩
    rw [htail K]
    have ht : 0 < j+K+1+n := by omega
    apply Nat.le_antisymm
    · have hlt : (q*(j+K+1+n)+q)/(j+K+1+n) < q+1 := by
        apply (Nat.div_lt_iff_lt_mul ht).mpr
        rw [Nat.add_mul, one_mul]
        omega
      omega
    · exact (Nat.le_div_iff_mul_le ht).mpr (by omega)

theorem main : H1 → H2 → OMA.R_oeis_a074482_R1_H2_R1.H1 := by
  intro visits slow n hn
  obtain ⟨N,hN⟩ := slow n hn
  obtain ⟨k,hk,hlo⟩ := visits n hn (N+1)
  obtain ⟨J,L,_,hs,he,hend⟩ := hN k (by omega) hlo
  by_contra hno
  refine (not_lt_of_ge (mesh_escape n k (b n k/(k+n+1)) L J (by omega)
    le_rfl hs he ?_)) hend
  intro i hi hh
  exact hno (ray n (k+2*L*i) (b n k/(k+n+1)+i) (by omega) (by omega) hh)

end

end OMA.R_oeis_a074482_R1_H2_R1_H1_R1
