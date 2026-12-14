import OMAReductions.R_oeis_a377117_R1
import Mathlib

-- Step oeis-a377117.R1.H1 (proverK1q): every prime divides infinitely many terms and the gaps
-- between consecutive indices of multiples are eventually periodic.
-- For p | 6 every term from index 5 on is a multiple of 6. Otherwise the recurrence is
-- invertible mod p, so the state mod p is purely periodic and returns to (0, 4, 6).
-- An eventually periodic predicate with infinitely many solutions has eventually periodic gaps.

namespace OMA.K1qA377117

open OMA.S_oeis_a377117

theorem state_add {R : Type} [CommSemiring R] (m n : ℕ) :
    state R (m + n) = advance^[m] (state R n) := by
  unfold state
  exact Function.iterate_add_apply _ _ _ _

theorem six_dvd (m : ℕ) : 6 ∣ (state ℕ (m + 3)).1 := by
  rw [Nat.add_comm, state_add]
  exact ⟨_, rfl⟩

theorem cast_state (p n : ℕ) :
    ((((state ℕ n).1 : ℕ) : ZMod p), (((state ℕ n).2.1 : ℕ) : ZMod p),
      (((state ℕ n).2.2 : ℕ) : ZMod p)) = state (ZMod p) n := by
  induction n with
  | zero =>
    show ((((0 : ℕ) : ℕ) : ZMod p), (((4 : ℕ) : ℕ) : ZMod p), (((6 : ℕ) : ℕ) : ZMod p)) =
      ((0 : ZMod p), (4 : ZMod p), (6 : ZMod p))
    simp
  | succ n ih =>
    rw [show n + 1 = 1 + n from Nat.add_comm _ _, state_add, state_add, ← ih]
    simp only [Function.iterate_one, advance]
    push_cast
    try rfl

theorem dvd_a_iff (p n : ℕ) : p ∣ a (n + 2) ↔ (state (ZMod p) (n + 1)).1 = 0 := by
  have h := congrArg Prod.fst (cast_state p (n + 1))
  dsimp only at h
  rw [← h, CharP.cast_eq_zero_iff (ZMod p) p]
  all_goals exact Iff.rfl

theorem count_shift (P : ℕ → Prop) [DecidablePred P] (K L : ℕ)
    (hper : ∀ n ≥ K, P (n + L) ↔ P n) :
    ∀ n ≥ K, Nat.count P (n + L) = Nat.count P n + (Nat.count P (K + L) - Nat.count P K) := by
  have hmono : Nat.count P K ≤ Nat.count P (K + L) := Nat.count_monotone P (by omega)
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => omega
  | succ n hn ih =>
    rw [show n + 1 + L = (n + L) + 1 by omega, Nat.count_succ, Nat.count_succ, ih]
    by_cases h : P n
    · rw [if_pos ((hper n hn).mpr h), if_pos h]
      all_goals omega
    · rw [if_neg (fun h' => h ((hper n hn).mp h')), if_neg h]
      all_goals omega

theorem nth_shift (P : ℕ → Prop) [DecidablePred P] (hinf : (setOf P).Infinite) (K L : ℕ)
    (hper : ∀ n ≥ K, P (n + L) ↔ P n) (i : ℕ) (hi : Nat.count P K ≤ i) :
    Nat.nth P (i + (Nat.count P (K + L) - Nat.count P K)) = Nat.nth P i + L := by
  have hPm : P (Nat.nth P i) := Nat.nth_mem_of_infinite hinf i
  have hcm : Nat.count P (Nat.nth P i) = i := Nat.count_nth_of_infinite hinf i
  have hmK : K ≤ Nat.nth P i := by
    by_contra hlt
    have h1 : Nat.count P (Nat.nth P i + 1) ≤ Nat.count P K :=
      Nat.count_monotone P (by omega)
    rw [Nat.count_succ, if_pos hPm, hcm] at h1
    omega
  have hPmL : P (Nat.nth P i + L) := (hper _ hmK).mpr hPm
  have hc := count_shift P K L hper _ hmK
  rw [hcm] at hc
  rw [← hc]
  exact Nat.nth_count hPmL

theorem gaps_periodic (P : ℕ → Prop) [DecidablePred P] (hinf : (setOf P).Infinite) (K L : ℕ)
    (hL : 0 < L) (hper : ∀ n ≥ K, P (n + L) ↔ P n) :
    ∃ K' L', 0 < L' ∧ ∀ i ≥ K',
      Nat.nth P (i + L' + 1) - Nat.nth P (i + L') = Nat.nth P (i + 1) - Nat.nth P i := by
  have h0 := nth_shift P hinf K L hper (Nat.count P K) le_rfl
  refine ⟨Nat.count P K, Nat.count P (K + L) - Nat.count P K, ?_, fun i hi => ?_⟩
  · by_contra hz
    rw [show Nat.count P (K + L) - Nat.count P K = 0 by omega, Nat.add_zero] at h0
    omega
  · have h1 := nth_shift P hinf K L hper i hi
    have h2 := nth_shift P hinf K L hper (i + 1) (by omega)
    rw [show i + (Nat.count P (K + L) - Nat.count P K) + 1 =
      i + 1 + (Nat.count P (K + L) - Nat.count P K) by omega, h1, h2]
    all_goals omega

theorem eventually_periodic (p : ℕ) (hp : p.Prime) :
    ∃ K L, 0 < L ∧ (∀ n ≥ K, (p ∣ a (n + L) ↔ p ∣ a n)) ∧ {n | p ∣ a n}.Infinite := by
  haveI := Fact.mk hp
  haveI : NeZero p := ⟨hp.ne_zero⟩
  by_cases h6 : p ∣ 6
  · have hall : ∀ n ≥ 5, p ∣ a n := by
      intro n hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
      have h := six_dvd (m + 1)
      show p ∣ (state ℕ (m + 1 + 3)).1
      exact dvd_trans h6 h
    refine ⟨5, 1, one_pos, fun n hn => ⟨fun _ => hall n hn, fun _ => hall (n + 1) (by omega)⟩, ?_⟩
    exact Set.infinite_of_forall_exists_gt fun N => ⟨N + 5, hall _ (by omega), by omega⟩
  · have h6' : (6 : ZMod p) ≠ 0 := by
      intro h
      apply h6
      exact (CharP.cast_eq_zero_iff (ZMod p) p 6).mp (by exact_mod_cast h)
    have hinj : Function.Injective (advance (R := ZMod p)) := by
      rintro ⟨u1, u2, u3⟩ ⟨v1, v2, v3⟩ h
      simp only [advance, Prod.mk.injEq] at h
      obtain ⟨h2, h3, h1⟩ := h
      subst h2
      subst h3
      have e : u1 = v1 := add_right_cancel (mul_left_cancel₀ h6' h1)
      subst e
      rfl
    obtain ⟨L, hL, hLper⟩ := hinj.mem_periodicPts (state (ZMod p) 0)
    have hL0 : state (ZMod p) L = state (ZMod p) 0 := by
      have h := state_add (R := ZMod p) L 0
      rw [Nat.add_zero] at h
      rw [h]
      exact hLper.eq
    have hst : ∀ n, state (ZMod p) (n + L) = state (ZMod p) n := by
      intro n
      rw [state_add, hL0, ← state_add, Nat.add_zero]
    have hzero : ∀ k, state (ZMod p) (L * k) = state (ZMod p) 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [Nat.mul_succ, hst, ih]
    refine ⟨2, L, hL, fun n hn => ?_, ?_⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      rw [show m + 2 + L = (m + L) + 2 by omega, dvd_a_iff, dvd_a_iff,
        show m + L + 1 = (m + 1) + L by omega, hst]
    · apply Set.infinite_of_forall_exists_gt
      intro N
      have hpos : 0 < L * (N + 1) := Nat.mul_pos hL (Nat.succ_pos N)
      obtain ⟨t, ht⟩ : ∃ t, L * (N + 1) = t + 1 := ⟨L * (N + 1) - 1, by omega⟩
      refine ⟨t + 2, ?_, ?_⟩
      · show p ∣ a (t + 2)
        rw [dvd_a_iff, ← ht, hzero]
        all_goals rfl
      · have : N + 1 ≤ L * (N + 1) := by nlinarith
        omega

end OMA.K1qA377117

theorem OMA.solution : OMA.R_oeis_a377117_R1.H1 := by
  classical
  intro p hp
  obtain ⟨K, L, hL, hper, hinf⟩ := OMA.K1qA377117.eventually_periodic p hp
  refine ⟨hinf, ?_⟩
  obtain ⟨K', L', hL', hgap⟩ :=
    OMA.K1qA377117.gaps_periodic (fun n => p ∣ OMA.S_oeis_a377117.a n) hinf K L hL hper
  exact ⟨K', L', hL', fun i hi => hgap i hi⟩
