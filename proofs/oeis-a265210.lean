import OMAStatements.S_oeis_a265210
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Tactic

namespace OMA.P_oeis_a265210

open OMA.S_oeis_a265210 Finset Function

private lemma lift_four (j : ℕ) : ∃ c : ℕ, 2 ^ (2 * 3 ^ j) = 1 + 3 ^ (j + 1) * c ∧ c % 3 = 1 := by
  induction j with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ j ih =>
    obtain ⟨c, hc, hmod⟩ := ih
    refine ⟨c + 3 * (3 ^ j * c ^ 2 + (3 ^ j) ^ 2 * c ^ 3), ?_, by omega⟩
    rw [show 2 * 3 ^ (j + 1) = (2 * 3 ^ j) * 3 by ring, pow_mul, hc]
    simp only [pow_succ 3]; ring

private lemma top_of_mod {a b q : ℕ} (h : a ≡ b [MOD q * 3]) : a / q % 3 = b / q % 3 := by
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self]; exact congrArg (· / q) h

private lemma full_period (j : ℕ) : Periodic (digit j) (2 * 3 ^ j) := by
  obtain ⟨c, hc, _⟩ := lift_four j
  intro n; apply top_of_mod; rw [pow_add, hc]
  simpa using (show 1 + 3 ^ (j + 1) * c ≡ 1 [MOD 3 ^ j * 3] by simp [Nat.ModEq, pow_succ]).mul_left (2 ^ n)

private lemma third_digit (j n : ℕ) : digit (j + 1) (n + 2 * 3 ^ j) = (digit (j + 1) n + 2 ^ n % 3) % 3 := by
  obtain ⟨c, hc, hmod⟩ := lift_four j
  unfold digit
  rw [pow_add, hc, show 2 ^ n * (1 + 3 ^ (j + 1) * c) = 2 ^ n + 3 ^ (j + 1) * (2 ^ n * c) by ring,
    Nat.add_mul_div_left _ _ (by positivity), Nat.mod_add_mod, Nat.add_mod_mod,
    Nat.add_mod, Nat.mul_mod, hmod]
  simp [Nat.add_mod]

private lemma minimal (j t : ℕ) (ht : 0 < t) (h : Periodic (digit j) t) : 2 * 3 ^ j ≤ t := by
  let sh : (ℕ → ℕ) → (ℕ → ℕ) := fun f n => f (n + 1)
  have sh_it : ∀ k f n, (sh^[k] f) n = f (n + k) := fun k => by
    induction k with
    | zero => intro _ _; rfl
    | succ k ih => intro f n; rw [iterate_succ_apply, ih]; rfl
  have sh_per : ∀ {f k}, IsPeriodicPt sh k f ↔ Periodic f k := fun {f k} =>
    ⟨fun h n => by simpa [sh_it] using congrFun h n, fun h => funext fun n => by simpa [sh_it] using h n⟩
  have hbad : ∀ r, r.Prime → r ∣ 2 * 3 ^ j → ¬ Periodic (digit j) (2 * 3 ^ j / r) := by
    intro r hr hrd
    rcases hr.dvd_mul.mp hrd with hr2 | hr3
    · obtain rfl : r = 2 := (Nat.dvd_prime Nat.prime_two).mp hr2 |>.resolve_left hr.ne_one
      rw [Nat.mul_div_right _ (by decide)]
      intro hp
      have hn := hp 0; rw [zero_add] at hn
      have hlift : ∀ l, ∃ c : ℤ, (2 : ℤ) ^ (3 ^ l) = 3 ^ (l + 1) * c - 1 := fun l => by
        induction l with
        | zero => exact ⟨1, by decide⟩
        | succ l ih =>
          obtain ⟨c, hc⟩ := ih
          refine ⟨c - 3 * 3 ^ l * c ^ 2 + 3 * (3 ^ l) ^ 2 * c ^ 3, ?_⟩
          rw [pow_succ 3 l, pow_mul, hc]; simp only [pow_succ (3 : ℤ)]; ring
      obtain ⟨c, hc⟩ := hlift j
      have hdZ : (3 : ℤ) ^ (j + 1) ∣ (2 : ℤ) ^ (3 ^ j) + 1 := ⟨c, by linarith⟩
      have hd : (3 : ℕ) ^ (j + 1) ∣ 2 ^ (3 ^ j) + 1 := by exact_mod_cast hdZ
      have hp3 : 0 < 3 ^ j := by positivity
      have hmod : 2 ^ (3 ^ j) ≡ 3 ^ j * 3 - 1 [MOD 3 ^ j * 3] := by
        apply Nat.ModEq.add_right_cancel' 1
        rw [Nat.sub_add_cancel (by omega), ← pow_succ]
        exact (Nat.modEq_zero_iff_dvd.mpr hd).trans (dvd_refl _).zero_modEq_nat
      have hval : digit j (3 ^ j) = 2 := by
        change 2 ^ (3 ^ j) / 3 ^ j % 3 = 2
        rw [top_of_mod hmod, show (3 ^ j * 3 - 1) / 3 ^ j = 2 from Nat.div_eq_of_lt_le (by omega) (by omega)]
      have hz : digit j 0 ≤ 1 := by
        unfold digit; rw [pow_zero]; exact (Nat.mod_le _ _).trans (Nat.div_le_self _ _)
      omega
    · obtain rfl : r = 3 := (Nat.dvd_prime (by decide)).mp (hr.dvd_of_dvd_pow hr3) |>.resolve_left hr.ne_one
      cases j with
      | zero => simp at hr3
      | succ j =>
        rw [pow_succ, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide)]
        intro hp
        have ht0 := third_digit j 0; have he := hp 0
        have hz : digit (j + 1) 0 = 0 := by simp [digit, Nat.div_eq_of_lt (one_lt_pow₀ (by decide : 1 < 3) (Nat.succ_ne_zero j))]
        simp [hz] at ht0 he; omega
  obtain ⟨c, hc⟩ := (sh_per.mpr (full_period j)).minimalPeriod_dvd
  have hc1 : c = 1 := by
    by_contra hne
    obtain ⟨r, hr, b, hb⟩ := Nat.exists_prime_and_dvd hne
    have hpf : 2 * 3 ^ j = r * (minimalPeriod sh (digit j) * b) := by rw [hc, hb]; ring
    exact hbad r hr ⟨_, hpf⟩ (sh_per.mp ((isPeriodicPt_minimalPeriod sh (digit j)).trans_dvd
      (by rw [hpf, Nat.mul_div_cancel_left _ hr.pos]; exact dvd_mul_right _ _)))
  rw [hc, hc1, mul_one]
  exact (sh_per.mpr h).minimalPeriod_le ht

theorem main_proof : type_of% @OMA.S_oeis_a265210.main := by
  intro j
  refine ⟨⟨⟨by positivity, fun n _ => full_period j n⟩, fun t ⟨ht, hp⟩ => minimal j t ht fun n => ?_⟩, ?_⟩
  · let s := 3 ^ j * (2 * 3 ^ j)
    have hs : Periodic (digit j) s := (full_period j).nat_mul (3 ^ j)
    have h0 : 0 < 3 ^ j := by positivity
    have h1 : 1 ≤ 2 * 3 ^ j := by omega
    have hge : 3 ^ j ≤ 2 ^ (n + s) :=
      (le_trans (by simpa [s] using Nat.mul_le_mul_left (3 ^ j) h1) (Nat.le_add_left s n)).trans
        Nat.lt_two_pow_self.le
    exact (hs (n + t)).symm.trans ((show digit j (n + t + s) = digit j (n + s) by
      simpa only [Nat.add_right_comm] using hp (n + s) hge).trans (hs n))
  · intro hj start _ d hd
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    let t := 2 * 3 ^ k
    rw [show 2 * 3 ^ (k + 1) = t + (t + t) by dsimp [t]; ring, show (t + (t + t)) / 3 = t by omega]
    have hsum := Finset.sum_boole (R := ℕ) (fun i => digit (k + 1) (start + i) = d) (range (t + (t + t)))
    simp only [Nat.cast_id] at hsum
    rw [← hsum, sum_range_add, sum_range_add, ← sum_add_distrib, ← sum_add_distrib]
    trans ∑ _i ∈ range t, (1 : ℕ)
    · refine sum_congr rfl fun i _ => ?_
      have hres : 2 ^ (start + i + t) % 3 = 2 ^ (start + i) % 3 := by
        obtain ⟨c, hc, _⟩ := lift_four k; rw [pow_add, hc, Nat.mul_mod]; simp [pow_succ', Nat.mul_assoc]
      have hne0 : 2 ^ (start + i) % 3 ≠ 0 := fun h =>
        (by decide : ¬ 3 ∣ 2) ((by decide : Nat.Prime 3).dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h))
      have tab : ∀ a b d : Fin 3, b.val ≠ 0 →
          (if a.val = d.val then 1 else 0) + ((if (a.val + b.val) % 3 = d.val then 1 else 0) +
          (if ((a.val + b.val) % 3 + b.val) % 3 = d.val then 1 else 0)) = 1 := by decide
      have h1 := third_digit k (start + i)
      have h2 := third_digit k (start + i + t)
      rw [hres, h1] at h2
      rw [show start + (t + i) = start + i + t by omega,
        show start + (t + (t + i)) = start + i + t + t by omega, h1, h2]
      exact tab ⟨digit (k + 1) (start + i), Nat.mod_lt _ (by decide)⟩
        ⟨2 ^ (start + i) % 3, Nat.mod_lt _ (by decide)⟩ ⟨d, hd⟩ hne0
    · simp

end OMA.P_oeis_a265210

theorem OMA.solution : type_of% @OMA.S_oeis_a265210.main := OMA.P_oeis_a265210.main_proof
