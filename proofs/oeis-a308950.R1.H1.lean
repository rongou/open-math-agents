import OMAReductions.R_oeis_a308950_R1

namespace TwoThree

def td (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if n < d * d then true else if n % d = 0 then false else td n f (d + 1)

def isP (n : ℕ) : Bool := decide (2 ≤ n) && td n n 2

theorem td_sound (n : ℕ) : ∀ f d : ℕ, td n f d = true →
    ∀ m : ℕ, d ≤ m → m * m ≤ n → ¬ m ∣ n := by
  intro f
  induction f with
  | zero => intro d h; simp [td] at h
  | succ f ih =>
    intro d h m hm hmm hdvd
    unfold td at h
    split at h
    · rename_i hlt
      have := Nat.mul_le_mul hm hm
      omega
    · split at h
      · simp at h
      · rename_i hne
        rcases Nat.eq_or_lt_of_le hm with rfl | hl
        · exact hne (Nat.mod_eq_zero_of_dvd hdvd)
        · exact ih (d + 1) h m hl hmm hdvd

theorem td_complete (n : ℕ) (hn : n.Prime) : ∀ f d : ℕ, 2 ≤ d → d ≤ n → n < f + d → td n f d = true := by
  intro f
  induction f with
  | zero => intro d _ h1 h2; omega
  | succ f ih =>
    intro d hd hdn hf
    unfold td
    split
    · rfl
    · rename_i hlt
      have hdlt : d < n := by
        rcases Nat.eq_or_lt_of_le hdn with rfl | h
        · exact absurd (Nat.le_mul_self d) (by
            intro _
            have : 2 * d ≤ d * d := Nat.mul_le_mul_right d hd
            omega)
        · exact h
      split
      · rename_i hz
        have := (Nat.dvd_prime hn).1 (Nat.dvd_of_mod_eq_zero hz)
        omega
      · exact ih (d + 1) (by omega) hdlt (by omega)

theorem isP_sound (n : ℕ) (h : isP n = true) : n.Prime := by
  unfold isP at h
  rw [Bool.and_eq_true] at h
  have h2 := of_decide_eq_true h.1
  rw [Nat.prime_def_le_sqrt]
  exact ⟨h2, fun m hm hs => td_sound n n 2 h.2 m hm (Nat.le_sqrt.1 hs)⟩

theorem isP_iff (n : ℕ) : isP n = true ↔ n.Prime := by
  refine ⟨isP_sound n, fun h => ?_⟩
  unfold isP
  rw [Bool.and_eq_true]
  exact ⟨decide_eq_true h.two_le, td_complete n h n 2 le_rfl h.two_le (by omega)⟩

def run (g : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, s => g s
  | d + 1, s => run g d s && run g d (s + 2 ^ d)

theorem run_spec (g : ℕ → Bool) : ∀ d s : ℕ, run g d s = true → ∀ x, s ≤ x → x < s + 2 ^ d → g x = true := by
  intro d
  induction d with
  | zero =>
    intro s h x h1 h2
    have : x = s := by simp at h2; omega
    subst this
    exact h
  | succ d ih =>
    intro s h x h1 h2
    unfold run at h
    rw [Bool.and_eq_true] at h
    by_cases hx : x < s + 2 ^ d
    · exact ih s h.1 x h1 hx
    · refine ih (s + 2 ^ d) h.2 x (by omega) ?_
      rw [pow_succ] at h2
      omega

def vals : List (ℕ × ℕ) := (List.range 13).flatMap (fun k => (List.range 8).map (fun m => (k + 1, m + 1)))

def hit (t : ℕ) : Bool := vals.any (fun v => decide (2 ^ v.1 * 3 ^ v.2 ≤ t) && isP (t - 2 ^ v.1 * 3 ^ v.2))

def ok (n : ℕ) : Bool := decide (n < 2) || decide (1500 < n) || (hit (6 * n + 1) && hit (6 * n - 1))

set_option maxRecDepth 100000 in
theorem table : run ok 11 0 = true := by decide +kernel

theorem hit_spec (t : ℕ) (h : hit t = true) : ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ t = p + 2 ^ k * 3 ^ m := by
  unfold hit at h
  rw [List.any_eq_true] at h
  obtain ⟨v, hv, hc⟩ := h
  rw [Bool.and_eq_true, decide_eq_true_eq] at hc
  have : 1 ≤ v.1 ∧ 1 ≤ v.2 := by
    unfold vals at hv
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hv
    obtain ⟨k, _, m, _, rfl⟩ := hv
    simp
  exact ⟨_, v.1, v.2, isP_sound _ hc.2, this.1, this.2, (Nat.sub_add_cancel hc.1).symm⟩

end TwoThree

theorem OMA.solution : OMA.R_oeis_a308950_R1.H1 := by
  intro r hr n h1 h2
  have h := TwoThree.run_spec _ 11 0 TwoThree.table n (Nat.zero_le _) (by omega)
  unfold TwoThree.ok at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (h | h) | ⟨a, b⟩
  · omega
  · omega
  · rcases hr with rfl | rfl
    · obtain ⟨p, k, m, hp, hk, hm, e⟩ := TwoThree.hit_spec _ a
      refine ⟨p, k, m, hp, hk, hm, ?_⟩
      have := congrArg (Nat.cast : ℕ → ℤ) e
      push_cast at this
      omega
    · obtain ⟨p, k, m, hp, hk, hm, e⟩ := TwoThree.hit_spec _ b
      refine ⟨p, k, m, hp, hk, hm, ?_⟩
      have := congrArg (Nat.cast : ℕ → ℤ) e
      rw [Nat.cast_sub (by omega)] at this
      push_cast at this
      omega
