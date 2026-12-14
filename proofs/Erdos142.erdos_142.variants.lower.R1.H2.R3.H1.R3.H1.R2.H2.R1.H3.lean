import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R2_H2_R1
import Mathlib

/-!
# A `3^k`-colouring of `ℕ` whose monochromatic three-term progressions have difference divisible by `12^k` (step `H3`)

`g = (0,0,1,0,0,1,1,2,2,1,2,2)` is a `3`-colouring of `ZMod 12` in which `g a = g (a + t) = g (a + 2 t)` forces
`t = 0` (a finite check). Colour `n` by the `g`-values of its `k` lowest base-`12` digits, packed in base `3`:
`d (k + 1) n = g (n % 12) + 3 * d k (n / 12)`. If `a, a + t, a + 2 t` have one colour, the lowest digits give
`12 ∣ t`, so `t = 12 t'`, the quotients by `12` are `a / 12, a / 12 + t', a / 12 + 2 t'` and induction applies.
-/

/-- The colouring of the residues mod `12`. -/
def g (n : ℕ) : ℕ := [0, 0, 1, 0, 0, 1, 1, 2, 2, 1, 2, 2].getD n 0

lemma g_lt : ∀ n < 12, g n < 3 := by decide

lemma g_check : ∀ a < 12, ∀ t < 12, g a = g ((a + t) % 12) → g ((a + t) % 12) = g ((a + 2 * t) % 12) →
    t = 0 := by decide

/-- The colour of `n` from its `k` lowest base-`12` digits. -/
def d : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => g (n % 12) + 3 * d k (n / 12)

lemma d_lt : ∀ (k n : ℕ), d k n < 3 ^ k := by
  intro k
  induction k with
  | zero => intro n; simp [d]
  | succ k ih =>
    intro n
    have h1 := g_lt (n % 12) (Nat.mod_lt _ (by norm_num))
    have h2 := ih (n / 12)
    have h3 : 3 ^ (k + 1) = 3 ^ k * 3 := pow_succ 3 k
    show g (n % 12) + 3 * d k (n / 12) < 3 ^ (k + 1)
    omega

lemma d_ap : ∀ (k a t : ℕ), d k a = d k (a + t) → d k (a + t) = d k (a + 2 * t) → 12 ^ k ∣ t := by
  intro k
  induction k with
  | zero => intro a t _ _; simp
  | succ k ih =>
    intro a t h1 h2
    have e1 : d (k + 1) a = g (a % 12) + 3 * d k (a / 12) := rfl
    have e2 : d (k + 1) (a + t) = g ((a + t) % 12) + 3 * d k ((a + t) / 12) := rfl
    have e3 : d (k + 1) (a + 2 * t) = g ((a + 2 * t) % 12) + 3 * d k ((a + 2 * t) / 12) := rfl
    rw [e1, e2] at h1
    rw [e2, e3] at h2
    have ga := g_lt (a % 12) (Nat.mod_lt _ (by norm_num))
    have gb := g_lt ((a + t) % 12) (Nat.mod_lt _ (by norm_num))
    have gc := g_lt ((a + 2 * t) % 12) (Nat.mod_lt _ (by norm_num))
    have hg1 : g (a % 12) = g ((a + t) % 12) := by omega
    have hd1 : d k (a / 12) = d k ((a + t) / 12) := by omega
    have hg2 : g ((a + t) % 12) = g ((a + 2 * t) % 12) := by omega
    have hd2 : d k ((a + t) / 12) = d k ((a + 2 * t) / 12) := by omega
    have m1 : (a + t) % 12 = (a % 12 + t % 12) % 12 := by omega
    have m2 : (a + 2 * t) % 12 = (a % 12 + 2 * (t % 12)) % 12 := by omega
    rw [m1] at hg1
    rw [m1, m2] at hg2
    have ht0 := g_check (a % 12) (Nat.mod_lt _ (by norm_num)) (t % 12) (Nat.mod_lt _ (by norm_num))
      hg1 hg2
    obtain ⟨t', rfl⟩ : ∃ t', t = 12 * t' := ⟨t / 12, by omega⟩
    have q1 : (a + 12 * t') / 12 = a / 12 + t' := by omega
    have q2 : (a + 2 * (12 * t')) / 12 = a / 12 + 2 * t' := by omega
    rw [q1] at hd1
    rw [q1, q2] at hd2
    have hdiv := ih (a / 12) t' hd1 hd2
    rw [pow_succ, mul_comm]
    exact Nat.mul_dvd_mul_left 12 hdiv

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R2_H2_R1.H3 := by
  intro k
  refine ⟨fun n => ⟨d k n, d_lt k n⟩, fun a t h1 h2 => ?_⟩
  exact d_ap k a t (congrArg Fin.val h1) (congrArg Fin.val h2)
