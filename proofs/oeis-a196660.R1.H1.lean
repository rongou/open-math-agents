import OMAReductions.R_oeis_a196660_R1

def L (P : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f + 1 => P d && L P (d + 1) f

def W (P : ℕ → Bool) : ℕ → ℕ → ℕ
  | k, 0 => k
  | k, f + 1 => bif P k then k else W P (k + 1) f

def Q (p : ℕ) : Bool := Nat.blt 1 p && Nat.blt p 40401 && Nat.beq (Nat.gcd p (Nat.factorial (min (p - 1) 200))) 1

theorem L_s (P : ℕ → Bool) : ∀ f d, L P d f → ∀ m, d ≤ m → m < d + f → P m := by
  intro f
  induction f with
  | zero => intro d _ m h1 h2; omega
  | succ f ih =>
    intro d h m h1 h2
    simp only [L, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact h.1
    · exact ih (d + 1) h.2 m h1 (by omega)

theorem M : L (fun n => (fun k => Nat.blt 0 k && Nat.blt k n && Q (k * n + (n - 1))) (W (fun k => Q (k * n + (n - 1))) 1 41)) 2 1000 := by
  decide +kernel

open Nat in
theorem P {p : ℕ} (d : 1 < p) (e : p < 40401) (f : Coprime p (min (p - 1) 200)!) : p.Prime := by
  rw [coprime_factorial_iff (by omega)] at f
  by_contra hp
  have := minFac_sq_le_self (by omega) hp
  rcases le_total (p - 1) 200 with g | g
  · rw [min_eq_left g] at f
    have : p ≤ minFac p := by omega
    nlinarith [Nat.mul_le_mul this this]
  · rw [min_eq_right g] at f
    nlinarith [Nat.mul_le_mul f f]

theorem OMA.solution : OMA.R_oeis_a196660_R1.H1 := by
  intro n a b
  have := L_s _ _ _ M n a (by omega)
  simp only [Q, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, ← Nat.coprime_iff_gcd_eq_one] at this
  obtain ⟨⟨c, h⟩, ⟨d, e⟩, f⟩ := this
  exact ⟨_, c, h, P d e f⟩
