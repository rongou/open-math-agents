import OMAStatements.S_mo_208248
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_208248.main := by
  intro X _ I hI f L C B R hL hC hB hR hscale loc exc s hs t ht hst
  let p (k : ℕ) := s + (k:ℝ)*R
  have mem (k : ℕ) (hk : p k ≤ t) : p k ∈ I := hI.out hs ht ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hR.le), hk⟩
  have step (k : ℕ) (hk : p k ≤ t) :
      (k:ℝ)*(R/L-C-B) ≤ dist (f s) (f (p k)) ∧ dist (f s) (f (p k)) ≤ (k:ℝ)*(L*R+C) := by
    induction k with
    | zero => simp [p]
    | succ k ih =>
      have eqn : p (k+1) = p k + R := by simp [p, Nat.cast_add]; ring
      have hab : p k ≤ p (k+1) := by rw [eqn]; linarith
      have ha := mem k (hab.trans hk)
      have hb := mem (k+1) hk
      have H := ih (hab.trans hk)
      have D := loc _ ha _ hb hab (by rw [eqn]; linarith)
      have E := exc _ hs _ ha _ hb (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hR.le)) hab
      have T := dist_triangle (f s) (f (p k)) (f (p (k+1)))
      have diff : p (k+1) - p k = R := by rw [eqn]; ring
      rw [diff] at D
      push_cast
      constructor <;> nlinarith [H.1,H.2,D.1,D.2]
  let n := ⌊(t-s)/R⌋₊
  have q : 0 ≤ (t-s)/R := div_nonneg (sub_nonneg.mpr hst) hR.le
  have hn : (n:ℝ)*R ≤ t-s := (le_div_iff₀ hR).mp (Nat.floor_le q)
  have hn' : t-s < ((n:ℝ)+1)*R := (div_lt_iff₀ hR).mp (Nat.lt_floor_add_one _)
  have hp : p n ≤ t := by dsimp [p]; linarith
  have H := step n hp
  have D := loc _ (mem n hp) _ ht hp (by dsimp [p]; linarith)
  have E := exc _ hs _ (mem n hp) _ ht (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hR.le)) hp
  have T := dist_triangle (f s) (f (p n)) (f t)
  have a := mul_le_mul_of_nonneg_right ((le_div_iff₀ hR).mpr hn) (add_nonneg hC hB)
  have b := mul_le_mul_of_nonneg_right ((le_div_iff₀ hR).mpr hn) hC
  dsimp [p] at D
  constructor <;> simp only [div_eq_mul_inv] at * <;> nlinarith [H.1,H.2,D.1,D.2]
