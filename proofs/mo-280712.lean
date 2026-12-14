import OMAStatements.S_mo_280712
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Algebra.InfiniteSum.Order

private lemma hasDerivAt_ofReal_pow (k : ℕ) (r : ℝ) :
    HasDerivAt (fun ρ : ℝ => (ρ : ℂ) ^ k) ((k : ℂ) * (r : ℂ) ^ (k - 1)) r := by
  have h1 : HasDerivAt (fun ρ : ℝ => (ρ : ℂ)) (1 : ℂ) r := Complex.ofRealCLM.hasDerivAt
  have h2 : HasDerivAt (fun ρ : ℝ => (ρ : ℂ) ^ k) ((k : ℂ) * (r : ℂ) ^ (k - 1) * 1) r :=
    h1.pow k
  simpa using h2

private lemma polar_mode_harmonic (n : ℤ) (a : ℂ) (r θ : ℝ) :
    let u : ℝ → ℝ → ℂ := fun ρ φ =>
      a * (ρ : ℂ) ^ n.natAbs * Complex.exp ((n : ℂ) * (φ : ℂ) * Complex.I)
    (r : ℂ) ^ 2 * deriv (fun s => deriv (fun ρ => u ρ θ) s) r +
    (r : ℂ) * deriv (fun ρ => u ρ θ) r +
    deriv (fun s => deriv (fun φ => u r φ) s) θ = 0 ∧
    deriv (fun ρ : ℝ => (ρ : ℂ) ^ n.natAbs) 1 = (n.natAbs : ℂ) := by
  dsimp only
  set k : ℕ := n.natAbs
  set E : ℂ := Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)
  have hdr1 : ∀ s : ℝ,
      deriv (fun ρ : ℝ => a * (ρ : ℂ) ^ k * E) s =
        a * ((k : ℂ) * (s : ℂ) ^ (k - 1)) * E := by
    intro s
    have h := ((hasDerivAt_ofReal_pow k s).const_mul a).mul_const E
    exact h.deriv
  have hdrr :
      deriv (fun s : ℝ => deriv (fun ρ : ℝ => a * (ρ : ℂ) ^ k * E) s) r =
        a * ((k : ℂ) * ((k - 1 : ℕ) : ℂ) * (r : ℂ) ^ (k - 1 - 1)) * E := by
    have hfun : (fun s : ℝ => deriv (fun ρ : ℝ => a * (ρ : ℂ) ^ k * E) s) =
        (fun s : ℝ => a * ((k : ℂ) * (s : ℂ) ^ (k - 1)) * E) := by
      funext s; exact hdr1 s
    rw [hfun]
    have h1 := ((hasDerivAt_ofReal_pow (k - 1) r).const_mul (k : ℂ)).const_mul a |>.mul_const E
    rw [h1.deriv]
    ring
  have hdth1 : ∀ s : ℝ,
      deriv (fun φ : ℝ => a * (r : ℂ) ^ k * Complex.exp ((n : ℂ) * (φ : ℂ) * Complex.I)) s =
        a * (r : ℂ) ^ k * (Complex.exp ((n : ℂ) * (s : ℂ) * Complex.I) * ((n : ℂ) * Complex.I)) := by
    intro s
    have h1 : HasDerivAt (fun φ : ℝ => (φ : ℂ)) (1 : ℂ) s := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun φ : ℝ => (n : ℂ) * (φ : ℂ) * Complex.I) ((n : ℂ) * Complex.I) s := by
      simpa using (h1.const_mul (n : ℂ)).mul_const Complex.I
    have h3 : HasDerivAt (fun φ : ℝ => Complex.exp ((n : ℂ) * (φ : ℂ) * Complex.I))
        (Complex.exp ((n : ℂ) * (s : ℂ) * Complex.I) * ((n : ℂ) * Complex.I)) s :=
      h2.cexp
    exact (h3.const_mul (a * (r : ℂ) ^ k)).deriv
  have hdthth :
      deriv (fun s : ℝ => deriv (fun φ : ℝ =>
        a * (r : ℂ) ^ k * Complex.exp ((n : ℂ) * (φ : ℂ) * Complex.I)) s) θ =
        a * (r : ℂ) ^ k * (E * ((n : ℂ) * Complex.I) * ((n : ℂ) * Complex.I)) := by
    have hfun : (fun s : ℝ => deriv (fun φ : ℝ =>
        a * (r : ℂ) ^ k * Complex.exp ((n : ℂ) * (φ : ℂ) * Complex.I)) s) =
        (fun s : ℝ => a * (r : ℂ) ^ k *
          (Complex.exp ((n : ℂ) * (s : ℂ) * Complex.I) * ((n : ℂ) * Complex.I))) := by
      funext s; exact hdth1 s
    rw [hfun]
    have h1 : HasDerivAt (fun φ : ℝ => (φ : ℂ)) (1 : ℂ) θ := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun φ : ℝ => (n : ℂ) * (φ : ℂ) * Complex.I) ((n : ℂ) * Complex.I) θ := by
      simpa using (h1.const_mul (n : ℂ)).mul_const Complex.I
    have h3 := (h2.cexp.mul_const ((n : ℂ) * Complex.I)).const_mul (a * (r : ℂ) ^ k)
    exact h3.deriv
  constructor
  · rw [hdrr, hdr1 r, hdthth]
    have hnsq : ((n : ℂ) * Complex.I) * ((n : ℂ) * Complex.I) = -((k : ℂ) ^ 2) := by
      have hkn : (k : ℂ) ^ 2 = (n : ℂ) ^ 2 := by
        have h : (n.natAbs : ℤ) ^ 2 = n ^ 2 := Int.natAbs_sq n
        exact_mod_cast h
      calc
        ((n : ℂ) * Complex.I) * ((n : ℂ) * Complex.I) = (n : ℂ) ^ 2 * Complex.I ^ 2 := by ring
        _ = (n : ℂ) ^ 2 * (-1) := by rw [Complex.I_sq]
        _ = -((k : ℂ) ^ 2) := by rw [hkn]; ring
    rw [mul_assoc E, hnsq]
    rcases k with _ | _ | m
    · simp
    · simp
      ring
    · simp only [Nat.add_sub_cancel]
      push_cast
      ring
  · have h := (hasDerivAt_ofReal_pow k 1).deriv
    simpa using h

theorem OMA.solution : type_of% @OMA.S_mo_280712.main := by
  refine ⟨fun n a r θ => polar_mode_harmonic n a r θ, fun c hH1 => ?_⟩
  have hnsq : ∀ n : ℤ, ((n.natAbs : ℝ) * ‖c n‖) ^ 2 = (n : ℝ) ^ 2 * ‖c n‖ ^ 2 := by
    intro n
    have h : (n.natAbs : ℝ) ^ 2 = (n : ℝ) ^ 2 := by
      have hz := congrArg (Int.cast : ℤ → ℝ) (Int.natAbs_sq n)
      simpa using hz
    calc
      ((n.natAbs : ℝ) * ‖c n‖) ^ 2 = (n.natAbs : ℝ) ^ 2 * ‖c n‖ ^ 2 := mul_pow _ _ 2
      _ = (n : ℝ) ^ 2 * ‖c n‖ ^ 2 := by rw [h]
  constructor
  · constructor
    · intro hH1bd
      refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_) hH1bd
      rw [hnsq n]
      nlinarith [sq_nonneg ‖c n‖]
    · intro hL2bd
      have hsum : Summable (fun n : ℤ => (1 + (n.natAbs : ℝ)) * ‖c n‖ ^ 2 +
          ((n.natAbs : ℝ) * ‖c n‖) ^ 2) := hH1.add hL2bd
      refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hsum
      rw [hnsq n]
      have hna : (0 : ℝ) ≤ (n.natAbs : ℝ) := Nat.cast_nonneg _
      nlinarith [sq_nonneg ‖c n‖]
  · intro hH1bd
    have hle : ∀ n : ℤ,
        (1 + (n.natAbs : ℝ)) ^ 2 * ‖c n‖ ^ 2 ≤ 2 * ((1 + (n : ℝ) ^ 2) * ‖c n‖ ^ 2) := by
      intro n
      have h : (n.natAbs : ℝ) ^ 2 = (n : ℝ) ^ 2 := by
        have hz := congrArg (Int.cast : ℤ → ℝ) (Int.natAbs_sq n)
        simpa using hz
      have hsq : (1 + (n.natAbs : ℝ)) ^ 2 ≤ 2 * (1 + (n : ℝ) ^ 2) := by
        have : 0 ≤ (1 - (n.natAbs : ℝ)) ^ 2 := sq_nonneg _
        nlinarith [h]
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg ‖c n‖) |> fun h' => by linarith
    have hH32 : Summable (fun n : ℤ => (1 + (n.natAbs : ℝ)) ^ 2 * ‖c n‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun n => by positivity) hle (hH1bd.mul_left 2)
    refine ⟨hH32, ?_⟩
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum hle hH32 (hH1bd.mul_left 2)
