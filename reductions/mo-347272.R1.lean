import OMAStatements.S_mo_347272

/-!
# Growth of similarity classes under doubling

Write the loss at size `n` as `n² - log₂(f(n))`. If doubling the dimension
costs at most twice the previous loss plus `o(n²)`, strong induction makes
the total loss subquadratic. Zero padding transfers the even estimate to odd
dimensions. The coarse finite bounds are obtained independently by encoding
a rectangle of freely chosen bits in a determinant.
-/

namespace OMA.R_mo_347272_R1

open OMA.S_mo_347272 Filter Topology

/-- Compare the two diagonal blocks with the number of choices available in
the two off-diagonal blocks of the doubled matrix. -/
def H1 : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
  2*(Real.log (f n) / Real.log 2) + (2-ε)*(n:ℝ)^2 ≤ Real.log (f (2*n)) / Real.log 2

/-- Two explicit size-by-size bounds. The lower bound has quadratic exponent. -/
def H2 : Prop := ∀ n : ℕ, 2^((n-1)^2/8) ≤ f n ∧ f n ≤ 2^(n^2)

/-- Adding a zero row and column preserves distinct similarity classes. -/
def H3 : Prop := ∀ n : ℕ, f n ≤ f (n+1)

/-- The proposed sharp asymptotic would itself give the doubling inequality. -/
theorem doubling_necessary (sharp : type_of% @OMA.S_mo_347272.main) : H1 := by
  obtain ⟨g, small, formula⟩ := sharp
  have logpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have exact_log (n : ℕ) : Real.log (f n) / Real.log 2 = (n:ℝ)^2 + g n := by
    rw [formula, Real.log_rpow (by norm_num : (0:ℝ)<2), mul_div_cancel_right₀ _ logpos.ne']
  intro ε pos
  obtain ⟨N,limit⟩ := eventually_atTop.mp (Asymptotics.isLittleO_iff.mp small (show 0 < ε/8 by linarith))
  filter_upwards [eventually_ge_atTop N] with n hn
  have e := limit n hn
  have twice := limit (2*n) (by omega)
  change ‖g n‖ ≤ ε/8 * ‖(n:ℝ)^2‖ at e
  change ‖g (2*n)‖ ≤ ε/8 * ‖((2*n:ℕ):ℝ)^2‖ at twice
  rw [Real.norm_of_nonneg (sq_nonneg _),Real.norm_eq_abs] at e twice
  have first := (abs_le.mp e).2
  have second := (abs_le.mp twice).1
  rw [exact_log,exact_log]
  push_cast at second ⊢
  nlinarith [mul_nonneg pos.le (sq_nonneg (n:ℝ))]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_347272.main := by
  intro doubling coarse padding
  let L := fun n : ℕ => Real.log (f n) / Real.log 2
  let D := fun n : ℕ => (n:ℝ)^2 - L n
  have logpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have positive (n : ℕ) : 1 ≤ f n := (Nat.one_le_two_pow).trans (coarse n).1
  have Lpos (n : ℕ) : 0 ≤ L n := div_nonneg (Real.log_nonneg (by exact_mod_cast positive n)) logpos.le
  have Lupper (n : ℕ) : L n ≤ (n:ℝ)^2 := by
    have bound : (f n : ℝ) ≤ (2:ℝ)^(n^2) := by exact_mod_cast (coarse n).2
    have logs := Real.log_le_log (by have := positive n; positivity) bound
    rw [Real.log_pow] at logs
    apply (div_le_iff₀ logpos).mpr
    exact_mod_cast logs
  have Lmono (n : ℕ) : L n ≤ L (n+1) := by
    apply div_le_div_of_nonneg_right _ logpos.le
    apply Real.log_le_log (by have := positive n; positivity)
    exact_mod_cast padding n
  have control (ε : ℝ) (eps : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, D n ≤ ε*(n:ℝ)^2 + C*n := by
    obtain ⟨N,step⟩ := eventually_atTop.mp (doubling ε eps)
    obtain ⟨K,hK⟩ := exists_nat_ge (6/ε)
    let C : ℝ := 2*(max N K : ℕ)+4
    have cp : 0 ≤ C := by dsimp [C]; positivity
    refine ⟨C,cp,?_⟩
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases small : n ≤ 2*max N K + 3
      · have nc : (n:ℝ) ≤ C := by dsimp [C]; exact_mod_cast (show n ≤ 2*max N K+4 by omega)
        dsimp only [D]
        nlinarith [mul_nonneg (sub_nonneg.mpr nc) (Nat.cast_nonneg (α:=ℝ) n),Lpos n,
          mul_nonneg eps.le (sq_nonneg (n:ℝ))]
      · let m := n/2
        have mn : m < n := by dsimp [m]; omega
        have nm : N ≤ m := by dsimp [m]; omega
        have km : K ≤ m := by dsimp [m]; omega
        have mpos : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by dsimp [m]; omega)
        have le6 : 6 ≤ (m:ℝ)*ε := (div_le_iff₀ eps).mp (hK.trans (by exact_mod_cast km))
        have slack : 4*(m:ℝ)+1 ≤ ε*(m:ℝ)^2 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr le6) (show (0:ℝ) ≤ m by positivity)]
        have previous := ih m mn
        have grow : 2*L m + (2-ε)*(m:ℝ)^2 ≤ L (2*m) := step _ nm
        change (m:ℝ)^2-L m ≤ _ at previous
        rcases (show n = 2*m ∨ n = 2*m+1 by dsimp [m]; omega) with even | odd
        · rw [even]; simp only [D, Nat.cast_mul, Nat.cast_ofNat]
          nlinarith [mul_nonneg eps.le (sq_nonneg (m:ℝ))]
        · have mono := Lmono (2*m)
          rw [odd]; dsimp only [D]; push_cast
          nlinarith [mul_nonneg eps.le (show 0 ≤ (m:ℝ) by positivity)]
  refine ⟨fun n => -D n, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨C,_,bound⟩ := control (c/2) (by linarith)
    obtain ⟨K,hK⟩ := exists_nat_ge (2*C/c)
    filter_upwards [eventually_ge_atTop K] with n hn
    have le := (div_le_iff₀ hc).mp (hK.trans (by exact_mod_cast hn : (K:ℝ) ≤ n))
    simp only [Real.norm_eq_abs,abs_neg,abs_of_nonneg (sub_nonneg.mpr (Lupper n)),
      abs_of_nonneg (sq_nonneg (n:ℝ)), D]
    have b := bound n
    dsimp only [D] at b
    nlinarith [mul_nonneg (sub_nonneg.mpr le) (Nat.cast_nonneg (α:=ℝ) n)]
  · intro n
    rw [show (n:ℝ)^2 + -D n = L n by dsimp [D]; ring]
    dsimp [L]
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    rw [mul_div_cancel₀ _ logpos.ne',Real.exp_log (by have := positive n; positivity)]

end OMA.R_mo_347272_R1
