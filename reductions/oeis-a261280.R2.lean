import OMAStatements.S_oeis_a261280
import Mathlib

/-!
# A Stirling-matrix and renewal reduction for A261280

Credit: @anywheredoor.

The first hypothesis identifies the combinatorial count with a matrix power.
The second asks for the limit and enclosure of a real sequence that sums over
all heights. The third recovers the fixed-height diagonal by a local limit
for the normalized matrix kernel. See desk research notes #889193 and #889589.
-/

namespace OMA.R_oeis_a261280_R2

open Filter Topology Finset
open scoped BigOperators

private theorem factorial_product (n : ℕ) (hn : 0 < n) :
    (n.factorial : ℝ) * ((n-1).factorial : ℝ) = (n.factorial : ℝ)^2 / n := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+1 := ⟨n-1,by omega⟩
  rw [show m+1-1=m by omega, Nat.factorial_succ m]
  push_cast
  have h : (m : ℝ)+1 ≠ 0 := by positivity
  field_simp [h]

private theorem factorial_square (n : ℕ) (hn : 0 < n) :
    (n.factorial : ℝ)^2 = Stirling.stirlingSeq n ^ 2 * (2*(n : ℝ)) *
      ((n : ℝ)/Real.exp 1)^(2*n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have he : Stirling.stirlingSeq n * (Real.sqrt (2*(n : ℝ))*((n : ℝ)/Real.exp 1)^n) =
       (n.factorial : ℝ) := by
    unfold Stirling.stirlingSeq
    exact div_mul_cancel₀ _ (by positivity)
  have h := congrArg (fun z : ℝ => z^2) he
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2*(n : ℝ)),
    ← pow_mul, Nat.mul_comm n 2] at h
  linear_combination -h

private theorem normalized_ratio (n : ℕ) (hn : 0 < n) (p : ℝ) :
    (Real.exp ((n : ℝ)+1) * ((n.factorial : ℝ) * ((n-1).factorial : ℝ) / 2^(n-1)) * p) /
      ((n : ℝ)^(2*(n : ℝ)-5/6)/(2^(n-1)*Real.exp n)) =
      (2 * Real.exp 1) * Stirling.stirlingSeq n ^ 2 * ((n : ℝ) ^ (5/6 : ℝ) * p) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsplit : (n : ℝ)^(2*n) =
      (n : ℝ)^(2*(n : ℝ)-5/6) * (n : ℝ)^(5/6 : ℝ) := by
    rw [← Real.rpow_add hn', show 2*(n : ℝ)-5/6+(5/6 : ℝ) = ((2*n : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have he2 : Real.exp (2*(n : ℝ)) = (Real.exp n)^2 := by
    rw [two_mul, Real.exp_add, pow_two]
  rw [factorial_product n hn, factorial_square n hn, div_pow, Real.exp_one_pow]
  push_cast
  rw [he2, hsplit, Real.exp_add]
  have hp : (n : ℝ)^(2*(n : ℝ)-5/6) ≠ 0 := (Real.rpow_pos_of_pos hn' _).ne'
  have htwo : (2 : ℝ)^(n-1) ≠ 0 := by positivity
  have hexp : (Real.exp n) ≠ 0 := by positivity
  field_simp [hn'.ne',hp,htwo,hexp]

private theorem prefactor_eq (L : ℝ) :
    Real.exp 1 * Real.sqrt (2*Real.pi) / (1-Real.exp (-1)) * L =
      2*Real.exp 1*Real.pi * (L / ((1-Real.exp (-1))*Real.sqrt (2*Real.pi))) := by
  have hx : 0 < 1 - Real.exp (-1) := by
    have he := Real.exp_lt_exp.mpr (by norm_num : (-1 : ℝ) < 0)
    rw [Real.exp_zero] at he
    linarith
  have hs : 0 < Real.sqrt (2*Real.pi) := Real.sqrt_pos_of_pos (by positivity)
  field_simp [hx.ne',hs.ne']
  rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2*Real.pi)]

/-- Coarsening a partition on `j` blocks into one on `k` blocks has Stirling multiplicity. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → OMA.S_oeis_a261280.a n =
    ((Matrix.of fun i j : Fin (n+2) => Nat.stirlingSecond i.val j.val) ^ (n+1))
      (Fin.castSucc (Fin.last n)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩

/-- The real renewal recurrence admits a limit with the required enclosure. -/
def H2 : Prop :=
  ∃ w : ℕ → ℝ, w 0 = 0 ∧ w 1 = 1 ∧
    (∀ n : ℕ, 2 ≤ n →
      w n = (∑ k : Fin n, (Nat.stirlingSecond n k.val : ℝ) *
          ((k.val.factorial : ℝ) * ((k.val-1).factorial : ℝ) / 2^(k.val-1)) * w k.val) /
        ((Real.exp 1 - 1) * ((n.factorial : ℝ) * ((n-1).factorial : ℝ) / 2^(n-1)))) ∧
    ∃ L : ℝ, Tendsto (fun n : ℕ => ((n : ℝ)-1/2)^(1/3 : ℝ) * w n) atTop (𝓝 L) ∧
      7.7889 ≤ Real.exp 1 * Real.sqrt (2*Real.pi) / (1-Real.exp (-1)) * L ∧
      Real.exp 1 * Real.sqrt (2*Real.pi) / (1-Real.exp (-1)) * L < 7.789

/-- The local limit at height `n+1` has the Gaussian factor specified by the renewal limit. -/
def H3 : Prop :=
  ∀ (w : ℕ → ℝ) (L : ℝ), w 0 = 0 → w 1 = 1 →
    (∀ n : ℕ, 2 ≤ n →
      w n = (∑ k : Fin n, (Nat.stirlingSecond n k.val : ℝ) *
          ((k.val.factorial : ℝ) * ((k.val-1).factorial : ℝ) / 2^(k.val-1)) * w k.val) /
        ((Real.exp 1 - 1) * ((n.factorial : ℝ) * ((n-1).factorial : ℝ) / 2^(n-1)))) →
    Tendsto (fun n : ℕ => ((n : ℝ)-1/2)^(1/3 : ℝ) * w n) atTop (𝓝 L) →
    Tendsto (fun n : ℕ =>
      (n : ℝ)^(5/6 : ℝ) * Real.exp (-((n : ℝ)+1)) *
      ((((Matrix.of fun i j : Fin (n+2) => Nat.stirlingSecond i.val j.val) ^ (n+1))
        (Fin.castSucc (Fin.last n)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ : ℕ) : ℝ) /
      ((n.factorial : ℝ) * ((n-1).factorial : ℝ) / 2^(n-1))) atTop
        (𝓝 (L / ((1-Real.exp (-1)) * Real.sqrt (2*Real.pi))))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a261280.main := by
  intro h1 h2 h3
  obtain ⟨w,hw0,hw1,hwr,L,hlim,hlo,hhi⟩ := h2
  let γ := L / ((1-Real.exp (-1))*Real.sqrt (2*Real.pi))
  let c := 2*Real.exp 1*Real.pi*γ
  rw [prefactor_eq] at hlo hhi
  refine ⟨c,hlo,hhi,?_⟩
  let m (n : ℕ) : ℝ :=
    ((((Matrix.of fun i j : Fin (n+2) => Nat.stirlingSecond i.val j.val) ^ (n+1))
      (Fin.castSucc (Fin.last n)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ : ℕ) : ℝ)
  let B (n : ℕ) : ℝ := (n.factorial : ℝ)*((n-1).factorial : ℝ)/2^(n-1)
  let P (n : ℕ) : ℝ := Real.exp (-((n : ℝ)+1)) * m n / B n
  let D (n : ℕ) : ℝ := (n : ℝ)^(2*(n : ℝ)-5/6)/(2^(n-1)*Real.exp n)
  have ht : Tendsto (fun n : ℕ => (n : ℝ)^(5/6 : ℝ) * P n) atTop (𝓝 γ) := by
    simpa [P,m,B,γ,mul_div_assoc,mul_assoc] using h3 w L hw0 hw1 hwr hlim
  have he : (fun n : ℕ => (OMA.S_oeis_a261280.a n : ℝ) / D n) =ᶠ[atTop]
      (fun n : ℕ => (2*Real.exp 1) * Stirling.stirlingSeq n ^ 2 * ((n : ℝ)^(5/6 : ℝ)*P n)) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hp : 0 < n := by omega
    have ha : (OMA.S_oeis_a261280.a n : ℝ) = m n := congrArg (fun k : ℕ => (k : ℝ)) (h1 n hp)
    have hB : 0 < B n := by dsimp [B]; positivity
    have hrecover : Real.exp ((n : ℝ)+1) * B n * P n = m n := by
      unfold P
      rw [Real.exp_neg]
      have hex : (Real.exp ((n : ℝ)+1)) ≠ 0 := by positivity
      field_simp [hex,hB.ne']
    rw [ha, ← hrecover]
    exact normalized_ratio n hp (P n)
  have hs := ((Stirling.tendsto_stirlingSeq_sqrt_pi.pow 2).const_mul (2*Real.exp 1)).mul ht
  rw [Real.sq_sqrt Real.pi_pos.le] at hs
  have hr : Tendsto (fun n : ℕ => (OMA.S_oeis_a261280.a n : ℝ) / D n) atTop (𝓝 c) :=
    (tendsto_congr' he).mpr hs
  have hc : c ≠ 0 := by dsimp [c,γ]; linarith
  have hd := hr.div_const c
  rw [div_self hc] at hd
  apply Asymptotics.isEquivalent_of_tendsto_one
  convert hd using 1
  funext n
  change (OMA.S_oeis_a261280.a n : ℝ) /
    (c*(n : ℝ)^(2*(n : ℝ)-5/6)/(2^(n-1)*Real.exp n)) =
      ((OMA.S_oeis_a261280.a n : ℝ)/D n)/c
  rw [div_div, mul_comm (D n) c]
  simp [D,mul_div_assoc]

end OMA.R_oeis_a261280_R2
