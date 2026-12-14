import FormalConjectures.OEIS.«71532»

/-! A071532: separate the speed at which new levels are first reached from the
size of subsequent excursions below the running maximum. Credit: @Deldor14. -/
namespace OMA.R_OeisA71532_conjecture3_R2
open OeisA71532 Filter Asymptotics

/-- Highest nonnegative level attained up to time n. -/
private def peak (n : ℕ) : ℕ := (Finset.range (n+1)).sup (fun i => (a i).toNat)

private theorem below_peak {i n : ℕ} (h : i ≤ n) : a i ≤ (peak n : ℤ) := by
  have h' : (a i).toNat ≤ peak n :=
    Finset.le_sup (f:=fun i => (a i).toNat) (Finset.mem_range.mpr (by omega : i<n+1))
  omega

private theorem peak_hit (n : ℕ) : ∃ i ≤ n, a i = (peak n : ℤ) := by
  by_cases zero : peak n=0
  · exact ⟨0,Nat.zero_le _,by simp [zero,a]⟩
  obtain ⟨i,hi,eq⟩ := Finset.exists_mem_eq_sup (Finset.range (n+1))
    ⟨0,Finset.mem_range.mpr (by omega)⟩ (fun i => (a i).toNat)
  change peak n=(a i).toNat at eq
  exact ⟨i,by simpa using hi,by omega⟩

/-- The first-passage times of positive levels have a square-logarithmic scale
(in this direction the denominator is the level). -/
def H1 : Prop := ∃ B : ℝ, 0 < B ∧ ∃ t : ℕ → ℕ,
  (∀ m, a (t m)=m ∧ ∀ i < t m, a i ≠ m) ∧
  Tendsto (fun m : ℕ => Real.log (t m : ℝ)^2 / (m : ℝ)) atTop (nhds B)

/-- The walk loses a vanishing fraction of its running maximum after each record. -/
def H2 : Prop :=
  Tendsto (fun n : ℕ =>
    let m := (Finset.range (n+1)).sup (fun i => (a i).toNat)
    ((m : ℝ)-(a n : ℝ))/(m : ℝ)) atTop (nhds 0)

private theorem record_window {t : ℕ → ℕ}
    (first : ∀ m, a (t m)=m ∧ ∀ i < t m, a i ≠ m) (n : ℕ) :
    t (peak n) ≤ n ∧ n < t (peak n+1) := by
  obtain ⟨i,hi,eq⟩ := peak_hit n
  constructor
  · by_contra! h
    exact (first _).2 i (by omega) eq
  · by_contra! h
    have bad := below_peak h
    rw [(first _).1] at bad
    omega

private theorem peak_large {t : ℕ → ℕ}
    (first : ∀ m, a (t m)=m ∧ ∀ i < t m, a i ≠ m) : Tendsto peak atTop atTop := by
  apply tendsto_atTop.mpr
  intro m
  filter_upwards [eventually_ge_atTop (t m)] with n hn
  have h := below_peak hn
  rw [(first _).1] at h
  exact_mod_cast h

private theorem log_sq_mono {i n : ℕ} (h : i ≤ n) :
    Real.log (i : ℝ)^2 ≤ Real.log (n : ℝ)^2 := by
  rcases Nat.eq_zero_or_pos i with rfl | pos
  · simpa only [Nat.cast_zero,Real.log_zero,zero_pow (by decide : 2 ≠ 0)] using sq_nonneg (Real.log (n : ℝ))
  have lo : 1 ≤ (i : ℝ) := by exact_mod_cast pos
  have lg := Real.log_le_log (by positivity : 0 < (i : ℝ)) (by exact_mod_cast h : (i : ℝ) ≤ n)
  nlinarith [Real.log_nonneg lo]

private theorem shift_rate {t : ℕ → ℕ} {B : ℝ}
    (rate : Tendsto (fun m : ℕ => Real.log (t m : ℝ)^2 / (m : ℝ)) atTop (nhds B)) :
    Tendsto (fun m : ℕ => Real.log (t (m+1) : ℝ)^2 / (m : ℝ)) atTop (nhds B) := by
  have next := rate.comp (tendsto_add_atTop_nat 1)
  have small : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have one := (tendsto_const_nhds (x:= (1:ℝ)) (f:= (atTop : Filter ℕ))).add small
  rw [add_zero] at one
  have prod := next.mul one
  rw [mul_one] at prod
  apply prod.congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  change Real.log (t (m+1) : ℝ)^2 / ((m+1 : ℕ):ℝ) * (1+(m:ℝ)⁻¹) = _
  push_cast
  have pos : 0 < (m:ℝ) := by exact_mod_cast hm
  field_simp

theorem main : H1 → H2 → type_of% @OeisA71532.conjecture3 := by
  rintro ⟨B,hB,t,first,rate⟩ loss
  change Tendsto (fun n : ℕ => ((peak n : ℝ)-(a n : ℝ))/(peak n : ℝ)) atTop (nhds 0) at loss
  have grows := peak_large first
  have high : Tendsto (fun n : ℕ => Real.log (n : ℝ)^2 / (peak n : ℝ)) atTop (nhds B) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (rate.comp grows) ((shift_rate rate).comp grows)
    · filter_upwards with n
      exact div_le_div_of_nonneg_right (log_sq_mono (record_window first n).1) (Nat.cast_nonneg _)
    · filter_upwards with n
      exact div_le_div_of_nonneg_right (log_sq_mono (record_window first n).2.le) (Nat.cast_nonneg _)
  have one := (tendsto_const_nhds (x:= (1:ℝ)) (f:= (atTop : Filter ℕ))).sub loss
  rw [sub_zero] at one
  have live := grows.eventually_ge_atTop 1
  have fraction : Tendsto (fun n : ℕ => (a n : ℝ)/(peak n : ℝ)) atTop (nhds 1) := by
    apply one.congr'
    filter_upwards [live] with n hn
    have nz : (peak n : ℝ) ≠ 0 := by exact_mod_cast (by omega : peak n ≠ 0)
    field_simp
    ring
  refine ⟨1/B,one_div_pos.mpr hB,isEquivalent_of_tendsto_one ?_⟩
  have final := (fraction.div high hB.ne').mul_const B
  rw [one_div_mul_cancel hB.ne'] at final
  apply final.congr'
  filter_upwards [live,eventually_ge_atTop 2] with n hn hn2
  have nz : (peak n : ℝ) ≠ 0 := by exact_mod_cast (by omega : peak n ≠ 0)
  have lg : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  change ((a n : ℝ)/(peak n : ℝ))/(Real.log (n:ℝ)^2/(peak n : ℝ))*B =
    (a n : ℝ)/(1/B*Real.log (n:ℝ)^2)
  field_simp

end OMA.R_OeisA71532_conjecture3_R2
