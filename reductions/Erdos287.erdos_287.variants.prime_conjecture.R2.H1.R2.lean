import OMAReductions.R_Erdos287_erdos_287_variants_prime_conjecture_R2
import Mathlib

/-! Count primes with sixth-root rough shifts by summing a signed minorant
against logarithmically weighted primes in odd arithmetic progressions. -/

open Filter Finset
open scoped Classical Topology
namespace OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R2_H1_R2
noncomputable section

/-- A finite lower sieve with normalized mass and support below level 0.49. -/
def H1 : Prop :=
  ∀ᶠ N : ℕ in atTop, ∃ (D : Finset ℕ) (w : ℕ → ℝ),
    (∀ d ∈ D, (1 ≤ d ∧ d ≤ ⌊(N:ℝ)^(49/100:ℝ)⌋₊) ∧ Odd d ∧ |w d| ≤ 1) ∧
    (∀ q : ℕ, q.Prime →
      (∑ d ∈ D, if d ∣ 2*q-1 then w d else 0) ≤
        if ∀ r : ℕ, r.Prime → r^6 ≤ 2*N → ¬r ∣ 2*q-1 then (1:ℝ) else 0) ∧
    (341140/100000:ℝ) ≤ (∑ d ∈ D, w d / d.totient) * Real.log N

/-- A dyadic mean error estimate for the class of the inverse of two. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    let P := ((Icc 1 N).filter Nat.Prime).filter (fun q => N ≤ 2*q-1)
    let θ (d : ℕ) := ∑ q ∈ P, if d ∣ 2*q-1 then Real.log q else 0
    ∑ d ∈ Icc 1 ⌊(N:ℝ)^(49/100:ℝ)⌋₊,
      (if Odd d then |θ d - (N:ℝ)/2/d.totient| else 0) ≤ C*N/(Real.log N)^2

theorem main : H1 → H2 → OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R2.H1 := by
  intro sieve mean
  obtain ⟨C,hC,dist⟩ := mean
  have grows := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply eventually_atTop.mp
  filter_upwards [sieve,dist,grows.eventually_ge_atTop (100000*C),eventually_gt_atTop (1:ℕ)]
    with N weights err lg pos
  obtain ⟨D,w,support,minor,mass⟩ := weights
  let P := ((Icc 1 N).filter Nat.Prime).filter (fun q => N ≤ 2*q-1)
  let keep (q : ℕ) := ∀ r : ℕ, r.Prime → r^6 ≤ 2*N → ¬r ∣ 2*q-1
  let θ (d : ℕ) := ∑ q ∈ P, if d ∣ 2*q-1 then Real.log q else 0
  let E (d : ℕ) := if Odd d then |θ d - (N:ℝ)/2/d.totient| else 0
  let Q := ⌊(N:ℝ)^(49/100:ℝ)⌋₊
  have lpos : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast pos)
  have inc : D ⊆ Icc 1 Q := fun d hd => mem_Icc.mpr (support d hd).1
  have enon (d : ℕ) : 0 ≤ E d := by dsimp [E]; split <;> positivity
  change ∑ d ∈ Icc 1 Q, E d ≤ C*N/(Real.log N)^2 at err
  change 100000*C ≤ Real.log (N:ℝ) at lg
  have delta : |(∑ d ∈ D, w d*θ d) - (N:ℝ)/2*(∑ d ∈ D,w d/d.totient)| ≤
      (1/100000:ℝ)*N/Real.log N := by
    calc
      _ = |∑ d ∈ D,w d*(θ d-(N:ℝ)/2/d.totient)| := by
        rw [Finset.mul_sum,←Finset.sum_sub_distrib]
        congr 1
        exact sum_congr rfl (fun d _ => by ring)
      _ ≤ ∑ d ∈ D,E d := by
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        apply sum_le_sum
        intro d hd
        rw [abs_mul,show E d = _ from if_pos (support d hd).2.1]
        exact mul_le_of_le_one_left (abs_nonneg _) (support d hd).2.2
      _ ≤ _ := by
        apply (sum_le_sum_of_subset_of_nonneg inc (fun d _ _ => enon d)).trans
        apply err.trans
        apply (div_le_div_iff₀ (sq_pos_of_pos lpos) lpos).mpr
        nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) N)
          (mul_nonneg lpos.le (sub_nonneg.mpr lg))]
  have upper : (∑ d ∈ D,w d*θ d) ≤ ((P.filter keep).card:ℝ)*Real.log N := by
    calc
      _ = ∑ q ∈ P,(∑ d ∈ D,if d ∣ 2*q-1 then w d else 0)*Real.log q := by
        simp only [θ,Finset.mul_sum,Finset.sum_mul,mul_ite,ite_mul,mul_zero,zero_mul]
        exact sum_comm
      _ ≤ ∑ q ∈ P,if keep q then Real.log N else 0 := by
        apply sum_le_sum
        intro q hq
        obtain ⟨bounds,pr⟩ := mem_filter.mp (mem_filter.mp hq).1
        have lq : 0 ≤ Real.log (q:ℝ) := Real.log_nonneg (by exact_mod_cast (mem_Icc.mp bounds).1)
        have h := mul_le_mul_of_nonneg_right (minor q pr) lq
        change _ ≤ (if keep q then (1:ℝ) else 0)*Real.log q at h
        split_ifs at h ⊢ with hk
        · simp only [one_mul] at h
          exact h.trans (Real.log_le_log (by exact_mod_cast pr.pos) (by exact_mod_cast (mem_Icc.mp bounds).2))
        · simpa only [zero_mul] using h
      _ = _ := by rw [←sum_filter]; simp
  have norm := mul_le_mul_of_nonneg_left mass (Nat.cast_nonneg (α:=ℝ) N)
  have low := mul_le_mul_of_nonneg_right (abs_le.mp delta).1 lpos.le
  have high := mul_le_mul_of_nonneg_right upper lpos.le
  rw [neg_mul,div_mul_cancel₀ _ lpos.ne'] at low
  have cnt : (17/10:ℝ)*N/(Real.log N)^2 ≤ ((P.filter keep).card:ℝ) := by
    apply (div_le_iff₀ (sq_pos_of_pos lpos)).mpr
    nlinarith only [norm,low,high,Nat.cast_nonneg (α:=ℝ) N]
  have band : P = (Icc ((N+2)/2) N).filter Nat.Prime := by
    ext q
    simp only [P,mem_filter,mem_Icc]
    constructor
    · rintro ⟨⟨⟨_,u⟩,pr⟩,l⟩
      exact ⟨⟨by omega,u⟩,pr⟩
    · rintro ⟨⟨l,u⟩,pr⟩
      exact ⟨⟨⟨pr.pos,u⟩,pr⟩,by omega⟩
  rw [band,filter_filter] at cnt
  exact cnt

end
end OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R2_H1_R2
