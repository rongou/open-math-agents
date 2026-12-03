import OMAReductions.R_erdos_451_R2

/-! # A second-moment criterion for the first admissible block

Counts in a half-size Chinese-remainder box are averaged over all starts
in one complete period. A sufficiently small second moment forces visits
on opposite sides of a prescribed gap and hence a short good endpoint.
The independent lower bound is due to van Doorn and Tang. -/
-- Credit: @Aranduil
open Finset Filter
namespace OMA.R_erdos_451_R2_H2_R1

private lemma least_exists (k : ℕ) : ∃ n, OMA.S_erdos_451.leastGood k n := by
  classical
  let S := (Ioo k (2*k)).filter Nat.Prime
  let P := ∏ p ∈ S, p
  have pos : 0<P := Finset.prod_pos fun _ hp => (Finset.mem_filter.mp hp).2.pos
  have witness : ∃ n, OMA.S_erdos_451.good k n := by
    refine ⟨(2*k+1)*P,?_,?_⟩
    · have h := Nat.mul_le_mul_left (2*k+1) (show 1≤P by omega)
      simp only [Nat.mul_one] at h
      omega
    · intro p hp lp up hd
      have mem : p∈S := Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨lp,up⟩,hp⟩
      have div : p ∣ (2*k+1)*P := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun z : ℕ => z) mem) _
      obtain ⟨i,hi,part⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
      obtain ⟨ipos,icap⟩ := Finset.mem_Icc.mp hi
      have big := Nat.mul_le_mul_left (2*k+1) (show 1≤P by omega)
      simp only [Nat.mul_one] at big
      have sum : (2*k+1)*P-i+i=(2*k+1)*P := Nat.sub_add_cancel (by omega)
      have di := (Nat.dvd_add_iff_right part).mpr (sum ▸ div)
      have := Nat.le_of_dvd ipos di
      omega
  exact ⟨Nat.find witness,Nat.find_spec witness,fun _ hn => Nat.find_min' witness hn⟩

/-- Each fixed power lies below the quantitative van Doorn--Tang threshold eventually. -/
private lemma power_below_threshold (d : ℕ) :
    ∀ᶠ k : ℕ in atTop, (k:ℝ)^d ≤ Real.exp ((Real.log k)^2/(20*Real.log (Real.log k))) := by
  let c : ℝ := (20*((d:ℝ)+1))⁻¹
  have pos : 0<c := by dsimp [c]; positivity
  have ltend : Tendsto (fun k : ℕ => Real.log (k:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have bound := ltend.eventually (Real.isLittleO_log_id_atTop.bound pos)
  filter_upwards [bound,ltend.eventually_gt_atTop 1,Filter.eventually_gt_atTop (0:ℕ)] with k b large kp
  let x := Real.log (k:ℝ)
  have xlarge : 1<x := large
  have xp : 0<x := by linarith
  have lp : 0<Real.log x := Real.log_pos xlarge
  change ‖Real.log x‖≤c*‖x‖ at b
  rw [Real.norm_eq_abs,abs_of_pos lp,Real.norm_eq_abs,abs_of_pos xp] at b
  have coef : 0<20*((d:ℝ)+1) := by positivity
  have times : Real.log x * (20*((d:ℝ)+1)) ≤ x := by
    apply (le_div_iff₀ coef).mp
    simpa only [c,div_eq_mul_inv,mul_comm] using b
  have weak : (d:ℝ)*(20*Real.log x)≤x := by nlinarith
  have prod := mul_le_mul_of_nonneg_right weak xp.le
  have expArg : (d:ℝ)*x ≤ x^2/(20*Real.log x) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [prod]
  have kpos : 0<(k:ℝ) := by exact_mod_cast kp
  calc (k:ℝ)^d = Real.exp ((d:ℝ)*x) := by
         rw [Real.exp_nat_mul,Real.exp_log kpos]
       _ ≤ _ := Real.exp_le_exp.mpr expArg

/-- The upper edge of the published short prime interval lies below 2k eventually. -/
private lemma short_band :
    ∀ᶠ k : ℕ in atTop, (k:ℝ)+3*(k:ℝ)^(21/40:ℝ) ≤ 2*(k:ℝ) := by
  have t : Tendsto (fun k : ℕ => (k:ℝ)^(19/40:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<19/40)).comp tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually_ge_atTop 3,Filter.eventually_gt_atTop (0:ℕ)] with k bound hk
  have pos : 0<(k:ℝ) := by exact_mod_cast hk
  have prod := mul_le_mul_of_nonneg_right bound (Real.rpow_nonneg pos.le (21/40:ℝ))
  have eq : (k:ℝ)^(19/40:ℝ)*(k:ℝ)^(21/40:ℝ)=(k:ℝ) := by
    rw [← Real.rpow_add pos,show (19/40:ℝ)+21/40=1 by norm_num,Real.rpow_one]
  rw [eq] at prod
  linarith

/-- Transfer the published integer-valued theorem to the natural-number polynomial exclusion. -/
private lemma polynomial_exclusion
    (published : ∃ K : ℕ, ∀ k : ℕ, K≤k → ∀ n : ℤ, 2*(k:ℤ)<n →
      (n:ℝ)≤Real.exp ((Real.log k)^2/(20*Real.log (Real.log k))) →
      ∃ p : ℕ,p.Prime ∧ (k:ℝ)<p ∧ (p:ℝ)<(k:ℝ)+3*(k:ℝ)^(21/40:ℝ) ∧
        (p:ℤ) ∣ ∏ j ∈ Icc 1 k, (n-(j:ℤ))) :
    ∀ d : ℕ, ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 2*k<n → n≤k^d →
      ∃ p : ℕ, p.Prime ∧ k<p ∧ p<2*k ∧ p ∣ ∏ j ∈ Icc 1 k,(n-j) := by
  obtain ⟨K,hK⟩ := published
  intro d
  filter_upwards [power_below_threshold d,short_band,Filter.eventually_ge_atTop K] with k lim band hk
  intro n hn nd
  have cap : (n:ℝ)≤(k:ℝ)^d := by exact_mod_cast nd
  obtain ⟨p,hp,lo,hi,dvd⟩ := hK k hk n (by exact_mod_cast hn) (by exact_mod_cast cap.trans lim)
  refine ⟨p,hp,by exact_mod_cast lo,by exact_mod_cast hi.trans_le band,?_⟩
  have natprod : ((∏ j ∈ Icc 1 k,(n-j):ℕ):ℤ) = ∏ j ∈ Icc 1 k, ((n:ℤ)-(j:ℤ)) := by
    push_cast
    apply Finset.prod_congr rfl
    intro j hj
    have := (Finset.mem_Icc.mp hj).2
    exact Int.ofNat_sub (by omega)
  rw [← natprod] at dvd
  exact_mod_cast dvd

/-- A successful correlation test produces a short admissible endpoint. -/
def H1 : Prop := ∀ k L : ℕ,
    let S := (Ioo k (2*k)).filter Nat.Prime
    let P := ∏ p ∈ S, p
    let K := fun t : ℕ => ∏ p ∈ S,
      (let w := (p-k-1)/2+1
       let r := t%p
       (w-r)+(w-(p-r)))
    P*((L+1)*K 0 + 2*(∑ d ∈ range L,(L-d)*K (d+1))) < 2*((L+1)*K 0)^2 →
    ∃ n : ℕ, OMA.S_erdos_451.good k n ∧ n≤2*L+3*k+2

/-- The outstanding analytic estimate need only hold at one subexponential window length. -/
def H2 : Prop := ∀ m : ℕ, 0 < m → ∀ᶠ k : ℕ in atTop, ∃ L : ℕ,
    (2*L+3*k+2)^m < 2^k ∧
    let S := (Ioo k (2*k)).filter Nat.Prime
    let P := ∏ p ∈ S, p
    let K := fun t : ℕ => ∏ p ∈ S,
      (let w := (p-k-1)/2+1
       let r := t%p
       (w-r)+(w-(p-r)))
    P*((L+1)*K 0 + 2*(∑ d ∈ range L,(L-d)*K (d+1))) < 2*((L+1)*K 0)^2

/-- The published van Doorn--Tang lower bound (arXiv:2606.19863), in the integer form of
their accompanying Lean statement. This reduction proves its transfer to every polynomial. -/
def H3 : Prop := ∃ K : ℕ, ∀ k : ℕ, K≤k → ∀ n : ℤ, 2*(k:ℤ)<n →
      (n:ℝ)≤Real.exp ((Real.log k)^2/(20*Real.log (Real.log k))) →
      ∃ p : ℕ,p.Prime ∧ (k:ℝ)<p ∧ (p:ℝ)<(k:ℝ)+3*(k:ℝ)^(21/40:ℝ) ∧
        (p:ℤ) ∣ ∏ j ∈ Icc 1 k, (n-(j:ℤ))

theorem main : H1 → H2 → H3 → OMA.R_erdos_451_R2.H2 := by
  intro transfer moment exclude
  choose f hf using least_exists
  refine ⟨f,fun k _ => hf k,?_,?_⟩
  · intro m hm
    filter_upwards [moment m hm] with k h
    obtain ⟨L,small,stats⟩ := h
    obtain ⟨n,good,lim⟩ := transfer k L stats
    exact (Nat.pow_le_pow_left (((hf k).2 good).trans lim) m).trans_lt small
  · intro d
    filter_upwards [polynomial_exclusion exclude d] with k h
    by_contra! bound
    obtain ⟨p,hp,lp,up,div⟩ := h (f k) (hf k).1.1 bound
    exact (hf k).1.2 p hp lp up div

end OMA.R_erdos_451_R2_H2_R1
