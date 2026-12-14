import OMAStatements.S_mo_374083
import Mathlib
open OMA.S_mo_374083 Filter Topology
private theorem aux (x b : ℝ) (hx : 1 < x) (hb : x ≤ b) :
    Tendsto (A x b) atTop (𝓝 (L x b)) ∧ 0 < L x b := by
  have xp : 0 < x := by linarith
  let t := x⁻¹
  have ht : 0 < t := inv_pos.mpr xp
  have ht1 : t < 1 := inv_lt_one_of_one_lt₀ hx
  have hrec (n : ℕ) : A x b (n+2) = A x b (n+1) + t^(2*n+3)*A x b n := by
    unfold A
    rw [C, tri, pow_add, tri, pow_add]
    have he : 2*n+3 = (n+1)+(n+2) := by omega
    simp only [t, inv_pow, he, pow_add]
    field_simp
  have pos (n : ℕ) : 0 < A x b n := by
    induction n using Nat.twoStepInduction with
    | zero => simp [A,C,tri]
    | one => simp [A,C,tri]; exact div_pos (by linarith) (by positivity)
    | more n h k => rw [hrec]; exact add_pos_of_pos_of_nonneg k (mul_nonneg (by positivity) h.le)
  have mono : Monotone (A x b) := monotone_nat_of_le_succ (by
    intro n; cases n with
    | zero => simpa [A,C,tri,le_div_iff₀ xp] using hb
    | succ n => rw [hrec]; linarith [mul_pos (by positivity : 0 < t^(2*n+3)) (pos n)])
  have bp : 0 < b := xp.trans_le hb
  let s (n : ℕ) := ∑ i ∈ Finset.range n, t^i
  have bound (n : ℕ) : A x b (n+1) ≤ b/x * Real.exp (s n) := by
    induction n with
    | zero => simp [A,C,tri,s]
    | succ n ih =>
      have hpow : t^(2*n+3) ≤ t^n := pow_le_pow_of_le_one ht.le ht1.le (by omega)
      have hstep := mul_le_mul hpow (mono (Nat.le_succ n)) (pos n).le (by positivity : 0 ≤ t^n)
      calc A x b (n+2) ≤ A x b (n+1) * (1+t^n) := by rw [hrec]; linarith
           _ ≤ (b/x * Real.exp (s n)) * Real.exp (t^n) := mul_le_mul ih (by linarith [Real.add_one_le_exp (t^n)]) (by positivity) (by positivity)
           _ = _ := by simp [s,Finset.sum_range_succ,Real.exp_add,mul_assoc]
  have geom := hasSum_geometric_of_lt_one ht.le ht1
  let B := b/x * Real.exp ((1-t)⁻¹)
  have ub (n : ℕ) : A x b n ≤ B := by
    apply (mono (Nat.le_succ n)).trans ((bound n).trans _)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    exact geom.summable.sum_le_tsum _ (fun _ _ => by positivity) |>.trans_eq geom.tsum_eq
  let f := A x b
  have conv := tendsto_atTop_ciSup mono (show BddAbove (Set.range f) from ⟨B, by rintro _ ⟨n,rfl⟩; exact ub n⟩)

  have series : HasSum (fun n => t^(2*n+3)*f n) ((⨆ n, f n) - b/x) := by
    apply (hasSum_iff_tendsto_nat_of_nonneg (fun n => mul_nonneg (pow_nonneg ht.le (2*n+3)) (pos n).le) _).2
    have eqs (n : ℕ) : ∑ i ∈ Finset.range n, t^(2*i+3)*f i = f (n+1)-b/x := by
      induction n with
      | zero => simp [f,A,C,tri]
      | succ n ih => rw [Finset.sum_range_succ,ih]; dsimp [f]; rw [hrec]; ring
    change Tendsto (fun n => ∑ i ∈ Finset.range n, t^(2*i+3)*f i) atTop (𝓝 ((⨆ n, f n) - b/x))
    rw [show (fun n => ∑ i ∈ Finset.range n, t^(2*i+3)*f i) = (fun n => f (n+1)-b/x) by funext n; exact eqs n]
    exact (conv.comp (tendsto_add_atTop_nat 1)).sub_const _
  have e : L x b = ⨆ n, f n := by unfold L; rw [show (∑' n, x⁻¹^(2*n+3)*A x b n) = _ from series.tsum_eq]; ring
  rw [e]; exact ⟨conv,(pos 0).trans_le (le_ciSup ⟨B,by rintro _ ⟨n,rfl⟩; exact ub n⟩ 0)⟩

theorem OMA.solution : type_of% @OMA.S_mo_374083.main := by
  intro x hx
  dsimp only
  obtain ⟨hp,pp⟩ := aux x (x+1) hx (by linarith)
  obtain ⟨hq,pq⟩ := aux x x hx le_rfl
  have xp : 0 < x := by linarith
  refine ⟨pq,pp,?_,hq,?_,?_⟩
  · simpa [Pi.div_def,A,div_div_div_cancel_right₀ (pow_ne_zero _ xp.ne')] using hp.div hq pq.ne'
  · convert hp.div_const (L x (x+1)/L x x) using 1
    field_simp
  · apply Tendsto.congr' _ ((hp.sub hq).const_mul x)
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp [A,tri,pow_add,pow_succ]; field_simp <;> ring
