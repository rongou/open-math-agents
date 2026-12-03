import OMAStatements.S_oeis_a086753

/-!
# Distinct coefficients in a slice of Pascal's tetrahedron (A086753)

Vladimir Reshetnikov proposed the asymptotic in 2021. The registered
statement is by Sudharsan Rajendiran. The prime-gap obstruction and
factorial collision identity appear in perturbedmuffin’s LeftToSolve notes.
The proof combines a bound on both factorial shifts, uniqueness at fixed
shifts, and Watt’s short-interval theorem (Acta Arithmetica 72, 1995,
Theorem 1). `PrimeCoverage` states the analytic input explicitly.
-/

namespace OMA.R_oeis_a086753_R1
open Filter Asymptotics OMA.S_oeis_a086753
open scoped Topology

private theorem normalized {n H D K g u : ℕ} (hn : 0<n) (hD : 0<D)
    (hw : u≤(n+1)*g+(n+1)*(n/D+1)+(n+1)*((K*H+1)*(H+1))) :
    (u:ℝ)/(n:ℝ)^2 ≤ 2*(g:ℝ)/n+2/(D:ℝ)+2/(n:ℝ)+2*((K:ℝ)+1)*((H:ℝ)+1)^2/n := by
  have N : (0:ℝ)<n := by exact_mod_cast hn
  have N1 : (1:ℝ)≤n := by exact_mod_cast hn
  have d : (0:ℝ)<D := by exact_mod_cast hD
  have q : (↑(n/D):ℝ) ≤ (n:ℝ)/D := by
    apply (le_div_iff₀ d).mpr
    exact_mod_cast Nat.div_mul_le_self n D
  have w : (u:ℝ) ≤ ((n:ℝ)+1)*g+(n+1)*((↑(n/D):ℝ)+1)+(n+1)*((K*H+1:ℕ):ℝ)*((H:ℝ)+1) := by
    push_cast
    exact_mod_cast (by simpa only [Nat.mul_assoc] using hw :
      u≤(n+1)*g+(n+1)*(n/D+1)+(n+1)*(K*H+1)*(H+1))
  have nn : (n:ℝ)+1≤2*n := by linarith
  have KH : ((K*H+1:ℕ):ℝ) ≤ ((K:ℝ)+1)*(H+1) := by push_cast;nlinarith
  apply (div_le_iff₀ (sq_pos_of_pos N)).mpr
  calc (u:ℝ) ≤ _ := w
       _ ≤ (2*n:ℝ)*g+2*n*((n:ℝ)/D+1)+(2*n)*(((K:ℝ)+1)*(H+1))*(H+1) := by gcongr
       _ = _ := by field_simp;ring


private theorem negligible (u : ℕ → ℕ) (g : ℕ → ℕ → ℕ)
    (h : ∃ H : ℕ → ℕ, Filter.Tendsto (fun n : ℕ => ((H n:ℝ)+1)^2/(n:ℝ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun n : ℕ => (g n (H n):ℝ)/(n:ℝ)) Filter.atTop (nhds 0))
    (bound : ∀ D : ℕ, 0<D → ∃ K : ℕ, ∀ n H : ℕ, 2*D*H≤n →
      u n ≤ (n+1)*g n H+(n+1)*(n/D+1)+(n+1)*((K*H+1)*(H+1))) :
    Tendsto (fun n : ℕ => (u n:ℝ)/(n:ℝ)^2) atTop (𝓝 0) := by
  obtain ⟨H,small,gaps⟩:=h
  have inv : Tendsto (fun n:ℕ=>(n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨D,hD⟩:=exists_nat_gt (2/ε)
  have Dc : (0:ℝ)<D := lt_trans (by positivity) hD
  have dn : 0<D := by exact_mod_cast Dc
  have ed : (2:ℝ)/D<ε := (div_lt_iff₀ Dc).mpr (by linarith [(div_lt_iff₀ hε).mp hD])
  obtain ⟨K,finite⟩:=bound D dn
  have four : Tendsto (fun n:ℕ=>2*((g n (H n):ℝ)/n)+2/(D:ℝ)+2*(n:ℝ)⁻¹+
      (2*((K:ℝ)+1))*(((H n:ℝ)+1)^2/(n:ℝ))) atTop (𝓝 (2/(D:ℝ))) := by
    simpa using (((((tendsto_const_nhds (x:=(2:ℝ))).mul gaps).add
      (tendsto_const_nhds (x:=(2/(D:ℝ))))).add ((tendsto_const_nhds (x:=(2:ℝ))).mul inv)).add
      ((tendsto_const_nhds (x:=(2*((K:ℝ)+1)))).mul small))
  have tiny := small.eventually_lt_const (show (0:ℝ)<1/(2*(D:ℝ)) by positivity)
  filter_upwards [eventually_ge_atTop 1,tiny,four.eventually_lt_const ed] with n hn sm lt
  have N : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have pos : (0:ℝ)<2*D := by positivity
  have bound : (H n:ℝ)≤((H n:ℝ)+1)^2 := by nlinarith [sq_nonneg (H n:ℝ)]
  have hc : (H n:ℝ)/(n:ℝ)<1/(2*(D:ℝ)) := (div_le_div_of_nonneg_right bound N.le).trans_lt sm
  have hc' : (2*(D:ℝ))*(H n:ℝ)≤n := by
    have q:=(div_lt_div_iff₀ N pos).mp hc
    linarith
  have top : 2*D*H n≤n := by exact_mod_cast hc'
  have m:=normalized (n:=n) (by omega) dn (finite n (H n) top)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  exact m.trans_lt (by simpa only [div_eq_mul_inv,mul_assoc] using lt)


private theorem extraction
  (u : ℕ → ℕ) (lo : ∀ n, n^2+6*n ≤ 12*(a n+u n))
  (hi : ∀ n, 12*a n ≤ n^2+6*n+12)
  (hlost : Tendsto (fun n : ℕ => (u n:ℝ)/(n:ℝ)^2) atTop (𝓝 0)) :
  IsEquivalent atTop (fun n : ℕ => (a n:ℝ))
    (fun n : ℕ => ((n:ℝ)^2+6*(n:ℝ)-12)/12) := by
  have inv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have lower : Tendsto (fun n : ℕ => 1/12-(u n:ℝ)/(n:ℝ)^2) atTop (𝓝 (1/12)) := by
    simpa using (tendsto_const_nhds (x:=(1/12:ℝ))).sub hlost
  have upperL : Tendsto (fun n : ℕ => (1/12:ℝ)+(1/2:ℝ)*(n:ℝ)⁻¹+((n:ℝ)⁻¹)^2) atTop (𝓝 (1/12)) := by
    simpa using ((tendsto_const_nhds (x:=(1/12:ℝ))).add ((tendsto_const_nhds (x:=(1/2:ℝ))).mul inv)).add (inv.pow 2)
  have denL : Tendsto (fun n : ℕ => (1/12:ℝ)+(1/2:ℝ)*(n:ℝ)⁻¹-((n:ℝ)⁻¹)^2) atTop (𝓝 (1/12)) := by
    simpa using ((tendsto_const_nhds (x:=(1/12:ℝ))).add ((tendsto_const_nhds (x:=(1/2:ℝ))).mul inv)).sub (inv.pow 2)
  have num : Tendsto (fun n : ℕ => (a n:ℝ)/(n:ℝ)^2) atTop (𝓝 (1/12)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upperL
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have pos : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
      have hlo : (n:ℝ)^2+6*n ≤ 12*((a n:ℝ)+(u n:ℝ)) := by exact_mod_cast lo n
      field_simp
      nlinarith
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have pos : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
      have hhi : 12*(a n:ℝ) ≤ (n:ℝ)^2+6*n+12 := by exact_mod_cast hi n
      field_simp
      nlinarith
  apply Asymptotics.isEquivalent_of_tendsto_one
  have q := num.div denL (by norm_num : (1/12:ℝ)≠0)
  have q' : Tendsto (fun n:ℕ => ((a n:ℝ)/(n:ℝ)^2)/
      ((1/12:ℝ)+(1/2:ℝ)*(n:ℝ)⁻¹-((n:ℝ)⁻¹)^2)) atTop (𝓝 1) := by
    change Tendsto (fun n : ℕ => ((a n:ℝ)/(n:ℝ)^2)/((1/12:ℝ)+(1/2:ℝ)*(n:ℝ)⁻¹-((n:ℝ)⁻¹)^2)) atTop (𝓝 ((1/12:ℝ)/(1/12))) at q
    norm_num at q ⊢
    exact q
  refine q'.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have pos : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have pos2 : 2≤(n:ℝ) := by exact_mod_cast hn
  have hh : 0 < (n:ℝ)^2+6*n-12 := by nlinarith [sq_nonneg (n:ℝ)]
  have e : (1/12:ℝ)+(1/2:ℝ)*(n:ℝ)⁻¹-((n:ℝ)⁻¹)^2 =
      (((n:ℝ)^2+6*n-12)/12)/(n:ℝ)^2 := by field_simp;ring
  dsimp
  rw [e]
  field_simp

def H1 : Prop := by
  classical
  exact let G : ℕ → ℕ → Finset ℕ := fun n H =>
    (Finset.range (n+1)).filter (fun z => ¬ ∃ p : ℕ, p.Prime ∧ z<p ∧ p≤z+H)
  ∃ H : ℕ → ℕ,
    Filter.Tendsto (fun n : ℕ => ((H n:ℝ)+1)^2/(n:ℝ)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n : ℕ => ((G n (H n)).card:ℝ)/(n:ℝ)) Filter.atTop (nhds 0)
 
def H2 : Prop := by
  classical
  exact let G : ℕ → ℕ → Finset ℕ := fun n H =>
    (Finset.range (n+1)).filter (fun z => ¬ ∃ p : ℕ, p.Prime ∧ z<p ∧ p≤z+H)
  ∀ D : ℕ, 0<D → ∃ K : ℕ, ∀ n H : ℕ, 2*D*H≤n →
    n^2+6*n ≤ 12*(OMA.S_oeis_a086753.a n+(n+1)*(G n H).card+(n+1)*(n/D+1)+(n+1)*((K*H+1)*(H+1))) ∧
      12*OMA.S_oeis_a086753.a n ≤ n^2+6*n+12

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a086753.main := by
  classical
  intro hp hc
  let g : ℕ → ℕ → ℕ := fun n H => ((Finset.range (n+1)).filter (fun z => ¬ ∃ p : ℕ, p.Prime ∧ z<p ∧ p≤z+H)).card
  let u : ℕ → ℕ := fun n => (n^2+6*n+11)/12-a n
  apply extraction u
  · intro n
    dsimp [u]
    omega
  · obtain ⟨K,h⟩:=hc 1 (by decide)
    intro n
    exact (h n 0 (by simp)).2
  · apply negligible u g hp
    intro D hD
    obtain ⟨K,h⟩:=hc D hD
    refine ⟨K,?_⟩
    intro n H ht
    have v:=(h n H ht).1
    change n^2+6*n ≤ 12*(a n+(n+1)*g n H+(n+1)*(n/D+1)+(n+1)*((K*H+1)*(H+1))) at v
    dsimp only [u]
    omega
end OMA.R_oeis_a086753_R1
