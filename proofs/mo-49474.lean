import OMAStatements.S_mo_49474
import Mathlib
open Complex Filter Topology OMA.S_mo_49474
private noncomputable abbrev p : ℂ := 2 * (Real.pi : ℂ) * I
private lemma pn : p ≠ 0 := by
  dsimp [p]
  apply mul_ne_zero
  · norm_num
  · exact I_ne_zero
private lemma wn (n : ℕ) : w n ≠ 0 := div_ne_zero pn (by exact_mod_cast (by omega : n + 3 ≠ 0))
private lemma wt : Tendsto w atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).comp (tendsto_add_atTop_nat 2)
  convert (tendsto_const_nhds (x := p)).mul h using 1 <;> simp [w, p, Function.comp_def, Nat.cast_add, div_eq_mul_inv, add_assoc]
  funext n; norm_num [w,div_eq_mul_inv]
private noncomputable def q (n : ℕ) (z : ℂ) := (exp (w n * z)-1)/w n
private lemma qt (z : ℂ) : Tendsto (fun n => q n z) atTop (𝓝 z) := by
  have d := ((hasDerivAt_id (0:ℂ)).mul_const z).cexp
  have h := (hasDerivAt_iff_tendsto_slope.mp d).comp (tendsto_nhdsWithin_iff.mpr ⟨wt, Eventually.of_forall wn⟩)
  simpa [q, Function.comp_def, slope_def_field, id_eq] using h
private def ks (n : ℕ) : Fin 3 → ℕ := ![1,2,n+4]
private noncomputable def c (n : ℕ) (v : ℂ) : Fin 3 → ℂ := ![-2 / w n ^2, 1 / w n ^2, v]
private noncomputable def aa (n : ℕ) (v : ℂ) (j : Fin 3) := c n v j * (exp ((ks n j : ℂ)*w n)-1)
private lemma nr (n : ℕ) (j : Fin 3) : exp ((ks n j : ℂ)*w n) ≠ 1 := by
  intro h
  obtain ⟨m, hm⟩ := exp_eq_one_iff.mp h
  have e : (ks n j : ℂ) = (m:ℂ)*(n+3) := by
    unfold w at hm
    field_simp at hm
    exact (div_eq_iff (by exact_mod_cast (by omega : n+3 ≠ 0))).mp hm
  have ei : (ks n j : ℤ) = m*(n+3) := by exact_mod_cast e
  have hn : (0:ℤ) ≤ n+3 := by positivity
  rcases le_or_gt m 0 with hm0|hm0
  · have hh := mul_nonpos_of_nonpos_of_nonneg hm0 hn
    fin_cases j <;> simp [ks] at ei <;> omega
  · rcases eq_or_lt_of_le (show 1 ≤ m by omega) with hm1|hm1
    · subst m; fin_cases j <;> simp [ks] at ei <;> omega
    · have hh := mul_le_mul_of_nonneg_right (show 2 ≤ m by omega) hn
      fin_cases j <;> simp [ks] at ei <;> omega
private lemma hi (n : ℕ) : ((n:ℂ)+4)*w n = p+w n := by
  have hn : (n:ℂ)+3 ≠ 0 := by exact_mod_cast (by omega : n+3 ≠ 0)
  change ((n:ℂ)+4)*(p/_) = p+p/_
  field_simp [hn]; ring
private noncomputable def A (n : ℕ) (v z : ℂ) := q n z ^2 + v*(exp ((p+w n)*z)-1)
private lemma form (n : ℕ) (v z : ℂ) : summed (ks n) (aa n v) n z = A n v z := by
  unfold summed aa
  simp_rw [mul_div_cancel_right₀ _ (sub_ne_zero.mpr (nr n _))]
  simp [Fin.sum_univ_three,ks,c,A,q, Nat.cast_add, hi, show (2:ℂ)*w n*z = w n*z+w n*z by ring, exp_add]
  field_simp; ring
private lemma dif (n : ℕ) (v z : ℂ) : input (ks n) (aa n v) n z = A n v (z+1)-A n v z := by
  rw [← form, ← form]
  unfold summed input aa
  simp_rw [mul_div_cancel_right₀ _ (sub_ne_zero.mpr (nr n _)), mul_add, mul_one, exp_add]
  rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intros; ring
private noncomputable def L (v z : ℂ) := z^2 + v*(exp (p*z)-1)
private lemma lim (v z : ℂ) : Tendsto (fun n => A n v z) atTop (𝓝 (L v z)) := by
  have h : Tendsto (fun n => p+w n) atTop (𝓝 p) := by simpa using (tendsto_const_nhds (x := p)).add wt
  exact ((qt z).pow 2).add (tendsto_const_nhds.mul ((continuous_exp.continuousAt.tendsto.comp (h.mul_const z)).sub tendsto_const_nhds))
private lemma inp (v z : ℂ) : Tendsto (fun n => input (ks n) (aa n v) n z) atTop (𝓝 (2*z+1)) := by
  simp_rw [dif]; convert (lim v (z+1)).sub (lim v z) using 2
  simp [L,mul_add,exp_add,p,exp_two_pi_mul_I]; ring
 theorem OMA.solution : type_of% @OMA.S_mo_49474.main := by
  refine ⟨ks, fun n => aa n 0, fun n => aa n 1, L 0,L 1,nr, ?_, ?_⟩
  · intro h
    have e := congrFun h (1/2)
    have he : exp ((Real.pi : ℂ) * I) ≠ 1 := by
      rw [exp_pi_mul_I]
      norm_num
    apply he
    change (1/2:ℂ)^2 + 0*_ = (1/2:ℂ)^2 + 1*(exp (p*(1/2))-1) at e
    rw [show p*(1/2) = (Real.pi:ℂ)*I by unfold p; ring] at e
    linear_combination -e
  · intro z; simp_rw [form]; exact ⟨inp 0 z,inp 1 z,lim 0 z,lim 1 z⟩
