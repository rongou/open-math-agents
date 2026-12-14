import OMAStatements.S_mo_184343
import Mathlib
open OMA.S_mo_184343 Filter Topology
noncomputable section
private def c (t : ℝ) (n : ℕ) := Complex.exp ((t : ℂ) * (n:ℂ)^2 * Complex.I)
private lemma nc (t : ℝ) (n : ℕ) : ‖c t n‖ = 1 := by simp [c, Complex.norm_exp, pow_two, Complex.mul_im, Complex.mul_re] <;> norm_cast <;> simp [Complex.mul_im] 
private def U (t : ℝ) : H →ₗᵢ[ℂ] H where
  toFun v := ⟨fun n => c t n * v n, Memℓp.of_norm (by simpa only [norm_mul, nc, one_mul] using v.2.norm)⟩
  map_add' v w := lp.ext (funext fun n => mul_add _ _ _)
  map_smul' a v := lp.ext (funext fun n => by change _ * (a * _) = a * (_ * _); ring)
  norm_map' v := by rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num) v]; simp [norm_mul,nc]
private lemma act (t : ℝ) (v : H) (n : ℕ) : U t v n = c t n * v n := rfl
private lemma cont (v : H) : Continuous (fun t => U t v) := by
  have h : IsClosed {w : H | Continuous fun t => U t w} := by
    apply isClosed_of_closure_subset
    intro w hw
    rw [Metric.mem_closure_iff] at hw
    apply continuous_iff_continuousAt.mpr
    intro t
    rw [Metric.continuousAt_iff]
    intro ε he
    obtain ⟨y, hy, hd⟩ := hw (ε/3) (by linarith)
    obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp (show Continuous (fun s => U s y) from hy).continuousAt (ε/3) (by linarith)
    refine ⟨δ,hδ,fun {s} hs => ?_⟩
    have H1 := dist_triangle (U s w) (U s y) (U t w)
    have H2 := dist_triangle (U s y) (U t y) (U t w)
    rw [(U s).isometry.dist_eq] at H1
    rw [(U t).isometry.dist_eq] at H2
    have := h hs
    linarith [dist_comm y w]
  apply h.mem_of_tendsto (lp.hasSum_single (by norm_num) v)
  filter_upwards with F
  change Continuous fun t => U t (∑ n ∈ F, lp.single 2 n (v n))
  simp only [map_sum]
  apply continuous_finsetSum
  intro n _
  have e (t : ℝ) : U t (lp.single 2 n (v n)) = c t n • lp.single 2 n (v n) := by
    apply lp.ext; funext k; rw [act]; by_cases hk : n = k <;> simp_all [lp.single_apply]
  simp_rw [e]; unfold c; fun_prop

theorem OMA.solution : type_of% @OMA.S_mo_184343.main := by
  refine ⟨U, fun v => lp.ext (funext fun n => by simp [act,c]), ?_, cont, ?_⟩
  · intro s t v; apply lp.ext; funext n; simp [act,c,add_mul,Complex.exp_add,mul_assoc]
  · intro eq
    have hv : Memℓp (fun n : ℕ => ((n:ℂ)⁻¹)) 2 := by
      rw [memℓp_gen_iff (by norm_num)]
      simpa [Real.rpow_two] using (Real.summable_nat_pow_inv.mpr (show 1 < 2 by decide))
    let v : H := ⟨_,hv⟩
    have h0 : v ∈ dom (fun t => U t) (1 + -1) := by simp [dom]
    rw [eq] at h0
    have d := h0.1.hasDerivAt
    simp only [mul_one] at d
    let w := deriv (fun t => U t v) 0
    have hw (n : ℕ) : w n = (n:ℂ)^2 * Complex.I * (n:ℂ)⁻¹ := by
      have hd := (lp.evalCLM ℝ (fun _ : ℕ => ℂ) 2 n).hasFDerivAt.comp_hasDerivAt 0 d
      change HasDerivAt (fun t => c t n * (n:ℂ)⁻¹) (w n) 0 at hd
      have hh := (((Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))).mul_const ((n:ℂ)^2)).mul_const Complex.I)
      have he := hh.cexp.mul_const ((n:ℂ)⁻¹)
      apply hd.unique
      simpa [c,Function.comp_def] using he
    obtain ⟨n,hn⟩ := exists_nat_gt (‖w‖ + 1)
    have hb := lp.norm_apply_le_norm (by norm_num) w (n+1)
    rw [hw] at hb
    have hn' : ((n+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [show ((n+1:ℕ):ℂ)^2 * Complex.I * ((n+1:ℕ):ℂ)⁻¹ = ((n+1:ℕ):ℂ) * Complex.I by field_simp <;> ring] at hb
    have hb' : (n : ℝ) + 1 ≤ ‖w‖ := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_natCast] at hb
      exact_mod_cast hb
    linarith
