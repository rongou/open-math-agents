import OMAStatements.S_arxiv_2303_04446

-- Problem: Instability conditions for reaction-diffusion-ODE systems (completeness of the direct test)
-- Upstream: formal-conjectures statements/arxiv-2303.04446.lean:0 (declaration OMA.S_arxiv_2303_04446.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)
-- Disproof. System: diffusion 1, reaction -3, length 1, sensor 0, a = 1, b = 0, c = 1.
-- Growing mode: rate 1, x = sinh 2, z t = sinh (2 - 2 t).
-- Feasible at every order n >= 1: Q ((x, p), (y, q)) = x y + sum_{k < n} (k!)^2 p_k q_k. On the
-- boundary set x = p_0, and with N = sum (k!)^2 p_k^2 one gets
-- Q (A v, v) = p_0^2 + sum k! (k+2)! p_{k+2} p_k - 3 N <= N + N - 3 N < 0.

namespace OMA.Arxiv230304446

open OMA.S_arxiv_2303_04446 Polynomial

def S0 : System := ⟨1, -3, 1, 0, 1, 0, 1⟩

def fq (n : ℕ) (u v : States n) : ℝ :=
  u.1 * v.1 + ∑ k ∈ Finset.range n, ((k.factorial : ℝ)) ^ 2 *
    ((u.2 : ℝ[X]).coeff k * (v.2 : ℝ[X]).coeff k)

noncomputable def Q (n : ℕ) : LinearMap.BilinForm ℝ (States n) :=
  LinearMap.mk₂ ℝ (fq n)
    (fun u u' v => by
      simp only [fq, Prod.fst_add, Prod.snd_add, Submodule.coe_add, coeff_add, add_mul, mul_add,
        Finset.sum_add_distrib]
      ring)
    (fun c u v => by
      simp only [fq, Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, coeff_smul, smul_eq_mul,
        Finset.mul_sum, mul_add]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun k _ => by ring)
    (fun u v v' => by
      simp only [fq, Prod.fst_add, Prod.snd_add, Submodule.coe_add, coeff_add, add_mul, mul_add,
        Finset.sum_add_distrib]
      ring)
    (fun c u v => by
      simp only [fq, Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, coeff_smul, smul_eq_mul,
        Finset.mul_sum, mul_add]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun k _ => by ring)

theorem coeff_zero_of_le {n : ℕ} (p : degreeLT ℝ n) {j : ℕ} (hj : n ≤ j) :
    (p : ℝ[X]).coeff j = 0 :=
  coeff_eq_zero_of_degree_lt
    (lt_of_lt_of_le (mem_degreeLT.1 p.property) (by exact_mod_cast hj))

theorem N_pos {n : ℕ} (p : degreeLT ℝ n) (hp : p ≠ 0) :
    0 < ∑ k ∈ Finset.range n, ((k.factorial : ℝ) * (p : ℝ[X]).coeff k) ^ 2 := by
  by_contra hcon
  have hz : ∑ k ∈ Finset.range n, ((k.factorial : ℝ) * (p : ℝ[X]).coeff k) ^ 2 = 0 :=
    le_antisymm (not_lt.mp hcon) (Finset.sum_nonneg fun k _ => sq_nonneg _)
  apply hp
  apply Subtype.ext
  ext j
  rw [Submodule.coe_zero, coeff_zero]
  by_cases hj : j < n
  · have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)).mp hz j
      (Finset.mem_range.mpr hj)
    have h2 : (j.factorial : ℝ) * (p : ℝ[X]).coeff j = 0 := by
      simpa using h1
    have h3 : (j.factorial : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.factorial_pos j).ne'
    exact (mul_eq_zero.mp h2).resolve_left h3
  · exact coeff_zero_of_le p (not_lt.mp hj)

theorem shift_le {n : ℕ} (t : ℕ → ℝ) (ht : ∀ k, 0 ≤ t k) (hz : ∀ j, n ≤ j → t j = 0) :
    ∑ k ∈ Finset.range n, t (k + 2) ≤ ∑ k ∈ Finset.range n, t k := by
  have h1 : ∑ k ∈ Finset.range (n + 2), t k = ∑ k ∈ Finset.range n, t (k + 2) + t 0 + t 1 := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    show ∑ k ∈ Finset.range n, t (k + 2) + t 1 + t 0 = _
    ring
  have h2 : ∑ k ∈ Finset.range (n + 2), t k = ∑ k ∈ Finset.range n, t k := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hz n le_rfl, hz (n + 1) (Nat.le_succ n)]
    ring
  have h3 := ht 0
  have h4 := ht 1
  linarith

theorem feasible (n : ℕ) (hn : 0 < n) : Feasible S0 n := by
  refine ⟨Q n, fun u v => ?_, fun v hv => ?_, fun v hv hb => ?_⟩
  · show fq n u v = fq n v u
    simp only [fq]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun k _ => by ring
  · show 0 < fq n v v
    simp only [fq]
    by_cases hp : v.2 = 0
    · have hv1 : v.1 ≠ 0 := fun h => hv (Prod.ext h hp)
      have h1 : 0 < v.1 * v.1 := mul_self_pos.mpr hv1
      have h2 : 0 ≤ ∑ k ∈ Finset.range n, ((k.factorial : ℝ)) ^ 2 *
          ((v.2 : ℝ[X]).coeff k * (v.2 : ℝ[X]).coeff k) :=
        Finset.sum_nonneg fun k _ => by nlinarith [sq_nonneg ((k.factorial : ℝ) * (v.2 : ℝ[X]).coeff k)]
      linarith
    · have h1 := N_pos v.2 hp
      have h2 : ∑ k ∈ Finset.range n, ((k.factorial : ℝ)) ^ 2 *
          ((v.2 : ℝ[X]).coeff k * (v.2 : ℝ[X]).coeff k) =
          ∑ k ∈ Finset.range n, ((k.factorial : ℝ) * (v.2 : ℝ[X]).coeff k) ^ 2 :=
        Finset.sum_congr rfl fun k _ => by ring
      nlinarith [mul_self_nonneg v.1]
  · show fq n (generator S0 n v) v < 0
    obtain ⟨hb0, -⟩ := hb
    have hx : v.1 = (v.2 : ℝ[X]).coeff 0 := by
      have : (v.2 : ℝ[X]).eval 0 = 1 * v.1 := hb0
      rw [one_mul, ← coeff_zero_eq_eval_zero] at this
      exact this.symm
    have hp : v.2 ≠ 0 := by
      intro hp
      apply hv
      refine Prod.ext ?_ hp
      rw [hx, hp]
      simp
    have hN := N_pos v.2 hp
    set t : ℕ → ℝ := fun k => ((k.factorial : ℝ) * (v.2 : ℝ[X]).coeff k) ^ 2 with ht
    have hshift : ∑ k ∈ Finset.range n, t (k + 2) ≤ ∑ k ∈ Finset.range n, t k :=
      shift_le t (fun k => sq_nonneg _) (fun j hj => by
        simp only [ht]
        rw [coeff_zero_of_le v.2 hj]
        ring)
    have h0 : v.1 * v.1 ≤ ∑ k ∈ Finset.range n, t k := by
      have := Finset.single_le_sum (f := t) (fun k _ => sq_nonneg _) (Finset.mem_range.mpr hn)
      simp only [ht] at this ⊢
      rw [hx]
      simpa [pow_two] using this
    have hgen : fq n (generator S0 n v) v = v.1 * v.1 +
        ∑ k ∈ Finset.range n, ((k.factorial : ℝ)) ^ 2 *
          (((v.2 : ℝ[X]).coeff (k + 1 + 1) * ((k : ℝ) + 1 + 1) * ((k : ℝ) + 1) +
            -(3 * (v.2 : ℝ[X]).coeff k)) * (v.2 : ℝ[X]).coeff k) := by
      simp [fq, generator, diff, S0, coeff_derivative]
    rw [hgen]
    have hterm : ∀ k ∈ Finset.range n, ((k.factorial : ℝ)) ^ 2 *
          (((v.2 : ℝ[X]).coeff (k + 1 + 1) * ((k : ℝ) + 1 + 1) * ((k : ℝ) + 1) +
            -(3 * (v.2 : ℝ[X]).coeff k)) * (v.2 : ℝ[X]).coeff k) ≤
        (t k + t (k + 2)) / 2 - 3 * t k := by
      intro k _
      have hf : (((k + 2).factorial : ℕ) : ℝ) = ((k : ℝ) + 2) * ((k : ℝ) + 1) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]
        push_cast
        ring
      have e : (v.2 : ℝ[X]).coeff (k + 1 + 1) = (v.2 : ℝ[X]).coeff (k + 2) := rfl
      rw [e]
      simp only [ht]
      rw [hf]
      nlinarith [sq_nonneg ((k.factorial : ℝ) * (v.2 : ℝ[X]).coeff k -
        ((k : ℝ) + 2) * ((k : ℝ) + 1) * (k.factorial : ℝ) * (v.2 : ℝ[X]).coeff (k + 2))]
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    linarith

theorem growing : GrowingMode S0 := by
  have hd1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.sinh (2 - 2 * t)) (-2 * Real.cosh (2 - 2 * t)) t := by
    intro t
    have h : HasDerivAt (fun t : ℝ => Real.sinh (2 - 2 * t))
        (Real.cosh (2 - 2 * t) * (0 - 2 * 1)) t :=
      ((hasDerivAt_const t (2 : ℝ)).sub ((hasDerivAt_id' t).const_mul 2)).sinh
    have e : -2 * Real.cosh (2 - 2 * t) = Real.cosh (2 - 2 * t) * (0 - 2 * 1) := by ring
    rw [e]
    exact h
  have hd2 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => -2 * Real.cosh (2 - 2 * t)) (4 * Real.sinh (2 - 2 * t)) t := by
    intro t
    have h : HasDerivAt (fun t : ℝ => -2 * Real.cosh (2 - 2 * t))
        (-2 * (Real.sinh (2 - 2 * t) * (0 - 2 * 1))) t :=
      (((hasDerivAt_const t (2 : ℝ)).sub ((hasDerivAt_id' t).const_mul 2)).cosh).const_mul (-2)
    have e : 4 * Real.sinh (2 - 2 * t) = -2 * (Real.sinh (2 - 2 * t) * (0 - 2 * 1)) := by ring
    rw [e]
    exact h
  have hderiv : deriv (fun t : ℝ => Real.sinh (2 - 2 * t)) = fun t => -2 * Real.cosh (2 - 2 * t) :=
    funext fun t => (hd1 t).deriv
  refine ⟨1, Real.sinh 2, fun t => Real.sinh (2 - 2 * t), one_pos, ?_, Or.inl ?_, ?_, ?_, ?_, ?_⟩
  · exact Real.contDiff_sinh.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
  · exact (Real.sinh_pos_iff.mpr (by norm_num)).ne'
  · simp [S0]
  · simp [S0]
  · simp [S0]
  · intro t _
    rw [hderiv, (hd2 t).deriv]
    simp only [S0]
    ring

end OMA.Arxiv230304446

open OMA.Arxiv230304446 OMA.S_arxiv_2303_04446 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2303_04446.main) := by
  intro h
  obtain ⟨n, hn, hnf⟩ := h S0 (by norm_num [S0]) (by norm_num [S0]) (by norm_num [S0])
    (by norm_num [S0]) growing
  exact hnf (feasible n hn)
