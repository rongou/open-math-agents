import OMAStatements.S_mo_381228

open MeasureTheory ProbabilityTheory Real

namespace OMA.Disp

noncomputable def ff (t : ℝ) : ℝ := rexp (t ^ 2 / 2)

lemma hd0 (t : ℝ) : HasDerivAt ff (t * ff t) t := by
  unfold ff
  have := ((hasDerivAt_pow 2 t).div_const 2).exp
  convert this using 1; ring

lemma deriv_ff : deriv ff = fun t => t * ff t := funext fun t => (hd0 t).deriv

lemma dm {p p' : ℝ → ℝ} (h : ∀ t, HasDerivAt p (p' t) t) :
    deriv (fun t => p t * ff t) = fun t => (p' t + p t * t) * ff t := by
  funext t
  have := (h t).mul (hd0 t)
  have e : (fun t => p t * ff t) = p * ff := rfl
  rw [e, this.deriv]; ring

lemma it2 : iteratedDeriv 2 ff = fun t => (1 + t^2) * ff t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_ff]
  rw [dm (p := fun t => t) (p' := fun _ => 1) (fun t => hasDerivAt_id' t)]
  funext t; ring

lemma it4 : iteratedDeriv 4 ff = fun t => (3 + 6 * t^2 + t^4) * ff t := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, it2]
  rw [dm (p := fun t => 1 + t^2) (p' := fun t => 2 * t)
    (fun t => by simpa using ((hasDerivAt_pow 2 t).const_add 1))]
  have : (fun t => (2 * t + (1 + t ^ 2) * t) * ff t) = (fun t => (t * 3 + t^3) * ff t) := by
    funext t; ring
  rw [this, dm (p := fun t => t * 3 + t^3) (p' := fun t => 3 + 3 * t^2)
    (fun t => by
      have := (hasDerivAt_mul_const (x := t) (3:ℝ)).add (hasDerivAt_pow 3 t)
      norm_num at this; exact this)]
  funext t; ring

lemma mgf_eq : mgf id (gaussianReal 0 1) = ff := by
  rw [mgf_id_gaussianReal]; funext t; simp [ff]

lemma mom (n : ℕ) : ∫ x, x ^ n ∂(gaussianReal 0 1) = iteratedDeriv n ff 0 := by
  rw [← mgf_eq, iteratedDeriv_mgf_zero (by simp [integrableExpSet_id_gaussianReal])]
  rfl

lemma mom2 : ∫ x, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  rw [mom, it2]; simp [ff]

lemma mom4 : ∫ x, x ^ 4 ∂(gaussianReal 0 1) = 3 := by
  rw [mom, it4]; simp [ff]


lemma gI (a : ℝ) (ha : 0 ≤ a) :
    ENNReal.ofReal (rexp (-(a+1)^2/2) / √(2*π)) ≤ gaussianReal 0 1 (Set.Icc a (a+1)) := by
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero]
  apply ENNReal.ofReal_le_ofReal
  have h1 : ∫ _ in Set.Icc a (a+1), rexp (-(a+1)^2/2) / √(2*π) = rexp (-(a+1)^2/2) / √(2*π) := by
    simp
  rw [← h1]
  refine setIntegral_mono_on ?_ (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Icc ?_
  · exact continuousOn_const.integrableOn_compact isCompact_Icc
  intro x hx
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [div_eq_inv_mul]
  have : x ^ 2 ≤ (a+1)^2 := by nlinarith [hx.1, hx.2]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)

noncomputable def lam (i : Fin 21) : ℝ := if i = 0 then 1 else -1/20

noncomputable def Q (ω : Fin 21 → ℝ) : ℝ := ∑ i, lam i * ω i ^ 2

noncomputable abbrev γ : Measure ℝ := gaussianReal 0 1
noncomputable abbrev P : Measure (Fin 21 → ℝ) := Measure.pi fun _ : Fin 21 => γ

lemma memLp_sq (p : ℕ) : MemLp (fun y : ℝ => y ^ 2) p γ := by
  have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) ((2 * p : ℕ) : ENNReal) (ENNReal.natCast_ne_top _)).norm_rpow_div 2
  have e : ((2 * p : ℕ) : ENNReal) / 2 = p := by
    rw [Nat.cast_mul]; norm_num
    rw [mul_comm, ENNReal.mul_div_cancel_right] <;> norm_num
  rw [e] at h
  convert h using 2 with y
  simp

lemma memLp_Q (p : ℕ) : MemLp Q p P := by
  unfold Q
  refine memLp_finsetSum _ fun i _ => ?_
  exact ((memLp_sq p).comp_measurePreserving (measurePreserving_eval (μ := fun _ : Fin 21 => γ) i)).const_mul (lam i)

lemma int_Q (k : ℕ) : Integrable (fun ω => |Q ω| ^ (2 * k)) P := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have := (memLp_Q (2 * k)).integrable_norm_pow (by omega)
  simpa using this

lemma int_pow (n : ℕ) : Integrable (fun y : ℝ => y ^ n) γ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) (n : ENNReal) (ENNReal.natCast_ne_top _)).integrable_norm_pow (by omega)
  refine h.mono' (by fun_prop) (ae_of_all _ fun y => ?_)
  simp [norm_pow]

noncomputable def gg (i j l : Fin 21) (y : ℝ) : ℝ := (if l = i then y^2 else 1) * (if l = j then y^2 else 1)

lemma gg_prod (i j : Fin 21) (ω : Fin 21 → ℝ) : ∏ l, gg i j l (ω l) = ω i ^ 2 * ω j ^ 2 := by
  simp only [gg, Finset.prod_mul_distrib, Fintype.prod_ite_eq']

lemma gg_int (i j l : Fin 21) : Integrable (gg i j l) γ := by
  unfold gg
  split_ifs
  · have : (fun y : ℝ => y^2 * y^2) = fun y => y^4 := by funext y; ring
    simpa [this] using int_pow 4
  · simpa using int_pow 2
  · simpa using int_pow 2
  · simp

lemma gg_integral (i j l : Fin 21) : ∫ y, gg i j l y ∂γ = if l = i ∧ l = j then 3 else 1 := by
  unfold gg
  by_cases h1 : l = i <;> by_cases h2 : l = j
  · simp only [if_pos h1, if_pos h2, if_pos (And.intro h1 h2)]
    have : (fun y : ℝ => y^2 * y^2) = fun y => y^4 := by funext y; ring
    rw [this, mom4]
  · simp only [if_pos h1, if_neg h2, if_neg (fun h : l = i ∧ l = j => h2 h.2)]; simpa using mom2
  · simp only [if_neg h1, if_pos h2, if_neg (fun h : l = i ∧ l = j => h1 h.1)]; simpa using mom2
  · simp only [if_neg h1, if_neg h2, if_neg (fun h : l = i ∧ l = j => h1 h.1)]; simp

lemma mixed (i j : Fin 21) : ∫ ω, ω i ^ 2 * ω j ^ 2 ∂P = if i = j then 3 else 1 := by
  have := integral_fintype_prod_eq_prod (μ := fun _ : Fin 21 => γ) (fun l => gg i j l)
  simp only [gg_prod] at this
  rw [this]
  simp only [gg_integral]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h]
    refine Finset.prod_eq_one fun l _ => ?_
    rw [if_neg]; rintro ⟨rfl, rfl⟩; exact h rfl

lemma mixed_int (i j : Fin 21) : Integrable (fun ω : Fin 21 → ℝ => ω i ^ 2 * ω j ^ 2) P := by
  have := Integrable.fintype_prod (μ := fun _ : Fin 21 => γ) (f := fun l => gg i j l) (fun l => gg_int i j l)
  simpa only [gg_prod] using this

lemma second : ∫ ω, |Q ω| ^ 2 ∂P = 21 / 10 := by
  have e : ∀ ω, |Q ω| ^ 2 = ∑ i, ∑ j, lam i * lam j * (ω i ^ 2 * ω j ^ 2) := by
    intro ω
    rw [sq_abs, sq, Q, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (mixed_int i j).const_mul _]
  simp_rw [integral_finsetSum _ fun j _ => (mixed_int _ j).const_mul _, integral_const_mul, mixed]
  simp [Fin.sum_univ_succ, lam]
  norm_num

noncomputable def box (t : ℝ) : Fin 21 → Set ℝ := fun i => if i = 0 then Set.Icc t (t+1) else Set.Icc (-1) 1

lemma Q_ge (t : ℝ) (ht : 0 ≤ t) (ω : Fin 21 → ℝ) (hω : ω ∈ Set.univ.pi (box t)) : t ^ 2 - 1 ≤ Q ω := by
  simp only [Set.mem_univ_pi] at hω
  have h0 := hω 0
  simp only [box, ↓reduceIte] at h0
  have hs : ∀ i : Fin 20, -1/20 ≤ lam i.succ * ω i.succ ^ 2 := by
    intro i
    have hi := hω i.succ
    simp only [box, if_neg (Fin.succ_ne_zero i)] at hi
    simp only [lam, if_neg (Fin.succ_ne_zero i)]
    nlinarith [hi.1, hi.2]
  have hsum : (-1 : ℝ) ≤ ∑ i : Fin 20, lam i.succ * ω i.succ ^ 2 := by
    have := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hs i)
    simp at this
    linarith
  have hl : lam 0 = 1 := by simp [lam]
  rw [Q, Fin.sum_univ_succ, hl]
  nlinarith [h0.1, h0.2]

lemma measP (t : ℝ) (ht : 0 ≤ t) :
    ENNReal.ofReal (rexp (-(t+1)^2/2) / √(2*π) * (rexp (-(0+1)^2/2) / √(2*π)) ^ 20)
      ≤ P (Set.univ.pi (box t)) := by
  rw [Measure.pi_pi, Fin.prod_univ_succ]
  simp only [box, ↓reduceIte, if_neg (Fin.succ_ne_zero _), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
  gcongr
  · exact gI t ht
  · exact (gI 0 le_rfl).trans (measure_mono (Set.Icc_subset_Icc (by norm_num) (by norm_num)))

lemma lower (j : ℕ) :
    (4 * ((j:ℝ)^2)) ^ (2 * j^2) * (rexp (-(2*j+2)^2/2) / √(2*π) * (rexp (-(0+1)^2/2) / √(2*π)) ^ 20)
      ≤ ∫ ω, |Q ω| ^ (2 * j^2) ∂P := by
  set t : ℝ := 2 * j + 1
  have ht : 0 ≤ t := by positivity
  have hS : MeasurableSet (Set.univ.pi (box t)) :=
    MeasurableSet.univ_pi fun i => by unfold box; split_ifs <;> exact measurableSet_Icc
  have hm := measP t ht
  have hfin : P (Set.univ.pi (box t)) ≠ ⊤ := measure_ne_top _ _
  have hreal : rexp (-(t+1)^2/2) / √(2*π) * (rexp (-(0+1)^2/2) / √(2*π)) ^ 20 ≤ P.real (Set.univ.pi (box t)) :=
    (ENNReal.ofReal_le_iff_le_toReal hfin).1 hm
  have e2 : t + 1 = 2 * j + 2 := by simp [t]; ring
  rw [e2] at hreal
  calc _ ≤ (4 * ((j:ℝ)^2)) ^ (2 * j^2) * P.real (Set.univ.pi (box t)) := by gcongr
    _ = ∫ _ in Set.univ.pi (box t), (4 * ((j:ℝ)^2)) ^ (2 * j^2) ∂P := by
        rw [setIntegral_const]; simp [smul_eq_mul, mul_comm]
    _ ≤ ∫ ω in Set.univ.pi (box t), |Q ω| ^ (2 * j^2) ∂P := by
        refine setIntegral_mono_on (integrableOn_const (hs := hfin)) (int_Q _).integrableOn hS ?_
        intro ω hω
        have := Q_ge t ht ω hω
        have h4 : 4 * ((j:ℝ)^2) ≤ |Q ω| := by
          refine le_trans ?_ (le_abs_self _)
          have : t ^ 2 - 1 = 4 * (j:ℝ)^2 + 4 * j := by simp [t]; ring
          nlinarith [this, (Nat.cast_nonneg j : (0:ℝ) ≤ j)]
        gcongr
    _ ≤ ∫ ω, |Q ω| ^ (2 * j^2) ∂P :=
        setIntegral_le_integral (int_Q _) (ae_of_all _ fun ω => by positivity)

lemma r_gt : 1 < 16 * rexp (-2) / (21/10) := by
  have h1 := Real.exp_one_lt_d9
  have h2 : rexp 2 = rexp 1 * rexp 1 := by rw [← Real.exp_add]; norm_num
  have h3 : rexp 2 < 7.39 := by rw [h2]; nlinarith [Real.exp_pos 1]
  have h4 : rexp (-2) = (rexp 2)⁻¹ := Real.exp_neg 2
  rw [h4, lt_div_iff₀ (by norm_num), ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos 2)]
  linarith

lemma final_contra (C K : ℝ) (hK : 0 < K)
    (h : ∀ j : ℕ, 1 ≤ j → (4 * ((j:ℝ)^2)) ^ (2 * j^2) * (rexp (-(2*j+2)^2/2) * K)
      ≤ C * ((j:ℝ)^2)^(2*j^2) * (21/10)^(j^2)) : False := by
  set r : ℝ := 16 * rexp (-2) / (21/10) with hr_def
  have hr : 1 < r := r_gt
  set D : ℝ := C * rexp 2 / K
  have key : ∀ j : ℕ, 1 ≤ j → r ^ (j^2) ≤ D * rexp 4 ^ j := by
    intro j hj
    have H := h j hj
    have hX : 0 < ((j:ℝ)^2)^(2*j^2) := by
      have : (0:ℝ) < j := by exact_mod_cast hj
      positivity
    have e1 : (4 * ((j:ℝ)^2)) ^ (2 * j^2) = 16^(j^2) * ((j:ℝ)^2)^(2*j^2) := by
      rw [mul_pow, pow_mul]; norm_num
    have e2 : rexp (-(2*j+2)^2/2) = rexp (-2) ^ (j^2) * (rexp 4 ^ j)⁻¹ * rexp (-2) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
      congr 1; push_cast; ring
    rw [e1, e2] at H
    have hB : (0:ℝ) < (21/10)^(j^2) := by positivity
    have H2 : 16^(j^2) * (rexp (-2) ^ (j^2) * (rexp 4 ^ j)⁻¹ * rexp (-2) * K) ≤ C * (21/10)^(j^2) := by
      have : (16^(j^2) * (rexp (-2) ^ (j^2) * (rexp 4 ^ j)⁻¹ * rexp (-2) * K)) * ((j:ℝ)^2)^(2*j^2)
          ≤ (C * (21/10)^(j^2)) * ((j:ℝ)^2)^(2*j^2) := by linarith
      exact le_of_mul_le_mul_right this hX
    have hE : rexp (-2) * rexp 2 = 1 := by rw [← Real.exp_add]; simp
    have hE4 : 0 < rexp 4 ^ j := by positivity
    rw [hr_def, div_pow, mul_pow, div_le_iff₀ hB]
    have : 16 ^ j ^ 2 * rexp (-2) ^ j ^ 2 =
        (16^(j^2) * (rexp (-2) ^ (j^2) * (rexp 4 ^ j)⁻¹ * rexp (-2) * K)) * (rexp 2 * rexp 4 ^ j / K) := by
      rw [show (16^(j^2) * (rexp (-2) ^ (j^2) * (rexp 4 ^ j)⁻¹ * rexp (-2) * K)) * (rexp 2 * rexp 4 ^ j / K)
          = 16^(j^2) * rexp (-2) ^ (j^2) * ((rexp 4 ^ j)⁻¹ * rexp 4 ^ j) * (rexp (-2) * rexp 2) * (K / K) by ring]
      rw [inv_mul_cancel₀ hE4.ne', hE, div_self hK.ne']; ring
    rw [this]
    calc _ ≤ (C * (21/10)^(j^2)) * (rexp 2 * rexp 4 ^ j / K) :=
          mul_le_mul_of_nonneg_right H2 (by positivity)
      _ = _ := by simp only [D]; ring
  obtain ⟨j1, hj1⟩ := pow_unbounded_of_one_lt (2 * rexp 4) hr
  obtain ⟨j2, hj2⟩ := pow_unbounded_of_one_lt D (by norm_num : (1:ℝ) < 2)
  set j := max (max j1 j2) 1
  have hj : 1 ≤ j := le_max_right _ _
  have a1 : r ^ j1 ≤ r ^ j := pow_le_pow_right₀ hr.le (le_trans (le_max_left _ _) (le_max_left _ _))
  have a2 : (2:ℝ) ^ j2 ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) (le_trans (le_max_right _ _) (le_max_left _ _))
  have k1 := key j hj
  have : r ^ (j^2) = (r ^ j) ^ j := by rw [sq, pow_mul]
  rw [this] at k1
  have b1 : (2 * rexp 4) ^ j ≤ (r ^ j) ^ j := pow_le_pow_left₀ (by positivity) (by linarith) j
  rw [mul_pow] at b1
  have hE4 : 0 < rexp 4 ^ j := by positivity
  have : D * rexp 4 ^ j < 2 ^ j * rexp 4 ^ j := mul_lt_mul_of_pos_right (by linarith) hE4
  linarith

end OMA.Disp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_381228.main) := by
  rintro ⟨C, hC⟩
  let a : Fin 21 → Fin 21 → ℝ := fun i j => if i = j then OMA.Disp.lam i else 0
  have hsum : ∀ ω : Fin 21 → ℝ, ∑ i, ∑ j, a i j * ω i * ω j = OMA.Disp.Q ω := by
    intro ω
    unfold OMA.Disp.Q
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [a, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  set K : ℝ := (√(2*π))⁻¹ * (rexp (-(0+1)^2/2) / √(2*π)) ^ 20
  have hK : 0 < K := by positivity
  refine OMA.Disp.final_contra C K hK fun j _ => ?_
  have H := hC 21 (j^2) a
  simp only [hsum] at H
  rw [OMA.Disp.second] at H
  have L := OMA.Disp.lower j
  push_cast at H
  calc _ = (4 * ((j:ℝ)^2)) ^ (2 * j^2) * (rexp (-(2*j+2)^2/2) / √(2*π) * (rexp (-(0+1)^2/2) / √(2*π)) ^ 20) := by
        simp only [K]; ring
    _ ≤ _ := L
    _ ≤ _ := H
