import OMAStatements.S_mo_423090

-- Problem: A system of linear equations with way too many unknowns — constructing a bivariate distribution from marginals and "the diagonal"
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_423090.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace MO423090

open OMA.S_mo_423090 OMA.S_mo_423090.PermEntries OMA.S_mo_423090.PermTensor
  OMA.S_mo_423090.PermJoint OMA.S_mo_423090.PermSupport OMA.S_mo_423090.PermModel

/-! ### Generic minimum-norm lemma -/

theorem minnorm {Ω : Type*} [Fintype Ω] (w p : Ω → ℝ) (h : ∑ u, w u * (p u - w u) = 0) :
    (∑ u, w u ^ 2) ≤ ∑ u, p u ^ 2 ∧ ((∑ u, w u ^ 2) = ∑ u, p u ^ 2 ↔ p = w) := by
  have key : ∑ u, p u ^ 2 = ∑ u, w u ^ 2 + ∑ u, (p u - w u) ^ 2 := by
    have e : ∀ u, p u ^ 2 = w u ^ 2 + 2 * (w u * (p u - w u)) + (p u - w u) ^ 2 := by
      intro u; ring
    rw [Finset.sum_congr rfl (fun u _ => e u), Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, h]
    ring
  have hnn : 0 ≤ ∑ u, (p u - w u) ^ 2 := Finset.sum_nonneg (fun u _ => sq_nonneg _)
  refine ⟨by linarith, ⟨fun he => ?_, fun he => by rw [he]⟩⟩
  have hz : ∑ u, (p u - w u) ^ 2 = 0 := by linarith
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => sq_nonneg (p u - w u))).1 hz
  funext u
  have h2 := h3 u (Finset.mem_univ u)
  have h4 : p u - w u = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 h2
  linarith

theorem ortho2 {n : ℕ} (α β : Fin n → ℝ) (γ c : ℝ) (E : Fin n → Fin n → ℝ)
    (hrow : ∀ l, ∑ b, E l b = 0) (hcol : ∀ b, ∑ l, E l b = 0) (hdiag : ∑ l, E l l = 0) :
    ∑ l, ∑ b, (α l + β b + γ * ((if l = b then 1 else 0) - c)) * E l b = 0 := by
  have h1 : ∑ l, ∑ b, α l * E l b = 0 :=
    Finset.sum_eq_zero (fun l _ => by rw [← Finset.mul_sum, hrow l, mul_zero])
  have h2 : ∑ l, ∑ b, β b * E l b = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero (fun b _ => by rw [← Finset.mul_sum, hcol b, mul_zero])
  have h3 : ∑ l, ∑ b, (if l = b then (1:ℝ) else 0) * E l b = 0 := by
    have e3 : ∀ l, ∑ b, (if l = b then (1:ℝ) else 0) * E l b = E l l := by intro l; simp
    rw [Finset.sum_congr rfl (fun l _ => e3 l), hdiag]
  have h4 : ∑ l, ∑ b, E l b = 0 := Finset.sum_eq_zero (fun l _ => hrow l)
  have e : ∀ l b, (α l + β b + γ * ((if l = b then (1:ℝ) else 0) - c)) * E l b
      = α l * E l b + β b * E l b + γ * ((if l = b then (1:ℝ) else 0) * E l b)
        - γ * c * E l b := by
    intro l b; ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2]
  simp only [← Finset.mul_sum, h3, h4]
  simp

theorem energy_min {n : ℕ} (Q U : Tensor n)
    (h : ∀ i j, ∑ l, ∑ b, Q i l j b * (U i l j b - Q i l j b) = 0) :
    energy Q ≤ energy U ∧ (energy U = energy Q ↔ U = Q) := by
  have key := minnorm (fun x : Fin n × Fin n × Fin n × Fin n => Q x.1 x.2.2.1 x.2.1 x.2.2.2)
    (fun x => U x.1 x.2.2.1 x.2.1 x.2.2.2) (by
      simp only [Fintype.sum_prod_type]
      exact Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => h i j)))
  simp only [Fintype.sum_prod_type] at key
  refine ⟨key.1, ⟨fun he => ?_, fun he => by rw [he]⟩⟩
  have h5 := key.2.1 he.symm
  funext i l j b
  exact congrFun h5 (i, j, l, b)

/-! ### Sums over permutations -/

noncomputable def NN (n : ℕ) : ℝ := (Fintype.card (Perm n) : ℝ)

theorem NN_pos (n : ℕ) : 0 < NN n := by
  unfold NN; exact_mod_cast Fintype.card_pos

variable {n : ℕ}

theorem sum_one : ∑ _σ : Perm n, (1:ℝ) = NN n := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]; rfl

theorem card_pp : (Fintype.card (Perm n × Perm n) : ℝ) = NN n * NN n := by
  rw [Fintype.card_prod, Nat.cast_mul]; rfl

theorem cnt_const (i l l' : Fin n) :
    (∑ σ : Perm n, if σ i = l then (1:ℝ) else 0)
      = ∑ σ : Perm n, if σ i = l' then (1:ℝ) else 0 := by
  refine Fintype.sum_equiv (Equiv.mulLeft (Equiv.swap l l')) _ _ (fun σ => ?_)
  have e : (Equiv.swap l l' (σ i) = l') ↔ σ i = l := by
    constructor
    · intro h
      have h2 := congrArg (Equiv.swap l l') h
      rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at h2
      exact h2
    · intro h; rw [h, Equiv.swap_apply_left]
  show _ = if Equiv.swap l l' (σ i) = l' then (1:ℝ) else 0
  simp only [e]

theorem cnt (hn : 1 ≤ n) (i l : Fin n) :
    (∑ σ : Perm n, if σ i = l then (1:ℝ) else 0) = NN n / n := by
  have h1 : ∑ l' : Fin n, (∑ σ : Perm n, if σ i = l' then (1:ℝ) else 0) = NN n := by
    rw [Finset.sum_comm, ← sum_one]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  have h2 : ∑ l' : Fin n, (∑ σ : Perm n, if σ i = l' then (1:ℝ) else 0)
      = n * (∑ σ : Perm n, if σ i = l then (1:ℝ) else 0) := by
    rw [Finset.sum_congr rfl (fun l' _ => cnt_const i l' l), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [eq_div_iff (ne_of_gt hn')]
  linarith

theorem cnt2_const {i j : Fin n} (l m m' : Fin n) (hm : m ≠ l) (hm' : m' ≠ l) :
    (∑ σ : Perm n, if σ i = l ∧ σ j = m then (1:ℝ) else 0)
      = ∑ σ : Perm n, if σ i = l ∧ σ j = m' then (1:ℝ) else 0 := by
  refine Fintype.sum_equiv (Equiv.mulLeft (Equiv.swap m m')) _ _ (fun σ => ?_)
  have e : (Equiv.swap m m' (σ i) = l ∧ Equiv.swap m m' (σ j) = m') ↔ (σ i = l ∧ σ j = m) := by
    constructor
    · rintro ⟨h1, h2⟩
      have a := congrArg (Equiv.swap m m') h1
      have b := congrArg (Equiv.swap m m') h2
      rw [Equiv.swap_apply_self] at a b
      rw [Equiv.swap_apply_of_ne_of_ne hm.symm hm'.symm] at a
      rw [Equiv.swap_apply_right] at b
      exact ⟨a, b⟩
    · rintro ⟨h1, h2⟩
      rw [h1, h2, Equiv.swap_apply_of_ne_of_ne hm.symm hm'.symm, Equiv.swap_apply_left]
      exact ⟨rfl, rfl⟩
  show _ = if Equiv.swap m m' (σ i) = l ∧ Equiv.swap m m' (σ j) = m' then (1:ℝ) else 0
  simp only [e]

theorem cnt2_zero {i j : Fin n} (hij : i ≠ j) (l : Fin n) :
    (∑ σ : Perm n, if σ i = l ∧ σ j = l then (1:ℝ) else 0) = 0 := by
  apply Finset.sum_eq_zero; intro σ _
  rw [if_neg]; rintro ⟨h1, h2⟩; exact hij (σ.injective (h1.trans h2.symm))

theorem cnt2 (hn : 2 ≤ n) {i j : Fin n} (hij : i ≠ j) (l m : Fin n) (hm : m ≠ l) :
    (∑ σ : Perm n, if σ i = l ∧ σ j = m then (1:ℝ) else 0) = NN n / (n * (n - 1)) := by
  obtain ⟨g, hg⟩ : ∃ g : Fin n → ℝ, ∀ m', g m' = ∑ σ : Perm n, if σ i = l ∧ σ j = m' then (1:ℝ) else 0 :=
    ⟨_, fun _ => rfl⟩
  rw [← hg m]
  have hl : g l = 0 := by rw [hg l]; exact cnt2_zero hij l
  have hsum : ∑ m', g m' = NN n / n := by
    rw [← cnt (by omega) i l]; simp only [hg]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    by_cases h : σ i = l <;> simp [h]
  have hc : ∀ m', g m' = g m - (if m' = l then g m else 0) := by
    intro m'; split_ifs with h
    · rw [h, hl, sub_self]
    · rw [hg m', hg m, sub_zero]; exact cnt2_const l m' m h hm
  have h3 : ∑ m', g m' = (n - 1) * g m := by
    rw [Finset.sum_congr rfl (fun m' _ => hc m'), Finset.sum_sub_distrib, Finset.sum_ite_eq',
      if_pos (Finset.mem_univ _), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have e : ((n:ℝ) - 1) * g m = NN n / n := h3.symm.trans hsum
  rw [← div_div, eq_div_iff (ne_of_gt (by linarith)), ← e]; ring

theorem sumA (hn : 1 ≤ n) (f : Fin n → ℝ) (i : Fin n) :
    ∑ σ : Perm n, f (σ i) = NN n / n * ∑ l, f l := by
  have e : ∀ σ : Perm n, f (σ i) = ∑ l, f l * (if σ i = l then (1:ℝ) else 0) := by
    intro σ; simp
  rw [Finset.sum_congr rfl (fun σ _ => e σ), Finset.sum_comm]
  simp only [← Finset.mul_sum, cnt hn i]
  rw [← Finset.sum_mul]; ring

theorem sumAI (hn : 1 ≤ n) (f : Fin n → ℝ) (i l : Fin n) :
    ∑ σ : Perm n, (if σ i = l then f (σ i) else 0) = NN n / n * f l := by
  have e : ∀ σ : Perm n, (if σ i = l then f (σ i) else 0)
      = f l * (if σ i = l then (1:ℝ) else 0) := by
    intro σ; split_ifs with h
    · rw [h, mul_one]
    · rw [mul_zero]
  rw [Finset.sum_congr rfl (fun σ _ => e σ), ← Finset.mul_sum, cnt hn i l]; ring

theorem sumB (hn : 2 ≤ n) (f : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) (l : Fin n) :
    ∑ σ : Perm n, (if σ i = l then f (σ j) else 0)
      = NN n / (n * (n - 1)) * (∑ m, f m - f l) := by
  have e : ∀ σ : Perm n, (if σ i = l then f (σ j) else 0)
      = ∑ m, f m * (if σ i = l ∧ σ j = m then (1:ℝ) else 0) := by
    intro σ; by_cases h : σ i = l <;> simp [h]
  rw [Finset.sum_congr rfl (fun σ _ => e σ), Finset.sum_comm]
  simp only [← Finset.mul_sum]
  have h2 : ∀ m, f m * (∑ σ : Perm n, if σ i = l ∧ σ j = m then (1:ℝ) else 0)
      = NN n / (n * (n - 1)) * (f m - if m = l then f m else 0) := by
    intro m; by_cases hm : m = l
    · subst hm; rw [cnt2_zero hij m, if_pos rfl, sub_self, mul_zero, mul_zero]
    · rw [cnt2 hn hij l m hm, if_neg hm, sub_zero]; ring
  rw [Finset.sum_congr rfl (fun m _ => h2 m), ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]

theorem sumS0 (hn : 1 ≤ n) (H : Fin n → Fin n → ℝ) (hr : ∀ i, ∑ l, H i l = 0) :
    ∑ σ : Perm n, score H σ = 0 := by
  unfold score
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero (fun j _ => by rw [sumA hn (H j) j, hr j, mul_zero])

theorem sumM (hn : 2 ≤ n) (H : Fin n → Fin n → ℝ) (hr : ∀ i, ∑ l, H i l = 0)
    (hc : ∀ l, ∑ i, H i l = 0) (i l : Fin n) :
    ∑ σ : Perm n, (if σ i = l then score H σ else 0) = NN n * H i l / (n - 1) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hn1 : (n:ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
  unfold score
  have e : ∀ σ : Perm n, (if σ i = l then ∑ j, H j (σ j) else 0)
      = ∑ j, (if σ i = l then H j (σ j) else 0) := by
    intro σ; split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun σ _ => e σ), Finset.sum_comm]
  have h2 : ∀ j, ∑ σ : Perm n, (if σ i = l then H j (σ j) else 0)
      = NN n / (n * (n-1)) * ((if j = i then n * H i l else 0) - H j l) := by
    intro j; by_cases hj : j = i
    · subst hj
      rw [sumAI (by omega) (H j) j l, if_pos rfl]
      field_simp
    · rw [sumB hn (H j) (Ne.symm hj) l, hr j, if_neg hj]
  rw [Finset.sum_congr rfl (fun j _ => h2 j), ← Finset.mul_sum, Finset.sum_sub_distrib, hc l,
    Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  field_simp
  ring

theorem sumM' (hn : 2 ≤ n) (H : Fin n → Fin n → ℝ) (hr : ∀ i, ∑ l, H i l = 0)
    (hc : ∀ l, ∑ i, H i l = 0) (i l : Fin n) :
    ∑ σ : Perm n, (if σ i = l then (1:ℝ) else 0) * score H σ = NN n * H i l / (n - 1) := by
  rw [← sumM hn H hr hc i l]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  split_ifs <;> simp

theorem sumK (hn : 2 ≤ n) (f : Fin n → ℝ) (hf : ∑ m, f m = 0) (j b l : Fin n) :
    ∑ τ : Perm n, (if τ j = b then f (τ⁻¹ l) else 0)
      = NN n / n * (if l = b then f j else - f j / (n-1)) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hn1 : (n:ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
  have e : ∑ τ : Perm n, (if τ j = b then f (τ⁻¹ l) else 0)
      = ∑ τ : Perm n, (if τ b = j then f (τ l) else 0) := by
    refine Fintype.sum_equiv (Equiv.inv (Perm n)) _ _ (fun τ => ?_)
    have e2 : (τ j = b) ↔ (τ⁻¹ b = j) := by
      rw [Equiv.Perm.inv_eq_iff_eq]; exact eq_comm
    show _ = if τ⁻¹ b = j then f (τ⁻¹ l) else 0
    simp only [e2]
  rw [e]
  split_ifs with h
  · subst h
    exact sumAI (by omega) f l j
  · rw [sumB hn f (Ne.symm h) j, hf]
    field_simp
    ring

/-! ### The three channels -/

theorem ch01 (F G : Perm n → ℝ) :
    ∑ u : Perm n × Perm n, F u.1 * G u.2 = (∑ σ, F σ) * ∑ σ, G σ := by
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

theorem ch02 (F G : Perm n → ℝ) :
    ∑ u : Perm n × Perm n, F u.1 * G (u.2⁻¹ * u.1) = (∑ σ, F σ) * ∑ σ, G σ := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  show ∑ y : Perm n, F σ * G (y⁻¹ * σ) = _
  rw [← Finset.mul_sum]
  congr 1
  exact Fintype.sum_equiv ((Equiv.inv (Perm n)).trans (Equiv.mulRight σ)) _ _ (fun τ => rfl)

theorem ch12 (F G : Perm n → ℝ) :
    ∑ u : Perm n × Perm n, F u.2 * G (u.2⁻¹ * u.1) = (∑ σ, F σ) * ∑ σ, G σ := by
  rw [Fintype.sum_prod_type_right, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  show ∑ x : Perm n, F τ * G (τ⁻¹ * x) = _
  rw [← Finset.mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft τ⁻¹) _ _ (fun σ => rfl)

theorem sw {α : Type*} [Fintype α] (f g : α → ℝ) (a b : ℝ) (h : ∑ u, f u * g u = a * b) :
    ∑ u, g u * f u = b * a := by
  rw [mul_comm b a, ← h]; exact Finset.sum_congr rfl (fun u _ => mul_comm _ _)

theorem chan_pair (c c' : Fin 3) (h : c ≠ c') (F G : Perm n → ℝ) :
    ∑ u : Perm n × Perm n, F (channel c u) * G (channel c' u) = (∑ σ, F σ) * ∑ σ, G σ := by
  fin_cases c <;> fin_cases c'
  · exact absurd rfl h
  · exact ch01 F G
  · exact ch02 F G
  · exact sw _ _ _ _ (ch01 G F)
  · exact absurd rfl h
  · exact ch12 F G
  · exact sw _ _ _ _ (ch02 G F)
  · exact sw _ _ _ _ (ch12 G F)
  · exact absurd rfl h

theorem chan_single (c : Fin 3) (F : Perm n → ℝ) :
    ∑ u : Perm n × Perm n, F (channel c u) = NN n * ∑ σ, F σ := by
  have hex : ∀ c : Fin 3, ∃ c' : Fin 3, c ≠ c' := by decide
  obtain ⟨c', h⟩ := hex c
  have h2 := chan_pair c c' h F (fun _ => 1)
  simp only [mul_one] at h2
  rw [h2, sum_one, mul_comm]

noncomputable def dens (H : Fin 3 → Fin n → Fin n → ℝ) (u : Perm n × Perm n) : ℝ :=
  1 + ((n:ℝ) - 1) * ∑ c, score (H c) (channel c u)

theorem dens_expand (H : Fin 3 → Fin n → Fin n → ℝ) (W : Perm n × Perm n → ℝ) :
    ∑ u, W u * dens H u
      = ∑ u, W u + ((n:ℝ)-1) * ∑ c, ∑ u, W u * score (H c) (channel c u) := by
  unfold dens
  have e : ∀ u, W u * (1 + ((n:ℝ) - 1) * ∑ c, score (H c) (channel c u))
      = W u + ((n:ℝ) - 1) * ∑ c, W u * score (H c) (channel c u) := by
    intro u; rw [← Finset.mul_sum]; ring
  rw [Finset.sum_congr rfl (fun u _ => e u), Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_comm]

theorem score_expand (H : Fin n → Fin n → ℝ) (σ : Perm n) :
    score H σ = ∑ j, ∑ l, H j l * (if σ j = l then (1:ℝ) else 0) := by
  unfold score; refine Finset.sum_congr rfl (fun j _ => ?_); simp

theorem dens_orth (H : Fin 3 → Fin n → Fin n → ℝ) (d : Perm n × Perm n → ℝ)
    (h0 : ∑ u, d u = 0)
    (h1 : ∀ c i l, ∑ u, d u * (if channel c u i = l then (1:ℝ) else 0) = 0) :
    ∑ u, d u * dens H u = 0 := by
  rw [dens_expand, h0]
  have h2 : ∀ c, ∑ u, d u * score (H c) (channel c u) = 0 := by
    intro c
    simp only [score_expand, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun l _ => ?_)
    have h3 := h1 c j l
    calc ∑ u, d u * (H c j l * (if channel c u j = l then (1:ℝ) else 0))
        = H c j l * ∑ u, d u * (if channel c u j = l then (1:ℝ) else 0) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun u _ => by ring)
      _ = 0 := by rw [h3, mul_zero]
  rw [Finset.sum_congr rfl (fun c _ => h2 c), Finset.sum_const_zero, mul_zero, add_zero]

theorem dens_total (hn : 2 ≤ n) (H : Fin 3 → Fin n → Fin n → ℝ)
    (hr : ∀ c i, ∑ l, H c i l = 0) :
    ∑ u, dens H u = NN n * NN n := by
  have h := dens_expand H (fun _ => 1)
  simp only [one_mul] at h
  have h1 : ∑ _u : Perm n × Perm n, (1:ℝ) = NN n * NN n := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, card_pp]
  have h2 : ∀ c, ∑ u : Perm n × Perm n, score (H c) (channel c u) = 0 := by
    intro c; rw [chan_single c (score (H c)), sumS0 (by omega) (H c) (hr c), mul_zero]
  rw [h, h1, Finset.sum_congr rfl (fun c _ => h2 c), Finset.sum_const_zero, mul_zero, add_zero]

theorem dens_marg (hn : 2 ≤ n) (H : Fin 3 → Fin n → Fin n → ℝ)
    (hr : ∀ c i, ∑ l, H c i l = 0) (hc : ∀ c l, ∑ i, H c i l = 0) (c : Fin 3) (i l : Fin n) :
    ∑ u : Perm n × Perm n, (if channel c u i = l then (1:ℝ) else 0) * dens H u
      = NN n * NN n * (1/(n:ℝ) + H c i l) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hn1 : (n:ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
  rw [dens_expand]
  have h1 : ∑ u : Perm n × Perm n, (if channel c u i = l then (1:ℝ) else 0)
      = NN n * (NN n / n) := by
    rw [chan_single c (fun σ => if σ i = l then (1:ℝ) else 0), cnt (by omega) i l]
  have h2 : ∀ c', ∑ u : Perm n × Perm n,
      (if channel c u i = l then (1:ℝ) else 0) * score (H c') (channel c' u)
      = if c' = c then NN n * (NN n * H c i l / (n - 1)) else 0 := by
    intro c'; split_ifs with h
    · subst h
      rw [chan_single c' (fun σ => (if σ i = l then (1:ℝ) else 0) * score (H c') σ),
        sumM' hn (H c') (hr c') (hc c') i l]
    · rw [chan_pair c c' (Ne.symm h) (fun σ => if σ i = l then (1:ℝ) else 0) (score (H c')),
        sumS0 (by omega) (H c') (hr c'), mul_zero]
  rw [h1, Finset.sum_congr rfl (fun c' _ => h2 c'), Finset.sum_ite_eq',
    if_pos (Finset.mem_univ _)]
  field_simp

theorem dens_joint (hn : 2 ≤ n) (H : Fin 3 → Fin n → Fin n → ℝ)
    (hr : ∀ c i, ∑ l, H c i l = 0) (hc : ∀ c l, ∑ i, H c i l = 0) (i l j b : Fin n) :
    ∑ u : Perm n × Perm n,
      ((if u.1 i = l then (1:ℝ) else 0) * (if u.2 j = b then (1:ℝ) else 0)) * dens H u
      = NN n * NN n * (((n:ℝ)⁻¹)^2 + H 0 i l * (n:ℝ)⁻¹ + H 1 j b * (n:ℝ)⁻¹
          + H 2 i j / ((n:ℝ)-1) * ((if l = b then 1 else 0) - (n:ℝ)⁻¹)) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hn1 : (n:ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
  rw [dens_expand, Fin.sum_univ_three]
  have h0 : ∑ u : Perm n × Perm n,
      (if u.1 i = l then (1:ℝ) else 0) * (if u.2 j = b then (1:ℝ) else 0)
      = (NN n / n) * (NN n / n) := by
    rw [ch01 (fun σ => if σ i = l then (1:ℝ) else 0) (fun σ => if σ j = b then (1:ℝ) else 0),
      cnt (by omega) i l, cnt (by omega) j b]
  have h1 : ∑ u : Perm n × Perm n,
      (if u.1 i = l then (1:ℝ) else 0) * (if u.2 j = b then (1:ℝ) else 0)
        * score (H 0) (channel 0 u)
      = (NN n * H 0 i l / (n-1)) * (NN n / n) := by
    have e : ∀ u : Perm n × Perm n,
        (if u.1 i = l then (1:ℝ) else 0) * (if u.2 j = b then (1:ℝ) else 0)
          * score (H 0) (channel 0 u)
        = ((if u.1 i = l then (1:ℝ) else 0) * score (H 0) u.1)
          * (if u.2 j = b then (1:ℝ) else 0) := by
      intro u
      show _ * _ * score (H 0) u.1 = _
      ring
    rw [Finset.sum_congr rfl (fun u _ => e u),
      ch01 (fun σ => (if σ i = l then (1:ℝ) else 0) * score (H 0) σ)
        (fun σ => if σ j = b then (1:ℝ) else 0),
      sumM' hn (H 0) (hr 0) (hc 0) i l, cnt (by omega) j b]
  have h2 : ∑ u : Perm n × Perm n,
      (if u.1 i = l then (1:ℝ) else 0) * (if u.2 j = b then (1:ℝ) else 0)
        * score (H 1) (channel 1 u)
      = (NN n / n) * (NN n * H 1 j b / (n-1)) := by
    have e : ∀ u : Perm n × Perm n,
        (if u.1 i = l then (1:ℝ) else 0) * (if u.2 j = b then (1:ℝ) else 0)
          * score (H 1) (channel 1 u)
        = (if u.1 i = l then (1:ℝ) else 0)
          * ((if u.2 j = b then (1:ℝ) else 0) * score (H 1) u.2) := by
      intro u
      show _ * _ * score (H 1) u.2 = _
      ring
    rw [Finset.sum_congr rfl (fun u _ => e u),
      ch01 (fun σ => if σ i = l then (1:ℝ) else 0)
        (fun σ => (if σ j = b then (1:ℝ) else 0) * score (H 1) σ),
      sumM' hn (H 1) (hr 1) (hc 1) j b, cnt (by omega) i l]
  have h3 : ∑ u : Perm n × Perm n,
      (if u.1 i = l then (1:ℝ) else 0) * (if u.2 j = b then (1:ℝ) else 0)
        * score (H 2) (channel 2 u)
      = NN n / (n-1) * (NN n / n * (if l = b then H 2 i j else - H 2 i j / (n-1))) := by
    rw [Fintype.sum_prod_type_right]
    have inner : ∀ τ : Perm n, ∑ σ : Perm n,
        (if σ i = l then (1:ℝ) else 0) * (if τ j = b then (1:ℝ) else 0)
          * score (H 2) (channel 2 (σ, τ))
        = NN n / (n-1) * (if τ j = b then H 2 i (τ⁻¹ l) else 0) := by
      intro τ
      have e : ∑ σ : Perm n, (if σ i = l then (1:ℝ) else 0) * (if τ j = b then (1:ℝ) else 0)
            * score (H 2) (τ⁻¹ * σ)
          = ∑ σ : Perm n, (if (τ * σ) i = l then (1:ℝ) else 0)
            * (if τ j = b then (1:ℝ) else 0) * score (H 2) σ := by
        symm
        refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun σ => ?_)
        show _ = (if (τ * σ) i = l then (1:ℝ) else 0) * (if τ j = b then (1:ℝ) else 0)
            * score (H 2) (τ⁻¹ * (τ * σ))
        rw [inv_mul_cancel_left]
      show ∑ σ : Perm n, (if σ i = l then (1:ℝ) else 0) * (if τ j = b then (1:ℝ) else 0)
            * score (H 2) (τ⁻¹ * σ) = _
      rw [e]
      have e2 : ∀ σ : Perm n, (if (τ * σ) i = l then (1:ℝ) else 0)
            * (if τ j = b then (1:ℝ) else 0) * score (H 2) σ
          = (if τ j = b then (1:ℝ) else 0)
            * ((if σ i = τ⁻¹ l then (1:ℝ) else 0) * score (H 2) σ) := by
        intro σ
        have e3 : ((τ * σ) i = l) ↔ (σ i = τ⁻¹ l) := by
          rw [Equiv.Perm.mul_apply, Equiv.Perm.eq_inv_iff_eq]
        simp only [e3]; ring
      rw [Finset.sum_congr rfl (fun σ _ => e2 σ), ← Finset.mul_sum,
        sumM' hn (H 2) (hr 2) (hc 2) i (τ⁻¹ l)]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun τ _ => inner τ), ← Finset.mul_sum,
      sumK hn (H 2 i) (hr 2 i) j b l]
  rw [h0, h1, h2, h3]
  by_cases hlb : l = b
  · rw [if_pos hlb, if_pos hlb]
    field_simp
    ring
  · rw [if_neg hlb, if_neg hlb]
    field_simp
    ring

/-! ### The canonical tensor -/

theorem csum (hn0 : (n:ℝ) ≠ 0) (f : Fin n → ℝ) (h : ∑ l, f l = 1) :
    ∑ l, (f l - (n:ℝ)⁻¹) = 0 := by
  rw [Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_inv_cancel₀ hn0, sub_self]

theorem csum' (hn0 : (n:ℝ) ≠ 0) (f : Fin n → ℝ) (h : ∑ l, f l = 1) :
    ∑ l, (f l - 1 / (n:ℝ)) = 0 := by
  rw [Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one_div_cancel hn0, sub_self]

theorem canon_margins (hn : 2 ≤ n) {A B C : Square n} (hA : Balanced A) (hB : Balanced B)
    (hC : Balanced C) : HasMargins A B C (canonical A B C) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hn1 : (n:ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
  have hk : ∀ b : Fin n, ∑ l, kernel l b = 0 := by
    intro b; unfold kernel
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hn0, sub_self]
  have hk' : ∀ l : Fin n, ∑ b, kernel l b = 0 := by
    intro l; unfold kernel
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ _), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hn0, sub_self]
  have hkd : ∑ l : Fin n, kernel l l = (n:ℝ) - 1 := by
    have e : ∀ l : Fin n, kernel l l = 1 - (n:ℝ)⁻¹ := by
      intro l; unfold kernel; rw [if_pos rfl]
    rw [Finset.sum_congr rfl (fun l _ => e l), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_sub, mul_one, mul_inv_cancel₀ hn0]
  have hcA : ∀ i, ∑ l, PermTensor.center A i l = 0 := fun i => csum hn0 _ (hA.row i)
  have hcA' : ∀ l, ∑ i, PermTensor.center A i l = 0 := fun l => csum hn0 _ (hA.col l)
  have hcB : ∀ i, ∑ l, PermTensor.center B i l = 0 := fun i => csum hn0 _ (hB.row i)
  have hcB' : ∀ l, ∑ i, PermTensor.center B i l = 0 := fun l => csum hn0 _ (hB.col l)
  have hcC : ∀ i, ∑ l, PermTensor.center C i l = 0 := fun i => csum hn0 _ (hC.row i)
  have hcC' : ∀ l, ∑ i, PermTensor.center C i l = 0 := fun l => csum hn0 _ (hC.col l)
  constructor
  · intro l j b
    have e : ∀ i, canonical A B C i l j b = PermTensor.center A i l * (n:ℝ)⁻¹
        + PermTensor.center C i j * (kernel l b / ((n:ℝ)-1))
        + (((n:ℝ)⁻¹)^2 + PermTensor.center B j b * (n:ℝ)⁻¹) := by
      intro i; unfold canonical; ring
    rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, hcA' l, hcC' j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    unfold PermTensor.center
    field_simp
    ring
  · intro i j b
    have e : ∀ l, canonical A B C i l j b = kernel l b * (PermTensor.center C i j / ((n:ℝ)-1))
        + PermTensor.center A i l * (n:ℝ)⁻¹
        + (((n:ℝ)⁻¹)^2 + PermTensor.center B j b * (n:ℝ)⁻¹) := by
      intro l; unfold canonical; ring
    rw [Finset.sum_congr rfl (fun l _ => e l), Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, hk b, hcA i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    unfold PermTensor.center
    field_simp
    ring
  · intro i l b
    have e : ∀ j, canonical A B C i l j b = PermTensor.center B j b * (n:ℝ)⁻¹
        + PermTensor.center C i j * (kernel l b / ((n:ℝ)-1))
        + (((n:ℝ)⁻¹)^2 + PermTensor.center A i l * (n:ℝ)⁻¹) := by
      intro j; unfold canonical; ring
    rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, hcB' b, hcC i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    unfold PermTensor.center
    field_simp
    ring
  · intro i l j
    have e : ∀ b, canonical A B C i l j b = PermTensor.center B j b * (n:ℝ)⁻¹
        + kernel l b * (PermTensor.center C i j / ((n:ℝ)-1))
        + (((n:ℝ)⁻¹)^2 + PermTensor.center A i l * (n:ℝ)⁻¹) := by
      intro b; unfold canonical; ring
    rw [Finset.sum_congr rfl (fun b _ => e b), Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, hcB j, hk' l, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    unfold PermTensor.center
    field_simp
    ring
  · intro i j
    have e : ∀ l, canonical A B C i l j l = PermTensor.center A i l * (n:ℝ)⁻¹
        + PermTensor.center B j l * (n:ℝ)⁻¹
        + kernel l l * (PermTensor.center C i j / ((n:ℝ)-1))
        + ((n:ℝ)⁻¹)^2 := by
      intro l; unfold canonical; ring
    rw [Finset.sum_congr rfl (fun l _ => e l), Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, hcA i, hcB j,
      hkd, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold PermTensor.center
    field_simp
    ring

/-! ### The thin example -/

theorem thin_bal (hn : 2 ≤ n) (ε : ℝ) : Balanced (thin n ε) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hn1 : (n:ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
  constructor
  · intro i
    unfold thin
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ _), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  · intro l
    unfold thin
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring

theorem thin_dens (ε : ℝ) :
    PermJoint.density (fun _ => thin n ε) ((1,1) : Perm n × Perm n)
      = 1-((n:ℝ)-1)*3*n*ε := by
  have hs : ∀ c : Fin 3, score (PermJoint.center (fun _ => thin n ε) c)
      (channel c ((1,1) : Perm n × Perm n)) = -(n * ε) := by
    intro c
    have hch : channel c ((1,1) : Perm n × Perm n) = 1 := by
      fin_cases c <;> simp [channel]
    rw [hch]
    have e : ∀ j : Fin n, thin n ε j ((1 : Perm n) j) - 1/(n:ℝ) = -ε := by
      intro j; unfold thin; rw [Equiv.Perm.one_apply, if_pos rfl]; ring
    show ∑ j, (thin n ε j ((1 : Perm n) j) - 1/(n:ℝ)) = _
    rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  unfold PermJoint.density
  rw [Finset.sum_congr rfl (fun c _ => hs c), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-! ### Part 1 -/

theorem part1 (n : ℕ) (hn : 2 ≤ n) (A : Fin 3 → Square n) (hA : ∀ c, Balanced (A c)) :
      let Q := canonical (A 0) (A 1) (A 2)
      HasMargins (A 0) (A 1) (A 2) Q ∧
      (∀ U, HasMargins (A 0) (A 1) (A 2) U → energy Q ≤ energy U ∧ (energy U = energy Q ↔ U = Q)) ∧
      Fits feature (rhs A) (weight A) ∧
      (∀ i l j b, (∑ u : Perm n × Perm n, if u.1 i=l ∧ u.2 j=b then weight A u else 0) = Q i l j b) ∧
      (∀ p, Fits feature (rhs A) p →
        (∑ u, weight A u ^ 2) ≤ ∑ u, p u ^ 2 ∧ ((∑ u, weight A u ^ 2) = ∑ u, p u ^ 2 ↔ p = weight A)) ∧
      (∀ ε : ℝ, ((n:ℝ)-1)*3*n*ε < 1 → (∀ c i l, -ε ≤ PermJoint.center A c i l) →
        ∀ u, 0 < weight A u) ∧
      (∀ ε : ℝ, Balanced (thin n ε) ∧
        PermJoint.density (fun _ => thin n ε) ((1,1) : Perm n × Perm n) = 1-((n:ℝ)-1)*3*n*ε) := by
  intro Q
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hn1 : (n:ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
  have hNN := NN_pos n
  have hNN2 : NN n * NN n ≠ 0 := ne_of_gt (mul_pos hNN hNN)
  have hr : ∀ c i, ∑ l, PermJoint.center A c i l = 0 :=
    fun c i => csum' hn0 _ ((hA c).row i)
  have hc : ∀ c l, ∑ i, PermJoint.center A c i l = 0 :=
    fun c l => csum' hn0 (fun i => A c i l) ((hA c).col l)
  have hQ : HasMargins (A 0) (A 1) (A 2) Q := canon_margins hn (hA 0) (hA 1) (hA 2)
  have hw : ∀ u, weight A u = dens (PermJoint.center A) u / (NN n * NN n) := by
    intro u; unfold weight; rw [card_pp]; rfl
  have hfit : Fits feature (rhs A) (weight A) := by
    unfold Fits
    refine ⟨?_, ?_⟩
    · rw [Finset.sum_congr rfl (fun u _ => hw u), ← Finset.sum_div,
        dens_total hn _ hr, div_self hNN2]
    · rintro ⟨c, i, l⟩
      have e : ∀ u : Perm n × Perm n, weight A u * feature u (c, i, l)
          = (if channel c u i = l then (1:ℝ) else 0) * dens (PermJoint.center A) u
            / (NN n * NN n) := by
        intro u; rw [hw u]
        show _ * (if channel c u i = l then (1:ℝ) else 0) = _
        ring
      rw [Finset.sum_congr rfl (fun u _ => e u), ← Finset.sum_div, dens_marg hn _ hr hc c i l,
        mul_div_cancel_left₀ _ hNN2]
      show 1 / (n:ℝ) + (A c i l - 1 / (n:ℝ)) = A c i l
      ring
  refine ⟨hQ, ?_, hfit, ?_, ?_, ?_, fun ε => ⟨thin_bal hn ε, thin_dens ε⟩⟩
  · intro U hU
    apply energy_min
    intro i j
    exact ortho2 (fun l => ((n:ℝ)⁻¹)^2 + PermTensor.center (A 0) i l * (n:ℝ)⁻¹)
      (fun b => PermTensor.center (A 1) j b * (n:ℝ)⁻¹)
      (PermTensor.center (A 2) i j / ((n:ℝ)-1)) (n:ℝ)⁻¹
      (fun l b => U i l j b - Q i l j b)
      (fun l => by
        show ∑ b, (U i l j b - Q i l j b) = 0
        rw [Finset.sum_sub_distrib, hU.sum_fourth, hQ.sum_fourth, sub_self])
      (fun b => by
        show ∑ l, (U i l j b - Q i l j b) = 0
        rw [Finset.sum_sub_distrib, hU.sum_second, hQ.sum_second, sub_self])
      (by
        show ∑ l, (U i l j l - Q i l j l) = 0
        rw [Finset.sum_sub_distrib, hU.diagonal, hQ.diagonal, sub_self])
  · intro i l j b
    have e : ∀ u : Perm n × Perm n, (if u.1 i = l ∧ u.2 j = b then weight A u else 0)
        = ((if u.1 i = l then (1:ℝ) else 0) * (if u.2 j = b then (1:ℝ) else 0))
          * dens (PermJoint.center A) u / (NN n * NN n) := by
      intro u; rw [hw u]
      by_cases h1 : u.1 i = l <;> by_cases h2 : u.2 j = b <;> simp [h1, h2]
    rw [Finset.sum_congr rfl (fun u _ => e u), ← Finset.sum_div,
      dens_joint hn _ hr hc i l j b, mul_div_cancel_left₀ _ hNN2]
    show _ = canonical (A 0) (A 1) (A 2) i l j b
    unfold canonical PermTensor.center PermTensor.kernel PermJoint.center
    simp only [one_div]
  · intro p hp
    apply minnorm
    have hd : ∑ u, (p u - weight A u) * dens (PermJoint.center A) u = 0 := by
      apply dens_orth
      · show ∑ u, (p u - weight A u) = 0
        rw [Finset.sum_sub_distrib, hp.1, hfit.1, sub_self]
      · intro c i l
        show ∑ u, (p u - weight A u) * (if channel c u i = l then (1:ℝ) else 0) = 0
        have h1 := hp.2 (c, i, l)
        have h2 := hfit.2 (c, i, l)
        have e : ∀ u : Perm n × Perm n,
            (p u - weight A u) * (if channel c u i = l then (1:ℝ) else 0)
            = p u * feature u (c,i,l) - weight A u * feature u (c,i,l) := by
          intro u
          show _ = p u * (if channel c u i = l then (1:ℝ) else 0)
            - weight A u * (if channel c u i = l then (1:ℝ) else 0)
          ring
        rw [Finset.sum_congr rfl (fun u _ => e u), Finset.sum_sub_distrib, h1, h2, sub_self]
    have e : ∀ u, weight A u * (p u - weight A u)
        = (p u - weight A u) * dens (PermJoint.center A) u / (NN n * NN n) := by
      intro u; rw [hw u]; ring
    rw [Finset.sum_congr rfl (fun u _ => e u), ← Finset.sum_div, hd, zero_div]
  · intro ε hε hb u
    unfold weight
    apply div_pos
    · unfold PermJoint.density
      have hs : ∀ c, -(n * ε) ≤ score (PermJoint.center A c) (channel c u) := by
        intro c; unfold score
        have h1 := Finset.sum_le_sum
          (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) => hb c j (channel c u j))
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
        linarith
      have hsum : -(3 * (n * ε)) ≤ ∑ c, score (PermJoint.center A c) (channel c u) := by
        rw [Fin.sum_univ_three]; linarith [hs 0, hs 1, hs 2]
      have h2 := mul_le_mul_of_nonneg_left hsum (by linarith : (0:ℝ) ≤ (n:ℝ) - 1)
      linarith
    · exact_mod_cast Fintype.card_pos

/-! ### Part 2: the support linear programme -/

section LP
variable {Ω J : Type*} [Fintype Ω]

theorem law_of_lift {D : Ω → J → ℝ} {b : J → ℝ} {x z : Ω → ℝ} {t : ℝ}
    (h : Lift D b x z t) : Law D b (fun w => x w / t) := by
  obtain ⟨ht, hs, hf, hz⟩ := h
  have ht0 : 0 < t := by linarith
  unfold Law Fits
  refine ⟨fun w => div_nonneg (by linarith [(hz w).1, (hz w).2.2]) ht0.le, ?_, fun j => ?_⟩
  · rw [← Finset.sum_div, hs, div_self ht0.ne']
  · have e : ∀ w, x w / t * D w j = (x w * D w j) / t := by intro w; ring
    rw [Finset.sum_congr rfl (fun w _ => e w), ← Finset.sum_div, hf j,
      mul_div_cancel_left₀ _ ht0.ne']

theorem lift_nonviable {D : Ω → J → ℝ} {b : J → ℝ} {x z : Ω → ℝ} {t : ℝ}
    (h : Lift D b x z t) {w : Ω} (hw : ¬ viable D b w) : z w ≤ 0 := by
  by_contra hcon
  push Not at hcon
  apply hw
  have ht0 : 0 < t := by linarith [h.1]
  have hx : z w ≤ x w := (h.2.2.2 w).2.2
  exact ⟨_, law_of_lift h, div_pos (by linarith) ht0⟩

theorem lift_exists (D : Ω → J → ℝ) (b : J → ℝ) (p0 : Ω → ℝ) (hp0 : Law D b p0) :
    ∃ x z t, Lift D b x z t ∧
      (∀ w, (z w = 1 ↔ viable D b w) ∧ (z w = 0 ↔ ¬ viable D b w)) := by
  classical
  have hq : ∀ w, ∃ q : Ω → ℝ, Law D b q ∧ (viable D b w → 0 < q w) := by
    intro w; by_cases h : viable D b w
    · obtain ⟨p, hp, hpos⟩ := h; exact ⟨p, hp, fun _ => hpos⟩
    · exact ⟨p0, hp0, fun h' => absurd h' h⟩
  choose q hqL hqpos using hq
  obtain ⟨X, hX⟩ : ∃ X : Ω → ℝ, ∀ u, X u = ∑ w, q w u := ⟨_, fun _ => rfl⟩
  have hXnn : ∀ u, 0 ≤ X u := fun u => by
    rw [hX u]; exact Finset.sum_nonneg (fun w _ => (hqL w).1 u)
  have hXpos : ∀ w, viable D b w → 0 < X w := by
    intro w hw
    have h1 : q w w ≤ X w := by
      rw [hX w]
      exact Finset.single_le_sum (f := fun w' => q w' w) (fun w' _ => (hqL w').1 w)
        (Finset.mem_univ w)
    linarith [hqpos w hw]
  have hXsum : ∑ u, X u = Fintype.card Ω := by
    simp only [hX]; rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun w _ => (hqL w).2.1), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
  have hXfit : ∀ j, ∑ u, X u * D u j = Fintype.card Ω * b j := by
    intro j; simp only [hX, Finset.sum_mul]; rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun w _ => (hqL w).2.2 j), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  have hk : (1:ℝ) ≤ Fintype.card Ω := by
    have hne : Nonempty Ω := by
      by_contra hne; rw [not_nonempty_iff] at hne
      have h1 := hp0.2.1
      rw [Finset.univ_eq_empty, Finset.sum_empty] at h1
      exact zero_ne_one h1
    exact_mod_cast Fintype.card_pos
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 + ∑ w, (if viable D b w then 1 / X w else 0) := ⟨_, rfl⟩
  have hcnn : ∀ w, 0 ≤ (if viable D b w then 1 / X w else 0) := by
    intro w; split_ifs with h
    · exact (one_div_pos.2 (hXpos w h)).le
    · exact le_rfl
  have hc1 : 1 ≤ c := by
    have h1 := Finset.sum_nonneg (fun w (_ : w ∈ (Finset.univ : Finset Ω)) => hcnn w)
    linarith
  have hcX : ∀ w, viable D b w → 1 ≤ c * X w := by
    intro w hw
    have h1 : (if viable D b w then 1 / X w else 0)
        ≤ ∑ w', (if viable D b w' then 1 / X w' else 0) :=
      Finset.single_le_sum (f := fun w' => if viable D b w' then 1 / X w' else 0)
        (fun w' _ => hcnn w') (Finset.mem_univ w)
    rw [if_pos hw] at h1
    have hx := hXpos w hw
    have h2 : 1 / X w * X w ≤ c * X w := mul_le_mul_of_nonneg_right (by linarith) hx.le
    rwa [one_div, inv_mul_cancel₀ hx.ne'] at h2
  unfold Lift
  refine ⟨fun u => c * X u, fun w => if viable D b w then 1 else 0, c * Fintype.card Ω,
    ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · nlinarith
  · rw [← Finset.mul_sum, hXsum]
  · intro j
    have e : ∀ u, c * X u * D u j = c * (X u * D u j) := fun u => mul_assoc _ _ _
    rw [Finset.sum_congr rfl (fun u _ => e u), ← Finset.mul_sum, hXfit j, mul_assoc]
  · intro w
    show 0 ≤ (if viable D b w then (1:ℝ) else 0) ∧ (if viable D b w then (1:ℝ) else 0) ≤ 1
      ∧ (if viable D b w then (1:ℝ) else 0) ≤ c * X w
    split_ifs with h
    · exact ⟨zero_le_one, le_rfl, hcX w h⟩
    · exact ⟨le_rfl, zero_le_one, mul_nonneg (by linarith) (hXnn w)⟩
  · intro w; by_cases h : viable D b w <;> simp [h]

theorem part2 (D : Ω → J → ℝ) (b : J → ℝ) (hex : ∃ p, Law D b p) :
    (∃ x z t, Lift D b x z t ∧
        (∀ w, (z w=1 ↔ viable D b w) ∧ (z w=0 ↔ ¬viable D b w)) ∧
        ∀ x' z' t', Lift D b x' z' t' → ∀ w, z' w ≤ z w) ∧
      (∀ x z t, Lift D b x z t →
        (∀ x' z' t', Lift D b x' z' t' → (∑ w, z' w) ≤ ∑ w, z w) →
        Law D b (fun w => x w/t) ∧
          ∀ w, (0<x w/t ↔ viable D b w) ∧ (z w=1 ↔ viable D b w)) := by
  obtain ⟨p0, hp0⟩ := hex
  obtain ⟨xs, zs, ts, hL, hz⟩ := lift_exists D b p0 hp0
  have hle : ∀ x' z' t', Lift D b x' z' t' → ∀ w, z' w ≤ zs w := by
    intro x' z' t' h' w
    by_cases hw : viable D b w
    · rw [(hz w).1.2 hw]; exact (h'.2.2.2 w).2.1
    · rw [(hz w).2.2 hw]; exact lift_nonviable h' hw
  refine ⟨⟨xs, zs, ts, hL, hz, hle⟩, ?_⟩
  intro x z t h hmax
  have hlaw := law_of_lift h
  have hzz : ∀ w, z w = zs w := by
    have h1 := hmax xs zs ts hL
    have h2 : ∑ w, (zs w - z w) = 0 := by
      have h4 : 0 ≤ ∑ w, (zs w - z w) :=
        Finset.sum_nonneg (fun w _ => by linarith [hle x z t h w])
      rw [Finset.sum_sub_distrib] at h4 ⊢; linarith
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun w _ => by linarith [hle x z t h w])).1 h2
    intro w; have h5 := h3 w (Finset.mem_univ w); linarith
  have ht0 : 0 < t := by linarith [h.1]
  refine ⟨hlaw, fun w => ⟨⟨fun hpos => ⟨_, hlaw, hpos⟩, fun hv => ?_⟩, ?_⟩⟩
  · have h1 : z w = 1 := by rw [hzz w]; exact (hz w).1.2 hv
    have h2 := (h.2.2.2 w).2.2
    exact div_pos (by linarith) ht0
  · rw [hzz w]; exact (hz w).1

end LP

/-! ### Part 3: the network -/

section Net
open OMA.S_mo_423090.PermNetwork
variable {v : ℕ}

noncomputable def MM (v n : ℕ) : ℝ := (Fintype.card (Fin v → Perm n) : ℝ)

theorem avg (x : Fin v) (Φ : (Fin v → Perm n) → ℝ) :
    NN n * ∑ g, Φ g = ∑ g, ∑ τ : Perm n, Φ (g * (Pi.mulSingle x τ : Fin v → Perm n)) := by
  rw [Finset.sum_comm]
  have e : ∀ τ : Perm n, ∑ g, Φ (g * (Pi.mulSingle x τ : Fin v → Perm n)) = ∑ g, Φ g :=
    fun τ => Fintype.sum_equiv (Equiv.mulRight (Pi.mulSingle x τ : Fin v → Perm n)) _ _
      (fun g => rfl)
  rw [Finset.sum_congr rfl (fun τ _ => e τ), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rfl

theorem rel_other (g : Fin v → Perm n) (e : Edge v) (x : Fin v) (τ : Perm n)
    (h1 : x ≠ e.1.1) (h2 : x ≠ e.1.2) :
    relative (g * (Pi.mulSingle x τ : Fin v → Perm n)) e = relative g e := by
  unfold relative
  rw [Pi.mul_apply, Pi.mul_apply, Pi.mulSingle_eq_of_ne h1.symm, Pi.mulSingle_eq_of_ne h2.symm,
    mul_one, mul_one]

theorem rel_sum (g : Fin v → Perm n) (e : Edge v) (x : Fin v)
    (hx : x = e.1.1 ∨ x = e.1.2) (G : Perm n → ℝ) :
    ∑ τ : Perm n, G (relative (g * (Pi.mulSingle x τ : Fin v → Perm n)) e) = ∑ σ, G σ := by
  have hlt : e.1.1 ≠ e.1.2 := ne_of_lt e.2
  rcases hx with rfl | rfl
  · have e1 : ∀ τ : Perm n, relative (g * (Pi.mulSingle e.1.1 τ : Fin v → Perm n)) e
        = (g e.1.2)⁻¹ * g e.1.1 * τ := by
      intro τ; unfold relative
      rw [Pi.mul_apply, Pi.mul_apply, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hlt.symm,
        mul_one, mul_assoc]
    rw [Finset.sum_congr rfl (fun τ _ => congrArg G (e1 τ))]
    exact Fintype.sum_equiv (Equiv.mulLeft ((g e.1.2)⁻¹ * g e.1.1)) _ _ (fun τ => rfl)
  · have e1 : ∀ τ : Perm n, relative (g * (Pi.mulSingle e.1.2 τ : Fin v → Perm n)) e
        = τ⁻¹ * ((g e.1.2)⁻¹ * g e.1.1) := by
      intro τ; unfold relative
      rw [Pi.mul_apply, Pi.mul_apply, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hlt,
        mul_one, mul_inv_rev, mul_assoc]
    rw [Finset.sum_congr rfl (fun τ _ => congrArg G (e1 τ))]
    exact Fintype.sum_equiv ((Equiv.inv (Perm n)).trans
      (Equiv.mulRight ((g e.1.2)⁻¹ * g e.1.1))) _ _ (fun τ => rfl)

theorem edge_sep {e e' : Edge v} (h : e ≠ e') :
    ∃ x, (x = e'.1.1 ∨ x = e'.1.2) ∧ x ≠ e.1.1 ∧ x ≠ e.1.2 := by
  by_contra hcon
  push Not at hcon
  have h1 := hcon e'.1.1 (Or.inl rfl)
  have h2 := hcon e'.1.2 (Or.inr rfl)
  have he : (e.1.1 : ℕ) < e.1.2 := e.2
  have he' : (e'.1.1 : ℕ) < e'.1.2 := e'.2
  apply h
  by_cases ha : e'.1.1 = e.1.1
  · have hb : e'.1.2 = e.1.2 := h2 (by
      intro hb; rw [← ha] at hb; rw [hb] at he'; exact lt_irrefl _ he')
    exact Subtype.ext (Prod.ext ha.symm hb.symm)
  · exfalso
    have h1' := h1 ha
    by_cases hb : e'.1.2 = e.1.1
    · rw [hb, h1'] at he'; omega
    · have h2' := h2 hb
      rw [h1', h2'] at he'; exact lt_irrefl _ he'

theorem net_expand (S : Finset (Edge v)) (H : Edge v → Fin n → Fin n → ℝ)
    (W : (Fin v → Perm n) → ℝ) :
    ∑ g, W g * PermNetwork.density S H g
      = ∑ g, W g + ((n:ℝ)-1) * ∑ e ∈ S, ∑ g, W g * score (H e) (relative g e) := by
  unfold PermNetwork.density
  have e : ∀ g : Fin v → Perm n,
      W g * (1 + ((n:ℝ)-1) * ∑ e ∈ S, score (H e) (relative g e))
      = W g + ((n:ℝ)-1) * ∑ e ∈ S, W g * score (H e) (relative g e) := by
    intro g; rw [← Finset.mul_sum]; ring
  rw [Finset.sum_congr rfl (fun g _ => e g), Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_comm]

theorem net_single (e : Edge v) (F : Perm n → ℝ) :
    NN n * ∑ g : Fin v → Perm n, F (relative g e) = MM v n * ∑ σ, F σ := by
  rw [avg e.1.1 (fun g => F (relative g e))]
  rw [Finset.sum_congr rfl (fun g _ => rel_sum g e e.1.1 (Or.inl rfl) F), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rfl

theorem net_cross {e e' : Edge v} (h : e ≠ e') (W G : Perm n → ℝ) (hG : ∑ σ, G σ = 0) :
    ∑ g : Fin v → Perm n, W (relative g e) * G (relative g e') = 0 := by
  obtain ⟨x, hx, hx1, hx2⟩ := edge_sep h
  have hNN : NN n ≠ 0 := (NN_pos n).ne'
  have key := avg x (fun g : Fin v → Perm n => W (relative g e) * G (relative g e'))
  have inner : ∀ g : Fin v → Perm n, ∑ τ : Perm n,
      W (relative (g * (Pi.mulSingle x τ : Fin v → Perm n)) e)
        * G (relative (g * (Pi.mulSingle x τ : Fin v → Perm n)) e') = 0 := by
    intro g
    have e1 : ∀ τ : Perm n,
        W (relative (g * (Pi.mulSingle x τ : Fin v → Perm n)) e)
          * G (relative (g * (Pi.mulSingle x τ : Fin v → Perm n)) e')
        = W (relative g e) * G (relative (g * (Pi.mulSingle x τ : Fin v → Perm n)) e') :=
      fun τ => by rw [rel_other g e x τ hx1 hx2]
    rw [Finset.sum_congr rfl (fun τ _ => e1 τ), ← Finset.mul_sum, rel_sum g e' x hx G, hG,
      mul_zero]
  have key2 : NN n * ∑ g : Fin v → Perm n, W (relative g e) * G (relative g e') = 0 := by
    rw [key]; exact Finset.sum_eq_zero (fun g _ => inner g)
  exact (mul_eq_zero.1 key2).resolve_left hNN

theorem part3 (v n : ℕ) (hn : 2 ≤ n) (S : Finset (Edge v)) (H : Edge v → Square n)
    (hr : ∀ e ∈ S, ∀ i, ∑ l, H e i l = 0) (hc : ∀ e ∈ S, ∀ l, ∑ i, H e i l = 0) :
      mean (PermNetwork.density S H) = 1 ∧
      (∀ e ∈ S, ∀ i l, mean (fun g : Fin v → Perm n =>
        if (PermNetwork.relative g e) i=l then PermNetwork.density S H g else 0) = 1/(n:ℝ)+H e i l) ∧
      (∀ δ : PermNetwork.Edge v → ℝ, (∀ e ∈ S, ∀ i l, -δ e ≤ H e i l) →
        (n:ℝ)*((n:ℝ)-1)*(∑ e ∈ S, δ e) < 1 → ∀ g, 0 < PermNetwork.density S H g) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hn1 : (n:ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
  have hNN : NN n ≠ 0 := (NN_pos n).ne'
  have hM : (0:ℝ) < MM v n := by unfold MM; exact_mod_cast Fintype.card_pos
  have hM0 : MM v n ≠ 0 := hM.ne'
  have hone : ∑ _g : Fin v → Perm n, (1:ℝ) = MM v n := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]; rfl
  have hsc : ∀ e ∈ S, ∑ g : Fin v → Perm n, score (H e) (relative g e) = 0 := by
    intro e he
    have h1 := net_single (v := v) e (score (H e))
    rw [sumS0 (by omega) (H e) (hr e he), mul_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_left hNN
  refine ⟨?_, ?_, ?_⟩
  · show (∑ g : Fin v → Perm n, PermNetwork.density S H g) / MM v n = 1
    have h1 := net_expand S H (fun _ => (1:ℝ))
    simp only [one_mul] at h1
    rw [h1, Finset.sum_congr rfl (fun e he => hsc e he), Finset.sum_const_zero, mul_zero,
      add_zero, hone, div_self hM0]
  · intro e he i l
    show (∑ g : Fin v → Perm n,
      (if (relative g e) i = l then PermNetwork.density S H g else 0)) / MM v n = _
    have e1 : ∀ g : Fin v → Perm n,
        (if (relative g e) i = l then PermNetwork.density S H g else 0)
        = (if (relative g e) i = l then (1:ℝ) else 0) * PermNetwork.density S H g := by
      intro g; split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun g _ => e1 g), net_expand]
    have h1 : ∑ g : Fin v → Perm n, (if (relative g e) i = l then (1:ℝ) else 0)
        = MM v n / n := by
      have h3 := net_single (v := v) e (fun σ : Perm n => if σ i = l then (1:ℝ) else 0)
      rw [cnt (by omega) i l] at h3
      apply mul_left_cancel₀ hNN; rw [h3]; ring
    have h2 : ∀ e' ∈ S, ∑ g : Fin v → Perm n,
        (if (relative g e) i = l then (1:ℝ) else 0) * score (H e') (relative g e')
        = if e' = e then MM v n * H e i l / (n-1) else 0 := by
      intro e' he'; split_ifs with h
      · subst h
        have h3 := net_single (v := v) e'
          (fun σ : Perm n => (if σ i = l then (1:ℝ) else 0) * score (H e') σ)
        rw [sumM' hn (H e') (hr e' he') (hc e' he') i l] at h3
        apply mul_left_cancel₀ hNN; rw [h3]; ring
      · exact net_cross (Ne.symm h) (fun σ => if σ i = l then (1:ℝ) else 0) (score (H e'))
          (sumS0 (by omega) (H e') (hr e' he'))
    rw [h1, Finset.sum_congr rfl h2, Finset.sum_ite_eq', if_pos he]
    field_simp
  · intro δ hδ hlt g
    unfold PermNetwork.density
    have hs : ∀ e ∈ S, -(n * δ e) ≤ score (H e) (relative g e) := by
      intro e he; unfold score
      have h1 := Finset.sum_le_sum
        (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) => hδ e he j ((relative g e) j))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      linarith
    have hsum := Finset.sum_le_sum hs
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum] at hsum
    have h2 := mul_le_mul_of_nonneg_left hsum (by linarith : (0:ℝ) ≤ (n:ℝ) - 1)
    linarith

end Net

end MO423090

theorem OMA.solution : type_of% @OMA.S_mo_423090.main := by
  refine ⟨fun n hn A hA => MO423090.part1 n hn A hA, fun n A hex => MO423090.part2 _ _ hex,
    fun v n hn S H hr hc => MO423090.part3 v n hn S H hr hc⟩
