import OMAReductions.R_opg_erdos_szekeres_conjecture_R2

namespace OMA.P_opg_erdos_szekeres_conjecture_R2_H1

open Filter OMA.S_opg_erdos_szekeres_conjecture
open scoped Topology

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def orient (a b c : Plane) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

private def quad (a b c d : Plane) : ℝ :=
  orient a b c * orient a b d * orient a c d * orient b c d

private lemma hO_def :
    ∀ a b c : Plane, orient a b c = (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) :=
  fun _ _ _ => rfl

private lemma hQ_def :
    ∀ a b c d : Plane, quad a b c d = orient a b c * orient a b d * orient a c d * orient b c d :=
  fun _ _ _ _ => rfl

private lemma not_collinear_of_orient_ne {a b c : Plane} (h : orient a b c ≠ 0) :
    ¬ Collinear ℝ ({a, b, c} : Set Plane) := by
  intro hcol
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  obtain ⟨p₀, v, hv⟩ := hcol
  obtain ⟨r₁, hr₁⟩ := hv a (by simp)
  obtain ⟨r₂, hr₂⟩ := hv b (by simp)
  obtain ⟨r₃, hr₃⟩ := hv c (by simp)
  have ha0 : a 0 = r₁ * v 0 + p₀ 0 := by rw [hr₁]; rfl
  have ha1 : a 1 = r₁ * v 1 + p₀ 1 := by rw [hr₁]; rfl
  have hb0 : b 0 = r₂ * v 0 + p₀ 0 := by rw [hr₂]; rfl
  have hb1 : b 1 = r₂ * v 1 + p₀ 1 := by rw [hr₂]; rfl
  have hc0 : c 0 = r₃ * v 0 + p₀ 0 := by rw [hr₃]; rfl
  have hc1 : c 1 = r₃ * v 1 + p₀ 1 := by rw [hr₃]; rfl
  apply h
  dsimp only [orient]
  rw [ha0, ha1, hb0, hb1, hc0, hc1]
  ring

private lemma mem_convexHull_three_of_signs
    {T : Finset Plane} {p x₁ x₂ x₃ : Plane}
    (hx₁ : x₁ ∈ T.erase p) (hx₂ : x₂ ∈ T.erase p) (hx₃ : x₃ ∈ T.erase p)
    {c₀ c₁ c₂ c₃ : ℝ} (hc₀ : c₀ < 0) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hsum : c₀ + c₁ + c₂ + c₃ = 0)
    (hvec : ∀ i : Fin 2, c₀ * p i + c₁ * x₁ i + c₂ * x₂ i + c₃ * x₃ i = 0) :
    p ∈ convexHull ℝ ((↑(T.erase p)) : Set Plane) := by
  let S' : Set Plane := (↑(T.erase p))
  have hm₁ : x₁ ∈ convexHull ℝ S' := subset_convexHull ℝ S' hx₁
  have hm₂ : x₂ ∈ convexHull ℝ S' := subset_convexHull ℝ S' hx₂
  have hm₃ : x₃ ∈ convexHull ℝ S' := subset_convexHull ℝ S' hx₃
  have hc12 : 0 < c₁ + c₂ := by linarith
  have hnc₀ : 0 < -c₀ := by linarith
  let u₁ : ℝ := c₁ / (c₁ + c₂)
  let u₂ : ℝ := c₂ / (c₁ + c₂)
  have hu₁ : 0 ≤ u₁ := div_nonneg hc₁.le hc12.le
  have hu₂ : 0 ≤ u₂ := div_nonneg hc₂.le hc12.le
  have hu12 : u₁ + u₂ = 1 := by
    dsimp only [u₁, u₂]
    rw [← add_div, div_self hc12.ne']
  let q : Plane := u₁ • x₁ + u₂ • x₂
  have hq : q ∈ convexHull ℝ S' := (convex_convexHull ℝ S') hm₁ hm₂ hu₁ hu₂ hu12
  let v₁ : ℝ := (c₁ + c₂) / (-c₀)
  let v₂ : ℝ := c₃ / (-c₀)
  have hv₁ : 0 ≤ v₁ := div_nonneg hc12.le hnc₀.le
  have hv₂ : 0 ≤ v₂ := div_nonneg hc₃.le hnc₀.le
  have hv12 : v₁ + v₂ = 1 := by
    dsimp only [v₁, v₂]
    rw [← add_div, show c₁ + c₂ + c₃ = -c₀ by linarith, div_self hnc₀.ne']
  have hp_mem : v₁ • q + v₂ • x₃ ∈ convexHull ℝ S' :=
    (convex_convexHull ℝ S') hq hm₃ hv₁ hv₂ hv12
  have hp_eq : p = v₁ • q + v₂ • x₃ := by
    ext i
    change p i = v₁ * (u₁ * x₁ i + u₂ * x₂ i) + v₂ * x₃ i
    dsimp only [v₁, v₂, u₁, u₂]
    have h12ne : c₁ + c₂ ≠ 0 := hc12.ne'
    have h0ne : c₀ ≠ 0 := hc₀.ne
    have hi := hvec i
    field_simp [h12ne, h0ne]
    linarith
  rwa [← hp_eq] at hp_mem

private lemma quad_pos_of_convex_four
    {w₁ w₂ w₃ w₄ : Plane}
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h14 : w₁ ≠ w₄)
    (h23 : w₂ ≠ w₃) (h24 : w₂ ≠ w₄) (h34 : w₃ ≠ w₄)
    (ho123 : orient w₁ w₂ w₃ ≠ 0) (ho124 : orient w₁ w₂ w₄ ≠ 0)
    (ho134 : orient w₁ w₃ w₄ ≠ 0) (ho234 : orient w₂ w₃ w₄ ≠ 0)
    (hconv : InConvexPosition ({w₁, w₂, w₃, w₄} : Finset Plane)) :
    0 < quad w₁ w₂ w₃ w₄ := by
  classical
  let T : Finset Plane := {w₁, w₂, w₃, w₄}
  let α₁ : ℝ := orient w₂ w₃ w₄
  let α₂ : ℝ := -orient w₁ w₃ w₄
  let α₃ : ℝ := orient w₁ w₂ w₄
  let α₄ : ℝ := -orient w₁ w₂ w₃
  have hsum : α₁ + α₂ + α₃ + α₄ = 0 := by
    dsimp only [α₁, α₂, α₃, α₄, orient]
    ring
  have hvec : ∀ i : Fin 2, α₁ * w₁ i + α₂ * w₂ i + α₃ * w₃ i + α₄ * w₄ i = 0 := by
    intro i
    fin_cases i
    · change α₁ * w₁ 0 + α₂ * w₂ 0 + α₃ * w₃ 0 + α₄ * w₄ 0 = 0
      dsimp only [α₁, α₂, α₃, α₄, orient]
      ring
    · change α₁ * w₁ 1 + α₂ * w₂ 1 + α₃ * w₃ 1 + α₄ * w₄ 1 = 0
      dsimp only [α₁, α₂, α₃, α₄, orient]
      ring
  have hprod : α₁ * α₂ * α₃ * α₄ = quad w₁ w₂ w₃ w₄ := by
    dsimp only [α₁, α₂, α₃, α₄, quad]
    ring
  have hα₁ : α₁ < 0 ∨ 0 < α₁ := lt_or_gt_of_ne ho234
  have hα₂ : α₂ < 0 ∨ 0 < α₂ := lt_or_gt_of_ne (neg_ne_zero.mpr ho134)
  have hα₃ : α₃ < 0 ∨ 0 < α₃ := lt_or_gt_of_ne ho124
  have hα₄ : α₄ < 0 ∨ 0 < α₄ := lt_or_gt_of_ne (neg_ne_zero.mpr ho123)
  by_contra hnot
  have hle : α₁ * α₂ * α₃ * α₄ ≤ 0 := by linarith
  have hw₁_mem : w₁ ∈ T := by simp [T]
  have hw₂_mem : w₂ ∈ T := by simp [T]
  have hw₃_mem : w₃ ∈ T := by simp [T]
  have hw₄_mem : w₄ ∈ T := by simp [T]
  rcases hα₁ with s₁ | s₁ <;> rcases hα₂ with s₂ | s₂ <;>
    rcases hα₃ with s₃ | s₃ <;> rcases hα₄ with s₄ | s₄
  · linarith
  · refine hconv w₄ hw₄_mem (mem_convexHull_three_of_signs
      (x₁ := w₁) (x₂ := w₂) (x₃ := w₃)
      (by simp [h14]) (by simp [h24]) (by simp [h34])
      (c₀ := -α₄) (c₁ := -α₁) (c₂ := -α₂) (c₃ := -α₃)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (fun i => by linarith [hvec i]))
  · refine hconv w₃ hw₃_mem (mem_convexHull_three_of_signs
      (x₁ := w₁) (x₂ := w₂) (x₃ := w₄)
      (by simp [h13]) (by simp [h23]) (by simp [h34.symm])
      (c₀ := -α₃) (c₁ := -α₁) (c₂ := -α₂) (c₃ := -α₄)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (fun i => by linarith [hvec i]))
  · have hp : 0 < (α₁ * α₂) * (α₃ * α₄) :=
      mul_pos (mul_pos_of_neg_of_neg s₁ s₂) (mul_pos s₃ s₄)
    linarith
  · refine hconv w₂ hw₂_mem (mem_convexHull_three_of_signs
      (x₁ := w₁) (x₂ := w₃) (x₃ := w₄)
      (by simp [h12]) (by simp [h23.symm]) (by simp [h24.symm])
      (c₀ := -α₂) (c₁ := -α₁) (c₂ := -α₃) (c₃ := -α₄)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (fun i => by linarith [hvec i]))
  · have hp : 0 < (α₁ * α₃) * (α₂ * α₄) :=
      mul_pos (mul_pos_of_neg_of_neg s₁ s₃) (mul_pos s₂ s₄)
    linarith
  · have hp : 0 < (α₁ * α₄) * (α₂ * α₃) :=
      mul_pos (mul_pos_of_neg_of_neg s₁ s₄) (mul_pos s₂ s₃)
    linarith
  · refine hconv w₁ hw₁_mem (mem_convexHull_three_of_signs
      (x₁ := w₂) (x₂ := w₃) (x₃ := w₄)
      (by simp [h12.symm]) (by simp [h13.symm]) (by simp [h14.symm])
      (c₀ := α₁) (c₁ := α₂) (c₂ := α₃) (c₃ := α₄)
      s₁ s₂ s₃ s₄ hsum hvec)
  · refine hconv w₁ hw₁_mem (mem_convexHull_three_of_signs
      (x₁ := w₂) (x₂ := w₃) (x₃ := w₄)
      (by simp [h12.symm]) (by simp [h13.symm]) (by simp [h14.symm])
      (c₀ := -α₁) (c₁ := -α₂) (c₂ := -α₃) (c₃ := -α₄)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (fun i => by linarith [hvec i]))
  · have hp : 0 < (α₁ * α₄) * (α₂ * α₃) :=
      mul_pos (mul_pos s₁ s₄) (mul_pos_of_neg_of_neg s₂ s₃)
    linarith
  · have hp : 0 < (α₁ * α₃) * (α₂ * α₄) :=
      mul_pos (mul_pos s₁ s₃) (mul_pos_of_neg_of_neg s₂ s₄)
    linarith
  · refine hconv w₂ hw₂_mem (mem_convexHull_three_of_signs
      (x₁ := w₁) (x₂ := w₃) (x₃ := w₄)
      (by simp [h12]) (by simp [h23.symm]) (by simp [h24.symm])
      (c₀ := α₂) (c₁ := α₁) (c₂ := α₃) (c₃ := α₄)
      s₂ s₁ s₃ s₄ (by linarith) (fun i => by linarith [hvec i]))
  · have hp : 0 < (α₁ * α₂) * (α₃ * α₄) :=
      mul_pos (mul_pos s₁ s₂) (mul_pos_of_neg_of_neg s₃ s₄)
    linarith
  · refine hconv w₃ hw₃_mem (mem_convexHull_three_of_signs
      (x₁ := w₁) (x₂ := w₂) (x₃ := w₄)
      (by simp [h13]) (by simp [h23]) (by simp [h34.symm])
      (c₀ := α₃) (c₁ := α₁) (c₂ := α₂) (c₃ := α₄)
      s₃ s₁ s₂ s₄ (by linarith) (fun i => by linarith [hvec i]))
  · refine hconv w₄ hw₄_mem (mem_convexHull_three_of_signs
      (x₁ := w₁) (x₂ := w₂) (x₃ := w₃)
      (by simp [h14]) (by simp [h24]) (by simp [h34])
      (c₀ := α₄) (c₁ := α₁) (c₂ := α₂) (c₃ := α₃)
      s₄ s₁ s₂ s₃ (by linarith) (fun i => by linarith [hvec i]))
  · linarith

private noncomputable def approx (N : ℕ) (a : Plane) : Plane :=
  WithLp.toLp 2 (fun i => (⌊(N : ℝ) * a i⌋ : ℝ))

private noncomputable def scaledApprox (N : ℕ) (a : Plane) : Plane :=
  WithLp.toLp 2 (fun i => (⌊(N : ℝ) * a i⌋ : ℝ) / (N : ℝ))

private lemma orient_approx_eq {N : ℕ} (hN : 1 ≤ N) (a b c : Plane) :
    orient (approx N a) (approx N b) (approx N c) =
      (N : ℝ) ^ 2 * orient (scaledApprox N a) (scaledApprox N b) (scaledApprox N c) := by
  have hN0 : (N : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    exact this.ne'
  dsimp only [orient, approx, scaledApprox]
  change ((⌊(N : ℝ) * b 0⌋ : ℝ) - (⌊(N : ℝ) * a 0⌋ : ℝ)) *
      ((⌊(N : ℝ) * c 1⌋ : ℝ) - (⌊(N : ℝ) * a 1⌋ : ℝ)) -
      ((⌊(N : ℝ) * b 1⌋ : ℝ) - (⌊(N : ℝ) * a 1⌋ : ℝ)) *
      ((⌊(N : ℝ) * c 0⌋ : ℝ) - (⌊(N : ℝ) * a 0⌋ : ℝ)) =
    (N : ℝ) ^ 2 *
      (((⌊(N : ℝ) * b 0⌋ : ℝ) / (N : ℝ) - (⌊(N : ℝ) * a 0⌋ : ℝ) / (N : ℝ)) *
        ((⌊(N : ℝ) * c 1⌋ : ℝ) / (N : ℝ) - (⌊(N : ℝ) * a 1⌋ : ℝ) / (N : ℝ)) -
      ((⌊(N : ℝ) * b 1⌋ : ℝ) / (N : ℝ) - (⌊(N : ℝ) * a 1⌋ : ℝ) / (N : ℝ)) *
        ((⌊(N : ℝ) * c 0⌋ : ℝ) / (N : ℝ) - (⌊(N : ℝ) * a 0⌋ : ℝ) / (N : ℝ)))
  field_simp [hN0]

private lemma tendsto_scaledApprox (a : Plane) (i : Fin 2) :
    Tendsto (fun N : ℕ => scaledApprox N a i) atTop (𝓝 (a i)) := by
  have hinv : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlo : Tendsto (fun N : ℕ => a i - 1 / (N : ℝ)) atTop (𝓝 (a i)) := by
    simpa using tendsto_const_nhds.sub hinv
  have hhi : Tendsto (fun _ : ℕ => a i) atTop (𝓝 (a i)) := tendsto_const_nhds
  have hlo_ev : (fun N : ℕ => a i - 1 / (N : ℝ)) ≤ᶠ[atTop] fun N : ℕ => scaledApprox N a i := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    change a i - 1 / (N : ℝ) ≤ (⌊(N : ℝ) * a i⌋ : ℝ) / (N : ℝ)
    rw [le_div_iff₀ hNpos]
    have hlt := Int.sub_one_lt_floor ((N : ℝ) * a i)
    have hmul : (a i - 1 / (N : ℝ)) * (N : ℝ) = (N : ℝ) * a i - 1 := by
      field_simp [hNpos.ne']
    linarith
  have hhi_ev : (fun N : ℕ => scaledApprox N a i) ≤ᶠ[atTop] fun _ : ℕ => a i := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    change (⌊(N : ℝ) * a i⌋ : ℝ) / (N : ℝ) ≤ a i
    rw [div_le_iff₀ hNpos, mul_comm (a i) (N : ℝ)]
    exact Int.floor_le ((N : ℝ) * a i)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi hlo_ev hhi_ev

private lemma tendsto_orient_scaled (a b c : Plane) :
    Tendsto (fun N : ℕ => orient (scaledApprox N a) (scaledApprox N b) (scaledApprox N c))
      atTop (𝓝 (orient a b c)) := by
  dsimp only [orient]
  exact (((tendsto_scaledApprox b 0).sub (tendsto_scaledApprox a 0)).mul
    ((tendsto_scaledApprox c 1).sub (tendsto_scaledApprox a 1))).sub
    (((tendsto_scaledApprox b 1).sub (tendsto_scaledApprox a 1)).mul
    ((tendsto_scaledApprox c 0).sub (tendsto_scaledApprox a 0)))

private lemma eventually_approx_ne {a b : Plane} (hab : a ≠ b) :
    ∀ᶠ N in atTop, approx N a ≠ approx N b := by
  have hpos : 0 < (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
    by_contra hle
    have h0 : a 0 = b 0 := by nlinarith [sq_nonneg (a 0 - b 0), sq_nonneg (a 1 - b 1)]
    have h1 : a 1 = b 1 := by nlinarith [sq_nonneg (a 0 - b 0), sq_nonneg (a 1 - b 1)]
    apply hab
    ext i
    fin_cases i
    · exact h0
    · exact h1
  have ht : Tendsto
      (fun N : ℕ =>
        (scaledApprox N a 0 - scaledApprox N b 0) ^ 2 +
        (scaledApprox N a 1 - scaledApprox N b 1) ^ 2)
      atTop (𝓝 ((a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2)) :=
    (((tendsto_scaledApprox a 0).sub (tendsto_scaledApprox b 0)).pow 2).add
      (((tendsto_scaledApprox a 1).sub (tendsto_scaledApprox b 1)).pow 2)
  have hev : ∀ᶠ N in atTop,
      0 < (scaledApprox N a 0 - scaledApprox N b 0) ^ 2 +
        (scaledApprox N a 1 - scaledApprox N b 1) ^ 2 :=
    ht.eventually (isOpen_Ioi.mem_nhds hpos)
  filter_upwards [hev] with N hN hEq
  have he0 : scaledApprox N a 0 = scaledApprox N b 0 := by
    change (⌊(N : ℝ) * a 0⌋ : ℝ) / (N : ℝ) = (⌊(N : ℝ) * b 0⌋ : ℝ) / (N : ℝ)
    have := congrArg (fun x : Plane => x 0) hEq
    dsimp only [approx] at this
    change (⌊(N : ℝ) * a 0⌋ : ℝ) = (⌊(N : ℝ) * b 0⌋ : ℝ) at this
    rw [this]
  have he1 : scaledApprox N a 1 = scaledApprox N b 1 := by
    change (⌊(N : ℝ) * a 1⌋ : ℝ) / (N : ℝ) = (⌊(N : ℝ) * b 1⌋ : ℝ) / (N : ℝ)
    have := congrArg (fun x : Plane => x 1) hEq
    dsimp only [approx] at this
    change (⌊(N : ℝ) * a 1⌋ : ℝ) = (⌊(N : ℝ) * b 1⌋ : ℝ) at this
    rw [this]
  rw [he0, he1] at hN
  norm_num at hN

private lemma eventually_orient_same_sign {a b c : Plane} (hne : orient a b c ≠ 0) :
    ∀ᶠ N in atTop, 0 < orient a b c * orient (approx N a) (approx N b) (approx N c) := by
  have hpos : 0 < orient a b c * orient a b c := mul_self_pos.mpr hne
  have ht : Tendsto
      (fun N : ℕ =>
        orient a b c * orient (scaledApprox N a) (scaledApprox N b) (scaledApprox N c))
      atTop (𝓝 (orient a b c * orient a b c)) :=
    tendsto_const_nhds.mul (tendsto_orient_scaled a b c)
  have hev := ht.eventually (isOpen_Ioi.mem_nhds hpos)
  filter_upwards [eventually_ge_atTop 1, hev] with N hN hsign
  have hNpos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hN)
  rw [orient_approx_eq hN, ← mul_assoc, mul_comm (orient a b c) ((N : ℝ) ^ 2), mul_assoc]
  exact mul_pos hNpos hsign

theorem h1_proof (S : Finset Plane) (gp : IsGeneralPosition S) :
    ∃ Z : Finset Plane, Z.card = S.card ∧ IsGeneralPosition Z ∧
      (∀ x ∈ Z, ∀ i, ∃ k : ℤ, x i = k) ∧
      ∃ f : Plane → Plane,
        Set.InjOn f Z ∧ (∀ z ∈ Z, f z ∈ S) ∧
        ∀ U ⊆ Z, U.card = 4 → InConvexPosition U → InConvexPosition (U.image f) := by
  classical
  have hpair_ev : ∀ᶠ N in atTop, ∀ p ∈ S ×ˢ S, p.1 ≠ p.2 → approx N p.1 ≠ approx N p.2 := by
    rw [eventually_all_finset]
    intro p _
    by_cases hp : p.1 ≠ p.2
    · filter_upwards [eventually_approx_ne hp] with N hN _
      exact hN
    · exact Eventually.of_forall fun _ h => False.elim (hp h)
  have htrip_ev : ∀ᶠ N in atTop, ∀ t ∈ (S ×ˢ S) ×ˢ S,
      (t.1.1 ≠ t.1.2 ∧ t.1.2 ≠ t.2 ∧ t.1.1 ≠ t.2) →
      0 < orient t.1.1 t.1.2 t.2 *
        orient (approx N t.1.1) (approx N t.1.2) (approx N t.2) := by
    rw [eventually_all_finset]
    intro t ht
    rcases Finset.mem_product.mp ht with ⟨ht1, ht2⟩
    rcases Finset.mem_product.mp ht1 with ⟨ha, hb⟩
    by_cases hdist : t.1.1 ≠ t.1.2 ∧ t.1.2 ≠ t.2 ∧ t.1.1 ≠ t.2
    · have ho : orient t.1.1 t.1.2 t.2 ≠ 0 :=
        OMA.R_opg_erdos_szekeres_conjecture_R2.orient_ne hO_def hdist.1
          (gp t.1.1 ha t.1.2 hb t.2 ht2 hdist.1 hdist.2.1 hdist.2.2)
      filter_upwards [eventually_orient_same_sign ho] with N hN _
      exact hN
    · exact Eventually.of_forall fun _ h => False.elim (hdist h)
  obtain ⟨N, hpair, htrip⟩ := (hpair_ev.and htrip_ev).exists
  let g : Plane → Plane := approx N
  have hg_inj : Set.InjOn g (S : Set Plane) := by
    intro a ha b hb heq
    by_contra hab
    exact hpair (a, b) (Finset.mem_product.mpr ⟨ha, hb⟩) hab heq
  have hg_sign : ∀ {a b c : Plane}, a ∈ S → b ∈ S → c ∈ S →
      a ≠ b → b ≠ c → a ≠ c → 0 < orient a b c * orient (g a) (g b) (g c) := by
    intro a b c ha hb hc hab hbc hac
    exact htrip ((a, b), c)
      (Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hc⟩)
      ⟨hab, hbc, hac⟩
  let Z : Finset Plane := S.image g
  let f : Plane → Plane := Function.invFunOn g (S : Set Plane)
  have hgf : ∀ a ∈ S, f (g a) = a := fun a ha => hg_inj.leftInvOn_invFunOn ha
  have hf_mem : ∀ z ∈ Z, f z ∈ S ∧ g (f z) = z := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    rw [hgf a ha]
    exact ⟨ha, rfl⟩
  have hf_inj : Set.InjOn f (Z : Set Plane) := by
    intro z₁ hz₁ z₂ hz₂ heq
    have h₁ := (hf_mem z₁ hz₁).2
    have h₂ := (hf_mem z₂ hz₂).2
    rw [← h₁, ← h₂, heq]
  have hZ_gp : IsGeneralPosition Z := by
    intro w₁ hw₁ w₂ hw₂ w₃ hw₃ h12 h23 h13
    obtain ⟨ha, hgw₁⟩ := hf_mem w₁ hw₁
    obtain ⟨hb, hgw₂⟩ := hf_mem w₂ hw₂
    obtain ⟨hc, hgw₃⟩ := hf_mem w₃ hw₃
    have hab : f w₁ ≠ f w₂ := fun h => h12 (by rw [← hgw₁, ← hgw₂, h])
    have hbc : f w₂ ≠ f w₃ := fun h => h23 (by rw [← hgw₂, ← hgw₃, h])
    have hac : f w₁ ≠ f w₃ := fun h => h13 (by rw [← hgw₁, ← hgw₃, h])
    have hs := hg_sign ha hb hc hab hbc hac
    rw [hgw₁, hgw₂, hgw₃] at hs
    apply not_collinear_of_orient_ne
    intro hz
    rw [hz, mul_zero] at hs
    exact lt_irrefl 0 hs
  have hZ_int : ∀ x ∈ Z, ∀ i, ∃ k : ℤ, x i = k := by
    intro x hx i
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨⌊(N : ℝ) * a i⌋, ?_⟩
    rfl
  refine ⟨Z, Finset.card_image_of_injOn hg_inj, hZ_gp, hZ_int, f, hf_inj,
    fun z hz => (hf_mem z hz).1, ?_⟩
  intro U hU hcard hU_conv
  obtain ⟨w₁, w₂, w₃, w₄, h12, h13, h14, h23, h24, h34, rfl⟩ := Finset.card_eq_four.mp hcard
  have hw₁ : w₁ ∈ Z := hU (by simp)
  have hw₂ : w₂ ∈ Z := hU (by simp)
  have hw₃ : w₃ ∈ Z := hU (by simp)
  have hw₄ : w₄ ∈ Z := hU (by simp)
  let a := f w₁
  let b := f w₂
  let c := f w₃
  let d := f w₄
  have ha : a ∈ S := (hf_mem w₁ hw₁).1
  have hb : b ∈ S := (hf_mem w₂ hw₂).1
  have hc : c ∈ S := (hf_mem w₃ hw₃).1
  have hd : d ∈ S := (hf_mem w₄ hw₄).1
  have hga : g a = w₁ := (hf_mem w₁ hw₁).2
  have hgb : g b = w₂ := (hf_mem w₂ hw₂).2
  have hgc : g c = w₃ := (hf_mem w₃ hw₃).2
  have hgd : g d = w₄ := (hf_mem w₄ hw₄).2
  have hab : a ≠ b := fun h => h12 (by rw [← hga, ← hgb, h])
  have hac : a ≠ c := fun h => h13 (by rw [← hga, ← hgc, h])
  have had : a ≠ d := fun h => h14 (by rw [← hga, ← hgd, h])
  have hbc : b ≠ c := fun h => h23 (by rw [← hgb, ← hgc, h])
  have hbd : b ≠ d := fun h => h24 (by rw [← hgb, ← hgd, h])
  have hcd : c ≠ d := fun h => h34 (by rw [← hgc, ← hgd, h])
  have hs123 : 0 < orient a b c * orient w₁ w₂ w₃ := by
    rw [← hga, ← hgb, ← hgc]; exact hg_sign ha hb hc hab hbc hac
  have hs124 : 0 < orient a b d * orient w₁ w₂ w₄ := by
    rw [← hga, ← hgb, ← hgd]; exact hg_sign ha hb hd hab hbd had
  have hs134 : 0 < orient a c d * orient w₁ w₃ w₄ := by
    rw [← hga, ← hgc, ← hgd]; exact hg_sign ha hc hd hac hcd had
  have hs234 : 0 < orient b c d * orient w₂ w₃ w₄ := by
    rw [← hgb, ← hgc, ← hgd]; exact hg_sign hb hc hd hbc hcd hbd
  have ho123 : orient w₁ w₂ w₃ ≠ 0 := fun h => by rw [h, mul_zero] at hs123; exact lt_irrefl 0 hs123
  have ho124 : orient w₁ w₂ w₄ ≠ 0 := fun h => by rw [h, mul_zero] at hs124; exact lt_irrefl 0 hs124
  have ho134 : orient w₁ w₃ w₄ ≠ 0 := fun h => by rw [h, mul_zero] at hs134; exact lt_irrefl 0 hs134
  have ho234 : orient w₂ w₃ w₄ ≠ 0 := fun h => by rw [h, mul_zero] at hs234; exact lt_irrefl 0 hs234
  have hqw : 0 < quad w₁ w₂ w₃ w₄ :=
    quad_pos_of_convex_four h12 h13 h14 h23 h24 h34 ho123 ho124 ho134 ho234 hU_conv
  have hprod4 : 0 < quad a b c d * quad w₁ w₂ w₃ w₄ := by
    have hp := mul_pos (mul_pos (mul_pos hs123 hs124) hs134) hs234
    have heq : (orient a b c * orient w₁ w₂ w₃) * (orient a b d * orient w₁ w₂ w₄) *
        (orient a c d * orient w₁ w₃ w₄) * (orient b c d * orient w₂ w₃ w₄) =
        quad a b c d * quad w₁ w₂ w₃ w₄ := by
      dsimp only [quad]
      ring
    rwa [heq] at hp
  have hqa : 0 < quad a b c d := by
    by_contra hle
    have : quad a b c d * quad w₁ w₂ w₃ w₄ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hle) hqw.le
    linarith
  have himg : ({w₁, w₂, w₃, w₄} : Finset Plane).image f = {a, b, c, d} := by
    simp [a, b, c, d]
  rw [himg]
  exact OMA.R_opg_erdos_szekeres_conjecture_R2.convex_four hO_def hQ_def hqa

end OMA.P_opg_erdos_szekeres_conjecture_R2_H1

theorem OMA.solution : OMA.R_opg_erdos_szekeres_conjecture_R2.H1 :=
  OMA.P_opg_erdos_szekeres_conjecture_R2_H1.h1_proof
