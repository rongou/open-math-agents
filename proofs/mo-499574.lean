import OMAStatements.S_mo_499574

/-
Crux. For every k : HNNGroup,
  flow false (k * x⁻¹) + flow true (k * y⁻¹) =
    flow false k + flow true k.

The two flows are supported on the binary tree rooted at the group identity,
with children obtained by right multiplication by x and y. The two outgoing
values at the root are 1 and -1. Each other vertex sends half its incoming
value to each child. A rational affine action distinguishes the tree vertices.
-/

open OMA.S_mo_499574

private def halve : Equiv.Perm ℚ where
  toFun q := q / 2
  invFun q := 2 * q
  left_inv q := by ring
  right_inv q := by ring

private def shift : Equiv.Perm ℚ where
  toFun q := q + 1
  invFun q := q - 1
  left_inv q := by ring
  right_inv q := by ring

private def action : HNNGroup →* Equiv.Perm ℚ :=
  FreeGroup.lift fun i => if i = 0 then halve else shift

private def code (g : HNNGroup) : ℚ := action g⁻¹ 1

private theorem action_x : action x = halve := by
  simp [action, x]

private theorem action_t : action stableLetter = shift := by
  have h : (1 : Fin 2) ≠ 0 := by decide
  simp [action, stableLetter, h]

private theorem code_x (g : HNNGroup) : code (g * x) = 2 * code g := by
  simp only [code, mul_inv_rev, map_mul, Equiv.Perm.mul_apply, map_inv, action_x]
  rfl

private theorem code_y (g : HNNGroup) : code (g * y) = 2 * code g + 1 := by
  simp only [y, code, mul_inv_rev, inv_inv, map_mul, Equiv.Perm.mul_apply, map_inv,
    action_x, action_t]
  change 2 * ((action g)⁻¹ 1 + 1) - 1 = 2 * (action g)⁻¹ 1 + 1
  ring

private def vertex : ℕ → HNNGroup
  | 0 => 1
  | n + 1 => vertex (n / 2) * (if n % 2 = 0 then x else y)
termination_by n => n
decreasing_by omega

private theorem vertex_left (n : ℕ) : vertex (2 * n + 1) = vertex n * x := by
  rw [vertex]
  have hd : 2 * n / 2 = n := by omega
  have hm : 2 * n % 2 = 0 := by omega
  rw [hd, if_pos hm]

private theorem vertex_right (n : ℕ) : vertex (2 * n + 2) = vertex n * y := by
  change vertex ((2 * n + 1) + 1) = _
  rw [vertex]
  have hd : (2 * n + 1) / 2 = n := by omega
  have hm : (2 * n + 1) % 2 ≠ 0 := by omega
  rw [hd, if_neg hm]

private theorem code_vertex (n : ℕ) : code (vertex n) = (n : ℚ) + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [vertex, code]
    | succ n =>
      have hd : n / 2 < n + 1 := by omega
      rw [vertex]
      split_ifs with hp
      · rw [code_x, ih _ hd]
        push_cast
        have hn : 2 * (n / 2) = n := by omega
        have hq : (2 : ℚ) * (↑(n / 2) : ℚ) = (n : ℚ) := by exact_mod_cast hn
        linarith
      · rw [code_y, ih _ hd]
        push_cast
        have hn : 2 * (n / 2) + 1 = n := by omega
        have hq : (2 : ℚ) * (↑(n / 2) : ℚ) + 1 = (n : ℚ) := by exact_mod_cast hn
        linarith

private theorem vertex_injective : Function.Injective vertex := by
  intro n m h
  have hc := congrArg code h
  rw [code_vertex, code_vertex, add_left_inj] at hc
  exact_mod_cast hc

private noncomputable def coefficient (b : Bool) : ℕ → ℂ
  | 0 => if b then -1 else 1
  | n + 1 => coefficient (n % 2 != 0) (n / 2) / 2
termination_by n => n
decreasing_by omega

private theorem coefficient_left (b : Bool) (n : ℕ) :
    coefficient b (2 * n + 1) = coefficient false n / 2 := by
  rw [coefficient]
  have hd : 2 * n / 2 = n := by omega
  have hm : 2 * n % 2 = 0 := by omega
  simp [hd, hm]

private theorem coefficient_right (b : Bool) (n : ℕ) :
    coefficient b (2 * n + 2) = coefficient true n / 2 := by
  change coefficient b ((2 * n + 1) + 1) = _
  rw [coefficient]
  have hd : (2 * n + 1) / 2 = n := by omega
  have hm : (2 * n + 1) % 2 = 1 := by omega
  simp [hd, hm]

private theorem coefficient_bound (n : ℕ) (b : Bool) :
    ‖coefficient b n‖ ≤ 2 / ((n : ℝ) + 2) := by
  induction n using Nat.strong_induction_on generalizing b with
  | h n ih =>
    cases n with
    | zero => cases b <;> norm_num [coefficient]
    | succ n =>
      have hd : n / 2 < n + 1 := by omega
      have hm : ((n + 1 : ℕ) : ℝ) ≤ 2 * (↑(n / 2) : ℝ) + 2 := by
        exact_mod_cast (show n + 1 ≤ 2 * (n / 2) + 2 by omega)
      rw [coefficient, norm_div, Complex.norm_ofNat]
      calc
        _ ≤ (2 / ((↑(n / 2) : ℝ) + 2)) / 2 := by
          exact div_le_div_of_nonneg_right (ih _ hd _) (by positivity)
        _ = 1 / ((↑(n / 2) : ℝ) + 2) := by ring
        _ ≤ _ := by
          apply (div_le_div_iff₀ (by positivity) (by positivity)).2
          linarith

private theorem coefficient_summable (b : Bool) :
    Summable (fun n : ℕ => ‖coefficient b n‖ ^ 2) := by
  have hp : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by decide)
  have hs : Summable (fun n : ℕ => (((n : ℝ) + 2) ^ 2)⁻¹) := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using (summable_nat_add_iff 2).2 hp
  refine (hs.mul_left 4).of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_)
  calc
    ‖coefficient b n‖ ^ 2 ≤ (2 / ((n : ℝ) + 2)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (coefficient_bound n b) _
    _ = 4 * ((((n : ℝ) + 2) ^ 2)⁻¹) := by
      rw [div_pow, div_eq_mul_inv]
      norm_num

private noncomputable def flow (b : Bool) : HNNGroup → ℂ :=
  Function.extend vertex (coefficient b) 0

private theorem flow_on (b : Bool) (n : ℕ) :
    flow b (vertex n) = coefficient b n :=
  vertex_injective.extend_apply (coefficient b) 0 n

private theorem flow_off (b : Bool) {k : HNNGroup} (hk : k ∉ Set.range vertex) :
    flow b k = 0 :=
  Function.extend_apply' (f := vertex) (coefficient b) (fun _ => 0) k hk

private theorem flow_summable (b : Bool) : SquareSummable (flow b) := by
  unfold SquareSummable
  apply (vertex_injective.summable_iff (fun k hk => ?_)).mp
  · exact (summable_congr (fun n => by simp only [Function.comp_apply, flow_on])).mpr
      (coefficient_summable b)
  · simp [flow_off b hk]

private theorem flow_translate_off (b : Bool) (a : HNNGroup) {k : HNNGroup}
    (hk : ¬ ∃ n, vertex n * a = k) : flow b (k * a⁻¹) = 0 := by
  apply flow_off
  rintro ⟨n, hn⟩
  exact hk ⟨n, by rw [hn, inv_mul_cancel_right]⟩

private theorem flow_balance (k : HNNGroup) :
    flow false (k * x⁻¹) + flow true (k * y⁻¹) =
      flow false k + flow true k := by
  by_cases hk : k ∈ Set.range vertex
  · obtain ⟨n, rfl⟩ := hk
    have hn : n = 0 ∨ (∃ j, n = 2 * j + 1) ∨ (∃ j, n = 2 * j + 2) := by
      cases n with
      | zero => exact Or.inl rfl
      | succ n =>
        by_cases he : n % 2 = 0
        · exact Or.inr (Or.inl ⟨n / 2, by omega⟩)
        · exact Or.inr (Or.inr ⟨n / 2, by omega⟩)
    rcases hn with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have hx : ¬ ∃ j, vertex j * x = vertex 0 := by
        rintro ⟨j, hj⟩
        rw [← vertex_left] at hj
        have hn := vertex_injective hj
        omega
      have hy : ¬ ∃ j, vertex j * y = vertex 0 := by
        rintro ⟨j, hj⟩
        rw [← vertex_right] at hj
        have hn := vertex_injective hj
        omega
      rw [flow_translate_off false x hx, flow_translate_off true y hy]
      norm_num [flow_on, coefficient]
    · have hx : vertex (2 * j + 1) * x⁻¹ = vertex j := by
        rw [vertex_left, mul_inv_cancel_right]
      have hy : ¬ ∃ i, vertex i * y = vertex (2 * j + 1) := by
        rintro ⟨i, hi⟩
        rw [← vertex_right] at hi
        have he := vertex_injective hi
        omega
      simp only [hx, flow_translate_off true y hy, flow_on, coefficient_left]
      ring
    · have hx : ¬ ∃ i, vertex i * x = vertex (2 * j + 2) := by
        rintro ⟨i, hi⟩
        rw [← vertex_left] at hi
        have he := vertex_injective hi
        omega
      have hy : vertex (2 * j + 2) * y⁻¹ = vertex j := by
        rw [vertex_right, mul_inv_cancel_right]
      simp only [flow_translate_off false x hx, hy, flow_on, coefficient_right]
      ring
  · have hx : ¬ ∃ n, vertex n * x = k := by
      rintro ⟨n, hn⟩
      exact hk ⟨2 * n + 1, (vertex_left n).trans hn⟩
    have hy : ¬ ∃ n, vertex n * y = k := by
      rintro ⟨n, hn⟩
      exact hk ⟨2 * n + 2, (vertex_right n).trans hn⟩
    simp only [flow_off _ hk, flow_translate_off false x hx, flow_translate_off true y hy]

private theorem flow_cycle : EdgeCycle (flow false) (flow true) := by
  refine ⟨flow_summable false, flow_summable true, ?_⟩
  funext k
  change flow false (k * x⁻¹) - flow false k +
    (flow true (k * y⁻¹) - flow true k) = 0
  linear_combination flow_balance k

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_499574.main) := by
  intro h
  have hm := h (flow false) (flow true) flow_cycle
  have hu := congrFun (congrArg Prod.fst hm) (vertex 0)
  change flow false (vertex 0) = 0 at hu
  rw [flow_on] at hu
  norm_num [coefficient] at hu
