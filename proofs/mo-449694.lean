import OMAStatements.S_mo_449694
import Mathlib

-- Problem: mo-449694
-- Upstream: https://mathoverflow.net/questions/449694
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_449694

open OMA.S_mo_449694
open scoped BigOperators

private theorem sum_path_list {E A : Type*} [DecidableEq E] [AddCommMonoid A]
    (l : List E) (h : l.Nodup) (g : E → A) :
    (∑ e ∈ l.toFinset, g e) = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp h
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using ha), ih hl]
    rfl

private theorem path_telescopes {S : Type*} (f : S → ℝ) (l : List (S × S))
    (x y : S) (h : IsPath x y l) :
    (l.map (fun e => f e.1 - f e.2)).sum = f x - f y := by
  induction l generalizing x with
  | nil =>
    change x = y at h
    subst y
    simp
  | cons e l ih =>
    obtain ⟨u, v⟩ := e
    change u = x ∧ IsPath v y l at h
    obtain ⟨rfl, hp⟩ := h
    simp only [List.map_cons, List.sum_cons]
    rw [ih v hp]
    ring

open Classical in
private theorem path_cauchy {S : Type*} (w : S × S → ENNReal)
    (hw : ∀ e, 0 < w e ∧ w e ≠ ⊤) (f : S → ℝ) (x y : S)
    (l : List (S × S)) (hp : IsPath x y l) (hn : l.Nodup) :
    ENNReal.ofReal ((f x - f y) ^ 2) ≤
      pathWeight w l * ∑' e : S × S,
        if e ∈ l then ENNReal.ofReal ((f e.1 - f e.2) ^ 2) / w e else 0 := by
  classical
  let d : S × S → ℝ := fun e => f e.1 - f e.2
  have hwpos (e : S × S) : 0 < (w e).toReal :=
    ENNReal.toReal_pos (hw e).1.ne' (hw e).2
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul l.toFinset
    (r := d) (f := fun e => (w e).toReal) (g := fun e => d e ^ 2 / (w e).toReal)
    (fun e _ => (hwpos e).le) (fun e _ => div_nonneg (sq_nonneg _) (hwpos e).le)
    (fun e _ => by rw [mul_div_cancel₀ _ (hwpos e).ne'] )
  rw [sum_path_list l hn d, path_telescopes f l x y hp] at hc
  have hh := ENNReal.ofReal_le_ofReal hc
  rw [ENNReal.ofReal_mul (Finset.sum_nonneg fun e _ => (hwpos e).le),
    ENNReal.ofReal_sum_of_nonneg (fun e _ => (hwpos e).le),
    ENNReal.ofReal_sum_of_nonneg (fun e _ => div_nonneg (sq_nonneg _) (hwpos e).le)] at hh
  simp_rw [ENNReal.ofReal_div_of_pos (hwpos _), ENNReal.ofReal_toReal (hw _).2] at hh
  rw [sum_path_list l hn w] at hh
  change _ ≤ pathWeight w l * _ at hh
  rw [sum_eq_tsum_indicator (fun e : S × S => ENNReal.ofReal (d e ^ 2) / w e) l.toFinset] at hh
  simpa only [Set.indicator, Finset.mem_coe, List.mem_toFinset, d] using hh

private theorem canonical_bound (S : Type) (π : S → ENNReal) (c : S × S → ENNReal)
    (γ : S → S → List (S × S)) (w : S × S → ENNReal) (C : ENNReal)
    (hγ : ∀ x y, IsPath x y (γ x y) ∧ (γ x y).Nodup)
    (hw : ∀ e, 0 < w e ∧ w e ≠ ⊤)
    (hC : ∀ e, weightedCongestion π γ w e ≤ C * w e * c e)
    (f : S → ℝ) : varianceSum π f ≤ C * dirichletSum c f := by
  classical
  let D : S × S → ENNReal := fun e => ENNReal.ofReal ((f e.1 - f e.2) ^ 2)
  let A : (S × S) → (S × S) → ENNReal := fun p e =>
    if e ∈ γ p.1 p.2 then π p.1 * π p.2 * pathWeight w (γ p.1 p.2) else 0
  have hsum (e : S × S) : (∑' p, A p e) = weightedCongestion π γ w e :=
    ENNReal.tsum_prod'
  unfold varianceSum dirichletSum
  rw [← ENNReal.tsum_prod, ← ENNReal.tsum_prod]
  change (∑' p : S × S, π p.1 * π p.2 * D p) ≤ C * ∑' e : S × S, c e * D e
  calc
    _ ≤ ∑' p, ∑' e, A p e * (D e / w e) := by
      apply ENNReal.tsum_le_tsum
      intro p
      have hp := path_cauchy w hw f p.1 p.2 _ (hγ p.1 p.2).1 (hγ p.1 p.2).2
      change D p ≤ _ at hp
      refine (mul_le_mul_right hp _).trans_eq ?_
      rw [← mul_assoc, ← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro e
      by_cases he : e ∈ γ p.1 p.2 <;> simp [A, D, he, mul_assoc]
    _ = ∑' e, weightedCongestion π γ w e * (D e / w e) := by
      rw [ENNReal.tsum_comm]
      simp_rw [ENNReal.tsum_mul_right, hsum]
    _ ≤ C * ∑' e, c e * D e := by
      rw [← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro e
      refine (mul_le_mul_left (hC e) _).trans_eq ?_
      calc
        _ = (C * c e) * (w e * (D e / w e)) := by ac_rfl
        _ = _ := by rw [ENNReal.mul_div_cancel (hw e).1.ne' (hw e).2, mul_assoc]

private theorem ascending_path (n x : ℕ) :
    IsPath x (x + n) ((List.range n).map (fun i => (x + i, x + i + 1))) := by
  induction n generalizing x with
  | zero => simp [IsPath]
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have hshift : (fun i : ℕ => (x + i.succ, x + i.succ + 1)) =
        fun i => (x + 1 + i, x + 1 + i + 1) := by
      funext i
      congr 1 <;> omega
    have hend : x + (n + 1) = x + 1 + n := by omega
    simp only [Function.comp_def, Nat.add_zero, IsPath, true_and, hshift, hend]
    exact ih (x + 1)

private theorem descending_path (n x : ℕ) (h : n ≤ x) :
    IsPath x (x - n) ((List.range n).map (fun i => (x - i, x - i - 1))) := by
  induction n generalizing x with
  | zero => simp [IsPath]
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have hshift : (fun i : ℕ => (x - i.succ, x - i.succ - 1)) =
        fun i => (x - 1 - i, x - 1 - i - 1) := by
      funext i
      congr 1 <;> omega
    have hend : x - (n + 1) = x - 1 - n := by omega
    simp only [Function.comp_def, Nat.sub_zero, IsPath, true_and, hshift, hend]
    exact ih (x - 1) (by omega)

private theorem geodesic_path (x y : ℕ) :
    IsPath x y (natGeodesic x y) ∧ (natGeodesic x y).Nodup := by
  unfold natGeodesic
  split_ifs with h
  · constructor
    · simpa [Nat.add_sub_of_le h] using ascending_path (y - x) x
    · apply List.nodup_range.map_on
      intro i _ j _ hij
      have hh := congrArg Prod.fst hij
      dsimp at hh
      omega
  · constructor
    · have hend : x - (x - y) = y := by omega
      simpa [hend] using descending_path (x - y) x (by omega)
    · apply List.nodup_range.map_on
      intro i hi j hj hij
      have hh := congrArg Prod.fst hij
      dsimp at hh
      simp only [List.mem_range] at hi hj
      omega

private theorem ascending_weight (n x : ℕ) :
    pathWeight mm1Weight ((List.range n).map (fun i => (x + i, x + i + 1))) ≤
      (2 : ENNReal) ^ (x + n) := by
  induction n with
  | zero => simp [pathWeight]
  | succ n ih =>
    simp only [pathWeight, List.range_succ, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, add_zero, mm1Weight,
      min_eq_left (Nat.le_succ _)] at ih ⊢
    rw [← Nat.add_assoc, pow_succ, mul_two]
    exact add_le_add_left ih _

private theorem descending_weight (n x : ℕ) (h : n ≤ x) :
    pathWeight mm1Weight ((List.range n).map (fun i => (x - i, x - i - 1))) ≤
      (2 : ENNReal) ^ x := by
  induction n generalizing x with
  | zero => simp [pathWeight]
  | succ n ih =>
    have hshift : (fun i : ℕ => (x - i.succ, x - i.succ - 1)) =
        fun i => (x - 1 - i, x - 1 - i - 1) := by
      funext i
      congr 1 <;> omega
    simp only [List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def,
      hshift, Nat.sub_zero]
    change mm1Weight (x, x - 1) + _ ≤ _
    have hpred : x = (x - 1) + 1 := by omega
    calc
      _ ≤ (2 : ENNReal) ^ (x - 1) + (2 : ENNReal) ^ (x - 1) := by
        have hmin : min x (x - 1) = x - 1 := min_eq_right (by omega)
        rw [mm1Weight, hmin]
        exact add_le_add_right (ih (x - 1) (by omega)) _
      _ = _ := by
        rw [← mul_two, ← pow_succ, ← hpred]

private theorem geodesic_weight (x y : ℕ) :
    pathWeight mm1Weight (natGeodesic x y) ≤ (2 : ENNReal) ^ max x y := by
  unfold natGeodesic
  split_ifs with h
  · simpa [max_eq_right h, Nat.add_sub_of_le h] using ascending_weight (y - x) x
  · simpa [max_eq_left (by omega : y ≤ x)] using descending_weight (x - y) x (by omega)

private theorem geodesic_mem {x y u v : ℕ} (h : (u, v) ∈ natGeodesic x y) :
    (v = u + 1 ∧ x ≤ u ∧ u < y) ∨ (u = v + 1 ∧ y ≤ v ∧ v < x) := by
  unfold natGeodesic at h
  split_ifs at h with hl
  · obtain ⟨i, hi, he⟩ := List.mem_map.mp h
    simp only [List.mem_range] at hi
    have hu := congrArg Prod.fst he
    have hv := congrArg Prod.snd he
    dsimp at hu hv
    exact Or.inl ⟨by omega, by omega, by omega⟩
  · obtain ⟨i, hi, he⟩ := List.mem_map.mp h
    simp only [List.mem_range] at hi
    have hu := congrArg Prod.fst he
    have hv := congrArg Prod.snd he
    dsimp at hu hv
    exact Or.inr ⟨by omega, by omega, by omega⟩

private theorem quarter_mul_two : (1 / 4 : ENNReal) * 2 = (2 : ENNReal)⁻¹ := by
  have h : (1 / 4 : NNReal) * 2 = (2 : NNReal)⁻¹ := by norm_num
  simpa only [ENNReal.coe_mul, ENNReal.coe_div (by norm_num : (4 : NNReal) ≠ 0),
    ENNReal.coe_inv (by norm_num : (2 : NNReal) ≠ 0), ENNReal.coe_one, ENNReal.coe_ofNat]
    using congrArg (fun r : NNReal => (r : ENNReal)) h

private theorem three_quarters : (1 : ENNReal) - 1 / 4 = 3 / 4 := by
  have h : (1 : NNReal) - 1 / 4 = 3 / 4 := by
    apply tsub_eq_of_eq_add
    norm_num
  simpa only [ENNReal.coe_sub, ENNReal.coe_div (by norm_num : (4 : NNReal) ≠ 0),
    ENNReal.coe_one, ENNReal.coe_ofNat]
    using congrArg (fun r : NNReal => (r : ENNReal)) h

private theorem pi_total : (∑' n : ℕ, mm1Pi n) = 1 := by
  simp only [mm1Pi, ENNReal.tsum_mul_left, ENNReal.tsum_geometric, three_quarters]
  exact ENNReal.mul_inv_cancel (ENNReal.div_pos (by simp) (by simp)).ne'
    (ENNReal.div_ne_top (by simp) (by simp))

private theorem cond_symmetric (u v : ℕ) : mm1Cond (u, v) = mm1Cond (v, u) := by
  by_cases hu : v = u + 1
  · have hv : u ≠ v + 1 := by omega
    simp only [mm1Cond, if_pos hu, if_neg hv]
  · simp [mm1Cond, hu]

private noncomputable def tailTerm (k n : ℕ) : ENNReal :=
  if k < n then mm1Pi n * 2 ^ n else 0

private theorem tail_total (k : ℕ) :
    (∑' n, tailTerm k n) = (3 / 4 : ENNReal) * (2⁻¹ : ENNReal) ^ k := by
  let e : ℕ ≃ {n : ℕ // k < n} :=
    { toFun := fun i => ⟨k + 1 + i, by omega⟩
      invFun := fun n => n.val - (k + 1)
      left_inv := fun i => by simp
      right_inv := fun n => Subtype.ext (by have := n.property; dsimp; omega) }
  calc
    (∑' n, tailTerm k n) =
        ∑' n : ℕ, {n : ℕ | k < n}.indicator (fun n => mm1Pi n * 2 ^ n) n := by
      apply tsum_congr
      intro n
      by_cases hn : k < n <;> simp [tailTerm, Set.indicator, hn]
    _ = ∑' n : {n : ℕ // k < n}, mm1Pi n.val * 2 ^ n.val :=
      (tsum_subtype {n : ℕ | k < n} (fun n => mm1Pi n * 2 ^ n)).symm
    _ = ∑' i : ℕ, mm1Pi (k + 1 + i) * 2 ^ (k + 1 + i) :=
      (e.tsum_eq (fun n => mm1Pi n.val * 2 ^ n.val)).symm
    _ = ∑' i : ℕ, ((3 / 4 : ENNReal) * (2⁻¹ : ENNReal) ^ k * 2⁻¹) *
        (2⁻¹ : ENNReal) ^ i := by
      apply tsum_congr
      intro i
      rw [mm1Pi, mul_assoc, ← mul_pow, quarter_mul_two, pow_add, pow_succ]
      simp only [mul_assoc]
    _ = _ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, mul_assoc,
        ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]

private theorem weighted_edge (u v : ℕ) :
    weightedCongestion mm1Pi natGeodesic mm1Weight (u, v) ≤
      (3 / 4 : ENNReal) * mm1Weight (u, v) * mm1Cond (u, v) := by
  classical
  by_cases huv : v = u + 1
  · subst v
    have hmin : min u (u + 1) = u := min_eq_left (by omega)
    simp only [mm1Cond, mm1Weight, hmin, ite_true]
    rw [mul_assoc, ← mul_pow, mul_comm (2 : ENNReal), quarter_mul_two]
    unfold weightedCongestion
    calc
      _ ≤ ∑' x : ℕ, ∑' y : ℕ, mm1Pi x * tailTerm u y := by
        apply ENNReal.tsum_le_tsum
        intro x
        apply ENNReal.tsum_le_tsum
        intro y
        by_cases he : (u, u + 1) ∈ natGeodesic x y
        · rcases geodesic_mem he with h | h
          · have hxy : x ≤ y := by omega
            simpa [he, tailTerm, h.2.2, mul_assoc] using
              (mul_le_mul_right
                (by simpa [max_eq_right hxy] using geodesic_weight x y)
                (mm1Pi x * mm1Pi y))
          · omega
        · simp [he]
      _ = _ := by
        simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, pi_total, one_mul, tail_total]
  · by_cases hvu : u = v + 1
    · subst u
      have hmin : min (v + 1) v = v := min_eq_right (by omega)
      simp only [mm1Cond, mm1Weight, huv, if_false, ite_true, hmin]
      rw [mul_assoc, ← mul_pow, mul_comm (2 : ENNReal), quarter_mul_two]
      unfold weightedCongestion
      calc
        _ ≤ ∑' x : ℕ, ∑' y : ℕ, tailTerm v x * mm1Pi y := by
          apply ENNReal.tsum_le_tsum
          intro x
          apply ENNReal.tsum_le_tsum
          intro y
          by_cases he : (v + 1, v) ∈ natGeodesic x y
          · rcases geodesic_mem he with h | h
            · omega
            · have hyx : y ≤ x := by omega
              simp only [if_pos he, tailTerm, if_pos h.2.2]
              calc
                _ ≤ (mm1Pi x * mm1Pi y) * 2 ^ x := by
                  exact mul_le_mul_right
                    (by simpa [max_eq_left hyx] using geodesic_weight x y) _
                _ = _ := mul_right_comm _ _ _
          · simp [he]
        _ = _ := by
          simp_rw [ENNReal.tsum_mul_left, pi_total, mul_one, tail_total]
    · have hmem (x y : ℕ) : (u, v) ∉ natGeodesic x y := by
        intro h
        rcases geodesic_mem h with h | h
        · exact huv h.1
        · exact hvu h.1
      simp [weightedCongestion, hmem]

private theorem unweighted_unbounded (C : ENNReal) (hC : C ≠ ⊤) :
    ∃ k : ℕ, C * mm1Cond (k, k + 1) <
      weightedCongestion mm1Pi natGeodesic (fun _ => 1) (k, k + 1) := by
  classical
  let b : ENNReal := mm1Pi 0 * ((3 / 4 : ENNReal) * (1 / 4))
  have hb₀ : b ≠ 0 := by
    simp [b, mm1Pi]
  have hbtop : b ≠ ⊤ := by
    have hthree : (3 / 4 : ENNReal) ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
    have hquarter : (1 / 4 : ENNReal) ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
    exact ENNReal.mul_ne_top (by simpa only [mm1Pi, pow_zero, mul_one] using hthree)
      (ENNReal.mul_ne_top hthree hquarter)
  obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top hC hb₀)
  have hk' : C < (k : ENNReal) * b := (ENNReal.div_lt_iff (Or.inl hb₀) (Or.inl hbtop)).mp hk
  let q : ENNReal := (1 / 4 : ENNReal) ^ k
  have hq₀ : q ≠ 0 := (ENNReal.pow_pos (ENNReal.div_pos (by simp) (by simp)) _).ne'
  have hqtop : q ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.div_ne_top (by simp) (by simp))
  have hpath : natGeodesic 0 (k + 1) =
      (List.range (k + 1)).map (fun i => (i, i + 1)) := by
    simp [natGeodesic]
  have hmem : (k, k + 1) ∈ natGeodesic 0 (k + 1) := by
    rw [hpath]
    exact List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩
  have hweight : pathWeight (fun _ => (1 : ENNReal)) (natGeodesic 0 (k + 1)) =
      (↑(k + 1) : ENNReal) := by
    rw [hpath]
    unfold pathWeight
    change (List.map (Function.const (ℕ × ℕ) (1 : ENNReal)) _).sum = _
    rw [List.map_const, List.sum_replicate, nsmul_one, List.length_map, List.length_range]
  refine ⟨k, ?_⟩
  calc
    C * mm1Cond (k, k + 1) = q * C := by simp [mm1Cond, q, mul_comm]
    _ < q * ((k : ENNReal) * b) := ENNReal.mul_lt_mul_right hq₀ hqtop hk'
    _ ≤ mm1Pi 0 * mm1Pi (k + 1) * pathWeight (fun _ => 1) (natGeodesic 0 (k + 1)) := by
      rw [hweight]
      have hmass : mm1Pi 0 * mm1Pi (k + 1) = q * b := by
        simp only [b, mm1Pi, q, pow_succ, pow_zero, mul_one]
        ac_rfl
      rw [hmass, ← mul_assoc, mul_right_comm q]
      gcongr
      exact_mod_cast Nat.le_succ k
    _ ≤ _ := by
      unfold weightedCongestion
      refine le_trans ?_ (ENNReal.le_tsum (0 : ℕ))
      refine le_trans ?_ (ENNReal.le_tsum (k + 1))
      rw [if_pos hmem]

end OMA.Aux_mo_449694

theorem OMA.solution : type_of% @OMA.S_mo_449694.main := by
  open OMA.S_mo_449694 OMA.Aux_mo_449694 in
  refine ⟨canonical_bound, ⟨pi_total, cond_symmetric⟩, unweighted_unbounded, ?_⟩
  have hc : ∀ e : ℕ × ℕ, weightedCongestion mm1Pi natGeodesic mm1Weight e ≤
      (3 / 4 : ENNReal) * mm1Weight e * mm1Cond e := fun e => weighted_edge e.1 e.2
  exact ⟨hc, canonical_bound ℕ mm1Pi mm1Cond natGeodesic mm1Weight (3 / 4)
    geodesic_path (fun e => ⟨ENNReal.pow_pos (by simp) _,
      ENNReal.pow_ne_top (by simp)⟩) hc⟩
