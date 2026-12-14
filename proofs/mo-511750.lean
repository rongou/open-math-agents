/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Jacek Cyranka (upstream commit 0ece9af4c571a26a4be466c8ffb3df466d3ffd8a).
Proof from @dzako (PR #158823, commit cb3cc9114c67e30857d4e0f9f918945ed9a4b312).
Source: https://github.com/lefttosolve2/open-math-agents/blob/cb3cc9114c67e30857d4e0f9f918945ed9a4b312/proofs/mo-511750.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_511750

/-!
# Proof of MathOverflow 511750

For any `A ⊆ ℝ` with two distinct elements `x ≠ y`, choosing `a : ℕ → {x, y}` i.i.d. uniformly
produces a bad sequence almost surely (and in particular there exists a bad sequence in `A`).
-/

open OMA.S_mo_511750
open Filter MeasureTheory Topology
open scoped ENNReal Classical

namespace MO511750Proof

/-! ## Section 1: Deterministic prefix, linear-algebra, and counting lemmas -/

private def sq (n : ℕ) : ℕ := n * n

private lemma sq_mono : Monotone sq := fun _ _ h => Nat.mul_le_mul h h

private lemma le_sq (n : ℕ) : n ≤ sq n := by
  dsimp [sq]; exact Nat.le_mul_self n

private lemma sq_iterate_mono (s : ℕ) : Monotone (sq^[s]) :=
  sq_mono.iterate s

private lemma prefix_step {a b : ℕ → ℝ} {n : ℕ}
    (h : ∀ j < n * n, a j = b j) : ∀ k < n, detSeq a k = detSeq b k := by
  intro k hk
  apply congrArg Matrix.det
  ext i j
  apply h
  calc
    i.val * (k + 1) + j.val < (i.val + 1) * (k + 1) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    _ ≤ n * n := Nat.mul_le_mul (by omega) (by omega)

private lemma prefix_iterate (s n : ℕ) {a b : ℕ → ℝ}
    (h : ∀ j < sq^[s] n, a j = b j) :
    ∀ k < n, detSeq^[s] a k = detSeq^[s] b k := by
  induction s generalizing n with
  | zero => exact h
  | succ s ih =>
    simp only [Function.iterate_succ_apply']
    rw [Function.iterate_succ_apply] at h
    exact prefix_step (ih (sq n) h)

/-- At most dim(E) observations of a linear functional are free. Every other
    observation is determined by the strictly earlier observations. -/
private lemma determined_coordinates {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (v : ℕ → E) (n : ℕ) :
    ∃ free ⊆ Finset.range n, free.card ≤ Module.finrank ℝ E ∧
      ∀ j < n, j ∉ free → ∀ f g : E →ₗ[ℝ] ℝ,
        (∀ i < j, f (v i) = g (v i)) → f (v j) = g (v j) := by
  classical
  let S (k : ℕ) := Submodule.span ℝ (v '' Set.Iio k)
  let r (k : ℕ) := Module.finrank ℝ (S k)
  have hS : Monotone S := fun _ _ h =>
    Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio h))
  have hr : Monotone r := fun _ _ h => Submodule.finrank_mono (hS h)
  let free (k : ℕ) := (Finset.range k).filter (fun j => r j < r (j + 1))
  have hc (k : ℕ) : (free k).card ≤ r k := by
    induction k with
    | zero => simp [free]
    | succ k ih =>
      have hnew : k ∉ free k := by simp [free]
      by_cases h : r k < r (k + 1)
      · have hset : free (k + 1) = insert k (free k) := by
          simp [free, Finset.range_add_one, Finset.filter_insert, h]
        rw [hset, Finset.card_insert_of_notMem hnew]
        omega
      · have hset : free (k + 1) = free k := by
          simp [free, Finset.range_add_one, Finset.filter_insert, h]
        exact hset ▸ ih.trans (hr (Nat.le_succ _))
  refine ⟨free n, Finset.filter_subset .., (hc _).trans (Submodule.finrank_le _), ?_⟩
  intro j hj hfree f g hfg
  have hdim : r (j + 1) ≤ r j := by
    apply le_of_not_gt
    exact fun h => hfree (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, h⟩)
  have heq := Submodule.eq_of_le_of_finrank_le (hS (Nat.le_succ j)) hdim
  have hvj : v j ∈ S (j + 1) := Submodule.subset_span ⟨j, Nat.lt_succ_self _, rfl⟩
  rw [← heq] at hvj
  apply LinearMap.eqOn_span (s := v '' Set.Iio j) _ hvj
  rintro _ ⟨i, hi, rfl⟩
  exact hfg _ hi

/-- A row in a fixed subspace is predictable at all but at most dim(W) columns. -/
private lemma subspace_coordinates {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) :
    ∃ free : Finset ℕ, free ⊆ Finset.range n ∧ free.card ≤ Module.finrank ℝ W ∧
      ∀ j : Fin n, j.val ∉ free →
        ∀ a ∈ W, ∀ b ∈ W, (∀ k < j, a k = b k) → a j = b j := by
  classical
  let v (j : ℕ) : Module.Dual ℝ W :=
    if h : j < n then (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) ⟨j, h⟩).comp W.subtype
    else 0
  obtain ⟨free, hsub, hcard, hfree⟩ := determined_coordinates v n
  refine ⟨free, hsub, ?_, ?_⟩
  · simpa only [Subspace.dual_finrank_eq] using hcard
  · intro j hj a ha b hb hab
    let f := Module.Dual.eval ℝ W ⟨a, ha⟩
    let g := Module.Dual.eval ℝ W ⟨b, hb⟩
    have h := hfree j j.isLt hj f g (by
      intro i hi
      have hin : i < n := hi.trans j.isLt
      simpa [f, g, v, hin, Module.Dual.eval_apply] using hab ⟨i, hin⟩ hi)
    simpa [f, g, v, j.isLt, Module.Dual.eval_apply] using h

private def forecast {Ω : Type*} (a : Ω → ℕ → ℝ) (s k : ℕ) (z : Ω → ℝ) : Prop :=
  ∀ ω ω', (∀ m < sq^[s] k, a ω m = a ω' m) → z ω = z ω'

private lemma earlier_forecast {Ω : Type*} (a : Ω → ℕ → ℝ)
    {i j k : ℕ} (hij : i < j) (hk : 2 ≤ k) :
    forecast a j k (fun ω => detSeq^[i] (a ω) k) := by
  intro ω ω' h
  have hkk : k + 1 ≤ sq k := by dsimp [sq]; nlinarith [Nat.mul_le_mul_left k hk]
  have hb : sq^[i] (k + 1) ≤ sq^[j] k := calc
    sq^[i] (k + 1) ≤ sq^[i] (sq k) := sq_mono.iterate _ hkk
    _ = sq^[i + 1] k := (Function.iterate_succ_apply ..).symm
    _ ≤ sq^[j] k := sq_mono.monotone_iterate_of_le_map (le_sq k) hij
  exact prefix_iterate i (k + 1) (fun m hm => h m (hm.trans_le hb)) k (by omega)

private lemma ae_bad_of_forecasts {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (a : Ω → ℕ → ℝ)
    (h : ∀ s > 0, ∀ z : ℕ → Ω → ℝ, (∀ᶠ k in atTop, forecast a s k (z k)) →
      Tendsto (fun k => μ {ω | detSeq^[s] (a ω) k = z k ω}) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, ¬ IsGood (a ω) := by
  have hne (i j : ℕ) (hij : i < j) : ∀ᵐ ω ∂μ, detSeq^[j] (a ω) ≠ detSeq^[i] (a ω) := by
    have ht := h j (by omega) (fun k ω => detSeq^[i] (a ω) k)
      ((eventually_ge_atTop 2).mono (fun _ hk => earlier_forecast a hij hk))
    rw [ae_iff]
    simp only [not_not]
    apply le_antisymm _ bot_le
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds ht
    intro k
    apply measure_mono
    exact fun ω hω => congrFun hω k
  let I := {p : ℕ × ℕ // p.1 < p.2}
  have hall : ∀ᵐ ω ∂μ, ∀ p : I, detSeq^[p.val.2] (a ω) ≠ detSeq^[p.val.1] (a ω) :=
    ae_all_iff.mpr (fun p => hne _ _ p.property)
  filter_upwards [hall] with ω hω
  rintro ⟨i, j, hij, eq⟩
  exact hω ⟨(i, j), hij⟩ eq

private lemma cube_section_bound {n : ℕ} (u : Bool → ℝ) (hu : Function.Injective u)
    (W : Submodule ℝ (Fin n → ℝ)) :
    (Finset.univ.filter fun v : Fin n → Bool => u ∘ v ∈ W).card ≤ 2 ^ Module.finrank ℝ W := by
  classical
  obtain ⟨free, hsub, hcard, hpred⟩ := subspace_coordinates W
  let idx (j : ↥free) : Fin n := ⟨j.val, Finset.mem_range.mp (hsub j.property)⟩
  let restrict (w : Fin n → Bool) : ↥free → Bool := w ∘ idx
  calc
    _ ≤ (Finset.univ : Finset (↥free → Bool)).card := by
      apply Finset.card_le_card_of_injOn restrict (fun _ _ => Finset.mem_univ _)
      intro a ha b hb heq
      have haW : u ∘ a ∈ W := (Finset.mem_filter.mp ha).2
      have hbW : u ∘ b ∈ W := (Finset.mem_filter.mp hb).2
      funext j
      induction j using WellFoundedLT.induction with
      | _ j ih =>
        by_cases hj : j.val ∈ free
        · exact congrFun heq ⟨j.val, hj⟩
        · exact hu (hpred j hj _ haW _ hbW fun i hi => congrArg u (ih i hi))
    _ = 2 ^ free.card := by simp
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hcard

private lemma two_choice_fiber {ι : Type*} [Fintype ι] [DecidableEq ι] (lo hi : ι → ℝ)
    (hlt : ∀ j, lo j < hi j) (z : ℝ) :
    (Finset.univ.filter fun S : Finset ι =>
      (∑ j, if j ∈ S then hi j else lo j) = z).card ≤
        (Fintype.card ι).choose (Fintype.card ι / 2) := by
  classical
  apply IsAntichain.sperner
  intro S hS T hT hne hsub
  obtain ⟨k, hkT, hkS⟩ := Finset.exists_of_ssubset
    (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
  have hs := (Finset.mem_filter.mp hS).2
  have ht := (Finset.mem_filter.mp hT).2
  have h :
      (∑ j, if j ∈ S then hi j else lo j) < ∑ j, if j ∈ T then hi j else lo j := by
    apply Finset.sum_lt_sum _ ⟨k, Finset.mem_univ k, by simpa [hkS, hkT] using hlt k⟩
    intro j _
    by_cases hjs : j ∈ S
    · simp [hjs, hsub hjs]
    · split_ifs <;> simp_all [(hlt j).le]
  linarith

private lemma row_expansion {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (r : Fin (n + 1)) (v : Fin (n + 1) → ℝ) :
    (M.updateRow r v).det = ∑ j, M.adjugate j r * v j := by
  rw [Matrix.det_succ_row _ r]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.updateRow_self, Matrix.submatrix_updateRow_succAbove,
    Matrix.adjugate_fin_succ_eq_det_submatrix]
  ring

private noncomputable def dependentCount (u : Bool → ℝ) (r n : ℕ) : ℕ :=
  ∑ B : Fin r → Fin n → Bool, if LinearIndependent ℝ (fun i => u ∘ B i) then 0 else 1

private lemma dependent_count_step (u : Bool → ℝ) (hu : Function.Injective u) (r n : ℕ) :
    dependentCount u (r + 1) n ≤ dependentCount u r n * 2 ^ n + (2 ^ n) ^ r * 2 ^ r := by
  classical
  let Row := Fin n → Bool
  let E : (Fin r → Row) × Row ≃ (Fin (r + 1) → Row) :=
    (Equiv.prodComm ..).trans (Fin.consEquiv (fun _ => Row))
  let term (B : Fin (r + 1) → Row) : ℕ :=
    if LinearIndependent ℝ (fun i => u ∘ B i) then 0 else 1
  have hsum : dependentCount u (r + 1) n = ∑ B : Fin r → Row, ∑ w : Row, term (Fin.cons w B) := by
    change (∑ B, term B) = _
    rw [← Equiv.sum_comp E term, Fintype.sum_prod_type]
    rfl
  have hf (B : Fin r → Row) :
      ∑ w : Row, term (Fin.cons w B) ≤
        (if LinearIndependent ℝ (fun i => u ∘ B i) then 0 else 1) * 2 ^ n + 2 ^ r := by
    let W := Submodule.span ℝ (Set.range (fun i => u ∘ B i))
    have hdim : Module.finrank ℝ W ≤ r := by
      simpa [W, Set.finrank] using (finrank_range_le_card (R := ℝ) (fun i => u ∘ B i))
    have heq (w : Row) : LinearIndependent ℝ (fun i : Fin (r + 1) =>
          u ∘ (Fin.cons (α := fun _ => Row) w B i)) ↔
        LinearIndependent ℝ (fun i => u ∘ B i) ∧ u ∘ w ∉ W := by
      rw [linearIndependent_finSucc]
      rfl
    by_cases h : LinearIndependent ℝ (fun i => u ∘ B i)
    · simp only [term, heq, h, true_and, ite_true, zero_mul, zero_add, ite_not]
      simpa using
        (cube_section_bound u hu W).trans (Nat.pow_le_pow_right (by decide) hdim)
    · simp [term, heq, h, Row]
  rw [hsum]
  calc
    _ ≤ ∑ B : Fin r → Row,
        ((if LinearIndependent ℝ (fun i => u ∘ B i) then 0 else 1) * 2 ^ n + 2 ^ r) :=
      Finset.sum_le_sum (fun B _ => hf B)
    _ = _ := by
      simp [Finset.sum_add_distrib, Finset.sum_mul, dependentCount, Row]

private lemma rectangular_count_bound (u : Bool → ℝ) (hu : Function.Injective u) (r n : ℕ) :
    dependentCount u r n * 2 ^ n + (2 ^ n) ^ r ≤ (2 ^ n) ^ r * 2 ^ r := by
  induction r with
  | zero => simp [dependentCount]
  | succ r ih =>
    have hstep := dependent_count_step u hu r n
    calc
      _ ≤ (dependentCount u r n * 2 ^ n + (2 ^ n) ^ r * 2 ^ r) * 2 ^ n + (2 ^ n) ^ (r + 1) :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ hstep) _
      _ = (dependentCount u r n * 2 ^ n + (2 ^ n) ^ r) * 2 ^ n + ((2 ^ n) ^ r * 2 ^ r) * 2 ^ n := by
        rw [pow_succ]; ring
      _ ≤ ((2 ^ n) ^ r * 2 ^ r) * 2 ^ n + ((2 ^ n) ^ r * 2 ^ r) * 2 ^ n :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ ih) _
      _ = _ := by simp only [pow_succ]; ring

private lemma exists_last_row_cofactor {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hM : LinearIndependent ℝ (Fin.init M)) : ∃ j, M.adjugate j (Fin.last n) ≠ 0 := by
  classical
  let W := Submodule.span ℝ (Set.range (Fin.init M))
  have hdim : Module.finrank ℝ W ≤ n := by
    simpa [W, Set.finrank] using finrank_range_le_card (R := ℝ) (Fin.init M)
  have hW : W ≠ ⊤ := by
    intro h; rw [h] at hdim; simp at hdim
  obtain ⟨v, hv⟩ : ∃ v, v ∉ W := by
    by_contra! h; exact hW (top_unique fun v _ => h v)
  let N := M.updateRow (Fin.last n) v
  have hN : LinearIndependent ℝ N.row := by
    have hinit : Fin.init N.row = Fin.init M := by
      funext j; exact Matrix.updateRow_ne (Fin.castSucc_ne_last j)
    have hl : N.row (Fin.last n) = v := Matrix.updateRow_self ..
    rw [linearIndependent_finSucc', hinit, hl]
    exact ⟨hM, hv⟩
  have hdet : N.det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det N).mp
      (Matrix.linearIndependent_rows_iff_isUnit.mp hN))
  by_contra! hzero
  apply hdet
  rw [show N = M.updateRow (Fin.last n) v from rfl, row_expansion]
  simp [hzero]

private lemma last_row_prediction {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hM : LinearIndependent ℝ (Fin.init M)) :
    ∃ j, ∀ v w : Fin (n + 1) → ℝ, (∀ i < j, v i = w i) →
      (M.updateRow (Fin.last n) v).det = (M.updateRow (Fin.last n) w).det → v j = w j := by
  classical
  let c (i : Fin (n + 1)) := M.adjugate i (Fin.last n)
  let active := Finset.univ.filter (fun i => c i ≠ 0)
  obtain ⟨i, hi⟩ := exists_last_row_cofactor M hM
  have hne : active.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let j := active.max' hne
  have hc : c j ≠ 0 := (Finset.mem_filter.mp (active.max'_mem hne)).2
  refine ⟨j, fun v w hbefore heq => ?_⟩
  rw [row_expansion, row_expansion] at heq
  have hd : ∑ l, (c l * v l - c l * w l) = 0 := by
    rw [Finset.sum_sub_distrib, sub_eq_zero]; exact heq
  rw [Finset.sum_eq_single j] at hd
  · exact mul_left_cancel₀ hc (sub_eq_zero.mp hd)
  · intro l _ hne'
    rcases lt_or_gt_of_ne hne' with h | h
    · rw [hbefore _ h, sub_self]
    · have hz : c l = 0 := by
        by_contra hn
        have hm : l ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
        exact h.not_ge (active.le_max' l hm)
      simp [hz]
  · simp

private noncomputable def selectionBad {m n : ℕ} (u : Bool → ℝ) (s : Finset (Fin m))
    (B : Fin m → Fin n → Bool) : ℕ :=
  if LinearIndependent ℝ (fun i : ↥s => u ∘ B i.val) then 0 else 1

private lemma fixed_row_selection {m n : ℕ} (u : Bool → ℝ) (s : Finset (Fin m)) :
    ∑ B : Fin m → Fin n → Bool, selectionBad u s B =
      dependentCount u s.card n * (2 ^ n) ^ (m - s.card) := by
  classical
  let Row := Fin n → Bool
  let e : ↥s ≃ Fin s.card := s.equivFin
  let T := Equiv.piEquivPiSubtypeProd (fun i => i ∈ s) (fun _ => Row)
  let weight (R : ↥s → Row) : ℕ := if LinearIndependent ℝ (fun i => u ∘ R i) then 0 else 1
  have hc : Fintype.card {i : Fin m // i ∉ s} = m - s.card := by
    simp [Fintype.card_subtype_compl]
  have hsum : ∑ R : ↥s → Row, weight R = dependentCount u s.card n := by
    let E := e.arrowCongr (Equiv.refl Row)
    unfold dependentCount
    rw [← Equiv.sum_comp E]
    apply Finset.sum_congr rfl
    intro R _
    have H : LinearIndependent ℝ (fun i => u ∘ E R i) ↔
        LinearIndependent ℝ (fun i => u ∘ R i) :=
      linearIndependent_equiv (R := ℝ) (f := fun i => u ∘ R i) e.symm
    simp [weight, H]
  calc
    _ = ∑ p : (↥s → Row) × ({i : Fin m // i ∉ s} → Row), weight p.1 :=
      Equiv.sum_comp T (fun p => weight p.1)
    _ = (∑ R : ↥s → Row, weight R) * (2 ^ n) ^ (m - s.card) := by
      rw [Fintype.sum_prod_type]
      simp [Row, hc, Finset.mul_sum, mul_comm]
    _ = _ := by rw [hsum]

private lemma small_row_selection_count (m n d : ℕ) (u : Bool → ℝ) (hu : Function.Injective u) :
    let selections := (Finset.univ : Finset (Fin m)).powersetCard d
    (∑ B : Fin m → Fin n → Bool, if ∃ s ∈ selections, selectionBad u s B = 1 then 1 else 0) *
      2 ^ n ≤ m.choose d * ((2 ^ n) ^ m * 2 ^ d) := by
  classical
  intro selections
  have hbound (s : Finset (Fin m)) (hs : s ∈ selections) :
      (∑ B : Fin m → Fin n → Bool, selectionBad u s B) * 2 ^ n ≤ (2 ^ n) ^ m * 2 ^ d := by
    have hsd := (Finset.mem_powersetCard.mp hs).2
    have hsm : s.card ≤ m := by simpa using s.card_le_univ
    rw [fixed_row_selection, ← hsd]
    have H := rectangular_count_bound u hu s.card n
    have H' : dependentCount u s.card n * 2 ^ n ≤ (2 ^ n) ^ s.card * 2 ^ s.card := by omega
    calc
      _ = (dependentCount u s.card n * 2 ^ n) * (2 ^ n) ^ (m - s.card) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ H'
      _ = _ := by rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le hsm]
  have hsum : (∑ B : Fin m → Fin n → Bool, if ∃ s ∈ selections, selectionBad u s B = 1
      then 1 else 0) ≤ ∑ s ∈ selections, ∑ B : Fin m → Fin n → Bool, selectionBad u s B := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro B _
    split_ifs with h
    · obtain ⟨s, hs, he⟩ := h
      simpa [he] using Finset.single_le_sum (f := fun s => selectionBad u s B)
        (fun _ _ => Nat.zero_le _) hs
    · exact Nat.zero_le _
  calc
    _ ≤ _ := Nat.mul_le_mul_right (2 ^ n) hsum
    _ = ∑ s ∈ selections, ((∑ B : Fin m → Fin n → Bool, selectionBad u s B) * 2 ^ n) :=
      Finset.sum_mul ..
    _ ≤ ∑ _s ∈ selections, ((2 ^ n) ^ m * 2 ^ d) := Finset.sum_le_sum hbound
    _ = _ := by simp [selections, Finset.card_powersetCard]

private lemma binary_point_count {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → Bool → ℝ)
    (hf : ∀ i, f i false ≠ f i true) (z : ℝ) :
    (Finset.univ.filter fun b : ι → Bool => (∑ i, f i (b i)) = z).card ≤
      (Fintype.card ι).choose (Fintype.card ι / 2) := by
  classical
  let upper (i : ι) := decide (f i false < f i true)
  let code (b : ι → Bool) := Finset.univ.filter fun i => b i = upper i
  have hinj : Function.Injective code := by
    intro a b h
    funext i
    have hmem : i ∈ code a ↔ i ∈ code b := by rw [h]
    simp only [code, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact (by decide : ∀ b c t : Bool, (b = t ↔ c = t) → b = c) _ _ _ hmem
  have hlt i : f i (!(upper i)) < f i (upper i) := by
    by_cases h : f i false < f i true
    · simp [upper, h]
    · simpa [upper, h] using lt_of_le_of_ne (le_of_not_gt h) (hf i).symm
  apply le_trans _ (two_choice_fiber (fun i => f i (!(upper i))) (fun i => f i (upper i)) hlt z)
  apply Finset.card_le_card_of_injOn code _ hinj.injOn
  intro b hb
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) (Finset.mem_filter.mp hb).2
  simp only [code, Finset.mem_filter, Finset.mem_univ, true_and]
  cases b i <;> cases upper i <;> rfl

private lemma binary_point_count_on {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → Bool → ℝ) (S : Finset ι) (hf : ∀ i ∈ S, f i false ≠ f i true) (z : ℝ) :
    (Finset.univ.filter fun b : ι → Bool => (∑ i, f i (b i)) = z).card ≤
      2 ^ (Fintype.card ι - S.card) * S.card.choose (S.card / 2) := by
  classical
  let Out := {i : ι // i ∉ S}
  let T := Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ => Bool)
  let V (b : (↥S → Bool) × (Out → Bool)) :=
    (∑ i : ↥S, f i (b.1 i)) + ∑ i : Out, f i (b.2 i)
  have hV (b : ι → Bool) : V (T b) = ∑ i, f i (b i) := by
    dsimp [V, T, Equiv.piEquivPiSubtypeProd]
    convert! Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ S) (fun i => f i (b i)) using 1
    congr!
    ext
    simp
  have hc : Fintype.card Out = Fintype.card ι - S.card := by
    simp [Out, Fintype.card_subtype_compl]
  have hfiber (b : Out → Bool) : (∑ a : ↥S → Bool, if V (a, b) = z then 1 else 0) ≤
        S.card.choose (S.card / 2) := by
    simp only [V, ← eq_sub_iff_add_eq, Finset.sum_boole, Nat.cast_id]
    have hcub := binary_point_count (fun i : ↥S => f i) (fun i => hf i i.property)
        (z - ∑ i : Out, f i (b i))
    rw [Fintype.card_coe] at hcub
    convert! hcub using 1
  calc
    _ = ∑ b : ι → Bool, if V (T b) = z then 1 else 0 := by simp [hV]
    _ = ∑ p : (↥S → Bool) × (Out → Bool), if V p = z then 1 else 0 :=
      Equiv.sum_comp T (fun p => if V p = z then 1 else 0)
    _ = ∑ b : Out → Bool, ∑ a : ↥S → Bool, if V (a, b) = z then 1 else 0 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    _ ≤ ∑ _b : Out → Bool, S.card.choose (S.card / 2) := Finset.sum_le_sum (fun b _ => hfiber b)
    _ = _ := by simp [hc]

/-! ## Section 2: Infinite Bernoulli product measure and cylinder events -/

private abbrev Ω := ℕ → Bool

private noncomputable def μBool : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count

private lemma μBool_singleton (b : Bool) : μBool {b} = (2 : ℝ≥0∞)⁻¹ := by
  simp [μBool]

private instance : IsProbabilityMeasure μBool := by
  constructor
  rw [μBool, Measure.smul_apply, smul_eq_mul, Measure.count_univ]
  simp only [ENat.card_eq_coe_fintype_card, Fintype.card_bool, Nat.cast_ofNat, ENat.toENNReal_ofNat]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private noncomputable def μ : Measure Ω := Measure.infinitePi (fun _ : ℕ => μBool)

private instance : IsProbabilityMeasure μ := by
  dsimp [μ]; infer_instance

private def DependsOn (M : ℕ) (E : Set Ω) : Prop :=
  ∀ ω ω', (∀ i < M, ω i = ω' i) → (ω ∈ E ↔ ω' ∈ E)

private def FnDependsOn {α : Type*} (M : ℕ) (f : Ω → α) : Prop :=
  ∀ ω ω', (∀ i < M, ω i = ω' i) → f ω = f ω'

private def extPrefix (M : ℕ) (p : Fin M → Bool) : Ω :=
  fun n => if h : n < M then p ⟨n, h⟩ else false

private def restr (M : ℕ) (ω : Ω) : Fin M → Bool :=
  fun i => ω i.val

private def cyl (M : ℕ) (p : Fin M → Bool) : Set Ω :=
  {ω | restr M ω = p}

private lemma extPrefix_mem_cyl (M : ℕ) (p : Fin M → Bool) : extPrefix M p ∈ cyl M p := by
  ext i; simp [restr, extPrefix, i.isLt]

private lemma cyl_eq_pi (M : ℕ) (p : Fin M → Bool) :
    cyl M p = Set.pi (Finset.range M : Set ℕ)
      (fun i => if h : i < M then {p ⟨i, h⟩} else Set.univ) := by
  ext ω
  simp only [cyl, Set.mem_ofPred_eq, funext_iff, restr, Set.mem_pi, Finset.mem_coe,
    Finset.mem_range]
  constructor
  · intro h i hi
    simp only [dif_pos hi, Set.mem_singleton_iff]
    exact h ⟨i, hi⟩
  · intro h ⟨i, hi⟩
    have hi' := h i hi
    simpa [dif_pos hi] using hi'

private lemma measurableSet_cyl (M : ℕ) (p : Fin M → Bool) : MeasurableSet (cyl M p) := by
  rw [cyl_eq_pi]
  exact MeasurableSet.pi (Finset.countable_toSet _) (fun _ _ => by split_ifs <;> simp)

private lemma μ_cyl (M : ℕ) (p : Fin M → Bool) : μ (cyl M p) = ((2 : ℝ≥0∞) ^ M)⁻¹ := by
  rw [cyl_eq_pi, μ, Measure.infinitePi_pi]
  · calc
      ∏ i ∈ Finset.range M, μBool (if h : i < M then {p ⟨i, h⟩} else Set.univ)
          = ∏ i ∈ Finset.range M, (2 : ℝ≥0∞)⁻¹ := by
            apply Finset.prod_congr rfl
            intro i hi
            rw [dif_pos (Finset.mem_range.mp hi), μBool_singleton]
      _ = ((2 : ℝ≥0∞)⁻¹) ^ M := by simp
      _ = ((2 : ℝ≥0∞) ^ M)⁻¹ := by rw [ENNReal.inv_pow]
  · intro i _; split_ifs <;> simp

private lemma pairwiseDisjoint_cyl (M : ℕ) :
    Pairwise (fun p q : Fin M → Bool => Disjoint (cyl M p) (cyl M q)) := by
  intro p q hpq
  rw [Set.disjoint_left]
  intro ω hp hq
  exact hpq (hp.symm.trans hq)

private lemma iUnion_cyl (M : ℕ) : (⋃ p : Fin M → Bool, cyl M p) = Set.univ := by
  ext ω
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨restr M ω, rfl⟩

private lemma dependsOn_eq_biUnion {M : ℕ} {E : Set Ω} (hE : DependsOn M E) :
    E = ⋃ p ∈ (Finset.univ.filter fun p : Fin M → Bool => extPrefix M p ∈ E), cyl M p := by
  ext ω
  simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
  constructor
  · intro hω
    refine ⟨restr M ω, ?_, rfl⟩
    exact (hE (extPrefix M (restr M ω)) ω (fun i hi => by simp [extPrefix, restr, hi])).mpr hω
  · rintro ⟨p, hp, hωp⟩
    exact (hE (extPrefix M p) ω (fun i hi => by
      have : ω i = p ⟨i, hi⟩ := congrFun hωp ⟨i, hi⟩
      simp [extPrefix, hi, this])).mp hp

private lemma dependsOn_measurable {M : ℕ} {E : Set Ω} (hE : DependsOn M E) :
    MeasurableSet E := by
  rw [dependsOn_eq_biUnion hE]
  exact Finset.measurableSet_biUnion _ (fun p _ => measurableSet_cyl M p)

private lemma dependsOn_measure_eq_card {M : ℕ} {E : Set Ω} (hE : DependsOn M E) :
    μ E = ((Finset.univ.filter fun p : Fin M → Bool => extPrefix M p ∈ E).card : ℝ≥0∞) /
      (2 : ℝ≥0∞) ^ M := by
  conv_lhs => rw [dependsOn_eq_biUnion hE]
  rw [measure_biUnion_finset]
  · simp only [μ_cyl, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  · intro p _ q _ hpq; exact pairwiseDisjoint_cyl M hpq
  · intro p _; exact measurableSet_cyl M p

private lemma measure_eq_sum_cyl (M : ℕ) {E : Set Ω} (hE : MeasurableSet E) :
    μ E = ∑ p : Fin M → Bool, μ (cyl M p ∩ E) := by
  have hEq : E = ⋃ p ∈ (Finset.univ : Finset (Fin M → Bool)), (cyl M p ∩ E) := by
    ext ω
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, Set.mem_inter_iff]
    constructor
    · intro hω; exact ⟨restr M ω, rfl, hω⟩
    · rintro ⟨_, _, hω⟩; exact hω
  conv_lhs => rw [hEq]
  rw [measure_biUnion_finset]
  · intro p _ q _ hpq
    exact (pairwiseDisjoint_cyl M hpq).mono Set.inter_subset_left Set.inter_subset_left
  · intro p _
    exact (measurableSet_cyl M p).inter hE

private lemma dependsOn_mono {M N : ℕ} (hMN : M ≤ N) {E : Set Ω} (hE : DependsOn M E) :
    DependsOn N E :=
  fun ω ω' h => hE ω ω' (fun i hi => h i (hi.trans_le hMN))

private lemma fnDependsOn_mono {α : Type*} {M N : ℕ} (hMN : M ≤ N) {f : Ω → α}
    (hf : FnDependsOn M f) : FnDependsOn N f :=
  fun ω ω' h => hf ω ω' (fun i hi => h i (hi.trans_le hMN))

private lemma dependsOn_univ (M : ℕ) : DependsOn M Set.univ :=
  fun _ _ _ => Iff.rfl

private lemma dependsOn_inter {M : ℕ} {E F : Set Ω} (hE : DependsOn M E) (hF : DependsOn M F) :
    DependsOn M (E ∩ F) :=
  fun ω ω' h => and_congr (hE ω ω' h) (hF ω ω' h)

private lemma dependsOn_compl {M : ℕ} {E : Set Ω} (hE : DependsOn M E) :
    DependsOn M Eᶜ :=
  fun ω ω' h => not_congr (hE ω ω' h)

private lemma dependsOn_cyl (M : ℕ) (p : Fin M → Bool) : DependsOn M (cyl M p) := by
  intro ω ω' h
  simp only [cyl, Set.mem_ofPred_eq, funext_iff, restr]
  exact forall_congr' (fun i => by rw [h i.val i.isLt])

private lemma dependsOn_biInter {ι : Type*} {M : ℕ} (s : Finset ι) {E : ι → Set Ω}
    (hE : ∀ i ∈ s, DependsOn M (E i)) :
    DependsOn M (⋂ i ∈ s, E i) := by
  intro ω ω' h
  simp only [Set.mem_iInter]
  exact forall₂_congr (fun i hi => hE i hi ω ω' h)

private lemma dependsOn_eq_of_fn {α : Type*} {M : ℕ} {f g : Ω → α}
    (hf : FnDependsOn M f) (hg : FnDependsOn M g) :
    DependsOn M {ω | f ω = g ω} := by
  intro ω ω' h
  simp only [Set.mem_ofPred_eq]
  rw [hf ω ω' h, hg ω ω' h]

private lemma fnDependsOn_detSeq_iter (u : Bool → ℝ) (s k : ℕ) :
    FnDependsOn (sq^[s] (k + 1)) (fun ω => detSeq^[s] (fun m => u (ω m)) k) := by
  intro ω ω' h
  exact prefix_iterate s (k + 1) (fun j hj => congrArg u (h j hj)) k (Nat.lt_succ_self k)

private lemma cyl_inter_dependsOn_eq {M : ℕ} (p : Fin M → Bool) {E : Set Ω}
    (hE : DependsOn M E) :
    cyl M p ∩ E = if extPrefix M p ∈ E then cyl M p else ∅ := by
  split_ifs with h
  · rw [Set.inter_eq_left]
    intro ω hω
    exact (hE (extPrefix M p) ω (fun i hi => by
      have : ω i = p ⟨i, hi⟩ := congrFun hω ⟨i, hi⟩
      simp [extPrefix, hi, this])).mp h
  · rw [Set.eq_empty_iff_forall_notMem]
    rintro ω ⟨hω, hωE⟩
    exact h ((hE (extPrefix M p) ω (fun i hi => by
      have : ω i = p ⟨i, hi⟩ := congrFun hω ⟨i, hi⟩
      simp [extPrefix, hi, this])).mpr hωE)

/-! ## Section 3: Elementary combinatorial & analytic bounds -/

private lemma central_binom_even_sq_mul_le (r : ℕ) :
    ((2 * r).choose r) ^ 2 * (2 * r + 1) ≤ 4 ^ (2 * r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hrec : (2 * (r + 1)).choose (r + 1) * (r + 1) =
        2 * (2 * r + 1) * (2 * r).choose r := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (show r + 1 ≤ 2 * (r + 1) by omega)
      have h2 := Nat.choose_mul_factorial_mul_factorial (show r ≤ 2 * r by omega)
      rw [show 2 * (r + 1) - (r + 1) = r + 1 by omega] at h1
      rw [show 2 * r - r = r by omega] at h2
      have hf2 : (2 * (r + 1)).factorial = (2 * r + 2) * (2 * r + 1) * (2 * r).factorial := by
        rw [show 2 * (r + 1) = (2 * r + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
        ring
      have hfr : (r + 1).factorial = (r + 1) * r.factorial := Nat.factorial_succ r
      have hmul : ((2 * (r + 1)).choose (r + 1) * (r + 1)) * (r.factorial * r.factorial * (r + 1)) =
          (2 * (2 * r + 1) * (2 * r).choose r) * (r.factorial * r.factorial * (r + 1)) := by
        calc
          ((2 * (r + 1)).choose (r + 1) * (r + 1)) * (r.factorial * r.factorial * (r + 1))
              = (2 * (r + 1)).choose (r + 1) * (r + 1).factorial * (r + 1).factorial := by
                rw [hfr]; ring
          _ = (2 * (r + 1)).factorial := h1
          _ = (2 * r + 2) * (2 * r + 1) * ((2 * r).choose r * r.factorial * r.factorial) := by
                rw [hf2, h2]
          _ = (2 * (2 * r + 1) * (2 * r).choose r) * (r.factorial * r.factorial * (r + 1)) := by
                ring
      have hpos : 0 < r.factorial * r.factorial * (r + 1) := by positivity
      exact Nat.eq_of_mul_eq_mul_right hpos hmul
    have hmul : ((2 * (r + 1)).choose (r + 1)) ^ 2 * (2 * (r + 1) + 1) * (r + 1) ^ 2 ≤
        4 ^ (2 * (r + 1)) * (r + 1) ^ 2 := by
      calc
        ((2 * (r + 1)).choose (r + 1)) ^ 2 * (2 * (r + 1) + 1) * (r + 1) ^ 2
            = ((2 * (r + 1)).choose (r + 1) * (r + 1)) ^ 2 * (2 * r + 3) := by ring
        _ = (2 * (2 * r + 1) * (2 * r).choose r) ^ 2 * (2 * r + 3) := by rw [hrec]
        _ = ((2 * r).choose r) ^ 2 * (2 * r + 1) * (4 * (2 * r + 1) * (2 * r + 3)) := by ring
        _ ≤ 4 ^ (2 * r) * (4 * (2 * r + 1) * (2 * r + 3)) :=
            Nat.mul_le_mul_right _ ih
        _ ≤ 4 ^ (2 * r) * (16 * (r + 1) ^ 2) := by
            apply Nat.mul_le_mul_left; nlinarith
        _ = 4 ^ (2 * (r + 1)) * (r + 1) ^ 2 := by
            rw [show 2 * (r + 1) = 2 * r + 2 by ring, pow_add]; ring
    exact Nat.le_of_mul_le_mul_right hmul (by positivity)

private lemma central_binom_sq_mul_le (m : ℕ) :
    (m.choose (m / 2)) ^ 2 * (m + 1) ≤ 4 ^ m := by
  rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
  · simpa [Nat.mul_div_right r (by decide : 0 < 2)] using central_binom_even_sq_mul_le r
  · have hdiv : (2 * r + 1) / 2 = r := by omega
    rw [hdiv]
    have hhalf : 2 * (2 * r + 1).choose r = (2 * (r + 1)).choose (r + 1) := by
      have hsym : (2 * r + 1).choose r = (2 * r + 1).choose (r + 1) := by
        simpa [show 2 * r + 1 - r = r + 1 by omega] using
          (Nat.choose_symm (show r ≤ 2 * r + 1 by omega)).symm
      rw [show 2 * (r + 1) = (2 * r + 1) + 1 by ring, Nat.choose_succ_succ, ← hsym]
      ring
    have h4 : 4 * (((2 * r + 1).choose r) ^ 2 * (2 * r + 1 + 1)) ≤ 4 * 4 ^ (2 * r + 1) := by
      calc
        4 * (((2 * r + 1).choose r) ^ 2 * (2 * r + 1 + 1))
            = (2 * (2 * r + 1).choose r) ^ 2 * (2 * r + 2) := by ring
        _ = ((2 * (r + 1)).choose (r + 1)) ^ 2 * (2 * r + 2) := by rw [hhalf]
        _ ≤ ((2 * (r + 1)).choose (r + 1)) ^ 2 * (2 * (r + 1) + 1) := by
            apply Nat.mul_le_mul_left; omega
        _ ≤ 4 ^ (2 * (r + 1)) := central_binom_even_sq_mul_le (r + 1)
        _ = 4 * 4 ^ (2 * r + 1) := by
            rw [show 2 * (r + 1) = (2 * r + 1) + 1 by ring, pow_succ]; ring
    omega

private lemma central_binom_div_two_pow_le (m : ℕ) :
    (m.choose (m / 2) : ℝ) / (2 : ℝ) ^ m ≤ 1 / Real.sqrt (m + 1 : ℝ) := by
  have hsq : ((m.choose (m / 2) : ℝ) ^ 2) * ((m : ℝ) + 1) ≤ ((2 : ℝ) ^ m) ^ 2 := by
    have hnat : ((m.choose (m / 2)) ^ 2 * (m + 1) : ℝ) ≤ (4 ^ m : ℝ) := by
      exact_mod_cast central_binom_sq_mul_le m
    calc
      ((m.choose (m / 2) : ℝ) ^ 2) * ((m : ℝ) + 1)
          = ((m.choose (m / 2)) ^ 2 * (m + 1) : ℝ) := by ring
      _ ≤ (4 ^ m : ℝ) := hnat
      _ = ((2 : ℝ) ^ m) ^ 2 := by rw [← pow_mul, mul_comm m 2, pow_mul]; norm_num
  have hpos1 : (0 : ℝ) < Real.sqrt (m + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [div_le_div_iff₀ hpos2 hpos1, one_mul]
  have hnonneg : (0 : ℝ) ≤ (m.choose (m / 2) : ℝ) * Real.sqrt (m + 1 : ℝ) := by positivity
  have hsq' : ((m.choose (m / 2) : ℝ) * Real.sqrt (m + 1 : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ m) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hsq
  nlinarith

private lemma choose_mul_two_pow_div_le {n d : ℕ} (hd : 8 * d ≤ n) :
    (n.choose d : ℝ) * (2 : ℝ) ^ d / (2 : ℝ) ^ n ≤ ((7 : ℝ) / 8) ^ n := by
  have hdn : d ≤ n := by omega
  have hbinom : n.choose d * 4 ^ (n - d) ≤ 5 ^ n := by
    have hsum : ∑ k ∈ Finset.range (n + 1), 1 ^ k * 4 ^ (n - k) * n.choose k = 5 ^ n := by
      simpa using (add_pow (1 : ℕ) 4 n).symm
    have hmem : d ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun k => 1 ^ k * 4 ^ (n - k) * n.choose k)
      (fun _ _ => Nat.zero_le _) hmem
    rw [hsum, one_pow, one_mul, Nat.mul_comm] at hle
    exact hle
  have hkey : (n.choose d : ℝ) * (2 : ℝ) ^ d * (4 : ℝ) ^ n ≤ (5 : ℝ) ^ n * (8 : ℝ) ^ d := by
    have h1 : (n.choose d : ℝ) * (4 : ℝ) ^ (n - d) ≤ (5 : ℝ) ^ n := by exact_mod_cast hbinom
    have h2 : (4 : ℝ) ^ n = (4 : ℝ) ^ (n - d) * (4 : ℝ) ^ d := by
      rw [← pow_add, Nat.sub_add_cancel hdn]
    calc
      (n.choose d : ℝ) * (2 : ℝ) ^ d * (4 : ℝ) ^ n
          = ((n.choose d : ℝ) * (4 : ℝ) ^ (n - d)) * ((2 : ℝ) ^ d * (4 : ℝ) ^ d) := by
            rw [h2]; ring
      _ ≤ (5 : ℝ) ^ n * ((2 : ℝ) ^ d * (4 : ℝ) ^ d) := by gcongr
      _ = (5 : ℝ) ^ n * (8 : ℝ) ^ d := by rw [← mul_pow]; norm_num
  have hstep : (n.choose d : ℝ) * (2 : ℝ) ^ d / (2 : ℝ) ^ n ≤
      ((5 : ℝ) / 8) ^ n * (8 : ℝ) ^ d := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
    have h48 : ((5 : ℝ) / 8) ^ n * (8 : ℝ) ^ d * (2 : ℝ) ^ n =
        (5 : ℝ) ^ n * (8 : ℝ) ^ d / (4 : ℝ) ^ n := by
      rw [div_pow, show (8 : ℝ) = 4 * 2 by norm_num, mul_pow]
      field_simp
    rw [h48, le_div_iff₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ n)]
    exact hkey
  refine hstep.trans ?_
  have hpow8 : (((5 : ℝ) / 8) ^ n * (8 : ℝ) ^ d) ^ 8 ≤ (((7 : ℝ) / 8) ^ n) ^ 8 := by
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    have h8d : (8 : ℝ) ^ (d * 8) ≤ (8 : ℝ) ^ n :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    calc
      ((5 : ℝ) / 8) ^ (n * 8) * (8 : ℝ) ^ (d * 8)
          = (((5 : ℝ) / 8) ^ 8) ^ n * (8 : ℝ) ^ (d * 8) := by rw [← pow_mul, mul_comm n 8]
      _ ≤ (((5 : ℝ) / 8) ^ 8) ^ n * (8 : ℝ) ^ n := by gcongr
      _ = (((5 : ℝ) / 8) ^ 8 * 8) ^ n := by rw [← mul_pow]
      _ ≤ (((7 : ℝ) / 8) ^ 8) ^ n := by
          apply pow_le_pow_left₀ (by positivity)
          norm_num
      _ = ((7 : ℝ) / 8) ^ (n * 8) := by rw [← pow_mul, mul_comm n 8]
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow8

private lemma nat_log_two_le_rpow {n : ℕ} (hn : 1 ≤ n) :
    (Nat.log 2 n : ℝ) ≤ 24 * (n : ℝ) ^ (1 / 12 : ℝ) := by
  have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hrpow : ((2 : ℝ) ^ Nat.log 2 n) ^ (1 / 12 : ℝ) ≤ (n : ℝ) ^ (1 / 12 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hpow (by norm_num)
  have hexp : Real.exp ((Nat.log 2 n : ℝ) * (Real.log 2 / 12)) =
      ((2 : ℝ) ^ Nat.log 2 n) ^ (1 / 12 : ℝ) := by
    rw [← Real.rpow_natCast (2 : ℝ) (Nat.log 2 n), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have h1 : (Nat.log 2 n : ℝ) * (Real.log 2 / 12) ≤
      Real.exp ((Nat.log 2 n : ℝ) * (Real.log 2 / 12)) := by
    linarith [Real.add_one_le_exp ((Nat.log 2 n : ℝ) * (Real.log 2 / 12))]
  have h2 : (Nat.log 2 n : ℝ) / 24 ≤ (Nat.log 2 n : ℝ) * (Real.log 2 / 12) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 n)]
  linarith

private lemma summable_pow4_mul_seven_eighths :
    Summable (fun n : ℕ => (n : ℝ) ^ 4 * ((7 : ℝ) / 8) ^ n) := by
  have hexp1 : (14 : ℝ) / 15 ≤ Real.exp (-(1 : ℝ) / 15) := by
    linarith [Real.add_one_le_exp (-(1 : ℝ) / 15)]
  have hexp2 : Real.exp ((1 : ℝ) / 15) ≤ 15 / 14 := by
    have hpos : (0 : ℝ) < Real.exp (-(1 : ℝ) / 15) := Real.exp_pos _
    rw [show (1 : ℝ) / 15 = -(-(1 : ℝ) / 15) by ring, Real.exp_neg]
    rw [inv_le_comm₀ hpos (by norm_num)]
    linarith
  have hgeom : Summable (fun n : ℕ => ((60 : ℝ) ^ 4) * ((15 : ℝ) / 16) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hgeom
  have hn : (n : ℝ) / 60 ≤ Real.exp ((n : ℝ) / 60) := by
    linarith [Real.add_one_le_exp ((n : ℝ) / 60)]
  have hn4 : (n : ℝ) ^ 4 ≤ (60 : ℝ) ^ 4 * (Real.exp ((1 : ℝ) / 15)) ^ n := by
    have h4 : ((n : ℝ) / 60) ^ 4 ≤ (Real.exp ((n : ℝ) / 60)) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hn 4
    rw [div_pow, div_le_iff₀ (by positivity)] at h4
    calc
      (n : ℝ) ^ 4 ≤ (Real.exp ((n : ℝ) / 60)) ^ 4 * (60 : ℝ) ^ 4 := h4
      _ = (60 : ℝ) ^ 4 * Real.exp (4 * ((n : ℝ) / 60)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ = (60 : ℝ) ^ 4 * Real.exp ((n : ℝ) * ((1 : ℝ) / 15)) := by congr 2; ring
      _ = (60 : ℝ) ^ 4 * (Real.exp ((1 : ℝ) / 15)) ^ n := by rw [Real.exp_nat_mul]
  calc
    (n : ℝ) ^ 4 * ((7 : ℝ) / 8) ^ n
        ≤ (60 : ℝ) ^ 4 * (Real.exp ((1 : ℝ) / 15)) ^ n * ((7 : ℝ) / 8) ^ n := by gcongr
    _ = (60 : ℝ) ^ 4 * (Real.exp ((1 : ℝ) / 15) * (7 / 8)) ^ n := by rw [mul_assoc, ← mul_pow]
    _ ≤ (60 : ℝ) ^ 4 * ((15 : ℝ) / 16) ^ n := by
        gcongr
        nlinarith

private lemma summable_log_cube_div_rpow :
    Summable (fun n : ℕ => ((4 * (Nat.log 2 n : ℝ) + 6) ^ 3) /
      ((((n - 2) / 8 : ℕ) + 1 : ℝ) ^ (3 / 2 : ℝ))) := by
  rw [← summable_nat_add_iff 10]
  have hbase : Summable (fun n : ℕ => (((n + 10 : ℕ) : ℝ) ^ (5 / 4 : ℝ))⁻¹) :=
    (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹) 10).mpr
      (Real.summable_nat_rpow_inv.mpr (by norm_num))
  have hdom : Summable (fun n : ℕ => (10 : ℝ) ^ (3 / 2 : ℝ) * (102 : ℝ) ^ 3 *
      (((n + 10 : ℕ) : ℝ) ^ (5 / 4 : ℝ))⁻¹) := hbase.mul_left _
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun k => ?_) hdom
  set n := k + 10
  have hn1 : 1 ≤ n := by omega
  have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hlog := nat_log_two_le_rpow hn1
  have h1r : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 12 : ℝ) := Real.one_le_rpow hnr (by norm_num)
  have hnum : 4 * (Nat.log 2 n : ℝ) + 6 ≤ 102 * (n : ℝ) ^ (1 / 12 : ℝ) := by linarith
  have hnum3 : (4 * (Nat.log 2 n : ℝ) + 6) ^ 3 ≤ (102 : ℝ) ^ 3 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    calc
      (4 * (Nat.log 2 n : ℝ) + 6) ^ 3 ≤ (102 * (n : ℝ) ^ (1 / 12 : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hnum 3
      _ = (102 : ℝ) ^ 3 * ((n : ℝ) ^ (1 / 12 : ℝ)) ^ (3 : ℕ) := by rw [mul_pow]
      _ = (102 : ℝ) ^ 3 * (n : ℝ) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 12 : ℝ)) 3,
            ← Real.rpow_mul (by positivity)]
          norm_num
  have hden0 : (n : ℝ) / 10 ≤ (((n - 2) / 8 : ℕ) + 1 : ℝ) := by
    have h10 : k + 10 ≤ 10 * ((k + 8) / 8 + 1) := by omega
    have h10' : n ≤ 10 * ((n - 2) / 8 + 1) := by simpa [n] using h10
    have : (n : ℝ) ≤ 10 * (((n - 2) / 8 : ℕ) + 1 : ℝ) := by exact_mod_cast h10'
    linarith
  have hden : ((n : ℝ) / 10) ^ (3 / 2 : ℝ) ≤ ((((n - 2) / 8 : ℕ) + 1 : ℝ)) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hden0 (by norm_num)
  have hden_pos : (0 : ℝ) < ((n : ℝ) / 10) ^ (3 / 2 : ℝ) := by positivity
  calc
    ((4 * (Nat.log 2 n : ℝ) + 6) ^ 3) / ((((n - 2) / 8 : ℕ) + 1 : ℝ) ^ (3 / 2 : ℝ))
        ≤ ((102 : ℝ) ^ 3 * (n : ℝ) ^ (1 / 4 : ℝ)) / ((n : ℝ) / 10) ^ (3 / 2 : ℝ) :=
          div_le_div₀ (by positivity) hnum3 hden_pos hden
    _ = (10 : ℝ) ^ (3 / 2 : ℝ) * (102 : ℝ) ^ 3 * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by
          rw [Real.div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 10)]
          have hmul : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (5 / 4 : ℝ) = (n : ℝ) ^ (3 / 2 : ℝ) := by
            rw [← Real.rpow_add (by positivity)]; norm_num
          have hpos_n : (n : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := by positivity
          have hpos_54 : (n : ℝ) ^ (5 / 4 : ℝ) ≠ 0 := by positivity
          have hpos_10 : (10 : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := by positivity
          field_simp
          rw [← hmul]

private lemma exists_tail_sum_lt {f : ℕ → ℝ} (hf_nonneg : ∀ n, 0 ≤ f n) (hf : Summable f)
    {ε : ℝ} (hε : 0 < ε) (L₀ : ℕ) :
    ∃ L ≥ L₀, ∀ m, ∑ j ∈ Finset.Icc L m, f j ≤ ε := by
  have htend : Tendsto (fun N => ∑ n ∈ Finset.range N, f n) atTop (𝓝 (∑' n, f n)) :=
    hf.hasSum.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend ε hε
  refine ⟨max N L₀, le_max_right _ _, fun m => ?_⟩
  by_cases hm : max N L₀ ≤ m
  · have hlt : |∑ n ∈ Finset.range (max N L₀), f n - ∑' n, f n| < ε := hN (max N L₀) (le_max_left _ _)
    have hle1 : ∑ n ∈ Finset.range (m + 1), f n ≤ ∑' n, f n :=
      hf.sum_le_tsum (Finset.range (m + 1)) (fun _ _ => hf_nonneg _)
    have hsplit : ∑ n ∈ Finset.range (m + 1), f n =
        (∑ n ∈ Finset.range (max N L₀), f n) + ∑ j ∈ Finset.Icc (max N L₀) m, f j := by
      have hdisj : Disjoint (Finset.range (max N L₀)) (Finset.Icc (max N L₀) m) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_range] at hx1
        rw [Finset.mem_Icc] at hx2
        omega
      have hunion : Finset.range (max N L₀) ∪ Finset.Icc (max N L₀) m = Finset.range (m + 1) := by
        ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
      rw [← hunion, Finset.sum_union hdisj]
    have hlt' : ∑' n, f n - ∑ n ∈ Finset.range (max N L₀), f n < ε := by
      linarith [neg_abs_le (∑ n ∈ Finset.range (max N L₀), f n - ∑' n, f n)]
    linarith
  · have hemp : Finset.Icc (max N L₀) m = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    exact hε.le

/-! ## Section 4: Base case `ForecastProp u 1` via elementary rank-defect estimates -/

private def ForecastProp (u : Bool → ℝ) (s : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (M : ℕ) (C : ℝ) (G : ℕ → Set Ω),
      0 ≤ C ∧
      (∀ m, DependsOn (sq^[s] m) (G m)) ∧
      (∀ m, G (m + 1) ⊆ G m) ∧
      (∀ m, μ (G m)ᶜ ≤ ENNReal.ofReal ε) ∧
      (∀ k ≥ M, ∀ (H : Set Ω) (z : Ω → ℝ),
        DependsOn (sq^[s] k) H → FnDependsOn (sq^[s] k) z →
        μ (H ∩ G (k + 1) ∩ {ω | detSeq^[s] (fun m => u (ω m)) k = z ω}) ≤
          ENNReal.ofReal (C / Real.sqrt (k + 1 : ℝ)) * μ (H ∩ G k))

private lemma antitone_of_succ_subset {G : ℕ → Set Ω} (hG : ∀ m, G (m + 1) ⊆ G m) :
    ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → G m₂ ⊆ G m₁ := by
  intro m₁ m₂ h
  induction h with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact (hG _).trans ih

private lemma measure_le_ofReal_of_card_le {M : ℕ} {E : Set Ω} (hE : DependsOn M E)
    {R : ℝ} (_hR : 0 ≤ R)
    (hcard : ((Finset.univ.filter fun p : Fin M → Bool => extPrefix M p ∈ E).card : ℝ) ≤
      R * (2 : ℝ) ^ M) :
    μ E ≤ ENNReal.ofReal R := by
  rw [dependsOn_measure_eq_card hE]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hdiv : ((Finset.univ.filter fun p : Fin M → Bool => extPrefix M p ∈ E).card : ℝ) /
      (2 : ℝ) ^ M ≤ R := (div_le_iff₀ h2pos).mpr hcard
  calc
    ((Finset.univ.filter fun p : Fin M → Bool => extPrefix M p ∈ E).card : ℝ≥0∞) /
        (2 : ℝ≥0∞) ^ M
        = ENNReal.ofReal (((Finset.univ.filter fun p : Fin M → Bool => extPrefix M p ∈ E).card : ℝ) /
            (2 : ℝ) ^ M) := by
          rw [ENNReal.ofReal_div_of_pos h2pos]
          simp [ENNReal.ofReal_natCast, ENNReal.ofReal_pow]
    _ ≤ ENNReal.ofReal R := ENNReal.ofReal_le_ofReal hdiv

private def appendPrefix {M K : ℕ} (p : Fin M → Bool) (q : Fin K → Bool) :
    Fin (M + K) → Bool :=
  fun i => if h : i.val < M then p ⟨i.val, h⟩ else q ⟨i.val - M, by omega⟩

private lemma measure_cyl_inter_le_ofReal {M K : ℕ} (p : Fin M → Bool) {E : Set Ω}
    (hE : DependsOn (M + K) E) {R : ℝ} (_hR : 0 ≤ R)
    (hcard : ((Finset.univ.filter fun q : Fin K → Bool =>
        extPrefix (M + K) (appendPrefix p q) ∈ E).card : ℝ) ≤ R * (2 : ℝ) ^ K) :
    μ (cyl M p ∩ E) ≤ ENNReal.ofReal R * μ (cyl M p) := by
  have hdep : DependsOn (M + K) (cyl M p ∩ E) :=
    dependsOn_inter (dependsOn_mono (Nat.le_add_right M K) (dependsOn_cyl M p)) hE
  rw [dependsOn_measure_eq_card hdep, μ_cyl]
  have hcard_eq : (Finset.univ.filter fun r : Fin (M + K) → Bool =>
        extPrefix (M + K) r ∈ cyl M p ∩ E).card =
      (Finset.univ.filter fun q : Fin K → Bool =>
        extPrefix (M + K) (appendPrefix p q) ∈ E).card := by
    apply Finset.card_bij (fun r _ => fun j : Fin K => r ⟨M + j.val, by omega⟩)
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff] at hr ⊢
      have hrp : ∀ i : Fin M, r ⟨i.val, by omega⟩ = p i := by
        intro i
        have hi := congrFun hr.1 i
        simpa [restr, extPrefix, show i.val < M + K by omega] using hi
      have heq : appendPrefix p (fun j : Fin K => r ⟨M + j.val, by omega⟩) = r := by
        ext ⟨idx, hidx⟩
        dsimp [appendPrefix]
        split_ifs with h
        · exact (hrp ⟨idx, h⟩).symm
        · congr 1; ext; dsimp; omega
      rw [heq]; exact hr.2
    · intro r₁ hr₁ r₂ hr₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff] at hr₁ hr₂
      ext ⟨idx, hidx⟩
      by_cases h : idx < M
      · have h1 := congrFun hr₁.1 ⟨idx, h⟩
        have h2 := congrFun hr₂.1 ⟨idx, h⟩
        simp only [restr, extPrefix, show idx < M + K by omega, dite_true] at h1 h2
        exact h1.trans h2.symm
      · have h3 := congrFun heq ⟨idx - M, by omega⟩
        have heq_idx : M + (idx - M) = idx := by omega
        simpa [heq_idx] using h3
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨appendPrefix p q, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff]
        refine ⟨?_, hq⟩
        ext i
        simp [restr, extPrefix, appendPrefix, show i.val < M + K by omega, i.isLt]
      · ext j
        simp only [appendPrefix, show ¬ (M + j.val < M) by omega, dite_false]
        congr 1; ext; dsimp; omega
  have hcard_eq' :
      ((Finset.univ.filter fun p_1 : Fin (M + K) → Bool =>
          extPrefix (M + K) p_1 ∈ cyl M p ∩ E).card : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (M + K) =
      ((Finset.univ.filter fun q : Fin K → Bool =>
          extPrefix (M + K) (appendPrefix p q) ∈ E).card : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (M + K) := by
    congr 1; exact_mod_cast hcard_eq
  refine Eq.trans_le (b := ((Finset.univ.filter fun q : Fin K → Bool =>
      extPrefix (M + K) (appendPrefix p q) ∈ E).card : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (M + K)) ?_ ?_
  · convert hcard_eq' using 2
    congr 1; congr 1; ext x; simp
  have h2K : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  have hdiv : ((Finset.univ.filter fun q : Fin K → Bool =>
      extPrefix (M + K) (appendPrefix p q) ∈ E).card : ℝ) / (2 : ℝ) ^ K ≤ R :=
    (div_le_iff₀ h2K).mpr hcard
  calc
    ((Finset.univ.filter fun q : Fin K → Bool =>
        extPrefix (M + K) (appendPrefix p q) ∈ E).card : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (M + K)
        = (((Finset.univ.filter fun q : Fin K → Bool =>
            extPrefix (M + K) (appendPrefix p q) ∈ E).card : ℝ≥0∞) / (2 : ℝ≥0∞) ^ K) *
            ((2 : ℝ≥0∞) ^ M)⁻¹ := by
          rw [pow_add, div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inl (by positivity))
            (Or.inl (by simp)), mul_comm ((2 : ℝ≥0∞) ^ M)⁻¹, mul_assoc]
    _ = ENNReal.ofReal (((Finset.univ.filter fun q : Fin K → Bool =>
            extPrefix (M + K) (appendPrefix p q) ∈ E).card : ℝ) / (2 : ℝ) ^ K) *
            ((2 : ℝ≥0∞) ^ M)⁻¹ := by
          rw [ENNReal.ofReal_div_of_pos h2K]
          simp [ENNReal.ofReal_natCast, ENNReal.ofReal_pow]
    _ ≤ ENNReal.ofReal R * ((2 : ℝ≥0∞) ^ M)⁻¹ := by gcongr

private lemma exists_orth_of_ne_top {m : ℕ} (W : Submodule ℝ (Fin m → ℝ)) (hW : W ≠ ⊤) :
    ∃ w : Fin m → ℝ, w ≠ 0 ∧ ∀ v ∈ W, ∑ i, w i * v i = 0 := by
  classical
  let Q := (Fin m → ℝ) ⧸ W
  have : Nontrivial Q := Submodule.Quotient.nontrivial_iff.mpr hW
  obtain ⟨q₀, hq₀⟩ := exists_ne (0 : Q)
  let b := Module.Basis.ofVectorSpace ℝ Q
  have hrepr : b.repr q₀ ≠ 0 := by
    intro h; exact hq₀ (b.repr.injective (h.trans (map_zero _).symm))
  obtain ⟨idx, hidx⟩ := Finsupp.ne_iff.mp hrepr
  let φ : (Fin m → ℝ) →ₗ[ℝ] ℝ := (Finsupp.lapply idx).comp (b.repr.toLinearMap.comp W.mkQ)
  let w : Fin m → ℝ := fun i => φ (Pi.single i (1 : ℝ))
  have hφ_eq : ∀ v : Fin m → ℝ, φ v = ∑ i, w i * v i := by
    intro v
    have hv : v = ∑ i : Fin m, v i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, smul_eq_mul, w, mul_comm]
  refine ⟨w, ?_, ?_⟩
  · intro hw
    obtain ⟨v₀, hv₀⟩ := Submodule.Quotient.mk_surjective W q₀
    have h1 : φ v₀ = b.repr q₀ idx := by
      change (b.repr (Submodule.Quotient.mk v₀)) idx = b.repr q₀ idx
      rw [hv₀]
    have h2 : φ v₀ = 0 := by rw [hφ_eq, hw]; simp
    exact hidx (h1.symm.trans h2)
  · intro v hv
    rw [← hφ_eq]
    have hmk : W.mkQ v = 0 := LinearMap.mem_ker.mp (by rwa [Submodule.ker_mkQ])
    simp [φ, hmk]

private lemma linearIndependent_rows_of_col_span_eq_top {m n : ℕ} (M : Fin m → Fin n → ℝ)
    (hspan : Submodule.span ℝ (Set.range fun c : Fin n => fun r : Fin m => M r c) = ⊤) :
    LinearIndependent ℝ M := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  let φ : (Fin m → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => ∑ r : Fin m, g r * v r
      map_add' := fun v w => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by simp [Finset.mul_sum]; congr 1; ext r; ring }
  have hvan : ∀ v ∈ Submodule.span ℝ (Set.range fun c : Fin n => fun r : Fin m => M r c),
      φ v = 0 := by
    intro v hv
    have heq := LinearMap.eqOn_span (f := φ) (g := 0) (s := Set.range fun c : Fin n => fun r : Fin m => M r c) ?_ hv
    · simpa using heq
    · rintro _ ⟨c, rfl⟩
      have hgc := congrFun hg c
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hgc
      simpa [φ] using hgc
  have hi := hvan (Pi.single i 1) (by rw [hspan]; trivial)
  simpa [φ, Pi.single_apply] using hi

private lemma sparse_orth_implies_selectionBad {m n d : ℕ} (u : Bool → ℝ) (B : Fin m → Fin n → Bool)
    (hdm : d ≤ m) (w : Fin m → ℝ) (hw : w ≠ 0)
    (hcard : (Finset.univ.filter fun i : Fin m => w i ≠ 0).card ≤ d)
    (horth : ∀ j : Fin n, ∑ i : Fin m, w i * u (B i j) = 0) :
    ∃ s ∈ (Finset.univ : Finset (Fin m)).powersetCard d, selectionBad u s B = 1 := by
  classical
  let supp := Finset.univ.filter fun i : Fin m => w i ≠ 0
  obtain ⟨s, hs_sup, hs_card⟩ := Finset.exists_superset_card_eq hcard (by simpa using hdm)
  refine ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs_card⟩, ?_⟩
  unfold selectionBad
  rw [if_neg]
  intro hli
  have hsum : ∑ i : ↥s, w i.val • (u ∘ B i.val) = 0 := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, Pi.zero_apply]
    have hsum_all : ∑ i : Fin m, w i * u (B i j) = ∑ i ∈ s, w i * u (B i j) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ s)
      intro i _ his
      have hwi : w i = 0 := by
        by_contra hne
        exact his (hs_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
      simp [hwi]
    rw [Finset.sum_coe_sort s (fun i => w i * u (B i j)), ← hsum_all]
    exact horth j
  have hzero := Fintype.linearIndependent_iff.mp hli (fun i : ↥s => w i.val) hsum
  apply hw
  ext i
  by_cases hi : i ∈ s
  · exact hzero ⟨i, hi⟩
  · by_contra hne
    exact hi (hs_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))

private lemma orth_vec_count_le {m d : ℕ} (u : Bool → ℝ) (hu : Function.Injective u)
    (w : Fin m → ℝ) (hcard : d ≤ (Finset.univ.filter fun i : Fin m => w i ≠ 0).card) (z : ℝ) :
    ((Finset.univ.filter fun b : Fin m → Bool => (∑ i : Fin m, w i * u (b i)) = z).card : ℝ) ≤
      (1 / Real.sqrt (d + 1 : ℝ)) * (2 : ℝ) ^ m := by
  classical
  let supp := Finset.univ.filter fun i : Fin m => w i ≠ 0
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hcard
  have hdm : d ≤ m := by
    have := hS_card ▸ Finset.card_le_univ S
    simpa using this
  have hbc := binary_point_count_on (fun i b => w i * u b) S
    (fun i hi h => by
      have hwi : w i ≠ 0 := (Finset.mem_filter.mp (hS_sub hi)).2
      exact Bool.false_ne_true (hu (mul_left_cancel₀ hwi h))) z
  rw [Fintype.card_fin, hS_card] at hbc
  have hbcR : ((Finset.univ.filter fun b : Fin m → Bool =>
      (∑ i : Fin m, w i * u (b i)) = z).card : ℝ) ≤
      (2 : ℝ) ^ (m - d) * (d.choose (d / 2) : ℝ) := by exact_mod_cast hbc
  have hcb := central_binom_div_two_pow_le d
  have h2d : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have hcb' : (d.choose (d / 2) : ℝ) ≤ (1 / Real.sqrt (d + 1 : ℝ)) * (2 : ℝ) ^ d :=
    (div_le_iff₀ h2d).mp hcb
  calc
    ((Finset.univ.filter fun b : Fin m → Bool =>
        (∑ i : Fin m, w i * u (b i)) = z).card : ℝ)
        ≤ (2 : ℝ) ^ (m - d) * (d.choose (d / 2) : ℝ) := hbcR
    _ ≤ (2 : ℝ) ^ (m - d) * ((1 / Real.sqrt (d + 1 : ℝ)) * (2 : ℝ) ^ d) := by gcongr
    _ = (1 / Real.sqrt (d + 1 : ℝ)) * ((2 : ℝ) ^ (m - d) * (2 : ℝ) ^ d) := by ring
    _ = (1 / Real.sqrt (d + 1 : ℝ)) * (2 : ℝ) ^ m := by
          rw [← pow_add, Nat.sub_add_cancel hdm]

private def colSpan (u : Bool → ℝ) {m r : ℕ} (V₀ : Submodule ℝ (Fin m → ℝ))
    (C : Fin r → Fin m → Bool) (k : ℕ) : Submodule ℝ (Fin m → ℝ) :=
  V₀ ⊔ Submodule.span ℝ {v | ∃ j : Fin r, j.val < k ∧ v = u ∘ C j}

private def isStall (u : Bool → ℝ) {m r : ℕ} (V₀ : Submodule ℝ (Fin m → ℝ))
    (C : Fin r → Fin m → Bool) (t : Fin r) : Prop :=
  colSpan u V₀ C t.val ≠ ⊤ ∧ (u ∘ C t) ∈ colSpan u V₀ C t.val

private def snocEquiv (r m : ℕ) :
    (Fin r → Fin m → Bool) × (Fin m → Bool) ≃ (Fin (r + 1) → Fin m → Bool) where
  toFun P t := if h : t.val < r then P.1 ⟨t.val, h⟩ else P.2
  invFun C := (fun t => C ⟨t.val, by omega⟩, C (Fin.last r))
  left_inv := by
    rintro ⟨C₀, c⟩
    ext t i <;> simp [Fin.last]
  right_inv := by
    intro C
    ext ⟨t, ht⟩ i
    dsimp
    split_ifs with h
    · rfl
    · have : t = r := by omega
      subst this; rfl

private lemma colSpan_snoc_of_le (u : Bool → ℝ) {m r : ℕ} (V₀ : Submodule ℝ (Fin m → ℝ))
    (C₀ : Fin r → Fin m → Bool) (c : Fin m → Bool) {k : ℕ} (hk : k ≤ r) :
    colSpan u V₀ (snocEquiv r m (C₀, c)) k = colSpan u V₀ C₀ k := by
  dsimp [colSpan]
  congr 2
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hjr : j.val < r := hj.trans_le hk
    refine ⟨⟨j.val, hjr⟩, hj, ?_⟩
    simp [snocEquiv, hjr]
  · rintro ⟨j, hj, rfl⟩
    refine ⟨⟨j.val, by omega⟩, hj, ?_⟩
    simp [snocEquiv, j.isLt]

private lemma stall_subset_count (m r d : ℕ) (u : Bool → ℝ) (hu : Function.Injective u)
    (V₀ : Submodule ℝ (Fin m → ℝ))
    (hdense : ∀ w : Fin m → ℝ, w ≠ 0 → (∀ v ∈ V₀, ∑ i, w i * v i = 0) →
      d ≤ (Finset.univ.filter fun i : Fin m => w i ≠ 0).card)
    (S : Finset (Fin r)) :
    ((Finset.univ.filter fun C : Fin r → Fin m → Bool =>
        ∀ t ∈ S, isStall u V₀ C t).card : ℝ) ≤
      ((1 / Real.sqrt (d + 1 : ℝ)) ^ S.card) * ((2 : ℝ) ^ m) ^ r := by
  classical
  induction r with
  | zero =>
    have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
    subst hS
    simp
  | succ r ih =>
    let S₀ : Finset (Fin r) := Finset.univ.filter (fun t : Fin r => t.castSucc ∈ S)
    have hS₀_mem : ∀ t : Fin r, t ∈ S₀ ↔ t.castSucc ∈ S := by
      intro t; simp [S₀]
    let goodC (C : Fin (r + 1) → Fin m → Bool) : Prop := ∀ t ∈ S, isStall u V₀ C t
    let good₀ (C₀ : Fin r → Fin m → Bool) : Prop := ∀ t ∈ S₀, isStall u V₀ C₀ t
    have hsplit : ∀ C₀ c,
        goodC (snocEquiv r m (C₀, c)) ↔
          good₀ C₀ ∧ (Fin.last r ∈ S → isStall u V₀ (snocEquiv r m (C₀, c)) (Fin.last r)) := by
      intro C₀ c
      constructor
      · intro h
        refine ⟨fun t ht => ?_, fun hlast => h (Fin.last r) hlast⟩
        have ht' := h t.castSucc ((hS₀_mem t).mp ht)
        unfold isStall at ht' ⊢
        rw [colSpan_snoc_of_le u V₀ C₀ c (by omega)] at ht'
        simpa [snocEquiv, t.isLt] using ht'
      · rintro ⟨h₀, hlast⟩ t ht
        by_cases htr : t.val < r
        · have ht_eq : t = (⟨t.val, htr⟩ : Fin r).castSucc := by ext; rfl
          rw [ht_eq] at ht ⊢
          have h1 := h₀ ⟨t.val, htr⟩ ((hS₀_mem _).mpr ht)
          unfold isStall at h1 ⊢
          rw [colSpan_snoc_of_le u V₀ C₀ c (by omega)]
          simpa [snocEquiv, htr] using h1
        · have ht_eq : t = Fin.last r := by ext; simp [Fin.last]; omega
          rw [ht_eq] at ht ⊢
          exact hlast ht
    have hcard_sum : ((Finset.univ.filter goodC).card : ℝ) =
        ∑ C₀ : Fin r → Fin m → Bool,
          if good₀ C₀ then
            ((Finset.univ.filter fun c : Fin m → Bool =>
              Fin.last r ∈ S → isStall u V₀ (snocEquiv r m (C₀, c)) (Fin.last r)).card : ℝ)
          else 0 := by
      have hnat : (Finset.univ.filter goodC).card =
          ∑ C₀ : Fin r → Fin m → Bool,
            if good₀ C₀ then
              (Finset.univ.filter fun c : Fin m → Bool =>
                Fin.last r ∈ S → isStall u V₀ (snocEquiv r m (C₀, c)) (Fin.last r)).card
            else 0 := by
        rw [Finset.card_filter]
        rw [← Equiv.sum_comp (snocEquiv r m) (fun C => if goodC C then 1 else 0)]
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro C₀ _
        by_cases h0 : good₀ C₀
        · simp only [h0, ite_true, hsplit, true_and, Finset.card_filter]
        · simp [h0, hsplit]
      exact_mod_cast hnat
    have hcard_S : S.card = S₀.card + (if Fin.last r ∈ S then 1 else 0) := by
      have hbij : S₀.card = (S.erase (Fin.last r)).card := by
        apply Finset.card_bij (fun t _ => t.castSucc)
        · intro t ht
          exact Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last t, (hS₀_mem t).mp ht⟩
        · intro t₁ _ t₂ _ h; exact Fin.castSucc_injective r h
        · intro t ht
          obtain ⟨hne, htS⟩ := Finset.mem_erase.mp ht
          have hlt : t.val < r := by
            have := t.isLt
            have : t.val ≠ r := fun h => hne (by ext; simpa [Fin.last] using h)
            omega
          exact ⟨⟨t.val, hlt⟩, (hS₀_mem _).mpr htS, by ext; rfl⟩
      rw [hbij]
      split_ifs with hlast
      · exact (Finset.card_erase_add_one hlast).symm
      · rw [Finset.erase_eq_of_notMem hlast, add_zero]
    rw [hcard_sum]
    by_cases hlast : Fin.last r ∈ S
    · have hfiber : ∀ C₀ : Fin r → Fin m → Bool,
          ((Finset.univ.filter fun c : Fin m → Bool =>
            Fin.last r ∈ S → isStall u V₀ (snocEquiv r m (C₀, c)) (Fin.last r)).card : ℝ) ≤
            (1 / Real.sqrt (d + 1 : ℝ)) * (2 : ℝ) ^ m := by
        intro C₀
        let Vr := colSpan u V₀ C₀ r
        by_cases htop : Vr = ⊤
        · have hemp : (Finset.univ.filter fun c : Fin m → Bool =>
              Fin.last r ∈ S → isStall u V₀ (snocEquiv r m (C₀, c)) (Fin.last r)) = ∅ := by
            ext c
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            intro h
            have hs := h hlast
            unfold isStall at hs
            rw [Fin.val_last, colSpan_snoc_of_le u V₀ C₀ c le_rfl] at hs
            exact hs.1 htop
          rw [hemp]; simp
        · obtain ⟨w, hw_ne, hw_orth⟩ := exists_orth_of_ne_top Vr htop
          have hw_V₀ : ∀ v ∈ V₀, ∑ i, w i * v i = 0 := fun v hv =>
            hw_orth v (Submodule.mem_sup_left hv)
          have hwd : d ≤ (Finset.univ.filter fun i : Fin m => w i ≠ 0).card :=
            hdense w hw_ne hw_V₀
          have hsub : (Finset.univ.filter fun c : Fin m → Bool =>
              Fin.last r ∈ S → isStall u V₀ (snocEquiv r m (C₀, c)) (Fin.last r)) ⊆
              (Finset.univ.filter fun c : Fin m → Bool => (∑ i : Fin m, w i * u (c i)) = 0) := by
            intro c hc
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
            have hs := hc hlast
            unfold isStall at hs
            rw [Fin.val_last, colSpan_snoc_of_le u V₀ C₀ c le_rfl] at hs
            have hsc : snocEquiv r m (C₀, c) (Fin.last r) = c := by simp [snocEquiv, Fin.last]
            rw [hsc] at hs
            exact hw_orth (u ∘ c) hs.2
          have hle : ((Finset.univ.filter fun c : Fin m → Bool =>
              Fin.last r ∈ S → isStall u V₀ (snocEquiv r m (C₀, c)) (Fin.last r)).card : ℝ) ≤
              ((Finset.univ.filter fun c : Fin m → Bool =>
                (∑ i : Fin m, w i * u (c i)) = 0).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
          exact hle.trans (orth_vec_count_le u hu w hwd 0)
      calc
        ∑ C₀ : Fin r → Fin m → Bool,
            (if good₀ C₀ then ((Finset.univ.filter fun c : Fin m → Bool =>
              Fin.last r ∈ S → isStall u V₀ (snocEquiv r m (C₀, c)) (Fin.last r)).card : ℝ) else 0)
            ≤ ∑ C₀ : Fin r → Fin m → Bool,
                if good₀ C₀ then (1 / Real.sqrt (d + 1 : ℝ)) * (2 : ℝ) ^ m else 0 := by
              apply Finset.sum_le_sum; intro C₀ _; split_ifs <;> [exact hfiber C₀; exact le_rfl]
        _ = ((Finset.univ.filter good₀).card : ℝ) * ((1 / Real.sqrt (d + 1 : ℝ)) * (2 : ℝ) ^ m) := by
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        _ ≤ (((1 / Real.sqrt (d + 1 : ℝ)) ^ S₀.card) * ((2 : ℝ) ^ m) ^ r) *
              ((1 / Real.sqrt (d + 1 : ℝ)) * (2 : ℝ) ^ m) := by
              gcongr; exact ih S₀
        _ = ((1 / Real.sqrt (d + 1 : ℝ)) ^ S.card) * ((2 : ℝ) ^ m) ^ (r + 1) := by
              rw [hcard_S, if_pos hlast, pow_succ, pow_succ]; ring
    · have hfiber : ∀ C₀ : Fin r → Fin m → Bool,
          ((Finset.univ.filter fun c : Fin m → Bool =>
            Fin.last r ∈ S → isStall u V₀ (snocEquiv r m (C₀, c)) (Fin.last r)).card : ℝ) =
            (2 : ℝ) ^ m := by
        intro C₀
        have : (Finset.univ.filter fun c : Fin m → Bool =>
            Fin.last r ∈ S → isStall u V₀ (snocEquiv r m (C₀, c)) (Fin.last r)) = Finset.univ := by
          ext c; simp [hlast]
        rw [this]; simp
      calc
        ∑ C₀ : Fin r → Fin m → Bool,
            (if good₀ C₀ then ((Finset.univ.filter fun c : Fin m → Bool =>
              Fin.last r ∈ S → isStall u V₀ (snocEquiv r m (C₀, c)) (Fin.last r)).card : ℝ) else 0)
            = ((Finset.univ.filter good₀).card : ℝ) * (2 : ℝ) ^ m := by
              simp_rw [hfiber]
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        _ ≤ (((1 / Real.sqrt (d + 1 : ℝ)) ^ S₀.card) * ((2 : ℝ) ^ m) ^ r) * (2 : ℝ) ^ m := by
              gcongr; exact ih S₀
        _ = ((1 / Real.sqrt (d + 1 : ℝ)) ^ S.card) * ((2 : ℝ) ^ m) ^ (r + 1) := by
              rw [hcard_S, if_neg hlast, add_zero, pow_succ]; ring

private lemma colSpan_mono (u : Bool → ℝ) {m r : ℕ} (V₀ : Submodule ℝ (Fin m → ℝ))
    (C : Fin r → Fin m → Bool) : Monotone (colSpan u V₀ C) := by
  intro a b hab
  apply sup_le_sup_left
  apply Submodule.span_mono
  rintro v ⟨j, hj, rfl⟩
  exact ⟨j, hj.trans_le hab, rfl⟩

private lemma rank_lt_implies_three_stalls {m r ℓ : ℕ} (u : Bool → ℝ)
    (V₀ : Submodule ℝ (Fin m → ℝ)) (C : Fin r → Fin m → Bool)
    (hV₀ : m ≤ Module.finrank ℝ V₀ + ℓ) (hr : ℓ + 2 ≤ r)
    (hne : colSpan u V₀ C r ≠ ⊤) :
    ∃ S ∈ (Finset.univ : Finset (Fin r)).powersetCard 3, ∀ t ∈ S, isStall u V₀ C t := by
  classical
  have hstep : ∀ k ≤ r,
      Module.finrank ℝ V₀ + k ≤
        Module.finrank ℝ (colSpan u V₀ C k) +
          ((Finset.univ : Finset (Fin r)).filter fun t => t.val < k ∧ isStall u V₀ C t).card := by
    intro k hk
    induction k with
    | zero =>
      simp only [add_zero, Nat.not_lt_zero, false_and, Finset.filter_false, Finset.card_empty]
      exact Submodule.finrank_mono le_sup_left
    | succ k ih =>
      have hk_le : k ≤ r := by omega
      have ih' := ih hk_le
      let t : Fin r := ⟨k, hk⟩
      have hne_k : colSpan u V₀ C k ≠ ⊤ := fun h =>
        hne (top_unique (h ▸ colSpan_mono u V₀ C hk_le))
      have hsub_filter :
          ((Finset.univ : Finset (Fin r)).filter fun j => j.val < k ∧ isStall u V₀ C j) ⊆
          ((Finset.univ : Finset (Fin r)).filter fun j => j.val < k + 1 ∧ isStall u V₀ C j) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact ⟨by omega, hj.2⟩
      by_cases hmem : (u ∘ C t) ∈ colSpan u V₀ C k
      · have hst : isStall u V₀ C t := ⟨hne_k, hmem⟩
        have hnot : t ∉ (Finset.univ.filter fun j : Fin r => j.val < k ∧ isStall u V₀ C j) := by
          simp [t]
        have hins : insert t ((Finset.univ : Finset (Fin r)).filter fun j =>
              j.val < k ∧ isStall u V₀ C j) ⊆
            (Finset.univ : Finset (Fin r)).filter fun j =>
              j.val < k + 1 ∧ isStall u V₀ C j := by
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj'
          · simp [t, hst]
          · exact hsub_filter hj'
        have hcard_inc :
            ((Finset.univ : Finset (Fin r)).filter fun j => j.val < k ∧ isStall u V₀ C j).card + 1 ≤
            ((Finset.univ : Finset (Fin r)).filter fun j => j.val < k + 1 ∧ isStall u V₀ C j).card := by
          rw [← Finset.card_insert_of_notMem hnot]
          exact Finset.card_le_card hins
        have hfr : Module.finrank ℝ (colSpan u V₀ C k) ≤ Module.finrank ℝ (colSpan u V₀ C (k + 1)) :=
          Submodule.finrank_mono (colSpan_mono u V₀ C (Nat.le_succ k))
        omega
      · have hlt_sub : colSpan u V₀ C k < colSpan u V₀ C (k + 1) := by
          refine lt_of_le_of_ne (colSpan_mono u V₀ C (Nat.le_succ k)) ?_
          intro heq
          apply hmem
          rw [heq]
          exact Submodule.mem_sup_right (Submodule.subset_span ⟨t, by simp [t], rfl⟩)
        have hfr : Module.finrank ℝ (colSpan u V₀ C k) < Module.finrank ℝ (colSpan u V₀ C (k + 1)) :=
          Submodule.finrank_lt_finrank_of_lt hlt_sub
        have hcard_le := Finset.card_le_card hsub_filter
        omega
  have hfinal := hstep r le_rfl
  have hlt_top : Module.finrank ℝ (colSpan u V₀ C r) < m := by
    have hlt := Submodule.finrank_lt hne
    simpa [Module.finrank_fin_fun] using hlt
  have hbad_eq : ((Finset.univ : Finset (Fin r)).filter fun t => t.val < r ∧ isStall u V₀ C t) =
      (Finset.univ : Finset (Fin r)).filter (fun t => isStall u V₀ C t) := by
    ext t; simp
  rw [hbad_eq] at hfinal
  have hcard3 : 3 ≤ ((Finset.univ : Finset (Fin r)).filter (fun t => isStall u V₀ C t)).card := by
    omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hcard3
  refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS_card⟩, ?_⟩
  intro t ht
  exact (Finset.mem_filter.mp (hS_sub ht)).2

private def matEquiv (m n : ℕ) (hn : 0 < n) :
    (Fin (m * n) → Bool) ≃ (Fin m → Fin n → Bool) where
  toFun p r c := p ⟨r.val * n + c.val, by
    calc r.val * n + c.val < (r.val + 1) * n := by rw [Nat.add_mul, Nat.one_mul]; omega
    _ ≤ m * n := Nat.mul_le_mul_right n r.isLt⟩
  invFun B i := B ⟨i.val / n, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq i.isLt (Nat.mul_comm m n))⟩
    ⟨i.val % n, Nat.mod_lt _ hn⟩
  left_inv p := by
    ext ⟨i, hi⟩
    dsimp
    congr 1; ext; dsimp
    rw [Nat.mul_comm, Nat.div_add_mod]
  right_inv B := by
    ext r c
    dsimp
    have hd : (r.val * n + c.val) / n = r.val := by
      rw [Nat.mul_comm r.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt c.isLt, Nat.add_zero]
    have hm : (r.val * n + c.val) % n = c.val := by
      rw [Nat.mul_comm r.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
    congr 1 <;> ext <;> [exact hd; exact hm]

private def splitColsEquiv (m q r : ℕ) :
    (Fin m → Fin (q + r) → Bool) ≃ (Fin m → Fin q → Bool) × (Fin r → Fin m → Bool) where
  toFun B := (fun i j => B i ⟨j.val, by omega⟩, fun t i => B i ⟨q + t.val, by omega⟩)
  invFun P i j := if h : j.val < q then P.1 i ⟨j.val, h⟩ else P.2 ⟨j.val - q, by omega⟩ i
  left_inv B := by
    ext i ⟨j, hj⟩
    dsimp
    split_ifs with h
    · rfl
    · congr 1; ext; dsimp; omega
  right_inv := by
    rintro ⟨A₀, C⟩
    ext i j <;> simp [show ¬ (q + i.val < q) by omega]

private def topRows (u : Bool → ℝ) (n : ℕ) (ω : Ω) : Fin (n - 2) → Fin n → ℝ :=
  fun r c => u (ω (r.val * n + c.val))

private def goodTopEvent (u : Bool → ℝ) (n : ℕ) : Set Ω :=
  {ω | LinearIndependent ℝ (topRows u n ω) ∧
    ∀ w : Fin n → ℝ, w ≠ 0 →
      (∀ r : Fin (n - 2), ∑ c : Fin n, topRows u n ω r c * w c = 0) →
      n / 8 < (Finset.univ.filter fun c : Fin n => w c ≠ 0).card}

private lemma dependsOn_goodTopEvent (u : Bool → ℝ) (n : ℕ) :
    DependsOn ((n - 2) * n) (goodTopEvent u n) := by
  intro ω ω' h
  have htop : topRows u n ω = topRows u n ω' := by
    ext r c
    apply congrArg u
    apply h
    calc r.val * n + c.val < (r.val + 1) * n := by rw [Nat.add_mul, Nat.one_mul]; omega
    _ ≤ (n - 2) * n := Nat.mul_le_mul_right n r.isLt
  simp only [goodTopEvent, Set.mem_ofPred_eq, htop]

private noncomputable def baseErr (n : ℕ) : ℝ :=
  1 / (n : ℝ) ^ 4 +
  16 * (n : ℝ) ^ 4 * ((7 : ℝ) / 8) ^ (n - 2) +
  ((4 * (Nat.log 2 n : ℝ) + 6) ^ 3) / ((((n - 2) / 8 : ℕ) + 1 : ℝ) ^ (3 / 2 : ℝ)) +
  4 * ((7 : ℝ) / 8) ^ n

private lemma baseErr_nonneg (n : ℕ) : 0 ≤ baseErr n := by
  unfold baseErr; positivity

private lemma summable_baseErr : Summable baseErr := by
  unfold baseErr
  have h1 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 4) := by
    simp only [one_div]
    exact (Real.summable_nat_pow_inv (p := 4)).mpr (by norm_num)
  have h2 : Summable (fun n : ℕ => 16 * (n : ℝ) ^ 4 * ((7 : ℝ) / 8) ^ (n - 2)) := by
    rw [← summable_nat_add_iff 2]
    have hdom : Summable (fun k : ℕ => 16 * (64 / 49 : ℝ) * (((k + 2 : ℕ) : ℝ) ^ 4 * ((7 : ℝ) / 8) ^ (k + 2))) := by
      have hs := (summable_nat_add_iff 2).mpr summable_pow4_mul_seven_eighths
      exact hs.mul_left _
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hdom
    have hpow : ((7 : ℝ) / 8) ^ (k + 2) = (49 / 64 : ℝ) * ((7 : ℝ) / 8) ^ k := by
      rw [pow_add]; ring
    rw [show k + 2 - 2 = k by omega, hpow]; ring_nf; exact le_rfl
  have h3 := summable_log_cube_div_rpow
  have h4 : Summable (fun n : ℕ => 4 * ((7 : ℝ) / 8) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  exact ((h1.add h2).add h3).add h4

private lemma four_mul_log_add_six_le {n : ℕ} (hn : 64 ≤ n) :
    4 * Nat.log 2 n + 6 ≤ n := by
  have haux : ∀ k ≥ 6, 4 * k + 6 ≤ 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have : 4 ≤ 2 ^ k := by
        calc 4 ≤ 2 ^ 6 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      rw [pow_succ]; omega
  have hlog6 : 6 ≤ Nat.log 2 n := by
    exact Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  exact (haux (Nat.log 2 n) hlog6).trans (Nat.pow_log_le_self 2 (by omega))

private lemma goodTopEvent_compl_le (u : Bool → ℝ) (hu : Function.Injective u)
    {n : ℕ} (hn : 64 ≤ n) :
    μ (goodTopEvent u n)ᶜ ≤ ENNReal.ofReal (baseErr n) := by
  classical
  set m := n - 2
  set ℓ := 4 * Nat.log 2 n + 4
  have hℓm : ℓ ≤ m := by have := four_mul_log_add_six_le hn; omega
  set q := m - ℓ
  set r := ℓ + 2
  have hqr : q + r = n := by omega
  have hqℓ : q + ℓ = m := by omega
  set d' := m / 8
  set d := n / 8
  have hn_pos : 0 < n := by omega
  have hdep : DependsOn (m * n) (goodTopEvent u n)ᶜ := dependsOn_compl (dependsOn_goodTopEvent u n)
  apply measure_le_ofReal_of_card_le hdep (baseErr_nonneg n)
  -- Transfer count on `Fin (m * n) → Bool` to `Fin m → Fin n → Bool` via `matEquiv`.
  let E_mat (B : Fin m → Fin n → Bool) : Prop :=
    ¬ LinearIndependent ℝ (fun i j => u (B i j)) ∨
    ∃ w : Fin n → ℝ, w ≠ 0 ∧ (∀ i : Fin m, ∑ j : Fin n, u (B i j) * w j = 0) ∧
      (Finset.univ.filter fun j : Fin n => w j ≠ 0).card ≤ d
  have hcard_eq : (Finset.univ.filter fun p : Fin (m * n) → Bool =>
      extPrefix (m * n) p ∈ (goodTopEvent u n)ᶜ).card =
      (Finset.univ.filter E_mat).card := by
    apply Finset.card_bij (fun p _ => matEquiv m n hn_pos p)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_compl_iff,
        goodTopEvent, Set.mem_ofPred_eq, not_and_or, not_forall, not_lt] at hp ⊢
      have htop : topRows u n (extPrefix (m * n) p) = fun i j => u (matEquiv m n hn_pos p i j) := by
        ext i j
        have hlt : i.val * n + j.val < m * n := by
          calc i.val * n + j.val < (i.val + 1) * n := by rw [Nat.add_mul, Nat.one_mul]; omega
          _ ≤ m * n := Nat.mul_le_mul_right n i.isLt
        simp [topRows, extPrefix, matEquiv, hlt]
      rw [htop] at hp
      rcases hp with h1 | ⟨w, hw1, hw2, hw3⟩
      · exact Or.inl h1
      · exact Or.inr ⟨w, hw1, hw2, hw3⟩
    · intro p₁ _ p₂ _ h; exact (matEquiv m n hn_pos).injective h
    · intro B hB
      refine ⟨(matEquiv m n hn_pos).symm B, ?_, (matEquiv m n hn_pos).apply_symm_apply B⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_compl_iff,
        goodTopEvent, Set.mem_ofPred_eq, not_and_or, not_forall, not_lt] at hB ⊢
      have htop : topRows u n (extPrefix (m * n) ((matEquiv m n hn_pos).symm B)) =
          fun i j => u (B i j) := by
        ext i j
        have hlt : i.val * n + j.val < m * n := by
          calc i.val * n + j.val < (i.val + 1) * n := by rw [Nat.add_mul, Nat.one_mul]; omega
          _ ≤ m * n := Nat.mul_le_mul_right n i.isLt
        have hback := congrFun (congrFun ((matEquiv m n hn_pos).apply_symm_apply B) i) j
        simpa [topRows, extPrefix, matEquiv, hlt] using congrArg u hback
      rw [htop]
      rcases hB with h1 | ⟨w, hw1, hw2, hw3⟩
      · exact Or.inl h1
      · exact Or.inr ⟨w, hw1, hw2, hw3⟩
  refine Eq.trans_le (by convert congrArg (Nat.cast (R := ℝ)) hcard_eq) ?_
  -- Split `E_mat` into Condition 1 failure (rank defect) and Condition 2 failure (sparse column normal).
  let Bad1 (B : Fin m → Fin n → Bool) : Prop :=
    ¬ LinearIndependent ℝ (fun i j => u (B i j))
  let Bad2 (B : Fin m → Fin n → Bool) : Prop :=
    ∃ w : Fin n → ℝ, w ≠ 0 ∧ (∀ i : Fin m, ∑ j : Fin n, u (B i j) * w j = 0) ∧
      (Finset.univ.filter fun j : Fin n => w j ≠ 0).card ≤ d
  have hsplit12 : ((Finset.univ.filter E_mat).card : ℝ) ≤
      ((Finset.univ.filter Bad1).card : ℝ) + ((Finset.univ.filter Bad2).card : ℝ) := by
    have hnat : (Finset.univ.filter E_mat).card ≤
        (Finset.univ.filter Bad1).card + (Finset.univ.filter Bad2).card := by
      calc (Finset.univ.filter E_mat).card
          = (Finset.univ.filter Bad1 ∪ Finset.univ.filter Bad2).card := by
            congr 1; ext B; simp [E_mat, Bad1, Bad2]
        _ ≤ (Finset.univ.filter Bad1).card + (Finset.univ.filter Bad2).card :=
            Finset.card_union_le _ _
    exact_mod_cast hnat
  -- Bound `Bad2`: transpose B and apply `small_row_selection_count n m d`.
  have hBad2 : ((Finset.univ.filter Bad2).card : ℝ) ≤ 4 * ((7 : ℝ) / 8) ^ n * (2 : ℝ) ^ (m * n) := by
    let transEquiv : (Fin m → Fin n → Bool) ≃ (Fin n → Fin m → Bool) :=
      { toFun := fun B j i => B i j
        invFun := fun B i j => B j i
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let sels := (Finset.univ : Finset (Fin n)).powersetCard d
    have hsub : (Finset.univ.filter Bad2).card ≤
        ∑ B : Fin n → Fin m → Bool, if ∃ s ∈ sels, selectionBad u s B = 1 then 1 else 0 := by
      rw [Finset.card_filter, ← Equiv.sum_comp transEquiv.symm]
      apply Finset.sum_le_sum
      intro B _
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2
        rcases h1 with ⟨w, hw, horth, hcard⟩
        exact sparse_orth_implies_selectionBad u B (by omega) w hw hcard
          (fun i => by simpa [transEquiv, mul_comm] using horth i)
      · exact Nat.zero_le _
      · exact le_rfl
    have hcnt := small_row_selection_count n m d u hu
    have hcnt' : (Finset.univ.filter Bad2).card * 2 ^ m ≤ n.choose d * ((2 ^ m) ^ n * 2 ^ d) :=
      (Nat.mul_le_mul_right _ hsub).trans hcnt
    have hcntR : ((Finset.univ.filter Bad2).card : ℝ) * (2 : ℝ) ^ m ≤
        (n.choose d : ℝ) * (((2 : ℝ) ^ m) ^ n * (2 : ℝ) ^ d) := by exact_mod_cast hcnt'
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hpow_mn : ((2 : ℝ) ^ m) ^ n = (2 : ℝ) ^ (m * n) := by rw [← pow_mul]
    have hcho := choose_mul_two_pow_div_le (n := n) (d := d) (by omega)
    have h2n_eq : (2 : ℝ) ^ n = 4 * (2 : ℝ) ^ m := by
      rw [show n = m + 2 by omega, pow_add]; ring
    rw [hpow_mn] at hcntR
    have hstep1 : ((Finset.univ.filter Bad2).card : ℝ) ≤
        ((n.choose d : ℝ) * (2 : ℝ) ^ d / (2 : ℝ) ^ m) * (2 : ℝ) ^ (m * n) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h2m_pos]
      linarith
    have hstep2 : (n.choose d : ℝ) * (2 : ℝ) ^ d / (2 : ℝ) ^ m =
        4 * ((n.choose d : ℝ) * (2 : ℝ) ^ d / (2 : ℝ) ^ n) := by
      rw [h2n_eq]; field_simp
    calc
      ((Finset.univ.filter Bad2).card : ℝ)
          ≤ 4 * ((n.choose d : ℝ) * (2 : ℝ) ^ d / (2 : ℝ) ^ n) * (2 : ℝ) ^ (m * n) := by
            rw [← hstep2]; exact hstep1
      _ ≤ 4 * ((7 : ℝ) / 8) ^ n * (2 : ℝ) ^ (m * n) := by gcongr
  -- Bound `Bad1`: reindex columns `Fin n ≃ Fin (q + r)`, split into `(A₀, C)` via `splitColsEquiv`.
  have hBad1 : ((Finset.univ.filter Bad1).card : ℝ) ≤
      (1 / (n : ℝ) ^ 4 + 16 * (n : ℝ) ^ 4 * ((7 : ℝ) / 8) ^ m +
        ((4 * (Nat.log 2 n : ℝ) + 6) ^ 3) / (((d' : ℝ) + 1) ^ (3 / 2 : ℝ))) *
      (2 : ℝ) ^ (m * n) := by
    let eCol : Fin (q + r) ≃ Fin n := finCongr hqr
    let reidx : (Fin m → Fin (q + r) → Bool) ≃ (Fin m → Fin n → Bool) :=
      Equiv.piCongrRight (fun _ => Equiv.arrowCongr eCol (Equiv.refl Bool))
    let totalEquiv : (Fin m → Fin q → Bool) × (Fin r → Fin m → Bool) ≃ (Fin m → Fin n → Bool) :=
      (splitColsEquiv m q r).symm.trans reidx
    let V₀of (A₀ : Fin m → Fin q → Bool) : Submodule ℝ (Fin m → ℝ) :=
      Submodule.span ℝ (Set.range fun j : Fin q => fun i : Fin m => u (A₀ i j))
    let B1 (A₀ : Fin m → Fin q → Bool) : Prop :=
      ¬ LinearIndependent ℝ (fun j : Fin q => fun i : Fin m => u (A₀ i j))
    let B2 (A₀ : Fin m → Fin q → Bool) : Prop :=
      ∃ w : Fin m → ℝ, w ≠ 0 ∧ (∀ v ∈ V₀of A₀, ∑ i : Fin m, w i * v i = 0) ∧
        (Finset.univ.filter fun i : Fin m => w i ≠ 0).card < d'
    let B3 (A₀ : Fin m → Fin q → Bool) (C : Fin r → Fin m → Bool) : Prop :=
      ¬ B1 A₀ ∧ ¬ B2 A₀ ∧ colSpan u (V₀of A₀) C r ≠ ⊤
    have hBad1_sub : ∀ A₀ C, Bad1 (totalEquiv (A₀, C)) → B1 A₀ ∨ B2 A₀ ∨ B3 A₀ C := by
      intro A₀ C hbad
      by_cases h1 : B1 A₀
      · exact Or.inl h1
      · by_cases h2 : B2 A₀
        · exact Or.inr (Or.inl h2)
        · refine Or.inr (Or.inr ⟨h1, h2, fun htop => hbad ?_⟩)
          apply linearIndependent_rows_of_col_span_eq_top
          rw [eq_top_iff, ← htop]
          refine sup_le ?_ ?_
          · rw [Submodule.span_le]
            rintro _ ⟨j, rfl⟩
            refine Submodule.subset_span ⟨eCol ⟨j.val, by omega⟩, ?_⟩
            ext i
            simp [totalEquiv, reidx, splitColsEquiv, eCol, j.isLt]
          · rw [Submodule.span_le]
            rintro _ ⟨t, _, rfl⟩
            refine Submodule.subset_span ⟨eCol ⟨q + t.val, by omega⟩, ?_⟩
            ext i
            simp [totalEquiv, reidx, splitColsEquiv, eCol, show ¬ (q + t.val < q) by omega]
    have hsum_le : ((Finset.univ.filter Bad1).card : ℝ) ≤
        ((Finset.univ.filter B1).card : ℝ) * ((2 : ℝ) ^ m) ^ r +
        ((Finset.univ.filter B2).card : ℝ) * ((2 : ℝ) ^ m) ^ r +
        ∑ A₀ : Fin m → Fin q → Bool,
          if ¬ B1 A₀ ∧ ¬ B2 A₀ then
            ((Finset.univ.filter fun C : Fin r → Fin m → Bool =>
              colSpan u (V₀of A₀) C r ≠ ⊤).card : ℝ)
          else 0 := by
      have hnat : (Finset.univ.filter Bad1).card ≤
          (Finset.univ.filter B1).card * (2 ^ m) ^ r +
          (Finset.univ.filter B2).card * (2 ^ m) ^ r +
          ∑ A₀ : Fin m → Fin q → Bool,
            if ¬ B1 A₀ ∧ ¬ B2 A₀ then
              (Finset.univ.filter fun C : Fin r → Fin m → Bool =>
                colSpan u (V₀of A₀) C r ≠ ⊤).card
            else 0 := by
        rw [Finset.card_filter, ← Equiv.sum_comp totalEquiv, Fintype.sum_prod_type]
        have hstep_sum : ∀ A₀,
            (∑ C : Fin r → Fin m → Bool, if Bad1 (totalEquiv (A₀, C)) then 1 else 0) ≤
            (if B1 A₀ then (2 ^ m) ^ r else 0) +
            (if B2 A₀ then (2 ^ m) ^ r else 0) +
            (if ¬ B1 A₀ ∧ ¬ B2 A₀ then
              (Finset.univ.filter fun C : Fin r → Fin m → Bool =>
                colSpan u (V₀of A₀) C r ≠ ⊤).card else 0) := by
          intro A₀
          by_cases h1 : B1 A₀
          · simp only [h1, ite_true, not_true_eq_false, false_and, ite_false, add_zero]
            have hle1 : (∑ C : Fin r → Fin m → Bool,
                if Bad1 (totalEquiv (A₀, C)) then 1 else 0) ≤ (2 ^ m) ^ r := by
              calc _ ≤ ∑ _C : Fin r → Fin m → Bool, 1 :=
                    Finset.sum_le_sum (fun _ _ => by split_ifs <;> omega)
                _ = (2 ^ m) ^ r := by simp
            omega
          · by_cases h2 : B2 A₀
            · simp only [h1, h2, ite_false, ite_true, zero_add, not_true_eq_false, and_false, add_zero]
              calc _ ≤ ∑ _C : Fin r → Fin m → Bool, 1 :=
                    Finset.sum_le_sum (fun _ _ => by split_ifs <;> omega)
                _ = (2 ^ m) ^ r := by simp
            · simp only [h1, h2, ite_false, not_false_eq_true, and_self, ite_true, zero_add]
              rw [Finset.card_filter]
              apply Finset.sum_le_sum
              intro C _
              split_ifs with hb hc
              · exact le_rfl
              · exfalso
                rcases hBad1_sub A₀ C hb with h | h | ⟨_, _, h⟩
                · exact h1 h
                · exact h2 h
                · exact hc h
              · exact Nat.zero_le _
              · exact le_rfl
        calc
          ∑ A₀, ∑ C, (if Bad1 (totalEquiv (A₀, C)) then 1 else 0)
              ≤ ∑ A₀, ((if B1 A₀ then (2 ^ m) ^ r else 0) +
                  (if B2 A₀ then (2 ^ m) ^ r else 0) +
                  (if ¬ B1 A₀ ∧ ¬ B2 A₀ then
                    (Finset.univ.filter fun C => colSpan u (V₀of A₀) C r ≠ ⊤).card else 0)) :=
                Finset.sum_le_sum (fun A₀ _ => hstep_sum A₀)
          _ = _ := by
                simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero,
                  add_zero, Finset.sum_const, smul_eq_mul]
                congr 2
                rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
      exact_mod_cast hnat
    have hpow_split : ((2 : ℝ) ^ q) ^ m * ((2 : ℝ) ^ m) ^ r = (2 : ℝ) ^ (m * n) := by
      rw [← pow_mul, ← pow_mul, ← pow_add, mul_comm q m, ← mul_add, hqr]
    -- Bound B1 via `rectangular_count_bound u hu q m`
    have hB1 : ((Finset.univ.filter B1).card : ℝ) * ((2 : ℝ) ^ m) ^ r ≤
        (1 / (n : ℝ) ^ 4) * (2 : ℝ) ^ (m * n) := by
      let transQ : (Fin m → Fin q → Bool) ≃ (Fin q → Fin m → Bool) :=
        { toFun := fun A j i => A i j, invFun := fun A i j => A j i,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      have hB1_eq : (Finset.univ.filter B1).card = dependentCount u q m := by
        rw [Finset.card_filter, ← Equiv.sum_comp transQ.symm]
        unfold dependentCount
        apply Finset.sum_congr rfl
        intro A _; simp [transQ, Function.comp_def]
      have hrc := rectangular_count_bound u hu q m
      have hrc' : (Finset.univ.filter B1).card * 2 ^ m ≤ (2 ^ m) ^ q * 2 ^ q := by
        rw [hB1_eq]; omega
      have hrcR : ((Finset.univ.filter B1).card : ℝ) * (2 : ℝ) ^ m ≤
          ((2 : ℝ) ^ m) ^ q * (2 : ℝ) ^ q := by exact_mod_cast hrc'
      have h2ℓ_ge : (n : ℝ) ^ 4 ≤ (2 : ℝ) ^ ℓ := by
        have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
        have h4 : n ^ 4 ≤ (2 ^ (Nat.log 2 n + 1)) ^ 4 := Nat.pow_le_pow_left hlt.le 4
        have h4' : n ^ 4 ≤ 2 ^ ℓ := by
          refine h4.trans_eq ?_; rw [← pow_mul]; congr 1; dsimp [ℓ]; omega
        exact_mod_cast h4'
      have h2m_eq : (2 : ℝ) ^ m = (2 : ℝ) ^ q * (2 : ℝ) ^ ℓ := by rw [← pow_add, hqℓ]
      have hB1_div : ((Finset.univ.filter B1).card : ℝ) ≤
          (1 / (n : ℝ) ^ 4) * ((2 : ℝ) ^ q) ^ m := by
        have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
        have h2ℓ_pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
        have hstep : ((Finset.univ.filter B1).card : ℝ) * (2 : ℝ) ^ ℓ ≤ ((2 : ℝ) ^ q) ^ m := by
          have hpow_mq : ((2 : ℝ) ^ m) ^ q = ((2 : ℝ) ^ q) ^ m := by
            rw [← pow_mul, ← pow_mul, mul_comm]
          rw [hpow_mq, h2m_eq] at hrcR
          nlinarith
        have hinv : (1 / (2 : ℝ) ^ ℓ) ≤ 1 / (n : ℝ) ^ 4 :=
          one_div_le_one_div_of_le (by positivity) h2ℓ_ge
        calc
          ((Finset.univ.filter B1).card : ℝ)
              ≤ (1 / (2 : ℝ) ^ ℓ) * ((2 : ℝ) ^ q) ^ m := by
                rw [one_div_mul_eq_div, le_div_iff₀ h2ℓ_pos]; exact hstep
          _ ≤ (1 / (n : ℝ) ^ 4) * ((2 : ℝ) ^ q) ^ m := by gcongr
      calc
        ((Finset.univ.filter B1).card : ℝ) * ((2 : ℝ) ^ m) ^ r
            ≤ ((1 / (n : ℝ) ^ 4) * ((2 : ℝ) ^ q) ^ m) * ((2 : ℝ) ^ m) ^ r := by gcongr
        _ = (1 / (n : ℝ) ^ 4) * (2 : ℝ) ^ (m * n) := by rw [mul_assoc, hpow_split]
    -- Bound B2 via `small_row_selection_count m q d'`
    have hB2 : ((Finset.univ.filter B2).card : ℝ) * ((2 : ℝ) ^ m) ^ r ≤
        (16 * (n : ℝ) ^ 4 * ((7 : ℝ) / 8) ^ m) * (2 : ℝ) ^ (m * n) := by
      let sels := (Finset.univ : Finset (Fin m)).powersetCard d'
      have hsub : (Finset.univ.filter B2).card ≤
          ∑ A₀ : Fin m → Fin q → Bool, if ∃ s ∈ sels, selectionBad u s A₀ = 1 then 1 else 0 := by
        rw [Finset.card_filter]
        apply Finset.sum_le_sum
        intro A₀ _
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso; apply h2
          rcases h1 with ⟨w, hw, horth, hcard⟩
          exact sparse_orth_implies_selectionBad u A₀ (by omega) w hw hcard.le
            (fun j => horth (fun i => u (A₀ i j)) (Submodule.subset_span ⟨j, rfl⟩))
        · exact Nat.zero_le _
        · exact le_rfl
      have hcnt := small_row_selection_count m q d' u hu
      have hcnt' : (Finset.univ.filter B2).card * 2 ^ q ≤ m.choose d' * ((2 ^ q) ^ m * 2 ^ d') :=
        (Nat.mul_le_mul_right _ hsub).trans hcnt
      have hcntR : ((Finset.univ.filter B2).card : ℝ) * (2 : ℝ) ^ q ≤
          (m.choose d' : ℝ) * (((2 : ℝ) ^ q) ^ m * (2 : ℝ) ^ d') := by exact_mod_cast hcnt'
      have h2ℓ_le : (2 : ℝ) ^ ℓ ≤ 16 * (n : ℝ) ^ 4 := by
        have hle : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
        have h4 : (2 ^ Nat.log 2 n) ^ 4 ≤ n ^ 4 := Nat.pow_le_pow_left hle 4
        have h16 : 2 ^ ℓ ≤ 16 * n ^ 4 := by
          have : 2 ^ ℓ = 16 * (2 ^ Nat.log 2 n) ^ 4 := by
            dsimp [ℓ]; rw [pow_add, mul_comm 4, pow_mul]; norm_num; ring
          rw [this]; exact Nat.mul_le_mul_left 16 h4
        exact_mod_cast h16
      have hcho := choose_mul_two_pow_div_le (n := m) (d := d') (by omega)
      have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
      have h2m_eq : (2 : ℝ) ^ m = (2 : ℝ) ^ q * (2 : ℝ) ^ ℓ := by rw [← pow_add, hqℓ]
      have hB2_div : ((Finset.univ.filter B2).card : ℝ) ≤
          (16 * (n : ℝ) ^ 4 * ((7 : ℝ) / 8) ^ m) * ((2 : ℝ) ^ q) ^ m := by
        have h1 : ((Finset.univ.filter B2).card : ℝ) ≤
            ((m.choose d' : ℝ) * (2 : ℝ) ^ d' / (2 : ℝ) ^ q) * ((2 : ℝ) ^ q) ^ m := by
          rw [div_mul_eq_mul_div, le_div_iff₀ h2q_pos]; linarith
        have h2 : (m.choose d' : ℝ) * (2 : ℝ) ^ d' / (2 : ℝ) ^ q =
            (2 : ℝ) ^ ℓ * ((m.choose d' : ℝ) * (2 : ℝ) ^ d' / (2 : ℝ) ^ m) := by
          rw [h2m_eq]; field_simp
        rw [h2] at h1
        calc
          ((Finset.univ.filter B2).card : ℝ)
              ≤ (2 : ℝ) ^ ℓ * ((m.choose d' : ℝ) * (2 : ℝ) ^ d' / (2 : ℝ) ^ m) *
                  ((2 : ℝ) ^ q) ^ m := h1
          _ ≤ (16 * (n : ℝ) ^ 4) * ((7 : ℝ) / 8) ^ m * ((2 : ℝ) ^ q) ^ m := by gcongr
      calc
        ((Finset.univ.filter B2).card : ℝ) * ((2 : ℝ) ^ m) ^ r
            ≤ ((16 * (n : ℝ) ^ 4 * ((7 : ℝ) / 8) ^ m) * ((2 : ℝ) ^ q) ^ m) * ((2 : ℝ) ^ m) ^ r := by
              gcongr
        _ = (16 * (n : ℝ) ^ 4 * ((7 : ℝ) / 8) ^ m) * (2 : ℝ) ^ (m * n) := by
              rw [mul_assoc, hpow_split]
    -- Bound B3 via `rank_lt_implies_three_stalls` + `stall_subset_count`
    have hB3 : (∑ A₀ : Fin m → Fin q → Bool,
          if ¬ B1 A₀ ∧ ¬ B2 A₀ then
            ((Finset.univ.filter fun C : Fin r → Fin m → Bool =>
              colSpan u (V₀of A₀) C r ≠ ⊤).card : ℝ)
          else 0) ≤
        (((4 * (Nat.log 2 n : ℝ) + 6) ^ 3) / (((d' : ℝ) + 1) ^ (3 / 2 : ℝ))) *
          (2 : ℝ) ^ (m * n) := by
      have hA₀_bound : ∀ A₀ : Fin m → Fin q → Bool, ¬ B1 A₀ → ¬ B2 A₀ →
          ((Finset.univ.filter fun C : Fin r → Fin m → Bool =>
            colSpan u (V₀of A₀) C r ≠ ⊤).card : ℝ) ≤
          (((4 * (Nat.log 2 n : ℝ) + 6) ^ 3) / (((d' : ℝ) + 1) ^ (3 / 2 : ℝ))) *
            ((2 : ℝ) ^ m) ^ r := by
        intro A₀ h1 h2
        have hli : LinearIndependent ℝ (fun j : Fin q => fun i : Fin m => u (A₀ i j)) :=
          not_not.mp h1
        have hdim : Module.finrank ℝ (V₀of A₀) = q := by
          have := finrank_span_eq_card hli
          simpa [V₀of] using this
        have hdense : ∀ w : Fin m → ℝ, w ≠ 0 → (∀ v ∈ V₀of A₀, ∑ i, w i * v i = 0) →
            d' ≤ (Finset.univ.filter fun i : Fin m => w i ≠ 0).card := by
          intro w hw horth
          by_contra hlt
          exact h2 ⟨w, hw, horth, Nat.lt_of_not_ge hlt⟩
        let triples := (Finset.univ : Finset (Fin r)).powersetCard 3
        have hunion : (Finset.univ.filter fun C : Fin r → Fin m → Bool =>
            colSpan u (V₀of A₀) C r ≠ ⊤) ⊆
            triples.biUnion (fun S => Finset.univ.filter fun C => ∀ t ∈ S, isStall u (V₀of A₀) C t) := by
          intro C hC
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC
          obtain ⟨S, hS, hst⟩ := rank_lt_implies_three_stalls u (V₀of A₀) C (by omega) le_rfl hC
          exact Finset.mem_biUnion.mpr ⟨S, hS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst⟩⟩
        have hle_sum : ((Finset.univ.filter fun C : Fin r → Fin m → Bool =>
            colSpan u (V₀of A₀) C r ≠ ⊤).card : ℝ) ≤
            ∑ S ∈ triples, ((Finset.univ.filter fun C : Fin r → Fin m → Bool =>
              ∀ t ∈ S, isStall u (V₀of A₀) C t).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hunion).trans Finset.card_biUnion_le
        have htriples_card : (triples.card : ℝ) ≤ (r : ℝ) ^ 3 := by
          have hnat : triples.card ≤ r ^ 3 := by
            rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
            exact Nat.choose_le_pow r 3
          exact_mod_cast hnat
        have hcube_eq : (1 / Real.sqrt ((d' : ℝ) + 1)) ^ 3 =
            1 / (((d' : ℝ) + 1) ^ (3 / 2 : ℝ)) := by
          rw [one_div_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (((d' : ℝ) + 1) ^ (1 / 2 : ℝ)) 3,
            ← Real.rpow_mul (by positivity)]
          norm_num
        have hr_cast : (r : ℝ) = 4 * (Nat.log 2 n : ℝ) + 6 := by
          dsimp [r, ℓ]; push_cast; ring
        calc
          ((Finset.univ.filter fun C : Fin r → Fin m → Bool =>
              colSpan u (V₀of A₀) C r ≠ ⊤).card : ℝ)
              ≤ ∑ S ∈ triples, ((Finset.univ.filter fun C : Fin r → Fin m → Bool =>
                  ∀ t ∈ S, isStall u (V₀of A₀) C t).card : ℝ) := hle_sum
          _ ≤ ∑ S ∈ triples, ((1 / Real.sqrt ((d' : ℝ) + 1)) ^ 3 * ((2 : ℝ) ^ m) ^ r) := by
                apply Finset.sum_le_sum
                intro S hS
                have hSc := (Finset.mem_powersetCard.mp hS).2
                have := stall_subset_count m r d' u hu (V₀of A₀) hdense S
                rwa [hSc] at this
          _ = (triples.card : ℝ) * ((1 / Real.sqrt ((d' : ℝ) + 1)) ^ 3 * ((2 : ℝ) ^ m) ^ r) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (r : ℝ) ^ 3 * ((1 / Real.sqrt ((d' : ℝ) + 1)) ^ 3 * ((2 : ℝ) ^ m) ^ r) := by
                gcongr
          _ = (((4 * (Nat.log 2 n : ℝ) + 6) ^ 3) / (((d' : ℝ) + 1) ^ (3 / 2 : ℝ))) *
                ((2 : ℝ) ^ m) ^ r := by
                rw [hcube_eq, hr_cast]; ring
      calc
        (∑ A₀ : Fin m → Fin q → Bool,
            if ¬ B1 A₀ ∧ ¬ B2 A₀ then
              ((Finset.univ.filter fun C : Fin r → Fin m → Bool =>
                colSpan u (V₀of A₀) C r ≠ ⊤).card : ℝ)
            else 0)
            ≤ ∑ _A₀ : Fin m → Fin q → Bool,
                (((4 * (Nat.log 2 n : ℝ) + 6) ^ 3) / (((d' : ℝ) + 1) ^ (3 / 2 : ℝ))) *
                  ((2 : ℝ) ^ m) ^ r := by
              apply Finset.sum_le_sum
              intro A₀ _
              split_ifs with h
              · exact hA₀_bound A₀ h.1 h.2
              · positivity
        _ = ((2 : ℝ) ^ q) ^ m *
              ((((4 * (Nat.log 2 n : ℝ) + 6) ^ 3) / (((d' : ℝ) + 1) ^ (3 / 2 : ℝ))) *
                ((2 : ℝ) ^ m) ^ r) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              simp [Fintype.card_pi]
        _ = (((4 * (Nat.log 2 n : ℝ) + 6) ^ 3) / (((d' : ℝ) + 1) ^ (3 / 2 : ℝ))) *
              (2 : ℝ) ^ (m * n) := by
              rw [← mul_assoc, mul_comm (((2 : ℝ) ^ q) ^ m), mul_assoc, hpow_split]
    linarith
  have hcomb : ((Finset.univ.filter E_mat).card : ℝ) ≤ baseErr n * (2 : ℝ) ^ (m * n) := by
    unfold baseErr
    linarith
  exact hcomb

private lemma level_one_cyl_step (u : Bool → ℝ) (hu : Function.Injective u)
    {k : ℕ} (hk : 63 ≤ k) (p : Fin (k * k) → Bool)
    (hp : extPrefix (k * k) p ∈ goodTopEvent u (k + 1)) (z₀ : ℝ) :
    μ (cyl (k * k) p ∩ {ω | detSeq (fun m => u (ω m)) k = z₀}) ≤
      ENNReal.ofReal (6 / Real.sqrt ((k + 1 : ℕ) : ℝ)) * μ (cyl (k * k) p) := by
  classical
  set n := k + 1
  have hn : 64 ≤ n := by omega
  have hkk : k * k + (2 * k + 1) = n * n := by dsimp [n]; ring
  have hdep_det : DependsOn (k * k + (2 * k + 1)) {ω | detSeq (fun m => u (ω m)) k = z₀} := by
    rw [hkk]
    have hf : FnDependsOn (sq^[1] (k + 1)) (fun ω => detSeq^[1] (fun m => u (ω m)) k) :=
      fnDependsOn_detSeq_iter u 1 k
    exact dependsOn_eq_of_fn (by simpa [sq, n] using hf) (fun _ _ _ => rfl)
  apply measure_cyl_inter_le_ofReal p hdep_det (by positivity)
  -- Split `q : Fin (2 * k + 1) → Bool` into `b₁ : Fin k → Bool` (penultimate row cols 1..k)
  -- and `b₂ : Fin n → Bool` (last row cols 0..k).
  let splitTail : (Fin (2 * k + 1) → Bool) ≃ (Fin k → Bool) × (Fin n → Bool) :=
    { toFun := fun q => (fun j => q ⟨j.val, by omega⟩, fun j => q ⟨k + j.val, by omega⟩)
      invFun := fun P j => if h : j.val < k then P.1 ⟨j.val, h⟩ else P.2 ⟨j.val - k, by omega⟩
      left_inv := fun q => by
        ext ⟨j, hj⟩; dsimp; split_ifs with h
        · rfl
        · congr 1; ext; dsimp; omega
      right_inv := fun ⟨b₁, b₂⟩ => by
        ext j <;> simp [show ¬ (k + j.val < k) by omega] }
  let ω₀ := extPrefix (k * k) p
  let T : Fin (n - 2) → Fin n → ℝ := topRows u n ω₀
  have hT_li : LinearIndependent ℝ T := hp.1
  have hT_dense : ∀ w : Fin n → ℝ, w ≠ 0 →
      (∀ r : Fin (n - 2), ∑ c : Fin n, T r c * w c = 0) →
      n / 8 < (Finset.univ.filter fun c : Fin n => w c ≠ 0).card := hp.2
  -- Extract the fixed entry `a₀` at column 0 of penultimate row (index `(n - 2) * n = k * k - 1`).
  let a₀ : ℝ := u (p ⟨k * k - 1, Nat.sub_lt (by positivity) (by decide)⟩)
  let penRow (b₁ : Fin k → Bool) : Fin n → ℝ :=
    fun c => if h : c.val = 0 then a₀ else u (b₁ ⟨c.val - 1, by omega⟩)
  let fullMat (b₁ : Fin k → Bool) (b₂ : Fin n → Bool) : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun r c =>
      if hr : r.val < n - 2 then T ⟨r.val, hr⟩ c
      else if r.val = n - 2 then penRow b₁ c
      else u (b₂ c)
  have hdet_eq : ∀ q : Fin (2 * k + 1) → Bool,
      detSeq (fun m => u (extPrefix (k * k + (2 * k + 1)) (appendPrefix p q) m)) k =
      (fullMat (splitTail q).1 (splitTail q).2).det := by
    intro q
    unfold detSeq
    apply congrArg Matrix.det
    ext r c
    simp only [Matrix.of_apply]
    have hidx_lt : r.val * n + c.val < k * k + (2 * k + 1) := by
      have : r.val * n + c.val < n * n := by
        calc r.val * n + c.val < (r.val + 1) * n := by rw [Nat.add_mul, Nat.one_mul]; omega
        _ ≤ n * n := Nat.mul_le_mul_right n r.isLt
      omega
    have hnm2 : n - 2 = k - 1 := by omega
    have hnm2_mul : (n - 2) * n = k * k - 1 := by
      rw [hnm2]
      zify [show 1 ≤ k by omega, show 1 ≤ k * k by nlinarith]
      dsimp [n]; ring
    dsimp only [fullMat, extPrefix, Matrix.of_apply]
    change u (if h : r.val * n + c.val < k * k + (2 * k + 1) then
        appendPrefix p q ⟨r.val * n + c.val, h⟩ else false) = _
    rw [dif_pos hidx_lt]
    have hk2_pos : 0 < k * k := by positivity
    split_ifs with hr1 hr2
    · have hlt_kk : r.val * n + c.val < k * k := by
        have h1 : (r.val + 1) * n ≤ (n - 2) * n := Nat.mul_le_mul_right n hr1
        have h2 : (n - 2) * n < k * k := by rw [hnm2_mul]; exact Nat.sub_lt hk2_pos (by decide)
        have h3 : r.val * n + c.val < (r.val + 1) * n := by rw [Nat.add_mul, Nat.one_mul]; omega
        omega
      simp only [appendPrefix, dif_pos hlt_kk, T, topRows, ω₀, extPrefix]
    · by_cases hc : c.val = 0
      · have hidx_eq : r.val * n + c.val = k * k - 1 := by
          rw [hr2, hc, add_zero, hnm2_mul]
        have hlt_kk : r.val * n + c.val < k * k := by rw [hidx_eq]; exact Nat.sub_lt hk2_pos (by decide)
        simp only [penRow, dif_pos hc, appendPrefix, dif_pos hlt_kk, a₀]
        apply congrArg u; apply congrArg p; ext; exact hidx_eq
      · have hidx_eq : r.val * n + c.val = k * k + (c.val - 1) := by
          rw [hr2, hnm2_mul]; omega
        have hge_kk : ¬ (r.val * n + c.val < k * k) := by omega
        have hsub_eq : r.val * n + c.val - k * k = c.val - 1 := by omega
        simp only [penRow, dif_neg hc, appendPrefix, dif_neg hge_kk, splitTail]
        apply congrArg u; apply congrArg q; ext; exact hsub_eq
    · have hr_eq : r.val = k := by omega
      have hidx_eq : r.val * n + c.val = k * k + (k + c.val) := by
        rw [hr_eq]; dsimp [n]; ring
      have hge_kk : ¬ (r.val * n + c.val < k * k) := by omega
      have hsub_eq : r.val * n + c.val - k * k = k + c.val := by omega
      simp only [appendPrefix, dif_neg hge_kk, splitTail]
      apply congrArg u; apply congrArg q; ext; exact hsub_eq
  -- Count `(b₁, b₂)` with `(fullMat b₁ b₂).det = z₀`.
  let W_top : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range T)
  have hW_lt : W_top ≠ ⊤ := by
    intro htop
    have h1 : Module.finrank ℝ W_top ≤ n - 2 := by
      simpa [W_top, Set.finrank] using finrank_range_le_card (R := ℝ) T
    rw [htop] at h1
    simp at h1
    omega
  obtain ⟨v₀, hv₀_ne, hv₀_orth⟩ := exists_orth_of_ne_top W_top hW_lt
  have hv₀_dense : n / 8 < (Finset.univ.filter fun c : Fin n => v₀ c ≠ 0).card :=
    hT_dense v₀ hv₀_ne (fun r => by
      have := hv₀_orth (T r) (Submodule.subset_span ⟨r, rfl⟩)
      simpa [mul_comm] using this)
  -- Subcase A: `penRow b₁ ∈ W_top`.
  have hSubA : ((Finset.univ.filter fun b₁ : Fin k → Bool => penRow b₁ ∈ W_top).card : ℝ) ≤
      (1 / Real.sqrt ((n / 8 : ℕ) + 1 : ℝ)) * (2 : ℝ) ^ k := by
    let v' : Fin k → ℝ := fun j => v₀ ⟨j.val + 1, by omega⟩
    have hv'_card : n / 8 ≤ (Finset.univ.filter fun j : Fin k => v' j ≠ 0).card := by
      let S₀ := (Finset.univ.filter fun c : Fin n => v₀ c ≠ 0).erase (0 : Fin n)
      have hS₀_card : n / 8 ≤ S₀.card := by
        have h2 : (Finset.univ.filter fun c : Fin n => v₀ c ≠ 0).card - 1 ≤ S₀.card := by
          dsimp only [S₀]
          by_cases h0 : (0 : Fin n) ∈ Finset.univ.filter fun c : Fin n => v₀ c ≠ 0
          · rw [Finset.card_erase_of_mem h0]
          · rw [Finset.erase_eq_of_notMem h0]; omega
        omega
      refine hS₀_card.trans ?_
      apply Finset.card_le_card_of_injOn (fun c : Fin n => (⟨c.val - 1, by omega⟩ : Fin k))
      · intro c hc
        simp only [S₀, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_coe] at hc ⊢
        have hc0 : c.val ≠ 0 := fun h => hc.1 (Fin.ext h)
        have hceq : (⟨c.val - 1 + 1, by omega⟩ : Fin n) = c := Fin.ext (by dsimp; omega)
        simpa [v', hceq] using hc.2
      · intro c₁ hc₁ c₂ hc₂ heq
        simp only [S₀, Finset.mem_coe, Finset.mem_erase] at hc₁ hc₂
        have hc1 : c₁.val ≠ 0 := fun h => hc₁.1 (Fin.ext h)
        have hc2 : c₂.val ≠ 0 := fun h => hc₂.1 (Fin.ext h)
        have hval := congrArg Fin.val heq
        dsimp at hval
        exact Fin.ext (by omega)
    have hsub : (Finset.univ.filter fun b₁ : Fin k → Bool => penRow b₁ ∈ W_top) ⊆
        (Finset.univ.filter fun b₁ : Fin k → Bool =>
          (∑ j : Fin k, v' j * u (b₁ j)) = -(v₀ 0 * a₀)) := by
      intro b₁ hb₁
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ ⊢
      have h0 := hv₀_orth (penRow b₁) hb₁
      rw [Fin.sum_univ_succ] at h0
      have hhead : v₀ 0 * penRow b₁ 0 = v₀ 0 * a₀ := by simp [penRow]
      have htail : ∑ j : Fin k, v₀ j.succ * penRow b₁ j.succ = ∑ j : Fin k, v' j * u (b₁ j) := by
        apply Finset.sum_congr rfl
        intro j _
        simp [penRow, v', Fin.succ]
      rw [hhead, htail] at h0
      linarith
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      (orth_vec_count_le u hu v' hv'_card (-(v₀ 0 * a₀)))
  -- Subcase B: `penRow b₁ ∉ W_top` → top `n - 1` rows linearly independent → last-row cofactor dense.
  have hSubB : ∀ b₁ : Fin k → Bool, penRow b₁ ∉ W_top →
      ((Finset.univ.filter fun b₂ : Fin n → Bool => (fullMat b₁ b₂).det = z₀).card : ℝ) ≤
        (1 / Real.sqrt ((n / 8 : ℕ) + 1 : ℝ)) * (2 : ℝ) ^ n := by
    intro b₁ hb₁
    let M₀ : Matrix (Fin n) (Fin n) ℝ := fullMat b₁ (fun _ => false)
    have hM₀_init : LinearIndependent ℝ (Fin.init M₀) := by
      have hrows : ∀ r : Fin k, Fin.init M₀ r =
          if hr : r.val < n - 2 then T ⟨r.val, hr⟩ else penRow b₁ := by
        intro r; ext c
        simp only [Fin.init, M₀, fullMat, Matrix.of_apply, Fin.val_castSucc]
        split_ifs with hr1 hr2
        · rfl
        · rfl
        · omega
      let last_k : Fin k := ⟨n - 2, by omega⟩
      have hk_eq : k = (n - 2) + 1 := by omega
      let e : Fin ((n - 2) + 1) ≃ Fin k := finCongr hk_eq.symm
      have he_cast : ∀ r : Fin (n - 2), e r.castSucc = ⟨r.val, by omega⟩ := fun r => Fin.ext rfl
      have he_last : e (Fin.last (n - 2)) = last_k := Fin.ext rfl
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsplit_sum : ∑ r : Fin k, g r • Fin.init M₀ r =
          (∑ r : Fin (n - 2), g ⟨r.val, by omega⟩ • T r) + g last_k • penRow b₁ := by
        rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
        congr 1
        · apply Finset.sum_congr rfl; intro r _
          rw [he_cast r, hrows, dif_pos r.isLt]
        · rw [he_last, hrows, dif_neg (by dsimp [last_k]; omega)]
      have hlast_zero : g last_k = 0 := by
        by_contra hne
        apply hb₁
        rw [hsplit_sum] at hg
        have hsum_eq : g last_k • penRow b₁ =
            -(∑ r : Fin (n - 2), g ⟨r.val, by omega⟩ • T r) := eq_neg_of_add_eq_zero_right hg
        have hinv : penRow b₁ = (g last_k)⁻¹ •
            (-(∑ r : Fin (n - 2), g ⟨r.val, by omega⟩ • T r)) := by
          rw [← hsum_eq, inv_smul_smul₀ hne]
        rw [hinv]
        refine Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.sum_mem _ fun r _ => ?_))
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
      have hT_comb : ∑ r : Fin (n - 2), g ⟨r.val, by omega⟩ • T r = 0 := by
        rw [hsplit_sum, hlast_zero, zero_smul, add_zero] at hg
        exact hg
      have hT_zero := Fintype.linearIndependent_iff.mp hT_li _ hT_comb
      intro r
      by_cases hr : r.val < n - 2
      · exact hT_zero ⟨r.val, hr⟩
      · have : r = last_k := Fin.ext (by dsimp [last_k]; omega)
        rw [this]; exact hlast_zero
    obtain ⟨j₀, hj₀⟩ := exists_last_row_cofactor M₀ hM₀_init
    let cof : Fin n → ℝ := fun c => M₀.adjugate c (Fin.last k)
    have hcof_ne : cof ≠ 0 := fun h => hj₀ (congrFun h j₀)
    have hcof_orth : ∀ r : Fin (n - 2), ∑ c : Fin n, T r c * cof c = 0 := by
      intro r
      have hdet0 : (M₀.updateRow (Fin.last k) (T r)).det = 0 := by
        apply Matrix.det_zero_of_row_eq (i := ⟨r.val, by omega⟩) (j := Fin.last k)
          (by intro heq; have := congrArg Fin.val heq; simp [Fin.last] at this; omega)
        ext c
        rw [Matrix.updateRow_ne (by intro heq; have := congrArg Fin.val heq; simp [Fin.last] at this; omega),
          Matrix.updateRow_self]
        simp [M₀, fullMat, r.isLt]
      rw [row_expansion] at hdet0
      simpa [cof, mul_comm] using hdet0
    have hcof_dense : n / 8 ≤ (Finset.univ.filter fun c : Fin n => cof c ≠ 0).card :=
      (hT_dense cof hcof_ne hcof_orth).le
    have hsub : (Finset.univ.filter fun b₂ : Fin n → Bool => (fullMat b₁ b₂).det = z₀) ⊆
        (Finset.univ.filter fun b₂ : Fin n → Bool => (∑ c : Fin n, cof c * u (b₂ c)) = z₀) := by
      intro b₂ hb₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb₂ ⊢
      have hupd : fullMat b₁ b₂ = M₀.updateRow (Fin.last k) (fun c => u (b₂ c)) := by
        ext r c
        by_cases hr : r = Fin.last k
        · subst hr; simp [fullMat, Fin.last, show ¬ (k < n - 2) by omega,
            show ¬ (k = n - 2) by omega]
        · rw [Matrix.updateRow_ne hr]
          have hr_lt : r.val < k := by
            have := r.isLt
            have : r.val ≠ k := fun h => hr (Fin.ext (by simpa [Fin.last] using h))
            omega
          simp [M₀, fullMat]
          split_ifs with h1 h2
          · rfl
          · rfl
          · omega
      rw [hupd, row_expansion] at hb₂
      exact hb₂
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      (orth_vec_count_le u hu cof hcof_dense z₀)
  -- Combine Subcase A and Subcase B!
  have htotal : ((Finset.univ.filter fun q : Fin (2 * k + 1) → Bool =>
      extPrefix (k * k + (2 * k + 1)) (appendPrefix p q) ∈
        {ω | detSeq (fun m => u (ω m)) k = z₀}).card : ℝ) ≤
      (2 / Real.sqrt ((n / 8 : ℕ) + 1 : ℝ)) * (2 : ℝ) ^ (2 * k + 1) := by
    have hrew : ((Finset.univ.filter fun q : Fin (2 * k + 1) → Bool =>
        extPrefix (k * k + (2 * k + 1)) (appendPrefix p q) ∈
          {ω | detSeq (fun m => u (ω m)) k = z₀}).card : ℝ) =
        ∑ b₁ : Fin k → Bool,
          ((Finset.univ.filter fun b₂ : Fin n → Bool => (fullMat b₁ b₂).det = z₀).card : ℝ) := by
      have hnat : (Finset.univ.filter fun q : Fin (2 * k + 1) → Bool =>
          extPrefix (k * k + (2 * k + 1)) (appendPrefix p q) ∈
            {ω | detSeq (fun m => u (ω m)) k = z₀}).card =
          ∑ b₁ : Fin k → Bool,
            (Finset.univ.filter fun b₂ : Fin n → Bool => (fullMat b₁ b₂).det = z₀).card := by
        simp_rw [Set.mem_ofPred_eq, hdet_eq]
        rw [Finset.card_filter, ← Equiv.sum_comp splitTail.symm, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro b₁ _
        rw [Finset.card_filter]
        simp only [Equiv.apply_symm_apply]
      exact_mod_cast hnat
    rw [hrew]
    have h2n_eq : (2 : ℝ) ^ (2 * k + 1) = (2 : ℝ) ^ k * (2 : ℝ) ^ n := by
      rw [← pow_add]; congr 1; dsimp [n]; ring
    calc
      ∑ b₁ : Fin k → Bool,
          ((Finset.univ.filter fun b₂ : Fin n → Bool => (fullMat b₁ b₂).det = z₀).card : ℝ)
          ≤ ∑ b₁ : Fin k → Bool,
              if penRow b₁ ∈ W_top then (2 : ℝ) ^ n
              else (1 / Real.sqrt ((n / 8 : ℕ) + 1 : ℝ)) * (2 : ℝ) ^ n := by
            apply Finset.sum_le_sum
            intro b₁ _
            split_ifs with hmem
            · have : (Finset.univ.filter fun b₂ : Fin n → Bool =>
                  (fullMat b₁ b₂).det = z₀).card ≤ 2 ^ n := by
                calc _ ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_filter_le _ _
                  _ = 2 ^ n := by simp
              exact_mod_cast this
            · exact hSubB b₁ hmem
      _ ≤ ((Finset.univ.filter fun b₁ : Fin k → Bool => penRow b₁ ∈ W_top).card : ℝ) * (2 : ℝ) ^ n +
            (2 : ℝ) ^ k * ((1 / Real.sqrt ((n / 8 : ℕ) + 1 : ℝ)) * (2 : ℝ) ^ n) := by
            rw [Finset.sum_ite]
            have h1 : (∑ _x ∈ Finset.univ.filter (fun b₁ : Fin k → Bool => penRow b₁ ∈ W_top),
                (2 : ℝ) ^ n) =
                ((Finset.univ.filter fun b₁ : Fin k → Bool => penRow b₁ ∈ W_top).card : ℝ) *
                  (2 : ℝ) ^ n := by
              rw [Finset.sum_const, nsmul_eq_mul]
            have h2 : (∑ _x ∈ Finset.univ.filter (fun b₁ : Fin k → Bool => ¬ penRow b₁ ∈ W_top),
                (1 / Real.sqrt ((n / 8 : ℕ) + 1 : ℝ)) * (2 : ℝ) ^ n) ≤
                (2 : ℝ) ^ k * ((1 / Real.sqrt ((n / 8 : ℕ) + 1 : ℝ)) * (2 : ℝ) ^ n) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              have hc : ((Finset.univ.filter fun b₁ : Fin k → Bool =>
                  ¬ penRow b₁ ∈ W_top).card : ℝ) ≤ (2 : ℝ) ^ k := by
                have : (Finset.univ.filter fun b₁ : Fin k → Bool =>
                    ¬ penRow b₁ ∈ W_top).card ≤ 2 ^ k := by
                  calc _ ≤ (Finset.univ : Finset (Fin k → Bool)).card := Finset.card_filter_le _ _
                    _ = 2 ^ k := by simp
                exact_mod_cast this
              gcongr
            linarith
      _ ≤ ((1 / Real.sqrt ((n / 8 : ℕ) + 1 : ℝ)) * (2 : ℝ) ^ k) * (2 : ℝ) ^ n +
            (2 : ℝ) ^ k * ((1 / Real.sqrt ((n / 8 : ℕ) + 1 : ℝ)) * (2 : ℝ) ^ n) := by
            gcongr
      _ = (2 / Real.sqrt ((n / 8 : ℕ) + 1 : ℝ)) * (2 : ℝ) ^ (2 * k + 1) := by
            rw [h2n_eq]; ring
  refine htotal.trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h8 : (n : ℝ) ≤ 8 * ((n / 8 : ℕ) + 1 : ℝ) := by
    have : n ≤ 8 * (n / 8 + 1) := by omega
    exact_mod_cast this
  have hpos1 : (0 : ℝ) < Real.sqrt ((n / 8 : ℕ) + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hpos2 : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
  rw [div_le_div_iff₀ hpos1 hpos2]
  have hsq : (2 * Real.sqrt (n : ℝ)) ^ 2 ≤ (6 * Real.sqrt ((n / 8 : ℕ) + 1 : ℝ)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    linarith
  nlinarith

private lemma forecastProp_one (u : Bool → ℝ) (hu : Function.Injective u) :
    ForecastProp u 1 := by
  intro ε hε
  obtain ⟨L, hL64, hLsum⟩ := exists_tail_sum_lt baseErr_nonneg summable_baseErr hε 64
  let G (m : ℕ) : Set Ω := ⋂ j ∈ Finset.Icc L m, goodTopEvent u j
  refine ⟨L, 6, G, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro m
    apply dependsOn_biInter
    intro j hj
    have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
    have hle : (j - 2) * j ≤ sq^[1] m := by
      simp only [Function.iterate_one, sq]
      exact Nat.mul_le_mul (by omega) hjm
    exact dependsOn_mono hle (dependsOn_goodTopEvent u j)
  · intro m ω hω
    simp only [G, Set.mem_iInter, Finset.mem_Icc] at hω ⊢
    intro j hj
    exact hω j ⟨hj.1, hj.2.trans (Nat.le_succ m)⟩
  · intro m
    have hcompl : (G m)ᶜ = ⋃ j ∈ Finset.Icc L m, (goodTopEvent u j)ᶜ := by
      simp [G, Set.compl_iInter]
    rw [hcompl]
    calc
      μ (⋃ j ∈ Finset.Icc L m, (goodTopEvent u j)ᶜ)
          ≤ ∑ j ∈ Finset.Icc L m, μ (goodTopEvent u j)ᶜ := measure_biUnion_finset_le _ _
      _ ≤ ∑ j ∈ Finset.Icc L m, ENNReal.ofReal (baseErr j) := by
            apply Finset.sum_le_sum
            intro j hj
            exact goodTopEvent_compl_le u hu (hL64.trans (Finset.mem_Icc.mp hj).1)
      _ = ENNReal.ofReal (∑ j ∈ Finset.Icc L m, baseErr j) := by
            rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => baseErr_nonneg j)]
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (hLsum m)
  · intro k hk H z hH hz
    simp only [Function.iterate_one, sq] at hH hz ⊢
    have hdep_target : DependsOn (k * k + (2 * k + 1))
        (H ∩ G (k + 1) ∩ {ω | detSeq (fun m => u (ω m)) k = z ω}) := by
      have hkk : k * k + (2 * k + 1) = (k + 1) * (k + 1) := by ring
      have hGdep : DependsOn ((k + 1) * (k + 1)) (G (k + 1)) := by
        apply dependsOn_biInter
        intro j hj
        have hjm : j ≤ k + 1 := (Finset.mem_Icc.mp hj).2
        exact dependsOn_mono (Nat.mul_le_mul (by omega) hjm) (dependsOn_goodTopEvent u j)
      have hdet : FnDependsOn ((k + 1) * (k + 1)) (fun ω => detSeq (fun m => u (ω m)) k) := by
        simpa [sq] using fnDependsOn_detSeq_iter u 1 k
      rw [hkk]
      refine dependsOn_inter (dependsOn_inter (dependsOn_mono (by nlinarith) hH) hGdep) ?_
      exact dependsOn_eq_of_fn hdet (fnDependsOn_mono (by nlinarith) hz)
    have hG_dep_kk : DependsOn (k * k) (G (k + 1)) := by
      apply dependsOn_biInter
      intro j hj
      have hjm : j ≤ k + 1 := (Finset.mem_Icc.mp hj).2
      have hle : (j - 2) * j ≤ k * k := by
        by_cases hjk : j ≤ k
        · exact Nat.mul_le_mul (by omega) hjk
        · have hj_eq : j = k + 1 := by omega
          have hk1 : k + 1 - 2 = k - 1 := by omega
          have hk2 : k - 1 + 1 = k := by omega
          rw [hj_eq, hk1]
          nlinarith
      exact dependsOn_mono hle (dependsOn_goodTopEvent u j)
    have hHG_dep : DependsOn (k * k) (H ∩ G (k + 1)) := dependsOn_inter hH hG_dep_kk
    rw [measure_eq_sum_cyl (k * k) (dependsOn_measurable hdep_target)]
    have hmeas_HG : MeasurableSet (H ∩ G k) :=
      (dependsOn_measurable hH).inter (dependsOn_measurable (by
        apply dependsOn_biInter; intro j hj
        have hjm : j ≤ k := (Finset.mem_Icc.mp hj).2
        have hle : (j - 2) * j ≤ k * k := Nat.mul_le_mul (by omega) hjm
        exact dependsOn_mono hle (dependsOn_goodTopEvent u j)))
    rw [measure_eq_sum_cyl (k * k) hmeas_HG, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p _
    by_cases hp : extPrefix (k * k) p ∈ H ∩ G (k + 1)
    · have hp_good : extPrefix (k * k) p ∈ goodTopEvent u (k + 1) := by
        have hmemG := hp.2
        simp only [G, Set.mem_iInter, Finset.mem_Icc] at hmemG
        exact hmemG (k + 1) ⟨by omega, le_rfl⟩
      have hcyl_sub : cyl (k * k) p ⊆ H ∩ G (k + 1) := by
        have := cyl_inter_dependsOn_eq p hHG_dep
        rw [if_pos hp] at this
        exact Set.inter_eq_left.mp this
      have hcyl_sub_k : cyl (k * k) p ⊆ H ∩ G k := by
        intro ω hω
        have h1 := hcyl_sub hω
        refine ⟨h1.1, ?_⟩
        have h12 := h1.2
        simp only [G, Set.mem_iInter, Finset.mem_Icc] at h12 ⊢
        intro j hj; exact h12 j ⟨hj.1, hj.2.trans (Nat.le_succ k)⟩
      have hz_const : ∀ ω ∈ cyl (k * k) p, z ω = z (extPrefix (k * k) p) := by
        intro ω hω
        exact hz ω (extPrefix (k * k) p) (fun i hi => by
          have hi_eq : ω i = p ⟨i, hi⟩ := congrFun hω ⟨i, hi⟩
          simp [extPrefix, hi, hi_eq])
      have hset_eq : cyl (k * k) p ∩ (H ∩ G (k + 1) ∩ {ω | detSeq (fun m => u (ω m)) k = z ω}) =
          cyl (k * k) p ∩ {ω | detSeq (fun m => u (ω m)) k = z (extPrefix (k * k) p)} := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hω, _, hdet⟩; exact ⟨hω, hdet.trans (hz_const ω hω)⟩
        · rintro ⟨hω, hdet⟩; exact ⟨hω, hcyl_sub hω, hdet.trans (hz_const ω hω).symm⟩
      rw [hset_eq, Set.inter_eq_left.mpr hcyl_sub_k]
      simpa using level_one_cyl_step u hu (by omega) p hp_good (z (extPrefix (k * k) p))
    · have hemp : cyl (k * k) p ∩ (H ∩ G (k + 1)) = ∅ := by
        rw [cyl_inter_dependsOn_eq p hHG_dep, if_neg hp]
      have hemp2 : cyl (k * k) p ∩ (H ∩ G (k + 1) ∩
          {ω | detSeq (fun m => u (ω m)) k = z ω}) = ∅ := by
        rw [← Set.inter_assoc, hemp, Set.empty_inter]
      rw [hemp2, measure_empty]
      exact bot_le

/-! ## Section 5: Inductive step `ForecastProp u s → ForecastProp u (s + 1)` -/

private lemma multi_coord_forecast_bound {u : Bool → ℝ} {s M₀ : ℕ} {C : ℝ} {G : ℕ → Set Ω}
    (_hC : 0 ≤ C) (_hG_dep : ∀ m, DependsOn (sq^[s] m) (G m))
    (hG_anti : ∀ m, G (m + 1) ⊆ G m)
    (hstep : ∀ k ≥ M₀, ∀ (H : Set Ω) (z : Ω → ℝ),
      DependsOn (sq^[s] k) H → FnDependsOn (sq^[s] k) z →
      μ (H ∩ G (k + 1) ∩ {ω | detSeq^[s] (fun m => u (ω m)) k = z ω}) ≤
        ENNReal.ofReal (C / Real.sqrt (k + 1 : ℝ)) * μ (H ∩ G k))
    {q N_start N_end : ℕ} {B : Set Ω}
    (hB : DependsOn (sq^[s] N_start) B)
    (hstart_end : N_start ≤ N_end)
    (idx : Fin q → ℕ)
    (hidx_mono : StrictMono idx)
    (hidx_ge : ∀ t, N_start ≤ idx t)
    (hidx_M₀ : ∀ t, M₀ ≤ idx t)
    (hidx_end : ∀ t, idx t + 1 ≤ N_end)
    (w : (t : Fin q) → Ω → ℝ)
    (hw_dep : ∀ t, FnDependsOn (sq^[s] (idx t)) (w t)) :
    μ (B ∩ G N_end ∩ ⋂ t : Fin q, {ω | detSeq^[s] (fun m => u (ω m)) (idx t) = w t ω}) ≤
      (∏ t : Fin q, ENNReal.ofReal (C / Real.sqrt ((idx t : ℝ) + 1))) * μ (B ∩ G N_start) := by
  induction q generalizing N_end with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, Set.iInter_of_empty, Set.inter_univ]
    exact measure_mono (Set.inter_subset_inter_right B (antitone_of_succ_subset hG_anti hstart_end))
  | succ q ih =>
    let k_last := idx (Fin.last q)
    let H_prev := B ∩ ⋂ t : Fin q,
      {ω | detSeq^[s] (fun m => u (ω m)) (idx t.castSucc) = w t.castSucc ω}
    have hH_prev_dep : DependsOn (sq^[s] k_last) H_prev := by
      refine dependsOn_inter (dependsOn_mono (sq_iterate_mono s (hidx_ge (Fin.last q))) hB) ?_
      have heq : (⋂ t : Fin q, {ω | detSeq^[s] (fun m => u (ω m)) (idx t.castSucc) = w t.castSucc ω}) =
          ⋂ t ∈ (Finset.univ : Finset (Fin q)),
            {ω | detSeq^[s] (fun m => u (ω m)) (idx t.castSucc) = w t.castSucc ω} := by simp
      rw [heq]
      apply dependsOn_biInter
      intro t _
      have hlt : idx t.castSucc < k_last := hidx_mono (Fin.castSucc_lt_last t)
      exact dependsOn_eq_of_fn
        (fnDependsOn_mono (sq_iterate_mono s (by omega)) (fnDependsOn_detSeq_iter u s (idx t.castSucc)))
        (fnDependsOn_mono (sq_iterate_mono s hlt.le) (hw_dep t.castSucc))
    have hset_eq : B ∩ G N_end ∩
        (⋂ t : Fin (q + 1), {ω | detSeq^[s] (fun m => u (ω m)) (idx t) = w t ω}) =
        H_prev ∩ G N_end ∩ {ω | detSeq^[s] (fun m => u (ω m)) k_last = w (Fin.last q) ω} := by
      ext ω
      simp only [H_prev, Set.mem_inter_iff, Set.mem_iInter, Fin.forall_fin_succ',
        Set.mem_ofPred_eq, k_last]
      tauto
    rw [hset_eq, Fin.prod_univ_castSucc]
    have hle1 : μ (H_prev ∩ G N_end ∩
        {ω | detSeq^[s] (fun m => u (ω m)) k_last = w (Fin.last q) ω}) ≤
        ENNReal.ofReal (C / Real.sqrt ((k_last : ℝ) + 1)) * μ (H_prev ∩ G k_last) := by
      have hGsub : G N_end ⊆ G (k_last + 1) :=
        antitone_of_succ_subset hG_anti (hidx_end (Fin.last q))
      calc
        μ (H_prev ∩ G N_end ∩ {ω | detSeq^[s] (fun m => u (ω m)) k_last = w (Fin.last q) ω})
            ≤ μ (H_prev ∩ G (k_last + 1) ∩
                {ω | detSeq^[s] (fun m => u (ω m)) k_last = w (Fin.last q) ω}) :=
              measure_mono (Set.inter_subset_inter_left _ (Set.inter_subset_inter_right _ hGsub))
        _ ≤ ENNReal.ofReal (C / Real.sqrt ((k_last : ℝ) + 1)) * μ (H_prev ∩ G k_last) :=
              hstep k_last (hidx_M₀ (Fin.last q)) H_prev (w (Fin.last q)) hH_prev_dep
                (hw_dep (Fin.last q))
    have hH_prev_eq : H_prev ∩ G k_last =
        B ∩ G k_last ∩ ⋂ t : Fin q,
          {ω | detSeq^[s] (fun m => u (ω m)) (idx t.castSucc) = w t.castSucc ω} := by
      ext ω; simp [H_prev]; tauto
    have hle2 := ih (N_end := k_last) (hidx_ge (Fin.last q)) (fun t => idx t.castSucc)
      (fun a b hab => hidx_mono (Fin.castSucc_lt_castSucc_iff.mpr hab))
      (fun t => hidx_ge t.castSucc) (fun t => hidx_M₀ t.castSucc)
      (fun t => by have := hidx_mono (Fin.castSucc_lt_last t); omega)
      (fun t => w t.castSucc) (fun t => hw_dep t.castSucc)
    rw [← hH_prev_eq] at hle2
    calc
      μ (H_prev ∩ G N_end ∩ {ω | detSeq^[s] (fun m => u (ω m)) k_last = w (Fin.last q) ω})
          ≤ ENNReal.ofReal (C / Real.sqrt ((k_last : ℝ) + 1)) * μ (H_prev ∩ G k_last) := hle1
      _ ≤ ENNReal.ofReal (C / Real.sqrt ((k_last : ℝ) + 1)) *
            ((∏ t : Fin q, ENNReal.ofReal (C / Real.sqrt ((idx t.castSucc : ℝ) + 1))) *
              μ (B ∩ G N_start)) := mul_le_mul_right hle2 _
      _ = ((∏ t : Fin q, ENNReal.ofReal (C / Real.sqrt ((idx t.castSucc : ℝ) + 1))) *
            ENNReal.ofReal (C / Real.sqrt ((k_last : ℝ) + 1))) * μ (B ∩ G N_start) := by
          rw [mul_left_comm, mul_assoc]

private lemma row_in_span_bound {u : Bool → ℝ} {s M₀ : ℕ} {C : ℝ} {G : ℕ → Set Ω}
    (hC : 0 ≤ C) (hG_dep : ∀ m, DependsOn (sq^[s] m) (G m))
    (hG_anti : ∀ m, G (m + 1) ⊆ G m)
    (hstep : ∀ k ≥ M₀, ∀ (H : Set Ω) (z : Ω → ℝ),
      DependsOn (sq^[s] k) H → FnDependsOn (sq^[s] k) z →
      μ (H ∩ G (k + 1) ∩ {ω | detSeq^[s] (fun m => u (ω m)) k = z ω}) ≤
        ENNReal.ofReal (C / Real.sqrt (k + 1 : ℝ)) * μ (H ∩ G k))
    {n r q Kmin : ℕ} (hr : r < n - 1) (hq : q ≤ n - r)
    (hKmin : M₀ ≤ Kmin) (hKmin_pos : 0 < Kmin)
    (hKmin_le : ∀ c : Fin n, r = 0 → n - q ≤ c.val → Kmin ≤ c.val)
    (hKmin_pos_r : 0 < r → Kmin ≤ r * n) :
    let X (m : ℕ) (ω : Ω) := detSeq^[s] (fun i => u (ω i)) m
    let row (j : ℕ) (ω : Ω) : Fin n → ℝ := fun c => X (j * n + c.val) ω
    μ (G (n * (n - 1)) ∩ {ω | row r ω ∈ Submodule.span ℝ (Set.range fun j : Fin r => row j.val ω)}) ≤
      ENNReal.ofReal ((C / Real.sqrt (Kmin : ℝ)) ^ q) := by
  classical
  intro X row
  let E_row : Set Ω := {ω | row r ω ∈ Submodule.span ℝ (Set.range fun j : Fin r => row j.val ω)}
  have hE_dep : DependsOn (sq^[s] (n * (n - 1))) (G (n * (n - 1)) ∩ E_row) := by
    refine dependsOn_inter (hG_dep _) ?_
    intro ω ω' h
    have hrow_eq : ∀ j ≤ r, row j ω = row j ω' := by
      intro j hj
      ext c
      apply fnDependsOn_detSeq_iter u s (j * n + c.val) ω ω'
      intro i hi
      apply h i
      refine hi.trans_le (sq_iterate_mono s ?_)
      have h1 : j * n + c.val + 1 ≤ (j + 1) * n := by rw [Nat.add_mul, Nat.one_mul]; omega
      have h2 : (j + 1) * n ≤ (n - 1) * n := Nat.mul_le_mul_right n (by omega)
      have h3 : (n - 1) * n = n * (n - 1) := Nat.mul_comm _ _
      omega
    have hspan_eq : Submodule.span ℝ (Set.range fun j : Fin r => row j.val ω) =
        Submodule.span ℝ (Set.range fun j : Fin r => row j.val ω') := by
      congr 1; ext v; simp only [Set.mem_range]
      exact exists_congr (fun j => by rw [hrow_eq j.val j.isLt.le])
    simp only [E_row, Set.mem_ofPred_eq, hrow_eq r le_rfl, hspan_eq]
  rw [measure_eq_sum_cyl (sq^[s] (r * n)) (dependsOn_measurable hE_dep)]
  have hper_p : ∀ p : Fin (sq^[s] (r * n)) → Bool,
      μ (cyl (sq^[s] (r * n)) p ∩ (G (n * (n - 1)) ∩ E_row)) ≤
        ENNReal.ofReal ((C / Real.sqrt (Kmin : ℝ)) ^ q) * μ (cyl (sq^[s] (r * n)) p) := by
    intro p
    let ω₀ := extPrefix (sq^[s] (r * n)) p
    let Wp : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range fun j : Fin r => row j.val ω₀)
    have hW_const : ∀ ω ∈ cyl (sq^[s] (r * n)) p,
        Submodule.span ℝ (Set.range fun j : Fin r => row j.val ω) = Wp := by
      intro ω hω
      congr 1; ext v; simp only [Set.mem_range]
      refine exists_congr (fun j => ?_)
      have hreq : row j.val ω = row j.val ω₀ := by
        ext c
        apply fnDependsOn_detSeq_iter u s (j.val * n + c.val) ω ω₀
        intro i hi
        have hlt : j.val * n + c.val + 1 ≤ r * n := by
          calc j.val * n + c.val + 1 ≤ (j.val + 1) * n := by rw [Nat.add_mul, Nat.one_mul]; omega
          _ ≤ r * n := Nat.mul_le_mul_right n j.isLt
        have hi' : i < sq^[s] (r * n) := hi.trans_le (sq_iterate_mono s hlt)
        have hci := congrFun hω ⟨i, hi'⟩
        simpa [restr, ω₀, extPrefix, hi'] using hci
      rw [hreq]
    obtain ⟨free, hfree_sub, hfree_card, hpred⟩ := subspace_coordinates Wp
    have hdim_le : Module.finrank ℝ Wp ≤ r := by
      simpa [Wp, Set.finrank] using finrank_range_le_card (R := ℝ) (fun j : Fin r => row j.val ω₀)
    let avail : Finset ℕ :=
      if r = 0 then (Finset.range n).filter (fun c => n - q ≤ c)
      else Finset.range n \ free
    have havail_sub : avail ⊆ Finset.range n := by
      dsimp [avail]; split_ifs
      · exact Finset.filter_subset _ _
      · exact Finset.sdiff_subset
    have havail_card : q ≤ avail.card := by
      dsimp [avail]; split_ifs with hr0
      · have heq : (Finset.range n).filter (fun c => n - q ≤ c) = Finset.Ico (n - q) n := by
          ext c; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
        rw [heq, Nat.card_Ico]; omega
      · have h1 : (Finset.range n \ free).card = n - free.card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hfree_sub, Finset.card_range]
        omega
    obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq havail_card
    let emb : Fin q ↪o ℕ := T.orderEmbOfFin hT_card
    have hemb_lt : ∀ t : Fin q, emb t < n := fun t =>
      Finset.mem_range.mp (havail_sub (hT_sub (T.orderEmbOfFin_mem hT_card t)))
    have hemb_not_free : ∀ t : Fin q, emb t ∉ free := by
      intro t
      have hmem := hT_sub (T.orderEmbOfFin_mem hT_card t)
      dsimp [avail] at hmem
      split_ifs at hmem with hr0
      · have hWp0 : Wp = ⊥ := by
          subst hr0
          simp [Wp]
        have hfc : free.card = 0 := by
          have : Module.finrank ℝ Wp = 0 := by rw [hWp0]; simp
          omega
        simp [Finset.card_eq_zero.mp hfc]
      · exact (Finset.mem_sdiff.mp hmem).2
    let idx : Fin q → ℕ := fun t => r * n + emb t
    let w : (t : Fin q) → Ω → ℝ := fun t ω =>
      if h : ∃ v ∈ Wp, ∀ i : Fin n, i.val < emb t → v i = row r ω i then
        (Classical.choose h) ⟨emb t, hemb_lt t⟩
      else 0
    have hw_dep : ∀ t : Fin q, FnDependsOn (sq^[s] (idx t)) (w t) := by
      intro t ω ω' h
      have hpre : ∀ i : Fin n, i.val < emb t → row r ω i = row r ω' i := by
        intro i hi
        apply fnDependsOn_detSeq_iter u s (r * n + i.val) ω ω'
        intro j hj
        exact h j (hj.trans_le (sq_iterate_mono s (by dsimp [idx]; omega)))
      have heq_ex : (∃ v ∈ Wp, ∀ i : Fin n, i.val < emb t → v i = row r ω i) ↔
          (∃ v ∈ Wp, ∀ i : Fin n, i.val < emb t → v i = row r ω' i) :=
        exists_congr (fun v => and_congr_right (fun _ => forall₂_congr (fun i hi => by rw [hpre i hi])))
      dsimp only [w]
      split_ifs with h1 h2 h3
      · have hc1 := Classical.choose_spec h1
        have hc2 := Classical.choose_spec h2
        exact hpred ⟨emb t, hemb_lt t⟩ (hemb_not_free t) _ hc1.1 _ hc2.1
          (fun i hi => (hc1.2 i hi).trans ((hpre i hi).trans (hc2.2 i hi).symm))
      · exact (h2 (heq_ex.mp h1)).elim
      · exact (h1 (heq_ex.mpr h3)).elim
      · rfl
    have hidx_Kmin : ∀ t : Fin q, Kmin ≤ idx t := by
      intro t
      by_cases hr0 : r = 0
      · have hmem := hT_sub (T.orderEmbOfFin_mem hT_card t)
        dsimp [avail] at hmem
        rw [if_pos hr0] at hmem
        have hge := (Finset.mem_filter.mp hmem).2
        have := hKmin_le ⟨emb t, hemb_lt t⟩ hr0 hge
        simpa [idx, hr0] using this
      · have hpos : 0 < r := Nat.pos_of_ne_zero hr0
        exact (hKmin_pos_r hpos).trans (Nat.le_add_right _ _)
    have hsub_ev : cyl (sq^[s] (r * n)) p ∩ (G (n * (n - 1)) ∩ E_row) ⊆
        cyl (sq^[s] (r * n)) p ∩ G (n * (n - 1)) ∩
          ⋂ t : Fin q, {ω | X (idx t) ω = w t ω} := by
      intro ω ⟨hωp, hωG, hωE⟩
      refine ⟨⟨hωp, hωG⟩, Set.mem_iInter.mpr fun t => ?_⟩
      have hmemW : row r ω ∈ Wp := by rw [← hW_const ω hωp]; exact hωE
      have hex : ∃ v ∈ Wp, ∀ i : Fin n, i.val < emb t → v i = row r ω i :=
        ⟨row r ω, hmemW, fun _ _ => rfl⟩
      simp only [Set.mem_ofPred_eq, w, dif_pos hex]
      have hspec := Classical.choose_spec hex
      exact hpred ⟨emb t, hemb_lt t⟩ (hemb_not_free t) _ hmemW _ hspec.1
        (fun i hi => (hspec.2 i hi).symm)
    have hmulti := multi_coord_forecast_bound hC hG_dep hG_anti hstep
      (N_start := r * n) (N_end := n * (n - 1))
      (B := cyl (sq^[s] (r * n)) p) (dependsOn_cyl _ p)
      (by
        have h1 : r * n ≤ (n - 1) * n := Nat.mul_le_mul_right n (by omega)
        calc r * n ≤ (n - 1) * n := h1
          _ = n * (n - 1) := Nat.mul_comm _ _)
      idx (fun a b hab => Nat.add_lt_add_left (emb.strictMono hab) _)
      (fun t => Nat.le_add_right _ _) (fun t => hKmin.trans (hidx_Kmin t))
      (fun t => by
        have h1 : r * n + emb t + 1 ≤ (r + 1) * n := by
          have := hemb_lt t; rw [Nat.add_mul, Nat.one_mul]; omega
        have h2 : (r + 1) * n ≤ (n - 1) * n := Nat.mul_le_mul_right n (by omega)
        have h3 : (n - 1) * n = n * (n - 1) := Nat.mul_comm _ _
        dsimp [idx]; omega)
      w hw_dep
    have hprod_le : (∏ t : Fin q, ENNReal.ofReal (C / Real.sqrt ((idx t : ℝ) + 1))) ≤
        ENNReal.ofReal ((C / Real.sqrt (Kmin : ℝ)) ^ q) := by
      calc
        ∏ t : Fin q, ENNReal.ofReal (C / Real.sqrt ((idx t : ℝ) + 1))
            ≤ ∏ _t : Fin q, ENNReal.ofReal (C / Real.sqrt (Kmin : ℝ)) := by
              apply Finset.prod_le_prod'
              intro t _
              apply ENNReal.ofReal_le_ofReal
              apply div_le_div_of_nonneg_left hC (Real.sqrt_pos.mpr (by positivity))
              apply Real.sqrt_le_sqrt
              have : Kmin ≤ idx t := hidx_Kmin t
              have : (Kmin : ℝ) ≤ (idx t : ℝ) := by exact_mod_cast this
              linarith
        _ = (ENNReal.ofReal (C / Real.sqrt (Kmin : ℝ))) ^ q := by simp
        _ = ENNReal.ofReal ((C / Real.sqrt (Kmin : ℝ)) ^ q) := by
              rw [ENNReal.ofReal_pow (by positivity)]
    calc
      μ (cyl (sq^[s] (r * n)) p ∩ (G (n * (n - 1)) ∩ E_row))
          ≤ μ (cyl (sq^[s] (r * n)) p ∩ G (n * (n - 1)) ∩
              ⋂ t : Fin q, {ω | X (idx t) ω = w t ω}) := measure_mono hsub_ev
      _ ≤ (∏ t : Fin q, ENNReal.ofReal (C / Real.sqrt ((idx t : ℝ) + 1))) *
            μ (cyl (sq^[s] (r * n)) p ∩ G (r * n)) := hmulti
      _ ≤ ENNReal.ofReal ((C / Real.sqrt (Kmin : ℝ)) ^ q) * μ (cyl (sq^[s] (r * n)) p) :=
            mul_le_mul' hprod_le (measure_mono Set.inter_subset_left)
  calc
    ∑ p : Fin (sq^[s] (r * n)) → Bool, μ (cyl (sq^[s] (r * n)) p ∩ (G (n * (n - 1)) ∩ E_row))
        ≤ ∑ p : Fin (sq^[s] (r * n)) → Bool,
            ENNReal.ofReal ((C / Real.sqrt (Kmin : ℝ)) ^ q) * μ (cyl (sq^[s] (r * n)) p) :=
          Finset.sum_le_sum (fun p _ => hper_p p)
    _ = ENNReal.ofReal ((C / Real.sqrt (Kmin : ℝ)) ^ q) *
          ∑ p : Fin (sq^[s] (r * n)) → Bool, μ (cyl (sq^[s] (r * n)) p) := by
          rw [Finset.mul_sum]
    _ = ENNReal.ofReal ((C / Real.sqrt (Kmin : ℝ)) ^ q) := by
          have hsum1 : ∑ p : Fin (sq^[s] (r * n)) → Bool, μ (cyl (sq^[s] (r * n)) p) = 1 := by
            have := measure_eq_sum_cyl (sq^[s] (r * n)) MeasurableSet.univ
            simpa using this.symm
          rw [hsum1, mul_one]

private lemma forecastProp_succ (u : Bool → ℝ) {s : ℕ} (hs : ForecastProp u s) :
    ForecastProp u (s + 1) := by
  classical
  intro ε hε
  obtain ⟨M₀, C, G, hC, hG_dep, hG_anti, hG_prob, hG_step⟩ := hs (ε / 2) (by linarith)
  let X (m : ℕ) (ω : Ω) := detSeq^[s] (fun i => u (ω i)) m
  let Mmat (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun r c => X (r.val * n + c.val) ω
  let Hind (n : ℕ) : Set Ω :=
    match n with
    | 0 => Set.univ
    | k + 1 => {ω | LinearIndependent ℝ (Fin.init (Mmat (k + 1) ω))}
  have hHind_dep : ∀ n, DependsOn (sq^[s] (n * (n - 1))) (Hind n) := by
    intro n
    cases n with
    | zero => exact dependsOn_univ _
    | succ k =>
      intro ω ω' h
      have heq : Fin.init (Mmat (k + 1) ω) = Fin.init (Mmat (k + 1) ω') := by
        ext r c
        apply fnDependsOn_detSeq_iter u s (r.val * (k + 1) + c.val) ω ω'
        intro i hi
        apply h i
        refine hi.trans_le (sq_iterate_mono s ?_)
        have h1 : r.val * (k + 1) + c.val + 1 ≤ (r.val + 1) * (k + 1) := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have h2 : (r.val + 1) * (k + 1) ≤ k * (k + 1) := Nat.mul_le_mul_right (k + 1) r.isLt
        rw [Nat.add_sub_cancel]
        calc r.val * (k + 1) + c.val + 1 ≤ k * (k + 1) := h1.trans h2
          _ = (k + 1) * k := Nat.mul_comm _ _
      simp only [Hind, Set.mem_ofPred_eq, heq]
  -- Bound `μ (G (n * (n - 1)) ∩ (Hind n)ᶜ) ≤ ENNReal.ofReal (K / n ^ 2)` for `n ≥ max (2 * M₀ + 20) 20`.
  let C₁ : ℝ := max C 1
  have hC₁_ge1 : 1 ≤ C₁ := le_max_right _ _
  have hC_le : C ≤ C₁ := le_max_left _ _
  let K : ℝ := 16 * C₁ ^ 6
  have hHind_err : ∀ n ≥ max (2 * M₀ + 20) 20,
      μ (G (n * (n - 1)) ∩ (Hind n)ᶜ) ≤ ENNReal.ofReal (K / (n : ℝ) ^ 2) := by
    intro n hn
    cases n with
    | zero => omega
    | succ k =>
      set m := k + 1
      let row (j : ℕ) (ω : Ω) : Fin m → ℝ := fun c => X (j * m + c.val) ω
      have hsub_union : G (m * (m - 1)) ∩ (Hind m)ᶜ ⊆
          ⋃ r ∈ (Finset.univ : Finset (Fin k)),
            (G (m * (m - 1)) ∩
              {ω | row r.val ω ∈ Submodule.span ℝ (Set.range fun j : Fin r.val => row j.val ω)}) := by
        intro ω ⟨hωG, hωH⟩
        simp only [Hind, Set.mem_compl_iff] at hωH
        have hnotli : ¬ LinearIndependent ℝ (fun r : Fin k => row r.val ω) := hωH
        by_contra hnot
        simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, Set.mem_inter_iff,
          Set.mem_ofPred_eq, not_exists, not_and] at hnot
        apply hnotli
        -- Show by induction on `t ≤ k` that the first `t` rows are linearly independent!
        have hind : ∀ t ≤ k, LinearIndependent ℝ (fun r : Fin t => row r.val ω) := by
          intro t ht
          induction t with
          | zero => exact linearIndependent_empty_type
          | succ t iht =>
            rw [linearIndependent_finSucc']
            refine ⟨iht (by omega), ?_⟩
            exact hnot ⟨t, ht⟩ hωG
        exact hind k le_rfl
      have hrow_le : ∀ r : Fin k,
          μ (G (m * (m - 1)) ∩
              {ω | row r.val ω ∈ Submodule.span ℝ (Set.range fun j : Fin r.val => row j.val ω)}) ≤
            if r.val = 0 then ENNReal.ofReal (8 * C₁ ^ 6 / (m : ℝ) ^ 3)
            else if r.val ≤ m / 2 then ENNReal.ofReal (C₁ ^ 6 / (m : ℝ) ^ 3)
            else if r.val < k - 1 then ENNReal.ofReal (3 * C₁ ^ 3 / (m : ℝ) ^ 3)
            else ENNReal.ofReal (2 * C₁ ^ 2 / (m : ℝ) ^ 2) := by
        intro r
        have hm_ge20 : 20 ≤ m := by omega
        have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
        split_ifs with hr0 hr_half hr_pen
        · have hb := row_in_span_bound hC hG_dep hG_anti hG_step
            (n := m) (r := r.val) (q := 6) (Kmin := m - 6)
            (by omega) (by omega) (by omega) (by omega)
            (fun c _ hc => by omega) (fun h => by omega)
          refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
          have hm6 : (m : ℝ) / 2 ≤ ((m - 6 : ℕ) : ℝ) := by
            have : m ≤ 2 * (m - 6) := by omega
            have : (m : ℝ) ≤ 2 * ((m - 6 : ℕ) : ℝ) := by exact_mod_cast this
            linarith
          have hstep1 : C / Real.sqrt ((m - 6 : ℕ) : ℝ) ≤ C₁ / Real.sqrt ((m : ℝ) / 2) :=
            div_le_div₀ (by positivity) hC_le (Real.sqrt_pos.mpr (by positivity))
              (Real.sqrt_le_sqrt hm6)
          have hpow : (C / Real.sqrt ((m - 6 : ℕ) : ℝ)) ^ 6 ≤ (C₁ / Real.sqrt ((m : ℝ) / 2)) ^ 6 :=
            pow_le_pow_left₀ (by positivity) hstep1 6
          refine hpow.trans_eq ?_
          rw [div_pow, show (Real.sqrt ((m : ℝ) / 2)) ^ 6 = ((Real.sqrt ((m : ℝ) / 2)) ^ 2) ^ 3 by ring,
            Real.sq_sqrt (by positivity)]
          field_simp; ring
        · have hb := row_in_span_bound hC hG_dep hG_anti hG_step
            (n := m) (r := r.val) (q := 6) (Kmin := m)
            (by omega) (by omega) (by omega) (by omega)
            (fun _ h _ => by omega) (fun h => Nat.le_mul_of_pos_left m h)
          refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
          have hstep1 : C / Real.sqrt (m : ℝ) ≤ C₁ / Real.sqrt (m : ℝ) :=
            div_le_div_of_nonneg_right hC_le (Real.sqrt_nonneg _)
          have hpow : (C / Real.sqrt (m : ℝ)) ^ 6 ≤ (C₁ / Real.sqrt (m : ℝ)) ^ 6 :=
            pow_le_pow_left₀ (by positivity) hstep1 6
          refine hpow.trans_eq ?_
          rw [div_pow, show (Real.sqrt (m : ℝ)) ^ 6 = ((Real.sqrt (m : ℝ)) ^ 2) ^ 3 by ring,
            Real.sq_sqrt (by positivity)]
        · have hM₀_le : M₀ ≤ (m / 2 + 1) * m := by
            have h1 : 2 * M₀ + 20 ≤ m := le_trans (le_max_left _ _) hn
            have h2 : 1 ≤ m / 2 + 1 := by omega
            nlinarith
          have hpos_km : 0 < (m / 2 + 1) * m := by positivity
          have hb := row_in_span_bound hC hG_dep hG_anti hG_step
            (n := m) (r := r.val) (q := 3) (Kmin := (m / 2 + 1) * m)
            (by omega) (by omega) hM₀_le hpos_km
            (fun _ h _ => by omega) (fun _ => Nat.mul_le_mul_right m (by omega))
          refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
          have hkm : (m : ℝ) ^ 2 / 2 ≤ (((m / 2 + 1) * m : ℕ) : ℝ) := by
            have h2 : m ≤ 2 * (m / 2 + 1) := by omega
            have h2m : m * m ≤ 2 * ((m / 2 + 1) * m) := by nlinarith
            have h2mR : (m : ℝ) * (m : ℝ) ≤ 2 * (((m / 2 + 1) * m : ℕ) : ℝ) := by exact_mod_cast h2m
            linarith
          have hstep1 : C / Real.sqrt (((m / 2 + 1) * m : ℕ) : ℝ) ≤
              C₁ / Real.sqrt ((m : ℝ) ^ 2 / 2) :=
            div_le_div₀ (by positivity) hC_le (Real.sqrt_pos.mpr (by positivity))
              (Real.sqrt_le_sqrt hkm)
          have hpow : (C / Real.sqrt (((m / 2 + 1) * m : ℕ) : ℝ)) ^ 3 ≤
              (C₁ / Real.sqrt ((m : ℝ) ^ 2 / 2)) ^ 3 :=
            pow_le_pow_left₀ (by positivity) hstep1 3
          refine hpow.trans ?_
          have hsq2 : (Real.sqrt ((m : ℝ) ^ 2 / 2)) ^ 3 = (m : ℝ) ^ 3 / (2 * Real.sqrt 2) := by
            rw [Real.sqrt_div (by positivity), Real.sqrt_sq hm_pos.le, div_pow,
              show (Real.sqrt 2) ^ 3 = (Real.sqrt 2) ^ 2 * Real.sqrt 2 by ring,
              Real.sq_sqrt (by norm_num)]
          rw [div_pow, hsq2, div_div_eq_mul_div]
          have h2s2 : 2 * Real.sqrt 2 ≤ 3 := by
            have hsq : (2 * Real.sqrt 2) ^ 2 ≤ (3 : ℝ) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
            nlinarith [Real.sqrt_nonneg 2]
          have hnum : C₁ ^ 3 * (2 * Real.sqrt 2) ≤ 3 * C₁ ^ 3 := by nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ C₁) 3]
          exact div_le_div_of_nonneg_right hnum (by positivity)
        · have hM₀_le : M₀ ≤ (m / 2 + 1) * m := by
            have h1 : 2 * M₀ + 20 ≤ m := le_trans (le_max_left _ _) hn
            have h2 : 1 ≤ m / 2 + 1 := by omega
            nlinarith
          have hpos_km : 0 < (m / 2 + 1) * m := by positivity
          have hb := row_in_span_bound hC hG_dep hG_anti hG_step
            (n := m) (r := r.val) (q := 2) (Kmin := (m / 2 + 1) * m)
            (by omega) (by omega) hM₀_le hpos_km
            (fun _ h _ => by omega) (fun _ => Nat.mul_le_mul_right m (by omega))
          refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
          have hkm : (m : ℝ) ^ 2 / 2 ≤ (((m / 2 + 1) * m : ℕ) : ℝ) := by
            have h2 : m ≤ 2 * (m / 2 + 1) := by omega
            have h2m : m * m ≤ 2 * ((m / 2 + 1) * m) := by nlinarith
            have h2mR : (m : ℝ) * (m : ℝ) ≤ 2 * (((m / 2 + 1) * m : ℕ) : ℝ) := by exact_mod_cast h2m
            linarith
          have hstep1 : C / Real.sqrt (((m / 2 + 1) * m : ℕ) : ℝ) ≤
              C₁ / Real.sqrt ((m : ℝ) ^ 2 / 2) :=
            div_le_div₀ (by positivity) hC_le (Real.sqrt_pos.mpr (by positivity))
              (Real.sqrt_le_sqrt hkm)
          have hpow : (C / Real.sqrt (((m / 2 + 1) * m : ℕ) : ℝ)) ^ 2 ≤
              (C₁ / Real.sqrt ((m : ℝ) ^ 2 / 2)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hstep1 2
          refine hpow.trans_eq ?_
          rw [div_pow, Real.sq_sqrt (by positivity)]
          field_simp
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
      have hC₁_pow : C₁ ^ 2 ≤ C₁ ^ 6 ∧ C₁ ^ 3 ≤ C₁ ^ 6 :=
        ⟨pow_le_pow_right₀ hC₁_ge1 (by decide), pow_le_pow_right₀ hC₁_ge1 (by decide)⟩
      calc
        μ (G (m * (m - 1)) ∩ (Hind m)ᶜ)
            ≤ μ (⋃ r ∈ (Finset.univ : Finset (Fin k)),
                (G (m * (m - 1)) ∩
                  {ω | row r.val ω ∈ Submodule.span ℝ (Set.range fun j : Fin r.val => row j.val ω)})) :=
              measure_mono hsub_union
        _ ≤ ∑ r : Fin k, μ (G (m * (m - 1)) ∩
              {ω | row r.val ω ∈ Submodule.span ℝ (Set.range fun j : Fin r.val => row j.val ω)}) :=
              measure_biUnion_finset_le _ _
        _ ≤ ∑ r : Fin k, ENNReal.ofReal
              (if r.val = 0 then 8 * C₁ ^ 6 / (m : ℝ) ^ 3
               else if r.val ≤ m / 2 then C₁ ^ 6 / (m : ℝ) ^ 3
               else if r.val < k - 1 then 3 * C₁ ^ 3 / (m : ℝ) ^ 3
               else 2 * C₁ ^ 2 / (m : ℝ) ^ 2) := by
              apply Finset.sum_le_sum
              intro r _
              have := hrow_le r
              split_ifs at this ⊢ <;> exact this
        _ = ENNReal.ofReal (∑ r : Fin k,
              (if r.val = 0 then 8 * C₁ ^ 6 / (m : ℝ) ^ 3
               else if r.val ≤ m / 2 then C₁ ^ 6 / (m : ℝ) ^ 3
               else if r.val < k - 1 then 3 * C₁ ^ 3 / (m : ℝ) ^ 3
               else 2 * C₁ ^ 2 / (m : ℝ) ^ 2)) := by
              rw [ENNReal.ofReal_sum_of_nonneg]
              intro r _; split_ifs <;> positivity
        _ ≤ ENNReal.ofReal (K / (m : ℝ) ^ 2) := by
              apply ENNReal.ofReal_le_ofReal
              have hterm : ∀ r : Fin k,
                  (if r.val = 0 then 8 * C₁ ^ 6 / (m : ℝ) ^ 3
                   else if r.val ≤ m / 2 then C₁ ^ 6 / (m : ℝ) ^ 3
                   else if r.val < k - 1 then 3 * C₁ ^ 3 / (m : ℝ) ^ 3
                   else 2 * C₁ ^ 2 / (m : ℝ) ^ 2) ≤
                  (if r.val = 0 then 8 * C₁ ^ 6 / (m : ℝ) ^ 2 else 0) +
                  (if r.val = k - 1 then 2 * C₁ ^ 6 / (m : ℝ) ^ 2 else 0) +
                  3 * C₁ ^ 6 / (m : ℝ) ^ 3 := by
                intro r
                have h32 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := by nlinarith
                have hnonneg2 : (0 : ℝ) ≤ if r.val = k - 1 then 2 * C₁ ^ 6 / (m : ℝ) ^ 2 else 0 := by
                  split_ifs <;> positivity
                have hnonneg3 : (0 : ℝ) ≤ 3 * C₁ ^ 6 / (m : ℝ) ^ 3 := by positivity
                by_cases h0 : r.val = 0
                · simp only [if_pos h0]
                  have hdiv : 8 * C₁ ^ 6 / (m : ℝ) ^ 3 ≤ 8 * C₁ ^ 6 / (m : ℝ) ^ 2 :=
                    div_le_div_of_nonneg_left (by positivity) (by positivity) h32
                  linarith
                · simp only [if_neg h0, zero_add]
                  by_cases h1 : r.val ≤ m / 2
                  · simp only [if_pos h1]
                    have hle : C₁ ^ 6 / (m : ℝ) ^ 3 ≤ 3 * C₁ ^ 6 / (m : ℝ) ^ 3 := by
                      apply div_le_div_of_nonneg_right _ (by positivity)
                      nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ C₁) 6]
                    linarith
                  · simp only [if_neg h1]
                    by_cases h2 : r.val < k - 1
                    · simp only [if_pos h2]
                      have hle : 3 * C₁ ^ 3 / (m : ℝ) ^ 3 ≤ 3 * C₁ ^ 6 / (m : ℝ) ^ 3 := by
                        apply div_le_div_of_nonneg_right _ (by positivity); linarith [hC₁_pow.2]
                      linarith
                    · have hr_last : r.val = k - 1 := by omega
                      simp only [if_neg h2, if_pos hr_last]
                      have hle : 2 * C₁ ^ 2 / (m : ℝ) ^ 2 ≤ 2 * C₁ ^ 6 / (m : ℝ) ^ 2 := by
                        apply div_le_div_of_nonneg_right _ (by positivity); linarith [hC₁_pow.1]
                      linarith
              calc
                ∑ r : Fin k,
                    (if r.val = 0 then 8 * C₁ ^ 6 / (m : ℝ) ^ 3
                     else if r.val ≤ m / 2 then C₁ ^ 6 / (m : ℝ) ^ 3
                     else if r.val < k - 1 then 3 * C₁ ^ 3 / (m : ℝ) ^ 3
                     else 2 * C₁ ^ 2 / (m : ℝ) ^ 2)
                    ≤ ∑ r : Fin k, ((if r.val = 0 then 8 * C₁ ^ 6 / (m : ℝ) ^ 2 else 0) +
                        (if r.val = k - 1 then 2 * C₁ ^ 6 / (m : ℝ) ^ 2 else 0) +
                        3 * C₁ ^ 6 / (m : ℝ) ^ 3) := Finset.sum_le_sum (fun r _ => hterm r)
                _ = (∑ r : Fin k, if r.val = 0 then 8 * C₁ ^ 6 / (m : ℝ) ^ 2 else 0) +
                    (∑ r : Fin k, if r.val = k - 1 then 2 * C₁ ^ 6 / (m : ℝ) ^ 2 else 0) +
                    (k : ℝ) * (3 * C₁ ^ 6 / (m : ℝ) ^ 3) := by
                      simp [Finset.sum_add_distrib]
                _ ≤ 8 * C₁ ^ 6 / (m : ℝ) ^ 2 + 2 * C₁ ^ 6 / (m : ℝ) ^ 2 +
                    (m : ℝ) * (3 * C₁ ^ 6 / (m : ℝ) ^ 3) := by
                      have hs1 : (∑ r : Fin k, if r.val = 0 then 8 * C₁ ^ 6 / (m : ℝ) ^ 2 else 0) =
                          8 * C₁ ^ 6 / (m : ℝ) ^ 2 := by
                        rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin k)]
                        · simp
                        · intro r _ hne; rw [if_neg]; intro h; exact hne (Fin.ext h)
                        · simp
                      have hs2 : (∑ r : Fin k, if r.val = k - 1 then 2 * C₁ ^ 6 / (m : ℝ) ^ 2 else 0) =
                          2 * C₁ ^ 6 / (m : ℝ) ^ 2 := by
                        rw [Finset.sum_eq_single (⟨k - 1, by omega⟩ : Fin k)]
                        · simp
                        · intro r _ hne; rw [if_neg]; intro h; exact hne (Fin.ext h)
                        · simp
                      have hkm : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show k ≤ m by omega)
                      rw [hs1, hs2]
                      gcongr
                _ = 13 * C₁ ^ 6 / (m : ℝ) ^ 2 := by field_simp; ring
                _ ≤ K / (m : ℝ) ^ 2 := by
                      apply div_le_div_of_nonneg_right _ (by positivity)
                      dsimp [K]; nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ C₁) 6]
  -- Choose `L ≥ max (2 * M₀ + 20) 20` so `∑_{j ≥ L} K / j^2 ≤ ε / 2`.
  have hsumm_K : Summable (fun j : ℕ => K / (j : ℝ) ^ 2) := by
    have h2 : Summable (fun j : ℕ => ((j : ℝ) ^ 2)⁻¹) :=
      (Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num)
    simpa [div_eq_mul_inv] using h2.mul_left K
  obtain ⟨L, hL_ge, hL_sum⟩ := exists_tail_sum_lt (fun j => by positivity) hsumm_K (by linarith : 0 < ε / 2)
    (max (2 * M₀ + 20) 20)
  let G' (m : ℕ) : Set Ω := G (m * m) ∩ ⋂ j ∈ Finset.Icc L m, Hind j
  refine ⟨L, C, G', hC, ?_, ?_, ?_, ?_⟩
  · intro m
    rw [Function.iterate_succ_apply]
    refine dependsOn_inter (hG_dep (m * m)) (dependsOn_biInter _ fun j hj => ?_)
    have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
    have hle : j * (j - 1) ≤ sq m := by
      dsimp [sq]; exact Nat.mul_le_mul hjm (by omega)
    exact dependsOn_mono (sq_iterate_mono s hle) (hHind_dep j)
  · intro m ω ⟨hG_m, hH_m⟩
    refine ⟨antitone_of_succ_subset hG_anti (by nlinarith) hG_m, ?_⟩
    simp only [Set.mem_iInter, Finset.mem_Icc] at hH_m ⊢
    intro j hj
    exact hH_m j ⟨hj.1, hj.2.trans (Nat.le_succ m)⟩
  · intro m
    have hsub_compl : (G' m)ᶜ ⊆ (G (m * m))ᶜ ∪
        ⋃ j ∈ Finset.Icc L m, (G (j * (j - 1)) ∩ (Hind j)ᶜ) := by
      intro ω hω
      by_cases hG : ω ∈ G (m * m)
      · right
        have hnotH : ¬ ω ∈ ⋂ j ∈ Finset.Icc L m, Hind j := fun h => hω ⟨hG, h⟩
        simp only [Set.mem_iInter, Finset.mem_Icc, not_forall] at hnotH
        obtain ⟨j, hj, hnotHj⟩ := hnotH
        refine Set.mem_biUnion (Finset.mem_Icc.mpr hj) ⟨?_, hnotHj⟩
        have hle : j * (j - 1) ≤ m * m := Nat.mul_le_mul hj.2 (by omega)
        exact antitone_of_succ_subset hG_anti hle hG
      · exact Or.inl hG
    calc
      μ (G' m)ᶜ ≤ μ ((G (m * m))ᶜ ∪ ⋃ j ∈ Finset.Icc L m, (G (j * (j - 1)) ∩ (Hind j)ᶜ)) :=
            measure_mono hsub_compl
      _ ≤ μ (G (m * m))ᶜ + μ (⋃ j ∈ Finset.Icc L m, (G (j * (j - 1)) ∩ (Hind j)ᶜ)) :=
            measure_union_le _ _
      _ ≤ ENNReal.ofReal (ε / 2) + ∑ j ∈ Finset.Icc L m, μ (G (j * (j - 1)) ∩ (Hind j)ᶜ) :=
            add_le_add (hG_prob _) (measure_biUnion_finset_le _ _)
      _ ≤ ENNReal.ofReal (ε / 2) + ∑ j ∈ Finset.Icc L m, ENNReal.ofReal (K / (j : ℝ) ^ 2) := by
            gcongr with j hj
            exact hHind_err j (hL_ge.trans (Finset.mem_Icc.mp hj).1)
      _ = ENNReal.ofReal (ε / 2) + ENNReal.ofReal (∑ j ∈ Finset.Icc L m, K / (j : ℝ) ^ 2) := by
            rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)]
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
            gcongr; exact hL_sum m
      _ = ENNReal.ofReal ε := by
            rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf
  · -- Forecast bound at level `s + 1` for `k ≥ L` (`n = k + 1`)!
    intro k hk H z hH hz
    set n := k + 1
    have hn_geL : L ≤ n := by omega
    have hkn : k * k ≤ n * k := Nat.mul_le_mul_right k (by omega)
    have hdep_lhs : DependsOn (sq^[s] (n * n))
        (H ∩ G' n ∩ {ω | detSeq^[s + 1] (fun m => u (ω m)) k = z ω}) := by
      have hH' : DependsOn (sq^[s] (n * n)) H := by
        rw [Function.iterate_succ_apply] at hH
        exact dependsOn_mono (sq_iterate_mono s (by dsimp [sq, n]; nlinarith)) hH
      have hG'n : DependsOn (sq^[s] (n * n)) (G' n) := by
        refine dependsOn_inter (hG_dep (n * n)) (dependsOn_biInter _ fun j hj => ?_)
        have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
        exact dependsOn_mono (sq_iterate_mono s (Nat.mul_le_mul hjn (by omega))) (hHind_dep j)
      have hdet : FnDependsOn (sq^[s] (n * n)) (fun ω => detSeq^[s + 1] (fun m => u (ω m)) k) := by
        have := fnDependsOn_detSeq_iter u (s + 1) k
        rwa [Function.iterate_succ_apply] at this
      have hz' : FnDependsOn (sq^[s] (n * n)) z := by
        rw [Function.iterate_succ_apply] at hz
        exact fnDependsOn_mono (sq_iterate_mono s (by dsimp [sq, n]; nlinarith)) hz
      exact dependsOn_inter (dependsOn_inter hH' hG'n) (dependsOn_eq_of_fn hdet hz')
    have hdep_rhs : DependsOn (sq^[s] (n * k)) (H ∩ G' k) := by
      rw [Function.iterate_succ_apply] at hH
      refine dependsOn_inter (dependsOn_mono (sq_iterate_mono s hkn) hH) ?_
      refine dependsOn_inter (dependsOn_mono (sq_iterate_mono s hkn) (hG_dep (k * k))) ?_
      refine dependsOn_biInter _ fun j hj => ?_
      have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
      exact dependsOn_mono (sq_iterate_mono s (Nat.mul_le_mul (hjk.trans (by omega)) (by omega)))
        (hHind_dep j)
    rw [measure_eq_sum_cyl (sq^[s] (n * k)) (dependsOn_measurable hdep_lhs)]
    rw [measure_eq_sum_cyl (sq^[s] (n * k)) (dependsOn_measurable hdep_rhs), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p _
    let Np := sq^[s] (n * k)
    let ω₀ := extPrefix Np p
    -- Check whether `ω₀ ∈ H ∩ G' k ∩ Hind n`.
    have hdep_H : DependsOn Np H := by
      rw [Function.iterate_succ_apply] at hH
      exact dependsOn_mono (sq_iterate_mono s hkn) hH
    have hdep_Hind : DependsOn Np (Hind n) := by
      simpa [Np, n] using hHind_dep n
    have hdep_G'k : DependsOn Np (G' k) := by
      refine dependsOn_inter (dependsOn_mono (sq_iterate_mono s hkn) (hG_dep (k * k))) ?_
      refine dependsOn_biInter _ fun j hj => ?_
      have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
      exact dependsOn_mono (sq_iterate_mono s (Nat.mul_le_mul (hjk.trans (by omega)) (by omega)))
        (hHind_dep j)
    have hdep_gate : DependsOn Np (H ∩ G' k ∩ Hind n) :=
      dependsOn_inter (dependsOn_inter hdep_H hdep_G'k) hdep_Hind
    by_cases hp : ω₀ ∈ H ∩ G' k ∩ Hind n
    · have hcyl_sub_rhs : cyl Np p ⊆ H ∩ G' k := by
        have h1 := cyl_inter_dependsOn_eq p (dependsOn_inter hdep_H hdep_G'k)
        rw [if_pos ⟨hp.1.1, hp.1.2⟩] at h1
        exact Set.inter_eq_left.mp h1
      have hli0 : LinearIndependent ℝ (Fin.init (Mmat n ω₀)) := hp.2
      obtain ⟨hcol, hpred_last⟩ := last_row_prediction (Mmat n ω₀) hli0
      let idx : ℕ := k * n + hcol.val
      have hidx_ge_M₀ : M₀ ≤ idx := by
        have h1 : 2 * M₀ + 20 ≤ L := le_trans (le_max_left _ _) hL_ge
        have h2 : L ≤ k := hk
        dsimp [idx, n]; nlinarith
      have hidx_ge_nk : n * k ≤ idx := by
        dsimp [idx]; rw [Nat.mul_comm]; exact Nat.le_add_right _ _
      have hidx_lt_nn : idx + 1 ≤ n * n := by
        dsimp [idx]; have := hcol.isLt; rw [show n * n = k * n + n by dsimp [n]; ring]; omega
      let z₀ : ℝ := z ω₀
      have hz_const : ∀ ω ∈ cyl Np p, z ω = z₀ := by
        intro ω hω
        rw [Function.iterate_succ_apply] at hz
        exact hz ω ω₀ (fun i hi => by
          have hi' : i < Np := hi.trans_le (sq_iterate_mono s hkn)
          have hci : ω i = p ⟨i, hi'⟩ := congrFun hω ⟨i, hi'⟩
          simp [ω₀, extPrefix, hi', hci])
      have hM_init_const : ∀ ω ∈ cyl Np p, Fin.init (Mmat n ω) = Fin.init (Mmat n ω₀) := by
        intro ω hω
        ext r c
        apply fnDependsOn_detSeq_iter u s (r.val * n + c.val) ω ω₀
        intro i hi
        have hlt : r.val * n + c.val + 1 ≤ n * k := by
          have h1 : r.val * n + c.val + 1 ≤ (r.val + 1) * n := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          have h2 : (r.val + 1) * n ≤ k * n := Nat.mul_le_mul_right n r.isLt
          calc r.val * n + c.val + 1 ≤ k * n := h1.trans h2
            _ = n * k := Nat.mul_comm _ _
        have hi' : i < Np := hi.trans_le (sq_iterate_mono s hlt)
        have hci : ω i = p ⟨i, hi'⟩ := congrFun hω ⟨i, hi'⟩
        simp [ω₀, extPrefix, hi', hci]
      let w_pred (ω : Ω) : ℝ :=
        if hex : ∃ v : Fin n → ℝ, (∀ i < hcol, v i = X (k * n + i.val) ω) ∧
            ((Mmat n ω₀).updateRow (Fin.last k) v).det = z₀ then
          (Classical.choose hex) hcol
        else 0
      have hw_dep : FnDependsOn (sq^[s] idx) w_pred := by
        intro ω ω' h
        have hpre : ∀ i < hcol, X (k * n + i.val) ω = X (k * n + i.val) ω' := by
          intro i hi
          apply fnDependsOn_detSeq_iter u s (k * n + i.val) ω ω'
          intro j hj
          exact h j (hj.trans_le (sq_iterate_mono s (by dsimp [idx]; omega)))
        have heq_ex : (∃ v : Fin n → ℝ, (∀ i < hcol, v i = X (k * n + i.val) ω) ∧
              ((Mmat n ω₀).updateRow (Fin.last k) v).det = z₀) ↔
            (∃ v : Fin n → ℝ, (∀ i < hcol, v i = X (k * n + i.val) ω') ∧
              ((Mmat n ω₀).updateRow (Fin.last k) v).det = z₀) :=
          exists_congr (fun v => and_congr_left (fun _ =>
            forall₂_congr (fun i hi => by rw [hpre i hi])))
        dsimp only [w_pred]
        split_ifs with h1 h2 h3
        · have hc1 := Classical.choose_spec h1
          have hc2 := Classical.choose_spec h2
          exact hpred_last _ _ (fun i hi => (hc1.1 i hi).trans ((hpre i hi).trans (hc2.1 i hi).symm))
            (hc1.2.trans hc2.2.symm)
        · exact (h2 (heq_ex.mp h1)).elim
        · exact (h1 (heq_ex.mpr h3)).elim
        · rfl
      have hsub_ev : cyl Np p ∩ (H ∩ G' n ∩ {ω | detSeq^[s + 1] (fun m => u (ω m)) k = z ω}) ⊆
          cyl Np p ∩ G (idx + 1) ∩ {ω | X idx ω = w_pred ω} := by
        intro ω ⟨hωp, ⟨_, hωG'n⟩, hωdet⟩
        refine ⟨⟨hωp, antitone_of_succ_subset hG_anti hidx_lt_nn hωG'n.1⟩, ?_⟩
        let v : Fin n → ℝ := fun c => X (k * n + c.val) ω
        have hdet_upd : ((Mmat n ω₀).updateRow (Fin.last k) v).det = z₀ := by
          have hMeq : (Mmat n ω₀).updateRow (Fin.last k) v = Mmat n ω := by
            ext r c
            by_cases hr : r = Fin.last k
            · subst hr; simp [v, Mmat, Fin.last]
            · rw [Matrix.updateRow_ne hr]
              have hr_lt : r.val < k := by
                have := r.isLt
                have : r.val ≠ k := fun h => hr (Fin.ext (by simpa [Fin.last] using h))
                omega
              have hinit := congrFun (congrFun (hM_init_const ω hωp) ⟨r.val, hr_lt⟩) c
              simpa [Fin.init, Fin.castSucc] using hinit.symm
          rw [hMeq]
          have hiter : detSeq^[s + 1] (fun m => u (ω m)) k = (Mmat n ω).det := by
            rw [Function.iterate_succ_apply']; rfl
          rw [← hiter, hωdet, hz_const ω hωp]
        have hex : ∃ v' : Fin n → ℝ, (∀ i < hcol, v' i = X (k * n + i.val) ω) ∧
            ((Mmat n ω₀).updateRow (Fin.last k) v').det = z₀ :=
          ⟨v, fun _ _ => rfl, hdet_upd⟩
        simp only [Set.mem_ofPred_eq, w_pred, dif_pos hex]
        have hspec := Classical.choose_spec hex
        exact hpred_last v (Classical.choose hex) (fun i hi => (hspec.1 i hi).symm)
          (hdet_upd.trans hspec.2.symm)
      have hcyl_dep_idx : DependsOn (sq^[s] idx) (cyl Np p) :=
        dependsOn_mono (sq_iterate_mono s hidx_ge_nk) (dependsOn_cyl Np p)
      have hstep_s := hG_step idx hidx_ge_M₀ (cyl Np p) w_pred hcyl_dep_idx hw_dep
      have hcoef_le : C / Real.sqrt ((idx : ℝ) + 1) ≤ C / Real.sqrt ((k : ℝ) + 1) := by
        apply div_le_div_of_nonneg_left hC (Real.sqrt_pos.mpr (by positivity))
        apply Real.sqrt_le_sqrt
        have : k + 1 ≤ idx + 1 := by dsimp [idx, n]; nlinarith [show 1 ≤ k by omega]
        exact_mod_cast this
      have hG_idx_sub : cyl Np p ∩ G idx ⊆ cyl Np p ∩ (H ∩ G' k) := fun ω ⟨hωp, _⟩ =>
        ⟨hωp, hcyl_sub_rhs hωp⟩
      calc
        μ (cyl Np p ∩ (H ∩ G' n ∩ {ω | detSeq^[s + 1] (fun m => u (ω m)) k = z ω}))
            ≤ μ (cyl Np p ∩ G (idx + 1) ∩ {ω | X idx ω = w_pred ω}) := measure_mono hsub_ev
        _ ≤ ENNReal.ofReal (C / Real.sqrt ((idx : ℝ) + 1)) * μ (cyl Np p ∩ G idx) := hstep_s
        _ ≤ ENNReal.ofReal (C / Real.sqrt ((k : ℝ) + 1)) * μ (cyl Np p ∩ (H ∩ G' k)) :=
              mul_le_mul' (ENNReal.ofReal_le_ofReal hcoef_le) (measure_mono hG_idx_sub)
    · have hemp : cyl Np p ∩ (H ∩ G' k ∩ Hind n) = ∅ := by
        rw [cyl_inter_dependsOn_eq p hdep_gate, if_neg hp]
      have hsub_empty : cyl Np p ∩ (H ∩ G' n ∩ {ω | detSeq^[s + 1] (fun m => u (ω m)) k = z ω}) ⊆
          cyl Np p ∩ (H ∩ G' k ∩ Hind n) := by
        intro ω ⟨hωp, ⟨hωH, hωG'n⟩, _⟩
        refine ⟨hωp, ⟨hωH, ?_⟩, ?_⟩
        · refine ⟨antitone_of_succ_subset hG_anti (by dsimp [n]; nlinarith) hωG'n.1, ?_⟩
          have h2 := hωG'n.2
          simp only [Set.mem_iInter, Finset.mem_Icc] at h2 ⊢
          intro j hj; exact h2 j ⟨hj.1, hj.2.trans (Nat.le_succ k)⟩
        · have h2 := hωG'n.2
          simp only [Set.mem_iInter, Finset.mem_Icc] at h2
          exact h2 n ⟨hn_geL, le_rfl⟩
      have hemp2 : cyl Np p ∩ (H ∩ G' n ∩
          {ω | detSeq^[s + 1] (fun m => u (ω m)) k = z ω}) = ∅ :=
        Set.subset_eq_empty hsub_empty hemp
      rw [hemp2, measure_empty]
      exact bot_le

/-! ## Section 6: Induction over all depths and proof of `OMA.solution` -/

private lemma forecastProp_all (u : Bool → ℝ) (hu : Function.Injective u) :
    ∀ s ≥ 1, ForecastProp u s := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => exact forecastProp_one u hu
  | succ s _ ih => exact forecastProp_succ u ih

private lemma tendsto_forecast_zero (u : Bool → ℝ) (hu : Function.Injective u)
    {s : ℕ} (hs : 0 < s) (z : ℕ → Ω → ℝ)
    (hz : ∀ᶠ k in atTop, forecast (fun ω m => u (ω m)) s k (z k)) :
    Tendsto (fun k => μ {ω | detSeq^[s] (fun m => u (ω m)) k = z k ω}) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  by_cases htop : δ = ⊤
  · subst htop; exact ⟨0, fun _ _ => le_top⟩
  · let ε : ℝ := δ.toReal / 2
    have hε : 0 < ε := by
      have := ENNReal.toReal_pos (ne_of_gt hδ) htop
      dsimp [ε]; linarith
    obtain ⟨M, C, G, hC, _, _, hG_prob, hG_step⟩ := forecastProp_all u hu s hs ε hε
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hz
    have hC_tend : Tendsto (fun k : ℕ => C / Real.sqrt ((k : ℝ) + 1)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun k : ℕ => Real.sqrt ((k : ℝ) + 1)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact tendsto_const_nhds.div_atTop hsq
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hC_tend.eventually (gt_mem_nhds hε))
    refine ⟨max M (max N₁ N₂), fun k hk => ?_⟩
    have hkM : M ≤ k := (le_max_left _ _).trans hk
    have hkN₁ : N₁ ≤ k := ((le_max_left _ _).trans (le_max_right _ _)).trans hk
    have hkN₂ : N₂ ≤ k := ((le_max_right _ _).trans (le_max_right _ _)).trans hk
    have hzk : FnDependsOn (sq^[s] k) (z k) := fun ω ω' h =>
      hN₁ k hkN₁ ω ω' (fun m hm => congrArg u (h m hm))
    have hsub : {ω | detSeq^[s] (fun m => u (ω m)) k = z k ω} ⊆
        (G (k + 1))ᶜ ∪ (Set.univ ∩ G (k + 1) ∩
          {ω | detSeq^[s] (fun m => u (ω m)) k = z k ω}) := by
      intro ω hω
      by_cases hG : ω ∈ G (k + 1)
      · exact Or.inr ⟨⟨trivial, hG⟩, hω⟩
      · exact Or.inl hG
    have hstep := hG_step k hkM Set.univ (z k) (dependsOn_univ _) hzk
    have hμ_le1 : μ (Set.univ ∩ G k) ≤ 1 := by
      calc μ (Set.univ ∩ G k) ≤ μ Set.univ := measure_mono Set.inter_subset_left
        _ = 1 := measure_univ
    calc
      μ {ω | detSeq^[s] (fun m => u (ω m)) k = z k ω}
          ≤ μ ((G (k + 1))ᶜ ∪ (Set.univ ∩ G (k + 1) ∩
              {ω | detSeq^[s] (fun m => u (ω m)) k = z k ω})) := measure_mono hsub
      _ ≤ μ (G (k + 1))ᶜ + μ (Set.univ ∩ G (k + 1) ∩
            {ω | detSeq^[s] (fun m => u (ω m)) k = z k ω}) := measure_union_le _ _
      _ ≤ ENNReal.ofReal ε + ENNReal.ofReal (C / Real.sqrt ((k : ℝ) + 1)) * μ (Set.univ ∩ G k) :=
            add_le_add (hG_prob _) hstep
      _ ≤ ENNReal.ofReal ε + ENNReal.ofReal ε * 1 := by
            gcongr
            exact (hN₂ k hkN₂).le
      _ = ENNReal.ofReal (ε + ε) := by
            rw [mul_one, ENNReal.ofReal_add hε.le hε.le]
      _ = δ := by
            have : ε + ε = δ.toReal := by dsimp [ε]; ring
            rw [this, ENNReal.ofReal_toReal htop]

end MO511750Proof

theorem OMA.solution : type_of% @OMA.S_mo_511750.main := by
  intro A ⟨x, hx, y, hy, hxy⟩
  let u : Bool → ℝ := fun b => if b then y else x
  have hu : Function.Injective u := by
    intro b₁ b₂ h
    cases b₁ <;> cases b₂ <;> simp [u, hxy, hxy.symm] at h ⊢
  have hae : ∀ᵐ ω ∂MO511750Proof.μ, ¬ IsGood (fun m => u (ω m)) :=
    MO511750Proof.ae_bad_of_forecasts MO511750Proof.μ (fun ω m => u (ω m))
      (fun s hs z hz => MO511750Proof.tendsto_forecast_zero u hu hs z hz)
  obtain ⟨ω, hω⟩ := hae.exists
  refine ⟨fun m => u (ω m), fun m => ?_, hω⟩
  cases h : ω m
  · simp [u, h, hx]
  · simp [u, h, hy]


