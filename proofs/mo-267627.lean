import OMAStatements.S_mo_267627

open OMA.S_mo_267627
open Filter MeasureTheory ProbabilityTheory
open scoped unitInterval BigOperators

namespace OMA.P_mo_267627

instance (m : ℕ) : NeZero (degree m) := ⟨by unfold degree; positivity⟩

def graph (m : ℕ) (l r : Side m) : Prop :=
  match l, r with
  | none, none => False
  | none, some (_, b) => b = 0
  | some (_, a), none => a = 0
  | some (i, a), some (j, b) => i = j ∧ ¬ (a = 0 ∧ b = 0)

lemma symm (m : ℕ) (l r : Side m) : graph m l r ↔ graph m r l := by
  cases l <;> cases r <;> simp [graph, eq_comm, and_comm]

def nbr (m : ℕ) (l : Side m) (j : Fin (degree m)) : Side m :=
  match l with
  | none => some (j, 0)
  | some (i, a) => if a = 0 then Equiv.swap none (some (i, 0)) (some (i, j)) else some (i, j)

lemma nbr_inj (m : ℕ) (l : Side m) : Function.Injective (nbr m l) := by
  cases l with
  | none => intro a b h; simpa [nbr] using h
  | some q =>
    rcases q with ⟨i,a⟩
    by_cases ha : a = 0
    · intro j k h
      simp only [nbr, ha, if_true] at h
      simpa using (Equiv.swap (none : Side m) (some (i, 0))).injective h
    · intro j k h; simpa [nbr, ha] using h

lemma nbr_range (m : ℕ) (l r : Side m) : graph m l r ↔ ∃ j, nbr m l j = r := by
  cases l with
  | none =>
    cases r with
    | none => simp [graph, nbr]
    | some q => rcases q with ⟨i,a⟩; simp [graph, nbr, eq_comm]
  | some q =>
    rcases q with ⟨i,a⟩
    cases r with
    | none =>
      change a = 0 ↔ ∃ j, nbr m (some (i,a)) j = none
      constructor
      · intro ha; exact ⟨0, by simp [nbr, graph, ha]⟩
      · rintro ⟨j,hj⟩
        by_contra ha
        simp [nbr, ha] at hj
    | some q =>
      rcases q with ⟨j,b⟩
      by_cases ha : a = 0 <;> simp [graph, nbr, ha, Equiv.swap_apply_def] <;> grind

lemma regular (m : ℕ) (l : Side m) : Nat.card {r // graph m l r} = degree m := by
  classical
  have h : {r | graph m l r} = Set.range (nbr m l) := by ext r; exact nbr_range m l r
  change Nat.card ↑{r | graph m l r} = _
  rw [h, Nat.card_range_of_injective (nbr_inj m l)]
  simp

lemma matched (m : ℕ) (w : Coin m) (h : hasPerfectMatching (retained (graph m) w)) :
    ∃ i : Fin (degree m), w (none, some (i, 0)) = true ∧ w (some (i, 0), none) = true := by
  classical
  obtain ⟨f, hf⟩ := h
  cases h0 : f none with
  | none => simpa [h0, retained, graph] using hf none
  | some q =>
    rcases q with ⟨i,a⟩
    have ha : a = 0 := by simpa [h0, retained, graph] using (hf none).1
    subst a
    refine ⟨i, by simpa [h0] using (hf none).2, ?_⟩
    by_contra hn
    have hg (j : Fin (degree m)) : ∃ b : Fin (degree m), f (some (i,j)) = some (i,b) := by
      cases h1 : f (some (i,j)) with
      | none =>
        have hj : j = 0 := by simpa [h1, graph] using (hf (some (i,j))).1
        subst j
        exact (hn (by simpa [h1] using (hf (some (i,0))).2)).elim
      | some q =>
        rcases q with ⟨k,b⟩
        have hk : i = k := (by simpa [h1, graph] using (hf (some (i,j))).1 : i = k ∧ ¬ (j = 0 ∧ b = 0)).1
        exact ⟨b, by simpa [← hk] using h1⟩
    choose g hg using hg
    have hi : Function.Injective g := by
      intro j k hj
      have e := f.injective ((hg j).trans ((hg k) ▸ congrArg (fun b => some (i,b)) hj))
      simpa using e
    obtain ⟨j,hj⟩ := Finite.surjective_of_injective hi 0
    have e := f.injective ((hg j).trans (by rw [hj, h0]))
    simp at e

noncomputable def forced (m : ℕ) (s : Finset (Side m × Side m)) (b : Bool) : Set (Coin m) :=
  (s : Set (Side m × Side m)).pi fun _ => {b}

lemma forced_prob (m : ℕ) (s : Finset (Side m × Side m)) (b : Bool) :
    (sampling m).real (forced m s b) = (if b then (keepProbability m : ℝ) else 1 - (keepProbability m : ℝ)) ^ s.card := by
  classical
  rw [forced, sampling, measureReal_def, Measure.pi_pi_finset, ENNReal.toReal_prod]
  cases b <;> simp [← measureReal_def, Finset.prod_const]

noncomputable def edges (m : ℕ) (l : Side m) (b : Bool) : Finset (Side m × Side m) :=
  Finset.univ.image (fun j : Fin (degree m) => if b then (l, nbr m l j) else (nbr m l j, l))

lemma edges_card (m : ℕ) (l : Side m) (b : Bool) : (edges m l b).card = degree m := by
  unfold edges
  rw [Finset.card_image_of_injective]
  · simp
  · cases b <;> intro j k h <;> simp at h <;> exact nbr_inj m l h

noncomputable def pairEdges (m : ℕ) (i : Fin (degree m)) : Finset (Side m × Side m) :=
  {(none, some (i,0)), (some (i,0), none)}

lemma bad_bound (m : ℕ) :
    (sampling m).real {w | ¬ (noIsolated (retained (graph m) w) ∧ ¬ hasPerfectMatching (retained (graph m) w))} ≤
    2 * (Fintype.card (Side m) : ℝ) * (1 - (keepProbability m : ℝ)) ^ degree m +
      (degree m : ℝ) * (keepProbability m : ℝ)^2 := by
  classical
  haveI : IsProbabilityMeasure (sampling m) := by unfold sampling; infer_instance
  let A := fun l : Side m => forced m (edges m l true) false
  let B := fun l : Side m => forced m (edges m l false) false
  let C := fun i : Fin (degree m) => forced m (pairEdges m i) true
  have hsub : {w | ¬ (noIsolated (retained (graph m) w) ∧ ¬ hasPerfectMatching (retained (graph m) w))} ⊆
      (⋃ l, A l) ∪ (⋃ l, B l) ∪ (⋃ i, C i) := by
    intro w hw
    have hbad : (¬ (∀ l, ∃ r, retained (graph m) w l r)) ∨
        (¬ (∀ r, ∃ l, retained (graph m) w l r)) ∨ hasPerfectMatching (retained (graph m) w) := by
      change ¬ (noIsolated (retained (graph m) w) ∧ ¬ hasPerfectMatching (retained (graph m) w)) at hw
      unfold noIsolated at hw
      tauto
    rcases hbad with hl | hr | hm
    · push_neg at hl
      obtain ⟨l,hl⟩ := hl
      refine Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨l, ?_⟩))
      intro e he
      change e ∈ edges m l true at he
      obtain ⟨j,-,rfl⟩ := Finset.mem_image.mp he
      have hn : ¬ w (l, nbr m l j) = true := fun h =>
        hl (nbr m l j) ⟨(nbr_range m l _).2 ⟨j,rfl⟩, h⟩
      simpa using hn
    · push_neg at hr
      obtain ⟨r,hr⟩ := hr
      refine Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨r, ?_⟩))
      intro e he
      change e ∈ edges m r false at he
      obtain ⟨j,-,rfl⟩ := Finset.mem_image.mp he
      have hn : ¬ w (nbr m r j, r) = true := fun h =>
        hr (nbr m r j) ⟨(symm m _ _).2 ((nbr_range m r _).2 ⟨j,rfl⟩), h⟩
      simpa using hn
    · obtain ⟨i,hi,hj⟩ := matched m w hm
      exact Or.inr (Set.mem_iUnion.mpr ⟨i, by
        intro e he
        change e ∈ pairEdges m i at he
        simp [pairEdges] at he
        rcases he with rfl | rfl <;> assumption⟩)
  have ha := measureReal_iUnion_fintype_le (μ := sampling m) A
  have hb := measureReal_iUnion_fintype_le (μ := sampling m) B
  have hc := measureReal_iUnion_fintype_le (μ := sampling m) C
  simp only [A, forced_prob, Bool.false_eq_true, if_false, edges_card, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at ha
  simp only [B, forced_prob, Bool.false_eq_true, if_false, edges_card, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hb
  have hcard (i : Fin (degree m)) : (pairEdges m i).card = 2 := by simp [pairEdges]
  simp only [C, forced_prob, if_true, hcard, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hc
  linarith [measureReal_mono (μ := sampling m) hsub,
    measureReal_union_le (μ := sampling m) ((⋃ l, A l) ∪ (⋃ l, B l)) (⋃ i, C i),
    measureReal_union_le (μ := sampling m) (⋃ l, A l) (⋃ l, B l)]

lemma degree_real (m : ℕ) : (degree m : ℝ) = ((m : ℝ) + 1)^4 := by simp [degree]
lemma side_real (m : ℕ) : (Fintype.card (Side m) : ℝ) = ((m : ℝ) + 1)^8 + 1 := by
  simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Nat.cast_add, Nat.cast_mul, Nat.cast_one, degree_real]
  ring
lemma prob_real (m : ℕ) : (keepProbability m : ℝ) = (1 / ((m : ℝ) + 1))^3 := rfl

end OMA.P_mo_267627

open OMA.P_mo_267627

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_267627.main := by
  classical
  refine ⟨graph, fun m => ⟨regular m, fun r => ?_⟩, ?_, ?_⟩
  · have h : (fun l => graph m l r) = (fun l => graph m r l) := funext fun l => propext (symm m l r)
    change Nat.card {l // (fun l => graph m l r) l} = _
    rw [h]
    exact regular m r
  · let x : ℕ → ℝ := fun m => (m : ℝ) + 1
    have hx : Tendsto x atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    filter_upwards [hx.eventually ((Real.isLittleO_log_id_atTop.bound (c := 1/32) (by norm_num))),
      hx.eventually (eventually_ge_atTop (4 : ℝ))] with m hm hm4
    have hxpos : 0 < x m := by positivity
    have hl : Real.log (x m) ≤ (1/32) * x m := by
      have hnon : 0 ≤ Real.log (x m) := Real.log_nonneg (by linarith)
      simpa only [Real.norm_eq_abs, abs_of_nonneg hnon, id, abs_of_pos hxpos] using hm
    rw [side_real, degree_real, prob_real]
    change 2 * Real.log (x m ^ 8 + 1) / x m ^ 4 ≤ (1 / x m)^3
    have hlog := Real.log_le_log (by positivity : 0 < x m ^ 8 + 1)
      (show x m ^ 8 + 1 ≤ 2 * x m ^ 8 by nlinarith [one_le_pow₀ (show 1 ≤ x m by linarith) (n := 8)])
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    apply (div_le_iff₀ (by positivity)).2
    have he : (1 / x m)^3 * x m^4 = x m := by field_simp
    rw [he]
    norm_num at hlog h2
    linarith
  · let x : ℕ → ℝ := fun m => (m : ℝ) + 1
    have hx : Tendsto x atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have ht : Tendsto (fun t : ℝ => 2 * (t^8+1) * Real.exp (-t) + (t^2)⁻¹) atTop (nhds 0) := by
      convert ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 8).add Real.tendsto_exp_neg_atTop_nhds_zero).const_mul 2 |>.add ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).inv_tendsto_atTop) using 1
      · ext t; simp only [Pi.inv_apply, inv_pow]; ring
      · simp
    have hb : Tendsto (fun m => (sampling m).real {w | ¬ (noIsolated (retained (graph m) w) ∧ ¬ hasPerfectMatching (retained (graph m) w))}) atTop (nhds 0) := by
      apply squeeze_zero (fun m => ENNReal.toReal_nonneg) ?_ (ht.comp hx)
      intro m
      have hp := (keepProbability m).2
      have hxpos : 0 < x m := by positivity
      have hpow : (1 - (keepProbability m : ℝ))^degree m ≤ Real.exp (-x m) := by
        calc
          _ ≤ Real.exp (-(keepProbability m : ℝ)) ^ degree m :=
            pow_le_pow_left₀ (by linarith [hp.2]) (by linarith [Real.add_one_le_exp (-(keepProbability m : ℝ))]) _
          _ = _ := by rw [← Real.exp_nat_mul, degree_real, prob_real]; congr 1; change x m^4 * -((1/x m)^3) = -x m; field_simp
      refine (bad_bound m).trans ?_
      change _ ≤ 2 * (x m^8+1) * Real.exp (-x m) + (x m^2)⁻¹
      rw [side_real, degree_real, prob_real]
      change 2 * (x m^8+1) * (1-(1/x m)^3)^degree m + x m^4 * ((1/x m)^3)^2 ≤ _
      have he : x m^4 * ((1/x m)^3)^2 = (x m^2)⁻¹ := by field_simp
      rw [he]
      rw [prob_real] at hpow
      gcongr
    convert tendsto_const_nhds (x := (1 : ℝ)) |>.sub hb using 1
    · ext m
      haveI : IsProbabilityMeasure (sampling m) := by unfold sampling; infer_instance
      rw [← probReal_compl_eq_one_sub (Set.to_countable _).measurableSet]
      congr 1
      ext w
      simp
    · norm_num
