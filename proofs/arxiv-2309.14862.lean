import OMAStatements.S_arxiv_2309_14862

/- For every n and every set of triples on Fin n in which each distinct pair
belongs to exactly one triple, there exist open convex subsets U i of
EuclideanSpace ℝ (Fin 49) such that for every s : Finset (Fin n),
s.card ≤ 1 or s is a block if and only if there is a point belonging to
U i exactly for the indices i belonging to s. -/

open scoped BigOperators
open Finset

namespace SteinerOpen

private abbrev E := EuclideanSpace ℝ (Fin 49)

private noncomputable def poly {n : ℕ} (s : Finset (Fin n)) : Polynomial ℝ :=
  (∏ i ∈ s, (Polynomial.X - Polynomial.C (i.val : ℝ))) ^ 2

private def pairIndex : Fin 7 × Fin 7 ≃ Fin 49 := finProdFinEquiv

private noncomputable def point {n : ℕ} (s : Finset (Fin n)) : E :=
  WithLp.toLp 2 fun q =>
    (poly s).coeff (pairIndex.symm q).1.val * (poly s).coeff (pairIndex.symm q).2.val

private noncomputable def evalPair {n : ℕ} (a b : Fin n) : E →L[ℝ] ℝ :=
  ∑ q : Fin 7 × Fin 7,
    ((a.val : ℝ) ^ q.1.val * (b.val : ℝ) ^ q.2.val) • EuclideanSpace.proj (pairIndex q)

private theorem eval_poly {n : ℕ} (s : Finset (Fin n)) (a : Fin n) :
    (poly s).eval (a.val : ℝ) = (∏ i ∈ s, ((a.val : ℝ) - i.val)) ^ 2 := by
  simp [poly, Polynomial.eval_prod]

private theorem eval_poly_zero {n : ℕ} {s : Finset (Fin n)} {a : Fin n} (ha : a ∈ s) :
    (poly s).eval (a.val : ℝ) = 0 := by
  rw [eval_poly, Finset.prod_eq_zero ha (sub_self _), zero_pow (by decide : 2 ≠ 0)]

private theorem eval_poly_pos {n : ℕ} {s : Finset (Fin n)} {a : Fin n} (ha : a ∉ s) :
    0 < (poly s).eval (a.val : ℝ) := by
  rw [eval_poly]
  apply sq_pos_of_ne_zero
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  apply sub_ne_zero.mpr
  intro h
  have hv : a.val = i.val := by exact_mod_cast h
  exact ha (Fin.ext hv ▸ hi)

private theorem evalPair_point {n : ℕ} {s : Finset (Fin n)} (hs : s.card ≤ 3) (a b : Fin n) :
    evalPair a b (point s) = (poly s).eval (a.val : ℝ) * (poly s).eval (b.val : ℝ) := by
  have hprod :
      (∏ i ∈ s, (Polynomial.X - Polynomial.C (i.val : ℝ))).natDegree ≤ s.card := by
    calc
      _ ≤ ∑ i ∈ s, (Polynomial.X - Polynomial.C (i.val : ℝ)).natDegree :=
        Polynomial.natDegree_prod_le _ _
      _ = s.card := by
        simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]
  have hdeg : (poly s).natDegree < 7 := by
    have h := Polynomial.natDegree_pow_le_of_le 2 hprod
    unfold poly
    omega
  rw [Polynomial.eval_eq_sum_range' hdeg, Polynomial.eval_eq_sum_range' hdeg,
    ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range, Finset.sum_mul]
  simp only [evalPair, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  change (a.val : ℝ) ^ i.val * (b.val : ℝ) ^ j.val * (point s) (pairIndex (i,j)) = _
  simp only [point, WithLp.toLp_ofLp, Equiv.symm_apply_apply]
  ring

private theorem point_inj {n : ℕ} {s t : Finset (Fin n)}
    (hs : s.card ≤ 3) (ht : t.card ≤ 3) (h : point s = point t) : s = t := by
  ext i
  constructor
  · intro hi
    by_contra hn
    have he := congrArg (evalPair i i) h
    rw [evalPair_point hs, evalPair_point ht, eval_poly_zero hi, zero_mul] at he
    exact (mul_pos (eval_poly_pos hn) (eval_poly_pos hn)).ne' he.symm
  · intro hi
    by_contra hn
    have he := congrArg (evalPair i i) h
    rw [evalPair_point hs, evalPair_point ht, eval_poly_zero hi, zero_mul] at he
    exact (mul_pos (eval_poly_pos hn) (eval_poly_pos hn)).ne' he

private noncomputable def light {n : ℕ} (t : Finset (Fin n)) (k : Fin n) :
    E →L[ℝ] ℝ :=
  ∑ a ∈ t.erase k, ∑ b ∈ (t.erase k).erase a, evalPair a b

private theorem light_zero {n : ℕ} {s t : Finset (Fin n)} (hs : s.card ≤ 3)
    {k i : Fin n} (hi : i ∈ s) (hit : i ∈ t.erase k) (ht : (t.erase k).card = 2) :
    light t k (point s) = 0 := by
  rw [light, ContinuousLinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro a ha
  rw [ContinuousLinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro b hb
  obtain ⟨hba, hbt⟩ := Finset.mem_erase.mp hb
  have hpair : ({a, b} : Finset (Fin n)) = t.erase k := by
    apply Finset.eq_of_subset_of_card_le
    · intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact ha
      · exact hbt
    · simp [ht, hba.symm]
  have him : i ∈ ({a, b} : Finset (Fin n)) := hpair.symm ▸ hit
  rw [evalPair_point hs]
  simp only [Finset.mem_insert, Finset.mem_singleton] at him
  rcases him with rfl | rfl
  · rw [eval_poly_zero hi, zero_mul]
  · rw [eval_poly_zero hi, mul_zero]

private theorem light_pos {n : ℕ} {s t : Finset (Fin n)} (hs : s.card ≤ 3)
    {k : Fin n} (ht : (t.erase k).card = 2) (hdis : ∀ a ∈ t.erase k, a ∉ s) :
    0 < light t k (point s) := by
  rw [light, ContinuousLinearMap.sum_apply]
  have ha : (t.erase k).Nonempty := Finset.card_pos.mp (by omega)
  apply Finset.sum_pos
  · intro a ham
    rw [ContinuousLinearMap.sum_apply]
    apply Finset.sum_pos
    · intro b hbm
      rw [evalPair_point hs]
      exact mul_pos (eval_poly_pos (hdis a ham))
        (eval_poly_pos (hdis b (Finset.mem_of_mem_erase hbm)))
    · apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem ham, ht]
      decide
  · exact ha

private theorem positive_uniform {J : Type*} [Fintype J] (f : J → ℝ)
    (hf : ∀ j, 0 < f j) : ∃ r : ℝ, 0 < r ∧ ∀ j, r < f j := by
  classical
  have h : ∀ s : Finset J, ∃ r : ℝ, 0 < r ∧ ∀ j ∈ s, r < f j := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by norm_num, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨r, hr, hsmall⟩ := ih
      refine ⟨min r (f a / 2), lt_min hr (by linarith [hf a]), ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (min_le_right _ _).trans_lt (by linarith [hf j])
      · exact (min_le_left _ _).trans_lt (hsmall j hj)
  obtain ⟨r, hr, hsmall⟩ := h Finset.univ
  exact ⟨r, hr, fun j => hsmall j (Finset.mem_univ _)⟩

private theorem convex_constraint (p : E) (f : E →L[ℝ] ℝ) (r : ℝ) :
    Convex ℝ {x : E | ‖x - p‖ - f x < r} := by
  intro x hx y hy a b ha hb hab
  change ‖x - p‖ - f x < r at hx
  change ‖y - p‖ - f y < r at hy
  change ‖a • x + b • y - p‖ - f (a • x + b • y) < r
  have heq : a • x + b • y - p = a • (x - p) + b • (y - p) := by
    rw [smul_sub, smul_sub]
    calc
      _ = a • x + b • y - (a • p + b • p) :=
        congrArg (fun q => a • x + b • y - q) (by rw [← add_smul, hab, one_smul])
      _ = _ := by abel
  have hnorm := norm_add_le (a • (x - p)) (b • (y - p))
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb] at hnorm
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, heq]
  have hax := mul_le_mul_of_nonneg_left hx.le ha
  have hby := mul_le_mul_of_nonneg_left hy.le hb
  rcases ha.eq_or_lt with h | h
  · have hb' : 0 < b := by linarith
    have hby' := mul_lt_mul_of_pos_left hy hb'
    nlinarith [congrArg (fun z : ℝ => z * r) hab]
  · have hax' := mul_lt_mul_of_pos_left hx h
    nlinarith [congrArg (fun z : ℝ => z * r) hab]

private theorem realization {n : ℕ} (blocks : Finset (Finset (Fin n)))
    (hc : ∀ t ∈ blocks, t.card = 3)
    (hp : ∀ i j : Fin n, i ≠ j →
      ∃! t : Finset (Fin n), t ∈ blocks ∧ i ∈ t ∧ j ∈ t) :
    ∃ U : Fin n → Set E, (∀ i, IsOpen (U i) ∧ Convex ℝ (U i)) ∧
      ∀ s : Finset (Fin n), (s.card ≤ 1 ∨ s ∈ blocks) ↔
        ∃ x : E, ∀ i, x ∈ U i ↔ i ∈ s := by
  classical
  let Valid (s : Finset (Fin n)) : Prop := s.card ≤ 1 ∨ s ∈ blocks
  have valid_card {s : Finset (Fin n)} (hs : Valid s) : s.card ≤ 3 := by
    rcases hs with h | h
    · omega
    · rw [hc s h]
  let L (t : Finset (Fin n)) (k : Fin n) : E →L[ℝ] ℝ :=
    (∑ j ∈ t, light t j) - (3 : ℝ) • light t k
  have eval_L {s t : Finset (Fin n)} (hs : Valid s) (ht : t ∈ blocks)
      {i k : Fin n} (his : i ∈ s) (hit : i ∈ t) (hkt : k ∈ t) (hki : k ≠ i) :
      L t k (point s) = light t i (point s) := by
    have hz (j : Fin n) (hj : j ∈ t) (hji : j ≠ i) : light t j (point s) = 0 :=
      light_zero (valid_card hs) his (Finset.mem_erase.mpr ⟨hji.symm, hit⟩)
        (by rw [Finset.card_erase_of_mem hj, hc t ht])
    simp only [L, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, hz k hkt hki, smul_zero, sub_zero]
    exact Finset.sum_eq_single i hz (fun h => (h hit).elim)
  have eval_same {t : Finset (Fin n)} (ht : t ∈ blocks) {k : Fin n} (hk : k ∈ t) :
      L t k (point t) = 0 := by
    have hcard : 1 < t.card := by rw [hc t ht]; decide
    obtain ⟨i, hi, hik⟩ := Finset.exists_mem_ne hcard k
    rw [eval_L (Or.inr ht) ht hi hi hk hik.symm]
    exact light_zero (valid_card (Or.inr ht)) hk (Finset.mem_erase.mpr ⟨hik.symm, hk⟩)
      (by rw [Finset.card_erase_of_mem hi, hc t ht])
  have eval_other {s t : Finset (Fin n)} (hs : Valid s) (ht : t ∈ blocks)
      (hst : s ≠ t) {i k : Fin n} (his : i ∈ s) (hit : i ∈ t) (hkt : k ∈ t)
      (hki : k ≠ i) : 0 < L t k (point s) := by
    rw [eval_L hs ht his hit hkt hki]
    apply light_pos (valid_card hs) (by rw [Finset.card_erase_of_mem hit, hc t ht])
    intro a ha has
    obtain ⟨hai, hat⟩ := Finset.mem_erase.mp ha
    rcases hs with hs | hs
    · exact hai (Finset.card_le_one_iff.mp hs has his)
    · exact hst ((hp a i hai).unique ⟨hs, has, his⟩ ⟨ht, hat, hit⟩)
  let I := Finset (Fin n) × Finset (Fin n) × Fin n × Fin n
  let ratio (q : I) : ℝ := ‖point q.1 - point q.2.1‖ / L q.2.1 q.2.2.2 (point q.1)
  obtain ⟨c, hcmax⟩ := Finite.bddAbove_range ratio
  let C : ℝ := max 0 c + 1
  let F (t : Finset (Fin n)) (k : Fin n) : E →L[ℝ] ℝ := C • L t k
  have strict_other {s t : Finset (Fin n)} (hs : Valid s) (ht : t ∈ blocks)
      (hst : s ≠ t) {i k : Fin n} (his : i ∈ s) (hit : i ∈ t) (hkt : k ∈ t)
      (hki : k ≠ i) : ‖point s - point t‖ < F t k (point s) := by
    have hb : ratio (s,t,i,k) ≤ c := hcmax ⟨(s,t,i,k), rfl⟩
    have hb' : ratio (s,t,i,k) < C := hb.trans_lt (by
      dsimp [C]
      linarith [le_max_right (0 : ℝ) c])
    exact (div_lt_iff₀ (eval_other hs ht hst his hit hkt hki)).mp hb'
  let A := {q : I // Valid q.1 ∧ q.2.1 ∈ blocks ∧ q.1 ≠ q.2.1 ∧
    q.2.2.1 ∈ q.1 ∧ q.2.2.1 ∈ q.2.1 ∧ q.2.2.2 ∈ q.2.1 ∧ q.2.2.2 ≠ q.2.2.1}
  let B := {q : Finset (Fin n) × Finset (Fin n) // Valid q.1 ∧ Valid q.2 ∧ q.1 ≠ q.2}
  let margin (q : A) : ℝ :=
    (F q.val.2.1 q.val.2.2.2 (point q.val.1) - ‖point q.val.1 - point q.val.2.1‖) /
      (‖F q.val.2.1 q.val.2.2.2‖ + 1)
  let sep (q : B) : ℝ := ‖point q.val.1 - point q.val.2‖ / 2
  have margin_pos (q : A) : 0 < margin q := by
    rcases q.property with ⟨hs, ht, hst, his, hit, hkt, hki⟩
    exact div_pos (sub_pos.mpr (strict_other hs ht hst his hit hkt hki)) (by positivity)
  have sep_pos (q : B) : 0 < sep q := by
    rcases q.property with ⟨hs, ht, hst⟩
    exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr
      (fun he => hst (point_inj (valid_card hs) (valid_card ht) he)))) (by norm_num)
  obtain ⟨r, hr, hrsmall⟩ :=
    positive_uniform (Sum.elim margin sep) (fun q => Sum.recOn q margin_pos sep_pos)
  have separated {s t : Finset (Fin n)} (hs : Valid s) (ht : Valid t) (hst : s ≠ t) :
      2 * r < ‖point s - point t‖ := by
    have h : r < sep ⟨(s,t), hs, ht, hst⟩ := hrsmall (Sum.inr ⟨(s,t), hs, ht, hst⟩)
    change r < ‖point s - point t‖ / 2 at h
    linarith
  have stable {s t : Finset (Fin n)} (hs : Valid s) (ht : t ∈ blocks)
      (hst : s ≠ t) {i k : Fin n} (his : i ∈ s) (hit : i ∈ t) (hkt : k ∈ t)
      (hki : k ≠ i) {x : E} (hx : ‖x - point s‖ < r) :
      ‖x - point t‖ - F t k x < r := by
    have h : r < margin ⟨(s,t,i,k), hs, ht, hst, his, hit, hkt, hki⟩ :=
      hrsmall (Sum.inl ⟨(s,t,i,k), hs, ht, hst, his, hit, hkt, hki⟩)
    have hmul : ‖x - point s‖ * (‖F t k‖ + 1) <
        F t k (point s) - ‖point s - point t‖ :=
      (lt_div_iff₀ (by positivity)).mp (lt_trans hx h)
    have hnorm : ‖x - point t‖ ≤ ‖x - point s‖ + ‖point s - point t‖ := by
      rw [show x - point t = (x - point s) + (point s - point t) by abel]
      exact norm_add_le _ _
    have hlin := (F t k).le_opNorm (point s - x)
    rw [map_sub, norm_sub_rev (point s) x, Real.norm_eq_abs] at hlin
    have hlower := (le_abs_self (F t k (point s) - F t k x)).trans hlin
    linarith
  obtain ⟨b, hb⟩ := Finite.bddAbove_range (fun s : Finset (Fin n) => ‖point s‖)
  let R := b + r + 1
  let V (t : Finset (Fin n)) (k : Fin n) : Set E := {x | ‖x - point t‖ - F t k x < r}
  let U (i : Fin n) : Set E :=
    Metric.ball 0 R ∩
      ⋂ t : {t : Finset (Fin n) // t ∈ blocks ∧ i ∈ t},
        ⋂ k : {k : Fin n // k ∈ t.val ∧ k ≠ i}, V t.val k.val
  have memU (i : Fin n) (x : E) : x ∈ U i ↔ ‖x‖ < R ∧
      ∀ t ∈ blocks, i ∈ t → ∀ k ∈ t, k ≠ i → x ∈ V t k := by
    simp [U, Metric.mem_ball, dist_eq_norm, and_imp]
  have nearby {s : Finset (Fin n)} (hs : Valid s) {i : Fin n} (hi : i ∈ s) {x : E}
      (hx : ‖x - point s‖ < r) (hl : s ∈ blocks → ∀ k ∈ s, k ≠ i → x ∈ V s k) :
      x ∈ U i := by
    apply (memU i x).mpr
    constructor
    · have hbp : ‖point s‖ ≤ b := hb ⟨s, rfl⟩
      have hnx : ‖x‖ ≤ ‖x - point s‖ + ‖point s‖ := by
        simpa only [sub_add_cancel] using norm_add_le (x - point s) (point s)
      dsimp [R]
      linarith
    · intro t ht hit k hkt hki
      by_cases hst : s = t
      · subst t
        exact hl ht k hkt hki
      · exact stable hs ht hst hi hit hkt hki hx
  have core {x : E} {i j : Fin n} (hij : i ≠ j) (hxi : x ∈ U i) (hxj : x ∈ U j)
      {t : Finset (Fin n)} (ht : t ∈ blocks) (hit : i ∈ t) (hjt : j ∈ t) :
      ‖x - point t‖ < r ∧ ∀ k ∈ t, x ∈ U k := by
    have hall (k : Fin n) (hk : k ∈ t) : x ∈ V t k := by
      by_cases hki : k = i
      · exact ((memU j x).mp hxj).2 t ht hjt k hk (hki ▸ hij)
      · exact ((memU i x).mp hxi).2 t ht hit k hk hki
    have cancel : ∑ k ∈ t, F t k x = 0 := by
      simp only [F, L, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.sum_apply, smul_eq_mul]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum,
        hc t ht, nsmul_eq_mul]
      norm_num
    have hne : t.Nonempty := Finset.card_pos.mp (by rw [hc t ht]; decide)
    have hsum : (∑ k ∈ t, (‖x - point t‖ - F t k x)) < ∑ _k ∈ t, r :=
      Finset.sum_lt_sum_of_nonempty hne (fun k hk => hall k hk)
    rw [Finset.sum_sub_distrib, cancel, sub_zero, Finset.sum_const, Finset.sum_const,
      hc t ht, nsmul_eq_mul, nsmul_eq_mul] at hsum
    have hdist : ‖x - point t‖ < r := by
      norm_num at hsum
      linarith only [hsum]
    exact ⟨hdist, fun k hk => nearby (Or.inr ht) hk hdist (fun _ a ha _ => hall a ha)⟩
  refine ⟨U, fun i => ⟨?_, ?_⟩, fun s => ⟨?_, ?_⟩⟩
  · apply Metric.isOpen_ball.inter
    apply isOpen_iInter_of_finite
    intro t
    apply isOpen_iInter_of_finite
    intro k
    exact isOpen_lt ((continuous_id.sub continuous_const).norm.sub (F t.val k.val).continuous)
      continuous_const
  · apply (convex_ball (0 : E) R).inter
    apply convex_iInter
    intro t
    apply convex_iInter
    intro k
    exact convex_constraint _ _ _
  · intro hs
    by_cases hn : s.Nonempty
    · refine ⟨point s, fun i => ⟨?_, ?_⟩⟩
      · intro hi
        by_contra hni
        obtain ⟨j, hj⟩ := hn
        have hji : j ≠ i := fun h => hni (h ▸ hj)
        have hjx : point s ∈ U j := nearby hs hj (by simpa using hr) (by
          intro ht k hk _
          change ‖point s - point s‖ - F s k (point s) < r
          simp [F, eval_same ht hk, hr])
        obtain ⟨t, ht, _⟩ := hp j i hji
        have hdist := (core hji hjx hi ht.1 ht.2.1 ht.2.2).1
        have hsep := separated hs (Or.inr ht.1) (fun h => hni (h.symm ▸ ht.2.2))
        linarith
      · intro hi
        apply nearby hs hi (by simpa using hr)
        intro ht k hk _
        change ‖point s - point s‖ - F s k (point s) < r
        simp [F, eval_same ht hk, hr]
    · obtain ⟨x, hx⟩ := NormedSpace.exists_lt_norm ℝ E R
      refine ⟨x, fun i => ⟨?_, ?_⟩⟩
      · intro hi
        exact (not_lt_of_ge hx.le ((memU i x).mp hi).1).elim
      · intro hi
        exact (hn ⟨i, hi⟩).elim
  · rintro ⟨x, hx⟩
    by_cases hs : s.card ≤ 1
    · exact Or.inl hs
    · have hh : ¬ ∀ i ∈ s, ∀ j ∈ s, i = j := fun h => hs (Finset.card_le_one.mpr h)
      push_neg at hh
      obtain ⟨i, hi, j, hj, hij⟩ := hh
      obtain ⟨t, ht, _⟩ := hp i j hij
      have hcore := core hij ((hx i).mpr hi) ((hx j).mpr hj) ht.1 ht.2.1 ht.2.2
      have heq : s = t := by
        apply Finset.Subset.antisymm
        · intro k hk
          by_contra hkt
          have hik : i ≠ k := fun h => hkt (h ▸ ht.2.1)
          obtain ⟨u, hu, _⟩ := hp i k hik
          have hother := (core hik ((hx i).mpr hi) ((hx k).mpr hk) hu.1 hu.2.1 hu.2.2).1
          have hsep := separated (Or.inr ht.1) (Or.inr hu.1) (fun he => hkt (he.symm ▸ hu.2.2))
          have htri : ‖point t - point u‖ ≤ ‖x - point t‖ + ‖x - point u‖ := by
            rw [show point t - point u = (point t - x) + (x - point u) by abel]
            simpa only [norm_sub_rev (point t) x] using norm_add_le (point t - x) (x - point u)
          linarith [hcore.1]
        · exact fun k hk => (hx k).mp (hcore.2 k hk)
      exact Or.inr (heq.symm ▸ ht.1)

end SteinerOpen

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2309_14862.main) := by
  intro h
  obtain ⟨n, blocks, hst, hno⟩ := h 50 (by decide)
  exact hno 49 (by decide) (SteinerOpen.realization blocks hst.1 hst.2)
