import OMAStatements.S_mo_196024
import Mathlib

open MvPolynomial Finset OMA.S_mo_196024 ComplexConjugate

noncomputable def E (c : ℂ) (r : ℝ) : MvPolynomial (Fin 2) ℂ :=
  (X 0 - C c) * (X 1 - C (conj c)) - C ((r : ℂ) ^ 2)

def F (k : ℕ) (z : ℂ) : Fin (k + 1) × Fin (k + 1) → ℂ := fun ij => z ^ ij.1.val * conj z ^ ij.2.val

noncomputable def L {k : ℕ} (p : MvPolynomial (Fin 2) ℂ) (hp : ∀ i, p.degreeOf i ≤ k) :
    (Fin (k + 1) × Fin (k + 1) → ℂ) →ₗ[ℂ] ℂ :=
  ∑ m : p.support, p.coeff m.val • LinearMap.proj
    (⟨m.val 0, Nat.lt_succ_of_le ((monomial_le_degreeOf 0 m.2).trans (hp 0))⟩,
     ⟨m.val 1, Nat.lt_succ_of_le ((monomial_le_degreeOf 1 m.2).trans (hp 1))⟩)

theorem hL {k : ℕ} (p : MvPolynomial (Fin 2) ℂ) (hp : ∀ i, p.degreeOf i ≤ k) (z : ℂ) :
    L p hp (F k z) = eval ![z, conj z] p := by
  conv_rhs => rw [p.as_sum]
  rw [eval_sum, ← sum_attach p.support]
  simp [L, F, univ_eq_attach, eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

theorem two {x y : ℂ} : ∃ c : ℂ, ∃ r : ℝ, 0 < r ∧ Complex.normSq (x - c) = r ^ 2 ∧
    Complex.normSq (y - c) = r ^ 2 := by
  by_cases h : x = y
  · exact ⟨x - 1, 1, by simp [h]⟩
  refine ⟨(x + y) / 2, ‖x - (x + y) / 2‖, norm_pos_iff.2 fun e => h (by linear_combination 2 * e),
    Complex.normSq_eq_norm_sq _, ?_⟩
  rw [show y - (x + y) / 2 = -(x - (x + y) / 2) by ring, Complex.normSq_neg, Complex.normSq_eq_norm_sq]

theorem sc (k : ℕ) : ∀ s : Finset ℂ, #s ≤ 2 * k → Covered k s := by
  induction k with
  | zero => intro s hs; rw [card_eq_zero.1 (show #s = 0 by omega)]; exact ⟨0, 0, nofun, by simp⟩
  | succ k ih =>
    intro s hs
    obtain ⟨t, hts, ht⟩ := exists_subset_card_eq (show min 2 #s ≤ #s by omega)
    obtain ⟨c, r, h0, hc⟩ := ih (s \ t) (by rw [card_sdiff_of_subset hts]; omega)
    obtain ⟨x, y, hxy⟩ : ∃ x y, t ⊆ {x, y} := by
      rcases Nat.lt_or_ge #t 2 with h | h
      · obtain ⟨x, hx⟩ := card_le_one_iff_subset_singleton.1 (by omega : #t ≤ 1); exact ⟨x, x, by simpa using hx⟩
      · obtain ⟨x, y, -, rfl⟩ := card_eq_two.1 (by omega : #t = 2); exact ⟨x, y, subset_rfl⟩
    obtain ⟨c', r', h0', hx, hy⟩ := two (x := x) (y := y)
    refine ⟨Fin.cons c' c, Fin.cons r' r, Fin.cases (by simpa) (by simpa), fun z hz => ?_⟩
    by_cases hzt : z ∈ t
    · rcases mem_insert.1 (hxy hzt) with rfl | h
      · exact ⟨0, by simpa⟩
      · rw [mem_singleton.1 h]; exact ⟨0, by simpa⟩
    · obtain ⟨i, hi⟩ := hc z (mem_sdiff.2 ⟨hz, hzt⟩)
      exact ⟨i.succ, by simpa⟩

theorem OMA.solution : type_of% @OMA.S_mo_196024.main := by
  intro k hk
  refine ⟨fun s hs hcov => ?_, fun n h => ?_⟩
  · obtain ⟨b, hb, hcard, hspan, -⟩ :=
      Submodule.exists_finset_span_eq_linearIndepOn ℂ (s.image (F k) : Set (Fin (k + 1) × Fin (k + 1) → ℂ))
    have hF : ∀ z w, F k z = F k w → z = w := fun z w e => by
      simpa [F] using congrFun e (⟨1, by omega⟩, 0)
    obtain ⟨u, htu, hus, hu⟩ := exists_subsuperset_card_eq (filter_subset (fun z => F k z ∈ b) s)
      ((card_le_card_of_injOn (F k) (fun z hz => (mem_filter.1 hz).2) fun z _ w _ => hF z w).trans
        (hcard ▸ (Submodule.finrank_le _).trans (by simp [pow_two]))) hs
    obtain ⟨c, r, h0, hc⟩ := hcov u hus hu
    have hp (j : Fin 2) : (∏ i, E (c i) (r i)).degreeOf j ≤ k := by
      refine (degreeOf_prod_le _ _ _).trans ((sum_le_sum fun i _ => ?_).trans (by simp : ∑ _i : Fin k, 1 ≤ k))
      have hf (l : Fin 2) (a : ℂ) : (X l - C a).degreeOf j ≤ if j = l then 1 else 0 := by
        simpa [degreeOf_X] using degreeOf_sub_le j (X l : MvPolynomial (Fin 2) ℂ) (C a)
      unfold E
      refine (degreeOf_sub_le _ _ _).trans ?_
      rw [degreeOf_C, max_eq_left (Nat.zero_le _)]
      refine (degreeOf_mul_le _ _ _).trans ((Nat.add_le_add (hf 0 _) (hf 1 _)).trans ?_)
      fin_cases j <;> decide
    have hz (z : ℂ) : eval ![z, conj z] (∏ i, E (c i) (r i)) = 0 ↔
        ∃ i, Complex.normSq (z - c i) = r i ^ 2 := by
      simp [E, prod_eq_zero_iff, sub_eq_zero]
      simp_rw [← map_sub, Complex.mul_conj, ← Complex.ofReal_pow, Complex.ofReal_inj]
    have hker : Submodule.span ℂ (b : Set _) ≤ LinearMap.ker (L _ hp) := Submodule.span_le.2 fun v hv => by
      obtain ⟨z, hz', rfl⟩ := mem_image.1 (hb hv)
      exact (hL _ hp z).trans ((hz z).2 (hc z (htu (mem_filter.2 ⟨hz', hv⟩))))
    exact ⟨c, r, h0, fun z hz' => (hz z).1 ((hL _ hp z).symm.trans
      (hker (hspan ▸ Submodule.subset_span (mem_image_of_mem _ hz'))))⟩
  by_contra! hn
  obtain ⟨c, r, -, hc⟩ := h ((range (2 * k + 1)).image (Nat.cast : ℕ → ℂ))
    (by rw [card_image_of_injective _ Nat.cast_injective, card_range]; omega)
    fun t _ ht => sc k t (by omega)
  choose i hi using fun m (hm : m ∈ range (2 * k + 1)) => hc m (mem_image_of_mem _ hm)
  have := card_le_card_of_injOn (s := (range (2 * k + 1)).attach) (t := univ)
    (fun m => (i m.1 m.2, decide ((c (i m.1 m.2)).re ≤ m.1))) (by simp) fun m _ m' _ e => by
    simp only [Prod.mk.injEq, decide_eq_decide] at e
    have h1 := hi m.1 m.2
    have h2 := hi m'.1 m'.2
    have e2 := e.2
    rw [e.1] at h1 e2
    simp [Complex.normSq_apply] at h1 h2
    refine Subtype.ext (Nat.cast_injective (R := ℝ) ?_)
    rcases le_or_gt (c (i m'.1 m'.2)).re m.1 with h | h <;>
      [have := e2.1 h; have := mt e2.2 (not_le.2 h)] <;> nlinarith
  simp at this
  omega
