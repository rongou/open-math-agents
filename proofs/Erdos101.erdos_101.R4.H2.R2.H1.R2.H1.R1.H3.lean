import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H1_R2_H1_R1

-- Step Erdos101.erdos_101.R4.H2.R2.H1.R2.H1.R1.H3: hypothesis H3 of reduction Erdos101.erdos_101.R4.H2.R2.H1.R2.H1.R1
-- Credit: @MatEE404
-- H3 := if a nonzero F of degree <= d vanishes on S a for c|A| of the a in A, then at least
-- (c|A|)^(k^2) tuples t (k = d+2) have dependent monomial rows for every choice of points p_i in S(t_i).
-- Proof: take the tuples with every entry in the good set G (|G|^(k^2) of them). For any choice of
-- points the square matrix of monomials x^a y^b (a, b < k) sends the coefficient vector of F, which
-- is nonzero because every monomial of F has exponents <= d < k, to the values F(p_i) = 0. So the
-- determinant vanishes and the rows are dependent.

namespace OMA.E101D

open MvPolynomial

noncomputable def mono {k : ℕ} (e : Fin k × Fin k) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 e.1.val + Finsupp.single 1 e.2.val

lemma mono_apply0 {k : ℕ} (e : Fin k × Fin k) : mono e 0 = e.1.val := by
  simp [mono]

lemma mono_apply1 {k : ℕ} (e : Fin k × Fin k) : mono e 1 = e.2.val := by
  simp [mono]

lemma mono_inj {k : ℕ} : Function.Injective (mono (k := k)) := by
  intro e e' h
  have h0 := congrArg (fun s => s 0) h
  have h1 := congrArg (fun s => s 1) h
  simp only [mono_apply0, mono_apply1] at h0 h1
  exact Prod.ext (Fin.ext h0) (Fin.ext h1)

lemma supp_mem {d : ℕ} (F : MvPolynomial (Fin 2) ℝ) (hF : F.totalDegree ≤ d) (σ : Fin 2 →₀ ℕ)
    (hσ : σ ∈ F.support) : ∃ e : Fin (d + 2) × Fin (d + 2), mono e = σ := by
  have h := le_totalDegree hσ
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h
  refine ⟨(⟨σ 0, by omega⟩, ⟨σ 1, by omega⟩), ?_⟩
  ext j
  fin_cases j
  · simp [mono]
  · simp [mono]

lemma prod_mono {k : ℕ} (e : Fin k × Fin k) (x : Fin 2 → ℝ) :
    (∏ i ∈ (mono e).support, x i ^ (mono e) i) = x 0 ^ e.1.val * x 1 ^ e.2.val := by
  rw [show (∏ i ∈ (mono e).support, x i ^ (mono e) i) = (mono e).prod (fun i k => x i ^ k) from rfl,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, mono_apply0, mono_apply1]

lemma eval_sum {d : ℕ} (F : MvPolynomial (Fin 2) ℝ) (hF : F.totalDegree ≤ d) (x : Fin 2 → ℝ) :
    eval x F = ∑ e : Fin (d + 2) × Fin (d + 2),
      F.coeff (mono e) * (x 0 ^ e.1.val * x 1 ^ e.2.val) := by
  classical
  rw [MvPolynomial.eval_eq]
  have himg : F.support ⊆ Finset.univ.image (mono (k := d + 2)) := by
    intro σ hσ
    obtain ⟨e, he⟩ := supp_mem F hF σ hσ
    exact Finset.mem_image.2 ⟨e, Finset.mem_univ _, he⟩
  rw [Finset.sum_subset himg (fun σ _ hσ => by
    rw [MvPolynomial.notMem_support_iff.1 hσ, zero_mul])]
  rw [Finset.sum_image (fun a _ b _ h => mono_inj h)]
  apply Finset.sum_congr rfl
  intro e _
  rw [prod_mono]

lemma coeff_ne {d : ℕ} (F : MvPolynomial (Fin 2) ℝ) (hF : F.totalDegree ≤ d) (h0 : F ≠ 0) :
    ∃ e : Fin (d + 2) × Fin (d + 2), F.coeff (mono e) ≠ 0 := by
  obtain ⟨σ, hσ⟩ := MvPolynomial.ne_zero_iff.1 h0
  obtain ⟨e, rfl⟩ := supp_mem F hF σ (MvPolynomial.mem_support_iff.2 hσ)
  exact ⟨e, hσ⟩

end OMA.E101D

open EuclideanGeometry

open MvPolynomial in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R2_H1_R1.H3 := by
  classical
  intro α A S d c hc F hF0 hFd hgood
  dsimp only
  set G := A.filter (fun a => ∀ p ∈ S a, eval (fun j => p j) F = 0) with hG
  let P := Fintype.piFinset (fun _ : Fin (d + 2) × Fin (d + 2) =>
    (Finset.univ.filter (fun a : A => a.1 ∈ G)))
  have hsub : P ⊆ (Finset.univ.filter (fun t : (Fin (d + 2) × Fin (d + 2)) → A =>
      ∀ p : (Fin (d + 2) × Fin (d + 2)) → ℝ², (∀ i, p i ∈ S (t i).val) →
        ¬ LinearIndependent ℝ (fun i (j : Fin (d + 2) × Fin (d + 2)) =>
          (p i 0) ^ j.1.val * (p i 1) ^ j.2.val))) := by
    intro t ht
    rw [Fintype.mem_piFinset] at ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro p hp hli
    let Mx : Matrix (Fin (d + 2) × Fin (d + 2)) (Fin (d + 2) × Fin (d + 2)) ℝ :=
      fun i j => (p i 0) ^ j.1.val * (p i 1) ^ j.2.val
    have hzero : ∀ i, eval (fun j => p i j) F = 0 := by
      intro i
      have h1 := ht i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
      rw [hG, Finset.mem_filter] at h1
      exact h1.2 (p i) (hp i)
    obtain ⟨e0, he0⟩ := OMA.E101D.coeff_ne F hFd hF0
    have hdet : Mx.det = 0 := by
      rw [← Matrix.exists_mulVec_eq_zero_iff]
      refine ⟨fun e => F.coeff (OMA.E101D.mono e), fun h => he0 (congrFun h e0), ?_⟩
      funext i
      change (∑ j, Mx i j * F.coeff (OMA.E101D.mono j)) = 0
      rw [← hzero i, OMA.E101D.eval_sum F hFd]
      apply Finset.sum_congr rfl
      intro e _
      simp only [Mx]
      ring
    have hu := (Matrix.linearIndependent_rows_iff_isUnit (A := Mx)).1 hli
    rw [Matrix.isUnit_iff_isUnit_det, hdet] at hu
    exact not_isUnit_zero hu
  have hGc : (Finset.univ.filter (fun a : A => a.1 ∈ G)).card = G.card := by
    have hm : (Finset.univ.filter (fun a : A => a.1 ∈ G)).map (Function.Embedding.subtype _) = G := by
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coe_subtype]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ha
      · intro hx
        exact ⟨⟨x, Finset.filter_subset _ _ hx⟩, hx, rfl⟩
    have hc := Finset.card_map (f := Function.Embedding.subtype (· ∈ A))
      (s := Finset.univ.filter (fun a : A => a.1 ∈ G))
    rw [hm] at hc
    exact hc.symm
  have hcardP : P.card = G.card ^ ((d + 2) * (d + 2)) := by
    simp only [P, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, hGc]
  have h0 : (0 : ℝ) ≤ c * A.card := by positivity
  calc c ^ ((d + 2) * (d + 2)) * (A.card : ℝ) ^ ((d + 2) * (d + 2))
      = (c * A.card) ^ ((d + 2) * (d + 2)) := by rw [mul_pow]
    _ ≤ (G.card : ℝ) ^ ((d + 2) * (d + 2)) := pow_le_pow_left₀ h0 hgood _
    _ = (P.card : ℝ) := by rw [hcardP]; push_cast; ring
    _ ≤ _ := Nat.cast_le.2 (Finset.card_le_card hsub)
