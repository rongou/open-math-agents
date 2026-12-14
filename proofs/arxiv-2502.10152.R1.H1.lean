/-
Credit: @bigdegenenergy

Proof of H1 for arXiv:2502.10152 (R1):
For any seven-point configuration on S^2 with two antipodal poles and five points
lying on a common latitude circle, the Fekete product objective is at most
12,800,000 = 4^6 * 5^5, with equality if and only if the configuration is
isometric and permutation-equivalent to the regular pentagonal bipyramid.
-/
import OMAReductions.R_arxiv_2502_10152_R1

open scoped BigOperators Matrix

namespace OMA.P_arxiv_2502_10152_R1_H1

open OMA.S_arxiv_2502_10152

lemma objective_nonneg (x : Configuration) : 0 ≤ objective x := by
  unfold objective
  refine Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => ?_
  positivity

lemma objective_comp_isometry (T : Space ≃ₗᵢ[ℝ] Space) (x : Configuration) :
    objective (T ∘ x) = objective x := by
  unfold objective
  simp [Function.comp_apply, dist_eq_norm, ← map_sub, T.norm_map]

lemma objective_sq (x : Configuration) :
    objective x ^ 2 =
      ∏ i : Fin 7, ∏ j : Fin 7, if i = j then (1 : ℝ) else dist (x i) (x j) ^ 2 := by
  have hsplit :
      (∏ i : Fin 7, ∏ j : Fin 7, if i = j then (1 : ℝ) else dist (x i) (x j) ^ 2) =
        (∏ i : Fin 7, ∏ j : Fin 7, if i < j then dist (x i) (x j) ^ 2 else 1) *
          (∏ i : Fin 7, ∏ j : Fin 7, if j < i then dist (x i) (x j) ^ 2 else 1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp [ne_of_lt hij, hij, not_lt_of_gt hij]
    · simp
    · simp [ne_of_gt hij, hij, not_lt_of_gt hij]
  have h1 :
      (∏ i : Fin 7, ∏ j : Fin 7, if i < j then dist (x i) (x j) ^ 2 else 1) = objective x := by
    unfold objective
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_filter]
  have h2 :
      (∏ i : Fin 7, ∏ j : Fin 7, if j < i then dist (x i) (x j) ^ 2 else 1) = objective x := by
    rw [Finset.prod_comm]
    have hcomm :
        (∏ j : Fin 7, ∏ i : Fin 7, if j < i then dist (x i) (x j) ^ 2 else 1) =
          ∏ j : Fin 7, ∏ i : Fin 7, if j < i then dist (x j) (x i) ^ 2 else 1 := by
      refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
      split_ifs <;> simp [dist_comm]
    rw [hcomm, ← h1]
  rw [hsplit, h1, h2, sq]

lemma objective_comp_perm (τ : Equiv.Perm (Fin 7)) (x : Configuration) :
    objective (x ∘ τ) = objective x := by
  apply (sq_eq_sq₀ (objective_nonneg _) (objective_nonneg _)).mp
  rw [objective_sq, objective_sq]
  refine Fintype.prod_equiv τ _ _ fun i => ?_
  refine Fintype.prod_equiv τ _ _ fun j => ?_
  simp [τ.apply_eq_iff_eq]

lemma exists_perm_zero_six {i₀ i₁ : Fin 7} (hne : i₀ ≠ i₁) :
    ∃ τ : Equiv.Perm (Fin 7), τ 0 = i₀ ∧ τ 6 = i₁ := by
  let j₁ : Fin 7 := (Equiv.swap (0 : Fin 7) i₀) i₁
  have hj₁ : j₁ ≠ 0 := by
    intro h
    have h' : (Equiv.swap (0 : Fin 7) i₀) i₁ = (Equiv.swap (0 : Fin 7) i₀) i₀ := by
      dsimp [j₁] at h
      rw [h, Equiv.swap_apply_right]
    exact hne.symm ((Equiv.swap (0 : Fin 7) i₀).injective h')
  refine ⟨(Equiv.swap (6 : Fin 7) j₁).trans (Equiv.swap (0 : Fin 7) i₀), ?_, ?_⟩
  · simp only [Equiv.trans_apply]
    have h06 : (0 : Fin 7) ≠ 6 := by decide
    rw [Equiv.swap_apply_of_ne_of_ne h06 hj₁.symm, Equiv.swap_apply_left]
  · simp only [Equiv.trans_apply, Equiv.swap_apply_left, j₁]
    simp

lemma exists_isometry_send_to_pole (u : Space) (hu : ‖u‖ = 1) :
    ∃ U : Space ≃ₗᵢ[ℝ] Space, U u = WithLp.toLp 2 (![0, 0, 1] : Fin 3 → ℝ) := by
  have hcard : Module.finrank ℝ Space = Fintype.card (Fin 3) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  have horth : Orthonormal ℝ (({2} : Set (Fin 3)).domRestrict (fun _ : Fin 3 => u)) := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · simpa using hu
    · exfalso
      apply hij
      have hi : i.1 = 2 := i.2
      have hj : j.1 = 2 := j.2
      exact Subtype.ext (hi.trans hj.symm)
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard horth
  refine ⟨b.repr, ?_⟩
  have hb2 : b 2 = u := hb 2 (Set.mem_singleton 2)
  rw [← hb2, b.repr_self]
  ext k
  fin_cases k <;> simp [EuclideanSpace.single]

lemma inner_pole_eq (v : Space) :
    inner ℝ v (WithLp.toLp 2 (![0, 0, 1] : Fin 3 → ℝ)) = v 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp

lemma vandermonde_det_norm_sq_le (u : Fin 5 → ℂ) (hu : ∀ j : Fin 5, ‖u j‖ = 1) :
    (∏ j : Fin 5, ∏ k ∈ Finset.univ.filter (fun k : Fin 5 => j < k), ‖u j - u k‖ ^ 2) ≤ 3125 ∧
      ((∏ j : Fin 5, ∏ k ∈ Finset.univ.filter (fun k : Fin 5 => j < k), ‖u j - u k‖ ^ 2) = 3125 →
        ∀ m : Fin 5, m ≠ 0 → ∑ j : Fin 5, u j ^ m.1 = 0) := by
  let V : Matrix (Fin 5) (Fin 5) ℂ := Matrix.vandermonde u
  let G : Matrix (Fin 5) (Fin 5) ℂ := Vᴴ * V
  have hG : G.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self V
  let lam : Fin 5 → ℝ := hG.eigenvalues
  have hlam_nn : ∀ i : Fin 5, 0 ≤ lam i :=
    fun i => Matrix.eigenvalues_conjTranspose_mul_self_nonneg V i
  have hdetV :
      ‖V.det‖ ^ 2 =
        ∏ j : Fin 5, ∏ k ∈ Finset.univ.filter (fun k : Fin 5 => j < k), ‖u j - u k‖ ^ 2 := by
    rw [Matrix.det_vandermonde, norm_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [norm_prod, ← Finset.prod_pow]
    have hIoi : Finset.Ioi j = Finset.univ.filter (fun k : Fin 5 => j < k) := by
      ext k
      simp
    rw [hIoi]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [norm_sub_rev]
  have hdetG : (‖V.det‖ ^ 2 : ℂ) = G.det := by
    dsimp [G]
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, Complex.conj_mul']
  have hdet_prod : ‖V.det‖ ^ 2 = ∏ i : Fin 5, lam i := by
    apply Complex.ofReal_injective
    push_cast
    rw [hdetG, hG.det_eq_prod_eigenvalues]
    simp [lam]
  have htraceG : G.trace = 25 := by
    rw [Matrix.trace]
    have hdiag : ∀ k : Fin 5, G k k = 5 := by
      intro k
      dsimp [G]
      rw [Matrix.mul_apply]
      have hterm : ∀ j : Fin 5, (Vᴴ) k j * V j k = 1 := by
        intro j
        dsimp [V]
        rw [Complex.conj_mul', norm_pow, hu j]
        norm_num
      simp_rw [hterm]
      simp
    simp [hdiag]
    norm_num
  have htrace_sum : ∑ i : Fin 5, lam i = 25 := by
    apply Complex.ofReal_injective
    have htr : G.trace = ((25 : ℝ) : ℂ) := by
      rw [htraceG]
      norm_num
    rw [← htr, hG.trace_eq_sum_eigenvalues]
    simp [lam]
  have hamgm :
      ∏ i : Fin 5, lam i ^ (1 / 5 : ℝ) ≤ ∑ i : Fin 5, (1 / 5 : ℝ) * lam i :=
    Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => (1 / 5 : ℝ)) lam
      (fun _ _ => by norm_num) (by simp) (fun i _ => hlam_nn i)
  have hsum_val : (∑ i : Fin 5, (1 / 5 : ℝ) * lam i) = 5 := by
    rw [← Finset.mul_sum, htrace_sum]
    norm_num
  have hprod_rpow : (∏ i : Fin 5, lam i ^ (1 / 5 : ℝ)) ^ (5 : ℕ) = ∏ i : Fin 5, lam i := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hlam_nn i)]
    norm_num
  have hgm_nn : 0 ≤ ∏ i : Fin 5, lam i ^ (1 / 5 : ℝ) :=
    Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hlam_nn i) _
  have hle : ∏ i : Fin 5, lam i ≤ 3125 := by
    rw [hsum_val] at hamgm
    calc ∏ i : Fin 5, lam i
        = (∏ i : Fin 5, lam i ^ (1 / 5 : ℝ)) ^ (5 : ℕ) := hprod_rpow.symm
      _ ≤ 5 ^ (5 : ℕ) := pow_le_pow_left₀ hgm_nn hamgm 5
      _ = 3125 := by norm_num
  refine ⟨?_, ?_⟩
  · rw [← hdetV, hdet_prod]
    exact hle
  · intro heq m hm
    have hprod_eq : ∏ i : Fin 5, lam i = 5 ^ (5 : ℕ) := by
      rw [← hdet_prod, hdetV, heq]
      norm_num
    have hgm_eq : ∏ i : Fin 5, lam i ^ (1 / 5 : ℝ) = ∑ i : Fin 5, (1 / 5 : ℝ) * lam i := by
      rw [hsum_val]
      refine le_antisymm (hamgm.trans_eq hsum_val) ?_
      by_contra hlt
      rw [not_le] at hlt
      have hpow_lt : (∏ i : Fin 5, lam i ^ (1 / 5 : ℝ)) ^ (5 : ℕ) < 5 ^ (5 : ℕ) :=
        pow_lt_pow_left₀ hlt hgm_nn (by norm_num)
      rw [hprod_rpow, hprod_eq] at hpow_lt
      exact lt_irrefl _ hpow_lt
    have hlam_eq : ∀ i : Fin 5, lam i = 5 := by
      have hiff := Real.geom_mean_eq_arith_mean_weighted_iff_of_pos'
        Finset.univ (fun _ => (1 / 5 : ℝ)) lam
        (fun _ _ => by norm_num) (by simp) (fun i _ => hlam_nn i)
      intro i
      rw [← hsum_val]
      exact (hiff.mp hgm_eq) i (Finset.mem_univ i)
    have hG_eq : G = (5 : ℂ) • (1 : Matrix (Fin 5) (Fin 5) ℂ) := by
      have hspec := hG.spectral_theorem
      have hdiag : Matrix.diagonal (RCLike.ofReal ∘ lam) =
          (5 : ℂ) • (1 : Matrix (Fin 5) (Fin 5) ℂ) := by
        ext i j
        simp [Matrix.diagonal_apply, Matrix.one_apply, hlam_eq]
      rw [hspec, hdiag, map_smul, map_one]
    have hG0m : G 0 m = 0 := by
      rw [hG_eq, Matrix.smul_apply, Matrix.one_apply, if_neg hm.symm, smul_zero]
    rw [← hG0m]
    dsimp [G]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [V]
    simp

lemma poly_eq_of_power_sums_zero (u : Fin 5 → ℂ)
    (h1 : ∑ j : Fin 5, u j ^ 1 = 0)
    (h2 : ∑ j : Fin 5, u j ^ 2 = 0)
    (h3 : ∑ j : Fin 5, u j ^ 3 = 0)
    (h4 : ∑ j : Fin 5, u j ^ 4 = 0) :
    (∏ j : Fin 5, (Polynomial.X - Polynomial.C (u j))) =
      Polynomial.X ^ 5 - Polynomial.C (∏ j : Fin 5, u j) := by
  let e1 : ℂ := u 0 + u 1 + u 2 + u 3 + u 4
  let e2 : ℂ := u 0 * u 1 + u 0 * u 2 + u 0 * u 3 + u 0 * u 4 + u 1 * u 2 + u 1 * u 3 +
    u 1 * u 4 + u 2 * u 3 + u 2 * u 4 + u 3 * u 4
  let e3 : ℂ := u 0 * u 1 * u 2 + u 0 * u 1 * u 3 + u 0 * u 1 * u 4 + u 0 * u 2 * u 3 +
    u 0 * u 2 * u 4 + u 0 * u 3 * u 4 + u 1 * u 2 * u 3 + u 1 * u 2 * u 4 +
    u 1 * u 3 * u 4 + u 2 * u 3 * u 4
  let e4 : ℂ := u 0 * u 1 * u 2 * u 3 + u 0 * u 1 * u 2 * u 4 + u 0 * u 1 * u 3 * u 4 +
    u 0 * u 2 * u 3 * u 4 + u 1 * u 2 * u 3 * u 4
  let e5 : ℂ := u 0 * u 1 * u 2 * u 3 * u 4
  have p1 : u 0 + u 1 + u 2 + u 3 + u 4 = 0 := by
    simpa [Fin.sum_univ_five] using h1
  have p2 : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 + u 4 ^ 2 = 0 := by
    simpa [Fin.sum_univ_five] using h2
  have p3 : u 0 ^ 3 + u 1 ^ 3 + u 2 ^ 3 + u 3 ^ 3 + u 4 ^ 3 = 0 := by
    simpa [Fin.sum_univ_five] using h3
  have p4 : u 0 ^ 4 + u 1 ^ 4 + u 2 ^ 4 + u 3 ^ 4 + u 4 ^ 4 = 0 := by
    simpa [Fin.sum_univ_five] using h4
  have he1 : e1 = 0 := p1
  have he2 : e2 = 0 := by
    have hn : 2 * e2 = e1 ^ 2 - (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 + u 4 ^ 2) := by
      dsimp [e1, e2]; ring
    rw [he1, p2] at hn
    linear_combination hn / 2
  have he3 : e3 = 0 := by
    have hn : 3 * e3 = e2 * e1 - e1 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 + u 4 ^ 2) +
        (u 0 ^ 3 + u 1 ^ 3 + u 2 ^ 3 + u 3 ^ 3 + u 4 ^ 3) := by
      dsimp [e1, e2, e3]; ring
    rw [he1, he2, p2, p3] at hn
    linear_combination hn / 3
  have he4 : e4 = 0 := by
    have hn : 4 * e4 = e3 * e1 - e2 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 + u 4 ^ 2) +
        e1 * (u 0 ^ 3 + u 1 ^ 3 + u 2 ^ 3 + u 3 ^ 3 + u 4 ^ 3) -
        (u 0 ^ 4 + u 1 ^ 4 + u 2 ^ 4 + u 3 ^ 4 + u 4 ^ 4) := by
      dsimp [e1, e2, e3, e4]; ring
    rw [he1, he2, he3, p2, p3, p4] at hn
    linear_combination hn / 4
  have hpoly :
      (Polynomial.X - Polynomial.C (u 0)) * (Polynomial.X - Polynomial.C (u 1)) *
        (Polynomial.X - Polynomial.C (u 2)) * (Polynomial.X - Polynomial.C (u 3)) *
        (Polynomial.X - Polynomial.C (u 4)) =
        Polynomial.X ^ 5 - Polynomial.C e1 * Polynomial.X ^ 4 +
          Polynomial.C e2 * Polynomial.X ^ 3 - Polynomial.C e3 * Polynomial.X ^ 2 +
          Polynomial.C e4 * Polynomial.X - Polynomial.C e5 := by
    dsimp [e1, e2, e3, e4, e5]
    simp only [map_add, map_mul]
    ring
  rw [Fin.prod_univ_five, Fin.prod_univ_five, hpoly, he1, he2, he3, he4]
  simp [e5]

lemma unit_pentagon_of_power_sums_zero (u : Fin 5 → ℂ) (hu : ∀ j : Fin 5, ‖u j‖ = 1)
    (hu_inj : Function.Injective u)
    (h1 : ∑ j : Fin 5, u j ^ 1 = 0)
    (h2 : ∑ j : Fin 5, u j ^ 2 = 0)
    (h3 : ∑ j : Fin 5, u j ^ 3 = 0)
    (h4 : ∑ j : Fin 5, u j ^ 4 = 0) :
    ∃ (α : ℂ) (π : Equiv.Perm (Fin 5)), ‖α‖ = 1 ∧
      ∀ j : Fin 5, u j = α * Complex.exp ((2 * Real.pi * ((π j : ℕ) : ℝ) / 5) * Complex.I) := by
  let e5 : ℂ := ∏ j : Fin 5, u j
  have he5_norm : ‖e5‖ = 1 := by
    dsimp [e5]
    rw [norm_prod]
    simp [hu]
  let α : ℂ := Complex.exp ((Complex.arg e5 / 5 : ℝ) * Complex.I)
  have hα_norm : ‖α‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hα_pow : α ^ 5 = e5 := by
    dsimp [α]
    rw [← Complex.exp_nat_mul]
    have harg : (5 : ℕ) * (((Complex.arg e5 / 5 : ℝ) : ℂ) * Complex.I) =
        (Complex.arg e5 : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg]
    have hnm := Complex.norm_mul_exp_arg_mul_I e5
    rw [he5_norm] at hnm
    simpa using hnm
  let rootFun : Fin 5 → ℂ :=
    fun m => α * Complex.exp ((2 * Real.pi * ((m : ℕ) : ℝ) / 5) * Complex.I)
  have hroot_inj : Function.Injective rootFun := by
    have haux : ∀ m₁ m₂ : Fin 5, m₁ ≤ m₂ →
        Complex.exp ((2 * ↑Real.pi * ((m₁ : ℕ) : ℂ) / 5) * Complex.I) =
          Complex.exp ((2 * ↑Real.pi * ((m₂ : ℕ) : ℂ) / 5) * Complex.I) →
        m₁ = m₂ := by
      intro m₁ m₂ hle hexp
      have hdiv :
          Complex.exp ((2 * ↑Real.pi * (((m₂ : ℕ) - (m₁ : ℕ) : ℕ) : ℂ) / 5) * Complex.I) = 1 := by
        have heq :
            (2 * ↑Real.pi * (((m₂ : ℕ) - (m₁ : ℕ) : ℕ) : ℂ) / 5) * Complex.I =
              (2 * ↑Real.pi * ((m₂ : ℕ) : ℂ) / 5) * Complex.I -
                (2 * ↑Real.pi * ((m₁ : ℕ) : ℂ) / 5) * Complex.I := by
          rw [Nat.cast_sub hle]
          ring
        rw [heq, Complex.exp_sub, hexp, div_self (Complex.exp_ne_zero _)]
      have hdiv' :
          Complex.exp (2 * Real.pi * Complex.I * (((m₂ : ℕ) - (m₁ : ℕ) : ℕ) : ℂ) / (5 : ℕ)) = 1 := by
        convert hdiv using 2
        ring
      have hdvd : 5 ∣ ((m₂ : ℕ) - (m₁ : ℕ)) :=
        (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (by norm_num)).mp hdiv'
      have hlt : (m₂ : ℕ) - (m₁ : ℕ) < 5 := by omega
      have hsub0 : (m₂ : ℕ) - (m₁ : ℕ) = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      ext
      omega
    intro m₁ m₂ hm
    dsimp [rootFun] at hm
    have hα_ne : α ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hα_norm
      norm_num at hα_norm
    have hexp : Complex.exp ((2 * ↑Real.pi * ((m₁ : ℕ) : ℂ) / 5) * Complex.I) =
        Complex.exp ((2 * ↑Real.pi * ((m₂ : ℕ) : ℂ) / 5) * Complex.I) := by
      simpa using mul_left_cancel₀ hα_ne hm
    rcases le_or_gt m₁ m₂ with hle | hlt
    · exact haux m₁ m₂ hle hexp
    · exact (haux m₂ m₁ (le_of_lt hlt) hexp.symm).symm
  let S : Finset ℂ := Finset.univ.image rootFun
  have hS_card : S.card = 5 := by
    rw [Finset.card_image_of_injective _ hroot_inj, Finset.card_fin]
  let Q : Polynomial ℂ := Polynomial.X ^ 5 - Polynomial.C e5
  have hQ_ne : Q ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (by norm_num) e5
  have hQ_deg : Q.natDegree = 5 := Polynomial.natDegree_X_pow_sub_C
  have hS_sub : S ⊆ Q.roots.toFinset := by
    intro z hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne]
    rcases Finset.mem_image.mp hz with ⟨m, _, rfl⟩
    simp only [Q, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, rootFun]
    rw [mul_pow, hα_pow, ← Complex.exp_nat_mul]
    have h2pi :
        (5 : ℕ) * (2 * ↑Real.pi * ((m : ℕ) : ℂ) / 5 * Complex.I) =
          ↑(m : ℕ) * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    change e5 * Complex.exp ((5 : ℕ) * (2 * ↑Real.pi * ((m : ℕ) : ℂ) / 5 * Complex.I)) - e5 = 0
    rw [h2pi, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one, sub_self]
  have hroots_card : Q.roots.toFinset.card ≤ 5 := by
    calc Q.roots.toFinset.card
        ≤ Q.roots.card := Multiset.toFinset_card_le _
      _ ≤ Q.natDegree := Polynomial.card_roots' Q
      _ = 5 := hQ_deg
  have hS_eq : S = Q.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hS_sub (by rw [hS_card]; exact hroots_card)
  have hu_mem : ∀ j : Fin 5, ∃ m : Fin 5, u j = rootFun m := by
    intro j
    have hpoly_eq : (∏ k : Fin 5, (Polynomial.X - Polynomial.C (u k))) = Q :=
      poly_eq_of_power_sums_zero u h1 h2 h3 h4
    have his_root : Q.IsRoot (u j) := by
      rw [← hpoly_eq, Polynomial.IsRoot, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    have hmem : u j ∈ S := by
      rw [hS_eq, Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne]
      exact his_root
    rcases Finset.mem_image.mp hmem with ⟨m, _, hm⟩
    exact ⟨m, hm.symm⟩
  choose f hf using hu_mem
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ hfj
    apply hu_inj
    rw [hf j₁, hf j₂, hfj]
  exact ⟨α, Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), hα_norm, hf⟩

def xyRotation (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) : Space ≃ₗᵢ[ℝ] Space where
  toFun v := WithLp.toLp 2 (![a * v 0 - b * v 1, b * v 0 + a * v 1, v 2] : Fin 3 → ℝ)
  invFun v := WithLp.toLp 2 (![a * v 0 + b * v 1, -b * v 0 + a * v 1, v 2] : Fin 3 → ℝ)
  left_inv v := by
    ext k
    fin_cases k
    · simp; linear_combination (v 0) * hab
    · simp; linear_combination (v 1) * hab
    · simp
  right_inv v := by
    ext k
    fin_cases k
    · simp; linear_combination (v 0) * hab
    · simp; linear_combination (v 1) * hab
    · simp
  map_add' u v := by
    ext k
    fin_cases k <;> simp <;> ring
  map_smul' r v := by
    ext k
    fin_cases k <;> simp <;> ring
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three, Fin.sum_univ_three]
    change ((a * v 0 - b * v 1) ^ 2 + (b * v 0 + a * v 1) ^ 2 + v 2 ^ 2) =
      v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2
    linear_combination (v 0 ^ 2 + v 1 ^ 2) * hab

def liftPerm5 (π : Equiv.Perm (Fin 5)) : Equiv.Perm (Fin 7) where
  toFun i :=
    if h0 : i = 0 then 0
    else if h6 : i = 6 then 6
    else ⟨(π ⟨i.1 - 1, by omega⟩).1 + 1, by omega⟩
  invFun i :=
    if h0 : i = 0 then 0
    else if h6 : i = 6 then 6
    else ⟨(π.symm ⟨i.1 - 1, by omega⟩).1 + 1, by omega⟩
  left_inv i := by
    by_cases h0 : i = 0
    · simp [h0]
    · by_cases h6 : i = 6
      · simp [h6]
      · simp only [h0, h6, ↓reduceDIte]
        have hne0 : (⟨(π ⟨i.1 - 1, by omega⟩).1 + 1, by omega⟩ : Fin 7) ≠ 0 := by
          intro h
          have : (π ⟨i.1 - 1, by omega⟩).1 + 1 = 0 := congrArg Fin.val h
          omega
        have hne6 : (⟨(π ⟨i.1 - 1, by omega⟩).1 + 1, by omega⟩ : Fin 7) ≠ 6 := by
          intro h
          have hval : (π ⟨i.1 - 1, by omega⟩).1 + 1 = 6 := congrArg Fin.val h
          have hlt := (π ⟨i.1 - 1, by omega⟩).isLt
          omega
        simp only [hne0, hne6, ↓reduceDIte]
        have hi0 : i.1 ≠ 0 := fun h => h0 (Fin.ext h)
        ext
        simp only [Nat.add_sub_cancel]
        have hfin : (⟨(π ⟨i.1 - 1, by omega⟩).1, (π ⟨i.1 - 1, by omega⟩).isLt⟩ : Fin 5) =
            π ⟨i.1 - 1, by omega⟩ := by ext; rfl
        rw [hfin, π.symm_apply_apply]
        dsimp
        omega
  right_inv i := by
    by_cases h0 : i = 0
    · simp [h0]
    · by_cases h6 : i = 6
      · simp [h6]
      · simp only [h0, h6, ↓reduceDIte]
        have hne0 : (⟨(π.symm ⟨i.1 - 1, by omega⟩).1 + 1, by omega⟩ : Fin 7) ≠ 0 := by
          intro h
          have : (π.symm ⟨i.1 - 1, by omega⟩).1 + 1 = 0 := congrArg Fin.val h
          omega
        have hne6 : (⟨(π.symm ⟨i.1 - 1, by omega⟩).1 + 1, by omega⟩ : Fin 7) ≠ 6 := by
          intro h
          have hval : (π.symm ⟨i.1 - 1, by omega⟩).1 + 1 = 6 := congrArg Fin.val h
          have hlt := (π.symm ⟨i.1 - 1, by omega⟩).isLt
          omega
        simp only [hne0, hne6, ↓reduceDIte]
        have hi0 : i.1 ≠ 0 := fun h => h0 (Fin.ext h)
        ext
        simp only [Nat.add_sub_cancel]
        have hfin : (⟨(π.symm ⟨i.1 - 1, by omega⟩).1, (π.symm ⟨i.1 - 1, by omega⟩).isLt⟩ : Fin 5) =
            π.symm ⟨i.1 - 1, by omega⟩ := by ext; rfl
        rw [hfin, π.apply_symm_apply]
        dsimp
        omega

lemma dist_sq_space (u v : Space) :
    dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
  simp [Real.dist_eq, sq_abs]

end OMA.P_arxiv_2502_10152_R1_H1

theorem OMA.solution : OMA.R_arxiv_2502_10152_R1.H1 := by
  intro y hy ⟨i₀, i₁, c, hi₀₁, h_anti, h_lat⟩
  obtain ⟨τ, hτ0, hτ6⟩ := OMA.P_arxiv_2502_10152_R1_H1.exists_perm_zero_six hi₀₁
  obtain ⟨U, hU⟩ := OMA.P_arxiv_2502_10152_R1_H1.exists_isometry_send_to_pole (y i₀) (hy.2 i₀)
  let z : OMA.S_arxiv_2502_10152.Configuration := fun i => U (y (τ i))
  have hz_inj : Function.Injective z :=
    U.injective.comp (hy.1.comp τ.injective)
  have hz_norm : ∀ i : Fin 7, ‖z i‖ = 1 := fun i => by
    dsimp [z]
    rw [U.norm_map]
    exact hy.2 (τ i)
  have hz0 : z 0 = WithLp.toLp 2 (![0, 0, 1] : Fin 3 → ℝ) := by
    dsimp [z]
    rw [hτ0, hU]
  have hz6 : z 6 = WithLp.toLp 2 (![0, 0, -1] : Fin 3 → ℝ) := by
    dsimp [z]
    rw [hτ6, h_anti, map_neg, hU]
    ext k
    fin_cases k <;> simp
  have hz_lat : ∀ k : Fin 5, z ⟨k.1 + 1, by omega⟩ 2 = c := by
    intro k
    have hk := k.isLt
    let j : Fin 7 := ⟨k.1 + 1, by omega⟩
    have hj0 : j ≠ 0 := by
      intro h
      have hval := congrArg Fin.val h
      change k.1 + 1 = 0 at hval
      omega
    have hj6 : j ≠ 6 := by
      intro h
      have hval := congrArg Fin.val h
      dsimp [j] at hval
      change k.1 + 1 = 6 at hval
      omega
    have hτj0 : τ j ≠ i₀ := fun h => hj0 (τ.injective (h.trans hτ0.symm))
    have hτj1 : τ j ≠ i₁ := fun h => hj6 (τ.injective (h.trans hτ6.symm))
    rw [← OMA.P_arxiv_2502_10152_R1_H1.inner_pole_eq, ← hz0]
    change inner ℝ (U (y (τ j))) (U (y (τ 0))) = c
    rw [U.inner_map_map, hτ0]
    exact h_lat (τ j) hτj0 hτj1
  let w : Fin 5 → OMA.S_arxiv_2502_10152.Space := fun k => z ⟨k.1 + 1, by omega⟩
  have hw_sq : ∀ k : Fin 5, (w k 0) ^ 2 + (w k 1) ^ 2 = 1 - c ^ 2 := by
    intro k
    have hn : ‖w k‖ ^ 2 = 1 := by rw [hz_norm]; norm_num
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, hz_lat k] at hn
    linarith
  have h1mc_pos : 0 < 1 - c ^ 2 := by
    have hnn : 0 ≤ 1 - c ^ 2 := by
      rw [← hw_sq 0]
      positivity
    refine lt_of_le_of_ne hnn fun heq => ?_
    have h00 : w 0 0 = 0 ∧ w 0 1 = 0 := by
      have hsum : (w 0 0) ^ 2 + (w 0 1) ^ 2 = 0 := by rw [hw_sq 0, ← heq]
      exact ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (w 0 1)]),
        sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (w 0 0)])⟩
    have hc_sq : c ^ 2 = 1 := by linarith
    rcases sq_eq_one_iff.mp hc_sq with hc1 | hcm1
    · have hweq : w 0 = z 0 := by
        rw [hz0]
        ext k
        fin_cases k
        · simp [h00.1]
        · simp [h00.2]
        · change w 0 2 = 1
          rw [hz_lat 0, hc1]
      have hidx : (1 : Fin 7) = 0 := hz_inj hweq
      exact absurd hidx (by decide)
    · have hweq : w 0 = z 6 := by
        rw [hz6]
        ext k
        fin_cases k
        · simp [h00.1]
        · simp [h00.2]
        · change w 0 2 = -1
          rw [hz_lat 0, hcm1]
      have hidx : (1 : Fin 7) = 6 := hz_inj hweq
      exact absurd hidx (by decide)
  have h1mc_le : 1 - c ^ 2 ≤ 1 := by linarith [sq_nonneg c]
  let r : ℝ := Real.sqrt (1 - c ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr h1mc_pos
  have hr_sq : r ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (le_of_lt h1mc_pos)
  let u : Fin 5 → ℂ := fun k => ⟨w k 0 / r, w k 1 / r⟩
  have hu_norm : ∀ k : Fin 5, ‖u k‖ = 1 := by
    intro k
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [u, one_pow]
    field_simp [ne_of_gt hr_pos]
    rw [hr_sq, hw_sq k]
  have hu_inj : Function.Injective u := by
    intro j k hjk
    have h0 : w j 0 = w k 0 := by
      have hre := congrArg Complex.re hjk
      dsimp [u] at hre
      exact (div_left_inj' (ne_of_gt hr_pos)).mp hre
    have h1 : w j 1 = w k 1 := by
      have him := congrArg Complex.im hjk
      dsimp [u] at him
      exact (div_left_inj' (ne_of_gt hr_pos)).mp him
    have hweq : w j = w k := by
      ext m
      fin_cases m
      · exact h0
      · exact h1
      · simp [w, hz_lat]
    have hjeq := hz_inj hweq
    ext
    have hval := congrArg Fin.val hjeq
    change j.1 + 1 = k.1 + 1 at hval
    omega
  have hw_dist : ∀ j k : Fin 5, dist (w j) (w k) ^ 2 = (1 - c ^ 2) * ‖u j - u k‖ ^ 2 := by
    intro j k
    rw [OMA.P_arxiv_2502_10152_R1_H1.dist_sq_space, hz_lat j, hz_lat k]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [u, Complex.sub_re, Complex.sub_im]
    field_simp [ne_of_gt hr_pos]
    rw [hr_sq]
    ring
  have h_pole_dist : dist (z 0) (z 6) ^ 2 = 4 := by
    rw [hz0, hz6, OMA.P_arxiv_2502_10152_R1_H1.dist_sq_space]
    simp
    norm_num
  have h_north_dist : ∀ k : Fin 5, dist (z 0) (w k) ^ 2 = 2 - 2 * c := by
    intro k
    rw [hz0, OMA.P_arxiv_2502_10152_R1_H1.dist_sq_space, hz_lat k]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    change (0 - w k 0) ^ 2 + (0 - w k 1) ^ 2 + (1 - c) ^ 2 = 2 - 2 * c
    linear_combination hw_sq k
  have h_south_dist : ∀ k : Fin 5, dist (w k) (z 6) ^ 2 = 2 + 2 * c := by
    intro k
    rw [hz6, OMA.P_arxiv_2502_10152_R1_H1.dist_sq_space, hz_lat k]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    change (w k 0 - 0) ^ 2 + (w k 1 - 0) ^ 2 + (c - (-1)) ^ 2 = 2 + 2 * c
    linear_combination hw_sq k
  let P5 : ℝ := ∏ j : Fin 5, ∏ k ∈ Finset.univ.filter (fun k : Fin 5 => j < k), ‖u j - u k‖ ^ 2
  have hobj_z :
      OMA.S_arxiv_2502_10152.objective z = 4096 * (1 - c ^ 2) ^ 15 * P5 := by
    unfold OMA.S_arxiv_2502_10152.objective
    have h0 : (Finset.univ.filter fun j : Fin 7 => (0 : Fin 7) < j) = {1, 2, 3, 4, 5, 6} := by
      decide
    have h1 : (Finset.univ.filter fun j : Fin 7 => (1 : Fin 7) < j) = {2, 3, 4, 5, 6} := by
      decide
    have h2 : (Finset.univ.filter fun j : Fin 7 => (2 : Fin 7) < j) = {3, 4, 5, 6} := by
      decide
    have h3 : (Finset.univ.filter fun j : Fin 7 => (3 : Fin 7) < j) = {4, 5, 6} := by
      decide
    have h4 : (Finset.univ.filter fun j : Fin 7 => (4 : Fin 7) < j) = {5, 6} := by
      decide
    have h5 : (Finset.univ.filter fun j : Fin 7 => (5 : Fin 7) < j) = {6} := by
      decide
    have h6 : (Finset.univ.filter fun j : Fin 7 => (6 : Fin 7) < j) = ∅ := by
      decide
    rw [Fin.prod_univ_seven, h0, h1, h2, h3, h4, h5, h6]
    simp only [Finset.prod_insert (by decide : (1 : Fin 7) ∉ ({2, 3, 4, 5, 6} : Finset (Fin 7))),
      Finset.prod_insert (by decide : (2 : Fin 7) ∉ ({3, 4, 5, 6} : Finset (Fin 7))),
      Finset.prod_insert (by decide : (3 : Fin 7) ∉ ({4, 5, 6} : Finset (Fin 7))),
      Finset.prod_insert (by decide : (4 : Fin 7) ∉ ({5, 6} : Finset (Fin 7))),
      Finset.prod_insert (by decide : (5 : Fin 7) ∉ ({6} : Finset (Fin 7))),
      Finset.prod_singleton, Finset.prod_empty]
    have hz1 : z 1 = w 0 := rfl
    have hz2 : z 2 = w 1 := rfl
    have hz3 : z 3 = w 2 := rfl
    have hz4 : z 4 = w 3 := rfl
    have hz5 : z 5 = w 4 := rfl
    rw [hz1, hz2, hz3, hz4, hz5, h_pole_dist]
    simp only [h_north_dist, h_south_dist, hw_dist]
    have hP5 : P5 =
        ‖u 0 - u 1‖ ^ 2 * ‖u 0 - u 2‖ ^ 2 * ‖u 0 - u 3‖ ^ 2 * ‖u 0 - u 4‖ ^ 2 *
        ‖u 1 - u 2‖ ^ 2 * ‖u 1 - u 3‖ ^ 2 * ‖u 1 - u 4‖ ^ 2 *
        ‖u 2 - u 3‖ ^ 2 * ‖u 2 - u 4‖ ^ 2 * ‖u 3 - u 4‖ ^ 2 := by
      dsimp [P5]
      have f0 : (Finset.univ.filter fun k : Fin 5 => (0 : Fin 5) < k) = {1, 2, 3, 4} := by decide
      have f1 : (Finset.univ.filter fun k : Fin 5 => (1 : Fin 5) < k) = {2, 3, 4} := by decide
      have f2 : (Finset.univ.filter fun k : Fin 5 => (2 : Fin 5) < k) = {3, 4} := by decide
      have f3 : (Finset.univ.filter fun k : Fin 5 => (3 : Fin 5) < k) = {4} := by decide
      have f4 : (Finset.univ.filter fun k : Fin 5 => (4 : Fin 5) < k) = ∅ := by decide
      rw [Fin.prod_univ_five, f0, f1, f2, f3, f4]
      simp only [Finset.prod_insert (by decide : (1 : Fin 5) ∉ ({2, 3, 4} : Finset (Fin 5))),
        Finset.prod_insert (by decide : (2 : Fin 5) ∉ ({3, 4} : Finset (Fin 5))),
        Finset.prod_insert (by decide : (3 : Fin 5) ∉ ({4} : Finset (Fin 5))),
        Finset.prod_singleton, Finset.prod_empty]
      ring
    rw [hP5]
    ring
  have hobj_eq_y : OMA.S_arxiv_2502_10152.objective z = OMA.S_arxiv_2502_10152.objective y := by
    change OMA.S_arxiv_2502_10152.objective (U ∘ (y ∘ τ)) = OMA.S_arxiv_2502_10152.objective y
    rw [OMA.P_arxiv_2502_10152_R1_H1.objective_comp_isometry,
      OMA.P_arxiv_2502_10152_R1_H1.objective_comp_perm]
  obtain ⟨hP5_le, hP5_eq⟩ := OMA.P_arxiv_2502_10152_R1_H1.vandermonde_det_norm_sq_le u hu_norm
  have hP5_nn : 0 ≤ P5 :=
    Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => sq_nonneg _
  have hlat_pow_le : (1 - c ^ 2) ^ 15 ≤ 1 := pow_le_one₀ (le_of_lt h1mc_pos) h1mc_le
  have hlat_pow_pos : 0 < (1 - c ^ 2) ^ 15 := pow_pos h1mc_pos 15
  refine ⟨?_, ?_⟩
  · rw [← hobj_eq_y, hobj_z]
    calc 4096 * (1 - c ^ 2) ^ 15 * P5
        ≤ 4096 * 1 * 3125 := by
          gcongr
      _ = 12800000 := by norm_num
  · intro heq
    rw [← hobj_eq_y, hobj_z] at heq
    have hP5_val : P5 = 3125 := by
      by_contra hne
      have hlt : P5 < 3125 := lt_of_le_of_ne hP5_le hne
      have h1 : 4096 * (1 - c ^ 2) ^ 15 * P5 < 4096 * (1 - c ^ 2) ^ 15 * 3125 := by
        nlinarith [hlat_pow_pos]
      have h2 : 4096 * (1 - c ^ 2) ^ 15 * 3125 ≤ 4096 * 1 * 3125 := by
        nlinarith [hlat_pow_le]
      linarith
    have hlat_eq : (1 - c ^ 2) ^ 15 = 1 := by
      rw [hP5_val] at heq
      linarith
    have h1mc_eq : 1 - c ^ 2 = 1 := by
      by_contra hne
      have hlt : 1 - c ^ 2 < 1 := lt_of_le_of_ne h1mc_le hne
      have : (1 - c ^ 2) ^ 15 < 1 ^ 15 := pow_lt_pow_left₀ hlt (le_of_lt h1mc_pos) (by norm_num)
      linarith
    have hc0 : c = 0 := by
      have : c ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp this
    have hr1 : r = 1 := by
      dsimp [r]
      rw [hc0]
      norm_num
    have hpow_sums := hP5_eq hP5_val
    obtain ⟨α, π, hα_norm, hα_eq⟩ :=
      OMA.P_arxiv_2502_10152_R1_H1.unit_pentagon_of_power_sums_zero u hu_norm hu_inj
        (hpow_sums 1 (by decide)) (hpow_sums 2 (by decide))
        (hpow_sums 3 (by decide)) (hpow_sums 4 (by decide))
    have hα_sq : α.re ^ 2 + α.im ^ 2 = 1 := by
      rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hα_norm, one_pow]
    let R := OMA.P_arxiv_2502_10152_R1_H1.xyRotation α.re α.im hα_sq
    let σ' := OMA.P_arxiv_2502_10152_R1_H1.liftPerm5 π
    have hz_eq_R : ∀ i : Fin 7, z i = R (OMA.S_arxiv_2502_10152.bipyramid (σ' i)) := by
      intro i
      by_cases h0 : i = 0
      · subst h0
        have hσ0 : σ' 0 = 0 := by simp [σ', OMA.P_arxiv_2502_10152_R1_H1.liftPerm5]
        rw [hσ0, hz0]
        unfold OMA.S_arxiv_2502_10152.bipyramid
        simp [R, OMA.P_arxiv_2502_10152_R1_H1.xyRotation]
      · by_cases h6 : i = 6
        · subst h6
          have hσ6 : σ' 6 = 6 := by simp [σ', OMA.P_arxiv_2502_10152_R1_H1.liftPerm5]
          rw [hσ6, hz6]
          unfold OMA.S_arxiv_2502_10152.bipyramid
          simp [R, OMA.P_arxiv_2502_10152_R1_H1.xyRotation]
        · let k : Fin 5 := ⟨i.1 - 1, by omega⟩
          have hik : i = ⟨k.1 + 1, by omega⟩ := by ext; simp [k]; omega
          have hσi : σ' i = ⟨(π k).1 + 1, by omega⟩ := by
            simp [σ', OMA.P_arxiv_2502_10152_R1_H1.liftPerm5, h0, h6, k]
          have hσi0 : σ' i ≠ 0 := by
            intro h
            have hval := congrArg Fin.val h
            rw [hσi] at hval
            simp only [Fin.val_zero] at hval
            omega
          have hσi6 : σ' i ≠ 6 := by
            intro h
            have hval := congrArg Fin.val h
            rw [hσi] at hval
            change (π k).1 + 1 = 6 at hval
            have hlt := (π k).isLt
            omega
          have hθ : ((σ' i).val - 1 : ℕ) = (π k).1 := by
            rw [hσi]; simp
          conv_lhs => rw [hik]
          change w k = R (OMA.S_arxiv_2502_10152.bipyramid (σ' i))
          unfold OMA.S_arxiv_2502_10152.bipyramid
          simp only [hσi0, hσi6, ↓reduceIte, hθ]
          set θ : ℝ := 2 * Real.pi * ((π k : ℕ) : ℝ) / 5
          have hu_k : u k = α * Complex.exp ((θ : ℂ) * Complex.I) := by
            rw [hα_eq k]
            congr 2
            simp [θ]
          have hexp_re : (Complex.exp ((θ : ℂ) * Complex.I)).re = Real.cos θ := by
            rw [Complex.exp_mul_I, Complex.add_re, Complex.mul_I_re]
            simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im]
            ring
          have hexp_im : (Complex.exp ((θ : ℂ) * Complex.I)).im = Real.sin θ := by
            rw [Complex.exp_mul_I, Complex.add_im, Complex.mul_I_im]
            simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im]
            ring
          have hre_wk : w k 0 = α.re * Real.cos θ - α.im * Real.sin θ := by
            have := congrArg Complex.re hu_k
            dsimp [u] at this
            rw [hr1, div_one] at this
            rw [this, Complex.mul_re, hexp_re, hexp_im]
          have him_wk : w k 1 = α.im * Real.cos θ + α.re * Real.sin θ := by
            have := congrArg Complex.im hu_k
            dsimp [u] at this
            rw [hr1, div_one] at this
            rw [this, Complex.mul_im, hexp_re, hexp_im]
            ring
          ext m
          fin_cases m
          · simpa [R, OMA.P_arxiv_2502_10152_R1_H1.xyRotation] using hre_wk
          · simpa [R, OMA.P_arxiv_2502_10152_R1_H1.xyRotation] using him_wk
          · simp [R, OMA.P_arxiv_2502_10152_R1_H1.xyRotation, w, hz_lat k, hc0]
    refine ⟨τ.symm.trans σ', R.trans U.symm, fun i => ?_⟩
    simp only [Equiv.trans_apply, LinearIsometryEquiv.trans_apply]
    rw [← hz_eq_R (τ.symm i)]
    dsimp [z]
    rw [τ.apply_symm_apply, U.symm_apply_apply]
