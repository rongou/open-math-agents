import OMAStatements.S_arxiv_2303_16475
namespace OMA.R_arxiv_2303_16475_R1
open Matrix Unitary
open scoped Classical

/-- One high even moment of the shifted signed walk matrix. The length
can depend on the prime and the localization. -/
def H1 : Prop :=
  ∀ a : ℕ, 1 ≤ a → ∀ ε : ℝ, 0 < ε →
    ∃ P : ℕ, ∀ p ≥ P, ∀ hp : p.Prime, p % 4 = 1 →
      letI : NeZero p := ⟨hp.ne_zero⟩
      let G := SimpleGraph.fromRel (fun x y : ZMod p => IsSquare (x - y))
      ∀ I : Finset (ZMod p), I.card = a → G.IsIndepSet (I : Set (ZMod p)) →
        let V := {x : ZMod p | x ∉ I ∧ ∀ y ∈ I, ¬ G.Adj x y}
        letI := Fintype.ofFinite V
        let c := (2 : ℝ) ^ (a+1) / Real.sqrt p
        let s := 2 * Real.sqrt ((2 : ℝ)^a - 1)
        let B := s • (1 : Matrix V V ℝ) + (c/2) • Matrix.of (fun _ _ => (1:ℝ)) -
          c • (G.induce V).adjMatrix ℝ
        ∃ r : ℕ, 0 < r ∧ (B^(2*r)).trace < (2*s + ε)^(2*r)

/-- Fixed-length bulk excess. A positive limiting normalized moment gap
and divergent vertex count suffice. Neither hypothesis involves eigenvalues. -/
def H2 : Prop :=
  ∀ a : ℕ, 1 ≤ a → ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ L : ℝ,
    ∃ P : ℕ, ∀ p ≥ P, ∀ hp : p.Prime, p % 4 = 1 →
      letI : NeZero p := ⟨hp.ne_zero⟩
      let G := SimpleGraph.fromRel (fun x y : ZMod p => IsSquare (x - y))
      ∀ I : Finset (ZMod p), I.card = a → G.IsIndepSet (I : Set (ZMod p)) →
        let V := {x : ZMod p | x ∉ I ∧ ∀ y ∈ I, ¬ G.Adj x y}
        letI := Fintype.ofFinite V
        let c := (2 : ℝ) ^ (a+1) / Real.sqrt p
        let s := 2 * Real.sqrt ((2 : ℝ)^a - 1)
        let B := s • (1 : Matrix V V ℝ) + (c/2) • Matrix.of (fun _ _ => (1:ℝ)) -
          c • (G.induce V).adjMatrix ℝ
        L < (B^(2*k+1)).trace - (2*s - ε) * (B^(2*k)).trace

section
variable {V : Type} [Fintype V] [DecidableEq V] {A B : Matrix V V ℝ}

theorem moment (h : B.IsHermitian) (n : ℕ) :
    (B^n).trace = ∑ i, (h.eigenvalues i)^n := by
  conv_lhs => rw [h.spectral_theorem,← map_pow,diagonal_pow,conjStarAlgAut_apply,
    trace_mul_cycle,Unitary.coe_star_mul_self,one_mul,trace_diagonal]
  simp

theorem floor_energy (h : A.IsHermitian) (t : ℝ) (low : ∀ i, t ≤ h.eigenvalues i)
    (x : V → ℝ) : t * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) := by
  have ps : (A - t • (1 : Matrix V V ℝ)).PosSemidef := by
    have d : (diagonal (RCLike.ofReal ∘ h.eigenvalues : V → ℝ) - t • (1 : Matrix V V ℝ)).PosSemidef := by
      rw [← diagonal_one,← diagonal_smul,diagonal_sub,posSemidef_diagonal_iff]
      intro i
      simpa using sub_nonneg.mpr (low i)
    have z := d.mul_mul_conjTranspose_same (h.eigenvectorUnitary : Matrix V V ℝ)
    rw [h.spectral_theorem]
    have uu : (h.eigenvectorUnitary : Matrix V V ℝ) * star (h.eigenvectorUnitary : Matrix V V ℝ) = 1 := h.eigenvectorUnitary.property.2
    simpa only [conjStarAlgAut_apply,mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,← Matrix.star_eq_conjTranspose,uu] using z
  have k := ps.dotProduct_mulVec_nonneg x
  simpa only [star_trivial,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
    smul_eq_mul,sub_nonneg] using k

theorem unit (h : B.IsHermitian) (i : V) :
    (h.eigenvectorBasis i).ofLp ⬝ᵥ (h.eigenvectorBasis i).ofLp = (1:ℝ) := by
  have e := EuclideanSpace.inner_eq_star_dotProduct (h.eigenvectorBasis i) (h.eigenvectorBasis i)
  rw [real_inner_self_eq_norm_sq,h.eigenvectorBasis.orthonormal.1 i] at e
  simpa using e.symm

theorem orth (h : B.IsHermitian) (i j : V) (ne : i ≠ j) :
    (h.eigenvectorBasis i).ofLp ⬝ᵥ (h.eigenvectorBasis j).ofLp = (0:ℝ) := by
  have e := h.eigenvectorBasis.orthonormal.inner_eq_zero ne.symm
  simpa [EuclideanSpace.inner_eq_star_dotProduct] using e

theorem ceil_energy (h : A.IsHermitian) (t : ℝ) (low : ∀ i, h.eigenvalues i ≤ t)
    (x : V → ℝ) : x ⬝ᵥ (A *ᵥ x) ≤ t * (x ⬝ᵥ x) := by
  have ps : (t • (1 : Matrix V V ℝ) - A).PosSemidef := by
    have d : (t • (1 : Matrix V V ℝ) - diagonal (RCLike.ofReal ∘ h.eigenvalues : V → ℝ)).PosSemidef := by
      rw [← diagonal_one,← diagonal_smul,diagonal_sub,posSemidef_diagonal_iff]
      intro i
      simpa using sub_nonneg.mpr (low i)
    have z := d.mul_mul_conjTranspose_same (h.eigenvectorUnitary : Matrix V V ℝ)
    rw [h.spectral_theorem]
    have uu : (h.eigenvectorUnitary : Matrix V V ℝ) * star (h.eigenvectorUnitary : Matrix V V ℝ) = 1 := h.eigenvectorUnitary.property.2
    simpa only [conjStarAlgAut_apply,mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,← Matrix.star_eq_conjTranspose,uu] using z
  have k := ps.dotProduct_mulVec_nonneg x
  simpa only [star_trivial,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
    smul_eq_mul,sub_nonneg] using k

theorem radius (h : B.IsHermitian) (R : ℝ) (hr : 0 < R) (r : ℕ)
    (bound : (B^(2*r)).trace < R^(2*r)) (i : V) : |h.eigenvalues i| < R := by
  rw [moment h] at bound
  by_contra! hle
  have hh := pow_le_pow_left₀ hr.le hle (2*r)
  rw [(even_two_mul r).pow_abs] at hh
  exact bound.not_ge (hh.trans (Finset.single_le_sum (f := fun j => (h.eigenvalues j)^(2*r))
    (fun j _ => (even_two_mul r).pow_nonneg _) (Finset.mem_univ i)))

theorem two_high (h : B.IsHermitian) (R t : ℝ) (rt : t < R)
    (cap : ∀ i, |h.eigenvalues i| < R) (k : ℕ)
    (excess : (R-t)*R^(2*k) < (B^(2*k+1)).trace - t * (B^(2*k)).trace) :
    ∃ i j : V, i ≠ j ∧ t < h.eigenvalues i ∧ t < h.eigenvalues j := by
  rw [moment h,moment h,Finset.mul_sum,← Finset.sum_sub_distrib] at excess
  let F := Finset.univ.filter (fun i => t < h.eigenvalues i)
  have hn : 0 ≤ (R-t)*R^(2*k) := mul_nonneg (sub_nonneg.mpr rt.le) ((even_two_mul k).pow_nonneg _)
  have big : 1 < F.card := by
    by_contra! small
    apply excess.not_ge
    calc
      _ ≤ ∑ i : V, if t < h.eigenvalues i then (R-t)*R^(2*k) else (0:ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        rw [pow_succ',← sub_mul]
        split
        · apply mul_le_mul (sub_le_sub ((le_abs_self _).trans (cap i).le) le_rfl)
          · rw [← (even_two_mul k).pow_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (cap i).le _
          · exact (even_two_mul k).pow_nonneg _
          · exact sub_nonneg.mpr rt.le
        · rename_i hi
          exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt hi))
            ((even_two_mul k).pow_nonneg _)
      _ = (F.card : ℝ) * ((R-t)*R^(2*k)) := by
        rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_of_le_one_left hn (by exact_mod_cast small)
  obtain ⟨i,hi,j,hj,d⟩ := Finset.one_lt_card.mp big
  exact ⟨i,j,d,(Finset.mem_filter.mp hi).2,(Finset.mem_filter.mp hj).2⟩

theorem centered (h : B.IsHermitian) (t : ℝ) (i j : V) (ne : i ≠ j)
    (hi : t < h.eigenvalues i) (hj : t < h.eigenvalues j) :
    ∃ z : V → ℝ, (∑ l, z l) = 0 ∧ t * (z ⬝ᵥ z) < z ⬝ᵥ (B *ᵥ z) := by
  let v := (h.eigenvectorBasis i).ofLp
  let w := (h.eigenvectorBasis j).ofLp
  by_cases hw : (∑ l, w l) = 0
  · refine ⟨w, hw, ?_⟩
    simpa only [w,h.mulVec_eigenvectorBasis,dotProduct_smul,unit h,smul_eq_mul,mul_one] using hj
  let b := (∑ l, v l) / (∑ l, w l)
  refine ⟨v - b • w, ?_, ?_⟩
  · simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_sub_distrib,
      ← Finset.mul_sum,b,div_mul_cancel₀ _ hw,sub_self]
  · simp only [v,w,mulVec_sub,mulVec_smul,h.mulVec_eigenvectorBasis,
      sub_dotProduct,smul_dotProduct,dotProduct_sub,dotProduct_smul,unit h,
      orth h i j ne,orth h j i ne.symm,smul_eq_mul]
    nlinarith only [hi,mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hj.le)]

theorem signed_energy (s c : ℝ)
    (eq : B = s • (1 : Matrix V V ℝ) + (c/2) • Matrix.of (fun _ _ => (1:ℝ)) - c • A)
    (x : V → ℝ) :
    x ⬝ᵥ (B *ᵥ x) = s * (x ⬝ᵥ x) + (c/2) * (∑ i, x i)^2 - c * (x ⬝ᵥ (A *ᵥ x)) := by
  have rank : x ⬝ᵥ ((Matrix.of fun _ _ => (1:ℝ)) *ᵥ x) = (∑ i, x i)^2 := by
    simp [mulVec, dotProduct,← Finset.sum_mul, pow_two]
  rw [eq]
  simp only [sub_mulVec,add_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,
    dotProduct_add,dotProduct_smul,smul_eq_mul,rank]

theorem local_bound (hA : A.IsHermitian) (s c ε : ℝ) (hs : 0 ≤ s)
    (hc : 0 < c) (he : 0 < ε)
    (eq : B = s • (1 : Matrix V V ℝ) + (c/2) • Matrix.of (fun _ _ => (1:ℝ)) - c • A)
    (k : ℕ) (upper : ∃ r : ℕ, 0 < r ∧ (B^(2*r)).trace < (2*s + ε/2)^(2*r))
    (lower : ε * (2*s + ε/2)^(2*k) < (B^(2*k+1)).trace - (2*s-ε/2) * (B^(2*k)).trace) :
    ∃ m : ℝ, IsLeast (Set.range hA.eigenvalues) m ∧ |c * m + s| < ε := by
  have hB : B.IsHermitian := by
    have hj : (Matrix.of (fun _ _ => (1:ℝ)) : Matrix V V ℝ).IsHermitian :=
      isHermitian_iff_isSymm.mpr (by rfl)
    rw [eq]
    exact ((isHermitian_one.smul (star_trivial s)).add
      (hj.smul (star_trivial (c/2)))).sub (hA.smul (star_trivial c))
  obtain ⟨r,_,b⟩ := upper
  have cap := radius hB _ (by linarith : 0 < 2*s+ε/2) r b
  obtain ⟨i,j,ne,hi,hj⟩ := two_high hB (2*s+ε/2) (2*s-ε/2) (by linarith) cap k
    (by rwa [show 2*s+ε/2-(2*s-ε/2) = ε by ring])
  obtain ⟨m,_,hmin⟩ := Finset.exists_min_image Finset.univ hA.eigenvalues ⟨i,Finset.mem_univ _⟩
  have lo : ∀ l, hA.eigenvalues m ≤ hA.eigenvalues l := fun l => hmin l (Finset.mem_univ _)
  refine ⟨hA.eigenvalues m,⟨⟨m,rfl⟩,?_⟩,abs_lt.mpr ⟨?_,?_⟩⟩
  · rintro _ ⟨l,rfl⟩
    exact lo l
  · have hm := ceil_energy hB (2*s+ε/2) (fun l => (le_abs_self _).trans (cap l).le)
      (hA.eigenvectorBasis m).ofLp
    rw [signed_energy s c eq,hA.mulVec_eigenvectorBasis,dotProduct_smul,
      smul_eq_mul,unit hA] at hm
    linarith only [hm,he,mul_nonneg (half_pos hc).le
      (sq_nonneg (∑ l, (hA.eigenvectorBasis m).ofLp l))]
  · obtain ⟨z,hz,hv⟩ := centered hB _ i j ne hi hj
    rw [signed_energy s c eq,hz] at hv
    have zz : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun l _ => mul_self_nonneg (z l)
    by_contra! contra
    linarith only [hv,mul_le_mul_of_nonneg_right contra zz,
      mul_nonneg he.le zz,mul_le_mul_of_nonneg_left (floor_energy hA _ lo z) hc.le]
end
theorem spectrum_eq {W : Type} [Finite W] (G : SimpleGraph W)
    [f : Fintype W] [d : DecidableEq W] [r : DecidableRel G.Adj] :
    (by
      classical
      letI := Fintype.ofFinite W
      letI : DecidableEq W := Classical.typeDecidableEq W
      letI : DecidableRel G.Adj := fun x y => Classical.propDecidable (G.Adj x y)
      have h : (G.adjMatrix ℝ).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr G.isSymm_adjMatrix
      exact Set.range h.eigenvalues : Set ℝ) =
    Set.range (Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))).eigenvalues := by
  have he : d = Classical.typeDecidableEq W := Subsingleton.elim _ _
  have hr : r = (fun x y => Classical.propDecidable (G.Adj x y)) := Subsingleton.elim _ _
  subst d r
  have hf : f = Fintype.ofFinite W := Subsingleton.elim _ _
  cases hf
  rfl


theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2303_16475.main := by
  intro u l a ha ε he
  let s := 2 * Real.sqrt ((2:ℝ)^a-1)
  obtain ⟨P,hP⟩ := u a ha (ε/2) (half_pos he)
  obtain ⟨k,hk⟩ := l a ha (ε/2) (half_pos he)
  obtain ⟨Q,hQ⟩ := hk (ε * (2*s+ε/2)^(2*k))
  refine ⟨max P Q,?_⟩
  intro p hp pr mod4
  let : NeZero p := ⟨pr.ne_zero⟩
  intro I sz indep
  let G := SimpleGraph.fromRel (fun x y : ZMod p => IsSquare (x - y))
  let V := {x : ZMod p | x ∉ I ∧ ∀ y ∈ I, ¬ G.Adj x y}
  let := Fintype.ofFinite V
  have hA : ((G.induce V).adjMatrix ℝ).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (G.induce V).isSymm_adjMatrix
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast pr.pos
  have sol := local_bound hA s ((2:ℝ)^(a+1) / Real.sqrt p) ε
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    (div_pos (pow_pos (by norm_num) _) (Real.sqrt_pos.mpr hp0)) he rfl k
    (hP p (le_trans (le_max_left _ _) hp) pr mod4 I sz indep)
    (hQ p (le_trans (le_max_right _ _) hp) pr mod4 I sz indep)

  obtain ⟨m,hm,hb⟩ := sol
  refine ⟨m,?_,hb⟩
  convert hm using 1
  apply spectrum_eq (G.induce V)
end OMA.R_arxiv_2303_16475_R1
