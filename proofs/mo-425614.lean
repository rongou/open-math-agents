import OMAStatements.S_mo_425614
import Mathlib

namespace LabS
open OMA.S_mo_425614

/-- extension by zero of a map defined on V -/
noncomputable def ext {V : Set (Fin 2 → ℂ)} (f : C(↥V, Fin 2 → ℂ)) : (Fin 2 → ℂ) → (Fin 2 → ℂ) := by
  classical
  exact fun z => if hz : z ∈ V then f ⟨z, hz⟩ else 0

/-- points on a parabola -/
noncomputable def pt (N : ℕ) (j : Fin N) : Fin 2 → ℝ :=
  ![(((j : ℕ) : ℝ) + 1) / (2 * (N : ℝ)), ((((j : ℕ) : ℝ) + 1) / (2 * (N : ℝ))) ^ 2]

/-- the polygon spanned by a set of these points -/
noncomputable def poly (N : ℕ) (S : Finset (Fin N)) : Set (Fin 2 → ℝ) :=
  convexHull ℝ (pt N '' (S : Set (Fin N)))

/-- lattice sample points of the square -/
noncomputable def samp (n : ℕ) (a b : Fin n) : Fin 2 → ℝ :=
  ![((a : ℕ) : ℝ) / (n : ℝ), ((b : ℕ) : ℝ) / (n : ℝ)]

/-- uniform control of a family near the cube -/
def ctrl (V : Set (Fin 2 → ℂ)) (F : Set C(↥V, Fin 2 → ℂ)) (R M : ℝ) : Prop :=
  ∀ x ∈ cube 2, ∀ z : Fin 2 → ℂ, (∀ i, ‖z i - complexify x i‖ ≤ R) →
    z ∈ V ∧ ∀ f ∈ F, ∀ i, ‖ext f z i‖ ≤ M

/-- the constant of the interpolation step -/
noncomputable def lam (k : ℕ) : ℝ := (2 * (k : ℝ)) ^ k
end LabS

namespace LabG
open OMA.S_mo_425614

/-- abscissa of the j-th parabola point -/
noncomputable def xc (N : ℕ) (j : Fin N) : ℝ := (((j : ℕ) : ℝ) + 1) / (2 * (N : ℝ))

theorem pt_zero (N : ℕ) (j : Fin N) : LabS.pt N j 0 = xc N j := rfl

theorem pt_one (N : ℕ) (j : Fin N) : LabS.pt N j 1 = xc N j ^ 2 := rfl

theorem N_pos (N : ℕ) (j : Fin N) : (0 : ℝ) < (N : ℝ) := by
  have h : 0 < N := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  exact_mod_cast h

theorem xc_pos (N : ℕ) (j : Fin N) : 0 < xc N j := by
  have hN := N_pos N j
  unfold xc
  positivity

theorem xc_le_half (N : ℕ) (j : Fin N) : xc N j ≤ 1 / 2 := by
  have hN := N_pos N j
  have hj : ((j : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast j.isLt
  unfold xc
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem convex_unitBall : Convex ℝ (unitBall 2) := by
  intro x hx y hy a b ha hb hab
  simp only [unitBall, Set.mem_ofPred_eq, Fin.sum_univ_two] at hx hy ⊢
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have key : (a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2
      = a * (x 0 ^ 2 + x 1 ^ 2) + b * (y 0 ^ 2 + y 1 ^ 2)
        - a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
    have hb' : b = 1 - a := by linarith
    subst hb'
    ring
  rw [key]
  have h1 : a * (x 0 ^ 2 + x 1 ^ 2) ≤ a * 1 := mul_le_mul_of_nonneg_left hx ha
  have h2 : b * (y 0 ^ 2 + y 1 ^ 2) ≤ b * 1 := mul_le_mul_of_nonneg_left hy hb
  have h3 : 0 ≤ a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by positivity
  linarith

theorem pt_in_ball (N : ℕ) (j : Fin N) : LabS.pt N j ∈ unitBall 2 := by
  have h0 := xc_pos N j
  have h1 := xc_le_half N j
  simp only [unitBall, Set.mem_ofPred_eq, Fin.sum_univ_two, pt_zero, pt_one]
  have h2 : xc N j ^ 2 ≤ 1 / 4 := by nlinarith
  have h3 : (xc N j ^ 2) ^ 2 ≤ 1 / 16 := by nlinarith [sq_nonneg (xc N j)]
  linarith

theorem pt_mem :
    ∀ (N : ℕ) (S : Finset (Fin N)) (j : Fin N), j ∈ S → LabS.pt N j ∈ LabS.poly N S := by
  intro N S j hj
  exact subset_convexHull ℝ _ (Set.mem_image_of_mem _ (Finset.mem_coe.mpr hj))

theorem mem :
    ∀ (N : ℕ) (S : Finset (Fin N)), S.Nonempty →
      (LabS.poly N S).Nonempty ∧ IsClosed (LabS.poly N S) ∧ Convex ℝ (LabS.poly N S) ∧ LabS.poly N S ⊆ unitBall 2 := by
  intro N S hS
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := hS
    exact ⟨LabS.pt N j, pt_mem N S j hj⟩
  · have hfin : (LabS.pt N '' (S : Set (Fin N))).Finite := (S.finite_toSet).image _
    exact hfin.isClosed_convexHull ℝ
  · exact convex_convexHull ℝ _
  · apply convexHull_min _ convex_unitBall
    rintro _ ⟨j, _, rfl⟩
    exact pt_in_ball N j

theorem sq_diff_ge_one (a b : ℕ) (h : a ≠ b) : (1 : ℝ) ≤ ((a : ℝ) - (b : ℝ)) ^ 2 := by
  rcases lt_or_gt_of_ne h with h1 | h1
  · have h2 : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast h1
    nlinarith
  · have h2 : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast h1
    nlinarith

theorem gen_ineq (N : ℕ) (i j : Fin N) (h : i ≠ j) :
    2 * xc N j * xc N i - xc N i ^ 2 ≤ xc N j ^ 2 - 1 / (4 * (N : ℝ) ^ 2) := by
  have hN := N_pos N j
  have hne : (i : ℕ) ≠ (j : ℕ) := fun e => h (Fin.ext e)
  have h1 := sq_diff_ge_one (i : ℕ) (j : ℕ) hne
  have key : xc N j ^ 2 - 1 / (4 * (N : ℝ) ^ 2) - (2 * xc N j * xc N i - xc N i ^ 2)
      = ((((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ 2 - 1) / (4 * (N : ℝ) ^ 2) := by
    unfold xc
    field_simp
    ring
  have h2 : 0 ≤ ((((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ 2 - 1) / (4 * (N : ℝ) ^ 2) :=
    div_nonneg (by linarith) (by positivity)
  linarith

theorem sep :
    ∀ (N : ℕ) (S : Finset (Fin N)) (j : Fin N), j ∉ S → ∀ y ∈ LabS.poly N S, ∀ ε : ℝ,
      (∀ i, |y i - LabS.pt N j i| ≤ ε) → 1 / (4 * (N : ℝ) ^ 2) ≤ 2 * ε := by
  intro N S j hj y hy ε hε
  have hsub : LabS.poly N S ⊆
      {z : Fin 2 → ℝ | 2 * xc N j * z 0 - z 1 ≤ xc N j ^ 2 - 1 / (4 * (N : ℝ) ^ 2)} := by
    apply convexHull_min
    · rintro _ ⟨i, hi, rfl⟩
      have hij : i ≠ j := by
        rintro rfl
        exact hj (Finset.mem_coe.mp hi)
      simp only [Set.mem_ofPred_eq, pt_zero, pt_one]
      exact gen_ineq N i j hij
    · intro u hu v hv a b ha hb hab
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu hv ⊢
      have e : 2 * xc N j * (a * u 0 + b * v 0) - (a * u 1 + b * v 1)
          = a * (2 * xc N j * u 0 - u 1) + b * (2 * xc N j * v 0 - v 1) := by ring
      rw [e]
      have h1 := mul_le_mul_of_nonneg_left hu ha
      have h2 := mul_le_mul_of_nonneg_left hv hb
      have h3 : a * (xc N j ^ 2 - 1 / (4 * (N : ℝ) ^ 2)) + b * (xc N j ^ 2 - 1 / (4 * (N : ℝ) ^ 2))
          = xc N j ^ 2 - 1 / (4 * (N : ℝ) ^ 2) := by
        rw [← add_mul, hab, one_mul]
      linarith
  have h : 2 * xc N j * y 0 - y 1 ≤ xc N j ^ 2 - 1 / (4 * (N : ℝ) ^ 2) := hsub hy
  have h0 := hε 0
  have h1 := hε 1
  rw [pt_zero] at h0
  rw [pt_one] at h1
  have h0' := (abs_le.mp h0).1
  have h1' := (abs_le.mp h1).2
  have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) h0
  have hx0 := xc_pos N j
  have hx1 := xc_le_half N j
  have a1 : 2 * xc N j * (xc N j - y 0) ≤ 2 * xc N j * ε :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have a2 : 2 * xc N j * ε ≤ 1 * ε := mul_le_mul_of_nonneg_right (by linarith) hε0
  have e : 2 * xc N j * (xc N j - y 0) = 2 * xc N j ^ 2 - 2 * xc N j * y 0 := by ring
  linarith

end LabG

namespace LabC
open OMA.S_mo_425614

theorem cube_compact : IsCompact (cube 2) := by
  have h : cube 2 = Set.Icc (fun _ => (0 : ℝ)) (fun _ => (1 : ℝ)) := by
    ext x
    constructor
    · intro hx
      exact ⟨fun i => (hx i).1, fun i => (hx i).2⟩
    · intro hx i
      exact ⟨hx.1 i, hx.2 i⟩
  rw [h]
  exact isCompact_Icc

theorem complexify_continuous :
    Continuous (complexify : (Fin 2 → ℝ) → (Fin 2 → ℂ)) :=
  continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)

theorem K0_compact : IsCompact (complexify '' cube 2) :=
  cube_compact.image complexify_continuous

theorem bdd_on_compact {V : Set (Fin 2 → ℂ)} (F : Set C(↥V, Fin 2 → ℂ)) (hF : IsCompact F)
    (K : Set ↥V) (hK : IsCompact K) : ∃ M0 : ℝ, ∀ f ∈ F, ∀ w ∈ K, ‖f w‖ ≤ M0 := by
  have hcs : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  have hev : Continuous (fun p : C(↥V, Fin 2 → ℂ) × ↥K => (p.1.restrict K) p.2) :=
    continuous_eval.comp ((ContinuousMap.continuous_restrict K).prodMap continuous_id)
  have himg : IsCompact ((fun p : C(↥V, Fin 2 → ℂ) × ↥K => (p.1.restrict K) p.2) ''
      (F ×ˢ Set.univ)) :=
    (hF.prod isCompact_univ).image hev
  obtain ⟨M0, hM0⟩ := himg.isBounded.exists_norm_le
  exact ⟨M0, fun f hf w hw => hM0 _ ⟨(f, ⟨w, hw⟩), ⟨hf, Set.mem_univ _⟩, rfl⟩⟩

theorem unif :
    ∀ (V : Set (Fin 2 → ℂ)), IsOpen V → (∀ x ∈ cube 2, complexify x ∈ V) →
      ∀ F : Set C(↥V, Fin 2 → ℂ), IsCompact F → ∃ R M : ℝ, 0 < R ∧ 0 < M ∧ LabS.ctrl V F R M := by
  intro V hVo hV F hF
  have hsub : complexify '' cube 2 ⊆ V := by
    rintro _ ⟨x, hx, rfl⟩
    exact hV x hx
  obtain ⟨δ, hδ, hδV⟩ := K0_compact.exists_cthickening_subset_open hVo hsub
  have hL : IsCompact (Metric.cthickening δ (complexify '' cube 2)) :=
    K0_compact.cthickening
  have himgL : (Subtype.val : ↥V → (Fin 2 → ℂ)) ''
      (Subtype.val ⁻¹' Metric.cthickening δ (complexify '' cube 2)) =
      Metric.cthickening δ (complexify '' cube 2) := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hz
      exact ⟨⟨z, hδV hz⟩, hz, rfl⟩
  have hL' : IsCompact ((Subtype.val : ↥V → (Fin 2 → ℂ)) ⁻¹'
      Metric.cthickening δ (complexify '' cube 2)) := by
    rw [Subtype.isCompact_iff, himgL]
    exact hL
  obtain ⟨M0, hM0⟩ := bdd_on_compact F hF _ hL'
  refine ⟨δ, max M0 1, hδ, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  unfold LabS.ctrl
  intro x hx z hz
  have hzL : z ∈ Metric.cthickening δ (complexify '' cube 2) := by
    refine Metric.mem_cthickening_of_dist_le z (complexify x) δ _ ⟨x, hx, rfl⟩ ?_
    rw [dist_pi_le_iff hδ.le]
    intro i
    rw [dist_eq_norm]
    exact hz i
  have hzV : z ∈ V := hδV hzL
  refine ⟨hzV, ?_⟩
  intro f hf i
  have h1 : LabS.ext f z = f ⟨z, hzV⟩ := by
    simp only [LabS.ext, dif_pos hzV]
  rw [h1]
  have h2 : ‖f ⟨z, hzV⟩‖ ≤ M0 := hM0 f hf ⟨z, hzV⟩ hzL
  exact (norm_le_pi_norm _ i).trans (h2.trans (le_max_left _ _))

end LabC

namespace LabH
open OMA.S_mo_425614
theorem slice :
    ∀ (V : Set (Fin 2 → ℂ)), IsOpen V → ∀ f : C(↥V, Fin 2 → ℂ), HolomorphicOnDomain f →
      ∀ (w : Fin 2 → ℂ) (j i : Fin 2) (ζ : ℂ), Function.update w j ζ ∈ V →
        DifferentiableAt ℂ (fun ζ' : ℂ => LabS.ext f (Function.update w j ζ') i) ζ := by
  intro V hV f hf w j i ζ hmem
  have hdiff : DifferentiableOn ℂ (LabS.ext f) V := hf
  have hat : DifferentiableAt ℂ (LabS.ext f) (Function.update w j ζ) :=
    hdiff.differentiableAt (hV.mem_nhds hmem)
  have hupd : DifferentiableAt ℂ (fun ζ' : ℂ => Function.update w j ζ') ζ :=
    (hasFDerivAt_update w ζ).differentiableAt
  have hcomp : DifferentiableAt ℂ (fun ζ' : ℂ => LabS.ext f (Function.update w j ζ')) ζ :=
    hat.comp ζ hupd
  exact differentiableAt_pi.1 hcomp i
end LabH

namespace LabI
open OMA.S_mo_425614

/-- distinct nodes are at least one step apart -/
theorem node_sep (k : ℕ) (ℓ : ℝ) (hk : 0 < k) (hℓ : 0 < ℓ) (i j : Fin k) (hij : i ≠ j) :
    ℓ / (k : ℝ) ≤ |ℓ * ((i : ℕ) : ℝ) / (k : ℝ) - ℓ * ((j : ℕ) : ℝ) / (k : ℝ)| := by
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
  have h1 : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| := by
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have h' : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    · have h' : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast h
      exact le_trans (by linarith) (le_abs_self _)
  have heq : ℓ * ((i : ℕ) : ℝ) / (k : ℝ) - ℓ * ((j : ℕ) : ℝ) / (k : ℝ)
      = ℓ / (k : ℝ) * (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) := by ring
  rw [heq, abs_mul, abs_of_pos (div_pos hℓ hk')]
  exact le_mul_of_one_le_right (div_pos hℓ hk').le h1

/-- the nodes lie within distance l of the centre -/
theorem node_le (k : ℕ) (ℓ : ℝ) (hk : 0 < k) (hℓ : 0 < ℓ) (j : Fin k) :
    |ℓ * ((j : ℕ) : ℝ) / (k : ℝ)| ≤ ℓ := by
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hj : ((j : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast j.is_lt.le
  have hj0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [abs_of_nonneg (div_nonneg (mul_nonneg hℓ.le hj0) hk'.le), div_le_iff₀ hk']
  exact mul_le_mul_of_nonneg_left hj hℓ.le

/-- a polynomial of degree less than k that is small at the k nodes is small on the disc -/
theorem poly_bound (k : ℕ) (hk : 0 < k) (P : Polynomial ℂ) (hP : P.degree < (k : WithBot ℕ))
    (ℓ e : ℝ) (hℓ : 0 < ℓ) (he : 0 ≤ e)
    (hnode : ∀ j : Fin k, ‖P.eval ((ℓ * ((j : ℕ) : ℝ) / (k : ℝ) : ℝ) : ℂ)‖ ≤ e)
    (w : ℂ) (hw : ‖w‖ ≤ ℓ) : ‖P.eval w‖ ≤ (2 * (k : ℝ)) ^ k * e := by
  classical
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  let v : Fin k → ℂ := fun j => ((ℓ * ((j : ℕ) : ℝ) / (k : ℝ) : ℝ) : ℂ)
  have hvsub : ∀ i j : Fin k, i ≠ j → ℓ / (k : ℝ) ≤ ‖v i - v j‖ := by
    intro i j hij
    have h0 : v i - v j
        = ((ℓ * ((i : ℕ) : ℝ) / (k : ℝ) - ℓ * ((j : ℕ) : ℝ) / (k : ℝ) : ℝ) : ℂ) := by
      simp only [v, Complex.ofReal_sub]
    rw [h0, Complex.norm_real, Real.norm_eq_abs]
    exact node_sep k ℓ hk hℓ i j hij
  have hinj : Set.InjOn v (↑(Finset.univ : Finset (Fin k))) := by
    intro i _ j _ hij
    by_contra hne
    have h1 := hvsub i j hne
    rw [hij, sub_self, norm_zero] at h1
    exact absurd h1 (not_le.mpr (div_pos hℓ hk'))
  have hdeg : P.degree < ((Finset.univ : Finset (Fin k)).card : WithBot ℕ) := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hP
  have hP' := Lagrange.eq_interpolate hinj hdeg
  have heval : P.eval w = ∑ i : Fin k, P.eval (v i) *
      ∏ j ∈ (Finset.univ : Finset (Fin k)).erase i, ((v i - v j)⁻¹ * (w - v j)) := by
    have h0 := congrArg (Polynomial.eval w) hP'
    rw [h0]
    simp only [Lagrange.interpolate_apply, Lagrange.basis, Lagrange.basisDivisor,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X]
  have hfac : ∀ i j : Fin k, j ≠ i → ‖(v i - v j)⁻¹ * (w - v j)‖ ≤ 2 * (k : ℝ) := by
    intro i j hji
    have h1 := hvsub i j (Ne.symm hji)
    have h3 : ‖v j‖ ≤ ℓ := by
      simp only [v]
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact node_le k ℓ hk hℓ j
    have h2 : ‖w - v j‖ ≤ 2 * ℓ := by
      calc ‖w - v j‖ ≤ ‖w‖ + ‖v j‖ := norm_sub_le _ _
        _ ≤ 2 * ℓ := by linarith
    have hpos : 0 < ‖v i - v j‖ := lt_of_lt_of_le (div_pos hℓ hk') h1
    rw [norm_mul, norm_inv, inv_mul_le_iff₀ hpos]
    calc ‖w - v j‖ ≤ 2 * ℓ := h2
      _ = (ℓ / (k : ℝ)) * (2 * (k : ℝ)) := by field_simp
      _ ≤ ‖v i - v j‖ * (2 * (k : ℝ)) := mul_le_mul_of_nonneg_right h1 (by positivity)
  have hterm : ∀ i : Fin k, ‖P.eval (v i) *
      ∏ j ∈ (Finset.univ : Finset (Fin k)).erase i, ((v i - v j)⁻¹ * (w - v j))‖
        ≤ e * (2 * (k : ℝ)) ^ (k - 1) := by
    intro i
    rw [norm_mul, norm_prod]
    have hprod : ∏ j ∈ (Finset.univ : Finset (Fin k)).erase i, ‖(v i - v j)⁻¹ * (w - v j)‖
        ≤ (2 * (k : ℝ)) ^ (k - 1) := by
      calc ∏ j ∈ (Finset.univ : Finset (Fin k)).erase i, ‖(v i - v j)⁻¹ * (w - v j)‖
          ≤ ∏ _j ∈ (Finset.univ : Finset (Fin k)).erase i, (2 * (k : ℝ)) :=
            Finset.prod_le_prod (fun j _ => norm_nonneg _)
              (fun j hj => hfac i j (Finset.ne_of_mem_erase hj))
        _ = (2 * (k : ℝ)) ^ (k - 1) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul (hnode i) hprod (Finset.prod_nonneg (fun j _ => norm_nonneg _)) he
  have hpow : (2 * (k : ℝ)) ^ k = (2 * (k : ℝ)) ^ (k - 1) * (2 * (k : ℝ)) := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.succ_le_of_lt hk)]
  have hX : 0 ≤ e * (2 * (k : ℝ)) ^ (k - 1) := by positivity
  rw [heval]
  calc ‖∑ i : Fin k, P.eval (v i) *
        ∏ j ∈ (Finset.univ : Finset (Fin k)).erase i, ((v i - v j)⁻¹ * (w - v j))‖
      ≤ ∑ i : Fin k, ‖P.eval (v i) *
        ∏ j ∈ (Finset.univ : Finset (Fin k)).erase i, ((v i - v j)⁻¹ * (w - v j))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _i : Fin k, e * (2 * (k : ℝ)) ^ (k - 1) := Finset.sum_le_sum (fun i _ => hterm i)
    _ = (k : ℝ) * (e * (2 * (k : ℝ)) ^ (k - 1)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (2 * (k : ℝ)) ^ k * e := by
        rw [hpow]
        nlinarith [mul_nonneg hk'.le hX]

/-- truncated power series with an explicit bound of the remainder -/
theorem series_tail (k : ℕ) (φ : ℂ → ℂ) (c : ℂ) (ℓ R B : ℝ) (hℓ : 0 < ℓ) (hR : 2 * ℓ ≤ R)
    (hB : 0 ≤ B)
    (hd : ∀ ζ : ℂ, ‖ζ - c‖ ≤ R → DifferentiableAt ℂ φ ζ)
    (hb : ∀ ζ : ℂ, ‖ζ - c‖ ≤ R → ‖φ ζ‖ ≤ B) :
    ∀ z : ℂ, ‖z - c‖ ≤ ℓ →
      ‖φ z - ∑ n ∈ Finset.range k, ((n.factorial : ℂ))⁻¹ * iteratedDeriv n φ c * (z - c) ^ n‖
        ≤ 2 * B * (ℓ / R) ^ k := by
  have hRpos : 0 < R := by linarith
  have hdo : DifferentiableOn ℂ φ (Metric.closedBall c R) := by
    intro ζ hζ
    exact (hd ζ (by simpa [dist_eq_norm] using hζ)).differentiableWithinAt
  have hdc : DiffContOnCl ℂ φ (Metric.ball c R) :=
    (hdo.mono Metric.closure_ball_subset_closedBall).diffContOnCl
  have hsph : ∀ z ∈ Metric.sphere c R, ‖φ z‖ ≤ B := by
    intro z hz
    rw [mem_sphere_iff_norm] at hz
    exact hb z hz.le
  have ha : ∀ n : ℕ, ‖((n.factorial : ℂ))⁻¹ * iteratedDeriv n φ c‖ ≤ B / R ^ n := by
    intro n
    have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hRpos hdc hsph
    have hf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
    rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hf]
    calc ‖iteratedDeriv n φ c‖ ≤ n.factorial * B / R ^ n := h1
      _ = n.factorial * (B / R ^ n) := by ring
  intro z hz
  have hzball : z ∈ Metric.ball c R := by
    rw [mem_ball_iff_norm]
    linarith
  have hs := Complex.hasSum_taylorSeries_on_ball (hdo.mono Metric.ball_subset_closedBall) hzball
  have hs' : HasSum (fun n : ℕ => ((n.factorial : ℂ))⁻¹ * iteratedDeriv n φ c * (z - c) ^ n)
      (φ z) := by
    have hfun : (fun n : ℕ => ((n.factorial : ℂ))⁻¹ * iteratedDeriv n φ c * (z - c) ^ n)
        = (fun n : ℕ => ((n.factorial : ℂ))⁻¹ • (z - c) ^ n • iteratedDeriv n φ c) := by
      funext n
      simp only [smul_eq_mul]
      ring
    rw [hfun]
    exact hs
  have hs2 := (hasSum_nat_add_iff' k).mpr hs'
  have hr0 : 0 ≤ ℓ / R := div_nonneg hℓ.le hRpos.le
  have hr1 : ℓ / R ≤ 1 / 2 := by
    rw [div_le_iff₀ hRpos]
    linarith
  have hg := (hasSum_geometric_of_lt_one hr0 (by linarith)).mul_left (B * (ℓ / R) ^ k)
  have hterm : ∀ n : ℕ,
      ‖((n + k).factorial : ℂ)⁻¹ * iteratedDeriv (n + k) φ c * (z - c) ^ (n + k)‖
        ≤ B * (ℓ / R) ^ k * (ℓ / R) ^ n := by
    intro n
    rw [norm_mul, norm_pow]
    calc ‖((n + k).factorial : ℂ)⁻¹ * iteratedDeriv (n + k) φ c‖ * ‖z - c‖ ^ (n + k)
        ≤ B / R ^ (n + k) * ℓ ^ (n + k) :=
          mul_le_mul (ha (n + k)) (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity)
            (by positivity)
      _ = B * (ℓ / R) ^ k * (ℓ / R) ^ n := by
          rw [mul_assoc, ← pow_add, div_pow, add_comm k n]
          ring
  have hbound := hs2.norm_le_of_bounded hg hterm
  have hinv : (1 - ℓ / R)⁻¹ ≤ 2 := by
    calc (1 - ℓ / R)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      _ = 2 := by norm_num
  calc ‖φ z - ∑ n ∈ Finset.range k, ((n.factorial : ℂ))⁻¹ * iteratedDeriv n φ c * (z - c) ^ n‖
      ≤ B * (ℓ / R) ^ k * (1 - ℓ / R)⁻¹ := hbound
    _ ≤ B * (ℓ / R) ^ k * 2 := mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = 2 * B * (ℓ / R) ^ k := by ring

theorem one :
    ∀ (k : ℕ) (φ : ℂ → ℂ) (c ℓ R B η : ℝ), 0 < k → 0 < ℓ → 2 * ℓ ≤ R → 0 ≤ B → 0 ≤ η →
      (∀ ζ : ℂ, ‖ζ - (c : ℂ)‖ ≤ R → DifferentiableAt ℂ φ ζ) →
      (∀ ζ : ℂ, ‖ζ - (c : ℂ)‖ ≤ R → ‖φ ζ‖ ≤ B) →
      (∀ j : Fin k, ‖φ ((c + ℓ * ((j : ℕ) : ℝ) / (k : ℝ) : ℝ) : ℂ)‖ ≤ η) →
      ∀ t : ℝ, |t - c| ≤ ℓ →
        ‖φ (t : ℂ)‖ ≤ LabS.lam k * (η + 2 * B * (ℓ / R) ^ k) + 2 * B * (ℓ / R) ^ k := by
  intro k φ c ℓ R B η hk hℓ hR hB hη hd hb hnode t ht
  have hRpos : 0 < R := by linarith
  have htail := series_tail k φ (c : ℂ) ℓ R B hℓ hR hB hd hb
  have hτ0 : 0 ≤ 2 * B * (ℓ / R) ^ k := by
    have hr0 : 0 ≤ ℓ / R := div_nonneg hℓ.le hRpos.le
    positivity
  let a : Fin k → ℂ := fun n => (((n : ℕ).factorial : ℂ))⁻¹ * iteratedDeriv (n : ℕ) φ (c : ℂ)
  let P : Polynomial ℂ := ∑ n : Fin k, Polynomial.C (a n) * Polynomial.X ^ (n : ℕ)
  have hPdeg : P.degree < (k : WithBot ℕ) := Polynomial.degree_sum_fin_lt a
  have hPeval : ∀ w : ℂ, P.eval w
      = ∑ n ∈ Finset.range k, ((n.factorial : ℂ))⁻¹ * iteratedDeriv n φ (c : ℂ) * w ^ n := by
    intro w
    simp only [P, a, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    exact Fin.sum_univ_eq_sum_range
      (fun n => ((n.factorial : ℂ))⁻¹ * iteratedDeriv n φ (c : ℂ) * w ^ n) k
  have hPnode : ∀ j : Fin k, ‖P.eval ((ℓ * ((j : ℕ) : ℝ) / (k : ℝ) : ℝ) : ℂ)‖
      ≤ η + 2 * B * (ℓ / R) ^ k := by
    intro j
    have hz : ((c + ℓ * ((j : ℕ) : ℝ) / (k : ℝ) : ℝ) : ℂ) - (c : ℂ)
        = ((ℓ * ((j : ℕ) : ℝ) / (k : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sub, add_sub_cancel_left]
    have hzn : ‖((c + ℓ * ((j : ℕ) : ℝ) / (k : ℝ) : ℝ) : ℂ) - (c : ℂ)‖ ≤ ℓ := by
      rw [hz, Complex.norm_real, Real.norm_eq_abs]
      exact node_le k ℓ hk hℓ j
    have h1 := htail _ hzn
    rw [hz, ← hPeval ((ℓ * ((j : ℕ) : ℝ) / (k : ℝ) : ℝ) : ℂ)] at h1
    have h2 := hnode j
    calc ‖P.eval ((ℓ * ((j : ℕ) : ℝ) / (k : ℝ) : ℝ) : ℂ)‖
        = ‖φ ((c + ℓ * ((j : ℕ) : ℝ) / (k : ℝ) : ℝ) : ℂ)
            - (φ ((c + ℓ * ((j : ℕ) : ℝ) / (k : ℝ) : ℝ) : ℂ)
              - P.eval ((ℓ * ((j : ℕ) : ℝ) / (k : ℝ) : ℝ) : ℂ))‖ := by
          rw [sub_sub_cancel]
      _ ≤ ‖φ ((c + ℓ * ((j : ℕ) : ℝ) / (k : ℝ) : ℝ) : ℂ)‖
            + ‖φ ((c + ℓ * ((j : ℕ) : ℝ) / (k : ℝ) : ℝ) : ℂ)
              - P.eval ((ℓ * ((j : ℕ) : ℝ) / (k : ℝ) : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ ≤ η + 2 * B * (ℓ / R) ^ k := add_le_add h2 h1
  have hw : ‖(t : ℂ) - (c : ℂ)‖ ≤ ℓ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact ht
  have hPt := poly_bound k hk P hPdeg ℓ (η + 2 * B * (ℓ / R) ^ k) hℓ (add_nonneg hη hτ0)
    hPnode ((t : ℂ) - (c : ℂ)) hw
  have h3 := htail (t : ℂ) hw
  rw [← hPeval ((t : ℂ) - (c : ℂ))] at h3
  unfold LabS.lam
  calc ‖φ (t : ℂ)‖
      = ‖P.eval ((t : ℂ) - (c : ℂ)) + (φ (t : ℂ) - P.eval ((t : ℂ) - (c : ℂ)))‖ := by
        rw [add_sub_cancel]
    _ ≤ ‖P.eval ((t : ℂ) - (c : ℂ))‖ + ‖φ (t : ℂ) - P.eval ((t : ℂ) - (c : ℂ))‖ :=
        norm_add_le _ _
    _ ≤ (2 * (k : ℝ)) ^ k * (η + 2 * B * (ℓ / R) ^ k) + 2 * B * (ℓ / R) ^ k :=
        add_le_add hPt h3
end LabI

namespace LabT
open OMA.S_mo_425614

/-- choice of the cell: a point of [0,1] is within 1/m of some b0/m with b0 < m -/
theorem cell (m : ℕ) (hm : 0 < m) (y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    ∃ b0 : ℕ, b0 < m ∧ |y - (b0 : ℝ) / (m : ℝ)| ≤ 1 / (m : ℝ) := by
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rcases eq_or_lt_of_le h1 with h | h
  · refine ⟨m - 1, Nat.sub_lt hm Nat.one_pos, ?_⟩
    have e1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := Nat.cast_pred hm
    have e2 : y - ((m - 1 : ℕ) : ℝ) / (m : ℝ) = 1 / (m : ℝ) := by
      rw [h, e1]
      field_simp
      ring
    rw [e2, abs_of_nonneg (by positivity)]
  · have hym : 0 ≤ y * (m : ℝ) := by positivity
    refine ⟨⌊y * (m : ℝ)⌋₊, ?_, ?_⟩
    · rw [Nat.floor_lt hym]
      calc y * (m : ℝ) < 1 * (m : ℝ) := mul_lt_mul_of_pos_right h hm'
        _ = (m : ℝ) := one_mul _
    · have h2 : ((⌊y * (m : ℝ)⌋₊ : ℕ) : ℝ) ≤ y * (m : ℝ) := Nat.floor_le hym
      have h3 : y * (m : ℝ) < ((⌊y * (m : ℝ)⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
      have e : y - ((⌊y * (m : ℝ)⌋₊ : ℕ) : ℝ) / (m : ℝ)
          = (y * (m : ℝ) - ((⌊y * (m : ℝ)⌋₊ : ℕ) : ℝ)) / (m : ℝ) := by
        field_simp
      rw [e, abs_of_nonneg (div_nonneg (by linarith) hm'.le)]
      exact div_le_div_of_nonneg_right (by linarith) hm'.le

/-- one application of the one-variable estimate, in the coordinate j -/
theorem step (V : Set (Fin 2 → ℂ)) (hV : IsOpen V) (F : Set C(↥V, Fin 2 → ℂ)) (R M : ℝ)
    (hR : 0 < R) (hM : 0 < M) (hc : LabS.ctrl V F R M)
    (f : C(↥V, Fin 2 → ℂ)) (hf : f ∈ F) (g : C(↥V, Fin 2 → ℂ)) (hg : g ∈ F)
    (hfh : HolomorphicOnDomain f) (hgh : HolomorphicOnDomain g)
    (k m : ℕ) (hk : 0 < k) (hm : 0 < m) (hmR : 2 / (m : ℝ) ≤ R) (η' : ℝ) (hη' : 0 ≤ η')
    (i j : Fin 2) (x : Fin 2 → ℝ) (hx : x ∈ cube 2)
    (hnodes : ∀ a0 : ℕ, a0 < m → ∀ l : ℕ, l < k →
      ‖LabS.ext f (Function.update (complexify x) j
            (((((a0 * k + l : ℕ) : ℝ) / ((m * k : ℕ) : ℝ) : ℝ)) : ℂ)) i
        - LabS.ext g (Function.update (complexify x) j
            (((((a0 * k + l : ℕ) : ℝ) / ((m * k : ℕ) : ℝ) : ℝ)) : ℂ)) i‖ ≤ η') :
    ‖LabS.ext f (complexify x) i - LabS.ext g (complexify x) i‖ ≤
      LabS.lam k * (η' + 4 * M * (1 / ((m : ℝ) * R)) ^ k) + 4 * M * (1 / ((m : ℝ) * R)) ^ k := by
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  obtain ⟨a0, ha0, hcell⟩ := cell m hm (x j) (hx j).1 (hx j).2
  have hc0 : 0 ≤ (a0 : ℝ) / (m : ℝ) := by positivity
  have hc1 : (a0 : ℝ) / (m : ℝ) ≤ 1 := by
    rw [div_le_one hm']
    exact_mod_cast ha0.le
  have hx' : Function.update x j ((a0 : ℝ) / (m : ℝ)) ∈ cube 2 := by
    intro i'
    by_cases h : i' = j
    · subst h
      rw [Function.update_self]
      exact ⟨hc0, hc1⟩
    · rw [Function.update_of_ne h]
      exact hx i'
  have hctrl : ∀ ζ : ℂ, ‖ζ - (((a0 : ℝ) / (m : ℝ) : ℝ) : ℂ)‖ ≤ R →
      Function.update (complexify x) j ζ ∈ V ∧
        ∀ f' ∈ F, ∀ i', ‖LabS.ext f' (Function.update (complexify x) j ζ) i'‖ ≤ M := by
    intro ζ hζ
    apply hc (Function.update x j ((a0 : ℝ) / (m : ℝ))) hx'
    intro i'
    by_cases h : i' = j
    · subst h
      simp only [Function.update_self, complexify]
      exact hζ
    · simp only [Function.update_of_ne h, complexify, sub_self, norm_zero]
      exact hR.le
  have key := LabI.one k
    (fun ζ : ℂ => LabS.ext f (Function.update (complexify x) j ζ) i
      - LabS.ext g (Function.update (complexify x) j ζ) i)
    ((a0 : ℝ) / (m : ℝ)) (1 / (m : ℝ)) R (2 * M) η' hk (by positivity)
    (by rw [← mul_div_assoc, mul_one]; exact hmR) (by positivity) hη'
    (fun ζ hζ => (LabH.slice V hV f hfh (complexify x) j i ζ (hctrl ζ hζ).1).sub
      (LabH.slice V hV g hgh (complexify x) j i ζ (hctrl ζ hζ).1))
    (fun ζ hζ => by
      have h1 := (hctrl ζ hζ).2 f hf i
      have h2 := (hctrl ζ hζ).2 g hg i
      exact (norm_sub_le _ _).trans (by linarith))
    (fun l => by
      have hn := hnodes a0 ha0 l l.2
      have e : (a0 : ℝ) / (m : ℝ) + 1 / (m : ℝ) * ((l : ℕ) : ℝ) / (k : ℝ)
          = ((a0 * k + l : ℕ) : ℝ) / ((m * k : ℕ) : ℝ) := by
        push_cast
        field_simp
      rw [← e] at hn
      exact hn)
    (x j) hcell
  have e2 : Function.update (complexify x) j (((x j : ℝ)) : ℂ) = complexify x :=
    Function.update_eq_self j (complexify x)
  have e3 : 2 * (2 * M) * (1 / (m : ℝ) / R) ^ k = 4 * M * (1 / ((m : ℝ) * R)) ^ k := by
    rw [div_div]
    ring
  simp only [e2] at key
  rw [e3] at key
  exact key

theorem main :
    ∀ (V : Set (Fin 2 → ℂ)), IsOpen V → ∀ (F : Set C(↥V, Fin 2 → ℂ)) (R M : ℝ), 0 < R → 0 < M →
      LabS.ctrl V F R M → ∀ f ∈ F, ∀ g ∈ F, HolomorphicOnDomain f → HolomorphicOnDomain g →
      ∀ (k m : ℕ) (η : ℝ), 0 < k → 0 < m → 2 / (m : ℝ) ≤ R → 0 ≤ η →
      (∀ (a b : Fin (m * k)) (i : Fin 2),
        ‖LabS.ext f (complexify (LabS.samp (m * k) a b)) i - LabS.ext g (complexify (LabS.samp (m * k) a b)) i‖ ≤ η) →
      ∀ x ∈ cube 2, ∀ i : Fin 2,
        ‖LabS.ext f (complexify x) i - LabS.ext g (complexify x) i‖ ≤
          (LabS.lam k + 1) ^ 2 * (η + 4 * M * (1 / ((m : ℝ) * R)) ^ k) := by
  intro V hV F R M hR hM hc f hf g hg hfh hgh k m η hk hm hmR hη hlat x hx i
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hn : (0 : ℝ) < ((m * k : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hm hk
  have hτ0 : 0 ≤ 4 * M * (1 / ((m : ℝ) * R)) ^ k := by positivity
  have hlam : 0 ≤ LabS.lam k := by
    unfold LabS.lam
    positivity
  have hlt : ∀ b0 : ℕ, b0 < m → ∀ l : ℕ, l < k → b0 * k + l < m * k := by
    intro b0 hb0 l hl
    calc b0 * k + l < b0 * k + k := Nat.add_lt_add_left hl _
      _ = (b0 + 1) * k := by ring
      _ ≤ m * k := Nat.mul_le_mul_right k hb0
  have step1 : ∀ (a : Fin (m * k)) (y : ℝ), 0 ≤ y → y ≤ 1 →
      ‖LabS.ext f (complexify ![((a : ℕ) : ℝ) / ((m * k : ℕ) : ℝ), y]) i
        - LabS.ext g (complexify ![((a : ℕ) : ℝ) / ((m * k : ℕ) : ℝ), y]) i‖ ≤
      LabS.lam k * (η + 4 * M * (1 / ((m : ℝ) * R)) ^ k) + 4 * M * (1 / ((m : ℝ) * R)) ^ k := by
    intro a y hy0 hy1
    have hxa : ![((a : ℕ) : ℝ) / ((m * k : ℕ) : ℝ), y] ∈ cube 2 := by
      intro i'
      revert i'
      rw [Fin.forall_fin_two]
      refine ⟨⟨?_, ?_⟩, ⟨hy0, hy1⟩⟩
      · simp only [Matrix.cons_val_zero]
        positivity
      · simp only [Matrix.cons_val_zero]
        rw [div_le_one hn]
        exact_mod_cast a.2.le
    refine step V hV F R M hR hM hc f hf g hg hfh hgh k m hk hm hmR η hη i 1 _ hxa ?_
    intro b0 hb0 l hl
    have e : Function.update (complexify ![((a : ℕ) : ℝ) / ((m * k : ℕ) : ℝ), y]) 1
          (((((b0 * k + l : ℕ) : ℝ) / ((m * k : ℕ) : ℝ) : ℝ)) : ℂ)
        = complexify (LabS.samp (m * k) a ⟨b0 * k + l, hlt b0 hb0 l hl⟩) := by
      funext i'
      revert i'
      rw [Fin.forall_fin_two]
      constructor
      · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Nat.cast_mul, Fin.isValue, Nat.cast_add,
          Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast, ne_eq,
          zero_ne_one, not_false_eq_true, Function.update_of_ne, complexify, Matrix.cons_val_zero,
          LabS.samp]
      · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Nat.cast_mul, Fin.isValue, Nat.cast_add,
          Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast,
          Function.update_self, complexify, LabS.samp, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [e]
    exact hlat a ⟨b0 * k + l, hlt b0 hb0 l hl⟩ i
  have step2 := step V hV F R M hR hM hc f hf g hg hfh hgh k m hk hm hmR
    (LabS.lam k * (η + 4 * M * (1 / ((m : ℝ) * R)) ^ k) + 4 * M * (1 / ((m : ℝ) * R)) ^ k)
    (add_nonneg (mul_nonneg hlam (add_nonneg hη hτ0)) hτ0) i 0 x hx
    (by
      intro a0 ha0 l hl
      have e : Function.update (complexify x) 0
            (((((a0 * k + l : ℕ) : ℝ) / ((m * k : ℕ) : ℝ) : ℝ)) : ℂ)
          = complexify ![((((⟨a0 * k + l, hlt a0 ha0 l hl⟩ : Fin (m * k)) : ℕ)) : ℝ)
              / ((m * k : ℕ) : ℝ), x 1] := by
        funext i'
        revert i'
        rw [Fin.forall_fin_two]
        constructor
        · simp only [Fin.isValue, Nat.cast_add, Nat.cast_mul, Complex.ofReal_div, Complex.ofReal_add,
            Complex.ofReal_mul, Complex.ofReal_natCast, Function.update_self, complexify,
            Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_zero]
        · simp only [Fin.isValue, Nat.cast_add, Nat.cast_mul, Complex.ofReal_div, Complex.ofReal_add,
            Complex.ofReal_mul, Complex.ofReal_natCast, ne_eq, one_ne_zero, not_false_eq_true,
            Function.update_of_ne, complexify, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]
      rw [e]
      exact step1 ⟨a0 * k + l, hlt a0 ha0 l hl⟩ (x 1) (hx 1).1 (hx 1).2)
  generalize 4 * M * (1 / ((m : ℝ) * R)) ^ k = τ at step2 hτ0 ⊢
  nlinarith [mul_nonneg hlam hη, step2, hτ0, hη]

end LabT

namespace LabP
open OMA.S_mo_425614

/-- pigeonhole on rounded values: more nonempty index sets than rounded signatures -/
theorem pig :
    ∀ (N : ℕ) (ι : Type) [Fintype ι] (M η : ℝ), 0 < η → 0 ≤ M →
      (2 * ⌈M / η⌉₊ + 1) ^ Fintype.card ι < 2 ^ N - 1 →
      ∀ val : Finset (Fin N) → ι → ℝ, (∀ S p, |val S p| ≤ M) →
        ∃ S S' : Finset (Fin N), S.Nonempty ∧ S'.Nonempty ∧ S ≠ S' ∧ ∀ p, |val S p - val S' p| ≤ η := by
  classical
  intro N ι _ M η hη hM hcard val hval
  have h1 : (Finset.Icc (-((⌈M / η⌉₊ : ℕ) : ℤ)) ((⌈M / η⌉₊ : ℕ) : ℤ)).card = 2 * ⌈M / η⌉₊ + 1 := by
    rw [Int.card_Icc]
    omega
  have hst : (Fintype.piFinset (fun _ : ι => Finset.Icc (-((⌈M / η⌉₊ : ℕ) : ℤ)) ((⌈M / η⌉₊ : ℕ) : ℤ))).card
      < ((Finset.univ : Finset (Finset (Fin N))).erase ∅).card := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, h1,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin]
    exact hcard
  have hmaps : ∀ S ∈ (Finset.univ : Finset (Finset (Fin N))).erase ∅,
      (fun p : ι => ⌊val S p / η⌋) ∈
        Fintype.piFinset (fun _ : ι => Finset.Icc (-((⌈M / η⌉₊ : ℕ) : ℤ)) ((⌈M / η⌉₊ : ℕ) : ℤ)) := by
    intro S _
    rw [Fintype.mem_piFinset]
    intro p
    rw [Finset.mem_Icc]
    have hb := abs_le.mp (hval S p)
    have hc : M / η ≤ ((⌈M / η⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have hu : val S p / η ≤ M / η := div_le_div_of_nonneg_right hb.2 hη.le
    have hl : -(M / η) ≤ val S p / η := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right hb.1 hη.le
    constructor
    · rw [Int.le_floor]
      push_cast
      linarith
    · have hf : ((⌊val S p / η⌋ : ℤ) : ℝ) ≤ val S p / η := Int.floor_le _
      have hg : ((⌊val S p / η⌋ : ℤ) : ℝ) ≤ (((⌈M / η⌉₊ : ℕ) : ℤ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast hg
  obtain ⟨S, hS, S', hS', hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (f := fun (S : Finset (Fin N)) (p : ι) => ⌊val S p / η⌋) hst hmaps
  refine ⟨S, S', Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1,
    Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS').1, hne, ?_⟩
  intro p
  have hp : ⌊val S p / η⌋ = ⌊val S' p / η⌋ := congrFun heq p
  have h2 : |val S p / η - val S' p / η| < 1 := Int.abs_sub_lt_one_of_floor_eq_floor hp
  rw [← sub_div, abs_div, abs_of_pos hη, div_lt_one hη] at h2
  exact h2.le
end LabP

namespace LabQ
open OMA.S_mo_425614

/-- the interpolation constant for k = 8 -/
theorem lam8 : LabS.lam 8 = 4294967296 := by
  unfold LabS.lam
  norm_num

/-- size of the number of polygon vertices -/
theorem N_le (q t : ℕ) (hq : 1 ≤ q) (ht : 1 ≤ t) :
    (8 * t + 1) * (q * t * 8 * (q * t * 8) * 2) + 2 ≤ 2 ^ 11 * q ^ 2 * t ^ 3 := by
  have h1 : 8 * t + 1 ≤ 9 * t := by omega
  have h2 : 1 ≤ q ^ 2 * t ^ 3 := Nat.mul_pos (pow_pos hq 2) (pow_pos ht 3)
  calc (8 * t + 1) * (q * t * 8 * (q * t * 8) * 2) + 2
      ≤ 9 * t * (q * t * 8 * (q * t * 8) * 2) + 2 * (q ^ 2 * t ^ 3) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ h1) (by omega)
    _ = 1154 * (q ^ 2 * t ^ 3) := by ring
    _ ≤ 2 ^ 11 * (q ^ 2 * t ^ 3) := Nat.mul_le_mul_right _ (by norm_num)
    _ = 2 ^ 11 * q ^ 2 * t ^ 3 := by ring

/-- the choice of t is large enough -/
theorem key_t (A q : ℕ) (hA : 1 ≤ A) (hq : 1 ≤ q) :
    2 ^ 93 * A * q ^ 4 < (2 ^ 47 * A * q ^ 2) ^ 2 := by
  have h1 : 0 < A * q ^ 4 := Nat.mul_pos hA (pow_pos hq 4)
  have h0 : A ≤ A ^ 2 := by nlinarith
  have h2 : A * q ^ 4 ≤ A ^ 2 * q ^ 4 := Nat.mul_le_mul_right _ h0
  calc 2 ^ 93 * A * q ^ 4 = 2 ^ 93 * (A * q ^ 4) := by ring
    _ < 2 ^ 94 * (A * q ^ 4) := Nat.mul_lt_mul_of_pos_right (by norm_num) h1
    _ ≤ 2 ^ 94 * (A ^ 2 * q ^ 4) := Nat.mul_le_mul_left _ h2
    _ = (2 ^ 47 * A * q ^ 2) ^ 2 := by ring

/-- the first inequality in natural numbers -/
theorem key_a (A q t : ℕ) (hq : 1 ≤ q) (ht : 1 ≤ t) (h : 2 ^ 93 * A * q ^ 4 < t ^ 2) :
    2 ^ 71 * A * ((8 * t + 1) * (q * t * 8 * (q * t * 8) * 2) + 2) ^ 2 < t ^ 8 := by
  have hN := N_le q t hq ht
  have ht6 : 0 < t ^ 6 := pow_pos ht 6
  calc 2 ^ 71 * A * ((8 * t + 1) * (q * t * 8 * (q * t * 8) * 2) + 2) ^ 2
      ≤ 2 ^ 71 * A * (2 ^ 11 * q ^ 2 * t ^ 3) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN 2)
    _ = (2 ^ 93 * A * q ^ 4) * t ^ 6 := by ring
    _ < t ^ 2 * t ^ 6 := Nat.mul_lt_mul_of_pos_right h ht6
    _ = t ^ 8 := by ring

/-- the counting inequality -/
theorem key_b (t e : ℕ) :
    (2 * t ^ 8 + 1) ^ e < 2 ^ ((8 * t + 1) * e + 2) - 1 := by
  have h1 : t < 2 ^ t := Nat.lt_two_pow_self
  have h2 : t ^ 8 < (2 ^ t) ^ 8 := Nat.pow_lt_pow_left h1 (by norm_num)
  have h2' : (2 ^ t) ^ 8 = 2 ^ (8 * t) := by rw [← pow_mul, mul_comm]
  have h3 : 2 * t ^ 8 + 1 ≤ 2 ^ (8 * t + 1) := by
    have h : 2 ^ (8 * t + 1) = 2 * (2 ^ t) ^ 8 := by rw [h2', pow_succ, mul_comm]
    rw [h]
    generalize (2 ^ t) ^ 8 = a at h2 ⊢
    generalize t ^ 8 = b at h2 ⊢
    omega
  have h4 : (2 * t ^ 8 + 1) ^ e ≤ 2 ^ ((8 * t + 1) * e) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left h3 e
  have h5 : 0 < 2 ^ ((8 * t + 1) * e) := pow_pos (by norm_num) _
  have h6 : 2 ^ ((8 * t + 1) * e + 2) = 4 * 2 ^ ((8 * t + 1) * e) := by
    rw [pow_add]
    ring
  rw [h6]
  generalize 2 ^ ((8 * t + 1) * e) = a at h4 h5 ⊢
  generalize (2 * t ^ 8 + 1) ^ e = b at h4 ⊢
  omega

/-- the first inequality in real numbers -/
theorem key_real (R M : ℝ) (hM : 0 < M) (A q t N : ℕ) (hq : 1 ≤ (q : ℝ) * R)
    (hMA : M ≤ (A : ℝ)) (ht : 1 ≤ t) (hN0 : 0 < N) (hN : 2 ^ 71 * A * N ^ 2 < t ^ 8) :
    (LabS.lam 8 + 1) ^ 2 * (M / (t : ℝ) ^ 8 + 4 * M * (1 / (((q * t : ℕ) : ℝ) * R)) ^ 8)
      < 1 / (8 * (N : ℝ) ^ 2) := by
  have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have ht8 : (0 : ℝ) < (t : ℝ) ^ 8 := pow_pos htR 8
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN0
  have hN8 : (0 : ℝ) < 8 * (N : ℝ) ^ 2 := by positivity
  have hA0 : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg A
  have hmR : (t : ℝ) ≤ ((q * t : ℕ) : ℝ) * R := by
    push_cast
    nlinarith
  have h1 : (1 / (((q * t : ℕ) : ℝ) * R)) ^ 8 ≤ 1 / (t : ℝ) ^ 8 := by
    rw [one_div_pow]
    exact one_div_le_one_div_of_le ht8 (pow_le_pow_left₀ htR.le hmR 8)
  have h2 : M / (t : ℝ) ^ 8 + 4 * M * (1 / (((q * t : ℕ) : ℝ) * R)) ^ 8
      ≤ 5 * (A : ℝ) / (t : ℝ) ^ 8 := by
    calc M / (t : ℝ) ^ 8 + 4 * M * (1 / (((q * t : ℕ) : ℝ) * R)) ^ 8
        ≤ M / (t : ℝ) ^ 8 + 4 * M * (1 / (t : ℝ) ^ 8) := by gcongr
      _ = 5 * M / (t : ℝ) ^ 8 := by ring
      _ ≤ 5 * (A : ℝ) / (t : ℝ) ^ 8 := by gcongr
  have h3 : (2 : ℝ) ^ 71 * (A : ℝ) * (N : ℝ) ^ 2 < (t : ℝ) ^ 8 := by exact_mod_cast hN
  rw [lam8]
  calc (4294967296 + 1 : ℝ) ^ 2 * (M / (t : ℝ) ^ 8 + 4 * M * (1 / (((q * t : ℕ) : ℝ) * R)) ^ 8)
      ≤ (4294967296 + 1 : ℝ) ^ 2 * (5 * (A : ℝ) / (t : ℝ) ^ 8) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ 2 ^ 68 * (A : ℝ) / (t : ℝ) ^ 8 := by
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ ht8.le
        nlinarith
    _ < 1 / (8 * (N : ℝ) ^ 2) := by
        rw [div_lt_div_iff₀ ht8 hN8]
        nlinarith

theorem arith :
    ∀ R M : ℝ, 0 < R → 0 < M → ∃ (N k m : ℕ) (η : ℝ), 0 < N ∧ 0 < k ∧ 0 < m ∧ 2 / (m : ℝ) ≤ R ∧ 0 < η ∧
      (LabS.lam k + 1) ^ 2 * (η + 4 * M * (1 / ((m : ℝ) * R)) ^ k) < 1 / (8 * (N : ℝ) ^ 2) ∧
      (2 * ⌈M / η⌉₊ + 1) ^ (m * k * (m * k) * 2) < 2 ^ N - 1 := by
  intro R M hR hM
  obtain ⟨q, hq, hqR⟩ : ∃ q : ℕ, 1 ≤ q ∧ 1 ≤ (q : ℝ) * R := by
    refine ⟨⌈1 / R⌉₊, Nat.ceil_pos.mpr (one_div_pos.mpr hR), ?_⟩
    have h := Nat.le_ceil (1 / R)
    rw [div_le_iff₀ hR] at h
    exact h
  obtain ⟨A, hA, hMA⟩ : ∃ A : ℕ, 1 ≤ A ∧ M ≤ (A : ℝ) :=
    ⟨⌈M⌉₊, Nat.ceil_pos.mpr hM, Nat.le_ceil M⟩
  obtain ⟨t, ht_def⟩ : ∃ t : ℕ, t = 2 ^ 47 * A * q ^ 2 := ⟨_, rfl⟩
  have hAq : 1 ≤ A * q ^ 2 := Nat.mul_pos hA (pow_pos hq 2)
  have ht2 : 2 ≤ t := by
    calc 2 ≤ 2 ^ 47 * 1 := by norm_num
      _ ≤ 2 ^ 47 * (A * q ^ 2) := Nat.mul_le_mul_left _ hAq
      _ = t := by rw [ht_def, mul_assoc]
  have ht : 1 ≤ t := by omega
  have hkt : 2 ^ 93 * A * q ^ 4 < t ^ 2 := by
    rw [ht_def]
    exact key_t A q hA hq
  have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have ht2R : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
  have ht8 : (0 : ℝ) < (t : ℝ) ^ 8 := pow_pos htR 8
  have hm : 0 < q * t := Nat.mul_pos hq ht
  have hmR : (0 : ℝ) < ((q * t : ℕ) : ℝ) := by exact_mod_cast hm
  refine ⟨(8 * t + 1) * (q * t * 8 * (q * t * 8) * 2) + 2, 8, q * t, M / (t : ℝ) ^ 8,
    Nat.succ_pos _, by norm_num, hm, ?_, div_pos hM ht8, ?_, ?_⟩
  · rw [div_le_iff₀ hmR]
    push_cast
    nlinarith
  · exact key_real R M hM A q t _ hqR hMA ht (Nat.succ_pos _) (key_a A q t hq ht hkt)
  · have hc : M / (M / (t : ℝ) ^ 8) = ((t ^ 8 : ℕ) : ℝ) := by
      push_cast
      field_simp
    rw [hc, Nat.ceil_natCast]
    exact key_b t (q * t * 8 * (q * t * 8) * 2)

end LabQ

namespace LabA
open OMA.S_mo_425614

/-- the extension by zero agrees with the map on its domain -/
theorem ext_eq {V : Set (Fin 2 → ℂ)} (f : C(↥V, Fin 2 → ℂ)) (z : Fin 2 → ℂ) (hz : z ∈ V) :
    LabS.ext f z = f ⟨z, hz⟩ := by
  unfold LabS.ext
  exact dif_pos hz

/-- lattice sample points lie in the cube -/
theorem samp_mem (n : ℕ) (a b : Fin n) : LabS.samp n a b ∈ cube 2 := by
  have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) a.isLt
  have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
  have ha : ((a : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast a.isLt.le
  have hb : ((b : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast b.isLt.le
  have h0 : LabS.samp n a b 0 = ((a : ℕ) : ℝ) / (n : ℝ) := rfl
  have h1 : LabS.samp n a b 1 = ((b : ℕ) : ℝ) / (n : ℝ) := rfl
  show ∀ i : Fin 2, 0 ≤ LabS.samp n a b i ∧ LabS.samp n a b i ≤ 1
  rw [Fin.forall_fin_two, h0, h1]
  exact ⟨⟨div_nonneg (Nat.cast_nonneg _) hn.le, (div_le_one hn).mpr ha⟩,
    ⟨div_nonneg (Nat.cast_nonneg _) hn.le, (div_le_one hn).mpr hb⟩⟩

/-- a complex number with zero imaginary part has norm the absolute value of its real part -/
theorem norm_sub_of_im (z w : ℂ) (hz : z.im = 0) (hw : w.im = 0) :
    ‖z - w‖ = |z.re - w.re| := by
  have him : (z - w).im = 0 := by rw [Complex.sub_im, hz, hw, sub_zero]
  rw [← Complex.abs_re_eq_norm.mpr him, Complex.sub_re]

/-- two maps whose cube images are two of the polygons, one of which has a vertex that the
other lacks, cannot be uniformly close on the cube -/
theorem key {V : Set (Fin 2 → ℂ)} (hV : ∀ x ∈ cube 2, complexify x ∈ V)
    (N : ℕ) (f g : C(↥V, Fin 2 → ℂ)) (S S' : Finset (Fin N))
    (hf : realCubeImage hV f = LabS.poly N S) (hg : realCubeImage hV g = LabS.poly N S')
    (ε : ℝ)
    (hclose : ∀ x ∈ cube 2, ∀ i : Fin 2,
      ‖LabS.ext f (complexify x) i - LabS.ext g (complexify x) i‖ ≤ ε)
    (hε : ε < 1 / (8 * (N : ℝ) ^ 2)) (j : Fin N) (hj : j ∈ S) (hj' : j ∉ S') : False := by
  have h1 : LabS.pt N j ∈ realCubeImage hV f := by
    rw [hf]
    exact LabG.pt_mem N S j hj
  obtain ⟨x, hx⟩ := h1
  have hxi : ∀ i : Fin 2,
      LabS.pt N j i = (f ⟨complexify (x : Fin 2 → ℝ), hV x x.property⟩ i).re :=
    fun i => (congrFun hx i).symm
  have h2 : (fun i : Fin 2 => (g ⟨complexify (x : Fin 2 → ℝ), hV x x.property⟩ i).re) ∈
      LabS.poly N S' := by
    rw [← hg]
    exact ⟨x, rfl⟩
  have h3 : 1 / (4 * (N : ℝ) ^ 2) ≤ 2 * ε := by
    refine LabG.sep N S' j hj' _ h2 ε ?_
    intro i
    show |(g ⟨complexify (x : Fin 2 → ℝ), hV x x.property⟩ i).re - LabS.pt N j i| ≤ ε
    rw [hxi i]
    have hc := hclose x x.property i
    rw [ext_eq f _ (hV x x.property), ext_eq g _ (hV x x.property)] at hc
    calc |(g ⟨complexify (x : Fin 2 → ℝ), hV x x.property⟩ i).re
            - (f ⟨complexify (x : Fin 2 → ℝ), hV x x.property⟩ i).re|
          = |(g ⟨complexify (x : Fin 2 → ℝ), hV x x.property⟩ i
            - f ⟨complexify (x : Fin 2 → ℝ), hV x x.property⟩ i).re| := by
            rw [Complex.sub_re]
      _ ≤ ‖g ⟨complexify (x : Fin 2 → ℝ), hV x x.property⟩ i
            - f ⟨complexify (x : Fin 2 → ℝ), hV x x.property⟩ i‖ := Complex.abs_re_le_norm _
      _ = ‖f ⟨complexify (x : Fin 2 → ℝ), hV x x.property⟩ i
            - g ⟨complexify (x : Fin 2 → ℝ), hV x x.property⟩ i‖ := norm_sub_rev _ _
      _ ≤ ε := hc
  have h4 : (1 : ℝ) / (4 * (N : ℝ) ^ 2) = 2 * (1 / (8 * (N : ℝ) ^ 2)) := by ring
  linarith

theorem not_main :
    ¬ (type_of% @OMA.S_mo_425614.main) := by
  intro h
  obtain ⟨V, hV, hVo, F, hFc, hF, himg⟩ := h 2 (by norm_num)
  obtain ⟨R, M, hR, hM, hctrl⟩ := LabC.unif V hVo hV F hFc
  obtain ⟨N, k, m, η, hN, hk, hm, h2m, hη, hsmall, hcount⟩ := LabQ.arith R M hR hM
  have hF0 : ∃ f0, f0 ∈ F := by
    have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    have hmem : LabS.poly N Finset.univ ∈ realCubeImage hV '' F := by
      rw [himg]
      exact LabG.mem N _ hne
    obtain ⟨f, hf, _⟩ := hmem
    exact ⟨f, hf⟩
  obtain ⟨f0, hf0⟩ := hF0
  have hex : ∀ S : Finset (Fin N),
      ∃ f, f ∈ F ∧ (S.Nonempty → realCubeImage hV f = LabS.poly N S) := by
    intro S
    by_cases hS : S.Nonempty
    · have hmem : LabS.poly N S ∈ realCubeImage hV '' F := by
        rw [himg]
        exact LabG.mem N S hS
      obtain ⟨f, hf, hfe⟩ := hmem
      exact ⟨f, hf, fun _ => hfe⟩
    · exact ⟨f0, hf0, fun h' => absurd h' hS⟩
  choose fS hfSF hfSimg using hex
  have hval : ∀ (S : Finset (Fin N)) (p : Fin (m * k) × Fin (m * k) × Fin 2),
      |(LabS.ext (fS S) (complexify (LabS.samp (m * k) p.1 p.2.1)) p.2.2).re| ≤ M := by
    intro S p
    have hc := (hctrl (LabS.samp (m * k) p.1 p.2.1) (samp_mem _ _ _)
      (complexify (LabS.samp (m * k) p.1 p.2.1))
      (fun i => by rw [sub_self, norm_zero]; exact hR.le)).2 (fS S) (hfSF S) p.2.2
    exact le_trans (Complex.abs_re_le_norm _) hc
  have hcard : Fintype.card (Fin (m * k) × Fin (m * k) × Fin 2) = m * k * (m * k) * 2 := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    ring
  have hcount' : (2 * ⌈M / η⌉₊ + 1) ^ Fintype.card (Fin (m * k) × Fin (m * k) × Fin 2)
      < 2 ^ N - 1 := by
    rw [hcard]
    exact hcount
  obtain ⟨S, S', hS, hS', hne, hclose⟩ :=
    LabP.pig N (Fin (m * k) × Fin (m * k) × Fin 2) M η hη hM.le hcount'
      (fun S p => (LabS.ext (fS S) (complexify (LabS.samp (m * k) p.1 p.2.1)) p.2.2).re) hval
  have him : ∀ (T : Finset (Fin N)) (a b : Fin (m * k)) (i : Fin 2),
      (LabS.ext (fS T) (complexify (LabS.samp (m * k) a b)) i).im = 0 := by
    intro T a b i
    rw [ext_eq (fS T) _ (hV _ (samp_mem (m * k) a b))]
    exact (hF (fS T) (hfSF T)).2 _ (samp_mem (m * k) a b) i
  have hlat : ∀ (a b : Fin (m * k)) (i : Fin 2),
      ‖LabS.ext (fS S) (complexify (LabS.samp (m * k) a b)) i
        - LabS.ext (fS S') (complexify (LabS.samp (m * k) a b)) i‖ ≤ η := by
    intro a b i
    rw [norm_sub_of_im _ _ (him S a b i) (him S' a b i)]
    exact hclose (a, b, i)
  have hT : ∀ x ∈ cube 2, ∀ i : Fin 2,
      ‖LabS.ext (fS S) (complexify x) i - LabS.ext (fS S') (complexify x) i‖ ≤
        (LabS.lam k + 1) ^ 2 * (η + 4 * M * (1 / ((m : ℝ) * R)) ^ k) :=
    LabT.main V hVo F R M hR hM hctrl (fS S) (hfSF S) (fS S') (hfSF S')
      (hF _ (hfSF S)).1 (hF _ (hfSF S')).1 k m η hk hm h2m hη.le hlat
  have hT' : ∀ x ∈ cube 2, ∀ i : Fin 2,
      ‖LabS.ext (fS S') (complexify x) i - LabS.ext (fS S) (complexify x) i‖ ≤
        (LabS.lam k + 1) ^ 2 * (η + 4 * M * (1 / ((m : ℝ) * R)) ^ k) := by
    intro x hx i
    rw [norm_sub_rev]
    exact hT x hx i
  have hexj : ∃ j, (j ∈ S ∧ j ∉ S') ∨ (j ∈ S' ∧ j ∉ S) := by
    by_contra hcon
    apply hne
    ext j
    constructor
    · intro hj
      by_contra hj'
      exact hcon ⟨j, Or.inl ⟨hj, hj'⟩⟩
    · intro hj
      by_contra hj'
      exact hcon ⟨j, Or.inr ⟨hj, hj'⟩⟩
  obtain ⟨j, hj | hj⟩ := hexj
  · exact key hV N (fS S) (fS S') S S' (hfSimg S hS) (hfSimg S' hS') _ hT hsmall j hj.1 hj.2
  · exact key hV N (fS S') (fS S) S' S (hfSimg S' hS') (hfSimg S hS) _ hT' hsmall j hj.1 hj.2
end LabA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_425614.main) := LabA.not_main
