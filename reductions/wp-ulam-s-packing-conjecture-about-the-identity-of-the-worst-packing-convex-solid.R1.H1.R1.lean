import OMAReductions.R_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid_R1
import Mathlib

/-!
Ulam's packing conjecture — R1.H1.R1 Sub-Reduction (Centrally Symmetric 3D Regime)

Source: https://en.wikipedia.org/wiki/Ulam%27s_packing_conjecture

This reduction advances the centrally symmetric 3D branch (`R1.H1`) of Ulam's packing conjecture:
1. Unconditional origin-symmetry normalization (`origin_symm_translate`): any compact convex body
   `K ⊆ ℝ³` with `0 ∈ interior K` that is symmetric about an arbitrary point `c ∈ ℝ³`
   (`∀ x ∈ K, 2 • c - x ∈ K`) satisfies `c ∈ interior K`, and its translate `K₀ = (-c) +ᵥ K` is a
   compact origin-symmetric convex body (`∀ x ∈ K₀, -x ∈ K₀`) with `0 ∈ interior K₀` and
   `packingDensity K₀ = packingDensity K`.
2. Unconditional certification of all 3D parallelepipeds (`parallelepiped_tiles_by_lattice` and
   `parallelepiped_convex_body`): for every continuous linear equivalence `T : E ≃L[ℝ] E`, the
   centered 3D parallelepiped `T '' [-1, 1]³` is a compact origin-symmetric convex body with
   `0 ∈ interior` that tiles `ℝ³` by a lattice basis `b : Module.Basis (Fin 3) ℝ E`.
3. Decomposition of origin-symmetric 3D convex bodies into:
   - `H1`: lattice-tiling Fedorov parallelohedra (parallelepipeds, hexagonal prisms, rhombic
     dodecahedra, elongated dodecahedra, and truncated octahedra);
   - `H2`: non-lattice-tiling origin-symmetric 3D convex bodies (Minkowski-Hlawka / Koyrakh
     symmetric regime).
-/

namespace OMA.R_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid_R1_H1_R1

open OMA.S_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid

private lemma convex_vaddConst (v : E) {K : Set E} (hK : Convex ℝ K) :
    Convex ℝ ((IsometryEquiv.vaddConst v) '' K) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  refine ⟨a • x + b • y, hK hx hy ha hb hab, ?_⟩
  simp only [IsometryEquiv.vaddConst_apply, vadd_eq_add]
  rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]

private lemma packingDensity_isometry (g : E ≃ᵢ E) (K : Set E) :
    packingDensity (g '' K) = packingDensity K := by
  rw [packingDensity, packingDensity]
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ψ, hψ, rfl⟩
    have himg : ∀ k, (g.trans (ψ k)) '' K = ψ k '' (g '' K) := by
      intro k
      ext y
      simp [IsometryEquiv.trans_apply]
    refine ⟨fun i => g.trans (ψ i), ?_, ?_⟩
    · intro i j hij
      rw [himg i, himg j]
      exact hψ i j hij
    · simp [himg]
  · rintro ⟨φ, hφ, rfl⟩
    have himg : ∀ k, (g.symm.trans (φ k)) '' (g '' K) = φ k '' K := by
      intro k
      ext y
      simp [IsometryEquiv.trans_apply]
    refine ⟨fun i => g.symm.trans (φ i), ?_, ?_⟩
    · intro i j hij
      rw [himg i, himg j]
      exact hφ i j hij
    · simp [himg]

private lemma center_mem_interior_of_centralSymm {K : Set E} (hK : Convex ℝ K)
    (hint : (interior K).Nonempty) {c : E} (hsym : ∀ x ∈ K, (2 : ℝ) • c - x ∈ K) :
    c ∈ interior K := by
  rcases hint with ⟨x₀, hx₀⟩
  let r : E ≃ᵢ E :=
    { toEquiv :=
        { toFun := fun x => (2 : ℝ) • c - x
          invFun := fun x => (2 : ℝ) • c - x
          left_inv := fun x => sub_sub_cancel _ _
          right_inv := fun x => sub_sub_cancel _ _ }
      isometry_toFun := Isometry.of_dist_eq fun x y => by
        rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev] }
  have hrK : r '' K = K := by
    ext y
    simp only [Set.mem_image]
    exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ hsym x hx,
      fun hy => ⟨r y, hsym y hy, sub_sub_cancel _ _⟩⟩
  have hrx₀ : (2 : ℝ) • c - x₀ ∈ interior K := by
    have hmem : r x₀ ∈ r.toHomeomorph '' interior K := ⟨x₀, hx₀, rfl⟩
    rw [r.toHomeomorph.image_interior K] at hmem
    change r x₀ ∈ interior (r '' K) at hmem
    rwa [hrK] at hmem
  have hmid := hK.interior hx₀ hrx₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have heq : (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • ((2 : ℝ) • c - x₀) = c := by
    rw [smul_sub, smul_smul]
    norm_num
  rwa [heq] at hmid

/-- Any compact convex body `K ⊆ E` containing `0` in its interior that is centrally symmetric
about `c` satisfies `c ∈ interior K`, and translating by `-c` produces an origin-symmetric compact
convex body with `0` in its interior and identical optimal packing density. -/
lemma origin_symm_translate {K : Set E} (hK_compact : IsCompact K) (hK_convex : Convex ℝ K)
    (h0_int : (0 : E) ∈ interior K) {c : E} (hsym : ∀ x ∈ K, (2 : ℝ) • c - x ∈ K) :
    c ∈ interior K ∧
      IsCompact ((IsometryEquiv.vaddConst (-c)) '' K) ∧
      Convex ℝ ((IsometryEquiv.vaddConst (-c)) '' K) ∧
      (0 : E) ∈ interior ((IsometryEquiv.vaddConst (-c)) '' K) ∧
      (∀ x ∈ (IsometryEquiv.vaddConst (-c)) '' K,
        -x ∈ (IsometryEquiv.vaddConst (-c)) '' K) ∧
      packingDensity ((IsometryEquiv.vaddConst (-c)) '' K) = packingDensity K := by
  have hc_int : c ∈ interior K :=
    center_mem_interior_of_centralSymm hK_convex ⟨0, h0_int⟩ hsym
  let g : E ≃ᵢ E := IsometryEquiv.vaddConst (-c)
  refine ⟨hc_int, hK_compact.image g.continuous, convex_vaddConst (-c) hK_convex, ?_, ?_,
    packingDensity_isometry g K⟩
  · have hmem : g c ∈ g.toHomeomorph '' interior K := ⟨c, hc_int, rfl⟩
    rw [g.toHomeomorph.image_interior K] at hmem
    change g c ∈ interior (g '' K) at hmem
    have hgc : g c = 0 := by
      simp [g, IsometryEquiv.vaddConst_apply, vadd_eq_add]
    rwa [hgc] at hmem
  · rintro _ ⟨y, hy, rfl⟩
    refine ⟨(2 : ℝ) • c - y, hsym y hy, ?_⟩
    simp only [IsometryEquiv.vaddConst_apply, vadd_eq_add]
    rw [two_smul]
    abel

/-- Every centered 3D parallelepiped `T '' [-1, 1]³` (`T : E ≃L[ℝ] E`) is a compact, convex,
origin-symmetric body containing `0` in its interior. -/
lemma parallelepiped_convex_body (T : E ≃L[ℝ] E) :
    IsCompact (T '' {x : E | ∀ k : Fin 3, |x k| ≤ 1}) ∧
      Convex ℝ (T '' {x : E | ∀ k : Fin 3, |x k| ≤ 1}) ∧
      (0 : E) ∈ interior (T '' {x : E | ∀ k : Fin 3, |x k| ≤ 1}) ∧
      ∀ x ∈ T '' {x : E | ∀ k : Fin 3, |x k| ≤ 1},
        -x ∈ T '' {x : E | ∀ k : Fin 3, |x k| ≤ 1} := by
  have hQ_closed : IsClosed {x : E | ∀ k : Fin 3, |x k| ≤ 1} := by
    have heq : {x : E | ∀ k : Fin 3, |x k| ≤ 1} = ⋂ k : Fin 3, {x : E | |x k| ≤ 1} := by
      ext x
      simp
    rw [heq]
    exact isClosed_iInter fun k =>
      isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k))
        continuous_const
  have hQ_sub : {x : E | ∀ k : Fin 3, |x k| ≤ 1} ⊆ Metric.closedBall (0 : E) 2 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    have hsum : ∑ k : Fin 3, ‖x k‖ ^ 2 ≤ 4 := by
      have h0 : ‖x 0‖ ^ 2 ≤ 1 := by
        have := hx 0
        rw [Real.norm_eq_abs, sq_abs, sq_le_one_iff_abs_le_one]
        exact this
      have h1 : ‖x 1‖ ^ 2 ≤ 1 := by
        have := hx 1
        rw [Real.norm_eq_abs, sq_abs, sq_le_one_iff_abs_le_one]
        exact this
      have h2 : ‖x 2‖ ^ 2 ≤ 1 := by
        have := hx 2
        rw [Real.norm_eq_abs, sq_abs, sq_le_one_iff_abs_le_one]
        exact this
      rw [Fin.sum_univ_three]
      linarith
    calc
      √(∑ k : Fin 3, ‖x k‖ ^ 2) ≤ √(4 : ℝ) := Real.sqrt_le_sqrt hsum
      _ = 2 := by norm_num
  have hQ_compact : IsCompact {x : E | ∀ k : Fin 3, |x k| ≤ 1} :=
    (isCompact_closedBall (0 : E) 2).of_isClosed_subset hQ_closed hQ_sub
  have hQ_convex : Convex ℝ {x : E | ∀ k : Fin 3, |x k| ≤ 1} := by
    intro x hx y hy a b ha hb hab k
    have hcoord : (a • x + b • y) k = a * x k + b * y k := rfl
    rw [hcoord]
    calc
      |a * x k + b * y k| ≤ |a * x k| + |b * y k| := abs_add_le _ _
      _ = a * |x k| + b * |y k| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left (hx k) ha)
        (mul_le_mul_of_nonneg_left (hy k) hb)
      _ = 1 := by linarith
  have h0_Q : (0 : E) ∈ interior {x : E | ∀ k : Fin 3, |x k| ≤ 1} := by
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨1, zero_lt_one, fun y hy k => ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hy
    have hle : ‖y k‖ ≤ ‖y‖ := PiLp.norm_apply_le y k
    rw [Real.norm_eq_abs] at hle
    linarith
  refine ⟨hQ_compact.image T.continuous, hQ_convex.linear_image T.toLinearMap, ?_, ?_⟩
  · have hmem : T 0 ∈ T.toHomeomorph '' interior {x : E | ∀ k : Fin 3, |x k| ≤ 1} :=
      ⟨0, h0_Q, rfl⟩
    rw [T.toHomeomorph.image_interior] at hmem
    change T 0 ∈ interior (T '' {x : E | ∀ k : Fin 3, |x k| ≤ 1}) at hmem
    rwa [map_zero] at hmem
  · rintro _ ⟨y, hy, rfl⟩
    refine ⟨-y, fun k => ?_, map_neg T y⟩
    have hneg : (-y) k = -(y k) := rfl
    rw [hneg, abs_neg]
    exact hy k

/-- Every centered 3D parallelepiped `T '' [-1, 1]³` (`T : E ≃L[ℝ] E`) tiles `E` by the lattice
spanned by `b k = T ((2 : ℝ) • e_k)`. -/
lemma parallelepiped_tiles_by_lattice (T : E ≃L[ℝ] E) :
    ∃ b : Module.Basis (Fin 3) ℝ E,
      (⋃ m : Fin 3 → ℤ,
        (fun x => (∑ k : Fin 3, (m k : ℝ) • b k) + x) ''
          (T '' {x : E | ∀ k : Fin 3, |x k| ≤ 1})) = Set.univ ∧
      ∀ m₁ m₂ : Fin 3 → ℤ, m₁ ≠ m₂ →
        Disjoint
          (interior ((fun x => (∑ k : Fin 3, (m₁ k : ℝ) • b k) + x) ''
            (T '' {x : E | ∀ k : Fin 3, |x k| ≤ 1})))
          (interior ((fun x => (∑ k : Fin 3, (m₂ k : ℝ) • b k) + x) ''
            (T '' {x : E | ∀ k : Fin 3, |x k| ≤ 1}))) := by
  let e₂ : E ≃ₗ[ℝ] E :=
    { toFun := fun x => (2 : ℝ) • x
      map_add' := fun x y => smul_add (2 : ℝ) x y
      map_smul' := fun r x => smul_comm (2 : ℝ) r x
      invFun := fun x => (2 : ℝ)⁻¹ • x
      left_inv := fun x => inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0) x
      right_inv := fun x => smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0) x }
  let b₀ : Module.Basis (Fin 3) ℝ E := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let b : Module.Basis (Fin 3) ℝ E := b₀.map (e₂.trans T.toLinearEquiv)
  let u : (Fin 3 → ℤ) → E := fun m => WithLp.toLp 2 (fun k : Fin 3 => 2 * ((m k : ℤ) : ℝ))
  have hb : ∀ k : Fin 3, b k = T ((2 : ℝ) • b₀ k) := fun _ => rfl
  have hb_sum : ∀ m : Fin 3 → ℤ, (∑ k : Fin 3, (m k : ℝ) • b k) = T (u m) := by
    intro m
    simp_rw [hb, ← T.map_smul, ← map_sum]
    congr 1
    ext j
    fin_cases j <;>
      simp [b₀, u, EuclideanSpace.basisFun_apply, Fin.sum_univ_three, mul_comm]
  have himg : ∀ m : Fin 3 → ℤ,
      (fun x => (∑ k : Fin 3, (m k : ℝ) • b k) + x) ''
        (T '' {x : E | ∀ k : Fin 3, |x k| ≤ 1}) =
      T '' ((fun x => u m + x) '' {x : E | ∀ k : Fin 3, |x k| ≤ 1}) := by
    intro m
    rw [hb_sum m]
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨u m + x, ⟨x, hx, rfl⟩, T.map_add (u m) x⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨T x, ⟨x, hx, rfl⟩, (T.map_add (u m) x).symm⟩
  refine ⟨b, ?_, ?_⟩
  · simp_rw [himg, ← Set.image_iUnion]
    have hcube_univ :
        (⋃ m : Fin 3 → ℤ, (fun x => u m + x) '' {x : E | ∀ k : Fin 3, |x k| ≤ 1}) =
          Set.univ := by
      ext z
      simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
      let m : Fin 3 → ℤ := fun k => ⌊(z k + 1) / 2⌋
      refine ⟨m, z - u m, ?_, add_sub_cancel (u m) z⟩
      intro k
      have hcoord : (z - u m) k = z k - 2 * ((m k : ℤ) : ℝ) := by simp [u]
      rw [hcoord, abs_le]
      have hfl_le : ((m k : ℤ) : ℝ) ≤ (z k + 1) / 2 := Int.floor_le ((z k + 1) / 2)
      have hlt_fl : (z k + 1) / 2 < ((m k : ℤ) : ℝ) + 1 := Int.lt_floor_add_one ((z k + 1) / 2)
      constructor <;> linarith
    rw [hcube_univ]
    ext y
    simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
    exact T.surjective y
  · intro m₁ m₂ hne
    have hint : ∀ S : Set E, interior (T '' S) = T '' interior S :=
      fun S => (T.toHomeomorph.image_interior S).symm
    rw [himg m₁, himg m₂, hint, hint]
    apply Set.disjoint_image_of_injective T.injective
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hopen : ∀ m : Fin 3 → ℤ,
        x ∈ interior ((fun y => u m + y) '' {y : E | ∀ k : Fin 3, |y k| ≤ 1}) →
          ∀ k : Fin 3, |x k - 2 * ((m k : ℤ) : ℝ)| < 1 := by
      intro m hxm k
      rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hxm) with ⟨ε, hε, hball⟩
      have hnorm_single : ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := by simp
      have hp_mem : x + (ε / 2) • EuclideanSpace.single k (1 : ℝ) ∈
          (fun y => u m + y) '' {y : E | ∀ l : Fin 3, |y l| ≤ 1} := by
        apply hball
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          hnorm_single, mul_one, Real.norm_of_nonneg (by linarith)]
        linarith
      have hm_mem : x - (ε / 2) • EuclideanSpace.single k (1 : ℝ) ∈
          (fun y => u m + y) '' {y : E | ∀ l : Fin 3, |y l| ≤ 1} := by
        apply hball
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          hnorm_single, mul_one, Real.norm_of_nonneg (by linarith)]
        linarith
      rcases hp_mem with ⟨yp, hyp, hyp_eq⟩
      rcases hm_mem with ⟨ym, hym, hym_eq⟩
      have hyp_k := hyp k
      have hym_k := hym k
      have hp_coord : 2 * ((m k : ℤ) : ℝ) + yp k = x k + ε / 2 := by
        have := congr_arg (fun z : E => z.ofLp k) hyp_eq
        simpa [u, EuclideanSpace.single, PiLp.single_apply] using this
      have hm_coord : 2 * ((m k : ℤ) : ℝ) + ym k = x k - ε / 2 := by
        have := congr_arg (fun z : E => z.ofLp k) hym_eq
        simpa [u, EuclideanSpace.single, PiLp.single_apply] using this
      rw [abs_lt]
      rw [abs_le] at hyp_k hym_k
      constructor <;> linarith
    rcases Function.ne_iff.mp hne with ⟨k, hk⟩
    have h₁ := abs_lt.mp (hopen m₁ hx₁ k)
    have h₂ := abs_lt.mp (hopen m₂ hx₂ k)
    have hdiff_lt : |((m₁ k : ℤ) : ℝ) - ((m₂ k : ℤ) : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> linarith
    have hint_ge : (1 : ℝ) ≤ |((m₁ k : ℤ) : ℝ) - ((m₂ k : ℤ) : ℝ)| := by
      have hne_z : (1 : ℤ) ≤ |m₁ k - m₂ k| := Int.one_le_abs (sub_ne_zero.mpr hk)
      have hcast : ((1 : ℤ) : ℝ) ≤ ((|m₁ k - m₂ k| : ℤ) : ℝ) := by exact_mod_cast hne_z
      simpa [Int.cast_abs, Int.cast_sub] using hcast
    linarith

/-- Origin-symmetric 3D lattice-tiling Fedorov parallelohedra (including all 3D parallelepipeds,
hexagonal prisms, rhombic dodecahedra, elongated dodecahedra, and truncated octahedra). -/
def H1 : Prop :=
  ∀ K : Set E, IsCompact K → Convex ℝ K → (0 : E) ∈ interior K → (∀ x ∈ K, -x ∈ K) →
    (∃ b : Module.Basis (Fin 3) ℝ E,
      (⋃ m : Fin 3 → ℤ, (fun x => (∑ k : Fin 3, (m k : ℝ) • b k) + x) '' K) = Set.univ ∧
      ∀ m₁ m₂ : Fin 3 → ℤ, m₁ ≠ m₂ →
        Disjoint (interior ((fun x => (∑ k : Fin 3, (m₁ k : ℝ) • b k) + x) '' K))
          (interior ((fun x => (∑ k : Fin 3, (m₂ k : ℝ) • b k) + x) '' K))) →
    packingDensity (Metric.closedBall (0 : E) 1) ≤ packingDensity K

/-- Non-lattice-tiling origin-symmetric 3D convex bodies containing the origin in their interior
(Minkowski-Hlawka / Koyrakh symmetric regime). -/
def H2 : Prop :=
  ∀ K : Set E, IsCompact K → Convex ℝ K → (0 : E) ∈ interior K → (∀ x ∈ K, -x ∈ K) →
    ¬ (∃ b : Module.Basis (Fin 3) ℝ E,
      (⋃ m : Fin 3 → ℤ, (fun x => (∑ k : Fin 3, (m k : ℝ) • b k) + x) '' K) = Set.univ ∧
      ∀ m₁ m₂ : Fin 3 → ℤ, m₁ ≠ m₂ →
        Disjoint (interior ((fun x => (∑ k : Fin 3, (m₁ k : ℝ) • b k) + x) '' K))
          (interior ((fun x => (∑ k : Fin 3, (m₂ k : ℝ) • b k) + x) '' K))) →
    packingDensity (Metric.closedBall (0 : E) 1) ≤ packingDensity K

theorem main :
    H1 → H2 →
      OMA.R_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid_R1.H1 := by
  intro h1 h2 K hK_compact hK_convex h0_int ⟨c, hsym⟩
  rcases origin_symm_translate hK_compact hK_convex h0_int hsym with
    ⟨_, hK₀_compact, hK₀_convex, h0_K₀, hK₀_symm, hdens⟩
  rw [← hdens]
  by_cases htile : ∃ b : Module.Basis (Fin 3) ℝ E,
      (⋃ m : Fin 3 → ℤ,
        (fun x => (∑ k : Fin 3, (m k : ℝ) • b k) + x) ''
          ((IsometryEquiv.vaddConst (-c)) '' K)) = Set.univ ∧
      ∀ m₁ m₂ : Fin 3 → ℤ, m₁ ≠ m₂ →
        Disjoint
          (interior ((fun x => (∑ k : Fin 3, (m₁ k : ℝ) • b k) + x) ''
            ((IsometryEquiv.vaddConst (-c)) '' K)))
          (interior ((fun x => (∑ k : Fin 3, (m₂ k : ℝ) • b k) + x) ''
            ((IsometryEquiv.vaddConst (-c)) '' K)))
  · exact h1 _ hK₀_compact hK₀_convex h0_K₀ hK₀_symm htile
  · exact h2 _ hK₀_compact hK₀_convex h0_K₀ hK₀_symm htile

end OMA.R_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid_R1_H1_R1
