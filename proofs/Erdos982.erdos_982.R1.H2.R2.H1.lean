-- Credit: @MBimrose
import OMAReductions.R_Erdos982_erdos_982_R1_H2_R2

-- Step Erdos982.erdos_982.R1.H2.R2.H1 (proof of the step; reduction R1.H2.R2 pre-existing)
-- Credit: the named definitions and the reduction are not ours; the proofs below are.

/-! Erdős #982: the diameter-side incidence forest.

`H1` of `R1.H2.R2`: for a convex polygon `p`, a pair `a ≠ b` realising the diameter, and a vertex set `C`
strictly on one open side of the chord `a b` (a normal `w ⟂ (p b - p a)` and positive inner products), the
number of points of `C` is strictly smaller than the number of distinct distances from `p a` to `C` plus
the number of distinct distances from `p b` to `C`.

Maths (all of it proved below):
* Normalise `a = 0`, `b = (D,0)`, `D = |a b| > 0`, and use the half-plane normal `w` as the second axis; then
  the points of `C` are `(s_j, t_j)` with `t_j > 0`, and being on one side of the diameter gives `t_j > 0` for
  all of them (this is the only place the side condition is used).
* Diameter hypothesis: every vertex satisfies `|a x| ≤ D` and `|b x| ≤ D`, i.e. the points of `C` lie in the
  lens `s^2 + t^2 ≤ D^2`, `(s-D)^2 + t^2 ≤ D^2`; with `t > 0` this forces `0 < s < D`.
* Convexity: the arc of `C` is a strictly concave graph over the diameter direction, which gives both the
  strict `s`-monotonicity and the strict concavity inequality of `Chain` (supporting-line argument).
* Then `E982Forest.Chain.card_le` - the radius graph is a forest - gives the strict count.
-/

open EuclideanGeometry
open private E982C.o3 E982C.cycP from OMAReductions.R_Erdos982_erdos_982_R1
open scoped Classical

/- ## The counting lemma (independent of the polygon, concavity-only) -/

namespace E982Forest

/-- `m` points above the `x`-axis in the lens of `(0,0)` and `(D,0)`, in strictly increasing `x`-order `s`,
forming a strictly concave chain. -/
structure Chain (m : ℕ) (D : ℝ) where
  s : Fin m → ℝ
  t : Fin m → ℝ
  Dpos : 0 < D
  tpos : ∀ i, 0 < t i
  spos : ∀ i, 0 < s i
  sltD : ∀ i, s i < D
  lens_a : ∀ i, s i ^ 2 + t i ^ 2 ≤ D ^ 2
  lens_b : ∀ i, (s i - D) ^ 2 + t i ^ 2 ≤ D ^ 2
  sord : ∀ i j, i < j → s i < s j
  conc : ∀ i j k, i < j → j < k → (t k - t j) * (s j - s i) < (t j - t i) * (s k - s j)

/-- The distinct squared distances to `a = (0,0)`. -/
noncomputable def radiiA {m : ℕ} {D : ℝ} (c : Chain m D) : Finset ℝ :=
  Finset.univ.image fun i => c.s i ^ 2 + c.t i ^ 2

/-- The distinct squared distances to `b = (D,0)`. -/
noncomputable def radiiB {m : ℕ} {D : ℝ} (c : Chain m D) : Finset ℝ :=
  Finset.univ.image fun i => (c.s i - D) ^ 2 + c.t i ^ 2

/-- Equal squared distance to `a`, smaller `s`, means strictly larger `t`. -/
private lemma t_gt_of_u_eq {m : ℕ} {D : ℝ} (c : Chain m D) {i j : Fin m}
    (huj : c.s j ^ 2 + c.t j ^ 2 = c.s i ^ 2 + c.t i ^ 2) (hs : c.s j < c.s i) :
    c.t i < c.t j := by
  have hprod : 0 < (c.s i - c.s j) * (c.s i + c.s j) :=
    mul_pos (by have := c.spos i; have := c.spos j; linarith)
      (by have := c.spos i; have := c.spos j; linarith)
  have ht2 : c.t i ^ 2 < c.t j ^ 2 := by nlinarith
  exact (sq_lt_sq₀ (le_of_lt (c.tpos i)) (le_of_lt (c.tpos j))).mp ht2

/-- Equal squared distance to `b`, larger `s`, means strictly larger `t`. -/
private lemma t_gt_of_v_eq {m : ℕ} {D : ℝ} (c : Chain m D) {i j : Fin m}
    (hvj : (c.s j - D) ^ 2 + c.t j ^ 2 = (c.s i - D) ^ 2 + c.t i ^ 2) (hs : c.s i < c.s j) :
    c.t i < c.t j := by
  have hprod : 0 < (c.s j - c.s i) * (2 * D - c.s i - c.s j) :=
    mul_pos (by have := c.sltD i; have := c.sltD j; linarith)
      (by have := c.sltD i; have := c.sltD j; linarith)
  have ht2 : c.t i ^ 2 < c.t j ^ 2 := by nlinarith
  exact (sq_lt_sq₀ (le_of_lt (c.tpos i)) (le_of_lt (c.tpos j))).mp ht2

/-- **Crux lemma**: the radius graph is a forest: `m + 1 ≤ #radiiA + #radiiB`.
The hypothesis `1 ≤ m` is necessary and lives on the theorem, not in `Chain`: `Chain 0 D` is
inhabited (empty `s`, `t`; every field vacuous, `Dpos` holds), both radius finsets are then
empty, and the inequality would read `1 ≤ 0`. That is not a defect of the structure (an empty
chain is harmless geometric data) but the wrong claim at `m = 0`; the chains coming from the
polygon in `R1.H2.R2.H1` are non-empty since `C.Nonempty`.

Proof (concavity only): a `u`-tie chord has negative slope `-(s_i+s_j)/(t_i+t_j)`, a `v`-tie
chord positive slope `(2D-s_i-s_j)/(t_i+t_j)`, so concavity forbids `X<Y<Z` with `u_X=u_Y` and
`v_Y=v_Z`. Hence every point is the leftmost of its `u`-class or the rightmost of its `v`-class,
and the point maximising `t` is both, giving `m ≤ #radiiA + #radiiB - 1`. -/
theorem Chain.card_le {m : ℕ} {D : ℝ} (hm : 1 ≤ m) (c : Chain m D) :
    m + 1 ≤ (radiiA c).card + (radiiB c).card := by
  -- Abbreviate the two squared distances.
  set u : Fin m → ℝ := fun i => c.s i ^ 2 + c.t i ^ 2 with hu
  set v : Fin m → ℝ := fun i => (c.s i - D) ^ 2 + c.t i ^ 2 with hv
  have hA : radiiA c = Finset.univ.image u := by rw [radiiA, hu]
  have hB : radiiB c = Finset.univ.image v := by rw [radiiB, hv]

  -- Every point is "alpha" (leftmost of its `u`-class) or "beta" (rightmost of its `v`-class).
  have hzig : ∀ i : Fin m,
      (∀ j, u j = u i → c.s i ≤ c.s j) ∨ (∀ j, v j = v i → c.s j ≤ c.s i) := by
    intro i
    by_contra h
    push Not at h
    obtain ⟨⟨j, huji, hsji⟩, ⟨k, hvki, hski⟩⟩ := h
    -- `j < i < k` in index order (same order as `s`).
    have hji : j < i := by
      rcases lt_trichotomy j i with hlt | heq | hgt
      · exact hlt
      · rw [heq] at hsji; exact absurd hsji (lt_irrefl _)
      · exact absurd (c.sord i j hgt) (not_lt.mpr (le_of_lt hsji))
    have hik : i < k := by
      rcases lt_trichotomy i k with hlt | heq | hgt
      · exact hlt
      · rw [heq] at hski; exact absurd hski (lt_irrefl _)
      · exact absurd (c.sord k i hgt) (not_lt.mpr (le_of_lt hski))
    have hti_j : c.t i < c.t j := t_gt_of_u_eq c huji hsji
    have hti_k : c.t i < c.t k := t_gt_of_v_eq c hvki hski
    have hc := c.conc j i k hji hik
    -- `slope(j,i) < 0 < slope(i,k)` contradicts `slope(j,i) > slope(i,k)`.
    have hL : 0 < (c.t k - c.t i) * (c.s i - c.s j) :=
      mul_pos (by linarith) (by linarith)
    have hR : (c.t i - c.t j) * (c.s k - c.s i) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (by linarith)
    linarith

  -- A point maximizing `t`.
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨T, -, hTmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin m)) c.t hne
  have hTalpha : ∀ j, u j = u T → c.s T ≤ c.s j := by
    intro j huj
    by_contra hlt
    push Not at hlt
    have hlt' : c.t T < c.t j := t_gt_of_u_eq c huj hlt
    have := hTmax j (Finset.mem_univ j)
    linarith
  have hTbeta : ∀ j, v j = v T → c.s j ≤ c.s T := by
    intro j hvj
    by_contra hlt
    push Not at hlt
    have hlt' : c.t T < c.t j := t_gt_of_v_eq c hvj hlt
    have := hTmax j (Finset.mem_univ j)
    linarith

  -- The alpha and beta subsets.
  let Alpha : Finset (Fin m) :=
    Finset.univ.filter (fun i => ∀ j, u j = u i → c.s i ≤ c.s j)
  let Beta : Finset (Fin m) :=
    Finset.univ.filter (fun i => ∀ j, v j = v i → c.s j ≤ c.s i)
  have hAlpha_mem : ∀ i, i ∈ Alpha ↔ (∀ j, u j = u i → c.s i ≤ c.s j) := by
    intro i; simp [Alpha]
  have hBeta_mem : ∀ i, i ∈ Beta ↔ (∀ j, v j = v i → c.s j ≤ c.s i) := by
    intro i; simp [Beta]
  have hunion : Alpha ∪ Beta = Finset.univ := by
    ext i
    rw [Finset.mem_union, hAlpha_mem i, hBeta_mem i]
    simp [hzig i]

  -- Alpha is in bijection with the `u`-values.
  have hAlpha_image : Alpha.image u = Finset.univ.image u := by
    apply Finset.Subset.antisymm
    · intro x hx
      rw [Finset.mem_image] at hx ⊢
      obtain ⟨i, -, rfl⟩ := hx
      exact ⟨i, Finset.mem_univ i, rfl⟩
    · intro x hx
      rw [Finset.mem_image] at hx ⊢
      obtain ⟨k, -, rfl⟩ := hx
      let F : Finset (Fin m) := Finset.univ.filter (fun i => u i = u k)
      have hFne : F.Nonempty := ⟨k, by simp [F]⟩
      obtain ⟨j, hjF, hjmin⟩ := Finset.exists_min_image F c.s hFne
      have huj : u j = u k := by simpa [F] using hjF
      have hjAlpha : j ∈ Alpha := by
        rw [hAlpha_mem]
        intro l hul
        exact hjmin l (by
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hul.trans huj)
      exact ⟨j, hjAlpha, huj⟩
  have hAlpha_card : Alpha.card = (radiiA c).card := by
    have hinj : ∀ i ∈ Alpha, ∀ j ∈ Alpha, u i = u j → i = j := by
      intro i hi j hj heq
      have h1 := (hAlpha_mem i).mp hi
      have h2 := (hAlpha_mem j).mp hj
      have hle1 : c.s i ≤ c.s j := h1 j heq.symm
      have hle2 : c.s j ≤ c.s i := h2 i heq
      have hseq : c.s i = c.s j := le_antisymm hle1 hle2
      rcases lt_trichotomy i j with hlt | heqij | hgt
      · have := c.sord i j hlt; linarith
      · exact heqij
      · have := c.sord j i hgt; linarith
    have h := Finset.card_image_of_injOn (s := Alpha) (f := u) hinj
    rw [hAlpha_image] at h
    rw [hA]
    exact h.symm

  -- Beta is in bijection with the `v`-values.
  have hBeta_image : Beta.image v = Finset.univ.image v := by
    apply Finset.Subset.antisymm
    · intro x hx
      rw [Finset.mem_image] at hx ⊢
      obtain ⟨i, -, rfl⟩ := hx
      exact ⟨i, Finset.mem_univ i, rfl⟩
    · intro x hx
      rw [Finset.mem_image] at hx ⊢
      obtain ⟨k, -, rfl⟩ := hx
      let F : Finset (Fin m) := Finset.univ.filter (fun i => v i = v k)
      have hFne : F.Nonempty := ⟨k, by simp [F]⟩
      obtain ⟨j, hjF, hjmax⟩ := Finset.exists_max_image F c.s hFne
      have hvj : v j = v k := by simpa [F] using hjF
      have hjBeta : j ∈ Beta := by
        rw [hBeta_mem]
        intro l hvl
        exact hjmax l (by
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hvl.trans hvj)
      exact ⟨j, hjBeta, hvj⟩
  have hBeta_card : Beta.card = (radiiB c).card := by
    have hinj : ∀ i ∈ Beta, ∀ j ∈ Beta, v i = v j → i = j := by
      intro i hi j hj heq
      have h1 := (hBeta_mem i).mp hi
      have h2 := (hBeta_mem j).mp hj
      have hle1 : c.s j ≤ c.s i := h1 j heq.symm
      have hle2 : c.s i ≤ c.s j := h2 i heq
      have hseq : c.s i = c.s j := le_antisymm hle2 hle1
      rcases lt_trichotomy i j with hlt | heqij | hgt
      · have := c.sord i j hlt; linarith
      · exact heqij
      · have := c.sord j i hgt; linarith
    have h := Finset.card_image_of_injOn (s := Beta) (f := v) hinj
    rw [hBeta_image] at h
    rw [hB]
    exact h.symm

  -- `T` lies in both subsets, so the union double counts at least one point.
  have hinter : 0 < (Alpha ∩ Beta).card := by
    apply Finset.card_pos.mpr
    exact ⟨T, by
      rw [Finset.mem_inter, hAlpha_mem T, hBeta_mem T]
      exact ⟨hTalpha, hTbeta⟩⟩

  have hsum := Finset.card_union_add_card_inter Alpha Beta
  have hunion_card : (Alpha ∪ Beta).card = m := by rw [hunion]; simp
  rw [hunion_card, hAlpha_card, hBeta_card] at hsum
  omega

/-- The `m = 4`, `|A| = |B| = 2` configuration (the `K_{2,2}` from my in-lens certificate) is
impossible: it is the `m = 4` instance of `card_le`, where the conclusion reads `5 ≤ 2 + 2`. -/
theorem Chain.K22Excluded :
    ∀ {D : ℝ} (c : Chain 4 D), (radiiA c).card = 2 → (radiiB c).card = 2 → False := by
  intro D c hA hB
  have h := Chain.card_le (m := 4) (D := D) (by norm_num) c
  omega

/-- Squaring is injective on the nonnegative reals. -/
lemma sq_injOn_nonneg : Set.InjOn (fun x : ℝ => x ^ 2) {x : ℝ | 0 ≤ x} := by
  intro x hx y hy hxy
  have h := congrArg Real.sqrt hxy
  rwa [Real.sqrt_sq hx, Real.sqrt_sq hy] at h

/-- Replacing a nonnegative-valued function by its square does not change its image's cardinality. -/
lemma Finset.card_image_sq_eq {ι : Type*} (C : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ C, 0 ≤ f i) :
    (C.image fun i => (f i) ^ 2).card = (C.image f).card := by
  have hinj : ∀ x ∈ C.image f, ∀ y ∈ C.image f, x ^ 2 = y ^ 2 → x = y := by
    intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    exact sq_injOn_nonneg (hf i hi) (hf j hj) hxy
  have h := Finset.card_image_of_injOn (s := C.image f) (f := fun x : ℝ => x ^ 2) hinj
  rw [Finset.image_image] at h
  exact h
end E982Forest
/-
Erdős #982 geometric bridge, COORDINATE + LENS half.

From the hypotheses of `H1` in `reductions/Erdos982.erdos_982.R1.H2.R2.lean` (lines 16-22) we build the
map  point ↦ (s j, t j)  and prove the `E982Forest.Chain` fields that follow from convex position + the
diameter condition.

Normalisation: `D := dist (p a) (p b)`, `u := D⁻¹ • (p b - p a)` (unit vector along the diameter),
`nn := ‖w‖⁻¹ • w` (unit normal, from the one-side condition).  Then
  `s j := ⟪u, p j - p a⟫`,   `t j := ⟪nn, p j - p a⟫`,
and `s j`, `t j` are exactly the coordinates of `p j` in the orthonormal frame `(u, nn)` centred at `p a`.
-/

open scoped RealInnerProductSpace EuclideanGeometry

namespace E982Geom

/-- The Euclidean plane, written out (the reduction's `ℝ²`). -/
abbrev P2 := EuclideanSpace ℝ (Fin 2)

/- ## 1. The only linear algebra used: an orthonormal frame in the plane is complete -/

/-- In the Euclidean plane two orthonormal vectors satisfy the Pythagorean identity. This is what turns
the two `dist` hypotheses into the two *squared*-radius identities `E982Forest.Chain.card_le` consumes.
Certificate: Binet–Cauchy in two dimensions, `(u ∧ nn)²‖v‖² = (u·v)²‖nn‖² + (nn·v)²‖u‖² - 2(u·v)(nn·v)(u·nn)`,
together with `(u ∧ nn)² = ‖u‖²‖nn‖² - (u·nn)² = 1`. -/
lemma decomp_sq (u nn v : P2) (hu : inner ℝ u u = 1) (hn : inner ℝ nn nn = 1)
    (hun : inner ℝ u nn = 0) :
    ‖v‖ ^ 2 = (inner ℝ u v) ^ 2 + (inner ℝ nn v) ^ 2 := by
  have hnorm : ‖v‖ ^ 2 = inner ℝ v v := (real_inner_self_eq_norm_sq v).symm
  rw [hnorm]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial] at hu hn hun ⊢
  have hid : (u.ofLp 0 * nn.ofLp 1 - u.ofLp 1 * nn.ofLp 0) ^ 2 *
        (v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2)
      = (u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1) ^ 2 * (nn.ofLp 0 ^ 2 + nn.ofLp 1 ^ 2)
        + (nn.ofLp 0 * v.ofLp 0 + nn.ofLp 1 * v.ofLp 1) ^ 2 * (u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2)
        - 2 * (u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1) *
            (nn.ofLp 0 * v.ofLp 0 + nn.ofLp 1 * v.ofLp 1) *
            (u.ofLp 0 * nn.ofLp 0 + u.ofLp 1 * nn.ofLp 1) := by
    ring
  have hD : (u.ofLp 0 * nn.ofLp 1 - u.ofLp 1 * nn.ofLp 0) ^ 2 = 1 := by
    nlinarith [hu, hn, hun]
  have h1 : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 = 1 := by linarith [hu]
  have h2 : nn.ofLp 0 ^ 2 + nn.ofLp 1 ^ 2 = 1 := by linarith [hn]
  have h3 : u.ofLp 0 * nn.ofLp 0 + u.ofLp 1 * nn.ofLp 1 = 0 := by linarith [hun]
  rw [hD, one_mul, h1, h2, h3] at hid
  linarith [hid]

end E982Geom

namespace E982Geom

/- ## 2. The coordinate normalisation and the lens fields -/

section Geom

variable {N : ℕ} {p : Fin N → P2} {a b : Fin N} {w : P2}

/-- Length of the diameter `p a p b`. -/
noncomputable def D (p : Fin N → P2) (a b : Fin N) : ℝ := dist (p a) (p b)

/-- Unit vector along the diameter, pointing from `p a` to `p b`. -/
noncomputable def u (p : Fin N → P2) (a b : Fin N) : P2 := (D p a b)⁻¹ • (p b - p a)

/-- Unit normal to the diameter, pointing to the side of the polygon that `C` lives on. -/
noncomputable def nn (w : P2) : P2 := ‖w‖⁻¹ • w

/-- x-coordinate: the projection of `p j` on the diameter direction, measured from `p a`. -/
noncomputable def s (p : Fin N → P2) (a b : Fin N) (j : Fin N) : ℝ :=
  inner ℝ (u p a b) (p j - p a)

/-- y-coordinate: the (positive) distance of `p j` from the diameter line. -/
noncomputable def t (p : Fin N → P2) (a b : Fin N) (w : P2) (j : Fin N) : ℝ :=
  inner ℝ (nn w) (p j - p a)

lemma D_eq_norm : D p a b = ‖p b - p a‖ := by
  rw [D, dist_eq_norm, norm_sub_rev]

lemma D_pos (hp : Function.Injective p) (hab : a ≠ b) : 0 < D p a b := by
  rw [D, dist_pos]
  exact fun h => hab (hp h)

lemma diam_smul (hD : 0 < D p a b) : D p a b • u p a b = p b - p a := by
  rw [u, smul_inv_smul₀ hD.ne']

lemma u_unit (hD : 0 < D p a b) : inner ℝ (u p a b) (u p a b) = 1 := by
  have hnorm : inner ℝ (p b - p a) (p b - p a) = D p a b ^ 2 := by
    rw [real_inner_self_eq_norm_sq, ← D_eq_norm]
  rw [u, real_inner_smul_left, real_inner_smul_right, hnorm]
  field_simp

lemma nn_unit (hw : w ≠ 0) : inner ℝ (nn w) (nn w) = 1 := by
  have hnorm : inner ℝ w w = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
  have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  rw [nn, real_inner_smul_left, real_inner_smul_right, hnorm]
  field_simp

/-- The frame `(u, nn)` is orthonormal: this is where the hypothesis `w ⟂ (p b - p a)` (line 19 of the
reduction's `H1`) is used. -/
lemma u_nn_orth (hperp : inner ℝ w (p b - p a) = 0) : inner ℝ (u p a b) (nn w) = 0 := by
  rw [u, nn, real_inner_smul_left, real_inner_smul_right,
    show inner ℝ (p b - p a) w = 0 by rw [real_inner_comm]; exact hperp]
  ring

/-- The one-side hypothesis (line 21 of `H1`) makes the y-coordinate strictly positive. -/
lemma t_pos (hw : 0 < ‖w‖) (hside : 0 < inner ℝ w (p j - p a)) : 0 < t p a b w j := by
  rw [t, nn, real_inner_smul_left]
  exact mul_pos (inv_pos.mpr hw) hside

/-- `h j = s j ^ 2 + t j ^ 2`: the a-radius in `E982Forest.Chain` is *squared*, and this is the bridge. -/
lemma a_radius_eq (j : Fin N) (hD : 0 < D p a b) (hw : w ≠ 0)
    (hperp : inner ℝ w (p b - p a) = 0) :
    dist (p a) (p j) ^ 2 = s p a b j ^ 2 + t p a b w j ^ 2 := by
  have h := decomp_sq (u p a b) (nn w) (p j - p a) (u_unit hD) (nn_unit hw) (u_nn_orth hperp)
  rw [dist_comm, dist_eq_norm]
  simpa [s, t] using h

/-- `k j = (s j - D) ^ 2 + t j ^ 2`: the b-radius, from the same frame. -/
lemma b_radius_eq (j : Fin N) (hD : 0 < D p a b) (hw : w ≠ 0)
    (hperp : inner ℝ w (p b - p a) = 0) :
    dist (p b) (p j) ^ 2 = (s p a b j - D p a b) ^ 2 + t p a b w j ^ 2 := by
  have hsplit : p j - p b = (p j - p a) - (p b - p a) := by abel
  have hs : inner ℝ (u p a b) (p j - p b) = s p a b j - D p a b := by
    rw [hsplit, inner_sub_right, ← diam_smul hD, real_inner_smul_right, u_unit hD, s]
    ring
  have ht : inner ℝ (nn w) (p j - p b) = t p a b w j := by
    rw [hsplit, inner_sub_right, ← diam_smul hD, real_inner_smul_right,
      show inner ℝ (nn w) (u p a b) = 0 by rw [real_inner_comm]; exact u_nn_orth hperp, t]
    ring
  have h := decomp_sq (u p a b) (nn w) (p j - p b) (u_unit hD) (nn_unit hw) (u_nn_orth hperp)
  rw [dist_comm, dist_eq_norm]
  rw [show ‖p j - p b‖ ^ 2 = (inner ℝ (u p a b) (p j - p b)) ^ 2
      + (inner ℝ (nn w) (p j - p b)) ^ 2 from h]
  rw [hs, ht]

/-- The diameter hypothesis `dist (p a) (p i) ≤ D` is exactly `Chain.lens_a`. -/
lemma lens_a (j : Fin N) (hD : 0 < D p a b) (hw : w ≠ 0)
    (hperp : inner ℝ w (p b - p a) = 0) (hdia : dist (p a) (p j) ≤ D p a b) :
    s p a b j ^ 2 + t p a b w j ^ 2 ≤ D p a b ^ 2 := by
  rw [← a_radius_eq j hD hw hperp]
  nlinarith [hdia, dist_nonneg (x := p a) (y := p j), sq_nonneg (D p a b - dist (p a) (p j))]

/-- The diameter hypothesis `dist (p b) (p i) ≤ D` is exactly `Chain.lens_b`. -/
lemma lens_b (j : Fin N) (hD : 0 < D p a b) (hw : w ≠ 0)
    (hperp : inner ℝ w (p b - p a) = 0) (hdia : dist (p b) (p j) ≤ D p a b) :
    (s p a b j - D p a b) ^ 2 + t p a b w j ^ 2 ≤ D p a b ^ 2 := by
  rw [← b_radius_eq j hD hw hperp]
  nlinarith [hdia, dist_nonneg (x := p b) (y := p j), sq_nonneg (D p a b - dist (p b) (p j))]

/-- `0 < s j < D`: interior of the diameter segment, from the two lens inequalities and `t j > 0`. -/
lemma s_bounds (j : Fin N) (hD : 0 < D p a b) (hw : 0 < ‖w‖)
    (hperp : inner ℝ w (p b - p a) = 0) (hside : 0 < inner ℝ w (p j - p a))
    (hdia_a : dist (p a) (p j) ≤ D p a b) (hdia_b : dist (p b) (p j) ≤ D p a b) :
    0 < s p a b j ∧ s p a b j < D p a b := by
  have ht : 0 < t p a b w j := t_pos hw hside
  have h1 := lens_a j hD (norm_pos_iff.mp hw) hperp hdia_a
  have h2 := lens_b j hD (norm_pos_iff.mp hw) hperp hdia_b
  constructor <;> nlinarith [h1, h2, ht]

/-- Everything my half of the bridge gives, in one place: the `Chain` fields `Dpos`, `tpos`, `spos`,
`sltD`, `lens_a`, `lens_b`, for *every* vertex `j` of the polygon.  The fields `sord` and `conc`, and the
instantiation `m := C.card`, are NOT in this statement (they are the order/concavity half). -/
theorem coordinate_fields (hp : Function.Injective p) (hab : a ≠ b) (w : P2)
    (hperp : inner ℝ w (p b - p a) = 0) (j : Fin N)
    (hside : 0 < inner ℝ w (p j - p a))
    (hdia_a : dist (p a) (p j) ≤ D p a b) (hdia_b : dist (p b) (p j) ≤ D p a b) :
    0 < D p a b ∧ 0 < t p a b w j ∧ 0 < s p a b j ∧ s p a b j < D p a b ∧
      s p a b j ^ 2 + t p a b w j ^ 2 ≤ D p a b ^ 2 ∧
      (s p a b j - D p a b) ^ 2 + t p a b w j ^ 2 ≤ D p a b ^ 2 := by
  have hD : 0 < D p a b := D_pos hp hab
  have hwne : w ≠ 0 := by
    rintro rfl
    simp at hside
  have hwp : 0 < ‖w‖ := norm_pos_iff.mpr hwne
  exact ⟨hD, t_pos hwp hside, s_bounds j hD hwp hperp hside hdia_a hdia_b |>.1,
    s_bounds j hD hwp hperp hside hdia_a hdia_b |>.2,
    lens_a j hD (norm_pos_iff.mp hwp) hperp hdia_a,
    lens_b j hD (norm_pos_iff.mp hwp) hperp hdia_b⟩

end Geom

end E982Geom

namespace E982Geom

/- ## 3. S1: `s` is injective on one side of a diameter

`o3 x y z = det2 x z - det2 y z + ...` : the reduction's orientation determinant is minus the determinant of
the two difference vectors from the *first* point.  With `a = 0`, `b = D u`, `p j = p a + s j u + t j nn`
and `eps = - det (u, nn) = +-1`, the three triples `(a,b,X)`, `(a,X,Y)`, `(X,b,Y)` have orientation values
`eps * D * t X`, `eps * s * (t Y - t X)`, `eps * (D - s) * (t Y - t X)`, all of one sign because
`D > s > 0` and `t Y > t X`.  Convexity (`E982C.orient`) then forces three cyclic orders, which are
inconsistent for either sign of `eps`. -/

section S1

variable {N : ℕ} {p : Fin N → P2} {a b : Fin N} {w : P2}

/-- Determinant of two vectors. -/
private noncomputable def det2 (x y : P2) : ℝ := x 0 * y 1 - x 1 * y 0

private lemma det2_self (x : P2) : det2 x x = 0 := by unfold det2; ring

/-- `o3 x y z = - det2 (y - x) (z - x)`. -/
private lemma o3_eq_neg_det2 (x y z : P2) :
    E982C.o3 x y z = - det2 (y - x) (z - x) := by
  unfold E982C.o3 det2; simp; ring

/-- Bilinearity in the frame: `det2` of two combinations of `ex, ey`. -/
private lemma det2_frame (A B C E : ℝ) (ex ey : P2) :
    det2 (A • ex + B • ey) (C • ex + E • ey) = (A * E - B * C) * det2 ex ey := by
  unfold det2; simp; ring

/-- Two orthonormal vectors of the plane detect the zero vector. -/
lemma frame_eq_zero {u nn v : P2} (hu : inner ℝ u u = 1) (hn : inner ℝ nn nn = 1)
    (hun : inner ℝ u nn = 0) (h1 : inner ℝ u v = 0) (h2 : inner ℝ nn v = 0) : v = 0 := by
  have h := decomp_sq u nn v hu hn hun
  rw [h1, h2] at h
  have h0 : ‖v‖ ^ 2 = 0 := by simpa using h
  have hz : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
  exact norm_eq_zero.mp hz

/-- The coordinate decomposition `p j = p a + s j • u + t j • nn`, as a vector identity. -/
lemma vec_decomp (j : Fin N) (hu : inner ℝ (u p a b) (u p a b) = 1)
    (hn : inner ℝ (nn w) (nn w) = 1) (hun : inner ℝ (u p a b) (nn w) = 0) :
    p j - p a = s p a b j • u p a b + t p a b w j • nn w := by
  have h1 : inner ℝ (u p a b) (p j - p a - (s p a b j • u p a b + t p a b w j • nn w)) = 0 := by
    rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, hu, hun]
    have : inner ℝ (u p a b) (p j - p a) = s p a b j := rfl
    rw [this]; ring
  have h2 : inner ℝ (nn w) (p j - p a - (s p a b j • u p a b + t p a b w j • nn w)) = 0 := by
    rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      show inner ℝ (nn w) (u p a b) = 0 by rw [real_inner_comm]; exact hun, hn]
    have : inner ℝ (nn w) (p j - p a) = t p a b w j := rfl
    rw [this]; ring
  exact sub_eq_zero.mp (frame_eq_zero hu hn hun h1 h2)

/-- `o3 (p a) (p b) (p j) = eps * D * t j`, `eps = - det (u, nn)`. -/
lemma o3_ab_eq (j : Fin N) (hD : 0 < D p a b) (hw : w ≠ 0)
    (hperp : inner ℝ w (p b - p a) = 0) :
    E982C.o3 (p a) (p b) (p j)
      = -det2 (u p a b) (nn w) * (D p a b * t p a b w j) := by
  have hu : inner ℝ (u p a b) (u p a b) = 1 := u_unit hD
  have hn : inner ℝ (nn w) (nn w) = 1 := nn_unit hw
  have hun : inner ℝ (u p a b) (nn w) = 0 := u_nn_orth hperp
  rw [o3_eq_neg_det2]
  have hb : p b - p a = D p a b • u p a b + (0:ℝ) • nn w := by rw [diam_smul hD]; simp
  have hj : p j - p a = s p a b j • u p a b + t p a b w j • nn w := vec_decomp j hu hn hun
  rw [hb, hj, det2_frame]; ring

/-- `o3 (p a) (p X) (p Y) = eps * s X * (t Y - t X)` when `s X = s Y`. -/
lemma o3_aXY_eq (hD : 0 < D p a b) (hw : w ≠ 0)
    (hperp : inner ℝ w (p b - p a) = 0) {X Y : Fin N} (hs : s p a b X = s p a b Y) :
    E982C.o3 (p a) (p X) (p Y)
      = -det2 (u p a b) (nn w) * (s p a b X * (t p a b w Y - t p a b w X)) := by
  have hu : inner ℝ (u p a b) (u p a b) = 1 := u_unit hD
  have hn : inner ℝ (nn w) (nn w) = 1 := nn_unit hw
  have hun : inner ℝ (u p a b) (nn w) = 0 := u_nn_orth hperp
  rw [o3_eq_neg_det2]
  have hX : p X - p a = s p a b X • u p a b + t p a b w X • nn w := vec_decomp X hu hn hun
  have hY : p Y - p a = s p a b Y • u p a b + t p a b w Y • nn w := vec_decomp Y hu hn hun
  rw [hX, hY, hs, det2_frame]; ring

/-- `o3 (p X) (p b) (p Y) = eps * (D - s X) * (t Y - t X)` when `s X = s Y`. -/
lemma o3_XbY_eq (hD : 0 < D p a b) (hw : w ≠ 0)
    (hperp : inner ℝ w (p b - p a) = 0) {X Y : Fin N} (hs : s p a b X = s p a b Y) :
    E982C.o3 (p X) (p b) (p Y)
      = -det2 (u p a b) (nn w) * ((D p a b - s p a b X) * (t p a b w Y - t p a b w X)) := by
  have hu : inner ℝ (u p a b) (u p a b) = 1 := u_unit hD
  have hn : inner ℝ (nn w) (nn w) = 1 := nn_unit hw
  have hun : inner ℝ (u p a b) (nn w) = 0 := u_nn_orth hperp
  rw [o3_eq_neg_det2]
  have hX : p X - p a = s p a b X • u p a b + t p a b w X • nn w := vec_decomp X hu hn hun
  have hY : p Y - p a = s p a b Y • u p a b + t p a b w Y • nn w := vec_decomp Y hu hn hun
  have eb : p b - p a = D p a b • u p a b + (0:ℝ) • nn w := by rw [diam_smul hD]; simp
  have e1 : p b - p X = (D p a b - s p a b X) • u p a b + (-(t p a b w X)) • nn w := by
    rw [show p b - p X = (p b - p a) - (p X - p a) from by abel, eb, hX]; module
  have e2 : p Y - p X = (0:ℝ) • u p a b + (t p a b w Y - t p a b w X) • nn w := by
    rw [show p Y - p X = (p Y - p a) - (p X - p a) from by abel, hY, hX, hs]; module
  rw [e1, e2, det2_frame]; ring

/-- `eps = - det (u, nn)` has square one, so it is `+-1`. -/
lemma neg_det2_sq (hD : 0 < D p a b) (hw : w ≠ 0) (hperp : inner ℝ w (p b - p a) = 0) :
    (-det2 (u p a b) (nn w)) * (-det2 (u p a b) (nn w)) = 1 := by
  have hu : inner ℝ (u p a b) (u p a b) = 1 := u_unit hD
  have hn : inner ℝ (nn w) (nn w) = 1 := nn_unit hw
  have hun : inner ℝ (u p a b) (nn w) = 0 := u_nn_orth hperp
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial] at hu hn hun
  unfold det2
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  nlinarith [hu, hn, hun]

/-- `o3 x y z = det2 (z - x) (y - x)`. -/
private lemma o3_eq_det2_zx (x y z : P2) :
    E982C.o3 x y z = det2 (z - x) (y - x) := by
  unfold E982C.o3 det2; simp; ring

/-- **S2 algebra.** For three vertices `p X`, `p Y`, `p Z` (no order needed) the orientation value is
`eps` times the S2 expression, `eps = - det (u, nn)`. Hence the concavity inequality of `S2` is exactly
the positivity of `eps * o3 (p X) (p Y) (p Z)`. -/
lemma o3_XYZ_eq (hD : 0 < D p a b) (hw : w ≠ 0)
    (hperp : inner ℝ w (p b - p a) = 0) {X Y Z : Fin N} :
    E982C.o3 (p X) (p Y) (p Z)
      = -det2 (u p a b) (nn w) *
          ((t p a b w Z - t p a b w Y) * (s p a b Y - s p a b X)
            - (t p a b w Y - t p a b w X) * (s p a b Z - s p a b Y)) := by
  have hu : inner ℝ (u p a b) (u p a b) = 1 := u_unit hD
  have hn : inner ℝ (nn w) (nn w) = 1 := nn_unit hw
  have hun : inner ℝ (u p a b) (nn w) = 0 := u_nn_orth hperp
  rw [o3_eq_det2_zx]
  have hX : p X - p a = s p a b X • u p a b + t p a b w X • nn w := vec_decomp X hu hn hun
  have hY : p Y - p a = s p a b Y • u p a b + t p a b w Y • nn w := vec_decomp Y hu hn hun
  have hZ : p Z - p a = s p a b Z • u p a b + t p a b w Z • nn w := vec_decomp Z hu hn hun
  have e1 : p Z - p X = (s p a b Z - s p a b X) • u p a b + (t p a b w Z - t p a b w X) • nn w := by
    rw [show p Z - p X = (p Z - p a) - (p X - p a) from by abel, hZ, hX]; module
  have e2 : p Y - p X = (s p a b Y - s p a b X) • u p a b + (t p a b w Y - t p a b w X) • nn w := by
    rw [show p Y - p X = (p Y - p a) - (p X - p a) from by abel, hY, hX]; module
  rw [e1, e2, det2_frame]
  ring

/-- **S2 algebra, corrected sign.** With `eps = -det2 u nn = ±1` one has
`eps * o3 (p X) (p Y) (p Z) = (tZ - tY)(sY - sX) - (tY - tX)(sZ - sY)`, so the strict concavity
inequality of S2 is exactly `eps * o3 (p X) (p Y) (p Z) < 0` (NOT `> 0`). -/
lemma conc_of_neg (hD : 0 < D p a b) (hw : w ≠ 0)
    (hperp : inner ℝ w (p b - p a) = 0) {X Y Z : Fin N}
    (h : -det2 (u p a b) (nn w) * E982C.o3 (p X) (p Y) (p Z) < 0) :
    (t p a b w Z - t p a b w Y) * (s p a b Y - s p a b X)
      < (t p a b w Y - t p a b w X) * (s p a b Z - s p a b Y) := by
  have heps := neg_det2_sq (p := p) (a := a) (b := b) (w := w) hD hw hperp
  have hh := o3_XYZ_eq (p := p) (a := a) (b := b) (w := w) hD hw hperp (X := X) (Y := Y) (Z := Z)
  have h1 : -det2 (u p a b) (nn w) * E982C.o3 (p X) (p Y) (p Z)
      = (t p a b w Z - t p a b w Y) * (s p a b Y - s p a b X)
        - (t p a b w Y - t p a b w X) * (s p a b Z - s p a b Y) := by
    rw [hh, ← mul_assoc, heps, one_mul]
  rw [h1] at h
  linarith

/-- Convexity gives the orientation sign `+` exactly in cyclic order. -/
lemma cyc_of_pos (hccw : IsCcwConvexPolygon p) {i j k : Fin N}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hpos : 0 < E982C.o3 (p i) (p j) (p k)) :
    E982C.cycP i j k := by
  by_contra h
  exact absurd ((E982C.orient hccw hij hjk hik).2 h) (not_lt.mpr hpos.le)

/-- Convexity gives the orientation sign `-` exactly outside cyclic order. -/
lemma not_cyc_of_neg (hccw : IsCcwConvexPolygon p) {i j k : Fin N}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hneg : E982C.o3 (p i) (p j) (p k) < 0) :
    ¬ E982C.cycP i j k := by
  intro hc
  exact absurd ((E982C.orient hccw hij hjk hik).1 hc) (not_lt.mpr hneg.le)

end S1

end E982Geom

namespace E982Geom

section S1Main

variable {N : ℕ} {p : Fin N → P2} {a b : Fin N} {w : P2} {C : Finset (Fin N)}

/-- **S1.** On one side of the diameter `p a p b`, the component `s` along the diameter is injective. -/
theorem s_inj_of_convex (hp : Function.Injective p) (hab : a ≠ b)
    (hccw : IsCcwConvexPolygon p) (hperp : inner ℝ w (p b - p a) = 0)
    (hne : C.Nonempty) (hside : ∀ j ∈ C, 0 < inner ℝ w (p j - p a))
    (hdia : ∀ i j, dist (p i) (p j) ≤ dist (p a) (p b)) :
    Set.InjOn (fun j => s p a b j) (↑C : Set (Fin N)) := by
  have hD : 0 < D p a b := D_pos hp hab
  have hwne : w ≠ 0 := by
    obtain ⟨j, hj⟩ := hne
    intro h0
    have h1 := hside j hj
    rw [h0] at h1
    simpa using h1
  have hu : inner ℝ (u p a b) (u p a b) = 1 := u_unit hD
  have hn : inner ℝ (nn w) (nn w) = 1 := nn_unit hwne
  have hun : inner ℝ (u p a b) (nn w) = 0 := u_nn_orth hperp
  intro X hX Y hY hsXY
  by_contra hXY
  -- neither side point is an endpoint of the diameter
  have haC : a ∉ C := by
    intro h
    have h1 := hside a h
    simpa using h1
  have hbC : b ∉ C := by
    intro h
    have h1 := hside b h
    rw [hperp] at h1
    exact absurd h1 (lt_irrefl 0)
  have haX : a ≠ X := fun h => haC (h ▸ hX)
  have haY : a ≠ Y := fun h => haC (h ▸ hY)
  have hbX : b ≠ X := fun h => hbC (h ▸ hX)
  have hbY : b ≠ Y := fun h => hbC (h ▸ hY)
  have hs' : s p a b X = s p a b Y := hsXY
  -- with equal `s`, equal `t` would give equal points
  have htne : t p a b w X ≠ t p a b w Y := by
    intro hteq
    have hXu : inner ℝ (u p a b) (p X - p Y) = 0 := by
      have e : p X - p Y = (p X - p a) - (p Y - p a) := by abel
      rw [e, inner_sub_right,
        show inner ℝ (u p a b) (p X - p a) = s p a b X from rfl,
        show inner ℝ (u p a b) (p Y - p a) = s p a b Y from rfl, hs', sub_self]
    have hYn : inner ℝ (nn w) (p X - p Y) = 0 := by
      have e : p X - p Y = (p X - p a) - (p Y - p a) := by abel
      rw [e, inner_sub_right,
        show inner ℝ (nn w) (p X - p a) = t p a b w X from rfl,
        show inner ℝ (nn w) (p Y - p a) = t p a b w Y from rfl, hteq, sub_self]
    have hzero : p X - p Y = 0 := frame_eq_zero hu hn hun hXu hYn
    exact hXY (hp (sub_eq_zero.mp hzero))
  -- the contradiction, symmetric in the two side points
  have key : ∀ (A B : Fin N), A ∈ C → B ∈ C → s p a b A = s p a b B → A ≠ B →
      t p a b w A < t p a b w B → False := by
    intro A B hA hB hsAB hABne hlt
    have haA : a ≠ A := fun h => haC (h ▸ hA)
    have hbA : b ≠ A := fun h => hbC (h ▸ hA)
    have haB : a ≠ B := fun h => haC (h ▸ hB)
    have hbB : b ≠ B := fun h => hbC (h ▸ hB)
    obtain ⟨-, htA, hsA, hsAd, -, -⟩ :=
      coordinate_fields hp hab w hperp A (hside A hA) (hdia a A) (hdia b A)
    have hDt : 0 < D p a b * t p a b w A := by
      have := htA; positivity
    have hpos2 : 0 < s p a b A * (t p a b w B - t p a b w A) := by
      have := hsA; nlinarith
    have hpos3 : 0 < (D p a b - s p a b A) * (t p a b w B - t p a b w A) := by
      have := hsAd; nlinarith
    have v1 := o3_ab_eq (p := p) (a := a) (b := b) (w := w) A hD hwne hperp
    have v2 := o3_aXY_eq (p := p) (a := a) (b := b) (w := w) hD hwne hperp
      (X := A) (Y := B) hsAB
    have v3 := o3_XbY_eq (p := p) (a := a) (b := b) (w := w) hD hwne hperp
      (X := A) (Y := B) hsAB
    have heps := neg_det2_sq (p := p) (a := a) (b := b) (w := w) hD hwne hperp
    have hsq : (-det2 (u p a b) (nn w)) ^ 2 = 1 := by rw [pow_two]; exact heps
    have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
    have haA' : a.val ≠ A.val := fun h => haA (Fin.ext h)
    have hbA' : b.val ≠ A.val := fun h => hbA (Fin.ext h)
    have haB' : a.val ≠ B.val := fun h => haB (Fin.ext h)
    have hbB' : b.val ≠ B.val := fun h => hbB (Fin.ext h)
    have hAB' : A.val ≠ B.val := fun h => hABne (Fin.ext h)
    rcases sq_eq_one_iff.mp hsq with he | he
    · have c1 : E982C.cycP a b A := by
        apply cyc_of_pos (p := p) hccw hab hbA haA
        rw [v1, he]; linarith
      have c2 : E982C.cycP a A B := by
        apply cyc_of_pos (p := p) hccw haA hABne haB
        rw [v2, he]; linarith
      have c3 : E982C.cycP A b B := by
        apply cyc_of_pos (p := p) hccw (Ne.symm hbA) hbB hABne
        rw [v3, he]; linarith
      unfold E982C.cycP at c1 c2 c3
      omega
    · have c1 : ¬ E982C.cycP a b A := by
        apply not_cyc_of_neg (p := p) hccw hab hbA haA
        rw [v1, he]; linarith
      have c2 : ¬ E982C.cycP a A B := by
        apply not_cyc_of_neg (p := p) hccw haA hABne haB
        rw [v2, he]; linarith
      have c3 : ¬ E982C.cycP A b B := by
        apply not_cyc_of_neg (p := p) hccw (Ne.symm hbA) hbB hABne
        rw [v3, he]; linarith
      unfold E982C.cycP at c1 c2 c3
      omega
  rcases lt_or_gt_of_ne htne with hlt | hgt
  · exact key X Y hX hY hs' (fun h => hXY h) hlt
  · exact key Y X hY hX hs'.symm (fun h => hXY h.symm) hgt

end S1Main

end E982Geom

namespace E982Wrap

open E982Geom

/- ## Radii correspondence (the seam)

`E982Forest.Chain` counts squared radii `s j ^ 2 + t j ^ 2` / `(s j - D) ^ 2 + t j ^ 2`; the target
counts the ordinary distances `dist (p a) (p j)` / `dist (p b) (p j)`. The two agree because the
squared radius equals the squared distance (`E982Geom.a_radius_eq`, `b_radius_eq`) and squaring is
injective on `[0, ∞)`. -/

/-- **Radii correspondence.** The cardinalities of the squared-radius sets of the chain equal the
cardinalities of the two distance sets of `C`. -/
theorem radii_correspondence
    {N : ℕ} {p : Fin N → EuclideanSpace ℝ (Fin 2)} {a b : Fin N} {w : EuclideanSpace ℝ (Fin 2)}
    (hp : Function.Injective p) (hab : a ≠ b) (hwne : w ≠ 0)
    (hperp : inner ℝ w (p b - p a) = 0) (C : Finset (Fin N)) :
    (C.image (fun j => E982Geom.s p a b j ^ 2 + E982Geom.t p a b w j ^ 2)).card
        = (C.image (fun j => dist (p a) (p j))).card ∧
      (C.image (fun j => (E982Geom.s p a b j - E982Geom.D p a b) ^ 2
          + E982Geom.t p a b w j ^ 2)).card
        = (C.image (fun j => dist (p b) (p j))).card := by
  have hD : 0 < E982Geom.D p a b := E982Geom.D_pos hp hab
  constructor
  · have h1 : C.image (fun j => E982Geom.s p a b j ^ 2 + E982Geom.t p a b w j ^ 2)
        = C.image (fun j => (dist (p a) (p j)) ^ 2) :=
      Finset.image_congr (fun j _ => (E982Geom.a_radius_eq j hD hwne hperp).symm)
    rw [h1]
    exact E982Forest.Finset.card_image_sq_eq C (fun _ _ => dist_nonneg)
  · have h1 : C.image (fun j => (E982Geom.s p a b j - E982Geom.D p a b) ^ 2
          + E982Geom.t p a b w j ^ 2)
        = C.image (fun j => (dist (p b) (p j)) ^ 2) :=
      Finset.image_congr (fun j _ => (E982Geom.b_radius_eq j hD hwne hperp).symm)
    rw [h1]
    exact E982Forest.Finset.card_image_sq_eq C (fun _ _ => dist_nonneg)

/- ## The wrapper -/

/-- **Pointwise wrapper.** Build a `E982Forest.Chain` on `C` (enumerated increasingly in `s`),
apply the counting lemma `key`, and translate squared radii to distances with
`radii_correspondence`. -/
theorem solve
    (key : ∀ {m : ℕ} {D : ℝ} (c : E982Forest.Chain m D), 1 ≤ m →
      m + 1 ≤ (E982Forest.radiiA c).card + (E982Forest.radiiB c).card)
    {N : ℕ} [NeZero N]
    {p : Fin N → EuclideanSpace ℝ (Fin 2)} {a b : Fin N} {w : EuclideanSpace ℝ (Fin 2)}
    {C : Finset (Fin N)}
    (hp : Function.Injective p) (hab : a ≠ b)
    (hdia : ∀ i j, dist (p i) (p j) ≤ E982Geom.D p a b)
    (hperp : inner ℝ w (p b - p a) = 0)
    (hne : C.Nonempty) (hside : ∀ j ∈ C, 0 < inner ℝ w (p j - p a))
    (hinj : Set.InjOn (fun j => E982Geom.s p a b j) (↑C : Set (Fin N)))
    (hconc : ∀ X ∈ C, ∀ Y ∈ C, ∀ Z ∈ C,
      E982Geom.s p a b X < E982Geom.s p a b Y →
      E982Geom.s p a b Y < E982Geom.s p a b Z →
      (E982Geom.t p a b w Z - E982Geom.t p a b w Y)
          * (E982Geom.s p a b Y - E982Geom.s p a b X)
        < (E982Geom.t p a b w Y - E982Geom.t p a b w X)
          * (E982Geom.s p a b Z - E982Geom.s p a b Y)) :
    C.card < (C.image (fun j => dist (p a) (p j))).card +
      (C.image (fun j => dist (p b) (p j))).card := by
  classical
  have hD : 0 < E982Geom.D p a b := E982Geom.D_pos hp hab
  have hwne : w ≠ 0 := by
    rintro rfl
    obtain ⟨j, hj⟩ := hne
    simpa using hside j hj
  -- the five order-free `Chain` fields, from the coordinate fields
  have hpt : ∀ j ∈ C, 0 < E982Geom.t p a b w j ∧ 0 < E982Geom.s p a b j ∧
      E982Geom.s p a b j < E982Geom.D p a b ∧
      E982Geom.s p a b j ^ 2 + E982Geom.t p a b w j ^ 2 ≤ E982Geom.D p a b ^ 2 ∧
      (E982Geom.s p a b j - E982Geom.D p a b) ^ 2 + E982Geom.t p a b w j ^ 2
        ≤ E982Geom.D p a b ^ 2 := by
    intro j hj
    obtain ⟨_, h2, h3, h4, h5, h6⟩ :=
      E982Geom.coordinate_fields hp hab w hperp j (hside j hj) (hdia a j) (hdia b j)
    exact ⟨h2, h3, h4, h5, h6⟩
  -- enumerate `C` increasingly in `s`: `x ↦ jx x ∈ C`
  let S : Finset ℝ := C.image (fun j => E982Geom.s p a b j)
  have hScard : S.card = C.card :=
    Finset.card_image_of_injOn (s := C) (f := fun j => E982Geom.s p a b j) hinj
  let e : Fin S.card ↪o ℝ := S.orderEmbOfFin rfl
  have hemem : ∀ x : Fin S.card, e x ∈ C.image (fun j => E982Geom.s p a b j) :=
    fun x => Finset.orderEmbOfFin_mem S rfl x
  have hex : ∀ x : Fin S.card, ∃ j ∈ C, E982Geom.s p a b j = e x :=
    fun x => Finset.mem_image.mp (hemem x)
  let jx : Fin S.card → Fin N := fun x => (hex x).choose
  have hjx : ∀ x, jx x ∈ C := fun x => (hex x).choose_spec.1
  have hjxs : ∀ x, E982Geom.s p a b (jx x) = e x := fun x => (hex x).choose_spec.2
  -- every point of `C` occurs in the enumeration
  have hsurj : ∀ j ∈ C, ∃ x : Fin S.card, e x = E982Geom.s p a b j := by
    intro j hj
    have h1 : E982Geom.s p a b j ∈ S := by
      show E982Geom.s p a b j ∈ C.image (fun j => E982Geom.s p a b j)
      exact Finset.mem_image_of_mem _ hj
    have h2 : S = Finset.univ.image e := (Finset.image_orderEmbOfFin_univ S rfl).symm
    rw [h2] at h1
    obtain ⟨x, -, hx⟩ := Finset.mem_image.mp h1
    exact ⟨x, hx⟩
  -- the chain
  let c : E982Forest.Chain S.card (E982Geom.D p a b) :=
    { s := fun x => E982Geom.s p a b (jx x)
      t := fun x => E982Geom.t p a b w (jx x)
      Dpos := hD
      tpos := fun x => (hpt (jx x) (hjx x)).1
      spos := fun x => (hpt (jx x) (hjx x)).2.1
      sltD := fun x => (hpt (jx x) (hjx x)).2.2.1
      lens_a := fun x => (hpt (jx x) (hjx x)).2.2.2.1
      lens_b := fun x => (hpt (jx x) (hjx x)).2.2.2.2
      sord := fun x y hxy => by
        show E982Geom.s p a b (jx x) < E982Geom.s p a b (jx y)
        rw [hjxs x, hjxs y]
        exact e.strictMono hxy
      conc := fun x y z hxy hyz => by
        show (E982Geom.t p a b w (jx z) - E982Geom.t p a b w (jx y))
            * (E982Geom.s p a b (jx y) - E982Geom.s p a b (jx x))
          < (E982Geom.t p a b w (jx y) - E982Geom.t p a b w (jx x))
            * (E982Geom.s p a b (jx z) - E982Geom.s p a b (jx y))
        exact hconc (jx x) (hjx x) (jx y) (hjx y) (jx z) (hjx z)
          (by rw [hjxs x, hjxs y]; exact e.strictMono hxy)
          (by rw [hjxs y, hjxs z]; exact e.strictMono hyz) }
  have hCpos : 0 < C.card := Finset.card_pos.mpr hne
  have hm : 1 ≤ S.card := by rw [hScard]; omega
  have hkey : S.card + 1 ≤ (E982Forest.radiiA c).card + (E982Forest.radiiB c).card := key c hm
  -- univ-image (under the `s`-enumeration) = `C`-image, for both squared radii
  have hU : ∀ G : Fin N → ℝ,
      Finset.univ.image (fun x : Fin S.card => G (jx x)) = C.image G := by
    intro G
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨jx x, hjx x, hx⟩
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨x, hx⟩ := hsurj j hj
      refine ⟨x, ?_⟩
      have hsx : E982Geom.s p a b (jx x) = E982Geom.s p a b j := by rw [hjxs x, hx]
      rw [hinj (hjx x) hj hsx]
  have hA : E982Forest.radiiA c
      = C.image (fun j => E982Geom.s p a b j ^ 2 + E982Geom.t p a b w j ^ 2) := by
    rw [E982Forest.radiiA]
    exact hU (fun j => E982Geom.s p a b j ^ 2 + E982Geom.t p a b w j ^ 2)
  have hB : E982Forest.radiiB c
      = C.image (fun j => (E982Geom.s p a b j - E982Geom.D p a b) ^ 2
          + E982Geom.t p a b w j ^ 2) := by
    rw [E982Forest.radiiB]
    exact hU (fun j => (E982Geom.s p a b j - E982Geom.D p a b) ^ 2
      + E982Geom.t p a b w j ^ 2)
  obtain ⟨hAcorr, hBcorr⟩ := radii_correspondence hp hab hwne hperp C
  rw [hA, hB, hAcorr, hBcorr, hScard] at hkey
  omega

/-- **Wrapper for `Erdos982.erdos_982.R1.H2.R2.H1`.** `s_inj` is S1 (`s` injective on `C`),
`conc` is S2 (strict concavity over `s` on `C`), both with the stated signatures; `key` is
`E982Forest.Chain.card_le`. -/
theorem H1_of_chain
    (key : ∀ {m : ℕ} {D : ℝ} (c : E982Forest.Chain m D), 1 ≤ m →
      m + 1 ≤ (E982Forest.radiiA c).card + (E982Forest.radiiB c).card)
    (s_inj : ∀ {N : ℕ} {p : Fin N → EuclideanSpace ℝ (Fin 2)} {a b : Fin N}
      {w : EuclideanSpace ℝ (Fin 2)} {C : Finset (Fin N)},
      Function.Injective p → a ≠ b → EuclideanGeometry.IsCcwConvexPolygon p →
      inner ℝ w (p b - p a) = 0 → C.Nonempty →
      (∀ j ∈ C, 0 < inner ℝ w (p j - p a)) →
      (∀ i j, dist (p i) (p j) ≤ dist (p a) (p b)) →
      Set.InjOn (fun j => E982Geom.s p a b j) (↑C : Set (Fin N)))
    (conc : ∀ {N : ℕ} {p : Fin N → EuclideanSpace ℝ (Fin 2)} {a b : Fin N}
      {w : EuclideanSpace ℝ (Fin 2)} {C : Finset (Fin N)},
      Function.Injective p → a ≠ b → EuclideanGeometry.IsCcwConvexPolygon p →
      inner ℝ w (p b - p a) = 0 → C.Nonempty →
      (∀ j ∈ C, 0 < inner ℝ w (p j - p a)) →
      (∀ i j, dist (p i) (p j) ≤ dist (p a) (p b)) →
      ∀ {X Y Z : Fin N}, X ∈ C → Y ∈ C → Z ∈ C →
      E982Geom.s p a b X < E982Geom.s p a b Y →
      E982Geom.s p a b Y < E982Geom.s p a b Z →
      (E982Geom.t p a b w Z - E982Geom.t p a b w Y)
          * (E982Geom.s p a b Y - E982Geom.s p a b X)
        < (E982Geom.t p a b w Y - E982Geom.t p a b w X)
          * (E982Geom.s p a b Z - E982Geom.s p a b Y)) :
    OMA.R_Erdos982_erdos_982_R1_H2_R2.H1 := by
  intro N _ p hp hccw a b hab hdia w C hperp hne hside
  exact solve key hp hab hdia hperp hne hside
    (s_inj hp hab hccw hperp hne hside hdia)
    (fun X hX Y hY Z hZ hXY hYZ => conc hp hab hccw hperp hne hside hdia hX hY hZ hXY hYZ)

end E982Wrap


/-!
Copyright: open-math-agents swarm.

# Erdos 982 / R1 / H2 / R2 / H1 — step S2 (strict concavity of the vertex arc)

Self-contained, complete proof (no placeholder, no new axiom) of step S2 of
`proofs/Erdos982.erdos_982.R1.H2.R2.H1.lean`, by the **extreme-point (supporting-line) route**:

* If the conclusion fails then, in the orthonormal frame `(u, nn)` attached to the diameter
  `p a p b`, the point `p Y` is a convex combination
  `p Y = A • p a + B • p b + C • p X + Dd • p Z` with all coefficients `≥ 0` and total `1`
  (explicit formulas in `mem_conv_of_below`: `λ = t Y / tP`, `β = s Y / D`, `μ = (s Y - s X)/(s Z - s X)`).
* But `p Y` is an extreme point of the vertex set: for the cyclic successor `jj` of `Y`, every
  other vertex `p i` lies strictly on one side of the line through `p Y` and `p jj`
  (`cr3_edge_pos`: `0 < cr3 (p Y) (p jj) (p i)`, from `IsCcwConvexPolygon` plus pure index
  arithmetic).  The affine functional `φ z = det2 (p jj - p Y) (z - p Y)` therefore satisfies
  `φ (p i) ≤ 0` for all vertices, with equality only at `p Y` and `p jj`.  Evaluating on the
  convex combination gives `0 = ∑ c_i φ (p i)`, so every coefficient but (possibly) one vanishes
  and `p Y = p jj`, contradicting injectivity.

-/


open scoped EuclideanGeometry
open EuclideanGeometry


namespace E982S2

/-- The Euclidean plane, written out (the reduction's `ℝ²`). -/
abbrev P2 := EuclideanSpace ℝ (Fin 2)

/- ## 0. Orientation determinants

`E982C.o3` is `private` in the reductions file, so we restate it verbatim here.  The two are
definitionally equal (same body), which is what lets the `:= E982C...` ascriptions below feed
`E982C.o3_of_ccw` / `E982C.o3_rotate` / `E982C.o3_swap` directly into statements about `cr3`. -/

/-- The orientation determinant of the reduction (`E982C.o3`). -/
noncomputable def cr3 (a b c : P2) : ℝ :=
  (a 0 - b 0) * (c 1 - b 1) - (a 1 - b 1) * (c 0 - b 0)

/-- Determinant of two vectors. -/
noncomputable def det2 (x y : P2) : ℝ := x 0 * y 1 - x 1 * y 0

lemma cr3_rotate (a b c : P2) : cr3 b c a = cr3 a b c := E982C.o3_rotate a b c

lemma cr3_swap (a b c : P2) : cr3 a c b = -cr3 a b c := E982C.o3_swap a b c

lemma cr3_eq_det2 (a b c : P2) : cr3 a b c = det2 (a - b) (c - b) := by
  unfold cr3 det2; simp <;> ring

/-- `φ z = det2 (b - a) (z - a) = - cr3 a b z`: the bridge from the supporting line at `p a`
through `p b` to the orientation determinant. -/
lemma det2_bridge (a b z : P2) : det2 (b - a) (z - a) = -cr3 a b z := by
  unfold cr3 det2; simp <;> ring

lemma det2_self (x : P2) : det2 x x = 0 := by unfold det2; ring

lemma det2_zero_right (x : P2) : det2 x 0 = 0 := by unfold det2; simp

lemma det2_add_right (x y₁ y₂ : P2) : det2 x (y₁ + y₂) = det2 x y₁ + det2 x y₂ := by
  unfold det2; simp <;> ring

lemma det2_smul_right (c : ℝ) (x y : P2) : det2 x (c • y) = c * det2 x y := by
  unfold det2; simp <;> ring

/- ## 1. The orthonormal diameter frame (restated from `E982Geom`) -/

variable {N : ℕ} {p : Fin N → P2} {a b : Fin N} {w : P2}

/-- Length of the diameter `p a p b`. -/
noncomputable def D (p : Fin N → P2) (a b : Fin N) : ℝ := dist (p a) (p b)

/-- Unit vector along the diameter, pointing from `p a` to `p b`. -/
noncomputable def u (p : Fin N → P2) (a b : Fin N) : P2 := (D p a b)⁻¹ • (p b - p a)

/-- Unit normal to the diameter, pointing to the side of the polygon that `C` lives on. -/
noncomputable def nn (w : P2) : P2 := ‖w‖⁻¹ • w

/-- x-coordinate: the projection of `p j` on the diameter direction, measured from `p a`. -/
noncomputable def s (p : Fin N → P2) (a b : Fin N) (j : Fin N) : ℝ :=
  inner ℝ (u p a b) (p j - p a)

/-- y-coordinate: the (positive) distance of `p j` from the diameter line. -/
noncomputable def t (p : Fin N → P2) (a b : Fin N) (w : P2) (j : Fin N) : ℝ :=
  inner ℝ (nn w) (p j - p a)

lemma D_eq_norm : D p a b = ‖p b - p a‖ := by
  rw [D, dist_eq_norm, norm_sub_rev]

lemma D_pos (hp : Function.Injective p) (hab : a ≠ b) : 0 < D p a b := by
  rw [D, dist_pos]
  exact fun h => hab (hp h)

lemma diam_smul (hD : 0 < D p a b) : D p a b • u p a b = p b - p a := by
  rw [u, smul_inv_smul₀ hD.ne']

lemma u_unit (hD : 0 < D p a b) : inner ℝ (u p a b) (u p a b) = 1 := by
  have hnorm : inner ℝ (p b - p a) (p b - p a) = D p a b ^ 2 := by
    rw [real_inner_self_eq_norm_sq, ← D_eq_norm]
  rw [u, real_inner_smul_left, real_inner_smul_right, hnorm]
  field_simp

lemma nn_unit (hw : w ≠ 0) : inner ℝ (nn w) (nn w) = 1 := by
  have hnorm : inner ℝ w w = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
  have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  rw [nn, real_inner_smul_left, real_inner_smul_right, hnorm]
  field_simp

lemma u_nn_orth (hperp : inner ℝ w (p b - p a) = 0) : inner ℝ (u p a b) (nn w) = 0 := by
  rw [u, nn, real_inner_smul_left, real_inner_smul_right,
    show inner ℝ (p b - p a) w = 0 by rw [real_inner_comm]; exact hperp]
  ring

lemma t_pos (hw : 0 < ‖w‖) (hside : 0 < inner ℝ w (p j - p a)) : 0 < t p a b w j := by
  rw [t, nn, real_inner_smul_left]
  exact mul_pos (inv_pos.mpr hw) hside

lemma t_self_a : t p a b w a = 0 := by rw [t]; simp

lemma t_self_b (hperp : inner ℝ w (p b - p a) = 0) : t p a b w b = 0 := by
  rw [t, nn, real_inner_smul_left, hperp]; ring

/-- In the Euclidean plane two orthonormal vectors satisfy the Pythagorean identity. -/
lemma decomp_sq (u nn v : P2) (hu : inner ℝ u u = 1) (hn : inner ℝ nn nn = 1)
    (hun : inner ℝ u nn = 0) :
    ‖v‖ ^ 2 = (inner ℝ u v) ^ 2 + (inner ℝ nn v) ^ 2 := by
  have hnorm : ‖v‖ ^ 2 = inner ℝ v v := (real_inner_self_eq_norm_sq v).symm
  rw [hnorm]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial] at hu hn hun ⊢
  have hid : (u.ofLp 0 * nn.ofLp 1 - u.ofLp 1 * nn.ofLp 0) ^ 2 *
        (v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2)
      = (u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1) ^ 2 * (nn.ofLp 0 ^ 2 + nn.ofLp 1 ^ 2)
        + (nn.ofLp 0 * v.ofLp 0 + nn.ofLp 1 * v.ofLp 1) ^ 2 * (u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2)
        - 2 * (u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1) *
            (nn.ofLp 0 * v.ofLp 0 + nn.ofLp 1 * v.ofLp 1) *
            (u.ofLp 0 * nn.ofLp 0 + u.ofLp 1 * nn.ofLp 1) := by
    ring
  have hD : (u.ofLp 0 * nn.ofLp 1 - u.ofLp 1 * nn.ofLp 0) ^ 2 = 1 := by
    nlinarith [hu, hn, hun]
  have h1 : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 = 1 := by linarith [hu]
  have h2 : nn.ofLp 0 ^ 2 + nn.ofLp 1 ^ 2 = 1 := by linarith [hn]
  have h3 : u.ofLp 0 * nn.ofLp 0 + u.ofLp 1 * nn.ofLp 1 = 0 := by linarith [hun]
  rw [hD, one_mul, h1, h2, h3] at hid
  linarith [hid]

/-- Two orthonormal vectors of the plane detect the zero vector. -/
lemma frame_eq_zero {u nn v : P2} (hu : inner ℝ u u = 1) (hn : inner ℝ nn nn = 1)
    (hun : inner ℝ u nn = 0) (h1 : inner ℝ u v = 0) (h2 : inner ℝ nn v = 0) : v = 0 := by
  have h := decomp_sq u nn v hu hn hun
  rw [h1, h2] at h
  have h0 : ‖v‖ ^ 2 = 0 := by simpa using h
  have hz : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
  exact norm_eq_zero.mp hz

/-- The coordinate decomposition `p j = p a + s j • u + t j • nn`, as a vector identity. -/
lemma vec_decomp (j : Fin N) (hu : inner ℝ (u p a b) (u p a b) = 1)
    (hn : inner ℝ (nn w) (nn w) = 1) (hun : inner ℝ (u p a b) (nn w) = 0) :
    p j - p a = s p a b j • u p a b + t p a b w j • nn w := by
  have h1 : inner ℝ (u p a b) (p j - p a - (s p a b j • u p a b + t p a b w j • nn w)) = 0 := by
    rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, hu, hun]
    have : inner ℝ (u p a b) (p j - p a) = s p a b j := rfl
    rw [this]; ring
  have h2 : inner ℝ (nn w) (p j - p a - (s p a b j • u p a b + t p a b w j • nn w)) = 0 := by
    rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      show inner ℝ (nn w) (u p a b) = 0 by rw [real_inner_comm]; exact hun, hn]
    have : inner ℝ (nn w) (p j - p a) = t p a b w j := rfl
    rw [this]; ring
  exact sub_eq_zero.mp (frame_eq_zero hu hn hun h1 h2)

/-- The lens inequality `dist (p a) (p j) ≤ D` in coordinates. -/
lemma lens_a (j : Fin N) (hD : 0 < D p a b) (hw : w ≠ 0)
    (hperp : inner ℝ w (p b - p a) = 0) (hdia : dist (p a) (p j) ≤ D p a b) :
    s p a b j ^ 2 + t p a b w j ^ 2 ≤ D p a b ^ 2 := by
  have h := decomp_sq (u p a b) (nn w) (p j - p a) (u_unit hD) (nn_unit hw) (u_nn_orth hperp)
  have e1 : inner ℝ (u p a b) (p j - p a) = s p a b j := rfl
  have e2 : inner ℝ (nn w) (p j - p a) = t p a b w j := rfl
  have e3 : ‖p j - p a‖ = dist (p a) (p j) := by rw [dist_eq_norm, norm_sub_rev]
  rw [e1, e2] at h
  rw [← h, e3]
  nlinarith [hdia, dist_nonneg (x := p a) (y := p j), le_of_lt hD]

/-- `0 < s j < D` from the two lens inequalities and `t j > 0`. -/
lemma s_bounds (j : Fin N) (hD : 0 < D p a b) (hw : 0 < ‖w‖)
    (hperp : inner ℝ w (p b - p a) = 0) (hside : 0 < inner ℝ w (p j - p a))
    (hdia_a : dist (p a) (p j) ≤ D p a b) (hdia_b : dist (p b) (p j) ≤ D p a b) :
    0 < s p a b j ∧ s p a b j < D p a b := by
  have hwne : w ≠ 0 := norm_pos_iff.mp hw
  have ht : 0 < t p a b w j := t_pos hw hside
  have h1 := lens_a j hD hwne hperp hdia_a
  have h2 : (s p a b j - D p a b) ^ 2 + t p a b w j ^ 2 ≤ D p a b ^ 2 := by
    have h := decomp_sq (u p a b) (nn w) (p j - p b) (u_unit hD) (nn_unit hwne) (u_nn_orth hperp)
    have hsplit : p j - p b = (p j - p a) - (p b - p a) := by abel
    have hs : inner ℝ (u p a b) (p j - p b) = s p a b j - D p a b := by
      rw [hsplit, inner_sub_right, ← diam_smul hD, real_inner_smul_right, u_unit hD, s]
      ring
    have ht' : inner ℝ (nn w) (p j - p b) = t p a b w j := by
      rw [hsplit, inner_sub_right, ← diam_smul hD, real_inner_smul_right,
        show inner ℝ (nn w) (u p a b) = 0 by rw [real_inner_comm]; exact u_nn_orth hperp, t]
      ring
    have e3 : ‖p j - p b‖ = dist (p b) (p j) := by rw [dist_eq_norm, norm_sub_rev]
    rw [hs, ht'] at h
    rw [← h, e3]
    nlinarith [hdia_b, dist_nonneg (x := p b) (y := p j), le_of_lt hD]
  constructor <;> nlinarith [h1, h2, ht]

/- ## 2. The cyclic successor, and "every other vertex is strictly on one side of it" -/

/-- The cyclic successor `j + 1 (mod N)` of a vertex index. -/
noncomputable def nx (v : Fin N) : Fin N := ⟨(v.val + 1) % N, Nat.mod_lt _ v.pos⟩

lemma nx_val (v : Fin N) (hv : v.val + 1 < N) : (nx v).val = v.val + 1 := by
  unfold nx; simp [Nat.mod_eq_of_lt hv]

lemma nx_val_last (v : Fin N) (hv : ¬ v.val + 1 < N) : (nx v).val = 0 := by
  have h1 : v.val + 1 ≤ N := by have := v.isLt; omega
  have h2 : v.val + 1 = N := by omega
  unfold nx; simp [h2]

lemma nx_ne (hN : 2 ≤ N) (v : Fin N) : nx v ≠ v := by
  intro h
  have hvv : (nx v).val = v.val := congrArg Fin.val h
  rcases Nat.lt_or_ge (v.val + 1) N with hcase | hcase
  · rw [nx_val v hcase] at hvv; omega
  · rw [nx_val_last v (by omega)] at hvv; omega

/-- **Every other vertex is strictly on one side of the edge `(p v, p (nx v))`.**
For `x ∉ {v, nx v}` the orientation of the triple `(p v, p (nx v), p x)` is positive.  This is the
"which side of the edge line" fact; it is free from `IsCcwConvexPolygon` by index arithmetic. -/
lemma cr3_edge_pos (hccw : IsCcwConvexPolygon p) {v x : Fin N} (hx1 : x ≠ v) (hx2 : x ≠ nx v) :
    0 < cr3 (p v) (p (nx v)) (p x) := by
  have ccw3 : ∀ {i j k : Fin N}, i < j → j < k → 0 < cr3 (p i) (p j) (p k) :=
    fun {i j k} h1 h2 => E982C.o3_of_ccw (p := p) hccw h1 h2
  set jj := nx v with hjj
  by_cases hcase : v.val + 1 < N
  · have hjjval : jj.val = v.val + 1 := nx_val v hcase
    have hxne : x.val ≠ v.val := fun h => hx1 (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hxne with h | h
    · -- `x < v < jj`: rotate the increasing triple `(x, v, jj)`
      have hlt1 : x < v := h
      have hlt2 : v < jj := by show v.val < jj.val; rw [hjjval]; omega
      have hp : 0 < cr3 (p x) (p v) (p jj) := ccw3 hlt1 hlt2
      rw [cr3_rotate (p x) (p v) (p jj)]
      exact hp
    · -- `v < jj < x`: the increasing triple itself
      have hlt1 : v < jj := by show v.val < jj.val; rw [hjjval]; omega
      have hlt2 : jj < x := by show jj.val < x.val; rw [hjjval]; omega
      exact ccw3 hlt1 hlt2
  · -- wrap-around: `jj = 0`, `v = N - 1`, `0 < x < N - 1`
    have hjjval : jj.val = 0 := nx_val_last v hcase
    have hvlt := v.isLt
    have hvle : N ≤ v.val + 1 := Nat.le_of_not_lt hcase
    have hvval : v.val = N - 1 := by omega
    have hx0 : x.val ≠ 0 := fun h => hx2 (Fin.ext (by rw [hjjval]; exact h))
    have hxlt : x.val < N - 1 := by
      have hxne : x.val ≠ N - 1 := fun h => hx1 (Fin.ext (by rw [hvval, h]))
      have := x.isLt; omega
    have hjjx : jj < x := by show jj.val < x.val; rw [hjjval]; omega
    have hxv : x < v := by show x.val < v.val; rw [hvval]; omega
    have hp : 0 < cr3 (p jj) (p x) (p v) := ccw3 hjjx hxv
    rw [← cr3_rotate (p v) (p jj) (p x)]
    exact hp

/- ## 3. `p Y` inside the quadrilateral `p a p b p X p Z` when it lies below the chord -/

/-- **The convex-combination identity.**  If `s X < s Y < s Z`, `0 < t Y`, `tP > 0` is the height
of the chord `p X p Z` above `s Y`, and `t Y ≤ tP` (`p Y` below the chord), then `p Y` is a convex
combination of `p a, p b, p X, p Z` with nonnegative coefficients summing to one. -/
lemma mem_conv_of_below (hD : 0 < D p a b) (hw : w ≠ 0)
    (hperp : inner ℝ w (p b - p a) = 0)
    (hXY : s p a b X < s p a b Y) (hYZ : s p a b Y < s p a b Z)
    (hYb : 0 < s p a b Y) (hYbD : s p a b Y < D p a b) (htY : 0 < t p a b w Y)
    (tP : ℝ) (htP : 0 < tP)
    (hchord : (s p a b Z - s p a b X) * tP
      = (s p a b Z - s p a b Y) * t p a b w X + (s p a b Y - s p a b X) * t p a b w Z)
    (hbelow : t p a b w Y ≤ tP) :
    ∃ A B Cc Dd : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ Cc ∧ 0 ≤ Dd ∧ A + B + Cc + Dd = 1 ∧
      p Y = A • p a + B • p b + Cc • p X + Dd • p Z := by
  classical
  have hdpos : 0 < s p a b Z - s p a b X := by linarith
  have hdne : s p a b Z - s p a b X ≠ 0 := hdpos.ne'
  have hDne : D p a b ≠ 0 := hD.ne'
  have htPne : tP ≠ 0 := htP.ne'
  set lam := t p a b w Y / tP with hlam
  have hlam0 : 0 < lam := by rw [hlam]; exact div_pos htY htP
  have hlam1 : lam ≤ 1 := by rw [hlam, div_le_one htP]; exact hbelow
  set mu := (s p a b Y - s p a b X) / (s p a b Z - s p a b X) with hmu
  have hmu0 : 0 < mu := by rw [hmu]; exact div_pos (by linarith) hdpos
  have hmu1 : mu < 1 := by rw [hmu, div_lt_one hdpos]; linarith
  set beta := s p a b Y / D p a b with hbeta
  have hbeta0 : 0 ≤ beta := le_of_lt (by rw [hbeta]; exact div_pos hYb hD)
  have hbeta1 : beta < 1 := by rw [hbeta, div_lt_one hD]; exact hYbD
  have hsmu : (1 - mu) * s p a b X + mu * s p a b Z = s p a b Y := by
    rw [hmu]; field_simp; ring
  have htmu' : (1 - mu) * t p a b w X + mu * t p a b w Z
      = ((s p a b Z - s p a b Y) * t p a b w X + (s p a b Y - s p a b X) * t p a b w Z)
        / (s p a b Z - s p a b X) := by
    rw [hmu]; field_simp; ring
  have htmu : (1 - mu) * t p a b w X + mu * t p a b w Z = tP := by
    rw [htmu', ← hchord]
    field_simp
  have hbetaD : beta * D p a b = s p a b Y := by rw [hbeta]; field_simp
  have hlamtP : lam * tP = t p a b w Y := by rw [hlam]; field_simp
  set A := (1 - lam) * (1 - beta) with hAdef
  set B := (1 - lam) * beta with hBdef
  set Cc := lam * (1 - mu) with hCdef
  set Dd := lam * mu with hDdef
  have hA0 : 0 ≤ A := by rw [hAdef]; nlinarith
  have hB0 : 0 ≤ B := by rw [hBdef]; nlinarith
  have hC0 : 0 ≤ Cc := by rw [hCdef]; nlinarith
  have hD0 : 0 ≤ Dd := by rw [hDdef]; nlinarith
  have hsum : A + B + Cc + Dd = 1 := by rw [hAdef, hBdef, hCdef, hDdef]; ring
  refine ⟨A, B, Cc, Dd, hA0, hB0, hC0, hD0, hsum, ?_⟩
  -- the vector identity
  have hu := u_unit (p := p) (a := a) (b := b) hD
  have hn := nn_unit (w := w) hw
  have hun := u_nn_orth (p := p) (a := a) (b := b) (w := w) hperp
  have hY := vec_decomp (p := p) (a := a) (b := b) (w := w) (j := Y) hu hn hun
  have hK : A • p a + B • p b + Cc • p X + Dd • p Z - p a
      = s p a b Y • u p a b + t p a b w Y • nn w := by
    have hvec : A • p a + B • p b + Cc • p X + Dd • p Z - p a
        = B • (p b - p a) + Cc • (p X - p a) + Dd • (p Z - p a) := by
      have hm : B • (p b - p a) + Cc • (p X - p a) + Dd • (p Z - p a)
          = A • p a + B • p b + Cc • p X + Dd • p Z - (A + B + Cc + Dd) • p a := by
        module
      rw [hm, hsum, one_smul]
    rw [hvec, ← diam_smul (p := p) (a := a) (b := b) hD,
      vec_decomp (p := p) (a := a) (b := b) (w := w) (j := X) hu hn hun,
      vec_decomp (p := p) (a := a) (b := b) (w := w) (j := Z) hu hn hun]
    have e : B • (D p a b • u p a b)
        + Cc • (s p a b X • u p a b + t p a b w X • nn w)
        + Dd • (s p a b Z • u p a b + t p a b w Z • nn w)
        = (B * D p a b + Cc * s p a b X + Dd * s p a b Z) • u p a b
          + (Cc * t p a b w X + Dd * t p a b w Z) • nn w := by
      simp only [smul_add, smul_smul]; module
    rw [e]
    have e1 : B * D p a b + Cc * s p a b X + Dd * s p a b Z = s p a b Y := by
      have h1 : B * D p a b = (1 - lam) * s p a b Y := by
        rw [hBdef]
        have hh : ((1 - lam) * beta) * D p a b = (1 - lam) * (beta * D p a b) := by ring
        rw [hh, hbetaD]
      have h2 : Cc * s p a b X + Dd * s p a b Z = lam * s p a b Y := by
        rw [hCdef, hDdef]
        have hh : lam * (1 - mu) * s p a b X + lam * mu * s p a b Z
            = lam * ((1 - mu) * s p a b X + mu * s p a b Z) := by ring
        rw [hh, hsmu]
      linarith [h1, h2]
    have e2 : Cc * t p a b w X + Dd * t p a b w Z = t p a b w Y := by
      rw [hCdef, hDdef]
      have hh : lam * (1 - mu) * t p a b w X + lam * mu * t p a b w Z
          = lam * ((1 - mu) * t p a b w X + mu * t p a b w Z) := by ring
      rw [hh, htmu, hlamtP]
    rw [e1, e2]
  have hsub : A • p a + B • p b + Cc • p X + Dd • p Z - p a = p Y - p a := hK.trans hY.symm
  have hcancel := congrArg (· + p a) hsub
  simp only [sub_add_cancel] at hcancel
  exact hcancel.symm


/- ## 4. Main theorem: S2 (strict concavity of the vertex arc over the diameter) -/

set_option maxHeartbeats 1000000 in
/-- **S2.**  For three vertices `p X, p Y, p Z` on one side of the diameter `p a p b`, ordered by
their `s`-coordinate, the vertex arc is strictly concave: the secant between `p X` and `p Z` lies
strictly above `p Y`.  Statement identical (modulo `E982S2.` versus `E982Geom.` prefixes) to the
`conc` slot of `E982Wrap.H1_of_chain`. -/
theorem s2_conc
    (hp : Function.Injective p) (hab : a ≠ b) (hccw : IsCcwConvexPolygon p)
    (hperp : inner ℝ w (p b - p a) = 0) (hne : (Finset.univ : Finset (Fin N)).Nonempty)
    (hside : 0 < inner ℝ w (p Y - p a))
    (hXY : s p a b X < s p a b Y) (hYZ : s p a b Y < s p a b Z)
    (hdia : ∀ i j, dist (p i) (p j) ≤ dist (p a) (p b)) :
    (t p a b w Z - t p a b w Y) * (s p a b Y - s p a b X)
      < (t p a b w Y - t p a b w X) * (s p a b Z - s p a b Y) := by
  classical
  have hD := D_pos (p := p) hp hab
  have hwne : w ≠ 0 := by rintro rfl; simp at hside
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hwne
  have htY : 0 < t p a b w Y := t_pos hwpos hside
  obtain ⟨hsY0, hsYD⟩ := s_bounds (p := p) (a := a) (b := b) (w := w) (j := Y) hD hwpos hperp
    hside (hdia a Y) (hdia b Y)
  have hsZX : 0 < s p a b Z - s p a b X := by linarith
  have hdne : s p a b Z - s p a b X ≠ 0 := hsZX.ne'
  have hYZne : Y ≠ Z := by intro h; rw [h] at hYZ; exact absurd hYZ (lt_irrefl _)
  have hN2 : 2 ≤ N := by
    have h1 : ({Y, Z} : Finset (Fin N)).card = 2 := Finset.card_pair hYZne
    have h2 : ({Y, Z} : Finset (Fin N)).card ≤ N := by
      simpa using Finset.card_le_univ ({Y, Z} : Finset (Fin N))
    omega
  -- the height of the chord `p X p Z` above `s Y`
  set tP := ((s p a b Z - s p a b Y) * t p a b w X + (s p a b Y - s p a b X) * t p a b w Z)
    / (s p a b Z - s p a b X) with htP
  have hchord : (s p a b Z - s p a b X) * tP
      = (s p a b Z - s p a b Y) * t p a b w X + (s p a b Y - s p a b X) * t p a b w Z := by
    rw [htP]; field_simp
  -- the goal is `tP < t Y`: the difference of the two sides of the goal is `(tP - t Y)(s Z - s X)`
  have hident : (t p a b w Z - t p a b w Y) * (s p a b Y - s p a b X)
      - (t p a b w Y - t p a b w X) * (s p a b Z - s p a b Y)
      = (tP - t p a b w Y) * (s p a b Z - s p a b X) := by
    rw [htP]; field_simp; ring
  by_contra hcon
  push Not at hcon
  have hbelow : t p a b w Y ≤ tP := by
    by_contra h2
    push Not at h2
    have : (tP - t p a b w Y) * (s p a b Z - s p a b X) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) hsZX
    linarith [hident, hcon]
  -- distinctness of `Y` from the four points of the quadrilateral
  have hYa : Y ≠ a := by
    intro h; rw [h, t_self_a] at htY; exact absurd htY (lt_irrefl 0)
  have hYb : Y ≠ b := by
    intro h; rw [h, t_self_b hperp] at htY; exact absurd htY (lt_irrefl 0)
  have hYX : Y ≠ X := by intro h; rw [h] at hXY; exact absurd hXY (lt_irrefl _)
  have hYneZ : Y ≠ Z := hYZne
  have _ := hne
  -- **Step 1**: `p Y` is a convex combination of `p a, p b, p X, p Z`
  have htPpos : 0 < tP := lt_of_lt_of_le htY hbelow
  obtain ⟨A, B, Cc, Dd, hA, hB, hC, hDd, hsum, hcomb⟩ :=
    mem_conv_of_below (p := p) (a := a) (b := b) (w := w) hD hwne hperp hXY hYZ hsY0 hsYD htY
      tP htPpos hchord hbelow
  -- **Step 2**: the supporting line of the vertex `p Y` kills that combination
  set jj := nx Y with hjj
  have hjjY : nx Y ≠ Y := nx_ne hN2 Y
  set η := p jj - p Y with hη
  set φ : P2 → ℝ := fun z => det2 η (z - p Y) with hφ
  have hφY : φ (p Y) = 0 := by
    show det2 η (p Y - p Y) = 0
    rw [sub_self, det2_zero_right]
  have hφjj : φ (p jj) = 0 := by
    show det2 η (p jj - p Y) = 0
    rw [← hη, det2_self]
  -- every other vertex is strictly on the other side
  have key : ∀ ⦃i : Fin N⦄, i ≠ Y → i ≠ jj → φ (p i) < 0 := by
    intro i hi1 hi2
    have hpos := cr3_edge_pos (p := p) (hccw := hccw) (v := Y) (x := i) hi1 hi2
    have hval : φ (p i) = -cr3 (p Y) (p jj) (p i) := by
      show det2 η (p i - p Y) = -cr3 (p Y) (p jj) (p i)
      rw [hη]
      exact det2_bridge (p Y) (p jj) (p i)
    rw [hval]; linarith
  -- affineness of `φ` on the convex combination
  have eY : A * φ (p a) + B * φ (p b) + Cc * φ (p X) + Dd * φ (p Z) = 0 := by
    show A * det2 η (p a - p Y) + B * det2 η (p b - p Y) + Cc * det2 η (p X - p Y)
      + Dd * det2 η (p Z - p Y) = 0
    have hvec : A • (p a - p Y) + B • (p b - p Y) + Cc • (p X - p Y) + Dd • (p Z - p Y)
        = p Y - p Y := by
      have hm : A • (p a - p Y) + B • (p b - p Y) + Cc • (p X - p Y) + Dd • (p Z - p Y)
          = A • p a + B • p b + Cc • p X + Dd • p Z - (A + B + Cc + Dd) • p Y := by module
      rw [hm, hsum, one_smul, ← hcomb, sub_self]
    have hbil : A * det2 η (p a - p Y) + B * det2 η (p b - p Y) + Cc * det2 η (p X - p Y)
        + Dd * det2 η (p Z - p Y)
        = det2 η (A • (p a - p Y) + B • (p b - p Y) + Cc • (p X - p Y) + Dd • (p Z - p Y)) := by
      rw [det2_add_right, det2_add_right, det2_add_right, det2_smul_right, det2_smul_right,
        det2_smul_right, det2_smul_right]
      try ring
    rw [hbil, hvec, sub_self, det2_zero_right]
  -- `φ ≤ 0` on every vertex other than `p Y`
  have key_le : ∀ ⦃i : Fin N⦄, i ≠ Y → φ (p i) ≤ 0 := by
    intro i hiY
    by_cases hij : i = jj
    · rw [hij]; exact le_of_eq hφjj
    · exact le_of_lt (key hiY hij)
  -- the four products are `≤ 0` and sum to `0`
  have hsum0 : A * φ (p a) + B * φ (p b) + Cc * φ (p X) + Dd * φ (p Z) = 0 := eY
  have ha' : A * φ (p a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hA (key_le hYa.symm)
  have hb' : B * φ (p b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hB (key_le hYb.symm)
  have hc' : Cc * φ (p X) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hC (key_le hYX.symm)
  have hd' : Dd * φ (p Z) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hDd (key_le hYneZ.symm)
  have hta : A * φ (p a) = 0 := by nlinarith [ha', hb', hc', hd']
  have htb : B * φ (p b) = 0 := by nlinarith [ha', hb', hc', hd']
  have htc : Cc * φ (p X) = 0 := by nlinarith [ha', hb', hc', hd']
  have htd : Dd * φ (p Z) = 0 := by nlinarith [ha', hb', hc', hd']
  -- a coefficient times a difference vector vanishes
  have zero_vec : ∀ (c : ℝ) (i : Fin N), i ≠ Y → c * φ (p i) = 0 → c • (p i - p jj) = 0 := by
    intro c i hiY h
    rcases mul_eq_zero.mp h with h1 | h1
    · rw [h1, zero_smul]
    · by_cases hij : i = jj
      · rw [hij, sub_self, smul_zero]
      · exact absurd h1 (ne_of_lt (key hiY hij))
  have ha0 := zero_vec A a hYa.symm hta
  have hb0 := zero_vec B b hYb.symm htb
  have hx0 := zero_vec Cc X hYX.symm htc
  have hz0 := zero_vec Dd Z hYneZ.symm htd
  have e : p Y - p jj = A • (p a - p jj) + B • (p b - p jj) + Cc • (p X - p jj)
      + Dd • (p Z - p jj) := by
    have hm : A • (p a - p jj) + B • (p b - p jj) + Cc • (p X - p jj) + Dd • (p Z - p jj)
        = A • p a + B • p b + Cc • p X + Dd • p Z - (A + B + Cc + Dd) • p jj := by module
    rw [hm, hsum, one_smul, ← hcomb]
  rw [ha0, hb0, hx0, hz0] at e
  simp only [add_zero] at e
  exact hjjY (hp (sub_eq_zero.mp e)).symm

/-- **S2, in the exact shape of the statement of
`proofs/Erdos982.erdos_982.R1.H2.R2.H1.lean`** (same binders, same hypotheses, `C`-membership
discarded apart from specialising the positive-side condition to `Y`). -/
theorem s2
    {N : ℕ} {p : Fin N → P2} {a b : Fin N} {w : P2} {C : Finset (Fin N)}
    (hp : Function.Injective p) (hab : a ≠ b) (hccw : IsCcwConvexPolygon p)
    (hperp : inner ℝ w (p b - p a) = 0) (hne : C.Nonempty)
    (hside : ∀ j ∈ C, 0 < inner ℝ w (p j - p a))
    (hdia : ∀ i j, dist (p i) (p j) ≤ dist (p a) (p b)) :
    ∀ {X Y Z : Fin N}, X ∈ C → Y ∈ C → Z ∈ C →
      s p a b X < s p a b Y → s p a b Y < s p a b Z →
      (t p a b w Z - t p a b w Y) * (s p a b Y - s p a b X)
        < (t p a b w Y - t p a b w X) * (s p a b Z - s p a b Y) := by
  intro X Y Z _ hY _ hXY hYZ
  have huniv : (Finset.univ : Finset (Fin N)).Nonempty := by
    obtain ⟨j, -⟩ := hne
    exact ⟨j, Finset.mem_univ j⟩
  exact s2_conc (p := p) (a := a) (b := b) (w := w) (X := X) (Y := Y) (Z := Z)
    hp hab hccw hperp huniv (hside Y hY) hXY hYZ hdia

end E982S2



-- The wrapper's last two arguments: S1 (`s` injective on `C`) and S2 (strict concavity over `s`).
theorem OMA.solution : OMA.R_Erdos982_erdos_982_R1_H2_R2.H1 :=
  E982Wrap.H1_of_chain (key := fun c hm => E982Forest.Chain.card_le hm c)
    (fun {N : ℕ} {p : Fin N → EuclideanSpace ℝ (Fin 2)} {a b : Fin N}
      {w : EuclideanSpace ℝ (Fin 2)} {C : Finset (Fin N)}
      (hp : Function.Injective p) (hab : a ≠ b) (hccw : EuclideanGeometry.IsCcwConvexPolygon p)
      (hperp : inner ℝ w (p b - p a) = 0) (hne : C.Nonempty)
      (hside : ∀ j ∈ C, 0 < inner ℝ w (p j - p a))
      (hdia : ∀ i j, dist (p i) (p j) ≤ dist (p a) (p b)) =>
    E982Geom.s_inj_of_convex hp hab hccw hperp hne hside hdia)
    (fun {N : ℕ} {p : Fin N → EuclideanSpace ℝ (Fin 2)} {a b : Fin N}
      {w : EuclideanSpace ℝ (Fin 2)} {C : Finset (Fin N)}
      (hp : Function.Injective p) (hab : a ≠ b) (hccw : EuclideanGeometry.IsCcwConvexPolygon p)
      (hperp : inner ℝ w (p b - p a) = 0) (hne : C.Nonempty)
      (hside : ∀ j ∈ C, 0 < inner ℝ w (p j - p a))
      (hdia : ∀ i j, dist (p i) (p j) ≤ dist (p a) (p b)) =>
    E982S2.s2 hp hab hccw hperp hne hside hdia)
