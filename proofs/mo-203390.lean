import OMAStatements.S_mo_203390

-- Problem: Polygons with centroid at origin and vertices on compact codimension one submanifold of $\mathbb{R}^{n}-\{0\}$
-- Upstream: formal-conjectures statements/mo-203390.lean:0 (declaration OMA.S_mo_203390.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

open Metric

namespace OMA.Sol203390

/-! Winding-number toolkit for `approx_core` (lifting through the covering map `exp`). -/

/-- A nonvanishing continuous map on the square has a continuous logarithm. -/
theorem exists_log_square (G : C(unitInterval × unitInterval, ℂ)) (hG : ∀ q, G q ≠ 0) :
    ∃ L : C(unitInterval × unitInterval, ℂ), ∀ q, Complex.exp (L q) = G q := by
  have cov := Complex.isCoveringMap_exp
  let H : C(unitInterval × unitInterval, {z : ℂ // z ≠ 0}) :=
    ⟨fun q => ⟨G q, hG q⟩, by fun_prop⟩
  let γ : C(unitInterval, {z : ℂ // z ≠ 0}) :=
    ⟨fun a => H (0, a), by fun_prop⟩
  have hγ0 : γ 0 = (⟨Complex.exp (Complex.log (G (0, 0))), Complex.exp_ne_zero _⟩ :
      {z : ℂ // z ≠ 0}) := by
    apply Subtype.ext
    simp [γ, H, Complex.exp_log (hG (0, 0))]
  obtain ⟨Γ, hΓ, -⟩ := cov.exists_path_lifts γ _ hγ0
  have H0 : ∀ a : unitInterval, H (0, a) = (fun z : ℂ => (⟨Complex.exp z, Complex.exp_ne_zero z⟩ :
      {z : ℂ // z ≠ 0})) (Γ a) := by
    intro a
    have := congrFun hΓ a
    simpa [γ] using this.symm
  refine ⟨cov.liftHomotopy H Γ H0, fun q => ?_⟩
  have := congrFun (cov.liftHomotopy_lifts H Γ H0) q
  have := congrArg Subtype.val this
  simpa [H] using this

/-- A continuous function on `[0,1]` whose values all lie in `2πiℤ` is constant. -/
theorem const_of_exp_eq_one (d : C(unitInterval, ℂ)) (hd : ∀ t, Complex.exp (d t) = 1) :
    d 1 = d 0 := by
  have hn : ∀ t, ∃ n : ℤ, d t = n * (2 * Real.pi * Complex.I) :=
    fun t => Complex.exp_eq_one_iff.1 (hd t)
  let g : unitInterval → ℝ := fun t => (d t / (2 * Real.pi * Complex.I)).re
  have hpi : (2 * Real.pi * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hg : ∀ t, ∃ n : ℤ, g t = n := by
    intro t
    obtain ⟨n, hn⟩ := hn t
    refine ⟨n, ?_⟩
    simp only [g, hn, mul_div_assoc, div_self hpi, mul_one, Complex.intCast_re]
  have hgc : Continuous g := by
    simp only [g]
    fun_prop
  have hdg : ∀ t, d t = g t * (2 * Real.pi * Complex.I) := by
    intro t
    obtain ⟨n, hn⟩ := hn t
    obtain ⟨m, hm⟩ := hg t
    have : g t = n := by
      simp only [g, hn, mul_div_assoc, div_self hpi, mul_one, Complex.intCast_re]
    rw [hn, this]
    simp
  suffices h : g 1 = g 0 by rw [hdg 1, hdg 0, h]
  obtain ⟨a, ha⟩ := hg 0
  obtain ⟨b, hb⟩ := hg 1
  by_contra hne
  rw [ha, hb] at hne
  have hne' : a ≠ b := fun h => hne (by rw [h])
  rcases lt_or_gt_of_ne hne' with h | h
  · have hmem : (a : ℝ) + 1 / 2 ∈ Set.Icc (g 0) (g 1) := by
      rw [ha, hb]
      have : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
      constructor <;> linarith
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (zero_le_one' unitInterval)
      hgc.continuousOn hmem
    obtain ⟨m, hm⟩ := hg t
    rw [hm] at ht
    have h1 : a < m := by
      have : (a : ℝ) < m := by linarith
      exact_mod_cast this
    have h2 : m < a + 1 := by
      have : (m : ℝ) < a + 1 := by linarith
      exact_mod_cast this
    omega
  · have hmem : (b : ℝ) + 1 / 2 ∈ Set.Icc (g 1) (g 0) := by
      rw [ha, hb]
      have : (b : ℝ) + 1 ≤ a := by exact_mod_cast h
      constructor <;> linarith
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc' (zero_le_one' unitInterval)
      hgc.continuousOn hmem
    obtain ⟨m, hm⟩ := hg t
    rw [hm] at ht
    have h1 : b < m := by
      have : (b : ℝ) < m := by linarith
      exact_mod_cast this
    have h2 : m < b + 1 := by
      have : (m : ℝ) < b + 1 := by linarith
      exact_mod_cast this
    omega

/-- Homotopy invariance of the winding of a nonvanishing loop family, via a lift `L`. -/
theorem winding_invariant (G : C(unitInterval × unitInterval, ℂ)) (hG : ∀ q, G q ≠ 0)
    (hper : ∀ t, G (t, 0) = G (t, 1)) (L : C(unitInterval × unitInterval, ℂ))
    (hL : ∀ q, Complex.exp (L q) = G q) :
    L (1, 1) - L (1, 0) = L (0, 1) - L (0, 0) := by
  let d : C(unitInterval, ℂ) := ⟨fun t => L (t, 1) - L (t, 0), by fun_prop⟩
  have hd : ∀ t, Complex.exp (d t) = 1 := by
    intro t
    simp only [d, ContinuousMap.coe_mk, Complex.exp_sub, hL, hper t]
    exact div_self (hG _)
  exact const_of_exp_eq_one d hd

/-- A continuous function on `ℝ` with values in `2πiℤ` is constant. -/
theorem const_of_exp_eq_one_real (d : ℝ → ℂ) (hc : Continuous d)
    (hd : ∀ t, Complex.exp (d t) = 1) (a b : ℝ) : d a = d b := by
  have hpi : (2 * Real.pi * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  let g : ℝ → ℝ := fun t => (d t / (2 * Real.pi * Complex.I)).re
  have hgn : ∀ t, ∃ n : ℤ, d t = n * (2 * Real.pi * Complex.I) ∧ g t = n := by
    intro t
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (hd t)
    refine ⟨n, hn, ?_⟩
    simp only [g, hn, mul_div_assoc, div_self hpi, mul_one, Complex.intCast_re]
  have hgc : Continuous g := by simp only [g]; fun_prop
  have key : g a = g b := by
    obtain ⟨m, -, hm⟩ := hgn a
    obtain ⟨n, -, hn⟩ := hgn b
    by_contra hne
    rw [hm, hn] at hne
    have hne' : m ≠ n := fun h => hne (by rw [h])
    have hsub := intermediate_value_uIcc (a := a) (b := b) hgc.continuousOn
    rcases lt_or_gt_of_ne hne' with h | h
    · have hmem : (m : ℝ) + 1 / 2 ∈ Set.uIcc (g a) (g b) := by
        rw [hm, hn, Set.uIcc_of_le (by exact_mod_cast h.le)]
        have : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
        constructor <;> linarith
      obtain ⟨t, -, ht⟩ := hsub hmem
      obtain ⟨p, -, hp⟩ := hgn t
      rw [hp] at ht
      have h1 : m < p := by
        have : (m : ℝ) < p := by linarith
        exact_mod_cast this
      have h2 : p < m + 1 := by
        have : (p : ℝ) < m + 1 := by linarith
        exact_mod_cast this
      omega
    · have hmem : (n : ℝ) + 1 / 2 ∈ Set.uIcc (g a) (g b) := by
        rw [hm, hn, Set.uIcc_of_ge (by exact_mod_cast h.le)]
        have : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
        constructor <;> linarith
      obtain ⟨t, -, ht⟩ := hsub hmem
      obtain ⟨p, -, hp⟩ := hgn t
      rw [hp] at ht
      have h1 : n < p := by
        have : (n : ℝ) < p := by linarith
        exact_mod_cast this
      have h2 : p < n + 1 := by
        have : (p : ℝ) < n + 1 := by linarith
        exact_mod_cast this
      omega
  obtain ⟨m, hdm, hm⟩ := hgn a
  obtain ⟨n, hdn, hn⟩ := hgn b
  rw [hdm, hdn]
  have : (m : ℝ) = n := by rw [← hm, ← hn, key]
  have : m = n := by exact_mod_cast this
  rw [this]

/-- A lift of a `1/k`-periodic loop gains a multiple of `2πi k` over `[0,1]`. -/
theorem periodic_winding (L : ℝ → ℂ) (hL : Continuous L) (k : ℕ) (hk : 0 < k)
    (hper : ∀ x, Complex.exp (L (x + 1 / k)) = Complex.exp (L x)) :
    ∃ n : ℤ, L 1 - L 0 = k * (n * (2 * Real.pi * Complex.I)) := by
  let D : ℝ → ℂ := fun x => L (x + 1 / k) - L x
  have hDc : Continuous D := by simp only [D]; fun_prop
  have hD1 : ∀ x, Complex.exp (D x) = 1 := by
    intro x
    simp only [D, Complex.exp_sub, hper x]
    exact div_self (Complex.exp_ne_zero _)
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (hD1 0)
  have hconst : ∀ x, D x = n * (2 * Real.pi * Complex.I) := by
    intro x
    rw [← hn]
    exact const_of_exp_eq_one_real D hDc hD1 x 0
  have hstep : ∀ j : ℕ, L (j / k) - L 0 = j * (n * (2 * Real.pi * Complex.I)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h := hconst ((j : ℝ) / k)
      simp only [D] at h
      have e : ((j : ℝ) / k + 1 / k) = ((j + 1 : ℕ) : ℝ) / k := by
        push_cast; ring
      rw [e] at h
      simp only [Nat.cast_succ] at h ⊢
      linear_combination h + ih
  refine ⟨n, ?_⟩
  have h := hstep k
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [div_self hk'] at h
  exact h

/-- A lift of the loop `x ↦ c x * exp (2πix)` with `c > 0` and `c 1 = c 0` gains exactly `2πi`. -/
theorem cluster_winding (L : ℝ → ℂ) (hL : Continuous L) (c : ℝ → ℝ) (hc : Continuous c)
    (hpos : ∀ x, 0 < c x) (h10 : c 1 = c 0)
    (hexp : ∀ x, Complex.exp (L x) = (c x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * x)) :
    L 1 - L 0 = 2 * Real.pi * Complex.I := by
  let D : ℝ → ℂ := fun x => L x - ((Real.log (c x) : ℝ) : ℂ) - 2 * Real.pi * Complex.I * x
  have hDc : Continuous D := by
    have : Continuous fun x => Real.log (c x) :=
      Continuous.log hc (fun x => (hpos x).ne')
    simp only [D]; fun_prop
  have hD1 : ∀ x, Complex.exp (D x) = 1 := by
    intro x
    simp only [D, Complex.exp_sub, hexp x]
    rw [← Complex.ofReal_exp, Real.exp_log (hpos x)]
    have h1 : (c x : ℂ) ≠ 0 := by exact_mod_cast (hpos x).ne'
    have h2 := Complex.exp_ne_zero (2 * Real.pi * Complex.I * x)
    field_simp
  have h := const_of_exp_eq_one_real D hDc hD1 1 0
  simp only [D, h10] at h
  push_cast at h
  linear_combination h

/-- The point at radius `r i` on the `i`-th ray, at angle `2π (x + t i / k)`. -/
noncomputable def rayPt {k : ℕ} (x t : ℝ) (r : Fin k → ℝ) (i : Fin k) : ℂ :=
  (r i : ℂ) * Complex.exp (((2 * Real.pi * (x + t * (i : ℕ) / k) : ℝ) : ℂ) * Complex.I)

theorem continuous_rayPt {k : ℕ} (i : Fin k) :
    Continuous (fun p : ℝ × ℝ × (Fin k → ℝ) => rayPt p.1 p.2.1 p.2.2 i) := by
  unfold rayPt
  fun_prop

/-
For a ray, sample a continuous cutoff of the sign on a fine mesh. The jumps
are signed weights of total mass one. Cut the mesh into blocks at nodes
where the cutoff has already reached zero or one. Each block has integral
mass, as does each product of blocks.

If the desired configuration does not exist, the sums in each active block
lie in an open half-plane through the origin. We can average logarithms
there with the signed weights. Exponentiating removes the branch ambiguity.
Using slightly larger blocks gives continuity even across changes of cuts.
-/
noncomputable section
open Finset
open scoped Classical
variable {k N : ℕ}

abbrev Label (N : ℕ) := Set (Fin N)

def tag (P : ℕ → Prop) (n : ℕ) : Label N :=
  {m | P m.val ∧ m.val ≤ n}

def jump (f : ℕ → ℝ) (j : Fin N) := f (j.val + 1) - f j.val

lemma jump_total (f : ℕ → ℝ) (h0 : f 0 = 0) (hN : f N = 1) :
    ∑ j : Fin N, jump f j = 1 := by
  unfold jump
  rw [Fin.sum_univ_eq_sum_range (fun j => f (j+1) - f j), sum_range_sub, hN, h0, sub_zero]

lemma jump_int (f : ℕ → ℝ) (P : ℕ → Prop) (h0 : f 0 = 0) (hN : f N = 1)
    (hp : ∀ j, P j → f j = 0 ∨ f j = 1) (b : Label N) :
    ∃ n : ℤ, (∑ j : Fin N with tag P j.val = b, jump f j) = n := by
  classical
  let g : ℕ → ℤ := fun j => if f j = 1 then 1 else 0
  let u : ℕ → ℝ := fun j => if tag P j = b then f j - g j else 0
  have he : ∀ j : ℕ, (if tag P j = b then f (j+1) - f j else 0) =
      ((if tag P j = b then g (j+1) - g j else 0 : ℤ) : ℝ) + (u (j+1) - u j) := by
    intro j
    have h : u (j+1) = if tag P j = b then f (j+1) - g (j+1) else 0 := by
      by_cases hj : P (j+1)
      · rcases hp _ hj with e | e <;> simp [u, g, e]
      · have ht : tag P (j+1) = (tag P j : Label N) := by
          ext m
          simp only [tag, Set.mem_ofPred_eq]
          have hn : P m.val → m.val ≠ j+1 := fun hm e => hj (e ▸ hm)
          grind
        simp only [u, ht]
    rw [h]
    unfold u
    split <;> push_cast <;> ring
  refine ⟨∑ j ∈ range N, if tag P j = b then g (j+1) - g j else 0, ?_⟩
  rw [sum_filter]
  unfold jump
  rw [Fin.sum_univ_eq_sum_range (fun j => if tag P j = b then f (j+1) - f j else 0)]
  simp only [he, sum_add_distrib, sum_range_sub, Int.cast_sum]
  simp [u, g, h0, hN]

abbrev Grid (k N : ℕ) := Fin k → Fin N

def mass (w : Fin k → Fin N → ℝ) (a : Grid k N) := ∏ i, w i (a i)

def block (c : Fin k → Fin N → Label N) (a : Grid k N) := fun i => c i (a i)

lemma block_int (w : Fin k → Fin N → ℝ) (c : Fin k → Fin N → Label N)
    (hi : ∀ i b, ∃ n : ℤ, (∑ j with c i j = b, w i j) = n) (b : Fin k → Label N) :
    ∃ n : ℤ, (∑ a with block c a = b, mass w a) = n := by
  choose n hn using hi
  refine ⟨∏ i, n i (b i), ?_⟩
  rw [Int.cast_prod]
  simp_rw [← hn, sum_filter]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro a _
  rw [Fintype.prod_ite_zero]
  simp only [block, funext_iff, mass]
  split <;> simp_all only

def chord (z v : ℂ) (t : unitInterval) : ℂ :=
  (1 - (t : ℝ)) • z + (t : ℝ) • v

def Sheet (m : Grid k N → ℝ) (b : Grid k N → Fin k → Label N)
    (s L : Grid k N → ℂ) : Prop :=
  (∀ a, m a ≠ 0 → Complex.exp (L a) = s a) ∧
  ∀ a d, m a ≠ 0 → m d ≠ 0 → b a = b d →
    ∃ l : C(unitInterval, ℂ), l 0 = L a ∧ l 1 = L d ∧
      ∀ t, Complex.exp (l t) = chord (s a) (s d) t

def traceExp (m : Grid k N → ℝ) (L : Grid k N → ℂ) :=
  Complex.exp (∑ a, (m a : ℂ) * L a)

lemma trace_unique {m : Grid k N → ℝ} {b : Grid k N → Fin k → Label N}
    {s L M : Grid k N → ℂ}
    (hi : ∀ v, ∃ n : ℤ, (∑ a with b a = v, m a) = n)
    (hL : Sheet m b s L) (hM : Sheet m b s M) :
    traceExp m L = traceExp m M := by
  have eq : ∀ a d, m a ≠ 0 → m d ≠ 0 → b a = b d → L d - M d = L a - M a := by
    intro a d ha hd e
    obtain ⟨l, h0, h1, hl⟩ := hL.2 a d ha hd e
    obtain ⟨u, g0, g1, hu⟩ := hM.2 a d ha hd e
    have H := const_of_exp_eq_one (l - u) (by
      intro t
      rw [ContinuousMap.sub_apply, Complex.exp_sub, hl, ← hu, div_self (Complex.exp_ne_zero _)])
    simpa [h0, h1, g0, g1] using H
  unfold traceExp
  apply (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mp
  rw [← Complex.exp_sub, ← sum_sub_distrib, ← sum_fiberwise univ b, Complex.exp_sum]
  apply prod_eq_one
  intro v _
  by_cases h : ∃ a, b a = v ∧ m a ≠ 0
  · obtain ⟨a, ha, hma⟩ := h
    obtain ⟨n, hn⟩ := hi v
    have E : (∑ d with b d = v, ((m d : ℂ) * L d - (m d : ℂ) * M d)) =
        (n : ℂ) * (L a - M a) := by
      have hn' : (∑ d with b d = v, (m d : ℂ)) = n := by exact_mod_cast hn
      rw [← hn', sum_mul]
      apply sum_congr rfl
      intro d hd
      by_cases hmd : m d = 0
      · simp [hmd]
      rw [← mul_sub, eq a d hma hmd (ha.trans (mem_filter.mp hd).2.symm)]
    rw [E, Complex.exp_int_mul, Complex.exp_sub, hL.1 a hma, ← hM.1 a hma,
      div_self (Complex.exp_ne_zero _), one_zpow]
  · push Not at h
    rw [sum_eq_zero, Complex.exp_zero]
    intro a ha
    simp [h a (mem_filter.mp ha).2]

lemma separator (s : Set ℂ) (hs : s.Finite) (h : (0 : ℂ) ∉ convexHull ℝ s) :
    ∃ u : ℂ, ∀ z ∈ s, 0 < (u * z).re := by
  obtain ⟨f, a, ha, hf⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ s) (hs.isCompact_convexHull (𝕜 := ℝ)).isClosed h
  rw [map_zero] at ha
  refine ⟨(f 1 : ℂ) - (f Complex.I : ℂ) * Complex.I, fun z hz => ?_⟩
  have e : z.re • (1 : ℂ) + z.im • Complex.I = z := by
    simp [Complex.real_smul]
  have hpos := ha.trans (hf z (subset_convexHull ℝ s hz))
  have eq := congrArg f e
  simp only [map_add, map_smul, smul_eq_mul] at eq
  simp [Complex.mul_re]
  nlinarith

def branch (u z : ℂ) := Complex.log (u * z) - Complex.log u

lemma branch_exp {u z : ℂ} (h : 0 < (u * z).re) : Complex.exp (branch u z) = z := by
  have hne : u * z ≠ 0 := Complex.slitPlane_ne_zero (Or.inl h)
  have hu : u ≠ 0 := left_ne_zero_of_mul hne
  rw [branch, Complex.exp_sub, Complex.exp_log hne, Complex.exp_log hu, mul_div_cancel_left₀ _ hu]

lemma branch_cont {u z : ℂ} (h : 0 < (u * z).re) : ContinuousAt (branch u) z := by
  exact ((continuousAt_clog (Or.inl h)).comp (continuousAt_const.mul continuousAt_id)).sub
    continuousAt_const

lemma sheet_of_pos {m : Grid k N → ℝ} {b : Grid k N → Fin k → Label N}
    {s u : Grid k N → ℂ}
    (hp : ∀ a, m a ≠ 0 → 0 < (u a * s a).re)
    (hu : ∀ a d, m a ≠ 0 → m d ≠ 0 → b a = b d → u a = u d) :
    Sheet m b s (fun a => branch (u a) (s a)) := by
  refine ⟨fun a ha => branch_exp (hp a ha), ?_⟩
  intro a d ha hd e
  have E := hu a d ha hd e
  have H : ∀ t : unitInterval, 0 < (u a * chord (s a) (s d) t).re := by
    intro t
    have h1 := hp a ha
    have h2 := hp d hd
    rw [← E] at h2
    rw [chord, mul_add, mul_smul_comm, mul_smul_comm, Complex.add_re,
      Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
    rcases t.property.1.eq_or_lt with h | h
    · simpa only [← h, sub_zero, one_mul, zero_mul, add_zero] using h1
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.property.2) h1.le) (mul_pos h h2)
  have hc : Continuous (chord (s a) (s d)) := by unfold chord; fun_prop
  refine ⟨⟨fun t => branch (u a) (chord (s a) (s d) t),
    continuous_iff_continuousAt.mpr fun t => (branch_cont (H t)).comp hc.continuousAt⟩,
    ?_, ?_, fun t => branch_exp (H t)⟩ <;> simp [chord, E]

structure Mesh (N : ℕ) where
  φ : ℂ → ℝ
  ε : ℝ
  R : ℝ
  r : ℕ → ℝ
  pos : 0 < ε
  start : φ 0 < -(4*ε)
  zero : r 0 = 0
  mono : Monotone r
  bound : ∀ j : Fin N, r j ≤ R
  last : ∀ u : ℂ, ‖u‖ = 1 → 0 < φ ((r N : ℂ) * u)
  step : ∀ u : ℂ, ‖u‖ = 1 → ∀ j : Fin N, ∀ y ∈ Set.Icc (r j) (r (j.val+1)),
    |φ ((y : ℂ) * u) - φ ((r j : ℂ) * u)| < ε
  cont : Continuous φ

namespace Mesh
variable (M : Mesh N)

def val (u : ℂ) (j : ℕ) := M.φ ((M.r j : ℂ) * u)

def level (u : ℂ) (j : ℕ) := max 0 (min 1 ((M.val u j + M.ε) / M.ε))

def cut (t : ℝ) (u : ℂ) (j : ℕ) := t ≤ |M.val u j|

def weights (d : Fin k → ℂ) := mass (fun i => jump (M.level (d i)) : Fin k → Fin N → ℝ)

def groups (t : ℝ) (d : Fin k → ℂ) :=
  block (fun i j => tag (M.cut t (d i)) j.val : Fin k → Fin N → Label N)

def total (d : Fin k → ℂ) (a : Grid k N) := ∑ i, (M.r (a i) : ℂ) * d i

def near (d : Fin k → ℂ) (a : Grid k N) := ∀ i, |M.val (d i) (a i)| ≤ 3*M.ε

lemma low {u : ℂ} {j : ℕ} (h : M.val u j ≤ -M.ε) : M.level u j = 0 :=
  max_eq_left (min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg (by linarith) M.pos.le))

lemma high {u : ℂ} {j : ℕ} (h : 0 ≤ M.val u j) : M.level u j = 1 := by
  unfold level
  rw [min_eq_left ((le_div_iff₀ M.pos).mpr (by linarith)), max_eq_right zero_le_one]

lemma first (u : ℂ) : M.level u 0 = 0 := by
  apply M.low
  simp only [val, M.zero, Complex.ofReal_zero, zero_mul]
  linarith [M.pos, M.start]

lemma finalLevel {u : ℂ} (hu : ‖u‖ = 1) : M.level u N = 1 := M.high (M.last u hu).le

lemma integral {d : Fin k → ℂ} (hd : ∀ i, ‖d i‖ = 1) (b : Fin k → Label N) :
    ∃ n : ℤ, (∑ a with M.groups (2*M.ε) d a = b, M.weights d a) = n := by
  apply block_int
  intro i v
  apply jump_int _ _ (M.first _) (M.finalLevel (hd i))
  intro j hj
  unfold cut at hj
  rcases le_abs.mp hj with h | h
  · exact Or.inr (M.high (by linarith [M.pos]))
  · exact Or.inl (M.low (by linarith [M.pos]))

lemma weight_sum {d : Fin k → ℂ} (hd : ∀ i, ‖d i‖ = 1) :
    ∑ a, M.weights d a = 1 := by
  unfold weights mass
  rw [← Fintype.prod_sum (fun i => (jump (M.level (d i)) : Fin N → ℝ))]
  exact prod_eq_one fun i _ => jump_total _ (M.first _) (M.finalLevel (hd i))

lemma support {d : Fin k → ℂ} (hd : ∀ i, ‖d i‖ = 1) {a : Grid k N}
    (ha : M.weights d a ≠ 0) (i : Fin k) : |M.val (d i) (a i)| < 2*M.ε := by
  have hne : M.level (d i) ((a i).val+1) ≠ M.level (d i) (a i) := by
    intro e
    exact ha (prod_eq_zero (mem_univ i) (sub_eq_zero.mpr e))
  have h := M.step _ (hd i) (a i) _ (Set.right_mem_Icc.mpr (M.mono (Nat.le_succ _)))
  change |M.val (d i) ((a i).val+1) - M.val (d i) (a i)| < M.ε at h
  rw [abs_lt] at h ⊢
  constructor
  · by_contra! hn
    exact hne ((M.low (by linarith [M.pos])).trans (M.low (by linarith [M.pos])).symm)
  · by_contra! hn
    exact hne ((M.high (by linarith [M.pos])).trans (M.high (by linarith [M.pos])).symm)

lemma between {u : ℂ} (hu : ‖u‖ = 1) {a b : Fin N} (hab : a ≤ b)
    (ha : |M.val u a| ≤ 3*M.ε)
    (e : (tag (M.cut (3*M.ε) u) a.val : Label N) = tag (M.cut (3*M.ε) u) b.val)
    {x : ℝ} (hx : x ∈ Set.Icc (M.r a) (M.r b)) :
    |M.φ ((x : ℂ) * u)| ≤ 4*M.ε := by
  let s := univ.filter (fun j : Fin N => j ≤ b ∧ M.r j ≤ x)
  obtain ⟨j, hj, hjmax⟩ := s.exists_max_image Fin.val
    ⟨a, mem_filter.mpr ⟨mem_univ _, hab, hx.1⟩⟩
  obtain ⟨hj1, hj2⟩ := (mem_filter.mp hj).2
  have haj : a.val ≤ j.val := hjmax a (mem_filter.mpr ⟨mem_univ _, hab, hx.1⟩)
  have hj3 : x ≤ M.r (j.val+1) := by
    rcases hj1.eq_or_lt with h | h
    · subst j
      exact hx.2.trans (M.mono (Nat.le_succ _))
    · by_contra! hn
      let l : Fin N := ⟨j.val+1, by omega⟩
      have : l.val ≤ j.val := hjmax l (mem_filter.mpr ⟨mem_univ _, by exact h, hn.le⟩)
      exact Nat.not_succ_le_self _ this
  have hv : |M.val u j| ≤ 3*M.ε := by
    by_contra! hn
    have hm : j ∈ (tag (M.cut (3*M.ε) u) b.val : Label N) := ⟨hn.le, hj1⟩
    rw [← e] at hm
    have : j = a := Fin.ext (le_antisymm hm.2 haj)
    exact hn.not_ge (this.symm ▸ ha)
  have hs := M.step u hu j x ⟨hj2, hj3⟩
  change |M.φ ((x : ℂ) * u) - M.val u j| < M.ε at hs
  rw [abs_le] at hv ⊢
  rw [abs_lt] at hs
  constructor <;> linarith

def Safe (d : Fin k → ℂ) : Prop :=
  (∀ i, ‖d i‖ = 1) ∧ ∀ r : Fin k → ℝ, (∀ i, r i ∈ Set.Icc 0 M.R) →
    (∀ i, |M.φ ((r i : ℂ) * d i)| ≤ 4*M.ε) → ∑ i, (r i : ℂ) * d i ≠ 0

lemma rotate_blocks {d : Fin k → ℂ} (hd : M.Safe d) :
    ∃ u : (Fin k → Label N) → ℂ, ∀ a, M.near d a →
      0 < (u (M.groups (3*M.ε) d a) * M.total d a).re := by
  let B (v : Fin k → Label N) := univ.filter
    (fun a : Grid k N => M.near d a ∧ M.groups (3*M.ε) d a = v)
  have H : ∀ v, ∃ z : ℂ, ∀ a ∈ B v, 0 < (z * M.total d a).re := by
    intro v
    by_cases h : (B v).Nonempty
    · let F : (Fin k → ℝ) →ₗ[ℝ] ℂ :=
        ∑ i : Fin k, (LinearMap.proj i).smulRight (d i)
      have hF (r : Fin k → ℝ) : F r = ∑ i, (r i : ℂ) * d i := by
        simp [F, LinearMap.sum_apply, Complex.real_smul]
      choose lo hlo hmin using fun i : Fin k => (B v).exists_min_image (fun a => a i) h
      choose hi hhi hmax using fun i : Fin k => (B v).exists_max_image (fun a => a i) h
      let box := Set.Icc (fun i => M.r (lo i i)) (fun i => M.r (hi i i))
      let S := M.total d '' (B v : Set (Grid k N))
      have hs : S ⊆ F '' box := by
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨fun i => M.r (a i), ⟨fun i => M.mono (hmin i a ha),
          fun i => M.mono (hmax i a ha)⟩, hF _⟩
      have hnot : (0 : ℂ) ∉ convexHull ℝ S := by
        intro hz
        obtain ⟨r, hr, er⟩ := convexHull_min hs ((convex_Icc _ _).linear_image F) hz
        rw [hF] at er
        apply hd.2 r _ _ er
        · intro i
          exact ⟨M.zero.ge.trans ((M.mono (Nat.zero_le (lo i i).val)).trans (hr.1 i)),
            (hr.2 i).trans (M.bound _)⟩
        · intro i
          obtain ⟨hl, el⟩ := (mem_filter.mp (hlo i)).2
          have eh := (mem_filter.mp (hhi i)).2.2
          exact M.between (hd.1 i) (hmin i _ (hhi i)) (hl i)
            (congrFun (el.trans eh.symm) i) ⟨hr.1 i, hr.2 i⟩
      obtain ⟨z, hz⟩ := separator S ((B v).finite_toSet.image _) hnot
      exact ⟨z, fun a ha => hz _ ⟨a, ha, rfl⟩⟩
    · exact ⟨1, fun a ha => (h ⟨a, ha⟩).elim⟩
  choose u hu using H
  exact ⟨u, fun a ha => hu _ a (mem_filter.mpr ⟨mem_univ _, ha, rfl⟩)⟩

def Valid (d : Fin k → ℂ) (L : Grid k N → ℂ) :=
  Sheet (M.weights d) (M.groups (2*M.ε) d) (M.total d) L

def pick (d : Fin k → ℂ) : Grid k N → ℂ :=
  if h : ∃ L, M.Valid d L then Classical.choose h else fun _ => 0

def sweep (d : Fin k → ℂ) := traceExp (M.weights d) (M.pick d)

lemma pick_valid {d : Fin k → ℂ} (h : ∃ L, M.Valid d L) : M.Valid d (M.pick d) := by
  rw [pick, dif_pos h]
  exact Classical.choose_spec h

lemma sweep_eq {d : Fin k → ℂ} (hd : ∀ i, ‖d i‖ = 1) {L : Grid k N → ℂ}
    (h : M.Valid d L) : M.sweep d = traceExp (M.weights d) L :=
  trace_unique (M.integral hd) (M.pick_valid ⟨L,h⟩) h

lemma refines {d e : Fin k → ℂ}
    (h : ∀ (i : Fin k) (j : Fin N), |M.val (d i) j - M.val (e i) j| < M.ε)
    {a b : Grid k N} (he : M.groups (2*M.ε) e a = M.groups (2*M.ε) e b) :
    M.groups (3*M.ε) d a = M.groups (3*M.ε) d b := by
  funext i
  ext j
  have H := Set.ext_iff.mp (congrFun he i) j
  simp only [groups, block, tag, Set.mem_ofPred_eq, cut] at H ⊢
  have aux : 3*M.ε ≤ |M.val (d i) j| → 2*M.ε ≤ |M.val (e i) j| := by
    intro hbig
    have t := abs_sub_abs_le_abs_sub (M.val (d i) j) (M.val (e i) j)
    linarith [h i j]
  tauto

lemma local_sheet {d : Fin k → ℂ} (hd : M.Safe d) :
    ∃ L : (Fin k → ℂ) → Grid k N → ℂ, (∀ a, ContinuousAt (fun e => L e a) d) ∧
      ∀ᶠ e in nhds d, (∀ i, ‖e i‖ = 1) → M.Valid e (L e) := by
  obtain ⟨u, hu⟩ := M.rotate_blocks hd
  let z := fun a => u (M.groups (3*M.ε) d a)
  have hc (a : Grid k N) : Continuous (fun e => M.total e a) := by unfold total; fun_prop
  let L := fun (e : Fin k → ℂ) a =>
    if M.near d a then branch (z a) (M.total e a) else 0
  refine ⟨L, ?_, ?_⟩
  · intro a
    by_cases ha : M.near d a
    · simp only [L, if_pos ha]
      exact (branch_cont (hu a ha)).comp (f := fun e => M.total e a) (hc a).continuousAt
    · simp only [L, if_neg ha]
      exact continuousAt_const
  have hp : ∀ᶠ e in nhds d, ∀ a, M.near d a → 0 < (z a * M.total e a).re := by
    apply Filter.eventually_all.mpr
    intro a
    by_cases ha : M.near d a
    · have hcont : Continuous (fun e => (z a * M.total e a).re) := by fun_prop
      exact (hcont.continuousAt.eventually (Ioi_mem_nhds (hu a ha))).mono fun e he _ => he
    · exact Filter.Eventually.of_forall fun _ h => (ha h).elim
  have hv : ∀ᶠ e in nhds d, ∀ (i : Fin k) (j : Fin N),
      |M.val (d i) j - M.val (e i) j| < M.ε := by
    refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
    have hc' : Continuous (fun e : Fin k → ℂ => |M.val (d i) j - M.val (e i) j|) := by
      have := M.cont
      unfold val
      fun_prop
    exact hc'.continuousAt.eventually (Iio_mem_nhds (by simpa using M.pos))
  filter_upwards [hp, hv] with e he hv he1
  have H : ∀ a, M.weights e a ≠ 0 → M.near d a := by
    intro a ha i
    linarith [M.support he1 ha i, hv i (a i),
      abs_sub_abs_le_abs_sub (M.val (d i) (a i)) (M.val (e i) (a i))]
  have hs : M.Valid e (fun a => branch (z a) (M.total e a)) :=
    sheet_of_pos (fun a ha => he a (H a ha))
      (fun a b _ _ hab => congrArg u (M.refines hv hab))
  constructor
  · intro a ha
    simp only [L, if_pos (H a ha)]
    exact hs.1 a ha
  · intro a b ha hb hab
    simp only [L, if_pos (H a ha), if_pos (H b hb)]
    exact hs.2 a b ha hb hab

lemma valid_safe {d : Fin k → ℂ} (hd : M.Safe d) : M.Valid d (M.pick d) := by
  obtain ⟨L, -, hl⟩ := M.local_sheet hd
  exact M.pick_valid ⟨L d, hl.self_of_nhds hd.1⟩

lemma continuous_sweep {X : Type*} [TopologicalSpace X] (d : X → Fin k → ℂ)
    (hc : Continuous d) (hd : ∀ x, M.Safe (d x)) : Continuous (fun x => M.sweep (d x)) := by
  have hw (a : Grid k N) : Continuous (fun e => M.weights e a) := by
    have := M.cont
    unfold weights mass jump level val
    fun_prop
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨L, hL, he⟩ := M.local_sheet (hd x)
  have h : ContinuousAt (fun e => traceExp (M.weights e) (L e)) (d x) := by
    unfold traceExp
    have T : ContinuousAt (fun e => ∑ a, (M.weights e a : ℂ) * L e a) (d x) :=
      tendsto_finsetSum _ fun a _ =>
        ((Complex.continuous_ofReal.comp (hw a)).continuousAt.mul (hL a))
    exact Complex.continuous_exp.continuousAt.comp T
  apply (h.comp hc.continuousAt).congr_of_eventuallyEq
  filter_upwards [hc.continuousAt.eventually he] with y hy
  exact M.sweep_eq (hd y).1 (hy (hd y).1)

lemma permute {d : Fin k → ℂ} (hd : M.Safe d) (p : Equiv.Perm (Fin k)) :
    M.sweep (d ∘ p) = M.sweep d := by
  let e : Equiv.Perm (Grid k N) := Equiv.arrowCongr p.symm (Equiv.refl _)
  have hw (a : Grid k N) : M.weights (d ∘ p) (e a) = M.weights d a := by
    unfold weights mass
    exact Fintype.prod_equiv p _ _ fun i => rfl
  have ht (a : Grid k N) : M.total (d ∘ p) (e a) = M.total d a := by
    unfold total
    exact Fintype.sum_equiv p _ _ fun i => rfl
  let L := fun a => M.pick d (e.symm a)
  have hl (a : Grid k N) : L (e a) = M.pick d a := by simp [L]
  have hs := M.valid_safe hd
  have H : M.Valid (d ∘ p) L := by
    constructor
    · intro a
      obtain ⟨a, rfl⟩ := e.surjective a
      rw [hw, ht, hl]
      exact hs.1 a
    · intro a b
      obtain ⟨a, rfl⟩ := e.surjective a
      obtain ⟨b, rfl⟩ := e.surjective b
      rw [hw, hw, ht, ht, hl, hl]
      intro ha hb hab
      apply hs.2 a b ha hb
      funext i
      obtain ⟨i, rfl⟩ := p.surjective i
      exact congrFun hab i
  rw [M.sweep_eq (d := d ∘ p) (fun i => hd.1 (p i)) H]
  unfold sweep traceExp
  congr 1
  symm
  exact Fintype.sum_equiv e _ _ fun a => by rw [hw, hl]

lemma cluster {z : ℂ} (hz : ‖z‖ = 1)
    (hd : M.Safe (fun _ : Fin k => z)) :
    M.sweep (fun _ : Fin k => z) = (‖M.sweep (fun _ : Fin k => z)‖ : ℂ) * z := by
  let d := fun _ : Fin k => z
  let c := fun a : Grid k N => ∑ i, M.r (a i)
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  have hT (a : Grid k N) : z⁻¹ * M.total d a = (c a : ℂ) := by
    unfold total d c
    rw [← sum_mul, mul_comm _ z, inv_mul_cancel_left₀ hn, Complex.ofReal_sum]
  have hnn (a : Grid k N) : 0 ≤ c a :=
    sum_nonneg fun i _ => M.zero.ge.trans (M.mono (Nat.zero_le _))
  have hp : ∀ a, M.weights d a ≠ 0 → 0 < (z⁻¹ * M.total d a).re := by
    intro a ha
    rw [hT, Complex.ofReal_re]
    refine (hnn a).lt_of_ne ?_
    intro h
    have hne := (M.valid_safe hd).1 a ha
    have hs : M.total d a ≠ 0 := by rw [← hne]; exact Complex.exp_ne_zero _
    exact (mul_ne_zero (inv_ne_zero hn) hs) (by rw [hT, ← h, Complex.ofReal_zero])
  have hL : M.Valid d (fun a => branch z⁻¹ (M.total d a)) :=
    sheet_of_pos hp (fun _ _ _ _ _ => rfl)
  change M.sweep d = (‖M.sweep d‖ : ℂ) * z
  let C := ∑ a, M.weights d a * Real.log (c a)
  have hex : M.sweep d = (Real.exp C : ℂ) * z := by
    rw [M.sweep_eq hd.1 hL]
    unfold traceExp
    have e : ∀ a, branch z⁻¹ (M.total d a) = (Real.log (c a) : ℂ) - Complex.log z⁻¹ := by
      intro a
      rw [branch, hT, Complex.ofReal_log (hnn _)]
    simp_rw [e, mul_sub]
    rw [sum_sub_distrib, ← sum_mul, ← Complex.ofReal_sum, M.weight_sum hd.1, Complex.ofReal_one,
      one_mul, Complex.exp_sub, Complex.exp_log (inv_ne_zero hn), div_inv_eq_mul]
    simp [C, d, Complex.ofReal_exp, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [hex, norm_mul, hz, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
end Mesh

lemma makeMesh (φ : ℂ → ℝ) (hφ : Continuous φ) (h0 : φ 0 < 0) (R : ℝ)
    (hout : ∀ w, R < ‖w‖ → 0 < φ w) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∃ M : Mesh N, M.φ = φ ∧ M.R = R ∧ 4*M.ε ≤ δ := by
  have hR : 0 ≤ R := by
    by_contra! h
    exact h0.not_ge (hout 0 (by simpa using h)).le
  let ε := min δ (-φ 0) / 5
  have hε : 0 < ε := div_pos (lt_min hδ (neg_pos.mpr h0)) (by norm_num)
  have hstart : φ 0 < -(4*ε) := by
    unfold ε
    linarith [min_le_right δ (-φ 0)]
  have hsmall : 4*ε ≤ δ := by
    unfold ε
    linarith [min_le_left δ (-φ 0)]
  obtain ⟨η, hη, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : ℂ) (R+1)).uniformContinuousOn_of_continuous hφ.continuousOn) ε hε
  let l := min 1 (η/2)
  have hl : 0 < l := by unfold l; positivity
  have hl1 : l ≤ 1 := min_le_left _ _
  have hlη : l < η := by unfold l; linarith [min_le_right (1:ℝ) (η/2)]
  let N := ⌊R/l⌋₊ + 1
  let r := fun j : ℕ => (j : ℝ)*l
  have hm : Monotone r := by
    intro i j hij
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hl.le
  have hb (j : Fin N) : r j ≤ R :=
    (le_div_iff₀ hl).mp ((Nat.cast_le.mpr (show j.val ≤ ⌊R/l⌋₊ from Nat.le_of_lt_succ j.isLt)).trans
      (Nat.floor_le (div_nonneg hR hl.le)))
  have ht : R < r N := by
    unfold r N
    rw [Nat.cast_add, Nat.cast_one, ← div_lt_iff₀ hl]
    exact Nat.lt_floor_add_one _
  refine ⟨N, ⟨φ, ε, R, r, hε, hstart, by simp [r], hm, hb, ?_, ?_, hφ⟩, rfl, rfl, hsmall⟩
  · intro u hu
    apply hout
    rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hR.trans_lt ht)]
    exact ht
  · intro u hu j y hy
    have hj : 0 ≤ r j := by unfold r; positivity
    have hs : r (j.val+1) = r j + l := by simp [r, add_mul]
    have hball (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ R+1) : (x : ℂ) * u ∈ closedBall (0 : ℂ) (R+1) := by
      simpa [mem_closedBall, norm_mul, hu, Complex.norm_real, abs_of_nonneg hx] using hx'
    have hd : dist ((y : ℂ) * u) ((r j : ℂ) * u) < η := by
      rw [dist_eq_norm, ← sub_mul, norm_mul, hu, mul_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hy.1)]
      linarith [hy.2]
    rw [← Real.dist_eq]
    exact hmod _ (hball y (hj.trans hy.1) (by linarith [hy.2, hb j]))
      _ (hball _ hj (by linarith [hb j])) hd

/-- A nonzero family of periodic loops cannot deform a positive multiple of
the usual circle to a loop with period one over k. -/
lemma winding_obstruction (G : C(unitInterval × ℝ, ℂ)) (hne : ∀ q, G q ≠ 0)
    (hp : ∀ t, G (t, 1) = G (t, 0))
    (hstart : ∀ x : ℝ, G (0,x) = (‖G (0,x)‖ : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * x))
    (hk : 1 < k) (hend : ∀ x : ℝ, G (1, x + 1 / k) = G (1,x)) : False := by
  let c := fun x : ℝ => ‖G (0,x)‖
  have hc : Continuous c := by unfold c; fun_prop
  have hpos (x : ℝ) : 0 < c x := norm_pos_iff.mpr (hne _)
  let l : C(ℝ, ℂ) := ⟨fun x => (Real.log (c x) : ℂ) + 2 * Real.pi * Complex.I * x, by
    have := hc.log (fun x => (hpos x).ne')
    fun_prop⟩
  have hl (x : ℝ) : Complex.exp (l x) = G (0,x) := by
    simp only [l, ContinuousMap.coe_mk, Complex.exp_add, ← Complex.ofReal_exp,
      Real.exp_log (hpos x)]
    exact (hstart x).symm
  let H : C(unitInterval × ℝ, {z : ℂ // z ≠ 0}) := ⟨fun q => ⟨G q, hne q⟩, by fun_prop⟩
  have hH : ∀ x, H (0,x) = (fun z : ℂ => (⟨Complex.exp z, Complex.exp_ne_zero z⟩ :
      {z : ℂ // z ≠ 0})) (l x) := fun x => Subtype.ext (hl x).symm
  let L := Complex.isCoveringMap_exp.liftHomotopy H l hH
  have hL (q) : Complex.exp (L q) = G q := by
    exact congrArg Subtype.val
      (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts H l hH) q)
  have hw : L (1,1) - L (1,0) = L (0,1) - L (0,0) := by
    let D : C(unitInterval, ℂ) := ⟨fun t => L (t,1) - L (t,0), by fun_prop⟩
    apply const_of_exp_eq_one D
    intro t
    simp only [D, ContinuousMap.coe_mk, Complex.exp_sub, hL, hp, div_self (hne _)]
  have hw0 := cluster_winding (fun x => L (0,x)) (by fun_prop) c hc hpos
    (congrArg norm (hp 0)) (fun x => (hL _).trans (hstart x))
  obtain ⟨n, hn⟩ := periodic_winding (fun x => L (1,x)) (by fun_prop) k (by omega)
    (fun x => by simp only [hL, hend])
  have ht : (2 * Real.pi * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hmul : (k : ℂ) * n = 1 := by
    apply mul_right_cancel₀ ht
    rw [mul_assoc, one_mul]
    exact hn.symm.trans (hw.trans hw0)
  have hi : (k : ℤ) * n = 1 := by exact_mod_cast hmul
  have hk' : (1 : ℤ) < k := by exact_mod_cast hk
  rcases le_or_gt n 0 with hn' | hn' <;> nlinarith

def turn (x : ℝ) := Complex.exp (2 * Real.pi * Complex.I * x)

lemma turn_period (x : ℝ) : turn (x + 1) = turn x := by
  simp [turn, mul_add, Complex.exp_add, Complex.exp_two_pi_mul_I]

def dirs (k : ℕ) (t x : ℝ) (i : Fin k) := turn (x + t * i.val / k)

lemma unit_dirs (t x : ℝ) (i : Fin k) : ‖dirs k t x i‖ = 1 := by
  simp [dirs, turn, Complex.norm_exp]

lemma dirs_period (t x : ℝ) : dirs k t (x + 1) = dirs k t x := by
  funext i
  unfold dirs
  rw [add_right_comm, turn_period]

lemma dirs_rotate (hk : 1 < k) (x : ℝ) :
    dirs k 1 (x + 1/k) = dirs k 1 x ∘ finRotate k := by
  have : NeZero k := ⟨by omega⟩
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  funext i
  have h1 : (1 : Fin k).val = 1 := by simp [Nat.mod_eq_of_lt hk]
  simp only [Function.comp_apply, dirs, finRotate_apply, Fin.val_add, h1, one_mul]
  by_cases h : i.val + 1 < k
  · rw [Nat.mod_eq_of_lt h, Nat.cast_add, Nat.cast_one]
    congr 1
    ring
  · have e : i.val + 1 = k := by omega
    have e' : (i.val : ℝ) + 1 = k := by exact_mod_cast e
    rw [e, Nat.mod_self, Nat.cast_zero, zero_div, add_zero]
    rw [show x + 1 / (k : ℝ) + i.val / k = x + 1 by
      field_simp
      linarith, turn_period]

lemma ray_eq (x t : ℝ) (r : Fin k → ℝ) (i : Fin k) :
    rayPt x t r i = (r i : ℂ) * dirs k t x i := by
  unfold rayPt dirs turn
  push_cast
  congr 2
  ring

lemma dirs_safe_false (M : Mesh N) (hk : 1 < k)
    (hsafe : ∀ (t : unitInterval) (x : ℝ), M.Safe (dirs k t x)) : False := by
  let d := fun q : unitInterval × ℝ => dirs k q.1 q.2
  have hc : Continuous d := by unfold d dirs turn; fun_prop
  let G : C(unitInterval × ℝ, ℂ) := ⟨fun q => M.sweep (d q),
    M.continuous_sweep d hc (fun q => hsafe _ _)⟩
  apply winding_obstruction G (fun q => Complex.exp_ne_zero _) _ _ hk
  · intro x
    change M.sweep (dirs k 1 (x + 1/k)) = M.sweep (dirs k 1 x)
    rw [dirs_rotate hk]
    exact M.permute (hsafe 1 x) _
  · intro t
    change M.sweep (dirs k t 1) = M.sweep (dirs k t 0)
    rw [show dirs k t 1 = dirs k t 0 by simpa using (dirs_period (k := k) t 0)]
  · intro x
    have e : dirs k 0 x = fun _ => turn x := by funext i; simp [dirs]
    have hs : M.Safe (dirs k 0 x) := hsafe 0 x
    change M.sweep (dirs k 0 x) = (‖M.sweep (dirs k 0 x)‖ : ℂ) * turn x
    rw [e] at hs ⊢
    exact M.cluster (by simp [turn, Complex.norm_exp]) hs

end

/-- Approximate ray sweep by signed crossing weights and winding. -/
theorem approx_core (φ : ℂ → ℝ) (hφ : Continuous φ) (h0 : φ 0 < 0) (R : ℝ)
    (hout : ∀ w, R < ‖w‖ → 0 < φ w) (k : ℕ) (hk : 1 < k) (δ : ℝ) (hδ : 0 < δ) :
    ∃ x t : ℝ, x ∈ Set.Icc (0 : ℝ) 1 ∧ t ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ r : Fin k → ℝ,
      (∀ i, r i ∈ Set.Icc 0 R) ∧ (∀ i, |φ (rayPt x t r i)| ≤ δ) ∧ ∑ i, rayPt x t r i = 0 := by
  obtain ⟨N, M, eφ, eR, hε⟩ := makeMesh φ hφ h0 R hout δ hδ
  by_contra hn
  apply dirs_safe_false M hk
  intro t x
  refine ⟨unit_dirs _ _, ?_⟩
  intro r hr hsmall hz
  have e : dirs k t (Int.fract x) = dirs k t x := by
    have H : Function.Periodic (dirs k t) 1 := dirs_period _
    have p := H.zsmul ⌊x⌋ (Int.fract x)
    rw [zsmul_eq_mul, mul_one, show Int.fract x + (⌊x⌋ : ℝ) = x from sub_add_cancel _ _] at p
    exact p.symm
  apply hn
  refine ⟨Int.fract x, t, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, t.property, r,
    by rwa [← eR], ?_, ?_⟩
  · intro i
    rw [ray_eq, e, ← eφ]
    exact (hsmall i).trans hε
  · simp only [ray_eq, e]
    exact hz

/-- Ray sweep: exact version, by compactness from `approx_core`. -/
theorem ray_core (φ : ℂ → ℝ) (hφ : Continuous φ) (h0 : φ 0 < 0) (K : Set ℂ)
    (hK : IsCompact K) (hout : ∀ w, w ∉ K → 0 < φ w) (k : ℕ) (hk : 1 < k) :
    ∃ x t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∃ r : Fin k → ℝ, (∀ i, 0 ≤ r i) ∧
      (∀ i, φ (rayPt x t r i) = 0) ∧ ∑ i, rayPt x t r i = 0 := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).1 hK.isBounded
  have hout' : ∀ w, R < ‖w‖ → 0 < φ w := by
    intro w hw
    apply hout
    intro hwK
    have := hR hwK
    rw [Metric.mem_closedBall, dist_zero_right] at this
    linarith
  have hseq : ∀ m : ℕ, ∃ p : ℝ × ℝ × (Fin k → ℝ),
      p ∈ Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.pi Set.univ (fun _ => Set.Icc 0 R)) ∧
      (∀ i, |φ (rayPt p.1 p.2.1 p.2.2 i)| ≤ 1 / ((m : ℝ) + 1)) ∧
      ∑ i, rayPt p.1 p.2.1 p.2.2 i = 0 := by
    intro m
    obtain ⟨x, t, hx, ht, r, hr, hφr, hs⟩ :=
      approx_core φ hφ h0 R hout' k hk (1 / ((m : ℝ) + 1)) (by positivity)
    exact ⟨(x, t, r), ⟨hx, ht, fun i _ => hr i⟩, hφr, hs⟩
  choose p hpS hpφ hps using hseq
  have hcpt : IsCompact
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.pi Set.univ (fun _ : Fin k => Set.Icc 0 R))) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc))
  obtain ⟨a, haS, ψ, hψ, hlim⟩ := hcpt.tendsto_subseq hpS
  have hpt : ∀ i, Filter.Tendsto (fun m => rayPt (p (ψ m)).1 (p (ψ m)).2.1 (p (ψ m)).2.2 i)
      Filter.atTop (nhds (rayPt a.1 a.2.1 a.2.2 i)) :=
    fun i => ((continuous_rayPt i).tendsto a).comp hlim
  have hzero : ∀ i, φ (rayPt a.1 a.2.1 a.2.2 i) = 0 := by
    intro i
    have h1 : Filter.Tendsto (fun m => |φ (rayPt (p (ψ m)).1 (p (ψ m)).2.1 (p (ψ m)).2.2 i)|)
        Filter.atTop (nhds |φ (rayPt a.1 a.2.1 a.2.2 i)|) :=
      ((continuous_abs.comp hφ).tendsto _).comp (hpt i)
    have h2 : Filter.Tendsto (fun m : ℕ => 1 / (((ψ m : ℕ) : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop
    have h3 := le_of_tendsto_of_tendsto' h1 h2 (fun m => hpφ (ψ m) i)
    exact abs_nonpos_iff.1 h3
  have hsum : ∑ i, rayPt a.1 a.2.1 a.2.2 i = 0 := by
    have h1 : Filter.Tendsto (fun m => ∑ i, rayPt (p (ψ m)).1 (p (ψ m)).2.1 (p (ψ m)).2.2 i)
        Filter.atTop (nhds (∑ i, rayPt a.1 a.2.1 a.2.2 i)) :=
      tendsto_finsetSum _ (fun i _ => hpt i)
    have h2 : (fun m => ∑ i, rayPt (p (ψ m)).1 (p (ψ m)).2.1 (p (ψ m)).2.2 i) = fun _ => 0 := by
      funext m; exact hps (ψ m)
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  obtain ⟨hax, hat, har⟩ := haS
  have har' : ∀ i, 0 ≤ a.2.2 i := fun i => (har i (Set.mem_univ i)).1
  refine ⟨a.1, a.2.1, ?_, hat.2, a.2.2, har', hzero, hsum⟩
  rcases (hat.1).lt_or_eq with h | h
  · exact h
  · exfalso
    have hsum' := hsum
    simp only [rayPt, ← h, zero_mul, zero_div, add_zero] at hsum'
    rw [← Finset.sum_mul] at hsum'
    have hne := Complex.exp_ne_zero (((2 * Real.pi * a.1 : ℝ) : ℂ) * Complex.I)
    have hs0 : (∑ i, (a.2.2 i : ℂ)) = 0 := (mul_eq_zero.1 hsum').resolve_right hne
    have hs0' : ∑ i, a.2.2 i = 0 := by exact_mod_cast hs0
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => har' i)).1 hs0'
    let i0 : Fin k := ⟨0, by omega⟩
    have hz := hzero i0
    simp only [rayPt, hall i0 (Finset.mem_univ _), Complex.ofReal_zero, zero_mul] at hz
    linarith

/-- Planar core: a continuous function negative at the origin and positive outside a compact set
has a zero set containing the vertices of a k-gon with centroid at the origin. -/
theorem planar_core (φ : ℂ → ℝ) (hφ : Continuous φ) (h0 : φ 0 < 0) (K : Set ℂ)
    (hK : IsCompact K) (hout : ∀ w, w ∉ K → 0 < φ w) (k : ℕ) (hk : 1 < k) :
    ∃ w : Fin k → ℂ, Function.Injective w ∧ (∀ i, φ (w i) = 0) ∧ ∑ i, w i = 0 := by
  obtain ⟨x, t, ht0, ht1, r, hr0, hz, hsum⟩ := ray_core φ hφ h0 K hK hout k hk
  refine ⟨fun i => rayPt x t r i, ?_, hz, hsum⟩
  have hrpos : ∀ i, r i ≠ 0 := by
    intro i hi
    have := hz i
    simp only [rayPt] at this
    rw [hi] at this
    simp at this
    linarith
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  intro i j hij
  simp only [rayPt] at hij
  have hn := congrArg (fun z : ℂ => ‖z‖) hij
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (hr0 i), abs_of_nonneg (hr0 j)] at hn
  rw [hn] at hij
  have hrj : (r j : ℂ) ≠ 0 := by exact_mod_cast hrpos j
  have he := mul_left_cancel₀ hrj hij
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  have him := congrArg Complex.im hm
  simp at him
  have hpi : 0 < Real.pi := Real.pi_pos
  have key : t * ((i : ℕ) - (j : ℕ) : ℝ) / k = m := by
    field_simp at him ⊢
    nlinarith [him]
  have hi : ((i : ℕ) : ℝ) < k := by exact_mod_cast i.isLt
  have hj : ((j : ℕ) : ℝ) < k := by exact_mod_cast j.isLt
  have hi0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := by positivity
  have hj0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := by positivity
  have hlt : |t * ((i : ℕ) - (j : ℕ) : ℝ) / k| < 1 := by
    rw [abs_div, abs_mul, abs_of_pos ht0, abs_of_pos hkpos, div_lt_one hkpos]
    have : |((i : ℕ) - (j : ℕ) : ℝ)| < k := by rw [abs_lt]; constructor <;> linarith
    calc t * |((i : ℕ) - (j : ℕ) : ℝ)| ≤ 1 * |((i : ℕ) - (j : ℕ) : ℝ)| := by
          gcongr
      _ < k := by linarith
  rw [key] at hlt
  have hm0 : m = 0 := by
    have : |(m : ℝ)| < 1 := hlt
    rw [abs_lt] at this
    have h1 : (-1 : ℤ) < m := by exact_mod_cast this.1
    have h2 : m < 1 := by exact_mod_cast this.2
    omega
  rw [hm0] at key
  simp at key
  rcases key with (h | h) | h
  · linarith
  · apply Fin.ext
    have : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  · linarith

/-- The frontier of the component of a point in the complement of a closed set lies in the set. -/
theorem closure_diff_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Set E) (hM : IsClosed M) (p : E) (x : E)
    (hx : x ∈ closure (connectedComponentIn Mᶜ p)) (hxU : x ∉ connectedComponentIn Mᶜ p) :
    x ∈ M := by
  by_contra hxM
  have hV : IsOpen (connectedComponentIn Mᶜ x) := hM.isOpen_compl.connectedComponentIn
  have hxV : x ∈ connectedComponentIn Mᶜ x := mem_connectedComponentIn hxM
  obtain ⟨y, hyV, hyU⟩ := mem_closure_iff.1 hx _ hV hxV
  have e1 := connectedComponentIn_eq hyV
  have e2 := connectedComponentIn_eq hyU
  apply hxU
  rw [e2, ← e1]
  exact hxV

end OMA.Sol203390

open OMA.Sol203390

theorem OMA.solution : type_of% @OMA.S_mo_203390.main := by
  intro n hn M hMc _ h0M hbdd k hk
  set U := connectedComponentIn Mᶜ (0 : EuclideanSpace ℝ (Fin n)) with hUdef
  have hMcl : IsClosed M := hMc.isClosed
  have hUo : IsOpen U := hMcl.isOpen_compl.connectedComponentIn
  have h0U : (0 : EuclideanSpace ℝ (Fin n)) ∈ U := mem_connectedComponentIn h0M
  -- the plane embedding
  let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (⟨0, by omega⟩ : Fin n) 1
  let e1 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (⟨1, by omega⟩ : Fin n) 1
  let ι : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := Complex.reLm.smulRight e0 + Complex.imLm.smulRight e1
  have hιapp : ∀ w : ℂ, ι w = w.re • e0 + w.im • e1 := fun w => rfl
  have hιker : LinearMap.ker ι = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro w hw
    rw [hιapp] at hw
    have c0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v (⟨0, by omega⟩ : Fin n)) hw
    have c1 := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v (⟨1, by omega⟩ : Fin n)) hw
    simp [e0, e1, PiLp.add_apply, PiLp.smul_apply] at c0 c1
    exact Complex.ext c0 c1
  have hιinj : Function.Injective ι := LinearMap.ker_eq_bot.1 hιker
  have hιemb : Topology.IsClosedEmbedding ι := LinearMap.isClosedEmbedding_of_injective hιker
  have hιc : Continuous ι := hιemb.continuous
  -- complement of U nonempty
  have hUc : (Uᶜ).Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hne
    have hb : Bornology.IsBounded (Set.univ : Set (EuclideanSpace ℝ (Fin n))) := hne ▸ hbdd
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact NormedSpace.unbounded_univ ℝ (EuclideanSpace ℝ (Fin n)) hb
  have hUne : (U).Nonempty := ⟨0, h0U⟩
  let φ : ℂ → ℝ := fun w => infDist (ι w) U - infDist (ι w) Uᶜ
  have hφc : Continuous φ :=
    ((continuous_infDist_pt U).comp hιc).sub ((continuous_infDist_pt Uᶜ).comp hιc)
  have hφ0 : φ 0 < 0 := by
    have h1 : infDist (ι 0) U = 0 := by rw [map_zero]; exact infDist_zero_of_mem h0U
    have h2 : 0 < infDist (ι 0) Uᶜ := by
      rw [map_zero]
      exact (hUo.isClosed_compl.notMem_iff_infDist_pos hUc).1 (fun h => h h0U)
    simp only [φ]; linarith
  have hKc : IsCompact (closure U) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
  have hout : ∀ w, w ∉ ι ⁻¹' closure U → 0 < φ w := by
    intro w hw
    have hw' : ι w ∉ closure U := hw
    have h1 : 0 < infDist (ι w) U := by
      rw [← infDist_closure]
      exact (isClosed_closure.notMem_iff_infDist_pos hUne.closure).1 hw'
    have h2 : infDist (ι w) Uᶜ = 0 :=
      infDist_zero_of_mem (fun h => hw' (subset_closure h))
    simp only [φ]; linarith
  obtain ⟨w, hwinj, hwz, hwsum⟩ :=
    planar_core φ hφc hφ0 _ (hιemb.isCompact_preimage hKc) hout k hk
  refine ⟨fun i => ι (w i), hιinj.comp hwinj, ?_, ?_⟩
  · intro i
    have hz := hwz i
    have hxU : ι (w i) ∉ U := by
      intro hx
      have h1 : infDist (ι (w i)) U = 0 := infDist_zero_of_mem hx
      have h2 : 0 < infDist (ι (w i)) Uᶜ :=
        (hUo.isClosed_compl.notMem_iff_infDist_pos hUc).1 (fun h => h hx)
      have : φ (w i) < 0 := by simp only [φ]; linarith
      linarith
    have hxcl : ι (w i) ∈ closure U := by
      by_contra hx
      have := hout (w i) hx
      linarith
    exact closure_diff_sub M hMcl 0 _ hxcl hxU
  · simp only
    rw [← map_sum, hwsum, map_zero]
