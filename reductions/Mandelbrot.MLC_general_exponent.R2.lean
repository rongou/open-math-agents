import FormalConjectures.Wikipedia.Mandelbrot
import Mathlib

/-
# Multibrot local connectivity via finite critical orbit tests
Credit: @Ethant35

A center is a parameter where the critical point 0 returns to 0 after
a positive number of iterations. H1 is the center approximation fact
recalled by Buff, Epstein and Koch in Eigenvalues of the Thurston
operator, p. 22. The open difficulty is H2. At stage m it only tests
centers of period at most m, and requires a finite chain whose vertices
pass the first m escape tests. The intermediate vertices need not be
in the Multibrot set. The allowed step is 1/(m+1).

The scale δ must work at every stage. The proof passes from the chains
to nested compact connected neighborhoods of approximations, and uses
nearest frontier points to handle the interior. The converse below
derives H2 from local connectivity without assuming H1.
-/

namespace OMA.R_Mandelbrot_MLC_general_exponent_R2
open Mandelbrot Set Metric Topology Filter Bornology Function

/-- Each frontier point is approximated by centers. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ x ∈ frontier (multibrotSet n), ∀ t : ℝ, 0 < t →
    ∃ (a : ℂ) (p : ℕ), 0 < p ∧ (fun z : ℂ => z ^ n + a)^[p] 0 = 0 ∧ dist a x < t

/-- Nearby centers admit chains confined to a small disk, using only
finitely many iterates at each stage. TransGen is finite reachability. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (m p q : ℕ) (a b : ℂ), 0 < p → p ≤ m → 0 < q → q ≤ m →
      (fun z : ℂ => z ^ n + a)^[p] 0 = 0 →
      (fun z : ℂ => z ^ n + b)^[q] 0 = 0 → dist a b < δ →
      let W := {u : ℂ | dist u a ≤ ε ∧
        ∀ i : ℕ, i ≤ m → ‖(fun z : ℂ => z ^ n + u)^[i] 0‖ ≤ 2}
      Relation.TransGen (fun u v => u ∈ W ∧ v ∈ W ∧ dist u v ≤ 1 / ((m : ℝ) + 1)) a b

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Mandelbrot.MLC_general_exponent.R1.H1.lean#L15-L67 (via LTS Wiki)
lemma small_degrees : ∀ n : ℕ, n ≤ 1 → LocallyConnectedSpace (multibrotSet n) := by
  intro n hn
  have hn_cases : n = 0 ∨ n = 1 := by omega
  rcases hn_cases with rfl | rfl
  · have huniv : multibrotSet 0 = Set.univ := by
      ext c
      simp only [multibrotSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro ht
      rw [← tendsto_norm_atTop_iff_cobounded] at ht
      have hev := (tendsto_atTop.mp ht) (‖(1 : ℂ) + c‖ + 1)
      rw [Filter.eventually_atTop] at hev
      obtain ⟨N, hN⟩ := hev
      have hval : (fun z : ℂ => z ^ 0 + c)^[N + 1] 0 = 1 + c := by
        rw [Function.iterate_succ_apply']
        simp
      have hge := hN (N + 1) (Nat.le_succ N)
      rw [hval] at hge
      linarith
    rw [huniv]
    exact isOpen_univ.locallyConnectedSpace
  · have hsing : multibrotSet 1 = {0} := by
      ext c
      simp only [multibrotSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      have hiter : ∀ k : ℕ, (fun z : ℂ => z ^ 1 + c)^[k] 0 = (k : ℂ) * c := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Function.iterate_succ_apply', ih]
          push_cast; ring
      constructor
      · intro hnot
        by_contra hc
        apply hnot
        rw [← tendsto_norm_atTop_iff_cobounded]
        have hnorm : (fun k : ℕ => ‖(fun z : ℂ => z ^ 1 + c)^[k] 0‖) =
            fun k : ℕ => (k : ℝ) * ‖c‖ := by
          funext k
          rw [hiter k, norm_mul, Complex.norm_natCast]
        rw [hnorm]
        have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
        exact tendsto_natCast_atTop_atTop.atTop_mul_const hcpos
      · rintro rfl ht
        rw [← tendsto_norm_atTop_iff_cobounded] at ht
        have hev := (tendsto_atTop.mp ht) 1
        rw [Filter.eventually_atTop] at hev
        obtain ⟨N, hN⟩ := hev
        have hge := hN N (le_refl N)
        rw [hiter N, mul_zero, norm_zero] at hge
        linarith
    rw [hsing]
    have : Subsingleton ({(0 : ℂ)} : Set ℂ) := Set.subsingleton_singleton.coe_sort
    exact inferInstance

section
variable {A : Type*} [TopologicalSpace A] [T2Space A]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos910.erdos_910.parts.i.R3.H1.lean#L14-L28 (via LTS Wiki)
private theorem preconnected_iInter_of_directed [NormalSpace A]
    {ι : Type*} [Nonempty ι] {K : ι → Set A} (hdir : Directed (· ⊇ ·) K)
    (hcompact : ∀ i, IsCompact (K i)) (hconn : ∀ i, IsConnected (K i)) :
    IsPreconnected (⋂ i, K i) := by
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed
    (isClosed_iInter fun i => (hcompact i).isClosed)]
  intro S T hS hT hcover hdisj
  obtain ⟨U, V, hU, hV, hSU, hTV, hUV⟩ := normal_separation hS hT hdisj
  obtain ⟨i, hi⟩ := exists_subset_nhds_of_isCompact hdir hcompact fun x hx =>
    (hU.union hV).mem_nhds (union_subset_union hSU hTV (hcover hx))
  rcases (hconn i).isPreconnected.subset_or_subset hU hV hUV hi with hiU | hiV
  · exact Or.inl (Disjoint.left_le_of_le_sup_right hcover
      (hUV.mono ((iInter_subset K i).trans hiU) hTV))
  · exact Or.inr (Disjoint.left_le_of_le_sup_left hcover
      (hUV.symm.mono ((iInter_subset K i).trans hiV) hSU))

end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/Mandelbrot.MLC.R1.lean#L16-L22 (via LTS Wiki)
lemma orbit_parameter_continuous (n k : ℕ) :
    Continuous (fun c : ℂ => (fun z => z^n + c)^[k] 0) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact (ih.pow n).add continuous_id

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/Mandelbrot.MLC.R1.lean#L61-L78 (via LTS Wiki)
private lemma locallyConnected_of_component_balls {M : Set ℂ}
    (control : ∀ x ∈ M, ∀ r : ℝ, 0 < r → ∃ d : ℝ, 0 < d ∧
      M ∩ ball x d ⊆ connectedComponentIn (M ∩ ball x r) x) :
    LocallyConnectedSpace M := by
  apply locallyConnectedSpace_iff_connected_subsets.mpr
  intro x U hU
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨d, hd, hdC⟩ := control x x.property r hr
  let C := connectedComponentIn (M ∩ ball (x:ℂ) r) (x:ℂ)
  have hCM : C ⊆ M := (connectedComponentIn_subset _ _).trans inter_subset_left
  refine ⟨((↑) : M → ℂ) ⁻¹' C, Metric.mem_nhds_iff.mpr ⟨d, hd, ?_⟩, ?_, ?_⟩
  · intro y hy
    exact hdC ⟨y.property, hy⟩
  · apply IsInducing.subtypeVal.isPreconnected_image.mp
    rw [Subtype.image_preimage_coe, inter_eq_right.mpr hCM]
    exact isPreconnected_connectedComponentIn
  · intro y hy
    exact hball ((connectedComponentIn_subset _ _ hy).2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/Mandelbrot.MLC.R1.lean#L83-L132 (via LTS Wiki)
-- Adapted to require nearby frontier points to connect in the filled set.
lemma locallyConnected_of_boundary_control {M : Set ℂ} (hM : IsCompact M)
    (control : ∀ x ∈ frontier M, ∀ r : ℝ, 0 < r → ∃ d : ℝ, 0 < d ∧
      frontier M ∩ ball x d ⊆ connectedComponentIn (M ∩ ball x r) x) :
    LocallyConnectedSpace M := by
  apply locallyConnected_of_component_balls
  intro x hx r hr
  by_cases hi : x ∈ interior M
  · obtain ⟨d, hd, hdM⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
    let e := min d r
    have he : 0 < e := lt_min hd hr
    have hsub : ball x e ⊆ M ∩ ball x r :=
      subset_inter ((ball_subset_ball (min_le_left d r)).trans hdM)
        (ball_subset_ball (min_le_right d r))
    exact ⟨e, he, inter_subset_right.trans (Metric.isPreconnected_ball.subset_connectedComponentIn
      (mem_ball_self he) hsub)⟩
  have hxf : x ∈ frontier M := ⟨subset_closure hx, hi⟩
  obtain ⟨d, hd, hdV⟩ := control x hxf r hr
  let A := connectedComponentIn (M ∩ ball x r) x
  have hA : IsPreconnected A := isPreconnected_connectedComponentIn
  have hxA : x ∈ A := mem_connectedComponentIn ⟨hx, mem_ball_self hr⟩
  have hAsub : A ⊆ M ∩ ball x r := connectedComponentIn_subset _ _
  let e := min d r / 2
  refine ⟨e, by dsimp [e]; positivity, ?_⟩
  rintro y ⟨hyM, hxy⟩
  obtain ⟨z, hzf, hz⟩ := hM.exists_mem_frontier_infDist_compl_eq_dist hyM
  have hdist : dist y z ≤ dist y x := by
    rw [← hz, ← infDist_closure]
    rw [frontier_eq_closure_inter_closure] at hxf
    exact infDist_le_dist_of_mem hxf.2
  let B := closedBall y (dist y z)
  have hBM : B ⊆ M := by
    dsimp [B]
    rw [← hz]
    exact (Metric.closedBall_infDist_compl_subset_closure hyM).trans hM.isClosed.closure_subset
  have htriangle {p : ℂ} (hp : p ∈ B) : dist p x < min d r := by
    have hpy : dist p y ≤ dist y z := hp
    have hyx : dist y x < min d r / 2 := hxy
    linarith [dist_triangle p y x]
  have hzB : z ∈ B := by change dist z y ≤ _; rw [dist_comm]
  have hzA : z ∈ A := hdV ⟨hzf, (htriangle hzB).trans_le (min_le_left _ _)⟩
  have hB : IsPreconnected B := Metric.isPreconnected_closedBall
  have hBs : B ⊆ M ∩ ball x r :=
    fun p hp => ⟨hBM hp, (htriangle hp).trans_le (min_le_right _ _)⟩
  exact (hA.union z hzA hzB hB).subset_connectedComponentIn (Or.inl hxA)
    (union_subset hAsub hBs) (Or.inr (mem_closedBall_self dist_nonneg))

lemma orbit_bound {n : ℕ} (hn : 2 ≤ n) {c : ℂ} (hc : c ∈ multibrotSet n) (k : ℕ) :
    ‖(fun z : ℂ => z ^ n + c)^[k] 0‖ ≤ 2 := by
  rw [multibrotSet_eq hn] at hc
  have hreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : ((n : ℝ) - 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  exact (hc k).trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hr).trans_eq
    (Real.rpow_one _))

lemma multibrot_compact {n : ℕ} (hn : 2 ≤ n) : IsCompact (multibrotSet n) := by
  have hb : multibrotSet n ⊆ closedBall (0 : ℂ) 2 := by
    intro c hc
    simpa [Metric.mem_closedBall, zero_pow (show n ≠ 0 by omega)] using orbit_bound hn hc 1
  apply (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset _ hb
  rw [multibrotSet_eq hn, ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le (orbit_parameter_continuous n i).norm continuous_const

lemma center_mem {n p : ℕ} {a : ℂ} (hp : 0 < p)
    (hc : (fun z : ℂ => z ^ n + a)^[p] 0 = 0) : a ∈ multibrotSet n := by
  intro ht
  rw [← tendsto_norm_atTop_iff_cobounded] at ht
  obtain ⟨k, hk⟩ := eventually_atTop.1 (tendsto_atTop.1 ht 1)
  have he : (fun z : ℂ => z ^ n + a)^[p * k] 0 = 0 :=
    (show IsPeriodicPt (fun z : ℂ => z ^ n + a) p 0 from hc).mul_const k
  have h := hk (p * k) (Nat.le_mul_of_pos_left k hp)
  rw [he, norm_zero] at h
  norm_num at h

/-- In a preconnected set, every two points are joined by a finite
chain of arbitrarily small steps. -/
lemma small_steps {U W : Set ℂ} (hU : IsPreconnected U) (hsub : U ⊆ W)
    {a b : ℂ} (ha : a ∈ U) (hb : b ∈ U) {η : ℝ} (hη : 0 < η) :
    Relation.TransGen (fun u v => u ∈ W ∧ v ∈ W ∧ dist u v ≤ η) a b := by
  let R : ℂ → ℂ → Prop := fun u v => u ∈ W ∧ v ∈ W ∧ dist u v ≤ η
  have rev {u v} (h : R u v) : R v u := ⟨h.2.1, h.1, by rw [dist_comm]; exact h.2.2⟩
  have sym {u v} (h : Relation.TransGen R u v) : Relation.TransGen R v u := by
    induction h with
    | single h => exact .single (rev h)
    | tail _ h ih => exact .head (rev h) ih
  apply hU.induction₂ (Relation.TransGen R) _ (fun _ _ _ _ _ _ h h' => h.trans h')
    (fun _ _ _ _ h => sym h) ha hb
  intro u hu
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds u hη)]
    with v hv hv'
  exact .single ⟨hsub hu, hsub hv, by rw [dist_comm]; exact (mem_ball.mp hv').le⟩

/-- Necessity of the finite-orbit chain test. The Lebesgue number
is taken on the compact Multibrot set, independently of the stage. -/
theorem chains_of_local (h : type_of% @Mandelbrot.MLC_general_exponent) : H2 := by
  intro n hn ε hε
  let M := multibrotSet n
  let : CompactSpace M := isCompact_iff_compactSpace.mp (multibrot_compact hn)
  let : LocallyConnectedSpace M := h n
  let C := fun x : M => connectedComponentIn (ball x (ε/2)) x
  have hopen (x : M) : IsOpen (C x) := isOpen_ball.connectedComponentIn
  have hcover : (univ : Set M) ⊆ ⋃ x, C x :=
    fun x _ => mem_iUnion.mpr ⟨x, mem_connectedComponentIn (mem_ball_self (by positivity))⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hopen hcover
  refine ⟨δ, hδ, ?_⟩
  intro m p q a b hp _ hq _ ha hb hab
  let a' : M := ⟨a, center_mem hp ha⟩
  let b' : M := ⟨b, center_mem hq hb⟩
  obtain ⟨x, hx⟩ := hleb a' (mem_univ _)
  have hac : a' ∈ C x := hx (mem_ball_self hδ)
  have hbc : b' ∈ C x := hx (show dist b a < δ by rwa [dist_comm])
  let U := ((↑) : M → ℂ) '' C x
  have hU : IsPreconnected U :=
    isPreconnected_connectedComponentIn.image _ continuous_subtype_val.continuousOn
  apply small_steps hU _ (show a ∈ U from ⟨a', hac, rfl⟩)
    (show b ∈ U from ⟨b', hbc, rfl⟩) (by positivity)
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨?_, fun i _ => orbit_bound hn y.property i⟩
  have hyx : dist (y : ℂ) (x : ℂ) < ε / 2 := connectedComponentIn_subset (ball x (ε/2)) x hy
  have hax : dist a (x : ℂ) < ε / 2 := connectedComponentIn_subset (ball x (ε/2)) x hac
  linarith [dist_triangle_right (y : ℂ) a (x : ℂ)]

/-- A finite chain gives an actual connection as soon as one can
thicken its vertices by the step size within the ambient set. -/
lemma chain_in_component {W Y : Set ℂ} {x a b : ℂ} {η : ℝ}
    (hη : 0 ≤ η) (hx : x ∈ closedBall a η)
    (thick : ∀ u ∈ W, closedBall u η ⊆ Y)
    (chain : Relation.TransGen (fun u v => u ∈ W ∧ v ∈ W ∧ dist u v ≤ η) a b) :
    closedBall b η ⊆ connectedComponentIn Y x := by
  have step {u v : ℂ} (hu : closedBall u η ⊆ connectedComponentIn Y x)
      (hv : v ∈ W) (h : dist u v ≤ η) : closedBall v η ⊆ connectedComponentIn Y x := by
    have hvc := hu (show v ∈ closedBall u η from by rw [mem_closedBall, dist_comm]; exact h)
    rw [connectedComponentIn_eq hvc]
    exact Metric.isPreconnected_closedBall.subset_connectedComponentIn
      (mem_closedBall_self hη) (thick v hv)
  induction chain with
  | single h =>
    exact step (Metric.isPreconnected_closedBall.subset_connectedComponentIn hx
      (thick a h.1)) h.2.1 h.2.2
  | tail _ h ih => exact step ih h.2.1 h.2.2

/-- Components commute with this decreasing compact intersection.
Use closures so no relative closedness assumption is needed. -/
lemma limit_component {K : ℕ → Set ℂ} {x y : ℂ} (hd : Antitone K)
    (hc : ∀ m, IsCompact (K m)) (hy : ∀ m, y ∈ connectedComponentIn (K m) x) :
    y ∈ connectedComponentIn (⋂ m, K m) x := by
  let C := fun m => closure (connectedComponentIn (K m) x)
  have hsub (m) : C m ⊆ K m :=
    closure_minimal (connectedComponentIn_subset _ _) (hc m).isClosed
  have hC : Antitone C := fun _ _ h => closure_mono (connectedComponentIn_mono x (hd h))
  have hk (m) : IsCompact (C m) := (hc m).of_isClosed_subset isClosed_closure (hsub m)
  have hconn (m) : IsConnected (C m) :=
    IsConnected.closure ⟨⟨y, hy m⟩, isPreconnected_connectedComponentIn⟩
  have H := preconnected_iInter_of_directed hC.directed_ge hk hconn
  have hx : x ∈ ⋂ m, C m := mem_iInter.mpr fun m =>
    subset_closure (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨y, hy m⟩))
  exact H.subset_connectedComponentIn hx (iInter_mono hsub)
    (mem_iInter.mpr fun m => subset_closure (hy m))

/-- A point lying arbitrarily close to longer and longer surviving
orbits passes every fixed escape test, by continuity at that fixed time. -/
lemma limit_survives (n : ℕ) {z : ℂ}
    (h : ∀ m : ℕ, z ∈ cthickening (1 / ((m : ℝ) + 1))
      {u : ℂ | ∀ i : ℕ, i ≤ m → ‖(fun w : ℂ => w ^ n + u)^[i] 0‖ ≤ 2}) :
    z ∈ multibrotSet n := by
  intro ht
  rw [← tendsto_norm_atTop_iff_cobounded] at ht
  obtain ⟨i, hi⟩ := (tendsto_atTop.1 ht 3).exists
  let A := {u : ℂ | ‖(fun w : ℂ => w ^ n + u)^[i] 0‖ ≤ 2}
  have hc : IsClosed A := isClosed_le (orbit_parameter_continuous n i).norm continuous_const
  have hz : z ∉ closure A := by
    rw [hc.closure_eq]
    exact fun h' => (by norm_num : ¬ (3 : ℝ) ≤ 2) (hi.trans h')
  have htend : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hev := htend.eventually (eventually_notMem_cthickening_of_infEDist_pos hz)
  obtain ⟨m, hm, hm'⟩ := ((eventually_ge_atTop i).and hev).exists
  have sub : {u : ℂ | ∀ j : ℕ, j ≤ m → ‖(fun w : ℂ => w ^ n + u)^[j] 0‖ ≤ 2} ⊆ A :=
    fun _ hu => hu i hm
  exact hm' (cthickening_subset_of_subset _ sub (h m))

lemma mesh_anti : Antitone (fun i : ℕ => 1 / ((i : ℝ) + 1)) := by
  intro i j hij
  exact one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (by exact_mod_cast hij : (i : ℝ) ≤ (j : ℝ)) _)

/-- Given a desired finite depth i, choose centers first, then raise
the test stage m to include their periods. No rate of approximation of
frontier points by centers is needed. -/
theorem boundary_control (approx : H1) (chains : H2) {n : ℕ} (hn : 2 ≤ n)
    (x : ℂ) (hx : x ∈ frontier (multibrotSet n)) (r : ℝ) (hr : 0 < r) :
    ∃ d : ℝ, 0 < d ∧ frontier (multibrotSet n) ∩ ball x d ⊆
      connectedComponentIn (multibrotSet n ∩ ball x r) x := by
  obtain ⟨δ, hδ, reach⟩ := chains n hn (r/8) (by positivity)
  refine ⟨δ/4, by positivity, ?_⟩
  rintro y ⟨hy, hyx⟩
  have hyx' : dist y x < δ / 4 := hyx
  let S := fun i : ℕ => {u : ℂ | ∀ k : ℕ, k ≤ i → ‖(fun z : ℂ => z ^ n + u)^[k] 0‖ ≤ 2}
  let K := fun i : ℕ => closedBall x (r/2) ∩ cthickening (1 / ((i : ℝ) + 1)) (S i)
  have hdec : Antitone K := by
    intro i j hij u hu
    exact ⟨hu.1, cthickening_mono (mesh_anti hij) (S i)
      (cthickening_subset_of_subset _ (show S j ⊆ S i from
        fun _ hv k hk => hv k (hk.trans hij)) hu.2)⟩
  have hk (i) : IsCompact (K i) :=
    (isCompact_closedBall x (r/2)).inter_right isClosed_cthickening
  have sub : (⋂ i, K i) ⊆ multibrotSet n ∩ ball x r := by
    intro z hz
    have hi := mem_iInter.mp hz
    have hdist : dist z x ≤ r/2 := (hi 0).1
    exact ⟨limit_survives n (fun i => (hi i).2), mem_ball.mpr (by linarith)⟩
  apply connectedComponentIn_mono x sub
  apply limit_component hdec hk
  intro i
  let η := min (r/8) (1 / ((i : ℝ) + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hηr : η ≤ r/8 := min_le_left _ _
  have hηi : η ≤ 1 / ((i : ℝ) + 1) := min_le_right _ _
  obtain ⟨a, p, hp, ha, hax⟩ := approx n hn x hx (min η (δ/4)) (by positivity)
  obtain ⟨b, q, hq, hb, hby⟩ := approx n hn y hy (min η (δ/4)) (by positivity)
  obtain ⟨hax', haxδ⟩ := lt_min_iff.mp hax
  obtain ⟨hby', hbyδ⟩ := lt_min_iff.mp hby
  have hab : dist a b < δ := by
    linarith [dist_triangle_right a b x, dist_triangle b y x]
  obtain ⟨l, hl⟩ := exists_nat_one_div_lt hη
  let m := p + q + i + l
  have him : i ≤ m := by dsimp [m]; omega
  have hstep : 1 / ((m : ℝ) + 1) ≤ η :=
    (mesh_anti (show l ≤ m by dsimp [m]; omega)).trans hl.le
  let W := {u : ℂ | dist u a ≤ r/8 ∧ u ∈ S m}
  have thick : ∀ u ∈ W, closedBall u η ⊆ K i := by
    intro u hu z hz
    have hzu : dist z u ≤ η := hz
    have hua : dist u a ≤ r/8 := hu.1
    have hui : u ∈ S i := fun k hki => hu.2 k (hki.trans him)
    refine ⟨mem_closedBall.mpr ?_, closedBall_subset_cthickening hui _ ?_⟩
    · linarith [dist_triangle z u x, dist_triangle u a x]
    · exact hzu.trans hηi
  have chain := reach m p q a b hp (by dsimp [m]; omega) hq (by dsimp [m]; omega) ha hb hab
  have lift : Relation.TransGen (fun u v => u ∈ W ∧ v ∈ W ∧ dist u v ≤ η) a b := by
    apply Relation.TransGen.mono _ a b chain
    intro u v h
    exact ⟨h.1, h.2.1, h.2.2.trans hstep⟩
  have hxa : x ∈ closedBall a η := by rw [mem_closedBall, dist_comm]; exact hax'.le
  have hyb : y ∈ closedBall b η := by rw [mem_closedBall, dist_comm]; exact hby'.le
  exact chain_in_component hη.le hxa thick lift hyb

theorem main : H1 → H2 → type_of% @Mandelbrot.MLC_general_exponent := by
  intro approx chains n
  by_cases hn : 2 ≤ n
  · exact locallyConnected_of_boundary_control (multibrot_compact hn) (boundary_control approx chains hn)
  · exact small_degrees n (by omega)

end OMA.R_Mandelbrot_MLC_general_exponent_R2
