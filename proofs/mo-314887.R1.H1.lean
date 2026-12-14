import OMAReductions.R_mo_314887_R1
import Mathlib

/-!
# Mary Ellen Rudin's Theorem: `□ℝ^ω` is normal under the Continuum Hypothesis

-- Credit: @bigdegenenergy

We prove `OMA.R_mo_314887_R1.H1`, i.e., that under the Continuum Hypothesis (`𝔠 = ℵ₁`), `ℝ^ω`
equipped with the box topology is a normal topological space.

Following Kenneth Kunen's nabla-product method (*Trans. Amer. Math. Soc.* 240 (1978), 307–316):
1. Equip `Box := ℕ → ℝ` with `boxTopology`, show its defining boxes form a topological basis, and
   deduce `RegularSpace Box`.
2. Quotient `Box` by eventual equality (`x ≈ y ↔ ∃ N, ∀ n ≥ N, x n = y n`) to obtain `q : Box → Nabla`.
3. Show `q` is both an open map and a closed map (via finite-dimensional compact slices
   `∏_{i < N} [y_i - N, y_i + N] × {y_{≥ N}}`), and that each fiber `q ⁻¹' {p}` is σ-compact.
4. Deduce that `Nabla` is a regular P-space (countable intersections of open sets are open), hence
   has a basis of clopen sets.
5. Under `𝔠 = ℵ₁`, `#Nabla ≤ ℵ₁` embeds `Nabla` into `(Cardinal.aleph 1).ord.ToType`, whose initial
   segments are countable, refining any open cover `{O p}` of `Nabla` by pairwise disjoint open sets.
6. Separate disjoint closed sets `A, B ⊆ Box` along each σ-compact fiber via
   `hasSeparatingCovers_iff_separatedNhds`, push the separation to an open neighborhood `O p ∋ p`
   using `IsClosedMap q`, and glue along the disjoint open refinement.
-/

namespace BoxRudin

open Set Filter Topology TopologicalSpace

/-- Type synonym for `ℕ → ℝ` carrying the box topology, avoiding diamond clashes with `Pi.topologicalSpace`. -/
def Box : Type := ℕ → ℝ

instance : TopologicalSpace Box := OMA.S_mo_314887.boxTopology

/-- Coordinatewise box in `Box`. -/
def boxOf (U : ℕ → Set ℝ) : Set Box :=
  {x : Box | ∀ n, x n ∈ U n}

lemma boxOf_eq_univ_pi (U : ℕ → Set ℝ) : boxOf U = (Set.pi Set.univ U : Set (ℕ → ℝ)) := by
  ext x
  exact ⟨fun h n _ => h n, fun h n => h n trivial⟩

/-- The family of open boxes generating `boxTopology`. -/
def boxBasis : Set (Set Box) :=
  {B | ∃ U : ℕ → Set ℝ, (∀ n, IsOpen (U n)) ∧ B = boxOf U}

lemma isTopologicalBasis_boxBasis : IsTopologicalBasis boxBasis where
  exists_subset_inter := by
    rintro _ ⟨U, hU, rfl⟩ _ ⟨V, hV, rfl⟩ x ⟨hxU, hxV⟩
    refine ⟨boxOf (fun n => U n ∩ V n), ⟨fun n => U n ∩ V n, fun n => (hU n).inter (hV n), rfl⟩, ?_, ?_⟩
    · exact fun n => ⟨hxU n, hxV n⟩
    · exact fun z hz => ⟨fun n => (hz n).1, fun n => (hz n).2⟩
  sUnion_eq := by
    ext x
    simp only [mem_sUnion, mem_univ, iff_true]
    exact ⟨boxOf (fun _ => Set.univ), ⟨fun _ => Set.univ, fun _ => isOpen_univ, rfl⟩, fun _ => trivial⟩
  eq_generateFrom := by
    change OMA.S_mo_314887.boxTopology = generateFrom boxBasis
    unfold OMA.S_mo_314887.boxTopology boxBasis
    congr 1
    ext B
    constructor
    · rintro ⟨U, hU, rfl⟩
      exact ⟨U, hU, (boxOf_eq_univ_pi U).symm⟩
    · rintro ⟨U, hU, rfl⟩
      exact ⟨U, hU, boxOf_eq_univ_pi U⟩

lemma isOpen_box {U : ℕ → Set ℝ} (hU : ∀ n, IsOpen (U n)) : IsOpen (boxOf U) :=
  isTopologicalBasis_boxBasis.isOpen ⟨U, hU, rfl⟩

lemma isOpen_iff_box {W : Set Box} :
    IsOpen W ↔ ∀ x ∈ W, ∃ U : ℕ → Set ℝ, (∀ n, IsOpen (U n)) ∧ x ∈ boxOf U ∧ boxOf U ⊆ W := by
  rw [isTopologicalBasis_boxBasis.isOpen_iff]
  constructor
  · intro h x hx
    rcases h x hx with ⟨_, ⟨U, hU, rfl⟩, hxU, hUW⟩
    exact ⟨U, hU, hxU, hUW⟩
  · intro h x hx
    rcases h x hx with ⟨U, hU, hxU, hUW⟩
    exact ⟨boxOf U, ⟨U, hU, rfl⟩, hxU, hUW⟩

lemma continuous_coord (n : ℕ) : Continuous (fun x : Box => x n) := by
  rw [continuous_def]
  intro V hV
  have h_eq : ((fun x : Box => x n) ⁻¹' V) = boxOf (fun m => if m = n then V else Set.univ) := by
    ext x
    constructor
    · intro hx m
      dsimp
      split_ifs with hmn
      · exact hmn ▸ hx
      · trivial
    · intro hx
      have hxn := hx n
      simpa using hxn
  rw [h_eq]
  exact isOpen_box fun m => by split_ifs <;> [exact hV; exact isOpen_univ]

lemma isClosed_box {C : ℕ → Set ℝ} (hC : ∀ n, IsClosed (C n)) : IsClosed (boxOf C) := by
  have h_eq : boxOf C = ⋂ n : ℕ, (fun x : Box => x n) ⁻¹' (C n) := by
    ext x
    simp [boxOf]
  rw [h_eq]
  exact isClosed_iInter fun n => (hC n).preimage (continuous_coord n)

instance : RegularSpace Box := by
  refine RegularSpace.of_exists_mem_nhds_isClosed_subset fun x W hW => ?_
  rcases mem_nhds_iff.mp hW with ⟨W₀, hW₀W, hW₀_open, hxW₀⟩
  rcases isOpen_iff_box.mp hW₀_open x hxW₀ with ⟨U, hU, hxU, hUW₀⟩
  have h_ball : ∀ n, ∃ r : ℝ, 0 < r ∧ Metric.closedBall (x n) r ⊆ U n := fun n => by
    rcases Metric.isOpen_iff.mp (hU n) (x n) (hxU n) with ⟨ε, hε, hεU⟩
    exact ⟨ε / 2, half_pos hε, (Metric.closedBall_subset_ball (half_lt_self hε)).trans hεU⟩
  choose r hr_pos hr_sub using h_ball
  let V : Set Box := boxOf (fun n => Metric.ball (x n) (r n))
  let K : Set Box := boxOf (fun n => Metric.closedBall (x n) (r n))
  have hV_open : IsOpen V := isOpen_box fun n => Metric.isOpen_ball
  have hxV : x ∈ V := fun n => Metric.mem_ball_self (hr_pos n)
  have hVK : V ⊆ K := fun z hz n => Metric.ball_subset_closedBall (hz n)
  have hK_closed : IsClosed K := isClosed_box fun n => Metric.isClosed_closedBall
  have hKU : K ⊆ boxOf U := fun z hz n => hr_sub n (hz n)
  have hKW : K ⊆ W := hKU.trans (hUW₀.trans hW₀W)
  exact ⟨K, mem_of_superset (hV_open.mem_nhds hxV) hVK, hK_closed, hKW⟩

/-- Setoid of eventual equality on `Box`. -/
instance evEqSetoid : Setoid Box where
  r x y := ∃ N : ℕ, ∀ n ≥ N, x n = y n
  iseqv :=
    { refl := fun _ => ⟨0, fun _ _ => rfl⟩
      symm := fun ⟨N, hN⟩ => ⟨N, fun n hn => (hN n hn).symm⟩
      trans := fun ⟨N₁, h₁⟩ ⟨N₂, h₂⟩ =>
        ⟨max N₁ N₂, fun n hn => (h₁ n ((le_max_left _ _).trans hn)).trans
          (h₂ n ((le_max_right _ _).trans hn))⟩ }

/-- Kunen's nabla product `∇ℝ^ω`. -/
def Nabla : Type := Quotient evEqSetoid

instance : TopologicalSpace Nabla := instTopologicalSpaceQuotient

/-- The quotient map `q : □ℝ^ω → ∇ℝ^ω`. -/
def q : Box → Nabla := Quotient.mk'

lemma continuous_q : Continuous q := continuous_quotient_mk'

lemma isOpen_nabla_iff {S : Set Nabla} : IsOpen S ↔ IsOpen (q ⁻¹' S) := isOpen_coinduced

lemma isClosed_nabla_iff {S : Set Nabla} : IsClosed S ↔ IsClosed (q ⁻¹' S) := by
  rw [← isOpen_compl_iff, isOpen_nabla_iff, preimage_compl, isOpen_compl_iff]

lemma q_eq_iff {x y : Box} : q x = q y ↔ ∃ N : ℕ, ∀ n ≥ N, x n = y n := Quotient.eq'

lemma q_surjective : Function.Surjective q := Quotient.mk'_surjective

lemma isOpenMap_q : IsOpenMap q := by
  intro W hW
  rw [isOpen_nabla_iff, isOpen_iff_box]
  rintro y ⟨x, hxW, hxy⟩
  rcases q_eq_iff.mp hxy with ⟨N, hN⟩
  rcases isOpen_iff_box.mp hW x hxW with ⟨U, hU, hxU, hUW⟩
  refine ⟨fun n => if n < N then Set.univ else U n,
    fun n => by dsimp; split_ifs <;> [exact isOpen_univ; exact hU n],
    fun n => ?_, fun z hz => ?_⟩
  · dsimp
    split_ifs with hn
    · trivial
    · rw [← hN n (le_of_not_gt hn)]
      exact hxU n
  · let z' : Box := fun n => if n < N then x n else z n
    have hz'U : z' ∈ boxOf U := by
      intro n
      dsimp [z']
      split_ifs with hn
      · exact hxU n
      · have hzn := hz n
        simpa [hn] using hzn
    refine ⟨z', hUW hz'U, q_eq_iff.mpr ⟨N, fun n hn => ?_⟩⟩
    dsimp [z']
    rw [if_neg (not_lt.mpr hn)]

lemma exists_nat_bound (x y : Box) : ∀ N₀ : ℕ, ∃ M : ℕ, ∀ n < N₀, |x n - y n| ≤ M
  | 0 => ⟨0, fun _ hn => absurd hn (Nat.not_lt_zero _)⟩
  | N₀ + 1 => by
    rcases exists_nat_bound x y N₀ with ⟨M, hM⟩
    rcases exists_nat_ge |x N₀ - y N₀| with ⟨K, hK⟩
    refine ⟨max M K, fun n hn => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
    · exact (hM n hlt).trans (Nat.cast_le.mpr (le_max_left _ _))
    · exact hK.trans (Nat.cast_le.mpr (le_max_right _ _))

/-- Embedding of the first `N` coordinates into `Box` with tail fixed to `y`. -/
def emb (y : Box) (N : ℕ) (f : Fin N → ℝ) : Box :=
  fun n => if h : n < N then f ⟨n, h⟩ else y n

lemma continuous_emb (y : Box) (N : ℕ) : Continuous (emb y N) := by
  rw [continuous_def]
  intro W hW
  rw [isOpen_iff_mem_nhds]
  intro f hf
  rcases isOpen_iff_box.mp hW (emb y N f) hf with ⟨U, hU, hfU, hUW⟩
  let V : Set (Fin N → ℝ) := Set.pi Set.univ (fun i : Fin N => U i.1)
  have hV_open : IsOpen V := isOpen_set_pi Set.finite_univ fun i _ => hU i.1
  have hfV : f ∈ V := by
    intro i _
    have hfi : emb y N f i.1 ∈ U i.1 := hfU i.1
    simpa [emb, i.2] using hfi
  refine mem_of_superset (hV_open.mem_nhds hfV) fun g hg => hUW fun n => ?_
  dsimp [emb]
  split_ifs with hn
  · exact hg ⟨n, hn⟩ trivial
  · have hfn : emb y N f n ∈ U n := hfU n
    simpa [emb, hn] using hfn

/-- Compact slice of the fiber of `y` at stage `N`. -/
def slice (y : Box) (N : ℕ) : Set Box :=
  emb y N '' Set.pi Set.univ (fun i : Fin N => Set.Icc (y i.1 - N) (y i.1 + N))

lemma isCompact_slice (y : Box) (N : ℕ) : IsCompact (slice y N) :=
  (isCompact_univ_pi fun _ => isCompact_Icc).image (continuous_emb y N)

lemma mem_slice_iff {y z : Box} {N : ℕ} :
    z ∈ slice y N ↔
      (∀ n < N, z n ∈ Set.Icc (y n - N) (y n + N)) ∧ (∀ n ≥ N, z n = y n) := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨fun n hn => ?_, fun n hn => ?_⟩
    · simpa [emb, hn] using hf ⟨n, hn⟩ trivial
    · simp [emb, not_lt.mpr hn]
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => z i.1, fun i _ => h1 i.1 i.2, ?_⟩
    funext n
    dsimp [emb]
    split_ifs with hn
    · rfl
    · exact (h2 n (le_of_not_gt hn)).symm

lemma iUnion_slice_eq_fiber (y : Box) : (⋃ N : ℕ, slice y N) = q ⁻¹' {q y} := by
  ext z
  simp only [mem_iUnion, mem_preimage, mem_singleton_iff, q_eq_iff, mem_slice_iff]
  constructor
  · rintro ⟨N, _, h2⟩
    exact ⟨N, h2⟩
  · rintro ⟨N₀, hN₀⟩
    rcases exists_nat_bound z y N₀ with ⟨M, hM⟩
    let N := max N₀ M
    refine ⟨N, fun n hn => ?_, fun n hn => hN₀ n ((le_max_left _ _).trans hn)⟩
    have hN_nonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    by_cases hn₀ : n < N₀
    · have hle : |z n - y n| ≤ (N : ℝ) :=
        (hM n hn₀).trans (Nat.cast_le.mpr (le_max_right _ _))
      rw [abs_sub_le_iff] at hle
      exact ⟨by linarith, by linarith⟩
    · rw [hN₀ n (le_of_not_gt hn₀)]
      exact ⟨by linarith, by linarith⟩

lemma isClosedMap_q : IsClosedMap q := by
  intro F hF
  rw [isClosed_nabla_iff, ← isOpen_compl_iff, isOpen_iff_box]
  intro y hy
  have hyF : ∀ z ∈ F, q z ≠ q y := by
    intro z hz hzy
    apply hy
    exact ⟨z, hz, hzy⟩
  have h_stage : ∀ N : ℕ, ∃ V : ℕ → Set ℝ, (∀ n, IsOpen (V n)) ∧ (∀ n ≥ N, y n ∈ V n) ∧
      ∀ z : Box, (∀ n < N, z n ∈ Set.Icc (y n - N) (y n + N)) →
        (∀ n ≥ N, z n ∈ V n) → z ∉ F := by
    intro N
    let K : Set (Fin N → ℝ) := Set.pi Set.univ (fun i : Fin N => Set.Icc (y i.1 - N) (y i.1 + N))
    have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
    have h_pt : ∀ w : Fin N → ℝ, ∃ U : ℕ → Set ℝ, (∀ n, IsOpen (U n)) ∧
        (emb y N w ∈ Fᶜ → emb y N w ∈ boxOf U ∧ boxOf U ⊆ Fᶜ) := by
      intro w
      by_cases hw : emb y N w ∈ Fᶜ
      · rcases isOpen_iff_box.mp hF.isOpen_compl (emb y N w) hw with ⟨U, hU, hwU, hUF⟩
        exact ⟨U, hU, fun _ => ⟨hwU, hUF⟩⟩
      · exact ⟨fun _ => Set.univ, fun _ => isOpen_univ, fun h => absurd h hw⟩
    choose U hU_open hU_prop using h_pt
    have h_mem_compl : ∀ w : Fin N → ℝ, emb y N w ∈ Fᶜ := by
      intro w hwF
      apply hyF (emb y N w) hwF
      exact q_eq_iff.mpr ⟨N, fun n hn => by simp [emb, not_lt.mpr hn]⟩
    have h_cov : K ⊆ ⋃ w : Fin N → ℝ, Set.pi Set.univ (fun i : Fin N => U w i.1) := by
      intro w _
      refine mem_iUnion.mpr ⟨w, fun i _ => ?_⟩
      have h := (hU_prop w (h_mem_compl w)).1 i.1
      simpa [emb, i.2] using h
    rcases hK.elim_finite_subcover (fun w => Set.pi Set.univ (fun i : Fin N => U w i.1))
      (fun w => isOpen_set_pi Set.finite_univ fun i _ => hU_open w i.1) h_cov with ⟨S, hSK⟩
    refine ⟨fun n => ⋂ w ∈ S, U w n,
      fun n => isOpen_biInter_finset fun w _ => hU_open w n,
      fun n hn => mem_iInter₂.mpr fun w _ => ?_,
      fun z hz_lt hz_ge hzF => ?_⟩
    · have h := (hU_prop w (h_mem_compl w)).1 n
      simpa [emb, not_lt.mpr hn] using h
    · let w₀ : Fin N → ℝ := fun i => z i.1
      have hw₀K : w₀ ∈ K := fun i _ => hz_lt i.1 i.2
      rcases mem_iUnion₂.mp (hSK hw₀K) with ⟨w, hwS, hw₀U⟩
      have hzU : z ∈ boxOf (U w) := by
        intro n
        by_cases hn : n < N
        · exact hw₀U ⟨n, hn⟩ trivial
        · exact (mem_iInter₂.mp (hz_ge n (le_of_not_gt hn))) w hwS
      exact (hU_prop w (h_mem_compl w)).2 hzU hzF
  choose V hV_open hV_mem hV_disj using h_stage
  let U : ℕ → Set ℝ := fun n => Metric.ball (y n) 1 ∩ ⋂ N ∈ Finset.range (n + 1), V N n
  refine ⟨U,
    fun n => Metric.isOpen_ball.inter (isOpen_biInter_finset fun N _ => hV_open N n),
    fun n => ⟨Metric.mem_ball_self zero_lt_one,
      mem_iInter₂.mpr fun N hN => hV_mem N n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hN))⟩,
    fun w hw => ?_⟩
  rintro ⟨z, hzF, hzw⟩
  rcases q_eq_iff.mp hzw with ⟨N₀, hN₀⟩
  rcases exists_nat_bound z y N₀ with ⟨M, hM⟩
  let N := max (max N₀ M) 1
  apply hV_disj N z _ _ hzF
  · intro n hn
    by_cases hn₀ : n < N₀
    · have hle : |z n - y n| ≤ (N : ℝ) :=
        (hM n hn₀).trans (Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_left _ _)))
      rw [abs_sub_le_iff] at hle
      exact ⟨by linarith, by linarith⟩
    · have hzw_eq : z n = w n := hN₀ n (le_of_not_gt hn₀)
      have hw_ball : w n ∈ Metric.ball (y n) 1 := (hw n).1
      rw [Metric.mem_ball, Real.dist_eq, ← hzw_eq] at hw_ball
      have h1N : (1 : ℝ) ≤ N := by exact_mod_cast le_max_right (max N₀ M) 1
      have hle : |z n - y n| ≤ (N : ℝ) := hw_ball.le.trans h1N
      rw [abs_sub_le_iff] at hle
      exact ⟨by linarith, by linarith⟩
  · intro n hn
    have hn₀ : N₀ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
    rw [hN₀ n hn₀]
    exact mem_iInter₂.mp (hw n).2 N (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))

lemma isOpen_iInter_nat_nabla (O : ℕ → Set Nabla) (hO : ∀ k, IsOpen (O k)) :
    IsOpen (⋂ k : ℕ, O k) := by
  rw [isOpen_nabla_iff, preimage_iInter, isOpen_iff_box]
  intro x hx
  have h_box : ∀ k : ℕ, ∃ U : ℕ → Set ℝ, (∀ n, IsOpen (U n)) ∧ x ∈ boxOf U ∧
      boxOf U ⊆ q ⁻¹' O k := fun k =>
    isOpen_iff_box.mp (isOpen_nabla_iff.mp (hO k)) x (mem_iInter.mp hx k)
  choose U hU_open hxU hUO using h_box
  refine ⟨fun n => ⋂ k ∈ Finset.range (n + 1), U k n,
    fun n => isOpen_biInter_finset fun k _ => hU_open k n,
    fun n => mem_iInter₂.mpr fun k _ => hxU k n,
    fun y hy => mem_iInter.mpr fun k => ?_⟩
  let y' : Box := fun n => if n < k then x n else y n
  have hy'U : y' ∈ boxOf (U k) := by
    intro n
    dsimp [y']
    split_ifs with hn
    · exact hxU k n
    · exact mem_iInter₂.mp (hy n) k (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_of_not_gt hn)))
  have hq_eq : q y = q y' := q_eq_iff.mpr ⟨k, fun n hn => by simp [y', not_lt.mpr hn]⟩
  have hy'O : q y' ∈ O k := hUO k hy'U
  show q y ∈ O k
  rwa [hq_eq]

lemma isOpen_iInter_countable_nabla {ι : Type*} [Countable ι] (O : ι → Set Nabla)
    (hO : ∀ i, IsOpen (O i)) : IsOpen (⋂ i : ι, O i) := by
  rcases isEmpty_or_nonempty ι with h_emp | h_nonemp
  · simp [iInter_of_empty]
  · rcases exists_surjective_nat ι with ⟨f, hf⟩
    have h_eq : (⋂ i : ι, O i) = ⋂ n : ℕ, O (f n) := (hf.iInter_comp O).symm
    rw [h_eq]
    exact isOpen_iInter_nat_nabla (fun n => O (f n)) (fun n => hO (f n))

lemma isClosed_biUnion_countable_nabla {s : Set Nabla} (hs : s.Countable)
    (C : Nabla → Set Nabla) (hC : ∀ p, IsClosed (C p)) : IsClosed (⋃ p ∈ s, C p) := by
  have : Countable s := hs.to_subtype
  rw [biUnion_eq_iUnion, ← isOpen_compl_iff, compl_iUnion]
  exact isOpen_iInter_countable_nabla (fun p : s => (C p.1)ᶜ) (fun p => (hC p.1).isOpen_compl)

instance : RegularSpace Nabla := by
  refine RegularSpace.of_exists_mem_nhds_isClosed_subset fun p U hU => ?_
  rcases mem_nhds_iff.mp hU with ⟨U₀, hU₀U, hU₀_open, hpU₀⟩
  rcases q_surjective p with ⟨x, rfl⟩
  have hx : q ⁻¹' U₀ ∈ 𝓝 x := (isOpen_nabla_iff.mp hU₀_open).mem_nhds hpU₀
  rcases exists_mem_nhds_isClosed_subset hx with ⟨K, hKx, hK_closed, hKU₀⟩
  rcases mem_nhds_iff.mp hKx with ⟨W, hWK, hW_open, hxW⟩
  refine ⟨q '' K, ?_, isClosedMap_q K hK_closed, ?_⟩
  · exact mem_of_superset ((isOpenMap_q W hW_open).mem_nhds ⟨x, hxW, rfl⟩) (image_mono hWK)
  · exact (image_subset_iff.mpr hKU₀).trans hU₀U

lemma exists_isClopen_subset_nabla {p : Nabla} {U : Set Nabla} (hU : IsOpen U) (hp : p ∈ U) :
    ∃ C : Set Nabla, IsClopen C ∧ p ∈ C ∧ C ⊆ U := by
  have h_step : ∀ V : Set Nabla, IsOpen V ∧ p ∈ V →
      ∃ V' : Set Nabla, (IsOpen V' ∧ p ∈ V') ∧ closure V' ⊆ V := by
    rintro V ⟨hV_open, hpV⟩
    rcases exists_mem_nhds_isClosed_subset (hV_open.mem_nhds hpV) with ⟨K, hKp, hK_closed, hKV⟩
    rcases mem_nhds_iff.mp hKp with ⟨V', hV'K, hV'_open, hpV'⟩
    exact ⟨V', ⟨hV'_open, hpV'⟩, (IsClosed.closure_subset_iff hK_closed).mpr hV'K |>.trans hKV⟩
  choose next hnext_mem hnext_cl using h_step
  let seq : ∀ k : ℕ, {V : Set Nabla // IsOpen V ∧ p ∈ V} :=
    Nat.rec ⟨U, hU, hp⟩ (fun _ cur => ⟨next cur.1 cur.2, hnext_mem cur.1 cur.2⟩)
  let C : Set Nabla := ⋂ k : ℕ, (seq k).1
  have hC_open : IsOpen C := isOpen_iInter_nat_nabla (fun k => (seq k).1) (fun k => (seq k).2.1)
  have hC_eq_cl : C = ⋂ k : ℕ, closure (seq (k + 1)).1 := by
    ext z
    simp only [C, mem_iInter]
    constructor
    · exact fun hz k => subset_closure (hz (k + 1))
    · intro hz k
      cases k with
      | zero => exact hnext_cl (seq 0).1 (seq 0).2 (hz 0)
      | succ k => exact hnext_cl (seq (k + 1)).1 (seq (k + 1)).2 (hz (k + 1))
  have hC_closed : IsClosed C := by
    rw [hC_eq_cl]
    exact isClosed_iInter fun _ => isClosed_closure
  exact ⟨C, ⟨hC_closed, hC_open⟩, mem_iInter.mpr (fun k => (seq k).2.2), iInter_subset _ 0⟩

lemma mk_nabla_le_continuum : Cardinal.mk Nabla ≤ Cardinal.continuum.{0} := by
  have h_box : Cardinal.mk Box = Cardinal.continuum.{0} := by
    change Cardinal.mk (ℕ → ℝ) = Cardinal.continuum.{0}
    rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_real,
      Cardinal.mk_nat, Cardinal.continuum_power_aleph0]
  exact h_box ▸ Cardinal.mk_le_of_surjective q_surjective

lemma disjoint_open_refinement (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1)
    (O : Nabla → Set Nabla) (hO_open : ∀ p, IsOpen (O p)) (hO_mem : ∀ p, p ∈ O p) :
    ∃ D : Nabla → Set Nabla, (∀ p, IsOpen (D p)) ∧ (∀ p, D p ⊆ O p) ∧
      Pairwise (fun p₁ p₂ => Disjoint (D p₁) (D p₂)) ∧ (⋃ p : Nabla, D p) = Set.univ := by
  choose C hC_clopen hpC hCO using fun p => exists_isClopen_subset_nabla (hO_open p) (hO_mem p)
  let Ω := (Cardinal.aleph (1 : Ordinal.{0})).ord.ToType
  have h_le : Cardinal.mk Nabla ≤ Cardinal.mk Ω := by
    rw [Cardinal.mk_ord_toType, ← hCH]
    exact mk_nabla_le_continuum
  rcases (Cardinal.le_def Nabla Ω).mp h_le with ⟨e⟩
  let D : Nabla → Set Nabla := fun p => C p \ ⋃ r ∈ e ⁻¹' Set.Iio (e p), C r
  refine ⟨D, fun p => ?_, fun p => sdiff_subset.trans (hCO p), fun p₁ p₂ hp_ne => ?_, ?_⟩
  · have h_iio_lt : Cardinal.mk (Set.Iio (e p)) < Cardinal.aleph 1 := by
      simpa [Ω] using Cardinal.mk_Iio_lt (e p) (by simp [Ω, Ordinal.type_toType])
    have h_iio_cnt : (Set.Iio (e p)).Countable :=
      Cardinal.le_aleph0_iff_set_countable.mp (Cardinal.lt_aleph_one_iff.mp h_iio_lt)
    have hs_cnt : (e ⁻¹' Set.Iio (e p)).Countable := h_iio_cnt.preimage e.injective
    exact (hC_clopen p).2.sdiff
      (isClosed_biUnion_countable_nabla hs_cnt C (fun r => (hC_clopen r).1))
  · dsimp
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rcases lt_or_gt_of_ne (e.injective.ne hp_ne) with hlt | hgt
    · exact hx₂.2 (mem_biUnion hlt hx₁.1)
    · exact hx₁.2 (mem_biUnion hgt hx₂.1)
  · ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    let wf : WellFounded (fun p₁ p₂ : Nabla => e p₁ < e p₂) := InvImage.wf e wellFounded_lt
    let S : Set Nabla := {p | x ∈ C p}
    have hS : S.Nonempty := ⟨x, hpC x⟩
    refine ⟨wf.min S hS, wf.min_mem S hS, ?_⟩
    simp only [mem_iUnion, mem_preimage, mem_Iio, not_exists]
    intro r hr hxr
    exact wf.not_lt_min S hxr hr

lemma hasSeparatingCover_fiber {A B : Set Box} (hA : IsClosed A) (hB : IsClosed B)
    (hAB : Disjoint A B) (p : Nabla) :
    HasSeparatingCover (A ∩ q ⁻¹' {p}) (B ∩ q ⁻¹' {p}) := by
  rcases q_surjective p with ⟨y, rfl⟩
  have h_slice_sep : ∀ N : ℕ, ∃ u : Set Box, IsOpen u ∧ A ∩ slice y N ⊆ u ∧
      Disjoint (closure u) B := by
    intro N
    have hK : IsCompact (A ∩ slice y N) := (isCompact_slice y N).inter_left hA
    have hKB : A ∩ slice y N ⊆ Bᶜ :=
      inter_subset_left.trans (disjoint_left.mp hAB)
    rcases hK.exists_isOpen_closure_subset (hB.isOpen_compl.mem_nhdsSet.mpr hKB) with
      ⟨u, hu_open, hKu, hu_cl⟩
    exact ⟨u, hu_open, hKu, disjoint_left.mpr hu_cl⟩
  choose u hu_open hAu hu_disj using h_slice_sep
  refine ⟨u, ?_, fun N => ⟨hu_open N, (hu_disj N).mono_right inter_subset_left⟩⟩
  rw [← iUnion_slice_eq_fiber y, inter_iUnion]
  exact iUnion_mono hAu

lemma separated_on_nhds_of_fiber {A B : Set Box} (hA : IsClosed A) (hB : IsClosed B)
    (hAB : Disjoint A B) (p : Nabla) :
    ∃ (O : Set Nabla) (U V : Set Box), IsOpen O ∧ p ∈ O ∧ IsOpen U ∧ IsOpen V ∧
      Disjoint U V ∧ A ∩ q ⁻¹' O ⊆ U ∧ B ∩ q ⁻¹' O ⊆ V := by
  have h_sep : SeparatedNhds (A ∩ q ⁻¹' {p}) (B ∩ q ⁻¹' {p}) :=
    hasSeparatingCovers_iff_separatedNhds.mp
      ⟨hasSeparatingCover_fiber hA hB hAB p, hasSeparatingCover_fiber hB hA hAB.symm p⟩
  rcases h_sep with ⟨U, V, hU_open, hV_open, hAU, hBV, hUV⟩
  let F : Set Box := (A \ U) ∪ (B \ V)
  have hF_closed : IsClosed F := (hA.sdiff hU_open).union (hB.sdiff hV_open)
  let O : Set Nabla := (q '' F)ᶜ
  have hO_open : IsOpen O := (isClosedMap_q F hF_closed).isOpen_compl
  have hpO : p ∈ O := by
    rintro ⟨x, hxF, hxp⟩
    rcases hxF with ⟨hxA, hxU⟩ | ⟨hxB, hxV⟩
    · exact hxU (hAU ⟨hxA, hxp⟩)
    · exact hxV (hBV ⟨hxB, hxp⟩)
  refine ⟨O, U, V, hO_open, hpO, hU_open, hV_open, hUV, ?_, ?_⟩
  · rintro x ⟨hxA, hxO⟩
    by_contra hxU
    exact hxO ⟨x, Or.inl ⟨hxA, hxU⟩, rfl⟩
  · rintro x ⟨hxB, hxO⟩
    by_contra hxV
    exact hxO ⟨x, Or.inr ⟨hxB, hxV⟩, rfl⟩

lemma normalSpace_box (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1) : NormalSpace Box where
  normal A B hA hB hAB := by
    choose O U V hO_open hpO hU_open hV_open hUV hAU hBV using
      fun p => separated_on_nhds_of_fiber hA hB hAB p
    rcases disjoint_open_refinement hCH O hO_open hpO with
      ⟨D, hD_open, hDO, hD_disj, hD_cov⟩
    refine ⟨⋃ p : Nabla, U p ∩ q ⁻¹' D p, ⋃ p : Nabla, V p ∩ q ⁻¹' D p,
      isOpen_iUnion fun p => (hU_open p).inter ((hD_open p).preimage continuous_q),
      isOpen_iUnion fun p => (hV_open p).inter ((hD_open p).preimage continuous_q),
      fun x hxA => ?_, fun x hxB => ?_, ?_⟩
    · have hqx : q x ∈ ⋃ p : Nabla, D p := hD_cov.symm ▸ mem_univ (q x)
      rcases mem_iUnion.mp hqx with ⟨p, hxp⟩
      exact mem_iUnion.mpr ⟨p, hAU p ⟨hxA, hDO p hxp⟩, hxp⟩
    · have hqx : q x ∈ ⋃ p : Nabla, D p := hD_cov.symm ▸ mem_univ (q x)
      rcases mem_iUnion.mp hqx with ⟨p, hxp⟩
      exact mem_iUnion.mpr ⟨p, hBV p ⟨hxB, hDO p hxp⟩, hxp⟩
    · rw [Set.disjoint_left]
      intro x hxU hxV
      rcases mem_iUnion.mp hxU with ⟨p₁, hxU₁, hxD₁⟩
      rcases mem_iUnion.mp hxV with ⟨p₂, hxV₂, hxD₂⟩
      have hp_eq : p₁ = p₂ := by
        by_contra hne
        exact Set.disjoint_left.mp (hD_disj hne) hxD₁ hxD₂
      subst hp_eq
      exact Set.disjoint_left.mp (hUV p₁) hxU₁ hxV₂

end BoxRudin

theorem OMA.solution : OMA.R_mo_314887_R1.H1 :=
  BoxRudin.normalSpace_box
