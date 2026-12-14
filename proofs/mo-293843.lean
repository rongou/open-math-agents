import OMAStatements.S_mo_293843

/- Crux: There exists an injection f : ℝ → ℝ such that for every two
real polynomials P and Q with degree at most four, if for every k : ℝ
one has P ≠ C k * Q, then the following set is countable:
{z : ℝ | Q.eval (f z) ≠ 0 ∧ ∃ x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 ∧
  ¬ recurrentDigits x ∧ P.eval (f z) / Q.eval (f z) =
    (Real.sin (2 * Real.pi * x)) ^ 2}.
-/

open Set Function Cardinal Ordinal Polynomial
open OMA.S_mo_293843
open scoped EuclideanGeometry

private noncomputable def shadow (x : ℝ) : ℝ := (Real.sin (2 * Real.pi * x)) ^ 2

private def bad : Set ℝ :=
  shadow '' {x ∈ Icc (0 : ℝ) 1 | ¬ recurrentDigits x}

/- Decimal intervals cover the numbers that omit a given digit after a fixed position.
At each step nine children per interval suffice. -/
private noncomputable def digitIndices (d : Fin 10) (N : ℕ) : ℕ → Finset ℕ
  | 0 => Finset.range (10 ^ N)
  | n + 1 => ((digitIndices d N n) ×ˢ ((Finset.range 10).erase d.val)).image
      (fun ij => 10 * ij.1 + ij.2)

private theorem digitIndices_card (d : Fin 10) (N n : ℕ) :
    (digitIndices d N n).card ≤ 10 ^ N * 9 ^ n := by
  induction n with
  | zero => simp [digitIndices]
  | succ n ih =>
    have hd : d.val ∈ Finset.range 10 := Finset.mem_range.mpr d.isLt
    calc
      _ ≤ (digitIndices d N n).card * (((Finset.range 10).erase d.val).card) := by
        simpa only [digitIndices, Finset.card_product] using Finset.card_image_le
          (s := (digitIndices d N n) ×ˢ ((Finset.range 10).erase d.val))
          (f := fun ij => 10 * ij.1 + ij.2)
      _ ≤ _ := by
        rw [Finset.card_erase_of_mem hd, Finset.card_range, pow_succ, ← mul_assoc]
        exact Nat.mul_le_mul_right 9 ih

private theorem floor_mem_digitIndices (d : Fin 10) (N : ℕ) {x : ℝ}
    (hx : x ∈ Ico 0 1) (h : ∀ n ≥ N, decimalDigit x n ≠ d.val) (n : ℕ) :
    ⌊(10 : ℝ) ^ (N+n) * x⌋₊ ∈ digitIndices d N n := by
  induction n with
  | zero =>
    rw [digitIndices, Finset.mem_range, Nat.add_zero]
    have hm := mul_lt_mul_of_pos_left hx.2 (show (0:ℝ) < 10 ^ N by positivity)
    simpa using (Nat.floor_lt (show 0 ≤ (10 : ℝ)^N*x by exact mul_nonneg (by positivity) hx.1)).2
      (show (10:ℝ)^N*x < ((10^N : ℕ) : ℝ) by push_cast; simpa using hm)
  | succ n ih =>
    let y := (10 : ℝ) ^ (N+n) * x
    let j := ⌊(10 : ℝ) ^ (N+(n+1)) * x⌋₊
    have he : (10 : ℝ) ^ (N+(n+1)) * x = ((10:ℕ):ℝ) * y := by
      rw [← Nat.add_assoc, pow_succ]
      dsimp [y]
      norm_num
      ring
    have hdiv : j / 10 = ⌊y⌋₊ := by
      dsimp [j]
      rw [he, Nat.cast_mul_floor_div_cancel (by decide : (10:ℕ) ≠ 0)]
    have hd : j % 10 ≠ d.val := by
      simpa [decimalDigit, j, Nat.add_assoc] using h (N+n) (by omega)
    change j ∈ _
    rw [digitIndices]
    apply Finset.mem_image.mpr
    refine ⟨(j / 10, j % 10), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · rwa [hdiv]
    · exact Finset.mem_erase.mpr ⟨hd, Finset.mem_range.mpr (Nat.mod_lt _ (by decide))⟩
    · exact Nat.div_add_mod j 10

private noncomputable def digitCover (d : Fin 10) (N n : ℕ) : Set ℝ :=
  ⋃ k ∈ digitIndices d N n,
    Icc ((k : ℝ) / 10 ^ (N+n)) (((k : ℝ) + 1) / 10 ^ (N+n))

private theorem digitCover_closed (d : Fin 10) (N n : ℕ) :
    IsClosed (digitCover d N n) := by
  exact (digitIndices d N n).finite_toSet.isClosed_biUnion (fun _ _ => isClosed_Icc)

private noncomputable def digitCompact (d : Fin 10) (N : ℕ) : Set ℝ :=
  Icc 0 1 ∩ ⋂ n : ℕ, digitCover d N n

private theorem digitCompact_compact (d : Fin 10) (N : ℕ) :
    IsCompact (digitCompact d N) :=
  isCompact_Icc.inter_right (isClosed_iInter (digitCover_closed d N))

private theorem mem_digitCompact (d : Fin 10) (N : ℕ) {x : ℝ} (hx : x ∈ Ico 0 1)
    (h : ∀ n ≥ N, decimalDigit x n ≠ d.val) : x ∈ digitCompact d N := by
  refine ⟨⟨hx.1, hx.2.le⟩, mem_iInter.mpr fun n => ?_⟩
  let t := (10 : ℝ) ^ (N+n)
  have ht : 0 < t := by dsimp [t]; positivity
  have hn : 0 ≤ t*x := mul_nonneg ht.le hx.1
  refine mem_iUnion.mpr ⟨⌊t*x⌋₊, mem_iUnion.mpr ⟨floor_mem_digitIndices d N hx h n, ?_⟩⟩
  constructor
  · exact (div_le_iff₀ ht).mpr (by simpa only [mul_comm] using Nat.floor_le hn)
  · exact (le_div_iff₀ ht).mpr (by simpa only [mul_comm] using (Nat.lt_floor_add_one (t*x)).le)

private theorem bad_cover :
    bad ⊆ ({shadow 1} : Set ℝ) ∪ ⋃ (d : Fin 10) (N : ℕ), shadow '' digitCompact d N := by
  rintro _ ⟨x, ⟨hx, hd⟩, rfl⟩
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · exact Or.inl rfl
  · right
    unfold recurrentDigits at hd
    push Not at hd
    obtain ⟨d, N, hN⟩ := hd
    exact mem_iUnion.mpr ⟨d, mem_iUnion.mpr ⟨N,
      ⟨x, mem_digitCompact d N ⟨hx.1, hlt⟩ hN, rfl⟩⟩⟩

private theorem shadow_lip (x y : ℝ) :
    dist (shadow x) (shadow y) ≤ (4 * Real.pi) * dist x y := by
  rw [Real.dist_eq, Real.dist_eq, shadow, shadow, sq_sub_sq, abs_mul]
  have h₁ := Real.abs_sin_sub_sin_le (2 * Real.pi * x) (2 * Real.pi * y)
  have harg : 2 * Real.pi * x - 2 * Real.pi * y = 2 * Real.pi * (x-y) := by ring
  rw [harg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)] at h₁
  have h₂ : |Real.sin (2 * Real.pi * x) + Real.sin (2 * Real.pi * y)| ≤ 2 := by
    refine (abs_add_le _ _).trans ?_
    simpa only [one_add_one_eq_two] using add_le_add
      (Real.abs_sin_le_one (2 * Real.pi * x)) (Real.abs_sin_le_one (2 * Real.pi * y))
  calc
    _ ≤ (2 * Real.pi * |x-y|) * 2 := by
      rw [mul_comm _ 2]
      exact mul_le_mul h₂ h₁ (abs_nonneg _) (by norm_num)
    _ = _ := by ring
/- At each level of a binary tree of intervals, impose the first finitely many
open dense conditions on every tuple drawn from distinct intervals. -/
private theorem dense_pull {ι κ : Type} [Fintype ι] [Fintype κ]
    (e : κ ↪ ι) {S : Set (κ → ℝ)} (hS : Dense S) :
    Dense ((fun x : ι → ℝ => x ∘ e) ⁻¹' S) := by
  classical
  rw [Metric.dense_iff] at hS ⊢
  intro x ε hε
  obtain ⟨y, hy, hxy⟩ := hS (x ∘ e) (ε / 2) (by positivity)
  let z := Function.extend e y x
  have hz : z ∘ e = y := funext (fun i => e.injective.extend_apply _ _ _)
  refine ⟨z, ?_, by simpa only [mem_preimage, hz] using hxy⟩
  apply lt_of_le_of_lt _ (show ε/2 < ε by linarith)
  apply (dist_pi_le_iff (by positivity : 0 ≤ ε/2)).2
  intro i
  by_cases hi : i ∈ range e
  · obtain ⟨j, rfl⟩ := hi
    change dist (z (e j)) (x (e j)) ≤ ε / 2
    rw [show z (e j) = y j from congrFun hz j]
    exact (dist_le_pi_dist y (x ∘ e) j).trans (Metric.mem_ball.mp hy).le
  · rw [show z i = x i from Function.extend_apply' _ _ _ hi, dist_self]
    positivity

private structure RealBall where
  center : ℝ
  radius : ℝ
  positive : 0 < radius

private def RealBall.openSet (B : RealBall) : Set ℝ := Metric.ball B.center B.radius
private def RealBall.closedSet (B : RealBall) : Set ℝ := Metric.closedBall B.center B.radius

private theorem refineBalls {ι : Type} [Fintype ι] (k : ℕ)
    (U : ℕ → Set (Fin k → ℝ)) (hU : ∀ n, IsOpen (U n)) (hD : ∀ n, Dense (U n))
    (N : ℕ) (B : ι → RealBall) :
    ∃ C : ι → RealBall,
      (∀ i, (C i).closedSet ⊆ (B i).openSet) ∧
      ∀ j ≤ N, ∀ e : Fin k ↪ ι, ∀ x : Fin k → ℝ,
        (∀ i, x i ∈ (C (e i)).closedSet) → x ∈ U j := by
  classical
  let W : Fin (N+1) × (Fin k ↪ ι) → Set (ι → ℝ) :=
    fun q => (fun x : ι → ℝ => x ∘ q.2) ⁻¹' U q.1
  have hW (i) : IsOpen (W i) :=
    (hU i.1).preimage (continuous_pi fun j => continuous_apply (i.2 j))
  have hOpen : IsOpen ((univ.pi fun i => (B i).openSet) ∩ ⋂ i, W i) :=
    (isOpen_set_pi finite_univ fun _ _ => Metric.isOpen_ball).inter
      (isOpen_iInter_of_finite hW)
  have hDense : Dense (⋂ i, W i) := dense_iInter_of_isOpen hW
    (fun i => dense_pull i.2 (hD i.1))
  obtain ⟨x, hxB, hxW⟩ := hDense.inter_open_nonempty _ 
    (isOpen_set_pi finite_univ fun _ _ => Metric.isOpen_ball)
    ⟨fun i => (B i).center, fun i _ => Metric.mem_ball_self (B i).positive⟩
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hOpen x ⟨hxB, hxW⟩
  refine ⟨fun i => ⟨x i, ε/2, by positivity⟩, ?_, ?_⟩
  · intro i y hy
    let z := Function.update x i y
    have hz : z ∈ Metric.ball x ε := by
      apply Metric.mem_ball.mpr
      apply lt_of_le_of_lt _ (show ε/2 < ε by linarith)
      apply (dist_pi_le_iff (by positivity : 0 ≤ ε/2)).2
      intro j
      by_cases hij : j = i
      · subst j
        simpa [z, RealBall.closedSet] using hy
      · simp [z, Function.update_of_ne hij, show 0 ≤ ε / 2 by positivity]
    have hzB := (hsub hz).1 i (mem_univ i)
    simpa [z] using hzB
  · intro j hj e y hy
    let z := Function.extend e y x
    have hze : z ∘ e = y := funext (fun i => e.injective.extend_apply _ _ _)
    have hz : z ∈ Metric.ball x ε := by
      apply Metric.mem_ball.mpr
      apply lt_of_le_of_lt _ (show ε/2 < ε by linarith)
      apply (dist_pi_le_iff (by positivity : 0 ≤ ε/2)).2
      intro i
      by_cases hi : i ∈ range e
      · obtain ⟨l, rfl⟩ := hi
        change dist (z (e l)) (x (e l)) ≤ _
        rw [show z (e l) = y l from congrFun hze l]
        exact hy l
      · rw [show z i = x i from Function.extend_apply' _ _ _ hi, dist_self]
        positivity
    have h := mem_iInter.mp (hsub hz).2 (⟨j, by omega⟩, e)
    change z ∘ e ∈ U j at h
    rwa [hze] at h

private def dropLastBit {n : ℕ} (f : Fin (n+1) → Bool) : Fin n → Bool :=
  f ∘ Fin.castSucc

private noncomputable def child (B : RealBall) (b : Bool) : RealBall :=
  ⟨B.center + (if b then B.radius/2 else -(B.radius/2)), B.radius/4,
    div_pos B.positive (by norm_num)⟩

private theorem child_subset (B : RealBall) (b : Bool) :
    (child B b).openSet ⊆ B.openSet := by
  intro x hx
  have h := dist_triangle x (child B b).center B.center
  have hx' : dist x (child B b).center < B.radius/4 := hx
  have hc : dist (child B b).center B.center = B.radius / 2 := by
    cases b <;> simp [child, Real.dist_eq, abs_of_pos B.positive, abs_of_nonneg B.positive.le] <;>
      ring_nf <;> rw [abs_of_nonneg (by linarith [B.positive])]
  rw [hc] at h
  exact Metric.mem_ball.mpr (by linarith [B.positive])

private theorem child_disjoint (B : RealBall) :
    Disjoint (child B false).openSet (child B true).openSet := by
  rw [Set.disjoint_left]
  intro x hx hy
  have ht := dist_triangle (child B true).center x (child B false).center
  rw [dist_comm _ x] at ht
  have hc : dist (child B true).center (child B false).center = B.radius := by
    simpa [child, Real.dist_eq, show B.center + B.radius / 2 -
      (B.center + -(B.radius / 2)) = B.radius by ring] using abs_of_pos B.positive
  rw [hc] at ht
  change dist x (child B false).center < B.radius/4 at hx
  change dist x (child B true).center < B.radius/4 at hy
  linarith [B.positive]

set_option maxHeartbeats 1000000 in
private theorem genericPool (k : ℕ) (U : ℕ → Set (Fin k → ℝ))
    (hU : ∀ n, IsOpen (U n)) (hD : ∀ n, Dense (U n)) :
    ∃ f : ℝ ↪ ℝ, ∀ j (z : Fin k ↪ ℝ), (fun i => f (z i)) ∈ U j := by
  classical
  let get (n : ℕ) (B : (Fin n → Bool) → RealBall) :=
    refineBalls k U hU hD n (fun i : Fin (n+1) → Bool => child (B (dropLastBit i)) (i (Fin.last n)))
  let B := Nat.rec (motive := fun n => (Fin n → Bool) → RealBall)
    (fun _ => ⟨0, 1, by norm_num⟩) (fun n Bn => (get n Bn).choose)
  have hchild (n : ℕ) (i : Fin (n+1) → Bool) :
      (B (n+1) i).closedSet ⊆ (child (B n (dropLastBit i)) (i (Fin.last n))).openSet :=
    (get n (B n)).choose_spec.1 i
  have hnest (n : ℕ) (i : Fin (n+1) → Bool) :
      (B (n+1) i).closedSet ⊆ (B n (dropLastBit i)).closedSet :=
    (hchild n i).trans ((child_subset _ _).trans Metric.ball_subset_closedBall)
  have hdj (n : ℕ) : Pairwise (fun a b => Disjoint (B n a).closedSet (B n b).closedSet) := by
    induction n with
    | zero =>
      intro a b hab
      exact (hab (Subsingleton.elim a b)).elim
    | succ n ih =>
      intro a b hab
      by_cases h : dropLastBit a = dropLastBit b
      · have hm : a (Fin.last n) ≠ b (Fin.last n) := by
          intro hm
          apply hab
          funext j
          refine Fin.lastCases hm (fun l => congrFun h l) j
        apply (Disjoint.mono (hchild n a) (hchild n b))
        rw [h]
        cases ha : a (Fin.last n) <;> cases hb : b (Fin.last n)
        · exact (hm (ha.trans hb.symm)).elim
        · exact child_disjoint _
        · exact (child_disjoint _).symm
        · exact (hm (ha.trans hb.symm)).elim
      · exact (ih h).mono (hnest _ _) (hnest _ _)
  let res (x : ℕ → Bool) (n : ℕ) : Fin n → Bool := fun i => x i
  have hlim (x : ℕ → Bool) : (⋂ n, (B n (res x n)).closedSet).Nonempty := by
    apply IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    · exact fun n => hnest n (res x (n+1))
    · exact fun n => ⟨_, Metric.mem_closedBall_self (B n (res x n)).positive.le⟩
    · exact isCompact_closedBall _ _
    · exact fun _ => Metric.isClosed_closedBall
  have hres {x y : ℕ → Bool} {n : ℕ} (h : res x (n+1) = res y (n+1)) :
      x n = y n := congrFun h (Fin.last n)
  let F : (ℕ → Bool) ↪ ℝ := ⟨fun x => (hlim x).some, by
    intro x y h
    change (hlim x).some = (hlim y).some at h
    funext n
    apply hres
    by_contra hn
    have hx := mem_iInter.mp (hlim x).some_mem (n+1)
    have hy := mem_iInter.mp (hlim y).some_mem (n+1)
    rw [← h] at hy
    exact Set.disjoint_left.mp (hdj (n+1) hn) hx hy⟩
  have he : #ℝ = #(ℕ → Bool) := by
    rw [Cardinal.mk_real, Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat]
    simp
  let e := (Cardinal.eq.mp he).some
  refine ⟨e.toEmbedding.trans F, ?_⟩
  intro j z
  let v (i : Fin k) := e (z i)
  have hv : Injective v := e.injective.comp z.injective
  have hd (a b : Fin k) (hab : a ≠ b) :
      ∀ᶠ n : ℕ in Filter.atTop, res (v a) (n+1) ≠ res (v b) (n+1) := by
    have he : ¬ ∀ m, v a m = v b m := fun h => hab (hv (funext h))
    obtain ⟨m, hm⟩ := not_forall.mp he
    filter_upwards [Filter.eventually_ge_atTop m] with n hn h
    exact hm (congrFun h ⟨m, by omega⟩)
  have hAll : ∀ᶠ n : ℕ in Filter.atTop,
      Injective (fun a : Fin k => res (v a) (n+1)) := by
    classical
    have h (a b : Fin k) : ∀ᶠ n : ℕ in Filter.atTop,
        res (v a) (n+1) = res (v b) (n+1) → a = b := by
      by_cases hab : a = b
      · exact Filter.Eventually.of_forall fun _ _ => hab
      · filter_upwards [hd a b hab] with n h hn
        exact (h hn).elim
    exact (Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr (h a))
  obtain ⟨n, hn, hnj⟩ := (hAll.and (Filter.eventually_ge_atTop j)).exists
  exact (get n (B n)).choose_spec.2 j hnj ⟨_, hn⟩ _ fun i =>
    mem_iInter.mp (hlim (v i)).some_mem (n+1)
open MeasureTheory Filter
open scoped ENNReal Topology

private def HasNet {X : Type} [MetricSpace X] (S : Set X) (r : ℝ) (m : ℕ) : Prop :=
  ∃ f : Fin m → X, ∀ x ∈ S, ∃ j, dist x (f j) ≤ r

private theorem HasNet.mono {X : Type} [MetricSpace X] {S T : Set X} {r r' : ℝ} {m : ℕ}
    (h : HasNet T r m) (hS : S ⊆ T) (hr : r ≤ r') : HasNet S r' m := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, fun x hx => (hf x (hS hx)).imp fun _ hj => hj.trans hr⟩

private theorem makeNet {X ι : Type} [MetricSpace X] [Nonempty X] [Fintype ι]
    {S : Set X} {r : ℝ} {m : ℕ} (hm : Fintype.card ι ≤ m) (f : ι → X)
    (hf : ∀ x ∈ S, ∃ j, dist x (f j) ≤ r) : HasNet S r m := by
  classical
  let e := (Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb hm)
  let g := Function.extend e f (fun _ => Classical.choice (inferInstance : Nonempty X))
  refine ⟨g, fun x hx => ?_⟩
  obtain ⟨j, hj⟩ := hf x hx
  exact ⟨e j, by simpa only [g, e.injective.extend_apply] using hj⟩

private theorem HasNet.prod {X Y : Type} [MetricSpace X] [MetricSpace Y]
    [Nonempty X] [Nonempty Y] {S : Set X} {T : Set Y} {r : ℝ} {m n : ℕ}
    (hS : HasNet S r m) (hT : HasNet T r n) : HasNet (S ×ˢ T) r (m*n) := by
  obtain ⟨f, hf⟩ := hS
  obtain ⟨g, hg⟩ := hT
  apply makeNet (ι := Fin m × Fin n) (by simp) (fun i => (f i.1, g i.2))
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  obtain ⟨i,hi⟩ := hf x hx
  obtain ⟨j,hj⟩ := hg y hy
  exact ⟨(i,j), max_le hi hj⟩

private theorem HasNet.pi {X : Type} [MetricSpace X] [Nonempty X]
    {S : Set X} {r : ℝ} {m : ℕ} (hr : 0 ≤ r)
    (hS : HasNet S r m) (k : ℕ) :
    HasNet (univ.pi (fun _ : Fin k => S)) r (m^k) := by
  obtain ⟨f, hf⟩ := hS
  apply makeNet (ι := Fin k → Fin m) (by simp [Fintype.card_fun]) (fun i => f ∘ i)
  intro x hx
  choose j hj using fun i : Fin k => hf (x i) (hx i (mem_univ _))
  exact ⟨j, (dist_pi_le_iff hr).mpr hj⟩

private theorem HasNet.transfer {X Y Z : Type} [MetricSpace Y] [MetricSpace Z]
    [Nonempty Y] {S : Set X} (p : X → Y) (g : X → Z) {r C : ℝ} {m : ℕ}
    (h : HasNet (g '' S) r m) (hC : 0 ≤ C)
    (hbound : ∀ x ∈ S, ∀ y ∈ S, dist (p x) (p y) ≤ C * dist (g x) (g y)) :
    HasNet (p '' S) (2*C*r) m := by
  classical
  obtain ⟨f,hf⟩ := h
  let g' : Fin m → Y := fun j =>
    if h : ∃ x ∈ S, dist (g x) (f j) ≤ r then p h.choose
    else Classical.choice (inferInstance : Nonempty Y)
  refine ⟨g', ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨j,hj⟩ := hf _ ⟨x,hx,rfl⟩
  have hex : ∃ y ∈ S, dist (g y) (f j) ≤ r := ⟨x,hx,hj⟩
  refine ⟨j, ?_⟩
  change dist (p x) (if h : ∃ y ∈ S, dist (g y) (f j) ≤ r then p h.choose else _) ≤ _
  rw [dif_pos hex]
  have ht := dist_triangle (g x) (f j) (g hex.choose)
  rw [dist_comm (f j)] at ht
  have hd : dist (g x) (g hex.choose) ≤ 2*r := by linarith [hex.choose_spec.2]
  calc
    _ ≤ C * dist (g x) (g hex.choose) := hbound _ hx _ hex.choose_spec.1
    _ ≤ C * (2*r) := mul_le_mul_of_nonneg_left hd hC
    _ = _ := by ring

private theorem intervalNet (R n : ℕ) :
    HasNet (Icc (-(R : ℝ)) R) (1 / (10:ℝ)^n) ((2*R+1)*10^n) := by
  let t : ℝ := 10^n
  have ht : 0 < t := by dsimp [t]; positivity
  refine ⟨fun j => (j.val : ℝ) / t - R, ?_⟩
  intro x hx
  let y := (x + R) * t
  have hy : 0 ≤ y := mul_nonneg (by linarith [hx.1]) ht.le
  have hy' : y < (((2*R+1)*10^n : ℕ) : ℝ) := by
    push_cast
    change (x + R) * t < (2 * ↑R + 1) * t
    exact mul_lt_mul_of_pos_right (by linarith [hx.2]) ht
  refine ⟨⟨⌊y⌋₊, (Nat.floor_lt hy).mpr hy'⟩, ?_⟩
  change |x - ((⌊y⌋₊ : ℝ) / t - R)| ≤ 1/t
  have hfloor : ((⌊y⌋₊ : ℕ) : ℝ) / t ≤ x + R :=
    (div_le_iff₀ ht).2 (Nat.floor_le hy)
  have hceil : x+R ≤ ((⌊y⌋₊ : ℝ) + 1) / t :=
    (le_div_iff₀ ht).2 (Nat.lt_floor_add_one y).le
  rw [abs_of_nonneg (by linarith [hfloor])]
  rw [add_div] at hceil
  linarith

private theorem digitNet (d : Fin 10) (N n : ℕ) :
    HasNet (shadow '' digitCompact d N) (4*Real.pi / (10:ℝ)^n) (10^N*9^n) := by
  apply makeNet (ι := ↥(digitIndices d N n)) (by simpa using digitIndices_card d N n)
    (fun k => shadow ((k.val : ℝ) / 10^(N+n)))
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨k,hk⟩ := mem_iUnion.mp (mem_iInter.mp hx.2 n)
  obtain ⟨hk,hxk⟩ := mem_iUnion.mp hk
  refine ⟨⟨k,hk⟩, (shadow_lip _ _).trans ?_⟩
  have ht : 0 < (10:ℝ)^(N+n) := by positivity
  have hd : dist x ((k:ℝ) / 10^(N+n)) ≤ 1 / 10^(N+n) := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxk.1)]
    have h := sub_le_sub_right hxk.2 ((k:ℝ) / (10:ℝ)^(N+n))
    rwa [← sub_div, add_sub_cancel_left] at h
  have hd' : (1 : ℝ) / 10^(N+n) ≤ 1 / 10^n :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  calc
    _ ≤ 4 * Real.pi * (1 / (10:ℝ)^n) :=
      mul_le_mul_of_nonneg_left (hd.trans hd') (by positivity)
    _ = _ := by ring

private theorem thinNet {k r K : ℕ} {C : ℝ} (hC : 0 ≤ C) (hr : r < 10^k)
    {S : Set (Fin k → ℝ)}
    (hS : ∀ n, HasNet S (C / (10:ℝ)^n) (K * r^n)) : volume S = 0 := by
  have hvol (n : ℕ) : volume S ≤
      ENNReal.ofReal ((K:ℝ) * (2*(C+1))^k * ((r:ℝ)/10^k)^n) := by
    obtain ⟨f,hf⟩ := hS n
    have hs : S ⊆ ⋃ j, Metric.ball (f j) ((C+1)/(10:ℝ)^n) := by
      intro x hx
      obtain ⟨j,hj⟩ := hf x hx
      exact mem_iUnion.mpr ⟨j, Metric.mem_ball.mpr
        (hj.trans_lt (div_lt_div_of_pos_right (by linarith) (by positivity)))⟩
    calc
      volume S ≤ ∑ j, volume (Metric.ball (f j) ((C+1)/(10:ℝ)^n)) :=
        (measure_mono hs).trans (measure_iUnion_fintype_le volume _)
      _ = _ := by
        simp only [Real.volume_pi_ball _ (show 0 < (C+1)/(10:ℝ)^n by positivity),
          Fintype.card_fin, Finset.sum_const, Finset.card_univ, _root_.nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        push_cast
        rw [show 2 * ((C+1)/(10:ℝ)^n) = (2*(C+1))/(10:ℝ)^n by ring,
          div_pow, div_pow, ← pow_mul, ← pow_mul, Nat.mul_comm k n]
        ring
  have ht : Tendsto (fun n : ℕ =>
      ENNReal.ofReal ((K:ℝ) * (2*(C+1))^k * ((r:ℝ)/10^k)^n)) atTop (𝓝 0) := by
    have hr' : (r:ℝ) / 10^k < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hr)
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (r:ℝ)/10^k by positivity) hr'
    have hm : Tendsto (fun n : ℕ => (K:ℝ)*(2*(C+1))^k * ((r:ℝ)/10^k)^n) atTop (𝓝 0) := by
      simpa only [mul_zero] using h.const_mul ((K:ℝ)*(2*(C+1))^k)
    have hh := (ENNReal.continuous_ofReal.tendsto 0).comp hm
    rw [ENNReal.ofReal_zero] at hh
    exact hh
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds ht hvol) bot_le

open scoped NNReal

/- Evaluating a rational function at a tuple, while keeping its coefficients,
is locally invertible when each coordinate is regular. -/
private abbrev Coeffs := (Fin 5 → ℝ) × (Fin 5 → ℝ)
private abbrev Param (k : ℕ) := Coeffs × (Fin k → ℝ)

private noncomputable def coeffEval (a : Fin 5 → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin 5, a i * x ^ (i : ℕ)

private noncomputable def ratioEval (a : Coeffs) (x : ℝ) : ℝ :=
  coeffEval a.1 x / coeffEval a.2 x

private noncomputable def ratioMap {k : ℕ} (z : Param k) : Param k :=
  (z.1, fun i => ratioEval z.1 (z.2 i))

private def DenomOK {k : ℕ} (z : Param k) : Prop :=
  ∀ i, coeffEval z.1.2 (z.2 i) ≠ 0

private def Regular {k : ℕ} (z : Param k) : Prop :=
  DenomOK z ∧ ∀ i, deriv (ratioEval z.1) (z.2 i) ≠ 0

private theorem contDiff_coeffEval : ContDiff ℝ ⊤ (fun z : (Fin 5 → ℝ) × ℝ =>
    coeffEval z.1 z.2) := by
  unfold coeffEval
  fun_prop

private theorem open_denom (k : ℕ) : IsOpen {z : Param k | DenomOK z} := by
  change IsOpen {z : Param k | ∀ i, coeffEval z.1.2 (z.2 i) ≠ 0}
  rw [show {z : Param k | ∀ i, coeffEval z.1.2 (z.2 i) ≠ 0} =
      ⋂ i : Fin k, {z | coeffEval z.1.2 (z.2 i) ≠ 0} by ext; simp]
  apply isOpen_iInter_of_finite
  intro i
  exact isOpen_ne.preimage (contDiff_coeffEval.continuous.comp
    (show Continuous (fun z : Param k => (z.1.2, z.2 i)) by fun_prop))

private theorem smooth_ratioMap {k : ℕ} {z : Param k} (hz : DenomOK z) :
    ContDiffAt ℝ 1 ratioMap z := by
  change ContDiffAt ℝ 1 (fun z : Param k => (z.1, fun i => ratioEval z.1 (z.2 i))) z
  apply contDiffAt_fst.prodMk
  rw [contDiffAt_pi]
  intro i
  unfold ratioEval
  have hP : ContDiffAt ℝ 1 (fun z : Param k => coeffEval z.1.1 (z.2 i)) z :=
    (contDiff_coeffEval.comp (show ContDiff ℝ ⊤ (fun z : Param k => (z.1.1, z.2 i)) by
      fun_prop)).contDiffAt.of_le le_top
  have hQ : ContDiffAt ℝ 1 (fun z : Param k => coeffEval z.1.2 (z.2 i)) z :=
    (contDiff_coeffEval.comp (show ContDiff ℝ ⊤ (fun z : Param k => (z.1.2, z.2 i)) by
      fun_prop)).contDiffAt.of_le le_top
  exact hP.div hQ (hz i)

private theorem deriv_ratioEval {a : Coeffs} {t : ℝ} (ht : coeffEval a.2 t ≠ 0) :
    DifferentiableAt ℝ (ratioEval a) t := by
  unfold ratioEval
  exact ((contDiff_coeffEval.differentiable (by simp)).comp
    (show Differentiable ℝ (fun s : ℝ => (a.1,s)) by fun_prop)).differentiableAt.div
    (((contDiff_coeffEval.differentiable (by simp)).comp
      (show Differentiable ℝ (fun s : ℝ => (a.2,s)) by fun_prop)).differentiableAt) ht

set_option maxHeartbeats 1000000 in
private theorem ratio_chart {k : ℕ} {z : Param k} (hz : Regular z) :
    ∃ (r : ℝ) (C : ℝ≥0), 0 < r ∧
      Metric.closedBall z r ⊆ {p | DenomOK p} ∧
      ∀ p ∈ Metric.closedBall z r, ∀ q ∈ Metric.closedBall z r,
        dist p q ≤ C * dist (ratioMap p) (ratioMap q) := by
  have hsm := smooth_ratioMap hz.1
  let D := fderiv ℝ ratioMap z
  have hD : HasFDerivAt ratioMap D z := (hsm.differentiableAt (by decide)).hasFDerivAt
  have hfst : ∀ w : Param k, (D w).1 = w.1 := by
    intro w
    have h := hD.fst.unique (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
    exact congrArg (fun f : Param k →L[ℝ] Coeffs => f w) h
  have hinj : Injective D := by
    change Injective D.toLinearMap
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro w hw
    change D w = 0 at hw
    have hw₁ : w.1 = 0 := by rw [← hfst w, hw]; rfl
    suffices hw₂ : w.2 = 0 by exact Prod.ext hw₁ hw₂
    funext i
    let L (t : ℝ) := z + t • w
    have hL : HasDerivAt L w 0 := by
      simpa [L] using (((hasDerivAt_id (0:ℝ)).smul_const w).const_add z)
    have hDL : HasDerivAt (ratioMap ∘ L) (D w) 0 :=
      hD.comp_hasDerivAt_of_eq 0 hL (by simp [L])
    let proj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i).comp
      (ContinuousLinearMap.snd ℝ Coeffs (Fin k → ℝ))
    have hzero : HasDerivAt (fun t => (ratioMap (L t)).2 i) 0 0 := by
      simpa [hw, Function.comp_def, proj] using
        (proj.hasFDerivAt.comp_hasDerivAt 0 hDL)
    have hscalar : HasDerivAt (fun t : ℝ => z.2 i + t * w.2 i) (w.2 i) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const (w.2 i)).const_add (z.2 i)
    have hr := (deriv_ratioEval (hz.1 i)).hasDerivAt
    have he := hr.scomp_of_eq 0 hscalar (by simp)
    have hform (t : ℝ) :
        (ratioMap (L t)).2 i = ratioEval z.1 (z.2 i + t * w.2 i) := by
      change ratioEval (z.1 + t • w.1) (z.2 i + t * w.2 i) = _
      rw [hw₁, smul_zero, add_zero]
    have hh : deriv (ratioEval z.1) (z.2 i) * w.2 i = 0 := by
      have hh := hzero.deriv
      rw [show (fun t => (ratioMap (L t)).2 i) =
        ratioEval z.1 ∘ (fun t => z.2 i + t * w.2 i) by funext t; exact hform t] at hh
      rw [he.deriv] at hh
      change w.2 i * deriv (ratioEval z.1) (z.2 i) = 0 at hh
      rwa [mul_comm] at hh
    exact (mul_eq_zero.mp hh).resolve_left (hz.2 i)
  have hsurj : Surjective D :=
    LinearMap.surjective_of_injective (f := D.toLinearMap) hinj
  let E := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsurj)
  have hstr : HasStrictFDerivAt ratioMap (E : Param k →L[ℝ] Param k) z := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact hsm.hasStrictFDerivAt (by decide)
  obtain ⟨s, hzs, hso, hs⟩ := hstr.approximates_deriv_on_open_nhds
  have ha := hs.antilipschitz (E.subsingleton_or_nnnorm_symm_pos.imp id fun h =>
    NNReal.half_lt_self (ne_of_gt (inv_pos.2 h)))
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp (hso.inter (open_denom k)) z ⟨hzs,hz.1⟩
  have hsub : Metric.closedBall z (r/2) ⊆ s ∩ {p | DenomOK p} :=
    (Metric.closedBall_subset_ball (by linarith)).trans hrsub
  exact ⟨r/2, _, by positivity, hsub.trans inter_subset_right, fun p hp q hq =>
    ha.le_mul_dist ⟨p, (hsub hp).1⟩ ⟨q, (hsub hq).1⟩⟩


private structure RatioChart where
  center : Param 256
  radius : ℝ
  positive : 0 < radius
  scale : ℝ≥0
  denom : Metric.closedBall center radius ⊆ {z | DenomOK z}
  lower : ∀ p ∈ Metric.closedBall center radius, ∀ q ∈ Metric.closedBall center radius,
    dist p q ≤ scale * dist (ratioMap p) (ratioMap q)

private def chartDomain (B : RatioChart) (K : Set ℝ) : Set (Param 256) :=
  Metric.closedBall B.center B.radius ∩
    (fun z : Param 256 => (ratioMap z).2) ⁻¹' (univ.pi fun _ => K)

private def chartImage (B : RatioChart) (K : Set ℝ) : Set (Fin 256 → ℝ) :=
  Prod.snd '' chartDomain B K

private theorem chartCompact (B : RatioChart) {K : Set ℝ} (hK : IsClosed K) :
    IsCompact (chartImage B K) := by
  have hcont : ContinuousOn (fun z : Param 256 => (ratioMap z).2)
      (Metric.closedBall B.center B.radius) := by
    intro z hz
    exact (continuousAt_snd.comp (smooth_ratioMap (B.denom hz)).continuousAt).continuousWithinAt
  have hc : IsClosed (chartDomain B K) :=
    hcont.preimage_isClosed_of_isClosed Metric.isClosed_closedBall
      (isClosed_set_pi fun _ _ => hK)
  exact ((isCompact_closedBall _ _).of_isClosed_subset hc inter_subset_left).image continuous_snd

/- Nets for the ten coefficients and the 256 constrained values transfer
through the local inverse. Their growth rate is below the volume threshold. -/
private theorem chartNull (B : RatioChart) (d : Fin 10) (N : ℕ) :
    volume (chartImage B (shadow '' digitCompact d N)) = 0 := by
  let S := chartDomain B (shadow '' digitCompact d N)
  obtain ⟨R,hR⟩ := exists_nat_gt (B.radius + dist B.center 0)
  let T := univ.pi fun _ : Fin 5 => Icc (-(R : ℝ)) R
  have hs : ratioMap '' S ⊆ (T ×ˢ T) ×ˢ (univ.pi fun _ : Fin 256 => shadow '' digitCompact d N) := by
    rintro _ ⟨z,hz,rfl⟩
    have hdist : dist z B.center ≤ B.radius := hz.1
    have htot : dist z 0 ≤ R := by
      linarith [dist_triangle z B.center 0]
    have hA : dist z.1 0 ≤ R := (le_max_left _ _).trans htot
    have hAp : dist z.1.1 0 ≤ R := (le_max_left _ _).trans hA
    have hAq : dist z.1.2 0 ≤ R := (le_max_right _ _).trans hA
    refine ⟨⟨?_, ?_⟩, hz.2⟩
    · intro i _
      have hb := (dist_le_pi_dist z.1.1 0 i).trans hAp
      simpa only [ratioMap, Pi.zero_apply, Real.dist_eq, _root_.sub_zero, abs_le, mem_Icc]
        using hb
    · intro i _
      have hb := (dist_le_pi_dist z.1.2 0 i).trans hAq
      simpa only [ratioMap, Pi.zero_apply, Real.dist_eq, _root_.sub_zero, abs_le, mem_Icc]
        using hb
  let L : ℝ := max 1 (4*Real.pi)
  have hL : 0 ≤ L := (by norm_num : (0:ℝ) ≤ 1).trans (le_max_left _ _)
  apply thinNet (k := 256) (r := 10^10 * 9^256) (K := (2*R+1)^10 * (10^N)^256)
    (C := 2 * B.scale * L) (by positivity) (by norm_num)
  intro n
  have hp := (intervalNet R n).mono (Subset.refl _) <|
    div_le_div_of_nonneg_right (le_max_left 1 (4*Real.pi)) (by positivity : 0 ≤ (10:ℝ)^n)
  have hq := (digitNet d N n).mono (Subset.refl _) <|
    div_le_div_of_nonneg_right (le_max_right 1 (4*Real.pi)) (by positivity : 0 ≤ (10:ℝ)^n)
  have hpn := hp.pi (div_nonneg hL (by positivity)) 5
  have hqn := hq.pi (div_nonneg hL (by positivity)) 256
  have hbox := ((hpn.prod hpn).prod hqn).mono hs (le_refl _)
  have hnet := hbox.transfer Prod.snd ratioMap (show 0 ≤ (B.scale : ℝ) by positivity)
    (fun p hp q hq => (le_max_right _ _).trans (B.lower p hp.1 q hq.1))
  have hcount :
      (((2*R+1)*10^n)^5 * (((2*R+1)*10^n)^5) * ((10^N*9^n)^256)) =
        ((2*R+1)^10 * (10^N)^256) * (10^10 * 9^256)^n := by
    rw [← pow_add, show 5+5 = 10 by decide]
    calc
      _ = ((2*R+1)^10 * ((10:ℕ)^10)^n) * ((10^N)^256 * (9^256)^n) := by
        rw [mul_pow, mul_pow (10^N), pow_right_comm (10:ℕ) n 10, pow_right_comm (9:ℕ) n 256]
      _ = _ := by
        rw [mul_pow (10^10) (9^256)]
        ring
  rw [hcount, ← mul_div_assoc] at hnet
  exact hnet

private theorem chartDense (B : RatioChart) (d : Fin 10) (N : ℕ) :
    Dense (chartImage B (shadow '' digitCompact d N))ᶜ := by
  apply interior_eq_empty_iff_dense_compl.mp
  by_contra h
  have hnon := nonempty_iff_ne_empty.mpr h
  have hp := isOpen_interior.measure_pos volume hnon
  exact hp.not_ge ((measure_mono interior_subset).trans (chartNull B d N).le)

private theorem smallChartCover : ∃ (T : Set RatioChart), T.Countable ∧
    ∀ z : Param 256, Regular z → ∃ B ∈ T, z ∈ Metric.closedBall B.center B.radius := by
  obtain ⟨T,hT,he⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun B : RatioChart => Metric.ball B.center B.radius) (fun _ => Metric.isOpen_ball)
  refine ⟨T,hT, fun z hz => ?_⟩
  obtain ⟨r,C,hr,hd,hl⟩ := ratio_chart hz
  let B : RatioChart := ⟨z,r,hr,C,hd,hl⟩
  have hm : z ∈ ⋃ B : RatioChart, Metric.ball B.center B.radius :=
    mem_iUnion.mpr ⟨B, Metric.mem_ball_self hr⟩
  rw [← he] at hm
  obtain ⟨B,hB⟩ := mem_iUnion.mp hm
  obtain ⟨hBT,hB⟩ := mem_iUnion.mp hB
  exact ⟨B,hBT,Metric.ball_subset_closedBall hB⟩

/- An infinite fiber would supply 256 distinct points in one excluded chart image. -/
private theorem avoidRatios :
    ∃ f : ℝ ↪ ℝ, ∀ (a : Coeffs) (d : Fin 10) (N : ℕ),
      {z | coeffEval a.2 (f z) ≠ 0 ∧ deriv (ratioEval a) (f z) ≠ 0 ∧
        ratioEval a (f z) ∈ shadow '' digitCompact d N}.Finite := by
  classical
  obtain ⟨T,hT,hcover⟩ := smallChartCover
  letI : Countable T := hT.to_subtype
  let I := T × Fin 10 × ℕ
  obtain ⟨e,he⟩ := exists_injective_nat I
  let U' (j : I) := (chartImage j.1.val (shadow '' digitCompact j.2.1 j.2.2))ᶜ
  have hO (j : I) : IsOpen (U' j) := by
    refine (chartCompact j.1.val ?_).isClosed.isOpen_compl
    have hcont : Continuous shadow := by unfold shadow; fun_prop
    exact ((digitCompact_compact j.2.1 j.2.2).image hcont).isClosed
  have hD (j : I) : Dense (U' j) := chartDense _ _ _
  let U := Function.extend e U' (fun _ => univ)
  have hU (n : ℕ) : IsOpen (U n) ∧ Dense (U n) := by
    by_cases hn : n ∈ range e
    · obtain ⟨j,rfl⟩ := hn
      simpa only [U,he.extend_apply] using And.intro (hO j) (hD j)
    · have hUn : U n = Set.univ := Function.extend_apply' _ _ _ hn
      rw [hUn]
      exact ⟨isOpen_univ,dense_univ⟩
  obtain ⟨f,hf⟩ := genericPool 256 U (fun n => (hU n).1) (fun n => (hU n).2)
  refine ⟨f, fun a d N => ?_⟩
  let V := {z | coeffEval a.2 (f z) ≠ 0 ∧ deriv (ratioEval a) (f z) ≠ 0 ∧
    ratioEval a (f z) ∈ shadow '' digitCompact d N}
  change V.Finite
  by_contra hi
  letI : Infinite V := infinite_coe_iff.mpr hi
  let emb : Fin 256 ↪ ℝ := (Fin.valEmbedding.trans (Infinite.natEmbedding V)).trans
    ⟨Subtype.val, Subtype.val_injective⟩
  let w : Param 256 := (a, fun i => f (emb i))
  have hv (i : Fin 256) : emb i ∈ V := ((Infinite.natEmbedding V) (i : ℕ)).2
  have hreg : Regular w := ⟨fun i => (hv i).1, fun i => (hv i).2.1⟩
  obtain ⟨B,hB,hBw⟩ := hcover w hreg
  let j : I := (⟨B,hB⟩,d,N)
  have hmem := hf (e j) emb
  rw [show U (e j) = U' j from he.extend_apply _ _ _] at hmem
  exact hmem ⟨w, ⟨hBw, fun i _ => (hv i).2.2⟩, rfl⟩

private theorem coeffEval_toFn (P : ℝ[X]) (hP : P.natDegree ≤ 4) (x : ℝ) :
    coeffEval (P.toFn 5) x = P.eval x := by
  calc
    _ = (Polynomial.ofFn 5 (P.toFn 5)).eval x := by
      rw [Polynomial.ofFn_eq_sum_monomial]
      simp only [coeffEval, eval_finsetSum, eval_monomial]
    _ = _ := congrArg (Polynomial.eval x)
      (Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt (show P.natDegree < 5 by omega))

private noncomputable def derivNumerator (P Q : ℝ[X]) : ℝ[X] :=
  P.derivative * Q - P * Q.derivative

private theorem deriv_ratio (P Q : ℝ[X]) (t : ℝ) (hQ : Q.eval t ≠ 0) :
    deriv (fun t => P.eval t / Q.eval t) t = (derivNumerator P Q).eval t / Q.eval t ^ 2 := by
  have h := ((P.hasDerivAt t).div (Q.hasDerivAt t) hQ).deriv
  change deriv (fun x => P.eval x / Q.eval x) t = _ at h
  simpa only [derivNumerator, eval_sub, eval_mul] using h

private theorem derivNumerator_ne (P Q : ℝ[X]) (hQ : Q ≠ 0)
    (hn : ∀ k : ℝ, P ≠ C k * Q) : derivNumerator P Q ≠ 0 := by
  intro h
  have hd (x : ℝ) (hx : Q.eval x ≠ 0) : deriv (fun x => P.eval x / Q.eval x) x = 0 := by
    rw [deriv_ratio P Q x hx, h, eval_zero, _root_.zero_div]
  have ho : IsOpen {x : ℝ | Q.eval x ≠ 0} := isOpen_ne.preimage Q.continuous
  obtain ⟨x,hx⟩ : ∃ x : ℝ, Q.eval x ≠ 0 := by
    by_contra! he
    exact hQ (Polynomial.eq_zero_of_infinite_isRoot Q (Set.infinite_univ.mono (fun x _ => he x)))
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp ho x hx
  rw [Real.ball_eq_Ioo] at hsub
  obtain ⟨c,hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo (x-r) (x+r)).isPreconnected
    (f := fun x => P.eval x / Q.eval x)
    (fun x hx => ((P.hasDerivAt x).div (Q.hasDerivAt x) (hsub hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => hd x (hsub hx))
  have hh : P - C c * Q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (Set.Ioo_infinite (show x-r < x+r by linarith)).mono ?_
    intro y hy
    change (P - C c * Q).eval y = 0
    rw [eval_sub, eval_mul, eval_C, sub_eq_zero]
    exact (div_eq_iff (hsub hy)).mp (hc y hy)
  exact hn c (sub_eq_zero.mp hh)

private theorem parameterPool :
    ∃ f : ℝ ↪ ℝ, ∀ P Q : ℝ[X], P.natDegree ≤ 4 → Q.natDegree ≤ 4 →
      (∀ k : ℝ, P ≠ C k * Q) →
      {z | Q.eval (f z) ≠ 0 ∧ P.eval (f z) / Q.eval (f z) ∈ bad}.Countable := by
  obtain ⟨f,hf⟩ := avoidRatios
  refine ⟨f, fun P Q hP hQ hn => ?_⟩
  by_cases hQz : Q = 0
  · simp [hQz]
  let a : Coeffs := (P.toFn 5,Q.toFn 5)
  have hqa (t : ℝ) : coeffEval a.2 t = Q.eval t := coeffEval_toFn Q hQ t
  have ha : ratioEval a = fun t => P.eval t / Q.eval t := by
    funext t
    exact congrArg₂ (· / ·) (coeffEval_toFn P hP t) (hqa t)
  have hfinite {R : ℝ[X]} (hR : R ≠ 0) : {z | R.eval (f z) = 0}.Finite :=
    (Polynomial.finite_setOfPred_isRoot hR).preimage_embedding f
  have hcrit := hfinite (derivNumerator_ne P Q hQz hn)
  have hval := hfinite (sub_ne_zero.mpr (hn (shadow 1)))
  let V (d : Fin 10) (N : ℕ) := {z | coeffEval a.2 (f z) ≠ 0 ∧ deriv (ratioEval a) (f z) ≠ 0 ∧
    ratioEval a (f z) ∈ shadow '' digitCompact d N}
  refine (hcrit.countable.union (hval.countable.union
    (countable_iUnion fun d => countable_iUnion fun N => (hf a d N).countable))).mono ?_
  intro z hz
  by_cases hc : (derivNumerator P Q).eval (f z) = 0
  · exact Or.inl hc
  right
  rcases bad_cover hz.2 with hs | hs
  · left
    change (P - C (shadow 1) * Q).eval (f z) = 0
    rw [eval_sub, eval_mul, eval_C, sub_eq_zero]
    exact (div_eq_iff hz.1).mp hs
  · right
    obtain ⟨d,hs⟩ := mem_iUnion.mp hs
    obtain ⟨N,hs⟩ := mem_iUnion.mp hs
    refine mem_iUnion.mpr ⟨d,mem_iUnion.mpr ⟨N, ?_⟩⟩
    change z ∈ V d N
    refine ⟨(hqa _).symm ▸ hz.1, ?_, by simpa only [ha] using hs⟩
    rw [ha, deriv_ratio P Q _ hz.1]
    exact div_ne_zero hc (pow_ne_zero _ hz.1)

private def Good (S : Set Plane) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
    ¬ Collinear ℝ ({a, b, c} : Set Plane) →
      recurrentDigits (EuclideanGeometry.angle a b c / (2 * Real.pi))

private theorem goodMono {S T : Set Plane} (h : S ⊆ T) (hT : Good T) : Good S :=
  fun a ha b hb c hc hn => hT a (h ha) b (h hb) c (h hc) hn

open scoped RealInnerProductSpace

private def co (v : Plane) (i : Fin 2) : ℝ := v.ofLp i

private noncomputable def cross (v w : Plane) : ℝ :=
  co v 0 * co w 1 - co v 1 * co w 0

private noncomputable def dot (v w : Plane) : ℝ :=
  co v 0 * co w 0 + co v 1 * co w 1

private theorem dot_inner (v w : Plane) : dot v w = ⟪v, w⟫ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [dot, co, Real.inner_apply, mul_comm]

private theorem dot_self (v : Plane) : dot v v = ‖v‖ ^ 2 := by
  rw [dot_inner, real_inner_self_eq_norm_sq]

private theorem sin_angle_cross {a b c : Plane}
    (h : ¬ Collinear ℝ ({a,b,c} : Set Plane)) :
    (Real.sin (EuclideanGeometry.angle a b c)) ^ 2 =
      cross (a-b) (c-b) ^ 2 / (dot (a-b) (a-b) * dot (c-b) (c-b)) := by
  have hab : a ≠ b := by
    intro he
    exact h (EuclideanGeometry.collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi.mpr
      (Or.inl he))
  have hcb : c ≠ b := by
    intro he
    exact h (EuclideanGeometry.collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi.mpr
      (Or.inr (Or.inl he)))
  let v := a-b
  let w := c-b
  change Real.sin (InnerProductGeometry.angle v w) ^ 2 =
    cross v w ^ 2 / (dot v v * dot w w)
  have hd : (‖v‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab)
  have he : (‖w‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hcb)
  have hcos := Real.sin_sq_add_cos_sq (InnerProductGeometry.angle v w)
  rw [InnerProductGeometry.cos_angle, ← dot_inner, div_pow, mul_pow,
    ← dot_self, ← dot_self] at hcos
  have hden : dot v v * dot w w ≠ 0 := by
    rw [dot_self, dot_self]; positivity
  have hi : cross v w ^ 2 + dot v w ^ 2 = dot v v * dot w w := by
    unfold cross dot
    ring
  calc
    _ = 1 - dot v w ^ 2 / (dot v v * dot w w) := eq_sub_iff_add_eq.mpr hcos
    _ = _ := by
      apply (eq_div_iff hden).mpr
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hden]
      linarith only [hi]

private noncomputable def ray (v u : Plane) (r t : ℝ) : Plane :=
  v + (r*t) • u

private noncomputable def normPoly (v u : Plane) (r : ℝ) : ℝ[X] :=
  C (dot v v) + C (2*r*dot v u) * X + C (r^2 * dot u u) * X^2

private theorem eval_normPoly (v u : Plane) (r t : ℝ) :
    (normPoly v u r).eval t = dot (ray v u r t) (ray v u r t) := by
  simp [normPoly, dot, ray, co]
  ring

private theorem degree_normPoly_le (v u : Plane) (r : ℝ) :
    (normPoly v u r).natDegree ≤ 2 := by
  unfold normPoly
  compute_degree

private theorem degree_normPoly {v u : Plane} {r : ℝ} (hu : u ≠ 0) (hr : r ≠ 0) :
    (normPoly v u r).natDegree = 2 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero (degree_normPoly_le ..)
  have hh : r^2 * dot u u ≠ 0 := by
    rw [dot_self]
    exact mul_ne_zero (pow_ne_zero _ hr) (pow_ne_zero _ (norm_ne_zero_iff.mpr hu))
  convert hh using 1
  norm_num [normPoly, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, -map_mul, -map_pow]

private noncomputable def crossPoly (v w u : Plane) (r s : ℝ) : ℝ[X] :=
  C (cross v w) + C (r * cross u w + s * cross v u) * X

private theorem eval_crossPoly (v w u : Plane) (r s t : ℝ) :
    (crossPoly v w u r s).eval t = cross (ray v u r t) (ray w u s t) := by
  simp [crossPoly, cross, ray, co]
  ring

private theorem cross_ray_self (v u : Plane) (r t : ℝ) :
    cross (ray v u r t) u = cross v u := by
  simp [cross, ray, co]
  ring

private theorem cross_zero_left (w : Plane) : cross 0 w = 0 := by simp [cross, co]

private theorem cross_flip (v w : Plane) : cross v w = -cross w v := by
  unfold cross; ring

private theorem ray_ne_zero {v u : Plane} {r t : ℝ} (h : cross v u ≠ 0) :
    ray v u r t ≠ 0 := by
  intro he
  apply h
  rw [← cross_ray_self v u r t, he, cross_zero_left]

private theorem ratio_nonconstant {v w u : Plane} {r s t : ℝ}
    (hu : u ≠ 0) (hv : ray v u r t ≠ 0) (hw : ray w u s t ≠ 0)
    (hc : cross (ray v u r t) (ray w u s t) ≠ 0)
    (hm : r ≠ 0 ∨ s ≠ 0)
    (hr : s = 0 → cross v u ≠ 0) (hs : r = 0 → cross w u ≠ 0) :
    ∀ k : ℝ, (crossPoly v w u r s)^2 ≠ C k * (normPoly v u r * normPoly w u s) := by
  let P := crossPoly v w u r s ^ 2
  let Q := normPoly v u r * normPoly w u s
  have hP : P ≠ 0 := by
    intro h
    have he := congrArg (Polynomial.eval t) h
    simp [P, eval_crossPoly, hc] at he
  have hdP : P.natDegree ≤ 2 := by
    unfold P crossPoly
    compute_degree
  have hQ : Q ≠ 0 := by
    intro h
    have he := congrArg (Polynomial.eval t) h
    simp [Q, eval_normPoly, dot_self, hv, hw] at he
  have hn₁ : normPoly v u r ≠ 0 := by
    intro h
    have he := congrArg (Polynomial.eval t) h
    simp [eval_normPoly, dot_self, hv] at he
  have hn₂ : normPoly w u s ≠ 0 := by
    intro h
    have he := congrArg (Polynomial.eval t) h
    simp [eval_normPoly, dot_self, hw] at he
  intro k hk
  change P = C k * Q at hk
  have hk0 : k ≠ 0 := by
    intro he
    apply hP
    simpa [he] using hk
  have hedeg : P.natDegree = Q.natDegree := by
    rw [hk, natDegree_C_mul hk0]
  by_cases hcoef : r * cross u w + s * cross v u = 0
  · have hzero : P.natDegree = 0 := by simp [P, crossPoly, hcoef]
    have hdeg : 2 ≤ Q.natDegree := by
      dsimp [Q]
      rw [natDegree_mul hn₁ hn₂]
      rcases hm with h | h
      · rw [degree_normPoly hu h]; omega
      · rw [degree_normPoly hu h]; omega
    omega
  · by_cases hr0 : r = 0
    · let x := -cross v w / (r * cross u w + s * cross v u)
      have hpx : P.eval x = 0 := by
        dsimp [P, x]
        simp [crossPoly]
        field_simp
        <;> ring
      have hqx : Q.eval x ≠ 0 := by
        simp only [Q, eval_mul, eval_normPoly, dot_self, ne_eq, mul_eq_zero, pow_eq_zero_iff,
          OfNat.ofNat_ne_zero, not_false_eq_true, norm_eq_zero, not_or]
        exact ⟨by simpa [ray, hr0] using hv, ray_ne_zero (hs hr0)⟩
      exact (mul_ne_zero hk0 hqx) (by simpa [hpx] using
        (congrArg (Polynomial.eval x) hk).symm)
    · by_cases hs0 : s = 0
      · let x := -cross v w / (r * cross u w + s * cross v u)
        have hpx : P.eval x = 0 := by
          dsimp [P, x]
          simp [crossPoly]
          field_simp
          <;> ring
        have hqx : Q.eval x ≠ 0 := by
          simp only [Q, eval_mul, eval_normPoly, dot_self, ne_eq, mul_eq_zero, pow_eq_zero_iff,
            OfNat.ofNat_ne_zero, not_false_eq_true, norm_eq_zero, not_or]
          exact ⟨ray_ne_zero (hr hs0), by simpa [ray, hs0] using hw⟩
        exact (mul_ne_zero hk0 hqx) (by simpa [hpx] using
          (congrArg (Polynomial.eval x) hk).symm)
      · have h4 : Q.natDegree = 4 := by
          dsimp [Q]
          rw [natDegree_mul hn₁ hn₂, degree_normPoly hu hr0, degree_normPoly hu hs0]
        omega
private theorem existsOutside {S : Set ℝ} (h : #S < 𝔠) : ∃ x : ℝ, x ∉ S := by
  by_contra! hn
  rw [eq_univ_of_forall hn, Cardinal.mk_univ, Cardinal.mk_real] at h
  exact (lt_irrefl _ h)

private theorem notCollinear_distinct {a b c : Plane}
    (h : ¬Collinear ℝ ({a,b,c} : Set Plane)) : a ≠ b ∧ c ≠ b := by
  constructor
  · intro he
    exact h (EuclideanGeometry.collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi.mpr
      (Or.inl he))
  · intro he
    exact h (EuclideanGeometry.collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi.mpr
      (Or.inr (Or.inl he)))

private def speed {S : Set Plane} : S ⊕ Bool → ℝ
  | .inl _ => 0
  | .inr false => 1
  | .inr true => -1

private theorem speed_eq {S : Set Plane} {a b : S ⊕ Bool}
    (h : speed a = speed b) (hne : a ≠ b) :
    ∃ i j : S, a = Sum.inl i ∧ b = Sum.inl j := by
  cases a with
  | inl a =>
    cases b with
    | inl b => exact ⟨a,b,rfl,rfl⟩
    | inr b => cases b <;> norm_num [speed] at h
  | inr a =>
    cases b with
    | inl b => cases a <;> norm_num [speed] at h
    | inr b => cases a <;> cases b <;> norm_num [speed] at h <;> contradiction

/- Choose a line through the midpoint that avoids the old points. All new
angle constraints on the displacement along this line exclude countably many parameters. -/
private theorem extendFromPool (S : Set Plane) (hS : #S < 𝔠) (hGood : Good S) (p : Plane)
    (f : ℝ ↪ ℝ)
    (hf : ∀ P Q : ℝ[X], P.natDegree ≤ 4 → Q.natDegree ≤ 4 →
      (∀ k : ℝ, P ≠ C k * Q) →
      {z | Q.eval (f z) ≠ 0 ∧ P.eval (f z) / Q.eval (f z) ∈ bad}.Countable) :
    ∃ a b, Good (S ∪ ({a, b} : Set Plane)) ∧ p = midpoint ℝ a b := by
  classical
  by_cases hp : p ∈ S
  · refine ⟨p,p,goodMono ?_ hGood, (midpoint_self _ _).symm⟩
    simpa [hp]
  let slope (q : S) := co (q.val - p) 1 / co (q.val - p) 0
  obtain ⟨m,hm⟩ := existsOutside (Cardinal.mk_range_le.trans_lt hS : #(range slope) < 𝔠)
  let u : Plane := WithLp.toLp 2 ![1,m]
  have hu0 : co u 0 = 1 := rfl
  have hu1 : co u 1 = m := rfl
  have hu : u ≠ 0 := by
    intro he
    rw [he] at hu0
    norm_num [co] at hu0
  have hoff (q : S) : cross (q.val - p) u ≠ 0 := by
    intro he
    simp only [cross, hu0, hu1, mul_one, sub_eq_zero] at he
    by_cases hx : co (q.val - p) 0 = 0
    · have hy : co (q.val - p) 1 = 0 := by simpa [hx] using he.symm
      have hqp : q.val = p := by
        apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
        funext i
        fin_cases i
        · exact sub_eq_zero.mp hx
        · exact sub_eq_zero.mp hy
      exact hp (hqp ▸ q.2)
    · exact hm ⟨q, (div_eq_iff hx).mpr (by rw [mul_comm]; exact he.symm)⟩
  let J := S ⊕ Bool
  let bse : J → Plane := Sum.elim Subtype.val (fun _ => p)
  let pt (j : J) (t : ℝ) : Plane := ray (bse j) u (speed j) t
  have ray_sub (a b : J) (t : ℝ) :
      pt a t - pt b t = ray (bse a - bse b) u (speed a - speed b) t := by
    simp only [pt, ray, sub_mul, sub_smul]
    abel
  let E (j : J × J × J) : Set ℝ := {z |
    let a := pt j.1 (f z)
    let b := pt j.2.1 (f z)
    let c := pt j.2.2 (f z)
    ¬ Collinear ℝ ({a,b,c} : Set Plane) ∧
      ¬ recurrentDigits (EuclideanGeometry.angle a b c / (2*Real.pi))}
  have hE (j : J × J × J) : (E j).Countable := by
    by_cases hh : (E j).Nonempty
    · obtain ⟨z,hz⟩ := hh
      let a := j.1
      let b := j.2.1
      let c := j.2.2
      change ¬ Collinear ℝ ({pt a (f z),pt b (f z),pt c (f z)} : Set Plane) ∧ _ at hz
      obtain ⟨hab,hcb⟩ := notCollinear_distinct hz.1
      let v := bse a - bse b
      let w := bse c - bse b
      let r := speed a - speed b
      let s := speed c - speed b
      have hrv (t : ℝ) : pt a t - pt b t = ray v u r t := ray_sub _ _ _
      have hrw (t : ℝ) : pt c t - pt b t = ray w u s t := ray_sub _ _ _
      have hv : ray v u r (f z) ≠ 0 := hrv _ ▸ sub_ne_zero.mpr hab
      have hw : ray w u s (f z) ≠ 0 := hrw _ ▸ sub_ne_zero.mpr hcb
      have hcross : cross (ray v u r (f z)) (ray w u s (f z)) ≠ 0 := by
        intro he
        have hsine := sin_angle_cross hz.1
        simp only [hrv, hrw, he, zero_pow (by decide : 2 ≠ 0), _root_.zero_div] at hsine
        let A := EuclideanGeometry.angle (pt a (f z)) (pt b (f z)) (pt c (f z))
        have hA₀ : A ≠ 0 := fun h => hz.1
          (EuclideanGeometry.collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi.mpr
            (Or.inr (Or.inr (Or.inl h))))
        have hAπ : A ≠ Real.pi := fun h => hz.1
          (EuclideanGeometry.collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi.mpr
            (Or.inr (Or.inr (Or.inr h))))
        have hsin := Real.sin_pos_of_pos_of_lt_pi
          (lt_of_le_of_ne (EuclideanGeometry.angle_nonneg _ _ _) hA₀.symm)
          (lt_of_le_of_ne (EuclideanGeometry.angle_le_pi _ _ _) hAπ)
        exact (pow_ne_zero _ hsin.ne') hsine
      have ha : a ≠ b := fun he => hab (congrArg (fun j => pt j (f z)) he)
      have hc : c ≠ b := fun he => hcb (congrArg (fun j => pt j (f z)) he)
      have hmov : r ≠ 0 ∨ s ≠ 0 := by
        by_contra! hh
        obtain ⟨a',b',ha',hb'⟩ := speed_eq (sub_eq_zero.mp hh.1) ha
        obtain ⟨c',_,hc',_⟩ := speed_eq (sub_eq_zero.mp hh.2) hc
        have pt_old (i : S) : pt (Sum.inl i) (f z) = i.val := by simp [pt, ray, speed, bse]
        have hn := hz.1
        have hd : ¬ recurrentDigits
            (EuclideanGeometry.angle (pt a (f z)) (pt b (f z)) (pt c (f z)) / (2 * Real.pi)) :=
          hz.2
        rw [ha', hb', hc', pt_old, pt_old, pt_old] at hn hd
        exact hd (hGood _ a'.2 _ b'.2 _ c'.2 hn)
      have hdet {i j k : J}
          (hneq : k ≠ j) (heq : speed k = speed j) (hdiff : speed i ≠ speed j) :
          cross (bse i - bse j) u ≠ 0 := by
        obtain ⟨k',j',rfl,rfl⟩ := speed_eq heq hneq
        cases i with
        | inl i => exact (hdiff rfl).elim
        | inr i =>
          change cross (p-j'.val) u ≠ 0
          intro hz
          apply hoff j'
          have hn : cross (p-j'.val) u = -cross (j'.val-p) u := by
            simp [cross, co]
            ring
          linarith
      let P := crossPoly v w u r s ^ 2
      let Q := normPoly v u r * normPoly w u s
      have hp4 : P.natDegree ≤ 4 := by
        apply natDegree_pow_le_of_le (m := 2) 2
        unfold crossPoly
        exact natDegree_add_le_of_degree_le (by simp)
          ((natDegree_C_mul_le ..).trans (natDegree_X_le.trans (by omega)))
      have hq4 : Q.natDegree ≤ 4 := by
        exact (natDegree_mul_le ..).trans (by
          have h₁ := degree_normPoly_le v u r
          have h₂ := degree_normPoly_le w u s
          omega)
      refine (hf P Q hp4 hq4 (ratio_nonconstant hu hv hw hcross hmov ?_ ?_)).mono ?_
      · intro hs
        exact hdet hc (sub_eq_zero.mp hs) (sub_ne_zero.mp (hmov.resolve_right (not_not_intro hs)))
      · intro hr
        exact hdet ha (sub_eq_zero.mp hr) (sub_ne_zero.mp (hmov.resolve_left (not_not_intro hr)))
      · intro x hx
        change ¬ Collinear ℝ ({pt a (f x),pt b (f x),pt c (f x)} : Set Plane) ∧ _ at hx
        obtain ⟨ha,hc⟩ := notCollinear_distinct hx.1
        have h₁ : ray v u r (f x) ≠ 0 := hrv _ ▸ sub_ne_zero.mpr ha
        have h₂ : ray w u s (f x) ≠ 0 := hrw _ ▸ sub_ne_zero.mpr hc
        refine ⟨?_, ?_⟩
        · simp [Q, eval_normPoly, dot_self, h₁, h₂]
        · let x' := EuclideanGeometry.angle (pt a (f x)) (pt b (f x)) (pt c (f x)) / (2*Real.pi)
          have hx' : x' ∈ Icc (0:ℝ) 1 := by
            constructor
            · exact div_nonneg (EuclideanGeometry.angle_nonneg _ _ _) (by positivity)
            · apply (div_le_iff₀ (by positivity)).mpr
              linarith [EuclideanGeometry.angle_le_pi (pt a (f x)) (pt b (f x)) (pt c (f x)),
                Real.pi_pos]
          refine ⟨x', ⟨hx',hx.2⟩, ?_⟩
          have ht : 2*Real.pi*x' = EuclideanGeometry.angle (pt a (f x)) (pt b (f x)) (pt c (f x)) := by
            dsimp [x']; field_simp [Real.pi_ne_zero]
          simpa only [shadow, ht, hrv, hrw, P, Q, eval_pow, eval_mul, eval_crossPoly, eval_normPoly]
            using sin_angle_cross hx.1
    · have he : E j = ∅ := not_nonempty_iff_eq_empty.mp hh
      rw [he]
      exact countable_empty
  have hJ : #J < 𝔠 := by
    rw [Cardinal.mk_sum, Cardinal.mk_bool]
    simp only [Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt Cardinal.aleph0_lt_continuum.le hS
      (lt_of_lt_of_le (by norm_num) Cardinal.aleph0_lt_continuum.le)
  have h3 : #(J × J × J) < 𝔠 := by
    simp only [Cardinal.mk_prod, Cardinal.lift_id]
    exact Cardinal.mul_lt_of_lt Cardinal.aleph0_lt_continuum.le hJ
      (Cardinal.mul_lt_of_lt Cardinal.aleph0_lt_continuum.le hJ hJ)
  have hsmall : #(⋃ j, E j) < 𝔠 :=
    Cardinal.mk_iUnion_le E |>.trans_lt <|
      Cardinal.mul_lt_of_lt Cardinal.aleph0_lt_continuum.le h3
        ((ciSup_le' fun j => (hE j).le_aleph0).trans_lt Cardinal.aleph0_lt_continuum)
  obtain ⟨z,hz⟩ := existsOutside hsmall
  have pt_old (i : S) : pt (Sum.inl i) (f z) = i.val := by simp [pt, ray, speed, bse]
  have hpoint (x : Plane) (hx : x ∈ S ∪ ({pt (.inr false) (f z),pt (.inr true) (f z)} : Set Plane)) :
      ∃ i, pt i (f z) = x := by
    rcases hx with hx | hx
    · exact ⟨.inl ⟨x,hx⟩, pt_old ⟨x,hx⟩⟩
    · simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact ⟨.inr false,rfl⟩
      · exact ⟨.inr true,rfl⟩
  refine ⟨pt (.inr false) (f z), pt (.inr true) (f z), ?_, ?_⟩
  · intro a ha b hb c hc h
    obtain ⟨a,rfl⟩ := hpoint a ha
    obtain ⟨b,rfl⟩ := hpoint b hb
    obtain ⟨c,rfl⟩ := hpoint c hc
    by_contra hn
    exact hz (mem_iUnion.mpr ⟨(a,b,c),h,hn⟩)
  · simpa [pt, ray, speed, bse, sub_eq_add_neg] using (midpoint_add_sub ℝ p (f z • u)).symm

private theorem planeCard : #Plane = 𝔠 := by
  rw [Cardinal.mk_congr (WithLp.equiv 2 (Fin 2 → ℝ)), Cardinal.mk_arrow,
    Cardinal.mk_real, Cardinal.mk_fin]
  simp only [Cardinal.lift_id]
  exact Cardinal.power_nat_eq (le_of_lt Cardinal.aleph0_lt_continuum) (by decide)

private def pairPoints {I : Type} (f : I → Plane × Plane) : Set Plane :=
  range fun e : I × Bool => if e.2 then (f e.1).1 else (f e.1).2

private theorem mem_pairPoints {I : Type} {f : I → Plane × Plane} {x : Plane} :
    x ∈ pairPoints f ↔ ∃ i, x = (f i).1 ∨ x = (f i).2 := by
  constructor
  · rintro ⟨⟨i, b⟩, rfl⟩
    cases b <;> simp <;> exact ⟨i, by simp⟩
  · rintro ⟨i, rfl | rfl⟩
    · exact ⟨(i, true), rfl⟩
    · exact ⟨(i, false), rfl⟩

private theorem pairPointsSmall {I : Type} {f : I → Plane × Plane}
    (h : #I < 𝔠) : #(pairPoints f) < 𝔠 := by
  apply Cardinal.mk_range_le.trans_lt
  rw [Cardinal.mk_prod, Cardinal.mk_bool]
  simp only [Cardinal.lift_id]
  exact Cardinal.mul_lt_of_lt (by exact le_of_lt Cardinal.aleph0_lt_continuum) h
    (lt_of_lt_of_le (by norm_num) (le_of_lt Cardinal.aleph0_lt_continuum))

private theorem extendGood (S : Set Plane) (hS : #S < 𝔠) (hGood : Good S) (p : Plane) :
    ∃ a b, Good (S ∪ ({a, b} : Set Plane)) ∧ p = midpoint ℝ a b := by
  obtain ⟨f,hf⟩ := parameterPool
  exact extendFromPool S hS hGood p f hf

/- Every triple in the final union already occurs at the largest of its three stages. -/
private theorem buildPlane
    (extend : ∀ S : Set Plane, #S < 𝔠 → Good S → ∀ p : Plane,
      ∃ a b, Good (S ∪ ({a, b} : Set Plane)) ∧ p = midpoint ℝ a b) :
    ∃ M : Set Plane, Good M ∧
      ∀ p : Plane, p ∈ M ∨ ∃ a ∈ M, ∃ b ∈ M, p = midpoint ℝ a b := by
  classical
  let I := (𝔠 : Cardinal).ord.ToType
  have hI : #I = 𝔠 := by
    change #(Ordinal.ToType (Cardinal.ord 𝔠)) = 𝔠
    rw [← Ordinal.card_type (· < ·), Ordinal.type_toType, Cardinal.card_ord]
  let e : I ≃ Plane := (Cardinal.eq.mp (hI.trans planeCard.symm)).some
  let step : (i : I) → ((j : I) → j < i → Plane × Plane) → Plane × Plane :=
    fun i g =>
      let S := pairPoints (fun j : Iio i => g j.1 j.2)
      if h : Good S then
        let H := extend S (pairPointsSmall (Cardinal.mk_Iio_toType_ord_lt i)) h (e i)
        (H.choose, H.choose_spec.choose)
      else (e i, e i)
  let f : I → Plane × Plane := (wellFounded_lt (α := I)).fix step
  let past : I → Set Plane := fun i => pairPoints (fun j : Iio i => f j)
  have hstep (i : I) (hi : Good (past i)) :
      Good (past i ∪ ({(f i).1, (f i).2} : Set Plane)) ∧
        e i = midpoint ℝ (f i).1 (f i).2 := by
    have eqf : f i = step i (fun j _ => f j) := WellFounded.fix_eq _ _ _
    let H := extend (past i) (pairPointsSmall (Cardinal.mk_Iio_toType_ord_lt i)) hi (e i)
    have heq : f i = (H.choose, H.choose_spec.choose) := by
      rw [eqf]
      change (if h : Good (past i) then _ else _) = _
      rw [dif_pos hi]
    rw [heq]
    exact H.choose_spec.choose_spec
  have hpast (i : I) : Good (past i) := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro a ha b hb c hc habc
      obtain ⟨j, hj⟩ := mem_pairPoints.mp ha
      obtain ⟨k, hk⟩ := mem_pairPoints.mp hb
      obtain ⟨l, hl⟩ := mem_pairPoints.mp hc
      let m : I := max j.val (max k.val l.val)
      have hm : m < i := max_lt j.2 (max_lt k.2 l.2)
      have memStage (q : Iio i) (x : Plane)
          (hx : x = (f q).1 ∨ x = (f q).2) (hq : q.val ≤ m) :
          x ∈ past m ∪ ({(f m).1, (f m).2} : Set Plane) := by
        rcases lt_or_eq_of_le hq with h | h
        · exact Or.inl (mem_pairPoints.mpr ⟨⟨q.val, h⟩, hx⟩)
        · exact Or.inr (by simpa [h] using hx)
      exact (hstep m (ih m hm)).1 _ (memStage j _ hj (le_max_left _ _))
        _ (memStage k _ hk ((le_max_left _ _).trans (le_max_right _ _)))
        _ (memStage l _ hl ((le_max_right _ _).trans (le_max_right _ _))) habc
  have hmemb (m q : I) (x : Plane) (hx : x = (f q).1 ∨ x = (f q).2) (hq : q ≤ m) :
      x ∈ past m ∪ ({(f m).1, (f m).2} : Set Plane) := by
    rcases lt_or_eq_of_le hq with h | rfl
    · exact Or.inl (mem_pairPoints.mpr ⟨⟨q, h⟩, hx⟩)
    · exact Or.inr (by simpa using hx)
  refine ⟨pairPoints f, ?_, ?_⟩
  · intro a ha b hb c hc habc
    obtain ⟨j, hj⟩ := mem_pairPoints.mp ha
    obtain ⟨k, hk⟩ := mem_pairPoints.mp hb
    obtain ⟨l, hl⟩ := mem_pairPoints.mp hc
    let m := max j (max k l)
    exact (hstep m (hpast m)).1 _ (hmemb m j _ hj (le_max_left _ _))
      _ (hmemb m k _ hk ((le_max_left _ _).trans (le_max_right _ _)))
      _ (hmemb m l _ hl ((le_max_right _ _).trans (le_max_right _ _))) habc
  · intro p
    obtain ⟨i, rfl⟩ := e.surjective p
    exact Or.inr ⟨(f i).1, mem_pairPoints.mpr ⟨i, Or.inl rfl⟩,
      (f i).2, mem_pairPoints.mpr ⟨i, Or.inr rfl⟩, (hstep i (hpast i)).2⟩

theorem OMA.solution : type_of% @OMA.S_mo_293843.main :=
  buildPlane extendGood
