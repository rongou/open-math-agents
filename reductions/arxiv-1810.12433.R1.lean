import OMAStatements.S_arxiv_1810_12433

namespace OMA.R_arxiv_1810_12433_R1
open Filter Finset
open scoped Topology Classical

/-- Only one density sequence is needed for each margin and lower bound on
the constant. The deletion tests count large degrees without sorting. -/
def H1 : Prop :=
  ∀ δ M : ℝ, 0 < δ → 0 < M → ∃ C : ℝ, M ≤ C ∧
    Tendsto (fun n : ℕ =>
      let q := C * Real.log (n:ℝ) / (n:ℝ)
      let bad := fun G : SimpleGraph (Fin n) =>
        ∃ H : SimpleGraph (Fin n), H ≤ G ∧ ¬ (G \ H).IsHamiltonian ∧
          ∀ i : Fin n, 2 * (i.val + 1) < n →
            let r : ℝ := (i.val + 1 : ℕ)
            let count := fun z : ℝ =>
              ((univ.filter fun v => z < ((H.neighborSet v).ncard:ℝ)).card : ℝ)
            count (((n:ℝ) - r)*q - δ*n*q) < r ∨
            count (r*q - δ*n*q) < (n:ℝ) - r - δ*n
      ∑ G ∈ univ.filter bad, q ^ G.edgeSet.ncard * (1-q) ^ (n.choose 2 - G.edgeSet.ncard))
      atTop (𝓝 0)

/-- Simultaneous one-sided degree concentration under independent sampling.
The deterministic input has maximum degree at most np. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, 0 < M ∧ ∀ C ≥ M,
    ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, 0 < p → p ≤ 1 →
      let q := C * Real.log (n:ℝ) / (n:ℝ)
      q ≤ p → ∀ H : SimpleGraph (Fin n),
      (∀ v, ((H.neighborSet v).ncard:ℝ) ≤ n*p) →
      let t := q/p
      (1/2:ℝ) ≤ ∑ K ∈ (univ : Finset (SimpleGraph (Fin n))).filter (fun K =>
        ∀ v, (((H ⊓ K).neighborSet v).ncard:ℝ) ≤
          ((H.neighborSet v).ncard:ℝ) * t + δ*n*q),
          t ^ K.edgeSet.ncard * (1-t) ^ (n.choose 2 - K.edgeSet.ncard)

/-- Normalization and the product law for intersecting two independent
binomial graphs, expressed as a finite sum. -/
def H3 : Prop :=
  ∀ n : ℕ, ∀ p t : ℝ, 0 ≤ p → p ≤ 1 → 0 ≤ t → t ≤ 1 →
    let w := fun (x : ℝ) (G : SimpleGraph (Fin n)) =>
      x ^ G.edgeSet.ncard * (1-x) ^ (n.choose 2 - G.edgeSet.ncard)
    (∑ G, w p G) = 1 ∧ ∀ (b : SimpleGraph (Fin n) → Prop) [DecidablePred b],
      (∑ G, w p G * ∑ K ∈ univ.filter (fun K => b (G ⊓ K)), w t K) =
        ∑ G ∈ univ.filter b, w (p*t) G

section
variable {n : ℕ}

theorem count_lt (d : Fin n → ℕ) (σ : Equiv.Perm (Fin n))
    (hs : ∀ i j, i ≤ j → d (σ j) ≤ d (σ i)) (i : Fin n) (x : ℝ)
    (e : Fin n → ℕ) (hb : ∀ v, d v ≤ d (σ i) → (e v:ℝ) ≤ x) :
    ((univ.filter fun v => x < (e v:ℝ)).card:ℝ) < ((i.val+1:ℕ):ℝ) := by
  have sub : (univ.filter fun v => x < (e v:ℝ)) ⊆ (Iio i).image σ := by
    intro v hv
    refine mem_image.mpr ⟨σ.symm v,mem_Iio.mpr ?_,σ.apply_symm_apply _⟩
    by_contra! h
    exact (not_lt_of_ge (hb v (by simpa using hs i (σ.symm v) h))) (mem_filter.mp hv).2
  have a := (card_le_card sub).trans card_image_le
  rw [Fin.card_Iio] at a
  exact_mod_cast Nat.lt_succ_of_le a

theorem degree_cap (hn : 3 ≤ n) (p ε : ℝ) (hp : 0 < p) (he : 0 < ε) (big : 1 < ε*n)
    (d : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) (hs : ∀ i j, i ≤ j → d (σ j) ≤ d (σ i))
    (ha : ∀ i : Fin n, 2 * (i.val + 1) < n →
      let r : ℝ := (i.val + 1 : ℕ)
      (d (σ i):ℝ) ≤ ((n:ℝ)-r)*p - ε*n*p ∨
      ∃ j : Fin n, (j.val+1:ℤ) = ⌊(n:ℝ)-r-ε*n⌋ ∧ (d (σ j):ℝ) ≤ r*p-ε*n*p) :
    ∀ v, (d v:ℝ) ≤ n*p := by
  intro v
  let i : Fin n := ⟨0,by omega⟩
  have a : (d v:ℝ) ≤ d (σ i) := by
    exact_mod_cast (show d v ≤ d (σ i) by simpa using hs i (σ.symm v) (Nat.zero_le _))
  apply a.trans
  rcases ha i (by simp [i]; omega) with h | ⟨j,hj,b⟩
  · simp only [i,Nat.zero_add,Nat.cast_one] at h
    linarith [show 0 ≤ ε*n*p by positivity]
  · simp only [i,Nat.zero_add,Nat.cast_one] at b
    linarith [show (0:ℝ) ≤ d (σ j) by positivity,mul_lt_mul_of_pos_right big hp]

theorem rank_transfer (p q ε : ℝ) (hp : 0 < p) (hq : 0 < q) (he : 0 < ε)
    (d e : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) (hs : ∀ i j, i ≤ j → d (σ j) ≤ d (σ i))
    (ha : ∀ i : Fin n, 2 * (i.val + 1) < n →
      let r : ℝ := (i.val + 1 : ℕ)
      (d (σ i):ℝ) ≤ ((n:ℝ)-r)*p - ε*n*p ∨
      ∃ j : Fin n, (j.val+1:ℤ) = ⌊(n:ℝ)-r-ε*n⌋ ∧ (d (σ j):ℝ) ≤ r*p-ε*n*p)
    (sample : ∀ v, (e v:ℝ) ≤ d v * (q/p) + ε/2*n*q) :
    ∀ i : Fin n, 2 * (i.val + 1) < n →
      let r : ℝ := (i.val + 1 : ℕ)
      let count := fun z : ℝ => ((univ.filter fun v => z < (e v:ℝ)).card : ℝ)
      count (((n:ℝ) - r)*q - ε/2*n*q) < r ∨
      count (r*q - ε/2*n*q) < (n:ℝ) - r - ε/2*n := by
  have bound (j : Fin n) (x : ℝ) (b : (d (σ j):ℝ) ≤ x*p - ε*n*p) :
      ((univ.filter fun v => x*q-ε/2*n*q < (e v:ℝ)).card:ℝ) < ((j.val+1:ℕ):ℝ) := by
    apply count_lt d σ hs j
    intro v hv
    have dv : (d v:ℝ) ≤ x*p - ε*n*p := le_trans (by exact_mod_cast hv) b
    refine (sample v).trans ?_
    calc
      _ ≤ (x*p - ε*n*p) * (q/p) + ε/2*n*q :=
        add_le_add_left (mul_le_mul_of_nonneg_right dv (by positivity)) _
      _ = _ := by field_simp; ring
  intro i hi
  let r : ℝ := (i.val+1:ℕ)
  rcases ha i hi with a | ⟨j,hj,b⟩
  · exact Or.inl (bound i ((n:ℝ)-r) a)
  · right
    have hj' : ((j.val+1:ℕ):ℝ) ≤ (n:ℝ)-r-ε*n := by
      have h := Int.floor_le ((n:ℝ)-r-ε*n)
      rw [← hj] at h
      push_cast at h ⊢
      exact h
    exact (bound j r b).trans_le (hj'.trans (by linarith [show 0 ≤ ε*n by positivity]))

theorem failure_transfer (G H K : SimpleGraph (Fin n)) (h : ¬ (G \ H).IsHamiltonian) :
    ¬ ((G ⊓ K) \ (H ⊓ K)).IsHamiltonian := by
  intro cycle
  apply h
  refine cycle.mono ?_
  intro u v huv
  rw [SimpleGraph.sdiff_adj,SimpleGraph.inf_adj,SimpleGraph.inf_adj] at huv
  exact (SimpleGraph.sdiff_adj _ _ _ _).mpr ⟨huv.1.1,fun e => huv.2 ⟨e,huv.1.2⟩⟩

theorem transport {X : Type} [Fintype X] (g t k : X → ℝ)
    (merge : X → X → X) (good bad : X → Prop) [DecidablePred bad]
    (hg : ∀ x, 0 ≤ g x) (ht : ∀ y, 0 ≤ t y)
    (norm : ∑ x, g x = 1)
    (law : (∑ x, g x * ∑ y ∈ univ.filter (fun y => bad (merge x y)), t y) =
      ∑ z ∈ univ.filter bad, k z)
    (liftFailure : ∀ x, ¬ good x →
      1/2 ≤ ∑ y ∈ univ.filter (fun y => bad (merge x y)), t y) :
    1 - 2 * ∑ z ∈ univ.filter bad, k z ≤ ∑ x ∈ univ.filter good, g x ∧
    ∑ x ∈ univ.filter good, g x ≤ 1 := by
  have split := sum_filter_add_sum_filter_not univ good g
  rw [norm] at split
  have upper : 0 ≤ ∑ x ∈ univ.filter (fun x => ¬ good x), g x :=
    sum_nonneg (fun x _ => hg x)
  have lower : (∑ x ∈ univ.filter (fun x => ¬ good x), g x) * (1/2) ≤
      ∑ z ∈ univ.filter bad, k z := by
    rw [← law,Finset.sum_mul]
    refine le_trans (b := ∑ x ∈ univ.filter (fun x => ¬ good x),
      g x * ∑ y ∈ univ.filter (fun y => bad (merge x y)), t y) ?_ ?_
    · exact sum_le_sum (fun x hx =>
        mul_le_mul_of_nonneg_left (liftFailure x (mem_filter.mp hx).2) (hg x))
    · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun x _ _ => mul_nonneg (hg x) (sum_nonneg fun y _ => ht y))
  constructor <;> linarith

end

set_option maxHeartbeats 480000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_1810_12433.main := by
  intro sparse concentration productLaw ε he
  let δ := ε/2
  have hd : 0 < δ := half_pos he
  obtain ⟨M,hm,hM⟩ := concentration δ hd
  obtain ⟨C,hc,hC⟩ := sparse δ M hd hm
  have hc0 := hm.trans_le hc
  refine ⟨C,hc0,?_⟩
  intro p hp hlarge
  let q := fun n : ℕ => C * Real.log (n:ℝ) / (n:ℝ)
  let w := fun (n : ℕ) (x : ℝ) (G : SimpleGraph (Fin n)) =>
    x ^ G.edgeSet.ncard * (1-x) ^ (n.choose 2 - G.edgeSet.ncard)
  let bad := fun (n : ℕ) (G : SimpleGraph (Fin n)) =>
    ∃ H : SimpleGraph (Fin n), H ≤ G ∧ ¬ (G \ H).IsHamiltonian ∧
      ∀ i : Fin n, 2 * (i.val + 1) < n →
        let r : ℝ := (i.val + 1 : ℕ)
        let count := fun z : ℝ =>
          ((univ.filter fun v => z < ((H.neighborSet v).ncard:ℝ)).card : ℝ)
        count (((n:ℝ)-r)*q n - δ*n*q n) < r ∨
        count (r*q n - δ*n*q n) < (n:ℝ)-r-δ*n
  let good := fun (n : ℕ) (G : SimpleGraph (Fin n)) =>
    ∀ H : SimpleGraph (Fin n), H ≤ G →
      (∃ σ : Equiv.Perm (Fin n),
        (∀ i j, i ≤ j → (H.neighborSet (σ j)).ncard ≤ (H.neighborSet (σ i)).ncard) ∧
        ∀ i : Fin n, 2 * (i.val + 1) < n →
          let r : ℝ := (i.val + 1 : ℕ)
          ((H.neighborSet (σ i)).ncard:ℝ) ≤ ((n:ℝ)-r)*p n - ε*n*p n ∨
          ∃ j : Fin n, (j.val+1:ℤ) = ⌊(n:ℝ)-r-ε*n⌋ ∧
            ((H.neighborSet (σ j)).ncard:ℝ) ≤ r*p n-ε*n*p n) → (G \ H).IsHamiltonian
  let loss := fun n : ℕ => ∑ G ∈ univ.filter (bad n), w n (q n) G
  let mass := fun n : ℕ => ∑ G ∈ @Finset.filter _ (good n) (fun v => Classical.propDecidable _) univ, w n (p n) G
  have limit : Tendsto loss atTop (𝓝 0) := hC
  have eventuallyBig : ∀ᶠ n : ℕ in atTop, 1 < ε*n := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1/ε))]
      with n hn
    rw [mul_comm]
    exact (div_lt_iff₀ he).mp hn
  have compare : ∀ᶠ n : ℕ in atTop, 1 - 2*loss n ≤ mass n ∧ mass n ≤ 1 := by
    filter_upwards [eventually_ge_atTop 3,hlarge,hM C hc,eventuallyBig] with n hn hqp hconc big
    have nl : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hq : 0 < q n := div_pos (mul_pos hc0 (Real.log_pos nl)) ((by norm_num : (0:ℝ) < 1).trans nl)
    have hp0 : 0 < p n := lt_of_lt_of_le hq hqp
    let t := q n / p n
    have ht : 0 < t := div_pos hq hp0
    have ht1 : t ≤ 1 := (div_le_one hp0).mpr hqp
    have pt : p n * t = q n := mul_div_cancel₀ _ hp0.ne'
    obtain ⟨norm,law⟩ := productLaw n (p n) t hp0.le (hp n).2 ht.le ht1
    rw [pt] at law
    have nonneg (x : ℝ) (h : 0 ≤ x) (h1 : x ≤ 1) (G : SimpleGraph (Fin n)) : 0 ≤ w n x G :=
      mul_nonneg (pow_nonneg h _) (pow_nonneg (sub_nonneg.mpr h1) _)
    have aux := transport (w n (p n)) (w n t) (w n (q n)) (· ⊓ ·) (good n) (bad n)
      (nonneg _ hp0.le (hp n).2) (nonneg _ ht.le ht1) norm (law (bad n))
    unfold loss mass
    exact aux (by
      intro G fail
      unfold good at fail
      rw [not_forall] at fail
      obtain ⟨H,h⟩ := fail
      obtain ⟨sub,neg⟩ := Classical.not_imp.mp h
      obtain ⟨⟨σ,hs,ha⟩,noCycle⟩ := Classical.not_imp.mp neg
      let d := fun v => (H.neighborSet v).ncard
      have cap := degree_cap hn (p n) ε hp0 he big d σ hs ha
      refine (hconc (p n) hp0 (hp n).2 hqp H cap).trans ?_
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun K _ _ => nonneg _ ht.le ht1 K)
      intro K hK
      refine mem_filter.mpr ⟨mem_univ _, H ⊓ K, inf_le_inf_right _ sub,
        failure_transfer G H K noCycle, ?_⟩
      exact rank_transfer (p n) (q n) ε hp0 hq he d (fun v => ((H ⊓ K).neighborSet v).ncard)
        σ hs ha (mem_filter.mp hK).2)
  have lower : Tendsto (fun n => 1 - 2*loss n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (limit.const_mul 2)
  change Tendsto mass atTop (𝓝 1)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds
    (compare.mono fun _ h => h.1) (compare.mono fun _ h => h.2)

end OMA.R_arxiv_1810_12433_R1
