import OMAStatements.S_mo_431078

open Filter Set Metric Topology TopologicalSpace
open OMA.S_mo_431078

namespace OMA

abbrev RigidCube (n : ℕ) := Fin n → unitInterval

lemma rigid_segment (n : ℕ) (hn : 0 < n) {W : Set (RigidCube n)} (hW : IsOpen W)
    {x : RigidCube n} (hx : x ∈ W) :
    ∃ (q : C(↑unitInterval, RigidCube n)) (s : C(RigidCube n, ℝ)),
      range q ⊆ W ∧ (∀ z, s z ∈ Icc (0 : ℝ) 1) ∧ ∀ t, s (q t) = (t : ℝ) := by
  classical
  let i : Fin n := ⟨0, hn⟩
  let F : ↑unitInterval → RigidCube n := fun t => Function.update x i t
  have hF : Continuous F := by
    apply continuous_pi
    intro j
    by_cases h : j = i
    · subst j
      simp only [F, Function.update_self]
      exact continuous_id
    · simpa only [F, Function.update_of_ne h] using
        (continuous_const : Continuous fun _ : ↑unitInterval => x j)
  have hxF : x i ∈ F ⁻¹' W := by simpa [F] using hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ((hW.preimage hF).mem_nhds hxF)
  let a : ℝ := x i
  let u : ℝ := max 0 (a - ε / 2)
  let v : ℝ := min 1 (a + ε / 2)
  have ha0 : 0 ≤ a := (x i).2.1
  have ha1 : a ≤ 1 := (x i).2.2
  have hu0 : 0 ≤ u := le_max_left ..
  have hv1 : v ≤ 1 := min_le_left ..
  have huv : u < v := by
    apply max_lt_iff.mpr
    constructor <;> apply lt_min_iff.mpr <;> constructor <;> linarith
  let L : ↑unitInterval → ℝ := fun t => u + (v - u) * (t : ℝ)
  have hL (t : ↑unitInterval) : L t ∈ Icc u v := by
    have hb : 0 ≤ v - u := sub_nonneg.mpr huv.le
    exact ⟨le_add_of_nonneg_right (mul_nonneg hb t.2.1), by
      dsimp [L]
      nlinarith [mul_le_mul_of_nonneg_left t.2.2 hb]⟩
  let Q : ↑unitInterval → ↑unitInterval := fun t => ⟨L t,
    hu0.trans (hL t).1, (hL t).2.trans hv1⟩
  let q : C(↑unitInterval, RigidCube n) := ⟨F ∘ Q, hF.comp (by
    apply Continuous.subtype_mk
    change Continuous L
    unfold L
    fun_prop)⟩
  let s : C(RigidCube n, ℝ) := ⟨fun z => min 1 (max 0 (((z i : ℝ) - u) / (v - u))), by
    have hzi : Continuous (fun z : RigidCube n => (z i : ℝ)) :=
      continuous_subtype_val.comp (continuous_apply i)
    fun_prop⟩
  refine ⟨q, s, ?_, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    apply hball (a := Q t)
    change |L t - a| < ε
    have h₁ := (le_max_right 0 (a - ε / 2)).trans (hL t).1
    have h₂ := (hL t).2.trans (min_le_right 1 (a + ε / 2))
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · intro z
    exact ⟨le_min (by norm_num) (le_max_left ..), min_le_left ..⟩
  · intro t
    change min 1 (max 0 (((F (Q t) i : ℝ) - u) / (v - u))) = (t : ℝ)
    have he : (((F (Q t) i : ℝ) - u) / (v - u)) = (t : ℝ) := by
      simp only [F, Function.update_self]
      change (u + (v - u) * (t : ℝ) - u) / (v - u) = (t : ℝ)
      apply (div_eq_iff (sub_ne_zero.mpr huv.ne')).2
      ring
    rw [he, max_eq_right t.2.1, min_eq_right t.2.2]

lemma rigid_fold (a r : ℝ) (hr : 0 < r) :
    ∃ p : C(ℝ, ℝ), (∀ z, |p z - z| ≤ 2 * r) ∧ p a = a + 2*r ∧ p (a+r) = a-r := by
  let b (c z : ℝ) := max 0 (2*r - 2*|z-c|)
  let p : C(ℝ, ℝ) := ⟨fun z => z + b a z - b (a+r) z, by unfold b; fun_prop⟩
  have hb (c z : ℝ) : 0 ≤ b c z ∧ b c z ≤ 2*r := by
    exact ⟨le_max_left .., max_le (by linarith) (by linarith [abs_nonneg (z-c)])⟩
  refine ⟨p, fun z => abs_le.mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · change -(2*r) ≤ z + b a z - b (a+r) z - z
    linarith [(hb a z).1, (hb (a+r) z).2]
  · change z + b a z - b (a+r) z - z ≤ 2*r
    linarith [(hb a z).2, (hb (a+r) z).1]
  · change a + b a a - b (a+r) a = _
    have he : a - (a+r) = -r := by ring
    simp [b, he, abs_of_pos hr, max_eq_right (show 0 ≤ 2*r by positivity)]
  · change a+r + b a (a+r) - b (a+r) (a+r) = _
    have he : a+r-a = r := by ring
    simp [b, he, abs_of_pos hr, max_eq_right (show 0 ≤ 2*r by positivity)]
    ring

lemma rigid_barrier {a r : ℝ} (hr : 0 < r) {p : ℝ → ℝ}
    (hp : ∀ z, |p z - z| ≤ 2*r) (hpa : p a = a+2*r) (hpb : p (a+r) = a-r)
    (z : C(↑unitInterval, ℝ)) : ¬ ∀ t : ↑unitInterval,
      |a + r*(8*(t : ℝ)-4) - p (z t)| < r := by
  intro he
  have h0 := (abs_lt.mp (he 0)).1
  have h1 := (abs_lt.mp (he 1)).2
  change -r < a + r*(8*0-4) - p (z 0) at h0
  change a + r*(8*1-4) - p (z 1) < r at h1
  have hz0 : z 0 ≤ a := by linarith [(abs_le.mp (hp (z 0))).1]
  have hz1 : a+r ≤ z 1 := by linarith [(abs_le.mp (hp (z 1))).2]
  obtain ⟨t, ht, hzt⟩ := intermediate_value_Icc (show (0 : ↑unitInterval) ≤ 1 by exact zero_le_one)
    z.continuous.continuousOn ⟨by linarith, hz1⟩
  obtain ⟨s, hs, hzs⟩ := intermediate_value_Icc ht.1 z.continuous.continuousOn
    (show a ∈ Icc (z 0) (z t) from ⟨hz0, by rw [hzt]; linarith⟩)
  have hs' := (abs_lt.mp (he s)).1
  have ht' := (abs_lt.mp (he t)).2
  rw [hzs, hpa] at hs'
  rw [hzt, hpb] at ht'
  have hst : (s : ℝ) ≤ (t : ℝ) := hs.2
  linarith [mul_le_mul_of_nonneg_left hst hr.le]

def rigidGood (n : ℕ) (U V : Set (RigidCube n)) : Set C(RigidCube n, ℝ) :=
  {f | ¬ ∃ h : C(RigidCube n, RigidCube n), MapsTo h U V ∧ ∀ x ∈ U, f (h x) = f x}

lemma rigid_local (n : ℕ) (hn : 0 < n) {U V : Set (RigidCube n)} (hU : IsOpen U)
    (hUn : U.Nonempty) (hd : Disjoint (closure U) (closure V)) :
    Dense (interior (rigidGood n U V)) := by
  apply Metric.dense_iff.mpr
  intro g ε hε
  obtain ⟨x, hx⟩ := hUn
  let a := g x
  let r := ε / 10
  have hr : 0 < r := by dsimp [r]; positivity
  let W := U ∩ g ⁻¹' ball a r
  have hW : IsOpen W := hU.inter (isOpen_ball.preimage g.continuous)
  have hxW : x ∈ W := ⟨hx, mem_ball_self hr⟩
  obtain ⟨q, s, hq, hs, hsq⟩ := rigid_segment n hn hW hxW
  have hqU (t : ↑unitInterval) : q t ∈ U := (hq (mem_range_self t)).1
  have hqclosed : IsClosed (range q) := (isCompact_range q.continuous).isClosed
  have hdW : Disjoint Wᶜ (range q) := Set.disjoint_left.mpr (fun _ hz hzq => hz (hq hzq))
  obtain ⟨A, hA0, hA1, hA⟩ := exists_continuous_zero_one_of_isClosed hW.isClosed_compl hqclosed hdW
  obtain ⟨B, hB0, hB1, hB⟩ := exists_continuous_zero_one_of_isClosed isClosed_closure isClosed_closure hd
  obtain ⟨p, hp, hpa, hpb⟩ := rigid_fold a r hr
  let m (z : RigidCube n) := a + r*(8*s z-4)
  let G : C(RigidCube n, ℝ) := ⟨fun z => g z + A z*(m z-g z) + B z*(p (g z)-g z), by
    unfold m
    fun_prop⟩
  have hGq (t : ↑unitInterval) : G (q t) = a + r*(8*(t : ℝ)-4) := by
    have ha : A (q t) = 1 := hA1 (mem_range_self t)
    have hb : B (q t) = 0 := hB0 (subset_closure (hqU t))
    change g (q t) + A (q t)*(m (q t)-g (q t)) + B (q t)*(p (g (q t))-g (q t)) = _
    rw [ha, hb, show m (q t) = a + r*(8*(t : ℝ)-4) by unfold m; rw [hsq]]
    ring
  have hGV {z : RigidCube n} (hz : z ∈ V) : G z = p (g z) := by
    have ha : A z = 0 := hA0 (show z ∈ Wᶜ from fun hw =>
      Set.disjoint_left.mp hd (subset_closure hw.1) (subset_closure hz))
    have hb : B z = 1 := hB1 (subset_closure hz)
    change g z + A z*(m z-g z) + B z*(p (g z)-g z) = _
    rw [ha, hb]
    ring
  have hGg : dist G g ≤ 5*r := (ContinuousMap.dist_le (by positivity)).mpr (by
    intro z
    rw [Real.dist_eq]
    change |g z + A z*(m z-g z) + B z*(p (g z)-g z) - g z| ≤ 5*r
    by_cases hz : z ∈ W
    · have hb : B z = 0 := hB0 (subset_closure hz.1)
      have hg : |g z-a| < r := by simpa only [Real.dist_eq] using (mem_ball.mp hz.2)
      have hm : |m z-g z| ≤ 5*r := by
        have h₁ : 0 ≤ s z := (hs z).1
        have h₂ : s z ≤ 1 := (hs z).2
        have hg' := abs_lt.mp hg
        apply abs_le.mpr
        dsimp only [m]
        constructor <;> nlinarith [mul_nonneg hr.le h₁, mul_le_mul_of_nonneg_left h₂ hr.le]
      rw [hb]
      have he : g z + A z*(m z-g z) + 0*(p (g z)-g z) - g z = A z*(m z-g z) := by ring
      rw [he, abs_mul, abs_of_nonneg (hA z).1]
      simpa using mul_le_mul (hA z).2 hm (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    · have ha : A z = 0 := hA0 hz
      rw [ha]
      have he : g z + 0*(m z-g z) + B z*(p (g z)-g z) - g z = B z*(p (g z)-g z) := by ring
      rw [he, abs_mul, abs_of_nonneg (hB z).1]
      have hh := mul_le_mul (hB z).2 (hp (g z)) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
      linarith)
  refine ⟨G, mem_ball.mpr (lt_of_le_of_lt hGg (by dsimp [r]; linarith)), ?_⟩
  apply mem_interior_iff_mem_nhds.mpr
  apply Metric.mem_nhds_iff.mpr
  refine ⟨r/2, by positivity, ?_⟩
  intro f hf
  change dist f G < r / 2 at hf
  rintro ⟨h, hh, he⟩
  apply rigid_barrier hr hp hpa hpb (g.comp (h.comp q))
  intro t
  have hdif (z : RigidCube n) : |G z - f z| < r/2 := by
    rw [← Real.dist_eq]
    exact (ContinuousMap.dist_apply_le_dist z).trans_lt (by rwa [dist_comm])
  have hdif₁ := abs_lt.mp (hdif (q t))
  have hdif₂ := abs_lt.mp (hdif (h (q t)))
  rw [hGq] at hdif₁
  rw [hGV (hh (hqU t)), he _ (hqU t)] at hdif₂
  change |a + r*(8*(t : ℝ)-4) - p (g (h (q t)))| < r
  exact abs_lt.mpr ⟨by linarith [hdif₁.1, hdif₂.2], by linarith [hdif₁.2, hdif₂.1]⟩

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_431078.main := by
  classical
  intro n
  by_cases hn : n = 0
  · subst n
    apply Filter.mem_of_superset Filter.univ_mem
    intro f _ h _ x
    exact Subsingleton.elim _ _
  have hn' : 0 < n := Nat.pos_of_ne_zero hn
  obtain ⟨b, hb⟩ := exists_seq_basis (RigidCube n)
  let J := {ij : ℕ × ℕ // (b ij.1).Nonempty ∧ Disjoint (closure (b ij.1)) (closure (b ij.2))}
  let T : J → Set C(RigidCube n, ℝ) := fun ij => interior (OMA.rigidGood n (b ij.val.1) (b ij.val.2))
  have hT : (⋂ ij, T ij) ∈ residual C(RigidCube n, ℝ) := by
    apply countable_iInter_mem.mpr
    intro ij
    have hbo : IsOpen (b ij.val.1) := hb.isOpen (mem_range_self ij.val.1)
    exact residual_of_dense_open isOpen_interior (OMA.rigid_local n hn' hbo ij.2.1 ij.2.2)
  apply Filter.mem_of_superset hT
  intro f hf h he x
  change h x = x
  by_contra hne
  let d := dist (h x) x / 3
  have hd : 0 < d := by dsimp [d]; exact div_pos (dist_pos.mpr hne) (by norm_num)
  obtain ⟨_, ⟨j, rfl⟩, hxj, hj⟩ := hb.exists_subset_of_mem_open
    (mem_ball_self (x := h x) hd) isOpen_ball
  have ho : IsOpen (ball x d ∩ h ⁻¹' b j) :=
    isOpen_ball.inter ((hb.isOpen (mem_range_self j)).preimage h.continuous)
  obtain ⟨_, ⟨i, rfl⟩, hxi, hi⟩ := hb.exists_subset_of_mem_open
    (show x ∈ ball x d ∩ h ⁻¹' b j from ⟨mem_ball_self hd, hxj⟩) ho
  have hdis : Disjoint (closure (b i)) (closure (b j)) := by
    refine Set.disjoint_left.mpr (fun z hz₁ hz₂ => ?_)
    have h₁ := (closure_minimal (fun y hy => ball_subset_closedBall (hi hy).1) isClosed_closedBall) hz₁
    have h₂ := (closure_minimal (hj.trans ball_subset_closedBall) isClosed_closedBall) hz₂
    have hd₁ : dist z x ≤ d := mem_closedBall.mp h₁
    have hd₂ : dist z (h x) ≤ d := mem_closedBall.mp h₂
    have ht := dist_triangle (h x) z x
    rw [dist_comm (h x) z] at ht
    dsimp [d] at hd₁ hd₂ hd
    linarith
  have hgood : f ∈ OMA.rigidGood n (b i) (b j) :=
    interior_subset (mem_iInter.mp hf (⟨(i, j), ⟨x, hxi⟩, hdis⟩ : J))
  exact hgood ⟨h, fun _ hz => (hi hz).2, fun z _ => congrFun he z⟩