import OMAStatements.S_mo_512681

/-!
# Large squares in smooth approximations of Jordan curves

For each sufficiently small positive tolerance ε, we construct a smooth embedded
circle within Fréchet distance ε of the given Jordan curve and containing the
vertices of a square of side strictly greater than 2ε.

Small chords occur in every direction. The exceptional directions for which
both endpoints have an empty tangent disk have Hausdorff dimension at most 1/2
after projection. A perturbation of a nonexceptional chord gives four strict
ε-matches. A simple sampled polygon approximates the given parametrization,
and local smooth roundings preserve embedding. Disjointly supported smooth
plane diffeomorphisms then move four matched points to the square's vertices.

Question by Sam Benner: https://mathoverflow.net/questions/512681
Registered Lean statement: https://github.com/lefttosolve2/open-math-agents/pull/135172
Proof credit: @jh005479-sudo.
-/

section
noncomputable section
open Set Topology Filter
namespace ApproximationPolygon

abbrev Plane := EuclideanSpace ℝ (Fin 2)

structure Knots (g : ℝ → Plane) (β r : ℝ) (n : ℕ) where
  t : ℕ → ℝ
  period : t n = t 0 + 1
  step_time : ∀ i < n, t i < t (i+1)
  small_time : ∀ i < n, t (i+1)-t i < β
  small_edge : ∀ i < n, dist (g (t i)) (g (t (i+1))) < r

def Nonadjacent (n i j : ℕ) : Prop := i+1 < j ∧ j+1 < i+n

/-- The affine interpolant, on one knot interval. -/
def edge (p q : Plane) (s : ℝ) : Plane := (1-s) • p + s • q

end ApproximationPolygon
end
end

section
noncomputable section
open Set Topology Filter
namespace ApproximationPolygon

variable {g : ℝ→Plane} {β r : ℝ} {n : ℕ}

theorem monotone_knots (K : Knots g β r n) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    K.t i ≤ K.t j := by
  induction j with
  | zero => simp_all
  | succ j ih =>
    by_cases h : i ≤ j
    · exact (ih h (by omega)).trans (K.step_time j (by omega)).le
    · obtain rfl : i=j+1 := by omega
      exact le_rfl

private theorem knot_length (K : Knots g β r n) {i : ℕ} (hi : i ≤ n) (_hb : 0 < β) :
    K.t i-K.t 0 ≤ i*β := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := (K.small_time i (by omega)).le
    have h' := ih (by omega)
    push_cast
    linarith

theorem initial_nonempty (gb : ∀ x y : ℝ, |x-y| < β → dist (g x) (g y) < r)
    (hb : 0 < β) : ∃ n, Nonempty (Knots g β r n) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1/β)
  have iN : (0:ℝ) < N := lt_trans (by positivity) hN
  have hstep : 1/(N:ℝ) < β := by
    have h : (1:ℝ) < N*β := (div_lt_iff₀ hb).mp hN
    exact (div_lt_iff₀ iN).mpr (by linarith)
  let t (i : ℕ) : ℝ := i/N
  have hdiff (i : ℕ) : t (i+1)-t i=1/N := by dsimp [t];push_cast;ring
  refine ⟨N,⟨t,?_,?_,?_,?_⟩⟩
  · simp [t,iN.ne']
  · intro i _; linarith [hdiff i,one_div_pos.mpr iN]
  · intro i _; simpa [hdiff] using hstep
  · intro i _; apply gb
    rw [abs_sub_comm,hdiff,abs_of_pos (one_div_pos.mpr iN)]
    exact hstep

/-- Drop all knots in the open forward interval (i,j). -/
private theorem skip_forward (K : Knots g β r n) {i j : ℕ} (hij : i+1 < j) (hj : j < n)
    (ht : K.t j-K.t i < β) (he : dist (g (K.t i)) (g (K.t j)) < r) :
    ∃ m < n, Nonempty (Knots g β r m) := by
  let d := j-i-1
  let m := n-d
  have hdm : 0 < d ∧ i < m ∧ m+d=n ∧ i+1+d=j := by dsimp [d,m];omega
  let a (k : ℕ) := if k ≤ i then k else k+d
  have h0 : a 0=0 := by simp [a]
  have hm : a m=n := by simp [a,not_le.mpr hdm.2.1,hdm.2.2.1]
  have step (k : ℕ) (hk : k < m) : a (k+1)=a k+1 ∧ a k < n ∨ k=i := by
    by_cases h : k=i
    · exact Or.inr h
    · left; by_cases hl : k < i
      · simp [a,show k+1 ≤ i by omega,hl.le];omega
      · simp [a,show ¬ k ≤ i by omega,show ¬ k+1 ≤ i by omega];omega
  refine ⟨m,by omega,⟨fun k ↦ K.t (a k),by rw [hm,h0,K.period],?_,?_,?_⟩⟩
  · intro k hk
    rcases step k hk with ⟨hw,hl⟩|rfl
    · rw [hw]; exact K.step_time _ hl
    · simp [a,hdm.2.2.2]
      exact (K.step_time k (by omega)).trans_le (monotone_knots K (by omega) (by omega))
  · intro k hk
    rcases step k hk with ⟨hw,hl⟩|rfl
    · rw [hw]; exact K.small_time _ hl
    · simpa [a,hdm.2.2.2] using ht
  · intro k hk
    rcases step k hk with ⟨hw,hl⟩|rfl
    · rw [hw]; exact K.small_edge _ hl
    · simpa [a,hdm.2.2.2] using he

/-- Keep the block from i through j and join j back to i at the next period. -/
private theorem skip_wrap (gper : Function.Periodic g 1) (K : Knots g β r n)
    {i j : ℕ} (hij : i < j) (hj : j < n) (hwrap : j+1 < i+n)
    (ht : 1+K.t i-K.t j < β) (he : dist (g (K.t i)) (g (K.t j)) < r) :
    ∃ m < n, Nonempty (Knots g β r m) := by
  let m := j-i+1
  have hm : 0 < m ∧ m < n ∧ i+m=j+1 := by dsimp [m];omega
  let a (k : ℕ) := if k < m then K.t (i+k) else K.t i+1
  have h0 : a 0=K.t i := by simp [a,hm.1]
  have hend : a m=K.t i+1 := by simp [a]
  have hgap : K.t j < K.t i+1 := by
    have ha := (K.step_time j hj).trans_le (monotone_knots K (by omega) (le_refl n))
    rw [K.period] at ha
    linarith [monotone_knots K (Nat.zero_le i) (by omega)]
  refine ⟨m,hm.2.1,⟨a,by rw [hend,h0],?_,?_,?_⟩⟩
  · intro k hk
    by_cases h : k+1 < m
    · simpa [a,h,hk,Nat.add_assoc] using K.step_time (i+k) (by omega)
    · have hx : i+k=j := by omega
      simpa [a,h,hk,hx] using hgap
  · intro k hk
    by_cases h : k+1 < m
    · simpa [a,h,hk,Nat.add_assoc] using K.small_time (i+k) (by omega)
    · have hx : i+k=j := by omega
      simpa [a,h,hk,hx,add_comm] using ht
  · intro k hk
    by_cases h : k+1 < m
    · simpa [a,h,hk,Nat.add_assoc] using K.small_edge (i+k) (by omega)
    · have hx : i+k=j := by omega
      simpa [a,h,hk,hx,gper (K.t i),dist_comm] using he

/-- A minimum-cardinality cyclic subdivision has the prescribed spatial
separation for all its nonneighbors. Constraints refer to original knot times. -/
theorem separated_knots (gper : Function.Periodic g 1) (hb : 0 < β) (hb' : β ≤ 1/5)
    (start : ∃ n, Nonempty (Knots g β r n))
    (inverse : ∀ x y : ℝ, x ≤ y → y ≤ x+1 → dist (g x) (g y) < r →
       y-x < β ∨ 1+x-y < β) :
    ∃ n, 5 ≤ n ∧ ∃ K : Knots g β r n,
       ∀ i j : ℕ, j < n → Nonadjacent n i j → r ≤ dist (g (K.t i)) (g (K.t j)) := by
  classical
  let N := Nat.find start
  obtain ⟨K⟩ := Nat.find_spec start
  have kn : 5 ≤ N := by
    by_contra! hn
    have hk := knot_length K (le_refl N) hb
    rw [K.period] at hk
    have hN : (N:ℝ) ≤ 4 := by exact_mod_cast (show N ≤ 4 by omega)
    nlinarith [mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  refine ⟨N,kn,K,?_⟩
  intro i j hj hn
  by_contra! hc
  have hij := hn.1
  have hw := hn.2
  have hij' : i ≤ j := by omega
  have h1 := monotone_knots K hij' hj.le
  have h2 := monotone_knots K (Nat.zero_le i) (by omega)
  have h3 := monotone_knots K hj.le (le_refl N)
  rw [K.period] at h3
  obtain hd|hd := inverse _ _ h1 (by linarith) hc
  · obtain ⟨m,hm,h⟩ := skip_forward K hij hj hd hc
    exact (Nat.find_min start hm) h
  · obtain ⟨m,hm,h⟩ := skip_wrap gper K (by omega) hj hw hd hc
    exact (Nat.find_min start hm) h

end ApproximationPolygon
end
end

section
noncomputable section
open Set Filter Topology
namespace ApproximationPolygon

def loop (γ : Circle → Plane) (t : ℝ) : Plane := γ (Real.fourierChar t)

private theorem uniform_arg : UniformContinuous Real.fourierChar := by
  have h : UniformContinuous Circle.expHom :=
    uniformContinuous_addMonoidHom_of_continuous (f:=Circle.expHom) Circle.exp.continuous
  exact h.comp (uniformContinuous_const_smul (2*Real.pi) : UniformContinuous (fun t : ℝ ↦ (2*Real.pi) • t))

theorem uniform_loop {γ : Circle → Plane} (hc : Continuous γ) : UniformContinuous (loop γ) :=
  (CompactSpace.uniformContinuous_of_continuous hc).comp uniform_arg

theorem loop_periodic (γ : Circle → Plane) : Function.Periodic (loop γ) 1 := by
  intro t
  simp [loop,Real.fourierChar_apply',mul_add]

private theorem phase_nonzero {t : ℝ} (ht : 0 < t) (ht' : t < 1) : Real.fourierChar t ≠ 1 := by
  intro h
  obtain ⟨k,hk⟩ := Circle.exp_eq_one.mp h
  have hk' : t = (k:ℝ) := (mul_left_inj' (by positivity : 2*Real.pi ≠ 0)).mp (by simpa only [mul_comm t] using hk)
  have h0 : (0:ℝ) < k := hk' ▸ ht
  have h1 : (k:ℝ) < 1 := hk' ▸ ht'
  exact (show ¬ ((0:ℤ) < k ∧ k < 1) by omega) ⟨by exact_mod_cast h0,by exact_mod_cast h1⟩

private theorem inverse_radius {γ : Circle→Plane} (hc : Continuous γ) (hi : Function.Injective γ)
    {β : ℝ} (hb : 0 < β) (hβ : β ≤ 1/5) :
    ∃ r : ℝ, 0 < r ∧ ∀ x y : ℝ, x ≤ y → y ≤ x+1 → dist (loop γ x) (loop γ y) < r →
      y-x < β ∨ 1+x-y < β := by
  let A := Icc β (1-β) ×ˢ (univ : Set Circle)
  have hA : IsCompact A := isCompact_Icc.prod isCompact_univ
  have hne : A.Nonempty := ⟨(β,1),⟨le_rfl,by linarith⟩,trivial⟩
  let f (p : ℝ×Circle) := dist (γ p.2) (γ (Real.fourierChar p.1 * p.2))
  have hf : Continuous f := (hc.comp continuous_snd).dist (hc.comp ((Real.continuous_fourierChar.comp continuous_fst).mul continuous_snd))
  have pos (p) (hp : p∈A) : 0 < f p := by
    apply dist_pos.mpr
    intro hz
    have h := hi hz
    have h1 : Real.fourierChar p.1=1 := (mul_right_cancel (b:=p.2) (by simpa using h.symm : Real.fourierChar p.1*p.2=1*p.2))
    exact phase_nonzero (by linarith [hp.1.1]) (by linarith [hp.1.2]) h1
  obtain ⟨p,hp,hmin⟩ := hA.exists_isMinOn hne hf.continuousOn
  refine ⟨f p,pos p hp,?_⟩
  intro x y _ _ hdist
  by_contra! h
  have hq : (y-x,Real.fourierChar x) ∈ A := ⟨⟨h.1,by linarith [h.2]⟩,trivial⟩
  have hlow := hmin hq
  have heq : Real.fourierChar (y-x) * Real.fourierChar x = Real.fourierChar y := by
    rw [← AddChar.map_add_eq_mul,sub_add_cancel]
  exact (not_le_of_gt hdist) (by simpa [f,loop,heq] using hlow)

theorem sample_polygon {γ : Circle→Plane} (hc : Continuous γ) (hi : Function.Injective γ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ β r : ℝ, 0 < β ∧ β ≤ 1/5 ∧ 0 < r ∧ r < ε ∧
      (∀ x y : ℝ, |x-y|<β → dist (loop γ x) (loop γ y) < ε) ∧
      ∃ n, 5 ≤ n ∧ ∃ K : Knots (loop γ) β r n,
        ∀ i j : ℕ, j < n → Nonadjacent n i j → r ≤ dist (loop γ (K.t i)) (loop γ (K.t j)) := by
  have un := uniform_loop hc
  obtain ⟨b,hb,hu⟩ := Metric.uniformContinuous_iff.mp un ε hε
  let β := min b (1/5)
  have hp : 0 < β := lt_min hb (by norm_num)
  have h5 : β ≤ 1/5 := min_le_right _ _
  obtain ⟨a,ha,hinv⟩ := inverse_radius hc hi hp h5
  let r := min a (ε/2)
  have hr : 0 < r := lt_min ha (by positivity)
  obtain ⟨c,hc',hu'⟩ := Metric.uniformContinuous_iff.mp un r hr
  let s := min β c
  have hs : 0 < s := lt_min hp hc'
  have initial := initial_nonempty (g:=loop γ) (β:=s) (r:=r)
    (fun x y h ↦ hu' (by simpa [Real.dist_eq] using h.trans_le (min_le_right β c))) hs
  obtain ⟨N,⟨K⟩⟩ := initial
  let K' : Knots (loop γ) β r N := {K with small_time := fun i hi ↦ (K.small_time i hi).trans_le (min_le_left _ _)}
  refine ⟨β,r,hp,h5,hr,by exact (min_le_right _ _).trans_lt (by linarith),?_,?_⟩
  · intro x y h; apply hu; simpa [Real.dist_eq] using h.trans_le (min_le_left b (1/5))
  · exact separated_knots (loop_periodic γ) hp h5 ⟨N,⟨K'⟩⟩
      (fun x y h1 h2 h3 ↦ hinv _ _ h1 h2 (h3.trans_le (min_le_left _ _)))

end ApproximationPolygon
end
end

section
noncomputable section
open Set Filter Topology
namespace ApproximationPolygon

theorem edge_line (A B : Plane) (s : ℝ) : edge A B s = AffineMap.lineMap A B s :=
  (AffineMap.lineMap_apply_module A B s).symm

theorem edge_mem {A B : Plane} {s : ℝ} (hs : s∈Icc 0 1) : edge A B s ∈ segment ℝ A B :=
  ⟨1-s,s,by linarith [hs.2],hs.1,by ring,rfl⟩

/-- The two paired long cross-distances preclude any crossing of short edges. -/
theorem disjoint_edges {A B C D : Plane} {r : ℝ}
    (hAB : dist A B<r) (hCD : dist C D<r) (hAC : r≤dist A C) (hBD : r≤dist B D) :
    Disjoint (segment ℝ A B) (segment ℝ C D) := by
  apply Set.disjoint_left.mpr
  intro y hab hcd
  have h1 := (mem_segment_iff_wbtw.mp hab).dist_add_dist
  have h2 := (mem_segment_iff_wbtw.mp hcd).dist_add_dist
  linarith [dist_triangle A y C,dist_triangle B y D,dist_comm B y,dist_comm C y]

/-- Opposite ends of two incident short edges are farther apart than either
edge. An intersection of the edges away from the joint is therefore impossible. -/
theorem adjacent_meet {A B C : Plane} {r : ℝ}
    (hAB : dist A B<r) (hBC : dist B C<r) (hAC : r≤dist A C) {y : Plane}
    (h1 : y∈segment ℝ A B) (h2 : y∈segment ℝ B C) : y=B := by
  by_contra h
  have hne : y-B≠0 := sub_ne_zero.mpr h
  have ha : SameRay ℝ (y-B) (A-B) := (mem_segment_iff_wbtw.mp h1).symm.sameRay_vsub_left
  have hb : SameRay ℝ (y-B) (C-B) := (mem_segment_iff_wbtw.mp h2).sameRay_vsub_left
  have hr := (ha.symm.trans hb (fun H ↦ (hne H).elim)).norm_sub
  have hs : dist A C = |dist A B - dist B C| := by
    rw [dist_comm B C,dist_eq_norm,dist_eq_norm,dist_eq_norm]
    convert hr using 2; abel
  rw [hs] at hAC
  have hlt : |dist A B-dist B C|<r :=
    abs_lt.mpr ⟨by linarith [dist_nonneg (x:=A) (y:=B)],by linarith [dist_nonneg (x:=B) (y:=C)]⟩
  exact hlt.not_ge hAC

variable {g : ℝ→Plane} {β r : ℝ} {n : ℕ}

def V (K : Knots g β r n) (i : ℕ) := g (K.t (i%n))

theorem V_eq (K : Knots g β r n) (per : Function.Periodic g 1) {i : ℕ}
    (hn : 0<n) (hi : i≤n) : V K i=g (K.t i) := by
  rcases eq_or_lt_of_le hi with rfl|h
  · simp [V,K.period,per (K.t 0)]
  · simp [V,Nat.mod_eq_of_lt h]

theorem short_side (K : Knots g β r n) (per : Function.Periodic g 1) {i : ℕ} (hi : i<n) :
    dist (V K i) (V K (i+1))<r := by
  rw [V_eq K per (by omega) hi.le,V_eq K per (by omega) (by omega)]
  exact K.small_edge i hi

theorem nonneighbor_edges (K : Knots g β r n) (per : Function.Periodic g 1)
    (sep : ∀ i j : ℕ, j<n → Nonadjacent n i j → r≤dist (g (K.t i)) (g (K.t j)))
    {i j : ℕ} (hj : j<n) (hij : Nonadjacent n i j) :
    Disjoint (segment ℝ (V K i) (V K (i+1))) (segment ℝ (V K j) (V K (j+1))) := by
  obtain ⟨ha,hb⟩ := hij
  apply disjoint_edges (short_side K per (by omega : i<n)) (short_side K per hj)
  · rw [V_eq K per (by omega) (by omega),V_eq K per (by omega) hj.le]
    exact sep _ _ hj ⟨ha,hb⟩
  · by_cases hw : j+1=n
    · have h0 : V K (j+1)=g (K.t 0) := by simp [V,hw]
      rw [h0,dist_comm,V_eq K per (by omega) (by omega)]
      exact sep 0 (i+1) (by omega) ⟨by omega,by omega⟩
    · rw [V_eq K per (by omega) (by omega),V_eq K per (by omega) (by omega)]
      exact sep (i+1) (j+1) (by omega) ⟨by omega,by omega⟩

theorem next_two_long (K : Knots g β r n) (hn : 5≤n)
    (sep : ∀ i j : ℕ, j<n → Nonadjacent n i j → r≤dist (g (K.t i)) (g (K.t j)))
    {i : ℕ} (hi : i<n) : r≤dist (V K i) (V K (i+2)) := by
  simp only [V,Nat.mod_eq_of_lt hi]
  by_cases he : i+2<n
  · rw [Nat.mod_eq_of_lt he]
    exact sep _ _ he ⟨by omega,by omega⟩
  · have m : (i+2)%n=i+2-n := by
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    rw [m,dist_comm]
    exact sep _ _ hi ⟨by omega,by omega⟩

theorem bridge_close (K : Knots g β r n) {ε : ℝ} (small : ∀ x y : ℝ, |x-y|<β → dist (g x) (g y)<ε)
    {i : ℕ} (hi : i<n) {u : ℝ} (hu : u∈Icc (K.t i) (K.t (i+1)))
    {s : ℝ} (hs : s∈Icc 0 1) :
    dist (edge (g (K.t i)) (g (K.t (i+1))) s) (g u) < ε := by
  have hgap := K.small_time i hi
  have h1 : dist (g (K.t i)) (g u)<ε := small _ _ (by
    rw [abs_of_nonpos (sub_nonpos.mpr hu.1)];linarith [hu.2])
  have h2 : dist (g (K.t (i+1))) (g u)<ε := small _ _ (by
    rw [abs_of_nonneg (sub_nonneg.mpr hu.2)];linarith [hu.1])
  exact convex_ball (g u) ε h1 h2 (sub_nonneg.mpr hs.2) hs.1 (by ring)

end ApproximationPolygon
end
end

section
noncomputable section
open Set Topology Filter
open scoped BigOperators
namespace ApproximationPolygon

variable {g : ℝ→Plane} {β r : ℝ} {n : ℕ}

def ramp (a b x : ℝ) := min 1 (max 0 ((x-a)/(b-a)))

private theorem ramp_zero {a b x : ℝ} (hab : a < b) (hx : x ≤ a) : ramp a b x=0 := by
  simp [ramp,max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr hab.le))]
private theorem ramp_one {a b x : ℝ} (hab : a < b) (hx : b ≤ x) : ramp a b x=1 := by
  have h : 1 ≤ (x-a)/(b-a) := (le_div_iff₀ (sub_pos.mpr hab)).mpr (by linarith)
  exact min_eq_left (h.trans (le_max_right _ _))
private theorem ramp_in {a b x : ℝ} (hab : a < b) (hx : x∈Icc a b) :
    ramp a b x=(x-a)/(b-a) := by
  have hn := div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hab.le)
  have h1 : (x-a)/(b-a) ≤ 1 := (div_le_iff₀ (sub_pos.mpr hab)).mpr (by linarith [hx.2])
  simp [ramp,max_eq_right hn,min_eq_right h1]

def fraction (K : Knots g β r n) (i : ℕ) (u : ℝ) := (u-K.t i)/(K.t (i+1)-K.t i)

def increment (K : Knots g β r n) (u : ℝ) (i : ℕ) :=
  ramp (K.t i) (K.t (i+1)) u • (g (K.t (i+1)) - g (K.t i))

def interp (K : Knots g β r n) (u : ℝ) :=
  g (K.t 0) + ∑ i ∈ Finset.range n, increment K u i

theorem continuous_interp (K : Knots g β r n) : Continuous (interp K) := by
  unfold interp increment ramp
  fun_prop

theorem fraction_mem (K : Knots g β r n) {i} (hi : i < n) {u} (hu : u∈Icc (K.t i) (K.t (i+1))) :
    fraction K i u ∈ Icc 0 1 := by
  have hh := sub_pos.mpr (K.step_time i hi)
  exact ⟨div_nonneg (sub_nonneg.mpr hu.1) hh.le,(div_le_iff₀ hh).mpr (by linarith [hu.2])⟩

theorem interp_on (K : Knots g β r n) {j} (hj : j < n) {u} (hu : u∈Icc (K.t j) (K.t (j+1))) :
    interp K u=edge (g (K.t j)) (g (K.t (j+1))) (fraction K j u) := by
  have before (k : ℕ) (hk : k ≤ j) : ∑ i ∈ Finset.range k, increment K u i = g (K.t k)-g (K.t 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ,ih (by omega)]
      rw [increment,ramp_one (K.step_time k (by omega)) ((monotone_knots K hk hj.le).trans hu.1),one_smul]
      abel
  have total : ∑ i ∈ Finset.range n, increment K u i = ∑ i ∈ Finset.range (j+1), increment K u i := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro i hi hj'
    have h1 := Finset.mem_range.mp hi
    have h2 : j+1 ≤ i := by simpa using hj'
    rw [increment,ramp_zero (K.step_time i h1) (hu.2.trans (monotone_knots K h2 h1.le)),zero_smul]
  rw [interp,total,Finset.sum_range_succ,before _ le_rfl,increment,ramp_in (K.step_time j hj) hu,
    edge_line,AffineMap.lineMap_apply_module']
  unfold fraction
  abel

theorem find_edge (K : Knots g β r n) {u : ℝ} (hu : u∈Ico (K.t 0) (K.t n)) :
    ∃ i < n, u∈Ico (K.t i) (K.t (i+1)) := by
  classical
  have hex : ∃ j : ℕ, j ≤ n ∧ u < K.t j := ⟨n,le_rfl,hu.2⟩
  let j := Nat.find hex
  have hj : j ≤ n ∧ u < K.t j := Nat.find_spec hex
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by rintro h;rw [h] at hj;linarith [hu.1,hj.2])
  have hik : i < j := by omega
  have hnot := Nat.find_min hex hik
  exact ⟨i,by omega,by push Not at hnot;exact ⟨hnot (by omega),by simpa [hi] using hj.2⟩⟩

private theorem interp_endpoints (K : Knots g β r n) (per : Function.Periodic g 1) (hn : 0 < n) :
    interp K (K.t 0)=interp K (K.t 0+1) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have h0 : K.t 0∈Icc (K.t 0) (K.t (0+1)) := ⟨le_rfl,(K.step_time 0 hn).le⟩
  have hl : m < m+1 := Nat.lt_succ_self _
  have h1 : K.t (m+1)∈Icc (K.t m) (K.t (m+1)) := ⟨(K.step_time m hl).le,le_rfl⟩
  rw [← K.period,interp_on K hn h0,interp_on K hl h1]
  have hh : K.t (m+1)-K.t m ≠ 0 := (sub_pos.mpr (K.step_time _ hl)).ne'
  simp [edge,fraction,hh]
  rw [K.period,per]

def circuit (K : Knots g β r n) : AddCircle (1:ℝ) → Plane :=
  AddCircle.liftIco 1 (K.t 0) (interp K)

theorem circuit_continuous (K : Knots g β r n) (per : Function.Periodic g 1) (hn : 0 < n) :
    Continuous (circuit K) :=
  AddCircle.liftIco_continuous (interp_endpoints K per hn) (continuous_interp K).continuousOn

theorem circuit_on (K : Knots g β r n) {j} (hj : j < n) {u : ℝ} (hu : u∈Ico (K.t j) (K.t (j+1))) :
    circuit K u=edge (g (K.t j)) (g (K.t (j+1))) (fraction K j u) := by
  rw [circuit,AddCircle.liftIco_coe_apply]
  · exact interp_on K hj ⟨hu.1,hu.2.le⟩
  · refine ⟨(monotone_knots K (Nat.zero_le j) hj.le).trans hu.1,?_⟩
    rw [← K.period]
    exact hu.2.trans_le (monotone_knots K (by omega) le_rfl)

end ApproximationPolygon
end
end

section
noncomputable section
open Set Topology Filter
namespace ApproximationPolygon
variable {g : ℝ→Plane} {β r : ℝ} {n : ℕ}

theorem short_side_all (K : Knots g β r n) (per : Function.Periodic g 1) (hn : 0 < n) (i : ℕ) :
    dist (V K i) (V K (i+1)) < r := by
  simpa only [V,Nat.mod_mod,Nat.mod_add_mod] using short_side K per (Nat.mod_lt i hn)

theorem side_ne (K : Knots g β r n) (per : Function.Periodic g 1) (hn : 5 ≤ n)
    (sep : ∀ i j : ℕ, j < n → Nonadjacent n i j → r ≤ dist (g (K.t i)) (g (K.t j)))
    {i : ℕ} (hi : i < n) : V K i ≠ V K (i+1) := by
  intro h
  have h1 := next_two_long K hn sep hi
  rw [h] at h1
  exact (short_side_all K per (by omega) (i+1)).not_ge h1

private theorem edge_ne_end {A B : Plane} (hne : A ≠ B) {s : ℝ} (hs : s < 1) : edge A B s ≠ B := by
  intro h
  rw [edge_line] at h
  exact hs.ne ((AffineMap.lineMap_injective ℝ hne) (by simpa only [AffineMap.lineMap_apply_one] using h : AffineMap.lineMap A B s=AffineMap.lineMap A B (1:ℝ)))

private theorem distinct_sides (K : Knots g β r n) (per : Function.Periodic g 1) (hn : 5 ≤ n)
    (sep : ∀ i j : ℕ, j < n → Nonadjacent n i j → r ≤ dist (g (K.t i)) (g (K.t j)))
    {i j : ℕ} (hi : i < j) (hj : j < n) {s t : ℝ} (hs : s∈Ico 0 1) (ht : t∈Ico 0 1) :
    edge (V K i) (V K (i+1)) s ≠ edge (V K j) (V K (j+1)) t := by
  intro eq
  have h₁ := edge_mem (A:=V K i) (B:=V K (i+1)) ⟨hs.1,hs.2.le⟩
  have h₂ := edge_mem (A:=V K j) (B:=V K (j+1)) ⟨ht.1,ht.2.le⟩
  by_cases h : i+1=j
  · subst j
    rw [← eq] at h₂
    have hh := adjacent_meet (short_side_all K per (by omega) i)
      (short_side_all K per (by omega) (i+1)) (next_two_long K hn sep (by omega : i < n)) h₁ h₂
    exact edge_ne_end (side_ne K per hn sep (by omega)) hs.2 hh
  · by_cases h' : j+1=i+n
    · have hi0 : i=0 := by omega
      subst i
      have he : j+1=n := by omega
      have h0 : V K (j+1)=V K 0 := by simp [V,he]
      have h1 : V K (j+2)=V K 1 := by
        rw [show j+2=n+1 by omega];simp [V]
      have hl := next_two_long K hn sep hj
      rw [h1] at hl
      rw [eq] at h₁
      have hA := short_side_all K per (by omega) j
      have hB := short_side_all K per (by omega) 0
      rw [h0] at hA h₂ h₁
      have H := adjacent_meet hA hB hl h₂ h₁
      apply edge_ne_end (side_ne K per hn sep hj) ht.2
      simpa only [h0] using H
    · apply Set.disjoint_left.mp (nonneighbor_edges K per sep hj ⟨by omega,by omega⟩) h₁
      rwa [eq]

theorem circleEquiv_apply (t : ℝ) :
    AddCircle.homeomorphCircle (T:=1) one_ne_zero (t : AddCircle (1:ℝ)) = Real.fourierChar t := by
  rw [AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,Real.fourierChar_apply',div_one]

def poly (K : Knots g β r n) : Circle → Plane :=
  circuit K ∘ (AddCircle.homeomorphCircle (T:=1) one_ne_zero).symm

theorem poly_phase (K : Knots g β r n) (t : ℝ) :
    poly K (Real.fourierChar t)=circuit K (t : AddCircle (1:ℝ)) := by
  simp [poly,← circleEquiv_apply]

theorem poly_on (K : Knots g β r n) (per : Function.Periodic g 1) {i : ℕ} (hi : i < n) {s : ℝ}
    (hs : s∈Ico (K.t i) (K.t (i+1))) :
    poly K (Real.fourierChar s)=edge (V K i) (V K (i+1)) (fraction K i s) := by
  rw [poly_phase,circuit_on K hi hs,V_eq K per (by omega) hi.le,V_eq K per (by omega) (by omega)]

theorem poly_continuous (K : Knots g β r n) (per : Function.Periodic g 1) (hn : 0 < n) :
    Continuous (poly K) :=
  (circuit_continuous K per hn).comp (AddCircle.homeomorphCircle (T:=1) one_ne_zero).symm.continuous

theorem representative (a : ℝ) (w : Circle) : ∃ s ∈ Ico a (a+1), Real.fourierChar s = w := by
  let h := AddCircle.homeomorphCircle (T:=1) one_ne_zero
  let z := AddCircle.equivIco 1 a (h.symm w)
  refine ⟨z.val,z.prop,?_⟩
  rw [← circleEquiv_apply]
  change h (z.val : AddCircle (1:ℝ))=w
  rw [show (z.val : AddCircle (1:ℝ)) = h.symm w from AddCircle.coe_equivIco,h.apply_symm_apply]

theorem poly_injective (K : Knots g β r n) (per : Function.Periodic g 1) (hn : 5 ≤ n)
    (sep : ∀ i j : ℕ, j < n → Nonadjacent n i j → r ≤ dist (g (K.t i)) (g (K.t j))) :
    Function.Injective (poly K) := by
  have strict {i : ℕ} (hi : i < n) {s : ℝ} (hs : s∈Ico (K.t i) (K.t (i+1))) :
      fraction K i s ∈ Ico 0 1 := by
    have hh := sub_pos.mpr (K.step_time _ hi)
    exact ⟨div_nonneg (sub_nonneg.mpr hs.1) hh.le,(div_lt_iff₀ hh).mpr (by linarith [hs.2])⟩
  intro v w h
  obtain ⟨a,ha,rfl⟩ := representative (K.t 0) v
  obtain ⟨b,hb,rfl⟩ := representative (K.t 0) w
  rw [← K.period] at ha hb
  obtain ⟨i,hi,hia⟩ := find_edge K ha
  obtain ⟨j,hj,hjb⟩ := find_edge K hb
  rw [poly_on K per hi hia,poly_on K per hj hjb] at h
  rcases lt_trichotomy i j with hij|rfl|hji
  · exact ((distinct_sides K per hn sep hij hj (strict hi hia) (strict hj hjb)) h).elim
  · rw [edge_line,edge_line] at h
    have he := AffineMap.lineMap_injective ℝ (side_ne K per hn sep hi) h
    unfold fraction at he
    exact congrArg Real.fourierChar (by linarith [(div_left_inj' (sub_pos.mpr (K.step_time _ hi)).ne').mp he])
  · exact ((distinct_sides K per hn sep hji hi (strict hj hjb) (strict hi hia)) h.symm).elim

theorem poly_close {γ : Circle→Plane} (K : Knots (loop γ) β r n) {ε : ℝ}
    (small : ∀ x y : ℝ, |x-y|<β → dist (loop γ x) (loop γ y) < ε) (w : Circle) :
    dist (poly K w) (γ w) < ε := by
  obtain ⟨u,hu,rfl⟩ := representative (K.t 0) w
  rw [← K.period] at hu
  obtain ⟨i,hi,hu'⟩ := find_edge K hu
  rw [poly_phase,circuit_on K hi hu']
  exact bridge_close K small hi ⟨hu'.1,hu'.2.le⟩ (fraction_mem K hi ⟨hu'.1,hu'.2.le⟩)

end ApproximationPolygon
end
end

section
noncomputable section
open Set Topology Function
open scoped ContDiff Manifold
namespace ApproximationPolygon

abbrev Line := EuclideanSpace ℝ (Fin 1)

def realCoord : ℝ ≃ₗᵢ[ℝ] Line := (OrthonormalBasis.singleton (Fin 1) ℝ).repr

def phaseAngle (a : ℝ) (w : Circle) : ℝ :=
  a + Complex.arg ((w / Real.fourierChar a : Circle) : ℂ) / (2*Real.pi)

private theorem phase_angle_eq {a s : ℝ} (hs : s ∈ Ioo (a-1/2) (a+1/2)) :
    Complex.arg ((Real.fourierChar s / Real.fourierChar a : Circle) : ℂ) = 2*Real.pi*(s-a) := by
  rw [← AddChar.map_sub_eq_div,Real.fourierChar_apply']
  apply Circle.arg_exp
  · nlinarith [Real.pi_pos,mul_pos Real.pi_pos (show 0<s-(a-1/2) by linarith [hs.1])]
  · nlinarith [Real.pi_pos,mul_pos Real.pi_pos (show 0<(a+1/2)-s by linarith [hs.2])]

private theorem phase_smooth {a : ℝ} {w : Circle}
    (hw : ((w/Real.fourierChar a : Circle) : ℂ) ∈ Complex.slitPlane) :
    ContMDiffAt (𝓡 1) 𝓘(ℝ,ℝ) ∞ (phaseAngle a) w := by
  let := finrank_real_complex_fact'
  have hc : ContMDiff (𝓡 1) 𝓘(ℝ,ℂ) ∞ (fun u : Circle ↦ ((u / Real.fourierChar a : Circle):ℂ)) :=
    (contMDiff_coe_sphere (n:=1) (E:=ℂ)).comp (contMDiff_id.div contMDiff_const)
  have hl : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ Complex.log ((w/Real.fourierChar a : Circle):ℂ) :=
    ((Complex.contDiffAt_log hw).restrict_scalars ℝ).contMDiffAt
  have ha := Complex.imCLM.contDiff.contMDiff.contMDiffAt.comp w (hl.comp w hc.contMDiffAt)
  unfold phaseAngle
  simpa only [Pi.add_def,Function.comp_apply,Complex.imCLM_apply,Complex.log_im] using
    (contMDiffAt_const (c:=a)).add (ha.div_const (2*Real.pi))

def anglePartial (a : ℝ) : OpenPartialHomeomorph Circle ℝ where
  toFun := phaseAngle a
  invFun := Real.fourierChar
  source := {w | ((w / Real.fourierChar a : Circle) : ℂ) ∈ Complex.slitPlane}
  target := Ioo (a-1/2) (a+1/2)
  map_source' w hw := by
    have h1 := Complex.neg_pi_lt_arg (((w / Real.fourierChar a : Circle) : ℂ))
    have h2 := (Complex.arg_le_pi (((w / Real.fourierChar a : Circle) : ℂ))).lt_of_ne (Complex.slitPlane_arg_ne_pi hw)
    change a-1/2 < phaseAngle a w ∧ phaseAngle a w < a+1/2
    unfold phaseAngle
    constructor
    · have he : -(1/2:ℝ) < Complex.arg ((w / Real.fourierChar a : Circle) : ℂ)/(2*Real.pi) :=
        (lt_div_iff₀ (by positivity)).mpr (by linarith)
      linarith
    · have he : Complex.arg ((w / Real.fourierChar a : Circle) : ℂ)/(2*Real.pi) < 1/2 :=
        (div_lt_iff₀ (by positivity)).mpr (by linarith)
      linarith
  map_target' s hs := by
    apply Complex.mem_slitPlane_iff_arg.mpr
    exact ⟨by rw [phase_angle_eq hs]; nlinarith [mul_pos Real.pi_pos (show 0<(a+1/2)-s by linarith [hs.2])],
      Circle.coe_ne_zero _⟩
  left_inv' w _ := by
    unfold phaseAngle
    rw [AddChar.map_add_eq_mul,Real.fourierChar_apply' (Complex.arg _ / _),
      show 2*Real.pi*(Complex.arg ((w/Real.fourierChar a : Circle):ℂ)/(2*Real.pi))=
        Complex.arg ((w/Real.fourierChar a : Circle):ℂ) by field_simp,Circle.exp_arg]
    simp
  right_inv' s hs := by
    unfold phaseAngle
    rw [phase_angle_eq hs]; field_simp; ring
  open_source := Complex.isOpen_slitPlane.preimage (continuous_subtype_val.comp ((continuous_id (X:=Circle)).div_const (Real.fourierChar a)))
  open_target := isOpen_Ioo
  continuousOn_toFun w hw := (phase_smooth hw).continuousAt.continuousWithinAt
  continuousOn_invFun := Real.continuous_fourierChar.continuousOn

def angularChart (a : ℝ) : OpenPartialHomeomorph Circle Line :=
  (anglePartial a).trans realCoord.toHomeomorph.toOpenPartialHomeomorph

theorem angular_symm (a : ℝ) (u : Line) :
    (angularChart a).symm u = Real.fourierChar (realCoord.symm u) := rfl

theorem angular_atlas (a : ℝ) :
    angularChart a ∈ IsManifold.maximalAtlas (𝓡 1) ∞ Circle := by
  apply (IsManifold.mem_maximalAtlas_iff_contMDiffOn _).mpr
  constructor
  · intro w hw
    have h : ((w / Real.fourierChar a : Circle):ℂ) ∈ Complex.slitPlane := hw.1
    exact (realCoord.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffAt.comp w (phase_smooth h)).contMDiffWithinAt
  · have h : ContMDiff 𝓘(ℝ,ℝ) (𝓡 1) ∞ Real.fourierChar :=
      contMDiff_circleExp.comp (contMDiff_const.mul contMDiff_id)
    exact (h.comp realCoord.symm.toContinuousLinearEquiv.contDiff.contMDiff).contMDiffOn

theorem angular_source (a : ℝ) : Real.fourierChar a ∈ (angularChart a).source := by
  change _ ∈ (anglePartial a).source ∩ _
  exact ⟨by change (((Real.fourierChar a / Real.fourierChar a : Circle):ℂ))∈Complex.slitPlane; simp, trivial⟩

theorem angular_target {a s : ℝ} (hs : s ∈ Ioo (a-1/2) (a+1/2)) :
    realCoord s ∈ (angularChart a).target := by
  exact ⟨trivial,by change realCoord.symm (realCoord s) ∈ Ioo _ _;simpa using hs⟩

theorem angular_phase {a s : ℝ} (hs : s ∈ Ioo (a-1/2) (a+1/2)) :
    angularChart a (Real.fourierChar s) = realCoord s := by
  apply congrArg realCoord
  exact (anglePartial a).right_inv hs

end ApproximationPolygon
end
end

section
noncomputable section
open Set Topology Filter Function
namespace ApproximationPolygon
variable {g : ℝ→Plane} {β r : ℝ} {n : ℕ}

def velocity (K : Knots g β r n) (i : ℕ) :=
    (K.t (i+1)-K.t i)⁻¹ • (V K (i+1)-V K i)

theorem poly_left (K : Knots g β r n) (per : Function.Periodic g 1) {i} (hi : i < n)
    {s} (hs : s∈Ico (K.t i) (K.t (i+1))) :
    poly K (Real.fourierChar s) = V K i + (s-K.t i) • velocity K i := by
  rw [poly_on K per hi hs,edge_line,AffineMap.lineMap_apply_module',velocity,smul_smul]
  simp [fraction,div_eq_mul_inv,add_comm]
theorem poly_right (K : Knots g β r n) (per : Function.Periodic g 1) {i} (hi : i < n)
    {s} (hs : s∈Ico (K.t i) (K.t (i+1))) :
    poly K (Real.fourierChar s) = V K (i+1) + (s-K.t (i+1)) • velocity K i := by
  rw [poly_left K per hi hs,velocity,smul_smul,smul_smul]
  have he : (s-K.t i)*(K.t (i+1)-K.t i)⁻¹=1+(s-K.t (i+1))*(K.t (i+1)-K.t i)⁻¹ := by
    field_simp [(sub_pos.mpr (K.step_time i hi)).ne'];ring
  rw [he,add_smul,one_smul]; abel

def coordTime (a : ℝ) (w : Circle) : ℝ := realCoord.symm (angularChart a w)

theorem coord_base (a : ℝ) : coordTime a (Real.fourierChar a)=a := by
  rw [coordTime,angular_phase (show a∈Ioo (a-1/2) (a+1/2) by constructor <;> linarith)]
  simp

private theorem lift_germ {a : ℝ} {f : ℝ→Plane} {Q : Circle→Plane}
    (h : ∀ᶠ s in 𝓝 a, Q (Real.fourierChar s) = f s) :
    ∀ᶠ w in 𝓝 (Real.fourierChar a), Q w=f (coordTime a w) := by
  have ht : ContinuousAt (coordTime a) (Real.fourierChar a) :=
    realCoord.symm.continuous.continuousAt.comp ((angularChart a).continuousAt (angular_source a))
  have hh : ∀ᶠ w in 𝓝 (Real.fourierChar a),
      Q (Real.fourierChar (coordTime a w)) = f (coordTime a w) :=
    ht.tendsto (coord_base a ▸ h)
  filter_upwards [hh,(angularChart a).open_source.mem_nhds (angular_source a)] with w h1 h2
  have : Real.fourierChar (coordTime a w) = w := (angularChart a).left_inv h2
  rwa [this] at h1

def mark (K : Knots g β r n) (j : Fin n) := Real.fourierChar (K.t (j.val+1))

theorem mark_distinct (K : Knots g β r n) (_per : Function.Periodic g 1) (hn : 5 ≤ n)
    (_sep : ∀ i j : ℕ, j < n → Nonadjacent n i j → r ≤ dist (g (K.t i)) (g (K.t j))) :
    Function.Injective (mark K) := by
  intro i j h
  have ordered (i j : Fin n) (hl : i.val < j.val) :
      mark K i ≠ mark K j := by
    intro eq
    obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp eq
    have h1 := (K.step_time (i.val+1) (by omega)).trans_le
      (monotone_knots K (show i.val+1+1 ≤ j.val+1 by omega) (by omega))
    have h2 := (K.step_time 0 (by omega)).trans_le
      (monotone_knots K (show 0+1 ≤ i.val+1 by omega) (by omega))
    have h3 := monotone_knots K (show j.val+1 ≤ n by omega) (le_refl n)
    rw [K.period] at h3
    have hd : K.t (i.val+1)-K.t (j.val+1)=(m:ℝ) := by
      apply (mul_right_inj' (by positivity : 2*Real.pi ≠ 0)).mp
      linarith [hm]
    have hm1 : (m:ℝ) < 0 := by linarith
    have hm2 : (-1:ℝ) < m := by linarith
    exact (show ¬((-1:ℤ) < m ∧ m < 0) by omega) ⟨by exact_mod_cast hm2,by exact_mod_cast hm1⟩
  rcases lt_trichotomy i.val j.val with H|H|H
  · exact (ordered i j H h).elim
  · exact Fin.ext H
  · exact (ordered j i H h.symm).elim

theorem vertex_germ (K : Knots g β r n) (per : Function.Periodic g 1) (hn : 0 < n)
    (i : Fin n) :
    let j := i.val
    let l := (j+1)%n
    let a := K.t (j+1)
    let p := V K (j+1)
    let u := velocity K j
    let v := velocity K l
    ∀ᶠ w in 𝓝 (mark K i), poly K w=p + (coordTime a w-a) • u + max (coordTime a w-a) 0 • (v-u) := by
  dsimp only
  apply lift_germ (a:=K.t (i.val+1)) (Q:=poly K)
    (f:=fun s ↦ V K (i.val+1)+(s-K.t (i.val+1)) • velocity K i.val+
      max (s-K.t (i.val+1)) 0 • (velocity K ((i.val+1)%n)-velocity K i.val))
  have hi := i.isLt
  let a := K.t (i.val+1)
  let j := (i.val+1)%n
  have hj : j < n := Nat.mod_lt _ hn
  have d1 : 0 < a-K.t i.val := sub_pos.mpr (K.step_time _ hi)
  have d2 : 0 < K.t (j+1)-K.t j := sub_pos.mpr (K.step_time _ hj)
  have ha : a ∈ Ioo (K.t i.val) (a + (K.t (j+1)-K.t j)) := ⟨by linarith,by linarith⟩
  filter_upwards [Ioo_mem_nhds ha.1 ha.2] with s hmem
  change poly K (Real.fourierChar s)=V K (i.val+1)+(s-a) • velocity K i.val +
    max (s-a) 0 • (velocity K j-velocity K i.val)
  by_cases hh : s < a
  · rw [max_eq_right (sub_nonpos.mpr hh.le),zero_smul,add_zero]
    exact poly_right K per hi ⟨hmem.1.le,hh⟩
  · have hs : a ≤ s := le_of_not_gt hh
    rw [max_eq_left (sub_nonneg.mpr hs),smul_sub]
    have hE : V K (i.val+1)+(s-a) • velocity K i.val+
        ((s-a) • velocity K j-(s-a) • velocity K i.val)=V K (i.val+1)+(s-a) • velocity K j := by abel
    rw [hE]
    by_cases he : i.val+1 < n
    · have hj' : j=i.val+1 := Nat.mod_eq_of_lt he
      rw [hj'] at hmem ⊢
      exact poly_left K per he ⟨hs,by linarith [hmem.2,show a=K.t (i.val+1) from rfl]⟩
    · have he' : i.val+1=n := by omega
      have hj' : j=0 := by simp [j,he']
      have ha' : a=K.t 0+1 := by dsimp [a];rw [show K.t (i.val+1)=K.t n from congrArg K.t he',K.period]
      have hv' : V K (i.val+1)=V K 0 := by simp [V,he']
      rw [hj'] at hmem ⊢
      rw [hv',ha']
      have hshift : Real.fourierChar s=Real.fourierChar (s-1) := by
        rw [AddChar.map_sub_eq_div,Real.fourierChar_apply' 1];simp
      rw [hshift,poly_left K per hn (s:=s-1) ⟨by linarith,by linarith [hmem.2]⟩]
      congr 2; ring

theorem straight_germ (K : Knots g β r n) (per : Function.Periodic g 1) (hn : 0 < n)
    (w : Circle) (hnv : w∉Set.range (mark K)) :
    ∃ (a : ℝ) (i : Fin n), Real.fourierChar a=w ∧
      ∀ᶠ y in 𝓝 w, poly K y=poly K w+(coordTime a y-a) • velocity K i.val := by
  obtain ⟨a,ha,rfl⟩ := representative (K.t 0) w
  rw [← K.period] at ha
  obtain ⟨i,hi,hx⟩ := find_edge K ha
  have hneq : K.t i ≠ a := by
    intro H
    apply hnv
    by_cases h : i=0
    · subst i
      refine ⟨⟨n-1,by omega⟩,?_⟩
      have hn' : n-1+1=n := by omega
      simp only [mark,hn',K.period,AddChar.map_add_eq_mul,Real.fourierChar_apply' 1,mul_one,Circle.exp_two_pi,H]
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
      exact ⟨⟨j,by omega⟩,by simp [mark,H]⟩
  refine ⟨a,⟨i,hi⟩,rfl,lift_germ (a:=a) (Q:=poly K) (f:=fun s ↦ poly K (Real.fourierChar a)+(s-a) • velocity K i) ?_⟩
  filter_upwards [Ioo_mem_nhds (hx.1.lt_of_ne hneq) hx.2] with s hs
  rw [poly_left K per hi ⟨hs.1.le,hs.2⟩,poly_left K per hi hx]
  rw [add_assoc,← add_smul]
  congr 2; ring

end ApproximationPolygon
end
end

section
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
namespace PolygonRound

private def prim (x : ℝ) := ∫ s in (0:ℝ)..x, Real.smoothTransition s

private theorem prim_deriv (x : ℝ) : HasDerivAt prim (Real.smoothTransition x) x := by
  apply intervalIntegral.integral_hasDerivAt_right
  · exact Real.smoothTransition.continuous.intervalIntegrable _ _
  · exact Real.smoothTransition.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
  · exact Real.smoothTransition.continuous.continuousAt

private theorem prim_smooth : ContDiff ℝ ∞ prim := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (prim_deriv x).differentiableAt,?_⟩
  have h : deriv prim = Real.smoothTransition := funext fun x => (prim_deriv x).deriv
  rw [h]; exact Real.smoothTransition.contDiff

private theorem prim_nonpos {x : ℝ} (hx : x ≤ 0) : prim x = 0 := by
  unfold prim
  rw [intervalIntegral.integral_congr (g := fun _ => 0)]
  · simp
  · intro s hs
    exact Real.smoothTransition.zero_of_nonpos ((uIcc_of_ge hx ▸ hs).2)

private theorem prim_one_le {x : ℝ} (hx : 1 ≤ x) : prim x = prim 1 + (x-1) := by
  unfold prim
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (Real.smoothTransition.continuous.intervalIntegrable (0:ℝ) 1)
    (Real.smoothTransition.continuous.intervalIntegrable 1 x)]
  congr 1
  rw [intervalIntegral.integral_congr (g := fun _ => (1:ℝ))]
  · simp
  · intro s hs
    exact Real.smoothTransition.one_of_one_le ((uIcc_of_le hx ▸ hs).1)

private theorem prim_one_bounds : 0 ≤ prim 1 ∧ prim 1 ≤ 1 := by
  constructor
  · exact intervalIntegral.integral_nonneg_of_forall zero_le_one Real.smoothTransition.nonneg
  · have h := intervalIntegral.integral_mono_on (μ := volume) (a := (0:ℝ)) (b := 1) zero_le_one
        (Real.smoothTransition.continuous.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _ : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume 0 1)
        (fun x _ => Real.smoothTransition.le_one x)
    simpa [prim] using h

/-- A smooth replacement for the positive part that agrees off the interval of radius δ. -/
def hinge (δ t : ℝ) : ℝ := δ * prim (t/δ + (1-prim 1))

def weight (δ t : ℝ) : ℝ := Real.smoothTransition (t/δ + (1-prim 1))

theorem hinge_deriv {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (hinge δ) (weight δ t) t := by
  have hd := ((prim_deriv (t/δ+(1-prim 1))).comp t (((hasDerivAt_id t).div_const δ).add_const (1-prim 1))).const_mul δ
  have he : weight δ t = δ * (Real.smoothTransition (t/δ+(1-prim 1)) * (1/δ)) := by
    unfold weight
    field_simp
  rw [he]
  exact hd

theorem hinge_smooth (δ : ℝ) : ContDiff ℝ ∞ (hinge δ) := by
  unfold hinge
  exact contDiff_const.mul (prim_smooth.comp ((contDiff_id.div_const δ).add contDiff_const))

theorem weight_bounds (δ t : ℝ) : 0 ≤ weight δ t ∧ weight δ t ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem hinge_left {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ -δ) : hinge δ t = 0 := by
  have h : t/δ ≤ -1 := (div_le_iff₀ hδ).mpr (by linarith)
  rw [hinge, prim_nonpos (by linarith [prim_one_bounds.1]),mul_zero]

theorem hinge_right {δ t : ℝ} (hδ : 0 < δ) (ht : δ ≤ t) : hinge δ t = t := by
  have h : 1 ≤ t/δ := (one_le_div hδ).mpr ht
  rw [hinge, prim_one_le (by linarith [prim_one_bounds.2])]
  field_simp
  ring

theorem hinge_monotone {δ : ℝ} (hδ : 0 < δ) : Monotone (hinge δ) :=
  monotone_of_deriv_nonneg (fun t => (hinge_deriv hδ t).differentiableAt)
    (fun t => (hinge_deriv hδ t).deriv ▸ (weight_bounds δ t).1)

theorem hinge_close {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : |hinge δ t - max t 0| ≤ δ := by
  rcases le_or_gt t (-δ) with hl|hl
  · rw [hinge_left hδ hl,max_eq_right (by linarith)]
    simpa using hδ.le
  rcases le_or_gt δ t with hr|hr
  · rw [hinge_right hδ hr,max_eq_left (by linarith)]
    simpa using hδ.le
  have hm := hinge_monotone hδ
  have h1 := hm hl.le
  have h2 := hm hr.le
  rw [hinge_left hδ le_rfl] at h1
  rw [hinge_right hδ le_rfl] at h2
  rw [abs_le]
  constructor
  · have : max t 0 ≤ δ := max_le hr.le hδ.le
    linarith
  · linarith [le_max_right t 0]

end PolygonRound
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace PolygonRound
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The incoming and outgoing velocities are written with their own time parametrizations. -/
def rounded (p u v : E) (δ t : ℝ) : E := p + t • u + hinge δ t • (v-u)

theorem rounded_smooth (p u v : E) (δ : ℝ) : ContDiff ℝ ∞ (rounded p u v δ) := by
  unfold rounded
  exact (contDiff_const.add (contDiff_id.smul contDiff_const)).add ((hinge_smooth δ).smul contDiff_const)

theorem rounded_left (p u v : E) {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ -δ) :
    rounded p u v δ t = p + t • u := by simp [rounded,hinge_left hδ ht]

theorem rounded_right (p u v : E) {δ t : ℝ} (hδ : 0 < δ) (ht : δ ≤ t) :
    rounded p u v δ t = p + t • v := by
  rw [rounded, hinge_right hδ ht, smul_sub]; abel

theorem rounded_deriv (p u v : E) {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (rounded p u v δ) ((1-weight δ t) • u + weight δ t • v) t := by
  have h := (((hasDerivAt_id t).smul_const u).const_add p).add ((hinge_deriv hδ t).smul_const (v-u))
  convert h using 1
  · rfl
  change (1-weight δ t) • u + weight δ t • v = (1:ℝ) • u + weight δ t • (v-u)
  rw [sub_smul,smul_sub]; abel

theorem rounded_direction {L : E →L[ℝ] ℝ} {p u v : E} {δ : ℝ}
    (hδ : 0 < δ) (hu : 0 < L u) (hv : 0 < L v) (t : ℝ) :
    0 < L (deriv (rounded p u v δ) t) := by
  rw [(rounded_deriv p u v hδ t).deriv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  obtain ⟨h₀,h₁⟩ := weight_bounds δ t
  rcases eq_or_lt_of_le h₀ with h|h
  · rw [←h];simpa
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h₁) hu.le) (mul_pos h hv)

theorem rounded_strictMono {L : E →L[ℝ] ℝ} {p u v : E} {δ : ℝ}
    (hδ : 0 < δ) (hu : 0 < L u) (hv : 0 < L v) : StrictMono (L ∘ rounded p u v δ) := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(L.hasFDerivAt.comp_hasDerivAt t (rounded_deriv p u v hδ t)).deriv]
  simpa only [← (rounded_deriv p u v hδ t).deriv] using
    (rounded_direction (p:=p) hδ hu hv t)

theorem rounded_close (p u v : E) {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    ‖rounded p u v δ t - (p + t • u + max t 0 • (v-u))‖ ≤ δ * ‖v-u‖ := by
  rw [rounded, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hinge_close hδ t) (norm_nonneg _)

/-- The line from the previous vertex to the next separates both directions from reversal
when it is longer than either incident edge. -/
theorem edge_direction {u v : E} (hu : ‖u‖ < ‖u+v‖) (hv : ‖v‖ < ‖u+v‖) :
    ∃ L : E →L[ℝ] ℝ, 0 < L u ∧ 0 < L v := by
  refine ⟨innerSL ℝ (u+v),?_,?_⟩
  change 0 < inner ℝ (u+v) u
  all_goals try change 0 < inner ℝ (u+v) v
  all_goals rw [inner_add_left,real_inner_self_eq_norm_sq]
  · have h := sq_lt_sq' (by linarith [norm_nonneg v,norm_nonneg (u+v)] : -‖u+v‖ < ‖v‖) hv
    rw [norm_add_sq_real] at h
    rw [real_inner_comm u v]
    nlinarith [sq_nonneg ‖u‖]
  · have h := sq_lt_sq' (by linarith [norm_nonneg u,norm_nonneg (u+v)] : -‖u+v‖ < ‖u‖) hu
    rw [norm_add_sq_real] at h
    nlinarith [sq_nonneg ‖v‖]

end PolygonRound
end
end

section
noncomputable section
open Set Filter Function
open scoped ContDiff Topology
namespace PolygonRound
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem projected_surjective {L : E →L[ℝ] ℝ} {p u v : E} {δ : ℝ}
    (hδ : 0 < δ) (hu : 0 < L u) (hv : 0 < L v) : Surjective (L ∘ rounded p u v δ) := by
  apply (L.continuous.comp (rounded_smooth p u v δ).continuous).surjective
  · apply tendsto_atTop.2
    intro y
    filter_upwards [eventually_ge_atTop δ, eventually_ge_atTop ((y-L p) / L v)] with x hx hx'
    have h := (div_le_iff₀ hv).mp hx'
    simp only [Function.comp_apply, rounded_right _ _ _ hδ hx, map_add, map_smul, smul_eq_mul]
    linarith
  · apply tendsto_atBot.2
    intro y
    filter_upwards [eventually_le_atBot (-δ), eventually_le_atBot ((y-L p) / L u)] with x hx hx'
    have h := (le_div_iff₀ hu).mp hx'
    simp only [Function.comp_apply, rounded_left _ _ _ hδ hx, map_add, map_smul, smul_eq_mul]
    linarith

/-- A positively projected rounded corner is globally smoothly equivalent to a straight line.
The inverse smooth chart constructed here is valid over the complete corner patch. -/
theorem straighten {L : E →L[ℝ] ℝ} {p u v : E} {δ : ℝ}
    (hδ : 0 < δ) (hu : 0 < L u) (hv : 0 < L v) :
    ∃ (e : E) (F : E ≃ₜ E), L e = 1 ∧ ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ F.symm ∧
      ∀ t : ℝ, F (t • e) = rounded p u v δ t := by
  let e := (L u)⁻¹ • u
  have he : L e = 1 := by simp [e,hu.ne']
  let f := rounded p u v δ
  have hf : ContDiff ℝ ∞ f := rounded_smooth p u v δ
  let b := L ∘ f
  have hb : ContDiff ℝ ∞ b := L.contDiff.comp hf
  let bH := (StrictMono.orderIsoOfSurjective b (rounded_strictMono hδ hu hv)
    (projected_surjective hδ hu hv)).toHomeomorph
  have eqb (x : ℝ) : bH x = L (f x) := rfl
  have hbI : ContDiff ℝ ∞ bH.symm := by
    apply bH.contDiff_symm_deriv (f' := fun t => L (deriv f t))
    · exact fun x => (rounded_direction hδ hu hv x).ne'
    · intro t
      have ht := rounded_deriv p u v hδ t
      rw [show deriv f t = _ from ht.deriv]
      exact L.hasFDerivAt.comp_hasDerivAt t ht
    · exact hb
  let A : E → E := fun y => y - L y • e + f (L y)
  let B : E → E := fun z => z - f (bH.symm (L z)) + bH.symm (L z) • e
  have hA : ContDiff ℝ ∞ A :=
    (contDiff_id.sub (L.contDiff.smul contDiff_const)).add (hf.comp L.contDiff)
  have hB : ContDiff ℝ ∞ B :=
    (contDiff_id.sub (hf.comp (hbI.comp L.contDiff))).add ((hbI.comp L.contDiff).smul contDiff_const)
  have la (y : E) : L (A y) = bH (L y) := by simp [A,eqb,map_sub,map_add,he]
  have lb (z : E) : L (B z) = bH.symm (L z) := by
    have hh := bH.apply_symm_apply (L z)
    rw [eqb] at hh
    simp [B,he,hh]
  let F : E ≃ₜ E := {
    toFun := A
    invFun := B
    left_inv := fun y => by dsimp only [B]; rw [la,bH.symm_apply_apply]; dsimp only [A]; abel
    right_inv := fun z => by dsimp only [A]; rw [lb]; dsimp only [B]; abel
    continuous_toFun := hA.continuous
    continuous_invFun := hB.continuous }
  refine ⟨e,F,he,hA,hB,?_⟩
  intro t
  change t • e - L (t • e) • e + f (L (t • e)) = _
  simp only [map_smul,smul_eq_mul,he,mul_one,sub_self,zero_add]
  rfl

end PolygonRound
end
end

section
noncomputable section
open Set Filter Function
open scoped ContDiff Topology Manifold
namespace PolygonRound
abbrev P := EuclideanSpace ℝ (Fin 2)
abbrev R1 := EuclideanSpace ℝ (Fin 1)

private theorem lineCoordinates (coord : ℝ ≃L[ℝ] R1) (e : P) (he : e ≠ 0) :
    ∃ T : (R1 × ℝ) ≃L[ℝ] P, ∀ t, T (t,0) = coord.symm t • e := by
  let B := Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let z := B.symm e
  have hz : z ≠ 0 := by simpa [z] using he
  let M : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ z
  have hm (x : ℂ) : M x = z*x := rfl
  have hbij : Bijective M := by
    constructor
    · intro x y h; exact mul_left_cancel₀ hz h
    · intro y; refine ⟨z⁻¹*y,?_⟩; rw [hm,←mul_assoc,mul_inv_cancel₀ hz,one_mul]
  let U := ContinuousLinearEquiv.ofBijective M (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  let T := (coord.symm.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)).trans
    (Complex.equivRealProdCLM.symm.trans (U.trans B))
  refine ⟨T,fun t => ?_⟩
  change B (M (Complex.equivRealProdCLM.symm (coord.symm t,(0:ℝ)))) = _
  rw [Complex.equivRealProdCLM_symm_apply,hm]
  simp only [Complex.ofReal_zero, zero_mul, add_zero]
  rw [mul_comm, ←Complex.real_smul, map_smul]
  simp [z]

/-- A circle map locally described in a smooth angular chart by a rounded (or straight)
arc is an immersion there, in the project's chart definition. -/
theorem immersion_of_corner {η : Circle → P} {x : Circle}
    (coord : ℝ ≃L[ℝ] R1) (D : OpenPartialHomeomorph Circle R1)
    (hx : x ∈ D.source) (hd : D ∈ IsManifold.maximalAtlas (𝓡 1) ∞ Circle)
    {L : P →L[ℝ] ℝ} {p u v : P} {c δ : ℝ} (hδ : 0 < δ) (hu : 0 < L u) (hv : 0 < L v)
    (hloc : η =ᶠ[𝓝 x] fun y => rounded p u v δ (coord.symm (D y) - c)) :
    Manifold.IsImmersionAtOfComplement ℝ (𝓡 1) (𝓡 2) ∞ η x := by
  obtain ⟨e,F,he,hF,hI,hf⟩ := straighten (p:=p) hδ hu hv
  have hne : e ≠ 0 := by intro h; simp [h] at he
  obtain ⟨T,hT⟩ := lineCoordinates coord e hne
  let C := (F.symm.trans (Homeomorph.addRight (c • e))).toOpenPartialHomeomorph
  have hC : C ∈ IsManifold.maximalAtlas (𝓡 2) ∞ P := by
    apply (IsManifold.mem_maximalAtlas_iff_contMDiffOn C).mpr
    constructor
    · exact (hI.add contDiff_const).contMDiff.contMDiffOn
    · exact (hF.comp (contDiff_id.sub contDiff_const)).contMDiff.contMDiffOn
  apply Manifold.IsImmersionAtOfComplement.congr_of_eventuallyEq _ hloc.symm
  apply Manifold.IsImmersionAtOfComplement.mk_of_charts T D C hx (Set.mem_univ _) hd hC
    (fun _ _ => Set.mem_univ _)
  intro s hs
  change F.symm (rounded p u v δ (coord.symm (D ((D.extend (𝓡 1)).symm s)) - c)) + c • e = T (s,0)
  have hD : D ((D.extend (𝓡 1)).symm s) = s := by
    exact (D.extend (𝓡 1)).right_inv hs
  rw [hD,←hf,F.symm_apply_apply,hT,sub_smul]
  abel

end PolygonRound
end
end

section
noncomputable section
open Set Filter Function Metric
open scoped Topology
namespace PolygonRound

/-- Uniformly small, uniformly locally injective perturbations of an embedding of a compact
space into a metric space are globally injective. -/
theorem eventually_injective {X E A : Type*} [TopologicalSpace X] [CompactSpace X] [MetricSpace E]
    {f : X → E} (hc : Continuous f) (hi : Injective f) {g : A → X → E} {l : Filter A}
    (hconv : TendstoUniformly g f l)
    (hloc : ∀ x, ∃ U ∈ 𝓝 x, ∀ᶠ a in l, InjOn (g a) U) :
    ∀ᶠ a in l, Injective (g a) := by
  classical
  have step (z : X × X) : ∃ V ∈ 𝓝 z, ∀ᶠ a in l, ∀ q ∈ V, g a q.1 = g a q.2 → q.1 = q.2 := by
    obtain ⟨x,y⟩ := z
    by_cases h : x=y
    · subst y
      obtain ⟨U,hU,h⟩ := hloc x
      refine ⟨U ×ˢ U, prod_mem_nhds hU hU,?_⟩
      filter_upwards [h] with a ha
      exact fun q hq hxy => ha hq.1 hq.2 hxy
    · let d := dist (f x) (f y)
      have hd : 0 < d := dist_pos.mpr (fun he => h (hi he))
      let U := f ⁻¹' ball (f x) (d/5)
      let V := f ⁻¹' ball (f y) (d/5)
      have hU : U ∈ 𝓝 x := hc.continuousAt.preimage_mem_nhds (ball_mem_nhds _ (by positivity))
      have hV : V ∈ 𝓝 y := hc.continuousAt.preimage_mem_nhds (ball_mem_nhds _ (by positivity))
      refine ⟨U ×ˢ V,prod_mem_nhds hU hV,?_⟩
      filter_upwards [Metric.tendstoUniformly_iff.mp hconv (d/5) (by positivity)] with a ha
      intro q hq he
      exfalso
      have h₁ : dist (f q.1) (f x) < d/5 := hq.1
      have h₂ : dist (f q.2) (f y) < d/5 := hq.2
      have h₃ := ha q.1
      have h₄ := ha q.2
      rw [he] at h₃
      have h₅ := dist_triangle (f x) (f q.1) (f y)
      have h₆ := dist_triangle (f q.1) (g a q.2) (f y)
      have h₇ := dist_triangle (g a q.2) (f q.2) (f y)
      rw [dist_comm (f x) (f q.1)] at h₅
      rw [dist_comm (g a q.2) (f q.2)] at h₇
      change d ≤ _ at h₅
      linarith
  choose V hv hstep using step
  obtain ⟨t, _, cover⟩ := isCompact_univ.elim_nhds_subcover V (fun z _ => hv z)
  filter_upwards [(eventually_all_finset t).mpr (fun z _ => hstep z)] with a ha
  intro x y he
  obtain ⟨z,hz,zxy⟩ := mem_iUnion₂.mp (cover (mem_univ (x,y)))
  exact ha z hz (x,y) zxy he

end PolygonRound
end
end

section
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold BigOperators
namespace PolygonRound

structure Patch where
  D : OpenPartialHomeomorph Circle R1
  atlas : D ∈ IsManifold.maximalAtlas (𝓡 1) ∞ Circle
  c : ℝ
  p : P
  u : P
  v : P
  L : P →L[ℝ] ℝ
  hu : 0 < L u
  hv : 0 < L v

namespace Patch
variable (M : Patch) (coord : ℝ ≃L[ℝ] R1)

def arg (x : Circle) : ℝ := coord.symm (M.D x) - M.c

def sharp (x : Circle) : P :=
  M.p + M.arg coord x • M.u + max (M.arg coord x) 0 • (M.v-M.u)

def soft (δ : ℝ) (x : Circle) : P := rounded M.p M.u M.v δ (M.arg coord x)

def corr (δ : ℝ) (x : Circle) : P :=
  open Classical in if x ∈ M.D.source then M.soft coord δ x - M.sharp coord x else 0

theorem corr_bound {δ : ℝ} (hδ : 0 < δ) (x : Circle) :
    ‖M.corr coord δ x‖ ≤ δ * ‖M.v-M.u‖ := by
  unfold corr; split
  · exact rounded_close M.p M.u M.v hδ (M.arg coord x)
  · simp [mul_nonneg hδ.le (norm_nonneg _)]

theorem corr_zero {δ : ℝ} (hδ : 0 < δ) (x : Circle) (ht : δ ≤ |M.arg coord x|) :
    M.corr coord δ x = 0 := by
  unfold corr; split
  · apply sub_eq_zero.mpr
    rcases le_abs.mp ht with h|h
    · simp only [sharp,soft,rounded_right M.p M.u M.v hδ h,max_eq_left (hδ.le.trans h)]
      rw [smul_sub]; abel
    · have hh : M.arg coord x ≤ -δ := by linarith
      simp [sharp,soft,rounded_left M.p M.u M.v hδ hh,max_eq_right (by linarith : M.arg coord x ≤ 0)]
  · rfl

/-- Supports collapse to the marked vertex as the rounding width tends to zero. -/
theorem corr_shrinks {x : Circle} (hx : x ∈ M.D.source) (harg : M.arg coord x = 0)
    {U : Set Circle} (hU : U ∈ 𝓝 x) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ y ∉ U, M.corr coord δ y = 0 := by
  have hxc : coord.symm (M.D x) = M.c := sub_eq_zero.mp harg
  have hD : M.D x = coord M.c := by rw [←hxc]; simp
  have hsource : coord M.c ∈ M.D.target := hD ▸ M.D.map_source hx
  have hc : ContinuousAt (fun t : ℝ => M.D.symm (coord (M.c+t))) 0 := by
    have h0 : coord (M.c+(0:ℝ)) ∈ M.D.target := by simpa using hsource
    let ψ : ℝ → R1 := fun t => coord (M.c+t)
    change ContinuousAt (M.D.symm ∘ ψ) 0
    have hψ : ContinuousAt ψ 0 := by dsimp [ψ]; fun_prop
    exact (M.D.continuousAt_symm (show ψ 0 ∈ M.D.target from h0)).comp hψ
  have hinv : M.D.symm (coord (M.c+0)) = x := by simp [←hD,M.D.left_inv hx]
  have hpre := hc.preimage_mem_nhds (hinv.symm ▸ hU)
  obtain ⟨b,hb,hinc⟩ := Metric.mem_nhds_iff.mp hpre
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hb).filter_mono nhdsWithin_le_nhds] with δ hδ hb'
  change 0 < δ at hδ
  intro y hy
  by_cases hys : y ∈ M.D.source
  · apply M.corr_zero coord hδ
    by_contra! hs
    apply hy
    have ha : M.arg coord y ∈ ball (0:ℝ) b := by simpa [Real.dist_eq] using hs.trans hb'
    have hmem := hinc ha
    change M.D.symm (coord (M.c+M.arg coord y)) ∈ U at hmem
    have hsum : M.c + M.arg coord y = coord.symm (M.D y) := by unfold arg; ring
    simpa [hsum,M.D.left_inv hys] using hmem
  · simp [corr,hys]

theorem soft_inj {δ : ℝ} (hδ : 0 < δ) : InjOn (M.soft coord δ) M.D.source := by
  intro x hx y hy he
  apply M.D.injOn hx hy
  apply coord.symm.injective
  have h := (rounded_strictMono (p:=M.p) hδ M.hu M.hv).injective (congrArg M.L he)
  exact sub_left_inj.mp h

theorem soft_immersion {f : Circle → P} {x : Circle} (hx : x ∈ M.D.source)
    {δ : ℝ} (hδ : 0 < δ) (eq : f =ᶠ[𝓝 x] M.soft coord δ) :
    Manifold.IsImmersionAtOfComplement ℝ (𝓡 1) (𝓡 2) ∞ f x :=
  immersion_of_corner coord M.D hx M.atlas hδ M.hu M.hv eq

theorem soft_eq_sharp (huv : M.u = M.v) (δ : ℝ) : M.soft coord δ = M.sharp coord := by
  funext y; simp [soft,rounded,sharp,huv]
end Patch
end PolygonRound
end
end

section
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold BigOperators
namespace PolygonRound

variable {ι : Type*} [Fintype ι]
abbrev widths := 𝓝[>] (0:ℝ)

structure PolygonModel (f : Circle → P) (coord : ℝ ≃L[ℝ] R1) (ι : Type*) where
  vertex : ι → Circle
  distinct : Injective vertex
  model : ι → Patch
  source : ∀ i, vertex i ∈ (model i).D.source
  center : ∀ i, (model i).arg coord (vertex i) = 0
  corner : ∀ i, f =ᶠ[𝓝 (vertex i)] (model i).sharp coord
  edge : ∀ x, x ∉ range vertex → ∃ M : Patch, x ∈ M.D.source ∧ M.u = M.v ∧ f =ᶠ[𝓝 x] M.sharp coord

namespace PolygonModel
variable {f : Circle → P} {coord : ℝ ≃L[ℝ] R1} (B : PolygonModel f coord ι)

def smooth (δ : ℝ) (x : Circle) : P := f x + ∑ i, (B.model i).corr coord δ x

theorem converges : TendstoUniformly B.smooth f widths := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  let C := ∑ i, ‖(B.model i).v - (B.model i).u‖
  have hC : 0 ≤ C := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hε' : 0 < ε/(C+1) := by positivity
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hε').filter_mono nhdsWithin_le_nhds]
    with δ hδ hsmall
  change 0 < δ at hδ
  intro x
  have hs : ‖∑ i, (B.model i).corr coord δ x‖ ≤ δ*C := by
    calc
      _ ≤ ∑ i, ‖(B.model i).corr coord δ x‖ := norm_sum_le _ _
      _ ≤ ∑ i, δ*‖(B.model i).v-(B.model i).u‖ :=
        Finset.sum_le_sum fun i _ => (B.model i).corr_bound coord hδ x
      _ = δ*C := (Finset.mul_sum ..).symm
  rw [dist_eq_norm,smooth]
  have heq : f x - (f x + ∑ i, (B.model i).corr coord δ x) = -(∑ i, (B.model i).corr coord δ x) := by abel
  rw [heq,norm_neg]
  have := (lt_div_iff₀ (show 0<C+1 by linarith)).mp hsmall
  nlinarith

private theorem vanishes (i : ι) {x : Circle} (hne : x ≠ B.vertex i) :
    ∀ᶠ z in 𝓝 x ×ˢ widths, (B.model i).corr coord z.2 z.1 = 0 := by
  obtain ⟨U,V,ho,hp,hx,hi,hd⟩ := t2_separation hne
  have hz := (B.model i).corr_shrinks coord (B.source i) (B.center i) (hp.mem_nhds hi)
  filter_upwards [Filter.Eventually.prod_mk (ho.mem_nhds hx) hz] with z h
  exact h.2 z.1 (fun hV => Set.disjoint_left.mp hd h.1 hV)

theorem locally_soft (x : Circle) : ∃ M : Patch, x ∈ M.D.source ∧
    ∀ᶠ z in 𝓝 x ×ˢ widths, B.smooth z.2 z.1 = M.soft coord z.2 z.1 := by
  classical
  by_cases hx : x ∈ range B.vertex
  · obtain ⟨i,rfl⟩ := hx
    refine ⟨B.model i,B.source i,?_⟩
    have he (j : ι) : ∀ᶠ z in 𝓝 (B.vertex i) ×ˢ widths,
        j ≠ i → (B.model j).corr coord z.2 z.1 = 0 := by
      by_cases hij : j=i
      · exact Eventually.of_forall (fun _ h => (h hij).elim)
      · exact (B.vanishes j (fun h => hij (B.distinct h).symm)).mono fun _ h _ => h
    have hbase : ∀ᶠ y in 𝓝 (B.vertex i),
        y ∈ (B.model i).D.source ∧ f y = (B.model i).sharp coord y :=
      by filter_upwards [(B.model i).D.open_source.mem_nhds (B.source i), B.corner i] with y hy h; exact ⟨hy,h⟩
    filter_upwards [Filter.Eventually.prod_mk hbase (Eventually.of_forall (fun _ : ℝ => True.intro) : ∀ᶠ _ in widths, True),
       (eventually_all.mpr he)] with z h0 hz
    rw [smooth,Finset.sum_eq_single i (fun j _ hji => hz j hji) (by simp),
      Patch.corr, if_pos h0.1.1,h0.1.2]
    abel
  · obtain ⟨M,hsrc,huv,he⟩ := B.edge x hx
    refine ⟨M,hsrc,?_⟩
    have hz (i : ι) := B.vanishes i (fun h => hx ⟨i,h.symm⟩)
    filter_upwards [(eventually_all.mpr hz),
      Filter.Eventually.prod_mk he (Eventually.of_forall (fun _ : ℝ => True.intro) : ∀ᶠ _ in widths, True)] with z hz' he'
    rw [smooth,Finset.sum_eq_zero (fun i _ => hz' i),add_zero,M.soft_eq_sharp coord huv]
    exact he'.1

end PolygonModel
end PolygonRound
end
end

section
noncomputable section
open Set Topology Filter Function
namespace ApproximationPolygon
variable {g : ℝ→Plane} {β r : ℝ} {n : ℕ}

private theorem directions (K : Knots g β r n) (per : Function.Periodic g 1) (hn : 5 ≤ n)
    (sep : ∀ i j : ℕ, j < n → Nonadjacent n i j → r ≤ dist (g (K.t i)) (g (K.t j)))
    (i : Fin n) :
    ∃ L : Plane →L[ℝ] ℝ, 0 < L (velocity K i.val) ∧ 0 < L (velocity K ((i.val+1)%n)) := by
  let j := i.val
  let l := (j+1)%n
  have hj : j < n := i.isLt
  have hl : l < n := Nat.mod_lt _ (by omega)
  let A := V K j
  let B := V K (j+1)
  let C := V K (j+2)
  have hAB : ‖B-A‖<r := by simpa [dist_eq_norm',A,B] using short_side_all K per (by omega) j
  have hBC : ‖C-B‖<r := by simpa [dist_eq_norm',B,C] using short_side_all K per (by omega) (j+1)
  have hAC : r≤‖C-A‖ := by simpa [dist_eq_norm',A,C] using next_two_long K hn sep hj
  have he : B-A+(C-B)=C-A := by abel
  obtain ⟨L,hL,hL'⟩ := PolygonRound.edge_direction (u:=B-A) (v:=C-B)
    (by rw [he];linarith) (by rw [he];linarith)
  have hb : V K l = B := by simp [l,B,V]
  have hc : V K (l+1)=C := by simp only [l,C,V,Nat.mod_add_mod]
  refine ⟨L,?_,?_⟩
  · change 0 < L ((K.t (j+1)-K.t j)⁻¹ • (B-A))
    rw [map_smul,smul_eq_mul]
    exact mul_pos (inv_pos.mpr (sub_pos.mpr (K.step_time _ hj))) hL
  · change 0 < L ((K.t (l+1)-K.t l)⁻¹ • (V K (l+1)-V K l))
    rw [hb,hc,map_smul,smul_eq_mul]
    exact mul_pos (inv_pos.mpr (sub_pos.mpr (K.step_time _ hl))) hL'

def polygonModel (K : Knots g β r n) (per : Function.Periodic g 1) (hn : 5 ≤ n)
    (sep : ∀ i j : ℕ, j < n → Nonadjacent n i j → r ≤ dist (g (K.t i)) (g (K.t j))) :
    PolygonRound.PolygonModel (poly K) realCoord.toContinuousLinearEquiv (Fin n) := by
  classical
  choose S hS hS' using directions K per hn sep
  let M (i : Fin n) : PolygonRound.Patch :=
    { D := angularChart (K.t (i.val+1)), atlas := angular_atlas _
      c := K.t (i.val+1), p := V K (i.val+1), u := velocity K i.val, v := velocity K ((i.val+1)%n)
      L := S i, hu := hS i, hv := hS' i }
  refine { vertex := mark K, distinct := mark_distinct K per hn sep, model := M
           source := fun i ↦ angular_source _, center := ?_, corner := ?_, edge := ?_}
  · intro i
    exact sub_eq_zero.mpr (coord_base (K.t (i.val+1)))
  · exact fun i ↦ vertex_germ K per (by omega) i
  · intro w hw
    obtain ⟨a,i,rfl,h⟩ := straight_germ K per (by omega) w hw
    let M' : PolygonRound.Patch :=
      {D:=angularChart a,atlas:=angular_atlas _,c:=a,p:=poly K (Real.fourierChar a)
       u:=velocity K i.val,v:=velocity K i.val,L:=S i,hu:=hS i,hv:=hS i}
    refine ⟨M',angular_source _,rfl,?_⟩
    filter_upwards [h] with y hy
    simpa only [M',PolygonRound.Patch.sharp,PolygonRound.Patch.arg,coordTime,LinearIsometryEquiv.coe_symm_toContinuousLinearEquiv,sub_self,smul_zero,add_zero] using hy

end ApproximationPolygon
end
end

section
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology Manifold BigOperators
namespace PolygonRound
namespace PolygonModel
variable {ι : Type*} [Fintype ι] {f : Circle → P} {coord : ℝ ≃L[ℝ] R1} (B : PolygonModel f coord ι)

private theorem uniform_patch (x : Circle) : ∃ U ∈ 𝓝 x,
    ∀ᶠ δ in widths, InjOn (B.smooth δ) U ∧
      ∀ y ∈ U, Manifold.IsImmersionAtOfComplement ℝ (𝓡 1) (𝓡 2) ∞ (B.smooth δ) y := by
  obtain ⟨M,hsrc,eq⟩ := B.locally_soft x
  obtain ⟨S,hS,V,hV,hSV⟩ := Filter.mem_prod_iff.mp eq
  let U := interior S ∩ M.D.source
  have hopen : IsOpen U := isOpen_interior.inter M.D.open_source
  have hx : x ∈ U := ⟨mem_interior_iff_mem_nhds.mpr hS,hsrc⟩
  refine ⟨U,hopen.mem_nhds hx,?_⟩
  filter_upwards [hV,self_mem_nhdsWithin] with δ hv hδ
  change 0 < δ at hδ
  have heq : EqOn (B.smooth δ) (M.soft coord δ) U := by
    intro y hy
    exact hSV (show (y,δ) ∈ S ×ˢ V from ⟨interior_subset hy.1,hv⟩)
  constructor
  · intro a ha b hb hab
    apply M.soft_inj coord hδ ha.2 hb.2
    simpa only [←heq ha,←heq hb] using hab
  · intro y hy
    apply M.soft_immersion coord hy.2 hδ
    exact mem_of_superset (hopen.mem_nhds hy) (fun z hz => heq hz)

include B in
/-- Smooth embedding close to the same parametrized compact polygon. -/
theorem approximation (hc : Continuous f) (hi : Injective f) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : Circle → P, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ η ∧
      ∀ x, dist (f x) (η x) < ε := by
  choose U hU hpatch using (fun x : Circle => uniform_patch B x)
  have hinj : ∀ᶠ δ in widths, Injective (B.smooth δ) := by
    apply eventually_injective hc hi B.converges
    exact fun x => ⟨U x,hU x,(hpatch x).mono fun _ h => h.1⟩
  obtain ⟨t,_,cover⟩ := isCompact_univ.elim_nhds_subcover U (fun x _ => hU x)
  have himm : ∀ᶠ δ in widths, Manifold.IsImmersion (𝓡 1) (𝓡 2) ∞ (B.smooth δ) := by
    filter_upwards [(eventually_all_finset t).mpr (fun x _ => hpatch x)] with δ hδ
    refine ⟨ℝ,inferInstance,inferInstance,?_⟩
    intro y
    obtain ⟨x,hx,hy⟩ := mem_iUnion₂.mp (cover (mem_univ y))
    exact (hδ x hx).2 y hy
  obtain ⟨δ,hin,him,hclose⟩ := (hinj.and (himm.and (Metric.tendstoUniformly_iff.mp B.converges ε hε))).exists
  exact ⟨B.smooth δ,⟨him,(him.contMDiff.continuous.isClosedEmbedding hin).isEmbedding⟩,hclose⟩

end PolygonModel
end PolygonRound
end
end

section
noncomputable section
open Set Topology
open scoped NNReal ENNReal

namespace ApproximationBad

def dot (z w : ℂ) : ℝ := z.re * w.re + z.im * w.im

def det (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

private theorem chord_norm_sq (z : ℂ) : ‖z‖^2 = z.re^2 + z.im^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]; ring

private theorem det_le (z w : ℂ) : |det z w| ≤ ‖z‖*‖w‖ := by
  have h : (det z w)^2 + (dot z w)^2 = ‖z‖^2*‖w‖^2 := by rw [chord_norm_sq,chord_norm_sq]; unfold det dot; ring
  nlinarith [sq_abs (det z w),sq_nonneg (dot z w),abs_nonneg (det z w),
    mul_nonneg (norm_nonneg z) (norm_nonneg w)]

def Supports (C : Set ℂ) (x e : ℂ) (s : Bool) : Prop :=
  ∀ y ∈ C, (if s then det e (y-x) else -det e (y-x)) ≤ ‖y-x‖^2

def chordSet (C : Set ℂ) (s t : Bool) : Set (ℂ × ℂ) :=
  {p | p.1 ∈ C ∧ p.1 + p.2 ∈ C ∧ ‖p.2‖ = 1 ∧
    Supports C p.1 p.2 s ∧ Supports C (p.1 + p.2) p.2 t}

private theorem same_end {C : Set ℂ} {x y e f : ℂ} {s : Bool}
    (hx : x ∈ C) (hy : y ∈ C) (h1 : Supports C x e s) (h2 : Supports C y f s) :
    |det e (y-x)| ≤ ‖y-x‖^2 + ‖f-e‖*‖y-x‖ := by
  have h (a : ℂ) : det a (x-y) = -det a (y-x) := by simp [det]; ring
  have h3 : det (f-e) (y-x) = det f (y-x) - det e (y-x) := by simp [det]; ring
  have h4 := abs_le.mp (det_le (f-e) (y-x))
  rw [h3] at h4
  specialize h1 y hy
  specialize h2 x hx
  rw [h f, norm_sub_rev x y] at h2
  have h5 := mul_nonneg (norm_nonneg (f-e)) (norm_nonneg (y-x))
  cases s <;> simp only [Bool.false_eq_true,if_false,if_true,neg_neg] at h1 h2 <;>
    exact abs_le.mpr ⟨by linarith [h4.1,h4.2],by linarith [h4.1,h4.2]⟩

private theorem turn {e f : ℂ} (he : ‖e‖=1) (hf : ‖f‖=1) (hh : ‖f-e‖ ≤ 1/32) :
    ‖f-e‖/2 ≤ |det e (f-e)| := by
  have h1 : (det e (f-e))^2 + (dot e (f-e))^2 = ‖e‖^2 * ‖f-e‖^2 := by
    rw [chord_norm_sq e,chord_norm_sq (f-e)]; unfold det dot; ring
  have h2 : 2*dot e (f-e) = ‖f‖^2 - ‖e‖^2 - ‖f-e‖^2 := by
    rw [chord_norm_sq f,chord_norm_sq e,chord_norm_sq (f-e)]; simp [dot]; ring
  rw [he,hf] at h2
  rw [he] at h1
  have h3 : |dot e (f-e)| ≤ ‖f-e‖/2 := by
    rw [abs_le]
    constructor
    · nlinarith [mul_nonneg (norm_nonneg (f-e)) (show 0 ≤ 1-‖f-e‖ by linarith)]
    · nlinarith [norm_nonneg (f-e),sq_nonneg ‖f-e‖]
  have hs := mul_self_le_mul_self (abs_nonneg _) h3
  nlinarith [sq_abs (det e (f-e)),sq_abs (dot e (f-e)),abs_nonneg (det e (f-e)),
    norm_nonneg (f-e),sq_nonneg ‖f-e‖]

/-- Quadratic variation of the directions within a patch, retaining a fixed support
choice at each end. -/
theorem patch_bound {C : Set ℂ} {s t} {x y e f g : ℂ}
    (hp : (x,e) ∈ chordSet C s t) (hq : (y,f) ∈ chordSet C s t)
    (hx : ‖y-x‖ ≤ 1/32) (hf : ‖f-e‖ ≤ 1/32) (hg : ‖g-e‖ ≤ 1/32) (hu : ‖g‖=1) :
    ‖f-e‖ ≤ 32 * (dot g y - dot g x)^2 := by
  obtain ⟨hxa,hxb,he,hsx,htx⟩ := hp
  obtain ⟨hya,hyb,hey,hsy,hty⟩ := hq
  have ha := same_end hxa hya hsx hsy
  have hb := same_end hxb hyb htx hty
  have hc := turn he hey hf
  have hid : det e (f-e) = det e ((y+f)-(x+e)) - det e (y-x) := by simp [det]; ring
  rw [hid] at hc
  have hd := abs_sub _ _ |>.trans (add_le_add hb ha)
  have htr : ‖(y+f)-(x+e)‖ ≤ ‖y-x‖ + ‖f-e‖ := by
    rw [show (y+f)-(x+e) = (y-x)+(f-e) by ring]
    exact norm_add_le _ _
  have hsq := mul_self_le_mul_self (norm_nonneg _) htr
  have hmu := mul_le_mul_of_nonneg_left htr (norm_nonneg (f-e))
  have hcross := mul_le_mul_of_nonneg_left hx (norm_nonneg (f-e))
  have hf2 := mul_le_mul_of_nonneg_left hf (norm_nonneg (f-e))
  have hquad : ‖f-e‖ ≤ 8*‖y-x‖^2 := by nlinarith [hc.trans hd]
  have hlow : |det g (y-x)| ≤ 3*‖y-x‖/32 := by
    have hh : det g (y-x) = det e (y-x) + det (g-e) (y-x) := by simp [det]; ring
    rw [hh]
    have hi := (abs_add_le _ _).trans (add_le_add ha (det_le (g-e) (y-x)))
    nlinarith [mul_le_mul_of_nonneg_right hg (norm_nonneg (y-x)),
      mul_le_mul_of_nonneg_right hx (norm_nonneg (y-x)),
      mul_le_mul_of_nonneg_right hf (norm_nonneg (y-x))]
  have horth : (det g (y-x))^2 + (dot g y-dot g x)^2 = ‖y-x‖^2 := by
    calc
      _ = ‖g‖^2*‖y-x‖^2 := by rw [chord_norm_sq g,chord_norm_sq (y-x)]; simp [det,dot]; ring
      _ = _ := by rw [hu]; ring
  have h := mul_self_le_mul_self (abs_nonneg _) hlow
  nlinarith [sq_abs (det g (y-x)),sq_nonneg ‖y-x‖]

end ApproximationBad
end
end

section
noncomputable section
open Set Topology
open scoped NNReal ENNReal

namespace ApproximationBad

/-- The image of a real-valued relation with quadratic variation in one real
coordinate has dimension at most one half. No connectedness of the domain is needed. -/
private theorem dim_quadratic {α : Type*} (S : Set α) (u v : α → ℝ)
    (hh : ∀ p ∈ S, ∀ q ∈ S, |v p - v q| ≤ 32*(u p-u q)^2) :
    dimH (v '' S) ≤ 1/2 := by
  classical
  let f (t : ℝ) : ℝ := if h : t ∈ u '' S then v (Classical.choose h) else 0
  have hv {p} (hp : p ∈ S) : f (u p) = v p := by
    have h : u p ∈ u '' S := mem_image_of_mem _ hp
    dsimp [f]; rw [dif_pos h]
    obtain ⟨h1,h2⟩ := Classical.choose_spec h
    have h3 := hh _ h1 _ hp
    rw [h2] at h3
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using h3))
  have hF : HolderOnWith 32 2 f (u '' S) := by
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
    rw [hv hp,hv hq]
    have hr : dist (v p) (v q) ≤ 32*(dist (u p) (u q))^2 := by
      simpa [Real.dist_eq,sq_abs] using hh p hp q hq
    have h := ENNReal.ofReal_le_ofReal hr
    rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_pow dist_nonneg] at h
    simpa [edist_dist] using h
  have hI : v '' S = f '' (u '' S) := by
    ext b; constructor
    · rintro ⟨p,hp,rfl⟩; exact ⟨u p,mem_image_of_mem _ hp,hv hp⟩
    · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩; exact ⟨p,hp,(hv hp).symm⟩
  rw [hI]
  refine (hF.dimH_image_le (by norm_num)).trans ?_
  have h := dimH_mono (subset_univ (u '' S))
  rw [Real.dimH_univ] at h
  norm_num only [ENNReal.coe_ofNat]
  gcongr

def badRe (C : Set ℂ) (s t : Bool) : Set ℝ :=
  (fun p : ℂ × ℂ ↦ p.2.re) '' chordSet C s t

theorem dim_badRe (C : Set ℂ) (s t : Bool) : dimH (badRe C s t) ≤ 1/2 := by
  let S := chordSet C s t
  let U (p : S) := Metric.ball p (1/96)
  let E (p : S) : ℝ := p.val.2.re
  obtain ⟨T,hT,hu⟩ := countable_cover_nhds (U := U) (fun p ↦ Metric.ball_mem_nhds p (by norm_num))
  have hP (p : S) : dimH (E '' U p) ≤ 1/2 := by
    apply dim_quadratic _ (fun q ↦ dot p.val.2 q.val.1)
    intro q hq a ha
    have hd (a b : S) (r : ℝ) (h : dist a b ≤ r) :
        ‖a.val.1-b.val.1‖ ≤ r ∧ ‖a.val.2-b.val.2‖ ≤ r := by
      change max (dist a.val.1 b.val.1) (dist a.val.2 b.val.2) ≤ r at h
      simpa [dist_eq_norm] using max_le_iff.mp h
    have hq' : dist q p < 1/96 := hq
    have ha' : dist a p < 1/96 := ha
    have hqa : dist q a ≤ 1/32 := by linarith [dist_triangle_right q a p]
    have hpa : dist p a ≤ 1/32 := by rw [dist_comm]; linarith
    have h := patch_bound a.prop q.prop (hd _ _ _ hqa).1 (hd _ _ _ hqa).2
      (hd _ _ _ hpa).2 p.prop.2.2.1
    exact le_trans (by simpa [E] using Complex.abs_re_le_norm (q.val.2-a.val.2)) h
  have hi : badRe C s t ⊆ ⋃ p ∈ T, E '' U p := by
    rintro _ ⟨p,hp,rfl⟩
    have h : (⟨p,hp⟩ : S) ∈ ⋃ q ∈ T,U q := by rw [hu]; trivial
    obtain ⟨q,hq,h⟩ := mem_iUnion₂.mp h
    exact mem_iUnion₂.mpr ⟨q,hq,⟨⟨p,hp⟩,h,rfl⟩⟩
  refine (dimH_mono hi).trans ?_
  rw [dimH_bUnion hT]
  exact iSup₂_le fun i _ ↦ hP i

end ApproximationBad
end
end

section
noncomputable section
open Set Topology
open scoped unitInterval

namespace ApproximationChords

private theorem log_at_end
    (F : C(unitInterval × Circle, ℂ)) (hF : ∀ p, F p ≠ 0)
    (L : C(Circle, ℂ)) (hL : ∀ z, Complex.exp (L z) = F (0,z)) :
    ∃ K : C(Circle, ℂ), ∀ z, Complex.exp (K z) = F (1,z) := by
  let H : C(unitInterval × Circle, {z : ℂ // z ≠ 0}) :=
    ⟨fun p ↦ ⟨F p,hF p⟩, F.continuous.subtype_mk _⟩
  have hi : ∀ z, H (0,z) = (⟨(L z).exp,(L z).exp_ne_zero⟩ : {z : ℂ // z ≠ 0}) :=
    fun z ↦ Subtype.ext (hL z).symm
  let K := Complex.isCoveringMap_exp.liftHomotopy H L hi
  refine ⟨⟨fun z ↦ K (1,z),K.continuous.comp (continuous_const.prodMk continuous_id)⟩,?_⟩
  intro z
  exact congrArg Subtype.val
    (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts H L hi) (1,z))

private theorem odd_has_no_log (A L : C(Circle,ℂ))
    (ho : ∀ z, A (-z) = -A z) (hl : ∀ z, Complex.exp (L z) = A z) : False := by
  let g (z : Circle) : ℝ := ((L (-z))-(L z)).im
  have hgc : Continuous g :=
    Complex.continuous_im.comp ((L.continuous.comp continuous_neg).sub L.continuous)
  have hg (z : Circle) : g (-z) = -g z := by simp [g]
  have hzero : ∃ z, g z = 0 := by
    by_cases h : g 1 ≤ 0
    · exact intermediate_value_univ 1 (-1) hgc ⟨h, by rw [hg]; linarith⟩
    · exact intermediate_value_univ (-1) 1 hgc ⟨by rw [hg]; linarith, by linarith⟩
  obtain ⟨z,hz⟩ := hzero
  have he : Complex.exp (L (-z) - L z) = -1 := by
    rw [Complex.exp_sub,hl,hl,ho,neg_div,div_self]
    exact hl z ▸ (L z).exp_ne_zero
  have hre := congrArg Complex.re he
  rw [Complex.exp_re,show (L (-z)-L z).im = 0 from hz] at hre
  simp at hre
  linarith [Real.exp_pos ((L (-z)).re - (L z).re)]

/-- The difference set of the image of a Jordan parametrization contains a neighborhood of zero. -/
theorem all_small_chords (γ : C(Circle, ℂ)) (hγ : Function.Injective γ) :
    ∃ d : ℝ, 0 < d ∧ ∀ w : ℂ, ‖w‖ < d → ∃ u v : Circle, γ v - γ u = w := by
  let A : C(Circle,ℂ) := ⟨fun z ↦ γ (-z) - γ z,
    (γ.continuous.comp continuous_neg).sub γ.continuous⟩
  have ha (z : Circle) : A z ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ Circle.neg_ne_self z (hγ h))
  have hao (z : Circle) : A (-z) = -A z := by simp [A]
  obtain ⟨z₀,_,hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty A.continuous.norm.continuousOn
  refine ⟨‖A z₀‖,norm_pos_iff.mpr (ha _),?_⟩
  intro w hw
  by_contra! hno
  have hw0 : w ≠ 0 := fun h ↦ hno 1 1 (by simp [h])
  let D : C(unitInterval × Circle,ℂ) :=
    ⟨fun p ↦ γ (Circle.exp (Real.pi * ↑p.1) * p.2) - γ p.2 - w,by fun_prop⟩
  have hD (p) : D p ≠ 0 := sub_ne_zero.mpr (hno _ _)
  have h0 (z) : Complex.exp (Complex.log (-w)) = D (0,z) := by
    simpa [D] using Complex.exp_log (neg_ne_zero.mpr hw0)
  obtain ⟨L,hL⟩ := log_at_end D hD (.const _ (Complex.log (-w))) h0
  have hpi : Circle.exp Real.pi = -1 := Subtype.ext (by simp [Circle.coe_exp,Complex.exp_pi_mul_I])
  have hL' (z) : Complex.exp (L z) = A z - w := by simpa [D,A,hpi] using hL z
  let Q : C(unitInterval × Circle,ℂ) :=
    ⟨fun p ↦ A p.2 - (((1:ℝ) - p.1.val) : ℝ) * w,by fun_prop⟩
  have hQ (p) : Q p ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have hnorm := congrArg norm h
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr p.1.2.2)] at hnorm
    have hsmall : (1-p.1.val)*‖w‖ ≤ ‖w‖ :=
      le_trans (mul_le_mul_of_nonneg_right (by linarith [p.1.2.1] : 1-p.1.val ≤ 1) (norm_nonneg _)) (by simp)
    have hminimal : ‖A z₀‖ ≤ ‖A p.2‖ := hmin (mem_univ _)
    linarith
  obtain ⟨K,hK⟩ := log_at_end Q hQ L (by simpa [Q] using hL')
  exact odd_has_no_log A K hao (by simpa [Q] using hK)

end ApproximationChords
end
end

section
noncomputable section
open Set Topology
open scoped NNReal ENNReal

namespace ApproximationBad

theorem good_chord (C : Set ℂ)
    (hC : ∀ e : ℂ, ‖e‖ = 1 → ∃ a ∈ C, a+e ∈ C) :
    ∃ a e : ℂ, ‖e‖=1 ∧ a∈C ∧ a+e∈C ∧
      (∀ s, ¬ Supports C a e s) := by
  let B := ⋃ s : Bool, ⋃ t : Bool, badRe C s t
  have hB : dimH B ≤ 1/2 := by
    dsimp [B]; rw [dimH_iUnion]
    refine iSup_le fun s ↦ ?_
    rw [dimH_iUnion]; exact iSup_le fun t ↦ dim_badRe C s t
  have hI : dimH (Ioo (-1:ℝ) 1) = 1 := by
    have hi : (interior (Ioo (-1:ℝ) 1)).Nonempty := by
      rw [isOpen_Ioo.interior_eq]; exact ⟨0,by norm_num,by norm_num⟩
    simpa using Real.dimH_of_nonempty_interior hi
  have hnot : ¬ (Ioo (-1:ℝ) 1) ⊆ B := by
    intro h
    have ht := (dimH_mono h).trans hB
    rw [hI] at ht
    norm_num at ht
  obtain ⟨r,hr,hn⟩ := not_subset.mp hnot
  obtain ⟨t,_,hc⟩ := Real.surjOn_cos ⟨hr.1.le,hr.2.le⟩
  let e := (Circle.exp t : ℂ)
  have he : ‖e‖=1 := Circle.norm_coe _
  have hr' : e.re = r := by simpa [e,Circle.coe_exp,Complex.exp_mul_I,← Complex.ofReal_cos] using hc
  obtain ⟨a,ha,hb⟩ := hC e he
  by_cases no : ∀ s, ¬ Supports C a e s
  · exact ⟨a,e,he,ha,hb,no⟩
  push Not at no
  obtain ⟨s,hs⟩ := no
  have hright (t : Bool) : ¬ Supports C (a+e) e t := by
    intro ht
    apply hn
    exact mem_iUnion₂.mpr ⟨s,t,⟨(a,e),⟨ha,hb,he,hs,ht⟩,hr'⟩⟩
  refine ⟨a+e,-e,by simpa using he,hb,by simpa using ha,?_⟩
  intro t h
  apply hright (!t)
  intro y hy
  have hv := h _ hy
  cases t <;> simpa [det,add_comm] using hv

/-- Both strict tangent disks at the selected end meet the set. -/
theorem good_tangent_disks (C : Set ℂ) (hC : ∀ e : ℂ, ‖e‖ = 1 → ∃ a ∈ C, a+e ∈ C) :
    ∃ a e : ℂ, ‖e‖=1 ∧ a∈C ∧ a+e∈C ∧
      (∃ p ∈ C, ‖p-(a+Complex.I*e/2)‖<1/2) ∧
      (∃ q ∈ C, ‖q-(a-Complex.I*e/2)‖<1/2) := by
  obtain ⟨a,e,he,ha,hb,h⟩ := good_chord _ hC
  have h0 := h false
  have h1 := h true
  simp only [Supports,if_true,Bool.false_eq_true,if_false,not_forall,not_le,exists_prop] at h0 h1
  obtain ⟨p,hp,hp'⟩ := h1
  obtain ⟨q,hq,hq'⟩ := h0
  have nn (z : ℂ) : ‖z‖^2=z.re^2+z.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; ring
  have hn : e.re^2+e.im^2=1 := by rw [← nn e,he]; norm_num
  refine ⟨a,e,he,ha,hb,⟨p,hp,?_⟩,⟨q,hq,?_⟩⟩
  · have hn' := nn (p-(a+Complex.I*e/2))
    rw [nn] at hp'
    simp [det,Complex.div_ofNat_re,Complex.div_ofNat_im] at hp' hn'
    nlinarith [norm_nonneg (p-(a+Complex.I*e/2))]
  · have hn' := nn (q-(a-Complex.I*e/2))
    rw [nn] at hq'
    simp [det,Complex.div_ofNat_re,Complex.div_ofNat_im] at hq' hn'
    nlinarith [norm_nonneg (q-(a-Complex.I*e/2))]

end ApproximationBad
end
end

section
noncomputable section
open Set Topology Filter
namespace ApproximationBad

private theorem tilt_norm_sq (z : ℂ) : ‖z‖^2=z.re^2+z.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; ring

private theorem antipodal {e f : Circle} (h : det (e:ℂ) f = 0) : e=f ∨ e = -f := by
  let u := (e : ℂ); let v := (f : ℂ)
  have he : ‖u‖=1 := Circle.norm_coe _
  have hf : ‖v‖=1 := Circle.norm_coe _
  have hid : (dot u v)^2 + (det u v)^2 = ‖u‖^2*‖v‖^2 := by rw [tilt_norm_sq u,tilt_norm_sq v]; unfold dot det; ring
  change det u v = 0 at h
  rw [he,hf,h] at hid
  have h1 : (dot u v-1)*(dot u v+1)=0 := by nlinarith
  rcases mul_eq_zero.mp h1 with h2 | h2
  · left; apply Subtype.ext; change u = v
    apply sub_eq_zero.mp; apply norm_eq_zero.mp
    have hd : ‖u-v‖^2=‖u‖^2+‖v‖^2-2*dot u v := by rw [tilt_norm_sq (u-v),tilt_norm_sq u,tilt_norm_sq v]; simp [dot]; ring
    rw [he,hf] at hd
    nlinarith [norm_nonneg (u-v)]
  · right; apply Subtype.ext; change u = -v
    apply sub_eq_zero.mp; apply norm_eq_zero.mp
    have hd : ‖u-(-v)‖^2=‖u‖^2+‖v‖^2+2*dot u v := by rw [tilt_norm_sq (u-(-v)),tilt_norm_sq u,tilt_norm_sq v]; simp [dot]; ring
    rw [he,hf] at hd
    nlinarith [norm_nonneg (u-(-v))]

private theorem cont_det (v : ℂ) : Continuous (det v) := by unfold det; fun_prop

theorem circle_punctured (e : Circle) : Dense ({e}ᶜ : Set Circle) := by
  apply dense_compl_singleton_iff_not_open.mpr
  intro ho
  have hu := IsClopen.eq_univ ⟨isClosed_singleton,ho⟩ (singleton_nonempty e)
  exact Circle.neg_ne_self e (show -e ∈ ({e}:Set Circle) by rw [hu]; trivial)

/-- Two orientations in any neighborhood provide uniformly transverse choices
for all nonzero departures from the second endpoint. -/
theorem uniform_tilt (U : Set Circle) (hU : IsOpen U) (hu : U.Nonempty) :
    ∃ c : ℝ, 0 < c ∧ ∀ d : ℂ, ∃ v ∈ U, c*‖d‖ ≤ |det (v:ℂ) d| := by
  classical
  obtain ⟨e,he⟩ := hu
  have hden := (circle_punctured e).inter_of_isOpen_right (circle_punctured (-e)) isOpen_compl_singleton
  obtain ⟨f,hf1,hf⟩ := hden.exists_mem_open hU ⟨e,he⟩
  have hfe : f ≠ e := hf1.1
  have hfe' : f ≠ -e := hf1.2
  let g (w : Circle) := max |det (e:ℂ) w| |det (f:ℂ) w|
  have hg : Continuous g := (((cont_det _).comp continuous_subtype_val).abs).max
    (((cont_det _).comp continuous_subtype_val).abs)
  have hp (w : Circle) : 0 < g w := by
    by_contra! h
    obtain ⟨ha,hb⟩ := max_le_iff.mp h
    obtain ha | ha := antipodal (abs_nonpos_iff.mp ha)
    <;> obtain hb | hb := antipodal (abs_nonpos_iff.mp hb)
    <;> simp_all
  obtain ⟨w₀,_,hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty hg.continuousOn
  refine ⟨g w₀,hp _,?_⟩
  intro d
  by_cases hz : d=0
  · exact ⟨e,he,by simp [hz,det]⟩
  have hd := norm_pos_iff.mpr hz
  let w : Circle := ⟨d/(‖d‖:ℂ),by
    apply mem_sphere_zero_iff_norm.mpr
    simp [hd.ne']⟩
  have hw (v : ℂ) : det v w = det v d / ‖d‖ := by simp [w,det,Complex.div_ofReal_re,Complex.div_ofReal_im]; ring
  have choose_max : ∃ v ∈ U, g w ≤ |det (v:ℂ) w| := by
    rcases le_total |det (e:ℂ) w| |det (f:ℂ) w| with h | h
    · exact ⟨f,hf,by simpa [g] using h⟩
    · exact ⟨e,he,by simpa [g] using h⟩
  obtain ⟨v,hv,h⟩ := choose_max
  have hv' := (hmin (mem_univ w)).trans h
  rw [hw,abs_div,abs_of_pos hd] at hv'
  exact ⟨v,hv,(le_div_iff₀ hd).mp hv'⟩

end ApproximationBad
end
end

section
noncomputable section
open Set Topology Filter
namespace ApproximationBad

def Matches (C : Set ℂ) (x : ℂ) : Prop := ∃ p∈C, ‖p-x‖<1/2

theorem open_matches (C : Set ℂ) : IsOpen {x | Matches C x} := by
  have h : {x | Matches C x} = ⋃ p ∈ C, Metric.ball p (1/2) := by
    ext x; simp [Matches,Metric.mem_ball,dist_eq_norm,norm_sub_rev x]
  rw [h]; exact isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball

def Ends (C : Set ℂ) (z v : ℂ) : Prop :=
  Matches C (z+Complex.I*v/2) ∧ Matches C (z-Complex.I*v/2)

private theorem open_ends (C : Set ℂ) {α : Type*} [TopologicalSpace α]
    {f g : α → ℂ} (hf : Continuous f) (hg : Continuous g) :
    IsOpen {p | Ends C (f p) (g p)} :=
  ((open_matches C).preimage (hf.add ((continuous_const.mul hg).div_const _))).inter
  ((open_matches C).preimage (hf.sub ((continuous_const.mul hg).div_const _)))

private theorem norm_unit_imp {v : ℂ} (hv : ‖v‖=1) :
    v.re^2+v.im^2=1 := by
  have h := Complex.sq_norm v
  rw [hv,Complex.normSq_apply] at h
  nlinarith

private theorem second_matches {C : Set ℂ} {b d v : ℂ} (hb : b∈C) (hd : b+d∈C)
    (hv : ‖v‖=1) (hsep : ‖d‖^2/2 < |det v d|) : Ends C (b+d/2) v := by
  have nv := norm_unit_imp hv
  have nn (z : ℂ) : ‖z‖^2=z.re^2+z.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; ring
  rw [nn d] at hsep
  by_cases h : 0 ≤ det v d
  · rw [abs_of_nonneg h] at hsep
    refine ⟨⟨b+d,hd,?_⟩,⟨b,hb,?_⟩⟩
    all_goals
      apply lt_of_not_ge; intro hx
      have hs := mul_self_le_mul_self (by norm_num : (0:ℝ)≤1/2) hx
      simp_rw [← sq,nn] at hs
      simp [det] at hsep
      simp [Complex.div_ofNat_re,Complex.div_ofNat_im] at hs
      nlinarith
  · rw [abs_of_nonpos (le_of_not_ge h)] at hsep
    refine ⟨⟨b,hb,?_⟩,⟨b+d,hd,?_⟩⟩
    all_goals
      apply lt_of_not_ge; intro hx
      have hs := mul_self_le_mul_self (by norm_num : (0:ℝ)≤1/2) hx
      simp_rw [← sq,nn] at hs
      simp [det] at hsep
      simp [Complex.div_ofNat_re,Complex.div_ofNat_im] at hs
      nlinarith

/-- A normalized set with all unit chord vectors and no isolated points
strictly shadows all four corners of some square of side greater than one. -/
theorem matched_square (C : Set ℂ) (hc : ∀ e : ℂ, ‖e‖=1 → ∃ a∈C,a+e∈C)
    (acc : ∀ b∈C, ∀ δ : ℝ, 0<δ → ∃ d : ℂ, 0<‖d‖ ∧ ‖d‖<δ ∧ b+d∈C) :
    ∃ z v : ℂ, 1<‖v‖ ∧ Ends C (z-v) v ∧ Ends C z v := by
  obtain ⟨a,e,he,ha,hb,hp,hq⟩ := good_tangent_disks _ hc
  let b := a+e
  let u : Circle := ⟨e,mem_sphere_zero_iff_norm.mpr he⟩
  let W := {p : ℂ × Circle | Ends C (p.1-(p.2:ℂ)) p.2}
  have hW : IsOpen W := open_ends C (continuous_fst.sub (continuous_subtype_val.comp continuous_snd))
    (continuous_subtype_val.comp continuous_snd)
  have hin : (b,u) ∈ W := by simpa [W,b,u,Ends,Matches] using And.intro hp hq
  obtain ⟨δ,hδ,hs⟩ := Metric.isOpen_iff.mp hW (b,u) hin
  obtain ⟨c,hc',ht⟩ := uniform_tilt (Metric.ball u δ) Metric.isOpen_ball ⟨u,Metric.mem_ball_self hδ⟩
  obtain ⟨d,hd,hsmall,hdC⟩ := acc b hb (min c δ) (lt_min hc' hδ)
  obtain ⟨v,hv,hdv⟩ := ht d
  have hd' := lt_min_iff.mp hsmall
  have htrans : ‖d‖^2/2 < |det (v:ℂ) d| := by
    nlinarith [mul_lt_mul_of_pos_right hd'.1 hd,hdv]
  have hsec := second_matches hb hdC (Circle.norm_coe v) htrans
  have hfirst : Ends C ((b+d/2)-(v:ℂ)) v := by
    change (b+d/2,v) ∈ W
    apply hs; change max (dist (b+d/2) b) (dist v u) < δ
    apply max_lt _ (show dist v u < δ from hv)
    rw [dist_eq_norm,add_sub_cancel_left,norm_div]; norm_num; linarith [hd'.2]
  let z := b+d/2
  let K := {k : ℝ | Ends C (z-(k:ℂ)*v) ((k:ℂ)*v) ∧ Ends C z ((k:ℂ)*v)}
  have hk : IsOpen K := (open_ends C (by fun_prop) (by fun_prop)).inter (open_ends C continuous_const (by fun_prop))
  have hm : 1 ∈ K := by simpa [K,z] using And.intro hfirst hsec
  obtain ⟨δ',hδ',hs'⟩ := Metric.isOpen_iff.mp hk 1 hm
  let k := 1+δ'/2
  have hk' : 1 < k := by dsimp [k]; linarith
  have he' : k ∈ K := hs' (by
    rw [Metric.mem_ball,Real.dist_eq]; dsimp [k]; rw [add_sub_cancel_left,abs_of_pos (by positivity)]; linarith)
  refine ⟨z,(k:ℂ)*v,?_,he'⟩
  simpa [norm_mul,Circle.norm_coe,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0<k by linarith)] using hk'

end ApproximationBad
end
end

section
noncomputable section
open Set Topology Filter

namespace ApproximationBad

def vertex (z v : ℂ) (i : Fin 4) : ℂ :=
  ![z-v+Complex.I*v/2, z+Complex.I*v/2, z-Complex.I*v/2, z-v-Complex.I*v/2] i

private theorem accumulates (G : C(Circle,ℂ)) (inj : Function.Injective G)
    (b : ℂ) (hb : b ∈ range G) (δ : ℝ) (hδ : 0<δ) :
    ∃ d : ℂ, 0<‖d‖ ∧ ‖d‖<δ ∧ b+d∈range G := by
  obtain ⟨t,rfl⟩ := hb
  have hc := (Metric.isOpen_ball.preimage G.continuous : IsOpen (G ⁻¹' Metric.ball (G t) δ))
  obtain ⟨u,hne,hu⟩ := (circle_punctured t).exists_mem_open hc ⟨t,Metric.mem_ball_self hδ⟩
  exact ⟨G u-G t,norm_pos_iff.mpr (sub_ne_zero.mpr (inj.ne hne)),by simpa [dist_eq_norm] using hu,
    by simp⟩

/-- Strict simultaneous approximation of four square vertices in the original
Fréchet parametrization. Its side exceeds twice the error radius. -/
theorem four_approximate_vertices (G : C(Circle,ℂ)) (inj : Function.Injective G) :
    ∃ ε₀ : ℝ, 0<ε₀ ∧ ∀ ε : ℝ, 0<ε → ε<ε₀ →
      ∃ z v : ℂ, 2*ε<‖v‖ ∧ ∀ i : Fin 4, ∃ t : Circle, ‖G t - vertex z v i‖<ε := by
  obtain ⟨d,hd,h⟩ := ApproximationChords.all_small_chords G inj
  refine ⟨d/2,by positivity,?_⟩
  intro ε hε hε'
  let r := 2*ε
  have hr : 0<r := by dsimp [r]; positivity
  have hrC : (r:ℂ)≠0 := by exact_mod_cast hr.ne'
  let g : C(Circle,ℂ) := ⟨fun t ↦ G t/(r:ℂ),G.continuous.div_const _⟩
  have gi : Function.Injective g := fun x y hx ↦ inj ((div_left_inj' hrC).mp hx)
  have all (e : ℂ) (he : ‖e‖=1) : ∃ a∈range g,a+e∈range g := by
    have hw : ‖(r:ℂ)*e‖<d := by
      rw [norm_mul,he,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,mul_one]
      dsimp [r]; linarith
    obtain ⟨p,q,hpq⟩ := h _ hw
    refine ⟨g p,⟨p,rfl⟩,q,?_⟩
    change G q/(r:ℂ)=G p/(r:ℂ)+e
    field_simp; linear_combination hpq
  obtain ⟨z,v,hv,h1,h2⟩ := matched_square (range g) all (accumulates g gi)
  have hall (i : Fin 4) : Matches (range g) (vertex z v i) := by
    fin_cases i
    · exact h1.1
    · exact h2.1
    · exact h2.2
    · exact h1.2
  refine ⟨(r:ℂ)*z,(r:ℂ)*v,?_,?_⟩
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    change r<r*‖v‖
    nlinarith [mul_pos hr (sub_pos.mpr hv)]
  · intro i
    obtain ⟨_,⟨t,rfl⟩,ht⟩ := hall i
    refine ⟨t,?_⟩
    have scale : vertex ((r:ℂ)*z) ((r:ℂ)*v) i = (r:ℂ)*vertex z v i := by
      fin_cases i <;> simp [vertex] <;> ring
    rw [scale,show G t-(r:ℂ)*vertex z v i = (r:ℂ)*(g t-vertex z v i) by
      change G t - _ = (r:ℂ)*(G t/(r:ℂ)-_); field_simp]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    nlinarith [mul_lt_mul_of_pos_left ht hr,show r = 2*ε from rfl]

end ApproximationBad
end
end

section
noncomputable section
open Set Topology
open scoped ContDiff
namespace ApproximationMove

def twist (m : ℂ) (f : ℝ → ℝ) (y : ℂ) :=
  m + Complex.exp (((f (‖y-m‖^2) : ℝ) : ℂ)*Complex.I) * (y-m)

private theorem smooth_twist (m : ℂ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (twist m f) := by
  unfold twist
  have hn : ContDiff ℝ ∞ (fun y : ℂ ↦ ‖y-m‖^2) := (contDiff_id.sub contDiff_const).norm_sq ℝ
  exact contDiff_const.add ((Complex.contDiff_exp.comp
    ((Complex.ofRealCLM.contDiff.comp (hf.comp hn)).mul contDiff_const)).mul (contDiff_id.sub contDiff_const))

@[simp] private theorem norm_twist (m : ℂ) (f : ℝ → ℝ) (y : ℂ) :
    ‖twist m f y - m‖=‖y-m‖ := by
  simp [twist,Complex.norm_exp_ofReal_mul_I]

private theorem twist_cancel (m : ℂ) (f : ℝ → ℝ) (y : ℂ) :
    twist m (fun r ↦ -f r) (twist m f y)=y := by
  rw [twist,norm_twist]
  simp only [twist,add_sub_cancel_left,← mul_assoc,← Complex.exp_add,Complex.ofReal_neg,neg_mul,
    neg_add_cancel,Complex.exp_zero,one_mul,add_sub_cancel]

theorem single_move {x p : ℂ} {τ : ℝ} (hp : ‖x-p‖<τ) :
    ∃ F : ℂ ≃ₜ ℂ, ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ F.symm ∧ F x=p ∧
      (∀ y, τ ≤ ‖y-p‖ → F y=y) ∧ ∀ y, ‖F y-y‖<τ := by
  let m := (x+p)/2
  let D := ‖x-p‖
  have hD : 0≤D := norm_nonneg _
  let R := (D+τ)/4
  have hδ : D < τ := hp
  have hτ : 0<τ := hD.trans_lt hδ
  have hR : D/2 < R := by dsimp [R]; linarith
  have hr : 0<R := by linarith
  have hR' : 2*R<τ := by dsimp [R]; linarith
  have hSq : (D/2)^2 < R^2 := by nlinarith [mul_pos (sub_pos.mpr hR) (show 0<R+D/2 by linarith)]
  let χ : ContDiffBump (0:ℝ) := ⟨((D/2)^2+R^2)/2,R^2,by positivity,by linarith⟩
  let f (r : ℝ) := Real.pi*χ r
  have hf : ContDiff ℝ ∞ f := contDiff_const.mul χ.contDiff
  let F : ℂ ≃ₜ ℂ := {
    toFun := twist m f
    invFun := twist m (fun r ↦ -f r)
    left_inv := twist_cancel m f
    right_inv := fun y ↦ by simpa using twist_cancel m (fun r ↦ -f r) y
    continuous_toFun := (smooth_twist m hf).continuous
    continuous_invFun := (smooth_twist m hf.neg).continuous }
  have hxm : ‖x-m‖=D/2 := by
    rw [show x-m=(x-p)/2 by dsimp [m]; ring,norm_div]; simp [D]
  have hmp : ‖m-p‖=D/2 := by
    rw [show m-p=(x-p)/2 by dsimp [m]; ring,norm_div]; simp [D]
  have hfixed (y : ℂ) (hy : R≤‖y-m‖) : F y=y := by
    have hcut : χ (‖y-m‖^2)=0 := by
      apply χ.zero_of_le_dist
      change R^2≤dist (‖y-m‖^2) 0
      rw [Real.dist_0_eq_abs,abs_of_nonneg (sq_nonneg _)]
      nlinarith [mul_self_le_mul_self hr.le hy]
    change twist m f y = y
    simp [twist,f,hcut]
  refine ⟨F,smooth_twist m hf,smooth_twist m hf.neg,?_,?_,?_⟩
  · have hcut : χ (‖x-m‖^2)=1 := by
      apply χ.one_of_mem_closedBall
      rw [Metric.mem_closedBall,Real.dist_0_eq_abs,abs_of_nonneg (sq_nonneg _),hxm]
      change (D/2)^2≤((D/2)^2+R^2)/2
      linarith
    change twist m f x = p
    simp [twist,f,hcut,Complex.exp_pi_mul_I,m]; ring
  · intro y hy
    apply hfixed
    have h := norm_sub_le_norm_sub_add_norm_sub y m p
    rw [hmp] at h
    linarith
  · intro y
    by_cases hy : R ≤ ‖y-m‖
    · simpa [hfixed y hy] using hτ
    · have h := norm_sub_le_norm_sub_add_norm_sub (F y) m y
      change ‖F y-y‖ ≤ ‖twist m f y-m‖+‖m-y‖ at h
      rw [norm_twist,norm_sub_rev m y] at h
      linarith

end ApproximationMove
end
end

section
noncomputable section
open Set Topology
open scoped ContDiff
namespace ApproximationMove

theorem simultaneous {ι : Type*} [Fintype ι] (x p : ι → ℂ) {τ : ℝ} (hτ : 0<τ)
    (hp : ∀ i, ‖x i-p i‖<τ)
    (sep : ∀ i j, i≠j → 2*τ ≤ ‖p i-p j‖) :
    ∃ F : ℂ ≃ₜ ℂ, ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ F.symm ∧
      (∀ i,F (x i)=p i) ∧ ∀ y, ‖F y-y‖<τ := by
  classical
  choose f fs fi fh fix bound using fun i ↦ single_move (hp i)
  let S (i : ι) := {y : ℂ | ‖y-p i‖<τ}
  have dis {i j : ι} (h : i≠j) {y : ℂ} (hi : y∈ S i) : y∉ S j := by
    intro hj
    have d := norm_sub_le_norm_sub_add_norm_sub (p i) y (p j)
    rw [norm_sub_rev (p i) y] at d
    exact (not_lt_of_ge (sep i j h)) (by linarith [show ‖y-p i‖<τ from hi,show ‖y-p j‖<τ from hj])
  have fixed {i : ι} {y : ℂ} (h : y∉S i) : f i y=y := fix i y (le_of_not_gt h)
  have stays {i : ι} {y : ℂ} (h : y∈S i) : f i y∈S i := by
    by_contra hn
    have eq := (f i).injective (fixed hn)
    exact hn (eq.symm ▸ h)
  have build (T : Finset ι) : ∃ F : ℂ ≃ₜ ℂ, ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ F.symm ∧
      (∀ i∈T,∀ y∈S i,F y=f i y) ∧ (∀ y,(∀ i∈T,y∉S i) → F y=y) := by
    induction T using Finset.induction_on with
    | empty => exact ⟨Homeomorph.refl _,contDiff_id,contDiff_id,by simp,by simp⟩
    | @insert j T hj ih =>
      obtain ⟨F,hF,hFi,hact,hfixed⟩ := ih
      refine ⟨F.trans (f j),(fs j).comp hF,hFi.comp (fi j),?_,?_⟩
      · intro i hi y hy
        change f j (F y)=f i y
        rcases Finset.mem_insert.mp hi with rfl | hi
        · rw [hfixed y (fun l hl ↦ dis (i:=i) (j:=l) (fun h ↦ hj (h.symm ▸ hl)) hy)]
        · rw [hact i hi y hy]
          exact fixed (dis (i:=i) (j:=j) (fun h ↦ hj (h ▸ hi)) (stays hy))
      · intro y hy
        change f j (F y)=y
        rw [hfixed y (fun l hl ↦ hy l (Finset.mem_insert_of_mem hl))]
        exact fixed (hy j (Finset.mem_insert_self _ _))
  obtain ⟨F,hs,hi,hact,hfix⟩ := build Finset.univ
  refine ⟨F,hs,hi,fun i ↦ (hact i (Finset.mem_univ _) _ (hp i)).trans (fh i),?_⟩
  intro y
  by_cases h : ∃ i,y∈S i
  · obtain ⟨i,hi⟩ := h
    rw [hact i (Finset.mem_univ _) _ hi]; exact bound i y
  · rw [hfix y (fun i _ hi ↦ h ⟨i,hi⟩)]; simpa using hτ

end ApproximationMove
end
end

section
noncomputable section
open Set Topology Function
open scoped ContDiff Manifold
namespace ApproximationMove

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- An ambient smooth diffeomorphism carries a parametrized embedded circle
to an embedded circle, by pulling back its codomain charts. -/
theorem postcompose {η : Circle → Plane}
    (hη : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ η)
    (F : Plane ≃ₜ Plane) (hf : ContDiff ℝ ∞ F) (hi : ContDiff ℝ ∞ F.symm) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (F ∘ η) := by
  refine ⟨?_,F.isEmbedding.comp hη.isEmbedding⟩
  obtain ⟨E,_,_,himm⟩ := hη.isImmersion
  refine ⟨E,inferInstance,inferInstance,?_⟩
  intro t
  let h := himm t
  let S := F.symm.toOpenPartialHomeomorph.trans h.codChart
  have hsrc : S.source = F.symm ⁻¹' h.codChart.source := by
    simp [S]
  have htrg : S.target = h.codChart.target := by
    simp [S]
  have hF : ContMDiff (𝓡 2) (𝓡 2) ∞ F := hf.contMDiff
  have hI : ContMDiff (𝓡 2) (𝓡 2) ∞ F.symm := hi.contMDiff
  have hold := (IsManifold.mem_maximalAtlas_iff_contMDiffOn h.codChart).mp h.codChart_mem_maximalAtlas
  have hS : S ∈ IsManifold.maximalAtlas (𝓡 2) ∞ Plane := by
    rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn,hsrc,htrg]
    constructor
    · exact hold.1.comp hI.contMDiffOn (fun _ h ↦ h)
    · exact hF.comp_contMDiffOn hold.2
  apply Manifold.IsImmersionAtOfComplement.mk_of_continuousAt
      (F.continuous.comp hη.isEmbedding.continuous).continuousAt h.equiv h.domChart S
      h.mem_domChart_source _ h.domChart_mem_maximalAtlas hS
  · intro u hu
    change h.codChart (F.symm (F (η ((h.domChart.extend (𝓡 1)).symm u)))) = _
    rw [F.symm_apply_apply]
    exact h.writtenInCharts hu
  · rw [hsrc]; simpa using h.mem_codChart_source

end ApproximationMove
end
end

section
noncomputable section
open Set Topology ApproximationBad
open scoped ContDiff Manifold
namespace ApproximationMove

private theorem vertex_norm_sq (z : ℂ) : ‖z‖^2=z.re^2+z.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; ring

private theorem vertex_sep (z v : ℂ) {i j : Fin 4} (h : i≠j) :
    ‖v‖ ≤ ‖vertex z v i-vertex z v j‖ := by
  apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (norm_nonneg _)
  rw [vertex_norm_sq v,vertex_norm_sq]
  fin_cases i <;> fin_cases j <;> first | contradiction | (simp [vertex] <;> nlinarith [sq_nonneg v.re,sq_nonneg v.im])

private theorem vertex_eqs (z v : ℂ) :
    vertex z v 0 + vertex z v 2 = vertex z v 1 + vertex z v 3 ∧
    dist (vertex z v 0) (vertex z v 2) = dist (vertex z v 1) (vertex z v 3) ∧
    dist (vertex z v 0) (vertex z v 1) = dist (vertex z v 1) (vertex z v 2) ∧
    dist (vertex z v 0) (vertex z v 1) = ‖v‖ := by
  refine ⟨by simp [vertex];ring,?_,?_,?_⟩
  all_goals
    simp only [dist_eq_norm]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [vertex_norm_sq,vertex] <;> ring

def SmoothDensity : Prop :=
  ∀ γ : Circle → Plane, Topology.IsEmbedding γ → ∀ δ : ℝ, 0 < δ →
    ∃ η : Circle → Plane, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ η ∧
      ∃ h : Circle ≃ₜ Circle, ∀ t, dist (γ t) (η (h t)) < δ

theorem registered_of_density (density : SmoothDensity) :
    ∀ γ : Circle → Plane, Topology.IsEmbedding γ →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        ∃ η : Circle → Plane, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ η ∧
          (∃ h : Circle ≃ₜ Circle, ∀ t, dist (γ t) (η (h t)) < ε) ∧
          ∃ a b c d : Plane,
            a ∈ Set.range η ∧ b ∈ Set.range η ∧ c ∈ Set.range η ∧ d ∈ Set.range η ∧
            a + c = b + d ∧ dist a c = dist b d ∧ dist a b = dist b c ∧ 2 * ε < dist a b := by
  intro γ hγ
  let L := Complex.orthonormalBasisOneI.repr
  let G : C(Circle,ℂ) := ⟨L.symm ∘ γ,L.symm.continuous.comp hγ.continuous⟩
  obtain ⟨ε₀,hε₀,main⟩ := four_approximate_vertices G (L.symm.injective.comp hγ.injective)
  refine ⟨ε₀,hε₀,?_⟩
  intro ε hε hsmall
  obtain ⟨z,v,hv,hit⟩ := main ε hε hsmall
  let P := vertex z v
  choose u hu using hit
  let err (i : Fin 4) := ‖G (u i)-P i‖
  obtain ⟨j,hj⟩ := Finite.exists_max err
  let g := ε-err j
  have hg : 0<g := sub_pos.mpr (hu j)
  let δ := g/4
  have hd : 0<δ := by dsimp [δ]; positivity
  let τ := ε-2*δ
  have hτ : 0<τ := by
    have a : 0≤err j := norm_nonneg _
    dsimp [τ,δ,g]; linarith
  obtain ⟨η,hη,h,hclose⟩ := density γ hγ δ hd
  let X (i : Fin 4) := L.symm (η (h (u i)))
  have hdist (t : Circle) : dist (L.symm (η (h t))) (G t)<δ := by
    change dist (L.symm (η (h t))) (L.symm (γ t))<δ
    rw [L.symm.dist_map,dist_comm]
    exact hclose t
  have hX (i) : ‖X i-P i‖<τ := by
    have tri := norm_sub_le_norm_sub_add_norm_sub (X i) (G (u i)) (P i)
    have h0 : ‖X i-G (u i)‖<δ := by simpa [dist_eq_norm,X] using hdist (u i)
    have h1 := hj i
    change ‖X i-P i‖ < ε-2*δ
    linarith [show ‖G (u i)-P i‖=err i from rfl,show 4*δ=ε-err j by dsimp [δ,g];ring]
  obtain ⟨F,hs,hi,fi,hbound⟩ := simultaneous X P hτ hX (fun i j h ↦ by
    exact le_trans (by dsimp [τ];linarith) (vertex_sep z v h))
  let H := (L.symm.toHomeomorph.trans F).trans L.toHomeomorph
  have hHs : ContDiff ℝ ∞ H :=
    L.toContinuousLinearEquiv.contDiff.comp (hs.comp L.symm.toContinuousLinearEquiv.contDiff)
  have hHi : ContDiff ℝ ∞ H.symm :=
    L.toContinuousLinearEquiv.contDiff.comp (hi.comp L.symm.toContinuousLinearEquiv.contDiff)
  refine ⟨H ∘ η,postcompose hη H hHs hHi,⟨h,?_⟩,?_⟩
  · intro t
    have d := hbound (L.symm (η (h t)))
    have dd : dist (H (η (h t))) (η (h t)) < τ := by
      rw [← L.symm.dist_map]; simpa [H,dist_eq_norm] using d
    change dist (γ t) (H (η (h t))) < ε
    linarith [dist_triangle (γ t) (η (h t)) (H (η (h t))),dist_comm (η (h t)) (H (η (h t))),hclose t,
      show τ=ε-2*δ from rfl]
  · have mem (i : Fin 4) : L (P i) ∈ range (H ∘ η) :=
      ⟨h (u i),congrArg L (fi i)⟩
    obtain ⟨hs,di,side,sz⟩ := vertex_eqs z v
    refine ⟨L (P 0),L (P 1),L (P 2),L (P 3),mem _,mem _,mem _,mem _,?_,?_,?_,?_⟩
    · simpa only [← map_add] using congrArg L hs
    · simpa only [L.dist_map] using di
    · simpa only [L.dist_map] using side
    · simpa only [L.dist_map,show dist (P 0) (P 1)=‖v‖ from sz] using hv

end ApproximationMove
end
end

section
noncomputable section
open Set Topology ApproximationPolygon
open scoped ContDiff Manifold
namespace ApproximationMove

theorem density : SmoothDensity := by
  intro γ hγ ε hε
  have he' : 0 < ε/2 := by positivity
  obtain ⟨β,r,hβ,_,hr,_,small,n,hn,K,sep⟩ := sample_polygon hγ.continuous hγ.injective he'
  let B := polygonModel K (loop_periodic γ) hn sep
  obtain ⟨η,hη,hd⟩ := B.approximation (poly_continuous K (loop_periodic γ) (by omega))
    (poly_injective K (loop_periodic γ) hn sep) he'
  refine ⟨η,hη,Homeomorph.refl _,?_⟩
  intro t
  change dist (γ t) (η t) < ε
  linarith [poly_close K small t,hd t,dist_triangle (γ t) (poly K t) (η t),dist_comm (γ t) (poly K t)]

end ApproximationMove
end
end

theorem OMA.solution : type_of% @OMA.S_mo_512681.main :=
  ApproximationMove.registered_of_density ApproximationMove.density
