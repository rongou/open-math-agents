import OMAReductions.R_oeis_a387045_R1

/-!
Proves the boundary lattice-circle lemma for A387045.
Credit: @nixhound for the parent reduction and @max-otc for the statement.
This formalizes the geometric fact appearing in Jianqiang Zhao,
The Largest Circle Enclosing n Lattice Points, Theorem 4,
and restated as Lemma 1 in https://arxiv.org/html/2609.16081v1 .

If the boundary sites are collinear, a normal vector can point away from all
of them. A small displacement in that direction, with squared radius enlarged
by half the squared displacement, preserves the interior count. Finite lattice
bounds and continuity justify this for every other site simultaneously.
Thus a locally maximal disk has three noncollinear boundary lattice sites.
Reuses our finite-disk helper from the H2 proof, receipt 74815.
The remaining arithmetic infinitude hypothesis H3 is open.
-/

open Set Filter
open scoped Topology

private def ds (a b : ℝ) (p : ℤ × ℤ) : ℝ :=
  ((p.1 : ℝ) - a)^2 + ((p.2 : ℝ) - b)^2

private lemma ds_nonneg (a b : ℝ) (p : ℤ × ℤ) : 0 ≤ ds a b p :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

private lemma finite_disk (a b B : ℝ) : {p : ℤ × ℤ | ds a b p ≤ B}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_gt (|a| + |b| + |B| + 2)
  refine ((Set.finite_Icc (-(N : ℤ)) N).prod (Set.finite_Icc (-(N : ℤ)) N)).subset ?_
  intro p hp
  change ((p.1 : ℝ)-a)^2 + ((p.2 : ℝ)-b)^2 ≤ B at hp
  have ha := le_abs_self a
  have hna := neg_le_abs a
  have hb := le_abs_self b
  have hnb := neg_le_abs b
  have hB := le_abs_self B
  have hab := abs_nonneg a
  have hbb := abs_nonneg b
  have hBB := abs_nonneg B
  have h1 : -(N : ℝ) ≤ p.1 ∧ (p.1 : ℝ) ≤ N := by
    constructor <;> nlinarith [sq_nonneg ((p.1 : ℝ)-a-1),
      sq_nonneg ((p.1 : ℝ)-a+1), sq_nonneg ((p.2 : ℝ)-b)]
  have h2 : -(N : ℝ) ≤ p.2 ∧ (p.2 : ℝ) ≤ N := by
    constructor <;> nlinarith [sq_nonneg ((p.2 : ℝ)-b-1),
      sq_nonneg ((p.2 : ℝ)-b+1), sq_nonneg ((p.1 : ℝ)-a)]
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

private lemma grow_disk (x y r vx vy : ℝ) (hr : 0 < r)
    (hv : 0 < vx^2+vy^2)
    (hboundary : ∀ p : ℤ × ℤ, ds x y p = r^2 →
      ((p.1 : ℝ)-x)*vx + ((p.2 : ℝ)-y)*vy ≤ 0) :
    ∃ a b s : ℝ, (a-x)^2+(b-y)^2 < 1 ∧ r < s ∧
      Set.ncard {p : ℤ × ℤ | ds a b p < s^2} =
      Set.ncard {p : ℤ × ℤ | ds x y p < r^2} := by
  let D := vx^2+vy^2
  let R : ℝ → ℝ := fun e => r^2+e^2*D/2
  let S := {p : ℤ × ℤ | ds x y p ≤ 2*r^2+4}
  have hS : S.Finite := finite_disk x y _
  have he : ∀ᶠ e : ℝ in 𝓝 0, ∀ p ∈ S, ds x y p ≠ r^2 →
      (ds (x+e*vx) (y+e*vy) p < R e ↔ ds x y p < r^2) := by
    apply hS.eventually_all.mpr
    intro p hp
    by_cases hlt : ds x y p < r^2
    · have hcont : Continuous (fun e : ℝ => ds (x+e*vx) (y+e*vy) p - R e) := by
        unfold ds R
        fun_prop
      have h0 : (ds (x+(0:ℝ)*vx) (y+0*vy) p - R 0) < 0 := by
        simpa [R] using sub_neg.mpr hlt
      filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds h0)] with e he
      exact fun _ => ⟨fun _ => hlt, fun _ => sub_neg.mp he⟩
    · by_cases heq : ds x y p = r^2
      · exact Filter.Eventually.of_forall (fun _ hn => (hn heq).elim)
      · have hgt : r^2 < ds x y p := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
        have hcont : Continuous (fun e : ℝ => ds (x+e*vx) (y+e*vy) p - R e) := by
          unfold ds R
          fun_prop
        have h0 : 0 < ds (x+(0:ℝ)*vx) (y+0*vy) p - R 0 := by
          simpa [R] using sub_pos.mpr hgt
        filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds h0)] with e he
        exact fun _ => ⟨fun hh => (not_lt_of_ge (sub_pos.mp he).le hh).elim,
          fun hh => (hlt hh).elim⟩
  have hsmall : ∀ᶠ e : ℝ in 𝓝 0, e^2*D < 1 := by
    have hc : Continuous (fun e : ℝ => e^2*D) := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simp))
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp (he.and hsmall)
  let e := δ/2
  have hep : 0 < e := by dsimp [e]; positivity
  have heδ : dist e 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos hep]; dsimp [e]; linarith
  obtain ⟨hstable, hsize⟩ := hd heδ
  have heD : 0 < e^2*D := mul_pos (sq_pos_of_pos hep) hv
  have hR : r^2 < R e := by dsimp [R]; linarith
  have hR0 : 0 < R e := lt_of_le_of_lt (sq_nonneg r) hR
  have hbound : ∀ p : ℤ × ℤ, ds (x+e*vx) (y+e*vy) p < R e → p ∈ S := by
    intro p hp
    change ds x y p ≤ 2*r^2+4
    dsimp only [ds, R, D] at hp hsize ⊢
    nlinarith [sq_nonneg ((p.1 : ℝ)-x-2*e*vx), sq_nonneg ((p.2 : ℝ)-y-2*e*vy)]
  have houtside : ∀ p : ℤ × ℤ, ds x y p = r^2 →
      R e < ds (x+e*vx) (y+e*vy) p := by
    intro p hp
    have hdot := hboundary p hp
    have hprod := mul_nonpos_of_nonneg_of_nonpos hep.le hdot
    dsimp only [ds] at hp ⊢
    dsimp only [R, D] at heD ⊢
    nlinarith
  have hsets : {p : ℤ × ℤ | ds (x+e*vx) (y+e*vy) p < R e} =
      {p : ℤ × ℤ | ds x y p < r^2} := by
    ext p
    change ds (x+e*vx) (y+e*vy) p < R e ↔ ds x y p < r^2
    constructor
    · intro hp
      have hn : ds x y p ≠ r^2 := fun hh => (lt_asymm hp (houtside p hh))
      exact (hstable p (hbound p hp) hn).mp hp
    · intro hp
      have hpS : p ∈ S := by change ds x y p ≤ 2*r^2+4; nlinarith [sq_nonneg r]
      exact (hstable p hpS (ne_of_lt hp)).mpr hp
  refine ⟨x+e*vx, y+e*vy, Real.sqrt (R e), ?_, ?_, ?_⟩
  · dsimp only [D] at hsize
    nlinarith
  · nlinarith [Real.sq_sqrt hR0.le, Real.sqrt_nonneg (R e)]
  · rw [Real.sq_sqrt hR0.le, hsets]

private lemma orient_normal (S : Set (ℤ × ℤ)) (x y vx vy c : ℝ)
    (hv : 0 < vx^2+vy^2)
    (hc : ∀ p ∈ S, ((p.1 : ℝ)-x)*vx+((p.2 : ℝ)-y)*vy = c) :
    ∃ wx wy : ℝ, 0 < wx^2+wy^2 ∧
      ∀ p ∈ S, ((p.1 : ℝ)-x)*wx+((p.2 : ℝ)-y)*wy ≤ 0 := by
  by_cases h : c ≤ 0
  · exact ⟨vx,vy,hv,fun p hp => (hc p hp).le.trans h⟩
  · refine ⟨-vx,-vy,by nlinarith,?_⟩
    intro p hp
    have := hc p hp
    nlinarith

private lemma collinear_normal (S : Set (ℤ × ℤ)) (x y : ℝ)
    (hcol : ∀ p ∈ S, ∀ q ∈ S, ∀ z ∈ S,
      (q.1-p.1)*(z.2-p.2)-(q.2-p.2)*(z.1-p.1) = 0) :
    ∃ vx vy : ℝ, 0 < vx^2+vy^2 ∧
      ∀ p ∈ S, ((p.1 : ℝ)-x)*vx+((p.2 : ℝ)-y)*vy ≤ 0 := by
  classical
  by_cases hS : S.Nonempty
  · obtain ⟨p,hp⟩ := hS
    by_cases hq : ∃ q ∈ S, q ≠ p
    · obtain ⟨q,hq,hqp⟩ := hq
      let vx : ℝ := ((q.2-p.2 : ℤ) : ℝ)
      let vy : ℝ := -((q.1-p.1 : ℤ) : ℝ)
      have hv : 0 < vx^2+vy^2 := by
        by_contra hn
        have hx : vx = 0 := by nlinarith [sq_nonneg vx, sq_nonneg vy]
        have hy : vy = 0 := by nlinarith [sq_nonneg vx, sq_nonneg vy]
        dsimp only [vx] at hx
        dsimp only [vy] at hy
        have hx' : q.2-p.2 = 0 := by exact_mod_cast hx
        have hy' : -(q.1-p.1) = 0 := by exact_mod_cast hy
        exact hqp (Prod.ext (by omega) (by omega))
      apply orient_normal S x y vx vy (((p.1 : ℝ)-x)*vx+((p.2 : ℝ)-y)*vy) hv
      intro z hz
      have hd := hcol p hp q hq z hz
      have hd' : ((q.1 : ℝ)-p.1)*((z.2 : ℝ)-p.2)-
          ((q.2 : ℝ)-p.2)*((z.1 : ℝ)-p.1) = 0 := by exact_mod_cast hd
      dsimp only [vx,vy]
      push_cast
      linear_combination -hd'
    · apply orient_normal S x y 1 0 ((p.1 : ℝ)-x) (by norm_num)
      intro z hz
      have hzp : z = p := by by_contra hn; exact hq ⟨z,hz,hn⟩
      subst z
      ring
  · refine ⟨1,0,by norm_num,?_⟩
    intro p hp
    exact (hS ⟨p,hp⟩).elim

private lemma boundary_three (x y r : ℝ) (hr : 0 < r)
    (hmax : ∀ a b s : ℝ, (a-x)^2+(b-y)^2 < 1 → r < s →
      Set.ncard {p : ℤ × ℤ | ds a b p < s^2} ≠
      Set.ncard {p : ℤ × ℤ | ds x y p < r^2}) :
    ∃ p u v : ℤ × ℤ, u.1*v.2-u.2*v.1 ≠ 0 ∧
      ∀ z ∈ ({p,p+u,p+v} : Set (ℤ × ℤ)), ds x y z = r^2 := by
  classical
  by_contra hn
  let S := {p : ℤ × ℤ | ds x y p = r^2}
  have hcol : ∀ p ∈ S, ∀ q ∈ S, ∀ z ∈ S,
      (q.1-p.1)*(z.2-p.2)-(q.2-p.2)*(z.1-p.1) = 0 := by
    intro p hp q hq z hz
    by_contra hdet
    apply hn
    refine ⟨p,q-p,z-p,?_,?_⟩
    · simpa only [Prod.fst_sub, Prod.snd_sub] using hdet
    · have hqeq : p+(q-p) = q := by abel
      have hzeq : p+(z-p) = z := by abel
      intro w hw
      simp only [hqeq,hzeq,Set.mem_insert_iff,Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl
      · exact hp
      · exact hq
      · exact hz
  obtain ⟨vx,vy,hv,hbound⟩ := collinear_normal S x y hcol
  obtain ⟨a,b,s,hd,hs,hc⟩ := grow_disk x y r vx vy hr hv hbound
  exact hmax a b s hd hs hc

theorem OMA.solution : OMA.R_oeis_a387045_R1.H1 := by
  intro x y r hr hmax
  exact boundary_three x y r hr hmax
