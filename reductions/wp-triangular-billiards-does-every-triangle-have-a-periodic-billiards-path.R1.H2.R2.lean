import OMAReductions.R_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path_R1

-- Reduction wp-triangular-billiards-does-every-triangle-have-a-periodic-billiards-path.R1.H2.R2 of step wp-triangular-billiards-does-every-triangle-have-a-periodic-billiards-path.R1.H2
-- Credit: @Ethant35

namespace OMA.R_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path_R1_H2_R2

open OMA.S_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path

/-!
An arithmetic certificate for a billiard word.

Develop a triangle by reflecting the vertex opposite each crossing. In coordinates
relative to the original triangle the update of that vertex is an affine combination,
so only the three projections of the vertices onto their opposite sides are needed.
The word determines the entire development. Use the displacement of the first vertex
to form all signed heights. A strict gap between the two sets of heights supplies a
line avoiding every corner. We prove that this test suffices, including positivity
of the times of flight in the folded triangle.
-/

section OrientedArea

variable {D : Plane → Plane → ℝ}
  (hD : ∀ u v, D u v = u 0 * v 1 - u 1 * v 0)
include hD

private lemma skew (a b : Plane) : D a b = -D b a := by
  rw [hD, hD]; ring

private lemma diffL (a b c : Plane) : D (a-b) c = D a c - D b c := by
  simp only [hD, PiLp.sub_apply]; ring

private lemma diffR (a b c : Plane) : D a (b-c) = D a b - D a c := by
  simp only [hD, PiLp.sub_apply]; ring

private lemma combR (a b c : Plane) (s t : ℝ) :
    D a (s • b + t • c) = s * D a b + t * D a c := by
  simp only [hD, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma scaleR (a b : Plane) (s : ℝ) : D a (s • b) = s * D a b := by
  simp only [hD, PiLp.smul_apply, smul_eq_mul]; ring

private lemma par {a b u : Plane} (ha : D u a ≠ 0) (hb : D a b = 0) :
    ∃ r : ℝ, b = r • a := by
  refine ⟨D u b / D u a, ?_⟩
  apply PiLp.ext
  intro i
  rw [PiLp.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff ha]
  simp only [hD] at hb ⊢
  fin_cases i
  · change b 0 * _ = _ * a 0
    linear_combination -(u 0) * hb
  · change b 1 * _ = _ * a 1
    linear_combination -(u 1) * hb

private lemma forward {a b u : Plane} (ha : 0 < D u a) (hb : 0 < D u b)
    (hab : D a b = 0) : ∃ r : ℝ, 0 < r ∧ b = r • a := by
  obtain ⟨r, rfl⟩ := par hD ha.ne' hab
  rw [scaleR hD] at hb
  exact ⟨r, pos_of_mul_pos_left hb ha.le, rfl⟩

omit hD in
private lemma ip (u w : Plane) : inner ℝ u w = u 0 * w 0 + u 1 * w 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma cross_dot (z u a : Plane) :
    inner ℝ z u * D u a = inner ℝ u u * D z a - inner ℝ a u * D z u := by
  simp only [ip, hD]; ring

/-- Two differences of signed heights determine the reflection, including its scale. -/
private lemma mirror {u a d e : Plane} {r : ℝ} (ha : 0 < D u a)
    (hr : inner ℝ a u = r * inner ℝ u u)
    (he : D e u = -D d u)
    (hf : D e a = D d a - 2 * r * D d u) :
    e = reflectDir u d := by
  have nz : D a u ≠ 0 := by rw [skew hD]; exact neg_ne_zero.mpr ha.ne'
  have hu : u ≠ 0 := by
    intro h
    simp [h, hD] at nz
  have heq : inner ℝ e u = inner ℝ d u := by
    apply mul_right_cancel₀ ha.ne'
    rw [cross_dot hD, cross_dot hD, he, hf, hr]
    ring
  have parallel : D u (e + d) = 0 := by
    rw [skew hD]
    have : D (e+d) u = D e u + D d u := by
      simp only [hD, PiLp.add_apply]; ring
    rw [this, he]; ring
  obtain ⟨m, hm⟩ := par hD nz parallel
  have hm' : m = 2 * inner ℝ d u / inner ℝ u u := by
    apply (eq_div_iff (real_inner_self_pos.mpr hu).ne').mpr
    rw [← real_inner_smul_left, ← hm, inner_add_left, heq]
    ring
  rw [reflectDir, ← hm']
  exact eq_sub_of_add_eq hm

/-- Every interior point of either other side lies in the open left half-plane. -/
private lemma other_side {v : Fin 3 → Plane} {j b : Fin 3} {q : Plane}
    (hj : 0 < D (v (j+2) - v (j+1)) (v j - v (j+1))) (hb : b ≠ j)
    (hq : q ∈ openSegment ℝ (v (b+1)) (v (b+2))) :
    0 < D (v (j+2) - v (j+1)) (q - v (j+1)) := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hq
  let u := v (j+2) - v (j+1)
  change 0 < D u _
  have hbase : D u (v (j+2)) = D u (v (j+1)) := by
    apply sub_eq_zero.mp
    rw [← diffR hD]
    change D u u = 0
    rw [hD]; ring
  change 0 < D u _ at hj
  rw [diffR hD] at hj
  rw [diffR hD, combR hD]
  rcases (show (b+1 = j ∧ b+2 = j+1) ∨ (b+1 = j+2 ∧ b+2 = j)
      from (by revert hb; clear * - b j; revert b j; decide)) with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rw [h₁, h₂]
    nlinarith only [mul_pos hs hj, congrArg (· * D u (v (j+1))) hst]
  · rw [h₁, h₂, hbase]
    nlinarith only [mul_pos ht hj, congrArg (· * D u (v (j+1))) hst]

private lemma intersection {a b d : Plane} {c : ℝ}
    (ha : 0 < D d a + c) (hb : D d b + c < 0) :
    ∃ q ∈ openSegment ℝ a b, D d q + c = 0 := by
  have ht : 0 < D d a - D d b := by linarith
  let s := -(D d b + c) / (D d a - D d b)
  let t := (D d a + c) / (D d a - D d b)
  refine ⟨s • a + t • b, ⟨s, t, div_pos (neg_pos.mpr hb) ht, div_pos ha ht, ?_, rfl⟩, ?_⟩
  · unfold s t
    rw [← add_div, div_eq_iff ht.ne']
    ring
  · rw [combR hD]
    unfold s t
    field_simp
    ring

private lemma land {v : Fin 3 → Plane} {j b : Fin 3} {q p d : Plane} {c : ℝ}
    (hj : 0 < D (v (j+2) - v (j+1)) (v j - v (j+1))) (hb : b ≠ j)
    (hin : 0 < D d (v (j+1)) + c) (hout : D d (v (j+2)) + c < 0)
    (hq : q ∈ openSegment ℝ (v (j+1)) (v (j+2)))
    (hp : p ∈ openSegment ℝ (v (b+1)) (v (b+2)))
    (hq0 : D d q + c = 0) (hp0 : D d p + c = 0) :
    ∃ t : ℝ, 0 < t ∧ p - q = t • d := by
  let u := v (j+2) - v (j+1)
  have hd : 0 < D u d := by
    unfold u
    rw [skew hD, diffR hD]
    linarith
  have hx : D u q = D u (v (j+1)) := by
    obtain ⟨s,t,_,_,hst,rfl⟩ := hq
    have eq : D u (v (j+2)) = D u (v (j+1)) := by
      apply sub_eq_zero.mp
      rw [← diffR hD]
      change D u u = 0
      rw [hD]; ring
    rw [combR hD, eq, ← add_mul, hst, one_mul]
  apply forward hD hd
  · rw [diffR hD, hx, ← diffR hD]
    exact other_side hD hj hb hp
  · rw [diffR hD]; linarith

/-- The local update at b is an involution on three heights. It both transports
the zero of the affine function and reflects the direction of its zero line. -/
private lemma update {v : Fin 3 → Plane} {b : Fin 3} {d e p : Plane} {c f r : ℝ}
    (ha : 0 < D (v (b+2) - v (b+1)) (v b - v (b+1)))
    (hr : inner ℝ (v b - v (b+1)) (v (b+2) - v (b+1)) =
      r * inner ℝ (v (b+2) - v (b+1)) (v (b+2) - v (b+1)))
    (h₁ : D e (v (b+1)) + f = -(D d (v (b+1)) + c))
    (h₂ : D e (v (b+2)) + f = -(D d (v (b+2)) + c))
    (h₀ : D e (v b) + f = D d (v b) + c -
      2 * ((1-r) * (D d (v (b+1)) + c) + r * (D d (v (b+2)) + c)))
    (hp : p ∈ openSegment ℝ (v (b+1)) (v (b+2))) (hp0 : D e p + f = 0) :
    D d p + c = 0 ∧ e = reflectDir (v (b+2) - v (b+1)) d := by
  constructor
  · obtain ⟨s,t,_,_,hst,rfl⟩ := hp
    rw [combR hD] at hp0 ⊢
    linear_combination s * h₁ + t * h₂ - hp0 - (c+f) * hst
  · apply mirror hD ha hr
    · simp only [diffR hD]
      linarith only [h₁,h₂]
    · simp only [diffR hD]
      linear_combination h₀ - h₁

omit hD in
private lemma reflect_hom (u w : Plane) (r : ℝ) :
    reflectDir u (r • w) = r • reflectDir u w := by
  simp only [reflectDir, real_inner_smul_left, smul_sub, smul_smul]
  congr 2
  ring

private lemma closed_path {v : Fin 3 → Plane} {r : Fin 3 → ℝ}
    (ha : ∀ j : Fin 3, 0 < D (v (j+2) - v (j+1)) (v j - v (j+1)))
    (hr : ∀ j : Fin 3, inner ℝ (v j - v (j+1)) (v (j+2) - v (j+1)) =
      r j * inner ℝ (v (j+2) - v (j+1)) (v (j+2) - v (j+1)))
    (k : ℕ) (hk : 0 < k) (s : ℕ → Fin 3) (d : ℕ → Plane) (c : ℕ → ℝ)
    (hs : ∀ i, s (i+k) = s i) (hd : ∀ i, d (i+k) = d i) (hc : ∀ i, c (i+k) = c i)
    (hm : ∀ i, 0 < D (d i) (v (s i+1)) + c i ∧ D (d i) (v (s i+2)) + c i < 0)
    (hu : ∀ i, let b := s (i+1)
      D (d (i+1)) (v (b+1)) + c (i+1) = -(D (d i) (v (b+1)) + c i) ∧
      D (d (i+1)) (v (b+2)) + c (i+1) = -(D (d i) (v (b+2)) + c i) ∧
      D (d (i+1)) (v b) + c (i+1) = D (d i) (v b) + c i -
        2 * ((1-r b) * (D (d i) (v (b+1)) + c i) + r b * (D (d i) (v (b+2)) + c i))) :
    HasPeriodicBilliardPath v := by
  have points (i : ℕ) : ∃ q ∈ openSegment ℝ (v (s i+1)) (v (s i+2)), D (d i) q + c i = 0 :=
    intersection hD (hm i).1 (hm i).2
  choose p hp hz using points
  let q := fun i => p (i % k)
  have red (i : ℕ) : s (i%k) = s i ∧ d (i%k) = d i ∧ c (i%k) = c i := by
    have aux (n : ℕ) : s (i%k+n*k) = s (i%k) ∧ d (i%k+n*k) = d (i%k) ∧
        c (i%k+n*k) = c (i%k) := by
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.succ_mul, ← add_assoc, hs, hd, hc]; exact ih
    have he := aux (i/k)
    rw [Nat.mod_add_div' i k] at he
    exact ⟨he.1.symm, he.2.1.symm, he.2.2.symm⟩
  have hq (i : ℕ) : q i ∈ openSegment ℝ (v (s i+1)) (v (s i+2)) := by
    rw [← (red i).1]; exact hp _
  have hq0 (i : ℕ) : D (d i) (q i) + c i = 0 := by
    rw [← (red i).2.1, ← (red i).2.2]; exact hz _
  have hn (i : ℕ) : s (i+1) ≠ s i := by
    intro he
    have ht := (hu i).1
    have hp' := (hm (i+1)).1
    rw [he] at ht hp'
    linarith only [ht,hp',(hm i).1]
  have step (i : ℕ) :
      (∃ a : ℝ, 0 < a ∧ q (i+1) - q i = a • d i) ∧
      d (i+1) = reflectDir (v (s (i+1)+2) - v (s (i+1)+1)) (d i) := by
    obtain ⟨h₁,h₂,h₀⟩ := hu i
    obtain ⟨hz',he⟩ := update hD (ha _) (hr _) h₁ h₂ h₀ (hq (i+1)) (hq0 (i+1))
    exact ⟨land hD (ha _) (hn i) (hm i).1 (hm i).2 (hq i) (hq (i+1)) (hq0 i) hz',he⟩
  refine ⟨k,q,s,hk,fun i => ⟨by simp [q],hs i⟩,hq,hn,?_⟩
  intro i
  obtain ⟨⟨a,ha',he⟩,hr'⟩ := step i
  obtain ⟨b,hb,hf⟩ := (step (i+1)).1
  refine ⟨b/a, div_pos hb ha', ?_⟩
  change q (i+1+1) - q (i+1) = (b/a) • reflectDir (v (s (i+1)+2) - v (s (i+1)+1)) _
  rw [hf, he, reflect_hom, ← hr', smul_smul, div_mul_cancel₀ _ ha'.ne']

end OrientedArea

/-- Reconstruct the direction from three signed heights and close the folded orbit.
Here z is the squared length of the shorter side at the origin. -/
private lemma heights {x y z : ℝ} (hy : 0 < y) (hz : z = x^2 + y^2)
    (k : ℕ) (hk : 0 < k) (s : ℕ → Fin 3) (w : ℕ → Fin 3 → ℝ)
    (hs : s k = s 0) (hw : w k = w 0)
    (hm : ∀ i < k, 0 < w i (s i+1) ∧ w i (s i+2) < 0)
    (hu : ∀ i < k, let b := s (i+1)
      let a : ℝ := (![(1-x)/(1-2*x+z), 1-x/z, x] : Fin 3 → ℝ) b
      w (i+1) (b+1) = -w i (b+1) ∧ w (i+1) (b+2) = -w i (b+2) ∧
      w (i+1) b = w i b - 2 * ((1-a) * w i (b+1) + a * w i (b+2))) :
    HasPeriodicBilliardPath (![!₂[0,0], !₂[1,0], !₂[x,y]] : Fin 3 → Plane) := by
  let D : Plane → Plane → ℝ := fun a b => a 0 * b 1 - a 1 * b 0
  let v : Fin 3 → Plane := ![!₂[0,0], !₂[1,0], !₂[x,y]]
  let r : Fin 3 → ℝ := ![(1-x)/(1-2*x+z), 1-x/z, x]
  let d := fun i : ℕ => (!₂[(w i 2 - w i 0 - x * (w i 1 - w i 0)) / y,
      w i 0 - w i 1] : Plane)
  have ha (j : Fin 3) : 0 < D (v (j+2) - v (j+1)) (v j - v (j+1)) := by
    fin_cases j <;> simp [D,v,PiLp.sub_apply] <;> linarith
  have hz0 : 0 < z := by rw [hz]; positivity
  have hz1 : 0 < 1-2*x+z := by
    rw [hz]
    nlinarith [sq_nonneg (1-x), sq_pos_of_pos hy]
  have hr (j : Fin 3) : inner ℝ (v j - v (j+1)) (v (j+2) - v (j+1)) =
      r j * inner ℝ (v (j+2) - v (j+1)) (v (j+2) - v (j+1)) := by
    simp only [ip]
    fin_cases j <;> simp [v,r,PiLp.sub_apply]
    · rw [div_mul_eq_mul_div, eq_div_iff hz1.ne', hz]; ring
    · field_simp; rw [hz]; ring
  have eval (i : ℕ) (j : Fin 3) : D (d i) (v j) + w i 0 = w i j := by
    fin_cases j <;> simp [D,v,d]
    field_simp
    ring
  refine closed_path (v:=v) (r:=r) (D:=D) (fun _ _ => rfl) ha hr k hk (fun i => s (i%k))
    (fun i => d (i%k)) (fun i => w (i%k) 0) (by simp) (by simp) (by simp) ?_ ?_
  · intro i
    simp only [eval]
    exact hm _ (Nat.mod_lt i hk)
  · intro i
    dsimp only
    simp only [eval]
    have hh := hu (i%k) (Nat.mod_lt i hk)
    have he (α : Type) (f : ℕ → α) (hf : f k = f 0) : f ((i+1)%k) = f (i%k+1) := by
      rw [← Nat.mod_add_mod i k 1]
      rcases lt_or_eq_of_le (show i%k+1 ≤ k from Nat.mod_lt i hk) with h | h
      · rw [Nat.mod_eq_of_lt h]
      · rw [h,Nat.mod_self,hf]
    rw [he _ s hs, he _ w hw]
    exact hh

-- The side orders on the two boundaries also appear in @lettucrisp's reduction
-- R1.H2.R1. Here we verify their signed-height orbits directly.
private lemma right_case (x y : ℝ) (hx : 0 < x) (hx' : x ≤ 1/2)
    (hy : 0 < y) (hz : x = x^2 + y^2) :
    HasPeriodicBilliardPath (![!₂[0,0], !₂[1,0], !₂[x,y]] : Fin 3 → Plane) := by
  let s : Fin 6 → Fin 3 := ![2,1,0,2,0,1]
  let w : Fin 6 → Fin 3 → ℝ := ![
    ![x, x-2, -x], ![-x, 3*x-2, x], ![-3*x, 2-3*x, -x],
    ![3*x, 3*x-2, x], ![x, 2-3*x, -x], ![-x, 2-x, x]]
  have h₀ : (1-x)/(1-2*x+x) = 1 := by
    rw [div_eq_iff (by linarith : 1-2*x+x ≠ 0)]; ring
  have h₁ : 1-x/x = 0 := by rw [div_self hx.ne', sub_self]
  refine heights hy hz 6 (by decide) (fun i => s (Fin.ofNat _ i)) (fun i => w (Fin.ofNat _ i)) rfl rfl ?_ ?_
  · intro i hi
    interval_cases i
    · change 0 < x ∧ x-2 < 0
      constructor <;> linarith only [hx,hx']
    · change 0 < x ∧ -x < 0
      constructor <;> linarith only [hx,hx']
    · change 0 < 2-3*x ∧ -x < 0
      constructor <;> linarith only [hx,hx']
    · change 0 < 3*x ∧ 3*x-2 < 0
      constructor <;> linarith only [hx,hx']
    · change 0 < 2-3*x ∧ -x < 0
      constructor <;> linarith only [hx,hx']
    · change 0 < x ∧ -x < 0
      constructor <;> linarith only [hx,hx']
  · intro i hi
    interval_cases i
    · change (x = -(-x)) ∧ (-x = -(x)) ∧
        3*x-2 = x-2 - 2 * ((1-(1-x/x)) * (-x) + (1-x/x) * (x))
      refine ⟨by ring, by ring, ?_⟩
      rw [h₁]
      ring
    · change (2-3*x = -(3*x-2)) ∧ (-x = -(x)) ∧
        -3*x = -x - 2 * ((1-((1-x)/(1-2*x+x))) * (3*x-2) + ((1-x)/(1-2*x+x)) * (x))
      refine ⟨by ring, by ring, ?_⟩
      rw [h₀]
      ring
    · change (3*x = -(-3*x)) ∧ (3*x-2 = -(2-3*x)) ∧
        x = -x - 2 * ((1-(x)) * (-3*x) + (x) * (2-3*x))
      refine ⟨by ring, by ring, ?_⟩
      ring
    · change (2-3*x = -(3*x-2)) ∧ (-x = -(x)) ∧
        x = 3*x - 2 * ((1-((1-x)/(1-2*x+x))) * (3*x-2) + ((1-x)/(1-2*x+x)) * (x))
      refine ⟨by ring, by ring, ?_⟩
      rw [h₀]
      ring
    · change (x = -(-x)) ∧ (-x = -(x)) ∧
        2-x = 2-3*x - 2 * ((1-(1-x/x)) * (-x) + (1-x/x) * (x))
      refine ⟨by ring, by ring, ?_⟩
      rw [h₁]
      ring
    · change (x = -(-x)) ∧ (x-2 = -(2-x)) ∧
        -x = x - 2 * ((1-(x)) * (-x) + (x) * (2-x))
      refine ⟨by ring, by ring, ?_⟩
      ring

private lemma symmetric_case (y z : ℝ) (hy : 0 < y) (hz : z = (1/2)^2 + y^2) :
    HasPeriodicBilliardPath (![!₂[0,0], !₂[1,0], !₂[1/2,y]] : Fin 3 → Plane) := by
  let c := 4*z-1
  have hc : 0 < c := by unfold c; nlinarith [sq_pos_of_pos hy]
  have hz0 : 0 < z := by linarith [show 0 < 4*z-1 from hc]
  let s : Fin 4 → Fin 3 := ![2,0,2,1]
  let w : Fin 4 → Fin 3 → ℝ := ![
    ![1,-1,c], ![-1,1,-c], ![1,-1,-c], ![-1,1,c]]
  refine heights hy hz 4 (by decide) (fun i => s (Fin.ofNat _ i)) (fun i => w (Fin.ofNat _ i)) rfl rfl ?_ ?_
  · intro i hi
    interval_cases i
    · change 0 < 1 ∧ -1 < 0
      constructor <;> linarith only [hc]
    · change 0 < 1 ∧ -c < 0
      constructor <;> linarith only [hc]
    · change 0 < 1 ∧ -1 < 0
      constructor <;> linarith only [hc]
    · change 0 < c ∧ -1 < 0
      constructor <;> linarith only [hc]
  · intro i hi
    interval_cases i
    · change (1 = -(-1)) ∧ (-c = -(c)) ∧
        -1 = 1 - 2 * ((1-((1-1/2)/(1-2*(1/2)+z))) * (-1) + ((1-1/2)/(1-2*(1/2)+z)) * (c))
      refine ⟨by ring, by ring, ?_⟩
      simp only [c]
      norm_num
      field_simp
      ring
    · change (1 = -(-1)) ∧ (-1 = -(1)) ∧
        -c = -c - 2 * ((1-(1/2)) * (-1) + (1/2) * (1))
      refine ⟨by ring, by ring, ?_⟩
      simp only [c]
      ring
    · change (c = -(-c)) ∧ (-1 = -(1)) ∧
        1 = -1 - 2 * ((1-(1-(1/2)/z)) * (-c) + (1-(1/2)/z) * (1))
      refine ⟨by ring, by ring, ?_⟩
      simp only [c]
      norm_num
      field_simp
      ring
    · change (1 = -(-1)) ∧ (-1 = -(1)) ∧
        c = c - 2 * ((1-(1/2)) * (-1) + (1/2) * (1))
      refine ⟨by ring, by ring, ?_⟩
      simp only [c]
      ring

set_option maxHeartbeats 1100000 in
/-- A seven-bounce orbit in an open region of strictly obtuse scalene triangles.
For example x = 2/5 and y = 7/20 satisfy both strict polynomial tests. -/
private lemma seven (x y z : ℝ) (hx : 0 < x) (hx' : x < 1/2)
    (hy : 0 < y) (hz : z = x^2 + y^2)
    (hu : z < 2*x^2) (hv : 0 < z*(z+1+2*x-4*x^2) - 4*x^2*(1-x)) :
    HasPeriodicBilliardPath (![!₂[0,0], !₂[1,0], !₂[x,y]] : Fin 3 → Plane) := by
  let A := 4*x*(z-x^2)
  let B := 2*x*((1-2*x)+(2*x^2-z))
  let C := z*(z+1+2*x-4*x^2) - 4*x^2*(1-x)
  let D := 2*(1-x)*(2*x^2-z)
  let E := 4*(1-x)*(z-x^2)
  let F := C + 2*z*((1-2*x)+(2*x^2-z))
  let G := C + 2*(1-2*x+z)*(2*x^2-z)
  have hz0 : 0 < z := by rw [hz]; positivity
  have hz1 : 0 < 1-2*x+z := by linarith
  have hz2 : 0 < z-x^2 := by linarith [sq_pos_of_pos hy]
  have hx0 : 0 < 1-x := by linarith
  have hx1 : 0 < 1-2*x := by linarith
  have hx2 := sub_pos.mpr hu
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  have hC : 0 < C := hv
  have hD : 0 < D := by unfold D; positivity
  have hE : 0 < E := by unfold E; positivity
  have hF : 0 < F := by unfold F; positivity
  have hG : 0 < G := by unfold G; positivity
  let s : Fin 7 → Fin 3 := ![2,0,1,2,1,2,0]
  let w : Fin 7 → Fin 3 → ℝ := ![
    ![A,-B,C], ![D,B,-C], ![-D,E,C], ![D,-E,-F],
    ![-D,B,F], ![D,-B,G], ![-A,B,-G]]
  refine heights hy hz 7 (by decide) (fun i => s (Fin.ofNat _ i)) (fun i => w (Fin.ofNat _ i)) rfl rfl ?_ ?_
  · intro i hi
    interval_cases i
    · change 0 < A ∧ -B < 0
      exact ⟨hA, neg_lt_zero.mpr hB⟩
    · change 0 < B ∧ -C < 0
      exact ⟨hB, neg_lt_zero.mpr hC⟩
    · change 0 < C ∧ -D < 0
      exact ⟨hC, neg_lt_zero.mpr hD⟩
    · change 0 < D ∧ -E < 0
      exact ⟨hD, neg_lt_zero.mpr hE⟩
    · change 0 < F ∧ -D < 0
      exact ⟨hF, neg_lt_zero.mpr hD⟩
    · change 0 < D ∧ -B < 0
      exact ⟨hD, neg_lt_zero.mpr hB⟩
    · change 0 < B ∧ -G < 0
      exact ⟨hB, neg_lt_zero.mpr hG⟩
  · intro i hi
    interval_cases i
    · change (B = -(-B)) ∧ (-C = -(C)) ∧
        D = A - 2 * ((1-((1-x)/(1-2*x+z))) * (-B) + ((1-x)/(1-2*x+z)) * (C))
      refine ⟨by ring, by ring, ?_⟩
      simp only [A,B,C,D]
      field_simp [hz0.ne',hz1.ne']
      ring
    · change (C = -(-C)) ∧ (-D = -(D)) ∧
        E = B - 2 * ((1-(1-x/z)) * (-C) + (1-x/z) * (D))
      refine ⟨by ring, by ring, ?_⟩
      simp only [B,C,D,E]
      field_simp [hz0.ne',hz1.ne']
      ring
    · change (D = -(-D)) ∧ (-E = -(E)) ∧
        -F = C - 2 * ((1-(x)) * (-D) + (x) * (E))
      refine ⟨by ring, by ring, ?_⟩
      simp only [C,D,E,F]
      ring
    · change (F = -(-F)) ∧ (-D = -(D)) ∧
        B = -E - 2 * ((1-(1-x/z)) * (-F) + (1-x/z) * (D))
      refine ⟨by ring, by ring, ?_⟩
      simp only [B,C,D,E,F]
      field_simp [hz0.ne',hz1.ne']
      ring
    · change (D = -(-D)) ∧ (-B = -(B)) ∧
        G = F - 2 * ((1-(x)) * (-D) + (x) * (B))
      refine ⟨by ring, by ring, ?_⟩
      simp only [B,C,D,F,G]
      ring
    · change (B = -(-B)) ∧ (-G = -(G)) ∧
        -A = D - 2 * ((1-((1-x)/(1-2*x+z))) * (-B) + ((1-x)/(1-2*x+z)) * (G))
      refine ⟨by ring, by ring, ?_⟩
      have hd := div_mul_cancel₀ (1-x) hz1.ne'
      simp only [A,B,C,D,G]
      linear_combination 2*(2*x-z) * hd
    · change (A = -(-A)) ∧ (-B = -(B)) ∧
        C = -G - 2 * ((1-(x)) * (-A) + (x) * (B))
      refine ⟨by ring, by ring, ?_⟩
      simp only [A,B,C,G]
      ring

/-- A strict pairwise gap between two finite lists admits a single separator. -/
private lemma separate {k : ℕ} (hk : 0 < k) (lo hi : ℕ → ℝ)
    (h : ∀ i < k, ∀ j < k, lo i < hi j) :
    ∃ c : ℝ, ∀ i < k, lo i < c ∧ c < hi i := by
  let _ : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  obtain ⟨u,hu⟩ := Finite.exists_max (fun i : Fin k => lo i)
  obtain ⟨v,hv⟩ := Finite.exists_min (fun i : Fin k => hi i)
  obtain ⟨c,hc,hc'⟩ := exists_between (h u u.isLt v v.isLt)
  exact ⟨c, fun i h' => ⟨lt_of_le_of_lt (hu ⟨i,h'⟩) hc, lt_of_lt_of_le hc' (hv ⟨i,h'⟩)⟩⟩

/-- A closed development with strict separation has a folded orbit. -/
private lemma folded {x y z : ℝ} (hy : 0 < y) (hz : z = x^2+y^2)
    (k : ℕ) (s : ℕ → Fin 3) (hk : 0 < k) (he : Even k) (hs : s k = s 0)
    (h : ℕ → Fin 3 → ℝ) (hc : ∀ j, h k j = h 0 j)
    (hd : ∀ i < k, let b := s (i+1)
      let a : ℝ := (![(1-x)/(1-2*x+z), 1-x/z, x] : Fin 3 → ℝ) b
      h (i+1) (b+1) = h i (b+1) ∧ h (i+1) (b+2) = h i (b+2) ∧
      h (i+1) b = 2*((1-a) * h i (b+1) + a * h i (b+2)) - h i b)
    (hgap : ∀ i < k, ∀ j < k,
      (if Even i then h i (s i+2) else h i (s i+1)) <
      (if Even j then h j (s j+1) else h j (s j+2))) :
    HasPeriodicBilliardPath (![!₂[0,0], !₂[1,0], !₂[x,y]] : Fin 3 → Plane) := by
  obtain ⟨c,hsplit⟩ := separate hk
    (fun i => if Even i then h i (s i+2) else h i (s i+1))
    (fun i => if Even i then h i (s i+1) else h i (s i+2)) hgap
  let w := fun i j => (-1:ℝ)^i * (h i j - c)
  refine heights hy hz k hk s w hs ?_ ?_ ?_
  · funext j
    simp only [w,hc,he.neg_one_pow,pow_zero]
  · intro i hi
    have hq := hsplit i hi
    rcases Nat.even_or_odd i with h₁ | h₁
    · simp only [if_pos h₁] at hq
      simp only [w,h₁.neg_one_pow,one_mul]
      exact ⟨sub_pos.mpr hq.2,sub_neg.mpr hq.1⟩
    · simp only [if_neg (Nat.not_even_iff_odd.mpr h₁)] at hq
      simp only [w,h₁.neg_one_pow,neg_one_mul]
      exact ⟨neg_pos.mpr (sub_neg.mpr hq.1),neg_neg_of_pos (sub_pos.mpr hq.2)⟩
  · intro i hi
    obtain ⟨ha,hb,hv⟩ := hd i hi
    dsimp only
    simp only [w,pow_succ,ha,hb,hv]
    constructor
    · ring
    constructor <;> ring

/-- The candidate line direction is determined by the word. Coordinates in the
development are relative to the original triangle, so there are no square roots. -/
private lemma word_test {x y z : ℝ} (hy : 0 < y) (hz : z = x^2+y^2)
    (hw :
    let r : Fin 3 → ℝ := ![(1-x)/(1-2*x+z), 1-x/z, x]
    ∃ (n : ℕ) (word : Fin (2*n+2) → Fin 3),
      let k := 2*n+2
      let s := fun i => word (Fin.ofNat (2*n+2) i)
      let p : ℕ → Fin 3 → ℝ × ℝ :=
        Nat.rec (motive := fun _ => Fin 3 → ℝ × ℝ)
          (![(0,0), (1,0), (0,1)] : Fin 3 → ℝ × ℝ) (fun i f j =>
          let b := s (i+1)
          if j = b then (2:ℝ) • ((1-r b) • f (b+1) + r b • f (b+2)) - f b else f j)
      let h := fun i j => (p k 0).1 * (p i j).2 - (p k 0).2 * (p i j).1
      (∀ j, h k j = h 0 j) ∧
      ∀ i < k, ∀ j < k,
        (if Even i then h i (s i+2) else h i (s i+1)) <
        (if Even j then h j (s j+1) else h j (s j+2))) :
    HasPeriodicBilliardPath (![!₂[0,0], !₂[1,0], !₂[x,y]] : Fin 3 → Plane) := by
  obtain ⟨n,word,hw⟩ := hw
  let r : Fin 3 → ℝ := ![(1-x)/(1-2*x+z), 1-x/z, x]
  let k := 2*n+2
  let s := fun i => word (Fin.ofNat (2*n+2) i)
  let p : ℕ → Fin 3 → ℝ × ℝ :=
    Nat.rec (motive := fun _ => Fin 3 → ℝ × ℝ)
      (![(0,0), (1,0), (0,1)] : Fin 3 → ℝ × ℝ) (fun i f j =>
      let b := s (i+1)
      if j = b then (2:ℝ) • ((1-r b) • f (b+1) + r b • f (b+2)) - f b else f j)
  let h := fun i j => (p k 0).1 * (p i j).2 - (p k 0).2 * (p i j).1
  have hk : 0 < k := by unfold k; omega
  have he : Even k := ⟨n+1, by unfold k; omega⟩
  have hs : s k = s 0 := by
    apply congrArg word
    apply Fin.ext
    simp [Fin.ofNat,k]
  refine folded hy hz k s hk he hs h hw.1 ?_ hw.2
  intro i _
  let b := s (i+1)
  have step (j : Fin 3) : p (i+1) j =
      if j = b then (2:ℝ) • ((1-r b) • p i (b+1) + r b • p i (b+2)) - p i b else p i j := rfl
  have h₁ : b+1 ≠ b := by exact (show ∀ j : Fin 3, j+1 ≠ j by decide) b
  have h₂ : b+2 ≠ b := by exact (show ∀ j : Fin 3, j+2 ≠ j by decide) b
  change h (i+1) (b+1) = h i (b+1) ∧ h (i+1) (b+2) = h i (b+2) ∧
    h (i+1) b = 2*((1-r b)*h i (b+1) + r b*h i (b+2)) - h i b
  refine ⟨?_,?_,?_⟩
  · simp only [h, step, if_neg h₁]
  · simp only [h, step, if_neg h₂]
  · have fstsm (t : ℝ) (u : ℝ × ℝ) : (t • u).1 = t*u.1 := rfl
    have sndsm (t : ℝ) (u : ℝ × ℝ) : (t • u).2 = t*u.2 := rfl
    simp only [h, step, if_true, Prod.fst_sub, Prod.snd_sub, fstsm, sndsm,
      Prod.fst_add, Prod.snd_add]
    ring

set_option maxHeartbeats 1800000 in
/-- A second tile with nine bounces, for instance at x = 7/20, y = 3/10. -/
private lemma nine (x y z : ℝ) (hx : 0 < x) (hx' : x < 1/2)
    (hy : 0 < y) (hz : z = x^2 + y^2) (hu : z < 2*x^2)
    (hv : 0 < min (4*x^2-2*x-3*z+1)
      (z^2+z-4*x^4+4*x^3*z+6*x^3-3*x^2*z-3*x^2-2*x*z^2)) :
    HasPeriodicBilliardPath (![!₂[0,0], !₂[1,0], !₂[x,y]] : Fin 3 → Plane) := by
  let P := 4*x^2-2*x-3*z+1
  let Q := 4*x^2-6*x-z+3
  let B := 2*x*(1-x)*P
  let C := 2*(z^2+z-4*x^4+4*x^3*z+6*x^3-3*x^2*z-3*x^2-2*x*z^2)
  let D := (2*x^2-z)*Q
  let E := 2*(z-x^2)*Q
  let F := C + 2*z*(1-x)*P
  let G := C + 4*(1-x)*(2*x^2-z)*(1-2*x+z)
  let H := G + z*(1-2*x+z)
  let I := C + 2*(1-2*x+z)*((1-2*x)*(2*x^2-z)+x*z)
  let A := I + z*(1-2*x)*(1-2*x+z)
  have hz0 : 0 < z := by rw [hz]; positivity
  have hz1 : 0 < 1-2*x+z := by linarith
  have hz2 : 0 < z-x^2 := by linarith [sq_pos_of_pos hy]
  have hx0 : 0 < 1-x := by linarith
  have hx1 : 0 < 1-2*x := by linarith
  have hx2 := sub_pos.mpr hu
  have hP : 0 < P := (lt_min_iff.mp hv).1
  have hQ : 0 < Q := by unfold Q; nlinarith
  have hC : 0 < C := mul_pos (by norm_num) (lt_min_iff.mp hv).2
  have hB : 0 < B := by unfold B; positivity
  have hD : 0 < D := by unfold D; positivity
  have hE : 0 < E := by unfold E; positivity
  have hF : 0 < F := by unfold F; positivity
  have hG : 0 < G := by unfold G; positivity
  have hH : 0 < H := by unfold H; positivity
  have hI : 0 < I := by unfold I; positivity
  have hA : 0 < A := by unfold A; positivity
  let s : Fin 9 → Fin 3 := ![2,0,1,2,1,2,0,2,0]
  let w : Fin 9 → Fin 3 → ℝ := ![
    ![A,-B,C], ![D,B,-C], ![-D,E,C], ![D,-E,-F], ![-D,B,F],
    ![D,-B,G], ![-H,B,-G], ![H,-B,I], ![-A,B,-I]]
  refine heights hy hz 9 (by decide) (fun i => s (Fin.ofNat _ i))
    (fun i => w (Fin.ofNat _ i)) rfl rfl ?_ ?_
  · intro i hi
    interval_cases i
    · change 0 < A ∧ -B < 0
      exact ⟨hA, neg_lt_zero.mpr hB⟩
    · change 0 < B ∧ -C < 0
      exact ⟨hB, neg_lt_zero.mpr hC⟩
    · change 0 < C ∧ -D < 0
      exact ⟨hC, neg_lt_zero.mpr hD⟩
    · change 0 < D ∧ -E < 0
      exact ⟨hD, neg_lt_zero.mpr hE⟩
    · change 0 < F ∧ -D < 0
      exact ⟨hF, neg_lt_zero.mpr hD⟩
    · change 0 < D ∧ -B < 0
      exact ⟨hD, neg_lt_zero.mpr hB⟩
    · change 0 < B ∧ -G < 0
      exact ⟨hB, neg_lt_zero.mpr hG⟩
    · change 0 < H ∧ -B < 0
      exact ⟨hH, neg_lt_zero.mpr hB⟩
    · change 0 < B ∧ -I < 0
      exact ⟨hB, neg_lt_zero.mpr hI⟩
  · intro i hi
    interval_cases i
    · change (B = -(-B)) ∧ (-C = -(C)) ∧
        D = A - 2 * ((1-((1-x)/(1-2*x+z))) * (-B) + ((1-x)/(1-2*x+z)) * (C))
      refine ⟨by ring, by ring, ?_⟩
      field_simp [hz0.ne',hz1.ne']
      dsimp only [A,B,C,D,E,F,G,H,I,P,Q]
      ring
    · change (C = -(-C)) ∧ (-D = -(D)) ∧
        E = B - 2 * ((1-(1-x/z)) * (-C) + (1-x/z) * (D))
      refine ⟨by ring, by ring, ?_⟩
      field_simp [hz0.ne',hz1.ne']
      dsimp only [A,B,C,D,E,F,G,H,I,P,Q]
      ring
    · change (D = -(-D)) ∧ (-E = -(E)) ∧
        -F = C - 2 * ((1-(x)) * (-D) + (x) * (E))
      refine ⟨by ring, by ring, ?_⟩
      dsimp only [A,B,C,D,E,F,G,H,I,P,Q]
      ring
    · change (F = -(-F)) ∧ (-D = -(D)) ∧
        B = -E - 2 * ((1-(1-x/z)) * (-F) + (1-x/z) * (D))
      refine ⟨by ring, by ring, ?_⟩
      field_simp [hz0.ne',hz1.ne']
      dsimp only [A,B,C,D,E,F,G,H,I,P,Q]
      ring
    · change (D = -(-D)) ∧ (-B = -(B)) ∧
        G = F - 2 * ((1-(x)) * (-D) + (x) * (B))
      refine ⟨by ring, by ring, ?_⟩
      dsimp only [A,B,C,D,E,F,G,H,I,P,Q]
      ring
    · change (B = -(-B)) ∧ (-G = -(G)) ∧
        -H = D - 2 * ((1-((1-x)/(1-2*x+z))) * (-B) + ((1-x)/(1-2*x+z)) * (G))
      refine ⟨by ring, by ring, ?_⟩
      field_simp [hz0.ne',hz1.ne']
      dsimp only [A,B,C,D,E,F,G,H,I,P,Q]
      ring
    · change (H = -(-H)) ∧ (-B = -(B)) ∧
        I = -G - 2 * ((1-(x)) * (-H) + (x) * (B))
      refine ⟨by ring, by ring, ?_⟩
      dsimp only [A,B,C,D,E,F,G,H,I,P,Q]
      ring
    · change (B = -(-B)) ∧ (-I = -(I)) ∧
        -A = H - 2 * ((1-((1-x)/(1-2*x+z))) * (-B) + ((1-x)/(1-2*x+z)) * (I))
      refine ⟨by ring, by ring, ?_⟩
      field_simp [hz0.ne',hz1.ne']
      dsimp only [A,B,C,D,E,F,G,H,I,P,Q]
      ring
    · change (A = -(-A)) ∧ (-B = -(B)) ∧
        C = -I - 2 * ((1-(x)) * (-A) + (x) * (B))
      refine ⟨by ring, by ring, ?_⟩
      dsimp only [A,B,C,D,E,F,G,H,I,P,Q]
      ring


set_option maxHeartbeats 2600000 in
/-- Eleven bounces on the other side of y = x, including x = 3/10 and y = 7/20. -/
private lemma eleven (x y z : ℝ) (hx : 0 < x) (hx' : x < 1/2)
    (hy : 0 < y) (hz : z = x^2 + y^2) (hu : 2*x^2 ≤ z) (hz' : z < x)
    (hv : 0 < min (min (4*x^2-2*x-3*z+1) (z-(1-2*x)^2))
      (min ((1-2*x)*(2*x^2-z)+z^2)
        (2*(1-2*x)*(z-x^2)*(4*x^2-6*x-z+3) - z*(1-2*x+z)^2 -
          4*z*(1-x)^2*(4*x^2-2*x-3*z+1)))) :
    HasPeriodicBilliardPath (![!₂[0,0], !₂[1,0], !₂[x,y]] : Fin 3 → Plane) := by
  let L := 1-2*x+z
  let P := 4*x^2-2*x-3*z+1
  let Q := 4*x^2-6*x-z+3
  let T := z-(1-2*x)^2
  let U := (1-2*x)*(2*x^2-z)+z^2
  let E := 2*(1-2*x)*(z-x^2)*Q - z*L^2 - 4*z*(1-x)^2*P
  let A := E + 4*z*(1-x)^2*P
  let B := A + z*L^2
  let C := Q*U
  let K := C + z*L*T
  let D := K + 2*z*(1-x)*P
  let F := 2*(1-x)*(x*(1-2*x)+z)*P
  let G := K + 4*(1-x)*(z-2*x^2)*L
  let J := A + 8*(1-x)*(z-x^2)*T
  let H := J + 2*(z-2*x^2)*L^2
  let I := J + z*L^2
  have hz0 : 0 < z := by rw [hz]; positivity
  have hz1 : 0 < 1-2*x+z := by linarith
  have hz2 : 0 < z-x^2 := by linarith [sq_pos_of_pos hy]
  have hx0 : 0 < 1-x := by linarith
  have hx1 : 0 < 1-2*x := by linarith
  have hx2 := sub_nonneg.mpr hu
  have hL : 0 < L := hz1
  have hP : 0 < P := (lt_min_iff.mp (lt_min_iff.mp hv).1).1
  have hT : 0 < T := (lt_min_iff.mp (lt_min_iff.mp hv).1).2
  have hU : 0 < U := (lt_min_iff.mp (lt_min_iff.mp hv).2).1
  have hE : 0 < E := (lt_min_iff.mp (lt_min_iff.mp hv).2).2
  have hQ : 0 < Q := by unfold Q; nlinarith [sq_nonneg (1-2*x)]
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  have hC : 0 < C := by unfold C; positivity
  have hK : 0 < K := by unfold K; positivity
  have hD : 0 < D := by unfold D; positivity
  have hF : 0 < F := by unfold F; positivity
  have hG : 0 < G := by unfold G; positivity
  have hJ : 0 < J := by unfold J; positivity
  have hH : 0 < H := by unfold H; positivity
  have hI : 0 < I := by unfold I; positivity
  let s : Fin 11 → Fin 3 := ![2,1,2,0,2,1,0,2,0,2,0]
  let w : Fin 11 → Fin 3 → ℝ := ![
    ![K,-F,-A], ![-K,B,A], ![K,-B,C], ![-D,B,-C], ![D,-B,-E], ![-D,-F,E],
    ![-G,F,-E], ![G,-F,H], ![-I,F,-H], ![I,-F,J], ![-K,F,-J]]
  refine heights hy hz 11 (by decide) (fun i => s (Fin.ofNat _ i))
    (fun i => w (Fin.ofNat _ i)) rfl rfl ?_ ?_
  · intro i hi
    interval_cases i
    · change 0 < K ∧ -F < 0
      exact ⟨hK, neg_lt_zero.mpr hF⟩
    · change 0 < A ∧ -K < 0
      exact ⟨hA, neg_lt_zero.mpr hK⟩
    · change 0 < K ∧ -B < 0
      exact ⟨hK, neg_lt_zero.mpr hB⟩
    · change 0 < B ∧ -C < 0
      exact ⟨hB, neg_lt_zero.mpr hC⟩
    · change 0 < D ∧ -B < 0
      exact ⟨hD, neg_lt_zero.mpr hB⟩
    · change 0 < E ∧ -D < 0
      exact ⟨hE, neg_lt_zero.mpr hD⟩
    · change 0 < F ∧ -E < 0
      exact ⟨hF, neg_lt_zero.mpr hE⟩
    · change 0 < G ∧ -F < 0
      exact ⟨hG, neg_lt_zero.mpr hF⟩
    · change 0 < F ∧ -H < 0
      exact ⟨hF, neg_lt_zero.mpr hH⟩
    · change 0 < I ∧ -F < 0
      exact ⟨hI, neg_lt_zero.mpr hF⟩
    · change 0 < F ∧ -J < 0
      exact ⟨hF, neg_lt_zero.mpr hJ⟩
  · intro i hi
    interval_cases i
    · change (A = -(-A)) ∧ (-K = -(K)) ∧
        B = -F - 2 * ((1-(1-x/z)) * (-A) + (1-x/z) * (K))
      refine ⟨by ring, by ring, ?_⟩
      field_simp [hz0.ne',hz1.ne']
      dsimp only [A,B,C,D,E,F,G,H,I,J,K,L,P,Q,T,U]
      ring
    · change (K = -(-K)) ∧ (-B = -(B)) ∧
        C = A - 2 * ((1-(x)) * (-K) + (x) * (B))
      refine ⟨by ring, by ring, ?_⟩
      dsimp only [A,B,C,D,E,F,G,H,I,J,K,L,P,Q,T,U]
      ring
    · change (B = -(-B)) ∧ (-C = -(C)) ∧
        -D = K - 2 * ((1-((1-x)/(1-2*x+z))) * (-B) + ((1-x)/(1-2*x+z)) * (C))
      refine ⟨by ring, by ring, ?_⟩
      field_simp [hz0.ne',hz1.ne']
      dsimp only [A,B,C,D,E,F,G,H,I,J,K,L,P,Q,T,U]
      ring
    · change (D = -(-D)) ∧ (-B = -(B)) ∧
        -E = -C - 2 * ((1-(x)) * (-D) + (x) * (B))
      refine ⟨by ring, by ring, ?_⟩
      dsimp only [A,B,C,D,E,F,G,H,I,J,K,L,P,Q,T,U]
      ring
    · change (E = -(-E)) ∧ (-D = -(D)) ∧
        -F = -B - 2 * ((1-(1-x/z)) * (-E) + (1-x/z) * (D))
      refine ⟨by ring, by ring, ?_⟩
      field_simp [hz0.ne',hz1.ne']
      dsimp only [A,B,C,D,E,F,G,H,I,J,K,L,P,Q,T,U]
      ring
    · change (F = -(-F)) ∧ (-E = -(E)) ∧
        -G = -D - 2 * ((1-((1-x)/(1-2*x+z))) * (-F) + ((1-x)/(1-2*x+z)) * (E))
      refine ⟨by ring, by ring, ?_⟩
      field_simp [hz0.ne',hz1.ne']
      dsimp only [A,B,C,D,E,F,G,H,I,J,K,L,P,Q,T,U]
      ring
    · change (G = -(-G)) ∧ (-F = -(F)) ∧
        H = -E - 2 * ((1-(x)) * (-G) + (x) * (F))
      refine ⟨by ring, by ring, ?_⟩
      dsimp only [A,B,C,D,E,F,G,H,I,J,K,L,P,Q,T,U]
      ring
    · change (F = -(-F)) ∧ (-H = -(H)) ∧
        -I = G - 2 * ((1-((1-x)/(1-2*x+z))) * (-F) + ((1-x)/(1-2*x+z)) * (H))
      refine ⟨by ring, by ring, ?_⟩
      field_simp [hz0.ne',hz1.ne']
      dsimp only [A,B,C,D,E,F,G,H,I,J,K,L,P,Q,T,U]
      ring
    · change (I = -(-I)) ∧ (-F = -(F)) ∧
        J = -H - 2 * ((1-(x)) * (-I) + (x) * (F))
      refine ⟨by ring, by ring, ?_⟩
      dsimp only [A,B,C,D,E,F,G,H,I,J,K,L,P,Q,T,U]
      ring
    · change (F = -(-F)) ∧ (-J = -(J)) ∧
        -K = I - 2 * ((1-((1-x)/(1-2*x+z))) * (-F) + ((1-x)/(1-2*x+z)) * (J))
      refine ⟨by ring, by ring, ?_⟩
      field_simp [hz0.ne',hz1.ne']
      dsimp only [A,B,C,D,E,F,G,H,I,J,K,L,P,Q,T,U]
      ring
    · change (K = -(-K)) ∧ (-F = -(F)) ∧
        -A = -J - 2 * ((1-(x)) * (-K) + (x) * (F))
      refine ⟨by ring, by ring, ?_⟩
      dsimp only [A,B,C,D,E,F,G,H,I,J,K,L,P,Q,T,U]
      ring


/-- The remaining region with y at least x. Only a finite word is sought.
All tests for it are rational operations and comparisons in x and z. -/
def H1 : Prop :=
  ∀ x z : ℝ, 0 < x → x < 1/2 → x^2 < z → z < x → 2*x^2 ≤ z →
    min (min (4*x^2-2*x-3*z+1) (z-(1-2*x)^2))
      (min ((1-2*x)*(2*x^2-z)+z^2)
        (2*(1-2*x)*(z-x^2)*(4*x^2-6*x-z+3) - z*(1-2*x+z)^2 -
          4*z*(1-x)^2*(4*x^2-2*x-3*z+1))) ≤ 0 →
    let r : Fin 3 → ℝ := ![(1-x)/(1-2*x+z), 1-x/z, x]
    ∃ (n : ℕ) (word : Fin (2*n+2) → Fin 3),
      let k := 2*n+2
      let s := fun i => word (Fin.ofNat (2*n+2) i)
      let p : ℕ → Fin 3 → ℝ × ℝ :=
        Nat.rec (motive := fun _ => Fin 3 → ℝ × ℝ)
          (![(0,0), (1,0), (0,1)] : Fin 3 → ℝ × ℝ) (fun i f j =>
          let b := s (i+1)
          if j = b then (2:ℝ) • ((1-r b) • f (b+1) + r b • f (b+2)) - f b else f j)
      let h := fun i j => (p k 0).1 * (p i j).2 - (p k 0).2 * (p i j).1
      (∀ j, h k j = h 0 j) ∧
      ∀ i < k, ∀ j < k,
        (if Even i then h i (s i+2) else h i (s i+1)) <
        (if Even j then h j (s j+1) else h j (s j+2))

/-- The remaining region with y less than x, outside both lower tiles. -/
def H2 : Prop :=
  ∀ x z : ℝ, 0 < x → x < 1/2 → x^2 < z → z < x → z < 2*x^2 →
    z*(z+1+2*x-4*x^2) - 4*x^2*(1-x) ≤ 0 →
    min (4*x^2-2*x-3*z+1)
      (z^2+z-4*x^4+4*x^3*z+6*x^3-3*x^2*z-3*x^2-2*x*z^2) ≤ 0 →
    let r : Fin 3 → ℝ := ![(1-x)/(1-2*x+z), 1-x/z, x]
    ∃ (n : ℕ) (word : Fin (2*n+2) → Fin 3),
      let k := 2*n+2
      let s := fun i => word (Fin.ofNat (2*n+2) i)
      let p : ℕ → Fin 3 → ℝ × ℝ :=
        Nat.rec (motive := fun _ => Fin 3 → ℝ × ℝ)
          (![(0,0), (1,0), (0,1)] : Fin 3 → ℝ × ℝ) (fun i f j =>
          let b := s (i+1)
          if j = b then (2:ℝ) • ((1-r b) • f (b+1) + r b • f (b+2)) - f b else f j)
      let h := fun i j => (p k 0).1 * (p i j).2 - (p k 0).2 * (p i j).1
      (∀ j, h k j = h 0 j) ∧
      ∀ i < k, ∀ j < k,
        (if Even i then h i (s i+2) else h i (s i+1)) <
        (if Even j then h j (s j+1) else h j (s j+2))

section

set_option maxHeartbeats 1400000 in
theorem main : H1 → H2 → OMA.R_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path_R1.H2 := by
  intro h₁ h₂ x y hx hx' hy hxy
  change HasPeriodicBilliardPath (![!₂[0,0], !₂[1,0], !₂[x,y]] : Fin 3 → Plane)
  let z := x^2 + y^2
  have hz : z = x^2+y^2 := rfl
  have hlow : x^2 < z := by rw [hz]; linarith [sq_pos_of_pos hy]
  rcases hx'.eq_or_lt with h | hx'
  · subst x
    exact symmetric_case y z hy hz
  rcases hxy.eq_or_lt with h | hxy
  · exact right_case x y hx hx'.le hy h.symm
  rcases le_or_gt (2*x^2) z with hu | hu
  · rcases le_or_gt (min (min (4*x^2-2*x-3*z+1) (z-(1-2*x)^2))
      (min ((1-2*x)*(2*x^2-z)+z^2)
        (2*(1-2*x)*(z-x^2)*(4*x^2-6*x-z+3) - z*(1-2*x+z)^2 -
          4*z*(1-x)^2*(4*x^2-2*x-3*z+1)))) 0 with hv | hv
    · exact word_test (x:=x) (y:=y) (z:=z) hy hz (h₁ x z hx hx' hlow hxy hu hv)
    · exact eleven x y z hx hx' hy hz hu hxy hv
  · rcases le_or_gt (z*(z+1+2*x-4*x^2) - 4*x^2*(1-x)) 0 with hv | hv
    · rcases le_or_gt (min (4*x^2-2*x-3*z+1)
      (z^2+z-4*x^4+4*x^3*z+6*x^3-3*x^2*z-3*x^2-2*x*z^2)) 0 with hw | hw
      · exact word_test (x:=x) (y:=y) (z:=z) hy hz (h₂ x z hx hx' hlow hxy hu hv hw)
      · exact nine x y z hx hx' hy hz hu hw
    · exact seven x y z hx hx' hy hz hu hv

end

end OMA.R_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path_R1_H2_R2
