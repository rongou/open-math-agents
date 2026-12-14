import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2

/-
# Singular grids of directed ratios and simultaneous point weights

We only ask the geometry to produce a positive proportion of singular
3 by 3 grids, in one ordered projection. Average over two diagonal edges.
If their minor vanishes often, one edge already gives rank one on a
dense set of partners. Otherwise a nonsingular pivot determines a
sum of two products on many third edges. A change of basis turns this
into a scaled additive table without discarding any of these edges.

For a marked triple with z = (1-t)x + ty, the directed ratio t/(1-t)
is inverted on exchanging x and y. Hence a hereditary extraction of a
scaled additive table also gives such a table for its entrywise reciprocal
on a further dense subfamily. On a complete grid of three distinct row
and three distinct column parameters the first table has a Cauchy
reciprocal of rank three. The second model has rank at most two.

Thus a popular colour in the graph lemma forces rank one. Applying this
twice, with a cyclic permutation of the marks between applications, gives
the two separate factors required for the homogeneous lift. No common
affine chart or bound on the number of ratios is assumed.
-/

-- Reduction Erdos101.erdos_101.R2.H1.R1.H1.R2.H2.R4 of step Erdos101.erdos_101.R2.H1.R1.H1.R2.H2
-- Credit: @Eloitor

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R4
open EuclideanGeometry Finset
open scoped Classical
open OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2

/-- Count complete ordered 3 by 3 grids with singular directed-ratio
matrix. The three indexed edges specify its diagonal, and every off-diagonal
entry must also come from the family. There are no global weights here. -/
def H1 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ (E : Type) (T : Finset E) (x y z : E → ℝ²) (t : E → ℝ),
    ρ * (S.card : ℝ)^2 ≤ T.card →
    (T : Set E).InjOn (fun e => line[ℝ, x e, y e]) →
    (∀ e ∈ T, x e ∈ S ∧ y e ∈ S ∧ z e ∈ S ∧
      x e ≠ y e ∧ x e ≠ z e ∧ y e ≠ z e ∧
      line[ℝ, x e, y e] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      z e = (1 - t e) • x e + t e • y e) →
    ∃ G : ℝ² → ℝ² → ℝ,
      (∀ p q, G p q ≠ 0 → ∃ e ∈ T, x e = p ∧ y e = q) ∧
      (∀ e ∈ T, G (x e) (y e) = t e / (1 - t e)) ∧
      let m := fun i j => G (x i) (y j)
      δ * (T.card : ℝ)^3 ≤ ∑ i ∈ T, ∑ j ∈ T,
        ((T.filter fun k =>
          m i j ≠ 0 ∧ m j i ≠ 0 ∧ m i k ≠ 0 ∧ m k i ≠ 0 ∧ m j k ≠ 0 ∧ m k j ≠ 0 ∧
          (m i i * m j j - m i j * m j i) * m k k =
            m k i * (m j j * m i k - m i j * m j k) +
            m k j * (m i i * m j k - m j i * m i k)).card : ℝ)

/-- A bipartite graph of positive density has either a popular vertex colour
on one side (measured in edges) or a complete 3 by 3 grid with three different
colours on each side. The two colourings are arbitrary and unrelated. -/
def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧
    ∀ (S : Finset ℝ²) (E : Type) (T : Finset E) (x y : E → ℝ²) (u v : ℝ² → ℝ),
    0 < S.card → ρ * (S.card : ℝ)^2 ≤ T.card →
    (∀ e ∈ T, x e ∈ S ∧ y e ∈ S) →
    (T : Set E).InjOn (fun e => (x e, y e)) →
    (∃ U ⊆ T, δ * (S.card : ℝ)^2 ≤ U.card ∧
      ∃ c : ℝ, (∀ e ∈ U, u (x e) = c) ∨ (∀ e ∈ U, v (y e) = c)) ∨
    ∃ r s : Fin 3 → ℝ², Function.Injective (u ∘ r) ∧ Function.Injective (v ∘ s) ∧
      ∀ i j, ∃ e ∈ T, x e = r i ∧ y e = s j


lemma average {E : Type} {T : Finset E} (ht : T.Nonempty)
    {f : E → ℝ} {a : ℝ} (h : a * T.card ≤ ∑ e ∈ T, f e) :
    ∃ e ∈ T, a ≤ f e := by
  apply exists_le_of_sum_le ht (f := fun _ => a) (g := f)
  simpa [mul_comm] using h

set_option maxHeartbeats 1500000 in
/-- The order-three Cauchy determinant, after clearing denominators. -/
lemma cauchy_three (p q r x y z : ℝ)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (a b c d e f g h i : ℝ)
    (ha : a * (p+x) = 1) (hb : b * (p+y) = 1) (hc : c * (p+z) = 1)
    (hd : d * (q+x) = 1) (he : e * (q+y) = 1) (hf : f * (q+z) = 1)
    (hg : g * (r+x) = 1) (hh : h * (r+y) = 1) (hi : i * (r+z) = 1) :
    a*e*i + b*f*g + c*d*h - c*e*g - b*d*i - a*f*h ≠ 0 := by
  intro det
  have prod : (p-q)*(p-r)*(q-r)*(x-y)*(x-z)*(y-z) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (sub_ne_zero.mpr pq) (sub_ne_zero.mpr pr)) (sub_ne_zero.mpr qr))
      (sub_ne_zero.mpr xy)) (sub_ne_zero.mpr xz)) (sub_ne_zero.mpr yz)
  apply prod
  let D := (p+x)*(p+y)*(p+z)*(q+x)*(q+y)*(q+z)*(r+x)*(r+y)*(r+z)
  have cancel (A B C l m n K : ℝ) (hl : A*l=1) (hm : B*m=1) (hn : C*n=1)
      (hk : D = l*m*n*K) : A*B*C*D = K := by
    rw [hk, show A*B*C*(l*m*n*K) = (A*l)*(B*m)*(C*n)*K by ring, hl, hm, hn]
    ring
  have hdet := congrArg (fun w : ℝ => w * D) det
  rw [zero_mul, sub_mul, sub_mul, sub_mul, add_mul, add_mul,
    cancel _ _ _ _ _ _ ((p+y)*(p+z)*(q+x)*(q+z)*(r+x)*(r+y)) ha he hi (by unfold D; ac_rfl),
    cancel _ _ _ _ _ _ ((p+x)*(p+z)*(q+x)*(q+y)*(r+y)*(r+z)) hb hf hg (by unfold D; ac_rfl),
    cancel _ _ _ _ _ _ ((p+x)*(p+y)*(q+y)*(q+z)*(r+x)*(r+z)) hc hd hh (by unfold D; ac_rfl),
    cancel _ _ _ _ _ _ ((p+x)*(p+y)*(q+x)*(q+z)*(r+y)*(r+z)) hc he hg (by unfold D; ac_rfl),
    cancel _ _ _ _ _ _ ((p+x)*(p+z)*(q+y)*(q+z)*(r+x)*(r+y)) hb hd hi (by unfold D; ac_rfl),
    cancel _ _ _ _ _ _ ((p+y)*(p+z)*(q+x)*(q+y)*(r+x)*(r+z)) ha hf hh (by unfold D; ac_rfl)] at hdet
  linear_combination hdet

/-- Choose coordinates on the two projective lines simultaneously. The
forbidden slopes form two finite sets, since the table is finite. -/
lemma normalize {E : Type} (T : Finset E) (x y : E → ℝ²) (g : E → ℝ)
    (a b c d : ℝ² → ℝ)
    (hg : ∀ e ∈ T, g e ≠ 0)
    (h : ∀ e ∈ T, g e = a (x e) * c (y e) + b (x e) * d (y e)) :
    ∃ A B u v : ℝ² → ℝ, ∀ e ∈ T,
      g e = A (x e) * B (y e) * (u (x e) + v (y e)) := by
  obtain ⟨k,hk⟩ := Infinite.exists_notMem_finset
    ((T.image fun e => -a (x e) / b (x e)) ∪ (T.image fun e => d (y e) / c (y e)))
  let A (p : ℝ²) := a p + k * b p
  let B (q : ℝ²) := d q - k * c q
  refine ⟨A, B, fun p => b p / A p, fun q => c q / B q, ?_⟩
  intro e he
  have ha : A (x e) ≠ 0 := by
    intro hz
    unfold A at hz
    by_cases h0 : b (x e) = 0
    · have h1 : a (x e) = 0 := by simpa [h0] using hz
      exact hg e he (by rw [h e he, h0, h1]; ring)
    exact hk (mem_union_left _ (mem_image.mpr ⟨e,he,((eq_div_iff h0).mpr (by linarith)).symm⟩))
  have hb : B (y e) ≠ 0 := by
    intro hz
    unfold B at hz
    by_cases h0 : c (y e) = 0
    · have h1 : d (y e) = 0 := by simpa [h0] using hz
      exact hg e he (by rw [h e he, h0, h1]; ring)
    exact hk (mem_union_right _ (mem_image.mpr ⟨e,he,((eq_div_iff h0).mpr (by linarith)).symm⟩))
  rw [h e he]
  field_simp
  unfold A B
  ring

/-- Count singular triples of edges. If many pairs of edges already give
singular leading minors, keep those partners instead of using a third edge. -/
lemma pivot {E : Type} (T : Finset E) (ht : T.Nonempty)
    (P : E → E → Prop) (F : E → E → Finset E)
    (sub : ∀ i j, F i j ⊆ T) (δ : ℝ) (hd : 0 < δ)
    (h : δ * (T.card : ℝ)^3 ≤ ∑ i ∈ T, ∑ j ∈ T, ((F i j).card : ℝ)) :
    ∃ i ∈ T, (δ / 2 * T.card ≤ ((T.filter (P i)).card : ℝ)) ∨
      ∃ j ∈ T, ¬ P i j ∧ δ / 2 * T.card ≤ ((F i j).card : ℝ) := by
  obtain ⟨i,hi,score⟩ := average ht (f := fun i => ∑ j ∈ T, ((F i j).card : ℝ))
    (a := δ * (T.card : ℝ)^2) (by convert h using 1; ring)
  refine ⟨i,hi,?_⟩
  by_cases many : δ / 2 * T.card ≤ ((T.filter (P i)).card : ℝ)
  · exact Or.inl many
  right
  by_contra! none
  let k := δ / 2 * T.card
  have bound (j) (hj : j ∈ T) :
      ((F i j).card : ℝ) ≤ k + if P i j then (T.card : ℝ) else 0 := by
    by_cases hP : P i j
    · rw [if_pos hP]
      exact le_add_of_nonneg_of_le (by unfold k; positivity) (by exact_mod_cast card_le_card (sub i j))
    rw [if_neg hP, add_zero]
    exact (none j hj hP).le
  have hh := score.trans (sum_le_sum bound)
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at hh
  have hp : (0 : ℝ) < T.card := by exact_mod_cast ht.card_pos
  unfold k at hh
  nlinarith [mul_lt_mul_of_pos_right (lt_of_not_ge many) hp]

lemma patch (singular : H1) :
  ∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ (E : Type) (T : Finset E) (x y z : E → ℝ²) (t : E → ℝ),
    ρ * (S.card : ℝ)^2 ≤ T.card →
    (T : Set E).InjOn (fun e => line[ℝ, x e, y e]) →
    (∀ e ∈ T, x e ∈ S ∧ y e ∈ S ∧ z e ∈ S ∧
      x e ≠ y e ∧ x e ≠ z e ∧ y e ≠ z e ∧
      line[ℝ, x e, y e] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      z e = (1 - t e) • x e + t e • y e) →
    ∃ U ⊆ T, δ * (S.card : ℝ)^2 ≤ U.card ∧
      ∃ a b u v : ℝ² → ℝ, ∀ e ∈ U,
        t e / (1 - t e) = a (x e) * b (y e) * (u (x e) + v (y e)) := by
  intro ρ hp
  obtain ⟨δ,hd,N,count⟩ := singular ρ hp
  refine ⟨δ / 2 * ρ, by positivity, max 1 N, ?_⟩
  intro S hn cap E T x y z t ht inj data
  obtain ⟨G,_,values,score⟩ := count S ((le_max_right 1 N).trans hn) cap E T x y z t ht inj data
  have hs : 0 < S.card := (le_max_left 1 N).trans hn
  have hT : T.Nonempty := card_pos.mp (by
    have pos : (0 : ℝ) < T.card := lt_of_lt_of_le (by positivity) ht
    exact_mod_cast pos)
  let m := fun i j => G (x i) (y j)
  let D := fun i j => m i i * m j j - m i j * m j i
  let F := fun i j => T.filter fun k =>
    m i j ≠ 0 ∧ m j i ≠ 0 ∧ m i k ≠ 0 ∧ m k i ≠ 0 ∧ m j k ≠ 0 ∧ m k j ≠ 0 ∧
    D i j * m k k = m k i * (m j j * m i k - m i j * m j k) +
      m k j * (m i i * m j k - m j i * m i k)
  have nz (e) (he : e ∈ T) : t e / (1 - t e) ≠ 0 := by
    obtain ⟨_,_,_,_,hxz,hyz,_,ha⟩ := data e he
    apply div_ne_zero
    · intro h
      exact hxz (by simpa [h] using ha.symm)
    · intro h
      exact hyz (by simpa [(sub_eq_zero.mp h).symm] using ha.symm)
  have size : δ / 2 * ρ * (S.card : ℝ)^2 ≤ δ / 2 * T.card := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  obtain ⟨i,hi,small | ⟨j,_,big,large⟩⟩ :=
    pivot T hT (fun i j => D i j = 0) F (fun _ _ => filter_subset ..) δ hd score
  · refine ⟨T.filter (fun j => D i j = 0),filter_subset ..,size.trans small,?_⟩
    refine ⟨fun p => G p (y i), fun q => G (x i) q / m i i, fun _ => 1, fun _ => 0, ?_⟩
    intro k hk
    obtain ⟨hkt,hk'⟩ := mem_filter.mp hk
    have hne : m i i ≠ 0 := by
      change G (x i) (y i) ≠ 0
      rw [values i hi]
      exact nz i hi
    rw [← values k hkt, add_zero, mul_one, ← mul_div_assoc]
    apply (eq_div_iff hne).mpr
    change m k k * m i i = m k i * m i k
    rw [mul_comm, mul_comm (m k i)]
    exact sub_eq_zero.mp hk'
  · refine ⟨F i j, filter_subset .., size.trans large, ?_⟩
    apply normalize (F i j) x y (fun e => t e / (1 - t e))
      (fun p => G p (y i)) (fun p => G p (y j))
      (fun q => (m j j * G (x i) q - m i j * G (x j) q) / D i j)
      (fun q => (m i i * G (x j) q - m j i * G (x i) q) / D i j)
      (fun e he => nz e (mem_filter.mp he).1)
    intro k hk
    obtain ⟨hkt,_,_,_,_,_,_,eq⟩ := mem_filter.mp hk
    rw [← values k hkt, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
    exact (eq_div_iff big).mpr ((mul_comm _ _).trans eq)

set_option maxHeartbeats 800000 in
/-- The reciprocal of a scaled additive table cannot itself be scaled
additive on a complete grid with three distinct parameters on both sides. -/
lemma no_grid (u v A B w z : ℝ² → ℝ) (r s : Fin 3 → ℝ²)
    (hr : Function.Injective (u ∘ r)) (hs : Function.Injective (v ∘ s))
    (h : ∀ i j, (A (r i) * B (s j) * (w (r i) + z (s j))) *
      (u (r i) + v (s j)) = 1) : False := by
  apply cauchy_three (u (r 0)) (u (r 1)) (u (r 2)) (v (s 0)) (v (s 1)) (v (s 2))
    (hr.ne (by decide)) (hr.ne (by decide)) (hr.ne (by decide))
    (hs.ne (by decide)) (hs.ne (by decide)) (hs.ne (by decide))
    _ _ _ _ _ _ _ _ _ (h 0 0) (h 0 1) (h 0 2) (h 1 0) (h 1 1) (h 1 2)
    (h 2 0) (h 2 1) (h 2 2)
  ring

/-- Extend row and column factors off the support by arbitrary units. -/
lemma to_units {E : Type} (T : Finset E) (x y : E → ℝ²) (g : E → ℝ)
    (a b : ℝ² → ℝ) (hg : ∀ e ∈ T, g e ≠ 0) (h : ∀ e ∈ T, g e = a (x e) * b (y e)) :
    ∃ A B : ℝ² → ℝˣ, ∀ e ∈ T, g e * (B (y e) : ℝ) = A (x e) := by
  let lift (r : ℝ) : ℝˣ := if hr : r ≠ 0 then Units.mk0 r hr else 1
  refine ⟨fun p => lift (a p), fun p => (lift (b p))⁻¹, ?_⟩
  intro e he
  have hn := hg e he
  rw [h e he] at hn ⊢
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hn
  simp only [lift, dif_pos ha, dif_pos hb, Units.val_inv_eq_inv_val, Units.val_mk0]
  exact mul_inv_cancel_right₀ hb _

lemma drop_rank (grid : H2) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ (S : Finset ℝ²) (E : Type) (T : Finset E) (x y : E → ℝ²) (g : E → ℝ)
      (a b u v c d w z : ℝ² → ℝ),
    0 < S.card → ρ * (S.card : ℝ)^2 ≤ T.card →
    (∀ e ∈ T, x e ∈ S ∧ y e ∈ S) →
    (T : Set E).InjOn (fun e => (x e, y e)) →
    (∀ e ∈ T, g e = a (x e) * b (y e) * (u (x e) + v (y e))) →
    (∀ e ∈ T, g e * (c (x e) * d (y e) * (w (x e) + z (y e))) = 1) →
    ∃ U ⊆ T, δ * (S.card : ℝ)^2 ≤ U.card ∧
      ∃ A B : ℝ² → ℝˣ, ∀ e ∈ U, g e * (B (y e) : ℝ) = A (x e) := by
  obtain ⟨δ, hp, extract⟩ := grid ρ hρ
  refine ⟨δ, hp, ?_⟩
  intro S E T x y g a b u v c d w z hn ht mem inj forward backward
  have nz (e) (he : e ∈ T) : g e ≠ 0 := left_ne_zero_of_mul_eq_one (backward e he)
  rcases extract S E T x y u v hn ht mem inj with ⟨U,hu,hsize,k,colour⟩ | ⟨r,s,hr,hs,box⟩
  · refine ⟨U, hu, hsize, ?_⟩
    rcases colour with left | right
    · apply to_units U x y g a (fun p => b p * (k + v p)) (fun e he => nz e (hu he))
      intro e he
      rw [forward e (hu he), left e he, mul_assoc]
    · apply to_units U x y g (fun p => a p * (u p + k)) b (fun e he => nz e (hu he))
      intro e he
      rw [forward e (hu he), right e he, mul_right_comm]
  · exfalso
    apply no_grid u v (fun p => a p * c p) (fun p => b p * d p) w z r s hr hs
    intro i j
    obtain ⟨e,he,hx,hy⟩ := box i j
    rw [← hx, ← hy, ← backward e he, forward e he]
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/Erdos101.erdos_101.R2.H1.R1.H1.R2.H2.R1.H2.R1.lean#L49-L95 (via LTS Wiki)
lemma glue (S X Y Z : Finset ℝ²) (hXS : X ⊆ S)
    (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (A B C D : ℝ² → ℝˣ) :
    ∃ h s : ℝ² → ℝˣ, (∀ x ∈ S, s x ≠ 1) ∧
      ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, ∀ t : ℝ,
        (1-t) * (C z : ℝ) = A x → t / (1-t) * (D y : ℝ) = B x →
        (h z : ℝ) = (1-(s x : ℝ)) * (h x : ℝ) + (s x : ℝ) * (h y : ℝ) ∧
          t * (h z : ℝ) = (s x : ℝ) * (h y : ℝ) := by
  classical
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset
    (insert (0 : ℝ) (S.image fun x => (A x : ℝ) * (B x : ℝ)))
  have hk0 : k ≠ 0 := fun e => hk (by simp [e])
  let s (x : ℝ²) : ℝˣ := (A x * B x) / Units.mk0 k hk0
  have hs (x) (hx : x ∈ S) : (s x : ℝ) ≠ 1 := by
    simp only [s, Units.val_mul, Units.val_div_eq_div_val, Units.val_mk0]
    intro heq
    have he : (A x : ℝ) * (B x : ℝ) = k := (div_eq_one_iff_eq hk0).mp heq
    exact hk (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x, hx, he⟩))
  let h (x : ℝ²) : ℝˣ := if hx : x ∈ X then
      A x / Units.mk0 (1 - (s x : ℝ)) (sub_ne_zero.mpr (hs x (hXS hx)).symm)
    else if x ∈ Y then Units.mk0 k hk0 / D x else C x
  refine ⟨h, s, fun x hx he => hs x hx (by rw [he]; rfl), ?_⟩
  intro x hx y hy z hz t hc hd
  have hyx : y ∉ X := fun hy' => Finset.disjoint_left.mp hXY hy' hy
  have hzx : z ∉ X := fun hz' => Finset.disjoint_left.mp hXZ hz' hz
  have hzy : z ∉ Y := fun hz' => Finset.disjoint_left.mp hYZ hz' hz
  have ht : 1-t ≠ 0 := by
    intro he
    exact (A x).ne_zero (by rw [he, zero_mul] at hc; exact hc.symm)
  have hd' : t * (D y : ℝ) = (B x : ℝ) * (1-t) := by
    field_simp [ht] at hd
    linarith
  have hprod : t * (C z : ℝ) * (D y : ℝ) = (A x : ℝ) * (B x : ℝ) := by
    calc
      _ = (t * (D y : ℝ)) * (C z : ℝ) := by ring
      _ = (A x : ℝ) * (B x : ℝ) := by rw [hd', ← hc]; ring
  have hsecond : t * (C z : ℝ) = (s x : ℝ) * (k / (D y : ℝ)) := by
    simp only [s, Units.val_mul, Units.val_div_eq_div_val, Units.val_mk0]
    calc
      t * (C z : ℝ) = ((A x : ℝ) * (B x : ℝ)) / (D y : ℝ) :=
        (eq_div_iff (D y).ne_zero).mpr hprod
      _ = _ := by field_simp [hk0, (D y).ne_zero]
  have hfirst : (1 - (s x : ℝ)) * ((A x : ℝ) / (1 - (s x : ℝ))) = A x := by
    field_simp [sub_ne_zero.mpr (hs x (hXS hx)).symm]
  simp only [h, dif_pos hx, dif_neg hyx, dif_neg hzx, if_pos hy, if_neg hzy,
    Units.val_div_eq_div_val, Units.val_mk0]
  exact ⟨by rw [hfirst, ← hsecond, ← hc]; ring, hsecond⟩

/-- Reverse the endpoints on a dense subfamily to obtain the reciprocal
model there, then apply the Cauchy determinant obstruction. -/
lemma factor (model : H1) (grid : H2) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ (E : Type) (T : Finset E) (x y z : E → ℝ²) (t : E → ℝ),
    ρ * (S.card : ℝ)^2 ≤ T.card →
    (T : Set E).InjOn (fun e => line[ℝ, x e, y e]) →
    (∀ e ∈ T, x e ∈ S ∧ y e ∈ S ∧ z e ∈ S ∧
      x e ≠ y e ∧ x e ≠ z e ∧ y e ≠ z e ∧
      line[ℝ, x e, y e] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      z e = (1 - t e) • x e + t e • y e) →
    ∃ U ⊆ T, η * (S.card : ℝ)^2 ≤ U.card ∧
      ∃ A B : ℝ² → ℝˣ, ∀ e ∈ U, t e / (1 - t e) * (B (y e) : ℝ) = A (x e) := by
  obtain ⟨δ, hδ, N, first⟩ := patch model ρ hρ
  obtain ⟨ε, hε, M, second⟩ := patch model δ hδ
  obtain ⟨η, hη, finish⟩ := drop_rank grid ε hε
  refine ⟨η, hη, max 1 (max N M), ?_⟩
  intro S hn cap E T x y z t ht inj data
  have hn' := (le_max_right 1 (max N M)).trans hn
  obtain ⟨V,hV,hv,a,b,u,v,hf⟩ :=
    first S ((le_max_left N M).trans hn') cap E T x y z t ht inj data
  have rev (e : E) : line[ℝ, y e, x e] = line[ℝ, x e, y e] := AffineSubspace.affineSpan_pair_comm
  have ji : (V : Set E).InjOn (fun e => line[ℝ, y e, x e]) := by
    intro e he f hh eq
    apply inj (hV he) (hV hh)
    exact (rev e).symm.trans (eq.trans (rev f))
  have flipped (e : E) (he : e ∈ V) :
      y e ∈ S ∧ x e ∈ S ∧ z e ∈ S ∧ y e ≠ x e ∧ y e ≠ z e ∧ x e ≠ z e ∧
      line[ℝ, y e, x e] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      z e = (1 - (1 - t e)) • y e + (1 - t e) • x e := by
    obtain ⟨hx,hy,hz,hxy,hxz,hyz,hl,ha⟩ := data e (hV he)
    rw [rev, sub_sub_cancel, add_comm]
    exact ⟨hy,hx,hz,hxy.symm,hyz,hxz,hl,ha⟩
  obtain ⟨W,hW,hw,d,c,l,k,hb⟩ :=
    second S ((le_max_right N M).trans hn') cap E V y x z (fun e => 1 - t e) hv ji flipped
  have sub := hW.trans hV
  have hpair : (W : Set E).InjOn (fun e => (x e, y e)) := by
    intro e he f hh eq
    apply inj (sub he) (sub hh)
    exact congrArg (fun p : ℝ² × ℝ² => line[ℝ, p.1, p.2]) eq
  have hrec (e : E) (he : e ∈ W) :
      t e / (1 - t e) * (c (x e) * d (y e) * (k (x e) + l (y e))) = 1 := by
    obtain ⟨_,_,_,_,hxz,hyz,_,ha⟩ := data e (sub he)
    have h0 : t e ≠ 0 := by
      intro h
      exact hxz (by simpa [h] using ha.symm)
    have h1 : 1 - t e ≠ 0 := by
      intro h
      exact hyz (by simpa [(sub_eq_zero.mp h).symm] using ha.symm)
    have hh := hb e he
    change (1 - t e) / (1 - (1 - t e)) = _ at hh
    rw [sub_sub_cancel, mul_comm (d (y e)), add_comm (l (y e))] at hh
    rw [← hh]
    field_simp
  obtain ⟨U,hu,hsize,hAB⟩ :=
    finish S E W x y (fun e => t e / (1 - t e)) a b u v c d k l
      ((le_max_left 1 (max N M)).trans hn) hw
      (fun e he => ⟨(data e (sub he)).1, (data e (sub he)).2.1⟩)
      hpair (fun e he => hf e (hW he)) hrec
  exact ⟨U,hu.trans sub,hsize,hAB⟩

lemma rotate {x y z : ℝ²} {t : ℝ} (h : z = (1-t) • x + t • y) (ht : t ≠ 0) :
    y = (1 - (1 - t⁻¹)) • z + (1 - t⁻¹) • x := by
  rw [sub_sub_cancel, h, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ ht, one_smul,
    mul_sub, mul_one, inv_mul_cancel₀ ht]
  module

lemma invert_gain {t : ℝ} (ht : t ≠ 0) {P Q : ℝˣ}
    (h : (1 - t⁻¹) / (1 - (1 - t⁻¹)) * (Q : ℝ) = P) :
    (1 - t) * (↑(P⁻¹) : ℝ) = ↑(-(Q⁻¹)) := by
  rw [sub_sub_cancel, div_inv_eq_mul, sub_mul, one_mul, inv_mul_cancel₀ ht] at h
  simp only [Units.val_inv_eq_inv_val, Units.val_neg]
  field_simp [P.ne_zero, Q.ne_zero]
  linear_combination -h

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2.H2 := by
  intro model grid ρ hρ
  obtain ⟨δ,hδ,N,first⟩ := factor model grid ρ hρ
  obtain ⟨η,hη,M,second⟩ := factor model grid δ hδ
  refine ⟨η,hη,max N M,?_⟩
  intro S hn cap X Y Z parts T ht inj marks
  obtain ⟨hX,_,_,hXY,hXZ,hYZ⟩ := parts
  let x := fun e : S × S × S => (e.1 : ℝ²)
  let y := fun e : S × S × S => (e.2.1 : ℝ²)
  let z := fun e : S × S × S => (e.2.2 : ℝ²)
  have ne (e) (he : e ∈ T) : x e ≠ y e ∧ x e ≠ z e ∧ y e ≠ z e := by
    obtain ⟨hx,hy,hz,_⟩ := marks e he
    exact ⟨fun h => disjoint_left.mp hXY hx (show x e ∈ Y by rw [h]; exact hy),
      fun h => disjoint_left.mp hXZ hx (show x e ∈ Z by rw [h]; exact hz),
      fun h => disjoint_left.mp hYZ hy (show y e ∈ Z by rw [h]; exact hz)⟩
  have param (e : S × S × S) (he : e ∈ T) :
      ∃ t : ℝ, z e = (1-t) • x e + t • y e ∧ t ≠ 0 ∧ t ≠ 1 := by
    obtain ⟨hxy,hxz,hyz⟩ := ne e he
    exact (exists_unique_affine_ratio hxy hxz hyz (marks e he).2.2.2.2).exists
  choose! t hparam using param
  obtain ⟨V,hV,hv,B,D,hBD⟩ :=
    first S ((le_max_left N M).trans hn) cap _ T x y z t ht inj (by
      intro e he
      obtain ⟨hxy,hxz,hyz⟩ := ne e he
      exact ⟨e.1.property,e.2.1.property,e.2.2.property,hxy,hxz,hyz,
        (marks e he).2.2.2.1,(hparam e he).1⟩)
  have lineEq (e) (he : e ∈ T) : line[ℝ, z e, x e] = line[ℝ, x e, y e] :=
    line_eq_of_mem_of_ne (ne e he).1 (ne e he).2.1.symm
      (marks e he).2.2.2.2 (left_mem_affineSpan_pair ℝ _ _)
  have ji : (V : Set (S × S × S)).InjOn (fun e => line[ℝ, z e, x e]) := by
    intro e he f hf eq
    exact inj (hV he) (hV hf) ((lineEq e (hV he)).symm.trans (eq.trans (lineEq f (hV hf))))
  obtain ⟨U,hU,hu,P,Q,hPQ⟩ :=
    second S ((le_max_right N M).trans hn) cap _ V z x y (fun e => 1 - (t e)⁻¹) hv ji (by
      intro e he
      obtain ⟨hxy,hxz,hyz⟩ := ne e (hV he)
      obtain ⟨ha,h0,_⟩ := hparam e (hV he)
      rw [lineEq e (hV he)]
      exact ⟨e.2.2.property,e.1.property,e.2.1.property,hxz.symm,hyz.symm,hxy,
        (marks e (hV he)).2.2.2.1,rotate ha h0⟩)
  obtain ⟨h,s,hs,combine⟩ :=
    glue S X Y Z hX hXY hXZ hYZ (fun p => -((Q p)⁻¹)) B (fun p => (P p)⁻¹) D
  refine ⟨U,hU.trans hV,hu,h,s,hs,?_⟩
  intro e he r hr
  have heT := hV (hU he)
  obtain ⟨hx,hy,hz,_,hl⟩ := marks e heT
  obtain ⟨hxy,hxz,hyz⟩ := ne e heT
  have hr' : z e = (1-r) • x e + r • y e := hr
  have hr0 : r ≠ 0 := fun eq => hxz (by simpa [eq] using hr'.symm)
  have hr1 : r ≠ 1 := fun eq => hyz (by simpa [eq] using hr'.symm)
  have eq : r = t e :=
    (exists_unique_affine_ratio hxy hxz hyz hl).unique ⟨hr',hr0,hr1⟩ (hparam e heT)
  subst r
  exact combine _ hx _ hy _ hz (t e) (invert_gain (hparam e heT).2.1 (hPQ e he)) (hBD e (hU he))

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R4
