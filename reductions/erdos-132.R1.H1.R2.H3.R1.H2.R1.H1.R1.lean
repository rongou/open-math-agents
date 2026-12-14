import OMAReductions.R_erdos_132_R1_H1_R2_H3_R1_H2_R1

/-!
# Eight points: delete a point, name the seven, rule out the extension

Eight points with three or four distances and at most one rare distance. Two cases.
- Three distances: pick a pair for each distance and delete a point outside these six; the other
  seven keep all three distances, and the deleted point is at one of them from each of the seven.
- Four distances: three distances each occur at least nine times, so the fourth occurs once, at a
  single pair {p, q}. Deleting p leaves seven points with the other three distances only, and p is
  at one of those distances from each of the seven except q.
So in both cases a seven-point set with at most three distances gets a further point whose distances
to all but at most one of the seven are already distances of the seven. The seven points are a
regular heptagon or a regular hexagon with its centre (Erdős–Fishburn 1996, Shinohara 2004): H1 for
seven points in convex position, H2 otherwise. For the heptagon, no outside point works
(odd regular polygon lemma, proved below). H3 says the same for the hexagon with its centre.
-/

-- Reduction erdos-132.R1.H1.R2.H3.R1.H2.R1.H1.R1 of step erdos-132.R1.H1.R2.H3.R1.H2.R1.H1
-- The namespace Erdos132Axis8 is copied from the merged reduction erdos-132.R1.H1.R1.H3.R2
-- (@braklouis), up to and including regular_polygon_metric.

namespace Erdos132Axis8

private lemma chord (z : ℂ) (h : Complex.normSq z = 1) :
    Complex.normSq (1-z) = 2-2*z.re := by
  simp [Complex.normSq_sub, h]
  ring

lemma axial_distance (t : ℝ) (z : ℂ) (h : Complex.normSq z = 1) :
    Complex.normSq ((t:ℂ)-z) = (1-t)^2 + t*Complex.normSq (1-z) := by
  rw [chord z h, Complex.normSq_sub, h]
  simp [Complex.normSq_apply, Complex.mul_re]
  ring

private lemma norm_one {n : ℕ} (hn : Odd n) {z : ℂ} (hz : z^n = 1) : Complex.normSq z = 1 := by
  rw [Complex.normSq_eq_norm_sq, Complex.norm_eq_one_of_pow_eq_one hz (by rintro rfl; norm_num at hn)]
  norm_num

lemma odd_chords_not_complementary {n : ℕ} (hn : Odd n) {z w : ℂ}
    (hz : z^n = 1) (hw : w^n = 1) : Complex.normSq (1-z) + Complex.normSq (1-w) ≠ 4 := by
  rw [chord z (norm_one hn hz), chord w (norm_one hn hw)]
  intro h
  have hre : z.re = -w.re := by linarith
  have hzi := norm_one hn hz
  have hwi := norm_one hn hw
  rw [Complex.normSq_apply, hre] at hzi
  rw [Complex.normSq_apply] at hwi
  have hi : (z.im-w.im)*(z.im+w.im) = 0 := by nlinarith only [hzi,hwi]
  rcases mul_eq_zero.mp hi with hi|hi
  · have he : z = - (starRingEnd ℂ w) := Complex.ext (by simpa using hre) (by simp; linarith)
    rw [he, hn.neg_pow, ← map_pow, hw, map_one] at hz
    norm_num at hz
  · have he : z = -w := Complex.ext (by simpa using hre) (by simp; linarith)
    rw [he, hn.neg_pow, hw] at hz
    norm_num at hz

lemma axial_slope {S : Finset ℝ} {a b t : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hab : a < b)
    (ht : t ≠ 0) (closed : ∀ d ∈ S, (1-t)^2+t*d ∈ S) : t = 1 ∨ t = -1 := by
  let f (d : ℝ) := (1-t)^2+t*d
  have inj : Function.Injective f := fun x y h => mul_left_cancel₀ ht (add_left_cancel h)
  let g (d : S) : S := ⟨f d, closed d d.property⟩
  have onto := Finite.surjective_of_injective (f := g) (fun x y h => Subtype.ext (inj (congrArg Subtype.val h)))
  let m := S.min' ⟨a,ha⟩
  let M := S.max' ⟨a,ha⟩
  have hm : m ∈ S := S.min'_mem _
  have hM : M ∈ S := S.max'_mem _
  have gap : m < M := (S.min'_le a ha).trans_lt (hab.trans_le (S.le_max' b hb))
  obtain ⟨i,hi⟩ := onto ⟨m,hm⟩
  obtain ⟨j,hj⟩ := onto ⟨M,hM⟩
  have ei : f i = m := congrArg Subtype.val hi
  have ej : f j = M := congrArg Subtype.val hj
  have low (x) (hx : x ∈ S) : m ≤ x := S.min'_le x hx
  have high (x) (hx : x ∈ S) : x ≤ M := S.le_max' x hx
  rcases lt_or_gt_of_ne ht with neg | pos
  · have anti : Antitone f := fun x y h => add_le_add_right (mul_le_mul_of_nonpos_left h neg.le) _
    have h1 : f m = M := le_antisymm (high _ (closed _ hm)) (ej ▸ anti (low _ j.property))
    have h2 : f M = m := le_antisymm (ei ▸ anti (high _ i.property)) (low _ (closed _ hM))
    right
    have h : (t+1)*(M-m) = 0 := by dsimp [f] at h1 h2; linarith only [h1,h2]
    linarith [((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr gap.ne'))]
  · have mono : Monotone f := fun x y h => add_le_add_right (mul_le_mul_of_nonneg_left h pos.le) _
    have h1 : f m = m := le_antisymm ((mono (low _ i.property)).trans_eq ei) (low _ (closed _ hm))
    have h2 : f M = M := le_antisymm (high _ (closed _ hM)) (ej.symm.trans_le (mono (high _ j.property)))
    left
    have h : (t-1)*(M-m) = 0 := by dsimp [f] at h1 h2; linarith only [h1,h2]
    linarith [((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr gap.ne'))]

lemma odd_chord_ne_one {n : ℕ} (hn : Odd n) {z : ℂ} (hz : z^n = 1) :
    Complex.normSq (1-z) ≠ 1 := by
  intro he
  have h := norm_one hn hz
  rw [chord z h] at he
  have hr : z.re = 1/2 := by linarith
  rw [Complex.normSq_apply, hr] at h
  have hq : z*z-z+1 = 0 := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hr] <;> linarith
  have hc : z^3 = -1 := by linear_combination (z+1)*hq
  have e : (z^3)^n = (z^n)^3 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [hc, hn.neg_one_pow, hz, one_pow] at e
  norm_num at e

/-- An axial point other than the vertex fails at a chord class, hence at both reflected vertices. -/
theorem axial_new_class {n : ℕ} (hn : Odd n) {S : Finset ℝ} {a b t : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a < b)
    (roots : ∀ d ∈ S, ∃ z : ℂ, z^n = 1 ∧ d = Complex.normSq (1-z))
    (ht : t ≠ 1) : ∃ d ∈ S, (1-t)^2+t*d ∉ S := by
  by_contra! closed
  have inS := closed a ha
  rcases roots a ha with ⟨z,hz,rfl⟩
  rcases roots _ inS with ⟨w,hw,he⟩
  by_cases ht0 : t = 0
  · subst t
    exact odd_chord_ne_one hn hw (by simpa using he.symm)
  · have hneg := (axial_slope ha hb hab ht0 closed).resolve_left ht
    rw [hneg] at he
    exact odd_chords_not_complementary hn hz hw (by linarith)

theorem axial_new_vertices {n : ℕ} (hn : Odd n) {S : Finset ℝ} {a b t : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a < b)
    (roots : ∀ d ∈ S, ∃ z : ℂ, z^n = 1 ∧ z ≠ 1 ∧ d = Complex.normSq (1-z))
    (ht : t ≠ 1) {v : ℂ} (hv : v^n = 1) :
    ∃ p q : ℂ, p^n = 1 ∧ q^n = 1 ∧ p ≠ q ∧
      Complex.normSq ((t:ℂ)*v-p) ∉ S ∧ Complex.normSq ((t:ℂ)*v-q) ∉ S := by
  obtain ⟨d,hd,hnew⟩ := axial_new_class hn ha hb hab (fun d h => by
    obtain ⟨z,hz,_,he⟩ := roots d h; exact ⟨z,hz,he⟩) ht
  obtain ⟨z,hz,hz1,rfl⟩ := roots d hd
  have hz' : (starRingEnd ℂ z)^n = 1 := by rw [← map_pow, hz, map_one]
  have ne : z ≠ starRingEnd ℂ z := by
    intro he
    have hh := Complex.mul_conj z
    rw [← he, norm_one hn hz, Complex.ofReal_one] at hh
    have hp : (z-1)*(z+1) = 0 := by linear_combination hh
    rcases mul_eq_zero.mp hp with h|h
    · exact hz1 (sub_eq_zero.mp h)
    · have he' : z = -1 := eq_neg_of_add_eq_zero_left h
      rw [he', hn.neg_one_pow] at hz
      norm_num at hz
  have vn : v ≠ 0 := fun h => by rw [h, zero_pow (by rintro rfl; norm_num at hn : n ≠ 0)] at hv; exact zero_ne_one hv
  have rot (w : ℂ) : Complex.normSq ((t:ℂ)*v-w*v) = Complex.normSq ((t:ℂ)-w) := by
    rw [← sub_mul, Complex.normSq_mul, norm_one hn hv, mul_one]
  refine ⟨z*v, (starRingEnd ℂ z)*v, by rw [mul_pow,hz,hv,one_mul],
    by rw [mul_pow,hz',hv,one_mul], fun h => ne (mul_right_cancel₀ vn h), ?_, ?_⟩
  · simpa only [rot, axial_distance t z (norm_one hn hz)] using hnew
  · rw [rot, axial_distance t _ (norm_one hn hz'), chord _ (norm_one hn hz'), Complex.conj_re]
    rwa [chord _ (norm_one hn hz)] at hnew

lemma equal_dist_on_axis {n : ℕ} (hn : Odd n) {x u v : ℂ} (hu : u^n = 1) (hv : v^n = 1)
    (hne : u ≠ v) (he : Complex.normSq (x-u) = Complex.normSq (x-v)) :
    ∃ a : ℂ, a^n = 1 ∧ ∃ t : ℝ, x = (t:ℂ)*a := by
  have unit (z : ℂ) (hz : z^n = 1) : z*(starRingEnd ℂ z) = 1 := by
    rw [Complex.mul_conj, norm_one hn hz, Complex.ofReal_one]
  rw [Complex.normSq_sub, Complex.normSq_sub, norm_one hn hu, norm_one hn hv] at he
  have hre : (x*(starRingEnd ℂ u)).re = (x*(starRingEnd ℂ v)).re := by linarith
  have heq := congrArg (fun s : ℝ => ((2*s:ℝ):ℂ)) hre
  change ((2*(x*(starRingEnd ℂ u)).re:ℝ):ℂ) = ((2*(x*(starRingEnd ℂ v)).re:ℝ):ℂ) at heq
  rw [← Complex.add_conj, ← Complex.add_conj] at heq
  simp only [map_mul, starRingEnd_self_apply] at heq
  have hp : (v-u)*(x-u*v*(starRingEnd ℂ x)) = 0 := by
    linear_combination u*v*heq - x*v*unit u hu + x*u*unit v hv
  have hx := (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hne.symm)
  obtain ⟨k,hk⟩ := hn
  let a := (u*v)^(k+1)
  have han : a^n = 1 := by dsimp [a]; rw [← pow_mul, Nat.mul_comm, pow_mul, mul_pow, hu, hv, one_mul, one_pow]
  have ha2 : a*a = u*v := by
    dsimp [a]; rw [← pow_add, show k+1+(k+1) = n+1 by omega, pow_succ, mul_pow, hu, hv, one_mul, one_mul]
  have hxa : x = a*a*(starRingEnd ℂ x) := by rw [ha2]; exact sub_eq_zero.mp hx
  have hreal : starRingEnd ℂ (x*(starRingEnd ℂ a)) = x*(starRingEnd ℂ a) := by
    simp only [map_mul, starRingEnd_self_apply]
    linear_combination -(starRingEnd ℂ a)*hxa - a*(starRingEnd ℂ x)*unit a han
  obtain ⟨t,ht⟩ := Complex.conj_eq_iff_real.mp hreal
  refine ⟨a,han,t,?_⟩
  rw [← ht]
  linear_combination -x*unit a han

open scoped Classical in
/-- Odd polygon in complex unit-circle coordinates; the spectrum consists of squared chords. -/
theorem odd_polygon_new {n : ℕ} (hn : Odd n) (C : Finset ℂ)
    (hC : ∀ z : ℂ, z ∈ C ↔ z^n = 1) (x : ℂ) (hx : x ∉ C)
    (S : Finset ℝ) (roots : ∀ d ∈ S, ∃ z : ℂ, z^n = 1 ∧ z ≠ 1 ∧ d = Complex.normSq (1-z))
    (hS : 1 < S.card) (size : S.card+2 ≤ C.card) :
    2 ≤ (C.filter (fun v => Complex.normSq (x-v) ∉ S)).card := by
  classical
  let f (z : ℂ) := Complex.normSq (x-z)
  by_cases hi : (C : Set ℂ).InjOn f
  · have hle := Finset.card_le_card_of_injOn (s := C.filter (fun v => f v ∈ S)) (t := S) f
      (fun _ hv => (Finset.mem_filter.mp hv).2)
      (fun _ hu _ hv => hi (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1)
    have hsum := Finset.card_filter_add_card_filter_not (s := C) (fun v => f v ∈ S)
    change 2 ≤ (C.filter (fun v => f v ∉ S)).card
    omega
  · simp only [Set.InjOn, SetLike.mem_coe, not_forall] at hi
    obtain ⟨u,hu,v,hv,he,hne⟩ := hi
    obtain ⟨c,hc,t,ht⟩ := equal_dist_on_axis hn ((hC u).mp hu) ((hC v).mp hv) hne he
    have ht1 : t ≠ 1 := by rintro rfl; apply hx; simpa [ht] using (hC c).mpr hc
    obtain ⟨a,b,ha,hb,hab⟩ := Finset.one_lt_card_iff.mp hS
    have ex : ∃ a ∈ S, ∃ b ∈ S, a < b := by
      rcases lt_or_gt_of_ne hab with h|h
      · exact ⟨a,ha,b,hb,h⟩
      · exact ⟨b,hb,a,ha,h⟩
    obtain ⟨l,hl,r,hr,hlr⟩ := ex
    obtain ⟨p,q,hp,hq,hpq,hpn,hqn⟩ := axial_new_vertices hn hl hr hlr roots ht1 hc
    apply Finset.one_lt_card_iff.mpr
    rw [ht]
    exact ⟨p,q,Finset.mem_filter.mpr ⟨(hC p).mpr hp,hpn⟩,Finset.mem_filter.mpr ⟨(hC q).mpr hq,hqn⟩,hpq⟩

open scoped Classical in
/-- The odd regular polygon case, in the metric wording of H3. -/
theorem regular_polygon_metric {n : ℕ} (hn : Odd n) (C : Finset ℂ)
    (hC : ∀ z : ℂ, z ∈ C ↔ z^n = 1) (hc : 4 ≤ C.card)
    (hD : (C.offDiag.image (fun p => dist p.1 p.2)).card ≤ C.card/2)
    (x : ℂ) (hx : x ∉ C) :
    2 ≤ (C.filter (fun z => dist x z ∉ C.offDiag.image (fun p => dist p.1 p.2))).card := by
  classical
  let D := C.offDiag.image (fun p => dist p.1 p.2)
  let S := D.image (fun r => r^2)
  have ds (u v : ℂ) : (dist u v)^2 = Complex.normSq (u-v) := by
    rw [dist_eq_norm, Complex.normSq_eq_norm_sq]
  have mem (u v : ℂ) (hu : u ∈ C) (hv : v ∈ C) (hne : u ≠ v) : Complex.normSq (u-v) ∈ S := by
    apply Finset.mem_image.mpr
    exact ⟨_, Finset.mem_image.mpr ⟨(u,v),Finset.mem_offDiag.mpr ⟨hu,hv,hne⟩,rfl⟩,ds u v⟩
  have h1 : (1:ℂ) ∈ C := (hC 1).mpr (one_pow _)
  have hs : 1 < S.card := by
    by_contra! hsmall
    obtain ⟨u,hu,hu1⟩ : ∃ u ∈ C, u ≠ (1:ℂ) := by
      by_contra! h
      have sub : C ⊆ {1} := fun z hz => Finset.mem_singleton.mpr (h z hz)
      have := Finset.card_le_card sub
      simp at this
      omega
    have sub : C ⊆ {1,u,starRingEnd ℂ u} := by
      intro z hz
      by_cases hz1 : z = 1
      · simp [hz1]
      have he := Finset.card_le_one.mp hsmall _ (mem 1 z h1 hz (Ne.symm hz1)) _ (mem 1 u h1 hu (Ne.symm hu1))
      have zu := norm_one hn ((hC z).mp hz)
      have uu := norm_one hn ((hC u).mp hu)
      rw [chord z zu, chord u uu] at he
      have hre : z.re = u.re := by linarith
      rw [Complex.normSq_apply,hre] at zu
      rw [Complex.normSq_apply] at uu
      have hip : (z.im-u.im)*(z.im+u.im) = 0 := by nlinarith only [zu,uu]
      rcases mul_eq_zero.mp hip with h|h
      · simp [Complex.ext hre (sub_eq_zero.mp h)]
      · have hconj : z = starRingEnd ℂ u := Complex.ext hre (by simp; linarith)
        simp [hconj]
    have hle := (Finset.card_le_card sub).trans Finset.card_le_three
    omega
  have roots (d : ℝ) (hd : d ∈ S) : ∃ z : ℂ, z^n = 1 ∧ z ≠ 1 ∧ d = Complex.normSq (1-z) := by
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨⟨u,v⟩,hp,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hu,hv,hne⟩ := Finset.mem_offDiag.mp hp
    have hun := (hC u).mp hu
    have hvn := (hC v).mp hv
    have un : u ≠ 0 := by rintro rfl; rw [zero_pow (by rintro rfl; norm_num at hn : n ≠ 0)] at hun; exact zero_ne_one hun
    refine ⟨v/u, by rw [div_pow,hvn,hun,div_one], fun h => hne ((div_eq_one_iff_eq un).mp h).symm, ?_⟩
    rw [ds, show 1-v/u = (u-v)/u by field_simp, Complex.normSq_div, norm_one hn hun, div_one]
  have hsize : S.card+2 ≤ C.card := by
    have hle : S.card ≤ D.card := Finset.card_image_le
    change D.card ≤ C.card/2 at hD
    omega
  have h := odd_polygon_new hn C hC x hx S roots hs hsize
  refine h.trans (Finset.card_le_card ?_)
  intro z hz
  obtain ⟨hz,hnew⟩ := Finset.mem_filter.mp hz
  refine Finset.mem_filter.mpr ⟨hz,fun hdist => hnew ?_⟩
  exact Finset.mem_image.mpr ⟨_,hdist,ds x z⟩

end Erdos132Axis8

namespace OMA.R_erdos_132_R1_H1_R2_H3_R1_H2_R1_H1_R1

open Finset
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

/-- Seven points in convex position with at most three distances form a regular heptagon. -/
def H1 : Prop :=
  ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), A.card = 7 →
    (A.offDiag.image (fun p => dist p.1 p.2)).card ≤ 3 →
    (∀ a ∈ A, a ∉ convexHull ℝ (↑(A.erase a) : Set (EuclideanSpace ℝ (Fin 2)))) →
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℂ) (r : ℝ), Function.Injective f ∧
      (∀ u v, dist (f u) (f v) = r * dist u v) ∧ ∀ z : ℂ, z ∈ A.image f ↔ z ^ 7 = 1

/-- Seven points not in convex position with at most three distances form a regular hexagon
with its centre. -/
def H2 : Prop :=
  ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), A.card = 7 →
    (A.offDiag.image (fun p => dist p.1 p.2)).card ≤ 3 →
    ¬ (∀ a ∈ A, a ∉ convexHull ℝ (↑(A.erase a) : Set (EuclideanSpace ℝ (Fin 2)))) →
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℂ) (r : ℝ), Function.Injective f ∧
      (∀ u v, dist (f u) (f v) = r * dist u v) ∧ ∀ z : ℂ, z ∈ A.image f ↔ z = 0 ∨ z ^ 6 = 1

/-- Every point outside the regular hexagon with its centre is at a new distance from at least
two of its seven points. -/
def H3 : Prop :=
  ∀ T : Finset ℂ, (∀ z : ℂ, z ∈ T ↔ z = 0 ∨ z ^ 6 = 1) → ∀ y ∉ T,
    2 ≤ (T.filter (fun z => dist y z ∉ T.offDiag.image (fun p => dist p.1 p.2))).card

/-- The distances of an image under a similarity are the scaled distances. -/
theorem spec_image {E F : Type*} [MetricSpace E] [MetricSpace F] (C : Finset E) (f : E → F)
    (inj : Function.Injective f) {r : ℝ} (scale : ∀ u v, dist (f u) (f v) = r * dist u v) :
    (C.image f).offDiag.image (fun p => dist p.1 p.2) =
      (C.offDiag.image (fun p => dist p.1 p.2)).image (fun d => r * d) := by
  classical
  ext d
  constructor
  · intro hd
    obtain ⟨⟨u,v⟩,hp,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hu,hv,hne⟩ := Finset.mem_offDiag.mp hp
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image.mpr ⟨dist a b, Finset.mem_image.mpr ⟨(a,b),
      Finset.mem_offDiag.mpr ⟨ha,hb,fun h => hne (congrArg f h)⟩,rfl⟩,(scale a b).symm⟩
  · intro hd
    obtain ⟨_,hd',rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := Finset.mem_image.mp hd'
    obtain ⟨ha,hb,hne⟩ := Finset.mem_offDiag.mp hp
    exact Finset.mem_image.mpr ⟨(f a,f b),Finset.mem_offDiag.mpr
      ⟨Finset.mem_image_of_mem f ha,Finset.mem_image_of_mem f hb,fun h => hne (inj h)⟩,scale a b⟩

/-- Pull the two-new-distances property back through a similarity. -/
theorem transfer {E : Type*} [MetricSpace E] (C : Finset E) (f : E → ℂ)
    (inj : Function.Injective f) {r : ℝ} (scale : ∀ u v, dist (f u) (f v) = r * dist u v)
    (hT : ∀ y ∉ C.image f, 2 ≤ ((C.image f).filter
      (fun z => dist y z ∉ (C.image f).offDiag.image (fun p => dist p.1 p.2))).card)
    (x : E) (hx : x ∉ C) :
    2 ≤ (C.filter (fun z => dist x z ∉ C.offDiag.image (fun p => dist p.1 p.2))).card := by
  classical
  have spec := spec_image C f inj scale
  have outside : f x ∉ C.image f := by simpa [inj.eq_iff] using hx
  have bound := hT (f x) outside
  have sub : (C.image f).filter (fun z => dist (f x) z ∉
      (C.image f).offDiag.image (fun p => dist p.1 p.2)) ⊆
      (C.filter (fun z => dist x z ∉ C.offDiag.image (fun p => dist p.1 p.2))).image f := by
    intro z hz
    obtain ⟨hz,hnew⟩ := Finset.mem_filter.mp hz
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
    refine Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ha,fun h => hnew ?_⟩)
    rw [spec,scale]; exact Finset.mem_image_of_mem _ h
  exact bound.trans ((Finset.card_le_card sub).trans Finset.card_image_le)

/-- Seven points with at most three distances and a further point: at least two of the seven are
at a distance that the seven do not have. -/
theorem two_new (h1 : H1) (h2 : H2) (h3 : H3) (C : Finset (EuclideanSpace ℝ (Fin 2)))
    (hC : C.card = 7) (hD : (C.offDiag.image (fun p => dist p.1 p.2)).card ≤ 3)
    (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∉ C) :
    2 ≤ (C.filter (fun z => dist x z ∉ C.offDiag.image (fun p => dist p.1 p.2))).card := by
  by_cases hconv : ∀ a ∈ C, a ∉ convexHull ℝ (↑(C.erase a) : Set (EuclideanSpace ℝ (Fin 2)))
  · obtain ⟨f, r, inj, scale, reg⟩ := h1 C hC hD hconv
    refine transfer C f inj scale ?_ x hx
    intro y hy
    have cT : (C.image f).card = 7 := by rw [card_image_of_injective _ inj, hC]
    have cU : ((C.image f).offDiag.image (fun p => dist p.1 p.2)).card ≤ (C.image f).card / 2 := by
      rw [spec_image C f inj scale, cT]
      exact card_image_le.trans hD
    exact Erdos132Axis8.regular_polygon_metric (n := 7) ⟨3, by norm_num⟩ (C.image f) reg
      (by rw [cT]; norm_num) cU y hy
  · obtain ⟨f, r, inj, scale, hex⟩ := h2 C hC hD hconv
    exact transfer C f inj scale (h3 (C.image f) hex) x hx

theorem main : H1 → H2 → H3 → OMA.R_erdos_132_R1_H1_R2_H3_R1_H2_R1.H1 := by
  intro h1 h2 h3 A h8 hlo hhi
  by_contra hlt
  push Not at hlt
  set D := A.offDiag.image (fun p => dist p.1 p.2) with hD
  have wit : ∀ d ∈ D, ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ dist u v = d := by
    intro d hd
    obtain ⟨⟨u, v⟩, hp, rfl⟩ := mem_image.mp hd
    obtain ⟨hu, hv, hne⟩ := mem_offDiag.mp hp
    exact ⟨u, hu, v, hv, hne, rfl⟩
  have memD : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → dist u v ∈ D := fun u hu v hv h =>
    mem_image.mpr ⟨(u, v), mem_offDiag.mpr ⟨hu, hv, h⟩, rfl⟩
  rcases (show D.card = 3 ∨ D.card = 4 by omega) with h3D | h4D
  · -- three distances: delete a point outside one witness pair per distance
    choose! w1 hw1 w2 hw2 hne hdist using wit
    have hW : (D.biUnion (fun d => ({w1 d, w2 d} : Finset (EuclideanSpace ℝ (Fin 2))))).card ≤ 6 := by
      calc (D.biUnion (fun d => ({w1 d, w2 d} : Finset (EuclideanSpace ℝ (Fin 2))))).card
          ≤ ∑ d ∈ D, ({w1 d, w2 d} : Finset (EuclideanSpace ℝ (Fin 2))).card := card_biUnion_le
        _ ≤ ∑ _d ∈ D, 2 := sum_le_sum (fun d _ => card_le_two)
        _ = 6 := by simp [h3D]
    obtain ⟨x, hxA, hxW⟩ : ∃ x ∈ A,
        x ∉ D.biUnion (fun d => ({w1 d, w2 d} : Finset (EuclideanSpace ℝ (Fin 2)))) := by
      by_contra! h
      have := card_le_card (show A ⊆ _ from h)
      omega
    have hC : (A.erase x).card = 7 := by rw [card_erase_of_mem hxA, h8]
    have specC : (A.erase x).offDiag.image (fun p => dist p.1 p.2) = D := by
      apply Subset.antisymm
      · intro d hd
        obtain ⟨⟨u, v⟩, hp, rfl⟩ := mem_image.mp hd
        obtain ⟨hu, hv, huv⟩ := mem_offDiag.mp hp
        exact memD u (mem_erase.mp hu).2 v (mem_erase.mp hv).2 huv
      · intro d hd
        have hx1 : w1 d ≠ x := fun e => hxW (mem_biUnion.mpr ⟨d, hd, by simp [e]⟩)
        have hx2 : w2 d ≠ x := fun e => hxW (mem_biUnion.mpr ⟨d, hd, by simp [e]⟩)
        exact mem_image.mpr ⟨(w1 d, w2 d), mem_offDiag.mpr ⟨mem_erase.mpr ⟨hx1, hw1 d hd⟩,
          mem_erase.mpr ⟨hx2, hw2 d hd⟩, hne d hd⟩, hdist d hd⟩
    have key := two_new h1 h2 h3 (A.erase x) hC (by rw [specC]; omega) x (notMem_erase x A)
    have empty : (A.erase x).filter (fun z => dist x z ∉
        (A.erase x).offDiag.image (fun p => dist p.1 p.2)) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro z hz
      rw [specC]
      obtain ⟨hzx, hzA⟩ := mem_erase.mp hz
      exact not_not.mpr (memD x hxA z hzA (Ne.symm hzx))
    rw [empty] at key
    simp at key
  · -- four distances: the rare one occurs at a single pair
    have total : ∑ d ∈ D, (A.offDiag.filter (fun p => dist p.1 p.2 = d)).card = 56 := by
      have h := card_eq_sum_card_fiberwise
        (f := fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => dist p.1 p.2)
        (s := A.offDiag) (t := D) (fun p hp => mem_image_of_mem _ hp)
      rw [offDiag_card, h8] at h
      omega
    have big : ∀ d ∈ D, d ∉ rareDistances A →
        18 ≤ (A.offDiag.filter (fun p => dist p.1 p.2 = d)).card := by
      intro d hd hr
      have h1 := OMA.R_erdos_132_R1_H1_R2_H3_R1.one_le_pairMultiplicity hd
      have : ¬ pairMultiplicity A d ≤ A.card := fun h => hr (mem_filter.mpr ⟨hd, h1, h⟩)
      unfold pairMultiplicity at this
      rw [h8] at this
      omega
    have hF : (D.filter (fun d => d ∈ rareDistances A)).card ≤ 1 :=
      (card_le_card (fun d hd => (mem_filter.mp hd).2)).trans (by omega)
    have split := sum_filter_add_sum_filter_not D (fun d => d ∈ rareDistances A)
      (fun d => (A.offDiag.filter (fun p => dist p.1 p.2 = d)).card)
    have cardsplit := card_filter_add_card_filter_not (s := D)
      (fun d => d ∈ rareDistances A)
    have sumN : 18 * (D.filter (fun d => d ∉ rareDistances A)).card ≤
        ∑ d ∈ D.filter (fun d => d ∉ rareDistances A),
          (A.offDiag.filter (fun p => dist p.1 p.2 = d)).card := by
      calc 18 * (D.filter (fun d => d ∉ rareDistances A)).card
          = ∑ _d ∈ D.filter (fun d => d ∉ rareDistances A), 18 := by simp [mul_comm]
        _ ≤ _ := sum_le_sum (fun d hd => big d (mem_filter.mp hd).1 (mem_filter.mp hd).2)
    obtain ⟨r, hrF⟩ : ∃ r, D.filter (fun d => d ∈ rareDistances A) = {r} :=
      card_eq_one.mp (by omega)
    have hrD : r ∈ D := (mem_filter.mp (hrF ▸ mem_singleton_self r)).1
    have cr : (A.offDiag.filter (fun p => dist p.1 p.2 = r)).card ≤ 2 := by
      have : ∑ d ∈ D.filter (fun d => d ∈ rareDistances A),
          (A.offDiag.filter (fun p => dist p.1 p.2 = d)).card =
          (A.offDiag.filter (fun p => dist p.1 p.2 = r)).card := by rw [hrF, sum_singleton]
      omega
    obtain ⟨p, hp, q, hq, hpq, hdpq⟩ := wit r hrD
    have uniq : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → dist u v = r → (u = p ∧ v = q) ∨ (u = q ∧ v = p) := by
      intro u hu v hv huv he
      by_contra hcon
      have m1 : (p, q) ∈ A.offDiag.filter (fun z => dist z.1 z.2 = r) :=
        mem_filter.mpr ⟨mem_offDiag.mpr ⟨hp, hq, hpq⟩, hdpq⟩
      have m2 : (q, p) ∈ A.offDiag.filter (fun z => dist z.1 z.2 = r) :=
        mem_filter.mpr ⟨mem_offDiag.mpr ⟨hq, hp, Ne.symm hpq⟩, (dist_comm q p).trans hdpq⟩
      have m3 : (u, v) ∈ A.offDiag.filter (fun z => dist z.1 z.2 = r) :=
        mem_filter.mpr ⟨mem_offDiag.mpr ⟨hu, hv, huv⟩, he⟩
      have : 2 < (A.offDiag.filter (fun z => dist z.1 z.2 = r)).card :=
        two_lt_card.mpr ⟨(p, q), m1, (q, p), m2, (u, v), m3,
          fun h => hpq (congrArg Prod.fst h),
          fun h => hcon (Or.inl ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩),
          fun h => hcon (Or.inr ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩)⟩
      omega
    have hC : (A.erase p).card = 7 := by rw [card_erase_of_mem hp, h8]
    have specsub : (A.erase p).offDiag.image (fun p => dist p.1 p.2) ⊆ D.erase r := by
      intro d hd
      obtain ⟨⟨u, v⟩, hm, rfl⟩ := mem_image.mp hd
      obtain ⟨hu, hv, huv⟩ := mem_offDiag.mp hm
      refine mem_erase.mpr ⟨fun he => ?_, memD u (mem_erase.mp hu).2 v (mem_erase.mp hv).2 huv⟩
      rcases uniq u (mem_erase.mp hu).2 v (mem_erase.mp hv).2 huv he with ⟨h, _⟩ | ⟨_, h⟩
      · exact (mem_erase.mp hu).1 h
      · exact (mem_erase.mp hv).1 h
    have hDC : ((A.erase p).offDiag.image (fun p => dist p.1 p.2)).card ≤ 3 :=
      (card_le_card specsub).trans (by rw [card_erase_of_mem hrD]; omega)
    have key := two_new h1 h2 h3 (A.erase p) hC hDC p (notMem_erase p A)
    have small : (A.erase p).filter (fun z => dist p z ∉
        (A.erase p).offDiag.image (fun p => dist p.1 p.2)) ⊆ {q} := by
      intro z hz
      obtain ⟨hzC, hnew⟩ := mem_filter.mp hz
      obtain ⟨hzp, hzA⟩ := mem_erase.mp hzC
      rw [mem_singleton]
      by_contra hzq
      apply hnew
      have hd := memD p hp z hzA (Ne.symm hzp)
      have hdr : dist p z ≠ r := fun he => by
        rcases uniq p hp z hzA (Ne.symm hzp) he with ⟨_, h⟩ | ⟨h, _⟩
        · exact hzq h
        · exact hpq h
      have hbig := big _ hd (fun hr => hdr (by
        have hmem : dist p z ∈ D.filter (fun d => d ∈ rareDistances A) := mem_filter.mpr ⟨hd, hr⟩
        rw [hrF] at hmem
        exact mem_singleton.mp hmem))
      have cover : A.offDiag.filter (fun w => dist w.1 w.2 = dist p z) ⊆
          ((A.erase p).offDiag.filter (fun w => dist w.1 w.2 = dist p z)) ∪
            (({p} : Finset (EuclideanSpace ℝ (Fin 2))) ×ˢ A ∪ A ×ˢ {p}) := by
        rintro ⟨u, v⟩ h
        obtain ⟨hm, he⟩ := mem_filter.mp h
        obtain ⟨hu, hv, huv⟩ := mem_offDiag.mp hm
        by_cases hup : u = p
        · exact mem_union_right _ (mem_union_left _ (mem_product.mpr ⟨by simp [hup], hv⟩))
        by_cases hvp : v = p
        · exact mem_union_right _ (mem_union_right _ (mem_product.mpr ⟨hu, by simp [hvp]⟩))
        exact mem_union_left _ (mem_filter.mpr
          ⟨mem_offDiag.mpr ⟨mem_erase.mpr ⟨hup, hu⟩, mem_erase.mpr ⟨hvp, hv⟩, huv⟩, he⟩)
      have hcard := card_le_card cover
      have u1 := card_union_le ((A.erase p).offDiag.filter (fun w => dist w.1 w.2 = dist p z))
        (({p} : Finset (EuclideanSpace ℝ (Fin 2))) ×ˢ A ∪ A ×ˢ {p})
      have u2 := card_union_le (({p} : Finset (EuclideanSpace ℝ (Fin 2))) ×ˢ A) (A ×ˢ {p})
      simp only [card_product, card_singleton, h8] at u2
      obtain ⟨⟨u, v⟩, huv⟩ := card_pos.mp (show 0 <
        ((A.erase p).offDiag.filter (fun w => dist w.1 w.2 = dist p z)).card by omega)
      obtain ⟨hm, he⟩ := mem_filter.mp huv
      exact mem_image.mpr ⟨(u, v), hm, he⟩
    have := card_le_card small
    rw [card_singleton] at this
    omega

end OMA.R_erdos_132_R1_H1_R2_H3_R1_H2_R1_H1_R1

