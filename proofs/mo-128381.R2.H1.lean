import OMAReductions.R_mo_128381_R2

-- Step mo-128381.R2.H1 of reduction mo-128381.R2 (H2 : f S = 3; H1 : rational-grid tree bound).
-- The body below is the ACCEPTED root proof proofs/mo-128381.lean vendored verbatim, with only its
-- final theorem renamed (OMA.solution -> oma_root_main_mo_128381); all credit for that proof goes to its author.
-- The step is derived from the root proof's own lemmas in the tail after it.
-- Assembled by @poyih (Claude Code, claude-opus-5-5).
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.List.Perm.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Prod.Lex
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Sharp squared spanning-tree bound in the unit square

Adjoin the four corners. A long last edge forces a geometric partition controlled by right-triangle paths. For small last edges, charge disjoint normal sectors and bound their excursion outside the square. The four corners give equality.

Problem: https://mathoverflow.net/questions/128381
-/

/-!
# The right-triangle subdivision underlying the quadratic MST bound

The hypotenuse is normalized to [(0,0),(1,0)].  The two explicit
orientation-reversing similarities parameterise its altitude subdivision.
-/

namespace QuadraticMST.Triangle

abbrev Pt := ℝ × ℝ

def A : Pt := (0, 0)
def C : Pt := (1, 0)
def sqDist (x y : Pt) : ℝ := (x.1-y.1)^2+(x.2-y.2)^2

structure Right (z : Pt) : Prop where
  pos : 0 < z.1
  lt_one : z.1 < 1
  circle : z.1^2 + z.2^2 = z.1

def InTri (z p : Pt) : Prop :=
  ∃ b c : ℝ, 0 ≤ b ∧ 0 ≤ c ∧ b+c ≤ 1 ∧ p = (b*z.1+c,b*z.2)

def left (z p : Pt) : Pt :=
  (z.1*p.1+z.2*p.2, z.2*p.1-z.1*p.2)

def right (z p : Pt) : Pt :=
  (z.1+(1-z.1)*p.1-z.2*p.2,z.2-z.2*p.1-(1-z.1)*p.2)

theorem in_A (z : Pt) : InTri z A := ⟨0,0,le_rfl,le_rfl,by norm_num, by simp [A]⟩
theorem in_C (z : Pt) : InTri z C := ⟨0,1,le_rfl,zero_le_one,by norm_num,by simp [C]⟩
theorem in_Z (z : Pt) : InTri z z := ⟨1,0,zero_le_one,le_rfl,by norm_num,by simp⟩

@[simp] theorem left_A (z : Pt) : left z A = A := by simp [left,A]
@[simp] theorem left_C (z : Pt) : left z C = z := by simp [left,C]
@[simp] theorem right_A (z : Pt) : right z A = z := by simp [right,A]
@[simp] theorem right_C (z : Pt) : right z C = C := by ext <;> simp [right,C]

theorem sqDist_nonneg (p q : Pt) : 0 ≤ sqDist p q := by unfold sqDist; positivity

theorem left_sqDist {z : Pt} (hz : Right z) (p q : Pt) :
    sqDist (left z p) (left z q) = z.1 * sqDist p q := by
  simp only [sqDist,left]
  linear_combination ((p.1-q.1)^2+(p.2-q.2)^2)*hz.circle

theorem right_sqDist {z : Pt} (hz : Right z) (p q : Pt) :
    sqDist (right z p) (right z q) = (1-z.1) * sqDist p q := by
  simp only [sqDist,right]
  linear_combination ((p.1-q.1)^2+(p.2-q.2)^2)*hz.circle

theorem left_in {z p : Pt} (hz : Right z) (hp : InTri z p) : InTri z (left z p) := by
  rcases hp with ⟨b,c,hb,hc,hs,rfl⟩
  refine ⟨c,b*z.1,hc,mul_nonneg hb hz.pos.le,?_,?_⟩
  · nlinarith [mul_nonneg hb (sub_nonneg.mpr hz.lt_one.le)]
  · apply Prod.ext <;> dsimp [left]
    · linear_combination b*hz.circle
    · ring

theorem right_in {z p : Pt} (hz : Right z) (hp : InTri z p) : InTri z (right z p) := by
  rcases hp with ⟨b,c,hb,hc,hs,rfl⟩
  refine ⟨1-b-c,c+b*z.1,by linarith, add_nonneg hc (mul_nonneg hb hz.pos.le),?_,?_⟩
  · nlinarith [mul_nonneg hb (sub_nonneg.mpr hz.lt_one.le)]
  · apply Prod.ext <;> dsimp [right]
    · linear_combination -b*hz.circle
    · ring

/-- These two altitude children cover their parent exactly. -/
theorem in_children {z p : Pt} (hz : Right z) (hp : InTri z p) :
    (∃ q, InTri z q ∧ left z q = p) ∨ (∃ q, InTri z q ∧ right z q = p) := by
  rcases hp with ⟨b,c,hb,hc,hs,rfl⟩
  by_cases h : c ≤ z.1*(1-b)
  · left
    let j := c/z.1
    have hj : j*z.1=c := div_mul_cancel₀ _ hz.pos.ne'
    have hj0 : 0≤ j := div_nonneg hc hz.pos.le
    have hjs : j+b≤1 := by nlinarith [mul_le_mul_of_nonneg_left (show c/z.1 ≤ 1-b from (div_le_iff₀ hz.pos).mpr (by linarith)) zero_le_one]
    refine ⟨(j*z.1+b,j*z.2),⟨j,b,hj0,hb,hjs,rfl⟩,?_⟩
    apply Prod.ext <;> dsimp [left]
    · linear_combination j*hz.circle + hj
    · ring
  · right
    let j := (1-b-c)/(1-z.1)
    have hd : 0<1-z.1 := sub_pos.mpr hz.lt_one
    have hj : j*(1-z.1)=1-b-c := div_mul_cancel₀ _ hd.ne'
    have hj0 : 0≤ j := div_nonneg (by linarith) hd.le
    have hjs : j ≤ 1-b := (div_le_iff₀ hd).mpr (by nlinarith)
    let k := 1-b-j
    have hk : 0≤ k := by dsimp [k]; linarith
    refine ⟨(j*z.1+k,j*z.2),⟨j,k,hj0,hk,by dsimp [k]; linarith,rfl⟩,?_⟩
    apply Prod.ext <;> dsimp [right,k]
    · linear_combination -j*hz.circle - hj
    · ring

/-- At the (right) common subdivision vertex one may shortcut between any
two points of the parent without increasing the sum of squared lengths. -/
theorem splice_ineq {z p q : Pt} (hz : Right z) (hp : InTri z p) (hq : InTri z q) :
    sqDist p q ≤ sqDist p z + sqDist z q := by
  rcases hp with ⟨b,c,hb,hc,hs,rfl⟩
  rcases hq with ⟨e,f,he,hf,ht,rfl⟩
  have h1 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr ht)) hz.pos.le
  have h2 := mul_nonneg (mul_nonneg hc hf) (sub_nonneg.mpr hz.lt_one.le)
  simp only [sqDist]
  linear_combination 2*h1 + 2*h2 - 2*(1-b)*(1-e)*hz.circle

/-- A single selected point can be inserted between the hypotenuse ends
for free. -/
theorem insert_ineq {z p : Pt} (hz : Right z) (hp : InTri z p) :
    sqDist A p + sqDist p C ≤ 1 := by
  rcases hp with ⟨b,c,hb,hc,hs,rfl⟩
  have h1 := mul_nonneg (sub_nonneg.mpr hs) (add_nonneg (mul_nonneg hb hz.pos.le) hc)
  have h2 := mul_nonneg (mul_nonneg hb hc) (sub_nonneg.mpr hz.lt_one.le)
  simp only [sqDist,A,C]
  linear_combination 2*h1 + 2*h2 + 2*b^2*hz.circle

end QuadraticMST.Triangle

namespace QuadraticMST.Triangle

noncomputable section

/-- Weight of the path beginning at a, visiting each list entry in order,
and ending at c.  Recursive subdivision inserts no auxiliary vertices. -/
def route (a : Pt) : List Pt → Pt → ℝ
  | [], c => sqDist a c
  | x :: xs, c => sqDist a x + route x xs c

theorem route_map (F : Pt → Pt) (k : ℝ) (h : ∀ x y, sqDist (F x) (F y)=k*sqDist x y)
    (a c : Pt) (L : List Pt) : route (F a) (L.map F) (F c) = k * route a L c := by
  induction L generalizing a with
  | nil => exact h _ _
  | cons x xs ih => simp only [List.map_cons,route,h,ih,mul_add]

theorem route_splice {z : Pt} (hz : Right z) (L R : List Pt) {a c : Pt}
    (ha : InTri z a) (hc : InTri z c)
    (hL : ∀ x ∈ L, InTri z x) (hR : ∀ x ∈ R, InTri z x) :
    route a (L++R) c ≤ route a L z + route z R c := by
  induction L generalizing a with
  | nil =>
    cases R with
    | nil => exact splice_ineq hz ha hc
    | cons y ys =>
      simp only [List.nil_append,route]
      linarith [splice_ineq hz ha (hR y (by simp))]
  | cons x xs ih =>
    simp only [List.cons_append,route]
    have hh := ih (hL x (by simp)) (fun y hy => hL y (by simp [hy]))
    linarith

theorem finite_children {z : Pt} (hz : Right z) (P : Finset Pt) :
    (∀ p ∈ P, InTri z p) →
    ∃ L R : Finset Pt, (∀ p ∈ L, InTri z p) ∧ (∀ p ∈ R, InTri z p) ∧
      P = L.image (left z) ∪ R.image (right z) := by
  classical
  induction P using Finset.induction_on with
  | empty => intro _; exact ⟨∅,∅,by simp,by simp,by simp⟩
  | @insert p s hp ih =>
    intro hs
    obtain ⟨L,R,hL,hR,h⟩ := ih (fun x hx => hs x (by simp [hx]))
    rcases in_children hz (hs p (by simp)) with ⟨q,hq,hpq⟩ | ⟨q,hq,hpq⟩
    · refine ⟨insert q L,R,?_,hR,?_⟩
      · intro x hx; rcases Finset.mem_insert.mp hx with rfl | h; exact hq; exact hL x h
      · rw [h,Finset.image_insert,hpq,Finset.insert_union]
    · refine ⟨L,insert q R,hL,?_,?_⟩
      · intro x hx; rcases Finset.mem_insert.mp hx with rfl | h; exact hq; exact hR x h
      · rw [h,Finset.image_insert,hpq,Finset.union_insert]

theorem sqDist_pos {p q : Pt} (hne : p ≠ q) : 0 < sqDist p q := by
  by_contra! hn
  unfold sqDist at hn
  apply hne
  apply Prod.ext
  · nlinarith [sq_nonneg (p.1-q.1),sq_nonneg (p.2-q.2), sq_eq_zero_iff.mp (show (p.1-q.1)^2=0 by nlinarith [sq_nonneg (p.1-q.1),sq_nonneg (p.2-q.2)])]
  · nlinarith [sq_eq_zero_iff.mp (show (p.2-q.2)^2=0 by nlinarith [sq_nonneg (p.1-q.1),sq_nonneg (p.2-q.2)])]

theorem coord_bounds {z p : Pt} (hz : Right z) (hp : InTri z p) :
    0≤ p.1 ∧ p.1≤1 ∧ -1≤ p.2 ∧ p.2≤1 := by
  rcases hp with ⟨b,c,hb,hc,hs,rfl⟩
  have bv : b ≤ 1 := by linarith
  have hv' : z.2^2 ≤ 1 := by nlinarith [hz.circle, hz.lt_one, sq_nonneg z.1]
  have hv : z.2 ≤ 1 := by nlinarith [sq_nonneg (z.2-1)]
  have hw : -1 ≤ z.2 := by nlinarith [sq_nonneg (z.2+1)]
  dsimp
  exact ⟨add_nonneg (mul_nonneg hb hz.pos.le) hc, by nlinarith [mul_nonneg hb (sub_nonneg.mpr hz.lt_one.le)],by nlinarith [mul_nonneg hb (show 0≤ z.2+1 by linarith)],by nlinarith [mul_nonneg hb (show 0≤1-z.2 by linarith)]⟩

theorem sqDist_bound {z p q : Pt} (hz : Right z) (hp : InTri z p) (hq : InTri z q) :
    sqDist p q ≤ 5 := by
  obtain ⟨a,b,c,d⟩ := coord_bounds hz hp
  obtain ⟨e,f,g,h⟩ := coord_bounds hz hq
  unfold sqDist
  nlinarith [mul_nonneg (show 0≤1+(p.1-q.1) by linarith) (show 0≤1-(p.1-q.1) by linarith),
    mul_nonneg (show 0≤2+(p.2-q.2) by linarith) (show 0≤2-(p.2-q.2) by linarith)]

def rate (z : Pt) : ℝ := max z.1 (1-z.1)

theorem rate_pos {z : Pt} (hz : Right z) : 0 < rate z := lt_of_lt_of_le hz.pos (le_max_left _ _)
theorem rate_lt_one {z : Pt} (hz : Right z) : rate z < 1 := max_lt hz.lt_one (by linarith [hz.pos])

def separated (z : Pt) (n : ℕ) (P : Finset Pt) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, p≠q → rate z ^ n * 5 < sqDist p q

theorem separated_pullback {z : Pt} (hz : Right z) {n : ℕ} {P S : Finset Pt}
    (hs : separated z (n+1) P) (F : Pt → Pt) (k : ℝ) (hk : 0< k)
    (hk' : k≤ rate z) (hf : ∀ p q, sqDist (F p) (F q)=k*sqDist p q)
    (hSP : ∀ p ∈ S, F p ∈ P) : separated z n S := by
  intro p hp q hq hn
  have hpos := sqDist_pos hn
  have hd : F p ≠ F q := by
    intro e
    have H := hf p q
    rw [e] at H
    rw [show sqDist (F q) (F q)=0 by simp [sqDist]] at H
    exact (ne_of_lt (mul_pos hk hpos)) H
  have H := hs (F p) (hSP p hp) (F q) (hSP q hq) hd
  rw [hf, pow_succ] at H
  apply (mul_lt_mul_iff_right₀ hk).mp
  have H' := mul_le_mul_of_nonneg_right hk' (mul_nonneg (pow_nonneg (rate_pos hz).le n) (by norm_num : (0:ℝ)≤5))
  linarith only [H',show (rate z ^ n * rate z * 5) = rate z*(rate z^n*5) by ring,
    show (rate z ^ n * rate z * 5) < k*sqDist p q from H]

theorem list_toFinset_map (F : Pt → Pt) (L : List Pt) : (L.map F).toFinset = L.toFinset.image F := by
  classical
  ext p
  simp

theorem ordered_of_separated {z : Pt} (hz : Right z) (n : ℕ) (P : Finset Pt)
    (hP : ∀ p ∈ P, InTri z p) (hsep : separated z n P) :
    ∃ L : List Pt, L.toFinset=P ∧ route A L C ≤ 1 := by
  classical
  induction n generalizing P with
  | zero =>
    by_cases hn : P.Nonempty
    · obtain ⟨p,hp⟩ := hn
      refine ⟨[p],?_,insert_ineq hz (hP _ hp)⟩
      ext q
      simp only [List.toFinset_cons, List.toFinset_nil, Finset.insert_empty, Finset.mem_singleton]
      constructor
      · rintro rfl; exact hp
      · intro hq
        by_contra H
        have h := hsep q hq p hp H
        simp only [pow_zero,one_mul] at h
        exact (not_lt_of_ge (sqDist_bound hz (hP _ hq) (hP _ hp))) h
    · have he := Finset.not_nonempty_iff_eq_empty.mp hn
      exact ⟨[],by simp [he],by norm_num [route,sqDist,A,C]⟩
  | succ n ih =>
    obtain ⟨PL,PR,hL,hR,h⟩ := finite_children hz P hP
    have hLP (p) (hp : p ∈ PL) : left z p ∈ P := by rw [h]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)
    have hRP (p) (hp : p ∈ PR) : right z p ∈ P := by rw [h]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)
    have lsep := separated_pullback hz hsep (left z) z.1 hz.pos (le_max_left _ _) (left_sqDist hz) hLP
    have rsep := separated_pullback hz hsep (right z) (1-z.1) (sub_pos.mpr hz.lt_one) (le_max_right _ _) (right_sqDist hz) hRP
    obtain ⟨L,hL',hlcost⟩ := ih PL hL lsep
    obtain ⟨R,hR',hrcost⟩ := ih PR hR rsep
    refine ⟨L.map (left z) ++ R.map (right z),?_,?_⟩
    · simpa only [List.toFinset_append,list_toFinset_map,hL',hR'] using h.symm
    · have hli : ∀ p ∈ L.map (left z), InTri z p := by
        intro p hp; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
        apply left_in hz; apply hL; rw [←hL']; simpa using hq
      have hri : ∀ p ∈ R.map (right z), InTri z p := by
        intro p hp; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
        apply right_in hz; apply hR; rw [←hR']; simpa using hq
      have H := route_splice hz _ _ (in_A z) (in_C z) hli hri
      have H₁ := route_map (left z) z.1 (left_sqDist hz) A C L
      have H₂ := route_map (right z) (1-z.1) (right_sqDist hz) A C R
      simp only [left_A,left_C] at H₁
      simp only [right_A,right_C] at H₂
      nlinarith [mul_nonneg (show 0≤1-route A L C by linarith) hz.pos.le,
        mul_nonneg (show 0≤1-route A R C by linarith) (sub_nonneg.mpr hz.lt_one.le)]

/-- In a normalized right triangle, any finite site set admits an exact
walk visiting just those sites between the two hypotenuse endpoints, with
squared Euclidean length bounded by the squared hypotenuse. -/
theorem right_triangle_path {z : Pt} (hz : Right z) (P : Finset Pt)
    (hP : ∀ p ∈ P, InTri z p) :
    ∃ L : List Pt, L.toFinset=P ∧ route A L C ≤ 1 := by
  classical
  let D : Finset ℝ := insert 1 (((P ×ˢ P).filter (fun pq => pq.1≠pq.2)).image (fun pq => sqDist pq.1 pq.2))
  have dn : D.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  let δ := D.min' dn
  have hδ : 0< δ := by
    have hmem : δ∈ D := Finset.min'_mem _ _
    rcases Finset.mem_insert.mp hmem with h | h
    · rw [h]; norm_num
    · obtain ⟨pq,hpq,e⟩ := Finset.mem_image.mp h
      rw [←e]; exact sqDist_pos (Finset.mem_filter.mp hpq).2
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (show 0< δ/5 by positivity) (rate_lt_one hz)
  apply ordered_of_separated hz n P hP
  intro p hp q hq he
  have hmem : sqDist p q ∈ D := Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(p,q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,hq⟩,he⟩,rfl⟩)
  have hmin : δ ≤ sqDist p q := Finset.min'_le _ _ hmem
  linarith

end
end QuadraticMST.Triangle

/-!
# Binary description of finite Kruskal clustering
The heights here are *squared* Euclidean distances. The data is independent
of a particular SimpleGraph implementation or a choice of tie-breaking.
-/

namespace QuadraticMST
noncomputable section
open Classical
open Triangle (Pt sqDist)

/-- A leaf is one site. The bridge in a fork joins sites a and b from its
respective child point sets. -/
inductive KTree
| leaf (p : Pt)
| fork (L R : KTree) (a b : Pt)

namespace KTree

def points : KTree → Finset Pt
| .leaf p => {p}
| .fork L R _ _ => points L ∪ points R

def height : KTree → ℝ
| .leaf _ => 0
| .fork _ _ a b => sqDist a b

def cost : KTree → ℝ
| .leaf _ => 0
| .fork L R a b => cost L + cost R + sqDist a b

def Valid : KTree → Prop
| .leaf _ => True
| .fork L R a b => Valid L ∧ Valid R ∧ a∈ points L ∧ b∈ points R ∧
  Disjoint (points L) (points R) ∧ height L ≤ sqDist a b ∧ height R ≤ sqDist a b ∧
  ∀ x∈ points L, ∀ y∈ points R, sqDist a b ≤ sqDist x y

theorem points_nonempty (T : KTree) : T.points.Nonempty := by
  induction T with
  | leaf p => exact ⟨p,Finset.mem_singleton_self _⟩
  | fork L R a b hl hr => exact hl.mono (Finset.subset_union_left)

/-- All points represented by any cluster in a forest. -/
def pool (F : Finset KTree) : Finset Pt := F.biUnion points

/-- The least available bridge, with witnesses in different active clusters. -/
theorem least_pair {F : Finset KTree} (hF : 1< F.card) :
    ∃ L∈ F, ∃ R∈ F, L≠R ∧ ∃ a∈ L.points, ∃ b∈ R.points,
      ∀ S∈ F, ∀ T∈ F, S≠T → ∀ x∈ S.points, ∀ y∈ T.points, sqDist a b ≤ sqDist x y := by
  classical
  let E := ((F ×ˢ F) ×ˢ (pool F ×ˢ pool F)).filter (fun (e : (KTree×KTree)×(Pt×Pt)) =>
    e.1.1≠e.1.2 ∧ e.2.1∈ e.1.1.points ∧ e.2.2∈ e.1.2.points)
  have memE {S T : KTree} {x y : Pt} (hS : S∈ F) (hT : T∈ F) (hne : S≠T)
      (hx : x∈ S.points) (hy : y∈ T.points) : ((S,T),(x,y))∈ E := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hS,hT⟩,
      Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr ⟨S,hS,hx⟩,Finset.mem_biUnion.mpr ⟨T,hT,hy⟩⟩⟩,hne,hx,hy⟩
  obtain ⟨L,hL,R,hR,hn⟩ := Finset.one_lt_card.mp hF
  obtain ⟨a,ha⟩ := points_nonempty L
  obtain ⟨b,hb⟩ := points_nonempty R
  obtain ⟨⟨⟨S,T⟩,x,y⟩,hm,hmin⟩ := Finset.exists_min_image E (fun e=> sqDist e.2.1 e.2.2) ⟨_,memE hL hR hn ha hb⟩
  have H := Finset.mem_filter.mp hm
  have HH := Finset.mem_product.mp (Finset.mem_product.mp H.1).1
  exact ⟨S,HH.1,T,HH.2,H.2.1,x,H.2.2.1,y,H.2.2.2,
    fun U hU V hV he x' hx y' hy=> hmin _ (memE hU hV he hx hy)⟩

/-- Distinct active components have disjoint sites, and all inter-component
squared distances are at least the current squared threshold. -/
def Invariant (F : Finset KTree) (δ : ℝ) : Prop :=
 (∀ T∈ F, Valid T ∧ height T≤ δ) ∧
 (∀ S∈ F, ∀ T∈ F, S≠T → Disjoint S.points T.points ∧ ∀ x∈ S.points, ∀ y∈ T.points, δ≤ sqDist x y)

theorem sqDist_comm (a b : Pt) : sqDist a b = sqDist b a := by dsimp [sqDist]; ring

theorem agglomerate (F : Finset KTree) (δ : ℝ) (hn : F.Nonempty) (hi : Invariant F δ) :
    ∃ T : KTree, Valid T ∧ T.points = pool F := by
  classical
  by_cases hsize : 1< F.card
  · obtain ⟨L,hL,R,hR,he,a,ha,b,hb,hmin⟩ := least_pair hsize
    let N := fork L R a b
    let D := (F.erase L).erase R
    let F' := insert N D
    have hLR := hi.2 L hL R hR he
    have hd : δ ≤ sqDist a b := hLR.2 a ha b hb
    have good : Valid N := ⟨(hi.1 L hL).1,(hi.1 R hR).1,ha,hb,hLR.1,(hi.1 L hL).2.trans hd,
      (hi.1 R hR).2.trans hd,hmin L hL R hR he⟩
    have Dmem (T : KTree) : T∈ D ↔ T≠R ∧ T≠L ∧ T∈ F := by simp [D]
    have hsep {S T : KTree} (hS : S∈ D) (hT : T∈ D) (hne : S ≠ T) :
        Disjoint S.points T.points ∧ ∀ x∈ S.points, ∀ y∈ T.points, sqDist a b≤ sqDist x y := by
      have hS' := ((Dmem _).mp hS).2.2; have hT' := ((Dmem _).mp hT).2.2
      exact ⟨(hi.2 _ hS' _ hT' hne).1,hmin _ hS' _ hT' hne⟩
    have hnew {T : KTree} (hT : T∈ D) :
        Disjoint N.points T.points ∧ ∀ x∈ N.points, ∀ y∈ T.points, sqDist a b≤ sqDist x y := by
      obtain ⟨hneR,hneL,hT'⟩ := (Dmem _).mp hT
      refine ⟨Finset.disjoint_union_left.mpr ⟨(hi.2 _ hL _ hT' hneL.symm).1,(hi.2 _ hR _ hT' hneR.symm).1⟩,?_⟩
      intro x hx y hy
      rcases Finset.mem_union.mp hx with h | h
      · exact hmin _ hL _ hT' hneL.symm _ h _ hy
      · exact hmin _ hR _ hT' hneR.symm _ h _ hy
    have hi' : Invariant F' (sqDist a b) := by
      constructor
      · intro T hT; rcases Finset.mem_insert.mp hT with rfl | hm
        · exact ⟨good,le_rfl⟩
        · have H := hi.1 T ((Dmem _).mp hm).2.2; exact ⟨H.1,H.2.trans hd⟩
      · intro S hS T hT hne
        rcases Finset.mem_insert.mp hS with rfl | hS <;> rcases Finset.mem_insert.mp hT with rfl | hT
        · exact (hne rfl).elim
        · exact hnew hT
        · have H := hnew hS
          exact ⟨H.1.symm,fun x hx y hy=>(H.2 y hy x hx).trans_eq (sqDist_comm y x)⟩
        · exact hsep hS hT hne
    have hp : pool F' = pool F := by
      ext p
      constructor
      · intro h; obtain ⟨T,hT,hp⟩ := Finset.mem_biUnion.mp h
        rcases Finset.mem_insert.mp hT with rfl | hT
        · rcases Finset.mem_union.mp hp with h|h
          · exact Finset.mem_biUnion.mpr ⟨L,hL,h⟩
          · exact Finset.mem_biUnion.mpr ⟨R,hR,h⟩
        · exact Finset.mem_biUnion.mpr ⟨T,((Dmem _).mp hT).2.2,hp⟩
      · intro h; obtain ⟨T,hT,hp⟩ := Finset.mem_biUnion.mp h
        by_cases hl : T=L
        · subst T; exact Finset.mem_biUnion.mpr ⟨N,Finset.mem_insert_self _ _,Finset.mem_union_left _ hp⟩
        by_cases hr : T=R
        · subst T; exact Finset.mem_biUnion.mpr ⟨N,Finset.mem_insert_self _ _,Finset.mem_union_right _ hp⟩
        exact Finset.mem_biUnion.mpr ⟨T,Finset.mem_insert_of_mem ((Dmem _).mpr ⟨hr,hl,hT⟩),hp⟩
    obtain ⟨T,hT,hp'⟩ := agglomerate F' _ ⟨N,Finset.mem_insert_self _ _⟩ hi'
    exact ⟨T,hT,hp'.trans hp⟩
  · obtain ⟨T,hT⟩ := hn
    have hs : F = {T} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨hT,fun U hU => ?_⟩
      by_contra h
      exact hsize (Finset.one_lt_card.mpr ⟨U,hU,T,hT,h⟩)
    exact ⟨T,(hi.1 T hT).1,by simp [pool,hs]⟩
termination_by F.card
decreasing_by
  have HH : R ∈ F.erase L := Finset.mem_erase.mpr ⟨he.symm,hR⟩
  have H1 := Finset.card_erase_of_mem hL
  have H2 := Finset.card_erase_of_mem HH
  have H3 := Finset.card_insert_le N D
  change (insert N D).card < F.card
  dsimp [D] at *
  omega

theorem exists_valid (P : Finset Pt) (hp : P.Nonempty) :
    ∃ T : KTree, Valid T ∧ T.points=P := by
  classical
  let F := P.image leaf
  have inv : Invariant F 0 := by
    constructor
    · intro T hT; obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hT; exact ⟨trivial,le_rfl⟩
    · intro S hS T hT he; obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hS
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hT
      refine ⟨?_,fun x _ y _=> Triangle.sqDist_nonneg x y⟩
      simp only [points,Finset.disjoint_singleton_left,Finset.mem_singleton]
      exact fun e => he (congrArg leaf e)
  obtain ⟨T,hT,h⟩ := agglomerate F 0 (hp.image leaf) inv
  refine ⟨T,hT,h.trans ?_⟩
  ext p
  constructor
  · intro hm; obtain ⟨t,htt,hp'⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp htt
    rcases Finset.mem_singleton.mp hp' with rfl
    exact hq
  · intro hm; exact Finset.mem_biUnion.mpr ⟨leaf p,Finset.mem_image_of_mem _ hm,Finset.mem_singleton_self p⟩

end KTree
end
end QuadraticMST

namespace QuadraticMST
noncomputable section
open Classical
open Triangle (Pt sqDist)

abbrev Net := List (Pt×Pt)

namespace Net

def weight (N : Net) : ℝ := (N.map (fun e=> sqDist e.1 e.2)).sum

/-- Connectivity expressed by constancy of every predicate constant on edges.
This form is stable under unions at an anchor and permits loops or repetitions. -/
def Connects (N : Net) (P : Finset Pt) : Prop :=
  ∀ (f : Pt → Prop), (∀ e∈ N, f e.1 ↔ f e.2) → ∀ x∈ P, ∀ y∈ P, f x ↔ f y

def Ends (N : Net) (P : Finset Pt) : Prop := ∀ e∈ N, e.1∈ P ∧ e.2∈ P

def Witness (P : Finset Pt) (w : ℝ) := ∃ N : Net, Ends N P ∧ Connects N P ∧ weight N≤ w

@[simp] theorem weight_nil : weight []=0 := rfl
@[simp] theorem weight_cons (a b : Pt) (N : Net) :
    weight ((a,b)::N) = sqDist a b + weight N := by simp [weight]
@[simp] theorem weight_append (N M : Net) : weight (N++M) = weight N+weight M := by simp [weight]

theorem witness_mono {P : Finset Pt} {u v : ℝ} (h : Witness P u) (hl : u≤ v) : Witness P v := by
  obtain ⟨N,e,c,w⟩ := h; exact ⟨N,e,c,w.trans hl⟩

theorem witness_empty : Witness ∅ 0 := ⟨[],by simp [Ends],by simp [Connects],le_rfl⟩
theorem witness_singleton (p : Pt) : Witness {p} 0 :=
  ⟨[],by simp [Ends],by simp [Connects],le_rfl⟩

theorem bridge {P Q : Finset Pt} {u v : ℝ} (hP : Witness P u) (hQ : Witness Q v)
    {a b : Pt} (ha : a∈ P) (hb : b∈ Q) : Witness (P∪Q) (u+v+sqDist a b) := by
  obtain ⟨N,e,c,w⟩ := hP
  obtain ⟨M,e',c',w'⟩ := hQ
  refine ⟨(a,b)::(N++M),?_,?_,?_⟩
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨Finset.mem_union_left _ ha,Finset.mem_union_right _ hb⟩
    · rcases List.mem_append.mp ht with h|h
      · exact ⟨Finset.mem_union_left _ (e t h).1, Finset.mem_union_left _ (e t h).2⟩
      · exact ⟨Finset.mem_union_right _ (e' t h).1,Finset.mem_union_right _ (e' t h).2⟩
  · intro f hf x hx y hy
    have H : f a ↔ f b := hf (a,b) (by simp)
    have HL (p) (hp:p∈ P) : f p ↔ f a := c f (fun e he => hf e (by simp [he])) p hp a ha
    have HR (p) (hp:p∈ Q) : f p ↔ f a := (c' f (fun e he => hf e (by simp [he])) p hp b hb).trans H.symm
    have K {p} (h:p∈ P∪Q) : f p ↔ f a := (Finset.mem_union.mp h).elim (HL p) (HR p)
    exact (K hx).trans (K hy).symm
  · simp only [weight_cons,weight_append]; linarith

theorem glue {P Q : Finset Pt} {u v : ℝ} (hP : Witness P u) (hQ : Witness Q v)
    {a : Pt} (ha : a∈ P) (hb : a∈ Q) : Witness (P∪Q) (u+v) := by
  simpa [sqDist] using bridge hP hQ ha hb

def edges : List Pt → Net
| [] => []
| [_] => []
| p::q::L => (p,q)::edges (q::L)

theorem edges_ends (L : List Pt) : Ends (edges L) L.toFinset := by
  induction L using edges.induct with
  | case1 => simp [edges,Ends]
  | case2 => simp [edges,Ends]
  | case3 p q L ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · simp
    · obtain ⟨a,b⟩ := ih e he
      exact ⟨by simpa [a] using Finset.mem_insert_of_mem a, by simpa [b] using Finset.mem_insert_of_mem b⟩

theorem edges_connects (L : List Pt) : Connects (edges L) L.toFinset := by
  induction L using edges.induct with
  | case1 => simp [edges,Connects]
  | case2 => simp [edges,Connects]
  | case3 p q L ih =>
    intro f hf x hx y hy
    have hfirst : f p ↔ f q := hf (p,q) (by simp [edges])
    have H (x) (hx : x∈(p::q::L).toFinset) : f x ↔ f q := by
      have hx₁ : x=p ∨ x∈(q::L).toFinset := by simpa using hx
      rcases hx₁ with rfl|hx
      · exact hfirst
      · exact ih f (fun e he => hf e (by simp [edges,he])) x hx q (by simp)
    exact (H x hx).trans (H y hy).symm

theorem edges_weight_bound (a c : Pt) (L : List Pt) : weight (edges L) ≤ Triangle.route a L c := by
  have aux (p : Pt) (L : List Pt) : weight (edges (p::L)) ≤ Triangle.route p L c := by
    induction L generalizing p with
    | nil => simpa [edges,Triangle.route] using Triangle.sqDist_nonneg p c
    | cons q L ih => simpa [edges,Triangle.route] using ih q
  cases L with
  | nil => simpa [edges,Triangle.route] using Triangle.sqDist_nonneg a c
  | cons p L =>
    have H := aux p L
    dsimp [Triangle.route]
    linarith [Triangle.sqDist_nonneg a p]

theorem of_path {P : Finset Pt} (a c : Pt) {w : ℝ}
    (H : ∃ L : List Pt, L.toFinset=P ∧ Triangle.route a L c ≤ w) : Witness P w := by
  obtain ⟨L,rfl,h⟩ := H; exact ⟨edges L,edges_ends _,edges_connects _,(edges_weight_bound a c L).trans h⟩

theorem of_KTree (T : KTree) (hv : KTree.Valid T) : Witness T.points T.cost := by
  induction T with
  | leaf p => exact witness_singleton p
  | fork L R a b hl hr => exact bridge (hl hv.1) (hr hv.2.1) hv.2.2.1 hv.2.2.2.1

end Net
end
end QuadraticMST

namespace QuadraticMST.Net
noncomputable section
open Classical
open Triangle (Pt sqDist)

/-- Coordinates that measure signed depth from the corner. -/
def cornerAxis (c : ℝ) (z : ℝ) : ℝ := if c = 0 then z else c-z

def cx (o p : Pt) : ℝ := cornerAxis o.1 p.1
def cy (o p : Pt) : ℝ := cornerAxis o.2 p.2

theorem cornerAxis_self {c : ℝ} : cornerAxis c c = 0 := by
  by_cases h : c = 0 <;> simp [cornerAxis,h]

theorem cornerAxis_sq (c z w : ℝ) :
    (cornerAxis c z - cornerAxis c w)^2 = (z-w)^2 := by
  by_cases h : c = 0 <;> simp [cornerAxis,h] <;> ring

theorem axis_sqDist (o p q : Pt) :
    sqDist p q = (cx o p - cx o q)^2 + (cy o p - cy o q)^2 := by
  rw [cx,cx,cy,cy,cornerAxis_sq,cornerAxis_sq]
  rfl

theorem axis_from_corner (o p : Pt) :
    sqDist o p = (cx o p)^2 + (cy o p)^2 := by
  rw [axis_sqDist o o p]
  simp only [cx,cy,cornerAxis_self,zero_sub,neg_sq]

theorem cone_step {a b c d : ℝ} (ha : 0≤ a) (hb : 0≤ b) (hd : 0≤ d)
    (hdc : d≤ c) (hca : c≤ a) :
    (a-c)^2 + (b-d)^2 ≤ a^2+b^2 := by
  have hc : 0≤ c := hd.trans hdc
  have h1 : d*d ≤ c*c := by nlinarith [mul_nonneg (sub_nonneg.mpr hdc) (show 0≤ c+d by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hca) hc, mul_nonneg hb hd]

theorem same_cone_first (o p q : Pt) (hp₁ : 0≤ cx o p) (hp₂ : 0≤ cy o p)
    (hq : 0≤ cy o q) (hc : cy o q≤ cx o q) (hm : cx o q≤ cx o p) :
    sqDist p q ≤ sqDist o p := by
  rw [axis_sqDist o p q, axis_from_corner]
  exact cone_step hp₁ hp₂ hq hc hm

theorem same_cone_second (o p q : Pt) (hp₁ : 0≤ cx o p) (hp₂ : 0≤ cy o p)
    (hq : 0≤ cx o q) (hc : cx o q≤ cy o q) (hm : cy o q≤ cy o p) :
    sqDist p q ≤ sqDist o p := by
  rw [axis_sqDist o p q, axis_from_corner]
  simpa only [add_comm] using cone_step hp₂ hp₁ hq hc hm

theorem corner_representatives (o p q : Pt) (ha : 0≤ cx o p) (hb : 0≤ cy o p)
    (hc : 0≤ cx o q) (hd : 0≤ cy o q) :
    sqDist p q ≤ sqDist o p + sqDist o q := by
  rw [axis_sqDist o p q,axis_from_corner,axis_from_corner]
  nlinarith [mul_nonneg ha hc,mul_nonneg hb hd]

def splitAt (o : Pt) : Net → (List Pt × Net)
  | [] => ([],[])
  | (p,q)::N =>
    let (L,M) := splitAt o N
    if p=o then
      if q=o then (L,M) else (q::L,M)
    else if q=o then (p::L,M) else (L,(p,q)::M)

def starCost (o : Pt) (L : List Pt) : ℝ := (L.map (sqDist o)).sum

@[simp] theorem starCost_nil (o : Pt) : starCost o []=0 := rfl
@[simp] theorem starCost_cons (o p : Pt) (L : List Pt) :
    starCost o (p::L)=sqDist o p + starCost o L := rfl

theorem splitAt_weight (o : Pt) (N : Net) :
    starCost o (splitAt o N).1 + weight (splitAt o N).2 = weight N := by
  induction N with
  | nil => simp [splitAt]
  | cons e N ih =>
    obtain ⟨p,q⟩ := e
    by_cases hp : p=o
    · subst p
      by_cases hq : q=o
      · subst q; simpa [splitAt,sqDist] using ih
      · simp [splitAt, hq]; linarith
    · by_cases hq : q=o
      · subst q; simp [splitAt,hp,KTree.sqDist_comm p o]; linarith
      · simp [splitAt,hp,hq]; linarith

/-- Noncorner edges stay in the residual network, and their endpoints stay in
the input finset with the corner erased. -/
theorem splitAt_residual (o : Pt) (N : Net) (P : Finset Pt) (hN : Ends N P) :
    Ends (splitAt o N).2 (P.erase o) := by
  induction N with
  | nil => simp [splitAt,Ends]
  | cons e N ih =>
    obtain ⟨p,q⟩ := e
    have hh : Ends N P := fun g hg => hN g (List.mem_cons_of_mem _ hg)
    have he := hN (p,q) (by simp)
    by_cases hp : p=o <;> by_cases hq : q=o
    · simpa [splitAt,hp,hq] using ih hh
    · simpa [splitAt,hp,hq] using ih hh
    · simpa [splitAt,hp,hq] using ih hh
    · intro g hg
      simp only [splitAt,if_neg hp,if_neg hq,List.mem_cons] at hg
      rcases hg with rfl|hg
      · exact ⟨Finset.mem_erase.mpr ⟨hp,he.1⟩,Finset.mem_erase.mpr ⟨hq,he.2⟩⟩
      · exact ih hh g hg

theorem splitAt_neighbors (o : Pt) (N : Net) (P : Finset Pt) (hN : Ends N P) :
    ∀ q ∈ (splitAt o N).1, q ∈ P.erase o := by
  induction N with
  | nil => simp [splitAt]
  | cons e N ih =>
    obtain ⟨a,b⟩ := e
    have hh : Ends N P := fun g hg => hN g (List.mem_cons_of_mem _ hg)
    have he := hN (a,b) (by simp)
    by_cases ha : a=o <;> by_cases hb : b=o
    · simpa [splitAt,ha,hb] using ih hh
    · intro q hq
      simp only [splitAt,if_pos ha,if_neg hb,List.mem_cons] at hq
      rcases hq with rfl|hq
      · exact Finset.mem_erase.mpr ⟨hb,he.2⟩
      · exact ih hh q hq
    · intro q hq
      simp only [splitAt,if_neg ha,if_pos hb,List.mem_cons] at hq
      rcases hq with rfl|hq
      · exact Finset.mem_erase.mpr ⟨ha,he.1⟩
      · exact ih hh q hq
    · simpa [splitAt,ha,hb] using ih hh

theorem splitAt_classify (o : Pt) (N : Net) {p q : Pt} (h : (p,q)∈ N) :
    (p=o ∧ q=o) ∨ (p=o ∧ q∈(splitAt o N).1) ∨
      (q=o ∧ p∈(splitAt o N).1) ∨ (p,q)∈(splitAt o N).2 := by
  induction N with
  | nil => simp at h
  | cons e N ih =>
    obtain ⟨a,b⟩ := e
    have hm (x : Pt) (hx : x∈(splitAt o N).1) : x∈(splitAt o ((a,b)::N)).1 := by
      by_cases ha : a=o <;> by_cases hb : b=o <;> simp [splitAt,ha,hb,hx]
    have hn (x : Pt×Pt) (hx : x∈(splitAt o N).2) : x∈(splitAt o ((a,b)::N)).2 := by
      by_cases ha : a=o <;> by_cases hb : b=o <;> simp [splitAt,ha,hb,hx]
    rcases List.mem_cons.mp h with e|h
    · cases e
      by_cases hp : p=o <;> by_cases hq : q=o <;> simp [splitAt,hp,hq]
    · rcases ih h with h|h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨h.1,hm q h.2⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h.1,hm p h.2⟩))
      · exact Or.inr (Or.inr (Or.inr (hn (p,q) h)))

theorem neighbor_star_bound (o q : Pt) (R : List Pt)
    (hR : ∀ p∈ R, sqDist p q ≤ sqDist o p) :
    weight (R.map (fun p => (p,q))) ≤ starCost o R := by
  induction R with
  | nil => simp
  | cons p R ih =>
    simp only [List.map_cons,weight_cons,starCost_cons]
    exact add_le_add (hR p (by simp))
      (ih (fun v hv => hR v (List.mem_cons_of_mem _ hv)))

theorem cone_root (o : Pt) (L : List Pt) (hL : L ≠ []) (key : Pt → ℝ)
    (hC : ∀ p∈ L, ∀ q∈ L, key q ≤ key p → sqDist p q ≤ sqDist o p) :
    ∃ q∈ L, ∃ N : Net, Ends N L.toFinset ∧
      (∀ f : Pt → Prop, (∀ e∈ N, f e.1 ↔ f e.2) → ∀ p∈ L, f p ↔ f q) ∧
      weight N + sqDist o q ≤ starCost o L := by
  classical
  have hn : L.toFinset.Nonempty := by
    cases L with
    | nil => contradiction
    | cons p R => exact ⟨p,by simp⟩
  obtain ⟨q,hq,hmin⟩ := L.toFinset.exists_min_image key hn
  have hq' : q ∈ L := by simpa using hq
  let R := L.erase q
  let N : Net := R.map (fun p => (p,q))
  have hin (p : Pt) (hp : p ∈ R) : p ∈ L := List.mem_of_mem_erase hp
  refine ⟨q,hq',N,?_,?_,?_⟩
  · intro e he
    obtain ⟨p,hpr,rfl⟩ := List.mem_map.mp he
    exact ⟨by simpa using hin p hpr,hq⟩
  · intro f hf p hp
    by_cases hpq : p=q
    · simp [hpq]
    · exact hf (p,q) (List.mem_map.mpr ⟨p, (List.mem_erase_of_ne hpq).mpr hp,rfl⟩)
  · have hperm : L.Perm (q::R) := List.perm_cons_erase hq'
    have hcost : starCost o L = sqDist o q + starCost o R :=
      (hperm.map (sqDist o)).sum_eq
    change weight (R.map (fun p => (p,q))) + sqDist o q ≤ starCost o L
    rw [hcost,add_comm (sqDist o q)]
    have hw : weight (R.map (fun p => (p,q))) ≤ starCost o R := by
      apply neighbor_star_bound
      intro p hp
      exact hC p (hin p hp) q hq' (hmin p (by simpa using hin p hp))
    linarith

def coneFirst (o : Pt) (p : Pt) : Bool := decide (cy o p≤ cx o p)

theorem cone_parts_cost (o : Pt) (L : List Pt) :
    starCost o (L.filter (coneFirst o)) + starCost o (L.filter (fun p=> !(coneFirst o p))) =
    starCost o L := by
  induction L with
  | nil => simp
  | cons p L ih =>
    cases h : coneFirst o p <;> simp [h] at * <;> linarith

theorem replacement_of_star (o : Pt) (L : List Pt)
    (hP : ∀ p∈ L, 0≤ cx o p ∧ 0≤ cy o p) :
    Witness L.toFinset (starCost o L) := by
  classical
  let L₁ := L.filter (coneFirst o)
  let L₂ := L.filter (fun p=> !(coneFirst o p))
  have hm₁ {p : Pt} (hp : p∈ L₁) : p∈ L ∧ cy o p≤ cx o p := by
    simpa [L₁,coneFirst] using hp
  have hm₂ {p : Pt} (hp : p∈ L₂) : p∈ L ∧ cx o p≤ cy o p := by
    have t : p∈ L ∧ ¬ cy o p≤ cx o p := by simpa [L₂,coneFirst] using hp
    exact ⟨t.1, (lt_of_not_ge t.2).le⟩
  have hparts : ∀ p∈ L, p∈ L₁ ∨ p∈ L₂ := by
    intro p hp
    by_cases h : cy o p≤ cx o p
    · left; simp [L₁,coneFirst,hp,h]
    · right; simp [L₂,coneFirst,hp,h]
  have hv₁ : ∀ p∈ L₁, ∀ q∈ L₁, cx o q≤ cx o p → sqDist p q≤ sqDist o p := by
    intro p hp q hq h
    exact same_cone_first o p q (hP p (hm₁ hp).1).1 (hP p (hm₁ hp).1).2
      (hP q (hm₁ hq).1).2 (hm₁ hq).2 h
  have hv₂ : ∀ p∈ L₂, ∀ q∈ L₂, cy o q≤ cy o p → sqDist p q≤ sqDist o p := by
    intro p hp q hq h
    exact same_cone_second o p q (hP p (hm₂ hp).1).1 (hP p (hm₂ hp).1).2
      (hP q (hm₂ hq).1).1 (hm₂ hq).2 h
  have heq : L₁.toFinset ∪ L₂.toFinset = L.toFinset := by
    ext p
    rw [Finset.mem_union]
    simp only [List.mem_toFinset]
    exact ⟨fun h => h.elim (fun a => (hm₁ a).1) (fun a => (hm₂ a).1),hparts p⟩
  have hcost : starCost o L₁ + starCost o L₂ = starCost o L := cone_parts_cost o L
  have hn (T : List Pt) (q : Pt) (N : Net)
      (h : ∀ f : Pt → Prop, (∀ e∈ N, f e.1 ↔ f e.2) → ∀ p∈ T, f p ↔ f q) :
      Connects N T.toFinset := by
    intro f hf x hx y hy
    exact (h f hf x (by simpa using hx)).trans (h f hf y (by simpa using hy)).symm
  by_cases ha : L₁=[]
  · by_cases hb : L₂=[]
    · have : L.toFinset=∅ := by simpa [ha,hb] using heq.symm
      have hh : starCost o L=0 := by simpa [ha,hb] using hcost.symm
      rw [this,hh]
      exact witness_empty
    · obtain ⟨q,hq,N,hE,hC,hW⟩ := cone_root o L₂ hb (cy o) hv₂
      have h' : L₂.toFinset=L.toFinset := by simpa [ha] using heq
      rw [← h']
      have hh := Triangle.sqDist_nonneg o q
      simp only [ha,starCost_nil,zero_add] at hcost
      exact ⟨N,hE,hn L₂ q N hC,by linarith⟩
  · obtain ⟨q,hq,N,hE,hC,hW⟩ := cone_root o L₁ ha (cx o) hv₁
    by_cases hb : L₂=[]
    · have h' : L₁.toFinset=L.toFinset := by simpa [hb] using heq
      rw [← h']
      have hh := Triangle.sqDist_nonneg o q
      simp only [hb,starCost_nil,add_zero] at hcost
      exact ⟨N,hE,hn L₁ q N hC,by linarith⟩
    · obtain ⟨r,hr,M,hE',hC',hW'⟩ := cone_root o L₂ hb (cy o) hv₂
      have hqP := hP q (hm₁ hq).1
      have hrP := hP r (hm₂ hr).1
      have hd := corner_representatives o q r hqP.1 hqP.2 hrP.1 hrP.2
      have Wq : Witness L₁.toFinset (weight N) := ⟨N,hE,hn L₁ q N hC,le_rfl⟩
      have Wr : Witness L₂.toFinset (weight M) := ⟨M,hE',hn L₂ r M hC',le_rfl⟩
      rw [← heq]
      exact witness_mono (bridge Wq Wr (by simpa using hq) (by simpa using hr)) (by linarith)

theorem erase_corner_witness {P : Finset Pt} {w : ℝ} (o : Pt)
    (hP : ∀ p∈ P, 0≤ cx o p ∧ 0≤ cy o p) (h : Witness P w) :
    Witness (P.erase o) w := by
  classical
  obtain ⟨N,hEnd,hConn,hW⟩ := h
  let L := (splitAt o N).1
  let M := (splitAt o N).2
  have hp (q : Pt) (hq : q∈ L) : q∈ P.erase o := splitAt_neighbors o N P hEnd q hq
  obtain ⟨Q,hQ,hQC,hQW⟩ := replacement_of_star o L
    (fun p hm => hP p (Finset.mem_of_mem_erase (hp p hm)))
  have hME : Ends M (P.erase o) := splitAt_residual o N P hEnd
  have total : starCost o L + weight M = weight N := splitAt_weight o N
  refine ⟨M++Q,?_,?_,?_⟩
  · intro e he
    rcases List.mem_append.mp he with hm|hq
    · exact hME e hm
    · obtain ⟨h₁,h₂⟩ := hQ e hq
      exact ⟨hp e.1 (by simpa using h₁),hp e.2 (by simpa using h₂)⟩
  · intro f hf x hx y hy
    have hMQ (p q : Pt) (hpm : (p,q)∈ M) : f p ↔ f q :=
      hf (p,q) (List.mem_append_left _ hpm)
    have connectL (p q : Pt) (hpL : p∈ L) (hqL : q∈ L) : f p ↔ f q :=
      hQC f (fun e he => hf e (List.mem_append_right _ he))
        p (by simpa using hpL) q (by simpa using hqL)
    let g : Pt → Prop := fun p => if p=o then ∃ q∈ L, f q else f p
    have gg (p : Pt) (hpL : p∈ L) : (∃ q∈ L, f q) ↔ f p := by
      constructor
      · rintro ⟨q,hq,hfq⟩
        exact (connectL q p hq hpL).mp hfq
      · exact fun hfp => ⟨p,hpL,hfp⟩
    have hG (e : Pt×Pt) (he : e∈ N) : g e.1 ↔ g e.2 := by
      obtain ⟨p,q⟩ := e
      rcases splitAt_classify o N he with h₁|h₂|h₃|h₄
      · change g p ↔ g q
        rw [h₁.1,h₁.2]
      · have hn := (Finset.mem_erase.mp (hp q h₂.2)).1
        simpa only [g,if_pos h₂.1,if_neg hn] using gg q h₂.2
      · have hn := (Finset.mem_erase.mp (hp p h₃.2)).1
        simpa only [g,if_pos h₃.1,if_neg hn] using (gg p h₃.2).symm
      · have ht := hME (p,q) h₄
        have hnp := (Finset.mem_erase.mp ht.1).1
        have hnq := (Finset.mem_erase.mp ht.2).1
        simpa only [g,if_neg hnp,if_neg hnq] using hMQ p q h₄
    have C := hConn g hG x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
    simpa only [g,if_neg (Finset.mem_erase.mp hx).1,if_neg (Finset.mem_erase.mp hy).1] using C
  · rw [weight_append]
    linarith

theorem cornerAxis_nonnegative {c z : ℝ} (hc : c=0 ∨ c=1) (h₀ : 0≤ z) (h₁ : z≤1) :
    0≤ cornerAxis c z := by
  rcases hc with rfl|rfl
  · simpa [cornerAxis] using h₀
  · simpa [cornerAxis] using sub_nonneg.mpr h₁

theorem erase_box_corner {P : Finset Pt} {w : ℝ} (o : Pt)
    (hx : o.1=0 ∨ o.1=1) (hy : o.2=0 ∨ o.2=1)
    (hP : ∀ p∈ P, 0≤ p.1 ∧ p.1≤1 ∧ 0≤ p.2 ∧ p.2≤1)
    (h : Witness P w) : Witness (P.erase o) w := by
  apply erase_corner_witness o _ h
  intro p hp
  have hp' := hP p hp
  exact ⟨cornerAxis_nonnegative hx hp'.1 hp'.2.1,
    cornerAxis_nonnegative hy hp'.2.2.1 hp'.2.2.2⟩

theorem remove_virtual_corners {P R : Finset Pt} {w : ℝ}
    (hp : ∀ p∈ P, 0≤ p.1 ∧ p.1≤1 ∧ 0≤ p.2 ∧ p.2≤1)
    (hc : ∀ r∈ R, (r.1=0 ∨ r.1=1) ∧ (r.2=0 ∨ r.2=1))
    (h : Witness (P∪R) w) : Witness P w := by
  classical
  induction R using Finset.induction_on with
  | empty => simpa using h
  | @insert r R hr ih =>
    have hr0 := hc r (Finset.mem_insert_self r R)
    have hcR : ∀ s∈ R, (s.1=0 ∨ s.1=1) ∧ (s.2=0 ∨ s.2=1) :=
      fun s hs => hc s (Finset.mem_insert_of_mem hs)
    apply ih hcR
    by_cases hpR : r∈ P
    · have eq : P∪insert r R = P∪R := by
        ext x
        simp only [Finset.mem_union,Finset.mem_insert]
        constructor
        · rintro (h|rfl|h)
          · exact Or.inl h
          · exact Or.inl hpR
          · exact Or.inr h
        · tauto
      simpa only [eq] using h
    · have hbox : ∀ p∈ P∪insert r R, 0≤ p.1 ∧ p.1≤1 ∧ 0≤ p.2 ∧ p.2≤1 := by
        intro p hp'
        rcases Finset.mem_union.mp hp' with hpos|hcor
        · exact hp p hpos
        · obtain ⟨a,b⟩ := hc p hcor
          rcases a with a|a <;> rcases b with b|b <;> norm_num [a,b]
      have eq : (P∪insert r R).erase r = P∪R := by
        ext x
        simp only [Finset.mem_erase,Finset.mem_union,Finset.mem_insert]
        constructor
        · rintro ⟨hn,h|h|h⟩
          · exact Or.inl h
          · contradiction
          · exact Or.inr h
        · rintro (hp'|hpos)
          · refine ⟨?_,Or.inl hp'⟩
            rintro rfl
            exact hpR hp'
          · refine ⟨?_,Or.inr (Or.inr hpos)⟩
            rintro rfl
            exact hr hpos
      simpa only [eq] using erase_box_corner r hr0.1 hr0.2 hbox h

end
end QuadraticMST.Net

namespace QuadraticMST
noncomputable section
open Classical
open Triangle (Pt sqDist)

def lowerCorners : Finset Pt :=
  {(0, 0), (0, 1), (1, 0), (1, 1)}

theorem lowerCorners_card : lowerCorners.card = 4 := by
  unfold lowerCorners
  rw [Finset.card_insert_of_notMem (by norm_num [Finset.mem_insert, Prod.mk.injEq])]
  rw [Finset.card_insert_of_notMem (by norm_num [Finset.mem_insert, Prod.mk.injEq])]
  rw [Finset.card_insert_of_notMem (by norm_num [Prod.mk.injEq])]
  norm_num

theorem lowerCorners_pair {x y : lowerCorners} (hn : x ≠ y) : 1 ≤ sqDist x y := by
  have hx : x.val = (0,0) ∨ x.val = (0,1) ∨ x.val = (1,0) ∨ x.val = (1,1) := by
    simpa [lowerCorners] using x.property
  have hy : y.val = (0,0) ∨ y.val = (0,1) ∨ y.val = (1,0) ∨ y.val = (1,1) := by
    simpa [lowerCorners] using y.property
  change 1 ≤ sqDist x.val y.val
  rcases hx with a|a|a|a <;> rcases hy with b|b|b|b <;>
    first | (rw [a,b]; norm_num [sqDist]; done) | exact (hn (Subtype.ext (a.trans b.symm))).elim

theorem lowerCorners_length (G : SimpleGraph lowerCorners) (hG : G.IsTree) :
    3 ≤ (∑ x : lowerCorners, ∑ y : lowerCorners,
             if G.Adj x y then sqDist x y else (0:ℝ)) / 2 := by
  classical
  letI : DecidableRel G.Adj := Classical.decRel _
  have cardG := hG.card_edgeFinset
  rw [Fintype.card_coe, lowerCorners_card] at cardG
  have edge3 : G.edgeFinset.card = 3 := by omega
  have degree6 := G.sum_degrees_eq_twice_card_edges
  rw [edge3] at degree6
  have degree6R : (∑ x : lowerCorners, (G.degree x : ℝ)) = 6 := by exact_mod_cast degree6
  have hsum (x : lowerCorners) :
      (∑ y : lowerCorners, if G.Adj x y then (1:ℝ) else 0) = G.degree x := by
    rw [← Finset.sum_filter]
    simp [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
  have hterm (x y : lowerCorners) :
      (if G.Adj x y then (1:ℝ) else 0) ≤
        (if G.Adj x y then sqDist x y else 0) := by
    by_cases h : G.Adj x y
    · simpa [h] using lowerCorners_pair h.ne
    · simp [h]
  have hsum2 := Finset.sum_le_sum (s := Finset.univ) fun (x : lowerCorners) _ =>
    Finset.sum_le_sum (s := Finset.univ) fun (y : lowerCorners) _ => hterm x y
  simp only [hsum, degree6R] at hsum2
  linarith

end
end QuadraticMST

namespace QuadraticMST
noncomputable section
open Classical
open Triangle (Pt sqDist)

/-- Definitionally the ordered-double-sum length in OMA mo-128381. -/
def graphLength (P : Finset Pt) (G : SimpleGraph P) : ℝ :=
  (∑ x:P, ∑ y:P, if G.Adj x y then sqDist x y else 0)/2

namespace Net

def graph (N : Net) (P : Finset Pt) : SimpleGraph P where
  Adj x y := x≠y ∧ ((x.val,y.val)∈ N ∨ (y.val,x.val)∈ N)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h=> h.1 rfl⟩

theorem graph_connected {N : Net} {P : Finset Pt} (hn : P.Nonempty)
    (hE : Ends N P) (hC : Connects N P) : (graph N P).Connected := by
  classical
  obtain ⟨r,hr⟩ := hn
  let R:P := ⟨r,hr⟩
  apply ((graph N P).connected_iff_exists_forall_reachable).mpr
  refine ⟨R,fun y=>?_⟩
  let f : Pt→Prop := fun p => ∃ h:p∈ P, (graph N P).Reachable R ⟨p,h⟩
  have H (e) (he : e∈ N) : f e.1 ↔ f e.2 := by
    have ha := (hE e he).1
    have hb := (hE e he).2
    let a:P := ⟨e.1,ha⟩
    let b:P := ⟨e.2,hb⟩
    have edge : (graph N P).Reachable a b := by
      by_cases h : a=b
      · rw [h]
      · exact SimpleGraph.Adj.reachable ⟨h,Or.inl he⟩
    exact ⟨fun ⟨_,hw⟩=>⟨hb,hw.trans edge⟩,fun ⟨_,hw⟩=>⟨ha,hw.trans edge.symm⟩⟩
  obtain ⟨hy,hr'⟩ := (hC f H r hr y y.property).mp ⟨hr,SimpleGraph.Reachable.rfl⟩
  exact hr'

def term (N : Net) {P : Finset Pt} (x y : P) : ℝ :=
  if (graph N P).Adj x y then sqDist x y else 0

def delta {V : Type} [DecidableEq V] (x y a b : V) (w : ℝ) :=
  if x=a then (if y=b then w else 0) else 0

theorem delta_sum {V : Type} [Fintype V] [DecidableEq V] (a b : V) (w : ℝ) :
    ∑ x:V, ∑ y:V, delta x y a b w = w := by
  classical
  simp [delta,Finset.sum_ite_irrel]

theorem term_cons_le {P : Finset Pt} (a b x y : P) (N : Net) :
    term ((a.val,b.val)::N) x y ≤ term N x y +
      delta x y a b (sqDist a b) + delta x y b a (sqDist a b) := by
  classical
  have hδ (w z : P) : 0≤ delta x y w z (sqDist a b) := by
    unfold delta
    split
    · split <;> first | exact Triangle.sqDist_nonneg _ _ | exact le_rfl
    · exact le_rfl
  by_cases ht : (graph N P).Adj x y
  · have h : (graph ((a.val,b.val)::N) P).Adj x y := ⟨ht.1,ht.2.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)⟩
    simp only [term,if_pos h,if_pos ht]; linarith [hδ a b,hδ b a]
  · by_cases h : (graph ((a.val,b.val)::N) P).Adj x y
    · have he : (x=a ∧ y=b) ∨ (x=b ∧ y=a) := by
        rcases h.2 with e|e <;> rcases List.mem_cons.mp e with e|e
        · exact Or.inl ⟨Subtype.ext (congrArg Prod.fst e),Subtype.ext (congrArg Prod.snd e)⟩
        · exact (ht ⟨h.1,Or.inl e⟩).elim
        · exact Or.inr ⟨Subtype.ext (congrArg Prod.snd e),Subtype.ext (congrArg Prod.fst e)⟩
        · exact (ht ⟨h.1,Or.inr e⟩).elim
      simp only [term,if_pos h,if_neg ht,zero_add]
      rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · simp [delta,h.1]
      · rw [KTree.sqDist_comm (x:Pt) (y:Pt)]
        simp [delta,h.1]
    · simp only [term,if_neg h,if_neg ht,zero_add]; linarith [hδ a b,hδ b a]

theorem graph_length_le (N : Net) (P : Finset Pt) (hE : Ends N P) :
    graphLength P (graph N P) ≤ weight N := by
  classical
  induction N with
  | nil => simp [graphLength,graph,weight]
  | cons ab N ih =>
    rcases ab with ⟨av,bv⟩
    have H := hE (av,bv) (by simp)
    let a:P := ⟨av,H.1⟩
    let b:P := ⟨bv,H.2⟩
    have IH := ih (fun e he=> hE e (List.mem_cons_of_mem _ he))
    have S := Finset.sum_le_sum (s:=Finset.univ) (fun (x:P) _=> Finset.sum_le_sum (s:=Finset.univ) (fun (y:P) _=> term_cons_le a b x y N))
    simp only [Finset.sum_add_distrib,delta_sum] at S
    change (∑ x:P, ∑ y:P, term N x y)/2 ≤ weight N at IH
    change (∑ x:P, ∑ y:P, term ((a.val,b.val)::N) x y)/2 ≤ _
    rw [weight_cons]
    change (∑ x:P, ∑ y:P, term ((a.val,b.val)::N) x y)/2 ≤ sqDist a b + weight N
    linarith

theorem graphLength_mono {P : Finset Pt} {T G : SimpleGraph P} (h : T≤ G) :
    graphLength P T ≤ graphLength P G := by
  classical
  unfold graphLength
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  by_cases ht : T.Adj x y
  · simp [ht,h ht]
  · simp only [if_neg ht]; split <;> first | exact Triangle.sqDist_nonneg _ _ | exact le_rfl

/-- A connected bounded-weight network gives an actual spanning simple tree
with no larger ordered-double-sum weight, as required by the OMA statement. -/
theorem witness_tree {P : Finset Pt} (hn : P.Nonempty) {w : ℝ} (hw : Witness P w) :
    ∃ T : SimpleGraph P, T.IsTree ∧ graphLength P T ≤ w := by
  obtain ⟨N,e,c,h⟩ := hw
  obtain ⟨T,tg,ht⟩ := (graph_connected hn e c).exists_isTree_le
  exact ⟨T,ht,(graphLength_mono tg).trans ((graph_length_le N P e).trans h)⟩
end Net
end
end QuadraticMST

namespace QuadraticMST
noncomputable section
open Classical
open Triangle (Pt sqDist)
open OMA.S_mo_128381 (d len f S)

theorem corner_path_weight : Net.Witness lowerCorners 3 := by
  let L : List Pt := [(0,0),(0,1),(1,1),(1,0)]
  have hL : L.toFinset = lowerCorners := by
    ext p
    simp only [L, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty,
      or_false, lowerCorners, Finset.mem_singleton]
    tauto
  refine ⟨Net.edges L, hL ▸ Net.edges_ends L, hL ▸ Net.edges_connects L, ?_⟩
  norm_num [L, Net.edges, Net.weight, sqDist]

theorem corner_box (p : Pt) (hp : p ∈ lowerCorners) :
    p ∈ Set.Icc ((0 : ℝ), (0 : ℝ)) (1, 1) := by
  simp only [lowerCorners, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with h|h|h|h <;> rw [h] <;> norm_num [Set.mem_Icc, Prod.le_def]

theorem oma_len_nonnegative (P : Finset Pt) (G : SimpleGraph P) : 0 ≤ len P G := by
  classical
  apply div_nonneg _ (by norm_num)
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  by_cases hadj : G.Adj x y
  · rw [if_pos hadj]
    exact Triangle.sqDist_nonneg (x : Pt) y
  · simp [hadj]

theorem oma_f_le_of_witness (P : Finset Pt) (h : Net.Witness P 3) : f P ≤ 3 := by
  classical
  by_cases hp : P.Nonempty
  · obtain ⟨T, hT, hlen⟩ := Net.witness_tree hp h
    have hb : BddBelow {w : ℝ | ∃ G : SimpleGraph P, G.IsTree ∧ w = len P G} := by
      refine ⟨0, ?_⟩
      rintro w ⟨G, _, rfl⟩
      exact oma_len_nonnegative P G
    exact (csInf_le hb ⟨T, hT, rfl⟩).trans hlen
  · have hP : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hp
    subst P
    have hset : {w : ℝ | ∃ G : SimpleGraph (∅ : Finset Pt), G.IsTree ∧
        w = len ∅ G} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro w ⟨G, hG, _⟩
      obtain ⟨⟨p, hp⟩⟩ := hG.connected.nonempty
      exact Finset.notMem_empty p hp
    unfold f
    rw [hset, Real.sInf_empty]
    norm_num

theorem oma_corners_min : f lowerCorners = 3 := by
  apply le_antisymm (oma_f_le_of_witness lowerCorners corner_path_weight)
  have hn : lowerCorners.Nonempty := ⟨(0,0), by simp [lowerCorners]⟩
  obtain ⟨T, hT, _⟩ := Net.witness_tree hn corner_path_weight
  unfold f
  refine le_csInf ?_ ?_
  · exact ⟨len lowerCorners T, ⟨T,hT,rfl⟩⟩
  · rintro w ⟨G, hG, rfl⟩
    exact lowerCorners_length G hG

theorem oma_small_mst_bridge
    (upper : ∀ P : Finset Pt, (∀ p∈ P, 0≤ p.1 ∧ p.1≤1 ∧ 0≤ p.2 ∧ p.2≤1) → Net.Witness P 3) :
    IsGreatest {v : ℝ | ∃ P : Finset (ℝ × ℝ),
      (∀ p ∈ P, p ∈ Set.Icc ((0 : ℝ), (0 : ℝ)) (1, 1)) ∧ v = f P} 3 := by
  refine ⟨⟨lowerCorners, corner_box, oma_corners_min.symm⟩, ?_⟩
  rintro v ⟨P, hP, rfl⟩
  refine oma_f_le_of_witness P (upper P ?_)
  intro p hp
  have hb := hP p hp
  exact ⟨hb.1.1, hb.2.1, hb.1.2, hb.2.2⟩

end
end QuadraticMST

namespace QuadraticMST
noncomputable section
open Classical
open Triangle (Pt)

theorem four_corners_properties :
    ∀ r∈ lowerCorners, (r.1=0 ∨ r.1=1) ∧ (r.2=0 ∨ r.2=1) := by
  intro r hr
  simp only [lowerCorners,Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with h|h|h|h <;> rw [h] <;> norm_num

theorem assemble_upper
    (large : ∀ T : KTree, T.Valid →
      (∀ p∈ T.points, 0≤ p.1 ∧ p.1≤1 ∧ 0≤ p.2 ∧ p.2≤1) →
      ((0,0)∈ T.points ∧ (0,1)∈ T.points ∧ (1,0)∈ T.points ∧ (1,1)∈ T.points) →
      (3/4:ℝ)^2< T.height → Net.Witness T.points 3)
    (small : ∀ T : KTree, T.Valid →
      (∀ p∈ T.points, 0≤ p.1 ∧ p.1≤1 ∧ 0≤ p.2 ∧ p.2≤1) →
      ((0,0)∈ T.points ∧ (0,1)∈ T.points ∧ (1,0)∈ T.points ∧ (1,1)∈ T.points) →
      T.height≤(3/4:ℝ)^2 → T.cost≤3)
    (P : Finset Pt) (hp : ∀ p∈ P, 0≤ p.1 ∧ p.1≤1 ∧ 0≤ p.2 ∧ p.2≤1) :
    Net.Witness P 3 := by
  let Q : Finset Pt := P ∪ lowerCorners
  have q00 : (0,0) ∈ Q := Finset.mem_union_right _ (by simp [lowerCorners])
  have q01 : (0,1) ∈ Q := Finset.mem_union_right _ (by simp [lowerCorners])
  have q10 : (1,0) ∈ Q := Finset.mem_union_right _ (by simp [lowerCorners])
  have q11 : (1,1) ∈ Q := Finset.mem_union_right _ (by simp [lowerCorners])
  obtain ⟨T,hT,hpoints⟩ := KTree.exists_valid Q ⟨(0,0),q00⟩
  have hCorners : (0,0)∈ T.points ∧ (0,1)∈ T.points ∧ (1,0)∈ T.points ∧ (1,1)∈ T.points := by
    rw [hpoints]
    exact ⟨q00,q01,q10,q11⟩
  have hbox : ∀ p∈ T.points, 0≤ p.1 ∧ p.1≤1 ∧ 0≤ p.2 ∧ p.2≤1 := by
    intro p h
    rw [hpoints] at h
    rcases Finset.mem_union.mp h with h₁|h₂
    · exact hp p h₁
    · have hh := corner_box p h₂
      exact ⟨hh.1.1,hh.2.1,hh.1.2,hh.2.2⟩
  have w : Net.Witness T.points 3 := by
    by_cases ht : T.height≤(3/4:ℝ)^2
    · exact Net.witness_mono (Net.of_KTree T hT) (small T hT hbox hCorners ht)
    · exact large T hT hbox hCorners (lt_of_not_ge ht)
  rw [hpoints] at w
  exact Net.remove_virtual_corners hp four_corners_properties w

end
end QuadraticMST

/-! A coordinate-independent input version of the right-triangle path theorem. -/
namespace QuadraticMST.Triangle
noncomputable section

def affine (a c p : Pt) : Pt :=
  (a.1+(c.1-a.1)*p.1-(c.2-a.2)*p.2, a.2+(c.2-a.2)*p.1+(c.1-a.1)*p.2)

def normal (a c p : Pt) : Pt :=
  (((p.1-a.1)*(c.1-a.1)+(p.2-a.2)*(c.2-a.2))/sqDist a c,
   ((p.2-a.2)*(c.1-a.1)-(p.1-a.1)*(c.2-a.2))/sqDist a c)

theorem affine_normal {a c : Pt} (h : a ≠ c) (p : Pt) : affine a c (normal a c p) = p := by
  have H := (sqDist_pos h).ne'
  apply Prod.ext <;> dsimp [affine,normal] <;> field_simp [H]
  all_goals try unfold sqDist
  all_goals ring

@[simp] theorem affine_A (a c : Pt) : affine a c A = a := by simp [affine,A]
@[simp] theorem affine_C (a c : Pt) : affine a c C = c := by ext <;> simp [affine,C]

theorem affine_sqDist (a c p q : Pt) :
    sqDist (affine a c p) (affine a c q) = sqDist a c * sqDist p q := by
  dsimp [affine,sqDist]; ring

def RightAt (a b c : Pt) : Prop :=
  (a.1-b.1)*(c.1-b.1)+(a.2-b.2)*(c.2-b.2)=0

def InTriangle (a b c p : Pt) : Prop :=
  ∃ u v : ℝ, 0≤ u ∧ 0≤ v ∧ u+v≤1 ∧
    p=((1-u-v)*a.1+u*b.1+v*c.1,(1-u-v)*a.2+u*b.2+v*c.2)

theorem normal_right {a b c : Pt} (h : a≠c) (h1 : a≠b) (h2 : b≠c) (hr : RightAt a b c) :
    Right (normal a c b) := by
  let z := normal a c b
  have D := sqDist_pos h
  have B := sqDist_pos h1
  have C' := sqDist_pos h2
  have P : sqDist a b + sqDist b c = sqDist a c := by
    dsimp [sqDist,RightAt] at *; linear_combination 2*hr
  have H : z.1 * sqDist a c = sqDist a b := by
    dsimp [z,normal]
    rw [div_mul_cancel₀ _ D.ne']
    dsimp [sqDist,RightAt] at *
    linear_combination -hr
  have hin : 0< z.1 := pos_of_mul_pos_left (H ▸ B) D.le
  have hout : z.1<1 := by
    apply (mul_lt_mul_iff_left₀ D).mp
    rw [one_mul,H]; linarith
  refine ⟨hin,hout,?_⟩
  have Hz := affine_sqDist a c A z
  rw [affine_A,affine_normal h] at Hz
  have K : (z.1^2+z.2^2)*sqDist a c = z.1*sqDist a c := by
    rw [H,Hz]; dsimp [sqDist,A]; ring
  exact (mul_left_inj' D.ne').mp K

theorem normal_in {a b c p : Pt} (h : a≠c) (hp : InTriangle a b c p) :
    InTri (normal a c b) (normal a c p) := by
  rcases hp with ⟨u,v,hu,hv,hs,rfl⟩
  refine ⟨u,v,hu,hv,hs,?_⟩
  have H := (sqDist_pos h).ne'
  apply Prod.ext <;> dsimp [normal] <;> field_simp [H]
  all_goals try unfold sqDist
  all_goals ring

/-- Any finite set inside an arbitrary nondegenerate right triangle can
be visited between the hypotenuse endpoints without spending more than
the squared length of the hypotenuse. The visiting list uses only sites. -/
theorem finite_path_in_right_triangle {a b c : Pt} (hac : a≠c) (hab : a≠b) (hbc : b≠c)
    (hr : RightAt a b c) (P : Finset Pt) (hP : ∀ p ∈ P, InTriangle a b c p) :
    ∃ L : List Pt, L.toFinset=P ∧ route a L c ≤ sqDist a c := by
  classical
  let z := normal a c b
  have hz : Right z := normal_right hac hab hbc hr
  obtain ⟨L,hL,hW⟩ := right_triangle_path hz (P.image (normal a c)) (by
    intro q hq; obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq; exact normal_in hac (hP p hp))
  refine ⟨L.map (affine a c),?_,?_⟩
  · rw [list_toFinset_map,hL,Finset.image_image]
    simp [Function.comp_def,affine_normal hac]
  · have H := route_map (affine a c) (sqDist a c) (affine_sqDist a c) A C L
    rw [affine_A,affine_C] at H
    rw [H]
    simpa using mul_le_mul_of_nonneg_left hW (sqDist_nonneg a c)

end
end QuadraticMST.Triangle

namespace QuadraticMST
noncomputable section
open Classical
open Triangle (Pt sqDist)

namespace Net
theorem witness_image {P : Finset Pt} {w : ℝ} (hw : Witness P w)
    (f : Pt → Pt) (hi : ∀ x y, sqDist (f x) (f y)=sqDist x y) : Witness (P.image f) w := by
  obtain ⟨N,e,c,h⟩ := hw
  let F : Pt×Pt → Pt×Pt := fun e=>(f e.1,f e.2)
  refine ⟨N.map F,?_,?_,?_⟩
  · intro t ht; obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
    exact ⟨Finset.mem_image_of_mem f (e s hs).1,Finset.mem_image_of_mem f (e s hs).2⟩
  · intro g hg x hx y hy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    exact c (g ∘ f) (fun ee he=> hg (F ee) (List.mem_map.mpr ⟨_,he,rfl⟩)) a ha b hb
  · unfold weight at *; simpa [List.map_map,Function.comp_def,F,hi] using h

theorem witness_all_same {P : Finset Pt} {p : Pt} (h : ∀ q∈ P, q=p) : Witness P 0 := by
  refine ⟨[],by simp [Ends],?_,le_rfl⟩
  intro f _ x hx y hy; rw [h _ hx,h _ hy]

theorem witness_triangle {A B C : Pt} (hac : A≠C) (hab : A≠B) (hbc : B≠C)
    (hr : Triangle.RightAt A B C) (P : Finset Pt) (hP : ∀ p∈ P, Triangle.InTriangle A B C p) :
    Witness P (sqDist A C) := of_path A C (Triangle.finite_path_in_right_triangle hac hab hbc hr P hP)

end Net

namespace Piece
def flipX (p : Pt) : Pt := (1-p.1,p.2)
def flipY (p : Pt) : Pt := (p.1,1-p.2)
def swap (p : Pt) : Pt := (p.2,p.1)

@[simp] theorem flipX_invol (p : Pt) : flipX (flipX p)=p := by ext <;> simp [flipX]
@[simp] theorem flipY_invol (p : Pt) : flipY (flipY p)=p := by ext <;> simp [flipY]
@[simp] theorem swap_invol (p : Pt) : swap (swap p)=p := by simp [swap]
theorem flipX_iso (a b : Pt) : sqDist (flipX a) (flipX b)=sqDist a b := by dsimp [flipX,sqDist]; ring
theorem flipY_iso (a b : Pt) : sqDist (flipY a) (flipY b)=sqDist a b := by dsimp [flipY,sqDist]; ring
theorem swap_iso (a b : Pt) : sqDist (swap a) (swap b)=sqDist a b := by dsimp [swap,sqDist]; ring

theorem unmap {P : Finset Pt} {w : ℝ} (f : Pt→Pt) (hf : ∀ p, f (f p)=p)
    (hi : ∀ x y, sqDist (f x) (f y)=sqDist x y) (h : Net.Witness (P.image f) w) : Net.Witness P w := by
  simpa [Finset.image_image,Function.comp_def,hf] using Net.witness_image h f hi

/-- Lower half of an axis-aligned rectangle, hypotenuse from (0,0) to
(a,b); diagonal degeneracies are handled separately at the square step. -/
theorem lower_rectangle {a b : ℝ} (ha : 0< a) (hb : 0< b) {P : Finset Pt}
    (h : ∀ p∈ P, 0≤ p.1 ∧ p.1≤ a ∧ 0≤ p.2 ∧ p.2*a ≤ p.1*b) :
    Net.Witness P (a^2+b^2) := by
  let A : Pt := (0,0)
  let B : Pt := (a,0)
  let C : Pt := (a,b)
  have H := Net.witness_triangle (A:=A) (B:=B) (C:=C)
    (by intro H; have := congrArg Prod.fst H; dsimp [A,C] at this; linarith)
    (by intro H; have := congrArg Prod.fst H; dsimp [A,B] at this; linarith)
    (by intro H; have := congrArg Prod.snd H; dsimp [B,C] at this; linarith)
    (by simp [Triangle.RightAt,A,B,C]) P ?_
  · simpa [sqDist,A,C] using H
  · intro p hp; obtain ⟨hx0,hx,hy,H⟩ := h p hp
    have hd : p.2/b ≤ p.1/a := (div_le_div_iff₀ hb ha).mpr H
    refine ⟨p.1/a-p.2/b,p.2/b,by linarith,div_nonneg hy hb.le,?_,?_⟩
    · linarith [(div_le_one ha).mpr hx]
    · apply Prod.ext <;> dsimp [A,B,C] <;> field_simp <;> ring

theorem lower_square {a : ℝ} (ha : 0≤ a) {P : Finset Pt}
    (h : ∀ p∈ P, 0≤ p.2 ∧ p.2≤ p.1 ∧ p.1≤ a) : Net.Witness P (2*a^2) := by
  rcases ha.eq_or_lt with h0|ha
  · subst a
    simpa using Net.witness_all_same (P:=P) (p:=(0,0)) (fun q hq=> by
      obtain ⟨u,v,w⟩ := h q hq; apply Prod.ext <;> dsimp <;> linarith)
  · have H := lower_rectangle ha ha (P:=P) (fun p hp=> by
      obtain ⟨u,v,w⟩:=h p hp; exact ⟨u.trans v,w,u,mul_le_mul_of_nonneg_right v ha.le⟩)
    convert H using 1 <;> ring

theorem rectangle {a b : ℝ} (ha : 0≤ a) (hb : 0≤ b) {P : Finset Pt} (h0 : (0,0)∈ P)
    (h : ∀ p∈ P, 0≤ p.1 ∧ p.1≤ a ∧ 0≤ p.2 ∧ p.2≤ b) : Net.Witness P (2*(a^2+b^2)) := by
  rcases ha.eq_or_lt with hA|ha
  · subst a
    apply unmap swap swap_invol swap_iso
    simpa using lower_square hb (P:=P.image swap) (fun p hp=> by
      obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp; obtain ⟨u,v,w,z⟩:=h q hq
      dsimp [swap]; exact ⟨u,by linarith,z⟩)
  rcases hb.eq_or_lt with hB|hb
  · subst b
    simpa using lower_square ha.le (P:=P) (fun p hp=> by
      obtain ⟨u,v,w,z⟩:=h p hp; exact ⟨w,by linarith,v⟩)
  let L := P.filter (fun p=> p.2*a≤ p.1*b)
  let R := P.filter (fun p=> p.1*b≤ p.2*a)
  have hL : Net.Witness L (a^2+b^2) := lower_rectangle ha hb (fun p hp=> by
    obtain ⟨hm,he⟩:=Finset.mem_filter.mp hp; obtain ⟨u,v,w,z⟩:= h p hm; exact ⟨u,v,w,he⟩)
  have hR : Net.Witness R (b^2+a^2) := by
    apply unmap swap swap_invol swap_iso
    apply lower_rectangle hb ha
    intro p hp; obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
    obtain ⟨hm,he⟩:=Finset.mem_filter.mp hq; obtain ⟨u,v,w,z⟩:=h q hm
    exact ⟨w,z,u,he⟩
  have H := Net.glue hL hR (a:=(0,0)) (by simp [L,h0]) (by simp [R,h0])
  have hh : L∪R=P := by
    ext p; have H := le_total (p.2*a) (p.1*b); simp [L,R]; tauto
  rw [hh] at H; convert H using 1 <;> ring

/-- Side triangle with vertical unit hypotenuse. -/
theorem side_triangle {P : Finset Pt}
    (h : ∀ p∈ P, 0≤ p.1 ∧ p.1≤ p.2 ∧ p.1+p.2≤1) : Net.Witness P 1 := by
  let A : Pt := (0,0)
  let B : Pt := (1/2,1/2)
  let C : Pt := (0,1)
  have H := Net.witness_triangle (A:=A) (B:=B) (C:=C)
    (by norm_num [A,C]) (by norm_num [A,B]) (by norm_num [B,C])
    (by norm_num [Triangle.RightAt,A,B,C]) P ?_
  · simpa [sqDist,A,C] using H
  · intro p hp; obtain ⟨u,v,w⟩:=h p hp
    refine ⟨2*p.1,p.2-p.1,by linarith, by linarith,by linarith,?_⟩
    apply Prod.ext <;> dsimp [A,B,C] <;> ring

theorem opposite_triangle {P : Finset Pt}
    (h : ∀ p∈ P, p.1≤1 ∧ p.2≤1 ∧ 1≤ p.1+p.2) : Net.Witness P 2 := by
  let A : Pt := (1,0)
  let B : Pt := (1,1)
  let C : Pt := (0,1)
  have H := Net.witness_triangle (A:=A) (B:=B) (C:=C)
    (by norm_num [A,C]) (by norm_num [A,B]) (by norm_num [B,C])
    (by norm_num [Triangle.RightAt,A,B,C]) P ?_
  · norm_num [sqDist,A,C] at H; exact H
  · intro p hp; obtain ⟨u,v,w⟩:=h p hp
    refine ⟨p.1+p.2-1,1-p.1,by linarith,by linarith,by linarith,?_⟩
    apply Prod.ext <;> dsimp [A,B,C] <;> ring

end Piece
end
end QuadraticMST

/-!
# Geometric inequalities for the sharp quadratic MST bound

This file contains the strip/cap estimates used after taking the Kruskal
cut. It neither assumes nor proves a general MST graph or area identity.
-/
namespace QuadraticMST.Boundary

abbrev Pt := ℝ × ℝ
open QuadraticMST.Triangle (sqDist)

/-- Any possible lower-strip owner beyond height 17/64 is adjacent,
at connection threshold 2h, to at least one of the lower two corners. -/
theorem corner_owner {x y h : ℝ} (hx : 0≤ x) (hx' : x≤1) (hy : 0≤ y)
    (hy' : h+y ≤ 3/8) (hh : 17/64≤ h) :
    sqDist (x,y) (0,0) ≤ (2*h)^2 ∨ sqDist (x,y) (1,0) ≤ (2*h)^2 := by
  have hh' : (17/64:ℝ)^2≤ h^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ h+17/64 by linarith)]
  have hy2 : y^2≤(7/64:ℝ)^2 := by
    nlinarith [mul_nonneg (show 0≤7/64-y by linarith) (show 0≤7/64+y by linarith)]
  dsimp [sqDist]
  by_cases H : x≤1/2
  · left; nlinarith [mul_nonneg (show 0≤1/2-x by linarith) (show 0≤1/2+x by linarith)]
  · right; nlinarith [mul_nonneg (show 0≤1/2-(1-x) by linarith) (show 0≤1/2+(1-x) by linarith)]

/-- A normal supporting a component containing the lower-left corner can
contribute only on the positive half of slope space in the side strip. -/
theorem left_slope {x y s h α : ℝ} (hx : 0≤ x) (hy : 0≤ y) (hh : 0< h)
    (hs : 0≤ s) (hcoord : s=x+(h+y)*α) (hsupp : 0≤ α*x-y) : 0≤ α := by
  by_contra! hn
  rcases hx.eq_or_lt with rfl | hpos
  · nlinarith [mul_neg_of_pos_of_neg (show 0< h+y by linarith) hn]
  · nlinarith [mul_neg_of_neg_of_pos hn hpos]

theorem right_slope {x y s h α : ℝ} (hx : x≤1) (hy : 0≤ y) (hh : 0< h)
    (hs : s≤1) (hcoord : s=x+(h+y)*α) (hsupp : α≤ α*x-y) : α≤0 := by
  have H := left_slope (x:=1-x) (y:=y) (s:=1-s) (h:=h) (α:=-α)
    (by linarith) hy hh (by linarith) (by rw [hcoord]; ring) (by nlinarith)
  linarith

theorem owner_radius {x y s h α R : ℝ} (hh : 0≤ h) (hy : 0≤ y)
    (he : s=x+(h+y)*α) (hr : sqDist (x,y) (s,-h)≤ R^2) :
    h^2 * (1+α^2) ≤ R^2 := by
  dsimp [sqDist] at hr
  rw [he] at hr
  have H : 0≤((h+y)^2-h^2)*(1+α^2) := mul_nonneg (by nlinarith [mul_nonneg hh hy,sq_nonneg y]) (by positivity)
  nlinarith

theorem medium_slope_bound {h α : ℝ} (hh : 17/64≤ h)
    (H : h^2*(1+α^2)≤(3/8:ℝ)^2) : |α|≤1 := by
  have h1 : (17/64:ℝ)^2≤ h^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0≤ h+17/64 by linarith)]
  have h2 := mul_le_mul_of_nonneg_right h1 (show 0≤1+α^2 by positivity)
  rw [abs_le]
  constructor <;> by_contra! hh' <;> nlinarith [sq_nonneg (α-1), sq_nonneg (α+1)]

theorem far_slope_bound {h α : ℝ} (hh : 5/16≤ h)
    (H : h^2*(1+α^2)≤(3/8:ℝ)^2) : |α|≤2/3 := by
  have h1 : (5/16:ℝ)^2≤ h^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0≤ h+5/16 by linarith)]
  have h2 := mul_le_mul_of_nonneg_right h1 (show 0≤1+α^2 by positivity)
  rw [abs_le]
  constructor <;> by_contra! hh' <;> nlinarith [sq_nonneg (α-2/3), sq_nonneg (α+2/3)]

/-- The three height ranges in a side strip sum to strictly below one third. -/
theorem exterior_strip_constant : (17/64:ℝ)+(3/4)*(5/16-17/64)+(1/2)*(3/8-5/16)<1/3 := by norm_num

/-- Opposite-color extremizers on one square side share its depth budget. -/
theorem cap_shared_depth {u v y z t d : ℝ} (hu : 0≤ u) (hv : 0≤ v) (hut : u≤ t) (hvt : v≤ t)
    (ht : t≤1/2) (hy : 0≤ y) (hyt : y≤ t) (hz : 0≤ z) (hzt : z≤ t)
    (hd : d^2=(1-t)^2+t^2) (hsep : d^2≤(1-u-v)^2+(y-z)^2) : u+v≤ t := by
  have bound := mul_nonneg (show 0≤ t+(y-z) by linarith) (show 0≤ t-(y-z) by linarith)
  by_contra! h
  have h' : (1-u-v)^2 < (1-t)^2 := by
    nlinarith [mul_pos (show 0< u+v-t by linarith) (show 0<2-t-u-v by linarith)]
  nlinarith

theorem two_attachment_costs {u v t : ℝ} (hu : 0≤ u) (hv : 0≤ v) (h : u+v≤ t) :
    2*u^2 + 2*v^2 ≤ 2*t^2 := by
  nlinarith [mul_nonneg hu hv,mul_nonneg (sub_nonneg.mpr h) (show 0≤ t+(u+v) by linarith)]

theorem large_bottleneck_close {d t W : ℝ} (hd : (3/4:ℝ)< d) (ht : 0≤ t) (ht' : t≤1/2)
    (hgeo : d^2=(1-t)^2+t^2) (hW : W≤2+d^2+4*t^2) : W≤3 := by
  have hdt : (3/4:ℝ)^2< d^2 := by
    nlinarith [mul_pos (sub_pos.mpr hd) (show 0< d+3/4 by linarith)]
  have ht3 : t≤1/3 := by
    by_contra! H
    nlinarith [mul_nonneg (show 0≤ t-1/3 by linarith) (show 0≤2/3-t by linarith)]
  nlinarith [mul_nonneg ht (show 0≤1/3-t by linarith)]

end QuadraticMST.Boundary

namespace QuadraticMST
noncomputable section
open Triangle (Pt sqDist)

def unitSquare (p : Pt) : Prop := 0≤ p.1 ∧ p.1≤1 ∧ 0≤ p.2 ∧ p.2≤1

def cornersIn (P : Finset Pt) : Prop := (0,0)∈ P ∧ (0,1)∈ P ∧ (1,0)∈ P ∧ (1,1)∈ P

namespace Large

/-- A slightly more convenient budget than the exact extremal root:
t=(sqrt(1-δ))/2 uses all the allowed residual 1-δ at once. -/
theorem exists_budget {δ : ℝ} (h : (3/4:ℝ)^2< δ) (h' : δ≤1) :
    ∃ t : ℝ, 0≤ t ∧ t≤1/3 ∧ (1-t)^2+t^2 ≤ δ ∧ δ+4*t^2=1 := by
  let t := Real.sqrt (1-δ)/2
  have ht : 0≤ t := by dsimp [t]; positivity
  have H : δ+4*t^2=1 := by
    have hh := Real.sq_sqrt (sub_nonneg.mpr h')
    dsimp [t]; linarith only [hh, show (Real.sqrt (1-δ)/2)^2=(Real.sqrt (1-δ))^2/4 by ring]
  have hu : t≤1/3 := by
    by_contra! hT
    nlinarith [mul_pos (show 0< t-1/3 by linarith) (show 0< t+1/3 by linarith)]
  exact ⟨t,ht,hu,by nlinarith [mul_nonneg ht (show 0≤1/3-t by linarith)],H⟩

theorem cap_root {x t δ : ℝ} (hx : x≤1/2) (ht : t≤1/3)
    (hf : (1-t)^2+t^2≤ δ) (H : δ≤(1-x)^2+x^2) : x≤ t := by
  by_contra! h
  nlinarith [mul_pos (show 0< x-t by linarith) (show 0<1-x-t by linarith)]

theorem shared {u v y z t δ : ℝ} (ht : t≤1/3) (hu : u≤ t) (hv : v≤ t)
    (hy : 0≤ y) (hyt : y≤ t) (hz : 0≤ z) (hzt : z≤ t)
    (hf : (1-t)^2+t^2≤ δ) (H : δ≤(1-u-v)^2+(y-z)^2) : u+v≤ t := by
  have bound := mul_nonneg (show 0≤ t+(y-z) by linarith) (show 0≤ t-(y-z) by linarith)
  by_contra! he
  nlinarith [mul_pos (show 0< u+v-t by linarith) (show 0<2-t-u-v by linarith)]

theorem sq_le_sq' {x y : ℝ} (hy : -x≤ y) (hy' : y≤ x) : y^2≤ x^2 := by
  nlinarith [mul_nonneg (show 0≤ x+y by linarith) (show 0≤ x-y by linarith)]

/-- Two opposite-color right-hand corners force a left-half site. -/
theorem left_half {p : Pt} (hp : unitSquare p) {δ : ℝ} (hd : (1/2:ℝ)< δ)
    (h0 : δ≤ sqDist p (1,0)) (h1 : δ≤ sqDist p (1,1)) : p.1 < 1/2 := by
  rcases hp with ⟨a,b,c,e⟩; dsimp [sqDist] at h0 h1
  by_contra! hx
  have H := sq_le_sq' (x:=(1/2:ℝ)) (y:=p.1-1) (by linarith) (by linarith)
  by_cases h : p.2≤1/2
  · nlinarith [sq_le_sq' (x:=(1/2:ℝ)) (y:=p.2) (by linarith) h]
  · nlinarith [sq_le_sq' (x:=(1/2:ℝ)) (y:=p.2-1) (by linarith) (by linarith)]

theorem lower_left_cap {p : Pt} (hp : unitSquare p) {t δ : ℝ} (ht : t≤1/3)
    (hf : (1-t)^2+t^2≤ δ) (hx : p.1≤1/2) (hy : p.2≤ p.1)
    (h : δ≤ sqDist p (1,0)) : p.1≤ t := by
  rcases hp with ⟨a,b,c,e⟩; dsimp [sqDist] at h
  apply cap_root hx ht hf
  nlinarith [sq_le_sq' (y:=p.2) (x:=p.1) (by linarith) hy]

theorem diagonal_midpoint_impossible {A B C D : Pt} {δ t : ℝ} (hd : (3/4:ℝ)^2 < δ) (ht : t≤1/3)
    (hx : -(2*t) ≤ A.1+B.1-C.1-D.1) (hx' : A.1+B.1-C.1-D.1 ≤ 2*t)
    (hy : -(2*t) ≤ A.2+B.2-C.2-D.2) (hy' : A.2+B.2-C.2-D.2 ≤ 2*t)
    (red : sqDist A B≤ δ) (blue : sqDist C D≤ δ)
    (ac : δ≤ sqDist A C) (ad : δ≤ sqDist A D) (bc : δ≤ sqDist B C) (bd : δ≤ sqDist B D) : False := by
  have x := sq_le_sq' hx hx'; have y := sq_le_sq' hy hy'
  have z := sq_le_sq' (x:=(1/3:ℝ)) (y:=t) (by linarith) ht
  have E : sqDist A C + sqDist A D + sqDist B C + sqDist B D =
      sqDist A B + sqDist C D + (A.1+B.1-C.1-D.1)^2 + (A.2+B.2-C.2-D.2)^2 := by dsimp [sqDist]; ring
  nlinarith only [red,blue,ac,ad,bc,bd,E,x,y,z,hd, show (2*t)^2=4*t^2 by ring]

end Large
end
end QuadraticMST

namespace QuadraticMST.Large
noncomputable section
open Classical
open Triangle (Pt sqDist)
open Piece

theorem unit_flipX {p : Pt} (h : unitSquare p) : unitSquare (flipX p) := by
  rcases h with ⟨a,b,c,d⟩; exact ⟨by dsimp [flipX]; linarith,by dsimp [flipX]; linarith,c,d⟩
theorem unit_flipY {p : Pt} (h : unitSquare p) : unitSquare (flipY p) := by
  rcases h with ⟨a,b,c,d⟩; exact ⟨a,b,by dsimp [flipY]; linarith,by dsimp [flipY]; linarith⟩
theorem unit_swap {p : Pt} (h : unitSquare p) : unitSquare (swap p) := by
  rcases h with ⟨a,b,c,d⟩; exact ⟨c,d,a,b⟩

theorem left_side {P : Finset Pt} {δ t : ℝ} (hd : 1/2< δ) (ht : t≤1/3)
    (hf : (1-t)^2+t^2≤ δ) (h0 : (0,0)∈ P) (h1 : (0,1)∈ P)
    (hP : ∀ p∈ P, unitSquare p)
    (hS : ∀ p∈ P, δ≤ sqDist p (1,0) ∧ δ≤ sqDist p (1,1)) :
    ∃ b∈ P, ∃ u∈ P, 0≤ b.1 ∧ b.1≤ t ∧ 0≤ b.2 ∧ b.2≤ b.1 ∧
      0≤ u.1 ∧ u.1≤ t ∧ 0≤1-u.2 ∧ 1-u.2≤ u.1 ∧
      Net.Witness P (1+2*b.1^2+2*u.1^2) := by
  let M := P.filter (fun p=> p.1≤ p.2 ∧ p.1+p.2≤1)
  let B := P.filter (fun p=> p.2≤ p.1)
  let U := P.filter (fun p=>1-p.2≤ p.1)
  have M0 : (0,0)∈ M := by simp [M,h0]
  have M1 : (0,1)∈ M := by simp [M,h1]
  have B0 : (0,0)∈ B := by simp [B,h0]
  have U1 : (0,1)∈ U := by simp [U,h1]
  have Wm : Net.Witness M 1 := side_triangle (fun p hp=> by
    obtain ⟨hm,u,v⟩:=Finset.mem_filter.mp hp
    exact ⟨(hP p hm).1,u,v⟩)
  obtain ⟨b,hb,ab⟩ := Finset.exists_max_image B Prod.fst ⟨_,B0⟩
  obtain ⟨u,hu,au⟩ := Finset.exists_max_image U Prod.fst ⟨_,U1⟩
  obtain ⟨hbP,hb'⟩ := Finset.mem_filter.mp hb
  obtain ⟨huP,hu'⟩ := Finset.mem_filter.mp hu
  have HB := hP b hbP; have HU := hP u huP
  have X (p) (hp:p∈ P) := left_half (hP p hp) hd (hS _ hp).1 (hS _ hp).2
  have bt : b.1≤ t := lower_left_cap HB ht hf (X b hbP).le hb' (hS _ hbP).1
  have ut : u.1≤ t := lower_left_cap (p:=flipY u) (unit_flipY HU) ht hf (X u huP).le hu' (by
    have H := (hS u huP).2; dsimp [flipY,sqDist] at *; nlinarith)
  have Wb : Net.Witness B (2*b.1^2) := lower_square HB.1 (fun p hp=> by
    obtain ⟨hP',hY⟩:=Finset.mem_filter.mp hp
    exact ⟨(hP _ hP').2.2.1,hY,ab p hp⟩)
  have Wu : Net.Witness U (2*u.1^2) := by
    apply unmap flipY flipY_invol flipY_iso
    apply lower_square HU.1
    intro p hp; obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
    obtain ⟨hP',hY⟩:=Finset.mem_filter.mp hq
    exact ⟨sub_nonneg.mpr (hP _ hP').2.2.2,hY,au q hq⟩
  have W := Net.glue (Net.glue Wm Wb M0 B0) Wu (Finset.mem_union_left B M1) U1
  have V : M∪B∪U=P := by
    ext p
    simp only [M,B,U,Finset.mem_union,Finset.mem_filter]
    by_cases h : p.1≤ p.2 <;> by_cases h' : p.1+p.2≤1
    all_goals constructor
    all_goals try tauto
    all_goals intro hp
    all_goals first | exact Or.inr ⟨hp,by linarith⟩ | exact Or.inl (Or.inr ⟨hp,by linarith⟩) | exact Or.inl (Or.inl ⟨hp,h,h'⟩)
  rw [V] at W
  exact ⟨b,hbP,u,huP,HB.1,bt,HB.2.2.1,hb',HU.1,ut,sub_nonneg.mpr HU.2.2.2,hu',W⟩

/-- A pair of adjacent corner pairs on opposite colors. -/
theorem adjacent {L R : Finset Pt} {δ t : ℝ} (hd : 1/2< δ) (ht : t≤1/3)
    (hf : (1-t)^2+t^2≤ δ) (hbudget : δ+4*t^2≤1)
    (l0 : (0,0)∈ L) (l1 : (0,1)∈ L) (r0 : (1,0)∈ R) (r1 : (1,1)∈ R)
    (ul : ∀ p∈ L, unitSquare p) (ur : ∀ p∈ R, unitSquare p)
    (sep : ∀ p∈ L, ∀ q∈ R, δ≤ sqDist p q) :
    ∃ w v : ℝ, Net.Witness L w ∧ Net.Witness R v ∧ w+v+δ≤3 := by
  obtain ⟨b,hb,u,hu,bx,bt,by0,bxy,ux,ut,uy0,uxy,Wl⟩ :=
    left_side hd ht hf l0 l1 ul (fun p hp=>⟨sep _ hp _ r0,sep _ hp _ r1⟩)
  let S := R.image flipX
  have s0 : (0,0)∈ S := Finset.mem_image.mpr ⟨_,r0,by norm_num [flipX]⟩
  have s1 : (0,1)∈ S := Finset.mem_image.mpr ⟨_,r1,by norm_num [flipX]⟩
  have us (p) (hp:p∈ S) : unitSquare p := by obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp; exact unit_flipX (ur _ hq)
  have ss (p) (hp:p∈ S) : δ≤ sqDist p (1,0) ∧ δ≤ sqDist p (1,1) := by
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
    have H0 := sep _ l0 _ hq
    have H1 := sep _ l1 _ hq
    dsimp [sqDist,flipX] at *
    constructor <;> nlinarith
  obtain ⟨c,hc,k,hk,cx,ct,cy0,cxy,kx,kt,ky0,kxy,Wr⟩ := left_side hd ht hf s0 s1 us ss
  have WR : Net.Witness R (1+2*c.1^2+2*k.1^2) := unmap flipX flipX_invol flipX_iso Wr
  obtain ⟨q,hq,Eq⟩:=Finset.mem_image.mp hc
  obtain ⟨p,hp,Ep⟩:=Finset.mem_image.mp hk
  have sc : δ≤(1-b.1-c.1)^2+(b.2-c.2)^2 := by
    rw [←Eq]; have H := sep b hb q hq; dsimp [sqDist,flipX] at *; nlinarith
  have sk : δ≤(1-u.1-k.1)^2+((1-u.2)-(1-k.2))^2 := by
    rw [←Ep]; have H := sep u hu p hp; dsimp [sqDist,flipX] at *; nlinarith
  have Hc := shared ht bt ct by0 (bxy.trans bt) cy0 (cxy.trans ct) hf sc
  have Hk := shared ht ut kt uy0 (uxy.trans ut) ky0 (kxy.trans kt) hf sk
  exact ⟨_,_,Wl,WR,by nlinarith [Boundary.two_attachment_costs bx cx Hc, Boundary.two_attachment_costs ux kx Hk]⟩

end
end QuadraticMST.Large

namespace QuadraticMST.Large
noncomputable section
open Classical
open Triangle (Pt sqDist)
open Piece

theorem one_corner_box {P : Finset Pt} {δ t : ℝ} (hd : 1/2< δ) (ht : t≤1/3)
    (hf : (1-t)^2+t^2≤ δ) (h0 : (0,0)∈ P) (hP : ∀ p∈ P, unitSquare p)
    (hS : ∀ p∈ P, δ≤ sqDist p (1,0) ∧ δ≤ sqDist p (1,1) ∧ δ≤ sqDist p (0,1)) :
    ∃ a∈ P, ∃ b∈ P, 0≤ a.1 ∧ a.1≤ t ∧ 0≤ b.2 ∧ b.2≤ t ∧ a.2≤ t ∧ b.1≤ t ∧
      Net.Witness P (2*(a.1^2+b.2^2)) := by
  have coords (p) (hp:p∈ P) : p.1≤ t ∧ p.2≤ t := by
    obtain ⟨x,y,z⟩:=hS _ hp
    have hx := left_half (hP _ hp) hd x y
    have z' : δ≤ sqDist (swap p) (1,0) := by dsimp [sqDist,swap] at z ⊢; nlinarith
    have y' : δ≤ sqDist (swap p) (1,1) := by dsimp [sqDist,swap] at y ⊢; nlinarith
    have hy : p.2<1/2 := left_half (unit_swap (hP _ hp)) hd z' y'
    rcases le_total p.2 p.1 with H|H
    · have hh := lower_left_cap (hP _ hp) ht hf hx.le H x; exact ⟨hh,H.trans hh⟩
    · have hh := lower_left_cap (p:=swap p) (unit_swap (hP _ hp)) ht hf hy.le H z'; exact ⟨H.trans hh,hh⟩
  obtain ⟨a,ha,hmx⟩:=Finset.exists_max_image P Prod.fst ⟨_,h0⟩
  obtain ⟨b,hb,hmy⟩:=Finset.exists_max_image P Prod.snd ⟨_,h0⟩
  exact ⟨a,ha,b,hb,(hP _ ha).1,(coords _ ha).1,(hP _ hb).2.2.1,(coords _ hb).2,
    (coords _ ha).2,(coords _ hb).1,
    rectangle (hP _ ha).1 (hP _ hb).2.2.1 h0
      (fun p hp=>⟨(hP _ hp).1,hmx p hp,(hP _ hp).2.2.1,hmy p hp⟩)⟩

theorem lower_right_depth {p : Pt} (hP : unitSquare p) {δ t : ℝ} (hd : 1/2< δ)
    (ht : t≤1/3) (hf : (1-t)^2+t^2≤ δ) (h : δ≤ sqDist p (0,0))
    (hdom : p.1+p.2≤1) (hY : p.2≤ p.1) : 1-p.1≤ t := by
  dsimp [sqDist] at h
  have hx : 1/2< p.1 := by
    by_contra! he
    obtain ⟨a,b,c,d⟩ := hP
    nlinarith [sq_le_sq' (x:=(1/2:ℝ)) (y:=p.1) (by linarith) he,
      sq_le_sq' (x:=(1/2:ℝ)) (y:=p.2) (by linarith) (by linarith)]
  apply cap_root (show 1-p.1≤1/2 by linarith) ht hf
  obtain ⟨a,b,c,d⟩:=hP
  nlinarith [sq_le_sq' (x:=1-p.1) (y:=p.2) (by linarith) (by linarith)]

theorem three_corners {P : Finset Pt} {δ t : ℝ} (hd : 1/2< δ) (ht : t≤1/3)
    (hf : (1-t)^2+t^2≤ δ) (r0 : (1,0)∈ P) (r1 : (0,1)∈ P)
    (hP : ∀ p∈ P, unitSquare p) (hS : ∀ p∈ P, δ≤ sqDist p (0,0)) :
    ∃ b∈ P, ∃ u∈ P, 0≤1-b.1 ∧ 1-b.1≤ t ∧ 0≤ b.2 ∧ b.2≤1-b.1 ∧
      0≤1-u.2 ∧ 1-u.2≤ t ∧ 0≤ u.1 ∧ u.1≤1-u.2 ∧
      Net.Witness P (2 + 2*(1-b.1)^2 + 2*(1-u.2)^2) := by
  let M := P.filter (fun p=>1≤ p.1+p.2)
  let B := P.filter (fun p=> p.1+p.2≤1 ∧ p.2≤ p.1)
  let U := P.filter (fun p=> p.1+p.2≤1 ∧ p.1≤ p.2)
  have M0 : (1,0)∈ M := by simp [M,r0]
  have M1 : (0,1)∈ M := by simp [M,r1]
  have B0 : (1,0)∈ B := by simp [B,r0]
  have U1 : (0,1)∈ U := by simp [U,r1]
  have Wm : Net.Witness M 2 := opposite_triangle (fun p hp=> by
    obtain ⟨hP',hg⟩:=Finset.mem_filter.mp hp
    exact ⟨(hP _ hP').2.1,(hP _ hP').2.2.2,hg⟩)
  obtain ⟨b,hb,ab⟩:= Finset.exists_max_image B (fun p=>1-p.1) ⟨_,B0⟩
  obtain ⟨u,hu,au⟩:= Finset.exists_max_image U (fun p=>1-p.2) ⟨_,U1⟩
  obtain ⟨hbP,hsb,hb'⟩:=Finset.mem_filter.mp hb
  obtain ⟨huP,hsu,hu'⟩:=Finset.mem_filter.mp hu
  have bt := lower_right_depth (hP _ hbP) hd ht hf (hS b hbP) hsb hb'
  have ut : 1-u.2≤ t := lower_right_depth (p:=swap u) (unit_swap (hP _ huP)) hd ht hf
    (by have hh:=hS _ huP; dsimp [sqDist,swap] at hh ⊢; nlinarith)
    (by dsimp [swap]; linarith) hu'
  have Wb : Net.Witness B (2*(1-b.1)^2) := by
    apply unmap flipX flipX_invol flipX_iso
    apply lower_square (sub_nonneg.mpr (hP _ hbP).2.1)
    intro p hp; obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
    obtain ⟨hP',hg,hh⟩:=Finset.mem_filter.mp hq
    exact ⟨(hP _ hP').2.2.1,by dsimp [flipX]; linarith,ab q hq⟩
  have Wu : Net.Witness U (2*(1-u.2)^2) := by
    apply unmap swap swap_invol swap_iso
    apply unmap flipX flipX_invol flipX_iso
    apply lower_square (sub_nonneg.mpr (hP _ huP).2.2.2)
    intro p hp; obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨hP',hg,hh⟩:=Finset.mem_filter.mp hq
    exact ⟨(hP _ hP').1,by dsimp [flipX,swap]; linarith,au q hq⟩
  have W := Net.glue (Net.glue Wm Wb M0 B0) Wu (Finset.mem_union_left B M1) U1
  have V : M∪B∪U=P := by
    ext p; have HH:=le_total p.1 p.2; have SS:=le_total 1 (p.1+p.2)
    simp only [M,B,U,Finset.mem_union,Finset.mem_filter]; tauto
  rw [V] at W
  exact ⟨b,hbP,u,huP,sub_nonneg.mpr (hP _ hbP).2.1,bt,(hP _ hbP).2.2.1,
    by linarith,sub_nonneg.mpr (hP _ huP).2.2.2,ut,(hP _ huP).1,by linarith,W⟩

theorem singleton_corner {L R : Finset Pt} {δ t : ℝ} (hd : 1/2< δ) (ht : t≤1/3)
    (hf : (1-t)^2+t^2≤ δ) (hbudget : δ+4*t^2≤1)
    (l0 : (0,0)∈ L) (r0 : (1,0)∈ R) (r1 : (0,1)∈ R) (r2 : (1,1)∈ R)
    (ul : ∀ p∈ L, unitSquare p) (ur : ∀ p∈ R, unitSquare p)
    (sep : ∀ p∈ L, ∀ q∈ R, δ≤ sqDist p q) :
    ∃ w v : ℝ, Net.Witness L w ∧ Net.Witness R v ∧ w+v+δ≤3 := by
  obtain ⟨a,ha,b,hb,an,at',bn,bt,ay,bx,Wl⟩ := one_corner_box hd ht hf l0 ul
    (fun p hp=>⟨sep _ hp _ r0,sep _ hp _ r2,sep _ hp _ r1⟩)
  obtain ⟨c,hc,k,hk,cn,ct,cy,cxy,kn,kt,kx,kxy,Wr⟩ := three_corners hd ht hf r0 r1 ur
    (fun p hp=>(sep _ l0 _ hp).trans_eq (KTree.sqDist_comm _ _))
  have hc' : δ≤(1-a.1-(1-c.1))^2+(a.2-c.2)^2 := by
    have H:=sep _ ha _ hc; dsimp [sqDist] at H; nlinarith
  have hk' : δ≤(1-b.2-(1-k.2))^2+(b.1-k.1)^2 := by
    have H:=sep _ hb _ hk; dsimp [sqDist] at H; nlinarith
  have ac := shared ht at' ct (ul _ ha).2.2.1 ay cy (cxy.trans ct) hf hc'
  have bu := shared ht bt kt (ul _ hb).1 bx kx (kxy.trans kt) hf hk'
  exact ⟨_,_,Wl,Wr,by nlinarith [Boundary.two_attachment_costs an cn ac,
    Boundary.two_attachment_costs bn kn bu]⟩

end
end QuadraticMST.Large

namespace QuadraticMST.KTree
noncomputable section
open Classical
open Triangle (Pt sqDist)

/-- Maximal clusters at squared connection radius s. Leaves are always
returned as singleton active components. -/
def active (s : ℝ) : KTree → Finset (Finset Pt)
| .leaf p => {{p}}
| .fork L R a b => if sqDist a b ≤ s then {L.points ∪ R.points} else active s L ∪ active s R

/-- Active component of the given site (used only on sites of the tree). -/
def owner (s : ℝ) (p : Pt) : KTree → Finset Pt
| .leaf q => {q}
| .fork L R a b =>
  if sqDist a b ≤ s then L.points ∪ R.points else
  if p∈ L.points then owner s p L else owner s p R

theorem active_nonempty {s : ℝ} {T : KTree} {C : Finset Pt} (h : C ∈ active s T) :
    C.Nonempty := by
  induction T with
  | leaf p => rw [Finset.mem_singleton.mp h]; exact Finset.singleton_nonempty p
  | fork L R a b hL hR =>
    dsimp [active] at h
    split at h
    · simp only [Finset.mem_singleton] at h; rw [h]; exact (points_nonempty L).mono Finset.subset_union_left
    · rcases Finset.mem_union.mp h with h|h; exact hL h; exact hR h

theorem active_subset {s : ℝ} {T : KTree} {C : Finset Pt} (h : C ∈ active s T) : C⊆ T.points := by
  induction T with
  | leaf p => rw [Finset.mem_singleton.mp h]; exact Finset.Subset.rfl
  | fork L R a b hL hR =>
    dsimp [active] at h
    split at h
    · rw [Finset.mem_singleton.mp h]; exact Finset.Subset.rfl
    · rcases Finset.mem_union.mp h with h|h
      · exact (hL h).trans Finset.subset_union_left
      · exact (hR h).trans Finset.subset_union_right

theorem owner_mem_active (s : ℝ) (p : Pt) (T : KTree) : owner s p T ∈ active s T := by
  induction T with
  | leaf q => simp [active,owner]
  | fork L R a b hl hr =>
    by_cases h : sqDist a b≤ s
    · simp [active,owner,h]
    · by_cases hl' : p∈ L.points <;> simp [active,owner,h,hl',hl,hr]

theorem site_mem_owner {s : ℝ} {p : Pt} {T : KTree} (hp : p∈ points T) : p∈ owner s p T := by
  induction T with
  | leaf q => exact hp
  | fork L R a b hl hr =>
    by_cases h : sqDist a b≤ s
    · simpa only [owner,if_pos h,points] using hp
    · rcases Finset.mem_union.mp hp with hL|hR
      · simp [owner,h,hL,hl hL]
      · by_cases H : p∈ L.points
        · simp [owner,h,H,hl H]
        · simp [owner,h,H,hr hR]

theorem close_same_owner {s : ℝ} {p q : Pt} {T : KTree} (hg : Valid T)
    (hp : p∈ points T) (hq : q∈ points T) (hd : sqDist p q≤ s) : owner s p T = owner s q T := by
  induction T with
  | leaf t => rfl
  | fork L R a b hL hR =>
    by_cases h : sqDist a b≤ s
    · simp [owner,h]
    · rcases hg with ⟨gL,gR,_,_,_,_,_,H⟩
      rcases Finset.mem_union.mp hp with hp|hp <;> rcases Finset.mem_union.mp hq with hq|hq
      · simp [owner,h,hp,hq,hL gL hp hq]
      · exact (h ((H p hp q hq).trans hd)).elim
      · exact (h ((H q hq p hp).trans (by simpa [sqDist_comm q p] using hd))).elim
      · have ha : p∉ L.points := fun he => h ((H p he q hq).trans hd)
        have hb : q∉ L.points := fun he => h ((H q he p hp).trans (by simpa [sqDist_comm q p] using hd))
        simp [owner,h,ha,hb,hR gR hp hq]

theorem owner_mono {s t : ℝ} (h : s≤ t) (p : Pt) (T : KTree) :
    owner s p T ⊆ owner t p T := by
  induction T with
  | leaf q => rfl
  | fork L R a b hl hr =>
    by_cases h₁ : sqDist a b≤ s
    · simp [owner,h₁,h₁.trans h]
    · by_cases h₂ : sqDist a b≤ t
      · simp only [owner,if_neg h₁,if_pos h₂]
        split
        · exact (active_subset (owner_mem_active _ _ _)).trans Finset.subset_union_left
        · exact (active_subset (owner_mem_active _ _ _)).trans Finset.subset_union_right
      · by_cases H : p∈ L.points <;> simp [owner,h₁,h₂,H,hl,hr]

theorem site_active_eq_owner {s : ℝ} {T : KTree} (hg : Valid T) {P : Finset Pt} (hP : P∈ active s T)
    {p : Pt} (hp : p∈ P) : P = owner s p T := by
  induction T with
  | leaf q => exact Finset.mem_singleton.mp hP
  | fork L R a b hl hr =>
    by_cases h : sqDist a b≤ s
    · simpa [active,owner,h] using hP
    · rw [active,if_neg h] at hP
      rcases Finset.mem_union.mp hP with hP|hP
      · have hmem := active_subset hP hp
        simpa [owner,h,hmem] using hl hg.1 hP
      · have hmem := active_subset hP hp
        have H : p∉ L.points := fun hm => Finset.disjoint_left.mp hg.2.2.2.2.1 hm hmem
        simpa [owner,h,H] using hr hg.2.1 hP

/-- Sum of squared-radius increments (factor π/4 suppressed) for the
entire finite hierarchy of normal sectors. -/
def annularBudget (top : ℝ) : KTree → ℝ
| .leaf _ => top
| .fork L R a b =>
    (top-sqDist a b) + annularBudget (sqDist a b) L + annularBudget (sqDist a b) R

theorem annularBudget_eq (top : ℝ) (T : KTree) : annularBudget top T = top+cost T := by
  induction T generalizing top with
  | leaf p => simp [annularBudget,cost]
  | fork L R a b hl hr => rw [annularBudget,hl,hr,cost]; ring

end
end QuadraticMST.KTree

namespace QuadraticMST.Large
noncomputable section
open Classical
open Triangle (Pt sqDist)
open Piece

/-- The radius graph on S, at *squared* connection radius δ, is connected. -/
def connAt (S : Finset Pt) (δ : ℝ) : Prop :=
  ∀ f : Pt→Prop, (∀ x∈ S, ∀ y∈ S, sqDist x y≤ δ → (f x ↔ f y)) →
    ∀ x∈ S, ∀ y∈ S, f x ↔ f y

theorem tree_connAt (T : KTree) (hg : T.Valid) {δ : ℝ} (h : T.height≤ δ) : connAt T.points δ := by
  induction T with
  | leaf p => simp [KTree.points, connAt]
  | fork L R a b hl hr =>
    rcases hg with ⟨hL,hR,ha,hb,hs,hl',hr',hs'⟩
    intro f hf
    have HL := hl hL (hl'.trans h) f (fun x hx y hy H=> hf x (Finset.mem_union_left _ hx) y (Finset.mem_union_left _ hy) H)
    have HR := hr hR (hr'.trans h) f (fun x hx y hy H=> hf x (Finset.mem_union_right _ hx) y (Finset.mem_union_right _ hy) H)
    have H := hf a (Finset.mem_union_left _ ha) b (Finset.mem_union_right _ hb) h
    have K (x) (hx:x∈ L.points∪R.points) : f x ↔ f a := (Finset.mem_union.mp hx).elim
      (fun h=> HL x h a ha) (fun h=>(HR x h b hb).trans H.symm)
    exact fun x hx y hy=>(K _ hx).trans (K _ hy).symm

theorem nearest_corner {p : Pt} (h : unitSquare p) :
    sqDist p (0,0)≤1/2 ∨ sqDist p (1,0)≤1/2 ∨ sqDist p (0,1)≤1/2 ∨ sqDist p (1,1)≤1/2 := by
  rcases h with ⟨h0,h1,h2,h3⟩
  dsimp [sqDist]
  by_cases U : p.1≤1/2 <;> by_cases V : p.2≤1/2
  · left; nlinarith [sq_le_sq' (x:=(1/2:ℝ)) (y:=p.1) (by linarith) U,sq_le_sq' (x:=(1/2:ℝ)) (y:=p.2) (by linarith) V]
  · right; right; left; nlinarith [sq_le_sq' (x:=(1/2:ℝ)) (y:=p.1) (by linarith) U,
      sq_le_sq' (x:=(1/2:ℝ)) (y:=p.2-1) (by linarith) (by linarith)]
  · right; left; nlinarith [sq_le_sq' (x:=(1/2:ℝ)) (y:=p.1-1) (by linarith) (by linarith),sq_le_sq' (x:=(1/2:ℝ)) (y:=p.2) (by linarith) V]
  · right; right; right; nlinarith [sq_le_sq' (x:=(1/2:ℝ)) (y:=p.1-1) (by linarith) (by linarith),sq_le_sq' (x:=(1/2:ℝ)) (y:=p.2-1) (by linarith) (by linarith)]

structure CutData (L R : Finset Pt) (δ : ℝ) : Prop where
  nonemptyL : L.Nonempty
  nonemptyR : R.Nonempty
  unitL : ∀ p∈ L, unitSquare p
  unitR : ∀ p∈ R, unitSquare p
  sep : ∀ x∈ L, ∀ y∈ R, δ≤ sqDist x y
  connL : connAt L δ
  connR : connAt R δ

theorem CutData.symm {L R : Finset Pt} {δ : ℝ} (H : CutData L R δ) : CutData R L δ :=
  ⟨H.nonemptyR,H.nonemptyL,H.unitR,H.unitL,fun x hx y hy=>(H.sep y hy x hx).trans_eq (KTree.sqDist_comm _ _),H.connR,H.connL⟩

theorem CutData.map {L R : Finset Pt} {δ : ℝ} (H : CutData L R δ) (f : Pt→Pt)
    (iso : ∀ x y, sqDist (f x) (f y) = sqDist x y) (unit : ∀ {p}, unitSquare p → unitSquare (f p)) :
    CutData (L.image f) (R.image f) δ := by
  have conn (S : Finset Pt) (h : connAt S δ) : connAt (S.image f) δ := by
    intro g hg x hx y hy
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hx; obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hy
    exact h (g ∘ f) (fun u hu v hv he=> hg _ (Finset.mem_image_of_mem _ hu)
      _ (Finset.mem_image_of_mem _ hv) (by simpa [iso] using he)) a ha b hb
  refine ⟨H.nonemptyL.image f,H.nonemptyR.image f,?_,?_,?_,conn _ H.connL,conn _ H.connR⟩
  · intro q hq; obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq; exact unit (H.unitL _ hp)
  · intro q hq; obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq; exact unit (H.unitR _ hp)
  · intro x hx y hy; obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hx; obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hy
    simpa [iso] using H.sep a ha b hb

def PairBound (L R : Finset Pt) (δ : ℝ) :=
  ∃ u v : ℝ, Net.Witness L u ∧ Net.Witness R v ∧ u+v+δ≤3

theorem PairBound.symm {L R : Finset Pt} {δ : ℝ} (h : PairBound L R δ) : PairBound R L δ := by
  obtain ⟨u,v,hL,hR,h⟩:=h; exact ⟨v,u,hR,hL,by linarith⟩

theorem PairBound.unmap {L R : Finset Pt} {δ : ℝ} (f : Pt→Pt) (hf : ∀ p, f (f p)=p)
    (iso : ∀ x y, sqDist (f x) (f y)=sqDist x y) (h : PairBound (L.image f) (R.image f) δ) :
    PairBound L R δ := by
  obtain ⟨u,v,hL,hR,he⟩:=h; exact ⟨u,v,Piece.unmap f hf iso hL,Piece.unmap f hf iso hR,he⟩

theorem mem_image_iff {P : Finset Pt} {f:Pt→Pt} (hf : ∀p, f (f p)=p) (p : Pt) :
    p∈ P.image f ↔ f p∈ P := by
  constructor
  · intro h; obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp h; simpa [hf] using hq
  · intro h; exact Finset.mem_image.mpr ⟨f p,h,hf p⟩

/-- If all corners belong to one color the other color is empty once the
cross separation is greater than sqrt(1/2). -/
theorem not_all_right {L R : Finset Pt} {δ : ℝ} (h : CutData L R δ)
    (hd : 1/2< δ) (c : cornersIn R) : False := by
  obtain ⟨p,hp⟩:=h.nonemptyL
  obtain ⟨a,b,k,d⟩:=c
  rcases nearest_corner (h.unitL _ hp) with e|e|e|e
  · linarith [h.sep p hp _ a]
  · linarith [h.sep p hp _ k]
  · linarith [h.sep p hp _ b]
  · linarith [h.sep p hp _ d]

end
end QuadraticMST.Large

namespace QuadraticMST.Large
noncomputable section
open Classical
open Triangle (Pt sqDist)

theorem crossing_pair {P : Finset Pt} {δ : ℝ} (hc : connAt P δ) (f : Pt→Prop)
    {u v : Pt} (hu : u∈ P) (hv : v∈ P) (fu : f u) (fv : ¬f v) :
    ∃ a∈ P, ∃ b∈ P, f a ∧ ¬f b ∧ sqDist a b≤ δ := by
  by_contra H
  have K (a) (ha:a∈ P) (b) (hb:b∈ P) (h:sqDist a b≤ δ) : f a↔f b := by
    constructor
    · intro A; by_contra B; exact H ⟨a,ha,b,hb,A,B,h⟩
    · intro B; by_contra A; exact H ⟨b,hb,a,ha,B,A,by simpa [KTree.sqDist_comm b a] using h⟩
  exact fv ((hc f K u hu v hv).mp fu)

theorem diag_boxes {p : Pt} (hs : unitSquare p) {t δ : ℝ} (ht : t≤1/3)
    (hd : 1/2< δ) (hf : (1-t)^2+t^2≤ δ)
    (h0 : δ≤ sqDist p (1,0)) (h1 : δ≤ sqDist p (0,1)) :
    (p.1≤ t ∧ p.2≤ t) ∨ (1-t≤ p.1 ∧ 1-t≤ p.2) := by
  have H (q : Pt) (hq : unitSquare q) (x : q.1≤1/2) (y:q.2≤1/2)
      (a:δ≤ sqDist q (1,0)) (b:δ≤ sqDist q (0,1)) : q.1≤ t ∧ q.2≤ t := by
    rcases le_total q.2 q.1 with h|h
    · have hh := lower_left_cap hq ht hf x h a; exact ⟨hh,h.trans hh⟩
    · have uu : unitSquare (q.2,q.1) := ⟨hq.2.2.1,hq.2.2.2,hq.1,hq.2.1⟩
      have bb : δ≤ sqDist (q.2,q.1) (1,0) := by dsimp [sqDist] at b ⊢; nlinarith
      have hh : q.2≤ t := lower_left_cap uu ht hf y h bb; exact ⟨h.trans hh,hh⟩
  obtain ⟨lx,ux,ly,uy⟩:=hs
  by_cases X : p.1≤1/2 <;> by_cases Y : p.2≤1/2
  · exact Or.inl (H p ⟨lx,ux,ly,uy⟩ X Y h0 h1)
  · dsimp [sqDist] at h1
    exfalso; nlinarith [sq_le_sq' (x:=(1/2:ℝ)) (y:=p.1) (by linarith) X,
      sq_le_sq' (x:=(1/2:ℝ)) (y:=p.2-1) (by linarith) (by linarith)]
  · dsimp [sqDist] at h0
    exfalso; nlinarith [sq_le_sq' (x:=(1/2:ℝ)) (y:=p.1-1) (by linarith) (by linarith),
      sq_le_sq' (x:=(1/2:ℝ)) (y:=p.2) (by linarith) Y]
  · let q : Pt := (1-p.1,1-p.2)
    have uq : unitSquare q := by unfold unitSquare; dsimp [q]; exact ⟨by linarith,by linarith,by linarith,by linarith⟩
    have h := H q uq (by dsimp [q]; linarith) (by dsimp [q]; linarith)
      (by dsimp [q,sqDist] at h1 ⊢; nlinarith) (by dsimp [q,sqDist] at h0 ⊢; nlinarith)
    dsimp [q] at h; exact Or.inr ⟨by linarith [h.1],by linarith [h.2]⟩

/-- Alternating corner colors are excluded without topology. Extract one
short edge crossing the two corner boxes in each color, then use the
four-point midpoint identity. -/
theorem no_diagonal {L R : Finset Pt} {δ t : ℝ} (H : CutData L R δ)
    (hd : (3/4:ℝ)^2< δ) (ht0 : 0≤ t) (ht : t≤1/3) (hf : (1-t)^2+t^2≤ δ)
    (l0 : (0,0)∈ L) (l1 : (1,1)∈ L) (r0 : (0,1)∈ R) (r1 : (1,0)∈ R) : False := by
  have d2 : 1/2< δ := by nlinarith
  have bl (p) (hp:p∈ L) := diag_boxes (H.unitL p hp) ht d2 hf (H.sep _ hp _ r1) (H.sep _ hp _ r0)
  have br (p) (hp:p∈ R) : (p.1≤ t ∧ 1-p.2≤ t) ∨ (1-t≤ p.1 ∧ 1-t≤1-p.2) := by
    have U := H.unitR p hp
    have V : unitSquare (p.1,1-p.2) := ⟨U.1,U.2.1,sub_nonneg.mpr U.2.2.2,by linarith [U.2.2.1]⟩
    have h0 := H.sep _ l0 _ hp; have h1 := H.sep _ l1 _ hp
    exact diag_boxes V ht d2 hf (by dsimp [sqDist] at h1 ⊢; nlinarith) (by dsimp [sqDist] at h0 ⊢; nlinarith)
  obtain ⟨a,ha,b,hb,ax,bx,ab⟩:=crossing_pair H.connL (fun p=> p.1≤ t) l0 l1 ht0 (by dsimp; linarith)
  obtain ⟨c,hc,d,hD,cx,dx,cd⟩:=crossing_pair H.connR (fun p=> p.1≤ t) r0 r1 ht0 (by dsimp; linarith)
  have aa := (bl a ha).resolve_right (by rintro ⟨u,v⟩; linarith)
  have bb := (bl b hb).resolve_left (fun z=> bx z.1)
  have cc := (br c hc).resolve_right (by rintro ⟨u,v⟩; linarith)
  have dd := (br d hD).resolve_left (fun z=> dx z.1)
  obtain ⟨a0,a1,a2,a3⟩:=H.unitL _ ha; obtain ⟨b0,b1,b2,b3⟩:=H.unitL _ hb
  obtain ⟨c0,c1,c2,c3⟩:=H.unitR _ hc; obtain ⟨d0,d1,d2p,d3⟩:=H.unitR _ hD
  obtain ⟨al,at'⟩:=aa; obtain ⟨bu,bt⟩:=bb; obtain ⟨cl,ct⟩:=cc; obtain ⟨du,dt⟩:=dd
  exact diagonal_midpoint_impossible hd ht (by linarith) (by linarith) (by linarith) (by linarith)
    ab cd (H.sep _ ha _ hc) (H.sep _ ha _ hD) (H.sep _ hb _ hc) (H.sep _ hb _ hD)

end
end QuadraticMST.Large

namespace QuadraticMST.Large
noncomputable section
open Classical
open Triangle (Pt sqDist)
open Piece

theorem canonical_single {L R : Finset Pt} {δ : ℝ} (H : CutData L R δ) (hd : (3/4:ℝ)^2< δ)
    (l0 : (0,0)∈ L) (r0 : (1,0)∈ R) (r1 : (0,1)∈ R) (r2 : (1,1)∈ R) : PairBound L R δ := by
  have hδ := H.sep _ l0 _ r0; norm_num [sqDist] at hδ
  obtain ⟨t,ht,ht',hf,hb⟩:=exists_budget hd hδ
  exact singleton_corner (by nlinarith) ht' hf hb.le l0 r0 r1 r2 H.unitL H.unitR H.sep

theorem canonical_adj {L R : Finset Pt} {δ : ℝ} (H : CutData L R δ) (hd : (3/4:ℝ)^2< δ)
    (l0 : (0,0)∈ L) (l1 : (0,1)∈ L) (r0 : (1,0)∈ R) (r1 : (1,1)∈ R) : PairBound L R δ := by
  have hδ:=H.sep _ l0 _ r0; norm_num [sqDist] at hδ
  obtain ⟨t,ht,ht',hf,hb⟩:=exists_budget hd hδ
  exact adjacent (by nlinarith) ht' hf hb.le l0 l1 r0 r1 H.unitL H.unitR H.sep

theorem canonical_diag {L R : Finset Pt} {δ : ℝ} (H : CutData L R δ) (hd : (3/4:ℝ)^2< δ)
    (l0 : (0,0)∈ L) (l1 : (1,1)∈ L) (r0 : (0,1)∈ R) (r1 : (1,0)∈ R) : PairBound L R δ := by
  have hδ:=H.sep _ l0 _ r1; norm_num [sqDist] at hδ
  obtain ⟨t,ht,ht',hf,hb⟩:=exists_budget hd hδ
  exact (no_diagonal H hd ht ht' hf l0 l1 r0 r1).elim

def reflect (x y : Bool) (p : Pt) : Pt :=
  (if x then 1-p.1 else p.1, if y then 1-p.2 else p.2)

theorem reflect_inv (x y : Bool) (p : Pt) : reflect x y (reflect x y p)=p := by
  cases x <;> cases y <;> simp [reflect]

theorem reflect_iso (x y : Bool) (p q : Pt) : sqDist (reflect x y p) (reflect x y q)=sqDist p q := by
  cases x <;> cases y <;> dsimp [reflect,sqDist] <;> ring

theorem reflect_unit (x y : Bool) {p : Pt} (h : unitSquare p) : unitSquare (reflect x y p) := by
  obtain ⟨a,b,c,d⟩:=h
  cases x <;> cases y <;> dsimp [unitSquare,reflect] <;> exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem single_at {L R : Finset Pt} {δ : ℝ} (H : CutData L R δ) (hd : (3/4:ℝ)^2< δ)
    (x y : Bool) (l0 : reflect x y (0,0)∈ L) (r0 : reflect x y (1,0)∈ R)
    (r1 : reflect x y (0,1)∈ R) (r2 : reflect x y (1,1)∈ R) : PairBound L R δ := by
  let I := reflect x y
  have hh := reflect_inv x y
  have h := H.map I (reflect_iso x y) (reflect_unit x y)
  exact PairBound.unmap I hh (reflect_iso x y) (canonical_single h hd
    ((mem_image_iff hh _).mpr l0) ((mem_image_iff hh _).mpr r0)
    ((mem_image_iff hh _).mpr r1) ((mem_image_iff hh _).mpr r2))

theorem adj_bottom {L R : Finset Pt} {δ : ℝ} (H : CutData L R δ) (hd : (3/4:ℝ)^2< δ)
    (l0 : (0,0)∈ L) (l1 : (1,0)∈ L) (r0 : (0,1)∈ R) (r1 : (1,1)∈ R) : PairBound L R δ := by
  have h := H.map swap swap_iso unit_swap
  exact PairBound.unmap swap swap_invol swap_iso (canonical_adj h hd
    ((mem_image_iff swap_invol _).mpr l0) ((mem_image_iff swap_invol _).mpr l1)
    ((mem_image_iff swap_invol _).mpr r0) ((mem_image_iff swap_invol _).mpr r1))

theorem pair_bound {L R : Finset Pt} {δ : ℝ} (H : CutData L R δ) (hd : (3/4:ℝ)^2< δ)
    (hc : cornersIn (L∪R)) : PairBound L R δ := by
  obtain ⟨c00,c01,c10,c11⟩:=hc
  rcases Finset.mem_union.mp c00 with h00|h00 <;>
    rcases Finset.mem_union.mp c01 with h01|h01 <;>
    rcases Finset.mem_union.mp c10 with h10|h10 <;>
    rcases Finset.mem_union.mp c11 with h11|h11
  · exact (not_all_right H.symm (by nlinarith) ⟨h00,h01,h10,h11⟩).elim
  · exact (single_at H.symm hd true true (by simpa [reflect] using h11) (by simpa [reflect] using h01) (by simpa [reflect] using h10) (by simpa [reflect] using h00)).symm
  · exact (single_at H.symm hd true false (by simpa [reflect] using h10) (by simpa [reflect] using h00) (by simpa [reflect] using h11) (by simpa [reflect] using h01)).symm
  · exact canonical_adj H hd h00 h01 h10 h11
  · exact (single_at H.symm hd false true (by simpa [reflect] using h01) (by simpa [reflect] using h11) (by simpa [reflect] using h00) (by simpa [reflect] using h10)).symm
  · exact adj_bottom H hd h00 h10 h01 h11
  · exact canonical_diag H hd h00 h11 h01 h10
  · exact single_at H hd false false (by simpa [reflect] using h00) (by simpa [reflect] using h10) (by simpa [reflect] using h01) (by simpa [reflect] using h11)
  · exact (single_at H.symm hd false false (by simpa [reflect] using h00) (by simpa [reflect] using h10) (by simpa [reflect] using h01) (by simpa [reflect] using h11)).symm
  · exact (canonical_diag H.symm hd h00 h11 h01 h10).symm
  · exact (adj_bottom H.symm hd h00 h10 h01 h11).symm
  · exact single_at H hd false true (by simpa [reflect] using h01) (by simpa [reflect] using h11) (by simpa [reflect] using h00) (by simpa [reflect] using h10)
  · exact (canonical_adj H.symm hd h00 h01 h10 h11).symm
  · exact single_at H hd true false (by simpa [reflect] using h10) (by simpa [reflect] using h00) (by simpa [reflect] using h11) (by simpa [reflect] using h01)
  · exact single_at H hd true true (by simpa [reflect] using h11) (by simpa [reflect] using h01) (by simpa [reflect] using h10) (by simpa [reflect] using h00)
  · exact (not_all_right H (by nlinarith) ⟨h00,h01,h10,h11⟩).elim

/-- Complete large-bottleneck branch. This constructs a potentially cheaper
network than the tree used only to obtain the final separation cut. -/
theorem large_bottleneck {T : KTree} (hg : T.Valid) (hu : ∀ p∈ T.points, unitSquare p)
    (hc : cornersIn T.points) (hd : (3/4:ℝ)^2< T.height) : Net.Witness T.points 3 := by
  cases T with
  | leaf p => norm_num [KTree.height] at hd
  | fork L R a b =>
    rcases hg with ⟨vl,vr,ha,hb,dis,hl,hr,sep⟩
    let δ := sqDist a b
    have H : CutData L.points R.points δ := ⟨KTree.points_nonempty _,KTree.points_nonempty _,
      fun p hp=> hu p (Finset.mem_union_left _ hp),fun p hp=> hu p (Finset.mem_union_right _ hp),
      sep,tree_connAt _ vl hl,tree_connAt _ vr hr⟩
    obtain ⟨w,v,hw,hv,h⟩ := pair_bound H hd hc
    exact Net.witness_mono (Net.bridge hw hv ha hb) h

end
end QuadraticMST.Large

namespace QuadraticMST.Sector
open Triangle (Pt sqDist)
open KTree
noncomputable section
open Classical

def dot (v p : Pt) : ℝ := v.1*p.1+v.2*p.2

/-- Normal support, with a fixed tie-break by the two coordinates of the site. -/
def priority (v p : Pt) : Lex (ℝ × Lex Pt) := toLex (dot v p,toLex p)

def Supports (C : Finset Pt) (v p : Pt) : Prop := ∀ q∈ C, priority v q ≤ priority v p

theorem supports_exists (C : Finset Pt) (hc : C.Nonempty) (v : Pt) :
    ∃ p∈ C, Supports C v p := Finset.exists_max_image _ _ hc

theorem supports_mono {C D : Finset Pt} {v p : Pt} (h : C⊆ D) (hs : Supports D v p) :
    Supports C v p := fun q hq => hs q (h hq)

theorem priority_inj (v : Pt) : Function.Injective (priority v) := by
  intro p q h
  exact congrArg (fun x : Lex (ℝ × Lex Pt) => ofLex (ofLex x).2) h

theorem supports_unique {C : Finset Pt} {v p q : Pt} (hp : p∈ C) (hq : q∈ C)
    (h : Supports C v p) (h' : Supports C v q) : p=q :=
  priority_inj _ (le_antisymm (h' _ hp) (h _ hq))

theorem supports_dot {C : Finset Pt} {v p : Pt} (h : Supports C v p) {q : Pt} (hq : q∈ C) :
    dot v q ≤ dot v p := by
  rcases Prod.Lex.toLex_le_toLex.mp (h _ hq) with H|H
  · exact H.le
  · exact H.1.le

theorem supports_scale {C : Finset Pt} {v p : Pt} {k : ℝ} (hk : 0< k) :
    Supports C (k*v.1,k*v.2) p ↔ Supports C v p := by
  have H (q : Pt) : dot (k*v.1,k*v.2) q = k*dot v q := by dsimp [dot];ring
  simp only [Supports,priority,Prod.Lex.toLex_le_toLex,H,
    mul_lt_mul_iff_right₀ hk,mul_right_inj' hk.ne']

/-- Squared connection scale of an offset. -/
def scale (v : Pt) : ℝ := 4*(v.1^2+v.2^2)

def MarkedBy (T : KTree) (top : ℝ) (p y : Pt) : Prop :=
  p∈ T.points ∧ scale (y-p)< top ∧ Supports (owner (scale (y-p)) p T) (y-p) p

def marks (T : KTree) (top : ℝ) : Set Pt := {y | ∃ p, MarkedBy T top p y}

theorem nearest {T : KTree} (hg : T.Valid) {top : ℝ} {p q y : Pt}
    (hp : MarkedBy T top p y) (hq : q∈ T.points) (hne : p≠q) :
    sqDist y p < sqDist y q := by
  by_cases h : q∈ owner (scale (y-p)) p T
  · have hm := supports_dot hp.2.2 h
    have hpos : 0 < sqDist p q := by
      rcases p with ⟨px,py⟩; rcases q with ⟨qx,qy⟩
      have h : px≠qx ∨ py≠qy := by by_contra! he; exact hne (Prod.ext he.1 he.2)
      rcases h with h|h
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr h))
    dsimp [dot] at hm; dsimp [sqDist] at hpos ⊢; nlinarith
  · have ht : scale (y-p) < sqDist p q := by
      by_contra! hc
      exact h ((close_same_owner hg hp.1 hq hc).symm ▸ site_mem_owner hq)
    dsimp [sqDist,scale] at ht ⊢
    nlinarith [sq_nonneg (p.1+q.1-2*y.1),sq_nonneg (p.2+q.2-2*y.2)]

theorem marked_unique {T : KTree} (hg : T.Valid) {a b : ℝ} {p q y : Pt}
    (hp : MarkedBy T a p y) (hq : MarkedBy T b q y) : p=q := by
  by_contra H
  exact (nearest hg hp hq.1 H).asymm (nearest hg hq hp.1 (Ne.symm H))

end
end QuadraticMST.Sector

namespace QuadraticMST.Sector
open Triangle (Pt sqDist)
open KTree
noncomputable section
open Classical

inductive View | bottom | top | left | right

def loc : View → Pt → Pt
| .bottom,p => p
| .top,p => (p.1,1-p.2)
| .left,p => (p.2,p.1)
| .right,p => (p.2,1-p.1)

def unloc : View → Pt → Pt
| .bottom,p => p
| .top,p => (p.1,1-p.2)
| .left,p => (p.2,p.1)
| .right,p => (1-p.2,p.1)

def pull : View → Pt → Pt
| .bottom,p => p
| .top,p => (p.1,-p.2)
| .left,p => (p.2,p.1)
| .right,p => (-p.2,p.1)

@[simp] theorem view_inv (i : View) (p : Pt) : loc i (unloc i p)=p := by
  cases i <;> cases p <;> simp [loc,unloc]

@[simp] theorem view_inv' (i : View) (p : Pt) : unloc i (loc i p)=p := by
  cases i <;> cases p <;> simp [loc,unloc]

theorem view_sub (i : View) (y p : Pt) : pull i (loc i y-loc i p)=y-p := by
  cases i <;> ext <;> simp [pull,loc]

theorem view_scale (i : View) (v : Pt) : scale (pull i v)=scale v := by cases i <;> simp [pull,scale,add_comm]

theorem view_scalar (i : View) (k : ℝ) (v : Pt) :
    pull i (k*v.1,k*v.2)=(k*(pull i v).1,k*(pull i v).2) := by
  cases i <;> simp [pull]

theorem view_dot (i : View) (v p q : Pt) :
    dot (pull i v) q ≤ dot (pull i v) p ↔ dot v (loc i q) ≤ dot v (loc i p) := by
  cases i <;> dsimp [pull,dot,loc] <;> constructor <;> intro H <;> nlinarith

theorem view_sqDist (i : View) (p q : Pt) : sqDist (loc i p) (loc i q)=sqDist p q := by
  cases i <;> dsimp [loc,sqDist] <;> ring

def inSquare (p : Pt) : Prop := 0≤ p.1 ∧ p.1≤1 ∧ 0≤ p.2 ∧ p.2≤1

theorem view_square (i : View) {p : Pt} (hp : inSquare p) : inSquare (loc i p) := by
  rcases hp with ⟨hx,hx',hy,hy'⟩
  cases i <;> dsimp [loc,inSquare] <;> exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem view_corners (i : View) {P : Finset Pt}
    (hc : (0,0)∈ P ∧ (0,1)∈ P ∧ (1,0)∈ P ∧ (1,1)∈ P) :
    unloc i (0,0)∈ P ∧ unloc i (1,0)∈ P := by
  cases i <;> simp only [unloc,sub_zero] <;> tauto

/-- The slopes of all normals supporting a fixed component at a fixed site
are well-defined in every oriented side coordinate system. -/
def slopes (i : View) (C : Finset Pt) (p : Pt) (l u : ℝ) : Set ℝ :=
  {α | l≤ α ∧ α≤ u ∧ Supports C (pull i (α,-1)) p}

theorem slope_disjoint (i : View) (C : Finset Pt) (l u : ℝ) :
    Set.PairwiseDisjoint (↑C) (fun p=> slopes i C p l u) := by
  intro p hp q hq hn; apply Set.disjoint_left.mpr; intro α ha hb
  exact hn (supports_unique hp hq ha.2.2 hb.2.2)

end
end QuadraticMST.Sector

namespace QuadraticMST.Sector
open Triangle (Pt)
open MeasureTheory ENNReal
noncomputable section

def disc (t : ℝ) : Set Pt := {v | 4*(v.1^2+v.2^2)< t}

theorem disc_measurable (t : ℝ) : MeasurableSet (disc t) :=
  measurableSet_lt (by fun_prop) measurable_const

theorem disc_vol {t : ℝ} (ht : 0≤ t) :
    volume (disc t)=ENNReal.ofReal (Real.pi*t/4) := by
  rw [← Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv]
  have hr := Real.sqrt_nonneg (t/4)
  have hsq := Real.sq_sqrt (show 0≤ t/4 by positivity)
  have HE : Complex.measurableEquivRealProd ⁻¹' disc t = Metric.ball 0 (Real.sqrt (t/4)) := by
    ext z
    change 4*(z.re^2+z.im^2)< t ↔ dist z 0< Real.sqrt (t/4)
    rw [dist_zero_right]
    have hz := Complex.sq_norm z
    rw [Complex.normSq_apply] at hz
    have hn := norm_nonneg z
    constructor
    · intro h
      by_contra! hh
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (add_nonneg hn hr)]
    · intro h
      nlinarith [mul_pos (sub_pos.mpr h) (by linarith : 0 < Real.sqrt (t/4) + ‖z‖)]
  rw [HE,Complex.volume_ball,←ENNReal.ofReal_pow hr]
  rw [hsq,show (NNReal.pi : ℝ≥0∞)=ENNReal.ofReal Real.pi from (ENNReal.ofReal_coe_nnreal (p:=NNReal.pi)).symm]
  rw [←ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

def annulus (lo hi : ℝ) : Set Pt := disc hi \ disc lo

theorem annulus_vol {lo hi : ℝ} (hlo : 0≤ lo) (hh : lo≤ hi) :
    volume (annulus lo hi)=ENNReal.ofReal (Real.pi*(hi-lo)/4) := by
  have hinc : disc lo ⊆ disc hi := fun _ hx => lt_of_lt_of_le hx hh
  rw [annulus,measure_sdiff hinc (disc_measurable _).nullMeasurableSet
    (by rw [disc_vol hlo]; finiteness),disc_vol (hlo.trans hh),disc_vol hlo,
    ← ENNReal.ofReal_sub _ (by positivity)]
  congr 1
  ring

end
end QuadraticMST.Sector

namespace QuadraticMST.Sector
noncomputable section
open Classical
open MeasureTheory
open Triangle (Pt sqDist)

theorem loc_preserving (i : View) : MeasurePreserving (loc i) (volume : Measure Pt) volume := by
  let μ : Measure ℝ := volume
  have I := MeasurePreserving.id μ
  have J : MeasurePreserving (fun t : ℝ=>1-t) μ μ := μ.measurePreserving_sub_left 1
  have S : MeasurePreserving Prod.swap (μ.prod μ) (μ.prod μ) := Measure.measurePreserving_swap
  cases i with
  | bottom => exact MeasurePreserving.id _
  | top => exact I.prod J
  | left => exact S
  | right => exact (I.prod J).comp S

theorem unloc_measurable (i : View) : Measurable (unloc i) := by
  cases i with
  | bottom => exact measurable_id
  | top => change Measurable (fun p : Pt=>(p.1,1-p.2)); fun_prop
  | left => exact measurable_swap
  | right => change Measurable (fun p : Pt=>(1-p.2,p.1)); fun_prop

def sideStrip : Set Pt := {p | 0≤ p.1 ∧ p.1≤1 ∧ p.2<0}

def physicalSide (i : View) (A : Set Pt) : Set Pt := A ∩ (loc i) ⁻¹' sideStrip

theorem physical_volume (i : View) {A : Set Pt} (hA : MeasurableSet A) :
    volume (physicalSide i A)=volume ((unloc i) ⁻¹' A ∩ sideStrip) := by
  have hS : MeasurableSet sideStrip := (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter (measurableSet_lt measurable_snd measurable_const))
  have eq : physicalSide i A = (loc i) ⁻¹' ((unloc i) ⁻¹' A ∩ sideStrip) := by
    ext y; simp [physicalSide,Set.mem_preimage,view_inv']
  rw [eq]
  exact (loc_preserving i).measure_preimage (((unloc_measurable i) hA).inter hS).nullMeasurableSet

def squareBox : Set Pt := Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1

theorem square_volume : volume squareBox=1 := by
  change (volume.prod volume) ((Set.Icc (0:ℝ) 1) ×ˢ Set.Icc (0:ℝ) 1)=1
  simp only [Measure.prod_prod,Real.volume_Icc]; norm_num

abbrev CI := Bool×Bool
def endpt (b : Bool) : ℝ := if b then 1 else 0
def cornerPt (i : CI) : Pt := (endpt i.1,endpt i.2)
def ray (b : Bool) : Set ℝ := if b then Set.Ioi 0 else Set.Iio 0
def quadrant (i : CI) : Set Pt := ray i.1 ×ˢ ray i.2
def sourceCorner (i : CI) (t : ℝ) : Set Pt := disc t ∩ quadrant i
def physicalCorner (i : CI) (t : ℝ) : Set Pt := (fun p : Pt => p - cornerPt i) ⁻¹' sourceCorner i t

theorem corner_volume (i : CI) (t : ℝ) : volume (physicalCorner i t)=volume (sourceCorner i t) := by
  simp [physicalCorner,sub_eq_add_neg]

theorem ray_measurable (b : Bool) : MeasurableSet (ray b) := by cases b <;> simp [ray]
theorem source_measurable (i : CI) (t : ℝ) : MeasurableSet (sourceCorner i t) :=
  (disc_measurable _).inter ((ray_measurable _).prod (ray_measurable _))

theorem ray_index {i j : Bool} {x : ℝ} (hi : x∈ ray i) (hj : x∈ ray j) : i=j := by
  cases i <;> cases j <;> simp_all [ray] <;> linarith

theorem all_corners_volume (t : ℝ) :
    volume (⋃ i∈(Finset.univ : Finset CI),physicalCorner i t) ≤ volume (disc t) := by
  have hd : Set.PairwiseDisjoint (↑(Finset.univ : Finset CI)) (fun i=> sourceCorner i t) := by
    intro i _ j _ ne
    apply Set.disjoint_left.mpr
    intro p hp hq
    exact ne (Prod.ext (ray_index hp.2.1 hq.2.1) (ray_index hp.2.2 hq.2.2))
  calc
    _ ≤ ∑ i∈(Finset.univ : Finset CI), volume (physicalCorner i t) := measure_biUnion_finset_le _ _
    _ = ∑ i∈(Finset.univ : Finset CI), volume (sourceCorner i t) := by simp only [corner_volume]
    _ = volume (⋃ i∈(Finset.univ : Finset CI), sourceCorner i t) :=
      (measure_biUnion_finset hd (fun i _=> source_measurable _ _)).symm
    _ ≤ volume (disc t) := measure_mono (Set.iUnion₂_subset fun _ _=> Set.inter_subset_left)

/-- If y is on the exterior side of the selected endpoint of [0,1], that
endpoint is no farther away than any coordinate of an owner in the square. -/
theorem exterior_coord {b : Bool} {y p : ℝ} (h : y-endpt b ∈ ray b) (hp : 0≤ p) (hp' : p≤1) :
    (y-endpt b)^2 ≤ (y-p)^2 := by
  cases b with
  | false =>
    simp [endpt,ray] at h ⊢
    nlinarith [mul_nonneg hp (le_of_lt (neg_pos.mpr h)), sq_nonneg p]
  | true =>
    simp [endpt,ray] at h ⊢
    nlinarith [mul_nonneg (sub_nonneg.mpr hp') (show 0≤ y-1 by linarith),sq_nonneg (1-p)]

theorem exterior_at {T : KTree} {top : ℝ} (hsq : ∀p∈ T.points,inSquare p)
    {y : Pt} (hm : y∈ marks T top) (i : CI)
    (hx : y.1-endpt i.1 ∈ ray i.1) (hy : y.2-endpt i.2 ∈ ray i.2) :
    y∈ physicalCorner i top := by
  obtain ⟨p,hp⟩:=hm
  obtain ⟨a,b,c,d⟩:=hsq p hp.1
  refine ⟨?_,hx,hy⟩
  change 4*((y.1-endpt i.1)^2+(y.2-endpt i.2)^2)< top
  have h := hp.2.1
  change 4*((y.1-p.1)^2+(y.2-p.2)^2)< top at h
  linarith [exterior_coord hx a b,exterior_coord hy c d]

def allSides (A : Set Pt) : Set Pt := physicalSide .bottom A ∪
    (physicalSide .top A ∪ (physicalSide .left A ∪ physicalSide .right A))

theorem mark_cover {T : KTree} {top : ℝ} (hsq : ∀p∈ T.points,inSquare p) :
    marks T top ⊆ squareBox ∪ (allSides (marks T top) ∪
      ⋃ i∈(Finset.univ : Finset CI),physicalCorner i top) := by
  intro y hy
  have hc (i : CI) (hx : y.1-endpt i.1∈ ray i.1) (h' : y.2-endpt i.2∈ ray i.2) :
      y∈ (⋃ i∈(Finset.univ : Finset CI),physicalCorner i top) :=
    Set.mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,exterior_at hsq hy i hx h'⟩
  rcases lt_or_ge y.1 0 with xneg | xlo
  · rcases lt_or_ge y.2 0 with yneg | ylo
    · exact Or.inr (Or.inr (hc (false,false) (by simpa [endpt,ray] using xneg) (by simpa [endpt,ray] using yneg)))
    · rcases le_or_gt y.2 1 with yhi | ypos
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨hy,ylo,yhi,xneg⟩))))
      · exact Or.inr (Or.inr (hc (false,true) (by simpa [endpt,ray] using xneg) (by simpa [endpt,ray] using sub_pos.mpr ypos)))
  · rcases le_or_gt y.1 1 with xhi | xpos
    · rcases lt_or_ge y.2 0 with yneg | ylo
      · exact Or.inr (Or.inl (Or.inl ⟨hy,xlo,xhi,yneg⟩))
      · rcases le_or_gt y.2 1 with yhi | ypos
        · exact Or.inl ⟨⟨xlo,xhi⟩,ylo,yhi⟩
        · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨hy,xlo,xhi,sub_neg.mpr ypos⟩)))
    · rcases lt_or_ge y.2 0 with yneg | ylo
      · exact Or.inr (Or.inr (hc (true,false) (by simpa [endpt,ray] using sub_pos.mpr xpos) (by simpa [endpt,ray] using yneg)))
      · rcases le_or_gt y.2 1 with yhi | ypos
        · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr ⟨hy,ylo,yhi,sub_neg.mpr xpos⟩))))
        · exact Or.inr (Or.inr (hc (true,true) (by simpa [endpt,ray] using sub_pos.mpr xpos) (by simpa [endpt,ray] using sub_pos.mpr ypos)))

theorem allSides_volume {A : Set Pt} (hA : MeasurableSet A)
    (h : ∀V,volume ((unloc V) ⁻¹' A ∩ sideStrip)≤ ENNReal.ofReal (1/3)) :
    volume (allSides A) ≤ ENNReal.ofReal (4/3) := by
  have H (V) : volume (physicalSide V A)≤ ENNReal.ofReal (1/3) := (physical_volume V hA).trans_le (h V)
  unfold allSides
  calc
    _ ≤ volume (physicalSide .bottom A) + (volume (physicalSide .top A) +
        (volume (physicalSide .left A) + volume (physicalSide .right A))) := by
      exact (measure_union_le _ _).trans (add_le_add le_rfl ((measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))))
    _ ≤ ENNReal.ofReal (1/3)+(ENNReal.ofReal (1/3)+(ENNReal.ofReal (1/3)+ENNReal.ofReal (1/3))) :=
        add_le_add (H _) (add_le_add (H _) (add_le_add (H _) (H _)))
    _ = ENNReal.ofReal ((1/3 : ℝ)+(1/3+(1/3+1/3))) := by
      rw [ENNReal.ofReal_add (by norm_num) (by norm_num),
        ENNReal.ofReal_add (by norm_num) (by norm_num),ENNReal.ofReal_add (by norm_num) (by norm_num)]
    _ = _ := by congr 1; norm_num

theorem cost_le_of_volumes (T : KTree) (hsq : ∀p∈ T.points,inSquare p)
    (hm : MeasurableSet (marks T T.height))
    (hmass : volume (marks T T.height)=ENNReal.ofReal (Real.pi*(T.height+T.cost)/4))
    (hstrip : ∀ V, volume ((unloc V) ⁻¹' marks T T.height ∩
      {p : Pt | 0≤ p.1 ∧ p.1≤1 ∧ p.2<0}) ≤ ENNReal.ofReal (1/3)) : T.cost≤3 := by
  have ht : 0≤ T.height := by cases T with | leaf p=> exact le_rfl | fork L R a b=> exact Triangle.sqDist_nonneg _ _
  have hv : volume (marks T T.height) ≤ 1 + (ENNReal.ofReal (4/3)+volume (disc T.height)) := by
    calc
      _ ≤ _ := measure_mono (mark_cover hsq)
      _ ≤ volume squareBox + (volume (allSides (marks T T.height)) +
          volume (⋃ i∈(Finset.univ : Finset CI),physicalCorner i T.height)) :=
        (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
      _ ≤ _ := add_le_add square_volume.le (add_le_add (allSides_volume hm hstrip) (all_corners_volume _))
  rw [hmass,disc_vol ht,← ENNReal.ofReal_one,← ENNReal.ofReal_add (by norm_num : (0:ℝ)≤4/3) (by positivity),
    ← ENNReal.ofReal_add (by norm_num : (0:ℝ)≤1) (by positivity),ENNReal.ofReal_le_ofReal_iff (by positivity)] at hv
  by_contra! H
  nlinarith [Real.pi_gt_d2,mul_pos (show 0< T.cost-3 by linarith) Real.pi_pos]

end
end QuadraticMST.Sector

namespace QuadraticMST.Sector
open Triangle (Pt sqDist)
open KTree
noncomputable section
open Classical

abbrev hzero : ℝ := 17/64
abbrev outerRad : ℝ := 3/8

def cornerComp (V : View) (T : KTree) (x : ℝ) : Finset Pt :=
  owner ((2*hzero)^2) (unloc V (x,0)) T

/-- At heights >=17/64 every marked strip point comes from one of two
*fixed* components, and from its appropriate bounded half of the slope line. -/
theorem slice_witness {T : KTree} (hg : T.Valid) (V : View)
    (hsquare : ∀p∈ T.points,inSquare p)
    (hlc : unloc V (0,0) ∈ T.points) (hrc : unloc V (1,0) ∈ T.points)
    {top h s K : ℝ} (ht : top≤(3/4:ℝ)^2) (hh : hzero≤ h)
    (hs : 0≤ s) (hs' : s≤1) (hy : unloc V (s,-h)∈ marks T top)
    (hbound : ∀α:ℝ,h^2*(1+α^2)≤ outerRad^2 → |α|≤ K) :
    ∃p : Pt, ∃α : ℝ, 0< h+(loc V p).2 ∧ h+(loc V p).2≤ outerRad ∧
      s=(loc V p).1+(h+(loc V p).2)*α ∧
      ((p∈ cornerComp V T 0 ∧ α∈ slopes V (cornerComp V T 0) p 0 K) ∨
       (p∈ cornerComp V T 1 ∧ α∈ slopes V (cornerComp V T 1) p (-K) 0)) := by
  obtain ⟨p,hp⟩ := hy
  let z : Pt := unloc V (s,-h)
  let x := (loc V p).1
  let y := (loc V p).2
  have e : loc V z=(s,-h) := view_inv ..
  obtain ⟨hx,hx',hpy,hpy'⟩ := view_square V (hsquare p hp.1)
  change 0≤ x at hx;change x≤1 at hx'; change 0≤ y at hpy
  have hsp : scale (z-p)=4*((s-x)^2+(h+y)^2) := by
    rw [←view_sub V z p, view_scale,e]; dsimp [scale,x,y];ring
  have hdist : sqDist (x,y) (s,-h)≤ outerRad^2 := by
    have H := hp.2.1
    change scale (z-p)< top at H; rw [hsp] at H
    dsimp [sqDist,outerRad]; nlinarith
  have hpos : 0< h+y := by dsimp [hzero] at hh;linarith
  have htall : h+y≤ outerRad := by
    dsimp [sqDist,outerRad] at hdist ⊢
    by_contra! H
    nlinarith [sq_nonneg (x-s),mul_pos (sub_pos.mpr H) (by linarith : 0< h+y+3/8)]
  let α := (s-x)/(h+y)
  have hcoord : s=x+(h+y)*α := by dsimp [α];field_simp;ring
  have hvec : z-p=((h+y)*(pull V (α,-1)).1,(h+y)*(pull V (α,-1)).2) := by
    rw [←view_sub V z p,e,←view_scalar]
    apply congrArg (pull V); apply Prod.ext <;> dsimp <;> change _=_ <;> dsimp [x,y] at hcoord ⊢ <;> linarith
  have hsupp : Supports (owner (scale (z-p)) p T) (pull V (α,-1)) p := by
    have HA := hp.2.2
    change Supports (owner (scale (z-p)) p T) (z-p) p at HA
    exact (supports_scale hpos).mp (show Supports (owner (scale (z-p)) p T) _ p from by
      conv at HA => arg 2; rw [hvec]
      exact HA)
  have hmon : (2*hzero)^2≤ scale (z-p) := by
    rw [hsp]; have hh₀ : 0≤ hzero := by norm_num [hzero]
    nlinarith [sq_nonneg (s-x),mul_nonneg (show 0≤ h+y-hzero by linarith) (show 0≤ h+y+hzero by linarith)]
  have hfixed : Supports (owner ((2*hzero)^2) p T) (pull V (α,-1)) p :=
    supports_mono (owner_mono hmon p T) hsupp
  have hbnd := abs_le.mp (hbound _ (Boundary.owner_radius (by dsimp [hzero] at hh;linarith) hpy hcoord hdist))
  refine ⟨p,α,hpos,htall,hcoord,?_⟩
  have fixed (c : ℝ) (hc : unloc V (c,0)∈ T.points) (hd : sqDist (x,y) (c,0)≤(2*hzero)^2) :
      p∈ cornerComp V T c ∧ Supports (cornerComp V T c) (pull V (α,-1)) p ∧ α*c ≤ α*x-y := by
    have h₁ : sqDist p (unloc V (c,0))≤(2*hzero)^2 := by
      rw [←view_sqDist V,view_inv]; exact hd
    have hh' : owner ((2*hzero)^2) p T = cornerComp V T c := close_same_owner hg hp.1 hc h₁
    have hf : Supports (cornerComp V T c) (pull V (α,-1)) p := hh' ▸ hfixed
    have he := (view_dot V (α,-1) p (unloc V (c,0))).mp (supports_dot hf (site_mem_owner hc))
    rw [view_inv] at he
    refine ⟨hh' ▸ site_mem_owner hp.1,hf,?_⟩
    dsimp [dot] at he; dsimp [x,y]; linarith
  rcases Boundary.corner_owner hx hx' hpy (show hzero+y≤3/8 from (add_le_add hh (le_refl y)).trans htall) (le_refl hzero) with H|H
  · obtain ⟨hm,hf,he⟩ := fixed 0 hlc H
    exact Or.inl ⟨hm,Boundary.left_slope hx hpy (by dsimp [hzero] at hh;linarith) hs hcoord (by linarith),
      hbnd.2,hf⟩
  · obtain ⟨hm,hf,he⟩ := fixed 1 hrc H
    exact Or.inr ⟨hm,hbnd.1,Boundary.right_slope hx' hpy (by dsimp [hzero] at hh;linarith) hs' hcoord (by linarith),hf⟩
end
end QuadraticMST.Sector

namespace QuadraticMST.Sector
open MeasureTheory
noncomputable section
open Classical

theorem affine_image_vol (x : ℝ) {k : ℝ} (hk : 0< k) (S : Set ℝ) :
    volume ((fun z => x+k*z) '' S) = ENNReal.ofReal k * volume S := by
  have e : ((fun z => x+k*z) '' S) = (fun y:ℝ => y-x) ⁻¹' ((fun z:ℝ => k⁻¹*z) ⁻¹' S) := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      simpa only [Set.mem_preimage,add_sub_cancel_left,inv_mul_cancel_left₀ hk.ne'] using hz
    · intro h; exact ⟨k⁻¹*(y-x),h,by change x+k*(k⁻¹*(y-x))=y;rw [mul_inv_cancel_left₀ hk.ne'];ring⟩
  rw [e,show (fun y : ℝ=> y-x)=(fun y:ℝ=> y+ -x) by rfl,measure_preimage_add_right,
    Real.volume_preimage_mul_left (inv_ne_zero hk.ne'),inv_inv,abs_of_pos hk]

/-- A family of disjoint sets of slopes, affine-expanded by a factor at most
R (one slope set per supporting site). The physical coordinate pieces need
not themselves be disjoint for this upper bound. -/
theorem affine_pieces_bound {ι : Type*} (I : Finset ι) (S : ι→Set ℝ) (x k : ι→ℝ)
    {A : Set ℝ} {R : ℝ}
    (hS : ∀ i∈ I, MeasurableSet (S i))
    (hd : Set.PairwiseDisjoint (↑I) S) (hsub : ∀ i ∈ I,S i ⊆ A)
    (hk : ∀i∈ I, 0< k i ∧ k i≤ R) :
    volume (⋃ i∈ I, (fun t => x i+k i*t) '' S i) ≤ ENNReal.ofReal R * volume A := by
  calc
    _ ≤ ∑ i∈ I,volume ((fun t=> x i+k i*t) '' S i) := measure_biUnion_finset_le _ _
    _ ≤ ∑ i∈ I,ENNReal.ofReal R*volume (S i) := by
        apply Finset.sum_le_sum;intro i hi
        rw [affine_image_vol _ (hk i hi).1]
        gcongr
        exact (hk i hi).2
    _ = ENNReal.ofReal R * volume (⋃ i∈ I,S i) := by rw [measure_biUnion_finset hd hS,Finset.mul_sum]
    _ ≤ _ := by gcongr;exact Set.iUnion₂_subset hsub

/-- Fubini for a horizontal band, needing only an upper bound on slice lengths. -/
theorem band_bound (A : Set (ℝ×ℝ)) (hA : MeasurableSet A) {a b w : ℝ} (hw : 0≤ w)
    (_hab : a≤ b) (hband : ∀p∈ A, a≤ p.2 ∧ p.2≤ b)
    (hwidth : ∀y, a≤ y → y≤ b → volume ((fun x:ℝ=>(x,y)) ⁻¹' A)≤ ENNReal.ofReal w) :
    volume A ≤ ENNReal.ofReal (w*(b-a)) := by
  change (volume.prod volume) A ≤ _
  rw [Measure.prod_apply_symm hA,ENNReal.ofReal_mul hw]
  calc
    _ ≤ ∫⁻ y:ℝ, (Set.Icc a b).indicator (fun _ => ENNReal.ofReal w) y := by
        apply lintegral_mono; intro y; by_cases h : y∈ Set.Icc a b
        · simpa only [Set.indicator_of_mem h] using hwidth y h.1 h.2
        · have he : (fun x:ℝ => (x,y)) ⁻¹' A=∅ := by
            apply Set.eq_empty_iff_forall_notMem.mpr; intro x hx
            exact h (hband (x,y) hx)
          simp [he,Set.indicator_of_notMem h]
    _ = _ := by rw [lintegral_indicator measurableSet_Icc,lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc]

end
end QuadraticMST.Sector

namespace QuadraticMST.Sector
open Triangle (Pt sqDist)
open KTree
noncomputable section
open Classical

def fanPiece (C : Finset Pt) (lo hi : ℝ) (p : Pt) : Set Pt :=
    {v | lo≤ scale v ∧ scale v< hi ∧ Supports C v p}

def shell (C : Finset Pt) (lo hi : ℝ) : Set Pt :=
    ⋃ p ∈ C, (fun y => y-p) ⁻¹' fanPiece C lo hi p

@[simp] theorem mem_shell {C : Finset Pt} {lo hi : ℝ} {y : Pt} : y∈ shell C lo hi ↔
    ∃ p∈ C, lo≤ scale (y-p) ∧ scale (y-p)< hi ∧ Supports C (y-p) p := by
  simp only [shell,fanPiece,Set.mem_iUnion,Set.mem_preimage,Set.mem_ofPred_eq, exists_prop]

theorem scale_nonneg (v : Pt) : 0≤ scale v := by dsimp [scale];positivity

theorem leaf_marks (p : Pt) (top : ℝ) : marks (.leaf p) top=shell {p} 0 top := by
  ext y
  simp only [marks,Set.mem_ofPred_eq,MarkedBy,points,owner,mem_shell]
  constructor
  · rintro ⟨q,hq,h₁,h₂⟩; exact ⟨q,hq,scale_nonneg _,h₁,h₂⟩
  · rintro ⟨q,hq,_,h₁,h₂⟩;exact ⟨q,hq,h₁,h₂⟩

variable {L R : KTree} {a b : Pt} {top : ℝ}

theorem parent_shell {p y : Pt} (hp : p∈(points (KTree.fork L R a b))) (hlo : (sqDist a b)≤ scale (y-p))
    (hhi : scale (y-p)< top) (hs : Supports (points (KTree.fork L R a b)) (y-p) p) : MarkedBy (KTree.fork L R a b) top p y := by
  exact ⟨hp,hhi,by simpa only [owner,if_pos hlo,points] using hs⟩

theorem parent_left (ht : (sqDist a b)≤ top) {p y : Pt} (hp : MarkedBy L (sqDist a b) p y) : MarkedBy (KTree.fork L R a b) top p y := by
  exact ⟨Finset.mem_union_left _ hp.1,lt_of_lt_of_le hp.2.1 ht,by
    simpa only [owner,if_neg (not_le.mpr hp.2.1),if_pos hp.1] using hp.2.2⟩

theorem parent_right (hg : (Valid (KTree.fork L R a b))) (ht : (sqDist a b)≤ top) {p y : Pt} (hp : MarkedBy R (sqDist a b) p y) :
    MarkedBy (KTree.fork L R a b) top p y := by
  have hl : p∉ L.points := fun h => Finset.disjoint_left.mp hg.2.2.2.2.1 h hp.1
  exact ⟨Finset.mem_union_right _ hp.1,lt_of_lt_of_le hp.2.1 ht,by
    simpa only [owner,if_neg (not_le.mpr hp.2.1),if_neg hl] using hp.2.2⟩

theorem fork_marks (hg : (Valid (KTree.fork L R a b))) (ht : (sqDist a b)≤ top) :
    marks (KTree.fork L R a b) top = shell (points (KTree.fork L R a b)) (sqDist a b) top ∪ (marks L (sqDist a b) ∪ marks R (sqDist a b)) := by
  ext y;constructor
  · rintro ⟨p,hp⟩
    by_cases h : (sqDist a b)≤ scale (y-p)
    · exact Or.inl (mem_shell.mpr ⟨p,hp.1,h,hp.2.1,by simpa only [owner,if_pos h,points] using hp.2.2⟩)
    · right; rcases Finset.mem_union.mp hp.1 with hL|hR
      · exact Or.inl ⟨p,hL,lt_of_not_ge h,by simpa only [owner,if_neg h,if_pos hL] using hp.2.2⟩
      · have hn : p∉ L.points := fun hh => Finset.disjoint_left.mp hg.2.2.2.2.1 hh hR
        exact Or.inr ⟨p,hR,lt_of_not_ge h,by simpa only [owner,if_neg h,if_neg hn] using hp.2.2⟩
  · rintro (hs|⟨p,hp⟩|⟨p,hp⟩)
    · obtain ⟨p,hp,h₁,h₂,h₃⟩ := mem_shell.mp hs
      exact ⟨p,parent_shell hp h₁ h₂ h₃⟩
    · exact ⟨p,parent_left ht hp⟩
    · exact ⟨p,parent_right hg ht hp⟩

theorem fork_disjoint (hg : (Valid (KTree.fork L R a b))) (ht : (sqDist a b)≤ top) :
    Disjoint (shell (points (KTree.fork L R a b)) (sqDist a b) top) (marks L (sqDist a b) ∪ marks R (sqDist a b)) ∧ Disjoint (marks L (sqDist a b)) (marks R (sqDist a b)) := by
  constructor
  · apply Set.disjoint_left.mpr
    intro y hy
    obtain ⟨p,hp,hl,hu,hs⟩ := mem_shell.mp hy
    have h₁ := parent_shell hp hl hu hs
    rintro (⟨q,hq⟩|⟨q,hq⟩)
    · have h₂ := parent_left (L:=L) (R:=R) ht hq
      have HE := marked_unique hg h₁ h₂
      exact (not_lt_of_ge hl) (HE ▸ hq.2.1)
    · have h₂ := parent_right hg ht hq
      have HE := marked_unique hg h₁ h₂
      exact (not_lt_of_ge hl) (HE ▸ hq.2.1)
  · apply Set.disjoint_left.mpr; rintro y ⟨p,hp⟩ ⟨q,hq⟩
    have HE := marked_unique hg (parent_left ht hp) (parent_right hg ht hq)
    exact Finset.disjoint_left.mp hg.2.2.2.2.1 hp.1 (HE ▸ hq.1)

end
end QuadraticMST.Sector

namespace QuadraticMST.Sector
open Triangle (Pt sqDist)
open MeasureTheory KTree
noncomputable section
open Classical

theorem supports_measurable (C : Finset Pt) (p : Pt) : MeasurableSet {v | Supports C v p} := by
  have he : {v | Supports C v p} = ⋂ q∈ C, {v : Pt | priority v q ≤ priority v p} := by ext; simp [Supports]
  rw [he];apply Finset.measurableSet_biInter _; intro q hq
  by_cases h : toLex q ≤ toLex p
  · have hs : {v : Pt | priority v q ≤ priority v p}={v | dot v q ≤ dot v p} := by
      ext v
      change (toLex (dot v q,toLex q) ≤ toLex (dot v p,toLex p)) ↔ _
      rw [Prod.Lex.toLex_le_toLex]
      simp only [h,and_true]
      change (dot v q < dot v p ∨ dot v q = dot v p) ↔ dot v q ≤ dot v p
      exact ⟨fun H => H.elim LT.lt.le Eq.le,fun hh => lt_or_eq_of_le hh⟩
    rw [hs]; apply measurableSet_le <;> unfold dot <;> fun_prop
  · have hs : {v : Pt | priority v q ≤ priority v p}={v | dot v q < dot v p} := by
      ext v
      change (toLex (dot v q,toLex q) ≤ toLex (dot v p,toLex p)) ↔ _
      rw [Prod.Lex.toLex_le_toLex]; simp [h]
    rw [hs]; apply measurableSet_lt <;> unfold dot <;> fun_prop

theorem fan_measurable (C : Finset Pt) (lo hi : ℝ) (p : Pt) : MeasurableSet (fanPiece C lo hi p) := by
  have hm : Measurable scale := by unfold scale;fun_prop
  have hl : MeasurableSet {v : Pt | lo ≤ scale v} := measurableSet_le measurable_const hm
  have hh : MeasurableSet {v : Pt | scale v < hi} := measurableSet_lt hm measurable_const
  exact hl.inter (hh.inter (supports_measurable C p))

theorem shell_measurable (C : Finset Pt) (lo hi : ℝ) : MeasurableSet (shell C lo hi) := by
  apply Finset.measurableSet_biUnion _; intro p hp
  exact (by fun_prop : Measurable (fun y : Pt=> y-p)) (fan_measurable _ _ _ p)

theorem locally_nearer {C : Finset Pt} {p q y : Pt} (hq : q∈ C) (hne : p≠q) (hs : Supports C (y-p) p) :
    sqDist y p < sqDist y q := by
  have h₁ := supports_dot hs hq
  have H : p.1≠q.1 ∨ p.2≠q.2 := by by_contra! he; exact hne (Prod.ext he.1 he.2)
  have hpos : 0<(p.1-q.1)^2+(p.2-q.2)^2 := by
    rcases H with h|h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr h))
  dsimp [dot] at h₁; dsimp [sqDist]; nlinarith

theorem shell_volume (C : Finset Pt) (hc : C.Nonempty) (lo hi : ℝ) :
    volume (shell C lo hi)=volume (annulus lo hi) := by
  have hfront : annulus lo hi=⋃p∈ C,fanPiece C lo hi p := by
    ext v
    simp only [Set.mem_iUnion, exists_prop]
    change (scale v < hi ∧ ¬scale v< lo) ↔ ∃p∈ C, lo≤ scale v ∧ scale v< hi ∧ Supports C v p
    constructor
    · rintro ⟨h₁,h₂⟩;obtain ⟨p,hp,hs⟩ := supports_exists C hc v
      exact ⟨p,hp,le_of_not_gt h₂,h₁,hs⟩
    · rintro ⟨p,_,h₁,h₂,_⟩;exact ⟨h₂,not_lt.mpr h₁⟩
  have fn : Set.PairwiseDisjoint (↑C) (fanPiece C lo hi) := by
    intro p hp q hq hn
    exact Set.disjoint_left.mpr fun v h h' => hn (supports_unique hp hq h.2.2 h'.2.2)
  have ft : Set.PairwiseDisjoint (↑C) (fun p => (fun y : Pt=> y-p) ⁻¹' fanPiece C lo hi p) := by
    intro p hp q hq hn
    exact Set.disjoint_left.mpr fun v h h' => (locally_nearer hq hn h.2.2).asymm
      (locally_nearer hp (Ne.symm hn) h'.2.2)
  rw [shell,hfront,measure_biUnion_finset fn (fun _ _=> fan_measurable ..),measure_biUnion_finset ft
    (fun p _=>(by fun_prop : Measurable (fun y : Pt=> y-p)) (fan_measurable _ _ _ p))]
  simp [sub_eq_add_neg]

theorem marks_mass (T : KTree) (hg : T.Valid) (top : ℝ) (ht : T.height≤ top) :
    MeasurableSet (marks T top) ∧
    volume (marks T top)=ENNReal.ofReal (Real.pi*(top+T.cost)/4) := by
  induction T generalizing top with
  | leaf p =>
    rw [leaf_marks]
    exact ⟨shell_measurable ..,by simp only [shell_volume _ (Finset.singleton_nonempty p),annulus_vol le_rfl ht,cost,add_zero,sub_zero]⟩
  | fork L R a b hl hr =>
    have hnn := Triangle.sqDist_nonneg a b
    have l := hl hg.1 _ hg.2.2.2.2.2.1
    have r := hr hg.2.1 _ hg.2.2.2.2.2.2.1
    have dj := fork_disjoint hg ht
    rw [fork_marks hg ht]
    refine ⟨(shell_measurable ..).union (l.1.union r.1),?_⟩
    rw [measure_union dj.1 (l.1.union r.1),measure_union dj.2 r.1,l.2,r.2,shell_volume _ (points_nonempty _),
      annulus_vol hnn ht]
    have cp (X : KTree) : 0 ≤ X.cost := by
      induction X with
      | leaf => exact le_rfl
      | fork X Y a b ih jh => exact add_nonneg (add_nonneg ih jh) (Triangle.sqDist_nonneg _ _)
    have h₁ : 0≤ Real.pi*(top-sqDist a b)/4 := by have : sqDist a b≤ top:=ht; positivity
    have h₂ : 0≤ Real.pi*(sqDist a b+L.cost)/4 := by have:=cp L; positivity
    have h₃ : 0≤ Real.pi*(sqDist a b+R.cost)/4 := by have:=cp R; positivity
    rw [←ENNReal.ofReal_add h₂ h₃,←ENNReal.ofReal_add h₁ (add_nonneg h₂ h₃)]
    congr 1; dsimp [cost]; ring

end
end QuadraticMST.Sector

namespace QuadraticMST.Sector
open Triangle (Pt sqDist)
open MeasureTheory KTree
noncomputable section
open Classical

theorem unloc_meas (V : View) : Measurable (unloc V) := by
  cases V with
  | bottom => exact measurable_id
  | left => exact measurable_swap
  | top => change Measurable (fun p : Pt => (p.1,1-p.2)); fun_prop
  | right => change Measurable (fun p : Pt => (1-p.2,p.1)); fun_prop
theorem pull_meas (V : View) : Measurable (pull V) := by
  cases V with
  | bottom => exact measurable_id
  | left => exact measurable_swap
  | top => change Measurable (fun p : Pt => (p.1,-p.2)); fun_prop
  | right => change Measurable (fun p : Pt => (-p.2,p.1)); fun_prop

theorem slopes_meas (V : View) (C : Finset Pt) (p : Pt) (l u : ℝ) : MeasurableSet (slopes V C p l u) := by
  have hl : MeasurableSet {t:ℝ | l≤ t} := measurableSet_Ici
  have hh : MeasurableSet {t:ℝ | t≤ u} := measurableSet_Iic
  exact hl.inter (hh.inter
    (((pull_meas V).comp (by fun_prop : Measurable (fun t:ℝ => (t,(-1:ℝ))))) (supports_measurable C p)))

def band (V : View) (T : KTree) (top l u : ℝ) : Set Pt :=
  unloc V ⁻¹' marks T top ∩ (Set.Icc 0 1 ×ˢ Set.Icc (-u) (-l))

theorem band_vol {T : KTree} (hg : T.Valid) (V : View)
    (hsquare : ∀p∈ T.points,inSquare p) (hlc : unloc V (0,0) ∈ T.points) (hrc : unloc V (1,0)∈ T.points)
    {top l u K : ℝ} (ht : top≤(3/4:ℝ)^2) (hM : MeasurableSet (marks T top))
    (hK : 0≤ K) (hl : hzero≤ l) (hlu : l≤ u)
    (hbound : ∀h, l≤ h → ∀α:ℝ, h^2*(1+α^2)≤ outerRad^2 → |α|≤ K) :
    volume (band V T top l u) ≤ ENNReal.ofReal ((2*outerRad*K)*(u-l)) := by
  have hm : MeasurableSet (band V T top l u) :=
    ((unloc_meas V) hM).inter (measurableSet_Icc.prod measurableSet_Icc)
  have rr : 0≤ outerRad := by norm_num [outerRad]
  have harea := band_bound (band V T top l u) hm (by positivity : 0≤2*outerRad*K)
    (neg_le_neg hlu) (fun p hp => hp.2.2)
  rw [show -l - -u=u-l by ring] at harea
  apply harea;intro y hy hy'
  let h := -y
  have hyh : y= -h := by simp [h]
  have hh : l≤ h := by dsimp [h]; linarith
  let C := cornerComp V T
  let E (z : ℝ) := (C z).filter fun p => 0< h+(loc V p).2 ∧ h+(loc V p).2≤ outerRad
  let actual (z low high : ℝ) := ⋃p∈ E z, (fun α=> (loc V p).1 + (h+(loc V p).2)*α) ''
    slopes V (C z) p low high
  have hat (z low high : ℝ) : volume (actual z low high) ≤ ENNReal.ofReal outerRad * ENNReal.ofReal (high-low) := by
    rw [← Real.volume_Icc]
    apply affine_pieces_bound (E z) (fun p => slopes V (C z) p low high)
      (fun p => (loc V p).1) (fun p => h+(loc V p).2)
    · intro j _;exact slopes_meas ..
    · intro p hp q hq hn
      exact slope_disjoint V (C z) low high (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 hn
    · intro j hj α ha;exact ⟨ha.1,ha.2.1⟩
    · intro j hj; exact (Finset.mem_filter.mp hj).2
  have cover : (fun x:ℝ => (x,y)) ⁻¹' band V T top l u ⊆ actual 0 0 K ∪ actual 1 (-K) 0 := by
    intro s hs
    have hyM : unloc V (s,y)∈ marks T top := hs.1
    have hh' : unloc V (s,-h)∈ marks T top := by rw [←hyh];exact hyM
    obtain ⟨p,α,hk,hk',he,hLR⟩ := slice_witness hg V hsquare hlc hrc ht (hl.trans hh)
      hs.2.1.1 hs.2.1.2 hh' (hbound h hh)
    rcases hLR with ⟨hm,hα⟩|⟨hm,hα⟩
    · left; exact Set.mem_iUnion₂.mpr ⟨p,Finset.mem_filter.mpr ⟨hm,hk,hk'⟩,α,hα,he.symm⟩
    · right; exact Set.mem_iUnion₂.mpr ⟨p,Finset.mem_filter.mpr ⟨hm,hk,hk'⟩,α,hα,he.symm⟩
  calc
    _ ≤ _ := measure_mono cover
    _ ≤ _ := measure_union_le _ _
    _ ≤ _ := add_le_add (hat 0 0 K) (hat 1 (-K) 0)
    _ = _ := by rw [sub_zero,zero_sub,neg_neg,←ENNReal.ofReal_mul rr,
      ←ENNReal.ofReal_add (mul_nonneg rr hK) (mul_nonneg rr hK)]; congr 1;ring

theorem strip_area {T : KTree} (hg : T.Valid) (V : View)
    (hsquare : ∀p∈ T.points,inSquare p)
    (hc : (0,0)∈ T.points ∧ (0,1)∈ T.points ∧ (1,0)∈ T.points ∧ (1,1)∈ T.points)
    (ht : T.height≤(3/4:ℝ)^2) :
    volume ((unloc V) ⁻¹' marks T T.height ∩ {p : Pt | 0≤ p.1 ∧ p.1≤1 ∧ p.2<0}) ≤ ENNReal.ofReal (1/3) := by
  let X : Set Pt := Set.Icc 0 1 ×ˢ Set.Icc (-hzero) 0
  have hmas := (marks_mass T hg T.height le_rfl).1
  obtain ⟨hlc,hrc⟩ := view_corners V hc
  have hmed := band_vol hg V hsquare hlc hrc ht hmas zero_le_one (le_refl hzero)
    (by norm_num [hzero] : hzero≤5/16) (fun _ hh _ hb=> Boundary.medium_slope_bound hh hb)
  have hfar := band_vol hg V hsquare hlc hrc ht hmas (by norm_num : (0:ℝ)≤2/3)
    (by norm_num [hzero] : hzero≤5/16) (by norm_num [outerRad] : (5/16:ℝ)≤ outerRad)
    (fun _ hh _ hh'=> Boundary.far_slope_bound hh hh')
  have hsub : unloc V ⁻¹' marks T T.height ∩ {p : Pt | 0≤ p.1 ∧ p.1≤1 ∧ p.2<0} ⊆
      X ∪ (band V T T.height hzero (5/16) ∪ band V T T.height (5/16) outerRad) := by
    rintro ⟨s,y⟩ ⟨hM,hs,hs',hy⟩
    by_cases hh : -hzero≤ y
    · exact Or.inl ⟨⟨hs,hs'⟩,hh,hy.le⟩
    right
    by_cases hmed : -(5/16:ℝ)≤ y
    · exact Or.inl ⟨hM,⟨hs,hs'⟩,hmed,le_of_lt (lt_of_not_ge hh)⟩
    right
    refine ⟨hM,⟨hs,hs'⟩,?_,le_of_lt (lt_of_not_ge hmed)⟩
    obtain ⟨p,hp⟩ := hM
    have hscale := hp.2.1
    change scale (unloc V (s,y)-p)< T.height at hscale
    rw [←view_sub V,view_scale,view_inv] at hscale
    have py := (view_square V (hsquare p hp.1)).2.2.1
    dsimp [scale] at hscale
    dsimp [outerRad];by_contra! H
    nlinarith [sq_nonneg (s-(loc V p).1),mul_pos (by linarith : 0 < (loc V p).2-y-3/8)
      (by linarith : 0<(loc V p).2-y+3/8)]
  have hX : volume X=ENNReal.ofReal hzero := by
    change (volume.prod volume) _ = _
    change (volume.prod volume) ((Set.Icc (0:ℝ) 1) ×ˢ Set.Icc (-hzero) 0) = _
    simp only [Measure.prod_prod,Real.volume_Icc]; norm_num [hzero]
  calc
    _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ _ := add_le_add le_rfl (measure_union_le _ _)
    _ ≤ _ := add_le_add hX.le (add_le_add hmed hfar)
    _ ≤ _ := by
      have h0 : (0:ℝ)≤ hzero := by norm_num [hzero]
      have hb : (0:ℝ)≤(2*outerRad*1)*(5/16-hzero) := by norm_num [hzero,outerRad]
      have hf : (0:ℝ)≤(2*outerRad*(2/3))*(outerRad-5/16) := by norm_num [hzero,outerRad]
      rw [←ENNReal.ofReal_add hb hf,←ENNReal.ofReal_add h0 (add_nonneg hb hf)]
      apply ENNReal.ofReal_le_ofReal;norm_num [outerRad,hzero]

end
end QuadraticMST.Sector

namespace QuadraticMST.Sector
noncomputable section
open Triangle (Pt)

/-- The complete small-bottleneck estimate for the four-corner augmentation. -/
theorem small_cost_le_three {T : KTree} (hg : T.Valid)
    (hsq : ∀ p∈ T.points, inSquare p)
    (hc : (0,0)∈ T.points ∧ (0,1)∈ T.points ∧ (1,0)∈ T.points ∧ (1,1)∈ T.points)
    (ht : T.height ≤ (3/4 : ℝ)^2) : T.cost ≤ 3 := by
  obtain ⟨hm, hv⟩ := marks_mass T hg T.height le_rfl
  exact cost_le_of_volumes T hsq hm hv (fun v => strip_area hg v hsq hc ht)

end
end QuadraticMST.Sector

namespace QuadraticMST
open OMA.S_mo_128381 (f)

/-- The greatest possible weight of a squared-distance spanning tree,
minimized over trees on a finite subset of the unit square, is three. -/
theorem oma_final :
    IsGreatest {v : ℝ | ∃ P : Finset (ℝ × ℝ),
      (∀ p ∈ P, p ∈ Set.Icc ((0 : ℝ), (0 : ℝ)) (1, 1)) ∧ v = f P} 3 :=
  oma_small_mst_bridge (assemble_upper
    (fun _ => Large.large_bottleneck) (fun _ => Sector.small_cost_le_three))

end QuadraticMST

theorem oma_root_main_mo_128381 : type_of% @OMA.S_mo_128381.main :=
  QuadraticMST.oma_final

/-!
# Step H1 of reduction mo-128381.R2

For a finite nonempty family `X : ι → ℚ × ℚ` in the unit square, let `P` be its image (as points of
`ℝ × ℝ`). The root proof's `assemble_upper` gives a connected network on `P` of weight `≤ 3`, and its
`Net.witness_tree` turns it into a spanning tree `T` on `P` with `graphLength P T ≤ 3`. We lift `T` to the
index type: fix a representative `r x` of every point `x ∈ P`, join representatives along the edges of `T`,
and join indices with the same point (squared distance `0`). This graph is connected, so it contains a
spanning tree, and the length of that tree is at most the reindexed length of `T`.
-/

namespace QuadraticMST
noncomputable section
open Classical

/-- Ordered-pair term of a graph on a point set. -/
def oma_r2h1_tT {P : Finset (ℝ × ℝ)} (T : SimpleGraph P) (x y : P) : ℝ :=
  if T.Adj x y then Triangle.sqDist (x : ℝ × ℝ) (y : ℝ × ℝ) else 0

/-- The term of `T` transported to representative indices. -/
def oma_r2h1_B {ι : Type} {P : Finset (ℝ × ℝ)} (pj : ι → P) (r : P → ι) (T : SimpleGraph P)
    (i j : ι) : ℝ :=
  if i = r (pj i) then (if j = r (pj j) then oma_r2h1_tT T (pj i) (pj j) else 0) else 0

/-- The lifted graph on the index type. -/
def oma_r2h1_lift {ι : Type} {P : Finset (ℝ × ℝ)} (pj : ι → P) (r : P → ι) (T : SimpleGraph P) :
    SimpleGraph ι :=
  SimpleGraph.fromRel (fun i j => pj i = pj j ∨ (T.Adj (pj i) (pj j) ∧ i = r (pj i) ∧ j = r (pj j)))

theorem oma_r2h1_lift_adj {ι : Type} {P : Finset (ℝ × ℝ)} (pj : ι → P) (r : P → ι)
    (T : SimpleGraph P) (i j : ι) :
    (oma_r2h1_lift pj r T).Adj i j ↔ i ≠ j ∧
      ((pj i = pj j ∨ (T.Adj (pj i) (pj j) ∧ i = r (pj i) ∧ j = r (pj j))) ∨
        (pj j = pj i ∨ (T.Adj (pj j) (pj i) ∧ j = r (pj j) ∧ i = r (pj i)))) :=
  Iff.rfl

theorem oma_r2h1_tT_nonneg {P : Finset (ℝ × ℝ)} (T : SimpleGraph P) (x y : P) :
    0 ≤ oma_r2h1_tT T x y := by
  unfold oma_r2h1_tT
  split
  · exact Triangle.sqDist_nonneg _ _
  · exact le_rfl

theorem oma_r2h1_B_nonneg {ι : Type} {P : Finset (ℝ × ℝ)} (pj : ι → P) (r : P → ι)
    (T : SimpleGraph P) (i j : ι) : 0 ≤ oma_r2h1_B pj r T i j := by
  unfold oma_r2h1_B
  split
  · split
    · exact oma_r2h1_tT_nonneg T _ _
    · exact le_rfl
  · exact le_rfl

theorem oma_r2h1_lift_connected {ι : Type} [Nonempty ι] {P : Finset (ℝ × ℝ)} (pj : ι → P)
    (r : P → ι) (T : SimpleGraph P) (hT : T.Connected) (hpjr : ∀ x, pj (r x) = x)
    (hr : Function.Injective r) : (oma_r2h1_lift pj r T).Connected := by
  let φ : T →g oma_r2h1_lift pj r T :=
    { toFun := r
      map_rel' := fun {x y} h => by
        rw [oma_r2h1_lift_adj]
        refine ⟨fun h' => h.ne (hr h'), Or.inl (Or.inr ⟨?_, ?_, ?_⟩)⟩
        · rw [hpjr, hpjr]
          exact h
        · rw [hpjr]
        · rw [hpjr] }
  obtain ⟨x0⟩ : Nonempty P := ⟨pj (Classical.arbitrary ι)⟩
  refine (oma_r2h1_lift pj r T).connected_iff_exists_forall_reachable.mpr ⟨r x0, fun w => ?_⟩
  have h1 : (oma_r2h1_lift pj r T).Reachable (r x0) (r (pj w)) :=
    (hT.preconnected x0 (pj w)).map φ
  have h2 : (oma_r2h1_lift pj r T).Reachable (r (pj w)) w := by
    by_cases hw : r (pj w) = w
    · first
        | (rw [hw]; done)
        | (rw [hw]; exact SimpleGraph.Reachable.refl _)
        | exact hw ▸ SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable
        ((oma_r2h1_lift_adj pj r T _ _).mpr ⟨hw, Or.inl (Or.inl (hpjr (pj w)))⟩)
  exact h1.trans h2

theorem oma_r2h1_inner_reindex {ι : Type} [Fintype ι] {P : Finset (ℝ × ℝ)} (pj : ι → P)
    (r : P → ι) (T : SimpleGraph P) (hpjr : ∀ x, pj (r x) = x) (hr : Function.Injective r)
    (x : P) :
    ∑ j, (if j = r (pj j) then oma_r2h1_tT T x (pj j) else 0) = ∑ y, oma_r2h1_tT T x y := by
  symm
  apply Fintype.sum_of_injective r hr
  · intro j hj
    have hj' : ¬ (j = r (pj j)) := fun h => hj (Set.mem_range.mpr ⟨pj j, h.symm⟩)
    show (if j = r (pj j) then oma_r2h1_tT T x (pj j) else 0) = 0
    rw [if_neg hj']
  · intro y
    show oma_r2h1_tT T x y = if r y = r (pj (r y)) then oma_r2h1_tT T x (pj (r y)) else 0
    rw [hpjr y, if_pos rfl]

theorem oma_r2h1_B_sum {ι : Type} [Fintype ι] {P : Finset (ℝ × ℝ)} (pj : ι → P) (r : P → ι)
    (T : SimpleGraph P) (hpjr : ∀ x, pj (r x) = x) (hr : Function.Injective r) :
    ∑ i, ∑ j, oma_r2h1_B pj r T i j = ∑ x, ∑ y, oma_r2h1_tT T x y := by
  symm
  apply Fintype.sum_of_injective r hr
  · intro i hi
    have hi' : ¬ (i = r (pj i)) := fun h => hi (Set.mem_range.mpr ⟨pj i, h.symm⟩)
    show ∑ j, oma_r2h1_B pj r T i j = 0
    apply Finset.sum_eq_zero
    intro j _
    unfold oma_r2h1_B
    rw [if_neg hi']
  · intro x
    show ∑ y, oma_r2h1_tT T x y = ∑ j, oma_r2h1_B pj r T (r x) j
    have e1 : ∀ j, oma_r2h1_B pj r T (r x) j =
        if j = r (pj j) then oma_r2h1_tT T x (pj j) else 0 := by
      intro j
      unfold oma_r2h1_B
      rw [hpjr x, if_pos rfl]
    exact (oma_r2h1_inner_reindex pj r T hpjr hr x).symm.trans
      (Finset.sum_congr rfl (fun j _ => (e1 j).symm))

theorem oma_r2h1_A_le_B {ι : Type} {P : Finset (ℝ × ℝ)} (Y : ι → ℝ × ℝ) (pj : ι → P)
    (r : P → ι) (T : SimpleGraph P) (hpj : ∀ i, ((pj i : P) : ℝ × ℝ) = Y i)
    (G : SimpleGraph ι) (hle : G ≤ oma_r2h1_lift pj r T) (i j : ι) :
    (if G.Adj i j then Triangle.sqDist (Y i) (Y j) else 0) ≤ oma_r2h1_B pj r T i j := by
  have hB0 : 0 ≤ oma_r2h1_B pj r T i j := oma_r2h1_B_nonneg pj r T i j
  by_cases hadj : G.Adj i j
  · rw [if_pos hadj]
    have hG : (oma_r2h1_lift pj r T).Adj i j := hle hadj
    rw [oma_r2h1_lift_adj] at hG
    obtain ⟨-, (heq | ⟨hTa, hi, hj⟩) | (heq | ⟨hTa, hj, hi⟩)⟩ := hG
    · have hYY : Y i = Y j := by rw [← hpj i, ← hpj j, heq]
      have h0 : Triangle.sqDist (Y i) (Y j) = 0 := by
        rw [hYY]
        first
          | (unfold Triangle.sqDist; ring)
          | simp [Triangle.sqDist]
      rw [h0]
      exact hB0
    · apply le_of_eq
      unfold oma_r2h1_B oma_r2h1_tT
      rw [if_pos hi, if_pos hj, if_pos hTa, hpj i, hpj j]
    · have hYY : Y i = Y j := by rw [← hpj i, ← hpj j, heq]
      have h0 : Triangle.sqDist (Y i) (Y j) = 0 := by
        rw [hYY]
        first
          | (unfold Triangle.sqDist; ring)
          | simp [Triangle.sqDist]
      rw [h0]
      exact hB0
    · apply le_of_eq
      unfold oma_r2h1_B oma_r2h1_tT
      rw [if_pos hi, if_pos hj, if_pos hTa.symm, hpj i, hpj j]
  · rw [if_neg hadj]
    exact hB0

/-- Every finite nonempty family of points of the closed unit square admits a spanning tree on its
index type whose squared-length (ordered double sum, halved) is at most `3`. -/
theorem oma_r2h1_family_bound {ι : Type} [Fintype ι] [Nonempty ι] (Y : ι → ℝ × ℝ)
    (hY : ∀ i, 0 ≤ (Y i).1 ∧ (Y i).1 ≤ 1 ∧ 0 ≤ (Y i).2 ∧ (Y i).2 ≤ 1) :
    ∃ G : SimpleGraph ι, G.IsTree ∧
      (∑ i, ∑ j, if G.Adj i j then Triangle.sqDist (Y i) (Y j) else 0) / 2 ≤ 3 := by
  obtain ⟨P, hPdef⟩ : ∃ P : Finset (ℝ × ℝ), P = Finset.univ.image Y := ⟨_, rfl⟩
  have hP : ∀ i, Y i ∈ P := by
    intro i
    rw [hPdef]
    exact Finset.mem_image_of_mem Y (Finset.mem_univ i)
  have hPY : ∀ p ∈ P, ∃ i, Y i = p := by
    intro p hp
    rw [hPdef] at hp
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hp
    exact ⟨i, hi⟩
  have hbox : ∀ p ∈ P, 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := by
    intro p hp
    obtain ⟨i, rfl⟩ := hPY p hp
    exact hY i
  have hW : Net.Witness P 3 :=
    assemble_upper (fun _ => Large.large_bottleneck) (fun _ => Sector.small_cost_le_three) P hbox
  have hPne : P.Nonempty := ⟨Y (Classical.arbitrary ι), hP _⟩
  obtain ⟨T, hT, hlen⟩ := Net.witness_tree hPne hW
  obtain ⟨pj, hpj⟩ : ∃ pj : ι → P, ∀ i, ((pj i : P) : ℝ × ℝ) = Y i :=
    ⟨fun i => ⟨Y i, hP i⟩, fun _ => rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : P → ι, ∀ x : P, Y (r x) = (x : ℝ × ℝ) :=
    ⟨fun x => (hPY x.1 x.2).choose, fun x => (hPY x.1 x.2).choose_spec⟩
  have hpjr : ∀ x : P, pj (r x) = x := fun x => Subtype.ext ((hpj (r x)).trans (hr x))
  have hr_inj : Function.Injective r := by
    intro x y hxy
    have h := congrArg pj hxy
    rwa [hpjr, hpjr] at h
  obtain ⟨G, hle, hG⟩ := (oma_r2h1_lift_connected pj r T hT.connected hpjr hr_inj).exists_isTree_le
  refine ⟨G, hG, ?_⟩
  have hsum : (∑ i, ∑ j, if G.Adj i j then Triangle.sqDist (Y i) (Y j) else 0) ≤
      ∑ i, ∑ j, oma_r2h1_B pj r T i j :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      oma_r2h1_A_le_B Y pj r T hpj G hle i j
  have hTlen : (∑ x, ∑ y, oma_r2h1_tT T x y) / 2 = graphLength P T := rfl
  calc (∑ i, ∑ j, if G.Adj i j then Triangle.sqDist (Y i) (Y j) else 0) / 2
      ≤ (∑ i, ∑ j, oma_r2h1_B pj r T i j) / 2 := div_le_div_of_nonneg_right hsum (by norm_num)
    _ = (∑ x, ∑ y, oma_r2h1_tT T x y) / 2 := by rw [oma_r2h1_B_sum pj r T hpjr hr_inj]
    _ = graphLength P T := hTlen
    _ ≤ 3 := hlen

end
end QuadraticMST

/-- Step H1: the reduction's rational-grid statement, from `oma_r2h1_family_bound`. -/
theorem OMA.solution : OMA.R_mo_128381_R2.H1 := by
  intro ι _ _ X hX
  have hY : ∀ i, 0 ≤ (((X i).1 : ℝ), ((X i).2 : ℝ)).1 ∧ (((X i).1 : ℝ), ((X i).2 : ℝ)).1 ≤ 1 ∧
      0 ≤ (((X i).1 : ℝ), ((X i).2 : ℝ)).2 ∧ (((X i).1 : ℝ), ((X i).2 : ℝ)).2 ≤ 1 := by
    intro i
    show (0 : ℝ) ≤ ((X i).1 : ℝ) ∧ ((X i).1 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ ((X i).2 : ℝ) ∧ ((X i).2 : ℝ) ≤ 1
    have h := hX i
    have hlo : (0 : ℚ × ℚ) ≤ X i := by
      first
        | exact h.1
        | exact (Set.mem_Icc.mp h).1
    have hhi : X i ≤ (1, 1) := by
      first
        | exact h.2
        | exact (Set.mem_Icc.mp h).2
    have h1' : (0 : ℚ) ≤ (X i).1 := by
      first
        | exact hlo.1
        | simpa using (Prod.le_def.mp hlo).1
    have h2' : (X i).1 ≤ 1 := by
      first
        | exact hhi.1
        | simpa using (Prod.le_def.mp hhi).1
    have h3' : (0 : ℚ) ≤ (X i).2 := by
      first
        | exact hlo.2
        | simpa using (Prod.le_def.mp hlo).2
    have h4' : (X i).2 ≤ 1 := by
      first
        | exact hhi.2
        | simpa using (Prod.le_def.mp hhi).2
    exact ⟨by exact_mod_cast h1', by exact_mod_cast h2', by exact_mod_cast h3',
      by exact_mod_cast h4'⟩
  exact QuadraticMST.oma_r2h1_family_bound (fun i => (((X i).1 : ℝ), ((X i).2 : ℝ))) hY
