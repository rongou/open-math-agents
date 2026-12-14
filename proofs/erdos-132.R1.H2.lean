import OMAReductions.R_erdos_132_R1
import Mathlib

/-!
Erdős 132, asymptotic rare distances.
The common-centre and block argument builds on Rohan Gupta,
https://github.com/rohanisgupta/erdos132-large-n, commit f0bce0654656855f15f1071913e5b614c43530a9.
The convex-layer estimates are adapted from the merged R2 reduction by sanchan.
The finite phase-table comparison, circle occupancy, noncircular conic estimates,
and uniform lower bound are included below.
-/

section
-- Erdos132.AngularThreshold
namespace Erdos132

/- Minimum scale used to compare finite translates of two phase tables. -/
def angularThreshold (H D k : ℕ) :=
  let s := 16*k*H+1
  16*k + 8*k*D^2*H^2*s^2

def blockTableThreshold (K D M : ℕ) :=
  angularThreshold ((2*K)*((2*K*D)^2)^3) D (M^4)

end Erdos132
end

section
-- Section8.Statement

namespace Erdos132
open Finset
open scoped Pointwise
noncomputable section
open Classical

def table (R T : ℝ) (z : Circle) : ℝ := R^2 + T^2 - 2*R*T*(z : ℂ).re
def palette (R : ℕ → ℝ) (z : ℕ → Circle) (A B : Finset ℕ) : Finset ℝ :=
  (A ×ˢ B).image fun p => table (R p.1) (R p.2) (z p.1 / z p.2)
def block (w i : ℕ) := Ico (i*w) ((i+1)*w)
def pad (L w i : ℕ) := (range L).filter fun p => p/w ≤ i+1 ∧ i ≤ p/w+1
def changes (R : ℕ → ℝ) (L : ℕ) :=
  (range L).filter fun i => i+1 < L ∧ R i ≠ R (i+1)

structure EarlierSections where
  
  (n L m s density K E M D r B H₀ : ℕ)
  
  R : ℕ → ℝ
  
  z : ℕ → Circle
  
  positive : 0 < n ∧ 0 < density ∧ 0 < s ∧ 0 < K ∧ 0 < M
  
  constants : 10^6*density ≤ K ∧ E = 100*K ∧ 8*K*(2*E) < M ∧
    2*E ≤ D ∧ 4*M ≤ D ∧ 2*((2*K*D)^2)^2 ≤ r
  
  scaleRoom : 100*B*M^4 < H₀ ∧ 100*H₀*density < s
  
  rankCount : 2*m ≤ n
  
  chain : n ≤ density*L ∧ (changes R L).card*(2*s) ≤ n
  
  points : (∀ i < L, 0 < R i) ∧ Set.InjOn (fun i => (R i,z i)) (range L : Finset ℕ)
  
  occupancy : ∀ a : ℝ, 4000000*(2*E)*density*((range L).filter (R · = a)).card ≤ n
  
  weight : ℕ × ℕ → ℕ
  
  variation : ∑ p ∈ range L ×ˢ range L, weight p ≤ 4*L*m
  
  corner : ∀ w i j, 0 < w → 0 < i → 0 < j → (i+2)*w ≤ L → (j+2)*w ≤ L →
    (i+3 ≤ j ∨ j+3 ≤ i) →
    w*((palette R z (block w i) (block w j)).card-1) ≤
      ∑ p ∈ pad L w i ×ˢ pad L w j, weight p
  phaseScale : blockTableThreshold K D M ≤ H₀


end
end Erdos132
end

section
-- Section8.Counting
namespace Erdos132
open Finset
noncomputable section
open Classical

theorem sum_cap {α : Type*} (S : Finset α) (f : α → ℕ) (c : ℕ)
    (h : ∀ i ∈ S, f i ≤ c) : ∑ i ∈ S, f i ≤ S.card*c := by
  simpa using sum_le_sum h

theorem sum_floor {α : Type*} (S : Finset α) (f : α → ℕ) (c : ℕ)
    (h : ∀ i ∈ S, c ≤ f i) : S.card*c ≤ ∑ i ∈ S, f i := by
  simpa using sum_le_sum h

theorem weighted_cover {α β : Type*} (F : Finset α) (B : Finset β)
    (tiles : α → Finset β) (cost : β → ℕ) (k : ℕ) (cover : ∀ f ∈ F, tiles f ⊆ B)
    (overlap : ∀ z ∈ B, (F.filter (fun f => z ∈ tiles f)).card ≤ k) :
    (∑ f ∈ F, ∑ z ∈ tiles f, cost z) ≤ k*∑ z ∈ B, cost z := by
  have row (f) (hf : f ∈ F) :
      (∑ z ∈ tiles f, cost z) = ∑ z ∈ B, if z ∈ tiles f then cost z else 0 := by
    rw [← sum_filter]
    congr 1
    ext z
    simp only [mem_filter]
    exact ⟨fun hz => ⟨cover f hf hz,hz⟩,And.right⟩
  calc _ = ∑ f ∈ F, ∑ z ∈ B, if z ∈ tiles f then cost z else 0 := sum_congr rfl row
       _ = ∑ z ∈ B, ∑ f ∈ F, if z ∈ tiles f then cost z else 0 := sum_comm
       _ ≤ _ := by
        rw [mul_sum]
        apply sum_le_sum
        intro z hz
        simpa only [←sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id] using
          (Nat.mul_le_mul_right (cost z) (overlap z hz))


theorem fiber_bound {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β) (k : ℕ)
    (bound : ∀ v ∈ S.image f, (S.filter (f · = v)).card ≤ k) :
    S.card ≤ (S.image f).card*k :=
  (card_eq_sum_card_image f S).le.trans (sum_cap _ _ _ bound)

theorem overlap_in {α β : Type*} [DecidableEq β] (I : Finset α) (T : α → Finset β)
    (V : Finset β) (B : ℕ) (sub : ∀ i ∈ I, T i ⊆ V)
    (sep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (T i ∩ T j).card ≤ B) :
    ∑ i ∈ I, (T i).card ≤ V.card + I.card^2*B := by
  classical
  suffices h : ∑ i ∈ I, (T i).card ≤ (I.biUnion T).card + I.card^2*B by
    exact h.trans (Nat.add_le_add_right (card_le_card (biUnion_subset.mpr sub)) _)
  clear sub
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a S fresh ih =>
    have mem {i : α} (hi : i ∈ S) : i ∈ insert a S := Finset.mem_insert.mpr (Or.inr hi)
    have old := ih (fun i hi j hj => sep i (mem hi) j (mem hj))
    let joint (i : α) := T a ∩ T i
    have cap : (T a ∩ S.biUnion T).card ≤ S.card*B := by
      apply le_trans _ (sum_cap S (fun i => (joint i).card) B (fun i hi =>
        sep _ (mem_insert_self ..) _ (mem hi) (fun eq => fresh (eq ▸ hi))))
      apply le_trans _ card_biUnion_le
      apply card_le_card
      intro z hz
      obtain ⟨left,inside⟩ := mem_inter.mp hz
      obtain ⟨i,hi,right⟩ := mem_biUnion.mp inside
      exact mem_biUnion.mpr ⟨i,hi,mem_inter.mpr ⟨left,right⟩⟩
    have inclusion := card_union_add_card_inter (T a) (S.biUnion T)
    rw [sum_insert fresh,biUnion_insert,card_insert_of_notMem fresh]
    nlinarith only [old,cap,inclusion,Nat.zero_le (S.card*B),Nat.zero_le B]

theorem overlap_sum {α β : Type*} [DecidableEq β] (I : Finset α) (T : α → Finset β)
    (B : ℕ) (sep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (T i ∩ T j).card ≤ B) :
    ∑ i ∈ I, (T i).card ≤ (I.biUnion T).card + I.card^2*B :=
  overlap_in I T _ B (fun i hi _ hx => mem_biUnion.mpr ⟨i,hi,hx⟩) sep

@[simp] theorem card_block (w i : ℕ) : (block w i).card = w := by
  simp [block,Nat.add_mul]

theorem block_in {w i L : ℕ} (h : (i+1)*w ≤ L) : block w i ⊆ range L :=
  fun _ hx => mem_range.mpr ((mem_Ico.mp hx).2.trans_le h)

theorem member_block {w i j : ℕ} (hw : 0 < w) : j ∈ block w i ↔ j/w=i := by
  constructor
  · intro h; exact Nat.div_eq_of_lt_le (mem_Ico.mp h).1 (mem_Ico.mp h).2
  · rintro rfl
    exact mem_Ico.mpr ⟨Nat.div_mul_le_self ..,(Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self _)⟩

theorem palette_mono (H : EarlierSections) {A A' B B' : Finset ℕ} (ha : A ⊆ A') (hb : B ⊆ B') :
    palette H.R H.z A B ⊆ palette H.R H.z A' B' :=
  image_subset_image (Finset.product_subset_product ha hb)

end
end Erdos132
end

section
-- Erdos132.Foundation
namespace Erdos132
open Finset
open scoped Pointwise
noncomputable section
open Classical


def lengths (A B : Finset ℂ) := (A ×ˢ B).image fun p => dist p.1 p.2
def distances (X : Finset ℂ) := (lengths X X).erase 0
def pairLength : Sym2 ℂ → ℝ := Sym2.lift ⟨dist,dist_comm⟩
def mult (X : Finset ℂ) (d : ℝ) := (X.sym2.filter (pairLength · = d)).card
def layer (X : Finset ℂ) := X.filter fun p => p ∈ (convexHull ℝ (X : Set ℂ)).extremePoints ℝ

end
end Erdos132
namespace Erdos132
noncomputable section


def Motion := Circle × ℂ
namespace Motion
abbrev rot (g : Motion) : Circle := Prod.fst g
abbrev shift (g : Motion) : ℂ := Prod.snd g
instance : DecidableEq Motion := Classical.decEq _

theorem ext' {f g : Motion} (r : f.rot = g.rot) (s : f.shift = g.shift) : f=g :=
  Prod.ext r s

def act (f : Motion) (z : ℂ) : ℂ := (f.rot:ℂ)*z + f.shift


theorem eq_of_action {f g : Motion} (same : ∀ z, f.act z = g.act z) : f = g := by
  have origin : f.shift=g.shift := by simpa [act] using same 0
  apply ext' _ origin
  apply Subtype.ext
  simpa [act,origin] using same 1

instance : One Motion := ⟨((1:Circle),(0:ℂ))⟩
instance : Mul Motion := ⟨fun f g => (f.rot*g.rot,(f.rot:ℂ)*g.shift+f.shift)⟩
instance : Inv Motion := ⟨fun f => (f.rot⁻¹,-((f.rot⁻¹ : Circle):ℂ)*f.shift)⟩

@[simp] theorem rot_one : (1:Motion).rot=1 := rfl
@[simp] theorem shift_one : (1:Motion).shift=0 := rfl
@[simp] theorem rot_mul (f g : Motion) : (f*g).rot=f.rot*g.rot := rfl
@[simp] theorem shift_mul (f g : Motion) : (f*g).shift=(f.rot:ℂ)*g.shift+f.shift := rfl
@[simp] theorem rot_inv (f : Motion) : f⁻¹.rot=f.rot⁻¹ := rfl
@[simp] theorem shift_inv (f : Motion) : f⁻¹.shift= -((f.rot:ℂ)⁻¹)*f.shift := rfl

@[simp] theorem act_one (z : ℂ) : act 1 z=z := by simp [act]
@[simp] theorem act_mul (f g : Motion) (z : ℂ) : (f*g).act z=f.act (g.act z) := by
  simp [act,mul_add,mul_assoc,add_assoc]

@[simp] theorem act_inv_act (f : Motion) (z : ℂ) : f⁻¹.act (f.act z)=z := by
  have nz : (f.rot:ℂ) ≠ 0 := Circle.coe_ne_zero _
  simp [act,mul_add,nz]

instance : Group Motion where
  mul_assoc f g h := eq_of_action (fun _ => by simp)
  one_mul f := eq_of_action (fun _ => by simp)
  mul_one f := eq_of_action (fun _ => by simp)
  inv_mul_cancel f := eq_of_action (fun _ => by simp)

@[simp] theorem act_act_inv (f : Motion) (z : ℂ) : f.act (f⁻¹.act z)=z := by
  simpa using act_inv_act f⁻¹ z

@[simp] theorem dist_act (f : Motion) (x y : ℂ) : dist (f.act x) (f.act y)=dist x y := by
  rw [dist_eq_norm,dist_eq_norm]
  simp only [act,add_sub_add_right_eq_sub,←mul_sub,norm_mul,Circle.norm_coe,one_mul]

end Motion
end
end Erdos132
namespace Erdos132
open Finset
open scoped Pointwise
noncomputable section
open Classical


structure Quad where
  (xx xy yy x y k : ℝ)
deriving DecidableEq
def Quad.atPoint (f : Quad) (p : ℂ) :=
  f.xx*p.re^2 + f.xy*p.re*p.im + f.yy*p.im^2 + f.x*p.re + f.y*p.im + f.k
def Quad.hasLine (f : Quad) : Prop := ∃ o v : ℂ, v ≠ 0 ∧ ∀ t : ℝ, f.atPoint (o+t*v)=0
def Quad.hasCircle (f : Quad) : Prop :=
  ∃ o : ℂ, ∃ R : ℝ, 0 < R ∧ ∀ p : ℂ, dist p o=R → f.atPoint p=0


end
end Erdos132
end

section
-- Erdos132.ThreeMatches
namespace RarePlane
open Finset

/- Twice the signed area of the oriented triangle. -/
def det3 (a b c : ℂ) : ℝ :=
  (b.re - a.re) * (c.im - a.im) - (b.im - a.im) * (c.re - a.re)

/- On an ordered strictly convex arc, a nonzero displacement determines its
two endpoints. Two different translates of a chord would form a parallelogram.
Its two triangles based at the same vertex have opposite orientations. -/
theorem chord_unique {T : Finset ℕ} {p : ℕ → ℂ}
    (increasing : StrictMonoOn (fun i => (p i).re) T)
    (turn : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a < b → b < c → 0 < det3 (p a) (p b) (p c))
    {a b c d : ℕ} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hd : d ∈ T)
    (off : a ≠ b) (equal : p b - p a = p d - p c) : a = c ∧ b = d := by
  have disallow (i j k l : ℕ) (hi : i ∈ T) (hj : j ∈ T) (hk : k ∈ T) (hl : l ∈ T)
      (ij : i < j) (ik : i < k) (eq : p j - p i = p l - p k) : False := by
    have x := congrArg Complex.re eq
    have y := congrArg Complex.im eq
    simp only [Complex.sub_re, Complex.sub_im] at x y
    have jl : j < l := (increasing.lt_iff_lt hj hl).mp (by linarith [increasing hi hk ik])
    have kl : k < l := (increasing.lt_iff_lt hk hl).mp (by linarith [increasing hi hj ij])
    have left := turn i hi j hj l hl ij jl
    have right := turn i hi k hk l hl ik kl
    have lx : (p l).re = (p j).re - (p i).re + (p k).re := by linarith
    have ly : (p l).im = (p j).im - (p i).im + (p k).im := by linarith
    simp only [det3, lx, ly] at left right
    linarith only [left, right]
  have forward (i j k l : ℕ) (hi : i ∈ T) (hj : j ∈ T) (hk : k ∈ T) (hl : l ∈ T)
      (ij : i < j) (eq : p j - p i = p l - p k) : i = k ∧ j = l := by
    have x := congrArg Complex.re eq
    simp only [Complex.sub_re] at x
    have kl := (increasing.lt_iff_lt hk hl).mp (by linarith [increasing hi hj ij])
    rcases lt_trichotomy i k with lt | rfl | gt
    · exact False.elim (disallow _ _ _ _ hi hj hk hl ij lt eq)
    · exact ⟨rfl, increasing.injOn hj hl (by linarith)⟩
    · exact False.elim (disallow _ _ _ _ hk hl hi hj kl gt eq.symm)
  rcases lt_or_gt_of_ne off with ab | ba
  · exact forward _ _ _ _ ha hb hc hd ab equal
  · have negated : p a - p b = p c - p d := by linear_combination -equal
    exact (forward _ _ _ _ hb ha hd hc ba negated).symm

end RarePlane

namespace Erdos132
noncomputable section

def area (p q r : ℂ) : ℝ :=
  (q.re-p.re)*(r.im-p.im) - (q.im-p.im)*(r.re-p.re)

def euclidSq (p q : ℂ) : ℝ := (p.re-q.re)^2 + (p.im-q.im)^2

theorem euclidSq_eq (p q : ℂ) : euclidSq p q = dist p q ^ 2 := by
  rw [dist_eq_norm,Complex.sq_norm]
  simp only [euclidSq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,sq]

structure Form where
  x : ℝ
  y : ℝ
  k : ℝ

def Form.eval (l : Form) (p : ℂ) : ℝ := l.x*p.re + l.y*p.im + l.k

private def coord (a b c : ℝ) (u v : Form) : Form :=
  ⟨(a*u.x+b*v.x)/c,(a*u.y+b*v.y)/c,(a*u.k+b*v.k)/c⟩

private theorem coord_eval (a b c : ℝ) (u v : Form) (z : ℂ) :
    (coord a b c u v).eval z = (a*u.eval z+b*v.eval z)/c := by
  unfold coord Form.eval
  ring

/- Subtracting the squared radii of two circles measures the scalar projection
of their common point onto the segment joining their centres. -/
private def projection (a b d e : ℂ) : Form :=
  ⟨b.re-a.re,b.im-a.im,(a.re^2+a.im^2-b.re^2-b.im^2+e.re^2+e.im^2-d.re^2-d.im^2)/2⟩

private theorem measured {a b d e p q : ℂ} (h : dist p a=dist q d) (j : dist p b=dist q e) :
    (e.re-d.re)*q.re + (e.im-d.im)*q.im = (projection a b d e).eval p := by
  have left : euclidSq p a=euclidSq q d := by rw [euclidSq_eq,euclidSq_eq,h]
  have right : euclidSq p b=euclidSq q e := by rw [euclidSq_eq,euclidSq_eq,j]
  unfold euclidSq at left right
  unfold projection Form.eval
  linear_combination (right-left)/2

theorem triangle_correspondence (a b c d e f : ℂ) (sign : 0 < area a b c*area d e f) :
    ∃ l r : Form, 0 < l.x*r.y-l.y*r.x ∧ ∀ p q, dist p a=dist q d → dist p b=dist q e →
      dist p c=dist q f → (⟨l.eval p,r.eval p⟩:ℂ)=q := by
  let V := projection a b d e
  let W := projection a c d f
  let det := area d e f
  let l := coord (f.im-d.im) (d.im-e.im) det V W
  let r := coord (d.re-f.re) (e.re-d.re) det V W
  have nz : det ≠ 0 := fun eq => by change area d e f = 0 at eq; simp [eq] at sign
  have numerator : (l.x*r.y-l.y*r.x)*det^2 = area a b c * det := by
    dsimp [l,r,coord,V,W,projection]
    field_simp [nz]
    dsimp [det,area,RarePlane.det3]
    ring
  refine ⟨l,r,pos_of_mul_pos_left (numerator.symm ▸ sign) (sq_nonneg det),?_⟩
  intro p q h j k
  have v := measured h j
  have w := measured h k
  apply Complex.ext
  · change (coord _ _ det V W).eval p = q.re
    rw [coord_eval,div_eq_iff nz]
    change (f.im-d.im)*(projection a b d e).eval p + (d.im-e.im)*(projection a c d f).eval p = _
    rw [←v,←w]
    dsimp [det,area,RarePlane.det3]; ring
  · change (coord _ _ det V W).eval p = q.im
    rw [coord_eval,div_eq_iff nz]
    change (d.re-f.re)*(projection a b d e).eval p + (e.re-d.re)*(projection a c d f).eval p = _
    rw [←v,←w]
    dsimp [det,area,RarePlane.det3]; ring

/- Coefficients of a squared affine form, minus a second one, summed over
the two Cartesian components of a distance. -/
def residual (a b : ℂ) (f g : Form) : Quad :=
  let u := f.k-b.re
  let v := g.k-b.im
  {xx := f.x*f.x + g.x*g.x - 1, xy := (f.x*f.y+g.x*g.y)*2,
   yy := f.y*f.y + g.y*g.y - 1, x := (u*f.x+v*g.x+a.re)*2,
   y := (u*f.y+v*g.y+a.im)*2, k := u*u+v*v-a.re*a.re-a.im*a.im}

theorem eval_residual (a b : ℂ) (f g : Form) (p : ℂ) :
    (residual a b f g).atPoint p=euclidSq ⟨f.eval p,g.eval p⟩ b-euclidSq p a := by
  dsimp [residual,Quad.atPoint,euclidSq,Form.eval]
  ring

private theorem direct_frame (f g : Form) (orient : 0 < f.x*g.y-f.y*g.x)
    (u : f.x^2+g.x^2=1) (v : f.y^2+g.y^2=1) (perp : f.x*f.y+g.x*g.y=0) :
    ∃ m : Motion, ∀ p, m.act p = (⟨f.eval p,g.eval p⟩:ℂ) := by
  have det : (f.x*g.y-f.y*g.x)^2=1 := by
    linear_combination (f.y^2+g.y^2)*u + v - (f.x*f.y+g.x*g.y)*perp
  have unit : f.x*g.y-f.y*g.x=1 := by nlinarith only [det,orient]
  have x : f.x=g.y := by nlinarith only [u,v,unit,sq_nonneg (f.x-g.y),sq_nonneg (f.y+g.x)]
  have y : f.y= -g.x := by nlinarith only [u,v,unit,sq_nonneg (f.x-g.y),sq_nonneg (f.y+g.x)]
  let z : ℂ := ⟨f.x,g.x⟩
  have norm : ‖z‖=1 := by
    have sqnorm := Complex.sq_norm z
    simp only [Complex.normSq_apply,z] at sqnorm
    nlinarith only [sqnorm,u,norm_nonneg z]
  let c : Circle := ⟨z,by change dist z 0 = 1; simpa only [dist_zero_right] using norm⟩
  refine ⟨⟨c,⟨f.k,g.k⟩⟩,?_⟩
  intro p
  apply Complex.ext
  · change f.x*p.re - g.x*p.im + f.k = f.x*p.re + f.y*p.im + f.k
    rw [y]; ring
  · change f.x*p.im + g.x*p.re + g.k = g.x*p.re + g.y*p.im + g.k
    rw [←x]; ring

def constantOne : Quad := {xx:=0,xy:=0,yy:=0,x:=0,y:=0,k:=1}
theorem constantOne_nonzero : ∃ z, constantOne.atPoint z≠0 :=
  ⟨0,by simp [constantOne,Quad.atPoint]⟩

theorem three_matches (a b c d e f : ℂ) (sign : 0 < area a b c*area d e f) :
    ∃ Z : Quad, (∃ x, Z.atPoint x≠0) ∧ ∃ m : Motion, ∀ p q, dist p a=dist q d →
      dist p b=dist q e → dist p c=dist q f → Z.atPoint p=0 ∨ m.act p=q := by
  classical
  obtain ⟨l,r,orient,transform⟩ := triangle_correspondence _ _ _ _ _ _ sign
  let Q := residual a d l r
  by_cases nonzero : ∃ x, Q.atPoint x ≠ 0
  · refine ⟨Q,nonzero,1,?_⟩
    intro p q h j k
    left
    rw [show Q.atPoint p = _ from eval_residual a d l r p,transform _ _ h j k,euclidSq_eq,euclidSq_eq,h,sub_self]
  · push_neg at nonzero
    have axis (x y : ℝ) := nonzero (⟨x,y⟩ : ℂ)
    dsimp only [Q,residual,Quad.atPoint] at axis
    have u : l.x^2+r.x^2=1 := by linear_combination (axis 1 0 + axis (-1) 0)/2 - axis 0 0
    have v : l.y^2+r.y^2=1 := by linear_combination (axis 0 1 + axis 0 (-1))/2 - axis 0 0
    have perp : l.x*l.y+r.x*r.y=0 := by linear_combination (axis 1 1 + axis 0 0 - axis 1 0 - axis 0 1)/2
    obtain ⟨m,act⟩ := direct_frame l r orient u v perp
    exact ⟨constantOne,constantOne_nonzero,m,fun p q h j k => Or.inr ((act p).trans (transform _ _ h j k))⟩

end
end Erdos132
end

section
-- Erdos132.ConicDiscriminant
namespace Erdos132
noncomputable section
open Classical

def affinePoint (l r : Form) (p : ℂ) : ℂ := ⟨l.eval p,r.eval p⟩

def Quad.affinePull (f : Quad) (l r : Form) : Quad :=
  ⟨f.xx*l.x^2+f.xy*l.x*r.x+f.yy*r.x^2,
   2*f.xx*l.x*l.y+f.xy*(l.x*r.y+l.y*r.x)+2*f.yy*r.x*r.y,
   f.xx*l.y^2+f.xy*l.y*r.y+f.yy*r.y^2,
   2*f.xx*l.x*l.k+f.xy*(l.x*r.k+l.k*r.x)+2*f.yy*r.x*r.k+f.x*l.x+f.y*r.x,
   2*f.xx*l.y*l.k+f.xy*(l.y*r.k+l.k*r.y)+2*f.yy*r.y*r.k+f.x*l.y+f.y*r.y,
   f.atPoint ⟨l.k,r.k⟩⟩

theorem Quad.affinePull_eval (f : Quad) (l r : Form) (p : ℂ) :
    (f.affinePull l r).atPoint p=f.atPoint (affinePoint l r p) := by
  dsimp [Quad.affinePull,Quad.atPoint,affinePoint,Form.eval]; ring

def Quad.discriminant (f : Quad) : ℝ :=
  4*f.xx*f.yy*f.k+f.xy*f.x*f.y-f.xx*f.y^2-f.yy*f.x^2-f.k*f.xy^2

set_option maxHeartbeats 1500000 in
theorem Quad.discriminant_pull (f : Quad) (l r : Form) :
    (f.affinePull l r).discriminant=(l.x*r.y-l.y*r.x)^2*f.discriminant := by
  dsimp [Quad.discriminant,Quad.affinePull,Quad.atPoint]; ring

theorem Quad.coeff_proportional (f g : Quad) (μ : ℝ) (h : ∀ p, g.atPoint p=μ*f.atPoint p) :
    g.xx=μ*f.xx ∧ g.xy=μ*f.xy ∧ g.yy=μ*f.yy ∧ g.x=μ*f.x ∧ g.y=μ*f.y ∧ g.k=μ*f.k := by
  have h₀ := h 0; have h₁ := h 1; have h₂ := h (-1)
  have h₃ := h Complex.I; have h₄ := h (-Complex.I); have h₅ := h (1+Complex.I)
  simp [Quad.atPoint] at h₀ h₁ h₂ h₃ h₄ h₅
  constructor <;> repeat' apply And.intro
  all_goals linarith

theorem Quad.discriminant_multiplier (f : Quad) (l r : Form) {μ : ℝ}
    (nz : f.discriminant≠0) (h : ∀ p, f.atPoint (affinePoint l r p)=μ*f.atPoint p) :
    (l.x*r.y-l.y*r.x)^2=μ^3 := by
  have eq := f.coeff_proportional (f.affinePull l r) μ (fun p => (f.affinePull_eval l r p).trans (h p))
  apply mul_right_cancel₀ nz
  rw [← f.discriminant_pull,Quad.discriminant,eq.1,eq.2.1,eq.2.2.1,eq.2.2.2.1,eq.2.2.2.2.1,eq.2.2.2.2.2]
  dsimp [Quad.discriminant]; ring

/- In affine coordinates at three zeros, the quadratic is
Ax(x-1)+Bxy+Cy(y-1). Singularity would force one of the three
lines joining the zeros to be a component. -/
theorem Quad.discriminant_ne_of_three (f : Quad) (p q u : ℂ)
    (pq : p≠q) (pu : p≠u) (qu : q≠u) (hp : f.atPoint p=0)
    (hq : f.atPoint q=0) (hu : f.atPoint u=0) (noLine : ¬f.hasLine) : f.discriminant≠0 := by
  let l : Form := ⟨q.re-p.re,u.re-p.re,p.re⟩
  let r : Form := ⟨q.im-p.im,u.im-p.im,p.im⟩
  let g := f.affinePull l r
  have aff (s t : ℝ) : affinePoint l r ⟨s,t⟩=p+s*(q-p)+t*(u-p) := by
    apply Complex.ext <;> simp [affinePoint,Form.eval,l,r,Complex.mul_re,Complex.mul_im] <;> ring
  have val (s t : ℝ) : g.atPoint ⟨s,t⟩=f.atPoint (p+s*(q-p)+t*(u-p)) :=
    (f.affinePull_eval l r _).trans (congrArg f.atPoint (aff s t))
  have g₀ := val 0 0
  have g₁ := val 1 0
  have g₂ := val 0 1
  simp [Quad.atPoint] at g₀ g₁ g₂ hp hq hu
  have k0 : g.k=0 := by simpa [Quad.atPoint] using g₀.trans hp
  have gx : g.x= -g.xx := by linarith only [g₁,hq,k0]
  have gy : g.y= -g.yy := by linarith only [g₂,hu,k0]
  have xx : g.xx≠0 := by
    intro bad
    apply noLine
    refine ⟨p,q-p,sub_ne_zero.mpr pq.symm,fun t => ?_⟩
    have eq := val t 0
    simpa [Quad.atPoint,k0,gx,bad] using eq.symm
  have yy : g.yy≠0 := by
    intro bad
    apply noLine
    refine ⟨p,u-p,sub_ne_zero.mpr pu.symm,fun t => ?_⟩
    have eq := val 0 t
    simpa [Quad.atPoint,k0,gy,bad] using eq.symm
  have diag : g.xy-g.xx-g.yy≠0 := by
    intro bad
    apply noLine
    refine ⟨q,u-q,sub_ne_zero.mpr qu.symm,fun t => ?_⟩
    have eq := val (1-t) t
    rw [show p+((1-t:ℝ):ℂ)*(q-p)+(t:ℂ)*(u-p)=q+(t:ℂ)*(u-q) by push_cast; ring] at eq
    rw [←eq]
    dsimp [Quad.atPoint]; rw [k0,gx,gy]
    linear_combination ((1-t)*t)*bad
  intro bad
  have prod := f.discriminant_pull l r
  change g.discriminant=_ at prod
  rw [bad,mul_zero,Quad.discriminant,k0,gx,gy] at prod
  exact (mul_ne_zero (mul_ne_zero xx yy) diag) (by linear_combination prod)

end
end Erdos132
end

section
-- Erdos132.ConicLinearPart
namespace Erdos132

/- An orientation-preserving affine symmetry of a nonsingular noncircular
conic which preserves distances to one pair of pins has linear part ±I.
The determinant of the full homogeneous conic gives the cubed multiplier. -/
theorem conic_linear_part {a b c x y z w μ v : ℝ}
    (nonzero : a≠0 ∨ b≠0 ∨ c≠0) (nonscalar : a≠c ∨ b≠0)
    (orient : 0 < x*w-y*z) (cube : (x*w-y*z)^2=μ^3)
    (s₁ : x^2+z^2=1+v*a) (s₂ : x*y+z*w=v*b) (s₃ : y^2+w^2=1+v*c)
    (p₁ : a*x^2+2*b*x*z+c*z^2=μ*a)
    (p₂ : a*x*y+b*(x*w+y*z)+c*z*w=μ*b)
    (p₃ : a*y^2+2*b*y*w+c*w^2=μ*c) :
    (x=1 ∧ y=0 ∧ z=0 ∧ w=1) ∨ (x= -1 ∧ y=0 ∧ z=0 ∧ w= -1) := by
  let Δ := a*c-b^2
  let tr := a+c
  let h := x*w-y*z
  have hp : 0 < h := orient
  have muPos : 0 < μ := by
    by_contra! neg
    have n : μ^3 ≤ 0 := by simpa only [pow_succ] using mul_nonpos_of_nonneg_of_nonpos (sq_nonneg μ) neg
    nlinarith only [cube,n,sq_pos_of_pos orient]
  have detS : h^2=1+v*tr+v^2*Δ := by
    calc h^2 = (x^2+z^2)*(y^2+w^2)-(x*y+z*w)^2 := by dsimp [h]; ring
         _ = _ := by rw [s₁,s₂,s₃]; dsimp [tr,Δ]; ring
  have detP : h^2*Δ=μ^2*Δ := by
    calc h^2*Δ = (a*x^2+2*b*x*z+c*z^2)*(a*y^2+2*b*y*w+c*w^2)-
            (a*x*y+b*(x*w+y*z)+c*z*w)^2 := by dsimp [h,Δ]; ring
         _ = _ := by rw [p₁,p₂,p₃]; dsimp [Δ]; ring
  have traceP : h^2*tr=μ*(tr+2*v*Δ) := by
    calc h^2*tr = (x^2+z^2)*(a*y^2+2*b*y*w+c*w^2)+
            (y^2+w^2)*(a*x^2+2*b*x*z+c*z^2)-2*(x*y+z*w)*(a*x*y+b*(x*w+y*z)+c*z*w) := by
            dsimp [h,tr]; ring
         _ = _ := by rw [s₁,s₂,s₃,p₁,p₂,p₃]; dsimp [tr,Δ]; ring
  change h^2=μ^3 at cube
  have params : μ=1 ∧ v=0 := by
    by_cases flat : Δ=0
    · have tn : tr≠0 := by
        intro eq
        change a+c=0 at eq
        change a*c-b^2=0 at flat
        have az : a=0 := by nlinarith only [flat,congrArg (a*·) eq,sq_nonneg b,sq_nonneg a]
        have bz : b=0 := by rw [az] at flat; nlinarith only [flat,sq_nonneg b]
        rcases nonzero with hn|hn|hn <;> simp_all [tr]
      rw [flat,mul_zero,add_zero] at traceP
      have comp : h^2=μ := mul_right_cancel₀ tn traceP
      have one : μ=1 := by
        have factor : μ*(μ+1)*(μ-1)=0 := by linear_combination comp-cube
        exact sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_left (mul_ne_zero muPos.ne' (by linarith)))
      refine ⟨one,?_⟩
      rw [one] at comp
      rw [comp,flat,mul_zero,add_zero] at detS
      exact (mul_eq_zero.mp (by linarith only [detS] : v*tr=0)).resolve_right tn
    · have comp := mul_right_cancel₀ flat detP
      have one : μ=1 := by
        have factor : μ^2*(μ-1)=0 := by linear_combination comp-cube
        exact sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_left (pow_ne_zero _ muPos.ne'))
      refine ⟨one,?_⟩
      rw [one] at comp traceP
      simp only [one_pow] at comp
      rw [comp] at traceP
      have zero : v*Δ=0 := by linarith only [traceP]
      exact (mul_eq_zero.mp zero).resolve_right flat
  obtain ⟨rfl,rfl⟩ := params
  norm_num at cube s₁ s₂ s₃ p₁ p₂ p₃
  have hd : h=1 := cube.resolve_right (by linarith only [hp])
  change x*w-y*z=1 at hd
  have sq : (y+z)^2+(w-x)^2=0 := by linear_combination s₁+s₃-2*hd
  have hxw : w=x := by nlinarith only [sq,sq_nonneg (y+z),sq_nonneg (w-x)]
  have hyz : y= -z := by nlinarith only [sq,sq_nonneg (w-x),sq_nonneg (y+z)]
  subst w y
  have bz : 2*b*z=0 := by linear_combination x*p₁-z*p₂-(a*x+b*z)*s₁
  have ac : (c-a)*z=0 := by linear_combination z*p₁+x*p₂-(c*z+b*x)*s₁
  have zz : z=0 := by
    by_contra zn
    have hh := (mul_eq_zero.mp bz).resolve_right zn
    have eq := (mul_eq_zero.mp ac).resolve_right zn
    rcases nonscalar with na|nb
    · exact na (by linarith only [eq])
    · exact nb (by linarith only [hh])
  subst z
  simp at s₁ ⊢
  exact s₁

end Erdos132
end

section
-- Erdos132.ConicFive
namespace Erdos132
noncomputable section
open Finset
open Classical

private abbrev Coefficients := Fin 6 → ℝ

private def conicEval (z : ℂ) : Coefficients →ₗ[ℝ] ℝ where
  toFun c := c 0*z.re^2+c 1*z.re*z.im+c 2*z.im^2+c 3*z.re+c 4*z.im+c 5
  map_add' a b := by simp only [Pi.add_apply]; ring
  map_smul' r a := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

private def line (a b : ℂ) : Form :=
  ⟨a.im-b.im,b.re-a.re,b.im*a.re-b.re*a.im⟩

private def twoLines (f g : Form) : Coefficients :=
  ![f.x*g.x,f.x*g.y+f.y*g.x,f.y*g.y,f.x*g.k+f.k*g.x,f.y*g.k+f.k*g.y,f.k*g.k]

private theorem evaluate_lines (a b c d z : ℂ) :
    conicEval z (twoLines (line a b) (line c d)) = area a b z * area c d z := by
  simp [conicEval,twoLines,line,area]; ring

private theorem interpolate_five (p : Fin 5 → ℂ)
    (general : ∀ i j k, i≠j → j≠k → i≠k → area (p i) (p j) (p k) ≠ 0) (i : Fin 5) :
    ∃ q : Coefficients, ∀ j : Fin 5, conicEval (p j) q = if j=i then 1 else 0 := by
  let e := Equiv.swap (0 : Fin 5) i
  let q := twoLines (line (p (e 1)) (p (e 2))) (line (p (e 3)) (p (e 4)))
  have ei : e 0 = i := Equiv.swap_apply_left _ _
  have nonzero : conicEval (p i) q ≠ 0 := by
    rw [←ei]
    exact (evaluate_lines ..).trans_ne (mul_ne_zero
      (general _ _ _ (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide)))
      (general _ _ _ (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide))))
  have other (j : Fin 5) (diff : j ≠ i) : conicEval (p j) q=0 := by
    obtain ⟨k,rfl⟩ := e.surjective j
    dsimp only [q]
    rw [evaluate_lines]
    fin_cases k <;> first | exact (diff ei).elim | simp [area,mul_comm]
  refine ⟨(conicEval (p i) q)⁻¹ • q,?_⟩
  intro j
  by_cases same : j=i
  · subst j; simp [nonzero]
  · simp [same,other j same]

/- Any quadratic equations satisfied by five points in general position
are proportional. Products of the lines through two disjoint pairs give
five interpolation polynomials, so evaluation has rank five. -/
theorem quadratics_proportional_on_five (p : Fin 5 → ℂ)
    (general : ∀ i j k, i≠j → j≠k → i≠k → area (p i) (p j) (p k) ≠ 0)
    (f g : Quad) (nz : ∃ z, f.atPoint z≠0)
    (hf : ∀ i, f.atPoint (p i)=0) (hg : ∀ i, g.atPoint (p i)=0) :
    ∃ r : ℝ, ∀ z, g.atPoint z = r*f.atPoint z := by
  let E := LinearMap.pi (fun i => conicEval (p i))
  choose q hq using interpolate_five p general
  have onto : Function.Surjective E := by
    intro y
    refine ⟨∑ i, y i • q i,?_⟩
    ext j
    change conicEval (p j) (∑ i, y i • q i) = y j
    simp [map_sum,hq]
  have dim := E.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto] at dim
  have one : Module.finrank ℝ E.ker = 1 := by
    have hd : 5 + Module.finrank ℝ E.ker = 6 := by
      simpa only [finrank_top,Module.finrank_fin_fun] using dim
    omega
  let coeff (t : Quad) : Coefficients := ![t.xx,t.xy,t.yy,t.x,t.y,t.k]
  have eval (t : Quad) (z : ℂ) : conicEval z (coeff t) = t.atPoint z := by
    simp [conicEval,coeff,Quad.atPoint]
  have inKer (t : Quad) (h : ∀ i, t.atPoint (p i)=0) : coeff t ∈ E.ker :=
    LinearMap.mem_ker.mpr (funext (fun i => (eval t _).trans (h i)))
  let F : E.ker := ⟨coeff f,inKer f hf⟩
  let G : E.ker := ⟨coeff g,inKer g hg⟩
  have nonzero : F ≠ 0 := by
    intro h
    obtain ⟨z,hz⟩ := nz
    have hz' : coeff f = 0 := congrArg Subtype.val h
    exact hz (by rw [←eval,hz',map_zero])
  obtain ⟨r,hr⟩ := (finrank_eq_one_iff_of_nonzero' F nonzero).mp one G
  have hvec : r • coeff f = coeff g := congrArg Subtype.val hr
  exact ⟨r,fun z => by rw [←eval,←hvec,map_smul,smul_eq_mul,eval]⟩

end
end Erdos132
end

section
-- Erdos132.ConicRigidity
namespace Erdos132
noncomputable section
open Classical

theorem Quad.nonscalar_of_two (f : Quad) (p q : ℂ) (pq : p≠q) (hp : f.atPoint p=0)
    (hq : f.atPoint q=0) (det : f.discriminant≠0) (noCircle : ¬f.hasCircle) :
    f.xx≠f.yy ∨ f.xy/2≠0 := by
  by_contra! eq
  have xy : f.xy=0 := by linarith only [eq.2]
  have xx : f.xx≠0 := by
    intro z
    exact det (by simp [Quad.discriminant,xy,←eq.1,z])
  let o : ℂ := ⟨-f.x/(2*f.xx),-f.y/(2*f.xx)⟩
  obtain ⟨s,ns,zero⟩ : ∃ s : ℂ, s≠o ∧ f.atPoint s=0 := by
    by_cases n : p=o
    · exact ⟨q,fun h => pq (n.trans h.symm),hq⟩
    · exact ⟨p,n,hp⟩
  apply noCircle
  refine ⟨o,dist s o,dist_pos.mpr ns,?_⟩
  intro z same
  have h : euclidSq z o=euclidSq s o := by rw [euclidSq_eq,euclidSq_eq,same]
  have form : f.atPoint z-f.atPoint s=f.xx*(euclidSq z o-euclidSq s o) := by
    dsimp [Quad.atPoint,euclidSq,o]; rw [xy,←eq.1]
    field_simp [xx]; ring
  rw [h,sub_self,mul_zero,zero,sub_zero] at form
  exact form

private theorem identity_shift {f : Quad} {t p : ℂ} (noLine : ¬f.hasLine) (zero : f.atPoint p=0)
    (sh : ∀ z, f.atPoint (z+t)=f.atPoint z) : t=0 := by
  by_contra nt
  apply noLine
  refine ⟨p,t,nt,fun s => ?_⟩
  have h₁ := (sh p).trans zero
  have h₂ := (sh (p+t)).trans h₁
  dsimp [Quad.atPoint] at zero h₁ h₂ ⊢
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,add_zero] at *
  linear_combination (1-s)*(2-s)/2*zero+s*(2-s)*h₁+s*(s-1)/2*h₂

/- Five matched observers on the same conic force the affine correspondence
to be the identity or a half-turn. -/
theorem conic_affine_rigidity (f : Quad) (p : Fin 5 → ℂ) (l r : Form) (a d : ℂ)
    (general : ∀ i j k, i≠j → j≠k → i≠k → area (p i) (p j) (p k)≠0)
    (nz : ∃ z, f.atPoint z≠0)
    (noLine : ¬f.hasLine) (noCircle : ¬f.hasCircle)
    (onF : ∀ i, f.atPoint (p i)=0) (onImage : ∀ i, f.atPoint (affinePoint l r (p i))=0)
    (orient : 0 < l.x*r.y-l.y*r.x)
    (pins : ∀ i, dist (p i) a=dist (affinePoint l r (p i)) d) :
    (∀ z, affinePoint l r z=z) ∨ ∃ t, ∀ z, affinePoint l r z=t-z := by
  obtain ⟨μ,scale⟩ := quadratics_proportional_on_five p general f (f.affinePull l r) nz onF
    (fun i => (f.affinePull_eval l r _).trans (onImage i))
  have sc (z) : f.atPoint (affinePoint l r z)=μ*f.atPoint z := (f.affinePull_eval l r z).symm.trans (scale z)
  have tri := general 0 1 2 (by decide) (by decide) (by decide)
  have pair : p 0≠p 1 := fun h => tri (by simp [area,h])
  have det := f.discriminant_ne_of_three (p 0) (p 1) (p 2) pair
    (fun h => tri (by simp [area,h])) (fun h => tri (by simp [area,h]; ring)) (onF 0) (onF 1) (onF 2) noLine
  have ns := f.nonscalar_of_two _ _ pair (onF 0) (onF 1) det noCircle
  let G := residual a d l r
  obtain ⟨v,hv⟩ := quadratics_proportional_on_five p general f G nz onF (fun i => by
    change (residual a d l r).atPoint _=0
    rw [eval_residual,euclidSq_eq,euclidSq_eq,pins i]; exact sub_self _)
  have m := f.coeff_proportional (f.affinePull l r) μ scale
  have s := f.coeff_proportional G v hv
  dsimp only [G,residual] at s
  dsimp only [Quad.affinePull] at m
  have nonzero : f.xx≠0 ∨ f.xy/2≠0 ∨ f.yy≠0 := by
    by_contra! h
    have xy : f.xy=0 := by linarith only [h.2.1]
    exact det (by simp [Quad.discriminant,h.1,h.2.2,xy])
  have parts := conic_linear_part (v:=v) nonzero ns orient (f.discriminant_multiplier l r det sc)
    (by linarith only [s.1]) (by linarith only [s.2.1]) (by linarith only [s.2.2.1])
    (by linarith only [m.1]) (by linarith only [m.2.1]) (by linarith only [m.2.2.1])
  let t : ℂ := ⟨l.k,r.k⟩
  rcases parts with ⟨x,y,z,w⟩|⟨x,y,z,w⟩
  · have trans (u : ℂ) : affinePoint l r u=u+t := by
      apply Complex.ext <;> simp [affinePoint,Form.eval,t,x,y,z,w]
    have mu : μ=1 := by
      have h := f.discriminant_multiplier l r det sc
      rw [x,y,z,w] at h
      have fact : (μ-1)*((μ+1/2)^2+3/4)=0 := by linear_combination -h
      exact sub_eq_zero.mp ((mul_eq_zero.mp fact).resolve_right (by positivity))
    have tz := identity_shift noLine (onF 0) (fun z => by rw [←trans,sc,mu,one_mul])
    exact Or.inl (fun z => by rw [trans,tz,add_zero])
  · exact Or.inr ⟨t,fun u => by apply Complex.ext <;> simp [affinePoint,Form.eval,t,x,y,z,w] <;> ring⟩

end
end Erdos132
end

section
-- Erdos132.AcuteChainCore
namespace Erdos132
open Finset
noncomputable section
open Classical

structure AcuteChain (X : Finset ℂ) where
  ell : ℕ
  P : ℕ → ℂ
  mem : ∀ j < ell, P j ∈ X
  reMono : StrictMonoOn (fun j => (P j).re) (range ell : Finset ℕ)
  imMono : StrictMonoOn (fun j => (P j).im) (range ell : Finset ℕ)
  turn : ∀ i j k, i < j → j < k → k < ell → 0 < area (P i) (P j) (P k)

theorem AcuteChain.injective {X} (H : AcuteChain X) : Set.InjOn H.P (range H.ell : Finset ℕ) := by
  intro i hi j hj eq
  exact H.imMono.injOn hi hj (congrArg Complex.im eq)

theorem AcuteChain.length_le {X} (H : AcuteChain X) : H.ell ≤ X.card := by
  have sub : (range H.ell).image H.P ⊆ X := image_subset_iff.mpr (fun i h => H.mem i (mem_range.mp h))
  simpa only [card_image_of_injOn H.injective,card_range] using card_le_card sub

theorem exposing_of_notMem_hull_erase (Y : Finset ℂ) (p : ℂ)
    (miss : p ∉ convexHull ℝ ((Y.erase p : Finset ℂ) : Set ℂ)) :
    ∃ u v : ℝ, ∀ q ∈ Y, q ≠ p → u*q.re+v*q.im < u*p.re+v*p.im := by
  obtain ⟨g,t,lower,upper⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    ((Y.erase p).finite_toSet.isClosed_convexHull ℝ) miss
  have form (z : ℂ) : g 1*z.re+g Complex.I*z.im=g z := by
    have decomp : z.re • (1:ℂ) + z.im • Complex.I=z := by
      apply Complex.ext <;> simp [Complex.real_smul,Complex.mul_re,Complex.mul_im]
    calc _ = g (z.re • (1:ℂ) + z.im • Complex.I) := by
           rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]; ring
         _ = g z := congrArg g decomp
  refine ⟨g 1,g Complex.I,?_⟩
  intro q hq ne
  rw [form,form]
  exact (lower q (subset_convexHull ℝ _ (mem_erase.mpr ⟨ne,hq⟩))).trans upper

private def supportData (S : Finset ℂ) : Prop :=
  ∀ p ∈ S, ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧
    ∀ q ∈ S, q≠p → u*q.re-v*q.im < u*p.re-v*p.im

private theorem no_dominance {S : Finset ℂ} (supports : supportData S)
    {p q : ℂ} (hp : p ∈ S) (hq : q ∈ S) (ne : p≠q) (hx : p.re ≤ q.re) : p.im < q.im := by
  obtain ⟨u,v,pu,pv,top⟩ := supports p hp
  by_contra! opposite
  exact (not_lt_of_ge (sub_le_sub (mul_le_mul_of_nonneg_left hx pu)
    (mul_le_mul_of_nonneg_left opposite pv))) (top q hq ne.symm)

private theorem arc_from_supports {S X : Finset ℂ} (into : S ⊆ X) (supp : supportData S) :
    ∃ H : AcuteChain X, H.ell=S.card := by
  let height (p : ℂ) := p.re+p.im
  have strict {p q : ℂ} (hp : p ∈ S) (hq : q ∈ S) (lt : height p < height q) :
      p.re < q.re ∧ p.im < q.im := by
    have ne : p≠q := fun eq => lt.ne (congrArg height eq)
    have left : p.re < q.re := by
      by_contra! back
      have right := no_dominance supp hq hp ne.symm back
      dsimp only [height] at lt; linarith
    exact ⟨left,no_dominance supp hp hq ne left.le⟩
  have heightInj : Set.InjOn height S := by
    intro p hp q hq eq
    by_contra ne
    rcases le_total p.re q.re with left | right
    · have h := no_dominance supp hp hq ne left
      dsimp only [height] at eq; linarith
    · have h := no_dominance supp hq hp (Ne.symm ne) right
      dsimp only [height] at eq; linarith
  let V := S.image height
  let F := V.orderIsoOfFin (card_image_of_injOn heightInj)
  have pointOf (x : ↥V) : ∃ p ∈ S, height p=x.val := mem_image.mp x.property
  choose atHeight inS atValue using pointOf
  let P (i : ℕ) := if hi : i < S.card then atHeight (F ⟨i,hi⟩) else 0
  have mem (i : ℕ) (hi : i < S.card) : P i ∈ S := by simpa [P,hi] using inS (F ⟨i,hi⟩)
  have ordered {i j : ℕ} (lt : i < j) (bound : j < S.card) : (P i).re < (P j).re ∧ (P i).im < (P j).im := by
    have hi := lt.trans bound
    apply strict (mem _ hi) (mem _ bound)
    simpa only [P,dif_pos hi,dif_pos bound,atValue] using
      (show (F ⟨i,hi⟩).val < (F ⟨j,bound⟩).val from F.strictMono (show (⟨i,hi⟩:Fin S.card)<⟨j,bound⟩ from lt))
  refine ⟨⟨S.card,P,fun i hi => into (mem i hi),?_,?_,?_⟩,rfl⟩
  · exact fun _ _ _ hj lt => (ordered lt (mem_range.mp hj)).1
  · exact fun _ _ _ hj lt => (ordered lt (mem_range.mp hj)).2
  intro i j k ij jk hk
  let a := P i
  let m := P j
  let c := P k
  obtain ⟨u,v,_,nonneg,expose⟩ := supp m (mem _ (jk.trans hk))
  have l : 0 < m.re-a.re := sub_pos.mpr (ordered ij (jk.trans hk)).1
  have r : 0 < c.re-m.re := sub_pos.mpr (ordered jk hk).1
  have h₁ := expose a (mem _ (ij.trans (jk.trans hk))) (fun eq => l.ne' (by rw [eq]; ring))
  have h₂ := expose c (mem _ hk) (fun eq => r.ne' (by rw [eq]; ring))
  have ia := mul_lt_mul_of_pos_right h₁ r
  have ic := mul_lt_mul_of_pos_right h₂ l
  have sign : 0 < v*area a m c := by unfold area; nlinarith only [add_lt_add ia ic]
  exact pos_of_mul_pos_right sign nonneg

private def axisSign (b : Bool) : ℝ := if b then 1 else -1
private theorem unitSign (b : Bool) : axisSign b*axisSign b=1 := by cases b <;> norm_num [axisSign]
private def orientAxes (b : Bool×Bool) (z : ℂ) : ℂ := ⟨axisSign b.1*z.re,axisSign b.2*z.im⟩

theorem chain_of_exposed_subset (X L : Finset ℂ) (subL : L ⊆ X)
    (expose : ∀ p ∈ L, ∃ u v : ℝ, ∀ q ∈ L, q ≠ p →
      u*q.re+v*q.im < u*p.re+v*p.im) :
    ∃ f : ℂ → ℂ, Isometry f ∧ ∃ H : AcuteChain (X.image f), L.card ≤ 4*H.ell := by
  choose! u v maximum using expose
  let dir (p : ℂ) := (decide (0 ≤ u p),decide (v p ≤ 0))
  let bin (b : Bool×Bool) := L.filter (dir · = b)
  obtain ⟨d,_,big⟩ := (univ : Finset (Bool×Bool)).exists_max_image (fun d => (bin d).card) univ_nonempty
  have count : L.card ≤ 4*(bin d).card := by
    have sum := card_eq_sum_card_fiberwise (s:=L) (t:=(univ : Finset (Bool×Bool)))
      (f:=dir) (fun _ _ => mem_univ _)
    exact sum.le.trans (by simpa [bin] using sum_cap univ (fun q => (bin q).card) _ big)
  let f := orientAxes d
  have iso : Isometry f := Isometry.of_dist_eq (by
    intro x y
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [←euclidSq_eq,←euclidSq_eq]
    dsimp only [euclidSq,f,orientAxes]
    linear_combination (x.re-y.re)^2*unitSign d.1 + (x.im-y.im)^2*unitSign d.2)
  have support : supportData ((bin d).image f) := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨pL,direction⟩ := mem_filter.mp hp
    have signs : 0 ≤ u p * axisSign d.1 ∧ 0 ≤ -(v p * axisSign d.2) := by
      rw [←direction]
      simp only [dir,axisSign,decide_eq_true_eq]
      constructor <;> split <;> simp_all <;> linarith
    refine ⟨u p*axisSign d.1,-(v p*axisSign d.2),signs.1,signs.2,?_⟩
    intro z hz ne
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
    have val (z : ℂ) : (u p*axisSign d.1)*(f z).re - (-(v p*axisSign d.2))*(f z).im =
        u p*z.re + v p*z.im := by
      dsimp only [f,orientAxes]
      linear_combination (u p*z.re)*unitSign d.1 + (v p*z.im)*unitSign d.2
    rw [val,val]
    exact maximum p pL q (mem_filter.mp hq).1 (fun eq => ne (congrArg f eq))
  obtain ⟨H,size⟩ := arc_from_supports (image_subset_image ((filter_subset ..).trans subL)) support
  exact ⟨f,iso,H,by simpa [size,card_image_of_injective _ iso.injective] using count⟩

end
end Erdos132
end

section
-- Erdos132.PopularProducts
namespace Erdos132
open Finset
open scoped Pointwise
noncomputable section
open Classical

variable {G : Type*} [Group G] [DecidableEq G]

private def starts (A : Finset G) (u : G) := A.filter (fun a => a*u ∈ A)

private theorem starts_inv (A : Finset G) (u : G) :
    (starts A u⁻¹).card = (starts A u).card := by
  apply card_bij' (fun a _ => a*u⁻¹) (fun a _ => a*u)
  · intro a ha
    obtain ⟨h,hu⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hu,by simpa [mul_assoc] using h⟩
  · intro a ha
    obtain ⟨h,hu⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hu,by simpa [mul_assoc] using h⟩
  · intro a _; simp [mul_assoc]
  · intro a _; simp [mul_assoc]

private theorem energy_switch (A : Finset G) : mulEnergy A A⁻¹ ≤ mulEnergy A⁻¹ A := by
  unfold mulEnergy
  apply card_le_card_of_injOn (fun p : (G × G) × G × G => ((p.1.2⁻¹,p.2.2),(p.1.1,p.2.1⁻¹)))
  · rintro ⟨⟨a,b⟩,x,y⟩ hp
    obtain ⟨hm,eq⟩ := mem_filter.mp hp
    simp only [mem_product,mem_inv'] at hm
    refine mem_filter.mpr ⟨?_,?_⟩
    · simp only [mem_product,mem_inv',inv_inv]
      exact ⟨⟨hm.1.2,hm.2.2⟩,hm.1.1,hm.2.1⟩
    change a*x=b*y at eq
    change b⁻¹*a=y*x⁻¹
    calc b⁻¹*a = b⁻¹*(a*x)*x⁻¹ := by group
         _ = y*x⁻¹ := by rw [eq]; group
  · rintro ⟨⟨a,b⟩,x,y⟩ _ ⟨⟨c,d⟩,z,w⟩ _ h
    simpa only [Prod.mk.injEq,inv_inj,and_assoc,and_left_comm,and_comm] using h

private theorem product_fibre (A : Finset G) (u : G) :
    ((A⁻¹ ×ˢ A).filter (fun xy => xy.1*xy.2=u)).card = (starts A u).card := by
  apply card_bij' (fun p _ => p.1⁻¹) (fun a _ => (a⁻¹,a*u))
  · rintro ⟨x,y⟩ hp
    obtain ⟨h,eq⟩ := mem_filter.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp h
    change x*y=u at eq
    exact mem_filter.mpr ⟨mem_inv'.mp hx,by simpa [←eq] using hy⟩
  · intro a ha
    obtain ⟨h,hu⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_product.mpr ⟨inv_mem_inv h,hu⟩,by simp⟩
  · rintro ⟨x,y⟩ h
    obtain ⟨_,eq⟩ := mem_filter.mp h
    change x*y=u at eq
    simp [←eq]
  · intro a _; simp

private theorem many_popular (A : Finset G) (Q : ℕ) (ne : A.Nonempty)
    (small : (A*A⁻¹).card ≤ Q*A.card) :
    ∃ U : Finset G, U⁻¹=U ∧ A.card ≤ 2*Q*U.card ∧
      ∀ u ∈ U, A.card < 2*Q*(starts A u).card := by
  let S := A⁻¹*A
  let f := fun u => (starts A u).card
  let U := S.filter (fun u => A.card < 2*Q*f u)
  have hmem (u) : u ∈ U ↔ A.card < 2*Q*f u := by
    refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
    have pos : 0 < f u := by by_contra! hz; rw [Nat.eq_zero_of_le_zero hz,mul_zero] at h; omega
    obtain ⟨a,ha⟩ := card_pos.mp pos
    obtain ⟨ha,hu⟩ := mem_filter.mp ha
    simpa using mul_mem_mul (inv_mem_inv ha) hu
  have total : ∑ u ∈ S, f u = A.card^2 := by
    simp only [f,←product_fibre]
    rw [←card_eq_sum_card_fiberwise (fun p (hp : p ∈ A⁻¹ ×ˢ A) =>
      mul_mem_mul (mem_product.mp hp).1 (mem_product.mp hp).2),card_product,card_inv,pow_two]
  have en : mulEnergy A⁻¹ A = ∑ u ∈ S, (f u)^2 := by
    rw [mulEnergy_eq_sum_sq']; simp only [product_fibre,f,S]
  have low := le_card_mul_mul_mulEnergy A A⁻¹
  rw [card_inv] at low
  have l := low.trans (Nat.mul_le_mul small (energy_switch A))
  have cube : A.card^3 ≤ Q * ∑ u ∈ S, (f u)^2 := by
    apply Nat.le_of_mul_le_mul_left (c:=A.card) _ ne.card_pos
    rw [←en]; nlinarith only [l]
  have each (u : G) : 2*Q*(f u)^2 ≤
      (if A.card < 2*Q*f u then 2*Q*A.card^2 else 0) + A.card*f u := by
    by_cases h : A.card < 2*Q*f u
    · rw [if_pos h]
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_filter_le ..) 2)).trans
        (Nat.le_add_right _ _)
    · rw [if_neg h,zero_add]
      simpa [pow_two,mul_assoc] using Nat.mul_le_mul_right (f u) (Nat.le_of_not_gt h)
  have upper := sum_le_sum (fun u (_ : u ∈ S) => each u)
  rw [←mul_sum,sum_add_distrib,←sum_filter, sum_const, nsmul_eq_mul,←mul_sum,total] at upper
  change 2*Q*∑ u ∈ S, (f u)^2 ≤ U.card*(2*Q*A.card^2) + A.card*A.card^2 at upper
  refine ⟨U,?_,?_,fun u hu => (hmem u).mp hu⟩
  · ext u
    simp only [mem_inv',hmem,f,starts_inv]
  · apply Nat.le_of_mul_le_mul_right (c:=A.card^2) _ (pow_pos ne.card_pos _)
    nlinarith only [upper,cube]

/- Inserting a popular factor increases the size by at most 2Q².
Each witness a, au ∈ A splits x = b u c⁻¹ into (b a⁻¹)((au)c⁻¹). -/
private theorem insert_popular (A B U : Finset G) (Q : ℕ) (ne : A.Nonempty)
    (small : (A*A⁻¹).card ≤ Q*A.card)
    (pop : ∀ u ∈ U, A.card < 2*Q*(starts A u).card) :
    (B*U*A⁻¹).card ≤ 2*Q^2*(B*A⁻¹).card := by
  let S := B*U*A⁻¹
  have rep (x) (hx : x ∈ S) :
      ∃ b ∈ B, ∃ u ∈ U, ∃ c ∈ A, b*u*c⁻¹=x := by
    obtain ⟨y,hy,z,hz,eq⟩ := mem_mul.mp hx
    obtain ⟨b,hb,u,hu,rfl⟩ := mem_mul.mp hy
    exact ⟨b,hb,u,hu,z⁻¹,mem_inv'.mp hz,by simpa using eq⟩
  choose! b hb u hu c hc eq using rep
  let W := (S ×ˢ A).filter (fun p => p.2*u p.1 ∈ A)
  let split (p : G × G) := (b p.1*p.2⁻¹, p.2*u p.1*(c p.1)⁻¹)
  have product (p : G × G) (hp : p ∈ W) : (split p).1*(split p).2 = p.1 := by
    have hx := (mem_product.mp (mem_filter.mp hp).1).1
    calc _ = b p.1*u p.1*(c p.1)⁻¹ := by dsimp [split]; group
         _ = _ := eq p.1 hx
  have maps : Set.MapsTo split W ((B*A⁻¹) ×ˢ (A*A⁻¹) : Finset _) := by
    intro p hp
    obtain ⟨hm,ha⟩ := mem_filter.mp hp
    obtain ⟨hx,h⟩ := mem_product.mp hm
    exact mem_product.mpr ⟨mul_mem_mul (hb _ hx) (inv_mem_inv h),
      mul_mem_mul ha (inv_mem_inv (hc _ hx))⟩
  have inj : Set.InjOn split (W : Set _) := by
    rintro ⟨x,a⟩ hp ⟨y,d⟩ hq he
    have first := congrArg (fun q : G × G => q.1*q.2) he
    change (split (x,a)).1*(split (x,a)).2 = (split (y,d)).1*(split (y,d)).2 at first
    obtain rfl : x=y := (product _ hp).symm.trans (first.trans (product _ hq))
    have second := congrArg Prod.fst he
    change b x*a⁻¹=b x*d⁻¹ at second
    exact Prod.ext rfl (inv_injective (mul_left_cancel second))
  have cap := card_le_card_of_injOn split maps inj
  rw [card_product] at cap
  have sz : W.card = ∑ x ∈ S, (starts A (u x)).card := by
    simp only [W,starts,card_eq_sum_ones,sum_filter,sum_product]
  have count := sum_le_sum (fun x (hx : x ∈ S) => (pop _ (hu _ hx)).le)
  rw [sum_const,nsmul_eq_mul,←mul_sum,←sz] at count
  have bound := count.trans (Nat.mul_le_mul_left (2*Q)
    (cap.trans (Nat.mul_le_mul_left (B*A⁻¹).card small)))
  apply Nat.le_of_mul_le_mul_right (c:=A.card) _ ne.card_pos
  change S.card*A.card ≤ _
  calc _ ≤ _ := bound
       _ = _ := by ring

/- The noncommutative popular-products estimate (Tao, Proposition 4.5)
in the finite cardinal form used for the group of plane motions. -/
theorem popular_products (A : Finset G) (Q : ℕ) (ne : A.Nonempty)
    (_positive : 0 < Q) (small : (A*A⁻¹).card ≤ Q*A.card) :
    ∃ U : Finset G, U⁻¹=U ∧ A.card ≤ 2*Q*U.card ∧
    (∀ u ∈ U, A.card < 2*Q*(A.filter (fun a => a*u ∈ A)).card) ∧
    (∀ j : ℕ, 0 < j → (A*U^j*A⁻¹).card ≤ 2^j*Q^(2*j+1)*A.card) := by
  obtain ⟨U,sym,size,pop⟩ := many_popular A Q ne small
  refine ⟨U,sym,size,pop,?_⟩
  have sizes (j : ℕ) : (A*U^j*A⁻¹).card ≤ 2^j*Q^(2*j+1)*A.card := by
    induction j with
    | zero => simpa using small
    | succ j ih =>
      rw [pow_succ U,←mul_assoc A]
      have h := (insert_popular A (A*U^j) U Q ne small pop).trans
        (Nat.mul_le_mul_left (2*Q^2) ih)
      calc _ ≤ _ := h
           _ = _ := by rw [show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add,pow_succ 2]; ring
  exact fun j _ => sizes j


end
end Erdos132
end

section
-- Erdos132.SmallProducts
namespace Erdos132
open Finset Motion
open scoped Pointwise
noncomputable section
open Classical

private theorem dense_slice {G : Type*} [Group G] [DecidableEq G]
    (A U : Finset G) {c : ℕ} (ne : A.Nonempty)
    (freq : ∀ g ∈ U, A.card ≤ c*(A.filter fun a => a*g ∈ A).card) :
    ∃ a ∈ A, U.card ≤ c*(U.filter fun g => a*g ∈ A).card := by
  let hits (a : G) := U.filter fun g => a*g ∈ A
  obtain ⟨v,hv,maxRow⟩ := A.exists_max_image (fun a => (hits a).card) ne
  have transpose : (∑ g ∈ U, (A.filter fun a => a*g ∈ A).card) =
      ∑ a ∈ A, (hits a).card := by
    simp only [hits,card_eq_sum_ones,sum_filter]
    exact sum_comm
  have total := sum_le_sum freq
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,←mul_sum,transpose] at total
  refine ⟨v,hv,Nat.le_of_mul_le_mul_right (c:=A.card) ?_ ne.card_pos⟩
  calc _ ≤ c * ∑ a ∈ A, (hits a).card := total
       _ ≤ c * (A.card*(hits v).card) := Nat.mul_le_mul_left c (sum_cap A _ _ maxRow)
       _ = _ := by ring

/- A nonzero translation conjugated by an isometry records its rotation.
In the product y · x · t · x⁻¹ the linear part first recovers y; left
cancellation then recovers the direction by which x moved the translation. -/
private theorem commutator_growth (U W : Finset Motion) (inverse : U⁻¹=U) (sub : W ⊆ U)
    (unique : Set.InjOn Motion.rot W) {a b : Motion} (ha : a ∈ W) (hb : b ∈ W)
    (ne : a*b ≠ b*a) : W.card^2 ≤ (U^7).card := by
  let t := (a*b)*(b*a)⁻¹
  have invMem {m : Motion} (h : m ∈ W) : m⁻¹ ∈ U := inverse ▸ inv_mem_inv (sub h)
  have linear : t.rot=1 := by simp [t,mul_comm,mul_left_comm,mul_assoc]
  have nz : t.shift≠0 := by
    intro zero
    have id : t=1 := Motion.ext' linear zero
    exact ne (mul_inv_eq_one.mp id)
  have transIn : t ∈ U^4 := by
    have base := mul_mem_mul (mul_mem_mul (sub ha) (sub hb)) (mul_mem_mul (invMem ha) (invMem hb))
    simpa only [t,mul_inv_rev,show (4:ℕ)=2+2 by decide,pow_add,pow_two] using base
  let spin (x : Motion) := x*t*x⁻¹
  have coeff (x : Motion) : (spin x).rot=1 := by simp [spin,linear]
  have vec (x : Motion) : (spin x).shift=(x.rot:ℂ)*t.shift := by simp [spin,linear]
  let code (p : Motion × Motion) := p.2*spin p.1
  have inSet (p : Motion×Motion) (hp : p ∈ W ×ˢ W) : code p ∈ U^7 := by
    obtain ⟨first,second⟩ := mem_product.mp hp
    have member := mul_mem_mul (sub second) (mul_mem_mul (mul_mem_mul (sub first) transIn) (invMem first))
    change code p ∈ U*((U*U^4)*U) at member
    simpa only [←pow_succ',←pow_succ] using member
  have inject : Set.InjOn code (W ×ˢ W : Finset _) := by
    rintro ⟨x,y⟩ a' ⟨u,v⟩ b' eq
    obtain ⟨hx,hy⟩ := mem_product.mp a'
    obtain ⟨hu,hv⟩ := mem_product.mp b'
    change y*spin x=v*spin u at eq
    have rotation := congrArg Motion.rot eq
    simp only [rot_mul,coeff,mul_one] at rotation
    obtain rfl := unique hy hv rotation
    have displacement := congrArg Motion.shift (mul_left_cancel eq)
    rw [vec,vec] at displacement
    exact Prod.ext (unique hx hu (Circle.ext (mul_right_cancel₀ nz displacement))) rfl
  simpa only [card_product,pow_two] using card_le_card_of_injOn code inSet inject

private theorem shared_fixed_point {W : Finset Motion} (many : 1 < W.card)
    (rotUnique : Set.InjOn Motion.rot W)
    (comm : ∀ g ∈ W, ∀ v ∈ W, g*v=v*g) : ∃ o : ℂ, ∀ v ∈ W, v.act o=o := by
  obtain ⟨g,hg,h,hh,neq⟩ := one_lt_card.mp many
  have pick : ∃ r ∈ W, r.rot≠1 := by
    by_cases e : g.rot=1
    · exact ⟨h,hh,fun f => neq (rotUnique hg hh (e.trans f.symm))⟩
    · exact ⟨g,hg,e⟩
  obtain ⟨r,hr,ne⟩ := pick
  have den : (1:ℂ)-(r.rot:ℂ)≠0 := sub_ne_zero.mpr (fun e => ne (Circle.ext e.symm))
  refine ⟨r.shift/(1-(r.rot:ℂ)),?_⟩
  intro v hv
  have relation := congrArg Motion.shift (comm v hv r hr)
  simp only [shift_mul] at relation
  unfold Motion.act
  field_simp [den]
  linear_combination relation

theorem small_products (S T : Finset Motion) (k J Q s : ℕ)
    (hQ : Q=(k*J)^2) (posQ : 0 < Q) (posJ : 0 < J)
    (room : 4096*Q^19*J < s) (sS : s ≤ J*S.card) (sT : s ≤ J*T.card)
    (mixed : (S⁻¹*T).card ≤ k*s) (rot : Set.InjOn Motion.rot S) (p : ℂ) :
    ∃ V : Finset Motion, V ⊆ S ∧ s ≤ (4*Q^2*J)*V.card ∧
      ∃ o : ℂ, ∃ R : ℝ, ∀ v ∈ V, dist (v.act p) o=R := by
  let A := S⁻¹
  have nA : A.card=S.card := card_inv _
  have enough : 4096*Q^19 < A.card := by
    by_contra! short
    rw [nA] at short
    nlinarith only [Nat.mul_le_mul_left J short,sS,room]
  have existsA : A.Nonempty := card_pos.mp (by omega)
  have nT : 0 < T.card := by
    by_contra! h
    have z : T.card=0 := by omega
    rw [z,mul_zero] at sT
    omega
  have doubling : (A*A⁻¹).card ≤ Q*A.card := by
    have triangle := ruzsa_triangle_inequality_mulInv_mul_mul A T A
    have l := Nat.pow_le_pow_left mixed 2
    change (A*T).card^2 ≤ (k*s)^2 at l
    have counts := Nat.mul_le_mul_left (k^2) (Nat.mul_le_mul sS sT)
    rw [←nA] at counts
    apply Nat.le_of_mul_le_mul_right (c:=T.card) _ nT
    rw [hQ]; nlinarith only [triangle,l,counts]
  obtain ⟨U,sym,cover,pop,iter⟩ := popular_products A Q existsA posQ doubling
  obtain ⟨a,ha,rich⟩ := dense_slice A U existsA (fun u hu => (pop u hu).le)
  let W := U.filter fun g => a*g ∈ A
  let embed (g : Motion) := (a*g)⁻¹
  have isIn (g) (h : g ∈ W) : embed g ∈ S := by
    have m := inv_mem_inv (mem_filter.mp h).2
    simpa [A,embed] using m
  have unique : Set.InjOn Motion.rot W := by
    intro x hx y hy equal
    have eq := rot (isIn _ hx) (isIn _ hy) (by simp [embed,equal])
    exact mul_left_cancel (inv_injective eq)
  have mass : A.card ≤ 4*Q^2*W.card := by
    change U.card ≤ 2*Q*W.card at rich
    nlinarith only [cover,Nat.mul_le_mul_left (2*Q) rich]
  have limit : (U^7).card ≤ 128*Q^15*A.card := by
    have embedU : (U^7).card ≤ (A*U^7*A⁻¹).card := card_le_card_of_injOn (fun x => a*x*a⁻¹)
      (fun x hx => mul_mem_mul (mul_mem_mul ha hx) (inv_mem_inv ha))
      (fun _ _ _ _ eq => mul_left_cancel (mul_right_cancel eq))
    exact embedU.trans (by simpa using iter 7 (by decide))
  have commute (x) (hx : x ∈ W) (y) (hy : y ∈ W) : x*y=y*x := by
    by_contra ne
    have upper := (commutator_growth U W sym (filter_subset ..) unique hx hy ne).trans limit
    have sq := Nat.pow_le_pow_left mass 2
    have scale := Nat.mul_le_mul_left (16*Q^4) upper
    have contradiction := Nat.mul_lt_mul_of_pos_right enough existsA.card_pos
    nlinarith only [sq,scale,contradiction,Nat.zero_le (Q^19*A.card)]
  have two : 1 < W.card := by
    by_contra! small
    have powers : Q^2 ≤ Q^19 := Nat.pow_le_pow_right posQ (by decide)
    nlinarith only [Nat.mul_le_mul_left (4*Q^2) small,powers,mass,enough,Nat.zero_le (Q^19)]
  obtain ⟨o,fixed⟩ := shared_fixed_point two unique commute
  have embedInj : Function.Injective embed := fun _ _ eq => mul_left_cancel (inv_injective eq)
  refine ⟨W.image embed,?_,?_,o,dist (a⁻¹.act p) o,?_⟩
  · rintro _ h
    obtain ⟨g,hg,rfl⟩ := mem_image.mp h
    exact isIn g hg
  · rw [card_image_of_injective W embedInj]
    rw [←nA] at sS
    nlinarith only [sS,Nat.mul_le_mul_left J mass]
  · intro m hm
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hm
    have eq := dist_act g ((embed g).act p) o
    simpa only [embed,mul_inv_rev,act_mul,act_act_inv,fixed g hg] using eq.symm

end
end Erdos132
end

section
-- Erdos132.Blocks
namespace Erdos132
open Finset
open scoped Pointwise
noncomputable section
open Classical

def blockPairs {α : Type*} (I : Finset α) (P : α → α → Prop) : Finset (α × α) :=
  (I ×ˢ I).filter (fun ij => P ij.1 ij.2)

@[simp] theorem mem_blockPairs {α : Type*} {I : Finset α} {P : α → α → Prop} {q : α × α} :
    q ∈ blockPairs I P ↔ q ∈ I ×ˢ I ∧ P q.1 q.2 := Finset.mem_filter

private theorem indicator_card {α : Type*} (I : Finset α) (P : α → Prop) :
    (I.filter P).card = ∑ i ∈ I, if P i then 1 else 0 := by
  simpa only [Nat.cast_id] using (Finset.natCast_card_filter (R := ℕ) P I)

theorem rows_count {α : Type*} (I : Finset α) (P : α → α → Prop) :
    (blockPairs I P).card = ∑ x ∈ I, (I.filter (P x)).card := by
  simp only [blockPairs, indicator_card, Finset.sum_product]

theorem cols_count {α : Type*} (I : Finset α) (P : α → α → Prop) :
    (blockPairs I P).card = ∑ y ∈ I, (I.filter (fun x => P x y)).card := by
  rw [rows_count]
  simp only [indicator_card]
  exact sum_comm

theorem thin_row {α : Type*} {I : Finset α} (hn : I.Nonempty) (P : α → α → Prop) :
    ∃ x ∈ I, I.card * (I.filter (P x)).card ≤ (blockPairs I P).card := by
  obtain ⟨i,hi,least⟩ := I.exists_min_image (fun t => (I.filter (P t)).card) hn
  use i, hi
  rw [rows_count]
  simpa using Finset.sum_le_sum least

theorem few_missing {α : Type*} [DecidableEq α] (I : Finset α) (P : α → α → Prop) :
    (I.filter (fun i => ∀ j ∈ I, P i j)).card * I.card ≤ (blockPairs I P).card := by
  rw [← card_product]
  exact card_le_card (fun q h => by
    obtain ⟨i,j⟩ := mem_product.mp h
    obtain ⟨mem,all⟩ := mem_filter.mp i
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem,j⟩,all _ j⟩)

theorem act_collision {u v : Motion} (hne : u ≠ v) {p q : ℂ}
    (hp : u.act p = v.act p) (hq : u.act q = v.act q) : p=q := by
  by_contra pq
  unfold Motion.act at hp hq
  have cancel : ((u.rot:ℂ) - (v.rot:ℂ)) * (p-q) = 0 := by linear_combination hp - hq
  have rot := sub_eq_zero.mp ((mul_eq_zero.mp cancel).resolve_right (sub_ne_zero.mpr pq))
  have sh : u.shift = v.shift := by simpa [rot] using hp
  exact hne (Motion.ext' (Subtype.ext rot) sh)

/- A fixed ordered pair of different motions has at most one coincident image.
All the other columns have at most two entries, by the bisector hypothesis. -/
private theorem motion_pair_bound (I : Finset ℕ) (p : ℕ → ℂ) (u v : Motion) (uv : u ≠ v)
    (unique : Set.InjOn p I)
    (bis : ∀ a b : ℂ, a ≠ b → (I.filter (fun i => dist (p i) a=dist (p i) b)).card ≤ 2) :
    (blockPairs I (fun i j => dist (p i) (u.act (p j)) = dist (p i) (v.act (p j)))).card
      ≤ 3*I.card := by
  let E := I.filter (fun j => u.act (p j) = v.act (p j))
  have cap : E.card ≤ 1 := card_le_one.mpr fun i hi j hj =>
    unique (mem_filter.mp hi).1 (mem_filter.mp hj).1
      (act_collision uv (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  rw [cols_count]
  calc
    _ ≤ ∑ j ∈ I, ((if j ∈ E then 1 else 0)*I.card + 2) := by
      apply sum_le_sum
      intro j hj
      by_cases h : j ∈ E
      · simp only [h,ite_true,one_mul]
        exact (card_filter_le ..).trans (by omega)
      · simp only [h,ite_false,zero_mul,zero_add]
        exact bis _ _ (fun eq => h (mem_filter.mpr ⟨hj,eq⟩))
    _ = (I.filter (· ∈ E)).card * I.card + I.card * 2 := by
      rw [sum_add_distrib, ← sum_mul, sum_boole]
      simp
    _ ≤ 3*I.card := by
      have sub : I.filter (· ∈ E) ⊆ E := fun _ h => (mem_filter.mp h).2
      have mult := Nat.mul_le_mul_right I.card ((card_le_card sub).trans cap)
      omega

theorem collision_count (I : Finset ℕ) (p : ℕ → ℂ) (M : Finset Motion)
    (hinj : Set.InjOn p I)
    (bis : ∀ a b : ℂ, a ≠ b → (I.filter (fun i => dist (p i) a=dist (p i) b)).card ≤ 2) :
    (blockPairs I (fun i j => ¬Set.InjOn (fun f : Motion => dist (p i) (f.act (p j))) M)).card
      ≤ M.card^2*(3*I.card) := by
  let F (uv : Motion × Motion) := blockPairs I (fun i j =>
    dist (p i) (uv.1.act (p j)) = dist (p i) (uv.2.act (p j)))
  calc
    _ ≤ (M.offDiag.biUnion F).card := by
      apply card_le_card
      intro q h
      have hpair := (@Finset.mem_filter (ℕ × ℕ) (fun ij =>
        ¬Set.InjOn (fun f : Motion => dist (p ij.1) (f.act (p ij.2))) M)
        (fun _ => Classical.propDecidable _) (I ×ˢ I) q).mp h
      obtain ⟨mem,bad⟩ := hpair
      have witness : ∃ u ∈ M, ∃ v ∈ M, dist (p q.1) (u.act (p q.2)) =
          dist (p q.1) (v.act (p q.2)) ∧ u ≠ v := by
        by_contra! no
        exact bad (fun _ hu _ hv eq => no _ hu _ hv eq)
      obtain ⟨u,hum,v,hvm,eq,ne⟩ := witness
      exact mem_biUnion.mpr ⟨(u,v),mem_offDiag.mpr ⟨hum,hvm,ne⟩,mem_filter.mpr ⟨mem,eq⟩⟩
    _ ≤ ∑ uv ∈ M.offDiag, (F uv).card := card_biUnion_le
    _ ≤ ∑ _uv ∈ M.offDiag, 3*I.card := sum_le_sum (fun uv huv =>
      motion_pair_bound I p uv.1 uv.2 (mem_offDiag.mp huv).2.2 hinj bis)
    _ ≤ _ := by
      have bound : M.offDiag.card ≤ M.card^2 := by
        rw [sq, ← card_product]
        exact card_le_card (fun q h => mem_product.mpr ⟨(mem_offDiag.mp h).1,(mem_offDiag.mp h).2.1⟩)
      simpa using Nat.mul_le_mul_right (3*I.card) bound

theorem relative_count {S T M : Finset Motion} (hS : S ⊆ M) (hT : T ⊆ M)
    (a b : ℂ) (A B : Finset ℂ) (hA : ∀ g ∈ S, g.act a ∈ A) (hB : ∀ g ∈ T, g.act b ∈ B)
    (hinj : Set.InjOn (fun f : Motion => dist a (f.act b)) (M⁻¹*M : Finset Motion)) :
    (S⁻¹*T).card ≤ (lengths A B).card := by
  apply card_le_card_of_injOn (fun f : Motion => dist a (f.act b)) _ (hinj.mono ?_)
  · intro f h
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_mul.mp h
    obtain ⟨t,ht,rfl⟩ := mem_inv.mp hu
    apply mem_image.mpr
    refine ⟨(t.act a,v.act b),mem_product.mpr ⟨hA _ ht,hB _ hv⟩,?_⟩
    change dist (t.act a) (v.act b) = dist a ((t⁻¹*v).act b)
    rw [← t.dist_act a ((t⁻¹*v).act b)]
    simp
  · intro f h
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_mul.mp h
    obtain ⟨t,ht,rfl⟩ := mem_inv.mp hu
    exact mul_mem_mul (inv_mem_inv (hS ht)) (hT hv)

end
end Erdos132
end

section
-- Erdos132.Selection
namespace Erdos132
open Finset
noncomputable section
open Classical

def admissible (V : ℕ → Finset ℂ) (k s i j : ℕ) : Prop :=
  i ≠ j ∧ (lengths (V i) (V j)).card ≤ k*s

def Anchors (V : ℕ → Finset ℂ) (b k s J F : ℕ) : Prop :=
  ∀ a < b, ∃ M : Finset Motion, ∃ Z : Finset Quad, M.card ≤ F ∧ Z.card ≤ F ∧
    (∀ f ∈ Z, ∃ z, f.atPoint z ≠ 0) ∧ ∀ i < b, admissible V k s a i →
    (∀ f ∈ Z, ∀ x ∈ V i, f.atPoint x ≠ 0) →
    ∃ p ∈ V i, ∃ S : Finset Motion, S ⊆ M ∧ s ≤ J*S.card ∧
      Set.InjOn (fun u : Motion => u.act p) S ∧ ∀ u ∈ S, u.act p ∈ V i

private theorem union_budget {α β : Type*} [DecidableEq β]
    (A : Finset α) (sets : α → Finset β) (k c : ℕ) (bound : ∀ i ∈ A, k*(sets i).card ≤ c) :
    k*(A.biUnion sets).card ≤ A.card*c := by
  calc _ ≤ k*∑ i ∈ A, (sets i).card := Nat.mul_le_mul_left k card_biUnion_le
       _ ≤ _ := by rw [mul_sum]; simpa using sum_le_sum bound

/- Exclude all blocks containing a difference of translation parts of two
distinct motions with equal linear part, before making any choices at the
observers. A chord of each such displacement belongs to at most one block. -/
theorem select_motions (V : ℕ → Finset ℂ) (b k s J F : ℕ) (hb : 0 < b)
    (hF : 200*F^2 ≤ b)
    (few : 10000*(blockPairs (range b) (fun i j => ¬admissible V k s i j)).card < b^2)
    (locus : ∀ f : Quad, (∃ z, f.atPoint z≠0) →
      200*F*((range b).filter (fun i => ∃ x ∈ V i, f.atPoint x=0)).card ≤ b)
    (once : ∀ v : ℂ, v ≠ 0 → ((range b).filter (fun i =>
      ∃ x ∈ V i, ∃ y ∈ V i, x-y=v)).card ≤ 1)
    (anchor : Anchors V b k s J F) :
    ∃ I : Finset ℕ, I ⊆ range b ∧ b ≤ 2*I.card ∧
    ∃ M : Finset Motion, M.card ≤ F ∧ ∃ p : ℕ → ℂ, ∃ S : ℕ → Finset Motion,
    ∀ i ∈ I, p i ∈ V i ∧ S i ⊆ M ∧ s ≤ J*(S i).card ∧
      Set.InjOn (fun u : Motion => u.act (p i)) (S i) ∧
      (∀ u ∈ S i, u.act (p i) ∈ V i) ∧ Set.InjOn Motion.rot (S i) := by
  let forbidden (i j : ℕ) : Prop := ¬admissible V k s i j
  obtain ⟨a,ha,thin⟩ := thin_row (Finset.nonempty_range_iff.mpr (by omega : b ≠ 0)) forbidden
  obtain ⟨M,Z,sm,sz,proper,chooseAt⟩ := anchor a (mem_range.mp ha)
  let row := @Finset.filter ℕ (forbidden a) (fun j => Classical.propDecidable (forbidden a j)) (range b)
  have sparseRow : 10000*row.card < b := by
    apply Nat.lt_of_mul_lt_mul_right (a:=b)
    simpa only [row,card_range,sq,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
      (Nat.mul_le_mul_left 10000 thin).trans_lt few
  let meet (f : Quad) := (range b).filter (fun i => ∃ x ∈ V i, f.atPoint x=0)
  let loci := Z.biUnion meet
  have sparseLoci : 200*loci.card ≤ b := by
    by_cases z : F=0
    · have : Z=∅ := card_eq_zero.mp (by omega)
      simp [loci,this]
    · apply Nat.le_of_mul_le_mul_left (c:=F) _ (Nat.pos_of_ne_zero z)
      calc F*(200*loci.card) = (200*F)*loci.card := by ring
           _ ≤ Z.card*b := union_budget Z meet _ _ (fun f hf => locus f (proper f hf))
           _ ≤ F*b := Nat.mul_le_mul_right _ sz
  let pairs := M.offDiag.filter (fun q => q.1.rot=q.2.rot)
  let repeatAt (q : Motion × Motion) := (range b).filter (fun i =>
    ∃ x ∈ V i, ∃ y ∈ V i, x-y=q.1.shift-q.2.shift)
  let repeats := pairs.biUnion repeatAt
  have rep : repeats.card ≤ F^2 := by
    have r := union_budget pairs repeatAt 1 1 (fun q hq => by
      obtain ⟨edge,same⟩ := mem_filter.mp hq
      have delta : q.1.shift-q.2.shift≠0 := fun t =>
        (mem_offDiag.mp edge).2.2 (Motion.ext' same (sub_eq_zero.mp t))
      simpa [repeatAt] using once _ delta)
    have sub : pairs ⊆ M ×ˢ M := fun _ h =>
      let t := mem_offDiag.mp (mem_filter.mp h).1
      mem_product.mpr ⟨t.1,t.2.1⟩
    have cs := card_le_card sub
    rw [card_product] at cs
    simpa only [one_mul,mul_one,sq] using r.trans (by
      simpa only [mul_one,sq] using cs.trans (Nat.mul_le_mul sm sm))
  let discarded := row ∪ loci ∪ repeats
  let I := range b \ discarded
  have inv (i) (hi : i ∈ I) : i < b ∧ i ∉ row ∧ i ∉ loci ∧ i ∉ repeats := by
    obtain ⟨mem,out⟩ := mem_sdiff.mp hi
    simp only [discarded,mem_union,not_or] at out
    exact ⟨mem_range.mp mem,out.1.1,out.1.2,out.2⟩
  have residual (i) (hi : i ∈ I) := chooseAt i (inv i hi).1
    (by by_contra bad; exact (inv i hi).2.1 ((@Finset.mem_filter ℕ (forbidden a) (fun j => Classical.propDecidable (forbidden a j)) (range b) i).mpr ⟨mem_range.mpr (inv i hi).1,bad⟩))
    (fun f hf x hx zero => (inv i hi).2.2.1 (mem_biUnion.mpr
      ⟨f,hf,mem_filter.mpr ⟨mem_range.mpr (inv i hi).1,x,hx,zero⟩⟩))
  choose! p hp S sub mass inject hits using residual
  refine ⟨I,sdiff_subset,?_,M,sm,p,S,?_⟩
  · have del := card_union_le (row ∪ loci) repeats
    have first := card_union_le row loci
    have bound := (Nat.mul_le_mul_left 200 rep).trans hF
    have gap := le_card_sdiff discarded (range b)
    simp only [card_range] at gap
    change b-discarded.card ≤ I.card at gap
    change discarded.card ≤ (row ∪ loci).card + repeats.card at del
    omega
  · intro i hi
    refine ⟨hp i hi,sub i hi,mass i hi,inject i hi,hits i hi,?_⟩
    intro u hu v hv equal
    by_contra ne
    apply (inv i hi).2.2.2
    apply mem_biUnion.mpr
    refine ⟨(u,v),mem_filter.mpr ⟨mem_offDiag.mpr ⟨sub i hi hu,sub i hi hv,ne⟩,equal⟩,?_⟩
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (inv i hi).1,_,hits i hi u hu,_,hits i hi v hv,?_⟩
    change (u.rot:ℂ)*p i+u.shift-((v.rot:ℂ)*p i+v.shift)=u.shift-v.shift
    rw [equal]
    ring

end
end Erdos132
end

section
-- Erdos132.AnchorLists
namespace Erdos132
open Finset
noncomputable section
open Classical

structure OrderedSamples (V : ℕ → Finset ℂ) (b s : ℕ) where
  point : ℕ → Fin s → ℂ
  card : ∀ i < b, (V i).card = s
  values : ∀ i < b, univ.image (point i) = V i
  orientation : ∀ i < b, ∀ a b' c d e f : Fin s, a < b' → b' < c → d < e → e < f →
    0 < area (point i a) (point i b') (point i c) * area (point i d) (point i e) (point i f)
  order : ∀ i < b, ∀ j < b, i ≠ j →
    (∀ p ∈ V j, StrictMono (fun l => dist p (point i l))) ∨
    (∀ p ∈ V j, StrictAnti (fun l => dist p (point i l)))

def pins (A : Finset ℂ) (p : ℂ) := image (dist p) A

theorem pin_enum {s : ℕ} {f : Fin s → ℂ} {A : Finset ℂ} (h : univ.image f = A) (p : ℂ) :
    pins A p = univ.image (fun i => dist p (f i)) := by
  subst A
  exact image_image .. 

/- Order the common measurements by their position in the first list. Both
observers see the anchor in the same direction, so the inverse matching into
the second list automatically preserves this order. -/
private theorem select_triples {s : ℕ} (x y : Fin s → ℝ)
    (aligned : (StrictMono x ∧ StrictMono y) ∨ (StrictAnti x ∧ StrictAnti y))
    (many : 3 ≤ (univ.image x ∩ univ.image y).card) :
    ∃ a b : Fin 3 → Fin s, StrictMono a ∧ StrictMono b ∧ ∀ k, x (a k) = y (b k) := by
  let L := univ.filter fun i => x i ∈ univ.image y
  have cover : univ.image x ∩ univ.image y ⊆ L.image x := by
    intro v h
    obtain ⟨i,_,eq⟩ := mem_image.mp (mem_inter.mp h).1
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,eq ▸ (mem_inter.mp h).2⟩,eq⟩
  let f := L.orderEmbOfCardLe (many.trans ((card_le_card cover).trans card_image_le))
  have matchingIndex (k : Fin 3) : ∃ i : Fin s, x (f k) = y i := by
    have source : f k ∈ L := L.orderEmbOfCardLe_mem _ k
    obtain ⟨i,_,eq⟩ := mem_image.mp (mem_filter.mp source).2
    exact ⟨i,eq.symm⟩
  choose g eq using matchingIndex
  refine ⟨f,g,f.strictMono,?_,eq⟩
  intro a b h
  rcases aligned with ⟨mx,my⟩ | ⟨mx,my⟩
  · apply my.lt_iff_lt.mp
    rw [←eq,←eq]
    exact mx (f.strictMono h)
  · apply my.lt_iff_gt.mp
    rw [←eq,←eq]
    exact mx (f.strictMono h)

theorem lists {V b s} (H : OrderedSamples V b s) (hs : 0 < s) (i : ℕ) (hi : i < b) :
    ∃ M : Finset Motion, ∃ Z : Finset Quad, M.card ≤ 2*s^6 ∧ Z.card ≤ 2*s^6 ∧
      (∀ f ∈ Z, ∃ z, f.atPoint z ≠ 0) ∧ (1:Motion) ∈ M ∧
      ∀ j < b, i ≠ j → ∀ p ∈ V j, ∀ q ∈ V j, 3 ≤ (pins (V i) p ∩ pins (V i) q).card →
      (∀ f ∈ Z, f.atPoint p ≠ 0) → ∃ g ∈ M, g.act p = q := by
  let v := H.point i
  let idx := (univ : Finset ((Fin 3 → Fin s) × (Fin 3 → Fin s))).filter
    fun t => StrictMono t.1 ∧ StrictMono t.2
  have bound : idx.card ≤ s^6 := by
    have h := card_filter_le (s:= (univ : Finset ((Fin 3 → Fin s) × (Fin 3 → Fin s))))
      (p:=fun t => StrictMono t.1 ∧ StrictMono t.2)
    calc
      _ ≤ s^3*s^3 := by simpa [idx] using h
      _ = s^6 := by ring
  have cert (t : ↥idx) := by
    have ord := (mem_filter.mp t.property).2
    have ab : (0 : Fin 3) < 1 := by decide
    have bc : (1 : Fin 3) < 2 := by decide
    exact three_matches (v (t.val.1 0)) (v (t.val.1 1)) (v (t.val.1 2))
      (v (t.val.2 0)) (v (t.val.2 1)) (v (t.val.2 2))
      (H.orientation i hi _ _ _ _ _ _ (ord.1 ab) (ord.1 bc) (ord.2 ab) (ord.2 bc))
  choose locus nz motion certifies using cert
  let polynomials := univ.image locus
  let library := univ.image motion
  have nZ : polynomials.card ≤ idx.card := by simpa [polynomials] using
    (card_image_le (f:=locus) (s:=univ))
  have nM : library.card ≤ idx.card := by simpa [library] using
    (card_image_le (f:=motion) (s:=univ))
  have pos : 0 < s^6 := Nat.pow_pos hs
  have inc := card_insert_le (1:Motion) library
  refine ⟨insert 1 library,polynomials,by omega,by omega,?_,mem_insert_self ..,?_⟩
  · intro f h
    obtain ⟨t,_,rfl⟩ := mem_image.mp h
    exact nz t
  · intro j hj diff p hp q hq many clear
    rw [pin_enum (H.values i hi),pin_enum (H.values i hi)] at many
    obtain ⟨a,b',oa,ob,match_at⟩ := select_triples _ _
      ((H.order i hi j hj diff).imp (fun h => ⟨h p hp,h q hq⟩) (fun h => ⟨h p hp,h q hq⟩)) many
    let t : ↥idx := ⟨(a,b'),mem_filter.mpr ⟨mem_univ _,oa,ob⟩⟩
    exact ⟨motion t,mem_insert_of_mem (mem_image_of_mem _ (mem_univ t)),
      (certifies t p q (match_at 0) (match_at 1) (match_at 2)).resolve_left
        (clear _ (mem_image_of_mem _ (mem_univ t)))⟩

end
end Erdos132
end

section
-- Erdos132.ChainGeometry
namespace Erdos132
open Finset
noncomputable section
open Classical

def AcuteChain.subseq {X} (H : AcuteChain X) {L : ℕ} (f : ℕ → ℕ)
    (mono : StrictMonoOn f (range L : Finset ℕ)) (bound : ∀ i < L, f i < H.ell) :
    AcuteChain X := by
  have maps : Set.MapsTo f (range L : Finset ℕ) (range H.ell : Finset ℕ) :=
    fun _ hi => mem_range.mpr (bound _ (mem_range.mp hi))
  refine ⟨L,H.P ∘ f,fun i hi => H.mem _ (bound i hi),
    H.reMono.comp mono maps,H.imMono.comp mono maps,?_⟩
  intro i j k hij hjk hk
  have hj := mem_range.mpr (hjk.trans hk)
  exact H.turn _ _ _ (mono (mem_range.mpr (hij.trans (hjk.trans hk))) hj hij)
    (mono hj (mem_range.mpr hk) hjk) (bound k hk)

/- In a coordinatewise increasing triangle, the squared long side is the sum
of the squared shorter sides plus a nonnegative scalar product term. -/
private theorem two_sides (p q r : ℂ) (a : p.re ≤ q.re) (b : q.re ≤ r.re)
    (c : p.im ≤ q.im) (d : q.im ≤ r.im) :
    dist p q ^ 2 + dist q r ^ 2 ≤ dist p r ^ 2 := by
  simp only [←euclidSq_eq, euclidSq]
  nlinarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b),
    mul_nonneg (sub_nonneg.mpr c) (sub_nonneg.mpr d)]

private theorem AcuteChain.triangle_budget {X} (H : AcuteChain X) {i j k : ℕ}
    (h : i ≤ j) (t : j ≤ k) (endpt : k < H.ell) :
    dist (H.P i) (H.P j)^2 + dist (H.P j) (H.P k)^2 ≤ dist (H.P i) (H.P k)^2 := by
  have m := fun n (hn : n ≤ k) => mem_range.mpr (hn.trans_lt endpt)
  exact two_sides _ _ _ (H.reMono.monotoneOn (m i (h.trans t)) (m j t) h)
    (H.reMono.monotoneOn (m j t) (m k le_rfl) t)
    (H.imMono.monotoneOn (m i (h.trans t)) (m j t) h)
    (H.imMono.monotoneOn (m j t) (m k le_rfl) t)

private theorem AcuteChain.separation {X} (H : AcuteChain X) {i j : ℕ}
    (h : i < j) (endpt : j < H.ell) : 0 < dist (H.P i) (H.P j)^2 := by
  apply sq_pos_of_pos
  apply dist_pos.mpr
  exact fun eq => h.ne (H.injective (mem_range.mpr (h.trans endpt)) (mem_range.mpr endpt) eq)

theorem AcuteChain.far_right {X} (H : AcuteChain X) {i j k : ℕ} (h : i ≤ j)
    (t : j < k) (endpt : k < H.ell) : dist (H.P i) (H.P j) < dist (H.P i) (H.P k) := by
  apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
  linarith only [H.triangle_budget h t.le endpt,H.separation t endpt]

theorem AcuteChain.far_left {X} (H : AcuteChain X) {i j k : ℕ} (h : i < j)
    (t : j ≤ k) (endpt : k < H.ell) : dist (H.P k) (H.P j) < dist (H.P k) (H.P i) := by
  rw [dist_comm (H.P k) (H.P j),dist_comm (H.P k) (H.P i)]
  apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
  linarith only [H.triangle_budget h.le t endpt,H.separation h (t.trans_lt endpt)]

private theorem normal_vanishes (p q r : ℂ) {u v : ℝ} (indep : 0 < area p q r)
    (ab : u*(q.re-p.re) + v*(q.im-p.im) = 0)
    (ac : u*(r.re-p.re) + v*(r.im-p.im) = 0) : u = 0 ∧ v = 0 := by
  constructor
  · apply (mul_eq_zero.mp (_ : u * area p q r = 0)).resolve_right indep.ne'
    unfold area
    linear_combination (r.im-p.im)*ab - (q.im-p.im)*ac
  · apply (mul_eq_zero.mp (_ : v * area p q r = 0)).resolve_right indep.ne'
    unfold area
    linear_combination (q.re-p.re)*ac - (r.re-p.re)*ab

theorem AcuteChain.line_count {X} (H : AcuteChain X) (u v w : ℝ)
    (proper : u ≠ 0 ∨ v ≠ 0) :
    ((range H.ell).filter fun i => u*(H.P i).re+v*(H.P i).im+w=0).card ≤ 2 := by
  let T := (range H.ell).filter fun i => u*(H.P i).re+v*(H.P i).im+w=0
  by_contra! excess
  let F := T.orderEmbOfCardLe (show 3 ≤ T.card from excess)
  have valid (j : Fin 3) := mem_filter.mp (show F j ∈ T from T.orderEmbOfCardLe_mem _ j)
  have turn := H.turn _ _ _ (F.strictMono (show (0 : Fin 3) < 1 by decide))
    (F.strictMono (show (1 : Fin 3) < 2 by decide)) (mem_range.mp (valid 2).1)
  obtain ⟨hu,hv⟩ := normal_vanishes (u:=u) (v:=v) _ _ _ turn
    (by linear_combination (valid 1).2 - (valid 0).2)
    (by linear_combination (valid 2).2 - (valid 0).2)
  exact proper.elim (fun h => h hu) (fun h => h hv)

def central (P : ℕ → ℂ) (s i : ℕ) : Finset ℂ := image P (block s (2*i))

theorem central_inside {s i b ell : ℕ} (hi : i < b) (fits : b*(2*s) ≤ ell) :
    block s (2*i) ⊆ range ell := by
  apply block_in
  calc
    (2*i+1)*s ≤ (2*b)*s := Nat.mul_le_mul_right _ (by omega)
    _ ≤ ell := by simpa [Nat.mul_left_comm,Nat.mul_assoc] using fits

theorem central_before {s i j x y : ℕ} (lt : i < j) (hx : x ∈ block s (2*i))
    (hy : y ∈ block s (2*j)) : x < y :=
  (mem_Ico.mp hx).2.trans_le ((Nat.mul_le_mul_right s (show 2*i+1 ≤ 2*j by omega)).trans
    (mem_Ico.mp hy).1)

theorem central_disjoint {X} (H : AcuteChain X) {s b i j} (hi : i < b) (hj : j < b)
    (fits : b*(2*s) ≤ H.ell) (ne : i ≠ j) : Disjoint (central H.P s i) (central H.P s j) := by
  apply disjoint_left.mpr
  rintro x hx hy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨d,hd,eq⟩ := mem_image.mp hy
  obtain rfl := H.injective (central_inside hj fits hd) (central_inside hi fits ha) eq
  have pos : 0 < s := by
    by_contra! z
    have hs : s = 0 := by omega
    simpa [hs,block] using ha
  have e := ((member_block pos).mp ha).symm.trans ((member_block pos).mp hd)
  omega

theorem sample_order {X} (H : AcuteChain X) (s b : ℕ) (fits : b*(2*s) ≤ H.ell) :
    Nonempty (OrderedSamples (central H.P s) b s) := by
  let B i := block s (2*i)
  let idx (i : ℕ) : Fin s ↪o ℕ := (B i).orderEmbOfFin (card_block _ _)
  have inside (i : ℕ) (v : Fin s) : idx i v ∈ B i := (B i).orderEmbOfFin_mem _ _
  have last (i : ℕ) (hi : i < b) (v : Fin s) := mem_range.mp (central_inside hi fits (inside i v))
  refine ⟨{point := fun i => H.P ∘ idx i, card := ?_, values := ?_, orientation := ?_, order := ?_}⟩
  · intro i hi
    exact (card_image_of_injOn (H.injective.mono (by exact_mod_cast central_inside hi fits))).trans
      (card_block _ _)
  · intro i _
    change univ.image (H.P ∘ idx i) = (B i).image H.P
    rw [←image_image,(B i).image_orderEmbOfFin_univ (card_block _ _)]
  · intro i hi a c d e f g ac cd ef fg
    have turn {l m n : Fin s} (lm : l < m) (mn : m < n) :=
      H.turn _ _ _ ((idx i).strictMono lm) ((idx i).strictMono mn) (last i hi n)
    exact mul_pos (turn ac cd) (turn ef fg)
  · intro i hi j hj ne
    rcases lt_or_gt_of_ne ne with before | after
    · right
      rintro p hp a d ad
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      exact H.far_left ((idx i).strictMono ad) (central_before before (inside i d) hq).le
        (mem_range.mp (central_inside hj fits hq))
    · left
      rintro p hp a d ad
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      exact H.far_right (central_before after hq (inside i a)).le ((idx i).strictMono ad) (last i hi d)

end
end Erdos132
end

section
-- Erdos132.ConicMatches
namespace Erdos132
open Finset
noncomputable section
open Classical

theorem AcuteChain.area_ne {X} (H : AcuteChain X) {i j k : ℕ} (hi : i < H.ell) (hj : j < H.ell)
    (hk : k < H.ell) (ij : i≠j) (ik : i≠k) (jk : j≠k) : area (H.P i) (H.P j) (H.P k)≠0 := by
  intro zero
  have absurd {a b c} (ab : a < b) (bc : b < c) (lim : c < H.ell) (z : area (H.P a) (H.P b) (H.P c)=0) :=
    (H.turn a b c ab bc lim).ne' z
  have order : (i < j ∧ j < k) ∨ (i < k ∧ k < j) ∨ (j < i ∧ i < k) ∨
      (j < k ∧ k < i) ∨ (k < i ∧ i < j) ∨ (k < j ∧ j < i) := by omega
  rcases order with h|h|h|h|h|h
  · exact absurd h.1 h.2 hk zero
  · apply absurd h.1 h.2 hj; dsimp [area] at zero ⊢; linear_combination -zero
  · apply absurd h.1 h.2 hk; dsimp [area] at zero ⊢; linear_combination -zero
  · apply absurd h.1 h.2 hi; dsimp [area] at zero ⊢; linear_combination zero
  · apply absurd h.1 h.2 hj; dsimp [area] at zero ⊢; linear_combination zero
  · apply absurd h.1 h.2 hi; dsimp [area] at zero ⊢; linear_combination -zero

private theorem pins_unique (p : Fin 5 → ℂ) (noncol : area (p 0) (p 1) (p 2)≠0)
    (a b : ℂ) (eq : ∀ i, dist (p i) a=dist (p i) b) : a=b := by
  have row i : euclidSq (p i) a=euclidSq (p i) b := by rw [euclidSq_eq,euclidSq_eq,eq i]
  have h₀ := row 0; have h₁ := row 1; have h₂ := row 2
  dsimp only [euclidSq] at h₀ h₁ h₂
  have rx : area (p 0) (p 1) (p 2)*(a.re-b.re)=0 := by
    dsimp [area]
    linear_combination ((p 2).im-(p 0).im)*(h₀-h₁)/2-((p 1).im-(p 0).im)*(h₀-h₂)/2
  have ry : area (p 0) (p 1) (p 2)*(a.im-b.im)=0 := by
    dsimp [area]
    linear_combination ((p 1).re-(p 0).re)*(h₀-h₂)/2-((p 2).re-(p 0).re)*(h₀-h₁)/2
  exact Complex.ext (sub_eq_zero.mp ((mul_eq_zero.mp rx).resolve_left noncol))
    (sub_eq_zero.mp ((mul_eq_zero.mp ry).resolve_left noncol))

/- Three equally ordered, off-diagonal target pairs can be matched by at
most four pairs of observers on a noncircular conic of an acute chain. -/
theorem ordered_conic_codegree {X} (H : AcuteChain X) (f : Quad) (noLine : ¬f.hasLine)
    (noCircle : ¬f.hasCircle) (C : Finset (ℕ×ℕ)) (u v : Fin 3 → ℕ)
    (cu : StrictMono u) (cv : StrictMono v) (lu : u 2 < H.ell) (lv : v 2 < H.ell)
    (off : u 0≠v 0)
    (valid : ∀ c ∈ C, c.1 < H.ell ∧ c.2 < H.ell ∧ f.atPoint (H.P c.1)=0 ∧ f.atPoint (H.P c.2)=0)
    (hit : ∀ c ∈ C, ∀ i, dist (H.P c.1) (H.P (u i))=dist (H.P c.2) (H.P (v i))) : C.card ≤ 4 := by
  by_contra! big
  let A := fun i => H.P (u i)
  let D := fun i => H.P (v i)
  have au : 0 < area (A 0) (A 1) (A 2) := H.turn _ _ _ (cu (by decide)) (cu (by decide)) lu
  have av : 0 < area (D 0) (D 1) (D 2) := H.turn _ _ _ (cv (by decide)) (cv (by decide)) lv
  obtain ⟨l,r,orient,solve⟩ := triangle_correspondence _ _ _ _ _ _ (mul_pos au av)
  have corr (c) (hc : c∈C) : affinePoint l r (H.P c.1)=H.P c.2 :=
    solve _ _ (hit c hc 0) (hit c hc 1) (hit c hc 2)
  have inj : Set.InjOn Prod.fst (C : Set (ℕ×ℕ)) := by
    intro x hx y hy eq
    apply Prod.ext eq
    apply H.injective (mem_range.mpr (valid _ hx).2.1) (mem_range.mpr (valid _ hy).2.1)
    rw [←corr x hx,←corr y hy,eq]
  let I := C.image Prod.fst
  have ci : I.card=C.card := card_image_of_injOn inj
  let e := I.orderEmbOfCardLe (show 5 ≤ I.card by omega)
  choose! c hc fst using fun i : Fin 5 => mem_image.mp (show e i∈I from I.orderEmbOfCardLe_mem ..)
  let p := fun i : Fin 5 => H.P (e i)
  have lim i : e i < H.ell := fst i ▸ (valid _ (hc i)).1
  have pval i : p i=H.P (c i).1 := congrArg H.P (fst i).symm
  have fit i : affinePoint l r (p i)=H.P (c i).2 := by rw [pval]; exact corr _ (hc i)
  have general i j k (ij : i≠j) (jk : j≠k) (ik : i≠k) : area (p i) (p j) (p k)≠0 :=
    H.area_ne (lim i) (lim j) (lim k) (e.injective.ne ij) (e.injective.ne ik) (e.injective.ne jk)
  have nz : ∃ z, f.atPoint z≠0 := by
    by_contra! zero
    exact noLine ⟨0,1,one_ne_zero,fun t => zero _⟩
  have rows (i : Fin 5) (j : Fin 3) : dist (p i) (A j)=dist (affinePoint l r (p i)) (D j) := by
    rw [fit,pval]; exact hit _ (hc i) j
  have result := conic_affine_rigidity f p l r (A 0) (D 0) general nz noLine noCircle
    (fun i => by rw [pval]; exact (valid _ (hc i)).2.2.1)
    (fun i => by rw [fit]; exact (valid _ (hc i)).2.2.2)
    orient (fun i => rows i 0)
  have first := general 0 1 2 (by decide) (by decide) (by decide)
  have u₀ : u 0 < u 1 := cu (by decide); have v₀ : v 0 < v 1 := cv (by decide)
  have u₁ : u 1 < u 2 := cu (by decide); have v₁ : v 1 < v 2 := cv (by decide)
  rcases result with id|⟨t,half⟩
  · have eq := pins_unique p first (A 0) (D 0) (fun i => by simpa only [id] using rows i 0)
    exact off (H.injective (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) eq)
  · have targets (j : Fin 3) : A j=t-D j := by
      apply pins_unique p first
      intro i
      rw [rows i j,half,dist_eq_norm,dist_eq_norm,←norm_neg (p i-(t-D j))]
      congr 1; ring
    have ar := H.reMono (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) u₀
    have dr := H.reMono (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) v₀
    change (A 0).re < (A 1).re at ar
    change (D 0).re < (D 1).re at dr
    rw [targets 0,targets 1,Complex.sub_re,Complex.sub_re] at ar
    linarith

end
end Erdos132
end

section
-- Erdos132.CellIncidences
namespace Erdos132
open Finset
noncomputable section
open Classical

/- Count incidences in a partition. Each curve contributes one free point in
each cell it visits. A second point in the same cell forms a distinct pair
with the first, and a fixed pair occurs on at most B curves. -/
theorem incidence_bound_from_cells {α β ι : Type*} [DecidableEq α] [DecidableEq ι]
    (P : Finset α) (C : Finset β) (R : α → β → Prop) (cell : α → ι) (L K B : ℕ)
    (visits : ∀ c ∈ C, ((P.filter (R · c)).image cell).card ≤ L)
    (cellSize : ∀ p ∈ P, (P.filter (fun q => cell q = cell p)).card ≤ K)
    (overlap : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → cell q = cell p →
      (C.filter (fun c => R p c ∧ R q c)).card ≤ B) :
    ∑ c ∈ C, (P.filter (R · c)).card ≤ C.card*L + P.card*K*B := by
  classical
  let near (p : α) := P.filter (fun q => p ≠ q ∧ cell q = cell p)
  let hit (p q : α) (c : β) : ℕ := if R p c ∧ R q c then 1 else 0
  have count (c : β) (hc : c ∈ C) :
      (P.filter (R · c)).card ≤ L + ∑ p ∈ P, ∑ q ∈ near p, hit p q c := by
    let V := P.filter (R · c)
    let I := V.image cell
    by_cases nonempty : Nonempty α
    · letI := Classical.inhabited_of_nonempty nonempty
      choose! first belongs label using fun i (hi : i ∈ I) => mem_image.mp hi
      let keep := V.filter (fun p => first (cell p)=p)
      have free : keep.card ≤ L := by
        apply le_trans _ (visits c hc)
        apply card_le_card_of_injOn cell
        · exact fun p hp => mem_image_of_mem cell (mem_filter.mp hp).1
        · intro p hp q hq same
          exact (mem_filter.mp hp).2.symm.trans ((congrArg first same).trans (mem_filter.mp hq).2)
      have paid (p : α) (hp : p ∈ V \ keep) : 1 ≤ ∑ q ∈ near p, hit p q c := by
        obtain ⟨hv,hk⟩ := mem_sdiff.mp hp
        have idx := mem_image_of_mem cell hv
        have hfirst := belongs (cell p) idx
        have ne : p ≠ first (cell p) := fun eq => hk (mem_filter.mpr ⟨hv,eq.symm⟩)
        have hq : first (cell p) ∈ near p :=
          mem_filter.mpr ⟨(mem_filter.mp hfirst).1,ne,label _ idx⟩
        have one : hit p (first (cell p)) c=1 := if_pos ⟨(mem_filter.mp hv).2,(mem_filter.mp hfirst).2⟩
        exact one ▸ single_le_sum (f:=fun q => hit p q c) (fun _ _ => Nat.zero_le _) hq
      have rest : (V \ keep).card ≤ ∑ p ∈ P, ∑ q ∈ near p, hit p q c := by
        calc
          _ = ∑ _p ∈ V \ keep, 1 := by simp
          _ ≤ ∑ p ∈ V \ keep, ∑ q ∈ near p, hit p q c := sum_le_sum paid
          _ ≤ _ := sum_le_sum_of_subset (sdiff_subset.trans (filter_subset ..))
      have partition := card_sdiff_add_card_eq_card (show keep ⊆ V from filter_subset ..)
      change V.card ≤ _
      omega
    · have emp : P = ∅ := eq_empty_iff_forall_notMem.mpr (fun p _ => nonempty ⟨p⟩)
      simp [emp]
  have pairs (p : α) (hp : p ∈ P) : ∑ q ∈ near p, ∑ c ∈ C, hit p q c ≤ K*B := by
    have bounds (q : α) (hq : q ∈ near p) : ∑ c ∈ C, hit p q c ≤ B := by
      obtain ⟨hq,nq,same⟩ := mem_filter.mp hq
      simpa only [hit,card_eq_sum_ones,sum_filter] using overlap p hp q hq nq same
    have sz : (near p).card ≤ K := (card_le_card (show near p ⊆ P.filter (fun q => cell q = cell p)
      from fun q h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.2⟩)).trans (cellSize p hp)
    exact (sum_le_sum bounds).trans (by simpa using Nat.mul_le_mul_right B sz)
  have rearrange : (∑ c ∈ C, ∑ p ∈ P, ∑ q ∈ near p, hit p q c) =
      ∑ p ∈ P, ∑ q ∈ near p, ∑ c ∈ C, hit p q c := by
    rw [sum_comm]; exact sum_congr rfl (fun p _ => sum_comm)
  have total := sum_le_sum count
  rw [sum_add_distrib,rearrange,sum_const,nsmul_eq_mul] at total
  have bound := sum_le_sum pairs
  rw [sum_const,nsmul_eq_mul] at bound
  exact total.trans (Nat.add_le_add_left (by simpa [Nat.mul_assoc] using bound) _)

/- If the value ranges of two blocks intersect, the larger of their two
left endpoints belongs to both ranges. A bound on the depth of either
family therefore bounds the number of intersecting block pairs. -/
theorem intersecting_value_ranges {α β γ : Type*} [LinearOrder γ]
    (I : Finset α) (J : Finset β) (lo hi : α → γ) (left right : β → γ)
    (M N : ℕ)
    (depthI : ∀ v, (I.filter (fun i => lo i ≤ v ∧ v ≤ hi i)).card ≤ M)
    (depthJ : ∀ v, (J.filter (fun j => left j ≤ v ∧ v ≤ right j)).card ≤ N) :
    ((I ×ˢ J).filter (fun p => ∃ v, (lo p.1 ≤ v ∧ v ≤ hi p.1) ∧
      (left p.2 ≤ v ∧ v ≤ right p.2))).card ≤ I.card*N+J.card*M := by
  classical
  let A := (I ×ˢ J).filter (fun p => left p.2 ≤ lo p.1 ∧ lo p.1 ≤ right p.2)
  let B := (I ×ˢ J).filter (fun p => lo p.1 ≤ left p.2 ∧ left p.2 ≤ hi p.1)
  have sub : (I ×ˢ J).filter (fun p => ∃ v, (lo p.1 ≤ v ∧ v ≤ hi p.1) ∧
      (left p.2 ≤ v ∧ v ≤ right p.2)) ⊆ A ∪ B := by
    intro p hp
    obtain ⟨hm,v,⟨a,b⟩,c,d⟩ := mem_filter.mp hp
    rcases le_total (lo p.1) (left p.2) with h|h
    · exact mem_union_right _ (mem_filter.mpr ⟨hm,h,c.trans b⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hm,h,a.trans d⟩)
  have first : A.card ≤ I.card*N := by
    have eq : A.card = ∑ i ∈ I, (J.filter (fun j => left j ≤ lo i ∧ lo i ≤ right j)).card := by
      simp only [A,card_eq_sum_ones,sum_filter,sum_product]
    rw [eq]; simpa using sum_le_sum (fun i (_ : i ∈ I) => depthJ (lo i))
  have second : B.card ≤ J.card*M := by
    have eq : B.card = ∑ j ∈ J, (I.filter (fun i => lo i ≤ left j ∧ left j ≤ hi i)).card := by
      simp only [B,card_eq_sum_ones,sum_filter,sum_product]
      rw [sum_comm]
    rw [eq]; simpa using sum_le_sum (fun j (_ : j ∈ J) => depthI (left j))
  exact (card_le_card sub).trans ((card_union_le A B).trans (Nat.add_le_add first second))

/- Disjoint pieces of a real parametrization can cover a common value only
as many times as the parametrization takes that value. The sets of parameters
may be infinite, so only a finite-subset bound is required on each fibre. -/
theorem depth_of_disjoint_parameter_sets {α β ι : Type*} [LinearOrder β]
    (I : Finset ι) (domain : ι → Set α) (f : α → β) (lo hi : ι → β)
    (disjoint : (I : Set ι).PairwiseDisjoint domain)
    (cover : ∀ i ∈ I, Set.Icc (lo i) (hi i) ⊆ f '' domain i)
    (K : ℕ) (fibres : ∀ (v : β) (S : Finset α),
      (∀ x ∈ S, (∃ i ∈ I, x ∈ domain i) ∧ f x=v) → S.card ≤ K)
    (v : β) : (I.filter (fun i => lo i ≤ v ∧ v ≤ hi i)).card ≤ K := by
  classical
  let T := I.filter (fun i => lo i ≤ v ∧ v ≤ hi i)
  by_cases h : T.Nonempty
  · obtain ⟨i,hm⟩ := h
    have pre (j : ι) (hj : j ∈ T) : ∃ x ∈ domain j, f x=v :=
      cover j (mem_filter.mp hj).1 (mem_filter.mp hj).2
    letI : Nonempty α := ⟨(pre i hm).choose⟩
    choose! g hg eq using fun j hj => pre j hj
    have inj : Set.InjOn g (T : Set ι) := by
      intro j hj k hk same
      by_contra diff
      have d := disjoint (mem_filter.mp hj).1 (mem_filter.mp hk).1 diff
      exact Set.disjoint_left.mp d (hg j hj) (same ▸ hg k hk)
    rw [show (I.filter (fun i => lo i ≤ v ∧ v ≤ hi i)).card = (T.image g).card from
      (card_image_of_injOn inj).symm]
    apply fibres v
    rintro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact ⟨⟨j,(mem_filter.mp hj).1,hg j hj⟩,eq j hj⟩
  · change T.card ≤ K
    rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    exact Nat.zero_le K

end
end Erdos132
end

section
-- Erdos132.TripleIncidences
namespace Erdos132
open Finset
noncomputable section
open Classical

/- Cells containing at most two points on a curve contribute at most two
incidences. In every other cell, each hit can be charged to a triple of
distinct hits, with the first point distinguished. -/
theorem triple_incidence_bound {α β ι : Type*} [DecidableEq α] [DecidableEq ι]
    (P : Finset α) (C : Finset β) (R : α → β → Prop) (cell : α → ι) (L K B : ℕ)
    (visits : ∀ c ∈ C, ((P.filter (R · c)).image cell).card ≤ L)
    (cellSize : ∀ p ∈ P, (P.filter (fun q => cell q=cell p)).card ≤ K)
    (codegree : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p≠q → p≠r → q≠r →
      (C.filter (fun c => R p c ∧ R q c ∧ R r c)).card ≤ B) :
    ∑ c ∈ C, (P.filter (R · c)).card ≤ C.card*(L*2)+P.card*(K^2*B) := by
  classical
  let near (p : α) := P.filter (fun q => cell q=cell p)
  let Q (p : α) := (near p ×ˢ near p).filter (fun x => p≠x.1 ∧ p≠x.2 ∧ x.1≠x.2)
  let hit (p : α) (x : α×α) (c : β) : ℕ := if R p c ∧ R x.1 c ∧ R x.2 c then 1 else 0
  have count (c : β) (hc : c∈C) :
      (P.filter (R · c)).card ≤ L*2+∑ p ∈ P, ∑ x ∈ Q p, hit p x c := by
    let V := P.filter (R · c)
    let group (i : ι) := V.filter (fun x => cell x=i)
    let light := V.filter (fun p => (group (cell p)).card ≤ 2)
    have free : light.card ≤ L*2 := by
      have small : light.card ≤ (light.image cell).card*2 := by
        apply fiber_bound
        intro i hi
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
        exact (card_le_card (filter_subset_filter _ (filter_subset ..))).trans (mem_filter.mp hp).2
      exact small.trans (Nat.mul_le_mul_right _ ((card_le_card (image_subset_image (filter_subset ..))).trans (visits c hc)))
    have paid (p : α) (hp : p ∈ V \ light) : 1≤∑ x ∈ Q p, hit p x c := by
      obtain ⟨pv,pl⟩ := mem_sdiff.mp hp
      have big : 2 < (group (cell p)).card := lt_of_not_ge (fun h => pl (mem_filter.mpr ⟨pv,h⟩))
      let S := group (cell p)
      have ps : p ∈ S := mem_filter.mpr ⟨pv,rfl⟩
      have size := card_erase_of_mem ps
      obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (S.erase p).card by change 2 < S.card at big; omega)
      have size' := card_erase_of_mem hq
      obtain ⟨r,hr⟩ := card_pos.mp (show 0 < ((S.erase p).erase q).card by change 2 < S.card at big; omega)
      obtain ⟨qp,qs⟩ := mem_erase.mp hq
      obtain ⟨rq,hr⟩ := mem_erase.mp hr
      obtain ⟨rp,rs⟩ := mem_erase.mp hr
      have belongs {y} (hy : y∈S) : y∈near p ∧ R y c := by
        obtain ⟨vy,same⟩ := mem_filter.mp hy
        obtain ⟨py,ry⟩ := mem_filter.mp vy
        exact ⟨mem_filter.mpr ⟨py,same⟩,ry⟩
      have inQ : (q,r)∈Q p := mem_filter.mpr ⟨mem_product.mpr ⟨(belongs qs).1,(belongs rs).1⟩,
        qp.symm,rp.symm,rq.symm⟩
      have one : hit p (q,r) c=1 := if_pos ⟨(mem_filter.mp pv).2,(belongs qs).2,(belongs rs).2⟩
      exact one ▸ single_le_sum (f:=fun x => hit p x c) (fun _ _ => Nat.zero_le _) inQ
    have rest : (V \ light).card≤∑ p ∈ P, ∑ x ∈ Q p, hit p x c := by
      calc _ = ∑ _p ∈ V \ light, 1 := by simp
           _ ≤ ∑ p ∈ V \ light, ∑ x ∈ Q p, hit p x c := sum_le_sum paid
           _ ≤ _ := sum_le_sum_of_subset (sdiff_subset.trans (filter_subset ..))
    have part := card_sdiff_add_card_eq_card (show light⊆V from filter_subset ..)
    change V.card ≤ _
    omega
  have pay (p : α) (hp : p ∈ P) : ∑ x ∈ Q p, ∑ c ∈ C, hit p x c ≤ K^2*B := by
    have each (x) (hx : x∈Q p) : ∑ c ∈ C, hit p x c ≤ B := by
      obtain ⟨hx,n₁,n₂,n₃⟩ := mem_filter.mp hx
      obtain ⟨hq,hr⟩ := mem_product.mp hx
      simpa only [hit,card_eq_sum_ones,sum_filter] using
        codegree p hp x.1 (mem_filter.mp hq).1 x.2 (mem_filter.mp hr).1 n₁ n₂ n₃
    have sz : (Q p).card ≤ K^2 := (card_le_card (filter_subset ..)).trans
      ((card_product ..).le.trans (by simpa [pow_two] using Nat.mul_le_mul (cellSize p hp) (cellSize p hp)))
    exact (sum_cap _ _ B each).trans (Nat.mul_le_mul_right _ sz)
  have rearrange : (∑ c ∈ C, ∑ p ∈ P, ∑ x ∈ Q p, hit p x c)=∑ p ∈ P, ∑ x ∈ Q p, ∑ c ∈ C, hit p x c := by
    rw [sum_comm]; exact sum_congr rfl (fun p _ => sum_comm)
  have total := sum_le_sum count
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,rearrange] at total
  exact total.trans (Nat.add_le_add_left (sum_cap _ _ _ pay) _)

end
end Erdos132
end

section
-- Erdos132.GridDistances
namespace Erdos132
open Finset
noncomputable section
open Classical

/- A maximal subset with no conflicting pair covers the ambient set by
conflict neighbourhoods. The bound includes each point itself. -/
theorem select_without_conflicts {α : Type*} [DecidableEq α] (A : Finset α)
    (conflict : α → α → Prop) (sym : ∀ x y, conflict x y → conflict y x) (D : ℕ)
    (degree : ∀ x ∈ A, (A.filter (fun y => y=x ∨ conflict x y)).card ≤ D) :
    ∃ S ⊆ A, (S : Set α).Pairwise (fun x y => ¬conflict x y) ∧ A.card ≤ D*S.card := by
  let H := A.powerset.filter (fun S : Finset α => (S : Set α).Pairwise (fun x y => ¬conflict x y))
  obtain ⟨S,hS,maximal⟩ := exists_max_image H card (show H.Nonempty from ⟨∅, by simp [H]⟩)
  obtain ⟨sub,clean⟩ := mem_filter.mp hS
  have subset := mem_powerset.mp sub
  let N (x : α) := A.filter (fun y => y=x ∨ conflict x y)
  have cover : A ⊆ S.biUnion N := by
    intro x hx
    by_contra miss
    have hn (y : α) (hy : y ∈ S) : x≠y ∧ ¬conflict y x := by
      have h : ¬(x=y ∨ conflict y x) := fun h => miss (mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨hx,h⟩⟩)
      exact not_or.mp h
    have xs : x∉S := fun h => (hn _ h).1 rfl
    have hi : insert x S ∈ H := by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (insert_subset hx subset),?_⟩
      rw [coe_insert]
      letI : Std.Symm (fun x y => ¬conflict x y) := ⟨fun x y h h' => h (sym _ _ h')⟩
      apply clean.insert_of_symm
      exact fun y hy _ h => (hn y hy).2 (sym _ _ h)
    have h := maximal _ hi
    rw [card_insert_of_notMem xs] at h
    omega
  refine ⟨S,subset,clean,?_⟩
  have bound := sum_le_sum (fun x (hx : x∈S) => degree x (subset hx))
  exact (card_le_card cover).trans (card_biUnion_le.trans (by simpa [N,Nat.mul_comm] using bound))

def distanceCollisions {α β γ : Type*} (A : Finset α) (B : Finset β) (L : α → β → γ) :=
  ∑ p ∈ A ×ˢ A, ((B ×ˢ B).filter (fun q => L p.1 q.1 = L p.2 q.2)).card

/- Cauchy–Schwarz lower bound for the number of equal-distance quadruples,
valid for any labelling of a Cartesian product. -/
theorem palette_times_collisions {α β γ : Type*} [DecidableEq γ]
    (A : Finset α) (B : Finset β) (L : α → β → γ) :
    (A.card*B.card)^2 ≤ ((A ×ˢ B).image (fun p => L p.1 p.2)).card * distanceCollisions A B L := by
  let P := A ×ˢ B
  let f (p : α × β) := L p.1 p.2
  let D := P.image f
  let fibre (d : γ) := P.filter (fun p => f p=d)
  let Q := (P ×ˢ P).filter (fun q => f q.1=f q.2)
  have total : P.card = ∑ d ∈ D, (fibre d).card :=
    card_eq_sum_card_fiberwise (fun x h => mem_image_of_mem _ h)
  have energy : Q.card = ∑ d ∈ D, (fibre d).card^2 := by
    rw [card_eq_sum_card_fiberwise (s:=Q) (t:=D) (f:=fun p => f p.1) (fun p hp =>
      mem_image_of_mem _ (mem_product.mp (mem_filter.mp hp).1).1)]
    apply sum_congr rfl
    intro d _
    rw [pow_two,←card_product]
    congr 1
    ext p
    simp only [Q,fibre,mem_product,mem_filter]
    grind
  have byRows : Q.card = distanceCollisions A B L := by
    let E := ((A ×ˢ A) ×ˢ (B ×ˢ B)).filter (fun x => L x.1.1 x.2.1 = L x.1.2 x.2.2)
    have swap : Q.card=E.card := by
      apply card_equiv (Equiv.prodProdProdComm α β α β)
      intro p
      obtain ⟨⟨a,x⟩,b,y⟩ := p
      simp [Q,E,P,f,and_assoc,and_left_comm,and_comm]
    rw [swap]
    simp only [E,distanceCollisions,card_eq_sum_ones,sum_filter,sum_product]
    repeat' apply sum_congr rfl <;> intro _ _
    split <;> rename_i h <;> simp [h]
  have cs := sum_mul_sq_le_sq_mul_sq (R:=ℕ) D (fun _ => 1) (fun d => (fibre d).card)
  change (A.card*B.card)^2 ≤ D.card * distanceCollisions A B L
  rw [←byRows,energy,←card_product]
  change P.card^2 ≤ _
  rw [total]
  simpa using cs

end
end Erdos132
end

section
-- Erdos132.MonotoneGrid
namespace Erdos132
open Finset
noncomputable section
open Classical

/- On one curve, both target indices increase together. The block-pair
indices are therefore ordered coordinatewise, so their sum identifies the cell. -/
theorem monotone_grid_visits {n s : ℕ} (T : Finset (ℕ×ℕ)) (hs : 0 < s)
    (lim : ∀ p ∈ T, p.1 < n ∧ p.2 < n)
    (ord : ∀ p ∈ T, ∀ q ∈ T, p.1 ≤ q.1 → p.2 ≤ q.2) :
    (T.image (fun p => (p.1/s,p.2/s))).card ≤ 2*(n/s+1) := by
  let cells := T.image (fun p => (p.1/s,p.2/s))
  change cells.card ≤ _
  calc cells.card ≤ (range (2*(n/s+1))).card := by
         apply card_le_card_of_injOn (fun p : ℕ×ℕ => p.1+p.2)
         · intro p hp
           obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
           have a := Nat.div_le_div_right (lim v hv).1.le (c:=s)
           have b := Nat.div_le_div_right (lim v hv).2.le (c:=s)
           exact mem_range.mpr (by dsimp; omega)
         · intro p hp q hq eq
           obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
           obtain ⟨w,hw,rfl⟩ := mem_image.mp hq
           dsimp at eq ⊢
           rcases le_total v.1 w.1 with h|h
           · have a := Nat.div_le_div_right h (c:=s)
             have b := Nat.div_le_div_right (ord _ hv _ hw h) (c:=s)
             exact Prod.ext (by omega) (by omega)
           · have a := Nat.div_le_div_right h (c:=s)
             have b := Nat.div_le_div_right (ord _ hw _ hv h) (c:=s)
             exact Prod.ext (by omega) (by omega)
       _ = _ := card_range _

private theorem grid_cell_size (T : Finset (ℕ×ℕ)) (s : ℕ) (hs : 0 < s) (p : ℕ×ℕ) :
    (T.filter (fun q => (q.1/s,q.2/s)=(p.1/s,p.2/s))).card ≤ s*s := by
  let block (i : ℕ) := Ico (i*s) (i*s+s)
  have mem (a b : ℕ) (eq : a/s=b/s) : a∈block (b/s) := by
    rw [←eq]; apply mem_Ico.mpr
    exact ⟨Nat.div_mul_le_self _ _,by
      have h := (Nat.div_lt_iff_lt_mul hs).mp (Nat.lt_succ_self (a/s))
      nlinarith only [h]⟩
  have sub : T.filter (fun q => (q.1/s,q.2/s)=(p.1/s,p.2/s)) ⊆ block (p.1/s) ×ˢ block (p.2/s) := by
    intro q h
    have eq := Prod.ext_iff.mp (mem_filter.mp h).2
    exact mem_product.mpr ⟨mem _ _ eq.1,mem _ _ eq.2⟩
  simpa [block] using card_le_card sub

def gridHit (L : ℕ → ℕ → ℝ) (p c : ℕ×ℕ) := L c.1 p.1=L c.2 p.2

theorem grid_hits_order {n} {L : ℕ → ℕ → ℝ}
    (inc : ∀ i < n, StrictMonoOn (L i) (range n : Finset ℕ))
    {p q c : ℕ×ℕ} (pc : p∈range n ×ˢ range n) (qc : q∈range n ×ˢ range n)
    (hc : c∈range n ×ˢ range n) (hp : gridHit L p c) (hq : gridHit L q c) :
    (p.1 ≤ q.1 ↔ p.2 ≤ q.2) ∧ (p.1 < q.1 ↔ p.2 < q.2) := by
  obtain ⟨p₁,p₂⟩ := mem_product.mp pc
  obtain ⟨q₁,q₂⟩ := mem_product.mp qc
  obtain ⟨c₁,c₂⟩ := mem_product.mp hc
  have i := inc c.1 (mem_range.mp c₁)
  have j := inc c.2 (mem_range.mp c₂)
  change L c.1 p.1=L c.2 p.2 at hp
  change L c.1 q.1=L c.2 q.2 at hq
  constructor
  · rw [←i.le_iff_le p₁ q₁,←j.le_iff_le p₂ q₂,hp,hq]
  · rw [←i.lt_iff_lt p₁ q₁,←j.lt_iff_lt p₂ q₂,hp,hq]

/- Equal-distance energy on two ordered sets of n points. Off-diagonal target
triples with at most four common observers give a subcubic energy bound. -/
theorem ordered_grid_energy (n s : ℕ) (hs : 0 < s) (L : ℕ → ℕ → ℝ)
    (inc : ∀ i < n, StrictMonoOn (L i) (range n : Finset ℕ))
    (inj : ∀ j < n, Set.InjOn (fun i => L i j) (range n : Finset ℕ))
    (cap : ∀ (G C : Finset (ℕ×ℕ)), G⊆range n ×ˢ range n → C⊆range n ×ˢ range n →
      G.card=3 → (∀ p ∈ G, p.1≠p.2) → (∀ c ∈ C, ∀ p ∈ G, gridHit L p c) → C.card ≤ 4) :
    distanceCollisions (range n) (range n) L ≤ n^2*(4*(n/s+1)+1+4*s^4) := by
  let V := (range n) ×ˢ (range n)
  let P := V.filter (fun p => p.1≠p.2)
  let cell := fun p : ℕ×ℕ => (p.1/s,p.2/s)
  have vc : V.card=n^2 := by simp [V,pow_two]
  have pc : P.card ≤ n^2 := (card_le_card (filter_subset ..)).trans_eq vc
  have bound := triple_incidence_bound P V (gridHit L) cell (2*(n/s+1)) (s*s) 4
    (fun c hc => monotone_grid_visits _ hs (fun p hp => by
      obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1
      exact ⟨mem_range.mp a,mem_range.mp b⟩) (fun p hp q hq =>
      (grid_hits_order inc (mem_filter.mp (mem_filter.mp hp).1).1 (mem_filter.mp (mem_filter.mp hq).1).1
        hc (mem_filter.mp hp).2 (mem_filter.mp hq).2).1.mp))
    (fun p _ => grid_cell_size P s hs p) (by
      intro p hp q hq r hr pq pr qr
      let G : Finset (ℕ×ℕ) := {p,q,r}
      have sub : G ⊆ P := by simpa [G,insert_subset_iff] using And.intro hp (And.intro hq hr)
      apply cap G _ (sub.trans (filter_subset ..)) (filter_subset ..) (by simp [G,pq,pr,qr])
        (fun a ha => (mem_filter.mp (sub ha)).2)
      intro c hc a ha
      obtain ⟨_,h₁,h₂,h₃⟩ := mem_filter.mp hc
      simp only [G,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl|rfl <;> assumption)
  let D := V.filter (fun p => p.1=p.2)
  have dc : D.card ≤ n := by
    apply le_trans _ (card_range n).le
    apply card_le_card_of_injOn Prod.fst (fun p hp => (mem_product.mp (mem_filter.mp hp).1).1)
    intro p hp q hq eq
    exact Prod.ext eq ((mem_filter.mp hp).2.symm.trans (eq.trans (mem_filter.mp hq).2))
  have diag (p) (hp : p∈D) : (V.filter (gridHit L p)).card ≤ n := by
    apply (card_le_card (fun c hc => mem_filter.mpr ⟨(mem_filter.mp hc).1,?_⟩)).trans dc
    have rr := (mem_filter.mp hp).2
    have hit := (mem_filter.mp hc).2
    change L c.1 p.1=L c.2 p.2 at hit
    rw [←rr] at hit
    have j := (mem_product.mp (mem_filter.mp hp).1).1
    obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp hc).1
    exact inj _ (mem_range.mp j) a b hit
  have diagTotal : (∑ c ∈ V, (D.filter (gridHit L · c)).card) ≤ n^2 := by
    have total := sum_cap D (fun p => (V.filter (gridHit L p)).card) n diag
    rw [show n^2=n*n by ring]
    apply le_trans _ (total.trans (Nat.mul_le_mul_right n dc))
    simp only [card_eq_sum_ones,sum_filter]; rw [sum_comm]
  have split (c : ℕ×ℕ) : (V.filter (gridHit L · c)).card =
      (P.filter (gridHit L · c)).card+(D.filter (gridHit L · c)).card := by
    have h := card_filter_add_card_filter_not (s:=V.filter (gridHit L · c)) (fun p => p.1=p.2)
    simpa only [P,D,filter_filter,and_comm,add_comm] using h.symm
  change (∑ c ∈ V, (V.filter (gridHit L · c)).card) ≤ _
  rw [sum_congr rfl (fun c (_ : c∈V) => split c),sum_add_distrib]
  rw [vc] at bound
  have boost := Nat.mul_le_mul_right ((s*s)^2*4) pc
  nlinarith only [bound,diagTotal,boost]

end
end Erdos132
end

section
-- Erdos132.ConicChainEnergy
namespace Erdos132
open Finset
noncomputable section
open Classical

def chainLabel {X} (H : AcuteChain X) (n i j : ℕ) := dist (H.P i) (H.P (n+j))

/- Apply the triple-incidence estimate to the ordered first and second halves
of a chain on a nonexceptional conic. Both distance tables are strictly
monotone along the second half. -/
theorem conic_chain_energy {X} (H : AcuteChain X) (f : Quad) (noLine : ¬f.hasLine)
    (noCircle : ¬f.hasCircle) (zero : ∀ i < H.ell, f.atPoint (H.P i)=0) (n s : ℕ)
    (length : 2*n ≤ H.ell) (hs : 0 < s) :
    distanceCollisions (range n) (range n) (chainLabel H n) ≤ n^2*(4*(n/s+1)+1+4*s^4) := by
  let L := chainLabel H n
  have inc (i) (hi : i < n) : StrictMonoOn (L i) (range n : Finset ℕ) := by
    intro a ha b hb ab
    have bl := mem_range.mp hb
    exact H.far_right (by omega : i ≤ n+a) (by omega : n+a < n+b) (by omega)
  have inj (j) (hj : j < n) : Set.InjOn (fun i => L i j) (range n : Finset ℕ) := by
    apply StrictAntiOn.injOn
    intro a ha b hb ab
    have bl := mem_range.mp hb
    simpa only [L,chainLabel,dist_comm (H.P (n+j))] using
      H.far_left ab (by omega : b ≤ n+j) (by omega)
  apply ordered_grid_energy n s hs L inc inj
  intro G C subG subC size off hit
  by_cases ne : C.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨c₀,hc₀⟩ := ne
  have ord (p) (hp : p∈G) (q) (hq : q∈G) := grid_hits_order inc (subG hp) (subG hq) (subC hc₀)
    (hit _ hc₀ _ hp) (hit _ hc₀ _ hq)
  have injG : Set.InjOn Prod.fst (G : Set (ℕ×ℕ)) := by
    intro p hp q hq eq
    exact Prod.ext eq (le_antisymm ((ord p hp q hq).1.mp eq.le) ((ord q hq p hp).1.mp eq.ge))
  let U := G.image Prod.fst
  have cu : U.card=3 := (card_image_of_injOn injG).trans size
  let e := U.orderEmbOfFin cu
  choose! pair member fst using fun i : Fin 3 => mem_image.mp (show e i∈U from U.orderEmbOfFin_mem cu i)
  let u := fun i : Fin 3 => n+(pair i).1
  let v := fun i : Fin 3 => n+(pair i).2
  have first : StrictMono (fun i : Fin 3 => (pair i).1) := by
    intro i j ij
    change (pair i).1 < (pair j).1
    rw [fst i,fst j]
    exact e.strictMono ij
  have second : StrictMono (fun i : Fin 3 => (pair i).2) := fun i j ij =>
    (ord _ (member i) _ (member j)).2.mp (first ij)
  have limp (i : Fin 3) := mem_product.mp (subG (member i))
  have lu : u 2 < H.ell := by have := mem_range.mp (limp 2).1; dsimp only [u]; omega
  have lv : v 2 < H.ell := by have := mem_range.mp (limp 2).2; dsimp only [v]; omega
  apply ordered_conic_codegree H f noLine noCircle C u v
    (fun i j h => Nat.add_lt_add_left (first h) _) (fun i j h => Nat.add_lt_add_left (second h) _) lu lv
    (fun eq => off _ (member 0) (Nat.add_left_cancel eq))
  · intro c hc
    obtain ⟨a,b⟩ := mem_product.mp (subC hc)
    have ca := mem_range.mp a; have cb := mem_range.mp b
    exact ⟨by omega,by omega,zero _ (by omega),zero _ (by omega)⟩
  · exact fun c hc i => hit c hc (pair i) (member i)

theorem chain_distance_budget {X} (H : AcuteChain X) {n : ℕ} (len : 2*n ≤ H.ell)
    (rank : (distances X).card ≤ X.card) :
    (n*n)^2 ≤ X.card*distanceCollisions (range n) (range n) (chainLabel H n) := by
  let palette := (range n ×ˢ range n).image (fun p => chainLabel H n p.1 p.2)
  have sub : palette⊆distances X := by
    intro t ht
    obtain ⟨⟨i,j⟩,h,rfl⟩ := mem_image.mp ht
    obtain ⟨hi,hj⟩ := mem_product.mp h
    have a := mem_range.mp hi; have b := mem_range.mp hj
    apply mem_erase.mpr
    refine ⟨dist_ne_zero.mpr (fun eq => ?_),?_⟩
    · have same := H.injective (mem_range.mpr (by omega : i < H.ell)) (mem_range.mpr (by omega : n+j < H.ell)) eq
      omega
    · exact mem_image.mpr ⟨(H.P i,H.P (n+j)),mem_product.mpr ⟨H.mem _ (by omega),H.mem _ (by omega)⟩,rfl⟩
  have budget := palette_times_collisions (range n) (range n) (chainLabel H n)
  simp only [card_range] at budget
  exact budget.trans (Nat.mul_le_mul_right _ ((card_le_card sub).trans rank))

end
end Erdos132
end

section
-- Erdos132.SquaredCounts
namespace Erdos132
open Finset
noncomputable section
open Classical

def sqDist (p q : ℂ) := dist p q ^ 2
def pinned (S : Finset ℂ) (p : ℂ) := image (sqDist p) S
def sqLengths (S T : Finset ℂ) := image (fun (z : ℂ × ℂ) => sqDist z.1 z.2) (S ×ˢ T)
def pairSq (e : Sym2 ℂ) := pairLength e ^ 2
def sqMult (S : Finset ℂ) (u : ℝ) := (S.sym2.filter (pairSq · = u)).card
@[simp] theorem pairSq_mk (p q : ℂ) : pairSq s(p,q) = sqDist p q := rfl
theorem sq_mem {X Y : Finset ℂ} {p q : ℂ} (hp : p ∈ X) (hq : q ∈ Y) : sqDist p q ∈ sqLengths X Y := by
  unfold sqLengths
  apply Finset.mem_image.mpr
  exact ⟨(p,q),Finset.mem_product.mpr ⟨hp,hq⟩,rfl⟩

structure BoundedFailureCounts (X : Finset ℂ) (b : ℕ) : Prop where
  count : (sqLengths X X).card ≤ X.card
  popular : ∃ E : Finset ℝ, E.card ≤ b ∧
    ∀ t ∈ sqLengths X X, t ≠ 0 → t ∉ E → X.card < sqMult X t

/- A global injective similarity acts bijectively on each distance fibre.
Positivity of its scale follows by applying it to the unit segment. -/
theorem BoundedFailureCounts.similarity {X : Finset ℂ} {b : ℕ} (old : BoundedFailureCounts X b)
    (f : ℂ → ℂ) (c : ℝ) (inj : Function.Injective f)
    (scale : ∀ p q, sqDist (f p) (f q)=c*sqDist p q) : BoundedFailureCounts (X.image f) b := by
  have cpos : 0 < c := by
    have positive : 0 < sqDist (f 0) (f 1) :=
      sq_pos_of_pos (dist_pos.mpr (inj.ne (zero_ne_one : (0:ℂ) ≠ 1)))
    simpa only [scale,show sqDist 0 1=1 by norm_num [sqDist],mul_one] using positive
  have labels : sqLengths (X.image f) (X.image f) = (sqLengths X X).image (c*·) := by
    simp only [sqLengths,←prodMap_image_product,image_image]
    apply image_congr
    intro e _
    exact scale e.1 e.2
  have tally (u : ℝ) : sqMult (X.image f) (c*u)=sqMult X u := by
    have maps (e : Sym2 ℂ) : pairSq (e.map f)=c*pairSq e :=
      e.ind (fun a b => scale a b)
    simp only [sqMult,sym2_image,filter_image,maps,mul_right_inj' cpos.ne',
      card_image_of_injective _ (Sym2.map.injective inj)]
  obtain ⟨E,small,pop⟩ := old.popular
  have nx := card_image_of_injective X inj
  refine ⟨?_,E.image (c*·),card_image_le.trans small,?_⟩
  · rw [labels,nx]
    exact card_image_le.trans old.count
  · intro v hv nz out
    rw [labels] at hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    rw [tally,nx]
    exact pop u hu (fun h => nz (by rw [h,mul_zero]))
      (fun inside => out (mem_image_of_mem (c*·) inside))

end
end Erdos132
end

section
-- Section8.Angles
namespace Erdos132
open Finset
open scoped Pointwise
noncomputable section
open Classical

structure Rim (H : EarlierSections) (I : Finset ℕ) (a : ℝ) : Prop where
  nonempty : I.Nonempty
  valid : I ⊆ range H.L
  radius : ∀ i ∈ I, H.R i=a

def Ranked (H : EarlierSections) (I : Finset ℕ) : Prop :=
  (I.image H.z / I.image H.z).card ≤ (2*H.K*H.D)^2*(I.image H.z).card

theorem Rim.pos {H I a} (h : Rim H I a) : 0 < a :=
  let ⟨i,hi⟩ := h.nonempty
  (h.radius i hi) ▸ H.points.1 i (mem_range.mp (h.valid hi))

theorem Rim.phases {H I a} (h : Rim H I a) : (I.image H.z).card=I.card := by
  apply card_image_of_injOn
  intro i hi j hj eq
  apply H.points.2 (h.valid hi) (h.valid hj)
  simp only [h.radius i hi,h.radius j hj,eq]

/- Store one bit recording the side of the real axis. This makes squared
chord length an injective encoding of a phase, including at both endpoints. -/
theorem phase_card_le_twice_image (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (A : Finset Circle) :
    A.card ≤ (A.image (table a b)).card*2 := by
  let code (z : Circle) := (table a b z,decide (0 ≤ (z:ℂ).im))
  have inj : Function.Injective code := by
    intro x y eq
    obtain ⟨distance,side⟩ := Prod.mk.inj eq
    change decide (0 ≤ (x:ℂ).im) = decide (0 ≤ (y:ℂ).im) at side
    have same : (0 ≤ (x:ℂ).im) ↔ (0 ≤ (y:ℂ).im) := decide_eq_decide.mp side
    have re : (x:ℂ).re=(y:ℂ).re := by
      unfold table at distance
      have product : (2*a*b)*((x:ℂ).re-(y:ℂ).re)=0 := by linear_combination -distance
      exact sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_left (by positivity))
    apply Subtype.ext
    apply Complex.ext re
    have n1 := Circle.normSq_coe x; have n2 := Circle.normSq_coe y
    simp only [Complex.normSq_apply,re] at n1 n2
    have factors : ((x:ℂ).im-(y:ℂ).im)*((x:ℂ).im+(y:ℂ).im)=0 := by linear_combination n1 - n2
    rcases mul_eq_zero.mp factors with h|h
    · exact sub_eq_zero.mp h
    · by_cases h₀ : 0 ≤ (x:ℂ).im
      · linarith [same.mp h₀]
      · have := mt same.mpr h₀; linarith
  have bound : A.card ≤ (A.image (table a b) ×ˢ (univ : Finset Bool)).card :=
    card_le_card_of_injOn code (fun z hz => mem_product.mpr ⟨mem_image_of_mem _ hz,mem_univ _⟩) inj.injOn
  simpa using bound

theorem angle_image {H I J a b} (hi : Rim H I a) (hj : Rim H J b) :
    ((I.image H.z / J.image H.z).image (table a b))=palette H.R H.z I J := by
  ext t
  constructor
  · intro h
    obtain ⟨u,mem,rfl⟩ := mem_image.mp h
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_div.mp mem
    obtain ⟨i,ii,rfl⟩ := mem_image.mp hx
    obtain ⟨j,jj,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨(i,j),mem_product.mpr ⟨ii,jj⟩,by dsimp; rw [hi.radius i ii,hj.radius j jj]⟩
  · intro h
    obtain ⟨⟨i,j⟩,mem,rfl⟩ := mem_image.mp h
    obtain ⟨ii,jj⟩ := mem_product.mp mem
    exact mem_image.mpr ⟨_,Finset.div_mem_div (mem_image_of_mem H.z ii) (mem_image_of_mem H.z jj),
      by dsimp; rw [hi.radius i ii,hj.radius j jj]⟩

theorem quotient_bound {H I J a b} (hi : Rim H I a) (hj : Rim H J b) :
    (I.image H.z / J.image H.z).card ≤ (palette H.R H.z I J).card*2 := by
  rw [←angle_image hi hj]
  exact phase_card_le_twice_image a b hi.pos hj.pos _

theorem palette_left {H I J a b} (hi : Rim H I a) (hj : Rim H J b) :
    I.card ≤ (palette H.R H.z I J).card*2 := by
  rw [←hi.phases]
  exact (card_le_card_div_right (hj.nonempty.image _)).trans (quotient_bound hi hj)

theorem palette_right {H I J a b} (hi : Rim H I a) (hj : Rim H J b) :
    J.card ≤ (palette H.R H.z I J).card*2 := by
  rw [←hj.phases]
  exact (card_le_card_div_left (hi.nonempty.image _)).trans (quotient_bound hi hj)

theorem palette_swap {H : EarlierSections} {I J : Finset ℕ} :
    palette H.R H.z J I = palette H.R H.z I J := by
  have transpose (I J : Finset ℕ) : palette H.R H.z I J ⊆ palette H.R H.z J I := by
    rintro t h
    obtain ⟨⟨i,j⟩,pair,rfl⟩ := mem_image.mp h
    obtain ⟨a,b⟩ := mem_product.mp pair
    apply mem_image.mpr
    refine ⟨(j,i),mem_product.mpr ⟨b,a⟩,?_⟩
    dsimp only [table]
    have conj : H.z j / H.z i = (H.z i / H.z j)⁻¹ := by simp
    rw [conj,Circle.coe_inv_eq_conj,Complex.conj_re]; ring
  exact Subset.antisymm (transpose ..) (transpose ..)

theorem angularRank {H I J a b w} (hi : Rim H I a) (hj : Rim H J b)
    (di : w ≤ H.D*I.card) (dj : w ≤ H.D*J.card) (good : (palette H.R H.z I J).card ≤ H.K*w) :
    Ranked H I := by
  let A := I.image H.z
  let B := J.image H.z
  have bd : (A/B).card ≤ (2*H.K)*w :=
    (quotient_bound hi hj).trans (by nlinarith only [Nat.mul_le_mul_right 2 good])
  have estimate := (ruzsa_triangle_inequality_div_div_div A B A).trans (Nat.mul_le_mul bd bd)
  have dens : w*w ≤ (H.D*A.card)*(H.D*B.card) := by
    simpa only [A,B,hi.phases,hj.phases] using Nat.mul_le_mul di dj
  have res := Nat.mul_le_mul_left ((2*H.K)^2) dens
  apply Nat.le_of_mul_le_mul_right (c:=B.card) _ (card_pos.mpr (hj.nonempty.image H.z))
  change (A/A).card*B.card ≤ (2*H.K*H.D)^2*A.card*B.card
  nlinarith only [estimate,res]

end
end Erdos132

namespace Erdos132
theorem single_ranked (H : EarlierSections) (i : ℕ) : Ranked H {i} := by
  classical
  have k := H.positive.2.2.2.1
  have m := H.positive.2.2.2.2
  have d : 1 ≤ H.D := by have bound := H.constants.2.2.2.2.1; omega
  have enough : 1 ≤ (2*H.K*H.D)^2 := Nat.pow_pos (by positivity)
  simpa [Ranked] using enough
end Erdos132
end

section
-- Erdos132.Squared
namespace Erdos132
open Finset
open scoped ComplexConjugate
noncomputable section
open Classical

theorem sq_formula (p z : ℂ) :
    sqDist p z = ‖p‖^2+‖z‖^2-2*(conj p*z).re := by
  simp only [sqDist,dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,
    Complex.sub_im,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem circle_degree (S : Finset ℂ) (R : ℝ) (rad : ∀ x ∈ S, ‖x‖=R) (p : ℂ)
    (hp : p≠0) (t : ℝ) : (S.filter fun x => sqDist p x=t).card ≤ 2 := by
  let D := S.filter fun x => sqDist p x=t
  have spheres (x : ℂ) (h : x ∈ D) : dist x p = Real.sqrt t ∧ dist x 0 = R := by
    obtain ⟨member,hx⟩ := mem_filter.mp h
    rw [←hx,sqDist,Real.sqrt_sq dist_nonneg,dist_comm x p,dist_zero_right]
    exact ⟨rfl,rad x member⟩
  by_contra! large
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp large
  rcases EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
    Complex.finrank_real_complex hp ab (spheres _ ha).1 (spheres _ hb).1 (spheres _ hc).1
      (spheres _ ha).2 (spheres _ hb).2 (spheres _ hc).2 with u | u
  · exact ac u.symm
  · exact bc u.symm

theorem circle_pins (S : Finset ℂ) (R : ℝ) (rad : ∀ x ∈ S, ‖x‖=R) (p : ℂ) (hp : p≠0) :
    S.card ≤ (pinned S p).card*2 := by
  rw [card_eq_sum_card_image (sqDist p) S]
  exact sum_cap _ _ _ (fun t _ => circle_degree S R rad p hp t)

def phase (x : ℂ) := Circle.exp (Complex.arg x)
def unitRim (X : Finset ℂ) := X.filter (fun p => ‖p‖=1)

end
end Erdos132
end

section
-- Erdos132.AffineCircle
namespace Erdos132
open Polynomial
open scoped ComplexConjugate
noncomputable section

/- An affine real-linear map on the complex plane takes at most four unit
points to the unit circle, unless it is constant or is a complex linear or
antilinear map through the origin. -/
theorem affine_circle_five (S : Finset ℂ) (a b c : ℂ)
    (unit : ∀ z ∈ S, z ≠ 0 ∧ conj z=z⁻¹)
    (imageUnit : ∀ z ∈ S, (a*z+b*conj z+c)*conj (a*z+b*conj z+c)=1) :
    S.card ≤ 4 ∨ (a=0 ∧ b=0) ∨ (c=0 ∧ (a=0 ∨ b=0)) := by
  classical
  let u := a*conj b
  let v := a*conj c+c*conj b
  let d := a*conj a+b*conj b+c*conj c-1
  let p : Polynomial ℂ := C u*X^4 + C v*X^3 + C d*X^2 + C (conj v)*X + C (conj u)
  by_cases nz : p ≠ 0
  · left
    apply (card_le_degree_of_subset_roots (p:=p) ?_).trans
    · dsimp only [p]; compute_degree
    · intro z hz
      obtain ⟨hn,inv⟩ := unit z hz
      have eq := imageUnit z hz
      simp only [map_add,map_mul,Complex.conj_conj] at eq
      rw [inv] at eq
      apply (mem_roots nz).mpr
      change p.eval z=0
      simp only [p,eval_add,eval_mul,eval_C,eval_pow,eval_X,u,v,d,map_add,map_mul,Complex.conj_conj]
      field_simp [hn] at eq
      linear_combination eq
  · have zero := not_ne_iff.mp nz
    have hu := congrArg (fun q : Polynomial ℂ => q.coeff 4) zero
    have hv := congrArg (fun q : Polynomial ℂ => q.coeff 3) zero
    simp [p,coeff_C_mul,coeff_X_pow] at hu hv
    change a*conj b=0 at hu
    change a*conj c+c*conj b=0 at hv
    rcases mul_eq_zero.mp hu with ha|hb
    · rw [ha,zero_mul,zero_add,mul_eq_zero] at hv
      rcases hv with hc|hb
      · exact Or.inr (Or.inr ⟨hc,Or.inl ha⟩)
      · exact Or.inr (Or.inl ⟨ha,by simpa using hb⟩)
    · have hb' : b=0 := by simpa using hb
      rw [hb,mul_zero,add_zero,mul_eq_zero] at hv
      rcases hv with ha|hc
      · exact Or.inr (Or.inl ⟨ha,hb'⟩)
      · exact Or.inr (Or.inr ⟨by simpa using hc,Or.inr hb'⟩)

private theorem three_unit_zeros {S : Finset ℂ} (many : 2 < S.card)
    (unit : ∀ z ∈ S, ‖z‖=1) (u v c : ℂ)
    (roots : ∀ z ∈ S, u*z+v*conj z+c=0) : u=0 ∧ v=0 ∧ c=0 := by
  let p : Polynomial ℂ := C u*X^2+C c*X+C v
  have eq : p=0 := by
    by_contra nz
    have cap : S.card ≤ p.natDegree := card_le_degree_of_subset_roots (by
      intro z hz
      have h := roots z hz
      have hn : z≠0 := by intro he; simpa [he] using unit z hz
      rw [←Complex.inv_eq_conj (unit z hz)] at h
      field_simp [hn] at h
      apply (mem_roots nz).mpr
      change p.eval z=0
      simp only [p,eval_add,eval_mul,eval_pow,eval_C,eval_X]
      linear_combination h)
    have degree : p.natDegree ≤ 2 := by dsimp only [p]; compute_degree
    omega
  have hu := congrArg (fun q : Polynomial ℂ => q.coeff 2) eq
  have hv := congrArg (fun q : Polynomial ℂ => q.coeff 0) eq
  have hc := congrArg (fun q : Polynomial ℂ => q.coeff 1) eq
  simpa [p,coeff_C_mul,coeff_X_pow] using And.intro hu (And.intro hv hc)

/- A fixed pair of equal-distance equations cannot be satisfied on five
distinct unit phases when the second phase is determined affinely and the
first equation has unequal constant terms or amplitudes. -/
theorem affine_phase_table_bound (S : Finset ℂ) (u v δ a b c : ℂ)
    (nonzero : u≠0) (different : δ≠0 ∨ ‖u‖≠‖v‖)
    (unit : ∀ z ∈ S, ‖z‖=1) (imageUnit : ∀ z ∈ S, ‖a*z+b*conj z+c‖=1)
    (equation : ∀ z ∈ S, u*z+conj u*conj z -
      (v*(a*z+b*conj z+c)+conj v*conj (a*z+b*conj z+c))=δ) : S.card ≤ 4 := by
  by_contra! many
  have phase (z : ℂ) (hz : z ∈ S) : z≠0 ∧ conj z=z⁻¹ :=
    ⟨by intro eq; simpa [eq] using unit z hz,(Complex.inv_eq_conj (unit z hz)).symm⟩
  have sphere (z : ℂ) (hz : z ∈ S) := imageUnit z hz
  obtain small | flat | pure := affine_circle_five S a b c phase (fun z hz => by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,sphere z hz]; norm_num)
  · omega
  · obtain ⟨rfl,rfl⟩ := flat
    have h := three_unit_zeros (by omega : 2 < S.card) unit u (conj u) (-(v*c+conj v*conj c)-δ)
      (fun z hz => by have he := equation z hz; simp only [zero_mul,zero_add] at he; linear_combination he)
    exact nonzero h.1
  · obtain ⟨rfl,ha|hb⟩ := pure
    · subst a
      have h := three_unit_zeros (by omega : 2 < S.card) unit (u-conj v*conj b) (conj u-v*b) (-δ)
        (fun z hz => by
          have he := equation z hz
          simp only [zero_mul,zero_add,add_zero,map_mul,Complex.conj_conj] at he
          linear_combination he)
      obtain ⟨z,hz⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      have nb : ‖b‖=1 := by simpa [norm_mul,unit z hz] using sphere z hz
      have same := congrArg norm (sub_eq_zero.mp h.1)
      simp [norm_mul,nb] at same
      exact different.elim (fun hn => hn (neg_eq_zero.mp h.2.2)) (fun hn => hn same)
    · subst b
      have h := three_unit_zeros (by omega : 2 < S.card) unit (u-v*a) (conj u-conj v*conj a) (-δ)
        (fun z hz => by
          have he := equation z hz
          simp only [zero_mul,add_zero,map_mul] at he
          linear_combination he)
      obtain ⟨z,hz⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      have na : ‖a‖=1 := by simpa [norm_mul,unit z hz] using sphere z hz
      have same := congrArg norm (sub_eq_zero.mp h.1)
      simp [norm_mul,na] at same
      exact different.elim (fun hn => hn (neg_eq_zero.mp h.2.2)) (fun hn => hn same)

/- With independent coefficients of the second unit variable, two real
projection equations determine that variable as an affine function of the
first. A nonmatching table admits at most four pairs of phases. -/
theorem two_unit_equations (T : Finset (ℂ × ℂ)) (u v h k δ ε : ℂ)
    (nu : u≠0) (different : δ≠0 ∨ ‖u‖≠‖v‖)
    (independent : v*conj k-k*conj v≠0)
    (units : ∀ p ∈ T, ‖p.1‖=1 ∧ ‖p.2‖=1)
    (one : ∀ p ∈ T, u*p.1+conj u*conj p.1-(v*p.2+conj v*conj p.2)=δ)
    (two : ∀ p ∈ T, h*p.1+conj h*conj p.1-(k*p.2+conj k*conj p.2)=ε) :
    T.card ≤ 4 := by
  classical
  let D := v*conj k-k*conj v
  let a := (u*conj k-h*conj v)/D
  let b := (conj u*conj k-conj h*conj v)/D
  let c := (ε*conj v-δ*conj k)/D
  have solve (p : ℂ × ℂ) (hp : p ∈ T) : p.2=a*p.1+b*conj p.1+c := by
    dsimp only [a,b,c]
    field_simp [show D≠0 from independent]
    dsimp only [D]
    linear_combination -(conj k)*(one p hp)+(conj v)*(two p hp)
  have inj : Set.InjOn Prod.fst (T : Set (ℂ × ℂ)) := by
    intro p hp q hq eq
    exact Prod.ext eq (by rw [solve p hp,solve q hq,eq])
  rw [← Finset.card_image_of_injOn inj]
  apply affine_phase_table_bound _ u v δ a b c nu different
  · rintro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    exact (units p hp).1
  · rintro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    rw [← solve p hp]
    exact (units p hp).2
  · rintro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    rw [← solve p hp]
    exact one p hp


theorem nonconstant_projection (T : Finset ℂ) (u v c : ℂ) (nonzero : u≠0)
    (unit : ∀ z ∈ T, ‖z‖=1) (eq : ∀ z ∈ T, u*z+v*conj z+c=0) : T.card ≤ 2 := by
  by_contra! many
  exact nonzero (three_unit_zeros many unit u v c eq).1

/- If the second coefficient repeats, subtraction first bounds the possible
first phases. Each one then permits at most two second phases. -/
theorem two_unit_equations_same_side (T : Finset (ℂ × ℂ)) (u v h δ ε : ℂ)
    (diff : u≠h) (nv : v≠0) (units : ∀ p ∈ T, ‖p.1‖=1 ∧ ‖p.2‖=1)
    (one : ∀ p ∈ T, u*p.1+conj u*conj p.1-(v*p.2+conj v*conj p.2)=δ)
    (two : ∀ p ∈ T, h*p.1+conj h*conj p.1-(v*p.2+conj v*conj p.2)=ε) :
    T.card ≤ 4 := by
  classical
  let S := T.image Prod.fst
  have cap : S.card ≤ 2 := by
    apply nonconstant_projection S (u-h) (conj u-conj h) (ε-δ) (sub_ne_zero.mpr diff)
    · intro z hz
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
      exact (units p hp).1
    · intro z hz
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
      linear_combination one p hp-two p hp
  have each (z : ℂ) : (T.filter (fun p => p.1=z)).card ≤ 2 := by
    let V := T.filter (fun p => p.1=z)
    have inject : Set.InjOn Prod.snd (V : Set (ℂ × ℂ)) := fun p hp q hq h =>
      Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) h
    change V.card ≤ 2
    rw [← Finset.card_image_of_injOn inject]
    apply nonconstant_projection _ v (conj v) (δ-(u*z+conj u*conj z)) nv
    · intro w hw
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hw
      exact (units p (Finset.mem_filter.mp hp).1).2
    · intro w hw
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨hp,hz⟩ := Finset.mem_filter.mp hp
      have he := one p hp
      rw [hz] at he
      linear_combination -he
  have count := Finset.card_eq_sum_card_fiberwise (s:=T) (t:=S) (f:=Prod.fst)
    (fun p hp => Finset.mem_image_of_mem _ hp)
  rw [count]
  have upper := Finset.sum_le_sum (fun z (_ : z ∈ S) => each z)
  simpa using upper.trans (by simpa using Nat.mul_le_mul_right 2 cap)

end
end Erdos132
end

section
-- Erdos132.ParameterBlocks
namespace Erdos132
open Finset
noncomputable section
open Classical

structure ParameterBlocks (A : Finset ℝ) (s : ℕ) where
  ids : Finset ℕ
  label : ℝ → ℕ
  (lo hi : ℕ → ℝ)
  count : ids.card ≤ A.card/s+1
  assigned : ∀ x ∈ A, label x ∈ ids
  ends : ∀ i ∈ ids, (lo i ∈ A ∧ label (lo i)=i) ∧ (hi i ∈ A ∧ label (hi i)=i)
  inside : ∀ x ∈ A, x ∈ Set.Icc (lo (label x)) (hi (label x))
  capacity : ∀ i, (A.filter (fun x => label x=i)).card ≤ s
  disjoint : (ids : Set ℕ).PairwiseDisjoint (fun i => Set.Icc (lo i) (hi i))

/- Consecutive groups of at most s parameters lie in pairwise disjoint
closed intervals. There are at most floor(n/s)+1 groups. -/
theorem parameter_blocks (A : Finset ℝ) (s : ℕ) (hs : 0 < s) : Nonempty (ParameterBlocks A s) := by
  let rank (x : ℝ) := (A.filter (·<x)).card
  let label (x : ℝ) := rank x / s
  let I := A.image label
  let T (i : ℕ) := A.filter (fun x => label x=i)
  have full (i : ℕ) (hi : i ∈ I) : (T i).Nonempty := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  let lo (i : ℕ) := if h : (T i).Nonempty then (T i).min' h else 0
  let hi (i : ℕ) := if h : (T i).Nonempty then (T i).max' h else 0
  have ends (i : ℕ) (hm : i ∈ I) : lo i ∈ T i ∧ hi i ∈ T i := by
    simp only [lo,hi,dif_pos (full i hm)]
    exact ⟨min'_mem ..,max'_mem ..⟩
  have subRank {x y : ℝ} (xy : x ≤ y) : A.filter (·<x) ⊆ A.filter (·<y) :=
    fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.trans_le xy⟩
  have mono {x y : ℝ} (xy : x ≤ y) : rank x ≤ rank y := card_le_card (subRank xy)
  have strict {x y : ℝ} (hx : x∈A) (xy : x < y) : rank x < rank y := by
    apply card_lt_card
    apply (ssubset_iff_of_subset (subRank xy.le)).mpr
    exact ⟨x,mem_filter.mpr ⟨hx,xy⟩,fun h => lt_irrefl x (mem_filter.mp h).2⟩
  have caps (i : ℕ) : (T i).card ≤ s := by
    have incl : Set.MapsTo rank (T i) (Ico (i*s) ((i+1)*s) : Finset ℕ) := by
      intro x hx
      have hz : rank x / s=i := (mem_filter.mp hx).2
      exact mem_Ico.mpr ⟨(Nat.le_div_iff_mul_le hs).mp hz.ge,
        (Nat.div_lt_iff_lt_mul hs).mp (by omega)⟩
    have inj : Set.InjOn rank (T i : Set ℝ) := by
      intro x hx y hy eq
      rcases lt_trichotomy x y with h|h|h
      · exact ((strict (mem_filter.mp hx).1 h).ne eq).elim
      · exact h
      · exact ((strict (mem_filter.mp hy).1 h).ne eq.symm).elim
    simpa [Nat.card_Ico,Nat.add_mul] using card_le_card_of_injOn rank incl inj
  have increasing {i j : ℕ} (him : i∈I) (hjm : j∈I) (ij : i < j) : hi i < lo j := by
    by_contra! bad
    have order : label (lo j) ≤ label (hi i) := Nat.div_le_div_right (mono bad)
    rw [(mem_filter.mp (ends j hjm).1).2,(mem_filter.mp (ends i him).2).2] at order
    omega
  refine ⟨⟨I,label,lo,hi,?_,fun x hx => mem_image_of_mem _ hx,
    fun i hm => ⟨mem_filter.mp (ends i hm).1,mem_filter.mp (ends i hm).2⟩,?_,caps,?_⟩⟩
  · have sub : I ⊆ range (A.card/s+1) := by
      rintro i hm
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
      exact mem_range.mpr ((Nat.div_le_div_right (card_filter_le ..)).trans_lt (Nat.lt_succ_self _))
    simpa using card_le_card sub
  · intro x hx
    have mem : x ∈ T (label x) := mem_filter.mpr ⟨hx,rfl⟩
    simp only [lo,hi,dif_pos (show (T (label x)).Nonempty from ⟨x,mem⟩)]
    exact ⟨min'_le _ _ mem,le_max' _ _ mem⟩
  · intro i him j hjm diff
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases lt_or_gt_of_ne diff with h|h
    · exact (increasing him hjm h).not_ge (hy.1.trans hx.2)
    · exact (increasing hjm him h).not_ge (hx.1.trans hy.2)

end
end Erdos132
end

section
-- Erdos132.SeparableIncidences
namespace Erdos132
open Finset
noncomputable section
open Classical

private theorem value_ranges {A : Finset ℝ} {s : ℕ} (V : ParameterBlocks A s)
    (Ω : Set ℝ) (within : ∀ i ∈ V.ids, Set.Icc (V.lo i) (V.hi i) ⊆ Ω)
    (f : ℝ → ℝ) (cont : ContinuousOn f Ω) (D : ℕ)
    (fibres : ∀ v (T : Finset ℝ), (∀ z ∈ T, z ∈ Ω ∧ f z=v) → T.card ≤ D) :
    ∃ l h : ℕ → ℝ, (∀ x ∈ A, l (V.label x) ≤ f x ∧ f x ≤ h (V.label x)) ∧
      ∀ v, (V.ids.filter (fun i => l i ≤ v ∧ v ≤ h i)).card ≤ D := by
  let T (i : ℕ) := A.filter (fun x => V.label x=i)
  have ne (i : ℕ) (hi : i∈V.ids) : (T i).Nonempty := ⟨V.lo i,mem_filter.mpr (V.ends i hi).1⟩
  choose! a ha small using fun i hi => exists_min_image (T i) f (ne i hi)
  choose! b hb big using fun i hi => exists_max_image (T i) f (ne i hi)
  have dom {x : ℝ} {i : ℕ} (hx : x∈T i) : x∈Set.Icc (V.lo i) (V.hi i) := by
    obtain ⟨hm,lab⟩ := mem_filter.mp hx
    simpa only [lab] using V.inside x hm
  refine ⟨fun i => f (a i),fun i => f (b i),?_,?_⟩
  · intro x hx
    have indexed := V.assigned x hx
    have mem : x∈T (V.label x) := mem_filter.mpr ⟨hx,rfl⟩
    exact ⟨small _ indexed x mem,big _ indexed x mem⟩
  · intro v
    apply depth_of_disjoint_parameter_sets V.ids _ f _ _ V.disjoint _ D _ v
    · intro i hi
      exact isPreconnected_Icc.intermediate_value (dom (ha i hi)) (dom (hb i hi))
        (cont.mono (within i hi))
    · intro w S h
      apply fibres w S
      intro x hx
      obtain ⟨⟨i,hi,hd⟩,eq⟩ := h x hx
      exact ⟨within i hi hd,eq⟩

/- Incidences on a Cartesian grid for relations F(c,x)=G(c,y).
Intervals interpolate the two functions in each coordinate block. Uniform
fibre bounds control the number of cells met by any one curve. -/
theorem separable_grid_incidence {β : Type*} (A B : Finset ℝ) (P : Finset (ℝ × ℝ))
    (C : Finset β) (F G : β → ℝ → ℝ) (s d e m : ℕ) (hs : 0 < s)
    (grid : P ⊆ A ×ˢ B) (Ω Λ : Set ℝ) (oa : Set.OrdConnected Ω) (ob : Set.OrdConnected Λ)
    (inA : (A:Set ℝ) ⊆ Ω) (inB : (B:Set ℝ) ⊆ Λ)
    (fc : ∀ c ∈ C, ContinuousOn (F c) Ω) (gc : ∀ c ∈ C, ContinuousOn (G c) Λ)
    (fd : ∀ c ∈ C, ∀ v (T : Finset ℝ), (∀ z ∈ T, z ∈ Ω ∧ F c z=v) → T.card ≤ d)
    (gd : ∀ c ∈ C, ∀ v (T : Finset ℝ), (∀ z ∈ T, z ∈ Λ ∧ G c z=v) → T.card ≤ e)
    (overlap : ∀ p ∈ P, ∀ q ∈ P, p≠q →
      (C.filter (fun c => F c p.1=G c p.2 ∧ F c q.1=G c q.2)).card ≤ m) :
    ∑ c ∈ C, (P.filter (fun p => F c p.1=G c p.2)).card ≤
      C.card*((A.card/s+1)*e+(B.card/s+1)*d) + P.card*(s*s)*m := by
  classical
  obtain ⟨X⟩ := parameter_blocks A s hs
  obtain ⟨Y⟩ := parameter_blocks B s hs
  let cell (p : ℝ × ℝ) := (X.label p.1,Y.label p.2)
  apply incidence_bound_from_cells P C _ cell
  · intro c hc
    obtain ⟨l,h,inc,depth⟩ := value_ranges X Ω (fun i hi =>
      oa.out (inA (X.ends i hi).1.1) (inA (X.ends i hi).2.1)) (F c) (fc c hc) d (fd c hc)
    obtain ⟨left,right,inc',depth'⟩ := value_ranges Y Λ (fun i hi =>
      ob.out (inB (Y.ends i hi).1.1) (inB (Y.ends i hi).2.1)) (G c) (gc c hc) e (gd c hc)
    apply le_trans _ (Nat.add_le_add (Nat.mul_le_mul_right e X.count) (Nat.mul_le_mul_right d Y.count))
    apply le_trans _ (intersecting_value_ranges X.ids Y.ids l h left right d e depth depth')
    apply card_le_card
    intro k hk
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
    obtain ⟨hp,eq⟩ := mem_filter.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp (grid hp)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨X.assigned _ hx,Y.assigned _ hy⟩,
      F c p.1,inc _ hx,eq ▸ inc' _ hy⟩
  · intro p hp
    have sub : P.filter (fun q => cell q=cell p) ⊆
        A.filter (fun x => X.label x=X.label p.1) ×ˢ B.filter (fun y => Y.label y=Y.label p.2) := by
      intro q hq
      obtain ⟨hm,eq⟩ := mem_filter.mp hq
      obtain ⟨ha,hb⟩ := mem_product.mp (grid hm)
      exact mem_product.mpr ⟨mem_filter.mpr ⟨ha,congrArg Prod.fst eq⟩,
        mem_filter.mpr ⟨hb,congrArg Prod.snd eq⟩⟩
    exact (card_le_card sub).trans (by rw [card_product]; exact Nat.mul_le_mul (X.capacity _) (Y.capacity _))
  · exact fun p hp q hq diff _ => overlap p hp q hq diff


end
end Erdos132
end

section
-- Erdos132.CircleIncidences
namespace Erdos132
open Finset
open scoped ComplexConjugate
noncomputable section
open Classical

abbrev PhaseInterval : Set ℝ := Set.Ioc (-Real.pi) Real.pi

private def mulPhase (u : ℂ) (t : ℝ) : ℝ := (u*(Circle.exp t : ℂ)).re

theorem phase_projection_fibre (u : ℂ) (hu : u≠0) (a v : ℝ) (T : Finset ℝ)
    (onLevel : ∀ z ∈ T, z ∈ PhaseInterval ∧ a + mulPhase u z=v) : T.card ≤ 2 := by
  let f (z : ℝ) := (Circle.exp z : ℂ)
  have inj : Set.InjOn f (T : Set ℝ) := by
    intro x hx y hy eq
    exact Circle.exp_injOn_Ioc (by linarith : Real.pi-(-Real.pi) ≤ 2*Real.pi)
      (onLevel x hx).1 (onLevel y hy).1 (Circle.ext eq)
  rw [←card_image_of_injOn inj]
  apply nonconstant_projection _ u (conj u) ((2*(a-v):ℝ):ℂ) hu
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact Circle.norm_coe _
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have val := (onLevel x hx).2
    change a+(u*f x).re=v at val
    rw [←map_mul,Complex.add_conj]
    exact_mod_cast (by linarith : 2*(u*f x).re+2*(a-v)=0)

/- An incidence estimate for two one-dimensional projections of unit phases.
The two-point bound is the only input about how the curves are related. -/
theorem circle_grid_incidence {β : Type*} (X Y : Finset Circle) (P : Finset (Circle × Circle))
    (C : Finset β) (a b : β → ℝ) (u v : β → ℂ) (s m : ℕ) (hs : 0 < s)
    (grid : P ⊆ X ×ˢ Y) (nu : ∀ c ∈ C, u c≠0) (nv : ∀ c ∈ C, v c≠0)
    (overlap : ∀ p ∈ P, ∀ q ∈ P, p≠q →
      (C.filter (fun c => a c+(u c*(p.1:ℂ)).re=b c+(v c*(p.2:ℂ)).re ∧
        a c+(u c*(q.1:ℂ)).re=b c+(v c*(q.2:ℂ)).re)).card ≤ m) :
    ∑ c ∈ C, (P.filter (fun p => a c+(u c*(p.1:ℂ)).re=b c+(v c*(p.2:ℂ)).re)).card ≤
      C.card*((X.card/s+1)*2+(Y.card/s+1)*2) + P.card*(s*s)*m := by
  let arg (z : Circle) := (z:ℂ).arg
  let toPair (p : Circle × Circle) := (arg p.1,arg p.2)
  have inj : Function.Injective arg := Circle.leftInverse_exp_arg.injective
  have pinj : Function.Injective toPair := fun _ _ eq =>
    Prod.ext (inj (congrArg Prod.fst eq)) (inj (congrArg Prod.snd eq))
  have inside (Z : Finset Circle) : (Z.image arg : Set ℝ) ⊆ PhaseInterval := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact ⟨Complex.neg_pi_lt_arg _,Complex.arg_le_pi _⟩
  have restore (w : ℂ) (z : Circle) : mulPhase w (arg z)=(w*(z:ℂ)).re := by
    simp only [mulPhase,arg,Circle.exp_arg]
  let F (c : β) (x : ℝ) := a c+mulPhase (u c) x
  let G (c : β) (x : ℝ) := b c+mulPhase (v c) x
  have embed : P.image toPair ⊆ X.image arg ×ˢ Y.image arg := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_image_of_mem _ (mem_product.mp (grid hq)).1,
      mem_image_of_mem _ (mem_product.mp (grid hq)).2⟩
  have lifted := separable_grid_incidence (X.image arg) (Y.image arg) (P.image toPair)
    C F G s 2 2 m hs embed PhaseInterval PhaseInterval inferInstance inferInstance
    (inside _) (inside _) (fun c _ => by dsimp [F,mulPhase]; fun_prop)
    (fun c _ => by dsimp [G,mulPhase]; fun_prop)
    (fun c hc => phase_projection_fibre (u c) (nu c hc) (a c))
    (fun c hc => phase_projection_fibre (v c) (nv c hc) (b c)) (by
      intro p hp q hq diff
      obtain ⟨p₀,hp₀,rfl⟩ := mem_image.mp hp
      obtain ⟨q₀,hq₀,rfl⟩ := mem_image.mp hq
      simpa only [F,G,toPair,restore] using overlap p₀ hp₀ q₀ hq₀ (fun eq => diff (congrArg toPair eq)))
  rw [card_image_of_injective _ inj,card_image_of_injective _ inj,card_image_of_injective _ pinj] at lifted
  apply le_trans _ lifted
  apply sum_le_sum
  intro c _
  apply card_le_card_of_injOn toPair _ pinj.injOn
  intro p hp
  obtain ⟨hp,eq⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_image_of_mem _ hp,by simpa only [F,G,toPair,restore] using eq⟩


end
end Erdos132
end

section
-- Erdos132.PhaseEquations
namespace Erdos132
open Finset
open scoped ComplexConjugate
noncomputable section
open Classical

theorem projection_pair_cap (T : Finset (Circle × Circle)) (u v h k : ℂ) (δ ε : ℝ)
    (nu : u≠0) (nv : v≠0) (delta : δ≠0 ∨ ‖u‖≠‖v‖)
    (ind : v*conj k-k*conj v≠0 ∨ (v=k ∧ u≠h))
    (one : ∀ p ∈ T, (u*(p.1:ℂ)).re-(v*(p.2:ℂ)).re=δ)
    (two : ∀ p ∈ T, (h*(p.1:ℂ)).re-(k*(p.2:ℂ)).re=ε) : T.card ≤ 4 := by
  let F (p : Circle × Circle) := ((p.1:ℂ),(p.2:ℂ))
  have inj : Function.Injective F := fun _ _ eq =>
    Prod.ext (Circle.ext (congrArg Prod.fst eq)) (Circle.ext (congrArg Prod.snd eq))
  let S := T.image F
  have unit : ∀ p ∈ S, ‖p.1‖=1 ∧ ‖p.2‖=1 := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact ⟨Circle.norm_coe _,Circle.norm_coe _⟩
  have lift (a b : ℂ) (d : ℝ) (given : ∀ p ∈ T, (a*(p.1:ℂ)).re-(b*(p.2:ℂ)).re=d) :
      ∀ p ∈ S, a*p.1+conj a*conj p.1-(b*p.2+conj b*conj p.2)=(2*d:ℝ) := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    rw [←map_mul,←map_mul,Complex.add_conj,Complex.add_conj]
    dsimp only [F]
    exact_mod_cast (by linarith [given x hx] :
      2*(a*(x.1:ℂ)).re-2*(b*(x.2:ℂ)).re=2*d)
  rw [←card_image_of_injective T inj]
  rcases ind with noncol | ⟨rfl,neq⟩
  · exact two_unit_equations S u v h k _ _ nu
      (delta.imp (fun hn => by exact_mod_cast mul_ne_zero (by norm_num : (2:ℝ)≠0) hn) id)
      noncol unit (lift _ _ _ one) (lift _ _ _ two)
  · exact two_unit_equations_same_side S u v h _ _ neq nv unit (lift _ _ _ one) (lift _ _ _ two)

end
end Erdos132
end

section
-- Erdos132.TranslatedTables
namespace Erdos132
open Finset
open scoped Pointwise ComplexConjugate
noncomputable section
open Classical

private def half (z : ℂ) := 0 < z.im ∨ z.im=0 ∧ 0 < z.re

private theorem opposite_half {z : ℂ} (nz : z≠0) : half (-z) ↔ ¬half z := by
  have point : z.re≠0 ∨ z.im≠0 := by
    by_contra! h
    exact nz (Complex.ext (by simpa using h.1) (by simpa using h.2))
  simp only [half,Complex.neg_im,Complex.neg_re] 
  grind

private theorem projection_independent (b : ℂ) (nb : b≠0) (x y : Circle)
    (diff : x≠y) (sameHalf : half (x:ℂ) ↔ half (y:ℂ)) :
    (b*(x:ℂ))*conj (b*(y:ℂ))-(b*(y:ℂ))*conj (b*(x:ℂ))≠0 := by
  intro eq
  have nonzero : b*conj b≠0 := mul_ne_zero nb (by simpa using nb)
  have cross : (x:ℂ)*conj (y:ℂ)=(y:ℂ)*conj (x:ℂ) := by
    apply mul_left_cancel₀ nonzero
    simp only [map_mul] at eq
    linear_combination eq
  have unit (z : Circle) : (z:ℂ)*conj (z:ℂ)=1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Circle.norm_coe]; norm_num
  have squares : (x:ℂ)^2=(y:ℂ)^2 := by
    calc _ = (x:ℂ)^2*((y:ℂ)*conj (y:ℂ)) := by rw [unit,mul_one]
         _ = (y:ℂ)^2*((x:ℂ)*conj (x:ℂ)) := by linear_combination (x:ℂ)*(y:ℂ)*cross
         _ = _ := by rw [unit,mul_one]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp squares with same|opp
  · exact diff (Circle.ext same)
  · have ny : (y:ℂ)≠0 := by intro h; have hn := Circle.norm_coe y; simp [h] at hn
    rw [opp,opposite_half ny] at sameHalf
    tauto

/- Translate two phase sets independently. Each common label yields one
incidence per pair of translates. Splitting the second coordinate at a
semicircle removes duplicate equations from antipodal grid points. -/
theorem translated_table_overlap (Z W U V : Finset Circle) (T : Finset ℝ)
    (a b : ℝ) (u v : ℂ) (nu : u≠0) (nv : v≠0)
    (different : a≠b ∨ ‖u‖≠‖v‖) (s : ℕ) (hs : 0 < s)
    (witness : ∀ t ∈ T, (∃ z ∈ Z, t=a+(u*(z:ℂ)).re) ∧ (∃ w ∈ W, t=b+(v*(w:ℂ)).re)) :
    U.card*V.card*T.card ≤
      2*(U.card*V.card)*(((Z/U).card/s+1)*2+((W/V).card/s+1)*2) +
      (Z/U).card*(W/V).card*(s*s)*4 := by
  let X := Z/U
  let Y := W/V
  let grid := X ×ˢ Y
  let C := U ×ˢ V
  let left (c : Circle × Circle) := u*(c.1:ℂ)
  let right (c : Circle × Circle) := v*(c.2:ℂ)
  let hit (p c : Circle × Circle) := a+(left c*(p.1:ℂ)).re=b+(right c*(p.2:ℂ)).re
  let S (p : Circle × Circle) := half (p.2:ℂ)
  have nz (x : Circle) : (x:ℂ)≠0 := by intro h; have hn := Circle.norm_coe x; simp [h] at hn
  have counted (c : Circle × Circle) (hc : c ∈ C) : T.card ≤ (grid.filter (hit · c)).card := by
    apply card_le_card_of_surjOn (fun p : Circle × Circle => a+(left c*(p.1:ℂ)).re)
    intro t ht
    obtain ⟨⟨z,hz,eq⟩,w,hw,eq'⟩ := witness t ht
    have ze : left c*((z/c.1:Circle):ℂ)=u*(z:ℂ) := by
      simp [left,div_eq_mul_inv,mul_left_comm,mul_comm,mul_assoc]
    have we : right c*((w/c.2:Circle):ℂ)=v*(w:ℂ) := by
      simp [right,div_eq_mul_inv,mul_left_comm,mul_comm,mul_assoc]
    refine ⟨(z/c.1,w/c.2),mem_filter.mpr ⟨mem_product.mpr
      ⟨div_mem_div hz (mem_product.mp hc).1,div_mem_div hw (mem_product.mp hc).2⟩,?_⟩,?_⟩
    · change a+(left c*(_ : ℂ)).re=b+(right c*(_ : ℂ)).re
      rw [ze,we,←eq,←eq']
    · change a+(left c*(_ : ℂ)).re=t
      rw [ze,←eq]
  let B := (X.card/s+1)*2+(Y.card/s+1)*2
  have upper (P : Finset (Circle × Circle)) (sub : P ⊆ grid)
      (arc : ∀ p ∈ P, ∀ q ∈ P, S p ↔ S q) :
      ∑ c ∈ C, (P.filter (hit · c)).card ≤ C.card*B+P.card*(s*s)*4 := by
    apply circle_grid_incidence X Y P C (fun _ => a) (fun _ => b) left right s 4 hs sub
      (fun c _ => mul_ne_zero nu (nz c.1)) (fun c _ => mul_ne_zero nv (nz c.2))
    intro p hp q hq diff
    have delta : b-a≠0 ∨ ‖u*(p.1:ℂ)‖≠‖v*(p.2:ℂ)‖ := by
      rcases different with h|h
      · exact Or.inl (sub_ne_zero.mpr h.symm)
      · exact Or.inr (by simpa only [norm_mul,Circle.norm_coe,mul_one] using h)
    apply projection_pair_cap _ (u*(p.1:ℂ)) (v*(p.2:ℂ)) (u*(q.1:ℂ)) (v*(q.2:ℂ)) (b-a) (b-a)
      (mul_ne_zero nu (nz _)) (mul_ne_zero nv (nz _)) delta
    · by_cases same : p.2=q.2
      · exact Or.inr ⟨by rw [same],fun eq => diff (Prod.ext (Circle.ext (mul_left_cancel₀ nu eq)) same)⟩
      · exact Or.inl (projection_independent v nv _ _ same (arc p hp q hq))
    · intro c hc
      have h := (mem_filter.mp hc).2.1
      change a+(u*(c.1:ℂ)*(p.1:ℂ)).re=b+(v*(c.2:ℂ)*(p.2:ℂ)).re at h
      rw [mul_right_comm u,mul_right_comm v] at h
      linarith
    · intro c hc
      have h := (mem_filter.mp hc).2.2
      change a+(u*(c.1:ℂ)*(q.1:ℂ)).re=b+(v*(c.2:ℂ)*(q.2:ℂ)).re at h
      rw [mul_right_comm u,mul_right_comm v] at h
      linarith
  let P := grid.filter S
  let Q := grid.filter (fun p => ¬S p)
  have uP := upper P (filter_subset ..) (fun p hp q hq => iff_of_true (mem_filter.mp hp).2 (mem_filter.mp hq).2)
  have uQ := upper Q (filter_subset ..) (fun p hp q hq => iff_of_false (mem_filter.mp hp).2 (mem_filter.mp hq).2)
  have eq (c : Circle × Circle) : (P.filter (hit · c)).card + (Q.filter (hit · c)).card =
      (grid.filter (hit · c)).card := by
    have h := card_filter_add_card_filter_not (s:=grid.filter (hit · c)) S
    simpa only [P,Q,filter_filter,and_comm] using h
  have cnt := sum_le_sum counted
  rw [sum_const,nsmul_eq_mul,←sum_congr rfl (fun c (_ : c∈C) => eq c),sum_add_distrib] at cnt
  have csz : C.card=U.card*V.card := card_product .. 
  have psz : P.card+Q.card=X.card*Y.card := (card_filter_add_card_filter_not (s:=grid) S).trans (card_product ..)
  change U.card*V.card*T.card ≤ 2*(U.card*V.card)*B+X.card*Y.card*(s*s)*4
  rw [←csz]
  have bound := cnt.trans (Nat.add_le_add uP uQ)
  nlinarith only [bound,congrArg (fun n : ℕ => n*(s*s)*4) psz]


end
end Erdos132
end

section
-- Erdos132.SmallTranslations
namespace Erdos132
open Finset
open scoped Pointwise
noncomputable section
open Classical

/- Translating every observed phase ratio by a further denominator from B
still leaves only linearly many points when B has small differences. -/
theorem twice_divide_card {G : Type*} [CommGroup G] [DecidableEq G]
    (A B : Finset G) (J K w : ℕ) (ne : B.Nonempty)
    (cross : (A/B).card ≤ K*w) (small : (B/B).card ≤ J*B.card) :
    ((A/B)/B).card ≤ K*J^3*w := by
  have pos : (0:ℚ≥0) < B.card := by exact_mod_cast ne.card_pos
  have ratio : ((B/B).card:ℚ≥0)/B.card ≤ J :=
    (div_le_iff₀ pos).mpr (by exact_mod_cast small)
  have triple : (B^2/B).card ≤ J^3*B.card := by
    have pl := pluennecke_ruzsa_inequality_pow_div_pow_div ne B 2 1
    rw [pow_one] at pl
    have h := pl.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ratio 3) (by positivity))
    exact_mod_cast h
  have triangle := ruzsa_triangle_inequality_div_div_div A B (B^2)
  have same : (A/B)/B=A/(B^2) := by simp [pow_two,div_eq_mul_inv,mul_inv_rev,mul_assoc]
  rw [same]
  apply Nat.le_of_mul_le_mul_left (c:=B.card) _ ne.card_pos
  calc
    _ = (A/B^2).card*B.card := Nat.mul_comm ..
    _ ≤ (A/B).card*(B^2/B).card := triangle
    _ ≤ (K*w)*(J^3*B.card) := Nat.mul_le_mul cross triple
    _ = _ := by ring

/- A quantitative finite-set substitute for comparing two cosine tables.
The sets of translates must have linear size and each enlarged phase set
must have a linear cardinality bound. -/
theorem sparse_translated_overlap (Z W U V : Finset Circle) (T : Finset ℝ)
    (a b : ℝ) (u v : ℂ) (nu : u≠0) (nv : v≠0) (different : a≠b ∨ ‖u‖≠‖v‖)
    (w H D k : ℕ) (hw : 0 < w) (hH : 0 < H) (large : angularThreshold H D k ≤ w)
    (us : w ≤ D*U.card) (vs : w ≤ D*V.card) (xs : (Z/U).card ≤ H*w) (ys : (W/V).card ≤ H*w)
    (witness : ∀ t ∈ T, (∃ z ∈ Z, t=a+(u*(z:ℂ)).re) ∧ (∃ z ∈ W, t=b+(v*(z:ℂ)).re)) :
    k*T.card ≤ w := by
  let s := 16*k*H+1
  have hs : 0 < s := Nat.zero_lt_succ _
  have report := translated_table_overlap Z W U V T a b u v nu nv different s hs witness
  have high : (Z/U).card*(W/V).card ≤ H^2*D^2*(U.card*V.card) := by
    calc
      _ ≤ (H*w)*(H*w) := Nat.mul_le_mul xs ys
      _ ≤ (H*(D*U.card))*(H*(D*V.card)) := Nat.mul_le_mul (Nat.mul_le_mul_left _ us) (Nat.mul_le_mul_left _ vs)
      _ = _ := by ring
  have pos : 0 < U.card*V.card := Nat.mul_pos (by by_contra! bad; simp [Nat.eq_zero_of_le_zero bad] at us; omega)
    (by by_contra! bad; simp [Nat.eq_zero_of_le_zero bad] at vs; omega)
  let q := (H*w)/s
  have core : T.card ≤ 8*(q+1)+4*H^2*D^2*s^2 := by
    apply Nat.le_of_mul_le_mul_left (c:=U.card*V.card) _ pos
    apply report.trans
    calc
      _ ≤ 2*(U.card*V.card)*((q+1)*2+(q+1)*2) + (H^2*D^2*(U.card*V.card))*(s*s)*4 := by
        gcongr <;> first | exact high | exact Nat.div_le_div_right xs | exact Nat.div_le_div_right ys
      _ = _ := by ring
  have little : 16*k*q ≤ w := by
    apply Nat.le_of_mul_le_mul_left (c:=H) _ hH
    calc H*(16*k*q) = q*(16*k*H) := by ring
         _ ≤ q*s := Nat.mul_le_mul_left q (Nat.le_succ _)
         _ ≤ _ := Nat.div_mul_le_self _ _
  change 16*k+8*k*D^2*H^2*s^2 ≤ w at large
  have total := Nat.mul_le_mul_left k core
  nlinarith only [little,large,total]

end
end Erdos132
end

section
-- Erdos132.FiniteTables
namespace Erdos132
open Finset
open scoped Pointwise
noncomputable section
open Classical

/- The quotient of a pair of phase sets can be translated by all phases of
the denominator. Small differences in each denominator control the cost. -/
theorem compare_finite_tables (A B C E : Finset Circle) (T : Finset ℝ)
    (a b : ℝ) (u v : ℂ) (nu : u≠0) (nv : v≠0) (different : a≠b ∨ ‖u‖≠‖v‖)
    (w J K D k : ℕ) (hw : 0 < w) (hJ : 0 < J) (hK : 0 < K)
    (large : angularThreshold (K*J^3) D k ≤ w)
    (bs : w ≤ D*B.card) (es : w ≤ D*E.card)
    (bsmall : (B/B).card ≤ J*B.card) (esmall : (E/E).card ≤ J*E.card)
    (ab : (A/B).card ≤ K*w) (ce : (C/E).card ≤ K*w)
    (witness : ∀ t ∈ T, (∃ z ∈ A/B, t=a+(u*(z:ℂ)).re) ∧
      (∃ z ∈ C/E, t=b+(v*(z:ℂ)).re)) : k*T.card ≤ w := by
  have bn : B.Nonempty := card_pos.mp (by by_contra! bad; simp [Nat.eq_zero_of_le_zero bad] at bs; omega)
  have en : E.Nonempty := card_pos.mp (by by_contra! bad; simp [Nat.eq_zero_of_le_zero bad] at es; omega)
  exact sparse_translated_overlap _ _ B E T a b u v nu nv different w (K*J^3) D k hw
    (by positivity) large bs es (twice_divide_card A B J K w bn ab bsmall)
    (twice_divide_card C E J K w en ce esmall) witness


end
end Erdos132
end

section
-- Erdos132.RadialPhases
namespace Erdos132
open Finset
open scoped Pointwise ComplexConjugate
noncomputable section
open Classical

private theorem polar_eq (x : ℂ) {r : ℝ} (rad : ‖x‖=r) : (r:ℂ)*(phase x:ℂ)=x := by
  rw [←rad]; exact Complex.norm_mul_exp_arg_mul_I x

theorem radial_phase_card (Q : Finset ℂ) (r : ℝ) (rad : ∀ x ∈ Q, ‖x‖=r) :
    (Q.image phase).card=Q.card := by
  apply card_image_of_injOn
  intro x hx y hy same
  have h := congrArg (fun z : Circle => (r:ℂ)*(z:ℂ)) same
  exact (polar_eq x (rad x hx)).symm.trans (h.trans (polar_eq y (rad y hy)))

theorem radial_chord {x y : ℂ} {r : ℝ} (hx : ‖x‖=r) (hy : ‖y‖=r) :
    sqDist x y=table r r (phase y/phase x) := by
  rw [sq_formula,hx,hy]
  rw [show conj x*y=conj ((r:ℂ)*(phase x:ℂ))*((r:ℂ)*(phase y:ℂ)) by rw [polar_eq x hx,polar_eq y hy]]
  simp [table,div_eq_mul_inv,Circle.coe_inv_eq_conj,Complex.mul_re,Complex.mul_im]; ring

theorem radial_diff_card {X Q : Finset ℂ} (sub : Q ⊆ X) {r : ℝ} (hr : 0 < r)
    (rad : ∀ x ∈ Q, ‖x‖=r) (count : (sqLengths X X).card ≤ X.card) :
    ((Q.image phase)/(Q.image phase)).card ≤ 2*X.card := by
  let A := Q.image phase
  have inc : ((A/A).image (table r r)) ⊆ sqLengths X X := by
    intro t ht
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_div.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    rw [←radial_chord (rad x hx) (rad y hy)]
    exact sq_mem (sub hx) (sub hy)
  have h := phase_card_le_twice_image _ _ hr hr (A/A)
  have h' := (card_le_card inc).trans count
  change (A/A).card ≤ _
  omega

def pinCoef (p : ℂ) (r : ℝ) : ℂ := -2*conj p*(r:ℂ)

theorem pinCoef_norm {p : ℂ} {r : ℝ} (hr : 0 < r) : ‖pinCoef p r‖=2*‖p‖*r := by
  simp [pinCoef,norm_mul,abs_of_pos hr]

theorem pinCoef_ne {p : ℂ} {r : ℝ} (hp : p≠0) (hr : 0 < r) : pinCoef p r≠0 := by
  apply norm_ne_zero_iff.mp; rw [pinCoef_norm hr]; positivity

theorem pinned_witness {Q : Finset ℂ} {r t : ℝ} (rad : ∀ x ∈ Q, ‖x‖=r)
    (p : ℂ) (ht : t∈pinned Q p) : ∃ z ∈ Q.image phase, t=‖p‖^2+r^2+(pinCoef p r*(z:ℂ)).re := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
  refine ⟨_,mem_image_of_mem _ hx,?_⟩
  rw [sq_formula,rad x hx]
  have h : pinCoef p r*(phase x:ℂ)=-2*(conj p*x) := by
    dsimp only [pinCoef]
    rw [mul_assoc,polar_eq x (rad x hx)]; ring
  rw [h]; simp [Complex.mul_re]; ring

theorem chord_witness {Q : Finset ℂ} {t : ℝ} (unit : ∀ x ∈ Q, ‖x‖=1) (ht : t∈sqLengths Q Q) :
    ∃ z ∈ Q.image phase/Q.image phase, t=2+((-2:ℂ)*(z:ℂ)).re := by
  obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp ht
  obtain ⟨hx,hy⟩ := mem_product.mp h
  refine ⟨_,div_mem_div (mem_image_of_mem _ hy) (mem_image_of_mem _ hx),?_⟩
  rw [radial_chord (unit x hx) (unit y hy)]
  simp [table,Complex.mul_re]; ring

end
end Erdos132
end

section
-- Erdos132.FiniteRadialPacking
namespace Erdos132
open Finset
open scoped Pointwise
noncomputable section
open Classical

/- If a positive fraction of the ambient points lie on the unit circle,
the other points occupy only boundedly many concentric circles. -/
theorem few_radii_of_dense_rim {X Q : Finset ℂ} (sQ : Q ⊆ X)
    (unit : ∀ x ∈ Q, ‖x‖=1) (count : (sqLengths X X).card ≤ X.card)
    (k : ℕ) (hk : 0 < k) (dense : X.card < k*Q.card)
    (large : angularThreshold 2 k ((8*k)^2) ≤ X.card) :
    ((X.erase 0).image (fun z => ‖z‖)).card < 8*k := by
  let Z := Q.image phase
  let j := 8*k
  have npos : 0 < X.card := by
    by_contra! bad
    have sz := card_le_card sQ
    have qz : Q.card=0 := by omega
    simp [qz] at dense
  have zsize : Z.card=Q.card := radial_phase_card Q 1 unit
  have zs : X.card ≤ k*Z.card := zsize ▸ dense.le
  have diff := radial_diff_card sQ (by norm_num : (0:ℝ) < 1) unit count
  by_contra! lots
  obtain ⟨J,sub,size⟩ := exists_subset_card_eq lots
  choose! p hm rad using fun r (hr : r∈J) => mem_image.mp (sub hr)
  have nz (r) (hr : r∈J) := (mem_erase.mp (hm r hr)).1
  let T (r : ℝ) := pinned Q (p r)
  have Tsub (r) (hr : r∈J) : T r ⊆ sqLengths X X := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact sq_mem (mem_erase.mp (hm r hr)).2 (sQ hx)
  have sep (r) (hr : r∈J) (s) (hs : s∈J) (ne : r≠s) :
      (T r ∩ T s).card ≤ X.card/j^2 := by
    apply (Nat.le_div_iff_mul_le (by dsimp [j]; positivity)).mpr
    rw [Nat.mul_comm]
    have params : ‖p r‖^2+(1:ℝ)^2 ≠ ‖p s‖^2+1^2 := by
      intro eq
      apply ne
      rw [←rad r hr,←rad s hs]
      nlinarith [norm_nonneg (p r),norm_nonneg (p s)]
    apply sparse_translated_overlap Z Z Z Z _ _ _ _ _ (pinCoef_ne (nz r hr) zero_lt_one)
      (pinCoef_ne (nz s hs) zero_lt_one) (Or.inl params) X.card 2 k (j^2) npos
      (by decide) large zs zs diff diff
    exact fun _ ht => ⟨pinned_witness unit _ (mem_inter.mp ht).1,pinned_witness unit _ (mem_inter.mp ht).2⟩
  have high := overlap_in J T (sqLengths X X) (X.card/j^2) Tsub sep
  have low := sum_floor J (fun r => (T r).card*2) Q.card (fun r hr => circle_pins Q 1 unit _ (nz r hr))
  rw [←sum_mul,size] at low
  rw [size] at high
  have room := Nat.mul_div_le X.card (j^2)
  change _ ≤ (sqLengths X X).card+j^2*(X.card/j^2) at high
  change j*Q.card ≤ _ at low
  dsimp only [j] at low
  nlinarith only [low,high,count,room,dense]

end
end Erdos132
end

section
-- Erdos132.ChordCounts
namespace Erdos132
open Finset
noncomputable section
open Classical

private def edgesOf (S : Finset ℂ) (D : Finset ℝ) : Finset (Sym2 ℂ) :=
  S.sym2.filter fun e => pairSq e ∈ D

private theorem total_edges (S : Finset ℂ) (D : Finset ℝ) :
    (edgesOf S D).card = ∑ t ∈ D, sqMult S t := by
  rw [card_eq_sum_card_fiberwise (s:=edgesOf S D) (t:=D) (f:=pairSq)
    (fun _ h => (mem_filter.mp h).2)]
  apply sum_congr rfl
  intro t ht
  congr 1
  ext e
  simp only [edgesOf,sqMult,mem_filter]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · exact fun h => ⟨⟨h.1,h.2 ▸ ht⟩,h.2⟩

private theorem chord_cap (S : Finset ℂ) (rad : ∀ x ∈ S, ‖x‖=1) (t : ℝ) (nz : t≠0) :
    sqMult S t ≤ S.card := by
  let E := S.sym2.filter (fun e => pairSq e=t)
  have double_count (e : Sym2 ℂ) (he : e ∈ E) : (S.filter fun p => p ∈ e).card=2 := by
    induction e using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨hm,h⟩ := mem_filter.mp he
      obtain ⟨hu,hv⟩ := mk_mem_sym2_iff.mp hm
      have ne : u ≠ v := fun eq => nz (by simpa [←h,eq,sqDist])
      have eq : S.filter (fun p => p ∈ s(u,v)) = {u,v} := by
        ext p
        simp only [mem_filter,Sym2.mem_iff,mem_insert,mem_singleton]
        exact ⟨And.right,fun s => ⟨s.elim (fun e => e ▸ hu) (fun e => e ▸ hv),s⟩⟩
      rw [eq,card_pair ne]
  have degree (x) (hx : x ∈ S) : (E.filter fun e => x ∈ e).card ≤ 2 := by
    let B := S.filter (fun y => sqDist x y=t)
    have sub : E.filter (fun e => x ∈ e) ⊆ B.image (fun y => s(x,y)) := by
      intro e he
      obtain ⟨member,xmem⟩ := mem_filter.mp he
      obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp xmem
      obtain ⟨vertices,label⟩ := mem_filter.mp member
      exact mem_image.mpr ⟨y,mem_filter.mpr ⟨(mk_mem_sym2_iff.mp vertices).2,label⟩,rfl⟩
    exact (card_le_card sub).trans (card_image_le.trans (circle_degree S 1 rad x
      (fun h => by have r := rad x hx; simp [h] at r) t))
  have change_order : (∑ e ∈ E, (S.filter fun x => x ∈ e).card) =
      ∑ x ∈ S, (E.filter fun e => x ∈ e).card := by
    simp only [card_eq_sum_ones,sum_filter]
    exact sum_comm
  have cap := sum_cap S _ _ degree
  rw [←change_order,sum_congr rfl double_count] at cap
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at cap
  change E.card ≤ S.card
  omega

/- Inserting one vertex creates only edges from that vertex to an existing
neighbour. The zero label is excluded, so there is no diagonal contribution. -/
private theorem insert_cost (S : Finset ℂ) (D : Finset ℝ) (x : ℂ) (nz : 0 ∉ D) :
    (edgesOf (insert x S) D).card ≤ (edgesOf S D).card + (S.filter fun y => sqDist x y ∈ D).card := by
  let N := S.filter fun y => sqDist x y ∈ D
  have cover : edgesOf (insert x S) D ⊆ edgesOf S D ∪ N.image (fun y => s(x,y)) := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨m,h⟩ := mem_filter.mp he
      have h' : sqDist a b ∈ D := h
      rcases mk_mem_sym2_iff.mp m with ⟨ha,hb⟩
      rcases mem_insert.mp ha with ax | oldA
      · subst a
        rcases mem_insert.mp hb with bx | oldB
        · exact (nz (by simpa [bx,sqDist] using h')).elim
        · exact mem_union_right _ (mem_image.mpr ⟨_,mem_filter.mpr ⟨oldB,h'⟩,rfl⟩)
      · rcases mem_insert.mp hb with bx | oldB
        · subst b
          exact mem_union_right _ (mem_image.mpr ⟨_,mem_filter.mpr ⟨oldA,by simpa only [sqDist,dist_comm x a] using h'⟩,Sym2.eq_swap⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨mk_mem_sym2_iff.mpr ⟨oldA,oldB⟩,h⟩)
  exact (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))

theorem ambient_chords_except {X : Finset ℂ} (exceptions : Finset ℝ)
    (popular : ∀ t ∈ sqLengths X X, t ≠ 0 → t ∉ exceptions → X.card < sqMult X t) {H : ℕ}
    (degree : ∀ p ∈ X, p≠0 → ‖p‖≠1 →
      (X.filter (fun y => sqDist p y ∈ sqLengths (unitRim X) (unitRim X))).card ≤ H)
    (base : (1:ℂ) ∈ unitRim X) : (unitRim X).card ≤ 2*(H+exceptions.card+2) := by
  let Q := unitRim X
  let D := ((pinned Q 1 \ exceptions).erase 1).erase 0
  have qsub : Q ⊆ X := filter_subset ..
  have unit (p) (h : p ∈ Q) : ‖p‖=1 := (mem_filter.mp h).2
  have good {t} (h : t ∈ D) : t≠0 ∧ t≠1 ∧ t ∈ sqLengths Q Q ∧ t ∉ exceptions := by
    obtain ⟨nz,h'⟩ := mem_erase.mp h
    obtain ⟨one,h'⟩ := mem_erase.mp h'
    obtain ⟨pin,allowed⟩ := mem_sdiff.mp h'
    obtain ⟨u,hu,rfl⟩ := mem_image.mp pin
    exact ⟨nz,one,sq_mem base hu,allowed⟩
  have need : D.card*(X.card+1) ≤ (edgesOf X D).card := by
    rw [total_edges]
    exact sum_floor D _ _ (fun t ht => popular t
      (image_subset_image (product_subset_product qsub qsub) (good ht).2.2.1) (good ht).1 (good ht).2.2.2)
  let C := X.filter (fun x => x=0 ∨ ‖x‖=1)
  have core : (edgesOf C D).card ≤ D.card*Q.card := by
    have sub : edgesOf C D ⊆ edgesOf Q D := by
      intro e he
      induction e using Sym2.inductionOn with
      | _ x y =>
        obtain ⟨both,label⟩ := mem_filter.mp he
        rcases mk_mem_sym2_iff.mp both with ⟨hx,hy⟩
        obtain ⟨xin,xor⟩ := mem_filter.mp hx
        obtain ⟨yin,yor⟩ := mem_filter.mp hy
        have g := good label
        change sqDist x y≠0 ∧ sqDist x y≠1 ∧ _ at g
        have qboth : x ∈ Q ∧ y ∈ Q := by
          rcases xor with rfl | dx <;> rcases yor with rfl | dy
          · exact (g.1 (by simp [sqDist])).elim
          · exact (g.2.1 (by simp [sqDist,dy])).elim
          · exact (g.2.1 (by simp [sqDist,dx])).elim
          · exact ⟨mem_filter.mpr ⟨xin,dx⟩,mem_filter.mpr ⟨yin,dy⟩⟩
        exact mem_filter.mpr ⟨mk_mem_sym2_iff.mpr qboth,label⟩
    exact (card_le_card sub).trans ((total_edges Q D).le.trans
      (sum_cap D _ _ (fun t ht => chord_cap _ unit t (good ht).1)))
  have insert_all (T : Finset ℂ) (sub : T ⊆ X \ C) :
      (edgesOf (T ∪ C) D).card ≤ D.card*Q.card + T.card*H := by
    induction T using Finset.induction_on with
    | empty => simpa using core
    | @insert x T fresh ih =>
      obtain ⟨hx,out⟩ := mem_sdiff.mp (sub (mem_insert_self ..))
      have clean : ¬(x=0 ∨ ‖x‖=1) := fun h => out (mem_filter.mpr ⟨hx,h⟩)
      have incl : T ⊆ X \ C := fun y h => sub (mem_insert_of_mem h)
      have inX : T ∪ C ⊆ X := union_subset (incl.trans sdiff_subset) (filter_subset ..)
      have cost := insert_cost (T ∪ C) D x (fun z => (good z).1 rfl)
      have count : ((T ∪ C).filter fun y => sqDist x y ∈ D).card ≤ H := by
        apply le_trans _ (degree x hx (fun h => clean (.inl h)) (fun h => clean (.inr h)))
        apply card_le_card
        exact fun y h => mem_filter.mpr ⟨inX (mem_filter.mp h).1,(good (mem_filter.mp h).2).2.2.1⟩
      rw [insert_union,card_insert_of_notMem fresh,Nat.add_mul,one_mul]
      have prev := ih incl
      omega
  have total := insert_all (X \ C) (Subset.rfl)
  have cx : C ⊆ X := filter_subset ..
  rw [sdiff_union_of_subset cx] at total
  have loss : (X \ C).card + Q.card ≤ X.card := by
    have q : Q ⊆ C := fun p h => mem_filter.mpr ⟨qsub h,Or.inr (unit p h)⟩
    have eq := card_sdiff_add_card_eq_card cx
    have le := card_le_card q
    omega
  have count : D.card ≤ H := by
    by_contra! gt
    have a := Nat.mul_le_mul_right D.card loss
    have b := Nat.mul_le_mul_left (X \ C).card gt.le
    nlinarith only [need,total,a,b,gt,Nat.zero_le H]
  have rem := card_le_card_sdiff_add_card (s:=pinned Q 1) (t:=exceptions)
  have e := pred_card_le_card_erase (s:=pinned Q 1 \ exceptions) (a:=(1:ℝ))
  have f := pred_card_le_card_erase (s:=(pinned Q 1 \ exceptions).erase 1) (a:=(0:ℝ))
  have pinsCap := circle_pins _ _ unit 1 one_ne_zero
  change Q.card ≤ _
  dsimp only [D] at count
  omega

end
end Erdos132
end

section
-- Erdos132.FiniteCircleOccupancy
namespace Erdos132
open Finset
open scoped Pointwise
noncomputable section
open Classical

private def enlargedChord (k : ℕ) := 2*(2*k)^3+2

private theorem radial_neighbours {X Q S : Finset ℂ} (sQ : Q⊆X) (sS : S⊆X)
    (unit : ∀ x ∈ Q, ‖x‖=1) {r : ℝ} (hr : 0 < r) (rad : ∀ x ∈ S, ‖x‖=r)
    (count : (sqLengths X X).card ≤ X.card) (k d : ℕ) (hk : 0 < k) (kd : k ≤ d)
    (dense : X.card < k*Q.card) (big : angularThreshold (enlargedChord k) d (2*d) ≤ X.card)
    (p : ℂ) (np : p≠0) (off : ‖p‖≠1) (chord : ∀ x ∈ S, sqDist p x ∈ sqLengths Q Q) :
    d*S.card ≤ X.card := by
  by_contra! many
  let Z := Q.image phase
  let W := S.image phase
  have wsize : W.card=S.card := radial_phase_card S r rad
  have zsize : Z.card=Q.card := radial_phase_card Q 1 unit
  have cardZ : X.card ≤ k*Z.card := zsize ▸ dense.le
  have zpos : Z.Nonempty := by
    apply card_pos.mp
    rw [zsize]
    by_contra! bad
    simp [Nat.eq_zero_of_le_zero bad] at dense
  have npos : 0 < X.card := (zsize ▸ zpos.card_pos).trans_le (card_le_card sQ)
  have dz := radial_diff_card sQ zero_lt_one unit count
  have dw := radial_diff_card sS hr rad count
  have smallZ : (Z/Z).card ≤ (2*k)*Z.card :=
    dz.trans (by nlinarith only [cardZ])
  have tri := twice_divide_card Z Z (2*k) 2 X.card zpos dz smallZ
  have dZ : X.card ≤ d*Z.card := cardZ.trans (Nat.mul_le_mul_right _ kd)
  have dW : X.card ≤ d*W.card := wsize ▸ many.le
  have params : ‖p‖^2+r^2≠2 ∨ ‖pinCoef p r‖≠‖(-2:ℂ)‖ := by
    by_contra! eq
    rw [pinCoef_norm hr] at eq
    norm_num at eq
    have eqr : ‖p‖=r := by nlinarith only [eq.1,eq.2,sq_nonneg (‖p‖-r)]
    rw [←eqr] at eq
    exact off (by nlinarith [eq.1,norm_nonneg p])
  have h := sparse_translated_overlap W (Z/Z) W Z (pinned S p) _ _ _ _ (pinCoef_ne np hr)
    (by norm_num) params X.card (enlargedChord k) d (2*d) npos (by dsimp [enlargedChord]; omega)
    big dW dZ (dw.trans (Nat.mul_le_mul_right _ (by dsimp [enlargedChord]; omega)))
    (tri.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ 2))) (by
      intro t ht
      refine ⟨pinned_witness rad p ht,?_⟩
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      exact chord_witness unit (chord x hx))
  have sz := Nat.mul_le_mul_left d (circle_pins S r rad p np)
  nlinarith only [h,sz,many]

def finiteCircleCutoff (k b : ℕ) :=
  let j := 8*k
  let d := 16*k*j
  angularThreshold 2 k (j^2) + angularThreshold (enlargedChord k) d (2*d) + 8*k*(b+3)+1

/- Uniform circle sparsity follows from finite angular incidences, including
when several distinct radii have large point sets about the same centre. -/
theorem finite_normalized_occupancy (k b : ℕ) (hk : 0 < k) (X : Finset ℂ)
    (fail : BoundedFailureCounts X b) (big : finiteCircleCutoff k b ≤ X.card)
    (base : (1:ℂ)∈unitRim X) : k*(unitRim X).card ≤ X.card := by
  by_contra! dense
  let j := 8*k
  let d := 16*k*j
  let Q := unitRim X
  let R := (X.erase 0).image (fun z => ‖z‖)
  have sQ : Q⊆X := filter_subset .. 
  have unit (x) (hx : x∈Q) : ‖x‖=1 := (mem_filter.mp hx).2
  change angularThreshold 2 k (j^2) + angularThreshold (enlargedChord k) d (2*d) + 8*k*(b+3)+1 ≤ X.card at big
  have few : R.card < j := few_radii_of_dense_rim sQ unit fail.count k hk dense
    (by change angularThreshold 2 k (j^2) ≤ X.card; omega)
  have jp : 0 < j := by dsimp [j]; positivity
  have dp : 0 < d := by dsimp [d]; positivity
  have kd : k ≤ d := by
    change k ≤ 16*k*j
    nlinarith only [Nat.mul_le_mul_left k jp]
  obtain ⟨exc,sz,pop⟩ := fail.popular
  have cap := ambient_chords_except exc pop (H:=1+j*(X.card/d)) (by
    intro p hp np off
    let N := X.filter (fun y => sqDist p y ∈ sqLengths Q Q)
    let S := fun r : ℝ => N.filter (fun x => ‖x‖=r)
    have sub : N ⊆ insert 0 (R.biUnion S) := by
      intro x hx
      by_cases xz : x=0
      · simp [xz]
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨‖x‖,mem_image_of_mem _ (mem_erase.mpr
        ⟨xz,(mem_filter.mp hx).1⟩),mem_filter.mpr ⟨hx,rfl⟩⟩)
    have sum := sum_cap R (fun r => (S r).card) (X.card/d) (by
      intro r hr
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hr
      apply (Nat.le_div_iff_mul_le dp).mpr
      rw [Nat.mul_comm]
      exact radial_neighbours sQ ((filter_subset ..).trans (filter_subset ..)) unit
        (norm_pos_iff.mpr (mem_erase.mp hy).1) (fun x hx => (mem_filter.mp hx).2)
        fail.count k d hk kd dense (by omega) p np off (fun x hx => (mem_filter.mp (mem_filter.mp hx).1).2))
    have h := (card_le_card sub).trans (card_insert_le ..)
    have u := card_biUnion_le (s:=R) (t:=S)
    have z := Nat.mul_le_mul_right (X.card/d) few.le
    change N.card ≤ _
    omega) base
  have room := Nat.mul_div_le X.card d
  change 16*k*j*(X.card/d) ≤ X.card at room
  have scaled := Nat.mul_le_mul_left k cap
  have esc := Nat.mul_le_mul_left k sz
  nlinarith only [dense,scaled,room,big,esc,
    Nat.zero_le (angularThreshold 2 k (j^2)),Nat.zero_le (angularThreshold (enlargedChord k) d (2*d))]


end
end Erdos132
end

section
-- Erdos132.QuadraticLoci
namespace Erdos132
open Finset
noncomputable section
open Classical

private def polynomial (f : Quad) (x y : ℝ) : ℝ := f.atPoint ⟨x,y⟩

/- If a quadratic vanishes along the graph y = s x + t, divide by the
monic linear polynomial in y. Both factors are affine. -/
private theorem graph_cap (S : Finset ℕ) (X Y : ℕ → ℝ) (f : Quad) (s t : ℝ)
    (line : ∀ x, polynomial f x (s*x+t)=0)
    (nonzero : ∃ x y, polynomial f x y≠0)
    (cap : ∀ a b c : ℝ, a ≠ 0 ∨ b ≠ 0 →
      (S.filter (fun i => a*X i+b*Y i+c=0)).card ≤ 2) :
    (S.filter (fun i => polynomial f (X i) (Y i)=0)).card ≤ 4 := by
  let a := f.xy + f.yy*s
  let c := f.y + f.yy*t
  have factor (x y : ℝ) :
      polynomial f x y = ((-s)*x+1*y+(-t))*(a*x+f.yy*y+c) := by
    have onGraph := line x
    dsimp only [polynomial,Quad.atPoint] at onGraph ⊢
    dsimp only [a,c]
    linear_combination onGraph
  let B := S.filter (fun i => (-s)*X i+1*Y i+(-t)=0)
  let C := S.filter (fun i => a*X i+f.yy*Y i+c=0)
  have left : B.card ≤ 2 := cap _ _ _ (Or.inr one_ne_zero)
  have right : C.card ≤ 2 := by
    by_cases linear : a ≠ 0 ∨ f.yy ≠ 0
    · exact cap _ _ _ linear
    push_neg at linear
    obtain ⟨u,v,non⟩ := nonzero
    have nc : c ≠ 0 := by
      intro z
      exact non (by simp [factor,linear.1,linear.2,z])
    simp [C,linear.1,linear.2,nc]
  have sub : S.filter (fun i => polynomial f (X i) (Y i)=0) ⊆ B ∪ C := by
    intro i h
    obtain ⟨iS,zero⟩ := mem_filter.mp h
    rcases mul_eq_zero.mp ((factor _ _).symm.trans zero) with u|v
    · exact mem_union_left _ (mem_filter.mpr ⟨iS,u⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨iS,v⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans (by omega))

theorem line_locus {X} (H : AcuteChain X) (f : Quad) (nonzero : ∃ p, f.atPoint p≠0)
    (line : f.hasLine) : ((range H.ell).filter (fun i => f.atPoint (H.P i)=0)).card ≤ 4 := by
  obtain ⟨o,v,nv,along⟩ := line
  obtain ⟨p,np⟩ := nonzero
  by_cases x : v.re=0
  · have y : v.im ≠ 0 := fun e => nv (Complex.ext (by simpa using x) (by simpa using e))
    let g : Quad := ⟨f.yy,f.xy,f.xx,f.y,f.x,f.k⟩
    have swap (a b : ℝ) : polynomial g a b = polynomial f b a := by
      dsimp [g,polynomial,Quad.atPoint]; ring
    have axis (u : ℝ) : (⟨o.re,u⟩ : ℂ) = o + (((u-o.im)/v.im : ℝ):ℂ)*v := by
      apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,x,div_mul_cancel₀ _ y]
    have h := graph_cap (range H.ell) (fun i => (H.P i).im) (fun i => (H.P i).re) g 0 o.re
      (fun u => by rw [swap,zero_mul,zero_add]; unfold polynomial; rw [axis]; exact along _)
      ⟨p.im,p.re,by rw [swap]; exact np⟩ (by
        intro a b c nz
        simpa only [add_comm (a*_) (b*_)] using H.line_count b a c nz.symm)
    change ((range H.ell).filter fun i => polynomial g (H.P i).im (H.P i).re = 0).card ≤ 4 at h
    simp_rw [swap] at h
    exact h
  · let s := v.im/v.re
    let t := o.im-s*o.re
    have axis (u : ℝ) : (⟨u,s*u+t⟩ : ℂ) = o + (((u-o.re)/v.re : ℝ):ℂ)*v := by
      apply Complex.ext <;> simp [s,t,Complex.mul_re,Complex.mul_im] <;> field_simp [x] <;> ring
    exact graph_cap (range H.ell) (fun i => (H.P i).re) (fun i => (H.P i).im) f s t
      (fun u => by unfold polynomial; rw [axis]; exact along _) ⟨p.re,p.im,np⟩ H.line_count

/- Recover a circle equation using the four axial points and the 3-4-5
point. The axial samples fix the linear and diagonal coefficients. The fifth
sample kills the cross term. -/
theorem circle_locus (f : Quad) (nonzero : ∃ p, f.atPoint p≠0) (circ : f.hasCircle) :
    ∃ o : ℂ, ∃ R : ℝ, 0 < R ∧ ∀ p, f.atPoint p=0 → dist p o=R := by
  obtain ⟨o,R,pos,onCircle⟩ := circ
  let l : Form := ⟨R,0,o.re⟩
  let r : Form := ⟨0,R,o.im⟩
  let g := f.affinePull l r
  have eval (u v : ℝ) : polynomial g u v = f.atPoint (o+(R:ℂ)*(⟨u,v⟩:ℂ)) := by
    unfold polynomial
    rw [show g=f.affinePull l r from rfl, Quad.affinePull_eval]
    congr 1
    apply Complex.ext <;> simp [affinePoint,Form.eval,l,r,Complex.mul_re,Complex.mul_im,add_comm]
  have transport (z : ℂ) : o+(R:ℂ)*((z-o)/(R:ℂ))=z := by
    field_simp [show (R:ℂ)≠0 by exact_mod_cast pos.ne']; ring
  have unit (u v : ℝ) (eq : u^2+v^2=1) : polynomial g u v=0 := by
    rw [eval]
    apply onCircle
    rw [dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos]
    have norm : ‖(⟨u,v⟩ : ℂ)‖=1 := by
      have h := Complex.sq_norm (⟨u,v⟩ : ℂ)
      simp only [Complex.normSq_apply] at h
      nlinarith only [h,eq,norm_nonneg (⟨u,v⟩ : ℂ)]
    rw [norm,mul_one]
  have a := unit 1 0 (by norm_num); have b := unit (-1) 0 (by norm_num)
  have c := unit 0 1 (by norm_num); have d := unit 0 (-1) (by norm_num)
  have e := unit (3/5) (4/5) (by norm_num)
  dsimp only [polynomial,Quad.atPoint] at a b c d e
  have formula (u v : ℝ) : polynomial g u v = g.xx*(u^2+v^2-1) := by
    dsimp only [polynomial,Quad.atPoint]
    have h1 : g.x=0 := by linarith
    have h2 : g.y=0 := by linarith
    have h3 : g.yy=g.xx := by linarith
    have h4 : g.k= -g.xx := by linarith
    have h5 : g.xy=0 := by linarith
    rw [h1,h2,h3,h4,h5]; ring
  have value (z : ℂ) : f.atPoint z =
      g.xx * (((z-o)/(R:ℂ)).re^2+((z-o)/(R:ℂ)).im^2-1) := by
    let u := (z-o)/(R:ℂ)
    calc f.atPoint z = f.atPoint (o+(R:ℂ)*u) := congrArg f.atPoint (transport z).symm
         _ = polynomial g u.re u.im := (eval ..).symm
         _ = _ := formula ..
  obtain ⟨p,np⟩ := nonzero
  have scalar : g.xx≠0 := fun h => np (by rw [value,h,zero_mul])
  refine ⟨o,R,pos,?_⟩
  intro z zero
  have eq := (mul_eq_zero.mp ((value z).symm.trans zero)).resolve_left scalar
  let u := (z-o)/(R:ℂ)
  have h := Complex.sq_norm u
  have one : ‖u‖=1 := by
    change u.re^2+u.im^2-1=0 at eq
    simp only [Complex.normSq_apply] at h
    nlinarith only [h,eq,norm_nonneg u]
  rw [← transport z,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos,one,mul_one]

end
end Erdos132
end

section
-- Erdos132.Centres
namespace Erdos132
open Finset
open scoped Pointwise
noncomputable section
open Classical

private theorem distinct_centres_cost {A B : Finset ℂ} {o p : ℂ} {r t : ℝ}
    {k s C G : ℕ} (room : C*k^3*G^4 < s)
    (pdz : ∀ (X Y : Finset ℂ) (a b : ℂ) (u v : ℝ), a≠b → 0 < u → 0 < v →
      Disjoint X Y → X.card=Y.card → (∀ x ∈ X, dist x a=u) →
      (∀ y ∈ Y, dist y b=v) → X.card^4 ≤ C*(lengths X Y).card^3)
    (left : s ≤ G*A.card) (right : s ≤ G*B.card) (sep : Disjoint A B)
    (pr : 0 < r) (pt : 0 < t) (ra : ∀ x ∈ A, dist x o=r) (rb : ∀ x ∈ B, dist x p=t)
    (palette : (lengths A B).card ≤ k*s) : o=p := by
  by_contra ne
  let n := min A.card B.card
  have need : s ≤ G*n := by
    rcases le_total A.card B.card with h | h
    · simpa only [n,min_eq_left h] using left
    · simpa only [n,min_eq_right h] using right
  obtain ⟨X,xsub,hx⟩ := exists_subset_card_eq (min_le_left A.card B.card)
  obtain ⟨Y,ysub,hy⟩ := exists_subset_card_eq (min_le_right A.card B.card)
  have est := pdz X Y o p r t ne pr pt (sep.mono xsub ysub) (hx.trans hy.symm)
    (fun _ h => ra _ (xsub h)) (fun _ h => rb _ (ysub h))
  have smaller : lengths X Y ⊆ lengths A B := image_subset_image (product_subset_product xsub ysub)
  have upper := est.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left ((card_le_card smaller).trans palette) 3))
  rw [hx] at upper
  have lower := Nat.pow_le_pow_left need 4
  have bound := Nat.mul_le_mul_left (G^4) upper
  have spos : 0 < s := by omega
  have contradiction := Nat.mul_lt_mul_of_pos_right room (pow_pos spos 3)
  dsimp only [n] at lower
  nlinarith only [lower,bound,contradiction]

private theorem circle_nonzero {A : Finset ℂ} {o : ℂ} {r : ℝ}
    (many : 1 < A.card) (onCircle : ∀ p ∈ A, dist p o=r) : 0 < r := by
  by_contra! neg
  have singleton : A ⊆ {o} := by
    intro p hp
    exact mem_singleton.mpr (dist_le_zero.mp ((onCircle p hp).le.trans neg))
  have small := card_le_card singleton
  simp only [card_singleton] at small; omega

theorem assign_circles (V : ℕ → Finset ℂ) (b k s J Q F : ℕ)
    (qeq : Q=(k*J)^2) (posQ : 0 < Q) (posJ : 0 < J) (room : 4096*Q^19*J < s)
    (two : 4*Q^2*J < s) (budget : 100000*F^4 < b)
    (few : 10000*(blockPairs (range b) (fun i j => ¬admissible V k s i j)).card < b^2)
    (dis : ∀ i < b, ∀ j < b, i≠j → Disjoint (V i) (V j))
    (line : ∀ a d : ℂ, a≠d → (((range b).biUnion V).filter (fun x => dist x a=dist x d)).card ≤ 2)
    (I : Finset ℕ) (subI : I ⊆ range b) (dense : b ≤ 2*I.card) (M : Finset Motion) (sizeM : M.card ≤ F)
    (p : ℕ → ℂ) (S : ℕ → Finset Motion)
    (orbit : ∀ i ∈ I, p i ∈ V i ∧ S i ⊆ M ∧ s ≤ J*(S i).card ∧
      Set.InjOn (fun u : Motion => u.act (p i)) (S i) ∧
      (∀ u ∈ S i, u.act (p i) ∈ V i) ∧ Set.InjOn Motion.rot (S i)) :
    ∃ T : Finset ℕ, T ⊆ range b ∧ b ≤ 4*T.card ∧
      ∀ i ∈ T, ∃ A : Finset ℂ, A ⊆ V i ∧ s ≤ (4*Q^2*J)*A.card ∧ ∃ o : ℂ, ∃ r : ℝ,
        0 < r ∧ ∀ x ∈ A, dist x o=r := by
  let motionSet := M⁻¹*M
  let distinct (i j : ℕ) := Set.InjOn (fun g : Motion => dist (p i) (g.act (p j))) motionSet
  let bad := blockPairs (range b) (fun i j => ¬admissible V k s i j)
  let ambiguous := blockPairs I (fun i j => ¬distinct i j)
  let G := blockPairs I (fun i j => admissible V k s i j ∧ distinct i j)
  let T := G.image Prod.fst
  have pin : Set.InjOn p I := by
    intro i hi j hj eq
    by_contra ne
    exact disjoint_left.mp (dis i (mem_range.mp (subI hi)) j (mem_range.mp (subI hj)) ne)
      (eq ▸ (orbit i hi).1) (orbit j hj).1
  have bis (a d : ℂ) (ne : a≠d) : (I.filter fun i => dist (p i) a=dist (p i) d).card ≤ 2 := by
    apply le_trans _ (line a d ne)
    apply card_le_card_of_injOn p
    · intro i hi
      obtain ⟨mem,eq⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,subI mem,(orbit i mem).1⟩,eq⟩
    · exact pin.mono (by intro i h; exact (mem_filter.mp h).1)
  have motionCap : motionSet.card ≤ F^2 := by
    calc _ ≤ (M⁻¹).card*M.card := card_mul_le
         _ ≤ F^2 := by simpa [pow_two] using Nat.mul_le_mul sizeM sizeM
  have nI : I.card ≤ b := by simpa using card_le_card subI
  have collisions : ambiguous.card ≤ F^4*(3*b) := by
    apply (collision_count I p motionSet pin bis).trans
    have sqCap := Nat.pow_le_pow_left motionCap 2
    exact Nat.mul_le_mul (by simpa [←pow_mul] using sqCap) (Nat.mul_le_mul_left 3 nI)
  have cover : I ×ˢ I ⊆ (T ×ˢ I) ∪ (bad ∪ ambiguous) := by
    intro e h
    by_cases good : admissible V k s e.1 e.2
    · by_cases faithful : distinct e.1 e.2
      · have edge : e ∈ G := mem_blockPairs.mpr ⟨h,good,faithful⟩
        exact mem_union_left _ (mem_product.mpr ⟨mem_image_of_mem _ edge,(mem_product.mp h).2⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_blockPairs.mpr ⟨h,faithful⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_blockPairs.mpr
        ⟨product_subset_product subI subI h,good⟩))
  have nT : b ≤ 4*T.card := by
    by_contra! short
    have h := (card_le_card cover).trans (card_union_le ..)
    simp only [card_product] at h
    have extra := card_union_le bad ambiguous
    have use := Nat.mul_le_mul_left I.card (show 4*T.card ≤ b by omega)
    have higher := Nat.mul_le_mul dense dense
    have middle := Nat.mul_le_mul_left I.card dense
    have lower := Nat.mul_le_mul_right I.card (show 4*T.card ≤ 2*I.card by omega)
    change 10000*bad.card < b^2 at few
    have rar := Nat.mul_lt_mul_of_pos_right budget (show 0 < b by omega)
    nlinarith only [h,extra,higher,lower,collisions,few,rar,Nat.zero_le bad.card,Nat.zero_le (F^4*b)]
  have leftOK {e : ℕ×ℕ} (he : e ∈ G) := (mem_product.mp (mem_blockPairs.mp he).1).1
  refine ⟨T,?_,nT,?_⟩
  · intro i hi
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    exact subI (leftOK he)
  · intro i hi
    obtain ⟨⟨i',j⟩,edge,rfl⟩ := mem_image.mp hi
    obtain ⟨vertices,good,faithful⟩ := mem_blockPairs.mp edge
    obtain ⟨iMem,jMem⟩ := mem_product.mp vertices
    obtain ⟨_,sm,ss,inject,images,rots⟩ := orbit i' iMem
    obtain ⟨_,tm,ts,_,imT,_⟩ := orbit j jMem
    have cross := relative_count sm tm _ _ _ _ images imT faithful
    obtain ⟨W,sub,size,o,r,sphere⟩ := small_products (S i') (S j) k J Q s qeq posQ posJ room
      ss ts (cross.trans good.2) rots (p i')
    let A := W.image (fun g : Motion => g.act (p i'))
    have pointCount : A.card = W.card := card_image_of_injOn (inject.mono (by exact_mod_cast sub))
    have inSphere : ∀ x ∈ A, dist x o=r := by
      intro x hx
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hx
      exact sphere g hg
    have more : 1 < A.card := by
      by_contra! one
      rw [pointCount] at one
      have bound := Nat.mul_le_mul_left (4*Q^2*J) one
      omega
    refine ⟨A,?_,pointCount ▸ size,o,r,circle_nonzero more inSphere,inSphere⟩
    intro x hx
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hx
    exact images g (sub hg)

theorem common_centre (V : ℕ → Finset ℂ) (b k s J Q F C : ℕ)
    (qeq : Q=(k*J)^2) (qp : 0 < Q) (jp : 0 < J) (room : 4096*Q^19*J < s)
    (two : 4*Q^2*J < s) (budget : 100000*F^4 < b) (coll : 200*F^2 ≤ b)
    (separate : C*k^3*(4*Q^2*J)^4 < s)
    (pdz : ∀ (X Y : Finset ℂ) (a d : ℂ) (r t : ℝ), a≠d → 0 < r → 0 < t →
      Disjoint X Y → X.card=Y.card → (∀ x ∈ X, dist x a=r) →
      (∀ y ∈ Y, dist y d=t) → X.card^4 ≤ C*(lengths X Y).card^3)
    (few : 10000*(blockPairs (range b) (fun i j => ¬admissible V k s i j)).card < b^2)
    (dis : ∀ i < b, ∀ j < b, i≠j → Disjoint (V i) (V j))
    (line : ∀ a d : ℂ, a≠d → (((range b).biUnion V).filter (fun x => dist x a=dist x d)).card ≤ 2)
    (locus : ∀ f : Quad, (∃ z, f.atPoint z≠0) →
      200*F*((range b).filter (fun i => ∃ x ∈ V i, f.atPoint x=0)).card ≤ b)
    (once : ∀ v : ℂ, v≠0 → ((range b).filter (fun i =>
      ∃ x ∈ V i, ∃ y ∈ V i, x-y=v)).card ≤ 1)
    (anchor : Anchors V b k s J F) :
    ∃ o : ℂ, ∃ U : Finset ℕ, U ⊆ range b ∧ b ≤ 8*U.card ∧
      ∀ i ∈ U, ∃ A : Finset ℂ, A ⊆ V i ∧ s ≤ (4*Q^2*J)*A.card ∧ ∃ r : ℝ,
        0 < r ∧ ∀ x ∈ A, dist x o=r := by
  obtain ⟨I,inI,bigI,M,small,p,S,data⟩ := select_motions V b k s J F (by omega)
    coll few locus once anchor
  obtain ⟨T,inT,bigT,circles⟩ := assign_circles V b k s J Q F qeq qp jp room two budget few
    dis line I inI bigI M small p S data
  choose! A inside enough o r positive radius using circles
  let cls i := T.filter (fun j => o i=o j)
  obtain ⟨a,_,largest⟩ := T.exists_max_image (fun i => (cls i).card)
    (card_pos.mp (by omega : 0 < T.card))
  let equal := blockPairs T (fun i j => o i=o j)
  let bad := blockPairs (range b) (fun i j => ¬admissible V k s i j)
  have insideClass {i j} (hi : i ∈ T) (hj : j ∈ T) (ad : admissible V k s i j) : o i=o j := by
    have sub : lengths (A i) (A j) ⊆ lengths (V i) (V j) :=
      image_subset_image (product_subset_product (inside i hi) (inside j hj))
    have dij := dis i (mem_range.mp (inT hi)) j (mem_range.mp (inT hj)) ad.1
    exact distinct_centres_cost separate pdz (enough i hi) (enough j hj)
      (dij.mono (inside i hi) (inside j hj)) (positive i hi) (positive j hj)
      (radius i hi) (radius j hj) ((card_le_card sub).trans ad.2)
  have cover : T ×ˢ T ⊆ equal ∪ bad := by
    rintro ⟨i,j⟩ h
    obtain ⟨hi,hj⟩ := mem_product.mp h
    by_cases good : admissible V k s i j
    · exact mem_union_left _ (mem_blockPairs.mpr ⟨h,insideClass hi hj good⟩)
    · exact mem_union_right _ (mem_blockPairs.mpr ⟨mem_product.mpr ⟨inT hi,inT hj⟩,good⟩)
  have nequal : equal.card ≤ T.card*(cls a).card := by
    rw [show equal=blockPairs T _ from rfl,rows_count]
    exact sum_cap T _ _ largest
  have bigClass : b ≤ 8*(cls a).card := by
    by_contra! tiny
    have gap := Nat.mul_le_mul_left T.card (show 8*(cls a).card ≤ 4*T.card by omega)
    have sq := Nat.pow_le_pow_left bigT 2
    have count := (card_le_card cover).trans (card_union_le ..)
    rw [card_product] at count
    change 10000*bad.card < b^2 at few
    nlinarith only [gap,sq,count,nequal,few,Nat.zero_le bad.card]
  refine ⟨o a,cls a,(filter_subset ..).trans inT,bigClass,?_⟩
  intro i h
  obtain ⟨hi,eq⟩ := mem_filter.mp h
  exact ⟨A i,inside i hi,enough i hi,r i,positive i hi,by rw [eq]; exact radius i hi⟩

end
end Erdos132
end

section
-- Erdos132.OrderedRadii
namespace Erdos132
open Finset
noncomputable section
open Classical

structure OrderedRadii (P : ℕ → ℂ) (ell n s density : ℕ) where
  L : ℕ
  o : ℂ
  idx : ℕ → ℕ
  R : ℕ → ℝ
  z : ℕ → Circle
  ordered : StrictMonoOn idx (range L : Finset ℕ)
  inside : ∀ i < L, idx i < ell
  polar : ∀ i < L, P (idx i) = o + (R i : ℂ) * (z i : ℂ)
  chain : n ≤ density * L ∧ (changes R L).card * (2*s) ≤ n
  points : (∀ i < L, 0 < R i) ∧ Set.InjOn (fun i => (R i,z i)) (range L : Finset ℕ)

/- Charge each change to a positive increment of the nondecreasing label.
The entire budget telescopes to the final label. -/
private theorem jumps_of_labels (L b : ℕ) (f : ℕ → ℕ) (R : ℕ → ℝ)
    (incr : Monotone f) (last : f L ≤ b)
    (factor : ∀ i < L, ∀ j < L, f i = f j → R i = R j) : (changes R L).card ≤ b := by
  have count : (changes R L).card =
      ∑ i ∈ range L, if i+1 < L ∧ R i ≠ R (i+1) then 1 else 0 := by
    simpa only [changes,Nat.cast_id] using
      (Finset.natCast_card_filter (R:=ℕ) (fun i => i+1 < L ∧ R i ≠ R (i+1)) (range L))
  rw [count]
  apply le_trans _ ((Finset.sum_range_tsub incr L).le.trans ((Nat.sub_le ..).trans last))
  apply sum_le_sum
  intro i hi
  split_ifs with jump
  · have ne : f i ≠ f (i+1) := fun h => jump.2 (factor i (mem_range.mp hi) (i+1) jump.1 h)
    have strict := lt_of_le_of_ne (show f i ≤ f (i+1) from incr (Nat.le_succ i)) ne
    exact Nat.sub_pos_of_lt strict
  · exact Nat.zero_le _

theorem ordered_radii (P : ℕ → ℂ) (ell n s b G C : ℕ) (hs : 0 < s)
    (full : b*(2*s) ≤ ell) (ambient : ell ≤ n) (density : n ≤ C*(b*s))
    (hinj : Set.InjOn P (range ell : Finset ℕ))
    (V : ℕ → Finset ℂ) (within : ∀ i < b, V i ⊆ (block (2*s) i).image P)
    (o : ℂ) (U : Finset ℕ) (sU : U ⊆ range b) (cU : b ≤ 8*U.card)
    (assigned : ∀ i ∈ U, ∃ A : Finset ℂ, A ⊆ V i ∧ s ≤ G*A.card ∧ ∃ r : ℝ,
      0 < r ∧ ∀ x ∈ A, dist x o=r) : Nonempty (OrderedRadii P ell n s (8*C*G)) := by
  choose! A subA size rad positive radial using assigned
  let label (m : ℕ) := m / (2*s)
  let selected := (range ell).filter (fun m => label m ∈ U ∧ dist (P m) o = rad (label m))
  have row (i : ℕ) (hi : i ∈ U) :
      (A i).card ≤ (selected.filter (fun m => label m = i)).card := by
    apply card_le_card_of_surjOn P
    intro x hx
    obtain ⟨m,hm,pm⟩ := mem_image.mp (within i (mem_range.mp (sU hi)) (subA i hi hx))
    have bounds := mem_Ico.mp hm
    have qi : label m = i := Nat.div_eq_of_lt_le bounds.1 bounds.2
    have ml := bounds.2.trans_le ((Nat.mul_le_mul_right (2*s)
      (show i+1 ≤ b from mem_range.mp (sU hi))).trans full)
    have selected_m : m ∈ selected := by
      apply mem_filter.mpr
      exact ⟨mem_range.mpr ml,qi.symm ▸ hi,by rw [qi,pm]; exact radial i hi x hx⟩
    exact ⟨m,mem_filter.mpr ⟨selected_m,qi⟩,pm⟩
  have covers : selected.card = ∑ i ∈ U, (selected.filter (label · = i)).card :=
    card_eq_sum_card_fiberwise fun _ h => (mem_filter.mp h).2.1
  have mass : U.card*s ≤ G*selected.card := by
    rw [covers,mul_sum]
    simpa using sum_le_sum (fun i hi => (size i hi).trans (Nat.mul_le_mul_left G (row i hi)))
  let e := selected.orderEmbOfFin (rfl : selected.card=selected.card)
  let idx (i : ℕ) := if h : i < selected.card then e ⟨i,h⟩ else ell
  have index {i : ℕ} (h : i < selected.card) : idx i ∈ selected := by
    simpa only [idx,dif_pos h,e] using selected.orderEmbOfFin_mem rfl ⟨i,h⟩
  have strict : StrictMonoOn idx (range selected.card : Finset ℕ) := by
    intro i hi j hj ij
    simp only [idx,dif_pos (mem_range.mp hi),dif_pos (mem_range.mp hj)]
    exact e.strictMono (show (⟨i,mem_range.mp hi⟩ : Fin selected.card) < ⟨j,mem_range.mp hj⟩ from ij)
  let rank (i : ℕ) := if i < selected.card then label (idx i) else b
  have bounded {i} (hi : i < selected.card) : label (idx i) < b :=
    mem_range.mp (sU (mem_filter.mp (index hi)).2.1)
  have inc : Monotone rank := by
    intro i j ij
    by_cases hj : j < selected.card
    · have hi := ij.trans_lt hj
      simp only [rank,if_pos hi,if_pos hj]
      exact Nat.div_le_div_right (strict.monotoneOn (mem_range.mpr hi) (mem_range.mpr hj) ij)
    · simp only [rank,if_neg hj]
      split_ifs with hi
      · exact (bounded hi).le
      · exact le_rfl
  let R (i : ℕ) := dist (P (idx i)) o
  let z (i : ℕ) := Circle.exp (Complex.arg (P (idx i)-o))
  have polar (i : ℕ) : P (idx i) = o+(R i:ℂ)*(z i:ℂ) := by
    have identity := Complex.norm_mul_exp_arg_mul_I (P (idx i) - o)
    change P (idx i) = o + (dist (P (idx i)) o : ℂ) * ↑(Circle.exp (Complex.arg (P (idx i)-o)))
    rw [dist_eq_norm]
    exact (eq_add_of_sub_eq' (by simpa using identity.symm))
  have radius {i} (hi : i < selected.card) : R i = rad (label (idx i)) := (mem_filter.mp (index hi)).2.2
  have lim {i} (hi : i < selected.card) := (mem_filter.mp (index hi)).1
  refine ⟨⟨selected.card,o,idx,R,z,strict,(fun _ hi => mem_range.mp (lim hi)),
    (fun i _ => polar i),⟨?_,?_⟩,⟨?_,?_⟩⟩⟩
  · calc n ≤ C*((8*U.card)*s) := density.trans (Nat.mul_le_mul_left C (Nat.mul_le_mul_right s cU))
         _ = 8*C*(U.card*s) := by ring
         _ ≤ 8*C*(G*selected.card) := Nat.mul_le_mul_left _ mass
         _ = _ := by ring
  · apply (Nat.mul_le_mul_right (2*s) (jumps_of_labels _ b rank R inc (by simp [rank]) ?_)).trans
      (full.trans ambient)
    intro i hi j hj h
    rw [radius hi,radius hj]
    exact congrArg rad (by simpa only [rank,if_pos hi,if_pos hj] using h)
  · intro i hi
    rw [radius hi]
    exact positive _ (mem_filter.mp (index hi)).2.1
  · intro i hi j hj eq
    apply strict.injOn hi hj
    apply hinj (lim (mem_range.mp hi)) (lim (mem_range.mp hj))
    rw [polar i,polar j,Prod.mk.inj eq |>.1,Prod.mk.inj eq |>.2]

end
end Erdos132
end

section
-- Erdos132.Section7
namespace Erdos132
open Finset
noncomputable section
open Classical


structure BlockInputs (P : ℕ → ℂ) (ell n s b k J F : ℕ) (V : ℕ → Finset ℂ) : Prop where
  
  full : b*(2*s) ≤ ell
  ambient : ell ≤ n
  density : n ≤ 72*(b*s)
  injective : Set.InjOn P (range ell : Finset ℕ)
  within : ∀ i < b, V i ⊆ (block (2*s) i).image P
  
  few : 10000*(blockPairs (range b) (fun i j => ¬admissible V k s i j)).card < b^2
  
  dis : ∀ i < b, ∀ j < b, i≠j → Disjoint (V i) (V j)
  line : ∀ a d : ℂ, a ≠ d →
    (((range b).biUnion V).filter (fun x => dist x a=dist x d)).card ≤ 2
  
  locus : ∀ f : Quad, (∃ z, f.atPoint z≠0) →
    200*F*((range b).filter (fun i => ∃ x ∈ V i, f.atPoint x=0)).card ≤ b
  
  once : ∀ v : ℂ, v ≠ 0 → ((range b).filter (fun i =>
    ∃ x ∈ V i, ∃ y ∈ V i, x-y=v)).card ≤ 1
  
  anchors : Anchors V b k s J F


theorem section7 {P ell n s b k J F V Q C}
    (H : BlockInputs P ell n s b k J F V)
    (hQ : Q=(k*J)^2) (hq : 0 < Q) (hJ : 0 < J) (large : 4096*Q^19*J < s)
    (two : 4*Q^2*J < s) (budget : 100000*F^4 < b) (budget₂ : 200*F^2 ≤ b)
    (pdzRoom : C*k^3*(4*Q^2*J)^4 < s)
    (pdz : ∀ (X Y : Finset ℂ) (a d : ℂ) (r t : ℝ), a≠d → 0 < r → 0 < t →
      Disjoint X Y → X.card=Y.card → (∀ x ∈ X, dist x a=r) →
      (∀ y ∈ Y, dist y d=t) → X.card^4 ≤ C*(lengths X Y).card^3) :
    Nonempty (OrderedRadii P ell n s (8*72*(4*Q^2*J))) := by
  have lift (o : ℂ) (U : Finset ℕ) (contained : U ⊆ range b) (mass : b ≤ 8*U.card) :=
    ordered_radii P ell n s b (4*Q^2*J) 72 (by omega) H.full H.ambient H.density H.injective
      V H.within o U contained mass
  obtain ⟨o,U,contained,mass,data⟩ := common_centre V b k s J Q F C hQ hq hJ large two
    budget budget₂ pdzRoom pdz H.few H.dis H.line H.locus H.once H.anchors
  exact lift o U contained mass data

end
end Erdos132
end

section
-- Erdos132.RowVariation
namespace Erdos132
open Finset
noncomputable section
open Classical

def distanceRank (X : Finset ℂ) (d : ℝ) := ((distances X).filter (·≤d)).card

theorem rank_mono (X : Finset ℂ) : Monotone (distanceRank X) := by
  intro d e order
  exact card_le_card (fun x hx => mem_filter.mpr
    ⟨(mem_filter.mp hx).1,le_trans (mem_filter.mp hx).2 order⟩)

theorem rank_inj (X : Finset ℂ) : Set.InjOn (distanceRank X) (lengths X X) := by
  apply StrictMonoOn.injOn
  intro d hd e he lt
  obtain ⟨p,hp,eq⟩ := mem_image.mp hd
  have positive : 0 < e := lt_of_le_of_lt (eq ▸ dist_nonneg) lt
  have mem : e ∈ distances X := mem_erase.mpr ⟨positive.ne',he⟩
  apply card_lt_card
  refine (ssubset_iff_of_subset (fun x hx => mem_filter.mpr
    ⟨(mem_filter.mp hx).1,le_trans (mem_filter.mp hx).2 lt.le⟩)).mpr ?_
  exact ⟨e,mem_filter.mpr ⟨mem,le_rfl⟩,fun h => lt.not_ge (mem_filter.mp h).2⟩

structure RankTable (L m : ℕ) where
  atCell : ℕ → ℕ → ℕ
  bound : ∀ i j, atCell i j ≤ m
  symm : ∀ i j, atCell i j=atCell j i
  right : ∀ i j k, i ≤ j → j ≤ k → k < L → atCell i j ≤ atCell i k
  left : ∀ i j k, i ≤ j → j ≤ k → k < L → atCell k j ≤ atCell k i

def AcuteChain.tableOf {X} (H : AcuteChain X) : RankTable H.ell (distances X).card where
  atCell i j := distanceRank X (dist (H.P i) (H.P j))
  bound _ _ := card_filter_le ..
  symm i j := by rw [dist_comm]
  right i j k ij jk lim := by
    rcases lt_or_eq_of_le jk with lt | rfl
    · exact rank_mono _ (H.far_right ij lt lim).le
    · rfl
  left i j k ij jk lim := by
    rcases lt_or_eq_of_le ij with lt | rfl
    · exact rank_mono _ (H.far_left lt jk lim).le
    · rfl

namespace RankTable
variable {L m : ℕ} (H : RankTable L m)

def labels (A B : Finset ℕ) := (A ×ˢ B).image (fun p => H.atCell p.1 p.2)

/- Two separate monotone counters, frozen on opposite sides of the
diagonal. Their difference recovers the rank row up to a constant. -/
private def down (i j : ℕ) := m - H.atCell i (min i j)
private def up (i j : ℕ) := H.atCell i (max i (min (L-1) j))

def step (i j : ℕ) :=
  (H.down i (j+1)-H.down i j) + (H.up i (j+1)-H.up i j)

def weight (p : ℕ×ℕ) := H.step p.1 p.2 + H.step p.2 p.1

private theorem monotones (i : ℕ) (hi : i < L) : Monotone (H.down i) ∧ Monotone (H.up i) := by
  constructor
  · intro a b ab
    exact Nat.sub_le_sub_left (H.left _ _ i (min_le_min_left _ ab) (min_le_left ..) hi) _
  · intro a b ab
    exact H.right i _ _ (le_max_left ..) (max_le_max_left _ (min_le_min_left _ ab))
      (max_lt hi ((min_le_left ..).trans_lt (by omega)))

private theorem interval_increment (g : ℕ → ℕ) (mono : Monotone g) {a b : ℕ} (ab : a ≤ b) :
    (∑ j ∈ Ico a b, (g (j+1)-g j)) = g b-g a := by
  induction b,ab using Nat.le_induction with
  | base => simp
  | succ b ab ih =>
    rw [sum_Ico_succ_top ab,ih]
    have lo := mono ab
    have hi : g b ≤ g (b+1) := mono (Nat.le_succ b)
    omega

private theorem balance {i j : ℕ} (hj : j < L) :
    H.atCell i j + H.down i j + H.atCell i i = m + H.up i j := by
  have clip : min (L-1) j=j := min_eq_right (by omega)
  rcases le_total i j with ij | ji
  · simp only [up,down,clip,min_eq_left ij,max_eq_right ij]
    have h := H.bound i i; omega
  · simp only [up,down,clip,min_eq_right ji,max_eq_left ji]
    have h := H.bound i j; omega

private theorem row_total {i : ℕ} (hi : i < L) :
    ∑ j ∈ range L, H.step i j ≤ 2*m := by
  obtain ⟨downMono,upMono⟩ := H.monotones i hi
  simp only [step,sum_add_distrib,sum_range_tsub downMono,sum_range_tsub upMono]
  unfold down up
  have h := H.bound i (max i (min (L-1) L))
  omega

theorem variation : ∑ p ∈ range L ×ˢ range L, H.weight p ≤ 4*L*m := by
  have rows : (∑ i ∈ range L, ∑ j ∈ range L,H.step i j) ≤ L*(2*m) :=
    by simpa using sum_le_sum (fun i hi => H.row_total (mem_range.mp hi))
  simp only [weight,sum_add_distrib,sum_product]
  rw [sum_comm (f:=fun i j => H.step j i)]
  calc
    _ ≤ L*(2*m) + L*(2*m) := add_le_add rows rows
    _ = _ := by ring

theorem row_range {i a b l u : ℕ} (hi : i < L) (ha : l ≤ a) (hab : a ≤ b) (hb : b < u) (lim : u ≤ L) :
    H.atCell i b ≤ H.atCell i a + ∑ j ∈ Ico l u,H.step i j ∧
    H.atCell i a ≤ H.atCell i b + ∑ j ∈ Ico l u,H.step i j := by
  have small : (∑ j ∈ Ico a b,H.step i j) ≤ ∑ j ∈ Ico l u,H.step i j :=
    sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico ha hb.le) (fun _ _ _ => Nat.zero_le _)
  obtain ⟨downMono,upMono⟩ := H.monotones i hi
  have exactStep : (∑ j ∈ Ico a b,H.step i j) =
      (H.down i b-H.down i a) + (H.up i b-H.up i a) := by
    simp only [step,sum_add_distrib,interval_increment _ downMono hab,interval_increment _ upMono hab]
  rw [exactStep] at small
  have va := H.balance (i:=i) (j:=a) (by omega)
  have vb := H.balance (i:=i) (j:=b) (by omega)
  have d := downMono hab; have e := upMono hab
  omega

end RankTable

theorem rank_labels {X} (H : AcuteChain X) {I J : Finset ℕ} (si : I ⊆ range H.ell)
    (sj : J ⊆ range H.ell) :
    (H.tableOf.labels I J).card=(lengths (I.image H.P) (J.image H.P)).card := by
  let A := lengths (I.image H.P) (J.image H.P)
  have subImage (T : Finset ℕ) (q : T ⊆ range H.ell) : T.image H.P ⊆ X := by
    intro p hp; obtain ⟨k,hk,rfl⟩ := mem_image.mp hp
    exact H.mem _ (mem_range.mp (q hk))
  have sub : A ⊆ lengths X X := image_subset_image
    (product_subset_product (subImage _ si) (subImage _ sj))
  have eq : H.tableOf.labels I J = A.image (distanceRank X) := by
    ext label
    simp only [RankTable.labels,A,lengths,mem_image,mem_product,Prod.exists,AcuteChain.tableOf]
    aesop
  rw [eq,card_image_of_injOn ((rank_inj X).mono sub)]

end
end Erdos132
end

section
-- Erdos132.Corners
namespace Erdos132.RankTable
open Finset
noncomputable section
open Classical

variable {L m : ℕ}

/- Ranks in a rectangle above the diagonal are ordered by reverse inclusion
of the corresponding endpoint intervals. -/
private theorem nested_value (T : RankTable L m) {a x y b : ℕ}
    (ax : a ≤ x) (xy : x ≤ y) (yb : y ≤ b) (h : b < L) : T.atCell x y ≤ T.atCell a b := by
  have up := T.right x y b xy yb h
  have down := T.left a x b ax (xy.trans yb) h
  exact up.trans (by simpa only [T.symm b x,T.symm b a] using down)

/- A row or column in the outer margin can be charged only once. -/
private theorem margin_sum {f : ℕ → ℕ} {w a : ℕ} (Q : Finset ℕ)
    (inside : ∀ t < w, a+t ∈ Q) : (∑ t ∈ range w, f (a+t)) ≤ ∑ i ∈ Q, f i := by
  let J := (range w).image (a+·)
  have sub : J ⊆ Q := by
    intro j hj
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hj
    exact inside _ (mem_range.mp ht)
  have eq : ∑ j ∈ J, f j = ∑ t ∈ range w, f (a+t) :=
    sum_image (fun _ _ _ _ h => Nat.add_left_cancel h)
  exact eq.ge.trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))

private theorem crossing (T : RankTable L m) (w a b : ℕ)
    (apart : a+3*w ≤ b) (lim : b+3*w ≤ L) :
    w*((T.labels (Ico (a+w) (a+2*w)) (Ico (b+w) (b+2*w))).card-1) ≤
      ∑ p ∈ Ico a (a+3*w) ×ˢ Ico b (b+3*w), T.weight p := by
  let A := Ico a (a+3*w)
  let B := Ico b (b+3*w)
  let Z := T.labels (Ico (a+w) (a+2*w)) (Ico (b+w) (b+2*w))
  let h (t : ℕ) := ∑ j ∈ B, T.step (a+t) j
  let v (t : ℕ) := ∑ i ∈ A, T.step (b+t) i
  have slice (t : ℕ) (ht : t ∈ range w) : Z.card-1 ≤ h t + v t := by
    have tw := mem_range.mp ht
    let lo := T.atCell (a+2*w+t) (b+t)
    let hi := T.atCell (a+t) (b+2*w+t)
    have sub : Z ⊆ Icc lo hi := by
      intro r hr
      obtain ⟨⟨x,y⟩,indices,rfl⟩ := mem_image.mp hr
      obtain ⟨hx,hy⟩ := mem_product.mp indices
      obtain ⟨xa,xb⟩ := mem_Ico.mp hx
      obtain ⟨ya,yb⟩ := mem_Ico.mp hy
      apply mem_Icc.mpr
      exact ⟨nested_value T (by omega) (by omega) (by omega) (by omega),
        nested_value T (by omega) (by omega) (by omega) (by omega)⟩
    have size := card_le_card sub
    rw [Nat.card_Icc] at size
    have hor := (T.row_range (i:=a+t) (a:=b+t) (b:=b+2*w+t) (l:=b) (u:=b+3*w)
      (by omega) (by omega) (by omega) (by omega) lim).1
    have ver := (T.row_range (i:=b+t) (a:=a+t) (b:=a+2*w+t) (l:=a) (u:=a+3*w)
      (by omega) (by omega) (by omega) (by omega) (by omega)).2
    rw [T.symm (b+t) (a+t),T.symm (b+t) (a+2*w+t)] at ver
    dsimp only [h,v,hi,lo,A,B] at *
    omega
  have sumSlices := sum_le_sum slice
  simp only [sum_const,card_range,nsmul_eq_mul,sum_add_distrib] at sumSlices
  have horizontal := margin_sum (f:=fun i => ∑ j ∈ B, T.step i j) (w:=w) (a:=a) A
    (fun t ht => mem_Ico.mpr ⟨by omega,by omega⟩)
  have vertical := margin_sum (f:=fun j => ∑ i ∈ A, T.step j i) (w:=w) (a:=b) B
    (fun t ht => mem_Ico.mpr ⟨by omega,by omega⟩)
  apply sumSlices.trans
  have charge := Nat.add_le_add horizontal vertical
  change _ ≤ ∑ p ∈ A ×ˢ B, (T.step p.1 p.2 + T.step p.2 p.1)
  simpa only [sum_add_distrib,sum_product] using
    (charge.trans_eq (congrArg (fun u => (∑ i ∈ A, ∑ j ∈ B,T.step i j) + u) sum_comm))

private theorem margin_eq {i w L : ℕ} (hi : 0 < i) (hw : 0 < w) (bound : (i+2)*w ≤ L) :
    pad L w i = Ico ((i-1)*w) ((i+2)*w) := by
  ext j
  simp only [pad,mem_filter,mem_range,mem_Ico]
  have low : (i-1)*w ≤ j ↔ i-1 ≤ j/w := (Nat.le_div_iff_mul_le hw).symm
  have high : j < (i+2)*w ↔ j/w < i+2 := (Nat.div_lt_iff_lt_mul hw).symm
  omega

private theorem side (T : RankTable L m) {w i j : ℕ} (hw : 0 < w) (hi : 0 < i) (hj : 0 < j)
    (ei : (i+2)*w ≤ L) (ej : (j+2)*w ≤ L) (sep : i+3 ≤ j) :
    w*((T.labels (block w i) (block w j)).card-1) ≤
      ∑ q ∈ pad L w i ×ˢ pad L w j,T.weight q := by
  have span (t : ℕ) (ht : 0 < t) (k : ℕ) : (t-1)*w+(k+1)*w=(t+k)*w := by
    rw [← Nat.add_mul]; congr 1; omega
  have bound : (i-1)*w+3*w ≤ (j-1)*w := by
    rw [span i hi 2]
    exact Nat.mul_le_mul_right _ (by omega)
  have last : (j-1)*w+3*w ≤ L := by simpa only [span j hj 2] using ej
  have cut := crossing T w ((i-1)*w) ((j-1)*w) bound last
  rw [margin_eq hi hw ei,margin_eq hj hw ej]
  have first (t : ℕ) (ht : 0 < t) : (t-1)*w+w=t*w := by
    simpa using span t ht 0
  simpa only [block,first i hi,first j hj,span i hi 1,span i hi 2,span j hj 1,span j hj 2] using cut

theorem corner (T : RankTable L m) {w i j : ℕ} (hw : 0 < w) (hi : 0 < i) (hj : 0 < j)
    (ei : (i+2)*w ≤ L) (ej : (j+2)*w ≤ L) (sep : i+3 ≤ j ∨ j+3 ≤ i) :
    w*((T.labels (block w i) (block w j)).card-1) ≤
      ∑ q ∈ pad L w i ×ˢ pad L w j,T.weight q := by
  rcases sep with fwd|rev
  · exact side T hw hi hj ei ej fwd
  · have transpose (A B : Finset ℕ) : T.labels A B ⊆ T.labels B A := by
      intro r hr
      obtain ⟨⟨x,y⟩,pair,rfl⟩ := mem_image.mp hr
      obtain ⟨hx,hy⟩ := mem_product.mp pair
      exact mem_image.mpr ⟨(y,x),mem_product.mpr ⟨hy,hx⟩,T.symm ..⟩
    have swapped := side T hw hj hi ej ei rev
    apply (Nat.mul_le_mul_left w (Nat.sub_le_sub_right (card_le_card (transpose _ _)) 1)).trans
    apply swapped.trans_eq
    rw [sum_product,sum_product,sum_comm]
    exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => Nat.add_comm ..))

end
end Erdos132.RankTable
end

section
-- Erdos132.BlockGeometry
namespace Erdos132
open Finset
noncomputable section
open Classical

private theorem in_outer_block {s i j : ℕ} (hj : j ∈ block s (2*i)) :
    j ∈ block (2*s) i := by
  obtain ⟨lo,hi⟩ := mem_Ico.mp hj
  exact mem_Ico.mpr ⟨by simpa [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using lo,
    hi.trans_le (by nlinarith only [Nat.zero_le s])⟩

private theorem recover_block {s i j : ℕ} (hj : j ∈ block s (2*i)) : j / (2*s) = i :=
  let h := mem_Ico.mp (in_outer_block hj)
  Nat.div_eq_of_lt_le h.1 h.2

theorem central_within (P : ℕ → ℂ) (s i : ℕ) :
    central P s i ⊆ (block (2*s) i).image P :=
  image_subset_image (fun _ hm => in_outer_block hm)

private theorem index_with_displacement {P : ℕ → ℂ} {s i : ℕ} {v : ℂ}
    (hit : ∃ x ∈ central P s i, ∃ y ∈ central P s i, x-y=v) :
    ∃ a ∈ block s (2*i), ∃ b ∈ block s (2*i), P b - P a = v := by
  obtain ⟨x,hx,y,hy,h⟩ := hit
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
  exact ⟨a,ha,b,hb,h⟩

theorem chord_once {X} (H : AcuteChain X) (s b : ℕ) (full : b*(2*s) ≤ H.ell)
    (v : ℂ) (nz : v≠0) :
    ((range b).filter (fun i => ∃ x ∈ central H.P s i, ∃ y ∈ central H.P s i, x-y=v)).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨gi,vi⟩ := mem_filter.mp hi
  obtain ⟨gj,vj⟩ := mem_filter.mp hj
  obtain ⟨a,ha,c,hc,eqi⟩ := index_with_displacement vi
  obtain ⟨d,hd,e,he,eqj⟩ := index_with_displacement vj
  have ne : a ≠ c := by rintro rfl; simp_all
  have pair := RarePlane.chord_unique H.reMono
    (fun _ _ _ _ _ last ij jk => H.turn _ _ _ ij jk (mem_range.mp last))
    (central_inside (mem_range.mp gi) full ha) (central_inside (mem_range.mp gi) full hc)
    (central_inside (mem_range.mp gj) full hd) (central_inside (mem_range.mp gj) full he)
    ne (eqi.trans eqj.symm)
  exact (recover_block ha).symm.trans ((congrArg (fun k => k/(2*s)) pair.1).trans (recover_block hd))

theorem central_indices {X} (H : AcuteChain X) (s b : ℕ) (full : b*(2*s) ≤ H.ell)
    (p : ℂ → Prop) :
    (((range b).biUnion (central H.P s)).filter p).card ≤
      ((range H.ell).filter (fun i => p (H.P i))).card := by
  apply card_le_card_of_surjOn H.P
  intro x hx
  obtain ⟨hx,px⟩ := mem_filter.mp hx
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  exact ⟨j,mem_filter.mpr ⟨central_inside (mem_range.mp hi) full hj,px⟩,rfl⟩

theorem central_bisector {X} (H : AcuteChain X) (s b : ℕ) (full : b*(2*s) ≤ H.ell)
    (a d : ℂ) (diff : a≠d) :
    (((range b).biUnion (central H.P s)).filter (fun x => dist x a=dist x d)).card ≤ 2 := by
  let A := a.re-d.re
  let B := a.im-d.im
  let C := (d.re^2+d.im^2-a.re^2-a.im^2)/2
  have nonzero : A ≠ 0 ∨ B ≠ 0 := by
    by_contra! h
    exact diff (Complex.ext (sub_eq_zero.mp h.1) (sub_eq_zero.mp h.2))
  apply (central_indices H s b full _).trans
  apply le_trans _ (H.line_count A B C nonzero)
  apply card_le_card
  intro i hi
  obtain ⟨mem,equal⟩ := mem_filter.mp hi
  have squares : euclidSq (H.P i) a = euclidSq (H.P i) d := by rw [euclidSq_eq,euclidSq_eq,equal]
  refine mem_filter.mpr ⟨mem,?_⟩
  dsimp [A,B,C]
  unfold euclidSq at squares
  linear_combination -squares/2

theorem hit_indices {X} (H : AcuteChain X) (s b : ℕ) (full : b*(2*s) ≤ H.ell) (f : Quad) :
    ((range b).filter (fun i => ∃ x ∈ central H.P s i, f.atPoint x=0)).card ≤
      ((range H.ell).filter (fun i => f.atPoint (H.P i)=0)).card := by
  apply card_le_card_of_surjOn (fun t : ℕ => t/(2*s))
  intro i hi
  obtain ⟨mem,x,hx,zero⟩ := mem_filter.mp hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  exact ⟨j,mem_filter.mpr ⟨central_inside (mem_range.mp mem) full hj,zero⟩,recover_block hj⟩

end
end Erdos132
end

section
-- Erdos132.EarlyBudget
namespace Erdos132
open Finset
noncomputable section
open Classical

/- Width-s windows have even-numbered centres. Each one-dimensional index
therefore belongs to at most two padded samples. -/
private theorem window_cover (L s : ℕ) (I : Finset (ℕ×ℕ)) (cost : ℕ×ℕ → ℕ) :
    (∑ e ∈ I, ∑ p ∈ pad L s (2*e.1) ×ˢ pad L s (2*e.2), cost p) ≤
      4*∑ p ∈ range L ×ˢ range L, cost p := by
  apply weighted_cover I (range L ×ˢ range L) _ cost 4
  · exact fun _ _ => product_subset_product (filter_subset ..) (filter_subset ..)
  · intro p _
    let span (n : ℕ) := Icc ((n/s)/2) ((n/s)/2+1)
    have width (n : ℕ) : (span n).card = 2 := by simp only [span,Nat.card_Icc]; omega
    have hit {n j : ℕ} (h : n ∈ pad L s (2*j)) : j ∈ span n := by
      obtain ⟨_,lower,upper⟩ := mem_filter.mp h
      apply mem_Icc.mpr
      omega
    have cover : (I.filter fun e => p ∈ pad L s (2*e.1) ×ˢ pad L s (2*e.2)) ⊆
        span p.1 ×ˢ span p.2 := by
      intro e he
      rcases mem_product.mp (mem_filter.mp he).2 with ⟨a,b⟩
      exact mem_product.mpr ⟨hit a,hit b⟩
    have charge : (I.filter fun e => p ∈ pad L s (2*e.1) ×ˢ pad L s (2*e.2)).card ≤ 4 :=
      (card_le_card cover).trans (by simp [width])
    convert charge using 2; ext; simp

private theorem edge_strip (b : ℕ) (S : Finset (ℕ×ℕ))
    (inGrid : S ⊆ range b ×ˢ range b)
    (strip : ∀ p ∈ S, p.1=0 ∨ p.2=0 ∨ (p.1 ≤ p.2+1 ∧ p.2 ≤ p.1+1)) :
    S.card ≤ 5*b := by
  let band := blockPairs (range b) fun i j => i ≤ j+1 ∧ j ≤ i+1
  let axis := ({0}:Finset ℕ) ×ˢ range b ∪ range b ×ˢ ({0}:Finset ℕ)
  have cover : S ⊆ band ∪ axis := by
    intro p hp
    obtain ⟨a,c⟩ := mem_product.mp (inGrid hp)
    rcases strip p hp with l | r | t
    · exact mem_union_right _ (mem_union_left _ (mem_product.mpr ⟨mem_singleton.mpr l,c⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_product.mpr ⟨a,mem_singleton.mpr r⟩))
    · exact mem_union_left _ (mem_blockPairs.mpr ⟨inGrid hp,t⟩)
  have bandCap : band.card ≤ b*3 := by
    rw [show band=blockPairs (range b) _ from rfl,rows_count]
    apply le_trans _ (by simp : (range b).card*3 ≤ b*3)
    apply sum_cap
    intro i _
    have bound : (Icc (i-1) (i+1)).card ≤ 3 := by rw [Nat.card_Icc]; omega
    apply le_trans (card_le_card ?_) bound
    intro j h
    obtain ⟨_,l,r⟩ := (@Finset.mem_filter ℕ (fun j => i ≤ j+1 ∧ j ≤ i+1)
      (fun _ => Classical.propDecidable _) (range b) j).mp h
    exact mem_Icc.mpr ⟨by omega,r⟩
  have axisCap : axis.card ≤ b+b := by
    simpa [axis] using (card_union_le (({0}:Finset ℕ) ×ˢ range b) (range b ×ˢ ({0}:Finset ℕ)))
  have pairCap := (card_le_card cover).trans (card_union_le ..)
  omega

theorem early_budget_of_density {X} (H : AcuteChain X) (s b k D : ℕ)
    (hs : 0 < s) (hb : 100000 < b) (scale : 720000*D^2 ≤ k) (hk : 0 < k)
    (full : b*(2*s) ≤ H.ell) (lengthCap : H.ell ≤ D*(b*s))
    (rankCap : (distances X).card ≤ D*(b*s)) :
    10000*(blockPairs (range b) (fun i j => ¬admissible (central H.P s) k s i j)).card < b^2 := by
  let bad := blockPairs (range b) fun i j => ¬admissible (central H.P s) k s i j
  let mid (p : ℕ×ℕ) := 0 < p.1 ∧ 0 < p.2 ∧ (p.1+2 ≤ p.2 ∨ p.2+2 ≤ p.1)
  let I := bad.filter mid
  have grid : bad ⊆ range b ×ˢ range b := fun _ h => (mem_blockPairs.mp h).1
  have fringe : (bad \ I).card ≤ 5*b := by
    apply edge_strip b _ (sdiff_subset.trans grid)
    intro p hp
    have nm : ¬mid p := fun h => (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,h⟩)
    dsimp only [mid] at nm
    omega
  let W (p : ℕ×ℕ) := ∑ x ∈ pad H.ell s (2*p.1) ×ˢ pad H.ell s (2*p.2), H.tableOf.weight x
  have fits {i : ℕ} (hi : i ∈ range b) : (2*i+2)*s ≤ H.ell := by
    have h := mem_range.mp hi
    have c := Nat.mul_le_mul_right s (show 2*i+2 ≤ 2*b by omega)
    nlinarith only [full,c]
  have chargePair (p : ℕ×ℕ) (hp : p ∈ I) : s*(k*s) ≤ W p := by
    obtain ⟨badPair,wind⟩ := mem_filter.mp hp
    obtain ⟨ab,ng⟩ := mem_blockPairs.mp badPair
    obtain ⟨a,b'⟩ := mem_product.mp ab
    obtain ⟨left,right,far⟩ := wind
    have n : k*s < (lengths (central H.P s p.1) (central H.P s p.2)).card :=
      Nat.lt_of_not_ge (fun lim => ng ⟨by omega,lim⟩)
    have dim := rank_labels H (central_inside (mem_range.mp a) full) (central_inside (mem_range.mp b') full)
    change (H.tableOf.labels (block s (2*p.1)) (block s (2*p.2))).card =
      (lengths (central H.P s p.1) (central H.P s p.2)).card at dim
    have charge := H.tableOf.corner hs (by omega : 0 < 2*p.1) (by omega : 0 < 2*p.2)
      (fits a) (fits b') (by omega)
    rw [dim] at charge
    exact (Nat.mul_le_mul_left s (by omega)).trans charge
  have gross := (sum_floor I W _ chargePair).trans (window_cover H.ell s I H.tableOf.weight)
  have budget := Nat.mul_le_mul lengthCap rankCap
  have variance := H.tableOf.variation
  have count : I.card*k*s^2 ≤ 16*(D*(b*s))^2 := by nlinarith only [gross,budget,variance]
  have small : 20000*I.card ≤ b^2 := by
    apply Nat.le_of_mul_le_mul_right (c:=k*s^2) _ (by positivity)
    have room := Nat.mul_le_mul_right ((b*s)^2) scale
    nlinarith only [Nat.mul_le_mul_left 20000 count,room,Nat.zero_le (D^2*(b*s)^2)]
  have split := card_sdiff_add_card_eq_card (show I ⊆ bad from filter_subset ..)
  change 10000*bad.card < b^2
  nlinarith only [split,fringe,small,Nat.mul_lt_mul_of_pos_right hb (show 0 < b by omega)]

end
end Erdos132
end

section
-- Erdos132.Section6
namespace Erdos132
open Finset
noncomputable section
open Classical

/- Cauchy–Schwarz on the number of observers that see each label. -/
private theorem popular_observer {α β : Type*} [DecidableEq β]
    (B : Finset α) (V : Finset β) (F : α → Finset β) {s k J : ℕ}
    (pop : B.card=s) (nonzero : 0 < s) (room : 2*J^2 < s) (large : k+1 ≤ J)
    (labels : V.card ≤ k*s) (sub : ∀ p ∈ B, F p ⊆ V) (uniform : ∀ p ∈ B, (F p).card=s) :
    ∃ p ∈ B, s ≤ J*(B.filter fun q => 3 ≤ (F p ∩ F q).card).card := by
  let N p := B.filter fun q => 3 ≤ (F p ∩ F q).card
  obtain ⟨p,hp,maximum⟩ := B.exists_max_image (fun p => (N p).card)
    (card_pos.mp (pop.trans_gt nonzero))
  let d := (N p).card
  let hit (a : α) (t : β) : ℕ := if t ∈ F a then 1 else 0
  let deg (t : β) := ∑ a ∈ B, hit a t
  have mass : ∑ t ∈ V, deg t = s*s := by
    unfold deg
    rw [sum_comm]
    have row (a) (ha : a ∈ B) : ∑ t ∈ V, hit a t = s := by
      simpa [hit,←card_eq_sum_ones,←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (sub a ha)] using uniform a ha
    simpa [pop] using sum_congr rfl row
  have inter (a b : α) (ha : a ∈ B) :
      ∑ t ∈ V, hit a t * hit b t = (F a ∩ F b).card := by
    have indicator (t : β) : hit a t*hit b t = if t ∈ F a ∩ F b then 1 else 0 := by
      by_cases x : t ∈ F a <;> by_cases y : t ∈ F b <;> simp [hit,x,y]
    simp only [indicator,sum_boole,filter_mem_eq_inter,inter_eq_right.mpr (inter_subset_left.trans (sub a ha)),Nat.cast_id]
  have energy : (∑ t ∈ V, deg t ^ 2) = ∑ a ∈ B, ∑ b ∈ B, (F a ∩ F b).card := by
    simp only [deg,pow_two,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro a ha
    rw [sum_comm]
    exact sum_congr rfl (fun b _ => by simpa only [Nat.mul_comm] using inter a b ha)
  have each (a) (ha : a ∈ B) : (∑ b ∈ B, (F a ∩ F b).card) ≤ s*(2+d) := by
    have upper (b) (_ : b ∈ B) : (F a ∩ F b).card ≤ 2 + (if 3 ≤ (F a ∩ F b).card then s else 0) := by
      have h := (card_le_card (inter_subset_left : F a ∩ F b ⊆ F a)).trans_eq (uniform a ha)
      split <;> omega
    have h := sum_le_sum upper
    have eq : (∑ b ∈ B, if 3 ≤ (F a ∩ F b).card then s else 0) = (N a).card*s := by
      rw [←sum_filter]; simp [N]
    rw [sum_add_distrib,eq] at h
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,pop] at h
    have cap := Nat.mul_le_mul_right s (maximum a ha)
    change (N a).card*s ≤ d*s at cap
    nlinarith only [cap,h]
  have cs := sq_sum_le_card_mul_sum_sq (s:=V) (f:=deg)
  rw [mass,energy] at cs
  have total := Nat.mul_le_mul labels (sum_cap B _ _ each)
  rw [pop] at total
  have reduced : s ≤ k*(2+d) := by
    apply Nat.le_of_mul_le_mul_right (c:=s^3) _ (by positivity)
    nlinarith only [cs,total]
  refine ⟨p,hp,?_⟩
  change s ≤ J*d
  by_contra! bad
  have kd := Nat.mul_le_mul_right d large
  have dsmall : d < 2*k := by nlinarith only [kd,reduced,bad]
  have h := Nat.mul_le_mul_left k dsmall.le
  have h' := Nat.mul_le_mul large large
  nlinarith only [h,h',room,reduced,Nat.zero_le k]

theorem section6 {V b s k J F} (H : OrderedSamples V b s) (hs : 0 < s) (slots : 2*s^6 ≤ F)
    (buffer : k+1 ≤ J) (big : 2*J^2 < s) : Anchors V b k s J F := by
  intro i hi
  obtain ⟨M,Z,nM,nZ,proper,_,rule⟩ := lists H hs i hi
  refine ⟨M,Z,nM.trans slots,nZ.trans slots,proper,?_⟩
  intro j hj good clean
  let P := pins (V i)
  have size (p) (hp : p ∈ V j) : (P p).card = s := by
    have inj := (H.order i hi j hj good.1).elim (fun h => (h p hp).injective) (fun h => (h p hp).injective)
    simp [P,pin_enum (H.values i hi),card_image_of_injective _ inj]
  have sub (p) (hp : p ∈ V j) : P p ⊆ lengths (V i) (V j) := by
    rintro t ht
    obtain ⟨u,hu,eq⟩ := mem_image.mp ht
    exact mem_image.mpr ⟨(u,p),mem_product.mpr ⟨hu,hp⟩,(dist_comm u p).trans eq⟩
  obtain ⟨p,hp,degree⟩ := popular_observer _ _ _ (H.card j hj) hs big buffer good.2 sub size
  let N := (V j).filter fun q => 3 ≤ (P p ∩ P q).card
  have witness (q : ↥N) := rule j hj good.1 p hp q.val (mem_filter.mp q.property).1
    (mem_filter.mp q.property).2 (fun f hf => clean f hf p hp)
  choose g listed acts using witness
  let S := univ.image g
  have split : Function.Injective g := fun a b eq => Subtype.ext <|
    (acts a).symm.trans ((congrArg (fun m : Motion => m.act p) eq).trans (acts b))
  have sz : S.card=N.card := by simp [S,card_image_of_injective _ split]
  refine ⟨p,hp,S,?_,sz ▸ degree,?_,?_⟩
  · intro m hm
    obtain ⟨a,_,rfl⟩ := mem_image.mp hm
    exact listed a
  · intro m hm n hn eq
    obtain ⟨a,_,rfl⟩ := mem_image.mp hm
    obtain ⟨b',_,rfl⟩ := mem_image.mp hn
    exact congrArg g (Subtype.ext ((acts a).symm.trans (eq.trans (acts b'))))
  · intro m hm
    obtain ⟨a,_,rfl⟩ := mem_image.mp hm
    rw [acts]
    exact (mem_filter.mp a.property).1

end
end Erdos132
end

section
-- Erdos132.Section3
namespace Erdos132
open Finset
open scoped ComplexConjugate
noncomputable section
open Classical

theorem block_inputs_of_density {X} (H : AcuteChain X) {s b k J F n D : ℕ}
    (hs : 0 < s) (hb : 100000 < b) (scale : 720000*D^2 ≤ k) (hk : 0 < k)
    (slots : 2*s^6 ≤ F) (rows : k+1 ≤ J) (big : 2*J^2 < s) (fit : b*(2*s) ≤ H.ell)
    (ambient : H.ell ≤ n) (density : n ≤ 72*(b*s))
    (len : H.ell ≤ D*(b*s)) (count : (distances X).card ≤ D*(b*s))
    (locus : ∀ f : Quad, (∃ z, f.atPoint z≠0) →
      200*F*((range H.ell).filter (fun i => f.atPoint (H.P i)=0)).card ≤ b) :
    BlockInputs H.P H.ell n s b k J F (central H.P s) where
  full := fit
  ambient := ambient
  density := density
  injective := H.injective
  few := early_budget_of_density H _ _ _ _ hs hb scale hk fit len count
  within i _ := central_within H.P s i
  dis _ hi _ hj := central_disjoint H hi hj fit
  line := central_bisector H s b fit
  locus f ne := (Nat.mul_le_mul_left _ (hit_indices H s b fit f)).trans (locus f ne)
  once := chord_once H s b fit
  anchors := section6 (sample_order H s b fit).some hs slots rows big

theorem sq_polar (o : ℂ) (a b : ℝ) (_ : 0 < a) (_ : 0 < b) (z w : Circle) :
    sqDist (o+(a:ℂ)*(z:ℂ)) (o+(b:ℂ)*(w:ℂ))=table a b (z/w) := by
  have hz := Circle.normSq_coe z
  have hw := Circle.normSq_coe w
  simp only [Complex.normSq_apply] at hz hw
  simp only [sqDist,dist_eq_norm,add_sub_add_left_eq_sub,Complex.sq_norm,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    table,div_eq_mul_inv,Circle.coe_mul,Circle.coe_inv_eq_conj,Complex.conj_re,Complex.conj_im]
  linear_combination a^2*hz + b^2*hw

theorem polar_budget {X} (H : AcuteChain X) {n s density} (Y : OrderedRadii H.P H.ell n s density) :
    ∃ weight : ℕ × ℕ → ℕ, (∑ p ∈ range Y.L ×ˢ range Y.L, weight p) ≤ 4*Y.L*(distances X).card ∧
      ∀ w i j, 0 < w → 0 < i → 0 < j → (i+2)*w ≤ Y.L → (j+2)*w ≤ Y.L → (i+3 ≤ j ∨ j+3 ≤ i) →
      w*((palette Y.R Y.z (block w i) (block w j)).card-1) ≤
        ∑ p ∈ pad Y.L w i ×ˢ pad Y.L w j,weight p := by
  let T := H.subseq Y.idx Y.ordered Y.inside
  let gap (q : ℕ×ℕ) := dist (T.P q.1) (T.P q.2)
  have compare (A B : Finset ℕ) (hA : A ⊆ range Y.L) (hB : B ⊆ range Y.L) :
      (palette Y.R Y.z A B).card ≤ (T.tableOf.labels A B).card := by
    have squared : palette Y.R Y.z A B = ((A ×ˢ B).image gap).image (fun d => d^2) := by
      rw [image_image]
      apply image_congr
      intro q hq
      obtain ⟨qa,qb⟩ := mem_product.mp hq
      have ia := mem_range.mp (hA qa)
      have ib := mem_range.mp (hB qb)
      change _ = sqDist (H.P (Y.idx q.1)) (H.P (Y.idx q.2))
      rw [Y.polar q.1 ia,Y.polar q.2 ib,sq_polar _ _ _ (Y.points.1 _ ia) (Y.points.1 _ ib)]
    have pairs : (A ×ˢ B).image gap = lengths (A.image T.P) (B.image T.P) := by
      ext d
      simp only [lengths,gap,mem_image,mem_product,Prod.exists]
      aesop
    rw [squared,rank_labels T hA hB,←pairs]
    exact card_image_le
  refine ⟨T.tableOf.weight,T.tableOf.variation,?_⟩
  intro w i j pos left right endI endJ sep
  have fits {k} (bound : (k+2)*w ≤ Y.L) : block w k ⊆ range Y.L :=
    block_in ((Nat.mul_le_mul_right w (Nat.le_succ _)).trans bound)
  exact (Nat.mul_le_mul_left w (Nat.sub_le_sub_right (compare _ _ (fits endI) (fits endJ)) 1)).trans
    (T.tableOf.corner pos left right endI endJ sep)

end
end Erdos132
end

section
-- Erdos132.Section4
namespace Erdos132
open Finset
noncomputable section
open Classical

theorem circle_occupancy_from_normalized (k b N : ℕ)
    (normalized : ∀ Y : Finset ℂ, BoundedFailureCounts Y b → N ≤ Y.card →
      (1:ℂ) ∈ unitRim Y → k*(unitRim Y).card ≤ Y.card)
    (X : Finset ℂ) (fail : BoundedFailureCounts X b) (big : N ≤ X.card) (o : ℂ) (R : ℝ) (pos : 0 < R) :
    k*(X.filter (fun p => dist p o=R)).card ≤ X.card := by
  let A := X.filter (fun p => dist p o=R)
  by_cases empty : A=∅
  · change k*A.card ≤ _; simp [empty]
  obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr empty
  obtain ⟨inX,onR⟩ := mem_filter.mp ha
  let d := a-o
  have size : ‖d‖=R := by simpa only [dist_eq_norm] using onR
  have nz : d≠0 := norm_ne_zero_iff.mp (size.trans_ne pos.ne')
  let f (z : ℂ) := d⁻¹*(z-o)
  have iso : Function.Injective f := fun x y eq => sub_left_injective (mul_left_cancel₀ (inv_ne_zero nz) eq)
  have len (x y : ℂ) : dist (f x) (f y)=R⁻¹*dist x y := by
    simp only [f,dist_eq_norm,←mul_sub,sub_sub_sub_cancel_right,norm_mul,norm_inv,size]
  have sphere (x : ℂ) : ‖f x‖=1 ↔ dist x o=R := by
    rw [show ‖f x‖ = R⁻¹*dist x o by simp [f,norm_mul,dist_eq_norm,size]]
    rw [←div_eq_inv_mul,div_eq_iff pos.ne',one_mul]
  have eq : A.image f=unitRim (X.image f) := by
    ext y
    simp only [A,unitRim,mem_filter,mem_image]
    constructor
    · rintro ⟨x,⟨hx,rad⟩,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,(sphere x).mpr rad⟩
    · rintro ⟨⟨x,hx,rfl⟩,unit⟩
      exact ⟨x,⟨hx,(sphere x).mp unit⟩,rfl⟩
  have one : f a=1 := inv_mul_cancel₀ nz
  have base : (1:ℂ) ∈ unitRim (X.image f) := eq ▸ (one ▸ mem_image_of_mem f ha)
  have transferred := fail.similarity f (R⁻¹^2) iso (fun x y => by simp only [sqDist,len,mul_pow])
  have cardinal := card_image_of_injective X iso
  have count := normalized _ transferred (cardinal ▸ big) base
  rw [←eq,card_image_of_injective A iso,cardinal] at count
  exact count

theorem radial_occupancy_from_circles {k : ℕ} {X : Finset ℂ}
    (circles : ∀ (o : ℂ) (R : ℝ), 0 < R → k*(X.filter (fun p => dist p o=R)).card ≤ X.card)
    {P : ℕ → ℂ} {ell n s density : ℕ} (Y : OrderedRadii P ell n s density)
    (ambient : ∀ i < ell, P i ∈ X) (inj : Set.InjOn P (range ell : Finset ℕ)) (a : ℝ) :
    k*((range Y.L).filter (Y.R · = a)).card ≤ X.card := by
  let I := (range Y.L).filter (Y.R · = a)
  let point i := P (Y.idx i)
  have maps : Set.MapsTo Y.idx (range Y.L : Finset ℕ) (range ell : Finset ℕ) :=
    fun i hi => mem_range.mpr (Y.inside i (mem_range.mp hi))
  have one : Set.InjOn point I :=
    (inj.comp Y.ordered.injOn maps).mono (by intro i hi; exact (mem_filter.mp hi).1)
  by_cases positive : 0 < a
  · have imageIn : Set.MapsTo point I (X.filter fun p => dist p Y.o=a) := by
      intro i hi
      obtain ⟨hi,lab⟩ := mem_filter.mp hi
      have inside := mem_range.mp hi
      refine mem_filter.mpr ⟨ambient _ (Y.inside i inside),?_⟩
      simp only [point,Y.polar i inside,dist_eq_norm,add_sub_cancel_left,norm_mul,
        Complex.norm_real,Real.norm_eq_abs,Circle.norm_coe,mul_one,lab,abs_of_pos positive]
    exact (Nat.mul_le_mul_left k (card_le_card_of_injOn point imageIn one)).trans (circles _ _ positive)
  · have empty : I=∅ := eq_empty_iff_forall_notMem.mpr (fun i hi =>
      positive ((Y.points.1 i (mem_range.mp (mem_filter.mp hi).1)).trans_eq (mem_filter.mp hi).2))
    change k*I.card ≤ X.card
    simp [empty]

end
end Erdos132
end

section
-- Erdos132.FiniteLocus
namespace Erdos132
open Finset
noncomputable section
open Classical

def AcuteNoncircleSparsity : Prop :=
  ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ X : Finset ℂ, N ≤ X.card →
    (distances X).card ≤ X.card → ∀ (H : AcuteChain X) (f : Quad), ¬f.hasLine → ¬f.hasCircle →
    k*((range H.ell).filter (fun i => f.atPoint (H.P i)=0)).card ≤ X.card

theorem finite_circle_occupancy (k b : ℕ) (hk : 0 < k) (X : Finset ℂ)
    (fail : BoundedFailureCounts X b) (big : finiteCircleCutoff k b ≤ X.card) (o : ℂ) (R : ℝ) (pos : 0 < R) :
    k*(X.filter (fun p => dist p o=R)).card ≤ X.card :=
  circle_occupancy_from_normalized k b _ (finite_normalized_occupancy k b hk) X fail big o R pos

theorem finite_locus_from_conic (conic : AcuteNoncircleSparsity) (k b : ℕ) (hk : 0 < k) :
    ∃ N : ℕ, ∀ X : Finset ℂ, N ≤ X.card → BoundedFailureCounts X b → (distances X).card ≤ X.card →
      ∀ (H : AcuteChain X) (f : Quad), (∃ z, f.atPoint z≠0) →
      k*((range H.ell).filter (fun i => f.atPoint (H.P i)=0)).card ≤ X.card := by
  obtain ⟨N,thin⟩ := conic k hk
  refine ⟨N+4*k+finiteCircleCutoff k b,?_⟩
  intro X big fail rank H f nz
  by_cases ln : f.hasLine
  · exact (Nat.mul_le_mul_left k (line_locus H f nz ln)).trans (by omega)
  by_cases cir : f.hasCircle
  · obtain ⟨o,r,hr,eq⟩ := circle_locus f nz cir
    let I := (range H.ell).filter fun i => f.atPoint (H.P i)=0
    have sub : I.card ≤ (X.filter (fun p => dist p o=r)).card := by
      apply card_le_card_of_injOn H.P
      · intro i hi
        obtain ⟨mem,zero⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨H.mem _ (mem_range.mp mem),eq _ zero⟩
      · exact H.injective.mono (show (I : Set ℕ) ⊆ ↑(range H.ell) from filter_subset ..)
    exact (Nat.mul_le_mul_left k sub).trans (finite_circle_occupancy k b hk X fail (by omega) o r hr)
  exact thin X (by omega) rank H f ln cir

end
end Erdos132
end

section
-- Erdos132.ConicSparsity
namespace Erdos132
open Finset
noncomputable section
open Classical

/- Discarding the indices outside a locus preserves the chain order and
orientation. The new index set is a full initial segment. -/
private theorem subchain_on_locus {X} (H : AcuteChain X) (f : Quad) :
    ∃ G : AcuteChain X, G.ell=((range H.ell).filter (fun i => f.atPoint (H.P i)=0)).card ∧
      ∀ i < G.ell, f.atPoint (G.P i)=0 := by
  let I := (range H.ell).filter fun i => f.atPoint (H.P i)=0
  let e := I.orderEmbOfFin (rfl : I.card=I.card)
  let idx (i : ℕ) := if h : i < I.card then e ⟨i,h⟩ else 0
  have belongs i (hi : i < I.card) : idx i ∈ I := by
    rw [show idx i=e ⟨i,hi⟩ from dif_pos hi]; exact I.orderEmbOfFin_mem .. 
  have ord : StrictMonoOn idx (range I.card : Finset ℕ) := by
    intro i hi j hj lt
    have u := mem_range.mp hi; have v := mem_range.mp hj
    simp only [idx,dif_pos u,dif_pos v]
    exact e.strictMono (show (⟨i,u⟩:Fin I.card)<⟨j,v⟩ from lt)
  let G := H.subseq idx ord (fun i hi => mem_range.mp (mem_filter.mp (belongs i hi)).1)
  exact ⟨G,rfl,fun i hi => (mem_filter.mp (belongs i hi)).2⟩

/- A linear number of points of an acute chain on a noncircular conic
would force more than linearly many distinct distances. A fixed cell width
is sufficient here since k is fixed before the ambient size increases. -/
theorem acute_noncircle_sparsity : AcuteNoncircleSparsity := by
  intro k hk
  let s := 24*k
  let limit := 30*k+24*k*s^4
  refine ⟨3*k*limit+3*k+1,?_⟩
  intro X big rank H f ln cir
  obtain ⟨G,size,zero⟩ := subchain_on_locus H f
  rw [←size]
  by_contra! dense
  let n := G.ell/2
  have len : 2*n ≤ G.ell := Nat.mul_div_le _ 2
  have ceil : G.ell ≤ 2*n+1 := by dsimp only [n]; omega
  have np : 0 < n := by
    by_contra! bad
    have one : G.ell ≤ 1 := by omega
    have h := Nat.mul_le_mul_left k one
    omega
  have ambient : X.card < 3*k*n := dense.trans_le ((Nat.mul_le_mul_left k (show G.ell ≤ 3*n by omega)).trans_eq (by ring))
  have hs : 0 < s := by dsimp [s]; positivity
  let E := 4*(n/s+1)+1+4*s^4
  have energy := conic_chain_energy G f ln cir zero n s len hs
  have budget := chain_distance_budget G len rank
  have report : (n*n)^2 ≤ (3*k*n)*(n^2*E) := budget.trans (Nat.mul_le_mul ambient.le energy)
  have simple : n ≤ 3*k*E := by
    apply Nat.le_of_mul_le_mul_right (c:=n^3) _ (pow_pos np _)
    nlinarith only [report]
  have div := Nat.mul_div_le n s
  change 24*k*(n/s) ≤ n at div
  change n ≤ 3*k*(4*(n/s+1)+1+4*s^4) at simple
  have cap : n ≤ limit := by dsimp only [limit]; nlinarith only [simple,div]
  have bound := Nat.mul_le_mul_left (3*k) cap
  omega


end
end Erdos132
end

section
-- Erdos132.AsymptoticTarget
/-! Definitions from the platform's Erdős 132 statement.  The equivalence below
allows the geometric argument to work uniformly over finite point sets. -/


namespace OMA.S_erdos_132

open Filter
open scoped Topology Classical

theorem tendsto_minRareCount_iff_uniform :
    Tendsto (fun n : ℕ => (minRareCount n : ℝ)) atTop atTop ↔
      ∀ k : ℕ, ∃ N : ℕ, ∀ A : Finset (EuclideanSpace ℝ (Fin 2)),
        N ≤ A.card → k ≤ (rareDistances A).card := by
  constructor
  · intro h k
    obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_atTop.1 h (k : ℝ))
    refine ⟨N, fun A hA => ?_⟩
    have hmin : k ≤ minRareCount A.card := by exact_mod_cast hN A.card hA
    exact hmin.trans (Nat.sInf_le ⟨A, rfl, rfl⟩)
  · intro h
    apply tendsto_atTop.2
    intro r
    obtain ⟨k, hr⟩ := exists_nat_ge r
    obtain ⟨N, hN⟩ := h k
    apply eventually_atTop.2
    refine ⟨N, fun n hn => hr.trans ?_⟩
    have hmin : k ≤ minRareCount n := by
      have hex := Infinite.exists_subset_card_eq (EuclideanSpace ℝ (Fin 2)) n
      obtain ⟨A, hA⟩ := hex
      let values : Set ℕ := {v | ∃ S : Finset (EuclideanSpace ℝ (Fin 2)),
        S.card = n ∧ (rareDistances S).card = v}
      have mem : (rareDistances A).card ∈ values := ⟨A, hA, rfl⟩
      change k ≤ sInf values
      apply le_csInf (show values.Nonempty from ⟨_, mem⟩)
      rintro _ ⟨S, hS, rfl⟩
      exact hN S (hS.symm ▸ hn)
    exact_mod_cast hmin

/- Failure of the limit requires counterexamples of arbitrarily large size
with one and the same upper bound on the number of rare distances. -/
theorem not_tendsto_minRareCount_iff :
    ¬ Tendsto (fun n : ℕ => (minRareCount n : ℝ)) atTop atTop ↔
      ∃ k : ℕ, ∀ N : ℕ, ∃ A : Finset (EuclideanSpace ℝ (Fin 2)),
        N ≤ A.card ∧ (rareDistances A).card ≤ k := by
  classical
  rw [tendsto_minRareCount_iff_uniform]
  simp only [not_forall, not_exists, not_le]
  constructor
  · rintro ⟨k, h⟩
    refine ⟨k, fun N => ?_⟩
    obtain ⟨A, hn, hk⟩ := h N
    exact ⟨A, hn, hk.le⟩
  · rintro ⟨k, h⟩
    refine ⟨k + 1, fun N => ?_⟩
    obtain ⟨A, hn, hk⟩ := h N
    exact ⟨A, hn, Nat.lt_succ_of_le hk⟩



end OMA.S_erdos_132
end

section
-- Erdos132.ConvexLayers
/-! The upper-rank and convex layer estimates are adapted from @sanchan,
lefttosolve2/open-math-agents, reductions/erdos-132.R2.lean, Git blob 9a984fca90f74b4d3a5c99afeb3551e62b563722.
Upstream code is licensed under Apache-2.0. -/


namespace OMA.Local132ConvexLayers
open Filter
open scoped Classical Topology
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

lemma dist_sq_coords (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x.ofLp 0 - y.ofLp 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

lemma pt_eq_of_coords {x y : EuclideanSpace ℝ (Fin 2)}
    (h0 : x.ofLp 0 = y.ofLp 0) (h1 : x.ofLp 1 = y.ofLp 1) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma multiplicity_pos {A : Finset (EuclideanSpace ℝ (Fin 2))} {d : ℝ}
    (hd : d ∈ A.offDiag.image (fun p => dist p.1 p.2)) :
    1 ≤ pairMultiplicity A d := by
  obtain ⟨⟨x, y⟩, hxy, hdist⟩ := Finset.mem_image.mp hd
  have hm := Finset.mem_offDiag.mp hxy
  have hyx : (y, x) ∈ A.offDiag :=
    Finset.mem_offDiag.mpr ⟨hm.2.1, hm.1, hm.2.2.symm⟩
  have hdistinct : (x, y) ≠ (y, x) := fun h => hm.2.2 (congrArg Prod.fst h)
  let F := A.offDiag.filter (fun p => dist p.1 p.2 = d)
  have hfirst : (x, y) ∈ F := Finset.mem_filter.mpr ⟨hxy, hdist⟩
  have hsecond : (y, x) ∈ F :=
    Finset.mem_filter.mpr ⟨hyx, (dist_comm y x).trans hdist⟩
  have hcard : 1 < F.card := Finset.one_lt_card.mpr ⟨_, hfirst, _, hsecond, hdistinct⟩
  change 1 ≤ F.card / 2
  omega

lemma dist_pos_of_mem_image {A : Finset (EuclideanSpace ℝ (Fin 2))} {d : ℝ}
    (hd : d ∈ A.offDiag.image (fun p => dist p.1 p.2)) : 0 < d := by
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hd
  exact dist_pos.mpr (Finset.mem_offDiag.mp hxy).2.2

lemma distinct_lt_half_add_rare (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (hA : 2 ≤ A.card) :
    (A.offDiag.image (fun p => dist p.1 p.2)).card < A.card / 2 + (rareDistances A).card := by
  let f : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun p => dist p.1 p.2
  let D := A.offDiag.image f
  let B := D \ rareDistances A
  have hrare : rareDistances A ⊆ D := Finset.filter_subset _ _
  have hheavy (d : ℝ) (hd : d ∈ B) :
      2 * (A.card + 1) ≤ (A.offDiag.filter (fun p => f p = d)).card := by
    have hd' := Finset.mem_sdiff.mp hd
    have hpos := multiplicity_pos hd'.1
    have hlarge : A.card < pairMultiplicity A d := by
      by_contra! hsmall
      exact hd'.2 (Finset.mem_filter.mpr ⟨hd'.1, hpos, hsmall⟩)
    change A.card < (A.offDiag.filter (fun p => f p = d)).card / 2 at hlarge
    omega
  have hpairs : B.card * (2 * (A.card + 1)) ≤ A.card * (A.card - 1) := by
    calc
      B.card * (2 * (A.card + 1)) = ∑ _d ∈ B, 2 * (A.card + 1) := by simp
      _ ≤ ∑ d ∈ B, (A.offDiag.filter (fun p => f p = d)).card :=
        Finset.sum_le_sum fun d hd => hheavy d hd
      _ = (A.offDiag.filter (fun p => f p ∈ B)).card :=
        Finset.sum_card_fiberwise_eq_card_filter _ _ _
      _ ≤ A.offDiag.card := Finset.card_filter_le _ _
      _ = A.card * (A.card - 1) := by
        simp [Finset.offDiag_card, Nat.mul_sub_left_distrib]
  have hB : B.card < A.card / 2 := by
    by_contra! hlarge
    have hwidth : A.card - 1 ≤ B.card * 2 := by omega
    have hlt : A.card * (A.card - 1) < (A.card - 1) * (A.card + 1) := by
      rw [mul_comm (A.card - 1)]
      exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by omega)
    have hle := Nat.mul_le_mul_right (A.card + 1) hwidth
    rw [Nat.mul_assoc] at hle
    exact (not_le_of_gt hlt) (hle.trans hpairs)
  have hsplit : B.card + (rareDistances A).card = D.card :=
    Finset.card_sdiff_add_card_eq_card hrare
  change D.card < A.card / 2 + _
  omega

lemma card_circle_inter_le_two (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (p q : EuclideanSpace ℝ (Fin 2)) (hpq : p ≠ q) (r₁ r₂ : ℝ) :
    (S.filter (fun x => dist x p = r₁ ∧ dist x q = r₂)).card ≤ 2 := by
  by_contra hgt
  have h2lt : 2 < (S.filter (fun x => dist x p = r₁ ∧ dist x q = r₂)).card := by omega
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp h2lt
  have hxp := (Finset.mem_filter.mp hx).2.1
  have hxq := (Finset.mem_filter.mp hx).2.2
  have hyp := (Finset.mem_filter.mp hy).2.1
  have hyq := (Finset.mem_filter.mp hy).2.2
  have hzp := (Finset.mem_filter.mp hz).2.1
  have hzq := (Finset.mem_filter.mp hz).2.2
  have hxp2 : (x.ofLp 0 - p.ofLp 0) ^ 2 + (x.ofLp 1 - p.ofLp 1) ^ 2 = r₁ ^ 2 := by
    rw [← dist_sq_coords, hxp]
  have hxq2 : (x.ofLp 0 - q.ofLp 0) ^ 2 + (x.ofLp 1 - q.ofLp 1) ^ 2 = r₂ ^ 2 := by
    rw [← dist_sq_coords, hxq]
  have hyp2 : (y.ofLp 0 - p.ofLp 0) ^ 2 + (y.ofLp 1 - p.ofLp 1) ^ 2 = r₁ ^ 2 := by
    rw [← dist_sq_coords, hyp]
  have hyq2 : (y.ofLp 0 - q.ofLp 0) ^ 2 + (y.ofLp 1 - q.ofLp 1) ^ 2 = r₂ ^ 2 := by
    rw [← dist_sq_coords, hyq]
  have hzp2 : (z.ofLp 0 - p.ofLp 0) ^ 2 + (z.ofLp 1 - p.ofLp 1) ^ 2 = r₁ ^ 2 := by
    rw [← dist_sq_coords, hzp]
  have hzq2 : (z.ofLp 0 - q.ofLp 0) ^ 2 + (z.ofLp 1 - q.ofLp 1) ^ 2 = r₂ ^ 2 := by
    rw [← dist_sq_coords, hzq]
  set dx := q.ofLp 0 - p.ofLp 0
  set dy := q.ofLp 1 - p.ofLp 1
  set a := y.ofLp 0 - x.ofLp 0
  set b := y.ofLp 1 - x.ofLp 1
  set c := z.ofLp 0 - x.ofLp 0
  set d := z.ofLp 1 - x.ofLp 1
  have hdpq : 0 < dx ^ 2 + dy ^ 2 := by
    have hne : dx ≠ 0 ∨ dy ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hpq (pt_eq_of_coords (by linarith only [h0.1]) (by linarith only [h0.2]))
    rcases hne with h0 | h1 <;> positivity
  have hab : 0 < a ^ 2 + b ^ 2 := by
    have hne : a ≠ 0 ∨ b ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hxy (pt_eq_of_coords (by linarith only [h0.1]) (by linarith only [h0.2]))
    rcases hne with h0 | h1 <;> positivity
  have hcd : 0 < c ^ 2 + d ^ 2 := by
    have hne : c ≠ 0 ∨ d ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hxz (pt_eq_of_coords (by linarith only [h0.1]) (by linarith only [h0.2]))
    rcases hne with h0 | h1 <;> positivity
  have horth1 : dx * a + dy * b = 0 := by
    linear_combination (hyp2 - hxp2 - hyq2 + hxq2) / 2
  have horth2 : dx * c + dy * d = 0 := by
    linear_combination (hzp2 - hxp2 - hzq2 + hxq2) / 2
  have hdet : a * d - b * c = 0 := by
    have h1 : dx * (a * d - b * c) = 0 := by linear_combination d * horth1 - b * horth2
    have h2 : dy * (a * d - b * c) = 0 := by linear_combination -c * horth1 + a * horth2
    have h3 : (dx ^ 2 + dy ^ 2) * (a * d - b * c) = 0 := by linear_combination dx * h1 + dy * h2
    exact (mul_eq_zero.mp h3).resolve_left (ne_of_gt hdpq)
  have hcirc1 : a ^ 2 + b ^ 2 + 2 * (x.ofLp 0 - p.ofLp 0) * a + 2 * (x.ofLp 1 - p.ofLp 1) * b = 0 := by
    linear_combination hyp2 - hxp2
  have hcirc2 : c ^ 2 + d ^ 2 + 2 * (x.ofLp 0 - p.ofLp 0) * c + 2 * (x.ofLp 1 - p.ofLp 1) * d = 0 := by
    linear_combination hzp2 - hxp2
  have heqA : (a - c) * (a * c + b * d) = 0 := by
    linear_combination c * hcirc1 - a * hcirc2 +
      (2 * (x.ofLp 1 - p.ofLp 1) + b + d) * hdet
  have heqB : (b - d) * (a * c + b * d) = 0 := by
    linear_combination d * hcirc1 - b * hcirc2 -
      (2 * (x.ofLp 0 - p.ofLp 0) + a + c) * hdet
  have hdot_sq : (a * c + b * d) ^ 2 = (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
    linear_combination -(a * d - b * c) * hdet
  have hdot_ne : a * c + b * d ≠ 0 := by
    intro h0
    have hpos : 0 < (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := mul_pos hab hcd
    rw [h0, zero_pow (by decide : 2 ≠ 0)] at hdot_sq
    linarith only [hdot_sq, hpos]
  have hac : a = c := sub_eq_zero.mp ((mul_eq_zero.mp heqA).resolve_right hdot_ne)
  have hbd : b = d := sub_eq_zero.mp ((mul_eq_zero.mp heqB).resolve_right hdot_ne)
  exact hyz (pt_eq_of_coords (by linarith only [hac]) (by linarith only [hbd]))

lemma card_sub_two_le_two_mul_sq (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (hA : 2 ≤ A.card) :
    A.card - 2 ≤ 2 * (A.offDiag.image (fun p => dist p.1 p.2)).card ^ 2 := by
  have h1lt : 1 < A.card := by omega
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp h1lt
  let D := A.offDiag.image (fun r => dist r.1 r.2)
  let R := (A.erase p).erase q
  let g : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun x => (dist x p, dist x q)
  have hRcard : R.card = A.card - 2 := by
    have hq' : q ∈ A.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
    rw [Finset.card_erase_of_mem hq', Finset.card_erase_of_mem hp]
    omega
  have hImgSub : R.image g ⊆ D ×ˢ D := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    have hxq : x ≠ q := (Finset.mem_erase.mp hx).1
    have hx' := Finset.mem_erase.mp (Finset.mem_erase.mp hx).2
    have hxp : x ≠ p := hx'.1
    have hxA : x ∈ A := hx'.2
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨(x, p), Finset.mem_offDiag.mpr ⟨hxA, hp, hxp⟩, rfl⟩
    · exact Finset.mem_image.mpr ⟨(x, q), Finset.mem_offDiag.mpr ⟨hxA, hq, hxq⟩, rfl⟩
  have hFiber : ∀ b ∈ R.image g, (R.filter (fun x => g x = b)).card ≤ 2 := by
    intro ⟨r₁, r₂⟩ _
    have hsub : R.filter (fun x => g x = (r₁, r₂)) ⊆
        R.filter (fun x => dist x p = r₁ ∧ dist x q = r₂) := by
      intro x hx
      have hm := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hm.1, Prod.mk.inj hm.2⟩
    exact (Finset.card_le_card hsub).trans (card_circle_inter_le_two R p q hpq r₁ r₂)
  have hstep := Finset.card_le_mul_card_image R 2 hFiber
  have himg : (R.image g).card ≤ D.card ^ 2 := by
    calc (R.image g).card ≤ (D ×ˢ D).card := Finset.card_le_card hImgSub
      _ = D.card * D.card := Finset.card_product D D
      _ = D.card ^ 2 := by ring
  rw [hRcard] at hstep
  exact hstep.trans (Nat.mul_le_mul_left 2 himg)

lemma three_neighbor_gt {v a₁ a₂ a₃ w : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hr : 0 < r) (ha₁ : dist a₁ v = r) (ha₂ : dist a₂ v = r) (ha₃ : dist a₃ v = r)
    (hw : dist w a₂ = r) (hwv : w ≠ v)
    (hdet₁ : (a₂.ofLp 0 - v.ofLp 0) * (a₁.ofLp 1 - v.ofLp 1) -
      (a₂.ofLp 1 - v.ofLp 1) * (a₁.ofLp 0 - v.ofLp 0) < 0)
    (hdet₃ : 0 < (a₂.ofLp 0 - v.ofLp 0) * (a₃.ofLp 1 - v.ofLp 1) -
      (a₂.ofLp 1 - v.ofLp 1) * (a₃.ofLp 0 - v.ofLp 0)) :
    r < dist w a₁ ∨ r < dist w a₃ := by
  set e0 := a₂.ofLp 0 - v.ofLp 0
  set e1 := a₂.ofLp 1 - v.ofLp 1
  set z10 := a₁.ofLp 0 - v.ofLp 0
  set z11 := a₁.ofLp 1 - v.ofLp 1
  set z30 := a₃.ofLp 0 - v.ofLp 0
  set z31 := a₃.ofLp 1 - v.ofLp 1
  set u0 := w.ofLp 0 - a₂.ofLp 0
  set u1 := w.ofLp 1 - a₂.ofLp 1
  have he2 : e0 ^ 2 + e1 ^ 2 = r ^ 2 := by rw [← dist_sq_coords, ha₂]
  have hz12 : z10 ^ 2 + z11 ^ 2 = r ^ 2 := by rw [← dist_sq_coords, ha₁]
  have hz32 : z30 ^ 2 + z31 ^ 2 = r ^ 2 := by rw [← dist_sq_coords, ha₃]
  have hu2 : u0 ^ 2 + u1 ^ 2 = r ^ 2 := by rw [← dist_sq_coords, hw]
  have hwv_pos : 0 < (e0 + u0) ^ 2 + (e1 + u1) ^ 2 := by
    have h : (e0 + u0) ^ 2 + (e1 + u1) ^ 2 = dist w v ^ 2 := by
      rw [dist_sq_coords]; ring
    rw [h]
    exact sq_pos_of_pos (dist_pos.mpr hwv)
  have hru_pos : 0 < r ^ 2 + (e0 * u0 + e1 * u1) := by
    have hexp : (e0 + u0) ^ 2 + (e1 + u1) ^ 2 = 2 * (r ^ 2 + (e0 * u0 + e1 * u1)) := by
      linear_combination he2 + hu2
    linarith only [hwv_pos, hexp]
  have hz1_pos : 0 < r ^ 2 - (e0 * z10 + e1 * z11) := by
    have hexp : (e0 - z10) ^ 2 + (e1 - z11) ^ 2 = 2 * (r ^ 2 - (e0 * z10 + e1 * z11)) := by
      linear_combination he2 + hz12
    have hne : 0 < (e0 - z10) ^ 2 + (e1 - z11) ^ 2 := by
      have h0 : ¬ (e0 = z10 ∧ e1 = z11) := by
        rintro ⟨hx, hy⟩
        have hzero : e0 * z11 - e1 * z10 = 0 := by rw [hx, hy]; ring
        linarith only [hdet₁, hzero]
      by_cases hx : e0 = z10
      · have hy : e1 ≠ z11 := fun h => h0 ⟨hx, h⟩
        have hpos : 0 < (e1 - z11) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hy)
        have hnn : 0 ≤ (e0 - z10) ^ 2 := sq_nonneg _
        linarith only [hpos, hnn]
      · have hpos : 0 < (e0 - z10) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx)
        have hnn : 0 ≤ (e1 - z11) ^ 2 := sq_nonneg _
        linarith only [hpos, hnn]
    linarith only [hne, hexp]
  have hz3_pos : 0 < r ^ 2 - (e0 * z30 + e1 * z31) := by
    have hexp : (e0 - z30) ^ 2 + (e1 - z31) ^ 2 = 2 * (r ^ 2 - (e0 * z30 + e1 * z31)) := by
      linear_combination he2 + hz32
    have hne : 0 < (e0 - z30) ^ 2 + (e1 - z31) ^ 2 := by
      have h0 : ¬ (e0 = z30 ∧ e1 = z31) := by
        rintro ⟨hx, hy⟩
        have hzero : e0 * z31 - e1 * z30 = 0 := by rw [hx, hy]; ring
        linarith only [hdet₃, hzero]
      by_cases hx : e0 = z30
      · have hy : e1 ≠ z31 := fun h => h0 ⟨hx, h⟩
        have hpos : 0 < (e1 - z31) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hy)
        have hnn : 0 ≤ (e0 - z30) ^ 2 := sq_nonneg _
        linarith only [hpos, hnn]
      · have hpos : 0 < (e0 - z30) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx)
        have hnn : 0 ≤ (e1 - z31) ^ 2 := sq_nonneg _
        linarith only [hpos, hnn]
    linarith only [hne, hexp]
  have hid1 : r ^ 2 * (dist w a₁ ^ 2 - r ^ 2) =
      2 * (r ^ 2 + (e0 * u0 + e1 * u1)) * (r ^ 2 - (e0 * z10 + e1 * z11)) -
      2 * (e0 * z11 - e1 * z10) * (e0 * u1 - e1 * u0) := by
    have hdw1 : dist w a₁ ^ 2 = (e0 - z10 + u0) ^ 2 + (e1 - z11 + u1) ^ 2 := by
      rw [dist_sq_coords]; ring
    rw [hdw1]
    linear_combination
      (r ^ 2 + 2 * (z10 * u0 + z11 * u1)) * he2 + r ^ 2 * hz12 + r ^ 2 * hu2
  have hid3 : r ^ 2 * (dist w a₃ ^ 2 - r ^ 2) =
      2 * (r ^ 2 + (e0 * u0 + e1 * u1)) * (r ^ 2 - (e0 * z30 + e1 * z31)) -
      2 * (e0 * z31 - e1 * z30) * (e0 * u1 - e1 * u0) := by
    have hdw3 : dist w a₃ ^ 2 = (e0 - z30 + u0) ^ 2 + (e1 - z31 + u1) ^ 2 := by
      rw [dist_sq_coords]; ring
    rw [hdw3]
    linear_combination
      (r ^ 2 + 2 * (z30 * u0 + z31 * u1)) * he2 + r ^ 2 * hz32 + r ^ 2 * hu2
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  by_cases hsign : 0 ≤ e0 * u1 - e1 * u0
  · left
    have hgt : 0 < r ^ 2 * (dist w a₁ ^ 2 - r ^ 2) := by
      rw [hid1]
      have hterm1 : 0 < 2 * (r ^ 2 + (e0 * u0 + e1 * u1)) * (r ^ 2 - (e0 * z10 + e1 * z11)) := by
        positivity
      have hterm2 : 0 ≤ -(2 * (e0 * z11 - e1 * z10) * (e0 * u1 - e1 * u0)) := by
        nlinarith only [hdet₁, hsign]
      linarith only [hterm1, hterm2]
    have hsq : r ^ 2 < dist w a₁ ^ 2 := by nlinarith only [hr2, hgt]
    nlinarith only [hr, hsq, dist_nonneg (x := w) (y := a₁)]
  · right
    have hgt : 0 < r ^ 2 * (dist w a₃ ^ 2 - r ^ 2) := by
      rw [hid3]
      have hterm1 : 0 < 2 * (r ^ 2 + (e0 * u0 + e1 * u1)) * (r ^ 2 - (e0 * z30 + e1 * z31)) := by
        positivity
      have hterm2 : 0 ≤ -(2 * (e0 * z31 - e1 * z30) * (e0 * u1 - e1 * u0)) := by
        nlinarith only [hdet₃, hsign]
      linarith only [hterm1, hterm2]
    have hsq : r ^ 2 < dist w a₃ ^ 2 := by nlinarith only [hr2, hgt]
    nlinarith only [hr, hsq, dist_nonneg (x := w) (y := a₃)]

lemma det_pos_of_circle_order {c2 s2 c3 s3 R : ℝ}
    (hcs2 : c2 ^ 2 + s2 ^ 2 = R) (hcs3 : c3 ^ 2 + s3 ^ 2 = R)
    (hc3_lt : c3 < c2) (h2pos : 0 < s2) (h3pos : 0 < s3) :
    0 < c2 * s3 - s2 * c3 := by
  by_cases hc2 : 0 ≤ c2
  · by_cases hc3 : 0 ≤ c3
    · have hs_lt : s2 < s3 := by nlinarith
      nlinarith
    · nlinarith
  · have hs_lt : s3 < s2 := by nlinarith
    nlinarith

lemma exists_sandwich_of_three_on_circle {v : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hr : 0 < r) (T : Finset (EuclideanSpace ℝ (Fin 2))) (hT : 3 ≤ T.card)
    (hdist : ∀ a ∈ T, dist a v = r) :
    ∃ a₁ ∈ T, ∃ a₂ ∈ T, ∃ a₃ ∈ T,
      (a₂.ofLp 0 - v.ofLp 0) * (a₁.ofLp 1 - v.ofLp 1) -
        (a₂.ofLp 1 - v.ofLp 1) * (a₁.ofLp 0 - v.ofLp 0) < 0 ∧
      0 < (a₂.ofLp 0 - v.ofLp 0) * (a₃.ofLp 1 - v.ofLp 1) -
        (a₂.ofLp 1 - v.ofLp 1) * (a₃.ofLp 0 - v.ofLp 0) := by
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a₀, ha₀⟩ := hTne
  set e0 := a₀.ofLp 0 - v.ofLp 0
  set e1 := a₀.ofLp 1 - v.ofLp 1
  have he2 : e0 ^ 2 + e1 ^ 2 = r ^ 2 := by rw [← dist_sq_coords, hdist a₀ ha₀]
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hcol : ∀ x ∈ T,
      e0 * (x.ofLp 1 - v.ofLp 1) - e1 * (x.ofLp 0 - v.ofLp 0) = 0 →
      x = a₀ ∨ (x.ofLp 0 - v.ofLp 0 = -e0 ∧ x.ofLp 1 - v.ofLp 1 = -e1) := by
    intro x hx hdet
    have hx2 : (x.ofLp 0 - v.ofLp 0) ^ 2 + (x.ofLp 1 - v.ofLp 1) ^ 2 = r ^ 2 := by
      rw [← dist_sq_coords, hdist x hx]
    set x0 := x.ofLp 0 - v.ofLp 0
    set x1 := x.ofLp 1 - v.ofLp 1
    have hdot2 : (e0 * x0 + e1 * x1) ^ 2 = (r ^ 2) ^ 2 := by
      calc (e0 * x0 + e1 * x1) ^ 2
          = (e0 * x0 + e1 * x1) ^ 2 + (e0 * x1 - e1 * x0) ^ 2 := by rw [hdet]; ring
        _ = (e0 ^ 2 + e1 ^ 2) * (x0 ^ 2 + x1 ^ 2) := by ring
        _ = (r ^ 2) ^ 2 := by rw [he2, hx2]; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdot2 with hpos | hneg
    · left
      have hsq : (x0 - e0) ^ 2 + (x1 - e1) ^ 2 = 0 := by
        linear_combination hx2 + he2 - 2 * hpos
      have h0 : x0 - e0 = 0 := by nlinarith only [hsq]
      have h1 : x1 - e1 = 0 := by nlinarith only [hsq]
      exact pt_eq_of_coords (by linarith only [h0]) (by linarith only [h1])
    · right
      have hsq : (x0 + e0) ^ 2 + (x1 + e1) ^ 2 = 0 := by
        linear_combination hx2 + he2 + 2 * hneg
      have h0 : x0 + e0 = 0 := by nlinarith only [hsq]
      have h1 : x1 + e1 = 0 := by nlinarith only [hsq]
      exact ⟨by linarith only [h0], by linarith only [h1]⟩
  by_cases hant : ∃ b ∈ T, b.ofLp 0 - v.ofLp 0 = -e0 ∧ b.ofLp 1 - v.ofLp 1 = -e1
  · obtain ⟨b, hb, hb0, hb1⟩ := hant
    have hba0 : b ≠ a₀ := by
      intro heq
      have h0 : e0 = -e0 := by rw [← hb0, heq]
      have h1 : e1 = -e1 := by rw [← hb1, heq]
      have he0z : e0 = 0 := by linarith only [h0]
      have he1z : e1 = 0 := by linarith only [h1]
      rw [he0z, he1z] at he2
      nlinarith only [he2, hr2]
    have hrem : ((T.erase a₀).erase b).Nonempty := by
      rw [← Finset.card_pos]
      have hb' : b ∈ T.erase a₀ := Finset.mem_erase.mpr ⟨hba0, hb⟩
      rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha₀]
      omega
    obtain ⟨a₂, ha₂'⟩ := hrem
    have ha₂b : a₂ ≠ b := (Finset.mem_erase.mp ha₂').1
    have ha₂0 : a₂ ≠ a₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp ha₂').2).1
    have ha₂ : a₂ ∈ T := (Finset.mem_erase.mp (Finset.mem_erase.mp ha₂').2).2
    have hne : (a₂.ofLp 0 - v.ofLp 0) * e1 - (a₂.ofLp 1 - v.ofLp 1) * e0 ≠ 0 := by
      intro hz
      rcases hcol a₂ ha₂ (by linarith only [hz]) with rfl | ⟨h0, h1⟩
      · exact ha₂0 rfl
      · exact ha₂b (pt_eq_of_coords (by linarith only [h0, hb0]) (by linarith only [h1, hb1]))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨a₀, ha₀, a₂, ha₂, b, hb, hlt, ?_⟩
      rw [hb0, hb1]; linarith only [hlt]
    · refine ⟨b, hb, a₂, ha₂, a₀, ha₀, ?_, hgt⟩
      rw [hb0, hb1]; linarith only [hgt]
  · push Not at hant
    let T' := T.erase a₀
    have hT'card : 2 ≤ T'.card := by
      rw [Finset.card_erase_of_mem ha₀]; omega
    have hdet_ne : ∀ x ∈ T', e0 * (x.ofLp 1 - v.ofLp 1) - e1 * (x.ofLp 0 - v.ofLp 0) ≠ 0 := by
      intro x hx hz
      have hxm := Finset.mem_erase.mp hx
      rcases hcol x hxm.2 hz with rfl | ⟨h0, h1⟩
      · exact hxm.1 rfl
      · exact hant x hxm.2 h0 h1
    by_cases hboth :
        (∃ a₁ ∈ T', e0 * (a₁.ofLp 1 - v.ofLp 1) - e1 * (a₁.ofLp 0 - v.ofLp 0) < 0) ∧
        (∃ a₃ ∈ T', 0 < e0 * (a₃.ofLp 1 - v.ofLp 1) - e1 * (a₃.ofLp 0 - v.ofLp 0))
    · obtain ⟨⟨a₁, ha₁, h1⟩, ⟨a₃, ha₃, h3⟩⟩ := hboth
      exact ⟨a₁, (Finset.mem_erase.mp ha₁).2, a₀, ha₀, a₃, (Finset.mem_erase.mp ha₃).2, h1, h3⟩
    · have hT'ne : T'.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a₂, ha₂', hmax⟩ := Finset.exists_max_image T'
        (fun x => e0 * (x.ofLp 0 - v.ofLp 0) + e1 * (x.ofLp 1 - v.ofLp 1)) hT'ne
      have hrem : (T'.erase a₂).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem ha₂']; omega
      obtain ⟨a₃, ha₃'⟩ := hrem
      have ha₃2 : a₃ ≠ a₂ := (Finset.mem_erase.mp ha₃').1
      have ha₃T' : a₃ ∈ T' := (Finset.mem_erase.mp ha₃').2
      have ha₂T : a₂ ∈ T := (Finset.mem_erase.mp ha₂').2
      have ha₃T : a₃ ∈ T := (Finset.mem_erase.mp ha₃T').2
      set c2 := e0 * (a₂.ofLp 0 - v.ofLp 0) + e1 * (a₂.ofLp 1 - v.ofLp 1)
      set s2 := e0 * (a₂.ofLp 1 - v.ofLp 1) - e1 * (a₂.ofLp 0 - v.ofLp 0)
      set c3 := e0 * (a₃.ofLp 0 - v.ofLp 0) + e1 * (a₃.ofLp 1 - v.ofLp 1)
      set s3 := e0 * (a₃.ofLp 1 - v.ofLp 1) - e1 * (a₃.ofLp 0 - v.ofLp 0)
      have hc3_le : c3 ≤ c2 := hmax a₃ ha₃T'
      have hcs2 : c2 ^ 2 + s2 ^ 2 = (r ^ 2) ^ 2 := by
        have h2 : (a₂.ofLp 0 - v.ofLp 0) ^ 2 + (a₂.ofLp 1 - v.ofLp 1) ^ 2 = r ^ 2 := by
          rw [← dist_sq_coords, hdist a₂ ha₂T]
        calc c2 ^ 2 + s2 ^ 2
            = (e0 ^ 2 + e1 ^ 2) *
              ((a₂.ofLp 0 - v.ofLp 0) ^ 2 + (a₂.ofLp 1 - v.ofLp 1) ^ 2) := by ring
          _ = (r ^ 2) ^ 2 := by rw [he2, h2]; ring
      have hcs3 : c3 ^ 2 + s3 ^ 2 = (r ^ 2) ^ 2 := by
        have h3 : (a₃.ofLp 0 - v.ofLp 0) ^ 2 + (a₃.ofLp 1 - v.ofLp 1) ^ 2 = r ^ 2 := by
          rw [← dist_sq_coords, hdist a₃ ha₃T]
        calc c3 ^ 2 + s3 ^ 2
            = (e0 ^ 2 + e1 ^ 2) *
              ((a₃.ofLp 0 - v.ofLp 0) ^ 2 + (a₃.ofLp 1 - v.ofLp 1) ^ 2) := by ring
          _ = (r ^ 2) ^ 2 := by rw [he2, h3]; ring
      have hdet23 : r ^ 2 * ((a₂.ofLp 0 - v.ofLp 0) * (a₃.ofLp 1 - v.ofLp 1) -
          (a₂.ofLp 1 - v.ofLp 1) * (a₃.ofLp 0 - v.ofLp 0)) = c2 * s3 - s2 * c3 := by
        rw [← he2]; ring
      have hsame_pos_or_neg : (0 < s2 ∧ 0 < s3) ∨ (s2 < 0 ∧ s3 < 0) := by
        have hs2ne := hdet_ne a₂ ha₂'
        have hs3ne := hdet_ne a₃ ha₃T'
        rcases lt_or_gt_of_ne hs2ne with h2neg | h2pos
        · rcases lt_or_gt_of_ne hs3ne with h3neg | h3pos
          · exact Or.inr ⟨h2neg, h3neg⟩
          · exact False.elim (hboth ⟨⟨a₂, ha₂', h2neg⟩, ⟨a₃, ha₃T', h3pos⟩⟩)
        · rcases lt_or_gt_of_ne hs3ne with h3neg | h3pos
          · exact False.elim (hboth ⟨⟨a₃, ha₃T', h3neg⟩, ⟨a₂, ha₂', h2pos⟩⟩)
          · exact Or.inl ⟨h2pos, h3pos⟩
      have hc3_lt : c3 < c2 := by
        refine lt_of_le_of_ne hc3_le fun heqc => ?_
        have hs_eq : s3 = s2 := by
          have hsq : s3 ^ 2 = s2 ^ 2 := by linear_combination hcs3 - hcs2 - (c3 + c2) * heqc
          rcases hsame_pos_or_neg with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> nlinarith only [hsq, h2, h3]
        have hd0 : e0 * (a₃.ofLp 0 - a₂.ofLp 0) + e1 * (a₃.ofLp 1 - a₂.ofLp 1) = 0 := by
          linear_combination heqc
        have hd1 : e0 * (a₃.ofLp 1 - a₂.ofLp 1) - e1 * (a₃.ofLp 0 - a₂.ofLp 0) = 0 := by
          linear_combination hs_eq
        have hsq0 : r ^ 2 * ((a₃.ofLp 0 - a₂.ofLp 0) ^ 2 + (a₃.ofLp 1 - a₂.ofLp 1) ^ 2) = 0 := by
          calc r ^ 2 * ((a₃.ofLp 0 - a₂.ofLp 0) ^ 2 + (a₃.ofLp 1 - a₂.ofLp 1) ^ 2)
              = (e0 ^ 2 + e1 ^ 2) *
                ((a₃.ofLp 0 - a₂.ofLp 0) ^ 2 + (a₃.ofLp 1 - a₂.ofLp 1) ^ 2) := by rw [he2]
            _ = (e0 * (a₃.ofLp 0 - a₂.ofLp 0) + e1 * (a₃.ofLp 1 - a₂.ofLp 1)) ^ 2 +
                (e0 * (a₃.ofLp 1 - a₂.ofLp 1) - e1 * (a₃.ofLp 0 - a₂.ofLp 0)) ^ 2 := by ring
            _ = 0 := by rw [hd0, hd1]; ring
        have hzero : (a₃.ofLp 0 - a₂.ofLp 0) ^ 2 + (a₃.ofLp 1 - a₂.ofLp 1) ^ 2 = 0 :=
          (mul_eq_zero.mp hsq0).resolve_left (ne_of_gt hr2)
        have h0 : a₃.ofLp 0 - a₂.ofLp 0 = 0 := by nlinarith only [hzero]
        have h1 : a₃.ofLp 1 - a₂.ofLp 1 = 0 := by nlinarith only [hzero]
        exact ha₃2 (pt_eq_of_coords (by linarith only [h0]) (by linarith only [h1]))
      rcases hsame_pos_or_neg with ⟨h2pos, h3pos⟩ | ⟨h2neg, h3neg⟩
      · have hcs_pos : 0 < c2 * s3 - s2 * c3 :=
          det_pos_of_circle_order hcs2 hcs3 hc3_lt h2pos h3pos
        refine ⟨a₀, ha₀, a₂, ha₂T, a₃, ha₃T, ?_, ?_⟩
        · change (a₂.ofLp 0 - v.ofLp 0) * e1 - (a₂.ofLp 1 - v.ofLp 1) * e0 < 0
          linarith only [h2pos]
        · exact pos_of_mul_pos_right (hdet23.symm ▸ hcs_pos) (le_of_lt hr2)
      · have hcs_pos' : 0 < c2 * (-s3) - (-s2) * c3 :=
          det_pos_of_circle_order (R := (r ^ 2) ^ 2)
            (by rw [neg_sq]; exact hcs2) (by rw [neg_sq]; exact hcs3)
            hc3_lt (neg_pos.mpr h2neg) (neg_pos.mpr h3neg)
        have hcs_neg : c2 * s3 - s2 * c3 < 0 := by linarith only [hcs_pos']
        refine ⟨a₃, ha₃T, a₂, ha₂T, a₀, ha₀, ?_, ?_⟩
        · have hneg' : 0 < r ^ 2 * (-((a₂.ofLp 0 - v.ofLp 0) * (a₃.ofLp 1 - v.ofLp 1) -
              (a₂.ofLp 1 - v.ofLp 1) * (a₃.ofLp 0 - v.ofLp 0))) := by
            linarith only [hdet23, hcs_neg]
          have hpos' := pos_of_mul_pos_right hneg' (le_of_lt hr2)
          linarith only [hpos']
        · change 0 < (a₂.ofLp 0 - v.ofLp 0) * e1 - (a₂.ofLp 1 - v.ofLp 1) * e0
          linarith only [h2neg]

lemma deg_le_of_sandwich {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {d : ℝ} (hd : 0 < d) {m : ℕ}
    (hm : ((S.offDiag.image (fun p => dist p.1 p.2)).filter (fun d' => d < d')).card ≤ m)
    {v a₁ a₂ a₃ : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ S) (ha₁ : a₁ ∈ S) (_ha₂ : a₂ ∈ S) (ha₃ : a₃ ∈ S)
    (hd₁ : dist a₁ v = d) (hd₂ : dist a₂ v = d) (hd₃ : dist a₃ v = d)
    (hdet₁ : (a₂.ofLp 0 - v.ofLp 0) * (a₁.ofLp 1 - v.ofLp 1) -
      (a₂.ofLp 1 - v.ofLp 1) * (a₁.ofLp 0 - v.ofLp 0) < 0)
    (hdet₃ : 0 < (a₂.ofLp 0 - v.ofLp 0) * (a₃.ofLp 1 - v.ofLp 1) -
      (a₂.ofLp 1 - v.ofLp 1) * (a₃.ofLp 0 - v.ofLp 0)) :
    (S.filter (fun w => dist a₂ w = d)).card ≤ 4 * m + 1 := by
  let U := (S.offDiag.image (fun p => dist p.1 p.2)).filter (fun d' => d < d')
  have hUm : U.card ≤ m := hm
  let N := (S.filter (fun w => dist a₂ w = d)).erase v
  have ha₂₁ : a₂ ≠ a₁ := by
    intro h; rw [h] at hdet₁; linarith only [hdet₁]
  have ha₂₃ : a₂ ≠ a₃ := by
    intro h; rw [h] at hdet₃; linarith only [hdet₃]
  have hvmem : v ∈ S.filter (fun w => dist a₂ w = d) :=
    Finset.mem_filter.mpr ⟨hv, hd₂⟩
  have hsub : N ⊆ (S.filter (fun w => dist w a₂ = d ∧ dist w a₁ ∈ U)) ∪
      (S.filter (fun w => dist w a₂ = d ∧ dist w a₃ ∈ U)) := by
    intro w hw
    have hwm := Finset.mem_erase.mp hw
    have hwv : w ≠ v := hwm.1
    have hwf := Finset.mem_filter.mp hwm.2
    have hwa₂ : dist w a₂ = d := (dist_comm w a₂).trans hwf.2
    rcases three_neighbor_gt hd hd₁ hd₂ hd₃ hwa₂ hwv hdet₁ hdet₃ with hgt1 | hgt3
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwf.1, hwa₂, ?_⟩)
      have hne1 : w ≠ a₁ := dist_pos.mp (lt_trans hd hgt1)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨(w, a₁), Finset.mem_offDiag.mpr ⟨hwf.1, ha₁, hne1⟩, rfl⟩, hgt1⟩
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwf.1, hwa₂, ?_⟩)
      have hne3 : w ≠ a₃ := dist_pos.mp (lt_trans hd hgt3)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨(w, a₃), Finset.mem_offDiag.mpr ⟨hwf.1, ha₃, hne3⟩, rfl⟩, hgt3⟩
  have hbound : ∀ a ∈ S, a₂ ≠ a →
      (S.filter (fun w => dist w a₂ = d ∧ dist w a ∈ U)).card ≤ 2 * U.card := by
    intro a _ hne
    have hsplit : (S.filter (fun w => dist w a₂ = d ∧ dist w a ∈ U)).card =
        ∑ d' ∈ U, (S.filter (fun w => dist w a₂ = d ∧ dist w a = d')).card := by
      let S₀ := S.filter (fun w => dist w a₂ = d)
      have h1 : S.filter (fun w => dist w a₂ = d ∧ dist w a ∈ U) =
          S₀.filter (fun w => dist w a ∈ U) := by
        ext w; simp [S₀, and_assoc]
      rw [h1, ← Finset.sum_card_fiberwise_eq_card_filter]
      refine Finset.sum_congr rfl fun d' _ => ?_
      congr 1; ext w; simp [S₀, and_assoc]
    rw [hsplit]
    calc ∑ d' ∈ U, (S.filter (fun w => dist w a₂ = d ∧ dist w a = d')).card
        ≤ ∑ _d' ∈ U, 2 := Finset.sum_le_sum fun d' _ =>
          card_circle_inter_le_two S a₂ a hne d d'
      _ = 2 * U.card := by simp [mul_comm]
  have hN : N.card ≤ 4 * U.card := by
    calc N.card
        ≤ ((S.filter (fun w => dist w a₂ = d ∧ dist w a₁ ∈ U)) ∪
            (S.filter (fun w => dist w a₂ = d ∧ dist w a₃ ∈ U))).card :=
          Finset.card_le_card hsub
      _ ≤ (S.filter (fun w => dist w a₂ = d ∧ dist w a₁ ∈ U)).card +
          (S.filter (fun w => dist w a₂ = d ∧ dist w a₃ ∈ U)).card :=
          Finset.card_union_le _ _
      _ ≤ 2 * U.card + 2 * U.card :=
          Nat.add_le_add (hbound a₁ ha₁ ha₂₁) (hbound a₃ ha₃ ha₂₃)
      _ = 4 * U.card := by ring
  have hcard : (S.filter (fun w => dist a₂ w = d)).card = N.card + 1 :=
    (Finset.card_erase_add_one hvmem).symm
  omega

lemma offDiag_dist_card_le_of_upper_rank (n : ℕ) :
    ∀ (S : Finset (EuclideanSpace ℝ (Fin 2))) (d : ℝ) (m : ℕ),
      S.card = n → 0 < d →
      ((S.offDiag.image (fun p => dist p.1 p.2)).filter (fun d' => d < d')).card ≤ m →
      (S.offDiag.filter (fun p => dist p.1 p.2 = d)).card ≤ 2 * (4 * m + 1) * S.card := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S d m hScard hd hm
    by_cases hdeg : ∀ v ∈ S, (S.filter (fun u => dist v u = d)).card ≤ 2
    · have hsum : (S.offDiag.filter (fun p => dist p.1 p.2 = d)).card =
          ∑ v ∈ S, (S.filter (fun u => dist v u = d)).card := by
        have hfilt : (S.offDiag.filter (fun p => dist p.1 p.2 = d)).filter
            (fun p => p.1 ∈ S) = S.offDiag.filter (fun p => dist p.1 p.2 = d) := by
          ext ⟨x, y⟩; simp [Finset.mem_offDiag]; tauto
        rw [← hfilt, ← Finset.sum_card_fiberwise_eq_card_filter
          (s := S.offDiag.filter (fun p => dist p.1 p.2 = d)) (t := S) (g := Prod.fst)]
        refine Finset.sum_congr rfl fun v hv => ?_
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro ⟨x, y⟩ hp
          have h1 := Finset.mem_filter.mp hp
          have h2 := Finset.mem_filter.mp h1.1
          have h3 := Finset.mem_offDiag.mp h2.1
          have hxv : x = v := h1.2
          rw [hxv] at h2
          exact Finset.mem_filter.mpr ⟨h3.2.1, h2.2⟩
        · intro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ hEq
          have hx₁ : x₁ = v := (Finset.mem_filter.mp hp₁).2
          have hx₂ : x₂ = v := (Finset.mem_filter.mp hp₂).2
          exact Prod.ext (hx₁.trans hx₂.symm) hEq
        · intro u hu
          have huf := Finset.mem_filter.mp hu
          have hvu : v ≠ u := dist_pos.mp (huf.2.symm ▸ hd)
          exact ⟨(v, u), Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hv, huf.1, hvu⟩, huf.2⟩, rfl⟩, rfl⟩
      rw [hsum]
      calc ∑ v ∈ S, (S.filter (fun u => dist v u = d)).card
          ≤ ∑ _v ∈ S, 2 := Finset.sum_le_sum fun v hv => hdeg v hv
        _ = 2 * S.card := by simp [mul_comm]
        _ ≤ 2 * (4 * m + 1) * S.card := by
            have : 2 ≤ 2 * (4 * m + 1) := by omega
            exact Nat.mul_le_mul_right S.card this
    · push Not at hdeg
      obtain ⟨v, hv, hv3⟩ := hdeg
      let T := S.filter (fun u => dist u v = d)
      have hTcard : 3 ≤ T.card := by
        have hEq : T = S.filter (fun u => dist v u = d) := by
          ext u; simp [T, dist_comm]
        rw [hEq]; omega
      have hTdist : ∀ a ∈ T, dist a v = d := fun a ha => (Finset.mem_filter.mp ha).2
      obtain ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, hdet₁, hdet₃⟩ :=
        exists_sandwich_of_three_on_circle hd T hTcard hTdist
      have ha₁S : a₁ ∈ S := (Finset.mem_filter.mp ha₁).1
      have ha₂S : a₂ ∈ S := (Finset.mem_filter.mp ha₂).1
      have ha₃S : a₃ ∈ S := (Finset.mem_filter.mp ha₃).1
      have hdeg2 : (S.filter (fun w => dist a₂ w = d)).card ≤ 4 * m + 1 :=
        deg_le_of_sandwich hd hm hv ha₁S ha₂S ha₃S (hTdist a₁ ha₁) (hTdist a₂ ha₂)
          (hTdist a₃ ha₃) hdet₁ hdet₃
      let S' := S.erase a₂
      have hS'card : S'.card < n := by
        rw [← hScard, Finset.card_erase_of_mem ha₂S]
        have : 1 ≤ S.card := Finset.one_le_card.mpr ⟨a₂, ha₂S⟩
        omega
      have hm' : ((S'.offDiag.image (fun p => dist p.1 p.2)).filter (fun d' => d < d')).card ≤ m := by
        refine (Finset.card_le_card ?_).trans hm
        intro x hx
        have hxm := Finset.mem_filter.mp hx
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hxm.1
        have hpo := Finset.mem_offDiag.mp hp
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨p, Finset.mem_offDiag.mpr
            ⟨Finset.mem_of_mem_erase hpo.1, Finset.mem_of_mem_erase hpo.2.1, hpo.2.2⟩, rfl⟩,
          hxm.2⟩
      have hIH := ih S'.card hS'card S' d m rfl hd hm'
      let E := S.offDiag.filter (fun p => dist p.1 p.2 = d)
      let E' := S'.offDiag.filter (fun p => dist p.1 p.2 = d)
      let E1 := E.filter (fun p => p.1 = a₂)
      let E2 := E.filter (fun p => p.2 = a₂)
      have hE'le : E'.card ≤ 2 * (4 * m + 1) * S'.card := hIH
      have hEsub : E ⊆ E' ∪ (E1 ∪ E2) := by
        intro ⟨x, y⟩ hp
        have hpf := Finset.mem_filter.mp hp
        have hpo := Finset.mem_offDiag.mp hpf.1
        by_cases hx : x = a₂
        · exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hp, hx⟩))
        · by_cases hy : y = a₂
          · exact Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hp, hy⟩))
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
              ⟨Finset.mem_offDiag.mpr
                ⟨Finset.mem_erase.mpr ⟨hx, hpo.1⟩, Finset.mem_erase.mpr ⟨hy, hpo.2.1⟩, hpo.2.2⟩,
              hpf.2⟩)
      have hE1 : E1.card ≤ (S.filter (fun w => dist a₂ w = d)).card := by
        refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
        · intro ⟨x, y⟩ hp
          have h1 := Finset.mem_filter.mp hp
          have h2 := Finset.mem_filter.mp h1.1
          have h3 := Finset.mem_offDiag.mp h2.1
          have hx : x = a₂ := h1.2
          rw [hx] at h2
          exact Finset.mem_filter.mpr ⟨h3.2.1, h2.2⟩
        · intro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ hEq
          have hx₁ : x₁ = a₂ := (Finset.mem_filter.mp hp₁).2
          have hx₂ : x₂ = a₂ := (Finset.mem_filter.mp hp₂).2
          exact Prod.ext (hx₁.trans hx₂.symm) hEq
      have hE2 : E2.card ≤ (S.filter (fun w => dist a₂ w = d)).card := by
        refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
        · intro ⟨x, y⟩ hp
          have h1 := Finset.mem_filter.mp hp
          have h2 := Finset.mem_filter.mp h1.1
          have h3 := Finset.mem_offDiag.mp h2.1
          have hy : y = a₂ := h1.2
          rw [hy] at h2
          exact Finset.mem_filter.mpr ⟨h3.1, (dist_comm a₂ x).trans h2.2⟩
        · intro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ hEq
          have hy₁ : y₁ = a₂ := (Finset.mem_filter.mp hp₁).2
          have hy₂ : y₂ = a₂ := (Finset.mem_filter.mp hp₂).2
          exact Prod.ext hEq (hy₁.trans hy₂.symm)
      have hScard_eq : S'.card + 1 = S.card := Finset.card_erase_add_one ha₂S
      calc E.card
          ≤ (E' ∪ (E1 ∪ E2)).card := Finset.card_le_card hEsub
        _ ≤ E'.card + (E1 ∪ E2).card := Finset.card_union_le _ _
        _ ≤ E'.card + (E1.card + E2.card) :=
            Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ ≤ 2 * (4 * m + 1) * S'.card + ((4 * m + 1) + (4 * m + 1)) := by omega
        _ = 2 * (4 * m + 1) * (S'.card + 1) := by ring
        _ = 2 * (4 * m + 1) * S.card := by rw [hScard_eq]

lemma pairMultiplicity_le_of_upper_rank (S : Finset (EuclideanSpace ℝ (Fin 2)))
    {d : ℝ} (hd : 0 < d) {m : ℕ}
    (hm : ((S.offDiag.image (fun p => dist p.1 p.2)).filter (fun d' => d < d')).card ≤ m) :
    pairMultiplicity S d ≤ (4 * m + 1) * S.card := by
  have h := offDiag_dist_card_le_of_upper_rank S.card S d m rfl hd hm
  change (S.offDiag.filter (fun p => dist p.1 p.2 = d)).card / 2 ≤ (4 * m + 1) * S.card
  rw [Nat.mul_assoc] at h
  exact Nat.div_le_of_le_mul h

lemma exists_dist_gt_of_mem_convexHull_erase
    {S : Finset (EuclideanSpace ℝ (Fin 2))} {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ convexHull ℝ ((S.erase x : Finset _) : Set _)) :
    ∃ u ∈ S.erase x, dist x y < dist u y := by
  let t := S.erase x
  rw [Finset.convexHull_eq] at hx
  obtain ⟨w, hw0, hwsum, hcm⟩ := hx
  rw [Finset.centerMass_eq_of_sum_1 t id hwsum] at hcm
  have hcoord : ∀ i : Fin 2, ∑ u ∈ t, w u * u.ofLp i = x.ofLp i := by
    intro i
    have hi := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p.ofLp i) hcm
    simpa [smul_eq_mul] using hi
  have hdiff0 : ∑ u ∈ t, w u * (u.ofLp 0 - x.ofLp 0) = 0 := by
    have : ∑ u ∈ t, w u * (u.ofLp 0 - x.ofLp 0) =
        (∑ u ∈ t, w u * u.ofLp 0) - (∑ u ∈ t, w u) * x.ofLp 0 := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => by ring
    rw [this, hcoord 0, hwsum, one_mul, sub_self]
  have hdiff1 : ∑ u ∈ t, w u * (u.ofLp 1 - x.ofLp 1) = 0 := by
    have : ∑ u ∈ t, w u * (u.ofLp 1 - x.ofLp 1) =
        (∑ u ∈ t, w u * u.ofLp 1) - (∑ u ∈ t, w u) * x.ofLp 1 := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => by ring
    rw [this, hcoord 1, hwsum, one_mul, sub_self]
  have hvar : ∑ u ∈ t, w u * dist u y ^ 2 =
      dist x y ^ 2 + ∑ u ∈ t, w u * dist u x ^ 2 := by
    have hpt : ∀ u ∈ t, w u * dist u y ^ 2 =
        w u * dist x y ^ 2 + w u * dist u x ^ 2 +
        2 * (x.ofLp 0 - y.ofLp 0) * (w u * (u.ofLp 0 - x.ofLp 0)) +
        2 * (x.ofLp 1 - y.ofLp 1) * (w u * (u.ofLp 1 - x.ofLp 1)) := by
      intro u _
      rw [dist_sq_coords u y, dist_sq_coords x y, dist_sq_coords u x]
      ring
    calc ∑ u ∈ t, w u * dist u y ^ 2
        = ∑ u ∈ t, (w u * dist x y ^ 2 + w u * dist u x ^ 2 +
            2 * (x.ofLp 0 - y.ofLp 0) * (w u * (u.ofLp 0 - x.ofLp 0)) +
            2 * (x.ofLp 1 - y.ofLp 1) * (w u * (u.ofLp 1 - x.ofLp 1))) :=
          Finset.sum_congr rfl hpt
      _ = (∑ u ∈ t, w u) * dist x y ^ 2 + (∑ u ∈ t, w u * dist u x ^ 2) +
          2 * (x.ofLp 0 - y.ofLp 0) * (∑ u ∈ t, w u * (u.ofLp 0 - x.ofLp 0)) +
          2 * (x.ofLp 1 - y.ofLp 1) * (∑ u ∈ t, w u * (u.ofLp 1 - x.ofLp 1)) := by
          simp only [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      _ = dist x y ^ 2 + ∑ u ∈ t, w u * dist u x ^ 2 := by
          rw [hwsum, one_mul, hdiff0, hdiff1]; ring
  have hexpos : ∃ u₀ ∈ t, 0 < w u₀ := by
    by_contra hall
    push Not at hall
    have hz : ∑ u ∈ t, w u = 0 :=
      Finset.sum_eq_zero fun u hu => le_antisymm (hall u hu) (hw0 u hu)
    linarith only [hwsum, hz]
  obtain ⟨u₀, hu₀, hwu₀⟩ := hexpos
  have hu₀_ne : u₀ ≠ x := (Finset.mem_erase.mp hu₀).1
  have hvar_pos : 0 < ∑ u ∈ t, w u * dist u x ^ 2 := by
    have hterm_pos : 0 < w u₀ * dist u₀ x ^ 2 :=
      mul_pos hwu₀ (sq_pos_of_pos (dist_pos.mpr hu₀_ne))
    have hle : w u₀ * dist u₀ x ^ 2 ≤ ∑ u ∈ t, w u * dist u x ^ 2 :=
      Finset.single_le_sum (f := fun u => w u * dist u x ^ 2)
        (fun u hu => mul_nonneg (hw0 u hu) (sq_nonneg _)) hu₀
    linarith only [hterm_pos, hle]
  have hstrict : dist x y ^ 2 < ∑ u ∈ t, w u * dist u y ^ 2 := by
    linarith only [hvar, hvar_pos]
  by_contra hnone
  push Not at hnone
  have hle : ∑ u ∈ t, w u * dist u y ^ 2 ≤ dist x y ^ 2 := by
    calc ∑ u ∈ t, w u * dist u y ^ 2
        ≤ ∑ u ∈ t, w u * dist x y ^ 2 := by
          refine Finset.sum_le_sum fun u hu => ?_
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ dist_nonneg (hnone u hu) 2) (hw0 u hu)
      _ = (∑ u ∈ t, w u) * dist x y ^ 2 := (Finset.sum_mul _ _ _).symm
      _ = dist x y ^ 2 := by rw [hwsum, one_mul]
  linarith only [hstrict, hle]

lemma peel_iter_subset (A : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    (fun S : Finset (EuclideanSpace ℝ (Fin 2)) =>
      S.filter (fun x => x ∈ convexHull ℝ ((S.erase x : Finset _) : Set _)))^[k] A ⊆ A := by
  induction k with
  | zero => exact Finset.Subset.refl A
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (Finset.filter_subset _ _).trans ih

lemma upper_rank_ge_of_mem_peel (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∀ (k : ℕ) {x y : EuclideanSpace ℝ (Fin 2)},
      x ∈ (fun S : Finset (EuclideanSpace ℝ (Fin 2)) =>
        S.filter (fun z => z ∈ convexHull ℝ ((S.erase z : Finset _) : Set _)))^[k] A →
      y ∈ A →
      k ≤ ((A.offDiag.image (fun p => dist p.1 p.2)).filter (fun d' => dist x y < d')).card := by
  intro k
  induction k with
  | zero => intro _ _ _ _; exact Nat.zero_le _
  | succ k ih =>
    intro x y hx hy
    rw [Function.iterate_succ_apply'] at hx
    let R := (fun S : Finset (EuclideanSpace ℝ (Fin 2)) =>
      S.filter (fun z => z ∈ convexHull ℝ ((S.erase z : Finset _) : Set _)))^[k] A
    have hxf := Finset.mem_filter.mp hx
    obtain ⟨u, hu, hgt⟩ := exists_dist_gt_of_mem_convexHull_erase hxf.2
    have huR : u ∈ R := Finset.mem_of_mem_erase hu
    have huA : u ∈ A := peel_iter_subset A k huR
    have hIH := ih huR hy
    let D := A.offDiag.image (fun p => dist p.1 p.2)
    have huy_ne : u ≠ y := dist_pos.mp (lt_of_le_of_lt dist_nonneg hgt)
    have hduy_mem : dist u y ∈ D :=
      Finset.mem_image.mpr ⟨(u, y), Finset.mem_offDiag.mpr ⟨huA, hy, huy_ne⟩, rfl⟩
    have hsub : insert (dist u y) (D.filter (fun d' => dist u y < d')) ⊆
        D.filter (fun d' => dist x y < d') := by
      intro d' hd'
      rcases Finset.mem_insert.mp hd' with rfl | hd''
      · exact Finset.mem_filter.mpr ⟨hduy_mem, hgt⟩
      · have hm := Finset.mem_filter.mp hd''
        exact Finset.mem_filter.mpr ⟨hm.1, lt_trans hgt hm.2⟩
    have hnotmem : dist u y ∉ D.filter (fun d' => dist u y < d') := by
      simp
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnotmem] at hcard
    dsimp only [D] at hcard
    omega

lemma topK_card (D : Finset ℝ) {k : ℕ} (hk : k ≤ D.card) :
    (D.filter (fun d => (D.filter (fun d' => d < d')).card < k)).card = k := by
  let rank : ℝ → ℕ := fun d => (D.filter (fun d' => d < d')).card
  have hinj : Set.InjOn rank D := by
    intro a ha b hb hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hssub : D.filter (fun d' => b < d') ⊂ D.filter (fun d' => a < d') := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro x hx
          have hm := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨hm.1, lt_trans hlt hm.2⟩
        · intro heq
          have hb_in : b ∈ D.filter (fun d' => a < d') := Finset.mem_filter.mpr ⟨hb, hlt⟩
          rw [← heq] at hb_in
          exact lt_irrefl b (Finset.mem_filter.mp hb_in).2
      have hcard_lt : rank b < rank a := Finset.card_lt_card hssub
      omega
    · have hssub : D.filter (fun d' => a < d') ⊂ D.filter (fun d' => b < d') := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro x hx
          have hm := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨hm.1, lt_trans hgt hm.2⟩
        · intro heq
          have ha_in : a ∈ D.filter (fun d' => b < d') := Finset.mem_filter.mpr ⟨ha, hgt⟩
          rw [← heq] at ha_in
          exact lt_irrefl a (Finset.mem_filter.mp ha_in).2
      have hcard_lt : rank a < rank b := Finset.card_lt_card hssub
      omega
  have hmaps : D.image rank ⊆ Finset.range D.card := by
    intro r hr
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hr
    refine Finset.mem_range.mpr ?_
    have hssub : D.filter (fun d' => d < d') ⊂ D := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
      intro heq
      have hdin : d ∈ D.filter (fun d' => d < d') := heq.symm ▸ hd
      exact lt_irrefl d (Finset.mem_filter.mp hdin).2
    exact Finset.card_lt_card hssub
  have himg_eq : D.image rank = Finset.range D.card := by
    refine Finset.eq_of_subset_of_card_le hmaps ?_
    rw [Finset.card_range, Finset.card_image_of_injOn hinj]
  have hfilt_img : (D.filter (fun d => rank d < k)).image rank = Finset.range k := by
    ext r
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨d, ⟨_, hlt⟩, rfl⟩; exact hlt
    · intro hrk
      have hmem : r ∈ D.image rank := by
        rw [himg_eq]; exact Finset.mem_range.mpr (lt_of_lt_of_le hrk hk)
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hmem
      exact ⟨d, ⟨hd, hrk⟩, rfl⟩
  have hinj' : Set.InjOn rank (D.filter (fun d => rank d < k)) :=
    hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  calc (D.filter (fun d => rank d < k)).card
      = ((D.filter (fun d => rank d < k)).image rank).card :=
        (Finset.card_image_of_injOn hinj').symm
    _ = (Finset.range k).card := by rw [hfilt_img]
    _ = k := Finset.card_range k

lemma rare_ge_of_small_peel (A : Finset (EuclideanSpace ℝ (Fin 2)))
    {k : ℕ} (hk : 1 ≤ k) (hD : k ≤ (A.offDiag.image (fun p => dist p.1 p.2)).card)
    (hpeel : (4 * k - 3) * (A \ (fun S : Finset (EuclideanSpace ℝ (Fin 2)) =>
      S.filter (fun x => x ∈ convexHull ℝ ((S.erase x : Finset _) : Set _)))^[k] A).card ≤ A.card) :
    k ≤ (rareDistances A).card := by
  let P := (fun S : Finset (EuclideanSpace ℝ (Fin 2)) =>
    S.filter (fun x => x ∈ convexHull ℝ ((S.erase x : Finset _) : Set _)))^[k] A
  let S := A \ P
  let D := A.offDiag.image (fun p => dist p.1 p.2)
  let TopK := D.filter (fun d => (D.filter (fun d' => d < d')).card < k)
  have hTopSub : TopK ⊆ rareDistances A := by
    intro d hd
    have hdm := Finset.mem_filter.mp hd
    have hdD : d ∈ D := hdm.1
    have hrank : ((A.offDiag.image (fun p => dist p.1 p.2)).filter (fun d' => d < d')).card < k :=
      hdm.2
    refine Finset.mem_filter.mpr ⟨hdD, multiplicity_pos hdD, ?_⟩
    have hpair_eq : A.offDiag.filter (fun p => dist p.1 p.2 = d) =
        S.offDiag.filter (fun p => dist p.1 p.2 = d) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, S, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hxA, hyA, hxy⟩, hdist⟩
        have hxnotP : x ∉ P := by
          intro hxP
          have hge := upper_rank_ge_of_mem_peel A k hxP hyA
          rw [hdist] at hge
          omega
        have hynotP : y ∉ P := by
          intro hyP
          have hge := upper_rank_ge_of_mem_peel A k hyP hxA
          rw [dist_comm, hdist] at hge
          omega
        exact ⟨⟨⟨hxA, hxnotP⟩, ⟨hyA, hynotP⟩, hxy⟩, hdist⟩
      · rintro ⟨⟨⟨hxA, _⟩, ⟨hyA, _⟩, hxy⟩, hdist⟩
        exact ⟨⟨hxA, hyA, hxy⟩, hdist⟩
    have hmult_eq : pairMultiplicity A d = pairMultiplicity S d := by
      unfold pairMultiplicity
      rw [hpair_eq]
    have hSsub : S ⊆ A := Finset.sdiff_subset
    have hmS : ((S.offDiag.image (fun p => dist p.1 p.2)).filter (fun d' => d < d')).card ≤
        k - 1 := by
      have hsubD : (S.offDiag.image (fun p => dist p.1 p.2)).filter (fun d' => d < d') ⊆
          (A.offDiag.image (fun p => dist p.1 p.2)).filter (fun d' => d < d') := by
        intro r hr
        have hrf := Finset.mem_filter.mp hr
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hrf.1
        have hpo := Finset.mem_offDiag.mp hp
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨p, Finset.mem_offDiag.mpr ⟨hSsub hpo.1, hSsub hpo.2.1, hpo.2.2⟩, rfl⟩,
          hrf.2⟩
      have hle := Finset.card_le_card hsubD
      omega
    have hposd : 0 < d := dist_pos_of_mem_image hdD
    have hdeg := pairMultiplicity_le_of_upper_rank S hposd hmS
    have hcoef : 4 * (k - 1) + 1 = 4 * k - 3 := by omega
    rw [hmult_eq]
    rw [hcoef] at hdeg
    exact hdeg.trans hpeel
  calc k = TopK.card := (topK_card D hD).symm
    _ ≤ (rareDistances A).card := Finset.card_le_card hTopSub


end OMA.Local132ConvexLayers
end

section
-- Erdos132.AsymptoticReduction
namespace OMA.S_erdos_132
open Filter OMA.Local132ConvexLayers
open scoped Classical Topology

abbrev planarPoints := Finset (EuclideanSpace ℝ (Fin 2))
noncomputable def paletteSize (A : planarPoints) :=
  (A.offDiag.image (fun p => dist p.1 p.2)).card
noncomputable def outerLayers (A : planarPoints) (k : ℕ) :=
  A \ (fun S : planarPoints => S.filter (fun x => x ∈ convexHull ℝ
    ((S.erase x : Finset _) : Set _)))^[k] A

/- A thick union of k convex layers supplies one large subset in convex
position. The bound is uniform over both the point set and the layer. -/
theorem large_convex_subset_of_thick_layers (A : planarPoints) (k : ℕ)
    (hk : 0 < k) (thick : A.card < (4*k-3)*(outerLayers A k).card) :
    ∃ S ⊆ A, A.card < ((4*k-3)*k)*S.card ∧
      ∀ x ∈ S, x ∉ convexHull ℝ ((S.erase x : Finset _) : Set _) := by
  classical
  let peel (Y : planarPoints) := Y.filter (fun x =>
    x ∈ convexHull ℝ ((Y.erase x : Finset _) : Set _))
  let Y := fun i => peel^[i] A
  let L := fun i => Y i \ Y (i+1)
  have step (i : ℕ) : Y (i+1) = peel (Y i) := Function.iterate_succ_apply' _ _ _
  have sub (i : ℕ) : Y (i+1) ⊆ Y i := by rw [step]; exact Finset.filter_subset _ _
  have incl (i : ℕ) : Y i ⊆ A := by
    induction i with
    | zero => exact fun _ h => h
    | succ i ih => exact (sub i).trans ih
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image (Finset.range k) (fun j => (L j).card)
    (Finset.nonempty_range_iff.mpr (by omega))
  have tel (j : ℕ) (hj : j ≤ k) : A.card ≤ (Y j).card + j*(L i).card := by
    induction j with
    | zero => simp [Y]
    | succ j ih =>
      have prev := ih (by omega)
      have delta : (L j).card + (Y (j+1)).card = (Y j).card :=
        Finset.card_sdiff_add_card_eq_card (sub j)
      have top := hm j (Finset.mem_range.mpr (by omega))
      rw [Nat.succ_mul]
      omega
  have rem : (outerLayers A k).card + (Y k).card = A.card :=
    Finset.card_sdiff_add_card_eq_card (incl k)
  have all := tel k le_rfl
  have total : (outerLayers A k).card ≤ k*(L i).card := by omega
  refine ⟨L i, Finset.sdiff_subset.trans (incl i), thick.trans_le ?_, ?_⟩
  · simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (4*k-3) total
  · intro x hx hxHull
    obtain ⟨mem,notMem⟩ := Finset.mem_sdiff.mp hx
    apply notMem
    rw [step]
    apply Finset.mem_filter.mpr
    refine ⟨mem,convexHull_mono ?_ hxHull⟩
    intro z hz
    obtain ⟨nz,hm⟩ := Finset.mem_erase.mp hz
    exact Finset.mem_erase.mpr ⟨nz,(Finset.mem_sdiff.mp hm).1⟩

/- The statements of the two merged H2 reduction targets, with their
point-set expressions abbreviated for comparing the quantifiers. -/
def growthR1 : Prop := ∀ k : ℕ, ∃ N : ℕ, ∀ A : planarPoints, N ≤ A.card →
  paletteSize A + 2 ≤ A.card / 2 + k → k ≤ (rareDistances A).card

def growthR2 : Prop := ∀ k : ℕ, 2 ≤ k → ∃ N : ℕ, ∀ A : planarPoints, N ≤ A.card →
  paletteSize A + 2 ≤ A.card / 2 + k →
  A.card < (4*k-3)*(outerLayers A k).card → k ≤ (rareDistances A).card

theorem asymptotic_of_growthR2 (h : growthR2) :
    Tendsto (fun n : ℕ => (minRareCount n : ℝ)) atTop atTop := by
  apply tendsto_minRareCount_iff_uniform.mpr
  intro k
  let j := max 2 k
  have hj : 2 ≤ j := le_max_left _ _
  have hk : k ≤ j := le_max_right _ _
  obtain ⟨N,hN⟩ := h j hj
  refine ⟨max N (2*j^2+3),fun A hn => hk.trans ?_⟩
  have h₁ := (le_max_left N (2*j^2+3)).trans hn
  have h₂ := (le_max_right N (2*j^2+3)).trans hn
  by_cases small : paletteSize A + 2 ≤ A.card / 2 + j
  · by_cases thick : A.card < (4*j-3)*(outerLayers A j).card
    · exact hN A h₁ small thick
    · apply rare_ge_of_small_peel A (by omega) _ (le_of_not_gt thick)
      have hs := card_sub_two_le_two_mul_sq A (by omega)
      by_contra! bad
      have sq := Nat.pow_le_pow_left bad.le 2
      omega
  · have hc := distinct_lt_half_add_rare A (by omega)
    change paletteSize A < _ at hc
    omega

end OMA.S_erdos_132
end

section
-- Erdos132.ThickChain
namespace OMA.S_erdos_132
open Erdos132 Finset
open scoped Classical
noncomputable section

/- Apply the same isometry to the whole configuration. The R2 thick-layer
assumption then supplies an acute chain with an explicit density. -/
theorem acute_chain_of_thick_layers (A : planarPoints) (k : ℕ) (hk : 0 < k)
    (thick : A.card < (4*k-3)*(outerLayers A k).card) :
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℂ, Isometry f ∧
      ∃ H : AcuteChain (A.image f), A.card < (4*(4*k-3)*k)*H.ell := by
  classical
  obtain ⟨S,sA,large,indep⟩ := large_convex_subset_of_thick_layers A k hk thick
  let e := Complex.orthonormalBasisOneI.repr.symm
  have exposes (z : ℂ) (hz : z ∈ S.image e) :
      ∃ u v : ℝ, ∀ q ∈ S.image e, q ≠ z → u*q.re+v*q.im < u*z.re+v*z.im := by
    apply exposing_of_notMem_hull_erase
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    rw [← image_erase e.injective, coe_image]
    have hull := e.toLinearEquiv.toLinearMap.image_convexHull (↑(S.erase p) : Set _)
    change e '' convexHull ℝ (↑(S.erase p) : Set _) =
      convexHull ℝ (e '' (↑(S.erase p) : Set _)) at hull
    rw [← hull]
    rintro ⟨x,hx,ex⟩
    exact indep p hp (e.injective ex ▸ hx)
  obtain ⟨g, iso, H, len⟩ := chain_of_exposed_subset (A.image e) (S.image e)
    (image_subset_image sA) exposes
  rw [card_image_of_injective _ e.injective] at len
  refine ⟨g ∘ e, iso.comp e.isometry, ?_⟩
  rw [← image_image]
  refine ⟨H,large.trans_le ?_⟩
  simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
    Nat.mul_le_mul_left ((4*k-3)*k) len


end
end OMA.S_erdos_132
end

section
-- Erdos132.HopfPannwitz
/- Definitions and distance counting lemmas adapted from Tomasz Tarłowski, Matematyka, commit 02b416b5bbc2e55a66db722bdabc8ae50c541133, Apache-2.0. -/

namespace Matematyka.Erdos132

open scoped Classical

open Real Finset

abbrev Pt := EuclideanSpace ℝ (Fin 2)

noncomputable def distSet (X : Finset Pt) : Finset ℝ :=
  X.offDiag.image (fun pq => dist pq.1 pq.2)

def PairHasDist (d : ℝ) (s : Finset Pt) : Prop :=
  ∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ dist p q = d

noncomputable def distMult (X : Finset Pt) (d : ℝ) : ℕ :=
  ((X.powersetCard 2).filter (PairHasDist d)).card

noncomputable def rareDistances (X : Finset Pt) : Finset ℝ :=
  (distSet X).filter (fun d => distMult X d ≤ X.card)

lemma pairHasDist_pair_iff {p q : Pt} (hpq : p ≠ q) (d : ℝ) :
    PairHasDist d {p, q} ↔ dist p q = d := by
  constructor
  · rintro ⟨a, ha, b, hb, hab, hd⟩
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · exact hd
    · rw [dist_comm]; exact hd
    · exact (hab rfl).elim
  · intro hd
    exact ⟨p, mem_insert_self _ _, q, mem_insert_of_mem (mem_singleton_self _), hpq, hd⟩

lemma mem_distSet_iff (X : Finset Pt) (d : ℝ) :
    d ∈ distSet X ↔ ∃ p ∈ X, ∃ q ∈ X, p ≠ q ∧ dist p q = d := by
  simp only [distSet, mem_image, mem_offDiag]
  constructor
  · rintro ⟨⟨p, q⟩, ⟨hp, hq, hpq⟩, rfl⟩
    exact ⟨p, hp, q, hq, hpq, rfl⟩
  · rintro ⟨p, hp, q, hq, hpq, rfl⟩
    exact ⟨(p, q), ⟨hp, hq, hpq⟩, rfl⟩

lemma distMult_pos_of_mem_distSet {X : Finset Pt} {d : ℝ} (hd : d ∈ distSet X) :
    1 ≤ distMult X d := by
  obtain ⟨p, hp, q, hq, hpq, rfl⟩ := (mem_distSet_iff X d).mp hd
  refine Finset.card_pos.mpr ⟨{p, q}, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
  · exact Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr ⟨hp, Finset.singleton_subset_iff.mpr hq⟩,
      Finset.card_pair hpq⟩
  · exact (pairHasDist_pair_iff hpq (dist p q)).mpr rfl

lemma sum_distMult_eq_choose (X : Finset Pt) :
    ∑ d ∈ distSet X, distMult X d = Nat.choose X.card 2 := by
  rw [← Finset.card_powersetCard 2 X]
  unfold distMult
  rw [← Finset.card_biUnion]
  · congr 1
    ext s
    simp only [mem_biUnion, mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨d, _, hs, _⟩
      exact hs
    · intro hs
      obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hs.2
      have hpX : p ∈ X := hs.1 (mem_insert_self _ _)
      have hqX : q ∈ X := hs.1 (mem_insert_of_mem (mem_singleton_self _))
      refine ⟨dist p q, (mem_distSet_iff X _).mpr ⟨p, hpX, q, hqX, hpq, rfl⟩,
        hs, (pairHasDist_pair_iff hpq _).mpr rfl⟩
  · intro d₁ _ d₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    simp only [mem_filter, mem_powersetCard] at hs₁ hs₂
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hs₁.1.2
    have h1 := (pairHasDist_pair_iff hpq d₁).mp hs₁.2
    have h2 := (pairHasDist_pair_iff hpq d₂).mp hs₂.2
    exact hne (h1.symm.trans h2)

end Matematyka.Erdos132

end


section
-- Erdos132.RareCount
namespace OMA.S_erdos_132

open Finset Matematyka.Erdos132
open scoped Classical

/- Forgetting the order maps each distance fibre two-to-one onto its
two-element subsets, including when the fibre is empty. -/
theorem pairMultiplicity_eq_distMult (X : Finset Pt) (d : ℝ) :
    pairMultiplicity X d = distMult X d := by
  classical
  let S := X.offDiag.filter fun p => dist p.1 p.2 = d
  let T := (X.powersetCard 2).filter (PairHasDist d)
  let f (p : Pt × Pt) : Finset Pt := {p.1, p.2}
  have maps : (S : Set (Pt × Pt)).MapsTo f T := by
    rintro ⟨a, b⟩ hp
    obtain ⟨hab, hd⟩ := mem_filter.mp hp
    obtain ⟨ha, hb, hn⟩ := mem_offDiag.mp hab
    exact mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset_iff.mpr ⟨ha, singleton_subset_iff.mpr hb⟩, card_pair hn⟩,
      (pairHasDist_pair_iff hn d).mpr hd⟩
  have two (t : Finset Pt) (ht : t ∈ T) : (S.filter (fun p => f p = t)).card = 2 := by
    obtain ⟨hsub, hd⟩ := mem_filter.mp ht
    obtain ⟨hin, hc⟩ := mem_powersetCard.mp hsub
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hc
    have ha := hin (mem_insert_self a {b})
    have hb := hin (mem_insert_of_mem (mem_singleton_self b))
    have hd' := (pairHasDist_pair_iff hab d).mp hd
    have eq : S.filter (fun p => f p = {a, b}) = {(a,b), (b,a)} := by
      ext ⟨x,y⟩
      constructor
      · intro h
        obtain ⟨hs, hp⟩ := mem_filter.mp h
        have hne := (mem_offDiag.mp (mem_filter.mp hs).1).2.2
        have hx : x ∈ ({a,b} : Finset Pt) := hp ▸ mem_insert_self x {y}
        have hy : y ∈ ({a,b} : Finset Pt) := hp ▸ mem_insert_of_mem (mem_singleton_self y)
        simp only [mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all
      · simp only [mem_insert, mem_singleton, Prod.mk.injEq]
        rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
        · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_offDiag.mpr ⟨ha,hb,hab⟩, hd'⟩, rfl⟩
        · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_offDiag.mpr ⟨hb,ha,hab.symm⟩,
            (dist_comm _ _).trans hd'⟩, pair_comm _ _⟩
    rw [eq, card_pair (by simp [hab] : (a,b) ≠ (b,a))]
  have count := card_eq_sum_card_fiberwise maps
  change S.card / 2 = T.card
  rw [count, sum_congr rfl two]
  simp

theorem rareDistances_eq (X : Finset Pt) :
    OMA.S_erdos_132.rareDistances X = Matematyka.Erdos132.rareDistances X := by
  ext d
  change d ∈ ((distSet X).filter (fun t => 1 ≤ pairMultiplicity X t ∧
    pairMultiplicity X t ≤ X.card)) ↔ d ∈ ((distSet X).filter (fun t => distMult X t ≤ X.card))
  simp only [mem_filter, pairMultiplicity_eq_distMult]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, distMult_pos_of_mem_distSet h.1, h.2⟩⟩

theorem frequent_distance_budget (X : Finset Pt) :
    ((distSet X).card - (OMA.S_erdos_132.rareDistances X).card) * (X.card + 1)
      ≤ X.card.choose 2 := by
  rw [rareDistances_eq]
  let D := distSet X
  let R := Matematyka.Erdos132.rareDistances X
  have sub : R ⊆ D := filter_subset _ _
  have cap (d : ℝ) (hd : d ∈ D \ R) : X.card + 1 ≤ distMult X d := by
    obtain ⟨hD, hR⟩ := mem_sdiff.mp hd
    exact Nat.lt_of_not_ge (fun h => hR (mem_filter.mpr ⟨hD, h⟩))
  change (D.card - R.card) * (X.card + 1) ≤ _
  rw [← card_sdiff_of_subset sub, ← sum_distMult_eq_choose]
  calc
    _ = ∑ _d ∈ D \ R, (X.card + 1) := by simp
    _ ≤ ∑ d ∈ D \ R, distMult X d := sum_le_sum cap
    _ ≤ ∑ d ∈ D, distMult X d :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _)

/- For a bounded number of exceptions the palette, including zero, has
at most as many entries as the point set once its size reaches twice the bound. -/
theorem palette_bound_of_few_rare {X : Finset Pt} {k : ℕ}
    (hpos : 0 < X.card) (hk : (OMA.S_erdos_132.rareDistances X).card ≤ k)
    (hlarge : 2 * k ≤ X.card) : (distSet X).card + 1 ≤ X.card := by
  have budget := frequent_distance_budget X
  rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by decide : 0 < 2)] at budget
  by_contra! h
  have lower : X.card ≤ 2 * ((distSet X).card - (OMA.S_erdos_132.rareDistances X).card) := by omega
  have times := Nat.mul_le_mul_right (X.card + 1) lower
  have upper := Nat.mul_le_mul_left X.card (Nat.sub_le X.card 1)
  nlinarith only [budget, times, upper, hpos]




end OMA.S_erdos_132
end

section
-- Erdos132.IsometricCounts
namespace OMA.S_erdos_132
open Erdos132 Finset Matematyka.Erdos132
open scoped Classical
noncomputable section

theorem pairMultiplicity_le_sqMult_image (A : Finset Pt) (f : Pt → ℂ)
    (iso : Isometry f) (d : ℝ) :
    pairMultiplicity A d ≤ sqMult (A.image f) (d^2) := by
  classical
  rw [pairMultiplicity_eq_distMult]
  let back (e : Sym2 ℂ) := (e.map (Function.invFun f)).toFinset
  apply card_le_card_of_surjOn back
  intro s hs
  obtain ⟨hs,lab⟩ := mem_filter.mp hs
  obtain ⟨sub,card⟩ := mem_powersetCard.mp hs
  obtain ⟨a,b,diff,rfl⟩ := card_eq_two.mp card
  have ha := sub (mem_insert_self a {b})
  have hb := sub (mem_insert_of_mem (mem_singleton_self b))
  have eq := (pairHasDist_pair_iff diff d).mp lab
  refine ⟨s(f a,f b),mem_filter.mpr ⟨mk_mem_sym2_iff.mpr
    ⟨mem_image_of_mem f ha,mem_image_of_mem f hb⟩,?_⟩,?_⟩
  · change dist (f a) (f b) ^ 2 = d ^ 2
    rw [iso.dist_eq,eq]
  · simp only [back,Sym2.map_mk,Sym2.toFinset_mk_eq,Function.leftInverse_invFun iso.injective a,
      Function.leftInverse_invFun iso.injective b]

theorem counts_of_few_rare (A : Finset Pt) (f : Pt → ℂ) (iso : Isometry f)
    (b : ℕ) (few : (OMA.S_erdos_132.rareDistances A).card ≤ b)
    (pos : 0 < A.card) (large : 2*b ≤ A.card) :
    BoundedFailureCounts (A.image f) b := by
  classical
  let X := A.image f
  let D := distSet A
  have size := card_image_of_injective A iso.injective
  have describes {t : ℝ} (ht : t ∈ sqLengths X X) :
      t = 0 ∨ ∃ d ∈ D, d^2 = t := by
    obtain ⟨⟨p,q⟩,hm,eq⟩ := mem_image.mp ht
    obtain ⟨hp,hq⟩ := mem_product.mp hm
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hq
    change dist (f a) (f b) ^ 2 = t at eq
    rw [iso.dist_eq] at eq
    by_cases same : a=b
    · exact Or.inl (by simpa [same] using eq.symm)
    · exact Or.inr ⟨dist a b,(mem_distSet_iff A _).mpr ⟨a,ha,b,hb,same,rfl⟩,eq⟩
  have sub : sqLengths X X ⊆ insert 0 (D.image (·^2)) := by
    intro t ht
    rcases describes ht with rfl | ⟨d,hd,rfl⟩
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_image_of_mem _ hd)
  constructor
  · have room := palette_bound_of_few_rare pos few large
    have c := (card_le_card sub).trans (card_insert_le ..)
    change D.card + 1 ≤ A.card at room
    change (sqLengths X X).card ≤ (A.image f).card
    rw [size]
    exact c.trans ((Nat.add_le_add_right card_image_le 1).trans room)
  · refine ⟨(OMA.S_erdos_132.rareDistances A).image (·^2),card_image_le.trans few,?_⟩
    intro t ht nz outside
    obtain ⟨d,hd,rfl⟩ := (describes ht).resolve_left nz
    have multPos := distMult_pos_of_mem_distSet hd
    have heavy : A.card < pairMultiplicity A d := by
      by_contra! le
      apply outside
      apply mem_image_of_mem
      exact mem_filter.mpr ⟨hd,by rwa [pairMultiplicity_eq_distMult],le⟩
    rw [size]
    exact heavy.trans_le (pairMultiplicity_le_sqMult_image A f iso d)


end
end OMA.S_erdos_132
end

section
-- Erdos132.GrowthChain
namespace OMA.S_erdos_132
open Erdos132 Finset Matematyka.Erdos132
open scoped Classical
noncomputable section

theorem distances_subset_isometric (A : Finset Pt) (f : Pt → ℂ) (iso : Isometry f) :
    distances (A.image f) ⊆ distSet A := by
  classical
  intro d hd
  obtain ⟨nz,hm⟩ := mem_erase.mp hd
  obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp hm
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  rw [iso.dist_eq] at nz ⊢
  exact (mem_distSet_iff A _).mpr ⟨a,ha,b,hb,fun eq => nz (by simp [eq]),rfl⟩

/- The same complex configuration carries the chain, the rank budget,
and the multiplicity bounds for all distances outside one exceptional set. -/
theorem few_rare_thick_structure (A : planarPoints) (k : ℕ) (hk : 0 < k)
    (big : 2*k ≤ A.card) (few : (OMA.S_erdos_132.rareDistances A).card ≤ k)
    (thick : A.card < (4*k-3)*(outerLayers A k).card) :
    ∃ X : Finset ℂ, X.card = A.card ∧ BoundedFailureCounts X k ∧
      (distances X).card ≤ X.card ∧ ∃ H : AcuteChain X, X.card < 4*(4*k-3)*k*H.ell := by
  classical
  obtain ⟨f,iso,H,hl⟩ := acute_chain_of_thick_layers A k hk thick
  have size := card_image_of_injective A iso.injective
  have palette := palette_bound_of_few_rare (by omega : 0 < A.card) few big
  refine ⟨A.image f,size,counts_of_few_rare A f iso k few (by omega) big,?_,H,?_⟩
  · rw [size]
    exact (card_le_card (distances_subset_isometric A f iso)).trans (by omega)
  · rwa [size]


end
end OMA.S_erdos_132
end

section
-- Erdos132.Section2
namespace Erdos132

def requiredBlocks (F : ℕ) := 100001+100000*F^4+200*F^2

theorem full_blocks {n ell s F : ℕ} (hs : 0 < s) (chain : n ≤ 24*ell)
    (large : 48*s*requiredBlocks F ≤ n) :
    let b := ell/(2*s)
    requiredBlocks F ≤ b ∧ b*(2*s) ≤ ell ∧ n ≤ 72*(b*s) := by
  let w := 2*s
  let b := ell/w
  have positive : 0 < w := by dsimp only [w]; omega
  have full : requiredBlocks F*w ≤ ell := by dsimp only [w]; nlinarith only [large,chain]
  have needed : requiredBlocks F ≤ b := (Nat.le_div_iff_mul_le positive).mpr full
  have pair : 2 ≤ b := (show 2 ≤ requiredBlocks F by dsimp [requiredBlocks]; omega).trans needed
  have rem : ell%w < w := Nat.mod_lt _ positive
  have chunk : w ≤ b*s := by simpa [w] using Nat.mul_le_mul_right s pair
  have pieces : ell%w + w*b = ell := Nat.mod_add_div ell w
  refine ⟨needed,Nat.div_mul_le_self ..,?_⟩
  change n ≤ 72*(b*s)
  dsimp only [w] at pieces
  have smaller := rem.trans_le chunk
  change ell%(2*s) < b*s at smaller
  nlinarith only [chain,pieces,smaller]

end Erdos132
namespace Erdos132
noncomputable section


def retention (Q J : ℕ) : ℕ := 8*72*(4*Q^2*J)


structure BlockParameters (tableLimit : ℕ → ℕ) (circleC : ℕ) where
  (k J Q K E M D r H₀ s F : ℕ)
  kLarge : 10^12 ≤ k
  jLarge : k+1 ≤ J
  qEq : Q=(k*J)^2
  positive : 0 < J ∧ 0 < Q ∧ 0 < retention Q J ∧ 0 < K ∧ 0 < M ∧ 0 < s ∧ 0 < F ∧ 0 < E
  constants : 10^6*retention Q J ≤ K ∧ E=100*K ∧ 8*K*(2*E) < M ∧
    2*E ≤ D ∧ 4*M ≤ D ∧ 2*((2*K*D)^2)^2 ≤ r
  scaleRoom : 100*tableLimit (4*r)*M^4 < H₀ ∧ 100*H₀*retention Q J < s
  sampleRoom : 2*J^2 < s ∧ 4096*Q^19*J < s ∧ 4*Q^2*J < s ∧
    circleC*k^3*(4*Q^2*J)^4 < s
  listRoom : 2*s^6 ≤ F

theorem select_growth_parameters (tableLimit : ℕ → ℕ) (extra : ℕ → ℕ → ℕ → ℕ)
    (circleC C : ℕ) (hc : 0 < C) :
    ∃ p : BlockParameters tableLimit circleC, 720000*(72*C)^2 ≤ p.k ∧
      10^6*(2*C*retention p.Q p.J) ≤ p.K ∧ 100*p.H₀*(2*C*retention p.Q p.J) < p.s ∧
      extra p.K p.D p.M ≤ p.H₀ := by
  let k : ℕ := 10^12 + 720000*(72*C)^2
  let J := k+2
  let Q := (k*J)^2
  let den := retention Q J
  let globalDen := 2*C*den
  let K := 10^6*globalDen
  let E := 100*K
  let M := 8*K*(2*E)+1
  let D := 2*E+4*M
  let r := 2*((2*K*D)^2)^2
  let H₀ := 100*tableLimit (4*r)*M^4+extra K D M+1
  let s := 2*J^2 + 4096*Q^19*J + 4*Q^2*J + circleC*k^3*(4*Q^2*J)^4 +
    100*H₀*globalDen + 1
  let F := 2*s^6
  have hk : 0 < k := by dsimp only [k]; omega
  have hj : 0 < J := by dsimp only [J]; omega
  have hq : 0 < Q := pow_pos (Nat.mul_pos hk hj) _
  have hd : 0 < den := by dsimp only [den,retention]; positivity
  have den_le : den ≤ globalDen := by
    change den ≤ 2*C*den
    simpa only [one_mul] using Nat.mul_le_mul_right den (show 1 ≤ 2*C by omega)
  have hK : 0 < K := Nat.mul_pos (by decide) (hd.trans_le den_le)
  have hE : 0 < E := Nat.mul_pos (by decide) hK
  have hM : 0 < M := Nat.zero_lt_succ _
  have hs : 0 < s := Nat.zero_lt_succ _
  have hF : 0 < F := Nat.mul_pos (by decide) (pow_pos hs _)
  have scale : 100*H₀*globalDen < s := by dsimp only [s]; omega
  let p : BlockParameters tableLimit circleC := {
    k := k, J := J, Q := Q, K := K, E := E, M := M, D := D, r := r, H₀ := H₀, s := s, F := F
    kLarge := Nat.le_add_right _ _
    jLarge := by dsimp only [J]; omega
    qEq := rfl
    positive := ⟨hj,hq,hd,hK,hM,hs,hF,hE⟩
    constants := ⟨Nat.mul_le_mul_left _ den_le,rfl,Nat.lt_succ_self _,
      Nat.le_add_right _ _,Nat.le_add_left _ _,le_rfl⟩
    scaleRoom := ⟨by dsimp [H₀]; omega,(Nat.mul_le_mul_left (100*H₀) den_le).trans_lt scale⟩
    sampleRoom := by dsimp only [s]; omega
    listRoom := le_rfl }
  exact ⟨p,Nat.le_add_left _ _,le_rfl,scale,by change extra K D M ≤ H₀; dsimp [H₀]; omega⟩

end
end Erdos132
end

section
-- Erdos132.TwoCircleGeometry
namespace Erdos132
open Finset
open scoped ComplexConjugate
noncomputable section
open Classical

def circlePoint (o : ℂ) (r : ℝ) (z : Circle) := o+(r:ℂ)*(z:ℂ)
def pinBase (r : ℝ) (q : ℂ) := ‖q‖^2+r^2
def pinCoeff (r : ℝ) (q : ℂ) := (-2*(r:ℂ))*conj q

theorem pin_projection (q : ℂ) (r : ℝ) (z : Circle) :
    sqDist q ((r:ℂ)*(z:ℂ)) = pinBase r q+(pinCoeff r q*(z:ℂ)).re := by
  rw [sq_formula]
  simp [pinBase,pinCoeff,norm_mul,Circle.norm_coe,sq_abs,Complex.mul_re,Complex.mul_im]
  ring

theorem pin_projection_reversed (o : ℂ) (r t : ℝ) (x y : Circle) :
    sqDist (circlePoint o r x) ((t:ℂ)*(y:ℂ)) =
      pinBase r ((t:ℂ)*(y:ℂ)-o)+(pinCoeff r ((t:ℂ)*(y:ℂ)-o)*(x:ℂ)).re := by
  rw [←pin_projection]
  change dist (o+(r:ℂ)*(x:ℂ)) ((t:ℂ)*(y:ℂ))^2 = dist ((t:ℂ)*(y:ℂ)-o) ((r:ℂ)*(x:ℂ))^2
  rw [dist_comm (o+_), dist_eq_norm,dist_eq_norm]
  congr 2
  ring

private theorem unit_coe_injective : Function.Injective (fun z : Circle => (z:ℂ)) :=
  fun _ _ h => Circle.ext h

/- The intersection of the unit circle with any affine level equation in
the phase and its conjugate has at most two points. -/
theorem phase_level_card (Y : Finset Circle) (u v c : ℂ) (nu : u≠0)
    (eq : ∀ z ∈ Y, u*(z:ℂ)+v*conj (z:ℂ)+c=0) : Y.card ≤ 2 := by
  rw [←card_image_of_injective Y unit_coe_injective]
  apply nonconstant_projection _ u v c nu
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact Circle.norm_coe _
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact eq z hz

def pinVector (o : ℂ) (t : ℝ) (y : Circle) := (t:ℂ)*(y:ℂ)-o
def sameDirection (z w : ℂ) : Prop := z*conj w=w*conj z


theorem thin_circle_parameters (Y : Finset Circle) (o : ℂ) (t : ℝ) (no : o≠0) (ht : 0 < t)
    (off : ∀ z ∈ Y, pinVector o t z≠0) :
    ∃ S ⊆ Y, Y.card ≤ 4*S.card ∧ (S:Set Circle).Pairwise
      (fun x y => ‖pinVector o t x‖≠‖pinVector o t y‖ ∧
        ¬sameDirection (pinVector o t x) (pinVector o t y)) := by
  let V := pinVector o t
  let bad := fun x y => ‖V x‖=‖V y‖ ∨ sameDirection (V x) (V y)
  letI : DecidableRel bad := fun _ _ => Classical.propDecidable _
  have sy : ∀ x y, bad x y → bad y x := by
    rintro x y (h|h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  have nonzero : (t:ℂ)≠0 := by exact_mod_cast ht.ne'
  have fan (x : Circle) (hx : x ∈ Y) :
      (Y.filter (fun y => sameDirection (V x) (V y))).card ≤ 2 := by
    let u := (t:ℂ)*conj (V x)
    let v := -(V x*(t:ℂ))
    let c := V x*conj o-o*conj (V x)
    apply phase_level_card _ u v c (mul_ne_zero nonzero (by simpa using off x hx))
    intro z hz
    have h := (mem_filter.mp hz).2
    change V x*conj ((t:ℂ)*(z:ℂ)-o)=((t:ℂ)*(z:ℂ)-o)*conj (V x) at h
    simp only [map_sub,map_mul,Complex.conj_ofReal] at h
    dsimp only [u,v,c]
    linear_combination -h
  have radii (x : Circle) : (Y.filter (fun y => ‖V x‖=‖V y‖)).card ≤ 2 := by
    let Z := Y.filter (fun y => ‖V x‖=‖V y‖)
    let f := fun y : Circle => (t:ℂ)*(y:ℂ)
    have inj : Function.Injective f := fun _ _ h => Circle.ext (mul_left_cancel₀ nonzero h)
    rw [←card_image_of_injective Z inj]
    apply le_trans _ (circle_degree (Z.image f) t (by
      intro p hp
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hp
      simp [f,norm_mul,Circle.norm_coe,abs_of_pos ht]) o no (‖V x‖^2))
    apply card_le_card
    intro p hp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hp
    refine mem_filter.mpr ⟨mem_image_of_mem _ hy,?_⟩
    rw [sqDist,dist_comm,dist_eq_norm]
    exact congrArg (·^2) (mem_filter.mp hy).2.symm
  have bound (x : Circle) (hx : x ∈ Y) : (Y.filter (fun y => y=x ∨ bad x y)).card ≤ 4 := by
    have sub : Y.filter (fun y => y=x ∨ bad x y) ⊆
        Y.filter (fun y => ‖V x‖=‖V y‖) ∪ Y.filter (fun y => sameDirection (V x) (V y)) := by
      intro y hy
      obtain ⟨hm,h⟩ := mem_filter.mp hy
      rcases h with rfl | (h|h)
      · exact mem_union_left _ (mem_filter.mpr ⟨hm,rfl⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hm,h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hm,h⟩)
    exact (card_le_card sub).trans ((card_union_le ..).trans (by have := fan x hx; have := radii x; omega))
  obtain ⟨S,sub,clean,size⟩ := select_without_conflicts Y bad sy 4 bound
  exact ⟨S,sub,size,fun x hx y hy diff => not_or.mp (clean hx hy diff)⟩

end
end Erdos132
end

section
-- Erdos132.DistanceScale
namespace Erdos132
open Finset
noncomputable section
open Classical

theorem collisions_off_diagonal {α β γ : Type*} [DecidableEq β]
    (X : Finset α) (Y : Finset β) (L : α → β → γ) (d : ℕ)
    (fibres : ∀ y ∈ Y, ∀ x ∈ X, (X.filter (fun z => L z y=L x y)).card ≤ d) :
    distanceCollisions X Y L ≤
      (∑ p ∈ X ×ˢ X, (Y.offDiag.filter (fun q => L p.1 q.1 = L p.2 q.2)).card) +
        X.card*Y.card*d := by
  classical
  let off (p : α × α) := Y.offDiag.filter (fun q => L p.1 q.1=L p.2 q.2)
  let diag (p : α × α) := Y.filter (fun y => L p.2 y=L p.1 y)
  have split (p : α × α) : ((Y ×ˢ Y).filter (fun q => L p.1 q.1 = L p.2 q.2)).card ≤
      (off p).card+(diag p).card := by
    have sub : (Y ×ˢ Y).filter (fun q => L p.1 q.1 = L p.2 q.2) ⊆
        off p ∪ (diag p).image (fun y => (y,y)) := by
      rintro ⟨y,z⟩ h
      obtain ⟨mem,eq⟩ := mem_filter.mp h
      obtain ⟨hy,hz⟩ := mem_product.mp mem
      by_cases same : y=z
      · subst z
        exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨hy,eq.symm⟩))
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_offDiag.mpr ⟨hy,hz,same⟩,eq⟩)
    exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))
  have diagSum : ∑ p ∈ X ×ˢ X, (diag p).card =
      ∑ x ∈ X, ∑ y ∈ Y, (X.filter (fun z => L z y=L x y)).card := by
    simp only [diag,card_eq_sum_ones,sum_filter,sum_product]
    exact sum_congr rfl (fun _ _ => sum_comm)
  have bound (x : α) (hx : x∈X) : ∑ y ∈ Y, (X.filter (fun z => L z y=L x y)).card ≤ Y.card*d := by
    simpa using sum_le_sum (fun y (hy : y∈Y) => fibres y hy x hx)
  have first := sum_le_sum (fun p (_ : p ∈ X ×ˢ X) => split p)
  rw [sum_add_distrib,diagSum] at first
  exact first.trans (Nat.add_le_add_left (by simpa [Nat.mul_assoc] using sum_le_sum bound) _)

/- Optimizing an incidence estimate of the form n²(n/s+s²)
yields the cubic form of the n^(4/3) distinct-distance bound. -/
theorem cube_bound_from_grid {n a b E D c k : ℕ} (hn : 0 < n)
    (ha : n ≤ k*a) (hb : n ≤ k*b) (energy : (a*b)^2 ≤ D*E)
    (grid : ∀ s : ℕ, 0 < s → E ≤ c*n^2*(n/s+1+s^2)) :
    n^4 ≤ (10*c*k^4)^3*D^3 := by
  let s := Nat.nthRoot 3 n
  have hs : 0 < s := (Nat.le_nthRoot_iff (by decide : 3≠0)).mpr (by change 1 ≤ n; omega)
  have low : s^3 ≤ n := Nat.pow_nthRoot_le_iff.mpr (Or.inl (by decide))
  have high := Nat.lt_pow_nthRoot_add_one (by decide : 3≠0) n
  change n < (s+1)^3 at high
  have twice : s+1 ≤ 2*s := by omega
  have factor : n/s < 8*s^2 := (Nat.div_lt_iff_lt_mul hs).mpr (by
    calc n < (s+1)^3 := high
         _ ≤ (2*s)^3 := Nat.pow_le_pow_left twice _
         _ = _ := by ring)
  have room : n/s+1+s^2 ≤ 10*s^2 := by omega
  have eg := (grid s hs).trans (Nat.mul_le_mul_left _ room)
  have ab := Nat.pow_le_pow_left (Nat.mul_le_mul ha hb) 2
  have two : n^2 ≤ (10*c*k^4)*D*s^2 := by
    apply Nat.le_of_mul_le_mul_left (c:=n^2) _ (pow_pos hn _)
    calc
      n^2*n^2 = (n*n)^2 := by ring
      _ ≤ ((k*a)*(k*b))^2 := ab
      _ = k^4*(a*b)^2 := by ring
      _ ≤ k^4*(D*E) := Nat.mul_le_mul_left _ energy
      _ ≤ k^4*(D*((c*n^2)*(10*s^2))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ eg)
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_right (c:=n^2) _ (pow_pos hn _)
  calc
    _ = (n^2)^3 := by ring
    _ ≤ ((10*c*k^4)*D*s^2)^3 := Nat.pow_le_pow_left two 3
    _ = ((10*c*k^4)^3*D^3)*(s^3)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low 2)

end
end Erdos132
end

section
-- Erdos132.TwoCircleIncidences
namespace Erdos132
open Finset
open scoped ComplexConjugate
noncomputable section
open Classical

private theorem coeff_independent (r : ℝ) (hr : 0 < r) (z w : ℂ) (hn : ¬sameDirection z w) :
    pinCoeff r z*conj (pinCoeff r w)-pinCoeff r w*conj (pinCoeff r z)≠0 := by
  have scale : (-2*(r:ℂ))^2≠0 := by exact_mod_cast pow_ne_zero 2 (mul_ne_zero (by norm_num : (-2:ℝ)≠0) hr.ne')
  intro eq
  apply hn
  apply mul_left_cancel₀ scale
  simp only [pinCoeff,map_mul,map_neg,map_ofNat,Complex.conj_ofReal,Complex.conj_conj] at eq
  change (-2*(r:ℂ))^2*(z*conj w)=(-2*(r:ℂ))^2*(w*conj z)
  linear_combination -eq

def crossSquared (o : ℂ) (r t : ℝ) (x y : Circle) := sqDist (circlePoint o r x) ((t:ℂ)*(y:ℂ))

theorem nonconcentric_collisions (X Y : Finset Circle) (o : ℂ) (r t : ℝ) (hr : 0 < r) (ht : 0 < t)
    (offX : ∀ x ∈ X, circlePoint o r x≠0) (offY : ∀ y ∈ Y, pinVector o t y≠0)
    (good : (Y:Set Circle).Pairwise (fun x y => ‖pinVector o t x‖≠‖pinVector o t y‖ ∧
      ¬sameDirection (pinVector o t x) (pinVector o t y))) (s : ℕ) (hs : 0 < s) :
    distanceCollisions X Y (crossSquared o r t) ≤
      (X.card*X.card)*((Y.card/s+1)*2+(Y.card/s+1)*2) + (Y.card*Y.card)*(s*s)*4 + X.card*Y.card*2 := by
  let L := crossSquared o r t
  let V := pinVector o t
  let U (y : Circle) := pinCoeff r (V y)
  let base (y : Circle) := pinBase r (V y)
  let C := X ×ˢ X
  have scale : (-2*(r:ℂ))≠0 := by exact_mod_cast mul_ne_zero (by norm_num : (-2:ℝ)≠0) hr.ne'
  have nU (y) (hy : y∈Y) : U y≠0 := mul_ne_zero scale (by simpa using offY y hy)
  have injectU : Function.Injective U := by
    intro x y eq
    have v : conj (V x)=conj (V y) := mul_left_cancel₀ scale eq
    have eq' : (t:ℂ)*(x:ℂ)-o=(t:ℂ)*(y:ℂ)-o := (starRingEnd ℂ).injective v
    exact Circle.ext (mul_left_cancel₀ (by exact_mod_cast ht.ne' : (t:ℂ)≠0) (sub_left_inj.mp eq'))
  have pinned (p : Circle × Circle) (y : Circle × Circle) (eq : L p.1 y.1=L p.2 y.2) :
      (U y.1*(p.1:ℂ)).re-(U y.2*(p.2:ℂ)).re=base y.2-base y.1 := by
    change crossSquared o r t p.1 y.1=crossSquared o r t p.2 y.2 at eq
    simp only [crossSquared,pin_projection_reversed] at eq
    dsimp only [U,base,V,pinVector]
    linarith
  let a (x : Circle) := pinBase t (circlePoint o r x)
  let u (x : Circle) := pinCoeff t (circlePoint o r x)
  have proj (x y : Circle) : L x y=a x+(u x*(y:ℂ)).re := pin_projection .. 
  have nu (x : Circle) (hx : x∈X) : u x≠0 := mul_ne_zero
    (by exact_mod_cast mul_ne_zero (by norm_num : (-2:ℝ)≠0) ht.ne') (by simpa using offX x hx)
  have inc := circle_grid_incidence Y Y Y.offDiag C (fun p => a p.1) (fun p => a p.2)
    (fun p => u p.1) (fun p => u p.2) s 4 hs (fun p hp =>
      mem_product.mpr ⟨(mem_offDiag.mp hp).1,(mem_offDiag.mp hp).2.1⟩)
    (fun _ hp => nu _ (mem_product.mp hp).1) (fun _ hp => nu _ (mem_product.mp hp).2) (by
      intro p hp q hq diff
      obtain ⟨h1,h2,neq⟩ := mem_offDiag.mp hp
      obtain ⟨h3,h4,_⟩ := mem_offDiag.mp hq
      have delta : base p.2-base p.1≠0 := by
        intro hz
        have hnorm := (good h1 h2 neq).1
        apply hnorm
        dsimp only [base,pinBase] at hz
        nlinarith [norm_nonneg (V p.1),norm_nonneg (V p.2)]
      apply projection_pair_cap _ (U p.1) (U p.2) (U q.1) (U q.2)
        (base p.2-base p.1) (base q.2-base q.1) (nU _ h1) (nU _ h2) (Or.inl delta)
      · by_cases same : p.2=q.2
        · exact Or.inr ⟨congrArg U same,fun h => diff (Prod.ext (injectU h) same)⟩
        · exact Or.inl (coeff_independent r hr _ _ (good h2 h4 same).2)
      · intro z hz
        apply pinned
        simpa only [proj] using (mem_filter.mp hz).2.1
      · intro z hz
        apply pinned
        simpa only [proj] using (mem_filter.mp hz).2.2)
  have fibre (y : Circle) (hy : y ∈ Y) (x : Circle) (_hx : x∈X) : (X.filter (fun z => L z y=L x y)).card ≤ 2 := by
    let W := X.filter (fun z => L z y=L x y)
    let f := fun z : Circle => (r:ℂ)*(z:ℂ)
    have inj : Function.Injective f := fun _ _ eq =>
      Circle.ext (mul_left_cancel₀ (by exact_mod_cast hr.ne' : (r:ℂ)≠0) eq)
    rw [← card_image_of_injective W inj]
    apply le_trans _ (circle_degree (W.image f) r (by
      intro z hz; obtain ⟨w,hw,rfl⟩ := mem_image.mp hz; simp [f,norm_mul,Circle.norm_coe,abs_of_pos hr])
      (V y) (offY y hy) (L x y))
    apply card_le_card
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    refine mem_filter.mpr ⟨mem_image_of_mem _ hw,?_⟩
    change sqDist (V y) ((r:ℂ)*(w:ℂ))=L x y
    rw [pin_projection]
    exact (pin_projection_reversed o r t w y).symm.trans (mem_filter.mp hw).2
  have total := collisions_off_diagonal X Y L 2 fibre
  have off : Y.offDiag.card ≤ Y.card*Y.card := (card_le_card (show Y.offDiag ⊆ Y ×ˢ Y from
    fun p h => mem_product.mpr ⟨(mem_offDiag.mp h).1,(mem_offDiag.mp h).2.1⟩)).trans_eq (card_product _ _)
  rw [show C.card=X.card*X.card from card_product ..] at inc
  apply total.trans
  apply Nat.add_le_add_right
  simp only [proj] 
  exact inc.trans (Nat.add_le_add_left (Nat.mul_le_mul_right 4 (Nat.mul_le_mul_right (s*s) off)) _)

end
end Erdos132
end

section
-- Erdos132.TwoCircleDistances
namespace Erdos132
open Finset
noncomputable section
open Classical

private theorem remove_one_value {α β : Type*} (S : Finset α) (f : α → β) (v : β)
    (inj : Function.Injective f) : S.card ≤ (S.filter (fun z => f z≠v)).card+1 := by
  have partition := card_filter_add_card_filter_not (s:=S) (fun z => f z≠v)
  have small : (S.filter (fun z => ¬ f z≠v)).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    exact inj ((not_not.mp (mem_filter.mp hx).2).trans (not_not.mp (mem_filter.mp hy).2).symm)
  omega

private theorem radius_phase (o : ℂ) (r : ℝ) (q : ℂ) (rad : dist q o=r) :
    (r:ℂ)*(phase (q-o):ℂ)=q-o := by
  rw [←rad,dist_eq_norm]
  exact Complex.norm_mul_exp_arg_mul_I _

private theorem circle_phases_count (A : Finset ℂ) (o : ℂ) (r : ℝ)
    (rad : ∀ a ∈ A, dist a o=r) : (A.image (fun a => phase (a-o))).card=A.card := by
  apply card_image_of_injOn
  intro x hx y hy eq
  have same := congrArg (fun z : Circle => (r:ℂ)*(z:ℂ)) eq
  change (r:ℂ)*(phase (x-o):ℂ)=(r:ℂ)*(phase (y-o):ℂ) at same
  rwa [radius_phase o r x (rad _ hx),radius_phase o r y (rad _ hy),sub_left_inj] at same

/- Two nonconcentric circles determine at least a constant times n^(4/3)
cross-distances for two equal-size samples. The degree bounds use only
unit-circle algebra, interval partitions and Cauchy–Schwarz. -/
theorem two_circles_input :
    ∃ C : ℕ, 0 < C ∧ ∀ (A B : Finset ℂ) (o p : ℂ) (r t : ℝ),
      o≠p → 0 < r → 0 < t → Disjoint A B → A.card=B.card →
      (∀ a ∈ A, dist a o=r) → (∀ b ∈ B, dist b p=t) →
      A.card^4 ≤ C*(lengths A B).card^3 := by
  let K : ℕ := (10*8*8^4)^3
  refine ⟨K,by decide,?_⟩
  intro A B o p r t diff hr ht _disjoint same radA radB
  let n := A.card
  by_cases many : 2 ≤ n
  swap
  · by_cases zero : n=0
    · change n^4 ≤ _; simp [zero]
    have n1 : A.card=1 := by change n=1; omega
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < B.card by omega)
    have pos : 0 < (lengths A B).card := card_pos.mpr
      ⟨_,mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩⟩
    rw [n1,one_pow]
    exact Nat.mul_pos (by decide) (pow_pos pos _)
  let d := o-p
  let X₀ := A.image (fun a => phase (a-o))
  let Y₀ := B.image (fun b => phase (b-p))
  let X := X₀.filter (fun x => circlePoint d r x≠0)
  let Y := Y₀.filter (fun y => pinVector d t y≠0)
  have nx : X₀.card=n := circle_phases_count _ _ _ radA
  have ny : Y₀.card=n := (circle_phases_count _ _ _ radB).trans same.symm
  have xi : Function.Injective (circlePoint d r) := fun _ _ eq =>
    Circle.ext (mul_left_cancel₀ (by exact_mod_cast hr.ne' : (r:ℂ)≠0) (add_left_cancel eq))
  have yi : Function.Injective (pinVector d t) := fun _ _ eq =>
    Circle.ext (mul_left_cancel₀ (by exact_mod_cast ht.ne' : (t:ℂ)≠0) (sub_left_inj.mp eq))
  have xs := remove_one_value X₀ (circlePoint d r) 0 xi
  have ys := remove_one_value Y₀ (pinVector d t) 0 yi
  change X₀.card ≤ X.card+1 at xs
  change Y₀.card ≤ Y.card+1 at ys
  obtain ⟨S,sub,dense,clean⟩ := thin_circle_parameters Y d t (sub_ne_zero.mpr diff) ht
    (fun y hy => (mem_filter.mp hy).2)
  let L := crossSquared d r t
  let E := distanceCollisions X S L
  let D := ((X ×ˢ S).image (fun z => L z.1 z.2)).card
  have xcap : X.card ≤ n := (card_filter_le ..).trans_eq nx
  have scap : S.card ≤ n := (card_le_card sub).trans ((card_filter_le ..).trans_eq ny)
  have energy : (X.card*S.card)^2 ≤ D*E := palette_times_collisions X S L
  have subset : (X ×ˢ S).image (fun z => L z.1 z.2) ⊆ (lengths A B).image (·^2) := by
    intro w hw
    obtain ⟨⟨x,y⟩,hm,rfl⟩ := mem_image.mp hw
    obtain ⟨hx,hy⟩ := mem_product.mp hm
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (mem_filter.mp hx).1
    obtain ⟨b,hb,rfl⟩ := mem_image.mp (mem_filter.mp (sub hy)).1
    refine mem_image.mpr ⟨dist a b,mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩,?_⟩
    dsimp only [L,crossSquared,circlePoint,sqDist,d]
    rw [radius_phase _ _ _ (radA _ ha),radius_phase _ _ _ (radB _ hb)]
    rw [dist_eq_norm,dist_eq_norm]
    congr 2; ring
  have palette : D ≤ (lengths A B).card := (card_le_card subset).trans card_image_le
  have grid (s : ℕ) (hs : 0 < s) : E ≤ 8*n^2*(n/s+1+s^2) := by
    have h := nonconcentric_collisions X S d r t hr ht (fun x hx => (mem_filter.mp hx).2)
      (fun y hy => (mem_filter.mp (sub hy)).2) clean s hs
    apply h.trans
    calc
      _ ≤ n^2*((n/s+1)*2+(n/s+1)*2) + n^2*(s*s)*4 + n^2*2 := by
        simp only [pow_two]
        gcongr <;> first | exact xcap | exact scap
      _ ≤ _ := by nlinarith only [Nat.zero_le (n^2*(n/s)),Nat.zero_le (n^2*s^2),Nat.zero_le (n^2)]
  have result := cube_bound_from_grid (n:=n) (c:=8) (k:=8) (by omega) (by omega : n ≤ 8*X.card)
    (by omega : n ≤ 8*S.card) energy grid
  exact result.trans (Nat.mul_le_mul_left K (Nat.pow_le_pow_left palette 3))


end
end Erdos132
end

section
-- Section8.Budget
namespace Erdos132
open Finset
noncomputable section
open Classical

def Good (H : EarlierSections) (w i j : ℕ) : Prop :=
  i ≠ j ∧ (palette H.R H.z (block w i) (block w j)).card ≤ H.K*w

def badPairs (H : EarlierSections) (b w : ℕ) : Finset (ℕ × ℕ) :=
  (range b ×ˢ range b).filter fun q => ¬Good H w q.1 q.2

private theorem charge_bound {α β : Type*} [DecidableEq β] (F : Finset α) (B : Finset β)
    (tiles : α → Finset β) (cost : β → ℕ) (cover : ∀ f ∈ F, tiles f ⊆ B)
    (overlap : ∀ z ∈ B, (F.filter (fun f => z ∈ tiles f)).card ≤ 9) :
    (∑ f ∈ F, ∑ z ∈ tiles f, cost z) ≤ 9*∑ z ∈ B, cost z := by
  have row (f) (hf : f ∈ F) :
      (∑ z ∈ tiles f, cost z) = ∑ z ∈ B, if z ∈ tiles f then cost z else 0 := by
    rw [← sum_filter]
    congr 1
    ext z
    simp only [mem_filter]
    exact ⟨fun hz => ⟨cover f hf hz,hz⟩,And.right⟩
  calc _ = ∑ f ∈ F, ∑ z ∈ B, if z ∈ tiles f then cost z else 0 := sum_congr rfl row
       _ = ∑ z ∈ B, ∑ f ∈ F, if z ∈ tiles f then cost z else 0 := sum_comm
       _ ≤ _ := by
        rw [mul_sum]
        apply sum_le_sum
        intro z hz
        simpa only [←sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id] using
          (Nat.mul_le_mul_right (cost z) (overlap z hz))

private theorem fringe_bound (b : ℕ) (bad : Finset (ℕ×ℕ))
    (belongs : bad ⊆ range b ×ˢ range b)
    (marginal : ∀ p ∈ bad, p.1=0 ∨ b ≤ p.1+1 ∨ p.2=0 ∨ b ≤ p.2+1 ∨
      (p.1 < p.2+3 ∧ p.2 < p.1+3)) : bad.card ≤ 9*b := by
  let E : Finset ℕ := {0,b-1}
  let band := (range b ×ˢ range b).filter (fun p => p.1 < p.2+3 ∧ p.2 < p.1+3)
  have sub : bad ⊆ ((E ×ˢ range b) ∪ (range b ×ˢ E)) ∪ band := by
    intro p hp
    obtain ⟨i,j⟩ := mem_product.mp (belongs hp)
    have bi := mem_range.mp i; have bj := mem_range.mp j
    rcases marginal p hp with h|h|h|h|h
    · exact mem_union_left _ (mem_union_left _ (mem_product.mpr ⟨by simp [E,h],j⟩))
    · have eq : p.1=b-1 := by omega
      exact mem_union_left _ (mem_union_left _ (mem_product.mpr ⟨by simp [E,eq],j⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨i,by simp [E,h]⟩))
    · have eq : p.2=b-1 := by omega
      exact mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨i,by simp [E,eq]⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨belongs hp,h⟩)
  have width : band.card ≤ (range b ×ˢ range 5).card := by
    apply card_le_card_of_injOn (fun q : ℕ×ℕ => (q.1,q.2+2-q.1))
    · intro q h
      obtain ⟨mem,x,y⟩ := mem_filter.mp h
      exact mem_product.mpr ⟨(mem_product.mp mem).1,mem_range.mpr (by dsimp; omega)⟩
    · intro q h t ht eq
      obtain ⟨_,q1,q2⟩ := mem_filter.mp h
      obtain ⟨_,t1,t2⟩ := mem_filter.mp ht
      obtain ⟨first,last⟩ := Prod.mk.inj eq
      exact Prod.ext first (by omega)
  have ce : E.card ≤ 2 := by simpa [E] using (Finset.card_insert_le 0 ({b-1} : Finset ℕ))
  have a := card_union_le (E ×ˢ range b) (range b ×ˢ E)
  have c := card_union_le ((E ×ˢ range b) ∪ (range b ×ˢ E)) band
  have h := card_le_card sub
  simp only [card_product,card_range] at a width
  have e1 := Nat.mul_le_mul_right b ce; have e2 := Nat.mul_le_mul_left b ce
  omega

theorem paddedEstimate (H : EarlierSections) {b w : ℕ} (hw : 0 < w)
    (hN : b*w ≤ H.L) (hL : H.L ≤ 2*(b*w)) (hb : 10^6 ≤ b) :
    1000*(badPairs H b w).card < b^2 := by
  let B := badPairs H b w
  let eligible (p : ℕ×ℕ) := 0 < p.1 ∧ p.1+1 < b ∧ 0 < p.2 ∧ p.2+1 < b ∧
      (p.1+3 ≤ p.2 ∨ p.2+3 ≤ p.1)
  let I := B.filter eligible
  let tiles (p : ℕ×ℕ) := pad H.L w p.1 ×ˢ pad H.L w p.2
  have legal {p : ℕ×ℕ} (h : p ∈ B) : p ∈ range b ×ˢ range b :=
    (mem_filter.mp h).1
  have boundary : (B \ I).card ≤ 9*b := by
    apply fringe_bound b _ (fun p h => legal (mem_sdiff.mp h).1)
    intro p h
    obtain ⟨hp,out⟩ := mem_sdiff.mp h
    have ne : ¬eligible p := fun e => out (mem_filter.mpr ⟨hp,e⟩)
    dsimp only [eligible] at ne
    omega
  have lower (p : ℕ×ℕ) (hp : p∈I) : H.K*w*w ≤ ∑ z ∈ tiles p, H.weight z := by
    obtain ⟨bad,apart⟩ := mem_filter.mp hp
    obtain ⟨oi,ei,oj,ej,separated⟩ := apart
    have dist : p.1≠p.2 := by omega
    have high : H.K*w < (palette H.R H.z (block w p.1) (block w p.2)).card := by
      by_contra! h
      exact (mem_filter.mp bad).2 ⟨dist,h⟩
    calc H.K*w*w = w*(H.K*w) := Nat.mul_comm .. 
         _ ≤ _ := (Nat.mul_le_mul_left w (show H.K*w ≤ (palette H.R H.z (block w p.1) (block w p.2)).card-1 by omega)).trans
           (H.corner w _ _ hw oi oj ((Nat.mul_le_mul_right w ei).trans hN)
             ((Nat.mul_le_mul_right w ej).trans hN) separated)
  have upper := charge_bound I (range H.L ×ˢ range H.L) tiles H.weight
    (fun p _ z hz => mem_product.mpr ⟨(mem_filter.mp (mem_product.mp hz).1).1,
      (mem_filter.mp (mem_product.mp hz).2).1⟩) (by
      intro z _
      let box (x : ℕ) := Icc (x/w-1) (x/w+1)
      have center {x i : ℕ} (h : x ∈ pad H.L w i) : i ∈ box x := by
        obtain ⟨_,l,r⟩ := mem_filter.mp h
        apply mem_Icc.mpr; omega
      have cn (x : ℕ) : (box x).card ≤ 3 := by simp [box,Nat.card_Icc]; omega
      have incl : I.filter (fun p => z ∈ tiles p) ⊆ box z.1 ×ˢ box z.2 := by
        intro p h
        obtain ⟨l,r⟩ := mem_product.mp (mem_filter.mp h).2
        exact mem_product.mpr ⟨center l,center r⟩
      exact (card_le_card incl).trans (by rw [card_product]; exact Nat.mul_le_mul (cn _) (cn _)))
  have scale : I.card*(H.K*w*w) ≤ 9*(4*H.L*H.m) :=
    (by simpa using sum_le_sum lower : I.card*(H.K*w*w) ≤ _).trans
      (upper.trans (Nat.mul_le_mul_left 9 H.variation))
  have mass : H.m ≤ H.density * H.L := by have := H.chain.1; have := H.rankCount; omega
  have budget := Nat.mul_le_mul hL (mass.trans (Nat.mul_le_mul_left H.density hL))
  have fixed := H.constants.1
  have ample : 1000000*I.card ≤ 144*b^2 := by
    have scaleK := Nat.mul_le_mul_left (I.card*w^2) fixed
    apply Nat.le_of_mul_le_mul_right (c:=H.density*w^2) _ (Nat.mul_pos H.positive.2.1 (pow_pos hw _))
    nlinarith only [scale,scaleK,budget]
  have sizes := card_sdiff_add_card_eq_card (show I ⊆ B from filter_subset ..)
  change 1000*B.card < b^2
  have large := Nat.mul_le_mul_right b hb
  have bp : b > 0 := by omega
  nlinarith only [sizes,boundary,ample,large,bp]

end
end Erdos132
end

section
-- Section8.Scale
namespace Erdos132
open Finset
noncomputable section
open Classical

def groupAt (H : EarlierSections) (w i : ℕ) (a : ℝ) := (block w i).filter (H.R · = a)
def Rich (H : EarlierSections) (k w i : ℕ) := ∃ a : ℝ, w ≤ k*(groupAt H w i a).card
def richSet (H : EarlierSections) (k b w : ℕ) := (range b).filter (Rich H k w)
def lights (H : EarlierSections) (b w : ℕ) := (range b).filter fun i => ¬Rich H H.E w i

theorem group_cap (H : EarlierSections) {b w i : ℕ} (hi : i < b) (fit : b*w ≤ H.L) (a : ℝ) :
    4000000*(2*H.E)*H.density*(groupAt H w i a).card ≤ H.n :=
  (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _
    (block_in ((Nat.mul_le_mul_right w hi).trans fit))))).trans (H.occupancy a)

/- In a binary subdivision, descend through dim nodes until the first level
at which the predicate holds. The argument only needs the leaf predicate. -/
private theorem frontier (level : ℕ → ℕ → Prop) (depth b : ℕ)
    (top : ¬level b (2^depth)) (leaves : level (b*2^depth) 1) :
    ∃ k v, 0 < v ∧ k*(2*v)=b*2^depth ∧ ¬level k (2*v) ∧ level (2*k) v := by
  induction depth generalizing b with
  | zero => exact (top (by simpa using leaves)).elim
  | succ n ih =>
    by_cases h : level (2*b) (2^n)
    · exact ⟨b,2^n,by positivity,by ring,by simpa [pow_succ'] using top,h⟩
    · have eq : (2*b)*2^n=b*2^(n+1) := by ring
      obtain ⟨k,v,pos,vol,dark,bright⟩ := ih (2*b) h (eq.symm ▸ leaves)
      exact ⟨k,v,pos,vol.trans eq,dark,bright⟩

private theorem ascend (H : EarlierSections) {b v : ℕ} (pos : 0 < v) :
    (richSet H H.E (2*b) v).card ≤ 2*(richSet H (2*H.E) b (2*v)).card := by
  let kids := richSet H H.E (2*b) v
  let parents := richSet H (2*H.E) b (2*v)
  have parent (j) (hj : j ∈ kids) : j/2 ∈ parents := by
    obtain ⟨inRange,a,weight⟩ := mem_filter.mp hj
    have idx := mem_range.mp inRange
    have maps : block v j ⊆ block (2*v) (j/2) := by
      intro x hx
      apply (member_block (show 0 < 2*v by omega)).mpr
      rw [Nat.mul_comm 2 v,←Nat.div_div_eq_div_mul,(member_block pos).mp hx]
    have cap := Nat.mul_le_mul_left H.E (card_le_card (filter_subset_filter (H.R · = a) maps))
    change H.E*(groupAt H v j a).card ≤ H.E*(groupAt H (2*v) (j/2) a).card at cap
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),a,by nlinarith only [weight,cap]⟩
  have cover : kids ⊆ parents.biUnion (fun j => block 2 j) := fun j hj =>
    mem_biUnion.mpr ⟨j/2,parent j hj,(member_block (by decide : 0 < 2)).mpr rfl⟩
  exact (card_le_card cover).trans (card_biUnion_le.trans (by simp [parents,Nat.mul_comm]))

private theorem dark_cost (H : EarlierSections) {w b} (pos : 0 < w) (fit : b*w ≤ H.L) :
    (lights H b w).card ≤ (changes H.R H.L).card := by
  have one : 1 ≤ H.E := by have := H.constants.2.1; have := H.positive.2.2.2.1; omega
  have pays (i) (hi : i ∈ lights H b w) :
      ∃ p ∈ changes H.R H.L, p/w=i := by
    obtain ⟨inRange,dark⟩ := mem_filter.mp hi
    have full := (Nat.mul_le_mul_right w (mem_range.mp inRange)).trans fit
    have changesHere : ∃ d, d < w ∧ H.R (i*w+d)≠H.R (i*w) := by
      by_contra! flat
      apply dark
      refine ⟨H.R (i*w),?_⟩
      have eq : groupAt H w i (H.R (i*w)) = block w i := by
        apply filter_eq_self.mpr
        intro x hx
        obtain ⟨lo,up⟩ := mem_Ico.mp hx
        rw [Nat.add_mul,one_mul] at up
        simpa [Nat.add_sub_of_le lo] using flat (x-i*w) (by omega)
      rw [eq,card_block]
      simpa using Nat.mul_le_mul_right w one
    let n := Nat.find changesHere
    obtain ⟨bound,first⟩ := Nat.find_spec changesHere
    change n < w at bound
    change H.R (i*w+n)≠H.R (i*w) at first
    have positive : 0 < n := by
      by_contra! h
      have en : n=0 := by omega
      rw [en,Nat.add_zero] at first
      exact first rfl
    have prev : H.R (i*w+(n-1))=H.R (i*w) := by
      by_contra h
      have below := Nat.find_min' changesHere (show n-1 < w ∧ _ from ⟨by omega,h⟩)
      change n ≤ n-1 at below
      omega
    let p := i*w+(n-1)
    have inc : p+1=i*w+n := by dsimp [p]; omega
    have inside : p+1 < (i+1)*w := by rw [inc,Nat.add_mul,one_mul]; omega
    have lim := inside.trans_le full
    refine ⟨p,mem_filter.mpr ⟨mem_range.mpr (by omega),lim,?_⟩,(member_block pos).mp ?_⟩
    · rw [inc]; exact fun eq => first (eq.symm.trans prev)
    · exact mem_Ico.mpr ⟨Nat.le_add_right ..,by omega⟩
  exact (card_le_card (show lights H b w ⊆ (changes H.R H.L).image (·/w) from
    fun i hi => mem_image.mpr (pays i hi))).trans card_image_le

set_option maxHeartbeats 1200000 in
theorem chosenScale (H : EarlierSections) :
    ∃ b w : ℕ, 0 < w ∧ H.H₀ < w ∧ 10^6 ≤ b ∧ b*w ≤ H.L ∧ H.L ≤ 2*(b*w) ∧
      b ≤ 2*(richSet H (2*H.E) b w).card ∧ b ≤ 2*(lights H b w).card := by
  obtain ⟨hn,hd,_,hk,_⟩ := H.positive
  have Epos : 0 < H.E := by have := H.constants.2.1; omega
  obtain ⟨density,changeLimit⟩ := H.chain
  have alive : H.L≠0 := by intro z; simp [z] at density; omega
  let n := H.L.log2
  let N := 2^n
  have fits : N ≤ H.L := Nat.log2_self_le alive
  have trim : H.L < 2*N := by
    simpa [N,pow_succ'] using (Nat.log2_lt alive).mp (show H.L.log2 < n+1 from Nat.lt_succ_self _)
  have Npos : 0 < N := pow_pos (by decide) _
  let level b w := b ≤ 2*(richSet H H.E b w).card
  have root : ¬level 1 N := by
    intro hit
    change 1 ≤ 2*(richSet H H.E 1 N).card at hit
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (richSet H H.E 1 N).card by omega)
    obtain ⟨inRange,a,mass⟩ := mem_filter.mp hi
    have cap := group_cap H (mem_range.mp inRange) (by simpa using fits : 1*N ≤ H.L) a
    have lower := Nat.mul_le_mul_left (8000000*H.density) mass
    have upper := Nat.mul_lt_mul_of_pos_left trim hd
    nlinarith only [cap,lower,upper,density,Nat.mul_pos hd Npos]
  have leaf : level (1*2^n) 1 := by
    have eq : richSet H H.E (1*2^n) 1 = range (1*2^n) := by
      apply filter_eq_self.mpr
      intro i _
      have h : i ∈ groupAt H 1 i (H.R i) := by simp [groupAt,block]
      have nonempty := card_pos.mpr ⟨i,h⟩
      exact ⟨_,by nlinarith [Nat.mul_le_mul (show 1 ≤ H.E from Epos) nonempty]⟩
    change _ ≤ 2*(richSet H H.E _ 1).card
    rw [eq,card_range]; omega
  obtain ⟨b,v,vpos,count,dark,kids⟩ := frontier level n 1 root leaf
  let w := 2*v
  have volume : b*w=N := by simpa [w,N] using count
  have full : b*w ≤ H.L := volume ▸ fits
  have close : H.L < 2*(b*w) := volume ▸ trim
  have bpos : 0 < b := by
    by_contra! h
    have z : b=0 := by omega
    rw [z,Nat.zero_mul] at volume
    omega
  have wpos : 0 < w := by dsimp [w]; omega
  have rich : b ≤ 2*(richSet H (2*H.E) b w).card := by
    change 2*b ≤ 2*(richSet H H.E (2*b) v).card at kids
    have h := ascend H (b:=b) vpos
    change _ ≤ 2*(richSet H (2*H.E) b w).card at h
    omega
  have lightsCount : b ≤ 2*(lights H b w).card := by
    change ¬b ≤ 2*(richSet H H.E b w).card at dark
    have partition := card_filter_add_card_filter_not (s:=range b) (Rich H H.E w)
    change (richSet H H.E b w).card+(lights H b w).card=(range b).card at partition
    rw [card_range] at partition; omega
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (richSet H (2*H.E) b w).card by omega)
  obtain ⟨atBlock,a,enough⟩ := mem_filter.mp hi
  have cap := group_cap H (mem_range.mp atBlock) full a
  have ub := Nat.mul_lt_mul_of_pos_left close hd
  have capital := Nat.mul_le_mul_left (4000000*H.density) enough
  have many : 4000000*(H.density*w) < (2*b)*(H.density*w) := by
    nlinarith only [cap,ub,capital,density]
  have nb := Nat.lt_of_mul_lt_mul_right many
  have width : H.H₀ < w := by
    have low := dark_cost H wpos full
    have h : b ≤ 2*(changes H.R H.L).card := by omega
    have nonempty : 0 < (changes H.R H.L).card := by omega
    by_contra! lowW
    have vw := Nat.mul_le_mul h lowW
    have hs := Nat.mul_lt_mul_of_pos_left H.scaleRoom.2 nonempty
    have vv := Nat.mul_le_mul_left (2*H.density) vw
    nlinarith only [density,changeLimit,ub,hs,vv,Nat.zero_le ((changes H.R H.L).card*H.H₀*H.density)]
  exact ⟨b,w,wpos,width,by omega,full,close.le,rich,lightsCount⟩

end
end Erdos132
end

section
-- Section8.Overlap
namespace Erdos132

theorem parameter_rigidity {a b c e : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 < e)
    (h : (a^2+b^2,a*b) = (c^2+e^2,c*e)) : (a=c ∧ b=e) ∨ (a=e ∧ b=c) := by
  obtain ⟨norm,prod⟩ := Prod.mk.inj h
  have totals : a+b=c+e := (sq_eq_sq₀ (by linarith) (by linarith)).mp
    (by nlinarith only [norm,prod])
  have spans : (a-b)^2=(c-e)^2 := by nlinarith only [norm,prod]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp spans with forward | backward
  · exact Or.inl ⟨by linarith,by linarith⟩
  · exact Or.inr ⟨by linarith,by linarith⟩

end Erdos132
namespace Erdos132
open Finset
open scoped Pointwise
noncomputable section
open Classical

theorem compareTables {H I J P Q a b c e w}
    (hi : Rim H I a) (hj : Rim H J b) (hp : Rim H P c) (hq : Rim H Q e)
    (ri : Ranked H I) (rj : Ranked H J) (rp : Ranked H P) (rq : Ranked H Q)
    (hw : H.H₀ < w) (jd : w ≤ H.D*J.card) (qd : w ≤ H.D*Q.card)
    (ij : (palette H.R H.z I J).card ≤ H.K*w) (pq : (palette H.R H.z P Q).card ≤ H.K*w)
    (neq : (a^2+b^2,a*b) ≠ (c^2+e^2,c*e)) :
    (palette H.R H.z I J ∩ palette H.R H.z P Q).card ≤ w/H.M^4 := by
  apply (Nat.le_div_iff_mul_le (pow_pos H.positive.2.2.2.2 4)).mpr
  rw [Nat.mul_comm]
  have hk := H.positive.2.2.2.1
  have hd : 0 < H.D := by have := H.constants.2.2.2.2.1; have := H.positive.2.2.2.2; omega
  let coef (x y : ℝ) : ℂ := ((-2*x*y : ℝ) : ℂ)
  have normC (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : ‖coef x y‖=2*x*y := by
    simp only [coef,Complex.norm_real,Real.norm_eq_abs]
    rw [abs_of_neg (by nlinarith [mul_pos hx hy] : -2*x*y < 0)]
    ring
  have nz (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : coef x y≠0 := by
    apply norm_ne_zero_iff.mp
    rw [normC x y hx hy]; positivity
  have diff : a^2+b^2≠c^2+e^2 ∨ ‖coef a b‖≠‖coef c e‖ := by
    rw [normC _ _ hi.pos hj.pos,normC _ _ hp.pos hq.pos]
    by_contra! bad
    exact neq (Prod.ext bad.1 (by linarith [bad.2]))
  have witness {I J a b} (l : Rim H I a) (r : Rim H J b)
      {t} (ht : t ∈ palette H.R H.z I J) :
      ∃ z ∈ I.image H.z / J.image H.z, t=a^2+b^2+(coef a b*(z:ℂ)).re := by
    rw [←angle_image l r] at ht
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    exact ⟨z,hz,by simp [table,coef,Complex.mul_re]; ring⟩
  apply compare_finite_tables _ _ _ _ _ _ _ _ _ (nz _ _ hi.pos hj.pos) (nz _ _ hp.pos hq.pos)
    diff w ((2*H.K*H.D)^2) (2*H.K) H.D (H.M^4) (by omega) (by positivity)
    (by positivity) (H.phaseScale.trans hw.le) (hj.phases.symm ▸ jd) (hq.phases.symm ▸ qd) rj rq
  · exact (quotient_bound hi hj).trans (by nlinarith only [ij])
  · exact (quotient_bound hp hq).trans (by nlinarith only [pq])
  · exact fun _ ht => ⟨witness hi hj (mem_inter.mp ht).1,witness hp hq (mem_inter.mp ht).2⟩

/- Positive radii are determined up to order by the table parameters. -/
end
end Erdos132
end

section
-- Section8.Colours
namespace Erdos132
open Finset
noncomputable section
open Classical

def colours (H : EarlierSections) (w i : ℕ) := (block w i).image H.R

theorem table_error_room (H : EarlierSections) (w : ℕ) : H.M^4*(w/H.M^4) ≤ w :=
  Nat.mul_div_le .. 

def kept (H : EarlierSections) (w i : ℕ) :=
  (colours H w i).filter (fun a => w ≤ 4*H.M*(groupAt H w i a).card)

theorem rim_of_colour {H w i a} (endBlock : (i+1)*w ≤ H.L) (h : a ∈ colours H w i) :
    Rim H (groupAt H w i a) a := by
  obtain ⟨x,hx,eq⟩ := mem_image.mp h
  exact ⟨⟨x,mem_filter.mpr ⟨hx,eq⟩⟩,(filter_subset ..).trans (block_in endBlock),
    fun _ h => (mem_filter.mp h).2⟩

theorem colour_of_rich {H k w i a} (hw : 0 < w) (size : w ≤ k*(groupAt H w i a).card) :
    a ∈ colours H w i := by
  have existsPoint : (groupAt H w i a).Nonempty := by
    by_contra! empty; simp [empty] at size; omega
  obtain ⟨p,hp⟩ := existsPoint
  exact mem_image.mpr ⟨p,(mem_filter.mp hp).1,(mem_filter.mp hp).2⟩

theorem rank_in_blocks {H w i j a c} (di : (i+1)*w ≤ H.L) (dj : (j+1)*w ≤ H.L)
    (hw : 0 < w) (ha : w ≤ H.D*(groupAt H w i a).card) (hc : w ≤ H.D*(groupAt H w j c).card)
    (hg : Good H w i j) : Ranked H (groupAt H w i a) := by
  apply angularRank (rim_of_colour di (colour_of_rich hw ha)) (rim_of_colour dj (colour_of_rich hw hc)) ha hc
  exact (card_le_card (palette_mono H (filter_subset ..) (filter_subset ..))).trans hg.2

theorem few_colours {H w i j c} (di : (i+1)*w ≤ H.L) (dj : (j+1)*w ≤ H.L)
    (hw : H.H₀ < w) (hc : w ≤ (2*H.E)*(groupAt H w j c).card)
    (rank : Ranked H (groupAt H w j c)) (good : Good H w i j) : (colours H w i).card < H.M := by
  by_contra! large
  obtain ⟨A,inside,count⟩ := exists_subset_card_eq large
  let J := groupAt H w j c
  let V := palette H.R H.z (block w i) (block w j)
  have partner := rim_of_colour dj (colour_of_rich (Nat.zero_lt_of_lt hw) hc)
  choose! point member rad using fun a (h : a ∈ A) => mem_image.mp (inside h)
  let T (a : ℝ) := palette H.R H.z {point a} J
  have atom (a) (ha : a∈A) : Rim H {point a} a := by
    refine ⟨singleton_nonempty _,singleton_subset_iff.mpr (block_in di (member a ha)),?_⟩
    simpa using rad a ha
  have cover (a) (ha : a∈A) : T a ⊆ V :=
    palette_mono H (singleton_subset_iff.mpr (member a ha)) (filter_subset ..)
  have res (a) (ha : a∈A) : (T a).card ≤ H.K*w := (card_le_card (cover a ha)).trans good.2
  have sep (a) (ha : a∈A) (d) (hd : d∈A) (ne : a≠d) : (T a ∩ T d).card ≤ w/H.M^4 := by
    have big : w ≤ H.D*J.card := hc.trans (Nat.mul_le_mul_right _ H.constants.2.2.2.1)
    apply compareTables (atom _ ha) partner (atom _ hd) partner (single_ranked H _) rank
      (single_ranked H _) rank hw big big (res _ ha) (res _ hd)
    intro eq
    have prod := congrArg Prod.snd eq
    exact ne (mul_right_cancel₀ partner.pos.ne' prod)
  have upper := overlap_in A T V _ cover sep
  have mass (a) (ha : a∈A) : w ≤ (4*H.E)*(T a).card := by
    have twice := palette_right (atom _ ha) partner
    have scale := Nat.mul_le_mul_left (2*H.E) twice
    change J.card ≤ (T a).card*2 at twice
    exact hc.trans (by nlinarith only [scale])
  have lower := sum_floor A (fun a => 4*H.E*(T a).card) w mass
  rw [←mul_sum,count] at lower
  rw [count] at upper
  have mp := H.positive.2.2.2.2
  have powers : H.M^2 ≤ H.M^4 := Nat.pow_le_pow_right mp (by decide)
  have floor : H.M^2*(w/H.M^4) ≤ w :=
    (Nat.mul_le_mul_right _ powers).trans (by simpa [Nat.mul_comm] using Nat.div_mul_le_self w (H.M^4))
  have total := lower.trans (Nat.mul_le_mul_left (4*H.E) (upper.trans (Nat.add_le_add good.2 floor)))
  have growth := H.constants.2.2.1
  have positive := H.positive.2.2.2.1
  have step : 4*H.E*(H.K+1) < H.M := by
    nlinarith only [growth,Nat.mul_le_mul_left H.E positive]
  have bad := Nat.mul_lt_mul_of_pos_right step (Nat.zero_lt_of_lt hw)
  nlinarith only [bad,total]

theorem retained_mass {H w i} (hw : 0 < w) (dark : ¬Rich H H.E w i)
    (few : (colours H w i).card < H.M) :
    3*w ≤ 4*∑ a ∈ kept H w i, (groupAt H w i a).card ∧ 3*H.E ≤ 4*(kept H w i).card := by
  let S := colours H w i
  let K := kept H w i
  let f (a) := (groupAt H w i a).card
  have partition : (∑ a ∈ S, f a)=w := by
    have h := (card_eq_sum_card_image H.R (block w i)).symm
    simpa only [S,f,colours,groupAt,block,Nat.card_Ico,Nat.add_mul,one_mul,Nat.add_sub_cancel_left] using h
  have sub : K⊆S := filter_subset ..
  have sumBoth := sum_sdiff sub (f:=f)
  have low (a) (h : a∈S \ K) : (4*H.M)*f a ≤ w := by
    have e := mem_sdiff.mp h
    exact (lt_of_not_ge (fun large => e.2 (mem_filter.mpr ⟨e.1,large⟩))).le
  have tail := sum_cap (S \ K) (fun a => 4*H.M*f a) w low
  rw [←mul_sum] at tail
  have size := (card_le_card (sdiff_subset : S \ K ⊆ S)).trans few.le
  have tail' := tail.trans (Nat.mul_le_mul_right w size)
  have bounded : 4*(∑ a ∈ S \ K, f a) ≤ w := by
    apply Nat.le_of_mul_le_mul_left (c:=H.M) _ H.positive.2.2.2.2
    simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using tail'
  rw [partition] at sumBoth
  have first : 3*w ≤ 4*(∑ a ∈ K,f a) := by omega
  refine ⟨first,?_⟩
  have each (a) (_ : a∈K) : H.E*f a ≤ w := (lt_of_not_ge (fun h => dark ⟨a,h⟩)).le
  have top := sum_cap K (fun a => H.E*f a) w each
  rw [←mul_sum] at top
  apply Nat.le_of_mul_le_mul_right (c:=w) _ hw
  nlinarith only [Nat.mul_le_mul_left H.E first,Nat.mul_le_mul_left 4 top]

end
end Erdos132
end

section
-- Section8.FinalCount
namespace Erdos132
open Finset
noncomputable section
open Classical

/- Attach one bit to every observed length. Equal lengths on opposite
orientations then use separate slots in a universe of size 2 |V|. -/
private theorem packing_with_bit {α β : Type*} [DecidableEq β]
    (P : Finset α) (V : Finset β) (F : α → Finset β) (bit : α → Bool) (err : ℕ)
    (sub : ∀ p ∈ P, F p ⊆ V)
    (cross : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → bit p = bit q → (F p ∩ F q).card ≤ err) :
    ∑ p ∈ P, (F p).card ≤ 2*V.card+P.card^2*err := by
  let boxes (p : α) := F p ×ˢ ({bit p} : Finset Bool)
  have sep (p) (hp : p ∈ P) (q) (hq : q ∈ P) (diff : p ≠ q) :
      (boxes p ∩ boxes q).card ≤ err := by
    by_cases same : bit p = bit q
    · have subBox : boxes p ∩ boxes q ⊆ (F p ∩ F q) ×ˢ ({bit p} : Finset Bool) := by
        intro v hv
        rcases mem_inter.mp hv with ⟨l,r⟩
        exact mem_product.mpr ⟨mem_inter.mpr ⟨(mem_product.mp l).1,(mem_product.mp r).1⟩,
          (mem_product.mp l).2⟩
      exact (card_le_card subBox).trans (by simpa using cross p hp q hq diff same)
    · have no : boxes p ∩ boxes q = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro v hv
        have l := mem_singleton.mp (mem_product.mp (mem_inter.mp hv).1).2
        have r := mem_singleton.mp (mem_product.mp (mem_inter.mp hv).2).2
        exact same (l.symm.trans r)
      simp [no]
  have bound := overlap_in P boxes (V ×ˢ (univ : Finset Bool)) err
    (fun p hp => product_subset_product (sub p hp) (subset_univ _)) sep
  simpa [boxes,Nat.mul_comm 2 V.card] using bound

private def pairBit (p : ℝ × ℝ) : Bool := decide (p.1 ≤ p.2)

private theorem distinguish {p q : ℝ × ℝ}
    (pp : 0 < p.1) (pr : 0 < p.2) (qp : 0 < q.1) (qr : 0 < q.2)
    (diff : p ≠ q) (bit : pairBit p = pairBit q) :
    (p.1^2+p.2^2,p.1*p.2) ≠ (q.1^2+q.2^2,q.1*q.2) := by
  intro eq
  apply diff
  rcases parameter_rigidity pp pr qp qr eq with h | h
  · exact Prod.ext h.1 h.2
  · by_cases lo : p.1 ≤ p.2
    · have hi : q.1 ≤ q.2 := by simpa [pairBit,lo] using bit.symm
      apply Prod.ext <;> linarith only [h.1,h.2,lo,hi]
    · have hi : ¬ q.1 ≤ q.2 := by simpa [pairBit,lo] using bit.symm
      exfalso
      linarith only [h.1,h.2,lt_of_not_ge lo,lt_of_not_ge hi]

theorem finalCount {H : EarlierSections} {w i j : ℕ} (width : H.H₀ < w)
    (endI : (i+1)*w ≤ H.L) (endJ : (j+1)*w ≤ H.L)
    (darkI : ¬Rich H H.E w i) (darkJ : ¬Rich H H.E w j)
    (fewI : (colours H w i).card < H.M) (fewJ : (colours H w j).card < H.M)
    (good : Good H w i j) : False := by
  let A := kept H w i
  let B := kept H w j
  let P := A ×ˢ B
  let V := palette H.R H.z (block w i) (block w j)
  let tiles (p : ℝ × ℝ) := palette H.R H.z (groupAt H w i p.1) (groupAt H w j p.2)
  have wpos : 0 < w := by omega
  have mass := retained_mass wpos darkI fewI
  have nB := (retained_mass wpos darkJ fewJ).2
  have Kpos := H.positive.2.2.2.1
  have Eeq := H.constants.2.1
  have acc {k : ℕ} {a : ℝ} (mem : a ∈ kept H w k) :
      w ≤ H.D*(groupAt H w k a).card :=
    (mem_filter.mp mem).2.trans (Nat.mul_le_mul_right _ H.constants.2.2.2.2.1)
  have rim {k : ℕ} {a : ℝ} (full : (k+1)*w ≤ H.L) (mem : a ∈ kept H w k) :
      Rim H (groupAt H w k a) a := rim_of_colour full (mem_filter.mp mem).1
  have rev : Good H w j i := ⟨good.1.symm,by rw [palette_swap (H:=H)]; exact good.2⟩
  have sub (p : ℝ×ℝ) : tiles p ⊆ V := palette_mono H (filter_subset ..) (filter_subset ..)
  have ranks {p : ℝ×ℝ} (hp : p ∈ P) :=
    And.intro (rank_in_blocks endI endJ wpos (acc (mem_product.mp hp).1) (acc (mem_product.mp hp).2) good)
      (rank_in_blocks endJ endI wpos (acc (mem_product.mp hp).2) (acc (mem_product.mp hp).1) rev)
  have upper := packing_with_bit P V tiles pairBit (w/H.M^4) (fun p _ => sub p) (by
    intro p hp q hq diff bit
    obtain ⟨a,b⟩ := mem_product.mp hp
    obtain ⟨c,d⟩ := mem_product.mp hq
    exact compareTables (rim endI a) (rim endJ b) (rim endI c) (rim endJ d)
      (ranks hp).1 (ranks hp).2 (ranks hq).1 (ranks hq).2 width (acc b) (acc d)
      ((card_le_card (sub p)).trans good.2) ((card_le_card (sub q)).trans good.2)
      (distinguish (rim endI a).pos (rim endJ b).pos (rim endI c).pos (rim endJ d).pos diff bit))
  have cap {k} : (kept H w k).card ≤ (colours H w k).card := card_filter_le ..
  have pairs : P.card ≤ H.M^2 := by
    simpa only [P,A,B,card_product,pow_two] using Nat.mul_le_mul (cap.trans fewI.le) (cap.trans fewJ.le)
  have errors : P.card^2*(w/H.M^4) ≤ w := by
    apply le_trans _ (table_error_room H w)
    apply Nat.mul_le_mul_right
    have prod := Nat.mul_le_mul pairs pairs
    nlinarith only [prod]
  let total := ∑ p ∈ P, (tiles p).card
  have upper' : total ≤ 2*(H.K*w)+w := upper.trans (Nat.add_le_add (Nat.mul_le_mul_left 2 good.2) errors)
  have lower : B.card*(∑ a ∈ A, (groupAt H w i a).card) ≤ total*2 := by
    calc _ = ∑ p ∈ P, (groupAt H w i p.1).card := by simp [P,sum_product,mul_sum]
         _ ≤ ∑ p ∈ P, (tiles p).card*2 := sum_le_sum (fun p hp =>
            palette_left (rim endI (mem_product.mp hp).1) (rim endJ (mem_product.mp hp).2))
         _ = total*2 := (sum_mul ..).symm
  have product := Nat.mul_le_mul nB mass.1
  change 3*H.E*(3*w) ≤ (4*B.card)*(4*∑ a ∈ A,(groupAt H w i a).card) at product
  rw [Eeq] at product
  have kw : w ≤ H.K*w := by simpa using Nat.mul_le_mul_right w Kpos
  nlinarith only [upper',lower,product,kw,wpos]

end
end Erdos132
end

section
-- Section8.Proof
namespace RarePlane
open Finset

/- Two dense sets of vertices in a graph with few forbidden ordered edges.
There is a vertex of the first set joined to a vertex of that set and to both
ends of an allowed edge of the second set. Loops need no special treatment. -/
theorem four_vertices {α : Type*} [DecidableEq α]
    (B : Finset (α × α)) (R D : Finset α) {b : ℕ}
    (budget : 1000*B.card < b^2) (rich : b ≤ 2*R.card) (dark : b ≤ 2*D.card) :
    ∃ u ∈ R, ∃ v ∈ R, ∃ i ∈ D, ∃ j ∈ D,
      (u,v) ∉ B ∧ (u,i) ∉ B ∧ (u,j) ∉ B ∧ (i,j) ∉ B := by
  classical
  have pos : 0 < b := by by_contra! zero; simp [show b=0 by omega] at budget
  have rn : R.Nonempty := card_pos.mp (by omega)
  let row (a : α) := B.filter (fun xy => xy.1=a)
  obtain ⟨u,hu,minimal⟩ := R.exists_min_image (fun a => (row a).card) rn
  have allRows : (∑ a ∈ R, (row a).card) ≤ B.card := by
    change (∑ a ∈ R, (B.filter (fun xy => xy.1=a)).card) ≤ B.card
    rw [sum_card_fiberwise_eq_card_filter]
    exact card_filter_le ..
  have least : R.card*(row u).card ≤ B.card :=
    (by simpa using (sum_le_sum minimal) : R.card*(row u).card ≤ ∑ a ∈ R, (row a).card).trans allRows
  have small : 8*(row u).card < b := by
    by_contra! inv
    have h := Nat.mul_le_mul rich inv
    nlinarith only [budget,h,least]
  let N := (row u).image Prod.snd
  have link {x : α} (out : x ∉ N) : (u,x) ∉ B := fun e =>
    out (mem_image.mpr ⟨(u,x),mem_filter.mpr ⟨e,rfl⟩,rfl⟩)
  have nc : N.card ≤ (row u).card := card_image_le
  have available : (R \ N).Nonempty := by
    apply card_pos.mp
    have := le_card_sdiff N R
    omega
  obtain ⟨v,hv⟩ := available
  let A := D \ N
  have al : b ≤ 4*A.card := by
    have h := le_card_sdiff N D
    dsimp [A]; omega
  have exterior : ¬ A ×ˢ A ⊆ B := by
    intro sub
    have h := card_le_card sub
    rw [card_product] at h
    have k := Nat.mul_le_mul al al
    nlinarith only [budget,h,k]
  obtain ⟨⟨i,j⟩,pts,edge⟩ := Finset.not_subset.mp exterior
  obtain ⟨iGood,jGood⟩ := mem_product.mp pts
  obtain ⟨hi,oi⟩ := mem_sdiff.mp iGood
  obtain ⟨hj,oj⟩ := mem_sdiff.mp jGood
  exact ⟨u,hu,v,(mem_sdiff.mp hv).1,i,hi,j,hj,link (mem_sdiff.mp hv).2,link oi,link oj,edge⟩

end RarePlane

namespace Erdos132
open Finset
noncomputable section
open Classical

/- One rich vertex supplies the angular information needed at both ends of a
dark edge. Select all four blocks together using the global edge budget. -/
theorem section8 (H : EarlierSections) : False := by
  obtain ⟨b,w,hw,large,blocks,within,trim,rich,dark⟩ := chosenScale H
  have budget := paddedEstimate H hw within trim blocks
  obtain ⟨u,hu,v,hv,i,hi,j,hj,uv,ui,uj,ij⟩ :=
    RarePlane.four_vertices (badPairs H b w) (richSet H (2*H.E) b w) (lights H b w)
      budget rich dark
  obtain ⟨um,a,ha⟩ := mem_filter.mp hu
  obtain ⟨vm,c,hc⟩ := mem_filter.mp hv
  obtain ⟨im,noI⟩ := mem_filter.mp hi
  obtain ⟨jm,noJ⟩ := mem_filter.mp hj
  have ends {x : ℕ} (hx : x ∈ range b) : (x+1)*w ≤ H.L :=
    (Nat.mul_le_mul_right w (mem_range.mp hx)).trans within
  have good {x y : ℕ} (hx : x ∈ range b) (hy : y ∈ range b)
      (notBad : (x,y) ∉ badPairs H b w) : Good H w x y := by
    by_contra h
    exact notBad (mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,h⟩)
  have reverse {x y} (edge : Good H w x y) : Good H w y x := by
    refine ⟨edge.1.symm,?_⟩
    rw [palette_swap]
    exact edge.2
  have promote (t : ℕ) : (2*H.E)*t ≤ H.D*t := Nat.mul_le_mul_right _ H.constants.2.2.2.1
  have angular := rank_in_blocks (ends um) (ends vm) hw (ha.trans (promote _))
    (hc.trans (promote _)) (good um vm uv)
  exact finalCount large (ends im) (ends jm) noI noJ
    (few_colours (ends im) (ends um) large ha angular (reverse (good um im ui)))
    (few_colours (ends jm) (ends um) large ha angular (reverse (good um jm uj)))
    (good im jm ij)

end
end Erdos132
end

section
-- Erdos132.Growth
namespace Erdos132
open Finset
noncomputable section
open Classical

/- Fixed positive chain density suffices for the block argument for any
fixed number of exceptional lengths. All thresholds are uniform in X. -/
theorem no_large_dense_chain_of_conic_sparsity (conic : AcuteNoncircleSparsity) (C t : ℕ) (hc : 0 < C) :
    ∃ N : ℕ, ∀ (X : Finset ℂ), N ≤ X.card → BoundedFailureCounts X t →
      (distances X).card ≤ X.card → ∀ H : AcuteChain X, X.card ≤ C*H.ell → False := by
  obtain ⟨circleC,_,pdz⟩ := two_circles_input
  obtain ⟨p,pk,pK,ps,threshold⟩ := select_growth_parameters (fun _ => 0) blockTableThreshold circleC C hc
  let den := 2*C*retention p.Q p.J
  let loc := 200*p.F*C*72*p.s
  let occ := 4000000*(2*p.E)*den
  obtain ⟨hJ,hQ,hden,hK,hM,hs,hF,hE⟩ := p.positive
  have denPos : 0 < den := by dsimp only [den]; positivity
  have locPos : 0 < loc := by dsimp only [loc]; positivity
  have occPos : 0 < occ := by dsimp only [occ]; positivity
  obtain ⟨locusN,locus⟩ := finite_locus_from_conic conic loc t locPos
  refine ⟨1 + C*(48*p.s*requiredBlocks p.F) + locusN + finiteCircleCutoff occ t,?_⟩
  intro X big fail rank H chainSize
  have chainLarge : 48*p.s*requiredBlocks p.F ≤ H.ell :=
    Nat.le_of_mul_le_mul_left (le_trans (by omega : C*(48*p.s*requiredBlocks p.F) ≤ X.card)
      chainSize) hc
  let b := H.ell/(2*p.s)
  obtain ⟨blocks,full,density⟩ := full_blocks hs (show H.ell ≤ 24*H.ell by omega) chainLarge
  change requiredBlocks p.F ≤ b at blocks
  change H.ell ≤ 72*(b*p.s) at density
  dsimp only [requiredBlocks] at blocks
  have xBudget : X.card ≤ (72*C)*(b*p.s) := by
    calc X.card ≤ C*H.ell := chainSize
         _ ≤ C*(72*(b*p.s)) := Nat.mul_le_mul_left C density
         _ = _ := by ring
  have onLocus (f : Quad) (nz : ∃ z, f.atPoint z≠0) :
      200*p.F*((range H.ell).filter (fun i => f.atPoint (H.P i)=0)).card ≤ b := by
    have h := locus X (by omega) fail rank H f nz
    apply Nat.le_of_mul_le_mul_right (c:=C*72*p.s) _ (by positivity)
    calc
      _ = loc*((range H.ell).filter (fun i => f.atPoint (H.P i)=0)).card := by dsimp only [loc]; ring
      _ ≤ X.card := h
      _ ≤ (72*C)*(b*p.s) := xBudget
      _ = _ := by ring
  obtain ⟨sampleRoom,productRoom,centreRoom,pdzRoom⟩ := p.sampleRoom
  have inputs := block_inputs_of_density H (D:=72*C) hs (show 100000 < b by omega) pk
    (show 0 < p.k from (show 0 < 10^12 by decide).trans_le p.kLarge)
    p.listRoom p.jLarge sampleRoom full le_rfl density (H.length_le.trans xBudget)
    (rank.trans xBudget) onLocus
  obtain ⟨Z⟩ := section7 inputs p.qEq hQ hJ productRoom centreRoom (by omega) (by omega)
    pdzRoom pdz
  obtain ⟨weight,variation,corner⟩ := polar_budget H Z
  have chainOne : H.ell ≤ retention p.Q p.J*Z.L := Z.chain.1
  have dense : 2*X.card ≤ den*Z.L := by
    calc
      _ ≤ 2*(C*H.ell) := Nat.mul_le_mul_left 2 chainSize
      _ ≤ 2*(C*(retention p.Q p.J*Z.L)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left C chainOne)
      _ = _ := by dsimp only [den]; ring
  have scale := p.scaleRoom.1
  exact section8 {
    n := 2*X.card, L := Z.L, m := (distances X).card, s := p.s
    density := den, K := p.K, E := p.E, M := p.M, D := p.D, r := p.r
    B := 0, H₀ := p.H₀, R := Z.R, z := Z.z
    positive := ⟨by omega,denPos,hs,hK,hM⟩
    constants := ⟨pK,p.constants.2⟩, scaleRoom := ⟨scale,ps⟩
    rankCount := Nat.mul_le_mul_left 2 rank
    chain := ⟨dense,Z.chain.2.trans (H.length_le.trans (by omega))⟩, points := Z.points
    occupancy := fun a => (radial_occupancy_from_circles
      (finite_circle_occupancy occ t occPos X fail (by omega)) Z H.mem H.injective a).trans (by omega)
    weight := weight, variation := variation, corner := corner
    phaseScale := threshold }

end
end Erdos132

namespace OMA.S_erdos_132
open Erdos132 Filter
open scoped Classical Topology

/- It suffices to exclude positive density on a single noncircular conic along an acute chain. -/
theorem tendsto_minRareCount_of_conic_sparsity (conic : AcuteNoncircleSparsity) :
    Tendsto (fun n : ℕ => (minRareCount n : ℝ)) atTop atTop := by
  apply asymptotic_of_growthR2
  intro k hk
  let C := 4*(4*k-3)*k
  have hc : 0 < C := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  obtain ⟨N,hN⟩ := no_large_dense_chain_of_conic_sparsity conic C k hc
  refine ⟨max N (2*k),?_⟩
  intro A big _ thick
  by_contra! fail
  obtain ⟨X,size,mult,rank,H,long⟩ := few_rare_thick_structure A k (by omega)
    ((le_max_right ..).trans big) fail.le thick
  exact hN X (size ▸ (le_max_left ..).trans big) mult rank H long.le



end OMA.S_erdos_132
end

section
-- Erdos132.SecondQuestion
namespace OMA.S_erdos_132
open Filter
open scoped Topology

/- The minimum number of distinct positive distances of multiplicity at most
n among all n-point sets in the Euclidean plane tends to infinity. -/
theorem tendsto_minRareCount_atTop :
    Tendsto (fun n : ℕ => (minRareCount n : ℝ)) atTop atTop :=
  tendsto_minRareCount_of_conic_sparsity Erdos132.acute_noncircle_sparsity



theorem second_question_R1_H2 : growthR1 :=
  by
  intro k
  obtain ⟨N,allSets⟩ := tendsto_minRareCount_iff_uniform.mp tendsto_minRareCount_atTop k
  exact ⟨N,fun A size _ => allSets A size⟩



end OMA.S_erdos_132
end

theorem OMA.solution : OMA.R_erdos_132_R1.H2 := by
  exact OMA.S_erdos_132.second_question_R1_H2
