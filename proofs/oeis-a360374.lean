import OMAStatements.S_oeis_a360374
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Primitive rows of Kimberling's Wythoff array

The kth entry in row n is F(k+1) floor(nφ) + (n−1) F(k), with row and column
indices starting at one. Adjacent entries follow the Fibonacci rule.
-/

namespace Conjectures.Wythoff
open scoped goldenRatio
noncomputable section

export OMA.S_oeis_a360374 (beat row primitive primitiveCount nonprimitiveCount)

theorem row_next (n k : ℕ) : row n (k+2)=row n k+row n (k+1) := by
  simp only [row,show k+2+1=k+1+2 by omega,Nat.fib_add_two (n:=k+1),Nat.fib_add_two (n:=k)]
  ring

theorem row_gcd (n k : ℕ) : (row n k).gcd (row n (k+1))=(n-1).gcd (beat n) := by
  induction k with
  | zero => simp [row,Nat.gcd_comm]
  | succ k ih => rw [row_next,Nat.gcd_add_self_right,Nat.gcd_comm];exact ih

theorem primitive_iff (n : ℕ) : primitive n ↔ (n-1).Coprime (beat n) := by
  simp [primitive,Nat.Coprime,row_gcd]

end
end Conjectures.Wythoff

/-! # Counting multiples in contiguous integer slices

An interval contains its length divided by d multiples of d, up to one
rounding error. Summing this estimate in the two coordinate directions
controls the number of points of a lattice-convex region in dℤ × dℤ.
-/

namespace Conjectures.LatticeSlices
open Finset Classical
noncomputable section

def line (u : Finset ℤ) : Prop :=
  ∀ a ∈ u, ∀ b ∈ u, ∀ z : ℤ, a ≤ z → z ≤ b → z ∈ u

def multiples (d : ℤ) (u : Finset ℤ) := u.filter (d ∣ ·)

theorem interval_multiples (d a b : ℤ) (hd : 0<d) :
    (multiples d (Ioc a b)).card=(Ioc (a/d) (b/d)).card := by
  apply card_bij' (fun x _ => x/d) (fun y _ => y*d)
  · intro x hx
    obtain ⟨hx,dv⟩ := mem_filter.mp hx
    have m := mem_Ioc.mp hx
    have e := Int.ediv_mul_cancel dv
    exact mem_Ioc.mpr ⟨(Int.ediv_lt_iff_lt_mul hd).mpr (by simpa [e] using m.1),
      (Int.le_ediv_iff_mul_le hd).mpr (by simpa [e] using m.2)⟩
  · intro y hy
    have m:=mem_Ioc.mp hy
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Int.ediv_lt_iff_lt_mul hd).mp m.1,
      (Int.le_ediv_iff_mul_le hd).mp m.2⟩,dvd_mul_left d y⟩
  · intro x hx;exact Int.ediv_mul_cancel (mem_filter.mp hx).2
  · intro y _;exact Int.mul_ediv_cancel _ hd.ne'

theorem line_error (u : Finset ℤ) (hu : line u) (d : ℤ) (hd : 0<d) :
    |d*((multiples d u).card:ℤ)-(u.card:ℤ)| ≤ d := by
  by_cases ne : u.Nonempty
  · let a := u.min' ne-1
    let b := u.max' ne
    have ab : a<b := by dsimp [a,b];have:=u.min'_le _ (u.max'_mem ne);omega
    have e : u=Ioc a b := by
      ext x
      constructor
      · intro hx
        exact mem_Ioc.mpr ⟨by dsimp [a];have:=u.min'_le x hx;omega,u.le_max' x hx⟩
      · intro hx
        have m:=mem_Ioc.mp hx
        apply hu _ (u.min'_mem ne) _ (u.max'_mem ne) x _ m.2
        dsimp [a] at m;omega
    rw [e,interval_multiples _ _ _ hd,Int.card_Ioc_of_le _ _ ab.le,Int.card_Ioc_of_le _ _ (Int.ediv_le_ediv hd ab.le)]
    have ea:=Int.mul_ediv_add_emod a d
    have eb:=Int.mul_ediv_add_emod b d
    have ra:=Int.emod_nonneg a hd.ne'
    have rb:=Int.emod_nonneg b hd.ne'
    have ta:=Int.emod_lt_of_pos a hd
    have tb:=Int.emod_lt_of_pos b hd
    rw [mul_sub,abs_le];omega
  · simp [not_nonempty_iff_eq_empty.mp ne,multiples,hd.le]

def box (K : ℕ) : Finset ℤ := Icc (-(K:ℤ)) K

theorem box_line (K : ℕ) : line (box K) := by
  intro a ha b hb z az zb
  exact mem_Icc.mpr ⟨(mem_Icc.mp ha).1.trans az,zb.trans (mem_Icc.mp hb).2⟩

theorem box_card (K : ℕ) : ((box K).card:ℤ)=2*K+1 := by
  rw [box,Int.card_Icc_of_le _ _ (by omega)];ring

def gridCount (xs ys : Finset ℤ) (P : ℤ → ℤ → Prop) : ℤ := by
  classical exact ∑ x∈xs,∑ y∈ys,if P x y then 1 else 0

theorem transpose (xs ys : Finset ℤ) (P : ℤ → ℤ → Prop) :
    gridCount xs ys P=gridCount ys xs (fun y x => P x y) := by
  classical exact sum_comm

theorem one_coordinate (xs ys : Finset ℤ) (P : ℤ → ℤ → Prop) (d : ℤ) (hd : 0<d)
    (h : ∀ x ∈ xs, line (ys.filter (P x))) :
    |d*gridCount xs (multiples d ys) P-gridCount xs ys P| ≤ (xs.card:ℤ)*d := by
  classical
  unfold gridCount
  rw [mul_sum,← sum_sub_distrib]
  calc
    _ ≤ ∑ x∈xs, |d*(∑ y∈multiples d ys,if P x y then (1:ℤ) else 0)-
      (∑ y∈ys,if P x y then (1:ℤ) else 0)| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _x∈xs,d := by
      apply sum_le_sum
      intro x hx
      have e : (multiples d ys).filter (P x)=multiples d (ys.filter (P x)) := by
        ext y;simp [multiples,and_comm,and_assoc,and_left_comm]
      simp only [sum_boole,e]
      exact line_error (ys.filter (P x)) (h x hx) d hd
    _ = _ := by simp

theorem grid_error (K : ℕ) (P : ℤ → ℤ → Prop) (d : ℤ) (hd : 0<d)
    (cols : ∀ x, line ((box K).filter (P x)))
    (rows : ∀ y, line ((box K).filter (fun x => P x y))) :
    |d^2*gridCount (multiples d (box K)) (multiples d (box K)) P-
        gridCount (box K) (box K) P| ≤ d*(4*K+2+d) := by
  let B := box K
  let D := multiples d B
  have col := one_coordinate D B P d hd (fun x _ => cols x)
  have row := one_coordinate B B (fun y x => P x y) d hd (fun y _ => rows y)
  rw [← transpose D B P,← transpose B B P] at row
  have boxerr := (abs_le.mp (line_error B (box_line K) d hd)).2
  have bc : (B.card:ℤ)=2*K+1 := box_card K
  have dc : d*(D.card:ℤ) ≤ 2*K+1+d := by dsimp [D];linarith
  calc
    _ = |d*(d*gridCount D D P-gridCount D B P)+(d*gridCount D B P-gridCount B B P)| := by
      congr 1;dsimp only [D,B];ring
    _ ≤ |d*(d*gridCount D D P-gridCount D B P)|+|d*gridCount D B P-gridCount B B P| := abs_add_le ..
    _ ≤ _ := by
      rw [abs_mul,abs_of_pos hd]
      have c := mul_le_mul_of_nonneg_left col hd.le
      have e := mul_le_mul_of_nonneg_left dc hd.le
      rw [bc] at row
      dsimp only [D,B] at c e row ⊢
      nlinarith only [c,e,row]

end
end Conjectures.LatticeSlices

/-! The inverse Fibonacci matrix shrinks the long side of the Beatty strip.
Its determinant is −1, so it preserves simultaneous divisibility. -/

namespace Conjectures.Wythoff
open scoped goldenRatio
noncomputable section

def forward : ℤ × ℤ → ℤ × ℤ := fun (x,y) => (y-x,x)
def backward : ℤ × ℤ → ℤ × ℤ := fun (x,y) => (y,x+y)

theorem backward_forward (k : ℕ) (p : ℤ × ℤ) : backward^[k] (forward^[k] p)=p :=
  Function.LeftInverse.iterate (show Function.LeftInverse backward forward by rintro ⟨x,y⟩;simp [backward,forward]) k p

theorem forward_backward (k : ℕ) (p : ℤ × ℤ) : forward^[k] (backward^[k] p)=p :=
  Function.LeftInverse.iterate (show Function.LeftInverse forward backward by rintro ⟨x,y⟩;simp [backward,forward]) k p

def common (d : ℤ) (p : ℤ × ℤ) : Prop := d ∣ p.1 ∧ d ∣ p.2

theorem common_forward (d : ℤ) (k : ℕ) (p : ℤ × ℤ) : common d (forward^[k] p) ↔ common d p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',← ih]
    generalize forward^[k] p=q
    rcases q with ⟨x,y⟩
    change (d ∣ y-x ∧ d ∣ x) ↔ d ∣ x ∧ d ∣ y
    exact ⟨fun h => ⟨h.2,by simpa using dvd_add h.1 h.2⟩,fun h => ⟨dvd_sub h.2 h.1,h.1⟩⟩

def point (x : ℕ) : ℤ × ℤ := (x,beat (x+1))
def width (N : ℕ) := 40*(N.sqrt+1)
def linearForm (a : ℝ) (p : ℤ × ℤ) : ℝ := (p.2:ℝ)-a*p.1

theorem scale_form (a : ℝ) (h : a^2=a+1) (k : ℕ) (p : ℤ × ℤ) :
    linearForm a (forward^[k] p)=(-a)^k*linearForm a p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',pow_succ']
    have step (q : ℤ × ℤ) : linearForm a (forward q)=(-a)*linearForm a q := by
      rcases q with ⟨x,y⟩
      simp only [linearForm,forward,Int.cast_sub]
      linear_combination -(x:ℝ)*h
    rw [step,ih];ring

private theorem beat_lower_aux (n : ℕ) : (beat n:ℝ) ≤ (n:ℝ)*φ := Nat.floor_le (by positivity [Real.goldenRatio_pos])
private theorem beat_upper_aux (n : ℕ) : (n:ℝ)*φ < (beat n:ℝ)+1 := Nat.lt_floor_add_one _

theorem initial_bounds (N x : ℕ) (hx : x<N) :
    |linearForm φ (point x)| ≤ 2 ∧ |linearForm ψ (point x)| ≤ 5*(N:ℝ) := by
  have l:=beat_lower_aux (x+1)
  have u:=beat_upper_aux (x+1)
  push_cast at l u
  rw [add_mul,one_mul] at l u
  have hφ := Real.goldenRatio_lt_two
  have pφ := Real.one_lt_goldenRatio
  have hψ := Real.neg_one_lt_goldenConj
  have pψ := Real.goldenConj_neg
  have xp : (0:ℝ) ≤ x := by positivity
  have xn : (x:ℝ)+1 ≤ N := by exact_mod_cast hx
  simp only [linearForm,point,Int.cast_natCast,abs_le]
  constructor
  · constructor <;> linarith
  · constructor <;> nlinarith [mul_nonneg xp (sub_nonneg.mpr hφ.le),mul_nonneg xp (sub_nonneg.mpr hψ.le),
      mul_nonneg xp (sub_nonneg.mpr pφ.le),mul_nonneg xp (neg_nonneg.mpr pψ.le)]

theorem exists_box (N : ℕ) : ∃ k : ℕ, ∀ x<N,
    |(forward^[k] (point x)).1| ≤ (width N:ℤ) ∧ |(forward^[k] (point x)).2| ≤ (width N:ℤ) := by
  let R : ℝ := (N.sqrt:ℝ)+1
  have hR : 1 ≤ R := by dsimp [R];have := Nat.cast_nonneg (α:=ℝ) N.sqrt;linarith
  obtain ⟨k,lo,hi⟩ := exists_nat_pow_near hR Real.one_lt_goldenRatio
  refine ⟨k,fun x hx => ?_⟩
  let p := forward^[k] (point x)
  have ip := initial_bounds N x hx
  have powpos : 0<φ^k := pow_pos Real.goldenRatio_pos _
  have en : (N:ℝ)<R^2 := by dsimp [R]; exact_mod_cast Nat.lt_succ_sqrt' N
  have small : R<2*φ^k := by rw [pow_succ] at hi;nlinarith [mul_pos powpos (sub_pos.mpr Real.goldenRatio_lt_two)]
  have a : |linearForm φ p| ≤ 2*R := by
    change |linearForm φ (forward^[k] (point x))| ≤ _
    rw [scale_form _ Real.goldenRatio_sq,abs_mul,abs_pow,abs_neg,abs_of_pos Real.goldenRatio_pos]
    nlinarith [mul_nonneg powpos.le (sub_nonneg.mpr ip.1)]
  have b : |linearForm ψ p| ≤ 10*R := by
    change |linearForm ψ (forward^[k] (point x))| ≤ _
    rw [scale_form _ Real.goldenConj_sq,abs_mul,abs_pow,abs_of_pos (neg_pos.mpr Real.goldenConj_neg),
      ← Real.inv_goldenRatio,inv_pow,inv_mul_le_iff₀ powpos]
    nlinarith [ip.2,mul_nonneg (show 0≤R by linarith) (sub_nonneg.mpr small.le)]
  rw [abs_le] at a b
  unfold linearForm at a b
  have sep : 1 < φ-ψ := by linarith [Real.one_lt_goldenRatio,Real.goldenConj_neg]
  have xx : |(p.1:ℝ)| ≤ 12*R := by
    rw [abs_le]
    constructor
    · by_contra! fail;nlinarith [mul_pos (by linarith : 0 < φ-ψ-1) (show 0 < -(p.1:ℝ) by linarith)]
    · by_contra! fail;nlinarith [mul_pos (by linarith : 0 < φ-ψ-1) (show 0 < (p.1:ℝ) by linarith)]
  have yy : |(p.2:ℝ)| ≤ 26*R := by
    calc
      _ = |((p.2:ℝ)-φ*p.1)+φ*p.1| := by ring_nf
      _ ≤ |(p.2:ℝ)-φ*p.1|+|φ*(p.1:ℝ)| := abs_add_le .. 
      _ ≤ _ := by rw [abs_mul,abs_of_pos Real.goldenRatio_pos];nlinarith [(abs_le.mpr a),mul_nonneg (abs_nonneg (p.1:ℝ)) (sub_nonneg.mpr Real.goldenRatio_lt_two.le)]
  have w : (width N:ℝ)=40*R := by simp [width,R]
  have xx' : |(p.1:ℝ)| ≤ (width N:ℝ) := by rw [w];linarith
  have yy' : |(p.2:ℝ)| ≤ (width N:ℝ) := by rw [w];linarith
  exact ⟨by exact_mod_cast xx',by exact_mod_cast yy'⟩

end
end Conjectures.Wythoff

/-! The transformed points form the lattice points of a parallelogram.
A horizontal or vertical section contains every integer between its endpoints. -/

namespace Conjectures.Wythoff
open Finset Conjectures.LatticeSlices Classical
open scoped goldenRatio
noncomputable section

def fits (N : ℕ) (x y : ℝ) : Prop :=
  0 ≤ x ∧ x < N ∧ y ≤ (x+1)*φ ∧ (x+1)*φ < y+1

def region (N k : ℕ) (x y : ℤ) : Prop :=
  fits N ((backward^[k] (x,y)).1:ℝ) ((backward^[k] (x,y)).2:ℝ)

theorem fits_point (N t : ℕ) (ht : t<N) : fits N ((point t).1:ℝ) ((point t).2:ℝ) := by
  simp only [point,Int.cast_natCast,fits]
  refine ⟨by positivity,by exact_mod_cast ht,?_,?_⟩
  · simpa only [beat,Nat.cast_add,Nat.cast_one] using (Nat.floor_le (show 0 ≤ ((t+1:ℕ):ℝ)*φ by positivity [Real.goldenRatio_pos]))
  · simpa only [Nat.cast_add,Nat.cast_one,beat] using (Nat.lt_floor_add_one (((t+1:ℕ):ℝ)*φ))

theorem fits_iff (N : ℕ) (p : ℤ × ℤ) : fits N (p.1:ℝ) (p.2:ℝ) ↔
    ∃ t<N,point t=p := by
  constructor
  · rintro ⟨h₀,hN,lo,hi⟩
    have hp : 0≤p.1 := by exact_mod_cast h₀
    have hx := Int.toNat_of_nonneg hp
    have hR : (p.1.toNat:ℝ)=(p.1:ℝ) := by exact_mod_cast hx
    refine ⟨p.1.toNat,by exact_mod_cast hR.trans_lt hN,Prod.ext hx ?_⟩
    have hy : 0 ≤ p.2 := by
      by_contra! h
      have h' : (p.2:ℝ)+1 ≤ 0 := by exact_mod_cast (show p.2+1≤0 by omega)
      have := mul_pos (show 0 < (p.1:ℝ)+1 by linarith) Real.goldenRatio_pos
      linarith
    change ((beat (p.1.toNat+1)):ℤ)=p.2
    rw [← Int.toNat_of_nonneg hy]
    congr 1
    apply (Nat.floor_eq_iff (by positivity [Real.goldenRatio_pos])).mpr
    have hyR : (p.2.toNat:ℝ)=(p.2:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hy
    push_cast
    simpa only [hR,hyR] using And.intro lo hi
  · rintro ⟨x,hx,rfl⟩;exact fits_point _ _ hx

private theorem back_linear (k : ℕ) (x y : ℤ) :
    backward^[k] (x,y)=
      (x*(backward^[k] (1,0)).1+y*(backward^[k] (0,1)).1,
       x*(backward^[k] (1,0)).2+y*(backward^[k] (0,1)).2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih]
    simp only [backward]
    apply Prod.ext <;> dsimp <;> ring

private theorem interp {a z b : ℝ} (az : a≤z) (zb : z≤b) (c d : ℝ) :
    (0≤c*a+d → 0≤c*b+d → 0≤c*z+d) ∧ (0<c*a+d → 0<c*b+d → 0<c*z+d) := by
  by_cases hc : 0≤c
  · have h:=mul_le_mul_of_nonneg_left az hc
    constructor <;> intros <;> linarith
  · have h:=mul_le_mul_of_nonpos_left zb (le_of_not_ge hc)
    constructor <;> intros <;> linarith

private theorem fits_line {N : ℕ} (u v r s : ℝ) {a z b : ℝ} (az : a ≤ z) (zb : z ≤ b)
    (ha : fits N (u*a+v) (r*a+s)) (hb : fits N (u*b+v) (r*b+s)) :
    fits N (u*z+v) (r*z+s) := by
  obtain ⟨a₀,a₁,a₂,a₃⟩:=ha
  obtain ⟨b₀,b₁,b₂,b₃⟩:=hb
  refine ⟨(interp az zb u v).1 a₀ b₀,?_,?_,?_⟩
  · have e:=(interp az zb (-u) (N-v)).2 (by linarith) (by linarith)
    linarith
  · have e:=(interp az zb (u*φ-r) ((v+1)*φ-s)).1 (by linarith only [a₂]) (by linarith only [b₂])
    linarith only [e]
  · have e:=(interp az zb (r-u*φ) (s+1-(v+1)*φ)).2 (by linarith only [a₃]) (by linarith only [b₃])
    linarith only [e]

theorem region_vertical (N k K : ℕ) (x : ℤ) :
    line ((box K).filter (fun y => region N k x y)) := by
  classical
  intro a ha b hb z az zb
  obtain ⟨ha,hp⟩:=mem_filter.mp ha
  obtain ⟨hb,hq⟩:=mem_filter.mp hb
  refine mem_filter.mpr ⟨box_line K _ ha _ hb _ az zb,?_⟩
  simp only [region,back_linear k x,Int.cast_add,Int.cast_mul] at hp hq ⊢
  simp only [add_comm ((x:ℝ)*_),mul_comm (a:ℝ),mul_comm (b:ℝ),mul_comm (z:ℝ)] at hp hq ⊢
  exact fits_line _ _ _ _ (by exact_mod_cast az) (by exact_mod_cast zb) hp hq

theorem region_horizontal (N k K : ℕ) (y : ℤ) :
    line ((box K).filter (fun x => region N k x y)) := by
  classical
  intro a ha b hb z az zb
  obtain ⟨ha,hp⟩:=mem_filter.mp ha
  obtain ⟨hb,hq⟩:=mem_filter.mp hb
  refine mem_filter.mpr ⟨box_line K _ ha _ hb _ az zb,?_⟩
  simp only [region,back_linear k _ y,Int.cast_add,Int.cast_mul] at hp hq ⊢
  simp only [mul_comm (a:ℝ),mul_comm (b:ℝ),mul_comm (z:ℝ)] at hp hq ⊢
  exact fits_line _ _ _ _ (by exact_mod_cast az) (by exact_mod_cast zb) hp hq

end
end Conjectures.Wythoff

/-! Simultaneous divisibility in the original Beatty strip is equivalent
to simultaneous divisibility in the short transformed box. -/

namespace Conjectures.Wythoff
open Finset Classical Conjectures.LatticeSlices
noncomputable section

def rowsWithDivisor (N d : ℕ) := (range N).filter (fun x => d ∣ x ∧ d ∣ beat (x+1))

private theorem common_point (d x : ℕ) : common (d:ℤ) (point x) ↔ d ∣ x ∧ d ∣ beat (x+1) := by
  change ((d:ℤ) ∣ (x:ℤ) ∧ (d:ℤ) ∣ ((beat (x+1)):ℤ)) ↔ _
  norm_cast

private theorem count_pairs (xs ys : Finset ℤ) (P : ℤ → ℤ → Prop) :
    gridCount xs ys P=((((xs ×ˢ ys).filter (fun p => P p.1 p.2)).card:ℕ):ℤ) := by
  rw [gridCount,natCast_card_filter,sum_product]

private theorem grid_as_rows (N k K d : ℕ)
    (inside : ∀ x<N, |(forward^[k] (point x)).1| ≤ (K:ℤ) ∧ |(forward^[k] (point x)).2| ≤ (K:ℤ)) :
    gridCount (multiples (d:ℤ) (box K)) (multiples (d:ℤ) (box K)) (region N k)=
      ((rowsWithDivisor N d).card:ℤ) := by
  rw [count_pairs]
  congr 1
  apply (card_bij' (fun p _ => (backward^[k] p).1.toNat) (fun t _ => forward^[k] (point t)))
  · rintro ⟨x,y⟩ h
    obtain ⟨hxy,hp⟩ := mem_filter.mp h
    have hc : common (d:ℤ) (x,y) := ⟨(mem_filter.mp (mem_product.mp hxy).1).2,(mem_filter.mp (mem_product.mp hxy).2).2⟩
    obtain ⟨t,ht,he⟩ := (fits_iff N _).mp hp
    rw [← he]
    have e : forward^[k] (point t)=(x,y) := he ▸ forward_backward k _
    have hcd := (common_point d t).mp ((common_forward (d:ℤ) k (point t)).mp (e ▸ hc))
    simpa [rowsWithDivisor,point] using And.intro ht hcd
  · intro t ht
    obtain ⟨lt,div⟩ := mem_filter.mp ht
    have hn:=mem_range.mp lt
    have hbox:=inside t hn
    have hcd := (common_forward (d:ℤ) k (point t)).mpr ((common_point d t).mpr div)
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr (abs_le.mp hbox.1),hcd.1⟩,mem_filter.mpr ⟨mem_Icc.mpr (abs_le.mp hbox.2),hcd.2⟩⟩,?_⟩
    change fits N ((backward^[k] (forward^[k] (point t))).1:ℝ) ((backward^[k] (forward^[k] (point t))).2:ℝ)
    simpa only [backward_forward] using fits_point N t hn
  · intro p hp
    obtain ⟨t,_,he⟩ := (fits_iff N _).mp (mem_filter.mp hp).2
    have v := congrArg (fun q : ℤ × ℤ => q.1.toNat) he
    change t=(backward^[k] p).1.toNat at v
    rw [← v,he,forward_backward]
  · intro t _;rw [backward_forward];rfl

theorem count_error (N d : ℕ) (hd : 0<d) :
    |(d:ℤ)^2*((rowsWithDivisor N d).card:ℤ)-N| ≤ (d:ℤ)*(4*width N+2+d) := by
  obtain ⟨k,hk⟩:=exists_box N
  have e:=grid_error (width N) (region N k) d (by exact_mod_cast hd)
    (region_vertical N k (width N)) (region_horizontal N k (width N))
  have allrows := grid_as_rows N k (width N) 1 hk
  simp [multiples,rowsWithDivisor] at allrows
  simpa only [grid_as_rows N k (width N) d hk,allrows] using e

theorem too_large (N d : ℕ) (h : width N < d) : rowsWithDivisor N d=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨lt,div⟩:=mem_filter.mp ht
  have hn:=mem_range.mp lt
  obtain ⟨k,hk⟩:=exists_box N
  have box:=hk t hn
  have dvd:=(common_forward (d:ℤ) k (point t)).mpr ((common_point d t).mpr div)
  have zero {z : ℤ} (hz : |z| ≤ (width N:ℤ)) (hv : (d:ℤ) ∣ z) : z=0 := by
    by_contra hne
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natAbs_dvd_natAbs.mpr hv)
    have hn' : z.natAbs ≤ width N := by exact_mod_cast (show (z.natAbs:ℤ) ≤ width N by simpa using hz)
    simpa using (show False by simp at this;omega)
  have zz : forward^[k] (point t)=(0,0) := Prod.ext (zero box.1 dvd.1) (zero box.2 dvd.2)
  have bz (i : ℕ) : backward^[i] (0,0)=(0,0) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',ih];rfl
  have orig := congrArg (backward^[k]) zz
  rw [backward_forward,bz] at orig
  have tx : t=0 := by simpa [point] using congrArg Prod.fst orig
  subst t
  have y₀ := congrArg Prod.snd orig
  change ((beat 1:ℕ):ℤ)=0 at y₀
  have yy : beat 1=0 := by exact_mod_cast y₀
  have pos : 1 ≤ beat 1 := by
    unfold beat
    apply Nat.le_floor
    simpa using Real.one_lt_goldenRatio.le
  omega

end
end Conjectures.Wythoff

/-! Uniform divisibility estimates for the Wythoff strip. For each fixed d
the limiting fraction is 1/d². The same summable majorant controls all
divisors simultaneously, including those larger than the box. -/

namespace Conjectures.Wythoff
open Filter Topology
noncomputable section

def frequency (N d : ℕ) : ℝ := ((rowsWithDivisor N d).card:ℝ)/N

theorem width_sqrt {N : ℕ} (hn : 0<N) : (width N:ℝ) ≤ 80*Real.sqrt N := by
  have rt := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) N)
  have ht : (N.sqrt:ℝ)^2 ≤ N := by exact_mod_cast Nat.sqrt_le' N
  have hs : (N.sqrt:ℝ) ≤ Real.sqrt N := by nlinarith [Real.sqrt_nonneg (N:ℝ),Nat.cast_nonneg (α:=ℝ) N.sqrt]
  have one : 1≤N.sqrt := Nat.le_sqrt.mpr (by omega)
  have hh : (1:ℝ)≤N.sqrt := by exact_mod_cast one
  simp only [width,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
  linarith

theorem real_error (N d : ℕ) (hd : 0<d) :
    |(d:ℝ)^2*((rowsWithDivisor N d).card:ℝ)-N| ≤ (d:ℝ)*(4*width N+2+d) := by
  exact_mod_cast count_error N d hd

theorem uniform_bound (N d : ℕ) (hd : 0<d) :
    0 ≤ frequency N d ∧ frequency N d ≤ 40000/(d:ℝ)^2 := by
  refine ⟨by unfold frequency; positivity,?_⟩
  by_cases hn : N=0
  · simp [frequency,hn];positivity
  by_cases hw : width N < d
  · rw [frequency,too_large N d hw];simp;positivity
  have hn' : 0<N := Nat.pos_of_ne_zero hn
  have pn : 0<(N:ℝ) := by exact_mod_cast hn'
  have pd : 0<(d:ℝ)^2 := by positivity
  have dw : (d:ℝ)≤width N := by exact_mod_cast le_of_not_gt hw
  have ww : (2:ℝ) ≤ width N := by unfold width;push_cast;have := Nat.cast_nonneg (α:=ℝ) N.sqrt;linarith
  have w := width_sqrt hn'
  have w₂ : (width N:ℝ)^2 ≤ 6400*N := by
    have h := mul_self_le_mul_self (by positivity : 0≤(width N:ℝ)) w
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) N)]
  have err := (abs_le.mp (real_error N d hd)).2
  unfold frequency
  rw [div_le_div_iff₀ pn pd]
  have z := mul_le_mul_of_nonneg_left (show 4*(width N:ℝ)+2+d≤6*width N by linarith) (show 0≤(d:ℝ) by positivity)
  have t := mul_le_mul_of_nonneg_right dw (show 0≤6*(width N:ℝ) by positivity)
  nlinarith

theorem divisor_limit (d : ℕ) (hd : 0<d) : Tendsto (fun N => frequency N d) atTop (𝓝 (1/(d:ℝ)^2)) := by
  have pd : 0<(d:ℝ)^2 := by positivity
  have small : Tendsto (fun N : ℕ => ((Real.sqrt N)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have bound : Tendsto (fun N : ℕ => ((d:ℝ)*(322+d)/(d:ℝ)^2)*(Real.sqrt N)⁻¹) atTop (𝓝 0) := by
    simpa using small.const_mul ((d:ℝ)*(322+d)/(d:ℝ)^2)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_gt_atTop 0,(tendsto_order.mp bound).2 ε hε] with N hn lim
  have pn : (0:ℝ)<N := by exact_mod_cast hn
  have s := Real.sqrt_pos.mpr pn
  have s₂ := Real.sq_sqrt pn.le
  have so : 1 ≤ Real.sqrt N := by
    have one : (1:ℝ) ≤ N := by exact_mod_cast hn
    nlinarith
  have w := width_sqrt hn
  have err := real_error N d hd
  have hi : 4*(width N:ℝ)+2+d ≤ (322+d)*Real.sqrt N := by
    nlinarith [mul_nonneg (show 0≤(d:ℝ) by positivity) (sub_nonneg.mpr so)]
  rw [Real.dist_eq,frequency]
  apply lt_of_le_of_lt _ lim
  rw [show ((rowsWithDivisor N d).card:ℝ)/N-1/(d:ℝ)^2 =
    ((d:ℝ)^2*((rowsWithDivisor N d).card:ℝ)-N)/((d:ℝ)^2*N) by field_simp <;> ring]
  rw [abs_div,abs_of_pos (mul_pos pd pn),div_le_iff₀ (mul_pos pd pn)]
  apply err.trans
  calc
    _ ≤ (d:ℝ)*((322+d)*Real.sqrt N) := mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by
      conv_rhs => rw [←s₂]
      rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
      field_simp <;> ring

end
end Conjectures.Wythoff

/-! The reciprocal-zeta factor in the visible-point density. -/

namespace Conjectures.Wythoff
open ArithmeticFunction Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
noncomputable section

theorem coprime_indicator (g : ℕ) :
    (∑ d∈g.divisors,(moebius d:ℝ)) = if g=1 then 1 else 0 := by
  have e := DFunLike.congr_fun (coe_moebius_mul_coe_zeta (R:=ℝ)) g
  simpa only [coe_mul_zeta_apply,intCoe_apply,one_apply] using e

theorem mobius_series_value :
    (∑' d : ℕ,(moebius d:ℝ)/(d:ℝ)^2)=6/Real.pi^2 := by
  have hs : 1<(2:ℂ).re := by norm_num
  have h := LSeries_zeta_mul_Lseries_moebius hs
  rw [LSeries_zeta_eq_riemannZeta hs,riemannZeta_two] at h
  have e : LSeries (fun n : ℕ => (moebius n:ℂ)) 2=
      (↑(∑' d : ℕ,(moebius d:ℝ)/(d:ℝ)^2):ℂ) := by
    rw [Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    by_cases hn : n=0
    · simp [hn,LSeries.term]
    · simp [LSeries.term,hn,Complex.cpow_ofNat]
  change ((Real.pi:ℂ)^2/6)*LSeries (fun n : ℕ => (moebius n:ℂ)) 2=1 at h
  rw [e] at h
  have hR : (Real.pi^2/6)*(∑' d : ℕ,(moebius d:ℝ)/(d:ℝ)^2)=1 := by exact_mod_cast h
  apply (eq_div_iff (by positivity : (Real.pi^2:ℝ)≠0)).mpr
  linarith

end
end Conjectures.Wythoff

/-! Möbius inversion counts the primitive rows; the uniform divisor bound
allows passage to the limit in the resulting absolutely convergent series. -/

namespace Conjectures.Wythoff
open Finset ArithmeticFunction Classical Filter Topology
noncomputable section



theorem sum_indicator (N x : ℕ) (hx : x<N) :
    (∑ d∈range (width N+1), if d ∣ x ∧ d ∣ beat (x+1) then (moebius d:ℝ) else 0) =
    if primitive (x+1) then 1 else 0 := by
  let g:=Nat.gcd x (beat (x+1))
  have bp : 0<beat (x+1) := by
    apply Nat.le_floor
    have : (1:ℝ) ≤ (x+1:ℕ) := by exact_mod_cast (show 1≤x+1 by omega)
    simpa using one_le_mul_of_one_le_of_one_le this Real.one_lt_goldenRatio.le
  have gp : 0<g := Nat.gcd_pos_of_pos_right _ bp
  have cut : (range (width N+1)).filter (fun d => d ∣ x ∧ d ∣ beat (x+1))=g.divisors := by
    ext d
    rw [mem_filter,Nat.mem_divisors,mem_range]
    constructor
    · rintro ⟨_,h⟩;exact ⟨Nat.dvd_gcd h.1 h.2,gp.ne'⟩
    · rintro ⟨hg,_⟩
      have div:=Nat.dvd_gcd_iff.mp hg
      refine ⟨?_,div⟩
      by_contra! hn
      have hmem : x∈rowsWithDivisor N d := mem_filter.mpr ⟨mem_range.mpr hx,div⟩
      rw [too_large _ _ (by omega)] at hmem
      exact notMem_empty _ hmem
  rw [← sum_filter,cut,coprime_indicator]
  have iff : primitive (x+1) ↔ g=1 := by simpa [g,Nat.Coprime] using primitive_iff (x+1)
  by_cases hg : g=1 <;> simp [iff,hg]

theorem primitive_frequency (N : ℕ) :
    (primitiveCount N:ℝ)/N=∑' d : ℕ,(moebius d:ℝ)*frequency N d := by
  rw [tsum_eq_sum (s:=range (width N+1)) (fun d hd => by
    have big : width N<d := by simp only [mem_range,not_lt] at hd;omega
    simp [frequency,too_large N d big])]
  simp only [frequency,← mul_div_assoc,← sum_div]
  congr 1
  calc
    (primitiveCount N:ℝ) = ∑ x∈range N,if primitive (x+1) then 1 else 0 := by
      rw [primitiveCount,natCast_card_filter]
    _ = ∑ x∈range N,∑ d∈range (width N+1),if d ∣ x ∧ d ∣ beat (x+1) then (moebius d:ℝ) else 0 :=
      sum_congr rfl fun x hx => (sum_indicator N x (mem_range.mp hx)).symm
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      rfl

theorem primitive_density :
    Tendsto (fun N : ℕ => (primitiveCount N:ℝ)/N) atTop (𝓝 (6/Real.pi^2)) := by
  simp_rw [primitive_frequency]
  rw [← mobius_series_value]
  have summ : Summable (fun d : ℕ => 40000/(d:ℝ)^2) := by
    simpa [div_eq_mul_inv] using (Real.summable_nat_pow_inv.mpr (by decide : 1<2)).mul_left (40000:ℝ)
  apply tendsto_tsum_of_dominated_convergence summ
  · intro d
    by_cases hd : d=0
    · subst d;simp
    · simpa only [div_eq_mul_inv,one_mul] using (divisor_limit d (Nat.pos_of_ne_zero hd)).const_mul (moebius d:ℝ)
  · apply Eventually.of_forall
    intro N d
    by_cases hd : d=0
    · subst d;simp
    · have h:=uniform_bound N d (Nat.pos_of_ne_zero hd)
      have m : |(moebius d:ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n:=d))
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg h.1]
      exact (mul_le_mul_of_nonneg_right m h.1).trans (by simpa using h.2)

theorem nonprimitive_density :
    Tendsto (fun N : ℕ => (nonprimitiveCount N:ℝ)/N) atTop (𝓝 (1-6/Real.pi^2)) := by
  apply (tendsto_const_nhds.sub primitive_density).congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  have h : primitiveCount N + nonprimitiveCount N=N := by
    simpa [primitiveCount,nonprimitiveCount] using
      card_filter_add_card_filter_not (s:=range N) (fun x => primitive (x+1))
  have e : (primitiveCount N:ℝ)+(nonprimitiveCount N:ℝ)=N := by exact_mod_cast h
  have nz : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  change 1-_/(_ : ℝ)=_/_
  field_simp;linarith

theorem numerical_density :
    (0.6075:ℝ)<6/Real.pi^2 ∧ 6/Real.pi^2<(0.6085:ℝ) := by
  rw [lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  have h:=sq_lt_sq' (by linarith [Real.pi_pos] : -(3.1416:ℝ)<Real.pi) Real.pi_lt_d4
  have k:=sq_lt_sq' (by linarith [Real.pi_pos] : -Real.pi<(3.1415:ℝ)) Real.pi_gt_d4
  constructor <;> nlinarith

end
end Conjectures.Wythoff

/-! Kimberling's conjecture for the complementary nonprimitive rows. -/

namespace Conjectures.Wythoff
open Filter Topology

theorem nonprimitive_prediction :
    Tendsto (fun N : ℕ => (nonprimitiveCount N:ℝ)/N) atTop (𝓝 (1-6/Real.pi^2)) ∧
    (0.3915:ℝ)<1-6/Real.pi^2 ∧ 1-6/Real.pi^2<(0.3925:ℝ) := by
  obtain ⟨a,b⟩:=numerical_density
  exact ⟨nonprimitive_density,by linarith,by linarith⟩

end Conjectures.Wythoff

theorem OMA.solution : type_of% @OMA.S_oeis_a360374.main := Conjectures.Wythoff.nonprimitive_prediction
