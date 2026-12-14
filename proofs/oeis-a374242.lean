import OMAStatements.S_oeis_a374242
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-!
The matrix for the identity permutation sends every integral vector onto the
whole integer lattice in dimensions divisible by four. Its second row differences
act on a vector as x(i) + x(i+2), so a two-step recurrence solves every row up
to an affine error. Two period-four vectors correct the intercept and slope.
Every even determinant is divisible by four: reversal splits its determinant into two
factors that agree modulo two. For dimension 15, cycling the last three diagonal values gives an integral
inverse. Explicit small determinants also settle dimensions 3, 5, 7, 11, and 19.
In dimension 6 the two three-by-three reversal factors give a direct check of all 120 cases.
A modular sieve over the 8! and 9! off-diagonal orders gives exact minima 5 and 9
in dimensions 9 and 10, respectively.
In odd dimensions the identity has absolute determinant 2⌊n/4⌋+1. In dimensions
n=4k+2≥6, swapping the final two diagonal values gives absolute determinant 9.
A Schur complement with upper-left entry 0 and off-diagonal entries 3 proves this bound.
In dimension 13 an integral right inverse certifies a determinant of absolute value one.
In every dimension 24r+11, rotate the last 6r+3 off-diagonals one place to the left.
Consecutive row and column differences leave a bordered sparse matrix. The middle
recurrence has period four and the two outer recurrences propagate in blocks of six.
Their boundary equations give a trivial kernel over each prime field, so the
integer determinant is a unit.
-/

open scoped BigOperators
open Finset Matrix OMA.S_oeis_a374242
namespace OMA.A374242.Natural
open Finset OMA.S_oeis_a374242

set_option maxHeartbeats 5000000 in
/-- Taking consecutive second row differences and applying the inverse of
`x i ↦ x i + x (i-2)` leaves an identity block and a two by two corner.
Four successive terms in each corner sum give the same increment. -/
private theorem natural_determinants :
    (∀ h : ℕ, (toep (n:=4*h+1) (Equiv.refl _)).det=2*(h:ℤ)+1) ∧
    (∀ h : ℕ, (toep (n:=4*h+3) (Equiv.refl _)).det= -(2*(h:ℤ)+1)) := by
  let kernel (i j : ℕ) : ℤ :=
    if i<j then 0 else if (i-j)%4=0 then 1 else if (i-j)%4=2 then -1 else 0
  let initial (r i : ℕ) : ℤ :=
    if r=0 then (if i=0 then 1 else (i:ℤ)) else (if 2 ≤ i then -1 else 0)
  let corner (n r j : ℕ) : ℤ := ∑ i ∈ range n, initial r i * kernel i j
  have kernel_diag (i : ℕ) : kernel i i=1 := by simp [kernel]
  have step_two (i j : ℕ) (h : 2 ≤ i) :
      kernel i j+kernel (i-2) j=if i=j then 1 else 0 := by
    unfold kernel
    split_ifs <;> omega
  have corner_four (h r j : ℕ) (hr : r ≤ 1) (hj : j ≤ 1) :
      corner (4*(h+1)+5) r j=corner (4*h+5) r j+
        (if r=0 then (if j=0 then 2 else -2) else 0) := by
    have hlen : 4*(h+1)+5=4*h+5+1+1+1+1 := by omega
    rw [hlen]
    simp only [corner,Finset.sum_range_succ]
    -- Expanding all four new terms leaves a constant in each of the four cells.
    rcases (show r=0 ∨ r=1 by omega) with rfl|rfl <;>
      rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;>
      simp (disch := omega) [initial,kernel] <;> omega
  have corner_three (h r j : ℕ) (hr : r ≤ 1) (hj : j ≤ 1) :
      corner (4*(h+1)+3) r j=corner (4*h+3) r j+
        (if r=0 then (if j=0 then -2 else 2) else 0) := by
    have hlen : 4*(h+1)+3=4*h+3+1+1+1+1 := by omega
    rw [hlen]
    simp only [corner,Finset.sum_range_succ]
    rcases (show r=0 ∨ r=1 by omega) with rfl|rfl <;>
      rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;>
      simp (disch := omega) [initial,kernel] <;> omega
  have corners_one (h : ℕ) : corner (4*h+5) 0 0 = 2*(h:ℤ)+3 ∧
      corner (4*h+5) 1 0=0 ∧ corner (4*h+5) 1 1=1 := by
    induction h with
    | zero => decide
    | succ h ih =>
      have a := corner_four h 0 0 (by decide) (by decide)
      have b := corner_four h 1 0 (by decide) (by decide)
      have c := corner_four h 1 1 (by decide) (by decide)
      simp only [↓reduceIte, Nat.one_ne_zero] at a b c
      exact ⟨by omega,by omega,by omega⟩
  have corners_three (h : ℕ) : corner (4*h+3) 0 1=2*(h:ℤ)+1 ∧
      corner (4*h+3) 1 0=1 ∧ corner (4*h+3) 1 1=0 := by
    induction h with
    | zero => decide
    | succ h ih =>
      have a := corner_three h 0 1 (by decide) (by decide)
      have b := corner_three h 1 0 (by decide) (by decide)
      have c := corner_three h 1 1 (by decide) (by decide)
      simp only [↓reduceIte,Nat.one_ne_zero] at a b c
      exact ⟨by omega,by omega,by omega⟩
  let entry (i j : ℕ) : ℤ :=
    if i=j then 1 else if i<j then (j:ℤ)-i else (i:ℤ)-j
  have entry_refl {n : ℕ} (i j : Fin n) :
      toep (Equiv.refl (Fin (n-1))) i j = entry i j := by
    change (if _ then _ else if _ : _ then _ else _) = _
    simp only [Equiv.refl_apply]
    unfold entry
    have hi := i.isLt
    have hj := j.isLt
    have habs := Int.natCast_natAbs ((i.val:ℤ)-j.val)
    by_cases h : 0 ≤ (i.val:ℤ)-j.val
    · rw [abs_of_nonneg h] at habs
      split_ifs <;> try omega
      rw [Nat.cast_sub (by omega : 1 ≤ ((i.val:ℤ)-j.val).natAbs), Nat.cast_one, habs]
      ring
    · rw [abs_of_neg (by omega : (i.val:ℤ)-j.val < 0)] at habs
      split_ifs <;> try omega
      rw [Nat.cast_sub (by omega : 1 ≤ ((i.val:ℤ)-j.val).natAbs), Nat.cast_one, habs]
      ring
  let prev {n : ℕ} (h : ℕ) (i : Fin n) : Fin n := ⟨i.val-h,by have := i.isLt; omega⟩
  let delta (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j =>
    (if j=i then 1 else 0) -
    (if j=prev 1 i then (if i.val=0 then 0 else if i.val=1 then 1 else 2) else 0) +
    (if j=prev 2 i then (if 2 ≤ i.val then 1 else 0) else 0)
  let green (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => kernel i.val j.val
  have det_green (n : ℕ) : (green n).det=1 := by
    rw [Matrix.det_of_isLowerTriangular]
    · simp [green,kernel_diag]
    · intro i j h
      change i.val < j.val at h
      exact if_pos h
  have det_delta (n : ℕ) : (delta n).det=1 := by
    have diag (i : Fin n) : delta n i i=1 := by
      simp only [delta,Matrix.of_apply,↓reduceIte,Fin.ext_iff,prev]
      split_ifs <;> omega
    rw [Matrix.det_of_isLowerTriangular]
    · simp [diag]
    · intro i j h
      change i.val < j.val at h
      simp only [delta,Matrix.of_apply,Fin.ext_iff,prev]
      split_ifs <;> omega
  have delta_mul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
      (delta n*M) i j = M i j -
        (if i.val=0 then 0 else if i.val=1 then 1 else 2) * M (prev 1 i) j +
        (if 2 ≤ i.val then 1 else 0) * M (prev 2 i) j := by
    simp [Matrix.mul_apply,delta,sub_mul,add_mul,ite_mul,
      Finset.sum_add_distrib,Finset.sum_sub_distrib]
  have rows {n : ℕ} (i j : Fin n) :
      (delta n*toep (n:=n) (Equiv.refl _)) i j =
        if i.val<2 then initial i.val j.val
        else (if j=i then 1 else 0)+(if j=prev 2 i then 1 else 0) := by
    rw [delta_mul]
    simp only [entry_refl,Fin.ext_iff,prev]
    by_cases hi : i.val<2
    · rw [if_pos hi]
      rcases (show i.val=0 ∨ i.val=1 by omega) with h|h <;>
        simp only [h,initial,entry] <;> split_ifs <;> first | contradiction | omega
    · rw [if_neg hi,if_neg (by omega : i.val≠0),if_neg (by omega : i.val≠1),if_pos (by omega : 2 ≤ i.val),one_mul]
      have diff (a b : ℕ) : entry (a+2) b - 2*entry (a+1) b + entry a b =
          (if b=a+2 then 1 else 0)+(if b=a then 1 else 0) := by
        unfold entry
        split_ifs <;> omega
      have h := diff (i.val-2) j.val
      rwa [show i.val-2+2=i.val by omega,show i.val-2+1=i.val-1 by omega] at h
  have transformed_low {n : ℕ} (i j : Fin n) (hi : 2 ≤ i.val) :
      (delta n*toep (n:=n) (Equiv.refl _)*green n) i j = if i=j then 1 else 0 := by
    rw [Matrix.mul_apply]
    simp only [rows,if_neg (by omega : ¬i.val<2),add_mul,
      ite_mul,one_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
    simpa only [green,Matrix.of_apply,prev,Fin.ext_iff] using step_two i.val j.val hi
  have transformed_high {n : ℕ} (i j : Fin n) (hi : i.val<2) :
      (delta n*toep (n:=n) (Equiv.refl _)*green n) i j=corner n i.val j.val := by
    rw [Matrix.mul_apply]
    simp only [rows,if_pos hi,green,Matrix.of_apply,corner]
    exact Fin.sum_univ_eq_sum_range (fun z => initial i.val z * kernel z j.val) n
  have determinant_corner (n : ℕ) (hn : 2 ≤ n) :
      (toep (n:=n) (Equiv.refl _)).det =
        corner n 0 0 * corner n 1 1 - corner n 0 1 * corner n 1 0 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    let A := toep (n:=2+m) (Equiv.refl _)
    let M := delta (2+m)*A*green (2+m)
    let e : Fin 2 ⊕ Fin m ≃ Fin (2+m) := finSumFinEquiv
    let X : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j => corner (2+m) i.val j.val
    let Y : Matrix (Fin 2) (Fin m) ℤ := Matrix.of fun i j => M (e (.inl i)) (e (.inr j))
    have h : M.submatrix e e=Matrix.fromBlocks X Y 0 (1 : Matrix (Fin m) (Fin m) ℤ) := by
      ext (i|i) (j|j)
      · exact transformed_high _ _ (by change i.val<2; exact i.isLt)
      · rfl
      · change M (Fin.natAdd 2 i) (Fin.castAdd m j)=0
        rw [show M (Fin.natAdd 2 i) (Fin.castAdd m j)=_ from transformed_low _ _ (by simp)]
        split_ifs with eq
        · have := congrArg Fin.val eq
          simp at this
          omega
        · rfl
      · change M (Fin.natAdd 2 i) (Fin.natAdd 2 j)=(1 : Matrix (Fin m) (Fin m) ℤ) i j
        rw [show M (Fin.natAdd 2 i) (Fin.natAdd 2 j)=_ from transformed_low _ _ (by simp)]
        simp [Fin.ext_iff,Matrix.one_apply]
    have detM : M.det=A.det := by simp [M,Matrix.det_mul,det_delta,det_green]
    rw [←detM,←Matrix.det_submatrix_equiv_self e M,h,Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one,mul_one,Matrix.det_fin_two]
    rfl
  have natural_four_add_one (h : ℕ) :
      (toep (n:=4*h+1) (Equiv.refl _)).det=2*(h:ℤ)+1 := by
    cases h with
    | zero => simp [Matrix.det_unique,toep]
    | succ h =>
      have he : 4*(h+1)+1=4*h+5 := by omega
      rw [he,determinant_corner _ (by omega)]
      obtain ⟨a,b,c⟩ := corners_one h
      rw [a,b,c]; simp; omega
  have natural_four_add_three (h : ℕ) :
      (toep (n:=4*h+3) (Equiv.refl _)).det= -(2*(h:ℤ)+1) := by
    rw [determinant_corner _ (by omega)]
    obtain ⟨a,b,c⟩ := corners_three h
    rw [a,b,c]; ring
  exact ⟨natural_four_add_one,natural_four_add_three⟩

/-- In every odd dimension, the natural off-diagonal order gives the odd
absolute determinant 2⌊n/4⌋+1. -/
theorem identity_odd_formula (n : ℕ) (hn : Odd n) :
    (toep (n:=n) (Equiv.refl _)).det.natAbs=2*(n/4)+1 := by
  obtain ⟨s,hs⟩ := hn
  obtain ⟨h,hh|hh⟩ : ∃ h : ℕ, n=4*h+1 ∨ n=4*h+3 := ⟨n/4,by omega⟩
  · rw [hh]
    rw [natural_determinants.1]
    rw [show 2*(h:ℤ)+1=((2*h+1:ℕ):ℤ) by simp]
    change 2*h+1=_
    omega
  · rw [hh]
    rw [natural_determinants.2,Int.natAbs_neg]
    rw [show 2*(h:ℤ)+1=((2*h+1:ℕ):ℤ) by simp]
    change 2*h+1=_
    omega

end OMA.A374242.Natural

open Matrix
namespace OMA.S_oeis_a374242.Finite

/-- The two invariant halves of a centrosymmetric matrix give integral determinant factors. -/
theorem evenBlocks {p : Type} [Fintype p] [DecidableEq p] (C D : Matrix p p ℤ) :
    (fromBlocks C D D C).det = (C-D).det * (C+D).det := by
  let S : Matrix (p ⊕ p) (p ⊕ p) ℤ := fromBlocks (1 : Matrix p p ℤ) 1 0 1
  let L : Matrix (p ⊕ p) (p ⊕ p) ℤ := fromBlocks (C-D) 0 D (C+D)
  have hs : S.det=1 := (det_fromBlocks_zero₂₁ (1 : Matrix p p ℤ) (1 : Matrix p p ℤ) (1 : Matrix p p ℤ)).trans (by simp)
  have hm : fromBlocks C D D C * S = S*L := by
    rw [show S=fromBlocks (1 : Matrix p p ℤ) 1 0 1 from rfl,
      show L=fromBlocks (C-D) 0 D (C+D) from rfl,fromBlocks_multiply,fromBlocks_multiply]
    simp [add_comm]
  have hh := congrArg Matrix.det hm
  rw [det_mul,det_mul,hs,mul_one,one_mul] at hh
  exact hh.trans (det_fromBlocks_zero₁₂ (C-D) D (C+D))

/-- The antisymmetric and symmetric halves are 3 by 3. The 120 possible diagonal
orders either give a singular matrix or give determinant of absolute value at least 9. -/
theorem six_lower (σ : Equiv.Perm (Fin 5)) (hn : (toep (n:=6) σ).det ≠ 0) :
    9 ≤ (toep (n:=6) σ).det.natAbs := by
  let tri (a b c d e f : ℤ) := a*d*f-a*e*e-b*b*f+b*e*c+c*b*e-c*d*c
  let sixValue : List ℤ → ℤ := fun
    | [a,b,c,d,e] => tri (1-e) (a-d) (b-c) (1-c) (a-b) (1-a) *
        tri (1+e) (a+d) (b+c) (1+c) (a+b) (1+a)
    | _ => 0
  let value (i : Fin 5) : ℤ := (i.val : ℤ)+1
  let digits : List ℤ := List.ofFn (value ∘ σ)
  let standard : List ℤ := List.ofFn value
  have hd : (toep (n:=6) σ).det = sixValue digits := by
    let x (i : Fin 5) := ((σ i).val+1 : ℤ)
    let C : Matrix (Fin 3) (Fin 3) ℤ := !![1,x 0,x 1; x 0,1,x 0; x 1,x 0,1]
    let D : Matrix (Fin 3) (Fin 3) ℤ := !![x 4,x 3,x 2; x 3,x 2,x 1; x 2,x 1,x 0]
    let e : Fin 3 ⊕ Fin 3 ≃ Fin 6 := (Equiv.sumCongr (Equiv.refl _) Fin.revPerm).trans finSumFinEquiv
    have hm : (toep (n:=6) σ).submatrix e e = fromBlocks C D D C := by
      ext (i|i) (j|j) <;> fin_cases i <;> fin_cases j <;> rfl
    rw [← Matrix.det_submatrix_equiv_self e (toep (n:=6) σ),hm,evenBlocks,det_fin_three,det_fin_three]
    rfl
  let lowerBound (v : ℤ) := v == 0 || decide (9 ≤ v.natAbs)
  have all : standard.permutations'.all (fun a => lowerBound (sixValue a)) = true := by
    decide +kernel
  have hm : digits ∈ standard.permutations' := List.mem_permutations'.mpr (σ.ofFn_comp_perm value)
  have hc := List.all_eq_true.mp all digits hm
  rw [hd] at hn ⊢
  simpa [lowerBound,hn] using hc

end OMA.S_oeis_a374242.Finite

open Finset Matrix
namespace OMA.S_oeis_a374242.Finite
theorem oddBlocks {p z : Type} [Fintype p] [DecidableEq p] [Fintype z] [DecidableEq z]
    (C D : Matrix p p ℤ) (V : Matrix p z ℤ) (W : Matrix z p ℤ) :
    let M := fromBlocks C (fun i => Sum.elim (D i) (V i))
      (fun i j => Sum.elim (fun u => D u j) (fun u => W u j) i)
      (fromBlocks C V W 1)
    M.det = (C-D).det * (C+D-V*(W+W)).det := by
  intro M
  let S : Matrix (p ⊕ (p ⊕ z)) (p ⊕ (p ⊕ z)) ℤ := fromBlocks 1
    (fun i => Sum.elim ((1:Matrix p p ℤ) i) (fun _=>0)) 0 1
  let Q := fromBlocks (C+D) V (W+W) (1:Matrix z z ℤ)
  let L := fromBlocks (C-D) (0:Matrix p (p⊕z) ℤ)
      (fun i j => Sum.elim (fun u => D u j) (fun u => W u j) i) Q
  have idS : S.det=1 := by
    change (fromBlocks (1:Matrix p p ℤ) _ 0 (1:Matrix (p ⊕ z) (p ⊕ z) ℤ)).det=1
    exact (Matrix.det_fromBlocks_zero₂₁ (1:Matrix p p ℤ) _ (1:Matrix (p ⊕ z) (p ⊕ z) ℤ)).trans (by simp)
  have eq : M*S = S*L := by
    ext (i|i|i) (j|j|j) <;>
      simp [M,S,L,Q, Matrix.fromBlocks, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply,
        ite_mul, mul_ite, Finset.sum_ite_eq', Finset.sum_ite_eq]
    abel
  have prod : M.det=(C-D).det*Q.det := by
    have h := congrArg Matrix.det eq
    rw [Matrix.det_mul,Matrix.det_mul,idS,mul_one,one_mul] at h
    exact h.trans (Matrix.det_fromBlocks_zero₁₂ (C-D) _ Q)
  simpa only [Q,det_fromBlocks_one₂₂] using prod

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem nine_min : IsLeast {v : ℕ | ∃ σ : Equiv.Perm (Fin 8), (toep (n:=9) σ).det ≠ 0 ∧
    v = (toep (n:=9) σ).det.natAbs} 5 := by
  let digits (σ : Equiv.Perm (Fin 8)) := List.ofFn fun i => ((σ i).val + 1 : ℤ)
  let sym4 (a b c d e f g h i j : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
    !![a,b,c,d; b,e,f,g; c,f,h,i; d,g,i,j]

  let det4num (a b c d e f g h i j : ℤ) :=
    (a*e-b*b)*(h*j-i*i) - (a*f-b*c)*(f*j-i*g) + (a*g-b*d)*(f*i-h*g) +
    (b*f-e*c)*(c*j-d*i) - (b*g-e*d)*(c*i-d*h) + (c*g-f*d)*(c*g-f*d)

  let minor3 (a b c d e f g h i : ℤ) := a*e*i-a*f*h-b*d*i+b*f*g+c*d*h-c*e*g

  have det4num_ok (a b c d e f g h i j : ℤ) :
      (sym4 a b c d e f g h i j).det=det4num a b c d e f g h i j := by
    rw [det_succ_row_zero,Fin.sum_univ_four]
    simp only [det_fin_three]
    change (-1:ℤ)^0*a*(minor3 e f g f h i g i j) + (-1:ℤ)^1*b*(minor3 b f g c h i d i j) + (-1:ℤ)^2*c*(minor3 b e g c f i d g j) + (-1:ℤ)^3*d*(minor3 b e f c f h d g i) = _
    unfold minor3 det4num
    ring

  let adj (a u v : ℤ) := a-u*(v+v)
  have adj_comm (a u v : ℤ) : adj a u v=adj a v u := by unfold adj; ring
  let nineMinus : List ℤ → ℤ := fun
    | [a,b,c,d,e,f,g,h] => det4num (1-h) (a-g) (b-f) (c-e) (1-f) (a-e) (b-d) (1-d) (a-c) (1-b)
    | _ => 0
  let ninePlus : List ℤ → ℤ := fun
    | [a,b,c,d,e,f,g,h] => det4num (adj (1+h) d d) (adj (a+g) d c) (adj (b+f) d b) (adj (c+e) d a) (adj (1+f) c c) (adj (a+e) c b) (adj (b+d) c a) (adj (1+d) b b) (adj (a+c) b a) (adj (1+b) a a)
    | _ => 0
  let nineValue (ds : List ℤ) : ℤ := nineMinus ds*ninePlus ds

  have nine_det (σ : Equiv.Perm (Fin 8)) : (toep (n:=9) σ).det = nineValue (digits σ) := by
    let x (i : Fin 8) := ((σ i).val+1 : ℤ)
    let C := sym4 1 (x 0) (x 1) (x 2) 1 (x 0) (x 1) 1 (x 0) 1
    let D := sym4 (x 7) (x 6) (x 5) (x 4) (x 5) (x 4) (x 3) (x 3) (x 2) (x 1)
    let V : Matrix (Fin 4) (Fin 1) ℤ := fun i _ => ![x 3,x 2,x 1,x 0] i
    let W := V.transpose
    let U : (Fin 4 ⊕ Fin 1) ≃ Fin 5 := (Equiv.sumCongr Fin.revPerm (Equiv.refl _)).trans ((Equiv.sumComm _ _).trans finSumFinEquiv)
    let E : (Fin 4 ⊕ (Fin 4 ⊕ Fin 1)) ≃ Fin 9 := (Equiv.sumCongr (Equiv.refl _) U).trans finSumFinEquiv
    have hm : (toep (n:=9) σ).submatrix E E = fromBlocks C (fun i => Sum.elim (D i) (V i))
        (fun i j => Sum.elim (fun u => D u j) (fun u => W u j) i) (fromBlocks C V W 1) := by
      ext (i|i|i) (j|j|j) <;> fin_cases i <;> fin_cases j <;> rfl
    have hm1 : C-D = sym4 (1-(x 7)) ((x 0)-(x 6)) ((x 1)-(x 5)) ((x 2)-(x 4)) (1-(x 5)) ((x 0)-(x 4)) ((x 1)-(x 3)) (1-(x 3)) ((x 0)-(x 2)) (1-(x 1)) := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    have hm2 : C+D-V*(W+W) = sym4 (adj (1+(x 7)) (x 3) (x 3)) (adj ((x 0)+(x 6)) (x 3) (x 2)) (adj ((x 1)+(x 5)) (x 3) (x 1)) (adj ((x 2)+(x 4)) (x 3) (x 0)) (adj (1+(x 5)) (x 2) (x 2)) (adj ((x 0)+(x 4)) (x 2) (x 1)) (adj ((x 1)+(x 3)) (x 2) (x 0)) (adj (1+(x 3)) (x 1) (x 1)) (adj ((x 0)+(x 2)) (x 1) (x 0)) (adj (1+(x 1)) (x 0) (x 0)) := by
      ext i j
      simp only [Matrix.sub_apply,Matrix.mul_apply,Fintype.sum_unique,Matrix.add_apply]
      fin_cases i <;> fin_cases j <;> first | rfl | exact adj_comm _ _ _
    rw [← Matrix.det_submatrix_equiv_self E (toep (n:=9) σ), hm,oddBlocks,hm1,hm2,det4num_ok,det4num_ok]
    rfl

  have modEq_det4num {modulus a b c d e f g h i j a' b' c' d' e' f' g' h' i' j' : ℤ}
      (ha : Int.ModEq modulus a a')
      (hb : Int.ModEq modulus b b')
      (hc : Int.ModEq modulus c c')
      (hd : Int.ModEq modulus d d')
      (he : Int.ModEq modulus e e')
      (hf : Int.ModEq modulus f f')
      (hg : Int.ModEq modulus g g')
      (hh : Int.ModEq modulus h h')
      (hi : Int.ModEq modulus i i')
      (hj : Int.ModEq modulus j j')
      : Int.ModEq modulus (det4num a b c d e f g h i j) (det4num a' b' c' d' e' f' g' h' i' j') := by
    unfold det4num
    all_goals repeat' first | assumption | apply Int.ModEq.refl | apply Int.ModEq.mul | apply Int.ModEq.sub | apply Int.ModEq.add

  have modEq_nineMinus {modulus a b c d e f g h a' b' c' d' e' f' g' h' : ℤ}
      (ha : Int.ModEq modulus a a')
      (hb : Int.ModEq modulus b b')
      (hc : Int.ModEq modulus c c')
      (hd : Int.ModEq modulus d d')
      (he : Int.ModEq modulus e e')
      (hf : Int.ModEq modulus f f')
      (hg : Int.ModEq modulus g g')
      (hh : Int.ModEq modulus h h')
      : Int.ModEq modulus (nineMinus [a,b,c,d,e,f,g,h]) (nineMinus [a',b',c',d',e',f',g',h']) := by
    unfold nineMinus
    apply modEq_det4num
    all_goals repeat' first | assumption | apply Int.ModEq.refl | apply Int.ModEq.mul | apply Int.ModEq.sub

  let lowerPair (q : ℕ) (a b : ℤ) : Bool :=
    if q ≤ a.natAbs then true else if a=0 then true else b == 0 || decide (q ≤ a.natAbs*b.natAbs)

  have lowerPair_sound (q : ℕ) (a b : ℤ) (h : lowerPair q a b = true) (hn : a*b ≠ 0) :
      q ≤ (a*b).natAbs := by
    have ha : a ≠ 0 := left_ne_zero_of_mul hn
    have hb : b ≠ 0 := right_ne_zero_of_mul hn
    rw [Int.natAbs_mul]
    by_cases hq : q ≤ a.natAbs
    · exact hq.trans (Nat.le_mul_of_pos_right a.natAbs (Int.natAbs_pos.mpr hb))
    · simpa [lowerPair,hq,ha,hb] using h

  let prime : Fin 24 → ℤ := ![65537,65539,65543,65551,65557,65563,65579,65581,65587,65599,65609,65617,65629,65633,65647,65651,65657,65677,65687,65699,65701,65707,65713,65717]
  let order : Fin 24 → Fin 4 → Fin 4 := ![![0,1,2,3],![0,1,3,2],![0,2,1,3],![0,2,3,1],![0,3,1,2],![0,3,2,1],![1,0,2,3],![1,0,3,2],![1,2,0,3],![1,2,3,0],![1,3,0,2],![1,3,2,0],![2,0,1,3],![2,0,3,1],![2,1,0,3],![2,1,3,0],![2,3,0,1],![2,3,1,0],![3,0,1,2],![3,0,2,1],![3,1,0,2],![3,1,2,0],![3,2,0,1],![3,2,1,0]]
  let coeff : Fin 4 → Fin 4 → ℤ := ![![23908427761661974537444857215370747103745905358444749668424444992470568350041848897173044061935242837759433222164880,11814472200893850893307267559827162265956978537187291980814873826474834177297303588144647903280085198675439057451701,32038079875558167065955994653651586558168366731323126880279228273272841626071680552271507647036682805549234204375953,13626374772980890123221155201030727121580412515463160125256446665533023830235457533533735497939302344595509856189285],![35990303324977839910022663118539543564813005086175894693719630826177007632348914846337180406949262732203130031824438,28420152476759643528332311325623912285741105370967599268645812655536609347109253423216579220973782345985489925536275,34586486202017725744232476400600388390352664807712256875153806032986185827149768018233286606249582942406066829022788,23084089912887114747306461100056490333270719448771742144643241121927099168861499568897356431114341759274737723889227],![12053809615738101366209262485358896170163872240795803190412384718615933911109068770265230579161569295751638939895334,38721731658860595932732210555604643942345045150658703062575689173186780095464606279445577712284432443021039750448710,20842887456191426065356037107033794233610746080047122896929050494346518932736394850793785849536755913024511005501686,9768925880304759255631764481882888703331999670916699504857869371602035044336220670618340969208555534782426644336089],![9434813908716966806252491810611036210728880457001881102218533220487758090146458057347480062145238320865414146297167,2430998274580792265557485188824504555408534083604734342738618102553044363775127280316130273653013198897647606745133,34613578382875005054349403783534565392045717094544986329800405836021355589511592435385822562463948118889612471372301,34907964044922118493769893846910116891268531507266726880017436598689109940213112798073502211929113547926942115767218]]

  let encode (j : Fin 4) (f g h i : ℤ) : ℤ := coeff j 0*f+coeff j 1*g+coeff j 2*h+coeff j 3*i

  let suffix (r : Fin 24) (f g h i : ℤ) : List ℤ :=
    let pick := ![f,g,h,i]
    [pick (order r 0), pick (order r 1), pick (order r 2), pick (order r 3)]

  let safe (p value : ℤ) : Bool :=
    let rem := value%p
    rem == 0 || decide (9 ≤ rem ∧ rem ≤ p-9)

  let small (ds : List ℤ) : Bool := lowerPair 5 (nineMinus ds) (ninePlus ds)

  let batch : List ℤ → List ℤ → Bool := fun
    | [a,b,c,d], [f,g,h,i] =>
      let value := nineMinus [a,b,c,d,encode 0 f g h i,encode 1 f g h i,encode 2 f g h i,encode 3 f g h i]
      (List.finRange 24).all fun r => safe (prime r) value || small ([a,b,c,d] ++ suffix r f g h i)
    | _, _ => false

  let walk : ℕ → List ℤ → List ℤ → Bool := Nat.rec batch fun _ visit pre pool =>
    pool.all fun x => visit (pre++[x]) (pool.erase x)
  have coeff_ok : ∀ (r : Fin 24) (j k : Fin 4),
      Int.ModEq (prime r) (coeff j k) (if order r j = k then 1 else 0) := by decide +kernel

  have size_ok : ∀ r : Fin 24, 18 ≤ prime r := by decide +kernel

  have decoded (r : Fin 24) (j : Fin 4) (f g h i : ℤ) :
      Int.ModEq (prime r) (encode j f g h i) (![f,g,h,i] (order r j)) := by
    have eq := ((((coeff_ok r j 0).mul (Int.ModEq.refl f)).add ((coeff_ok r j 1).mul (Int.ModEq.refl g))).add
      ((coeff_ok r j 2).mul (Int.ModEq.refl h))).add ((coeff_ok r j 3).mul (Int.ModEq.refl i))
    generalize ht : order r j = t at eq ⊢
    fin_cases t <;> simpa [encode] using eq

  have safe_lower {p z a : ℤ} (hp : 18 ≤ p) (hs : safe p z = true) (hr : Int.ModEq p z a) :
      a = 0 ∨ 9 ≤ a.natAbs := by
    change z%p = a%p at hr
    simp only [safe,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at hs
    rw [hr] at hs
    by_contra he
    have lo : -9<a := by rcases Int.natAbs_eq a with q|q <;> omega
    have hi : a<9 := by rcases Int.natAbs_eq a with q|q <;> omega
    by_cases hz : 0 ≤ a
    · rw [Int.emod_eq_of_lt hz (by omega)] at hs
      omega
    · have h : a%p = a+p := (Int.add_emod_right a p).symm.trans (Int.emod_eq_of_lt (by omega) (by omega))
      rw [h] at hs
      omega

  let keys (r : Fin 24) : List (Fin 4) := [order r 0,order r 1,order r 2,order r 3]

  have allOrders : ([0,1,2,3] : List (Fin 4)).permutations'.all
      (fun l => (List.finRange 24).any fun r => keys r == l) = true := by decide +kernel

  have cover (f g h i : ℤ) {s : List ℤ} (hle : s.Perm [f,g,h,i]) : ∃ r : Fin 24, s = suffix r f g h i := by
    let pick : Fin 4 → ℤ := ![f,g,h,i]
    have hm : s ∈ (([0,1,2,3] : List (Fin 4)).map pick).permutations' := List.mem_permutations'.mpr hle
    rw [← List.map_permutations'] at hm
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hm
    obtain ⟨r,_,he⟩ := List.any_eq_true.mp (List.all_eq_true.mp allOrders l hl)
    have hh : keys r = l := beq_iff_eq.mp he
    exact ⟨r,congrArg (List.map pick) hh.symm⟩

  have batch_sound (pre pool s : List ℤ) (hm : s.Perm pool) (hc : batch pre pool = true) : small (pre++s) = true := by
    unfold batch at hc
    split at hc
    next a b c d f g h i =>
      obtain ⟨r,rfl⟩ := cover f g h i hm
      have hrow := List.all_eq_true.mp hc r (List.mem_finRange r)
      simp only [Bool.or_eq_true] at hrow
      rcases hrow with hs|hg
      · have hr := modEq_nineMinus (modulus:=prime r) (Int.ModEq.refl a) (Int.ModEq.refl b) (Int.ModEq.refl c)
          (Int.ModEq.refl d) (decoded r 0 f g h i) (decoded r 1 f g h i) (decoded r 2 f g h i) (decoded r 3 f g h i)
        obtain hz|hl := safe_lower (size_ok r) hs hr
        · change lowerPair 5 _ _=true
          change nineMinus ([a,b,c,d]++suffix r f g h i)=0 at hz
          simp only [List.cons_append,List.nil_append] at hz
          simp [lowerPair,hz]
        · change lowerPair 5 _ _=true
          change 9 ≤ (nineMinus ([a,b,c,d]++suffix r f g h i)).natAbs at hl
          simp only [List.cons_append,List.nil_append] at hl
          have five : 5 ≤ (nineMinus ([a,b,c,d]++suffix r f g h i)).natAbs := (by decide : 5 ≤ 9).trans hl
          simp only [List.cons_append,List.nil_append] at five
          simp [lowerPair,five]
      · exact hg
    next => contradiction

  have walk_sound (n : ℕ) (pre pool s : List ℤ) (hle : s.Perm pool) (hlen : s.length = n+4)
      (hc : walk n pre pool = true) : small (pre++s) = true := by
    induction n generalizing pre pool s with
    | zero => exact batch_sound pre pool s hle hc
    | succ n ih =>
      cases s with
      | nil => simp at hlen
      | cons x xs =>
        obtain ⟨hx,hxs⟩ := List.cons_perm_iff_perm_erase.mp hle
        have ht := List.all_eq_true.mp hc x hx
        have hl : xs.length = n+4 := by simp at hlen; omega
        simpa [List.append_assoc] using ih (pre++[x]) (pool.erase x) xs hxs hl ht

  have all7 {f : ℤ → Bool} {a b c d e g h : ℤ} (ha : f a=true) (hb : f b=true) (hc : f c=true)
      (hd : f d=true) (he : f e=true) (hg : f g=true) (hh : f h=true) : [a,b,c,d,e,g,h].all f=true := by
    simp [ha,hb,hc,hd,he,hg,hh]
  have all8 {f : ℤ → Bool} {a b c d e g h i : ℤ} (ha : f a=true) (hb : f b=true) (hc : f c=true)
      (hd : f d=true) (he : f e=true) (hg : f g=true) (hh : f h=true) (hi : f i=true) : [a,b,c,d,e,g,h,i].all f=true := by
    simp [ha,hb,hc,hd,he,hg,hh,hi]
  have fan {n : ℕ} {pre pool : List ℤ}
      (h : pool.all (fun a => walk n (pre++[a]) (pool.erase a))=true) : walk (n+1) pre pool=true := h
  have cert : walk 4 [] [1,2,3,4,5,6,7,8]=true := by
    apply fan (n:=3) (pre:=[]) (pool:=[1,2,3,4,5,6,7,8])
    apply all8 <;> apply fan (n:=2) <;> apply all7
    all_goals decide +kernel
  have lower (σ : Equiv.Perm (Fin 8)) (hn : (toep (n:=9) σ).det ≠ 0) :
      5 ≤ (toep (n:=9) σ).det.natAbs := by
    have hp : (digits σ).Perm [1,2,3,4,5,6,7,8] := σ.ofFn_comp_perm (fun i : Fin 8 => (i.val+1 : ℤ))
    have hl : (digits σ).length=8 := by simp [digits]
    have hc := walk_sound 4 [] _ _ hp hl cert
    rw [nine_det] at hn ⊢
    exact lowerPair_sound 5 _ _ hc hn
  constructor
  · refine ⟨Equiv.refl _,?_⟩
    rw [nine_det]
    decide +kernel
  · intro v hv
    obtain ⟨σ,hn,he⟩ := hv
    exact (lower σ hn).trans_eq he.symm

end OMA.S_oeis_a374242.Finite

open Matrix
namespace OMA.S_oeis_a374242.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
/-- Reversal factors the determinant into two integral five-dimensional determinants.
For fixed first five diagonals, one integer calculation gives the first determinant at
24 separate moduli, one for each order of the remaining four diagonals. Residues exclude
nonzero magnitudes below nine. The few ambiguous residues are checked directly using
both factors. Transposing the last two diagonal values attains determinant minus nine. -/
theorem ten_min : IsLeast {v : ℕ | ∃ σ : Equiv.Perm (Fin 9), (toep (n:=10) σ).det ≠ 0 ∧
    v = (toep (n:=10) σ).det.natAbs} 9 := by
  let digits (σ : Equiv.Perm (Fin 9)) := List.ofFn fun i => ((σ i).val + 1 : ℤ)
  let det5num (a b c d e f g h i j k l m n o : ℤ) : ℤ :=
    let q01 := d * i - h * e
    let q02 := d * l - k * e
    let q03 := d * n - m * e
    let q04 := d * o - n * e
    let q12 := h * l - k * i
    let q13 := h * n - m * i
    let q14 := h * o - n * i
    let q23 := k * n - m * l
    let q24 := k * o - n * l
    let q34 := m * o - n * n
    (a * f - b * b) * (j * q34 - k * q24 + l * q23)
    - (a * g - c * b) * (g * q34 - k * q14 + l * q13)
    + (a * h - d * b) * (g * q24 - j * q14 + l * q12)
    - (a * i - e * b) * (g * q23 - j * q13 + k * q12)
    + (b * g - c * f) * (c * q34 - k * q04 + l * q03)
    - (b * h - d * f) * (c * q24 - j * q04 + l * q02)
    + (b * i - e * f) * (c * q23 - j * q03 + k * q02)
    + (c * h - d * g) * (c * q14 - g * q04 + l * q01)
    - (c * i - e * g) * (c * q13 - g * q03 + k * q01)
    + (d * i - e * h) * (c * q12 - g * q02 + j * q01)

  let tenMinus : List ℤ → ℤ := fun
    | [a, b, c, d, e, f, g, h, i] =>
        det5num (1 - i) (a - h) (b - g) (c - f) (d - e)
          (1 - g) (a - f) (b - e) (c - d) (1 - e)
          (a - d) (b - c) (1 - c) (a - b) (1 - a)
    | _ => 0

  let tenPlus : List ℤ → ℤ := fun
    | [a, b, c, d, e, f, g, h, i] =>
        det5num (1 + i) (a + h) (b + g) (c + f) (d + e)
          (1 + g) (a + f) (b + e) (c + d) (1 + e)
          (a + d) (b + c) (1 + c) (a + b) (1 + a)
    | _ => 0
  let sym5 (a b c d e f g h i j k l m n o : ℤ) : Matrix (Fin 5) (Fin 5) ℤ :=
    !![a, b, c, d, e; b, f, g, h, i; c, g, j, k, l; d, h, k, m, n; e, i, l, n, o]

  let det3row (a b c d e f g h i : ℤ) : ℤ :=
    a*e*i-a*f*h-b*d*i+b*f*g+c*d*h-c*e*g

  let det4row (a b c d e f g h i j k l m n o p : ℤ) : ℤ :=
    a * det3row f g h j k l n o p - b * det3row e g h i k l m o p +
    c * det3row e f h i j l m n p - d * det3row e f g i j k m n o

  have det4row_ok (M : Matrix (Fin 4) (Fin 4) ℤ) :
      M.det = det4row
        (M 0 0) (M 0 1) (M 0 2) (M 0 3)
        (M 1 0) (M 1 1) (M 1 2) (M 1 3)
        (M 2 0) (M 2 1) (M 2 2) (M 2 3)
        (M 3 0) (M 3 1) (M 3 2) (M 3 3) := by
    rw [det_succ_row_zero, Fin.sum_univ_four]
    simp only [det_fin_three]
    change (-1 : ℤ) ^ 0 * (M 0 0) * (det3row (M 1 1) (M 1 2) (M 1 3) (M 2 1) (M 2 2) (M 2 3) (M 3 1) (M 3 2) (M 3 3)) +
      (-1 : ℤ) ^ 1 * (M 0 1) * (det3row (M 1 0) (M 1 2) (M 1 3) (M 2 0) (M 2 2) (M 2 3) (M 3 0) (M 3 2) (M 3 3)) +
      (-1 : ℤ) ^ 2 * (M 0 2) * (det3row (M 1 0) (M 1 1) (M 1 3) (M 2 0) (M 2 1) (M 2 3) (M 3 0) (M 3 1) (M 3 3)) +
      (-1 : ℤ) ^ 3 * (M 0 3) * (det3row (M 1 0) (M 1 1) (M 1 2) (M 2 0) (M 2 1) (M 2 2) (M 3 0) (M 3 1) (M 3 2)) = _
    unfold det4row
    ring

  have det5num_ok (a b c d e f g h i j k l m n o : ℤ) :
      (sym5 a b c d e f g h i j k l m n o).det = det5num a b c d e f g h i j k l m n o := by
    rw [det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_four]
    simp only [det4row_ok]
    change (-1 : ℤ) ^ 0 * a * (det4row f g h i g j k l h k m n i l n o) + (
      (-1 : ℤ) ^ 1 * b * (det4row b g h i c j k l d k m n e l n o) +
      (-1 : ℤ) ^ 2 * c * (det4row b f h i c g k l d h m n e i n o) +
      (-1 : ℤ) ^ 3 * d * (det4row b f g i c g j l d h k n e i l o) +
      (-1 : ℤ) ^ 4 * e * (det4row b f g h c g j k d h k m e i l n)) = _
    unfold det4row det3row det5num
    ring

  have ten_det (σ : Equiv.Perm (Fin 9)) :
      (toep (n := 10) σ).det = tenMinus (digits σ) * tenPlus (digits σ) := by
    let x (i : Fin 9) := ((σ i).val + 1 : ℤ)
    let C := sym5 1 (x 0) (x 1) (x 2) (x 3)
          1 (x 0) (x 1) (x 2) 1
          (x 0) (x 1) 1 (x 0) 1
    let D := sym5 (x 8) (x 7) (x 6) (x 5) (x 4)
          (x 6) (x 5) (x 4) (x 3) (x 4)
          (x 3) (x 2) (x 2) (x 1) (x 0)
    let E : Fin 5 ⊕ Fin 5 ≃ Fin 10 :=
      (Equiv.sumCongr (Equiv.refl _) Fin.revPerm).trans finSumFinEquiv
    have hblocks : (toep (n := 10) σ).submatrix E E = fromBlocks C D D C := by
      ext (i|i) (j|j) <;> fin_cases i <;> fin_cases j <;> rfl
    have hminus : C - D = sym5 (1 - (x 8)) ((x 0) - (x 7)) ((x 1) - (x 6)) ((x 2) - (x 5)) ((x 3) - (x 4))
          (1 - (x 6)) ((x 0) - (x 5)) ((x 1) - (x 4)) ((x 2) - (x 3)) (1 - (x 4))
          ((x 0) - (x 3)) ((x 1) - (x 2)) (1 - (x 2)) ((x 0) - (x 1)) (1 - (x 0)) := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    have hplus : C + D = sym5 (1 + (x 8)) ((x 0) + (x 7)) ((x 1) + (x 6)) ((x 2) + (x 5)) ((x 3) + (x 4))
          (1 + (x 6)) ((x 0) + (x 5)) ((x 1) + (x 4)) ((x 2) + (x 3)) (1 + (x 4))
          ((x 0) + (x 3)) ((x 1) + (x 2)) (1 + (x 2)) ((x 0) + (x 1)) (1 + (x 0)) := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [← Matrix.det_submatrix_equiv_self E (toep (n := 10) σ), hblocks, evenBlocks,
        hminus, hplus, det5num_ok, det5num_ok]
    rfl
  have modEq_det5num {modulus a b c d e f g h i j k l m n o a' b' c' d' e' f' g' h' i' j' k' l' m' n' o' : ℤ}
      (ha : Int.ModEq modulus a a')
      (hb : Int.ModEq modulus b b')
      (hc : Int.ModEq modulus c c')
      (hd : Int.ModEq modulus d d')
      (he : Int.ModEq modulus e e')
      (hf : Int.ModEq modulus f f')
      (hg : Int.ModEq modulus g g')
      (hh : Int.ModEq modulus h h')
      (hi : Int.ModEq modulus i i')
      (hj : Int.ModEq modulus j j')
      (hk : Int.ModEq modulus k k')
      (hl : Int.ModEq modulus l l')
      (hm : Int.ModEq modulus m m')
      (hn : Int.ModEq modulus n n')
      (ho : Int.ModEq modulus o o')
      : Int.ModEq modulus (det5num a b c d e f g h i j k l m n o) (det5num a' b' c' d' e' f' g' h' i' j' k' l' m' n' o') := by
    unfold det5num
    all_goals repeat' first | assumption | apply Int.ModEq.refl | apply Int.ModEq.mul | apply Int.ModEq.sub | apply Int.ModEq.add
  have modEq_tenMinus {modulus a b c d e f g h i a' b' c' d' e' f' g' h' i' : ℤ}
      (ha : Int.ModEq modulus a a')
      (hb : Int.ModEq modulus b b')
      (hc : Int.ModEq modulus c c')
      (hd : Int.ModEq modulus d d')
      (he : Int.ModEq modulus e e')
      (hf : Int.ModEq modulus f f')
      (hg : Int.ModEq modulus g g')
      (hh : Int.ModEq modulus h h')
      (hi : Int.ModEq modulus i i')
      : Int.ModEq modulus (tenMinus [a,b,c,d,e,f,g,h,i]) (tenMinus [a',b',c',d',e',f',g',h',i']) := by
    unfold tenMinus
    apply modEq_det5num
    all_goals repeat' first | assumption | apply Int.ModEq.refl | apply Int.ModEq.mul | apply Int.ModEq.sub
  let lowerPair (q : ℕ) (a b : ℤ) : Bool :=
    if q ≤ a.natAbs then true else if a=0 then true else b == 0 || decide (q ≤ a.natAbs*b.natAbs)

  have lowerPair_sound (q : ℕ) (a b : ℤ) (h : lowerPair q a b = true) (hn : a*b ≠ 0) :
      q ≤ (a*b).natAbs := by
    have ha : a ≠ 0 := left_ne_zero_of_mul hn
    have hb : b ≠ 0 := right_ne_zero_of_mul hn
    rw [Int.natAbs_mul]
    by_cases hq : q ≤ a.natAbs
    · exact hq.trans (Nat.le_mul_of_pos_right a.natAbs (Int.natAbs_pos.mpr hb))
    · simpa [lowerPair,hq,ha,hb] using h
  let prime : Fin 24 → ℤ := ![65537,65539,65543,65551,65557,65563,65579,65581,65587,65599,65609,65617,65629,65633,65647,65651,65657,65677,65687,65699,65701,65707,65713,65717]
  let order : Fin 24 → Fin 4 → Fin 4 := ![![0,1,2,3],![0,1,3,2],![0,2,1,3],![0,2,3,1],![0,3,1,2],![0,3,2,1],![1,0,2,3],![1,0,3,2],![1,2,0,3],![1,2,3,0],![1,3,0,2],![1,3,2,0],![2,0,1,3],![2,0,3,1],![2,1,0,3],![2,1,3,0],![2,3,0,1],![2,3,1,0],![3,0,1,2],![3,0,2,1],![3,1,0,2],![3,1,2,0],![3,2,0,1],![3,2,1,0]]
  let coeff : Fin 4 → Fin 4 → ℤ := ![![23908427761661974537444857215370747103745905358444749668424444992470568350041848897173044061935242837759433222164880,11814472200893850893307267559827162265956978537187291980814873826474834177297303588144647903280085198675439057451701,32038079875558167065955994653651586558168366731323126880279228273272841626071680552271507647036682805549234204375953,13626374772980890123221155201030727121580412515463160125256446665533023830235457533533735497939302344595509856189285],![35990303324977839910022663118539543564813005086175894693719630826177007632348914846337180406949262732203130031824438,28420152476759643528332311325623912285741105370967599268645812655536609347109253423216579220973782345985489925536275,34586486202017725744232476400600388390352664807712256875153806032986185827149768018233286606249582942406066829022788,23084089912887114747306461100056490333270719448771742144643241121927099168861499568897356431114341759274737723889227],![12053809615738101366209262485358896170163872240795803190412384718615933911109068770265230579161569295751638939895334,38721731658860595932732210555604643942345045150658703062575689173186780095464606279445577712284432443021039750448710,20842887456191426065356037107033794233610746080047122896929050494346518932736394850793785849536755913024511005501686,9768925880304759255631764481882888703331999670916699504857869371602035044336220670618340969208555534782426644336089],![9434813908716966806252491810611036210728880457001881102218533220487758090146458057347480062145238320865414146297167,2430998274580792265557485188824504555408534083604734342738618102553044363775127280316130273653013198897647606745133,34613578382875005054349403783534565392045717094544986329800405836021355589511592435385822562463948118889612471372301,34907964044922118493769893846910116891268531507266726880017436598689109940213112798073502211929113547926942115767218]]

  let encode (j : Fin 4) (f g h i : ℤ) : ℤ := coeff j 0*f+coeff j 1*g+coeff j 2*h+coeff j 3*i

  let suffix (r : Fin 24) (f g h i : ℤ) : List ℤ :=
    let pick := ![f,g,h,i]
    [pick (order r 0), pick (order r 1), pick (order r 2), pick (order r 3)]

  let safe (p value : ℤ) : Bool :=
    let rem := value%p
    rem == 0 || decide (9 ≤ rem ∧ rem ≤ p-9)

  let small (ds : List ℤ) : Bool := lowerPair 9 (tenMinus ds) (tenPlus ds)

  let batch : List ℤ → List ℤ → Bool := fun
    | [a,b,c,d,e], [f,g,h,i] =>
      let value := tenMinus [a,b,c,d,e,encode 0 f g h i,encode 1 f g h i,encode 2 f g h i,encode 3 f g h i]
      (List.finRange 24).all fun r => safe (prime r) value || small ([a,b,c,d,e] ++ suffix r f g h i)
    | _, _ => false
  let walk : ℕ → List ℤ → List ℤ → Bool := Nat.rec batch fun _ visit pre pool =>
    pool.all fun x => visit (pre++[x]) (pool.erase x)
  have coeff_ok : ∀ (r : Fin 24) (j k : Fin 4),
      Int.ModEq (prime r) (coeff j k) (if order r j = k then 1 else 0) := by decide +kernel

  have size_ok : ∀ r : Fin 24, 18 ≤ prime r := by decide +kernel

  have decoded (r : Fin 24) (j : Fin 4) (f g h i : ℤ) :
      Int.ModEq (prime r) (encode j f g h i) (![f,g,h,i] (order r j)) := by
    have eq := ((((coeff_ok r j 0).mul (Int.ModEq.refl f)).add ((coeff_ok r j 1).mul (Int.ModEq.refl g))).add
      ((coeff_ok r j 2).mul (Int.ModEq.refl h))).add ((coeff_ok r j 3).mul (Int.ModEq.refl i))
    generalize ht : order r j = t at eq ⊢
    fin_cases t <;> simpa [encode] using eq

  have safe_lower {p z a : ℤ} (hp : 18 ≤ p) (hs : safe p z = true) (hr : Int.ModEq p z a) :
      a = 0 ∨ 9 ≤ a.natAbs := by
    change z%p = a%p at hr
    simp only [safe,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at hs
    rw [hr] at hs
    by_contra he
    have lo : -9<a := by rcases Int.natAbs_eq a with q|q <;> omega
    have hi : a<9 := by rcases Int.natAbs_eq a with q|q <;> omega
    by_cases hz : 0 ≤ a
    · rw [Int.emod_eq_of_lt hz (by omega)] at hs
      omega
    · have h : a%p = a+p := (Int.add_emod_right a p).symm.trans (Int.emod_eq_of_lt (by omega) (by omega))
      rw [h] at hs
      omega

  let keys (r : Fin 24) : List (Fin 4) := [order r 0,order r 1,order r 2,order r 3]

  have allOrders : ([0,1,2,3] : List (Fin 4)).permutations'.all
      (fun l => (List.finRange 24).any fun r => keys r == l) = true := by decide +kernel

  have cover (f g h i : ℤ) {s : List ℤ} (hle : s.Perm [f,g,h,i]) : ∃ r : Fin 24, s = suffix r f g h i := by
    let pick : Fin 4 → ℤ := ![f,g,h,i]
    have hm : s ∈ (([0,1,2,3] : List (Fin 4)).map pick).permutations' := List.mem_permutations'.mpr hle
    rw [← List.map_permutations'] at hm
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hm
    obtain ⟨r,_,he⟩ := List.any_eq_true.mp (List.all_eq_true.mp allOrders l hl)
    have hh : keys r = l := beq_iff_eq.mp he
    exact ⟨r,congrArg (List.map pick) hh.symm⟩

  have batch_sound (pre pool s : List ℤ) (hm : s.Perm pool) (hc : batch pre pool = true) : small (pre++s) = true := by
    unfold batch at hc
    split at hc
    next a b c d e f g h i =>
      obtain ⟨r,rfl⟩ := cover f g h i hm
      have hrow := List.all_eq_true.mp hc r (List.mem_finRange r)
      simp only [Bool.or_eq_true] at hrow
      rcases hrow with hs|hg
      · have hr := modEq_tenMinus (modulus:=prime r) (Int.ModEq.refl a) (Int.ModEq.refl b) (Int.ModEq.refl c)
          (Int.ModEq.refl d) (Int.ModEq.refl e) (decoded r 0 f g h i) (decoded r 1 f g h i) (decoded r 2 f g h i) (decoded r 3 f g h i)
        obtain hz|hl := safe_lower (size_ok r) hs hr
        · change lowerPair 9 _ _=true
          change tenMinus ([a,b,c,d,e]++suffix r f g h i)=0 at hz
          simp only [List.cons_append,List.nil_append] at hz
          simp [lowerPair,hz]
        · change lowerPair 9 _ _=true
          change 9 ≤ (tenMinus ([a,b,c,d,e]++suffix r f g h i)).natAbs at hl
          simp only [List.cons_append,List.nil_append] at hl
          simp [lowerPair,hl]
      · exact hg
    next => contradiction

  have walk_sound (n : ℕ) (pre pool s : List ℤ) (hle : s.Perm pool) (hlen : s.length = n+4)
      (hc : walk n pre pool = true) : small (pre++s) = true := by
    induction n generalizing pre pool s with
    | zero => exact batch_sound pre pool s hle hc
    | succ n ih =>
      cases s with
      | nil => simp at hlen
      | cons x xs =>
        obtain ⟨hx,hxs⟩ := List.cons_perm_iff_perm_erase.mp hle
        have ht := List.all_eq_true.mp hc x hx
        have hl : xs.length = n+4 := by simp at hlen; omega
        simpa [List.append_assoc] using ih (pre++[x]) (pool.erase x) xs hxs hl ht
  have all7 {f : ℤ→Bool} {x0 x1 x2 x3 x4 x5 x6: ℤ} (h0 : f x0=true) (h1 : f x1=true) (h2 : f x2=true) (h3 : f x3=true) (h4 : f x4=true) (h5 : f x5=true) (h6 : f x6=true) : [x0,x1,x2,x3,x4,x5,x6].all f=true := by
    simp [h0,h1,h2,h3,h4,h5,h6]
  have all8 {f : ℤ→Bool} {x0 x1 x2 x3 x4 x5 x6 x7: ℤ} (h0 : f x0=true) (h1 : f x1=true) (h2 : f x2=true) (h3 : f x3=true) (h4 : f x4=true) (h5 : f x5=true) (h6 : f x6=true) (h7 : f x7=true) : [x0,x1,x2,x3,x4,x5,x6,x7].all f=true := by
    simp [h0,h1,h2,h3,h4,h5,h6,h7]
  have all9 {f : ℤ→Bool} {x0 x1 x2 x3 x4 x5 x6 x7 x8: ℤ} (h0 : f x0=true) (h1 : f x1=true) (h2 : f x2=true) (h3 : f x3=true) (h4 : f x4=true) (h5 : f x5=true) (h6 : f x6=true) (h7 : f x7=true) (h8 : f x8=true) : [x0,x1,x2,x3,x4,x5,x6,x7,x8].all f=true := by
    simp [h0,h1,h2,h3,h4,h5,h6,h7,h8]
  have fan {n : ℕ} {pre pool : List ℤ} (h : pool.all (fun x => walk n (pre++[x]) (pool.erase x))=true) :
      walk (n+1) pre pool=true := h
  have cert : walk 5 [] [1,2,3,4,5,6,7,8,9]=true := by
    apply fan (n:=4) (pre:=[]) (pool:=[1,2,3,4,5,6,7,8,9])
    apply all9 <;> apply fan (n:=3) <;> apply all8
    all_goals
      apply fan (n:=2)
      apply all7 <;> decide +kernel
  have lower (σ : Equiv.Perm (Fin 9)) (hn : (toep (n:=10) σ).det ≠ 0) : 9 ≤ (toep (n:=10) σ).det.natAbs := by
    have hm : (digits σ).Perm [1,2,3,4,5,6,7,8,9] := σ.ofFn_comp_perm (fun i : Fin 9 => (i.val+1 : ℤ))
    have hl : (digits σ).length=9 := by simp [digits]
    have hc := walk_sound 5 [] _ _ hm hl cert
    rw [ten_det] at hn ⊢
    exact lowerPair_sound 9 _ _ hc hn
  constructor
  · refine ⟨Equiv.swap (7 : Fin 9) 8, ?_⟩
    rw [ten_det]
    decide +kernel
  · intro w hw
    obtain ⟨σ,hn,he⟩ := hw
    exact (lower σ hn).trans_eq he.symm
end OMA.S_oeis_a374242.Finite


namespace OMA.S_oeis_a374242.Finite
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem unit13 : ∃ σ : Equiv.Perm (Fin (13-1)), (toep (n:=13) σ).det.natAbs = 1 := by
  let v : Fin 12 → Fin 12 := ![9,3,11,2,7,1,8,5,6,4,0,10]
  let w : Fin 12 → Fin 12 := ![10,5,3,1,9,7,8,4,6,0,11,2]
  let σ : Equiv.Perm (Fin (13-1)) := ⟨v,w,by decide +kernel,by decide +kernel⟩
  let N : Matrix (Fin 13) (Fin 13) ℤ := Matrix.of ![
    ![99,-109,-306,298,-99,-188,603,-189,-100,297,-307,-108,100],
    ![-109,118,337,-324,107,209,-661,202,111,-327,334,121,-108],
    ![-306,337,946,-919,306,579,-1861,581,306,-915,947,334,-307],
    ![298,-324,-919,891,-296,-570,1808,-560,-303,893,-915,-327,297],
    ![-99,107,306,-296,99,192,-606,188,104,-303,306,111,-100],
    ![-188,209,579,-570,192,355,-1144,362,188,-560,581,202,-189],
    ![603,-661,-1861,1808,-606,-1144,3667,-1144,-606,1808,-1861,-661,603],
    ![-189,202,581,-560,188,362,-1144,355,192,-570,579,209,-188],
    ![-100,111,306,-303,104,188,-606,192,99,-296,306,107,-99],
    ![297,-327,-915,893,-303,-560,1808,-570,-296,891,-919,-324,298],
    ![-307,334,947,-915,306,581,-1861,579,306,-919,946,337,-306],
    ![-108,121,334,-327,111,202,-661,209,107,-324,337,118,-109],
    ![100,-108,-307,297,-100,-189,603,-188,-99,298,-306,-109,99]]
  have h : toep (n:=13) σ * N = 1 := by decide +kernel
  have hu : IsUnit (toep (n:=13) σ).det :=
    IsUnit.of_mul_eq_one N.det (by rw [← Matrix.det_mul,h,Matrix.det_one])
  exact ⟨σ,Int.isUnit_iff_natAbs_eq.mp hu⟩
end OMA.S_oeis_a374242.Finite

section
open Finset Function
namespace OMA.S_oeis_a374242.Ladder
theorem ladder_zero {R : Type*} [CommRing R] (r : ℕ) (d : ℕ) (hd : d=6*r+3)
    (w : R) (L Y : ℕ → R)
    (hiL : L 2 = 2*w-L d-L 1-Y 1+(d:R)*Y d)
    (hiY : Y 2 = 2*w-L d-L 1)
    (hL : ∀ i, 2 ≤ i → i < d → L (i+1) = 2*w-Y (i-1)-Y i-L i)
    (hY : ∀ i, 2 ≤ i → i < d → Y (i+1) = w-Y (i-1)-L i+L (i-1))
    (hl : w-L (d-1)-Y 1-Y d=0)
    (hy : (1-(d:R))*w+(d:R)*L 1-Y (d-1)-L d+L (d-1)=0)
    (hf : (d:R)*w+(∑ j ∈ range d, (L (j+1)+Y (j+1)))-L 1+Y 1-(d:R)*Y d=0) :
    w=0 ∧ ∀ i, 1 ≤ i → i ≤ d → L i=0 ∧ Y i=0 := by
  let advance (s : (R × R × R × R × R × R)) : (R × R × R × R × R × R) :=
    let l := 2*s.2.2.2.2.1 - s.2.2.2.1 - s.2.1 - s.1
    let y := s.2.2.2.2.1 - s.2.2.2.1 - s.1 + s.2.2.1
    (l,y,s.1,s.2.1,s.2.2.2.2.1,s.2.2.2.2.2 + (l+y))

  let jump (q : R) (s : (R × R × R × R × R × R)) : (R × R × R × R × R × R) :=
    let g := 4*q*(s.1+s.2.2.2.1-s.2.2.2.2.1)
    ⟨s.1+g,s.2.1+g,s.2.2.1-g,s.2.2.2.1-g,s.2.2.2.2.1,
      s.2.2.2.2.2+q*(4*s.1+4*s.2.2.2.1+2*s.2.2.2.2.1)⟩

  have six_steps (s : (R × R × R × R × R × R)) :
      advance^[6] s = jump 1 s := by
    change advance (advance (advance (advance (advance (advance s))))) = _
    rcases s with ⟨l,y,pl,py,bo,total⟩
    simp only [advance,jump,Prod.mk.injEq]
    refine ⟨?_,?_,?_,?_,True.intro,?_⟩ <;> ring

  have jumps_add (p q : R) (s : (R × R × R × R × R × R)) :
      jump p (jump q s) = jump (p+q) s := by
    rcases s with ⟨l,y,pl,py,bo,total⟩
    simp only [jump,Prod.mk.injEq]
    refine ⟨?_,?_,?_,?_,True.intro,?_⟩ <;> ring

  have advance_blocks (r : ℕ) (s : (R × R × R × R × R × R)) :
      advance^[6*r] s = jump (r:R) s := by
    induction r with
    | zero => rcases s with ⟨l,y,pl,py,bo,total⟩; simp [jump]
    | succ r ih =>
      rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply,six_steps,ih,jumps_add]
      simp [add_comm]

  let start (d a b c e w : R) : (R × R × R × R × R × R) :=
    let l := 2*w-c-a-b+d*e
    let y := 2*w-c-a
    ⟨l,y,a,b,w,a+b+(l+y)⟩

  have end_zero (q a b c e w : R)
      (s : (R × R × R × R × R × R)) (hs : s = advance (jump q (start (6*q+3) a b c e w)))
      (hc : s.1 = c) (he : s.2.1 = e) (hl : w-s.2.2.1-b-e = 0)
      (hy : (1-(6*q+3))*w+(6*q+3)*a-s.2.2.2.1-c+s.2.2.1 = 0)
      (hf : (6*q+3)*w+s.2.2.2.2.2-a+b-(6*q+3)*e = 0) :
      a=0 ∧ b=0 ∧ c=0 ∧ e=0 ∧ w=0 := by
    subst s
    simp only [advance,jump,start] at hc he hl hy hf
    refine ⟨?_,?_,?_,?_,?_⟩
    · linear_combination (1) * he + (-1) * hl
    · linear_combination (144*q^3 + 156*q^2 + 66*q + 11) * hc + (-3*(2*q + 1)*(48*q^2 + 40*q + 9)) * he + (3*(2*q + 1)^2*(12*q + 5)) * hl + (3*(2*q + 1)*(4*q + 1)) * hy + (2*(12*q^2 + 9*q + 2)) * hf
    · linear_combination (-144*q^3 - 180*q^2 - 74*q - 11) * hc + ((2*q + 1)*(12*q + 5)*(12*q + 7)) * he + (-(2*q + 1)*(72*q^2 + 78*q + 23)) * hl + (-(2*q + 1)*(12*q + 5)) * hy + (-(2*q + 1)*(12*q + 5)) * hf
    · linear_combination (-2*(3*q + 1)*(4*q + 1)) * hc + ((4*q + 1)*(12*q + 7)) * he + (-(2*q + 1)*(12*q + 5)) * hl + (-4*q - 1) * hy + (-4*q - 1) * hf
    · linear_combination (-24*q^2 - 14*q - 3) * hc + (8*(2*q + 1)*(3*q + 1)) * he + (-(2*q + 1)*(12*q + 5)) * hl + (-4*q - 1) * hy + (-4*q - 1) * hf

  let state (j : ℕ) : (R × R × R × R × R × R) :=
    ⟨L (j+2),Y (j+2),L (j+1),Y (j+1),w,
      ∑ i ∈ range (j+2), (L (i+1)+Y (i+1))⟩
  have hs0 : state 0 = start (d:R) (L 1) (Y 1) (L d) (Y d) w := by
    dsimp [state,start]
    simp only [sum_range_succ,sum_range_zero,zero_add]
    rw [hiL,hiY]
  have step (j : ℕ) (hj : j+2 < d) : state (j+1) = advance (state j) := by
    have hl' := hL (j+2) (by omega) hj
    have hy' := hY (j+2) (by omega) hj
    have hsum := sum_range_succ (fun i => L (i+1)+Y (i+1)) (j+2)
    dsimp [state,advance]
    have hj' : j+2-1=j+1 := by omega
    rw [hj'] at hl' hy'
    rw [hsum,hl',hy']
  have track (j : ℕ) (hj : j+2 ≤ d) : state j = advance^[j] (state 0) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [step j (by omega),ih (by omega),Function.iterate_succ_apply']
  let j := 6*r+1
  have hj : j+2=d := by dsimp [j]; omega
  have hj' : j+1=d-1 := by omega
  have hdR : (d:R)=6*(r:R)+3 := by rw [hd]; push_cast; ring
  have hend : state j = advance (jump (r:R) (start (6*(r:R)+3) (L 1) (Y 1) (L d) (Y d) w)) := by
    rw [track j (by omega),hs0]
    change advance^[(6*r).succ] _ = _
    rw [Function.iterate_succ_apply',advance_blocks,hdR]
  have fin := end_zero (r:R) (L 1) (Y 1) (L d) (Y d) w (state j) hend
    (by simp [state,hj]) (by simp [state,hj]) (by simpa [state,hj'] using hl)
    (by simpa [state,hj',← hdR] using hy) (by simpa [state,hj,← hdR] using hf)
  rcases fin with ⟨h1,h2,h3,h4,hw⟩
  refine ⟨hw,?_⟩
  intro i hi hi'
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases ha : i=1
    · simpa [ha] using And.intro h1 h2
    by_cases hb : i=2
    · subst i; rw [hiL,hiY,h1,h2,h3,h4,hw]; simp
    have hp : 2 ≤ i-1 := by omega
    obtain ⟨al,ay⟩ := ih (i-1) (by omega) (by omega) (by omega)
    obtain ⟨bl,by'⟩ := ih (i-1-1) (by omega) (by omega) (by omega)
    have li := hL (i-1) hp (by omega)
    have yi := hY (i-1) hp (by omega)
    have ei : i-1+1=i := by omega
    simpa [ei,al,ay,bl,by',hw] using And.intro li yi
end OMA.S_oeis_a374242.Ladder
end

namespace OMA.S_oeis_a374242.Wider

variable {R : Type*} [CommRing R]

/-- Two applications of the middle recurrence restore the original entry. -/
theorem middle_period {m : ℕ} (M : ℕ → R) (w : R)
    (rec : ∀ j< m, M (j+2)=w-M j) (j : ℕ) (hj : j+2< m) : M (j+4)=M j := by
  have h₁ := rec j (by omega)
  have h₂ := rec (j+2) hj
  change M (j+4)=w-M (j+2) at h₂
  rw [h₂,h₁]
  ring

/-- A block of four middle entries has sum 2w. -/
theorem middle_four {m : ℕ} (M : ℕ → R) (w : R)
    (rec : ∀ j< m, M (j+2)=w-M j) (j : ℕ) (hj : j+1< m) :
    M j+M (j+1)+M (j+2)+M (j+3)=2*w := by
  rw [rec j (by omega),show M (j+3)=w-M (j+1) from rec (j+1) hj]
  ring

private theorem middle_quarters (M : ℕ → R) (w : R) (n : ℕ)
    (rec : ∀ j<4*n, M (j+2)=w-M j) :
    M (4*n)=M 0 ∧ M (4*n+1)=M 1 ∧
      (∑ j ∈ Finset.range (4*n), M (j+1)) = ((2*n:ℕ):R)*w := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h₀,h₁,hs⟩ := ih (fun j hj => rec j (by omega))
    have a := middle_period M w rec (4*n) (by omega)
    have b := middle_period M w rec (4*n+1) (by omega)
    have c := middle_four M w rec (4*n+1) (by omega)
    rw [show 4*(n+1)=4*n+4 by omega]
    refine ⟨a.trans h₀, b.trans h₁, ?_⟩
    simp only [Finset.sum_range_succ, hs, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    simp only [Nat.cast_mul, Nat.cast_ofNat] at hs
    linear_combination c

/-- For d=6r+3 the middle interval has length divisible by four. Its endpoints
determine the opposite boundary entries and its interior sum. -/
theorem middle_segment {r d m : ℕ} (hd : d=6*r+3) (hm : m=2*d-2)
    (M : ℕ → R) (w Ld Y1 : R) (rec : ∀ j< m, M (j+2)=w-M j)
    (hL : M 0=Ld) (hR : M (m+1)=Y1) :
    M 1=Y1 ∧ M m=Ld ∧ (∑ j ∈ Finset.range m, M (j+1)) = ((d-1:ℕ):R)*w := by
  have hlen : m=4*(3*r+1) := by omega
  have ha := middle_quarters M w (3*r+1) (fun j hj => rec j (by omega))
  rw [←hlen] at ha
  exact ⟨ha.2.1.symm.trans hR,ha.1.trans hL,by simpa only [show 2*(3*r+1)=d-1 by omega] using ha.2.2⟩

/-- Zero middle forcing and zero endpoint data force every middle entry to vanish. -/
theorem middle_zero {r d m : ℕ} (hd : d=6*r+3) (hm : m=2*d-2)
    (M : ℕ → R) (w Ld Y1 : R) (rec : ∀ j< m, M (j+2)=w-M j)
    (hL : M 0=Ld) (hR : M (m+1)=Y1) (hw : w=0) (hLd : Ld=0) (hY : Y1=0) :
    ∀ j, j≤ m+1 → M j=0 := by
  have h₀ := hL.trans hLd
  have h₁ := (middle_segment hd hm M w Ld Y1 rec hL hR).1.trans hY
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    by_cases hz : j=0
    · simpa [hz] using h₀
    by_cases ho : j=1
    · simpa [ho] using h₁
    have hr := rec (j-2) (by omega)
    rw [show j-2+2=j by omega,hw,ih (j-2) (by omega) (by omega),sub_zero] at hr
    exact hr

end OMA.S_oeis_a374242.Wider

section
open Matrix Finset
namespace OMA.S_oeis_a374242.Wider
variable {R : Type*} [CommRing R]

theorem bordered_kernel_zero (r d N : ℕ) (hd : d=6*r+3) (hN : N=4*d-2)
    (A : Matrix (Fin (N+1)) (Fin (N+1)) R) (h00 : A 0 0=1)
    (h0s : ∀ j : Fin N, A 0 j.succ=(if j.val=0 then 0 else if j.val=3*d-2 then 2 else if j.val=4*d-3 then 1-(d:R) else 1))
    (hs0 : ∀ i : Fin N, A i.succ 0=(if i.val=0 then 0 else if i.val=3*d-2 then 2 else if i.val=4*d-3 then 1-(d:R) else 1))
    (hss : ∀ i j : Fin N, A i.succ j.succ=
      -(if Nat.dist i.val j.val=1 then 1 else 0)
      -(if Nat.dist i.val j.val=3*d-2 then 1 else 0)
      +(if Nat.dist i.val j.val=3*d-1 then 1 else 0)
      +(if Nat.dist i.val j.val=4*d-3 then (d:R) else 0))
    (v : Fin (N+1) → R) (h : A.mulVec v=0) : v=0 := by
  let weight (d i : ℕ) : R :=
    if i=1 then 0 else if i=3*d-1 then 2 else if i=4*d-2 then 1-(d:R) else 1
  let pad := fun {n : ℕ} (u : Fin (n+1) → R) (i : ℕ) =>
    if hi : 1≤ i ∧ i≤ n then u ⟨i,by omega⟩ else 0
  let borderCoefficient (d j : ℕ) : R :=
    if j=0 then 0 else if j=3*d-2 then 2 else if j=4*d-3 then 1-(d:R) else 1
  have raw_zero (r d N : ℕ) (hd : d=6*r+3) (hN : N=4*d-2) (w : R) (x : ℕ → R)
      (x0 : x 0=0) (outside : ∀ k, N< k → x k=0)
      (top : w+(∑ j ∈ range N,x (j+1))-x 1+x (3*d-1)-(d:R)*x N=0)
      (row : ∀ i, 1≤ i → i≤ N →
        weight d i*w - (x (i-1)+x (i+1)) -
        (x (i-(3*d-2))+x (i+(3*d-2))) +
        (x (i-(3*d-1))+x (i+(3*d-1))) +
        (d:R)*(x (i-(4*d-3))+x (i+(4*d-3)))=0) :
      w=0 ∧ ∀ i, 1≤ i → i≤ N → x i=0 := by
    let T := 3*d-2
    let m := 2*d-2
    let M := fun i => x (d+i)
    let Y := fun i => x (T+i)
    have hd3 : 3≤ d := by omega
    have hT : T=3*d-2 := rfl
    have hm : m=2*d-2 := rfl
    have yp : T+1=3*d-1 := by omega
    have yd : T+d=N := by omega
    have mend : d+m+1=T+1 := by omega
    have mend' : M (m+1)=Y 1 := by change x (d+(m+1))=x (T+1); congr 1
    have recurM (j : ℕ) (hj : j< m) : M (j+2)=w-M j := by
      have e:=row (d+j+1) (by omega) (by omega)
      simp only [weight,if_neg (show d+j+1≠1 by omega),if_neg (show d+j+1≠3*d-1 by omega),
        if_neg (show d+j+1≠4*d-2 by omega),one_mul] at e
      have z1 : d+j+1-(3*d-2)=0 := by omega
      have z2 : d+j+1-(3*d-1)=0 := by omega
      have z3 : d+j+1-(4*d-3)=0 := by omega
      rw [z1,z2,z3,x0,outside (d+j+1+(3*d-2)) (by omega),outside (d+j+1+(3*d-1)) (by omega),
          outside (d+j+1+(4*d-3)) (by omega)] at e
      rw [show d+j+1-1=d+j by omega] at e
      change x (d+j+2)=w-x (d+j)
      linear_combination -e
    obtain ⟨first,last,midSum⟩:=middle_segment hd hm M w (x d) (Y 1) recurM (by simp [M]) mend'
    have eqL1 : -x 2-Y 1+Y 2+(d:R)*Y d=0 := by
      have e:=row 1 (by omega) (by omega)
      simp [weight] at e
      dsimp only [Y]
      rw [show 1-(3*d-2)=0 by omega,show 1-(3*d-1)=0 by omega,
        show 1-(4*d-3)=0 by omega,x0,show 1+(3*d-2)=T+1 by omega,
        show 1+(3*d-1)=T+2 by omega,show 1+(4*d-3)=T+d by omega] at e
      linear_combination e
    have eqY1 : Y 2=2*w-x d-x 1 := by
      have e:=row (T+1) (by omega) (by omega)
      simp only [weight,if_neg (show T+1≠1 by omega),if_pos yp] at e
      have h : x T=x d := by simpa only [M,show d+m=T by omega] using last
      rw [show T+1-1=T by omega,h,show T+1-(3*d-2)=1 by omega,
          show T+1-(3*d-1)=0 by omega,show T+1-(4*d-3)=0 by omega,x0,
          outside (T+1+(3*d-2)) (by omega),outside (T+1+(3*d-1)) (by omega),
          outside (T+1+(4*d-3)) (by omega)] at e
      change x (T+2)=_
      linear_combination -e
    have left (i : ℕ) (lo : 2≤ i) (hi : i< d) :
        w-x (i-1)-x (i+1)-Y i+Y (i+1)=0 := by
      have e:=row i (by omega) (by omega)
      dsimp only [Y]
      simp only [weight,if_neg (show i≠1 by omega),if_neg (show i≠3*d-1 by omega),
        if_neg (show i≠4*d-2 by omega),one_mul] at e
      rw [show i-(3*d-2)=0 by omega,show i-(3*d-1)=0 by omega,
        show i-(4*d-3)=0 by omega,x0,outside (i+(4*d-3)) (by omega),
        show i+(3*d-2)=T+i by omega,show i+(3*d-1)=T+(i+1) by omega] at e
      linear_combination e
    have right (i : ℕ) (lo : 2≤ i) (hi : i< d) :
        Y (i+1)=w-Y (i-1)-x i+x (i-1) := by
      have e:=row (T+i) (by omega) (by omega)
      dsimp only [Y]
      simp only [weight,if_neg (show T+i≠1 by omega),if_neg (show T+i≠3*d-1 by omega),
        if_neg (show T+i≠4*d-2 by omega),one_mul] at e
      rw [show T+i-(3*d-2)=i by omega,show T+i-(3*d-1)=i-1 by omega,
        show T+i-(4*d-3)=0 by omega,x0,outside (T+i+(3*d-2)) (by omega),
        outside (T+i+(3*d-1)) (by omega),outside (T+i+(4*d-3)) (by omega),
        show T+i-1=T+(i-1) by omega] at e
      linear_combination -e
    have lEnd : w-x (d-1)-Y 1-Y d=0 := by
      have e:=row d (by omega) (by omega)
      have h : x (d+1)=Y 1 := first
      rw [h] at e
      simp only [weight,if_neg (show d≠1 by omega),if_neg (show d≠3*d-1 by omega),
        if_neg (show d≠4*d-2 by omega),one_mul] at e
      rw [show d-(3*d-2)=0 by omega, show d-(3*d-1)=0 by omega,
        show d-(4*d-3)=0 by omega,x0,outside (d+(3*d-1)) (by omega),
        outside (d+(4*d-3)) (by omega), show d+(3*d-2)=T+d by omega] at e
      change w-x (d-1)-Y 1-x (T+d)=0
      linear_combination e
    have rEnd : (1-(d:R))*w+(d:R)*x 1-Y (d-1)-x d+x (d-1)=0 := by
      have e:=row N (by omega) (by omega)
      simp only [weight,if_neg (show N≠1 by omega),if_neg (show N≠3*d-1 by omega),if_pos hN] at e
      rw [outside (N+1) (by omega),outside (N+(3*d-2)) (by omega),
        outside (N+(3*d-1)) (by omega),outside (N+(4*d-3)) (by omega),
        show N-(3*d-2)=d by omega,show N-(3*d-1)=d-1 by omega,
        show N-(4*d-3)=1 by omega,show N-1=T+(d-1) by omega] at e
      dsimp [Y]
      linear_combination e
    have splitSum : (∑ j ∈ range N,x (j+1)) =
        (∑ j ∈ range d,x (j+1))+(∑ j ∈ range m, M (j+1))+(∑ j ∈ range d,Y (j+1)) := by
      rw [show N=d+m+d by omega,Finset.sum_range_add,Finset.sum_range_add]
      simp only [M,Y,show d+m=T by omega,Nat.add_assoc]
    have dc : ((d-1 : ℕ) : R)=(d:R)-1 := by rw [Nat.cast_sub (by omega : 1≤ d),Nat.cast_one]
    have finEq : (d:R)*w+(∑ j ∈ range d,(x (j+1)+Y (j+1)))-x 1+Y 1-(d:R)*Y d=0 := by
      rw [splitSum,midSum,dc,←yp,←yd] at top
      rw [Finset.sum_add_distrib]
      change _+_ -x 1+x (T+1)-(d:R)*x (T+d)=0
      linear_combination top
    obtain ⟨hw,hly⟩ := Ladder.ladder_zero r d hd w x Y (by linear_combination -eqL1 + eqY1)
      eqY1 (fun i lo hi => by linear_combination -(left i lo hi)+(right i lo hi)) right lEnd rEnd finEq
    refine ⟨hw,?_⟩
    have midZero:=middle_zero hd hm M w (x d) (Y 1) recurM (by simp [M]) mend' hw
      (hly d (by omega) (by omega)).1 (hly 1 (by omega) (by omega)).2
    intro i lo hi
    by_cases h:i≤ d
    · exact (hly i lo h).1
    by_cases h':i≤ T
    · have eq:=midZero (i-d) (by omega)
      simpa only [M,show d+(i-d)=i by omega] using eq
    · have eq:=(hly (i-T) (by omega) (by omega)).2
      simpa only [Y,show T+(i-T)=i by omega] using eq
  have pad_succ {N : ℕ} (v : Fin (N+1) → R) (j : Fin N) :
      pad v (j.val+1) = v j.succ := by
    have hj := j.isLt
    dsimp only [pad]
    rw [dif_pos (by omega)]
    rfl
  have pick_sum {N : ℕ} (v : Fin (N+1) → R) (i : ℕ) :
      (∑ j : Fin N, if j.val+1=i then v j.succ else 0) = pad v i := by
    by_cases hi : 1≤ i ∧ i≤ N
    · let t : Fin N := ⟨i-1,by omega⟩
      have h (j : Fin N) : j.val+1=i ↔ j=t := by
        have ht : t.val=i-1 := rfl
        rw [Fin.ext_iff]
        omega
      simp only [h,Finset.sum_ite_eq',Finset.mem_univ,if_true]
      dsimp only [pad]
      rw [dif_pos hi]
      congr 1
      apply Fin.ext
      change i-1+1=i
      omega
    · have h (j : Fin N) : j.val+1≠i := by have := j.isLt; omega
      simp [h,pad,hi]
  have dist_sum {N : ℕ} (v : Fin (N+1) → R) (i : Fin N) (k : ℕ) (hk : 0< k) (c : R) :
      (∑ j : Fin N, (if Nat.dist i.val j.val=k then c else 0)*v j.succ) =
      c*(pad v (i.val+1-k)+pad v (i.val+1+k)) := by
    have part (j : Fin N) :
        (if Nat.dist i.val j.val=k then c else 0)*v j.succ=
        c*((if j.val+1=i.val+1-k then v j.succ else 0)+(if j.val+1=i.val+1+k then v j.succ else 0)) := by
      have d : Nat.dist i.val j.val=k ↔ j.val+1=i.val+1-k ∨ j.val+1=i.val+1+k := by
        unfold Nat.dist
        omega
      by_cases hl : j.val+1=i.val+1-k
      · have hr : j.val+1≠i.val+1+k := by omega
        simp [d,hl,show i.val+1-k≠i.val+1+k by omega]
      · simp [d,hl]
    simp_rw [part]
    rw [←Finset.mul_sum,Finset.sum_add_distrib,pick_sum,pick_sum]
  have sum_pad {N : ℕ} (v : Fin (N+1) → R) :
      (∑ j : Fin N, v j.succ) = ∑ j ∈ range N, pad v (j+1) := by
    rw [←Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl (fun j _ => (pad_succ v j).symm)
  have weight_id {d : ℕ} (hd : 3≤ d) (j : ℕ) :
      borderCoefficient d j=(weight d (j+1) : R) := by
    unfold borderCoefficient weight
    split_ifs <;> first | rfl | omega
  have border_sum {d N : ℕ} (hd : 3≤ d) (hN : N=4*d-2) (v : Fin (N+1) → R) :
      (∑ j : Fin N,borderCoefficient d j.val*v j.succ)=
      (∑ j ∈ range N,pad v (j+1))-pad v 1+pad v (3*d-1)-(d:R)*pad v N := by
    have pointwise (j : Fin N) :
        borderCoefficient d j.val*v j.succ=
        v j.succ-(if j.val+1=1 then v j.succ else 0)+(if j.val+1=3*d-1 then v j.succ else 0)-
        (d:R)*(if j.val+1=N then v j.succ else 0) := by
      unfold borderCoefficient
      split_ifs <;> first | (exfalso; omega) | ring
    simp_rw [pointwise]
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,
      sum_pad,pick_sum,pick_sum,pick_sum]
  change ∀ j : Fin N, A 0 j.succ=borderCoefficient d j.val at h0s
  change ∀ i : Fin N, A i.succ 0=borderCoefficient d i.val at hs0
  have hd3 : 3≤ d := by omega
  have ht : v 0+(∑ j ∈ range N,pad v (j+1))-pad v 1+pad v (3*d-1)-(d:R)*pad v N=0 := by
    have e:=congrFun h 0
    change (∑ j : Fin (N+1),A 0 j*v j)=0 at e
    rw [Fin.sum_univ_succ,h00,one_mul] at e
    simp_rw [h0s] at e
    rw [border_sum hd3 hN] at e
    linear_combination e
  have ri (i : Fin N) :
      weight d (i.val+1)*v 0 - (pad v (i.val+1-1)+pad v (i.val+1+1)) -
      (pad v (i.val+1-(3*d-2))+pad v (i.val+1+(3*d-2))) +
      (pad v (i.val+1-(3*d-1))+pad v (i.val+1+(3*d-1))) +
      (d:R)*(pad v (i.val+1-(4*d-3))+pad v (i.val+1+(4*d-3)))=0 := by
    have e:=congrFun h i.succ
    change (∑ j : Fin (N+1), A i.succ j*v j)=0 at e
    rw [Fin.sum_univ_succ,hs0,weight_id hd3] at e
    simp_rw [hss,add_mul,sub_mul,neg_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      Finset.sum_neg_distrib] at e
    rw [dist_sum v i 1 (by decide),dist_sum v i (3*d-2) (by omega),
      dist_sum v i (3*d-1) (by omega),dist_sum v i (4*d-3) (by omega)] at e
    linear_combination e
  have hh:=raw_zero r d N hd hN (v 0) (pad v) (by simp [pad])
    (fun k hk => by simp [pad,show ¬k≤ N by omega]) ht (by
      intro i lo hi
      let j : Fin N := ⟨i-1,by omega⟩
      have ej : j.val+1=i := by change i-1+1=i; omega
      simpa only [ej] using ri j)
  funext j
  induction j using Fin.cases with
  | zero => exact hh.1
  | succ j =>
    have := hh.2 (j.val+1) (by omega) (by have := j.isLt; omega)
    change v j.succ = 0
    exact (pad_succ v j).symm.trans this
end OMA.S_oeis_a374242.Wider
end

namespace OMA.S_oeis_a374242.Wider
/-- An integral matrix with trivial kernel over every prime field has absolute determinant one. -/
theorem unit_of_prime_kernel {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hinj : ∀ (p : ℕ) [Fact p.Prime] (x : Fin n → ZMod p),
      (A.map (Int.castRingHom (ZMod p))).mulVec x = 0 → x=0) : A.det.natAbs=1 := by
  by_contra h
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
  let _ : Fact p.Prime := ⟨hp⟩
  have hi : (p : ℤ) ∣ A.det := Int.natAbs_dvd_natAbs.mp (by simpa using hd)
  have hz : (A.det : ZMod p)=0 := (CharP.intCast_eq_zero_iff (ZMod p) p A.det).mpr hi
  have hm : (A.map (Int.castRingHom (ZMod p))).det = 0 := by
    exact ((Int.castRingHom (ZMod p)).map_det A).symm.trans hz
  obtain ⟨x,hx,h0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hm
  exact hx (hinj p x h0)

/-- The first row and column take first differences and the interior takes second differences,
with the determinant preserved by the two triangular operations. -/
theorem exists_secondDifference (n : ℕ) (h : ℕ → ℤ) :
    ∃ B : Matrix (Fin (n+1)) (Fin (n+1)) ℤ,
      B.det = (Matrix.of (fun i j : Fin (n+1) => h (Nat.dist i.val j.val))).det ∧
      B 0 0 = h 0 ∧
      (∀ j : Fin n, B 0 j.succ = h (j.val+1)-h j.val) ∧
      (∀ i : Fin n, B i.succ 0 = h (i.val+1)-h i.val) ∧
      ∀ i j : Fin n, B i.succ j.succ = 2*h (Nat.dist i.val j.val) -
        h (Nat.dist (i.val+1) j.val) - h (Nat.dist i.val (j.val+1)) := by
  let D : Matrix (Fin (n+1)) (Fin (n+1)) ℤ := fun i =>
    Fin.cases (fun j => if j=0 then 1 else 0)
      (fun k j => (if j=k.succ then 1 else 0) - (if j=k.castSucc then 1 else 0)) i
  let A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ := Matrix.of fun i j => h (Nat.dist i.val j.val)
  have dz (j : Fin (n+1)) : D 0 j=(if j=0 then 1 else 0) := rfl
  have ds (i : Fin n) (j : Fin (n+1)) : D i.succ j =
      (if j=i.succ then 1 else 0)-(if j=i.castSucc then 1 else 0) := rfl
  have left0 (M : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (j : Fin (n+1)) : (D*M) 0 j=M 0 j := by
    simp [Matrix.mul_apply,dz,ite_mul]
  have left1 (M : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (i : Fin n) (j : Fin (n+1)) :
      (D*M) i.succ j=M i.succ j-M i.castSucc j := by
    simp [Matrix.mul_apply,ds,sub_mul,Finset.sum_sub_distrib,ite_mul]
  have right0 (M : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (i : Fin (n+1)) :
      (M*D.transpose) i 0=M i 0 := by
    simp [Matrix.mul_apply,Matrix.transpose_apply,dz,mul_ite]
  have right1 (M : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (i : Fin (n+1)) (j : Fin n) :
      (M*D.transpose) i j.succ=M i j.succ-M i j.castSucc := by
    simp [Matrix.mul_apply,Matrix.transpose_apply,ds,mul_sub,Finset.sum_sub_distrib,mul_ite]
  have diagD (i : Fin (n+1)) : D i i=1 := by
    induction i using Fin.cases with
    | zero => simp [dz]
    | succ i =>
      have ne : i.succ ≠ i.castSucc := by intro e; have := congrArg Fin.val e; simp at this
      simp [ds,ne]
  have detD : D.det=1 := by
    rw [Matrix.det_of_isLowerTriangular]
    · simp [diagD]
    · intro i j hij
      induction i using Fin.cases with
      | zero => simp only [dz]; split_ifs with eq <;> simp_all
      | succ i =>
        have e₁ : j ≠ i.succ := by intro e; subst j; exact lt_irrefl _ hij
        have e₂ : j ≠ i.castSucc := by intro e; subst j; have hh : i.val+1 < i.val := hij; omega
        simp [ds,e₁,e₂]
  refine ⟨D*A*D.transpose,?_,?_,?_,?_,?_⟩
  · simp [Matrix.det_mul,Matrix.det_transpose,detD,A]
  · simp [right0,left0,A,Nat.dist]
  · intro j
    simp [right1,left0,A,Nat.dist]
  · intro i
    simp [right0,left1,A,Nat.dist]
  · intro i j
    simp [right1,left1,A,Nat.dist_add_add_right]
    ring
end OMA.S_oeis_a374242.Wider

namespace OMA.S_oeis_a374242.Wider

/-- Integer border and interior double differences for the rotated tail, including the main diagonal. -/
theorem tail_coefficient_facts (d : ℕ) (hd : 3≤d) :
  let h : ℕ → ℤ := fun k =>
    if k=0 then 1 else if k+1=4*d-1 then ((4*d-1-d:ℕ):ℤ)
    else if 4*d-1-d ≤ k then ((k+1:ℕ):ℤ) else (k:ℤ)
  h 0=1 ∧ h 1=1 ∧
    (∀ k, k<4*d-2 → h (k+1)-h k =
      if k=0 then 0 else if k=3*d-2 then 2 else if k=4*d-3 then 1-(d:ℤ) else 1) ∧
    (∀ k, 0<k → k≤4*d-3 → 2*h k - h (k-1) - h (k+1) =
      -(if k=1 then 1 else 0) -(if k=3*d-2 then 1 else 0) +
      (if k=3*d-1 then 1 else 0) +(if k=4*d-3 then (d:ℤ) else 0)) ∧
    (∀ i j, i<4*d-2 → j<4*d-2 → let k := Nat.dist i j
      2*h k - h (Nat.dist (i+1) j) - h (Nat.dist i (j+1)) =
      -(if k=1 then 1 else 0) -(if k=3*d-2 then 1 else 0) +
      (if k=3*d-1 then 1 else 0) +(if k=4*d-3 then (d:ℤ) else 0)) := by
  intro h
  have hz : h 0=1 := by simp [h]
  have ho : h 1=1 := by dsimp [h]; split_ifs <;> omega
  have diff (k : ℕ) (hk : k<4*d-2) : h (k+1)-h k =
      if k=0 then 0 else if k=3*d-2 then 2 else if k=4*d-3 then 1-(d:ℤ) else 1 := by
    by_cases h0 : k=0
    · subst k
      simp [hz,ho]
    by_cases hT : k=3*d-2
    · subst k
      simp (disch := omega) [h]
      omega
    by_cases hN : k=4*d-3
    · subst k
      simp (disch := omega) [h]
      omega
    by_cases hlt : k<3*d-2
    · simp (disch := omega) [h,h0,hT,hN]
      split_ifs <;> omega
    · simp (disch := omega) [h,h0,hT,hN]
      split_ifs <;> omega
  have second (k : ℕ) (hk : 0<k) (hb : k≤4*d-3) : 2*h k - h (k-1) - h (k+1) =
      -(if k=1 then 1 else 0) -(if k=3*d-2 then 1 else 0) +
      (if k=3*d-1 then 1 else 0) +(if k=4*d-3 then (d:ℤ) else 0) := by
    have h₁ := diff (k-1) (show k-1<4*d-2 by omega)
    rw [show k-1+1=k by omega] at h₁
    have h₂ := diff k (show k<4*d-2 by omega)
    rw [show 2*h k - h (k-1) -
        h (k+1) =
      (h k-h (k-1))-
      (h (k+1)-h k) by ring,h₁,h₂]
    split_ifs <;> omega
  refine ⟨hz,ho,diff,second,?_⟩
  intro i j hi hj
  dsimp only
  by_cases he : i=j
  · subst j
    have h₁ : Nat.dist (i+1) i=1 := by unfold Nat.dist;omega
    have h₂ : Nat.dist i (i+1)=1 := by unfold Nat.dist;omega
    simp [h₁,h₂,hz,ho,show 0≠3*d-2 by omega,
      show 0≠3*d-1 by omega,show 0≠4*d-3 by omega]
  have hk : 0<Nat.dist i j := Nat.dist_pos_of_ne he
  have hb : Nat.dist i j ≤ 4*d-3 := by unfold Nat.dist;omega
  have cs := second _ hk hb
  by_cases hl : i<j
  · have a : Nat.dist (i+1) j=Nat.dist i j-1 := by unfold Nat.dist;omega
    have b : Nat.dist i (j+1)=Nat.dist i j+1 := by unfold Nat.dist;omega
    simpa only [a,b] using cs
  · have a : Nat.dist (i+1) j=Nat.dist i j+1 := by unfold Nat.dist;omega
    have b : Nat.dist i (j+1)=Nat.dist i j-1 := by unfold Nat.dist;omega
    rw [a,b,sub_right_comm]
    exact cs

end OMA.S_oeis_a374242.Wider

namespace OMA.S_oeis_a374242.Wider

/-- The rotated tail border and double differences commute with reduction to any coefficient ring. -/
theorem tail_coefficient_cast_facts {R : Type*} [CommRing R] (d : ℕ) (hd : 3≤d) :
  let h : ℕ → ℤ := fun k =>
    if k=0 then 1 else if k+1=4*d-1 then ((4*d-1-d:ℕ):ℤ)
    else if 4*d-1-d ≤ k then ((k+1:ℕ):ℤ) else (k:ℤ)
  let f : ℕ → R := fun k => (h k:R)
  f 0=1 ∧ f 1=1 ∧
    (∀ k, k<4*d-2 → f (k+1)-f k =
      if k=0 then 0 else if k=3*d-2 then 2 else if k=4*d-3 then 1-(d:R) else 1) ∧
    (∀ k, 0<k → k≤4*d-3 → 2*f k - f (k-1) - f (k+1) =
      -(if k=1 then 1 else 0) -(if k=3*d-2 then 1 else 0) +
      (if k=3*d-1 then 1 else 0) +(if k=4*d-3 then (d:R) else 0)) ∧
    (∀ i j, i<4*d-2 → j<4*d-2 → let k := Nat.dist i j
      2*f k - f (Nat.dist (i+1) j) - f (Nat.dist i (j+1)) =
      -(if k=1 then 1 else 0) -(if k=3*d-2 then 1 else 0) +
      (if k=3*d-1 then 1 else 0) +(if k=4*d-3 then (d:R) else 0)) := by
  intro h f
  have facts :
      h 0=1 ∧ h 1=1 ∧
        (∀ k, k<4*d-2 → h (k+1)-h k =
          if k=0 then 0 else if k=3*d-2 then 2 else if k=4*d-3 then 1-(d:ℤ) else 1) ∧
        (∀ k, 0<k → k≤4*d-3 → 2*h k - h (k-1) - h (k+1) =
          -(if k=1 then 1 else 0) -(if k=3*d-2 then 1 else 0) +
          (if k=3*d-1 then 1 else 0) +(if k=4*d-3 then (d:ℤ) else 0)) ∧
        (∀ i j, i<4*d-2 → j<4*d-2 → let k := Nat.dist i j
          2*h k - h (Nat.dist (i+1) j) - h (Nat.dist i (j+1)) =
          -(if k=1 then 1 else 0) -(if k=3*d-2 then 1 else 0) +
          (if k=3*d-1 then 1 else 0) +(if k=4*d-3 then (d:ℤ) else 0)) := tail_coefficient_facts d hd
  obtain ⟨hz,ho,hf,hs,hc⟩ := facts
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [f,Int.cast_one] using congrArg (fun z : ℤ => (z:R)) hz
  · simpa only [f,Int.cast_one] using congrArg (fun z : ℤ => (z:R)) ho
  · intro k hk
    simpa only [f,Int.cast_sub,Int.cast_ite,Int.cast_zero,Int.cast_one,Int.cast_ofNat,Int.cast_natCast]
      using congrArg (fun z : ℤ => (z:R)) (hf k hk)
  · intro k hk hb
    simpa only [f,Int.cast_mul,Int.cast_sub,Int.cast_neg,Int.cast_add,Int.cast_ite,Int.cast_zero,
      Int.cast_one,Int.cast_ofNat,Int.cast_natCast] using congrArg (fun z : ℤ => (z:R)) (hs k hk hb)
  · intro i j hi hj
    simpa only [f,Int.cast_mul,Int.cast_sub,Int.cast_neg,Int.cast_add,Int.cast_ite,Int.cast_zero,
      Int.cast_one,Int.cast_ofNat,Int.cast_natCast] using congrArg (fun z : ℤ => (z:R)) (hc i j hi hj)

end OMA.S_oeis_a374242.Wider

namespace OMA.S_oeis_a374242.Wider

/-- A unit determinant with the displayed rotated height yields an admissible witness. -/
private theorem rotated_witness (n d : ℕ) (hd : 0<d) (hn : d<n) (h : ℕ → ℤ)
    (hh : ∀ k, h k = if k=0 then 1 else if k+1=n then ((n-d : ℕ):ℤ)
      else if n-d≤k then ((k+1 : ℕ):ℤ) else (k:ℤ))
    (hu : (Matrix.of (fun i j : Fin n => h (Nat.dist i.val j.val))).det.natAbs=1) :
    ∃ σ : Equiv.Perm (Fin (n-1)), (toep (n:=n) σ).det.natAbs=1 := by
  let tailHeight (n d k : ℕ) : ℤ :=
    if k = 0 then 1 else if k+1 = n then ((n-d : ℕ) : ℤ)
    else if n-d ≤ k then ((k+1 : ℕ) : ℤ) else (k : ℤ)

  let tailMatrix (n d : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun i j => tailHeight n d (Nat.dist i.val j.val)

  let tailPerm (n d : ℕ) : Equiv.Perm (Fin (n-1)) :=
    if hd : 0 < d ∧ d < n then
      let lo := n-d-1
      let f := fun j : ℕ => if j < lo then j else if j+1 < n-1 then j+1 else lo
      let g := fun j : ℕ => if j < lo then j else if j = lo then n-2 else j-1
      {
        toFun := fun j => ⟨f j, by dsimp [f,lo]; split_ifs <;> omega⟩
        invFun := fun j => ⟨g j, by dsimp [g,lo]; split_ifs <;> omega⟩
        left_inv := by
          intro j
          apply Fin.ext
          change g (f j) = j.val
          dsimp [g,f,lo]
          split_ifs <;> omega
        right_inv := by
          intro j
          apply Fin.ext
          change f (g j) = j.val
          dsimp [g,f,lo]
          split_ifs <;> omega
      }
    else Equiv.refl _

  have toep_tailPerm (n d : ℕ) (hd : 0 < d) (hn : d < n) :
      toep (n:=n) (tailPerm n d) = tailMatrix n d := by
    ext i j
    have hdist : Int.natAbs ((i.val : ℤ)-j.val) = Nat.dist i.val j.val := by
      rcases le_total i.val j.val with hij|hji
      · rw [Int.natAbs_natCast_sub_natCast_of_le hij,Nat.dist_eq_sub_of_le hij]
      · rw [Int.natAbs_natCast_sub_natCast_of_ge hji,Nat.dist_eq_sub_of_le_right hji]
    have hb : Nat.dist i.val j.val < n := by
      unfold Nat.dist
      omega
    simp only [toep,tailMatrix,Matrix.of_apply,hdist,tailHeight]
    by_cases hz : Nat.dist i.val j.val = 0
    · simp [hz]
    have hf : Nat.dist i.val j.val - 1 < n-1 := by omega
    simp only [hz,↓reduceIte,hf,↓reduceDIte,tailPerm,dif_pos (And.intro hd hn)]
    generalize hdx : Nat.dist i.val j.val = k at *
    change ((if k-1 < n-d-1 then k-1 else if k-1+1 < n-1 then k-1+1 else n-d-1 : ℕ) : ℤ)+1 =
      if k+1=n then ((n-d : ℕ) : ℤ) else if n-d≤k then ((k+1 : ℕ) : ℤ) else (k : ℤ)
    split_ifs <;> push_cast <;> omega

  have he : h = tailHeight n d := funext hh
  rw [he] at hu
  exact ⟨tailPerm n d, by rw [toep_tailPerm n d hd hn]; exact hu⟩

/-- Rotating the final 6r+3 off-diagonals gives a unit determinant in every dimension 24r+11. -/
theorem rotated_class_unit (r : ℕ) :
    ∃ σ : Equiv.Perm (Fin ((24*r+11)-1)), (toep (n:=24*r+11) σ).det.natAbs=1 := by
  let d := 6*r+3
  let N := 4*d-2
  have hd : d=6*r+3 := rfl
  have hN : N=4*d-2 := rfl
  have hd3 : 3≤d := by omega
  have size : 24*r+11=N+1 := by omega
  have nEq : N+1=4*d-1 := by omega
  let h : ℕ → ℤ := fun k =>
    if k=0 then 1 else if k+1=4*d-1 then ((4*d-1-d:ℕ):ℤ)
    else if 4*d-1-d≤k then ((k+1:ℕ):ℤ) else (k:ℤ)
  rw [size]
  apply rotated_witness (N+1) d (by omega) (by omega) h (by intro k; rw [nEq])
  obtain ⟨B,hdet,h00,h0j,hi0,hij⟩ := exists_secondDifference N h
  rw [←hdet]
  apply unit_of_prime_kernel
  intro p hp v hv
  obtain ⟨cz,_,cf,_,cc⟩ := tail_coefficient_cast_facts (R:=ZMod p) d hd3
  apply bordered_kernel_zero r d N hd hN (B.map (Int.castRingHom (ZMod p))) ?_ ?_ ?_ ?_ v hv
  · change (B 0 0 : ZMod p) = 1
    rw [h00]
    exact cz
  · intro j
    change (B 0 j.succ : ZMod p) = _
    rw [h0j,Int.cast_sub]
    exact cf j.val (by omega)
  · intro i
    change (B i.succ 0 : ZMod p) = _
    rw [hi0,Int.cast_sub]
    exact cf i.val (by omega)
  · intro i j
    change (B i.succ j.succ : ZMod p) = _
    rw [hij]
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
    exact cc i.val j.val (by omega) (by omega)

end OMA.S_oeis_a374242.Wider

namespace OMA.R_oeis_a374242_R1

private theorem paired_det {p z : Type} [Fintype p] [DecidableEq p] [Fintype z] [DecidableEq z]
    (C D : Matrix p p ℤ) (V : Matrix p z ℤ) (W : Matrix z p ℤ) :
    let M := fromBlocks C (fun i => Sum.elim (D i) (V i))
      (fun i j => Sum.elim (fun u => D u j) (fun u => W u j) i)
      (fromBlocks C V W 1)
    2 ∣ M.det → 4 ∣ M.det := by
  intro M hm
  let S : Matrix (p ⊕ (p ⊕ z)) (p ⊕ (p ⊕ z)) ℤ := fromBlocks 1
    (fun i => Sum.elim ((1:Matrix p p ℤ) i) (fun _=>0)) 0 1
  let Q := fromBlocks (C+D) V (W+W) (1:Matrix z z ℤ)
  let L := fromBlocks (C-D) (0:Matrix p (p⊕z) ℤ)
      (fun i j => Sum.elim (fun u => D u j) (fun u => W u j) i) Q
  have idS : S.det=1 := by
    change (fromBlocks (1:Matrix p p ℤ) _ 0 (1:Matrix (p ⊕ z) (p ⊕ z) ℤ)).det=1
    exact (Matrix.det_fromBlocks_zero₂₁ (1:Matrix p p ℤ) _ (1:Matrix (p ⊕ z) (p ⊕ z) ℤ)).trans (by simp)
  have eq : M*S = S*L := by
    ext (i|i|i) (j|j|j) <;>
      simp [M,S,L,Q, Matrix.fromBlocks, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply,
        ite_mul, mul_ite, Finset.sum_ite_eq', Finset.sum_ite_eq]
    abel
  have prod : M.det=(C-D).det*Q.det := by
    have h := congrArg Matrix.det eq
    rw [Matrix.det_mul,Matrix.det_mul,idS,mul_one,one_mul] at h
    exact h.trans (Matrix.det_fromBlocks_zero₁₂ (C-D) _ Q)
  have eq₂ : ((C-D).det : ZMod 2) = (Q.det : ZMod 2) := by
    rw [Int.cast_det,Int.cast_det]
    have hmat : Q.map (fun x => (x:ZMod 2)) =
        fromBlocks ((C-D).map (fun x => (x:ZMod 2))) (V.map (fun x => (x:ZMod 2)))
          0 (1 : Matrix z z (ZMod 2)) := by
      ext (i|i) (j|j) <;> simp [Q, Matrix.fromBlocks, Matrix.one_apply, ZModModule.sub_eq_add,
        ZModModule.add_self, apply_ite]
    rw [hmat,det_fromBlocks_zero₂₁,Matrix.det_one,mul_one]
  have hp : (M.det : ZMod 2)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 hm
  rw [prod,Int.cast_mul] at hp
  have hx : ((C-D).det : ZMod 2)=0 := by
    rw [← eq₂] at hp
    exact (show ∀ x : ZMod 2, x*x=0 → x=0 by decide) _ hp
  obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 hx
  obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (eq₂ ▸ hx : (Q.det:ZMod 2)=0)
  exact ⟨u*v, by rw [prod,hu,hv]; ring⟩


/-- Reversal pairs the Toeplitz coordinates; only the middle coordinate can be fixed. -/
private theorem four_of_even {n : ℕ} (σ : Equiv.Perm (Fin (n-1))) :
    2 ∣ (toep (n:=n) σ).det → 4 ∣ (toep (n:=n) σ).det := by
  let m := n/2
  let t := n%2
  have ht : t≤1 := by dsimp [t]; omega
  have hn : n=2*m+t := by dsimp [m,t]; omega
  let l (i : Fin m) : Fin n := ⟨i.val, by omega⟩
  let r (i : Fin m) : Fin n := ⟨n-1-i.val, by have := i.isLt; omega⟩
  let z (i : Fin t) : Fin n := ⟨m+i.val, by have := i.isLt; omega⟩
  let f : (Fin m ⊕ (Fin m ⊕ Fin t)) → Fin n := Sum.elim l (Sum.elim r z)
  have ir : Function.Injective f := by
    intro i j
    rcases i with i | (i|i) <;> rcases j with j | (j|j) <;>
      simp only [f,Sum.elim_inl,Sum.elim_inr,Fin.ext_iff,l,r,z,
        Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] <;>
      have hi := i.isLt <;> have hj := j.isLt <;> omega
  have sur : Function.Surjective f := by
    intro j
    by_cases hj : j.val < m
    · exact ⟨.inl ⟨j.val,hj⟩,Fin.ext rfl⟩
    by_cases hr : n-1-j.val < m
    · refine ⟨.inr (.inl ⟨n-1-j.val,hr⟩),Fin.ext ?_⟩
      change n-1-(n-1-j.val)=j.val
      have := j.isLt
      omega
    · refine ⟨.inr (.inr ⟨j.val-m,by have := j.isLt; omega⟩),Fin.ext ?_⟩
      change m+(j.val-m)=j.val
      omega
  let e := Equiv.ofBijective f ⟨ir,sur⟩
  let A := toep (n:=n) σ
  have same {i j u v : Fin n}
      (h : i.val+u.val=j.val+v.val ∨ i.val+v.val=j.val+u.val) : A i j=A u v := by
    have hd : ((i.val:ℤ)-j.val).natAbs = ((u.val:ℤ)-v.val).natAbs := by
      rcases h with h|h
      · rw [show (i.val:ℤ)-j.val = -((u.val:ℤ)-v.val) by omega,Int.natAbs_neg]
      · rw [show (i.val:ℤ)-j.val = (u.val:ℤ)-v.val by omega]
    simp only [A,toep,Matrix.of_apply,hd]
  let C : Matrix (Fin m) (Fin m) ℤ := fun i j => A (l i) (l j)
  let D : Matrix (Fin m) (Fin m) ℤ := fun i j => A (l i) (r j)
  let V : Matrix (Fin m) (Fin t) ℤ := fun i j => A (l i) (z j)
  let W : Matrix (Fin t) (Fin m) ℤ := fun i j => A (z i) (l j)
  let M := fromBlocks C (fun i => Sum.elim (D i) (V i))
    (fun i j => Sum.elim (fun u => D u j) (fun u => W u j) i)
    (fromBlocks C V W 1)
  have phys : A.submatrix e e=M := by
    ext (i|i|i) (j|j|j)
    all_goals try rfl
    case inr.inl.inl =>
      change A (r i) (l j)=A (l i) (r j)
      apply same; left; dsimp [l,r]; have := i.isLt; have := j.isLt; omega
    case inr.inl.inr.inl =>
      change A (r i) (r j)=A (l i) (l j)
      apply same; left; dsimp [l,r]; have := i.isLt; have := j.isLt; omega
    case inr.inl.inr.inr =>
      change A (r i) (z j)=A (l i) (z j)
      apply same; left; dsimp [l,r,z]; have := i.isLt; have := j.isLt; omega
    case inr.inr.inr.inl =>
      change A (z i) (r j)=A (z i) (l j)
      apply same; left; dsimp [l,r,z]; have := i.isLt; have := j.isLt; omega
    case inr.inr.inr.inr =>
      have h : i=j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
      subst j
      change A (z i) (z i) = (1:Matrix (Fin t) (Fin t) ℤ) i i
      simp [A,toep]
  have hdet : A.det=M.det := (Matrix.det_submatrix_equiv_self e A).symm.trans (congrArg Matrix.det phys)
  change 2 ∣ A.det → 4 ∣ A.det
  rw [hdet]
  exact paired_det C D V W

private theorem identity_unimodular (k : ℕ) (hk : 0 < k) :
    (toep (n:=4*k) (Equiv.refl _)).det.natAbs = 1 := by
  let entry (i j : ℕ) : ℤ :=
    if i = j then 1 else if i < j then (j : ℤ) - i else (i : ℤ) - j
  let row (n : ℕ) (f : ℕ → ℤ) (i : ℕ) : ℤ :=
    ∑ j ∈ range n, entry i j * f j
  have entry_diff₂ (i j : ℕ) :
      entry (i+2) j - 2 * entry (i+1) j + entry i j =
        (if j=i then 1 else 0) + (if j=i+2 then 1 else 0) := by
    unfold entry
    split_ifs <;> omega
  have row_diff₂ (n i : ℕ) (hi : i+2<n) (f : ℕ → ℤ) :
      row n f (i+2) - 2*row n f (i+1) + row n f i = f i + f (i+2) := by
    unfold row
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    calc
      _ = ∑ j ∈ range n, ((if j=i then f j else 0) + (if j=i+2 then f j else 0)) := by
        apply Finset.sum_congr rfl
        intro j _
        have h := congrArg (· * f j) (entry_diff₂ i j)
        split_ifs at h ⊢ <;> linear_combination h
      _ = _ := by simp [Finset.sum_add_distrib, (show i<n by omega), hi]
  let b (i : ℕ) : ℤ :=
    if i%4=1 then 1 else if i%4=3 then -1 else 0
  let h (i : ℕ) : ℤ :=
    if i%4=1 ∨ i%4=2 then -1 else 1
  have b_step (i : ℕ) : b i + b (i+2) = 0 := by
    unfold b
    split_ifs <;> omega
  have h_step (i : ℕ) : h i + h (i+2) = 0 := by
    unfold h
    split_ifs <;> omega
  have sums (k : ℕ) : (∑ i ∈ range (4*k), b i) = 0 ∧
      (∑ i ∈ range (4*k), h i) = 0 ∧ (∑ i ∈ range (4*k), (i : ℤ)*h i) = 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨hb,hh,hw⟩ := ih
      simp only [Nat.mul_succ, Finset.sum_range_succ, hb, hh, hw]
      simp [b, h, Nat.add_mod]
      omega
  have row_zero (n : ℕ) (hn : 0<n) (f : ℕ → ℤ) :
      row n f 0 = f 0 + ∑ j ∈ range n, (j:ℤ)*f j := by
    unfold row
    calc
      _ = ∑ j ∈ range n, ((if j=0 then f 0 else 0) + (j:ℤ)*f j) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j=0
        · subst j; simp [entry]
        · simp [entry, hj, Ne.symm hj, Nat.pos_of_ne_zero hj]
      _ = _ := by simp [Finset.sum_add_distrib,hn]
  have row_diff₁ (n : ℕ) (hn : 1<n) (f : ℕ → ℤ) :
      row n f 1 - row n f 0 = f 0 + f 1 - ∑ j ∈ range n, f j := by
    unfold row
    rw [← Finset.sum_sub_distrib]
    calc
      _ = ∑ j ∈ range n, ((if j=0 then f 0 else 0) + (if j=1 then f 1 else 0) - f j) := by
        apply Finset.sum_congr rfl
        intro j _
        rcases j with _ | _ | j
        · simp [entry]
        · simp [entry]
        · simp [entry]; ring
      _ = _ := by simp [Finset.sum_sub_distrib,Finset.sum_add_distrib,hn, (show 0<n by omega)]
  let particular (y : ℕ → ℤ) : ℕ → ℤ := Nat.twoStepInduction (motive := fun _ => ℤ) 0 0 (fun i u _ => y (i+2) - 2*y (i+1) + y i - u)
  have particular_step (y : ℕ → ℤ) (i : ℕ) : particular y (i+2) = y (i+2) - 2*y (i+1) + y i - particular y i := by simp only [particular, Nat.twoStepInduction]
  have row_linear (n i : ℕ) (t u : ℤ) (x : ℕ → ℤ) :
      row n (fun j => x j + t*b j + u*h j) i =
         row n x i + t*row n b i + u*row n h i := by
    unfold row
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intros
    ring
  have interpolate (k : ℕ) (hk : 0<k) (y : ℕ→ℤ) :
      ∃ x : ℕ→ℤ, ∀ i < 4*k, row (4*k) x i = y i := by
    let n := 4*k
    have hn : 1<n := by dsimp [n]; omega
    let t := y 1-y 0-(row n (particular y) 1-row n (particular y) 0)
    let u := y 0-row n (particular y) 0-t*row n b 0
    let x := fun j => particular y j+t*b j+u*h j
    have hs := sums k
    have H0 : row n h 0 = 1 := by
      rw [row_zero _ (by omega), show (∑ i ∈ range n, (i:ℤ)*h i)=0 from hs.2.2]
      rfl
    have Hd : row n h 1-row n h 0=0 := by
      rw [row_diff₁ _ hn, show (∑ i ∈ range n, h i)=0 from hs.2.1]
      rfl
    have Bd : row n b 1-row n b 0=1 := by
      rw [row_diff₁ _ hn, show (∑ i ∈ range n, b i)=0 from hs.1]
      rfl
    have hx0 : row n x 0 = y 0 := by
      dsimp only [x]
      rw [row_linear,H0]
      dsimp only [u]
      ring
    have hx1 : row n x 1 = y 1 := by
      dsimp only [x]
      rw [row_linear, (show row n h 1=1 from by omega),
          (show row n b 1=row n b 0+1 from by omega)]
      dsimp only [u,t]
      ring
    refine ⟨x, ?_⟩
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      rcases i with _ | _ | i
      · exact hx0
      · exact hx1
      · have d := row_diff₂ n i hi x
        have bi := b_step i
        have hhi := h_step i
        have e0 := ih i (by omega) (by omega)
        have e1 := ih (i+1) (by omega) (by omega)
        dsimp only [x] at d
        rw [particular_step] at d
        change row n x (i+2) - 2*row n x (i+1) + row n x i = _ at d
        change row n x i = _ at e0
        change row n x (i+1) = _ at e1
        change row n x (i+2) = _
        linear_combination d - e0 + 2*e1 + t*bi + u*hhi
  have entry_refl {n : ℕ} (i j : Fin n) :
      toep (Equiv.refl (Fin (n-1))) i j = entry i j := by
    change (if _ then _ else if _ : _ then _ else _) = _
    simp only [Equiv.refl_apply]
    unfold entry
    have hi := i.isLt
    have hj := j.isLt
    have habs := Int.natCast_natAbs ((i.val:ℤ)-j.val)
    by_cases h : 0 ≤ (i.val:ℤ)-j.val
    · rw [abs_of_nonneg h] at habs
      split_ifs <;> try omega
      rw [Nat.cast_sub (by omega : 1 ≤ ((i.val:ℤ)-j.val).natAbs), Nat.cast_one, habs]
      ring
    · rw [abs_of_neg (by omega : (i.val:ℤ)-j.val < 0)] at habs
      split_ifs <;> try omega
      rw [Nat.cast_sub (by omega : 1 ≤ ((i.val:ℤ)-j.val).natAbs), Nat.cast_one, habs]
      ring
  classical
  let M := toep (n:=4*k) (Equiv.refl _)
  have cols (j : Fin (4*k)) := interpolate k hk (fun i => if i=j.val then 1 else 0)
  choose col hcol using cols
  let N : Matrix (Fin (4*k)) (Fin (4*k)) ℤ := Matrix.of fun i j => col j i
  have inv : M*N = 1 := by
    ext i j
    change (∑ v : Fin (4*k), M i v * col j v) = _
    change (∑ v : Fin (4*k), toep (Equiv.refl _) i v * col j v) = _
    simp_rw [entry_refl]
    rw [Fin.sum_univ_eq_sum_range (fun v => entry i.val v * col j v)]
    rw [Matrix.one_apply]
    have hc := hcol j i.val i.isLt
    simpa only [row, Fin.ext_iff] using hc
  have unit : IsUnit M.det := IsUnit.of_mul_eq_one N.det (by rw [← Matrix.det_mul, inv, Matrix.det_one])
  exact Int.isUnit_iff_natAbs_eq.mp unit


open scoped Matrix

private theorem bordered {p : Type} [Fintype p] [DecidableEq p] (A : Matrix p p ℤ)
    (B : Matrix p (Fin 2) ℤ) (x : p → ℤ) (ha : A.det.natAbs=1)
    (hs : A.transpose=A) (hx : A.mulVec x=fun i=>B i 0)
    (h0 : (fun i=>B i 0) ⬝ᵥ x=1) (h1 : (fun i=>B i 1) ⬝ᵥ x= -2) :
    (fromBlocks A B B.transpose (Matrix.of fun (_ _ : Fin 2) => (1:ℤ))).det.natAbs=9 := by
  let _ : Invertible A := A.invertibleOfIsUnitDet (Int.isUnit_iff_natAbs_eq.mpr ha)
  have hi : ⅟A = A⁻¹ := rfl
  have hiT : (⅟A).transpose = ⅟A := by rw [hi,Matrix.transpose_nonsing_inv,hs]
  let P := B.transpose*⅟A*B
  have symm : P.transpose=P := by simp only [P,Matrix.transpose_mul,Matrix.transpose_transpose,hiT,Matrix.mul_assoc]
  have hcol (i : p) : (⅟A*B) i 0 = x i := by
    change (⅟A).mulVec (fun j=>B j 0) i = x i
    rw [← hx, Matrix.mulVec_mulVec, invOf_mul_self,Matrix.one_mulVec]
  have hp (j : Fin 2) : P j 0 = (fun i=>B i j) ⬝ᵥ x := by
    simp only [P,Matrix.mul_assoc,Matrix.mul_apply, Matrix.transpose_apply, ← hcol, dotProduct]
  have p0 : P 0 0=1 := (hp 0).trans h0
  have p1 : P 1 0= -2 := (hp 1).trans h1
  have p2 : P 0 1= -2 := by
    have e := congrArg (fun T : Matrix (Fin 2) (Fin 2) ℤ=>T 1 0) symm
    exact e.trans p1
  have hd := Matrix.det_fromBlocks₁₁ A B B.transpose (Matrix.of fun (_ _ : Fin 2) => (1:ℤ))
  rw [hd,Int.natAbs_mul,ha,one_mul]
  change (Matrix.det ((Matrix.of fun (_ _ : Fin 2) => (1:ℤ)) - P)).natAbs=9
  rw [Matrix.det_fin_two]
  simp [Matrix.sub_apply,p0,p1,p2]

private theorem sw_bound (k : ℕ) (hk : 0<k) :
    ∃ σ : Equiv.Perm (Fin (4*k+2-1)), (toep (n:=4*k+2) σ).det.natAbs=9 := by
  let N := 4*k
  have hN : 4 ≤ N := by dsimp [N]; omega
  let f (i j : ℕ) : ℤ := if i=j then 1 else if i<j then (j:ℤ)-i else (i:ℤ)-j
  let b (j : ℕ) : ℤ := if j%4=1 then 1 else if j%4=3 then -1 else 0
  have conv (q i : ℕ) : ∑ j ∈ range (4*q), f i j*b j =
      if i<4*q then (i:ℤ)-2*q else 2*q := by
    induction q with
    | zero => simp
    | succ q ih =>
      simp only [Nat.mul_succ,Finset.sum_range_succ,ih]
      simp [b,Nat.add_mod]
      unfold f
      split_ifs <;> omega
  have bsums (q : ℕ) : (∑ j ∈ range (4*q), b j) = 0 ∧
      (∑ j ∈ range (4*q), (j:ℤ)*b j) = -2*q := by
    induction q with
    | zero => simp
    | succ q ih =>
      simp only [Nat.mul_succ,Finset.sum_range_succ,ih.1,ih.2]
      simp [b,Nat.add_mod]
      omega
  let A := toep (n:=N) (Equiv.refl _)
  have dist {n : ℕ} (i j : Fin n) :
      toep (n:=n) (Equiv.refl _) i j = f i j := by
    change (if _ then _ else if _ : _ then _ else _) = _
    simp only [Equiv.refl_apply]
    unfold f
    have hi := i.isLt
    have hj := j.isLt
    have habs := Int.natCast_natAbs ((i.val:ℤ)-j.val)
    by_cases h : 0 ≤ (i.val:ℤ)-j.val
    · rw [abs_of_nonneg h] at habs
      split_ifs <;> try omega
      rw [Nat.cast_sub (by omega : 1 ≤ ((i.val:ℤ)-j.val).natAbs), Nat.cast_one, habs]
      ring
    · rw [abs_of_neg (by omega : (i.val:ℤ)-j.val < 0)] at habs
      split_ifs <;> try omega
      rw [Nat.cast_sub (by omega : 1 ≤ ((i.val:ℤ)-j.val).natAbs), Nat.cast_one, habs]
      ring
  let top : Fin (N+2-1) := ⟨N,by omega⟩
  let pen : Fin (N+2-1) := ⟨N-1,by omega⟩
  let σ := Equiv.swap pen top
  let g (d : ℕ) : ℤ := if d=0 then 1 else if d=N then N+1 else if d=N+1 then N else d
  have coeff (d : ℕ) (hd : d<N+2) :
      (if d=0 then 1 else if h : d-1<N+2-1 then ((σ ⟨d-1,h⟩).val+1 : ℤ) else 0)=g d := by
    dsimp [σ,Equiv.swap_apply_def,Fin.ext_iff,g,pen,top]
    split_ifs <;> try omega
    all_goals try simp only [Fin.mk.injEq] at *
    all_goals try omega
  have val (i j : Fin (N+2)) : toep σ i j = g (if i.val<j.val then j.val-i.val else i.val-j.val) := by
    have habs : ((i.val:ℤ)-j.val).natAbs = (if i.val<j.val then j.val-i.val else i.val-j.val) := by
      have h := Int.natCast_natAbs ((i.val:ℤ)-j.val)
      split_ifs with hij
      · rw [abs_of_neg (by omega)] at h; omega
      · rw [abs_of_nonneg (by omega)] at h; omega
    change (if _ then _ else if h : _ then _ else _) = _
    rw [habs]
    exact coeff _ (by split_ifs <;> have := i.isLt <;> have := j.isLt <;> omega)
  let u (i : ℕ) : ℤ := (N:ℤ)-i+(if i=0 then 1 else 0)
  let v (i : ℕ) : ℤ := (N:ℤ)+1-i-(if i=0 then 1 else 0)+(if i=1 then 1 else 0)
  let B : Matrix (Fin N) (Fin 2) ℤ := Matrix.of fun i j => if j=0 then u i else v i
  let Z : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun _ _ => 1
  let M := toep (n:=N+2) σ
  have blk : M.submatrix finSumFinEquiv finSumFinEquiv=Matrix.fromBlocks A B B.transpose Z := by
    ext (i|i) (j|j)
    · change M (Fin.castAdd 2 i) (Fin.castAdd 2 j) = A i j
      rw [show M = toep σ from rfl,val, show A i j = f i j from dist i j]
      simp only [Fin.val_castAdd]
      dsimp [f,g]
      have := i.isLt; have := j.isLt
      split_ifs <;> omega
    · change M (Fin.castAdd 2 i) (Fin.natAdd N j) = B i j
      rw [show M = toep σ from rfl,val]
      fin_cases j <;> simp [B,g,u,v] <;> have hi := i.isLt <;> split_ifs <;> omega
    · change M (Fin.natAdd N i) (Fin.castAdd 2 j) = B j i
      rw [show M = toep σ from rfl,val]
      fin_cases i <;> simp [B,g,u,v] <;> have hj := j.isLt <;> split_ifs <;> omega
    · change M (Fin.natAdd N i) (Fin.natAdd N j)=1
      rw [show M = toep σ from rfl,val]
      fin_cases i <;> fin_cases j <;> simp [g] <;> split_ifs <;> omega
  let x (j : ℕ) : ℤ := (if j=0 then 1 else 0) - 2*b j
  have muls (w : ℕ → ℤ) : (∑ j ∈ range N, w j*x j) = w 0 - 2*(∑ j ∈ range N,w j*b j) := by
    dsimp [x]
    simp only [mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
    congr 1
    · simp [mul_ite, show 0<N by omega]
    · apply Finset.sum_congr rfl; intros; ring
  have scalar (w : ℕ→ℤ) : (fun i : Fin N => w i) ⬝ᵥ (fun i => x i) =
      w 0 - 2*(∑ i ∈ range N, w i*b i) := by
    exact (Fin.sum_univ_eq_sum_range (fun j=>w j*x j) N).trans (muls w)
  have ax : A.mulVec (fun j=>x j) = fun i=>B i 0 := by
    funext i
    change (∑ j : Fin N, A i j*x j) = B i 0
    simp_rw [show ∀ j : Fin N, A i j=f i j from fun j=>dist i j]
    rw [Fin.sum_univ_eq_sum_range (fun j=>f i j*x j),muls]
    have c := conv k i
    rw [if_pos i.isLt] at c
    rw [show (∑ j ∈ range N, f i j*b j) = _ from c]
    simp [f,B,u]
    dsimp [N]
    split_ifs <;> omega
  have hu : (∑ j ∈ range N,u j*b j)=2*k := by
    dsimp [u]
    simp only [add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
    simp [show (∑ j ∈ range N,b j)=0 from (bsums k).1,
      show (∑ j ∈ range N,(j:ℤ)*b j)= -2*k from (bsums k).2,ite_mul,
      show 0<N by omega]
    rfl
  have hv : (∑ j ∈ range N,v j*b j)=2*k+1 := by
    dsimp [v]
    simp only [add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
    simp [show (∑ j ∈ range N,b j)=0 from (bsums k).1,
      show (∑ j ∈ range N,(j:ℤ)*b j)= -2*k from (bsums k).2,ite_mul,
      show 0<N by omega,show 1<N by omega]
    rfl
  have h0 : (fun i=>B i 0) ⬝ᵥ (fun i=>x i)=1 := by
    change (fun i : Fin N=>u i) ⬝ᵥ (fun i =>x i)=1
    rw [scalar u,hu]
    simp [u,N]; ring
  have h1 : (fun i=>B i 1) ⬝ᵥ (fun i=>x i)= -2 := by
    change (fun i : Fin N=>v i) ⬝ᵥ (fun i =>x i)= -2
    rw [scalar v,hv]
    simp [v,N]; ring
  have symm : A.transpose=A := by
    ext i j
    change toep (Equiv.refl _) j i=toep (Equiv.refl _) i j
    rw [dist,dist]
    dsimp [f]
    split_ifs <;> omega
  refine ⟨σ,?_⟩
  change M.det.natAbs=9
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv M,blk]
  exact bordered A B (fun j=>x j) (identity_unimodular k hk) symm ax h0 h1

/-- An integral right inverse certifies the three-cycle witness without enumerating permutations. -/
private theorem fifteen_unimodular : ∃ σ : Equiv.Perm (Fin (15-1)),
    (toep (n:=15) σ).det.natAbs=1 := by
  let σ : Equiv.Perm (Fin (15-1)) :=
    (Equiv.swap 11 12).trans (Equiv.swap 11 13)
  let N : Matrix (Fin 15) (Fin 15) ℤ := Matrix.of ![
    ![1,-4,-2,10,1,-10,-1,10,1,-10,-1,10,0,-5,1],
    ![-4,16,9,-42,-4,42,4,-42,-4,42,4,-42,0,22,-5],
    ![-2,9,-5,-11,6,11,-6,-11,6,11,-6,-11,8,0,0],
    ![10,-42,-11,95,-1,-94,1,94,-1,-94,1,94,-11,-42,10],
    ![1,-4,6,-1,-4,-1,5,1,-5,-1,5,1,-6,4,-1],
    ![-10,42,11,-94,-1,95,-1,-94,1,94,-1,-94,11,42,-10],
    ![-1,4,-6,1,5,-1,-4,-1,5,1,-5,-1,6,-4,1],
    ![10,-42,-11,94,1,-94,-1,95,-1,-94,1,94,-11,-42,10],
    ![1,-4,6,-1,-5,1,5,-1,-4,-1,5,1,-6,4,-1],
    ![-10,42,11,-94,-1,94,1,-94,-1,95,-1,-94,11,42,-10],
    ![-1,4,-6,1,5,-1,-5,1,5,-1,-4,-1,6,-4,1],
    ![10,-42,-11,94,1,-94,-1,94,1,-94,-1,95,-11,-42,10],
    ![0,0,8,-11,-6,11,6,-11,-6,11,6,-11,-5,9,-2],
    ![-5,22,0,-42,4,42,-4,-42,4,42,-4,-42,9,16,-4],
    ![1,-5,0,10,-1,-10,1,10,-1,-10,1,10,-2,-4,1]]

  have rightInverse : toep (n:=15) σ * N = 1 := by
    decide +kernel
  have unit : IsUnit (toep (n:=15) σ).det :=
    IsUnit.of_mul_eq_one N.det (by rw [← Matrix.det_mul, rightInverse, Matrix.det_one])
  exact ⟨σ, Int.isUnit_iff_natAbs_eq.mp unit⟩

private theorem least_of_unit {n m : ℕ} (hw : ∃ σ : Equiv.Perm (Fin (n-1)),
    (toep (n:=n) σ).det.natAbs=1) (hm : IsLeast {d : ℕ | ∃ σ : Equiv.Perm (Fin (n-1)),
      (toep (n:=n) σ).det ≠ 0 ∧ d = (toep σ).det.natAbs} m) : m=1 := by
  obtain ⟨σ, hσ⟩ := hw
  have nz : (toep (n:=n) σ).det ≠ 0 := by
    intro h
    simp [h] at hσ
  have le := hm.2 (show 1 ∈ _ from ⟨σ, nz, hσ.symm⟩)
  obtain ⟨_, hn, rfl⟩ := hm.1
  have hp := Int.natAbs_pos.mpr hn
  omega


private theorem small_3 : ∃ σ : Equiv.Perm (Fin (3-1)), (toep (n:=3) σ).det ∣ 3 := by
  let σ : Equiv.Perm (Fin (3-1)) := Equiv.refl _
  let N : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![
    ![0,-1,1],
    ![-3,3,-1],
    ![3,-1,0]]
  let B : Matrix (Fin 3) (Fin 3) ℤ :=
    (1:Matrix (Fin 3) (Fin 3) ℤ).updateRow 0 ![3,0,0]
  let U : Matrix (Fin 3) (Fin 3) ℤ :=
    (1:Matrix (Fin 3) (Fin 3) ℤ).updateRow 0 ![1,0,0]
  let D : Matrix (Fin 3) (Fin 3) ℤ :=
    Matrix.diagonal fun j => if j=0 then 3 else 1
  have f : toep (n:=3) σ * N = B := by decide +kernel
  have g : U * B = D := by decide +kernel
  have h : D.det=3 := by simp [D, Matrix.det_diagonal, Finset.prod_ite_eq']
  refine ⟨σ, U.det*N.det, ?_⟩
  calc
    (3:ℤ) = (U*(toep (n:=3) σ*N)).det := by rw [f,g,h]
    _ = _ := by rw [Matrix.det_mul,Matrix.det_mul]; ring

private theorem small_5 : ∃ σ : Equiv.Perm (Fin (5-1)), (toep (n:=5) σ).det ∣ 3 := by
  let σ : Equiv.Perm (Fin (5-1)) := Equiv.refl _
  let N : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of ![
    ![1,-1,1,1,-1],
    ![-3,2,-2,-1,2],
    ![2,-1,1,-1,0],
    ![3,-1,0,2,-2],
    ![-2,1,0,-1,1]]
  let B : Matrix (Fin 5) (Fin 5) ℤ :=
    (1:Matrix (Fin 5) (Fin 5) ℤ).updateRow 0 ![3,0,1,0,-1]
  let U : Matrix (Fin 5) (Fin 5) ℤ :=
    (1:Matrix (Fin 5) (Fin 5) ℤ).updateRow 0 ![1,0,-1,0,1]
  let D : Matrix (Fin 5) (Fin 5) ℤ :=
    Matrix.diagonal fun j => if j=0 then 3 else 1
  have f : toep (n:=5) σ * N = B := by decide +kernel
  have g : U * B = D := by decide +kernel
  have h : D.det=3 := by simp [D, Matrix.det_diagonal, Finset.prod_ite_eq']
  refine ⟨σ, U.det*N.det, ?_⟩
  calc
    (3:ℤ) = (U*(toep (n:=5) σ*N)).det := by rw [f,g,h]
    _ = _ := by rw [Matrix.det_mul,Matrix.det_mul]; ring

private theorem small_7 : ∃ σ : Equiv.Perm (Fin (7-1)), (toep (n:=7) σ).det ∣ 3 := by
  let σ : Equiv.Perm (Fin (7-1)) := Equiv.refl _
  let N : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of ![
    ![0,-3,1,0,-1,0,1],
    ![-1,7,-1,1,1,-1,-1],
    ![1,-3,0,-2,1,2,-1],
    ![1,-4,-1,1,-1,0,1],
    ![-1,3,1,0,0,-2,1],
    ![-1,4,1,0,-1,1,-1],
    ![1,-3,-1,0,1,0,0]]
  let B : Matrix (Fin 7) (Fin 7) ℤ :=
    (1:Matrix (Fin 7) (Fin 7) ℤ).updateRow 1 ![0,3,0,1,0,-1,0]
  let U : Matrix (Fin 7) (Fin 7) ℤ :=
    (1:Matrix (Fin 7) (Fin 7) ℤ).updateRow 1 ![0,1,0,-1,0,1,0]
  let D : Matrix (Fin 7) (Fin 7) ℤ :=
    Matrix.diagonal fun j => if j=1 then 3 else 1
  have f : toep (n:=7) σ * N = B := by decide +kernel
  have g : U * B = D := by decide +kernel
  have h : D.det=3 := by simp [D, Matrix.det_diagonal, Finset.prod_ite_eq']
  refine ⟨σ, U.det*N.det, ?_⟩
  calc
    (3:ℤ) = (U*(toep (n:=7) σ*N)).det := by rw [f,g,h]
    _ = _ := by rw [Matrix.det_mul,Matrix.det_mul]; ring

private theorem small_11 : ∃ σ : Equiv.Perm (Fin (11-1)), (toep (n:=11) σ).det ∣ 3 := by
  let σ : Equiv.Perm (Fin (11-1)) := (Equiv.swap 7 8).trans (Equiv.swap 7 9)
  let N : Matrix (Fin 11) (Fin 11) ℤ := Matrix.of ![
    ![-3,4,0,-8,1,8,-1,-8,2,3,-1],
    ![12,-16,1,30,-4,-30,4,30,-8,-10,3],
    ![0,1,-7,7,6,-7,-6,7,6,-8,2],
    ![-24,30,7,-67,-1,68,1,-68,7,30,-8],
    ![3,-4,6,-1,-4,-1,5,1,-6,4,-1],
    ![24,-30,-7,68,-1,-67,-1,68,-7,-30,8],
    ![-3,4,-6,1,5,-1,-4,-1,6,-4,1],
    ![-24,30,7,-68,1,68,-1,-67,7,30,-8],
    ![6,-8,6,7,-6,-7,6,7,-7,1,0],
    ![9,-10,-8,30,4,-30,-4,30,1,-16,4],
    ![-3,3,2,-8,-1,8,1,-8,0,4,-1]]
  let B : Matrix (Fin 11) (Fin 11) ℤ :=
    (1:Matrix (Fin 11) (Fin 11) ℤ).updateRow 0 ![3,0,0,0,0,0,0,0,0,0,0]
  let U : Matrix (Fin 11) (Fin 11) ℤ :=
    (1:Matrix (Fin 11) (Fin 11) ℤ).updateRow 0 ![1,0,0,0,0,0,0,0,0,0,0]
  let D : Matrix (Fin 11) (Fin 11) ℤ :=
    Matrix.diagonal fun j => if j=0 then 3 else 1
  have f : toep (n:=11) σ * N = B := by decide +kernel
  have g : U * B = D := by decide +kernel
  have h : D.det=3 := by simp [D, Matrix.det_diagonal, Finset.prod_ite_eq']
  refine ⟨σ, U.det*N.det, ?_⟩
  calc
    (3:ℤ) = (U*(toep (n:=11) σ*N)).det := by rw [f,g,h]
    _ = _ := by rw [Matrix.det_mul,Matrix.det_mul]; ring

private theorem small_19 : ∃ σ : Equiv.Perm (Fin (19-1)), (toep (n:=19) σ).det ∣ 3 := by
  let σ : Equiv.Perm (Fin (19-1)) := (Equiv.swap 15 16).trans (Equiv.swap 15 17)
  let N : Matrix (Fin 19) (Fin 19) ℤ := Matrix.of ![
    ![1,-1,-1,4,1,-4,-1,4,1,-4,-1,4,1,-4,-1,4,1,-2,0],
    ![-4,4,5,-18,-4,18,4,-18,-4,18,4,-18,-4,18,4,-18,-4,10,-1],
    ![-4,5,-7,-5,6,5,-6,-5,6,5,-6,-5,6,5,-6,-5,6,-4,2],
    ![12,-14,-1,41,-1,-40,1,40,-1,-40,1,40,-1,-40,1,40,-1,-14,0],
    ![3,-3,7,-1,-4,-1,5,1,-5,-1,5,1,-5,-1,5,1,-5,5,-2],
    ![-12,14,1,-40,-1,41,-1,-40,1,40,-1,-40,1,40,-1,-40,1,14,0],
    ![-3,3,-7,1,5,-1,-4,-1,5,1,-5,-1,5,1,-5,-1,5,-5,2],
    ![12,-14,-1,40,1,-40,-1,41,-1,-40,1,40,-1,-40,1,40,-1,-14,0],
    ![3,-3,7,-1,-5,1,5,-1,-4,-1,5,1,-5,-1,5,1,-5,5,-2],
    ![-12,14,1,-40,-1,40,1,-40,-1,41,-1,-40,1,40,-1,-40,1,14,0],
    ![-3,3,-7,1,5,-1,-5,1,5,-1,-4,-1,5,1,-5,-1,5,-5,2],
    ![12,-14,-1,40,1,-40,-1,40,1,-40,-1,41,-1,-40,1,40,-1,-14,0],
    ![3,-3,7,-1,-5,1,5,-1,-5,1,5,-1,-4,-1,5,1,-5,5,-2],
    ![-12,14,1,-40,-1,40,1,-40,-1,40,1,-40,-1,41,-1,-40,1,14,0],
    ![-3,3,-7,1,5,-1,-5,1,5,-1,-5,1,5,-1,-4,-1,5,-5,2],
    ![12,-14,-1,40,1,-40,-1,40,1,-40,-1,40,1,-40,-1,41,-1,-14,0],
    ![2,-2,8,-5,-6,5,6,-5,-6,5,6,-5,-6,5,6,-5,-5,7,-2],
    ![-7,9,-5,-18,4,18,-4,-18,4,18,-4,-18,4,18,-4,-18,4,3,1],
    ![1,-2,1,4,-1,-4,1,4,-1,-4,1,4,-1,-4,1,4,-1,-1,0]]
  let B : Matrix (Fin 19) (Fin 19) ℤ :=
    (1:Matrix (Fin 19) (Fin 19) ℤ).updateRow 0 ![3,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,-1]
  let U : Matrix (Fin 19) (Fin 19) ℤ :=
    (1:Matrix (Fin 19) (Fin 19) ℤ).updateRow 0 ![1,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-1,1]
  let D : Matrix (Fin 19) (Fin 19) ℤ :=
    Matrix.diagonal fun j => if j=0 then 3 else 1
  have f : toep (n:=19) σ * N = B := by decide +kernel
  have g : U * B = D := by decide +kernel
  have h : D.det=3 := by simp [D, Matrix.det_diagonal, Finset.prod_ite_eq']
  refine ⟨σ, U.det*N.det, ?_⟩
  calc
    (3:ℤ) = (U*(toep (n:=19) σ*N)).det := by rw [f,g,h]
    _ = _ := by rw [Matrix.det_mul,Matrix.det_mul]; ring

private theorem min_of_small {n m : ℕ} (hw : ∃ σ : Equiv.Perm (Fin (n-1)),
    (toep (n:=n) σ).det ∣ 3) (hm : IsLeast {d : ℕ | ∃ σ : Equiv.Perm (Fin (n-1)),
      (toep (n:=n) σ).det ≠ 0 ∧ d = (toep σ).det.natAbs} m) : Odd m := by
  obtain ⟨σ, hσ⟩ := hw
  have nz : (toep (n:=n) σ).det ≠ 0 := by intro hh; simp [hh] at hσ
  have le := hm.2 (show (toep σ).det.natAbs ∈ _ from ⟨σ,nz,rfl⟩)
  have hb := Nat.le_of_dvd (by decide : 0<(3:ℕ)) (Int.natAbs_dvd_natAbs.mpr hσ)
  obtain ⟨τ,hn,rfl⟩ := hm.1
  have hp := Int.natAbs_pos.mpr hn
  by_contra h
  have e := Nat.not_odd_iff_even.mp h
  have he : (2:ℤ) ∣ (toep (n:=n) τ).det :=
    Int.natAbs_dvd_natAbs.mp (show 2 ∣ (toep τ).det.natAbs from even_iff_two_dvd.mp e)
  have hd := Int.natAbs_dvd_natAbs.mpr (four_of_even τ he)
  change 4 ∣ (toep τ).det.natAbs at hd
  omega

private theorem minima_of_candidates
    (h1 : ∀ n : ℕ, 13 ≤ n → Odd n → n ≠ 15 → n ≠ 19 →
  ∀ σ : Equiv.Perm (Fin (n-1)), (toep (n:=n) σ).det ≠ 0 → 4 ∣ (toep σ).det.natAbs →
    (toep σ).det.natAbs < 2*(n/4)+1 →
    ∃ τ : Equiv.Perm (Fin (n-1)), Odd (toep (n:=n) τ).det.natAbs ∧
      (toep τ).det.natAbs < (toep σ).det.natAbs)
    (h2 : ∀ n : ℕ, 14 ≤ n → n % 4 = 2 →
  ∀ σ : Equiv.Perm (Fin (n-1)), ((toep (n:=n) σ).det.natAbs=4 ∨ (toep σ).det.natAbs=8) →
    ∃ τ : Equiv.Perm (Fin (n-1)), Odd (toep (n:=n) τ).det.natAbs ∧
      (toep τ).det.natAbs < (toep σ).det.natAbs) : type_of% @OMA.S_oeis_a374242.main := by
  intro n hn m hm
  by_cases hv : n % 4 = 0
  · obtain ⟨k, rfl⟩ : 4 ∣ n := Nat.dvd_of_mod_eq_zero hv
    have hk : 0<k := by omega
    have he := least_of_unit ⟨Equiv.refl _, identity_unimodular k hk⟩ hm
    rw [he]
    decide
  by_cases h9 : n=9
  · subst n
    rw [hm.unique OMA.S_oeis_a374242.Finite.nine_min]
    decide
  by_cases h10 : n=10
  · subst n
    rw [hm.unique OMA.S_oeis_a374242.Finite.ten_min]
    decide
  by_cases hf : n=15
  · subst n
    rw [least_of_unit fifteen_unimodular hm]
    decide
  by_cases hs : n=3 ∨ n=5 ∨ n=7 ∨ n=11 ∨ n=19
  · rcases hs with rfl|rfl|rfl|rfl|rfl
    · exact min_of_small small_3 hm
    · exact min_of_small small_5 hm
    · exact min_of_small small_7 hm
    · exact min_of_small small_11 hm
    · exact min_of_small small_19 hm
  obtain ⟨σ, hσ, rfl⟩ := hm.1
  by_contra ho
  have he := Nat.not_odd_iff_even.mp ho
  have evenDet : (2:ℤ) ∣ (toep (n:=n) σ).det :=
    Int.natAbs_dvd_natAbs.mp (show 2 ∣ (toep σ).det.natAbs from even_iff_two_dvd.mp he)
  have d4 := Int.natAbs_dvd_natAbs.mpr (four_of_even σ evenDet)
  change 4 ∣ (toep σ).det.natAbs at d4
  have hc : ∃ τ : Equiv.Perm (Fin (n-1)), Odd (toep (n:=n) τ).det.natAbs ∧
      (toep τ).det.natAbs < (toep σ).det.natAbs := by
    by_cases hp : Odd n
    · by_cases hlt : (toep σ).det.natAbs < 2*(n/4)+1
      · obtain ⟨a,ha⟩ := hp
        exact h1 n (by omega) ⟨a,ha⟩ hf (by omega) σ hσ d4 hlt
      · refine ⟨Equiv.refl _, ?_, ?_⟩ <;> rw [OMA.A374242.Natural.identity_odd_formula n hp]
        · exact ⟨n/4, rfl⟩
        · omega
    · obtain ⟨a,ha⟩ := Nat.not_odd_iff_even.mp hp
      obtain ⟨k,hk,rfl⟩ : ∃ k, 0<k ∧ n=4*k+2 := ⟨n/4,by omega,by omega⟩
      by_cases hlt : (toep σ).det.natAbs<9
      · have pos := Int.natAbs_pos.mpr hσ
        have hlen : 14 ≤ 4*k+2 := by
          by_contra h
          obtain rfl : k=1 := by omega
          have low := OMA.S_oeis_a374242.Finite.six_lower σ hσ
          omega
        exact h2 _ hlen (by omega) σ (by omega)
      · obtain ⟨τ,hτ⟩ := sw_bound k hk
        refine ⟨τ, ?_, ?_⟩ <;> rw [hτ]
        · decide
        · omega
  obtain ⟨τ,hodd,hlt⟩ := hc
  have hnz : (toep (n:=n) τ).det ≠ 0 := by
    intro hh
    simp [hh] at hodd
  have := hm.2 (show (toep τ).det.natAbs ∈ _ from ⟨τ, hnz, rfl⟩)
  omega


/-- The remaining odd dimensions start at 17, with dimension 19 and the entire
congruence class 11 modulo 24 already settled. -/
def H1 : Prop := ∀ n : ℕ, 17 ≤ n → Odd n → n ≠ 19 → n % 24 ≠ 11 →
  ∀ σ : Equiv.Perm (Fin (n-1)), (toep (n:=n) σ).det ≠ 0 → 4 ∣ (toep σ).det.natAbs →
    (toep σ).det.natAbs < 2*(n/4)+1 →
    ∃ τ : Equiv.Perm (Fin (n-1)), Odd (toep (n:=n) τ).det.natAbs ∧
      (toep τ).det.natAbs < (toep σ).det.natAbs

/-- In the remaining dimensions congruent to two modulo four, the only competing
even absolute determinants are four and eight. -/
def H2 : Prop := ∀ n : ℕ, 14 ≤ n → n % 4 = 2 →
  ∀ σ : Equiv.Perm (Fin (n-1)), ((toep (n:=n) σ).det.natAbs=4 ∨ (toep σ).det.natAbs=8) →
    ∃ τ : Equiv.Perm (Fin (n-1)), Odd (toep (n:=n) τ).det.natAbs ∧
      (toep τ).det.natAbs < (toep σ).det.natAbs

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a374242.main := by
  intro h1 h2
  apply minima_of_candidates ?_ h2
  intro n hn ho h15 h19 σ hnz hfour hsmall
  have improve (hunit : ∃ τ : Equiv.Perm (Fin (n-1)), (toep (n:=n) τ).det.natAbs=1) :
      ∃ τ : Equiv.Perm (Fin (n-1)), Odd (toep (n:=n) τ).det.natAbs ∧
        (toep τ).det.natAbs < (toep σ).det.natAbs := by
    obtain ⟨τ,hτ⟩ := hunit
    have pos := Int.natAbs_pos.mpr hnz
    refine ⟨τ, ?_, ?_⟩ <;> rw [hτ]
    · decide
    · omega
  by_cases h13 : n=13
  · subst n
    exact improve OMA.S_oeis_a374242.Finite.unit13
  by_cases hclass : n%24=11
  · obtain ⟨r,hr⟩ : ∃ r, n=24*r+11 := ⟨n/24, by omega⟩
    subst n
    exact improve (OMA.S_oeis_a374242.Wider.rotated_class_unit r)
  have bound : 17≤n := by obtain ⟨t,ht⟩ := ho; omega
  exact h1 n bound ho h19 hclass σ hnz hfour hsmall

end OMA.R_oeis_a374242_R1


namespace OMACombCase1


/-! Small odd determinants for A374242, following the supplied H1 hand proof.
The predicted moments, finite-difference basis and triangular blocks reuse the H2 proof. -/

open scoped BigOperators
open Matrix OMA.S_oeis_a374242
open Finset

noncomputable section

namespace A374242H1

private def profile (k : ℤ) : ℤ :=
  1 + (k / 2) ^ 2 + (k % 2) * (k / 2)

private theorem profile_even (k : ℤ) : profile (-k) = profile k := by
  unfold profile
  by_cases h : k % 2 = 0
  · have e : (-k) % 2 = 0 := by omega
    have q : (-k) / 2 = -(k / 2) := by omega
    rw [e, q, h]
    ring
  · have e : (-k) % 2 = 1 := by omega
    have q : (-k) / 2 = -(k / 2) - 1 := by omega
    rw [e, q, show k % 2 = 1 by omega]
    ring

private theorem profile_diff (k : ℤ) :
    profile (k+1) - 2*profile k + profile (k-1) = k % 2 := by
  unfold profile
  by_cases h : k % 2 = 0
  · rw [h, show (k+1)%2=1 by omega, show (k-1)%2=1 by omega,
      show (k+1)/2=k/2 by omega, show (k-1)/2=k/2-1 by omega]
    ring
  · rw [show k%2=1 by omega, show (k+1)%2=0 by omega, show (k-1)%2=0 by omega,
      show (k+1)/2=k/2+1 by omega, show (k-1)/2=k/2 by omega]
    ring

private def predicted (d : ℤ) (B : ℤ → ℤ) (k : ℤ) : ℤ :=
  let j := k % d
  let l := k / d
  if j = 0 then profile l else B j + l * (B j - B (d-j))

private theorem predicted_at (d : ℤ) (B : ℤ → ℤ) (hd : 0 < d) (l j : ℤ)
    (hj : 0 ≤ j) (hj' : j < d) :
    predicted d B (l*d+j) = if j=0 then profile l else B j + l*(B j-B (d-j)) := by
  have hm : (l*d+j)%d = j := by
    rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hj hj']
  have hq : (l*d+j)/d = l := by
    have := Int.emod_add_mul_ediv (l*d+j) d
    rw [hm] at this
    apply mul_left_cancel₀ (show d ≠ 0 by omega)
    linear_combination this
  simp [predicted, hm, hq]

private theorem predicted_shift (d : ℤ) (B : ℤ → ℤ) (hd : 0 < d) (k m : ℤ) :
    predicted d B (k+m*d) =
      if k%d=0 then profile (k/d+m)
      else B (k%d)+(k/d+m)*(B (k%d)-B (d-k%d)) := by
  have e : k+m*d = (k/d+m)*d+k%d := by
    have := Int.emod_add_mul_ediv k d
    linear_combination -this
  rw [e, predicted_at d B hd _ _ (Int.emod_nonneg _ (ne_of_gt hd)) (Int.emod_lt_of_pos _ hd)]

private theorem predicted_even (d : ℤ) (B : ℤ → ℤ) (hd : 0 < d) (k : ℤ) :
    predicted d B (-k) = predicted d B k := by
  have hk := Int.emod_add_mul_ediv k d
  have hj := Int.emod_nonneg k (ne_of_gt hd)
  have hj' := Int.emod_lt_of_pos k hd
  by_cases h : k%d=0
  · have e : -k = (-(k/d))*d+0 := by rw [h] at hk; linear_combination hk
    rw [e, predicted_at d B hd _ 0 (by omega) hd]
    simp [predicted, h, profile_even]
  · have e : -k = (-(k/d)-1)*d+(d-k%d) := by linear_combination hk
    rw [e, predicted_at d B hd _ _ (by omega) (by omega)]
    simp only [if_neg (show d-k%d ≠ 0 by omega), predicted, if_neg h,
      show d-(d-k%d)=k%d by omega]
    ring

private theorem predicted_second (d : ℤ) (B : ℤ → ℤ) (hd : 0 < d) (k : ℤ) :
    predicted d B (k+d) - 2*predicted d B k + predicted d B (k-d) =
      if k%d=0 then (k/d)%2 else 0 := by
  have h₁ := predicted_shift d B hd k 1
  have h₂ := predicted_shift d B hd k (-1)
  rw [one_mul] at h₁
  rw [neg_one_mul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h₂
  rw [h₁, h₂]
  unfold predicted
  dsimp only
  split_ifs <;> first | exact profile_diff _ | ring

private theorem predicted_fourth (d : ℤ) (B : ℤ → ℤ) (hd : 0 < d) (k : ℤ) :
    predicted d B (k+3*d) - predicted d B (k+2*d) -
      predicted d B (k+d) + predicted d B k = if k%d=0 then 1 else 0 := by
  have hdif₁ := predicted_second d B hd (k+2*d)
  have hdif₂ := predicted_second d B hd (k+d)
  have hmod (m : ℤ) : (k+m*d)%d=k%d := Int.add_mul_emod_self_right ..
  rw [hmod] at hdif₁
  rw [show k+d=k+1*d by ring, hmod] at hdif₂
  rw [show (k+2*d)/d=k/d+2 by exact Int.add_mul_ediv_right _ _ (ne_of_gt hd)] at hdif₁
  rw [show (k+1*d)/d=k/d+1 by exact Int.add_mul_ediv_right _ _ (ne_of_gt hd)] at hdif₂
  rw [show k+2*d+d=k+3*d by ring, show k+2*d-d=k+d by ring] at hdif₁
  rw [show k+1*d+d=k+2*d by ring, show k+1*d-d=k by ring, one_mul] at hdif₂
  by_cases h : k%d=0 <;> simp [h] at hdif₁ hdif₂ ⊢ <;> omega


private abbrev Vec := ℕ →₀ ℤ
private abbrev Kernel := ℕ → ℕ → ℤ

private def e (i : ℕ) : Vec := Finsupp.single i 1
private def D (d i : ℕ) : Vec := e (i+d) - e i
private def W (d i : ℕ) : Vec := D d (i+2*d) - D d i
private def V (d i : ℕ) : Vec := W d (i+d) - W d i

private def pair (K : Kernel) (u v : Vec) : ℤ :=
  u.sum fun i x => x * (v.sum fun j y => K i j * y)

private theorem pair_apply (K : Kernel) (u v : Vec) :
    pair K u v = ∑ i ∈ u.support, ∑ j ∈ v.support, u i * (K i j * v j) := by
  simp only [pair, Finsupp.sum, Finset.mul_sum]

private theorem pair_sub_left (K : Kernel) (u v w : Vec) :
    pair K (u-v) w = pair K u w - pair K v w := by
  simp only [pair]
  exact Finsupp.sum_sub_index fun _ _ _ => sub_mul ..

private theorem pair_sub_right (K : Kernel) (u v w : Vec) :
    pair K u (v-w) = pair K u v - pair K u w := by
  simp only [pair]
  have h (i : ℕ) :
      ((v-w).sum fun j y => K i j*y) =
        (v.sum fun j y => K i j*y) - (w.sum fun j y => K i j*y) :=
    Finsupp.sum_sub_index fun _ _ _ => mul_sub ..
  simp only [h, mul_sub]
  exact Finset.sum_sub_distrib (G := ℤ) (s := u.support) _ _

private theorem pair_symm (K : Kernel) (h : ∀ i j, K i j = K j i) (u v : Vec) :
    pair K u v = pair K v u := by
  rw [pair_apply, pair_apply, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [h i j]
  ring

private theorem pair_e (K : Kernel) (i j : ℕ) : pair K (e i) (e j) = K i j := by
  simp [pair, e, Finsupp.sum_single_index]

private theorem pair_congr (K L : Kernel) (u v : Vec)
    (h : ∀ i ∈ u.support, ∀ j ∈ v.support, K i j = L i j) :
    pair K u v = pair L u v := by
  simp only [pair_apply]
  exact Finset.sum_congr rfl fun i hi =>
    Finset.sum_congr rfl fun j hj => by rw [h i hi j hj]

private theorem pair_add_kernel (K L : Kernel) (u v : Vec) :
    pair (fun i j => K i j + L i j) u v = pair K u v + pair L u v := by
  simp only [pair_apply, add_mul, mul_add, Finset.sum_add_distrib]

private def prediction (d : ℕ) (B : ℤ → ℤ) : Kernel :=
  fun i j => predicted d B ((j : ℤ)-i)

private theorem prediction_symm (d : ℕ) (B : ℤ → ℤ) (hd : 0 < d) (i j : ℕ) :
    prediction d B i j = prediction d B j i := by
  unfold prediction
  rw [show (j : ℤ)-i = -((i : ℤ)-j) by ring]
  exact predicted_even d B (by exact_mod_cast hd) _

private theorem e_W (d : ℕ) (B : ℤ → ℤ) (hd : 0 < d) (i j : ℕ) :
    pair (prediction d B) (e i) (W d j) = if i%d=j%d then 1 else 0 := by
  simp only [W, D, pair_sub_right, pair_e, prediction, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have h₁ : (j:ℤ)+2*d+d-i = (j-i)+3*d := by ring
  have h₂ : (j:ℤ)+2*d-i = (j-i)+2*d := by ring
  have h₃ : (j:ℤ)+d-i = (j-i)+d := by ring
  rw [h₁, h₂, h₃]
  have hm : ((j:ℤ)-i)%(d:ℤ)=0 ↔ i%d=j%d := by
    rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.natCast_mod, ← Int.natCast_mod,
      Nat.cast_inj, eq_comm]
  have hh := predicted_fourth d B (by exact_mod_cast hd) ((j:ℤ)-i)
  simp only [hm] at hh
  linear_combination hh

private theorem D_D (d : ℕ) (B : ℤ → ℤ) (hd : 0 < d) (i j : ℕ) :
    pair (prediction d B) (D d i) (D d j) =
      -(if ((j:ℤ)-i)%d=0 then (((j:ℤ)-i)/d)%2 else 0) := by
  simp only [D, pair_sub_left, pair_sub_right, pair_e, prediction, Nat.cast_add]
  rw [show (j:ℤ)+d-(i+d) = j-i by ring,
    show (j:ℤ)-(i+d) = j-i-d by ring, show (j:ℤ)+d-i = j-i+d by ring]
  linear_combination -(predicted_second d B (by exact_mod_cast hd) ((j:ℤ)-i))

private theorem D_W (d : ℕ) (B : ℤ → ℤ) (hd : 0 < d) (i j : ℕ) :
    pair (prediction d B) (D d i) (W d j) = 0 := by
  rw [D, pair_sub_left, e_W d B hd, e_W d B hd]
  simp

private theorem W_W (d : ℕ) (B : ℤ → ℤ) (hd : 0 < d) (i j : ℕ) :
    pair (prediction d B) (W d i) (W d j) = 0 := by
  rw [W, pair_sub_left, D_W d B hd, D_W d B hd, sub_zero]

private theorem pair_V (d : ℕ) (B : ℤ → ℤ) (hd : 0 < d) (u : Vec) (j : ℕ) :
    pair (prediction d B) u (V d j) = 0 := by
  simp only [pair]
  apply Finset.sum_eq_zero
  intro i _
  suffices (V d j).sum (fun k y => prediction d B i k * y) = 0 by simp [this]
  have hh : pair (prediction d B) (e i) (V d j) = 0 := by
    rw [V, pair_sub_right, e_W d B hd, e_W d B hd]
    simp
  simpa [pair, e, Finsupp.sum_single_index] using hh


private def supported (u : Vec) (a b : ℕ) : Prop :=
  ∀ k ∈ u.support, a ≤ k ∧ k ≤ b

private theorem supported.weaken {u : Vec} {a b c f : ℕ} (h : supported u a b)
    (ha : c ≤ a) (hb : b ≤ f) : supported u c f :=
  fun k hk => ⟨ha.trans (h k hk).1, (h k hk).2.trans hb⟩

private theorem supported.sub {u v : Vec} {a b : ℕ}
    (hu : supported u a b) (hv : supported v a b) : supported (u-v) a b := by
  intro k hk
  by_cases hku : k ∈ u.support
  · exact hu k hku
  · apply hv k
    by_contra hkv
    rw [Finsupp.mem_support_iff, Finsupp.sub_apply,
      Finsupp.notMem_support_iff.mp hku, Finsupp.notMem_support_iff.mp hkv, sub_zero] at hk
    exact hk rfl

private theorem e_supported (i : ℕ) : supported (e i) i i := by
  intro k hk
  have : k = i := by simpa [e] using hk
  omega

private theorem D_supported (d i : ℕ) : supported (D d i) i (i+d) :=
  ((e_supported _).weaken (by omega) (by omega)).sub
    ((e_supported _).weaken (by omega) (by omega))

private theorem W_supported (d i : ℕ) : supported (W d i) i (i+3*d) :=
  ((D_supported _ _).weaken (by omega) (by omega)).sub
    ((D_supported _ _).weaken (by omega) (by omega))

private theorem V_supported (d i : ℕ) : supported (V d i) i (i+4*d) :=
  ((W_supported _ _).weaken (by omega) (by omega)).sub
    ((W_supported _ _).weaken (by omega) (by omega))

private theorem e_top (i : ℕ) : e i i = 1 := by simp [e]

private theorem D_top (d i : ℕ) (hd : 0 < d) : D d i (i+d) = 1 := by
  simp (disch := omega) [D, e]

private theorem W_top (d i : ℕ) (hd : 0 < d) : W d i (i+3*d) = 1 := by
  simp (disch := omega) [W, D, e, show i+2*d+d=i+3*d by omega]

private theorem V_top (d i : ℕ) (hd : 0 < d) : V d i (i+4*d) = 1 := by
  simp (disch := omega) [V, W, D, e,
    show i+d+2*d+d=i+4*d by omega]

private theorem V_bottom (d i : ℕ) (hd : 0 < d) : V d i i = -1 := by
  simp (disch := omega) [V, W, D, e]

/-- Index the difference vectors by the last coordinate in their support. -/
private def basisVec (d k : ℕ) : Vec :=
  if k < d then e k
  else if k < 2*d then D d (k-d)
  else if k < 3*d then D d (k-d)
  else if k < 4*d then W d (k-3*d)
  else V d (k-4*d)

private theorem basis_x (d i : ℕ) (hi : i < d) : basisVec d i = e i := by
  simp [basisVec, hi]

private theorem basis_p (d i : ℕ) (hi : i < d) : basisVec d (i+d) = D d i := by
  simp [basisVec, if_pos (show i+d<2*d by omega)]

private theorem basis_q (d i : ℕ) (hi : i < d) : basisVec d (i+2*d) = D d (i+d) := by
  simp [basisVec, if_neg (show ¬i+2*d<d by omega),
    if_pos (show i+2*d<3*d by omega), show i+2*d-d=i+d by omega]

private theorem basis_w (d i : ℕ) (hi : i < d) : basisVec d (i+3*d) = W d i := by
  simp [basisVec, if_neg (show ¬i+3*d<d by omega), if_neg (show ¬i+3*d<2*d by omega),
    if_pos (show i+3*d<4*d by omega)]

private theorem basis_v (d i : ℕ) : basisVec d (i+4*d) = V d i := by
  simp [basisVec, if_neg (show ¬i+4*d<d by omega), if_neg (show ¬i+4*d<2*d by omega),
    if_neg (show ¬i+4*d<3*d by omega)]

private theorem basis_supported (d k : ℕ) : supported (basisVec d k) 0 k := by
  unfold basisVec
  split_ifs
  · exact (e_supported _).weaken (by omega) (by omega)
  · exact (D_supported _ _).weaken (by omega) (by omega)
  · exact (D_supported _ _).weaken (by omega) (by omega)
  · exact (W_supported _ _).weaken (by omega) (by omega)
  · exact (V_supported _ _).weaken (by omega) (by omega)

private theorem basis_top (d k : ℕ) (hd : 0 < d) : basisVec d k k = 1 := by
  unfold basisVec
  split_ifs
  · exact e_top _
  · simpa only [show k-d+d=k by omega] using D_top d (k-d) hd
  · simpa only [show k-d+d=k by omega] using D_top d (k-d) hd
  · simpa only [show k-3*d+3*d=k by omega] using W_top d (k-3*d) hd
  · simpa only [show k-4*d+4*d=k by omega] using V_top d (k-4*d) hd

private def toeplitz (a : ℕ → ℤ) : Kernel :=
  fun i j => a (((j:ℤ)-i).natAbs)

private theorem toeplitz_symm (a : ℕ → ℤ) (i j : ℕ) : toeplitz a i j = toeplitz a j i := by
  unfold toeplitz
  rw [show (j:ℤ)-i = -((i:ℤ)-j) by ring, Int.natAbs_neg]

private theorem abs_dist_bound {i j a b : ℕ} (hia : a ≤ i) (hib : i ≤ b)
    (hja : a ≤ j) (hjb : j ≤ b) : ((j:ℤ)-i).natAbs ≤ b-a := by omega

private theorem agrees_on_ball (d : ℕ) (B : ℤ → ℤ) (hd : 0 < d) (a : ℕ → ℤ) (m : ℕ)
    (ha : ∀ k < m, a k = predicted d B k) {i j : ℕ} (h : ((j:ℤ)-i).natAbs < m) :
    toeplitz a i j = prediction d B i j := by
  rw [toeplitz, prediction, ha _ h, Int.natCast_natAbs]
  by_cases hsgn : 0 ≤ (j:ℤ)-i
  · rw [abs_of_nonneg hsgn]
  · rw [abs_of_neg (by omega), predicted_even d B (by exact_mod_cast hd)]

private theorem pair_agrees (d : ℕ) (B : ℤ → ℤ) (hd : 0 < d) (a : ℕ → ℤ) (m : ℕ)
    (ha : ∀ k < m, a k = predicted d B k) {u v : Vec} {lo hi : ℕ}
    (hu : supported u lo hi) (hv : supported v lo hi) (hspan : hi-lo < m) :
    pair (toeplitz a) u v = pair (prediction d B) u v := by
  apply pair_congr
  intro i hi' j hj'
  exact agrees_on_ball d B hd a m ha
    ((abs_dist_bound (hu i hi').1 (hu i hi').2 (hv j hj').1 (hv j hj').2).trans_lt hspan)

private theorem pair_corner (c : ℤ) (i j : ℕ) (u v : Vec) :
    pair (fun k l => if k=i ∧ l=j then c else 0) u v = u i * (c * v j) := by
  simp only [pair_apply, ite_and, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.sum_ite_irrel]
  by_cases hi : i ∈ u.support <;> by_cases hj : j ∈ v.support <;>
    simp_all

private theorem V_pair_border (d h : ℕ) (B : ℤ → ℤ) (hd : 0 < d) (a : ℕ → ℤ)
    (ha : ∀ k < 4*d+h, a k = predicted d B k) {i j : ℕ}
    (hi : i < h) (hj : j < h) (hji : j ≤ i) :
    pair (toeplitz a) (V d i) (V d (h+j)) =
      if i=j then -(a (4*d+h)-predicted d B (4*d+h : ℕ)) else 0 := by
  obtain (hji' | heq) := lt_or_eq_of_le hji
  · rw [if_neg (by omega)]
    rw [pair_agrees d B hd a _ ha (lo := i) (hi := h+j+4*d) ((V_supported d i).weaken (by omega) (by omega :
      i+4*d ≤ h+j+4*d)) ((V_supported d (h+j)).weaken (by omega) le_rfl)
      (by omega), pair_V d B hd]
  · subst j
    rw [if_pos rfl]
    let c := a (4*d+h)-predicted d B (4*d+h : ℕ)
    let L : Kernel := fun k l => if k=i ∧ l=h+i+4*d then c else 0
    have eqpair : pair (toeplitz a) (V d i) (V d (h+i)) =
        pair (fun k l => prediction d B k l + L k l) (V d i) (V d (h+i)) := by
      apply pair_congr
      intro k hk l hl
      have ⟨hklo, hkhi⟩ := V_supported d i k hk
      have ⟨hllo, hlhi⟩ := V_supported d (h+i) l hl
      by_cases he : k=i ∧ l=h+i+4*d
      · obtain ⟨hk', hl'⟩ := he
        rw [hk', hl']
        have he'' : ((↑(h+i+4*d):ℤ)-↑i) = ↑(4*d+h : ℕ) := by push_cast; ring
        simp only [toeplitz, prediction, he'', Int.natAbs_natCast, L, and_self, if_true, c]
        ring
      · rw [show L k l = 0 from if_neg he, add_zero]
        apply agrees_on_ball d B hd a _ ha
        omega
    rw [eqpair, pair_add_kernel, pair_V d B hd, zero_add]
    change pair (fun k l => if k=i ∧ l=h+i+4*d then c else 0) _ _ = -c
    rw [pair_corner, V_bottom d i hd, V_top d (h+i) hd]
    ring

private theorem pair_matrix {n : ℕ} (K : Kernel) (u v : Vec)
    (hu : ∀ k ∈ u.support, k < n) (hv : ∀ k ∈ v.support, k < n) :
    pair K u v = ∑ i : Fin n, ∑ j : Fin n, u i * (K i j * v j) := by
  rw [pair_apply, Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin n, u i * (K i j * v j))]
  have eqsum (i : ℕ) : (∑ j ∈ v.support, u i * (K i j * v j)) =
      ∑ j : Fin n, u i * (K i j * v j) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => u i * (K i j * v j))]
    apply Finset.sum_subset (fun j hj => Finset.mem_range.mpr (hv j hj))
    intro j _ hj
    simp [Finsupp.notMem_support_iff.mp hj]
  simp_rw [eqsum]
  apply Finset.sum_subset (fun i hi => Finset.mem_range.mpr (hu i hi))
  intro i _ hi
  simp [Finsupp.notMem_support_iff.mp hi]


private theorem D_D_small (d : ℕ) (B : ℤ → ℤ) (hd : 0 < d) (i j : ℕ)
    (hi : i < d) (hj : j < d) :
    pair (prediction d B) (D d i) (D d j) = 0 := by
  rw [D_D d B hd]
  have hm : ((j:ℤ)-i)%d=0 ↔ i=j := by
    rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero,
      Int.emod_eq_of_lt (by omega) (by omega : (j:ℤ)<d),
      Int.emod_eq_of_lt (by omega) (by omega : (i:ℤ)<d)]
    omega
  by_cases he : i=j
  · subst j
    simp
  · rw [if_neg (mt hm.mp he), neg_zero]

private theorem D_D_neighbor (d : ℕ) (B : ℤ → ℤ) (hd : 0 < d) (i j : ℕ)
    (hi : i < d) (hj : j < d) :
    pair (prediction d B) (D d (i+d)) (D d j) = if i=j then -1 else 0 := by
  rw [D_D d B hd]
  push_cast
  rw [show (j:ℤ)-(i+d) = (j-i)+(-1)*d by ring, Int.add_mul_emod_self_right]
  have hm : ((j:ℤ)-i)%d=0 ↔ i=j := by
    rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero,
      Int.emod_eq_of_lt (by omega) (by omega : (j:ℤ)<d),
      Int.emod_eq_of_lt (by omega) (by omega : (i:ℤ)<d)]
    omega
  by_cases he : i=j
  · subst j
    have hh : ((-1:ℤ)*(d:ℤ))/d=-1 := Int.mul_ediv_cancel _ (by omega)
    simp only [sub_self, zero_add, hh, Int.zero_emod, if_true]
    decide
  · rw [if_neg (mt hm.mp he), if_neg he, neg_zero]

private def leftIndex (d h k : ℕ) : ℕ :=
  if k < d then k+2*d else if k < 2*d then k-d else k-2*d+h+4*d

private def rightIndex (d k : ℕ) : ℕ :=
  if k < d then k+d else if k < 2*d then k-d+3*d else k-2*d+4*d

private def gramOrder (d h : ℕ) :
    Fin (2*d+h) ⊕ Fin (2*d+h) ≃ Fin (4*d+2*h) := by
  let f : Fin (2*d+h) ⊕ Fin (2*d+h) → Fin (4*d+2*h) :=
    Sum.elim (fun i => ⟨leftIndex d h i, by unfold leftIndex; split_ifs <;> omega⟩)
      (fun i => ⟨rightIndex d i, by unfold rightIndex; split_ifs <;> omega⟩)
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨?_, ?_⟩)
  · intro x y he
    have hv := congrArg Fin.val he
    rcases x with i|i <;> rcases y with j|j <;>
      simp only [f, Sum.elim_inl, Sum.elim_inr, leftIndex, rightIndex] at hv
    · exact congrArg Sum.inl (Fin.ext (by split_ifs at hv <;> omega))
    · exfalso; split_ifs at hv <;> omega
    · exfalso; split_ifs at hv <;> omega
    · exact congrArg Sum.inr (Fin.ext (by split_ifs at hv <;> omega))
  · simp
    omega

set_option maxHeartbeats 2000000 in
private theorem even_blocks (d h : ℕ) (B : ℤ → ℤ) (hd : 0 < d) (a : ℕ → ℤ)
    (ha : ∀ k < 4*d+h, a k = predicted d B k) :
    let t := 2*d+h
    let g (i j : ℕ) := pair (toeplitz a) (basisVec d i) (basisVec d j)
    let L : Matrix (Fin t) (Fin t) ℤ := Matrix.of fun i j => g (leftIndex d h i) (rightIndex d j)
    (∀ i j : Fin t, g (rightIndex d i) (rightIndex d j) = 0) ∧
    L.det = (-1)^d * (-(a (4*d+h)-predicted d B (4*d+h : ℕ)))^h := by
  classical
  let t := 2*d+h
  let g (i j : ℕ) := pair (toeplitz a) (basisVec d i) (basisVec d j)
  have hsym (i j : ℕ) : g i j = g j i := pair_symm _ (toeplitz_symm a) _ _
  have hcentral (i j : ℕ) (hi : i < 4*d) (hj : j < 4*d) :
      g i j = pair (prediction d B) (basisVec d i) (basisVec d j) :=
    pair_agrees d B hd a _ ha ((basis_supported _ _).weaken le_rfl (show i ≤ 4*d-1 by omega))
      ((basis_supported _ _).weaken le_rfl (show j ≤ 4*d-1 by omega)) (by omega)
  have hearly (i j : ℕ) (hi : i < 4*d+h) (hj : j < h) : g i (j+4*d) = 0 := by
    unfold g
    rw [basis_v d j]
    rw [pair_agrees d B hd a _ ha (lo := 0) (hi := 4*d+h-1)
      ((basis_supported d i).weaken le_rfl (by omega))
      ((V_supported d j).weaken (by omega) (by omega)) (by omega), pair_V d B hd]
  have Ycentral (i : ℕ) (hi : i < 2*d) : rightIndex d i < 4*d := by
    unfold rightIndex
    split_ifs <;> omega
  have Yearly (i : ℕ) (hi : 2*d ≤ i) : rightIndex d i = i-2*d+4*d := by
    rw [rightIndex, if_neg (by omega), if_neg (by omega)]
  have Xcentral (i : ℕ) (hi : i < 2*d) : leftIndex d h i < 4*d := by
    unfold leftIndex
    split_ifs <;> omega
  have nearly' (i : Fin t) (hi : 2*d ≤ i.val) : i.val-2*d < h := by
    have := i.isLt
    dsimp [t] at this
    omega
  have hY (i j : Fin t) : g (rightIndex d i) (rightIndex d j) = 0 := by
    by_cases hj : j.val < 2*d
    · by_cases hi : i.val < 2*d
      · rw [hcentral _ _ (Ycentral _ hi) (Ycentral _ hj)]
        by_cases hi' : i.val < d <;> by_cases hj' : j.val < d
        · rw [rightIndex, if_pos hi', rightIndex, if_pos hj', basis_p d _ hi', basis_p d _ hj']
          exact D_D_small d B hd _ _ hi' hj'
        · rw [rightIndex, if_pos hi', rightIndex, if_neg hj', if_pos hj, basis_p d _ hi',
            basis_w d _ (by omega), D_W d B hd]
        · rw [rightIndex, if_neg hi', if_pos hi, rightIndex, if_pos hj',
            basis_w d _ (by omega), basis_p d _ hj', pair_symm _ (prediction_symm d B hd),
            D_W d B hd]
        · rw [rightIndex, if_neg hi', if_pos hi, rightIndex, if_neg hj', if_pos hj,
            basis_w d _ (by omega), basis_w d _ (by omega), W_W d B hd]
      · rw [hsym, Yearly i.val (by omega)]
        exact hearly (rightIndex d j) (i.val-2*d) ((Ycentral _ hj).trans_le (by omega))
          (nearly' i (by omega))
    · rw [Yearly j.val (by omega)]
      have hi : rightIndex d i < 4*d+h := by
        by_cases hh : i.val < 2*d
        · exact (Ycentral _ hh).trans_le (by omega)
        · rw [Yearly _ (by omega)]
          have := nearly' i (by omega)
          omega
      exact hearly (rightIndex d i) (j.val-2*d) hi (nearly' j (by omega))
  let L : Matrix (Fin t) (Fin t) ℤ := Matrix.of fun i j => g (leftIndex d h i) (rightIndex d j)
  let diag (k : ℕ) : ℤ :=
    if k < d then -1 else if k < 2*d then 1 else -(a (4*d+h)-predicted d B (4*d+h : ℕ))
  have hL (i j : Fin t) (hij : i.val ≤ j.val) :
      L i j = if i.val=j.val then diag i else 0 := by
    change g (leftIndex d h i) (rightIndex d j) = _
    by_cases hj : j.val < 2*d
    · have hi : i.val < 2*d := by omega
      rw [hcentral _ _ (Xcentral _ hi) (Ycentral _ hj)]
      by_cases hi' : i.val < d <;> by_cases hj' : j.val < d
      · rw [leftIndex, if_pos hi', rightIndex, if_pos hj', basis_q d _ hi',
          basis_p d _ hj', D_D_neighbor d B hd _ _ hi' hj']
        simp only [diag, if_pos hi']
      · rw [leftIndex, if_pos hi', rightIndex, if_neg hj', if_pos hj, basis_q d _ hi',
          basis_w d _ (by omega), D_W d B hd, if_neg (by omega)]
      · omega
      · rw [leftIndex, if_neg hi', if_pos hi, rightIndex, if_neg hj', if_pos hj,
          basis_x d _ (by omega), basis_w d _ (by omega), e_W d B hd,
          Nat.mod_eq_of_lt (by omega : i.val-d<d), Nat.mod_eq_of_lt (by omega : j.val-d<d)]
        simp only [diag, if_neg hi', if_pos hi]
        have he : i.val-d=j.val-d ↔ i.val=j.val := by omega
        simp only [he]
    · rw [Yearly _ (by omega)]
      by_cases hi : i.val < 2*d
      · rw [hearly (leftIndex d h i) (j.val-2*d) ((Xcentral _ hi).trans_le (by omega))
          (nearly' j (by omega)), if_neg (by omega)]
      · rw [leftIndex, if_neg (by omega), if_neg hi, hsym]
        change pair (toeplitz a) _ _ = _
        rw [basis_v d (j.val-2*d),
          show i.val-2*d+h+4*d = (h+(i.val-2*d))+4*d by omega, basis_v,
          V_pair_border d h B hd a ha (nearly' j (by omega)) (nearly' i (by omega)) (by omega)]
        simp only [diag, if_neg (show ¬i.val < d by omega), if_neg hi]
        have he : j.val-2*d=i.val-2*d ↔ i.val=j.val := by omega
        simp only [he]
  have htri : L.IsLowerTriangular := by
    intro i j hij
    change i.val < j.val at hij
    rw [hL i j hij.le, if_neg (by omega)]
  have hdiag : L.det = (-1)^d * (-(a (4*d+h)-predicted d B (4*d+h : ℕ)))^h := by
    rw [Matrix.det_of_isLowerTriangular L htri]
    simp_rw [hL _ _ le_rfl]
    simp only [ite_true]
    rw [Fin.prod_univ_eq_prod_range diag]
    dsimp only [t]
    rw [show 2*d+h=d+(d+h) by omega, Finset.prod_range_add, Finset.prod_range_add]
    have p₁ : ∀ i ∈ Finset.range d, diag i = -1 := by
      intro i hi
      simp [diag, Finset.mem_range.mp hi]
    have p₂ : ∀ i ∈ Finset.range d, diag (d+i) = 1 := by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      unfold diag
      rw [if_neg (by omega), if_pos (by omega)]
    have p₃ : ∀ i ∈ Finset.range h, diag (d+(d+i)) =
        -(a (4*d+h)-predicted d B (4*d+h : ℕ)) := by
      intro i _
      unfold diag
      rw [if_neg (by omega), if_neg (by omega)]
    rw [Finset.prod_congr rfl p₁, Finset.prod_congr rfl p₂, Finset.prod_congr rfl p₃]
    simp
  exact ⟨hY, hdiag⟩

private def period (r : ℕ) : ℕ := 2*r+1

private theorem realize {n : ℕ} (a : ℕ → ℤ) (hzero : a 0 = 1)
    (hb : ∀ k, 0 < k → k < n → 1 ≤ a k ∧ a k < n)
    (hinj : ∀ k u, 0 < k → 0 < u → k < n → u < n → a k = a u → k = u) :
    ∃ σ : Equiv.Perm (Fin (n-1)),
        toep σ = Matrix.of (fun i j : Fin n => toeplitz a i j) := by
  let f : Fin (n-1) → Fin (n-1) := fun k =>
    ⟨(a (k.val+1)-1).toNat, by
      have := k.isLt
      obtain ⟨ha, ha'⟩ := hb (k.val+1) (by omega) (by omega)
      omega⟩
  have hf (k : Fin (n-1)) : ((f k).val : ℤ) + 1 = a (k.val+1) := by
    change (↑(a (k.val+1)-1).toNat : ℤ)+1 = _
    have := k.isLt
    obtain ⟨ha, _⟩ := hb (k.val+1) (by omega) (by omega)
    omega
  have f_inj : Function.Injective f := by
    intro i j he
    have hi := i.isLt
    have hj := j.isLt
    have he' : a (i.val+1) = a (j.val+1) := by rw [← hf, ← hf, he]
    apply Fin.ext
    have := hinj (i.val+1) (j.val+1) (by omega) (by omega) (by omega) (by omega) he'
    omega
  let σ := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨f_inj, rfl⟩)
  refine ⟨σ, ?_⟩
  ext i j
  have hi := i.isLt
  have hj := j.isLt
  let k := ((i.val:ℤ)-j.val).natAbs
  have hk : k < n := by dsimp [k]; omega
  have hd : ((j.val:ℤ)-i.val).natAbs = k := by
    simp only [k, show (j.val:ℤ)-i.val = -((i.val:ℤ)-j.val) by ring, Int.natAbs_neg]
  change (if k=0 then 1 else if h : k-1<n-1 then ((σ ⟨k-1,h⟩).val : ℤ)+1 else 0) =
    a (((j.val:ℤ)-i.val).natAbs)
  rw [hd]
  by_cases hz : k=0
  · simp [hz, hzero]
  · rw [if_neg hz, dif_pos (by omega)]
    change ((f ⟨k-1,_⟩).val : ℤ)+1 = a k
    rw [hf, show k-1+1=k by omega]


private def joinRow {t : ℕ} (v : Matrix (Fin 1) (Fin t) ℤ) :
    Matrix (Fin 1) (Fin t ⊕ Fin t) ℤ :=
  Matrix.of fun i j => j.elim (v i) (fun _ => 0)

/-- The H2 column swap leaves a scalar and two diagonal blocks. -/
private theorem det_odd_blocks {t : ℕ} (A L : Matrix (Fin t) (Fin t) ℤ)
    (v : Matrix (Fin 1) (Fin t) ℤ) (b : ℤ) :
    (Matrix.fromBlocks (Matrix.of fun (_ _ : Fin 1) => b)
      (joinRow v) (joinRow v).transpose (Matrix.fromBlocks A L L.transpose 0)).det =
        (-1)^t * L.det^2 * b := by
  let J : Matrix (Fin t ⊕ Fin t) (Fin t ⊕ Fin t) ℤ := Matrix.fromBlocks 0 1 1 0
  let P : Matrix (Fin t ⊕ Fin t) (Fin t ⊕ Fin t) ℤ := Matrix.fromBlocks 1 0 1 1
  have hp : P.det = 1 := by simp [P]
  have hjp : J * P = Matrix.fromBlocks (1 : Matrix (Fin t) (Fin t) ℤ) 1 1 0 := by
    simp [J, P, Matrix.fromBlocks_multiply]
  have hj : J.det = (-1)^t := by
    calc
      J.det = (J * P).det := by rw [Matrix.det_mul, hp, mul_one]
      _ = (-1)^t := by
        rw [hjp, Matrix.det_fromBlocks_one₁₁, Matrix.one_mul, zero_sub, Matrix.det_neg]
        simp
  let S : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ => b
  let G := Matrix.fromBlocks S (joinRow v) (joinRow v).transpose
    (Matrix.fromBlocks A L L.transpose 0)
  let J' := Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℤ) 0 0 J
  have hJ' : J'.det = (-1)^t := by simp [J', hj]
  let B := Matrix.fromBlocks (Matrix.fromBlocks S 0 v.transpose L)
    (Matrix.of fun i j => i.elim (fun k => v k j) (fun k => A k j))
    0 L.transpose
  have hmul : (G * J').submatrix (Equiv.sumAssoc _ _ _) (Equiv.sumAssoc _ _ _) = B := by
    have hv (i : Fin 1) (j : Fin t) :
        (joinRow v * J) i (.inl j) = 0 ∧ (joinRow v * J) i (.inr j) = v i j := by
      simp [Matrix.mul_apply, Fintype.sum_sum_type, J, joinRow, Matrix.one_apply]
    have hA : Matrix.fromBlocks A L L.transpose 0 * J =
        Matrix.fromBlocks L A 0 L.transpose := by simp [J, Matrix.fromBlocks_multiply]
    ext i j : 1
    rcases i with (i|i)|i <;> rcases j with (j|j)|j <;>
      simp [G, J', Matrix.fromBlocks_multiply, B, hA, hv] <;>
      simp [joinRow]
  have hb : B.det = L.det^2 * b := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂, Matrix.det_transpose]
    have hs : S.det = b := by simp [S, Matrix.det_unique]
    rw [hs]
    ring
  have hg := congrArg Matrix.det hmul
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_mul, hJ', hb] at hg
  have hpow : ((-1 : ℤ)^t)^2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  change G.det = _
  calc
    G.det = (G.det * (-1)^t) * (-1)^t := by
      rw [mul_assoc, ← pow_two, hpow, mul_one]
    _ = _ := by rw [hg]; ring

set_option maxHeartbeats 2000000 in
private theorem odd_border (d h : ℕ) (B : ℤ → ℤ) (hd : 0 < d) (a : ℕ → ℤ)
    (ha : ∀ k < 4*d+h, a k = predicted d B k)
    (hδ : let δ := a (4*d+h)-predicted d B (4*d+h : ℕ); δ = 1 ∨ δ = -1)
    (y : Vec) (hy : supported y 0 (4*d+2*h)) (htop : y (4*d+2*h) = 1)
    (horth : ∀ j < 2*d+h, pair (toeplitz a) y (basisVec d (rightIndex d j)) = 0) :
    (Matrix.of (fun i j : Fin (4*d+2*h+1) => toeplitz a i j)).det =
      (-1)^h * pair (toeplitz a) y y := by
  classical
  let n := 4*d+2*h
  let t := 2*d+h
  let v (i : ℕ) := if i < n then basisVec d i else y
  have hv (i : Fin (n+1)) : supported (v i) 0 i := by
    have := i.isLt
    unfold v
    split_ifs with hi
    · exact basis_supported d i
    · exact hy.weaken le_rfl (by omega)
  let T : Matrix (Fin (n+1)) (Fin (n+1)) ℤ := Matrix.of fun i j => toeplitz a i j
  let U : Matrix (Fin (n+1)) (Fin (n+1)) ℤ := Matrix.of fun i j => v i j
  have hU : U.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular U ?_]
    · apply Finset.prod_eq_one
      intro i _
      have := i.isLt
      change v i i = 1
      unfold v
      split_ifs with hi
      · exact basis_top d i hd
      · rwa [show i.val = n by omega]
    · intro i j hij
      change i.val < j.val at hij
      apply Finsupp.notMem_support_iff.mp
      intro hh
      exact (not_le_of_gt hij) (hv i j hh).2
  have hmat (i j : Fin (n+1)) : (U*T*U.transpose) i j = pair (toeplitz a) (v i) (v j) := by
    rw [pair_matrix _ _ _ (n := n+1)
      (fun k hk => ((hv i k hk).2).trans_lt i.isLt)
      (fun k hk => ((hv j k hk).2).trans_lt j.isLt)]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, U, T, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  let E : Fin 1 ⊕ (Fin t ⊕ Fin t) ≃ Fin (n+1) :=
    (Equiv.sumComm _ _).trans ((Equiv.sumCongr (gramOrder d h) (Equiv.refl _)).trans finSumFinEquiv)
  have hleft (i : Fin t) : leftIndex d h i < n := ((gramOrder d h) (.inl i)).isLt
  have hright (i : Fin t) : rightIndex d i < n := ((gramOrder d h) (.inr i)).isLt
  have hE0 (i : Fin 1) : v (E (.inl i)) = y := by
    have : i.val = 0 := by have := i.isLt; omega
    change v (n+i.val) = y
    simp [v]
  have hEX (i : Fin t) : v (E (.inr (.inl i))) = basisVec d (leftIndex d h i) := by
    change v (leftIndex d h i) = _
    simp [v, hleft i]
  have hEY (i : Fin t) : v (E (.inr (.inr i))) = basisVec d (rightIndex d i) := by
    change v (rightIndex d i) = _
    simp [v, hright i]
  let g (i j : ℕ) := pair (toeplitz a) (basisVec d i) (basisVec d j)
  let A : Matrix (Fin t) (Fin t) ℤ := Matrix.of fun i j => g (leftIndex d h i) (leftIndex d h j)
  let L : Matrix (Fin t) (Fin t) ℤ := Matrix.of fun i j => g (leftIndex d h i) (rightIndex d j)
  let u : Matrix (Fin 1) (Fin t) ℤ :=
    Matrix.of fun _ j => pair (toeplitz a) y (basisVec d (leftIndex d h j))
  obtain ⟨hY, hL⟩ := even_blocks d h B hd a ha
  change L.det = _ at hL
  have hblock : (U*T*U.transpose).submatrix E E =
      Matrix.fromBlocks (Matrix.of fun (_ _ : Fin 1) => pair (toeplitz a) y y)
        (joinRow u) (joinRow u).transpose (Matrix.fromBlocks A L L.transpose 0) := by
    ext i j : 1
    rcases i with i|(i|i) <;> rcases j with j|(j|j) <;>
      rw [Matrix.submatrix_apply, hmat]
    all_goals simp only [hE0, hEX, hEY, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.transpose_apply, joinRow, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.zero_apply, A, L, u, g]
    · exact horth _ j.isLt
    · exact pair_symm _ (toeplitz_symm a) _ _
    · rw [pair_symm _ (toeplitz_symm a)]
      exact horth _ i.isLt
    · exact pair_symm _ (toeplitz_symm a) _ _
    · exact hY i j
  have hdet := congrArg Matrix.det hblock
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, hU, one_mul, mul_one, det_odd_blocks, hL] at hdet
  change T.det = _
  rw [hdet]
  have hs (k : ℕ) : ((-1 : ℤ)^k)^2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  change a (4*d+h)-predicted d B (4*d+h : ℕ) = 1 ∨
    a (4*d+h)-predicted d B (4*d+h : ℕ) = -1 at hδ
  rcases hδ with hδ|hδ <;> rw [hδ] <;>
    simp [t, pow_add, pow_mul (-1 : ℤ) 2 d, mul_pow, hs]

private theorem pair_add_left (K : Kernel) (u v w : Vec) :
    pair K (u+v) w = pair K u w + pair K v w :=
  Finsupp.sum_add_index' (by simp) (fun _ _ _ => add_mul ..)

private theorem pair_add_right (K : Kernel) (u v w : Vec) :
    pair K u (v+w) = pair K u v + pair K u w := by
  unfold pair
  have hh (i : ℕ) :
      (v+w).sum (fun j y => K i j*y) =
        v.sum (fun j y => K i j*y) + w.sum (fun j y => K i j*y) :=
    Finsupp.sum_add_index' (by simp) (fun _ _ _ => mul_add ..)
  simp only [hh, mul_add]
  exact Finset.sum_add_distrib

private theorem pair_single_left (K : Kernel) (i : ℕ) (x : ℤ) (v : Vec) :
    pair K (Finsupp.single i x) v = x * pair K (e i) v := by
  simp [pair, e, Finsupp.sum_single_index]

private theorem pair_single_right (K : Kernel) (u : Vec) (j : ℕ) (y : ℤ) :
    pair K u (Finsupp.single j y) = pair K u (e j) * y := by
  simp only [pair, e, Finsupp.sum_single_index, mul_zero, mul_one]
  simp only [Finsupp.sum, Finset.sum_mul, mul_assoc]

private def ofTerms : List (ℕ × ℤ) → Vec
  | [] => 0
  | (i,x)::l => Finsupp.single i x + ofTerms l

private def termPair (K : Kernel) (u v : List (ℕ × ℤ)) : ℤ :=
  (u.map fun (i,x) => x * (v.map fun (j,y) => K i j * y).sum).sum

private theorem pair_ofTerms (K : Kernel) (u v : List (ℕ × ℤ)) :
    pair K (ofTerms u) (ofTerms v) = termPair K u v := by
  have hv (i : ℕ) : pair K (e i) (ofTerms v) = (v.map fun (j,y) => K i j*y).sum := by
    induction v with
    | nil => simp [ofTerms, pair]
    | cons p l ih =>
      obtain ⟨j,y⟩ := p
      simp [ofTerms, pair_add_right, pair_single_right, pair_e, ih]
  induction u with
  | nil => simp [ofTerms, termPair, pair]
  | cons p l ih =>
    obtain ⟨i,x⟩ := p
    simp [ofTerms, pair_add_left, pair_single_left, hv, ih, termPair]

private def valueTerms (l : List (ℕ × ℤ)) (k : ℕ) : ℤ :=
  (l.map fun (i,x) => if i=k then x else 0).sum

private theorem ofTerms_apply (l : List (ℕ × ℤ)) (k : ℕ) :
    ofTerms l k = valueTerms l k := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨i,x⟩ := p
    simp [ofTerms, valueTerms, Finsupp.single_apply, ih]

private theorem ofTerms_support {l : List (ℕ × ℤ)} {n : ℕ}
    (hl : ∀ p ∈ l, p.1 ≤ n) : supported (ofTerms l) 0 n := by
  intro k hk
  refine ⟨Nat.zero_le _, ?_⟩
  by_contra h
  have he : valueTerms l k = 0 := by
    unfold valueTerms
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
    exact if_neg (by have := hl p hp; omega)
  exact (Finsupp.mem_support_iff.mp hk) ((ofTerms_apply l k).trans he)

private def dTerms (d i : ℕ) : List (ℕ × ℤ) := [(i+d,1),(i,-1)]
private def wTerms (d i : ℕ) : List (ℕ × ℤ) := [(i+3*d,1),(i+2*d,-1),(i+d,-1),(i,1)]
private def vTerms (d i : ℕ) : List (ℕ × ℤ) := [(i+4*d,1),(i+3*d,-2),(i+d,2),(i,-1)]

private theorem dTerms_eq (d i : ℕ) : ofTerms (dTerms d i) = D d i := by
  simp [dTerms, ofTerms, D, e, sub_eq_add_neg]

private theorem wTerms_eq (d i : ℕ) : ofTerms (wTerms d i) = W d i := by
  have hh : i+2*d+d = i+3*d := by omega
  simp [wTerms, ofTerms, W, D, e, sub_eq_add_neg, hh]
  abel

private theorem vTerms_eq (d i : ℕ) : ofTerms (vTerms d i) = V d i := by
  have hh : i+d+3*d = i+4*d := by omega
  have hh' : i+d+2*d = i+3*d := by omega
  have hh'' : i+d+d = i+2*d := by omega
  have two (j : ℕ) : Finsupp.single j (2 : ℤ) = e j + e j := by
    rw [show (2:ℤ)=1+1 by decide, Finsupp.single_add]
    rfl
  rw [V, ← wTerms_eq, ← wTerms_eq]
  simp [vTerms, wTerms, ofTerms, hh, hh', hh'', two, e, sub_eq_add_neg]
  abel

private def isotropicTerms (d j : ℕ) : List (ℕ × ℤ) :=
  if j < d then dTerms d j else if j < 2*d then wTerms d (j-d) else vTerms d (j-2*d)

private theorem isotropicTerms_eq (d j : ℕ) :
    ofTerms (isotropicTerms d j) = basisVec d (rightIndex d j) := by
  by_cases h₁ : j < d
  · rw [isotropicTerms, rightIndex, if_pos h₁, if_pos h₁, dTerms_eq, basis_p d _ h₁]
  · by_cases h₂ : j < 2*d
    · rw [isotropicTerms, rightIndex, if_neg h₁, if_neg h₁, if_pos h₂, if_pos h₂,
        wTerms_eq, basis_w d _ (by omega)]
    · rw [isotropicTerms, rightIndex, if_neg h₁, if_neg h₁, if_neg h₂, if_neg h₂,
        vTerms_eq, basis_v]

private def listed (tail : List ℤ) (i : ℕ) : ℤ :=
  if i = 0 then 1 else tail[i-1]?.getD 0

private def smallWitness (n : ℕ) : Prop :=
  ∃ σ : Equiv.Perm (Fin (n-1)),
    (toep (n:=n) σ).det.natAbs = 1 ∨ (toep (n:=n) σ).det.natAbs = 3

private theorem abs_signed (h : ℕ) (b : ℤ) : (((-1:ℤ)^h)*b).natAbs = b.natAbs := by
  rw [Int.natAbs_mul, Int.natAbs_pow]
  simp

/-- A finite border certificate consists of the coefficient permutation and a sparse
last basis row. Its pairings and squared norm are checked by integer arithmetic. -/
private theorem finite_border (d h : ℕ) (B : ℤ → ℤ) (hd : 0 < d)
    (cs : List ℤ) (ys : List (ℕ × ℤ)) (b : ℤ)
    (hlen : cs.length = 4*d+2*h)
    (hperm : cs.Nodup)
    (hb : ∀ k : Fin cs.length, 1 ≤ cs[k.val] ∧ cs[k.val] < (cs.length : ℤ)+1)
    (ha : ∀ k : Fin (4*d+h), listed cs k = predicted d B k)
    (hδ : let δ := listed cs (4*d+h)-predicted d B (4*d+h : ℕ); δ = 1 ∨ δ = -1)
    (hys : ys.all (fun p => p.1 ≤ 4*d+2*h) = true)
    (hyt : valueTerms ys (4*d+2*h) = 1)
    (hy : ∀ j : Fin (2*d+h), termPair (toeplitz (listed cs)) ys (isotropicTerms d j) = 0)
    (hnorm : termPair (toeplitz (listed cs)) ys ys = b)
    (habs : b.natAbs = 1 ∨ b.natAbs = 3) :
    smallWitness (4*d+2*h+1) := by
  let a := listed cs
  have hv (k : ℕ) (hk : 0 < k) (hk' : k < 4*d+2*h+1) :
      a k = cs[k-1]'(by omega) := by simp [a, listed, if_neg (by omega : k ≠ 0),
        List.getElem?_eq_getElem (by omega : k-1 < cs.length)]
  obtain ⟨σ, hσ⟩ := realize (n := 4*d+2*h+1) a (by simp [a, listed])
    (fun k hk hk' => by rw [hv k hk hk']; exact_mod_cast (by
      simpa only [hlen, Nat.cast_add, Nat.cast_one] using hb ⟨k-1, by omega⟩ :
      1 ≤ cs[k-1] ∧ cs[k-1] < ((4*d+2*h+1 : ℕ) : ℤ)))
    (fun k j hk hj hk' hj' he => by
      rw [hv k hk hk', hv j hj hj'] at he
      have := hperm.getElem_inj_iff.mp he
      omega)
  refine ⟨σ, ?_⟩
  have hd' := odd_border d h B hd a (fun k hk => ha ⟨k,hk⟩) hδ (ofTerms ys)
    (ofTerms_support (fun p hp => of_decide_eq_true (List.all_eq_true.mp hys p hp)))
    (by rw [ofTerms_apply, hyt]) (fun j hj => by
      rw [← isotropicTerms_eq, pair_ofTerms]
      exact hy ⟨j,hj⟩)
  rw [hσ, hd', abs_signed, pair_ofTerms, hnorm]
  exact habs

private def tableBase (bs : List ℤ) (j : ℤ) : ℤ :=
  bs[(j-1).toNat]?.getD 0

private def borderError (d h : ℕ) (J : ℤ) (k : ℕ) : ℤ :=
  if k = 4*d+h then -1 else if k = 4*d+2*h then -J else 0

private theorem actual_error (d h : ℕ) (B : ℤ → ℤ) (hd : 0 < d) (J : ℤ) (a : ℕ → ℤ)
    (ha : ∀ k ≤ 4*d+2*h, a k = predicted d B k + borderError d h J k)
    (i j : ℕ) (hk : ((j:ℤ)-i).natAbs ≤ 4*d+2*h) :
    toeplitz a i j = prediction d B i j + borderError d h J ((j:ℤ)-i).natAbs := by
  rw [toeplitz, ha _ hk, prediction, Int.natCast_natAbs]
  by_cases hs : 0 ≤ (j:ℤ)-i
  · rw [abs_of_nonneg hs]
  · rw [abs_of_neg (by omega), predicted_even d B (by exact_mod_cast hd)]

private theorem V_support_points (d i k : ℕ) (hk : k ∈ (V d i).support) :
    k = i ∨ (i+d ≤ k ∧ k ≤ i+3*d) ∨ k = i+4*d := by
  by_contra hh
  have h₁ : i+4*d ≠ k := by omega
  have h₂ : i+3*d ≠ k := by omega
  have h₃ : i+d ≠ k := by omega
  have h₄ : i ≠ k := by omega
  -- Evaluate the four entries away from their support.
  have hz : V d i k = 0 := by
    rw [← vTerms_eq, ofTerms_apply]
    simp [valueTerms, vTerms, h₁, h₂, h₃, h₄]
  exact (Finsupp.mem_support_iff.mp hk) hz

private theorem e_V_error (d h : ℕ) (B : ℤ → ℤ) (hd : 0 < d) (hh : h < d)
    (J : ℤ) (a : ℕ → ℤ)
    (ha : ∀ k ≤ 4*d+2*h, a k = predicted d B k + borderError d h J k)
    (r j : ℕ) (hr : r < 4*d) (hj : j ≤ 2*h) :
    pair (toeplitz a) (e r) (V d j) = borderError d h J (4*d+j-r) := by
  let c := borderError d h J (4*d+j-r)
  have heq : pair (toeplitz a) (e r) (V d j) =
      pair (fun k l => prediction d B k l + (if k=r ∧ l=j+4*d then c else 0))
        (e r) (V d j) := by
    apply pair_congr
    intro k hk l hl
    have he := e_supported r k hk
    have hl' := V_supported d j l hl
    have he' : k = r := by omega
    subst k
    rw [actual_error d h B hd J a ha _ _ (by omega)]
    congr 1
    by_cases ht : l = j+4*d
    · subst l
      simp only [and_self, if_true, c]
      congr 1
      omega
    · have hp := V_support_points d j l hl
      rw [if_neg (by simp [ht])]
      unfold borderError
      rw [if_neg (by omega), if_neg (by omega)]
  rw [heq, pair_add_kernel, pair_V d B hd, zero_add, pair_corner, e_top, V_top d j hd]
  simp [c]

private theorem V_V_error (d h : ℕ) (B : ℤ → ℤ) (hd : 0 < d) (hh₀ : 0 < h) (hh : h < d)
    (J : ℤ) (a : ℕ → ℤ)
    (ha : ∀ k ≤ 4*d+2*h, a k = predicted d B k + borderError d h J k)
    (i j : ℕ) (hij : i ≤ j) (hj : j ≤ 2*h) :
    pair (toeplitz a) (V d i) (V d j) = -borderError d h J (4*d+j-i) := by
  let c := borderError d h J (4*d+j-i)
  have heq : pair (toeplitz a) (V d i) (V d j) =
      pair (fun k l => prediction d B k l + (if k=i ∧ l=j+4*d then c else 0))
        (V d i) (V d j) := by
    apply pair_congr
    intro k hk l hl
    have hk' := V_supported d i k hk
    have hl' := V_supported d j l hl
    rw [actual_error d h B hd J a ha _ _ (by omega)]
    congr 1
    by_cases ht : k = i ∧ l = j+4*d
    · obtain ⟨rfl,rfl⟩ := ht
      rw [if_pos ⟨rfl,rfl⟩]
      unfold c
      congr 1
      omega
    · have hp := V_support_points d i k hk
      have hq := V_support_points d j l hl
      rw [if_neg ht]
      unfold borderError
      rw [if_neg (by omega), if_neg (by omega)]
  rw [heq, pair_add_kernel, pair_V d B hd, zero_add, pair_corner,
    V_bottom d i hd, V_top d j hd]
  ring

private def rowSlope (d : ℕ) (B : ℤ → ℤ) (x j : ℕ) : ℤ :=
  let k := ((j:ℤ)-x) % d
  B k - B ((d:ℤ)-k)

private theorem e_D_central (d : ℕ) (B : ℤ → ℤ) (hd : 0 < d) (x j : ℕ)
    (hx : x < d) (hj : j < d) (m : ℕ) (hm : m = 0 ∨ m = 1) :
    pair (prediction d B) (e x) (D d (j+m*d)) =
      if x=j then (m:ℤ) else rowSlope d B x j := by
  simp only [D, pair_sub_right, pair_e, prediction, Nat.cast_add, Nat.cast_mul]
  let k : ℤ := (j:ℤ)-x
  have hz : k % d = 0 ↔ x=j := by
    dsimp [k]
    rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero,
      Int.emod_eq_of_lt (by omega) (by omega : (j:ℤ)<d),
      Int.emod_eq_of_lt (by omega) (by omega : (x:ℤ)<d)]
    omega
  rw [show (j:ℤ)+m*d+d-x = k+((m:ℤ)+1)*d by dsimp [k]; ring,
    show (j:ℤ)+m*d-x = k+(m:ℤ)*d by dsimp [k]; ring]
  rw [predicted_shift d B (by omega), predicted_shift d B (by omega)]
  by_cases he : x=j
  · subst j
    have hk : k=0 := by dsimp [k]; omega
    have hm' : m = 0 ∨ m = 1 := hm
    rcases hm' with rfl|rfl <;> norm_num [hk, profile]
  · simp only [if_neg (mt hz.mp he), if_neg he, rowSlope, k]
    ring

private theorem pair_sum_left {α : Type*} (K : Kernel) (s : Finset α)
    (u : α → Vec) (v : Vec) : pair K (∑ j ∈ s, u j) v = ∑ j ∈ s, pair K (u j) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pair]
  | insert j s hj ih => simp [hj, pair_add_left, ih]

private theorem pair_sum_right {α : Type*} (K : Kernel) (s : Finset α)
    (u : Vec) (v : α → Vec) : pair K u (∑ j ∈ s, v j) = ∑ j ∈ s, pair K u (v j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pair]
  | insert j s hj ih => simp [hj, pair_add_right, ih]

private theorem pair_smul_left (K : Kernel) (c : ℤ) (u v : Vec) :
    pair K (c • u) v = c * pair K u v := by
  unfold pair
  rw [Finsupp.sum_smul_index]
  · simp [Finsupp.sum, Finset.mul_sum, mul_assoc]
  · simp

private theorem pair_smul_right (K : Kernel) (c : ℤ) (u v : Vec) :
    pair K u (c • v) = c * pair K u v := by
  unfold pair
  have hm (i : ℕ) : (c • v).sum (fun j y => K i j*y) =
      c * v.sum (fun j y => K i j*y) := by
    rw [Finsupp.sum_smul_index]
    · simp [Finsupp.sum, Finset.mul_sum, mul_left_comm]
    · simp
  simp only [hm]
  simp [Finsupp.sum, Finset.mul_sum, mul_left_comm]

private theorem supported.add {u v : Vec} {a b : ℕ}
    (hu : supported u a b) (hv : supported v a b) : supported (u+v) a b := by
  intro k hk
  by_cases hm : k ∈ u.support
  · exact hu k hm
  · apply hv k
    rw [Finsupp.mem_support_iff] at hk ⊢
    simpa [Finsupp.notMem_support_iff.mp hm] using hk

private theorem supported.smul {u : Vec} {a b : ℕ}
    (hu : supported u a b) (c : ℤ) : supported (c • u) a b := by
  intro k hk
  apply hu k
  rw [Finsupp.mem_support_iff] at hk ⊢
  intro hz
  simp [hz] at hk

private theorem supported.sum {α : Type*} (s : Finset α) (v : α → Vec) {a b : ℕ}
    (hv : ∀ j ∈ s, supported (v j) a b) : supported (∑ j ∈ s, v j) a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supported]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (hv j (Finset.mem_insert_self _ _)).add
      (ih fun x hx => hv x (Finset.mem_insert_of_mem hx))

set_option maxHeartbeats 3000000 in
/-- Two deviations in the predicted moments give the specialization of the
odd bordering identity used by the tiles. -/
private theorem sparse_border (d h : ℕ) (B : ℤ → ℤ) (hh₀ : 0 < h) (hh : h < d)
    (J : ℤ) (a : ℕ → ℤ)
    (ha : ∀ k ≤ 4*d+2*h, a k = predicted d B k + borderError d h J k)
    (hunit : ∀ k : ℤ, 0 < k → k < d → (B k-B ((d:ℤ)-k))^2 = 1) :
    (Matrix.of (fun i j : Fin (4*d+2*h+1) => toeplitz a i j)).det =
      (-1)^h * (2*(d:ℤ)-1-2*J) := by
  classical
  have hd : 0 < d := by omega
  let K := toeplitz a
  let P := prediction d B
  have sym (u v : Vec) : pair K u v = pair K v u := pair_symm _ (toeplitz_symm a) _ _
  let y₀ := V d (2*h) - J • V d h
  let c (j : ℕ) := if j=h then (1:ℤ) else rowSlope d B h j
  let q := fun j => D d (j+d)
  let Q := ∑ j ∈ range d, c j • q j
  let z := e h + Q
  let y := y₀ + z
  have dy₀ : y₀ = V d (2*h) - J • V d h := rfl
  have dc (j : ℕ) : c j = if j=h then (1:ℤ) else rowSlope d B h j := rfl
  have dq (j : ℕ) : q j = D d (j+d) := rfl
  have dQ : Q = ∑ j ∈ range d, c j • q j := rfl
  have dz : z = e h + Q := rfl
  have dy : y = y₀ + z := rfl
  have hagree (k : ℕ) (hk : k < 4*d+h) : a k = predicted d B k := by
    rw [ha _ (by omega), borderError, if_neg (by omega), if_neg (by omega), add_zero]
  have central {u v : Vec} (hu : supported u 0 (4*d-1)) (hv : supported v 0 (4*d-1)) :
      pair K u v = pair P u v :=
    pair_agrees d B hd a _ hagree hu hv (by omega)
  have es (i : ℕ) (hi : i < 4*d) : supported (e i) 0 (4*d-1) :=
    (e_supported i).weaken (by omega) (by omega)
  have ps (i : ℕ) (hi : i < d) : supported (D d i) 0 (4*d-1) :=
    (D_supported d i).weaken (by omega) (by omega)
  have qs (i : ℕ) (hi : i < d) : supported (q i) 0 (4*d-1) :=
    (D_supported d (i+d)).weaken (by omega) (by omega)
  have ws (i : ℕ) (hi : i < d) : supported (W d i) 0 (4*d-1) :=
    (W_supported d i).weaken (by omega) (by omega)
  have zs : supported z 0 (4*d-1) :=
    (es h (by omega)).add (supported.sum _ _ fun j hj =>
      (qs j (Finset.mem_range.mp hj)).smul _)
  have y₀e (i : ℕ) (hi : i < 4*d) : pair K y₀ (e i) = if i=h then -1 else 0 := by
    rw [sym y₀, dy₀, pair_sub_right, pair_smul_right,
      e_V_error d h B hd hh J a ha i _ hi (by omega),
      e_V_error d h B hd hh J a ha i _ hi (by omega)]
    unfold borderError
    split_ifs <;> omega
  have y₀V (i : ℕ) (hi : i < h) : pair K y₀ (V d i) = 0 := by
    rw [sym y₀, dy₀, pair_sub_right, pair_smul_right,
      V_V_error d h B hd hh₀ hh J a ha i _ (by omega) (by omega),
      V_V_error d h B hd hh₀ hh J a ha i _ (by omega) (by omega)]
    unfold borderError
    split_ifs <;> omega
  have y₀norm : pair K y₀ y₀ = -2*J := by
    have hh₁ := V_V_error d h B hd hh₀ hh J a ha h (2*h) (by omega) (by omega)
    have hh₂ := V_V_error d h B hd hh₀ hh J a ha h h le_rfl (by omega)
    have hh₃ := V_V_error d h B hd hh₀ hh J a ha (2*h) (2*h) le_rfl le_rfl
    rw [borderError, if_pos (by omega)] at hh₁
    rw [borderError, if_neg (by omega), if_neg (by omega)] at hh₂ hh₃
    simp only [y₀, pair_sub_left, pair_sub_right, pair_smul_left, pair_smul_right]
    rw [sym (V d (2*h)) (V d h), hh₁, hh₂, hh₃]
    ring
  have yeD (j : ℕ) (hj : j < d) : pair K y₀ (D d j) = if j=h then 1 else 0 := by
    rw [D, pair_sub_right, y₀e _ (by omega), y₀e _ (by omega), if_neg (by omega)]
    split_ifs <;> decide
  have yeq (j : ℕ) (hj : j < d) : pair K y₀ (q j) = 0 := by
    rw [dq, D, pair_sub_right, y₀e _ (by omega), y₀e _ (by omega),
      if_neg (by omega), if_neg (by omega)]
    decide
  have yeW (j : ℕ) (hj : j < d) : pair K y₀ (W d j) = if j=h then -1 else 0 := by
    rw [W, pair_sub_right, yeD j hj, D, pair_sub_right, y₀e _ (by omega),
      y₀e _ (by omega), if_neg (by omega), if_neg (by omega)]
    split_ifs <;> decide
  have zd (j : ℕ) (hj : j < d) : pair K z (D d j) = if j=h then -1 else 0 := by
    rw [dz, pair_add_left, central (es h (by omega)) (ps j hj)]
    have hx := e_D_central d B hd h j hh hj 0 (Or.inl rfl)
    simp only [Nat.zero_mul, add_zero, Nat.cast_zero] at hx
    change pair P (e h) (D d j) = _ at hx
    rw [hx, dQ, pair_sum_left]
    have hsum : (∑ i ∈ range d, pair K (c i • q i) (D d j)) = -c j := by
      simp only [pair_smul_left]
      calc
        _ = ∑ i ∈ range d, if i=j then -c j else 0 := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [central (qs i (Finset.mem_range.mp hi)) (ps j hj)]
          change c i * pair P (D d (i+d)) (D d j) = _
          rw [D_D_neighbor d B hd i j (Finset.mem_range.mp hi) hj]
          split_ifs with he <;> simp [he]
        _ = _ := by simp [hj]
    rw [hsum]
    by_cases he : j=h
    · subst j
      simp [c]
    · simp [c, he, Ne.symm he]
  have zw (j : ℕ) (hj : j < d) : pair K z (W d j) = if j=h then 1 else 0 := by
    rw [dz, pair_add_left, central (es h (by omega)) (ws j hj)]
    change pair (prediction d B) (e h) (W d j) + _ = _
    rw [e_W d B hd, Nat.mod_eq_of_lt hh, Nat.mod_eq_of_lt hj, dQ, pair_sum_left]
    have hz : (∑ i ∈ range d, pair K (c i • q i) (W d j)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [pair_smul_left, central (qs i (Finset.mem_range.mp hi)) (ws j hj)]
      change c i * pair (prediction d B) (D d (i+d)) (W d j) = _
      rw [D_W d B hd, mul_zero]
    simp [hz, eq_comm]
  have horth (j : ℕ) (hj : j < 2*d+h) : pair K y (basisVec d (rightIndex d j)) = 0 := by
    rw [dy, pair_add_left]
    by_cases h₁ : j < d
    · rw [rightIndex, if_pos h₁, basis_p d _ h₁, yeD j h₁, zd j h₁]
      split_ifs <;> decide
    · by_cases h₂ : j < 2*d
      · rw [rightIndex, if_neg h₁, if_pos h₂, basis_w d _ (by omega),
          yeW _ (by omega), zw _ (by omega)]
        split_ifs <;> decide
      · rw [rightIndex, if_neg h₁, if_neg h₂, basis_v, y₀V _ (by omega), zero_add]
        rw [pair_agrees d B hd a _ hagree
          (zs.weaken le_rfl (by omega : 4*d-1 ≤ 4*d+h-1))
          ((V_supported d (j-2*d)).weaken (by omega) (by omega)) (by omega),
          pair_V d B hd]
  have cq (j : ℕ) (hj : j < d) : pair K (e h) (q j) = c j := by
    rw [central (es h (by omega)) (qs j hj)]
    have hx := e_D_central d B hd h j hh hj 1 (Or.inr rfl)
    simpa [q, c, eq_comm] using hx
  have qq (i j : ℕ) (hi : i < d) (hj : j < d) : pair K (q i) (q j) = 0 := by
    rw [central (qs i hi) (qs j hj)]
    have H := D_D d B hd (i+d) (j+d)
    have H' := D_D d B hd i j
    have he : ((↑(j+d):ℤ)-↑(i+d)) = (j:ℤ)-i := by push_cast; ring
    rw [he, ← H', D_D_small d B hd i j hi hj] at H
    exact H
  have zcross : pair K y₀ z = -1 := by
    rw [dz, pair_add_right, y₀e h (by omega), if_pos rfl, dQ, pair_sum_right]
    rw [Finset.sum_eq_zero (fun i hi => by
      rw [pair_smul_right, yeq i (Finset.mem_range.mp hi), mul_zero]), add_zero]
  have c2 (j : ℕ) (hj : j < d) : c j^2 = 1 := by
    by_cases he : j=h
    · simp [c, he]
    · have hm : ((j:ℤ)-h)%d ≠ 0 := by
        intro hm
        rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero,
          Int.emod_eq_of_lt (by omega) (by omega : (j:ℤ)<d),
          Int.emod_eq_of_lt (by omega) (by omega : (h:ℤ)<d)] at hm
        omega
      rw [dc, if_neg he, rowSlope]
      exact hunit _ (by have := Int.emod_nonneg ((j:ℤ)-h) (by omega : (d:ℤ) ≠ 0); omega)
        (Int.emod_lt_of_pos _ (by omega))
  have eqQ : pair K (e h) Q = d := by
    rw [dQ, pair_sum_right]
    calc
      _ = ∑ _ ∈ range d, (1:ℤ) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [pair_smul_right, cq j (Finset.mem_range.mp hj), ← pow_two, c2 j (Finset.mem_range.mp hj)]
      _ = _ := by simp
  have qQ (i : ℕ) (hi : i < d) : pair K (q i) Q = 0 := by
    rw [dQ, pair_sum_right]
    apply Finset.sum_eq_zero
    intro j hj
    rw [pair_smul_right, qq i j hi (Finset.mem_range.mp hj), mul_zero]
  have QQ : pair K Q Q = 0 := by
    conv_lhs => arg 2; unfold Q
    rw [pair_sum_left]
    apply Finset.sum_eq_zero
    intro i hi
    rw [pair_smul_left, qQ i (Finset.mem_range.mp hi), mul_zero]
  have ee : pair K (e h) (e h) = 1 := by
    rw [pair_e]
    change a (((h:ℤ)-h).natAbs) = _
    rw [sub_self, Int.natAbs_zero, hagree _ (by omega)]
    change predicted d B 0 = 1
    simp [predicted, profile]
  have z_norm : pair K z z = 1+2*(d:ℤ) := by
    rw [dz, pair_add_left, pair_add_right, pair_add_right, sym Q (e h), ee, eqQ, QQ]
    ring
  have y_norm : pair K y y = 2*(d:ℤ)-1-2*J := by
    rw [dy, pair_add_left K y₀ z, pair_add_right K y₀ y₀ z, pair_add_right K z y₀ z,
      sym z y₀, zcross, y₀norm, z_norm]
    ring
  have hδ : a (4*d+h)-predicted d B (4*d+h : ℕ) = -1 := by
    rw [ha _ (by omega), borderError, if_pos rfl]
    ring
  have hy : supported y 0 (4*d+2*h) :=
    (((V_supported d (2*h)).weaken (by omega) (by omega)).sub
      (((V_supported d h).weaken (by omega) (by omega)).smul J)).add
        (zs.weaken le_rfl (by omega))
  have hzpoint : z (4*d+2*h) = 0 := by
    apply Finsupp.notMem_support_iff.mp
    intro hp
    have := (zs _ hp).2
    omega
  have hvpoint : V d h (4*d+2*h) = 0 := by
    apply Finsupp.notMem_support_iff.mp
    intro hp
    have := ((V_supported d h) _ hp).2
    omega
  have htop : y (4*d+2*h) = 1 := by
    have hV : V d (2*h) (4*d+2*h) = 1 := by
      convert V_top d (2*h) hd using 2
      omega
    simp [y, y₀, hzpoint, hvpoint, hV]
  rw [odd_border d h B hd a hagree (Or.inr hδ) y hy htop horth, y_norm]

/-- A pair's two residues split an eight-value interval, with either orientation. -/
private def orientedBase (r : ℕ) (base : ℤ → ℤ) (turn : ℤ → Bool) (j : ℤ) : ℤ :=
  if j ≤ r then base j + (if turn j then 4 else 3)
  else
    let i := (period r:ℤ)-j
    base i + (if turn i then 3 else 4)

private theorem oriented_low (r : ℕ) (base : ℤ → ℤ) (turn : ℤ → Bool) (l j : ℤ)
    (hj : 1 ≤ j) (hr : j ≤ r) :
    predicted (period r) (orientedBase r base turn) (l*(period r:ℤ)+j) =
      base j + (if turn j then 4+l else 3-l) := by
  rw [predicted_at _ _ (by unfold period; omega) _ _ (by omega) (by unfold period; omega)]
  simp only [if_neg (show j ≠ 0 by omega), orientedBase, if_pos hr,
    if_neg (show ¬(period r:ℤ)-j ≤ r by unfold period; omega), sub_sub_cancel]
  split_ifs <;> ring

private theorem oriented_high (r : ℕ) (base : ℤ → ℤ) (turn : ℤ → Bool) (l j : ℤ)
    (hj : 1 ≤ j) (hr : j ≤ r) :
    predicted (period r) (orientedBase r base turn) (l*(period r:ℤ)+((period r:ℤ)-j)) =
      base j + (if turn j then 3-l else 4+l) := by
  rw [predicted_at _ _ (by unfold period; omega) _ _ (by unfold period; omega) (by omega)]
  simp only [if_neg (show (period r:ℤ)-j ≠ 0 by unfold period; omega),
    orientedBase, if_neg (show ¬(period r:ℤ)-j ≤ r by unfold period; omega), sub_sub_cancel, if_pos hr]
  split_ifs <;> ring

private theorem oriented_slope (r : ℕ) (base : ℤ → ℤ) (turn : ℤ → Bool)
    (k : ℤ) (_hk : 0 < k) (_hk' : k < period r) :
    (orientedBase r base turn k - orientedBase r base turn ((period r:ℤ)-k))^2 = 1 := by
  by_cases hc : k ≤ r
  · have hcc : ¬ (period r:ℤ)-k ≤ r := by unfold period; omega
    simp only [orientedBase, if_pos hc, if_neg hcc, sub_sub_cancel]
    split_ifs <;> ring
  · have hcc : (period r:ℤ)-k ≤ r := by unfold period at *; omega
    simp only [orientedBase, if_pos hcc, if_neg hc, sub_sub_cancel]
    split_ifs <;> ring

private theorem predicted_multiple (d : ℕ) (B : ℤ → ℤ) (hd : 0 < d) (l : ℤ) :
    predicted d B (l*(d:ℤ)) = profile l := by
  simpa only [add_zero, ite_true, eq_self_iff_true] using
    predicted_at d B (by omega) l 0 (by omega) (by omega)

private theorem oriented_central (r : ℕ) (base : ℤ → ℤ) (turn : ℤ → Bool)
    {k : ℕ} (hk : 0 < k) (hk' : k < 4*period r) :
    let a := predicted (period r) (orientedBase r base turn) k
    (1 ≤ a ∧ a ≤ 3 ∧ (k:ℤ)=a*(period r:ℤ)) ∨
      ∃ j o : ℤ, 1 ≤ j ∧ j ≤ r ∧ 0 ≤ o ∧ o ≤ 7 ∧
        a = base j+o ∧
        (k:ℤ) = (if o ≤ 3 then 3-o else o-4)*(period r:ℤ) +
          (if (decide (o ≤ 3) != turn j) then j else (period r:ℤ)-j) := by
  let d : ℤ := period r
  let l : ℤ := (k:ℤ)/d
  let s : ℤ := (k:ℤ)%d
  have hd : 0 < d := by dsimp [d, period]; omega
  have hls : (k:ℤ) = l*d+s := by dsimp [l, s]; rw [Int.ediv_mul_add_emod]
  have hll : 0 ≤ l := Int.ediv_nonneg (by omega) hd.le
  have hlu : l < 4 := (Int.ediv_lt_iff_lt_mul hd).2 (by dsimp [d]; omega)
  have hsl : 0 ≤ s := Int.emod_nonneg _ (ne_of_gt hd)
  have hsu : s < d := Int.emod_lt_of_pos _ hd
  dsimp only
  by_cases he : s=0
  · left
    rw [he, add_zero] at hls
    have hl : l ≠ 0 := by intro hh; rw [hh, zero_mul] at hls; omega
    rw [hls, predicted_multiple _ _ (by unfold period; omega)]
    have hp : profile l = l := by interval_cases l <;> norm_num [profile] at *
    rw [hp]
    exact ⟨by omega, by omega, rfl⟩
  · right
    by_cases hrs : s ≤ r
    · have hv := oriented_low r base turn l s (by omega) hrs
      rw [← hls] at hv
      cases heq : turn s
      · refine ⟨s, 3-l, by omega, hrs, by omega, by omega, ?_, ?_⟩
        · simpa [heq] using hv
        · simp [heq, show 3-l ≤ 3 by omega, show 3-(3-l)=l by omega, hls, ← show d = (period r:ℤ) from rfl]
      · refine ⟨s, 4+l, by omega, hrs, by omega, by omega, ?_, ?_⟩
        · simpa [heq] using hv
        · simp [heq, show ¬4+l ≤ 3 by omega, show 4+l-4=l by omega, hls, ← show d = (period r:ℤ) from rfl]
    · have hrd : d-s ≤ r := by dsimp [d, period] at *; omega
      have hv := oriented_high r base turn l (d-s) (by omega) hrd
      change predicted (period r) (orientedBase r base turn) (l*d+(d-(d-s))) = _ at hv
      rw [sub_sub_cancel, ← hls] at hv
      cases heq : turn (d-s)
      · refine ⟨d-s, 4+l, by omega, hrd, by omega, by omega, ?_, ?_⟩
        · simpa [heq] using hv
        · simp [heq, show ¬4+l ≤ 3 by omega, show 4+l-4=l by omega, hls, ← show d = (period r:ℤ) from rfl]
      · refine ⟨d-s, 3-l, by omega, hrd, by omega, by omega, ?_, ?_⟩
        · simpa [heq] using hv
        · simp [heq, show 3-l ≤ 3 by omega, show 3-(3-l)=l by omega, hls, ← show d = (period r:ℤ) from rfl]

private def isMatched (h j : ℤ) : Prop := j < 2*h ∧ j ≠ h
private instance (h j : ℤ) : Decidable (isMatched h j) := inferInstanceAs (Decidable (_ ∧ _))

/-- Start of a tile, including its reserved first value if the pair is matched. -/
private def tileStart (r : ℕ) (h l p j : ℤ) : ℤ :=
  let f := j-2*h
  let m := if j<h then j else j-1
  if j=h then 6
  else if j=2*h then 15+8*l+9*p
  else if 2*h<j then
    if f≤l then 15+8*(f-1) else 15+9*p+8*f
  else if m≤p then 15+8*l+9*(m-1)
  else 15+8*((r:ℤ)-2*h+1)+9*(m-1)

private def tileBase (r : ℕ) (h l p j : ℤ) : ℤ :=
  tileStart r h l p j + (if isMatched h j then 1 else 0)

private def tileTurn (h : ℤ) (up : Bool) (j : ℤ) : Bool := decide (j=2*h) && up

private def tileWidth (h j : ℤ) : ℤ := if isMatched h j then 9 else 8

private theorem tile_bounds (r : ℕ) (h l p : ℤ) (hh : 1 ≤ h) (hr : 2*h ≤ r)
    (hl : 0 ≤ l) (hl' : l ≤ (r:ℤ)-2*h) (hp : 0 ≤ p) (hp' : p ≤ 2*h-2)
    (j : ℤ) (hj : 1 ≤ j) (hj' : j ≤ r) :
    let S := tileStart r h l p j
    (j = h ∧ S = 6 ∨ j ≠ h ∧ 15 ≤ S) ∧
      S + tileWidth h j ≤ 4*(period r:ℤ)+2*h+1 := by
  simp only [tileStart, tileWidth, isMatched, period, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one]
  split_ifs <;> omega

private theorem tile_disjoint (r : ℕ) (h l p : ℤ) (hh : 1 ≤ h)
    (hl : 0 ≤ l) (hl' : l ≤ (r:ℤ)-2*h) (hp : 0 ≤ p) (hp' : p ≤ 2*h-2)
    (i j : ℤ) (hi : 1 ≤ i) (hi' : i ≤ r) (hj : 1 ≤ j) (hj' : j ≤ r) (hne : i ≠ j) :
    let A := tileStart r h l p i
    let B := tileStart r h l p j
    A+tileWidth h i ≤ B ∨ B+tileWidth h j ≤ A := by
  simp only [tileStart, tileWidth, isMatched]
  split_ifs <;> omega

private def tileTail (r : ℕ) (h l p i : ℤ) : ℤ :=
  if i=0 then 5 else if i=h then 4 else if i=2*h then 14 else tileStart r h l p i

private theorem tile_base_offset (r : ℕ) (h l p j : ℤ) :
    tileBase r h l p j + 8 = tileStart r h l p j + tileWidth h j := by
  unfold tileBase tileWidth
  split_ifs <;> omega

private theorem tile_tail_facts (r : ℕ) (h l p : ℤ) (hh : 1 ≤ h) (hr : 2*h ≤ r)
    (hl : 0 ≤ l) (hl' : l ≤ (r:ℤ)-2*h) (hp : 0 ≤ p) (hp' : p ≤ 2*h-2) :
    (∀ i : ℤ, 0 ≤ i → i ≤ 2*h →
      4 ≤ tileTail r h l p i ∧ tileTail r h l p i < 4*(period r:ℤ)+2*h+1) ∧
    (∀ i j : ℤ, 0 ≤ i → i ≤ 2*h → 0 ≤ j → j ≤ 2*h →
      tileTail r h l p i = tileTail r h l p j → i = j) ∧
    (∀ i j : ℤ, 0 ≤ i → i ≤ 2*h → 1 ≤ j → j ≤ r →
      tileTail r h l p i < tileBase r h l p j ∨
        tileBase r h l p j+7 < tileTail r h l p i) := by
  have t (i : ℤ) (hi : 1 ≤ i) (hir : i ≤ r) :=
    tile_bounds r h l p hh hr hl hl' hp hp' i hi hir
  have width (i : ℤ) : 8 ≤ tileWidth h i := by unfold tileWidth; split_ifs <;> omega
  have dis (i j : ℤ) (hi : 1 ≤ i) (hir : i ≤ r) (hj : 1 ≤ j) (hjr : j ≤ r) (he : i ≠ j) :=
    tile_disjoint r h l p hh hl hl' hp hp' i j hi hir hj hjr he
  refine ⟨?_, ?_, ?_⟩
  · intro i hi hi'
    unfold tileTail
    split_ifs with h₀ h₁ h₂
    all_goals try (unfold period at *; omega)
    have := t i (by omega) (by omega)
    have := width i
    omega
  · intro i j hi hi' hj hj' he
    by_contra hne
    unfold tileTail at he
    split_ifs at he
    all_goals try omega
    all_goals
      first
      | have := t i (by omega) (by omega); omega
      | have := t j (by omega) (by omega); omega
      | have := dis i j (by omega) (by omega) (by omega) (by omega) hne
        have := width i
        have := width j
        omega
  · intro i j hi hi' hj hj'
    have hbj := tile_base_offset r h l p j
    have hbt := t j hj hj'
    have hb₀ : tileStart r h l p j ≤ tileBase r h l p j := by
      unfold tileBase
      split_ifs <;> omega
    unfold tileTail
    split_ifs with h₀ h₁ h₂
    · omega
    · omega
    · rcases hbt.1 with ⟨he, hs⟩ | ⟨_, hs⟩
      · subst j
        have hw : tileWidth h h = 8 := by simp [tileWidth, isMatched]
        rw [hw] at hbj
        omega
      · omega
    · by_cases he : i=j
      · subst j
        left
        unfold tileBase
        rw [if_pos (show isMatched h i from ⟨by omega, h₁⟩)]
        omega
      · have := dis i j (by omega) (by omega) hj hj' he
        have := width i
        omega

set_option maxHeartbeats 3000000 in
private theorem tile_witness (r h l p : ℕ) (hh : 1 ≤ h) (hr : 2*h ≤ r)
    (hl : l ≤ r-2*h) (hp : p ≤ 2*h-2) (up : Bool)
    (hJ : let J : ℤ := 8*(l:ℤ)+9*((p:ℤ)+if up then 1 else 0)
      (2*(period r:ℤ)-1-2*J).natAbs = 1 ∨ (2*(period r:ℤ)-1-2*J).natAbs = 3) :
    smallWitness (4*period r+2*h+1) := by
  classical
  let d := period r
  let base := tileBase r h l p
  let tail := tileTail r h l p
  let turn := tileTurn h up
  let B := orientedBase r base turn
  let J : ℤ := 8*(l:ℤ)+9*((p:ℤ)+if up then 1 else 0)
  let a (k : ℕ) := if k < 4*d then predicted d B k else tail ((k:ℤ)-4*(d:ℤ))
  have hd : 0 < d := by dsimp [d, period]; omega
  have hh' : h < d := by dsimp [d, period]; omega
  obtain ⟨htb, hti, htg⟩ := tile_tail_facts r h l p
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have tb (j : ℤ) (hj : 1 ≤ j) (hj' : j ≤ r) :
      6 ≤ base j ∧ base j+8 ≤ 4*(d:ℤ)+2*h+1 := by
    have ht := tile_bounds r h l p (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) j hj hj'
    have ho := tile_base_offset r h l p j
    have hlo : tileStart r h l p j ≤ base j := by
      unfold base tileBase; split_ifs <;> omega
    change base j+8 = _ at ho
    dsimp at ht
    exact ⟨by omega, by omega⟩
  have td (i j : ℤ) (hi : 1 ≤ i) (hi' : i ≤ r) (hj : 1 ≤ j) (hj' : j ≤ r) (hne : i ≠ j) :
      base i+7 < base j ∨ base j+7 < base i := by
    have ht := tile_disjoint r h l p (by omega) (by omega) (by omega) (by omega)
      (by omega) i j hi hi' hj hj' hne
    have hi₀ := tile_base_offset r h l p i
    have hj₀ := tile_base_offset r h l p j
    change base i+8 = _ at hi₀
    change base j+8 = _ at hj₀
    have hlo (k : ℤ) : tileStart r h l p k ≤ base k := by
      unfold base tileBase; split_ifs <;> omega
    have := hlo i
    have := hlo j
    dsimp at ht
    omega
  have ha₀ : a 0 = 1 := by
    have hz : (0:ℕ) < 4*d := by omega
    simp only [a, if_pos hz, Nat.cast_zero]
    simp [predicted, profile]
  have hab (k : ℕ) (hk : 0 < k) (hkn : k < 4*d+2*h+1) :
      1 ≤ a k ∧ a k < (4*d+2*h+1 : ℕ) := by
    unfold a
    split_ifs with hc
    · rcases oriented_central r base turn hk hc with ⟨ha, hb, _⟩ | ⟨j,o,hj,hj',ho,ho',he,_⟩
      · change 1 ≤ predicted d B k at ha
        change predicted d B k ≤ 3 at hb
        push_cast
        omega
      · have := tb j hj hj'
        change predicted d B k = base j+o at he
        push_cast
        omega
    · have ht := htb ((k:ℤ)-4*d) (by omega) (by omega)
      change 4 ≤ tail ((k:ℤ)-4*d) ∧ tail ((k:ℤ)-4*d) < 4*(d:ℤ)+2*h+1 at ht
      push_cast
      omega
  have mixed (k j : ℕ) (hk : 0 < k) (hc : k < 4*d) (hj : 4*d ≤ j) (hj' : j < 4*d+2*h+1) :
      predicted d B k ≠ tail ((j:ℤ)-4*d) := by
    intro he
    rcases oriented_central r base turn hk hc with ⟨ha, hb, _⟩ | ⟨s,o,hs,hs',ho,ho',he',_⟩
    · have ht := (htb ((j:ℤ)-4*d) (by omega) (by omega)).1
      change 4 ≤ tail ((j:ℤ)-4*d) at ht
      change predicted d B k ≤ 3 at hb
      omega
    · have ht := htg ((j:ℤ)-4*d) s (by omega) (by omega) hs hs'
      change tail ((j:ℤ)-4*d) < base s ∨ base s+7 < tail ((j:ℤ)-4*d) at ht
      change predicted d B k = base s+o at he'
      omega
  have hai (k j : ℕ) (hk : 0 < k) (hj : 0 < j) (hkn : k < 4*d+2*h+1)
      (hjn : j < 4*d+2*h+1) (he : a k = a j) : k=j := by
    unfold a at he
    by_cases hc : k < 4*d <;> by_cases hc' : j < 4*d <;>
      simp only [hc, hc', if_true, if_false] at he
    · rcases oriented_central r base turn hk hc with ⟨ha₁, ha₂, hk'⟩ | ⟨s,o,hs,hs',ho,ho',hk₁,hk'⟩
      all_goals rcases oriented_central r base turn hj hc' with ⟨hb₁, hb₂, hj'⟩ |
        ⟨t,v,ht,ht',hv,hv',hj₁,hj'⟩
      · change (k:ℤ)=predicted d B k*(d:ℤ) at hk'
        change (j:ℤ)=predicted d B j*(d:ℤ) at hj'
        rw [he, ← hj'] at hk'
        exact_mod_cast hk'
      · have := tb t ht ht'
        change predicted d B k ≤ 3 at ha₂
        change predicted d B j = base t+v at hj₁
        omega
      · have := tb s hs hs'
        change predicted d B j ≤ 3 at hb₂
        change predicted d B k = base s+o at hk₁
        omega
      · change predicted d B k = base s+o at hk₁
        change predicted d B j = base t+v at hj₁
        have he₁ : s=t := by
          by_contra hne
          have := td s t hs hs' ht ht' hne
          omega
        subst t
        have he₂ : o=v := by omega
        subst v
        omega
    · exact (mixed k j hk hc (by omega) hjn he).elim
    · exact (mixed j k hj hc' (by omega) hkn he.symm).elim
    · have he' := hti ((k:ℤ)-4*d) ((j:ℤ)-4*d) (by omega) (by omega)
        (by omega) (by omega) he
      omega
  obtain ⟨σ, hσ⟩ := realize a ha₀ (fun _ => hab _) hai
  have extension (k : ℕ) (hk : k ≤ 4*d+2*h) :
      a k = predicted d B k + borderError d h J k := by
    by_cases hc : k < 4*d
    · simp [a, hc, borderError, show k ≠ 4*d+h by omega, show k ≠ 4*d+2*h by omega]
    · let j : ℤ := (k:ℤ)-4*d
      have hj : 0 ≤ j := by dsimp [j]; omega
      have hj' : j ≤ 2*h := by dsimp [j]; omega
      have hk' : (k:ℤ) = 4*(period r:ℤ)+j := by dsimp [j,d]; ring
      have ee (x : ℕ) : k=4*d+x ↔ j=x := by dsimp [j]; omega
      simp only [a, if_neg hc]
      change tail j = predicted d B k + borderError d h J k
      rw [hk']
      by_cases h₀ : j=0
      · rw [h₀, add_zero, predicted_multiple d B hd]
        simp [tail, tileTail, profile, borderError,
          show k ≠ 4*d+h from mt (ee h).mp (by omega),
          show k ≠ 4*d+2*h by have := ee (2*h); push_cast at this; omega]
      · rw [show predicted d B (4*(period r:ℤ)+j) =
          base j+(if turn j then 8 else -1) by
            simpa using oriented_low r base turn 4 j (by omega) (by omega)]
        have eeh : k=4*d+h ↔ j=(h:ℤ) := ee h
        have ee2h : k=4*d+2*h ↔ j=2*(h:ℤ) := by simpa only [Nat.cast_mul, Nat.cast_ofNat] using ee (2*h)
        unfold tail base turn
        by_cases hh₁ : j=(h:ℤ)
        · simp [tileTail, tileBase, tileStart, tileTurn, isMatched, h₀, hh₁,
            borderError, eeh.mpr hh₁, show h ≠ 0 by omega]
        · by_cases hh₂ : j=2*(h:ℤ)
          · cases up <;> simp [tileTail, tileBase, tileStart, tileTurn, isMatched, hh₂,
              borderError, ee2h.mpr hh₂, J] <;> omega
          · simp [tileTail, tileBase, tileTurn, isMatched, h₀, hh₁, hh₂, borderError,
              mt eeh.mp hh₁, mt ee2h.mp hh₂, show j < 2*(h:ℤ) by omega]
  refine ⟨σ, ?_⟩
  rw [hσ, sparse_border d h B (by omega) hh' J a extension (oriented_slope r base turn), abs_signed]
  exact hJ

/-- The four choices of tile placement from the table for odd dimensions at least 121. -/
private theorem infinite_coverage (n : ℕ) (hn : 121 ≤ n) (ho : Odd n) : smallWitness n := by
  let h := n%8/2+2
  let d := (n-2*h-1)/4
  let r := d/2
  obtain ⟨m, hm⟩ := ho
  have hh : 2 ≤ h ∧ h ≤ 5 := by dsimp [h]; omega
  have hdim : n = 4*d+2*h+1 := by
    dsimp [d,h]
    omega
  have hd : 29 ≤ d := by
    dsimp [h] at hh hdim
    omega
  have hdo : d%2=1 := by dsimp [h] at hdim; omega
  have hper : period r = d := by dsimp [period,r]; omega
  have hr : 2*h ≤ r := by dsimp [r]; omega
  have hlmax : (d+1)/8 ≤ r-2*h := by dsimp [r]; omega
  have finish (l p : ℕ) (up : Bool) (hl : l ≤ (d+1)/8) (hp : p ≤ 2*h-2)
      (hJ : let J : ℤ := 8*(l:ℤ)+9*((p:ℤ)+if up then 1 else 0)
        (2*(d:ℤ)-1-2*J).natAbs = 1 ∨ (2*(d:ℤ)-1-2*J).natAbs = 3) :
      smallWitness n := by
    have w := tile_witness r h l p (by omega) hr (hl.trans hlmax) hp up
      (by simpa only [hper] using hJ)
    rwa [hper, ← hdim] at w
  have hmod : d%8=1 ∨ d%8=3 ∨ d%8=5 ∨ d%8=7 := by omega
  rcases hmod with hm₁|hm₃|hm₅|hm₇
  · apply finish ((d-1)/8) 0 false (by omega) (by omega)
    simp only [Bool.false_eq_true, if_false, Nat.cast_zero, add_zero, mul_zero]
    left
    omega
  · apply finish ((d-11)/8) 0 true (by omega) (by omega)
    simp only [if_true, Nat.cast_zero, zero_add]
    right
    omega
  · apply finish ((d-29)/8) 2 true (by omega) (by omega)
    simp only [if_true, Nat.cast_ofNat]
    right
    omega
  · apply finish ((d+1)/8) 0 false (by omega) (by omega)
    simp only [Bool.false_eq_true, if_false, Nat.cast_zero, add_zero, mul_zero]
    right
    omega


/-! The finite witnesses use the tile construction for Table A and sparse
last-row certificates for Table B and the two exceptional dimensions. -/

set_option maxRecDepth 4096 in
private theorem finite17 : smallWitness 17 := by
  exact finite_border 3 2 (tableBase [12, 11]) (by decide)
    [12, 11, 1, 13, 10, 2, 14, 9, 3, 15, 8, 5, 16, 6, 4, 7]
    [(2, 2), (3, 2), (5, -3), (6, -5), (7, 1), (8, 1), (11, 2), (12, 6), (13, -2), (14, -1), (15, -3),
      (16, 1)] (3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem finite21 : smallWitness 21 := by
  exact finite_border 3 4 (tableBase [14, 13]) (by decide)
    [14, 13, 1, 15, 12, 2, 16, 11, 3, 17, 10, 5, 18, 9, 7, 20, 8, 6, 4, 19]
    [(0, 13), (1, 5), (2, 11), (3, -14), (4, -9), (5, -30), (6, -17), (7, 3), (8, 28), (9, 22), (10, 4),
      (11, 12), (13, -8), (14, -40), (15, -8), (16, 4), (17, 18), (18, 4), (20, 1)] (-3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem finite23 : smallWitness 23 := by
  exact finite_border 5 1 (tableBase [15, 14, 12, 13]) (by decide)
    [15, 14, 12, 13, 1, 17, 16, 10, 11, 2, 19, 18, 8, 9, 3, 21, 20, 6, 7, 5, 22, 4]
    [(1, 19), (2, -1), (5, 2), (6, -37), (8, -2), (9, 2), (10, -2), (11, 1), (12, 2), (13, 2), (14, -2),
      (16, 36), (17, -2), (21, -18), (22, 1)] (-3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem finite25 : smallWitness 25 := by
  exact finite_border 3 6 (tableBase [16, 15]) (by decide)
    [16, 15, 1, 17, 14, 2, 18, 13, 3, 19, 12, 5, 20, 11, 7, 21, 10, 9, 22, 6, 8, 23, 4, 24]
    [(0, -4), (1, -12), (2, -15), (3, 3), (4, 11), (5, 16), (6, 8), (7, -2), (8, 6), (9, -8), (10, 20),
      (11, 2), (12, -3), (13, -6), (15, 8), (16, -28), (17, -18), (18, -1), (19, 20), (20, 9), (21, -3),
      (22, -3), (24, 1)] (-1)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem finite27 : smallWitness 27 := by
  exact finite_border 5 3 (tableBase [11, 20, 21, 10]) (by decide)
    [11, 20, 21, 10, 1, 12, 19, 22, 9, 2, 13, 18, 23, 8, 3, 14, 17, 24, 7, 5, 15, 16, 26, 4, 6, 25]
    [(3, -4), (4, -5), (5, -3), (7, -1), (8, 7), (9, 11), (10, 5), (11, 1), (12, 1), (13, -1), (14, -1),
      (18, -6), (19, -10), (20, -4), (21, -2), (23, 3), (24, 5), (25, 2), (26, 1)] (3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem finite29 : smallWitness 29 := by
  exact finite_border 5 4 (tableBase [22, 11, 10, 23]) (by decide)
    [22, 11, 10, 23, 1, 21, 12, 9, 24, 2, 20, 13, 8, 25, 3, 19, 14, 7, 26, 5, 18, 15, 6, 28, 4, 17, 27, 16]
    [(4, -5), (5, -17), (6, -8), (7, -4), (9, 9), (10, 33), (11, 17), (12, 7), (13, 1), (14, -1), (19,
      -8), (20, -32), (21, -18), (22, -6), (23, -2), (24, 4), (25, 16), (26, 9), (27, 3), (28, 1)] (1)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem finite31 : smallWitness 31 :=
  tile_witness 3 1 1 0 (by decide) (by decide) (by decide) (by decide)
    false (by decide)

set_option maxRecDepth 4096 in
private theorem finite33 : smallWitness 33 := by
  exact finite_border 7 2 (tableBase [28, 9, 19, 20, 10, 29]) (by decide)
    [28, 9, 19, 20, 10, 29, 1, 27, 8, 18, 21, 11, 30, 2, 26, 7, 17, 22, 12, 31, 3, 25, 6, 16, 23, 13,
      32, 5, 24, 4, 14, 15]
    [(2, 9), (3, 1), (4, -1), (7, -1), (8, -1), (9, -17), (10, -1), (11, 3), (12, 1), (13, -1), (14, 1),
      (15, 1), (16, 1), (17, -1), (18, -1), (19, -1), (20, 1), (23, 16), (24, 2), (25, -2), (30, -8),
      (31, -1), (32, 1)] (-3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem finite37 : smallWitness 37 := by
  exact finite_border 7 4 (tableBase [21, 32, 12, 11, 31, 22]) (by decide)
    [21, 32, 12, 11, 31, 22, 1, 20, 33, 13, 10, 30, 23, 2, 19, 34, 14, 9, 29, 24, 3, 18, 35, 15, 8, 28,
      25, 5, 17, 36, 16, 6, 26, 27, 7, 4]
    [(4, 8), (5, 3), (6, -2), (9, 1), (10, -1), (11, -15), (12, -5), (13, 3), (14, -1), (15, 1), (16,
      -1), (17, 1), (18, 1), (19, -1), (20, 1), (25, 14), (26, 6), (27, -4), (28, 2), (29, -2), (32,
      -7), (33, -3), (34, 2), (35, -1), (36, 1)] (-1)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem finite39 : smallWitness 39 :=
  tile_witness 4 1 0 0 (by decide) (by decide) (by decide) (by decide)
    true (by decide)

private theorem finite41 : smallWitness 41 :=
  tile_witness 4 2 0 0 (by decide) (by decide) (by decide) (by decide)
    true (by decide)

set_option maxRecDepth 4096 in
private theorem finite43 : smallWitness 43 := by
  exact finite_border 9 3 (tableBase [10, 38, 19, 29, 28, 18, 39, 11]) (by decide)
    [10, 38, 19, 29, 28, 18, 39, 11, 1, 9, 37, 20, 30, 27, 17, 40, 12, 2, 8, 36, 21, 31, 26, 16, 41, 13,
      3, 7, 35, 22, 32, 25, 15, 42, 14, 5, 6, 34, 24, 33, 23, 4]
    [(3, -11), (4, -1), (6, -1), (9, -1), (10, 1), (11, 1), (12, 21), (13, 1), (14, -1), (15, 3), (16,
      1), (17, -1), (18, 1), (19, -1), (20, -1), (21, -1), (22, 1), (23, 1), (24, -1), (25, -1), (26,
      1), (30, -20), (31, -2), (33, -2), (39, 10), (40, 1), (42, 1)] (-3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem finite45 : smallWitness 45 := by
  exact finite_border 9 4 (tableBase [20, 29, 39, 9, 10, 40, 30, 21]) (by decide)
    [20, 29, 39, 9, 10, 40, 30, 21, 1, 19, 28, 38, 8, 11, 41, 31, 22, 2, 18, 27, 37, 7, 12, 42, 32, 23,
      3, 17, 26, 36, 6, 13, 43, 33, 24, 5, 16, 25, 35, 4, 14, 44, 34, 15]
    [(4, 11), (8, -1), (9, -1), (10, -1), (11, -1), (12, -1), (13, -21), (14, 1), (15, 1), (16, 1), (17,
      3), (18, 1), (19, 1), (20, 1), (21, 1), (22, 1), (23, -1), (24, -1), (25, -1), (26, -1), (31, 20),
      (35, -2), (40, -10), (44, 1)] (-3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem finite47 : smallWitness 47 :=
  tile_witness 5 1 0 0 (by decide) (by decide) (by decide) (by decide)
    true (by decide)

private theorem finite49 : smallWitness 49 :=
  tile_witness 5 2 0 0 (by decide) (by decide) (by decide) (by decide)
    true (by decide)

set_option maxRecDepth 4096 in
private theorem finite51 : smallWitness 51 := by
  exact finite_border 11 3 (tableBase [28, 37, 9, 46, 19, 20, 47, 10, 38, 29]) (by decide)
    [28, 37, 9, 46, 19, 20, 47, 10, 38, 29, 1, 27, 36, 8, 45, 18, 21, 48, 11, 39, 30, 2, 26, 35, 7, 44,
      17, 22, 49, 12, 40, 31, 3, 25, 34, 6, 43, 16, 23, 50, 13, 41, 32, 5, 24, 33, 4, 42, 15, 14]
    [(3, 11), (6, -1), (11, -1), (12, -1), (13, -1), (14, -21), (15, 1), (16, 1), (17, 3), (18, 1), (19,
      1), (20, -1), (21, -1), (22, 1), (23, 1), (24, 1), (25, 1), (26, -1), (27, -1), (28, -1), (29,
      -1), (30, -1), (31, 1), (32, 1), (36, 20), (39, -2), (47, -10), (50, 1)] (1)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem finite53 : smallWitness 53 := by
  exact finite_border 11 4 (tableBase [29, 38, 20, 9, 47, 48, 10, 21, 39, 30]) (by decide)
    [29, 38, 20, 9, 47, 48, 10, 21, 39, 30, 1, 28, 37, 19, 8, 46, 49, 11, 22, 40, 31, 2, 27, 36, 18, 7,
      45, 50, 12, 23, 41, 32, 3, 26, 35, 17, 6, 44, 51, 13, 24, 42, 33, 5, 25, 34, 16, 4, 43, 52, 14,
      15]
    [(4, 11), (8, -1), (11, -1), (12, -1), (13, -1), (14, -1), (15, -21), (16, 1), (17, 1), (18, 1),
      (19, 3), (20, 1), (21, -1), (22, 1), (23, 1), (24, 1), (25, 1), (26, 1), (27, -1), (28, -1), (29,
      -1), (30, -1), (31, -1), (32, 1), (37, 20), (41, -2), (48, -10), (52, 1)] (1)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem finite55 : smallWitness 55 := by
  exact finite_border 11 5 (tableBase [20, 29, 39, 49, 9, 10, 50, 40, 30, 21]) (by decide)
    [20, 29, 39, 49, 9, 10, 50, 40, 30, 21, 1, 19, 28, 38, 48, 8, 11, 51, 41, 31, 22, 2, 18, 27, 37, 47,
      7, 12, 52, 42, 32, 23, 3, 17, 26, 36, 46, 6, 13, 53, 43, 33, 24, 5, 16, 25, 35, 45, 4, 14, 54, 44,
      34, 15]
    [(5, 11), (10, -1), (11, -1), (12, -1), (13, -1), (14, -1), (15, -1), (16, -21), (17, 1), (18, 1),
      (19, 1), (20, 1), (21, 3), (22, 1), (23, 1), (24, 1), (25, 1), (26, 1), (27, 1), (28, -1), (29,
      -1), (30, -1), (31, -1), (32, -1), (38, 20), (43, -2), (49, -10), (54, 1)] (1)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem finite57 : smallWitness 57 := by
  exact finite_border 13 2 (tableBase [36, 18, 27, 10, 44, 52, 53, 45, 9, 28, 17, 37]) (by decide)
    [36, 18, 27, 10, 44, 52, 53, 45, 9, 28, 17, 37, 1, 35, 19, 26, 11, 43, 51, 54, 46, 8, 29, 16, 38, 2,
      34, 20, 25, 12, 42, 50, 55, 47, 7, 30, 15, 39, 3, 33, 21, 24, 13, 41, 49, 56, 48, 6, 31, 14, 40,
      5, 32, 23, 22, 4]
    [(2, -12), (3, -1), (4, -1), (13, -1), (14, 1), (15, 23), (16, 1), (17, 3), (18, -1), (19, 1), (20,
      -1), (21, -1), (22, 1), (23, 1), (24, -1), (25, 1), (26, 1), (27, -1), (28, -1), (29, 1), (30,
      -1), (31, 1), (32, -1), (33, 1), (34, 1), (35, -1), (36, -1), (37, 1), (38, -1), (41, -22), (42,
      -2), (43, -2), (54, 11), (55, 1), (56, 1)] (3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem finite61 : smallWitness 61 := by
  exact finite_border 13 4 (tableBase [38, 47, 56, 19, 10, 28, 29, 11, 18, 57, 48, 39]) (by decide)
    [38, 47, 56, 19, 10, 28, 29, 11, 18, 57, 48, 39, 1, 37, 46, 55, 20, 9, 27, 30, 12, 17, 58, 49, 40,
      2, 36, 45, 54, 21, 8, 26, 31, 13, 16, 59, 50, 41, 3, 35, 44, 53, 22, 7, 25, 32, 14, 15, 60, 51,
      42, 5, 34, 43, 52, 24, 6, 23, 33, 4]
    [(4, -13), (6, -1), (8, -1), (13, -1), (14, 1), (15, 1), (16, 1), (17, 25), (18, -1), (19, 1), (20,
      -1), (21, 3), (22, -1), (23, -1), (24, 1), (25, 1), (26, 1), (27, -1), (28, -1), (29, -1), (30,
      -1), (31, 1), (32, 1), (33, 1), (34, -1), (35, 1), (36, 1), (37, -1), (38, -1), (43, -24), (45,
      -2), (47, -2), (56, 12), (58, 1), (60, 1)] (1)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem finite63 : smallWitness 63 :=
  tile_witness 7 1 2 0 (by decide) (by decide) (by decide) (by decide)
    false (by decide)

private theorem finite65 : smallWitness 65 :=
  tile_witness 7 2 2 0 (by decide) (by decide) (by decide) (by decide)
    false (by decide)

set_option maxRecDepth 4096 in
private theorem finite67 : smallWitness 67 := by
  exact finite_border 15 3 (tableBase [44, 53, 9, 62, 19, 35, 27, 28, 36, 20, 63, 10, 54, 45]) (by decide)
    [44, 53, 9, 62, 19, 35, 27, 28, 36, 20, 63, 10, 54, 45, 1, 43, 52, 8, 61, 18, 34, 26, 29, 37, 21,
      64, 11, 55, 46, 2, 42, 51, 7, 60, 17, 33, 25, 30, 38, 22, 65, 12, 56, 47, 3, 41, 50, 6, 59, 16,
      32, 24, 31, 39, 23, 66, 13, 57, 48, 5, 40, 49, 4, 58, 14, 15]
    [(3, 17), (4, 1), (6, -1), (15, -1), (16, -1), (17, -1), (18, -33), (19, -1), (20, 1), (21, 3), (22,
      1), (23, 1), (24, 1), (25, 1), (26, -1), (27, -1), (28, -1), (29, -1), (30, 1), (31, 1), (32, 1),
      (33, 1), (34, -1), (35, -1), (36, -1), (37, -1), (38, -1), (39, -1), (40, -1), (41, 1), (42, 1),
      (43, 1), (44, 1), (48, 32), (49, 2), (51, -2), (63, -16), (64, -1), (66, 1)] (-3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem finite69 : smallWitness 69 := by
  exact finite_border 15 4 (tableBase [46, 55, 64, 19, 28, 37, 10, 11, 38, 29, 18, 65, 56, 47]) (by decide)
    [46, 55, 64, 19, 28, 37, 10, 11, 38, 29, 18, 65, 56, 47, 1, 45, 54, 63, 20, 27, 36, 9, 12, 39, 30,
      17, 66, 57, 48, 2, 44, 53, 62, 21, 26, 35, 8, 13, 40, 31, 16, 67, 58, 49, 3, 43, 52, 61, 22, 25,
      34, 7, 14, 41, 32, 15, 68, 59, 50, 5, 42, 51, 60, 24, 23, 33, 4, 6]
    [(4, -15), (5, -3), (6, -1), (7, -1), (8, -1), (15, -1), (16, 1), (17, 1), (18, 1), (19, 29), (20,
      5), (21, 1), (22, 1), (23, 3), (24, -1), (25, -1), (26, -1), (27, 1), (28, 1), (29, 1), (30, 1),
      (31, -1), (32, -1), (33, -1), (34, -1), (35, 1), (36, 1), (37, 1), (38, -1), (39, 1), (40, 1),
      (41, 1), (42, -1), (43, -1), (44, -1), (49, -28), (50, -6), (51, -2), (52, -2), (53, -2), (64,
      14), (65, 3), (66, 1), (67, 1), (68, 1)] (1)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem finite71 : smallWitness 71 :=
  tile_witness 8 1 1 0 (by decide) (by decide) (by decide) (by decide)
    true (by decide)

private theorem finite73 : smallWitness 73 :=
  tile_witness 8 2 0 1 (by decide) (by decide) (by decide) (by decide)
    true (by decide)

private theorem finite75 : smallWitness 75 :=
  tile_witness 8 3 0 1 (by decide) (by decide) (by decide) (by decide)
    true (by decide)

private theorem finite77 : smallWitness 77 :=
  tile_witness 8 4 0 1 (by decide) (by decide) (by decide) (by decide)
    true (by decide)

private theorem finite79 : smallWitness 79 :=
  tile_witness 9 1 1 0 (by decide) (by decide) (by decide) (by decide)
    true (by decide)

private theorem finite81 : smallWitness 81 :=
  tile_witness 9 2 0 1 (by decide) (by decide) (by decide) (by decide)
    true (by decide)

private theorem finite85 : smallWitness 85 :=
  tile_witness 9 4 0 1 (by decide) (by decide) (by decide) (by decide)
    true (by decide)

set_option maxRecDepth 4096 in
private theorem finite87 : smallWitness 87 := by
  exact finite_border 19 5 (tableBase [19, 28, 46, 55, 9, 64, 73, 82, 37, 36, 83, 74, 65, 10, 56, 47, 29, 20]) (by decide)
    [19, 28, 46, 55, 9, 64, 73, 82, 37, 36, 83, 74, 65, 10, 56, 47, 29, 20, 1, 18, 27, 45, 54, 8, 63,
      72, 81, 38, 35, 84, 75, 66, 11, 57, 48, 30, 21, 2, 17, 26, 44, 53, 7, 62, 71, 80, 39, 34, 85, 76,
      67, 12, 58, 49, 31, 22, 3, 16, 25, 43, 52, 6, 61, 70, 79, 40, 33, 86, 77, 68, 13, 59, 50, 32, 23,
      5, 15, 24, 42, 51, 4, 60, 69, 78, 41, 14]
    [(5, 19), (10, -1), (19, -1), (20, -1), (21, -1), (22, -1), (23, -1), (24, -37), (25, 1), (26, 1),
      (27, 1), (28, 1), (29, 3), (30, 1), (31, 1), (32, 1), (33, -1), (34, 1), (35, -1), (36, -1), (37,
      -1), (38, 1), (39, 1), (40, 1), (41, 1), (42, 1), (43, 1), (44, -1), (45, -1), (46, -1), (47, -1),
      (48, -1), (49, -1), (50, -1), (51, -1), (52, 1), (53, -1), (54, 1), (55, 1), (56, 1), (62, 36),
      (67, -2), (81, -18), (86, 1)] (1)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem finite89 : smallWitness 89 := by
  exact finite_border 19 6 (tableBase [19, 28, 46, 55, 64, 9, 37, 73, 83, 84, 74, 36, 10, 65, 56, 47, 29, 20]) (by decide)
    [19, 28, 46, 55, 64, 9, 37, 73, 83, 84, 74, 36, 10, 65, 56, 47, 29, 20, 1, 18, 27, 45, 54, 63, 8,
      38, 72, 82, 85, 75, 35, 11, 66, 57, 48, 30, 21, 2, 17, 26, 44, 53, 62, 7, 39, 71, 81, 86, 76, 34,
      12, 67, 58, 49, 31, 22, 3, 16, 25, 43, 52, 61, 6, 40, 70, 80, 87, 77, 33, 13, 68, 59, 50, 32, 23,
      5, 15, 24, 42, 51, 60, 4, 41, 69, 79, 88, 78, 14]
    [(6, 19), (12, -1), (19, -1), (20, -1), (21, -1), (22, -1), (23, -1), (24, -1), (25, -37), (26, 1),
      (27, 1), (28, 1), (29, 1), (30, 1), (31, 3), (32, -1), (33, 1), (34, 1), (35, -1), (36, -1), (37,
      1), (38, 1), (39, 1), (40, 1), (41, 1), (42, 1), (43, 1), (44, 1), (45, -1), (46, -1), (47, -1),
      (48, -1), (49, -1), (50, -1), (51, 1), (52, -1), (53, -1), (54, 1), (55, 1), (56, -1), (63, 36),
      (69, -2), (82, -18), (88, 1)] (1)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem finite91 : smallWitness 91 := by
  exact finite_border 19 7 (tableBase [20, 29, 47, 56, 38, 65, 9, 75, 85, 86, 76, 10, 66, 37, 57, 48, 30, 21]) (by decide)
    [20, 29, 47, 56, 38, 65, 9, 75, 85, 86, 76, 10, 66, 37, 57, 48, 30, 21, 1, 19, 28, 46, 55, 39, 64,
      8, 74, 84, 87, 77, 11, 67, 36, 58, 49, 31, 22, 2, 18, 27, 45, 54, 40, 63, 7, 73, 83, 88, 78, 12,
      68, 35, 59, 50, 32, 23, 3, 17, 26, 44, 53, 41, 62, 6, 72, 82, 89, 79, 13, 69, 34, 60, 51, 33, 24,
      5, 16, 25, 43, 52, 42, 61, 4, 71, 81, 90, 80, 14, 70, 15]
    [(7, 19), (14, -1), (19, -1), (20, -1), (21, 1), (22, -1), (23, -1), (24, -1), (25, -1), (26, -37),
      (27, 1), (28, 1), (29, 1), (30, 1), (31, -1), (32, 1), (33, 3), (34, 1), (35, 1), (36, -1), (37,
      -1), (38, 1), (39, 1), (40, -1), (41, 1), (42, 1), (43, 1), (44, 1), (45, 1), (46, -1), (47, -1),
      (48, -1), (49, -1), (50, 1), (51, -1), (52, -1), (53, -1), (54, -1), (55, 1), (56, 1), (64, 36),
      (71, -2), (83, -18), (90, 1)] (1)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem finite93 : smallWitness 93 := by
  exact finite_border 19 8 (tableBase [20, 29, 38, 47, 57, 67, 77, 9, 87, 88, 10, 78, 68, 58, 48, 37, 30, 21]) (by decide)
    [20, 29, 38, 47, 57, 67, 77, 9, 87, 88, 10, 78, 68, 58, 48, 37, 30, 21, 1, 19, 28, 39, 46, 56, 66,
      76, 8, 86, 89, 11, 79, 69, 59, 49, 36, 31, 22, 2, 18, 27, 40, 45, 55, 65, 75, 7, 85, 90, 12, 80,
      70, 60, 50, 35, 32, 23, 3, 17, 26, 41, 44, 54, 64, 74, 6, 84, 91, 13, 81, 71, 61, 51, 34, 33, 24,
      5, 16, 25, 42, 43, 53, 63, 73, 4, 83, 92, 14, 82, 72, 62, 52, 15]
    [(8, 19), (16, -1), (19, -1), (20, -1), (21, -1), (22, -1), (23, -1), (24, 1), (25, -1), (26, -1),
      (27, -37), (28, 1), (29, 1), (30, -1), (31, 1), (32, 1), (33, 1), (34, 1), (35, 3), (36, 1), (37,
      -1), (38, 1), (39, 1), (40, 1), (41, 1), (42, 1), (43, -1), (44, 1), (45, 1), (46, 1), (47, -1),
      (48, -1), (49, 1), (50, -1), (51, -1), (52, -1), (53, -1), (54, -1), (55, -1), (56, 1), (65, 36),
      (73, -2), (84, -18), (92, 1)] (1)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)

private theorem finite95 : smallWitness 95 :=
  tile_witness 11 1 3 0 (by decide) (by decide) (by decide) (by decide)
    false (by decide)

private theorem finite97 : smallWitness 97 :=
  tile_witness 11 2 3 0 (by decide) (by decide) (by decide) (by decide)
    false (by decide)

private theorem finite99 : smallWitness 99 :=
  tile_witness 11 3 3 0 (by decide) (by decide) (by decide) (by decide)
    false (by decide)

private theorem finite101 : smallWitness 101 :=
  tile_witness 11 4 3 0 (by decide) (by decide) (by decide) (by decide)
    false (by decide)

private theorem finite103 : smallWitness 103 :=
  tile_witness 12 1 2 0 (by decide) (by decide) (by decide) (by decide)
    true (by decide)

private theorem finite105 : smallWitness 105 :=
  tile_witness 12 2 1 1 (by decide) (by decide) (by decide) (by decide)
    true (by decide)

private theorem finite109 : smallWitness 109 :=
  tile_witness 12 4 1 1 (by decide) (by decide) (by decide) (by decide)
    true (by decide)

private theorem finite111 : smallWitness 111 :=
  tile_witness 13 1 2 0 (by decide) (by decide) (by decide) (by decide)
    true (by decide)

private theorem finite113 : smallWitness 113 :=
  tile_witness 13 2 0 2 (by decide) (by decide) (by decide) (by decide)
    true (by decide)

private theorem finite115 : smallWitness 115 :=
  tile_witness 13 3 0 2 (by decide) (by decide) (by decide) (by decide)
    true (by decide)

private theorem finite117 : smallWitness 117 :=
  tile_witness 13 4 0 2 (by decide) (by decide) (by decide) (by decide)
    true (by decide)

private theorem finite119 : smallWitness 119 :=
  tile_witness 13 5 0 2 (by decide) (by decide) (by decide) (by decide)
    true (by decide)


private theorem finite_coverage (n : ℕ) (hn : 17 ≤ n) (hn' : n < 121)
    (ho : Odd n) (h19 : n ≠ 19) (h24 : n % 24 ≠ 11) : smallWitness n := by
  obtain ⟨m, hm⟩ := ho
  have casesN : n = 17 ∨ n = 21 ∨ n = 23 ∨ n = 25 ∨ n = 27 ∨ n = 29 ∨ n = 31 ∨ n = 33 ∨ n = 37 ∨ n =
    39 ∨ n = 41 ∨ n = 43 ∨ n = 45 ∨ n = 47 ∨ n = 49 ∨ n = 51 ∨ n = 53 ∨ n = 55 ∨ n = 57 ∨ n = 61 ∨ n
    = 63 ∨ n = 65 ∨ n = 67 ∨ n = 69 ∨ n = 71 ∨ n = 73 ∨ n = 75 ∨ n = 77 ∨ n = 79 ∨ n = 81 ∨ n = 85 ∨
    n = 87 ∨ n = 89 ∨ n = 91 ∨ n = 93 ∨ n = 95 ∨ n = 97 ∨ n = 99 ∨ n = 101 ∨ n = 103 ∨ n = 105 ∨ n =
    109 ∨ n = 111 ∨ n = 113 ∨ n = 115 ∨ n = 117 ∨ n = 119 := by omega
  rcases casesN with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finite17
  · exact finite21
  · exact finite23
  · exact finite25
  · exact finite27
  · exact finite29
  · exact finite31
  · exact finite33
  · exact finite37
  · exact finite39
  · exact finite41
  · exact finite43
  · exact finite45
  · exact finite47
  · exact finite49
  · exact finite51
  · exact finite53
  · exact finite55
  · exact finite57
  · exact finite61
  · exact finite63
  · exact finite65
  · exact finite67
  · exact finite69
  · exact finite71
  · exact finite73
  · exact finite75
  · exact finite77
  · exact finite79
  · exact finite81
  · exact finite85
  · exact finite87
  · exact finite89
  · exact finite91
  · exact finite93
  · exact finite95
  · exact finite97
  · exact finite99
  · exact finite101
  · exact finite103
  · exact finite105
  · exact finite109
  · exact finite111
  · exact finite113
  · exact finite115
  · exact finite117
  · exact finite119

theorem witness (n : ℕ) (hn : 17 ≤ n) (ho : Odd n) (h₁ : n ≠ 19) (h₂ : n%24 ≠ 11) :
    smallWitness n := by
  by_cases h : 121 ≤ n
  · exact infinite_coverage n h ho
  · exact finite_coverage n hn (by omega) ho h₁ h₂

end A374242H1

theorem oeis_a374242_case1Proof : OMA.R_oeis_a374242_R1.H1 := by
  intro n hn ho h₁ h₂ σ hne hfour _
  obtain ⟨τ,hτ⟩ := A374242H1.witness n hn ho h₁ h₂
  have hpos := Int.natAbs_pos.mpr hne
  obtain ⟨k,hk⟩ := hfour
  refine ⟨τ, ?_, ?_⟩
  · rcases hτ with h|h <;> rw [h] <;> decide
  · rcases hτ with h|h <;> omega

end
end OMACombCase1


namespace OMACombCase2


/-! A unit determinant for the remaining even dimensions of A374242. -/

open scoped BigOperators
open Matrix OMA.S_oeis_a374242
open Finset

noncomputable section

namespace A374242H2

private def profile (k : ℤ) : ℤ :=
  1 + (k / 2) ^ 2 + (k % 2) * (k / 2)

private theorem profile_even (k : ℤ) : profile (-k) = profile k := by
  unfold profile
  by_cases h : k % 2 = 0
  · have e : (-k) % 2 = 0 := by omega
    have q : (-k) / 2 = -(k / 2) := by omega
    rw [e, q, h]
    ring
  · have e : (-k) % 2 = 1 := by omega
    have q : (-k) / 2 = -(k / 2) - 1 := by omega
    rw [e, q, show k % 2 = 1 by omega]
    ring

private theorem profile_diff (k : ℤ) :
    profile (k+1) - 2*profile k + profile (k-1) = k % 2 := by
  unfold profile
  by_cases h : k % 2 = 0
  · rw [h, show (k+1)%2=1 by omega, show (k-1)%2=1 by omega,
      show (k+1)/2=k/2 by omega, show (k-1)/2=k/2-1 by omega]
    ring
  · rw [show k%2=1 by omega, show (k+1)%2=0 by omega, show (k-1)%2=0 by omega,
      show (k+1)/2=k/2+1 by omega, show (k-1)/2=k/2 by omega]
    ring

private def predicted (d : ℤ) (B : ℤ → ℤ) (k : ℤ) : ℤ :=
  let j := k % d
  let l := k / d
  if j = 0 then profile l else B j + l * (B j - B (d-j))

private theorem predicted_at (d : ℤ) (B : ℤ → ℤ) (hd : 0 < d) (l j : ℤ)
    (hj : 0 ≤ j) (hj' : j < d) :
    predicted d B (l*d+j) = if j=0 then profile l else B j + l*(B j-B (d-j)) := by
  have hm : (l*d+j)%d = j := by
    rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hj hj']
  have hq : (l*d+j)/d = l := by
    have := Int.emod_add_mul_ediv (l*d+j) d
    rw [hm] at this
    apply mul_left_cancel₀ (show d ≠ 0 by omega)
    linear_combination this
  simp [predicted, hm, hq]

private theorem predicted_shift (d : ℤ) (B : ℤ → ℤ) (hd : 0 < d) (k m : ℤ) :
    predicted d B (k+m*d) =
      if k%d=0 then profile (k/d+m)
      else B (k%d)+(k/d+m)*(B (k%d)-B (d-k%d)) := by
  have e : k+m*d = (k/d+m)*d+k%d := by
    have := Int.emod_add_mul_ediv k d
    linear_combination -this
  rw [e, predicted_at d B hd _ _ (Int.emod_nonneg _ (ne_of_gt hd)) (Int.emod_lt_of_pos _ hd)]

private theorem predicted_even (d : ℤ) (B : ℤ → ℤ) (hd : 0 < d) (k : ℤ) :
    predicted d B (-k) = predicted d B k := by
  have hk := Int.emod_add_mul_ediv k d
  have hj := Int.emod_nonneg k (ne_of_gt hd)
  have hj' := Int.emod_lt_of_pos k hd
  by_cases h : k%d=0
  · have e : -k = (-(k/d))*d+0 := by rw [h] at hk; linear_combination hk
    rw [e, predicted_at d B hd _ 0 (by omega) hd]
    simp [predicted, h, profile_even]
  · have e : -k = (-(k/d)-1)*d+(d-k%d) := by linear_combination hk
    rw [e, predicted_at d B hd _ _ (by omega) (by omega)]
    simp only [if_neg (show d-k%d ≠ 0 by omega), predicted, if_neg h,
      show d-(d-k%d)=k%d by omega]
    ring

private theorem predicted_second (d : ℤ) (B : ℤ → ℤ) (hd : 0 < d) (k : ℤ) :
    predicted d B (k+d) - 2*predicted d B k + predicted d B (k-d) =
      if k%d=0 then (k/d)%2 else 0 := by
  have h₁ := predicted_shift d B hd k 1
  have h₂ := predicted_shift d B hd k (-1)
  rw [one_mul] at h₁
  rw [neg_one_mul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h₂
  rw [h₁, h₂]
  unfold predicted
  dsimp only
  split_ifs <;> first | exact profile_diff _ | ring

private theorem predicted_fourth (d : ℤ) (B : ℤ → ℤ) (hd : 0 < d) (k : ℤ) :
    predicted d B (k+3*d) - predicted d B (k+2*d) -
      predicted d B (k+d) + predicted d B k = if k%d=0 then 1 else 0 := by
  have hdif₁ := predicted_second d B hd (k+2*d)
  have hdif₂ := predicted_second d B hd (k+d)
  have hmod (m : ℤ) : (k+m*d)%d=k%d := Int.add_mul_emod_self_right ..
  rw [hmod] at hdif₁
  rw [show k+d=k+1*d by ring, hmod] at hdif₂
  rw [show (k+2*d)/d=k/d+2 by exact Int.add_mul_ediv_right _ _ (ne_of_gt hd)] at hdif₁
  rw [show (k+1*d)/d=k/d+1 by exact Int.add_mul_ediv_right _ _ (ne_of_gt hd)] at hdif₂
  rw [show k+2*d+d=k+3*d by ring, show k+2*d-d=k+d by ring] at hdif₁
  rw [show k+1*d+d=k+2*d by ring, show k+1*d-d=k by ring, one_mul] at hdif₂
  by_cases h : k%d=0 <;> simp [h] at hdif₁ hdif₂ ⊢ <;> omega


private abbrev Vec := ℕ →₀ ℤ
private abbrev Kernel := ℕ → ℕ → ℤ

private def e (i : ℕ) : Vec := Finsupp.single i 1
private def D (d i : ℕ) : Vec := e (i+d) - e i
private def W (d i : ℕ) : Vec := D d (i+2*d) - D d i
private def V (d i : ℕ) : Vec := W d (i+d) - W d i

private def pair (K : Kernel) (u v : Vec) : ℤ :=
  u.sum fun i x => x * (v.sum fun j y => K i j * y)

private theorem pair_apply (K : Kernel) (u v : Vec) :
    pair K u v = ∑ i ∈ u.support, ∑ j ∈ v.support, u i * (K i j * v j) := by
  simp only [pair, Finsupp.sum, Finset.mul_sum]

private theorem pair_sub_left (K : Kernel) (u v w : Vec) :
    pair K (u-v) w = pair K u w - pair K v w := by
  simp only [pair]
  exact Finsupp.sum_sub_index fun _ _ _ => sub_mul ..

private theorem pair_sub_right (K : Kernel) (u v w : Vec) :
    pair K u (v-w) = pair K u v - pair K u w := by
  simp only [pair]
  have h (i : ℕ) :
      ((v-w).sum fun j y => K i j*y) =
        (v.sum fun j y => K i j*y) - (w.sum fun j y => K i j*y) :=
    Finsupp.sum_sub_index fun _ _ _ => mul_sub ..
  simp only [h, mul_sub]
  exact Finset.sum_sub_distrib (G := ℤ) (s := u.support) _ _

private theorem pair_symm (K : Kernel) (h : ∀ i j, K i j = K j i) (u v : Vec) :
    pair K u v = pair K v u := by
  rw [pair_apply, pair_apply, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [h i j]
  ring

private theorem pair_e (K : Kernel) (i j : ℕ) : pair K (e i) (e j) = K i j := by
  simp [pair, e, Finsupp.sum_single_index]

private theorem pair_congr (K L : Kernel) (u v : Vec)
    (h : ∀ i ∈ u.support, ∀ j ∈ v.support, K i j = L i j) :
    pair K u v = pair L u v := by
  simp only [pair_apply]
  exact Finset.sum_congr rfl fun i hi =>
    Finset.sum_congr rfl fun j hj => by rw [h i hi j hj]

private theorem pair_add_kernel (K L : Kernel) (u v : Vec) :
    pair (fun i j => K i j + L i j) u v = pair K u v + pair L u v := by
  simp only [pair_apply, add_mul, mul_add, Finset.sum_add_distrib]

private def prediction (d : ℕ) (B : ℤ → ℤ) : Kernel :=
  fun i j => predicted d B ((j : ℤ)-i)

private theorem prediction_symm (d : ℕ) (B : ℤ → ℤ) (hd : 0 < d) (i j : ℕ) :
    prediction d B i j = prediction d B j i := by
  unfold prediction
  rw [show (j : ℤ)-i = -((i : ℤ)-j) by ring]
  exact predicted_even d B (by exact_mod_cast hd) _

private theorem e_W (d : ℕ) (B : ℤ → ℤ) (hd : 0 < d) (i j : ℕ) :
    pair (prediction d B) (e i) (W d j) = if i%d=j%d then 1 else 0 := by
  simp only [W, D, pair_sub_right, pair_e, prediction, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have h₁ : (j:ℤ)+2*d+d-i = (j-i)+3*d := by ring
  have h₂ : (j:ℤ)+2*d-i = (j-i)+2*d := by ring
  have h₃ : (j:ℤ)+d-i = (j-i)+d := by ring
  rw [h₁, h₂, h₃]
  have hm : ((j:ℤ)-i)%(d:ℤ)=0 ↔ i%d=j%d := by
    rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.natCast_mod, ← Int.natCast_mod,
      Nat.cast_inj, eq_comm]
  have hh := predicted_fourth d B (by exact_mod_cast hd) ((j:ℤ)-i)
  simp only [hm] at hh
  linear_combination hh

private theorem D_D (d : ℕ) (B : ℤ → ℤ) (hd : 0 < d) (i j : ℕ) :
    pair (prediction d B) (D d i) (D d j) =
      -(if ((j:ℤ)-i)%d=0 then (((j:ℤ)-i)/d)%2 else 0) := by
  simp only [D, pair_sub_left, pair_sub_right, pair_e, prediction, Nat.cast_add]
  rw [show (j:ℤ)+d-(i+d) = j-i by ring,
    show (j:ℤ)-(i+d) = j-i-d by ring, show (j:ℤ)+d-i = j-i+d by ring]
  linear_combination -(predicted_second d B (by exact_mod_cast hd) ((j:ℤ)-i))

private theorem D_W (d : ℕ) (B : ℤ → ℤ) (hd : 0 < d) (i j : ℕ) :
    pair (prediction d B) (D d i) (W d j) = 0 := by
  rw [D, pair_sub_left, e_W d B hd, e_W d B hd]
  simp

private theorem W_W (d : ℕ) (B : ℤ → ℤ) (hd : 0 < d) (i j : ℕ) :
    pair (prediction d B) (W d i) (W d j) = 0 := by
  rw [W, pair_sub_left, D_W d B hd, D_W d B hd, sub_zero]

private theorem pair_V (d : ℕ) (B : ℤ → ℤ) (hd : 0 < d) (u : Vec) (j : ℕ) :
    pair (prediction d B) u (V d j) = 0 := by
  simp only [pair]
  apply Finset.sum_eq_zero
  intro i _
  suffices (V d j).sum (fun k y => prediction d B i k * y) = 0 by simp [this]
  have hh : pair (prediction d B) (e i) (V d j) = 0 := by
    rw [V, pair_sub_right, e_W d B hd, e_W d B hd]
    simp
  simpa [pair, e, Finsupp.sum_single_index] using hh


private def supported (u : Vec) (a b : ℕ) : Prop :=
  ∀ k ∈ u.support, a ≤ k ∧ k ≤ b

private theorem supported.weaken {u : Vec} {a b c f : ℕ} (h : supported u a b)
    (ha : c ≤ a) (hb : b ≤ f) : supported u c f :=
  fun k hk => ⟨ha.trans (h k hk).1, (h k hk).2.trans hb⟩

private theorem supported.sub {u v : Vec} {a b : ℕ}
    (hu : supported u a b) (hv : supported v a b) : supported (u-v) a b := by
  intro k hk
  by_cases hku : k ∈ u.support
  · exact hu k hku
  · apply hv k
    by_contra hkv
    rw [Finsupp.mem_support_iff, Finsupp.sub_apply,
      Finsupp.notMem_support_iff.mp hku, Finsupp.notMem_support_iff.mp hkv, sub_zero] at hk
    exact hk rfl

private theorem e_supported (i : ℕ) : supported (e i) i i := by
  intro k hk
  have : k = i := by simpa [e] using hk
  omega

private theorem D_supported (d i : ℕ) : supported (D d i) i (i+d) :=
  ((e_supported _).weaken (by omega) (by omega)).sub
    ((e_supported _).weaken (by omega) (by omega))

private theorem W_supported (d i : ℕ) : supported (W d i) i (i+3*d) :=
  ((D_supported _ _).weaken (by omega) (by omega)).sub
    ((D_supported _ _).weaken (by omega) (by omega))

private theorem V_supported (d i : ℕ) : supported (V d i) i (i+4*d) :=
  ((W_supported _ _).weaken (by omega) (by omega)).sub
    ((W_supported _ _).weaken (by omega) (by omega))

private theorem e_top (i : ℕ) : e i i = 1 := by simp [e]

private theorem D_top (d i : ℕ) (hd : 0 < d) : D d i (i+d) = 1 := by
  simp (disch := omega) [D, e]

private theorem W_top (d i : ℕ) (hd : 0 < d) : W d i (i+3*d) = 1 := by
  simp (disch := omega) [W, D, e, show i+2*d+d=i+3*d by omega]

private theorem V_top (d i : ℕ) (hd : 0 < d) : V d i (i+4*d) = 1 := by
  simp (disch := omega) [V, W, D, e,
    show i+d+2*d+d=i+4*d by omega]

private theorem V_bottom (d i : ℕ) (hd : 0 < d) : V d i i = -1 := by
  simp (disch := omega) [V, W, D, e]

/-- Index the difference vectors by the last coordinate in their support. -/
private def basisVec (d k : ℕ) : Vec :=
  if k < d then e k
  else if k < 2*d then D d (k-d)
  else if k < 3*d then D d (k-d)
  else if k < 4*d then W d (k-3*d)
  else V d (k-4*d)

private theorem basis_x (d i : ℕ) (hi : i < d) : basisVec d i = e i := by
  simp [basisVec, hi]

private theorem basis_p (d i : ℕ) (hi : i < d) : basisVec d (i+d) = D d i := by
  simp [basisVec, if_pos (show i+d<2*d by omega)]

private theorem basis_q (d i : ℕ) (hi : i < d) : basisVec d (i+2*d) = D d (i+d) := by
  simp [basisVec, if_neg (show ¬i+2*d<d by omega),
    if_pos (show i+2*d<3*d by omega), show i+2*d-d=i+d by omega]

private theorem basis_w (d i : ℕ) (hi : i < d) : basisVec d (i+3*d) = W d i := by
  simp [basisVec, if_neg (show ¬i+3*d<d by omega), if_neg (show ¬i+3*d<2*d by omega),
    if_pos (show i+3*d<4*d by omega)]

private theorem basis_v (d i : ℕ) : basisVec d (i+4*d) = V d i := by
  simp [basisVec, if_neg (show ¬i+4*d<d by omega), if_neg (show ¬i+4*d<2*d by omega),
    if_neg (show ¬i+4*d<3*d by omega)]

private theorem basis_supported (d k : ℕ) : supported (basisVec d k) 0 k := by
  unfold basisVec
  split_ifs
  · exact (e_supported _).weaken (by omega) (by omega)
  · exact (D_supported _ _).weaken (by omega) (by omega)
  · exact (D_supported _ _).weaken (by omega) (by omega)
  · exact (W_supported _ _).weaken (by omega) (by omega)
  · exact (V_supported _ _).weaken (by omega) (by omega)

private theorem basis_top (d k : ℕ) (hd : 0 < d) : basisVec d k k = 1 := by
  unfold basisVec
  split_ifs
  · exact e_top _
  · simpa only [show k-d+d=k by omega] using D_top d (k-d) hd
  · simpa only [show k-d+d=k by omega] using D_top d (k-d) hd
  · simpa only [show k-3*d+3*d=k by omega] using W_top d (k-3*d) hd
  · simpa only [show k-4*d+4*d=k by omega] using V_top d (k-4*d) hd

private def toeplitz (a : ℕ → ℤ) : Kernel :=
  fun i j => a (((j:ℤ)-i).natAbs)

private theorem toeplitz_symm (a : ℕ → ℤ) (i j : ℕ) : toeplitz a i j = toeplitz a j i := by
  unfold toeplitz
  rw [show (j:ℤ)-i = -((i:ℤ)-j) by ring, Int.natAbs_neg]

private theorem abs_dist_bound {i j a b : ℕ} (hia : a ≤ i) (hib : i ≤ b)
    (hja : a ≤ j) (hjb : j ≤ b) : ((j:ℤ)-i).natAbs ≤ b-a := by omega

private theorem agrees_on_ball (d : ℕ) (B : ℤ → ℤ) (hd : 0 < d) (a : ℕ → ℤ) (m : ℕ)
    (ha : ∀ k < m, a k = predicted d B k) {i j : ℕ} (h : ((j:ℤ)-i).natAbs < m) :
    toeplitz a i j = prediction d B i j := by
  rw [toeplitz, prediction, ha _ h, Int.natCast_natAbs]
  by_cases hsgn : 0 ≤ (j:ℤ)-i
  · rw [abs_of_nonneg hsgn]
  · rw [abs_of_neg (by omega), predicted_even d B (by exact_mod_cast hd)]

private theorem pair_agrees (d : ℕ) (B : ℤ → ℤ) (hd : 0 < d) (a : ℕ → ℤ) (m : ℕ)
    (ha : ∀ k < m, a k = predicted d B k) {u v : Vec} {lo hi : ℕ}
    (hu : supported u lo hi) (hv : supported v lo hi) (hspan : hi-lo < m) :
    pair (toeplitz a) u v = pair (prediction d B) u v := by
  apply pair_congr
  intro i hi' j hj'
  exact agrees_on_ball d B hd a m ha
    ((abs_dist_bound (hu i hi').1 (hu i hi').2 (hv j hj').1 (hv j hj').2).trans_lt hspan)

private theorem pair_corner (c : ℤ) (i j : ℕ) (u v : Vec) :
    pair (fun k l => if k=i ∧ l=j then c else 0) u v = u i * (c * v j) := by
  simp only [pair_apply, ite_and, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.sum_ite_irrel]
  by_cases hi : i ∈ u.support <;> by_cases hj : j ∈ v.support <;>
    simp_all

private theorem V_pair_border (d h : ℕ) (B : ℤ → ℤ) (hd : 0 < d) (a : ℕ → ℤ)
    (ha : ∀ k < 4*d+h, a k = predicted d B k) {i j : ℕ}
    (hi : i < h) (hj : j < h) (hji : j ≤ i) :
    pair (toeplitz a) (V d i) (V d (h+j)) =
      if i=j then -(a (4*d+h)-predicted d B (4*d+h : ℕ)) else 0 := by
  obtain (hji' | heq) := lt_or_eq_of_le hji
  · rw [if_neg (by omega)]
    rw [pair_agrees d B hd a _ ha (lo := i) (hi := h+j+4*d) ((V_supported d i).weaken (by omega) (by omega :
      i+4*d ≤ h+j+4*d)) ((V_supported d (h+j)).weaken (by omega) le_rfl)
      (by omega), pair_V d B hd]
  · subst j
    rw [if_pos rfl]
    let c := a (4*d+h)-predicted d B (4*d+h : ℕ)
    let L : Kernel := fun k l => if k=i ∧ l=h+i+4*d then c else 0
    have eqpair : pair (toeplitz a) (V d i) (V d (h+i)) =
        pair (fun k l => prediction d B k l + L k l) (V d i) (V d (h+i)) := by
      apply pair_congr
      intro k hk l hl
      have ⟨hklo, hkhi⟩ := V_supported d i k hk
      have ⟨hllo, hlhi⟩ := V_supported d (h+i) l hl
      by_cases he : k=i ∧ l=h+i+4*d
      · obtain ⟨hk', hl'⟩ := he
        rw [hk', hl']
        have he'' : ((↑(h+i+4*d):ℤ)-↑i) = ↑(4*d+h : ℕ) := by push_cast; ring
        simp only [toeplitz, prediction, he'', Int.natAbs_natCast, L, and_self, if_true, c]
        ring
      · rw [show L k l = 0 from if_neg he, add_zero]
        apply agrees_on_ball d B hd a _ ha
        omega
    rw [eqpair, pair_add_kernel, pair_V d B hd, zero_add]
    change pair (fun k l => if k=i ∧ l=h+i+4*d then c else 0) _ _ = -c
    rw [pair_corner, V_bottom d i hd, V_top d (h+i) hd]
    ring

private theorem pair_matrix {n : ℕ} (K : Kernel) (u v : Vec)
    (hu : ∀ k ∈ u.support, k < n) (hv : ∀ k ∈ v.support, k < n) :
    pair K u v = ∑ i : Fin n, ∑ j : Fin n, u i * (K i j * v j) := by
  rw [pair_apply, Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin n, u i * (K i j * v j))]
  have eqsum (i : ℕ) : (∑ j ∈ v.support, u i * (K i j * v j)) =
      ∑ j : Fin n, u i * (K i j * v j) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => u i * (K i j * v j))]
    apply Finset.sum_subset (fun j hj => Finset.mem_range.mpr (hv j hj))
    intro j _ hj
    simp [Finsupp.notMem_support_iff.mp hj]
  simp_rw [eqsum]
  apply Finset.sum_subset (fun i hi => Finset.mem_range.mpr (hu i hi))
  intro i _ hi
  simp [Finsupp.notMem_support_iff.mp hi]


private theorem D_D_small (d : ℕ) (B : ℤ → ℤ) (hd : 0 < d) (i j : ℕ)
    (hi : i < d) (hj : j < d) :
    pair (prediction d B) (D d i) (D d j) = 0 := by
  rw [D_D d B hd]
  have hm : ((j:ℤ)-i)%d=0 ↔ i=j := by
    rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero,
      Int.emod_eq_of_lt (by omega) (by omega : (j:ℤ)<d),
      Int.emod_eq_of_lt (by omega) (by omega : (i:ℤ)<d)]
    omega
  by_cases he : i=j
  · subst j
    simp
  · rw [if_neg (mt hm.mp he), neg_zero]

private theorem D_D_neighbor (d : ℕ) (B : ℤ → ℤ) (hd : 0 < d) (i j : ℕ)
    (hi : i < d) (hj : j < d) :
    pair (prediction d B) (D d (i+d)) (D d j) = if i=j then -1 else 0 := by
  rw [D_D d B hd]
  push_cast
  rw [show (j:ℤ)-(i+d) = (j-i)+(-1)*d by ring, Int.add_mul_emod_self_right]
  have hm : ((j:ℤ)-i)%d=0 ↔ i=j := by
    rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero,
      Int.emod_eq_of_lt (by omega) (by omega : (j:ℤ)<d),
      Int.emod_eq_of_lt (by omega) (by omega : (i:ℤ)<d)]
    omega
  by_cases he : i=j
  · subst j
    have hh : ((-1:ℤ)*(d:ℤ))/d=-1 := Int.mul_ediv_cancel _ (by omega)
    simp only [sub_self, zero_add, hh, Int.zero_emod, if_true]
    decide
  · rw [if_neg (mt hm.mp he), if_neg he, neg_zero]

private def leftIndex (d h k : ℕ) : ℕ :=
  if k < d then k+2*d else if k < 2*d then k-d else k-2*d+h+4*d

private def rightIndex (d k : ℕ) : ℕ :=
  if k < d then k+d else if k < 2*d then k-d+3*d else k-2*d+4*d

private def gramOrder (d h : ℕ) :
    Fin (2*d+h) ⊕ Fin (2*d+h) ≃ Fin (4*d+2*h) := by
  let f : Fin (2*d+h) ⊕ Fin (2*d+h) → Fin (4*d+2*h) :=
    Sum.elim (fun i => ⟨leftIndex d h i, by unfold leftIndex; split_ifs <;> omega⟩)
      (fun i => ⟨rightIndex d i, by unfold rightIndex; split_ifs <;> omega⟩)
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨?_, ?_⟩)
  · intro x y he
    have hv := congrArg Fin.val he
    rcases x with i|i <;> rcases y with j|j <;>
      simp only [f, Sum.elim_inl, Sum.elim_inr, leftIndex, rightIndex] at hv
    · exact congrArg Sum.inl (Fin.ext (by split_ifs at hv <;> omega))
    · exfalso; split_ifs at hv <;> omega
    · exfalso; split_ifs at hv <;> omega
    · exact congrArg Sum.inr (Fin.ext (by split_ifs at hv <;> omega))
  · simp
    omega

private theorem det_hyperbolic {t : ℕ} (B L : Matrix (Fin t) (Fin t) ℤ) :
    (Matrix.fromBlocks B L L.transpose 0).det = (-1)^t * L.det^2 := by
  let J : Matrix (Fin t ⊕ Fin t) (Fin t ⊕ Fin t) ℤ := Matrix.fromBlocks 0 1 1 0
  let P : Matrix (Fin t ⊕ Fin t) (Fin t ⊕ Fin t) ℤ := Matrix.fromBlocks 1 0 1 1
  have hp : P.det = 1 := by simp [P]
  have hjp : J * P = Matrix.fromBlocks (1 : Matrix (Fin t) (Fin t) ℤ) 1 1 0 := by
    simp [J, P, Matrix.fromBlocks_multiply]
  have hj : J.det = (-1)^t := by
    calc
      J.det = (J * P).det := by rw [Matrix.det_mul, hp, mul_one]
      _ = (-1)^t := by
        rw [hjp, Matrix.det_fromBlocks_one₁₁, Matrix.one_mul, zero_sub, Matrix.det_neg]
        simp
  have hmul : Matrix.fromBlocks B L L.transpose 0 * J =
      Matrix.fromBlocks L B 0 L.transpose := by
    simp [J, Matrix.fromBlocks_multiply]
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, hj, Matrix.det_fromBlocks_zero₂₁, Matrix.det_transpose] at hdet
  have hpow : ((-1 : ℤ)^t)^2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  calc
    (Matrix.fromBlocks B L L.transpose 0).det =
        ((Matrix.fromBlocks B L L.transpose 0).det * (-1)^t) * (-1)^t := by
      rw [mul_assoc, ← pow_two, hpow, mul_one]
    _ = (-1)^t * L.det^2 := by rw [hdet]; ring

set_option maxHeartbeats 2000000 in
/-- The first deviation contributes two triangular blocks, while the two
central diagonal blocks contribute only units. -/
private theorem determinant (d h : ℕ) (B : ℤ → ℤ) (hd : 0 < d) (a : ℕ → ℤ)
    (ha : ∀ k < 4*d+h, a k = predicted d B k) :
    (Matrix.of (fun i j : Fin (4*d+2*h) => toeplitz a i j)).det =
      (-1)^h * (a (4*d+h)-predicted d B (4*d+h : ℕ))^(2*h) := by
  classical
  let n := 4*d+2*h
  let t := 2*d+h
  let T : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => toeplitz a i j
  let U : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => basisVec d i j
  have hU : U.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular U ?_]
    · simp [U, basis_top d _ hd]
    · intro i j hij
      change i.val < j.val at hij
      apply Finsupp.notMem_support_iff.mp
      intro hh
      have := (basis_supported d i j hh).2
      omega
  let g (i j : ℕ) := pair (toeplitz a) (basisVec d i) (basisVec d j)
  have hsym (i j : ℕ) : g i j = g j i := pair_symm _ (toeplitz_symm a) _ _
  have hmat (i j : Fin n) : (U*T*U.transpose) i j = g i j := by
    change _ = pair _ _ _
    rw [pair_matrix _ _ _ (n := n)
      (fun k hk => ((basis_supported d i k hk).2).trans_lt i.isLt)
      (fun k hk => ((basis_supported d j k hk).2).trans_lt j.isLt)]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, U, T, Matrix.of_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  have hcentral (i j : ℕ) (hi : i < 4*d) (hj : j < 4*d) :
      g i j = pair (prediction d B) (basisVec d i) (basisVec d j) :=
    pair_agrees d B hd a _ ha ((basis_supported _ _).weaken le_rfl (show i ≤ 4*d-1 by omega))
      ((basis_supported _ _).weaken le_rfl (show j ≤ 4*d-1 by omega)) (by omega)
  have hearly (i j : ℕ) (hi : i < 4*d+h) (hj : j < h) : g i (j+4*d) = 0 := by
    unfold g
    rw [basis_v d j]
    rw [pair_agrees d B hd a _ ha (lo := 0) (hi := 4*d+h-1)
      ((basis_supported d i).weaken le_rfl (by omega))
      ((V_supported d j).weaken (by omega) (by omega)) (by omega), pair_V d B hd]
  have Ycentral (i : ℕ) (hi : i < 2*d) : rightIndex d i < 4*d := by
    unfold rightIndex
    split_ifs <;> omega
  have Yearly (i : ℕ) (hi : 2*d ≤ i) : rightIndex d i = i-2*d+4*d := by
    rw [rightIndex, if_neg (by omega), if_neg (by omega)]
  have Xcentral (i : ℕ) (hi : i < 2*d) : leftIndex d h i < 4*d := by
    unfold leftIndex
    split_ifs <;> omega
  have nearly' (i : Fin t) (hi : 2*d ≤ i.val) : i.val-2*d < h := by
    have := i.isLt
    dsimp [t] at this
    omega
  have hY (i j : Fin t) : g (rightIndex d i) (rightIndex d j) = 0 := by
    by_cases hj : j.val < 2*d
    · by_cases hi : i.val < 2*d
      · rw [hcentral _ _ (Ycentral _ hi) (Ycentral _ hj)]
        by_cases hi' : i.val < d <;> by_cases hj' : j.val < d
        · rw [rightIndex, if_pos hi', rightIndex, if_pos hj', basis_p d _ hi', basis_p d _ hj']
          exact D_D_small d B hd _ _ hi' hj'
        · rw [rightIndex, if_pos hi', rightIndex, if_neg hj', if_pos hj, basis_p d _ hi',
            basis_w d _ (by omega), D_W d B hd]
        · rw [rightIndex, if_neg hi', if_pos hi, rightIndex, if_pos hj',
            basis_w d _ (by omega), basis_p d _ hj', pair_symm _ (prediction_symm d B hd),
            D_W d B hd]
        · rw [rightIndex, if_neg hi', if_pos hi, rightIndex, if_neg hj', if_pos hj,
            basis_w d _ (by omega), basis_w d _ (by omega), W_W d B hd]
      · rw [hsym, Yearly i.val (by omega)]
        exact hearly (rightIndex d j) (i.val-2*d) ((Ycentral _ hj).trans_le (by omega))
          (nearly' i (by omega))
    · rw [Yearly j.val (by omega)]
      have hi : rightIndex d i < 4*d+h := by
        by_cases hh : i.val < 2*d
        · exact (Ycentral _ hh).trans_le (by omega)
        · rw [Yearly _ (by omega)]
          have := nearly' i (by omega)
          omega
      exact hearly (rightIndex d i) (j.val-2*d) hi (nearly' j (by omega))
  let L : Matrix (Fin t) (Fin t) ℤ := Matrix.of fun i j => g (leftIndex d h i) (rightIndex d j)
  let diag (k : ℕ) : ℤ :=
    if k < d then -1 else if k < 2*d then 1 else -(a (4*d+h)-predicted d B (4*d+h : ℕ))
  have hL (i j : Fin t) (hij : i.val ≤ j.val) :
      L i j = if i.val=j.val then diag i else 0 := by
    change g (leftIndex d h i) (rightIndex d j) = _
    by_cases hj : j.val < 2*d
    · have hi : i.val < 2*d := by omega
      rw [hcentral _ _ (Xcentral _ hi) (Ycentral _ hj)]
      by_cases hi' : i.val < d <;> by_cases hj' : j.val < d
      · rw [leftIndex, if_pos hi', rightIndex, if_pos hj', basis_q d _ hi',
          basis_p d _ hj', D_D_neighbor d B hd _ _ hi' hj']
        simp only [diag, if_pos hi']
      · rw [leftIndex, if_pos hi', rightIndex, if_neg hj', if_pos hj, basis_q d _ hi',
          basis_w d _ (by omega), D_W d B hd, if_neg (by omega)]
      · omega
      · rw [leftIndex, if_neg hi', if_pos hi, rightIndex, if_neg hj', if_pos hj,
          basis_x d _ (by omega), basis_w d _ (by omega), e_W d B hd,
          Nat.mod_eq_of_lt (by omega : i.val-d<d), Nat.mod_eq_of_lt (by omega : j.val-d<d)]
        simp only [diag, if_neg hi', if_pos hi]
        have he : i.val-d=j.val-d ↔ i.val=j.val := by omega
        simp only [he]
    · rw [Yearly _ (by omega)]
      by_cases hi : i.val < 2*d
      · rw [hearly (leftIndex d h i) (j.val-2*d) ((Xcentral _ hi).trans_le (by omega))
          (nearly' j (by omega)), if_neg (by omega)]
      · rw [leftIndex, if_neg (by omega), if_neg hi, hsym]
        change pair (toeplitz a) _ _ = _
        rw [basis_v d (j.val-2*d),
          show i.val-2*d+h+4*d = (h+(i.val-2*d))+4*d by omega, basis_v,
          V_pair_border d h B hd a ha (nearly' j (by omega)) (nearly' i (by omega)) (by omega)]
        simp only [diag, if_neg (show ¬i.val < d by omega), if_neg hi]
        have he : j.val-2*d=i.val-2*d ↔ i.val=j.val := by omega
        simp only [he]
  have htri : L.IsLowerTriangular := by
    intro i j hij
    change i.val < j.val at hij
    rw [hL i j hij.le, if_neg (by omega)]
  have hdiag : L.det = (-1)^d * (-(a (4*d+h)-predicted d B (4*d+h : ℕ)))^h := by
    rw [Matrix.det_of_isLowerTriangular L htri]
    simp_rw [hL _ _ le_rfl]
    simp only [ite_true]
    rw [Fin.prod_univ_eq_prod_range diag]
    dsimp only [t]
    rw [show 2*d+h=d+(d+h) by omega, Finset.prod_range_add, Finset.prod_range_add]
    have p₁ : ∀ i ∈ Finset.range d, diag i = -1 := by
      intro i hi
      simp [diag, Finset.mem_range.mp hi]
    have p₂ : ∀ i ∈ Finset.range d, diag (d+i) = 1 := by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      unfold diag
      rw [if_neg (by omega), if_pos (by omega)]
    have p₃ : ∀ i ∈ Finset.range h, diag (d+(d+i)) =
        -(a (4*d+h)-predicted d B (4*d+h : ℕ)) := by
      intro i _
      unfold diag
      rw [if_neg (by omega), if_neg (by omega)]
    rw [Finset.prod_congr rfl p₁, Finset.prod_congr rfl p₂, Finset.prod_congr rfl p₃]
    simp
  let E := gramOrder d h
  let C : Matrix (Fin t) (Fin t) ℤ := Matrix.of fun i j => g (leftIndex d h i) (leftIndex d h j)
  have hblock : (U*T*U.transpose).submatrix E E = Matrix.fromBlocks C L L.transpose 0 := by
    ext (i|i) (j|j) <;> rw [Matrix.submatrix_apply, hmat]
    · rfl
    · rfl
    · exact hsym _ _
    · exact hY _ _
  have hdet : T.det = (Matrix.fromBlocks C L L.transpose 0).det := by
    rw [← hblock, Matrix.det_submatrix_equiv_self, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, hU, one_mul, mul_one]
  change T.det = _
  rw [hdet, det_hyperbolic, hdiag]
  dsimp only [t]
  let c := a (4*d+h)-predicted d B (4*d+h : ℕ)
  change (-1:ℤ)^(2*d+h) * ((-1)^d * (-c)^h)^2 = (-1)^h*c^(2*h)
  have one (k : ℕ) : ((-1:ℤ)^k)^2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have hc : ((-c)^h)^2 = c^(2*h) := by
    rw [← pow_mul, Nat.mul_comm h 2, pow_mul (-c) 2 h, neg_sq, ← pow_mul]
  rw [pow_add, pow_mul (-1 : ℤ) 2 d, mul_pow, one, one_mul, hc]
  norm_num


private def period (r : ℕ) : ℕ := 2*r+1

/-- The values below (4d) occupy three singleton values and disjoint
eight-element intervals. The tail fills the unused values. -/
private structure Layout (r w : ℕ) where
  base : ℤ → ℤ
  tail : ℕ → ℤ
  base_bounds : ∀ j : ℤ, 1 ≤ j → j ≤ r → 4 ≤ base j ∧ base j+7 < 4*(period r:ℤ)+w
  base_order : ∀ i j : ℤ, 1 ≤ i → i < j → j ≤ r → base i+7 < base j
  tail_bounds : ∀ i < w, 4 ≤ tail i ∧ tail i < 4*(period r:ℤ)+w
  tail_inj : ∀ i j, i < w → j < w → tail i = tail j → i = j
  tail_gap : ∀ i < w, ∀ j : ℤ, 1 ≤ j → j ≤ r → tail i < base j ∨ base j+7 < tail i

private def partner (r : ℕ) (base : ℤ → ℤ) (j : ℤ) : ℤ :=
  if j ≤ r then base j+3 else base ((period r:ℤ)-j)+4

private theorem partner_low (r : ℕ) (base : ℤ → ℤ) (l j : ℤ)
    (hj : 1 ≤ j) (hr : j ≤ r) :
    predicted (period r) (partner r base) (l*(period r:ℤ)+j) = base j+(3-l) := by
  rw [predicted_at _ _ (by unfold period; omega) _ _ (by omega) (by unfold period; omega)]
  simp only [if_neg (show j ≠ 0 by omega), partner, if_pos hr,
    if_neg (show ¬(period r:ℤ)-j ≤ r by unfold period; omega), sub_sub_cancel]
  ring

private theorem partner_high (r : ℕ) (base : ℤ → ℤ) (l j : ℤ)
    (hj : 1 ≤ j) (hr : j ≤ r) :
    predicted (period r) (partner r base) (l*(period r:ℤ)+((period r:ℤ)-j)) =
      base j+(4+l) := by
  rw [predicted_at _ _ (by unfold period; omega) _ _ (by unfold period; omega) (by omega)]
  simp only [if_neg (show (period r:ℤ)-j ≠ 0 by unfold period; omega),
    partner, if_neg (show ¬(period r:ℤ)-j ≤ r by unfold period; omega), sub_sub_cancel, if_pos hr]
  ring

private theorem partner_multiple (r : ℕ) (base : ℤ → ℤ) (l : ℤ) :
    predicted (period r) (partner r base) (l*(period r:ℤ)) = profile l := by
  simpa only [add_zero, ite_true, eq_self_iff_true] using
    predicted_at (period r) (partner r base) (by unfold period; omega) l 0
      (by omega) (by unfold period; omega)

private def coefficients {r w : ℕ} (data : Layout r w) (k : ℕ) : ℤ :=
  if k < 4*period r then predicted (period r) (partner r data.base) k
  else data.tail (k-4*period r)

private theorem coefficients_zero {r w : ℕ} (data : Layout r w) : coefficients data 0 = 1 := by
  rw [coefficients, if_pos (by unfold period; omega)]
  simpa [profile] using partner_multiple r data.base 0

private theorem central_values (r : ℕ) (base : ℤ → ℤ) {k : ℕ}
    (hk : 0 < k) (hk' : k < 4*period r) :
    let a := predicted (period r) (partner r base) k
    (1 ≤ a ∧ a ≤ 3 ∧ (k:ℤ)=a*(period r:ℤ)) ∨
      ∃ j o : ℤ, 1 ≤ j ∧ j ≤ r ∧ 0 ≤ o ∧ o ≤ 7 ∧
        a = base j+o ∧
        (k:ℤ) = if o ≤ 3 then (3-o)*(period r:ℤ)+j
          else (o-4)*(period r:ℤ)+((period r:ℤ)-j) := by
  let d : ℤ := period r
  let l : ℤ := (k:ℤ)/d
  let s : ℤ := (k:ℤ)%d
  have hd : 0 < d := by dsimp [d, period]; omega
  have hls : (k:ℤ) = l*d+s := by
    dsimp [l, s]
    rw [Int.ediv_mul_add_emod]
  have hll : 0 ≤ l := Int.ediv_nonneg (by omega) hd.le
  have hlu : l < 4 := (Int.ediv_lt_iff_lt_mul hd).2 (by dsimp [d]; omega)
  have hsl : 0 ≤ s := Int.emod_nonneg _ (ne_of_gt hd)
  have hsu : s < d := Int.emod_lt_of_pos _ hd
  dsimp only
  by_cases he : s=0
  · left
    rw [he, add_zero] at hls
    have hl : l ≠ 0 := by intro hh; rw [hh, zero_mul] at hls; omega
    rw [hls, partner_multiple]
    have hp : profile l = l := by interval_cases l <;> norm_num [profile] at *
    rw [hp]
    exact ⟨by omega, by omega, rfl⟩
  · by_cases hrs : s ≤ r
    · right
      refine ⟨s, 3-l, by omega, hrs, by omega, by omega, ?_, ?_⟩
      · rw [hls, partner_low r base l s (by omega) hrs]
      · rw [if_pos (by omega), show 3-(3-l)=l by omega, hls]
    · right
      have hrd : d-s ≤ r := by dsimp [d, period] at *; omega
      refine ⟨d-s, 4+l, by omega, hrd, by omega, by omega, ?_, ?_⟩
      · rw [show (k:ℤ)=l*d+(d-(d-s)) by rw [hls, sub_sub_cancel],
          partner_high r base _ _ (by omega) hrd]
      · rw [if_neg (by omega), show 4+l-4=l by omega, hls, sub_sub_cancel]

private theorem coefficients_bounds {r w : ℕ} (data : Layout r w)
    {k : ℕ} (hk : 0 < k) (hn : k < 4*period r+w) :
    1 ≤ coefficients data k ∧ coefficients data k < (4*period r+w : ℕ) := by
  unfold coefficients
  split_ifs with hc
  · rcases central_values r data.base hk hc with ⟨ha, hb, _⟩ | ⟨j, o, hj, hj', ho, ho', he, _⟩
    · unfold period at *; omega
    · have := data.base_bounds j hj hj'
      push_cast
      omega
  · have := data.tail_bounds (k-4*period r) (by omega)
    push_cast
    omega

private theorem coefficients_inj {r w : ℕ} (data : Layout r w)
    {k u : ℕ} (hk : 0 < k) (hu : 0 < u) (hkn : k < 4*period r+w) (hun : u < 4*period r+w)
    (he : coefficients data k = coefficients data u) : k=u := by
  have mixed {i j : ℕ} (hi : 0 < i) (hic : i < 4*period r) (hjc : 4*period r ≤ j)
      (hjn : j < 4*period r+w) :
      predicted (period r) (partner r data.base) i ≠ data.tail (j-4*period r) := by
    intro heq
    have htail := data.tail_bounds (j-4*period r) (by omega)
    rcases central_values r data.base hi hic with ⟨ha, hb, _⟩ | ⟨s,o,hs,hs',ho,ho',he',_⟩
    · omega
    · have := data.tail_gap (j-4*period r) (by omega) s hs hs'
      omega
  unfold coefficients at he
  by_cases hc : k < 4*period r <;> by_cases hc' : u < 4*period r <;>
    simp only [hc, hc', if_true, if_false] at he
  · rcases central_values r data.base hk hc with ⟨ha, hb, ha'⟩ | ⟨s,o,hs,hs',ho,ho',he₁,hk'⟩
    all_goals
      rcases central_values r data.base hu hc' with ⟨hc₁, hc₂, hu'⟩ | ⟨v,p,hv,hv',hp,hp',he₂,hu'⟩
    · have huEq : (k:ℤ)=(u:ℤ) := by rw [ha', he, ← hu']
      exact_mod_cast huEq
    · have := data.base_bounds v hv hv'
      omega
    · have := data.base_bounds s hs hs'
      omega
    · have hsv : s=v := by
        by_contra hh
        obtain hlt | hgt := lt_or_gt_of_ne hh
        · have := data.base_order s v hs hlt hv'
          omega
        · have := data.base_order v s hv hgt hs'
          omega
      subst v
      have hop : o=p := by omega
      subst p
      omega
  · exact False.elim (mixed hk hc (by omega) hun he)
  · exact False.elim (mixed hu hc' (by omega) hkn he.symm)
  · have := data.tail_inj (k-4*period r) (u-4*period r) (by omega) (by omega) he
    omega

private theorem realize {n : ℕ} (a : ℕ → ℤ) (hzero : a 0 = 1)
    (hb : ∀ k, 0 < k → k < n → 1 ≤ a k ∧ a k < n)
    (hinj : ∀ k u, 0 < k → 0 < u → k < n → u < n → a k = a u → k = u) :
    ∃ σ : Equiv.Perm (Fin (n-1)),
        toep σ = Matrix.of (fun i j : Fin n => toeplitz a i j) := by
  let f : Fin (n-1) → Fin (n-1) := fun k =>
    ⟨(a (k.val+1)-1).toNat, by
      have := k.isLt
      obtain ⟨ha, ha'⟩ := hb (k.val+1) (by omega) (by omega)
      omega⟩
  have hf (k : Fin (n-1)) : ((f k).val : ℤ) + 1 = a (k.val+1) := by
    change (↑(a (k.val+1)-1).toNat : ℤ)+1 = _
    have := k.isLt
    obtain ⟨ha, _⟩ := hb (k.val+1) (by omega) (by omega)
    omega
  have f_inj : Function.Injective f := by
    intro i j he
    have hi := i.isLt
    have hj := j.isLt
    have he' : a (i.val+1) = a (j.val+1) := by rw [← hf, ← hf, he]
    apply Fin.ext
    have := hinj (i.val+1) (j.val+1) (by omega) (by omega) (by omega) (by omega) he'
    omega
  let σ := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨f_inj, rfl⟩)
  refine ⟨σ, ?_⟩
  ext i j
  have hi := i.isLt
  have hj := j.isLt
  let k := ((i.val:ℤ)-j.val).natAbs
  have hk : k < n := by dsimp [k]; omega
  have hd : ((j.val:ℤ)-i.val).natAbs = k := by
    simp only [k, show (j.val:ℤ)-i.val = -((i.val:ℤ)-j.val) by ring, Int.natAbs_neg]
  change (if k=0 then 1 else if h : k-1<n-1 then ((σ ⟨k-1,h⟩).val : ℤ)+1 else 0) =
    a (((j.val:ℤ)-i.val).natAbs)
  rw [hd]
  by_cases hz : k=0
  · simp [hz, hzero]
  · rw [if_neg hz, dif_pos (by omega)]
    change ((f ⟨k-1,_⟩).val : ℤ)+1 = a k
    rw [hf, show k-1+1=k by omega]


private def baseA (j : ℤ) : ℤ := 8*j-2
private def tailA (i : ℕ) : ℤ := if i=0 then 5 else 4

private def layoutA (r : ℕ) (hr : 1 ≤ r) : Layout r 2 where
  base := baseA
  tail := tailA
  base_bounds := by intros; simp only [baseA, period, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; omega
  base_order := by intros; unfold baseA; omega
  tail_bounds := by intro i hi; unfold tailA period; split_ifs <;> omega
  tail_inj := by intro i j hi hj he; unfold tailA at he; split_ifs at he <;> omega
  tail_gap := by intro i hi j hj hj'; unfold tailA baseA; split_ifs <;> omega

private def baseB (j : ℤ) : ℤ := if j=1 then 7 else if j=2 then 16 else 8*j+2
private def beta (r : ℕ) : ℤ := if r=2 then 24 else 25

private def tailB (r : ℕ) (i : ℕ) : ℤ :=
  match i with
  | 0 => 5
  | 1 => 6
  | 2 => 15
  | 3 => 49-beta r
  | 4 => 4
  | _ => beta r

private def layoutB (r : ℕ) (hr : 2 ≤ r) : Layout r 6 where
  base := baseB
  tail := tailB r
  base_bounds := by
    intro j hj hj'
    unfold baseB period
    split_ifs <;> omega
  base_order := by
    intro i j hi hij hj
    unfold baseB
    split_ifs <;> omega
  tail_bounds := by
    intro i hi
    interval_cases i <;> norm_num [tailB, beta, period] <;> (try split_ifs) <;> omega
  tail_inj := by
    intro i j hi hj he
    interval_cases i <;> interval_cases j <;> simp only [tailB, beta] at he <;>
      (try split_ifs at he) <;> omega
  tail_gap := by
    intro i hi j hj hj'
    interval_cases i <;> simp only [tailB, beta, baseB] <;> split_ifs <;> omega

private def tail18 (i : ℕ) : ℤ :=
  match i with
  | 0 => 5
  | 1 => 7
  | 2 => 16
  | 3 => 6
  | 4 => 4
  | _ => 17

private def layout18 : Layout 1 6 where
  base := fun _ => 8
  tail := tail18
  base_bounds := by intro j hj hj'; norm_num [period]
  base_order := by intros; omega
  tail_bounds := by intro i hi; interval_cases i <;> norm_num [tail18, period]
  tail_inj := by
    intro i j hi hj he
    interval_cases i <;> interval_cases j <;> norm_num [tail18] at *
  tail_gap := by
    intro i hi j hj hj'
    interval_cases i <;> norm_num [tail18]

private theorem witness_of_layout {r h : ℕ} (data : Layout r (2*h))
    (hh : Odd h)
    (hAgree : ∀ i < h, data.tail i =
      predicted (period r) (partner r data.base) ((4*period r+i : ℕ) : ℤ))
    (hDelta : let δ := data.tail h -
      predicted (period r) (partner r data.base) ((4*period r+h : ℕ) : ℤ)
      δ=1 ∨ δ= -1) :
    ∃ σ : Equiv.Perm (Fin (4*period r+2*h-1)),
      (toep (n:=4*period r+2*h) σ).det = -1 := by
  have hd : 0 < period r := by unfold period; omega
  let a := coefficients data
  obtain ⟨σ, hσ⟩ := realize a (coefficients_zero data)
    (fun _ => coefficients_bounds data) (fun _ _ => coefficients_inj data)
  refine ⟨σ, ?_⟩
  rw [hσ, determinant (period r) h (partner r data.base) hd a]
  · have htail : a (4*period r+h) = data.tail h := by
      simp [a, coefficients, show 4*period r+h-4*period r=h by omega]
    rw [htail]
    rcases hDelta with hδ|hδ
    · rw [hδ, one_pow, mul_one]
      exact hh.neg_one_pow
    · rw [hδ, pow_mul]
      norm_num
      exact hh.neg_one_pow
  · intro k hk
    dsimp [a, coefficients]
    split_ifs with hs
    · rfl
    · have hu : k-4*period r < h := by omega
      simpa only [show 4*period r+(k-4*period r)=k by omega] using hAgree _ hu

private theorem witnessA (r : ℕ) (hr : 1 ≤ r) :
    ∃ σ : Equiv.Perm (Fin (4*period r+2-1)),
      (toep (n:=4*period r+2) σ).det = -1 := by
  apply witness_of_layout (h:=1) (layoutA r hr) (by decide)
  · intro i hi
    have : i=0 := by omega
    subst i
    change 5 = predicted (period r) (partner r baseA) (↑(4*period r+0 : ℕ))
    push_cast
    rw [add_zero, partner_multiple]
    decide
  · change let δ := 4 - predicted (period r) (partner r baseA) (↑(4*period r+1 : ℕ))
      δ=1 ∨ δ= -1
    push_cast
    rw [partner_low r baseA 4 1 (by omega) (by omega)]
    norm_num [baseA]

private theorem beta_prediction (r : ℕ) (hr : 2 ≤ r) :
    predicted (period r) (partner r baseB) (4*(period r:ℤ)+3) = beta r := by
  by_cases he : r=2
  · subst r
    rw [show 4*(period 2:ℤ)+3 = 4*(period 2:ℤ)+((period 2:ℤ)-2) by decide,
      partner_high 2 baseB 4 2 (by omega) (by omega)]
    norm_num [baseB, beta]
  · rw [partner_low r baseB 4 3 (by omega) (by omega)]
    simp [baseB, beta, he]

private theorem witnessB (r : ℕ) (hr : 2 ≤ r) :
    ∃ σ : Equiv.Perm (Fin (4*period r+6-1)),
      (toep (n:=4*period r+6) σ).det = -1 := by
  apply witness_of_layout (h:=3) (layoutB r hr) (by decide)
  · intro i hi
    change tailB r i = predicted (period r) (partner r baseB) (↑(4*period r+i : ℕ))
    interval_cases i
    · push_cast
      rw [add_zero, partner_multiple]
      rfl
    · push_cast
      rw [partner_low r baseB 4 1 (by omega) (by omega)]
      norm_num [tailB, baseB]
    · push_cast
      rw [partner_low r baseB 4 2 (by omega) (by omega)]
      norm_num [tailB, baseB]
  · change let δ := (49-beta r) -
      predicted (period r) (partner r baseB) (↑(4*period r+3 : ℕ))
      δ=1 ∨ δ= -1
    push_cast
    rw [beta_prediction r hr]
    unfold beta
    split_ifs <;> decide

private theorem witness18 : ∃ σ : Equiv.Perm (Fin (18-1)), (toep (n:=18) σ).det = -1 := by
  apply witness_of_layout (h:=3) layout18 (by decide)
  · intro i hi
    interval_cases i <;> norm_num [layout18, tail18, period, predicted, partner, profile]
  · norm_num [layout18, tail18, period, predicted, partner, profile]

/-- Every order covered by H2 admits a permissible Toeplitz matrix of determinant −1. -/
theorem determinant_neg_one (n : ℕ) (hn : 14 ≤ n) (hmod : n % 4 = 2) :
    ∃ σ : Equiv.Perm (Fin (n-1)), (toep (n:=n) σ).det = -1 := by
  have hc : n % 8 = 6 ∨ n % 8 = 2 := by omega
  rcases hc with hc|hc
  · have he : n=4*period ((n-6)/8)+2 := by unfold period; omega
    have hr : 1 ≤ (n-6)/8 := by omega
    obtain ⟨r, hr', rfl⟩ : ∃ r, 1 ≤ r ∧ n=4*period r+2 := ⟨_, hr, he⟩
    exact witnessA r hr'
  · by_cases h18 : n=18
    · subst n
      exact witness18
    · have he : n=4*period ((n-10)/8)+6 := by unfold period; omega
      have hr : 2 ≤ (n-10)/8 := by omega
      obtain ⟨r, hr', rfl⟩ : ∃ r, 2 ≤ r ∧ n=4*period r+6 := ⟨_, hr, he⟩
      exact witnessB r hr'

end A374242H2

theorem oeis_a374242_case2Proof : OMA.R_oeis_a374242_R1.H2 := by
  intro n hn hmod σ hσ
  obtain ⟨τ, hτ⟩ := A374242H2.determinant_neg_one n hn hmod
  refine ⟨τ, ?_, ?_⟩
  · rw [hτ]
    decide
  · rw [hτ]
    rcases hσ with h|h <;> rw [h] <;> decide

end
end OMACombCase2


theorem OMA.solution : type_of% @OMA.S_oeis_a374242.main :=
  OMA.R_oeis_a374242_R1.main OMACombCase1.oeis_a374242_case1Proof OMACombCase2.oeis_a374242_case2Proof
