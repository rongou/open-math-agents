import OMAReductions.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1_H1_R1
import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Order.Minimal
import Mathlib.Order.Preorder.Finite
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Fixed rows for finite primitive E677 actions

A point has at most one fixing row. A minimal nontrivial normal subgroup gives
either group coordinates or a conjugacy class of self-normalizing subgroups.
On a regular prime-order group the rows are affine. We prove E255 if either
first slope moment is nonzero, or if at most three slopes occur. For the
nonzero-moment argument five neighboring-label equations and three integral
Bézout certificates restrict the characteristic, followed by an exact finite
check. The remaining prime-line case H1 has both slope sums zero. H2 treats higher-dimensional prime-field vector spaces with their vector
moment. H3 treats regular perfect groups and H4 the nonregular conjugacy class
in a perfect group.
The point-stabilizer case of order two is discharged inside the reduction.
-/

namespace OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1_H1_R1_H1_R1

namespace PrimitiveRows
variable {X K : Type*} [Group K] [MulAction K X] (L : X → K)
variable (law : ∀ x y, L y • (L x • (L (L y • x) • y)) = x)

include law

theorem predecessor (x y : X) :
    L (L y • x) • y = (L x)⁻¹ • ((L y)⁻¹ • x) := by
  calc
    L (L y • x) • y = (L x)⁻¹ • ((L y)⁻¹ • (L y • (L x • (L (L y • x) • y)))) := by simp
    _ = _ := by rw [law]

theorem canonical_fixer {x y : X} (h : L y • x = x) :
    y = L (L x • x) • x := by
  have back : (L y)⁻¹ • x = x := by
    calc (L y)⁻¹ • x = (L y)⁻¹ • (L y • x) := congrArg _ h.symm
         _ = x := inv_smul_smul _ _
  have eq := predecessor L law x y
  rw [h,back] at eq
  have e := law x x
  apply MulAction.injective (L x)
  calc L x • y = (L x)⁻¹ • x := eq
       _ = L x • (L (L x • x) • x) := by
         calc (L x)⁻¹ • x = (L x)⁻¹ • (L x • (L x • (L (L x • x) • x))) := congrArg _ e.symm
              _ = _ := inv_smul_smul _ _

end PrimitiveRows

open scoped BigOperators

namespace PrimitiveRows

variable {F : Type*} [Field F] [Fintype F]

/-- Summing the predecessor identity over a finite affine line gives a constraint
on every row, even when its slope depends on the label. -/
theorem affine_moment (a b : F → F) (nz : ∀ y, a y ≠ 0)
    (law : ∀ x y, a y * (a x * (a (a y * x + b y) * y + b (a y * x + b y)) + b x) + b y = x)
    (y : F) :
    (∑ x, (a x)⁻¹) * b y +
      ((∑ x, a x) * y + (∑ x, b x) + ∑ x, (a x)⁻¹ * b x) * a y =
      ∑ x, (a x)⁻¹ * x := by
  have rearrange (x : F) :
      (a (a y * x + b y) * y + b (a y * x + b y)) * a y =
        (a x)⁻¹ * x - (a x)⁻¹ * b y - (a x)⁻¹ * b x * a y := by
    apply (mul_left_cancel₀ (nz x))
    simp only [mul_sub, ← mul_assoc, mul_inv_cancel₀ (nz x), one_mul]
    linear_combination law x y
  have bij : Function.Bijective (fun x => a y * x + b y) := by
    constructor
    · intro u v h
      exact (mul_left_cancel₀ (nz y)) (add_right_cancel h)
    · intro u
      refine ⟨(a y)⁻¹ * (u - b y), ?_⟩
      simp [nz]
  have reindex := Fintype.sum_bijective _ bij
    (fun x => (a (a y * x + b y) * y + b (a y * x + b y)) * a y)
    (fun t => (a t * y + b t) * a y) (fun _ => rfl)
  have h := Finset.sum_congr (s₁ := (Finset.univ : Finset F)) rfl (fun x _ => rearrange x)
  rw [reindex] at h
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_add_distrib] at h
  linear_combination h

omit [Fintype F] in
theorem affine_canonical (a b : F → F) (nz : ∀ y, a y ≠ 0)
    (law : ∀ x y, a y * (a x * (a (a y * x + b y) * y + b (a y * x + b y)) + b x) + b y = x)
    {x y : F} (fix : a y * x + b y = x) :
    y = a (a x * x + b x) * x + b (a x * x + b x) := by
  have inj (t : F) : Function.Injective (fun z => a t*z+b t) :=
    fun _ _ h => mul_left_cancel₀ (nz t) (add_right_cancel h)
  have e := law x y
  rw [fix] at e
  exact inj x (inj x ((inj y (e.trans fix.symm)).trans (law x x).symm))

theorem affine_constant_columns (a b : F → F) (nz : ∀ y, a y ≠ 0)
    (law : ∀ x y, a y * (a x * (a (a y * x + b y) * y + b (a y * x + b y)) + b x) + b y = x)
    {s : F} (const : ∀ y, a y = s) (x : F) : ∃ y, a y * x + b y = x := by
  have unique : Function.Injective b := by
    intro u v uv
    have row (t : F) : a u*t+b u = a v*t+b v := by rw [const u,const v,uv]
    have eu := law x u
    have ev := law x v
    rw [row x, row] at eu
    exact mul_left_cancel₀ (nz _) (add_right_cancel
      (mul_left_cancel₀ (nz _) (add_right_cancel
        (mul_left_cancel₀ (nz _) (add_right_cancel (eu.trans ev.symm)))) ))
  obtain ⟨y,hy⟩ := (Finite.injective_iff_surjective.mp unique) (x - s*x)
  exact ⟨y, by rw [const y,hy]; ring⟩

end PrimitiveRows

namespace SparseRows
open scoped BigOperators
variable {p : ℕ} [Fact p.Prime]

theorem row_unique (a b : (ZMod p) → (ZMod p)) (nz : ∀ y, a y ≠ 0)
    (law : ∀ x y, a y*(a x*(a (a y*x+b y)*y+b (a y*x+b y))+b x)+b y=x)
    {u v : (ZMod p)} (sa : a u=a v) (sb : b u=b v) : u=v := by
  have eu := law 0 u
  have ev := law 0 v
  rw [sa,sb] at eu
  exact mul_left_cancel₀ (nz _) (add_right_cancel
      (mul_left_cancel₀ (nz _) (add_right_cancel
        (mul_left_cancel₀ (nz _) (add_right_cancel (eu.trans ev.symm)))) ))

theorem sums_together (a b : (ZMod p) → (ZMod p)) (nz : ∀ y, a y ≠ 0)
    (law : ∀ x y, a y*(a x*(a (a y*x+b y)*y+b (a y*x+b y))+b x)+b y=x) :
    (∑ x, a x) = 0 ↔ (∑ x, (a x)⁻¹) = 0 := by
  let A := ∑ x, a x
  let D := ∑ x, (a x)⁻¹
  let B := (∑ x, b x) + ∑ x, (a x)⁻¹ * b x
  let C := ∑ x, (a x)⁻¹ * x
  have eqn (y:(ZMod p)) : D*b y+(A*y+B)*a y=C := by
    simpa only [A,D,B,C,add_assoc] using PrimitiveRows.affine_moment a b nz law y
  change A=0 ↔ D=0
  constructor
  · intro za
    by_contra dn
    have inj : Function.Injective a := by
      intro u v uv
      apply row_unique a b nz law uv
      apply mul_left_cancel₀ dn
      have e := (eqn u).trans (eqn v).symm
      rw [za,zero_mul,zero_add,uv,zero_mul,zero_add] at e
      exact add_right_cancel e
    obtain ⟨u,hu⟩ := Finite.injective_iff_surjective.mp inj 0
    exact nz u hu
  · intro zd
    by_contra an
    let t := -B/A
    have z : A*t+B=0 := by dsimp [t]; field_simp; ring
    have e := eqn t
    rw [zd,z,zero_mul,zero_mul,add_zero] at e
    have w := eqn (t+1)
    rw [zd,zero_mul,zero_add,← e] at w
    have t' := (mul_eq_zero.mp w).resolve_right (nz _)
    exact an (by linear_combination t' - z)

theorem normal_form (a b : (ZMod p) → (ZMod p)) (nz : ∀ y, a y ≠ 0)
    (law : ∀ x y, a y*(a x*(a (a y*x+b y)*y+b (a y*x+b y))+b x)+b y=x)
    (nonzero : (∑ x, a x) ≠ 0) :
    ∃ h d c : (ZMod p), h ≠ 0 ∧ ∀ y x, a y*x+b y=a y*(x+h*y+d)+c := by
  let A := ∑ x, a x
  let D := ∑ x, (a x)⁻¹
  let B := (∑ x, b x) + ∑ x, (a x)⁻¹ * b x
  let C := ∑ x, (a x)⁻¹ * x
  have dn : D ≠ 0 := fun z => nonzero ((sums_together a b nz law).mpr z)
  refine ⟨-A/D,-B/D,C/D,div_ne_zero (neg_ne_zero.mpr nonzero) dn,?_⟩
  intro y x
  have e : D*b y+(A*y+B)*a y=C := by
    simpa only [A,D,B,C,add_assoc] using PrimitiveRows.affine_moment a b nz law y
  field_simp [dn]
  linear_combination e

/-- A mixed three-slope affine model on a prime line has degree at most nine.
The proof uses its first moment, then counts slope fibers using a quadratic
constraint for every repeated slope. -/
theorem sparse_degree_bound (a₀ b₀ : ZMod p → ZMod p) (nz₀ : ∀ y, a₀ y ≠ 0)
    (law₀ : ∀ x y, a₀ y*(a₀ x*(a₀ (a₀ y*x+b₀ y)*y+b₀ (a₀ y*x+b₀ y))+b₀ x)+b₀ y=x)
    (small₀ : (Finset.univ.image a₀).card ≤ 3) (mix₀ : ∃ u v, a₀ u ≠ a₀ v) :
    ∃ h d c : ZMod p, p ≤ 9 ∧ h≠0 ∧ ∀ y x, a₀ y*x+b₀ y=a₀ y*(x+h*y+d)+c := by
  classical
  let row (a : (ZMod p) → (ZMod p)) (h d c y x : (ZMod p)) := a y*(x+h*y+d)+c
  let slopes (a : (ZMod p) → (ZMod p)) := Finset.univ.image a
  let fiber (a : (ZMod p) → (ZMod p)) (i : (ZMod p)) := Finset.univ.filter (fun y => a y = i)

  let val (h d c i j k x y : (ZMod p)) :=
    i * (j * (k*(y+h*(i*(x+h*y+d)+c)+d)+c+h*x+d)+c+h*y+d)+c-x

  let ax (h i j k : (ZMod p)) := i*j*h*(i*k+1)-1
  let ay (h i j k : (ZMod p)) := i*(j*k*(1+h^2*i)+h)

  have eval (h d c i j k x y : (ZMod p)) :
      val h d c i j k x y =
        ax h i j k * x + ay h i j k * y + val h d c i j k 0 0 := by
    unfold val ax ay
    ring

  have line_eq (a : (ZMod p) → (ZMod p)) (h d c : (ZMod p))
      (law : ∀ x y, row a h d c y (row a h d c x (row a h d c (row a h d c y x) y)) = x)
      {i j k x y : (ZMod p)} (hi : a y=i) (hj : a x=j) (hk : a (row a h d c y x)=k) :
      ax h i j k * x + ay h i j k * y + val h d c i j k 0 0 = 0 := by
    rw [← eval]
    dsimp only [val]
    rw [sub_eq_zero]
    simpa only [row,hi,hj,show a (i*(x+h*y+d)+c)=k from by simpa only [row,hi] using hk] using law x y

  have repeat_coefficient (a : (ZMod p) → (ZMod p)) {h d c i j y : (ZMod p)} (hi : a y = i)
      (large : (slopes a).card < (fiber a j).card)
      (law : ∀ x y, row a h d c y (row a h d c x (row a h d c (row a h d c y x) y)) = x) :
      ∃ k, ax h i j k = 0 ∧ ay h i j k*y + val h d c i j k 0 0 = 0 := by
    have maps (u : (ZMod p)) (_ : u ∈ fiber a j) : a (row a h d c y u) ∈ slopes a :=
      Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
    obtain ⟨u,hu,v,hv,ne,eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to large maps
    have e := line_eq a h d c law hi (Finset.mem_filter.mp hu).2 (rfl : a (row a h d c y u) = _)
    have e' := line_eq a h d c law hi (Finset.mem_filter.mp hv).2 eq.symm
    have zero : ax h i j (a (row a h d c y u)) * (u-v) = 0 := by linear_combination e-e'
    have ha := (mul_eq_zero.mp zero).resolve_right (sub_ne_zero.mpr ne)
    exact ⟨_,ha,by simpa only [ha,zero_mul,zero_add] using e⟩

  have paired_coefficients (a : (ZMod p) → (ZMod p)) {h d c i j : (ZMod p)} (hn : h ≠ 0)
      (nz : ∀ x, a x ≠ 0) (ir : 1 < (fiber a i).card)
      (large : (slopes a).card < (fiber a j).card)
      (law : ∀ x y, row a h d c y (row a h d c x (row a h d c (row a h d c y x) y)) = x) :
      ∃ k, ax h i j k = 0 ∧ j*k*(1+h^2*i)+h = 0 := by
    obtain ⟨u,hu,v,hv,ne⟩ := Finset.one_lt_card.mp ir
    obtain ⟨k,ak,bk⟩ := repeat_coefficient a (Finset.mem_filter.mp hu).2 large law
    obtain ⟨l,al,bl⟩ := repeat_coefficient a (Finset.mem_filter.mp hv).2 large law
    have inz : i ≠ 0 := (Finset.mem_filter.mp hu).2 ▸ nz u
    obtain ⟨w,hw⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt large)
    have jnz : j ≠ 0 := (Finset.mem_filter.mp hw).2 ▸ nz w
    have kl : k=l := by
      apply sub_eq_zero.mp
      apply (mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero inz inz) jnz) hn))
      unfold ax at ak al
      linear_combination ak-al
    subst l
    have ab : ay h i j k * (u-v) = 0 := by linear_combination bk-bl
    exact ⟨k,ak,(mul_eq_zero.mp ((mul_eq_zero.mp ab).resolve_right (sub_ne_zero.mpr ne))).resolve_left inz⟩

  have at_most_one_large (a : (ZMod p) → (ZMod p)) {h d c j l : (ZMod p)} (hn : h ≠ 0)
      (nz : ∀ x, a x ≠ 0)
      (law : ∀ x y, row a h d c y (row a h d c x (row a h d c (row a h d c y x) y)) = x)
      (largeJ : (slopes a).card < (fiber a j).card)
      (largeL : (slopes a).card < (fiber a l).card) : j = l := by
    have member : a 0 ∈ slopes a := Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
    have cnt := Finset.card_pos.mpr ⟨_,member⟩
    have ir : 1 < (fiber a j).card := by omega
    obtain ⟨k,ak,bk⟩ := paired_coefficients a hn nz ir largeJ law
    obtain ⟨t,at',bt⟩ := paired_coefficients a hn nz ir largeL law
    have z : 1+h^2*j ≠ 0 := by
      intro no; rw [no,mul_zero,zero_add] at bk; exact hn bk
    have same : j*k=l*t := (mul_right_cancel₀ z) (add_right_cancel (bk.trans bt.symm))
    obtain ⟨u,hu⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt ir)
    have jnz : j ≠ 0 := (Finset.mem_filter.mp hu).2 ▸ nz u
    apply sub_eq_zero.mp
    apply (mul_left_cancel₀ (mul_ne_zero jnz hn))
    unfold ax at ak at'
    linear_combination ak-at' - j^2*h*same



  have dominant (a : (ZMod p) → (ZMod p)) {h d c g : (ZMod p)} (hn : h ≠ 0) (nz : ∀ x, a x ≠ 0)
      (law : ∀ x y, row a h d c y (row a h d c x (row a h d c (row a h d c y x) y)) = x)
      (high : Fintype.card (ZMod p) + 1 < 2 * (fiber a g).card) : ∀ x, a x = g := by
    let C := fiber a g
    have pos : 0 < C.card := by dsimp [C]; omega
    obtain ⟨u,hu⟩ := Finset.card_pos.mp pos
    have ug : a u = g := (Finset.mem_filter.mp hu).2
    have gn : g ≠ 0 := ug ▸ nz u
    have force (x : (ZMod p)) : a x*g*(1+h^2*g)+h=0 := by
      let f := fun y:(ZMod p) => g*(x+h*y+d)+c
      have inj : Function.Injective f := by
        intro v w e
        have e' := mul_left_cancel₀ gn (add_right_cancel e)
        exact mul_left_cancel₀ hn (add_left_cancel (add_right_cancel e'))
      have cnt := Finset.card_union_add_card_inter (C.image f) C
      have card := Finset.card_image_of_injective C inj
      have lim := Finset.card_le_univ ((C.image f) ∪ C)
      have high' : Fintype.card (ZMod p) + 1 < 2*C.card := high
      have big : 1 < ((C.image f) ∩ C).card := by omega
      obtain ⟨s,hs,t,ht,st⟩ := Finset.one_lt_card.mp big
      obtain ⟨ss,sc⟩ := Finset.mem_inter.mp hs
      obtain ⟨tt,tc⟩ := Finset.mem_inter.mp ht
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ss
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp tt
      have vg : a v=g := (Finset.mem_filter.mp hv).2
      have wg : a w=g := (Finset.mem_filter.mp hw).2
      have v2 : a (row a h d c v x)=g := by simpa only [row,vg] using (Finset.mem_filter.mp sc).2
      have w2 : a (row a h d c w x)=g := by simpa only [row,wg] using (Finset.mem_filter.mp tc).2
      have e := line_eq a h d c law vg (rfl : a x=_) v2
      have e' := line_eq a h d c law wg (rfl : a x=_) w2
      have dif : ay h g (a x) g * (v-w) = 0 := by linear_combination e-e'
      exact (mul_eq_zero.mp ((mul_eq_zero.mp dif).resolve_right (sub_ne_zero.mpr
        (fun eq => st (congrArg f eq))))).resolve_left gn
    intro x
    have z : 1+h^2*g ≠ 0 := by
      intro no; have e := force x; rw [no,mul_zero,zero_add] at e; exact hn e
    have eq := mul_right_cancel₀ z (add_right_cancel ((force x).trans (force u).symm))
    exact (mul_right_cancel₀ gn eq).trans ug

  have cardinal_bound (a : (ZMod p) → (ZMod p)) {h d c : (ZMod p)} (hn : h ≠ 0) (nz : ∀ x, a x ≠ 0)
      (law : ∀ x y, row a h d c y (row a h d c x (row a h d c (row a h d c y x) y)) = x)
      (mix : ∃ u v, a u ≠ a v) :
      Fintype.card (ZMod p) ≤ 2*(slopes a).card*((slopes a).card-1)+1 := by
    classical
    let S := slopes a
    let n := S.card
    have total : Fintype.card (ZMod p) = ∑ i ∈ S,(fiber a i).card := by
      simpa [S,slopes,fiber] using Finset.card_eq_sum_card_image a (Finset.univ : Finset (ZMod p))
    obtain ⟨u,v,uv⟩ := mix
    have mem (x:(ZMod p)) : a x ∈ S := Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
    have two : 1 < n := Finset.one_lt_card.mpr ⟨_,mem u,_,mem v,uv⟩
    by_cases big : ∃ j ∈ S, n < (fiber a j).card
    · obtain ⟨j,hj,large⟩ := big
      have rest : (∑ k ∈ S.erase j,(fiber a k).card) ≤ (n-1)*n := by
        calc _ ≤ ∑ _k ∈ S.erase j,n := by
                apply Finset.sum_le_sum
                intro k hk
                by_contra! bad
                exact (Finset.mem_erase.mp hk).1 (at_most_one_large a hn nz law bad large)
             _ = _ := by simp [n,Finset.card_erase_of_mem hj]
      have bal : 2*(fiber a j).card ≤ Fintype.card (ZMod p)+1 := by
        by_contra! hi
        have z := dominant a hn nz law hi
        exact uv ((z u).trans (z v).symm)
      rw [← Finset.sum_erase_add _ _ hj] at total
      change Fintype.card (ZMod p) ≤ 2*n*(n-1)+1
      rw [mul_assoc, Nat.mul_comm n (n-1)]
      omega
    · have cap : (∑ k ∈ S,(fiber a k).card) ≤ n*n := by
        calc _ ≤ ∑ _k ∈ S,n := Finset.sum_le_sum (fun k hk => Nat.le_of_not_gt (fun h => big ⟨k,hk,h⟩))
             _ = _ := by simp [n]
      have nn : n ≤ 2*(n-1) := by omega
      have h := Nat.mul_le_mul_left n nn
      change Fintype.card (ZMod p) ≤ 2*n*(n-1)+1
      rw [← mul_assoc, Nat.mul_comm n 2] at h
      omega


  have repeat_root (a : (ZMod p) → (ZMod p)) {h d c i j : (ZMod p)} (hn : h ≠ 0)
      (nz : ∀ x, a x ≠ 0) (ir : 1 < (fiber a i).card)
      (large : (slopes a).card < (fiber a j).card)
      (law : ∀ x y, row a h d c y (row a h d c x (row a h d c (row a h d c y x) y)) = x) :
      1+(h^2-j*h)*i+(h^2-j*h^3)*i^2=0 := by
    obtain ⟨k,ak,bk⟩ := paired_coefficients a hn nz ir large law
    unfold ax at ak
    linear_combination i^2*h*bk - (1+h^2*i)*ak

  have quadratic_no_three {A B i j k : (ZMod p)}
      (ij : i≠j) (ik : i≠k) (jk : j≠k) (ri : 1+B*i+A*i^2=0)
      (rj : 1+B*j+A*j^2=0) (rk : 1+B*k+A*k^2=0) : False := by
    have pair {s t : (ZMod p)} (ne : s≠t) (rs : 1+B*s+A*s^2=0) (rt : 1+B*t+A*t^2=0) :
        B+A*(s+t)=0 := (mul_eq_zero.mp (show (s-t)*(B+A*(s+t))=0 by
          linear_combination rs-rt)).resolve_left (sub_ne_zero.mpr ne)
    have u := pair ij ri rj
    have v := pair ik ri rk
    have e : A=0 := (mul_eq_zero.mp (show A*(j-k)=0 by linear_combination u-v)).resolve_right (sub_ne_zero.mpr jk)
    rw [e,zero_mul,add_zero] at u
    simpa only [e,u,zero_mul,add_zero,one_ne_zero] using ri

  have three_normalized_bound (a : (ZMod p) → (ZMod p)) {h d c : (ZMod p)} (hn : h ≠ 0)
      (nz : ∀ x, a x ≠ 0)
      (law : ∀ x y, row a h d c y (row a h d c x (row a h d c (row a h d c y x) y)) = x)
      (small : (slopes a).card ≤ 3) (mix : ∃ u v, a u ≠ a v) : Fintype.card (ZMod p) ≤ 9 := by
    classical
    let S := slopes a
    have total : Fintype.card (ZMod p) = ∑ i ∈ S,(fiber a i).card := by
      simpa [S,slopes,fiber] using Finset.card_eq_sum_card_image a (Finset.univ : Finset (ZMod p))
    by_contra! bad
    have three : S.card=3 := by
      have cb := cardinal_bound a hn nz law mix
      change Fintype.card (ZMod p) ≤ 2*S.card*(S.card-1)+1 at cb
      have cap : S.card≤3 := small
      by_contra no
      have t : S.card ≤ 2 := by omega
      have w := Nat.mul_le_mul (Nat.mul_le_mul_left 2 t) (show S.card-1 ≤ 1 by omega)
      omega
    have large : ∃ j ∈ S, S.card < (fiber a j).card := by
      by_contra! none
      have cap : (∑ k ∈ S,(fiber a k).card) ≤ ∑ _k ∈ S,S.card := Finset.sum_le_sum none
      simp [three] at cap
      omega
    obtain ⟨j,hj,large⟩ := large
    have rj : 1 < (fiber a j).card := by omega
    have card : (S.erase j).card=2 := by rw [Finset.card_erase_of_mem hj,three]
    obtain ⟨i,k,ik,hpair⟩ := Finset.card_eq_two.mp card
    have hi : i ∈ S.erase j := by rw [hpair]; simp
    have hk : k ∈ S.erase j := by rw [hpair]; simp
    have ij := (Finset.mem_erase.mp hi).1
    have kj := (Finset.mem_erase.mp hk).1
    have bound {t : (ZMod p)} (ne : t≠j) : (fiber a t).card ≤ 3 := by
      by_contra! big
      exact ne (at_most_one_large a hn nz law (three ▸ big : S.card < (fiber a t).card) large)
    have bi := bound ij
    have bk := bound kj
    have bal : 2*(fiber a j).card ≤ Fintype.card (ZMod p)+1 := by
      by_contra! hi'
      have z := dominant a hn nz law hi'
      obtain ⟨u,v,uv⟩ := mix
      exact uv ((z u).trans (z v).symm)
    rw [← Finset.sum_erase_add _ _ hj,hpair,Finset.sum_pair ik] at total
    have ri : 1 < (fiber a i).card := by omega
    have rk : 1 < (fiber a k).card := by omega
    exact quadratic_no_three ij ik (Ne.symm kj)
      (repeat_root a hn nz ri large law) (repeat_root a hn nz rj large law) (repeat_root a hn nz rk large law)
  have three_moment (a : ZMod p → ZMod p) (nz : ∀ x, a x ≠ 0)
      {i j k : ZMod p} (ij : i ≠ j) (ik : i ≠ k)
      (live : ∃ x, a x=i) (other : ∃ x, a x≠i)
      (cover : ∀ x, a x=i ∨ a x=j ∨ a x=k) (zero : (∑ x, a x)=0) :
      (∑ x, (a x)⁻¹) ≠ 0 := by
    intro z
    obtain ⟨u,hu⟩ := live
    obtain ⟨v,hv⟩ := other
    let U := fiber a i
    have ip : i ≠ 0 := hu ▸ nz u
    have pos : 0 < U.card := Finset.card_pos.mpr ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩⟩
    have lt : U.card < p := by
      apply lt_of_lt_of_eq _ (show (Finset.univ : Finset (ZMod p)).card = p by simp [ZMod.card])
      apply Finset.card_lt_card
      exact (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
        ⟨v,Finset.mem_univ _,fun mem => hv (Finset.mem_filter.mp mem).2⟩
    let w := (i-j)*(i-k)/i
    have wn : w ≠ 0 := div_ne_zero (mul_ne_zero (sub_ne_zero.mpr ij) (sub_ne_zero.mpr ik)) ip
    have poly (x : ZMod p) :
        a x - (j+k) + j*k*(a x)⁻¹ = if a x=i then w else 0 := by
      rcases cover x with s|s|s
      · rw [s,if_pos rfl]
        dsimp [w]
        field_simp
        ring
      · rw [s,if_neg ij.symm]
        field_simp [s ▸ nz x]
        ring
      · rw [s,if_neg ik.symm]
        field_simp [s ▸ nz x]
        ring
    have e := Finset.sum_congr (s₁ := (Finset.univ : Finset (ZMod p))) rfl (fun x _ => poly x)
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,zero,z,←Finset.sum_filter] at e
    have ew : (U.card : ZMod p)*w=0 := by simpa [U,fiber,ZMod.card] using e.symm
    have dv := (ZMod.natCast_eq_zero_iff _ _).mp ((mul_eq_zero.mp ew).resolve_right wn)
    exact lt.not_ge (Nat.le_of_dvd pos dv)

  have small_cover (a : (ZMod p) → (ZMod p)) (small : (slopes a).card ≤ 3)
      {u v : (ZMod p)} (ne : a u ≠ a v) :
      ∃ k, a u ≠ k ∧ ∀ x, a x=a u ∨ a x=a v ∨ a x=k := by
    classical
    let S := slopes a
    have mem (x:(ZMod p)) : a x ∈ S := Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
    let T := (S.erase (a u)).erase (a v)
    have vn : a v ∈ S.erase (a u) := Finset.mem_erase.mpr ⟨ne.symm,mem _⟩
    have cap : T.card ≤ 1 := by
      have t : S.card ≤ 3 := small
      simp only [T,Finset.card_erase_of_mem vn,Finset.card_erase_of_mem (mem u)]
      omega
    by_cases e : T.Nonempty
    · obtain ⟨k,hk⟩ := e
      refine ⟨k,(Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1.symm,fun x => ?_⟩
      by_cases h : a x=a u
      · exact Or.inl h
      by_cases h' : a x=a v
      · exact Or.inr (Or.inl h')
      exact Or.inr (Or.inr (Finset.card_le_one.mp cap _ (Finset.mem_erase.mpr
        ⟨h',Finset.mem_erase.mpr ⟨h,mem x⟩⟩ : a x ∈ T) _ hk))
    · refine ⟨a v,ne,fun x => ?_⟩
      by_cases h : a x=a u
      · exact Or.inl h
      by_cases h' : a x=a v
      · exact Or.inr (Or.inl h')
      exact (e ⟨a x,Finset.mem_erase.mpr ⟨h',Finset.mem_erase.mpr ⟨h,mem x⟩⟩⟩).elim

  have sparse_normal (a b : ZMod p → ZMod p) (nz : ∀ y, a y ≠ 0)
      (law : ∀ x y, a y*(a x*(a (a y*x+b y)*y+b (a y*x+b y))+b x)+b y=x)
      (small : (slopes a).card ≤ 3) (mix : ∃ u v, a u ≠ a v) :
      ∃ h d c : ZMod p, h ≠ 0 ∧ ∀ y x, a y*x+b y=row a h d c y x := by
    obtain ⟨u,v,ne⟩ := mix
    obtain ⟨k,nk,cover⟩ := small_cover a small ne
    apply normal_form a b nz law
    intro z
    exact three_moment a nz ne nk ⟨u,rfl⟩ ⟨v,ne.symm⟩ cover z ((sums_together a b nz law).mp z)

  obtain ⟨h,d,c,hn,shape⟩ := sparse_normal a₀ b₀ nz₀ law₀ small₀ mix₀
  have eqn (x y : ZMod p) := law₀ x y
  simp_rw [shape] at eqn
  exact ⟨h,d,c,by simpa only [ZMod.card] using three_normalized_bound a₀ hn nz₀ eqn small₀ mix₀,hn,shape⟩

set_option maxHeartbeats 4000000 in
/-- An exact finite check of the translation-cycle recurrence in the only
possible prime degrees. All computation here is reduced by the kernel. -/
theorem finite_cycle_certificate (bound : p ≤ 9) :
  let row (a : ZMod p → ZMod p) (h d c y x : ZMod p) := a y*(x+h*y+d)+c
  let orbit (h c e seed : ZMod p) (m : ℕ) : ZMod p :=
    Nat.rec seed (fun n v =>
      let x : ZMod p := e+n
      (x-1-c-v*(h*x+1))/(v*(h*(x+1)+1-c))) m
  let reconstruct (h c seed y : ZMod p) :=
    let e := (c-1)/h
    orbit h c e seed (y-e).val
  ∀ h c seed : ZMod p, h ≠ 0 → seed ≠ 0 →
    let a := reconstruct h c seed
    a 0=1 → (∀ x, a x ≠ 0) →
    (∀ x y, row a h (1-c) c y (row a h (1-c) c x (row a h (1-c) c (row a h (1-c) c y x) y))=x) →
    ∀ x, a x=1 := by
  let test (q : ℕ) [Fact q.Prime] : Prop :=
    let row (a : ZMod q → ZMod q) (h d c y x : ZMod q) := a y*(x+h*y+d)+c
    let orbit (h c e seed : ZMod q) (m : ℕ) : ZMod q :=
        Nat.rec seed (fun n v =>
          let x : ZMod q := e+n
          (x-1-c-v*(h*x+1))/(v*(h*(x+1)+1-c))) m
    let reconstruct (h c seed y : ZMod q) :=
        let e := (c-1)/h
        orbit h c e seed (y-e).val
    ∀ h c seed : ZMod q, h ≠ 0 → seed ≠ 0 →
        let a := reconstruct h c seed
        a 0=1 → (∀ x, a x ≠ 0) →
        (∀ x y, row a h (1-c) c y (row a h (1-c) c x (row a h (1-c) c (row a h (1-c) c y x) y))=x) →
        ∀ x, a x=1
  change test p
  have t2 : @test 2 ⟨by decide⟩ := by unfold test; decide +kernel
  have t3 : @test 3 ⟨by decide⟩ := by unfold test; decide +kernel
  have t5 : @test 5 ⟨by decide⟩ := by unfold test; decide +kernel
  have t7 : @test 7 ⟨by decide⟩ := by unfold test; decide +kernel
  have pr := (Fact.out : p.Prime)
  interval_cases p <;> first | exact t2 | exact t3 | exact t5 | exact t7 | norm_num at pr

/-- The translation row reconstructs every slope from one exceptional value. -/
theorem cycle_coordinates (a₀ : ZMod p → ZMod p) (nz₀ : ∀ y, a₀ y≠0)
    {h₀ c₀ : ZMod p} (hn₀ : h₀≠0) (one₀ : a₀ 0=1)
    (law₀ : let f := fun y x => a₀ y*(x+h₀*y+(1-c₀))+c₀
            ∀ x y, f y (f x (f (f y x) y))=x) :
    let e := (c₀-1)/h₀
    let slope := fun y : ZMod p => Nat.rec (a₀ e) (fun n v =>
      let x : ZMod p := e+n
      (x-1-c₀-v*(h₀*x+1))/(v*(h₀*(x+1)+1-c₀))) (y-e).val
    ∀ y, slope y=a₀ y := by
  let row (a : ZMod p → ZMod p) (h d c y x : ZMod p) := a y*(x+h*y+d)+c
  let orbit (h c e seed : ZMod p) (m : ℕ) : ZMod p :=
    Nat.rec seed (fun n v =>
      let x : ZMod p := e+n
      (x-1-c-v*(h*x+1))/(v*(h*(x+1)+1-c))) m
  let reconstruct (h c seed y : ZMod p) :=
    let e := (c-1)/h
    orbit h c e seed (y-e).val
  have reconstruct_eq (a : ZMod p → ZMod p) (nz : ∀ x, a x ≠ 0)
      {h c : ZMod p} (hn : h≠0) (unit : a 0=1)
      (law : ∀ x y, row a h (1-c) c y (row a h (1-c) c x (row a h (1-c) c (row a h (1-c) c y x) y))=x) :
      ∀ y, reconstruct h c (a ((c-1)/h)) y = a y := by
    let e := (c-1)/h
    have he : h*e=c-1 := by dsimp [e]; field_simp
    have trans (x : ZMod p) : row a h (1-c) c 0 x=x+1 := by simp [row,unit]; ring
    have rel (x : ZMod p) : a x*a (x+1)*(h*(x+1)+1-c) = x-1-c-a x*(h*x+1) := by
      have t := law x 0
      rw [trans,trans] at t
      unfold row at t
      linear_combination t
    have ind (n : ℕ) (bound : n < p) : orbit h c e (a e) n = a (e+n) := by
      induction n with
      | zero => simp [orbit]
      | succ n ih =>
        change (e+n-1-c-orbit h c e (a e) n*(h*(e+n)+1)) /
            (orbit h c e (a e) n*(h*((e+n)+1)+1-c)) = _
        rw [ih (by omega)]
        have succnz : (n+1 : ZMod p) ≠ 0 := by
          intro z
          have dv := (ZMod.natCast_eq_zero_iff (n+1) p).mp (by push_cast; exact z)
          exact (Nat.not_le_of_lt bound) (Nat.le_of_dvd (by omega) dv)
        have nzden : h*(e+(n:ZMod p)+1)+1-c ≠ 0 := by
          intro z; apply mul_ne_zero hn succnz
          linear_combination z-he
        rw [div_eq_iff (mul_ne_zero (nz _) nzden)]
        push_cast
        convert (rel (e+n)).symm using 1 <;> ring
    intro y
    change orbit h c e (a e) (y-e).val = a y
    rw [ind _ (ZMod.val_lt _)]
    simp
  exact reconstruct_eq a₀ nz₀ hn₀ one₀ law₀

/-- Conjugate a nonzero translation to row zero acting by addition of one.
The row law is a recurrence on that single cycle, with one exceptional seed. -/
theorem normalized_translation_closes (a₀ b₀ : ZMod p → ZMod p) (nz₀ : ∀ y, a₀ y ≠ 0)
    (law₀ : ∀ x y, a₀ y*(a₀ x*(a₀ (a₀ y*x+b₀ y)*y+b₀ (a₀ y*x+b₀ y))+b₀ x)+b₀ y=x)
    {h₀ d₀ c₀ u₀ : ZMod p} (hn₀ : h₀≠0)
    (shape₀ : ∀ y x, a₀ y*x+b₀ y=a₀ y*(x+h₀*y+d₀)+c₀)
    (sl₀ : a₀ u₀=1) (mv₀ : b₀ u₀≠0) (bound : p ≤ 9) : ∀ y, a₀ y=1 := by
  let row (a : ZMod p → ZMod p) (h d c y x : ZMod p) := a y*(x+h*y+d)+c
  let orbit (h c e seed : ZMod p) (m : ℕ) : ZMod p :=
    Nat.rec seed (fun n v =>
      let x : ZMod p := e+n
      (x-1-c-v*(h*x+1))/(v*(h*(x+1)+1-c))) m
  let reconstruct (h c seed y : ZMod p) :=
    let e := (c-1)/h
    orbit h c e seed (y-e).val
  let GoodCycle : Prop := ∀ h c seed : ZMod p, h ≠ 0 → seed ≠ 0 →
      let a := reconstruct h c seed
      a 0=1 → (∀ x, a x ≠ 0) →
      (∀ x y, row a h (1-c) c y (row a h (1-c) c x (row a h (1-c) c (row a h (1-c) c y x) y))=x) →
      ∀ x, a x=1
  have normalize_translation (a b : ZMod p → ZMod p) (nz : ∀ y, a y ≠ 0)
      (law : ∀ x y, a y*(a x*(a (a y*x+b y)*y+b (a y*x+b y))+b x)+b y=x)
      {h d c u : ZMod p} (hn : h≠0) (shape : ∀ y x, a y*x+b y=row a h d c y x)
      (sl : a u=1) (mv : b u≠0) (test : GoodCycle) : ∀ y, a y=1 := by
    let f := fun x : ZMod p => u+b u*x
    let g := fun x : ZMod p => a (f x)
    let c' := (c-u)/b u
    have f0 : f 0=u := by simp [f]
    have g0 : g 0=1 := by simpa only [g,f0] using sl
    have hz (x) : g x ≠ 0 := nz _
    have eqb := shape u 0
    simp only [mul_zero,zero_add,row,sl,one_mul] at eqb
    have co (y x) : f (row g h (1-c') c' y x) = a (f y)*(f x)+b (f y) := by
      rw [shape]
      dsimp [f,row,g,c']
      field_simp [mv]
      linear_combination a (u + b u*y) * eqb
    have inj : Function.Injective f := fun _ _ e => mul_left_cancel₀ mv (add_left_cancel e)
    have eqn (x y) : row g h (1-c') c' y (row g h (1-c') c' x
        (row g h (1-c') c' (row g h (1-c') c' y x) y))=x := by
      apply inj
      simpa only [co] using (law (f x) (f y))
    let seed := g ((c'-1)/h)
    have ident : reconstruct h c' seed = g := funext (cycle_coordinates g hz hn g0 eqn)
    have each := test h c' seed hn (hz _)
    change (reconstruct h c' seed) 0=1 → _ at each
    rw [ident] at each
    have all := each g0 hz eqn
    intro y
    have fy : f ((y-u)/b u)=y := by dsimp [f]; field_simp; ring
    simpa only [g,fy] using all ((y-u)/b u)
  exact normalize_translation a₀ b₀ nz₀ law₀ hn₀ shape₀ sl₀ mv₀ (finite_cycle_certificate bound)

theorem prime_three_fixer (a b : ZMod p → ZMod p) (nz : ∀ y, a y ≠ 0)
    (law : ∀ x y, a y*(a x*(a (a y*x+b y)*y+b (a y*x+b y))+b x)+b y=x)
    (small : (Finset.univ.image a).card ≤ 3) (x : ZMod p) :
    ∃ y, a y*x+b y=x := by
  by_cases mix : ∃ u v, a u ≠ a v
  · obtain ⟨h,d,c,bound,hn,shape⟩ := sparse_degree_bound a b nz law small mix
    have fixed (y : ZMod p) : ∃ t, a y*t+b y=t := by
      by_cases s : a y=1
      · by_cases z : b y=0
        · exact ⟨0,by simp [z]⟩
        · have all := normalized_translation_closes a b nz law hn shape s z bound
          obtain ⟨u,v,uv⟩ := mix
          exact (uv ((all u).trans (all v).symm)).elim
      · refine ⟨b y/(1-a y),?_⟩
        field_simp [sub_ne_zero.mpr (Ne.symm s)]
        ring
    choose t ht using fixed
    have hi : Function.Injective t := by
      intro u v e
      have hh := ht v
      rw [←e] at hh
      exact (PrimitiveRows.affine_canonical a b nz law (ht u)).trans
        (PrimitiveRows.affine_canonical a b nz law hh).symm
    obtain ⟨y,hy⟩ := Finite.injective_iff_surjective.mp hi x
    exact ⟨y,hy ▸ ht y⟩
  · apply PrimitiveRows.affine_constant_columns a b nz law (s := a 0) _ x
    intro y
    by_contra nc
    exact mix ⟨y,0,nc⟩
end SparseRows

namespace PrimitiveObstruction

variable {F : Type*} [Field F]

/-- Lifting the two expressions for the value in row k+1 at zero gives a
polynomial constraint on just three neighboring slopes. -/
theorem neighboring (a : F → F) {h c : F} (one : a 0=1)
    (law : let f := fun y x => a y*(x+h*y+(1-c))+c
           ∀ x y, f y (f x (f (f y x) y))=x) (k : F) :
    let X := a (k-1)
    let Y := a k
    let Z := a (k+1)
    let z := c+Z*(h*(k+1)+1-c)
    let b := c+Y*(h*k+1-c)
    (-z-Z*(c+1))*(Y*(X*(k+h*(k-1)+1-c)+h*z+1)) -
      (z-b-c*Y)*(Z*(k+1+h*z+1-c))=0 := by
  let b := fun y => c+a y*(h*y+1-c)
  let f := fun y x => a y*x+b y
  have rep (y x) : a y*(x+h*y+(1-c))+c=f y x := by dsimp [f,b]; ring
  have eqn (x y:F) : f y (f x (f (f y x) y))=x := by
    simpa only [←rep] using law x y
  have tr (x:F) : f 0 x=x+1 := by dsimp [f,b]; rw [one]; ring
  have prev (x : F) : a x*b (x+1)+b x=x-1 := by
    have e := eqn x 0
    rw [tr,tr] at e
    change a x*(a (x+1)*0+b (x+1))+b x+1=x at e
    linear_combination e
  have lift (x y : F) :
      a (f y x)*(a y*a x*(y+h*(f y x)+1-c)) =
      x-b y-a y*c-a y*(h*x+1)*a x := by
    have e := eqn x y
    change a y*(a x*(a (f y x)*y+b (f y x))+b x)+b y=x at e
    dsimp only [b] at e ⊢
    linear_combination e
  let z := b (k+1)
  have fk : f k z=k-1 := prev k
  have fz : f (k+1) 0=z := by simp [f,z]
  have u := lift 0 (k+1)
  rw [fz,one] at u
  have v := lift z k
  rw [fk] at v
  change (-z-a (k+1)*(c+1))*(a k*(a (k-1)*(k+h*(k-1)+1-c)+h*z+1)) -
      (z-b k-c*a k)*(a (k+1)*(k+1+h*z+1-c))=0
  change a z*(a (k+1)*1*(k+1+h*z+1-c)) =
      0-z-a (k+1)*c-a (k+1)*(h*0+1)*1 at u
  linear_combination -(a k*(a (k-1)*(k+h*(k-1)+1-c)+h*z+1))*u +
    (a (k+1)*(k+1+h*z+1-c))*v

theorem successive (a : F → F) {h c : F} (one : a 0=1)
    (law : let f := fun y x => a y*(x+h*y+(1-c))+c
           ∀ x y, f y (f x (f (f y x) y))=x) (x : F) :
    a x*a (x+1)*(h*(x+1)+1-c)=x-1-c-a x*(h*x+1) := by
  let f := fun y x => a y*(x+h*y+(1-c))+c
  have tr (t : F) : f 0 t=t+1 := by dsimp [f]; rw [one]; ring
  have e : f 0 (f x (f (f 0 x) 0))=x := law x 0
  rw [tr,tr] at e
  dsimp [f] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
/-- Five neighboring-label constraints, homogenized so zero denominators
remain covered, restrict the characteristic. -/
theorem five_constraints (a : F → F) {h c : F} (one : a 0=1) (nz : ∀ y, a y≠0)
    (law : let f := fun y x => a y*(x+h*y+(1-c))+c
           ∀ x y, f y (f x (f (f y x) y))=x) :
    let i := a 1
    (c*(c*(i*(i*(5*i + 1) - 10) + 4) + i*(i*(-34*i - 19) + 2) + 16) + i*(i*(31*i + 56) + 44) + 16)=0 ∧
    -(((c*(i*(i - 2) + 2) + i*(2 - 3*i) + 4)) * ((c*i*(i^2 + 6) + 4*i - 4)) * ((c*(i - 2) - i - 4))^2)=0 ∧
    (c*(c*(c*(c*(i*(i*(i*(-15*i - 34) + 75) - 39) + 6) + i*(i*(i*(96 - 22*i) + 162) - 207) + 48) + i*(i*(i*(74*i +
          237) - 240) - 306) + 144) + i*(i*(i*(80*i - 263) - 504) + 12) + 192) + i*(i*(i*(-72*i - 162) + 48) +
          216) + 96)=0 ∧
    (c*(c*(c*(c*(c*(c*(c*(c*i^2*(i*(i*(i*(i*(i*(i*(i*(i*(8*i - 76) + 374) - 1369) + 3670) - 6795) + 8540) - 7040) +
          3408) - 720) + i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(16*i - 152) + 768) - 3162) + 13703) - 42216) + 81624) -
          100112) + 76464) - 34208) + 8448) - 1152) + i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(-88*i - 4) + 1244) - 2544) +
          2263) - 41307) + 191928) - 398872) + 455856) - 294080) + 102336) - 16704) +
          i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(104*i + 876) - 290) - 10605) + 11027) + 49578) + 10780) - 499352) +
          1099440) - 1074144) + 512640) - 103680) + i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(-48*i - 860) - 5196) + 3709) +
          53910) - 50552) - 244452) + 196340) + 925344) - 1893104) + 1351680) - 357120) +
          i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(8*i + 144) + 3712) + 18659) - 17627) - 159570) + 114984) + 603040) -
          413664) - 1365632) + 1950720) - 737280) + i*(i*(i*(i*(i*(i*(i*(i*(i*(112*i + 248) - 8995) - 39912) +
          34856) + 284736) - 83120) - 863808) + 190848) + 1391616) - 912384) + i*(i*(i*(i*(i*(i*(i*(i*(i*(-44*i -
          640) - 1632) + 11044) + 49240) - 21984) - 280128) - 77184) + 627712) + 264192) - 626688) +
          i*(i*(i*(i*(i*(i*(i*(i*(i*(4*i + 104) + 836) + 1936) - 5440) - 28608) - 8448) + 108288) + 110848) -
          122880) - 184320)=0 ∧
    (c*(c*(c*(c*(c*(c*(c*(c*(c*i*(i*(i*(i*(i*(i*(i*(11724 - 2792*i) - 20798) + 20237) - 11676) + 3997) - 752) +
          60) + i*(i*(i*(i*(i*(i*(i*(4616*i + 15130) - 88671) + 147720) - 122016) + 55232) - 13308) + 1412) - 24) +
          i*(i*(i*(i*(i*(i*(i*(30421*i - 154331) + 144440) + 165000) - 385119) + 277217) - 91890) + 12896) - 384) +
          i*(i*(i*(i*(i*(i*(i*(90155 - 111812*i) + 504141) - 636867) - 159849) + 586990) - 321254) + 62720) -
          2688) + i*(i*(i*(i*(i*(i*(i*(126101*i + 446243) - 681363) - 850314) + 1116760) + 232992) - 582240) +
          180992) - 10752) + i*(i*(i*(i*(i*(i*(i*(16813*i - 719993) - 796672) + 1367476) + 1149678) - 1012656) -
          403464) + 318080) - 26880) + i*(i*(i*(i*(i*(i*(i*(125689 - 185690*i) + 1533710) + 1148888) - 1264672) -
          1256176) + 314464) + 326144) - 43008) + i*(i*(i*(i*(i*(i*(i*(207413*i + 551054) - 169826) - 1685280) -
          1426048) + 260704) + 724320) + 161792) - 43008) + i*(i*(i*(i*(i*(i*(i*(-109264*i - 524248) - 862848) -
          302656) + 720192) + 929920) + 383232) + 5120) - 24576) + i*(i*(i*(i*(i*(i*(i*(23962*i + 157584) +
          440920) + 661760) + 561760) + 249344) + 28800) - 19456) - 6144)=0 := by
  let i := a 1
  let H := (i-1)*c-i-2
  have inv : i≠0 := nz _
  have hi : i*h=H := by
    have t := successive a one law 0
    rw [zero_add,one] at t
    dsimp [H,i]
    linear_combination t
  have up (k E D : F) (eq : E=a k*D) :
      -(H*k+i)*E+i*(k-1-c)*D = a (k+1)*((H*(k+1)+i*(1-c))*E) := by
    rw [eq,←hi]
    linear_combination -i*D*(successive a one law k)
  have down (k E D : F) (eq : E=a (k+1)*D) :
      i*(k-1-c)*D = a k*((H*(k+1)+i*(1-c))*E+(H*k+i)*D) := by
    rw [eq,←hi]
    linear_combination -i*D*(successive a one law k)
  let P := fun (k Xe Xd Ye Yd Ze Zd : F) =>
    let zn := c*Zd*i+Ze*(H*(k+1)+i*(1-c))
    let zd := Zd*i
    let bn := c*Yd*i+Ye*(H*k+i*(1-c))
    let n₁ := -zn-Ze*(c+1)*i
    let d₁ := Ze*((k+2-c)*(i*zd)+H*zn)
    let d₂ := Ye*(Xe*((k+1-c)*i+H*(k-1))*zd+Xd*(H*zn+i*zd))
    let n₂ := zn*Yd-bn*Zd-c*Ye*Zd*i
    n₁*d₂*Zd-n₂*d₁*Xd
  have clearQ (k Xe Xd Ye Yd Ze Zd:F) (eX : Xe=a (k-1)*Xd)
      (eY : Ye=a k*Yd) (eZ : Ze=a (k+1)*Zd) : P k Xe Xd Ye Yd Ze Zd=0 := by
    dsimp [P]
    rw [eX,eY,eZ,←hi]
    have n := neighboring a one law k
    dsimp only at n
    linear_combination Xd*Yd*Zd^3*i^3*n
  let En0 : F := 1
  let Dn0 : F := 1
  have eqn0 : En0=a (0:F)*Dn0 := by simp [En0,Dn0,one,i]
  let En1 : F := i
  let Dn1 : F := 1
  have eqn1 : En1=a (1:F)*Dn1 := by simp [En1,Dn1,one,i]
  let Em1 := i*((-1:F)-1-c)*Dn0
  let Dm1 := (H*((-1:F)+1)+i*(1-c))*En0+(H*(-1:F)+i)*Dn0
  have eqm1 : Em1=a (-1:F)*Dm1 := by
    simpa only [Em1,Dm1,show (-1:F)+1=(0:F) by norm_num] using down (-1:F) En0 Dn0 (by simpa only [show (-1:F)+1=(0:F) by norm_num] using eqn0)
  let En2 := -(H*(1:F)+i)*En1+i*((1:F)-1-c)*Dn1
  let Dn2 := (H*((1:F)+1)+i*(1-c))*En1
  have eqn2 : En2=a (2:F)*Dn2 := by
    simpa only [En2,Dn2,show (1:F)+1=(2:F) by norm_num] using up (1:F) En1 Dn1 eqn1
  let Em2 := i*((-2:F)-1-c)*Dm1
  let Dm2 := (H*((-2:F)+1)+i*(1-c))*Em1+(H*(-2:F)+i)*Dm1
  have eqm2 : Em2=a (-2:F)*Dm2 := by
    simpa only [Em2,Dm2,show (-2:F)+1=(-1:F) by norm_num] using down (-2:F) Em1 Dm1 (by simpa only [show (-2:F)+1=(-1:F) by norm_num] using eqm1)
  let En3 := -(H*(2:F)+i)*En2+i*((2:F)-1-c)*Dn2
  let Dn3 := (H*((2:F)+1)+i*(1-c))*En2
  have eqn3 : En3=a (3:F)*Dn3 := by
    simpa only [En3,Dn3,show (2:F)+1=(3:F) by norm_num] using up (2:F) En2 Dn2 eqn2
  let Em3 := i*((-3:F)-1-c)*Dm2
  let Dm3 := (H*((-3:F)+1)+i*(1-c))*Em2+(H*(-3:F)+i)*Dm2
  have eqm3 : Em3=a (-3:F)*Dm3 := by
    simpa only [Em3,Dm3,show (-3:F)+1=(-2:F) by norm_num] using down (-3:F) Em2 Dm2 (by simpa only [show (-3:F)+1=(-2:F) by norm_num] using eqm2)
  change (c*(c*(i*(i*(5*i + 1) - 10) + 4) + i*(i*(-34*i - 19) + 2) + 16) + i*(i*(31*i + 56) + 44) +
        16)=0 ∧ -(((c*(i*(i - 2) + 2) + i*(2 - 3*i) + 4)) * ((c*i*(i^2 + 6) + 4*i - 4)) * ((c*(i - 2) - i -
        4))^2)=0 ∧ (c*(c*(c*(c*(i*(i*(i*(-15*i - 34) + 75) - 39) + 6) + i*(i*(i*(96 - 22*i) + 162) - 207) + 48) +
        i*(i*(i*(74*i + 237) - 240) - 306) + 144) + i*(i*(i*(80*i - 263) - 504) + 12) + 192) + i*(i*(i*(-72*i -
        162) + 48) + 216) + 96)=0 ∧ (c*(c*(c*(c*(c*(c*(c*(c*i^2*(i*(i*(i*(i*(i*(i*(i*(i*(8*i - 76) + 374) - 1369) +
        3670) - 6795) + 8540) - 7040) + 3408) - 720) + i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(16*i - 152) + 768) - 3162) +
        13703) - 42216) + 81624) - 100112) + 76464) - 34208) + 8448) - 1152) + i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(-88*i -
        4) + 1244) - 2544) + 2263) - 41307) + 191928) - 398872) + 455856) - 294080) + 102336) - 16704) +
        i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(104*i + 876) - 290) - 10605) + 11027) + 49578) + 10780) - 499352) + 1099440) -
        1074144) + 512640) - 103680) + i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(-48*i - 860) - 5196) + 3709) + 53910) -
        50552) - 244452) + 196340) + 925344) - 1893104) + 1351680) - 357120) + i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(8*i +
        144) + 3712) + 18659) - 17627) - 159570) + 114984) + 603040) - 413664) - 1365632) + 1950720) - 737280) +
        i*(i*(i*(i*(i*(i*(i*(i*(i*(112*i + 248) - 8995) - 39912) + 34856) + 284736) - 83120) - 863808) + 190848) +
        1391616) - 912384) + i*(i*(i*(i*(i*(i*(i*(i*(i*(-44*i - 640) - 1632) + 11044) + 49240) - 21984) - 280128) -
        77184) + 627712) + 264192) - 626688) + i*(i*(i*(i*(i*(i*(i*(i*(i*(4*i + 104) + 836) + 1936) - 5440) -
        28608) - 8448) + 108288) + 110848) - 122880) - 184320)=0 ∧ (c*(c*(c*(c*(c*(c*(c*(c*(c*i*(i*(i*(i*(i*(i*(i*(11724 -
        2792*i) - 20798) + 20237) - 11676) + 3997) - 752) + 60) + i*(i*(i*(i*(i*(i*(i*(4616*i + 15130) - 88671) +
        147720) - 122016) + 55232) - 13308) + 1412) - 24) + i*(i*(i*(i*(i*(i*(i*(30421*i - 154331) + 144440) +
        165000) - 385119) + 277217) - 91890) + 12896) - 384) + i*(i*(i*(i*(i*(i*(i*(90155 - 111812*i) + 504141) -
        636867) - 159849) + 586990) - 321254) + 62720) - 2688) + i*(i*(i*(i*(i*(i*(i*(126101*i + 446243) - 681363) -
        850314) + 1116760) + 232992) - 582240) + 180992) - 10752) + i*(i*(i*(i*(i*(i*(i*(16813*i - 719993) -
        796672) + 1367476) + 1149678) - 1012656) - 403464) + 318080) - 26880) + i*(i*(i*(i*(i*(i*(i*(125689 -
        185690*i) + 1533710) + 1148888) - 1264672) - 1256176) + 314464) + 326144) - 43008) +
        i*(i*(i*(i*(i*(i*(i*(207413*i + 551054) - 169826) - 1685280) - 1426048) + 260704) + 724320) + 161792) -
        43008) + i*(i*(i*(i*(i*(i*(i*(-109264*i - 524248) - 862848) - 302656) + 720192) + 929920) + 383232) +
        5120) - 24576) + i*(i*(i*(i*(i*(i*(i*(23962*i + 157584) + 440920) + 661760) + 561760) + 249344) + 28800) -
        19456) - 6144)=0
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · have e := clearQ (0:F) Em1 Dm1 En0 Dn0 En1 Dn1 (by simpa only [show (0:F)-1=(-1:F) by norm_num] using eqm1) eqn0 (by simpa only [show (0:F)+1=(1:F) by norm_num] using eqn1)
    dsimp only [P,Dm3,Em3,Dn3,En3,Dm2,Em2,Dn2,En2,Dm1,Em1,Dn1,En1,Dn0,En0,H] at e
    exact (mul_eq_zero.mp (show i^2*(c*(c*(i*(i*(5*i + 1) - 10) + 4) + i*(i*(-34*i - 19) + 2) + 16) + i*(i*(31*i +
          56) + 44) + 16)=0 by linear_combination e)).resolve_left (pow_ne_zero _ inv)
  · have e := clearQ (1:F) En0 Dn0 En1 Dn1 En2 Dn2 (by simpa only [show (1:F)-1=(0:F) by norm_num] using eqn0) eqn1 (by simpa only [show (1:F)+1=(2:F) by norm_num] using eqn2)
    dsimp only [P,Dm3,Em3,Dn3,En3,Dm2,Em2,Dn2,En2,Dm1,Em1,Dn1,En1,Dn0,En0,H] at e
    exact (mul_eq_zero.mp (show i^3*-(((c*(i*(i - 2) + 2) + i*(2 - 3*i) + 4)) * ((c*i*(i^2 + 6) + 4*i -
          4)) * ((c*(i - 2) - i - 4))^2)=0 by linear_combination e)).resolve_left (pow_ne_zero _ inv)
  · have e := clearQ (-1:F) Em2 Dm2 Em1 Dm1 En0 Dn0 (by simpa only [show (-1:F)-1=(-2:F) by norm_num] using eqm2) eqm1 (by simpa only [show (-1:F)+1=(0:F) by norm_num] using eqn0)
    dsimp only [P,Dm3,Em3,Dn3,En3,Dm2,Em2,Dn2,En2,Dm1,Em1,Dn1,En1,Dn0,En0,H] at e
    exact (mul_eq_zero.mp (show i^2*(c*(c*(c*(c*(i*(i*(i*(-15*i - 34) + 75) - 39) + 6) + i*(i*(i*(96 - 22*i) +
          162) - 207) + 48) + i*(i*(i*(74*i + 237) - 240) - 306) + 144) + i*(i*(i*(80*i - 263) - 504) + 12) + 192) +
          i*(i*(i*(-72*i - 162) + 48) + 216) + 96)=0 by linear_combination e)).resolve_left (pow_ne_zero _ inv)
  · have e := clearQ (2:F) En1 Dn1 En2 Dn2 En3 Dn3 (by simpa only [show (2:F)-1=(1:F) by norm_num] using eqn1) eqn2 (by simpa only [show (2:F)+1=(3:F) by norm_num] using eqn3)
    dsimp only [P,Dm3,Em3,Dn3,En3,Dm2,Em2,Dn2,En2,Dm1,Em1,Dn1,En1,Dn0,En0,H] at e
    exact (mul_eq_zero.mp (show i^4*(c*(c*(c*(c*(c*(c*(c*(c*i^2*(i*(i*(i*(i*(i*(i*(i*(i*(8*i - 76) + 374) - 1369) +
          3670) - 6795) + 8540) - 7040) + 3408) - 720) + i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(16*i - 152) + 768) - 3162) +
          13703) - 42216) + 81624) - 100112) + 76464) - 34208) + 8448) - 1152) +
          i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(-88*i - 4) + 1244) - 2544) + 2263) - 41307) + 191928) - 398872) + 455856) -
          294080) + 102336) - 16704) + i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(104*i + 876) - 290) - 10605) + 11027) +
          49578) + 10780) - 499352) + 1099440) - 1074144) + 512640) - 103680) +
          i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(-48*i - 860) - 5196) + 3709) + 53910) - 50552) - 244452) + 196340) +
          925344) - 1893104) + 1351680) - 357120) + i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(8*i + 144) + 3712) + 18659) -
          17627) - 159570) + 114984) + 603040) - 413664) - 1365632) + 1950720) - 737280) +
          i*(i*(i*(i*(i*(i*(i*(i*(i*(112*i + 248) - 8995) - 39912) + 34856) + 284736) - 83120) - 863808) + 190848) +
          1391616) - 912384) + i*(i*(i*(i*(i*(i*(i*(i*(i*(-44*i - 640) - 1632) + 11044) + 49240) - 21984) -
          280128) - 77184) + 627712) + 264192) - 626688) + i*(i*(i*(i*(i*(i*(i*(i*(i*(4*i + 104) + 836) + 1936) -
          5440) - 28608) - 8448) + 108288) + 110848) - 122880) - 184320)=0 by linear_combination e)).resolve_left (pow_ne_zero _ inv)
  · have e := clearQ (-2:F) Em3 Dm3 Em2 Dm2 Em1 Dm1 (by simpa only [show (-2:F)-1=(-3:F) by norm_num] using eqm3) eqm2 (by simpa only [show (-2:F)+1=(-1:F) by norm_num] using eqm1)
    dsimp only [P,Dm3,Em3,Dn3,En3,Dm2,Em2,Dn2,En2,Dm1,Em1,Dn1,En1,Dn0,En0,H] at e
    exact (mul_eq_zero.mp (show i^3*(c*(c*(c*(c*(c*(c*(c*(c*(c*i*(i*(i*(i*(i*(i*(i*(11724 - 2792*i) - 20798) +
          20237) - 11676) + 3997) - 752) + 60) + i*(i*(i*(i*(i*(i*(i*(4616*i + 15130) - 88671) + 147720) - 122016) +
          55232) - 13308) + 1412) - 24) + i*(i*(i*(i*(i*(i*(i*(30421*i - 154331) + 144440) + 165000) - 385119) +
          277217) - 91890) + 12896) - 384) + i*(i*(i*(i*(i*(i*(i*(90155 - 111812*i) + 504141) - 636867) - 159849) +
          586990) - 321254) + 62720) - 2688) + i*(i*(i*(i*(i*(i*(i*(126101*i + 446243) - 681363) - 850314) +
          1116760) + 232992) - 582240) + 180992) - 10752) + i*(i*(i*(i*(i*(i*(i*(16813*i - 719993) - 796672) +
          1367476) + 1149678) - 1012656) - 403464) + 318080) - 26880) + i*(i*(i*(i*(i*(i*(i*(125689 - 185690*i) +
          1533710) + 1148888) - 1264672) - 1256176) + 314464) + 326144) - 43008) + i*(i*(i*(i*(i*(i*(i*(207413*i +
          551054) - 169826) - 1685280) - 1426048) + 260704) + 724320) + 161792) - 43008) +
          i*(i*(i*(i*(i*(i*(i*(-109264*i - 524248) - 862848) - 302656) + 720192) + 929920) + 383232) + 5120) -
          24576) + i*(i*(i*(i*(i*(i*(i*(23962*i + 157584) + 440920) + 661760) + 561760) + 249344) + 28800) -
          19456) - 6144)=0 by linear_combination e)).resolve_left (pow_ne_zero _ inv)

end PrimitiveObstruction

namespace PrimitiveObstruction
variable {F : Type*} [Field F]

set_option maxHeartbeats 3000000 in
/-- First factor of the neighboring-label equation. Each r is obtained
by homogeneous substitution. Each b is an integral Bézout identity. -/
private theorem eliminate_1 (c i : F) (hi : i ≠ 0)
    (line : (c*(i*(i - 2) + 2) + i*(2 - 3*i) + 4)=0)
    (e0 : (c*(c*(i*(i*(5*i + 1) - 10) + 4) + i*(i*(-34*i - 19) + 2) + 16) + i*(i*(31*i + 56) + 44) + 16)=0)
    (e2 : (c*(c*(c*(c*(i*(i*(i*(-15*i - 34) + 75) - 39) + 6) + i*(i*(i*(96 - 22*i) + 162) - 207) + 48) +
          i*(i*(i*(74*i + 237) - 240) - 306) + 144) + i*(i*(i*(80*i - 263) - 504) + 12) + 192) + i*(i*(i*(-72*i -
          162) + 48) + 216) + 96)=0)
    (e3 : (c*(c*(c*(c*(c*(c*(c*(c*i^2*(i*(i*(i*(i*(i*(i*(i*(i*(8*i - 76) + 374) - 1369) + 3670) - 6795) + 8540) -
          7040) + 3408) - 720) + i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(16*i - 152) + 768) - 3162) + 13703) - 42216) +
          81624) - 100112) + 76464) - 34208) + 8448) - 1152) + i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(-88*i - 4) + 1244) -
          2544) + 2263) - 41307) + 191928) - 398872) + 455856) - 294080) + 102336) - 16704) +
          i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(104*i + 876) - 290) - 10605) + 11027) + 49578) + 10780) - 499352) +
          1099440) - 1074144) + 512640) - 103680) + i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(-48*i - 860) - 5196) + 3709) +
          53910) - 50552) - 244452) + 196340) + 925344) - 1893104) + 1351680) - 357120) +
          i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(8*i + 144) + 3712) + 18659) - 17627) - 159570) + 114984) + 603040) -
          413664) - 1365632) + 1950720) - 737280) + i*(i*(i*(i*(i*(i*(i*(i*(i*(112*i + 248) - 8995) - 39912) +
          34856) + 284736) - 83120) - 863808) + 190848) + 1391616) - 912384) + i*(i*(i*(i*(i*(i*(i*(i*(i*(-44*i -
          640) - 1632) + 11044) + 49240) - 21984) - 280128) - 77184) + 627712) + 264192) - 626688) +
          i*(i*(i*(i*(i*(i*(i*(i*(i*(4*i + 104) + 836) + 1936) - 5440) - 28608) - 8448) + 108288) + 110848) -
          122880) - 184320)=0)
    (e4 : (c*(c*(c*(c*(c*(c*(c*(c*(c*i*(i*(i*(i*(i*(i*(i*(11724 - 2792*i) - 20798) + 20237) - 11676) + 3997) -
          752) + 60) + i*(i*(i*(i*(i*(i*(i*(4616*i + 15130) - 88671) + 147720) - 122016) + 55232) - 13308) + 1412) -
          24) + i*(i*(i*(i*(i*(i*(i*(30421*i - 154331) + 144440) + 165000) - 385119) + 277217) - 91890) + 12896) -
          384) + i*(i*(i*(i*(i*(i*(i*(90155 - 111812*i) + 504141) - 636867) - 159849) + 586990) - 321254) + 62720) -
          2688) + i*(i*(i*(i*(i*(i*(i*(126101*i + 446243) - 681363) - 850314) + 1116760) + 232992) - 582240) +
          180992) - 10752) + i*(i*(i*(i*(i*(i*(i*(16813*i - 719993) - 796672) + 1367476) + 1149678) - 1012656) -
          403464) + 318080) - 26880) + i*(i*(i*(i*(i*(i*(i*(125689 - 185690*i) + 1533710) + 1148888) - 1264672) -
          1256176) + 314464) + 326144) - 43008) + i*(i*(i*(i*(i*(i*(i*(207413*i + 551054) - 169826) - 1685280) -
          1426048) + 260704) + 724320) + 161792) - 43008) + i*(i*(i*(i*(i*(i*(i*(-109264*i - 524248) - 862848) -
          302656) + 720192) + 929920) + 383232) + 5120) - 24576) + i*(i*(i*(i*(i*(i*(i*(23962*i + 157584) +
          440920) + 661760) + 561760) + 249344) + 28800) - 19456) - 6144)=0)
    : (510994219008 : F)=0 := by
  let U : F := (i*(3*i - 2) - 4)
  let V : F := (i*(i - 2) + 2)
  have link : U=V*c := by dsimp [U,V]; linear_combination -line
  have r0 : (i*(i*(i*(i*(96 - 26*i) - 180) + 38) + 292) + 32)=0 := by
    have b : i^2*(i*(i*(i*(i*(96 - 26*i) - 180) + 38) + 292) + 32)=(((i*(i*(5*i + 1) - 10) + 4))*U^2*V^0 +
          ((i*(i*(-34*i - 19) + 2) + 16))*U^1*V^1 + ((i*(i*(31*i + 56) + 44) +
          16))*U^0*V^2) := by dsimp only [U,V]; ring
    rw [link] at b
    apply (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 2 hi)
    rw [b]
    linear_combination V^2*e0
  have r2 : (i*(i*(i*(i*(i*(i*(i*(2060 - 975*i) + 10297) - 29048) + 1682) + 33762) - 1428) - 15936) - 2304)=0 := by
    have b : i^4*(i*(i*(i*(i*(i*(i*(i*(2060 - 975*i) + 10297) - 29048) + 1682) + 33762) - 1428) - 15936) -
          2304)=(((i*(i*(i*(-15*i - 34) + 75) - 39) + 6))*U^4*V^0 + ((i*(i*(i*(96 - 22*i) + 162) - 207) +
          48))*U^3*V^1 + ((i*(i*(i*(74*i + 237) - 240) - 306) + 144))*U^2*V^2 + ((i*(i*(i*(80*i - 263) - 504) +
          12) + 192))*U^1*V^3 + ((i*(i*(i*(-72*i - 162) + 48) + 216) + 96))*U^0*V^4) := by dsimp only [U,V]; ring
    rw [link] at b
    apply (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 4 hi)
    rw [b]
    linear_combination V^4*e2
  have r3 : (i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(44928*i - 882992) + 8004032) - 45394655) +
        185228864) - 590511970) + 1539663634) - 3352578828) + 6162686800) - 9649746124) + 12940546520) -
        14826148672) + 14340729904) - 11397413440) + 7070267168) - 3217838848) + 1110147200) - 406496512) +
        170191872) - 45990912) + 4681728) + 73728)=0 := by
    have b : i^6*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(44928*i - 882992) + 8004032) -
          45394655) + 185228864) - 590511970) + 1539663634) - 3352578828) + 6162686800) - 9649746124) +
          12940546520) - 14826148672) + 14340729904) - 11397413440) + 7070267168) - 3217838848) + 1110147200) -
          406496512) + 170191872) - 45990912) + 4681728) + 73728)=(((i^2*(i*(i*(i*(i*(i*(i*(i*(i*(8*i - 76) + 374) -
          1369) + 3670) - 6795) + 8540) - 7040) + 3408) - 720)))*U^8*V^0 + ((i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(16*i -
          152) + 768) - 3162) + 13703) - 42216) + 81624) - 100112) + 76464) - 34208) + 8448) - 1152))*U^7*V^1 +
          ((i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(-88*i - 4) + 1244) - 2544) + 2263) - 41307) + 191928) - 398872) +
          455856) - 294080) + 102336) - 16704))*U^6*V^2 + ((i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(104*i + 876) - 290) -
          10605) + 11027) + 49578) + 10780) - 499352) + 1099440) - 1074144) + 512640) - 103680))*U^5*V^3 +
          ((i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(-48*i - 860) - 5196) + 3709) + 53910) - 50552) - 244452) + 196340) +
          925344) - 1893104) + 1351680) - 357120))*U^4*V^4 + ((i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(8*i + 144) + 3712) +
          18659) - 17627) - 159570) + 114984) + 603040) - 413664) - 1365632) + 1950720) - 737280))*U^3*V^5 +
          ((i*(i*(i*(i*(i*(i*(i*(i*(i*(112*i + 248) - 8995) - 39912) + 34856) + 284736) - 83120) - 863808) +
          190848) + 1391616) - 912384))*U^2*V^6 + ((i*(i*(i*(i*(i*(i*(i*(i*(i*(-44*i - 640) - 1632) + 11044) +
          49240) - 21984) - 280128) - 77184) + 627712) + 264192) - 626688))*U^1*V^7 +
          ((i*(i*(i*(i*(i*(i*(i*(i*(i*(4*i + 104) + 836) + 1936) - 5440) - 28608) - 8448) + 108288) + 110848) -
          122880) - 184320))*U^0*V^8) := by dsimp only [U,V]; ring
    rw [link] at b
    apply (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 6 hi)
    rw [b]
    linear_combination V^8*e3
  have r4 : (i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(143500721 - 11095928*i) - 723149435) + 1599453596) -
        478919668) - 4506179622) + 6587654834) + 2899768444) - 11531006500) + 1426514612) + 10427968288) -
        2980276080) - 5870086384) + 1971344576) + 1735941120) - 571170816) - 156565504) + 11272192) +
        4194304)=0 := by
    have b : i^8*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(143500721 - 11095928*i) - 723149435) +
          1599453596) - 478919668) - 4506179622) + 6587654834) + 2899768444) - 11531006500) + 1426514612) +
          10427968288) - 2980276080) - 5870086384) + 1971344576) + 1735941120) - 571170816) - 156565504) +
          11272192) + 4194304)=(((i*(i*(i*(i*(i*(i*(i*(11724 - 2792*i) - 20798) + 20237) - 11676) + 3997) - 752) +
          60)))*U^9*V^0 + ((i*(i*(i*(i*(i*(i*(i*(4616*i + 15130) - 88671) + 147720) - 122016) + 55232) - 13308) +
          1412) - 24))*U^8*V^1 + ((i*(i*(i*(i*(i*(i*(i*(30421*i - 154331) + 144440) + 165000) - 385119) + 277217) -
          91890) + 12896) - 384))*U^7*V^2 + ((i*(i*(i*(i*(i*(i*(i*(90155 - 111812*i) + 504141) - 636867) - 159849) +
          586990) - 321254) + 62720) - 2688))*U^6*V^3 + ((i*(i*(i*(i*(i*(i*(i*(126101*i + 446243) - 681363) -
          850314) + 1116760) + 232992) - 582240) + 180992) - 10752))*U^5*V^4 + ((i*(i*(i*(i*(i*(i*(i*(16813*i -
          719993) - 796672) + 1367476) + 1149678) - 1012656) - 403464) + 318080) - 26880))*U^4*V^5 +
          ((i*(i*(i*(i*(i*(i*(i*(125689 - 185690*i) + 1533710) + 1148888) - 1264672) - 1256176) + 314464) +
          326144) - 43008))*U^3*V^6 + ((i*(i*(i*(i*(i*(i*(i*(207413*i + 551054) - 169826) - 1685280) - 1426048) +
          260704) + 724320) + 161792) - 43008))*U^2*V^7 + ((i*(i*(i*(i*(i*(i*(i*(-109264*i - 524248) - 862848) -
          302656) + 720192) + 929920) + 383232) + 5120) - 24576))*U^1*V^8 + ((i*(i*(i*(i*(i*(i*(i*(23962*i +
          157584) + 440920) + 661760) + 561760) + 249344) + 28800) - 19456) -
          6144))*U^0*V^9) := by dsimp only [U,V]; ring
    rw [link] at b
    apply (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 8 hi)
    rw [b]
    linear_combination V^9*e4
  have b2 : (1255715846678172380626944 : F)=0 := by
    linear_combination (i*(i*(i*(i*(i*(i*(17930484209920416648100 - 9064820725578785061375*i) +
          93217869169444396590825) - 255919342372290123765088) + 33113863405609912311858) +
          266648926160866090367922) - 31536621821410398213540) - 120870705653986050099360)*r0 + (i*(i*(i*(241728552682100934970*i -
          859953395475247459184) + 1689132849886739035252) - 375578917090330432806) - 2223775359203874124916)*r2
  have b3 : (5915377943492164606167013267937230854429586378727620608000 : F)=0 := by
    linear_combination (i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(508154885723310434724754665382784299768700509348596096*i -
          10471467608856028376779719355294742036005612947023367280) + 99231519303751329529679239288234168215199263610700779104) -
          585340585399948876427576350594450994609504463446276518099) + 2468436890545389916157054990180617351201107032152602825282) -
          8089542631364212217703002572750066557219202620695783360102) + 21624302539137654668829879847685724283697966594356967666670) -
          48247599590907784794920133335870390400802016442702413873616) + 90869311776758914651714713231837766695909448455493687279856) -
          145787159510376343070092598776890844398783767057038799584764) + 200492137666885964548651777897684833157004984647905082226464) -
          236127625507683187924362804373745366579948976731629739408128) + 235872772943813447293680791098397679157991262401294868747376) -
          195394765986735620175461154727579852215287646295675723062496) + 128520805477156685099374244863503175713666728687483646086112) -
          63622604509073548189232280537240806448900852410289153624128) + 24085638535247614224813318189752514993933818060088950555648) -
          8837485227737736737060031195618873028115374440461775927552) + 3596277450356994332979966880482265757149782474410643227136) -
          1112246345626820653116330622323994180301384998875045519360) + 195354398066967360767885837485474190690216239870791315456)*r0 + (i*(i*(i*(294071114423212057132381172096518691995775757724882*i -
          1366154411345122836057995797777807888871241934986284) + 2597272206116578055178066155667288556525042293527404) -
          1599985286064776689472186617313011144452008870789430) - 4556787036821708691478590652098839622088396499806064)*r3
  have b4 : (100569074124062406410440547938982219178961360643948544 : F)=0 := by
    linear_combination (i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(3464473040364069785704285963367931801329874967561336*i -
          42408383532155781665849011421446636352568611880730065) + 200454171656284847229763469000694977342397251243068483) -
          405159548050782718829937192082302597786839735370242196) + 50634655267263678275952885239498691400863807991059092) +
          1175116263324785604944897316842190568434826312877427014) - 1463307584034973755810349511421987607324724153142557282) -
          864478750729726714871538608577439447124222468082021292) + 2530106294198403526294216326579752197857858206255732356) -
          115963006599604695607812277093348042645056235869671124) - 2186499596979258308206529809076665707075503833271025152) +
          540962451818820308166855279266097283766662147303682416) + 1149655382459505646104352195505943643301202175668386160) -
          411313245640507104279343586502002531058109408191198784) - 297403992839535818905524830479608198246715850377257472) +
          126595423024770391141786182686749763141194271512506368) + 14555116855812953928922461217866021947853494773448704) -
          3483081872979999632939624214237495191783451763671040)*r0 + (i*(i*(i*(24357969756715836533299022663496007007867777648 -
          8117959944356687825327582789611308475918079962*i) - 48732657612486874042311406387371587556024459700) -
          4417481484544829980853830200386859623761040250) + 50551341547828291574599390696187511757858232756)*r4
  linear_combination (2934417253367884337613880107194481200104048607)*b2 + (-622917805256)*b3 + (0)*b4

set_option maxHeartbeats 3000000 in
/-- Second factor, with the same homogeneous substitution and a new
univariate Bézout certificate. -/
private theorem eliminate_2 (c i : F) (hi : i ≠ 0)
    (line : (c*i*(i^2 + 6) + 4*i - 4)=0)
    (e0 : (c*(c*(i*(i*(5*i + 1) - 10) + 4) + i*(i*(-34*i - 19) + 2) + 16) + i*(i*(31*i + 56) + 44) + 16)=0)
    (e2 : (c*(c*(c*(c*(i*(i*(i*(-15*i - 34) + 75) - 39) + 6) + i*(i*(i*(96 - 22*i) + 162) - 207) + 48) +
          i*(i*(i*(74*i + 237) - 240) - 306) + 144) + i*(i*(i*(80*i - 263) - 504) + 12) + 192) + i*(i*(i*(-72*i -
          162) + 48) + 216) + 96)=0)
    (e3 : (c*(c*(c*(c*(c*(c*(c*(c*i^2*(i*(i*(i*(i*(i*(i*(i*(i*(8*i - 76) + 374) - 1369) + 3670) - 6795) + 8540) -
          7040) + 3408) - 720) + i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(16*i - 152) + 768) - 3162) + 13703) - 42216) +
          81624) - 100112) + 76464) - 34208) + 8448) - 1152) + i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(-88*i - 4) + 1244) -
          2544) + 2263) - 41307) + 191928) - 398872) + 455856) - 294080) + 102336) - 16704) +
          i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(104*i + 876) - 290) - 10605) + 11027) + 49578) + 10780) - 499352) +
          1099440) - 1074144) + 512640) - 103680) + i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(-48*i - 860) - 5196) + 3709) +
          53910) - 50552) - 244452) + 196340) + 925344) - 1893104) + 1351680) - 357120) +
          i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(8*i + 144) + 3712) + 18659) - 17627) - 159570) + 114984) + 603040) -
          413664) - 1365632) + 1950720) - 737280) + i*(i*(i*(i*(i*(i*(i*(i*(i*(112*i + 248) - 8995) - 39912) +
          34856) + 284736) - 83120) - 863808) + 190848) + 1391616) - 912384) + i*(i*(i*(i*(i*(i*(i*(i*(i*(-44*i -
          640) - 1632) + 11044) + 49240) - 21984) - 280128) - 77184) + 627712) + 264192) - 626688) +
          i*(i*(i*(i*(i*(i*(i*(i*(i*(4*i + 104) + 836) + 1936) - 5440) - 28608) - 8448) + 108288) + 110848) -
          122880) - 184320)=0)
    (e4 : (c*(c*(c*(c*(c*(c*(c*(c*(c*i*(i*(i*(i*(i*(i*(i*(11724 - 2792*i) - 20798) + 20237) - 11676) + 3997) -
          752) + 60) + i*(i*(i*(i*(i*(i*(i*(4616*i + 15130) - 88671) + 147720) - 122016) + 55232) - 13308) + 1412) -
          24) + i*(i*(i*(i*(i*(i*(i*(30421*i - 154331) + 144440) + 165000) - 385119) + 277217) - 91890) + 12896) -
          384) + i*(i*(i*(i*(i*(i*(i*(90155 - 111812*i) + 504141) - 636867) - 159849) + 586990) - 321254) + 62720) -
          2688) + i*(i*(i*(i*(i*(i*(i*(126101*i + 446243) - 681363) - 850314) + 1116760) + 232992) - 582240) +
          180992) - 10752) + i*(i*(i*(i*(i*(i*(i*(16813*i - 719993) - 796672) + 1367476) + 1149678) - 1012656) -
          403464) + 318080) - 26880) + i*(i*(i*(i*(i*(i*(i*(125689 - 185690*i) + 1533710) + 1148888) - 1264672) -
          1256176) + 314464) + 326144) - 43008) + i*(i*(i*(i*(i*(i*(i*(207413*i + 551054) - 169826) - 1685280) -
          1426048) + 260704) + 724320) + 161792) - 43008) + i*(i*(i*(i*(i*(i*(i*(-109264*i - 524248) - 862848) -
          302656) + 720192) + 929920) + 383232) + 5120) - 24576) + i*(i*(i*(i*(i*(i*(i*(23962*i + 157584) +
          440920) + 661760) + 561760) + 249344) + 28800) - 19456) - 6144)=0)
    : (7650490466304 : F)=0 := by
  let U : F := (4 - 4*i)
  let V : F := (i*(i^2 + 6))
  have link : U=V*c := by dsimp [U,V]; linear_combination -line
  have r0 : (i*(i*(i*(i*(i*(i*(i*(i*(31*i + 56) + 552) + 628) + 2456) + 1648) + 1032) + 640) + 96) + 64)=0 := by
    have b : i^0*(i*(i*(i*(i*(i*(i*(i*(i*(31*i + 56) + 552) + 628) + 2456) + 1648) + 1032) + 640) + 96) +
          64)=(((i*(i*(5*i + 1) - 10) + 4))*U^2*V^0 + ((i*(i*(-34*i - 19) + 2) + 16))*U^1*V^1 + ((i*(i*(31*i + 56) +
          44) + 16))*U^0*V^2) := by dsimp only [U,V]; ring
    rw [link] at b
    apply (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 0 hi)
    rw [b]
    linear_combination V^2*e0
  have r2 : (i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(-72*i - 162) - 2000) - 2300) - 17916) - 5752) - 62088) +
        31776) - 64176) + 153568) + 45280) + 122496) + 52288) + 31232) + 16512) + 2304) + 1536)=0 := by
    have b : i^0*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(-72*i - 162) - 2000) - 2300) - 17916) - 5752) -
          62088) + 31776) - 64176) + 153568) + 45280) + 122496) + 52288) + 31232) + 16512) + 2304) +
          1536)=(((i*(i*(i*(-15*i - 34) + 75) - 39) + 6))*U^4*V^0 + ((i*(i*(i*(96 - 22*i) + 162) - 207) +
          48))*U^3*V^1 + ((i*(i*(i*(74*i + 237) - 240) - 306) + 144))*U^2*V^2 + ((i*(i*(i*(80*i - 263) - 504) +
          12) + 192))*U^1*V^3 + ((i*(i*(i*(-72*i - 162) + 48) + 216) + 96))*U^0*V^4) := by dsimp only [U,V]; ring
    rw [link] at b
    apply (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 0 hi)
    rw [b]
    linear_combination V^4*e2
  have r3 : (i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(4*i +
        104) + 1204) + 9312) + 51872) + 218448) + 675200) + 1330144) - 10704) - 12985088) - 64884928) - 206968832) -
        490343424) - 856549760) - 935350912) + 155324672) + 3603170048) + 9993631744) + 17581116416) +
        21231497216) + 13242707968) - 12118329344) - 53784266752) - 100816089088) - 137156960256) - 149078982656) -
        133986418688) - 100250091520) - 62365499392) - 31754289152) - 12945195008) - 4035969024) - 887095296) -
        113246208)=0 := by
    have b : i^1*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(4*i +
          104) + 1204) + 9312) + 51872) + 218448) + 675200) + 1330144) - 10704) - 12985088) - 64884928) -
          206968832) - 490343424) - 856549760) - 935350912) + 155324672) + 3603170048) + 9993631744) +
          17581116416) + 21231497216) + 13242707968) - 12118329344) - 53784266752) - 100816089088) - 137156960256) -
          149078982656) - 133986418688) - 100250091520) - 62365499392) - 31754289152) - 12945195008) - 4035969024) -
          887095296) - 113246208)=(((i^2*(i*(i*(i*(i*(i*(i*(i*(i*(8*i - 76) + 374) - 1369) + 3670) - 6795) + 8540) -
          7040) + 3408) - 720)))*U^8*V^0 + ((i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(16*i - 152) + 768) - 3162) + 13703) -
          42216) + 81624) - 100112) + 76464) - 34208) + 8448) - 1152))*U^7*V^1 +
          ((i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(-88*i - 4) + 1244) - 2544) + 2263) - 41307) + 191928) - 398872) +
          455856) - 294080) + 102336) - 16704))*U^6*V^2 + ((i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(104*i + 876) - 290) -
          10605) + 11027) + 49578) + 10780) - 499352) + 1099440) - 1074144) + 512640) - 103680))*U^5*V^3 +
          ((i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(-48*i - 860) - 5196) + 3709) + 53910) - 50552) - 244452) + 196340) +
          925344) - 1893104) + 1351680) - 357120))*U^4*V^4 + ((i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(8*i + 144) + 3712) +
          18659) - 17627) - 159570) + 114984) + 603040) - 413664) - 1365632) + 1950720) - 737280))*U^3*V^5 +
          ((i*(i*(i*(i*(i*(i*(i*(i*(i*(112*i + 248) - 8995) - 39912) + 34856) + 284736) - 83120) - 863808) +
          190848) + 1391616) - 912384))*U^2*V^6 + ((i*(i*(i*(i*(i*(i*(i*(i*(i*(-44*i - 640) - 1632) + 11044) +
          49240) - 21984) - 280128) - 77184) + 627712) + 264192) - 626688))*U^1*V^7 +
          ((i*(i*(i*(i*(i*(i*(i*(i*(i*(4*i + 104) + 836) + 1936) - 5440) - 28608) - 8448) + 108288) + 110848) -
          122880) - 184320))*U^0*V^8) := by dsimp only [U,V]; ring
    rw [link] at b
    apply (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 1 hi)
    rw [b]
    linear_combination V^8*e3
  have r4 : (i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(23962*i +
        157584) + 2171924) + 10831232) + 81077888) + 319829056) + 1672268304) + 5330245344) + 21315871488) +
        55390061952) + 176716456512) + 374442206208) + 972575336192) + 1669397433600) + 3551758704896) +
        4883139250688) + 8434307949568) + 9190322725888) + 12474983296000) + 10840542973952) + 10862325444608) +
        7918389329920) + 5762682933248) + 3692106973184) + 1932248293376) + 1126529646592) + 417432797184) +
        225164034048) + 58101399552) + 28477816832) + 5086511104) + 2067660800) + 261357568) + 65536000) +
        6291456)=0 := by
    have b : i^1*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(23962*i +
          157584) + 2171924) + 10831232) + 81077888) + 319829056) + 1672268304) + 5330245344) + 21315871488) +
          55390061952) + 176716456512) + 374442206208) + 972575336192) + 1669397433600) + 3551758704896) +
          4883139250688) + 8434307949568) + 9190322725888) + 12474983296000) + 10840542973952) + 10862325444608) +
          7918389329920) + 5762682933248) + 3692106973184) + 1932248293376) + 1126529646592) + 417432797184) +
          225164034048) + 58101399552) + 28477816832) + 5086511104) + 2067660800) + 261357568) + 65536000) +
          6291456)=(((i*(i*(i*(i*(i*(i*(i*(11724 - 2792*i) - 20798) + 20237) - 11676) + 3997) - 752) +
          60)))*U^9*V^0 + ((i*(i*(i*(i*(i*(i*(i*(4616*i + 15130) - 88671) + 147720) - 122016) + 55232) - 13308) +
          1412) - 24))*U^8*V^1 + ((i*(i*(i*(i*(i*(i*(i*(30421*i - 154331) + 144440) + 165000) - 385119) + 277217) -
          91890) + 12896) - 384))*U^7*V^2 + ((i*(i*(i*(i*(i*(i*(i*(90155 - 111812*i) + 504141) - 636867) - 159849) +
          586990) - 321254) + 62720) - 2688))*U^6*V^3 + ((i*(i*(i*(i*(i*(i*(i*(126101*i + 446243) - 681363) -
          850314) + 1116760) + 232992) - 582240) + 180992) - 10752))*U^5*V^4 + ((i*(i*(i*(i*(i*(i*(i*(16813*i -
          719993) - 796672) + 1367476) + 1149678) - 1012656) - 403464) + 318080) - 26880))*U^4*V^5 +
          ((i*(i*(i*(i*(i*(i*(i*(125689 - 185690*i) + 1533710) + 1148888) - 1264672) - 1256176) + 314464) +
          326144) - 43008))*U^3*V^6 + ((i*(i*(i*(i*(i*(i*(i*(207413*i + 551054) - 169826) - 1685280) - 1426048) +
          260704) + 724320) + 161792) - 43008))*U^2*V^7 + ((i*(i*(i*(i*(i*(i*(i*(-109264*i - 524248) - 862848) -
          302656) + 720192) + 929920) + 383232) + 5120) - 24576))*U^1*V^8 + ((i*(i*(i*(i*(i*(i*(i*(23962*i +
          157584) + 440920) + 661760) + 561760) + 249344) + 28800) - 19456) -
          6144))*U^0*V^9) := by dsimp only [U,V]; ring
    rw [link] at b
    apply (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 1 hi)
    rw [b]
    linear_combination V^9*e4
  have b2 : (52576977558126578405777560977408 : F)=0 := by
    linear_combination (i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(-4263681914051029525714272873624*i -
          9729657453643649178981189857766) - 118081707649460583421823834687140) -
          138460515248194160977454880735584) - 1046956993055267929181100223911980) -
          352523635492955010069269676723712) - 3524711945231634340075108349259856) +
          1823832835858828035186697144180112) - 3192428023011956834920455868505296) +
          8707083438294737428729037423274880) + 3457443150255315998948532011369760) +
          6007013329637841347099707026336384) + 2749236712871048482654364237386112) +
          1003051756960349226989320777442304) + 580791460034408781735063630466944) -
          1031943674259877249904086191360)*r0 + (i*(i*(i*(i*(i*(i*(i*(-1835751935216415490238089709477*i -
          3374913260343770396803411577478) - 32509810451180124354658778320434) - 37702354065592722003614786621420) -
          141574326274968327195780062240772) - 96241993105798892764775160550376) -
          42117024772832617546719423933464) - 24250988872746973892352043418848) + 77227456191900209895598357568)*r2
  have b3 : (9171329596923363972077024872102522229960498192469333007863274689676605665574912 : F)=0 := by
    linear_combination (i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(8843890555273543702569280860088980305180581849358279565777373387219324*i +
          226585440950420605572516719226652598960558018312581496445254691172854888) +
          2570080294504988504814681397816706021399643440366647035945001457450090028) +
          19459779294295898027054033553181638262591095263690034318913888345828936080) +
          105544196364444874482830119758406933214661425787995713198920165849188021600) +
          429466809025223221453408467488981898298126562819837931027909478892091170576) +
          1255821236250635180531719199030714615261503831067645380252725622911586198592) +
          2157377137020700258228212204797611585296379579876930496698905244874471390368) -
          1767924490968017356682922222596394243043376933837843482990692365498249256496) -
          29760059539105445988820795184351318957056457607235349606475823922670611138368) -
          131586224493871239456148606614103897792605337304015658252116832174127710673216) -
          388055505142811501812511611749698145423388578850291794103527106998402713435264) -
          844384213494546615206255206962258966578127516614866200287284932489991876527616) -
          1288543734248829114014580356133671935654505639179590335528675081467368277070464) -
          928317030990538035491441827525651508144818795855618477167843671447873371312000) +
          1772207543309055172227731077758044794337176451079429830176223786066373359181056) +
          8314268773908794649842265039508051379841928648215009155273498373125633301763328) +
          18243405068075127995887736484429921972136624324009745897671255424244617594963968) +
          26468800556210724269702788386009475160608299948396947394859917611046035771161600) +
          23263428899706202359517543967336887892462273925771565461291732810987765097330688) -
          1700221188656940667175860321420476324001370148761877439165021663533263097008128) -
          50040469853544561075590679930965714000563164296875869845015094674177199280437248) -
          109432765701900777578091632523925029969661335570767674135745209516182874825594880) -
          155433771058112906065064399730726859046491097375937179403121158527467318690164736) -
          166709314020627234034273614129955796887229104103331516463742220933072085049335808) -
          137679654694229158482246671077464864606571591499468324258017737907929851822899200) -
          84221245686986020400129027544823545996825952337578967004412471682616412289826816) -
          31380157982035102073647800754984543225307613517855635348094729359446838237528064) +
          1929640470906931919120992889849482727436323537514019561664114269697070640660480) +
          12649847894269958065418129834879244956634940637892706699764141574277869611515904) +
          9949611135475674460388362248403749021840706942404364690167385651828881115054080) +
          4215576554082377453269989197955215630976145682525793025249657715940983307239424) +
          965453968580257732577862359732160061665387459320004725344148379704484968792064)*r0 + (i*(i*(i*(i*(i*(i*(i*(-68540151803369963694911926665689597365149509332526666634774643750949761*i -
          97807688251970248955264412739873834722965545167829178867466346486002132) -
          1137189764981712876278211003335598823702862730975012751263311721422499368) -
          883173870586183506861944355750633065191236509227326578376004386640254516) -
          4297948885007978491753111024960499491384207011504356820876040092267187608) -
          1261161078889385754782321800605277088794809687609548716588786055477439184) +
          1530959617169222764570593604560609756692527700063913213527070665555846696) -
          438793446935482609251495110937094869241654054515580069829691171800898016) +
          464631225375891887814081740827522646203079039997621548742384571600052448)*r3
  have b4 : (32498152931258842917793835176502699979306536490154791522244673667072 : F)=0 := by
    linear_combination (i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(2763493427499423640851103773256353388011209399639800850513383258714*i +
          20113794785225129181403985428604414345158012305132602943328347639322) +
          262889568135874128769608669396408261650841002566792544432801070208812) +
          1422345880935287556995568588479912671586437489816557745557236864493800) +
          10193463259197680810976264939807596254988807795575164252202142138269048) +
          43261418385971964118658785944092640459105376790709627926470728903672752) +
          217420665055514304328244336443693678519665256141103957367502354072287968) +
          744354050196817449428148856602960004377527028671675186577229706628934736) +
          2861174474295649770637152334302133604731578788271362818666735378704468608) +
          8013843543009724573085085508717626332100354688364901719754524115090458720) +
          24483988069862741226263801175428874967706587807003539222413060163030483968) +
          56405227302162521675815946448225046919411679304489365859483509277318681088) +
          139193064442673886800767574652504352294208428008960071727458419186409855488) +
          263551254948011963935006722231931402285950394853787580760945921919840222976) +
          525913249308438027214132218253647880372621859673398179707235392863801273856) +
          814242625263702357664289115156912950645209687451667574919111616396179949824) +
          1296084592811472085322130059638762319918299467093612380240704923477304387584) +
          1628582502413007259633883216224987834701008309693989803793197196616144578048) +
          2003347306419321222771939249819447672140921036977439516701301807849995338752) +
          2028483516640008542530210791257893297004522983283447472233140904467651821568) +
          1848941833160903127320545574133567389670260332161699229650486560784760682496) +
          1499683207301084218580523417287443343211975722108077263325056284831337238528) +
          1040569971419491865966350793719196652747055106986756944144724487222371786752) +
          673250736228465801993858237450769779534459276906278369451525378452895199232) +
          369235918072938150385787145257887690557317748013175873573557260613456691200) +
          187163216406608787837991748973564648316096128501193802230488916105986621440) +
          84005795276062230338426633645744662507402564385675918249753749852692758528) +
          32016634663523359928094218135828629161934072996196289141192841780346814464) +
          12063109050020866903137901411334698885409873780620076254322362607133655040) +
          3214617624846111581276854143274106709692179271351683929438394421952249856) +
          1007741198286684998351922181968675119870029332443449617964587948101402624) +
          166569621881188131564206460424576112029414861792162991626943712331694080) +
          37579250777357476187003859407600109320489233642385944129452626865029120) +
          3082771868281382577001757534063741442299864606127492133829759466995712)*r0 + (i*(i*(i*(i*(i*(i*(i*(-3575173034491366866972048116640804399814184600151649543690630207*i -
          8968082915226574248654625205590856935489843995018863082338033919) -
          67739211930836120031087226694066368838279471982653405735277653964) -
          115878793561361201562850198747420831777333030900555441879290439546) -
          325283594948556138533437277184534585669842688356707125562026322824) -
          372474046405332241372278324183569809532671806851411664948615637684) -
          209066243182807802823140508309538333102602329262580095128807939872) -
          102706817946646494066392748371302358293052142615485301387226650272) -
          31354411668312903417777170871878139115526203831938003186159509216)*r4
  linear_combination (-4189443238926572073772118457091652593575319455559361848326097106124912361350217679978475301525625568471722091076712519)*b2 + (24017048000104501766062583483802140269777964584854497154605511974236650)*b3 + (-52)*b4

set_option maxHeartbeats 3000000 in
/-- Third factor, including the case in which the forward recurrence has
a zero denominator. -/
private theorem eliminate_3 (c i : F) (hi : i ≠ 0)
    (line : (c*(i - 2) - i - 4)=0)
    (e0 : (c*(c*(i*(i*(5*i + 1) - 10) + 4) + i*(i*(-34*i - 19) + 2) + 16) + i*(i*(31*i + 56) + 44) + 16)=0)
    (e2 : (c*(c*(c*(c*(i*(i*(i*(-15*i - 34) + 75) - 39) + 6) + i*(i*(i*(96 - 22*i) + 162) - 207) + 48) +
          i*(i*(i*(74*i + 237) - 240) - 306) + 144) + i*(i*(i*(80*i - 263) - 504) + 12) + 192) + i*(i*(i*(-72*i -
          162) + 48) + 216) + 96)=0)
    (e3 : (c*(c*(c*(c*(c*(c*(c*(c*i^2*(i*(i*(i*(i*(i*(i*(i*(i*(8*i - 76) + 374) - 1369) + 3670) - 6795) + 8540) -
          7040) + 3408) - 720) + i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(16*i - 152) + 768) - 3162) + 13703) - 42216) +
          81624) - 100112) + 76464) - 34208) + 8448) - 1152) + i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(-88*i - 4) + 1244) -
          2544) + 2263) - 41307) + 191928) - 398872) + 455856) - 294080) + 102336) - 16704) +
          i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(104*i + 876) - 290) - 10605) + 11027) + 49578) + 10780) - 499352) +
          1099440) - 1074144) + 512640) - 103680) + i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(-48*i - 860) - 5196) + 3709) +
          53910) - 50552) - 244452) + 196340) + 925344) - 1893104) + 1351680) - 357120) +
          i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(8*i + 144) + 3712) + 18659) - 17627) - 159570) + 114984) + 603040) -
          413664) - 1365632) + 1950720) - 737280) + i*(i*(i*(i*(i*(i*(i*(i*(i*(112*i + 248) - 8995) - 39912) +
          34856) + 284736) - 83120) - 863808) + 190848) + 1391616) - 912384) + i*(i*(i*(i*(i*(i*(i*(i*(i*(-44*i -
          640) - 1632) + 11044) + 49240) - 21984) - 280128) - 77184) + 627712) + 264192) - 626688) +
          i*(i*(i*(i*(i*(i*(i*(i*(i*(4*i + 104) + 836) + 1936) - 5440) - 28608) - 8448) + 108288) + 110848) -
          122880) - 184320)=0)
    (e4 : (c*(c*(c*(c*(c*(c*(c*(c*(c*i*(i*(i*(i*(i*(i*(i*(11724 - 2792*i) - 20798) + 20237) - 11676) + 3997) -
          752) + 60) + i*(i*(i*(i*(i*(i*(i*(4616*i + 15130) - 88671) + 147720) - 122016) + 55232) - 13308) + 1412) -
          24) + i*(i*(i*(i*(i*(i*(i*(30421*i - 154331) + 144440) + 165000) - 385119) + 277217) - 91890) + 12896) -
          384) + i*(i*(i*(i*(i*(i*(i*(90155 - 111812*i) + 504141) - 636867) - 159849) + 586990) - 321254) + 62720) -
          2688) + i*(i*(i*(i*(i*(i*(i*(126101*i + 446243) - 681363) - 850314) + 1116760) + 232992) - 582240) +
          180992) - 10752) + i*(i*(i*(i*(i*(i*(i*(16813*i - 719993) - 796672) + 1367476) + 1149678) - 1012656) -
          403464) + 318080) - 26880) + i*(i*(i*(i*(i*(i*(i*(125689 - 185690*i) + 1533710) + 1148888) - 1264672) -
          1256176) + 314464) + 326144) - 43008) + i*(i*(i*(i*(i*(i*(i*(207413*i + 551054) - 169826) - 1685280) -
          1426048) + 260704) + 724320) + 161792) - 43008) + i*(i*(i*(i*(i*(i*(i*(-109264*i - 524248) - 862848) -
          302656) + 720192) + 929920) + 383232) + 5120) - 24576) + i*(i*(i*(i*(i*(i*(i*(23962*i + 157584) +
          440920) + 661760) + 561760) + 249344) + 28800) - 19456) - 6144)=0)
    : (898128 : F)=0 := by
  let U : F := (i + 4)
  let V : F := (i - 2)
  have link : U=V*c := by dsimp [U,V]; linear_combination -line
  have r0 : (i*(i*(2*i - 114) + 258) + 176)=0 := by
    have b : i^2*(i*(i*(2*i - 114) + 258) + 176)=(((i*(i*(5*i + 1) - 10) + 4))*U^2*V^0 + ((i*(i*(-34*i - 19) + 2) +
          16))*U^1*V^1 + ((i*(i*(31*i + 56) + 44) + 16))*U^0*V^2) := by dsimp only [U,V]; ring
    rw [link] at b
    apply (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 2 hi)
    rw [b]
    linear_combination V^2*e0
  have r2 : (i*(i*(i*(45*i + 126) - 2817) - 2376) - 8712)=0 := by
    have b : i^4*(i*(i*(i*(45*i + 126) - 2817) - 2376) - 8712)=(((i*(i*(i*(-15*i - 34) + 75) - 39) + 6))*U^4*V^0 +
          ((i*(i*(i*(96 - 22*i) + 162) - 207) + 48))*U^3*V^1 + ((i*(i*(i*(74*i + 237) - 240) - 306) +
          144))*U^2*V^2 + ((i*(i*(i*(80*i - 263) - 504) + 12) + 192))*U^1*V^3 + ((i*(i*(i*(-72*i - 162) + 48) +
          216) + 96))*U^0*V^4) := by dsimp only [U,V]; ring
    rw [link] at b
    apply (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 4 hi)
    rw [b]
    linear_combination V^4*e2
  have r3 : (i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(36*i + 405) + 2070) + 6048) + 7344) - 16848) - 111456) - 304128) - 532224) - 633600) - 483840) - 202752)=0 := by
    have b : i^6*(i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(36*i + 405) + 2070) + 6048) + 7344) - 16848) - 111456) - 304128) -
          532224) - 633600) - 483840) - 202752)=(((i^2*(i*(i*(i*(i*(i*(i*(i*(i*(8*i - 76) + 374) - 1369) + 3670) -
          6795) + 8540) - 7040) + 3408) - 720)))*U^8*V^0 + ((i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(16*i - 152) + 768) -
          3162) + 13703) - 42216) + 81624) - 100112) + 76464) - 34208) + 8448) - 1152))*U^7*V^1 +
          ((i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(-88*i - 4) + 1244) - 2544) + 2263) - 41307) + 191928) - 398872) +
          455856) - 294080) + 102336) - 16704))*U^6*V^2 + ((i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(104*i + 876) - 290) -
          10605) + 11027) + 49578) + 10780) - 499352) + 1099440) - 1074144) + 512640) - 103680))*U^5*V^3 +
          ((i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(-48*i - 860) - 5196) + 3709) + 53910) - 50552) - 244452) + 196340) +
          925344) - 1893104) + 1351680) - 357120))*U^4*V^4 + ((i*(i*(i*(i*(i*(i*(i*(i*(i*(i*(8*i + 144) + 3712) +
          18659) - 17627) - 159570) + 114984) + 603040) - 413664) - 1365632) + 1950720) - 737280))*U^3*V^5 +
          ((i*(i*(i*(i*(i*(i*(i*(i*(i*(112*i + 248) - 8995) - 39912) + 34856) + 284736) - 83120) - 863808) +
          190848) + 1391616) - 912384))*U^2*V^6 + ((i*(i*(i*(i*(i*(i*(i*(i*(i*(-44*i - 640) - 1632) + 11044) +
          49240) - 21984) - 280128) - 77184) + 627712) + 264192) - 626688))*U^1*V^7 +
          ((i*(i*(i*(i*(i*(i*(i*(i*(i*(4*i + 104) + 836) + 1936) - 5440) - 28608) - 8448) + 108288) + 110848) -
          122880) - 184320))*U^0*V^8) := by dsimp only [U,V]; ring
    rw [link] at b
    apply (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 6 hi)
    rw [b]
    linear_combination V^8*e3
  have r4 : (i*(i*(i*(i*(i*(i*(i*(i*(3927 - 232*i) + 30237) - 1016712) + 8402748) - 26976246) + 41191788) - 837635568) + 482098848) + 103072640)=0 := by
    have b : i^8*(i*(i*(i*(i*(i*(i*(i*(i*(3927 - 232*i) + 30237) - 1016712) + 8402748) - 26976246) + 41191788) -
          837635568) + 482098848) + 103072640)=(((i*(i*(i*(i*(i*(i*(i*(11724 - 2792*i) - 20798) + 20237) - 11676) +
          3997) - 752) + 60)))*U^9*V^0 + ((i*(i*(i*(i*(i*(i*(i*(4616*i + 15130) - 88671) + 147720) - 122016) +
          55232) - 13308) + 1412) - 24))*U^8*V^1 + ((i*(i*(i*(i*(i*(i*(i*(30421*i - 154331) + 144440) + 165000) -
          385119) + 277217) - 91890) + 12896) - 384))*U^7*V^2 + ((i*(i*(i*(i*(i*(i*(i*(90155 - 111812*i) + 504141) -
          636867) - 159849) + 586990) - 321254) + 62720) - 2688))*U^6*V^3 + ((i*(i*(i*(i*(i*(i*(i*(126101*i +
          446243) - 681363) - 850314) + 1116760) + 232992) - 582240) + 180992) - 10752))*U^5*V^4 +
          ((i*(i*(i*(i*(i*(i*(i*(16813*i - 719993) - 796672) + 1367476) + 1149678) - 1012656) - 403464) + 318080) -
          26880))*U^4*V^5 + ((i*(i*(i*(i*(i*(i*(i*(125689 - 185690*i) + 1533710) + 1148888) - 1264672) - 1256176) +
          314464) + 326144) - 43008))*U^3*V^6 + ((i*(i*(i*(i*(i*(i*(i*(207413*i + 551054) - 169826) - 1685280) -
          1426048) + 260704) + 724320) + 161792) - 43008))*U^2*V^7 + ((i*(i*(i*(i*(i*(i*(i*(-109264*i - 524248) -
          862848) - 302656) + 720192) + 929920) + 383232) + 5120) - 24576))*U^1*V^8 +
          ((i*(i*(i*(i*(i*(i*(i*(23962*i + 157584) + 440920) + 661760) + 561760) + 249344) + 28800) - 19456) -
          6144))*U^0*V^9) := by dsimp only [U,V]; ring
    rw [link] at b
    apply (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 8 hi)
    rw [b]
    linear_combination V^9*e4
  have b2 : (37583095722480 : F)=0 := by
    linear_combination (i*(i*(391170555*i + 392009274) - 27510187887) + 16654542696)*r0 + (i*(1022221774 - 17385358*i) - 3977490382)*r2
  have b3 : (110602964704500043776 : F)=0 := by
    linear_combination (i*(i*(i*(i*(i*(i*(i*(i*(i*(165383751106116*i + 1771310832377373) + 8558461381733262) +
          23231816147821392) + 21645997468538544) - 87092540383358160) - 458557544063038176) -
          1133281612135081728) - 1798804861571798784) - 1871809782869613312) -
          1065983451201667584)*r0 + (i*(528673898923058 - 9187986172562*i) - 1470841481790530)*r3
  have b4 : (1632281442722990971528498447104 : F)=0 := by
    linear_combination (i*(i*(i*(i*(i*(i*(i*(37995183101150600786219 - 2135610132645805290440*i) +
          248060788876826691548017) - 9610874013727842054025984) + 85237738266759750773767948) -
          311812618531587130919571742) + 579362568285769050966737356) - 8062203026670940611245413456) +
          11191582025369183724539639584)*r0 + (i*(1065311009314617686074 - 18410432177981080090*i) -
          3273778509427772141962)*r4
  linear_combination (1036566007974882068003392977842363323)*b2 + (-352227081837019894337758996729)*b3 + (-2)*b4

private theorem exclude11 : ∀ c i : ZMod 11, i≠0 → (c*(c*(i*(i*(5*i + 1) - 10) + 4) + i*(i*(-34*i - 19) + 2) + 16) +
      i*(i*(31*i + 56) + 44) + 16)=0 → -(((c*(i*(i - 2) + 2) + i*(2 - 3*i) + 4)) * ((c*i*(i^2 + 6) + 4*i -
      4)) * ((c*(i - 2) - i - 4))^2)=0 → (c*(c*(c*(c*(i*(i*(i*(-15*i - 34) + 75) - 39) + 6) + i*(i*(i*(96 - 22*i) +
      162) - 207) + 48) + i*(i*(i*(74*i + 237) - 240) - 306) + 144) + i*(i*(i*(80*i - 263) - 504) + 12) + 192) +
      i*(i*(i*(-72*i - 162) + 48) + 216) + 96)=0 → False := by decide +kernel

private theorem exclude13 : ∀ c i : ZMod 13, i≠0 → (c*(c*(i*(i*(5*i + 1) - 10) + 4) + i*(i*(-34*i - 19) + 2) + 16) +
      i*(i*(31*i + 56) + 44) + 16)=0 → -(((c*(i*(i - 2) + 2) + i*(2 - 3*i) + 4)) * ((c*i*(i^2 + 6) + 4*i -
      4)) * ((c*(i - 2) - i - 4))^2)=0 → (c*(c*(c*(c*(i*(i*(i*(-15*i - 34) + 75) - 39) + 6) + i*(i*(i*(96 - 22*i) +
      162) - 207) + 48) + i*(i*(i*(74*i + 237) - 240) - 306) + 144) + i*(i*(i*(80*i - 263) - 504) + 12) + 192) +
      i*(i*(i*(-72*i - 162) + 48) + 216) + 96)=0 → False := by decide +kernel

/-- The neighboring equations leave only prime degrees 2, 3 and 7.
The explicit Bézout identities above have integer coefficients, and so
apply in every characteristic. -/
theorem characteristic_bound {p : ℕ} [Fact p.Prime] (a : ZMod p → ZMod p)
    {h c : ZMod p} (one : a 0=1) (nz : ∀ y, a y≠0)
    (law : let f := fun y x => a y*(x+h*y+(1-c))+c
           ∀ x y, f y (f x (f (f y x) y))=x) : p ≤ 9 := by
  let i := a 1
  have hi : i≠0 := nz 1
  obtain ⟨e0,e1,e2,e3,e4⟩ := five_constraints a one nz law
  have cases : (c*(i*(i - 2) + 2) + i*(2 - 3*i) + 4)=0 ∨ (c*i*(i^2 + 6) + 4*i - 4)=0 ∨ (c*(i - 2) - i - 4)=0 := by
    simpa only [neg_eq_zero,mul_eq_zero,pow_two,or_self,or_assoc] using e1
  have pr := (Fact.out : p.Prime)
  have primecast (q : ℕ) (hq : q.Prime) (ne : p≠q) : (q : ZMod p)≠0 := fun z =>
    ne ((Nat.prime_dvd_prime_iff_eq pr hq).mp ((ZMod.natCast_eq_zero_iff _ _).mp z))
  have cand : p=2 ∨ p=3 ∨ p=7 ∨ p=11 ∨ p=13 := by
    by_contra! out
    have n2 : (2 : ZMod p)≠0 := primecast 2 (by decide) out.1
    have n3 : (3 : ZMod p)≠0 := primecast 3 (by decide) out.2.1
    have n7 : (7 : ZMod p)≠0 := primecast 7 (by decide) out.2.2.1
    have n11 : (11 : ZMod p)≠0 := primecast 11 (by decide) out.2.2.2.1
    have n13 : (13 : ZMod p)≠0 := primecast 13 (by decide) out.2.2.2.2
    rcases cases with l|l|l
    · have z := eliminate_1 c i hi l e0 e2 e3 e4
      rw [show (510994219008 : ZMod p) = 2^16*3^1*7^1*13^5 by norm_num1] at z
      exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 16 n2) (pow_ne_zero 1 n3)) (pow_ne_zero 1 n7)) (pow_ne_zero 5 n13)) z
    · have z := eliminate_2 c i hi l e0 e2 e3 e4
      rw [show (7650490466304 : ZMod p) = 2^14*3^4*7^8 by norm_num1] at z
      exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 14 n2) (pow_ne_zero 4 n3)) (pow_ne_zero 8 n7)) z
    · have z := eliminate_3 c i hi l e0 e2 e3 e4
      rw [show (898128 : ZMod p) = 2^4*3^6*7^1*11^1 by norm_num1] at z
      exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 n2) (pow_ne_zero 6 n3)) (pow_ne_zero 1 n7)) (pow_ne_zero 1 n11)) z
  rcases cand with rfl|rfl|rfl|rfl|rfl
  · decide
  · decide
  · decide
  · exact (exclude11 c i hi e0 e1 e2).elim
  · exact (exclude13 c i hi e0 e1 e2).elim

theorem normalized_constant {p : ℕ} [Fact p.Prime] (a : ZMod p → ZMod p)
    {h c : ZMod p} (hn : h≠0) (one : a 0=1) (nz : ∀ y, a y≠0)
    (law : let f := fun y x => a y*(x+h*y+(1-c))+c
           ∀ x y, f y (f x (f (f y x) y))=x) : ∀ y, a y=1 := by
  let b := fun y => c+a y*(h*y+(1-c))
  have rep (y x) : a y*x+b y=a y*(x+h*y+(1-c))+c := by dsimp [b]; ring
  have u : b 0=1 := by dsimp [b]; rw [one]; ring
  have eqn (x y : ZMod p) :
      a y*(a x*(a (a y*x+b y)*y+b (a y*x+b y))+b x)+b y=x := by
    simpa only [rep] using (law x y)
  exact SparseRows.normalized_translation_closes a b nz eqn hn rep one
    (u ▸ one_ne_zero) (characteristic_bound a one nz law)

end PrimitiveObstruction

namespace SingularRows
open scoped BigOperators
variable {F : Type*} [Field F] [Fintype F]

/-- Squaring the predecessor identity before permuting the summation gives
a second-moment constraint even when both first moments vanish. -/
theorem second_moment (a b : F → F) (nz : ∀ x, a x≠0)
    (law : ∀ x y, a y*(a x*(a (a y*x+b y)*y+b (a y*x+b y))+b x)+b y=x)
    (y : F) :
    (a y)^2 * (∑ x, (a x*y+b x)^2) =
      ∑ x, (a x)⁻¹^2*(x-b y-a y*b x)^2 := by
  have eqn (x:F) : a y*(a (a y*x+b y)*y+b (a y*x+b y)) =
      (a x)⁻¹*(x-b y-a y*b x) := by
    apply mul_left_cancel₀ (nz x)
    rw [←mul_assoc (a x) (a x)⁻¹,mul_inv_cancel₀ (nz x),one_mul]
    linear_combination law x y
  have bij : Function.Bijective (fun x => a y*x+b y) := by
    constructor
    · intro u v e; exact mul_left_cancel₀ (nz _) (add_right_cancel e)
    · intro v; exact ⟨(a y)⁻¹*(v-b y),by simp [nz]⟩
  have ext := Fintype.sum_bijective _ bij
    (fun x => (a y)^2 * (a (a y*x+b y)*y+b (a y*x+b y))^2)
    (fun x => (a y)^2 * (a x*y+b x)^2) (fun _ => rfl)
  rw [Finset.mul_sum,←ext]
  apply Finset.sum_congr rfl
  intro x _
  rw [←mul_pow,eqn x,mul_pow]

omit [Fintype F] in
theorem sole_zero (a b : F → F) (nz : ∀ x, a x≠0)
    (law : ∀ x y, a y*(a x*(a (a y*x+b y)*y+b (a y*x+b y))+b x)+b y=x)
    (one : a 0=1) (unit : b 0=1) {y : F} (zero : b y=0) : y= -2 := by
  have h := PrimitiveRows.affine_canonical a b nz law (x := 0) (y := y) (by simp [zero])
  have e := law 0 0
  simp only [one,unit,mul_zero,zero_add,one_mul] at h e
  linear_combination h+e

omit [Fintype F] in
theorem translation_recurrence (a b : F → F)
    (law : ∀ x y, a y*(a x*(a (a y*x+b y)*y+b (a y*x+b y))+b x)+b y=x)
    (one : a 0=1) (unit : b 0=1) (x : F) :
    a x*b (x+1)+b x=x-1 := by
  have e := law x 0
  simp only [one,unit,one_mul,mul_zero,zero_add] at e
  linear_combination e

omit [Fintype F] in
theorem slope_from_intercepts [DecidableEq F] (a b : F → F) (nz : ∀ x, a x≠0)
    (law : ∀ x y, a y*(a x*(a (a y*x+b y)*y+b (a y*x+b y))+b x)+b y=x)
    (one : a 0=1) (unit : b 0=1) :
    (fun x => if x = -3 then a (-3) else (x-1-b x)/b (x+1))=a := by
  funext x
  by_cases e : x= -3
  · simp [e]
  rw [if_neg e,div_eq_iff]
  · linear_combination -(translation_recurrence a b law one unit x)
  · intro z
    have q := sole_zero a b nz law one unit z
    exact e (by linear_combination q)

end SingularRows

open scoped BigOperators
namespace SingularRows
variable {F : Type*} [Field F] [Fintype F]

theorem conic_coefficients (a b : F → F) (nz : ∀ x, a x≠0)
    (law : ∀ x y, a y*(a x*(a (a y*x+b y)*y+b (a y*x+b y))+b x)+b y=x)
    (nonzero : (∑ x, (a x)⁻¹^2)≠0) :
    let U := (∑ x, (a x)^2)/(∑ x, (a x)⁻¹^2)
    ∃ v w r : F → F, ∀ x, (b x)^2 =
      U*(a x)^2*x^2+v (a x)*x+w (a x)+r (a x)*b x := by
  let D := ∑ x, (a x)⁻¹^2
  let S := ∑ x, (a x)^2
  let M := ∑ x, a x*b x
  let T := ∑ x, (b x)^2
  let G := fun j => ∑ x, (a x)⁻¹^2*(x-j*b x)
  let J := fun j => ∑ x, (a x)⁻¹^2*(x-j*b x)^2
  have lhs (y:F) : (∑ x, (a x*y+b x)^2) = S*y^2+2*M*y+T := by
    have E := Finset.sum_congr (s₁ := (Finset.univ : Finset F)) rfl
      (fun x _ => (show (a x*y+b x)^2=(a x)^2*y^2+(a x*b x)*(2*y)+(b x)^2 by ring))
    simp only [Finset.sum_add_distrib,← Finset.sum_mul] at E
    dsimp [S,M,T]
    linear_combination E
  have rhs (j u:F) : (∑ x, (a x)⁻¹^2*(x-u-j*b x)^2) = D*u^2-2*G j*u+J j := by
    have E := Finset.sum_congr (s₁ := (Finset.univ : Finset F)) rfl
      (fun x _ => (show (a x)⁻¹^2*(x-u-j*b x)^2 =
        (a x)⁻¹^2*u^2-((a x)⁻¹^2*(x-j*b x))*(2*u)+(a x)⁻¹^2*(x-j*b x)^2 by ring))
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul] at E
    dsimp [D,G,J]
    linear_combination E
  have dn : D≠0 := nonzero
  refine ⟨fun j => 2*j^2*M/D,fun j => (j^2*T-J j)/D,fun j => 2*G j/D,?_⟩
  intro x
  have eq := second_moment a b nz law x
  rw [lhs,rhs] at eq
  change (b x)^2 = S/D*(a x)^2*x^2+(2*(a x)^2*M/D)*x+((a x)^2*T-J (a x))/D+(2*G (a x)/D)*b x
  field_simp [dn]
  linear_combination -eq

open Polynomial in
/-- For fixed consecutive slopes, the two conics give a quartic in the label.
Its leading coefficient cannot vanish for a nonsquare moment ratio. -/
theorem pair_bound [DecidableEq F] (a b v w r : F → F) {U : F}
    (conic : ∀ x, (b x)^2=U*(a x)^2*x^2+v (a x)*x+w (a x)+r (a x)*b x)
    (rec : ∀ x, a x*b (x+1)+b x=x-1) (nz : ∀ x, a x≠0)
    (odd : (2:F)≠0) (nonsquare : ∀ t:F, t^2≠U) (j k : F) :
    (Finset.univ.filter (fun x => a x=j ∧ a (x+1)=k)).card ≤ 4 := by
  classical
  by_cases live : ∃ x, a x=j
  swap
  · have empty : Finset.univ.filter (fun x => a x=j ∧ a (x+1)=k)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact live ⟨x,(Finset.mem_filter.mp hx).2.1⟩
    simp [empty]
  obtain ⟨z,hz⟩ := live
  have jn : j≠0 := hz ▸ nz z
  let A := 1+U*j^2-U*j^2*k^2
  let B := -2+v j-2*U*j^2*k^2-j^2*v k-j*r k
  let C₀ := 1+w j-U*j^2*k^2-j^2*v k-j^2*w k+j*r k
  let D := -2-r j-j*r k
  let L : F[X] := C 2*X+C D
  let Q : F[X] := C A*X^2+C B*X+C C₀
  let P : F[X] := Q^2-C (r j)*Q*L-(C (U*j^2)*X^2+C (v j)*X+C (w j))*L^2
  have lead : P.coeff 4 = A^2-U*j^2*2^2 := by
    dsimp only [P,Q,L]
    compute_degree!
  have notzero : P≠0 := by
    intro h
    rw [h,Polynomial.coeff_zero] at lead
    have eq : (A/(2*j))^2=U := by field_simp [odd,jn]; linear_combination -lead
    exact nonsquare _ eq
  have lim : P.natDegree ≤ 4 := by dsimp only [P,Q,L]; compute_degree!
  apply (Polynomial.card_le_degree_of_subset_roots (p := P) _).trans lim
  intro x hx
  obtain ⟨ax,az⟩ := (Finset.mem_filter.mp hx).2
  apply (Polynomial.mem_roots notzero).mpr
  change P.eval x=0
  simp only [P,Q,L,eval_pow,eval_sub,eval_add,eval_mul,eval_C,eval_X]
  have ca := conic x
  have cb := conic (x+1)
  have rel := rec x
  rw [ax] at ca rel
  rw [az] at cb
  have line : (2*x+D)*b x = A*x^2+B*x+C₀ := by
    dsimp [A,B,C₀,D]
    linear_combination ca - j^2*cb + (j*b (x+1)+x-1-b x-j*r k)*rel
  rw [←line]
  linear_combination (2*x+D)^2*ca

theorem quartic_bound [DecidableEq F] (a b : F → F) (nz : ∀ x, a x≠0)
    (law : ∀ x y, a y*(a x*(a (a y*x+b y)*y+b (a y*x+b y))+b x)+b y=x)
    (one : a 0=1) (unit : b 0=1) (odd : (2:F)≠0)
    (dn : (∑ x, (a x)⁻¹^2)≠0)
    (ns : ∀ t:F, t^2 ≠ (∑ x, (a x)^2)/(∑ x, (a x)⁻¹^2)) :
    Fintype.card F ≤ 4*(Finset.univ.image a).card^2 := by
  classical
  obtain ⟨v,w,r,conic⟩ := conic_coefficients a b nz law dn
  let f := fun x:F => (a x,a (x+1))
  let S := Finset.univ.image a
  let T := Finset.univ.image f
  have sub : T ⊆ S ×ˢ S := by
    intro t ht
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩,
      Finset.mem_image.mpr ⟨x+1,Finset.mem_univ _,rfl⟩⟩
  have cap : T.card ≤ S.card^2 := by simpa only [Finset.card_product,pow_two] using Finset.card_le_card sub
  have count := Finset.card_eq_sum_card_image f (Finset.univ : Finset F)
  have lim : (∑ t ∈ T,(Finset.univ.filter (fun x => f x=t)).card) ≤ ∑ _t ∈ T,4 := by
    apply Finset.sum_le_sum
    rintro ⟨j,k⟩ _
    simpa only [f,Prod.mk.injEq] using pair_bound a b v w r conic
      (translation_recurrence a b law one unit) nz odd ns j k
  change Fintype.card F ≤ 4*S.card^2
  change Finset.univ.card=∑ t ∈ T,(Finset.univ.filter (fun x => f x=t)).card at count
  simp only [Finset.card_univ] at count
  simp at lim
  omega
end SingularRows

open Polynomial
namespace SingularRows
variable {F : Type*} [Field F] [Fintype F]

/-- When three times the degree of the intercept interpolant is less than
the field size, the cleared row equation holds as a polynomial identity.
Its top coefficient forces every slope to be a root of unity. -/
theorem interpolant_slopes (a b : F → F) (nz : ∀ x, a x ≠ 0)
    (law : ∀ x y, a y*(a x*(a (a y*x+b y)*y+b (a y*x+b y))+b x)+b y=x)
    (one : a 0=1) (unit : b 0=1) (B : F[X]) (rep : ∀ x, B.eval x=b x)
    (nonlinear : 2 ≤ B.natDegree) (low : 3*B.natDegree < Fintype.card F)
    (y : F) : (a y)^B.natDegree=1 := by
  let n := B.natDegree
  let Z : F[X] := C (a y)*X+C (b y)
  let D := B.comp (X+1)
  let N := X-1-B
  have zdeg : Z.natDegree=1 := by dsimp [Z]; compute_degree! <;> exact nz y
  have zlead : Z.leadingCoeff=a y := by
    rw [←coeff_natDegree,zdeg]; dsimp [Z]; simp
  have odeg : (X-1 : F[X]).natDegree≤1 := by compute_degree!
  have odeg' : (X+1 : F[X]).natDegree=1 := by compute_degree!
  have ndeg : N.natDegree ≤ n := (natDegree_sub_le _ _).trans
    (max_le (by dsimp [n]; omega) le_rfl)
  have ddeg : D.natDegree=n := by dsimp only [D]; rw [natDegree_comp,odeg',mul_one]
  have bzdeg : (B.comp Z).natDegree=n := by rw [natDegree_comp,zdeg,mul_one]
  have dzdeg : (D.comp Z).natDegree=n := by rw [natDegree_comp,zdeg,mul_one,ddeg]
  have nzdeg : (N.comp Z).natDegree≤n := by rw [natDegree_comp,zdeg,mul_one]; exact ndeg
  let R := C (a y)*N*(B.comp Z)+C (a y)*B*D
  let E := R*(D.comp Z) - ((X-C (b y))*D*(D.comp Z)-C (a y*y)*N*(N.comp Z))
  have cr (x : F) : a x*D.eval x=N.eval x := by
    simp only [D,N,eval_comp,eval_add,eval_X,eval_one,eval_sub,rep]
    linear_combination translation_recurrence a b law one unit x
  have er (x : F) : E.eval x=0 := by
    let z := a y*x+b y
    have rz := cr z
    have rx := cr x
    simp only [E,R,eval_sub,eval_mul,eval_add,eval_C,eval_X,eval_comp,Z,rep]
    change (a y*N.eval x*b z+a y*b x*D.eval x)*(D.eval z) -
        ((x-b y)*D.eval x*D.eval z-(a y*y) * N.eval x*N.eval z)=0
    rw [←rx,←rz]
    linear_combination D.eval x*D.eval z*(law x y)
  have dm {p q : F[X]} {u v : ℕ} (du : p.natDegree ≤ u) (dv : q.natDegree ≤ v) :
      (p*q).natDegree≤u+v := natDegree_mul_le.trans (Nat.add_le_add du dv)
  have ds {p q : F[X]} {u :ℕ} (du : p.natDegree≤u) (dv : q.natDegree≤u) :
      (p-q).natDegree≤u := (natDegree_sub_le _ _).trans (max_le du dv)
  have dl (j : F) (p : F[X]) : (C j*p).natDegree ≤ p.natDegree := by
    by_cases j0 : j=0
    · simp [j0]
    · rw [natDegree_C_mul j0]
  have rdeg : R.natDegree≤n+n := (natDegree_add_le _ _).trans (max_le
    (dm ((dl _ _).trans ndeg) bzdeg.le) (dm (dl _ _) ddeg.le))
  have lf : (X-C (b y) : F[X]).natDegree ≤ 1 := by compute_degree!
  have ed2 := dm (dm lf ddeg.le) dzdeg.le
  have ed3 := dm ((dl (a y*y) N).trans ndeg) nzdeg
  have strict : ((X-C (b y))*D*(D.comp Z)-C (a y*y)*N*(N.comp Z)).natDegree < n+n+n := by
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    have h : 2≤n := nonlinear
    omega
  have e0 : E=0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero E Function.injective_id er <|
    (ds (dm rdeg dzdeg.le) strict.le).trans_lt (by change n+n+n<Fintype.card F; omega)
  have highest := congrArg (fun t : F[X] => t.coeff (n+n+n)) e0
  change E.coeff (n+n+n)=0 at highest
  dsimp only [E] at highest
  rw [coeff_sub,coeff_eq_zero_of_natDegree_lt strict,sub_zero,
    coeff_mul_add_eq_of_natDegree_le rdeg dzdeg.le] at highest
  have lc : B.leadingCoeff≠0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (n := 0) (by omega))
  have nc : N.coeff n= -B.leadingCoeff := by
    dsimp only [N]
    rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (show (X-1:F[X]).natDegree<n by
      have nn : 2≤n := nonlinear; omega),zero_sub,coeff_natDegree]
  have dlc : D.leadingCoeff=B.leadingCoeff := by
    dsimp only [D]
    rw [leadingCoeff_comp (by rw [odeg']; decide)]
    have s : (X+1 : F[X]).leadingCoeff=1 := by simpa only [map_one] using leadingCoeff_X_add_C (1 : F)
    rw [s,one_pow,mul_one]
  have dc : D.coeff n=B.leadingCoeff := (ddeg ▸ D.coeff_natDegree).trans dlc
  have bzc : (B.comp Z).coeff n=B.leadingCoeff*(a y)^n := by
    calc _ = (B.comp Z).leadingCoeff := bzdeg ▸ (B.comp Z).coeff_natDegree
         _ = _ := by rw [leadingCoeff_comp (by rw [zdeg]; decide),zlead]
  have dzc : (D.comp Z).coeff n=B.leadingCoeff*(a y)^n := by
    calc _ = (D.comp Z).leadingCoeff := dzdeg ▸ (D.comp Z).coeff_natDegree
         _ = _ := by rw [leadingCoeff_comp (by rw [zdeg]; decide),zlead,ddeg,dlc]
  rw [dzc] at highest
  have rc := (mul_eq_zero.mp highest).resolve_right (mul_ne_zero lc (pow_ne_zero _ (nz y)))
  dsimp only [R] at rc
  rw [coeff_add,coeff_mul_add_eq_of_natDegree_le ((dl _ _).trans ndeg) bzdeg.le,
    coeff_mul_add_eq_of_natDegree_le (dl _ _) ddeg.le,coeff_C_mul,coeff_C_mul,nc,bzc,dc,coeff_natDegree] at rc
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (mul_ne_zero (nz y) (pow_ne_zero 2 lc))
  linear_combination -rc
/-- A slope class larger than the interpolant degree would make the slope
constant away from the single possible zero of the next intercept. -/
theorem fiber_degree [DecidableEq F] (a b : F → F) (nz : ∀ x, a x≠0)
    (law : ∀ x y, a y*(a x*(a (a y*x+b y)*y+b (a y*x+b y))+b x)+b y=x)
    (one : a 0=1) (unit : b 0=1) (dense : 3 ≤ (Finset.univ.image a).card)
    (B : F[X]) (rep : ∀ x, B.eval x=b x) :
    Fintype.card F ≤ (Finset.univ.image a).card * max 1 B.natDegree := by
  classical
  let n := max 1 B.natDegree
  let S := Finset.univ.image a
  have cap (j : F) : (Finset.univ.filter (fun x : F => a x=j)).card ≤ n := by
    let P := X-1-B-C j*(B.comp (X+1))
    have dx : (X-1:F[X]).natDegree≤n := (by compute_degree! : (X-1:F[X]).natDegree≤1).trans (le_max_left _ _)
    have db : B.natDegree≤n := le_max_right _ _
    have dc : (C j*(B.comp (X+1))).natDegree≤n := by
      by_cases e : j=0
      · simp [e]
      rw [natDegree_C_mul e,natDegree_comp,show (X+1:F[X]).natDegree=1 by compute_degree!,mul_one]
      exact db
    have deg : P.natDegree≤n := (natDegree_sub_le _ _).trans
      (max_le ((natDegree_sub_le _ _).trans (max_le dx db)) dc)
    have eval (x : F) : P.eval x = (a x-j)*b (x+1) := by
      simp only [P,eval_sub,eval_X,eval_one,eval_mul,eval_C,eval_comp,eval_add,rep]
      linear_combination -(translation_recurrence a b law one unit x)
    have non : P≠0 := by
      intro z
      have sub : S ⊆ ({j,a (-3)} : Finset F) := by
        intro k hk
        obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hk
        simp only [Finset.mem_insert,Finset.mem_singleton]
        have ex := eval x
        rw [z,eval_zero] at ex
        rcases mul_eq_zero.mp ex.symm with eq|zero
        · exact Or.inl (sub_eq_zero.mp eq)
        · have e := sole_zero a b nz law one unit zero
          exact Or.inr (congrArg a (show x= -3 by linear_combination e))
      have size := Finset.card_le_card sub
      have two := Finset.card_insert_le j ({a (-3)} : Finset F)
      simp only [Finset.card_singleton] at two
      have big : 3 ≤ S.card := dense
      omega
    apply (Polynomial.card_le_degree_of_subset_roots (p := P) _).trans deg
    intro x hx
    apply (Polynomial.mem_roots non).mpr
    change P.eval x=0
    rw [eval,(Finset.mem_filter.mp hx).2,sub_self,zero_mul]
  have total := Finset.card_eq_sum_card_image a (Finset.univ : Finset F)
  have lim : (∑ j ∈ S,(Finset.univ.filter (fun x => a x=j)).card) ≤ ∑ _j ∈ S,n :=
    Finset.sum_le_sum fun j _ => cap j
  change Fintype.card F ≤ S.card*n
  simpa only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,←total,Finset.card_univ,S] using lim

end SingularRows

open scoped BigOperators
namespace PrimitiveElementary

theorem elementary_exponent (G : Type*) [CommGroup G] [Finite G] [Nontrivial G]
    (cs : ∀ T : Subgroup G, T.Characteristic → T=⊥ ∨ T=⊤) :
    ∃ p : ℕ, p.Prime ∧ ∀ g:G, g^p=1 := by
  let p := (Nat.card G).minFac
  have hp : p.Prime := Nat.minFac_prime (fun eq => (not_subsingleton G) (Nat.card_eq_one_iff_unique.mp eq).1)
  have fact : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card' (G := G) p (Nat.minFac_dvd _)
  let T := (powMonoidHom p : G →* G).ker
  have ch : T.Characteristic := by
    apply Subgroup.characteristic_iff_le_map.mpr
    intro e t ht
    refine ⟨e.symm t,?_,e.apply_symm_apply _⟩
    change (e.symm t)^p=1
    change t^p=1 at ht
    rw [←map_pow,ht,map_one]
  have tu : u∈T := by change u^p=1; rw [←hu,pow_orderOf_eq_one]
  have bot : T ≠ ⊥ := by
    intro eq
    have one : u=1 := Subgroup.mem_bot.mp (eq ▸ tu)
    rw [one,orderOf_one] at hu
    exact hp.ne_one hu.symm
  have top := (cs T ch).resolve_left bot
  exact ⟨p,hp,fun g => (show g∈T from top.symm ▸ Subgroup.mem_top _)⟩

theorem vector_moment {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] [Fintype V] (F : V→Equiv.Perm V) (A : V→(V ≃ₗ[ZMod p] V))
    (b : V→V) (rep : ∀ y x, F y x=A y x+b y)
    (law : ∀ x y, F y (F x (F (F y x) y))=x) (y : V) :
    (∑ x, A x y)+(∑ x, b x) = ∑ x, (A x).symm ((A y).symm (x-b y)-b x) := by
  have pred (x : V) : A (F y x) y+b (F y x) = (A x).symm ((A y).symm (x-b y)-b x) := by
    apply (A x).injective
    rw [LinearEquiv.apply_symm_apply,eq_sub_iff_add_eq]
    apply (A y).injective
    rw [LinearEquiv.apply_symm_apply,eq_sub_iff_add_eq]
    simpa only [rep] using law x y
  rw [←Finset.sum_add_distrib]
  have shift := Fintype.sum_bijective (F y) (F y).bijective
    (fun x => A (F y x) y+b (F y x)) (fun x => A x y+b x) (fun _ => rfl)
  rw [←shift]
  exact Finset.sum_congr rfl fun x _ => pred x

end PrimitiveElementary

namespace PrimitiveRows
theorem prime_dihedral {p : ℕ} [Fact p.Prime] (a b : ZMod p → ZMod p)
    (sign : ∀ y, a y=1 ∨ a y= -1)
    (law : ∀ x y, a y*(a x*(a (a y*x+b y)*y+b (a y*x+b y))+b x)+b y=x)
    (x : ZMod p) : let f := fun y t => a y*t+b y; f (f (f x x) x) x=x := by
  classical
  have nz (y) : a y ≠ 0 := by rcases sign y with e|e <;> simp [e]
  have sub : Finset.univ.image a ⊆ ({1,-1} : Finset (ZMod p)) := by
    intro z hz
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hz
    simpa only [Finset.mem_insert,Finset.mem_singleton] using sign y
  have cap := Finset.card_le_card sub
  have two := Finset.card_insert_le (1 : ZMod p) ({-1} : Finset (ZMod p))
  simp only [Finset.card_singleton] at two
  obtain ⟨y,hy⟩ := SparseRows.prime_three_fixer a b nz law (by omega) x
  exact (congrArg (fun t => a t*x+b t) (affine_canonical a b nz law hy).symm).trans hy
end PrimitiveRows

namespace PrimitiveLine

/-- Transfer affine rows on any prime-order group to its additive prime line. -/
theorem prime_group_fixer (G : Type) [Group G] [Finite G] (pr : (Nat.card G).Prime)
    (F : G → Equiv.Perm G) (A : G → MulAut G) (b : G → G)
    (rep : ∀ y x, F y x=A y x*b y)
    (law : ∀ x y, F y (F x (F (F y x) y))=x)
    (line : ∀ (p : ℕ) [Fact p.Prime] (s d : ZMod p → ZMod p), (∀ y, s y ≠ 0) →
        (∀ x y, s y*(s x*(s (s y*x+d y)*y+d (s y*x+d y))+d x)+d y=x) →
        ∃ y, d y=0) : ∃ y, b y=1 := by
  classical
  let p := Nat.card G
  have : Fact p.Prime := ⟨pr⟩
  have cyc : IsCyclic G := isCyclic_of_prime_card (p := p) rfl
  let C : ZMod p ≃+ Additive G := zmodAddCyclicAddEquiv (isAddCyclic_additive_iff.2 cyc)
  let e : ZMod p ≃ G := C.toEquiv.trans Additive.toMul
  let Q := fun y => (C.trans (A (e y)).toAdditive).trans C.symm
  let s := fun y => Q y 1
  let d := fun y => e.symm (b (e y))
  have add (u v : ZMod p) : e (u+v)=e u * e v := C.map_add u v
  have scalar (y x : ZMod p) : Q y x = s y*x := by
    obtain ⟨n,rfl⟩ := ZMod.natCast_zmod_surjective x
    calc Q y (n : ZMod p) = Q y (n • (1:ZMod p)) := by simp
         _ = n • Q y 1 := map_nsmul (Q y) _ _
         _ = s y*(n:ZMod p) := by simp [s,nsmul_eq_mul,mul_comm]
  have nz (y) : s y ≠ 0 := by
    intro z
    exact one_ne_zero ((Q y).injective (z.trans (map_zero (Q y)).symm))
  have co (y x : ZMod p) : e (s y*x+d y)=F (e y) (e x) := by
    have cq : e (Q y x) = A (e y) (e x) := by
      change (C (C.symm (Additive.ofMul (A (e y) (e x))))).toMul = _
      rw [C.apply_symm_apply]
      rfl
    rw [← scalar y x,add,cq,rep]
    simp [d]
  have eqn (x y : ZMod p) : s y*(s x*(s (s y*x+d y)*y+d (s y*x+d y))+d x)+d y=x := by
    apply e.injective
    simpa only [co] using law (e x) (e y)
  obtain ⟨y,hy⟩ := line p s d nz eqn
  refine ⟨e y,?_⟩
  calc b (e y) = e (d y) := (e.apply_symm_apply _).symm
       _ = e 0 := congrArg e hy
       _ = 1 := C.map_zero

end PrimitiveLine

open scoped Pointwise
namespace PrimitiveStructure

variable {K X : Type*} [Group K] [MulAction K X]

theorem minimal_normal [Finite K] [Nontrivial K] :
    ∃ N : Subgroup K, N ≠ ⊥ ∧ N.Normal ∧
      ∀ T : Subgroup N, T.Characteristic → T = ⊥ ∨ T = ⊤ := by
  classical
  let T : Set (Subgroup K) := {N | N ≠ ⊥ ∧ N.Normal}
  let _ : Finite (Subgroup K) := Finite.of_injective (fun H : Subgroup K => (H : Set K)) SetLike.coe_injective
  obtain ⟨N,hm⟩ := (Set.toFinite T).exists_minimal (show T.Nonempty from ⟨⊤,top_ne_bot,inferInstance⟩)
  change Minimal (fun N : Subgroup K => N ≠ ⊥ ∧ N.Normal) N at hm
  have := hm.1.2
  refine ⟨N,hm.1.1,hm.1.2,?_⟩
  intro T hT
  let _ := hT
  by_cases t : T = ⊥
  · exact Or.inl t
  right
  have inj := Subgroup.map_injective N.subtype_injective
  have ne : T.map N.subtype ≠ ⊥ := fun eq => t (inj (eq.trans (Subgroup.map_bot _).symm))
  have eq := hm.eq_of_le ⟨ne,inferInstance⟩ (Subgroup.map_subtype_le T)
  exact inj (eq.trans (by rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]))

theorem normal_transitive [FaithfulSMul K X] [MulAction.IsPreprimitive K X]
    (N : Subgroup K) [N.Normal] (n : N ≠ ⊥) :
    MulAction.IsPretransitive N X := by
  apply MulAction.IsQuasiPreprimitive.isPretransitive_of_normal (G := K)
  intro e
  apply n
  apply le_antisymm _ bot_le
  intro g hg
  have h : ∀ x : X, g • x = (1:K) • x := by
    intro x
    have hx : x ∈ MulAction.fixedPoints N X := e.symm ▸ Set.mem_univ _
    simpa using (MulAction.mem_fixedPoints.mp hx ⟨g,hg⟩)
  exact Subgroup.mem_bot.mpr (eq_of_smul_eq_smul h)

theorem stab_transport (N : Subgroup K) [N.Normal] (g : K) (x : X) :
    (MulAction.stabilizer N x).map (MulAut.conjNormal g).toMonoidHom =
      MulAction.stabilizer N (g • x) := by
  ext t
  constructor
  · rintro ⟨s,hs,rfl⟩
    change ((g * (s:K) * g⁻¹) • (g • x)) = g • x
    simp only [mul_smul, inv_smul_smul, show (s:K) • x = x from hs]
  · intro ht
    let s : N := (MulAut.conjNormal g).symm t
    refine ⟨s,?_,(MulAut.conjNormal g).apply_symm_apply t⟩
    change ((↑((MulAut.conjNormal (H := N) g).symm t) : K) • x) = x
    rw [MulAut.conjNormal_symm_apply]
    simp only [mul_smul, show (t:K) • (g • x) = g • x from ht, inv_smul_smul]

theorem stabilizer_map_injective [MulAction.IsPreprimitive K X] [FaithfulSMul K X]
    (N : Subgroup K) [N.Normal] (o : X) (nonregular : MulAction.stabilizer N o ≠ ⊥) :
    Function.Injective (MulAction.stabilizer N : X → Subgroup N) := by
  classical
  let f : X → Subgroup N := MulAction.stabilizer N
  let B (x : X) : Set X := {u | f u = f x}
  have transport (g : K) (x : X) : g • B x = B (g • x) := by
    ext u
    constructor
    · rintro ⟨v,hv,rfl⟩
      change f (g • v) = f (g • x)
      simpa only [f,← stab_transport N] using
        congrArg (Subgroup.map (MulAut.conjNormal g).toMonoidHom) hv
    · intro hu
      refine ⟨g⁻¹ • u,?_,smul_inv_smul g u⟩
      change f (g⁻¹ • u) = f x
      change f u = f (g • x) at hu
      have h := congrArg (Subgroup.map (MulAut.conjNormal g⁻¹).toMonoidHom) hu
      simpa only [f,stab_transport,inv_smul_smul] using h
  have block (x : X) : MulAction.IsBlock K (B x) := by
    apply MulAction.isBlock_iff_smul_eq_smul_of_nonempty.mpr
    intro g h inter
    rw [transport,transport] at inter ⊢
    obtain ⟨u,hu,hv⟩ := inter
    change f u = f (g • x) at hu
    change f u = f (h • x) at hv
    exact Set.ext fun v => show f v = f (g • x) ↔ f v = f (h • x) from by rw [← hu,← hv]
  intro x y h
  rcases (block x).subsingleton_or_eq_univ with small | all
  · exact small (show x ∈ B x from rfl) (show y ∈ B x from h.symm)
  · exfalso
    have const (v : X) : f v = f x := show v ∈ B x from all.symm ▸ Set.mem_univ _
    apply nonregular
    apply le_antisymm _ bot_le
    intro n hn
    have he : ∀ v:X, (n:K) • v = (1:K) • v := by
      intro v
      have hv : n ∈ f v := (const v).symm ▸ (const o ▸ hn)
      rw [one_smul]
      exact MulAction.mem_stabilizer_iff.mp hv
    exact Subgroup.mem_bot.mpr (Subtype.ext (eq_of_smul_eq_smul he))

/-- A regular normal subgroup gives group coordinates for the rows. -/
theorem regularEquiv (N : Subgroup K) [MulAction.IsPretransitive N X]
    (o : X) (free : MulAction.stabilizer N o = ⊥) : ∃ e : N ≃ X, ∀ n:N, e n=n • o :=
  ⟨Equiv.ofBijective (fun n : N => n • o) ⟨by
    intro n m h
    change n • o = m • o at h
    have hm : n⁻¹ * m ∈ MulAction.stabilizer N o := by
      rw [MulAction.mem_stabilizer_iff,mul_smul,← h,inv_smul_smul]
    rw [free, Subgroup.mem_bot] at hm
    exact (inv_mul_eq_one.mp hm), fun x => MulAction.exists_smul_eq N o x⟩,fun _ => rfl⟩

theorem regular_row (N : Subgroup K) [N.Normal]
    (o : X) (e : N ≃ X) (he : ∀ n:N, e n=n • o) (g : K) (t : N) :
    e (MulAut.conjNormal g t * e.symm (g • o)) = g • e t := by
  have back : (e.symm (g • o) : N) • o = g • o := (he _).symm.trans (e.apply_symm_apply _)
  rw [he,he,mul_smul,back]
  change (g * (t:K) * g⁻¹) • (g • o) = _
  simp only [mul_smul,inv_smul_smul]
  rfl

theorem stab_inner (N : Subgroup K) [N.Normal] (t : N) (o : X) :
    (MulAction.stabilizer N o).map (MulAut.conj t).toMonoidHom =
      MulAction.stabilizer N (t • o) := by
  have e := stab_transport N (t:K) o
  rw [MulAut.conjNormal_val] at e
  exact e

theorem classEquiv [MulAction.IsPreprimitive K X] [FaithfulSMul K X]
    (N : Subgroup K) [N.Normal] [MulAction.IsPretransitive N X]
    (o : X) (nonregular : MulAction.stabilizer N o ≠ ⊥) :
    ∃ ce : X ≃ {S : Subgroup N // ∃ g : N, (MulAction.stabilizer N o).map (MulAut.conj g).toMonoidHom = S},
      ∀ x, (ce x).val = MulAction.stabilizer N x :=
  ⟨Equiv.ofBijective (fun x => ⟨MulAction.stabilizer N x,by
    obtain ⟨t,ht⟩ := MulAction.exists_smul_eq N o x
    exact ⟨t,(stab_inner N t o).trans (congrArg _ ht)⟩⟩)
    ⟨fun _ _ h => stabilizer_map_injective N o nonregular (congrArg Subtype.val h),by
      rintro ⟨_,t,rfl⟩
      exact ⟨t • o,Subtype.ext (stab_inner N t o).symm⟩⟩,fun _ => rfl⟩

theorem point_self_normalizing [MulAction.IsPreprimitive K X] [FaithfulSMul K X]
    (N : Subgroup K) [N.Normal] (o : X) (hn : MulAction.stabilizer N o ≠ ⊥) :
    Subgroup.normalizer (MulAction.stabilizer N o : Set N) = MulAction.stabilizer N o := by
  apply le_antisymm _ Subgroup.le_normalizer
  intro g hg
  rw [Subgroup.mem_normalizer_iff_map_conj_eq] at hg
  exact stabilizer_map_injective N o hn ((stab_inner N g o).symm.trans hg)

omit [MulAction K X] in
theorem inner_generated (N : Subgroup K) [N.Normal] (L : X → K)
    (gen : Subgroup.closure (Set.range L) = ⊤) (n : N) :
    MulAut.conj n ∈ Subgroup.closure (Set.range (fun x => MulAut.conjNormal (H := N) (L x))) := by
  have h : (n:K) ∈ Subgroup.closure (Set.range L) := gen.symm ▸ Subgroup.mem_top _
  rw [← MulAut.conjNormal_val (H := N) (h := n)] 
  apply Subgroup.closure_induction (p := fun g _ => MulAut.conjNormal (H := N) g ∈
    Subgroup.closure (Set.range (fun x => MulAut.conjNormal (H := N) (L x)))) _ _ _ _ h
  · rintro _ ⟨x,rfl⟩
    exact Subgroup.subset_closure ⟨x,rfl⟩
  · simp
  · intro x y _ _ hx hy
    simpa using Subgroup.mul_mem _ hx hy
  · intro x _ hx
    simpa using Subgroup.inv_mem _ hx

end PrimitiveStructure

namespace PrimitiveDihedral
open PrimitiveStructure
variable {K X : Type*} [Group K] [MulAction K X]

/-- Two-element maximal point stabilizers yield two conjugate involutions
that generate K. Their product has cyclic normal closure. -/
theorem rotation [Finite K] [Nontrivial X] [MulAction.IsPreprimitive K X]
    (o : X) (notnormal : ¬ (MulAction.stabilizer K o).Normal)
    (card : Nat.card (MulAction.stabilizer K o) = 2) :
    ∃ r : K, r ≠ 1 ∧ ∀ k : K,
      MulAut.conj k r = r ∨ MulAut.conj k r = r⁻¹ := by
  let H := MulAction.stabilizer K o
  obtain ⟨s,ns,only⟩ := (Nat.card_eq_two_iff' (1:H)).mp card
  have inv_s : s⁻¹ = s := only _ (inv_ne_one.mpr ns)
  have hsinv : (s:K)⁻¹ = s := congrArg Subtype.val inv_s
  have mem (h : K) (hh : h ∈ H) : h=1 ∨ h=(s:K) := by
    by_cases e : (⟨h,hh⟩:H) = 1
    · exact Or.inl (congrArg Subtype.val e)
    · exact Or.inr (congrArg Subtype.val (only _ e))
  have escape : ∃ k : K, MulAut.conj k (s:K) ∉ H := by
    by_contra! h
    apply notnormal
    constructor
    intro t ht k
    rcases mem t ht with e | e
    · simp [e]
    · subst t
      exact h k
  obtain ⟨k,hk⟩ := escape
  let t := MulAut.conj k (s:K)
  have tinv : t⁻¹ = t := by change (MulAut.conj k (s:K))⁻¹ = MulAut.conj k (s:K); rw [← map_inv,hsinv]
  let r := t * s
  have rout : r ∉ H := by
    intro h
    have hh := H.mul_mem h (H.inv_mem s.property)
    apply hk
    change t ∈ H
    simpa [r,mul_assoc] using hh
  have ne : r ≠ 1 := fun e => rout (e.symm ▸ H.one_mem)
  have conjs : MulAut.conj (s:K) r = r⁻¹ := by
    change (s:K) * (t * s) * (s:K)⁻¹ = (t * s)⁻¹
    rw [mul_inv_rev,hsinv,tinv]
    have ss : (s:K)*(s:K)=1 := by nth_rw 2 [← hsinv]; exact mul_inv_cancel _
    simp [mul_assoc,ss]
  let T := Subgroup.closure ({r,(s:K)} : Set K)
  have Hle : H ≤ T := by
    intro a ha
    rcases mem a ha with rfl | rfl
    · exact T.one_mem
    · exact Subgroup.subset_closure (by simp)
  have strict : H < T := lt_of_le_of_ne Hle (by
    intro ht
    apply rout
    rw [ht]
    exact Subgroup.subset_closure (by simp))
  have eq : T = ⊤ := (MulAction.IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive K o).2 T strict
  refine ⟨r,ne,fun a => ?_⟩
  have amem : a ∈ T := eq.symm ▸ Subgroup.mem_top _
  induction amem using Subgroup.closure_induction with
  | mem g h =>
    rcases h with e | e
    · subst g; left; simp [MulAut.conj_apply]
    · change g = (s:K) at e
      subst g; exact Or.inr conjs
  | one => simp
  | mul g h _ _ ihg ihh =>
    rw [map_mul (MulAut.conj : K →* MulAut K), MulAut.mul_apply]
    rcases ihh with z | z <;> rw [z]
    · exact ihg
    · rw [map_inv]
      rcases ihg with z | z <;> simp [z]
  | inv g _ ih =>
    have back (u v : K) (e : MulAut.conj g u = v) : MulAut.conj g⁻¹ v = u := by
      rw [← e, map_inv]; exact (MulAut.conj g).symm_apply_apply u
    rcases ih with z | z
    · exact Or.inl (back _ _ z)
    · exact Or.inr (back _ _ (by rw [map_inv,z, inv_inv]))

theorem signed_coordinates [Finite K] [FaithfulSMul K X] [MulAction.IsPreprimitive K X]
    (o : X) {r : K} (ne : r ≠ 1)
    (orient : ∀ k : K, MulAut.conj k r = r ∨ MulAut.conj k r = r⁻¹) :
    ∃ p : ℕ, p.Prime ∧ ∃ e : ZMod p ≃ X,
      ∀ g : K, ∃ d : ZMod p,
        (∀ x, e (x+d) = g • e x) ∨ (∀ x, e (-x+d) = g • e x) := by
  classical
  let N := Subgroup.zpowers r
  have sign (k:K) : (∀ t:N, MulAut.conj k (t:K) = t) ∨
      (∀ t:N, MulAut.conj k (t:K) = (t:K)⁻¹) := by
    rcases orient k with e | e
    · left; rintro ⟨_,j,rfl⟩; rw [map_zpow,e]
    · right; rintro ⟨_,j,rfl⟩; rw [map_zpow,e,inv_zpow]
  have nn : N ≠ ⊥ := by
    intro h
    have mem : r ∈ N := Subgroup.mem_zpowers r
    exact ne (Subgroup.mem_bot.mp (h ▸ mem))
  have normalN : N.Normal := by
    constructor
    intro t ht k
    change MulAut.conj k t ∈ N
    rcases sign k with s | s
    · rw [s ⟨t,ht⟩]; exact ht
    · rw [s ⟨t,ht⟩]; exact N.inv_mem ht
  have transN := normal_transitive (X := X) N nn
  let _ : CommGroup N := { (inferInstance : Group N) with mul_comm := fun a b => mul_comm' a b }
  have free : MulAction.stabilizer N o = ⊥ := by
    apply le_antisymm _ bot_le
    intro a ha
    have hfix : ∀ x : X, (a:K) • x = (1:K) • x := by
      intro x
      obtain ⟨t,rfl⟩ := MulAction.exists_smul_eq N o x
      rw [one_smul]
      change a • (t • o) = t • o
      rw [← mul_smul,mul_comm,mul_smul,MulAction.mem_stabilizer_iff.mp ha]
    exact Subgroup.mem_bot.mpr (Subtype.ext (eq_of_smul_eq_smul hfix))
  obtain ⟨reg,hreg⟩ := regularEquiv N o free
  have nt : Nontrivial N := N.nontrivial_iff_ne_bot.mpr nn
  have simple : IsSimpleGroup N := by
    constructor
    intro D _
    by_cases bot : D = ⊥
    · exact Or.inl bot
    right
    let M := D.map N.subtype
    have non : M ≠ ⊥ := fun eq => bot (Subgroup.map_injective N.subtype_injective (eq.trans (Subgroup.map_bot _).symm))
    have normalM : M.Normal := by
      constructor
      rintro _ ⟨t,ht,rfl⟩ k
      change MulAut.conj k (t:K) ∈ M
      rcases sign k with s | s
      · rw [s t]; exact ⟨t,ht,rfl⟩
      · rw [s t]; exact ⟨t⁻¹,D.inv_mem ht,rfl⟩
    have transM := normal_transitive (X := X) M non
    apply top_unique
    intro n _
    obtain ⟨m,hm⟩ := MulAction.exists_smul_eq M o (reg n)
    obtain ⟨t,ht,eq⟩ := m.property
    have et : reg t = reg n := by
      rw [hreg t]
      change (t:K) • o = reg n
      change (t:K) = (m:K) at eq
      rw [eq]
      exact hm
    exact reg.injective et ▸ ht
  obtain ⟨p,hp,⟨A⟩⟩ := exists_prime_addEquiv_ZMod (G := N)
  let f : N ≃ ZMod p := Additive.ofMul.trans A.toEquiv
  let e : ZMod p ≃ X := f.symm.trans reg
  refine ⟨p,hp,e,fun g => ?_⟩
  let b := reg.symm (g • o)
  refine ⟨f b,?_⟩
  have mul (t w : N) : f (t*w) = f t + f w := A.map_add _ _
  have inv (t : N) : f t⁻¹ = - f t := A.map_neg _
  have form (x : ZMod p) : e (f (MulAut.conjNormal g (f.symm x) * b)) = g • e x := by
    simpa only [e,Equiv.trans_apply,Equiv.symm_apply_apply] using
      (regular_row N o reg hreg g (f.symm x))
  rcases sign g with s | s
  · left; intro x
    have eq : MulAut.conjNormal g (f.symm x) = f.symm x := Subtype.ext (s _)
    simpa only [eq,mul,f.apply_symm_apply] using form x
  · right; intro x
    have eq : MulAut.conjNormal g (f.symm x) = (f.symm x)⁻¹ := Subtype.ext (s _)
    simpa only [eq,mul,inv,f.apply_symm_apply] using form x

/-- Transfer the signed-field calculation to the original primitive action. -/
theorem two_stabilizer_closes [Finite K] [FaithfulSMul K X] [MulAction.IsPreprimitive K X]
    [Nontrivial X] (o : X) (L : X → K) (notnormal : ¬ (MulAction.stabilizer K o).Normal)
    (card : Nat.card (MulAction.stabilizer K o) = 2)
    (law : ∀ x y : X, L y • (L x • (L (L y • x) • y)) = x)
    (x : X) : L (L (L x • x) • x) • x = x := by
  classical
  obtain ⟨r,nr,s⟩ := rotation o notnormal card
  obtain ⟨p,hp,e,uniform⟩ := signed_coordinates o nr s
  have fact : Fact p.Prime := ⟨hp⟩
  have repr (y : ZMod p) : ∃ a b : ZMod p, (a = 1 ∨ a = -1) ∧
      ∀ z, e (a*z+b) = L (e y) • e z := by
    obtain ⟨b,h | h⟩ := uniform (L (e y))
    · exact ⟨1,b,Or.inl rfl,by simpa only [one_mul] using h⟩
    · exact ⟨-1,b,Or.inr rfl,by simpa only [neg_one_mul] using h⟩
  choose a b sign act using repr
  have transported (z y : ZMod p) :
      a y * (a z * (a (a y * z + b y) * y + b (a y * z + b y)) + b z) + b y = z := by
    apply e.injective
    simpa only [act] using law (e z) (e y)
  obtain ⟨u,rfl⟩ := e.surjective x
  have result := PrimitiveRows.prime_dihedral a b sign transported u
  exact (by simpa only [act] using congrArg e result)

end PrimitiveDihedral

namespace PrimitiveFrontier
open PrimitiveStructure

theorem transport_rows {X K U : Type*} [Finite K] [Group K] [MulAction K X]
    [FaithfulSMul K X] [MulAction.IsPreprimitive K X] (e : U ≃ X) (L : X → K)
    (gen : Subgroup.closure (Set.range L) = ⊤) (o : X)
    (three : 3 ≤ Nat.card (MulAction.stabilizer K o))
    (law : ∀ x y : X, L y • (L x • (L (L y • x) • y)) = x) :
    ∃ F : U → Equiv.Perm U, (∀ u v, e (F u v) = L (e u) • e v) ∧
      MulAction.IsPreprimitive (Subgroup.closure (Set.range F)) U ∧
      3 * Nat.card U ≤ Nat.card (Subgroup.closure (Set.range F)) ∧
      ∀ u v : U, F v (F u (F (F v u) v)) = u := by
  let f : K →* Equiv.Perm U := e.symm.permCongrHom.toMonoidHom.comp (MulAction.toPermHom K X)
  let F := fun u : U => f (L (e u))
  have act (u v : U) : e (F u v) = L (e u) • e v := e.apply_symm_apply _
  have im : Set.range F = f '' Set.range L := by
    ext g
    constructor
    · rintro ⟨u,rfl⟩; exact ⟨L (e u),⟨e u,rfl⟩,rfl⟩
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩; exact ⟨e.symm x,by simp [F]⟩
  refine ⟨F,act,?_⟩
  rw [im,← MonoidHom.map_closure,gen,← MonoidHom.range_eq_map]
  let h : X →ₑ[⇑f.rangeRestrict] U := ⟨e.symm,fun k x => by
    change e.symm (k • x) = e.symm (k • e (e.symm x)); rw [e.apply_symm_apply]⟩
  refine ⟨MulAction.IsPreprimitive.of_surjective (f := h) e.symm.surjective,?_,?_⟩
  · have hi : Function.Injective f := by
      intro a b eq
      apply eq_of_smul_eq_smul (α := X)
      intro x
      have z := Equiv.congr_fun eq (e.symm x)
      change e.symm (a • e (e.symm x)) = e.symm (b • e (e.symm x)) at z
      simpa only [e.apply_symm_apply] using e.symm.injective z
    have card := Nat.card_congr (Equiv.ofBijective f.rangeRestrict
      ⟨MonoidHom.rangeRestrict_injective_iff.mpr hi,f.rangeRestrict_surjective⟩)
    rw [← card,Nat.card_congr e,← (MulAction.stabilizer K o).card_mul_index,
      MulAction.index_stabilizer_of_transitive]
    exact Nat.mul_le_mul_right _ three
  · intro u v
    apply e.injective
    simpa only [act] using law (e u) (e v)

theorem inner_coords {K X U : Type*} [Group K] (N : Subgroup K) [N.Normal] (e : U ≃ X)
    (L : X → K) (gen : Subgroup.closure (Set.range L) = ⊤) (n : N) :
    MulAut.conj n ∈ Subgroup.closure (Set.range (fun u => MulAut.conjNormal (H := N) (L (e u)))) := by
  have im : Set.range (fun u => MulAut.conjNormal (H := N) (L (e u))) =
      Set.range (fun x => MulAut.conjNormal (H := N) (L x)) := by
    ext z; constructor
    · rintro ⟨u,rfl⟩; exact ⟨e u,rfl⟩
    · rintro ⟨x,rfl⟩; exact ⟨e.symm x,by simp⟩
  rw [im]; exact inner_generated N L gen n

end PrimitiveFrontier

open scoped BigOperators
open PrimitiveStructure PrimitiveFrontier

/-- On the singular prime line only the intercept function and one exceptional
slope are unknown. The second moment remains valid when both slope sums vanish. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (b : ZMod p → ZMod p) (u : ZMod p),
    let a := fun x => if x = -3 then u else (x-1-b x)/b (x+1)
    let f := fun y x => a y*x+b y
    a 0=1 → b 0=1 → (∀ y, a y≠0) → 4 ≤ (Finset.univ.image a).card →
    (∀ y, b y=0 → y= -2) →
    (∑ y, a y)=0 → (∑ y, (a y)⁻¹)=0 →
    (∀ y, (a y)^2 * (∑ x, (a x*y+b x)^2) =
      ∑ x, (a x)⁻¹^2*(x-b y-a y*b x)^2) →
    ((∑ x, (a x)⁻¹^2)≠0 →
      (∀ t : ZMod p, t^2 ≠ (∑ x, (a x)^2)/(∑ x, (a x)⁻¹^2)) →
      p ≤ 4*(Finset.univ.image a).card^2) →
    (∀ P : Polynomial (ZMod p), (∀ x, P.eval x=b x) →
      p ≤ (Finset.univ.image a).card * max 1 P.natDegree ∧
      (2 ≤ P.natDegree → 3*P.natDegree < p → ∀ y, (a y)^P.natDegree=1)) →
    (∀ x y, f y (f x (f (f y x) y))=x) → ∀ t, ∃ y, f y t=t

/-- A finite vector space over its prime field, of dimension at least two.
The first vector moment is supplied even when the row maps do not commute. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (V : Type) [AddCommGroup V] [Module (ZMod p) V] [Fintype V] [Nontrivial V],
    ¬ (Nat.card V).Prime →
    ∀ (F : V → Equiv.Perm V) (A : V → (V ≃ₗ[ZMod p] V)) (b : V → V),
    (∀ y x, F y x=A y x+b y) → ¬ Function.Injective b →
    MulAction.IsPreprimitive (Subgroup.closure (Set.range F)) V →
    3 * Nat.card V ≤ Nat.card (Subgroup.closure (Set.range F)) →
    (∀ y, (∑ x, A x y)+(∑ x, b x) = ∑ x, (A x).symm ((A y).symm (x-b y)-b x)) →
    (∀ x y, F y (F x (F (F y x) y))=x) → ∃ y, b y=0

/-- A regular characteristically simple group. The distinguished point is 1.
A row fixes it exactly when its translation part is 1. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [Nontrivial G],
    (∀ T : Subgroup G, T.Characteristic → T = ⊥ ∨ T = ⊤) →
    ¬ (Nat.card G).Prime → commutator G = ⊤ →
    ∀ (F : G → Equiv.Perm G) (A : G → MulAut G) (b : G → G),
    (∀ y x, F y x = A y x * b y) →
    ¬ Function.Injective b →
    (∀ g : G, MulAut.conj g ∈ Subgroup.closure (Set.range A)) →
    MulAction.IsPreprimitive (Subgroup.closure (Set.range F)) G →
    3 * Nat.card G ≤ Nat.card (Subgroup.closure (Set.range F)) →
    (∀ x y, F y (F x (F (F y x) y)) = x) →
    ∃ y, b y = 1

/-- On the nonregular socle orbit, each row is an automorphism acting on
the conjugates of a proper self-normalizing subgroup. Find a row that
normalizes the distinguished subgroup. -/
def H4 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [Nontrivial G],
    (∀ T : Subgroup G, T.Characteristic → T = ⊥ ∨ T = ⊤) →
    commutator G = ⊤ →
    ∀ H : Subgroup G, H ≠ ⊥ → H ≠ ⊤ → Subgroup.normalizer (H : Set G) = H →
    let C := {S : Subgroup G // ∃ g : G, H.map (MulAut.conj g).toMonoidHom = S}
    ∀ (F : C → Equiv.Perm C) (A : C → MulAut G),
    (∀ u v, (F u v).val = v.val.map (A u).toMonoidHom) →
    (∀ g : G, MulAut.conj g ∈ Subgroup.closure (Set.range A)) →
    MulAction.IsPreprimitive (Subgroup.closure (Set.range F)) C →
    3 * Nat.card C ≤ Nat.card (Subgroup.closure (Set.range F)) →
    (∀ x y, F y (F x (F (F y x) y)) = x) →
    ∃ y, H.map (A y).toMonoidHom = H

theorem vector_case (vec : H2) (G : Type) [Group G] [Finite G] [Nontrivial G]
    (cs : ∀ T : Subgroup G, T.Characteristic → T=⊥ ∨ T=⊤)
    (ab : commutator G=⊥) (composite : ¬ (Nat.card G).Prime)
    (F : G → Equiv.Perm G) (A : G → MulAut G) (b : G → G)
    (rep : ∀ y x, F y x=A y x*b y) (unique : ¬ Function.Injective b)
    (pr : MulAction.IsPreprimitive (Subgroup.closure (Set.range F)) G)
    (size : 3*Nat.card G ≤ Nat.card (Subgroup.closure (Set.range F)))
    (law : ∀ x y, F y (F x (F (F y x) y))=x) : ∃ y, b y=1 := by
  classical
  have cm : IsMulCommutative G := Subgroup.center_eq_top_iff.mp
    ((commutator_eq_bot_iff_center_eq_top G).mp ab)
  let _ : CommGroup G := { (inferInstance : Group G) with mul_comm := fun a b => mul_comm' a b }
  obtain ⟨p,hp,ex⟩ := PrimitiveElementary.elementary_exponent G cs
  have hp' : Fact p.Prime := ⟨hp⟩
  let V := Additive G
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Module (ZMod p) V := AddCommGroup.zmodModule (fun u => congrArg Additive.ofMul (ex u.toMul))
  let B := fun u : V => (A u.toMul).toAdditive
  let L := fun u : V => (show V ≃ₗ[ZMod p] V from { B u with map_smul' := ZMod.map_smul (B u) })
  let f : V→Equiv.Perm V := F
  let t : V→V := b
  have eqn (y x : V) : f y x=(L y).toFun x+t y := rep y x
  exact vec p V composite f L t eqn unique pr size (PrimitiveElementary.vector_moment f L t eqn law) law

theorem perfect_of_self_normalizing (G : Type*) [Group G]
    (cs : ∀ T : Subgroup G, T.Characteristic → T=⊥ ∨ T=⊤)
    (H : Subgroup G) (proper : H≠⊤) (normalizer : Subgroup.normalizer (H : Set G)=H) :
    commutator G=⊤ := by
  apply (cs (commutator G) inferInstance).resolve_left
  intro ab
  have cm : IsMulCommutative G := Subgroup.center_eq_top_iff.mp
    ((commutator_eq_bot_iff_center_eq_top G).mp ab)
  let _ : CommGroup G := { (inferInstance : Group G) with mul_comm := fun a b => mul_comm' a b }
  exact proper (normalizer.symm.trans (CommGroup.normalizer_eq_top _))

theorem line_fixer (singular : H1) (p : ℕ) [Fact p.Prime]
    (a b : ZMod p → ZMod p) (nz : ∀ y, a y ≠ 0)
    (law : ∀ x y, a y*(a x*(a (a y*x+b y)*y+b (a y*x+b y))+b x)+b y=x) : ∃ y, b y=0 := by
  classical
  by_contra miss
  have bad : ∃ u, a u=1 ∧ b u≠0 := by
    by_contra! no
    have each (y : ZMod p) : ∃ t, a y*t+b y=t := by
      by_cases e : a y=1
      · exact ⟨0,by simp [no y e]⟩
      · refine ⟨b y/(1-a y),?_⟩
        field_simp [sub_ne_zero.mpr (Ne.symm e)]
        ring
    choose t ht using each
    have hi : Function.Injective t := by
      intro u v e
      have hh := ht v
      rw [←e] at hh
      exact (PrimitiveRows.affine_canonical a b nz law (ht u)).trans
        (PrimitiveRows.affine_canonical a b nz law hh).symm
    obtain ⟨y,hy⟩ := Finite.injective_iff_surjective.mp hi 0
    exact miss ⟨y,by simpa [hy] using ht y⟩
  obtain ⟨u,sl,mv⟩ := bad
  let f := fun x : ZMod p => u+b u*x
  let s := fun y => a (f y)
  let d := fun y => (a (f y)*u+b (f y)-u)/b u
  have sz (y) : s y ≠ 0 := nz _
  have one : s 0=1 := by simpa [s,f] using sl
  have unit : d 0=1 := by simp [d,f,sl,mv]
  have co (y x : ZMod p) : f (s y*x+d y)=a (f y)*(f x)+b (f y) := by
    dsimp [s,d,f]
    field_simp [mv]
    ring
  have inj : Function.Injective f := fun _ _ e => mul_left_cancel₀ mv (add_left_cancel e)
  have eqn (x y) : s y*(s x*(s (s y*x+d y)*y+d (s y*x+d y))+d x)+d y=x := by
    apply inj
    simpa only [co] using law (f x) (f y)
  let t := -u/b u
  have ft : f t=0 := by dsimp [t,f]; field_simp; ring
  have none (y) (hy : s y*t+d y=t) : False := by
    have e := co y t
    rw [hy,ft,mul_zero,zero_add] at e
    exact miss ⟨f y,e.symm⟩
  have dense : 4 ≤ (Finset.univ.image s).card := by
    by_contra! small
    obtain ⟨y,hy⟩ := SparseRows.prime_three_fixer s d sz eqn (by omega) t
    exact none y hy
  by_cases z : (∑ y, s y)=0
  · let a' := fun x => if x = -3 then s (-3) else (x-1-d x)/d (x+1)
    have same : a'=s := SingularRows.slope_from_intercepts s d sz eqn one unit
    have reduced := singular p d (s (-3))
    change a' 0=1 → d 0=1 → (∀ y, a' y≠0) → 4 ≤ (Finset.univ.image a').card →
      (∀ y, d y=0 → y= -2) → (∑ y, a' y)=0 → (∑ y, (a' y)⁻¹)=0 →
      (∀ y, (a' y)^2 * (∑ x, (a' x*y+d x)^2) =
        ∑ x, (a' x)⁻¹^2*(x-d y-a' y*d x)^2) →
      ((∑ x, (a' x)⁻¹^2)≠0 →
      (∀ t : ZMod p, t^2 ≠ (∑ x, (a' x)^2)/(∑ x, (a' x)⁻¹^2)) →
      p ≤ 4*(Finset.univ.image a').card^2) →
      (∀ P : Polynomial (ZMod p), (∀ x, P.eval x=d x) →
      p ≤ (Finset.univ.image a').card * max 1 P.natDegree ∧
      (2 ≤ P.natDegree → 3*P.natDegree < p → ∀ y, (a' y)^P.natDegree=1)) →
      (∀ x y, a' y*(a' x*(a' (a' y*x+d y)*y+d (a' y*x+d y))+d x)+d y=x) →
      ∀ v, ∃ y, a' y*v+d y=v at reduced
    rw [same] at reduced
    have odd : (2 : ZMod p)≠0 := by
      intro z2
      have dv := (ZMod.natCast_eq_zero_iff 2 p).mp z2
      have small := Nat.le_of_dvd (by decide : 0<2) dv
      have lim := Finset.card_le_univ (Finset.univ.image s)
      rw [ZMod.card] at lim
      omega
    have bound := SingularRows.quartic_bound s d sz eqn one unit odd
    simp only [ZMod.card] at bound
    have degree (P : Polynomial (ZMod p)) (repP : ∀ x, P.eval x=d x) :
        p ≤ (Finset.univ.image s).card*max 1 P.natDegree ∧
        (2 ≤ P.natDegree → 3*P.natDegree < p → ∀ y, (s y)^P.natDegree=1) := by
      constructor
      · simpa only [ZMod.card] using SingularRows.fiber_degree s d sz eqn one unit (by omega) P repP
      · intro dn small
        exact SingularRows.interpolant_slopes s d sz eqn one unit P repP dn (by simpa only [ZMod.card] using small)
    obtain ⟨y,hy⟩ := reduced one unit sz dense (fun _ => SingularRows.sole_zero s d sz eqn one unit)
      z ((SparseRows.sums_together s d sz eqn).mp z) (SingularRows.second_moment s d sz eqn) bound degree eqn t
    exact none y hy
  obtain ⟨h,j,c,hn,rep⟩ := SparseRows.normal_form s d sz eqn z
  have jv : j=1-c := by
    have e := rep 0 0
    simp only [unit,one,mul_zero,zero_add,one_mul] at e
    linear_combination -e
  subst j
  let F := fun y x => s y*(x+h*y+(1-c))+c
  have eqF (x y : ZMod p) : F y (F x (F (F y x) y))=x := by
    simpa only [F,←rep] using eqn x y
  have constant := PrimitiveObstruction.normalized_constant s hn one sz eqF
  obtain ⟨y,hy⟩ := PrimitiveRows.affine_constant_columns s d sz eqn constant t
  exact none y hy

theorem coordinate_split (singular : H1) (vec : H2) (affine : H3) (classes : H4) (X K : Type) [Finite X] [Group K]
    [Finite K] [MulAction K X] [FaithfulSMul K X] [MulAction.IsPreprimitive K X]
    (o : X) (L : X → K) (gen : Subgroup.closure (Set.range L) = ⊤)
    (nn : ¬ (MulAction.stabilizer K o).Normal)
    (law : ∀ x y : X, L y • (L x • (L (L y • x) • y)) = x)
    (x : X) : L (L (L x • x) • x) • x = x := by
  classical
  by_contra bad
  have ntX : Nontrivial X := ⟨⟨_,_,bad⟩⟩
  have ntK : Nontrivial K := ⟨⟨L (L (L x • x) • x),1,fun e => bad (by rw [e,one_smul])⟩⟩
  have miss (y : X) (h : L y • x = x) : False :=
    bad ((congrArg (fun t => L t • x) (PrimitiveRows.canonical_fixer L law h).symm).trans h)
  by_cases two : Nat.card (MulAction.stabilizer K o) = 2
  · exact bad (PrimitiveDihedral.two_stabilizer_closes o L nn two law x)
  have three : 3 ≤ Nat.card (MulAction.stabilizer K o) := by
    have pos := Nat.card_pos (α := MulAction.stabilizer K o)
    have one : Nat.card (MulAction.stabilizer K o) ≠ 1 := fun eq =>
      nn ((Subgroup.card_eq_one.mp eq).symm ▸ (inferInstance : (⊥ : Subgroup K).Normal))
    omega
  obtain ⟨N,notbot,normal,cs⟩ := minimal_normal (K := K)
  have ntN : Nontrivial N := N.nontrivial_iff_ne_bot.mpr notbot
  have trans := normal_transitive (X := X) N notbot
  by_cases free : MulAction.stabilizer N x = ⊥
  · obtain ⟨e,he⟩ := regularEquiv N x free
    obtain ⟨F,act,pr,size,flaw⟩ := transport_rows e L gen o three law
    let A := fun u:N => MulAut.conjNormal (H := N) (L (e u))
    let b := fun u:N => e.symm (L (e u) • x)
    have rep (u v : N) : F u v = A u v * b u := by
      apply e.injective
      exact (act u v).trans (regular_row N x e he (L (e u)) v).symm
    have fixer : ∃ u, b u=1 := by
      by_cases prime : (Nat.card N).Prime
      · exact PrimitiveLine.prime_group_fixer N prime F A b rep flaw (line_fixer singular)
      by_cases unique : Function.Injective b
      · exact Finite.injective_iff_surjective.mp unique 1
      rcases cs (commutator N) inferInstance with ab|perfect
      · exact vector_case vec N cs ab prime F A b rep unique pr size flaw
      · exact affine N cs prime perfect F A b rep unique (inner_coords N e L gen) pr size flaw
    obtain ⟨u,hu⟩ := fixer
    apply miss (e u)
    calc L (e u) • x = e (b u) := (e.apply_symm_apply _).symm
         _ = e 1 := congrArg e hu
         _ = x := (he 1).trans (one_smul N x)
  · let H := MulAction.stabilizer N x
    let C := {S : Subgroup N // ∃ g : N, H.map (MulAut.conj g).toMonoidHom = S}
    obtain ⟨ce,hce⟩ := classEquiv N x free
    let e : C ≃ X := ce.symm
    obtain ⟨F,act,pr,size,flaw⟩ := transport_rows e L gen o three law
    let A := fun u:C => MulAut.conjNormal (H := N) (L (e u))
    have proper : H ≠ ⊤ := by
      intro full
      obtain ⟨v,nv⟩ := exists_ne x
      obtain ⟨t,ht⟩ := MulAction.exists_smul_eq N x v
      have mem : t ∈ H := full.symm ▸ Subgroup.mem_top _
      exact nv (ht.symm.trans (MulAction.mem_stabilizer_iff.mp mem))
    have val (v : C) : MulAction.stabilizer N (e v) = v.val :=
      (hce (e v)).symm.trans (congrArg Subtype.val (ce.apply_symm_apply v))
    have rep (u v : C) : (F u v).val = v.val.map (A u).toMonoidHom := by
      rw [← val,act,← val v]
      exact (stab_transport N (L (e u)) (e v)).symm
    have self := point_self_normalizing N x free
    have perfect := perfect_of_self_normalizing N cs H proper self
    obtain ⟨u,hu⟩ := classes N cs perfect H free proper self
      F A rep (inner_coords N e L gen) pr size flaw
    apply miss (e u)
    exact stabilizer_map_injective N x free ((stab_transport N (L (e u)) x).symm.trans hu)

theorem main : H1 → H2 → H3 → H4 → OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1_H1_R1.H1 := coordinate_split

end OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1_H1_R1_H1_R1
