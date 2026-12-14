import OMAReductions.R_oeis_a370394_R1_H3_R1

/-! Classify the possible exceptions by the orbit of the exact first return to even
integers. Short positive cycles and an initial range of both progressions admit
finite checks. Outside that range, only long periodic tails and escaping
trajectories with unusually many multipliers of five at every depth remain. -/

namespace OMA.R_oeis_a370394_R1_H3_R1_H1_R1

open OMA.S_oeis_a370394 Finset

private lemma first_segment (q r : ℕ) (hr : r=531 ∨ r=1503) :
    f^[13] (4374*q+r) = 2*(15625*q + if r=531 then 1896 else 5368) := by
  rcases hr with rfl | rfl
  · simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [OMA.R_oeis_a370394_R1.st (4374*q+531) (21870*q+2656) (by omega)]
    rw [OMA.R_oeis_a370394_R1.st (21870*q+2656) (7290*q+885) (by omega)]
    rw [OMA.R_oeis_a370394_R1.st (7290*q+885) (36450*q+4426) (by omega)]
    rw [OMA.R_oeis_a370394_R1.st (36450*q+4426) (12150*q+1475) (by omega)]
    rw [OMA.R_oeis_a370394_R1.st (12150*q+1475) (60750*q+7376) (by omega)]
    rw [OMA.R_oeis_a370394_R1.st (60750*q+7376) (20250*q+2458) (by omega)]
    rw [OMA.R_oeis_a370394_R1.st (20250*q+2458) (6750*q+819) (by omega)]
    rw [OMA.R_oeis_a370394_R1.st (6750*q+819) (33750*q+4096) (by omega)]
    rw [OMA.R_oeis_a370394_R1.st (33750*q+4096) (11250*q+1365) (by omega)]
    rw [OMA.R_oeis_a370394_R1.st (11250*q+1365) (56250*q+6826) (by omega)]
    rw [OMA.R_oeis_a370394_R1.st (56250*q+6826) (18750*q+2275) (by omega)]
    rw [OMA.R_oeis_a370394_R1.st (18750*q+2275) (93750*q+11376) (by omega)]
    rw [OMA.R_oeis_a370394_R1.st (93750*q+11376) (31250*q+3792) (by omega)]
    simp; ring
  · simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [OMA.R_oeis_a370394_R1.st (4374*q+1503) (21870*q+7516) (by omega)]
    rw [OMA.R_oeis_a370394_R1.st (21870*q+7516) (7290*q+2505) (by omega)]
    rw [OMA.R_oeis_a370394_R1.st (7290*q+2505) (36450*q+12526) (by omega)]
    rw [OMA.R_oeis_a370394_R1.st (36450*q+12526) (12150*q+4175) (by omega)]
    rw [OMA.R_oeis_a370394_R1.st (12150*q+4175) (60750*q+20876) (by omega)]
    rw [OMA.R_oeis_a370394_R1.st (60750*q+20876) (20250*q+6958) (by omega)]
    rw [OMA.R_oeis_a370394_R1.st (20250*q+6958) (6750*q+2319) (by omega)]
    rw [OMA.R_oeis_a370394_R1.st (6750*q+2319) (33750*q+11596) (by omega)]
    rw [OMA.R_oeis_a370394_R1.st (33750*q+11596) (11250*q+3865) (by omega)]
    rw [OMA.R_oeis_a370394_R1.st (11250*q+3865) (56250*q+19326) (by omega)]
    rw [OMA.R_oeis_a370394_R1.st (56250*q+19326) (18750*q+6442) (by omega)]
    rw [OMA.R_oeis_a370394_R1.st (18750*q+6442) (6250*q+2147) (by omega)]
    rw [OMA.R_oeis_a370394_R1.st (6250*q+2147) (31250*q+10736) (by omega)]
    simp; ring

private lemma visits (g : ℕ → ℕ) (hg : ∀ y, ∃ t : ℕ, f^[t] (2*y)=2*g y) (d x : ℕ) :
    ∃ t : ℕ, f^[t] (2*x)=2*g^[d] x := by
  induction d generalizing x with
  | zero => exact ⟨0,rfl⟩
  | succ d ih =>
    obtain ⟨i,hi⟩ := hg x
    obtain ⟨j,hj⟩ := ih (g x)
    exact ⟨j+i,by rw [Function.iterate_add_apply,hi,hj,Function.iterate_succ_apply]⟩

private lemma product_bound (g : ℕ → ℕ) (s : ℕ → ℕ) (hs : ∀ y, 3*g y ≤ s y*y) (d x : ℕ) :
    3^d*g^[d] x ≤ (∏ i ∈ range d, s (g^[i] x))*x := by
  induction d generalizing x with
  | zero => simp
  | succ d ih =>
    rw [pow_succ' 3 d, Function.iterate_succ_apply, prod_range_succ']
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    let w := ∏ i ∈ range d, s (g^[i] (g x))
    calc
      _ = 3*(3^d*g^[d] (g x)) := by ring
      _ ≤ 3*(w*g x) := Nat.mul_le_mul_left _ (ih _)
      _ = w*(3*g x) := by ring
      _ ≤ w*(s x*x) := Nat.mul_le_mul_left _ (hs _)
      _ = _ := by dsimp [w]; ring

private lemma repeat_or_escape (v : ℕ → ℕ) :
    (∃ i t : ℕ, 0<t ∧ v (t+i)=v i) ∨ ∀ B : ℕ, ∃ N : ℕ, ∀ j ≥ N, B < v j := by
  classical
  by_cases hv : Function.Injective v
  · right
    intro B
    let s := (range (B+1)).image (Function.invFun v)
    refine ⟨s.sup id+1,?_⟩
    intro j hj
    by_contra! hsmall
    have hm : j∈s := mem_image.mpr ⟨v j,mem_range.mpr (by omega),Function.leftInverse_invFun hv j⟩
    have hl : j ≤ s.sup id := le_sup (f := id) hm
    omega
  · left
    simp only [Function.Injective] at hv
    push Not at hv
    obtain ⟨i,j,hij,hne⟩ := hv
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact ⟨i,j-i,by omega,by simpa only [Nat.sub_add_cancel hl.le] using hij.symm⟩
    · exact ⟨j,i-j,by omega,by simpa only [Nat.sub_add_cancel hl.le] using hij⟩

/-- The even-return map has no positive orbit of period at most 1000. -/
def H1 : Prop :=
  let h : ℕ → ℕ := fun y => if y%3=2 then 5*(y/3)+3 else y/3
  ∀ x t : ℕ, 0 < x → 0 < t → t ≤ 1000 → h^[t] x ≠ x

/-- Finite stopping-time certificates for both initial ranges. -/
def H2 : Prop :=
  ∀ q : ℕ, q < 1048576 →
    (∃ k : ℕ, k ≤ 82 ∧ f^[k] (4374*q+531) < 4374*q+531) ∧
    (∃ k : ℕ, k ≤ 79 ∧ f^[k] (4374*q+1503) < 4374*q+1503)

/-- Check the finite preperiod and period of any remaining long periodic orbit. -/
def H3 : Prop :=
  let h : ℕ → ℕ := fun y => if y%3=2 then 5*(y/3)+3 else y/3
  let W := fun (d x : ℕ) => ∏ i ∈ Finset.range d, if (h^[i] x)%3=2 then 5 else (1:ℕ)
  ∀ q r : ℕ, 1048576 ≤ q → (r=531 ∨ r=1503) →
  let n := 4374*q+r
  let x := 15625*q + if r=531 then 1896 else 5368
  (∀ d : ℕ, 3^(d+1) ≤ 8*W d x) →
  ∀ i t : ℕ, 1000 < t → h^[t+i] x=h^[i] x → ∃ j < t+i, 2*h^[j] x < 3*n

/-- The remaining escaping orbits must pass below the explicit threshold. -/
def H4 : Prop :=
  let h : ℕ → ℕ := fun y => if y%3=2 then 5*(y/3)+3 else y/3
  let W := fun (d x : ℕ) => ∏ i ∈ Finset.range d, if (h^[i] x)%3=2 then 5 else (1:ℕ)
  ∀ q r : ℕ, 1048576 ≤ q → (r=531 ∨ r=1503) →
  let n := 4374*q+r
  let x := 15625*q + if r=531 then 1896 else 5368
  (∀ d : ℕ, 3^(d+1) ≤ 8*W d x) →
  (∀ B : ℕ, ∃ N : ℕ, ∀ j ≥ N, B < h^[j] x) → ∃ j : ℕ, 2*h^[j] x < 3*n

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a370394_R1_H3_R1.H1 := by
  intro short finite periodic escaping n hn
  let q := n/4374
  let r := n%4374
  have hr : r=531 ∨ r=1503 := hn
  have hnform : n=4374*q+r := by dsimp [q,r]; omega
  have hnpos : 0<n := by omega
  by_cases hq : q < 1048576
  · rcases hr with hr | hr
    · obtain ⟨j,_,hj⟩ := (finite q hq).1
      exact ⟨j,by simpa only [hnform,hr] using hj⟩
    · obtain ⟨j,_,hj⟩ := (finite q hq).2
      exact ⟨j,by simpa only [hnform,hr] using hj⟩
  let h : ℕ → ℕ := fun y => if y%3=2 then 5*(y/3)+3 else y/3
  let s : ℕ → ℕ := fun y => if y%3=2 then 5 else 1
  let W := fun (d x : ℕ) => ∏ i ∈ range d, s (h^[i] x)
  let x := 15625*q + if r=531 then 1896 else 5368
  have init : f^[13] n=2*x := by simpa only [hnform,x] using first_segment q r hr
  have step (y : ℕ) : ∃ t : ℕ, f^[t] (2*y)=2*h y := by
    by_cases hy : y%3=2
    · refine ⟨2,?_⟩; change f (f (2*y))=_; simp only [f,h,if_pos hy]; split_ifs <;> omega
    · refine ⟨1,?_⟩; change f (2*y)=_; simp only [f,h,if_neg hy]; split_ifs <;> omega
  have small (d : ℕ) (hl : 2*h^[d] x < 3*n) : ∃ k : ℕ, f^[k] n<n := by
    obtain ⟨j,hj⟩ := visits h step d x
    refine ⟨1+(j+13),?_⟩
    rw [Function.iterate_add_apply,Function.iterate_add_apply,init,hj]
    change f (2*h^[d] x)<n
    rw [f,if_neg (by omega)]
    omega
  by_contra he
  have stay (d : ℕ) : 3*n ≤ 2*h^[d] x := le_of_not_gt (fun hl => he (small d hl))
  have hs (y : ℕ) : 3*h y ≤ s y*y := by dsimp [h,s]; split_ifs <;> omega
  have hlarge (d : ℕ) : 3^(d+1) ≤ 8*W d x := by
    have hx : 2*x ≤ 8*n := by
      have hb : 2*(if r=531 then 1896 else 5368) ≤ 8*r := by
        rcases hr with hv | hv <;> rw [hv] <;> decide
      dsimp only [x]
      omega
    apply Nat.le_of_mul_le_mul_right _ hnpos
    calc
      _ = 3^d*(3*n) := by ring
      _ ≤ 3^d*(2*h^[d] x) := Nat.mul_le_mul_left _ (stay d)
      _ = 2*(3^d*h^[d] x) := by ring
      _ ≤ 2*(W d x*x) := Nat.mul_le_mul_left _ (product_bound h s hs d x)
      _ = W d x*(2*x) := by ring
      _ ≤ W d x*(8*n) := Nat.mul_le_mul_left _ hx
      _ = _ := by ring
  rcases repeat_or_escape (fun i => h^[i] x) with ⟨i,t,ht,hrep⟩ | hesc
  · change h^[t+i] x=h^[i] x at hrep
    by_cases hshort : t ≤ 1000
    · have hp : h^[t] (h^[i] x)=h^[i] x := by simpa only [Function.iterate_add_apply] using hrep
      have hpos : 0 < h^[i] x := by have := stay i; omega
      exact short _ _ hpos ht hshort hp
    · obtain ⟨j,_,hj⟩ := periodic q r (by omega) hr hlarge i t (by omega) hrep
      exact he (small j (by simpa only [hnform] using hj))
  · obtain ⟨j,hj⟩ := escaping q r (by omega) hr hlarge hesc
    exact he (small j (by simpa only [hnform] using hj))

end OMA.R_oeis_a370394_R1_H3_R1_H1_R1

