import OMAStatements.S_mo_233454
import Mathlib
open OMA.S_mo_233454 MvPolynomial
open scoped BigOperators
noncomputable section
private def u (a : ℝ) (z : Plane) := z.1 + a*z.2
private lemma sep (s : Finset Plane) : ∃ a, Set.InjOn (u a) (s : Set Plane) := by
  classical
  let bad := (s ×ˢ s).image (fun w => (w.2.1-w.1.1)/(w.1.2-w.2.2))
  obtain ⟨a,ha⟩ := Infinite.exists_notMem_finset bad
  refine ⟨a, ?_⟩
  intro x hx y hy he
  change x.1+a*x.2 = y.1+a*y.2 at he
  by_cases h : x.2 = y.2
  · exact Prod.ext (by rw [h] at he; linarith) h
  · exfalso
    apply ha
    apply Finset.mem_image.mpr
    refine ⟨(x,y), Finset.mem_product.mpr ⟨hx,hy⟩, ?_⟩
    apply (div_eq_iff (sub_ne_zero.mpr h)).2
    linarith
private def coordTrans (a b : ℝ) (hb : b ≠ 0) (f : ℝ → ℝ) (hf : Continuous f) : Plane ≃ₜ Plane where
  toFun z := (u a z / b,z.2-f (u a z))
  invFun w := (w.1*b-a*(w.2+f (w.1*b)),w.2+f (w.1*b))
  left_inv z := by simp [u,hb]
  right_inv w := by simp [u,hb]
  continuous_toFun := by unfold u; fun_prop
  continuous_invFun := by fun_prop
private lemma dsbound {ι : Type*} (w : Finset ι) (q : ι → MvPolynomial (Fin 2) ℝ) (n : ℕ) (h : ∀ x ∈ w, (q x).totalDegree ≤ n) : (∑ x ∈ w, q x).totalDegree ≤ n := by
  classical
  induction w using Finset.induction_on with
  | empty => simp
  | insert i w hi ih =>
    rw [Finset.sum_insert hi]
    exact (totalDegree_add ..).trans (max_le (h i (by simp)) (ih (fun x hx => h x (by simp [hx]))))
private lemma dpbound {ι : Type*} (w : Finset ι) (q : ι → MvPolynomial (Fin 2) ℝ) : (∏ x ∈ w, q x).totalDegree ≤ ∑ x ∈ w, (q x).totalDegree := by
  classical
  induction w using Finset.induction_on with
  | empty => simp
  | insert i w hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (totalDegree_mul ..).trans (Nat.add_le_add_left ih _)
theorem OMA.solution : type_of% @OMA.S_mo_233454.main := by
  classical
  intro R G hd
  let s := R ∪ G
  obtain ⟨a,ha⟩ := sep s
  let b := 1 + ∑ x ∈ s, |u a x|
  have hb : 0 < b := by dsimp [b]; positivity
  let U : MvPolynomial (Fin 2) ℝ := X 0 + C a * X 1
  let t (x : Plane) := x.2 - (if x ∈ R then 2 else 0)
  let f (v : ℝ) := ∑ x ∈ s, t x * ∏ y ∈ s.erase x, ((v-u a y)/(u a x-u a y))
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hit (z) (hz : z ∈ s) : f (u a z) = t z := by
    unfold f
    rw [Finset.sum_eq_single_of_mem z hz]
    · convert mul_one (t z) using 2
      apply Finset.prod_eq_one
      intro y hy
      exact div_self (sub_ne_zero.mpr (fun e => (Finset.mem_erase.mp hy).1 (ha (Finset.mem_erase.mp hy).2 hz e.symm)))
    · intro x hx h
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm h,hz⟩) (by simp), mul_zero]
  let F := ∑ x ∈ s, C (t x) * ∏ y ∈ s.erase x, ((U-C (u a y))*C ((u a x-u a y)⁻¹))
  let A := U*C b⁻¹
  let B := X 1-F
  refine ⟨A^2+B^2-1,coordTrans a b hb.ne' f hf, ?_, ?_, ?_, ?_⟩
  · have du : U.totalDegree ≤ 1 := by
      apply (totalDegree_add ..).trans
      apply max_le
      · simp
      · apply (totalDegree_mul ..).trans
        simp_all
        
    have df : F.totalDegree ≤ s.card := by
      apply dsbound
      intro x hx
      apply (totalDegree_mul ..).trans
      rw [totalDegree_C, zero_add]
      apply (dpbound ..).trans
      apply le_trans (Finset.sum_le_sum (g := fun _ => 1) _)
      · simp; exact Finset.card_le_card (Finset.erase_subset ..)
      · intro y hy
        apply (totalDegree_mul ..).trans
        simpa using (totalDegree_sub U (C (u a y))).trans (by simp [du])
    have da : A.totalDegree ≤ 1 := (totalDegree_mul ..).trans (by simpa using du)
    have db : B.totalDegree ≤ s.card+1 := (totalDegree_sub ..).trans (by simp [Nat.le_add_right_of_le df])
    have hs : s.card ≤ R.card+G.card := Finset.card_union_le ..
    apply (totalDegree_sub ..).trans
    apply max_le
    · apply (totalDegree_add ..).trans
      apply max_le <;> apply (totalDegree_pow ..).trans <;> omega
    · simp
  · intro z
    simp [value,A,B,F,U,coordTrans,rad,u,f,div_eq_mul_inv,sub_eq_zero]
  · intro z hz
    have hn : z ∉ R := fun h => Finset.disjoint_left.mp hd h hz
    have hs : z ∈ s := Finset.mem_union_right _ hz
    have h := Finset.single_le_sum (f := fun x => |u a x|) (fun x _ => abs_nonneg _) hs
    have hab : |u a z/b| ≤ 1 := by rw [abs_div,abs_of_pos hb]; apply (div_le_one hb).2; dsimp [b]; linarith
    change (u a z/b)^2+(z.2-f (u a z))^2 ≤ 1
    rw [hit z hs]; simp [t,hn]; obtain ⟨l,r⟩ := abs_le.mp hab; nlinarith [mul_nonneg (by linarith : 0 ≤ 1-u a z/b) (by linarith : 0 ≤ 1+u a z/b)]
  · intro z hz
    change 1 < (u a z/b)^2+(z.2-f (u a z))^2
    rw [hit z (Finset.mem_union_left _ hz)]; simp [t,hz]; nlinarith [sq_nonneg (u a z/b)]
