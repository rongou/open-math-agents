import OMAReductions.R_arxiv_2604_14639_R1_H3_R1_H2_R1
import Mathlib.Analysis.Convex.Mul

-- Step arxiv-2604.14639.R1.H3.R1.H2.R1.H1
-- Credit: @pmaster

/-!
At weight one, once `m ≤ 3*r-1`, the truncated numerator grows strictly
more slowly than the full denominator. Put `p=(2*r-1)/(r+1)`. To bound
the numerator at exponent `t+1`, distribute two copies of each binomial
coefficient between neighboring outputs. The coefficient `load r i` is
the share assigned to the next output. Convexity bounds the growth factor
by `2*p^t`, with strict slack at index zero. For the denominator, the two
Pascal children of each coefficient have average at least `p` times their
parent. Convexity at exponent `t` gives the opposite growth inequality.
-/

namespace GlasbyUnitTie
open Finset

private noncomputable def C (n k : ℕ) : ℝ := n.choose k

private lemma C_nonneg (n k : ℕ) : 0 ≤ C n k := by unfold C; positivity

private lemma adj (m i : ℕ) (hi : i ≤ m) :
    C m (i+1) * (i+1:ℕ) = C m i * ((m:ℝ)-i) := by
  have h := congrArg (fun z : ℕ => (z:ℝ)) (Nat.choose_succ_right_eq m i)
  simpa only [C, Nat.cast_mul, Nat.cast_sub hi] using h

private lemma convex_pair (t : ℕ) {u v x y p : ℝ} (hu : 0≤u) (hv : 0≤v)
    (hx : 0≤x) (hy : 0≤y) (hp : 0<p) (hs : u+v=p) :
    (u*x+v*y)^(t+1) ≤ p^t * (u*x^(t+1)+v*y^(t+1)) := by
  have hw : u/p+v/p=1 := by rw [← add_div, hs, div_self hp.ne']
  have hc : ((u/p)*x+(v/p)*y)^(t+1) ≤ (u/p)*x^(t+1)+(v/p)*y^(t+1) :=
    (convexOn_pow (𝕜 := ℝ) (t+1)).2 hx hy (div_nonneg hu hp.le) (div_nonneg hv hp.le) hw
  have e : u*x+v*y = p*((u/p)*x+(v/p)*y) := by field_simp
  calc
    _ = p^(t+1) * ((u/p)*x+(v/p)*y)^(t+1) := by rw [← mul_pow, ← e]
    _ ≤ p^(t+1) * ((u/p)*x^(t+1)+(v/p)*y^(t+1)) := by gcongr
    _ = _ := by rw [pow_succ p]; field_simp

private noncomputable def rate (r : ℕ) : ℝ := (2*(r:ℝ)-1)/(r+1)
private noncomputable def load (r i : ℕ) : ℝ := max 0 ((3*(i:ℝ)-(r+1))/(r+1))

private lemma rate_ge (r : ℕ) (hr : 3≤r) : 1 ≤ rate r := by
  unfold rate
  apply (le_div_iff₀ (by positivity)).2
  have : (3:ℝ)≤r := by exact_mod_cast hr
  linarith

private lemma top_step (m r : ℕ) (hm : r ≤ m) (hm' : m+1 ≤ 3*r) :
    C m (r+1) ≤ rate r * C m r := by
  have e := adj m r hm
  push_cast at e
  have h : (m:ℝ)+1 ≤ 3*r := by exact_mod_cast hm'
  have b := mul_le_mul_of_nonneg_right (show (m:ℝ)-r ≤ 2*r-1 by linarith) (C_nonneg m r)
  unfold rate
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

private lemma transport (m r i t : ℕ) (hr : 3≤r) (hm : r ≤ m) (hm' : m+1 ≤ 3*r)
    (hi : i+1≤r) : C m (i+1)^(t+1) ≤ rate r^t *
      ((2-load r (i+1)) * C m (i+1)^(t+1) + load r i * C m i^(t+1)) := by
  have rp := rate_ge r hr
  have rp' : 1 ≤ rate r ^ t := one_le_pow₀ rp
  have x0 := C_nonneg m (i+1)
  have y0 := C_nonneg m i
  have h0 (k : ℕ) : 0 ≤ load r k := le_max_left ..
  by_cases small : load r (i+1) ≤ 1
  · have h1 := mul_le_mul_of_nonneg_right (show 1 ≤ 2-load r (i+1) by linarith)
        (pow_nonneg x0 (t+1))
    have h2 := mul_nonneg (h0 i) (pow_nonneg y0 (t+1))
    have h3 : 0 ≤ (2-load r (i+1))*C m (i+1)^(t+1)+load r i*C m i^(t+1) :=
      add_nonneg (mul_nonneg (by linarith) (pow_nonneg x0 _)) h2
    have h4 := mul_le_mul_of_nonneg_right rp' h3
    linarith
  · have hden : 0 < (r:ℝ)+1 := by positivity
    have ir : (i:ℝ)+1 ≤ r := by exact_mod_cast hi
    have rr : (3:ℝ) ≤ r := by exact_mod_cast hr
    have mm : (m:ℝ)+1 ≤ 3*r := by exact_mod_cast hm'
    have big : 1 < (3*((i:ℝ)+1)-(r+1))/(r+1) := by
      simpa only [load, Nat.cast_add, Nat.cast_one, not_le, lt_max_iff, not_lt_of_ge zero_le_one,
        false_or] using small
    have big' := (lt_div_iff₀ hden).1 big
    have l0 : load r i = (3*(i:ℝ)-(r+1))/(r+1) := by
      apply max_eq_right; exact div_nonneg (by linarith) hden.le
    have l1 : load r (i+1) = (3*((i:ℝ)+1)-(r+1))/(r+1) := by
      unfold load; push_cast; apply max_eq_right; linarith
    have cap : 0 ≤ 2-load r (i+1) := by
      rw [l1]; apply sub_nonneg.mpr; apply (div_le_iff₀ hden).2; linarith
    have hs : (2-load r (i+1))+load r i = rate r := by
      rw [l1,l0]; unfold rate; field_simp; ring
    have rel := adj m i (by omega)
    push_cast at rel
    have rel' : C m (i+1)*((i:ℝ)+1) ≤ C m i*(3*r-(i+1)) := by
      rw [rel]; apply mul_le_mul_of_nonneg_left _ y0; linarith
    have coeff : (3*((i:ℝ)+1)-2*(r+1))*(3*r-(i+1)) ≤
        (3*i-(r+1))*((i:ℝ)+1) := by
      nlinarith [sq_nonneg ((r:ℝ)-(i+1))]
    have a1 := mul_le_mul_of_nonneg_left rel' (show 0 ≤ 3*((i:ℝ)+1)-2*(r+1) by linarith)
    have a2 := mul_le_mul_of_nonneg_left coeff y0
    have a3 : (3*((i:ℝ)+1)-2*(r+1))*C m (i+1) ≤ (3*i-(r+1))*C m i := by
      apply le_of_mul_le_mul_right (a := (i:ℝ)+1) _ (by positivity)
      nlinarith only [a1,a2]
    have lin : C m (i+1) ≤ (2-load r (i+1))*C m (i+1)+load r i*C m i := by
      rw [l1,l0]; field_simp; linarith only [a3]
    exact (pow_le_pow_left₀ x0 lin _).trans
      (convex_pair t cap (h0 i) x0 y0 (by linarith) hs)

private lemma numerator (m r t : ℕ) (hr : 3≤r) (hm : r ≤ m) (hm' : m+1≤3*r) :
    (∑ i ∈ range (r+2), C m i^(t+1)) < (2*rate r^t)*(∑ i ∈ range (r+1), C m i^(t+1)) := by
  have rp := rate_ge r hr
  have pt : 1 ≤ rate r^t := one_le_pow₀ rp
  have ind (j : ℕ) (hj : j≤r) : (∑ i ∈ range (j+1), C m i^(t+1)) <
      rate r^t * (2*(∑ i ∈ range (j+1), C m i^(t+1)) - load r j*C m j^(t+1)) := by
    induction j with
    | zero =>
      have h : load r 0 = 0 := by
        unfold load; apply max_eq_left
        apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
        simp only [Nat.cast_zero, mul_zero, zero_sub]
        exact neg_nonpos.mpr (by positivity)
      simp [C,h]; linarith
    | succ i ih =>
      have h1 := ih (by omega)
      have h2 := transport m r i t hr hm hm' hj
      simp only [sum_range_succ (n := i+1)]
      nlinarith only [h1,h2]
  have hi := ind r le_rfl
  have top := top_step m r hm hm'
  have topPow := pow_le_pow_left₀ (C_nonneg m (r+1)) top (t+1)
  have last : load r r = rate r := by
    simp only [load,rate]; rw [show 3*(r:ℝ)-(r+1)=2*r-1 by ring]
    apply max_eq_right; exact (zero_le_one.trans rp)
  rw [last] at hi
  rw [mul_pow,pow_succ (rate r)] at topPow
  rw [sum_range_succ]
  nlinarith only [hi,topPow]

private lemma children (r i : ℕ) (hi : i≤r) :
    2*(rate r*C r i) ≤ C (r+1) i + C (r+1) (i+1) := by
  have ir : (i:ℝ)≤r := by exact_mod_cast hi
  have hA : 0 < (r:ℝ)+1-i := by linarith
  have hB : 0 < (i:ℝ)+1 := by positivity
  have hC : 0 < (r:ℝ)+2 := by positivity
  have hh : 4/((r:ℝ)+2) ≤ 1/(r+1-i)+1/((i:ℝ)+1) := by
    field_simp; nlinarith [sq_nonneg ((r:ℝ)-2*i)]
  have hp : 2*rate r ≤ (r+1:ℝ)*(4/(r+2)) := by
    unfold rate; field_simp; nlinarith
  have hR : 0 ≤ (r:ℝ)+1 := by positivity
  have bound := hp.trans (mul_le_mul_of_nonneg_left hh hR)
  have lift := mul_le_mul_of_nonneg_left bound (C_nonneg r i)
  have u := congrArg (fun z : ℕ => (z:ℝ)) (Nat.choose_mul_succ_eq r i)
  have v := congrArg (fun z : ℕ => (z:ℝ)) (Nat.add_one_mul_choose_eq r i)
  simp only [Nat.cast_mul,Nat.cast_sub (show i≤r+1 by omega),Nat.cast_add,Nat.cast_one] at u v
  have y0 : C (r+1) i = (C r i*((r:ℝ)+1))/(r+1-i) := by
    apply (eq_div_iff hA.ne').2; exact u.symm
  have y1 : C (r+1) (i+1) = (C r i*((r:ℝ)+1))/(i+1) := by
    apply (eq_div_iff hB.ne').2; simpa only [C,mul_comm (r+1:ℝ)] using v.symm
  rw [y0,y1]
  calc
    2*(rate r*C r i) = C r i*(2*rate r) := by ring
    _ ≤ _ := lift
    _ = _ := by ring

private lemma children_pow (r i t : ℕ) (hr : 3≤r) (hi : i≤r) :
    2*(rate r * C r i)^t ≤ C (r+1) i^t+C (r+1) (i+1)^t := by
  have h := children r i hi
  have h' : rate r*C r i ≤ (1/2:ℝ)*C (r+1) i+(1/2:ℝ)*C (r+1) (i+1) := by linarith
  have h0 := mul_nonneg (zero_le_one.trans (rate_ge r hr)) (C_nonneg r i)
  have p := pow_le_pow_left₀ h0 h' t
  have c : ((1/2:ℝ)*C (r+1) i+(1/2:ℝ)*C (r+1) (i+1))^t ≤
      (1/2:ℝ)*C (r+1) i^t+(1/2:ℝ)*C (r+1) (i+1)^t :=
    (convexOn_pow (𝕜 := ℝ) t).2 (C_nonneg (r+1) i) (C_nonneg (r+1) (i+1))
      (by norm_num : (0:ℝ)≤1/2) (by norm_num : (0:ℝ)≤1/2) (by norm_num)
  linarith only [p,c]

private lemma edges (r t : ℕ) :
    (∑ i ∈ range (r+1), C r i*(C (r+1) i^t+C (r+1) (i+1)^t)) =
    ∑ i ∈ range (r+2), C (r+1) i^(t+1) := by
  have ind (j : ℕ) : (∑ i ∈ range (j+1), C r i*(C (r+1) i^t+C (r+1) (i+1)^t)) =
      (∑ i ∈ range (j+1), C (r+1) i^(t+1)) + C r j*C (r+1) (j+1)^t := by
    induction j with
    | zero => simp [C]
    | succ j ih =>
      have pascal : C (r+1) (j+1) = C r j + C r (j+1) := by
        unfold C; exact_mod_cast Nat.choose_succ_succ r j
      simp only [sum_range_succ (n := j+1), ih, pow_succ (C (r+1) (j+1))]
      rw [pascal]; ring
  rw [ind r, sum_range_succ (n := r+1)]
  simp [C]

private lemma denominator (r t : ℕ) (hr : 3≤r) :
    (2*rate r^t)*(∑ i ∈ range (r+1), C r i^(t+1)) ≤
      ∑ i ∈ range (r+2), C (r+1) i^(t+1) := by
  rw [← edges, mul_sum]
  apply sum_le_sum
  intro i hi
  have cp := children_pow r i t hr (by simpa using hi)
  have e := mul_le_mul_of_nonneg_left cp (C_nonneg r i)
  rw [mul_pow] at e
  convert e using 1; ring

private lemma sum_pos (n t j : ℕ) : 0 < ∑ i ∈ range (j+1), C n i^t := by
  apply Finset.sum_pos' (fun i _ => pow_nonneg (C_nonneg n i) _)
  exact ⟨0,mem_range.mpr (by omega),by simp [C]⟩

private lemma decrease (m r t : ℕ) (hr : 3 ≤ r) (hm : r ≤ m) (hm' : m + 1 ≤ 3 * r) :
    OMA.S_arxiv_2604_14639.x m (t+1) 1 (r+1) < OMA.S_arxiv_2604_14639.x m (t+1) 1 r := by
  simp only [OMA.S_arxiv_2604_14639.x,one_pow,mul_one]
  apply (div_lt_div_iff₀ (sum_pos (r+1) (t+1) (r+1)) (sum_pos r (t+1) r)).2
  have hN := numerator m r t hr hm hm'
  have hD := denominator r t hr
  have h1 := mul_lt_mul_of_pos_right hN (sum_pos r (t+1) r)
  have h2 := mul_le_mul_of_nonneg_left hD (sum_pos m (t+1) r).le
  change (∑ i ∈ range (r+2), C m i^(t+1))*(∑ i ∈ range (r+1), C r i^(t+1)) <
    (∑ i ∈ range (r+1), C m i^(t+1))*(∑ i ∈ range (r+2), C (r+1) i^(t+1))
  nlinarith only [h1,h2]

end GlasbyUnitTie

theorem OMA.solution : OMA.R_arxiv_2604_14639_R1_H3_R1_H2_R1.H1 := by
  intro l m r hl _ _ _ _ hsize hloc _
  obtain ⟨t,rfl⟩ : ∃ t, l=t+1 := ⟨l-1, by omega⟩
  exact (GlasbyUnitTie.decrease m r t (by omega) (by omega) (by omega)).ne'
