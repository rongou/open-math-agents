import OMAReductions.R_mo_499750_R3_H2_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-499750.lean (author @lastguru-net)
-- The declarations below are copied verbatim from that merged proof (all of it; only its final theorem OMA.solution is renamed to OMA.rootSolution_mo_499750), followed by this step's proof.


/-!
A standalone application of Granville–Ramaré. The Lean estimates are adapted
from @carterleffen (PR #54923) and @MBMMurad (PR #135728).
The argument converting the prime-square divisor to the digit inequality
is from @grigiq and the merged reduction of this problem. Certificate entries
are repacked and rechecked by the kernel.
-/

private def factorRowLength (factors data : ℕ) : ℕ :=
  match factors with
  | 0 => 0
  | factors + 1 =>
    let width := if data % 2 = 0 then 8 else 18
    width + factorRowLength factors (data >>> width)

private def rebuildOffsets (count offset data : ℕ) : ℕ :=
  match count with
  | 0 => 0
  | count + 1 =>
    if data = 0 then 0 else
    let tail := 11 + factorRowLength ((data >>> 7) &&& 15) (data >>> 11)
    offset + (rebuildOffsets count (offset+tail) (data >>> tail) <<< 13)

private def expandFactorLeaf (data : ℕ) : ℕ :=
  (data <<< 832) + rebuildOffsets 64 0 data

/-- Expand fixed-width certificate entries to the widths expected by the certificate checkers. -/
private def expandCertificate (count fromWidth toWidth base data : Nat) : Nat :=
  match count with
  | 0 => 0
  | count + 1 =>
    (base + (data &&& ((1 <<< fromWidth) - 1))) + (expandCertificate count fromWidth toWidth base (data >>> fromWidth) <<< toWidth)


namespace za

open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius BigOperators
open Finset Real Complex

private noncomputable def e (x:ℝ):ℂ :=
  Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)

private lemma e_norm (x:ℝ):‖e x‖ = 1 := by
  simpa [e] using Complex.norm_exp_ofReal_mul_I (2*Real.pi*x)

private lemma e_add (x y:ℝ):e (x+y)=e x*e y := by
  simp only [e,← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma e_neg (x:ℝ):e (-x)=starRingEnd ℂ (e x) := by
  simp only [e,← Complex.exp_conj]
  congr 1
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  ring

private lemma e_sub (x y:ℝ):e (x-y)=e x*starRingEnd ℂ (e y) := by
  rw [sub_eq_add_neg,e_add,e_neg]

private lemma e_eq_exp_mul (h:ℝ) (k d:ℕ) :
    Complex.exp (((h*(2*Real.pi*(k:ℝ)/(d:ℝ)):ℝ):ℂ)*Complex.I) =
      e (h*(k:ℝ)/(d:ℝ)) := by
  simp only [e]
  congr 1
  push_cast
  ring

private noncomputable def cotPi (x:ℝ):ℝ :=
  Real.cos (Real.pi*x)/Real.sin (Real.pi*x)

private lemma zy (x:ℝ):cotPi (x+1)=cotPi x := by
  simp only [cotPi,mul_add,mul_one,Real.cos_add_pi,Real.sin_add_pi,neg_div_neg_eq]

private lemma cotPi_add_int (x:ℝ) (k:ℤ):cotPi (x+(k:ℝ))=cotPi x := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [← add_assoc,zy]
    simpa using ih
  | pred n ih =>
    have h1:cotPi (x-(n:ℝ)-1+1)=cotPi (x-(n:ℝ)-1) := zy _
    have h2:x-(n:ℝ)-1+1=x-(n:ℝ) := by ring
    rw [h2] at h1
    push_cast
    rw [show x+(-(n:ℝ)-1)=x-(n:ℝ)-1 by ring,← h1]
    simpa [sub_eq_add_neg] using ih

private lemma wk {x:ℝ} (hx0:0 < x) (hx1:x < 1):0 < Real.sin (Real.pi*x) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx0)
    (by nlinarith [Real.pi_pos])

private lemma sin_pi_ge_two_mul {x:ℝ} (hx0:0 ≤ x) (hx1:x ≤ 1/2) :
    2*x ≤ Real.sin (Real.pi*x) := by
  have h := Real.mul_le_sin (mul_nonneg Real.pi_pos.le hx0) (by nlinarith [Real.pi_pos])
  have hpi:Real.pi ≠ 0 := Real.pi_ne_zero
  have heq:2/Real.pi*(Real.pi*x)=2*x := by field_simp [hpi]
  linarith

private lemma zz {x y:ℝ} (hx0:0 < x) (hxy:x ≤ y) (hy1:y < 1) :
    cotPi y ≤ cotPi x := by
  have hsx:0 < Real.sin (Real.pi*x) := wk hx0 (lt_of_le_of_lt hxy hy1)
  have hsy:0 < Real.sin (Real.pi*y) := wk (lt_of_lt_of_le hx0 hxy) hy1
  rw [cotPi,cotPi,div_le_div_iff₀ hsy hsx]
  have hsub:Real.sin (Real.pi*(y-x)) =
      Real.sin (Real.pi*y)*Real.cos (Real.pi*x) -
      Real.cos (Real.pi*y)*Real.sin (Real.pi*x) := by
    rw [mul_sub,Real.sin_sub]
  have hnn:0 ≤ Real.sin (Real.pi*(y-x)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hxy))
      (by nlinarith [Real.pi_pos])
  linarith

private lemma cotPi_one_sub (x:ℝ):cotPi (1-x) = -cotPi x := by
  simp only [cotPi,mul_sub,mul_one,Real.cos_pi_sub,Real.sin_pi_sub,neg_div]

private lemma abs_cotPi_le {x δ:ℝ} (hδ0:0 < δ) (hδ1:δ ≤ 1/2)
    (hxlo:δ ≤ x) (hxhi:x ≤ 1-δ):|cotPi x| ≤ 1/(2*δ) := by
  have hlo:-cotPi δ ≤ cotPi x := by
    rw [← cotPi_one_sub]
    exact zz (lt_of_lt_of_le hδ0 hxlo) hxhi (by linarith)
  have hhi:cotPi x ≤ cotPi δ :=
    zz hδ0 hxlo (by linarith)
  have hsin:2*δ ≤ Real.sin (Real.pi*δ) := sin_pi_ge_two_mul hδ0.le hδ1
  have hsin_pos:0 < Real.sin (Real.pi*δ) := by linarith
  have hbound:cotPi δ ≤ 1/(2*δ) := by
    rw [cotPi,div_le_div_iff₀ hsin_pos (by positivity)]
    nlinarith [Real.cos_le_one (Real.pi*δ)]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private lemma e_add_one_eq_neg_I_cotPi {θ:ℝ} (hsin:Real.sin (Real.pi*θ) ≠ 0) :
    e θ+1 = -(Complex.I*((cotPi θ:ℝ):ℂ))*(e θ-1) := by
  have h2:e θ=Complex.exp (((Real.pi*θ:ℝ):ℂ)*Complex.I) *
      Complex.exp (((Real.pi*θ:ℝ):ℂ)*Complex.I) := by
    rw [← Complex.exp_add]
    simp only [e]
    congr 1
    push_cast
    ring
  set z := Complex.exp (((Real.pi*θ:ℝ):ℂ)*Complex.I)
  set w := Complex.exp (-(((Real.pi*θ:ℝ):ℂ)*Complex.I))
  have hzw:z*w=1 := by
    simp only [z,w,← Complex.exp_add,add_neg_cancel,Complex.exp_zero]
  have hz_add:z+w=2*((Real.cos (Real.pi*θ):ℝ):ℂ) := by
    have hz:z=((Real.cos (Real.pi*θ):ℝ):ℂ)+((Real.sin (Real.pi*θ):ℝ):ℂ)*Complex.I := by
      dsimp only [z]; exact Complex.exp_ofReal_mul_I (Real.pi*θ)
    have hw:w=((Real.cos (Real.pi*θ):ℝ):ℂ)-((Real.sin (Real.pi*θ):ℝ):ℂ)*Complex.I := by
      dsimp only [w]
      rw [← neg_mul,← Complex.ofReal_neg,Complex.exp_ofReal_mul_I,Real.cos_neg,Real.sin_neg]
      push_cast; ring
    rw [hz,hw]; ring
  have hz_sub:z-w=2*Complex.I*((Real.sin (Real.pi*θ):ℝ):ℂ) := by
    have hz:z=((Real.cos (Real.pi*θ):ℝ):ℂ)+((Real.sin (Real.pi*θ):ℝ):ℂ)*Complex.I := by
      dsimp only [z]; exact Complex.exp_ofReal_mul_I (Real.pi*θ)
    have hw:w=((Real.cos (Real.pi*θ):ℝ):ℂ)-((Real.sin (Real.pi*θ):ℝ):ℂ)*Complex.I := by
      dsimp only [w]
      rw [← neg_mul,← Complex.ofReal_neg,Complex.exp_ofReal_mul_I,Real.cos_neg,Real.sin_neg]
      push_cast; ring
    rw [hz,hw]; ring
  have he1:e θ+1=z*(z+w) := by rw [h2,mul_add,hzw]
  have he2:e θ-1=z*(z-w) := by rw [h2,mul_sub,hzw]
  rw [he1,he2,hz_add,hz_sub,cotPi,Complex.ofReal_div]
  have hsinC:((Real.sin (Real.pi*θ):ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  field_simp [hsinC]
  ring_nf
  simp [Complex.I_sq]

private lemma e_pair_eq_cotPi {u:ℕ → ℝ} {n:ℕ}
    (hsin:Real.sin (Real.pi*(u (n+1)-u n)) ≠ 0) :
    e (u (n+1))+e (u n) =
      -(Complex.I*((cotPi (u (n+1)-u n):ℝ):ℂ))*(e (u (n+1))-e (u n)) := by
  have hstep:e (u (n+1))=e (u (n+1)-u n)*e (u n) := by
    rw [← e_add,sub_add_cancel]
  rw [hstep]
  calc
    e (u (n+1)-u n)*e (u n)+e (u n)
        = (e (u (n+1)-u n)+1)*e (u n) := by ring
    _ = -(Complex.I*((cotPi (u (n+1)-u n):ℝ):ℂ)) *
          (e (u (n+1)-u n)-1)*e (u n) := by rw [e_add_one_eq_neg_I_cotPi hsin]
    _ = -(Complex.I*((cotPi (u (n+1)-u n):ℝ):ℂ)) *
          (e (u (n+1)-u n)*e (u n)-e (u n)) := by ring

private lemma abel_sum_diff (c:ℕ → ℝ) (f:ℕ → ℂ) {a b:ℕ} (hab:a < b) :
    ∑ n ∈ Ico a b,(c n:ℂ)*(f (n+1)-f n) =
      (c (b-1):ℂ)*f b-(c a:ℂ)*f a -
        ∑ n ∈ Ico a (b-1),((c (n+1)-c n:ℝ):ℂ)*f (n+1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_lt hab
  induction k with
  | zero =>
    simp
    ring
  | succ k ih =>
    have h1:a+(k+1)+1-1=a+k+1 := by omega
    have h2:a+k+1-1=a+k := by omega
    rw [show a+(k+1)+1=(a+k+1)+1 by omega,
      Finset.sum_Ico_succ_top (by omega:a ≤ a+k+1),ih (by omega),
      show a+k+1+1-1=a+k+1 by omega,h2,
      Finset.sum_Ico_succ_top (by omega:a ≤ a+k)]
    push_cast
    ring

private lemma wp (c:ℕ → ℝ) {a b:ℕ} (hab:a ≤ b) :
    ∑ n ∈ Ico a b,(c n-c (n+1))=c a-c b := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show a+(k+1)=(a+k)+1 by omega,
      Finset.sum_Ico_succ_top (by omega:a ≤ a+k),ih (by omega)]
    ring

private lemma kusmin_landau {u:ℕ → ℝ} {a b:ℕ} (hab:a ≤ b) {δ:ℝ}
    (hδ0:0 < δ) (hδ1:δ ≤ 1/2) {k:ℤ}
    (hrange:∀ n ∈ Ico a b,(k:ℝ)+δ ≤ u (n+1)-u n ∧ u (n+1)-u n ≤ (k:ℝ)+1-δ)
    (hmono:∀ n ∈ Ico a (b-1),u (n+1)-u n ≤ u (n+2)-u (n+1)) :
    ‖∑ n ∈ Icc a b,e (u n)‖ ≤ 1+1/δ := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [e_norm]
    positivity
  · let c:ℕ → ℝ := fun n => cotPi (u (n+1)-u n)
    have hshift:∀ n ∈ Ico a b,δ ≤ (u (n+1)-u n)-(k:ℝ) ∧
        (u (n+1)-u n)-(k:ℝ) ≤ 1-δ := by
      intro n hn
      have h := hrange n hn
      constructor <;> linarith
    have hc_eq:∀ n ∈ Ico a b,c n=cotPi ((u (n+1)-u n)-(k:ℝ)) := by
      intro n _
      dsimp only [c]
      rw [← cotPi_add_int ((u (n+1)-u n)-(k:ℝ)) k,sub_add_cancel]
    have hsin:∀ n ∈ Ico a b,Real.sin (Real.pi*(u (n+1)-u n)) ≠ 0 := by
      intro n hn
      have hsh := hshift n hn
      have hpos:0 < Real.sin (Real.pi*((u (n+1)-u n)-(k:ℝ))) :=
        wk (by linarith) (by linarith)
      intro hz
      have hper:Real.sin (Real.pi*((u (n+1)-u n)-(k:ℝ)))=0 := by
        have hrew:Real.pi*((u (n+1)-u n)-(k:ℝ)) =
            Real.pi*(u (n+1)-u n)+(-k:ℤ)*Real.pi := by push_cast; ring
        rw [hrew,Real.sin_add_int_mul_pi,hz]
        simp
      linarith
    have hc_bound:∀ n ∈ Ico a b,|c n| ≤ 1/(2*δ) := by
      intro n hn
      rw [hc_eq n hn]
      exact abs_cotPi_le hδ0 hδ1 (hshift n hn).1 (hshift n hn).2
    have hc_anti:∀ n ∈ Ico a (b-1),c (n+1) ≤ c n := by
      intro n hn
      have hn1:n ∈ Ico a b := by
        simp only [mem_Ico] at hn ⊢; omega
      have hn2:n+1 ∈ Ico a b := by
        simp only [mem_Ico] at hn ⊢; omega
      rw [hc_eq n hn1,hc_eq (n+1) hn2]
      have hm := hmono n hn
      exact zz (by linarith [(hshift n hn1).1]) (by linarith)
        (by linarith [(hshift (n+1) hn2).2])
    have hdouble:(2:ℂ) * ∑ n ∈ Icc a b,e (u n) =
        e (u a)+e (u b) + ∑ n ∈ Ico a b,(e (u (n+1))+e (u n)) := by
      have h1:∑ n ∈ Icc a b,e (u n)=(∑ n ∈ Ico a b,e (u n))+e (u b) := by
        rw [← Finset.sum_Ico_add_eq_sum_Icc hab]
      have h2:∑ n ∈ Icc a b,e (u n)=e (u a) + ∑ n ∈ Ico a b,e (u (n+1)) := by
        have hI:Icc a b=insert a (Ioc a b) := by
          ext x; simp only [mem_Icc,mem_insert,mem_Ioc]; omega
        rw [hI,Finset.sum_insert (by simp)]
        congr 1
        refine Finset.sum_bij (fun x _ => x-1) ?_ ?_ ?_ ?_
        · intro x hx; simp only [mem_Ioc,mem_Ico] at hx ⊢; omega
        · intro x₁ hx₁ x₂ hx₂ heq; simp only [mem_Ioc] at hx₁ hx₂; omega
        · intro y hy
          refine ⟨y+1,?_,by omega⟩
          simp only [mem_Ico,mem_Ioc] at hy ⊢; omega
        · intro x hx; simp only [mem_Ioc] at hx; congr 2; omega
      rw [Finset.sum_add_distrib]
      linear_combination h1+h2
    have hpair:∑ n ∈ Ico a b,(e (u (n+1))+e (u n)) =
        -Complex.I * ∑ n ∈ Ico a b,(c n:ℂ)*(e (u (n+1))-e (u n)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [e_pair_eq_cotPi (hsin n hn)]
      dsimp only [c]
      ring
    rw [hpair,abel_sum_diff c (fun n => e (u n)) hlt] at hdouble
    have hnorm_double:‖(2:ℂ) * ∑ n ∈ Icc a b,e (u n)‖ ≤
        1+1+(|c (b-1)| + |c a| + ∑ n ∈ Ico a (b-1),|c (n+1)-c n|) := by
      rw [hdouble]
      have htr1 := norm_add_le (e (u a)+e (u b))
        (-Complex.I*((c (b-1):ℂ)*e (u b)-(c a:ℂ)*e (u a) -
          ∑ n ∈ Ico a (b-1),((c (n+1)-c n:ℝ):ℂ)*e (u (n+1))))
      have htr2 := norm_add_le (e (u a)) (e (u b))
      rw [e_norm,e_norm] at htr2
      have hnormI:‖(-Complex.I:ℂ)‖ = 1 := by simp
      have hpart:‖-Complex.I*((c (b-1):ℂ)*e (u b)-(c a:ℂ)*e (u a) -
          ∑ n ∈ Ico a (b-1),((c (n+1)-c n:ℝ):ℂ)*e (u (n+1)))‖ ≤
          |c (b-1)| + |c a| + ∑ n ∈ Ico a (b-1),|c (n+1)-c n| := by
        rw [norm_mul,hnormI,one_mul]
        calc
          ‖(c (b-1):ℂ)*e (u b)-(c a:ℂ)*e (u a) -
              ∑ n ∈ Ico a (b-1),((c (n+1)-c n:ℝ):ℂ)*e (u (n+1))‖
              ≤ ‖(c (b-1):ℂ)*e (u b)-(c a:ℂ)*e (u a)‖ +
                ‖∑ n ∈ Ico a (b-1),((c (n+1)-c n:ℝ):ℂ)*e (u (n+1))‖ :=
            norm_sub_le _ _
          _ ≤ (‖(c (b-1):ℂ)*e (u b)‖ + ‖(c a:ℂ)*e (u a)‖) +
                ∑ n ∈ Ico a (b-1),‖((c (n+1)-c n:ℝ):ℂ)*e (u (n+1))‖ := by
            gcongr
            · exact norm_sub_le _ _
            · exact norm_sum_le _ _
          _ = |c (b-1)| + |c a| + ∑ n ∈ Ico a (b-1),|c (n+1)-c n| := by
            simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,e_norm,mul_one]
      linarith
    have htele:∑ n ∈ Ico a (b-1),|c (n+1)-c n| = c a-c (b-1) := by
      have hcongr:∑ n ∈ Ico a (b-1),|c (n+1)-c n| =
          ∑ n ∈ Ico a (b-1),(c n-c (n+1)) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hle := hc_anti n hn
        rw [abs_of_nonpos (sub_nonpos.mpr hle)]
        ring
      rw [hcongr,wp c (by omega)]
    have ha_mem:a ∈ Ico a b := by simp [hlt]
    have hb_mem:b-1 ∈ Ico a b := by simp; omega
    have hca := hc_bound a ha_mem
    have hcb := hc_bound (b-1) hb_mem
    have hca_le:c a ≤ 1/(2*δ) := (abs_le.mp hca).2
    have hcb_ge:-(1/(2*δ)) ≤ c (b-1) := (abs_le.mp hcb).1
    have hnorm2:‖(2:ℂ) * ∑ n ∈ Icc a b,e (u n)‖ = 2 * ‖∑ n ∈ Icc a b,e (u n)‖ := by
      rw [norm_mul]; simp
    have h4:4*(1/(2*δ))=2/δ := by ring
    have h2d:2*(1/δ)=2/δ := by ring
    linarith

private lemma zT {θ:ℕ → ℝ} {a b:ℕ} {lam:ℝ}
    (hstep:∀ n ∈ Ico a (b-1),lam ≤ θ (n+1)-θ n)
    {x y:ℕ} (hx:a ≤ x) (hxy:x ≤ y) (hy:y < b) :
    ((y-x:ℕ):ℝ)*lam ≤ θ y-θ x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hxy
  induction k with
  | zero => simp
  | succ k ih =>
    have hk:x+k ∈ Ico a (b-1) := by simp only [mem_Ico]; omega
    have h1 := hstep (x+k) hk
    have h2 := ih (by omega) (by omega)
    have hsub1:x+(k+1)-x=(x+k-x)+1 := by omega
    rw [hsub1,show x+(k+1)=x+k+1 by omega,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    linarith

private lemma zv {θ:ℕ → ℝ} {a b:ℕ} {lam:ℝ} (hlam:0 < lam)
    (hstep:∀ n ∈ Ico a (b-1),lam ≤ θ (n+1)-θ n)
    {lo hi:ℝ} (hlo:lo ≤ hi) (s:Finset ℕ) (hs:s ⊆ Ico a b)
    (hval:∀ n ∈ s,lo ≤ θ n ∧ θ n ≤ hi) :
    (s.card:ℝ) ≤ (hi-lo)/lam+1 := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
    positivity
  · let m := s.min' hne
    let M := s.max' hne
    have hm_mem:m ∈ s := s.min'_mem hne
    have hM_mem:M ∈ s := s.max'_mem hne
    have hm_Ico := mem_Ico.mp (hs hm_mem)
    have hM_Ico := mem_Ico.mp (hs hM_mem)
    have hmM:m ≤ M := s.min'_le M hM_mem
    have hsub:s ⊆ Icc m M := fun n hn =>
      mem_Icc.mpr ⟨s.min'_le n hn,s.le_max' n hn⟩
    have hcard:s.card ≤ M-m+1 := by
      calc s.card ≤ (Icc m M).card := Finset.card_le_card hsub
        _=M-m+1 := by rw [Nat.card_Icc]; omega
    have hdiff := zT hstep hm_Ico.1 hmM hM_Ico.2
    have hbound:((M-m:ℕ):ℝ)*lam ≤ hi-lo := by
      linarith [(hval m hm_mem).1,(hval M hM_mem).2]
    have hdiv:((M-m:ℕ):ℝ) ≤ (hi-lo)/lam :=
      (le_div_iff₀ hlam).mpr hbound
    have hcardR:(s.card:ℝ) ≤ ((M-m:ℕ):ℝ)+1 := by exact_mod_cast hcard
    linarith

private lemma vdc_second_diff {u:ℕ → ℝ} {a b:ℕ} (hab:a < b) {lam:ℝ}
    (hlam0:0 < lam) (hlam1:lam ≤ 1/4)
    (hstep:∀ n ∈ Ico a (b-1),lam ≤ (u (n+2)-u (n+1))-(u (n+1)-u n)) :
    ‖∑ n ∈ Ico a b,e (u n)‖ ≤
      (((u b-u (b-1))-(u (a+1)-u a))+2)*(5/Real.sqrt lam) := by
  let θ:ℕ → ℝ := fun n => u (n+1)-u n
  have hθstep:∀ n ∈ Ico a (b-1),lam ≤ θ (n+1)-θ n := hstep
  have hθmono:∀ {x y:ℕ},a ≤ x → x ≤ y → y < b → θ x ≤ θ y := by
    intro x y hx hxy hy
    have h := zT hθstep hx hxy hy
    have hnn:0 ≤ ((y-x:ℕ):ℝ)*lam := by positivity
    linarith
  let δ:ℝ := Real.sqrt lam
  have hδ0:0 < δ := Real.sqrt_pos.mpr hlam0
  have hδ1:δ ≤ 1/2 := by
    rw [show (1/2:ℝ)=Real.sqrt (1/4) by norm_num]
    exact Real.sqrt_le_sqrt hlam1
  have hδsq:δ*δ=lam := Real.mul_self_sqrt hlam0.le
  have hdivδ:δ/lam=1/δ := by
    field_simp [hδ0.ne',hlam0.ne']
    linarith
  let K:Finset ℤ := Finset.Icc ⌊θ a⌋ ⌊θ (b-1)⌋
  have hmaps:∀ n ∈ Ico a b,⌊θ n⌋ ∈ K := by
    intro n hn
    rw [mem_Ico] at hn
    rw [mem_Icc]
    exact ⟨Int.floor_mono (hθmono le_rfl hn.1 (by omega)),
      Int.floor_mono (hθmono (by omega) (by omega) (by omega))⟩
  have hpart:∑ n ∈ Ico a b,e (u n) =
      ∑ k ∈ K,∑ n ∈ (Ico a b).filter (fun n => ⌊θ n⌋ = k),e (u n) := by
    exact (Finset.sum_fiberwise_of_maps_to hmaps _).symm
  have hper_k:∀ k ∈ K,
      ‖∑ n ∈ (Ico a b).filter (fun n => ⌊θ n⌋ = k),e (u n)‖ ≤ 5/δ := by
    intro k _
    let Sk := (Ico a b).filter (fun n => ⌊θ n⌋ = k)
    let Sleft := Sk.filter (fun n => θ n < (k:ℝ)+δ)
    let Smid := Sk.filter (fun n => (k:ℝ)+δ ≤ θ n ∧ θ n ≤ (k:ℝ)+1-δ)
    let Sright := Sk.filter (fun n => (k:ℝ)+1-δ < θ n)
    have hsplit:∑ n ∈ Sk,e (u n) =
        (∑ n ∈ Sleft,e (u n))+(∑ n ∈ Smid,e (u n))+(∑ n ∈ Sright,e (u n)) := by
      have hunion:Sk=(Sleft ∪ Smid) ∪ Sright := by
        ext n
        simp only [Sleft,Smid,Sright,mem_union,mem_filter]
        constructor
        · intro hn
          by_cases h1:θ n < (k:ℝ)+δ
          · exact Or.inl (Or.inl ⟨hn,h1⟩)
          · by_cases h2:θ n ≤ (k:ℝ)+1-δ
            · exact Or.inl (Or.inr ⟨hn,not_lt.mp h1,h2⟩)
            · exact Or.inr ⟨hn,not_le.mp h2⟩
        · rintro ((⟨hn,_⟩ | ⟨hn,_⟩) | ⟨hn,_⟩) <;> exact hn
      have hd1:Disjoint Sleft Smid := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
      have hd2:Disjoint (Sleft ∪ Smid) Sright := by
        rw [Finset.disjoint_union_left]
        refine ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith,
          Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith⟩
      rw [hunion,Finset.sum_union hd2,Finset.sum_union hd1]
    have hleft:‖∑ n ∈ Sleft,e (u n)‖ ≤ 1/δ+1 := by
      calc ‖∑ n ∈ Sleft,e (u n)‖
          ≤ ∑ n ∈ Sleft,‖e (u n)‖ := norm_sum_le _ _
        _=(Sleft.card:ℝ) := by simp [e_norm]
        _ ≤ (((k:ℝ)+δ)-(k:ℝ))/lam+1 := by
          apply zv hlam0 hθstep (by linarith) Sleft
          · exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
          · intro n hn
            simp only [Sleft,Sk,mem_filter] at hn
            exact ⟨by rw [← hn.1.2]; exact Int.floor_le (θ n),hn.2.le⟩
        _=1/δ+1 := by rw [add_sub_cancel_left,hdivδ]
    have hright:‖∑ n ∈ Sright,e (u n)‖ ≤ 1/δ+1 := by
      calc ‖∑ n ∈ Sright,e (u n)‖
          ≤ ∑ n ∈ Sright,‖e (u n)‖ := norm_sum_le _ _
        _=(Sright.card:ℝ) := by simp [e_norm]
        _ ≤ (((k:ℝ)+1)-((k:ℝ)+1-δ))/lam+1 := by
          apply zv hlam0 hθstep (by linarith) Sright
          · exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
          · intro n hn
            simp only [Sright,Sk,mem_filter] at hn
            have hlt:θ n < (k:ℝ)+1 := by
              rw [← hn.1.2]; exact Int.lt_floor_add_one (θ n)
            exact ⟨hn.2.le,hlt.le⟩
        _=1/δ+1 := by rw [show (k:ℝ)+1-((k:ℝ)+1-δ)=δ by ring,hdivδ]
    have hmid:‖∑ n ∈ Smid,e (u n)‖ ≤ 2+1/δ := by
      rcases Smid.eq_empty_or_nonempty with hempty | hne
      · rw [hempty,Finset.sum_empty,norm_zero]
        positivity
      · let p := Smid.min' hne
        let q := Smid.max' hne
        have hp_mem:p ∈ Smid := Smid.min'_mem hne
        have hq_mem:q ∈ Smid := Smid.max'_mem hne
        have hp_flt := mem_filter.mp hp_mem
        have hq_flt := mem_filter.mp hq_mem
        have hp_Ico := mem_Ico.mp (mem_filter.mp hp_flt.1).1
        have hq_Ico := mem_Ico.mp (mem_filter.mp hq_flt.1).1
        have hpq:p ≤ q := Smid.min'_le q hq_mem
        have hSmid_eq:Smid=Icc p q := by
          ext n
          constructor
          · intro hn
            exact mem_Icc.mpr ⟨Smid.min'_le n hn,Smid.le_max' n hn⟩
          · intro hn
            rw [mem_Icc] at hn
            have hn_Ico:n ∈ Ico a b := mem_Ico.mpr ⟨le_trans hp_Ico.1 hn.1,lt_of_le_of_lt hn.2 hq_Ico.2⟩
            have hθlo:(k:ℝ)+δ ≤ θ n :=
              le_trans hp_flt.2.1 (hθmono hp_Ico.1 hn.1 (lt_of_le_of_lt hn.2 hq_Ico.2))
            have hθhi:θ n ≤ (k:ℝ)+1-δ :=
              le_trans (hθmono (le_trans hp_Ico.1 hn.1) hn.2 hq_Ico.2) hq_flt.2.2
            have hfl:⌊θ n⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
            simp only [Smid,Sk,mem_filter]
            exact ⟨⟨hn_Ico,hfl⟩,hθlo,hθhi⟩
        rw [hSmid_eq]
        have hkl:‖∑ n ∈ Icc p (q+1),e (u n)‖ ≤ 1+1/δ := by
          apply kusmin_landau (by omega:p ≤ q+1) hδ0 hδ1 (k := k)
          · intro n hn
            rw [mem_Ico] at hn
            have hn_mem:n ∈ Smid := by rw [hSmid_eq,mem_Icc]; omega
            exact (mem_filter.mp hn_mem).2
          · intro n hn
            rw [mem_Ico] at hn
            exact hθmono (by omega) (by omega) (by omega)
        have hsplit1:∑ n ∈ Icc p (q+1),e (u n) =
            (∑ n ∈ Icc p q,e (u n))+e (u (q+1)) := by
          rw [show Icc p (q+1)=insert (q+1) (Icc p q) by
            ext x; simp only [mem_Icc,mem_insert]; omega]
          rw [Finset.sum_insert (by simp),add_comm]
        have htri:‖∑ n ∈ Icc p q,e (u n)‖ ≤
            ‖∑ n ∈ Icc p (q+1),e (u n)‖ + ‖e (u (q+1))‖ := by
          have heq:∑ n ∈ Icc p q,e (u n) =
              (∑ n ∈ Icc p (q+1),e (u n))-e (u (q+1)) := by rw [hsplit1]; ring
          rw [heq]
          exact norm_sub_le _ _
        rw [e_norm] at htri
        linarith
    have h4le:(4:ℝ) ≤ 2/δ := by
      rw [le_div_iff₀ hδ0]
      linarith
    have h5d:1/δ+1/δ+1/δ+2/δ=5/δ := by ring
    have htr_sk:‖∑ n ∈ Sk,e (u n)‖ ≤
        ‖∑ n ∈ Sleft,e (u n)‖ + ‖∑ n ∈ Smid,e (u n)‖ + ‖∑ n ∈ Sright,e (u n)‖ := by
      rw [hsplit]
      have h1 := norm_add_le ((∑ n ∈ Sleft,e (u n))+(∑ n ∈ Smid,e (u n))) (∑ n ∈ Sright,e (u n))
      have h2 := norm_add_le (∑ n ∈ Sleft,e (u n)) (∑ n ∈ Smid,e (u n))
      linarith
    linarith
  have hKcard:(K.card:ℝ) ≤ (θ (b-1)-θ a)+2 := by
    have hfl_le:⌊θ a⌋ ≤ ⌊θ (b-1)⌋ :=
      Int.floor_mono (hθmono le_rfl (by omega) (by omega))
    have hc:(K.card:ℤ) = ⌊θ (b-1)⌋ + 1 - ⌊θ a⌋ := by
      dsimp only [K]
      rw [Int.card_Icc]
      omega
    have hcR:(K.card:ℝ)=(⌊θ (b-1)⌋:ℝ)+1-(⌊θ a⌋:ℝ) := by exact_mod_cast hc
    have h1:(⌊θ (b-1)⌋:ℝ) ≤ θ (b-1) := Int.floor_le _
    have h2:θ a-1 < (⌊θ a⌋:ℝ) := Int.sub_one_lt_floor _
    linarith
  have hθb:θ (b-1)=u b-u (b-1) := by
    dsimp only [θ]
    rw [Nat.sub_add_cancel (by omega:1 ≤ b)]
  calc ‖∑ n ∈ Ico a b,e (u n)‖
      ≤ ∑ k ∈ K,‖∑ n ∈ (Ico a b).filter (fun n => ⌊θ n⌋ = k),e (u n)‖ := by
        rw [hpart]; exact norm_sum_le _ _
    _ ≤ ∑ _k ∈ K,(5/δ) := Finset.sum_le_sum hper_k
    _=(K.card:ℝ)*(5/δ) := by simp
    _ ≤ ((θ (b-1)-θ a)+2)*(5/δ) :=
        mul_le_mul_of_nonneg_right hKcard (by positivity)
    _=(((u b-u (b-1))-(u (a+1)-u a))+2)*(5/Real.sqrt lam) := by
        rw [hθb]

private lemma reciprocal_second_diff (α:ℝ) (n:ℕ) (hn:1 ≤ n) :
    (α/((n+2:ℕ):ℝ)-α/((n+1:ℕ):ℝ)) -
      (α/((n+1:ℕ):ℝ)-α/(n:ℝ)) =
      2*α/((n:ℝ)*((n:ℝ)+1)*((n:ℝ)+2)) := by
  have hn0:(n:ℝ) ≠ 0 := by positivity
  have hn1:(n:ℝ)+1 ≠ 0 := by positivity
  have hn2:(n:ℝ)+2 ≠ 0 := by positivity
  push_cast
  field_simp [hn0,hn1,hn2]
  ring

private lemma reciprocal_exp_sum_bound {α:ℝ} (hα:0 < α) {a b:ℕ}
    (ha:1 ≤ a) (hab:a ≤ b) :
    ‖∑ n ∈ Finset.Icc a b,e (α/(n:ℝ))‖ ≤
      5*Real.sqrt (α*(b:ℝ)*((b:ℝ)+1)*((b:ℝ)+2)/2)/(a:ℝ)^2 +
        11*Real.sqrt ((b:ℝ)*((b:ℝ)+1)*((b:ℝ)+2)/(2*α)) := by
  set B3:ℝ := (b:ℝ)*((b:ℝ)+1)*((b:ℝ)+2)
  have haR:(1:ℝ) ≤ (a:ℝ) := by exact_mod_cast ha
  have habR:(a:ℝ) ≤ (b:ℝ) := by exact_mod_cast hab
  have ha0:(0:ℝ) < (a:ℝ) := by linarith
  have hb0:(0:ℝ) < (b:ℝ) := by linarith
  have hB3_pos:0 < B3 := by dsimp [B3]; positivity
  have hB3_ge:(b:ℝ)^3 ≤ B3 := by
    dsimp [B3]; nlinarith
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp only [Finset.Icc_self,Finset.sum_singleton,e_norm]
    have hprod:(5*Real.sqrt (α*B3/2)/(a:ℝ)^2) *
        (11*Real.sqrt (B3/(2*α))) =
        55*(B3/(2*(a:ℝ)^2)) := by
      have hsq:Real.sqrt (α*B3/2)*Real.sqrt (B3/(2*α))=B3/2 := by
        rw [← Real.sqrt_mul (by positivity)]
        have heq:α*B3/2*(B3/(2*α))=(B3/2)^2 := by field_simp [hα.ne']
        rw [heq,Real.sqrt_sq (by positivity)]
      calc
        (5*Real.sqrt (α*B3/2)/(a:ℝ)^2)*(11*Real.sqrt (B3/(2*α)))
            = 55*(Real.sqrt (α*B3/2)*Real.sqrt (B3/(2*α)))/(a:ℝ)^2 := by ring
        _=55*(B3/2)/(a:ℝ)^2 := by rw [hsq]
        _=55*(B3/(2*(a:ℝ)^2)) := by ring
    have hB3a:(a:ℝ)^2 ≤ B3 := by dsimp [B3]; nlinarith
    have hge1:(1:ℝ) ≤ 55*(B3/(2*(a:ℝ)^2)) := by
      have h1:(1:ℝ) ≤ B3/(a:ℝ)^2 := (one_le_div (by positivity)).mpr hB3a
      have h2:B3/(2*(a:ℝ)^2)=(B3/(a:ℝ)^2)/2 := by ring
      linarith
    have hsum_ge:1 ≤ 5*Real.sqrt (α*B3/2)/(a:ℝ)^2 +
        11*Real.sqrt (B3/(2*α)) := by
      set x := 5*Real.sqrt (α*B3/2)/(a:ℝ)^2
      set y := 11*Real.sqrt (B3/(2*α))
      have hx:0 ≤ x := by positivity
      have hy:0 ≤ y := by positivity
      nlinarith [sq_nonneg (x-y)]
    simpa only [B3,mul_assoc] using hsum_ge
  · set lam:ℝ := 2*α/B3
    have hlam0:0 < lam := by positivity
    by_cases hbig:1/4 < lam
    · have htriv:‖∑ n ∈ Icc a b,e (α/(n:ℝ))‖ ≤ (b:ℝ) := by
        calc ‖∑ n ∈ Icc a b,e (α/(n:ℝ))‖
            ≤ ∑ n ∈ Icc a b,‖e (α/(n:ℝ))‖ := norm_sum_le _ _
          _=((Icc a b).card:ℝ) := by simp [e_norm]
          _ ≤ (b:ℝ) := by
            rw [Nat.card_Icc]
            exact_mod_cast (show b+1-a ≤ b by omega)
      have hα_ge:B3/8 < α := by
        dsimp [lam] at hbig
        rw [div_lt_div_iff₀ (by norm_num) hB3_pos] at hbig
        linarith
      have hsq:B3/4 ≤ Real.sqrt (α*B3/2) := by
        rw [Real.le_sqrt (by positivity) (by positivity)]
        nlinarith
      have hmain:(b:ℝ) ≤ 5*Real.sqrt (α*B3/2)/(a:ℝ)^2 := by
        rw [le_div_iff₀ (by positivity)]
        have hab2:(a:ℝ)^2 ≤ (b:ℝ)^2 := by nlinarith
        have hba:(b:ℝ)*(a:ℝ)^2 ≤ (b:ℝ)^3 := by nlinarith
        nlinarith
      have h2nd:0 ≤ 11*Real.sqrt (B3/(2*α)) := by positivity
      have hres:‖∑ n ∈ Icc a b,e (α/(n:ℝ))‖ ≤
          5*Real.sqrt (α*B3/2)/(a:ℝ)^2+11*Real.sqrt (B3/(2*α)) := by
        linarith
      simpa only [B3,mul_assoc] using hres
    · push Not at hbig
      have hstep:∀ n ∈ Ico a (b-1),
          lam ≤ (α/((n+2:ℕ):ℝ)-α/((n+1:ℕ):ℝ)) -
            (α/((n+1:ℕ):ℝ)-α/(n:ℝ)) := by
        intro n hn
        rw [mem_Ico] at hn
        rw [reciprocal_second_diff α n (by omega)]
        dsimp only [lam,B3]
        have hn_pos:(0:ℝ) < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
        have hnb:(n:ℝ) ≤ (b:ℝ) := by exact_mod_cast (show n ≤ b by omega)
        have hden:(n:ℝ)*((n:ℝ)+1)*((n:ℝ)+2) ≤
            (b:ℝ)*((b:ℝ)+1)*((b:ℝ)+2) := by
          have h1:(n:ℝ) ≤ (b:ℝ) := hnb
          have h2:(n:ℝ)+1 ≤ (b:ℝ)+1 := by linarith
          have h3:(n:ℝ)+2 ≤ (b:ℝ)+2 := by linarith
          gcongr
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      have hvdc := vdc_second_diff (u := fun n => α/(n:ℝ)) hlt hlam0 hbig hstep
      have hsplit:∑ n ∈ Icc a b,e (α/(n:ℝ)) =
          (∑ n ∈ Ico a b,e (α/(n:ℝ)))+e (α/(b:ℝ)) := by
        rw [← Finset.sum_Ico_add_eq_sum_Icc hab]
      have htri:‖∑ n ∈ Icc a b,e (α/(n:ℝ))‖ ≤
          ‖∑ n ∈ Ico a b,e (α/(n:ℝ))‖ + 1 := by
        rw [hsplit]
        exact (norm_add_le _ _).trans (by rw [e_norm])
      have hvar:(α/(b:ℝ)-α/((b-1:ℕ):ℝ)) -
          (α/((a+1:ℕ):ℝ)-α/(a:ℝ)) ≤ α/(a:ℝ)^2 := by
        have hb1:(b-1:ℕ) < b := by omega
        have hb1pos:(0:ℝ) < ((b-1:ℕ):ℝ) := by exact_mod_cast (show 0 < b-1 by omega)
        have hfirst:α/(b:ℝ)-α/((b-1:ℕ):ℝ) ≤ 0 := by
          have:α/(b:ℝ) ≤ α/((b-1:ℕ):ℝ) :=
            div_le_div_of_nonneg_left hα.le hb1pos (by exact_mod_cast hb1.le)
          linarith
        have hsecond:α/(a:ℝ)-α/((a+1:ℕ):ℝ) ≤ α/(a:ℝ)^2 := by
          have ha0:(a:ℝ) ≠ 0 := by positivity
          have ha1:(a:ℝ)+1 ≠ 0 := by positivity
          have heq:α/(a:ℝ)-α/((a+1:ℕ):ℝ)=α/((a:ℝ)*((a:ℝ)+1)) := by
            push_cast; field_simp [ha0,ha1]; ring
          rw [heq]
          exact div_le_div_of_nonneg_left hα.le (by positivity) (by nlinarith)
        linarith
      have hsqrt_inv:1/Real.sqrt lam=Real.sqrt (B3/(2*α)) := by
        dsimp only [lam]
        rw [Real.sqrt_div (by positivity),one_div_div,← Real.sqrt_div (by positivity)]
      have h1le:(1:ℝ) ≤ 1/Real.sqrt lam := by
        rw [one_le_div (Real.sqrt_pos.mpr hlam0)]
        have:Real.sqrt lam ≤ Real.sqrt (1/4) := Real.sqrt_le_sqrt hbig
        have h14:Real.sqrt (1/4:ℝ)=1/2 := by norm_num
        linarith
      have hterm1:(α/(a:ℝ)^2)*(5/Real.sqrt lam) =
          5*Real.sqrt (α*B3/2)/(a:ℝ)^2 := by
        rw [show (5:ℝ)/Real.sqrt lam=5*(1/Real.sqrt lam) by ring,hsqrt_inv]
        have hsq:α*Real.sqrt (B3/(2*α))=Real.sqrt (α*B3/2) := by
          calc α*Real.sqrt (B3/(2*α))
              = Real.sqrt (α^2)*Real.sqrt (B3/(2*α)) := by rw [Real.sqrt_sq hα.le]
            _=Real.sqrt (α^2*(B3/(2*α))) := (Real.sqrt_mul (sq_nonneg α) _).symm
            _=Real.sqrt (α*B3/2) := by congr 1; field_simp [hα.ne']
        calc
          α/(a:ℝ)^2*(5*Real.sqrt (B3/(2*α)))
              = 5*(α*Real.sqrt (B3/(2*α)))/(a:ℝ)^2 := by ring
          _=5*Real.sqrt (α*B3/2)/(a:ℝ)^2 := by rw [hsq]
      have hres:‖∑ n ∈ Icc a b,e (α/(n:ℝ))‖ ≤
          5*Real.sqrt (α*B3/2)/(a:ℝ)^2+11*Real.sqrt (B3/(2*α)) := by
        have hmul:(((α/(b:ℝ)-α/((b-1:ℕ):ℝ)) -
            (α/((a+1:ℕ):ℝ)-α/(a:ℝ)))+2)*(5/Real.sqrt lam) ≤
            (α/(a:ℝ)^2+2)*(5/Real.sqrt lam) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have h10:(α/(a:ℝ)^2+2)*(5/Real.sqrt lam) =
            (α/(a:ℝ)^2)*(5/Real.sqrt lam)+10*(1/Real.sqrt lam) := by ring
        have hexp:(α/(a:ℝ)^2+2)*(5/Real.sqrt lam)+1 ≤
            (α/(a:ℝ)^2)*(5/Real.sqrt lam)+11*(1/Real.sqrt lam) := by
          linarith
        rw [hterm1,hsqrt_inv] at hexp
        linarith
      simpa only [B3,mul_assoc] using hres

private lemma wf {α:ℝ} (hα:0 < α) {A B a b:ℕ}
    (hA:1 ≤ A) (ha:A ≤ a) (hb:b ≤ B) :
    ‖∑ n ∈ Finset.Icc a b,e (α/(n:ℝ))‖ ≤
      5*Real.sqrt (α*(B:ℝ)*((B:ℝ)+1)*((B:ℝ)+2)/2)/(A:ℝ)^2 +
        11*Real.sqrt ((B:ℝ)*((B:ℝ)+1)*((B:ℝ)+2)/(2*α)) := by
  by_cases hab:a ≤ b
  · have h := reciprocal_exp_sum_bound hα (le_trans hA ha) hab
    have hApos:(0:ℝ) < (A:ℝ) := by exact_mod_cast (show 0 < A by omega)
    have haR:(A:ℝ) ≤ (a:ℝ) := by exact_mod_cast ha
    have hbR:(b:ℝ) ≤ (B:ℝ) := by exact_mod_cast hb
    have hB3:(b:ℝ)*((b:ℝ)+1)*((b:ℝ)+2) ≤
        (B:ℝ)*((B:ℝ)+1)*((B:ℝ)+2) := by gcongr
    have h1:5*Real.sqrt (α*(b:ℝ)*((b:ℝ)+1)*((b:ℝ)+2)/2)/(a:ℝ)^2 ≤
        5*Real.sqrt (α*(B:ℝ)*((B:ℝ)+1)*((B:ℝ)+2)/2)/(A:ℝ)^2 := by
      have hnum:α*(b:ℝ)*((b:ℝ)+1)*((b:ℝ)+2)/2 ≤
          α*(B:ℝ)*((B:ℝ)+1)*((B:ℝ)+2)/2 := by
        have:α*((b:ℝ)*((b:ℝ)+1)*((b:ℝ)+2)) ≤
            α*((B:ℝ)*((B:ℝ)+1)*((B:ℝ)+2)) :=
          mul_le_mul_of_nonneg_left hB3 hα.le
        linarith
      have hsq := Real.sqrt_le_sqrt hnum
      have hsq2:(A:ℝ)^2 ≤ (a:ℝ)^2 := by gcongr
      exact div_le_div₀ (by positivity) (by linarith) (by positivity) hsq2
    have h2:11*Real.sqrt ((b:ℝ)*((b:ℝ)+1)*((b:ℝ)+2)/(2*α)) ≤
        11*Real.sqrt ((B:ℝ)*((B:ℝ)+1)*((B:ℝ)+2)/(2*α)) := by
      have hnum := div_le_div_of_nonneg_right hB3 (by positivity:(0:ℝ) ≤ 2*α)
      linarith [Real.sqrt_le_sqrt hnum]
    linarith
  · have hemp:Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
    rw [hemp,Finset.sum_empty,norm_zero]
    positivity

private lemma abel_log_bound {a b:ℕ} (ha:1 ≤ a) (f:ℕ → ℂ) {B:ℝ} (hB:0 ≤ B)
    (hpref:∀ b' ∈ Icc a b,‖∑ n ∈ Icc a b',f n‖ ≤ B) :
    ‖∑ n ∈ Icc a b,((Real.log (n:ℝ):ℝ):ℂ)*f n‖ ≤ 2*Real.log (b:ℝ)*B := by
  by_cases hab:a ≤ b
  · let S:ℕ → ℂ := fun m => ∑ n ∈ Icc a m,f n
    have hid:∑ n ∈ Icc a b,((Real.log (n:ℝ):ℝ):ℂ)*f n =
        ((Real.log (b:ℝ):ℝ):ℂ)*S b -
          ∑ n ∈ Ico a b,((Real.log ((n+1:ℕ):ℝ)-Real.log (n:ℝ):ℝ):ℂ)*S n := by
      clear hpref
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hab
      induction k with
      | zero => simp [S]
      | succ k ih =>
        have hIcc:Icc a (a+(k+1))=insert (a+k+1) (Icc a (a+k)) := by
          ext x; simp only [mem_Icc,mem_insert]; omega
        have hnot:a+k+1 ∉ Icc a (a+k) := by simp
        rw [hIcc,Finset.sum_insert hnot,ih (by omega)]
        rw [show a+(k+1)=(a+k)+1 by omega,
          Finset.sum_Ico_succ_top (by omega:a ≤ a+k)]
        have hSsucc:S (a+k+1)=S (a+k)+f (a+k+1) := by
          dsimp only [S]
          rw [show Icc a (a+k+1)=insert (a+k+1) (Icc a (a+k)) by
            ext x; simp only [mem_Icc,mem_insert]; omega,
            Finset.sum_insert hnot,add_comm]
        rw [hSsucc]
        push_cast
        ring
    rw [hid]
    have hlogb_nn:0 ≤ Real.log (b:ℝ) := Real.log_nonneg (by exact_mod_cast (le_trans ha hab))
    have hloga_nn:0 ≤ Real.log (a:ℝ) := Real.log_nonneg (by exact_mod_cast ha)
    have hSb:‖((Real.log (b:ℝ):ℝ):ℂ)*S b‖ ≤ Real.log (b:ℝ)*B := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hlogb_nn]
      exact mul_le_mul_of_nonneg_left (hpref b (mem_Icc.mpr ⟨hab,le_rfl⟩)) hlogb_nn
    have hsum:‖∑ n ∈ Ico a b,((Real.log ((n+1:ℕ):ℝ)-Real.log (n:ℝ):ℝ):ℂ)*S n‖ ≤
        (Real.log (b:ℝ)-Real.log (a:ℝ))*B := by
      calc ‖∑ n ∈ Ico a b,((Real.log ((n+1:ℕ):ℝ)-Real.log (n:ℝ):ℝ):ℂ)*S n‖
          ≤ ∑ n ∈ Ico a b,‖((Real.log ((n+1:ℕ):ℝ)-Real.log (n:ℝ):ℝ):ℂ)*S n‖ :=
            norm_sum_le _ _
        _ ≤ ∑ n ∈ Ico a b,(Real.log ((n+1:ℕ):ℝ)-Real.log (n:ℝ))*B := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [mem_Ico] at hn
          have hd_nn:0 ≤ Real.log ((n+1:ℕ):ℝ)-Real.log (n:ℝ) := by
            have h1:Real.log (n:ℝ) ≤ Real.log ((n+1:ℕ):ℝ) :=
              Real.log_le_log (by exact_mod_cast (show 0 < n by omega))
                (by exact_mod_cast (show n ≤ n+1 by omega))
            linarith
          rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd_nn]
          exact mul_le_mul_of_nonneg_left (hpref n (mem_Icc.mpr ⟨hn.1,hn.2.le⟩)) hd_nn
        _=(∑ n ∈ Ico a b,(Real.log ((n+1:ℕ):ℝ)-Real.log (n:ℝ)))*B := by
          rw [Finset.sum_mul]
        _=(Real.log (b:ℝ)-Real.log (a:ℝ))*B := by
          have ht := wp (fun n => -Real.log (n:ℝ)) hab
          have heq:∑ n ∈ Ico a b,(Real.log ((n+1:ℕ):ℝ)-Real.log (n:ℝ)) =
              ∑ n ∈ Ico a b,(-Real.log (n:ℝ) - -Real.log ((n+1:ℕ):ℝ)) := by
            refine Finset.sum_congr rfl fun _ _ => by ring
          rw [heq,ht]
          ring
    have htri := norm_sub_le (((Real.log (b:ℝ):ℝ):ℂ)*S b)
      (∑ n ∈ Ico a b,((Real.log ((n+1:ℕ):ℝ)-Real.log (n:ℝ):ℝ):ℂ)*S n)
    have hlogaB:0 ≤ Real.log (a:ℝ)*B := mul_nonneg hloga_nn hB
    linarith
  · have hemp:Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
    rw [hemp,Finset.sum_empty,norm_zero]
    have hlogb_nn:0 ≤ Real.log (b:ℝ) := by
      rcases Nat.eq_zero_or_pos b with rfl | hbpos
      · simp
      · exact Real.log_nonneg (by exact_mod_cast hbpos)
    positivity

private lemma harmonic_le_log_add_one (X:ℕ) (hX:1 ≤ X) :
    ∑ m ∈ Icc 1 X,(1/(m:ℝ)) ≤ Real.log (X:ℝ)+1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hX
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep:Icc 1 (1+(k+1))=insert (1+k+1) (Icc 1 (1+k)) := by
      ext x; simp only [mem_Icc,mem_insert]; omega
    rw [hstep,Finset.sum_insert (by simp)]
    have hih := ih (by omega)
    set n:ℕ := 1+k
    have hn:(0:ℝ) < (n:ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (show (0:ℝ) < (n:ℝ)/((n:ℝ)+1) by positivity)
    rw [Real.log_div hn.ne' (by positivity)] at hlog
    have hdiff:1/((n:ℝ)+1) ≤ Real.log ((n:ℝ)+1)-Real.log (n:ℝ) := by
      have heq:(n:ℝ)/((n:ℝ)+1)-1 = -(1/((n:ℝ)+1)) := by
        field_simp [show (n:ℝ)+1 ≠ 0 by positivity]; ring
      linarith
    have hcast:((1+k+1:ℕ):ℝ)=(n:ℝ)+1 := by dsimp [n]; push_cast; ring
    have hcast2:((1+(k+1):ℕ):ℝ)=(n:ℝ)+1 := by dsimp [n]; push_cast; ring
    rw [hcast,hcast2]
    linarith

private lemma sum_divisors_sq_le (X:ℕ) (hX:1 ≤ X) :
    ∑ n ∈ Icc 1 X,((n.divisors.card:ℝ)^2) ≤ (X:ℝ)*(Real.log (X:ℝ)+1)^3 := by
  let S := Icc 1 X
  let Q := ((S ×ˢ S) ×ˢ (S ×ˢ S)).filter
    (fun q => q.1.1*q.1.2*q.2.1*q.2.2 ≤ X)
  have hcard_le:∑ n ∈ S,n.divisors.card^2 ≤ Q.card := by
    let T := S.sigma (fun n => n.divisors ×ˢ n.divisors)
    have hT_card:T.card = ∑ n ∈ S,n.divisors.card^2 := by
      dsimp only [T]
      rw [Finset.card_sigma]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.card_product,sq]
    rw [← hT_card]
    let φ:Sigma (fun _:ℕ => ℕ × ℕ) → (ℕ × ℕ) × (ℕ × ℕ) := fun x =>
      let n := x.1
      let a := x.2.1
      let b := x.2.2
      let g := Nat.gcd a b
      ((g,a/g),(b/g,n/Nat.lcm a b))
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro x hx
      rcases x with ⟨n,⟨a,b⟩⟩
      simp only [Finset.mem_coe,T,Finset.mem_sigma,Finset.mem_product,Nat.mem_divisors] at hx
      obtain ⟨hnS,⟨han,hn0⟩,⟨hbn,_⟩⟩ := hx
      have hn1:1 ≤ n := (mem_Icc.mp hnS).1
      have hnX:n ≤ X := (mem_Icc.mp hnS).2
      have ha0:0 < a := Nat.pos_of_dvd_of_pos han (by omega)
      have hb0:0 < b := Nat.pos_of_dvd_of_pos hbn (by omega)
      have hg0:0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha0
      have hga:Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b
      have hgb:Nat.gcd a b ∣ b := Nat.gcd_dvd_right a b
      have hlcm_dvd:Nat.lcm a b ∣ n := Nat.lcm_dvd han hbn
      have hlcm_pos:0 < Nat.lcm a b := Nat.lcm_pos ha0 hb0
      have hprod_lcm:Nat.gcd a b*(a/Nat.gcd a b)*(b/Nat.gcd a b)=Nat.lcm a b := by
        have h1:Nat.gcd a b*(a/Nat.gcd a b)=a := Nat.mul_div_cancel' hga
        have h2:Nat.gcd a b*Nat.lcm a b=a*b := Nat.gcd_mul_lcm a b
        have h3:Nat.gcd a b*(a*(b/Nat.gcd a b))=a*b := by
          rw [mul_left_comm,Nat.mul_div_cancel' hgb]
        rw [h1]
        exact Nat.eq_of_mul_eq_mul_left hg0 (by rw [h3,h2])
      have hprod_n:Nat.gcd a b*(a/Nat.gcd a b)*(b/Nat.gcd a b)*(n/Nat.lcm a b)=n := by
        rw [hprod_lcm,Nat.mul_div_cancel' hlcm_dvd]
      have ha_le:a ≤ X := le_trans (Nat.le_of_dvd (by omega) han) hnX
      have hb_le:b ≤ X := le_trans (Nat.le_of_dvd (by omega) hbn) hnX
      simp only [Finset.mem_coe,Q,φ,mem_filter,mem_product,S,mem_Icc]
      refine ⟨⟨⟨⟨hg0,le_trans (Nat.gcd_le_left b ha0) ha_le⟩,
        ⟨Nat.div_pos (Nat.gcd_le_left b ha0) hg0,le_trans (Nat.div_le_self _ _) ha_le⟩⟩,
        ⟨⟨Nat.div_pos (Nat.gcd_le_right a hb0) hg0,le_trans (Nat.div_le_self _ _) hb_le⟩,
        ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hlcm_dvd) hlcm_pos,
          le_trans (Nat.div_le_self _ _) hnX⟩⟩⟩,?_⟩
      rw [hprod_n]
      exact hnX
    · intro x₁ hx₁ x₂ hx₂ heq
      rcases x₁ with ⟨n₁,⟨a₁,b₁⟩⟩
      rcases x₂ with ⟨n₂,⟨a₂,b₂⟩⟩
      simp only [Finset.mem_coe,T,Finset.mem_sigma,Finset.mem_product,Nat.mem_divisors] at hx₁ hx₂
      obtain ⟨_,⟨ha₁,_⟩,⟨hb₁,_⟩⟩ := hx₁
      obtain ⟨_,⟨ha₂,_⟩,⟨hb₂,_⟩⟩ := hx₂
      simp only [φ,Prod.mk.injEq] at heq
      obtain ⟨⟨hg,ha'⟩,⟨hb',hc'⟩⟩ := heq
      have hga₁:Nat.gcd a₁ b₁*(a₁/Nat.gcd a₁ b₁)=a₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left a₁ b₁)
      have hga₂:Nat.gcd a₂ b₂*(a₂/Nat.gcd a₂ b₂)=a₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_left a₂ b₂)
      have hgb₁:Nat.gcd a₁ b₁*(b₁/Nat.gcd a₁ b₁)=b₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_right a₁ b₁)
      have hgb₂:Nat.gcd a₂ b₂*(b₂/Nat.gcd a₂ b₂)=b₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right a₂ b₂)
      have ha_eq:a₁=a₂ := by rw [← hga₁,← hga₂,ha',hg]
      have hb_eq:b₁=b₂ := by rw [← hgb₁,← hgb₂,hb',hg]
      subst ha_eq; subst hb_eq
      have hn₁:Nat.lcm a₁ b₁*(n₁/Nat.lcm a₁ b₁)=n₁ :=
        Nat.mul_div_cancel' (Nat.lcm_dvd ha₁ hb₁)
      have hn₂:Nat.lcm a₁ b₁*(n₂/Nat.lcm a₁ b₁)=n₂ :=
        Nat.mul_div_cancel' (Nat.lcm_dvd ha₂ hb₂)
      have hn_eq:n₁=n₂ := by rw [← hn₁,← hn₂,hc']
      subst hn_eq
      rfl
  have hQ_card:Q.card = ∑ g ∈ S,∑ a ∈ S,∑ b ∈ S,(X/(g*a*b)) := by
    have hstep1:Q.card = ∑ g ∈ S,∑ a ∈ S,∑ b ∈ S,
        (S.filter (fun c => g*a*b*c ≤ X)).card := by
      dsimp only [Q]
      rw [Finset.card_filter]
      simp_rw [Finset.sum_product,Finset.card_filter]
    rw [hstep1]
    refine Finset.sum_congr rfl fun g hg => Finset.sum_congr rfl fun a ha =>
      Finset.sum_congr rfl fun b hb => ?_
    have hg0:0 < g := (mem_Icc.mp hg).1
    have ha0:0 < a := (mem_Icc.mp ha).1
    have hb0:0 < b := (mem_Icc.mp hb).1
    have hp0:0 < g*a*b := Nat.mul_pos (Nat.mul_pos hg0 ha0) hb0
    have hflt:S.filter (fun c => g*a*b*c ≤ X)=Icc 1 (X/(g*a*b)) := by
      ext c
      simp only [S,mem_filter,mem_Icc]
      constructor
      · intro ⟨⟨hc1,_⟩,hmul⟩
        exact ⟨hc1,(Nat.le_div_iff_mul_le hp0).mpr (by rwa [mul_comm])⟩
      · intro ⟨hc1,hcdiv⟩
        have hmul:g*a*b*c ≤ X := by
          rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp0).mp hcdiv
        exact ⟨⟨hc1,le_trans (Nat.le_mul_of_pos_left c hp0) hmul⟩,hmul⟩
    rw [hflt,Nat.card_Icc,Nat.add_sub_cancel]
  have hcard_R:(∑ n ∈ S,((n.divisors.card:ℝ)^2)) ≤
      ∑ g ∈ S,∑ a ∈ S,∑ b ∈ S,((X/(g*a*b):ℕ):ℝ) := by
    exact_mod_cast (hcard_le.trans hQ_card.le)
  calc ∑ n ∈ S,((n.divisors.card:ℝ)^2)
      ≤ ∑ g ∈ S,∑ a ∈ S,∑ b ∈ S,((X/(g*a*b):ℕ):ℝ) := hcard_R
    _ ≤ ∑ g ∈ S,∑ a ∈ S,∑ b ∈ S,((X:ℝ)*(1/(g:ℝ))*(1/(a:ℝ))*(1/(b:ℝ))) := by
      refine Finset.sum_le_sum fun g hg => Finset.sum_le_sum fun a ha =>
        Finset.sum_le_sum fun b hb => ?_
      have hg0:(0:ℝ) < g := by exact_mod_cast (mem_Icc.mp hg).1
      have ha0:(0:ℝ) < a := by exact_mod_cast (mem_Icc.mp ha).1
      have hb0:(0:ℝ) < b := by exact_mod_cast (mem_Icc.mp hb).1
      have hdiv:((X/(g*a*b):ℕ):ℝ) ≤ (X:ℝ)/((g*a*b:ℕ):ℝ) :=
        Nat.cast_div_le
      have heq:(X:ℝ)/((g*a*b:ℕ):ℝ) =
          (X:ℝ)*(1/(g:ℝ))*(1/(a:ℝ))*(1/(b:ℝ)) := by
        push_cast; field_simp [hg0.ne',ha0.ne',hb0.ne']
      linarith
    _=(X:ℝ)*(∑ m ∈ S,(1/(m:ℝ)))^3 := by
      have h1:∀ g ∈ S,∑ a ∈ S,∑ b ∈ S,((X:ℝ)*(1/(g:ℝ))*(1/(a:ℝ))*(1/(b:ℝ))) =
          (X:ℝ)*(1/(g:ℝ))*(∑ m ∈ S,(1/(m:ℝ)))^2 := by
        intro g _
        calc ∑ a ∈ S,∑ b ∈ S,((X:ℝ)*(1/(g:ℝ))*(1/(a:ℝ))*(1/(b:ℝ)))
            = ∑ a ∈ S,((X:ℝ)*(1/(g:ℝ))*(1/(a:ℝ))) * ∑ b ∈ S,(1/(b:ℝ)) := by
              refine Finset.sum_congr rfl fun a _ => by rw [← Finset.mul_sum]
          _=(∑ a ∈ S,((X:ℝ)*(1/(g:ℝ)))*(1/(a:ℝ))) * ∑ b ∈ S,(1/(b:ℝ)) := by
              rw [← Finset.sum_mul]
          _=((X:ℝ)*(1/(g:ℝ)) * ∑ a ∈ S,(1/(a:ℝ))) * ∑ b ∈ S,(1/(b:ℝ)) := by
              rw [← Finset.mul_sum]
          _=(X:ℝ)*(1/(g:ℝ))*(∑ m ∈ S,(1/(m:ℝ)))^2 := by ring
      rw [Finset.sum_congr rfl h1,← Finset.sum_mul]
      have h2:∑ g ∈ S,(X:ℝ)*(1/(g:ℝ))=(X:ℝ) * ∑ g ∈ S,(1/(g:ℝ)) := by
        rw [← Finset.mul_sum]
      rw [h2]; ring
    _ ≤ (X:ℝ)*(Real.log (X:ℝ)+1)^3 := by
      have hH := harmonic_le_log_add_one X hX
      have hHnn:0 ≤ ∑ m ∈ S,(1/(m:ℝ)) := Finset.sum_nonneg fun _ _ => by positivity
      gcongr

private noncomputable def wK (U V m:ℕ):ℝ :=
  ∑ a ∈ m.divisors with a ≤ U ∧ m/a ≤ V,Λ a*(μ (m/a):ℝ)

private noncomputable def wI (V n:ℕ):ℝ :=
  ∑ c ∈ n.divisors with V < c,(μ c:ℝ)

private lemma zs (n:ℕ):|(μ n:ℝ)| ≤ 1 := by
  have h:|μ n| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
  exact_mod_cast h

private lemma sum_moebius_divisors_real (n:ℕ) :
    ∑ d ∈ n.divisors,(μ d:ℝ)=if n=1 then 1 else 0 := by
  have h := congrArg (fun f:ArithmeticFunction ℤ => f n) ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.mul_apply,ArithmeticFunction.one_apply,
    ArithmeticFunction.natCoe_apply] at h
  have hZ:∑ d ∈ n.divisors,μ d=if n=1 then 1 else 0 := by
    rw [← h,Nat.sum_divisorsAntidiagonal (fun a b => μ a*((ArithmeticFunction.zeta b:ℕ):ℤ))]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_pos:0 < n/d := by
      have ⟨hdvd,hn0⟩ := Nat.mem_divisors.mp hd
      exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd)
        (Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn0))
    simp [ArithmeticFunction.zeta_apply,hd_pos.ne']
  have hR:((∑ d ∈ n.divisors,μ d:ℤ):ℝ)=((if n=1 then (1:ℤ) else 0:ℤ):ℝ) := by
    rw [hZ]
  simpa using hR

private lemma vaughanC_abs_le (U V m:ℕ):|wK U V m| ≤ Real.log (m:ℝ) := by
  calc |wK U V m|
      ≤ ∑ a ∈ m.divisors with a ≤ U ∧ m/a ≤ V,|Λ a*(μ (m/a):ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ m.divisors with a ≤ U ∧ m/a ≤ V,Λ a := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [abs_mul,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      calc Λ a * |(μ (m/a):ℝ)| ≤ Λ a*1 :=
            mul_le_mul_of_nonneg_left (zs _)
              ArithmeticFunction.vonMangoldt_nonneg
        _=Λ a := mul_one _
    _ ≤ ∑ a ∈ m.divisors,Λ a :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _=Real.log (m:ℝ) := ArithmeticFunction.vonMangoldt_sum

private lemma vaughanB_abs_le (V n:ℕ):|wI V n| ≤ (n.divisors.card:ℝ) := by
  calc |wI V n|
      ≤ ∑ c ∈ n.divisors with V < c,|(μ c:ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c ∈ n.divisors with V < c,(1:ℝ) :=
        Finset.sum_le_sum fun c _ => zs c
    _ ≤ ∑ _c ∈ n.divisors,(1:ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by norm_num)
    _=(n.divisors.card:ℝ) := by simp

private lemma wJ {V n:ℕ} (hn:n ≤ V):wI V n=0 := by
  dsimp only [wI]
  refine Finset.sum_eq_zero fun c hc => ?_
  rw [mem_filter,Nat.mem_divisors] at hc
  have hle:c ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hc.1.2) hc.1.1
  omega

private lemma vaughan_identity (U V d:ℕ) (hd:U < d) :
    Λ d =
      (∑ m ∈ d.divisors with m ≤ V,(μ m:ℝ)*Real.log ((d/m:ℕ):ℝ)) -
      (∑ m ∈ d.divisors with m ≤ U*V,wK U V m) +
      (∑ m ∈ d.divisors with U < m,Λ m*wI V (d/m)) := by
  have hd0:d ≠ 0 := by omega
  have hB_split:∀ m ∈ d.divisors,
      wI V (d/m) =
        (if d/m=1 then (1:ℝ) else 0) - ∑ c ∈ (d/m).divisors with c ≤ V,(μ c:ℝ) := by
    intro m _
    have hsum := sum_moebius_divisors_real (d/m)
    have hpart := Finset.sum_filter_add_sum_filter_not (d/m).divisors (fun c => c ≤ V)
      (fun c => (μ c:ℝ))
    have hgt:((d/m).divisors.filter fun c => ¬c ≤ V) =
        (d/m).divisors.filter fun c => V < c := by
      ext c; simp only [mem_filter,not_le]
    rw [hgt] at hpart
    dsimp only [wI]
    linarith
  have hT3_eq:∑ m ∈ d.divisors with U < m,Λ m*wI V (d/m) =
      Λ d - ∑ m ∈ d.divisors with U < m,Λ m * ∑ c ∈ (d/m).divisors with c ≤ V,(μ c:ℝ) := by
    have hcongr:∑ m ∈ d.divisors with U < m,Λ m*wI V (d/m) =
        ∑ m ∈ d.divisors with U < m,
          (Λ m*(if d/m=1 then (1:ℝ) else 0) -
            Λ m * ∑ c ∈ (d/m).divisors with c ≤ V,(μ c:ℝ)) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [hB_split m (mem_filter.mp hm).1,mul_sub]
    rw [hcongr,Finset.sum_sub_distrib]
    congr 1
    have hd_mem:d ∈ d.divisors.filter (U < ·) := by
      rw [mem_filter,Nat.mem_divisors]
      exact ⟨⟨dvd_refl d,hd0⟩,hd⟩
    rw [Finset.sum_eq_single d]
    · simp [Nat.div_self (Nat.pos_of_ne_zero hd0)]
    · intro m hm hne
      rw [mem_filter,Nat.mem_divisors] at hm
      have hdiv_ne:d/m ≠ 1 := by
        intro h1
        have hmul:m*(d/m)=d := Nat.mul_div_cancel' hm.1.1
        rw [h1,mul_one] at hmul
        exact hne hmul
      simp [hdiv_ne]
    · intro h; exact absurd hd_mem h

  let P_all := (d.divisors.filter (· ≤ V)).sigma (fun c => (d/c).divisors)
  let P_gt := (d.divisors.filter (U < ·)).sigma (fun m => (d/m).divisors.filter (· ≤ V))
  let P_C := (d.divisors.filter (· ≤ U*V)).sigma
    (fun r => r.divisors.filter (fun m => m ≤ U ∧ r/m ≤ V))
  have hPall_sum:∑ x ∈ P_all,Λ x.2*(μ x.1:ℝ) =
      ∑ c ∈ d.divisors with c ≤ V,(μ c:ℝ)*Real.log ((d/c:ℕ):ℝ) := by
    dsimp only [P_all]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← ArithmeticFunction.vonMangoldt_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by ring
  have hPgt_sum:∑ x ∈ P_gt,Λ x.1*(μ x.2:ℝ) =
      ∑ m ∈ d.divisors with U < m,Λ m * ∑ c ∈ (d/m).divisors with c ≤ V,(μ c:ℝ) := by
    dsimp only [P_gt]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun m _ => by rw [Finset.mul_sum]
  have hPC_sum:∑ x ∈ P_C,Λ x.2*(μ (x.1/x.2):ℝ) =
      ∑ r ∈ d.divisors with r ≤ U*V,wK U V r := by
    dsimp only [P_C,wK]
    rw [Finset.sum_sigma]
  have hsplit_all:∑ x ∈ P_all,Λ x.2*(μ x.1:ℝ) =
      (∑ x ∈ P_all with U < x.2,Λ x.2*(μ x.1:ℝ)) +
      (∑ x ∈ P_all with x.2 ≤ U,Λ x.2*(μ x.1:ℝ)) := by
    have h := (Finset.sum_filter_add_sum_filter_not P_all (fun x => U < x.2)
      (fun x => Λ x.2*(μ x.1:ℝ))).symm
    have hle:(P_all.filter fun x => ¬U < x.2)=P_all.filter fun x => x.2 ≤ U := by
      ext x; simp only [mem_filter,not_lt]
    rw [hle] at h
    exact h
  have hbij_gt:∑ x ∈ P_all with U < x.2,Λ x.2*(μ x.1:ℝ) =
      ∑ x ∈ P_gt,Λ x.1*(μ x.2:ℝ) := by
    refine Finset.sum_bij (fun x _ => ⟨x.2,x.1⟩) ?_ ?_ ?_ ?_
    · intro ⟨c,m⟩ hx
      simp only [P_all,P_gt,mem_filter,mem_sigma,Nat.mem_divisors] at hx ⊢
      obtain ⟨⟨⟨⟨hcd,_⟩,hcV⟩,hmd,_⟩,hmU⟩ := hx
      have hmc_dvd:c*m ∣ d := by
        obtain ⟨k,hk⟩ := hmd
        refine ⟨k,?_⟩
        have h1:c*(d/c)=d := Nat.mul_div_cancel' hcd
        rw [hk] at h1
        linarith
      have hmd':m ∣ d := dvd_trans (dvd_mul_left m c) hmc_dvd
      have hcm_div:c ∣ d/m := by
        obtain ⟨k,hk⟩ := hmc_dvd
        refine ⟨k,?_⟩
        have hm0:0 < m := Nat.pos_of_dvd_of_pos hmd' (Nat.pos_of_ne_zero hd0)
        exact Nat.eq_of_mul_eq_mul_left hm0 (by rw [Nat.mul_div_cancel' hmd']; linarith)
      have hdm0:d/m ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hmd')
          (Nat.pos_of_dvd_of_pos hmd' (Nat.pos_of_ne_zero hd0))).ne'
      exact ⟨⟨⟨hmd',hd0⟩,hmU⟩,⟨hcm_div,hdm0⟩,hcV⟩
    · intro ⟨c₁,m₁⟩ _ ⟨c₂,m₂⟩ _ heq
      simp only [Sigma.mk.inj_iff,heq_eq_eq] at heq
      rcases heq with ⟨rfl,rfl⟩
      rfl
    · intro ⟨m,c⟩ hy
      simp only [P_gt,mem_sigma,mem_filter,Nat.mem_divisors] at hy
      obtain ⟨⟨⟨hmd,_⟩,hmU⟩,⟨hcdm,_⟩,hcV⟩ := hy
      have hmc_dvd:m*c ∣ d := by
        obtain ⟨k,hk⟩ := hcdm
        refine ⟨k,?_⟩
        have h1:m*(d/m)=d := Nat.mul_div_cancel' hmd
        rw [hk] at h1
        linarith
      have hcd:c ∣ d := dvd_trans (dvd_mul_left c m) hmc_dvd
      have hmdc:m ∣ d/c := by
        obtain ⟨k,hk⟩ := hmc_dvd
        refine ⟨k,?_⟩
        have hc0:0 < c := Nat.pos_of_dvd_of_pos hcd (Nat.pos_of_ne_zero hd0)
        exact Nat.eq_of_mul_eq_mul_left hc0 (by rw [Nat.mul_div_cancel' hcd]; linarith)
      have hdc0:d/c ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hcd)
          (Nat.pos_of_dvd_of_pos hcd (Nat.pos_of_ne_zero hd0))).ne'
      refine ⟨⟨c,m⟩,?_,rfl⟩
      simp only [P_all,mem_filter,mem_sigma,Nat.mem_divisors]
      exact ⟨⟨⟨⟨hcd,hd0⟩,hcV⟩,hmdc,hdc0⟩,hmU⟩
    · intro ⟨c,m⟩ _; rfl
  have hbij_C:∑ x ∈ P_all with x.2 ≤ U,Λ x.2*(μ x.1:ℝ) =
      ∑ x ∈ P_C,Λ x.2*(μ (x.1/x.2):ℝ) := by
    refine Finset.sum_bij (fun x _ => ⟨x.2*x.1,x.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨c,m⟩ hx
      simp only [P_all,P_C,mem_filter,mem_sigma,Nat.mem_divisors] at hx ⊢
      obtain ⟨⟨⟨⟨hcd,_⟩,hcV⟩,hmdc,hdc0⟩,hmU⟩ := hx
      have hm0:0 < m := Nat.pos_of_dvd_of_pos hmdc (Nat.pos_of_ne_zero hdc0)
      have hc0:0 < c := Nat.pos_of_dvd_of_pos hcd (Nat.pos_of_ne_zero hd0)
      have hmc_dvd:m*c ∣ d := by
        obtain ⟨k,hk⟩ := hmdc
        refine ⟨k,?_⟩
        have h1:c*(d/c)=d := Nat.mul_div_cancel' hcd
        rw [hk] at h1
        linarith
      refine ⟨⟨⟨hmc_dvd,hd0⟩,Nat.mul_le_mul hmU hcV⟩,⟨dvd_mul_right m c,by positivity⟩,hmU,?_⟩
      rwa [Nat.mul_div_cancel_left c hm0]
    · intro ⟨c₁,m₁⟩ hx₁ ⟨c₂,m₂⟩ hx₂ heq
      simp only [P_all,mem_filter,mem_sigma,Nat.mem_divisors] at hx₁ hx₂
      simp only [Sigma.mk.inj_iff,heq_eq_eq] at heq
      obtain ⟨hmul,hm_eq⟩ := heq
      subst hm_eq
      have hm0:0 < m₁ := Nat.pos_of_dvd_of_pos hx₁.1.2.1 (Nat.pos_of_ne_zero hx₁.1.2.2)
      have hc_eq:c₁=c₂ := Nat.eq_of_mul_eq_mul_left hm0 hmul
      subst hc_eq
      rfl
    · intro ⟨r,m⟩ hy
      simp only [P_C,mem_sigma,mem_filter,Nat.mem_divisors] at hy
      obtain ⟨⟨⟨hrd,_⟩,_⟩,⟨hmr,hr0⟩,hmU,hrmV⟩ := hy
      have hm0:0 < m := Nat.pos_of_dvd_of_pos hmr (Nat.pos_of_ne_zero hr0)
      have hmul:m*(r/m)=r := Nat.mul_div_cancel' hmr
      have hcd:r/m ∣ d := dvd_trans ⟨m,by rw [mul_comm]; exact hmul.symm⟩ hrd
      have hc0:0 < r/m := Nat.pos_of_dvd_of_pos hcd (Nat.pos_of_ne_zero hd0)
      have hmdc:m ∣ d/(r/m) := by
        obtain ⟨k,hk⟩ := hrd
        refine ⟨k,?_⟩
        exact Nat.eq_of_mul_eq_mul_left hc0 (by
          rw [Nat.mul_div_cancel' hcd]
          calc d=r*k := hk
            _=(m*(r/m))*k := by rw [hmul]
            _=r/m*(m*k) := by ring)
      have hdc0:d/(r/m) ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hcd) hc0).ne'
      refine ⟨⟨r/m,m⟩,?_,?_⟩
      · simp only [P_all,mem_filter,mem_sigma,Nat.mem_divisors]
        exact ⟨⟨⟨⟨hcd,hd0⟩,hrmV⟩,hmdc,hdc0⟩,hmU⟩
      · simp only [Sigma.mk.inj_iff,heq_eq_eq,and_true]
        exact hmul
    · intro ⟨c,m⟩ hx
      simp only [P_all,mem_filter,mem_sigma,Nat.mem_divisors] at hx
      have hm0:0 < m := Nat.pos_of_dvd_of_pos hx.1.2.1 (Nat.pos_of_ne_zero hx.1.2.2)
      simp [Nat.mul_div_cancel_left c hm0]
  linarith

private lemma weyl_van_der_corput {L₁ L₂ H:ℕ} (hH:1 ≤ H) (f:ℕ → ℂ) :
    ‖∑ n ∈ Icc L₁ L₂,f n‖ ^ 2 ≤
      (((Icc L₁ L₂).card+H:ℕ):ℝ)/(H:ℝ) *
        (∑ n ∈ Icc L₁ L₂,‖f n‖ ^ 2 +
          2 * ∑ r ∈ Icc 1 (H-1),(1-(r:ℝ)/(H:ℝ)) *
            (∑ n ∈ (Icc L₁ L₂).filter (fun n => n+r ≤ L₂),
              f n*starRingEnd ℂ (f (n+r))).re) := by
  by_cases hle:L₁ ≤ L₂
  · let Sidx:Finset ℕ := Icc L₁ (L₂+H-1)
    let g:ℕ → ℕ → ℂ := fun s j => if L₁+j ≤ s ∧ s ≤ L₂+j then f (s-j) else 0
    have hHpos:(0:ℝ) < (H:ℝ) := by exact_mod_cast (show 0 < H by omega)
    have hsum_id:∑ s ∈ Sidx,∑ j ∈ range H,g s j=(H:ℂ) * ∑ n ∈ Icc L₁ L₂,f n := by
      rw [Finset.sum_comm]
      have hinner:∀ j ∈ range H,∑ s ∈ Sidx,g s j = ∑ n ∈ Icc L₁ L₂,f n := by
        intro j hj
        rw [mem_range] at hj
        dsimp only [g]
        rw [← Finset.sum_filter]
        have hflt:Sidx.filter (fun s => L₁+j ≤ s ∧ s ≤ L₂+j)=Icc (L₁+j) (L₂+j) := by
          ext s; simp only [Sidx,mem_filter,mem_Icc]; omega
        rw [hflt]
        refine Finset.sum_bij (fun s _ => s-j) ?_ ?_ ?_ ?_
        · intro s hs; simp only [mem_Icc] at hs ⊢; omega
        · intro s₁ hs₁ s₂ hs₂ heq; simp only [mem_Icc] at hs₁ hs₂; omega
        · intro n hn
          refine ⟨n+j,?_,by omega⟩
          simp only [mem_Icc] at hn ⊢; omega
        · intro s _; rfl
      rw [Finset.sum_congr rfl hinner,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    have hcs:((H:ℝ) * ‖∑ n ∈ Icc L₁ L₂,f n‖)^2 ≤
        (Sidx.card:ℝ) * ∑ s ∈ Sidx,‖∑ j ∈ range H,g s j‖ ^ 2 := by
      have h1:(H:ℝ) * ‖∑ n ∈ Icc L₁ L₂,f n‖ = ‖∑ s ∈ Sidx,∑ j ∈ range H,g s j‖ := by
        rw [hsum_id,norm_mul,Complex.norm_natCast]
      have h2:‖∑ s ∈ Sidx,∑ j ∈ range H,g s j‖ ≤ ∑ s ∈ Sidx,‖∑ j ∈ range H,g s j‖ :=
        norm_sum_le _ _
      have h3:(∑ s ∈ Sidx,‖∑ j ∈ range H,g s j‖)^2 ≤
          (Sidx.card:ℝ) * ∑ s ∈ Sidx,‖∑ j ∈ range H,g s j‖ ^ 2 := by
        simpa using Finset.sum_mul_sq_le_sq_mul_sq Sidx (fun _ => (1:ℝ))
          (fun s => ‖∑ j ∈ range H,g s j‖)
      calc ((H:ℝ) * ‖∑ n ∈ Icc L₁ L₂,f n‖)^2
          = ‖∑ s ∈ Sidx,∑ j ∈ range H,g s j‖ ^ 2 := by rw [h1]
        _ ≤ (∑ s ∈ Sidx,‖∑ j ∈ range H,g s j‖)^2 := by
          exact pow_le_pow_left₀ (norm_nonneg _) h2 2
        _ ≤ (Sidx.card:ℝ) * ∑ s ∈ Sidx,‖∑ j ∈ range H,g s j‖ ^ 2 := h3
    have hnorm_sq:∀ s ∈ Sidx,‖∑ j ∈ range H,g s j‖ ^ 2 =
        ∑ j₁ ∈ range H,∑ j₂ ∈ range H,(g s j₁*starRingEnd ℂ (g s j₂)).re := by
      intro s _
      have hmc:((∑ j ∈ range H,g s j)*starRingEnd ℂ (∑ j ∈ range H,g s j)).re =
          ‖∑ j ∈ range H,g s j‖ ^ 2 := by
        rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
      rw [← hmc,map_sum,Finset.sum_mul]
      simp_rw [Finset.mul_sum,Complex.re_sum]
    have hswap:∑ s ∈ Sidx,‖∑ j ∈ range H,g s j‖ ^ 2 =
        ∑ j₁ ∈ range H,∑ j₂ ∈ range H,
          ∑ s ∈ Sidx,(g s j₁*starRingEnd ℂ (g s j₂)).re := by
      rw [Finset.sum_congr rfl hnorm_sq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
    let T:ℕ → ℝ := fun r =>
      (∑ n ∈ (Icc L₁ L₂).filter (fun n => n+r ≤ L₂),
        f n*starRingEnd ℂ (f (n+r))).re
    have hdiag:∀ j ∈ range H,
        ∑ s ∈ Sidx,(g s j*starRingEnd ℂ (g s j)).re = ∑ n ∈ Icc L₁ L₂,‖f n‖ ^ 2 := by
      intro j hj
      rw [mem_range] at hj
      have hre:∀ s,(g s j*starRingEnd ℂ (g s j)).re =
          if L₁+j ≤ s ∧ s ≤ L₂+j then ‖f (s-j)‖ ^ 2 else 0 := by
        intro s
        dsimp only [g]
        split_ifs
        · rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
        · simp
      simp_rw [hre,← Finset.sum_filter]
      have hflt:Sidx.filter (fun s => L₁+j ≤ s ∧ s ≤ L₂+j)=Icc (L₁+j) (L₂+j) := by
        ext s; simp only [Sidx,mem_filter,mem_Icc]; omega
      rw [hflt]
      refine Finset.sum_bij (fun s _ => s-j) ?_ ?_ ?_ ?_
      · intro s hs; simp only [mem_Icc] at hs ⊢; omega
      · intro s₁ hs₁ s₂ hs₂ heq; simp only [mem_Icc] at hs₁ hs₂; omega
      · intro n hn
        refine ⟨n+j,?_,by omega⟩
        simp only [mem_Icc] at hn ⊢; omega
      · intro s _; rfl
    have hoff_lt:∀ j₁ ∈ range H,∀ j₂ ∈ range H,j₁ < j₂ →
        ∑ s ∈ Sidx,(g s j₁*starRingEnd ℂ (g s j₂)).re=T (j₂-j₁) := by
      intro j₁ hj₁ j₂ hj₂ hlt
      rw [mem_range] at hj₁ hj₂
      have hterm:∀ s,(g s j₁*starRingEnd ℂ (g s j₂)).re =
          if L₁+j₂ ≤ s ∧ s ≤ L₂+j₁ then
            (f (s-j₂)*starRingEnd ℂ (f (s-j₁))).re else 0 := by
        intro s
        dsimp only [g]
        by_cases hcond:L₁+j₂ ≤ s ∧ s ≤ L₂+j₁
        · rw [if_pos (by omega),if_pos (by omega),if_pos hcond]
          have hconj:(f (s-j₁)*starRingEnd ℂ (f (s-j₂))).re =
              (starRingEnd ℂ (f (s-j₁)*starRingEnd ℂ (f (s-j₂)))).re := by
            rw [Complex.conj_re]
          rw [hconj,map_mul,RingHomCompTriple.comp_apply,RingHom.id_apply]
          simp [mul_comm]
        · rw [if_neg hcond]
          by_cases h1:L₁+j₁ ≤ s ∧ s ≤ L₂+j₁
          · rw [if_pos h1,if_neg (by omega)]; simp
          · rw [if_neg h1]; simp
      simp_rw [hterm,← Finset.sum_filter]
      have hflt:Sidx.filter (fun s => L₁+j₂ ≤ s ∧ s ≤ L₂+j₁)=Icc (L₁+j₂) (L₂+j₁) := by
        ext s; simp only [Sidx,mem_filter,mem_Icc]; omega
      rw [hflt]
      dsimp only [T]
      rw [Complex.re_sum]
      refine Finset.sum_bij (fun s _ => s-j₂) ?_ ?_ ?_ ?_
      · intro s hs; simp only [mem_Icc,mem_filter] at hs ⊢; omega
      · intro s₁ hs₁ s₂ hs₂ heq; simp only [mem_Icc] at hs₁ hs₂; omega
      · intro n hn
        simp only [mem_filter,mem_Icc] at hn
        refine ⟨n+j₂,?_,by omega⟩
        simp only [mem_Icc]; omega
      · intro s hs
        simp only [mem_Icc] at hs
        have heq:s-j₁=s-j₂+(j₂-j₁) := by omega
        rw [heq]
    have hoff_gt:∀ j₁ ∈ range H,∀ j₂ ∈ range H,j₂ < j₁ →
        ∑ s ∈ Sidx,(g s j₁*starRingEnd ℂ (g s j₂)).re=T (j₁-j₂) := by
      intro j₁ hj₁ j₂ hj₂ hlt
      rw [← hoff_lt j₂ hj₂ j₁ hj₁ hlt]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hconj:(g s j₁*starRingEnd ℂ (g s j₂)).re =
          (starRingEnd ℂ (g s j₁*starRingEnd ℂ (g s j₂))).re := by rw [Complex.conj_re]
      rw [hconj,map_mul]
      simp [mul_comm]
    let F:ℕ × ℕ → ℝ := fun p => ∑ s ∈ Sidx,(g s p.1*starRingEnd ℂ (g s p.2)).re
    have hpair_sum:∑ j₁ ∈ range H,∑ j₂ ∈ range H,F (j₁,j₂) =
        (H:ℝ) * ∑ n ∈ Icc L₁ L₂,‖f n‖ ^ 2 +
          2 * ∑ r ∈ Icc 1 (H-1),((H-r:ℕ):ℝ)*T r := by
      rw [← Finset.sum_product']
      let P := range H ×ˢ range H
      let P_eq := P.filter (fun p => p.1=p.2)
      let P_lt := P.filter (fun p => p.1 < p.2)
      let P_gt := P.filter (fun p => p.2 < p.1)
      have hunion:P=(P_eq ∪ P_lt) ∪ P_gt := by
        ext ⟨j₁,j₂⟩
        simp only [P,P_eq,P_lt,P_gt,mem_union,mem_filter]
        constructor
        · intro h
          rcases lt_trichotomy j₁ j₂ with hlt | heq | hgt
          · exact Or.inl (Or.inr ⟨h,hlt⟩)
          · exact Or.inl (Or.inl ⟨h,heq⟩)
          · exact Or.inr ⟨h,hgt⟩
        · rintro ((⟨h,_⟩ | ⟨h,_⟩) | ⟨h,_⟩) <;> exact h
      have hd1:Disjoint P_eq P_lt := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
      have hd2:Disjoint (P_eq ∪ P_lt) P_gt := by
        rw [Finset.disjoint_union_left]
        exact ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega,
          Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega⟩
      have hPe:∑ p ∈ P_eq,F p=(H:ℝ) * ∑ n ∈ Icc L₁ L₂,‖f n‖ ^ 2 := by
        have hbij:∑ p ∈ P_eq,F p = ∑ j ∈ range H,F (j,j) := by
          refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
          · intro ⟨j₁,j₂⟩ hp; simp only [P_eq,P,mem_filter,mem_product] at hp; exact hp.1.1
          · intro ⟨a₁,b₁⟩ h₁ ⟨a₂,b₂⟩ h₂ heq
            simp only [P_eq,mem_filter] at h₁ h₂
            simp only [Prod.mk.injEq]; exact ⟨heq,by omega⟩
          · intro j hj
            refine ⟨(j,j),?_,rfl⟩
            simp only [P_eq,P,mem_filter,mem_product]; exact ⟨⟨hj,hj⟩,trivial⟩
          · intro ⟨j₁,j₂⟩ hp
            simp only [P_eq,mem_filter] at hp
            rw [hp.2]
        rw [hbij]
        have hcongr:∑ j ∈ range H,F (j,j) = ∑ _j ∈ range H,∑ n ∈ Icc L₁ L₂,‖f n‖ ^ 2 :=
          Finset.sum_congr rfl fun j hj => hdiag j hj
        rw [hcongr,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      have hPlt:∑ p ∈ P_lt,F p = ∑ r ∈ Icc 1 (H-1),((H-r:ℕ):ℝ)*T r := by
        have hmaps:∀ p ∈ P_lt,p.2-p.1 ∈ Icc 1 (H-1) := by
          intro ⟨j₁,j₂⟩ hp
          simp only [P_lt,P,mem_filter,mem_product,mem_range,mem_Icc] at hp ⊢; omega
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [mem_Icc] at hr
        have hcongr:∑ p ∈ P_lt.filter (fun p => p.2-p.1=r),F p =
            ∑ _p ∈ P_lt.filter (fun p => p.2-p.1=r),T r := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rcases p with ⟨j₁,j₂⟩
          simp only [P_lt,P,mem_filter,mem_product] at hp
          rw [← hp.2]
          exact hoff_lt j₁ hp.1.1.1 j₂ hp.1.1.2 hp.1.2
        rw [hcongr,Finset.sum_const,nsmul_eq_mul]
        congr 1
        have hcard:(P_lt.filter (fun p => p.2-p.1=r)).card=H-r := by
          rw [← Finset.card_range (H-r)]
          refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
          · intro ⟨j₁,j₂⟩ hp
            simp only [P_lt,P,mem_filter,mem_product,mem_range] at hp ⊢; omega
          · intro ⟨a₁,b₁⟩ h₁ ⟨a₂,b₂⟩ h₂ heq
            simp only [P_lt,mem_filter] at h₁ h₂
            simp only [Prod.mk.injEq]; exact ⟨heq,by omega⟩
          · intro j₁ hj₁
            rw [mem_range] at hj₁
            refine ⟨(j₁,j₁+r),?_,rfl⟩
            simp only [P_lt,P,mem_filter,mem_product,mem_range]; omega
        rw [hcard]
      have hPgt:∑ p ∈ P_gt,F p = ∑ p ∈ P_lt,F p := by
        refine Finset.sum_bij (fun p _ => (p.2,p.1)) ?_ ?_ ?_ ?_
        · intro ⟨j₁,j₂⟩ hp; simp only [P_gt,P_lt,P,mem_filter,mem_product] at hp ⊢
          exact ⟨⟨hp.1.2,hp.1.1⟩,hp.2⟩
        · intro ⟨a₁,b₁⟩ _ ⟨a₂,b₂⟩ _ heq
          simp only [Prod.mk.injEq] at heq
          exact Prod.ext heq.2 heq.1
        · intro ⟨j₁,j₂⟩ hp
          simp only [P_lt,P,mem_filter,mem_product] at hp
          refine ⟨(j₂,j₁),?_,rfl⟩
          simp only [P_gt,P,mem_filter,mem_product]
          exact ⟨⟨hp.1.2,hp.1.1⟩,hp.2⟩
        · intro ⟨j₁,j₂⟩ hp
          simp only [P_gt,P,mem_filter,mem_product] at hp
          dsimp only [F]
          rw [hoff_gt j₁ hp.1.1 j₂ hp.1.2 hp.2,hoff_lt j₂ hp.1.2 j₁ hp.1.1 hp.2]
      calc ∑ p ∈ P,F p
          = (∑ p ∈ P_eq,F p)+(∑ p ∈ P_lt,F p) + ∑ p ∈ P_gt,F p := by
            rw [hunion,Finset.sum_union hd2,Finset.sum_union hd1]
        _=(H:ℝ) * ∑ n ∈ Icc L₁ L₂,‖f n‖ ^ 2 +
              2 * ∑ r ∈ Icc 1 (H-1),((H-r:ℕ):ℝ)*T r := by
            rw [hPe,hPgt,hPlt]; ring
    have hnn_sum:0 ≤ ∑ s ∈ Sidx,‖∑ j ∈ range H,g s j‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hScard_le:(Sidx.card:ℝ) ≤ (((Icc L₁ L₂).card+H:ℕ):ℝ) := by
      have hc:Sidx.card ≤ (Icc L₁ L₂).card+H := by
        dsimp only [Sidx]
        rw [Nat.card_Icc,Nat.card_Icc]
        omega
      exact_mod_cast hc
    have hstep1:((H:ℝ) * ‖∑ n ∈ Icc L₁ L₂,f n‖)^2 ≤
        (((Icc L₁ L₂).card+H:ℕ):ℝ) *
          ((H:ℝ) * ∑ n ∈ Icc L₁ L₂,‖f n‖ ^ 2 +
            2 * ∑ r ∈ Icc 1 (H-1),((H-r:ℕ):ℝ)*T r) := by
      calc ((H:ℝ) * ‖∑ n ∈ Icc L₁ L₂,f n‖)^2
          ≤ (Sidx.card:ℝ) * ∑ s ∈ Sidx,‖∑ j ∈ range H,g s j‖ ^ 2 := hcs
        _ ≤ (((Icc L₁ L₂).card+H:ℕ):ℝ) * ∑ s ∈ Sidx,‖∑ j ∈ range H,g s j‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hScard_le hnn_sum
        _=(((Icc L₁ L₂).card+H:ℕ):ℝ) *
              ((H:ℝ) * ∑ n ∈ Icc L₁ L₂,‖f n‖ ^ 2 +
                2 * ∑ r ∈ Icc 1 (H-1),((H-r:ℕ):ℝ)*T r) := by
            rw [hswap]; exact congrArg _ hpair_sum
    have hdiv_eq :
        ((H:ℝ) * ∑ n ∈ Icc L₁ L₂,‖f n‖ ^ 2 +
          2 * ∑ r ∈ Icc 1 (H-1),((H-r:ℕ):ℝ)*T r)/(H:ℝ) =
        ∑ n ∈ Icc L₁ L₂,‖f n‖ ^ 2 +
          2 * ∑ r ∈ Icc 1 (H-1),(1-(r:ℝ)/(H:ℝ))*T r := by
      rw [add_div,mul_div_cancel_left₀ _ hHpos.ne',mul_div_assoc,Finset.sum_div]
      congr 2
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [mem_Icc] at hr
      have hcast:((H-r:ℕ):ℝ)=(H:ℝ)-(r:ℝ) := Nat.cast_sub (by omega)
      rw [hcast,mul_div_right_comm]
      congr 1
      field_simp [hHpos.ne']
    have hH2pos:(0:ℝ) < (H:ℝ)^2 := sq_pos_of_pos hHpos
    rw [mul_pow] at hstep1
    have hstep2 := (le_div_iff₀' hH2pos).mpr hstep1
    have hrew:(((Icc L₁ L₂).card+H:ℕ):ℝ) *
        ((H:ℝ) * ∑ n ∈ Icc L₁ L₂,‖f n‖ ^ 2 +
          2 * ∑ r ∈ Icc 1 (H-1),((H-r:ℕ):ℝ)*T r)/(H:ℝ)^2 =
        (((Icc L₁ L₂).card+H:ℕ):ℝ)/(H:ℝ) *
          (((H:ℝ) * ∑ n ∈ Icc L₁ L₂,‖f n‖ ^ 2 +
            2 * ∑ r ∈ Icc 1 (H-1),((H-r:ℕ):ℝ)*T r)/(H:ℝ)) := by
      field_simp [hHpos.ne']
    rw [hrew,hdiv_eq] at hstep2
    simpa only [T] using hstep2
  · have hemp:Icc L₁ L₂ = ∅ := Finset.Icc_eq_empty hle
    simp [hemp]

private lemma bilinear_inner_m_bound
    {X:ℝ} (hX:0 < X) {N₀ N₁ M L₁ L₂ shift r n:ℕ}
    (hM:2 ≤ M) (hL₁:1 ≤ L₁) (hr:1 ≤ r) (hn1:L₁ ≤ n) (hn2:n+r ≤ L₂)
    (b:ℕ → ℝ) :
    let P:ℕ → ℕ → Prop := fun m t => N₀ < m*t ∧ m*t ≤ N₁ ∧ t+shift ≤ m
    let c:ℕ → ℕ → ℂ := fun m t =>
      if P m t then (b t:ℂ)*e (X/((m:ℝ)*(t:ℝ))) else 0
    let Km := 15*Real.sqrt (X/(M:ℝ))/(L₁:ℝ) +
      32*(M:ℝ)*Real.sqrt ((M:ℝ)/X)*(L₂:ℝ)
    ‖∑ m ∈ Ioc M (2*M),c m n*starRingEnd ℂ (c m (n+r))‖ ≤
      |b n| * |b (n+r)| * (Km*Real.sqrt (r:ℝ)) := by
  intro P c Km
  have hMpos:(0:ℝ) < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hL₁pos:(0:ℝ) < (L₁:ℝ) := by exact_mod_cast (show 0 < L₁ by omega)
  have hL₂pos:(0:ℝ) < (L₂:ℝ) := by exact_mod_cast (show 0 < L₂ by omega)
  have hn_pos:(0:ℝ) < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnr_pos:(0:ℝ) < ((n+r:ℕ):ℝ) := by exact_mod_cast (show 0 < n+r by omega)
  have hr_pos:(0:ℝ) < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hB3_le:((2*M:ℕ):ℝ)*(((2*M:ℕ):ℝ)+1)*(((2*M:ℕ):ℝ)+2) ≤
      16*(M:ℝ)^3 := by
    have hM2:(2:ℝ) ≤ (M:ℝ) := by exact_mod_cast hM
    push_cast
    nlinarith [sq_nonneg ((M:ℝ)-2)]
  let α:ℝ := X*(r:ℝ)/((n:ℝ)*((n+r:ℕ):ℝ))
  have hα_pos:0 < α := by positivity
  let m_lo := max (max (M+1) (N₀/n+1)) (n+r+shift)
  let m_hi := min (2*M) (N₁/(n+r))
  have hflt_eq:(Ioc M (2*M)).filter (fun m => P m n ∧ P m (n+r))=Icc m_lo m_hi := by
    ext m
    simp only [mem_filter,mem_Ioc,mem_Icc,P,m_lo,m_hi,max_le_iff,le_min_iff]
    have hn0:0 < n := by omega
    have hnr0:0 < n+r := by omega
    have hdiv1:N₀/n+1 ≤ m ↔ N₀ < m*n := by
      rw [show N₀/n+1 ≤ m ↔ N₀/n < m by omega,Nat.div_lt_iff_lt_mul hn0,mul_comm]
    have hdiv2:m ≤ N₁/(n+r) ↔ m*(n+r) ≤ N₁ := Nat.le_div_iff_mul_le hnr0
    constructor
    · intro ⟨⟨hM1,hM2⟩,⟨h1,_,_⟩,⟨_,h5,h6⟩⟩
      exact ⟨⟨⟨by omega,hdiv1.mpr h1⟩,h6⟩,hM2,hdiv2.mpr h5⟩
    · intro ⟨⟨⟨hM1,h1⟩,h6⟩,hM2,h5⟩
      have h1' := hdiv1.mp h1
      have h5' := hdiv2.mp h5
      have hmn_le:m*n ≤ m*(n+r) := Nat.mul_le_mul_left m (by omega)
      exact ⟨⟨by omega,hM2⟩,⟨h1',le_trans hmn_le h5',by omega⟩,
        ⟨lt_of_lt_of_le h1' hmn_le,h5',h6⟩⟩
  have hterm_eq:∑ m ∈ Ioc M (2*M),c m n*starRingEnd ℂ (c m (n+r)) =
      ((b n*b (n+r):ℝ):ℂ) * ∑ m ∈ Icc m_lo m_hi,e (α/(m:ℝ)) := by
    have hpt:∀ m ∈ Ioc M (2*M),
        c m n*starRingEnd ℂ (c m (n+r)) =
          if P m n ∧ P m (n+r) then
            ((b n*b (n+r):ℝ):ℂ)*e (α/(m:ℝ))
          else 0 := by
      intro m hm
      have hmpos:(0:ℝ) < (m:ℝ) := by
        rw [mem_Ioc] at hm; exact_mod_cast (show 0 < m by omega)
      dsimp only [c]
      by_cases h1:P m n
      · by_cases h2:P m (n+r)
        · rw [if_pos h1,if_pos h2,if_pos ⟨h1,h2⟩,map_mul,Complex.conj_ofReal]
          have hphase:X/((m:ℝ)*(n:ℝ))-X/((m:ℝ)*((n+r:ℕ):ℝ)) =
              α/(m:ℝ) := by
            dsimp only [α]
            push_cast
            field_simp [hmpos.ne',hn_pos.ne',hnr_pos.ne']
            ring
          calc (b n:ℂ)*e (X/((m:ℝ)*(n:ℝ))) *
                  ((b (n+r):ℂ)*starRingEnd ℂ (e (X/((m:ℝ)*((n+r:ℕ):ℝ)))))
              = ((b n*b (n+r):ℝ):ℂ) *
                  (e (X/((m:ℝ)*(n:ℝ))) *
                    starRingEnd ℂ (e (X/((m:ℝ)*((n+r:ℕ):ℝ))))) := by
                push_cast; ring
            _=((b n*b (n+r):ℝ):ℂ)*e (α/(m:ℝ)) := by
                rw [← e_sub,hphase]
        · simp [h1,h2]
      · simp [h1]
    rw [Finset.sum_congr rfl hpt,← Finset.sum_filter,hflt_eq,Finset.mul_sum]
  rw [hterm_eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hvdc := wf hα_pos (A := M) (B := 2*M) (a := m_lo) (b := m_hi)
    (by omega) (le_trans (le_trans (by omega) (le_max_left (M+1) _)) (le_max_left _ _))
    (min_le_left _ _)
  have hα_hi:α ≤ X*(r:ℝ)/(L₁:ℝ)^2 := by
    dsimp only [α]
    have hden:(L₁:ℝ)^2 ≤ (n:ℝ)*((n+r:ℕ):ℝ) := by
      have h1:(L₁:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn1
      have h2:(L₁:ℝ) ≤ ((n+r:ℕ):ℝ) := by exact_mod_cast (show L₁ ≤ n+r by omega)
      nlinarith
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  have hα_lo:X*(r:ℝ)/(L₂:ℝ)^2 ≤ α := by
    dsimp only [α]
    have hden:(n:ℝ)*((n+r:ℕ):ℝ) ≤ (L₂:ℝ)^2 := by
      have h1:(n:ℝ) ≤ (L₂:ℝ) := by exact_mod_cast (show n ≤ L₂ by omega)
      have h2:((n+r:ℕ):ℝ) ≤ (L₂:ℝ) := by exact_mod_cast hn2
      nlinarith
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  have ht1:5*Real.sqrt (α*((2*M:ℕ):ℝ)*(((2*M:ℕ):ℝ)+1) *
      (((2*M:ℕ):ℝ)+2)/2)/(M:ℝ)^2 ≤
      15*Real.sqrt (X/(M:ℝ))/(L₁:ℝ)*Real.sqrt (r:ℝ) := by
    have hrad:α*((2*M:ℕ):ℝ)*(((2*M:ℕ):ℝ)+1) *
        (((2*M:ℕ):ℝ)+2)/2 ≤
        9*(X/(M:ℝ))*(r:ℝ)*((M:ℝ)^2/(L₁:ℝ))^2 := by
      have h1:α*(((2*M:ℕ):ℝ)*(((2*M:ℕ):ℝ)+1)*(((2*M:ℕ):ℝ)+2)) ≤
          (X*(r:ℝ)/(L₁:ℝ)^2)*(16*(M:ℝ)^3) :=
        mul_le_mul hα_hi hB3_le (by positivity) (by positivity)
      have h2:(X*(r:ℝ)/(L₁:ℝ)^2)*(16*(M:ℝ)^3)/2 =
          8*(X/(M:ℝ))*(r:ℝ)*((M:ℝ)^2/(L₁:ℝ))^2 := by
        field_simp [hMpos.ne',hL₁pos.ne']; ring
      have h3:0 ≤ (X/(M:ℝ))*(r:ℝ)*((M:ℝ)^2/(L₁:ℝ))^2 := by positivity
      linarith
    have hsq:Real.sqrt (α*((2*M:ℕ):ℝ)*(((2*M:ℕ):ℝ)+1) *
        (((2*M:ℕ):ℝ)+2)/2) ≤
        3*Real.sqrt (X/(M:ℝ))*Real.sqrt (r:ℝ)*((M:ℝ)^2/(L₁:ℝ)) := by
      calc Real.sqrt _
          ≤ Real.sqrt (9*(X/(M:ℝ))*(r:ℝ)*((M:ℝ)^2/(L₁:ℝ))^2) :=
            Real.sqrt_le_sqrt hrad
        _=Real.sqrt 9*Real.sqrt (X/(M:ℝ))*Real.sqrt (r:ℝ) *
              Real.sqrt (((M:ℝ)^2/(L₁:ℝ))^2) := by
            rw [Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity),
              Real.sqrt_mul (by positivity)]
        _=3*Real.sqrt (X/(M:ℝ))*Real.sqrt (r:ℝ)*((M:ℝ)^2/(L₁:ℝ)) := by
            rw [show Real.sqrt (9:ℝ)=3 by norm_num,Real.sqrt_sq (by positivity)]
    calc 5*Real.sqrt _/(M:ℝ)^2
        ≤ 5*(3*Real.sqrt (X/(M:ℝ))*Real.sqrt (r:ℝ) *
            ((M:ℝ)^2/(L₁:ℝ)))/(M:ℝ)^2 :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _=15*Real.sqrt (X/(M:ℝ))/(L₁:ℝ)*Real.sqrt (r:ℝ) := by
          field_simp [hMpos.ne',hL₁pos.ne']; ring
  have ht2:11*Real.sqrt (((2*M:ℕ):ℝ)*(((2*M:ℕ):ℝ)+1) *
      (((2*M:ℕ):ℝ)+2)/(2*α)) ≤
      32*(M:ℝ)*Real.sqrt ((M:ℝ)/X)*(L₂:ℝ)*Real.sqrt (r:ℝ) := by
    have h1r:(1:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
    have hrad:((2*M:ℕ):ℝ)*(((2*M:ℕ):ℝ)+1) *
        (((2*M:ℕ):ℝ)+2)/(2*α) ≤
        8*((M:ℝ)*(L₂:ℝ))^2*((M:ℝ)/X)*(r:ℝ) := by
      have h1:((2*M:ℕ):ℝ)*(((2*M:ℕ):ℝ)+1) *
          (((2*M:ℕ):ℝ)+2)/(2*α) ≤
          (16*(M:ℝ)^3)/(2*(X*(r:ℝ)/(L₂:ℝ)^2)) :=
        div_le_div₀ (by positivity) hB3_le (by positivity) (by linarith)
      have h2:(16*(M:ℝ)^3)/(2*(X*(r:ℝ)/(L₂:ℝ)^2)) =
          8*((M:ℝ)*(L₂:ℝ))^2*((M:ℝ)/X)/(r:ℝ) := by
        field_simp [hX.ne',hr_pos.ne',hL₂pos.ne']; ring
      have h3:8*((M:ℝ)*(L₂:ℝ))^2*((M:ℝ)/X)/(r:ℝ) ≤
          8*((M:ℝ)*(L₂:ℝ))^2*((M:ℝ)/X)*(r:ℝ) := by
        rw [div_le_iff₀ hr_pos]
        have hnn:0 ≤ 8*((M:ℝ)*(L₂:ℝ))^2*((M:ℝ)/X) := by positivity
        have h1r2:1 ≤ (r:ℝ)*(r:ℝ) := by nlinarith
        nlinarith
      linarith
    have hsq:Real.sqrt (((2*M:ℕ):ℝ)*(((2*M:ℕ):ℝ)+1) *
        (((2*M:ℕ):ℝ)+2)/(2*α)) ≤
        Real.sqrt 8*((M:ℝ)*(L₂:ℝ))*Real.sqrt ((M:ℝ)/X)*Real.sqrt (r:ℝ) := by
      calc Real.sqrt _
          ≤ Real.sqrt (8*((M:ℝ)*(L₂:ℝ))^2*((M:ℝ)/X)*(r:ℝ)) :=
            Real.sqrt_le_sqrt hrad
        _=Real.sqrt 8*Real.sqrt (((M:ℝ)*(L₂:ℝ))^2) *
              Real.sqrt ((M:ℝ)/X)*Real.sqrt (r:ℝ) := by
            rw [Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity),
              Real.sqrt_mul (by positivity)]
        _=Real.sqrt 8*((M:ℝ)*(L₂:ℝ))*Real.sqrt ((M:ℝ)/X)*Real.sqrt (r:ℝ) := by
            rw [Real.sqrt_sq (by positivity)]
    have h11s8:11*Real.sqrt 8 ≤ 32 := by
      have h8:Real.sqrt 8 ≤ 32/11 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      linarith
    calc 11*Real.sqrt _
        ≤ (11*Real.sqrt 8)*(((M:ℝ)*(L₂:ℝ))*Real.sqrt ((M:ℝ)/X)*Real.sqrt (r:ℝ)) := by
          nlinarith
      _ ≤ 32*(((M:ℝ)*(L₂:ℝ))*Real.sqrt ((M:ℝ)/X)*Real.sqrt (r:ℝ)) :=
          mul_le_mul_of_nonneg_right h11s8 (by positivity)
      _=32*(M:ℝ)*Real.sqrt ((M:ℝ)/X)*(L₂:ℝ)*Real.sqrt (r:ℝ) := by ring
  calc ‖∑ m ∈ Icc m_lo m_hi,e (α/(m:ℝ))‖
      ≤ 5*Real.sqrt (α*((2*M:ℕ):ℝ)*(((2*M:ℕ):ℝ)+1) *
          (((2*M:ℕ):ℝ)+2)/2)/(M:ℝ)^2 +
        11*Real.sqrt (((2*M:ℕ):ℝ)*(((2*M:ℕ):ℝ)+1) *
          (((2*M:ℕ):ℝ)+2)/(2*α)) := hvdc
    _ ≤ 15*Real.sqrt (X/(M:ℝ))/(L₁:ℝ)*Real.sqrt (r:ℝ) +
        32*(M:ℝ)*Real.sqrt ((M:ℝ)/X)*(L₂:ℝ)*Real.sqrt (r:ℝ) := by linarith
    _=Km*Real.sqrt (r:ℝ) := by dsimp only [Km]; ring

private lemma zu
    {X:ℝ} (hX:0 < X) {N₀ N₁ M L₁ L₂ shift H:ℕ}
    (hM:2 ≤ M) (hL₁:1 ≤ L₁) (hH:1 ≤ H)
    (a b:ℕ → ℝ) :
    ‖∑ m ∈ Ioc M (2*M),(a m:ℂ) *
      ∑ n ∈ Icc L₁ L₂,
        if N₀ < m*n ∧ m*n ≤ N₁ ∧ n+shift ≤ m then
          (b n:ℂ)*e (X/((m:ℝ)*(n:ℝ)))
        else 0‖ ^ 2 ≤
      (∑ m ∈ Ioc M (2*M),(a m)^2)*(∑ n ∈ Icc L₁ L₂,(b n)^2) *
        ((((Icc L₁ L₂).card+H:ℕ):ℝ)/(H:ℝ)) *
        ((M:ℝ)+2*(15*Real.sqrt (X/(M:ℝ))/(L₁:ℝ) +
          32*(M:ℝ)*Real.sqrt ((M:ℝ)/X)*(L₂:ℝ)) *
          (H:ℝ)*Real.sqrt (H:ℝ)) := by
  set A₂:ℝ := ∑ m ∈ Ioc M (2*M),(a m)^2
  set B₂:ℝ := ∑ n ∈ Icc L₁ L₂,(b n)^2
  set Km:ℝ := 15*Real.sqrt (X/(M:ℝ))/(L₁:ℝ) +
    32*(M:ℝ)*Real.sqrt ((M:ℝ)/X)*(L₂:ℝ)
  have hA2_nn:0 ≤ A₂ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB2_nn:0 ≤ B₂ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hKm_nn:0 ≤ Km := by dsimp [Km]; positivity
  have hHpos:(0:ℝ) < (H:ℝ) := by exact_mod_cast (show 0 < H by omega)
  let P:ℕ → ℕ → Prop := fun m n => N₀ < m*n ∧ m*n ≤ N₁ ∧ n+shift ≤ m
  let c:ℕ → ℕ → ℂ := fun m n =>
    if P m n then (b n:ℂ)*e (X/((m:ℝ)*(n:ℝ))) else 0
  let inner:ℕ → ℂ := fun m => ∑ n ∈ Icc L₁ L₂,c m n
  have hCS_m:‖∑ m ∈ Ioc M (2*M),(a m:ℂ)*inner m‖ ^ 2 ≤
      A₂ * ∑ m ∈ Ioc M (2*M),‖inner m‖ ^ 2 := by
    have htri:‖∑ m ∈ Ioc M (2*M),(a m:ℂ)*inner m‖ ≤
        ∑ m ∈ Ioc M (2*M),|a m| * ‖inner m‖ := by
      calc ‖∑ m ∈ Ioc M (2*M),(a m:ℂ)*inner m‖
          ≤ ∑ m ∈ Ioc M (2*M),‖(a m:ℂ)*inner m‖ := norm_sum_le _ _
        _ = ∑ m ∈ Ioc M (2*M),|a m| * ‖inner m‖ := by
          refine Finset.sum_congr rfl fun m _ => by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Ioc M (2*M)) (fun m => |a m|) (fun m => ‖inner m‖)
    have hA2_eq:∑ m ∈ Ioc M (2*M),|a m| ^ 2=A₂ :=
      Finset.sum_congr rfl fun m _ => sq_abs _
    rw [hA2_eq] at hsq
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq
  have hstep1:∑ m ∈ Ioc M (2*M),‖inner m‖ ^ 2 ≤
      ((((Icc L₁ L₂).card+H:ℕ):ℝ)/(H:ℝ)) *
        ((∑ m ∈ Ioc M (2*M),∑ n ∈ Icc L₁ L₂,‖c m n‖ ^ 2) +
          2 * ∑ r ∈ Icc 1 (H-1),(1-(r:ℝ)/(H:ℝ)) *
            ∑ n ∈ (Icc L₁ L₂).filter (fun n => n+r ≤ L₂),
              (∑ m ∈ Ioc M (2*M),c m n*starRingEnd ℂ (c m (n+r))).re) := by
    calc ∑ m ∈ Ioc M (2*M),‖inner m‖ ^ 2
        ≤ ∑ m ∈ Ioc M (2*M),
            ((((Icc L₁ L₂).card+H:ℕ):ℝ)/(H:ℝ)) *
              (∑ n ∈ Icc L₁ L₂,‖c m n‖ ^ 2 +
                2 * ∑ r ∈ Icc 1 (H-1),(1-(r:ℝ)/(H:ℝ)) *
                  (∑ n ∈ (Icc L₁ L₂).filter (fun n => n+r ≤ L₂),
                    c m n*starRingEnd ℂ (c m (n+r))).re) :=
          Finset.sum_le_sum fun m _ => weyl_van_der_corput hH (c m)
      _=((((Icc L₁ L₂).card+H:ℕ):ℝ)/(H:ℝ)) *
            ((∑ m ∈ Ioc M (2*M),∑ n ∈ Icc L₁ L₂,‖c m n‖ ^ 2) +
              2 * ∑ r ∈ Icc 1 (H-1),(1-(r:ℝ)/(H:ℝ)) *
                ∑ n ∈ (Icc L₁ L₂).filter (fun n => n+r ≤ L₂),
                  (∑ m ∈ Ioc M (2*M),c m n*starRingEnd ℂ (c m (n+r))).re) := by
          rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum]
          congr 1; congr 1; congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          simp_rw [Complex.re_sum]
          rw [Finset.sum_comm]
  have hdiag_le:∑ m ∈ Ioc M (2*M),∑ n ∈ Icc L₁ L₂,‖c m n‖ ^ 2 ≤ (M:ℝ)*B₂ := by
    have hpt:∀ m ∈ Ioc M (2*M),∑ n ∈ Icc L₁ L₂,‖c m n‖ ^ 2 ≤ B₂ := by
      intro m _
      refine Finset.sum_le_sum fun n _ => ?_
      dsimp only [c]
      split_ifs
      · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,e_norm,mul_one,sq_abs]
      · simp; exact sq_nonneg _
    calc ∑ m ∈ Ioc M (2*M),∑ n ∈ Icc L₁ L₂,‖c m n‖ ^ 2
        ≤ ∑ _m ∈ Ioc M (2*M),B₂ := Finset.sum_le_sum hpt
      _=((Ioc M (2*M)).card:ℝ)*B₂ := by rw [Finset.sum_const,nsmul_eq_mul]
      _=(M:ℝ)*B₂ := by rw [Nat.card_Ioc,show 2*M-M=M by omega]
  have hoff_le:∑ r ∈ Icc 1 (H-1),(1-(r:ℝ)/(H:ℝ)) *
        ∑ n ∈ (Icc L₁ L₂).filter (fun n => n+r ≤ L₂),
          (∑ m ∈ Ioc M (2*M),c m n*starRingEnd ℂ (c m (n+r))).re ≤
      B₂*Km*(H:ℝ)*Real.sqrt (H:ℝ) := by
    have hper_r:∀ r ∈ Icc 1 (H-1),
        (1-(r:ℝ)/(H:ℝ)) *
          ∑ n ∈ (Icc L₁ L₂).filter (fun n => n+r ≤ L₂),
            (∑ m ∈ Ioc M (2*M),c m n*starRingEnd ℂ (c m (n+r))).re ≤
        B₂*Km*Real.sqrt (H:ℝ) := by
      intro r hr
      rw [mem_Icc] at hr
      have h1mr_nn:0 ≤ 1-(r:ℝ)/(H:ℝ) := by
        have hrH:(r:ℝ) ≤ (H:ℝ) := by exact_mod_cast (show r ≤ H by omega)
        have:(r:ℝ)/(H:ℝ) ≤ 1 := (div_le_one hHpos).mpr hrH
        linarith
      have h1mr_le:1-(r:ℝ)/(H:ℝ) ≤ 1 := by
        have:0 ≤ (r:ℝ)/(H:ℝ) := by positivity
        linarith
      have hsum_n:∑ n ∈ (Icc L₁ L₂).filter (fun n => n+r ≤ L₂),
            (∑ m ∈ Ioc M (2*M),c m n*starRingEnd ℂ (c m (n+r))).re ≤
          B₂*(Km*Real.sqrt (r:ℝ)) := by
        have h1:∑ n ∈ (Icc L₁ L₂).filter (fun n => n+r ≤ L₂),
              (∑ m ∈ Ioc M (2*M),c m n*starRingEnd ℂ (c m (n+r))).re ≤
            ∑ n ∈ (Icc L₁ L₂).filter (fun n => n+r ≤ L₂),
              (|b n| * |b (n+r)|)*(Km*Real.sqrt (r:ℝ)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [mem_filter,mem_Icc] at hn
          exact (Complex.re_le_norm _).trans
            (bilinear_inner_m_bound hX hM hL₁ hr.1 hn.1.1 hn.2 b)
        have hcs_b:∑ n ∈ (Icc L₁ L₂).filter (fun n => n+r ≤ L₂),|b n| * |b (n+r)| ≤ B₂ := by
          have hsq := Finset.sum_mul_sq_le_sq_mul_sq
            ((Icc L₁ L₂).filter (fun n => n+r ≤ L₂)) (fun n => |b n|) (fun n => |b (n+r)|)
          have hleft:∑ n ∈ (Icc L₁ L₂).filter (fun n => n+r ≤ L₂),|b n| ^ 2 ≤ B₂ := by
            simp_rw [sq_abs]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => sq_nonneg _)
          have hright:∑ n ∈ (Icc L₁ L₂).filter (fun n => n+r ≤ L₂),|b (n+r)| ^ 2 ≤ B₂ := by
            simp_rw [sq_abs]
            have hbij:∑ n ∈ (Icc L₁ L₂).filter (fun n => n+r ≤ L₂),(b (n+r))^2 =
                ∑ n ∈ (Icc L₁ L₂).filter (fun n => L₁+r ≤ n),(b n)^2 := by
              refine Finset.sum_bij (fun n _ => n+r) ?_ ?_ ?_ ?_
              · intro n hn; simp only [mem_filter,mem_Icc] at hn ⊢; omega
              · intro n₁ _ n₂ _ heq; omega
              · intro m hm
                simp only [mem_filter,mem_Icc] at hm
                refine ⟨m-r,?_,by omega⟩
                simp only [mem_filter,mem_Icc]; omega
              · intro _ _; rfl
            rw [hbij]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => sq_nonneg _)
          have hnn_sum:0 ≤ ∑ n ∈ (Icc L₁ L₂).filter (fun n => n+r ≤ L₂),|b n| * |b (n+r)| :=
            Finset.sum_nonneg fun _ _ => by positivity
          nlinarith [mul_le_mul hleft hright (Finset.sum_nonneg fun _ _ => sq_nonneg _) hB2_nn]
        rw [← Finset.sum_mul] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right hcs_b (mul_nonneg hKm_nn (Real.sqrt_nonneg _)))
      have hsqr:Real.sqrt (r:ℝ) ≤ Real.sqrt (H:ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast (show r ≤ H by omega))
      calc (1-(r:ℝ)/(H:ℝ))*_
          ≤ (1-(r:ℝ)/(H:ℝ))*(B₂*(Km*Real.sqrt (r:ℝ))) :=
            mul_le_mul_of_nonneg_left hsum_n h1mr_nn
        _ ≤ 1*(B₂*(Km*Real.sqrt (r:ℝ))) :=
            mul_le_mul_of_nonneg_right h1mr_le
              (mul_nonneg hB2_nn (mul_nonneg hKm_nn (Real.sqrt_nonneg _)))
        _ ≤ B₂*Km*Real.sqrt (H:ℝ) := by
            rw [one_mul,← mul_assoc]
            exact mul_le_mul_of_nonneg_left hsqr (mul_nonneg hB2_nn hKm_nn)
    calc ∑ r ∈ Icc 1 (H-1),_
        ≤ ∑ _r ∈ Icc 1 (H-1),(B₂*Km*Real.sqrt (H:ℝ)) := Finset.sum_le_sum hper_r
      _=((Icc 1 (H-1)).card:ℝ)*(B₂*Km*Real.sqrt (H:ℝ)) := by
          rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ (H:ℝ)*(B₂*Km*Real.sqrt (H:ℝ)) := by
          have hc:((Icc 1 (H-1)).card:ℝ) ≤ (H:ℝ) := by
            rw [Nat.card_Icc]
            exact_mod_cast (show H-1+1-1 ≤ H by omega)
          exact mul_le_mul_of_nonneg_right hc
            (mul_nonneg (mul_nonneg hB2_nn hKm_nn) (Real.sqrt_nonneg _))
      _=B₂*Km*(H:ℝ)*Real.sqrt (H:ℝ) := by ring
  have hfac_nn:0 ≤ (((Icc L₁ L₂).card+H:ℕ):ℝ)/(H:ℝ) := by positivity
  have hsum_inner:∑ m ∈ Ioc M (2*M),‖inner m‖ ^ 2 ≤
      B₂*((((Icc L₁ L₂).card+H:ℕ):ℝ)/(H:ℝ)) *
        ((M:ℝ)+2*Km*(H:ℝ)*Real.sqrt (H:ℝ)) := by
    calc ∑ m ∈ Ioc M (2*M),‖inner m‖ ^ 2
        ≤ ((((Icc L₁ L₂).card+H:ℕ):ℝ)/(H:ℝ)) *
            ((M:ℝ)*B₂+2*(B₂*Km*(H:ℝ)*Real.sqrt (H:ℝ))) :=
          hstep1.trans (mul_le_mul_of_nonneg_left (by linarith) hfac_nn)
      _=B₂*((((Icc L₁ L₂).card+H:ℕ):ℝ)/(H:ℝ)) *
            ((M:ℝ)+2*Km*(H:ℝ)*Real.sqrt (H:ℝ)) := by ring
  calc ‖∑ m ∈ Ioc M (2*M),(a m:ℂ)*inner m‖ ^ 2
      ≤ A₂ * ∑ m ∈ Ioc M (2*M),‖inner m‖ ^ 2 := hCS_m
    _ ≤ A₂*(B₂*((((Icc L₁ L₂).card+H:ℕ):ℝ)/(H:ℝ)) *
          ((M:ℝ)+2*Km*(H:ℝ)*Real.sqrt (H:ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_inner hA2_nn
    _=A₂*B₂*((((Icc L₁ L₂).card+H:ℕ):ℝ)/(H:ℝ)) *
          ((M:ℝ)+2*Km*(H:ℝ)*Real.sqrt (H:ℝ)) := by ring

private lemma nat_pow_two_beats_linear (n:ℕ) (hn:32 ≤ n) :
    503*(48*n+83) ≤ 2^n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hprev := ih (by omega)
    rw [show 32+(k+1)=(32+k)+1 by omega,pow_succ]
    omega

private lemma exp_margin_1617 (b:ℕ) (hb:1617 ≤ b) :
    503*b ≤ 2^((24*((b/4-1)/3)-b)/48) := by
  set n := (24*((b/4-1)/3)-b)/48
  have hn32:32 ≤ n := by dsimp [n]; omega
  have hble:b ≤ 48*n+83 := by dsimp [n]; omega
  exact le_trans (Nat.mul_le_mul_left 503 hble) (nat_pow_two_beats_linear n hn32)

private lemma qR {k:ℕ} (hk:2^1617 ≤ k):0 < k :=
  lt_of_lt_of_le (Nat.pow_pos (by decide)) hk

private lemma log_ge_of_pow {r k:ℕ} (hk:2^r ≤ k):r ≤ Nat.log 2 k :=
  Nat.le_log_of_pow_le Nat.one_lt_two hk

private lemma qH {k:ℕ} (hk:2^1617 ≤ k):1617 ≤ Nat.log 2 k :=
  log_ge_of_pow hk

private lemma wq (N₀ N₁ M₁ M₂:ℕ) (hM₁:1 ≤ M₁) (F:ℕ → ℕ → ℂ) :
    ∑ d ∈ Ioc N₀ N₁,∑ m ∈ d.divisors with M₁ ≤ m ∧ m ≤ M₂,F m (d/m) =
      ∑ m ∈ Icc M₁ M₂,∑ n ∈ Icc (N₀/m+1) (N₁/m),F m n := by
  have hL:∑ d ∈ Ioc N₀ N₁,∑ m ∈ d.divisors with M₁ ≤ m ∧ m ≤ M₂,F m (d/m) =
      ∑ x ∈ (Ioc N₀ N₁).sigma (fun d => d.divisors.filter (fun m => M₁ ≤ m ∧ m ≤ M₂)),
        F x.2 (x.1/x.2) :=
    Finset.sum_sigma' (Ioc N₀ N₁) (fun d => d.divisors.filter (fun m => M₁ ≤ m ∧ m ≤ M₂))
      (fun d m => F m (d/m))
  have hR:∑ m ∈ Icc M₁ M₂,∑ n ∈ Icc (N₀/m+1) (N₁/m),F m n =
      ∑ y ∈ (Icc M₁ M₂).sigma (fun m => Icc (N₀/m+1) (N₁/m)),F y.1 y.2 :=
    Finset.sum_sigma' (Icc M₁ M₂) (fun m => Icc (N₀/m+1) (N₁/m)) F
  rw [hL,hR]
  refine Finset.sum_bij (fun x _ => ⟨x.2,x.1/x.2⟩) ?_ ?_ ?_ ?_
  · intro ⟨d,m⟩ hx
    simp only [mem_sigma,mem_Ioc,mem_filter,Nat.mem_divisors,mem_Icc] at hx ⊢
    obtain ⟨⟨hN0,hN1⟩,⟨hmd,hd0⟩,hm1,hm2⟩ := hx
    have hm0:0 < m := by omega
    have hmul:m*(d/m)=d := Nat.mul_div_cancel' hmd
    have hlo:N₀/m+1 ≤ d/m := by
      have:N₀/m < d/m := (Nat.div_lt_iff_lt_mul hm0).mpr (by rw [mul_comm,hmul]; exact hN0)
      omega
    have hhi:d/m ≤ N₁/m := (Nat.le_div_iff_mul_le hm0).mpr (by rw [mul_comm,hmul]; exact hN1)
    exact ⟨⟨hm1,hm2⟩,hlo,hhi⟩
  · intro ⟨d₁,m₁⟩ hx₁ ⟨d₂,m₂⟩ hx₂ heq
    simp only [mem_sigma,mem_filter,Nat.mem_divisors] at hx₁ hx₂
    simp only [Sigma.mk.inj_iff,heq_eq_eq] at heq
    obtain ⟨hm_eq,hdiv_eq⟩ := heq
    subst hm_eq
    have hd1:m₁*(d₁/m₁)=d₁ := Nat.mul_div_cancel' hx₁.2.1.1
    have hd2:m₁*(d₂/m₁)=d₂ := Nat.mul_div_cancel' hx₂.2.1.1
    have hd_eq:d₁=d₂ := by rw [← hd1,← hd2,hdiv_eq]
    subst hd_eq
    rfl
  · intro ⟨m,n⟩ hy
    simp only [mem_sigma,mem_Icc] at hy
    obtain ⟨⟨hm1,hm2⟩,hn1,hn2⟩ := hy
    have hm0:0 < m := by omega
    have hlo:N₀ < m*n := by
      have:N₀/m < n := by omega
      rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hm0).mp this
    have hhi:m*n ≤ N₁ := by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le hm0).mp hn2
    have hdiv:m*n/m=n := Nat.mul_div_cancel_left n hm0
    refine ⟨⟨m*n,m⟩,?_,?_⟩
    · simp only [mem_sigma,mem_Ioc,mem_filter,Nat.mem_divisors]
      exact ⟨⟨hlo,hhi⟩,⟨dvd_mul_right m n,by omega⟩,hm1,hm2⟩
    · simp only [Sigma.mk.inj_iff,heq_eq_eq,true_and]
      exact hdiv
  · intro ⟨d,m⟩ _; rfl

private lemma vaughan_exp_sum_split (X:ℝ) {U V N₀ N₁:ℕ} (hU:U ≤ N₀) :
    ∑ d ∈ Ioc N₀ N₁,(Λ d:ℂ)*e (X/(d:ℝ)) =
      (∑ m ∈ Icc 1 V,((μ m:ℝ):ℂ) *
        ∑ n ∈ Icc (N₀/m+1) (N₁/m),
          ((Real.log (n:ℝ):ℝ):ℂ)*e (X/((m:ℝ)*(n:ℝ)))) -
      (∑ m ∈ Icc 1 (U*V),(wK U V m:ℂ) *
        ∑ n ∈ Icc (N₀/m+1) (N₁/m),e (X/((m:ℝ)*(n:ℝ)))) +
      (∑ m ∈ Ioc U N₁,(Λ m:ℂ) *
        ∑ n ∈ Ioc V N₁,
          if N₀ < m*n ∧ m*n ≤ N₁ then
            (wI V n:ℂ)*e (X/((m:ℝ)*(n:ℝ)))
          else 0) := by
  have hpt:∀ d ∈ Ioc N₀ N₁,(Λ d:ℂ)*e (X/(d:ℝ)) =
      (∑ m ∈ d.divisors with 1 ≤ m ∧ m ≤ V,
        ((μ m:ℝ):ℂ)*((Real.log ((d/m:ℕ):ℝ):ℝ):ℂ) *
          e (X/((m:ℝ)*((d/m:ℕ):ℝ)))) -
      (∑ m ∈ d.divisors with 1 ≤ m ∧ m ≤ U*V,
        (wK U V m:ℂ)*e (X/((m:ℝ)*((d/m:ℕ):ℝ)))) +
      (∑ m ∈ d.divisors with U+1 ≤ m ∧ m ≤ N₁,
        (Λ m:ℂ)*(wI V (d/m):ℂ)*e (X/((m:ℝ)*((d/m:ℕ):ℝ)))) := by
    intro d hd
    rw [mem_Ioc] at hd
    have hvid := vaughan_identity U V d (by omega)
    have hcast:(Λ d:ℂ) =
        ((∑ m ∈ d.divisors with m ≤ V,(μ m:ℝ)*Real.log ((d/m:ℕ):ℝ):ℝ):ℂ) -
        ((∑ m ∈ d.divisors with m ≤ U*V,wK U V m:ℝ):ℂ) +
        ((∑ m ∈ d.divisors with U < m,Λ m*wI V (d/m):ℝ):ℂ) := by
      rw [hvid]; push_cast; ring
    rw [hcast,add_mul,sub_mul]
    have hmul_eq:∀ m ∈ d.divisors,((m:ℝ)*((d/m:ℕ):ℝ))=(d:ℝ) := by
      intro m hm
      have h1:m*(d/m)=d := Nat.mul_div_cancel' (Nat.mem_divisors.mp hm).1
      exact_mod_cast h1
    have h1:((∑ m ∈ d.divisors with m ≤ V,(μ m:ℝ)*Real.log ((d/m:ℕ):ℝ):ℝ):ℂ) *
          e (X/(d:ℝ)) =
        ∑ m ∈ d.divisors with 1 ≤ m ∧ m ≤ V,
          ((μ m:ℝ):ℂ)*((Real.log ((d/m:ℕ):ℝ):ℝ):ℂ) *
            e (X/((m:ℝ)*((d/m:ℕ):ℝ))) := by
      have hflt:(d.divisors.filter (· ≤ V))=d.divisors.filter (fun m => 1 ≤ m ∧ m ≤ V) := by
        ext m; simp only [mem_filter,Nat.mem_divisors]
        constructor
        · intro ⟨⟨hmd,hd0⟩,hmV⟩
          exact ⟨⟨hmd,hd0⟩,Nat.pos_of_dvd_of_pos hmd (Nat.pos_of_ne_zero hd0),hmV⟩
        · intro ⟨h,_,hmV⟩; exact ⟨h,hmV⟩
      rw [hflt,Complex.ofReal_sum,Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [hmul_eq m (mem_filter.mp hm).1]; push_cast; ring
    have h2:((∑ m ∈ d.divisors with m ≤ U*V,wK U V m:ℝ):ℂ)*e (X/(d:ℝ)) =
        ∑ m ∈ d.divisors with 1 ≤ m ∧ m ≤ U*V,
          (wK U V m:ℂ)*e (X/((m:ℝ)*((d/m:ℕ):ℝ))) := by
      have hflt:(d.divisors.filter (· ≤ U*V))=d.divisors.filter (fun m => 1 ≤ m ∧ m ≤ U*V) := by
        ext m; simp only [mem_filter,Nat.mem_divisors]
        constructor
        · intro ⟨⟨hmd,hd0⟩,hmV⟩
          exact ⟨⟨hmd,hd0⟩,Nat.pos_of_dvd_of_pos hmd (Nat.pos_of_ne_zero hd0),hmV⟩
        · intro ⟨h,_,hmV⟩; exact ⟨h,hmV⟩
      rw [hflt,Complex.ofReal_sum,Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [hmul_eq m (mem_filter.mp hm).1]
    have h3:((∑ m ∈ d.divisors with U < m,Λ m*wI V (d/m):ℝ):ℂ)*e (X/(d:ℝ)) =
        ∑ m ∈ d.divisors with U+1 ≤ m ∧ m ≤ N₁,
          (Λ m:ℂ)*(wI V (d/m):ℂ)*e (X/((m:ℝ)*((d/m:ℕ):ℝ))) := by
      have hflt:(d.divisors.filter (U < ·))=d.divisors.filter (fun m => U+1 ≤ m ∧ m ≤ N₁) := by
        ext m; simp only [mem_filter,Nat.mem_divisors]
        constructor
        · intro ⟨⟨hmd,hd0⟩,hmU⟩
          have hle:m ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hmd
          exact ⟨⟨hmd,hd0⟩,by omega,by omega⟩
        · intro ⟨h,hmU,_⟩; exact ⟨h,by omega⟩
      rw [hflt,Complex.ofReal_sum,Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [hmul_eq m (mem_filter.mp hm).1]; push_cast; ring
    rw [h1,h2,h3]
  rw [Finset.sum_congr rfl hpt,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  have hs1:∑ d ∈ Ioc N₀ N₁,∑ m ∈ d.divisors with 1 ≤ m ∧ m ≤ V,
        ((μ m:ℝ):ℂ)*((Real.log ((d/m:ℕ):ℝ):ℝ):ℂ) *
          e (X/((m:ℝ)*((d/m:ℕ):ℝ))) =
      ∑ m ∈ Icc 1 V,((μ m:ℝ):ℂ) *
        ∑ n ∈ Icc (N₀/m+1) (N₁/m),
          ((Real.log (n:ℝ):ℝ):ℂ)*e (X/((m:ℝ)*(n:ℝ))) := by
    rw [wq N₀ N₁ 1 V le_rfl
      (fun m n => ((μ m:ℝ):ℂ)*((Real.log (n:ℝ):ℝ):ℂ)*e (X/((m:ℝ)*(n:ℝ))))]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => by ring
  have hs2:∑ d ∈ Ioc N₀ N₁,∑ m ∈ d.divisors with 1 ≤ m ∧ m ≤ U*V,
        (wK U V m:ℂ)*e (X/((m:ℝ)*((d/m:ℕ):ℝ))) =
      ∑ m ∈ Icc 1 (U*V),(wK U V m:ℂ) *
        ∑ n ∈ Icc (N₀/m+1) (N₁/m),e (X/((m:ℝ)*(n:ℝ))) := by
    rw [wq N₀ N₁ 1 (U*V) le_rfl
      (fun m n => (wK U V m:ℂ)*e (X/((m:ℝ)*(n:ℝ))))]
    refine Finset.sum_congr rfl fun m _ => by rw [Finset.mul_sum]
  have hs3:∑ d ∈ Ioc N₀ N₁,∑ m ∈ d.divisors with U+1 ≤ m ∧ m ≤ N₁,
        (Λ m:ℂ)*(wI V (d/m):ℂ)*e (X/((m:ℝ)*((d/m:ℕ):ℝ))) =
      ∑ m ∈ Ioc U N₁,(Λ m:ℂ) *
        ∑ n ∈ Ioc V N₁,
          if N₀ < m*n ∧ m*n ≤ N₁ then
            (wI V n:ℂ)*e (X/((m:ℝ)*(n:ℝ)))
          else 0 := by
    rw [wq N₀ N₁ (U+1) N₁ (by omega)
      (fun m n => (Λ m:ℂ)*(wI V n:ℂ)*e (X/((m:ℝ)*(n:ℝ))))]
    have hI:Icc (U+1) N₁=Ioc U N₁ := by
      ext m; simp only [mem_Icc,mem_Ioc]; omega
    rw [hI]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [mem_Ioc] at hm
    have hm0:0 < m := by omega
    have hmul_sum:∑ n ∈ Icc (N₀/m+1) (N₁/m),
          (Λ m:ℂ)*(wI V n:ℂ)*e (X/((m:ℝ)*(n:ℝ))) =
        (Λ m:ℂ) * ∑ n ∈ Icc (N₀/m+1) (N₁/m),
          (wI V n:ℂ)*e (X/((m:ℝ)*(n:ℝ))) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
    rw [hmul_sum]
    congr 1
    rw [← Finset.sum_filter]
    have hflt_sub:(Ioc V N₁).filter (fun n => N₀ < m*n ∧ m*n ≤ N₁) ⊆
        Icc (N₀/m+1) (N₁/m) := by
      intro n hn
      simp only [mem_filter,mem_Ioc,mem_Icc] at hn ⊢
      have h1:N₀/m < n := (Nat.div_lt_iff_lt_mul hm0).mpr (by rw [mul_comm]; exact hn.2.1)
      have h2:n ≤ N₁/m := (Nat.le_div_iff_mul_le hm0).mpr (by rw [mul_comm]; exact hn.2.2)
      omega
    symm
    refine Finset.sum_subset hflt_sub fun n hn hnot => ?_
    simp only [mem_Icc] at hn
    have hlo:N₀ < m*n := by
      rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hm0).mp (by omega)
    have hhi:m*n ≤ N₁ := by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le hm0).mp hn.2
    have hn_le_N1:n ≤ N₁ := le_trans (Nat.le_mul_of_pos_left n hm0) hhi
    have hn_le_V:n ≤ V := by
      by_contra hgt
      push Not at hgt
      apply hnot
      simp only [mem_filter,mem_Ioc]
      exact ⟨⟨hgt,hn_le_N1⟩,hlo,hhi⟩
    rw [wJ hn_le_V]
    simp
  rw [hs1,hs2,hs3]

private lemma wh {k:ℕ} (hk0:k ≠ 0) :
    Real.sqrt ((2:ℝ)^Nat.log 2 k)/2 ≤ (k.sqrt:ℝ) := by
  set b := Nat.log 2 k
  have h2b:2^b ≤ k := Nat.pow_log_le_self 2 hk0
  have hsqN:2^(b/2) ≤ k.sqrt := by
    apply Nat.le_sqrt'.mpr
    calc (2^(b/2))^2=2^(2*(b/2)) := by rw [← pow_mul,mul_comm]
      _ ≤ 2^b := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ k := h2b
  have hsqR:((2:ℝ)^(b/2)) ≤ (k.sqrt:ℝ) := by exact_mod_cast hsqN
  have hpow:(2:ℝ)^b ≤ (2*(2:ℝ)^(b/2))^2 := by
    have h1:(2*(2:ℝ)^(b/2))^2=(2:ℝ)^(2*(b/2)+2) := by
      rw [mul_pow,← pow_mul,show (2:ℝ)^2=(2:ℝ)^2 by rfl]
      rw [← pow_add]; ring_nf
    rw [h1]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hrt:Real.sqrt ((2:ℝ)^b) ≤ 2*(2:ℝ)^(b/2) :=
    Real.sqrt_le_iff.mpr ⟨by positivity,hpow⟩
  linarith

private lemma wi {k:ℕ} :
    ((2*k).sqrt:ℝ) ≤ 2*Real.sqrt ((2:ℝ)^Nat.log 2 k) := by
  set b := Nat.log 2 k
  have hk_lt:k < 2^(b+1) := Nat.lt_pow_succ_log_self (by norm_num) k
  have hN1_sq:((2*k).sqrt:ℝ)^2 ≤ (2*Real.sqrt ((2:ℝ)^b))^2 := by
    have h1:(2*k).sqrt^2 ≤ 2*k := Nat.sqrt_le' (2*k)
    have h2:((2*k).sqrt:ℝ)^2 ≤ 2*(k:ℝ) := by exact_mod_cast h1
    have h3:(k:ℝ) ≤ 2*(2:ℝ)^b := by
      have:k ≤ 2^(b+1) := hk_lt.le
      have hR:(k:ℝ) ≤ (2:ℝ)^(b+1) := by exact_mod_cast this
      rw [pow_succ'] at hR
      exact hR
    have h4:(2*Real.sqrt ((2:ℝ)^b))^2=4*(2:ℝ)^b := by
      rw [mul_pow,Real.sq_sqrt (by positivity)]; ring
    linarith
  nlinarith [Real.sqrt_nonneg ((2:ℝ)^b)]

private lemma wj {k:ℕ} (hk:2^1617 ≤ k) :
    Real.log (((2*k).sqrt:ℕ):ℝ)+1 ≤ (Nat.log 2 k:ℝ) := by
  set b := Nat.log 2 k
  have hb:1617 ≤ b := qH hk
  have hkpos:0 < k := qR hk
  have hN1_pos:(0:ℝ) < ((2*k).sqrt:ℝ) := by
    have:1 ≤ (2*k).sqrt := Nat.le_sqrt'.mpr (by omega)
    exact_mod_cast this
  have hN1_le:((2*k).sqrt:ℝ) ≤ (2:ℝ)^(b/2+2) := by
    have h1 := wi (k := k)
    have h2:Real.sqrt ((2:ℝ)^b) ≤ (2:ℝ)^(b/2+1) := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity,?_⟩
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    calc ((2*k).sqrt:ℝ)
        ≤ 2*Real.sqrt ((2:ℝ)^b) := h1
      _ ≤ 2*(2:ℝ)^(b/2+1) := by linarith
      _=(2:ℝ)^(b/2+2) := by rw [← pow_succ']
  have hlog:Real.log (((2*k).sqrt:ℕ):ℝ) ≤ ((b/2+2:ℕ):ℝ)*Real.log 2 := by
    calc Real.log (((2*k).sqrt:ℕ):ℝ)
        ≤ Real.log ((2:ℝ)^(b/2+2)) := Real.log_le_log hN1_pos hN1_le
      _=((b/2+2:ℕ):ℝ)*Real.log 2 := Real.log_pow 2 (b/2+2)
  have hlog2:Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hnat:((b/2+2:ℕ):ℝ)+1 ≤ (b:ℝ) := by
    exact_mod_cast (show b/2+2+1 ≤ b by omega)
  nlinarith [Real.log_two_gt_d9]

private lemma wG {k h m B':ℕ}
    (hk:2^1617 ≤ k) (hh1:1 ≤ h) (hh2:h ≤ 2)
    (hm1:1 ≤ m) (hm2:m ≤ 2^(2*(Nat.log 2 k/10)))
    (hB':B' ≤ (2*k).sqrt/m) :
    ‖∑ n ∈ Icc (k.sqrt/m+1) B',e (((h:ℝ)*(k:ℝ))/((m:ℝ)*(n:ℝ)))‖ ≤
      255*Real.sqrt (Real.sqrt ((2:ℝ)^Nat.log 2 k)) := by
  set b := Nat.log 2 k
  set q := b/10
  set N₀ := k.sqrt
  set N₁ := (2*k).sqrt
  set X:ℝ := (h:ℝ)*(k:ℝ)
  set S2:ℝ := Real.sqrt ((2:ℝ)^b)
  set R:ℝ := Real.sqrt S2
  have hb:1617 ≤ b := qH hk
  have hk0:k ≠ 0 := (qR hk).ne'
  clear hk
  have h2b_le:(2:ℝ)^b ≤ (k:ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hk0
  have hk_le:(k:ℝ) ≤ 2*(2:ℝ)^b := by
    have:k ≤ 2^(b+1) := (Nat.lt_pow_succ_log_self (by norm_num) k).le
    have hR:(k:ℝ) ≤ (2:ℝ)^(b+1) := by exact_mod_cast this
    rw [pow_succ'] at hR; exact hR
  have hX_lo:(2:ℝ)^b ≤ X := by
    dsimp only [X]
    have hh:(1:ℝ) ≤ (h:ℝ) := by exact_mod_cast hh1
    nlinarith
  have hX_hi:X ≤ 4*(2:ℝ)^b := by
    dsimp only [X]
    have hh:(h:ℝ) ≤ 2 := by exact_mod_cast hh2
    nlinarith
  have hmpos:(0:ℝ) < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hS2_pos:0 < S2 := Real.sqrt_pos.mpr (by positivity)
  have hS2_sq:S2^2=(2:ℝ)^b := Real.sq_sqrt (by positivity)
  have hR_sq:R^2=S2 := Real.sq_sqrt hS2_pos.le
  have hrew:∑ n ∈ Icc (N₀/m+1) B',e (X/((m:ℝ)*(n:ℝ))) =
      ∑ n ∈ Icc (N₀/m+1) B',e ((X/(m:ℝ))/(n:ℝ)) := by
    refine Finset.sum_congr rfl fun n _ => by rw [div_div]
  rw [hrew]
  have hα_pos:0 < X/(m:ℝ) := by positivity
  set A := N₀/m+1
  set B := N₁/m
  have hvdc := wf hα_pos (A := A) (B := B) (a := A) (b := B')
    (Nat.succ_pos _) le_rfl hB'
  have hA_lo:S2/(2*(m:ℝ)) ≤ (A:ℝ) := by
    have hlt:N₀ < A*m := by
      dsimp only [A]
      have := Nat.lt_div_mul_add (a := N₀) (b := m) (by omega)
      linarith
    have hltR:(N₀:ℝ) ≤ (A:ℝ)*(m:ℝ) := by exact_mod_cast hlt.le
    have hN0 := wh hk0
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hB_hi:(B:ℝ) ≤ 2*S2/(m:ℝ) := by
    have h1:(B:ℝ) ≤ (N₁:ℝ)/(m:ℝ) := Nat.cast_div_le
    have h2:(N₁:ℝ) ≤ 2*S2 := wi (k := k)
    exact h1.trans (div_le_div_of_nonneg_right h2 hmpos.le)
  have hB_ge1:(1:ℝ) ≤ (B:ℝ) := by
    have hN1_ge:2^(b/2) ≤ N₁ := by
      apply Nat.le_sqrt'.mpr
      calc (2^(b/2))^2=2^(2*(b/2)) := by rw [← pow_mul,mul_comm]
        _ ≤ 2^b := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ k := Nat.pow_log_le_self 2 hk0
        _ ≤ 2*k := Nat.le_mul_of_pos_left k (by norm_num)
    have hm_le_N1:m ≤ N₁ :=
      hm2.trans ((Nat.pow_le_pow_right (by norm_num) (by omega:2*q ≤ b/2)).trans hN1_ge)
    have h1:1 ≤ B := Nat.div_pos hm_le_N1 (by omega)
    exact_mod_cast h1
  have hB3_le:(B:ℝ)*((B:ℝ)+1)*((B:ℝ)+2) ≤ 48*S2^3/(m:ℝ)^3 := by
    have hB2:(B:ℝ) ≤ (B:ℝ)^2 := by nlinarith
    have h1:(B:ℝ)*((B:ℝ)+1)*((B:ℝ)+2) ≤ 6*(B:ℝ)^3 := by nlinarith
    have h2:(B:ℝ)^3 ≤ (2*S2/(m:ℝ))^3 :=
      pow_le_pow_left₀ (by positivity) hB_hi 3
    have h3:6*(2*S2/(m:ℝ))^3=48*S2^3/(m:ℝ)^3 := by ring
    linarith
  have ht1:5*Real.sqrt ((X/(m:ℝ))*(B:ℝ)*((B:ℝ)+1)*((B:ℝ)+2)/2)/(A:ℝ)^2 ≤
      200*R := by
    have hrad:(X/(m:ℝ))*(B:ℝ)*((B:ℝ)+1)*((B:ℝ)+2)/2 ≤
        (10*S2^2*R/(m:ℝ)^2)^2 := by
      have h1:(X/(m:ℝ))*((B:ℝ)*((B:ℝ)+1)*((B:ℝ)+2)) ≤
          (4*S2^2/(m:ℝ))*(48*S2^3/(m:ℝ)^3) := by
        apply mul_le_mul
        · exact div_le_div_of_nonneg_right (by linarith [hS2_sq]) hmpos.le
        · exact hB3_le
        · positivity
        · positivity
      have hrew2:(X/(m:ℝ))*(B:ℝ)*((B:ℝ)+1)*((B:ℝ)+2) =
          (X/(m:ℝ))*((B:ℝ)*((B:ℝ)+1)*((B:ℝ)+2)) := by ring
      have h2:(4*S2^2/(m:ℝ))*(48*S2^3/(m:ℝ)^3)/2 =
          96*S2^5/(m:ℝ)^4 := by ring
      have h3:(10*S2^2*R/(m:ℝ)^2)^2=100*S2^5/(m:ℝ)^4 := by
        have:R^2=S2 := hR_sq
        calc (10*S2^2*R/(m:ℝ)^2)^2
            = 100*S2^4*R^2/(m:ℝ)^4 := by ring
          _=100*S2^4*S2/(m:ℝ)^4 := by rw [this]
          _=100*S2^5/(m:ℝ)^4 := by ring
      have h1':(X/(m:ℝ))*((B:ℝ)*((B:ℝ)+1)*((B:ℝ)+2))/2 ≤
          (4*S2^2/(m:ℝ))*(48*S2^3/(m:ℝ)^3)/2 :=
        div_le_div_of_nonneg_right h1 (by norm_num)
      have hnn:0 ≤ S2^5/(m:ℝ)^4 := by positivity
      have h96:96*S2^5/(m:ℝ)^4=96*(S2^5/(m:ℝ)^4) := by ring
      have h100:100*S2^5/(m:ℝ)^4=100*(S2^5/(m:ℝ)^4) := by ring
      rw [hrew2]
      linarith
    have hsq:Real.sqrt ((X/(m:ℝ))*(B:ℝ)*((B:ℝ)+1)*((B:ℝ)+2)/2) ≤
        10*S2^2*R/(m:ℝ)^2 := by
      calc Real.sqrt _
          ≤ Real.sqrt ((10*S2^2*R/(m:ℝ)^2)^2) := Real.sqrt_le_sqrt hrad
        _=10*S2^2*R/(m:ℝ)^2 := Real.sqrt_sq (by positivity)
    have hA2:(S2/(2*(m:ℝ)))^2 ≤ (A:ℝ)^2 :=
      pow_le_pow_left₀ (by positivity) hA_lo 2
    calc 5*Real.sqrt _/(A:ℝ)^2
        ≤ 5*(10*S2^2*R/(m:ℝ)^2)/(S2/(2*(m:ℝ)))^2 :=
          div_le_div₀ (by positivity) (by linarith) (by positivity) hA2
      _=200*R := by field_simp [hS2_pos.ne',hmpos.ne']; ring
  have ht2:11*Real.sqrt ((B:ℝ)*((B:ℝ)+1)*((B:ℝ)+2)/(2*(X/(m:ℝ)))) ≤
      55*R := by
    have hm1R:(1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm1
    have hrad:(B:ℝ)*((B:ℝ)+1)*((B:ℝ)+2)/(2*(X/(m:ℝ))) ≤ (5*R)^2 := by
      have h1:(B:ℝ)*((B:ℝ)+1)*((B:ℝ)+2)/(2*(X/(m:ℝ))) ≤
          (48*S2^3/(m:ℝ)^3)/(2*(S2^2/(m:ℝ))) := by
        apply div_le_div₀ (by positivity) hB3_le (by positivity)
        have:S2^2/(m:ℝ) ≤ X/(m:ℝ) :=
          div_le_div_of_nonneg_right (by linarith [hS2_sq]) hmpos.le
        linarith
      have h2:(48*S2^3/(m:ℝ)^3)/(2*(S2^2/(m:ℝ)))=24*S2/(m:ℝ)^2 := by
        field_simp [hS2_pos.ne',hmpos.ne']; ring
      have h3:24*S2/(m:ℝ)^2 ≤ 24*S2 := by
        rw [div_le_iff₀ (by positivity)]
        have hm2R:(1:ℝ) ≤ (m:ℝ)^2 := by nlinarith
        nlinarith
      have h4:(5*R)^2=25*S2 := by rw [mul_pow,hR_sq]; ring
      linarith
    have hsq:Real.sqrt ((B:ℝ)*((B:ℝ)+1)*((B:ℝ)+2)/(2*(X/(m:ℝ)))) ≤ 5*R := by
      calc Real.sqrt _
          ≤ Real.sqrt ((5*R)^2) := Real.sqrt_le_sqrt hrad
        _=5*R := Real.sqrt_sq (by positivity)
    linarith
  linarith

private lemma typeI_total_bound {k h:ℕ} (hk:2^1617 ≤ k) (hh1:1 ≤ h) (hh2:h ≤ 2) :
    let b := Nat.log 2 k
    let q := b/10
    let N₀ := k.sqrt
    let N₁ := (2*k).sqrt
    let X:ℝ := (h:ℝ)*(k:ℝ)
    ‖∑ m ∈ Icc 1 (2^q),((μ m:ℝ):ℂ) *
        ∑ n ∈ Icc (N₀/m+1) (N₁/m),
          ((Real.log (n:ℝ):ℝ):ℂ)*e (X/((m:ℝ)*(n:ℝ)))‖ +
    ‖∑ m ∈ Icc 1 (2^q*2^q),(wK (2^q) (2^q) m:ℂ) *
        ∑ n ∈ Icc (N₀/m+1) (N₁/m),e (X/((m:ℝ)*(n:ℝ)))‖ ≤
      765*(b:ℝ)*((2:ℝ)^(2*q))*Real.sqrt (Real.sqrt ((2:ℝ)^b)) := by
  intro b q N₀ N₁ X
  set R:ℝ := Real.sqrt (Real.sqrt ((2:ℝ)^b))
  have hb:1617 ≤ b := qH hk
  have hk0:k ≠ 0 := (qR hk).ne'
  have hlogN1:Real.log (N₁:ℝ) ≤ (b:ℝ) := by linarith [wj hk]
  have h2q_eq:2^q*2^q=2^(2*q) := by rw [← pow_add,two_mul]
  have hS1:‖∑ m ∈ Icc 1 (2^q),((μ m:ℝ):ℂ) *
      ∑ n ∈ Icc (N₀/m+1) (N₁/m),
        ((Real.log (n:ℝ):ℝ):ℂ)*e (X/((m:ℝ)*(n:ℝ)))‖ ≤
      510*(b:ℝ)*((2:ℝ)^q)*R := by
    calc ‖∑ m ∈ Icc 1 (2^q),_‖
        ≤ ∑ m ∈ Icc 1 (2^q),‖((μ m:ℝ):ℂ) *
            ∑ n ∈ Icc (N₀/m+1) (N₁/m),
              ((Real.log (n:ℝ):ℝ):ℂ)*e (X/((m:ℝ)*(n:ℝ)))‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ Icc 1 (2^q),(510*(b:ℝ)*R) := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [mem_Icc] at hm
          rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
          have hmu:|(μ m:ℝ)| ≤ 1 := zs m
          have hm_le2:m ≤ 2^(2*q) :=
            hm.2.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
          have habel := abel_log_bound (a := N₀/m+1) (b := N₁/m) (Nat.succ_pos _)
            (fun n => e (X/((m:ℝ)*(n:ℝ)))) (B := 255*R) (by positivity)
            (fun B' hB' => wG hk hh1 hh2 hm.1 hm_le2 (mem_Icc.mp hB').2)
          have hlog_div:Real.log ((N₁/m:ℕ):ℝ) ≤ (b:ℝ) := by
            rcases Nat.eq_zero_or_pos (N₁/m) with h0 | hpos
            · rw [h0]; simp
            · exact (Real.log_le_log (by exact_mod_cast hpos)
                (by exact_mod_cast Nat.div_le_self N₁ m)).trans hlogN1
          have hinner:‖∑ n ∈ Icc (N₀/m+1) (N₁/m),
              ((Real.log (n:ℝ):ℝ):ℂ)*e (X/((m:ℝ)*(n:ℝ)))‖ ≤
              510*(b:ℝ)*R := by
            calc _ ≤ 2*Real.log ((N₁/m:ℕ):ℝ)*(255*R) := habel
              _ ≤ 2*(b:ℝ)*(255*R) := by gcongr
              _=510*(b:ℝ)*R := by ring
          calc |(μ m:ℝ)| * ‖∑ n ∈ Icc (N₀/m+1) (N₁/m),_‖
              ≤ 1*(510*(b:ℝ)*R) := mul_le_mul hmu hinner (norm_nonneg _) (by norm_num)
            _=510*(b:ℝ)*R := one_mul _
      _=((Icc 1 (2^q)).card:ℝ)*(510*(b:ℝ)*R) := by rw [Finset.sum_const,nsmul_eq_mul]
      _=510*(b:ℝ)*((2:ℝ)^q)*R := by
          rw [Nat.card_Icc,Nat.add_sub_cancel]; push_cast; ring
  have hS2:‖∑ m ∈ Icc 1 (2^q*2^q),(wK (2^q) (2^q) m:ℂ) *
      ∑ n ∈ Icc (N₀/m+1) (N₁/m),e (X/((m:ℝ)*(n:ℝ)))‖ ≤
      255*(b:ℝ)*((2:ℝ)^(2*q))*R := by
    rw [h2q_eq]
    calc ‖∑ m ∈ Icc 1 (2^(2*q)),_‖
        ≤ ∑ m ∈ Icc 1 (2^(2*q)),‖(wK (2^q) (2^q) m:ℂ) *
            ∑ n ∈ Icc (N₀/m+1) (N₁/m),e (X/((m:ℝ)*(n:ℝ)))‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ Icc 1 (2^(2*q)),(255*(b:ℝ)*R) := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [mem_Icc] at hm
          rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
          have hc_le:|wK (2^q) (2^q) m| ≤ (b:ℝ) := by
            have h1 := vaughanC_abs_le (2^q) (2^q) m
            have hm_le_N1:m ≤ N₁ := by
              have hN1_ge:2^(b/2) ≤ N₁ := by
                apply Nat.le_sqrt'.mpr
                calc (2^(b/2))^2=2^(2*(b/2)) := by rw [← pow_mul,mul_comm]
                  _ ≤ 2^b := Nat.pow_le_pow_right (by norm_num) (by omega)
                  _ ≤ k := Nat.pow_log_le_self 2 hk0
                  _ ≤ 2*k := Nat.le_mul_of_pos_left k (by norm_num)
              exact hm.2.trans ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans hN1_ge)
            have h2:Real.log (m:ℝ) ≤ Real.log (N₁:ℝ) :=
              Real.log_le_log (by exact_mod_cast hm.1) (by exact_mod_cast hm_le_N1)
            linarith
          have hinner := wG hk hh1 hh2 hm.1 hm.2 le_rfl
          calc |wK (2^q) (2^q) m| * ‖∑ n ∈ Icc (N₀/m+1) (N₁/m),_‖
              ≤ (b:ℝ)*(255*R) := mul_le_mul hc_le hinner (norm_nonneg _) (by positivity)
            _=255*(b:ℝ)*R := by ring
      _=((Icc 1 (2^(2*q))).card:ℝ)*(255*(b:ℝ)*R) := by
          rw [Finset.sum_const,nsmul_eq_mul]
      _=255*(b:ℝ)*((2:ℝ)^(2*q))*R := by
          rw [Nat.card_Icc,Nat.add_sub_cancel]; push_cast; ring
  have hpow_le:((2:ℝ)^q) ≤ ((2:ℝ)^(2*q)) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h1':510*(b:ℝ)*((2:ℝ)^q)*R ≤ 510*(b:ℝ)*((2:ℝ)^(2*q))*R := by
    gcongr
  linarith

private lemma qF {x y:ℝ} (hy:0 ≤ y) (h:x^2 ≤ y^2):x ≤ y := by
  nlinarith

private lemma typeII_dyadic_block_bound
    {k h j shift:ℕ} (hk:2^1617 ≤ k) (hh1:1 ≤ h) (hh2:h ≤ 2)
    (hj1:Nat.log 2 k/4-1 ≤ j) (hj2:j ≤ Nat.log 2 k/2-Nat.log 2 k/10+2)
    (a b_w:ℕ → ℝ)
    (hAB:(∑ m ∈ Ioc (2^j) (2*2^j),(a m)^2) *
        (∑ n ∈ Icc (k.sqrt/(2*2^j)+1) ((2*k).sqrt/2^j),(b_w n)^2) ≤
        4*Real.sqrt ((2:ℝ)^Nat.log 2 k)*(Nat.log 2 k:ℝ)^5) :
    let b := Nat.log 2 k
    let N₀ := k.sqrt
    let N₁ := (2*k).sqrt
    let M := 2^j
    let X:ℝ := (h:ℝ)*(k:ℝ)
    ‖∑ m ∈ Ioc M (2*M),(a m:ℂ) *
      ∑ n ∈ Icc (N₀/(2*M)+1) (N₁/M),
        if N₀ < m*n ∧ m*n ≤ N₁ ∧ n+shift ≤ m then
          (b_w n:ℂ)*e (X/((m:ℝ)*(n:ℝ)))
        else 0‖ ≤
      100*(b:ℝ)^2*Real.sqrt (b:ℝ) *
        Real.sqrt ((2:ℝ)^(b-((b/4-1)/3))) := by
  intro b N₀ N₁ M X
  set L₁ := N₀/(2*M)+1
  set L₂ := N₁/M
  set e_min := (b/4-1)/3
  have hb:1617 ≤ b := qH hk
  have hk0:k ≠ 0 := (qR hk).ne'
  clear hk
  by_cases hL:L₁ ≤ L₂
  · set S2:ℝ := Real.sqrt ((2:ℝ)^b)
    have hS2_pos:0 < S2 := Real.sqrt_pos.mpr (by positivity)
    have hS2_sq:S2^2=(2:ℝ)^b := Real.sq_sqrt (by positivity)
    have hM2:2 ≤ M := by
      dsimp only [M]
      exact le_trans (by norm_num:2 ≤ 2^1) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hMpos:(0:ℝ) < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
    have hL₁_pos:1 ≤ L₁ := Nat.succ_pos _
    have hL₁_lo:S2/(4*(M:ℝ)) ≤ (L₁:ℝ) := by
      have hlt:N₀ < L₁*(2*M) := by
        dsimp only [L₁]
        have := Nat.lt_div_mul_add (a := N₀) (b := 2*M) (by omega)
        linarith
      have hltR:(N₀:ℝ) ≤ (L₁:ℝ)*(2*(M:ℝ)) := by exact_mod_cast hlt.le
      have hN0 := wh hk0
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hL₂_hi:(L₂:ℝ) ≤ 2*S2/(M:ℝ) := by
      have h1:(L₂:ℝ) ≤ (N₁:ℝ)/(M:ℝ) := Nat.cast_div_le
      have h2:(N₁:ℝ) ≤ 2*S2 := wi (k := k)
      exact h1.trans (div_le_div_of_nonneg_right h2 hMpos.le)
    have hX_lo:(2:ℝ)^b ≤ X := by
      dsimp only [X]
      have h1:(2:ℝ)^b ≤ (k:ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hk0
      have h2:(1:ℝ) ≤ (h:ℝ) := by exact_mod_cast hh1
      nlinarith
    have hX_hi:X ≤ 4*(2:ℝ)^b := by
      dsimp only [X]
      have hk_lt:(k:ℝ) ≤ 2*(2:ℝ)^b := by
        have:k ≤ 2^(b+1) := (Nat.lt_pow_succ_log_self (by norm_num) k).le
        have hR:(k:ℝ) ≤ (2:ℝ)^(b+1) := by exact_mod_cast this
        rw [pow_succ'] at hR; exact hR
      have h2:(h:ℝ) ≤ 2 := by exact_mod_cast hh2
      nlinarith
    have hX_pos:0 < X := lt_of_lt_of_le (by positivity) hX_lo
    set Km:ℝ := 15*Real.sqrt (X/(M:ℝ))/(L₁:ℝ) +
      32*(M:ℝ)*Real.sqrt ((M:ℝ)/X)*(L₂:ℝ)
    have hKm_nn:0 ≤ Km := by dsimp [Km]; positivity
    have hKm_le:Km ≤ 184*Real.sqrt (M:ℝ) := by
      have h1:15*Real.sqrt (X/(M:ℝ))/(L₁:ℝ) ≤ 120*Real.sqrt (M:ℝ) := by
        have hsq:Real.sqrt (X/(M:ℝ)) ≤ 2*S2/Real.sqrt (M:ℝ) := by
          calc Real.sqrt (X/(M:ℝ))
              ≤ Real.sqrt (4*(2:ℝ)^b/(M:ℝ)) :=
                Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hX_hi hMpos.le)
            _=Real.sqrt (4*(2:ℝ)^b)/Real.sqrt (M:ℝ) := Real.sqrt_div (by positivity) _
            _=2*S2/Real.sqrt (M:ℝ) := by
                rw [Real.sqrt_mul (by norm_num),show Real.sqrt (4:ℝ)=2 by norm_num]
        calc 15*Real.sqrt (X/(M:ℝ))/(L₁:ℝ)
            ≤ 15*(2*S2/Real.sqrt (M:ℝ))/(S2/(4*(M:ℝ))) :=
              div_le_div₀ (by positivity) (by linarith) (by positivity) hL₁_lo
          _=120*((M:ℝ)/Real.sqrt (M:ℝ)) := by field_simp [hS2_pos.ne',hMpos.ne']; ring
          _=120*Real.sqrt (M:ℝ) := by rw [Real.div_sqrt]
      have h2:32*(M:ℝ)*Real.sqrt ((M:ℝ)/X)*(L₂:ℝ) ≤ 64*Real.sqrt (M:ℝ) := by
        have hsq:Real.sqrt ((M:ℝ)/X) ≤ Real.sqrt (M:ℝ)/S2 := by
          calc Real.sqrt ((M:ℝ)/X)
              ≤ Real.sqrt ((M:ℝ)/(2:ℝ)^b) :=
                Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hMpos.le (by positivity) hX_lo)
            _=Real.sqrt (M:ℝ)/S2 := Real.sqrt_div hMpos.le _
        calc 32*(M:ℝ)*Real.sqrt ((M:ℝ)/X)*(L₂:ℝ)
            ≤ 32*(M:ℝ)*(Real.sqrt (M:ℝ)/S2)*(2*S2/(M:ℝ)) := by gcongr
          _=64*Real.sqrt (M:ℝ) := by field_simp [hS2_pos.ne',hMpos.ne']; ring
      linarith
    have hcard_le:((Icc L₁ L₂).card:ℝ) ≤ (L₂:ℝ) := by
      rw [Nat.card_Icc]
      exact_mod_cast (show L₂+1-L₁ ≤ L₂ by omega)
    have hAB_nn:0 ≤ (∑ m ∈ Ioc M (2*M),(a m)^2)*(∑ n ∈ Icc L₁ L₂,(b_w n)^2) :=
      mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hsq_goal:‖∑ m ∈ Ioc M (2*M),(a m:ℂ) *
        ∑ n ∈ Icc L₁ L₂,
          if N₀ < m*n ∧ m*n ≤ N₁ ∧ n+shift ≤ m then
            (b_w n:ℂ)*e (X/((m:ℝ)*(n:ℝ)))
          else 0‖ ^ 2 ≤
        (100*(b:ℝ)^2*Real.sqrt (b:ℝ)*Real.sqrt ((2:ℝ)^(b-e_min)))^2 := by
      have hRHS_eq:(100*(b:ℝ)^2*Real.sqrt (b:ℝ) *
          Real.sqrt ((2:ℝ)^(b-e_min)))^2 =
          10000*(b:ℝ)^5*(2:ℝ)^(b-e_min) := by
        rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
        ring
      rw [hRHS_eq]
      by_cases hj_lo:j ≤ 3*b/8
      · set eH := j/3
        set H := 2^eH
        have hH1:1 ≤ H := Nat.one_le_pow _ _ (by norm_num)
        have hHpos:(0:ℝ) < (H:ℝ) := by exact_mod_cast hH1
        have hbil := zu hX_pos (N₀ := N₀) (N₁ := N₁)
          (M := M) (L₁ := L₁) (L₂ := L₂) (shift := shift) (H := H) hM2 hL₁_pos hH1 a b_w
        have hH_le_M:(H:ℝ)*Real.sqrt (H:ℝ) ≤ Real.sqrt (M:ℝ) := by
          have hpow:(H:ℝ)^3 ≤ (M:ℝ) := by
            dsimp only [H,M,eH]
            have:(2^(j/3))^3 ≤ 2^j := by
              rw [← pow_mul]
              exact Nat.pow_le_pow_right (by norm_num) (by omega)
            exact_mod_cast this
          apply qF (Real.sqrt_nonneg _)
          rw [mul_pow,Real.sq_sqrt hHpos.le,Real.sq_sqrt hMpos.le]
          linarith [show (H:ℝ)^2*(H:ℝ)=(H:ℝ)^3 by ring]
        have hinside:(M:ℝ)+2*Km*(H:ℝ)*Real.sqrt (H:ℝ) ≤ 369*(M:ℝ) := by
          have h1:Km*((H:ℝ)*Real.sqrt (H:ℝ)) ≤ (184*Real.sqrt (M:ℝ))*Real.sqrt (M:ℝ) :=
            mul_le_mul hKm_le hH_le_M (by positivity) (by positivity)
          rw [mul_assoc,Real.mul_self_sqrt hMpos.le] at h1
          linarith
        have hMH_le:(M:ℝ)*(H:ℝ) ≤ S2 := by
          have hpow:(M*H)^2 ≤ 2^b := by
            dsimp only [M,H,eH]
            rw [← pow_add,← pow_mul]
            exact Nat.pow_le_pow_right (by norm_num) (by omega)
          have hpowR:((M:ℝ)*(H:ℝ))^2 ≤ (2:ℝ)^b := by exact_mod_cast hpow
          exact Real.le_sqrt_of_sq_le hpowR
        have hfac:((((Icc L₁ L₂).card+H:ℕ):ℝ)/(H:ℝ)) ≤ 3*S2/((M:ℝ)*(H:ℝ)) := by
          push_cast
          have hH_le:(H:ℝ) ≤ S2/(M:ℝ) := (le_div_iff₀ hMpos).mpr (by linarith)
          have h3eq:2*S2/(M:ℝ)+S2/(M:ℝ)=3*S2/(M:ℝ) := by ring
          have hnum:((Icc L₁ L₂).card:ℝ)+(H:ℝ) ≤ 3*S2/(M:ℝ) := by linarith
          calc (((Icc L₁ L₂).card:ℝ)+(H:ℝ))/(H:ℝ)
              ≤ (3*S2/(M:ℝ))/(H:ℝ) := div_le_div_of_nonneg_right hnum hHpos.le
            _=3*S2/((M:ℝ)*(H:ℝ)) := by rw [div_div]
        have he_ge:e_min ≤ eH := by dsimp only [e_min,eH]; omega
        have hpow_div:(2:ℝ)^b/(H:ℝ) ≤ (2:ℝ)^(b-e_min) := by
          rw [div_le_iff₀ hHpos]
          have hnat:2^b ≤ 2^(b-e_min)*H := by
            dsimp only [H]
            rw [← pow_add]
            exact Nat.pow_le_pow_right (by norm_num) (by omega)
          exact_mod_cast hnat
        calc ‖∑ m ∈ Ioc M (2*M),_‖ ^ 2
            ≤ (∑ m ∈ Ioc M (2*M),(a m)^2)*(∑ n ∈ Icc L₁ L₂,(b_w n)^2) *
                ((((Icc L₁ L₂).card+H:ℕ):ℝ)/(H:ℝ)) *
                ((M:ℝ)+2*Km*(H:ℝ)*Real.sqrt (H:ℝ)) := hbil
          _ ≤ (4*S2*(b:ℝ)^5)*(3*S2/((M:ℝ)*(H:ℝ)))*(369*(M:ℝ)) := by
              have hnn2:0 ≤ ((((Icc L₁ L₂).card+H:ℕ):ℝ)/(H:ℝ)) := by positivity
              have hnn3:0 ≤ (M:ℝ)+2*Km*(H:ℝ)*Real.sqrt (H:ℝ) := by positivity
              exact mul_le_mul (mul_le_mul hAB hfac hnn2 (by positivity)) hinside hnn3 (by positivity)
          _=4428*(b:ℝ)^5*(S2^2/(H:ℝ)) := by field_simp [hMpos.ne',hHpos.ne']; ring
          _=4428*(b:ℝ)^5*((2:ℝ)^b/(H:ℝ)) := by rw [hS2_sq]
          _ ≤ 4428*(b:ℝ)^5*(2:ℝ)^(b-e_min) :=
              mul_le_mul_of_nonneg_left hpow_div (by positivity)
          _ ≤ 10000*(b:ℝ)^5*(2:ℝ)^(b-e_min) := by
              have hnn:0 ≤ (b:ℝ)^5*(2:ℝ)^(b-e_min) := by positivity
              linarith
      · push Not at hj_lo
        have hL₂_1:1 ≤ L₂ := by omega
        have hL₂_pos:(0:ℝ) < (L₂:ℝ) := by exact_mod_cast hL₂_1
        have hbil := zu hX_pos (N₀ := N₀) (N₁ := N₁)
          (M := M) (L₁ := L₁) (L₂ := L₂) (shift := shift) (H := L₂) hM2 hL₁_pos hL₂_1 a b_w
        have hfac:((((Icc L₁ L₂).card+L₂:ℕ):ℝ)/(L₂:ℝ)) ≤ 2 := by
          push_cast
          rw [div_le_iff₀ hL₂_pos]
          linarith
        have hL2_pow:Real.sqrt (M:ℝ)*(L₂:ℝ)*Real.sqrt (L₂:ℝ) ≤ 3*(M:ℝ) := by
          have h1:Real.sqrt (M:ℝ)*(L₂:ℝ)*Real.sqrt (L₂:ℝ) ≤
              Real.sqrt (M:ℝ)*(2*S2/(M:ℝ))*Real.sqrt (2*S2/(M:ℝ)) := by gcongr
          have h2:(Real.sqrt (M:ℝ)*(2*S2/(M:ℝ))*Real.sqrt (2*S2/(M:ℝ)))^2 =
              8*(2:ℝ)^b*S2/(M:ℝ)^2 := by
            rw [mul_pow,mul_pow,Real.sq_sqrt hMpos.le,Real.sq_sqrt (by positivity)]
            field_simp [hMpos.ne']
            nlinarith [hS2_sq]
          have h3:8*(2:ℝ)^b*S2/(M:ℝ)^2 ≤ (3*(M:ℝ))^2 := by
            rw [div_le_iff₀ (by positivity)]
            apply qF (by positivity)
            have hpow:(2:ℝ)^(3*b) ≤ (M:ℝ)^8 := by
              dsimp only [M]
              have:2^(3*b) ≤ (2^j)^8 := by
                rw [← pow_mul]
                exact Nat.pow_le_pow_right (by norm_num) (by omega)
              exact_mod_cast this
            have hL:(8*(2:ℝ)^b*S2)^2=64*(2:ℝ)^(3*b) := by
              rw [mul_pow,mul_pow,hS2_sq,← pow_mul,mul_assoc,← pow_add,
                show b*2+b=3*b by omega]
              norm_num
            have hR:((3*(M:ℝ))^2*(M:ℝ)^2)^2=81*(M:ℝ)^8 := by ring
            rw [hL,hR]
            have hnn:0 ≤ (2:ℝ)^(3*b) := by positivity
            linarith
          have hsq:Real.sqrt (M:ℝ)*(2*S2/(M:ℝ))*Real.sqrt (2*S2/(M:ℝ)) ≤
              3*(M:ℝ) :=
            qF (by positivity) (by rw [h2]; exact h3)
          exact h1.trans hsq
        have hinside:(M:ℝ)+2*Km*(L₂:ℝ)*Real.sqrt (L₂:ℝ) ≤ 1105*(M:ℝ) := by
          have h1:Km*((L₂:ℝ)*Real.sqrt (L₂:ℝ)) ≤
              (184*Real.sqrt (M:ℝ))*((L₂:ℝ)*Real.sqrt (L₂:ℝ)) :=
            mul_le_mul_of_nonneg_right hKm_le (by positivity)
          linarith [show 184*Real.sqrt (M:ℝ)*((L₂:ℝ)*Real.sqrt (L₂:ℝ)) =
            184*(Real.sqrt (M:ℝ)*(L₂:ℝ)*Real.sqrt (L₂:ℝ)) by ring]
        have hS2M:S2*(M:ℝ) ≤ (2:ℝ)^(b-e_min) := by
          apply qF (by positivity)
          rw [mul_pow,hS2_sq,← pow_mul]
          dsimp only [M]
          have hnat:2^b*(2^j)^2 ≤ 2^((b-e_min)*2) := by
            rw [← pow_mul,← pow_add]
            exact Nat.pow_le_pow_right (by norm_num) (by dsimp only [e_min]; omega)
          exact_mod_cast hnat
        calc ‖∑ m ∈ Ioc M (2*M),_‖ ^ 2
            ≤ (∑ m ∈ Ioc M (2*M),(a m)^2)*(∑ n ∈ Icc L₁ L₂,(b_w n)^2) *
                ((((Icc L₁ L₂).card+L₂:ℕ):ℝ)/(L₂:ℝ)) *
                ((M:ℝ)+2*Km*(L₂:ℝ)*Real.sqrt (L₂:ℝ)) := hbil
          _ ≤ (4*S2*(b:ℝ)^5)*2*(1105*(M:ℝ)) := by
              have hnn2:0 ≤ ((((Icc L₁ L₂).card+L₂:ℕ):ℝ)/(L₂:ℝ)) := by positivity
              have hnn3:0 ≤ (M:ℝ)+2*Km*(L₂:ℝ)*Real.sqrt (L₂:ℝ) := by positivity
              exact mul_le_mul (mul_le_mul hAB hfac hnn2 (by positivity)) hinside hnn3 (by positivity)
          _=8840*(b:ℝ)^5*(S2*(M:ℝ)) := by ring
          _ ≤ 8840*(b:ℝ)^5*(2:ℝ)^(b-e_min) :=
              mul_le_mul_of_nonneg_left hS2M (by positivity)
          _ ≤ 10000*(b:ℝ)^5*(2:ℝ)^(b-e_min) := by
              have hnn:0 ≤ (b:ℝ)^5*(2:ℝ)^(b-e_min) := by positivity
              linarith
    exact qF (by positivity) hsq_goal
  · have hemp:Icc L₁ L₂ = ∅ := Finset.Icc_eq_empty hL
    simp only [hemp,Finset.sum_empty,mul_zero,Finset.sum_const_zero,norm_zero]
    positivity

private lemma wF
    {k h shift:ℕ} (hk:2^1617 ≤ k) (hh1:1 ≤ h) (hh2:h ≤ 2)
    (a b_w:ℕ → ℝ)
    (hb_zero:∀ n ≤ 2^(Nat.log 2 k/10),b_w n=0)
    (hAB:∀ j ∈ Icc (Nat.log 2 k/4-1) (Nat.log 2 k/2-Nat.log 2 k/10+2),
      (∑ m ∈ Ioc (2^j) (2*2^j),(a m)^2) *
        (∑ n ∈ Icc (k.sqrt/(2*2^j)+1) ((2*k).sqrt/2^j),(b_w n)^2) ≤
        4*Real.sqrt ((2:ℝ)^Nat.log 2 k)*(Nat.log 2 k:ℝ)^5) :
    let b := Nat.log 2 k
    let q := b/10
    let N₀ := k.sqrt
    let N₁ := (2*k).sqrt
    let X:ℝ := (h:ℝ)*(k:ℝ)
    ‖∑ m ∈ Ioc (2^q) N₁,(a m:ℂ) *
      ∑ n ∈ Ioc (2^q) N₁,
        if N₀ < m*n ∧ m*n ≤ N₁ ∧ n+shift ≤ m then
          (b_w n:ℂ)*e (X/((m:ℝ)*(n:ℝ)))
        else 0‖ ≤
      100*(b:ℝ)^3*Real.sqrt (b:ℝ) *
        Real.sqrt ((2:ℝ)^(b-((b/4-1)/3))) := by
  intro b q N₀ N₁ X
  set j_min := b/4-1
  set j_max := b/2-q+2
  set e_min := (b/4-1)/3
  have hb:1617 ≤ b := qH hk
  have hk0:k ≠ 0 := (qR hk).ne'
  have h2b:2^b ≤ k := Nat.pow_log_le_self 2 hk0
  have h2q_pos:0 < 2^q := Nat.pow_pos (by norm_num)
  have h2jmin_pos:1 ≤ 2^j_min := Nat.one_le_pow _ _ (by norm_num)
  have hN0_ge:2^(b/2) ≤ N₀ := by
    apply Nat.le_sqrt'.mpr
    calc (2^(b/2))^2=2^(2*(b/2)) := by rw [← pow_mul,mul_comm]
      _ ≤ 2^b := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ k := h2b
  have hN1_lt:N₁ < 2^(b/2+2) := by
    have hlt:2*k < (2^(b/2+2))^2 := by
      have hklt:k < 2^(b+1) := Nat.lt_pow_succ_log_self (by norm_num) k
      have hpow:2^(b+2) ≤ (2^(b/2+2))^2 := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2k:2*k < 2^(b+2) := by rw [pow_succ']; omega
      exact lt_of_lt_of_le h2k hpow
    exact Nat.sqrt_lt'.mpr hlt
  let g:ℕ → ℂ := fun m => (a m:ℂ) *
    ∑ n ∈ Ioc (2^q) N₁,
      if N₀ < m*n ∧ m*n ≤ N₁ ∧ n+shift ≤ m then
        (b_w n:ℂ)*e (X/((m:ℝ)*(n:ℝ)))
      else 0
  have hg_zero:∀ m,¬(2^j_min < m ∧ m ≤ 2^(j_max+1)) → g m=0 := by
    intro m hnot
    dsimp only [g]
    suffices h0:(∑ n ∈ Ioc (2^q) N₁,
        if N₀ < m*n ∧ m*n ≤ N₁ ∧ n+shift ≤ m then
          (b_w n:ℂ)*e (X/((m:ℝ)*(n:ℝ)))
        else 0)=0 by rw [h0,mul_zero]
    refine Finset.sum_eq_zero fun n hn => ?_
    rw [mem_Ioc] at hn
    rw [if_neg]
    intro ⟨hlo,hhi,hnm⟩
    apply hnot
    constructor
    · by_contra hm_le
      push Not at hm_le
      have hmn_le:m*n ≤ m*m := Nat.mul_le_mul_left m (by omega)
      have hmm_le:m*m ≤ 2^(2*j_min) := by
        calc m*m ≤ 2^j_min*2^j_min := Nat.mul_le_mul hm_le hm_le
          _=2^(2*j_min) := by rw [← pow_add,two_mul]
      have h2j:2^(2*j_min) ≤ 2^(b/2) :=
        Nat.pow_le_pow_right (by norm_num) (by dsimp only [j_min]; omega)
      omega
    · by_contra hm_gt
      push Not at hm_gt
      have hmn_ge:2^(j_max+1)*2^q ≤ m*n :=
        Nat.mul_le_mul hm_gt.le hn.1.le
      have hpow:2^(b/2+2) ≤ 2^(j_max+1)*2^q := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by dsimp only [j_max]; omega)
      omega
  have hrew_outer:∑ m ∈ Ioc (2^q) N₁,g m =
      ∑ m ∈ Ioc (2^j_min) (2^(j_max+1)),g m := by
    have h1:∑ m ∈ Ioc (2^q) N₁,g m =
        ∑ m ∈ (Ioc (2^q) N₁) ∪ (Ioc (2^j_min) (2^(j_max+1))),g m := by
      refine Finset.sum_subset Finset.subset_union_left fun m hm hnot => ?_
      rw [mem_union] at hm
      have hm2:m ∈ Ioc (2^j_min) (2^(j_max+1)) := hm.resolve_left hnot
      rw [mem_Ioc] at hm2
      have hq_le:2^q ≤ 2^j_min :=
        Nat.pow_le_pow_right (by norm_num) (by dsimp only [q,j_min]; omega)
      have hm_gt_N1:N₁ < m := by
        by_contra hle; push Not at hle
        exact hnot (mem_Ioc.mpr ⟨lt_of_le_of_lt hq_le hm2.1,hle⟩)
      dsimp only [g]
      suffices h0:(∑ n ∈ Ioc (2^q) N₁,
          if N₀ < m*n ∧ m*n ≤ N₁ ∧ n+shift ≤ m then
            (b_w n:ℂ)*e (X/((m:ℝ)*(n:ℝ)))
          else 0)=0 by rw [h0,mul_zero]
      refine Finset.sum_eq_zero fun n hn => ?_
      rw [mem_Ioc] at hn
      rw [if_neg]
      intro ⟨_,hhi,_⟩
      have hn_pos:0 < n := lt_trans h2q_pos hn.1
      have h1:m ≤ m*n := Nat.le_mul_of_pos_right m hn_pos
      omega
    have h2:∑ m ∈ Ioc (2^j_min) (2^(j_max+1)),g m =
        ∑ m ∈ (Ioc (2^q) N₁) ∪ (Ioc (2^j_min) (2^(j_max+1))),g m := by
      refine Finset.sum_subset Finset.subset_union_right fun m _ hnot => ?_
      rw [mem_Ioc] at hnot
      exact hg_zero m hnot
    rw [h1,h2]
  have hdyadic:∑ m ∈ Ioc (2^j_min) (2^(j_max+1)),g m =
      ∑ j ∈ Icc j_min j_max,∑ m ∈ Ioc (2^j) (2*2^j),g m := by
    have hunion:Ioc (2^j_min) (2^(j_max+1)) =
        (Icc j_min j_max).biUnion (fun j => Ioc (2^j) (2*2^j)) := by
      ext m
      simp only [mem_Ioc,Finset.mem_biUnion,mem_Icc]
      constructor
      · intro ⟨hlo,hhi⟩
        have hm1_pos:m-1 ≠ 0 := by omega
        refine ⟨Nat.log 2 (m-1),?_,?_,?_⟩
        · have hm1:2^j_min ≤ m-1 := by omega
          have h1:j_min ≤ Nat.log 2 (m-1) := Nat.le_log_of_pow_le (by norm_num) hm1
          have hm2:m-1 < 2^(j_max+1) := by omega
          have h2:Nat.log 2 (m-1) < j_max+1 := Nat.log_lt_of_lt_pow hm1_pos hm2
          omega
        · have hle:2^Nat.log 2 (m-1) ≤ m-1 := Nat.pow_log_le_self 2 hm1_pos
          omega
        · have hlt:m-1 < 2^(Nat.log 2 (m-1)+1) :=
            Nat.lt_pow_succ_log_self (by norm_num) (m-1)
          rw [pow_succ'] at hlt
          omega
      · rintro ⟨j,⟨hj1,hj2⟩,h1,h2⟩
        have hlo:2^j_min ≤ 2^j := Nat.pow_le_pow_right (by norm_num) hj1
        have hhi:2*2^j ≤ 2^(j_max+1) := by
          rw [← pow_succ']
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
    rw [hunion,Finset.sum_biUnion]
    intro j₁ _ j₂ _ hne
    change Disjoint (Ioc (2^j₁) (2*2^j₁)) (Ioc (2^j₂) (2*2^j₂))
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    rw [mem_Ioc] at hm1 hm2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have:2*2^j₁ ≤ 2^j₂ := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · have:2*2^j₂ ≤ 2^j₁ := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  have hinner_eq:∀ j ∈ Icc j_min j_max,∀ m ∈ Ioc (2^j) (2*2^j),
      g m=(a m:ℂ) *
        ∑ n ∈ Icc (N₀/(2*2^j)+1) (N₁/2^j),
          if N₀ < m*n ∧ m*n ≤ N₁ ∧ n+shift ≤ m then
            (b_w n:ℂ)*e (X/((m:ℝ)*(n:ℝ)))
          else 0 := by
    intro j _ m hm
    rw [mem_Ioc] at hm
    dsimp only [g]
    congr 1
    let fn:ℕ → ℂ := fun n =>
      if N₀ < m*n ∧ m*n ≤ N₁ ∧ n+shift ≤ m then
        (b_w n:ℂ)*e (X/((m:ℝ)*(n:ℝ)))
      else 0
    have h1:∑ n ∈ Ioc (2^q) N₁,fn n =
        ∑ n ∈ (Ioc (2^q) N₁) ∪ (Icc (N₀/(2*2^j)+1) (N₁/2^j)),fn n := by
      refine Finset.sum_subset Finset.subset_union_left fun n _ hnot => ?_
      dsimp only [fn]
      by_cases hc:N₀ < m*n ∧ m*n ≤ N₁ ∧ n+shift ≤ m
      · rw [if_pos hc]
        have hn_le_N1:n ≤ N₁ := le_trans (Nat.le_mul_of_pos_left n (by omega)) hc.2.1
        have hn_le_V:n ≤ 2^q := by
          by_contra hgt; push Not at hgt
          exact hnot (mem_Ioc.mpr ⟨hgt,hn_le_N1⟩)
        rw [hb_zero n hn_le_V]; simp
      · rw [if_neg hc]
    have h2:∑ n ∈ Icc (N₀/(2*2^j)+1) (N₁/2^j),fn n =
        ∑ n ∈ (Ioc (2^q) N₁) ∪ (Icc (N₀/(2*2^j)+1) (N₁/2^j)),fn n := by
      refine Finset.sum_subset Finset.subset_union_right fun n _ hnot => ?_
      dsimp only [fn]
      rw [if_neg]
      intro ⟨hlo,hhi,_⟩
      apply hnot
      rw [mem_Icc]
      have h2j0:0 < 2*2^j := by positivity
      have hj0:0 < 2^j := by positivity
      have hlo':N₀/(2*2^j) < n := by
        apply (Nat.div_lt_iff_lt_mul h2j0).mpr
        calc N₀ < m*n := hlo
          _ ≤ (2*2^j)*n := Nat.mul_le_mul_right n hm.2
          _=n*(2*2^j) := mul_comm _ _
      have hhi':n ≤ N₁/2^j := by
        apply (Nat.le_div_iff_mul_le hj0).mpr
        calc n*2^j=2^j*n := mul_comm _ _
          _ ≤ m*n := Nat.mul_le_mul_right n hm.1.le
          _ ≤ N₁ := hhi
      omega
    rw [h1,h2]
  have hsum_eq:∑ m ∈ Ioc (2^q) N₁,g m =
      ∑ j ∈ Icc j_min j_max,∑ m ∈ Ioc (2^j) (2*2^j),(a m:ℂ) *
        ∑ n ∈ Icc (N₀/(2*2^j)+1) (N₁/2^j),
          if N₀ < m*n ∧ m*n ≤ N₁ ∧ n+shift ≤ m then
            (b_w n:ℂ)*e (X/((m:ℝ)*(n:ℝ)))
          else 0 := by
    rw [hrew_outer,hdyadic]
    refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun m hm => hinner_eq j hj m hm
  change ‖∑ m ∈ Ioc (2^q) N₁,g m‖ ≤ _
  rw [hsum_eq]
  calc ‖∑ j ∈ Icc j_min j_max,_‖
      ≤ ∑ j ∈ Icc j_min j_max,‖∑ m ∈ Ioc (2^j) (2*2^j),(a m:ℂ) *
          ∑ n ∈ Icc (N₀/(2*2^j)+1) (N₁/2^j),
            if N₀ < m*n ∧ m*n ≤ N₁ ∧ n+shift ≤ m then
              (b_w n:ℂ)*e (X/((m:ℝ)*(n:ℝ)))
            else 0‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Icc j_min j_max,
          (100*(b:ℝ)^2*Real.sqrt (b:ℝ)*Real.sqrt ((2:ℝ)^(b-e_min))) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' := mem_Icc.mp hj
        exact typeII_dyadic_block_bound hk hh1 hh2 hj'.1 hj'.2 a b_w (hAB j hj)
    _=((Icc j_min j_max).card:ℝ) *
          (100*(b:ℝ)^2*Real.sqrt (b:ℝ)*Real.sqrt ((2:ℝ)^(b-e_min))) := by
        rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ (b:ℝ)*(100*(b:ℝ)^2*Real.sqrt (b:ℝ)*Real.sqrt ((2:ℝ)^(b-e_min))) := by
        have hc:((Icc j_min j_max).card:ℝ) ≤ (b:ℝ) := by
          rw [Nat.card_Icc]
          exact_mod_cast (show j_max+1-j_min ≤ b by dsimp only [j_min,j_max,q]; omega)
        exact mul_le_mul_of_nonneg_right hc (by positivity)
    _=100*(b:ℝ)^3*Real.sqrt (b:ℝ)*Real.sqrt ((2:ℝ)^(b-e_min)) := by ring

private lemma typeII_total_bound {k h:ℕ} (hk:2^1617 ≤ k) (hh1:1 ≤ h) (hh2:h ≤ 2) :
    let b := Nat.log 2 k
    let q := b/10
    let N₀ := k.sqrt
    let N₁ := (2*k).sqrt
    let X:ℝ := (h:ℝ)*(k:ℝ)
    ‖∑ m ∈ Ioc (2^q) N₁,(Λ m:ℂ) *
      ∑ n ∈ Ioc (2^q) N₁,
        if N₀ < m*n ∧ m*n ≤ N₁ then
          (wI (2^q) n:ℂ)*e (X/((m:ℝ)*(n:ℝ)))
        else 0‖ ≤
      200*(b:ℝ)^3*Real.sqrt (b:ℝ) *
        Real.sqrt ((2:ℝ)^(b-((b/4-1)/3))) := by
  intro b q N₀ N₁ X
  set e_min := (b/4-1)/3
  have hb:1617 ≤ b := qH hk
  have hlogN1:Real.log (N₁:ℝ)+1 ≤ (b:ℝ) := wj hk
  let S3a:ℂ := ∑ m ∈ Ioc (2^q) N₁,(Λ m:ℂ) *
    ∑ n ∈ Ioc (2^q) N₁,
      if N₀ < m*n ∧ m*n ≤ N₁ ∧ n+0 ≤ m then
        (wI (2^q) n:ℂ)*e (X/((m:ℝ)*(n:ℝ)))
      else 0
  let lamGt:ℕ → ℝ := fun m => if 2^q < m then Λ m else 0
  let S3b:ℂ := ∑ n ∈ Ioc (2^q) N₁,(wI (2^q) n:ℂ) *
    ∑ m ∈ Ioc (2^q) N₁,
      if N₀ < n*m ∧ n*m ≤ N₁ ∧ m+1 ≤ n then
        (lamGt m:ℂ)*e (X/((n:ℝ)*(m:ℝ)))
      else 0
  have hsplit:(∑ m ∈ Ioc (2^q) N₁,(Λ m:ℂ) *
      ∑ n ∈ Ioc (2^q) N₁,
        if N₀ < m*n ∧ m*n ≤ N₁ then
          (wI (2^q) n:ℂ)*e (X/((m:ℝ)*(n:ℝ)))
        else 0)=S3a+S3b := by
    have hS3b_swap:S3b = ∑ m ∈ Ioc (2^q) N₁,(Λ m:ℂ) *
        ∑ n ∈ Ioc (2^q) N₁,
          if N₀ < m*n ∧ m*n ≤ N₁ ∧ m < n then
            (wI (2^q) n:ℂ)*e (X/((m:ℝ)*(n:ℝ)))
          else 0 := by
      dsimp only [S3b]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n _ => ?_
      rw [mem_Ioc] at hm
      have hlg:lamGt m=Λ m := if_pos hm.1
      have hiff:(N₀ < n*m ∧ n*m ≤ N₁ ∧ m+1 ≤ n) ↔ (N₀ < m*n ∧ m*n ≤ N₁ ∧ m < n) := by
        rw [mul_comm n m]; omega
      by_cases hc:N₀ < m*n ∧ m*n ≤ N₁ ∧ m < n
      · rw [if_pos (hiff.mpr hc),if_pos hc,hlg,mul_comm (n:ℝ) (m:ℝ)]; ring
      · rw [if_neg (fun h => hc (hiff.mp h)),if_neg hc]; ring
    rw [hS3b_swap]
    dsimp only [S3a]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← mul_add,← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases h1:N₀ < m*n ∧ m*n ≤ N₁
    · by_cases h2:n ≤ m
      · rw [if_pos h1,if_pos ⟨h1.1,h1.2,by omega⟩,if_neg (by omega),add_zero]
      · rw [if_pos h1,if_neg (by omega),if_pos ⟨h1.1,h1.2,by omega⟩,zero_add]
    · rw [if_neg h1,if_neg (fun h => h1 ⟨h.1,h.2.1⟩),if_neg (fun h => h1 ⟨h.1,h.2.1⟩),add_zero]
  have hlog2M:∀ j ∈ Icc (b/4-1) (b/2-q+2),
      Real.log ((2*2^j:ℕ):ℝ)+1 ≤ (b:ℝ) := by
    intro j hj
    rw [mem_Icc] at hj
    have hpow:((2*2^j:ℕ):ℝ)=(2:ℝ)^(j+1) := by
      push_cast; rw [pow_succ']
    rw [hpow,Real.log_pow]
    have hlog2:Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hj_le:((j+1:ℕ):ℝ)+1 ≤ (b:ℝ) := by
      exact_mod_cast (show j+1+1 ≤ b by omega)
    nlinarith [Real.log_two_gt_d9]
  have hlam_sq:∀ (s:Finset ℕ) (B:ℕ),1 ≤ B → (∀ x ∈ s,x ≤ B) →
      ∑ x ∈ s,(Λ x)^2 ≤ (s.card:ℝ)*(Real.log (B:ℝ))^2 := by
    intro s B hB hs
    calc ∑ x ∈ s,(Λ x)^2
        ≤ ∑ _x ∈ s,(Real.log (B:ℝ))^2 := by
          refine Finset.sum_le_sum fun x hx => ?_
          have h1:0 ≤ Λ x := ArithmeticFunction.vonMangoldt_nonneg
          have h2:Λ x ≤ Real.log (B:ℝ) := by
            rcases Nat.eq_zero_or_pos x with rfl | hxpos
            · simp; exact Real.log_nonneg (by exact_mod_cast hB)
            · exact ArithmeticFunction.vonMangoldt_le_log.trans
                (Real.log_le_log (by exact_mod_cast hxpos) (by exact_mod_cast hs x hx))
          exact pow_le_pow_left₀ h1 h2 2
      _=(s.card:ℝ)*(Real.log (B:ℝ))^2 := by rw [Finset.sum_const,nsmul_eq_mul]
  have hB_sq:∀ (s:Finset ℕ) (B:ℕ),1 ≤ B → (∀ x ∈ s,1 ≤ x ∧ x ≤ B) →
      ∑ x ∈ s,(wI (2^q) x)^2 ≤ (B:ℝ)*(Real.log (B:ℝ)+1)^3 := by
    intro s B hB hs
    calc ∑ x ∈ s,(wI (2^q) x)^2
        ≤ ∑ x ∈ s,((x.divisors.card:ℝ)^2) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (vaughanB_abs_le (2^q) x) 2
      _ ≤ ∑ x ∈ Icc 1 B,((x.divisors.card:ℝ)^2) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
          intro x hx; exact mem_Icc.mpr (hs x hx)
      _ ≤ (B:ℝ)*(Real.log (B:ℝ)+1)^3 := sum_divisors_sq_le B hB
  have hS3a_le:‖S3a‖ ≤ 100*(b:ℝ)^3*Real.sqrt (b:ℝ)*Real.sqrt ((2:ℝ)^(b-e_min)) := by
    apply wF hk hh1 hh2 Λ (wI (2^q)) (fun n hn => wJ hn)
    intro j hj
    set M := 2^j
    set L₁ := N₀/(2*M)+1
    set L₂ := N₁/M
    have hL₁_1:1 ≤ L₁ := Nat.succ_pos _
    have h2M_1:1 ≤ 2*M := by
      have:1 ≤ M := Nat.one_le_pow _ _ (by decide)
      omega
    by_cases hL₂0:L₂=0
    · have hemp:Icc L₁ L₂ = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp,Finset.sum_empty,mul_zero]; positivity
    · have hL₂_pos:1 ≤ L₂ := Nat.pos_of_ne_zero hL₂0
      have hA:∑ m ∈ Ioc M (2*M),(Λ m)^2 ≤ (M:ℝ)*(b:ℝ)^2 := by
        have h1 := hlam_sq (Ioc M (2*M)) (2*M) h2M_1 (fun m hm => (mem_Ioc.mp hm).2)
        have hc:((Ioc M (2*M)).card:ℝ)=(M:ℝ) := by
          rw [Nat.card_Ioc,show 2*M-M=M by omega]
        rw [hc] at h1
        have hlog:Real.log ((2*M:ℕ):ℝ) ≤ (b:ℝ) := by linarith [hlog2M j hj]
        have hlog_nn:0 ≤ Real.log ((2*M:ℕ):ℝ) :=
          Real.log_nonneg (by exact_mod_cast h2M_1)
        calc ∑ m ∈ Ioc M (2*M),(Λ m)^2
            ≤ (M:ℝ)*(Real.log ((2*M:ℕ):ℝ))^2 := h1
          _ ≤ (M:ℝ)*(b:ℝ)^2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hlog 2) (by positivity)
      have hB:∑ n ∈ Icc L₁ L₂,(wI (2^q) n)^2 ≤ (L₂:ℝ)*(b:ℝ)^3 := by
        have h1 := hB_sq (Icc L₁ L₂) L₂ hL₂_pos (fun n hn => by
          rw [mem_Icc] at hn; exact ⟨le_trans hL₁_1 hn.1,hn.2⟩)
        have hlog:Real.log (L₂:ℝ)+1 ≤ (b:ℝ) := by
          have:Real.log (L₂:ℝ) ≤ Real.log (N₁:ℝ) :=
            Real.log_le_log (by exact_mod_cast hL₂_pos) (by exact_mod_cast Nat.div_le_self N₁ M)
          linarith
        have hlog_nn:0 ≤ Real.log (L₂:ℝ)+1 := by
          have:0 ≤ Real.log (L₂:ℝ) := Real.log_nonneg (by exact_mod_cast hL₂_pos)
          linarith
        calc ∑ n ∈ Icc L₁ L₂,(wI (2^q) n)^2
            ≤ (L₂:ℝ)*(Real.log (L₂:ℝ)+1)^3 := h1
          _ ≤ (L₂:ℝ)*(b:ℝ)^3 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hlog 3) (by positivity)
      have hML₂:(M:ℝ)*(L₂:ℝ) ≤ 2*Real.sqrt ((2:ℝ)^b) := by
        have h1:(M:ℝ)*(L₂:ℝ) ≤ (N₁:ℝ) := by
          exact_mod_cast Nat.mul_div_le N₁ M
        exact h1.trans (wi (k := k))
      calc (∑ m ∈ Ioc M (2*M),(Λ m)^2)*(∑ n ∈ Icc L₁ L₂,(wI (2^q) n)^2)
          ≤ ((M:ℝ)*(b:ℝ)^2)*((L₂:ℝ)*(b:ℝ)^3) :=
            mul_le_mul hA hB (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _=((M:ℝ)*(L₂:ℝ))*(b:ℝ)^5 := by ring
        _ ≤ (2*Real.sqrt ((2:ℝ)^b))*(b:ℝ)^5 := by gcongr
        _ ≤ 4*Real.sqrt ((2:ℝ)^b)*(b:ℝ)^5 := by
            have hnn:0 ≤ Real.sqrt ((2:ℝ)^b)*(b:ℝ)^5 := by positivity
            linarith
  have hS3b_le:‖S3b‖ ≤ 100*(b:ℝ)^3*Real.sqrt (b:ℝ)*Real.sqrt ((2:ℝ)^(b-e_min)) := by
    apply wF hk hh1 hh2 (wI (2^q)) lamGt
      (fun m hm => if_neg (not_lt.mpr hm))
    intro j hj
    set M := 2^j
    set L₁ := N₀/(2*M)+1
    set L₂ := N₁/M
    have hL₁_1:1 ≤ L₁ := Nat.succ_pos _
    have h2M_1:1 ≤ 2*M := by
      have:1 ≤ M := Nat.one_le_pow _ _ (by decide)
      omega
    by_cases hL₂0:L₂=0
    · have hemp:Icc L₁ L₂ = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp,Finset.sum_empty,mul_zero]; positivity
    · have hL₂_pos:1 ≤ L₂ := Nat.pos_of_ne_zero hL₂0
      have hA:∑ m ∈ Ioc M (2*M),(wI (2^q) m)^2 ≤ 2*(M:ℝ)*(b:ℝ)^3 := by
        have h1 := hB_sq (Ioc M (2*M)) (2*M) h2M_1
          (fun m hm => by
            rw [mem_Ioc] at hm
            have hM1:1 ≤ M := Nat.one_le_pow _ _ (by norm_num)
            exact ⟨le_trans hM1 hm.1.le,hm.2⟩)
        have hlog:Real.log ((2*M:ℕ):ℝ)+1 ≤ (b:ℝ) := hlog2M j hj
        have hlog_nn:0 ≤ Real.log ((2*M:ℕ):ℝ)+1 := by
          have:0 ≤ Real.log ((2*M:ℕ):ℝ) :=
            Real.log_nonneg (by exact_mod_cast h2M_1)
          linarith
        calc ∑ m ∈ Ioc M (2*M),(wI (2^q) m)^2
            ≤ ((2*M:ℕ):ℝ)*(Real.log ((2*M:ℕ):ℝ)+1)^3 := h1
          _ ≤ ((2*M:ℕ):ℝ)*(b:ℝ)^3 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hlog 3) (by positivity)
          _=2*(M:ℝ)*(b:ℝ)^3 := by push_cast; ring
      have hB:∑ n ∈ Icc L₁ L₂,(lamGt n)^2 ≤ (L₂:ℝ)*(b:ℝ)^2 := by
        have h0:∑ n ∈ Icc L₁ L₂,(lamGt n)^2 ≤ ∑ n ∈ Icc L₁ L₂,(Λ n)^2 := by
          refine Finset.sum_le_sum fun n _ => ?_
          dsimp only [lamGt]
          split_ifs
          · exact le_rfl
          · simp
        have h1 := hlam_sq (Icc L₁ L₂) L₂ hL₂_pos (fun n hn => (mem_Icc.mp hn).2)
        have hc:((Icc L₁ L₂).card:ℝ) ≤ (L₂:ℝ) := by
          rw [Nat.card_Icc]; exact_mod_cast (show L₂+1-L₁ ≤ L₂ by omega)
        have hlog:Real.log (L₂:ℝ) ≤ (b:ℝ) := by
          have:Real.log (L₂:ℝ) ≤ Real.log (N₁:ℝ) :=
            Real.log_le_log (by exact_mod_cast hL₂_pos) (by exact_mod_cast Nat.div_le_self N₁ M)
          linarith
        have hlog_nn:0 ≤ Real.log (L₂:ℝ) := Real.log_nonneg (by exact_mod_cast hL₂_pos)
        calc ∑ n ∈ Icc L₁ L₂,(lamGt n)^2
            ≤ ∑ n ∈ Icc L₁ L₂,(Λ n)^2 := h0
          _ ≤ ((Icc L₁ L₂).card:ℝ)*(Real.log (L₂:ℝ))^2 := h1
          _ ≤ (L₂:ℝ)*(b:ℝ)^2 :=
              mul_le_mul hc (pow_le_pow_left₀ hlog_nn hlog 2) (sq_nonneg _) (by positivity)
      have hML₂:(M:ℝ)*(L₂:ℝ) ≤ 2*Real.sqrt ((2:ℝ)^b) := by
        have h1:(M:ℝ)*(L₂:ℝ) ≤ (N₁:ℝ) := by
          exact_mod_cast Nat.mul_div_le N₁ M
        exact h1.trans (wi (k := k))
      calc (∑ m ∈ Ioc M (2*M),(wI (2^q) m)^2)*(∑ n ∈ Icc L₁ L₂,(lamGt n)^2)
          ≤ (2*(M:ℝ)*(b:ℝ)^3)*((L₂:ℝ)*(b:ℝ)^2) :=
            mul_le_mul hA hB (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _=2*((M:ℝ)*(L₂:ℝ))*(b:ℝ)^5 := by ring
        _ ≤ 2*(2*Real.sqrt ((2:ℝ)^b))*(b:ℝ)^5 := by gcongr
        _=4*Real.sqrt ((2:ℝ)^b)*(b:ℝ)^5 := by ring
  rw [hsplit]
  exact (norm_add_le S3a S3b).trans (by linarith)

theorem qc {k h:ℕ} (hk:2^1617 ≤ k) (hh1:1 ≤ h) (hh2:h ≤ 2) :
    ‖∑ d ∈ Finset.Ioc k.sqrt (2*k).sqrt,(Λ d:ℂ) *
      Complex.exp ((((h:ℝ)*(2*Real.pi*(k:ℝ)/(d:ℝ)):ℝ):ℂ)*Complex.I)‖ ≤
      (16/5:ℝ)*(k:ℝ)^(23/48:ℝ)*(Real.log (256*(k:ℝ)))^(11/4:ℝ) := by
  set b := Nat.log 2 k
  set q := b/10
  set e_min := (b/4-1)/3
  set N₀ := k.sqrt
  set N₁ := (2*k).sqrt
  set X:ℝ := (h:ℝ)*(k:ℝ)
  have hb:1617 ≤ b := qH hk
  have hbR:(1617:ℝ) ≤ (b:ℝ) := by exact_mod_cast hb
  have hbpos:(0:ℝ) < (b:ℝ) := by linarith
  have hk0:k ≠ 0 := (qR hk).ne'
  have h2b_le:(2:ℝ)^b ≤ (k:ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hk0
  have hU_le_N0:2^q ≤ N₀ := by
    apply Nat.le_sqrt'.mpr
    calc (2^q)^2=2^(2*q) := by rw [← pow_mul,mul_comm]
      _ ≤ 2^b := Nat.pow_le_pow_right (by norm_num) (by dsimp only [q]; omega)
      _ ≤ k := Nat.pow_log_le_self 2 hk0
  have hrew:∑ d ∈ Ioc N₀ N₁,(Λ d:ℂ) *
        Complex.exp ((((h:ℝ)*(2*Real.pi*(k:ℝ)/(d:ℝ)):ℝ):ℂ)*Complex.I) =
      ∑ d ∈ Ioc N₀ N₁,(Λ d:ℂ)*e (X/(d:ℝ)) := by
    refine Finset.sum_congr rfl fun d _ => by rw [e_eq_exp_mul]
  rw [hrew,vaughan_exp_sum_split (V := 2^q) X hU_le_N0]
  have htypeI := typeI_total_bound hk hh1 hh2
  have htypeII := typeII_total_bound hk hh1 hh2
  have hI_absorb:765*(b:ℝ)*((2:ℝ)^(2*q))*Real.sqrt (Real.sqrt ((2:ℝ)^b)) ≤
      (b:ℝ)^3*Real.sqrt (b:ℝ)*Real.sqrt ((2:ℝ)^(b-e_min)) := by
    have hpow_le:((2:ℝ)^(2*q))*Real.sqrt (Real.sqrt ((2:ℝ)^b)) ≤
        Real.sqrt ((2:ℝ)^(b-e_min)) := by
      apply qF (Real.sqrt_nonneg _)
      rw [mul_pow,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (by positivity)]
      apply qF (by positivity)
      rw [mul_pow,Real.sq_sqrt (by positivity),← pow_mul,← pow_mul,← pow_mul]
      have hnat:2^(2*q*(2*2))*2^b ≤ 2^((b-e_min)*2) := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by dsimp only [q,e_min]; omega)
      exact_mod_cast hnat
    have hcoef:765*(b:ℝ) ≤ (b:ℝ)^3*Real.sqrt (b:ℝ) := by
      have hsb:(1:ℝ) ≤ Real.sqrt (b:ℝ) := Real.one_le_sqrt.mpr (by linarith)
      have hb2:(765:ℝ) ≤ (b:ℝ)^2 := by nlinarith
      have hb3:765*(b:ℝ) ≤ (b:ℝ)^3 := by nlinarith
      nlinarith
    rw [show 765*(b:ℝ)*((2:ℝ)^(2*q))*Real.sqrt (Real.sqrt ((2:ℝ)^b)) =
      (765*(b:ℝ))*(((2:ℝ)^(2*q))*Real.sqrt (Real.sqrt ((2:ℝ)^b))) by ring]
    exact mul_le_mul hcoef hpow_le (by positivity) (by positivity)
  have htotal:‖(∑ m ∈ Icc 1 (2^q),((μ m:ℝ):ℂ) *
        ∑ n ∈ Icc (N₀/m+1) (N₁/m),
          ((Real.log (n:ℝ):ℝ):ℂ)*e (X/((m:ℝ)*(n:ℝ)))) -
      (∑ m ∈ Icc 1 (2^q*2^q),(wK (2^q) (2^q) m:ℂ) *
        ∑ n ∈ Icc (N₀/m+1) (N₁/m),e (X/((m:ℝ)*(n:ℝ)))) +
      (∑ m ∈ Ioc (2^q) N₁,(Λ m:ℂ) *
        ∑ n ∈ Ioc (2^q) N₁,
          if N₀ < m*n ∧ m*n ≤ N₁ then
            (wI (2^q) n:ℂ)*e (X/((m:ℝ)*(n:ℝ)))
          else 0)‖ ≤
      201*(b:ℝ)^3*Real.sqrt (b:ℝ)*Real.sqrt ((2:ℝ)^(b-e_min)) := by
    have htr1 := norm_add_le
      ((∑ m ∈ Icc 1 (2^q),((μ m:ℝ):ℂ) *
          ∑ n ∈ Icc (N₀/m+1) (N₁/m),
            ((Real.log (n:ℝ):ℝ):ℂ)*e (X/((m:ℝ)*(n:ℝ)))) -
        (∑ m ∈ Icc 1 (2^q*2^q),(wK (2^q) (2^q) m:ℂ) *
          ∑ n ∈ Icc (N₀/m+1) (N₁/m),e (X/((m:ℝ)*(n:ℝ)))))
      (∑ m ∈ Ioc (2^q) N₁,(Λ m:ℂ) *
        ∑ n ∈ Ioc (2^q) N₁,
          if N₀ < m*n ∧ m*n ≤ N₁ then
            (wI (2^q) n:ℂ)*e (X/((m:ℝ)*(n:ℝ)))
          else 0)
    have htr2 := norm_sub_le
      (∑ m ∈ Icc 1 (2^q),((μ m:ℝ):ℂ) *
        ∑ n ∈ Icc (N₀/m+1) (N₁/m),
          ((Real.log (n:ℝ):ℝ):ℂ)*e (X/((m:ℝ)*(n:ℝ))))
      (∑ m ∈ Icc 1 (2^q*2^q),(wK (2^q) (2^q) m:ℂ) *
        ∑ n ∈ Icc (N₀/m+1) (N₁/m),e (X/((m:ℝ)*(n:ℝ))))
    linarith

  have hlog_lo:(b:ℝ)/2 ≤ Real.log (256*(k:ℝ)) := by
    have h1:(2:ℝ)^b ≤ 256*(k:ℝ) := by linarith
    have h2:Real.log ((2:ℝ)^b) ≤ Real.log (256*(k:ℝ)) :=
      Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    have hl2:(1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith
  have hlog_rpow:(b:ℝ)^(11/4:ℝ)/8 ≤ (Real.log (256*(k:ℝ)))^(11/4:ℝ) := by
    have h1:((b:ℝ)/2)^(11/4:ℝ) ≤ (Real.log (256*(k:ℝ)))^(11/4:ℝ) :=
      Real.rpow_le_rpow (by positivity) hlog_lo (by norm_num)
    rw [Real.div_rpow hbpos.le (by norm_num)] at h1
    have h2:(2:ℝ)^(11/4:ℝ) ≤ 8 := by
      calc (2:ℝ)^(11/4:ℝ) ≤ (2:ℝ)^(3:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _=8 := by norm_num
    have h3:(b:ℝ)^(11/4:ℝ)/8 ≤ (b:ℝ)^(11/4:ℝ)/(2:ℝ)^(11/4:ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) h2
    exact h3.trans h1
  have hk_rpow:(2:ℝ)^((23:ℝ)*(b:ℝ)/48) ≤ (k:ℝ)^(23/48:ℝ) := by
    calc (2:ℝ)^((23:ℝ)*(b:ℝ)/48)
        = ((2:ℝ)^(b:ℝ))^(23/48:ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
      _=((2:ℝ)^b)^(23/48:ℝ) := by rw [Real.rpow_natCast]
      _ ≤ (k:ℝ)^(23/48:ℝ) := Real.rpow_le_rpow (by positivity) h2b_le (by norm_num)
  have hb_rpow:(b:ℝ)^3*Real.sqrt (b:ℝ) ≤ (b:ℝ)*(b:ℝ)^(11/4:ℝ) := by
    have h1:(b:ℝ)^3*Real.sqrt (b:ℝ)=(b:ℝ)^(7/2:ℝ) := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_natCast (b:ℝ) 3,← Real.rpow_add hbpos]
      norm_num
    have h2:(b:ℝ)*(b:ℝ)^(11/4:ℝ)=(b:ℝ)^(15/4:ℝ) := by
      calc (b:ℝ)*(b:ℝ)^(11/4:ℝ)
          = (b:ℝ)^(1:ℝ)*(b:ℝ)^(11/4:ℝ) := by rw [Real.rpow_one]
        _=(b:ℝ)^((1:ℝ)+11/4) := (Real.rpow_add hbpos 1 (11/4)).symm
        _=(b:ℝ)^(15/4:ℝ) := by norm_num
    rw [h1,h2]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hmargin:503*(b:ℝ)*Real.sqrt ((2:ℝ)^(b-e_min)) ≤
      (2:ℝ)^((23:ℝ)*(b:ℝ)/48) := by
    have hmN:(503*(b:ℝ)) ≤ (2:ℝ)^((24*e_min-b)/48) := by
      exact_mod_cast exp_margin_1617 b hb
    have hsqrt_eq:Real.sqrt ((2:ℝ)^(b-e_min))=(2:ℝ)^(((b-e_min:ℕ):ℝ)/2) := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_natCast (2:ℝ) (b-e_min),← Real.rpow_mul (by norm_num)]
      congr 1; ring
    rw [hsqrt_eq]
    calc 503*(b:ℝ)*(2:ℝ)^(((b-e_min:ℕ):ℝ)/2)
        ≤ (2:ℝ)^((24*e_min-b)/48)*(2:ℝ)^(((b-e_min:ℕ):ℝ)/2) :=
          mul_le_mul_of_nonneg_right hmN (by positivity)
      _=(2:ℝ)^((((24*e_min-b)/48:ℕ):ℝ)+((b-e_min:ℕ):ℝ)/2) := by
          rw [← Real.rpow_natCast,← Real.rpow_add (by norm_num)]
      _ ≤ (2:ℝ)^((23:ℝ)*(b:ℝ)/48) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have hsub1:((b-e_min:ℕ):ℝ)=(b:ℝ)-(e_min:ℝ) :=
            Nat.cast_sub (by dsimp only [e_min]; omega)
          have hsub2:(((24*e_min-b)/48:ℕ):ℝ) ≤ (24*(e_min:ℝ)-(b:ℝ))/48 := by
            have h1:(((24*e_min-b)/48:ℕ):ℝ) ≤ ((24*e_min-b:ℕ):ℝ)/48 :=
              Nat.cast_div_le
            have h2:((24*e_min-b:ℕ):ℝ)=24*(e_min:ℝ)-(b:ℝ) := by
              rw [Nat.cast_sub (by dsimp only [e_min]; omega)]; push_cast; ring
            linarith
          linarith
  calc ‖_‖
      ≤ 201*(b:ℝ)^3*Real.sqrt (b:ℝ)*Real.sqrt ((2:ℝ)^(b-e_min)) := htotal
    _=201*((b:ℝ)^3*Real.sqrt (b:ℝ))*Real.sqrt ((2:ℝ)^(b-e_min)) := by ring
    _ ≤ 201*((b:ℝ)*(b:ℝ)^(11/4:ℝ))*Real.sqrt ((2:ℝ)^(b-e_min)) := by gcongr
    _=(201/503:ℝ)*(503*(b:ℝ)*Real.sqrt ((2:ℝ)^(b-e_min))) *
          (b:ℝ)^(11/4:ℝ) := by ring
    _ ≤ (2/5:ℝ)*(2:ℝ)^((23:ℝ)*(b:ℝ)/48)*(b:ℝ)^(11/4:ℝ) := by
        have h1:(201/503:ℝ)*(503*(b:ℝ)*Real.sqrt ((2:ℝ)^(b-e_min))) ≤
            (2/5:ℝ)*(2:ℝ)^((23:ℝ)*(b:ℝ)/48) := by
          have hc:(201/503:ℝ) ≤ 2/5 := by norm_num
          exact mul_le_mul hc hmargin (by positivity) (by norm_num)
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
    _=(16/5:ℝ)*(2:ℝ)^((23:ℝ)*(b:ℝ)/48)*((b:ℝ)^(11/4:ℝ)/8) := by ring
    _ ≤ (16/5:ℝ)*(k:ℝ)^(23/48:ℝ)*(Real.log (256*(k:ℝ)))^(11/4:ℝ) := by
        gcongr

end za

namespace zb
open Finset Real
open scoped ArithmeticFunction.vonMangoldt

theorem qG (M:ℕ) {n:ℕ} (hn:n ≤ M) :
    log (n.factorial:ℝ) = ∑ d ∈ Ioc 0 M,(n/d:ℕ)*Λ d := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs:((Ioc 0 M).filter fun d => d ∣ n+1)=(n+1).divisors := by
      ext d
      simp only [mem_filter,mem_Ioc,Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2,by omega⟩,fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 (by omega),
        (Nat.le_of_dvd (by omega) h.1).trans hn⟩,h.1⟩⟩
    rw [Nat.factorial_succ,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),
      ih (by omega)]
    simp_rw [Nat.succ_div,Nat.cast_add,add_mul,Finset.sum_add_distrib]
    suffices log (n+1:ℕ) = ∑ d ∈ Ioc 0 M,((if d ∣ n+1 then 1 else 0:ℕ):ℝ)*Λ d by
      push_cast at *
      linarith
    rw [← ArithmeticFunction.vonMangoldt_sum,← hs,sum_filter]
    apply sum_congr rfl
    intro d _
    split_ifs <;> simp

theorem zx (t:ℕ) :
    (Real.log (Nat.factorial (30*t):ℝ)+Real.log (Nat.factorial t:ℝ)-Real.log (Nat.factorial (15*t):ℝ)-Real.log (Nat.factorial (10*t):ℝ)-Real.log (Nat.factorial (6*t):ℝ)) ≤ Chebyshev.psi (30*t:ℕ) ∧
      Chebyshev.psi (30*t:ℕ) ≤ (Real.log (Nat.factorial (30*t):ℝ)+Real.log (Nat.factorial t:ℝ)-Real.log (Nat.factorial (15*t):ℝ)-Real.log (Nat.factorial (10*t):ℝ)-Real.log (Nat.factorial (6*t):ℝ))+Chebyshev.psi (5*t:ℕ) := by
  let I := Ioc 0 (30*t)
  let v (d:ℕ) := ((30*t/d:ℕ):ℝ)+(t/d:ℕ)
    - (15*t/d:ℕ)-(10*t/d:ℕ)-(6*t/d:ℕ)
  have hv (d:ℕ):0 ≤ v d ∧ v d ≤ 1 ∧ (5*t < d → d ≤ 30*t → v d=1) := by
    let q := 30*t/d
    have floor_mul (a b:ℕ) (hab:a*b=30) (hb:0 < b):q/b=a*t/d := by
      dsimp only [q]
      rw [Nat.div_div_eq_div_mul,← hab,show a*b*t=(a*t)*b by ring,Nat.mul_div_mul_right _ _ hb]
    have q1 := floor_mul 1 30 rfl (by decide)
    have q2 := floor_mul 15 2 rfl (by decide)
    have q3 := floor_mul 10 3 rfl (by decide)
    have q5 := floor_mul 6 5 rfl (by decide)
    rw [one_mul] at q1
    have hle:q/2+q/3+q/5 ≤ q+q/30 := by omega
    have hge:q+q/30 ≤ q/2+q/3+q/5+1 := by omega
    rw [q1,q2,q3,q5] at hle hge
    dsimp only [q] at hle hge
    have lo:(((15*t/d:ℕ):ℝ)+(10*t/d:ℕ)+(6*t/d:ℕ)) ≤ (30*t/d:ℕ)+(t/d:ℕ) := by exact_mod_cast hle
    have hi:(((30*t/d:ℕ):ℝ)+(t/d:ℕ)) ≤ (15*t/d:ℕ)+(10*t/d:ℕ)+(6*t/d:ℕ)+1 := by exact_mod_cast hge
    refine ⟨by dsimp only [v]; linarith,by dsimp only [v]; linarith,?_⟩
    intro hd hl
    have hq0:0 < q := Nat.div_pos hl (by omega)
    have hq6:q < 6 := (Nat.div_lt_iff_lt_mul (by omega:0<d)).mpr (by omega)
    have hq:q+q/30=q/2+q/3+q/5+1 := by interval_cases q <;> decide
    rw [q1,q2,q3,q5] at hq
    dsimp only [q] at hq
    have:(((30*t/d:ℕ):ℝ)+(t/d:ℕ))=(15*t/d:ℕ)+(10*t/d:ℕ)+(6*t/d:ℕ)+1 := by exact_mod_cast hq
    dsimp only [v]
    linarith
  have hw:(Real.log (Nat.factorial (30*t):ℝ)+Real.log (Nat.factorial t:ℝ)-Real.log (Nat.factorial (15*t):ℝ)-Real.log (Nat.factorial (10*t):ℝ)-Real.log (Nat.factorial (6*t):ℝ)) = ∑ d ∈ I,v d*Λ d := by
    simp only [qG (30*t) (show 30*t ≤ 30*t by omega),
      qG (30*t) (show t ≤ 30*t by omega),
      qG (30*t) (show 15*t ≤ 30*t by omega),
      qG (30*t) (show 10*t ≤ 30*t by omega),
      qG (30*t) (show 6*t ≤ 30*t by omega),
      v,I,sub_mul,add_mul,sum_add_distrib,sum_sub_distrib]
  have h5:(I.filter fun d => d ≤ 5*t)=Ioc 0 (5*t) := by ext d; simp [I]; omega
  rw [hw]
  simp only [Chebyshev.psi,Nat.floor_natCast]
  constructor
  · exact sum_le_sum fun d _ => by simpa using
      (mul_le_mul_of_nonneg_right (hv d).2.1 (ArithmeticFunction.vonMangoldt_nonneg (n:=d)))
  · rw [← h5,sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro d hd
    by_cases h:d ≤ 5*t
    · simp only [if_pos h,le_add_iff_nonneg_left]
      exact mul_nonneg (hv d).1 ArithmeticFunction.vonMangoldt_nonneg
    · simp [h,(hv d).2.2 (by omega) (mem_Ioc.mp hd).2]

end zb

namespace zb
open Real

theorem log_factorial_elementary {n:ℕ} (hn:0 < n) :
    let main := (n:ℝ)*(log n-1)
    main ≤ log (n.factorial:ℝ) ∧ log (n.factorial:ℝ) ≤ main+log n+2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h1 := Stirling.log_stirlingSeq_bounded_by_constant k
  have h2 := Stirling.log_stirlingSeq'_antitone (show 0 ≤ k by omega)
  change log (Stirling.stirlingSeq (k+1)) ≤ log (Stirling.stirlingSeq 1) at h2
  rw [Stirling.stirlingSeq_one,Real.log_div (by positivity) (by positivity),
    Real.log_exp,Real.log_sqrt (by positivity)] at h2
  have h3 := Stirling.log_stirlingSeq_formula (k+1)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_div (by positivity) (by positivity),
    Real.log_exp] at h3
  have hp:0 ≤ log ((k+1:ℕ):ℝ) := Real.log_nonneg (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
  dsimp only
  constructor <;> linarith [Real.log_two_gt_d9,Real.log_two_lt_d9]

theorem zw {m:ℕ} (hm:2^100 ≤ m) :
    (138/5:ℝ)*m ≤ (Real.log (Nat.factorial (30*m):ℝ)+Real.log (Nat.factorial m:ℝ)-Real.log (Nat.factorial (15*m):ℝ)-Real.log (Nat.factorial (10*m):ℝ)-Real.log (Nat.factorial (6*m):ℝ)) ∧ (Real.log (Nat.factorial (30*m):ℝ)+Real.log (Nat.factorial m:ℝ)-Real.log (Nat.factorial (15*m):ℝ)-Real.log (Nat.factorial (10*m):ℝ)-Real.log (Nat.factorial (6*m):ℝ)) ≤ (277/10:ℝ)*m := by
  let f (a:ℕ) := (a:ℝ)*m*(log m-1)+(a:ℝ)*m*log a
  have hmb:(2^100:ℝ) ≤ m := by exact_mod_cast hm
  have hmR:(0:ℝ) < m := by linarith
  have hsm:4096 ≤ sqrt (m:ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  have hslog:log (m:ℝ) ≤ 2*sqrt (m:ℝ) := by
    simpa [Real.sqrt_eq_rpow,div_eq_mul_inv,mul_comm] using
      (Real.log_le_rpow_div hmR.le (show (0:ℝ)<1/2 by norm_num))
  have fact (a:ℕ) (ha:1≤a) (ha':a≤30) :
      f a ≤ log ((a*m).factorial:ℝ) ∧ log ((a*m).factorial:ℝ) ≤ f a+m/1000 := by
    have h := log_factorial_elementary (n:=a*m) (Nat.mul_pos ha (by omega))
    have haux:((a*m:ℕ):ℝ)*(log (a*m:ℕ)-1)=f a := by
      rw [Nat.cast_mul,Real.log_mul (by positivity) hmR.ne']
      dsimp only [f]
      ring
    rw [haux] at h
    refine ⟨h.1,h.2.trans ?_⟩
    rw [Nat.cast_mul,Real.log_mul (by positivity) hmR.ne']
    have haR:(a:ℝ) ≤ 30 := by exact_mod_cast ha'
    have halog := Real.log_le_sub_one_of_pos (by positivity:(0:ℝ)<a)
    nlinarith [Real.sq_sqrt hmR.le,mul_nonneg (sub_nonneg.mpr hsm) (Real.sqrt_nonneg (m:ℝ)),
      mul_nonneg (sub_nonneg.mpr hsm) (show (0:ℝ) ≤ 2 by norm_num)]
  have h30 := fact 30 (by decide) (by decide)
  have h15 := fact 15 (by decide) (by decide)
  have h10 := fact 10 (by decide) (by decide)
  have h6 := fact 6 (by decide) (by decide)
  have h1 := fact 1 (by decide) (by decide)
  rw [one_mul] at h1
  let c := 14*log 2+9*log 3+5*log 5
  have cval:f 30+f 1-f 15-f 10-f 6=c*m := by
    dsimp [f,c]
    norm_num only [Nat.cast_ofNat,Nat.cast_one,log_one]
    rw [show (30:ℝ)=2*(3*5) by norm_num,show (15:ℝ)=3*5 by norm_num,
      show (10:ℝ)=2*5 by norm_num,show (6:ℝ)=2*3 by norm_num]
    simp only [Real.log_mul (by norm_num:(2:ℝ) ≠ 0) (by norm_num:(3*5:ℝ) ≠ 0),
      Real.log_mul (by norm_num:(3:ℝ) ≠ 0) (by norm_num:(5:ℝ) ≠ 0),
      Real.log_mul (by norm_num:(2:ℝ) ≠ 0) (by norm_num:(5:ℝ) ≠ 0),
      Real.log_mul (by norm_num:(2:ℝ) ≠ 0) (by norm_num:(3:ℝ) ≠ 0)]
    ring
  have h5l := Real.log_le_log (by positivity:(0:ℝ)<2^58) (by norm_num:(2:ℝ)^58 ≤ 5^25)
  have h5u := Real.log_le_log (by positivity:(0:ℝ)<5^3) (by norm_num:(5:ℝ)^3 ≤ 2^7)
  rw [Real.log_pow,Real.log_pow] at h5l h5u
  norm_num1 at h5l h5u
  have cl:27.62 ≤ c := by dsimp [c]; linarith [Real.log_two_gt_d9,Real.log_three_gt_d9]
  have cu:c ≤ 27.69 := by dsimp [c]; linarith [Real.log_two_lt_d9,Real.log_three_lt_d9]
  constructor <;> linarith only [cval,h30.1,h30.2,h15.1,h15.2,h10.1,h10.2,h6.1,h6.2,h1.1,h1.2,hmR,mul_le_mul_of_nonneg_right cl hmR.le,mul_le_mul_of_nonneg_right cu hmR.le]

end zb

namespace zb
open Finset Real
open scoped ArithmeticFunction.vonMangoldt

theorem cheb_two_scales (t:ℕ) (ht:2^100 ≤ t) :
    (6000:ℝ)*t+Chebyshev.psi (32400*t:ℕ) ≤ Chebyshev.psi (45720*t:ℕ) := by
  have lower {m:ℕ} (hm:2^100 ≤ m) :=
    (zw hm).1.trans (zx m).1
  have upper {m:ℕ} (hm:2^100 ≤ m) :=
    (zx m).2.trans (add_le_add_left (zw hm).2 _)
  have hL := lower (m:=1524*t) (by omega)
  have hU1 := upper (m:=1080*t) (by omega)
  have hU2 := upper (m:=180*t) (by omega)
  have hU3 := upper (m:=30*t) (by omega)
  have hU4 := upper (m:=5*t) (by omega)
  have htail := Chebyshev.psi_le_const_mul_self (x:=((25*t:ℕ):ℝ)) (by positivity)
  have hl4:log 4 ≤ 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num1
    linarith [Real.log_two_lt_d9]
  have htail':Chebyshev.psi (25*t:ℕ) ≤ 6*(25*t:ℕ) := htail.trans
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  push_cast at hL hU1 hU2 hU3 hU4 htail' ⊢
  norm_num [← mul_assoc] at hL hU1 hU2 hU3 hU4 htail' ⊢
  linarith only [hL,hU1,hU2,hU3,hU4,htail',show 0 ≤ (t:ℝ) by positivity]

theorem wm {n:ℕ} (hn:2^250 ≤ n) :
    (5/27:ℝ)*Real.sqrt n ≤ ∑ d ∈ Ioc n.sqrt (2*n).sqrt,Λ d := by
  let a := n.sqrt
  let b := (2*n).sqrt
  let t := a/32400+1
  have ha:2^125 ≤ a := Nat.le_sqrt'.mpr (by rw [← pow_mul]; exact hn)
  clear hn
  have ht:2^100 ≤ t := Nat.le_succ_of_le ((Nat.le_div_iff_mul_le (by decide:0<32400)).mpr
    ((by decide:2^100*32400 ≤ 2^125).trans ha))
  have haU:a+1 ≤ 32400*t := by dsimp only [t]; omega
  have hV:900*(45720*t) ≤ 1271*a := by
    have hab:42000000 ≤ a := le_trans (by decide:42000000 ≤ 2^125) ha
    have div_le:32400*(a/32400) ≤ a := Nat.mul_div_le _ _
    calc
      _=1270*(32400*(a/32400))+41148000 := by dsimp only [t]; ring
      _ ≤ 1270*a+41148000 := Nat.add_le_add_right (Nat.mul_le_mul_left _ div_le) _
      _ ≤ 1270*a+a := Nat.add_le_add_left ((by decide:41148000 ≤ 42000000).trans hab) _
      _=_ := by ring
  have hVb:45720*t ≤ b := by
    apply Nat.le_sqrt'.mpr
    have hsq := Nat.pow_le_pow_left hV 2
    have ha2:a^2 ≤ n := Nat.sqrt_le' _
    have hh:810000*(45720*t)^2 ≤ 1615441*n := calc
      _=(900*(45720*t))^2 := by ring
      _ ≤ (1271*a)^2 := hsq
      _=1615441*a^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ha2
    apply (Nat.mul_le_mul_left_iff (by decide:0<810000)).mp
    calc
      _ ≤ 1615441*n := hh
      _ ≤ 1620000*n := Nat.mul_le_mul_right _ (by decide)
      _=_ := by ring
  have hmonoU := Chebyshev.psi_mono (by exact_mod_cast (Nat.le_succ a).trans haU :
    (a:ℝ) ≤ (32400*t:ℕ))
  have hmonoL := Chebyshev.psi_mono (by exact_mod_cast hVb:((45720*t:ℕ):ℝ) ≤ b)
  have hV2:Real.sqrt n ≤ (32400*t:ℕ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    exact_mod_cast (Nat.lt_succ_sqrt' n).le.trans (Nat.pow_le_pow_left haU 2)
  have hsum:Chebyshev.psi a+(∑ d ∈ Ioc a b,Λ d)=Chebyshev.psi b := by
    simp only [Chebyshev.psi,Nat.floor_natCast]
    exact sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.sqrt_le_sqrt (by omega:n ≤ 2*n))
  have hLU := cheb_two_scales t ht
  push_cast at hmonoU hmonoL hV2 hLU
  change (5/27:ℝ)*Real.sqrt n ≤ ∑ d ∈ Ioc a b,Λ d
  linarith only [hLU,hmonoU,hmonoL,hV2,hsum,show 0 ≤ (t:ℝ) by positivity]

theorem sqrt_interval_mangoldt_mass_nine_fiftieths {n:ℕ} (hn:2^250 ≤ n) :
    (9/50:ℝ)*Real.sqrt n ≤ ∑ d ∈ Ioc n.sqrt (2*n).sqrt,Λ d :=
  (mul_le_mul_of_nonneg_right (by norm_num:(9/50:ℝ) ≤ 5/27) (Real.sqrt_nonneg _)).trans
    (wm hn)

end zb

namespace zb

theorem sqrt_interval_exact {n p:ℕ} (hp:p.Prime)
    (hl:n < p^2) (hu:p^2 ≤ 2*n) (hc:p ≤ n%p+n%p) :
    n.centralBinom.factorization p=2 := by
  have hcub:2*n < p^3 := by
    have hy := Nat.mul_le_mul_right (p^2) hp.two_le
    rw [pow_succ,mul_comm (p^2) p]
    omega
  change ((2*n).choose n).factorization p=2
  rw [two_mul,Nat.factorization_choose' hp (b:=3)
    ((Nat.log_lt_iff_lt_pow hp.one_lt (by have := hp.pos; omega)).mpr (by omega))]
  rw [show Finset.Ico 1 3 = {1,2} by decide,Finset.filter_eq_self.mpr ?_]
  · decide
  · intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl
    · simpa using hc
    · simpa only [Nat.mod_eq_of_lt hl,← two_mul] using hu

theorem reciprocal_sin_nonneg {n p:ℕ} (hp:0<p) (hlo:2*(n%p) ≤ p) :
    0 ≤ Real.sin (2*Real.pi*(n:ℝ)/p) := by
  have hpR:0<(p:ℝ) := by exact_mod_cast hp
  have hid:((n%p:ℕ):ℝ)+(p:ℝ)*((n/p:ℕ):ℝ)=n := by
    exact_mod_cast Nat.mod_add_div n p
  have harg:2*Real.pi*(n:ℝ)/p =
      2*Real.pi*((n%p:ℕ):ℝ)/p+((n/p:ℕ):ℝ)*(2*Real.pi) := by
    field_simp
    linarith
  rw [harg,Real.sin_add_nat_mul_two_pi]
  apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
  apply (div_le_iff₀ hpR).mpr
  have hloR:2*((n%p:ℕ):ℝ) ≤ p := by exact_mod_cast hlo
  nlinarith [mul_le_mul_of_nonneg_left hloR Real.pi_pos.le]

theorem reciprocal_detector (n:ℕ) :
    let I := Finset.Ioc n.sqrt (2*n).sqrt
    let w := ArithmeticFunction.vonMangoldt
    let S := fun (h:ℝ) => ∑ d ∈ I,(w d:ℂ) *
      Complex.exp (((h*(2*Real.pi*n/d):ℝ):ℂ)*Complex.I)
    (∀ p ∈ I,Nat.Prime p → n.centralBinom.factorization p ≠ 2) →
    ∑ d ∈ I,w d ≤ 2*‖S 1‖ + ‖S 2‖ +
      4 * ∑ d ∈ I with ¬d.Prime,w d := by
  intro I w S hn
  let t (d:ℕ) := 2*Real.pi*n/d
  have hl (d:ℕ) (hd:d ∈ I) (hp:d.Prime) :
      0 ≤ Real.sin (t d) := by
    apply reciprocal_sin_nonneg hp.pos
    by_contra! h
    apply hn d hd hp
    obtain ⟨h1,h2⟩ := Finset.mem_Ioc.mp hd
    exact sqrt_interval_exact hp (Nat.sqrt_lt'.mp h1) (Nat.le_sqrt'.mp h2) (by omega)
  have pt (d:ℕ) (hd:d ∈ I):w d ≤
      2*(w d*Real.sin (t d))+w d*Real.cos (2*(t d)) +
      (if ¬d.Prime then 4*w d else 0) := by
    have hw:0 ≤ w d := ArithmeticFunction.vonMangoldt_nonneg
    by_cases hp:d.Prime
    · simp only [hp,not_true_eq_false,if_false,add_zero,Real.cos_two_mul_eq_one_sub]
      have hs := hl d hd hp
      have hs' := Real.sin_le_one (t d)
      have hk := mul_nonneg hs (sub_nonneg.mpr hs')
      nlinarith [mul_nonneg hw hk]
    · simp only [hp,not_false_eq_true,if_true]
      have hs := Real.neg_one_le_sin (t d)
      have hc := Real.neg_one_le_cos (2*(t d))
      nlinarith [mul_le_mul_of_nonneg_left hs hw,mul_le_mul_of_nonneg_left hc hw]
  have him:(S 1).im = ∑ d ∈ I,w d*Real.sin (t d) := by
    simp only [S,Complex.im_sum,one_mul,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,Complex.exp_ofReal_mul_I_im]
    rfl
  have hre:(S 2).re = ∑ d ∈ I,w d*Real.cos (2*(t d)) := by
    simp only [S,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.exp_ofReal_mul_I_re]
    rfl
  calc
    ∑ d ∈ I,w d ≤ _ := Finset.sum_le_sum pt
    _=2*(S 1).im+(S 2).re+4*∑ d ∈ I with ¬ d.Prime,w d := by
      rw [him,hre,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
      congr 1
      rw [Finset.sum_filter]
    _ ≤ _ := by linarith [Complex.im_le_norm (S 1),Complex.re_le_norm (S 2)]

theorem sqrt_interval_composite_mass_large {n:ℕ} (hn:2^160 ≤ n) :
    4*(∑ d ∈ Finset.Ioc n.sqrt (2*n).sqrt with ¬d.Prime,
      ArithmeticFunction.vonMangoldt d) ≤ (1/1000000:ℝ)*Real.sqrt n := by
  let b:ℕ := (2*n).sqrt
  have hb:2^80 ≤ b := Nat.le_sqrt'.mpr (by norm_num; omega)
  have hbR:(2:ℝ)^80 ≤ b := by exact_mod_cast hb
  have hbpos:0<(b:ℝ) := by linarith
  have hI:(Finset.Ioc n.sqrt b).filter (fun d => ¬d.Prime) ⊆
      (Finset.Ioc 0 b).filter (fun d => ¬d.Prime) := by
    intro d hd
    simp only [Finset.mem_filter,Finset.mem_Ioc] at hd ⊢
    exact ⟨⟨(Nat.zero_le _).trans_lt hd.1.1,hd.1.2⟩,hd.2⟩
  have hmass :
      ∑ d ∈ Finset.Ioc n.sqrt b with ¬d.Prime,ArithmeticFunction.vonMangoldt d ≤
      2*(Real.sqrt b)*Real.log b := by
    calc
      _ ≤ ∑ d ∈ Finset.Ioc 0 b with ¬d.Prime,ArithmeticFunction.vonMangoldt d :=
        Finset.sum_le_sum_of_subset_of_nonneg hI (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _=Chebyshev.psi b-Chebyshev.theta b := by
        rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast]
      _ ≤ _ := Chebyshev.psi_sub_theta_le (by linarith)
  have hs:(1099511627776:ℝ) ≤ Real.sqrt b := (Real.le_sqrt (by norm_num) hbpos.le).mpr (by norm_num at hbR ⊢; exact hbR)
  have hq:0 < Real.sqrt b/1099511627776 := by positivity
  have hlog:Real.log b ≤ 80*(Real.sqrt b/1099511627776) := by
    have hlog2 := Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<2)
    have hlogq := Real.log_le_sub_one_of_pos hq
    rw [Real.log_div (by positivity) (by norm_num),Real.log_sqrt hbpos.le,
      show (1099511627776:ℝ)=2^40 by norm_num,Real.log_pow] at hlogq
    linarith
  have hb':(b:ℝ) ≤ 2*Real.sqrt n := by
    have hsq := Nat.sqrt_le' (2*n)
    change b^2 ≤ 2*n at hsq
    have hsqR:(b:ℝ)^2 ≤ 2*(n:ℝ) := by exact_mod_cast hsq
    nlinarith [Real.sq_sqrt (by positivity:(0:ℝ) ≤ n),Real.sqrt_nonneg (n:ℝ),
      sq_nonneg ((b:ℝ)-Real.sqrt n)]
  have hprod := mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg (b:ℝ))
  change 4*(∑ d ∈ Finset.Ioc n.sqrt b with ¬d.Prime,ArithmeticFunction.vonMangoldt d) ≤ _
  nlinarith [Real.sq_sqrt hbpos.le]

theorem exact_two_of_frequency_bounds {n:ℕ} (hn:2^160 ≤ n) :
    let I := Finset.Ioc n.sqrt (2*n).sqrt
    let w := ArithmeticFunction.vonMangoldt
    let S := fun (h:ℝ) => ∑ d ∈ I,(w d:ℂ) *
      Complex.exp (((h*(2*Real.pi*n/d):ℝ):ℂ)*Complex.I)
    (5/27:ℝ)*Real.sqrt n ≤ ∑ d ∈ I,w d →
    ‖S 1‖ ≤ (3/50:ℝ)*Real.sqrt n → ‖S 2‖ ≤ (3/50:ℝ)*Real.sqrt n →
    ∃ p ∈ I,Nat.Prime p ∧ n.centralBinom.factorization p=2 := by
  intro I w S hm h1 h2
  by_contra! h
  have hd := reciprocal_detector n h
  have he := sqrt_interval_composite_mass_large hn
  change (∑ d ∈ I,w d) ≤ 2*‖S 1‖ + ‖S 2‖ + 4*(∑ d ∈ I with ¬d.Prime,w d) at hd
  change 4*(∑ d ∈ I with ¬d.Prime,w d) ≤ _ at he
  have hn':0 < n := (by positivity:(0:ℕ)<2^160).trans_le hn
  linarith [Real.sqrt_pos.mpr (show (0:ℝ)<n by exact_mod_cast hn')]

end zb

namespace zb

theorem published_frequency_cutoff_1617 {x:ℝ} (hx:2^1617 ≤ x) :
    (16/5:ℝ)*x^(23/48:ℝ)*(Real.log (256*x))^(11/4:ℝ) ≤ (3/50:ℝ)*Real.sqrt x := by
  have hx0:0<x := (by positivity:(0:ℝ)<2^1617).trans_le hx
  have hL := Real.log_le_log (by positivity) hx
  rw [Real.log_pow] at hL
  norm_num at hL
  have hl2 := Real.log_two_gt_d9
  have hu2 := Real.log_two_lt_d9
  let t := Real.log (256*x)
  have ht:t=8*Real.log 2+Real.log x := by
    dsimp only [t]
    rw [Real.log_mul (by norm_num) hx0.ne',show (256:ℝ)=2^8 by norm_num,Real.log_pow]
    norm_num
  have ht0:0<t := by linarith
  have htup := Real.log_le_sub_one_of_pos (div_pos ht0 (by norm_num:(0:ℝ)<1024))
  rw [Real.log_div ht0.ne' (by norm_num),show (1024:ℝ)=2^10 by norm_num,Real.log_pow] at htup
  have hc := Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<(160/3)/64)
  rw [Real.log_div (by norm_num) (by norm_num),show (64:ℝ)=2^6 by norm_num,Real.log_pow] at hc
  rw [show (3/50:ℝ)*Real.sqrt x=Real.sqrt x/(50/3) by ring,le_div_iff₀ (by norm_num:(0:ℝ)<50/3)]
  change (16/5:ℝ)*x^(23/48:ℝ)*t^(11/4:ℝ)*(50/3) ≤ Real.sqrt x
  rw [show (16/5:ℝ)*x^(23/48:ℝ)*t^(11/4:ℝ)*(50/3)=(160/3:ℝ)*x^(23/48:ℝ)*t^(11/4:ℝ) by ring]
  apply (Real.log_le_log_iff (by positivity) (Real.sqrt_pos.mpr hx0)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hx0,Real.log_rpow ht0,Real.log_sqrt hx0.le]
  norm_num at hc htup ⊢
  linarith

end zb

private theorem largePrimeSquare:∀ n:ℕ,2^1617 ≤ n →
    ∃ p:ℕ,p.Prime ∧ n < p^2 ∧ p^2 ∣ n.centralBinom := by
  intro n hn
  have h250:2^250 ≤ n := le_trans (Nat.pow_le_pow_right (by decide) (by decide)) hn
  have h160:2^160 ≤ n := le_trans (Nat.pow_le_pow_right (by decide) (by decide)) h250
  have hnR:(2:ℝ)^1617 ≤ (n:ℝ) := by exact_mod_cast hn
  have hcut := zb.published_frequency_cutoff_1617 hnR
  have h1:‖∑ d ∈ Finset.Ioc n.sqrt (2*n).sqrt,
      (ArithmeticFunction.vonMangoldt d:ℂ) *
        Complex.exp (((1*(2*Real.pi*(n:ℝ)/(d:ℝ)):ℝ):ℂ)*Complex.I)‖ ≤
      (16/5:ℝ)*(n:ℝ)^(23/48:ℝ)*(Real.log (256*(n:ℝ)))^(11/4:ℝ) := by
    simpa using za.qc hn (h := 1) (by decide) (by decide)
  have h2:‖∑ d ∈ Finset.Ioc n.sqrt (2*n).sqrt,
      (ArithmeticFunction.vonMangoldt d:ℂ) *
        Complex.exp (((2*(2*Real.pi*(n:ℝ)/(d:ℝ)):ℝ):ℂ)*Complex.I)‖ ≤
      (16/5:ℝ)*(n:ℝ)^(23/48:ℝ)*(Real.log (256*(n:ℝ)))^(11/4:ℝ) := by
    simpa using za.qc hn (h := 2) (by decide) (by decide)
  obtain ⟨p,hpI,hp,he⟩ := zb.exact_two_of_frequency_bounds h160
    (zb.wm h250) (h1.trans hcut) (h2.trans hcut)
  have hlt:n < p^2 := Nat.sqrt_lt'.mp (Finset.mem_Ioc.mp hpI).1
  have hdvd:p^2 ∣ n.centralBinom :=
    (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mpr (by omega)
  exact ⟨p,hp,hlt,hdvd⟩

namespace P156

theorem wE (n p:ℕ) (hp:p.Prime)
    (h1:p ≤ 2*(n % p)) (h2:p^2 ≤ 2*(n % p^2)) :
    p^2 ∣ n.centralBinom := by
  apply (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).2
  rw [Nat.centralBinom_eq_two_mul_choose,two_mul,
    Nat.factorization_choose' hp (b := Nat.log p (n+n)+3) (by omega)]
  have hsub:({1,2}:Finset ℕ) ⊆
      (Finset.Ico 1 (Nat.log p (n+n)+3)).filter
        (fun i => p^i ≤ n % p^i+n % p^i) := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · simp only [Finset.mem_filter,Finset.mem_Ico,pow_one]
      exact ⟨⟨by omega,by omega⟩,by omega⟩
    · simp only [Finset.mem_filter,Finset.mem_Ico]
      exact ⟨⟨by omega,by omega⟩,by omega⟩
  have hc := Finset.card_le_card hsub
  simpa using hc

theorem div_eq_left_of_interval (n L U m:ℕ)
    (hLn:L ≤ n) (hnU:n ≤ U) (hdiv:L/m=U/m) :
    n/m=L/m := by
  apply le_antisymm
  · exact (Nat.div_le_div_right hnU).trans hdiv.ge
  · exact Nat.div_le_div_right hLn

theorem qL (n L U m:ℕ)
    (hLn:L ≤ n) (hnU:n ≤ U) (hdiv:L/m=U/m) :
    L % m ≤ n % m := by
  have hquot := div_eq_left_of_interval n L U m hLn hnU hdiv
  rw [Nat.mod_eq_sub_mul_div,Nat.mod_eq_sub_mul_div,hquot]
  exact Nat.sub_le_sub_right hLn _

theorem prime_on_interval (n L U p:ℕ)
    (hLn:L ≤ n) (hnU:n ≤ U) (hp:p.Prime)
    (hdiv:L/p=U/p) (hdivsq:L/p^2=U/p^2)
    (hcarry:p ≤ 2*(L % p)) (hcarrysq:p^2 ≤ 2*(L % p^2))
    (hU:U ≤ 5*p^2) :
    ∃ q:ℕ,q.Prime ∧ n ≤ 5*q^2 ∧ q^2 ∣ n.centralBinom := by
  refine ⟨p,hp,hnU.trans hU,wE n p hp ?_ ?_⟩
  · exact hcarry.trans (Nat.mul_le_mul_left 2 (qL n L U p hLn hnU hdiv))
  · exact hcarrysq.trans
      (Nat.mul_le_mul_left 2 (qL n L U (p^2) hLn hnU hdivsq))

end P156

namespace P156

lemma qM (n d a b:ℕ) (heq:n=a*d+b) (hb:b < d) :
    n % d=b := by
  rw [heq,Nat.add_mod,Nat.mul_mod]
  simp [Nat.mod_eq_of_lt hb]

lemma triplet_bounds (m n q:ℕ) (hm:5 ≤ m) (hq:q+1=12*m)
    (hlo:96*m^2 ≤ n+2*m) (hhi:n+2 ≤ 108*m^2+3*m) :
    0 < q ∧ 8*m*q+6*m ≤ n ∧ n < (9*m+1)*q ∧
    n < q^2 ∧ q^2 ≤ 2*n ∧
    n < (12*m+1)^2 ∧ (12*m+1)^2 ≤ 2*n ∧
    n < 3*(6*m+1)^2 := by
  have hmm:5*m ≤ m^2 := by
    nlinarith only [Nat.mul_le_mul_right m hm]
  have hq8 := congrArg (fun x:ℕ => 8*m*x) hq
  have hq9 := congrArg (fun x:ℕ => (9*m+1)*x) hq
  have hq2 := congrArg (fun x:ℕ => x^2) hq
  refine ⟨by omega,?_,?_,?_,?_,?_,?_,?_⟩ <;> nlinarith

theorem triplet_carries (m n q:ℕ) (hm:5 ≤ m) (hq:q+1=12*m)
    (hlo:96*m^2 ≤ n+2*m) (hhi:n+2 ≤ 108*m^2+3*m) :
    ((6*m+1 ≤ 2*(n % (6*m+1))) ∧
      (6*m+1)^2 ≤ 2*(n % (6*m+1)^2)) ∨
    ((q ≤ 2*(n % q)) ∧ q^2 ≤ 2*(n % q^2)) ∨
    ((12*m+1 ≤ 2*(n % (12*m+1))) ∧
      (12*m+1)^2 ≤ 2*(n % (12*m+1)^2)) := by
  rcases triplet_bounds m n q hm hq hlo hhi with
    ⟨hqpos,hlow,hupp,hnq,hqcarry,hnr,hrcarry,hnp⟩
  let t := n/q
  let u := n % q
  have hnu:n=t*q+u := by
    dsimp [t,u]
    exact by simpa only [Nat.mul_comm] using (Nat.div_add_mod n q).symm
  have hu:u < q := Nat.mod_lt n hqpos
  have htlo:8*m ≤ t := by
    apply (Nat.le_div_iff_mul_le hqpos).2
    omega
  have hthi:t ≤ 9*m := by
    have := (Nat.div_lt_iff_lt_mul hqpos).2 hupp
    dsimp [t]
    omega
  have hqc:q^2 ≤ 2*(n % q^2) := by
    simpa only [Nat.mod_eq_of_lt hnq] using hqcarry
  have hrc:(12*m+1)^2 ≤ 2*(n % (12*m+1)^2) := by
    simpa only [Nat.mod_eq_of_lt hnr] using hrcarry
  by_cases hqu:q ≤ 2*u
  · exact Or.inr (Or.inl ⟨hqu,hqc⟩)
  have husmall:u < 6*m := by omega
  have htlo':8*m+1 ≤ t := by
    by_contra ht
    have he:t=8*m := by omega
    rw [he] at hnu
    omega
  by_cases hr:u+(12*m+1) < 2*t
  · have hsub:2*t ≤ u+2*(12*m+1) := by omega
    have hv:u+2*(12*m+1)-2*t < 12*m+1 := by omega
    have hvcarry:12*m+1 ≤ 2*(u+2*(12*m+1)-2*t) := by omega
    have ht2:2 ≤ t := by omega
    have hj:t-2+2=t := Nat.sub_add_cancel ht2
    have hv' := Nat.sub_add_cancel hsub
    have hmul := congrArg (fun x:ℕ => x*(12*m+1)) hj
    have hqmul := congrArg (fun x:ℕ => t*x) hq
    have heq:n=(t-2)*(12*m+1) +
        (u+2*(12*m+1)-2*t) := by
      nlinarith only [hnu,hv',hmul,hqmul]
    exact Or.inr (Or.inr ⟨by rw [qM _ _ _ _ heq hv]; exact hvcarry,
      hrc⟩)
  · have hr':2*t ≤ u+(12*m+1) := by omega
    have hsub:3*t ≤ u+4*(6*m+1) := by omega
    have hv:u+4*(6*m+1)-3*t < 6*m+1 := by omega
    have hvcarry:6*m+1 ≤ 2*(u+4*(6*m+1)-3*t) := by omega
    have ht4:4 ≤ 2*t := by omega
    have hj:2*t-4+4=2*t := Nat.sub_add_cancel ht4
    have hv' := Nat.sub_add_cancel hsub
    have hmul := congrArg (fun x:ℕ => x*(6*m+1)) hj
    have hqmul := congrArg (fun x:ℕ => t*x) hq
    have heq:n=(2*t-4)*(6*m+1) +
        (u+4*(6*m+1)-3*t) := by
      nlinarith only [hnu,hv',hmul,hqmul]
    have hfirst:6*m+1 ≤ 2*(n % (6*m+1)) := by
      rw [qM _ _ _ _ heq hv]
      exact hvcarry
    have htl := Nat.mul_le_mul_right (12*m+1) htlo'
    have hnlow:8*m*(12*m+1) ≤ n := by
      nlinarith only [hnu,hr',hqmul,htl]
    have hmm:5*m ≤ m^2 := by
      nlinarith only [Nat.mul_le_mul_right m hm]
    have hp5:5*(6*m+1)^2 ≤ 2*n := by
      nlinarith only [hnlow,hmm,hm]
    have hp2:2*(6*m+1)^2 ≤ n := by omega
    have hrem:n-2*(6*m+1)^2 < (6*m+1)^2 := by omega
    have hdecomp:n=2*((6*m+1)^2)+(n-2*(6*m+1)^2) := by omega
    have hsecond:(6*m+1)^2 ≤ 2*(n % (6*m+1)^2) := by
      rw [qM _ _ _ _ hdecomp hrem]
      omega
    exact Or.inl ⟨hfirst,hsecond⟩

end P156

namespace P156

theorem wa (m n:ℕ) (hm:5 ≤ m)
    (hp:(6*m+1).Prime) (hq:(12*m-1).Prime)
    (hr:(12*m+1).Prime)
    (hlo:96*m^2-2*m ≤ n)
    (hhi:n ≤ 108*m^2+3*m-2) :
    ∃ p:ℕ,p.Prime ∧ n ≤ 5*p^2 ∧ p^2 ∣ n.centralBinom := by
  have hqeq:12*m-1+1=12*m := by omega
  have hhi':n+2 ≤ 108*m^2+3*m := by
    have:2 ≤ 108*m^2+3*m := by omega
    omega
  have hlo':96*m^2 ≤ n+2*m := by omega
  have hsmall:n ≤ 5*(6*m+1)^2 := by nlinarith only [hhi']
  have hpq:6*m+1 ≤ 12*m-1 := by omega
  have hpr:6*m+1 ≤ 12*m+1 := by omega
  rcases triplet_carries m n (12*m-1) hm hqeq hlo' hhi' with h | h | h
  · exact ⟨_,hp,hsmall,wE n _ hp h.1 h.2⟩
  · refine ⟨_,hq,?_,wE n _ hq h.1 h.2⟩
    exact hsmall.trans (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left hpq 2))
  · refine ⟨_,hr,?_,wE n _ hr h.1 h.2⟩
    exact hsmall.trans (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left hpr 2))

end P156

namespace zl

def wz (n d:Nat):Bool :=
  decide (n % (d+0) ≠ 0) && (decide (n % (d+4) ≠ 0) && (decide (n % (d+6) ≠ 0) && (decide (n % (d+10) ≠ 0) && (decide (n % (d+12) ≠ 0) && (decide (n % (d+16) ≠ 0) && (decide (n % (d+22) ≠ 0) && (decide (n % (d+24) ≠ 0))))))))

def wA (n:Nat):Nat → Nat → Bool
  | 0,_ => true
  | fuel+1,d => wz n d && wA n fuel (d+30)

def qX (n:Nat):Bool :=
  if n ≤ 31 then decide (Nat.Prime n) else
    decide (n % 2=1) && decide (n % 3 ≠ 0) && decide (n % 5 ≠ 0) &&
      wA n (Nat.sqrt n/30+1) 7

end zl

namespace zl

theorem trialBlock30_sound (n d:ℕ) (h:wz n d=true) :
    ∀ r ∈ [0,4,6,10,12,16,22,24],¬(d+r) ∣ n := by
  simp only [wz,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨h0,h4,h6,h10,h12,h16,h22,h24⟩ := h
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mt Nat.dvd_iff_mod_eq_zero.mp h0
  · exact mt Nat.dvd_iff_mod_eq_zero.mp h4
  · exact mt Nat.dvd_iff_mod_eq_zero.mp h6
  · exact mt Nat.dvd_iff_mod_eq_zero.mp h10
  · exact mt Nat.dvd_iff_mod_eq_zero.mp h12
  · exact mt Nat.dvd_iff_mod_eq_zero.mp h16
  · exact mt Nat.dvd_iff_mod_eq_zero.mp h22
  · exact mt Nat.dvd_iff_mod_eq_zero.mp h24

theorem trialWheel30_sound (n fuel d:ℕ) (h:wA n fuel d=true) :
    ∀ j < fuel,∀ r ∈ [0,4,6,10,12,16,22,24],¬(d+30*j+r) ∣ n := by
  induction fuel generalizing d with
  | zero => simp
  | succ fuel ih =>
    have hh:wz n d=true ∧ wA n fuel (d+30)=true := by
      simpa only [wA,Bool.and_eq_true] using h
    obtain ⟨hblock,htail⟩ := hh
    intro j hj r hr
    cases j with
    | zero => simpa only [Nat.mul_zero,Nat.add_zero] using trialBlock30_sound n d hblock r hr
    | succ j =>
      have hh := ih (d+30) htail j (by omega) r hr
      have heq:d+30*(j+1)+r=d+30+30*j+r := by omega
      rw [heq]
      exact hh

theorem qY (n:ℕ) (h:qX n=true):n.Prime := by
  by_cases hn31:n ≤ 31
  · simpa only [qX,hn31,↓reduceIte,decide_eq_true_eq] using h
  simp only [qX,hn31,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨h2,h3⟩,h5⟩,htrial⟩ := h
  by_contra hprime
  let p := n.minFac
  have hp:p.Prime := Nat.minFac_prime (by omega:n ≠ 1)
  have hd:p ∣ n := Nat.minFac_dvd n
  have hpsq:p^2 ≤ n := Nat.minFac_sq_le_self (by omega:0 < n) hprime
  have hple:p ≤ Nat.sqrt n := Nat.le_sqrt'.2 hpsq
  have hp2:p % 2=1 := by
    rcases Nat.mod_two_eq_zero_or_one p with hp0 | hp1
    · have hh := (Nat.dvd_iff_mod_eq_zero.mpr hp0).trans hd
      have := Nat.dvd_iff_mod_eq_zero.mp hh
      omega
    · exact hp1
  have hp3:p % 3 ≠ 0 := by
    intro hh
    exact h3 (Nat.dvd_iff_mod_eq_zero.mp ((Nat.dvd_iff_mod_eq_zero.mpr hh).trans hd))
  have hp5:p % 5 ≠ 0 := by
    intro hh
    exact h5 (Nat.dvd_iff_mod_eq_zero.mp ((Nat.dvd_iff_mod_eq_zero.mpr hh).trans hd))
  have hpne3:p ≠ 3 := by intro hh; exact hp3 (by rw [hh])
  have hpne5:p ≠ 5 := by intro hh; exact hp5 (by rw [hh])
  have hp7:7 ≤ p := by have := hp.two_le; omega
  have hr2:(p % 30) % 2=1 := by
    simpa only [Nat.mod_mod_of_dvd p (by decide:2 ∣ 30)] using hp2
  have hr3:(p % 30) % 3 ≠ 0 := by
    simpa only [Nat.mod_mod_of_dvd p (by decide:3 ∣ 30)] using hp3
  have hr5:(p % 30) % 5 ≠ 0 := by
    simpa only [Nat.mod_mod_of_dvd p (by decide:5 ∣ 30)] using hp5
  have hrem:p % 30=1 ∨ p % 30=7 ∨ p % 30=11 ∨ p % 30=13 ∨
      p % 30=17 ∨ p % 30=19 ∨ p % 30=23 ∨ p % 30=29 := by
    have hc:∀ r:Fin 30,r.val % 2=1 → r.val % 3 ≠ 0 → r.val % 5 ≠ 0 →
        r.val=1 ∨ r.val=7 ∨ r.val=11 ∨ r.val=13 ∨
        r.val=17 ∨ r.val=19 ∨ r.val=23 ∨ r.val=29 := by decide +kernel
    exact hc ⟨p % 30,Nat.mod_lt _ (by decide)⟩ hr2 hr3 hr5
  have hrepr:∃ j r,j < Nat.sqrt n/30+1 ∧
      r ∈ [0,4,6,10,12,16,22,24] ∧ 7+30*j+r=p := by
    rcases hrem with h1 | h7 | h11 | h13 | h17 | h19 | h23 | h29
    · exact ⟨p/30-1,24,by omega,by simp,by omega⟩
    · exact ⟨p/30,0,by omega,by simp,by omega⟩
    · exact ⟨p/30,4,by omega,by simp,by omega⟩
    · exact ⟨p/30,6,by omega,by simp,by omega⟩
    · exact ⟨p/30,10,by omega,by simp,by omega⟩
    · exact ⟨p/30,12,by omega,by simp,by omega⟩
    · exact ⟨p/30,16,by omega,by simp,by omega⟩
    · exact ⟨p/30,22,by omega,by simp,by omega⟩
  obtain ⟨j,r,hj,hr,hpr⟩ := hrepr
  apply trialWheel30_sound n _ 7 htrial j hj r hr
  rwa [hpr]

theorem all_prime_of_all_true30 {xs:List ℕ} (h:xs.all qX=true) :
    ∀ p ∈ xs,p.Prime := by
  intro p hp
  exact qY p (List.all_eq_true.mp h p hp)

end zl

namespace zp

def get (width data index:Nat):Nat :=
  (data >>> (width*index)) &&& ((1 <<< width)-1)

def wl (L p:Nat):Nat :=
  min (min (L+p-1-L%p) (L+p^2-1-L%(p^2))) (5*p^2)

def qI (qW wC:Nat) (L H:Nat):Nat → Nat → Bool
  | 0,_ => decide (H < L)
  | count+1,data =>
      let x := data &&& 4095
      let rest := data >>> 12
      if x < 2589 then
        let p := get 16 qW x
        let a := L%p
        let b := L%(p^2)
        let U := min H (min (min (L+p-1-a) (L+p^2-1-b)) (5*p^2))
        decide (L ≤ H ∧ L ≤ 5*p^2 ∧ p ≤ 2*a ∧ p^2 ≤ 2*b) &&
          qI qW wC (U+1) H count rest
      else
        let i := x-2589
        let m := get 27 wC i
        let U := min H (108*m^2+3*m-2)
        decide (i < 233 ∧ L ≤ H ∧ 5 ≤ m ∧ 96*m^2-2*m ≤ L ∧ L ≤ 108*m^2+3*m-2) &&
          qI qW wC (U+1) H count rest

def zt (test:Nat → Bool) (width:Nat):Nat → Nat → Bool
  | 0,_ => true
  | count+1,data =>
      test (get width data 0) && zt test width count (data >>> width)

theorem get_shift (width data i:Nat) :
    get width (data >>> width) i=get width data (i+1) := by
  simp only [get,Nat.mul_add,Nat.mul_one,← Nat.shiftRight_add]
  rw [Nat.add_comm width (width*i)]

theorem allPacked_sound (test:Nat → Bool) (width count data:Nat)
    (h:zt test width count data=true) :
    ∀ i < count,test (get width data i)=true := by
  induction count generalizing data with
  | zero => intro i hi; omega
  | succ count ih =>
      have hh:test (get width data 0)=true ∧ zt test width count (data >>> width)=true := by
        simpa only [zt,Bool.and_eq_true] using h
      intro i hi
      cases i with
      | zero => exact hh.1
      | succ i =>
          have hv := ih (data >>> width) hh.2 i (by omega)
          simpa only [get_shift,Nat.succ_eq_add_one] using hv

theorem qD (L U p:Nat) (hp:0 < p)
    (hLU:L ≤ U) (hU:U ≤ L+p-1-L%p):L/p=U/p := by
  symm
  apply (Nat.div_eq_iff hp).2
  have he := Nat.mod_add_div L p
  rw [Nat.mul_comm p (L/p)] at he
  have hm := Nat.mod_lt L hp
  constructor <;> omega

theorem singleEnd_spec (L H p:Nat) (hp:0 < p)
    (hLH:L ≤ H) (hL5:L ≤ 5*p^2) :
    L ≤ min H (wl L p) ∧
    L/p=min H (wl L p)/p ∧
    L/p^2=min H (wl L p)/p^2 ∧
    min H (wl L p) ≤ 5*p^2 := by
  have hp2:0 < p^2 := pow_pos hp 2
  have hm := Nat.mod_lt L hp
  have hm2 := Nat.mod_lt L hp2
  have ha:L ≤ L+p-1-L%p := by omega
  have hb:L ≤ L+p^2-1-L%(p^2) := by omega
  have hLU:L ≤ min H (wl L p) :=
    le_min hLH (le_min (le_min ha hb) hL5)
  have hUp:min H (wl L p) ≤ L+p-1-L%p :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hUp2:min H (wl L p) ≤ L+p^2-1-L%(p^2) :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  exact ⟨hLU,qD L _ p hp hLU hUp,
    qD L _ (p^2) hp2 hLU hUp2,
    (min_le_right _ _).trans (min_le_right _ _)⟩

def zr (m:Nat):Prop :=
  (6*m+1).Prime ∧ (12*m-1).Prime ∧ (12*m+1).Prime

theorem lowCheck_sound (qW wC L H count data:Nat)
    (hp:∀ i < 2589,(get 16 qW i).Prime)
    (ht:∀ i < 233,zr (get 27 wC i))
    (h:qI qW wC L H count data=true) :
    ∀ n,L ≤ n → n ≤ H →
      ∃ p:Nat,p.Prime ∧ n ≤ 5*p^2 ∧ p^2 ∣ n.centralBinom := by
  induction count generalizing L data with
  | zero =>
      simp only [qI,decide_eq_true_eq] at h
      intro n hLn hnH
      omega
  | succ count ih =>
      unfold qI at h
      dsimp only at h
      split at h
      · rename_i hidx
        simp only [Bool.and_eq_true,decide_eq_true_eq] at h
        obtain ⟨⟨hLH,hL5,hc1,hc2⟩,htail⟩ := h
        let p := get 16 qW (data &&& 4095)
        let U := min H (wl L p)
        have hprime:p.Prime := hp _ hidx
        obtain ⟨hLU,hdiv,hdiv2,hU5⟩ := singleEnd_spec L H p hprime.pos hLH hL5
        intro n hLn hnH
        by_cases hnU:n ≤ U
        · exact P156.prime_on_interval n L U p hLn hnU hprime hdiv hdiv2 hc1 hc2 hU5
        · exact ih (U+1) (data >>> 12) htail n (by omega) hnH
      · simp only [Bool.and_eq_true,decide_eq_true_eq] at h
        obtain ⟨⟨hidx,hLH,hm,hlo,hhi⟩,htail⟩ := h
        let m := get 27 wC ((data &&& 4095)-2589)
        let U := min H (108*m^2+3*m-2)
        obtain ⟨hp0,hq0,hr0⟩ := ht _ hidx
        intro n hLn hnH
        by_cases hnU:n ≤ U
        · apply P156.wa m n hm hp0 hq0 hr0 (hlo.trans hLn)
          exact hnU.trans (min_le_right _ _)
        · exact ih (U+1) (data >>> 12) htail n (by omega) hnH

structure zf where
  lo:Nat
  hi:Nat
  count:Nat
  data:Nat

def zA (qW wC H:Nat):Nat → List zf → Bool
  | L,[] => decide (H < L)
  | L,⟨lo,hi,c,d⟩::rest =>
      decide (lo ≤ L ∧ L ≤ hi) && qI qW wC lo hi c d &&
        zA qW wC H (hi+1) rest

theorem zB (qW wC H L:Nat) (blocks:List zf)
    (hp:∀ i < 2589,(get 16 qW i).Prime)
    (ht:∀ i < 233,zr (get 27 wC i))
    (h:zA qW wC H L blocks=true) :
    ∀ n,L ≤ n → n ≤ H →
      ∃ p:Nat,p.Prime ∧ n ≤ 5*p^2 ∧ p^2 ∣ n.centralBinom := by
  induction blocks generalizing L with
  | nil =>
      simp only [zA,decide_eq_true_eq] at h
      intro n hLn hnH
      omega
  | cons b bs ih =>
      rcases b with ⟨lo,hi,c,d⟩
      simp only [zA,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨⟨hlo,hhi⟩,hblock⟩,hrest⟩ := h
      intro n hLn hnH
      by_cases hnhi:n ≤ hi
      · exact lowCheck_sound qW wC lo hi c d hp ht hblock n
          (hlo.trans hLn) hnhi
      · exact ih (hi+1) hrest n (by omega) hnH

end zp

namespace zp

def qW:Nat := 0xd58bd55fd549d537d535d531d523d513d50dd50bd4f9d4f5d4e7d4e3d4e1d4ddd4c5d4b1d4abd4a5d495d493d48dd489d483d481d469d463d45fd459d44bd43bd433d42fd427d415d40fd405d3fdd3ebd3c9d3b1d3a5d397d393d387d37bd375d369d355d34bd343d32bd321d315d2fdd2fbd2f1d2e9d2e3d2c7d2bfd2b3d2a7d2a3d29dd28bd289d283d27fd279d265d261d259d247d23bd235d21fd217d211d20dd1ffd1e3d1d7d1d5d1c3d1bdd1b1d199d195d187d181d17dd177d171d16bd169d15dd159d157d141d12fd12dd117d103d0ffd0e7d0cdd0c1d0bdd0abd0a3d09fd099d085d081d06fd069d04fd04bd03dd033d021d01fd015d013cff7cff1cfefcfd1cfcdcfc5cfb5cfb3cfa9cf9dcf9bcf89cf7dcf79cf6dcf65cf61cf5fcf55cf4dcf3bcf37cf19cf0bcf07cef5ceedcee7cee3ceddced7cec9ceb7cea7cea5ce99ce93ce8fce7dce7bce65ce51ce4dce47ce2fce21ce15ce0bcdfdcdf7cdf1cde7cde5cdd9cdd3cdc1cdbbcd9fcd97cd93cd81cd67cd63cd5bcd57cd51cd49cd3fcd3dcd31cd25cd1fcd15cd09cce9cce5ccd1cca7cca3cc9bcc91cc8bcc89cc61cc59cc4dcc43cc41cc2bcc23cc1dcc19cc0dcbffcbe9cbddcbd7cbd5cbd1cbc3cbb9cbb3cb9fcb99cb71cb65cb63cb59cb53cb35cb17cb09cb05cb03caedcae5cad9cac9cac3cabbcab5ca9fca9dca93ca8dca7fca75ca73ca69ca5bca55ca4bca39ca37ca25ca09ca07ca01c9ebc9e3c9dfc9d9c9cbc9b5c9afc997c98fc989c979c96bc95fc953c941c93dc91fc919c911c905c8f9c8efc8edc8e7c8e3c8dbc8cfc8b7c8a1c895c893c88fc88dc881c857c853c83fc839c829c81dc803c7fdc7bbc775c773c739c707c6b9c6b3c6a9c6a1c697c623c5fbc5dbc5c3c5a7c575c4f1c499a5dda5d9a5c5a5a7a5a3a59da597a58ba585a577a56da561a55ba553a543a53ba535a52ba529a511a4ffa4f3a4efa4eda4e1a4d5a4d1a4cba4c5a4c3a4b9a4ada49ba493a475a469a463a459a457a44da43ba427a423a421a41da40fa3ffa3fda3f1a3e7a3e5a3e1a3dba3d5a3c7a3b7a3afa3a9a3a5a39fa397a387a37ba379a373a355a351a349a331a32ba321a31fa309a301a2d7a2d1a2bba2b3a2afa2a9a29ba295a291a28ba289a283a27da279a26ba24da247a231a22fa229a223a213a207a1fba1b7a1ada1aba1a5a18da187a17da175a11ba111a105a0f3a0e5a0dfa0dba0c9a0bda0b7a0b5a099a079a075a061a033a00d9fe59fc19fb39f919f7d9f779f439f3b9f379efb9ebf9ea19e8f9e819e6f9dc39da59d5b9c659b939b358b218b138af58ad78ad18ac78ac18ab58ab38aa38a858a798a778a6d8a5f8a5b8a4f8a498a418a358a238a198a0b89ff89fb89f589ef89db89d189cf89c389b989b3899b89958981896389578951894d89458939892d89278923891b8911890b890988fd88f388ed88eb88d388cf88a5889388918885887b8867886188518843883d88378821881f881b8819880387f787dd87cb87c787c587bb87b387a987a1878f8785877f87778771876b875b875987478735872f872b871f871d871786f586ef86e986d786d186cf86c586c386b786b386a786a586998687867d86758663864d8641863f8639862f86218617860f860985ff85fd85f985eb85e185db85d585d385cd85b785a985a585a38587857b856f856d8563855d8551854f854b850d850984f784f184ef84e384cd84af84a984958491848b8483847784658461844f84478441843b8425842384138411840583ff83ed83e983e783dd83d783d583cb83b983b183a7838f836f83698365835d835783538351834d8341833f83358333832d83298321831b830b82fd82f982f182df82d582cf82c782bd82b582b1829382858281827b826f8261824f824982458243823f823382318225821f82158209820781df81c781bb81b381af81a7819d819b8189817f817d815f815981538143813b8131812f811d8119810d810580ff80f580e780e180db80d780cb80c980bd80ad80ab80a58095808f808d80778065804b80478041803f80238021801d8015800f800b80037fed7fcf7fcd7fc97fc37fb57faf7f8d7f877f797f6d7f637f617f5b7f4b7f437f3d7f397f337f317f197f157f137efb7ef77ef17eeb7edf7ed37ebb7eb97ead7ea77e9d7e9b7e917e7d7e797e737e717e6b7e677e617e557e477e437e417e357e2f7e2b7e297e057e017dfb7ded7de97dd57dcb7dbf7dbd7db77dad7d9f7d8f7d8d7d777d637d537d3f7d3b7d397d337d1b7d097d037cf77ced7ce57cdb7cd57ca37c8b7c817c737c697c677c497c377c197bef7beb7be97bb37ba97ba17b9b7b717b4f7b3b7b377b1d7b177aed7aa17a7d7a657a277a237a1579f379cd79a379576e036ddb6dcf6dcd6dc36dc16db76db16da56d996d936d7f6d7b6d736d616d5d6d4f6d3f6d396d316d2b6d276d256d0f6d0d6cfd6cf56ceb6ccb6cc76cb36caf6ca96ca16c9b6c976c916c8f6c836c7d6c776c736c676c656c5f6c5b6c596c556c356c316c2b6c296c196c056bff6bef6be16bdb6bbf6bbd6b9f6b956b936b896b876b756b5f6b596b576b416b396b2d6b276b236b116b0f6b056ae76ae16ac96ac16aa36a936a916a8d6a876a7b6a756a696a676a4b6a3d6a376a2b6a0769f769e569e369df69d369c569c169bb69b569b369a36997698969836971696b6965694f69496947694369296917690d690b690168ff68ef68ed68e168d768d168c568bd68b168996871686b68696863685d6859684d684b6839682d681768116809680367e567df67856781673f671f670366e366b96689667d6673663b6607660165e365a565a164c764755d135cf95ced5cdd5cc95cc35cbf5ca75c895c875c7d5c775c755c6f5c515c4d5c4b5c475c395c335c2f5c295c1d5c0f5c0b5c095c055bfd5bf35bf15beb5bd55bc95bb15ba35b975b875b795b675b4b5b495b3d5b2b5b255b1f5b195b0f5b015afd5afb5aef5ae55ad35abb5aa95aa35aa15a9d5a955a855a7f5a775a675a5b5a4d5a3b5a2f5a295a1f5a175a135a115a0d5a0159ff59f559f359ed59e959e359db59d159bd59b359b1599f59995989597b5975595d5957594d594b59455921591b5917590358ff58f958f158df58d558d358c758c158bd58b558ab58a958a35897588d587b5873586f586d585d585b5855582d582b58275815580f580d580357ef57e557d357d157c557b557af57a957a15789577d5777576d5761575f574d57475723571f5713570b57075705570156ff56f356e756d556b156ad569b568f568d5689568356755671566b565f565d564d564b563f56395633562f562356175615560f560b55fd55f355ed55e755d955c955b755b155a9559755855579556f55675563555b5551554f553d5539552b551b550d550754fd54f754eb54e954df54d154c554b3549d5491548f5471546d546b5461545f545554535449543b54375435541954135411540d53f553f353ef53e953db53b953995395538f538753835381534b5347534553415323531d52eb52db52935273521f51df510750fb3d9d3d913d853d7b3d753d6f3d433d3f3d373d333d2d3d213d1f3d1b3d193d0d3d033cf73cf13cdf3cdd3cd13cc73cbf3cb53ca73c973c893c853c713c6b3c653c5b3c533c4f3c433c353c293c1f3c173c113c0d3c013bff3bf53be33be13bd73bd13bcb3bc33bb93bb73bad3ba73ba53b9f3b9b3b893b813b7b3b713b5f3b593b533b453b393b2d3b233b213b1b3b113b033afd3af33aeb3ae53ae13ad53acd3ab73aa93aa53a873a793a6d3a673a5b3a513a4b3a313a2b3a273a1f3a153a133a0339fb39ef39eb39e539dd39cd39bf39af39a7399b39953991398b397d3979396b395b394d3941393d392f392939253923390138ff38dd38d538c538a7388f387d3871386f385f385738533835380537f737df3707366d364f2e972e852e7f2e5b2e572e3f2e392e332e2d2e252e032e012ddf2dd32dc72dc52db52db32da92da12d892d652d4d2d492d432d3b2d1f2d1d2cff2cef2ce32ccb2c352c232c092be72b992b6f2b4b2ae32abb289f28972881287528672861285d285b28512849283f283d28312821281f281b2813280d2807280327ef27e327d127c527c127b927b327af27a7279d279b2795277f27772773276d276b275f27552753274d273727352719271726f526ef26dd26d526cb26c926c326b326ad269f269b268f26832681267b266f2669266526592653264b263f263b2635262926272615260f260b260525f925f725e125d925cf25cd25bd25b125ab259f259d25972593258d25812573254f2543253125272519250124fb24f724f524df24dd24d924d724cd24cb24c524bb24b524af24a1249b2485247f247d2479246b2467245f244d24432441243d242924192417240b240523f923f323ef23e323dd23d523c923c523bf23b123ad23a72395238f2383236b2363235923532351234523352333232f23292327230b2309230322f722ed22e522e122db22bd22b722a3229f229d229122872285227f2275227322672263224f224b22392231222b22252221221b220f2209220321fb21f521f121e921e521dd21d721c721c121b521b321af21a1219721952185217d2173215f215b2159214f2149214121352113210d20ef20ed20e720c520c320b920b120ab20a12089207d2077206920652063205f2051204d20472033202d20292027201d201b20111fff1ff31feb1fe71fe11fbb1fb51fa51f9d1f971f911f751f671f511f491f391f1b1f0f1efd1ecb1ec51ea11e891e491e2f1df91de11ddb1ba71b911b831b7f1b731b6b1b651b591b551b4f1b471b411b3b1b371b311b2f1b251b231b051aff1afb1af31ae31ad71ad51acf1ac91ab91ab11aad1aab1aa71a931a891a871a7d1a7b1a6b1a691a511a4d1a3f1a351a2f1a2d1a231a211a171a111a051a0319fd19ed19db19cf19c719b519b119ab19a919a319991997199319811979195b19511949194519331931191b191518fd18f518eb18e518df18d918d718d118c718c118b918b318ad18a7189d189b188f1885187f187d1877187118671855184d18491843183b18371835181d1813180717ff17f517f317e917e117d517cb17c917bf17b917b317a5179f179b1795178d177b17771763175d174117331723170916f716eb16cf16c3169316451625161b16151613160f160915f715d715cd15c515c115bb15b5159b15971591158f1583157f157d156b15671565155f154915431541153d1537152b15291525151f15171511150b150514e714e314d514cb14bd14b714b114a1149f1499148d14751471146f146b1459144d1445143b1433142f1421141b13ff13f913f313ed13eb13df13d913d513c313bb13af139f139d13931391138b13871381137b136d13691367135d1357134f1349134513431337132d13271319130712fd12df12d112cd12bf12b912b312af1297128f127912731271125f1241122b1223121f121d120d11fb11f511ef11e711d711d111c511c311ab11a711a511a1119b118d11831181116f11691163115f1159114711451139112d11271115110b110510fd10f310f110e710c910c110bb10b110af10a510a3109d1093109110871085107b1079107310691051103f103d1039102b10251021101f100f10030ffd0ffb0fef0fe90fd90fd30fd10fbb0fb50fb30fad0fa70fa30fa10f950f7f0f6b0f670f5b0f590f530f4f0f4d0f470f430f310f290f250f170f0d0f0b0f070ef90eef0eed0edb0ed50ed10ec30eb90eb70eb10e9b0e950e8f0e870e7d0e750e710e6b0e5d0e590e570e4b0e3b0e350e2f0e270e210e1d0e170e090dff0dfd0df30de70de50ddb0dd50dd30dcd0dc90dc70dbd0db70dab0da30d8d0d8b0d870d850d810d790d690d550d4f0d3f0d3d0d2d0d2b0d210d1f0d130d0f0d030d010cfb0cf70cf10ceb0ce50ce30cc70cbb0cb90cb50cb30c9d0c950c910c890c830c770c730c6d0c610c5f0c5b0c410c310c2f0c250c110c0b0c070bfb0bf50be90be10bdd0bcf0bcb0bc30bb90bb70b9b0b990b930b8d0b890b7b0b6f0b650b5d0b570b510b470b3f0b2d0b290b230b1b0b150b110b030af30af10aed0ae70ae50ad90acf0ac10abd0ab50aab0aa90a9f0a990a970a930a8b0a850a810a7f0a7b0a750a6f0a670a630a610a570a490a3d0a390a310a210a1f0a1309fd09f709f509ef09eb09e309d909c709ad09a909a3099b098f0989098509770971096b095f09590955094f094d094909430935092f092b09250923091d0907090508f908f508ef08e908e108dd08db08cb08c308bf08bd08ad08a5089f089b08830869085f085d0859085308510841083f083308290827082308210815080f080507f707ed07eb07e107db07d307cf07cd07c907c307bb07b5079f079d078d078b07790773076d0761075707550751074f074b074507370727071f0713070906fd06fb06f706f106df06d906d306cd06c506bb06b906ad06a306a1069d06850683067f06790665065b06550653064d064906470641063d062f062b0623061f06170611060d060705fb05f305e705db05d505d105cf05cb05c905bf05b305ad05ab05a7059f059905950593058f058105770565055d05570551052f05290527051b051705150511050b0509050304ff04fd04eb04e104d504cf04cd04c704c104bd04b104a904a3049d0493048b0481047f04690463045d0455044f044904450443043f042d04270425041b0419040f0409040703fd03fb03f503f103e503df03d703d103cb03c703b903b303ad03a903a10397038f038b037703730371036d035f035b035903550347033d033b03370335032b0329031d03130305030102f902f502ef02e702e302dd02d702cf02c502bd02b302ab02a502a102950293028d0287028302810277026b02690265025f025902570251024b0241023b02390233022d0223021d020b020901fd01f701f301eb01e701df01d301cf01cd01c901c101bb01b701b101af01a501a301990191018d0185017f017b0175016f01670161015d015b0151014b013d0139013701330125011b01190115010f010d0107010100fb00f100ef00e900e500e300df00d300c700c500c100bf00b500b300ad00a700a3009d00970095008b00890083007f0071006d006b00670065006100590053004f004900470043003d003b0035002f002b00290025001f001d0017
def wC:Nat := 0x5bc935aad13123465a56e6760e0c885f6988c16df01df8e9e640e8b94ea886c0f6b0cbc31398037f3ad47e555561e74a0ffb812f962ca3c74b643775887f37b88efe4e69c45ab7354fc3a6486d48bd8e2c165719b2a206984f6f56495c8f611a7331214991e3ec4868765d700df31951a4dcfa319a5245d88858b05e6414c931a2731e5c49e8c388b5f0c106cd3c1efa2083a694f86e245a0cfb188187a3f02e27d00570acc0a421a81357ecc247983044c740081b0fc0f491501cd2a483659f206680280c14e0816c84902af5bd05101fa098c48812014f021f60c0400a12078c24c0e3c7c01ad8710329ee805f74e40b4041015373c028019a04b742c08e483810c55201f9ffa03ba29007074c80d4149019008402f2ba005904c80a7e8c013c9dc02552b40466700084c3900fa64201d824c037a5d006906f00c63c20175f9c02c169005327e009cec001281fc022eaa0041d85007c2a600ea2f401ba91803434b006274600b9a8c015e19802943c004dd3c0092e000115008020bfd003dc3e00748f000dc198019f370031026005ca4800aeb300149830026e080049524008aac8010635001ef32003a9f8006ebe000d0fd0018abc002e8a0005882000a78f0013c86002550c0046a800085df000fd9a001df780038ae0006ca2000cdc00018744002e33800573a000a4a800137800024b88004574000841e000f94c001d628003796000690a000c68400176b0002c3e000538e0009eec001321800241800045ba00084d0000fa78001da600038ce0006b80000cba000186b0002e7200058e8000a9b800140a000268e0004a780008e080010c200020280003da800070d0000d7b00019a200032140005fd0000b3c00016460002a5c00050580008c600010e200020980003f9800075d0000e620001b9800035c00005f60000b4200015a800028f80005000000980000122400023a000041500007f80000f3c0001d1000038900006ba0000ca800018100002ef000055a000096400011a800022b000042400007fc0000da00001a9000033600005900000b1800014f000021e000036000006180000a10000138000021c00003c800006e

def blocks:List zf := [
⟨2082,5394,128,(expandCertificate 128 5 12 0 0x7360d645ac8b0ef811f059e0e2c1eb6bd8e79dcc6ad8d63cea5b5cb7b96c7286b6ad4c5a98b4b52c6998d1b1a15352b4296d6254c2296a6212c5158a41d2859c4950d2a12547429283a507325061a4c0)⟩,
⟨5395,10959,128,(expandCertificate 128 5 12 4 0xa42324aa53ac6149d6726beb38562e7c254936924324c6c9b17c26e8ca2e83e4e444d0901b0941ed71e115bd8e8c1f172e2e799cf5c0d17922f545ee831b07458d7b60e541a48358e63d4b6ac6e611cc)⟩,
⟨10960,18744,128,(expandCertificate 128 5 12 10 0x9d6d8b3eeeade91b56ef9467744af3a42349baf17cab48c256a3eb499df3ac1f47ca6c94e548be70a41cf74dd193e127cdae9466e83e2c945ee83a246c1b1601ed244ab8adf12322c7c58e8352b6b98a)⟩,
⟨18745,29055,128,(expandCertificate 128 5 12 18 0xb4675cca98acef4942378be8dc3e75646aea39778d27064a95646b473e6fa3d906c64ea3a6e8d04ca3dcc852128ce937c25492e711ca136b24c9c1d174e2e641915ce020c40a729895c44d52df13ba2f)⟩,
⟨29056,41963,128,(expandCertificate 128 6 12 20 0x71f7604da79c7dc5995a071b7584dd51f61975b79b69551e41855b55969d4946d475349d6996d04d061b6115573d839b6556913d74d85566546135975186964d96125976583d35195d65404d83d56113173544cf3165135505946154d0456458)⟩,
⟨41964,57731,128,(expandCertificate 128 5 12 38 0x75630a42b093e749c57282966951f062e1372e2b9366b545ee83a259c1727298a7aa664c52f4ae0c6a1e87448d63e083b970795ac32d0d539e76b1cf1a86b7b98453da45b0ae61da8521ec0392a62cc9)⟩,
⟨57732,76178,128,(expandCertificate 128 5 12 46 0xa3a11955cc9c290899359460799d9274dd4729e59c50d4492f8b1107c4b253a292adcc7a2028bd2d5c5c3830a929d8779e2a5b970485ed52c50029ca5a8e84bd266adcc508a6409616a8ac485416a561)⟩,
⟨76179,97250,128,(expandCertificate 128 5 12 54 0x9c1e789d485d5689b6b08ca3349dca9b1ab24e30625718246f8b10e3acea84ce649a506c5488262f740837ba014bdd07348b794896bd6c71e07609ac729693b94548dcc5b4ce225806ad423b0ed238a6)⟩,
⟨97251,121793,128,(expandCertificate 128 5 12 57 0x54f3a5f170d6634b99db5de98d6299b4c9a24aaf9e228b5690c4db67c5f86e512b1b15c963654eaf653109da9879233bd16f9da6ca05d37d24a82a6aa46b263d8d2aa4b9ae8b7300f8c24ea014d7c573)⟩,
⟨121794,149005,128,(expandCertificate 128 5 12 62 0xdf6cad67bbc730bbea75e335cb3f1adaf2e9595556550b6a34cd2bcad34e5e5b5c5dacb4658ae61a85277c974a5e690adb0fd5e515e2d9b156acca177e6d59533435a77ae1afb4aef6d6336de009c6f1)⟩,
⟨149006,178796,128,(expandCertificate 128 5 12 68 0xccedbf73f32d3784ebb23df4c9c78cbe2d1cef3ca7755c57975c65c962f4d53916cf1ab72cbce358e56997ef109df30262391565673dd1ae6f29cb12cc8974c233bcf063dcf583b0fabed3a625001272)⟩,
⟨178797,212646,128,(expandCertificate 128 6 12 76 0x78e6da85470e46155955c7994dd6d761e61a71a74b51b79b45c45d6985de5d66d575a79361b65d5946925586d274c4da4dc61165151768d49849941a5dc5546166493124d950a5d16534965571ce4d25ca0165514994900c95d56554c7516457)⟩,
⟨212647,249490,128,(expandCertificate 128 6 12 83 0x51d3d72617e271569175985931f3203a16d161a7c471e55f6a055855c7997d359a61e7205db50a81c3dd4194df4da70c60c7db65449d5d805575a51b61265c65268c28f5d84d459a58f45d6176576956cb49351941a5db40355164a6d2219016)⟩,
⟨249491,289037,128,(expandCertificate 128 6 12 89 0x78e92046176245a81789f8d96206d962260a49c75e89055f5204a279d5184866c645f4596894dd7d54d715466074a59279221069b25f35075679c7dc6da65d29871b5997844d46dd3de4c335201769735c5136d561a70465b19c69d6943966d9)⟩,
⟨289038,331565,128,(expandCertificate 128 6 12 99 0x69985e4966df4a05da1904cb61e68d31279d55251671b75f24761c7997dd5943da4987586515dc69d6d940a71a75579b6522dd6856d65402da39b3974dc65d59569548c5cc19660c54f64f68f6d870b21251a5db34b4c964954c4895990895c9)⟩,
⟨331566,377130,128,(expandCertificate 128 6 12 100 0xa6591b72672971f72372471da1d4149287a269c6a36d586588b91272181b66365a2df8a09125217e26995a579789791739b75b5225647d881855a85a91a55c7a079c6646d181e8916115db7a249d01c7d02986d309471478d69b61955275a6c0)⟩,
⟨377131,426731,128,(expandCertificate 128 6 12 109 0x6a67a37dd4d59d589e1a592692175a6609a479b85b7db89d31829e2a37246d484b8944dc6616624e44df4d78608979187074d96e36dd4de4df89561a6157555db7a379b5d581501d89d15f68f6d95127d055a54f61b71b61e61f6115515827dc)⟩,
⟨426732,478585,128,(expandCertificate 128 6 12 119 0x64f95c7e275e6e46d485889f91d2e12d27d581e75c89f64f2e270f7d881b55e89675655c5595625476dd81a71a6144d766076175b65729c78c81059015e70e5ce49b7d12cd6df7147595d531a11d6006d67137983545dd59a34261571565268f)⟩,
⟨478586,534487,128,(expandCertificate 128 6 12 129 0x5a459a5977d571589e65b01f76025c79c3d881d55051f52165b74b79769781d6c07145d245b79255c61e6df50d41575549b4915dc4166964146cd55975978f41341b21c59d58f64f68f6cf7155c841241a61b40f45765471838d48d5da2d1245)⟩,
⟨534488,593814,128,(expandCertificate 128 6 12 124 0xb2fa1f607b566ebbec9d772282e8ef6ea967b67a15a6b5a48ae8af9a37daae571abd86e6a2ca6e9626ddb1fba49969ea6e582c6dda1d8a692791db1a95a6e96ea99a6e4860a25a60a996e762362a8953a4aa566684d7209239529d8a5e0256e6)⟩,
⟨593815,656165,128,(expandCertificate 128 6 12 139 0x2595e881d9a48519d1a25a508e64da7214e96e26159e4a5566565e8158dc9059573e2a207a47e51e67188c381a6da9df5635645655dd85488c91b99b6007237647657442d78608d795a7983a480965b71e51f85f5e055179c39d81a4d749f71b)⟩,
⟨656166,721695,128,(expandCertificate 128 6 12 148 0x9996245a07668e78dc7617e29227dc95e2c086459f65b4d89216917e32e475e85e8926d98d261f6216097a37a479671289b7db91b3d031e5e275851f51286011a7ce72281e20d75f4a04987966d65dd1d94da1cf55f1e065759c79c68f7dd6d3)⟩,
⟨721696,790301,128,(expandCertificate 128 6 12 155 0x9a09db7d41a68a78e869461f95f99d9ce8637956206276098e19199599da4e35e45d459d7a08949145a17c76628236e46de65c4c99065460e42c65137538df1e02d866265a7db81b70089e49f76069c6d77947c781d85455a71e55f56141879c)⟩,
⟨790302,862414,128,(expandCertificate 128 6 12 162 0x8a1a186e30966677a87ab656916956991a903e389a8253a801f31c91c9629d56206196e57dd68570599e5e25db5988638651ca78e7ce6d38177176928527608852457d85e281d6d14de7076a068d61b6217a27d150f1030934a05cb76249579b)⟩,
⟨862415,937118,128,(expandCertificate 128 6 12 172 0x85b65821721379c0dd91059961a51e46445f1c38c391c7dd6e23d43de25a71f8a049b9115d37e380c25e25989f72092071a7615560a47d265285d6898de0205e171959034f80f85c8dd4974936206e129671155979a7d185b1dd1de66159240e)⟩,
⟨937119,1014187,128,(expandCertificate 128 6 12 160 0x8e7ca7630cf1a357761a5af3c6ea6dc2acb6d2bb63be3d73da939fa35cedaf1d1ea72d60b33030b9eb6bce6d1e669c2e674961ae7930cf0d219a1be14f3b6bc289ecc918268b1af2b8b7e796ac58b589ae7ef8717f385b9e9c5d7a2b227aaa32)⟩,
⟨1014188,1095604,128,(expandCertificate 128 6 12 171 0x9a7b30d57b71bb3beaaf5ad281ec6dcae5e4a6b532b73b74ba481ac19c6ccacaeea2f82795cb2bb6bb9fa9fc9f8ec8ee9f235eb29b5ea2bc5c865aa766d65ea68460ba09da7e47da96c96f55aac09aa79b90d9ee9db8294a2a22b6386a4ab9a0)⟩,
⟨1095605,1328267,128,0xed0f60ed0f90e40bf0f20f00f30d60f50f10f60c60e10e80d30f30f00f40f00f50f00d80ec0e30e50ef0e5a1d0d80de0e60e10e70e20dc0e30dc0e40e00e50c70d50dd0e70dd0d50e20d10e40d80e50e00e60dc0d00d10db0e10c10e30d70e50d60da0ba0d40dc0d40e20d40e40d40d90db0d90d40de0e00de0cf0d50e20df0e30df0e40df0e50da0d70d50d40e00dd0c60d60c60c00d20da0d70d30dd0e10dd0e40dd0c30d20d30c80ce0e00d00d40dd0c70df0db0d80c70e10dc0d60dd0da⟩,
⟨1328268,1598808,128,0x1030f71090f70fe0fc0fb1070f11080f410310210a1060fd1070e81080f60fc0f6a1e0f90eb0cf0fc0d80f70f40f80ef0f00f50f90f60f30fe0f30ed0fa0f70e00d30f50f20fc0f20e50e40f60f00e90fa0ea0de0f80dc0ed0ee0f20f60fa0de0fb0f70e80f80e80f90f40df0eb0df0f60e90f70f30f80ed0f90f40fa0f50ef0f10e30f80f30f90e30e80e00db0e90ec0f80ec0f90e50e40db0eb0f00d90f80f20f90e60f10f30ea0e60df0f50df0f60dd0f80dd0f00f20e70ee0e70e90f10eb⟩,
⟨1598809,1702163,128,(expandCertificate 128 6 12 223 0x8ee968c44b2f9e6b700311e3a2c3edc27c6798d82f822b1eb68a917518e9c2c86e6df6eaa1f6e4b27b6064cbe3aab6e846c6ee46f9c796a5e281d558aac9a854a3dc9dcb2ab58926a1b76ba6c567aa2824ae5b29ba956a54b84ba2ba2e8a3a63)⟩,
⟨1702164,2031198,128,0x11811a10511311412311e12411c12711c11f10b12012110f12211b12310f12711711a11e11510511211110b12611610c11b10c12111f12210c12511a10b10c10611511812211f12410711610711210e11312311f11d1201110f710f11811912111912211611a12011da1f1080fd10d0fd1061121101140f110f11110f0fc10c10a0ff11210d11310d0f91080f90fd1031121031060f910a0f910911110910410f11210f10410b0f61100f610d10a11210a0f510f1051060ed10b10e11110310c⟩,
⟨2031199,2149105,128,(expandCertificate 128 6 12 254 0xb9ca5c65e663aa782e651870364b149aab94beba256a179d567ae8563b29b40bea9a456b8168ae8e588aaa6ade927b68b9e56955496a55f99b9e4a20a56aa5ad68da86892991a7aa7ab79661a9a3a14aa47212e52266e86df6e0920311957a03)⟩,
⟨2149106,2270370,128,(expandCertificate 128 6 12 257 0xbeba8dcae91acd6d6fb70a31a238338b5990c10725a6bd408f08719f28738620ac929be9c29a2acea71a96e95832fb3073345eb5ea5eb9e668be8ca841e8a472daee829826a17b6b9221a7a5aa979ad9ae7a3ac47e98a5b98a1182c92daa7959)⟩,
⟨2270371,2862654,128,0x14914815015615115715115915114814d14c14e13c14614414715014715111c15214215414814e14c15614314a15113615314715414b15514b14d14514e13c14415013815314a15413812e13e14d14f14d14b14e151149a21a2012513712512711a13b13513c13612713012913113413111913811e13b11e12e13511c11e12313013413812f13a12f12411712c13511a11711e13712012d13412912012713513212813312511912b12c12111913113511e12f13213813312412311313411312e⟩,
⟨2862655,3004915,128,(expandCertificate 128 7 12 286 0x868552d6cf9b2d76fd2b44b055387aa193558e9f307ea203b8299bbc54d8d2b68f9cae7481da92e89b3880e58b424b043d6ea95c070d959e50bddaf68c5ea27eddab852e5b3a52ed4bc1e816346eb98b570d5c9c78d982b66887275ae16ba6aed0a86ca08b25cb1ba270a5e3442d4036)⟩,
⟨3004916,3149017,128,(expandCertificate 128 6 12 303 0x24cb5b8d5b0ce1bf1b2d76ad6a5e67aba73c34c59b6792c91ca9ccd1d28db1adc7f21a09749f68aac59caba26ce6b5942cbb1bb28e78f5adf9a9c6e71bd0f42bb70971a32bb4a66bce7a0aa0c4576e76876f76974a9b14a1b614ab4974acc17)⟩,
⟨3149018,3295727,128,(expandCertificate 128 7 12 293 0x8ac64317cc55ba830dfc43b21b3b80e4fbe71062215cf1d376901643771e0b362d9fbd78e21ba80e9aa06eecc4254d1eab82add2b6cadf2b5eb913560f60183cb16be5ac913b830211c6ef18b97c8dd417f0a02f70f5c245cd1b3e82915b773010357aa4e387cf160068d9d396eca0b2)⟩,
⟨3295728,3445543,128,(expandCertificate 128 6 12 324 0xaa985c992381a01525a5e5265ae9215a3729ad5b558222649eaa183ab65f78f388aa79287693233117ea7eca0a6d96258d6a966165c09057148aa7a39a3489a0955b3257627e77e87e966a918947801a23a576e431d0a66a86a9715459521952)⟩,
⟨3445544,3599536,128,(expandCertificate 128 7 12 306 0x5f021a98af5fbe7709da06eda04383120c5831a0b956d95ae84fdeae86f233c24b94a35e8dfc37311cbd42d5d2e38ce116889181d7b016b96ee95a46a91c1e80f52a486b1ca474911417ad5db4529172f7ec972f82e9bbd6ef94bb52fdac16b093b372cdd2d520102154e57ba5efd7ae)⟩,
⟨3599537,4221039,128,0x18a18919118b18119619219017816e19319719319818118317f18d19518819617018217e19818f18b18a17817518919417819517c17519119819218619319018e16f19417519517518a18c17d19117d19217d18118318d17319419019517018f17017519118517318a19318819417919617518916217019217018318718c18717ca2216716216c17417616e17216a17816a16f16a17916a17316316717115d17717417815d17916917d16916616d16f17516f16e17017816c17917417b174158⟩,
⟨4221040,4393033,128,(expandCertificate 128 7 12 347 0x62dcfbe72fe1b38b01eb47505d346d09dc376f193928f573170ea1ba70f97315afd9c03699eb772bd5a67c99d3280b1db560f5b0162f98b36efc03a78b9c3b7a655166ab602d4add29366c483e68fda4068adb357871eaf7cee01470a583362f1cbd6af9d3f7501ab7762ceaa6439eb9)⟩,
⟨4393034,5133207,128,0x1aa1a51ac1a51b51a51b719b1b81831a01a11a61ae1ad1b11a01b51a21b71a01b81b41ba19a19e1a21b219a1ac1a01aa1b51aa1b71aa1b81aa1901b41ae1a119519e1b219e1b31b51a01b81a019c1b01b11ac19818b1ae1aa1b21b71981ad17ca2319e19c19119318f17f1a018d19b18d1a318d18a19e19c17f19619f1981a119d1a317a19b17a19719e18e19919519f1951a018018919219a19218919018919619b19e18918f1941a01941a219c18f19717a19d19a19118719819b1a118716a⟩,
⟨5133208,5322346,128,(expandCertificate 128 7 12 377 0x6f120b9711973a5cd9734864dec08901f418cb23a943090c37ea4fb774f60bb64017aa8d05c3a7cd5dc2770cf457f19faa80f20bd48fa12a62a913f490113778ddac27b0df447d15aa57ec20306caa13c70f499868fca2d72ede337acd71d7ead81d4edddbc76f503a5efd7c05f09c12)⟩,
⟨5322347,5514493,128,(expandCertificate 128 7 12 381 0x14a5b29850d045931a5c176cdfb3650a1c288a5e3580d593e82ddcb6930dd4424a564058e1f4958d21bd88f62c27ee5d8b4aa5e436d119c66685ebf4085c9e87062297cf1a357ea18b68111dc682fa13378ad83f60ae22b8cad93b6b09a806cf1fc36d19b3d80650a884dddac8cfde3a)⟩,
⟨5514494,5710832,128,(expandCertificate 128 7 12 393 0x6b09ac36ab0fc57ee984980ae0bc84f54af88fa2af66edcc052d5d1a011df177ec202358e61b950f22bd54cd51f5efd4416f0dc4470ed5227a89b34801d9b776bd8be1d00e4468993ad78edab370cdfb082c219874a8da64ef57be76fd7c224653b94ee99a87c58b9d5cc98a372bdabf)⟩,
⟨5710833,5910317,128,(expandCertificate 128 6 12 420 0x715c27828c6dcaecd54239b0b2987162a9c8a197e5be5c2b31cca632e3273306daaf2ad641eb692929d2a1256c558294a66ab08c679b6a159c5a9be946a5a39ec02e63082581f8956d78e78d5b9571a4aa9629ab9ac7857d64e4a64a984db851)⟩,
⟨5910318,6113972,128,(expandCertificate 128 6 12 434 0x88f2240479939dda1da938e51a29176660276aa21b2129508608a4990ad51911a58da7e692752b21d61e20226398a1a455f19769376524a7a620a41891822158a94a98e4596e325e35a34386588321f6128d675b9616a269c150823164165147)⟩,
⟨6113973,6321770,128,(expandCertificate 128 7 12 420 0x4ecda3e690139c58708326ac152e7eba1ba70d189700917c25ed993774a4f387691a2478cdeb3806cab16a9171b6eedc3c72c91b420a0835746dd987ae161852b9a1b3c95abb3c6db9c707181c54713b448ade1c5ac99b648dd2393c550a968c10156ecdcaa3eb5d2d56648a758647b7)⟩,
⟨6321771,6534208,128,(expandCertificate 128 7 12 416 0x91124bf83165467691a479c91e4879022397ac5fcb7f323208ec4a42930c6c480966c56cf1bbf6ec9ca5872a1cc88d5f408ad632f8ed24b47ed2634787dec4411a047412503a70fe19462f22bc8cf18c090f651d6b05f00670dfc46f19bc76f2513880e1ebe861233f8efe41157015bb)⟩,
⟨6534209,6750028,128,(expandCertificate 128 6 12 442 0xe15e55c84f2ba3636cce7bb8bf9bfa8f1d2daa0d60d9a9b3e1ae9a92eb2fc75cb69f7b7862acda62296bd66db1bf2e1aa2362d827c34736739c6ecaeaefad3cd39a8d25db07138aa9dbbf38eb7b47b779202da129535a7d93ad3b22b689b39b5)⟩,
⟨6750029,6969510,128,(expandCertificate 128 7 12 428 0xa72e1af5a01dcd933e0c28b4a0c282fe53f568df3a9aea73aa1268c963123a0492d9c566be14d853d8c1671a4b266b1e4780b1ac89af9eac8abc634832a0cb82d1d4e91116b83ea0fbd851a13d0905b3988c1fba812a0286909a3e7881ea083124b199141c05e71d1c67259cb58f62b4)⟩,
⟨6969511,8080377,128,0x1f020b21b20b2141f82152191dd21a21c20122021220e20c21720f1f621b20821020721420721c20720a20920420b21721221821b1d820f20e20c21921421a2162021e21f821821221121c1e420b20120f20120320e20320121021b20021c2182061e21ff2112132192132111e91de21521b20820a21620aa241fc1ef1f51f41fd1ea1fe1d92001f91f21f01c91fa1f61fb1ee1d91e71fd1db2001db1cb1ef1ba1e11e91e11f61fc1f71fd1eb2001eb1ea1f31ea1ee1db1ec1d11fb1d11fc1f6⟩,
⟨8080378,8320275,128,(expandCertificate 128 7 12 485 0x6aa202e62ee13b62b9bbd16f958a70d19417491db06cddeb76c78baa82e17395ce92bb44f53be6ad97c05eacd897279d2d76a5e9e36b8da146e19ba26ec9be20c50255cd9ca86ac9eb37c5162a60dc6a24ce58ba6ced33e00b9923668dba34ebdcaf74bde9a4eb1a31549093256e95bc)⟩,
⟨8320276,8562958,128,(expandCertificate 128 7 12 483 0x78de49398d20c514d61c72ea9f49732d9aa88f22c17109c2a90f649e6ec5d3e34fddb9831de4878921807ada2338acdf3a92ddcaf62894bd52d194870fa0b574d61a278e5bac7a9df2b5ee1a3b80eda455cf17325cd86ad82b4e3e60fd8278a51d943905ea962d1b457ea563580a43bb)⟩,
⟨8562959,8809370,128,(expandCertificate 128 6 12 504 0x81ba78d2ebf133988097cd5bd9bde8b68e28984eefb888f59f71acd3b6bc69fa1fbdfdaede6e1fc1f6b4a677a0b757b77af4bbb9cd0e994db186ce2c4999ea4b4c2e4b54b7156c967d6b2fb66d16a56e1e4b226873472d9769784a49ae9a9ca3)⟩,
⟨8809371,9058775,128,(expandCertificate 128 7 12 483 0xb0e244096e1d80733a2d4871a2d68b1dfc140be4c4a722aaf9d31e2f53354ba814cfd795268c996d644f88fe13fa6febaf7b462ca8b2e4b99f328558735c44a235f428d3a942973df508f2664574a5fb27749dbd5d2a82f5d320c7a31e0cda489e4872bd63e96526499a7da459c7e84b)⟩,
⟨9058776,9312927,128,(expandCertificate 128 7 12 505 0x64e2149872d63388e56368d016257a964a27609a3734f1c467089ac88324f2f72be1a574fa23f6cecc25950571d6ed00357d18c49768a03c82d95225ef622290f93b74ec1a407305a3b7509d436b110b14eb9f2e6c710a942e21bc88f23296ee433e12d55c143190800889c9c7eaa0aa)⟩,
⟨9312928,9571602,128,(expandCertificate 128 7 12 513 0x6ace2b16ace3b392cdd1e76fa0b438e21396d1a1c78725bc06e897297aea235610a3358e9184370a5fa966b10a262ae12274b578c6afcd3988e5e416d09bae7d0c02a7f1204580890b582f033d86d9a3756fd59747051c278e1ac36ae50885c21fba80e9bbb46761ac70f5cbe5e9953f)⟩,
⟨9571603,9834043,128,(expandCertificate 128 7 12 524 0x56e9f42650d93b56d5f9e20b5cad80b561e52f8faa74a98363e79a283f08f9e48780ba7ee18af82bdb3c6c5d73072c173e5cd1ba3550151a3e69c1e7a79f397ec55ba68eda3756b542e58f563e3efcfc03e01b2a7695bb47ad1f1e7ebd6b064ad9ba66ecc3c1ef8c243059a2872a1538)⟩,
⟨9834044,10098851,128,(expandCertificate 128 7 12 508 0x7b2eb4bb116354b5528c500658c8635d8d994fe9c2632554088cebceb2ea0c68b4e8542f2a8cf9156456916693d92f6747a91d0ccab46ba69e9a5529535c547121c55a15a858369e041993e3bba8ee6caaeedc509d44cbc934a4c69152255750d53694fe5ce7cda0b63f255488d426c4)⟩,
⟨10098852,10368125,128,(expandCertificate 128 7 12 528 0x7b25dc338ea3ce8f112a890f12ae92b9f289aa21c76cd432f8b05d4b7535e422cfa3c34a3e40f931663982fddc0851a13666e9f4989362bd59056327f09743927883e78e1d2d5f1a0c77b21bca84d5bbf86d5bc04a017ad7ce63b990e5dc14b092c336f5fb380e94ad711dc2d52d94be)⟩,
⟨10368126,10639979,128,(expandCertificate 128 7 12 524 0xa5429c76b2ea008322b48af20dd29f4e816a35255588aa5d69761aba7d3a9cf9142abbaeed246932e6c3791e7549f5680e8b22013952633ea93aabe7f421d198b9bb074e24459ad9eb692da830a319dcc46baac3471253f973e2d02325f30995232180f67caa0ea8cb86ba9c592b9e3b)⟩,
⟨10639980,13842230,128,0x28a29129d29128a29829e2a228028c2802a329f2a428a29c28028728e28d2a128429729d2a228427e28929b29f28526f2832822912902992902832a22862a629a29729f28a29528e2a029828d2722a22932a529d28727f28929f296279297a27a26a2525c24e26126625d26825d24e25525e24625f25821626425623d25725026125025425022825225d25e26225f26323a26523a25826025824724d26124a25b25124e25e26325f26421e25424f24b24824925225825a238262255263255265⟩,
⟨13842231,14155610,128,(expandCertificate 128 7 12 606 0x9131b4d00b61ad5ef1d454f1a54796b57c84ee20354ec090d8b2a0b48ed9ec466e94409301f15871669f3d1d42e72b86497f09fcc3cf1b2f8ebd68d48ce49698e1d8963158b9630133579254c124d89428a9e43d26ca537571208f40c5d477521d49865de97765c8398ae63396f09643)⟩,
⟨14155611,14475810,128,(expandCertificate 128 7 12 620 0x6d09b2c50dd4357f1553854e60b944f973a68392a618d9bc06e45e2d6ab5ec2730d9455eed7a77e5e03482f0c376cf563e88719b858e583f76e87aa0909e4302a1f2b6eacb367e71cbb48ce19c6a418bd62c0c8e40dd941410d7395c713a94001535169602556c5bb156ed5a570b5c9c)⟩,
⟨14475811,14797036,128,(expandCertificate 128 7 12 607 0x951e5b1a745bd24cc6bb1b73a8315eaa1aa995264aa32a1d6a52dbb90141c31a8b2b515f21dc69736143a14d7d55afa8c9a4ea64a8b2e6cb8ab2b9e73451d28f0a7cc694da449521f3ba300ec6613eac7989d82285298519d4a4257b51ea5610634c64fa04da2fa93e80fa53e9685ab9)⟩,
⟨14797037,15123378,128,(expandCertificate 128 7 12 630 0x812209e8725b4c72f9c8788fe2ad8eb642c6f066427b0d8b274c82457f19fc700da04980ba0bc4cf5c2f88fa2b78ebe43f9275abb4d05cc2730c9c42b1db315aadfb832a60298239dbc886e43958d453f3304cba63118c878ddea77291ab4807619d8e75b3874b1dbd64bdbc0470ca1a)⟩,
⟨15123379,15454498,128,(expandCertificate 128 7 12 633 0x690924a49310b175348508ec643d92d53225efa53e96ce1389cfe839790002b4ce9eca4d3194f4cedf348cd1bc38ed1fc48115aa5989582c82f5d46851d7494d022ce4cbde376c7d5418cca43892e954399113457eee02d35186c88325ccc84f623674655c07666334926d427590dec4)⟩,
⟨15454499,15788983,128,(expandCertificate 128 7 12 617 0xcc0252dbd0ea43b18ec64c1960519f727c3ab2574dc35b12a917f360b54edd87351cca8586162a38eee4bb96f66a356fc5654195bb12f0cbcb1ea5da91e0e09d32ac49f5ee58a166f3787521c68adeb5ac56a2d58b722cea27e65e8f829505189ebeb4fa6c27b2ead7bb5ef424f030c0)⟩,
⟨15788984,16127172,128,(expandCertificate 128 7 12 659 0x22b9f2e7eba0ae72b9a985461b2f76dd62460f983f7905e4260e18b412e42ba56d5eb556ee10832a5c0f66c1caa74b05987689ab22645b3700b49ae7ae5f3326d183b60618bc52d52b670f46a34c75d1d5a75d9d6675a2056c1eb75ec51386ce4a2c28a4daa3e713ae60d5c2672d9d2b)⟩,
⟨16127173,20807498,128,(expandCertificate 128 11 12 656 0x9c1342c07d1061f43c86e0e81a84207610a1c43787f10c20043880088204368820f81c8250730fa184340850c41ac3f0870c4198400660ee1ec4087b0c4198410560e21f04206f0f01d44306c0d41903c8640e6158240820e820c3a0700a42142904d0fa164358780d61a03a86e0de1a44087a1041c84187310a1ec3679af33e601002308208c2103a08808c2300103e0ec0a83807e0bc1583c05010414042050110140450500cc0a03406c00020030)⟩,
⟨20807499,21197862,128,(expandCertificate 128 7 12 723 0x8adc41c487241f92fa53e6b1142f84bd43f5acddc57718dc06cd0f4a64b12276ee971f8c7dc3592ee02b270d7c482f5a2d611613e1f248a00901aae88710c17871e9c4e51f3a46915a9650d93080c15a95b156a982911b584f51b100961bf670234068dd44176257c25ec9e8f6b0df44)⟩,
⟨21197863,21589713,128,(expandCertificate 128 6 12 739 0x6e16e7951a73ef3f2bd64d9a7d1be8a91991dfb83ce3fc06576e9ed119caae5ee5f378d187992ad73b7065177b75c04ce1be6ba67076cf2f186a38ad8b78b86b95fa5eec7bd83ae9cb4ddd7f070cb6aed98f68f1022ce2938d39bfa0938480a7)⟩,
⟨21589714,21986565,128,(expandCertificate 128 7 12 729 0x990e6c39cddcad9eb68c73310cc08a8e14b853214d8c99ad074b97b88ee241e16fa53e97162269d05fb18069b394f213c36728ace8b3c9c460e95b556b23c0784a5a386a56c5231a2362eed74762dd74c38aa033750d42100c23b092c25307a84e3410e5db97d021c64485bc9893111b)⟩,
⟨21986566,22387620,128,(expandCertificate 128 7 12 734 0xa12e0c345124bb60e5a4d3d15e4e95412d26919a47971d5a6692262687262419a9a8808b29ba6532e3267c3644d93400a362f653d7e8d3c698266c831021404efa1ba88e12c14add6308d363234ac24235e8d2a3810e5236c8e623828d9c666d5d484a8dda38529c4b86f62404ac62c1)⟩,
⟨22387621,22790472,128,(expandCertificate 128 7 12 734 0xaf42c4b751a6b34e014d45ae16d69d5e5589f698c9821e5cd5afea3f8d0ebc4b281f507d299209279ac54359abd844e74c9eda1bb8845fc8a936c4970fa2ce534264283463528f523d64b2a6ac7b2e7409f02840a316b0253194c79505f37873a5c889419d13cc513580f66b28cbe72f)⟩,
⟨22790473,23199082,128,(expandCertificate 128 7 12 741 0x9e998cb8a9a45462768d763698c47d0693c573a53d2942abab3463497349cd372d67359f549d7a0d60be8e88f3878d294ca7361463b0eab88b3a2b854fe51755025b47549d009b24b3b9ee6845872a8ac48f29bcaa463bd7e5594e933d550654592c949e5a76afa63e9af9dc776627c8)⟩,
⟨23199083,23611256,128,(expandCertificate 128 7 12 748 0x9f5e85881660318b265c3a6d20b8a8e2b38b13eccf85116b88f4a4337ae674b93524d5935e4d892e5fb3a0ce1aba4d69bc650ab4d6f39b9096da64f22ae2d28d4e04a815c93d9cee3c4912e7ab85329295aade45411974e86ddacf6b1dfd27f4e62b6725b423c0271d38e281d54e63cc)⟩,
⟨23611257,24027362,128,(expandCertificate 128 7 12 742 0xc11a652c5720ddc755656c97b338a6dcadf7562d47b71ee479316745ab2eb53bf53000af02c5bcc9df5e7709dd53d823c9a78e9e4975edd7b962eb298c9fc18acb041c47a8a37969e5ba576bd4b179e3d9d82ce3632e4c38956256b51e7ccb932243bd6302da94a52da0b614d856a15b)⟩,
⟨24027363,24446581,128,(expandCertificate 128 7 12 770 0x9ab62ad8cb69ca7e5e397830e0a27134f50914a43a8515b4694f97b1491d2409a8a8c136f0dc9372a2c28c89ca268d5d4c753e3b57cd403d7f0e03393125c57669e20551d52062f9bba7125eca7b019418cd08bb6c0a402950e59a58b603d751564658e0cc784c54484b29db54235a2a)⟩,
⟨24446582,24870470,128,(expandCertificate 128 7 12 775 0x91421b3934a4d39551db3970a22c9ab22ac78b2047a322099aadd843612d84c7ab4dc43714dd28f4e3ad90ec1c094f18879ae2738a025cc78b21b8c5f29d4b5f317cd8139dcf77497c34cb9e2e8f1242e4cfa50098c2730a2fdea144854b6591c0b18928ccc6939a2b8c84ca53ee23b8)⟩,
⟨24870471,39065311,128,(expandCertificate 128 11 12 774 0x12c2b4540a41441883689516c2bc5d0a0135ca43206d0ec1d03087d0c21f83b87f0f0194388800e2204388830de214378620f419c3d8670e41b83205c0d41d83e8690fc1a43a05f1061dc2d05f0c01e83187c0bc16c2e87fe51c9f93725066160198590800c41a04d0a60c42a04e09010c2484f0ae000228500941442585208c0fc1483c09a0f02383506e15c1b84409e1101b8400a00c828836052114298410a81302a84d0ae1081d04e05e0cc2403e)⟩,
⟨39065312,39603979,128,(expandCertificate 128 7 12 876 0x56a82ba2ad32964e25b864f2abc88d6b85b505d0b9b417515cf5bc9010a3547f55fd67f5e7c38e7c8cc27112b390e69b982e6a39aae5e4558fa52d70ea1107b421d186c5ab65f5a24814a67328a010cb8cf283ca2f1f34730aac28ed03437ef5d38913954f92a6050674e5d496ba635)⟩,
⟨39603980,40145725,128,(expandCertificate 128 7 12 872 0xb0fa4549086d5f9b808b09cc0c2ababdc478961c4ca966a5a94f1d37c36f15bc8c1c537535d5d7b7a5b2777ec607692d63332635556da936b8b544a5712fd163618c1856674b907aa1e9f71cde72b6860aef5e25b0ea03bb6ee254893ae4ebb3af5588fb03b48fe93f8b0a9d08368049)⟩,
⟨40145726,40690490,128,(expandCertificate 128 7 12 884 0xb0c2330b2e2594b93df8776f69d688e6a5863466d99d695ac6b2de28aaa2443800a4bab2da8bf7134c4e66d1ed5955a5d796ba12e8cb9cdaa971cd09925f527c6e6bc9d02b40aef2c18b2a2e4a88bdfc174c68c69132955a5588d88b662db8b1d3b8a63800596fa050ab46b51aee6cc4)⟩,
⟨40690491,41241958,128,(expandCertificate 128 7 12 902 0x54e1b23628e6b98921e238b2683ea2fa9a0aafe320828041e8eb214d8539ec33aea43a371248a6481aa33ac1c1a7cda6c79e028174f221b75c7a23d668559a8d2e34d1d4a39776fa0be5efe4c394d614048aa62a9eaa84632a9e96365961632e8cca51054267d3224f510a2c27e79133)⟩,
⟨41241959,41793017,128,(expandCertificate 128 7 12 902 0x9c59c3f4b55e96571a83b935e4cb876a1bba47a0cd573a21eaa52294ac66bd02ab545196a9d2a6caa6c39d5571e695da39a079da7912daa4931aacd953ab4fae7963186c5624674623a6691ec083214b69b267ca8c9213ba0ca9206082aa07d32445013e4c19410b234d493424d55347)⟩,
⟨41793018,42348043,128,(expandCertificate 128 7 12 886 0xc2e5ab67f1f1d6d6da466d8e774a56d9ae8cadace1aba6ae2abaaaebab5d3e37f04064cee7453ad9625dd32f54bd74b628c57dee6c766367afa3230b7a72eab876ebe818af48befa3becefa764b3275c9b59433649770e6c2ae867a1a31df9960a306b81adab952be1cf8b452bb3b5ce)⟩,
⟨42348044,42908585,128,(expandCertificate 128 7 12 894 0xb3aacebc9b256dbd773323d133c0ad02fe3d312bc6d71b640db02e6597991de476b0d133a7152c7a905b61bec60615b2c1cd5dbdcce9f461bc9b5e2dd22d4800fb065b6faae753a2969a5b30beb97b13ec6f6717c97f2da8732345d35365b8d15ae16b89ad58eace654949269c1af031)⟩,
⟨42908586,43470871,128,(expandCertificate 128 8 12 879 0x80542d6e8173706c846c86585d7d78745d6f3640798060687b836b853a697c777d66621b4e6a757180716c6a6f7a817a84722e6d0059567f566b56807074568469757a5d4e6772677c607d606a627f30806373255c79747a5c704e316b7c587d5868587f6f69775a78485773795e57747b6657757c0b7e2671456377405b6145)⟩,
⟨43470872,44038344,128,(expandCertificate 128 7 12 904 0xd3ca9f3a6fb5dac6faece9183660c85a861a0d2068cb7336acd2e04480aeb57ad8e046a3c68c62f630cc939add3c5661c1d97f6dfdd3795500fa768afaaa56a568ee2b1baf71bc32fa6a792992aa16665d9776dd98bb1499f9e7de9f526d8c77e845b9aee5259b924acb173458d85142)⟩,
⟨44038345,44610554,128,(expandCertificate 128 7 12 921 0xbb8a6cf3c764e5bd996e7bfb7041c3051518132cccc55b1dd8003310a97aae09f85d4d7482dd7a18a3d3b996ee6bba1ec3acfaf5ac0bb0ae990964ac76f2aea576c4bb2e26d0275ad2e82ba7626d95b47a8e6ac4bb01e587966f52bf4b048c302539c8e61b96d365db0f728dd8d3abe0)⟩,
⟨44610555,50823144,128,(expandCertificate 128 11 12 933 0x118224340840d023c410960ca1dc3a8721341c84907d11a25c4d89711a1c84e86c1282604a077106243458470a41582e84706a0d02f8570c20c41c00909c0bc0f85103e1681905b094174140400ac17c2306108c1002b86404c14c2782707e1542c8450721381c8000ba0c01e0560c41581e04109615c1e03d0861282605809a1642685a0661182485d0881801985109c0c02b0300ae0e01b8520b014c2c8540b40fc2e05509e1302504d03a07c20843)⟩,
⟨50823145,51437158,128,(expandCertificate 128 7 12 1000 0x334653c8d7e3608d8ac63b0f2cc87cf6156ab5ed169f4eeb2c04919287663c1475185aa56ebdc5b7605f818a02ba6a66a9b0a585060fad3e8932a4cbf5f0cc78aead226adec7951e2d3601863f82a6349a2c534e9755700b216144b512e44bd1174a5c79f577d426d186e6aaf9cf64da)⟩,
⟨51437159,52054715,128,(expandCertificate 128 7 12 1005 0xc51723eccfa1dc3f76b36a336253a57ac6081867e39f92036b4bda26a156e98635ef46a7470d8c519e9d756a6c78b71926aafdadead827619d92750551154c54f2d146f00db9bd56fd5c7223399ee6524a166a4e01465a48786abaace84349afa453b752e5490f9e50c119e348088a47)⟩,
⟨52054716,52678548,128,(expandCertificate 128 7 12 1023 0xac52bd0b0ea1c20d2225379526559b2a756015e35a70ba82ea2ae943a8ca14cab124cdad3ab9794482359740ac64ef1ed37b513d5555a65787221a99aa5049890a7ca8aa68a9a52d1296ee2aa9aca5da9453154d8f3a42444fe4d0554654054e60d696f612678e9a0598fa6be4eb27c8)⟩,
⟨52678549,53307721,128,(expandCertificate 128 7 12 1028 0xb94a0ca76f9697a14d5545555556555d54da36a45d5b01a4e553d52818929aea8baabcacbacbdb8a19517ca0cc88d24ca47f4c0558159159a16a84354dc34b2f128c404ce92b82ae9cea8aeb4faf3ecb392cdc467b4252b60fdb529871cd39b526d860adcc79d1dca0612182b04a2328)⟩,
⟨53307722,53942817,128,(expandCertificate 128 7 12 1027 0xb0ee160b38ad4f8590c503152dc540f6e3d9b5a6bd535efc6a7470d1c51b1d8c961a46696a73d68f12be4b2e7dc9f767beab79952ad86b62ad8e83eaefa1c7b132cd31f368905c41fcebf53054c709fd52a9e94f97615da749d95b5d760de83860d1823ea43711274aae02c2976a6dc5)⟩,
⟨53942818,118119350,128,(expandCertificate 128 11 12 1014 0x1d0374788c71e43906b0d41ea3506d8e51d23507b8d41c42b47c8ee1f637c7e8efc8790b20e40c7f8f84409410a1f44e8951242444988b0f625c3d89811e1d43d87c10c2644309a0ee2344009c128210438891141fc4b08112e2084c0760f420c4588e1322384d08f1361f83c0850f225046090c7b8f31d86e0821781782a0aa18c290720a41d03483209c0c8358650ba1643606608c0003785a0e01683083a0e41a0398500bc1a41001c0b01202786c)⟩,
⟨118119351,119063884,128,(expandCertificate 128 7 12 1173 0xc50b259cab732d233905b817005da97aa4998d90508d863e2af8e3e4b0644bbb496da5b94aed35efe155bf2e7d6c49734c93621c07b368d97a9dc5a716cc14957a5096b7dae13b96a8b613eb8808d1dbcb546dc96ce6f2bbf0f1ab8d4e3bd9c4d8d8624e0d9672d35b0ce28de4d7c2a8)⟩,
⟨119063885,120014339,128,(expandCertificate 128 7 12 1188 0x8b2e35ba37125f1ece3b3a6b1f9daa74fce904eb93b0d2043b30ddb4b686fc43f4a5855a7665364766af84409189f6093f2574a10a040935a2d4a40892ea4caaee2bbad0634dae5ac1bb938d42000643692a96527ef25537551d439758d440b6a02634b45ab171c59660592c9a4e52b3)⟩,
⟨120014340,120970288,128,(expandCertificate 128 7 12 1182 0xd0db4df31190e1430ae62b9580bf93924cebb964ce555de5879a2f699412a43ab220d0976b002996f137c773237cb12695cf774377b49cdeaf4ec3b9d027e08f863d4b554064b692868752e44cba928d66b16f387f36957bee0ea7a6f31d9cb68ecfa96eaa793712a75ed17ae6179827)⟩,
⟨120970289,121925802,128,(expandCertificate 128 7 12 1174 0x4b3663cdb4725fbbd6ef7691da3cdcf32e9ad6b86aaf0ca4ee5b39ece953aed848e4a30156fcfc177481d521ff3c3d6d56d8776d717131deb61b7c1a9a381b957f8e0b9aaeb9aaf5d599fb67c57525d6287ba1ef75c2b46bdc7472af934db7484d4281975c2d94f6dc7952c66b177702)⟩,
⟨121925803,122884027,128,(expandCertificate 128 7 12 1188 0xbb4e801cc8e5c8bd233d48b3f4da8d5755bd6cf629daa691756c26e69b7614a84db16956b596b65b31edc712a3a42a72294d627e04345cd2d2d1ac1d6d36596ad13637f36bb7011e5654d9a854c19f0e8877126b490b14e48b28dec6c521f812661f8a7ede0d98669fb87e09f6d2aae3)⟩,
⟨122884028,123848420,128,(expandCertificate 128 8 12 1172 0x857a863c527b52595b501773171d577f5780573d4c826b836b846b8557455c63307530546c767c144a5a4a777e382e70827083788479857986656271623f377b6849587c5872587d76312a8177825984596c63006967645c7a6d715c7b5c4752536e7d617f6181768662507750686b5d5a785a2c732c6c7a487b487c3b714e81)⟩,
⟨123848421,224264269,128,(expandCertificate 128 11 12 1191 0xb33662cbd96b2b652c986207c1782e0590c018c2986b0a61b00006d0ce1b83a0190ec154340550f01903c86f07c154050710c217c3487309c1942b8660820c0310300b016c358740ba1d42e8760ba1dc2e82d09e0c82a0320bc180208680e01a0028320e61582c8320021842604d0e81343b83203e0b42386e08e14c2d06f0a01c0280710a015c340720a00c830032084178348760a20542e045086138358660d8150368540dc114218590de17c2b04f)⟩,
⟨224264270,252878934,128,(expandCertificate 128 11 12 1313 0xde1102005300016c3801a0a01303906c08c1b4300540e8150230310ca0103b04d0f01343d0310261143305c0ce1b83406f0d218c1e05d0a21c0288710a20c42c85600a1d0290640da0b02d0780240fc2182c0b61942983706c078370660de19c1c8570a81403886a08e1603902c0720b03a83a036188140350880d41e83b0be0ec1405109c1b82705a0281483304b0ce1c03004b0d01c83487408a1d8228400900b81f02e0d80b83682e0c21702c520)⟩,
⟨252878935,254269706,128,(expandCertificate 128 7 12 1319 0xad371cd954f27707ef700caaf7e88b51f2bb36ecdfcc478d5e570a6b830fb60efb3c61f3260c383b65ee7284c4f9902f653fc34d011c8744a79a9d7bf9d6209a12dd86b2b6d9c177095c408f37c8ede68e2ef9e9cadfbbb597962a85ae409237e4ae9eae81a87821f0bbc6ee2b0aecab)⟩,
⟨254269707,255660702,128,(expandCertificate 128 8 12 1315 0x16d300d6267302f35523b6e006963424f58757e757f755876276c27646b6d59785965595006460067537b5f6e4e6f547d4e7f548054832f4b0370493f773f4561782d432d796a4357226b7b447c44644c7f4c82206e582f755c765c775d59555f567a72605063507c507d737e506d2f5361536b1e2c5474544a64756f763077)⟩,
⟨255660703,257057828,128,(expandCertificate 128 7 12 1330 0xe152f2367af283e8ff36397b338def3fdc9bf26364c15adc48fbf4f0b9c6e57736357285cf5955f29ee57bd5efa7b15cd2c79ea1208a98aae17e1e0264ba5003aeadbf0dda406972ed1694ebed698af3bcfb90a0b3c2cf16860074d3924c1a552fcc6cf2547d936265c2e2de68b9ee56)⟩,
⟨257057829,258457753,128,(expandCertificate 128 8 12 1314 0x675f681d5c8c846c7990616473751c514f704f7e7a517b768540867f6d805d77888189516a788d7145834565634d5840477947401e467e856b73067b7f887f8a802b818c6c90704e7746826083607860646d5946321f5f6e856a796a297e8a2c8d7f725c7a5c7b5c5a33368200777c70675e7d4a48876288628b624a6979363a)⟩,
⟨258457754,259863552,128,(expandCertificate 128 8 12 1326 0x4e7370743e3f5d803e60652f6a8279507a507b876b882d54578c57787c5057507e546c547f3f533f3e638059735981596770613f755a877988698a698b7a0f2633553e6a77513e7f6e5c6f345f803e5258825884588558865874600c79487b004a677c677e767f770861294d4f40846e854d8a4d591a5a3474346c7b75015b70)⟩,
⟨259863553,261274966,128,(expandCertificate 128 8 12 1335 0x84346c798642737a887b744a8a365c7c5c4a3c7d767e3c52295f4f814b69773648836f846142585a796a7a6b7b5b6273565468367e6559765936814e824e5736837786024478716072606979447a00555f67737d6a7f7561514676462e842e882e5d77045a582e705b6379717a727b5e7c4f7d69157480748159825683568656)⟩,
⟨261274967,262687989,128,(expandCertificate 128 8 12 1325 0x8f71904b736d3769927d6a7e6a8b6365707f706583786372986574798580758d7a8e2b9076386b415d9289934d6e23828a948b96044b7d4b71734d1b7784588558079086796f51749187924b72702c899460987c81624d282536257d838d658e847f855a0091869286931d7187715f6c7a6c3c4c8a817b547c4c39726f6d8d19)⟩,
⟨262687990,264104373,128,(expandCertificate 128 8 12 1346 0x38777c847185685c7e5c6988698b72476a6d5a4702437f7a386e824883677548766f857c862d877d887d894377405f366c596063574078724f7f4f816d827a6a54845486658858756e767d557e497049675e0036715b7f788078216c826c7206857a5d534b5f63606a7d766e5961776f4d704c7f4c814c824c6778854c41285c)⟩,
⟨264104374,265523163,128,(expandCertificate 128 8 12 1344 0x8e6c8f6c906c965e128668545d0d796366744b8a827583751b8c4b7f1a8f8590859385806000155f8609876e6b5588555a1f8a8153798c82616f906874847e6462697539507a76862e5c638844714472778c788d788f814d6e394473792a856c677f5f596f8086593a568856686d46768b307b3070617c811f834c5a654e5730)⟩,
⟨265523164,266951165,128,(expandCertificate 128 8 12 1342 0x935b785b968b988c998c9c5ba05b426f428e4d7c888f7983813f7a90598582928a934d964d972f99549d59768b7659878c7f7b0a6c7759698e008f78735c90676e89916792679367968098809980658a656765815339328250794c62875c757154263291769388948899892f27728a39808480858b6c5a6d69748e878f605e6e)⟩,
⟨266951166,268381988,128,(expandCertificate 128 8 12 1345 0x8766960c992a9a579b8d8834518e9e489f57a18f6a90544851618a6151956b79779677975499549a849b546d7d9e8d7a51888e00785e9080915e7f5e935e8575518b866299625f8c9b8c9c6e9e3b5f3b518d5184668e7969659189934194417e7a967a977a997a9a809c8b9d456f457f8c7f8146677874586887685883708f58)⟩,
⟨268381989,269816889,128,(expandCertificate 128 8 12 1328 0xac836fa2ad00728e31999619afa57d8f7d94b1a7b295b3a9b495b5aab9904aaba0ac98ad917aa2ae8247a370787f3db0a6b179b279b48996796ba89ea986aa4b8e979474557c8fa08f8c9ba19ca2afa3b0a4b16eb26e5fa665807e8765a865929e938a6896ad9f682f81a08185af8581a1b085b1a2b4859ba39c38768b82a582)⟩,
⟨269816890,271258590,128,(expandCertificate 128 8 12 1368 0x7c7089845b7652688a687d5873588c5874867458616c4d2b8f39913747879287807894714d886f796f408351497b848a537c538b8540498d768e868f8690537e6a925393705166646b6453734d5f88814d82326057838a6e8b6e6c846c148e858f857b10686f720b7d0b440b42887f0080898170738a638c836a4a8d4a914479)⟩,
⟨271258591,272703360,128,(expandCertificate 128 8 12 1324 0xa4c5b1c6bac7b1679291bdab7683b2acbe83a6ad66b6938d85b7a7a2c0b8b3afc2afc4af9b8385b9859d96bab4b0a9a3aab1a18886be948886a400b28fc079a5b7c2b7c6b8a6ae4198b3b989baa8a29abdb48c9f47a0be8199b590a9b195c069c49b9db69d92b2b782aba4649eac6b96a5bab3ae5897a69715afb48ea79ca8c1)⟩,
⟨272703361,274148755,128,(expandCertificate 128 8 12 1361 0x635672a189a23aa455a59aa76ca88a8455967f97556d9c98918e9d8e9e00805b5599a15ba386647da57da78f6487649a4879486648709570779c967097564a7e984b4a5b4aa284a454a599758e75859285753b8b366a448c8f809b7686725f7a9f969097887ba18da298a47b7d3889825f990b49926b799a518454738b77949f)⟩,
⟨274148756,275598942,128,(expandCertificate 128 8 12 1404 0x533a496e71581c3a5c46697b697c694d724d73613c7d04464f7f3c8075465e2b762b771f6d673c5979620d687a2b55717c526e357d735674803a272b5175434b43766f773f786679225d0c36677c0064717d687e68366236732b74545936455f5a2b6905786f795515494e60635640236d2346614a675c725c73387438686458)⟩,
⟨275598943,277051234,128,(expandCertificate 128 8 12 1398 0x7b6a746a4c3b8a335a705a3b7d4f6d776d7163727f844d586e854d796486647a808769880f8a816082603d7b3d1d537c6f74657d146c8446507f6a59415271558855896d728029527a465e75665629382983293667847d36516474877f885f4b4e36605b00578157827a6865425c6d5c755c42406e7c867d877d887e766b617f)⟩,
⟨277051235,278503568,128,(expandCertificate 128 8 12 1399 0x2e797e3a866d674c71195a5462652e55895576698a7b80848f5f923a6b7c226e1f7d77001f877944736f5c8868896470838c7a8f6d71338033677b7285567c4257527d6174777e78884289626e798a798f0b51425e7325636f7a666c5f428142707b6a876a3a766d1c891c8d823a5564773a78748322793a843a2a48856e6b80)⟩,
⟨278503569,279965109,128,(expandCertificate 128 8 12 1385 0x88a082a12aa396a457a87e8157937f8d908d720098949a865768798e9d959e8f8b52a037a13ca450a8504e4d2d976c757a7010986d99474d8d9b739c739e737d73a073a195a295a395697b916d8a8f7e28929759605f988399839a809b6a9f94a094a16a906a889564492a3982968265577a8a5a925a789857868b9b7d9f93a1)⟩,
⟨279965110,281432333,128,(expandCertificate 128 7 12 1434 0x9fd27f6bbdeea3d436bf8d7ef67dda68fe6c68e33c95578bce4f39bcc99fa3ced87bdca55acbcf533ebcbfadfedcb898dd693b34ea7c1a7169ce25789d62778801ce4d10a04fd53f0b6d7636b6dcda3b6ab965dfe1678d9e5679c9e927bb6f54aedabd9d660656f243272a66d99b9953)⟩,
⟨281432334,282898267,128,(expandCertificate 128 8 12 1392 0x9883aca151683b4386498a918aa238929a5a9ba69ba7718d81699d7744ab559587899f96a07ea1788898884a7c64a299a334a573a6738c7b929b939c009d758f949e7d9f7da095a1406a9790982440a48e6e99a6896e6f5a2c3b9c939d937e8c7e5d7f94a0457282725f778d8098a45da783a88386996d717b8e679b679c910c)⟩,
⟨282898268,384129766,128,(expandCertificate 128 11 12 1356 0x2903ac9b12622c4c4888f21f24649613d2584f86c1321f243c7c93f22e500968f625c5048b91b9f33e27bcf61423405d0c11903485d8d31581f0450ad1941c04b89313830c4e09314e3145e8b61142dc4789119c2445f0911a02e0688b217e3185f8aa15031c6005411e2e4608a511432c450ae1142f0510871880005a8cd13e33c4f8d0162348588ab16c2cc5b88c15a2f8520af18e2bc640871703005c055196104590a11742845d8c20d230c670c4)⟩,
⟨384129767,385847332,128,(expandCertificate 128 7 12 1568 0xae666bceb8bc62f4da6b681b205180db42d26f066e9dbe76327c252ad3c9dc6776dde551335d6b19aa53c4012d74b0f743df0d5beb524e37e4dfa5fc6fbc3771128b450eb23aca6959a5182e6dcf860ce838b42a05615f4acfd5cabc8b563a689ccf6b035c0d992301439b767636de1e)⟩,
⟨385847333,387571785,128,(expandCertificate 128 8 12 1571 0x79557a007d05836d603668365a6e5a6f3f703f564c5e6a09437243736175627762666b786b795b7b3b7d6c7f6c2f3f50632b6d2b512b4d4a6f2b702b176928304e59722b756a766a772d7a2d522d4f6b404266616736252745275f27486f487108023c72697369746975497b0d0f3c30224c500f142b0d556d44615d6f5e702b)⟩,
⟨387571786,389299869,128,(expandCertificate 128 8 12 1574 0x4b5e815e216f845f14714c66145357541476637764676c036d79347b5d7d347e34684f5a4f5b07336f307133725c6549743075305f551722176b7a6c7c56676d6756806e826444424d421b4a6857536f12715433114e11765a776a785b79487b487d487f48826b58484c5c5e50670043634f38466f6870607261736974465152)⟩,
⟨389299870,391031191,128,(expandCertificate 128 8 12 1582 0x7b3e5a3e7d2b4f6284735f742f5669576a636b646c3260793a326d66615d5058005970595552011b5b1b7438374e37687769376a4b16796b7a6c630d4c477b6d7d475660666f37703b390672067409754976497749786762685b6979697a4255427b6b7c6b7d6c39525042636d63426453456f652f3271326032743237407621)⟩,
⟨391031192,392768166,128,(expandCertificate 128 8 12 1575 0x8b636a816a6e8e3c656f785d793c6c717a5e7b826d727c7352557d17535a663c5c88508a508c508d5076505f800f3a603a484d79676a6f64706b837b68617351897e8c7f8d005d4475445e80768176272e57774425494e27798347847a6f7b5c7c877c8a5a8c5f5c5a6760727e737f1947526d4f3a748074657547625b453677)⟩,
⟨392768167,394506088,128,(expandCertificate 128 8 12 1589 0x81765b398239644d8677884d1c59571f3b793b7b1c4267525c7e5c425d4246704660758269836984768576865e44582f78726a346b3447646c657b2f6d2f4f566e2f4b2f504a834a8567297570344c767168195c4878604e3c3e627a737b3c6a3c7d635f517f438164823c6d653e3c6e0e005b2e76706771780a535979547c72)⟩,
⟨394506089,396251614,128,(expandCertificate 128 8 12 1585 0x664a904a925773577b57676d54845485544a745e542a7586498769527e52496e7f89496f808b6079818f8191443861703b7a587177166272857b0f4b86658765555f89748a7e8b5b8d67915b56385d8134686e696f835e474e84004571457b607c8834617289728b2e5c2e507d5373537f6c64628045817882636658833d6738)⟩,
⟨396251615,545265016,128,(expandCertificate 128 11 12 1578 0x1483408c1101f03a4648ef1f24148d0d02362d48e10623a418858d023e3d8900f62443d87d11483f07a0ec1c0d22683488808c1d43e0890c8154480551061543888a1240004985f12817c3287812a22c4b06c12e2304c06c13217c4206d1340743988010c1e43f08e09623c258810ac1e82b0901122442b05d05a1ec308930c2250450830c21f0198991162684603509e1a4138840ee0704708611e1a8358720cc1442d0880b41f8490890741cc49851)⟩,
⟨545265017,547318368,128,(expandCertificate 128 8 12 1733 0x85255e5b88258a55677d67558c558e5590556e516f515f717863470260727b810983266a3a3c616b698769754e8a268c263f4f66423454523757495380534978375d716f8267375e5a01865887138a1c8e5f447c6a5923687660777d64606b21657000464b1b51816c83784166847a867b877b886d890b626e626f724c737c74)⟩,
⟨547318369,549377557,128,(expandCertificate 128 8 12 1741 0x8d708f71387d173b647f59805968595c76827720655d7883785d6e3b6f3b663b498779887940608a7b7438505a625269615e7d5e7e5553637f6a805181560c3083765477736c863088578b578d570941166f5b65747c4e664a7d4a67314c758075815d825d5969334b85628662886a8a77726b733e5a5e487b0045526e686f74)⟩,
⟨549377558,551439493,128,(expandCertificate 128 8 12 1736 0x827b837c690947314b9085634b5c865c546d876d4b7e717566966697889988766b80540e7a2c4b213b438c438d214c6860838f649052555e9235160a98876157626f620048897f708058758b752c768c5a6a812c778f5b5982918359179463956373847b85231f7d8735513f883f4d3f6e7e8a1942808c196f608f6090407075)⟩,
⟨551439494,553506502,128,(expandCertificate 128 8 12 1739 0x5f947c835f5c7d9669978b988c99699a5f9b6d468d5c42468e8542046e788f786e869079914676467f722a7393739489598a958a96469a74377b83756052848d376b27663716858f194a86531a92786d885d795d6a7f6a976a9b4d684d4a646954328b82613273838d006584375e8f4e7d7791851032935796879a326b583889)⟩,
⟨553506503,555571270,128,(expandCertificate 128 8 12 1740 0x6b5c7456799b79563d9d8447517e4a7f6d8c4a5d378d945d5b34968097807b8e99819a8f4d829b4889349f83526a70347d917d9218738b843724646b7e53419841991c9a415f8e5f37268054615481880989005a3855628a718b77759475957d968c9734998d79349b506a50862f466087905763385b7a5b678189916b926b5b)⟩,
⟨555571271,557648054,128,(expandCertificate 128 8 12 1759 0x87744b7e4b7f4b1f703b5c805c4d565e5d767b5f89818a6b676c8c6c8d6c67838f39943912853d863d7872606987693946593d3b7e887f6e3d653d7a74393d89258b038f81946a7b1e507631537d857d423125716b344734546757725e7e5e7f5e348a688b688c808d808f7342165f69555d47746e82556247006f84644e6086)⟩,
⟨557648055,559724747,128,(expandCertificate 128 8 12 1747 0x3b763b7f7b00846d9c6d9d6d50948d237c807c41a341a6416358906291957481437092827d985522939a298c299f294764a16aa294a3437a5c8d5c8e7f35337b4c47655496855a7c975f6c92516e8a738b939e73a047a1477847567d5660208870618d618e89717e5b9684977a7f6799529b2d9c929d929e92a085a285475780)⟩,
⟨559724748,561806725,128,(expandCertificate 128 8 12 1737 0x70999e238681b181b3a4b5a5b79a95618d9b3e8a3e6676aa96516c936cab6c6d9f6da0ac68668f666caf87b0878b97b197b2a2b3976d6866778c7778a5619984a661a861a9614d949b95ab9552859c0fafa0928db486396e81a27a6582657ba47b8f7b6500a859aa8b905979595d8c9a41ae35b04db29417a09c8491a170969d)⟩,
⟨561806726,563895052,128,(expandCertificate 128 8 12 1748 0x7c596f799c6e708e9e9563a69fa7636c13aa9367a0aca0817dad7daf8bb17d977d524f984f74856776597199719a4b7b77594f924f9ca69d4b9e949faa9fab689568ae687f8286599659648964a1645987a28fa3317c907c78a54e369a8b08a691a780a880a99baa80ac9cae9d757900811669856995728c1d8d1d6fa26fa497)⟩,
⟨563895053,565986025,128,(expandCertificate 128 8 12 1770 0x7398730a749a74725c9c829d829e82a05ca55c5f6f5a624383571b79944f957e6366638d288e7d6c876c992f4c5b9b7b9d00a5537053648176906a9177820a4971930f6e6b956b843a4a8d988d228e857e9c30a27f6f7975374a7a078050905542699269818a8169936994558255968b972799769a8c9b8c834a848d6d776d70)⟩,
⟨565986026,568084897,128,(expandCertificate 128 8 12 1738 0xba5aa1b2a149bba9bc9aaeb3bd00c013c2b56089c489c7b6c8b637aa969e6cb79742809480b96cab52bab06552a0a6bcb2aca7be5fbf6c6fa8c1a8ad98c398c598c7b4c9765681a12f698daf4a10878ab885aa6f9a6fbaa36ca46cb0bc6f9eb1beb1bf2378b2c39dc69dc89d62b39b5d78a6adb58ea78e91aeb6a0a8789778a9)⟩,
⟨568084898,570180848,128,(expandCertificate 128 8 12 1766 0x9793ad9eae6f47465d8aaf9f997f8fa0b08bb142b6a19a8c5d2a1ea590a6908d55949ba7559591aa9c829dac92ad72ae7c835d809eaf6db06db26d8e9349a05234497d84894ea54e8a608b4ea960aa9bab858c76009d95498d7ab27a969e69922081979f634998a1599383a36e88591425a980616fae8f8984b09c8a9d8b057d)⟩,
⟨570180849,572284985,128,(expandCertificate 128 8 12 1788 0xa798a9984c758b168c7d62768d01798681648f645e775e9b826591659288719f94a07aa395a7723d963d7b89986e367e7c3d638b508c993d5f8d858e73809a009b8f8690506f9d6f9e6fa06fa46b14667594509588827696509750986a2d772d6d7a40678b118c9a5b7b8d9c8d7b8e9d3fa37f858f7c90303f86926194159559)⟩,
⟨572284986,574386756,128,(expandCertificate 128 8 12 1763 0xa07f41a7685f97b841a898bb92908a87b2bdb2aa8bc039aca2c4336fa36b936b7d81339fa588b6789ba0b878b9787e66bb78bc919566a8668566c2a1c5895c9786666d986db36d74adb46da26d66966672a3af66b0b890b9b1bb34a564bd64c09fa6645f8793b2a83d005c7010abb4ab5c95b5ad918cb6ae884a984abcb0a38d)⟩,
⟨574386757,576504542,128,(expandCertificate 128 8 12 1783 0x9bb89b7da8937a57689f6857a95761947b95ab9586a17328028a8e5baf96b1777c97b3a3b4a38fa4b5a4b6a48f989e527c997ca63a45889a885291a9619b618492396ead892da18d74af74b16eb294b46e8595002852a478a5729672a68ea76b9786986b8a80a9809980aa807d79ac799a9fae908b81b07ab287b4a09b6b9ca1)⟩,
⟨576504543,578617556,128,(expandCertificate 128 8 12 1806 0x6f6182221c929c7b8393547c9e629f948b95a1627062a362546c8c9685978d7d347e8e63776d719871888f4090402732279c2704928a1a8193a093a272a37282008b8765966597657b8c7c84985d5a859a5d9b8f67199c867e235523a2774e526c936c528a6b7f5e615880058153597962988c998d9a839b8e44637b8f9e849f)⟩,
⟨578617557,580729943,128,(expandCertificate 128 8 12 1747 0xdca7dda06ed4dec6df52ce86bb86bcc7e1c8e486d0b6bdd8acc93e868d8cd2ca9cda9c8ca2dcc568b2b8bfded3b9c057d5cdb3e19de4d6cec14a9eaad7aad8cf9ed0c71cd9bbc9a6b5bcdbb1dcb1dd63cabdcb9aa3abe0d3b791a89525acc2ac65bf98d7b896a0c0af96cfd914daa9dba5dda573d2adc3e188ca88b4bb00d5b5)⟩,
⟨580729944,582846517,128,(expandCertificate 128 8 12 1818 0x8c7d9a938d387b6e8e889e9573385c388338845f223885987531908a668b911a7663007f6b35921f779c779d938c5d9f87803d81953096303d82616489643d03797b7e306d846d6a996a8a569a659c6567923d7462757f948c8653967087687c809754984f584f884b6b69995a7d909a719d839f728a5f5c925c277993069460)⟩,
⟨582846518,584964110,128,(expandCertificate 128 8 12 1803 0x987da156698b8e885f7882a8af9eb152b25cb55c997e5f73a57383898f738a957a9f845c5f68a6ae858d16229b524c6b9cb192b392b6426b9da2428194a3767964a4aaa5ab8eac8e6e997c9aad449f5d7da79590b16c8c52722aa1a87e9c7884a2006a622d93a453a55360634c47997b80b3a7a0598b5947279574698fa19076)⟩,
⟨584964111,587089370,128,(expandCertificate 128 8 12 1780 0xca87797c9c4da5bba1abd1abd2abd497af7c82988ea393b3c00f7ac67ac894be94cac3a4b0cbb0a48fb5b17dc4d0c4d1c4d2b952c5778f777969baad9e71bb7dbcb660997a55c691a2aeb2ae8bafcbc1ab6ccec3d1718368b46800924db9b5b0516dbf6d35bb98c698c898a898c9989dc0ccb6cdb69d987e3d938cbd53beae8e)⟩,
⟨587089371,589219328,128,(expandCertificate 128 8 12 1766 0xacd5e1d6e3a7e5c6d3c6ebb99ed89ea0cbdabc98adceadc7b49cb5a996c0c4ddc4dec49c52d1c5e196e596e9d4c1d5ca9637a5baa5d3d8d396c2be53bfa1a6bbdcc38d8eb78ede8eb8cce0a2e28ee6ab8da28d8ed1d4b1d600d7c0c59fdacab49fdb9fb5c1acb245a7dea7e0c2e1c2e5c2a44fbebac6ba3ca8d0a9d1a9c7d79e)⟩,
⟨589219329,591357407,128,(expandCertificate 128 8 12 1819 0x9bab5e487478a4aca5786cae6caf52597cb122b29659a7b5a7b637b88fbc8f4b58709e8690a0a94b5e71758dab8d587158948450ac71ad71afa4b0a475a5759b7d79b7a6b8717d79607f60006d805a8842a842aa9f66a096a15c7681927ba2ae767b8b7ba37b76b49966a56a7a6a85909a5c945c5e2b8d8a8682a93a6f83ab98)⟩,
⟨591357408,593495473,128,(expandCertificate 128 8 12 1865 0x6b705c5e364730781d8e1d537e6471917f79805f623b733b826a835a30658465854e4b7a697b694e882789608a278b408e278f409040576778483d8063815d71327258733a853a6d19887a747b6e648b5175518f519051684434524c5f344d694d348000816f217083795949844986497149883489498a498b49327b112b6c63)⟩,
⟨593495474,595642684,128,(expandCertificate 128 8 12 1850 0x484e990078907c859b9189558a5572928b557d763c349f5568938087a094a1958c4ea34ea74e2e43699848436e2d5b4a8e7a8f717e4a909d8443919e7f66279f928948a085a1858b86a5864e934e944e455545774b7c974e740f451f520f598d9b609d8e598f9e6065909f91a183a383526c76925984597289938a958b7e6a85)⟩,
⟨595642685,597788545,128,(expandCertificate 128 9 12 1751 0x6f305a4fc821f17ee64b3be0ccf7033e10e784b9e14e75fc02170086401c0e787b05f0b05d2f5f2f0383a5f48e463c9f6cb76411d8f376c15dadd7e32ddcea72b41fab070c3dfd117f319fecc80331dec66c3ae02c66e3ddccd54fb7a04de5d3e5cedf64b1de0c782bed747284382149c003b53efe4fbfdead62ec050aef7b3bdee174caddf2b762ac569066d421f70e)⟩,
⟨597788546,599942226,128,(expandCertificate 128 8 12 1862 0xa195a26c8f5a5d96835a915aaa477c97844759998567598c599a5942729d938d869f744e73a173a294a3238e75a495a695a975386138763889903f917d7b7e828a833f687f3e3f84775b8c5b4b7ca17ca334a5567856809462862d9566336e3300648f9779337a9853896c9a536a819c926a53a00ca1828b836593737b8c847f)⟩,
⟨599942227,602094568,128,(expandCertificate 128 8 12 1858 0x6f8aaf74b1a2b5a34496496591a585831452868c9c97878d92a86b539eab79ad9f7e88ae6bb0938ea10089993006449a2090a5558a55a77f5b527b1ea99caa9c4958ad58ae85b19e5b9f6c927c768d80738798874fa474770da59aa77d89845249a89b5275ad75ae757a9d8a3b6791679e679f974f674f596016a38ba4818582)⟩,
⟨602094569,604254632,128,(expandCertificate 128 8 12 1855 0x92aea7b0777988b1939853b2a915aab462b662b88aa29cba9458628778909da48b826aa5aea6af6f8ca76d757f917f75b3a8b492b592b6a9b792b892b992a0aa844b857b989b6d93a20086ab62ad627c99ae99af627da57da6b18189a7b362b58fb78f43906ca98b9a434d9f4d70918c4d962aa1ab76aca2ad708297799879a4)⟩,
⟨604254633,606419407,128,(expandCertificate 128 8 12 1833 0xb8bfa0d1a0d27cd3a9d6b0d77cd9b9a4ba937c4d65b486a5908e9aa6cbc1ccc1908ecdc2cec3a2b5978ad0c4d18ad23bbec6d77a9cb77f7aabc7c07ab3007c9e6ab96acaaccbaccc7ccd7cbbc1bcb49fc29fc3d1add27fd47b67c4a0c567a4675fbe5f7a876e7cc0c96eb86ecaa2ccb3cdb3ce84b9abd084d6c1999b44c38c96)⟩,
⟨606419408,608583561,128,(expandCertificate 128 8 12 1863 0x7ebb7e9db0bf979e738e982d649f8477b27764887a7292aa8c46b746a5a0b9805ea1baa185029baf9cb0a80067b193818d784437617994989fb7aab8ab838eb98e8386ba617daca5957dad54ae92afa68884767eb1a8a28c616e619cb30db4a9b533b6415a9d9193baaabbab619f806f98ac6194a4aea5538a536153a6a0487f)⟩,
⟨608583562,610750388,128,(expandCertificate 128 8 12 1821 0xe1efc0f0909dcadaafcde3c5b67f90b9cbbae4a7d4a7d5dcbcc7e7dd6c93eadeebd1ecd1ed5d90d2d7c990a4d8adc3bbd9bbb79fdad3b093db9398cabdc098e698e9c5ecc6eede04aad6aac1b9b6007fc97fabdaab9b8bc3d3dbd39be69bacc4ebc4edc4accda6ddcaced5de81b7a7dfa771c0e17ce2d6bd8ed0ad97d8979ae4)⟩,
⟨610750389,612921686,128,(expandCertificate 128 8 12 1898 0x637199949a549b959c548e2f6f2f9d5c3e969f5c6a788f7959683e72a48aa68aa76e756e7e98918b300b578c7f825e9c5e8d5e62099d6b9e767c874d9683704d5ba666736c85899043158a91787d796f9c6f4f864f949d7e9e958d567263a27fa37f8e967a6a7b87430058648f278498532b29898577919b438a929d5c9e5ca0)⟩,
⟨612921687,615099019,128,(expandCertificate 128 8 12 1866 0xaa4022bac38375bbb699c5b08c4cc71ea4b1c9becca776a8b773a5c09e7e7085aec196b4965b888a9fc39f8a70c4b9a9bac5888abb8abcc7bc8a978a88b691aa88a2a68fbd5cbe5c827f765cb1b78e5cc1a33f00c394c4946a95c795b5b9c9a563bc8980589eb678a9be9abf2854a196abc1b7c2a2b171c39cc4acb24774ad74)⟩,
⟨615099020,617279800,128,(expandCertificate 128 8 12 1858 0xa59bc4caba9b9ea2d3a2d4a2d5a2d8cbabbfbbccc53fbdcdc6ceb3c0c7b73a948d8aad8ab49533d0bea8c9c1b5d3cad564c4539064a9a0aacc7fa131cdc5bf55aebbcfbc88c76fbdc0286fa5b7b3d2b3d4b3d5b3d8c997ca97aca2bea29ec3b4c4a6afcc9badb9adb0cd5b9672cfc59fbaa7a8bfc7d14e81bc00aa82c982caae)⟩,
⟨617279801,619466822,128,(expandCertificate 128 8 12 1890 0xc29e75a6abb07ba78d69ac693d4f93b3adb4aea8a289a3b6a3b79bb8a4b9afba33a99dbf9dc29d9f568582695698956ea5a0b1aba6868eacb2acb386b4869e9922adb7ae968bbb09c1a17ca251874ea4a900aa936b9c4eb08877971d8f81abb366b490b59094acb7a0a6a0b971bc7177ada77177713676368aa87973666fa296)⟩,
⟨619466823,621654455,128,(expandCertificate 128 8 12 1878 0x6f8cb4749fc64887bc8dbdb9acbaa693b5790bcebeb186bbc0d0c0d13f799ab2c1b29a74a774c274a8b3c4b3a145ad98c7a4c874b874afb494bdcbabcd74b979d179a2998bbf30c07f82bbc16cb6aac27f8fb1826cc59bc66cc89cb7b3ca6ccc6ccebcb892a057a85f906fbabea9c0a1a49a5f85b5bbc385c500c70ac9a2cab1)⟩,
⟨621654456,623852247,128,(expandCertificate 128 8 12 1927 0x9686978683a183a283a376a576a74015775a1c48719054009d808491579257895d2a8b8166948c74a0487c95a14ca396a6327d975d7a578a54984a697f995e9a869b5e9c5e6f799d79835e43297b879e913158a093a1344794708847348c964797366c77688598644a789b8d9c8e5f65828f5f4c6d7d9e4ca0867a7e4a437493)⟩,
⟨623852248,626048562,128,(expandCertificate 128 8 12 1849 0xddc2ec738fe6de73ed9aeee700dad887aec3e1ea4ec8f3c8f4d5e2d5f5d5f6d5f8d5fb83e392d2cfc7eca9adccdda9b9a9d7cd92c19ab1c94db5e88be9f2e9f3d9f4bce0eaf5a9f8b19ea9e1bcada9d8a9d1a9e2d4b555e3ece4aae5ed81dc44cee6dd81f1d2f3e798b6dee8c8a798cbc35fe0ebd0ccbec0629ab0ecb05cc9ed)⟩,
⟨626048563,628252445,128,(expandCertificate 128 8 12 1934 0x3f659365a179a265a3658799a46595657665a6718871a971ac8f965c6d7a6d90185178517d9e7d85699f2d7b97518aa18ba27e92631f98a5606699a79966608160958d8264519a519b968e519c518f889e629f37735da05da189a289a351a4517983a85d6a98928a465b935b6f5b947d465e70774356749e747e003d87a18290)⟩,
⟨628252446,630458953,128,(expandCertificate 128 8 12 1923 0x8896b86cba3171acbcac7b742dae7159a5af928ba68b897813b17c599e17a9990a4eaab794b894a394bb768c769bab8dac46ae799565af9c4c83b08385a6b175b29db391b491b5a8b7a9b892bb9e98aa869f0038a3a099ab99658b6577ad9aae8f5c77af57949bb0574d7d7ea6b37db557b77dbaa77e3d658c5c877b9d7b5767)⟩,
⟨630458954,632664530,128,(expandCertificate 128 8 12 1944 0xaa65ad9d8555388a969e96557955866668a1680463a37c5d70a57d8c8e9330618fa99cad7e952a839d4f53569e5645737f848997a2988a8d9135a4358b9a9235a774809b76355b5e8c6a3e8f957c3e9e3e9f6d3596a15888215a98a498a56ea6993c7ba77baa7b899a598d5984929b009c8b5893585a86689e719f71a0718f5f)⟩,
⟨632664531,893605868,128,(expandCertificate 128 10 12 1922 0x4f4e34f90a504e350cd739531394ee39532b2ecab26c8210c22dc912e0912acc41fcc625034080b22e8652302c2f0862b0a21e06b2b46b2f4a82b88f2f86b278b53046b3089a2946b310a9314a904c9b27c871d4b92c4ab258ba2586b1d49c1d4bc1d492238a32846b2986b2ccac2406b29cc0260ad2d0c31d48b2d4ae2249d2d894288002e0a416c82264822a4822a8a51909e16c952ac7b2687b16c8c2149f)⟩,
⟨893605869,896241650,128,(expandCertificate 128 7 12 2123 0xd3c9374d58adbb7fd9fe4d6753564deaefc1cf20306d9480bbe928c36f999c66623867a51f94d57a626aedabbeaf0c708ac53e5dbaa5a6164e5a29619b729619b9d5e75bdd28cdc3372afceb94cfd747701834fa38a352838fce5285849639b4ce64b46b64ab675e1d9f54e1abb2f944)⟩,
⟨896241651,898881636,128,(expandCertificate 128 8 12 2121 0xf5711075c497a6e09585d0169637c636a0c0b644c707e657f385f662b35833585202b593e746d754d7660123439445155785579557a001d6e1d3f7c62686f5b2c7e2c804582708370847052455d6336246b6443733a7419751a0c6d771937067a467b6067617c3b086e7e548054816f843c68314055406240476a716a562473)⟩,
⟨898881637,901526596,128,(expandCertificate 128 8 12 2124 0x83488478864c884c3d5f8b5f6e79273a5b3a4b1e701e274d654e724e516073565c20186b7480278133823383368577862789338a681046101f4f54022e586a642e4401497c415f5947347f208165826583508550865060751f774067405c6278564b63512b796d0038692f7b6e522f2d397e6f6a397f39807181398372877314)⟩,
⟨901526597,1409516242,128,(expandCertificate 128 9 12 2141 0x49321250e7f2c1e52064be5208873441ff228c48e132479c9929288524632e462bed8b2f773aa050685c51d107743be3ab08f42240b586a1e42b5653c5a71687bf646fd9245e4cfe93bfa5080953b194e57cbdd52da4446e27f5fa7cfe5f1089cc1628109d44277109087c791f1ec7c602886cd2551c18870363590cd84323134da630095cdc0023994e0650b198e244)⟩,
⟨1409516243,1412838044,128,(expandCertificate 128 8 12 2276 0x508650879d879e5f4d948e454b885d1900607b963e758375426ba5114298a798a899ab104b6f916f7c6f2a8b2a414b9b8432536c856c639e639f53a053670a4594a264a3866d87a4054595a595a696a796a9273c12269979128f74149a9027912741064e9c4e9d4e9e929f41544e8c41807c5a710e948d7da57da84581451d95)⟩,
⟨1412838045,1416159769,128,(expandCertificate 128 8 12 2271 0x9d8c9e59925965a9779787599f596f573faa8884938ea0ac5b854faf5b8fa1b16bb2a2b3a2b45bb7a4b96b465b9a5b7d949b169c954696147091a99e325e4f69aa9fab69977f8c20ad20b0a0b180b280b463b9a18d6371a299a375a48ea5671b9a827b7785949c6d7ca90d6e9d6e9eaa86ab28605cad91af5cb100b67d38a06f)⟩,
⟨1416159770,1419484672,128,(expandCertificate 128 8 12 2266 0xafc48dc7a02e53a8a17bb1a97a4f538bb38bb48ba270b6619861b7472fac534fbb78bc78beae5385c09d8f9ec49565566e560d4080969a86a7b1906ca8a08171a9b339a1aa5653b7ab5d39a339bb4cbc8abe4cc193c482a4ae0094765f4f59a5af79598e7b67b16772675499b48fb5a89f88b788b89aa032739bbbab96675990)⟩,
⟨1419484673,1422814084,128,(expandCertificate 128 8 12 2265 0x59b7c995ca95af3f637f99ba903f726783bc02bda396b1bf8aab79c0798d79c291acb22ab3c3b397a59e84c79a9f558e4e80b7ae763cb8709c706498ba98206b470dbda2bea2bfa24eb0a9b1c28f4e81c4a377a4c6a4c8a4caa435b3779087b565b67eb7967388b8ae007874559197bb97bc97a68dbd2ebf7a83376ca06c8ec4)⟩,
⟨1422814085,1426148743,128,(expandCertificate 128 8 12 2274 0x98c289c3b4c463c6a5c8b5aab6aa720063abb7ab4d6db8adb96d7e9f9a708a739b73bba050a14d95beb18ba2927aa77ac28693b349b44d5849b5a9586a6eaa976a8177b877b9ab98ac7b3b7494baaebbae9994a6943c9e35af74b0c09fc14cc4b19a6b9b6b7c6b538e344c652f58969c78a96422b9757993508b6cacbcad507e)⟩,
⟨1426148744,1429484068,128,(expandCertificate 128 8 12 2272 0x707f7baac7918e44b378a678cd78d0bc8678a77894784c26b597649864c082c20e8ab78ab86b8fc48f6b9ec59ec69eb071a464c7bac864ca7cce7c6ba96e969aaa9abcb3bd6b906b9f9b17b4bfb5c079aba7008dc39369b8c69dada8ae3caf94cab9838ea2ba9895a309b101b2bd6562a5a9a523657a38bf658f99c19943657b)⟩,
⟨1429484069,1432824282,128,(expandCertificate 128 8 12 2279 0xa9485cc35c487d99b8c5b8c6b9999f1489c9bbca60cb609a60b3bc24bda49737a19cbf3468377eb5c06fc16f158cc200726cc56cc76cb06cb1b8cab9cb6c0cbb1baab2aa84bc8495b376917699be3c651f47a4c15d53b5c2b6c39bada5a16bc56bc79cc96bcb01afa670a770b9779281bb2da966862f69b25d3eaab3beb3bfa2)⟩,
⟨1432824283,1436168378,128,(expandCertificate 128 8 12 2288 0xbd748e74a07f6cb464a6bf8a6c84c161ae93a1a8828b7c42c519c84272b83842af4287808fba8f958875538c578d6d9da49e67bfa511b4c153337ec2b5ac77adb6ada6a077ae00869a2fa797a881b8a1578e89a2baaf83b0a97abb4abcb1bdb2aaa3ab7bc06ac1b38b32c4b4686b7fa485a59d8f9e82ac82ad3f9f3f73b88c88)⟩,
⟨1436168379,1439514069,128,(expandCertificate 128 8 12 2275 0x27a1ad99c49aa5bec5bf006d90a2aed0c66dc7a877b4b9b5bad477d5c8c1bbd8c9d9c9dbbb6335a99d75b07591c3cc8fcd8f979b9eaa9e9b4c63bcb8cfc422a4b17bd17bbe7bbf7ba7c6d4c7d541db542c842cc9a1b9c1cb707cb59c70ccc2cd993e9a16876f6b80c4d188bcb7bd6bd4b89d36beab90716eac96a39e79a6c9c0)⟩,
⟨1439514070,1442870187,128,(expandCertificate 128 8 12 2295 0x9ba98b8f2660707c7f908cabbfabc0908cb8c1b99c24a5196997c588c788c9608d60d098b2987bbbb3a25ead5e7d5e6069bc69a39d996cae8ea4b5be8eaf6cbfb7c05e60a9c15e0047c49fc694c894cbaa83ab605eb18737508abba56d84acb3309cbc9cbda78f36ad34be8b6a74bfb5c0b597b6c1746a8cc48cc68c6a93a4a8)⟩,
⟨1442870188,1446228427,128,(expandCertificate 128 8 12 2268 0x7ddc7d9279c5d6dd79df98d0c1e16ae279bd8fe5b8e6b8a6d8e7cba0afa07de97deaccebcca0d9edd9ee98c798d38ed4aab5dbc872d5abb6dcb6ce60a389dd603fa8e0d6c3a8e2a8e389e4a8e5a8cf25e8ad9db7ebd8ee89c589d2ae83d983c0b3cb833dd33d958cc7dcc72f7ddd47b99fe100e4bfe6a58090ed72cfcaba79c3)⟩,
⟨1446228428,1449587828,128,(expandCertificate 128 8 12 2270 0xdff4bfc380c480d7e2d78097e4bcaa23e5ac84bdb8cd846ae78eb0cee88e9ec59e8ec98eec86b1d0f1dbf3dc9fc6d52bd6ded6df91e1c1e2b2e3a5a1d7c700637bbec3e7c3a9d8e8d9e9c4bfbbeb649ccdeddac0b36dceaecf16ddc9d01aabd564d6e19de340e466c666e6d7d2b0776d92cbe8b9e948d3ba92b1f0b1c7c29298)⟩,
⟨1449587829,1452957725,128,(expandCertificate 128 8 12 2301 0x4b76bc76bdcabe673998aacbaab8bf67626aa26aabb082ce35cfc4d062b9c5d2b5ba24d4577ac6da571662bba5a9ac7bc8929eb2892acab3b7671732ccbe794ccd778ac0b8c1629bd09bd193d293a6c3d393d5c4d86a46778eaab9c6b08116aba70046a283a397788f6f98cb2db6bccdbc9c9fac018ca9d0a9d1a9d2bfada9d3)⟩,
⟨1452957726,1456325023,128,(expandCertificate 128 8 12 2331 0xafc0afc26d909d9996838d6e2e91b06086a97160b160877db38ab41b688bb593b66f1934b8ac7950bb50bf50639b279ca5af53948841087e006c989d982fa8b2998474b48996904181557bb7aa9e91b891b97b8d7bbdabc1ac6544a283558aa36a61750e8b0e9ca67c8eb0a74462b28fb362b46694a9b51ab77157996e6d5788)⟩,
⟨1456325024,1459701030,128,(expandCertificate 128 8 12 2298 0xe9c6afb4bec7a3a1b0d7ce6d4b809ebbaad9aac9aadaa4537bdc7bddc1de7eadd16d98e298a77ee57ecbc2a8c3bcb19bd59bc45787cdb9b7d6b7b24cba95c795b3ceaccfac95c895da950071dc71de71c971e3afe471bbbf91b099d299d36e8588a2a0c28ec3ccd6a6d7bcc4bdd8b6aa74d9a1daa1dbadc6cf81a1dca1de5cb9)⟩,
⟨1459701031,1463079261,128,(expandCertificate 128 8 12 2355 0xa1b4a1b79364787d5b69689a418fa48f689b5b143b9c4170a87095094150889dad9e6284af58b25889588a77494629a18ba22943565199a46fa529a774518e5144a89ca95d514aab4466449544969dae75b075b29e5190863b979f7891782e88631b4a59a243831b7e98a38aa47a9280a6804d67a881939bab00ad9c767bae8d)⟩,
⟨1463079262,1466454135,128,(expandCertificate 128 8 12 2311 0x8b8884d3e0aa90b9e27fe47fe5d4a7ba56d6bf94a082c0d8b38ecc7a961ca1c637db37bdc1837e98b5dfd0e0b6e1a8899ce3d2e4d2e5a898c3a49cabb7c96799d5ca9783b8be67a5d80fd95378bf7853bbcddcc0ddcec51dc6b2e19ae3b3c79a92a7928fbcd2afd3af0d67d400d614d762d8628a9ea1b1da03a8ccdeabc4abdf)⟩,
⟨1466454136,1469835747,128,(expandCertificate 128 9 12 2283 0x5cb014ab764b7d88fe58359b4ff5832deacc67b058b0562c1d8a3f6dbb1ecc77bbb460c2733b9b8ef7cac4f6d85fac9a2d97e3c5fae16330dbae2743ce00e374bd204f483bd568b36faf556b855bd956f74eb21d8f8559d932e577289dea26bb993acf4eab998fd4cb41c0e778bfde500604053a956c28dc2e87a28db2c563b4582ea71ae520005baf94eeb7cb7d4eec)⟩,
⟨1469835748,1473221366,128,(expandCertificate 128 8 12 2335 0xbb7225abcc6c7e345cc4bc77cf77bdc5a799d20a9eb6d4b69e00d6c74c9464738dc98d8ac1b77f95a0ca4ccb5c80a9808ebaaabbc28ba1cec3cf64d04bd288d388d4c5bcc6af439b88bdb4be4881a3b0c79c29bf6b87c987153eca96cb9664a8b7b1a49db89ece9ecfb2a5c2d14dd4c3bbc42bb375c675a9bc5176c785b4afc8)⟩,
⟨1473221367,1476606728,128,(expandCertificate 128 8 12 2323 0xd1cbe7cb4086c3b7ba7d9fdab3dbb3b0d3cdab4fc6deb49ebcdfa39ed5e0338bacc0ac1600e2d6e435e9d7a624d0cab88498aed1bdd2d99884a8daa2be278db2ddd3deb943c4cdd4bf99e1c680c7e2a9e45680b397909d9ab09acfd8a1c8a1b4d0c9c1cad1dad24c74ac74cb6fa36fdfd3e06f9b6fad8ee4a651a740b9513191)⟩,
⟨1476606729,1480000980,128,(expandCertificate 128 8 12 2333 0xd2ddc5dec5b5d3e1b9e4d43ac63a9bcc5a95bbcda53abcced700abc35a9fac8886a0c9a08eb78ed0dcb8ddb8deb8b356e599cb56bfd3bfd4b4a1c0c553b0a7c6cc7f8ab9c1a28ab1b5c78ac88fba9c8dc2929ddbcfddc3e2d085d1859ea4b673d2ca6593d393d4cb8babd5be8b96d69b4fb3c5b3a87cc6cd5eb4d897d9ceda7c)⟩,
⟨1480000981,1483399292,128,(expandCertificate 128 8 12 2362 0xc36dc46d9d6dc66dc8a4a87acb7ad1aeb37a6f8c6f99b499a9779f6d906d60bc969aab92b6beb7bf4d9b4dc0b8c14dc370c4a1c54d72accaacce5272a288bab29838ad3282a7826e83b4ae00588e8bb558a9be2a91b6c065849fc39f99ab84b8c81e58b9a6659a7b348a8cba9b7f9266b21b8d74b3a286bc5c8194be94bf9481)⟩,
⟨1483399293,1486802905,128,(expandCertificate 128 9 12 2300 0x7cc1992d86f2f9cd0873429f4f661c35f70f2dacdf8cd52afd78c854b91d000532d1e4b4652d2041679b6a0ace552e996f97a2ea14db8636e1efa883be28dc6bb95ecbb713f154d475b99eec168bf9a2de68bc1a2ff68c01b10176189c7027c3c5b303514114506693a1730872429c90c39c394d107c9adda6b55325f4c94b30954d67e2dd9af677add44047fbde00cf)⟩,
⟨1486802906,1490216186,128,(expandCertificate 128 9 12 2318 0x51b09fcef4a325fec98121a08e482b920ee48400180f154b2946f374394b4a774a9ce6cb52bd9c0f752b6d8efa46a9182d360b9982fd70b7120fe76bfddd0077405dd024f4113c6471311a2a471a91b2a43fa555e9579925b4cd49ba14cd67ab59ec7d7c35df29564339f6ce7e3adfadf7f2fa04e0830f13eed4fbb9b6c5303bd18e1612553ef0462ac98e269bc996e3)⟩,
⟨1490216187,1493626560,128,(expandCertificate 128 9 12 2311 0x48425f6ea4dc2936a348439cada7e369fab67f451fe6f80bd57edb73389bef65db5206d467bb208d4678a8b2cc6cb8ddedc25be20cd584be5d0fa3fb91e2e486b921ced87b5a247e4d271d2fc74b7980fe752dd65015928d35024d40da69c75b5c010565968db0876399b50b7c3bdc50e7cc3df4df6da29788a52a39fa8a7f2295ee08038202d952bce04e94dae57af5)⟩,
⟨1493626561,14087928124708,128,(expandCertificate 128 9 12 2416 0x9b4d66933994c6612f974b6592b954a6512793496492391486411f8f476391b8d46631178b456291389446210f87436190b8542611078341609038140600ff7f3f5f8fb7d3e5f0f77b3d5e8f3793c5e0ef773b5d8eb753a5d0e773395c8e351a14f49552a5518965325d4e98542615254551a5563a5626450863d9fd1c9b471a8ea00289e0a29c1d8a5085c48221229e)⟩,
⟨14087928124709,1000000000000000000,95,(expandCertificate 95 7 12 2727 0x17aedcb76acd8af5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080)⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000000 in
theorem allBlocks:zA qW wC (10^18) 2082 blocks=true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem primeData_checked:zt zl.qX 16 2589 qW=true := by
  decide +kernel

theorem primeData_prime (i:Nat) (hi:i < 2589):(get 16 qW i).Prime := by
  exact zl.qY _
    (allPacked_sound zl.qX 16 2589 qW primeData_checked i hi)

theorem low_range_of_triples
    (ht:∀ i < 233,zr (get 27 wC i)) :
    ∀ n:Nat,2082 ≤ n → n ≤ 10^18 →
      ∃ p:Nat,p.Prime ∧ n ≤ 5*p^2 ∧ p^2 ∣ n.centralBinom := by
  exact zB qW wC (10^18) 2082 blocks
    primeData_prime ht allBlocks

end zp

namespace zm

def powMod (n a:Nat):Nat → Nat → Nat
  | 0,_ => 1 % n
  | fuel+1,e =>
      if e=0 then 1 % n else
      let x := powMod n a fuel (e/2)
      let y := (x*x) % n
      if e % 2=0 then y else (y*a) % n

theorem qT (n a fuel e:Nat) (hn:0 < n):powMod n a fuel e < n := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hn
  | succ fuel =>
      simp only [powMod]
      split
      · exact Nat.mod_lt _ hn
      · split <;> exact Nat.mod_lt _ hn

theorem qS (n a fuel e:Nat) (he:e < 2^fuel) :
    (powMod n a fuel e:ZMod n)=(a:ZMod n)^e := by
  induction fuel generalizing e with
  | zero =>
      have:e=0 := by simpa using he
      subst e
      simp [powMod]
  | succ fuel ih =>
      have hhalf:e/2 < 2^fuel := by
        have hh:e < 2^fuel*2 := by simpa only [pow_succ] using he
        omega
      by_cases hz:e=0
      · subst e; simp [powMod]
      · simp only [powMod,hz,if_false]
        split
        · rename_i heven
          simp only [ZMod.natCast_mod,Nat.cast_mul,ih _ hhalf]
          rw [← pow_two,← pow_mul]
          congr 1
          omega
        · rename_i hodd
          simp only [ZMod.natCast_mod,Nat.cast_mul,ih _ hhalf]
          rw [← pow_two,← pow_mul,← pow_succ]
          congr 1
          omega

def zX (fs:List (Nat × Nat)):Nat :=
  (fs.map fun qe => qe.1^qe.2).prod

theorem prime_dvd_factorProduct {q:Nat} (hq:q.Prime)
    (fs:List (Nat × Nat)) (hd:q ∣ zX fs) :
    ∃ qe ∈ fs,q ∣ qe.1 := by
  induction fs with
  | nil =>
      simp [zX] at hd
      exact (hq.ne_one hd).elim
  | cons qe fs ih =>
      have hh:q ∣ qe.1^qe.2*zX fs := by
        simpa only [zX,List.map_cons,List.prod_cons] using hd
      rcases hq.dvd_mul.mp hh with hhead | htail
      · exact ⟨qe,List.mem_cons_self,hq.dvd_of_dvd_pow hhead⟩
      · obtain ⟨r,hr,hqr⟩ := ih htail
        exact ⟨r,List.mem_cons_of_mem _ hr,hqr⟩

def qC (values:Nat → Nat) (fs:List (Nat × Nat)) :
    List (Nat × Nat) := fs.map fun ie => (values ie.1,ie.2)

def wb (test:Nat → Bool) (start:Nat):Nat → Bool
  | 0 => true
  | count+1 => test start && wb test (start+1) count

theorem wd (test:Nat → Bool) (start count:Nat)
    (hc:wb test start count=true) :
    ∀ i,start ≤ i → i < start+count → test i=true := by
  induction count generalizing start with
  | zero => intro i hlo hhi; omega
  | succ count ih =>
      have hh:test start=true ∧ wb test (start+1) count=true := by
        simpa only [wb,Bool.and_eq_true] using hc
      intro i hlo hhi
      by_cases heq:i=start
      · subst i; exact hh.1
      · exact ih (start+1) hh.2 i (by omega) (by omega)

theorem qU (n a fuel e:Nat) (hn:1 < n) (he:e < 2^fuel)
    (hc:powMod n a fuel e ≠ 1):(a:ZMod n)^e ≠ 1 := by
  rw [← qS n a fuel e he]
  intro hbad
  have hv := congrArg ZMod.val hbad
  simp only [ZMod.val_natCast,ZMod.val_one_eq_one_mod] at hv
  rw [Nat.mod_eq_of_lt (qT _ _ _ _ (by omega)),Nat.mod_eq_of_lt hn] at hv
  exact hc hv

def qK (n a fuel:Nat) (fs:List (Nat × Nat)):Bool :=
  decide (2 < n ∧ n % 2=1 ∧ n < 2^fuel) &&
  (zX fs == n-1) &&
  (powMod n a fuel ((n-1)/2) == n-1) &&
  fs.all (fun qe => (qe.1 == 2) || (powMod n a fuel ((n-1)/qe.1) != 1))

theorem prime_of_lucasHalfCheck (n a fuel:Nat) (fs:List (Nat × Nat))
    (hprime:∀ qe ∈ fs,Nat.Prime qe.1)
    (hc:qK n a fuel fs=true):n.Prime := by
  simp only [qK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨hn,hodd,hnf⟩,hprod⟩,hhalf⟩,hf⟩ := hc
  have hn1:n-1 < 2^fuel := lt_of_le_of_lt (Nat.sub_le _ _) hnf
  have hhbound:(n-1)/2 < 2^fuel := lt_of_le_of_lt (Nat.div_le_self _ _) hn1
  have hhalfcast:(a:ZMod n)^((n-1)/2) = -1 := by
    rw [← qS n a fuel ((n-1)/2) hhbound,hhalf,
      Nat.cast_sub (by omega:1 ≤ n)]
    simp
  apply lucas_primality n (a:ZMod n)
  · have heven:(n-1)/2*2=n-1 := by omega
    rw [← heven,pow_mul,hhalfcast]
    simp
  · intro q hq hqd
    by_cases htwo:q=2
    · subst q
      apply qU n a fuel ((n-1)/2) (by omega) hhbound
      rw [hhalf]
      omega
    · have hd:q ∣ zX fs := by rwa [hprod]
      obtain ⟨qe,hqe,hdqe⟩ := prime_dvd_factorProduct hq fs hd
      have heq:q=qe.1 := (Nat.prime_dvd_prime_iff_eq hq (hprime qe hqe)).mp hdqe
      subst q
      have htest := List.all_eq_true.mp hf qe hqe
      have hne:powMod n a fuel ((n-1)/qe.1) ≠ 1 := by
        simpa [htwo] using htest
      exact qU n a fuel _ (by omega)
        (lt_of_le_of_lt (Nat.div_le_self _ _) hn1) hne

end zm

namespace zn

def qa (n:Nat) (f:Nat → Bool):Bool :=
  match n with
  | 0 => f 0
  | n+1 => f (n+1)

theorem qb (n:Nat) (f:Nat → Bool):qa n f=f n := by
  cases n <;> rfl

def zS (n fuel:Nat):List (Nat × Nat) → Nat → Nat → Bool
  | [],_,_ => true
  | (q,e)::fs,a,F =>
    qa q fun q =>
    qa e fun e =>
    qa (q^e) fun W =>
    qa (F/q) fun E =>
      decide (1 < q ∧ 0 < e ∧ W < 2^fuel ∧ E < 2^fuel) &&
      (if q=2 then zm.powMod n a fuel E == n-1
        else zm.powMod n a fuel E != 1) &&
      match fs with
      | [] => true
      | _::_ => qa (zm.powMod n a fuel W) fun b =>
        qa (F/W) fun G => zS n fuel fs b G

def qJ (n a fuel:Nat) (fs:List (Nat × Nat)):Bool :=
  decide (2 < n ∧ n % 2=1 ∧ n < 2^fuel) &&
  (zm.zX fs == n-1) &&
  fs.any (fun qe => qe.1 == 2) &&
  zS n fuel fs.reverse a (n-1)

def qd (n a F q:Nat):Prop :=
  if q=2 then (a:ZMod n)^(F/q) = -1 else (a:ZMod n)^(F/q) ≠ 1

end zn

namespace zn

open zm

theorem factorProduct_cons (qe:Nat × Nat) (fs:List (Nat × Nat)) :
    zX (qe::fs)=qe.1^qe.2*zX fs := rfl

theorem factorProduct_reverse (fs:List (Nat × Nat)) :
    zX fs.reverse=zX fs := by
  simp only [zX,List.map_reverse,List.prod_reverse]

theorem factor_dvd_factorProduct (fs:List (Nat × Nat))
    (qe:Nat × Nat) (hqe:qe ∈ fs) (he:0 < qe.2):qe.1 ∣ zX fs := by
  have hpower:qe.1 ∣ qe.1^qe.2 := by
    refine ⟨qe.1^(qe.2-1),?_⟩
    rw [← pow_succ']
    congr 1
    omega
  apply dvd_trans hpower
  exact List.dvd_prod (List.mem_map.mpr ⟨qe,hqe,rfl⟩)

theorem descCheck_sound (n fuel:Nat) (hn:2 < n) (fs:List (Nat × Nat)) :
    ∀ a F,F=zX fs → zS n fuel fs a F=true →
      ∀ qe ∈ fs,1 < qe.1 ∧ 0 < qe.2 ∧ qd n a F qe.1 := by
  induction fs with
  | nil =>
    intro a F hF hc qe hqe
    simp at hqe
  | cons qe fs ih =>
    rcases qe with ⟨q,e⟩
    intro a F hF hc
    simp only [zS,qb,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hq,he,hW,hE⟩,hhead⟩,htail⟩ := hc
    have hheadProp:qd n a F q := by
      unfold qd
      split
      · rename_i htwo
        have htest:powMod n a fuel (F/q)=n-1 := by
          simpa [htwo] using hhead
        rw [← qS n a fuel (F/q) hE,htest,
          Nat.cast_sub (by omega:1 ≤ n)]
        simp
      · rename_i htwo
        have htest:powMod n a fuel (F/q) ≠ 1 := by
          simpa [htwo] using hhead
        exact qU n a fuel (F/q) (by omega) hE htest
    intro qe hqe
    rcases List.mem_cons.mp hqe with heq | hqe
    · subst qe
      exact ⟨hq,he,hheadProp⟩
    · have hWpos:0 < q^e := pow_pos (by omega) e
      have hF':F=q^e*zX fs := by
        simpa only [factorProduct_cons] using hF
      have hG:F/(q^e)=zX fs := by
        rw [hF',Nat.mul_div_cancel_left _ hWpos]
      have hcTail:zS n fuel fs (powMod n a fuel (q^e)) (F/(q^e))=true := by
        cases fs with
        | nil => simp at hqe
        | cons t ts => simpa only [qb] using htail
      obtain ⟨hqq,hqePos,hs⟩ :=
        ih (powMod n a fuel (q^e)) (F/(q^e)) hG hcTail qe hqe
      have hdiv:qe.1 ∣ zX fs := factor_dvd_factorProduct fs qe hqe hqePos
      have hpower:(powMod n a fuel (q^e):ZMod n)^((F/(q^e))/qe.1) =
          (a:ZMod n)^(F/qe.1) := by
        rw [qS n a fuel (q^e) hW,← pow_mul,hG,
          ← Nat.mul_div_assoc _ hdiv,← hF']
      refine ⟨hqq,hqePos,?_⟩
      simpa only [qd,hpower] using hs

theorem lucasDescCheck_implies_half (n a fuel:Nat) (fs:List (Nat × Nat))
    (hc:qJ n a fuel fs=true):qK n a fuel fs=true := by
  simp only [qJ,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨hn,hodd,hnf⟩,hprod⟩,htwo⟩,hdesc⟩ := hc
  have hF:n-1=zX fs.reverse := by
    rw [factorProduct_reverse,hprod]
  have hs := descCheck_sound n fuel hn fs.reverse a (n-1) hF hdesc
  have hs':∀ qe ∈ fs,1 < qe.1 ∧ 0 < qe.2 ∧ qd n a (n-1) qe.1 := by
    intro qe hqe
    exact hs qe (by simpa only [List.mem_reverse] using hqe)
  have hn1:n-1 < 2^fuel := lt_of_le_of_lt (Nat.sub_le _ _) hnf
  have hhbound:(n-1)/2 < 2^fuel := lt_of_le_of_lt (Nat.div_le_self _ _) hn1
  obtain ⟨qe,hqe,hqeTwo⟩ := List.any_eq_true.mp htwo
  have hqeTwo':qe.1=2 := by simpa using hqeTwo
  have hhalfCast:(a:ZMod n)^((n-1)/2) = -1 := by
    have h := (hs' qe hqe).2.2
    simpa [qd,hqeTwo'] using h
  have hnCast:((n-1:Nat):ZMod n) = -1 := by
    rw [Nat.cast_sub (by omega:1 ≤ n)]
    simp
  have hresCast:(powMod n a fuel ((n-1)/2):ZMod n)=((n-1:Nat):ZMod n) := by
    rw [qS n a fuel ((n-1)/2) hhbound,hhalfCast,hnCast]
  have hhalf:powMod n a fuel ((n-1)/2)=n-1 := by
    have h := (ZMod.natCast_eq_natCast_iff' _ _ n).mp hresCast
    rw [Nat.mod_eq_of_lt (qT n a fuel _ (by omega)),
      Nat.mod_eq_of_lt (by omega:n-1 < n)] at h
    exact h
  have hall:fs.all (fun qe => (qe.1 == 2) || (powMod n a fuel ((n-1)/qe.1) != 1))=true := by
    apply List.all_eq_true.mpr
    intro qe hqe
    by_cases h2:qe.1=2
    · simp [h2]
    · have hneCast:(a:ZMod n)^((n-1)/qe.1) ≠ 1 := by
        simpa only [qd,if_neg h2] using (hs' qe hqe).2.2
      have hbound:(n-1)/qe.1 < 2^fuel := lt_of_le_of_lt (Nat.div_le_self _ _) hn1
      have hne:powMod n a fuel ((n-1)/qe.1) ≠ 1 := by
        intro hbad
        apply hneCast
        rw [← qS n a fuel ((n-1)/qe.1) hbound,hbad,Nat.cast_one]
      simp [h2,hne]
  simp only [qK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  exact ⟨⟨⟨⟨hn,hodd,hnf⟩,hprod⟩,hhalf⟩,hall⟩

end zn

namespace zq

def qa (n:ℕ) (f:ℕ → Bool):Bool :=
  match n with
  | 0 => f 0
  | n+1 => f (n+1)

theorem qb (n:ℕ) (f:ℕ → Bool):qa n f=f n := by
  cases n <;> rfl

theorem prime_pow_dvd_of_dvd_not_dvd_div (q K n r:ℕ)
    (hq:q.Prime) (hpow:q^K ∣ n) (hr:r ∣ n)
    (hquot:¬ r ∣ n/q):q^K ∣ r := by
  obtain ⟨t,ht⟩ := hr
  have hcop:Nat.Coprime q t := by
    apply hq.coprime_iff_not_dvd.mpr
    intro hqt
    obtain ⟨u,hu⟩ := hqt
    apply hquot
    refine ⟨u,?_⟩
    rw [ht,hu,Nat.mul_left_comm r q u]
    exact Nat.mul_div_cancel_left _ hq.pos
  apply (hcop.pow_left K).dvd_of_dvd_mul_right
  simpa only [ht] using hpow

theorem prime_of_prime_pow_dvd_pred (N q K w:ℕ) (a:ZMod N)
    (hN:1 < N) (hq:q.Prime) (hdiv:q^K ∣ N-1)
    (hsize:N < (q^K)^2) (hpow:a^(N-1)=1)
    (hw:a^((N-1)/q)=(w:ZMod N))
    (hcop:Nat.gcd (w+N-1) N=1):N.Prime := by
  by_contra hnot
  let p := N.minFac
  have hp:p.Prime := Nat.minFac_prime (by omega)
  have hpN:p ∣ N := Nat.minFac_dvd N
  have hpsq:p^2 ≤ N := Nat.minFac_sq_le_self (by omega) hnot
  let:Fact p.Prime := ⟨hp⟩
  let f:ZMod N →+* ZMod p := ZMod.castHom hpN (ZMod p)
  let b:ZMod p := f a
  have hbpow:b^(N-1)=1 := by
    simpa only [map_pow,map_one] using congrArg f hpow
  have hbw:b^((N-1)/q)=(w:ZMod p) := by
    simpa only [map_pow,map_natCast] using congrArg f hw
  have hb:b ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by omega)] at hbpow
    exact zero_ne_one hbpow
  have hord:orderOf b ∣ N-1 := orderOf_dvd_of_pow_eq_one hbpow
  have hquot:¬ orderOf b ∣ (N-1)/q := by
    intro hd
    have hone:b^((N-1)/q)=1 := orderOf_dvd_iff_pow_eq_one.mp hd
    have hwone:(w:ZMod p)=1 := hbw.symm.trans hone
    have hNzero:(N:ZMod p)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpN
    have hwd:p ∣ w+N-1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_sub (by omega:1 ≤ w+N),Nat.cast_add,
        Nat.cast_one,hwone,hNzero]
      simp
    have hpone:p ∣ 1 := by
      rw [← hcop]
      exact Nat.dvd_gcd hwd hpN
    exact hp.ne_one (Nat.dvd_one.mp hpone)
  have hF:q^K ∣ orderOf b :=
    prime_pow_dvd_of_dvd_not_dvd_div q K (N-1) (orderOf b) hq hdiv hord hquot
  have hFp:q^K ∣ p-1 := hF.trans (ZMod.orderOf_dvd_card_sub_one hb)
  have hbound:q^K ≤ p-1 := Nat.le_of_dvd (by have := hp.two_le; omega) hFp
  have hle:q^K ≤ p := hbound.trans (Nat.sub_le p 1)
  have hsquare:(q^K)^2 ≤ p^2 := Nat.pow_le_pow_left hle 2
  exact (not_lt_of_ge (hsquare.trans hpsq)) hsize

theorem prime_of_shared_power (N q K w:ℕ) (a:ZMod N)
    (hN:1 < N) (hq:q.Prime) (hK:0 < K)
    (hdiv:q^K ∣ N-1) (hsize:N < (q^K)^2)
    (hw:a^((N-1)/q)=(w:ZMod N))
    (hwpow:(w:ZMod N)^q=1)
    (hcop:Nat.gcd (w+N-1) N=1):N.Prime := by
  have hqd:q ∣ N-1 := (dvd_pow_self q (Nat.ne_of_gt hK)).trans hdiv
  have hpow:a^(N-1)=1 := by
    rw [← Nat.div_mul_cancel hqd,pow_mul,hw]
    exact hwpow
  exact prime_of_prime_pow_dvd_pred N q K w a hN hq hdiv hsize hpow hw hcop

def check (N a q K fuel:ℕ):Bool :=
  qa q fun q =>
  qa K fun K =>
  qa (q^K) fun Q =>
    decide (1 < N ∧ 0 < K ∧ Q ∣ N-1 ∧ N < Q^2 ∧ N < 2^fuel) &&
    qa ((N-1)/q) fun E =>
    qa (zm.powMod N a fuel E) fun w =>
      (zm.powMod N w fuel q == 1) && (Nat.gcd (w+N-1) N == 1)

theorem prime_of_check (N a q K fuel:ℕ) (hq:q.Prime)
    (hc:check N a q K fuel=true):N.Prime := by
  simp only [check,qb,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
  obtain ⟨⟨hN,hK,hdiv,hsize,hnf⟩,hwpow,hcop⟩ := hc
  let w := zm.powMod N a fuel ((N-1)/q)
  have hqd:q ∣ N-1 := (dvd_pow_self q (Nat.ne_of_gt hK)).trans hdiv
  have hqle:q ≤ N-1 := Nat.le_of_dvd (by omega) hqd
  have hqfuel:q < 2^fuel := lt_of_le_of_lt (hqle.trans (Nat.sub_le _ _)) hnf
  have hquotfuel:(N-1)/q < 2^fuel :=
    lt_of_le_of_lt ((Nat.div_le_self _ _).trans (Nat.sub_le _ _)) hnf
  apply prime_of_shared_power N q K w (a:ZMod N) hN hq hK hdiv hsize
  · exact (zm.qS N a fuel _ hquotfuel).symm
  · rw [← zm.qS N w fuel q hqfuel]
    change (zm.powMod N (zm.powMod N a fuel ((N-1)/q)) fuel q :
      ZMod N)=1
    rw [hwpow]
    simp
  · exact hcop

end zq

namespace zq

open zm

def qB (n a fuel:Nat) (fs:List (Nat × Nat)):Bool :=
  match fs.find? (fun qe => decide (n < (qe.1^qe.2)^2)) with
  | none => zn.qJ n a fuel fs
  | some (q,K) => check n a q K fuel

theorem prime_of_hybridCheck (n a fuel:Nat) (fs:List (Nat × Nat))
    (hprime:∀ qe ∈ fs,Nat.Prime qe.1)
    (hc:qB n a fuel fs=true):n.Prime := by
  cases hfind:fs.find? (fun qe => decide (n < (qe.1^qe.2)^2)) with
  | none =>
      have hd:zn.qJ n a fuel fs=true := by
        simpa only [qB,hfind] using hc
      exact prime_of_lucasHalfCheck n a fuel fs hprime
        (zn.lucasDescCheck_implies_half n a fuel fs hd)
  | some qe =>
      rcases qe with ⟨q,K⟩
      have hm:(q,K) ∈ fs := List.mem_of_find?_eq_some hfind
      have hp:q.Prime := hprime (q,K) hm
      apply prime_of_check n a q K fuel hp
      simpa only [qB,hfind] using hc

def zR (values bases:Nat → Nat)
    (factors:Nat → List (Nat × Nat)) (fuel i:Nat):Bool :=
  if values i=2 then true else
  (factors i).all (fun ie => decide (ie.1 < i)) &&
    qB (values i) (bases i) fuel (qC values (factors i))

theorem dagHybridCheckAt_sound (values bases:Nat → Nat)
    (factors:Nat → List (Nat × Nat)) (fuel count:Nat)
    (hc:∀ i < count,zR values bases factors fuel i=true) :
    ∀ i < count,(values i).Prime := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
      intro hi
      have hci := hc i hi
      by_cases ht:values i=2
      · rw [ht]; exact Nat.prime_two
      · simp only [zR,ht,if_false,Bool.and_eq_true] at hci
        apply prime_of_hybridCheck _ _ _ _ ?_ hci.2
        intro qe hqe
        obtain ⟨ie,hie,heq⟩ := List.mem_map.mp hqe
        subst qe
        have hlt:ie.1 < i := by
          simpa only [decide_eq_true_eq] using List.all_eq_true.mp hci.1 ie hie
        exact ih ie.1 hlt (lt_trans hlt hi)

theorem prime_of_hybridRangeCheck (values bases:Nat → Nat)
    (factors:Nat → List (Nat × Nat)) (fuel count:Nat)
    (hc:wb (zR values bases factors fuel) 0 count=true) :
    ∀ i < count,(values i).Prime := by
  apply dagHybridCheckAt_sound values bases factors fuel count
  intro i hi
  exact wd _ 0 count hc i (Nat.zero_le _) (by simpa using hi)

end zq

namespace zi

inductive zc where
  | leaf:Nat → zc
  | node:zc → zc → zc

def wy:zc → Nat → Nat
  | .leaf n,_ => n
  | .node a b,i => if i % 2=0 then wy a (i/2) else wy b (i/2)

def field (width data offset:Nat):Nat :=
  (data >>> offset) &&& ((1 <<< width)-1)

def valueTree:zc := (.node (.node (.node (.node (.node (.node (.node (.leaf 0x4de67258dc662b0f86c1e02fb78bbdd2e571b7da6c762b057eb559ab54ea34ea5d2a8b44a0cfe71369acce6530964a64f2491c863d1d8d45e2b148943e1d0b84c220d0581c0a030109) (.leaf 0x6c6e6bfc19caebc19c001eeaebc19c001ee9ebc19c00049be68404ccd0f4e5b55a000d32e5b55a000d31e5b55a000abfe268abe2bea7e00000002184e00000002183e00000001eb1da9ca5000de0da9ca5000306da9ca5000305d6f34c5e5401d586ba002364d586ba002363d586ba000e97d4eb198defdcd0b9dd00d188d0b9dd00d187d0b9dd0006abcc31fa006474cc31fa006473cc31fa0004efc7eb3000412ec7eb30001560c7eb3000155fc3e1da002e32c3e1da002e31c3e1da000c24c01283001815c01283000102c01283000101bc79e60034dabc79e60034d9bc79e60019efbb01895f93d3b914fa007362b914fa007361b914fa001dcab5e0ce001692b5e0ce001691b5e0ce000f75b2daad003ceab2daad003ce9b2daad000699b20bd80d19dbb13455f15f53b000000010c2b000000010b0b000000010afad4e52802e98ad4e52802e97ad4e52800183ad40399fc961aac35d005736aac35d005735aac35d0011b2aa8102fd5f66aa0ec6e46e4aa94b308b6159a88f1172849ab0)) (.node (.leaf 0x4db93e6bdab326979864ecc2c7e5c3532add594b3bca461e4f9ff275d393ae8c9cae64c1cb260e39219ec8a9b6402e71dcaf8e42bc7027e37a671894b8b3e9c57b662bdaf154cb89b6bc3f6261d0f70b74385128c213561099b0699183499c183260c18f0575b81d44c091fdf5b1ef79697b912bdc88deb99ef4b3b79e7dbc76b5e37c6f054778027bbb1d5dc362eb5d175647baa90dd2f6ae943174a17ba21ddce572e632372e3395) (.leaf 0x0))) (.node (.node (.leaf 0x62adc51b894f120e217c393871f08de0dfc0f3817efe2df65bec77c26f6cde8bbc8b75e6ea7dd47b9f371f6e3bdc4bb88f7016dd8da4db4276806cd8d945b22f6176c2dd855b01f5ebeba6d6ffade75a6eb3ad64dac97585eb0ad5c9aacf558ea9ed4f7a98b5276a36d449a86b4ffe9f7d3dba70f4b269638f) (.leaf 0x0)) (.node (.leaf 0x78f3f9e7dc49254f3622a1bcd88a85f229fd0fc5c074af008c37bb323c76ecc8f1d7af06814e957e207a39578be80812cb9a4449ae691126799e3726e5f8ae5f96d5bb7e56a5d239551aa9e4bff93b8e13953e2bd3d27848a17ee0b3d57382cf55be02a126b8000687e0001a1b754df7ddb2c2b9b6cb0ae5da9cd47366fb7a3d88974e757d7f30d5f5fcbf57ba380d586d0474d4c437d2058def470ad42d10b9043442e40fd0f18d47431882bd0b9e6f342b62edcf4a48233aba265cc69275331a49d3cc31fc2b2fffc8dca3906f727e9b19c9ce81c3237a5c4c80a7dab2029f69c7eb450f1d9bd98c50270ef135ba0e9e) (.leaf 0x0)))) (.node (.node (.node (.leaf 0x5a4ecdb669b2ad916c4b615b09d81eb9b5c1adad66eabf543a9bd496a3f511a82d38e9ab4b1a4fd2668eb471a37d11685f421a0dcfce7db3eb9efcebe70f3819aecd2668b34399bcc6661b2fd966cae651f27392fc8c641b1fb8f3c7163571a78d0c66e31b1838b48d) (.leaf 0x43e1da000000edae1f0ed000000313b0f876800000189b8025060000056dfc01283000000a236009418000005116f1e7980000166bd78f3cc00000b35dbc79e6000000dc6dc8a7d0000011012e453e80000088077229f4000002784b5e0ce000001318daf0670000003572d78338000001ab765b55a000003114b2daad000001889d96d5680000010eec0000000000fac9600000000007d63b0000000000241e56a729400001e42eb5394a0000005a15a9ca50000002cfaac35d000004c775561ae80000263b6ab0d7400000178f50b9dd0000036f6a85cee800001b7ad42e77400000cbde9863f400000af5d4c31fa0000057ada618fd0000000c4d1facc000001405a8fd66000000a02b47eb3000000247ba1f0ed00000091850f87680000048be87c3b4000000c4f40128300000350aa00941800001a84d004a0c00000288e78f3cc00000b35f3c79e60000059469e3cf3000002ca2ce453e800000880a7229f400000081d3914fa00000040d9af067000000dce4d78338000006e6e6bc19c000000d5d32daad0000038b2996d56800001c58ccb6ab400000622a60000000000b551300000000005aa7980000000001f594b5394a0000432925a9ca50000219472d4e528000001689561ae80000263bcab0d74000002e6a5586ba000001733285cee80000f2dcbd)) (.node (.leaf 0x5db7bceddb3f36cbadfb52372da91b8ed071db66721bb2ba8bd84bba6c082275c283facefdbd5e4546ab574355ab9fa87a64d3b77f69ba0034c4c35a5b505d24d7b68c375b4569e5a2a821d146626874c9342254da112a5d0724067e56a33f236d9b2004ccea8f66700f32fb97197dcb7cbe31a6548a3729c82d949a7bc9bf4ce43ea1b1e5ead8f2f55c6c76fe34e6631777ab8ad490c458db61cb32b0e061987030bc2a4eb61408db05799d8175f8c07c20e0384df00ff5d7f4b68bfa5b3dfcdee2fc3b237da0e199) (.leaf 0x0))) (.node (.node (.leaf 0x4182305aec16b7057ac149f04c7c12f70464bffc2fec7bf202fc20beaaafaa9be926f936be452f6fcbd8bef623bd3def31bbc9b6f111bbe9aef60bbabeee62bb986ed8fbb086e9a0ba486e7c8b978ee592b9646e3d8b8d3ae231b7fa6df9eb71dadc53b7066db1ab694ad93eb642ed8b3b627ad890b623ed7d3b5ea6d75ab59bad60ab581ed5d4b4eb6d39bb4966d12e92) (.leaf 0x0)) (.node (.leaf 0x6752a4928f96d5689abe5b55a0cdb96d568335e53c5db0238f34ee0b1e0000049cb800001271e000000fdb6a7295c26da9ca570976a729449bd73bce16d357943462dd5b727efb3561aeaa12d586baa847561ae97e8d4c131bd6344d014cffd0b9dd84c342e77612fd0b9dd03e730c7e8b40cc31fa2cff30c7e803ccc31fa00ef2c9e902acca436f00871fc36bca3c7eb3049fb1facc127dc7eb30166b1486d2934c4e2b9fb23111111169c3e1da35370f8768618c3e1da185f0489a489cc01283f393004a0fce3c012831bc2fd877199bbdb6de5176f6bb2c720bd933498a2f24a03b3cbc79e6dec2f1e79b7afbc79e63faaf0fbe5770ba0b89bc12e453ea010b914fa803ee453e8195b6f8b158fad9ad87ec7b5e0ce0aa6d783381f8b5e0ce07dececd0101cb2daadb492cb6ab6d23a6) (.leaf 0x0))))) (.node (.node (.node (.node (.leaf 0x452c4fc4dc38c34c2ec2cc29c28c1fc19c14c13c11c10c0ac02bfbbf6bf5bf0bedbe9be7be4be1bddbdabcfbcebc6bc5bbcbb9bb6bb0babbaaba8ba7b9bb93b8fb89b84b7eb7db7bb78b6fb6cb69b66b62b5db5cb51b50b4eb42b41b3fb3cb328c) (.leaf 0x6bc19c0000088baf06700000221e5b55a0000d08f96d5680001db8e5b55a000076df8000000000fdee0000000003f778000000000579da9ca500004fcb6a729400013f1da9ca500003dfb6a72940000f7dd73091e5c0b4cf561ae80002544d586ba0000950f561ae80001635d0b9dd000279f342e7740009e7bd0b9dd0000af6b30c7e80005811cc31fa0000249330c7e80000923c9fd60912cb9771facc0000bbd4c7eb300001507b1facc0000541dc3e1da00007ccb0f87680001f31c3e1da000020a3004a0c00018b4c01283000062cf004a0c0000759bce32ccccccd12f1e7980002e5fbc79e600001982f1e798000065fb914fa0001d41ae453e80007505b914fa00000b06d78338000141cb5e0ce0000506ed783380000111b2daad000140d2cb6ab40005033b2daad00003b72c3449b6db6db7b0ced3dd87bc96c000000003834b000000000e0cec0000000007efad4e5280003ae2b5394a0000eb7ad4e5280001efeb3d377972f1c8aac35d00011c2aab0d740004709aac35d00004a8aa173ba0004f3ea85cee800132daa173ba0004cb5a618fd0000124a9863f40000491a618fd0000034a9863f400000d1b6)) (.node (.leaf 0x4db5f19791672c73fe580c6ca83fd94ad1b295a2e52582c8f0a7919b57208d4640c4dc7e4e98d82e318e44e30f6ac61ed38aa05f12979e1a490c3239785872f0ac24e1439bc256bf8443b308875e0bf05c0a2df7dee92fa28d5f3c9ebe5de97cbbcef95ce5ef666bdaf1b7aa4def42adde5e41bc7f8b76bb2aeb6205d6c3fba9133738c1ae5c355c8d86b915ef718562e2d195c57bfb8acd3709802e06915c010ab7fc0f6f74fede17d5bc2f9b7396f6e6d3edafd8db12a597) (.leaf 0x0))) (.node (.node (.leaf 0x6fd5efb4efb3ef14eed0ee37ed28ed14ecf8ece9ec5fec48ec47eb8aeaf7ea86ea85ea71e98ae92ce8e1e897e896e7d4e732e70ae6ece6dde630e62ce584e582e49ee48ce48be46ee467e3dee3abe39ce320e2afe22be22ae1b3e1b2e192e13de0ede0a4e078e077e032dfeedfb8df46df13ded9de8bde79ddeddde7dde4dd1490) (.leaf 0x0)) (.node (.leaf 0x5ecec740f6a72a0ccda9ca6f9b6a729be5da68502275c522e84d6430d29b579ebf06d586ba3c3561ae8efd586ba13b55317845d3b3edca746769309d161897d742e7839cd0b9e0e6f42e7746fcf2909c573b8bbc77ce04e04e334400006cc79abc2730c7fba4cc31fb59330c7ed63cb0aa0cff23d42314c884785271facc423c7eb305131facc143c682b017314fd0272c51d9a23311dbb17dc3e1debf30f877afbc3e1db24b0895d677c16f50877038a1f7ec01283fc3004a0c36c012830d6ffcb14cebec665222fa22d840be33707a6f6bc36c1bcf4c8e8af1e7b606bc79ed816f1e79fd1bb1759e4eeade4817ba1e7d60ae55c888bb91500d0ae4540341b914fa2c6d8bf4774b5e0cf1a2d7833c67a2) (.leaf 0x0)))) (.node (.node (.node (.leaf 0x5e17784dd63751dcdf72ddcaf719dc4b706dc0f700dbbf6e9db6b6d9dae36a6da3b683d9df674d9c7667d96f620d85f607d7e75f3d7475ccd72f5c6d6f759fd67b593d627575d5c7566d53b536d4d7500d3db4f4d3874dfd31f4b2d27f488d20b46cd1ab44fd0c342ed0b7428d07b40f8e) (.leaf 0x5586ba0000000635fd0b9dd00000006c06d0b9dd00000006c05cc31fa00000001662cc31fa00000001661c7eb30000000024d2c7eb30000000024d1c3e1da000000049dac3e1da000000049d9c0128300000002a24c0128300000002a23bc79e6000000019aabc79e6000000019a9b914fa0000000f4c8b914fa0000000f4c7b5e0ce0000000ab9cb5e0ce0000000ab9bb2daad00000005d9cb2daad00000005d9bb0000000000007b5ab0000000000007b59ad4e528000000634ead4e528000000026aad4e5280000000269aac35d0000000b07caac35d0000000b07baac35d000000031b0a85cee80000019dfaa85cee80000019df9a85cee80000003603a618fd00000010950a618fd0000001094fa618fd00000000b31a3f5980000000939ca3f5980000000939ba3f59800000001269a3f59800000001268a1f0ed00000003ed6a1f0ed00000003ed5a1f0ed000000024eda0094180000001512a009418000000054ca009418000000054b9e3cf300000001b7e9e3cf300000001b7d9e3cf300000000cd59c8a7d0000000ae009c8a7d0000000adff9c8a7d00000007a649af067000000055ce9af06700000000cd29af06700000000cd1996d5680000005454996d5680000005453996d5680000002ece98000000000003dad98000000000002f2298000000000002f2196a7294000000fcb496a7294000000fcb396a729400000001359561ae800000065be9561ae800000065bd9561ae8000000583ec4)) (.node (.leaf 0x7cb729bf7be6f7e85714fcf4c9bf727017ebe62b7d656c57acad89f523527e65b233cc695a798b68ef2cf73fe47eb93c6be5df8b09cbf0d0a61e0ad713c0923c77da98fef7cd3fddba4abbb7494f6d36d1eb8365dd445e77a7e83974f5993e95fa6dd231523a40f9af443a48e88748fd04c7f39b591ef343335e55886bc8e66838f72d6f1519d9e28cf69c519ecf88ad81f07ef6bdefdb7bbdec02b7b4d0eef1364edcee619b9dcc2f6f3999ed75471d8c6141afbb7275e77dd6bcefb9d6483b9abcfe4b4eca5fe95ba59d29b439a53686f45b2886870c319b) (.leaf 0x0))) (.node (.node (.leaf 0x58009afec35fbd6be0cd7943adecb58a8ead2cd51abaa0a35413ea7a9d4bfba833f4f8269ec4d3ccba73f34c3a68d4bd1799a2f2f45216810ad01a79ff5f3f7767e12cf5a39e4233c0e672f7cdccf9aea734a06693fcd1b59a2bf342066330cbdc9963cf28efe501ac970992ba3257364ae5c8e6f9139b1fcbe3f13c7df78f9671f1c63e1ac791b8e2cb1c2fe3283c61518b9e3153562a6993) (.leaf 0x0)) (.node (.leaf 0x5a9ca50bae3b5394a06ed36a09e00040ebe7ac12b67d586ba18f9dab0d7431f37561ae8073e691e9e64d90d0b9dd0723da173ba0e47742e7740fb46792088f2cacc31fa04efd9863f409df730c7e80322e4fc20ba5adc7eb30025878fd660029131facc00521e3a09a4d273c3e1da019c987c3b40338f0f8768021c614e5165165c1748092f1180672bf3ebf004a0c2bf6e0094181d16c0128303a2b78f3cc0190af1e7980320de3cf300075bc79e6000e9752490543c2e453e807da5c8a7d00fb3b914fa011cb6ee0c5962c2d7833805d05af06700b9fb5e0ce000c165b55a09a3acb6ab40720596d5680e3fb24e640a7d561a24db7002c0000023105800000461fb00000009735a9ca50bae6b5394a016e56a729402dbad413c01f915586ba18f9eab0d7413565561ae826aba85cee8391f50b9dd0592aa173ba0b24d41f8065068a685079503b4cccccce5ae9863f4130e530c7e8261bab) (.leaf 0x0)))))) (.node (.node (.node (.node (.node (.leaf 0x4939172063fc698c71762ac4f89311621c3f85b09e0dc1981f02603bfd7f6fd5f8be57bef5de8bcb78eee5d9bad752e85cbb8f716dddb9b716dad7dadb596aad1d9eb3b66ecd595b2963ac4d82b015f2bd577ae75c6b756b8b) (.leaf 0x65b55a0000c7fc29eaaaaaaab780000000215d70000000042b9e000000002689bf911555560936a72940027d26d4e528004fa3da9ca50003b2fab0d74000a33b561ae8001466eac35d0000fa8d0b9dd0012abda173ba002557742e77400169566d67063e7068ccdcef90274d19863f40013a2b30c7e8002744e618fd0004d2bcc1bf800009a993f082e8bb5df1facc000147663f59800014b8c7eb30000296f87c3b4000502b0f8768000a04e1f0ed000111cc01283000298f8025060004d73004a0c0009addfeab8da19471bd9334924945978f3cc000e74af1e798001ce8de3cf30000516b914fa00082bd7229f40010576e453e800051f5af06700051f0b5e0ce000a3df6bc19c000b85ecb6ab400245d596d5680048b9b2daad000271f6318c6318c77ec4359d38a1bfd830c26666709b0000000042bb6000000008572c0000000109b5800000002135aee3ad89d97655a9ca5000f182b5394a001e2fd6a72940027d2aac35d00028cf5586ba00022caab0d74000458d45198000007fa85cee800955f50b9dd000a3b2a173ba001475d30c7e8002745b3)) (.node (.leaf 0x4d3cd334507ccd8e33268fcc852b30c9dcbe31b2e619cad39f295a3c9d74b275d1c8f0a72367ec8d38322fa0c7947b1ae46c6b49b1a558c668b718ce2c61ed7167d2c59f4715137c445930b7bec221db08875c2133707be6c1a64706932c1a4c70618dc00a12feef2bfaa56fe2c2bf2d46fc872becc66faebabe5deaf860abde5a2f7967bdc65af66d4bcb43ef1ccabc643aeeae8bb5792eba1ebad882ea900ba5ed2e97b3ba3c36e8877b9a63ae5c6796) (.leaf 0x0))) (.node (.node (.leaf 0x4b1dcad8ca93ca52c962c941c8cec86fc85cc7dcc7dbc7cfc6b8c66ec5f0c5ecc5d7c5abc524c4cac4c0c449c442c3fbc3c7c3c2c377c368c367c359c2e9c2d2c2d1c2aec2a8c277c15ec158c097c073c052c047c020bfe7bfb0bfa5bf8abf89bf4dbeeabebabe9fbe9cbe99be7bbe76be1bbe0dbe03bdf5bdd7bd7abce6bc7d90) (.leaf 0x0)) (.node (.leaf 0x6bc19c96ebc19c95e82f4397e80828fce666668ae5b56f1ee5b5604ee5b5604de01dfaa8e00017d3e000156ce000156bdb707879da9cb568da9cb567da9cad10da8b7762d9a6716cd586ce6ad586ce69d586bf3ad3951370d1d5a349d0b9e70ed0b9e70dd0b9e051cff7acb7cf83ce0fcebe148fcc31fc94cc31fc93cc31fa0fcb25cffec922a2b8c7eb392ac7eb3929c7eb31e6c7eb31e5c3e1f896c3e1f895c3e1f0fbc30c4fe4c2ae6585c257d2d2c246b04ac18d31a5c012879ec012879dc01283d2be17d561bc79fcf2bc79fcf1bc79e945bbc44e9ebbc14adbbb74b7dcbb169c8fba8d8318b9d1635ab914fe86b914fe85b914faf6b8f71d7bb8124788a0) (.leaf 0x0)))) (.node (.node (.node (.leaf 0x42e70a7c227076c1cf062c173044c0fb03bc0d3016c05300ec036fffbfcefe9bf3afccbef6fbabea2fa5be1ef65bd8ef62bd76f50bc7af09bc02ef0bbb6ed9bb4eecfbb12ebebae2e7cb9e6e70b96ee5ab932e46b902e27b896e22b85ae15b832e04b7eede2b77edc8b706db5b69eda38e) (.leaf 0x6000000000002b74e000000000002b73da9ca5000000d8a8da9ca5000000d8a7da9ca500000008e5d586ba0000004fe0d586ba0000001794d586ba0000001793d0b9dd000000c10bd0b9dd0000002d00d0b9dd0000002cffcc31fa00000046e6cc31fa00000046e5cc31fa00000020a6c7eb3000000068d0c7eb3000000068cfc7eb3000000033b7c3e1da0000003df2c3e1da000000263ac3e1da0000002639c0128300000071cac01283000000069cc01283000000069bbc79e60000004faabc79e60000004fa9bc79e6000000383ab914fa000001148ab914fa0000011489b914fa0000007254b5e0ce0000008730b5e0ce000000872fb5e0ce0000007d46b2daad0000005d27b2daad0000002a66b2daad0000002a65b0000000000015bab000000000001560b00000000000155fad4e528000006c54ad4e52800000089aad4e528000000899aac35d0000005100aac35d00000050ffaac35d0000000bcaa85cee8000007ce0a85cee8000007cdfa85cee8000001680a618fd0000002373a618fd00000009a2a618fd00000009a1a3f5980000003468a3f5980000001e36a3f5980000001e35a1f0ed000000131da1f0ed00000009a2a1f0ed00000009a1a00941800000034ea0094180000001b0a0094180000001af9e3cf300000038ca9e3cf300000038c99e3cf300000027d59c8a7d0000008a459c8a7d00000054b4c0)) (.node (.leaf 0x6d6c88fb17d7debca1d7ace87deadb3c7a21d24e82a4c39cab80e72adff9ab0e0e4ada5b8fb4c9e3cad2b8a33dae18692f8512f4e144bcf829c9fdee49537b4d0edde43ef73b986dc340d76ed9f8dbb67df6dc178db4769b64d903d8771b3606097d7da1475e77ddd79add359dfb6d677ed7558e21d48c6ff500c7ed39bccb4a6d0ed186eb3461babd0741433fe410cf4550f378a4ccd87e97356353cd576df338078cce01df30fe14cad1f472ab651c96ebd3221e90c87d43321f50bc6a210f14eee0c458db311636bc3e6edb0e31ef9a) (.leaf 0x0))) (.node (.node (.leaf 0x6c677b0daebbf7ad98eaf2faac8ea4afa7f6e9fc3a4b3e8d87a0b8e82dfa082e7c379d33e5543953be533392b7e467790aae420f8e55e35338c5ae31678c20e2c638a92e25d78947e1ac3861de15f37ff3df19f7bf7decbb7918dd7cb75f1dcef77105dc37f6ff8dbca76f22dba936e53dac87679ad99ab62b1d827b609dd721f5ab3d62a757acd55535414d4f5353b692) (.leaf 0x0)) (.node (.leaf 0x4012831085de3cf300d6af1e79806b378f3cc007bbc04b52b555d5cd0d0aa2e453e8e0597229f4702bb914fa11c5dbb9f8e2bd6db6db6e0b76bc19c0b1cb5e0ce00ff5af067007f6cb6ab428bd65b55a145db2daad04d1583060c1852c00000915160000048a7b0000010ec57c4b2a6696bc9e9ae9af5a9ca505dcad4e5282edd6a729400daac372cccdb5586ba0477aac35d010e5561ae8086ea9f054655954c6b70969aa4da87dcdd49d42815dea25dccce1550fd01a0c9a85cee9617542e774b0b6a173ba0a274f41c614dea65b4ccd24d30c7e8c7529863f463a74c31fa1e00a3f5982cd651facc166ae8fd6601d2347b690f1bea276c993fcd1219f115e687c3b42d7943e1da16bba1f0ed00b5d0f6db3fe9e824e5087f14012831086a00941845f5004a0c22f67fde589a073f3d4cdc7d9e8dd98c7ccf38cb3385678f3cc08a13c79e6044fa9) (.leaf 0x0))))) (.node (.node (.node (.node (.leaf 0x6deedbed5ed1ec6ec5ec3ec0ebceaae9fe9ee96e95e90e89e81e80e7de78e75e72e71e63e5de5ce5ae59e4ee4ae48e3be36e30e2fe2de08e05e03dfddfadf4df0deede7ddcddbdc6dc4dbddb7db2daedabda8da3d96d91d8dd8ad81d79d78d768c) (.leaf 0x6bc19c000027e0f5e0ce0000057b796d56800008e21cb6ab40000470fe5b55a00000b77f0000000000c363800000000061afc00000000011c7db54c333333699ed4e5280000b0136a729400001cc9b5394a00000e63d586ba0000100e6ac35d00000806f561ae8000021e5a173ba0000caced0b9dd00006566e85cee80000a7af30c7e8000077899863f4000013eccc31fa000009f5e3f59800001d41b1facc00000ea0b8fd6600000079bc3e1da000035a061f0ed00001acff0f8768000027df8025060000751bc012830000057f600941800002bf6f1e798000052a578f3cc00002951bc79e600001063dc8a7d000039f62e453e80001cfaf7229f4000006b7b9047c000000525af06700001948ad783380000ca436bc19c000027e1b2daad000023b8596d56800011dbecb6ab4000047116000000000186cb0000000000a11580000000005086b5394a000047b95a9ca5000023dbad4e52800003995561ae80000403aab0d7400000b7d5586ba000005bda85cee80005181542e77400028c06a173ba0000cacf4c37f9435e5102a618fd00002529530c7e8000129469863f4000013ed4c31fa000009f5a5f611f246badfd2399a740da74528fd6600000750747eb3000001bccb9)) (.node (.leaf 0x541544d27205d24633d21d84d111eed0cf88d08953d08952d07cbad077e6cf87b6cf87b5ce63cbcd4a35cceed8cbee5ccb08a2cb018ccb018bca0aa1c9fb20c95314c8d9fac8d382c836c2c797abc7947ac70bacc6c170c6c16fc6b49ac64afbc63fc4c5a08bc38186c38185c36655c2c396c2c395c1ea19c13046c08b97bffb25bfa5b4bef748bef747bef085bec1c6bdd7c6bd9c01bd1081bd0ab7bc3251bc0267bbfc0fbba245bb937fbb5d94bb5d93ba9133b9c02fb89721b7fc0eb7fc0d98) (.leaf 0x0))) (.node (.node (.leaf 0x52d6e91fb485da290d0f0e8503427fa088cff6e7a5b3b1f9d8eceade74b3394f9c8ccdf0e6c4f35f59aebcd6ce6a0f34ff994bcc66662e3316f9875cbf365ddb2ea59717cb61e58a72be395c0ca71e505b280b93fbc9c964d1f25479282c940e461b21758ec1c6aee35231a738cf0c6416304f174f8b8ec5ab62d5716778b2ec4c76259f12b7894c91) (.leaf 0x0)) (.node (.leaf 0x600001017da9ca569cda9ca5366da9ca5365da827800dd90958abcd8c56a42ed586bb4afd586ba528d586ba527d0b9ddec4d0b9ddec3d0b9dd879cf14814fbce58d1392cc31fb22dcc31fab0acc31fab09cbb1d6e0fc7eb30bdcc7eb30bdbc7eb30051c6981642dc4e379cfac3e1daf03c3e1da2eec3e1da2edc360617d1c2ee2d943c2b4ae528c01283465c01283030c0128302fbc79e665dbc79e6054bc79e6053bb93e7999bb8775954b9acd5e8ab914fb566b914fb565b914fb389b5e0ce6d8b5e0ce426b5e0ce425b563ac63fb49b35427b30a4a0f6b2daad741b2daad096b2daad095b22bfc563b1c713b9db15fc7359b02127f45b000019f2b0000114cb0000114baf6763a07ad6636b3fad4e54198ad4e54197ad4e529b3ac59e8a27a4) (.leaf 0x0)))) (.node (.node (.node (.leaf 0x438d87170da61abc33786670b4e144c27384ab079e0e5c17b82cb04fe084c0f981ef02f6048c0438062ffa5fc5bf657dfefb5df61be777b92f645ebdbd757ae6f50de7bbcb57912f1c5e32bc437802effddebbbb7773eee25db8bb3975faeb55d66ba877456e80dcf5b9af7336e655cc5b94d7246e475c808f) (.leaf 0x0)) (.node (.leaf 0x53014d8e885c823431882b9fef4aecff7a56e7cd376f37595659a8c9c8ccb69ab663493ab30aedb796ca3eccb651f5e4f171cb26eee01924a5dac87d992e43eaef72029f6b8e2aa10c715507e323eb3f14906738a42afac3ebd7fe1cc822f0ddc5e1860a9a2c3054d0e181a1f704def098012daebfd71a35f984f22fcc278f7e47a7abe2ed1b5f0bd946f24365b78bfca0bb9380b5dc9c056eaac4ef742b078b91fae4dc76142ee3aa9a571d1f79b8d7cbbdc560d8ee0ad7117056b87b75a0cfdaf18bbed6abc4569eb326b4f5992da63bdaacee156966d647bb36954d599a459ecaccdb16537eb49d) (.leaf 0x0))) (.node (.node (.leaf 0x53454d30e8d30e7d2899d1938d12e2d063ad031bcfcdacf92ecf0d4cea52ce5eece5edcdda5cc23fcb950cb58acb41acadaeca6a3ca034ca033c99e2c9839c9638c8bf1c7949c5cf0c5cefc57b6c4c6dc36a3c349fc2f77c2618c2617c1d7ec1cc0c1832c131ec111dc0bd1c0a84c06f5c023fbfc72bf21cbf1e8bf1b8bef3abed5abed59beaa4be3abbdc89bdaf7bd841bd4d2bd478bcc0cbc36fbc323bbf9194) (.leaf 0x0)) (.node (.leaf 0x43e1da02f59b0f87680bd65c3e1da00a2030252c333488c0128302566b004a0c09599c0128300075ef1e798026d0bc79e6009b3ef1e79800ecab914fa01342ae453e804d09b914fa0000aae037d043e94b5e0ce004ffad78338013fdb5e0ce001a96cb6ab401f32b2daad007cc6cb6ab400879b2d34f0ca23ac6071f9953bb0000000f8d2c0000003e33b000000099dabf9115555abad4e52801fcab5394a007f1ad4e5280168eab0d74019b9aac35d001d2aab0d7400749aa8102fd5f66a173ba02808a85cee8094e2a173ba02537a751b101767e9863f401b4ea618fd006d369863f4004bfa539e7d35a9691d73e72d0ca434300001568fd660008caa3f598000f4a8fd660003d1a2539230e67e87c3b405eb3a1f0ed00277a87c3b4009dda1ef20c9c6428798f37eb3da1ded862cd8286d58d93e7ca0e08af8b0ba834faa64ccfa0ba4049788a8129619ae8da00941812b368025060109ea0094180427679eead5461a9e6b9137fb1a78f3cc0487eae) (.leaf 0x0))))))) (.node (.node (.node (.node (.node (.node (.leaf 0x59f62d7b59d5752d434ad2746d0f41d033bcd734ccb2fcb32bca325c831dc7319c5b11c3b05c12febeef9bd6f3bbee9b9ee6b92e0b76dbb62d7b4ad1b32c8b1ac2afebdaeab7aceb0abaadaa2a5a7a9c8a) (.leaf 0x4c31fa00033ab30c7e8000ce9c9b92be2be2c71facc00030a2c7eb30000c2871facc0000a5cc3e1da00159f30f876800567bc3e1da0002817004a0c002994c01283000a64f004a0c0009aebd60305494032f1e79800269abc79e60009a66f1e798001ce9b914fa000cacae453e80032b1b914fa00082beda48a4154525b5e0ce000a3e2d78338000936b5e0ce00024d6d7833800060fb3dd9b380e92accccccccccfbb2daad0009176cb6ab400157eb2daad00055f6c00000003d62b00000000f586c0000000109bad4e5280078c2b5394a001bc0ad4e528006efeb4c4ea425dd4acfd8a22721feab0d74001d2eaac35d00074b6ab0d74000459a85cee80051daa173ba000d56a85cee80035569879ed25e6aea618fd000277a9863f40009dda618fd00019d68fd66000825ca3f598002096e8fd660001851a235e40000c8687c3b4002b3ea1f0ed000612287c3b4001847a00941800c0aa802506003029a00941800532a78f3cc0033de9e3cf3000cf7678f3cc00134d9e1dd5be80e1e7229f4003b949c8a7d000ee4e7229f4001959b2)) (.node (.leaf 0x6fd4ef785f7bbf2ddc500ee27ff65e83ae063d52d3e8d6a745ff3a1307d083fe835673f01b9f80bce99ce475cf236d390571c588fe23f7711fb787393c1575e02d36fd7177cb97bc7b9dda31eeb3db747f3b94badca5cee47876a293b32e9d8ac26c44f75f46faed68d76b3ebb00b5b9adabc8ad572fea987b51eada8588d3aed69846f4bed3a575bd28996944c744f61a1e56d07fde7d3cb393c39bf15cddd666ed2b376939b82695) (.leaf 0x0))) (.node (.node (.leaf 0x78a1f10be20fc1ef7e1ebf7d767a92f42de7e7ceaf9abf2f5e5c7cacf94df27fe487c81f87ff0ede1cbbfd77daef17dc77b3d764bec73d8bfb0c75deeb89d60baa1f4e0e989d307a5274a3e90bd1c3a15f425e845cfcb9eaf3b7e6c5cc8396972abe54dca9794bf290e4f7c9279237233e421c8078d071828f) (.leaf 0x0)) (.node (.leaf 0x6bc1a051d783409faf06725f5d8636ceaac78abd31bd5479b591ee72dab76ee5b56edbcb6ac09f913277c71d0323ee2e043b3c000343b8000686f0000ab6de38ffe5ba6ba6336c41ed46d4e6a38da9cd46fb5396ad3632022fec4cfb78d86a58afb0bc80c3608a6846b24e893d586d045ab0da087561b39aea5708f1d29e56fba224879b43e5b84e85ed900d0b9e70fa173cde342e79bbe6503778cc31fc959863f85330c7f09e5f784d9c90591c990faa4c31fad14363f5a285c7eb31e78e8f40d317137c2e2c212e4c55b36c189add073135ba0de1f0fc4bc340be5382c253eb039c9b360739365c012879f7c8d38faf4c3c115e9878219f) (.leaf 0x0)))) (.node (.node (.node (.leaf 0x6cdf65faf3d64eae755baabd44e9f74f7a4dd1ae8bf45ba21d08e8174079fdcf6e76f3639abcc0e5e72b7951c98e46f22b8f5c72e3671af8c1c59e29f0ff87dc3be126feb7f3bf4df86fab7bfbcfde56f1b77bbb1dd76e83723b84dbb6dc36dbb6cdb0ed5f6a9b4f8d) (.leaf 0x7229f400000152cfc823e000000087aebc19c000001654baf0670000005951ebc19c0000010e6396d568000004e3ce5b55a00000138ef96d568000001533e0000000000199cb800000000006671e000000000002ac36a7294000000f0cda9ca50000003c2f6a729400000044dd586ba000000a203561ae8000001ed8d586ba0000007b5f42e77400000598ed0b9dd000001663742e774000003e70cc31fa000001e34b30c7e80000078d1cc31fa00000013471facc0000006d56c7eb30000001b5571facc0000000f1bc46bc80000003fe70f8768000003b6ac3e1da000000eda70f87680000004d1c01283000002b6fb004a0c00000adbdc012830000000362f1e79800000371abc79e6000000dc66f1e798000001c65b914fa0000013c22e453e8000004f07b914fa000000a96ad78338000004c62b5e0ce0000013186d78338000002ca9b2daad0000009c7acb6ab4000000876b2daad00000021d6c00000000009078b0000000000241dec00000000003339b00000000000cce2b5394a00000f216ad4e52800003c856b5394a000000786aac35d0000005e3aab0d7400000178daac35d0000003db2a173ba0000065eea85cee80000197b6a173ba000002cc7a618fd000000f1a69863f4000000312a618fd0000000c468fd6600000048f6a3f59800000123d68fd6600000036abbe)) (.node (.leaf 0x4322a2f0b1c4cc1967a70655d5c171167052064c0b399b020827c0709bb01c26dbff43eeff6567bf070d6fac3f8bd8c9f2f435a1bce331af31941bcc17baf305edbca90aef266debc53272f14397bc02722ee9e6cbb5d182eb5d10ba07c66e64cd2b9863b6e526ccb949b2ee4e7d1b8ec19ee0ae3db781712dd58ceb6b644ad82258b603ed2d80fb3b56d9e2d249e2b40babace55c0b333412cbc448b2f111ecaa589b1de3a2c710bab1b697ac3d623b0a25eac163c4b05393ec0ee0ab0078dac01e35b004ebebf5e36afcf0e6bc495d9a) (.leaf 0x0))) (.node (.node (.leaf 0x5499f5183d3ee34e4fd38474d84d360f4915d179b44ccd06134069d001b3f04cf83f3d39cf1733b1ecec773a78ce99339f7ce6b73884cd83b35d4cd73334a0cc89b3199cc3c72e51cb75f2bd3cabd729c6ca7172774c9a0f2678c95cf2483c8d5320e7c813b1d87c64131903c626b1781c54d70e87c380f0cfdc2ba30abec2abb0974c25cf0917c23ab0839c203b070d92) (.leaf 0x0)) (.node (.leaf 0x78f3cc035bea819999abc911456f1f914fa3816f229f41411e453e8281fc00baaf87f6ef9dd616ebc19c0979d7833812efaf067007ff2daad1356e5b55a26abcb6ab428bf875bcb9acf037a22222e0000048a9c000001fb38000003f5ee2110965dda9ca5126db5394a24d76a72941776ac35d2fd0d586ba5f9fab0d74043b5140164e9685cee9617d0b9dd03e5a173ba07c73fe08613ee618fd18eacc31fa2d019863f459ff2cd27bfc1e4ce4cc67dc91659771f90c110bdaf1fc36bca3e3f5982cd6c7eb3016698fd6602ccf1c4629221e1f0ed1a9ac3e1da353387c3b42d7b0f38f019b614f2cb1bcc0ec19d13b8025063783004a0c6efe00941845fbe950ae69178f3cc7f52f1e798fe9de3cf30228bc79e6044f76ce00003ee453e82825c8a7d032ab914fa06536bc19c154ad783382a8daf067025ea7) (.leaf 0x0))))) (.node (.node (.node (.node (.leaf 0x573d72d6cd67d60d5ed5ad55d4fd4cd4bd49d45d42d40d3fd3dd37d33d31d30d2bd1ed1cd18d10d0fcfbcfacf7cf5cf1cecce3cd4cd1ccdcc7cc4cc2cbbcb8cafcaccaaca7ca6c9ac97c92c91c8ec83c82c7cc77c74c70c6ec6dc61c5fc5ec568c) (.leaf 0x47eb3000001bcbc64824865bf6e0c3e1da000048e4c3e1da000048e3c3e1da000035a0c1e608a60dd81ec186f97dd49c3ac0128300000c00c0128300000bffc012830000057fc012830000057ebc79e600002dd2bc79e600002dd1bc79e6000014a9bc79e6000014a8b914fa000073ecb914fa00000b52b914fa00000b51b63e966666668ab5e0ce00003291b5e0ce00001ce0b5e0ce00001cdfb2daad00006846b2daad00006845b2daad000023b8b2845aca6b2a5db0000000000af2b0000000000af1b0000000000a11ad4e52800027e4ad4e52800027e3ad4e52800011eeab0159999999c1aac35d00002c6aaac35d00002c69aac35d000002dfa85cee800057b4a85cee800057b3a85cee80005181a857fd54e37b41a618fd0000b022a618fd0000b021a618fd00002529a51c18e7ac98eba3f598000177a8a3f598000177a7a3f59800000de6a1f0ed00002472a1f0ed00001050a1f0ed0000104fa0094180000eb2a0094180000eb1a00941800006009ed995d6bfb2739e3cf300005cbe9e3cf300005cbd9e3cf3000016e99c8a7d000005a99c8a7d000005a89c8a7d000005829c8a7d000005819b65c92492494c9af06700000e709af06700000e6fb8)) (.node (.leaf 0x6f74ffdd1c63b5bb1f696baeb046bd56c57a66a074cd3fe8ec09ccf44396b4ff294c0e49fedc7255b8e4aaf18af1e2e71dc5b1a38957a70d06bdf4473be4a877b7fbef6ff6dece89bd06ef79c29eef2c6dde58bbb4beb756336e9f83dcdbc9b90feb6ac83ecb9ecd8f8cdb10dcb621b8ebfde5d7ddadae93ef5c7396b2dcbd54b97a97973515e5e9d528d378b9a6f16f4b06f694459d15a79a2225343e626833c8d06047a0116f3e335e7c3dbcec5359d8a673a378e7130897) (.leaf 0x0))) (.node (.node (.leaf 0x44886234711298841c3c361ba30d9b866ac2e5615730ab784c9c25d612cf08958375c12f6096703a3819cc061e029700b18051bfa55fd26fe577eb6bf4c5f556f9117bf8bdd8deb32f2ed78d2bc1e5e0eeef4d7793bb98ddb16ed5b7674bb35dd842ebdf7598bab15d066e75573a9b9a3dcb26e40b71ffb8bf5c432e1ef70e8b850dc0f6e045701391) (.leaf 0x0)) (.node (.leaf 0x587dc04fdab0d74a53561ae84e6ac35d09bd1d6a6c17a173bbd8b42e7746f685cee8ddcd7b21d919863fdd2330c7fba3e618fd585c92fd7f0b924098f4b1facc42363f598845c7eb30bdd8d302c85b120608b8e1f0ed924c3e1db24787c3b45df0ac60537e0104d9f7c01283fc1802507f7f004a0c0c5ff50fd56bfbeb9ba77efad391af1e79fd15e3cf3fa1bc79e60557364d712ae5a0137cdca1f590db914fb5677229f458ae453e8b0dc22bce77b755e90fd6dc68a13ed8ec6cd2db04aa800b5e0ce4456bc19c886d7833909daab1e2acb5286f02369e042ecad0410095d986dd5dab2dab153d65b562a76cb6ab425d95a5828fb1a4696d962bce04d6c50a41d7d848e6a0cb017805c160000271ac00004e2d800008a6a3) (.leaf 0x0)))) (.node (.node (.node (.leaf 0x71ffc6bf193c53f11fbf8eebbba2edc7b5ced5fb36ecd7b1dec0badbeb33abbeae3ab7ea77a8bea13a78e94ba2ae8379d6e6ff9afe60f97ce5e7965e55b953e53393de4bb92ce42b904e3ef8f6e2db8a2e273890e21387ee1f7872e06f806dfdb7e8df9f7d9df577d2df077bade8b7948e) (.leaf 0x5a9ca50000000c69cda9ca50000000c69bd586ba00000006360c4)) (.node (.leaf 0x653304ce48ed05e3dcb5ae3dcb59e162bb1df69ca6de8a941de26c9cde26c9bdd7f6bedcd2858dc35d21dc146bedbeff08db24fbfdadf57dda5f559d9f5d67d8c6140d8c613fd875191d56e051d4d1025d4d1024d454ea3d3b297ed3b297dd27175cd21941ed0c620acff7a57cee96eecee96edcecd17ccebb668cd6b72dcd10870ccb7091cb893ebcb651f6ca6b527ca677b6ca677b5c8a53adc792c34c715508c6de259c626642c626641c60f065c5ee3ecc582536c559ba9c4d5390c3da546c3a5b23c3054d1c223658c223657c186f4dc170ba5bf309e4be688aabe5b94e9c) (.leaf 0x0))) (.node (.node (.leaf 0x773e1ed747dac97b591f61e3ead2fd591fa6b6f4aa7e9433d10ef9d3bf37c3e5f3bcb8cf9245eff25dfe47bbf2f76b3edfb7d86d7b0c47603beb8d9d65c3aaf8f50d9e9fc1d3f7fa7b17400be7a99cec5b9886f2b0ae4675c8ce7911ef1cb9e2d2fc4eff894ff0f98e16c3c24337d456f8d1df19dbe3377599ee72bdcd97b9b2b71ee6dbd6dacd9b541b69c1ecf34d9e67b3c8b666aecc0793) (.leaf 0x0)) (.node (.leaf 0x78f3cc0487df8f3cc01368f229f4034e6f229f4034e5f229f402685ebc19c061daebc19c061d9ebc19c009ffe80ac408551e5b55a01296e5b55a01295e5b55a00f99e57aa000168e4a2de2035ae0000002502e0000002501e0000001f1ada9ca503768da9ca503767da9ca5003f9d7447fca6dad586ba01cf8d586ba01cf7d586ba003a5d0b9dd03ed0d0b9dd03ecfd0b9dd0129ccecb1a7a843cc31fa00da7cc31fa00c8acc31fa00c89c8686000024c7eb3002586c7eb3002585c7eb30001e9c651ba91fa8c3e1da00870c3e1da0086fc3e1da004efc012830afdac012830afd9c012830084fbc79e60243fbc79e6000eabc79e6000e9bb1be8ba2eab914fa01a73b914fa011cab914fa011c9b7ba7f3967fb5e0ce030edb5e0ce000c0b5e0ce000bfb4ed0e588dbb2daad04d1cb2daad04d1bb2daad0094bb0d06ebdd98b02271d305eb0000001281b0000000972b0000000971ae4a32419bfad4e5285d72ac) (.leaf 0x0)))))) (.node (.node (.node (.node (.node (.leaf 0x65bcab94f26e49c8f9071ee2fc4787f0be11c1b81efddf3bcf76eeadd1b9f72ee4dbfb676b6d5da7b3f666cad93b1f606bbd65abb55ea8d2fa5349e8dd17a2b44685d09a073fe7eceb9c335667ccd98f3065ecb195328e4e8b) (.leaf 0x47eb300001507e3f5980000a83b1facc000022c98fd6600001163c3e1da000148561f0ed0000a4270f87680001f3384e2d135a656cc094b0cccd4f36009418001651b004a0c000b28b8025060000c5abc79e60000bc45e3cf300005e1ef1e79800006617229f40006bbeb914fa00035dedc8a7d0000ea0ed7833800060fd6bc19c000307db5e0ce00005075a44795aed00d2cb6ab4000503565b55a0000c7eb2daad000063ed8000000009a22c000000004d0f6000000001c1aaf1dfa2587d55d6a7294000ecbab5394a000765b5a9ca5000075caac35d00011c2d561ae80007d42ab0d740003e9f50b9dd0005a54a85cee8002d29d42e774000996e9b28cdb6dc1454c31fa0009a56a618fd0004d2ad30c7e800001a68fd660000a3b147eb3000051d7a3f598000045950f876800088e287c3b4000446f43e1da0001485a009418001651d004a0c000a63a802506000531b3c79e60000bc49e3cf300005164f1e79800028ae7229f40006bbf3914fa000147c9c8a7d0000a3dcd7833800170ba6bc19c000b85b35e0ce000183f9af0670000c1f4d3ed66081a8a665b55a0004e3d32daad000271db5)) (.node (.leaf 0x6b6a9fabcb8e99a83a4a17e8bfe3a2ff7e7e42f9d436e6755395beee4c67792b78e41dff8e7d8e392af8d527e2c47b8b11de2c3577f406dfae6f7e44fdf4a3b7c2fbdec2d777963ddb94f75a3add2c7b747f2dd1fc7747ecdd1bc3728ffdc6ab36f215dbaadb6884ed9810f656fbd91587621b9d880b35f46ed7d1b75e4fbd76a735917ad5c6e3567b9d4bc9350b0cd378bb4c117d2fb4b4bed1d1ad7344b8acec537393c2ce4f073869ccde6df3733c96) (.leaf 0x0))) (.node (.node (.leaf 0x5c7cdc7bdbe5dbc8db59dab7da7bd9e2d98ed8f2d898d883d874d7bad7a7d77ed72cd6f3d69fd678d5f8d5ebd535d526d4c9d49cd49bd498d44bd41bd3dcd3d8d387d328d29dd29ad24dd211d180d0e2d0e1d0c6d0a0cff2ceadcde2cddecdd0cd75cd5bcd3fcce6cce5cc98cc64cc5ccc53cc37cc14cc0acbd2cba8cba1cb1e90) (.leaf 0x0)) (.node (.leaf 0x6bc19c88f5778bb8fa7ea46ebce6ce148e5b56f1e72dab78ef96d58a9fc5d28e05e273916f70000be9b80005f4bc00004e3dfa40b376f5f18c2f6a72b441b5395a1fda9ca6f9eac35f9d3561afce7ab0d7478d148d135685cf073b42e78145a173c0a1cf5ce9bfe7194eeab336a95cf98f35784cc31fb596618fd07b30c7e83b96c758d3c96bb9a1e3f59c9531face4a78fd660a2c7320f12e2a48aaa7133bd70d88edd8bec3e1f0fb61f0f87d70f877afd87c3bd7dc30b335be13f00e570847d2c5809716a0c02c3545e00941e93004a0f478025061bbc79ed81de3cf4a2af1e7a5137842581abbc44e9edd8b4e47ee577acf7722a01a1b914faf65c8a7d7aed94c18416bc19e34a1) (.leaf 0x0)))) (.node (.node (.node (.leaf 0x4f733cdcf2b3b9cebf3aacdeb377cdbb365cd93359cd37332ccb331acc4f30acc0b2fccbef2f0cb1b2b9ca8729eca63283ca0326fc99b233c89b20cc82f1f1c7bb1e2c74f1cac6d71a9c68b19ac66715bc54714fc50f131c49711cc44b110c4370fac3e30f4c3bb0ebc38f0e0c32f0ca8e) (.leaf 0x50b9dd00000033bf742e7740000001ed8d0b9dd00000007b5f30c7e80000009e1ccc31fa0000002786f30c7e800000084a8c7eb300000001273b1facc0000000279cc7eb3000000009e6f0f87680000011220c3e1da0000004487f0f87680000001f6bc012830000000f04b004a0c0000003c11c0128300000000a9af1e7980000000dbfbc79e6000000005d2f1e7980000000173b914fa0000002458ae453e80000009161b914fa00000015c02d7833800000014eeb5e0ce000000053b6d783380000000669b2daad000000766e2cb6ab4000001d9b7b2daad0000000a8aac000000000015f84b0000000000057e0ec000000000001791ad4e528000001f96ab5394a00000011caad4e5280000004726ab0d740000009fc0aac35d00000027efeab0d7400000032dfa85cee8000006085aa173ba0000018215a85cee80000003db29863f40000004f0ea618fd000000105329863f4000000414ba3f59800000019dba8fd660000000676da3f59800000004f3a87c3b40000008910a1f0ed0000001ef9287c3b40000007be3a0094180000038e52802506000000e393a009418000000782678f3cc00000070749e3cf30000001c1ce78f3cc00000000ba9c8a7d000000392a27229f4000000e4a79c8a7d000000122c66bc19c000000fa8c9af0670000003ea2e6bc19c0000000a77996d568000003b37265b55a000000ba4e996d568000002e936600000000000afc2c2)) (.node (.leaf 0x4f9f75d9dd564f3ba5bbe6f1498cde292f9b396c3356353e6937e7cd2110199d838330c98a655498cca677b7945aabb25baf464b75e7c8a53ad910f4871de2bf632ea62c6266438bade6314eee0629ddbfc4e2ded88823eb0e96c8e1816edc302c9b849011f088d9660ece59c148191829031f012e2d60153edbf8d6d97e74926fce7c2df3f5febe5b94f7cb729af6327c5ec64f7bc8ed8378d6972f136b35e0e9b4bb26b4f764bc8aeb4624dd656c5ba07c65740f8c6e6416e5c66137b8cae157176116e2d5995c1dfd5b7835336edd256dd58cedb5b2249b) (.leaf 0x0))) (.node (.node (.leaf 0x4496b89067111661b37c35d185caf09fc6130cc21f983b83076160d54c1a7182d7305ade097bc0f45817a30295e0463c04877f92efec25f901bed5b7d486fa07df22fbe1537c0caf7055edf8bdbef7b79af66d5ec20bcd8d78fb2f176de210bb7af76b26e9a05d33fba3257443ae5c65c965b8dbb717c2e22edc098b7f936fd5adf6fdb8a9b714d6e296dbe2db5e2b6b476d17ed9dedb1e293) (.leaf 0x0)) (.node (.leaf 0x4c31fa04eff2674a29d00c7eb30073b31facc01cebc7eb300148b0f8768108cc3e1da0422f0f87680672c18269aaed7049ca10fe2c0e270a5bd3004a0c453cc01283114ef004a0c0e8bbdc2412168af1e7980321bc79e6003daf1e79800f5ba949507516e453e84716b914fa11c56e453e807dab5e0ce058e2d783381637b5e0ce01742d7833805cfb44a139bcbecef99f80f1b2daad04d12cb6ab41343b2daad01c82c68259b493b0000010ec2c0000043afb0000008c42bd08c7b6d3ad4e52805bab5394a006cad4e52801aeb343249d0aabb843282f2aec0680682aac35d04d5aab0d7408eeaac35d023b6a936a1f737aa26f0f99eaa173ba0b25a85cee8289aa173ba0a25a618fd0f0029863f43bffa618fd04c3a979682ceb8a4204315d5a8fd6601d22a3f598074868fd6600e76a1f0ed0211a87c3b402d6a1f0ed00b568576f2c2b7a0094188a7a802506210caa) (.leaf 0x0))))) (.node (.node (.node (.node (.leaf 0x458e28f12d88ac3f61e30e7858c2be14b0a384ec1ee0f3073834c14607b025807bff5ff6fe97ecbf4df76fb57d9beb5f4ef957bfbd4de9ef43783bbbdddaedb76abb45d72e95747b9f5ceae7172eb965caee4b71db89dc42e1d70bb825bfadf36f3b795ba6dc96e38d) (.leaf 0x50b9dd00001e5b7a173ba000006def30c7e80000f5556618fd00001eaa9cc31fa0000057af8fd66000000a02f1facc0000001da63f5980000003b3c3e1da00001d0c587c3b400003a1870f87680000048c600941800008b7ac012830000116f3802506000006a16f1e79800001651de3cf3000000336bc79e600000066b7229f40000044eae453e80000089cdc8a7d000000207b5e0ce0000057b56bc19c00000af66d78338000006e7596d56800002ddeb2daad000005bbb65b55a000007166c00000000016aa58000000000238eb0000000000471b5a9ca500002194ab5394a00002c0456a729400005807aac35d0000043c95586ba00000878eab0d74000002e6d42e7740000796ea85cee80000f2db50b9dd000014f5aa173ba000029ead34c0cf359c0275a618fd00001eaab4c31fa00001de229863f400003bc3d3017eaaaaaaafea3f598000001e6d47eb30000003cd68fd660000000ed5192b0fac687e17a1f0ed00000e86343e1da000009f7a87c3b4000013eed02081999999a89a0094180001d46d40128300003a8d6802506000022decf34655555556389e3cf300000831d3c79e600001063678f3cc000000cdce453e800000d6e9c8a7d000001adb3914fa0000022766c9ad1a3468d24cd7833800004fc2bb)) (.node (.leaf 0x7d4162fcfd7ffcba5efb424dfb233dfa0139f982f7f8dea4f89e52f804cef804cdf7800ef5076df37360f29366f2361af195c2f15efef12e42f12e41efe9d9efd520ee6d3eec07daebfb98eb7f5aeab62aeab629e9ef00e6d4d6e65b52e5f8a1e5e224e58ce5e54171e4ada5e49fece49febe1e7cee063bde00f1be009d7df3159df0b3bdef569dedfeededfeddca3fedb5c2fda91b9d973d8d973d7d91e01d8b0ead82d7dd71ce5d674a6d63a02d56ae8d532abd4f63cd45ca8d45796d4579598) (.leaf 0x0))) (.node (.node (.leaf 0x6896f423fa0cbd05ce82373eff9945cbd8e56172b079513ca61e3bef1ce38e6fc6abe316f180f8895c405e0b87046b8055be8cdee4eef6b77b3bb01dd7cee7ab7249b7c9dab0ed5036a5fb44bd9e26c79363c7b1ccd87eec13f600fafd7d7daeb7a35ba1adbbd6946b49754d5aa69d52aea4075115a84dd3f9e9ebb4f47a6c2d34de99a34c45a5c391) (.leaf 0x0)) (.node (.leaf 0x65b55a0cdf256ad2133849e00047c183060c2e0000101770000080b7800001273bfc88026dda9ca5709ed4e52b4e36a7295a6fab0d7695ed586bb4aeeac35d542755b8105c5a8d06d6cdd0b9dd879685ceec3c742e77613199b378205cc8a4ccd4e618fd916b30c7ec8b39863f401eca4448d086514c3e33f213bae2278fd66093fc7eb3005163f59802871bd2c062d89a141947c3e1daf0361f0ed78170f876861986a9bb45bc10b8fc5d6069e85613024dff28d802507e72c01283465600941a326f6c5d745f78f3cdbd8bc79e665d5e3cf332e6ee4f9e66774182f134b914fb3895c8a7d9c46e453ea0116d54b5afeb5e0ce6d85af06736bed783381f969c1379eeb32446386596d56da4acb6ab5d0565b55ae81b2bd500fcd8c5e69b1ac000067c96000033e3a5) (.leaf 0x0)))) (.node (.node (.node (.leaf 0x52c3a54b4a76949d26da4c3492e8e5d189a28f438e850d09fa07f3f667d2cf879e4b3ad6748ce5f9c1738166a8cce799c331ce610cc1b97b32eee58fcadb950f29f652bca419257247e481c8b990f32166423c8138fdb1f763c4c7878e9b1ce6387c6a98d3b1a36345c67b8c07171e2bbc4d788b30fae1e38f) (.leaf 0x0)) (.node (.leaf 0x44a8154b0faf5fec3ebd7f70dfdeb1c366113f045b79ec0e726cf0025b5cc0096d6efcc4053bef447defa5c068be25ad0ef4c3c11bc5fe502f17f93fbbdde926ea07e5dba79a41ee6c4543b925c9eee433e2bb8ec285ae3b0a15b8cb7f66e2be898b8854d26df6b3bab7d5d2b2df07a23b66478eed991e3ab6223a5ad6abc44b5aaf10ed2afc40b47c8d92cf1cf94b3488936cd080c3b2bd5072ca66098b299825ec9085d1b207f002c709ca9b061876ac167aaeb01d848abed394cafb4e52ebbc87dcaee3ae5eb6a9897ad9615ceb658572ad1e251eb3ebaceacfaeb36abebf98aa68812aa9a2049aa380536a62929a9e) (.leaf 0x0))) (.node (.node (.leaf 0x72704f1715f13dbf130df074cefc29ee280edfb6edfb5edabaed916ed653eb4a8eaf50eae00ead28ea5ade8016e8015e7e03e71dee621be519ee4bffe45e6e253ee253de23f7e1d19e1ce0e1664e1440e0f3fe0b01dfa8cdf6a0dcea0dcd96dcd95dcd78dcd33dca5ddca5cdc5fbdbd0adaf71dabb2da7a4d9c43d9ba1d873ad8256d7ef4d7ef3d7ce0d7782d76b4d72dcd71cdd6c88d5d88d4339d3dc6d396a94) (.leaf 0x0)) (.node (.leaf 0x50b9dd00d189a173ba010c5342e77402189e618fd00360ccc31fa006c179863f400c8eb2b6fcdfb23863f598005274c7eb3000a4e78fd660002ac30f87680288061f0ed0050ffc3e1da002e3383e23bdca7e7004a0c001d76009418003adc012830001037ec84e01a71af64cd2495365e3cf3001d94bc79e6003b2778f3cc0069b6e65c3b542e65cbc29999a68b914fa0073637229f4000152e453e800029db1f4b333368b5e0ce001a956bc19c003526d78338005a4d9fee28b623ab34202666eb765b55a0079d6cb6ab400879596d568010f1b1253b1e5fb5611ae470c982c0000002676580000004cebb000000010b15db90539782ab9b2bf237bcd7108849277ead9d3000010b5a9ca5005d32b5394a005a356a729400b45abc89a9387cf5586ba00cdcaab0d74019b8d561ae802b9ba96c2e2be46f50b9dd014042a173ba02807d42e7740218aa618fd00360d4c31fa0025fa9863f4004bed2c40644f69fa3f59800527547eb300046528fd660008c9d129c918733faf) (.leaf 0x0))))))))

def factorTree:zc := (.node (.node (.node (.node (.node (.node (.node (.leaf (expandFactorLeaf 0x10054488e1108185100a4410803a20c5850c0c188022214c8430804a208403f10b0020cd043200871c10e20098831e10c201d8821005c418b0a09082021822103064c20980428f09314222030420178821006c410805a21508410d0852410c200b88210044410e0831a1042c442060d0041990861007c410e08524104a021460418803220868419108516141030e30208504880c1080262086841080222145841980862210428242060c58410c085221048020c80410a08212106402084041000)) (.leaf (expandFactorLeaf 0x16694410b4b2208502313bc4786841410a42a20d88d140a090838316344438b4222184ec91039c40cd1005440111060429038847a205d8c090830518074428b55a21c5aef10e29368858e20378c090830515834438a69221de8d0b0a0910382154dc410973e24008810e202388282143bc4bdd14323052e2ceb88711aac416f101b4786858504842470bbc620c589910a2f8689f118c44415100b440211c16121080a2d3988515aec458b47220c524f10d64402314222060e29bd880322008a93028712dfc41751039c401716141070e2db28851495c421310144605041810bcf621c5e25116265389426206391102821776c410a20a25978c0b0910302129c441f3103cc70685041c109446222f8806254282420e18588511a2e9d88a173c4410b91a2084e13114e440e5161220622283d88fc220598a0828216964418a7f62085e6110c2d0888215c1c4188456204d8805a201388042200d8a0840b16ab4410b4ae22c5b511162290886162105880422480c14537510e29a48877a342c282420e0c534f13bbc6041010a7ae20851af12edc589041430a1de25ee8a191028617cfc410a38228be891020213b3c40c3101e44065121060426178941a20178a1110302))) (.node (.leaf (expandFactorLeaf 0x1033c4093121040625608821145c418841220840792614221050620b68803a246081c404f1008c401320404248b885135244188516214411d26141210506209b8805a8060c423f106249a885100e470689041410806a20168b0a1028a101fc4013181220504233e8821113c41880be20128d090828b1078c4288a6220841ef104208b8803a282420a08404b100c488c1028807e20158c0a08287103f4402f2210406201c88022484420a18415914323041621da8821029c4011181410514210c88711e3c41082ea20842e310621458821130c428900e2344a0f10c22d08a711304438830220c408114423043823b588a12624410930629441ed10423e988210b6c41081e2201b8b0820210124786050484181899ce21840c9101144881010809a20148a20203103d4402f40306277988b114a44108022302c286440c1841af12e204188082302082c4eeb1162362885104fc404d12104042771887)) (.leaf (expandFactorLeaf 0x0)))) (.node (.node (.leaf (expandFactorLeaf 0x1028c438803e382c408084123106201f893018a10054510841018808a2c246081442bd11a20db88210f6c431b08510ae445880c221440171814122050e205188210cac41881ba20c4683104212a8861053c438835e20c467910e382c486080c424910a2037883119bc410807a200a89082061011c6848810288096214447f10420118b190820390116200c8b0a202061016441080a620c40131a1412205042037882111cc41160831006c401322104062023882100fc705041038811e2084105104205f882101bc431003a208439f10c20898821008c5088c108881d2214439910420b48821004cd04841018802a2c4840808b8410844e20840151004c48c10288106208411f10a21c68831188c4108c3e21441311162025887)) (.leaf (expandFactorLeaf 0x0))) (.node (.leaf (expandFactorLeaf 0x12c4c410807e200d8802a34302860e0c55ed10427ad8821537c418a0a6218454d109345048814509032200c8e0a091030615f044109e1624c57b91042b4d88711ecc40171614222060c28ac8851089c40331006c605041810a3a220848711005c401514121060c27d788311694405710055010189aea2084e771042bd288b14524410a96e208404d100fc403514223061a294788b101444033100c4401114206062a518861173440a526204062af488214604458af22208458f14723041c29d08871484c410838e20288802624a0a14467110094685850418389a3e24c4c9312e2630883141f44508dde23459018210dcc409f14125051628a188b100dc4035100cc4023141060c2bbd885115b44031161412306162aa98821398c4188eca226989082021057440311007c5048c1870817620278c1b0828712bfc4109eee2144739100e4402312105042b1888212e3c470843a20479418203147bc4509a0e2084b5510a21f788436288080c4e7f10a24e3882)) (.leaf (expandFactorLeaf 0x0))))) (.node (.node (.node (.leaf (expandFactorLeaf 0x4037104200c8b0a102021019c428838220878904881010807220c404910a201d88210c1c438802a2844408184013126031a2059882100ac450819221c4135104202988310064604881028803e38242080c4087106203888352106200d8802a40608408510620098d0b08207103bc418e0c0b10203100e4450818a21c41a3104200c8b1108206100445940c28805a2084017100444841010e12091020610b1c410858a2144063116384c242080dc042880422c244080840e110620208821004c705041030856e234401d1a30306200f880224060948458813a20840d91066824c4113104214f885100c4478c0b0a0910282100846848410108056214409510c3c382c20814406b106200e89281871042441082ea208402d1042065883)) (.leaf (expandFactorLeaf 0x15bf44221101c440151a1412108042c0f89a4620258a09103061711c410a02a26678803220098f0c0a090848317a54410c19e20856ed1496458508881810b6e620856c712c6c4319141210606291c890b2218d8808e2460c14636f12623b388c6e2063880e62c48646104c60d91042f4588517014458a4d623c18d13391830517ae4488c5b620c5b5b10a30a088e16924428b732214523713ff44029100544941850a30621b98852220488c0a0838b166d4438b7822085825130b4408514121060c2c818851576c4fa11c181614107042f3c88517694410b5a62085d151042f8a8821699c410bfba20c5c5b10a2f3888b1607c4d231012c504841818bbda208536d144b4801124105042f4a88315bb45259161422106062d7f8821510453931008c7841410a472242c8863620238910307188fc410ba12208513f14014416f323051e2f8888d17a2c410a90223cb881164c282440e08591d104293588f06344ce440c085da310a2c1088716d6c428b25a21c57cd12d2440671004441488a46e27fe88052200a8920305166d4430b8ea238608710429378879e2052940a1118387))) (.node (.leaf (expandFactorLeaf 0x491f104264e88d1439c42881a2302c286440c184baf104276c882142344108dc62144659106249a88313ec441880225c342c282420e1c50a9106204b880262c44a0a144119101ac605041458807a20088b0a191830b13d5c41080724d8060c48e7104217f88346242080c40df102845848814109cea2285297104220b88510754405b223040a200d8802a38344460c28404d1006c98504881810a6e2208403b628030a228188311a6c410982a20c412b100846088814308202302c284460c4440a31016450490145884aa20199308207145cc41885a6201d8c09082831106c41088222344131100bc4019121050427938821361441088d62284f8b10a222c8831180c41087aa2021a81831073c40131614122061c244988211fcc468a6722444e0d10e285b882101bc40511a162050620e28804a308080c41b31018cc841010813a20108e0b09083031013c40231e161220604201e88022382c2480c2c4add11a250f88512ac4418813220168e0a0908303)) (.leaf (expandFactorLeaf 0x0)))) (.node (.node (.leaf (expandFactorLeaf 0x401b1a14124050e20098c0b0a09103061110c410926e208440110c58302c2420a1c4adf10420198c0a091829c1a16142250522228e883100cc5200c1884ae20c401510044508881410806a20178b0820210eb4410802a6c24408184123106205b88f100dc40151e1040a201f8802e342081c447710a20588861011c40411210404227c8821027c410812e20c401b1004c9841038839620842b3104234389612a94410805e2c24c083c41f91042296883102fc41881da22843711042041880228060c801110620408802e2820808405718321040a200e880262c2440a0848cd1042134883101544021141040420158804e28408084011145220404200a88022342440a0847ab10620418b120820b10194705881010c0b0a11282c51299c468825a21440671816121050620228802e284080841a9114245e882101ec7060410288022382c2860a0c405f5210304205988312964410e0b121110286)) (.leaf (expandFactorLeaf 0x0))) (.node (.leaf (expandFactorLeaf 0x15634458b4ee20c526311a25c3888fa202f8820212fd4402b182612406142578880d220138d0b0830513dbc41096162545920820615674410ab122084f71104283888312f644b471230414290b88212ddc410f2e30406269f8887a284440a085a1f11420e5882ea20128b0a092039715b94418b28e20c566710e23698842e202b8f0829313c4c4188c9e20eb920938287169d44389bfa201d88036282460c1c513312e297d88511c0c4347103344841410a86e22c4569103ac40111614222072427668821475c4109e922284d53100ec78584901828aa9a2144f89104263c8811634282480c7c517f12624fd888f2342860a0c4cc71e18162412307222b6788d145e4428b5222344fcf10426418b393020a11d744039100c4401d405062087881de200a88022284460e2c50db11c2d1d8871343c4aa9122040423cd880fe200a88022a0a0c45511069440111a143060e2bd788515cdc4588902202a8807e200e910830312c8c4051100bc9081418a59620c58cf10423a388b46382480a1c53791162b348831021440131c2a1814223080e2d07887)) (.leaf (expandFactorLeaf 0x0)))))) (.node (.node (.node (.node (.leaf (expandFactorLeaf 0x402b10420b788510244428a1920197101c4418806e208402f11420138821e1640306202e8871057c4108026446061c404510a20448821a1450306200e8821e322030420aa8872a10420a988216225030a20128831a18161040a200b9908183100b4428810a208401b1004440c1080263840608689048410188172208401116122040a202b8821019c4188286208789080c10804220c408110c20128821a224031438302820838402710a2011883104dc42880a62189088c0c58808a218401d104842284017124030a203d886100a443880622084013141220404205388210064584841018803620c4079106200f8831007441080862089841080ea20c40112230316204f882)) (.leaf (expandFactorLeaf 0x17a74410ab622a018b082021615c4189f8a26758f0e0b092038516d8c4e8b66a2145ad110c3066882151bc51c914222050c2f72882151ec4dc5162412206042e3388616c244b8b69221c44f5107344187101b440351e107162a3688262294420a0c5457105b4403b1008488c1850b29621c55a7100fc40351c1a1412208042f2c88217a94528c40a21c5c771062a8f899a234282460c2c549d12f0c402514122061430fe8821447c4e67100d4604881810a996280e8802a2820a085d3d10a2c0a88513b54472911a04605041838aa4e238da30908282150544c531814223060e2ed688c15d84438c24224c5a3110a2b94886142b447b51013440111a121070429578a19a2c282460c4457c51162f4e8821634c450b51221c4fc5133ac78705848c1c58a86222fd900422820a345f81104296c8a366284460a1c5cf310e2d9a88315714404d100e458508901cb8bf6e234547b1371458904841830967622f988af62011a028314b6c4613114ac4881410af9e2085b491042a2b882da201d880424440c1453231008c40152c161422208042fcf88217a94410b5ca208580d1142ed8882))) (.node (.leaf (expandFactorLeaf 0x466d11c26fb88211d2c418814620218b0910282114d441096da21c4e69104208e88026382440a18516710e21278f0b110828210154706859014188fca21843df10a402188d1256c4108352203d89102021187441080be20188b0a09083031291448886c620c409f1012c6048414188c0220c4777104201a8805a38282420c0c4f9b10621e38871451446882ea344c2420a1c412510154684105883ca200b911820a1047c402116122050a20cb880e62440818486310a206088052302820a2c4be7106207e8803e6440808437510427038871037c406b1a1040e25198831043440c3141040c20b188046282440a08402d28127040e20eb8802e2c2820a1c41e91064440c109c66208409f100846848814108af2214403d100d46860414508c7221440d910074604881410803638502c2420c0c427b11420c38950185101bc406514122050e20c08802e2c2440a0842ad10626e98851080c40232220404223088212e444189ea22144ab91042312887)) (.leaf (expandFactorLeaf 0x0)))) (.node (.node (.leaf (expandFactorLeaf 0x433f10421528851006c785850414388a1a20c405922503143c30286420a0c40bd10620288d091820e1020c418819e20848c510a302c284480a9840c511a217b8821016440431030a20198a19102021009440171810404203d883100ac788881010807a200f98183122b4410e0b1211082831062c410815623840171c161220504201c9410182104fc41883ca2084039141250422205f883100bc402930306201388046244080948430d0c0a111829110e84438824e208488910a21f6882621063868246081c40231a60306204e883115cc418811e20c409b106201188032284080840531004448810288052200a8c08202104e4418832620cd8428815a22c421d10421eb8821055c49880e621840231e16121050624308821217c42881f2208406310e216e8861094c428802e20088b18203)) (.leaf (expandFactorLeaf 0x0))) (.node (.leaf (expandFactorLeaf 0x10b5c427d10054585041838a68221c56151042c52882136bc410853a201a8805a2014982831600c410a3ca208489f100cc50c941458acb221c48811036458c881478a9d222846531009c705108418189f7a208423d1072c4029321050420238805640098a191830715004438ab9e22c578311625fe885100e440291005c78688901c789266204c8804a2440a0859c91042a4188a106a440111624523062c2bcb88b159bc4289fae22856eb1042bb7883100e440371e2814223071c216588282203b8b082871349445094ea201192191028214b74418b3622084e0f13e2cd488d14e5c450a0b221c4aef11abc5041010a7d220847a71051c5049414989a8220850331042b8f886103ec403d2a16144060c28e988d15754418992e208440d102ec407d122050426258821416c4108f0e20c08d0a090830e1104c41b11017448414188ba620dc880f6208144c3d10420ce88226201a8802e20a1446df100ac40151e122060425ac8820e342820a08413d1033c40b7141210604290f89f1077440112c14224060e2a0988b)) (.leaf (expandFactorLeaf 0x0))))) (.node (.node (.node (.leaf (expandFactorLeaf 0x405f104200d8b0a18203100b48900c28807a20840791062045882103bc41880528420608431f10420518821010442c8083100d4784841018802238282420a0c6890888103089122084101106202f88310c44410807621440274210306205b8871025c418802e200a8a0820b100c440211030a201089301871004c6850484141888de21d10468846620c4173104200a8a1118207104544388276228401f16141210504200c8a190820310be441080de20c40451042116882102f4410805a302440814403332203042029882100bc4023103052022c42df1042022887105944108082214405910c2098885111444b88052448061cd0410835220c40251a122040a210a8861e1c50306200c8b11102051056c410803628248081c403510420158d0a08207)) (.leaf (expandFactorLeaf 0x606111629fa8a55a219a8c0a09103821663c41c51020c401b2a16107042bcf89c8e20198e0d0a09104021899c410ac4e2b018d1a0910306198dc410a93228db8847e20099110302162fc53911006c401114106042f7788518ec4468a192222b8814e202f88076200d911040215c0c4fa71007c401d1624107042de788b15f24554b103545041438b136251d8805a20088a191838e166fc4d5d12aac41058c3e229449f11195445d510e1443471060e261188bce21f08827a20198b111040513eec4869118ec413f1824107042f9688a15e3c54fd100a4c881410a70e24a69011a200a8b0a0838214cc44211101d44045100d4685048c2470b1ea2739880aa20108b0830717824488c7422084e8112c6444b11011440131a141080429fa8a55a219a8c0a09083831839c468b34e265d88042200e8802220c1c579f1391c40331c1a1412108042d8a8871679454871005c5841438ac4e2b018d1a090830216dd4418b9722085f171042a4c8a36e211f880264420c085eef10a2c4e89bae20088e1209183871888c458be0621462b11042864888ae2053880be201d88036442100858051289c6860504a81c38beaa2445bcf10e2c4d89476201688022286440e3456c915acc590881410c5fa20855631491c4649123050a2bed881be206e8811a342c282103861f110c261188bce21f08827a20198b11084021803c410b19624a78808a200e8c0b08382182a4438b39a20c68817a20328b0a0838715e3c54fd100a4c841410c9fa21461c7104299888422203a8808a201a8d0a0910482))) (.node (.leaf (expandFactorLeaf 0x156b4410a0fe20c4adb1062a27885120bc458a66e20853671042879882149044188a5e21299818310764401d1006c50c1430949e208443b1044c50484143097b620c49a31222094880ca306420a0c4eb310a201d88052382c282460e2c4c351142232884ea282084c46b110e27d288214e54410938a20c51d510427c188213fa4410a84a20c533f10424bc88314b0c4509f6e21446f71222149880f22c2460a2c457d112e440c1085aa20a28b090828212ce44189e762144a57104271e88211f1c47893b621c4c5110e256588511dd44108a3a20318a091028615564410a1ba21880152a241230522274788710264403b100a4504841818868620568c0908282100acb8704981428a396208431d1030c5048814109ffe2084a2b11622a99003e406084085100dc4021161210606242e8821393c428a0ea21c41071e16325051e2933882)) (.leaf (expandFactorLeaf 0x0)))) (.node (.node (.leaf (expandFactorLeaf 0x103b4428808684a061c40131004450c881438825e21c40291a16321050424768821062c45080fe200e891820b10e1c410839221c41c511626818821004c78585088418589506218409f1614123054c24e088311eec4288afe20c589148c1088805620148802620814403514423041a202c940b0820b12de441082a62084ce910a20328802e3c2084c40651a322041c20128803e200890202102cc68c841010814a200ea018310054401314223051a229d88310c4c468999a208411d10a3854302820a384079100548881010830621440131c1470406201e8c0b28203100dca048c107085ce20c40731c181210506204e8b19102021092c41885be20c40bb1c2220404202d8808e2820808407518261040a22188821285442883de20c4351106400a88326341240422201388022284440a1847f110423068831020c70c84101884ce214406518164040c200b880222c2480a34402d1e14222050c2128882)) (.leaf (expandFactorLeaf 0x0))) (.node (.leaf (expandFactorLeaf 0x16eac430b19a22c54b1104265a88242205d930828515804430ab36218566b10a227d880622013880422c44a0e1452a51042e6c88213c944d79124040a28d0882165e4430ae4e218565710426e189612200e890828713afc419f1006c58504841c38acea21c54c51162d50883153dc438a37621c556912e2a13882139c44ba5224040a2894897a2302081458a710627458802620088c0a211038714f14410b41a2184bed11d64404f161050c2966882139bc4a0310054c1018b5362384eff1097c404b123050a2ac7887138bc4677100848841428b60221858b112a2ee688d1165c401f1005cd0c981838b94622c53cf1142ba588b1417441631007c6881410afea22c518f1142a7c88d1526c410a59e20c4109102bc40a9100645888c1c509a9e214788046302820c2c4a091125490c901470ac0221c50a51004ca09048c18889b062501880822081c52a510c29ee88710e6c40a9100e4802f105042a338911550c410b872214579910a29fc887)) (.leaf (expandFactorLeaf 0x0))))))) (.node (.node (.node (.node (.node (.leaf (expandFactorLeaf 0x1a14221040420168857010a2008920819110074458e0c0908202100548880c1080ea20840131e1030a20208831a16122040a201c8821014c418805e21840211062c48242081c403f10620278831006c428806a238705048810508182208401118203062c448062c402d10e3028442081840bb10a2011883100c443080222c24208147058c0c188036208401d10434446061540418e19081871a1614104222023882102ac4293082181440306201488210294428d0c0908202100dc418804e20840a11162008911018210084410808220c40191048420c4033106202d882100fc41080ae20a00458f0a181861632203046820c401f10a200c8831008c4314085)) (.leaf (expandFactorLeaf 0x17f24418b7422084aa111ee4f0904881810c23a208547511dc4589048c1898a82e291a89182051750c428ad4e22c55871062c7c882174c4410b5922284a3511d3c45751c12206042d38882173f4438963e20838815a201f992030514a0c40651008c60585049020b8b40a2145c0d104288d89856202d8a090830f1654c438aeea2185aaf11e2c3e88517c4c470be562185e8d1042f6089116aec4189d462621880b6282460c2c5b1713a2fd58821609c418b2562185ccb1042984882ce38882440c184ee112efc6058904881c10afae20859f1104266a887ba202c92112830717f6c438a69622bb884a22420a18509d1229c425f122050e2d32886172dc418b05e21c57dd10c2a8c88312a8447b93c2412106162eae88314d7c52f912204042ee5882176e4410a6fe243b8a113028b16e44438ba8621858f91062730886ce202988022342440e3857d51042b5188b128d4474f115d4704841818a22620918802a34286460e1c5fa910e2d02882))) (.node (.leaf (expandFactorLeaf 0x403f10044585048c1858908222c40251004d0901070856221c413d1017c4881010a0f220840511011c401120404228d88212a4c41896da20c411d26141220514283488212c044108b8e20841b7326030e202a8d0a093028710f0c41081c220408910202134c4410814220088a092029610b8c41083d620841a9101ec4841010822e200e8a091028612fac411e08b137ec418936e20843c710c2660882140f4410815a204e891020a140ec410851620846a710c218288210094401314323054424a888611f34410929e2184bc11042790882103fc401f321040424a18821218c4308d7e208408114424041c240788b105ac40b32030426dd88310114402f24121050625eb882110044708aba21c40771013c50c103080b620189210202100b4a049810288086652061440111816143230622244788d102b470d041010a00e21c41a52812204042800891)) (.leaf (expandFactorLeaf 0x0)))) (.node (.node (.leaf (expandFactorLeaf 0x1009440191610404205b883105d4428808e2c44408144033100544881028803a3c2c2420a4445c110420988831028c43080522c446083c4079122206b885100a4401540306206d8821024c46880a2486060c413f116200c88026282420a0c402124123041a206a886182470306224388211654410890620c478110a2010930910206100cc78884103081fe22c40131c16141050e208d88210ad4410861a208407f1042067882100acc900c58805a200c8a0820710bf44108032382480828435711621508871159c41082da20c78c980c2880323c2c2420a0c4155106223088210bac410869620840b310422aa8821005c40151620404200c88022382081443c5106207388a102bc438803234282440a18418d116204688a100f4d040c5880fe20c421d106201188036244081841e910420258f0a08202)) (.leaf (expandFactorLeaf 0x0))) (.node (.leaf (expandFactorLeaf 0x492b10044785888818109e5e2084bf3106238c88066200c8b1828611234402d10054784881810863a20598f0c09103021517441082a22031880ba2c2820c184aaf10e29f388613b944709042202c8803e2c20a1c557d104264388515d74438983e27455c110624c2881a2386080c487b10cec88810288b5a20698c120828211b044045100648881410870220358c112828f1545c41096ca20845df1127440111040428628821051c4051100b44015121060627bc885132cc4288c7a344c284460c4450fb1222386888fe282420a4c4de110c20c1880f64c4480a2c47ed1090c504881410879a218b8806a2080848bf102e4508881410a576208494b1012458504881810896220148803e200e88282154ac430966a20c4a631042b6b882146344188e1e204292110828211a84401718161412207142ad188215b544108ce6202b8d0b0a0830212c4c430844e202d8808a3c20a08564f10425e288210a5c42011007c504148888ba21768e1820315bcc458831620198802e6480a3848c110dfc5081010a9be208492d10f7458410108256204488032342440c2c56e310e2b2d883)) (.leaf (expandFactorLeaf 0x0))))) (.node (.node (.node (.leaf (expandFactorLeaf 0x106fc41080264c2420814402d1c1210404200d931018210f8c42880ca218408b10a20448871816322040c203a8831008c70c0c18804e20099018236114202088210354410d0b0a1108291106c441887a6208b0410810e244402b1c121040620118c091020210134428805e284420838401f24121040c2066882100cc41880a220840111e22104064c28a0630401b14222040e20ce88390122203388310ed441080a620840111814121050c202f8851614323041a200b8e091020210124438806a2147868504841410c0b09282052624121040c20268821008c5048c103880262c4440819c0428872e21440271c1210404201299101821036c428806a20840151004cc0c1880223424608284185106210f88210094401f1030a4c448061440bf10450208406510c21bc885)) (.leaf (expandFactorLeaf 0x1639c40951009440111c1614123092c2c898ac9a200a882131672c438b0ce277388e8a2083462f31042b0d88d4a20168d13093038b18ea4428b86221c547113dfc455914221060c2fd68851542c4fc3126645041458ad122235885c220178a091038a1705c410acc227b488272342440c08628510a2cdb88d1657c56df22104062dda88218c44428c1722185ab91042fb288e18aa44b8bdae20854e51415c41b5100b441410c732208555b1357c4829222050e31298821692c458b87a2145a1d10e29d88a0ee236c91102861807c418b58a22862951042c738812a201288022382c2824412085d411162e7d8871672c4388362204b880864019880323c2c2884414185fc11042f8788518584438c7522085e4d10a27428974e241a880323c2820e2c5fad10a2b44888d621708805e282420e0c597b10a2efe88218a14428a8162746895ea2440a08600310431888831611448a310494401112206042e0c88217d94410c44a2145dc11222eca882147f44ef5137445041410bdae208555b1357c482922105042dd188e))) (.node (.leaf (expandFactorLeaf 0x11b5c4688eda20851d9106226d951208202152ac4109f6e21c425d10054c941028960e214529910e23d888d14ee4410a1e2208525110423e38821118c402318161050a213088056342460a2840c110194401b141053a2a4788510a5c40111a22305162544882149ec469002a54482440a0840511007470a841410993a234501111620618804e848081441f51075c50810188bc22144df910a28f488712814410863a20618a090828310a3c4123123041e2008970d0b0a09103861027c408d101244101084b2204f99082021243c428a4222084bf11042727882139d4458a38e21c402346225041a235d883106d4415114121050620388802230482460c684e65104274d8851056440111e14221060e20808c0b0a112030d13f944b89c2220c43891013460484145891d220843331030c48c1028923620c4f2710a21cb882be28208344cd911a21228806224c081441cf1004c585048c1928849a201e8804e2082c450b1042508883)) (.leaf (expandFactorLeaf 0x0)))) (.node (.node (.leaf (expandFactorLeaf 0x804510420f78821121441080ca2010a01831011498504841430848e21440291009c5848414188f2e2187870584941450980621c4047100ac8841010807a2c282480a44414f11620d988210234401b161040420868911068c418815e24443a5106201588026284420a30411510620378d0a09102861019c68604841418844a20840c7106211b8821017c68585041430867a20c40711007500c18802e342c282440c08402b1c24121050420c488710074785941018834620841831142053880c22061440611a18121050620588851034441082da20c434110421aa88210bbc43888d220849051062024920920207100c47870484141093f2208b86850c10588d9a21c408118321040620318804a2440808438310620108f21082031008470508881450883a20848ef106201888046282420a0c48e510620168803e286080c406d1c143040620e48871019c6858c1018804a20108c10203)) (.leaf (expandFactorLeaf 0x0))) (.node (.leaf (expandFactorLeaf 0x4c8f123244013141051c26568815e20088c0a0910396137d44def16104042cfc88b11d5c4561108fc81010ac1220c4a891034c989048c1958b2ba22c5b8710622b588a6e215f89082821534c42899fe24ee8a091829a1191c46211009cc881410b51620858351042a1f882133e4407910134c881428b7f220c4ce3109dc984901450a6a223459771262e1488313b0c434b100645841428a5da214592710e278e882d220088a091030212d0c422d100ac6048418109b6220c88802a342420c1444f710414404f1614123077a297e88b11bf44113101b440153050628d2883167bc458b81e20c55f1104298e88213ea4462b16122050a23e888df620348a08282129b440ef1005c70504841c18a8462085411104210f8812220378803e4460c1c585910e20418809e200b8b0a1150391117dc417b102ac5048c18389ae6249888036208445bf11062d638821455c4309e1e269989082021124c4035100849108c1838a7e221c542f10a24b0881f238302c4420e0c582d10e2bdf88213abc405d101448881410971a22018d0c0a0830613e7c4c5512104062a1a882157d4410a14620840df101bc4041261412507222e4788d)) (.leaf (expandFactorLeaf 0x0)))))) (.node (.node (.node (.node (.leaf (expandFactorLeaf 0x101ec410d0a19082071007c6048410108116208b0410842a20840d3106e021c40a51062092882100ec4194083101dc428810e208585049410b080ce20840171422104070020c40471042008912018a1004c784841010c120910206100c4410807220c4053106200b8c18183101cc411a086101c443080222c2840828402510a20098c0a0820b1007c504881038c1128187107bc428802a38242080c405710620128824210c20148821c14222040c201e88b1e145030620088c091020210774429a08e1076c488820a2084019223031a201d8821e18161040ac4214410110420e48851014c418802e34242081468605081010f1209082021004c9840c1081fa20841bb104205a8821624403062032882)) (.leaf (expandFactorLeaf 0x5ff31042f8c882138b44b111021c401116125070a2cf388b16f34418b5ce214571d127d4402f18141060e2b1b8a3da384420a144cc3131ec4bb132105062a918a886282460a1c575314f5448c1050ab2227958f0e0a083071668c468bb5e21c536310d2c416d1017c4881810c0de208513514454408f1005441410ad522b11890820518424468b84a24c630911a2c2a8851781c41092e622148837620438802a28242100c5a5b10a2ce78871730c428b5ee218600510c317588215a4c44051009cd04881890c5c62085dc910630ab8851559c547f2410416261f88f52204b8804a2c8420e1857011020c4081100f448c1858c2ea2085def10e2fc488714eec50211432505162d55887138b44b111021c401116124075e2d7388513fb4478d100fc4023161412208043092882175b4438ac9621ca8802e6c2820c1c57531042cd188216ecc430bc7a2085f1b10430f7882181bc418a71e205e8812e201e8d091038616c84410ab1626958812a2820a085c251162b868821662c418bbd6228585510a2da2887))) (.node (.leaf (expandFactorLeaf 0x1237c428826e207791082021340442881f220108c091828512f4c4289af6214404d1006c9850484181888e2208401d1006c401314222060e27f3882102fc404918122051a21478815e2820808502d12e22d58821316c4188146202c8a091828d106ec408b14204042051880862c2460a28501911a22638821073c40356030621fa88314594410a2c620843fd10426c28831457c41080a6201c880426080c804311a202988082383020a2c515b10421db88d101e4402d263040627b688511fcc430898a2084ad7104230088213f84410839620a6890820212f8441080e6200d940908283104d44025100444841418807a20088e0b091830b107944017224040a23b48871023440191e14121060422a58851362c4109ac62084a4110a29198931213441080c2302c484420c0c41a71029458410289f722084d1b10a20b188046282460a384a2d10e291388712ee4428f150c0b0a090838310ab440111812205222428882)) (.leaf (expandFactorLeaf 0x0)))) (.node (.node (.leaf (expandFactorLeaf 0x100b44029161040421f1882102d443960871070441080362824e081c449110e205a8851103c418812e20842e31062012880362c4080849a710a205b8851021c42880ca200d9818310224410813a20c4067100b480c10933e21c4117104203d8861266c428807a201a8908203100f46058c101880a66480614417311620cb8821132c4108f8620842f91042359883100b4401514121050c21908821049441081b220ca05850884143080be382840808410710a20978851072c41082aa21440311006c8841018803a3c2c2440a0840d310c20998821e1a241220504229088210f2c410808230248081c40351a3210406200c8c0a28206100e4605048814108cf620c40fb10623c588210064401314122050c2079882200e4418818220c448f11420128b12090828610eec458806620098918205)) (.leaf (expandFactorLeaf 0x0))) (.node (.leaf (expandFactorLeaf 0x1280440211007468504841c18a20621c47af11ab4704881410ab6e218465f1026440211a16106042ab689612cfc4283100444881428842a21018803234282420e0c4fd312223c2881ce20178802220a34517110e2c07887107dc40bf1c16242210706292988513a3c4109996208c8803e2420a08576510424f58829a342c2820c0858b910627fc887126944031100544011161060e280188716b74410af6e208562510a20548806a20198f0b0a0910402158d4410abe620840bb1009c40151e16341071c2a5d88d11e6443d7181612106042a54885113ac41af1816241060e27c288211f2446e514123050e26f688715c8441090ae20308804a3060a0c549710c29248821215444d9100c441010a4d2208403d1005440113814124072a247b881ee20088a09103021369c430839620098f0e0d2108386156cc418a4e2208529b104257088152302c2440c14563d104267688d1382441099be20b49209082821667c4108992201c8803a34282440e08557b11a29f789d169fc428a68627c534111a270a88711ebc46ad1c121050c2b3d883)) (.leaf (expandFactorLeaf 0x0))))) (.node (.node (.node (.leaf (expandFactorLeaf 0x403f18122040e3c342c2820a1840ff10a54218418f10a20118803a2420808430d106213788352104203c882101a4488813a208b0410802a286440818418510a21318831816323041e2102893106dc41082b620c401d16241040e20158d201831027c41885d620c43d110420818851025c42880ea20840191a1412105182077885101644188046200d890820210044788881030d140a082021151441160831005c58504881430808a20c414510620888821049c4150087105b4458802e20089108203114ec42881aa214403d116204188a10254418808e208406b10420138803e40608406110620eb882182432104042046882100dc40111210406201988052206084025181420404205d88a1015c410806a2013881821006c7050810140085)) (.leaf (expandFactorLeaf 0x0))) (.node (.leaf (expandFactorLeaf 0x1560c41086e6204f8a092028715b144108faa21c45551c26241050e272488512b8c410834220138e0d20283107a46899088141082ba20188803e282440c084209100eca05841458a20221454d111a21118802620088d0a1030710354d84a410288a92201b8d0b1028211ddc40151e1412106062aae883147bc418806e200d92212828e13734470981623442751006c589088418388656202c941020210274405b1c16141210706283688311264405d165040621f28806630282440c0852c1104243788212a14418875e203b8b111028614afc41091ae22c522511c293f88211b4440791c2040626558821231c410a11e214482f10c29aa882135ac418858621288920217159944108c2a20858a090828d142444589276208566310a2954883100ec40291c16141240734294088d12e844309d3220c4447101a4508881410a84a21840d3101dc4041141050420539002a3c2c40a0841bb106745048c1468ac762144b95104210e883ae200c8820510e8c40ff14404062949883)) (.leaf (expandFactorLeaf 0x0)))) (.node (.node (.leaf (expandFactorLeaf 0x103c4401b12304162c48a48082c4665116261388e10ec44188026344c4440a184205104211a887102244049122040420848802a2c40808405f28123040a248e882114ec4288072200a8f0a0828610ca44108e26214421d106204088026384080c4041342220404204988082244080840271007d0841028813a2c64608144aa71222658882124d4410809a484480838425910623138821005c401116125050a20168803e342820a2c404b100c4888103080ea201d9108202102a440171c1040a203a880b6282081c40b11c16141051c2326885100bc401d1a1410522238b88210f8c41889862184c7510420ef88613774410816634306081840111c243210504246d886103944011222041420768c1118205108ec418813e2015a01831015490c881058812620088a0910286125a4410806a20178b1820310c0c4288ed62084b7d10c26dc882101747058508141080d6688060c4065100bc48c103887e623440f72e1031425b7882)) (.leaf (expandFactorLeaf 0x0))) (.node (.leaf (expandFactorLeaf 0x1785c430b1762085b7710e2ea588512634458d108545048818109bbe26028803a3420a085cb31062cd989117124438ac8e2185d0510c2d2a88612c84416710184401314122070e26c888636203e8f1828313664498f182412206042d548821194443131053c404512106042a0e88616a3c410b8fe2084903101c4405b1005450c881c38ae9a20c584b10a2f0288b16324410b342214550310a2aa388613e4442a7100c4904841818ac8a20859fd10c24c9891c62017880222820c085031102c4401d2a12106042cfd88712bcc40671008478904901c38ac3222c4e5d10cdc40611422106062863880b2302c484440e085d2110429b288b138d445bd101345848418189c62202088022502c2460e1454bd10429e3882163ac410ae4620859c110e2f0b88512cf44723106bc4881410abfe21c53571062a078821282c48f51016d81018b11e20c4f351132440a71220504273e8834a200a880226420c445e4f1042bfb88512634458d10854504841810957620f1880223c2c2824410344e9111bc44047181050427ef8939a200b891028514104438d1c16222060c269e889ca20088a1910302)) (.leaf (expandFactorLeaf 0x0)))))))) (.node (.node (.node (.node (.node (.node (.leaf (expandFactorLeaf 0x1023c4588042208589080c10802228242080c401510a5420940428c0a0910202100744108096208787040c28806e22dc0418b0a1108203100d4410c0b181831c222030420198832410e20088d081871005c41880f620980428f0a09082031009c41880ee2084043104342c2420808c841080262086850c0c18807a208406b10a201688726104a420c406711a20328821816121040620088821e123031ac020c706840c10805223cc8428803621c58504881010f0c081821c123032a4820c608880c288062208405510a64208401510420118861014443a80831004c410809e208584900c50c0a0908203100ac410d091818a)) (.leaf (expandFactorLeaf 0x14e7c40851008c60588881c10baee2085f371042ad088215dcc430b0fa22851cf1434c5048c1438997a261d88032200a8d0830b17cac450a9c22145fbf10e275189886202d8a091030215f9c4189bb62096880b23c384440e08529511adc411114105042c9588a17b9c428a9222084ee112efc6058904841c30a17a26ca881f2208084cd510f74405924224061a290a883623450282440e285b251042fa688516f0c430b942214509d1229c425f121050a29038847a205d8c09103021291c4a3711d745041410a4da2163880de302440c08569710429af8a5f2242080c537f121dc508941468ac1a2144ca911edc46f3141051c278289bb2201e891828511e74465d10d344019161060e2355882de20368f0d0b0a0910482158a44109cc221b3880a620088d09083821444c4123100546850c881c508c62220a8805a20108e0b091040e17de4410beae2145a391042a2288214e7c40851008c60588841c28a49e21ac88046284460c1c54ff1162ad088217e9c410a39e28698a0910282179ec428a3c2238f94120828717894410a58a214d8808e342820c0854e11042511888be2018950a091038214f844157100ec6058418309bb62096880b23c384420e085321145545841028b91a2145be110e2f73882))) (.node (.leaf (expandFactorLeaf 0x1022c58d04841438840620c4edb104200e92094820e10a8c48882b264c061c422710620548e0d110828310114403f183040621028871077c4188bc620c40b5102bcc0c188046200a92111028212d044109ac220c46c3104241f88a4810626f588311efc41099ae2084183243210404230b88b1005ca85888814589baa20c404d1004c4011161051a247f882102fc40232410416262f8861371c410827a2884408084fab104200b88022308420a08406b1016450484146092a620c48991062537882200a4418819a200f8920207100ac401726141050e200d8803220098b102821095448883be21840f11023448410b881ca20158b1020210254402d1820404202488046448081c42c310c24b088b127a44188e862144c27104205e880e62820828402110074504941438837220840af1005c684841418902e20849bf10424bb882100e4786058c1428865221841eb11421a1886)) (.leaf (expandFactorLeaf 0x0)))) (.node (.node (.leaf (expandFactorLeaf 0x1015c418824e20840e11043c28844080840411650306238e88210284438e13111020210754410806238442082c401d16142210506200b8f0b090828310584410809e2084075104238388210524418d1a11082021010c5850484143883ea20c40291822204045820c41c31042152882101a4458883220c4091104201d88032242081c40f110620188d0c082051034c42880b220840171005448c1038821a208403314321040c200e9130185101f44288052200b8a08202105d4438c13120820710b8c430824620c42dd116211e88211384410807220119018210ff4410839e20c44d5104204f883106944108072382c208144279104216688210714428822e20c46b510a206f8821a1814222050c2029885100bc8940c2880d6208409b106225d882)) (.leaf (expandFactorLeaf 0x0))) (.node (.leaf (expandFactorLeaf 0x4f0b1162233881ca200b8b08287124ac40111e16221060a22db8838e386080c4d1d10429d988215c244189f5e214461b1024c401b141050c2a2e883123c4404d16124051a2850887132fc458a9462085847104277288214974438a8b22284317100cc6891014308b1e28e48081c484b1044c4019104162643885157f4418a28220c4ef710626868851094c401b1005c401340506214688062201293082851324c43094b6218487b10cec8841018979220c549510428ca88212b44428906e3445208144b6510622b6880622c282480c344c9911a2526883118f4689850888189895fe23c5679126286f882111fc402928123053a2250881422824a0a2c4b5510a2524882122fc40b914221050c275e8831418441089a2208f99182071010c401d10044a181418938e234481d1029c40231040e24a588313094410a3e22084685100c460584881828920e20298f0a0828211a8440171816141210718226588296200c90202117bc4583122040a2824882)) (.leaf (expandFactorLeaf 0x0))))) (.node (.node (.node (.leaf (expandFactorLeaf 0x1006d0840c28804e4c2061c436f10420938831e14223042c206788210db441080f2228403b10421b48821c182220404200d8d0910202105cc428804a4840608786140c188086214401714222040c21ae8821081441080562c2440808416f1042020885100a450884101b80871012c430804230282080908438802a348060c7058c841018806e21841f1104201099101821007c5048c1099608d182260314201c88210394438f0c0a090828b107ac4108066214401716123040a20148b09102051037c410e0a1118207101544188046484060841531222193885102fc428808220840db1042014880322060840111a1420406200a893018710074588841010804a306060c404b104201189281871a242210404200d8e181831051c410862a21440132430306202b886)) (.leaf (expandFactorLeaf 0x594910e2c3a8a19e20208a1028213c24471510bec415d14222070e303f882170f4478b53e214615f10e2d62883155e4496f109bc68504881c30c93e2085d411262be3883e220408805a2c2460e145739146c440a3141051620d88812e202190066200c8f0b0a210850217c3c428c66e2145b0b1222bd48aca2282440a185f051042f2688517b24410c5ea208597b104300088218614410a8162746895ea2420a0c63911042b7e8844220388802a3428244101862cd1042c22891462092880222420c0850151333c40191004c7860504882438c0b221c622510a2b6389636218c8a09103021694c410bb2a2084767118dc40c7101cc5890c902058aee22aec880362082c5ba3104306c88515cac537d100a450414109e12238a885f620ae8a110838316a7c410c5b62184ba710f5c40c7102bc40891004c41c10b49222860b71222abc892de21378d0a0908382180cc430b7322085d391042be3883e220408805a2c2440e145825130b4408514122060c29878869a20308809a200e8e0838618cdc450bcf22145bb71042bd48aca2282420a185ec91062e8a882178d4410bfba20854f3135b440451c16141070e3000883))) (.node (.leaf (expandFactorLeaf 0x147fc4989d4a20c4d291042564882128fc4108a96214428d10064685881410990a294409d1008470584881810948620840831008cb04841438833220368e0908283121b44109f022144de713a22d888210ffc404b1820406260388211b2c430953e20840751010c4021161050e27cc882133ec418894620c46e110624ac89113bf4418a02620c4f411042441882122e441095aa21446a91162135882ae2c208084a7710a234f882109c440cf123040a285a88213f044108652200f8c2020310824403316123050a20c5880a2342820a2c4a25106280d88212c0c410960e214487d10a202b9002a4480814414b1e1a181410616207f8807e200e8908283106b4419340306246e882100cc40111c18141220704203288046200d8b090830310984402b1a1220504201f8804a5c6080c419b101e45850414389b7a208513710428bd88214eb44289c3e2084c95104284f882)) (.leaf (expandFactorLeaf 0x0)))) (.node (.node (.leaf (expandFactorLeaf 0x1029442881122016890820310e345290046214414b10420de88e11a24438805a20098b0a08282100d45108810108032542460814f842880ae3848208084041100446881010830e20c4039100b4884101880ee5820608409b1c123040a217188212da441081122009a0183102347848c105881d223440271004c68484141080762010891820711b2441080d6201598183109ec428823a21c406f1011480c10969e2084187104204e882103644188036382c282420c1c406f100c4484101140b0a111028610adc41080aa304460814413310e2045992018d102ec41880c6201c8908206100ec605048c148880ea2017890820311a54410815620c40391814123050e2033880362c2081c4103104201188022382420a0c402d1e142210504c421848431062229882100a468890102881b220844f3104208b88511b544b8907620c403d100bc4881010868a21c40b31042419885)) (.leaf (expandFactorLeaf 0x0))) (.node (.leaf (expandFactorLeaf 0x4cad102bc4011181412107042786881723c6440a08591110a2544881a64c482440c18491110214405714124061a258e88772209788207135444cf1161040e278a8862e2015902021299446ed24123050e2a998911191c46211009cc841428b4ee21447ad1069c40431a141060c2c1a8831334c48a926104042b7b8821338c427726123050a2ace887128bc42e71006c585041838b252208507110e298888214bb4410839620ba8804a2c2824a0e9852b7116227b8820a20278b0a091038e119c442571004460504881c109f522744f1310124b848814109e46256c8a0820213a4c41191006c6841410843e2048880de200f91103021193c41d72412805382e2788d13e8c41898c621978802a3420a084abf11844402b121051a2807883171144588bee20bd88156282440c2851d711a29188871385c4cfd121040627c488216a344108926201a88042488440c084cf9101e4404d222050c2ae48831583c410a2f22144b4f12c1490410389d5e202e880a24420a344db71008c706851018189a1e2554891820715fb443881be2037880824c282480e7447af1099440591c105162abb8851244440851015c5048c18a88902202a8807e200e911030214fdc410b19e2084d9b1097498504145094ca2376920910282)) (.leaf (expandFactorLeaf 0x0)))))) (.node (.node (.node (.node (.leaf (expandFactorLeaf 0x401514221040c200c8e1018210224418816220d8041880c62184041104342c282420a0c4047106201d885101cc43880323024208084027104207988270126201588510114410805e21ce04288156208402d1064c642060c403f104201c8851012c41a10871005c585041038e1209082061a2620304200c8802a20614401d321030420088c0a08202161422304222021883100d44288082208418f10420c68851008c43080262c2440808404f10a2023883100e44588022346060c405b104204d8851c161420406200a8f10182100749040c68d0a111020710134410803e208605850484141881a62084019163030a201e8931e14123040e201388342104201a88210084410812620c401b1a20304200b8a0910202)) (.leaf (expandFactorLeaf 0x15fe4458b0d221458df10e30d98871696c428aeaa2085a3f10428ce882ce302c482560ea4588d122300288616b6c410acda2a39891020216af4430ad2622028804e682420c2853bd11d0441c9164050630ab88517944430c5162085cbb10430ba8821754c458c50222c585710c30aa88214eec50211432405442dc288218334410ba0e2084fed11e34403f1008c58504842018a8de28e48a111828b189b4438bada2084b25125ec414910094685041c10a8da20988a511028214e9c4b93107cc5841410b76621855a7100fc40351c1a14123085c2a5389f1a200f8c0828717c6c410b31a2085e5910c308b88216c84410982623f788c66202089083031547c4cd11a1412406262a268a4063c2c20a1c5b4510c2c6f88a174f4428ab4a2a618a0821a1549c471b46122050c2af78820a20138e1a0830614674416718162412a071a2bef887176b4410ad2a208566d151cc4841010bca220c5d93106285688f6a202688022342440e145a3d1042a2f89faa2c282460c2c5d5310e309f887))) (.node (.leaf (expandFactorLeaf 0x520d10a204488026284480a2c4643106203d8802e30282440c0841412004458410288e6e20840711009449c102897aa21c482311c228c88310e2c43082f22844e081c4123100fc504881410840a201c9110206100cc40271a1614106042559882100bcb05888814108d2622840a91024450c101888be2144c8910420778805a3c2420a084d5b10624848821307441881262008970820b12d6c42885ae2344387104243c88210604401716142050420fb880ba442080c409d101cc58c1018914a208501f10620a7930a091828d11b9449880ca2016920910286105cc401f261040420278806630282420c0c491310e257c8851303c41093ca20c801f12621a788513fdc428806620098d112028e106044057123040e2121880f2282082c403b1009ca8810109c4a20c4d8111e207688076446081c470b11a200d8802e2008912028512d7c418880621c408f10104401f1040e205f88092302420a0c403b100754881030858a208805b10425fd88a)) (.leaf (expandFactorLeaf 0x0)))) (.node (.node (.leaf (expandFactorLeaf 0x401b1c125040a205a8871165c418808e302c2420a08402d1e182040420e288a1195c410802e200a8a091028e10104d080c18819e21c442510e20cb8821045c41080ba20088b0820510084401916204042058882100644017182040620309309082021016c404d1030420158b0a0918291101d4428925e2088017114203e88211184411b0821025c438810a20c43cf106200a88022284420a1c411510621e0883109b441080e620c428110420ac8821e14423040e21fd8871055c41087f221441cb104212c8821006478684841419708b10074401b14121050c211c88310184785841028804e200fa01831036c4188bd2208401d1614222050420ab882105ac42881da22cb0410812a21c405b100a480c10838e20c4067281031621c9883106d4418817220840b3104213e885)) (.leaf (expandFactorLeaf 0x0))) (.node (.leaf (expandFactorLeaf 0x11ad442a31015c810109fa627448811036458c8c1428a25e22c52a710c28b88821573c45098e22056880a6208084fd11162a41885153ac458aeca208513910425ae886963c40808576f126282388213fe4410aa2a2084de911429cb88b1203445e51006c410388152201a880663c2c28242100c4a291041440691040e2a6488511e9c414714126050e20b788046400a8f0b08307152a4450a9aa2184ff5106282a88211e1c41811a14122060425c0883fa20108820211f2446e514122051a25478809a3c2c2440c0846751044c6090484181080d6201a8d140b190838b14924430827a20678816e282440c0850ab1042b9a885160ec410ae662344c4f1042122880562008e020314bfc430910e240a8d08202123dc40f710044504841818b1ee20c57a7104287588e158e449898d220850b910e2bf488212b8440a91816121060a26228831046440e510054585048c1c888b1220138f0b210830215a74418ab2621447db1009c401d126050a22a58828634302440c084f5f10c2abd882)) (.leaf (expandFactorLeaf 0x0))))) (.node (.node (.node (.leaf (expandFactorLeaf 0x41cd1162018920908203100ac4011303062156883100f441880a220c4181104201f886101dc410806a386060c4299106200da1101821016c41081ca20843711048822cd8418851e20c785089010b0829221c410b1042023883108344194083105d441080b22087868c84101086ae208e841880de234407f10a20328831133c41080b2214401d10044488107084f220c41fb10620138d0b08202101ec41880a223440e710420f98831066c438804e284440808433910420b088216242230416201f88a10314428f0c0a091028e112cc410808a218a0438803248244080843311043828448081c405d11a200b8c0a090828211294410865a208425910a219488228106205f887)) (.leaf (expandFactorLeaf 0xbe5a23461d510e2f04896))) (.node (.leaf (expandFactorLeaf 0x43091057488c1028a88e2084a5710c24468821232c410a80a20854e7104286e893147cc4888d1221e49018210e44436740306275488212ccc410a08620c42291023c98484141880aa200a8f140b083021091441251e12105042095881122c284420c0c402b2e1c127050a287088b1467c4188dd62084f3310421b088052342c60a18473310c20428806e20108b0910302101dc80151a2410504208f880ee200a891828d10c9440f7161220504231688222284080847d510628cc88213b444109e522144967122278f88211b744689b0e20849a9106288088210314401336141210618202288082344c2440c084d9f1042aef8821088440e31c30406201b88036488480a5c44c51012c40271040428b788210bb441bf1e104042199880d2304420a144e7911422ad880563c2440a084d6510421c088336a060c4aad1042ae588510f94403318141210604242389d1452c43881ca201c8802e6420a0844d710744584101091ae23c409910194b881010813e40148a0910282)) (.leaf (expandFactorLeaf 0x0)))) (.node (.node (.leaf (expandFactorLeaf 0x11c94418916e20c40291005c5088814308032504c20808474d10625b08831183c46884d622c40371004c605841428835e21c4da5104232488310724410809a200e8a09102861368c4108782208407310074888102893de2084b31104204f8802e282420a0c412b10a26be8821230c4188fb2214415d10620388e092821610ccc410815230284420a087870584981428939e234415b10420089b19082051015c6090c1018835220843b310425f788210454410803a2c882080848e110a25748831053c4288062302c6420a0c405134221040620108e122020610cec4108082502460874406914422040420128f0e1108282101846860488141093162184ac310623fc883108a4418866220849fd10620ca88211cd4458806a200f8e102021155445880c620128918205107cc488817e201189102021345c4108052200aa108203)) (.leaf (expandFactorLeaf 0x0))) (.node (.leaf (expandFactorLeaf 0x10c044293100e4402d1a18107042cd988d13ab446991005c584881870a436221c8805a2820a085d0510427a5889ba203f8910282122e446bd1036c5850418109b3224c78c120908303172d4410b53222c5bfb1042a0e88716d4c418aec6208567d1142eb58821612c410b19a2445a2f11a2a81882146fc4e4d12204042b3588712eac44bd101ec585041858b3fa2144f25135e44941028acbe2344af31019c40211e24123070e2a358831431c4059181624221070e2b2b88213e744f6b18104042c7988313afc419f1006c58504881c50a20e2284881222080858eb1062bbf883155a4468a19626848e0821f12cf44723106bc4841418b14e2085873104255d883c620088f0b0a0908403134f444e51004450c841860a59a22c5e3f10425c588e42203f8a1028213ab446991005c5848418189c5e233b880424440a084afb107c440773410504297088513d2c44dd101fc48414108b2e200f8802e6864e0c9c583110e2b5c8861728c450a5422445a9910627ae893ce282480a4453e51042b3e8831526c410a3ce218545110c2967886)) (.leaf (expandFactorLeaf 0x0))))))) (.node (.node (.node (.node (.node (.leaf (expandFactorLeaf 0x101cc41a10821045c410802a344060c402510e2014885601063c2c244082c403b10a20248821004cc840c18803224c4031106200d882101b4428e0a110820210434410808e22c40371042049882100544900c70820e21478684841010802e286060c9843310832810420099208182101a441881fe21c4051106382c244081840151004440c10805620dc041880ca23440111412204046c20840f710a38288060c70684841018c0a091820d103bc46881da208401516121040c3448406090845080362084011163030c20738821009c4188026304060840171043424a061c4035104200c883101f4410803a215804188066208904900c58808a20c40d71042010887)) (.leaf (expandFactorLeaf 0x549d12f0c4025141210616285d8943a20f58c1028214ddc403b100d440151814123088a2c2d88715d7c428a86626a3940a082821447c4e67100d4604841810b71e20c58dd1042e1388a160f4410b02a20856e911a2b5788715d84428b48e2084d7f11e5445411a14106042d1888317f44450c30e20852af143345850488181093a221ce880fa3c3028446101c58d310a2fe488a179a4410a8ea23b88b12092030d1614c468a5b228d98a111028214f0c438f3c161050e2ac388217e5c410ab8a24452db1184c452b12105042d648851826c458b9fa24450a711d1441671008441438a64620118802a582c28442100c54dd103ac40a1100ac81410a2362615880b6282440c1c59011042c0688216abc478b95624c5377100ec40351005460504882030bd8221c5353125544029261050e2baf8821709c418b57620860771042b7488514c2441671c44123060e2e2c88b1691c418b3e2228578112229a588aee212889102821540440a910104402f14106042fe888318344410a51a263b881562420a085cb710c2c0e882))) (.node (.leaf (expandFactorLeaf 0x404b1008c4021121050626bb883101c44025126040a225b88510814401b124041e272f8871006c40131a1614121071e20a5880322c2440a0841b3101f4c0c188cfe208485b10a26ac8831049440e7121040620e38803a248083c4205100e48841028936620c4deb1042721882101fc401b281040425cb88211f7c42889fa20c402d1e1814222060c2158893112ec41085ae20c4a7910626e488512bdc4109b8e208484910c205288042282460a7040c31008c494102883222020910820310cfc4188056200e8a21082821257c4788dce20842f310e20e4882a22064442a310420328805a482420a0841ef1018cc0c190052228403b100dc705841410826234682082c43ad106216a88210114403f224040a22f7883101d44051163040c250b883106044057122042c2207885127a443891b22184051100bc5848c14589eea208403b100754841010937e21840df1004468584141097ee21c4b2b10a271f883)) (.leaf (expandFactorLeaf 0x0)))) (.node (.node (.leaf (expandFactorLeaf 0x109244288282234413f10420178c0920205107a44108a8620c416f10620108d0a091028210ed4428802230284440a2858510901058805a342c2420a0c40171c223041c202c8f09102051060443887562084115106241688d104cc49885f220c403f16124041620168803e282084440f110420278b11102021071c419708d10144a040c5885d220c451310622888831089442885be20c480510a209988711fec410807220189018210a74410808a200e89082028010620098e0b0910286100cc40191410404202e8821006c504981088812a208422d10421ad882117c4410805a2824a087c406b104200c880222c2420a0c403b16241040e202b8e0910216100f440151410404200d8f09202071109c41880a66460614404d1a22104062028880722061440c710a22ed882103ac41080e22144155104207388d)) (.leaf (expandFactorLeaf 0x0))) (.node (.leaf (expandFactorLeaf 0x14bfc468a2ee20c574310c2170884fa2014a020310c7440b31e18123060a22648828e201c8a0828e142e4468af96208524310429f388214cbc4308a9620a18d0c0908306138744108fc620b78803a2420a0c4c1f11c2bda887158544188d822022880324460a284c9f10e244f88066286480a3449b5113345081010808e201590026286440c3850c510429958821372c418ad32214586110c2783883106a440111624522060c2386888fe282440a084c811042ba2883148ec4388fda21218a091828b164e44388072201b8f140a111038a1496c418a79a208512b10c25b1882154ac41086f621298d12082821383c410a11220851851062741882155ac488ab7620c507310a2b6a88515ec44589a822144c4b11a2b2788215e8c410a21a20859151042c87885142044288dbe20158802a3c2420c08412b1022440191a123060a2bca89313e1c42883ba2008960a1118313)) (.leaf (expandFactorLeaf 0x0))))) (.node (.node (.node (.leaf (expandFactorLeaf 0x10064401530306202088210114410e0c1908202110dc45882462084075116202388310484410810a22840291c30306201e8821008d0840c10d0b191020a1027c4288096218406d10a2158882104644129087100ec4888066228402f3220304220f882101ac410854a2087058510101881ea21e0041940961012441083ce20c4033104302c282460a34404512620f08831c143220404201c8862a10620088c111020a10774418808220c40231005c80c108212214401f1c141040420e88831005468604101080ba20c40bb10620258821e1816121051620148a091821710044785081010d0b0928205100c4410803e200c901821014c468802a2c286083c405910420138804620614403f1062864c064441c3106203e882)) (.leaf (expandFactorLeaf 0x63a11042d1688b17cbc438bc4e2145fe510e307388e16c54450b7fa214630711a2a3088db6223a8e0b093038514cb4502f13b2c5041498b972214630510e2ba88aa8a202c8b08282162744dd71004470904881c10be0620c5c21114310a88d16894410a5aa27e389ee62820a0858051289c6860504a41c389d4e20938811a202188076342c28444142863831042b648ad662c8420a585d7510a2d8988d1558c5247119244881410b17a29c692111828b17f4c438c01e20860a910a31798821617c506f1015c685041810ac3623528805a344c24e0e1464cb126327e883151c44f7f11564508881810aa7e27c9882a2204588282168b44b8bc4e214566113da441391a123060a30918871657c56df22204042c08898422060880422820c085bfd1042a3088db6223a8e0b092838516ed4438ad0e29e9880b24820a2c5ab911627f189b3a2398881aa2820c44630510431cc8871801c438b8422085a4b12229c28a57a206a8f0c0831316894410a762283b88db24460a1c5c9f10e27538824e204688086201d8d0b0a1108503175d4428c03e2145897156d4785041430b17a29c6921110286))) (.node (.leaf (expandFactorLeaf 0x40ad1018c40131620506254b8851466441880e220088c1209203071017c40331005c984143880ca20108802e28a0a0c552110a2535883100ac401b100544a014288e2220c4409109fcc0c18839620568a09182871011440411a261210606296f88b10ccc40c3124040a20508803a20088e0a0830711894418aa222084a9110c2283880626440808516f10620c38806a200ba020310914403112704142222880ee482081c412110104401f122050424dd886126f44108fee20c498710426c48911211c438a0be208454b1014c490102885d620199a0820b102dc40831005c4881410a22e208519b10a272888214ba4430a7fa208409f200a450484145880c63c583440a084de710e24dc88710ad4404f241210504286888314a44410913a20c51f910a24b18821081c41bd1a1040429b388213d04410807220098c0b1a08306129cc45881e6200d9b090828514f7c4108f22208419b1016440212040424a2883110fc404310064410289f4a20c54b510427e088f)) (.leaf (expandFactorLeaf 0x0)))) (.node (.node (.leaf (expandFactorLeaf 0x44e310624fb8821140c430805e200e8c090828b10dbc4188aae21440d510623268871008c4017141230522203b8a093020d10054401324122050e20f98a15610620098c0b0a0918311131ec48898e6234482b10423ad88312284438832e20c40191e2a1040a218a88c1249c41898d6208409310044504841410808a200c8b09082831221449882e223440a51008450410108a122084059100dc4881010816e302480814439311c20fe8821005c4015181420514201e8802ac060c401b10044588881450920220c4645104209388510ba44308052200b8a1108282100bc5849c1028818222c42cb10420348f0d1020212394418841a2084171104203899281851007c40111e141050c20098c0a11202a2101cc401d2210406253f8821017c78c841018831220c426910a203d8c0b0a082821088c4188092382c2440a144031181614121060c20fd885100d4b848410188056200b8f10202)) (.leaf (expandFactorLeaf 0x0))) (.node (.leaf (expandFactorLeaf 0x165e441893aa201688032302520c4451b911c20d0880da401f8802a2c20c2c56751042a298851392c4ac71814105162a7b8861235442f1100c4984841838ba262085b331162df188511d04449b101446850418889d1620098802230288420e0c50451186c508881410b41a22859f91042d0988214874410b70e20854d710e277f884be20258910282133fc49dd14124050e2e11887162c4438b2de21c5b4710e2af2882133e4407910134c8c1428ab7221c53cf10a24678814e2024931108303165dc4a89b6624e48c0b082871463c42896e2205188056306420c184109102bc40a910064588881c309e3a20b488022282460c74548510e2a9c88215774438b32221450a510e26d888322200a8d091030215734410ba7e2144ffb1226c504881410a7ba2284a6d103bc40171c14122070428da8821020c404f1005c58508ac1c5890fe22f68859e2082c57991042c9288315b9c410b7e2214593f10428dc8861514c428a85e2184ba31013440211e16141070c232688a7a4c286420c0c5be31042bdf885)) (.leaf (expandFactorLeaf 0x0)))))) (.node (.node (.node (.node (.leaf (expandFactorLeaf 0x100bc410804a20c404910420b58821059c41080e620c403510620178851008c585041038804e208426f10420b18821005c784841010802a386060c40a310c2c48246082c4013224030a20ae8821056c41080822304015181220404204f8821030441950854211420118c09082031009441080324c2060840211c2030421298851053c41081e2218401f1005c40c1081da20c401516221040420738851a261210406202a883108ec4108052208402b10a2024887101fc4121083100d4410802e484060860584901028827220870c8c0c28812223440211005440c1081ba208422910a201d8831006c58488101081b621440ad10620288821c16141210504206b883100f441080462089888c0c888036200c88185)) (.leaf (expandFactorLeaf 0x18edc468b20620c4f011394c4017162442207042ab98957a205a8806e20a085da51062f8a88317554470b8ca21c527d13d6440671614122071c2cc18821716c428ba1622c57eb14bac4019104042ef688216bfc438c1f6238595510c2d34882135144811117e4401f181410704311f88317c64430b1d2208513f14014416f322050a2de688217474410a90223cb881164c282420e085da31142b1b8a3da384440a145ce31042c968821548c544314124052a2dec89114d8c434b105b4405f123060a2c2888b171d4418a4de21e78814a50284440e184f2d119ac42c7104645841830ad522b118910205170ec430b64622c4f011394c40171624421070e308489317ed4458ad22254e880262c4840c084973110a441bb1021c401514122080e2e8f88217554410b92e21c527d13d644067161412107142e61885143fc504b100ec689041810c57e2085af71042f418861742c410c2fa2185dc91042a4688b3a215a9a08282183ec430987e23d48812e20128b21103821604c410b4d22085b191042fc4882))) (.node (.leaf (expandFactorLeaf 0x4081100744015222050a209288062304420a0c45c510420e988142342080841d5100950841018824220748a090828211b2c418815220448d182031022c404724122052220308c0b12111031312c64410840e2009a110202112a441087062012b018312b54410a44220841a1200544881030a43220878a86058504881cb08f9620880131e1c3210516249488314814410841220198b091028610ddc70504901458861620108b091028211cdc4109c5620840d31007640c188f4a24c4c7f10420478805238282420c1c40572005488c1028a12621841ab1006c6888414108b9622c4123100fc5048c149880ea20288f0b08287126744389c4e208513710c209d880e648208444965104275c88c110844109ab620852d110428de88210afc78d04109881a2302c286420c3c414f2614124052e227888d105bc408d141210514212488176244080849e1104295588210d7440171004481010855a20268b102031025c401316224051e260488312ef443894a220c4ff7104203d8c1b0a08282)) (.leaf (expandFactorLeaf 0x0)))) (.node (.node (.leaf (expandFactorLeaf 0x4a53104400b88511e24418807a2c282460a5c40bf10421ea8851164c41081ae20c405d10064488103083a6208411d104205f88210354418e1a092021f10efc43888e220c4237104203a88046242080c4025341220404204c8821038c430806e302c2440a08413710420398a111820b100ac401914121051420318b0a091028610b0441082922144341104205688210064b0c0c188e7620841131042009923818311cc441880a638282420a1c40211a14123050e20088c0a1118291100ec40151a1040e21d7885106d4418804238284420a0c4209106219288310724410803e2c282480a744035325030a206b883108bc42880b248442080c40f110420458821e1c14321051a20608821007470c881010832221c4583116201e951018210c3c418837a21840f510a201392092021610fa4410803220088a1108283)) (.leaf (expandFactorLeaf 0x0))) (.node (.leaf (expandFactorLeaf 0x1498c430841a2062880262c482460e58596710a2c6d8821280440211007468504881c10a02e2084f6f10626088845a38282420c305589146288188714ea4458842a21018803234282440e1848091168c406910404269f8887a284420a0853591042d58882107dc40bf1c1624222070c2543888f6201f882021599c470b21a21c4e0b104266588232200f89102821686c4109bfa201d88036282440c084f4d106297b885144944288ad22075880222c284420e1c500310425ab893b23020808420f10154401b1a161412208142c5488515894428a6322084c791022c685048c18b0ae7e23c590b10429e088d1151c401b1005440131e122070e26638f0c0b12091039611e6443d71816122060426938817a20148a0828214474418a1b62f44f8510426da898de206085b3711a21a98805e201188026282460e84526910c262c880822013920828215ebc428adc2208403d1005440113814125073a2b1588711d1c45a31c123050a240f880e6200f8a11103061476c450810a20098e150c0a111041314a6c410907a23518f0a0828215084410962a20418d0a111030211324403910074685048c1c389836210c8f0b08287)) (.leaf (expandFactorLeaf 0x0))))) (.node (.node (.node (.leaf (expandFactorLeaf 0x4037182210404200d880322440808407f10620398821017441081de20c437d1045c20842cf106201a880662061440131c16121050a200d8a0928207103744588c02214402916143040621078861004c68c84105882a62084029100444881010814222841c310a20df882110cc410832620c405710a200c8a092820b100d478504101080262c24a084c4055104208b8851023c41081ce21840251a181040422e788710184410809e22c60c980cb88466208405510e20178b0a090828310144418822221440b31064009885100649088410188826208402916222040c201c8b091820a108b446950851007c401b30306201b8e0a0821d1e1c163040622058821006c585048814308b562084031100544841010806a200989082021018c430818a214402f182210406e42144591104204488b)) (.leaf (expandFactorLeaf 0x0))) (.node (.leaf (expandFactorLeaf 0x503f104204e880b6382c282440e1846f9107746841010a8b62084eb1106222d8804234302440c084685100c460584841818875e203b8b111828d149dc458a97221447d7100dc4019121050628888831468c4288bde22c189082021423c428951a21c42891026c40152210516271b88311ba440dd1004c41068abda20c55eb10c20a6880e6308420a0c46151042c504881410916a2084a5d10428f588a14eac41083ea20178d0b111030610dfc40511005448c1450aa92244481910625d488210a5440dd42204042223880d2284460a1c4185105447060414589e0620c531310c219088046200d8b182831456441085ea202d8807e2420a14415f1042c4025304062184882ba448081451751162ae388210474402d12b040a24ab882153c4410809a201f8806a284440c2c41b31005c7858504881c50a80a214531b10e2aab883104644033461040a214288476284420a18518110c266288214c1c468825620448b0a1110306133dc410838e2028880262480a284f3310c2b688821095441f31814105042874882)) (.leaf (expandFactorLeaf 0x0)))) (.node (.node (.leaf (expandFactorLeaf 0x10554438865220c4bbb12e265f8821049450c8c105883c2208401d24128040e2095880264440814405d1008c58504141083ca26849e3104251088311e7c4988b6621680470806a201091202071060c41080226c644082c4b8510420118802a484420a1848f3104275d885126bc410815e200d8b09082861048c98508107080a2684440808411f102e440c108f7e20c48ab106201b8d1130205116bc418805a4824e081c44ff10620b488310104686050c14308042200891302051083c41884522084e95104219e88b11774418827a20c46d110621fb8831063c41091a620842e510420448805e24608144c4d10c200d8802e302c2420c1c4aa3104200c8802e382c40a0840131004450c8c14388ffe29446451062025880922c4080840cd1007c48c10688072342c4460a7440471010c7041010885e22c40111a26124051624be882112fc410823e20089110205)) (.leaf (expandFactorLeaf 0x0))) (.node (.leaf (expandFactorLeaf 0x16264428b7ae268559f1162bff88515af44b8b4e62084697116e44533125050a2e9789115c14438a6f62145b77114291188042200e8d0c120838716d94410ad6a2185cb310425a288336206a940a083021329c4a131031c8841410a62e23ee88072408085bcb1062b238aa17614468a20a25978c0b09083021718c418ae2e20c5d3b1042590882ce203088026282460e445a6310e2e7088d1194443131053c40451220604257288a4e204f880262820c084e13114e440e5161210604287a889e6200e921028316a74468a7f62345c7f10c2b8a88615334430b44621458c910a2ddc88d1695c5109f7e21589c0a1028216a1c410b27a208522f128e4401912105042290886162105880422460c144f9110a9c403124122060427698938638302c20c0856b71062b2288216884410a7ae24c58c11062cfd89312b4c49f3101644017105162deb88215ffc410a6ca20853ff1042c35883174bc470a78e22c51ab1092440f9141050e2f91885)) (.leaf (expandFactorLeaf 0x0)))))))))

def value (i:Nat):Nat :=
  match wy valueTree (i/64) with
  | 0 => 0
  | r+1 =>
    let width := (r+1) &&& 127
    field width (r+1) (7+width*(i%64))

def row (i:Nat):Nat :=
  match wy factorTree (i/64) with
  | 0 => 0
  | r+1 => (r+1) >>> (832+field 13 (r+1) (13*(i%64)))

def base (i:Nat):Nat := row i &&& 127

def we:Nat → Nat → List (Nat × Nat)
  | 0,_ => []
  | count+1,d =>
      let w := if d%2=0 then 3 else 13
      let i := field w d 1
      let e := field 4 d (1+w)
      (i,e) ::we count (d >>> (5+w))

def factors (i:Nat):List (Nat × Nat) :=
  let r := row i
  we (field 4 r 7) (r >>> 11)

def qa (n:Nat) (f:Nat → Bool):Bool :=
  match n with
  | 0 => f 0
  | n+1 => f (n+1)

def checked (i:Nat):Bool :=
  qa (value i) fun n =>
  if n=2 then true else
  (factors i).all (fun ie => decide (ie.1 < i)) &&
    qa (base i) fun a =>
    zq.qB n a 70 (zm.qC value (factors i))

theorem qb (n:Nat) (f:Nat → Bool):qa n f=f n := by
  cases n <;> rfl

theorem wc (test:Nat → Bool) (start a b:Nat) :
    zm.wb test start (a+b) =
      (zm.wb test start a && zm.wb test (start+a) b) := by
  induction a generalizing start with
  | zero => simp [zm.wb]
  | succ a ih =>
      simp only [Nat.succ_add,zm.wb,ih,Bool.and_assoc]
      congr 2

theorem checked_eq (i:Nat):checked i=zq.zR value base factors 70 i := by
  simp only [checked,qb,zq.zR]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_0:zm.wb checked 0 256=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_1:zm.wb checked 256 256=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_2:zm.wb checked 512 256=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_3:zm.wb checked 768 256=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_4:zm.wb checked 1024 256=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_5:zm.wb checked 1280 256=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_6:zm.wb checked 1536 256=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_7:zm.wb checked 1792 256=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_8:zm.wb checked 2048 256=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_9:zm.wb checked 2304 256=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_10:zm.wb checked 2560 256=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_11:zm.wb checked 2816 256=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_12:zm.wb checked 3072 256=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_13:zm.wb checked 3328 256=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_14:zm.wb checked 3584 256=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_15:zm.wb checked 3840 256=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_16:zm.wb checked 4096 256=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_17:zm.wb checked 4352 256=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_18:zm.wb checked 4608 256=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_19:zm.wb checked 4864 67=true := by decide +kernel

theorem all_checked:zm.wb checked 0 4931=true := by
  have tail19:zm.wb checked 4864 67=true := dag_19
  have tail18:zm.wb checked 4608 323=true := by
    rw [wc checked 4608 256 67,dag_18,tail19]
    rfl
  have tail17:zm.wb checked 4352 579=true := by
    rw [wc checked 4352 256 323,dag_17,tail18]
    rfl
  have tail16:zm.wb checked 4096 835=true := by
    rw [wc checked 4096 256 579,dag_16,tail17]
    rfl
  have tail15:zm.wb checked 3840 1091=true := by
    rw [wc checked 3840 256 835,dag_15,tail16]
    rfl
  have tail14:zm.wb checked 3584 1347=true := by
    rw [wc checked 3584 256 1091,dag_14,tail15]
    rfl
  have tail13:zm.wb checked 3328 1603=true := by
    rw [wc checked 3328 256 1347,dag_13,tail14]
    rfl
  have tail12:zm.wb checked 3072 1859=true := by
    rw [wc checked 3072 256 1603,dag_12,tail13]
    rfl
  have tail11:zm.wb checked 2816 2115=true := by
    rw [wc checked 2816 256 1859,dag_11,tail12]
    rfl
  have tail10:zm.wb checked 2560 2371=true := by
    rw [wc checked 2560 256 2115,dag_10,tail11]
    rfl
  have tail9:zm.wb checked 2304 2627=true := by
    rw [wc checked 2304 256 2371,dag_9,tail10]
    rfl
  have tail8:zm.wb checked 2048 2883=true := by
    rw [wc checked 2048 256 2627,dag_8,tail9]
    rfl
  have tail7:zm.wb checked 1792 3139=true := by
    rw [wc checked 1792 256 2883,dag_7,tail8]
    rfl
  have tail6:zm.wb checked 1536 3395=true := by
    rw [wc checked 1536 256 3139,dag_6,tail7]
    rfl
  have tail5:zm.wb checked 1280 3651=true := by
    rw [wc checked 1280 256 3395,dag_5,tail6]
    rfl
  have tail4:zm.wb checked 1024 3907=true := by
    rw [wc checked 1024 256 3651,dag_4,tail5]
    rfl
  have tail3:zm.wb checked 768 4163=true := by
    rw [wc checked 768 256 3907,dag_3,tail4]
    rfl
  have tail2:zm.wb checked 512 4419=true := by
    rw [wc checked 512 256 4163,dag_2,tail3]
    rfl
  have tail1:zm.wb checked 256 4675=true := by
    rw [wc checked 256 256 4419,dag_1,tail2]
    rfl
  have tail0:zm.wb checked 0 4931=true := by
    rw [wc checked 0 256 4675,dag_0,tail1]
    rfl
  exact tail0

theorem wH (i:Nat) (hi:i < 4931):(value i).Prime := by
  apply zq.prime_of_hybridRangeCheck value base factors 70 4931 ?_ i hi
  have heq:checked=zq.zR value base factors 70 := funext checked_eq
  rw [← heq]
  exact all_checked

def wD (values:Nat → Nat) (ms refs bound i:Nat):Bool :=
  let m := field 27 ms (27*i)
  let ip := field 13 refs (39*i)
  let iq := field 13 refs (39*i+13)
  let ir := field 13 refs (39*i+26)
  decide (ip < bound ∧ iq < bound ∧ ir < bound ∧
    values ip=6*m+1 ∧ values iq=12*m-1 ∧ values ir=12*m+1)

theorem tripleRefsCheckAt_sound (values:Nat → Nat) (ms refs bound i:Nat)
    (hp:∀ j < bound,(values j).Prime)
    (hc:wD values ms refs bound i=true) :
    (6*field 27 ms (27*i)+1).Prime ∧
    (12*field 27 ms (27*i)-1).Prime ∧
    (12*field 27 ms (27*i)+1).Prime := by
  simp only [wD,decide_eq_true_eq] at hc
  obtain ⟨hip,hiq,hir,hep,heq,her⟩ := hc
  rw [← hep,← heq,← her]
  exact ⟨hp _ hip,hp _ hiq,hp _ hir⟩

def zW:Nat := 0x5bc935aad13123465a56e6760e0c885f6988c16df01df8e9e640e8b94ea886c0f6b0cbc31398037f3ad47e555561e74a0ffb812f962ca3c74b643775887f37b88efe4e69c45ab7354fc3a6486d48bd8e2c165719b2a206984f6f56495c8f611a7331214991e3ec4868765d700df31951a4dcfa319a5245d88858b05e6414c931a2731e5c49e8c388b5f0c106cd3c1efa2083a694f86e245a0cfb188187a3f02e27d00570acc0a421a81357ecc247983044c740081b0fc0f491501cd2a483659f206680280c14e0816c84902af5bd05101fa098c48812014f021f60c0400a12078c24c0e3c7c01ad8710329ee805f74e40b4041015373c028019a04b742c08e483810c55201f9ffa03ba29007074c80d4149019008402f2ba005904c80a7e8c013c9dc02552b40466700084c3900fa64201d824c037a5d006906f00c63c20175f9c02c169005327e009cec001281fc022eaa0041d85007c2a600ea2f401ba91803434b006274600b9a8c015e19802943c004dd3c0092e000115008020bfd003dc3e00748f000dc198019f370031026005ca4800aeb300149830026e080049524008aac8010635001ef32003a9f8006ebe000d0fd0018abc002e8a0005882000a78f0013c86002550c0046a800085df000fd9a001df780038ae0006ca2000cdc00018744002e33800573a000a4a800137800024b88004574000841e000f94c001d628003796000690a000c68400176b0002c3e000538e0009eec001321800241800045ba00084d0000fa78001da600038ce0006b80000cba000186b0002e7200058e8000a9b800140a000268e0004a780008e080010c200020280003da800070d0000d7b00019a200032140005fd0000b3c00016460002a5c00050580008c600010e200020980003f9800075d0000e620001b9800035c00005f60000b4200015a800028f80005000000980000122400023a000041500007f80000f3c0001d1000038900006ba0000ca800018100002ef000055a000096400011a800022b000042400007fc0000da00001a9000033600005900000b1800014f000021e000036000006180000a10000138000021c00003c800006e
def zV:Nat := 0x3129892c00622b1117f2c416202fc987ac3c5f630e186ebe161930c57b2c276132f41842c205e4b071836bc460ab05177cc0d6062ed980ac045d6aff97faba75fc2fdd740bf15f82e617d2be85c92f797bab895eb2f556febce5e6ade978cbc55b72f0d784b695de2eed6c2bb45d9ad61758bab5a92e91746b475cf2e75684b975cb2ced71ab8c5972e2170eb245beadf1632b785bbac416dab6c585ad996cab055b02d7d5fab565aaabcd6a0b4f575ad1968aae15a02cfd5aeb3959c2b31654b295612c8163eaba58bac59564b0f5872aa9612b085502c0d604a9857e2bed524af15782a255d2ae85422b7d5bca7a56aab514e2acb565298d580abf52caae156ea525582abd492aa8553a8f953ca9d51a2a5d52ca2a5472a3543ca875432859506a82507a9dd4eca06536a9b13f2a6052fa7c54aea564f4294149e9df522a9113aea3c51da739464a314e2a8954489b950ea871360a1550a269941aa0c4cea8114069944fb27d53149ed4f626093ca9e44bd276d3b49734e927452d29cd4e625713829c04a8a6d53689444d726b52789a34d124c9334999495264d3249224c3261522c9814c0241d2f297847ea5c92e28f14b2258d1cc95a4aca35929e94e465a50d2848c549d24e516c930497a2a524c925451a47d23c89348aa45110e90548221f91f68fa43b23bd1dc86c47123850c28d4469a1651928c8426a31118684545aa2d106a8a8453a0a113c89d40e2245120815442a21100c87c43d9fe50e48713f621ad0d47e4430217cfac85842b9f1d09684a3de21090827b141920c4f4e8274131e8503681a3cc2051026788402a010eec7f83fb9dacfdc7ed3b01f98fca7553ed1f64e967cb3e51cf4f7c7bd3969eccf647203d51ea4e287a33d11c08f3879b37c1e30f166e73be9df0dac76f3b71b2cec676235b9d6ceb46ab3a79d38d367443a19a30e6c7353411cace5467738e9c70cc8711388195ce027003269bc8de263e3701b7cc5c6d536a1880d8e6c630a1ad0d665fc3531a94bde69734b178cd126882eb19e8cf25c433719b4b6a65c32d966cca26502c59918c8a57331998c8ac4624311955cc3861b2a51830c1653430017fca545f22f89460bcc5e52819768bb24f62e697309d25ba2dc9354b4c5a52641650b264ba2c3961895c5762ba9278ace566249156cab447c2a695308ea53e29e91a0a6052f22e9478a3a445286943086c4ff27f10a49cc4e520493609ae3f5266132c7ce4c025f8f8096c4b51e892909463bd250127c7724912480ea08fc47d1cb91648b036722591286b843a21c8d308664321a3107483832520990486344012000c307e83f31810f4079e2da1df8ef85863af1d70adc73e39e1518e5872a29f1c00dfc51e3741b989fc6da36c13d8d3869a25a1a40d1c4a8331198091464031f11b0c506262301820c0c4442ec17588445bc2dd1050b505a62031590ac43d828b14507204ee2760da89bc4dc1af12f897833e25612a866044a2240b4087843a16410b08542b81f80fb84e43ec1f509c07943c812a0d286901fe1660b2834429c14d05f84842400a208c846013c0fe07e82301ca0e404003581aa078

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000000 in
theorem existing_refs_checked :
    zm.wb (wD value zW zV 4931) 0 233=true := by
  decide +kernel

theorem existing_triple_prime (i:Nat) (hi:i < 233) :
    (6*field 27 zW (27*i)+1).Prime ∧
    (12*field 27 zW (27*i)-1).Prime ∧
    (12*field 27 zW (27*i)+1).Prime := by
  apply tripleRefsCheckAt_sound value zW zV 4931 i wH
  exact zm.wd _ 0 233 existing_refs_checked i (Nat.zero_le _) (by simpa using hi)

end zi

namespace zi

theorem low_range:∀ n:Nat,2082 ≤ n → n ≤ 10^18 →
    ∃ p:Nat,p.Prime ∧ n ≤ 5*p^2 ∧ p^2 ∣ n.centralBinom := by
  apply zp.low_range_of_triples
  intro i hi
  exact existing_triple_prime i hi

end zi

namespace zo

def wB (values:Nat → Nat) (primeCount m ip iq ir:Nat):Bool :=
  decide (ip < primeCount ∧ iq < primeCount ∧ ir < primeCount ∧
    values ip=6*m+1 ∧ values iq=12*m-1 ∧ values ir=12*m+1)

theorem tripleCheck_sound (values:Nat → Nat) (primeCount m ip iq ir:Nat)
    (hp:∀ i < primeCount,(values i).Prime)
    (hc:wB values primeCount m ip iq ir=true) :
    (6*m+1).Prime ∧ (12*m-1).Prime ∧ (12*m+1).Prime := by
  simp only [wB,decide_eq_true_eq] at hc
  obtain ⟨hip,hiq,hir,hep,heq,her⟩ := hc
  exact ⟨hep ▸ hp ip hip,heq ▸ hp iq hiq,her ▸ hp ir hir⟩

def lower (m:Nat):Nat := 96*m^2-2*m

def upper (m:Nat):Nat := 108*m^2+3*m-2

def zA (ms:Nat → Nat) (start lo:Nat):Nat → Bool
  | 0 => true
  | count+1 =>
      let m := ms start
      decide (5 ≤ m ∧ lower m ≤ lo ∧ lo ≤ upper m) &&
        zA ms (start+1) (upper m+1) count

def zC (ms:Nat → Nat) (start lo:Nat):Nat → Nat
  | 0 => lo
  | count+1 => zC ms (start+1) (upper (ms start)+1) count

theorem zB (ms:Nat → Nat) (start lo count:Nat)
    (hp:∀ i,start ≤ i → i < start+count →
      (6*ms i+1).Prime ∧ (12*ms i-1).Prime ∧ (12*ms i+1).Prime)
    (hc:zA ms start lo count=true) :
    ∀ n:Nat,lo ≤ n → n < zC ms start lo count →
      ∃ p:Nat,p.Prime ∧ n ≤ 5*p^2 ∧ p^2 ∣ n.centralBinom := by
  induction count generalizing start lo with
  | zero =>
      intro n hlo hhi
      simp only [zC] at hhi
      omega
  | succ count ih =>
      simp only [zA,Bool.and_eq_true,decide_eq_true_eq] at hc
      obtain ⟨⟨hm,hl,hu⟩,ht⟩ := hc
      intro n hlo hhi
      by_cases hn:n ≤ upper (ms start)
      · obtain ⟨hpp,hqp,hrp⟩ := hp start (by omega) (by omega)
        exact P156.wa (ms start) n hm hpp hqp hrp
          (hl.trans hlo) hn
      · have hp':∀ i,start+1 ≤ i → i < start+1+count →
            (6*ms i+1).Prime ∧ (12*ms i-1).Prime ∧ (12*ms i+1).Prime := by
          intro i hi0 hi1
          exact hp i (by omega) (by omega)
        exact ih (start+1) (upper (ms start)+1) hp' ht n (by omega) hhi

end zo

namespace zg

def data:Nat := 0xf1a1b8000000211ae411f00000001090d744f80000001201cb2ff000000003bbbfc8800000000623b504f00000000c4faadc080000000706a1451000000004479837f000000028cc8facd00000001c9a879c780000000f9a800000000000148f78d0dc00000000677208f80000001d6a6ba27c00000044ff6597f80000002c385fe440000000189a5a82780000000a79556e0400000000e250a28800000004954c1bf80000001d0047d668000000022343ce3c0000000e0e40000000000007db3c686e0000002a1e39047c00000010f535d13e000000052432cbfc0000001a5a2ff220000000069a2d413c0000002db02ab7020000000a03285144000000003e260dfc000000183b23eb34000000037d21e71e0000004ef42000000000003a961e343700000002f71c823e0000001aa01ae89f00000040591965fe0000000ae217f910000000113d16a09e00000014a6155b8100000025ee1428a200000012be1306fe000000261c11f59a00000029c210f38f0000001f0d100000000000073e0f1a1b800000241c0e411f00000003ee0d744f80000007800cb2ff0000000bd10bfc8800000011780b504f000000065f0aadc0800000011a0a14510000000d4709837f0000002e1708facd00000016880879c780000007110800000000000390078d0dc00000016f07208f8000000d8006ba27c0000014d006597f800000019b05fe44000000050905a827800000019b0556e04000000048050a28800000097704c1bf8000000e1e047d668000000ee3043ce3c000000d0a040000000000111303c686e000000282039047c000000524035d13e000000eed032cbfc00000142302ff22000000123902d413c0000009e702ab702000001cf5028514400000092f0260dfc000000d2c023eb34000000cbb021e71e000000169020000000000181401e343700000285901c823e0000003ed01ae89f0000010fd01965fe000000083017f910000000c29016a09e00000020d0155b8100000036101428a2000001de501306fe000000b56011f59a00000023a010f38f00000082e01000000000014e600f1a1b80000007800e411f00000197d00d744f80000092900cb2ff000000e9d00bfc88000000d5900b504f00000030800aadc08000008d700a1451000000ee1009837f0000000ad008facd00000049a00879c78000009730080000000000f1c0078d0dc00002cc6007208f8000001ef006ba27c0000287a006597f8000051c7005fe4400000009e005a8278000026bb00556e040000173f0050a28800000089004c1bf8000002df0047d6680000074f0043ce3c000007a500400000000005ed003c686e00000eac0039047c000005a60035d13e00000df90032cbfc000013ec002ff22000000289002d413c000006a5002ab702000027090028514400000aed00260dfc0000023d0023eb3400000d4b0021e71e00000bd80020000000000824001e343700000266001c823e0000055a001ae89f000021cd001965fe000003520017f910000013810016a09e000011e000155b81000001d5001428a2000006e3001306fe000026a40011f59a000010db0010f38f00000be8001000000000035b000f1a1b800005fa000e411f000000f5000d744f80001b2b000cb2ff00000c63000bfc88000004a2000b504f00000c26000aadc080000200000a1451000007a30009837f000001e30008facd000004d0000879c78000116100080000000001d300078d0dc00006a60007208f800007670006ba27c0000e9e0006597f80001d5b0005fe4400003e9c0005a827800002b8000556e04000027300050a2880000f750004c1bf800000eb00047d668000005b00043ce3c00004f400040000000002a50003c686e000029500039047c000063600035d13e0001a6a00032cbfc00001860002ff2200000e050002d413c00005330002ab702000041e0002851440000110000260dfc000138100023eb34000035a00021e71e0000d5e000200000000095e0001e343700002740001c823e0000bd70001ae89f0000cc90001965fe000002300017f91000002e600016a09e00006d7000155b810000ee10001428a200003ec0001306fe00011f500011f59a000081500010f38f0000215000100000000066c0000f1a1b80009dd0000e411f00005380000d744f8000f0e0000cb2ff00019b90000bfc880000da40000b504f00005b40000aadc080006ed0000a145100001b200009837f000036a00008facd0000f5d0000879c780006850000800000000b1f000078d0dc000d4600007208f80006cd00006ba27c0018e500006597f8000d1700005fe44000037400005a82780003570000556e0400033a000050a2880009a300004c1bf8000ae5000047d668000da8000043ce3c000c1f000040000000058900003c686e000a10000039047c000173000035d13e0006d2000032cbfc00022700002ff22000081b00002d413c000e6a00002ab7020006ee000028514400066f0000260dfc000873000023eb34000189000021e71e0003950000200000000a3b00001e34370004a000001c823e0004dd00001ae89f00023900001965fe0001a5000017f9100015ba000016a09e00040c0000155b8100080700001428a20008a500001306fe0009ee000011f59a000527000010f38f000233000010000000059600000f1a1b80008100000e411f0005e600000d744f8022ec00000cb2ff0010be00000bfc8800039000000b504f0007b300000aadc080002b00000a14510008cf000009837f00133b000008facd0003c300000879c7800a2700000800000002c80000078d0dc007c4000007208f800e89000006ba27c00b2e000006597f800902000005fe44000dbe000005a827800d8000000556e040009d0000050a288004ee000004c1bf80000e0000047d668002370000043ce3c002d30000040000000cd2000003c686e001e10000039047c008930000035d13e00d580000032cbfc00195000002ff220002ee000002d413c01f91000002ab702018ef000002851440067800000260dfc00cd70000023eb34003550000021e71e005330000020000000a5e000001e343700153000001c823e00137000001ae89f00634000001965fe0048d0000017f910000a30000016a09e001a500000155b81002c5000001428a200c15000001306fe008d10000011f59a0104f0000010f38f00319000001000000062b000000f1a1b8093c000000e411f004d4000000d744f80a78000000cb2ff00217000000bfc8800641000000b504f00168000000aadc081d4f000000a1451000270000009837f002f70000008facd00020000000879c780cda000000800000019300000078d0dc0f930000007208f8214d0000006ba27c09850000006597f806950000005fe44001b60000005a82780226000000556e0404d900000050a288010b0000004c1bf8029e00000047d66801f000000043ce3c02600000004000000bb00000003c686e007a00000039047c067200000035d13e03b700000032cbfc065a0000002ff22004d20000002d413c02c20000002ab7020b8a0000002851440029000000260dfc0bd900000023eb3403b400000021e71e03360000002000000b480000001e343700120000001c823e017d0000001ae89f01b10000001965fe0a0000000017f91004db00000016a09e0079000000155b8105820000001428a2008f0000001306fe12b200000011f59a005500000010f38f03650000001000000c1c0000000f1a1b80fa0000000e411f005a0000000d744f875d0000000cb2ff084e0000000bfc880ef20000000b504f03ca0000000aadc081750000000a145100b800000009837f01ac00000008facd00ca0000000879c783390000000800000152000000078d0dc18900000007208f87f800000006ba27c05300000006597f83c000000005fe4401de00000005a827846f0000000556e04250000000050a28854e00000004c1bf8087000000047d6680e3000000043ce3c089000000040000031300000003c686e4b1000000039047c703000000035d13e588000000032cbfc00a00000002ff22031500000002d413c10400000002ab702a2600000002851449480000000260dfc558000000023eb34054000000021e71e786000000020000055d00000001e343723400000001c823e6e500000001ae89f2d300000001965fe60f000000017f91001b000000016a09e5010000000155b8117700000001428a221f00000001306fe683000000011f59a248000000010f38f26b00000001000008a600000000f1a1b89100000000e411f0dc00000000d744fa7600000000cb2ff1d700000000bfc881fa00000000b504f07d00000000aadc080800000000a145100e000000009837f391000000008facd0b100000000879c781900000000800002e20000000078d0e044000000007208f81a000000006ba27c25000000006597fe8c000000005fe44161000000005a82798600000000556e05500000000050a28a9b000000004c1bf83b0000000047d6685b0000000043ce41c500000000400001a1000000003c686f510000000039047c280000000035d1409a0000000032cbfce6000000002ff22036000000002d413f2a000000002ab70209000000002851490100000000260e008b0000000023eb34bc0000000021e7250a00000000200007f1000000001e3439b0000000001c823fbe000000001ae8a01b000000001965fe050000000017f9130e0000000016a0a5a900000000155b8146000000001428a317000000001306fe520000000011f59a190000000010f3900d0000000010000392000000000f1a1e3c000000000e412267000000000d74512d000000000cb2ff6e000000000bfc8851000000000b505419000000000aadc145000000000a1454d30000000009837fc10000000008facd5c000000000879c93d000000000800022d00000000078d11b4000000000720915b0000000006ba28940000000006597fae0000000005fe45c1
def refs:Nat := 0x4d0a68332a9a04cfe64b33e99ecc8a67933b98fccea67331c99c4cde63133699acc5e6693339894cca66330f9984cbe61d32e996cc2665932b9844ca6651303993cc9a601324991cbfe64332097d4c7a63b2f998d4c665e931698acbc66293139784c466212eb986cc325d130b9854b9660f3069714c166092e19814c065b92fe97ecb665f92fb96c4be25ef2d397b4bd65a52f39794b365df2ee9654bb65d92c79754ba65892e79734b0e5c92e39604b825bf2bb96f4b765752db96d4ade5af2d69594b565a92af968cb4255d2cf9674aae5992cb9534b265912a39634b165412c2960ca7e57f2be94e4af657929995ccae25292b695aca465692b39484ac656128d956cab25152aa954ca1e5512a79414a965492819514a864f729e94ec9e253729a93aca6252f27294b4a564e329394949b251f28e934ca32517266944ca224c5286942c97e50928392e4a024ff25993ec9f24ad27a93cc9564ef27692849d24e724c93849be49326e936c91a4d726a922c9a24cf240932498e47f26193048f24bd25d91bc96e4b523492c495e467254929c8ba4a5251915c93a49b22a925c92a44b248923c88a48924390fc90a48321c91f48f643323b91d485a47323890ac8da46b21291948c641b230917c82a45b22c903c8a6451204913c89a407224911c7fa4432208fdc87a43b1fa90dc86a3eb21890bc7ca4292138f8c8464211ec907c83a3d320c905c79a4132088f2c81a40b1e290148063bb2008ffc7723fb1fc8ebc7e63f11d18fbc7da39f1f48f9c7263e11ef8e2c7ba3db1c28f5c7aa37d1e88f3c6ee3c91e38dc47863c11b68efc77a3631da8ecc6ba3ad1d58d6c74e3a51a88e7473634b1cb8e5469238f1c68cfc71238719c8e046fe3311bd8de46563751b98ca46d636918f8d9c6ca31d1b08d7c6263591ab8c2c6aa3531818d3c69a2f71a38d145da3431a08b9467a33b1708cd46662d91978cb459e3271928b1c6463211608c6c6322b918b8c5456630f1868aac6022ff1518bec5f22a11788bbc52e2e91738a3c5be2dd1468b5c5aa2831698b444f62cb16489c458a2c31378af457626115b8ad44b62af156896454e2a51288a7c53a24714d8a6448229314888f451228711989fc4fa22d13c89dc44e27513988744d626910b89944c620f12f897441a25712a881c49e24d0ff892c4921f3122890c3d223b11c878c46e2350ee88c445e1d711588a43a622110f87244362190e0884c4221bf105882436a20310086b43f61f90d387dc3ea1a10f687ac33e1e70f286643c21df0c9876c3b21890e8873c2fe1cd0e585dc38a1c30b786f43761690dc86dc2c61b10d785643561a90a986943461490ce866c28e1970ca84e432218f099863431612d0c1860424e17b0bc847c2e617108885b42d610f0b3859420e15d0ad84042a214f07a85342960ef0a2850c1d213d09d838426e13506d84c425e0d709584a419611b08c830422a11305f84342160b1082840c15e0ff07e828c1f20f704e83cc1e209907683ac11e0e507182241be0dd04083541a6079064831c0e20c506181a417a0bb03382d416605b05682ac0a60a7052813414209f025825c12a041049824407e08d04580d410a08301681f40f602703a81cc04206d035806c0ca063008817c0ba00902b8153ffe0510277fd4092046ff68114085fe701e80ebfbe03901b7f5406202efe780ac051fc3012808bf7a01900b7ebc02a012fd28034015f98ffe7febf21ff8ffb7e3bfe1feefc37fabfd1f7aff17f83ee5fd8feb7db3f99fcafb37f1bf89f5efdd7ee3eb1fb2fd87d3bf45fa0fa37e73f35f44fca7e4be79f8cfc57cc3f09f82f947dfbef9f20fbb7dd3e15f70fb77bf3ed5f68f7b7d8bec1ef0fae7d6bdd1f52fa87b7be95f48f6c7d0be81ed0f9d7ce3d95f34f997b1be4df24f5d7c7be39eb2f847c1bd59f00f7f7aabdf5ef8f517bd3de5e9af767babd1dee2f707a23db9edaf3e7b53da5e72f677b33cd5ec4f61798bd7debcf2f7adbd69e52f587abbc95ea8f537903d41e9ef1b7a63d2de2ef497a43c59e86f42787bd01e7ef0e79dbce9e14f3779b3c1de66f3277fbcb9e5aefb795bca9df0f24791bbc9e44f217783c75e38eea78cbc61dcef1578a3b85e22f1076ebc35e18edb784bc21daaf06782bb41e02f00765bbf5df8ec677d3be5d8aef4779bb05ddeeee75e3bb1dd6eb7774bba1d68ee37713abddbeede755bb69db2ea676a3b4dd48ecf7673a65d9aecc74a3b21d8ee917623b0dd16ec075fba21d7cebd73fbae5d70e7c759bac9ceaeb175839c9d5aeac737baa1d4ee69751ba89ccce9b74d3991d2ce957303a4dd24e58746ba31ca4e877433931d02e8072439edcf4e4573bb9d9c80e74739b8f9cdce6d71bb9adcd4e34734399dc5ce6373138a5cbee5e714395dcace1f72a394dc36e4e726b855c94e49706b911c86e087213905c0ae3d71e37fdc72e386fcb8d9c6adf771838bdbe4e2b71537b5c4ce256f43885c40de470d3865bbae1770b3761c1ee0e6ea3829c12dcd702380db92e017003719bf6dfa6dfb7d9beadbe6fa37cdb70def6f736cdbd4de96d8378dbc4daa6efb779b4edd76eb3685ba6dd26cf373db9cd966e5b729b2adc56e2363db82dc06c436f5b78d816dbb6d9afcdb56da35e9b5edae6ba36b1b56d6f6d33695ad4da06cfb595b3ad9c6afb661b2ed5b6ca364daa2d8e6c6b525b0ed866a0360db04d3e6beb5f1a6ad796bc34b9aecd7569435c5ae0d226b635ada32d676b33455ac2d606853569ab2d036a9b5499fed4b6a533e5a84d4167a34f5a78cef69bb4d99d8d30697b3a9a4ed26671b485a40cdc68db4699aad14689b331a18d0b665b415a08cc4680b401980cfb67d32e99eccf565b33c59e0cb067733b5956ce967432999c4ce165033799bac9d66bb35992ecce666b23d994cc9645b30d984c8265fb2f98facb965c31d996acb463832c9962c6a656b2b18c2ca8653b16d944ca162bb26d934c4f64cb261890c91648310d91ac8c61fb211906c3b63fb1f986cc7863bb0b98e4c7161231b18d6c1f631b189832c5a62cb0458acc55605b1458a0c03

def field (width data offset:Nat):Nat :=
  (data >>> offset) &&& ((1 <<< width)-1)

def value (i:Nat):Nat := field 64 data (64*i)

def refCheck (values:Nat → Nat) (i:Nat):Bool :=
  zo.wB values 4931 (value i)
    (field 13 refs (39*i)) (field 13 refs (39*i+13)) (field 13 refs (39*i+26))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000000 in
theorem refs_checked:zm.wb (refCheck zi.value) 0 449=true := by
  decide +kernel

theorem primes (hp:∀ i < 4931,(zi.value i).Prime) (i:Nat) (hi:i < 449) :
    (6*value i+1).Prime ∧ (12*value i-1).Prime ∧ (12*value i+1).Prime := by
  apply zo.tripleCheck_sound zi.value 4931 (value i)
    (field 13 refs (39*i)) (field 13 refs (39*i+13)) (field 13 refs (39*i+26)) hp
  exact zm.wd _ 0 449 refs_checked i (Nat.zero_le _) (by omega)

def finish:Nat := zo.zC value 0 (10^18+1) 449

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000000 in
theorem intervals_checked:zo.zA value 0 (10^18+1) 449=true := by
  decide +kernel

theorem covered (hp:∀ i < 4931,(zi.value i).Prime)
    (n:Nat) (hlo:10^18+1 ≤ n) (hhi:n < finish) :
    ∃ p:Nat,p.Prime ∧ n ≤ 5*p^2 ∧ p^2 ∣ n.centralBinom := by
  apply zo.zB value 0 (10^18+1) 449 ?_ intervals_checked n hlo hhi
  intro i _ hi
  exact primes hp i (by omega)

end zg

namespace P156

theorem two_pow_dvd_of_dvd_not_dvd_half (K n r:ℕ)
    (hpow:2^K ∣ n) (hr:r ∣ n) (hhalf:¬ r ∣ n/2) :
    2^K ∣ r := by
  obtain ⟨t,ht⟩ := hr
  have hcop:Nat.Coprime 2 t := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    intro htwo
    obtain ⟨u,hu⟩ := htwo
    apply hhalf
    refine ⟨u,?_⟩
    rw [ht,hu,Nat.mul_left_comm r 2 u]
    simp
  apply (hcop.pow_left K).dvd_of_dvd_mul_right
  simpa only [ht] using hpow

theorem qZ (N k:ℕ) (y:ZMod N)
    (hN:1 < N) (hodd:Odd N)
    (hsize:N < (2^(k+1))^2) (hy:y^(2^k) = -1):N.Prime := by
  by_contra hnot
  let q := N.minFac
  have hq:q.Prime := Nat.minFac_prime (by omega)
  have hqN:q ∣ N := Nat.minFac_dvd N
  have hqsq:q^2 ≤ N := Nat.minFac_sq_le_self (by omega) hnot
  have hqgt:2 < q := by
    have hq2 := hq.two_le
    by_contra hh
    have hqe:q=2 := by omega
    rw [hqe] at hqN
    obtain ⟨s,hs⟩ := hqN
    obtain ⟨t,ht⟩ := hodd
    omega
  let:Fact q.Prime := ⟨hq⟩
  let:Fact (2 < q) := ⟨hqgt⟩
  let f:ZMod N →+* ZMod q := ZMod.castHom hqN (ZMod q)
  let b:ZMod q := f y
  have hminus:b^(2^k) = -1 := by
    simpa only [map_pow,map_neg,map_one] using congrArg f hy
  have hpow:b^(2^(k+1))=1 := by
    rw [pow_succ,pow_mul,hminus]
    simp
  have hb:b ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by positivity)] at hpow
    exact zero_ne_one hpow
  have hord:orderOf b ∣ 2^(k+1) := orderOf_dvd_of_pow_eq_one hpow
  have hhalf:¬ orderOf b ∣ 2^(k+1)/2 := by
    intro hd
    have he:2^(k+1)/2=2^k := by rw [pow_succ]; omega
    rw [he] at hd
    have hone:b^(2^k)=1 := orderOf_dvd_iff_pow_eq_one.mp hd
    exact ZMod.neg_one_ne_one (hminus.symm.trans hone)
  have hF:2^(k+1) ∣ orderOf b :=
    two_pow_dvd_of_dvd_not_dvd_half (k+1) (2^(k+1))
      (orderOf b) (dvd_refl _) hord hhalf
  have hFq:2^(k+1) ∣ q-1 := hF.trans (ZMod.orderOf_dvd_card_sub_one hb)
  have hbound:2^(k+1) ≤ q-1 := Nat.le_of_dvd (by omega) hFq
  have hle:2^(k+1) ≤ q := hbound.trans (Nat.sub_le q 1)
  have hsquare:(2^(k+1))^2 ≤ q^2 := Nat.pow_le_pow_left hle 2
  exact (not_lt_of_ge (hsquare.trans hqsq)) hsize

end P156

namespace zk

abbrev Quad (p:ℕ) := QuadraticAlgebra (ZMod p) (-1) 0

theorem qQ (p:ℕ):(QuadraticAlgebra.omega:Quad p)^2 = -1 := by
  rw [pow_two,QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  simp

theorem qP (p:ℕ):(QuadraticAlgebra.omega:Quad p)^4=1 := by
  calc
    (QuadraticAlgebra.omega:Quad p)^4 =
        ((QuadraticAlgebra.omega:Quad p)^2)^2 := by rw [← pow_mul]
    _=1 := by rw [qQ]; simp

theorem omega_pow_of_mod_four_one (p:ℕ) (hp:p % 4=1) :
    (QuadraticAlgebra.omega:Quad p)^p=QuadraticAlgebra.omega := by
  have he:p=4*(p/4)+1 := by omega
  calc
    (QuadraticAlgebra.omega:Quad p)^p =
        (QuadraticAlgebra.omega:Quad p)^(4*(p/4)+1) :=
      congrArg (fun n:ℕ => (QuadraticAlgebra.omega:Quad p)^n) he
    _=QuadraticAlgebra.omega := by rw [pow_add,pow_mul,qP]; simp

theorem omega_pow_of_mod_four_three (p:ℕ) (hp:p % 4=3) :
    (QuadraticAlgebra.omega:Quad p)^p = -QuadraticAlgebra.omega := by
  have he:p=4*(p/4)+3 := by omega
  have hthree:(QuadraticAlgebra.omega:Quad p)^3 = -QuadraticAlgebra.omega := by
    rw [show (3:ℕ)=2+1 from rfl,pow_succ,qQ]
    simp
  calc
    (QuadraticAlgebra.omega:Quad p)^p =
        (QuadraticAlgebra.omega:Quad p)^(4*(p/4)+3) :=
      congrArg (fun n:ℕ => (QuadraticAlgebra.omega:Quad p)^n) he
    _ = -QuadraticAlgebra.omega := by
      rw [pow_add,pow_mul,qP,hthree]
      simp

theorem decompose {p:ℕ} (z:Quad p) :
    z=algebraMap (ZMod p) (Quad p) z.re +
      algebraMap (ZMod p) (Quad p) z.im*QuadraticAlgebra.omega := by
  ext <;> simp

theorem qV {p:ℕ} (hp:p.Prime) (z:Quad p) :
    z^p=algebraMap (ZMod p) (Quad p) z.re +
      algebraMap (ZMod p) (Quad p) z.im*(QuadraticAlgebra.omega:Quad p)^p := by
  letI:Fact p.Prime := ⟨hp⟩
  letI:CharP (Quad p) p :=
    charP_of_injective_algebraMap QuadraticAlgebra.algebraMap_injective p
  calc
    z^p=(algebraMap (ZMod p) (Quad p) z.re +
        algebraMap (ZMod p) (Quad p) z.im*QuadraticAlgebra.omega)^p :=
      congrArg (fun w:Quad p => w^p) (decompose z)
    _=_ := by
      rw [add_pow_char,mul_pow]
      simp only [← map_pow,ZMod.pow_card]

theorem pow_prime_of_mod_four_one {p:ℕ} (hp:p.Prime) (hmod:p % 4=1)
    (z:Quad p):z^p=z := by
  rw [qV hp,omega_pow_of_mod_four_one p hmod]
  exact (decompose z).symm

theorem pow_prime_of_mod_four_three {p:ℕ} (hp:p.Prime) (hmod:p % 4=3)
    (z:Quad p):z^p=star z := by
  rw [qV hp,omega_pow_of_mod_four_three p hmod]
  ext <;> simp

theorem qN {p:ℕ} (z:Quad p) (hz:z.norm=1) :
    z*star z=1 := by
  rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star,hz,map_one]

theorem norm_one_pow_pred {p:ℕ} (hp:p.Prime) (hmod:p % 4=1)
    (z:Quad p) (hz:z.norm=1):z^(p-1)=1 := by
  have hnorm := qN z hz
  calc
    z^(p-1)=z^(p-1)*(z*star z) := by rw [hnorm,mul_one]
    _=(z^(p-1)*z)*star z := by rw [mul_assoc]
    _=z^p*star z := by rw [← pow_succ,Nat.sub_add_cancel hp.pos]
    _=1 := by rw [pow_prime_of_mod_four_one hp hmod,hnorm]

theorem norm_one_pow_succ {p:ℕ} (hp:p.Prime) (hmod:p % 4=3)
    (z:Quad p) (hz:z.norm=1):z^(p+1)=1 := by
  rw [pow_succ,pow_prime_of_mod_four_three hp hmod,mul_comm]
  exact qN z hz

theorem norm_one_pow_pred_or_pow_succ {p:ℕ} (hp:p.Prime) (hodd:Odd p)
    (z:Quad p) (hz:z.norm=1):z^(p-1)=1 ∨ z^(p+1)=1 := by
  have hmod:p % 4=1 ∨ p % 4=3 := by
    obtain ⟨k,hk⟩ := hodd
    omega
  rcases hmod with hmod | hmod
  · exact Or.inl (norm_one_pow_pred hp hmod z hz)
  · exact Or.inr (norm_one_pow_succ hp hmod z hz)

end zk

namespace zk

def reduce {N p:ℕ} (h:p ∣ N):Quad N →+* Quad p where
  toFun z := ⟨ZMod.castHom h (ZMod p) z.re,ZMod.castHom h (ZMod p) z.im⟩
  map_zero' := by ext <;> simp [-ZMod.castHom_apply]
  map_one' := by
    ext <;> simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,-ZMod.castHom_apply]
  map_add' z w := by ext <;> simp [-ZMod.castHom_apply]
  map_mul' z w := by ext <;> simp [-ZMod.castHom_apply]

theorem norm_reduce {N p:ℕ} (h:p ∣ N) (z:Quad N) :
    (reduce h z).norm=ZMod.castHom h (ZMod p) z.norm := by
  simp [reduce,QuadraticAlgebra.norm_def,-ZMod.castHom_apply]

theorem qO {p:ℕ} (hp:2 < p):(-1:Quad p) ≠ 1 := by
  let:Fact (2 < p) := ⟨hp⟩
  intro h
  apply ZMod.neg_one_ne_one (n := p)
  simpa [QuadraticAlgebra.re_one] using congrArg QuadraticAlgebra.re h

theorem orderOf_of_half_power {p k:ℕ} (hp:2 < p) (z:Quad p)
    (hz:z^(2^k) = -1):orderOf z=2^(k+1) := by
  let:Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply orderOf_eq_prime_pow
  · rw [hz]
    exact qO hp
  · rw [pow_succ,pow_mul,hz]
    simp

theorem two_pow_dvd_prime_pred_or_succ {N p k:ℕ}
    (hp:p.Prime) (hpodd:Odd p) (hd:p ∣ N)
    (z:Quad N) (hnorm:z.norm=1) (hhalf:z^(2^k) = -1) :
    2^(k+1) ∣ p-1 ∨ 2^(k+1) ∣ p+1 := by
  have hp2:2 < p := by
    have := hp.two_le
    obtain ⟨t,ht⟩ := hpodd
    omega
  let w:Quad p := reduce hd z
  have hwnorm:w.norm=1 := by
    change (reduce hd z).norm=1
    rw [norm_reduce,hnorm,map_one]
  have hwhalf:w^(2^k) = -1 := by
    change (reduce hd z)^(2^k) = -1
    rw [← map_pow,hhalf,map_neg,map_one]
  have hwOrder:orderOf w=2^(k+1) := orderOf_of_half_power hp2 w hwhalf
  rcases norm_one_pow_pred_or_pow_succ hp hpodd w hwnorm with h | h
  · exact Or.inl (hwOrder ▸ orderOf_dvd_of_pow_eq_one h)
  · exact Or.inr (hwOrder ▸ orderOf_dvd_of_pow_eq_one h)

theorem prime_of_norm_one_half_power {N k:ℕ} (hN:1 < N) (hodd:Odd N)
    (hsize:N < (2^(k+1)-1)^2)
    (z:Quad N) (hnorm:z.norm=1) (hhalf:z^(2^k) = -1) :
    N.Prime := by
  by_contra hprime
  let p := N.minFac
  have hp:p.Prime := Nat.minFac_prime (by omega:N ≠ 1)
  have hd:p ∣ N := Nat.minFac_dvd N
  have hpodd:Odd p := hodd.of_dvd_nat hd
  have hpsq:p^2 ≤ N := Nat.minFac_sq_le_self (by omega:0 < N) hprime
  have hdiv := two_pow_dvd_prime_pred_or_succ hp hpodd hd z hnorm hhalf
  have hle:2^(k+1) ≤ p+1 := by
    rcases hdiv with hdiv | hdiv
    · have hp1:0 < p-1 := by have := hp.two_le; omega
      have := Nat.le_of_dvd hp1 hdiv
      omega
    · exact Nat.le_of_dvd (by omega:0 < p+1) hdiv
  have hle':2^(k+1)-1 ≤ p := by omega
  have hsq:(2^(k+1)-1)^2 ≤ p^2 := Nat.pow_le_pow_left hle' 2
  exact (not_lt_of_ge (hsq.trans hpsq)) hsize

end zk

namespace P156Cert

def sqIter:ℕ → ℕ → ℕ → ℕ
  | 0,x,n => x % n
  | k+1,x,n => sqIter k (x*x % n) n

def chebIter:ℕ → ℕ → ℕ → ℕ
  | 0,x,n => x % n
  | k+1,x,n => chebIter k ((2*x*x+n-1) % n) n

end P156Cert

namespace zh

def wr:Nat → Nat → Nat → Nat
  | 0,x,n => x % n
  | k+1,x,n => wr k ((x*x+n-2) % n) n

def wt (n p:Nat):Nat → Nat → Nat × Nat
  | 0,_ => (2 % n,p % n)
  | bits+1,e =>
    if e=0 then (2 % n,p % n) else
      let ab := wt n p bits (e/2)
      let middle := (ab.1*ab.2+n-p) % n
      if e % 2=0 then
        ((ab.1*ab.1+n-2) % n,middle)
      else
        (middle,(ab.2*ab.2+n-2) % n)

def zZ (n:Nat):Nat := (7*n+30)/17

end zh

namespace zh

open zk

theorem ww {n:ℕ} (z w:Quad n) (hz:z.norm=1) :
    QuadraticAlgebra.trace (z^2*w) =
      QuadraticAlgebra.trace z*QuadraticAlgebra.trace (z*w) -
        QuadraticAlgebra.trace w := by
  rw [QuadraticAlgebra.sq_eq_trace_smul_sub_norm,hz,map_one,
    sub_mul,one_mul,smul_mul_assoc,map_sub,map_smul]
  rfl

theorem wv {n:ℕ} (z:Quad n) (hz:z.norm=1) :
    QuadraticAlgebra.trace (z^2)=(QuadraticAlgebra.trace z)^2-2 := by
  simpa [pow_two] using ww z 1 hz

theorem wu {n:ℕ} (z:Quad n) (hz:z.norm=1) (e:ℕ) :
    QuadraticAlgebra.trace (z^(2*e)) =
      (QuadraticAlgebra.trace (z^e))^2-2 := by
  rw [mul_comm,pow_mul]
  exact wv (z^e) (by rw [map_pow,hz,one_pow])

theorem trace_pow_odd {n:ℕ} (z:Quad n) (hz:z.norm=1) (e:ℕ) :
    QuadraticAlgebra.trace (z^(2*e+1)) =
      QuadraticAlgebra.trace (z^e)*QuadraticAlgebra.trace (z^(e+1)) -
        QuadraticAlgebra.trace z := by
  rw [pow_succ,mul_comm 2 e,pow_mul]
  simpa only [pow_succ] using
    ww (z^e) z (by rw [map_pow,hz,one_pow])

theorem wx (n x:ℕ) (hn:2 ≤ n) :
    (((x*x+n-2) % n:ℕ):ZMod n)=(x:ZMod n)^2-2 := by
  rw [ZMod.natCast_mod,Nat.cast_sub (by omega:2 ≤ x*x+n)]
  simp [pow_two]

theorem trace_middle_cast (n p x y:ℕ) (hp:p ≤ n) :
    (((x*y+n-p) % n:ℕ):ZMod n) =
      (x:ZMod n)*(y:ZMod n)-(p:ZMod n) := by
  rw [ZMod.natCast_mod,Nat.cast_sub (by omega:p ≤ x*y+n)]
  simp

theorem tracePair_cast {n:ℕ} (hn:2 ≤ n) (p:ℕ) (hp:p ≤ n)
    (z:Quad n) (hz:z.norm=1) (htrace:(p:ZMod n)=QuadraticAlgebra.trace z)
    (bits e:ℕ) (he:e < 2^bits) :
    ((wt n p bits e).1:ZMod n)=QuadraticAlgebra.trace (z^e) ∧
    ((wt n p bits e).2:ZMod n)=QuadraticAlgebra.trace (z^(e+1)) := by
  induction bits generalizing e with
  | zero =>
    have he0:e=0 := by simpa using he
    subst e
    simpa [wt] using And.intro (rfl:(2:ZMod n)=2) htrace
  | succ bits ih =>
    by_cases he0:e=0
    · subst e
      simpa [wt] using And.intro (rfl:(2:ZMod n)=2) htrace
    have hediv:e/2 < 2^bits := by
      rw [pow_succ] at he
      omega
    obtain ⟨ha,hb⟩ := ih (e/2) hediv
    have hmiddle :
        ((((wt n p bits (e/2)).1*(wt n p bits (e/2)).2+n-p) % n
          : ℕ):ZMod n)=QuadraticAlgebra.trace (z^(2*(e/2)+1)) := by
      rw [trace_middle_cast _ _ _ _ hp,ha,hb,htrace,trace_pow_odd z hz]
    rcases Nat.mod_two_eq_zero_or_one e with heven | hodd
    · have hexp:e=2*(e/2) := by omega
      simp only [wt,he0,↓reduceIte,heven]
      constructor
      · rw [wx _ _ hn,ha,← wu z hz,← hexp]
      · simpa only [← hexp] using hmiddle
    · have hexp:e=2*(e/2)+1 := by omega
      have hnext:e+1=2*(e/2+1) := by omega
      simp only [wt,he0,↓reduceIte,hodd,Nat.one_ne_zero]
      constructor
      · simpa only [← hexp] using hmiddle
      · rw [wx _ _ hn,hb,← wu z hz,← hnext]

theorem ws {n:ℕ} (hn:2 ≤ n) (z:Quad n) (hz:z.norm=1)
    (k x:ℕ) (hx:(x:ZMod n)=QuadraticAlgebra.trace z) :
    (wr k x n:ZMod n)=QuadraticAlgebra.trace (z^(2^k)) := by
  induction k generalizing z x with
  | zero => simpa [wr] using hx
  | succ k ih =>
    rw [wr]
    have hnorm:(z^2).norm=1 := by rw [map_pow,hz,one_pow]
    rw [ih (z^2) hnorm _ (by rw [wx _ _ hn,hx,wv z hz])]
    rw [← pow_mul,pow_succ]
    congr 2
    omega

theorem wo {n:ℕ} (z:Quad n)
    (hz:z.norm=1) (ht:QuadraticAlgebra.trace z=0):z^2 = -1 := by
  rw [QuadraticAlgebra.sq_eq_trace_smul_sub_norm,hz,ht,zero_smul,map_one,zero_sub]

theorem pow_eq_neg_one_of_traceIter_zero {n:ℕ} (hn:2 ≤ n)
    (z:Quad n) (hz:z.norm=1) (k x:ℕ)
    (hx:(x:ZMod n)=QuadraticAlgebra.trace z)
    (hcheck:wr k x n=0):z^(2^(k+1)) = -1 := by
  have ht:QuadraticAlgebra.trace (z^(2^k))=0 := by
    rw [← ws hn z hz k x hx,hcheck,Nat.cast_zero]
  have hnorm:(z^(2^k)).norm=1 := by rw [map_pow,hz,one_pow]
  have h := wo (z^(2^k)) hnorm ht
  simpa only [← pow_mul,← pow_succ] using h

end zh

namespace zh

open zk

def inverse17 (n:ℕ):ℕ := (11*n+1)/17

def zY (n:ℕ):Quad n :=
  ⟨15*(inverse17 n:ZMod n),8*(inverse17 n:ZMod n)⟩

theorem qE {n:ℕ} (hmod:n % 17=3) :
    (17:ZMod n)*(inverse17 n:ZMod n)=1 := by
  have hd:17 ∣ 11*n+1 := by omega
  have h := congrArg (fun t:ℕ => (t:ZMod n)) (Nat.div_mul_cancel hd)
  simpa [inverse17,mul_comm] using h

theorem fixedAlpha_norm {n:ℕ} (hmod:n % 17=3):(zY n).norm=1 := by
  have h := qE hmod
  simp only [zY,QuadraticAlgebra.norm_def]
  calc
    _=((17:ZMod n)*(inverse17 n:ZMod n))^2 := by ring
    _=1 := by rw [h]; simp

theorem fixedTrace_lt {n:ℕ} (hn:3 < n):zZ n < n := by
  apply (Nat.div_lt_iff_lt_mul (by decide:0 < 17)).2
  omega

theorem fixedTrace_spec {n:ℕ} (hmod:n % 17=3) :
    (zZ n:ZMod n)=QuadraticAlgebra.trace (zY n) := by
  have hd:17 ∣ 7*n+30 := by omega
  have h := congrArg (fun t:ℕ => (t:ZMod n)) (Nat.div_mul_cancel hd)
  have ht:(17:ZMod n)*(zZ n:ZMod n)=30 := by
    simpa [zZ,mul_comm] using h
  have hi := qE hmod
  have heq:(zZ n:ZMod n)=30*(inverse17 n:ZMod n) := by
    calc
      (zZ n:ZMod n) =
          ((17:ZMod n)*(inverse17 n:ZMod n))*(zZ n:ZMod n) := by
        rw [hi,one_mul]
      _=(inverse17 n:ZMod n)*((17:ZMod n)*(zZ n:ZMod n)) := by ring
      _=30*(inverse17 n:ZMod n) := by rw [ht]; ring
  rw [heq]
  simp only [zY,QuadraticAlgebra.trace_def,zero_mul,add_zero]
  ring

end zh

namespace zp

def wn (x n:ℕ):ℕ :=
  let a := x*x % n
  let b := a*a % n
  let c := b*b % n
  c*c % n

def squareBlocks4:ℕ → ℕ → ℕ → ℕ
  | 0,x,n => x % n
  | f+1,x,n => squareBlocks4 f (wn x n) n

def wg (n:ℕ):ℕ → ℕ → ℕ
  | 0,_ => 1 % n
  | fuel+1,e =>
      if e=0 then 1 % n else
        let a := wg n fuel (e/16)
        wn a n*17^(e % 16) % n

def traceBlock4 (x n:ℕ):ℕ :=
  let a := (x*x+n-2) % n
  let b := (a*a+n-2) % n
  let c := (b*b+n-2) % n
  (c*c+n-2) % n

def traceBlocks4:ℕ → ℕ → ℕ → ℕ
  | 0,x,n => x % n
  | f+1,x,n => traceBlocks4 f (traceBlock4 x n) n

end zp

namespace zp

def qp (n:ℕ) (f:ℕ → Bool):Bool :=
  match n with
  | 0 => f 0
  | n+1 => f (n+1)

theorem qq (n:ℕ) (f:ℕ → Bool):qp n f=f n := by
  cases n <;> rfl

end zp

namespace zp

def zM:Nat → Nat → Nat → Nat → Nat
  | 0,x,T,_ => x % T
  | k+1,x,T,C => zM k ((x*x+T-C) % T) T C

def zH (x T C:Nat):Nat :=
  let x1 := (x*x+T-C) % T
  let x2 := (x1*x1+T-C) % T
  let x3 := (x2*x2+T-C) % T
  (x3*x3+T-C) % T

def zJ:Nat → Nat → Nat → Nat → Nat
  | 0,x,T,_ => x % T
  | f+1,x,T,C => zJ f (zH x T C) T C

def zK (k x T C:Nat):Nat :=
  zM (k % 4) (zJ (k/4) x T C) T C

theorem zP (x T p:ℕ) (hp:p ∣ T) :
    ((x % T:ℕ):ZMod p)=(x:ZMod p) := by
  let f:ZMod T →+* ZMod p := ZMod.castHom hp (ZMod p)
  have h := congrArg f (ZMod.natCast_mod x T)
  simpa only [map_natCast] using h

theorem zQ (x T C p:ℕ) (hC:C ≤ T) (hp:p ∣ T) :
    (((x*x+T-C) % T:ℕ):ZMod p)=(x:ZMod p)^2-(C:ZMod p) := by
  rw [zP _ _ _ hp,Nat.cast_sub (by omega:C ≤ x*x+T)]
  have hT:(T:ZMod p)=0 := (ZMod.natCast_eq_zero_iff T p).2 hp
  simp only [Nat.cast_add,Nat.cast_mul,hT,add_zero,pow_two]

theorem crt_step_square_cast (x T C p:ℕ) (hC:C ≤ T)
    (hpT:p ∣ T) (hpC:p ∣ C) :
    (((x*x+T-C) % T:ℕ):ZMod p)=(x:ZMod p)^2 := by
  rw [zQ _ _ _ _ hC hpT,
    (ZMod.natCast_eq_zero_iff C p).2 hpC,sub_zero]

theorem crt_step_trace_cast (x T C q:ℕ) (hC:C ≤ T)
    (hqT:q ∣ T) (hCq:C % q=2) :
    (((x*x+T-C) % T:ℕ):ZMod q)=(x:ZMod q)^2-2 := by
  have hc:(C:ZMod q)=2 := by
    simpa using congrArg (fun a:ℕ => (a:ZMod q)) hCq
  rw [zQ _ _ _ _ hC hqT,hc]

theorem zN {p T C:ℕ} (hC:C ≤ T)
    (hpT:p ∣ T) (hpC:p ∣ C) (k x:ℕ) :
    (zM k x T C:ZMod p)=(x:ZMod p)^(2^k) := by
  induction k generalizing x with
  | zero =>
    rw [zM,zP _ _ _ hpT]
    simp
  | succ k ih =>
    rw [zM,ih,crt_step_square_cast _ _ _ _ hC hpT hpC,← pow_mul,pow_succ]
    congr 1
    omega

theorem crtIter_cast_traceIter {q T C:ℕ} (hq:2 ≤ q) (hC:C ≤ T)
    (hqT:q ∣ T) (hCq:C % q=2) (k x tau:ℕ)
    (hx:(x:ZMod q)=(tau:ZMod q)) :
    (zM k x T C:ZMod q)=(zh.wr k tau q:ZMod q) := by
  induction k generalizing x tau with
  | zero =>
    rw [zM,zh.wr,zP _ _ _ hqT,ZMod.natCast_mod]
    exact hx
  | succ k ih =>
    rw [zM,zh.wr]
    apply ih
    rw [crt_step_trace_cast _ _ _ _ hC hqT hCq,
      zh.wx q tau hq,hx]

open zk in
theorem zO {q T C:ℕ} (hq:2 ≤ q) (hC:C ≤ T)
    (hqT:q ∣ T) (hCq:C % q=2)
    (z:Quad q) (hz:z.norm=1) (k x:ℕ)
    (hx:(x:ZMod q)=QuadraticAlgebra.trace z) :
    (zM k x T C:ZMod q)=QuadraticAlgebra.trace (z^(2^k)) := by
  rw [crtIter_cast_traceIter hq hC hqT hCq k x x rfl]
  exact zh.ws hq z hz k x hx

theorem zI (x T C:ℕ):zH x T C=zM 4 x T C := by
  simp only [zH,zM,Nat.mod_mod]

theorem crtBlocks4_cast_square {p T C:ℕ} (hC:C ≤ T)
    (hpT:p ∣ T) (hpC:p ∣ C) (f x:ℕ) :
    (zJ f x T C:ZMod p)=(x:ZMod p)^(2^(4*f)) := by
  induction f generalizing x with
  | zero =>
    rw [zJ,zP _ _ _ hpT]
    simp
  | succ f ih =>
    rw [zJ,ih,zI,
      zN hC hpT hpC,← pow_mul,← pow_add]
    congr 2
    omega

theorem zL {p T C:ℕ} (hC:C ≤ T)
    (hpT:p ∣ T) (hpC:p ∣ C) (k x:ℕ) :
    (zK k x T C:ZMod p)=(x:ZMod p)^(2^k) := by
  rw [zK,zN hC hpT hpC,
    crtBlocks4_cast_square hC hpT hpC,← pow_mul,← pow_add]
  congr 2
  omega

open zk in
theorem crtBlocks4_cast_trace {q T C:ℕ} (hq:2 ≤ q) (hC:C ≤ T)
    (hqT:q ∣ T) (hCq:C % q=2)
    (z:Quad q) (hz:z.norm=1) (f x:ℕ)
    (hx:(x:ZMod q)=QuadraticAlgebra.trace z) :
    (zJ f x T C:ZMod q) =
      QuadraticAlgebra.trace (z^(2^(4*f))) := by
  induction f generalizing z x with
  | zero =>
    rw [zJ,zP _ _ _ hqT]
    simpa using hx
  | succ f ih =>
    rw [zJ]
    have hb:(zH x T C:ZMod q)=QuadraticAlgebra.trace (z^16) := by
      rw [zI]
      exact zO hq hC hqT hCq z hz 4 x hx
    rw [ih (z^16) (by rw [map_pow,hz,one_pow]) _ hb,← pow_mul]
    rw [show (16:ℕ)=2^4 by decide,← pow_add]
    congr 3
    omega

open zk in
theorem crtFast_cast_trace {q T C:ℕ} (hq:2 ≤ q) (hC:C ≤ T)
    (hqT:q ∣ T) (hCq:C % q=2)
    (z:Quad q) (hz:z.norm=1) (k x:ℕ)
    (hx:(x:ZMod q)=QuadraticAlgebra.trace z) :
    (zK k x T C:ZMod q)=QuadraticAlgebra.trace (z^(2^k)) := by
  rw [zK]
  have hb := crtBlocks4_cast_trace hq hC hqT hCq z hz (k/4) x hx
  rw [zO hq hC hqT hCq (z^(2^(4*(k/4))))
    (by rw [map_pow,hz,one_pow]) (k%4) _ hb,← pow_mul,← pow_add]
  congr 3
  omega

theorem prime_of_crtFast_mod (p T C k x:ℕ) (hC:C ≤ T)
    (hpT:p ∣ T) (hpC:p ∣ C)
    (hp:1 < p) (hodd:Odd p) (hsize:p < (2^(k+1))^2)
    (hcheck:zK k x T C % p=p-1):p.Prime := by
  apply P156.qZ p k (x:ZMod p) hp hodd hsize
  rw [← zL hC hpT hpC]
  have h := congrArg (fun t:ℕ => (t:ZMod p)) hcheck
  simpa only [ZMod.natCast_mod,Nat.cast_sub (by omega:1 ≤ p),
    Nat.cast_one,ZMod.natCast_self,zero_sub] using h

theorem prime_of_crtFast_mod_square (p T C k x:ℕ) (hC:C ≤ T)
    (hpT:p ∣ T) (hpC:p ∣ C)
    (hp:1 < p) (hodd:Odd p) (hsize:p < (2^(k+2))^2)
    (hcheck:(zK k x T C*zK k x T C) % p=p-1):p.Prime := by
  apply P156.qZ p (k+1) (x:ZMod p) hp hodd hsize
  rw [pow_succ,pow_mul,← zL hC hpT hpC]
  have h := congrArg (fun t:ℕ => (t:ZMod p)) hcheck
  simpa only [ZMod.natCast_mod,Nat.cast_sub (by omega:1 ≤ p),Nat.cast_one,
    ZMod.natCast_self,zero_sub,Nat.cast_mul,pow_two] using h

open zk in
theorem prime_of_crtFast_trace {n T C bits k u x:ℕ}
    (hn:3 < n) (hodd:Odd n) (hmod:n % 17=3) (hu:u < 2^bits)
    (hsize:n < (2^(k+2)-1)^2)
    (hC:C ≤ T) (hnT:n ∣ T) (hCn:C % n=2)
    (hseed:x % n=(zh.wt n (zh.zZ n) bits u).1)
    (hcheck:zK k x T C % n=0):n.Prime := by
  let z := zh.zY n
  have hz:z.norm=1 := zh.fixedAlpha_norm hmod
  have htr := (zh.tracePair_cast (by omega:2 ≤ n)
    (zh.zZ n) (Nat.le_of_lt (zh.fixedTrace_lt hn))
    z hz (zh.fixedTrace_spec hmod) bits u hu).1
  have hseed_cast:(x:ZMod n) =
      ((zh.wt n (zh.zZ n) bits u).1:ZMod n) := by
    simpa only [ZMod.natCast_mod] using
      congrArg (fun t:ℕ => (t:ZMod n)) hseed
  have hx:(x:ZMod n)=QuadraticAlgebra.trace (z^u) := hseed_cast.trans htr
  have hzpow:(z^u).norm=1 := by rw [map_pow,hz,one_pow]
  have hc:(zK k x T C:ZMod n)=0 := by
    simpa only [ZMod.natCast_mod,Nat.cast_zero] using
      congrArg (fun t:ℕ => (t:ZMod n)) hcheck
  have ht:QuadraticAlgebra.trace ((z^u)^(2^k))=0 := by
    rw [← crtFast_cast_trace (by omega:2 ≤ n) hC hnT hCn (z^u) hzpow k x hx]
    exact hc
  have hnorm:((z^u)^(2^k)).norm=1 := by rw [map_pow,hzpow,one_pow]
  have hhalf := zh.wo _ hnorm ht
  apply zk.prime_of_norm_one_half_power (by omega:1 < n) hodd
    hsize (z^u) hzpow
  rw [pow_succ,pow_mul]
  exact hhalf

end zp

namespace zp

def zG:Nat → Nat → Nat → Nat → Nat
  | 0,x,T,_ => x % T
  | k+1,x,T,D => zG k ((x*x+D) % T) T D

def zD (x T D:Nat):Nat :=
  let x1 := (x*x+D) % T
  let x2 := (x1*x1+D) % T
  let x3 := (x2*x2+D) % T
  (x3*x3+D) % T

def zE:Nat → Nat → Nat → Nat → Nat
  | 0,x,T,_ => x % T
  | f+1,x,T,D => zE f (zD x T D) T D

def zF (k x T D:Nat):Nat :=
  zG (k % 4) (zE (k/4) x T D) T D

theorem crtAddIter_eq {T C:ℕ} (hC:C ≤ T) (k x:ℕ) :
    zG k x T (T-C)=zM k x T C := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [zG,zM,ih,Nat.add_sub_assoc hC]

theorem crtAddBlock4_eq {T C:ℕ} (hC:C ≤ T) (x:ℕ) :
    zD x T (T-C)=zH x T C := by
  simp only [zD,zH,Nat.add_sub_assoc hC]

theorem crtAddBlocks4_eq {T C:ℕ} (hC:C ≤ T) (f x:ℕ) :
    zE f x T (T-C)=zJ f x T C := by
  induction f generalizing x with
  | zero => rfl
  | succ f ih =>
    simp only [zE,zJ,ih,crtAddBlock4_eq hC]

theorem crtAddFast_eq {T C:ℕ} (hC:C ≤ T) (k x:ℕ) :
    zF k x T (T-C)=zK k x T C := by
  simp only [zF,zK,crtAddIter_eq hC,crtAddBlocks4_eq hC]

end zp

namespace zp

def qm (k s:Nat):Bool :=
  let m := s*2^k
  let p := 6*m+1
  let q := 12*m-1
  let r := 12*m+1
  let u := 3*s
  let A := p*r
  let T := A*q
  let C := 8*m*A
  let tau := (zh.wt q (zh.zZ q) 64 u).1
  let alpha := wg A 16 u
  qp (alpha+A*((tau+q-alpha%q)*(4*m)%q)) fun x0 =>
    decide (C ≤ T) && (C%q == 2) && (x0%q == tau) &&
      qp (zK k x0 T C) fun x =>
        (x%p == p-1) && ((x*x)%r == r-1) && (x%q == 0)

def qn (k s:Nat):Bool :=
  let m := s*2^k
  let p := 6*m+1
  let q := 12*m-1
  let r := 12*m+1
  let u := 3*s
  let A := p*r
  let T := A*q
  let C := 8*m*A
  let tau := (zh.wt q (zh.zZ q) 64 u).1
  let alpha := wg A 16 u
  qp T fun T => qp C fun C =>
    qp (T-C) fun D =>
      qp (alpha+A*((tau+q-alpha%q)*(4*m)%q)) fun x0 =>
        decide (C ≤ T) && (C%q == 2) && (x0%q == tau) &&
          qp (zF k x0 T D) fun x =>
            (x%p == p-1) && ((x*x)%r == r-1) && (x%q == 0)

theorem highCheckCRT_sound (k s:ℕ)
    (hm:5 ≤ s*2^k) (hu:3*s < 2^64)
    (hmod:(12*(s*2^k)-1) % 17=3)
    (hp:6*(s*2^k)+1 < (2^(k+1))^2)
    (hr:12*(s*2^k)+1 < (2^(k+2))^2)
    (hq:12*(s*2^k)-1 < (2^(k+2)-1)^2)
    (hcheck:qm k s=true) :
    (6*(s*2^k)+1).Prime ∧
      (12*(s*2^k)-1).Prime ∧
      (12*(s*2^k)+1).Prime := by
  let m := s*2^k
  let p := 6*m+1
  let q := 12*m-1
  let r := 12*m+1
  let u := 3*s
  let A := p*r
  let T := A*q
  let C := 8*m*A
  let tau := (zh.wt q (zh.zZ q) 64 u).1
  let alpha := wg A 16 u
  let x0 := alpha+A*((tau+q-alpha%q)*(4*m)%q)
  change qp x0 (fun x0 =>
    decide (C ≤ T) && (C%q == 2) && (x0%q == tau) &&
      qp (zK k x0 T C) (fun x =>
        (x%p == p-1) && ((x*x)%r == r-1) && (x%q == 0)))=true at hcheck
  simp only [qq,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hcheck
  obtain ⟨⟨⟨hC,hCq⟩,hseed⟩,⟨⟨hcp,hcr⟩,hcq⟩⟩ := hcheck
  have hm':5 ≤ m := hm
  have hpodd:Odd p := ⟨3*m,by dsimp [p]; omega⟩
  have hrodd:Odd r := ⟨6*m,by dsimp [r]; omega⟩
  have hqodd:Odd q := ⟨6*m-1,by dsimp [q]; omega⟩
  have hpT:p ∣ T := ⟨r*q,by dsimp [T,A]; ring⟩
  have hpC:p ∣ C := ⟨8*m*r,by dsimp [C,A]; ring⟩
  have hrT:r ∣ T := ⟨p*q,by dsimp [T,A]; ring⟩
  have hrC:r ∣ C := ⟨8*m*p,by dsimp [C,A]; ring⟩
  have hqT:q ∣ T := ⟨A,by dsimp [T]; ring⟩
  exact ⟨prime_of_crtFast_mod p T C k x0 hC hpT hpC
      (by dsimp [p]; omega) hpodd hp hcp,
    prime_of_crtFast_trace (n := q) (T := T) (C := C) (bits := 64)
      (k := k) (u := u) (x := x0)
      (by dsimp [q]; omega) hqodd hmod hu hq hC hqT hCq hseed hcq,
    prime_of_crtFast_mod_square r T C k x0 hC hrT hrC
      (by dsimp [r]; omega) hrodd hr hcr⟩

theorem highCheckCRTAdd_sound (k s:ℕ)
    (hm:5 ≤ s*2^k) (hu:3*s < 2^64)
    (hmod:(12*(s*2^k)-1) % 17=3)
    (hp:6*(s*2^k)+1 < (2^(k+1))^2)
    (hr:12*(s*2^k)+1 < (2^(k+2))^2)
    (hq:12*(s*2^k)-1 < (2^(k+2)-1)^2)
    (hcheck:qn k s=true) :
    (6*(s*2^k)+1).Prime ∧
      (12*(s*2^k)-1).Prime ∧
      (12*(s*2^k)+1).Prime := by
  apply highCheckCRT_sound k s hm hu hmod hp hr hq
  have hC:8*(s*2^k)*((6*(s*2^k)+1)*(12*(s*2^k)+1)) ≤
      ((6*(s*2^k)+1)*(12*(s*2^k)+1))*(12*(s*2^k)-1) := by
    have h := hcheck
    simp only [qn,qq,Bool.and_eq_true,
      decide_eq_true_eq] at h
    exact h.1.1.1
  simpa only [qn,qm,qq,crtAddFast_eq hC] using hcheck

end zp

namespace zp

def qu (k s:ℕ):ℕ :=
  let m := s*2^k
  96*m^2-2*m

def qz (k s:ℕ):ℕ :=
  let m := s*2^k
  108*m^2+3*m-2

def qA (k s:ℕ):Bool :=
  let m := s*2^k
  decide (5 ≤ m ∧ 3*s < 2^64 ∧
    (12*m-1) % 17=3 ∧
    6*m+1 < (2^(k+1))^2 ∧
    12*m+1 < (2^(k+2))^2 ∧
    12*m-1 < (2^(k+2)-1)^2) && qn k s

def qy (n:ℕ):Prop :=
  ∃ p:ℕ,p.Prime ∧ n ≤ 5*p^2 ∧ p^2 ∣ n.centralBinom

theorem highValid_target (k s n:ℕ) (h:qA k s=true)
    (hlo:qu k s ≤ n) (hhi:n ≤ qz k s):qy n := by
  simp only [qA,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hm,hu,hmod,hp,hr,hq⟩,hc⟩ := h
  obtain ⟨hpp,hqp,hrp⟩ := highCheckCRTAdd_sound k s hm hu hmod hp hr hq hc
  exact P156.wa (s*2^k) n hm hpp hqp hrp hlo hhi

def qo (packed:ℕ):ℕ := packed &&& 1073741823

def qx (packed:ℕ):ℕ := packed >>> 30

def qf {σ:Type} (next:σ → σ) (params:σ → ℕ → ℕ × ℕ) :
    σ → ℕ → ℕ → ℕ → Bool
  | _,0,_,_ => true
  | state,count+1,packed,lo =>
      let a := params state (qo packed)
      qA a.1 a.2 && decide (qu a.1 a.2 ≤ lo) &&
        decide (lo ≤ qz a.1 a.2) &&
        qf next params (next state) count (qx packed)
          (qz a.1 a.2+1)

def qh {σ:Type} (next:σ → σ) (params:σ → ℕ → ℕ × ℕ) :
    σ → ℕ → ℕ → ℕ → ℕ
  | _,0,_,lo => lo
  | state,count+1,packed,_ =>
      let a := params state (qo packed)
      qh next params (next state) count (qx packed)
        (qz a.1 a.2+1)

theorem highBlockCheck_sound {σ:Type}
    (next:σ → σ) (params:σ → ℕ → ℕ × ℕ)
    (state:σ) (count packed lo:ℕ)
    (h:qf next params state count packed lo=true) :
    ∀ n:ℕ,lo ≤ n → n < qh next params state count packed lo →
      qy n := by
  induction count generalizing state packed lo with
  | zero =>
    intro n hlo hhi
    simp only [qh] at hhi
    omega
  | succ count ih =>
    simp only [qf,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hv,hl⟩,hu⟩,ht⟩ := h
    intro n hlo hhi
    by_cases hn:n ≤ qz (params state (qo packed)).1
        (params state (qo packed)).2
    · exact highValid_target _ _ n hv (hl.trans hlo) hn
    · apply ih (next state) (qx packed)
        (qz (params state (qo packed)).1
          (params state (qo packed)).2+1) ht n (by omega)
      exact hhi

def qj {σ:Type} (params:σ → ℕ → ℕ × ℕ)
    (state:σ) (packed:ℕ):ℕ :=
  let a := params state (qo packed)
  qu a.1 a.2

structure zd (σ:Type) (next:σ → σ) (params:σ → ℕ → ℕ × ℕ) where
  state:σ
  count:ℕ
  packed:ℕ
  checked:qf next params state count packed
    (qj params state packed)=true

def highBlockMake {σ:Type} {next:σ → σ} {params:σ → ℕ → ℕ × ℕ}
    (state:σ) (count packed:ℕ)
    (checked:qf next params state count packed
      (qj params state packed)=true):zd σ next params :=
  ⟨state,count,packed,checked⟩

def zd.lower {σ:Type} {next:σ → σ} {params:σ → ℕ → ℕ × ℕ}
    (b:zd σ next params):ℕ := qj params b.state b.packed

def zd.finish {σ:Type} {next:σ → σ} {params:σ → ℕ → ℕ × ℕ}
    (b:zd σ next params):ℕ :=
  qh next params b.state b.count b.packed b.lower

theorem zd.covers {σ:Type} {next:σ → σ}
    {params:σ → ℕ → ℕ × ℕ} (b:zd σ next params)
    (n:ℕ) (hlo:b.lower ≤ n) (hhi:n < b.finish):qy n :=
  highBlockCheck_sound next params b.state b.count b.packed b.lower b.checked n hlo hhi

def qk {σ:Type} {next:σ → σ} {params:σ → ℕ → ℕ × ℕ} :
    List (zd σ next params) → ℕ → Bool
  | [],_ => true
  | b ::bs,lo => decide (b.lower ≤ lo) && qk bs b.finish

def ql {σ:Type} {next:σ → σ} {params:σ → ℕ → ℕ × ℕ} :
    List (zd σ next params) → ℕ → ℕ
  | [],lo => lo
  | b ::bs,_ => ql bs b.finish

theorem highChainCheck_sound {σ:Type} {next:σ → σ}
    {params:σ → ℕ → ℕ × ℕ} (bs:List (zd σ next params))
    (lo:ℕ) (h:qk bs lo=true) :
    ∀ n:ℕ,lo ≤ n → n < ql bs lo → qy n := by
  induction bs generalizing lo with
  | nil =>
    intro n hlo hhi
    simp only [ql] at hhi
    omega
  | cons b bs ih =>
    simp only [qk,Bool.and_eq_true,decide_eq_true_eq] at h
    intro n hlo hhi
    by_cases hn:n < b.finish
    · exact b.covers n (h.1.trans hlo) hn
    · exact ih b.finish h.2 n (by omega) hhi

end zp

namespace zp

def qg {σ:Type}
    (next:σ → σ) (params:σ → ℕ → ℕ × ℕ) :
    σ → ℕ → ℕ → ℕ → Bool
  | _,0,_,_ => true
  | state,count+1,packed,lo =>
      let a := params state (qo packed)
      qp a.1 fun k => qp a.2 fun s =>
        qA k s && decide (qu k s ≤ lo) &&
          decide (lo ≤ qz k s) &&
          qg next params (next state) count (qx packed)
            (qz k s+1)

theorem highBlockCheckForcedParams_eq {σ:Type}
    (next:σ → σ) (params:σ → ℕ → ℕ × ℕ)
    (state:σ) (count packed lo:ℕ) :
    qg next params state count packed lo =
      qf next params state count packed lo := by
  induction count generalizing state packed lo with
  | zero => rfl
  | succ count ih =>
      simp only [qg,qq,qf,ih]

def qi {σ:Type}
    {next:σ → σ} {params:σ → ℕ → ℕ × ℕ}
    (state:σ) (count packed:ℕ)
    (checked:qg next params state count packed
      (qj params state packed)=true):zd σ next params :=
  highBlockMake state count packed
    (by simpa only [highBlockCheckForcedParams_eq] using checked)

end zp

namespace zp

abbrev ze := ℕ × ℕ

private def qv (packed width index:ℕ):ℕ :=
  (packed >>> (width*index)) &&& ((1 <<< width)-1)

def qw (state:ze) (d:ℕ):ℕ × ℕ :=
  let a := if state.1=0 then
    let b := 65+state.2/12
    let k := max (b-56) ((b+2)/2)
    let c := qv 0xf1a1bf208fb5d13f965febfc885a827aab703428a29837f47d66a1e71f00000 21 (state.2 % 12)
    (k,c*2^(b-21-k))
  else state
  let c := qv 0xe9feb2ec77 5 (a.1 % 8)
  (a.1,a.2+((c+34-a.2 % 34) % 34)+34*d)

def highScheduleNext (state:ze):ze :=
  if state.1=0 then
    if state.2=575 then (57,2^55) else (0,state.2+1)
  else
    let v := 21213*state.2/20000
    if v < 2^56 then (state.1,v) else (state.1+1,v/2)

end zp

namespace zp

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
def qr:List (zd ze highScheduleNext qw) :=
  [qi (0,0) 32 0xc0500000e080000aa64000097c000072500002ab000000c54000087a00002390000048e000015a000017410000510800024cf000006c00001d5c000002dc00015d000000524000212e000023500000141000022000000b98000053d400026c80000b6c00000fe100000600000157c000030ac00003da (by decide +kernel),
   qi (0,32) 32 (expandCertificate 32 14 30 0 0x584067652624141794d141110f5714ec54b56efb874270e9f81b575a023300800acd6f4d074606884e0996ae4516da90886ab4cd007b103a) (by decide +kernel),
   qi (0,64) 32 (expandCertificate 32 15 30 0 0x993324cc61b6d9d1494b79cc639d41057a2fbcd4692a00450685405c935b03f852e46e086750f0a474d311bc8c40a8e4bf718040e290cf6699bd0416) (by decide +kernel),
   qi (0,96) 32 (expandCertificate 32 16 30 0 0x19083ec81e2a324700151503305209a70f9807ab04c616c3288f04a80fd73793032789dc4dd94cf1051500a3140e11b50fe5040208d800650c6d11cb21f50a47) (by decide +kernel),
   qi (0,128) 32 (expandCertificate 32 15 30 0 0x4825ea8946893e1ae2912427dd25d2eb80808f721981509cbd9cf369f486fd9d5f8ad987f9018e041961b59ef6288790ce230fa916f8abf50c302cd) (by decide +kernel),
   qi (0,160) 32 (expandCertificate 32 15 30 0 0x17e408a86e70bc2237a2e6834cd40cb0684dfc97e25e05ae05b1c3f6367b1c944d1104c4c5b50460ad40f0aeaf30b431ae14c2c511ec05940c138202) (by decide +kernel),
   qi (0,192) 32 (expandCertificate 32 16 30 0 0x2123106612cf163e2bb32573553003a70803412a0d7e2d5910092fb40867366556d804c304e1080c311f99f502cf11b03ad906e000a10523184e0ea315b31b0c) (by decide +kernel),
   qi (0,224) 32 (expandCertificate 32 15 30 0 0xf387c0d7b947454a08743b145848806440a0d2e72b802ecc401481e5c26e47ab4e01f594bf2f740d3577085731f1a84cc1f180840f0858d04547a2f) (by decide +kernel),
   qi (0,256) 32 (expandCertificate 32 17 30 0 0x11b02a464432c204034268698492be262e002d96ab5382704fd21623248cde5a9a5b176309b545b925ab720038fbec04b8724800b78b334405c26a904a08aa181eb0287f) (by decide +kernel),
   qi (0,288) 32 (expandCertificate 32 16 30 0 0x25601a57fef80a410f70104ab42d1c2b397827eb7582d469189e12d23728684e30d15efd6ef94472626c209708c9b9120d86048e0f9c27fc39a60cbe34d53f14) (by decide +kernel),
   qi (0,320) 32 (expandCertificate 32 16 30 0 0x2d708d1b0a8b7c355fae273e517c140526f907fc0b45550905a1118d08e4496c66060e181a5206200bfd2fed6f8b105089a217bb5f7903ec3ed124e539e11cb7) (by decide +kernel),
   qi (0,352) 32 (expandCertificate 32 16 30 0 0x44a519e3ae0530be0db7893a854c824e5a2d072c24fba3f008811a1a6b42062416e804631f992bb71ed669ad65d17d8c3af11dab32e44d223d46612813e5049b) (by decide +kernel),
   qi (0,384) 32 (expandCertificate 32 17 30 0 0x2d6d1680d0e1c099b225c009550dde82f10a4198168763208c31ef00b8944d28130103a107ef01d0c4be1878481d5817540fff034400fc94f0643fd0c708555001cc097d) (by decide +kernel),
   qi (0,416) 32 (expandCertificate 32 16 30 0 0x785c130023562ebe28f485fa149d24ec6fbc8d1806eb092d319e923237b06ca2528a83fd4e80158274b77e77c10337171822036a1c3288b0036e680b75eb16ec) (by decide +kernel),
   qi (0,448) 32 (expandCertificate 32 16 30 0 0x15991a3d691cc4b92df416187021047d0d585d141010bccd7ee8061a0492820b09afa6c397b9065714c835a428e082887000049138fc4c6b00c225e465702793) (by decide +kernel),
   qi (0,480) 32 (expandCertificate 32 16 30 0 0x5815bc05cf00a285ce5562b8c2e00513b8a1c0032fd14ca717328522c1e006b0fac9c600f3a07232cf4c28602116d3e5e9b0010263d14ee56c00b2726a03924) (by decide +kernel),
   qi (0,512) 32 (expandCertificate 32 17 30 0 0x613b0ecec4400505703090d92c38d60f5f0e83073a82fae2fb10bf71b3c963702d4c070e9ad1c2b700e5211cac47386eb00f302c18b3798993615380c600bb5808f935c5) (by decide +kernel),
   qi (0,544) 32 (expandCertificate 32 17 30 0 0x181e02428bbd879520a9686a2c13581557000ca67cc8010e7b912ad1c7bc021016d7001a815ec00308ec825f580614819e4a24136c9353ac5de128f1a1a90de545a81301) (by decide +kernel),
   qi (57,36028797018963968) 32 (expandCertificate 32 17 30 0 0xdc1c2e004d3f2c6d02c3c9df833f627ba76248394465664c70081e0e37551404a6b060fb6d081b8ad4ce486a9989c8b94784c3cc006d4d30a607364dde8ea70ad7a178f) (by decide +kernel),
   qi (59,59278451705918794) 32 (expandCertificate 32 18 30 0 0xe19b40751892c43d906dc44ad90c47800a106e88737e3e058de7f01de45dd717a69803d14408e4e91845ca82000e6c270303398d436075a8a1af1ec350a5e29fec204b0dddc0cfc) (by decide +kernel),
   qi (62,48765642033528993) 32 (expandCertificate 32 17 30 0 0x7cb3e85d02285700e84abf082382aa970c65a9c60221f093c1da090e8ccc147ea2023825fd177cae1340d14086e4af7c7d32424a5c0b104403eca1d3886e211fb24765) (by decide +kernel),
   qi (65,40117239477508894) 32 (expandCertificate 32 18 30 0 0x1d9c857203343cb355013e497ef0f3dc4ae3398b8131705ba824cb2b494927005b40542a3428843570ea88d5d403a9c298501dc82cde1642413a90496c194f2a27d3f3e214fe8fd3) (by decide +kernel),
   qi (67,66005196945392583) 32 (expandCertificate 32 17 30 0 0x1b0b9baec4d33a2c8273e89bd4a1b2dabc31be0ab25b37c5073079e9179a5a469eff14f6230cc968c0b7b09cf98f30b1b25e5dd9f0836e59268310e08f42d334555a062d) (by decide +kernel),
   qi (70,54299424393876487) 32 (expandCertificate 32 18 30 0 0x6b84753e5409c108e0391d05430d23203cc78d24605242fa40b9f7024c45930fe54932f33fa8101d17af99f2016448a4ce042fcad7d11508729066208927f232204ab1268fd8ec9) (by decide +kernel),
   qi (73,44669626422683079) 32 (expandCertificate 32 17 30 0 0x676e89770c3dac43a3795352a10c3ca5e00d3d0d55bb45046fc2f43e6c60109c1e2d0da34b0dc7cfa0312bb419d4542b39e45251189125c78a27ade21eb8b80cb904653e) (by decide +kernel),
   qi (76,36747636775447862) 32 (expandCertificate 32 18 30 0 0x3c60826ab2d069d15c09e8428de0afb80e3907ef41b0e069ad664b18f8cc55625fcc80df88aad12c6307a48761174a855a63016c67a285e20486415c24714764804a53523a224318) (by decide +kernel),
   qi (78,60461164183568160) 32 (expandCertificate 32 18 30 0 0xe070f20702d50118e0942c25ca1914852ce08ea489e0058ac957e08ea9785005ea0684077c54b5a41f7d0c7d34f9502a8a80e8c1e637515c41221848c7f5d369d4440a2273823da) (by decide +kernel),
   qi (81,49738604917238700) 32 (expandCertificate 32 18 30 0 0x7c38016ad036c549d082898775c1973c23981c95014bf40300120f0d3a04fed12ded09331ff0c94b51a855e4cf0518cf50f032d4427506e5129be71ff057113304c55f40e028c71a) (by decide +kernel),
   qi (84,40917651066095650) 32 (expandCertificate 32 18 30 0 0x3cfc7e1f0141810a76bd8076b405d0ca20a367f8b7b607dd0eabd227f8705c00ea448ea381e802bc2eea992690ef705de7686a0701e1a2002cdb28831adef48808421a01e226401) (by decide +kernel),
   qi (86,67322120174162166) 32 (expandCertificate 32 18 30 0 0xd6582db5065203976493d05fcd0d4c413de3ecc449eb023a4c19b26d985cab9845657b34f868ca1d0c3c2335857b3c04d307cb5927f4416477ec1afa00dc2291b4be1109c9cb8d2) (by decide +kernel),
   qi (89,55382796258553650) 32 (expandCertificate 32 18 30 0 0x1430a4b174375ca8a7290ee0e5a5459892f6317904b1411b184ea862cb8a1a936e2c171c3c3506210328c873f6070b170152cc182ab552798153e12b3089880115c69af3479c7860) (by decide +kernel),
   qi (92,45560866376184904) 32 (expandCertificate 32 18 30 0 0x34a0f3b381226adddc693502ab114150022125d2e056a03ee4f2a08ac381114147a002e26a065ed7d91f3980b2248f48f471b4446b35c630c05ae3544cd9905888c3f3a613dc1dd1) (by decide +kernel),
   qi (95,37480818687048117) 32 (expandCertificate 32 19 30 0 0x5b5cc109f876c2624991e0244a060627c0d64b10bec52eb9494007cf528e88163a01a8087b4f2557c23978e2f403dd71dd9617ea5616f02f294dcb01d3a01b40848b222b36157385eb8a205d) (by decide +kernel),
   qi (97,61667473917295117) 32 (expandCertificate 32 19 30 0 0x6d3322a8d599da0b9b1090bc3cbb40a1980a27003c5429606a0ca56bc1422028d0912188fb4b2b7e081b59dee61db36190e0325b174c29697f2216432fc47a56027a4062d62395816c31763f) (by decide +kernel),
   qi (100,50730980172724948) 32 (expandCertificate 32 18 30 0 0x4f89420020ede81b340e008494f0e19c2d7b25c1ca0901f700205f0da84bc34022464755483a42c423c234109c6f6d80b72243b422e981689a0fd24e6c1e2d0aa50281ecc2221446) (by decide +kernel),
   qi (103,41734032315593470) 32 (expandCertificate 32 18 30 0 0x1165013db07160e2e411b7d4f054dfcca6381bf106242ce224154005b5a88b93d7709b5814c94a3e41fef03ab0876fd1c86f304a292145c58146d1ba89216a8295d7173353542b18) (by decide +kernel),
   qi (105,68665318406578910) 32 (expandCertificate 32 18 30 0 0x6b7525c430c49f28cb169ac99d135df1c574575dd104310ac49e743c9a81deb2c4d8276bc61287f1ac6b8135308a8c4a598103fa18494d9eccb4b215a826cd36dd863384b0386807) (by decide +kernel),
   qi (108,56487783354152230) 32 (expandCertificate 32 18 30 0 0x1583c12892588889e2221aa83a14d32ac41c4291082a20e9b8a18c8d5223f2239115d9b930dc8caa4008207f4f625e45d0e0865a430c4e18c1a8c105b423f2236904f0c340d815a2) (by decide +kernel),
   qi (111,46469888180987696) 32 (expandCertificate 32 19 30 0 0x899fe49c2c3fda24446034c9784bcd99693b442990c5ee5872ad8f80043298739be0e2e146810e4861adf9019f0f82b726561c4e5061a2df9377cbe4a96c2ec1868ba099baa3b34a07d9c448) (by decide +kernel),
   qi (114,38228628905736051) 32 (expandCertificate 32 19 30 0 0x6563262dbccff99d72f81208492a8b4f72c5d625609059f8d8cf0d14a1ab8c2e48c7d07b7dff186c2873ac5e20b5be24994e40dd4741e8cee71932a613f060861eb6029336b80586b0498223) (by decide +kernel),
   qi (116,62897851715098147) 32 (expandCertificate 32 19 30 0 0x10d1a6005c3d338560a12828c631c05380b1d52f90014b0865c8afbe622542421d03d230d1f12fda44e37c05bb102ba871a2073184f26930cc6dcce11b2c1ee912f2418e5e40d48c87322d39) (by decide +kernel),
   qi (119,51743155111964688) 32 (expandCertificate 32 18 30 0 0xf9161d4131bcc831ab0e6dc1da9348dc22765ed400b9d0080254fc005334b034d6445abf628b046fe23368a30fa7e6e8d83ef138e83a5b1997581351417cea32a932b205d39ed659) (by decide +kernel),
   qi (122,42566701849662047) 32 (expandCertificate 32 20 30 0 0x142e00ba5e172f0030c118bba066911b1aa63d429847702844167b9120556415735c411528f09a6c1cad4087fd270aa23a7f26a13161e02e4aa0f3a508401101550e65f10ba20b8bf20c9b050f9303e5) (by decide +kernel),
   qi (124,70035315876555313) 32 (expandCertificate 32 19 30 0 0x4b3a0f9008488ae0bc2420c131491354244a19082a416c4dd608c3eb7b5beb48141823929ad1195a14f9482f7972ef236401c3b6dc062a78b06b3677851285e92871dcba40a07c32b59905d) (by decide +kernel),
   qi (127,57614816943678979) 32 (expandCertificate 32 19 30 0 0x660b20383cb3e382088015b421ea68849982da06c2b5d4b00e8f0f73da6375d614e88078b6600a6ac2e01c3cf986ec0427c821620f55415479a9f686fba08ad19c87701ece031708b6ad8fd8) (by decide +kernel),
   qi (130,47397046617231682) 32 (expandCertificate 32 20 30 0 0x53373aaab3ccb201fd416ba44c04d161701065706a7f078a1017ff0cb951fd4087cba325110deda0dcba100960ecf41b840275b731ac236e6a03a4008c5b0c6b54a01a52e9826b772228c0304200940) (by decide +kernel),
   qi (133,38991359292733090) 32 (expandCertificate 32 19 30 0 0x39ea211afd8d4a0b1b8071e008d5478d6056132f9482d5e604bb0331319294973b9532e8d5c45e5c8201f87a7a23c9e39bbe40c9c99be88d60557fc424787e181a9b211eb03ffa4dbd206a43) (by decide +kernel),
   qi (135,64152777778448036) 32 (expandCertificate 32 19 30 0 0x12614f45d5aebc89546fe8d0068faad9ea5292024664e5003bf48da805d736283b5eb59cc6a10fa32f82a12d375cc016f5de501549cdb1230b8ea768b8cc374584669163d33a019d2c89129a) (by decide +kernel),
   qi (138,52775524774510312) 32 (expandCertificate 32 20 30 0 0x79c30507c0704f5a27404ca41511e038cc21ba01dea92c9ef00e5a071a50fcb40ffbc19b9d9345b492441be832799a132890c589005ad12bc6362170cf581f7e902d431be4f432080ccd80836411045) (by decide +kernel),
   qi (141,43415984649080177) 32 (expandCertificate 32 19 30 0 0x2d27da4e040799be28d29512dd375d194bbeed0f699199f0e07290b54283925efc0c435aa84b25f339920449e08ad1012d266e094f5dd26e924d9ca2d368f78c16fa548b329b848eb592018b) (by decide +kernel),
   qi (143,71432647277419911) 32 (expandCertificate 32 19 30 0 0x9ac122e3e688f90137e07d9c4367d6a220e0401f91635f19871a1e5ab7a5be487a8445da70508ccd08a4ed4461e53b32b36382336108efd1cf40862c98751e62b1582816323a28c82620bb0a) (by decide +kernel),
   qi (146,58764336894618741) 32 (expandCertificate 32 20 30 0 0x15a2701457134d32f2dd16573263470e5312170460668130c80fedd2ab060f2355b4e9146ea0eff4294490ca322716f3620d11a08914aa02331870eb1586b1815b569893499d5cdea0037b09613111cb) (by decide +kernel),
   qi (149,48342703543563504) 32 (expandCertificate 32 20 30 0 0x41fc49017f2cfb522edc30c393d083595e41057d0a64c30b9b380636d0a90943e0e3c1278f74f72051e685fa19371e819d8d03f9f6e617269291c44b24f3902ee50b7103fce31c46d1374c0ad144be44) (by decide +kernel),
   qi (152,39769307532420674) 32 (expandCertificate 32 19 30 0 0x1331d5fb975d2007b4e0fcbe79c600fe4086426928b05bcedd6a08cb5303f979a3044b78dc86140f49884830360876d4825ca70392fa481d4805d082adf09e459dafa37c319827c3efb9431c) (by decide +kernel),
   qi (154,65432741889704700) 32 (expandCertificate 32 20 30 0 0x166771adb2afa9e6b3834266c1846505b7c11e2210c140c0ea2cfbc41df91cc8104b517f241050ca0edba1b61110d8a4ee92199c8778ca29b5b0d6163f0551bbe547f9f012cd1349c2dd9607a200c091) (by decide +kernel),
   qi (157,53828492081668814) 32 (expandCertificate 32 20 30 0 0x483f2f2180749a07dcb13fa14f02c163f10f60d1dff12f6ee69f92a726613c231ebbe05ac304604375475c4ef208e61339c00dbb1148f2980d2e5bf221a9124ed13c732c34e211fa017fe10c2d0f6fd) (by decide +kernel),
   qi (160,44282212178581820) 32 (expandCertificate 32 20 30 0 0x331d11e72660c50693c23b8c292bb26c0b787721fbc5109d3006181e40c1ab351429d19cbf0d95424e3d01df35a7bebbc6f7cf0452cad188601457211d720dd8c49d70093bb12f4e2812a14828146ba) (by decide +kernel),
   qi (163,36428928985300805) 32 (expandCertificate 32 20 30 0 0x166d347d012f6b086bc091ed23fba00dd71c112206400496f1ad4359ce967ef8ae4a22e92a086b10bfc43312b120045a30e3f547ac9e86213e1d199091f23e61a3359303c4c2203314b717d7330daa2) (by decide +kernel),
   qi (165,59936791850609381) 32 (expandCertificate 32 20 30 0 0x4d1f0c1893924b0ccb32b21823cd51fbf51a0cc1d6d0518e62cf6a5118e0e2431a23184cfc190231a1cd5433a5789a17ebf045eb0267b01c5209519260ef2c6f10bd40124c0061f10f5371521520a6f) (by decide +kernel),
   qi (168,49307228038365171) 32 (expandCertificate 32 19 30 0 0x168b35bcd955c80c514b10a71511bd3c662f00f036b030973cb517ae119e00127c74440ee5cf90405ae04c9a2812d66134422db8bc988f038362da27489594e9d9f3441d295274b69d86f2e) (by decide +kernel),
   qi (171,40562777248522792) 32 (expandCertificate 32 20 30 0 0x456db3e0a8466df6d7640d82612d210e4f43ae2f571e1215f7055b363a04454c1307d38708c37a1f201922511c17c11553d10192c1fe3581f3d002ef0dae001d3526e321b9be26fd24298f08623239cd) (by decide +kernel),
   qi (173,66738243603273184) 32 (expandCertificate 32 20 30 0 0x58744227707aebb5e773c5ce29e40328ba4153f47e4269e8a0a7a03e3581ed4e0fb6c00dc1001fc4421a19b0504939178c7183c325c8a5aa4d142bd2c2cdb4ee3989c60a97c2480013c538832b5601f) (by decide +kernel),
   qi (176,54902467993756994) 32 (expandCertificate 32 20 30 0 0x9cd020f796b5e128961100fd07487a4c888f2bc2c83dafc78100cf058d62eaba0b5ba5a2720cfaa6c02f0cf853e14d491ae2f1d50664d5de144070524d660b3d0026cc4a239007740d70e0244f4859f) (by decide +kernel),
   qi (179,45165722516222700) 32 (expandCertificate 32 20 30 0 0xd0b466b70230afc50ce418dc21929f73fb8087371659b416961511e1b4b92c456e052a3e5594ace52d7da0d3455322d0ea7a6ad5b1cd7a0c4cd1a5380324650b852dd10323dd0c1991a1e577c2170439) (by decide +kernel),
   qi (182,37155752099238775) 32 (expandCertificate 32 20 30 0 0x143a5cfbe058cf57748add5e3af4b011b32bbd50e85d16a7e445a65f773f0e532e10e093ed36a4605fb001bc534cfd005b5b7c7d277b737f8617bfa008000722f1c839174af1d9b62a1705903301f79) (by decide +kernel),
   qi (184,61132639406541918) 32 (expandCertificate 32 20 30 0 0xb7aa50d41f4e20607d094116c4f4b9110302769f0b26058677037310198449b4be808c48a33094480e64a3dded10c7472f921afbebe7742021513fd12233c1a447172ee61dd21aec610b062e2db128bd) (by decide +kernel),
   qi (187,50290996543800918) 32 (expandCertificate 32 20 30 0 0x473af00c63d1bb30f3a0c70264b5a502fa2011003bc5604fc11fb398e60b0171d2280c1983d9f21545acd4c8438ed3c3f6ff1a6af7622512652c1cd8aa4b31e0861356b562020b67b1a279c1af742a60) (by decide +kernel),
   qi (190,41372078122606681) 32 (expandCertificate 32 20 30 0 0x54e80443cb739696827d6a05b301757efea0173621385593f8113261ffc8013d804dce8da2b4d1d8605a700b0e0cbca03245261f80556d189272e16f14e2614315281887899f07fa0158d8024fe5850d) (by decide +kernel),
   qi (192,68069792440573756) 32 (expandCertificate 32 20 30 0 0x101c440bfd1d9db448534a7e04ee43341b2c2a2a5864d061eb1a66312ce7821dc06ad73cdc79481d05e3d12d9e24c781897e1c15c6b49f3a3f40833b17ba6ad5ee0d79b078f815643111f2a46b112b09) (by decide +kernel),
   qi (195,55997871670494355) 32 (expandCertificate 32 20 30 0 0x47abd5393140b1d0a88416ff81bdd5af8212ede70be9c0cb8cdafd7119bb130c50df3d0d4af0ca3d7a28f1c6f3358806c10d3a48ca4a89493594fb6081e9c41660543a1caebd1af068b9d001f6e5fa05) (by decide +kernel),
   qi (198,46066860485328126) 32 (expandCertificate 32 19 30 0 0x9e52e27b6d462690db2aa37c56ec4516d52c72662fd96f13778e182f311297515dc826daada0298960b645d34a204b81b9988c93cbf631e36a8a09022503ea8891f4607f7e4b3b61d0dae3b8) (by decide +kernel),
   qi (201,37897076650733915) 32 (expandCertificate 32 21 30 0 0x1fc10c8455025dd41b2b00dbf402fce4567302b4523c38082eb792babc0b2b622c5300ea389eda2b349968af60a2cf0f4ec612f471862b08e01c23ad4112285ca330620485247a4cfe3068618ac85dd1be005a63) (by decide +kernel),
   qi (203,62352346287154276) 32 (expandCertificate 32 20 30 0 0x2783b376bc0b1b7005363f8902e038068ee070355fff354fd0031af30bd504309ab8070cc8a08d06143057aed2ca64528dad36971570025830c427e43ac700c6c05376c0597a9cda5870023008c3554e) (by decide +kernel),
   qi (206,51294393012737971) 32 (expandCertificate 32 20 30 0 0x353cf4ccd7b051e3cb0e385651de644d432b5ef91240b4d05d2a97b31d7e49d4c24d4e25110571bf14727490614507c486ec39f0968c723121b20057855a908b0d30f840b1c2227202059d1932b8ddea) (by decide +kernel),
   qi (209,42197526014947728) 32 (expandCertificate 32 21 30 0 0xbb9d875af4110c41856b0975390a39c5b8f4478cb0d0c487850c0e5fc0e86a0f821ae2ed906bb42135b03a4d888f42152722143f006842f05b9de0cabe5bb37ae3065bf03346e0ad3e279e101502047c505a0ba) (by decide +kernel),
   qi (211,69427908088901842) 32 (expandCertificate 32 21 30 0 0x3a6f11d8a7ca5d42838e42115a00473cf12be9bb080665b821114027601b1d269ff796a2282f0a41d90c037d51be8acb14746524300265065cb436cbcdccab1840a93c3c4f59546404811ca3e6fb8949a5b3461b) (by decide +kernel),
   qi (214,57115130634595956) 32 (expandCertificate 32 21 30 0 0x3a4e832431d5a6b2b031510012173b988eb3a2fb5c48fac8df6078a0145dc14126fea049ec062cc312fa05d1482c5d5287bc1609a464e910df1c6b36a0d4d16228989d2384a318727f11d47b91e7f086d741b876) (by decide +kernel),
   qi (217,46985977789073255) 32 (expandCertificate 32 22 30 0 0x4a8914320a20b87b0c6bd40fbd28d020b1c7a9c67a860014fd24ad80187e81bbf90ba83c63b882ac8d803c1201f2f035e570d51487e9e0151be4573910ab938762e12b052012d523235cd0fdb9069dc000e3e2c26324bf6f) (by decide +kernel),
   qi (220,38653191969730720) 32 (expandCertificate 32 20 30 0 0xc17564859743c294cecf7119d9092056ade6cdee9063b0e48bfe1d61892b483b4244852eb4d69855b7351138fb22ffa22069066154bd952d79082dcc8bbbe00614b859fc8472333e5dbfe12234717eda) (by decide +kernel),
   qi (222,63596388529188219) 32 (expandCertificate 32 21 30 0 0xabeb1a665dd441308a33c520d400b49a7e08e49fff23b4a8241501e2180d8f1452ff1045c856c126e0b11b48220e2c41dbf47351408c8380e5988284a03d7b14ba332e7d9960d233a7d02c55924cfccd5326b62c) (by decide +kernel),
   qi (225,52317809058598671) 32 (expandCertificate 32 21 30 0 0x29852841734997728c20a619ff0a705c64d5c57e35106ff052b9c7fe6a252fe127f3a022cc1a40c0374a17ef6835d4815f5a70cc7a9bd806da9a769eaa6eaf470d106a5e005f426ea4c0116482f5a47880c490fa) (by decide +kernel),
   qi (228,43039443087805915) 32 (expandCertificate 32 21 30 0 0x4d42882d91dfbc5c1569547619d114e437d2a15b90577e2811a81014169ad26b35000085bc98d5a916db1459f00f8e412cd0077490bd41070a4d583468d82e1c9f203b638067122d1ed322d19cf4f4f143e1463a) (by decide +kernel),
   qi (230,70813120604255698) 32 (expandCertificate 32 20 30 0 0x7451e5d0dd19e0f4a67b5022e1366d167f000e6d0195a1afe0a40f6628c30cd9f2854d17d8e372f0959b52d863045ebc30219fdec60d800666eef50f0b70e37539102f26cb2832d3a7821eea66259051) (by decide +kernel),
   qi (233,58254680938629379) 32 (expandCertificate 32 21 30 0 0x60cf7c1c17ce2a529648e311ffdcca204b82a104f70e6ee1f0c199e9ea14c234ea53d83bbc501d794a3a3c285835652466d21bbf213e30b83f6f258b064e041d09ca5eaf40cd90769b00f412aca1a8ab21626edb) (by decide +kernel),
   qi (236,47923433147748633) 32 (expandCertificate 32 22 30 0 0x1b88503ee18082aa8a59be02a5780ae661159146ab2f0bde684e7dd3307f4222f50ec2e4c1fa9070b8439d1005b3580894a058a04bbe8f0e1f344028b6170fc1f64804615e29f841756141684a043a8056d6614b98825c1e) (by decide +kernel),
   qi (239,39424393158830138) 32 (expandCertificate 32 21 30 0 0x1b78489e4b0d08c298006217a92fa5485041a22439a744f05cee3586ce016d102665817180a08f4586772dae386d054bf26023d5b554f11b37141a7921d6129e99617c3e2b36c6fe66d0537d0c5a7c32fe810652) (by decide +kernel),
   qi (241,64865251667180705) 32 (expandCertificate 32 22 30 0 0x3c6bd386f1089e6063e5805c8b41463d1a432e3643a373dcc11764223ff1ae72a0c1d1dfb27600ca8c0c91703ead476d24274bf0442e11e404426c8f01bbbc0ba1b00025cb2e3e1116b8b14d90a082135e8044abd010d93) (by decide +kernel),
   qi (244,53361644108202430) 32 (expandCertificate 32 22 30 0 0x75adc68c131236a85d5a03a079103d9301dd58415db05d8b51074e01fdd4a9c5017d7dd9ade70ad8606cee02a043c614371c64c15a75c332780084ff854fa435eec289a6c6c8cc058ee8302e80fffc407bb406cfcd53288) (by decide +kernel),
   qi (247,43898157931161808) 32 (expandCertificate 32 21 30 0 0x3065a895658d75500dfd705a709c0a20a4894c0a59109bf4aa010469b51168b193692ef962348003d53276e3608d44011cc0544ba06fa60d44fa5ab542680602f49848da915a3ce2f626ef9e63e7e07c0924506f) (by decide +kernel),
   qi (250,36112985309105385) 32 (expandCertificate 32 21 30 0 0x21672a4372c0ad74903374e444f0aaa11c28407acd1406eb01a728926f34dea2ca871d4730b8357a7f4d465781d29883218ab97be282080d3c79c5d8c20dfa4854a12c6d41427415e9c60aba101860394ec61fee) (by decide +kernel),
   qi (252,59416967335200700) 32 (expandCertificate 32 22 30 0 0x582798cde3d2fdd94523ad04436a18b1b0a0bd0746d8480b48647478890682c9dc0160285aa1a11c65c280e7067c856bd4a18f5b843d410a34dc51e211cfb4819f090fc2905899707e1544820d48ee4d264b8219180f362e) (by decide +kernel),
   qi (255,48879592438764292) 32 (expandCertificate 32 22 30 0 0x8921c452a3199d5db06bf11067000e4e42ac9d14f734baa0a0b59f40cec4358c10482882c368081f9879d3906bfd8380910653786b0372efc24a3ba10cc8ac5014a6241b161e4e257340079cd1ca7a8262151b39946cb7f) (by decide +kernel),
   qi (258,40210981208464484) 32 (expandCertificate 32 21 30 0 0x10cd40b442cf125a91c4d00d3004b1a820da0a40c79762a8a563c2e5d59149733e27faaec9993b4061720ff990e51742d1fc71c4a53e3a618f1009f802e4d50efe430ae482ad731710001c97a698b95c022d342c) (by decide +kernel),
   qi (260,66159430922962117) 32 (expandCertificate 32 21 30 0 0xe3da337d92f17029cdb280740d0620b64a619034479a89b413c049836ceee8286003445802c9816e3414c623ca15090e2ebfe340c634451d61d89fa3903d1b522ae0430016961531c0af408c4310f42f2a7dd9) (by decide +kernel),
   qi (263,54426305557657156) 32 (expandCertificate 32 22 30 0 0x1a76dc0a14b1d8834b47183e0f740dd451bd284431c30ab370494dd0f0c600a4222721f85fd2c02719453ae1a29c7503a3d01335d3f8a517deb8700865ff4fa1c4ca6805402fd230543801f78e14374c82a340027ed641df) (by decide +kernel),
   qi (266,44774005690961231) 32 (expandCertificate 32 22 30 0 0x89a8341f2821eb2b08ed4904a604566250493f09ef841617a050f8f04afc8ce9030a68f457a6c07e2b80432c17792cb5bd527573ca1a610373166c4aa363e6c780ce6669786e8ff1f4a8055b2677d53402696127de8865aa) (by decide +kernel),
   qi (269,36833504774460826) 32 (expandCertificate 32 21 30 0 0xf09029e724d36ecde09bf964a9ac80002b1646dd409253272b6394b68003b60ba8a676c20af794061e323dae416699514b0884fa0810184f4806498e47e6556ac10e014825e9650084185b086252df6b287a738) (by decide +kernel),
   qi (271,60602443450536045) 32 (expandCertificate 32 21 30 0 0x3b360866d8060cd03d4097b6219323281d28eb40e20125908ce82d8bfc7edfc0934491bb94ab24beed59039e905cc7882e9aead4f24443d4e20ce1f358f0922cd941e8a09f329c978b11cd0acbaaf0f8502199a3) (by decide +kernel),
   qi (274,49854828839447305) 32 (expandCertificate 32 22 30 0 0x2e43c84bf4b1992287ad840b50e0eb2d047b9b0946994af4ec0b1e444dc49e4d4806c85c9ca4e13ef981cefdbdf634e27cd1b6100510ab6053e4d54370b3224773130048ec1f8a10aaf28f6e3b03c858bd33a241974bfd29) (by decide +kernel),
   qi (277,41013263114370375) 32 (expandCertificate 32 22 30 0 0x501e05881d05be10faa3b07b1716621608203cb6ec642245c7c97f26c464b70e40d880b63299609fb43770e0f7ba0a63ed09b00c0ff0c6339d1e7a7620303c6c8f012e854792540c431cd6803119434142b23540a425394) (by decide +kernel),
   qi (279,67479431398935335) 32 (expandCertificate 32 22 30 0 0x1654c82c1221410cc32d904dfc8167783317b6e445da2217286332890af882484c1f2465164b003b78e0c1a7171284193b62dd07c031f51367a070aee0b36b04890321b2548a1260a45c4329aa101e4c3aa1f2754f884f6b) (by decide +kernel),
   qi (282,55512208931361002) 32 (expandCertificate 32 21 30 0 0x5946616ac88afba0e6c7324ebe1da5b95a6205d57a1b3ee10f1486baba7b9d920a7ea138ecabf8180df413720e58ad18709242bcfbcd1414b01c7b73a1236738965957936e3eb205b7445817046cfdccc0472fe9) (by decide +kernel),
   qi (285,45667328199918662) 32 (expandCertificate 32 22 30 0 0x823ac004b70728904894a13dae483964a9ccb4b1d3c4bd36e68a501307dc5fdae047a849c5d438a8402e27a0b17a44a9750e8b68dd2b30d51a3082274c419006d8005a0b03b46412911002bd725c32aec37e18add40e68a) (by decide +kernel),
   qi (288,37568399908166931) 32 (expandCertificate 32 21 30 0 0x9718589f3f50d6e34ae192383c0f68a4cad3c0877c07a462170a80240a5dd7e2c0dc3a4396ee748eab6e2063d8b309842cd4a309fa523d28c45dc64d5572200e42e8493d55de3c0d79119c9f12864e9097800807) (by decide +kernel),
   qi (290,61811571961526356) 32 (expandCertificate 32 21 30 0 0x925ee286440d63ec532a011c58c71728e82c06ee94062c083d3b0a6828ae536371260f0fae70ce090e6f3ff260861411f45cc44ba06def1529ac4dae45fe1742b278b6a785e87c4fb1a232a2a62bf96c3c6e5aec) (by decide +kernel),
   qi (293,50849522972688303) 32 (expandCertificate 32 22 30 0 0x2362c00bafc30a2cc6dcba2b3de80d72e068fac3ce174bf0957e2c41d20888b2933ace0c157a80627900a2e06a18932290f1d75297425e0d909cbd7720b5750c875611d9ed6d8ff04bfb12c1d823f2f0398343804b459127) (by decide +kernel),
   qi (296,41831551997405401) 32 (expandCertificate 32 22 30 0 0xbb1208fb090af3442d6a2127a2cfe7492628b104cec0698415448a31637282e8c07585d45f71ab31357c27b304008668546d909c45e950ad2c05bc8d164a10fa13d31a950176ab13b840b02ed1e3c8851b2d2b6e30e90d6) (by decide +kernel),
   qi (298,68825768275210999) 32 (expandCertificate 32 22 30 0 0x6730e85b9c30cd12050f051b26f040cec45e14d71e6e4d89d1388cf071a313280729430def1b2417f286cf630965aa14246099f58406ec106add02efe10685849d380305fcc472e3dffd0c3ae62050f00ccb02e94c330e22) (by decide +kernel),
   qi (301,56619778044176467) 32 (expandCertificate 32 23 30 0 0xa76c04cbfb0653ca9258943315f0314d5422cfb085a7b5374001f3670d131196a8274da4cc06ff4c318ac961cfb1c8cbc2ed07802ff88cad1d016406186c54796e603e15da66346245fb404bfd0b622f21a4524444d46882681d311) (by decide +kernel),
   qi (304,46578474110930361) 32 (expandCertificate 32 22 30 0 0xb210a81f4cf2a2e880c095166f998ef878618380fd18206c5071c3a6c41b01daf021ccfc40e386d4bbc270d5636de8479274d20141737b11039c60aee273e9ce34c45b311c58e8d0a39cebd496008828d7e59043f9c47d70) (by decide +kernel),
   qi (307,38317957530844749) 32 (expandCertificate 32 22 30 0 0x28a4f101a16080aec1563a7af3609f0170cfc1d018ccccf2747210025eda47f9573c41c0083f8063ab86e5a742f9a00e9a02137d0ae0ea0d7dfcbf23c30b434a2ddc1bd3546193c75b299832751505ec5433c022da93eba0) (by decide +kernel),
   qi (309,63044824776304573) 32 (expandCertificate 32 22 30 0 0x126a08213e9201b64389763942e47193a515910a3cb43dadae1c842016470bf412ad312c761a78dacac5261e5044e08e111345072160ec01f51473e621190f0484b23a7d0cef9a324ced08d40f0a970108acf383cfc14b94) (by decide +kernel),
   qi (312,51864063055494005) 32 (expandCertificate 32 22 30 0 0x14d1316e54ede24b06c56716ecc8eabfc76e4e8b048e3ce5984e5e918fd08a5dbda2552cf5192300fe47591f0f2e69477e402c49d0470308f5b82a62c165ea0cf47317293cba0334e9d184a111a522c8003230b89ec5dfc8) (by decide +kernel),
   qi (315,42666167225755401) 32 (expandCertificate 32 23 30 0 0x4edff0877ba40875e811aae6378ca7c97b484e1f8db91f09c302a31aa40b674a4f96d820c626c66a83e1ad97dcb1136d2e629e446bf110fd92b1476e20535fc52ace1365cc05c616288814a3db181475f2eebc81f398c08837842714) (by decide +kernel),
   qi (317,70198967010676095) 32 (expandCertificate 32 23 30 0 0x791610b0a8270c621470b16836e4ca4386cd3b082f1a0b29e421a3188db421268d00f86324314b42d37785cbe408622e02ec014233087270323ef1a2856a8f406c1ea7ba08094acc95420c96085e552001ae569807454d4f88948a) (by decide +kernel),
   qi (320,57749445166840187) 32 (expandCertificate 32 22 30 0 0xafa56c19b4357a62007afb47ed7087ce219884d064713b1b205b6f9238fdc76e792c3fd4522da2ed1cc4d6c81cadf0a29650a4d10a525912761470f5d1b9ce0126831159b82935f01f0282165909f9251a5379c44ece4511) (by decide +kernel),
   qi (323,47507799033149357) 32 (expandCertificate 32 23 30 0 0xbf0202a3056f74f6822901072fa6264314abe4ea35d3c28b6828095788125f08712d032e32238839a72571697ce4822fc23dc242ac7007eb2a03a81c0a850c26c00b10edb06ae7675950cac4440ed69921c9442471547c4de849eac) (by decide +kernel),
   qi (326,39082470185706206) 32 (expandCertificate 32 22 30 0 0x4c6cac5ce0b0fc13908da2312af17efed081760a8f818c89f90a4d2e2e1c97c2133b21540acd467f8f0636b329a3a4572f138c558c763f379df42b0da02af9e6a9dd01f970e582a661f08a083f3d22ed2068e70ecccbbc32) (by decide +kernel),
   qi (328,64302683218425597) 32 (expandCertificate 32 22 30 0 0x14ef943efeb27b520001a31016b21bf21362078b99d3194df9c4af563284d2d19f4dc35291dcb069f603a3fb5e94e4e7449aad128f22d92dfdbcf75ab1d7772de233083c24c108816686bc6edc2c252c22bc814377cb2b50) (by decide +kernel),
   qi (331,52898845050503524) 32 (expandCertificate 32 22 30 0 0x217695829dc716d441f009ad69a80b3f0520e2425e9a22caf409efb4d2544cdfb7c5e440261420337bd4fc9b15333883c811bd2486e91b4f52787d29045e5089a1385910c0132c87b00cc279ca263e5439af2367c8666839) (by decide +kernel),
   qi (334,43517434539579939) 32 (expandCertificate 32 23 30 0 0x7e6329a19504394c82d9f9c8aa3e0e43886483b0f5a7b060ed672c02c2517404e287068be863d6e8010e99ac9ba3a7b3a303cac08b149b1e8846ad160fc078098658065991684800ce0744de1d00fd6a396b78269e00058b68c55b2) (by decide +kernel),
   qi (336,71599563548074063) 32 (expandCertificate 32 22 30 0 0x2ad6c2c4470a920c734652976140fa6c1ddaa0ca8a41ca0382913206f210a79f70199e959a832bdfb070a2b3b950229db14c2a8094cb81c0318fe5b71ac240544fe075da6094e962a5b0bf6ab265c38965b44dbf90e75f7) (by decide +kernel),
   qi (339,58901651194672890) 32 (expandCertificate 32 23 30 0 0x4fdb63a0d380dcce8768ea02eed64e19448b45c0211333e1bc23ee22c2283994e9404c910235da423fd4b89f26324d6265525850332f0aa0760b34c00ab9b8848488657cd0cb6b8487d685fbe00756352aa9d6133e6851407027271) (by decide +kernel),
   qi (342,48455665670775348) 32 (expandCertificate 32 22 30 0 0x67ce80249965eb910d2e806df970f0d5e38499c006114c6ec4b9694517358606ce57d03065e282085883842e145cc19156b20f2bb6b6148c168c66ed10842eac1b5b12bc60056ee7753012dddc77032431f670935ec3f792) (by decide +kernel),
   qi (345,39862236252730165) 32 (expandCertificate 32 22 30 0 0x18756c04f43293fdaac484635b401e1cb026af88c13837333c491b01129686b1ba0a9a596473955f83c2b0a10bb0e0105dc23c5b82e2c664357c2650b37d62444e853046f43a7ce4cc2486496a23995035554080621c6f62) (by decide +kernel),
   qi (347,65585638214721033) 32 (expandCertificate 32 22 30 0 0x543cd4a0d56a017033a76269994783a949ad441a3202919343e8295cc5443141f51f333b56ec089afca17d9874ef626d7a3602108c447290cad8a23b0345d493ec31bf82c0dbb21e32d86d6c82db926f93d76574ab085c4) (by decide +kernel),
   qi (350,53954272820527822) 32 (expandCertificate 32 22 30 0 0x34796c00b371dfd44b2c7f0cc176a68e119314451784169904573ce3160e02a95217f2f122ee74a5314c532c4a05f05a57d14f1183251a04b36500b385c5530510fa0b8e160d655175fc225e911a54d5679af495e32617f4) (by decide +kernel),
   qi (353,44385686178144779) 32 (expandCertificate 32 23 30 0 0x283786b1e6c0079f172b63239ac6350e5d1d309a287a715851a3ffe585b8670c69af24014c1f9c1c151882e8b1f10038816c56c58fc48c29ca2441720fd218131ab05a0e7025bd611b89417cd610748689942431258c7bbcf80c156) (by decide +kernel),
   qi (356,36514052261588419) 32 (expandCertificate 32 23 30 0 0x40bede5034c08e5ab8232e709cc5a33b6941f513081351164bbc2bfe4b02d988aa7e60c90b6088b4809eb5b384751c101a044439750229c17d116872258146858bf798ec59151f24bf8bf8d8aec8d3b12315d1838e388183ff172a91) (by decide +kernel),
   qi (358,60076845819655560) 32 (expandCertificate 32 23 30 0 0x888dc820f493101e9e77761d3cc08225ac79cee0b1cce615a300b386c255218f6a700bd2304baa4c13c600c56e587d96c0cca8a1ae0c85ca4a055f50144e241940c88222739256a2e3a907f44d8770e7328aec7264001446585af3d) (by decide +kernel),
   qi (361,49422443964613780) 32 (expandCertificate 32 22 30 0 0x2a15de0c75a52eeddf19331b85dc4396576eedd19bb69ab001f62cf10f2d841bef059ce8d288a1a58457ee69381f8c7aa20275dc6982bf1cffe5944ef3d1a59383ed40c10c4936dfeb2adfe8f748f8b12b2e917d6f55e6ad) (by decide +kernel),
   qi (364,40657560065116502) 32 (expandCertificate 32 23 30 0 0x35c7b8da2b9c36e2209031d0b1b182f419d543c987e3dc32fa600851844ff3503e68c4175ca1f22708e646aa956c2faa1c20d3341de2c05888115d6f82e1abdab1ea14226d160772c76685689a18887272e89e1336659640471f4482) (by decide +kernel),
   qi (366,66894190486901962) 32 (expandCertificate 32 23 30 0 0x5e3cb208b9b4e0aae0dfbd72824ea3c2d74ae3b40bde14b080b450952444a9024c7311c9aee7ecda49aee1c433182d3d3865d680332941439a53cc3a013ed805bdc63ef80b517bac3fd49c3ac9a620e923176ca2aa9e80f234a34ce8) (by decide +kernel),
   qi (369,55030758286172409) 32 (expandCertificate 32 22 30 0 0x921c28b2973196945fba413831899dd704ba51834c331c84a1e70724d6cb9eee8039748552730888d4884b167fd513fb99339f40208952cc4889c95a756a9466f28a279ea08067707b0721c750d9ed08137e69e998e1407) (by decide +kernel),
   qi (372,45271261009490775) 32 (expandCertificate 32 23 30 0 0x99c9963dd3808094b0d531407618c46b000d865610bc22335bc183949c79ca88b10eb023ac80be3458b5e78b58d065ef5811d4a51196484f301102fe65905bc0c6ce84fc25641aeef6f7000471ca8b49117017a8107443d4500a27d9) (by decide +kernel),
   qi (375,37242573739065025) 32 (expandCertificate 32 22 30 0 0x5d91cb893bebca68ccbdd187649ab3be18bd3469dbd6b2ba16135422bd460ca3207f8e9cff5a1b27300e2e0076518ab34527b8123dc844c460cd47707c0d69e3bd815faf81ea63398404089854a15387e7b52075adaf521) (by decide +kernel),
   qi (377,61275487705938647) 32 (expandCertificate 32 23 30 0 0x14fffe3cce5c549ea0c4abb14d7ac0436f809e89004b181183081eb1843e6b28d297802b480220cbd03fb3046adb1a22383a70023ff6c0e0bbd017eea040bf08ec4b852e8d08403f07205932bd4aaf8f00406e469e09041e7c010df9) (by decide +kernel),
   qi (380,50408511236459189) 32 (expandCertificate 32 23 30 0 0x491ca23da8886ec6ba080f50e0c364d0af48157e0215eda1ee58116e4c25338e012611da60053b76a3624c9acb54244b060bb7e878c0b0c1e6215d1d4857cb84a75f82298d04e8681263fc90319ab811a4eaf3a4915ec08a9c009a1b) (by decide +kernel),
   qi (383,41468752028063646) 32 (expandCertificate 32 22 30 0 0x36ce4d266ec80e3a8c707e14d4a4235948d3a2545bff1982f579af622127cb68154f2d26fa3d61fbbbabc0573f6364a302a4a49f62eb0033c218ec59dec63f886fe1056978379aa074e1acc28027962523d91247158e57fc) (by decide +kernel),
   qi (385,68228850746984511) 32 (expandCertificate 32 23 30 0 0x27d0449ff3904daf231dcd0f6ba232eb8c09ed194f740057b722126a907d14c04a6316bb2a2b3fb03c92387d7d965af640c20148170f0c9f5f2f435629353403fd30874ae0147c448e510738d406a53d876db2f14685175d788a4ea) (by decide +kernel),
   qi (388,56128721586604965) 32 (expandCertificate 32 23 30 0 0x17582e3015783b3b8432c114f7c164633f814bb71583780ca4e452569ccee579031019d58a234792ccd9858478e730faf60bffa0056b5009ea63bc04a3de27e969498cb1f6390f581c03bc08844d83d5f66392a1794d80502717d76c) (by decide +kernel),
   qi (391,46174504662689966) 32 (expandCertificate 32 24 30 0 0x3858eb0d00df86fe2e1059a005174017547c0999fb008a1412d89100017b135d5d06e6384743bd3b781413c48e1d749207fe0e040dc612ecac2196d2051d42199b6c023e7a235b0209df2f1511030c478941281f41e98e08f9bb0e8742025165) (by decide +kernel),
   qi (394,37985630539527492) 32 (expandCertificate 32 23 30 0 0x839fd44551c1db5221d5a560a8d0a0aa94ccd19d81ece310d49e67e270495dc9922b144645adc8dd577234998cb52d5ee410edec1758baafc55196d06590aec0178f9435d381c35c110d6482ba0afe6f606114a2c6e70a295c2d10a0) (by decide +kernel),
   qi (396,62498044668853186) 32 (expandCertificate 32 23 30 0 0x98e7ca8acda42359800fd072ce95262f6dd861708fe5481559c51fa4f8bfb1a93ed1e0822f4a108fc3995952b86278d2b44398dc7e3ab8f91b9228140992c60b8d6da9aa86591f4e21a02ca05bb03f81c43a36c50fc781272706d9a3) (by decide +kernel),
   qi (399,51414252336359339) 32 (expandCertificate 32 23 30 0 0x52815e51edb1f08a790899d107a18b521904ba650012912525143e93f0278fb151a5127638602715c00b980057d637945ea68dd81359015e64017fd8c81fcb81d9189303ed515ae036f380c3bb5013943b47540666fbc0d5c6b91ad0) (by decide +kernel),
   qi (402,42296128739915944) 32 (expandCertificate 32 23 30 0 0x179c86068b9472e170bc0c71abc261b49b848db6897acb27f15640ad4c06ce28a4b73145e5964528c8bdc10e9ce108c6727918b8204421aed3014161610bb91b0cf1b97ce703a2840f6409c3b7c155ab93aa91910fd7845c200eeaae) (by decide +kernel),
   qi (404,69590139896614535) 32 (expandCertificate 32 24 30 0 0xe1a8b0ad1f51ce6343ab71d101b6e08accf02fe810c9c920aaade3515411dcc0d05b422016b6115db7c0ab707808f0a02a12f02e3830cddd903b97e05e64709c765087d1d00baf200c45625c1e900d65c3d2447029b6d086aef133a273c8c44) (by decide +kernel),
   qi (407,57248591243530509) 32 (expandCertificate 32 23 30 0 0x12c84c3be676471871d419305d1643bea60766e81e94a6075cca4f0cdc7f5f202064a057c2eaa4274ada05852dbf6ab1cc0e84fdeb8bd9a449d3c675828149242fdc91d65f1e7d18656d2c837fc163dff1765c22eb3f8201842153a2) (by decide +kernel),
   qi (410,47095769662740385) 32 (expandCertificate 32 23 30 0 0x6f381ed6a400a7bdf84d61c0982444f797082e4e24385b0e12c42eea1112fb7051e704da29eacfd84ccf548cc590184af237b724b8f7712472101e15a2769342e351aa34660691a546f2ac62a0eded73d57fab223cf4497dcfdea854) (by decide +kernel),
   qi (413,38743512668995996) 32 (expandCertificate 32 23 30 0 0x40992571fd049e7909b5ed16a91c0ea9f52f88900ac2869634208b7389ba059c035b013f0c9db198b0e449694477f545220114c2f97292a93010b4b4258538827e22f55402ea6002ecead07b47a7ac9962114c252bca00b6513805e) (by decide +kernel),
   qi (415,63744993857493331) 32 (expandCertificate 32 23 30 0 0x76f5d213b414131a906416708202702fb945b7fc89b98c0118068fd8155556e856ca1425cde401c059777dbd8b5d40596e8abb050c0fe30bdc849ac20748060f7589868bfb14ba10f021c00ba88071a2952e7d03e4b043f51b34d8a2) (by decide +kernel),
   qi (418,52440059792817471) 32 (expandCertificate 32 24 30 0 0x61e3b39be66121e9f37adf10af38c01b4290019880b9a0e0b1aed1d86c409cc5b0d3ff2290ee61c456e15a19b3026f508195b1144d48189be00d3d810fde8096e690238f9008c790807261134c50313fa2ac341004de80523130f2bef154bca) (by decide +kernel),
   qi (421,43140013115728134) 32 (expandCertificate 32 23 30 0 0x3739e0251ad9dc3e7812afe0c6b061a88b5cf49f0ac8a075157e552e1c8842116f5f94f2a3c364e1122d709b60ca3becdea4941d85bf41a7e8d1787b48bdb751a2b0938c6e01530a62f15916fb315854234014ae6d89a51989ba39db) (by decide +kernel),
   qi (423,70978589230369194) 32 (expandCertificate 32 23 30 0 0x55e76c321191121753ebed8c85c764c362615ad824393896464cbbb024914d20017f8026baa6486e49a0c206411f55456e858a74ec26d3ea1de54d1f22003c4ae01119f9601f28611447043326b7e7770274804a490a811220ced0ae) (by decide +kernel),
   qi (426,58390804328438240) 32 (expandCertificate 32 23 30 0 0x7edb2038130ce8cb298c3d55ce5c6cc218facc9326a67895d845169307a8e88d718e2637ea31dcec1cd40107fe71f43da49926cf23d4839bb81051b2f8b06c6536201b7b716580e59589418326396cb41ee5e001c11816c473fa99f) (by decide +kernel),
   qi (429,48035415568152277) 32 (expandCertificate 32 24 30 0 0x24e528369bb02031c34409972f73149dd461a810a041a0721fd882282021f3905651827014c01545965002b370c5a2c01f15a0222cd15164b005a8114903237f8440a68d10255e50159fe296bd521cea92ad95d53313b1d88d134716a3db980) (by decide +kernel),
   qi (432,39516515919636101) 32 (expandCertificate 32 24 30 0 0x16c68219091f17bb6c1b06ec02793f0306f71d827629681e198dc8219e2305504803cded30b7ec24c92829fd160e053a1c2ed68bf3b202e5b721076424e6c962beea1c7d590df39c328ad624689f02bd0031dd450c990d13a6d2396747394de3) (by decide +kernel),
   qi (434,65016821940941933) 32 (expandCertificate 32 23 30 0 0x5922c00064ac53eaf09ff5e4b56d4a96e0c2aa8790aa806458d20947fa5f9ec1f647e9884601876adfade932a09512b4c71072385d10a999e5b3090c83999c424914b9221e2e91b26dcf4417ca820b76839ccde0884546fe478c7e79) (by decide +kernel),
   qi (437,53486333965991449) 32 (expandCertificate 32 24 30 0 0x1361d4087c056eac0f5ce388287c3661b4d30d4202063cf80acf5d2f0e58015a1739df542a95f231553c711f14140f0517f9e56ea493101b1f0ccdb2415efe0b672153233f00a4f59449fa0207db14ed7e01c7353614f707fae4083b4a153ce3) (by decide +kernel),
   qi (440,44000734513295172) 32 (expandCertificate 32 23 30 0 0x259c810d49f438f56638aac30cb4ed72ff07670a0fe4474b78445fdc2e13a4c3f394404243420023b5eefff21496a3775401faea51a4319a73027d88aa66300e82bccd54f210391237e7a00a7d0180ae55c9c661ebd11a27172f651f) (by decide +kernel),
   qi (443,36197370321557374) 32 (expandCertificate 32 23 30 0 0x265564841758f2fc0a48b8920501852e478092d784bbe2db5a7610be98c9d6403219afc58624013f9209159c09cc3aea924456863fa44a624bc1d640270c1ec86cb488ccf00801105fac486aac4021a453f64e8b80e94a47e417632b) (by decide +kernel),
   qi (445,59555806633185190) 32 (expandCertificate 32 23 30 0 0x1c23bc50459d21b60be189000d7821c4c58eca8ac860a952597c22ba4b09ef005a6a20c7864323fd5671dc0f2b0f5896eed5f4384d362a51301015ad304241a66ca18b6d5b232d263f9404323f0ac6593390132282dec0fc87972e20) (by decide +kernel),
   qi (448,48993809111279410) 32 (expandCertificate 32 24 30 0 0x1471502dd73720e15107527a4ec5590dd9f015dd9470e8cf0be0aab4276322253e050274331780183a4b1eced101a61b2957110efcad54e0433ef25c01097d58ffa6032fe103d3b450718f1194c70d94130a9b7a18573517b55227dc6410f14c) (by decide +kernel),
   qi (451,40304941985202806) 32 (expandCertificate 32 24 30 0 0x638e1c842d0fdf22110cf60b634b86eacb01096c1d9a103360d5399bad04e0a80399210761621114b1421c8002e25d012bc708093f1de4ed04d0f0082fb31778330b8f890d9519062c9d4dbbdf3257682b0d8e0fafdc4a5ed9577119342269) (by decide +kernel),
   qi (453,66314025298211494) 32 (expandCertificate 32 24 30 0 0xa429d365f131e106a111ae811d59b13788a0fbba024c97b28ba0006d52b91b9442111550afcfc01863e3603b40a619f2055da35d80e06398c3a2421318dcd143b4f1ef19b2b4115129a9b0fbc0d013abc0c06af0707ea20e6f303e68912bb5c) (by decide +kernel),
   qi (456,54553483203949418) 32 (expandCertificate 32 24 30 0 0x27ce119b6d030f21504d876310bb85c2c74355fa503f173070f1b479fe80393691f34190815b15d070a1379c701383775e52b17f961abddc746eef205ad5a3d10150762040818820d7e4c14d8e21673e803f5ed017b2c18527318743503bae5) (by decide +kernel),
   qi (459,44878628861696574) 32 (expandCertificate 32 23 30 0 0x81026276148481715496d897d650186fb80622b99efc90440022618e4d472c1ca57e2006544f8231a71590af762a53cc8634f6c3a113ac18010a16a27b71424ff48cd0fc7477db42fd3983a51eb23660631a5652af8c378e5afee7f) (by decide +kernel),
   qi (462,36919573420750776) 32 (expandCertificate 32 23 30 0 0x69c41c1f7a12c9512997c397927291525a0510e50e68d70f0e580c90fd54f13891bdf264beae4667425f10b0a31628183e1d7350f0b778ddb701ff98062d82051e202ceed3aca608e1fb1d34935316f2d0cbea20542dc5707483fcdf) (by decide +kernel),
   qi (464,60744052843983377) 32 (expandCertificate 32 23 30 0 0x772774d03d3c810fd063f26032e631f09705a3b18a1adf0152b43311c524ccd9be26ed36fc634f120abdfcb8166143b6b92aef0ec2727c7cde25899ec85beb408632013a5902bb6131756131df20a0fcd0c2a191a06938a69924d867) (by decide +kernel),
   qi (467,49971324341450242) 32 (expandCertificate 32 24 30 0 0x6b6b366de5180c82c95814401cf09c05d38200e7de28a30420c20114f9a306aca900b92701436515ba96ac6e5700e6bb38c2830f0acf321db81477450426b33e16641345a7a775660e5f7415a0381bae5a04662e54206f1e26ac04f0bb30a36a) (by decide +kernel),
   qi (470,41109098578787954) 32 (expandCertificate 32 24 30 0 0xb372105c5fb0c271f09040b39c20251747d91cdfd223f962b1d1b017a6f194b2d09c13431238320dd6e19e76523611c1f451622873f0c890707f928101ab12abd99152dd504747d1470490153182d0fdf19e1d614310e11b7bb1a01fb2fcf41) (by decide +kernel),
   qi (472,67637110211974849) 32 (expandCertificate 32 23 30 0 0x1c5e88ae7056e506788f26107924cd94602a3bd8071b2b2137af16cd896c2b031ff632bcbe16b4a2f9e6c4828422314ee9fae45620cb8efb0161b14e06a4180db3280cc4d01af1ae71e4c4a0142410ef2c9bb25dc4aeab97507a666) (by decide +kernel),
   qi (475,55641924002043070) 32 (expandCertificate 32 24 30 0 0x2a00e325b66315e0812db91939ee00c76880ac26d02d05506431f0c44cf0f241531ea982e3a630165641923245caa244eb0f508956805bdb301f8c40539a52ccbc207d23b3001ae10f9b53264f606a0143270831523e60039bd2cb742183c8e) (by decide +kernel),
   qi (478,45774038792405408) 32 (expandCertificate 32 24 30 0 0x11df891bd36d5c16fb0e3b2b179a8716d28f14f7cd36e6c8339a750d79680fb9431fe7e85b3139150ff2252c4610800f0b97804465be1cdcf912ce990367511ee6e2a55f962e28712064f1085cde7e83e97a38490f699c17a34f4191a9105283) (by decide +kernel),
   qi (481,37656185779839336) 32 (expandCertificate 32 24 30 0 0x1afdc318edb81abbb7033a3017f4a33ca3d0051cc764181a01b386267a930892e01bed2007704e6b787953b9d1fe587e0e09d5434cca5b508406ec961aa4d468dbc82ab6d6055d991c9b6772eed302500017313b2f959a024ddb20cdf7039bb1) (by decide +kernel),
   qi (483,61956006718858265) 32 (expandCertificate 32 23 30 0 0x91090e4457e2a13f4be87e10f160e651148b38145c5567b113dcea0d4a3d2b189be6a0f09f210dcc9869bf0f93b51789bcb2fe3476db80ccbcc1e48d9141b2807e26963f51315b6802dac02dc16f99a6d63c3807f2e4735e71164ad8) (by decide +kernel),
   qi (486,50968342770954799) 32 (expandCertificate 32 23 30 0 0x95140a39d548818a612438325431c6c16349818993812444e70818c2bdf0d3b0065e54404b0186cc08b52803a0a11d07ac07e43427f92580588557612c140702b4dc8dfe82202be4a2360ddb6a32b991f5ceb144036e090a75162532) (by decide +kernel),
   qi (489,41929299552916902) 32 (expandCertificate 32 24 30 0 0x480c3046c2a35f857d0365880937793995011f84bc125af5cdbade0a61412c0e5b1b074105bae70de195280212067c8d41e6ce01f29400c6bd242d670557f4273ad71c843a337e170a8a142f785b4145830af2f73b764a11ed8404e559a88b1f) (by decide +kernel),
   qi (491,68986593066161151) 32 (expandCertificate 32 24 30 0 0x27aaa5197cb34f6f5c1450102ecd2b47b25c055c8b0e778d0df51912088b2c35771c7fca138efe0146c81fee3b26000205834f0856df1b5d2b1e46b129bac78998f728a50a5e1a141b66ce11435465c7de4e8bb84945b82bbffd08bddb2a7471) (by decide +kernel),
   qi (494,56752081165460744) 32 (expandCertificate 32 24 30 0 0x2c27f800683e8d00803c3d5303a09c083b0e069bc713204f05f75d2a43d626f7490642f416084651d485739b2e2daf540cbdbe3e21b204f73c03796233df1732f8a91c89450ae6bd076e2a0640a35577d40c6cce0ce8940ad8632388e3142e52) (by decide +kernel),
   qi (497,46687313773013223) 32 (expandCertificate 32 24 30 0 0x41f5ac2095ad8be3830c634807e6b103ec0721e6d086bcd11b3f3210c2d92a2a5b03fa150f54dd2bf9c62aade85026664c0cad1bbbff0036745623e11205a822f51999966c01414200b68c3bcaa70d87fb2fe86a41fb4809cdb41ce3420c165d) (by decide +kernel),
   qi (500,38407494889656248) 32 (expandCertificate 32 24 30 0 0x2c19a6159cea1df8291a23ec0305fc2f4eec03a92afa9613151b7902d68c0fcda310199f577e1b762521046647359e1120b0f0165b462d419108058504803718590f359cf73d94a125d74b47c30b454c307c12220bf2385b61580ae5d8221778) (by decide +kernel),
   qi (502,63192141268647888) 32 (expandCertificate 32 23 30 0 0xc0b74f1e9cd57e197f3c91cf7f4927715286d898fd084e54455ca8b8498221331ca58afbca0841e1f5790d066d0dad56934f182563a11dcc4082de664b8c3fbfa70736cd48701c541b29f5b4119db53c5ce42d4b68906bc613c86d) (by decide +kernel),
   qi (505,51985253523944315) 32 (expandCertificate 32 24 30 0 0x4d72dc2eb7b8359ddf39641b384bbb56428b027cbf30b07f0edbfc013d6b1941a800dbf40f74aa05b0ce07e7ec0034062663fc16b497c2909d5320351d5506024867641a572c0ac8008e7c037258976e8b2b72f10360195284170227131fe7f9) (by decide +kernel),
   qi (508,42765865022041352) 32 (expandCertificate 32 24 30 0 0x39f6ae10d3ba26f5fa19702249d4a903ab9b43cc9819107292757029fa36332e6303d255398ad3069c2309b8a623e0d61de7f33d87360f9bec109ce609532f072fb8033bf7120c8a15b4ac3cb25b078306addb862a6d7f17b302891cab897515) (by decide +kernel),
   qi (510,70363000547494229) 32 (expandCertificate 32 24 30 0 0x7029700c01f237c9e62552911378ae030696ef6943963f00123d80481992e51e1062ec425429001e8ae13673625a4e03d37b52a572466f19336c99f5613120d86b825744e589cb96f2f6b4b42b683c99e0f179f1258d95db735070bb805ef74) (by decide +kernel),
   qi (513,57884387975023685) 32 (expandCertificate 32 24 30 0 0x36bc4f07fe630cf8130327e447ff163b04876ca572216d385042a70cb18633aa891b5914003f5d273d2094404d1504f298e60118ae901372cd0329121742c8b5c4d10b173e49a4db0ecbcc0aeec90e9dd2147ebc61012a1b0e961f372028a3bb) (by decide +kernel),
   qi (516,47618810243622970) 32 (expandCertificate 32 25 30 0 0x3028aa971f5c44314da7fb125234c221a0765c12a34c1fd6be38705d032f38c0c86ea25b674065c3303df3b006679e07f29d268de4066418423890eb931f109276087e34e0ff5cd200ef64041dab8ce97e805997e0aa1cd0c12fb890dbf63ff96613af08) (by decide +kernel),
   qi (519,39173793976997545) 32 (expandCertificate 32 24 30 0 0x5832d35d5f0811ac3d3a85d3231cb900ca463d41a65e85cd43739d2101e214266802980c0a5552a3834efae37f2505b937d8553403fb10ef7729204509c7bb0ad1d10f863e175dcc3f97492dea6608bc794b46da3099090596b81738da0508e4) (by decide +kernel),
   qi (521,64452938941613235) 32 (expandCertificate 32 24 30 0 0x17162540a2fd146f021c62531a122d020e8a04b4fb153b56062e271439d01ec249970e1e2fe5a502a00333ee541789f2574a11098eff4a4bb80c9bef6da8443e5a4d95f93918f9c308e99b0e6a7624320d2d80ee2176cb1a5e8e0cea342d670b) (by decide +kernel),
   qi (524,53022453488301604) 32 (expandCertificate 32 25 30 0 0x4a85c38ba43fc59ca0ed4b33c016fb610be6f43cad389aa7611cd0bb859877206a9da1b53cd0ddd8f93b32c012e11431718d0a3e900c41cd031490e301db41ba6bd0a94fd8381d302a3e390d8f18078d30c1314f60e58944501a80d4d448615bb40e5c6b) (by decide +kernel),
   qi (527,43619121487476101) 32 (expandCertificate 32 25 30 0 0xbcbdd070de104e19322b630f0928bf0d1ca10ae4874223d062f002d87940342795acd984551432568cdc3d8a8037a22405f08c9cb83e6ea4315e66255426083a210b61b44963e4c0196bf06df600484d4009a03420fef80c408604f94fac7a2ee432655) (by decide +kernel),
   qi (529,71766869851051988) 32 (expandCertificate 32 24 30 0 0x8d2cc36c7d1c77e5ed16c7be2516011826264e30fe1e1152116ce34d025d10c215294956175bb72da630d3bf794d437e84bb612b6ca7175a831acc442376580d3e3c30baef02f63a2fc893246fc02fc52a2c2c670d5fb913a88d1e88ac2130cb) (by decide +kernel),
   qi (532,59039286356290314) 32 (expandCertificate 32 23 30 0 0xb05cf0b2fe0a72d29515076771ae6c199a109466298494d188aaa41568afedc4230d80ef0eaaa9e19192b61bd884a51bfb2844bc3ed72118e6204ab24e1babc4060d9e270e61c8bc5219a1408b0c26ff8289d4feed5f45c0439b65a7) (by decide +kernel),
   qi (535,48568891755963263) 32 (expandCertificate 32 25 30 0 0x1815940c571f800ff0c68500e4fed1f896da382e1c480817a622251083cdbb8c0bd0240bddf0df9aa0d967343b38ef6c85ea13eb350407f31ae429a12f5fd0372de82479c414538a3b95480d149f819ad84b5be0c8d702527fc540452d985831b441e0b7) (by decide +kernel),
   qi (538,39955382119064933) 32 (expandCertificate 32 25 30 0 0x78f41390fbc30b932258aeb453f61878a38c5de8100fa51622e1e4e2cdc1c6c981a0d8283085f068a7d250b6097c32c1972d542a8df14f0a2786c094757138be1a51dca08472560fe4ca18a22e9cc7ff47641843528532a459785f84140226d244741b) (by decide +kernel),
   qi (540,65738891811731924) 32 (expandCertificate 32 24 30 0 0x1a39bc00989cb358b011baff2f7c9c81ef2f093aa80f96a6a0d8873d72d251ac6c1602300c7d5f4b60a8b368101db7a108b6eb72e2b24dcffd02ef5a36a49a2feb7d7b1a6725ae949e6bb869d99f15bece46cd001e61a928640e0cad3a583969) (by decide +kernel),
   qi (543,54080347470541624) 32 (expandCertificate 32 24 30 0 0x13e13fa44be8031db41ef68c40196e16167d1ba1028ad0fb029e1a28a08e66ae49598c0c22670c2eda34066a3c0072943642070c657b84c1b5389d4250d9731763bd02b0d6013c3a0346123d886c0aa69f23c1c102876c1895f67f72c84c4bab) (by decide +kernel),
   qi (546,44489401964828551) 32 (expandCertificate 32 24 30 0 0x5281110162df06e48522d32d2185c728d5082ff7723a75b77a807c22f717651a335280870c728c359a934ff31b5253900a13a1054baf098bf94b1ad5a257a009aff20039ad17ea1e09630c33629293f0c8222c0d0da4f90b145f1256bc2af504) (by decide +kernel),
   qi (549,36599374444963555) 32 (expandCertificate 32 24 30 0 0x774b32413b1f04cd1d3ce1ff09f7b416af7821467eb841378dace71d6bde706cd7231484414f2415c0db1277cf0f0e440fe52529aef4076da56f75955c5efd0dd7da108469262eb60d6cc20e465e06a2204c61e707a9ad502b8f1d196c1dcd79) (by decide +kernel),
   qi (551,60217227052034322) 32 (expandCertificate 32 24 30 0 0x2f00d96e23d505467b2e5cb811389a50237fba810f065dd01c9c743e848d1d6e1981382d0d258d1dc4ff086c6b0174886352fe1834850d526f06f74b10a099cdbae056e643469eb3529fb225bd250a0de01d34f133fbe436902b2036f2743fc4) (by decide +kernel),
   qi (554,49537929115278145) 32 (expandCertificate 32 25 30 0 0x2137ad8eb374c65f7344f6f180a1afe931b6dd51f3581bdbdb105f8407ffa9a68649e1a53b10236ee8148e78e5a2be320ba906b0c78410738bb47400aa5400620fd051abd822bf8005d0900010ce0c3c7d02448aa25d009007778917ce70e62cde2dbd36) (by decide +kernel),
   qi (557,40752564360191982) 32 (expandCertificate 32 24 30 0 0xd8e862a974c207960171df5483fd43a21f9135a5708f0ae1d834030e7141025ba2dd58b3ecfea0dfd6c02fc4c480c763e4b633c3c3c012720dd18e40bd025008ec512867424202da4dd1ad67aeb271dd33dad51091c8f420a3f115b77105702) (by decide +kernel),
   qi (559,67050501770748666) 32 (expandCertificate 32 24 30 0 0x277af01097b9ad53d01e97ee647b9f1b2d8f40130407dd8f005fd209469407afae1a6bb5026a6d212bf9521bf957cc34318cbe2196751541701ebfe94f302b09822a867fcb02a25050038412590f18a3bb30f22a5707b13d1ed50b5ac5024ec0) (by decide +kernel),
   qi (562,55159348353802477) 32 (expandCertificate 32 24 30 0 0x8ea6d51e26880ce654234b4220b4af0b7f4356a765343ca55e91830e5ac212c9a3229a4d7e6fd937af7012db1e0023182358b181ebab18c69a808ace5de5b3178313cb1ffd076f1640071d2c183d7c5362363500058fb22336e62d7d99a0cafd) (by decide +kernel),
   qi (565,45377046113970638) 32 (expandCertificate 32 24 30 0 0xcafac66512b350eb6102b141a487388e51419a79f3b44015325e95057d21c1210502f1a0cc0db171f46a2e95513a00b10075e0665e8024f8013453736e2300e69bc20bb7b2a0bee30c164aec72753c1b808679db8d12732c5205f61b948ccb7) (by decide +kernel),
   qi (568,37329598254535447) 32 (expandCertificate 32 24 30 0 0x28e8741c27db0a27da175b9227f45a0ded32badb33281895060a72054a3b59bdab1ab2781c0e53d550dda7950f61a15306760094e3f80e0769132cc0524e1b0a8a6909199b24c02f17976f53b3a843ca1411976c23e0ef106990135f8833f482) (by decide +kernel),
   qi (570,61418669798164180) 32 (expandCertificate 32 24 30 0 0x6f01fe103b3000d3b164b7935be9c430542c5c5a9b436e8814700e08948094f8468b41974994c511fae9d1f69452c70089fc1201b6cf4cc60f32f1ea1a6275058a1772ce1f3fc67a1d15cd0d205d8ab87e34031712081d02051047dabe557585) (by decide +kernel),
   qi (573,50526300525047931) 32 (expandCertificate 32 24 30 0 0x124a7281abdf06fcdf1dec4d1b55e803257337771f23518484d1be186a3920e7c842094f12d3b8e283c20abd5628c48f5547bd9467a834cc5b7758d42d496c3bd96b0855af028ffa1f9d8310a69848de535a6b180881c72a9bcb5495530c496b) (by decide +kernel),
   qi (576,41565651830899238) 32 (expandCertificate 32 24 30 0 0x6fbcc31d807226abe149c45c350fc5252e956bd4592a0bb82ace1e3ecdfc3bc5f832d5a90aab7e7d200344a2e94f8c6c48a90342ce490a6356c75f9de1ac4a5b714a0f04752f1d7d868b12f28c5b27266e17e93224a42628c76005cee16f455c) (by decide +kernel),
   qi (578,68388280724057545) 32 (expandCertificate 32 24 30 0 0x1014fe588a341411500bd3b20ea5072000fc0441563f4e890ee8c10f0e4f229eaf47a2ff103a8d28766289805a8987935cc16305b9f70c3e618a5dc393c5751cb4ab0a435f5feff65985860808261f73f10c69434fdc9e182b66789451356c47) (by decide +kernel),
   qi (581,56259877258988712) 32 (expandCertificate 32 25 30 0 0x370f2902381b91f4ed63bd43e1d7efb12b342806267677e61e522ac6827ceed06de250da54400599ba4013981780840c783682de940332a147004ac2a11144cf60e03dfc547236fc27bf6822a3b08dad4b44d81362b719c0007ae07c18987e03b879ae4c) (by decide +kernel),
   qi (584,46282400371603935) 32 (expandCertificate 32 24 30 0 0x171a8a0bffb0092930350e4262f1c50f201facd8047d8e254dfef41897a3195f19ab7ccb24db191435986df75a449ef1e029130ccbe82d9ab65de618016fbf32e741191cb642ba402a68494f168e178190068d0f5c06907a991614744d2fa621) (by decide +kernel),
   qi (587,38074391351701792) 32 (expandCertificate 32 25 30 0 0x23e19a09d450854c8543b4c121508fa84b55bc042b049339160a1266849eb275f18002fb62d0a3dee1eaa2e8cbce723723f11292260094ca91e7fcc03871d0b0e8402efd6811b6181dbde00293c30a564686703da0a6cb4041fb408475e44c6bc4240999) (by decide +kernel),
   qi (589,62644083503152397) 32 (expandCertificate 32 25 30 0 0x16c28d267d7a024776e674f832536dd88aa8d83872be03a25a062e56019329c1f0b5804422d2e1161a1a407cc1ae7a2df3551078378c855802cc1bc52775c0d64621692dd72e574a0cb0cb0a15558879f88b9fc9c24b3c7055a8eaa1af2c0175344d79dd) (by decide +kernel),
   qi (592,51534391734597332) 32 (expandCertificate 32 25 30 0 0xde0048f4fd84be64d0075cd7021dbc260b6a8fd3ffa0d63b025d68c0b1d2c8fd9a7449485a1cd7eb084d2e48a732e6452503381c605fc94c984de800382b023f0802406a6d4326250b1160e887f02e8f7858fc8c0412080f30688d2e2b4829ad83a5339) (by decide +kernel),
   qi (595,42394961869324632) 32 (expandCertificate 32 24 30 0 0x15c0e41aff534942564779e00964a920f655182e533cd33505bb5319c93110a9183c4caf3db4db0feeed510bdd38072437b23d2c7792763cdd1cd38d9d6f0e00312e128ae57ab7a25da4111ab77c6abcf41b836609063f5fbb2910f758065047) (by decide +kernel),
   qi (597,69752750790492397) 32 (expandCertificate 32 24 30 0 0x28d52412ca7470356a250cc702ce1f1986794ac1c0e2f1e91267701d5c2f0f62460c3ae8167b153626ab0d65768dc19610f87451d87a4598d531446037b5964dc026006ddb3893e31b30745f3a8c3d27514aca3a2884a6313bf7fff31029993f) (by decide +kernel),
   qi (600,57382363709129646) 32 (expandCertificate 32 25 30 0 0x2a36e4146b14445669a05b41a00438f82af7b0a59a3a5be0b296b94a1188fec0d3f3c9f993a05785b0919748fa87460a29cc085fa535909a016d82c67b5730107c40e08e3cafd8bc80836a0eaafe0bf1cd89e26f64be86503c6e73cee95c4f0060051c41) (by decide +kernel),
   qi (603,47205818086469688) 32 (expandCertificate 32 26 30 0 0x17d2a283b9d04347fce441b416398f4305e42bb1ccec103bd07f105fdc0152e600fe252817113f113b00410284f1713e28da4e2027a7fa807fde68b1dd811bc507195a3382a72f701c67481ea4bd40796084c60eb00a579c35a170010edec2394e410127680d3d90) (by decide +kernel),
   qi (606,38834044420138234) 32 (expandCertificate 32 24 30 0 0x373b4bf61f983e9261203ffe0c1d876d5bec0069b61f6f1502618e19a4f811f5505b3fde078d34036ed309d84427f19a2c30e15f1eaea21f8c0bbcf7104c33592c631b25b6574a60aab76930ae9420b6a69de0436c145609dee15d3e77004518) (by decide +kernel),
   qi (608,63893946431044777) 32 (expandCertificate 32 25 30 0 0xfecf90cadc4c0694b617c91115d65e53469886bb6d803c0de09f7af0caac242e44d20427830cf367174b42c347d4606c82137c8128ecc7ad33250e155b5f14b6c50bd68607495ca440de110d7452aed81ccfe43409a7780c4fe725d3f8c5c8d9694564e) (by decide +kernel),
   qi (611,52562596189648790) 32 (expandCertificate 32 25 30 0 0xc4a8308496e0d52d5c251ee02cd61396901cd5f2b86144e6400cad18ce0c309ff260a182dc16e44a82c1e8df547ca04cdec037e9d86263bc0a0792b2a51f053ff806264ceed8bf2cbd1a73e4813853c7a00eeadc10a64664d4e6008852cbb31e81170f2) (by decide +kernel),
   qi (614,43240818145076733) 32 (expandCertificate 32 24 30 0 0x77d50c5e24e1a68fc4b28ec1029b1ff7d5596444837789f353fec38d6d4704d092d1b241a119a59538826eda2f082401eaced2298533497c489ffbd831f5407e83749524003441412ee7f0a1ac7249c635e3fad8d108a30db1744583a38e205) (by decide +kernel),
   qi (616,71144444506103477) 32 (expandCertificate 32 25 30 0 0x21382930d4d491de1510ec5340b0bd1a2091d3cff16af395538e04090f6650d0f8ba6afa7b0646f77816f9837f23a5ebe2321cdc701b26d02e588027cb4c09a6e9b7f3a42249a900ccf12a80d878cc793460bfd002f5f80306f28718ad43624c011b536) (by decide +kernel),
   qi (619,58527245797016994) 32 (expandCertificate 32 25 30 0 0x181bcd938006db4cb8834ee7125894390d39884d354027a9550e945a0b5f5143378200078193356948ae3ad028e9268ef1dd238efe055abc0140f7674bc26cef21e12882004d50740c079b02d55ac4fb33425d1f00379b1072a13a3255c869d36c4d8c43) (by decide +kernel),
   qi (622,48147659657256519) 32 (expandCertificate 32 25 30 0 0x2c7549886ab5c57cc1279ff1c04218d015235826e5a565f42e0ec4f98e6b570c6e56409fd28070f7704876c8c3a2080ce44c0d7225055bbf87af0144efed80083f18b104f8539dc273e80e6087d381dc4b04f627e0e572f1e6dc11061e9404b2a0014b80) (by decide +kernel),
   qi (625,39608853943186243) 32 (expandCertificate 32 24 30 0 0x1697fa02e42f9130610e24f052a3de34198f15c54a890a2e51b149aac23572f0a6a2a87a3e3a434b6e6155968d2ca0d41be8f46ec0f633aa5259b3633dd52c00562d36107359552b1811380d295b32d372dca0c802f2771510fc30a34b757579) (by decide +kernel),
   qi (627,65168746388121121) 32 (expandCertificate 32 25 30 0 0x399faa3bf1f8fba21894d48b577617c1d881d2bd5f4cf45ec1dd8baa46956443eff49778e22040614d75be66901a672bd2345d6e81d3a9c8640dcc29f61f3ba1e9101a1141ea1bc863f2b43ddd61ad467d2569c0de1f5c1a078e8c37d38297354231a0a) (by decide +kernel),
   qi (630,53611315185879523) 32 (expandCertificate 32 25 30 0 0x41f4f2948471ca6e3f43b081f4746bb1c8def41714301eec9803b74908569ddd45124aea0c70060e60037d44526e4e0d66523685d38ee07281264760ec3b219c036a470a7c004b620b54b705eb9c23b9d24bc221e936abe0de1f0c84e41c202450210a49) (by decide +kernel),
   qi (633,44103550785559030) 32 (expandCertificate 32 25 30 0 0x348fa0b4e3049f4341a306f332a2b420b3edb0db6b92be9d3442f20d1eb28b879c75004e9621729ae03ca440c9dcaa1caea234b77b31c922106faf44e1c954c07621487b5c375eae033ed7b50a15033b0601dd38a59a5d2421ae6034b17937dea42fa506) (by decide +kernel),
   qi (636,36281952515999890) 32 (expandCertificate 32 25 30 0 0x716c118d049dd58b5c807ccb901f34e05bd818211c74eaabe701836218be964349a4c4ea716083ad6c7b89a0b1561a15728b6002ae0a36f0c9cb2d897906363a5dc15b491c0eb204aad6b504e14a9bd9b5897a8f6934c8f0f23f5005628c7556de05308f) (by decide +kernel),
   qi (638,59694970356187158) 32 (expandCertificate 32 25 30 0 0x43f93605d3101492bc00789cd2689e6339a4a8ad83a438619a37f5be87550442ad4763ee5e63b532d8080e81b2d05b05d0c173a90f011aa642c183222fa955993e792e82b007604a5197c001792b9c22eb889b832bcfa27628ae803f5f20de13f24b0350) (by decide +kernel),
   qi (641,49108292673259650) 32 (expandCertificate 32 25 30 0 0x184be208d40604cefca6ca8a2079e6e02a81f009f36060c7ab27a55785d017ed250728a011a1caacf92fec945c414e0e0a143d510c173b7c8ab67a4b4e378097597163436d7e6d78a6f6768401d2802efac2ae5ac39b4d511e935025c7700ec372a07dcd) (by decide +kernel),
   qi (644,40399122319566937) 32 (expandCertificate 32 25 30 0 0xc7adf4013f3f1293ab26844704ee5da042312813c60a0099e908a2c393bda1857652e61b56354c847887347520f59e65abbd052f5293064e810599a09be442ca29da80b6402c78b6445e8333423483f5ad4004b7011cdbd01d9c280ea189a26b20810cab) (by decide +kernel),
   qi (646,66468980913279986) 32 (expandCertificate 32 25 30 0 0xdca49565a98fdf0a40ba6d30def9d37a47b4d961886a1ea82437700b104140c53b00e509f3f20704508114d619225affb50ac3e29fc2238969cec5ffdde0b39a18f1bec15a2c70eddb0a1b1ccd583f288f8cee640136459c224baad2981d836ee031e5) (by decide +kernel),
   qi (649,54680958025542323) 32 (expandCertificate 32 25 30 0 0xcfe5f8a03b285ba9f85f70941d8dd4ad2d6fd94ed683f567606ca5c8866e743babb03406dc0a46b890dba1800dc949ea32d3b413a0f000e99ef74e04ab220ef0588c29a1c7bedd41cacd90d80028c0ee5977fc6ceed4910f7fe69693452a0c1149c454b) (by decide +kernel),
   qi (652,44983496504814637) 32 (expandCertificate 32 25 30 0 0x79cbab8546a000a3f980a59cc1242d992c0c907e4382d2c64f0b6af7036c9c070057403e985399c930129d8c7832c66f74851c4c0491bdb0546b00049ff010c54a46c8c17462312e3955153afcd587955e83ed36617802c1d39ea0bd30d46c49e20cc72d) (by decide +kernel),
   qi (655,37005843183169094) 32 (expandCertificate 32 25 30 0 0x528ac1938740c67a9be743a542fe4f48fad55c8505b61cf79532e427033177c17eaa6bbf69c60a312a10daa454669b17e9f81dbfb6153c07c27ea5c00b3d21bf94f11aba5e576ffe54fea500e7409d165f86436ae5baefd13b7ef9a56e6c47000c3f550f) (by decide +kernel),
   qi (657,60885993135314883) 32 (expandCertificate 32 26 30 0 0x350df141ee87d3da3790880b414dce04cf8f54d25d77608594fd835feb40226402b34cc1b7a9f5153dbd10e15350be4c6c0184ef0e9ba24194741033f26914963028ca72c55887220f549c231bc35a5370116cd6d03e982c854593159daa00198c7237321c02a790) (by decide +kernel),
   qi (660,50088092057846513) 32 (expandCertificate 32 25 30 0 0x21c15a021193878231e1a7493f127ab139463111b1600cf0c93314942c20d50b3f85657b915b19a2695b185c380abe2c46c734931d0159dbc24e6724161362417372e28b005db920969b2901e9c3a5723c46915925b6abe425a590dc261409bd3ccbb091) (by decide +kernel),
   qi (663,41205157981403634) 32 (expandCertificate 32 25 30 0 0x39ba0a27d21c16d476a2c26b924afd107dfb9769f8250036c1beff71b19c214601700559220657859782bcd2f44643633457e91fba2593b810990224582402ab330bc633482be036304a7184bad8a127590a7c891430a614d0e5916553c46070686a851) (by decide +kernel),
   qi (665,67795157472222142) 32 (expandCertificate 32 25 30 0 0x33276600cb234a4709c24d4781cdbe40d3f125f6089237780e52aa2284fb6e013e65090c6f016886e122264c3b65f02c61f43025db018b60a70957621837c55d5640172730b4cb0e0a02a50ea09a0bcd480602238009135580b5d8924e7d57032a223f88) (by decide +kernel),
   qi (668,55771942177211262) 32 (expandCertificate 32 25 30 0 0x143cb483f49e042e34098c53e0de0f0039e958309bfa2cb3a46eca7788edcacb5333c5bc13b36bd908950e762bf9fe0737b220b2fd0ec3c6071f4025817433b50650acb62488b7762e434d032c6790904788e2a4670ced62578c98a8bdb446d21c098315) (by decide +kernel),
   qi (671,45880998734941687) 32 (expandCertificate 32 24 30 0 0xacba133267c334850c58578a9ed3690aa3e2024d3923e11029b03633cc641b46062c1beed2874086901d0c41fd8a540b3a2df637e89f2e506c19ec912ea86938899d16a1ec716e9c3390c41535786f0d1077e4a977ab3d4bf46f578a80318638) (by decide +kernel),
   qi (674,37744176780271119) 32 (expandCertificate 32 25 30 0 0x60b4ec97ad81c020ac8a15be942d7cf8d502e43ac6f6246adf1d84c52013c20d37846694d6a160ff4884b375e3d58d0bf96c1451e22a24d083a2ebe3f7efc6f82c69748f1d04cfc42b3edc77a6b785ed3105b59073fab473687fea5e42a8de23f0179f8b) (by decide +kernel),
   qi (676,62100778976086432) 32 (expandCertificate 32 25 30 0 0x3dfee884834e4c03fa01b55ca19fc050bc5b7c1f32ae0b6c1a3bb78080179dc05f9310ab68e4074cb9216164419a044b6c8812d5568b935ddefa9701e128e79728b9cce6f4c64b261b7d7f12d91492503a443187c1a05985e285a6c90c9c71d52a3f3829) (by decide +kernel),
   qi (679,51087440214784797) 32 (expandCertificate 32 25 30 0 0x3c111301af72c0d24e84f1eef037641182e4a4025ff226ed65758200191c71c8bce1c127b1203afa9925c20b69e13c3d9c2c018039025ad05c6d516c75c2006df8aaa74a5db917fa5fed0700ed4e0a90a483a675437354a5b654eaff620481c5722e9930) (by decide +kernel),
   qi (682,42027275514599150) 32 (expandCertificate 32 25 30 0 0x90c9194752c437167428fad30e204487d0aa50beb30061e442a7c548f2281c27437451badb473d0611d23285ebbf8bb6f9b7637d18cc980c38f67062c3930912ef896ab65c5477c0607014b737e1dbf1cf6f218e2b247a25ffa0b7b80fc6a08740c0d15) (by decide +kernel),
   qi (684,69147793655508194) 32 (expandCertificate 32 26 30 0 0x195215831827702926714f1fcb03a13710ec20f0aec2644bec731d7ca44327914049906c2183931ad75309cf38b068a004132b293896e994f26ee06aaa28120b81246e8ec7e14850f5d7f2139dc602a50c018e2f90eab0b0970584062c0fcdb242018a3ed800f468) (by decide +kernel),
   qi (687,56884693438714615) 32 (expandCertificate 32 25 30 0 0x66a6ba80400682cc0267444ce7f509ccd0473409438407b2d62e1b3d0b6c5a53ce034238a7a1d551e0fd141436ccea56749b0aaa46a82bd0c2e876abfa23d1e8f1528677e4256d6480a83162c3e4830c940deab0e0218cb244a2c80a8c1848a1c81387ce) (by decide +kernel),
   qi (690,46796407760130724) 32 (expandCertificate 32 25 30 0 0x4013b212acd609b1048ea938b201f5b2309718941e5e81f8580a12bd6a594946615d82a5e124a734496a1c945292534a529d38de8103cfcd80e948418db0314fffea11df889c61b5ec29a25c54e782679188a78c6376d6d27be1c9be2ca07a297401694b) (by decide +kernel),
   qi (693,38497241469917408) 32 (expandCertificate 32 25 30 0 0x9a9a68b960f83e850601b95a0575dfad2c42cea0ba7a2c25683d09115f48f01346322bc2470cda378c7fe8848e93e11aeeb024793bcd57b10c93cc3d73a70b0135d155e2a88997413ca5720df35909c0948d9ffa0988e00aa061063bfe429124a06fd8e) (by decide +kernel),
   qi (695,63339801994621674) 32 (expandCertificate 32 26 30 0 0xbeb6744dac711077124e0505807b16701181756e6b364660d0e04ebc60fb158719e2054c981304c276d8eeeb04399b2e21e72ef0a868442da331280a8184550e602abe50665a4d156e70441e04500288400a6458238ccb4642690302d58c477fa533681a081cf76) (by decide +kernel),
   qi (698,52106727177489983) 32 (expandCertificate 32 25 30 0 0x8197b123a1a381f171813292a70f5ac0c73394b4f6b833f394090b96087182e1fa7ce46d8ab15819da1aff1e0899aa2786950eaf4ec24c11806befc158464130998246c3101b6806ca3c4f66ef830141c14937c9c104e4024a74b86adbc0156e9240ab84) (by decide +kernel),
   qi (701,42865795781614845) 32 (expandCertificate 32 26 30 0 0x2cd90d8066b124ccc0301b43a08438f2c0cbfc50df96e4c08f3c06ffd54c7198534eb430510caa36cb1d4238a340c332400a273c13c246c19654e11b2d685878b403367305936e1069504cd3237603894614c59951eb37b0220e18172c4f90db19b149a69c8ddf1d) (by decide +kernel),
   qi (703,70527417380567923) 32 (expandCertificate 32 25 30 0 0x3463b411787fa0d167caefa3b008bc439ac72c15e6f44f69870efa2d854cd1076151479875807b025016ffb03c34a40dbf931ae3b42369390c7396445cd54159b71024135ea55ed0351f4e4419aea2771c049e236944a8e28eb682496455e1dec418e3be) (by decide +kernel),
   qi (706,58019646103318522) 32 (expandCertificate 32 25 30 0 0x2327d193b1f4c00c55a4bb1812cb5912e511b49ea4b808139200572ba35e0a0ba2c6c114e210ea63aa2c1600734dea1b961402dbcb2400d7ca016ae5def0b1c94cc8710f3494f1cacba8500c04340fd512b54f2d8459932386f86cd9828141a880307bc6) (by decide +kernel),
   qi (709,47730080853376304) 32 (expandCertificate 32 25 30 0 0x423fc50fe0d341d3184431710d6886046b2ca04175f24d9bb555645f06d84bbab07a6573a162eba0d9ae76d9489b4e174ea44f17c737393f85221d211025a3b91d6198380cfa25b92edff60679d55f3a08cce61eea9523d082c0bdcfbb24f1aaba14829a) (by decide +kernel),
   qi (712,39265331164085408) 32 (expandCertificate 32 25 30 0 0x23bb4882588007f6d5e1b9b262145132abbc81aa94e698d31e06b8d43f87f60bd07d4b2094e0ab70dac34de4644a221b79fd198826092f67824bee6382c141265b181586d484e38230e3453301e682bbd50513245f87e26ad8930037cb109c2286bbfd76) (by decide +kernel),
   qi (714,64603545766515755) 32 (expandCertificate 32 25 30 0 0x2810d388d7240682f96519f0b228f7c969298a78b28a51c51d066fe3164035fc08ad4bb47e707afcd8674a58a546308a0180512f4da077d613b5c747ebfb6407f4b8f70dd13869fc898c4f026516c0a887d4ef1045abbb828310ea07f1907f4f0c8770cb) (by decide +kernel),
   qi (717,53146350761250613) 32 (expandCertificate 32 25 30 0 0xbde3d8c0a465525a044726080a29328f808a8b4593e107ca70660f8514fc159e607ca6048d10281e36746b56ddc64df20ac14e8932cc1a9d1eb0fe82fedba3bdf9bf1a1d441513496496d4abf27a6bc115faaa6972b53114858c3716014ec1f0c2f2f3a) (by decide +kernel),
   qi (720,43721046046699339) 32 (expandCertificate 32 26 30 0 0x1f5e69c055366014a28034c5978c7f199b46a2f171f91893159f181c989197f34492b8d869c53726141c0538b020227b2453837f015bb68524aa626ccc487985683981a681f1b021f34d18340c8104c7b640f05290f4baa42dbd7b0f0111c3a876a35635347511c2) (by decide +kernel),
   qi (722,71934567097740005) 32 (expandCertificate 32 27 30 0 0xdd024e060e36805060404ab22700491a80244dbe016b4d9b6a6ee254412802943b83ea66e03ecc480082580013f8341473cb838b42016d85cc267c8a01258f505d3c8705be3d0155cb706b7e4906f44930391e4616f66a80d03520b8279c073e3a879d7e4874e5d383871e4) (by decide +kernel),
   qi (725,59177243129226401) 32 (expandCertificate 32 25 30 0 0x27847b02a396f6f32ea572ba435a0690ff9d8c59a8d203ff7656cc3b0d63d80204f4a4a14ff33a479ba9c80838617988f1e71576fdfbdcc6879359c39167d025f7d04b3b858eb47e22bca71725ea884c8b806e97a7008ab5761df979912004e24a85c8bc) (by decide +kernel),
   qi (728,48682382415916354) 32 (expandCertificate 32 26 30 0 0x96981c12a2b40940ac8fb39e725f25ac006bb929f91b0276e61012e7a407f7340b8811800c4bd114b45819297b459dfd42f55ba01bfa1c3aafac09060f40fd46d7eb6078532d5d4a44e180c14c63694bfa74450228f72b4478c24076b15476888424537c43e791c) (by decide +kernel),
   qi (731,40048745638828875) 32 (expandCertificate 32 25 30 0 0x4883d2021a44001653cdcb7533b1cf02b91fa84351d6382be8213cc50d8788828a94275f85248efa38ed830874f69203297b14361a2a9b40c659d2a9fd6ef56cee882923c085ea6e0181a965b56cbe0243d41dd19724dc103cfe6a2dc1c4782de8450103) (by decide +kernel),
   qi (733,65892503515572838) 32 (expandCertificate 32 25 30 0 0x2134be0788df9143f9a7731cc14202414aa0f92a544efa34f81bedb9007103ca545fe4e2501281af89693aa025d2a24f2d071735ed8c9fc24267577d8f2bc6e0e25068f8a520312621766f310dd82917d1c43717621941866f034a47ec90bc364a2cdb6f) (by decide +kernel),
   qi (736,54206716718490769) 32 (expandCertificate 32 25 30 0 0x6a35f1e646310d63902c22d8c0bb28c876c4ec1e78e81d351928db67025fdd4aa8f52bec84749ee571a399254f303638e6581e28c0d415ee811f61276f86b22837c082321cb501da46df6e17d2551a99d8084b3fa38b81004bafbaa4ca101750742b65af) (by decide +kernel),
   qi (739,44593360103615753) 32 (expandCertificate 32 26 30 0 0x7a14c804acdc1c759f28e18bd05d419835524a29c5bf0001e42576b030421b7501529600ebe5207cebc01bb47c45fc2a0d0c22e1afd360548b9611c410044ec771056414a4dfff0a923c0db0fab5938680087d1f07f6280dcc26a0bff7341c6d9806689442963a0) (by decide +kernel),
   qi (742,36684896000211304) 32 (expandCertificate 32 25 30 0 0x30b7920e6782c46bc74182e08855633433350a9f6f44704da63e499d36f5e812b16145ce7d6852d50025199886a1bc09bc3408c947148e494bdc5d03b70493037af81a74282fc40c76552f1a622c01b55053873ff94757d9141f6120d9cd9c230c8642d0) (by decide +kernel),
   qi (744,60357936312460094) 32 (expandCertificate 32 26 30 0 0x1989d3520610c82263041569bb44927e807ce041165d4c22937c0d4cf1c7eb61d162e22851f924049cbd83d6c7a12533f00f44e83cb201418a99c0a8fe9c7a156b3668e60044a8249e5ea4c5212e4947484ea86261da7aa0617461306c1f456b05505f48713b5522) (by decide +kernel),
   qi (747,49653684119453480) 32 (expandCertificate 32 26 30 0 0x4bff3480238d90c625243c55ed8ed399c2014bb5e6d08c955ea60fd79101ac89628dd8485982e678de6957d29124d8c6f4074b370bb169c5d45fb0425a8048c9ca28e4c6474d5e72e0053837b42938aa37c4da71b0afcaec06098b30a079863382b2b6393c7f96d7) (by decide +kernel),
   qi (750,40847790651276778) 1 0x20dfd0f (by decide +kernel)]

def qt:ℕ := qj qw (0,0) 986

def qs:ℕ := ql qr qt

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
theorem highFullChecked:qk qr qt=true := by
  decide +kernel

theorem highFullCovered (n:ℕ) (hlo:qt ≤ n)
    (hhi:n < qs):qy n :=
  highChainCheck_sound qr qt highFullChecked n hlo hhi

end zp

namespace zj

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
theorem high_start_le_bridge_finish :
    zp.qt ≤ zg.finish := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
theorem high_finish_large:2^1617 ≤ zp.qs := by decide +kernel

end zj

private theorem middlePrimeSquare:∀ n:ℕ,2082 ≤ n → n < 2^1617 →
    ∃ p:ℕ,p.Prime ∧ n ≤ 5*p^2 ∧ p^2 ∣ n.centralBinom := by
  intro n hn hu
  by_cases hl:n ≤ 10^18
  · exact zi.low_range n hn hl
  by_cases hb:n < zg.finish
  · exact zg.covered zi.wH n (by omega) hb
  · exact zp.highFullCovered n
      (zj.high_start_le_bridge_finish.trans (by omega))
      (hu.trans_le zj.high_finish_large)

namespace OMA.R_mo_499750_R4

def H1:Prop := ∀ n:ℕ,2^1617 ≤ n →
  ∃ p:ℕ,p.Prime ∧ n < p^2 ∧ p^2 ∣ n.centralBinom

def H2:Prop := ∀ n:ℕ,2082 ≤ n → n < 2^1617 →
  ∃ p:ℕ,p.Prime ∧ n ≤ 5*p^2 ∧ p^2 ∣ n.centralBinom

theorem zU {n p:ℕ} (hp:p.Prime) (h3:2*n < p^3)
    (hd:p^2 ∣ n.centralBinom):p ≤ n % p+n/p % p := by
  have hv := (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mp hd
  have hn:n ≠ 0 := by
    rintro rfl
    have := Nat.le_of_dvd one_pos hd
    have := hp.two_le
    nlinarith
  have hlog:Nat.log p (n+n) < 3 :=
    Nat.log_lt_of_lt_pow (by omega) (by omega)
  change 2 ≤ ((2*n).choose n).factorization p at hv
  rw [two_mul,Nat.factorization_choose' hp hlog,
    show Finset.Ico 1 3 = {1,2} by decide] at hv
  have c1:p ≤ n % p+n % p := by
    by_contra h
    have hsub:Finset.filter (fun i => p^i ≤ n % p^i+n % p^i) {1,2} ⊆ {2} := by
      intro i hi
      simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hi ⊢
      rcases hi with ⟨rfl | rfl,hi⟩
      · simp only [pow_one] at hi
        exact absurd hi h
      · rfl
    have := Finset.card_le_card hsub
    simp at this
    omega
  have c2:p^2 ≤ n % p^2+n % p^2 := by
    by_contra h
    have hsub:Finset.filter (fun i => p^i ≤ n % p^i+n % p^i) {1,2} ⊆ {1} := by
      intro i hi
      simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hi ⊢
      rcases hi with ⟨rfl | rfl,hi⟩
      · rfl
      · exact absurd hi h
    have := Finset.card_le_card hsub
    simp at this
    omega
  have hm:n % p^2=n % p+p*(n/p % p) := by
    rw [pow_two]; exact Nat.mod_mul
  have ha:n % p < p := Nat.mod_lt _ hp.pos
  rw [hm] at c2
  by_contra hlt
  push Not at hlt
  have hb:n/p % p+1 ≤ p-n % p := by omega
  have key:p*(n/p % p+1) ≤ p*(p-n % p) := Nat.mul_le_mul_left p hb
  have e:p*(p-n % p)+p*(n % p)=p*p := by
    rw [← Nat.mul_add]; congr 1; omega
  nlinarith

theorem small_check :
    (List.range' 79 2003).all (fun k =>
      [3,5,7,11,13,17,19,23,29,31,37].any (fun p => decide (p ≤ k % p+k/p % p)))=true := by
  decide +kernel

theorem finite_part (k:ℕ) (h1:78 < k) (h2:k < 2082) :
    ∃ p:ℕ,p.Prime ∧ p ≠ 2 ∧ p ≤ k % p+k/p % p := by
  have hk:k ∈ List.range' 79 2003 := List.mem_range'_1.mpr ⟨by omega,by omega⟩
  have := List.all_eq_true.mp small_check k hk
  obtain ⟨p,hp,hc⟩ := List.any_eq_true.mp this
  refine ⟨p,?_,?_,of_decide_eq_true hc⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    omega

theorem main:type_of% @OMA.S_mo_499750.main := by
  intro k hk
  have h1:H1 := largePrimeSquare
  have h2:H2 := middlePrimeSquare
  by_cases hsmall:k < 2082
  · exact finite_part k hk hsmall
  by_cases hmid:k < 2^1617
  · obtain ⟨p,hp,hle,hd⟩ := h2 k (by omega) hmid
    have hk2:2082 ≤ k := by omega
    clear hmid hsmall h1 h2
    have hp21:21 ≤ p := by
      by_contra h
      have:p^2 ≤ 20^2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have h3:2*k < p^3 := by
      have:21*p^2 ≤ p*p^2 := Nat.mul_le_mul_right _ hp21
      calc 2*k ≤ 10*p^2 := by omega
        _ < 21*p^2 := by omega
        _ ≤ p*p^2 := this
        _=p^3 := by ring
    exact ⟨p,hp,by omega,zU hp h3 hd⟩
  · obtain ⟨p,hp,hlt,hd⟩ := h1 k (by omega)
    have hk4:4 < k := by
      have:2^3 ≤ 2^1617 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
      omega
    clear hmid hsmall h1 h2
    have hp3:3 ≤ p := by
      by_contra h
      have:p^2 ≤ 2^2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have h3:2*k < p^3 := by
      have:3*p^2 ≤ p*p^2 := Nat.mul_le_mul_right _ hp3
      calc 2*k < 2*p^2 := by omega
        _ ≤ 3*p^2 := by omega
        _ ≤ p*p^2 := this
        _=p^3 := by ring
    exact ⟨p,hp,by omega,zU hp h3 hd⟩

end OMA.R_mo_499750_R4

theorem OMA.rootSolution_mo_499750:type_of% @OMA.S_mo_499750.main := by
  exact OMA.R_mo_499750_R4.main

-- Step proof (proverF2s for @YevhenDiachenko0): the copied root theorem gives the conclusion for every k > 78.
theorem OMA.solution : OMA.R_mo_499750_R3_H2_R1.H1 := by
  intro k hk
  intros
  exact OMA.rootSolution_mo_499750 k hk
