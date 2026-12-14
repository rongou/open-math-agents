import OMAReductions.R_mo_140261_R1
import Mathlib

/-!
For heights four, five and six, rigorous dyadic intervals separate every remaining
tower from both neighboring integers. All endpoint roundings use natural numbers.
-/
namespace DyadicTowers
open OMA.S_mo_140261

private def D : ℕ := 2^128
private def C : ℕ := 2^256
private def S : ℕ := C*D
private theorem dpos : 0 < D := by decide
private theorem cpos : 0 < C := by decide
private theorem spos : 0 < S := by decide
private noncomputable def v (t a : ℕ) : ℝ := (a:ℝ)/(t:ℝ)
private def Box (t : ℕ) (b : ℕ × ℕ) (x : ℝ) : Prop :=
  v t b.1 ≤ x ∧ x ≤ v t b.2

private theorem round_bounds (x t : ℕ) (ht : 0 < t) :
    ((x/t : ℕ):ℝ) ≤ (x:ℝ)/t ∧ (x:ℝ)/t ≤ ((x/t+1 : ℕ):ℝ) := by
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  constructor
  · apply (le_div_iff₀ ht').2
    exact_mod_cast Nat.div_mul_le_self x t
  · apply (div_le_iff₀ ht').2
    have hu : x ≤ (x/t+1)*t := by
      simpa only [Nat.mul_comm t] using (Nat.lt_mul_div_succ x ht).le
    exact_mod_cast hu

private def pmul (p q : ℕ × ℕ) : ℕ × ℕ :=
  (p.1*q.1/S, p.2*q.2/S+1)

private theorem round_mul (a b : ℕ) :
    v S (a*b/S) ≤ v S a * v S b ∧ v S a * v S b ≤ v S (a*b/S+1) := by
  have hs : 0 ≤ (S:ℝ) := by positivity
  have eq : v S a * v S b = (((a*b:ℕ):ℝ)/(S:ℝ))/(S:ℝ) := by
    unfold v
    push_cast
    ring
  rw [eq]
  exact ⟨div_le_div_of_nonneg_right (round_bounds (a*b) S spos).1 hs,
         div_le_div_of_nonneg_right (round_bounds (a*b) S spos).2 hs⟩

private theorem pmul_sound {p q : ℕ × ℕ} {x y : ℝ}
    (hp : Box S p x) (hq : Box S q y) : Box S (pmul p q) (x*y) := by
  have xp : 0 ≤ v S p.1 := by unfold v; positivity
  have yp : 0 ≤ v S q.1 := by unfold v; positivity
  have xu : 0 ≤ v S p.2 := (xp.trans hp.1).trans hp.2
  exact ⟨(round_mul p.1 q.1).1.trans (mul_le_mul hp.1 hq.1 yp (xp.trans hp.1)),
    (mul_le_mul hp.2 hq.2 (yp.trans hq.1) xu).trans (round_mul p.2 q.2).2⟩

private def ipow (p : ℕ × ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (S,S)
  | k+1, e =>
    let t := ipow p k (e/2)
    let w := pmul t t
    if e%2=0 then w else pmul w p

private theorem ipow_sound {p : ℕ × ℕ} {x : ℝ} (h : Box S p x)
    (k e : ℕ) (he : e < 2^k) : Box S (ipow p k e) (x^e) := by
  induction k generalizing e with
  | zero =>
    have : e=0 := by simpa using he
    subst e
    have hs : (S:ℝ) ≠ 0 := by exact_mod_cast spos.ne'
    simp [Box,v,ipow,hs]
  | succ k ih =>
    rw [pow_succ] at he
    have hr := ih (e/2) (by omega)
    have hsq := pmul_sound hr hr
    by_cases hz : e%2=0
    · simp only [ipow, if_pos hz]
      have hpow : x^(e/2)*x^(e/2)=x^e := by rw [←pow_add]; congr 1; omega
      exact hpow ▸ hsq
    · simp only [ipow, if_neg hz]
      have hpow : (x^(e/2)*x^(e/2))*x=x^e := by
        rw [←pow_add, ←pow_succ]; congr 1; omega
      exact hpow ▸ pmul_sound hsq h

private def powb (p : ℕ × ℕ) (e : ℕ) := ipow p (e.log2+1) e

private theorem powb_sound {p : ℕ × ℕ} {x : ℝ} (h : Box S p x) (e : ℕ) :
    Box S (powb p e) (x^e) := ipow_sound h _ _ Nat.lt_log2_self

private def L : ℕ := 39402006196394479212279040100143613805160000230651437976810527308452031842031283023870241393576865742394294998776241
private def U : ℕ := 39402006196394479212279040100143613805160000230651437976810527308452031842031283023870241393576865742394294998776274
private noncomputable def beta : ℝ := (2:ℝ)^((D:ℝ)⁻¹)

private theorem base_sound : Box S (L,U) beta := by
  have hs : 0 < (S:ℝ) := by exact_mod_cast spos
  have hd : D ≠ 0 := dpos.ne'
  have idn : beta^D=2 := Real.rpow_inv_natCast_pow (by norm_num) hd
  have hlo : (powb (L,L) D).2 ≤ 2*S := by decide +kernel
  have hhi : 2*S ≤ (powb (U,U) D).1 := by decide +kernel
  have lo : (v S L)^D ≤ 2 := by
    apply (powb_sound (p:=(L,L)) (x:=v S L) ⟨le_rfl,le_rfl⟩ D).2.trans
    exact (div_le_iff₀ hs).2 (by exact_mod_cast hlo)
  have hi : 2 ≤ (v S U)^D := by
    apply le_trans _ (powb_sound (p:=(U,U)) (x:=v S U) ⟨le_rfl,le_rfl⟩ D).1
    exact (le_div_iff₀ hs).2 (by exact_mod_cast hhi)
  constructor
  · apply le_of_pow_le_pow_left₀ hd (by unfold beta; positivity)
    simpa only [idn] using lo
  · have hu : 0 ≤ v S U := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    apply le_of_pow_le_pow_left₀ (a:=beta) (b:=v S U) hd hu
    simpa only [idn] using hi

private theorem compress (a : ℕ) :
    v D (a/C) ≤ v S a ∧ v S a ≤ v D (a/C+1) := by
  have hd : 0 ≤ (D:ℝ) := by positivity
  have e : v S a = ((a:ℝ)/(C:ℝ))/(D:ℝ) := by simp [v,S,div_div]
  rw [e]
  exact ⟨div_le_div_of_nonneg_right (round_bounds a C cpos).1 hd,
    div_le_div_of_nonneg_right (round_bounds a C cpos).2 hd⟩

private def nextB (p : ℕ × ℕ) : ℕ × ℕ :=
  ((powb (L,U) p.1).1 / C, (powb (L,U) p.2).2 / C+1)

private theorem next_sound {p : ℕ × ℕ} {x : ℝ} (h : Box D p x) :
    Box D (nextB p) ((2:ℝ)^x) := by
  have e (b : ℕ) : (2:ℝ)^(v D b)=beta^b := by
    have eq : v D b = (D:ℝ)⁻¹ * (b:ℝ) := by simp [v, div_eq_mul_inv, mul_comm]
    rw [eq, Real.rpow_mul_natCast (by norm_num)] <;> rfl
  have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) h.1
  have h2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) h.2
  rw [e] at h1 h2
  exact ⟨(compress _).1.trans ((powb_sound base_sound p.1).1.trans h1),
    (h2.trans (powb_sound base_sound p.2).2).trans (compress _).2⟩

private def tower (b : ℕ) : ℕ → ℕ × ℕ
  | 0 => (D / 2^b, D / 2^b + 1)
  | n+1 => nextB (tower b n)

private theorem tower_sound (b n : ℕ) : Box D (tower b n) (f (n+1) (-(b:ℝ))) := by
  induction n with
  | zero =>
    have hd : (D:ℝ) ≠ 0 := by exact_mod_cast dpos.ne'
    have h := round_bounds D (2^b) (by positivity)
    have e : f 1 (-(b:ℝ)) = ((D:ℝ)/((2^b:ℕ):ℝ))/(D:ℝ) := by
      simp only [f,Real.rpow_neg (by norm_num : (0:ℝ)≤2),Real.rpow_natCast,
        Nat.cast_pow, Nat.cast_ofNat]
      field_simp [hd]
    rw [e]
    exact ⟨div_le_div_of_nonneg_right h.1 (by positivity),
      div_le_div_of_nonneg_right h.2 (by positivity)⟩
  | succ n ih => exact next_sound ih

private def check (n b m : ℕ) : Bool :=
  let t := tower b n
  decide (m*D < t.1 ∧ t.2 < (m+1)*D)

private theorem cell (n b m : ℕ) (h : check n b m = true) :
    ¬ ∃ z : ℤ, f (n+1) (-(b:ℝ)) = (z:ℝ) := by
  have hh : m*D < (tower b n).1 ∧ (tower b n).2 < (m+1)*D := of_decide_eq_true h
  have hd : 0 < (D:ℝ) := by exact_mod_cast dpos
  have h1 : (m:ℝ) < v D (tower b n).1 :=
    (lt_div_iff₀ hd).2 (by exact_mod_cast hh.1)
  have h2 : v D (tower b n).2 < (m:ℝ)+1 :=
    (div_lt_iff₀ hd).2 (by exact_mod_cast hh.2)
  rintro ⟨z,hz⟩
  have lower := h1.trans_le (tower_sound b n).1
  have upper := (tower_sound b n).2.trans_lt h2
  rw [hz] at lower upper
  have hzl : (m:ℤ) < z := by exact_mod_cast lower
  have hzu : z < (m:ℤ)+1 := by exact_mod_cast upper
  omega

end DyadicTowers


open DyadicTowers OMA.S_mo_140261 in
theorem OMA.solution : OMA.R_mo_140261_R1.H1 := by
  intro n a h3 h5 ha hs
  interval_cases n
  · have hl : (-3:ℤ) < a := by
      have hh : (-3:ℝ) < (a:ℝ) := by
        norm_num [Finset.sum_range_succ, f, Real.rpow_ofNat] at hs
        linarith
      exact_mod_cast hh
    interval_cases a
    · simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,Nat.cast_ofNat,Nat.cast_one] using cell 3 2 4 (by decide +kernel)
    · simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,Nat.cast_ofNat,Nat.cast_one] using cell 3 1 6 (by decide +kernel)
  · have hl : (-7:ℤ) < a := by
      have hh : (-7:ℝ) < (a:ℝ) := by
        norm_num [Finset.sum_range_succ, f, Real.rpow_ofNat] at hs
        linarith
      exact_mod_cast hh
    interval_cases a
    · simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,Nat.cast_ofNat,Nat.cast_one] using cell 4 6 16 (by decide +kernel)
    · simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,Nat.cast_ofNat,Nat.cast_one] using cell 4 5 16 (by decide +kernel)
    · simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,Nat.cast_ofNat,Nat.cast_one] using cell 4 4 18 (by decide +kernel)
    · simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,Nat.cast_ofNat,Nat.cast_one] using cell 4 3 20 (by decide +kernel)
    · simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,Nat.cast_ofNat,Nat.cast_one] using cell 4 2 28 (by decide +kernel)
    · simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,Nat.cast_ofNat,Nat.cast_one] using cell 4 1 81 (by decide +kernel)
  · have hl : (-23:ℤ) < a := by
      have hh : (-23:ℝ) < (a:ℝ) := by
        norm_num [Finset.sum_range_succ, f, Real.rpow_ofNat] at hs
        linarith
      exact_mod_cast hh
    interval_cases a
    · simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,Nat.cast_ofNat,Nat.cast_one] using cell 5 22 65536 (by decide +kernel)
    · simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,Nat.cast_ofNat,Nat.cast_one] using cell 5 21 65536 (by decide +kernel)
    · simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,Nat.cast_ofNat,Nat.cast_one] using cell 5 20 65537 (by decide +kernel)
    · simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,Nat.cast_ofNat,Nat.cast_one] using cell 5 19 65538 (by decide +kernel)
    · simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,Nat.cast_ofNat,Nat.cast_one] using cell 5 18 65541 (by decide +kernel)
    · simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,Nat.cast_ofNat,Nat.cast_one] using cell 5 17 65546 (by decide +kernel)
    · simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,Nat.cast_ofNat,Nat.cast_one] using cell 5 16 65556 (by decide +kernel)
    · simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,Nat.cast_ofNat,Nat.cast_one] using cell 5 15 65576 (by decide +kernel)
    · simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,Nat.cast_ofNat,Nat.cast_one] using cell 5 14 65617 (by decide +kernel)
    · simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,Nat.cast_ofNat,Nat.cast_one] using cell 5 13 65700 (by decide +kernel)
    · simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,Nat.cast_ofNat,Nat.cast_one] using cell 5 12 65864 (by decide +kernel)
    · simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,Nat.cast_ofNat,Nat.cast_one] using cell 5 11 66195 (by decide +kernel)
    · simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,Nat.cast_ofNat,Nat.cast_one] using cell 5 10 66862 (by decide +kernel)
    · simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,Nat.cast_ofNat,Nat.cast_one] using cell 5 9 68220 (by decide +kernel)
    · simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,Nat.cast_ofNat,Nat.cast_one] using cell 5 8 71035 (by decide +kernel)
    · simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,Nat.cast_ofNat,Nat.cast_one] using cell 5 7 77087 (by decide +kernel)
    · simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,Nat.cast_ofNat,Nat.cast_one] using cell 5 6 91109 (by decide +kernel)
    · simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,Nat.cast_ofNat,Nat.cast_one] using cell 5 5 129211 (by decide +kernel)
    · simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,Nat.cast_ofNat,Nat.cast_one] using cell 5 4 277752 (by decide +kernel)
    · simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,Nat.cast_ofNat,Nat.cast_one] using cell 5 3 1773845 (by decide +kernel)
    · simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,Nat.cast_ofNat,Nat.cast_one] using cell 5 2 534785473 (by decide +kernel)
    · simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,Nat.cast_ofNat,Nat.cast_one] using cell 5 1 2723630486928070916267999 (by decide +kernel)
