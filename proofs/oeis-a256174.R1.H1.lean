import OMAReductions.R_oeis_a256174_R1
import Mathlib
namespace Boomerang
open OMA.S_oeis_a256174
/-- Adding on the reciprocal side sends a positive value x to x/(1+t*x). -/
private def damp (t x : ℚ) := x / (1 + t * x)
private lemma damp_mono {t x y : ℚ} (ht : 0 < t) (hx : 0 ≤ x) (hxy : x ≤ y) :
    damp t x ≤ damp t y := by
  unfold damp
  apply (div_le_div_iff₀ (by positivity) (by have : 0 ≤ y := le_trans hx hxy; positivity)).2
  nlinarith
private lemma damp_shift {t h d : ℚ} (ht : 0 < t) (hh : 0 ≤ h) (hd : 0 ≤ d) :
    damp t (h + d) ≤ damp t h + d := by
  have h1 : 0 < 1 + t*h := by positivity
  have h2 : 0 < 1 + t*(h+d) := by positivity
  have hu : 1 ≤ (1+t*h)*(1+t*(h+d)) := by
    apply one_le_mul_of_one_le_of_one_le <;> nlinarith [mul_nonneg ht.le hh, mul_nonneg ht.le hd]
  calc
    _ = damp t h + d / ((1+t*h)*(1+t*(h+d))) := by unfold damp; field_simp; ring
    _ ≤ _ := by linarith [div_le_self hd hu]
/-- Count additions on both sides, exchanging sides at a reciprocal. -/
def counts : List Bool → ℕ → ℕ → ℕ × ℕ
  | [], u, l => (u,l)
  | true :: w, u, l => counts w (u+1) l
  | false :: w, u, l => counts w l u
private def bound (t : ℚ) (u l : ℕ) : ℚ := 1 / (1 + (l : ℚ)*t) + u*t
private lemma bound_add {t x : ℚ} {u l : ℕ} (ht : 0 < t) (hx : 0 < x)
    (h : x⁻¹ ≤ bound t l u) : (x+t)⁻¹ ≤ bound t l (u+1) := by
  have he : (x+t)⁻¹ = damp t x⁻¹ := by
    unfold damp
    field_simp
  have hu : 0 < 1 + (u : ℚ)*t := by positivity
  have hs : damp t (1/(1+(u:ℚ)*t)) = 1/(1+((u:ℚ)+1)*t) := by
    unfold damp
    field_simp
    <;> ring
  rw [he]
  calc
    _ ≤ damp t (bound t l u) := damp_mono ht (by positivity) h
    _ ≤ damp t (1/(1+(u:ℚ)*t)) + l*t := damp_shift ht (by positivity) (by positivity)
    _ = _ := by rw [hs]; simp [bound]
private lemma evolve (w : List Bool) {t x : ℚ} (u l : ℕ) (ht : 0 < t) (hx : 0 < x)
    (h : x ≤ bound t u l) (hi : x⁻¹ ≤ bound t l u) :
    let y := w.foldl (fun x op => if op then x+t else x⁻¹) x
    let c := counts w u l
    y ≤ bound t c.1 c.2 ∧ y⁻¹ ≤ bound t c.2 c.1 := by
  induction w generalizing x u l with
  | nil => exact ⟨h,hi⟩
  | cons op w ih =>
    cases op
    · simpa [counts] using ih l u (inv_pos.mpr hx) hi (by simpa using h)
    · apply ih (u+1) l (add_pos hx ht)
      · unfold bound at *
        push_cast
        linarith
      · exact bound_add ht hx hi
lemma return_inequalities {n : ℕ} (hn : 0 < n) (w : List Bool) (hw : run n w = 1) :
    let c := counts w 0 0
    n*c.1 ≤ n*c.2 + c.1*c.2 ∧ n*c.2 ≤ n*c.1 + c.1*c.2 := by
  have ht : 0 < 1/(n:ℚ) := by positivity
  have hh := evolve w 0 0 ht (x := 1) zero_lt_one (by simp [bound]) (by simp [bound])
  change run n w ≤ _ ∧ (run n w)⁻¹ ≤ _ at hh
  rw [hw, inv_one] at hh
  set c := counts w 0 0
  have aux (u l : ℕ) (h : (1:ℚ) ≤ bound (1/(n:ℚ)) u l) : n*l ≤ n*u+u*l := by
    unfold bound at h
    have hn' : 0 < (n:ℚ) := by positivity
    have hd : 0 < 1+(l:ℚ)*(1/n) := by positivity
    field_simp at h
    exact_mod_cast (show (n:ℚ)*l ≤ n*u+u*l by nlinarith)
  exact ⟨by simpa [Nat.mul_comm c.2 c.1] using aux _ _ hh.2, aux _ _ hh.1⟩
lemma counts_length (w : List Bool) (u l : ℕ) :
    (counts w u l).1 + (counts w u l).2 ≤ w.count true + u+l := by
  induction w generalizing u l with
  | nil => simp [counts]
  | cons op w ih =>
    cases op <;> simp [counts,List.count_cons] <;> first | omega | (specialize ih l u; omega) | (specialize ih (u+1) l; omega)
lemma balanced {b : ℕ} (hb : 0 < b) {w : List Bool} (hw : run (b*(b+1)) w = 1)
    (hcount : w.count true ≤ 2*b) : (counts w 0 0).1 = (counts w 0 0).2 := by
  obtain ⟨h1,h2⟩ := return_inequalities (by positivity : 0 < b*(b+1)) w hw
  have h := counts_length w 0 0
  set u := (counts w 0 0).1
  set l := (counts w 0 0).2
  have hc : u+l ≤ 2*b := by omega
  have hp : u*l ≤ b*b := by
    have hsq := Nat.mul_self_le_mul_self hc
    nlinarith [sq_nonneg ((u : ℤ)-(l : ℤ)), (by exact_mod_cast hsq : (((u:ℤ)+l)*((u:ℤ)+l)) ≤ (2*(b:ℤ))*(2*(b:ℤ)))]
  rcases lt_trichotomy u l with hlt|he|hlt
  · have hh := Nat.mul_le_mul_left (b*(b+1)) (show u+1 ≤ l by omega)
    nlinarith
  · exact he
  · have hh := Nat.mul_le_mul_left (b*(b+1)) (show l+1 ≤ u by omega)
    nlinarith
end Boomerang
namespace Boomerang
open OMA.S_oeis_a256174
def adds (i : ℕ) := List.replicate i true
private lemma perform_adds (t x : ℚ) (i : ℕ) :
    (adds i).foldl (fun z (op : Bool) => if op then z+t else z⁻¹) x = x + (i:ℚ)*t := by
  induction i generalizing x with
  | zero => simp [adds]
  | succ i ih =>
    simp only [adds,List.replicate_succ,List.foldl_cons,if_true]
    change (adds i).foldl _ (x+t) = _
    rw [ih]; push_cast; ring
private lemma counts_app (v w : List Bool) (u l : ℕ) :
    counts (v++w) u l = counts w (counts v u l).1 (counts v u l).2 := by
  induction v generalizing u l with
  | nil => rfl
  | cons c v ih => cases c <;> simp [counts,ih]
private lemma counts_adds (u l i : ℕ) : counts (adds i) u l = (u+i,l) := by
  induction i generalizing u l with
  | zero => simp [adds,counts]
  | succ i ih =>
    change counts (true :: adds i) u l = _
    rw [counts,ih]; congr 1 <;> omega
def twoFlips (i j k : ℕ) := adds i ++ [false] ++ adds j ++ [false] ++ adds k
theorem no_short_two_flips {b i j k : ℕ} (hb : 0 < b) (hi : 0 < i)
    (hshort : i+j+k+2 < 2*(b+1)) : run (b*(b+1)) (twoFlips i j k) ≠ 1 := by
  intro hw
  have hc : (twoFlips i j k).count true ≤ 2*b := by simp [twoFlips,adds] <;> omega
  have hbal := balanced hb hw hc
  simp [twoFlips,counts_app,counts_adds,counts] at hbal
  set n := b*(b+1)
  have hn : 0 < n := by dsimp [n]; positivity
  have hr : 0 < (n : ℚ) := by positivity
  change run n (twoFlips i j k) = 1 at hw
  simp only [run,twoFlips,List.foldl_append,perform_adds,List.foldl_cons,List.foldl_nil,
    Bool.false_eq_true,if_false] at hw
  have ha : 0 < (n:ℚ)+i := by positivity
  have hden : 0 < (n:ℚ)^2+j*(n+i) := by positivity
  have expr : (((1+(i:ℚ)*(1/n))⁻¹+(j:ℚ)*(1/n))⁻¹) =
      (n:ℚ)*(n+i)/(n^2+j*(n+i)) := by field_simp <;> ring
  rw [expr] at hw
  have he : (n:ℚ)*(n+i)*n + k*(n^2+j*(n+i)) = n*(n^2+j*(n+i)) := by
    field_simp at hw
    linarith only [hw]
  have hj : (j:ℚ) = i+k := by exact_mod_cast hbal.symm
  have hfac : (j:ℚ)*((n:ℚ)*i - n*k - i*k)=0 := by
    linear_combination -he - (n:ℚ)^2*hj
  have hj0 : 0 < j := by omega
  have hrel := (mul_eq_zero.mp hfac).resolve_left (by positivity)
  have hnat : n*i = n*k+i*k := by exact_mod_cast (show (n:ℚ)*i = n*k+i*k by linarith)
  have hik : k < i := by
    by_contra! hki
    have hh := Nat.mul_le_mul_left n hki
    have hk : 0 < k := by omega
    nlinarith
  have hprod : i*k < n := by
    have hsum : i+k ≤ b := by omega
    have hi' : i ≤ b := by omega
    have hk' : k ≤ b := by omega
    have hh := Nat.mul_le_mul hi' hk'
    dsimp [n]
    nlinarith
  have hlarge := Nat.mul_le_mul_left n (show k+1 ≤ i by omega)
  nlinarith
end Boomerang
namespace Boomerang
open OMA.S_oeis_a256174
/-- The current value multiplied by n is p-adically close to the run length k. -/
private def residue (n p k : ℕ) (x : ℚ) :=
  padicNorm p ((n:ℚ)*x-k) ≤ padicNorm p n
private lemma gap {n p e k : ℕ} [Fact p.Prime] (hpn : p^e ∣ n)
    (hk : 0 < k) (hkp : k < p^e) : padicNorm p n < padicNorm p k := by
  have hd : ((p^e : ℕ):ℤ) ∣ (n:ℤ) := by exact_mod_cast hpn
  have hn := (padicNorm.dvd_iff_norm_le (p:=p) (n:=e) (z:=(n:ℤ))).mp hd
  have hk' : ¬ ((p^e : ℕ):ℤ) ∣ (k:ℤ) := by exact_mod_cast (show ¬p^e ∣ k from fun d => (Nat.le_of_dvd hk d).not_gt hkp)
  have hl := lt_of_not_ge (mt (padicNorm.dvd_iff_norm_le (p:=p) (n:=e) (z:=(k:ℤ))).mpr hk')
  exact_mod_cast hn.trans_lt hl
private lemma residue_large {n p k : ℕ} [Fact p.Prime] {x : ℚ}
    (hgap : padicNorm p n < padicNorm p k) (hm : residue n p k x) :
    padicNorm p n < padicNorm p ((n:ℚ)*x) := by
  have he : (n:ℚ)*x = ((n:ℚ)*x-k)+k := by ring
  nth_rw 1 [he]
  rw [padicNorm.add_eq_max_of_ne (lt_of_le_of_lt hm hgap).ne]
  exact lt_of_lt_of_le hgap (le_max_right _ _)
private lemma residue_add {n p k : ℕ} (hn : 0 < n) {x : ℚ} (hm : residue n p k x) :
    residue n p (k+1) (x+1/n) := by
  unfold residue at *
  have he : (n:ℚ)*(x+1/n) - (k+1:ℕ) = n*x-k := by push_cast; field_simp; ring
  rwa [he]
private lemma residue_switch {n p k : ℕ} [Fact p.Prime] (hn : 0 < n)
    (hgap : padicNorm p n < padicNorm p k) {x : ℚ} (hm : residue n p k x⁻¹) :
    residue n p 1 (x+1/n) := by
  have hx := residue_large hgap hm
  have hn0 : (n:ℚ) ≠ 0 := by positivity
  have ha := padicNorm.nonneg (p:=p) (n:ℚ)
  have hd : 0 < padicNorm p ((n:ℚ)*x⁻¹) := ha.trans_lt hx
  have hx0 : x ≠ 0 := by rintro rfl; simp at hd
  have he : (n:ℚ)*(x+1/n)-1 = (n*n:ℚ)/(n*x⁻¹) := by field_simp; ring
  unfold residue; simp only [Nat.cast_one,he,padicNorm.div,padicNorm.mul (n:ℚ) (n:ℚ)]
  exact (div_le_iff₀ hd).2 (mul_le_mul_of_nonneg_left hx.le ha)
private lemma max_counts (w : List Bool) (u l : ℕ) :
    max u l ≤ max (counts w u l).1 (counts w u l).2 := by
  induction w generalizing u l with
  | nil => exact le_rfl
  | cons op w ih =>
    cases op
    · simpa [counts,max_comm] using ih l u
    · exact le_trans (max_le_max (Nat.le_succ u) le_rfl) (ih (u+1) l)
private def cert (n p u l : ℕ) (x : ℚ) :=
  (∃ k, 0 < k ∧ k ≤ u ∧ residue n p k x) ∨
  (∃ k, 0 < k ∧ k ≤ l ∧ residue n p k x⁻¹)
private lemma keep_cert (n p e : ℕ) [Fact p.Prime] (hn : 0 < n) (hpn : p^e ∣ n)
    (w : List Bool) (u l : ℕ) (x : ℚ) (h : cert n p u l x)
    (hmax : max (counts w u l).1 (counts w u l).2 < p^e) :
    let c := counts w u l
    cert n p c.1 c.2 (w.foldl (fun z (op : Bool) => if op then z+1/n else z⁻¹) x) := by
  induction w generalizing u l x with
  | nil => exact h
  | cons op w ih =>
    cases op
    · apply ih l u x⁻¹ _ hmax
      rcases h with h|h
      · right; simpa using h
      · exact Or.inl h
    · apply ih (u+1) l (x+1/n) _ hmax
      left
      rcases h with ⟨k,hk,hku,hm⟩|⟨k,hk,hkl,hm⟩
      · exact ⟨k+1, by omega, by omega, residue_add hn hm⟩
      · have hlt := lt_of_le_of_lt (max_counts w (u+1) l) hmax
        have hk' : k < p^e := lt_of_le_of_lt (le_trans hkl (le_max_right _ _)) hlt
        exact ⟨1,by omega,by omega,residue_switch hn (gap hpn hk hk') hm⟩
theorem prime_power_obstruction {n p e : ℕ} (hn : 0 < n) (hp : p.Prime) (hpn : p^e ∣ n)
    (w : List Bool) (hw : run n (true::w) = 1) :
    p^e ≤ max (counts (true::w) 0 0).1 (counts (true::w) 0 0).2 := by
  letI : Fact p.Prime := ⟨hp⟩
  by_contra! hmax
  have h0 : residue n p 0 1 := by simp [residue]
  have hc : cert n p 1 0 (1+1/(n:ℚ)) := Or.inl ⟨1,by decide,by decide,residue_add hn h0⟩
  have hh := keep_cert n p e hn hpn w 1 0 _ hc hmax
  change w.foldl (fun (z : ℚ) (op : Bool) => if op then z+1/n else z⁻¹) (1+1/(n:ℚ)) = 1 at hw
  dsimp only at hh
  rw [hw] at hh
  rcases hh with ⟨k,hk,hku,hm⟩|⟨k,hk,hkl,hm⟩
  · have hl := residue_large (gap hpn hk (lt_of_le_of_lt (le_trans hku (le_max_left _ _)) hmax)) hm
    simpa using hl
  · simp only [inv_one] at hm
    have hl := residue_large (gap hpn hk (lt_of_le_of_lt (le_trans hkl (le_max_right _ _)) hmax)) hm
    simpa using hl
end Boomerang
namespace Boomerang
open OMA.S_oeis_a256174
private theorem counts_total (w : List Bool) : w.count true + w.count false = w.length := by
  induction w with
  | nil => rfl
  | cons op w ih => cases op <;> simp [List.count_cons] <;> omega
private theorem no_flips (w : List Bool) (hw : w.count false = 0) : w = adds w.length := by
  induction w with
  | nil => rfl
  | cons op w ih =>
    cases op with
    | false => simp at hw
    | true =>
      have hz : w.count false = 0 := by simpa using hw
      exact congrArg (List.cons true) (ih hz)
private lemma one_flip (w : List Bool) (hw : w.count false = 1) :
    ∃ i j, w = adds i ++ [false] ++ adds j := by
  induction w with
  | nil => simp at hw
  | cons op w ih =>
    cases op
    · have hz : w.count false = 0 := by simpa using hw
      exact ⟨0,w.length, by simpa [adds] using congrArg (List.cons false) (no_flips w hz)⟩
    · obtain ⟨i,j,rfl⟩ := ih (by simpa using hw)
      exact ⟨i+1,j,by simp [adds,List.replicate_succ]⟩
private theorem two_or_more {b : ℕ} (hb : 0 < b) (w : List Bool) (head : w.head? = some true)
    (hw : run (b*(b+1)) w = 1) (hs : w.length < 2*(b+1)) :
    2 ≤ w.count false := by
  set n := b*(b+1)
  have hn : 0 < (n:ℚ) := by dsimp [n]; positivity
  have ht := counts_total w
  by_contra! hf
  by_cases hz : w.count false = 0
  · have he := no_flips w hz
    have hl : 0 < w.length := by cases w with | nil => simp at head | cons => simp
    change run n w = 1 at hw
    conv at hw => lhs; rw [he]
    simp only [run,perform_adds] at hw
    have hp : 0 < (w.length:ℚ)*(1/n) := by positivity
    linarith
  · obtain ⟨i,j,he⟩ := one_flip w (by omega)
    have hbal := balanced hb hw (by omega)
    rw [he] at hbal head hw
    simp [counts_app,counts_adds,counts] at hbal
    have hi : 0 < i := by cases i <;> simp_all [adds]
    have hi' : (0:ℚ) < i := by positivity
    change run n (adds i ++ [false] ++ adds j) = 1 at hw
    simp only [run,List.foldl_append,perform_adds,List.foldl_cons,List.foldl_nil,
      Bool.false_eq_true,if_false] at hw
    subst j
    field_simp at hw
    nlinarith [sq_pos_of_pos hi']
end Boomerang
namespace Boomerang
open OMA.S_oeis_a256174
private theorem two_flip_word (w : List Bool) (hw : w.count false = 2) :
    ∃ i j k, w = twoFlips i j k := by
  induction w with
  | nil => simp at hw
  | cons op w ih =>
    cases op
    · have ho : w.count false = 1 := by simpa using hw
      obtain ⟨j,k,rfl⟩ := one_flip w ho
      exact ⟨0,j,k,by simp [twoFlips,adds]⟩
    · obtain ⟨i,j,k,rfl⟩ := ih (by simpa using hw)
      exact ⟨i+1,j,k,by simp [twoFlips,adds,List.replicate_succ]⟩
theorem count_fold (w : List Bool) (u l : ℕ) :
    counts w u l = w.foldl (fun (s : ℕ × ℕ) (op : Bool) =>
      if op then (s.1+1,s.2) else (s.2,s.1)) (u,l) := by
  induction w generalizing u l with
  | nil => rfl
  | cons op w ih => cases op <;> simp [counts,ih]
theorem short_structure {b : ℕ} (hb : 0 < b) (w : List Bool)
    (head : w.head? = some true) (hs : w.length < 2*(b+1)) (hw : run (b*(b+1)) w = 1) :
    (counts w 0 0).1 = (counts w 0 0).2 ∧ 3 ≤ w.count false ∧
    ∀ p e : ℕ, p.Prime → p^e ∣ b*(b+1) → p^e < b := by
  have hf := two_or_more hb w head hw hs
  have ht := counts_total w
  have hc : w.count true < 2*b := by omega
  have hbal := balanced hb hw hc.le
  refine ⟨hbal,?_,?_⟩
  · by_contra! h
    obtain ⟨i,j,k,rfl⟩ := two_flip_word w (by omega)
    have hi : 0 < i := by cases i <;> simp_all [twoFlips,adds]
    exact no_short_two_flips hb hi (by simp [twoFlips,adds] at hs; omega) hw
  · intro p e hp hd
    have hsum := counts_length w 0 0
    cases w with
    | nil => simp at head
    | cons op w =>
      cases op with
      | false => simp at head
      | true =>
        have hmax := prime_power_obstruction (by positivity) hp hd w hw
        omega
end Boomerang
theorem OMA.solution : OMA.R_oeis_a256174_R1.H1 := by
  intro b hb w head hs hw
  simpa only [Boomerang.count_fold] using Boomerang.short_structure hb w head hs hw