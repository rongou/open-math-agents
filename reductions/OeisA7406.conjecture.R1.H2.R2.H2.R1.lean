import OMAReductions.R_OeisA7406_conjecture_R1_H2_R2

/-!
# A cubic digit test for the reciprocal-square harmonic sums

Credit: @William7743
Source: https://oeis.org/A007406

Split the sum at the multiples of a prime. On the other terms the quadratic
Taylor polynomial for the inverse square is exact modulo the prime cube.
Reflection and finite-field power sums cancel the cubic and quartic
corrections on each complete block. Only one complete-block moment
and the three moments at the last digit survive modulo the prime cube.
-/

namespace OMA.R_OeisA7406_conjecture_R1_H2_R2_H2_R1

open Finset

/-- Closed expression for the unit terms in all the complete blocks and the final digit. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 < p → ∀ t r : ℕ, r < p →
    let S (k n : ℕ) : ℚ := ∑ i ∈ range n, 1 / ((i:ℚ)+1)^k
    let T := (t : ℚ)
    let P := (p : ℚ)
    let full := T*S 2 (p-1)
    let tail := S 2 r - 2*(T*P)*S 3 r + 3*(T*P)^2*S 4 r
    ∃ e : ℚ, ¬ p ∣ e.den ∧ S 2 (t*p+r) = S 2 t/P^2 + full + tail + P^3*e

/-- Nonvanishing test involving only the parent sum and moments of one-digit prefixes. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 10000 < p → ∀ t : ℕ, 0 < t →
    p^2 ∣ OeisA7406.a t → ¬ p^3 ∣ OeisA7406.a t →
    ∀ r : ℕ, r < p → ¬ p ∣ OeisA7406.a r →
    let S (k n : ℕ) : ℚ := ∑ i ∈ range n, 1 / ((i:ℚ)+1)^k
    let T := (t : ℚ)
    let P := (p : ℚ)
    let full := T*S 2 (p-1)
    let tail := S 2 r - 2*(T*P)*S 3 r + 3*(T*P)^2*S 4 r
    ¬ p^3 ∣ (S 2 t/P^2 + full + tail).num.natAbs

/-- Exact Taylor remainder for one denominator prime to the block length. -/
theorem inverse_square_block {p i : ℕ} (hp : p.Prime) (hi : 0 < i) (hip : i < p)
    (j : ℕ) :
    ∃ q : ℚ, (¬ p ∣ q.den) ∧
      (1 : ℚ) / ((j : ℚ) * p + i)^2 =
        1 / (i : ℚ)^2 - 2 * ((j : ℚ) * p) / (i : ℚ)^3 +
        3 * ((j : ℚ) * p)^2 / (i : ℚ)^4 + (p : ℚ)^3 * q := by
  let d : ℕ := i^4 * (j*p+i)^2
  let n : ℕ := j^3 * (4*i+3*j*p)
  have hn : ¬ p ∣ i := Nat.not_dvd_of_pos_of_lt hi hip
  have hb : ¬ p ∣ j*p+i := by
    intro h
    exact hn ((Nat.dvd_add_iff_right (dvd_mul_left p j)).mpr h)
  have hd : ¬ p ∣ d := by
    intro h
    rcases hp.dvd_mul.mp h with h | h
    · exact hn (hp.dvd_of_dvd_pow h)
    · exact hb (hp.dvd_of_dvd_pow h)
  have hd0 : (d : ℚ) ≠ 0 := by dsimp [d]; positivity
  refine ⟨(-(n : ℚ)) * (d : ℚ)⁻¹, ?_, ?_⟩
  · intro h
    have hprod := h.trans (Rat.mul_den_dvd (-(n : ℚ)) ((d : ℚ)⁻¹))
    rw [Rat.den_inv_of_ne_zero hd0] at hprod
    exact hd (by simpa using hprod)
  · have hi0 : (i : ℚ) ≠ 0 := by positivity
    have hb0 : (j : ℚ) * p + i ≠ 0 := by positivity
    dsimp [n, d]
    push_cast
    field_simp [hi0, hb0]
    ring

/-- All complete blocks collapse to three moments of a single period. -/
private theorem block_expansion_raw :
  ∀ p : ℕ, p.Prime → ∀ t r : ℕ, r < p →
    let S (k n : ℕ) : ℚ := ∑ i ∈ range n, 1 / ((i:ℚ)+1)^k
    let T := (t : ℚ)
    let P := (p : ℚ)
    let full := T*S 2 (p-1) - P*T*(T-1)*S 3 (p-1) +
      P^2*T*(T-1)*(2*T-1)/2*S 4 (p-1)
    let tail := S 2 r - 2*(T*P)*S 3 r + 3*(T*P)^2*S 4 r
    ∃ e : ℚ, ¬ p ∣ e.den ∧ S 2 (t*p+r) = S 2 t/P^2 + full + tail + P^3*e := by
  intro p hp t r hr
  let S (k n : ℕ) : ℚ := ∑ i ∈ range n, 1 / ((i:ℚ)+1)^k
  let F (j n : ℕ) := S 2 n - 2*((j:ℚ)*p)*S 3 n + 3*((j:ℚ)*p)^2*S 4 n
  let G (j : ℕ) := (j:ℚ)*S 2 (p-1) - (p:ℚ)*j*(j-1:ℚ)*S 3 (p-1) +
    (p:ℚ)^2*j*(j-1:ℚ)*(2*j-1:ℚ)/2*S 4 (p-1)
  have succS (k n : ℕ) : S k (n+1) = S k n + 1/((n:ℚ)+1)^k := sum_range_succ _ _
  have addGood (a b : ℚ) (ha : ¬ p ∣ a.den) (hb : ¬ p ∣ b.den) : ¬ p ∣ (a+b).den :=
    fun h => (hp.dvd_mul.mp (h.trans (Rat.add_den_dvd a b))).elim ha hb
  have tail (j n : ℕ) (hn : n < p) : ∃ e : ℚ, ¬ p ∣ e.den ∧
      S 2 (j*p+n) = S 2 (j*p) + F j n + (p:ℚ)^3*e := by
    induction n with
    | zero => exact ⟨0,by simpa using hp.not_dvd_one,by simp [F,S]⟩
    | succ n ih =>
      obtain ⟨e,he,eq⟩ := ih (by omega)
      obtain ⟨d,hd,digit⟩ := inverse_square_block (i:=n+1) hp (by omega) hn j
      push_cast at digit
      refine ⟨e+d,addGood _ _ he hd,?_⟩
      rw [← Nat.add_assoc, succS, eq]
      push_cast
      rw [show (j:ℚ)*p+n+1 = (j:ℚ)*p+(n+1) by ring,digit]
      simp only [F,succS]
      ring
  have full (j : ℕ) : ∃ e : ℚ, ¬ p ∣ e.den ∧
      S 2 (j*p) = S 2 j/(p:ℚ)^2 + G j + (p:ℚ)^3*e := by
    induction j with
    | zero => exact ⟨0,by simpa using hp.not_dvd_one,by simp [S,G]⟩
    | succ j ih =>
      obtain ⟨a,ha,eq⟩ := ih
      obtain ⟨b,hb,bl⟩ := tail j (p-1) (by have := hp.pos; omega)
      refine ⟨a+b,addGood _ _ ha hb,?_⟩
      have idx : (j+1)*p = (j*p+(p-1))+1 := by rw [Nat.succ_mul]; have := hp.pos; omega
      have idxQ : ((j*p+(p-1):ℕ):ℚ)+1 = ((j:ℚ)+1)*p := by
        exact_mod_cast idx.symm
      rw [idx,succS,bl,eq,idxQ,succS]
      simp only [G,F,Nat.cast_add,Nat.cast_one,mul_pow,div_mul_eq_div_div,one_div]
      ring
  obtain ⟨a,ha,eq⟩ := full t
  obtain ⟨b,hb,bl⟩ := tail t r hr
  exact ⟨a+b,addGood _ _ ha hb,by change S 2 (t*p+r) = S 2 t/(p:ℚ)^2 + G t + F t r + (p:ℚ)^3*(a+b); rw [bl,eq]; ring⟩

private theorem numerator_congr {p : ℕ} (hp : p.Prime) (x y e : ℚ)
    (he : ¬ p ∣ e.den) (h : x = y + (p : ℚ)^3 * e) :
    p^3 ∣ x.num.natAbs ↔ p^3 ∣ y.num.natAbs := by
  have step (a b : ℚ) (s : ℤ)
      (hab : a = b + (s : ℚ) * (p : ℚ)^3 * e)
      (hb : p^3 ∣ b.num.natAbs) : p^3 ∣ a.num.natAbs := by
    have hpb : p ∣ b.num.natAbs := dvd_trans
      (show p ∣ p^3 by simpa only [pow_one] using pow_dvd_pow p (show 1 ≤ 3 by decide)) hb
    have hbd : ¬ p ∣ b.den := by
      intro hpd
      have hg := Nat.dvd_gcd hpb hpd
      rw [b.reduced.gcd_eq_one] at hg
      exact hp.not_dvd_one hg
    have hc : (p^3).Coprime (b.den * e.den) :=
      ((hp.coprime_iff_not_dvd.mpr hbd).mul_right
        (hp.coprime_iff_not_dvd.mpr he)).pow_left _
    have ha0 : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_ne_zero
    have hb0 : (b.den : ℚ) ≠ 0 := by exact_mod_cast b.den_ne_zero
    have he0 : (e.den : ℚ) ≠ 0 := by exact_mod_cast e.den_ne_zero
    have hcross :
        a.num * ((b.den : ℤ) * (e.den : ℤ)) =
          b.num * (a.den : ℤ) * (e.den : ℤ) +
          s * (p : ℤ)^3 * e.num * (a.den : ℤ) * (b.den : ℤ) := by
      have hh := a.num_div_den.trans (hab.trans (congrArg₂ (· + ·)
        b.num_div_den.symm (congrArg (fun z : ℚ => (s : ℚ) * (p : ℚ)^3 * z)
          e.num_div_den.symm)))
      have hq :
          (a.num : ℚ) * ((b.den : ℚ) * (e.den : ℚ)) =
            (b.num : ℚ) * (a.den : ℚ) * (e.den : ℚ) +
            (s : ℚ) * (p : ℚ)^3 * (e.num : ℚ) * (a.den : ℚ) * (b.den : ℚ) := by
        field_simp [ha0, hb0, he0] at hh ⊢
        linear_combination hh
      exact_mod_cast hq
    have hbz : (p : ℤ)^3 ∣ b.num := by
      rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast]
      exact hb
    have hz : (p : ℤ)^3 ∣ a.num * ((b.den : ℤ) * (e.den : ℤ)) := by
      rw [hcross]
      apply dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hbz _) _)
      exact ⟨s * e.num * (a.den : ℤ) * (b.den : ℤ), by ring⟩
    apply hc.dvd_of_dvd_mul_right
    simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hz
  constructor
  · apply step y x (-1)
    push_cast
    linear_combination -h
  · apply step x y 1
    simpa using h

private theorem moment_eq (k n : ℕ) :
    (∑ i ∈ range n, 1/((i:ℚ)+1)^k) = (∑ i ∈ Icc 1 n, 1/(i:ℚ)^k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ n+1),
      sum_insert (by simp),sum_range_succ,ih,add_comm]
    push_cast
    rfl

private theorem a_eq (n : ℕ) :
    OeisA7406.a n = (∑ i ∈ range n, 1 / ((i:ℚ)+1)^2).num.natAbs := by
  rw [moment_eq]; rfl

theorem block_num_dvd_and_den {p : ℕ} [Fact p.Prime] {k : ℕ}
    (hk : 0 < k) (hkp : k < p - 1) :
    p ∣ (∑ i ∈ Icc 1 (p-1), (1 : ℚ) / (i : ℚ)^k).num.natAbs ∧
    ¬ p ∣ (∑ i ∈ Icc 1 (p-1), (1 : ℚ) / (i : ℚ)^k).den := by
  let Res (x : ℚ) (z : ZMod p) : Prop :=
    ¬ p ∣ x.den ∧ (x : ZMod p) = z
  have res_add {x y : ℚ} {a b : ZMod p} (hx : Res x a) (hy : Res y b) :
      Res (x+y) (a+b) := by
    refine ⟨fun hd => (Fact.out : p.Prime).dvd_mul.mp (hd.trans (Rat.add_den_dvd x y)) |>.elim hx.1 hy.1, ?_⟩
    rw [Rat.cast_add_of_ne_zero (by simpa [ZMod.natCast_eq_zero_iff] using hx.1)
      (by simpa [ZMod.natCast_eq_zero_iff] using hy.1), hx.2, hy.2]
  have res_term {i : ℕ} (hi : ¬ p ∣ i) :
      Res ((1:ℚ) / (i:ℚ)^k) (((i:ZMod p)⁻¹)^k) := by
    have hip : (i : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff ..).not.mpr hi
    have hi0 : i ≠ 0 := by rintro rfl; simp at hi
    have eq : (1:ℚ) / (i:ℚ)^k = ((i^k:ℕ):ℚ)⁻¹ := by push_cast; rw [one_div]
    rw [eq]
    refine ⟨?_, ?_⟩
    · rw [Rat.den_inv_of_ne_zero (by positivity)]
      simpa using (show ¬ p ∣ i^k from fun d => hi ((Fact.out : p.Prime).dvd_of_dvd_pow d))
    · rw [Rat.cast_inv_of_ne_zero (q := ((i^k:ℕ):ℚ)) (by simpa using pow_ne_zero k hip)]
      simp [inv_pow]
  have hsum (s : Finset ℕ) (hs : ∀ i ∈ s, ¬p ∣ i) :
      Res (∑ i ∈ s, (1:ℚ) / (i:ℚ)^k) (∑ i ∈ s, ((i:ZMod p)⁻¹)^k) := by
    induction s using Finset.induction_on with
    | empty => simp [Res, (Fact.out : p.Prime).not_dvd_one]
    | @insert i s hi ih =>
      rw [sum_insert hi, sum_insert hi]
      exact res_add (res_term (hs i (mem_insert_self _ _)))
        (ih (fun j hj => hs j (mem_insert_of_mem hj)))
  have z : ∑ i ∈ range p, ((i:ZMod p)⁻¹)^k = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    have eqf (i : Fin p) : (ZMod.finEquiv p i : ZMod p) = (i.val : ZMod p) := by
      cases p with
      | zero => omega
      | succ p => exact (Fin.cast_val_eq_self _).symm
    simp_rw [← eqf]
    calc
      _ = ∑ v : ZMod p, v⁻¹^k := Equiv.sum_comp (ZMod.finEquiv p).toEquiv _
      _ = ∑ v : ZMod p, v^k := Equiv.sum_comp (Equiv.inv (ZMod p)) (fun v => v^k)
      _ = 0 := FiniteField.sum_pow_lt_card_sub_one _ _ (by rw [ZMod.card]; omega)
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have he : insert 0 (Icc 1 (p-1)) = range p := by
    ext i
    simp only [mem_insert, mem_Icc, mem_range]
    omega
  rw [← he, sum_insert (by simp), Nat.cast_zero, inv_zero, zero_pow hk.ne', zero_add] at z
  obtain ⟨hd, hz⟩ := hsum (Icc 1 (p-1)) (fun i hi hd =>
    (show ¬ p ≤ i by have := (mem_Icc.mp hi).2; omega)
      (Nat.le_of_dvd (mem_Icc.mp hi).1 hd))
  rw [z, Rat.cast_def, div_eq_zero_iff] at hz
  have hd' := (ZMod.natCast_eq_zero_iff ..).not.mpr hd
  have hv := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (hz.resolve_right hd')
  exact ⟨by simpa [← Int.natCast_dvd] using hv, hd⟩


private theorem frac_den {p d : ℕ} (hd : ¬ p ∣ d) (n : ℤ) :
    ¬ p ∣ ((n : ℚ) / (d : ℚ)).den := by
  have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by rintro rfl; simp at hd)
  rw [div_eq_mul_inv]
  intro h
  have hh := h.trans (Rat.mul_den_dvd (n : ℚ) (d : ℚ)⁻¹)
  rw [Rat.den_inv_of_ne_zero hd0] at hh
  exact hd (by simpa using hh)

theorem block_p_factor {p : ℕ} [Fact p.Prime] {k : ℕ}
    (hk : 0 < k) (hkp : k < p-1) :
    ∃ q : ℚ, (¬ p ∣ q.den) ∧
      (∑ i ∈ Icc 1 (p-1), (1 : ℚ) / (i : ℚ)^k) = (p : ℚ) * q := by
  let x : ℚ := ∑ i ∈ Icc 1 (p-1), (1 : ℚ) / (i : ℚ)^k
  obtain ⟨hn, hd⟩ := block_num_dvd_and_den hk hkp
  have hh : (p : ℤ) ∣ x.num := by simpa [Int.natCast_dvd, x] using hn
  obtain ⟨n, he⟩ := hh
  refine ⟨(n : ℚ) / (x.den : ℚ), frac_den hd n, ?_⟩
  change x = _
  conv_lhs => rw [← Rat.num_div_den x, he]
  push_cast
  ring


private theorem add_den_prime {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : ¬ p ∣ x.den) (hy : ¬ p ∣ y.den) : ¬ p ∣ (x+y).den :=
  fun hd => (hp.dvd_mul.mp (hd.trans (Rat.add_den_dvd x y))).elim hx hy

private theorem sum_den_prime {p : ℕ} (hp : p.Prime) (s : Finset ℕ) (f : ℕ → ℚ)
    (hf : ∀ i ∈ s, ¬ p ∣ (f i).den) : ¬ p ∣ (∑ i ∈ s, f i).den := by
  induction s using Finset.induction_on with
  | empty => simpa using hp.not_dvd_one
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact add_den_prime hp (hf i (mem_insert_self _ _))
      (ih fun j hj => hf j (mem_insert_of_mem hj))

theorem block_cubic_factor {p : ℕ} [Fact p.Prime] (hp5 : 5 < p) :
    ∃ q : ℚ, (¬ p ∣ q.den) ∧
      (∑ i ∈ Icc 1 (p-1), (1 : ℚ) / (i : ℚ)^3) = (p : ℚ)^2 * q := by
  have hp : p.Prime := Fact.out
  let s := Icc 1 (p-1)
  let f (i : ℕ) : ℚ := 1 / (i : ℚ)^3
  let g (i : ℕ) : ℚ := 1 / (i : ℚ)^4
  let n (i : ℕ) : ℤ := 6 * (i : ℤ)^2 - 8 * (p : ℤ) * i + 3 * (p : ℤ)^2
  let d (i : ℕ) := i^4 * (p-i)^3
  let r (i : ℕ) : ℚ := (n i : ℚ) / (d i : ℚ)
  have hm {i : ℕ} (hi : i ∈ s) : 0 < i ∧ i < p := by
    have hh := mem_Icc.mp hi
    omega
  have href {i : ℕ} (hi : i ∈ s) : p-i ∈ s := by
    have := hm hi
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hsym : ∑ i ∈ s, f (p-i) = ∑ i ∈ s, f i := by
    refine Finset.sum_bij (fun i _ => p-i) (fun i hi => href hi) ?_ ?_ (fun _ _ => rfl)
    · intro i hi j hj hij
      have := hm hi
      have := hm hj
      omega
    · intro i hi
      have := hm hi
      exact ⟨p-i, href hi, by omega⟩
  have hterm (i : ℕ) (hi : i ∈ s) :
      f i + f (p-i) + 3 * (p : ℚ) * g i = (p : ℚ)^2 * r i := by
    obtain ⟨hi0, hip⟩ := hm hi
    have hj0 : 0 < p-i := by omega
    have ha : (i : ℚ) ≠ 0 := by positivity
    have hb : ((p-i : ℕ) : ℚ) ≠ 0 := by positivity
    have he : ((p-i : ℕ) : ℚ) = (p : ℚ) - i := by
      exact Nat.cast_sub hip.le
    dsimp [f, g, r, n, d]
    push_cast
    field_simp [ha, hb, ← he]
    rw [he]
    ring
  have hr (i : ℕ) (hi : i ∈ s) : ¬ p ∣ (r i).den := by
    have hdi : ¬ p ∣ i := Nat.not_dvd_of_pos_of_lt (hm hi).1 (hm hi).2
    have hdj : ¬ p ∣ p-i := Nat.not_dvd_of_pos_of_lt (hm (href hi)).1 (hm (href hi)).2
    exact frac_den (fun hh => (hp.dvd_mul.mp hh).elim
      (fun hx => hdi (hp.dvd_of_dvd_pow hx)) (fun hx => hdj (hp.dvd_of_dvd_pow hx))) (n i)
  obtain ⟨q₄, hq₄, hfour⟩ := block_p_factor (p := p) (k := 4) (by decide) (by omega)
  change ∑ i ∈ s, g i = _ at hfour
  have h := Finset.sum_congr rfl hterm
  rw [sum_add_distrib, sum_add_distrib, hsym, ← mul_sum, ← mul_sum, hfour] at h
  let u := (∑ i ∈ s, r i) + (-3 : ℚ)*q₄
  have hu : ¬ p ∣ u.den := by
    apply add_den_prime hp (sum_den_prime hp s r hr)
    intro hh
    have hh' := hh.trans (Rat.mul_den_dvd (-3) q₄)
    exact hq₄ (by simpa using hh')
  have h2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hden : ¬ p ∣ 2 * u.den := fun hh => (hp.dvd_mul.mp hh).elim h2 hu
  refine ⟨(u.num : ℚ) / ((2*u.den : ℕ) : ℚ), frac_den hden u.num, ?_⟩
  change ∑ i ∈ s, f i = _
  have he : (u.num : ℚ) / ((2*u.den : ℕ) : ℚ) = u / 2 := by
    conv_rhs => rw [← Rat.num_div_den u]
    push_cast
    ring
  rw [he]
  dsimp [u]
  linarith only [h]

/-- On a complete block the cubic and quartic corrections both vanish modulo the prime cube. -/
theorem block_expansion : H1 := by
  intro p hp hp5 t r hr
  obtain ⟨e,he,eq⟩ := block_expansion_raw p hp t r hr
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,hu,hcu⟩ := block_cubic_factor hp5
  obtain ⟨v,hv,hqv⟩ := block_p_factor (p:=p) (k:=4) (by decide) (by omega)
  rw [← moment_eq] at hcu hqv
  dsimp only at eq ⊢
  rw [hcu,hqv] at eq
  let a : ℤ := -(t:ℤ)*((t:ℤ)-1)
  let b : ℤ := (t:ℤ)*((t:ℤ)-1)*(2*(t:ℤ)-1)
  have good_mul (x y : ℚ) (hx : ¬p ∣ x.den) (hy : ¬p ∣ y.den) : ¬p ∣ (x*y).den :=
    fun d => (hp.dvd_mul.mp (d.trans (Rat.mul_den_dvd x y))).elim hx hy
  have good_add (x y : ℚ) (hx : ¬p ∣ x.den) (hy : ¬p ∣ y.den) : ¬p ∣ (x+y).den :=
    fun d => (hp.dvd_mul.mp (d.trans (Rat.add_den_dvd x y))).elim hx hy
  have inta (n : ℤ) : ¬p ∣ (n:ℚ).den := by simpa using hp.not_dvd_one
  have half : ¬p ∣ (1/2:ℚ).den := by
    simpa only [Int.cast_one,Nat.cast_ofNat] using
      frac_den (p:=p) (d:=2) (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) (1:ℤ)
  refine ⟨e+(a:ℚ)*u+((b:ℚ)*(1/2))*v,good_add _ _ (good_add _ _ he (good_mul _ _ (inta a) hu))
    (good_mul _ _ (good_mul _ _ (inta b) half) hv),?_⟩
  dsimp [a,b]
  push_cast
  linear_combination eq

theorem main : H1 → H2 → OMA.R_OeisA7406_conjecture_R1_H2_R2.H2 := by
  intro exp test p hp hb t ht h₂ h₃ r hr hd
  obtain ⟨e,he,eq⟩ := exp p hp (by omega) t r hr
  rw [a_eq]
  exact fun h => test p hp hb t ht h₂ h₃ r hr hd ((numerator_congr hp _ _ e he eq).mp h)


theorem digit_test_iff : OMA.R_OeisA7406_conjecture_R1_H2_R2.H2 ↔ H2 := by
  refine ⟨?_, main block_expansion⟩
  intro parent p hp hb t ht h₂ h₃ r hr hd
  obtain ⟨e,he,eq⟩ := block_expansion p hp (by omega) t r hr
  have safe := parent p hp hb t ht h₂ h₃ r hr hd
  rw [a_eq] at safe
  exact fun h => safe ((numerator_congr hp _ _ e he eq).mpr h)

end OMA.R_OeisA7406_conjecture_R1_H2_R2_H2_R1
