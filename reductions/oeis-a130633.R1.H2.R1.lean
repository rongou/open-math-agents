import OMAReductions.R_oeis_a130633_R1

namespace OMA.R_oeis_a130633_R1_H2_R1

private def lucas (n : ℕ) : ℤ := 2 * (Nat.fib (n+1) : ℤ) - Nat.fib n

private theorem lucas_pell (n : ℕ) :
    lucas n ^ 2 - 5*(Nat.fib n : ℤ)^2 = 4*(-1:ℤ)^n := by
  induction n with
  | zero => norm_num [lucas]
  | succ n ih =>
    rw [lucas, show n.succ+1 = n+2 by omega, Nat.fib_add_two, Nat.cast_add, pow_succ]
    unfold lucas at ih
    linear_combination -ih

private theorem determinant_step (n : ℕ) :
    (2 : ℤ) * Nat.fib (n+2) = 3 * Nat.fib n + lucas n ∧
    2 * lucas (n+2) = 5 * Nat.fib n + 3 * lucas n := by
  unfold lucas
  rw [show n+2+1 = (n+1)+2 by omega, Nat.fib_add_two (n := n+1)]
  rw [show n+1+1 = n+2 by omega, Nat.fib_add_two (n := n)]
  push_cast
  constructor <;> ring

/-- Positive solutions of the negative Pell equation are odd Fibonacci terms. -/
theorem negative_pell_fib (x : ℕ) (hx : 0 < x) (y : ℤ) (hy : 0 ≤ y)
    (he : y^2 - 5*(x:ℤ)^2 = -4) :
    ∃ n : ℕ, Odd n ∧ x = Nat.fib n ∧ y = lucas n := by
  induction x using Nat.strong_induction_on generalizing y with
  | h x ih =>
    by_cases hx1 : x = 1
    · subst x
      have hy1 : y = 1 := by
        norm_num at he
        nlinarith
      exact ⟨1, by decide, by decide, by rw [hy1]; decide⟩
    have hx2 : (2 : ℤ) ≤ x := by omega
    have hlo : 2*(x:ℤ) ≤ y := by
      by_contra! h
      have hp := mul_pos (show 0 < 2*(x:ℤ)-y by omega) (show 0 < 2*(x:ℤ)+y by omega)
      nlinarith [mul_nonneg (show 0 ≤ (x:ℤ)-2 by omega) (show 0 ≤ (x:ℤ)+2 by omega)]
    have hhi : y < 3*(x:ℤ) := by
      by_contra! h
      have hp := mul_nonneg (show 0 ≤ y-3*(x:ℤ) by omega) (show 0 ≤ y+3*(x:ℤ) by omega)
      nlinarith
    have modtable : ∀ a b : ZMod 2, b^2 - 5*a^2 = 0 → a = b := by decide
    have he' := congrArg (fun z : ℤ => (z : ZMod 2)) he
    push_cast at he'
    have hab := modtable (x:ZMod 2) (y:ZMod 2) (by simpa only [show (-(4:ZMod 2)) = 0 by decide] using he')
    have hd : (x:ℤ) % 2 = y % 2 := by
      exact Int.modEq_iff_dvd.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd ((y:ℤ)-x) 2).mp (by
        push_cast
        rw [hab, sub_self]))
    let u := (3*(x:ℤ)-y)/2
    let v := (3*y-5*(x:ℤ))/2
    have hu : 2*u = 3*(x:ℤ)-y := by dsimp [u]; omega
    have hv : 2*v = 3*y-5*(x:ℤ) := by dsimp [v]; omega
    have hux : 0 < u ∧ u < x := by omega
    have hv0 : 0 ≤ v := by omega
    have hP : v^2 - 5*u^2 = -4 := by
      have h₁ := congrArg (fun z : ℤ => z^2) hu
      have h₂ := congrArg (fun z : ℤ => z^2) hv
      have h₃ : 4*(v^2 - 5*u^2 + 4) = 0 := by
        linear_combination h₂ - 5*h₁ + 4*he
      linarith
    have hc : (u.toNat : ℤ) = u := Int.toNat_of_nonneg (by omega)
    have hPn : v^2 - 5*(u.toNat:ℤ)^2 = -4 := hc ▸ hP
    obtain ⟨n, hn, hnf, hnv⟩ := ih u.toNat (by omega) (by omega) v hv0 hPn
    have hnf' : u = (Nat.fib n:ℤ) := by omega
    have hn₂ := determinant_step n
    refine ⟨n+2, hn.add_even (by decide), ?_, ?_⟩
    · omega
    · omega

private theorem lucas_lower (n : ℕ) : (Nat.fib (n+1):ℤ) ≤ lucas n := by
  have h := Nat.fib_le_fib_succ (n := n)
  unfold lucas
  omega

private theorem lucas_odd_pell {n : ℕ} (hn : Odd n) :
    lucas n ^ 2 - 5*(Nat.fib n : ℤ)^2 = -4 := by
  rw [lucas_pell, hn.neg_one_pow]
  norm_num

private theorem lucas_odd_small_of_dvd {n a : ℕ} (hn : Odd n)
    (hd : lucas n ∣ (10:ℤ)^a) : n ≤ 3 := by
  let l := (lucas n).natAbs
  have hpos : 0 ≤ lucas n := le_trans (Int.natCast_nonneg _) (lucas_lower n)
  have hn5 : ¬ (5:ℤ) ∣ lucas n := by
    intro hh
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (lucas n) 5).mpr hh
    have he := congrArg (fun i : ℤ => (i : ZMod 5)) (lucas_odd_pell hn)
    push_cast at he
    rw [hz, show (5:ZMod 5)=0 by decide] at he
    exact (by decide : ¬ ((0:ZMod 5)^2-0*0 = -4)) (by simpa only [zero_mul] using he)
  have hn8 : ¬ (8:ℤ) ∣ lucas n := by
    rintro ⟨m, hm⟩
    have he := congrArg (fun i : ℤ => (i : ZMod 32)) (lucas_odd_pell hn)
    rw [hm] at he
    push_cast at he
    rw [mul_pow, show (8:ZMod 32)^2=0 by decide, zero_mul] at he
    exact (by decide : ∀ u : ZMod 32, (0:ZMod 32)-5*u^2 ≠ -4) _ he
  have hd' : l ∣ (2:ℕ)^a * 5^a := by
    have h := Int.natAbs_dvd_natAbs.mpr hd
    simpa only [Int.natAbs_pow, show (10:ℤ).natAbs=2*5 by decide, mul_pow] using h
  have hcp : l.Coprime 5 := (Nat.prime_five.coprime_iff_not_dvd.mpr
    (fun h => hn5 (Int.natAbs_dvd_natAbs.mp h))).symm
  have hdiv : l ∣ (2:ℕ)^a := (hcp.pow_right a).dvd_of_dvd_mul_right hd'
  obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv
  have hb' : b ≤ 2 := by
    by_contra! hh
    apply hn8
    apply Int.natAbs_dvd_natAbs.mp
    change 8 ∣ l
    rw [hb]
    exact pow_dvd_pow 2 (by omega : 3 ≤ b)
  have hl : l ≤ 4 := le_trans (hb ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hb') (by decide)
  by_contra! hh
  have hbig : 8 ≤ Nat.fib (n+1) := by
    exact le_trans (by decide : 8 ≤ Nat.fib 6) (Nat.fib_mono (by
      obtain ⟨j,hj⟩ := hn
      omega))
  have hcast : (l:ℤ) = lucas n := Int.natAbs_of_nonneg hpos
  have := lucas_lower n
  omega

private theorem catalan_one (k : ℕ) (hk : Even k) :
    (Nat.fib (k+1):ℤ)^2 - Nat.fib k * Nat.fib (k+2) = 1 := by
  have h := Int.fib_add_sq_sub_fib_mul_fib_add_two_mul (k:ℤ) 1
  rw [show (k:ℤ)+1 = ((k+1:ℕ):ℤ) by push_cast; ring,
    show (k:ℤ)+2*1 = ((k+2:ℕ):ℤ) by push_cast; ring] at h
  simpa only [Int.fib_natCast, Int.fib_one, Int.natAbs_natCast, one_pow, mul_one, hk.neg_one_pow] using h

private theorem lucas_consecutive (k : ℕ) :
    lucas (k+1) = (Nat.fib k:ℤ) + Nat.fib (k+2) := by
  unfold lucas
  rw [show k+1+1=k+2 by omega, Nat.fib_add_two (n := k)]
  push_cast
  ring

private theorem odd_fib_sub_one_divisor (k : ℕ) :
    ∃ t : ℕ, Odd t ∧ k ≤ t ∧ lucas t ∣ (Nat.fib (2*k+1):ℤ)-1 := by
  rcases Nat.even_or_odd k with hk | hk
  · refine ⟨k+1, hk.add_odd (by decide), by omega, Nat.fib k, ?_⟩
    rw [Nat.fib_two_mul_add_one, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, lucas_consecutive]
    linear_combination catalan_one k hk
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (show k ≠ 0 by have := Nat.odd_iff.mp hk; omega)
    have hj : Even j := by rw [Nat.even_iff]; have := Nat.odd_iff.mp hk; omega
    refine ⟨j+1, hk, le_rfl, Nat.fib (j+2), ?_⟩
    rw [Nat.fib_two_mul_add_one, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, lucas_consecutive]
    linear_combination catalan_one j hj

theorem big_ten_add_one_not_negative_pell (a : ℕ)
    (ha : 10^20 ≤ (10:ℕ)^a+1) (y : ℤ) :
    y^2 ≠ 5*((10:ℤ)^a+1)^2 - 4 := by
  intro he
  let x := (10:ℕ)^a+1
  let Y := (y.natAbs:ℤ)
  have hP : Y^2 - 5*(x:ℤ)^2 = -4 := by
    have hs : Y^2 = y^2 := by
      rcases y.natAbs_eq with hy | hy
      · rw [show Y=y from hy.symm]
      · rw [show Y=-y by dsimp [Y]; omega, neg_sq]
    rw [hs, he]
    push_cast [x]
    ring
  obtain ⟨n, ⟨k,hk⟩, hfx, _⟩ := negative_pell_fib x (by dsimp [x]; positivity)
    Y (Int.natCast_nonneg _) hP
  obtain ⟨t, ht, hkt, hdiv⟩ := odd_fib_sub_one_divisor k
  have htdiv : lucas t ∣ (10:ℤ)^a := by
    have hcast : (Nat.fib (2*k+1):ℤ)-1 = (10:ℤ)^a := by
      rw [← hk, ← hfx]
      push_cast [x]
      ring
    exact hcast ▸ hdiv
  have ht3 := lucas_odd_small_of_dvd ht htdiv
  have hle : Nat.fib n ≤ Nat.fib 7 := Nat.fib_mono (by omega)
  change 10^20 ≤ x at ha
  rw [hfx] at ha
  norm_num at ha hle
  omega

private theorem pow_rem {R : Type*} [Monoid R] (x : R) (n t : ℕ)
    (h : x^t = 1) : x^n = x^(n%t) := by
  conv_lhs => rw [← Nat.div_add_mod n t, pow_add, pow_mul, h, one_pow, one_mul]

private theorem no_negative_pell_multiple_four {x y : ℤ} (h : (4:ℤ) ∣ x) :
    y^2 - 5*x^2 ≠ -4 := by
  intro he
  obtain ⟨z,hz⟩ := h
  rw [hz] at he
  have hr := congrArg (fun i : ℤ => (i : ZMod 16)) he
  push_cast at hr
  rw [mul_pow, show (4:ZMod 16)^2=0 by decide,zero_mul,mul_zero,sub_zero] at hr
  exact (by decide : ∀ u : ZMod 16, u^2 ≠ -4) _ hr

private theorem neg_square_61 : ∀ r : Fin 60, (10:ZMod 61)^r.val+1=0 → r.val=30 := by
  decide +kernel

private theorem no_negative_pell_from_sixty_one {a b : ℕ} (hb : 0 < b) (hab : b < a)
    (hd : 61 ∣ (10:ℕ)^a+10^b) (y : ℤ) :
    y^2 ≠ 5*((10:ℤ)^a+10^b)^2-4 := by
  intro h
  let x : ℤ := (10:ℤ)^a+10^b
  have he : y^2 - 5*x^2 = -4 := by dsimp [x]; linarith
  have hb₁ : b = 1 := by
    by_contra! hb₁
    apply no_negative_pell_multiple_four (x := x) (y := y) _ he
    dsimp [x]
    have hdiv : (4:ℤ) ∣ (10:ℤ)^2 := by decide
    exact dvd_add (hdiv.trans (pow_dvd_pow _ (by omega)))
      (hdiv.trans (pow_dvd_pow _ (by omega)))
  subst b
  have hz : (10:ZMod 61)^a +10 = 0 := by
    have h0 := (ZMod.natCast_eq_zero_iff ((10:ℕ)^a+10^1) 61).mpr hd
    push_cast at h0
    simpa using h0
  have hh : (10:ZMod 61)*((10:ZMod 61)^(a-1)+1) = 0 := by
    rw [mul_add, mul_one, ← pow_succ', Nat.sub_add_cancel (by omega : 1≤a)]
    exact hz
  let : Fact (Nat.Prime 61) := ⟨by decide⟩
  have hnz : (10:ZMod 61) ≠ 0 := by decide
  have hm := (mul_eq_zero.mp hh).resolve_left hnz
  rw [pow_rem _ (a-1) 60 (by decide)] at hm
  have h30 := neg_square_61 ⟨(a-1)%60, Nat.mod_lt _ (by decide)⟩ hm
  change (a-1)%60=30 at h30
  have h6 : a%6=1 := by omega
  have hc : (10:ZMod 13)^a = 10 := by
    rw [pow_rem _ a 6 (by decide), h6, pow_one]
  have hh' := congrArg (fun z : ℤ => (z : ZMod 13)) he
  dsimp [x] at hh'
  push_cast at hh'
  rw [hc, ← show (20:ZMod 13) = (10:ZMod 13)+10 by decide] at hh'
  exact (by decide : ∀ u : ZMod 13, u^2-5*(20:ZMod 13)^2 ≠ -4) _ hh'

/-- Negative Pell excludes two distinct decimal places in the large range. -/
theorem large_two_digits {a b : ℕ} (hne : a ≠ b)
    (hbig : 10^20 ≤ (10:ℕ)^a+10^b)
    (hd : a ≠ 0 → b ≠ 0 → 61 ∣ (10:ℕ)^a+10^b) (y : ℤ) :
    y^2 ≠ 5*((10:ℤ)^a+10^b)^2-4 := by
  wlog hab : b < a generalizing a b
  · rw [add_comm ((10:ℤ)^a)]
    exact this hne.symm (by simpa [add_comm] using hbig)
      (fun h₁ h₂ => by simpa [add_comm] using hd h₂ h₁) (by omega)
  by_cases hb : b = 0
  · subst b
    simpa using big_ten_add_one_not_negative_pell a (by simpa using hbig) y
  · exact no_negative_pell_from_sixty_one (by omega) hab (hd (by omega) hb) y


private def sparseValue (e : List ℕ) : ℕ := (e.map fun k => (10:ℕ)^k).sum

private def Remaining (lengths : List ℕ) : Prop :=
  ∀ e : List ℕ, e.length ∈ lengths →
    let x := sparseValue e
    10^20 ≤ x → ¬ 4 ∣ x → (0 ∉ e → 61 ∣ x) →
      (∃ i ∈ e, ∃ j ∈ e, i ≠ j) → ∀ y : ℤ, y^2 ≠ 5*(x:ℤ)^2-4

/-- The four- and five-digit sums. -/
def H1 : Prop := Remaining [4, 5]

/-- The seven- and eight-digit sums. -/
def H2 : Prop := Remaining [7, 8]

theorem main : H1 → H2 → OMA.R_oeis_a130633_R1.H2 := by
  intro h₁ h₂ e hlen
  change 10^20 ≤ sparseValue e → (0 ∉ e → 61 ∣ sparseValue e) →
    (∃ i ∈ e, ∃ j ∈ e, i ≠ j) → ∀ y : ℤ, y^2 ≠ 5*(sparseValue e:ℤ)^2-4
  intro hbig h61 hdiff y he
  have hnot : ¬ 4 ∣ sparseValue e := by
    intro h4
    have hz : (4:ℤ) ∣ (sparseValue e:ℤ) := by exact_mod_cast h4
    exact no_negative_pell_multiple_four (y := y) hz (by linarith only [he])
  have hs : e.length = 2 ∨ e.length ∈ ([4,5] : List ℕ) ∨
      e.length ∈ ([7,8] : List ℕ) := by simpa [or_assoc] using hlen
  rcases hs with hs | hs | hs
  · obtain ⟨a, b, rfl⟩ : ∃ a b : ℕ, e = [a,b] := by
      cases e with
      | nil => simp at hs
      | cons a e =>
        cases e with
        | nil => simp at hs
        | cons b e =>
          change e.length+1+1=2 at hs
          have htail : e = [] := List.length_eq_zero_iff.mp (by omega)
          exact ⟨a,b,by rw [htail]⟩
    have hab : a ≠ b := by
      rintro rfl
      obtain ⟨i, hi, j, hj, hn⟩ := hdiff
      simp at hi hj
      exact hn (hi.trans hj.symm)
    exact large_two_digits hab (by simpa [sparseValue] using hbig)
      (fun ha hb => by simpa [sparseValue] using h61 (by simp [ha.symm, hb.symm])) y
      (by push_cast at he; simpa [sparseValue] using he)
  · exact h₁ e hs hbig hnot h61 hdiff y he
  · exact h₂ e hs hbig hnot h61 hdiff y he

end OMA.R_oeis_a130633_R1_H2_R1
