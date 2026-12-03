import OMAStatements.S_oeis_a036559
import Mathlib

namespace OMA.R_oeis_a036559_R1

open OMA.S_oeis_a036559
private def norm (x y : ℤ) : ℤ := x^2+x*y+y^2
private def q (x y z : ℤ) : ℤ := norm x y + 2*z^2

private lemma norm_obstruction {m : ℕ} {n : ℤ}
    (h : ∀ a b : ZMod m, a^2+a*b+b^2 ≠ (n : ZMod m))
    {x y : ℤ} (he : norm x y = n) : False := by
  apply h (x : ZMod m) (y : ZMod m)
  simpa [norm] using congrArg (fun t : ℤ => (t : ZMod m)) he

private theorem parity_check : ∀ a b c : ZMod 4,
    a^2+a*b+b^2+2*c^2 = 0 → (a = 0 ∨ a = 2) ∧ (b = 0 ∨ b = 2) ∧ (c = 0 ∨ c = 2) := by
  decide +kernel

private lemma halve_coords {x y z : ℤ} (h : 4 ∣ q x y z) :
    ∃ u v w : ℤ, x = 2*u ∧ y = 2*v ∧ z = 2*w := by
  have hc := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).2 h
  have hz := parity_check (x : ZMod 4) (y : ZMod 4) (z : ZMod 4) (by simpa [q, norm] using hc)
  have he (t : ℤ) (ht : (t : ZMod 4) = 0 ∨ (t : ZMod 4) = 2) : t = 2*(t/2) := by
    rcases ht with ht|ht
    · have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd t 4).1 ht
      omega
    · have ht' : (t : ZMod 4) = ((2 : ℤ) : ZMod 4) := by simpa using ht
      have h2 := (ZMod.intCast_eq_intCast_iff' t 2 4).1 ht'
      norm_num at h2
      omega
  exact ⟨x/2,y/2,z/2,he x hz.1,he y hz.2.1,he z hz.2.2⟩

private theorem mod16_check : ∀ a b c : ZMod 16, a^2+a*b+b^2+2*c^2 ≠ 10 := by
  decide +kernel

private lemma mod16_obstruction {n : ℕ} (hn : n % 16 = 10) {x y z : ℤ} (he : (n:ℤ) = q x y z) :
    False := by
  have hc := congrArg (fun t : ℤ => (t : ZMod 16)) he.symm
  have hmod : ((n : ℤ) : ZMod 16) = ((10 : ℤ) : ZMod 16) :=
    (ZMod.intCast_eq_intCast_iff' _ _ 16).2 (by exact_mod_cast hn)
  rw [hmod] at hc
  exact mod16_check x y z (by simpa [q,norm] using hc)

private lemma abs_bound {n x y z b : ℤ} (he : n = q x y z)
    (hb : 0 ≤ b) (hn : n < 2*b^2) : |z| < b := by
  have hnorm : 0 ≤ norm x y := by
    unfold norm
    nlinarith [sq_nonneg (x+y), sq_nonneg x, sq_nonneg y]
  by_contra! hbad
  have hp : b^2 ≤ |z|^2 := pow_le_pow_left₀ hb hbad 2
  rw [sq_abs] at hp
  unfold q at he
  linarith

private lemma base_excluded_nonzero {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13)
    {x y z : ℤ} (he : (n : ℤ) = q x y z) : z = 0 := by
  by_contra hne
  generalize hw : |z| = w
  have hw0 : 0 < w := hw ▸ abs_pos.mpr hne
  have hz : (n : ℤ) = norm x y + 2 * w^2 := by rw [← hw, sq_abs]; exact he
  rcases hn with rfl|rfl|rfl
  · have hu := abs_bound he (b := 1) (by norm_num) (by norm_num)
    omega
  · have hu := abs_bound he (b := 2) (by norm_num) (by norm_num)
    rw [hw] at hu
    interval_cases w
    apply norm_obstruction (m := 3) (n := 5) (by decide +kernel) (x := x) (y := y)
    norm_num at hz
    linarith
  · have hu := abs_bound he (b := 3) (by norm_num) (by norm_num)
    rw [hw] at hu
    interval_cases w
    · apply norm_obstruction (m := 3) (n := 11) (by decide +kernel) (x := x) (y := y)
      norm_num at hz
      linarith
    · apply norm_obstruction (m := 3) (n := 5) (by decide +kernel) (x := x) (y := y)
      norm_num at hz
      linarith


private lemma small_excluded {n : ℕ}
    (hn : n = 2 ∨ n = 5 ∨ n = 14 ∨ n = 23 ∨ n = 38 ∨ n = 230)
    {x y z : ℤ} (he : (n : ℤ) = q x y z)
    (hz : 2 ≤ |z| ∨ (3 : ℤ) ∣ (n : ℤ)) : False := by
  generalize hw : |z| = w
  rw [hw] at hz
  have hq : (n : ℤ) = norm x y + 2 * w^2 := by rw [← hw, sq_abs]; exact he
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl
  · have hw2 : 2 ≤ w := hz.resolve_right (by norm_num)
    have hu := abs_bound he (b := 2) (by norm_num) (by norm_num)
    rw [hw] at hu
    omega
  · have hw2 : 2 ≤ w := hz.resolve_right (by norm_num)
    have hu := abs_bound he (b := 2) (by norm_num) (by norm_num)
    rw [hw] at hu
    omega
  · have hw2 : 2 ≤ w := hz.resolve_right (by norm_num)
    have hu := abs_bound he (b := 3) (by norm_num) (by norm_num)
    rw [hw] at hu
    interval_cases w
    · apply norm_obstruction (m := 4) (n := 6) (by decide +kernel) (x := x) (y := y)
      norm_num at hq
      linarith
  · have hw2 : 2 ≤ w := hz.resolve_right (by norm_num)
    have hu := abs_bound he (b := 4) (by norm_num) (by norm_num)
    rw [hw] at hu
    interval_cases w
    · apply norm_obstruction (m := 9) (n := 15) (by decide +kernel) (x := x) (y := y)
      norm_num at hq
      linarith
    · apply norm_obstruction (m := 3) (n := 5) (by decide +kernel) (x := x) (y := y)
      norm_num at hq
      linarith
  · have hw2 : 2 ≤ w := hz.resolve_right (by norm_num)
    have hu := abs_bound he (b := 5) (by norm_num) (by norm_num)
    rw [hw] at hu
    interval_cases w
    · apply norm_obstruction (m := 4) (n := 30) (by decide +kernel) (x := x) (y := y)
      norm_num at hq
      linarith
    · apply norm_obstruction (m := 3) (n := 20) (by decide +kernel) (x := x) (y := y)
      norm_num at hq
      linarith
    · apply norm_obstruction (m := 4) (n := 6) (by decide +kernel) (x := x) (y := y)
      norm_num at hq
      linarith
  · have hw2 : 2 ≤ w := hz.resolve_right (by norm_num)
    have hu := abs_bound he (b := 11) (by norm_num) (by norm_num)
    rw [hw] at hu
    interval_cases w
    · apply norm_obstruction (m := 4) (n := 222) (by decide +kernel) (x := x) (y := y)
      norm_num at hq
      linarith
    · apply norm_obstruction (m := 3) (n := 212) (by decide +kernel) (x := x) (y := y)
      norm_num at hq
      linarith
    · apply norm_obstruction (m := 4) (n := 198) (by decide +kernel) (x := x) (y := y)
      norm_num at hq
      linarith
    · apply norm_obstruction (m := 25) (n := 180) (by decide +kernel) (x := x) (y := y)
      norm_num at hq
      linarith
    · apply norm_obstruction (m := 3) (n := 158) (by decide +kernel) (x := x) (y := y)
      norm_num at hq
      linarith
    · apply norm_obstruction (m := 9) (n := 132) (by decide +kernel) (x := x) (y := y)
      norm_num at hq
      linarith
    · apply norm_obstruction (m := 4) (n := 102) (by decide +kernel) (x := x) (y := y)
      norm_num at hq
      linarith
    · apply norm_obstruction (m := 3) (n := 68) (by decide +kernel) (x := x) (y := y)
      norm_num at hq
      linarith
    · apply norm_obstruction (m := 4) (n := 30) (by decide +kernel) (x := x) (y := y)
      norm_num at hq
      linarith



private def small (n : ℕ) : Prop := n ∈ ({2, 5, 14, 23, 38, 230} : Finset ℕ)
private def core (n : ℕ) : Prop := n = 1 ∨ n = 7 ∨ n = 13 ∨ n % 16 = 10
private def excluded (n : ℕ) : Prop := small n ∨ ∃ e b : ℕ, n = 4 ^ e * b ∧ core b

private lemma descale (e b : ℕ) (x y z : ℤ) (h : ((4^e*b : ℕ) : ℤ) = q x y z) :
    ∃ u v w : ℤ, (b : ℤ) = q u v w ∧ z = 2^e*w := by
  induction e generalizing x y z with
  | zero => exact ⟨x,y,z,by simpa using h, by ring⟩
  | succ e ih =>
    have h4 : (4 : ℤ) ∣ q x y z := by
      rw [← h, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ']
      exact ⟨4^e*b, by ring⟩
    obtain ⟨x',y',z',rfl,rfl,rfl⟩ := halve_coords h4
    have h' : ((4^e*b : ℕ) : ℤ) = q x' y' z' := by
      norm_num [Nat.cast_mul, Nat.cast_pow, pow_succ', q, norm] at h ⊢
      linarith only [show 4 * (4 ^ e * (b : ℤ)) = 4 * (x' ^ 2 + x' * y' + y' ^ 2 + 2 * z' ^ 2) from by
        linear_combination h]
    obtain ⟨u,v,w,hb,hw⟩ := ih x' y' z' h'
    exact ⟨u,v,w,hb,by rw [hw, pow_succ']; ring⟩

private lemma exclusion_sound {n : ℕ} (hn : excluded n) : ¬ Attainable n := by
  rintro ⟨x,y,z,hq,hz⟩
  rcases hn with h|⟨e,b,rfl,h⟩
  · apply small_excluded (x := x) (y := y) (z := z) _ hq hz
    simpa [small, Finset.mem_insert, Finset.mem_singleton] using h
  · obtain ⟨u,v,w,hb,hw⟩ := descale e b x y z hq
    by_cases hm : b % 16 = 10
    · exact mod16_obstruction hm hb
    · have hw0 : w = 0 := base_excluded_nonzero
        (h.elim Or.inl (fun hb => hb.elim (fun e => Or.inr (Or.inl e)) (fun hb =>
          hb.elim (fun e => Or.inr (Or.inr e)) (fun hc => absurd hc hm)))) hb
      have hdiv := hz.resolve_left (by simp [hw, hw0])
      have hmod : Nat.ModEq 3 (4^e*b) b := by
        simpa using ((show Nat.ModEq 3 4 1 by decide).pow e).mul_right b
      have hbmod : b % 3 = 1 := by
        rcases h with rfl|rfl|rfl|hc <;> first | decide | exact absurd hc hm
      have hh : 3 ∣ 4^e*b := by exact_mod_cast hdiv
      have ht : (4^e*b) % 3 = 0 := Nat.mod_eq_zero_of_dvd hh
      change (4^e*b)%3 = b%3 at hmod
      omega

private lemma scale {n : ℕ} (h : Attainable n) : Attainable (4*n) := by
  rcases h with ⟨x,y,z,he,hz⟩
  refine ⟨2*x,2*y,2*z,?_,?_⟩
  · push_cast
    linear_combination 4 * he
  · rcases hz with hz|hz
    · left
      rw [abs_mul]
      norm_num
      omega
    · right
      exact_mod_cast (dvd_mul_of_dvd_right hz (4 : ℤ))

private lemma special_scale {n : ℕ} (h : small n) : Attainable (4*n) := by
  have hs : n = 2 ∨ n = 5 ∨ n = 14 ∨ n = 23 ∨ n = 38 ∨ n = 230 := by
    simpa [small, Finset.mem_insert, Finset.mem_singleton] using h
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,0,2,by norm_num,Or.inl (by norm_num)⟩
  · exact ⟨2,2,2,by norm_num,Or.inl (by norm_num)⟩
  · exact ⟨4,4,2,by norm_num,Or.inl (by norm_num)⟩
  · exact ⟨8,2,2,by norm_num,Or.inl (by norm_num)⟩
  · exact ⟨12,0,2,by norm_num,Or.inl (by norm_num)⟩
  · exact ⟨28,4,2,by norm_num,Or.inl (by norm_num)⟩

private lemma square_mod_two (x : ℤ) : (x^2) % 2 = x % 2 := by
  conv_lhs => rw [pow_two, Int.mul_emod]
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases hx with hx|hx <;> norm_num [hx]

/-- A representation of 2m by three squares gives an admissible representation of 3m. -/
private lemma three_squares_at_multiple {m : ℕ} {u v w : ℤ}
    (h : 2 * (m : ℤ) = u^2 + v^2 + w^2) : Attainable (3*m) := by
  have hp : (w-u-v) % 2 = 0 := by
    have he : (u^2+v^2+w^2)%2 = 0 := by rw [← h]; omega
    have hu := square_mod_two u
    have hv := square_mod_two v
    have hw := square_mod_two w
    omega
  let z : ℤ := (w-u-v)/2
  refine ⟨u+w,v-u,z,?_,Or.inr (by exact_mod_cast (dvd_mul_right (3 : ℕ) m))⟩
  change ((3*m : ℕ) : ℤ) = q (u+w) (v-u) z
  push_cast
  have hw : w = u+v+2*z := by dsimp [z]; omega
  rw [hw] at h ⊢
  unfold q norm
  nlinarith only [h]

private lemma standard_input_suffices
    (h : ∀ m : ℕ, 0 < m → ¬ 4 ∣ m → m % 16 ≠ 14 →
      ∃ u v w : ℤ, 2 * (m : ℤ) = u^2 + v^2 + w^2)
    {n : ℕ} (hn : 0 < n) (h4 : ¬ 4 ∣ n) (hc : ¬ core n) (h3 : 3 ∣ n) : Attainable n := by
  obtain ⟨m,rfl⟩ := h3
  have hm : m % 16 ≠ 14 := by
    intro hm
    exact hc (Or.inr (Or.inr (Or.inr (by omega))))
  obtain ⟨u,v,w,hw⟩ := h m (by omega) (by omega) hm
  exact three_squares_at_multiple hw

private def signedSquares (n : ℕ) : Prop :=
  ∃ a b c : ℤ, 6 * (n : ℤ) = a^2+b^2+c^2 ∧
    a % 3 = 1 ∧ b % 3 = 1 ∧ c % 3 = 1 ∧ 12 ≤ |a+b+c|

/-- For n not divisible by three the height restriction is precisely an absolute
signed-sum bound in a three-square representation. -/
theorem signed_squares_iff {n : ℕ} (h3 : ¬ 3 ∣ n) :
    signedSquares n ↔ Attainable n := by
  constructor
  · rintro ⟨a,b,c,h,ha,hb,hc,hs⟩
    have hpar : (a+b+c) % 2 = 0 := by
      have hh : (a^2+b^2+c^2)%2 = 0 := by rw [← h]; omega
      have ha' := square_mod_two a
      have hb' := square_mod_two b
      have hc' := square_mod_two c
      omega
    let x := (a-c)/3
    let y := (b-a)/3
    let z := -(a+b+c)/6
    have hx : a-c = 3*x := by dsimp [x]; omega
    have hy : b-a = 3*y := by dsimp [y]; omega
    have hz : -(a+b+c) = 6*z := by dsimp [z]; omega
    refine ⟨x,y,z,?_,Or.inl ?_⟩
    · change (n : ℤ) = q x y z
      rw [show a = x-y-2*z by omega, show b = x+2*y-2*z by omega,
        show c = -(2*x+y+2*z) by omega] at h
      unfold q norm
      nlinarith only [h]
    · have habs : |-(a+b+c)| = |6*z| := congrArg abs hz
      rw [abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 6)] at habs
      omega
  · rintro ⟨x,y,z,h,hz⟩
    have hz2 := hz.resolve_right (fun hd => h3 (by exact_mod_cast hd))
    let a := x-y-2*z
    let b := x+2*y-2*z
    let c := -(2*x+y+2*z)
    have hq : 6 * (n : ℤ) = a^2+b^2+c^2 := by dsimp [a,b,c]; linear_combination 6*h
    have hab : a % 3 = b % 3 := by dsimp [a,b]; omega
    have hac : a % 3 = c % 3 := by dsimp [a,c]; omega
    have hs : 12 ≤ |a+b+c| := by
      have he : a+b+c = -6*z := by dsimp [a,b,c]; ring
      rw [he, abs_mul]
      norm_num
      omega
    have ha0 : a % 3 ≠ 0 := by
      intro ha
      have he1 : a = 3 * (a / 3) := by omega
      have he2 : b = 3 * (b / 3) := by omega
      have he3 : c = 3 * (c / 3) := by omega
      have hd : (9 : ℤ) ∣ 6 * (n : ℤ) := by
        refine ⟨(a/3)^2+(b/3)^2+(c/3)^2, ?_⟩
        calc
          6 * (n : ℤ) = a^2+b^2+c^2 := hq
          _ = (3*(a/3))^2+(3*(b/3))^2+(3*(c/3))^2 := by
            rw [← he1, ← he2, ← he3]
          _ = _ := by ring
      have h' : (3 : ℤ) ∣ (n : ℤ) := by omega
      exact h3 (by exact_mod_cast h')
    by_cases ha : a % 3 = 1
    · exact ⟨a,b,c,hq,ha,by omega,by omega,hs⟩
    · exact ⟨-a,-b,-c,by nlinarith only [hq],by omega,by omega,by omega,by
        rw [show -a + -b + -c = -(a+b+c) by ring, abs_neg]
        exact hs⟩

/-- The usual obstruction of the three-square theorem never occurs in H1. -/
theorem even_input_no_obstruction {m : ℕ} (h4 : ¬ 4 ∣ m) (h16 : m % 16 ≠ 14) :
    ¬ ∃ e k : ℕ, 2*m = 4^e*(8*k+7) := by
  rintro ⟨e,k,he⟩
  cases e with
  | zero => simp at he; omega
  | succ e =>
    cases e with
    | zero => norm_num at he; omega
    | succ e =>
      rw [pow_succ', pow_succ'] at he
      have h16mul : 2*m = 16*(4^e*(8*k+7)) := by linear_combination he
      omega

/-- The even, at-most-once-divisible-by-four special case of the three-square theorem. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → ¬ 4 ∣ m → m % 16 ≠ 14 →
  ∃ u v w : ℤ, 2 * (m : ℤ) = u^2 + v^2 + w^2

def H2 : Prop := ∀ n : ℕ, 0 < n → ¬ 4 ∣ n → ¬ small n → ¬ core n → ¬ 3 ∣ n →
  signedSquares n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a036559.main := by
  intro h1 h2 n hn
  change ¬ Attainable n ↔ excluded n
  refine ⟨?_,exclusion_sound⟩
  have recover : ∀ t : ℕ, 0 < t → ¬ excluded t → Attainable t := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro ht he
      by_cases h4 : 4 ∣ t
      · obtain ⟨b,rfl⟩ := h4
        by_cases hb : small b
        · exact special_scale hb
        · apply scale
          apply ih b (by omega) (by omega)
          rintro (hf|⟨e,c,hb',hc⟩)
          · exact hb hf
          · apply he
            right
            exact ⟨e+1,c,by rw [hb', pow_succ']; ring,hc⟩
      · have hs : ¬ small t := fun hs => he (Or.inl hs)
        have hc : ¬ core t := fun hc => he (Or.inr ⟨0,t,by simp,hc⟩)
        by_cases h3 : 3 ∣ t
        · exact standard_input_suffices h1 ht h4 hc h3
        · exact (signed_squares_iff h3).mp (h2 t ht h4 hs hc h3)
  exact fun ha => by by_contra hh; exact ha (recover n hn hh)

end OMA.R_oeis_a036559_R1
