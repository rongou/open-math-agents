import OMAReductions.R_mo_268590_R2
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.List.Palindrome
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equal-length palindromes in four consecutive bases

Pairing mirror-image digits modulo the square of the base plus one puts
each odd-length palindrome on one of a bounded family of congruence classes.
In four consecutive bases each coefficient tuple selects at most one class
modulo the lcm of the four quadratic moduli. The simultaneous congruences
also give the divisibility q₀q₁q₂q₃ ∣ 130 · lcm(q₀,q₁,q₂,q₃).
The equal-length exclusion above seven digits remains open. The even-length
exclusion below follows @wtho704 (PR 20687) and @PanoramicaSystems (PR 25471).
-/


namespace OMA.R_mo_268590_R2_H1_R2

theorem palindrome_quadratic_fold {R : Type*} [CommRing R] {c D k : ℕ} (root : (c:R)^2 = -1)
    {l : List ℕ} (pal : l.Palindrome) (len : l.length=2*k+1) (digits : ∀ a∈l, a≤D) :
    ∃ t : ℤ, -(k/2:ℕ)*(D:ℤ) ≤ t ∧ t ≤ ((k/2:ℕ)+1:ℤ)*D ∧
      ((Nat.ofDigits c l : ℕ):R) = if k%2=0 then (t:R) else (c:R)*t := by
  induction pal generalizing k with
  | nil => simp at len
  | singleton x =>
    have kz : k=0 := by simp at len;omega
    subst k
    have ub := digits x (by simp)
    exact ⟨x,by simp,by simpa using ub,by simp [Nat.ofDigits]⟩
  | @cons_concat a l hp ih =>
    cases k with
    | zero => simp at len
    | succ k =>
      have inner : l.length=2*k+1 := by simp at len;omega
      obtain ⟨t,tl,tu,ev⟩ := ih inner (fun a ha => digits a (by simp [ha]))
      have ad : (a:ℤ) ≤ D := by exact_mod_cast digits a (by simp)
      have de : 0 ≤ (D:ℤ) := by positivity
      have peel : ((Nat.ofDigits c (a::(l++[a])) : ℕ):R) =
          (c:R)*((Nat.ofDigits c l : ℕ):R)+(a:R)*(1+(c:R)^(2*(k+1))) := by
        rw [Nat.ofDigits_cons,Nat.ofDigits_append,Nat.ofDigits_singleton,inner]
        push_cast
        rw [show 2*(k+1)=2*k+1+1 by omega,pow_succ]
        ring
      rcases Nat.even_or_odd k with evenk | oddk
      · have kp : k%2=0 := Nat.even_iff.mp evenk
        have skew : (k+1)%2 ≠ 0 := by omega
        have half : (k+1)/2=k/2 := by omega
        have powr : (c:R)^(2*(k+1)) = -1 := by
          rw [pow_mul,root]
          exact (Nat.odd_iff.mpr (show (k+1)%2=1 by omega)).neg_one_pow
        refine ⟨t,by simpa only [half] using tl,by simpa only [half] using tu,?_⟩
        rw [if_pos kp] at ev
        rw [peel,if_neg skew,ev,powr]; ring
      · have kn : k%2≠0 := by have := Nat.odd_iff.mp oddk;omega
        have knext : (k+1)%2=0 := by omega
        have half : (k+1)/2=k/2+1 := by omega
        have powr : (c:R)^(2*(k+1)) = 1 := by
          rw [pow_mul,root]
          exact (Nat.even_iff.mpr knext).neg_one_pow
        refine ⟨2*(a:ℤ)-t,?_,?_,?_⟩
        · rw [half, Nat.cast_add,Nat.cast_one]; nlinarith only [tu,Nat.cast_nonneg (α:=ℤ) a]
        · rw [half, Nat.cast_add,Nat.cast_one]; nlinarith only [tl,ad]
        · rw [if_neg kn] at ev
          rw [peel,knext,if_pos rfl,powr,ev]
          push_cast
          linear_combination (t:R)*root

theorem residue {c N k : ℕ} (hb : 2 ≤ c)
    (pal : OMA.S_mo_268590.NontrivPalindrome c N) (len : (c.digits N).length=2*k+1) :
    ∃ t : ℤ, -(k/2:ℕ)*((c:ℤ)-1) ≤ t ∧ t ≤ ((k/2:ℕ)+1:ℤ)*((c:ℤ)-1) ∧
      ((c^2+1:ℕ):ℤ) ∣ (N:ℤ) - (if k%2=0 then t else c*t) := by
  let M := c^2+1
  have zero : (c:ZMod M)^2+1=0 := by exact_mod_cast (ZMod.natCast_self M)
  have zroot : (c:ZMod M)^2 = -1 := eq_neg_of_add_eq_zero_left zero
  obtain ⟨t,lo,hi,eval⟩ := palindrome_quadratic_fold (R:=ZMod M) (D:=c-1) zroot
    (List.Palindrome.of_reverse_eq pal.2) len (fun a ha => Nat.le_pred_of_lt (Nat.digits_lt_base (b:=c) (by omega) ha))
  have one : 1 ≤ c := by omega
  rw [Nat.ofDigits_digits] at eval
  refine ⟨t,by simpa [Nat.cast_sub one] using lo,by simpa [Nat.cast_sub one] using hi,?_⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  split_ifs at * <;> simp_all


/-- A common divisor of two quadratic moduli divides their resultant. -/
theorem resultant {b h d : ℕ} (l : d ∣ b^2+1) (r : d ∣ (b+h)^2+1) :
    d ∣ h*(h^2+4) := by
  have l' : (d:ℤ) ∣ (b:ℤ)^2+1 := by exact_mod_cast l
  have r' : (d:ℤ) ∣ ((b:ℤ)+h)^2+1 := by exact_mod_cast r
  have eqn : (h:ℤ)*(h^2+4) =
      (2*b+3*(h:ℤ))*((b:ℤ)^2+1) - (2*b-(h:ℤ))*(((b:ℤ)+h)^2+1) := by ring
  have z : (d:ℤ) ∣ (h:ℤ)*(h^2+4) := eqn ▸ dvd_sub (dvd_mul_of_dvd_right l' _) (dvd_mul_of_dvd_right r' _)
  exact_mod_cast z

/-- Four and three never divide a square plus one. -/
theorem no_four_three (b : ℕ) : ¬4 ∣ b^2+1 ∧ ¬3 ∣ b^2+1 := by
  constructor
  · intro h
    have red := Nat.mod_eq_zero_of_dvd h
    rw [Nat.add_mod, Nat.pow_mod] at red
    have lim := Nat.mod_lt b (by decide : 0<4)
    interval_cases e : b % 4 <;> simp at red
  · intro h
    have red := Nat.mod_eq_zero_of_dvd h
    rw [Nat.add_mod, Nat.pow_mod] at red
    have lim := Nat.mod_lt b (by decide : 0<3)
    interval_cases e : b % 3 <;> simp at red

theorem gcd_bounds (b : ℕ) :
    (b^2+1).gcd ((b+1)^2+1) ∣ 5 ∧
    (b^2+1).gcd ((b+2)^2+1) ∣ 2 ∧
    (b^2+1).gcd ((b+3)^2+1) ∣ 13 := by
  have h (i : ℕ) := resultant (b:=b) (h:=i) (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  refine ⟨h 1,?_,?_⟩
  · generalize eq : (b^2+1).gcd ((b+2)^2+1) = d
    have dv : d ∣ 16 := eq ▸ h 2
    have lim := Nat.le_of_dvd (by decide : 0<16) dv
    have four : ¬4 ∣ d := fun hd => (no_four_three b).1 (hd.trans (eq ▸ Nat.gcd_dvd_left _ _))
    exact (show ∀ j:Fin 17, j.val ∣16 → ¬4∣j.val → j.val∣2 by decide +kernel) ⟨d,by omega⟩ dv four
  · generalize eq : (b^2+1).gcd ((b+3)^2+1) = d
    have dv : d ∣ 39 := eq ▸ h 3
    have lim := Nat.le_of_dvd (by decide : 0<39) dv
    have three : ¬3 ∣ d := fun hd => (no_four_three b).2 (hd.trans (eq ▸ Nat.gcd_dvd_left _ _))
    exact (show ∀ j:Fin 40, j.val ∣39 → ¬3∣j.val → j.val∣13 by decide +kernel) ⟨d,by omega⟩ dv three


theorem product_bound {a b c d : ℕ} {ab ac ad bc bd cd : ℕ}
    (hab : a.gcd b ∣ ab) (hac : a.gcd c ∣ ac) (had : a.gcd d ∣ ad)
    (hbc : b.gcd c ∣ bc) (hbd : b.gcd d ∣ bd) (hcd : c.gcd d ∣ cd) :
    a*b*c*d ∣ ((ab*cd)*((ac*ad)*(bc*bd)))*((a.lcm b).lcm (c.lcm d)) := by
  have right (x y z : ℕ) : x.gcd (y*z) ∣ x.gcd y * x.gcd z := gcd_mul_dvd_mul_gcd x y z
  have ax : a.gcd (c*d) ∣ ac*ad := (right a c d).trans (mul_dvd_mul hac had)
  have bx : b.gcd (c*d) ∣ bc*bd := (right b c d).trans (mul_dvd_mul hbc hbd)
  have cross : (a*b).gcd (c*d) ∣ (ac*ad)*(bc*bd) := by
    simpa only [Nat.gcd_comm (c*d)] using
      (right (c*d) a b).trans (mul_dvd_mul (by simpa only [Nat.gcd_comm (c*d)] using ax)
                                             (by simpa only [Nat.gcd_comm (c*d)] using bx))
  have lx : (a.lcm b).gcd (c.lcm d) ∣ (ac*ad)*(bc*bd) :=
    (Nat.gcd_dvd_gcd_of_dvd_left _ (Nat.lcm_dvd_mul a b)).trans
      ((Nat.gcd_dvd_gcd_of_dvd_right _ (Nat.lcm_dvd_mul c d)).trans cross)
  have decomposition : a*b*c*d = (a.gcd b * c.gcd d * (a.lcm b).gcd (c.lcm d)) *
      ((a.lcm b).lcm (c.lcm d)) := by
    calc _ = (a.gcd b * a.lcm b)*(c.gcd d * c.lcm d) := by rw [Nat.gcd_mul_lcm,Nat.gcd_mul_lcm]; ring
         _ = (a.gcd b * c.gcd d)*((a.lcm b)*(c.lcm d)) := by ring
         _ = _ := by rw [←Nat.gcd_mul_lcm (a.lcm b) (c.lcm d)];ring
  rw [decomposition]
  exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul hab hcd) lx) dvd_rfl


theorem adjacent_overlap (b : ℕ) :
    (b^2+1).gcd ((b+1)^2+1) ∣ (if b%5=2 then 5 else 1) := by
  obtain ⟨dv,-⟩ := gcd_bounds b
  split_ifs with h
  · exact dv
  have l : (b^2+1).gcd ((b+1)^2+1) ∣ b^2+1 := Nat.gcd_dvd_left _ _
  have r : (b^2+1).gcd ((b+1)^2+1) ∣ (b+1)^2+1 := Nat.gcd_dvd_right _ _
  generalize eq : (b^2+1).gcd ((b+1)^2+1) = d at *
  have cases : d=1 ∨ d=5 := (Nat.dvd_prime (by decide : Nat.Prime 5)).mp dv
  rcases cases with rfl|rfl
  · decide
  have eqn : (b+1)^2+1 = (b^2+1)+(2*b+1) := by ring
  rw [eqn,Nat.dvd_add_iff_right l] at r
  omega

theorem second_overlap (b : ℕ) :
    (b^2+1).gcd ((b+2)^2+1) ∣ (if b%2=1 then 2 else 1) := by
  have dv := (gcd_bounds b).2.1
  split_ifs with h
  · exact dv
  have l : (b^2+1).gcd ((b+2)^2+1) ∣ b^2+1 := Nat.gcd_dvd_left _ _
  generalize eq : (b^2+1).gcd ((b+2)^2+1) = d at *
  rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp dv with rfl|rfl
  · decide
  have even : 2 ∣ b := by omega
  have dl : 2 ∣ b^2 := dvd_pow even (by decide)
  rw [Nat.dvd_add_iff_right dl] at l
  omega

theorem sharp_period_bound (b : ℕ) :
    let q := fun i : ℕ => (b+i)^2+1
    q 0*q 1*q 2*q 3 ∣ 130*((q 0).lcm (q 1)).lcm ((q 2).lcm (q 3)) := by
  dsimp
  have result := product_bound (adjacent_overlap b) (second_overlap b)
    (gcd_bounds b).2.2 (adjacent_overlap (b+1)) (second_overlap (b+1)) (adjacent_overlap (b+2))
  have eq2 : (b+1)%2=(b%2+1)%2 := Nat.add_mod b 1 2
  have eq5 : (b+1)%5=(b%5+1)%5 := Nat.add_mod b 1 5
  have eq5' : (b+2)%5=(b%5+2)%5 := Nat.add_mod b 2 5
  have bound : ((if b%5=2 then 5 else 1)*(if (b+2)%5=2 then 5 else 1))*
      (((if b%2=1 then 2 else 1)*13)*((if (b+1)%5=2 then 5 else 1)*(if (b+1)%2=1 then 2 else 1))) ∣ 130 := by
    rw [eq2,eq5,eq5']
    have bnd₂ := Nat.mod_lt b (by decide : 0<2)
    have bnd₅ := Nat.mod_lt b (by decide : 0<5)
    interval_cases b%2 <;> interval_cases b%5 <;> decide
  simpa only [Nat.add_assoc] using result.trans (mul_dvd_mul bound dvd_rfl)


/-- Base 5 attains the universal overlap factor 130. -/
theorem period_ratio_at_five :
    26*37*50*65 = 130*((26:ℕ).lcm 37).lcm ((50:ℕ).lcm 65) := by decide +kernel

open OMA.S_mo_268590
/-- Fixed local residues select at most one representative in the combined period. -/
theorem representative_unique {q : Fin 4 → ℕ} {phase : Fin 4 → ℤ} {u v : ℕ}
    (hu : u < ((q 0).lcm (q 1)).lcm ((q 2).lcm (q 3)))
    (hv : v < ((q 0).lcm (q 1)).lcm ((q 2).lcm (q 3)))
    (h₁ : ∀ i, (q i:ℤ) ∣ (u:ℤ)-phase i)
    (h₂ : ∀ i, (q i:ℤ) ∣ (v:ℤ)-phase i) : u=v := by
  have each (i : Fin 4) : Nat.ModEq (q i) u v := by
    apply Nat.modEq_iff_dvd.mpr
    have step : (v:ℤ)-u = ((v:ℤ)-phase i)-((u:ℤ)-phase i) := by ring
    rw [step]
    exact dvd_sub (h₂ i) (h₁ i)
  have allFour := Nat.mod_lcm (Nat.mod_lcm (each 0) (each 1)) (Nat.mod_lcm (each 2) (each 3))
  change u % _ = v % _ at allFour
  simpa only [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] using allFour

-- The parity argument is adapted from @wtho704's reduction, PR 20687.
private lemma even_palindrome_dvd_succ {b N : ℕ} (h : NontrivPalindrome b N)
    (he : Even (Nat.digits b N).length) : b + 1 ∣ N := by
  let dig := (Nat.digits b N).map (fun d : ℕ => (d : ℤ))
  have hp : dig.Palindrome := (List.Palindrome.of_reverse_eq h.2).map _
  have he' : Even dig.length := by simpa [dig] using he
  have hdiv : ((b + 1 : ℕ) : ℤ) ∣ (b : ℤ) - (-1) := ⟨1, by push_cast; ring⟩
  rw [Nat.dvd_iff_dvd_ofDigits (b + 1) b (-1) hdiv, Nat.ofDigits_neg_one]
  refine ⟨0, (show dig.alternatingSum = 0 from ?_)⟩
  have hrev := dig.alternatingSum_reverse
  rw [hp.reverse_eq, pow_succ', he'.neg_one_pow, mul_one, neg_one_zsmul] at hrev
  exact eq_zero_of_neg_eq hrev.symm

private lemma palindrome_ne_zero {b N : ℕ} (h : NontrivPalindrome b N) : N ≠ 0 := by
  intro hN
  simpa [hN] using h.1

private lemma odd_length_of_next_palindrome {b N : ℕ} (hb : 2 ≤ b)
    (h : NontrivPalindrome b N) (hnext : NontrivPalindrome (b + 1) N) :
    Odd (Nat.digits b N).length := by
  rcases Nat.even_or_odd (Nat.digits b N).length with he | ho
  · exfalso
    have hdiv := even_palindrome_dvd_succ h he
    have hn := palindrome_ne_zero hnext
    have hhead : (Nat.digits (b + 1) N).head! = 0 := by
      rw [Nat.head!_digits (by omega : b + 1 ≠ 1), Nat.mod_eq_zero_of_dvd hdiv]
    have hlast := congrArg List.head? hnext.2
    rw [List.head?_reverse, List.getLast?_eq_some_getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hn)] at hlast
    exact Nat.getLast_digit_ne_zero (b + 1) hn ((List.head!_of_head? hlast.symm).symm.trans hhead)
  · exact ho



/-- The finite-length structural case. Veselovac, On Consecutive Palindromes,
Theorem 2.18 and the discussion following Conjecture 2.19 classify the
three-base regular families of these lengths and exclude a fourth base.
See https://repozitorij.mathos.hr/theses/mathos%3A487/show-file/0, pp. 19–24. -/
def H1 : Prop :=
  ∀ N b k : ℕ, 2 ≤ b → 1 ≤ k → k ≤ 3 →
    (∀ i < 4, (Nat.digits (b+i) N).length = 2*k+1) →
    ¬ ∀ i < 4, NontrivPalindrome (b+i) N

/-- For each four-tuple of bounded signed digit sums, the simultaneous residues
fix at most one w in an lcm period. Search that progression only in the common
digit-length interval. -/
def H2 : Prop :=
  ∀ b k : ℕ, 2 ≤ b → 4 ≤ k →
    let q : Fin 4 → ℕ := fun i => (b+i.val)^2+1
    let period := ((q 0).lcm (q 1)).lcm ((q 2).lcm (q 3))
    ∀ (t : Fin 4 → ℤ) (w z : ℕ), w < period →
      (∀ i, let c : ℤ := ↑(b+i.val);
            -(k/2:ℕ)*(c-1) ≤ t i ∧ t i ≤ ((k/2:ℕ)+1:ℤ)*(c-1) ∧
              (q i:ℤ) ∣ (w:ℤ) - (if k%2=0 then t i else c*t i)) →
      (b+3)^(2*k) ≤ w+period*z → w+period*z < b^(2*k+1) →
      ¬ ∀ i < 4, NontrivPalindrome (b+i) (w+period*z)

theorem main : H1 → H2 → OMA.R_mo_268590_R2.H1 := by
  intro short long N b hb lengths pals
  have p₀ : NontrivPalindrome b N := by simpa using pals 0 (by decide)
  obtain ⟨k,len⟩ := odd_length_of_next_palindrome hb p₀ (pals 1 (by decide))
  have uniform (i : ℕ) (hi : i<4) : ((b+i).digits N).length=2*k+1 :=
    (lengths i hi).trans len
  by_cases hk : k≤3
  · exact short N b k hb (by have := p₀.1; omega) hk uniform pals
  let q : Fin 4 → ℕ := fun i => (b+i.val)^2+1
  let M := ((q 0).lcm (q 1)).lcm ((q 2).lcm (q 3))
  have pos (i : Fin 4) : 0 < q i := by dsimp [q];omega
  have posM : 0 < M := Nat.lcm_pos (Nat.lcm_pos (pos 0) (pos 1)) (Nat.lcm_pos (pos 2) (pos 3))
  have qdvd (i : Fin 4) : q i ∣ M := by
    fin_cases i
    · exact (Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _)
    · exact (Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _)
    · exact (Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _)
    · exact (Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _)
  have localCoeffs (i : Fin 4) := residue
    (show 2≤b+i.val by omega) (pals i.val i.isLt) (uniform i.val i.isLt)
  choose t hlow hhigh hphase using localCoeffs
  have zsplit : N%M+M*(N/M)=N := Nat.mod_add_div N M
  apply long b k hb (by omega) t (N%M) (N/M) (Nat.mod_lt _ posM)
  · intro i
    refine ⟨hlow i,hhigh i,?_⟩
    have eqm : Nat.ModEq M (N%M) N := by simp [Nat.ModEq]
    have dif := ((eqm.of_dvd (qdvd i)).dvd)
    let v : ℤ := if k%2=0 then t i else ↑(b+i.val)*t i
    change (q i:ℤ) ∣ (N%M:ℕ)-v
    have e : ((N%M:ℕ):ℤ)-v = ((N:ℤ)-v)-((N:ℤ)-(N%M:ℕ)) := by ring
    rw [e]
    exact dvd_sub (hphase i) dif
  · rw [zsplit]
    exact (Nat.lt_digits_length_iff (by omega : 1<b+3) N).mp (by rw [uniform 3 (by decide)];omega)
  · rw [zsplit]
    exact (Nat.digits_length_le_iff (by omega : 1<b) N).mp (by rw [len])
  · change ∀ i < 4, NontrivPalindrome (b+i) (N%M+M*(N/M))
    rwa [zsplit]

end OMA.R_mo_268590_R2_H1_R2
