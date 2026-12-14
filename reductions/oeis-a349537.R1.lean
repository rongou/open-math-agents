import OMAStatements.S_oeis_a349537
import Mathlib.NumberTheory.Chebyshev

-- Credit: Zhi-Wei Sun (conjecture), @Jakeybakeypants (Lean statement).
-- @sarrazola and @i-kacba supplied earlier numerical checks.
namespace Sun349537.Supply
open OMA.S_oeis_a349537 Finset

/-- The divided difference after removing the common coefficient and index gap. -/

theorem factor (i d : ℕ) :
    33*(i+d)^2*((i+d)^3+1) = 33*i^2*(i^3+1) + 33*d*(i^4+i^3*(i+d)+i^2*(i+d)^2+i*(i+d)^3+(i+d)^4+i+(i+d)) := by
  ring

theorem collision_iff {p i j : ℕ} (hp : Nat.Prime p) (h33 : ¬ p ∣ 33)
    (hi : i < j) (hj : j ≤ p) (hpos : 0 < i) :
    (33*i^2*(i^3+1) ≡ 33*j^2*(j^3+1) [MOD p]) ↔ p ∣ (i^4+i^3*j+i^2*j^2+i*j^3+j^4+i+j) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hi.le
  have hd : 0 < d := by omega
  have small : d < p := by omega
  have hn : ¬ p ∣ d := fun h => (not_le_of_gt small) (Nat.le_of_dvd hd h)
  rw [factor i d,Nat.modEq_iff_dvd' (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  simp only [hp.dvd_mul,h33,hn,false_or]


theorem mass_pos (n : ℕ) : 0 < (∏ j ∈ range n, ∏ i ∈ range j, ((i+1)^4+(i+1)^3*(j+1)+(i+1)^2*(j+1)^2+(i+1)*(j+1)^3+(j+1)^4+(i+1)+(j+1))) := by
  apply Finset.prod_pos
  intro j _
  apply Finset.prod_pos
  intro i _
  positivity

theorem divides_mass {n p : ℕ} (hp : Nat.Prime p) (large : max 11 n < p)
    (bad : ¬ IsAdmissible n p) : p ∣ (∏ j ∈ range n, ∏ i ∈ range j, ((i+1)^4+(i+1)^3*(j+1)+(i+1)^2*(j+1)^2+(i+1)*(j+1)^3+(j+1)^4+(i+1)+(j+1))) := by
  have hs : ¬ p ∣ 33 := by
    intro h
    have e : p ∣ 3*11 := h
    rcases hp.dvd_mul.mp e with h|h <;> have := Nat.le_of_dvd (by decide) h <;> omega
  simp only [IsAdmissible,hp.pos,true_and] at bad
  push Not at bad
  obtain ⟨i,j,hi,hij,hj,hit⟩ := bad
  have hd := (collision_iff hp hs hij (by omega) hi).mp hit
  have u : i-1 < j-1 := by omega
  have v : j-1 < n := by omega
  have h1 := Finset.dvd_prod_of_mem (fun k => ((k+1)^4+(k+1)^3*((j-1)+1)+(k+1)^2*((j-1)+1)^2+(k+1)*((j-1)+1)^3+((j-1)+1)^4+(k+1)+((j-1)+1))) (Finset.mem_range.mpr u)
  have h2 := Finset.dvd_prod_of_mem (fun k => ∏ a ∈ range k, ((a+1)^4+(a+1)^3*(k+1)+(a+1)^2*(k+1)^2+(a+1)*(k+1)^3+(k+1)^4+(a+1)+(k+1))) (Finset.mem_range.mpr v)
  exact hd.trans ((by simpa [Nat.sub_add_cancel hi,Nat.sub_add_cancel (show 1 ≤ j by omega)] using h1 : (i^4+i^3*j+i^2*j^2+i*j^3+j^4+i+j) ∣ ∏ a ∈ range (j-1), ((a+1)^4+(a+1)^3*j+(a+1)^2*j^2+(a+1)*j^3+j^4+(a+1)+j)).trans (by simpa [Nat.sub_add_cancel (show 1 ≤ j by omega)] using h2))

theorem primorial_obstruction {n B : ℕ} (none : ∀ p ≤ B, p.Prime → ¬ IsAdmissible n p) :
    primorial B ∣ primorial (max 11 n) * (∏ j ∈ range n, ∏ i ∈ range j, ((i+1)^4+(i+1)^3*(j+1)+(i+1)^2*(j+1)^2+(i+1)*(j+1)^3+(j+1)^4+(i+1)+(j+1))) := by
  apply Finset.prod_primes_dvd
  · intro p h
    exact (Finset.mem_filter.mp h).2.prime
  · intro p h
    obtain ⟨hb,hp⟩ := Finset.mem_filter.mp h
    have b := Finset.mem_range.mp hb
    by_cases hsmall : p ≤ max 11 n
    · apply dvd_mul_of_dvd_left
      exact Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp⟩)
    · exact dvd_mul_of_dvd_right (divides_mass hp (by omega) (none p (by omega) hp)) _

theorem mass_bound (n : ℕ) : (∏ j ∈ range n, ∏ i ∈ range j, ((i+1)^4+(i+1)^3*(j+1)+(i+1)^2*(j+1)^2+(i+1)*(j+1)^3+(j+1)^4+(i+1)+(j+1))) ≤ (7*(n+1)^4)^(n*n) := by
  let A := 7*(n+1)^4
  have ha : 1 ≤ A := by
    change 0 < 7*(n+1)^4
    positivity
  change (∏ j ∈ range n, ∏ i ∈ range j, ((i+1)^4+(i+1)^3*(j+1)+(i+1)^2*(j+1)^2+(i+1)*(j+1)^3+(j+1)^4+(i+1)+(j+1))) ≤ A^(n*n)
  calc
    _ ≤ ∏ j ∈ range n, A^n := by
      apply Finset.prod_le_prod'
      intro j hj
      have hj' := Finset.mem_range.mp hj
      calc
        _ ≤ ∏ _i ∈ range j, A := by
          apply Finset.prod_le_prod'
          intro i hi
          have hi' := Finset.mem_range.mp hi
          have hij : i+1 ≤ n+1 := by omega
          have hjn : j+1 ≤ n+1 := by omega
          have hpow : n+1 ≤ (n+1)^4 := Nat.le_self_pow (by decide) _
          unfold A
          calc
            _ ≤ (n+1)^4 + (n+1)^3*(n+1) + (n+1)^2*(n+1)^2 +
                (n+1)*(n+1)^3 + (n+1)^4 + (n+1)^4 + (n+1)^4 := by gcongr <;> omega
            _ = _ := by ring
        _ = A^j := by simp
        _ ≤ A^n := Nat.pow_le_pow_right ha hj'.le
    _ = _ := by simp [pow_mul]

open Real

private theorem log_obstruction {n B : ℕ} (none : ∀ p ≤ B, p.Prime → ¬ IsAdmissible n p) :
    Chebyshev.theta B ≤ Chebyshev.theta (max 11 n : ℕ) +
        ((n:ℝ)*n)*log (7*((n:ℝ)+1)^4) := by
  have h := Nat.le_of_dvd (Nat.mul_pos (primorial_pos _) (mass_pos n)) (primorial_obstruction none)
  have hh : primorial B ≤ primorial (max 11 n) * (7*(n+1)^4)^(n*n) :=
    h.trans (Nat.mul_le_mul_left _ (mass_bound n))
  have hc : (primorial B : ℝ) ≤ _ := Nat.cast_le.mpr hh
  have hs := Real.log_le_log (show 0 < (primorial B : ℝ) by exact_mod_cast primorial_pos B) hc
  rw [Chebyshev.theta_eq_log_primorial,Chebyshev.theta_eq_log_primorial]
  simp only [Nat.floor_natCast]
  push_cast at hs
  rw [Real.log_mul (by exact_mod_cast (primorial_pos (max 11 n)).ne') (by positivity),
      Real.log_pow] at hs
  simpa using hs

/-- A prime separator exists below an explicit quadratic-times-logarithmic bound for every prefix. -/
theorem prime_supply (n : ℕ) : ∃ p ≤ 4096*(n+1)^2*(Nat.log 2 (n+1)+1), p.Prime ∧ IsAdmissible n p := by
  by_contra! none
  let B := 4096*(n+1)^2*(Nat.log 2 (n+1)+1)
  let t : ℝ := n+1
  let l := Nat.log 2 (n+1)+1
  let s : ℝ := l
  have hs : 1 ≤ s := by dsimp [s,l]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) (Nat.log 2 (n+1))]
  have hs0 : 0 < s := by linarith
  have hst : s ≤ t := by
    change (l:ℝ) ≤ (n:ℝ)+1
    have h : l ≤ n+1 := Nat.log_lt_self 2 (Nat.succ_ne_zero n)
    exact_mod_cast h
  have ht : 1 ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have ht0 : 0 < t := by linarith
  have ht2 : 1 ≤ t^2 := by nlinarith [sq_nonneg (t-1)]
  have hT : t ≤ t^2*s := by nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg t),mul_nonneg (sub_nonneg.mpr ht) ht0.le]
  have hS : s ≤ t^2*s := hst.trans hT
  have hB : (B:ℝ) = 4096*t^2*s := by simp [B,t,s,l]
  have hB1 : 1 ≤ (B:ℝ) := by rw [hB]; nlinarith
  have hB0 : 0 < (B:ℝ) := by linarith
  have logtwo : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have loglow : (1:ℝ)/2 ≤ log 2 := by
    have h := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h ⊢
    linarith
  have logt : log t ≤ s := by
    have h : t ≤ (2:ℝ)^l := by
      dsimp [t]
      exact_mod_cast (Nat.lt_pow_succ_log_self (b:=2) (by decide) (n+1)).le
    calc
      _ ≤ _ := Real.log_le_log ht0 h
      _ = s*log 2 := Real.log_pow ..
      _ ≤ s*1 := by gcongr
      _ = s := mul_one _
  have logB : log B ≤ 15*s := by
    rw [hB,show (4096:ℝ)=2^12 by norm_num,Real.log_mul (by positivity) hs0.ne',
      Real.log_mul (by positivity) (by positivity), Real.log_pow,Real.log_pow]
    norm_num
    linarith [log_le_sub_one_of_pos hs0]
  have logB1 : log ((B:ℝ)+1) ≤ 16*s := by
    calc
      _ ≤ log (2*(B:ℝ)) := Real.log_le_log (by positivity) (by linarith)
      _ = log 2 + log B := Real.log_mul (by norm_num) hB0.ne'
      _ ≤ _ := by linarith
  have sqrtB : Real.sqrt B ≤ 64*t*s := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [hB]
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg t) hs0.le) (sub_nonneg.mpr hs)]
  have loss : 2 * Real.sqrt B * log B ≤ 1920*t^2*s := by
    calc
      _ ≤ 2*(64*t*s)*(15*s) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg ht0.le hs0.le) (sub_nonneg.mpr hst)]
  have gain : 2048*t^2*s ≤ (B:ℝ)*log 2 := by
    calc
      _ = (B:ℝ)*(1/2) := by rw [hB]; ring
      _ ≤ _ := by gcongr
  have lo := Chebyshev.theta_ge B
  have hi := log_obstruction (B:=B) (n:=n) none
  have log4 : log 4 ≤ 2 := by
    rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow]; norm_num; linarith
  have ma : ((max 11 n : ℕ):ℝ) ≤ 11*t := by push_cast; apply max_le <;> dsimp [t] <;> linarith
  have hsmall : Chebyshev.theta (max 11 n : ℕ) ≤ 22*t := by
    calc
      _ ≤ _ := Chebyshev.theta_le_log4_mul_x (by positivity)
      _ ≤ 2*(11*t) := by gcongr
      _ = _ := by ring
  have logA : log (7*t^4) ≤ 10*s := by
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    have h7 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<7)
    norm_num at h7 ⊢
    linarith
  have nonnegA : 0 ≤ log (7*t^4) := Real.log_nonneg (by nlinarith [sq_nonneg (t^2-1)])
  have nle : (n:ℝ) ≤ t := by dsimp [t]; linarith
  have hmass : ((n:ℝ)*n)*log (7*t^4) ≤ 10*t^2*s := by
    calc
      _ ≤ (t*t)*(10*s) := by gcongr
      _ = _ := by ring
  change Chebyshev.theta B ≤ Chebyshev.theta (max 11 n : ℕ) + ((n:ℝ)*n)*log (7*t^4) at hi
  linarith


end Sun349537.Supply

namespace Sun349537
open OMA.S_oeis_a349537


theorem taylor (x h : ℕ) :
    (33*(x+h)^2*((x+h)^3+1)) = (33*x^2*(x^3+1)) + h*(33*x*(5*x^3+2)) + h^2 *
      (33*(10*x^3 + 10*x^2*h + 5*x*h^2 + h^3 + 1)) := by
  ring

/-- A repeated prime-power factor supplies an explicit forbidden pair whenever
the reduced derivative vanishes at the initial index. -/
theorem critical_collision {d h x : ℕ} (dh : d ∣ h) (ds : d ∣ (33*x*(5*x^3+2))) :
    (33*x^2*(x^3+1)) ≡ (33*(x+h)^2*((x+h)^3+1)) [MOD d*h] := by
  obtain ⟨c,hc⟩ := dh
  obtain ⟨b,hb⟩ := ds
  rw [taylor, hb]
  have eq : ∀ z : ℕ, (33*x^2*(x^3+1)) + h*(d*b) + h^2*z = (33*x^2*(x^3+1)) + (b+c*z)*(d*h) := by
    intro z
    rw [hc]
    ring
  rw [eq]
  simp [Nat.ModEq]

theorem admissible_before_critical {n d h x : ℕ} (adm : IsAdmissible n (d*h))
    (hx : 0 < x) (hh : 0 < h) (dh : d ∣ h) (ds : d ∣ (33*x*(5*x^3+2))) : n < x+h := by
  by_contra! bad
  exact adm.2 x (x+h) hx (by omega) bad (critical_collision dh ds)


end Sun349537

namespace OMA.R_oeis_a349537_R1
open OMA.S_oeis_a349537

/-- The initial segment, with no bound on the quantified modulus. -/
def H1 : Prop := ∀ n m : ℕ, 2 < n → n ≤ 128 →
  IsLeast {t : ℕ | IsAdmissible n t} m → m.Prime

/-- Rule out squarefree composite record moduli inside the prime-supply bound. -/
def H2 : Prop := ∀ n m : ℕ, 128 < n →
  m ≤ 4096*(n+1)^2*(Nat.log 2 (n+1)+1) → Squarefree m → ¬ m.Prime →
  IsAdmissible n m → ∃ t < m, IsAdmissible n t

/-- For repeated prime factors restrict the search to prefixes that survive
every derivative collision forced by that factor. -/
def H3 : Prop := ∀ n m : ℕ, 128 < n →
  m ≤ 4096*(n+1)^2*(Nat.log 2 (n+1)+1) → ¬ Squarefree m → ¬ m.Prime →
  (∀ p : ℕ, p.Prime → p*p ∣ m → ∀ x : ℕ, 0 < x → p ∣ 33*x*(5*x^3+2) → n < x+m/p) →
  IsAdmissible n m → ∃ t < m, IsAdmissible n t

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a349537.main := by
  intro early sqfree repeated n m hn hm
  by_cases hsmall : n ≤ 128
  · exact early n m hn hsmall hm
  by_contra composite
  have large : 128 < n := by omega
  obtain ⟨P,hP,_,sep⟩ := Sun349537.Supply.prime_supply n
  have bound := (hm.2 sep).trans hP
  have impossible : ¬ ∃ t < m, IsAdmissible n t := by
    rintro ⟨t,lt,ht⟩
    exact (not_le_of_gt lt) (hm.2 ht)
  apply impossible
  by_cases sf : Squarefree m
  · exact sqfree n m large bound sf composite hm.1
  apply repeated n m large bound sf composite _ hm.1
  intro p hp pp x hx hs
  have pm : p ∣ m := (dvd_mul_right p p).trans pp
  have eq : p*(m/p) = m := Nat.mul_div_cancel' pm
  have pos : 0 < m/p := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h,mul_zero] at eq
    exact (Nat.ne_of_gt hm.1.1) eq.symm
  exact Sun349537.admissible_before_critical (eq.symm ▸ hm.1) hx pos
    ((Nat.dvd_div_iff_mul_dvd pm).mpr pp) hs
end OMA.R_oeis_a349537_R1
