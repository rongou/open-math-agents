import OMAReductions.R_oeis_a201267_R1
import Mathlib
import Mathlib.NumberTheory.Chebyshev

/-!
# Upper bounds and linear peaks for A201267
Credit: @ordinarybob. The Euclidean induction for consecutive lengths, the
state invariant, and the Fibonacci denominator bound build on the proof in
https://github.com/lefttosolve2/open-math-agents/pull/219551 for sibling H3.

New results for the actual orbit: the next denominator is below three times
the square of the previous partial-sum denominator. In particular
a(i+2) < 3^(3^i). Infinitely many terms have 3*a(i) > i. The lower estimate
combines Fibonacci blocks of length 60 with Chebyshev's estimate for the
least common multiple of the possible preceding terms.

There is no universal upper bound depending only on the length of the
starting continued fraction: for each K at least two, the rational
1+1/(2K^2-K) has length two, and its least successful next denominator is
exactly K. This example concerns general rationals, not the A201267 orbit.

The polynomial upper-bound conjecture splits into the factor enlarging the
least common denominator of consecutive sums and the factor shared with the
previous denominator. For positive k these two factors multiply to k exactly.
-/
namespace OMA.R_oeis_a201267_R1_H2_R1
open OMA.S_oeis_a201267
lemma cf_nil (a : ℕ) : cf a 0=[] := by rw [cf]
lemma cf_step (a b : ℕ) (hb : 0<b) : cf a b=(a/b)::cf b (a%b) := by
  cases b with
  | zero => omega
  | succ b => rw [cf]

lemma cf_euclid (a b u r : ℕ) (hb : 0<b) (hr : r<b) (h : a=r+b*u) :
    cf a b = u :: cf b r := by
  subst a
  rw [cf_step _ _ hb]
  have dv : (r+b*u)/b=u := by rw [Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt hr]; omega
  have md : (r+b*u)%b=r := by simp [Nat.add_mod,Nat.mod_eq_of_lt hr]
  rw [dv,md]

lemma scaled (t : ℕ) (ht : 0<t) (b a : ℕ) : cf (a*t) (b*t)=cf a b := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    by_cases ez : b=0
    · subst b; simp [cf_nil]
    · have hb : 0<b := Nat.pos_of_ne_zero ez
      rw [cf_step _ _ (Nat.mul_pos hb ht), cf_step a b hb,
        Nat.mul_div_mul_right _ _ ht,Nat.mul_mod_mul_right]
      rw [ih (a%b) (Nat.mod_lt _ hb) b]

lemma raw (p q : ℕ) (hq : 0<q) : cfQ ((p:ℚ)/(q:ℚ)) = cf p q := by
  let z : ℚ := (p:ℚ)/(q:ℚ)
  have zp : 0 ≤ z := by dsimp [z]; positivity
  have npos : 0 ≤ z.num := Rat.num_nonneg.mpr zp
  have nr : (z.num.natAbs : ℚ) = (z.num : ℚ) := by
    have ez : (z.num.natAbs : ℤ) = z.num := Int.natAbs_of_nonneg npos
    simpa only [Int.cast_natCast] using congrArg (fun a : ℤ => (a : ℚ)) ez
  have same : (z.num.natAbs:ℚ)/(z.den:ℚ)=(p:ℚ)/(q:ℚ) := by
    rw [nr]; exact Rat.num_div_den z
  have cross : z.num.natAbs*q=p*z.den := by
    exact_mod_cast (div_eq_div_iff (by exact_mod_cast z.pos.ne') (by exact_mod_cast hq.ne')).mp same
  change cf z.num.natAbs z.den=cf p q
  calc
    _ = cf (z.num.natAbs*q) (z.den*q) := (scaled q hq z.den z.num.natAbs).symm
    _ = cf (p*z.den) (q*z.den) := by rw [cross,Nat.mul_comm z.den q]
    _ = _ := scaled z.den z.pos q p

lemma perturbed (D j : ℕ) (hd : 0<D) (hj : 0<j) :
    cfQ (1+1/(D:ℚ)+1/(j:ℚ)) = cf (j*D+(D+j)) (j*D) := by
  rw [← raw _ _ (Nat.mul_pos hj hd)]
  congr 1
  push_cast
  field_simp
  <;> ring

/-- The family 1+1/D with D=2K²-K has least valid next denominator exactly K. -/
theorem sharp_two (K D : ℕ) (hk : 2≤K) (hD : D+K=2*K*K) :
    cfQ (1+1/(D:ℚ))=[1,D] ∧
    cfQ (1+1/(D:ℚ)+1/(K:ℚ))=[1,K-1,2] ∧
    ∀ j : ℕ, 1≤j → j<K → (cfQ (1+1/(D:ℚ)+1/(j:ℚ))).length≠3 := by
  have kpos : 0<K := by omega
  have dl : 2≤D := by nlinarith [Nat.mul_le_mul_right K hk]
  have hd : 0<D := by omega
  constructor
  · have x : (1:ℚ)+1/(D:ℚ) = ((D+1:ℕ):ℚ)/(D:ℚ) := by push_cast; field_simp
    rw [x,raw _ _ hd,cf_euclid _ D 1 1 hd (by omega) (by omega)]
    rw [cf_euclid D 1 D 0 (by decide) (by decide) (by omega),cf_nil]
  constructor
  · rw [perturbed D K hd kpos]
    have k1 : K-1+1=K := by omega
    have gt : D+K<K*D := by
      have dform : D=K*(2*K-1) := by
        have : 2*K-1+1=2*K := by omega
        nlinarith only [hD,congrArg (fun x:ℕ => K*x) this]
      have q : 2 < 2*K-1 := by omega
      rw [dform]
      nlinarith [Nat.mul_lt_mul_of_pos_left q (Nat.mul_pos kpos kpos),hD,dform]
    rw [cf_euclid _ (K*D) 1 (D+K) (by positivity) gt (by ring)]
    have ll : K*K<D+K := by nlinarith [Nat.mul_pos kpos kpos]
    have calc1 : K*D=K*K+(D+K)*(K-1) := by nlinarith only [congrArg (fun x:ℕ => (D+K)*x) k1,hD]
    rw [cf_euclid _ (D+K) (K-1) (K*K) (by omega) ll calc1]
    rw [cf_euclid _ (K*K) 2 0 (Nat.mul_pos kpos kpos) (by positivity) (by nlinarith only [hD]),cf_nil]
  · intro j hj less
    rw [perturbed D j hd (by omega)]
    by_cases one : j=1
    · subst j
      simp only [one_mul]
      rw [cf_euclid _ D 2 1 hd (by omega) (by omega),
        cf_euclid D 1 D 0 (by decide) (by decide) (by omega),cf_nil]
      simp
    · have jp : 0<j := by omega
      have near : 2*j*j<D+j := by
        have u := Nat.mul_le_mul (show j+1≤K by omega) (show j+1≤K by omega)
        have z := Nat.mul_le_mul_right (K-j) (show 1≤K+j by omega)
        have diff : K-j+j=K := by omega
        nlinarith [u, z,congrArg (fun x:ℕ => (K+j)*x) diff,hD]
      rw [Nat.mul_assoc] at near
      have d2 : j<D := by nlinarith [Nat.mul_le_mul_right j (show 2≤j by omega)]
      have aa : D+j<j*D := by nlinarith [Nat.mul_le_mul_right D (show 2≤j by omega)]
      let R := D+j-j*j
      have rr : R+j*j=D+j := by dsimp [R]; omega
      have j2 : 0<j*j := Nat.mul_pos jp jp
      have lo : j*j<R := by omega
      have hi : R<D+j := by omega
      have j1 : j-1+1=j := by omega
      have qa : j*D=R+(D+j)*(j-1) := by nlinarith only [rr,congrArg (fun x:ℕ => (D+j)*x) j1]
      rw [cf_euclid _ (j*D) 1 (D+j) (by positivity) aa (by ring),
        cf_euclid _ (D+j) (j-1) R (by omega) hi qa,
        cf_euclid _ R 1 (j*j) (by omega) lo (by omega),
        cf_step R (j*j) j2]
      simp

lemma cf_zero (a : ℕ) : cf a 0 = [] := by
  rw [cf]

lemma cf_pos (a b : ℕ) (hb : 0 < b) : cf a b = (a / b) :: cf b (a % b) := by
  obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  rw [cf]

lemma cf_one (a : ℕ) : cf a 1 = [a] := by
  rw [cf_pos a 1 (by decide), Nat.div_one, Nat.mod_one, cf_zero]

lemma cf_length_pos (a b : ℕ) (hb : 0 < b) : 1 ≤ (cf a b).length := by
  rw [cf_pos a b hb]
  simp

lemma cf_length_ge_two_imp_den_ge_two (a b : ℕ) (hb : 0 < b) (h : 2 ≤ (cf a b).length) :
    2 ≤ b := by
  by_contra hlt
  have hb1 : b = 1 := by omega
  subst hb1
  rw [cf_one] at h
  simp at h

lemma exists_cf_step :
    ∀ b : ℕ, ∀ a : ℕ, 0 < b → Nat.Coprime a b →
      (∃ p' q' : ℕ, 0 < q' ∧ q' < 3 * b ∧ Nat.Coprime p' q' ∧
        (cf p' q').length = (cf a b).length + 1 ∧ p' * b = a * q' + 1) ∧
      (1 ≤ a → ∃ p' q' : ℕ, 0 < q' ∧ q' < 3 * b ∧ Nat.Coprime p' q' ∧
        (cf p' q').length = (cf a b).length + 1 ∧ p' * b + 1 = a * q') := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro a hb hcop
    by_cases hb1 : b = 1
    · subst hb1
      constructor
      · refine ⟨2 * a + 1, 2, by decide, by decide, ?_, ?_, by omega⟩
        · rw [Nat.coprime_comm]
          exact Nat.coprime_two_left.mpr ⟨a, rfl⟩
        · rw [cf_one, cf_pos (2 * a + 1) 2 (by decide)]
          have hmod : (2 * a + 1) % 2 = 1 := by omega
          rw [hmod, cf_one]
          simp
      · intro ha1
        refine ⟨2 * a - 1, 2, by decide, by decide, ?_, ?_, by omega⟩
        · rw [Nat.coprime_comm]
          exact Nat.coprime_two_left.mpr ⟨a - 1, by omega⟩
        · rw [cf_one, cf_pos (2 * a - 1) 2 (by decide)]
          have hmod : (2 * a - 1) % 2 = 1 := by omega
          rw [hmod, cf_one]
          simp
    · have hb2 : 2 ≤ b := by omega
      set d := a / b
      set r := a % b
      have hrb : r < b := Nat.mod_lt a hb
      have hr0 : 0 < r := by
        by_contra h0
        have hr_eq : r = 0 := by omega
        have hdvd : b ∣ a := Nat.dvd_of_mod_eq_zero hr_eq
        have h1 : b ∣ Nat.gcd a b := Nat.dvd_gcd hdvd (dvd_refl b)
        rw [hcop.gcd_eq_one] at h1
        have := Nat.le_of_dvd (by decide) h1
        omega
      have hcop_br : Nat.Coprime b r := by
        rw [Nat.Coprime, Nat.gcd_comm, ← Nat.gcd_rec b a, Nat.gcd_comm]
        exact hcop
      have hab_eq : d * b + r = a := by
        rw [Nat.mul_comm]
        exact Nat.div_add_mod a b
      have hcf_ab : (cf a b).length = 1 + (cf b r).length := by
        rw [cf_pos a b hb]
        simp [r, Nat.add_comm]
      obtain ⟨ih_plus, ih_minus⟩ := ih r hrb b hr0 hcop_br
      constructor
      · obtain ⟨u, v, hv, hsmall, hcop_uv, hlen_uv, heq_uv⟩ := ih_minus (by omega)
        have hv2 : 2 ≤ v := by
          apply cf_length_ge_two_imp_den_ge_two u v hv
          have := cf_length_pos b r hr0
          omega
        have hvu : v < u := by
          by_contra hle
          have huv : u ≤ v := by omega
          have h1 : u * r + 1 ≤ v * r + 1 := by nlinarith
          have h2 : v * r + 1 ≤ v * (b - 1) + 1 := by
            have : r ≤ b - 1 := by omega
            nlinarith
          have h3 : v * (b - 1) + 1 < b * v := by
            have : v * (b - 1) + v = b * v := by
              rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.sub_add_cancel (by nlinarith)]
              ring
            omega
          omega
        have hu : u < 3*b := by
          by_contra! large
          have lo := Nat.mul_le_mul_right r large
          have step := Nat.mul_le_mul_left b (show v+1 ≤ 3*r by omega)
          nlinarith only [heq_uv,lo,step,hb2]
        refine ⟨d * u + v, u, by omega, hu, ?_, ?_, ?_⟩
        · have h1 : Nat.Coprime (v + d * u) u := (Nat.coprime_add_mul_right_left v u d).mpr hcop_uv.symm
          rwa [Nat.add_comm] at h1
        · rw [cf_pos (d * u + v) u (by omega)]
          have hmod : (d * u + v) % u = v := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hvu]
          rw [hmod]
          simp [hlen_uv, hcf_ab, Nat.add_comm]
        · calc (d * u + v) * b = d * b * u + b * v := by ring
            _ = d * b * u + (u * r + 1) := by rw [← heq_uv]
            _ = (d * b + r) * u + 1 := by ring
            _ = a * u + 1 := by rw [hab_eq]
      · intro _
        obtain ⟨u, v, hv, hsmall, hcop_uv, hlen_uv, heq_uv⟩ := ih_plus
        have hvu : v < u := by
          nlinarith
        have hu : u < 3*b := by
          by_contra! large
          have lo := Nat.mul_le_mul_right r large
          have step := Nat.mul_le_mul_left b (show v+1 ≤ 3*r by omega)
          nlinarith only [heq_uv,lo,step,hb2]
        refine ⟨d * u + v, u, by omega, hu, ?_, ?_, ?_⟩
        · have h1 : Nat.Coprime (v + d * u) u := (Nat.coprime_add_mul_right_left v u d).mpr hcop_uv.symm
          rwa [Nat.add_comm] at h1
        · rw [cf_pos (d * u + v) u (by omega)]
          have hmod : (d * u + v) % u = v := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hvu]
          rw [hmod]
          simp [hlen_uv, hcf_ab, Nat.add_comm]
        · calc (d * u + v) * b + 1 = d * b * u + (b * v + 1) := by ring
            _ = d * b * u + u * r := by rw [← heq_uv]
            _ = (d * b + r) * u := by ring
            _ = a * u := by rw [hab_eq]

lemma cfQ_div_of_coprime (p q : ℕ) (hq : 0 < q) (hcop : Nat.Coprime p q) :
    cfQ ((p : ℚ) / (q : ℚ)) = cf p q := by
  let r : ℚ := ⟨(p : ℤ), q, hq.ne', by simpa using hcop⟩
  have hr : (p : ℚ) / (q : ℚ) = r := by
    have := Rat.num_div_den r
    simpa [r] using this
  rw [hr]
  simp [cfQ, r]

lemma exists_step_for_rat (q : ℚ) (hq : 0 ≤ q) :
    ∃ k : ℕ, 1 ≤ k ∧ k < 3*q.den^2 ∧ (cfQ (q + 1 / (k : ℚ))).length = (cfQ q).length + 1 := by
  have hqnum : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  have hqden : 0 < q.den := q.pos
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  obtain ⟨⟨p', q', hq', hsmall, hcop', hlen', heq'⟩, _⟩ := exists_cf_step q.den q.num.natAbs hqden hcop
  refine ⟨q.den * q', by nlinarith, by nlinarith only [Nat.mul_lt_mul_of_pos_left hsmall hqden], ?_⟩
  have hq_eq : q = (q.num.natAbs : ℚ) / (q.den : ℚ) := by
    calc q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
      _ = (q.num.natAbs : ℚ) / (q.den : ℚ) := by
        congr 1
        have hnum_eq : q.num = (q.num.natAbs : ℤ) := (Int.natAbs_of_nonneg hqnum).symm
        conv_lhs => rw [hnum_eq]
        rw [Int.cast_natCast]
  have hsum : (q.num.natAbs : ℚ) / (q.den : ℚ) + 1 / ((q.den * q' : ℕ) : ℚ) = (p' : ℚ) / (q' : ℚ) := by
    have hd0 : (q.den : ℚ) ≠ 0 := by exact_mod_cast hqden.ne'
    have hq0 : (q' : ℚ) ≠ 0 := by exact_mod_cast hq'.ne'
    have heq_q : (p' : ℚ) * (q.den : ℚ) = (q.num.natAbs : ℚ) * (q' : ℚ) + 1 := by
      exact_mod_cast heq'
    push_cast
    field_simp
    linarith
  have hsum' : q + 1 / ((q.den * q' : ℕ) : ℚ) = (p' : ℚ) / (q' : ℚ) := by
    conv_lhs => arg 1; rw [hq_eq]
    exact hsum
  rw [hsum', cfQ_div_of_coprime p' q' hq' hcop']
  exact hlen'

lemma st_invariants (n : ℕ) :
    0 ≤ (st n).2 ∧ 1 ≤ (st n).1 ∧ (cfQ (st n).2).length = n + 1 := by
  induction n with
  | zero =>
    refine ⟨by norm_num [st], by norm_num [st], ?_⟩
    have : cfQ (1 : ℚ) = [1] := by
      have h := cfQ_div_of_coprime 1 1 (by decide) (by decide)
      simpa [cf_one] using h
    simp [st, this]
  | succ n ih =>
    obtain ⟨hq_nonneg, _, hlen⟩ := ih
    have hne : {k : ℕ | 1 ≤ k ∧ (cfQ ((st n).2 + 1 / (k : ℚ))).length = n + 2}.Nonempty := by
      obtain ⟨k, hk1, _, hkl⟩ := exists_step_for_rat (st n).2 hq_nonneg
      exact ⟨k, hk1, by omega⟩
    have hmem := Nat.sInf_mem hne
    change 1 ≤ sInf {k : ℕ | 1 ≤ k ∧ (cfQ ((st n).2 + 1 / (k : ℚ))).length = n + 2} ∧
      (cfQ ((st n).2 + 1 / ((sInf {k : ℕ | 1 ≤ k ∧ (cfQ ((st n).2 + 1 / (k : ℚ))).length = n + 2} : ℕ) : ℚ))).length = n + 2 at hmem
    change 0 ≤ (st n).2 + 1 / ((sInf {k : ℕ | 1 ≤ k ∧ (cfQ ((st n).2 + 1 / (k : ℚ))).length = n + 2} : ℕ) : ℚ) ∧
      1 ≤ sInf {k : ℕ | 1 ≤ k ∧ (cfQ ((st n).2 + 1 / (k : ℚ))).length = n + 2} ∧
      (cfQ ((st n).2 + 1 / ((sInf {k : ℕ | 1 ≤ k ∧ (cfQ ((st n).2 + 1 / (k : ℚ))).length = n + 2} : ℕ) : ℚ))).length = n + 2
    refine ⟨by positivity, hmem.1, hmem.2⟩


theorem orbit_upper (i : ℕ) : (st (i+1)).1 < 3*(st i).2.den^2 := by
  obtain ⟨hn,_,hl⟩ := st_invariants i
  obtain ⟨k,hk,bound,work⟩ := exists_step_for_rat (st i).2 hn
  have hmem : k ∈ {j : ℕ | 1 ≤ j ∧ (cfQ ((st i).2+1/(j:ℚ))).length=i+2} :=
    ⟨hk,by omega⟩
  exact (Nat.sInf_le hmem).trans_lt bound

theorem orbit_height (i : ℕ) : 3*(st i).2.den^2 ≤ 3^(3^i) := by
  induction i with
  | zero => norm_num [st]
  | succ i ih =>
    let q := (st i).2.den
    let k := (st (i+1)).1
    have kp := (st_invariants (i+1)).2.1
    have unitden : (1/(k:ℚ)).den=k := by
      rw [one_div,Rat.inv_natCast_den,if_neg (by dsimp [k]; omega)]
    have update : (st (i+1)).2=(st i).2+1/(k:ℚ) := by rfl
    have dv := Rat.add_den_dvd ((st i).2) (1/(k:ℚ))
    rw [unitden,←update] at dv
    have cc : (st (i+1)).2.den ≤ q*k :=
      Nat.le_of_dvd (Nat.mul_pos (st i).2.pos (by dsimp [k]; omega)) dv
    have hh : k < 3*q^2 := orbit_upper i
    have cap : (st (i+1)).2.den ≤ 3*q^3 :=
      cc.trans (calc q*k ≤ q*(3*q^2) := Nat.mul_le_mul_left _ hh.le
                     _ = 3*q^3 := by ring)
    calc
      _ ≤ 3*(3*q^3)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap _)
      _ = (3*q^2)^3 := by ring
      _ ≤ (3^(3^i))^3 := Nat.pow_le_pow_left ih _
      _ = _ := by rw [←pow_mul,pow_succ 3 i]

theorem explicit_orbit_bound (i : ℕ) : a (i+2) < 3^(3^i) :=
  (orbit_upper i).trans_le (orbit_height i)

lemma fib_le_of_cf :
    ∀ b : ℕ, ∀ a : ℕ, 0 < b →
      Nat.fib (cf a b).length ≤ b ∧ (b < a → Nat.fib ((cf a b).length + 1) ≤ a) := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro a hb
    by_cases hr0 : a % b = 0
    · rw [cf_pos a b hb, hr0]
      simp [cf, Nat.fib_one, Nat.fib_two]
      omega
    · have hrpos : 0 < a % b := Nat.pos_of_ne_zero hr0
      have hrb : a % b < b := Nat.mod_lt a hb
      obtain ⟨ih1, ih2⟩ := ih (a % b) hrb b hrpos
      have hlen : (cf a b).length = (cf b (a % b)).length + 1 := by
        rw [cf_pos a b hb]
        simp
      rw [hlen]
      refine ⟨ih2 hrb, ?_⟩
      intro hba
      rw [Nat.fib_add_two]
      have hdiv : 1 ≤ a / b := Nat.div_pos hba.le hb
      have hab : b + a % b ≤ a := by
        have := Nat.div_add_mod a b
        nlinarith
      have hfib1 : Nat.fib (cf b (a % b)).length ≤ a % b := ih1
      have hfib2 : Nat.fib ((cf b (a % b)).length + 1) ≤ b := ih2 hrb
      omega


theorem period_lcm {M i : ℕ} (h : ∀ j ≤ i, (st j).1 ≤ M) :
    (st i).2.den ∣ Nat.lcmUpto M := by
  induction i with
  | zero => simp [st]
  | succ i ih =>
    have pos := (st_invariants (i+1)).2.1
    have unit : (1/((st (i+1)).1:ℚ)).den=(st (i+1)).1 := by
      rw [one_div,Rat.inv_natCast_den,if_neg (by omega)]
    have up : (st (i+1)).2=(st i).2+1/((st (i+1)).1:ℚ) := rfl
    rw [up]
    apply (Rat.add_den_dvd_lcm _ _).trans
    rw [unit]
    apply Nat.lcm_dvd (ih fun j hj => h j (by omega))
    exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨pos,h (i+1) le_rfl⟩)

theorem fib_blocks (m : ℕ) : 2^(41*m) ≤ Nat.fib (60*m+1) := by
  have f : 2^41 ≤ Nat.fib 61 := by rw [←Nat.fastFib_eq]; decide
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show 41*(m+1)=41*m+41 by ring,pow_add,
        show 60*(m+1)+1=60*m+60+1 by ring,Nat.fib_add]
    exact (Nat.mul_le_mul ih f).trans (Nat.le_add_left ..)

theorem lcm_asymptotic :
    ∀ᶠ M : ℕ in Filter.atTop,
      Real.log (Nat.lcmUpto M : ℝ) ≤ (2+1/40:ℝ)*Real.log 2*M := by
  have lp := Real.log_pos (by norm_num : (1:ℝ)<2)
  have asym := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).bound
    (by positivity : (0:ℝ)<Real.log 2/80)
  have pull := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually asym
  filter_upwards [pull,Filter.eventually_ge_atTop (1:ℕ)] with M hb hm
  have Mpos : (1:ℝ) ≤ M := by exact_mod_cast hm
  have Mnon : (0:ℝ) ≤ M := by positivity
  change ‖Real.log (M:ℝ)‖ ≤ Real.log 2/80 * ‖(M:ℝ)^(1/2:ℝ)‖ at hb
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg Mpos),←Real.sqrt_eq_rpow,
      Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)] at hb
  have err : 2*Real.sqrt (M:ℝ)*Real.log (M:ℝ) ≤ (Real.log 2/40)*M := calc
    _ ≤ 2*Real.sqrt (M:ℝ)*(Real.log 2/80*Real.sqrt (M:ℝ)) := by gcongr
    _ = (Real.log 2/40)*(Real.sqrt (M:ℝ))^2 := by ring
    _ = _ := by rw [Real.sq_sqrt Mnon]
  have upper := Chebyshev.psi_le Mpos
  rw [Chebyshev.psi_eq_log_lcmUpto,show (4:ℝ)=2*2 by norm_num,
      Real.log_mul (by norm_num) (by norm_num)] at upper
  linarith

/-- Each sufficiently late prefix through index 60m+1 already contains
a term larger than 20m. -/
theorem large_in_prefix : ∀ᶠ m : ℕ in Filter.atTop,
    ∃ i ≤ 60*m, 20*m < (st i).1 := by
  obtain ⟨A,hA⟩ := Filter.eventually_atTop.mp lcm_asymptotic
  refine Filter.eventually_atTop.mpr ⟨A+1,fun m hm => ?_⟩
  have hh := hA (20*m) (by omega)
  by_contra! small
  have dvs := period_lcm (M:=20*m) (i:=60*m) small
  have dle := Nat.le_of_dvd (Nat.lcmUpto_pos _) dvs
  let z := (st (60*m)).2
  have cardinal := (fib_le_of_cf z.den z.num.natAbs z.pos).1
  change Nat.fib (cfQ z).length ≤ z.den at cardinal
  have hl : (cfQ z).length=60*m+1 := (st_invariants _).2.2
  rw [hl] at cardinal
  have f := (fib_blocks m).trans (cardinal.trans dle)
  have L := Real.log_le_log (by positivity : (0:ℝ) < (2:ℝ)^(41*m))
    (show (2:ℝ)^(41*m) ≤ (Nat.lcmUpto (20*m):ℝ) by exact_mod_cast f)
  rw [Real.log_pow] at L
  push_cast at L hh
  have mpos : 0 < m := by omega
  have mp : (0:ℝ) < m := by exact_mod_cast mpos
  have lp := Real.log_pos (by norm_num : (1:ℝ)<2)
  nlinarith only [L,hh,mul_pos mp lp]

/-- In particular infinitely many actual indices have a(i) > i/3. -/
theorem linear_peaks (N : ℕ) : ∃ i ≥ N, i < 3 * a i := by
  obtain ⟨A,hA⟩ := Filter.eventually_atTop.mp large_in_prefix
  let S := ∑ j ∈ Finset.range (N+1), (st j).1
  let m := A+S+1
  obtain ⟨j,hj,pk⟩ := hA m (by dsimp [m]; omega)
  have beyond : N ≤ j+1 := by
    by_contra! near
    have inrange : j ∈ Finset.range (N+1) := Finset.mem_range.mpr (by omega)
    have cap : (st j).1 ≤ S := Finset.single_le_sum (f:=fun z:ℕ => (st z).1)
      (fun _ _ => Nat.zero_le _) inrange
    dsimp [m] at pk
    omega
  exact ⟨j+1,beyond,by change j+1 < 3*(st j).1; omega⟩

/-- Adding y leaves the least common denominator of x and y unchanged when
the pair is replaced by x and x+y. -/
theorem lcm_summand (x y : ℚ) : x.den.lcm (x+y).den = x.den.lcm y.den := by
  apply Nat.dvd_antisymm
  · exact Nat.lcm_dvd (Nat.dvd_lcm_left ..) (Rat.add_den_dvd_lcm _ _)
  · apply Nat.lcm_dvd (Nat.dvd_lcm_left ..)
    have h := Rat.sub_den_dvd_lcm (x+y) x
    rw [add_sub_cancel_left, Nat.lcm_comm] at h
    exact h

/-- For a positive reciprocal step, the part inherited from the previous
denominator and the part that enlarges the common denominator multiply to k. -/
theorem split_denominator (x : ℚ) (k : ℕ) (hk : 0<k) :
    k = (x.den.lcm (x+1/(k:ℚ)).den / x.den) * k.gcd x.den := by
  have qpos := x.pos
  have uy : (1/(k:ℚ)).den=k := by rw [one_div,Rat.inv_natCast_den,if_neg hk.ne']
  rw [lcm_summand,uy]
  have du := Nat.div_mul_cancel (Nat.dvd_lcm_left x.den k)
  have lc := Nat.gcd_mul_lcm x.den k
  rw [Nat.gcd_comm k x.den]
  apply Nat.eq_of_mul_eq_mul_right qpos
  calc
    k*x.den = x.den*k := Nat.mul_comm _ _
    _ = x.den.gcd k * x.den.lcm k := lc.symm
    _ = (x.den.lcm k / x.den * x.den.gcd k)*x.den := by
      calc
        _ = x.den.gcd k * (x.den.lcm k / x.den * x.den) := congrArg (x.den.gcd k * ·) du.symm
        _ = _ := by ring

theorem state_transition (i : ℕ) :
    (st (i+1)).2 = (st i).2 + 1/((st (i+1)).1 : ℚ) := by rfl

/-- Polynomial growth of the portion added to the least common denominator
of two consecutive partial sums. -/
def H1 : Prop := ∃ c : ℕ, ∀ i : ℕ,
  ((st i).2.den.lcm (st (i+1)).2.den) / (st i).2.den ≤ (i+2)^c

/-- Polynomial growth of the part of each positive term already dividing the
previous partial-sum denominator. -/
def H2 : Prop := ∃ d : ℕ, ∀ i : ℕ, 0 < (st (i+1)).1 →
  Nat.gcd (st (i+1)).1 (st i).2.den ≤ (i+2)^d

theorem main : H1 → H2 → OMA.R_oeis_a201267_R1.H2 := by
  rintro ⟨c,hc⟩ ⟨d,hd⟩
  refine ⟨((c+d:ℕ):ℝ),?_⟩
  intro n hn
  obtain ⟨i, rfl⟩ : ∃ i, n=i+2 := ⟨n-2,by omega⟩
  have term : a (i+2)=(st (i+1)).1 := by rfl
  by_cases z : (st (i+1)).1=0
  · rw [term,z,Nat.cast_zero,Real.log_zero]
    have il : 1 ≤ i + 2 := by omega
    have lg : 0 ≤ Real.log ((i+2:ℕ):ℝ) := Real.log_nonneg (by exact_mod_cast il)
    exact mul_nonneg (by positivity) lg
  have pos : 0 < (st (i+1)).1 := Nat.pos_of_ne_zero z
  have cut := split_denominator (st i).2 (st (i+1)).1 pos
  rw [← state_transition] at cut
  have bound : a (i+2) ≤ (i+2)^(c+d) := by
    rw [term,cut,pow_add]
    exact Nat.mul_le_mul (hc i) (hd i pos)
  have pp : (0:ℝ) < (a (i+2):ℝ) := by rw [term]; exact_mod_cast pos
  have L := Real.log_le_log pp (show ((a (i+2)):ℝ) ≤ (((i+2:ℕ):ℝ))^(c+d) by exact_mod_cast bound)
  simpa only [Real.log_pow] using L

end OMA.R_oeis_a201267_R1_H2_R1
