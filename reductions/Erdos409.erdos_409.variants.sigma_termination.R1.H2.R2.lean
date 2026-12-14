import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R1

-- Reduction Erdos409.erdos_409.variants.sigma_termination.R1.H2.R2 of step Erdos409.erdos_409.variants.sigma_termination.R1.H2
-- Credit: @SeokhunEom

/-!
A concentration and valuation criterion for boundedness.

Write y = σ(n) - 1 and a = n / gcd(n, y). If s is any collection
of prime factors, u is the part of n outside s and R is the radical,
then n ≤ (a R (|s|+1) u)^(2^|s|). The key is the strict unit correction
in a σ(n) = b n + a. Replacing the remaining geometric sums by their
upper limits gives an integer gap of at least one. This controls the
smallest remaining full prime power. Removing such powers one at a time
at most squares the running bound.

For T = 2^t, suppose |s| ≤ t, every prime in s is at most T, and
u^(6T) ≤ n. If p^T does not divide a for any p in s, this bounds
n by 2^(6 t² T²). Along a strictly increasing orbit, each such visit
with s nonempty gives a growth factor of at least (T+1)/T. Hence
at most 6 t² T³ such visits are possible, even with arbitrary gaps.
Among T^4 concentrated visits at large t, more than half must then
lose at least T copies of a prime up to T. Count by prime to conclude.

The two hypotheses address, separately, the frequency of concentration
and the frequency of large downward changes in a single valuation.
-/

namespace OMA.R_Erdos409_erdos_409_variants_sigma_termination_R1_H2_R2

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- For arbitrarily large t, at least T^4 of the first T^6 terms have
all but a small cofactor supported on at most t primes up to T = 2^t.
The support and cofactor can both change at every visit. -/
def H1 : Prop := ∀ n : ℕ, 1 < n →
  let x := fun i : ℕ => (fun m : ℕ => σ 1 m - 1)^[i] n
  ∀ K : ℕ, ∃ t ≥ K, let T := 2^t
    ∃ I ⊆ range (T^6), T^4 ≤ I.card ∧ ∀ i ∈ I,
      ∃ s ⊆ (x i).primeFactors, s.Nonempty ∧ s.card ≤ t ∧
        (∀ p ∈ s, p ≤ T) ∧ (∏ p ∈ (x i).primeFactors \ s, p^(x i).factorization p)^(6*T) ≤ x i

/-- No one prime up to T loses at least T copies in a single step
on T^3/2 or more occasions among the first T^6 steps, for all large t. -/
def H2 : Prop := ∀ n : ℕ, 1 < n →
  let x := fun i : ℕ => (fun m : ℕ => σ 1 m - 1)^[i] n
  ∃ K : ℕ, ∀ t ≥ K, let T := 2^t
    ∀ p ∈ Nat.primesLE T, 2*((range (T^6)).filter fun i => p^T ∣ (x i / (x i).gcd (x (i+1)))).card < T^3

/- A one-sided approximation to a product, stated entirely over the naturals. -/

lemma product_slack {s : Finset ℕ} {f g : ℕ → ℕ} {t : ℕ}
    (h : ∀ p ∈ s, f p + 1 = g p) (le : ∀ p ∈ s, t ≤ g p) :
    (∏ p ∈ s, f p) ≤ (∏ p ∈ s, g p) ∧
    t*(∏ p ∈ s, g p) ≤ t*(∏ p ∈ s, f p) + s.card*(∏ p ∈ s, g p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s out ih =>
    have hp := h p (mem_insert_self ..)
    have l := le p (mem_insert_self ..)
    obtain ⟨sub, prev⟩ := ih (fun q m => h q (mem_insert_of_mem m))
      (fun q m => le q (mem_insert_of_mem m))
    rw [prod_insert out, prod_insert out, card_insert_of_notMem out]
    refine ⟨Nat.mul_le_mul (by omega) sub, ?_⟩
    let F := ∏ q ∈ s, f q
    let G := ∏ q ∈ s, g q
    have v : t*F ≤ g p*G := Nat.mul_le_mul l sub
    calc
      _ ≤ g p*(t*F+s.card*G) := by rw [mul_left_comm t]; exact Nat.mul_le_mul_left _ prev
      _ = t*(f p*F)+t*F+s.card*(g p*G) := by rw [←hp]; ring
      _ ≤ t*(f p*F)+g p*G+s.card*(g p*G) := Nat.add_le_add_right (Nat.add_le_add_left v _) _
      _ = _ := by simp only [F, G]; ring

lemma prime_geo {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p-1)*σ 1 (p^e)+1 = p*p^e := by
  have h := geom_sum_mul_add (p-1) (e+1)
  rw [Nat.sub_add_cancel hp.one_le, ←sigma_one_apply_prime_pow hp, pow_succ'] at h
  simpa only [mul_comm (p-1)] using h

lemma sigma_times_le {s : Finset ℕ} {e : ℕ → ℕ} (pr : ∀ p ∈ s, Nat.Prime p) :
    (∏ p ∈ s, σ 1 (p^e p)) ≤ (∏ p ∈ s, p) * (∏ p ∈ s, p^e p) := by
  rw [←prod_mul_distrib]
  apply prod_le_prod'
  intro p hp
  have g := prime_geo (pr p hp) (e p)
  exact (Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt (pr p hp).one_lt)).trans (by omega)

/- The strict unit correction forces a gap of at least one in the coefficient of the remaining product. -/

lemma integer_gap {a b m z S Z D R k t : ℕ} (ap : 0 < a) (zp : 0 < z) (dp : 0 < D)
    (dr : D ≤ R) (tz : t ≤ z)
    (eq : a*(S*Z) = b*(m*z)+a)
    (lo : D*Z ≤ R*z) (approx : t*(R*z) ≤ t*(D*Z)+k*(R*z)) :
    t ≤ a*R*(k*S+1) := by
  have cross : b*m*D*z+a*D = a*S*(D*Z) := by
    calc
      _ = (b*(m*z)+a)*D := by ring
      _ = _ := by rw [←eq]; ring
  have g : (b*m*D)*z < a*S*R*z := by
    apply lt_of_lt_of_le (lt_add_of_pos_right _ (Nat.mul_pos ap dp))
    rw [cross, mul_assoc (a*S)]
    exact Nat.mul_le_mul_left _ lo
  have l : b*m*D + 1 ≤ a*S*R := Nat.lt_of_mul_lt_mul_right g
  apply Nat.le_of_mul_le_mul_right _ zp
  apply Nat.le_of_add_le_add_left (a:=t*(b*m*D*z))
  calc
    _ = (b*m*D+1)*(t*z) := by ring
    _ ≤ a*S*R*(t*z) := Nat.mul_le_mul_right _ l
    _ = a*S*(t*(R*z)) := by ring
    _ ≤ a*S*(t*(D*Z)+k*(R*z)) := Nat.mul_le_mul_left _ approx
    _ = t*(b*m*D*z)+t*(a*D)+a*S*(k*(R*z)) := by
      rw [show t*(b*m*D*z)+t*(a*D) = t*(b*m*D*z+a*D) by ring, cross]; ring
    _ ≤ t*(b*m*D*z)+z*(a*R)+a*S*(k*(R*z)) :=
      Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul tz (Nat.mul_le_mul_left _ dr)) _) _
    _ = _ := by ring

/- One full prime power in any nonempty subcollection is controlled by the complementary part. -/

theorem next_power {n a b : ℕ} (np : 0 < n) (ap : 0 < a)
    (rel : a*(σ 1 n) = b*n+a) {s : Finset ℕ} (ne : s.Nonempty) (sub : s ⊆ n.primeFactors) :
    ∃ p ∈ s, p^n.factorization p ≤ a*(∏ q ∈ n.primeFactors, q)*(s.card+1)*
      ∏ q ∈ n.primeFactors \ s, q^n.factorization q := by
  let e := n.factorization
  let h := n.primeFactors \ s
  let m := ∏ p ∈ h, p^e p
  let z := ∏ p ∈ s, p^e p
  let S := ∏ p ∈ h, σ 1 (p^e p)
  let Z := ∏ p ∈ s, σ 1 (p^e p)
  let C := ∏ p ∈ h, p
  let D := ∏ p ∈ s, (p-1)
  let R := ∏ p ∈ s, p
  have pr {p : ℕ} (hp : p ∈ s) := Nat.prime_of_mem_primeFactors (sub hp)
  have ph {p : ℕ} (hp : p ∈ h) := Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1
  have mp : 0 < m := prod_pos (fun _ hp => pow_pos (ph hp).pos _)
  have zp : 0 < z := prod_pos (fun _ hp => pow_pos (pr hp).pos _)
  have cp : 0 < C := prod_pos (fun _ hp => (ph hp).pos)
  have dp : 0 < D := prod_pos (fun _ hp => Nat.sub_pos_of_lt (pr hp).one_lt)
  have dr : D ≤ R := prod_le_prod' fun _ _ => Nat.sub_le _ _
  have cr : C*R = ∏ p ∈ n.primeFactors, p := prod_sdiff sub
  have mz : m*z = n := (prod_sdiff sub (f:=fun p => p^e p)).trans
    (Nat.prod_factorization_pow_eq_self np.ne')
  have sz : S*Z = σ 1 n := by
    apply (prod_sdiff sub (f:=fun p => σ 1 (p^e p))).trans
    rw [isMultiplicative_sigma.multiplicative_factorization _ np.ne']
    rfl
  rw [←cr]
  let t := a*(C*R)*(s.card+1)*m+1
  by_contra! bad
  have big (p : ℕ) (hp : p ∈ s) : t ≤ p^e p := bad p hp
  obtain ⟨p, hp⟩ := ne
  have tz : t ≤ z := (big p hp).trans
    (Nat.le_of_dvd zp (dvd_prod_of_mem (fun p => p^e p) hp))
  have q := product_slack (s:=s) (f:=fun p => (p-1)*σ 1 (p^e p)) (g:=fun p => p*p^e p)
    (fun _ h => prime_geo (pr h) _) (fun p h => (big p h).trans
      (Nat.le_mul_of_pos_left _ (pr h).pos))
  simp only [prod_mul_distrib] at q
  have bound := integer_gap (b:=b) ap zp dp dr tz (m:=m) (S:=S) (Z:=Z)
    (by rw [mz, sz]; exact rel) q.1 q.2
  have sm : S ≤ C*m := sigma_times_le (fun _ h => ph h)
  have inc : s.card*S+1 ≤ (s.card+1)*(C*m) := by
    rw [add_mul, one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ sm) (Nat.mul_pos cp mp)
  have f : t ≤ a*(C*R)*(s.card+1)*m := by
    apply bound.trans
    apply (Nat.mul_le_mul_left _ inc).trans
    exact le_of_eq (by ring)
  exact (Nat.lt_irrefl _ f)

/- Iterate the small factor bound on the still unprocessed primes. -/

lemma greedy {s : Finset ℕ} {u : ℕ → ℕ} {H : ℕ}
    (advance : ∀ T ⊆ s, T ≠ s → ∃ p ∈ s, p ∉ T ∧ u p ≤ H * ∏ q ∈ T, u q) :
    H*(∏ p ∈ s, u p) ≤ H^(2^s.card) := by
  have go (i : ℕ) (le : i ≤ s.card) :
      ∃ T ⊆ s, T.card = i ∧ H*(∏ q ∈ T, u q) ≤ H^(2^i) := by
    induction i with
    | zero => exact ⟨∅, empty_subset _, rfl, by simp⟩
    | succ i ih =>
      obtain ⟨T, h, c, b⟩ := ih (by omega)
      have ne : T ≠ s := fun e => by rw [e] at c; omega
      obtain ⟨p, ps, pt, l⟩ := advance T h ne
      refine ⟨insert p T, insert_subset ps h, by rw [card_insert_of_notMem pt, c], ?_⟩
      rw [prod_insert pt, pow_succ, pow_mul, sq]
      rw [mul_left_comm H]
      exact Nat.mul_le_mul (l.trans b) b
  obtain ⟨T, h, c, b⟩ := go _ le_rfl
  rw [eq_of_subset_of_card_le h c.ge] at b
  exact b

theorem subset_height {n a b : ℕ} (np : 0 < n) (ap : 0 < a)
    (rel : a*(σ 1 n) = b*n+a) {s : Finset ℕ} (sub : s ⊆ n.primeFactors) :
    n ≤ (a*(∏ p ∈ n.primeFactors, p)*(s.card+1)*
      (∏ p ∈ n.primeFactors \ s, p^n.factorization p))^(2^s.card) := by
  let P := n.primeFactors
  let f := fun p => p^n.factorization p
  let u := ∏ p ∈ P \ s, f p
  let R := ∏ p ∈ P, p
  let H := a*R*(s.card+1)*u
  have rp : 0 < R := prod_pos (fun _ h => (Nat.prime_of_mem_primeFactors h).pos)
  have hn : u*(∏ p ∈ s, f p) = n := (prod_sdiff sub (f:=f)).trans
    (Nat.prod_factorization_pow_eq_self np.ne')
  have uh : u ≤ H := Nat.le_mul_of_pos_left _ (by positivity)
  apply hn.symm.le.trans
  apply (Nat.mul_le_mul_right _ uh).trans
  apply greedy
  intro T h ne
  have left : (s \ T).Nonempty := by
    by_contra ht
    apply ne
    exact Subset.antisymm h fun x hx => by
      by_contra bad
      exact ht ⟨x, mem_sdiff.mpr ⟨hx, bad⟩⟩
  obtain ⟨p, pm, w⟩ := next_power np ap rel left (sdiff_subset.trans sub)
  refine ⟨p, (mem_sdiff.mp pm).1, (mem_sdiff.mp pm).2, w.trans ?_⟩
  have cut : P \ (s \ T) = (P \ s) ∪ T := by
    ext q
    simp only [mem_sdiff, mem_union]
    have : q ∈ T → q ∈ s := fun hq => h hq
    have : q ∈ s → q ∈ P := fun hq => sub hq
    tauto
  have dis : Disjoint (P \ s) T := disjoint_left.mpr (fun _ h₁ h₂ => (mem_sdiff.mp h₁).2 (h h₂))
  change a*R*((s \ T).card+1)*(∏ q ∈ P \ (s \ T), f q) ≤ a*R*(s.card+1)*u*∏ q ∈ T, f q
  rw [cut, prod_union dis, mul_assoc (a*R*(s.card+1))]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ
    (card_le_card sdiff_subset)))

/- Estimate the radical and any divisor that avoids high powers on a prescribed set. -/

lemma split_bounds {n a T t : ℕ} (np : 0 < n) (ap : 0 < a) (av : a ∣ n) (tp : 0 < T)
    {s : Finset ℕ} (sub : s ⊆ n.primeFactors) (c : s.card ≤ t)
    (small : ∀ p ∈ s, p ≤ T) (avoid : ∀ p ∈ s, ¬ p^T ∣ a) :
    let u := ∏ p ∈ n.primeFactors \ s, p^n.factorization p
    a ≤ u*T^(t*T) ∧ (∏ p ∈ n.primeFactors, p) ≤ u*T^t := by
  intro u
  let h := n.primeFactors \ s
  let f := fun p => p^a.factorization p
  have ax : (∏ p ∈ h, f p)*(∏ p ∈ s, f p) = a := by
    rw [show h = n.primeFactors \ s by rfl, prod_sdiff sub]
    refine Eq.trans (prod_subset (Nat.primeFactors_mono av np.ne') ?_).symm
      (Nat.prod_factorization_pow_eq_self ap.ne')
    intro p pm pm'
    have neg : ¬p ∣ a := fun d => pm' (Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors pm, d, ap.ne'⟩)
    simp [f, Nat.factorization_eq_zero_of_not_dvd neg]
  have mt : (∏ p ∈ h, f p) ≤ u := by
    apply prod_le_prod'
    intro p pm
    apply Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (mem_sdiff.mp pm).1).pos
    exact (Nat.factorization_le_iff_dvd ap.ne' np.ne').mpr av p
  have rt : (∏ p ∈ h, p) ≤ u := by
    apply prod_le_prod'
    intro p pm
    obtain ⟨pr, dv, nz⟩ := Nat.mem_primeFactors.mp (mem_sdiff.mp pm).1
    exact Nat.le_self_pow (pr.factorization_pos_of_dvd nz dv).ne' _
  have aa : (∏ p ∈ s, f p) ≤ (∏ _p ∈ s, T^T) := by
    apply prod_le_prod'
    intro p pm
    have pr := Nat.prime_of_mem_primeFactors (sub pm)
    have e : a.factorization p < T := lt_of_not_ge fun k =>
      avoid p pm ((pr.pow_dvd_iff_le_factorization ap.ne').mpr k)
    exact (Nat.pow_le_pow_left (small p pm) _).trans (Nat.pow_le_pow_right tp e.le)
  have rr : (∏ p ∈ s, p) ≤ ∏ _p ∈ s, T := prod_le_prod' small
  rw [prod_const, ←pow_mul, mul_comm T] at aa
  rw [prod_const] at rr
  constructor
  · exact ax.symm.le.trans (Nat.mul_le_mul mt (aa.trans
      (Nat.pow_le_pow_right tp (Nat.mul_le_mul_right T c))))
  · rw [←prod_sdiff sub]
    exact Nat.mul_le_mul rt (rr.trans (Nat.pow_le_pow_right tp c))

/- Absorb the complement and give an explicit uniform exponent at a given dyadic scale. -/

lemma scale_bound {n u t T a R k : ℕ} (np : 0 < n) (tp : 1 ≤ t) (td : T = 2^t) (ck : k ≤ t)
    (ha : a ≤ u*T^(t*T)) (hr : R ≤ u*T^t) (hu : u^(6*T) ≤ n)
    (size : n ≤ (a*R*(k+1)*u)^(2^k)) : n ≤ 2^(6*t^2*T^2) := by
  have c : t < T := td.symm ▸ Nat.lt_two_pow_self
  have cp : 0 < T := by omega
  have hp : 0 < a*R*(k+1)*u := by
    by_contra! h
    rw [show a*R*(k+1)*u = 0 by omega, zero_pow (by positivity)] at size
    omega
  have B : a*R*(k+1)*u ≤ u^3*T^(3*t*T) := by
    calc
      _ ≤ u*T^(t*T)*(u*T^t)*T*u :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul ha hr) (by omega))
      _ = u^3*T^(t*T+t+1) := by rw [pow_succ, pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right cp (by
        have := Nat.le_mul_of_pos_right t cp
        nlinarith))
  have nh : n ≤ (u^3*T^(3*t*T))^T :=
    size.trans ((Nat.pow_le_pow_right hp ((Nat.pow_le_pow_right (by decide : 0 < 2) ck).trans
      td.ge)).trans (Nat.pow_le_pow_left B T))
  apply Nat.le_of_mul_le_mul_left _ np
  rw [←sq]
  calc
    _ ≤ ((u^3*T^(3*t*T))^T)^2 := Nat.pow_le_pow_left nh 2
    _ = u^(6*T)*2^(6*t^2*T^2) := by
      rw [←pow_mul, mul_pow, ←pow_mul, ←pow_mul, td, ←pow_mul]
      congr 2 <;> ring
    _ ≤ _ := Nat.mul_le_mul_right _ hu

/- A highly concentrated term with no large downward jump in a local exponent has bounded height. -/

theorem reduced {x y : ℕ} (xp : 0 < x) (yp : 0 < y) :
    0 < (x / x.gcd y) ∧ 0 < (y / x.gcd y) ∧ (y / x.gcd y)*x = (x / x.gcd y)*y := by
  let g := x.gcd y
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ xp
  have a : g*(x / x.gcd y) = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)
  have b : g*(y / x.gcd y) = y := Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)
  refine ⟨Nat.pos_of_mul_pos_left (a ▸ xp), Nat.pos_of_mul_pos_left (b ▸ yp), ?_⟩
  calc (y / x.gcd y)*x = (y / x.gcd y)*(g*(x / x.gcd y)) := congrArg (_*·) a.symm
       _ = (x / x.gcd y)*(g*(y / x.gcd y)) := by ring
       _ = _ := congrArg (_*·) b

theorem concentrated_height {n y t T : ℕ} (np : 0 < n) (yp : 0 < y)
    (step : y+1 = σ 1 n) (tp : 1 ≤ t) (td : T = 2^t)
    {s : Finset ℕ} (sub : s ⊆ n.primeFactors) (c : s.card ≤ t)
    (small : ∀ p ∈ s, p ≤ T) (keep : ∀ p ∈ s, ¬ p^T ∣ (n / n.gcd y))
    (part : (∏ p ∈ n.primeFactors \ s, p^n.factorization p)^(6*T) ≤ n) :
    n ≤ 2^(6*t^2*T^2) := by
  let a := n / n.gcd y
  let b := y / n.gcd y
  obtain ⟨ap, _, cross⟩ := reduced np yp
  have rel : a*(σ 1 n) = b*n+a := by rw [←step, mul_add, mul_one]; exact congrArg (· + a) cross.symm
  have dv : a ∣ n := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)
  have bd := split_bounds np ap dv (by rw [td]; positivity : 0 < T) sub c small keep
  exact scale_bound np tp td c bd.1 bd.2 part (subset_height np ap rel sub)

/- Growth at steps having a small prime factor. -/

lemma divisor_gain {n d : ℕ} (hd : d ∣ n) (hd1 : 1 < d) (hlt : d < n) :
    n+d ≤ (σ 1 n - 1) := by
  have hs : ({1, d, n} : Finset ℕ) ⊆ n.divisors := by
    simp [Finset.insert_subset_iff, Nat.mem_divisors, hd, show n ≠ 0 by omega]
  have h := Finset.sum_le_sum_of_subset (f := id) hs
  simp [show 1 ≠ d by omega, show 1 ≠ n by omega, hlt.ne, ← sigma_one_apply] at h
  omega

lemma prime_sigma {p : ℕ} (hp : p.Prime) : σ 1 p = p+1 := by
  simpa [sum_range_succ, Nat.add_comm] using sigma_one_apply_prime_pow (i:=1) hp

lemma grows {n : ℕ} (hn : 1 < n) (hc : ¬n.Prime) : n < (σ 1 n - 1) := by
  obtain ⟨d, hd, hlo, hhi⟩ := Nat.exists_dvd_of_not_prime2 hn hc
  have := divisor_gain hd hlo hhi
  omega

lemma gain_of_dvd {x y q : ℕ} (xp : 1 < x) (xy : x < y) (st : y+1 = σ 1 x)
    (ql : 1 < q) (dvd : q ∣ x) : x ≤ q*(y-x) := by
  obtain ⟨d, eq⟩ := dvd
  have dp : 0 < d := Nat.pos_of_ne_zero (by intro e; rw [e, mul_zero] at eq; omega)
  have lt : d < x := by rw [eq]; simpa using Nat.mul_lt_mul_of_pos_right ql dp
  suffices d ≤ y-x from eq.le.trans (Nat.mul_le_mul_left _ this)
  by_cases one : d = 1
  · omega
  have dvd : d ∣ x := by rw [eq]; exact dvd_mul_left _ _
  have := divisor_gain dvd (by omega) lt
  omega

theorem orbit_data {n : ℕ} (hn : 1 < n)
    (np : ∀ i : ℕ, ¬((fun m : ℕ => σ 1 m - 1)^[i] n).Prime) :
    let x := fun i : ℕ => (fun m : ℕ => σ 1 m - 1)^[i] n
    StrictMono x ∧ (∀ i, 1 < x i) ∧ (∀ i, x (i+1)+1 = σ 1 (x i)) := by
  let x := fun i : ℕ => (fun m : ℕ => σ 1 m - 1)^[i] n
  have st (i : ℕ) : x (i+1) = σ 1 (x i)-1 := Function.iterate_succ_apply' ..
  have pos (i : ℕ) : 1 < x i := by
    induction i with
    | zero => exact hn
    | succ i ih => rw [st]; exact ih.trans (grows ih (np i))
  refine ⟨strictMono_nat_of_lt_succ (f:=x) (fun i => ?_), pos, ?_⟩
  · rw [st]; exact grows (pos i) (np i)
  intro i
  change x (i+1)+1 = σ 1 (x i)
  rw [st, Nat.sub_add_cancel (sigma_pos 1 _ (pos i).ne_zero)]

lemma local_gain {x y T p : ℕ} (xp : 1 < x) (xy : x < y)
    (st : y+1 = σ 1 x) (pg : 1 < p) (dv : p ∣ x) (pt : p ≤ T) :
    (T+1)*x ≤ T*y := by
  have h := (gain_of_dvd xp xy st pg dv).trans (Nat.mul_le_mul_right _ pt)
  rw [Nat.mul_sub] at h
  have := Nat.mul_le_mul_left T xy.le
  rw [add_mul, one_mul]
  omega

/- Accumulate growth over an arbitrary set of marked times, without bounding the intervening steps. -/

lemma bernoulli_nat {T : ℕ} (tp : 0 < T) :
    T^T*2 ≤ (T+1)^T := by
  have aux (k : ℕ) : T^k*(T+k) ≤ (T+1)^k*T := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ]
      calc
        _ ≤ (T^k*(T+k))*(T+1) := by nlinarith only [Nat.zero_le (T^k*k)]
        _ ≤ (T+1)^k*T*(T+1) := Nat.mul_le_mul_right _ ih
        _ = _ := by ring
  apply Nat.le_of_mul_le_mul_right _ tp
  simpa only [←mul_assoc, ←two_mul] using aux T

lemma timed_growth {x : ℕ → ℕ} {T : ℕ} (mono : Monotone x) (xp : 1 < x 0) (U : Finset ℕ)
    (gain : ∀ i ∈ U, (T+1)*x i ≤ T*x (i+1)) (i : ℕ) :
    (T+1)^((range i).filter (· ∈ U)).card * 2 ≤ T^((range i).filter (· ∈ U)).card * x i := by
  induction i with
  | zero => simpa using (show 2 ≤ x 0 by omega)
  | succ i ih =>
    rw [range_add_one, filter_insert]
    by_cases hi : i ∈ U
    · rw [if_pos hi, card_insert_of_notMem (by simp), pow_succ', pow_succ']
      rw [mul_assoc, mul_comm T, mul_assoc]
      apply (Nat.mul_le_mul_left _ ih).trans
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left _ (gain i hi)
    · rw [if_neg hi]
      exact ih.trans (Nat.mul_le_mul_left _ (mono (Nat.le_succ i)))

/- Bound the total number of visits to a fixed height range with the prescribed gain. -/

lemma double_at_count {T c L : ℕ} (tp : 0 < T) (le : T*L ≤ c) :
    T^c*2^L ≤ (T+1)^c := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [pow_add, pow_add, mul_right_comm, pow_mul, pow_mul, ←mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (bernoulli_nat tp) _) (Nat.pow_le_pow_left (by omega) _)

theorem capacity {T L : ℕ} (tp : 0 < T) {x : ℕ → ℕ} (mono : Monotone x) (xp : 1 < x 0)
    (U : Finset ℕ) (gain : ∀ i ∈ U, (T+1)*x i ≤ T*x (i+1))
    (height : ∀ i ∈ U, x i ≤ 2^L) : U.card ≤ T*L := by
  by_contra! bad
  have ne : U.Nonempty := card_pos.mp (by omega)
  let i := U.max' ne
  have im : i ∈ U := U.max'_mem ne
  let c := ((range i).filter (· ∈ U)).card
  have sub : U.erase i ⊆ (range i).filter (· ∈ U) := by
    intro j hj
    obtain ⟨d, m⟩ := mem_erase.mp hj
    exact mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_ne (U.le_max' _ m) d), m⟩
  have le : T*L ≤ c := by
    apply le_trans _ (card_le_card sub)
    rw [card_erase_of_mem im]
    omega
  have lt : T^c*x i < (T+1)^c*2 := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (height i im))
    apply lt_of_le_of_lt (double_at_count tp le)
    have : 0 < (T+1)^c := by positivity
    omega
  exact lt.not_ge (timed_growth mono xp U gain i)

/- Many visits in a prime-indexed cover imply many visits for some one prime. -/

lemma dyadic_large {t T : ℕ} (ht : 16 ≤ t) (td : T = 2^t) :
    2*(T*(6*t^2*T^2)) < T^4 := by
  have aux (j : ℕ) (hj : 16 ≤ j) : 12*j^2 < 2^j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih => rw [pow_succ 2 j]; nlinarith
  have l : 12*t^2 < T := by rw [td]; exact aux t ht
  have tp : 0 < T := by omega
  rw [show 2*(T*(6*t^2*T^2)) = 12*t^2*T^3 by ring, pow_succ' T 3]
  exact Nat.mul_lt_mul_of_pos_right l (by positivity)

lemma repeat_prime {T : ℕ} {I : Finset ℕ} (big : T^4 ≤ I.card)
    (loss : ℕ → Finset ℕ)
    (few : 2*(I \ (Nat.primesLE T).biUnion loss).card < T^4) :
    ∃ p ∈ Nat.primesLE T, T^3 ≤ 2*(loss p).card := by
  by_contra! bad
  let P := Nat.primesLE T
  let D := P.biUnion loss
  have sub : P ⊆ Icc 1 T := fun p m => by
    obtain ⟨l, h⟩ := Nat.mem_primesLE.mp m
    exact mem_Icc.mpr ⟨h.pos, l⟩
  have pc : P.card ≤ T := (card_le_card sub).trans (by simp)
  have cost : 2*D.card ≤ T^4 := by
    calc
      _ ≤ 2*(∑ p ∈ P, (loss p).card) := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ p ∈ P, 2*(loss p).card := mul_sum _ _ _
      _ ≤ ∑ _p ∈ P, T^3 := sum_le_sum (fun p m => (bad p m).le)
      _ = P.card*T^3 := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := by rw [pow_succ' T 3]; exact Nat.mul_le_mul_right _ pc
  have incl : (I ∩ D).card ≤ D.card := card_le_card inter_subset_right
  have join := card_sdiff_add_card_inter I D
  change 2*(I \ D).card < T^4 at few
  omega

/- A repeated drop in the exponent of one prime follows from many concentrated inputs. -/

theorem repeated_drop {x : ℕ → ℕ} (mono : StrictMono x) (pos : ∀ i, 1 < x i)
    (step : ∀ i, x (i+1)+1 = σ 1 (x i))
    {t T : ℕ} (ht : 16 ≤ t) (td : T = 2^t)
    {I J : Finset ℕ} (inside : I ⊆ J) (many : T^4 ≤ I.card)
    (conc : ∀ i ∈ I, ∃ s ⊆ (x i).primeFactors, s.Nonempty ∧ s.card ≤ t ∧
        (∀ p ∈ s, p ≤ T) ∧ (∏ p ∈ (x i).primeFactors \ s, p^(x i).factorization p)^(6*T) ≤ x i) :
    ∃ p ∈ Nat.primesLE T, T^3 ≤ 2*(J.filter fun i => p^T ∣ (x i / (x i).gcd (x (i+1)))).card := by
  let loss := fun p : ℕ => J.filter fun i => p^T ∣ (x i / (x i).gcd (x (i+1)))
  let U := I \ (Nat.primesLE T).biUnion loss
  have gain (i : ℕ) (m : i ∈ U) : (T+1)*x i ≤ T*x (i+1) := by
    obtain ⟨s, sub, ⟨p, h⟩, _, small, _⟩ := conc i (mem_sdiff.mp m).1
    obtain ⟨pr, dv, _⟩ := Nat.mem_primeFactors.mp (sub h)
    exact local_gain (pos i) (mono (Nat.lt_succ_self i)) (step i) pr.one_lt dv (small p h)
  have size (i : ℕ) (m : i ∈ U) : x i ≤ 2^(6*t^2*T^2) := by
    obtain ⟨hm, notin⟩ := mem_sdiff.mp m
    obtain ⟨s, sub, _, c, small, part⟩ := conc i hm
    refine concentrated_height (by have := pos i; omega) (by have := pos (i+1); omega)
      (step i) (by omega) td sub c small ?_ part
    intro p h dv
    have pr := Nat.prime_of_mem_primeFactors (sub h)
    exact notin (mem_biUnion.mpr ⟨p, Nat.mem_primesLE.mpr ⟨small p h, pr⟩,
      mem_filter.mpr ⟨inside hm, dv⟩⟩)
  have cap := capacity (by rw [td]; positivity : 0 < T) mono.monotone (pos 0) U gain size
  exact repeat_prime many loss (lt_of_le_of_lt (Nat.mul_le_mul_left 2 cap) (dyadic_large ht td))

lemma bound_of_prime {n i : ℕ} (hp : ((fun m : ℕ => σ 1 m - 1)^[i] n).Prime) :
    ∃ B : ℕ, ∀ j : ℕ, (fun m => (∑ d ∈ m.divisors, d) - 1)^[j] n ≤ B := by
  let f := fun m : ℕ => σ 1 m - 1
  have fixed : f (f^[i] n) = f^[i] n := by
    change σ 1 (f^[i] n)-1 = f^[i] n
    rw [prime_sigma hp, Nat.add_sub_cancel]
  have pre (j : ℕ) (h : j ≤ i) : f^[j] n ≤ ∑ k ∈ range (i+1), f^[k] n :=
    single_le_sum (f:=fun k => f^[k] n) (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le h))
  refine ⟨∑ k ∈ range (i+1), f^[k] n, fun j => ?_⟩
  simp only [←sigma_one_apply]
  by_cases h : j ≤ i
  · exact pre j h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge h)
  rw [add_comm, Function.iterate_add_apply, Function.iterate_fixed fixed]
  exact pre i le_rfl

theorem main : H1 → H2 → OMA.R_Erdos409_erdos_409_variants_sigma_termination_R1.H2 := by
  intro h1 h2 n hn
  by_cases has : ∃ i : ℕ, ((fun m : ℕ => σ 1 m - 1)^[i] n).Prime
  · obtain ⟨i, hi⟩ := has
    exact bound_of_prime hi
  obtain ⟨mono, pos, step⟩ := orbit_data hn (not_exists.mp has)
  obtain ⟨K, rare⟩ := h2 n hn
  obtain ⟨t, ht, I, inc, big, conc⟩ := h1 n hn (K+16)
  obtain ⟨p, pm, lower⟩ := repeated_drop mono pos step (t:=t) (T:=2^t)
    (by omega) rfl inc big conc
  exact False.elim ((rare t (by omega) p pm).not_ge lower)

end OMA.R_Erdos409_erdos_409_variants_sigma_termination_R1_H2_R2
