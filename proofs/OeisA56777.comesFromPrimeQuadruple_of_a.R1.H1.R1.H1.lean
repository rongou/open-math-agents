import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H1_R1
import Mathlib

/-!
The remaining four-divisible cases of A056777 cannot occur. For an odd number all of
whose prime factors are at least 11, the Euler product gives sigma(u)*phi(u) >= 19u^2/20.
The totient jump excludes the small prime factors at the partner of 4*7^e or 4*11^e.
Its sigma-phi product is therefore at least 57/64 of its square, contradicting the
explicit prime-power endpoint product and the fixed distance twelve.
-/
open scoped BigOperators
open ArithmeticFunction

private lemma odd_range_bound (N : ℕ) :
    (19/20 : ℚ) + 1 / (4 * (N:ℚ) + 20) ≤
      ∏ k ∈ Finset.range N, (1 - 1 / ((2 * (k:ℚ) + 11)^2)) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.prod_range_succ]
    have hN : (0:ℚ) ≤ N := Nat.cast_nonneg _
    have hf : (0:ℚ) ≤ 1 - 1 / (2 * (N:ℚ) + 11)^2 := by
      apply sub_nonneg.mpr
      exact (div_le_one (by positivity)).mpr (by nlinarith)
    have hstep : (19/20 : ℚ) + 1 / (4 * ((N:ℚ)+1) + 20) ≤
        ((19/20 : ℚ) + 1 / (4 * (N:ℚ) + 20)) *
          (1 - 1 / (2 * (N:ℚ) + 11)^2) := by
      field_simp
      nlinarith [sq_nonneg (N:ℚ)]
    push_cast
    exact hstep.trans (mul_le_mul_of_nonneg_right ih hf)

private lemma rough_prime_product (u : ℕ)
    (hp : ∀ p ∈ u.primeFactors, 11 ≤ p) :
    (19/20 : ℚ) ≤ ∏ p ∈ u.primeFactors, (1 - 1 / (p:ℚ)^2) := by
  let T := (Finset.range u).image (fun k => 2*k+11)
  have hsub : u.primeFactors ⊆ T := by
    intro p hpm
    have hple := Nat.le_of_mem_primeFactors hpm
    have hplo := hp p hpm
    obtain ⟨k, hk⟩ := (Nat.prime_of_mem_primeFactors hpm).odd_of_ne_two (by omega)
    apply Finset.mem_image.mpr
    exact ⟨k-5, Finset.mem_range.mpr (by omega), by omega⟩
  have hT : ∀ p ∈ T, (11:ℚ) ≤ p := by
    intro p hpm
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hpm
    push_cast
    linarith [Nat.cast_nonneg (α := ℚ) k]
  have hcompare : (∏ p ∈ T, (1 - 1 / (p:ℚ)^2)) ≤
      ∏ p ∈ u.primeFactors, (1 - 1 / (p:ℚ)^2) := by
    apply Finset.prod_le_prod_of_subset_of_le_one hsub
    · intro p hpm
      have := hT p hpm
      apply sub_nonneg.mpr
      exact (div_le_one (by positivity)).mpr (by nlinarith)
    · intro p _ _
      exact sub_le_self _ (by positivity)
  have hprod : (∏ p ∈ T, (1 - 1 / (p:ℚ)^2)) =
      ∏ k ∈ Finset.range u, (1 - 1 / (2 * (k:ℚ) + 11)^2) := by
    dsimp [T]
    rw [Finset.prod_image (by intro a _ b _ hab; dsimp at hab; omega)]
    simp
  rw [hprod] at hcompare
  exact (le_add_of_nonneg_right (by positivity)).trans ((odd_range_bound u).trans hcompare)

private lemma prime_power_sigma_phi (p k : ℕ) (hp : p.Prime) (hk : 0 < k) :
    ((p ^ k : ℕ) : ℚ)^2 * (1 - 1 / (p:ℚ)^2) ≤
      (sigma 1 (p^k):ℚ) * (Nat.totient (p^k):ℚ) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hsum : p^(l+1) + p^l ≤ sigma 1 (p^(l+1)) := by
    rw [sigma_one_apply_prime_pow hp]
    have hs : ({l, l+1} : Finset ℕ) ⊆ Finset.range (l+1+1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => p^j) hs (by intros; positivity)
    simpa [Finset.sum_pair (show l ≠ l+1 by omega), add_comm] using this
  have hcast : ((p^(l+1):ℕ):ℚ) + (p^l:ℕ) ≤ (sigma 1 (p^(l+1)):ℚ) := by exact_mod_cast hsum
  rw [Nat.totient_prime_pow_succ hp]
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hple : 1 ≤ p := hp.one_lt.le
  have hphi : (0:ℚ) ≤ ((p^l * (p-1):ℕ):ℚ) := Nat.cast_nonneg _
  have heq : ((p^(l+1):ℕ):ℚ)^2 * (1 - 1 / (p:ℚ)^2) =
      (((p^(l+1):ℕ):ℚ) + (p^l:ℕ)) * ((p^l*(p-1):ℕ):ℚ) := by
    push_cast [Nat.cast_sub hple]
    simp only [pow_succ]
    field_simp
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_right hcast hphi

private lemma sigma_phi_euler_lower (u : ℕ) (hu : 0 < u) :
    (u:ℚ)^2 * (∏ p ∈ u.primeFactors, (1 - 1 / (p:ℚ)^2)) ≤
      (sigma 1 u:ℚ) * (u.totient:ℚ) := by
  have hsigma : (sigma 1 u:ℚ) =
      ∏ p ∈ u.primeFactors, (sigma 1 (p ^ u.factorization p):ℚ) := by
    have h := isMultiplicative_sigma.multiplicative_factorization (sigma 1) hu.ne'
    rw [Finsupp.prod, Nat.support_factorization] at h
    exact_mod_cast h
  have hphi : (u.totient:ℚ) =
      ∏ p ∈ u.primeFactors, (Nat.totient (p ^ u.factorization p):ℚ) := by
    have h := Nat.multiplicative_factorization Nat.totient (@Nat.totient_mul) Nat.totient_one hu.ne'
    rw [Finsupp.prod, Nat.support_factorization] at h
    exact_mod_cast h
  have huProd : (u:ℚ) = ∏ p ∈ u.primeFactors, ((p ^ u.factorization p:ℕ):ℚ) := by
    have h := Nat.prod_factorization_pow_eq_self hu.ne'
    rw [Finsupp.prod, Nat.support_factorization] at h
    exact_mod_cast h.symm
  rw [hsigma, hphi, ← Finset.prod_mul_distrib, huProd, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro p hp
    apply mul_nonneg (sq_nonneg _)
    have hple : (2:ℚ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    apply sub_nonneg.mpr
    exact (div_le_one (by positivity)).mpr (by nlinarith)
  · intro p hp
    apply prime_power_sigma_phi p _ (Nat.prime_of_mem_primeFactors hp)
    exact (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hu.ne' (Nat.dvd_of_mem_primeFactors hp)

private lemma rough_sigma_phi (u : ℕ) (hu : 0 < u)
    (hp : ∀ p ∈ u.primeFactors, 11 ≤ p) :
    19*u^2 ≤ 20*(sigma 1 u)*u.totient := by
  have h := (mul_le_mul_of_nonneg_left (rough_prime_product u hp) (sq_nonneg (u:ℚ))).trans
    (sigma_phi_euler_lower u hu)
  have hr : (19:ℚ)*(u:ℚ)^2 ≤ 20*(sigma 1 u:ℚ)*(u.totient:ℚ) := by nlinarith
  exact_mod_cast hr


open scoped ArithmeticFunction.sigma
open ArithmeticFunction OeisA56777

private lemma pf_totient_bound {p n : ℕ} (hp : p.Prime) (hd : p ∣ n) :
    p*n.totient   ≤   (p-1)*n :=  by
  induction n using Nat.strong_induction_on with
  | h n ih  => 
    obtain ⟨a, rfl⟩ :=  hd
    by_cases ha : a  =  0
    · simp [ha]
    by_cases hpa : p ∣ a
    · rw [Nat.totient_mul_of_prime_of_dvd hp hpa]
      have ha0 : 0  <  a :=  Nat.pos_of_ne_zero ha
      have hlt : a  <  p*a :=  by nlinarith [Nat.mul_le_mul_right a hp.two_le]
      have h :=  Nat.mul_le_mul_left p (ih a hlt hpa)
      nlinarith
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp hpa]
      have h :=  Nat.mul_le_mul_left (p*(p-1)) a.totient_le
      nlinarith

private lemma odd_power_mod8 (p e : ℕ) (he : Odd e) (hpodd : Odd p) : p^e %8  =  p%8 :=  by
  obtain ⟨a, rfl⟩ :=  he
  have : p%8 ∈ ({1,3,5,7}:Finset ℕ) → p^(2*a+1)%8  =  p%8 :=  by
    intro hp
    induction a with
    | zero  =>  simp
    | succ a ih  => 
      rw [show 2*(a+1)+1 = (2*a+1)+2 by omega, pow_add, Nat.mul_mod, ih, Nat.pow_mod]
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with hp | hp | hp | hp  <;> rw [hp]
  apply this
  have hp :=  Nat.odd_iff.mp hpodd
  simp only [Finset.mem_insert,Finset.mem_singleton]
  omega

private lemma endpoint_data (p e m : ℕ) (hp : p = 7  ∨  p = 11) (_he : Odd e) (he3 : 3  ≤  e)
    (hm : m = 4*p^e) :
    1372  ≤  m  ∧  8*(σ 1 m)*m.totient   ≤   7*m^2  ∧ 
    2*(σ 1 m)   ≤   5*m  ∧  2*m.totient   ≤   m  ∧ 
    (p = 7 → 7*m.totient = 3*m)  ∧  (p = 11 → 11*m.totient = 5*m) :=  by
  have hpp : p.Prime :=  by rcases hp with rfl | rfl  <;>  norm_num
  have hpodd : Odd p := by rcases hp with rfl | rfl <;> decide
  have hcop : Nat.Coprime 4 (p^e) :=  by
    have h :=  hpodd.coprime_two_left.pow 2 e
    simpa using h
  have hφ : m.totient  =  2*(p^(e-1)*(p-1)) :=  by
    rw [hm,Nat.totient_mul hcop,Nat.totient_prime_pow hpp (by omega)]
    rw [show Nat.totient 4 = 2 by decide]
  have hσ : σ 1 m  =  7*(σ 1 (p^e)) :=  by
    rw [hm,isMultiplicative_sigma.map_mul_of_coprime hcop]
    rw [show σ 1 4 = 7 by decide]
  have hgeo : (p-1)*(σ 1 (p^e))+1 = p^(e+1) :=  by
    rw [sigma_one_apply_prime_pow hpp]
    have h :=  geom_sum_mul_add (p-1) (e+1)
    have hp1 : p-1+1 = p :=  by have :=  hpp.two_le; omega
    simpa only [hp1, mul_comm] using h
  have hpow : p^e = p*p^(e-1) :=  by rw [←pow_succ',Nat.sub_add_cancel (by omega : 1  ≤  e)]
  have hpow2 : p^(e+1) = p*p*(p^(e-1)) :=  by rw [pow_succ,hpow];ring
  have ha : 0 < p^(e-1) :=  pow_pos hpp.pos _
  have hge : 7^3  ≤  p^e :=  by
    calc 7^3   ≤   p^3 :=  Nat.pow_le_pow_left (by rcases hp with rfl | rfl  <;>  omega) 3
         _   ≤   p^e :=  Nat.pow_le_pow_right hpp.pos he3
  have hmin : 1372  ≤  m :=  by rw [hm]; norm_num at hge;omega
  rw [hpow2] at hgeo
  rw [hpow] at hm
  rcases hp with rfl | rfl
  all_goals norm_num at hφ hgeo hm
  · have hmul := congrArg (fun z:ℕ => z*7^(e-1)) hgeo
    have hprod : 8*(σ 1 m)*m.totient +112*7^(e-1) = 7*m^2 :=  by
      rw [hφ,hσ]
      nlinarith [hmul]
    refine ⟨hmin,by omega,?_,?_,?_,?_⟩
    · rw [hσ]; omega
    · omega
    · intro _;omega
    · omega
  · have hmul :=  congrArg (fun z:ℕ  =>  z*11^(e-1)) hgeo
    have hprod : 8*(σ 1 m)*m.totient +112*11^(e-1) = 7*m^2 :=  by
      rw [hφ,hσ]
      nlinarith [hmul]
    refine ⟨hmin,by omega,?_,?_,?_,?_⟩
    · rw [hσ];omega
    · omega
    · omega
    · intro _;omega

private lemma partner_primes (u v : ℕ) (ho : Odd u)
    (hv : (v=8*u ∧ v.totient=4*u.totient) ∨
      (v=16*u ∧ v.totient=8*u.totient))
    (hfive : 2*v < 5*v.totient)
    (hseven : 3*v < 7*v.totient ∨ ¬7∣v) :
    ∀ p ∈ u.primeFactors, 11  ≤  p := by
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  have hb := pf_totient_bound hprime hd
  by_contra hlt
  have hs : p=2 ∨ p=3 ∨ p=5 ∨ p=7 := by
    interval_cases p <;> first | omega | norm_num at hprime
  rcases hs with rfl | rfl | rfl | rfl
  · exact ho.not_two_dvd_nat hd
  · rcases hv with ⟨hv,hφ⟩ | ⟨hv,hφ⟩ <;> rw [hφ,hv] at hfive <;> norm_num at hb <;> omega
  · rcases hv with ⟨hv,hφ⟩ | ⟨hv,hφ⟩ <;> rw [hφ,hv] at hfive <;> norm_num at hb <;> omega
  · rcases hseven with hseven | hseven
    · rcases hv with ⟨hv,hφ⟩ | ⟨hv,hφ⟩ <;> rw [hφ,hv] at hseven <;> norm_num at hb <;> omega
    · apply hseven
      rcases hv with ⟨hv,_⟩ | ⟨hv,_⟩ <;> rw [hv] <;> exact dvd_mul_of_dvd_right hd _

private lemma partner_product (u v : ℕ) (ho : Odd u)
    (hv : v=8*u ∨ v=16*u) (hr : 19*u^2 ≤ 20*(σ 1 u)*u.totient) :
    57*v^2 ≤ 64*(σ 1 v)*v.totient := by
  have hcop8 : Nat.Coprime 8 u := by simpa using ho.coprime_two_left.pow_left 3
  have hcop16 : Nat.Coprime 16 u := by simpa using ho.coprime_two_left.pow_left 4
  rcases hv with rfl | rfl
  · rw [Nat.totient_mul hcop8,isMultiplicative_sigma.map_mul_of_coprime hcop8,
      show Nat.totient 8=4 by decide,show σ 1 8=15 by decide]
    nlinarith
  · rw [Nat.totient_mul hcop16,isMultiplicative_sigma.map_mul_of_coprime hcop16,
      show Nat.totient 16=8 by decide,show σ 1 16=31 by decide]
    nlinarith

private lemma product_contradiction (m v : ℕ) (hm : 1372 ≤ m)
    (hp : 8*(σ 1 m)*m.totient  ≤  7*m^2)
    (hs : 2*(σ 1 m) ≤ 5*m) (hf : 2*m.totient ≤ m)
    (hv : 57*v^2 ≤ 64*(σ 1 v)*v.totient)
    (hgap : (v=m+12 ∧ σ 1 v=σ 1 m+12 ∧ v.totient=m.totient+12) ∨
      (m=v+12 ∧ σ 1 m=σ 1 v+12 ∧ m.totient=v.totient+12)) : False := by
  have hsum : σ 1 m+m.totient ≤ 3*m := by omega
  have hsq := Nat.mul_le_mul_right m hm
  rcases hgap with ⟨hgap,hσ,hφ⟩ | ⟨hgap,hσ,hφ⟩
  · rw [hσ,hφ] at hv
    nlinarith
  · have hle : (σ 1 v)*v.totient ≤ (σ 1 m)*m.totient := Nat.mul_le_mul (by omega) (by omega)
    nlinarith

private lemma prime_power_core
    (rough : ∀ u : ℕ, 0 < u → (∀ p ∈ u.primeFactors, 11 ≤ p) →
      19*u^2 ≤ 20*(σ 1 u)*u.totient)
    (p e m v : ℕ) (hp : p=7 ∨ p=11) (he : Odd e) (he3 : 3 ≤ e)
    (hm : m=4*p^e)
    (hgap : (v=m+12 ∧ σ 1 v=σ 1 m+12 ∧ v.totient=m.totient+12) ∨
      (p=7 ∧ m=v+12 ∧ σ 1 m=σ 1 v+12 ∧ m.totient=v.totient+12)) : False := by
  obtain ⟨hmin,hprod,hσb,hφb,hφ7,hφ11⟩ := endpoint_data p e m hp he he3 hm
  have hpodd : Odd p := by rcases hp with rfl | rfl <;> decide
  have hmod := odd_power_mod8 p e he hpodd
  have hm16 : m%16=12 := by rcases hp with rfl | rfl <;> norm_num at hmod <;> omega
  have hdecomp : ∃ u, Odd u ∧
      ((v=8*u ∧ v.totient=4*u.totient) ∨ (v=16*u ∧ v.totient=8*u.totient)) := by
    rcases hgap with ⟨hgap,_,_⟩ | ⟨rfl,hgap,_,_⟩
    · have hv16 : v%16=8 := by omega
      have ho : Odd (v/8) := by rw [Nat.odd_iff]; omega
      have hv : v=8*(v/8) := by omega
      have hc : Nat.Coprime 8 (v/8) := by simpa using ho.coprime_two_left.pow_left 3
      refine ⟨v/8,ho,Or.inl ⟨hv,?_⟩⟩
      rw [hv,Nat.totient_mul hc,show Nat.totient 8=4 by decide]
      simp
    · norm_num at hmod
      have hv32 : v%32=16 := by omega
      have ho : Odd (v/16) := by rw [Nat.odd_iff]; omega
      have hv : v=16*(v/16) := by omega
      have hc : Nat.Coprime 16 (v/16) := by simpa using ho.coprime_two_left.pow_left 4
      refine ⟨v/16,ho,Or.inr ⟨hv,?_⟩⟩
      rw [hv,Nat.totient_mul hc,show Nat.totient 16=8 by decide]
      simp
  obtain ⟨u,ho,hv⟩ := hdecomp
  have hfive : 2*v < 5*v.totient := by
    rcases hgap with ⟨hgap,_,hφ⟩ | ⟨hp7,hgap,_,hφ⟩
    · rcases hp with hp | hp
      · have h := hφ7 hp; omega
      · have h := hφ11 hp;omega
    · have h := hφ7 hp7;omega
  have hseven : 3*v < 7*v.totient ∨ ¬7∣v := by
    rcases hgap with ⟨hgap,_,hφ⟩ | ⟨hp7,hgap,_,hφ⟩
    · left
      rcases hp with hp | hp
      · have h := hφ7 hp;omega
      · have h := hφ11 hp;omega
    · right
      have h7m : 7∣m := by
        rw [hp7] at hm
        refine ⟨4*7^(e-1),?_⟩
        rw [hm,show (7:ℕ)^e=7*7^(e-1) by rw [←pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ e)]]
        ring
      intro h7v
      obtain ⟨a,ha⟩ := h7m
      obtain ⟨b,hb⟩ := h7v
      omega
  have hprimes := partner_primes u v ho hv hfive hseven
  have hlower := partner_product u v ho (hv.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
    (rough u ho.pos hprimes)
  apply product_contradiction m v hmin hprod hσb hφb hlower
  rcases hgap with h | ⟨_,h⟩
  · exact Or.inl h
  · exact Or.inr h

theorem OMA.solution : OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H1_R1.H1 := by
  intro n e hA he he3 hs
  obtain ⟨_,_,hφ,hσ⟩ := hA
  rcases hs with hn | hn | hn
  · exact prime_power_core rough_sigma_phi 7 e n (n+12) (Or.inl rfl) he he3 hn
      (Or.inl ⟨rfl,hσ,hφ⟩)
  · exact prime_power_core rough_sigma_phi 7 e (n+12) n (Or.inl rfl) he he3 hn
      (Or.inr ⟨rfl,rfl,hσ,hφ⟩)
  · exact prime_power_core rough_sigma_phi 11 e n (n+12) (Or.inr rfl) he he3 hn
      (Or.inl ⟨rfl,hσ,hφ⟩)
