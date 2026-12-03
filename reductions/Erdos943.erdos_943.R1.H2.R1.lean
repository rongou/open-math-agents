import OMAReductions.R_Erdos943_erdos_943_R1

/-!
# Coprime weighted sums of powerful numbers

Reduction of Erdős 943, by @KagariLinghuasdo. Divide a representation by its gcd g.
In either normalized summand, each prime occurring to exponent one must divide g.
Collecting these primes gives coprime squarefree coefficients a and b and powerful
cores i and j with ai + bj = n/g. Each of g, a, and b divides n. The resulting
divisor-count factor is subpolynomial. This handles the endpoints 0 and n as well.

The two remaining estimates concern the ordinary coprime sum and the genuinely
weighted coprime sums. See Remark 4.1 of P. Chojecki's Erdős 943 manuscript for the
obstruction to dividing by the gcd without retaining the coefficients.
-/

namespace OMA.R_Erdos943_erdos_943_R1_H2_R1

open Filter Finset
open scoped Classical

set_option maxHeartbeats 750000 in
theorem extract_coefficients :
    let P (x : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ x → p^2 ∣ x
    ∃ c d : ℕ → ℕ, (∀ u, c u ∣ u) ∧ (∀ u, c u * d u = u) ∧
      (∀ u, Squarefree (c u)) ∧ (∀ u, (c u).Coprime (d u)) ∧ (∀ u, P (d u)) ∧
      ∀ g u, P (g*u) → c u ∣ g := by
  let P (x : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ x → p^2 ∣ x

  let singles (u : ℕ) : Finset ℕ := u.primeFactors.filter fun p => ¬p^2 ∣ u
  let coeff (u : ℕ) : ℕ := ∏ p ∈ singles u, p
  let core (u : ℕ) : ℕ := u / coeff u

  have single_prime {u p : ℕ} (h : p ∈ singles u) : p.Prime :=
    (Nat.mem_primeFactors.mp (Finset.mem_filter.mp h).1).1

  have coeff_primes (u : ℕ) : (coeff u).primeFactors = singles u :=
    Nat.primeFactors_prod fun _ h => single_prime h

  have coeff_pos (u : ℕ) : 0 < coeff u :=
    Finset.prod_pos fun _ h => (single_prime h).pos

  have coeff_dvd (u : ℕ) : coeff u ∣ u :=
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans u.prod_primeFactors_dvd

  have coeff_mul_core (u : ℕ) : coeff u * core u = u :=
    Nat.mul_div_cancel' (coeff_dvd u)

  have coeff_squarefree (u : ℕ) : Squarefree (coeff u) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime (f := fun p : ℕ => p)
    · intro p hp q hq hne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (single_prime hp) (single_prime hq)).mpr hne)
    · exact fun _ h => (single_prime h).prime.squarefree

  have coeff_support {u p : ℕ} (hp : p.Prime) (h : p ∣ coeff u) : p ∈ singles u := by
    rw [← coeff_primes]
    exact Nat.mem_primeFactors.mpr ⟨hp, h, (coeff_pos _).ne'⟩

  have coeff_coprime (u : ℕ) : (coeff u).Coprime (core u) := by
    apply Nat.coprime_of_dvd
    intro p hp hd hc
    have hsq : p^2 ∣ u := by
      rw [← coeff_mul_core u, pow_two]
      exact Nat.mul_dvd_mul hd hc
    exact (Finset.mem_filter.mp (coeff_support hp hd)).2 hsq

  have core_powerful (u : ℕ) : P (core u) := by
    intro p hp hc
    by_cases hz : u = 0
    · simp [core, hz]
    have hd : ¬ p ∣ coeff u := by
      intro hd
      exact hp.not_dvd_one ((Nat.coprime_iff_gcd_eq_one.mp (coeff_coprime u)) ▸ (Nat.dvd_gcd hd hc) : p ∣ 1)
    have hpu : p ∣ u := by rw [← coeff_mul_core u]; exact dvd_mul_of_dvd_right hc _
    have hsq : p^2 ∣ u := by
      by_contra hn
      have hmem : p ∈ singles u := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hpu,hz⟩,hn⟩
      exact hd (Finset.dvd_prod_of_mem (fun p : ℕ => p) hmem)
    exact hp.prime.pow_dvd_of_dvd_mul_left 2 hd ((coeff_mul_core u).symm ▸ hsq)

  have coeff_dvd_scale {g u : ℕ} (h : P (g*u)) : coeff u ∣ g := by
    by_cases hzero : g = 0
    · simp [hzero]
    apply dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ ?_) g.prod_primeFactors_dvd
    intro p hmem
    have hp := single_prime hmem
    obtain ⟨hpr, hnot⟩ := Finset.mem_filter.mp hmem
    have hpu := (Nat.mem_primeFactors.mp hpr).2.1
    refine Nat.mem_primeFactors.mpr ⟨hp, ?_, hzero⟩
    by_contra hng
    exact hnot (hp.prime.pow_dvd_of_dvd_mul_left 2 hng (h p hp (dvd_mul_of_dvd_right hpu g)))

  exact ⟨coeff,core,coeff_dvd,coeff_mul_core,coeff_squarefree,coeff_coprime,core_powerful,
    fun _ _ h => coeff_dvd_scale h⟩

theorem count_by_labels (S : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ))
    (f : ℕ → ℕ × ℕ × ℕ) (W : ℕ × ℕ × ℕ → Finset ℕ) (ht : T.Nonempty)
    (hf : ∀ x ∈ S, f x ∈ T) (hw : ∀ x ∈ S, x/(f x).1 ∈ W (f x))
    (hr : ∀ x ∈ S, (f x).1 * (x/(f x).1) = x) :
    ∃ z ∈ T, S.card ≤ (W z).card * T.card := by
  obtain ⟨z,hz,hmax⟩ := Finset.exists_max_image T (fun i => (W i).card) ht
  refine ⟨z,hz,Finset.card_le_mul_card_image_of_maps_to hf _ (fun i hi => le_trans ?_ (hmax i hi))⟩
  apply Finset.card_le_card_of_injOn (fun x => x/i.1)
  · intro x hx
    obtain ⟨hx,hxi⟩ := Finset.mem_filter.mp hx
    change x/i.1 ∈ W i
    rw [← hxi]
    exact hw x hx
  · intro x hx y hy he
    obtain ⟨hx,hxi⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy,hyi⟩ := Finset.mem_filter.mp hy
    have hxr := hr x hx
    have hyr := hr y hy
    rw [hxi] at hxr
    rw [hyi] at hyr
    exact hxr.symm.trans ((congrArg (i.1 * ·) he).trans hyr)

set_option maxHeartbeats 2000000 in
theorem sum_bound (n : ℕ) (hn : 0 < n) :
    let P (x : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ x → p^2 ∣ x
    let reps (n : ℕ) := (range (n+1)).filter fun x => P x ∧ P (n-x)
    let weighted (m a b : ℕ) := (range (m+1)).filter fun u =>
        u.Coprime (m-u) ∧ Squarefree a ∧ Squarefree b ∧ a.Coprime b ∧
          ∃ i j : ℕ, u = a*i ∧ m-u = b*j ∧ a.Coprime i ∧ b.Coprime j ∧ P i ∧ P j
    ∃ m ≤ n, ∃ a b : ℕ, (reps n).card ≤ n.divisors.card^3 * (weighted m a b).card := by
  let P (x : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ x → p^2 ∣ x
  obtain ⟨coeff,core,coeff_dvd,coeff_mul_core,coeff_squarefree,coeff_coprime,core_powerful,hscale⟩ := extract_coefficients
  have coeff_dvd_scale {g u : ℕ} (h : P (g*u)) : coeff u ∣ g := hscale g u h
  let reps (n : ℕ) := (range (n+1)).filter fun x => P x ∧ P (n-x)

  let weighted (m a b : ℕ) := (range (m+1)).filter fun u =>
    u.Coprime (m-u) ∧ Squarefree a ∧ Squarefree b ∧ a.Coprime b ∧
      ∃ i j : ℕ, u = a*i ∧ m-u = b*j ∧ a.Coprime i ∧ b.Coprime j ∧ P i ∧ P j

  let label (n x : ℕ) : ℕ × ℕ × ℕ :=
    let g := x.gcd (n-x)
    (g, coeff (x/g), coeff ((n-x)/g))

  have normalize {n x : ℕ} (hn : 0 < n) (hx : x ∈ reps n) :
      let g := x.gcd (n-x)
      let u := x/g
      let v := (n-x)/g
      g ∣ n ∧ coeff u ∣ g ∧ coeff v ∣ g ∧ g*u = x ∧
        u ∈ weighted (n/g) (coeff u) (coeff v) := by
    obtain ⟨hxlt, hxP, hyP⟩ := Finset.mem_filter.mp hx
    have hxn : x ≤ n := by simpa using hxlt
    let y := n-x
    let g := x.gcd y
    let u := x/g
    let v := y/g
    have hsum : x+y=n := by dsimp [y]; omega
    have hxg : g*u=x := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
    have hyg : g*v=y := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
    have hmul : g*(u+v)=n := by rw [mul_add,hxg,hyg,hsum]
    have hg : 0<g := by
      by_contra! h
      have hz : g=0 := Nat.eq_zero_of_le_zero h
      exact hn.ne' (by simpa [hz] using hmul.symm)
    have huv : n/g=u+v := (congrArg (·/g) hmul.symm).trans (Nat.mul_div_cancel_left _ hg)
    have hcop : u.Coprime v := Nat.coprime_div_gcd_div_gcd hg
    have hab := Nat.Coprime.coprime_dvd_right (coeff_dvd v)
      (Nat.Coprime.coprime_dvd_left (coeff_dvd u) hcop)
    refine ⟨⟨u+v,hmul.symm⟩, coeff_dvd_scale (hxg.symm ▸ hxP),
      coeff_dvd_scale (hyg.symm ▸ hyP), hxg, ?_⟩
    change u ∈ weighted (n/g) (coeff u) (coeff v)
    rw [huv]
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_add_right u v)), ?_⟩
    rw [Nat.add_sub_cancel_left]
    exact ⟨hcop,coeff_squarefree _,coeff_squarefree _,hab,core u,core v,
      (coeff_mul_core _).symm,(coeff_mul_core _).symm,coeff_coprime _,coeff_coprime _,
      core_powerful _,core_powerful _⟩


  change ∃ m ≤ n, ∃ a b : ℕ, (reps n).card ≤ n.divisors.card^3 * (weighted m a b).card
  let T := n.divisors ×ˢ (n.divisors ×ˢ n.divisors)
  let W (t : ℕ × ℕ × ℕ) := weighted (n/t.1) t.2.1 t.2.2
  have h1 : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,hn.ne'⟩
  have hT : T.Nonempty := ⟨(1,1,1),Finset.mem_product.mpr ⟨h1,Finset.mem_product.mpr ⟨h1,h1⟩⟩⟩
  have hmaps : ∀ x ∈ reps n, label n x ∈ T := by
    intro x hx
    obtain ⟨hg,ha,hb,-,-⟩ := normalize hn hx
    exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hg,hn.ne'⟩,
      Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨ha.trans hg,hn.ne'⟩,
        Nat.mem_divisors.mpr ⟨hb.trans hg,hn.ne'⟩⟩⟩
  obtain ⟨z,_,hc⟩ := count_by_labels (reps n) T (label n) W hT hmaps
    (fun x hx => (normalize hn hx).2.2.2.2) (fun x hx => (normalize hn hx).2.2.2.1)
  refine ⟨n/z.1,Nat.div_le_self ..,z.2.1,z.2.2,?_⟩
  have hsize : T.card = n.divisors.card^3 := by simp only [T,Finset.card_product]; ring
  rw [hsize,Nat.mul_comm] at hc
  exact hc

-- The following divisor estimate is reused from @yuka30240's Erdős 1109 reduction R2.
-- These two divisor estimates are adapted from @mattdorman, open-math-agents
-- commit 31c7aaa8a168df5860b5e00b8ec84bb8a9d104d0, based on OpenAI math
-- commit adc7f1241b42e322a6451854ab7e4b4c146bf78a under Apache-2.0.
private theorem succ_le_geometric (r : ℝ) (hr : 1 < r) (a : ℕ) :
    (a : ℝ) + 1 ≤ (1 + (r - 1)⁻¹) * r ^ a := by
  have h₁ := a.cast_le_pow_div_sub hr
  have h₂ : (1 : ℝ) ≤ r ^ a := one_le_pow₀ hr.le
  calc
    (a : ℝ) + 1 ≤ r ^ a / (r - 1) + r ^ a := add_le_add h₁ h₂
    _ = (1 + (r - 1)⁻¹) * r ^ a := by ring

private theorem divisors_card_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  let r : ℝ := (2 : ℝ) ^ ε
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) hε
  let c : ℝ := 1 + (r - 1)⁻¹
  have hc : 1 ≤ c := by
    have hh : 0 ≤ (r - 1)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hr.le)
    dsimp [c]
    linarith
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have ht : Tendsto (fun p : ℕ => (p : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop (2 : ℝ)))
  refine ⟨c ^ N, pow_pos hc0 _, ?_⟩
  intro n
  by_cases hn : n = 0
  · simp [hn, Real.zero_rpow hε.ne']
  have hfactor (p : ℕ) (hp : p ∈ n.primeFactors) :
      (n.factorization p : ℝ) + 1 ≤
        (if p < N then c else 1) * ((p : ℝ) ^ ε) ^ n.factorization p := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    by_cases hsmall : p < N
    · rw [if_pos hsmall]
      exact (succ_le_geometric r hr _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hp2 hε.le) _)
        hc0.le)
    · rw [if_neg hsmall, one_mul]
      have hh : (n.factorization p : ℝ) + 1 ≤ (2 : ℝ) ^ n.factorization p := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n.factorization p))
      exact hh.trans (pow_le_pow_left₀ (by norm_num) (hN p (Nat.le_of_not_gt hsmall)) _)
  have hconstant : (∏ p ∈ n.primeFactors, if p < N then c else 1) ≤ c ^ N := by
    rw [Finset.prod_ite]
    simp only [Finset.prod_const_one, mul_one, Finset.prod_const]
    apply pow_le_pow_right₀ hc
    exact (Finset.card_le_card (show n.primeFactors.filter (fun p => p < N) ⊆
      Finset.range N from fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)).trans
        (by rw [Finset.card_range])
  have hpowers : (∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ n.factorization p) =
      (n : ℝ) ^ ε := by
    simp_rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _) ε,
      mul_comm ε, Real.rpow_natCast_mul (Nat.cast_nonneg _) _ ε]
    rw [Real.finsetProd_rpow _ _ (fun _ _ => by positivity)]
    congr 1
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
  calc
    (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
      rw [Nat.card_divisors hn]
      push_cast
      rfl
    _ ≤ ∏ p ∈ n.primeFactors,
        (if p < N then c else 1) * ((p : ℝ) ^ ε) ^ n.factorization p :=
      Finset.prod_le_prod (fun p _ => by positivity) hfactor
    _ = (∏ p ∈ n.primeFactors, if p < N then c else 1) * (n : ℝ) ^ ε := by
      rw [Finset.prod_mul_distrib, hpowers]
    _ ≤ c ^ N * (n : ℝ) ^ ε := mul_le_mul_of_nonneg_right hconstant (by positivity)

theorem divisor_powers (k : ℕ) (hk : 0 < k) :
    ∃ N : ℕ, ∀ n ≥ N, n.divisors.card ^ k ≤ n := by
  let l := 2*k
  have hl : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by dsimp [l]; omega)
  obtain ⟨C,hC,h⟩ := divisors_card_le_rpow (1/(l:ℝ)) (by positivity)
  obtain ⟨N,hN⟩ := exists_nat_ge (C^l)
  refine ⟨N,fun n hn => ?_⟩
  have hc : C^l ≤ n := hN.trans (by exact_mod_cast hn)
  have hx := pow_le_pow_left₀ (by positivity) (h n) l
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity : 0 ≤ (n:ℝ)),
    one_div_mul_cancel hl.ne',Real.rpow_one] at hx
  have hx' : (n.divisors.card : ℝ)^l ≤ (n:ℝ)*(n:ℝ) :=
    hx.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  have hnat : n.divisors.card ^ l ≤ n*n := by exact_mod_cast hx'
  have hsq : (n.divisors.card ^ k)^2 ≤ n^2 := by
    rw [← pow_mul, Nat.mul_comm k 2, pow_two n]
    exact hnat
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hsq

/-- Uniform subpolynomial growth for the ordinary coprime powerful sum. -/
def H1 : Prop :=
  let P (x : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ x → p^2 ∣ x
  ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≤ n,
    ((range (m+1)).filter fun u => u.Coprime (m-u) ∧ P u ∧ P (m-u)).card ^ k ≤ n

/-- Uniform subpolynomial growth for primitive sums with nontrivial squarefree coefficients.
The definition of weighted enforces that the scaled summands are coprime. -/
def H2 : Prop :=
  let P (x : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ x → p^2 ∣ x
  let weighted (m a b : ℕ) := (range (m+1)).filter fun u =>
      u.Coprime (m-u) ∧ Squarefree a ∧ Squarefree b ∧ a.Coprime b ∧
        ∃ i j : ℕ, u = a*i ∧ m-u = b*j ∧ a.Coprime i ∧ b.Coprime j ∧ P i ∧ P j
  ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≤ n, ∀ a b : ℕ,
  (a ≠ 1 ∨ b ≠ 1) → (weighted m a b).card ^ k ≤ n

theorem main : H1 → H2 → OMA.R_Erdos943_erdos_943_R1.H2 := by
  let P (x : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ x → p^2 ∣ x
  let reps (n : ℕ) := (range (n+1)).filter fun x => P x ∧ P (n-x)
  let weighted (m a b : ℕ) := (range (m+1)).filter fun u =>
      u.Coprime (m-u) ∧ Squarefree a ∧ Squarefree b ∧ a.Coprime b ∧
        ∃ i j : ℕ, u = a*i ∧ m-u = b*j ∧ a.Coprime i ∧ b.Coprime j ∧ P i ∧ P j
  intro h1 h2 k hk
  obtain ⟨D,hD⟩ := divisor_powers (6*k) (by omega)
  obtain ⟨A,hA⟩ := h1 (2*k) (by omega)
  obtain ⟨B,hB⟩ := h2 (2*k) (by omega)
  refine ⟨max 1 (max D (max A B)),fun n hn => ?_⟩
  change (reps n).card^k ≤ n
  have hbound : ∃ m ≤ n, ∃ a b : ℕ, (reps n).card ≤ n.divisors.card^3 * (weighted m a b).card := sum_bound n (by omega)
  obtain ⟨m,hm,a,b,hcount⟩ := hbound
  have hw : (weighted m a b).card ^ (2*k) ≤ n := by
    by_cases ha : a=1
    · by_cases hb : b=1
      · subst a
        subst b
        simpa [weighted] using hA n (by omega) m hm
      · exact hB n (by omega) m hm a b (Or.inr hb)
    · exact hB n (by omega) m hm a b (Or.inl ha)
  have hd : (n.divisors.card ^ 3) ^ (2*k) ≤ n := by
    rw [← pow_mul, ← Nat.mul_assoc]
    exact hD n (by omega)
  have hsq : ((reps n).card^k)^2 ≤ n^2 := calc
    _ = (reps n).card^(2*k) := by rw [← pow_mul,Nat.mul_comm k 2]
    _ ≤ (n.divisors.card^3 * (weighted m a b).card)^(2*k) := Nat.pow_le_pow_left hcount _
    _ = _ := mul_pow _ _ _
    _ ≤ n*n := Nat.mul_le_mul hd hw
    _ = _ := by ring
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hsq

end OMA.R_Erdos943_erdos_943_R1_H2_R1
