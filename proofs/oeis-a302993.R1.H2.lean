import OMAReductions.R_oeis_a302993_R1
import Mathlib
/- The smoothing, prime-block antichain, and rough-tail convergence arguments are adapted from proofs/oeis-a302994.lean (cb93efc5c28aad714ddeb5603a511f3261bdf0df), credited to @Adventure-Works-LLC. We establish the different unitary prime-power factors and their comparison with the same majorant. -/
open scoped BigOperators
open OMA.S_oeis_a302993
namespace UnitaryDensity
section Analytic
open scoped Classical
def unitaryDivisors (m : ℕ) := m.divisors.filter (fun u => Nat.Coprime u (m / u))
lemma usigma_eq_sum (k : ℕ) : usigma k = ∑ d ∈ unitaryDivisors k,d := rfl
lemma mem_unitaryDivisors_iff {m u : ℕ} :
    u ∈ unitaryDivisors m ↔ u ∣ m ∧ m ≠ 0 ∧ Nat.Coprime u (m / u) := by
  simp [unitaryDivisors, Nat.mem_divisors, and_assoc]

lemma one_mem_unitaryDivisors {m : ℕ} (hm : m ≠ 0) : 1 ∈ unitaryDivisors m := by
  rw [mem_unitaryDivisors_iff]
  exact ⟨one_dvd m, hm, Nat.coprime_one_left _⟩

lemma self_mem_unitaryDivisors {m : ℕ} (hm : m ≠ 0) : m ∈ unitaryDivisors m := by
  rw [mem_unitaryDivisors_iff]
  refine ⟨dvd_refl m, hm, ?_⟩
  rw [Nat.div_self (Nat.pos_of_ne_zero hm)]
  exact Nat.coprime_one_right m

lemma unitaryDivisors_one : unitaryDivisors 1 = {1} := by
  ext u
  rw [mem_unitaryDivisors_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hd, -, -⟩
    exact Nat.eq_one_of_dvd_one hd
  · rintro rfl
    exact ⟨dvd_refl 1, one_ne_zero, by simp⟩

lemma unitaryDivisors_mul {m n : ℕ} (hcop : Nat.Coprime m n) (hm : m ≠ 0) (hn : n ≠ 0) :
    unitaryDivisors (m * n) =
      (unitaryDivisors m ×ˢ unitaryDivisors n).image (fun p => p.1 * p.2) := by
  ext u
  rw [mem_unitaryDivisors_iff, Finset.mem_image]
  constructor
  · rintro ⟨hdvd, -, hcu⟩
    have hu1_dvd : u.gcd m ∣ m := Nat.gcd_dvd_right u m
    have hu2_dvd : u.gcd n ∣ n := Nat.gcd_dvd_right u n
    have hu_eq : u = u.gcd m * u.gcd n := by
      have h1 : u.gcd (m * n) = u.gcd m * u.gcd n := Nat.Coprime.gcd_mul u hcop
      rwa [Nat.gcd_eq_left hdvd] at h1
    have hdiv_eq : m * n / u = (m / u.gcd m) * (n / u.gcd n) := by
      have h1 : m = u.gcd m * (m / u.gcd m) := (Nat.mul_div_cancel' hu1_dvd).symm
      have h2 : n = u.gcd n * (n / u.gcd n) := (Nat.mul_div_cancel' hu2_dvd).symm
      have hu_pos : 0 < u :=
        Nat.pos_of_dvd_of_pos hdvd (Nat.mul_pos (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn))
      have heq : m * n = u * ((m / u.gcd m) * (n / u.gcd n)) := by
        calc m * n = (u.gcd m * (m / u.gcd m)) * (u.gcd n * (n / u.gcd n)) := by rw [← h1, ← h2]
          _ = (u.gcd m * u.gcd n) * ((m / u.gcd m) * (n / u.gcd n)) := by ring
          _ = u * ((m / u.gcd m) * (n / u.gcd n)) := by rw [← hu_eq]
      rw [heq, Nat.mul_div_cancel_left _ hu_pos]
    have hcu' : Nat.Coprime (u.gcd m * u.gcd n) ((m / u.gcd m) * (n / u.gcd n)) := by
      rwa [← hu_eq, ← hdiv_eq]
    refine ⟨(u.gcd m, u.gcd n), Finset.mem_product.2 ⟨?_, ?_⟩, hu_eq.symm⟩
    · rw [mem_unitaryDivisors_iff]
      exact ⟨hu1_dvd, hm, (hcu'.coprime_mul_right).coprime_mul_right_right⟩
    · rw [mem_unitaryDivisors_iff]
      exact ⟨hu2_dvd, hn, (hcu'.coprime_mul_left).coprime_mul_left_right⟩
  · rintro ⟨⟨u1, u2⟩, hmem, rfl⟩
    rcases Finset.mem_product.1 hmem with ⟨h1, h2⟩
    rw [mem_unitaryDivisors_iff] at h1 h2
    rcases h1 with ⟨hd1, -, hc1⟩
    rcases h2 with ⟨hd2, -, hc2⟩
    have hu1_pos : 0 < u1 := Nat.pos_of_dvd_of_pos hd1 (Nat.pos_of_ne_zero hm)
    have hu2_pos : 0 < u2 := Nat.pos_of_dvd_of_pos hd2 (Nat.pos_of_ne_zero hn)
    have hdiv_eq : m * n / (u1 * u2) = (m / u1) * (n / u2) := by
      have hm1 : m = u1 * (m / u1) := (Nat.mul_div_cancel' hd1).symm
      have hn1 : n = u2 * (n / u2) := (Nat.mul_div_cancel' hd2).symm
      have heq : m * n = (u1 * u2) * ((m / u1) * (n / u2)) := by
        calc m * n = (u1 * (m / u1)) * (u2 * (n / u2)) := by rw [← hm1, ← hn1]
          _ = (u1 * u2) * ((m / u1) * (n / u2)) := by ring
      rw [heq, Nat.mul_div_cancel_left _ (Nat.mul_pos hu1_pos hu2_pos)]
    refine ⟨mul_dvd_mul hd1 hd2, mul_ne_zero hm hn, ?_⟩
    rw [hdiv_eq]
    have h_u1_n : Nat.Coprime u1 (n / u2) :=
      (hcop.coprime_dvd_left hd1).coprime_dvd_right (Nat.div_dvd_of_dvd hd2)
    have h_u2_m : Nat.Coprime u2 (m / u1) :=
      (hcop.symm.coprime_dvd_left hd2).coprime_dvd_right (Nat.div_dvd_of_dvd hd1)
    exact (hc1.mul_right h_u1_n).mul_left (h_u2_m.mul_right hc2)

lemma unitaryDivisors_prime_pow {p e : ℕ} (hp : p.Prime) (_he : 0 < e) :
    unitaryDivisors (p ^ e) = {1, p ^ e} := by
  ext u
  rw [mem_unitaryDivisors_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hdvd, -, hcu⟩
    rcases (Nat.dvd_prime_pow hp).1 hdvd with ⟨a, ha, rfl⟩
    have hdiv : p ^ e / p ^ a = p ^ (e - a) := by
      have h1 : p ^ e = p ^ a * p ^ (e - a) := by rw [← pow_add, Nat.add_sub_of_le ha]
      rw [h1, Nat.mul_div_cancel_left _ (pow_pos hp.pos a)]
    rw [hdiv] at hcu
    by_cases ha0 : a = 0
    · left; simp [ha0]
    · by_cases hae : a = e
      · right; simp [hae]
      · exfalso
        have hpa : p ∣ p ^ a := dvd_pow_self p ha0
        have hpe : p ∣ p ^ (e - a) := dvd_pow_self p (Nat.sub_ne_zero_of_lt (lt_of_le_of_ne ha hae))
        exact hp.not_dvd_one (hcu.gcd_eq_one ▸ Nat.dvd_gcd hpa hpe)
  · rintro (rfl | rfl)
    · exact mem_unitaryDivisors_iff.1 (one_mem_unitaryDivisors (pow_ne_zero e hp.ne_zero))
    · exact mem_unitaryDivisors_iff.1 (self_mem_unitaryDivisors (pow_ne_zero e hp.ne_zero))
lemma usigma_zero : usigma 0 = 0 := by simp [usigma]
lemma usigma_one : usigma 1 = 1 := by rw [usigma_eq_sum,unitaryDivisors_one]; simp
lemma usigma_mul {m n : ℕ} (hcop : Nat.Coprime m n) : usigma (m*n)=usigma m * usigma n := by
  by_cases hm : m=0
  · subst hm; simp [usigma_zero]
  by_cases hn : n=0
  · subst hn; simp [usigma_zero]
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2)
      ↑(unitaryDivisors m ×ˢ unitaryDivisors n) := by
    rintro ⟨a1, a2⟩ ha ⟨b1, b2⟩ hb heq
    dsimp only at heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, unitaryDivisors,
      Finset.mem_filter, Nat.mem_divisors] at ha hb
    have da1 : a1 ∣ m := ha.1.1.1
    have da2 : a2 ∣ n := ha.2.1.1
    have db1 : b1 ∣ m := hb.1.1.1
    have db2 : b2 ∣ n := hb.2.1.1
    have h12 : a1 ∣ b1 :=
      ((hcop.coprime_dvd_left da1).coprime_dvd_right db2).dvd_of_dvd_mul_right (heq ▸ dvd_mul_right a1 a2)
    have h21 : b1 ∣ a1 :=
      ((hcop.coprime_dvd_left db1).coprime_dvd_right da2).dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right b1 b2)
    have eq1 : a1 = b1 := Nat.dvd_antisymm h12 h21
    have ha1_pos : 0 < a1 := Nat.pos_of_dvd_of_pos da1 (Nat.pos_of_ne_zero hm)
    have eq2 : a2 = b2 := Nat.eq_of_mul_eq_mul_left ha1_pos (eq1 ▸ heq)
    exact Prod.ext eq1 eq2
  rw [usigma_eq_sum, usigma_eq_sum, usigma_eq_sum, unitaryDivisors_mul hcop hm hn, Finset.sum_image hinj, Finset.sum_product, Finset.sum_mul_sum]
lemma usigma_pp {p e : ℕ} (hp : p.Prime) (he : 0<e) : usigma (p^e)=p^e+1 := by
  have h : p^e ≠ 1 := ne_of_gt (one_lt_pow₀ hp.one_lt he.ne')
  rw [usigma_eq_sum,unitaryDivisors_prime_pow hp he]; simp [Ne.symm h,add_comm]
lemma usigma_prime_pow_one {p : ℕ} (hp : p.Prime) : usigma p=p+1 := by simpa using usigma_pp hp (e:=1) (by decide)
noncomputable def g (k : ℕ) : ℝ := (usigma k : ℝ) / (k : ℝ)

lemma g_zero : g 0 = 0 := by simp [g, usigma_zero]
lemma g_one : g 1 = 1 := by simp [g, usigma_one]

lemma g_mul {m n : ℕ} (hcop : Nat.Coprime m n) : g (m * n) = g m * g n := by
  simp only [g, usigma_mul hcop, Nat.cast_mul]
  ring

lemma g_nonneg (k : ℕ) : 0 ≤ g k := by
  unfold g; positivity

lemma usigma_ge_self {k : ℕ} (hk : 1 ≤ k) : k ≤ usigma k := by
  rw [usigma_eq_sum]; exact Finset.single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) (self_mem_unitaryDivisors (by omega))
lemma g_ge_one {k : ℕ} (hk : 1 ≤ k) : 1 ≤ g k := by
  unfold g
  rw [one_le_div (by positivity : (0 : ℝ) < k)]
  exact_mod_cast usigma_ge_self hk

lemma usigma_prime_pow_gt_self {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) : p^e < usigma (p^e) := by rw [usigma_pp hp he]; omega
lemma g_prime_pow_gt_one {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) : 1 < g (p ^ e) := by
  unfold g
  have hpos : (0 : ℝ) < (p ^ e : ℕ) := Nat.cast_pos.2 (pow_pos hp.pos e)
  rw [one_lt_div hpos]
  exact_mod_cast usigma_prime_pow_gt_self hp he

lemma g_gt_one {k : ℕ} (hk : 2 ≤ k) : 1 < g k := by
  have hne1 : k ≠ 1 := by omega
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne1
  set e := k.factorization p
  have he_pos : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hp (by omega) hdvd
  have hpe_dvd : p ^ e ∣ k := Nat.ordProj_dvd k p
  set m := k / p ^ e
  have hkm : k = p ^ e * m := (Nat.mul_div_cancel' hpe_dvd).symm
  have hm_pos : 1 ≤ m := by
    have : 0 < k := by omega
    have hle : p ^ e ≤ k := Nat.le_of_dvd this hpe_dvd
    exact Nat.div_pos hle (pow_pos hp.pos e)
  have hcop : Nat.Coprime (p ^ e) m := by
    rw [Nat.coprime_pow_left_iff (by omega : 0 < e)]
    exact hp.coprime_iff_not_dvd.2 (Nat.not_dvd_ordCompl hp (by omega))
  rw [hkm, g_mul hcop]
  have h1 : 1 < g (p ^ e) := g_prime_pow_gt_one hp he_pos
  have h2 : 1 ≤ g m := g_ge_one hm_pos
  nlinarith

lemma g_prime_pow_one {p : ℕ} (hp : p.Prime) : g p = ((p : ℝ) + 1) / p := by
  unfold g; rw [usigma_prime_pow_one hp]; push_cast; rfl

lemma g_prime_pow_lt {p e : ℕ} (hp : p.Prime) : g (p ^ e) < (p:ℝ) / ((p:ℝ)-1) := by
  have hp1 : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  cases e with
  | zero => simp only [pow_zero,g_one]; rw [lt_div_iff₀ (by linarith)]; linarith
  | succ e =>
    rw [g,usigma_pp hp (Nat.zero_lt_succ e)]
    push_cast
    rw [div_lt_div_iff₀ (by positivity) (by linarith)]
    have he : (p:ℝ) ≤ (p:ℝ)^(e+1) := by simpa only [pow_one] using (pow_le_pow_right₀ hp1.le (show 1≤e+1 by omega))
    change ((p:ℝ)^(e+1)+1)*((p:ℝ)-1) < (p:ℝ)*(p:ℝ)^(e+1)
    generalize (p:ℝ)^(e+1)=x at he ⊢
    nlinarith
/-! ### Section 2: Smooth/rough decomposition and exact density of smooth events -/

def primesUpTo (y : ℕ) : Finset ℕ := (Finset.range (y + 1)).filter Nat.Prime

def primorial (y : ℕ) : ℕ := ∏ p ∈ primesUpTo y, p

def smoothPart (y k : ℕ) : ℕ := ∏ p ∈ primesUpTo y, p ^ (k.factorization p)

def roughPart (y k : ℕ) : ℕ := k / smoothPart y k

def isSmoothOn (S : Finset ℕ) (s : ℕ) : Prop :=
  0 < s ∧ ∀ p, p.Prime → p ∣ s → p ∈ S

def isSmooth (y s : ℕ) : Prop := isSmoothOn (primesUpTo y) s

def isRough (y r : ℕ) : Prop :=
  0 < r ∧ ∀ p, p.Prime → p ∣ r → y < p

lemma mem_primesUpTo {y p : ℕ} : p ∈ primesUpTo y ↔ p ≤ y ∧ p.Prime := by
  simp [primesUpTo]

lemma primorial_pos (y : ℕ) : 0 < primorial y :=
  Finset.prod_pos (fun _ hp => (mem_primesUpTo.1 hp).2.pos)

lemma smoothPart_pos (y k : ℕ) : 0 < smoothPart y k :=
  Finset.prod_pos (fun _ hp => pow_pos (mem_primesUpTo.1 hp).2.pos _)

lemma smoothPart_dvd (y k : ℕ) : smoothPart y k ∣ k := by
  by_cases hk : k = 0
  · subst hk; exact dvd_zero _
  · rw [← Nat.factorization_le_iff_dvd (smoothPart_pos y k).ne' hk]
    intro q
    rw [smoothPart, Nat.factorization_prod (fun p hp => pow_ne_zero _ (mem_primesUpTo.1 hp).2.ne_zero)]
    simp only [Finsupp.finsetSum_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    by_cases hq : q ∈ primesUpTo y
    · rw [Finset.sum_eq_single q]
      · simp [(mem_primesUpTo.1 hq).2.factorization]
      · intro p hp hpq; simp [(mem_primesUpTo.1 hp).2.factorization, hpq]
      · intro h; exact absurd hq h
    · rw [Finset.sum_eq_zero]
      · exact Nat.zero_le _
      · intro p hp
        have hpq : p ≠ q := fun h => hq (h ▸ hp)
        simp [(mem_primesUpTo.1 hp).2.factorization, hpq]

lemma smoothPart_mul_roughPart (y k : ℕ) : smoothPart y k * roughPart y k = k :=
  Nat.mul_div_cancel' (smoothPart_dvd y k)

lemma factorization_smoothPart (y k q : ℕ) :
    (smoothPart y k).factorization q = if q ∈ primesUpTo y then k.factorization q else 0 := by
  rw [smoothPart, Nat.factorization_prod (fun p hp => pow_ne_zero _ (mem_primesUpTo.1 hp).2.ne_zero)]
  simp only [Finsupp.finsetSum_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  by_cases hq : q ∈ primesUpTo y
  · rw [if_pos hq, Finset.sum_eq_single q]
    · simp [(mem_primesUpTo.1 hq).2.factorization]
    · intro p hp hpq; simp [(mem_primesUpTo.1 hp).2.factorization, hpq]
    · intro h; exact absurd hq h
  · rw [if_neg hq, Finset.sum_eq_zero]
    intro p hp
    have hpq : p ≠ q := fun h => hq (h ▸ hp)
    simp [(mem_primesUpTo.1 hp).2.factorization, hpq]

lemma isSmooth_smoothPart (y k : ℕ) : isSmooth y (smoothPart y k) := by
  refine ⟨smoothPart_pos y k, fun p hp hdvd => ?_⟩
  have hpos : 0 < (smoothPart y k).factorization p :=
    Nat.Prime.factorization_pos_of_dvd hp (smoothPart_pos y k).ne' hdvd
  rw [factorization_smoothPart] at hpos
  by_contra hnot
  rw [if_neg hnot] at hpos
  omega

lemma isRough_roughPart {y k : ℕ} (hk : 0 < k) : isRough y (roughPart y k) := by
  have hr_pos : 0 < roughPart y k := by
    have hmul := smoothPart_mul_roughPart y k
    by_contra h0
    have : roughPart y k = 0 := by omega
    rw [this, mul_zero] at hmul; omega
  refine ⟨hr_pos, fun p hp hdvd => ?_⟩
  by_contra hle
  push Not at hle
  have hp_mem : p ∈ primesUpTo y := mem_primesUpTo.2 ⟨hle, hp⟩
  have hmul := smoothPart_mul_roughPart y k
  have hfac := congrArg (fun n => n.factorization p) hmul
  rw [Nat.factorization_mul (smoothPart_pos y k).ne' hr_pos.ne', Finsupp.add_apply,
    factorization_smoothPart, if_pos hp_mem] at hfac
  have hr_fac : 0 < (roughPart y k).factorization p :=
    Nat.Prime.factorization_pos_of_dvd hp hr_pos.ne' hdvd
  omega

lemma coprime_of_isSmooth_isRough {y s r : ℕ} (hs : isSmooth y s) (hr : isRough y r) :
    Nat.Coprime s r := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
  have hp1 : p ≤ y := (mem_primesUpTo.1 (hs.2 p hp (hdvd.trans (Nat.gcd_dvd_left s r)))).1
  have hp2 : y < p := hr.2 p hp (hdvd.trans (Nat.gcd_dvd_right s r))
  omega

lemma coprime_smoothPart_roughPart {y k : ℕ} (hk : 0 < k) :
    Nat.Coprime (smoothPart y k) (roughPart y k) :=
  coprime_of_isSmooth_isRough (isSmooth_smoothPart y k) (isRough_roughPart hk)

lemma g_eq_smooth_mul_rough {y k : ℕ} (hk : 0 < k) :
    g k = g (smoothPart y k) * g (roughPart y k) := by
  conv_lhs => rw [← smoothPart_mul_roughPart y k]
  exact g_mul (coprime_smoothPart_roughPart hk)

lemma isRough_iff_coprime_primorial {y r : ℕ} (hr : 0 < r) :
    isRough y r ↔ Nat.Coprime r (primorial y) := by
  constructor
  · intro h
    rw [primorial]
    refine Nat.Coprime.prod_right fun p hp => ?_
    have ⟨hle, hp_prime⟩ := mem_primesUpTo.1 hp
    exact (hp_prime.coprime_iff_not_dvd.2 (fun hdvd => by linarith [h.2 p hp_prime hdvd])).symm
  · intro hcop
    refine ⟨hr, fun p hp hdvd => ?_⟩
    by_contra hle
    push Not at hle
    have hpmem : p ∈ primesUpTo y := mem_primesUpTo.2 ⟨hle, hp⟩
    have hpdvd : p ∣ primorial y := Finset.dvd_prod_of_mem _ hpmem
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd hpdvd)

lemma smoothPart_eq_iff {y k s : ℕ} (hk : 0 < k) (hs : isSmooth y s) :
    smoothPart y k = s ↔ ∃ r, 0 < r ∧ Nat.Coprime r (primorial y) ∧ k = s * r := by
  constructor
  · intro h
    refine ⟨roughPart y k, (isRough_roughPart hk).1,
      (isRough_iff_coprime_primorial (isRough_roughPart hk).1).1 (isRough_roughPart hk), ?_⟩
    rw [← h, smoothPart_mul_roughPart]
  · rintro ⟨r, hr, hcop, rfl⟩
    have hrough : isRough y r := (isRough_iff_coprime_primorial hr).2 hcop
    apply Nat.eq_of_factorization_eq (smoothPart_pos y (s * r)).ne' hs.1.ne'
    intro q
    rw [factorization_smoothPart]
    split_ifs with hq
    · rw [Nat.factorization_mul hs.1.ne' hr.ne', Finsupp.add_apply]
      have hrf : r.factorization q = 0 := by
        by_contra hne
        have hq_prime := (mem_primesUpTo.1 hq).2
        have hq_dvd : q ∣ r := Nat.dvd_of_factorization_pos hne
        linarith [(mem_primesUpTo.1 hq).1, hrough.2 q hq_prime hq_dvd]
      omega
    · by_contra hne
      have hq_mem : q ∈ s.primeFactors := by
        rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.2 (Ne.symm hne)
      exact hq (hs.2 q (Nat.prime_of_mem_primeFactors hq_mem) (Nat.dvd_of_mem_primeFactors hq_mem))

/-- Periodic coprime counting in a single block of length `M`. -/
lemma card_coprime_block (M q : ℕ) (hM : 0 < M) :
    ((Finset.Icc (q * M + 1) (q * M + M)).filter (fun r => Nat.Coprime r M)).card = M.totient := by
  rw [Nat.totient_eq_card_coprime]
  refine Finset.card_bij (fun r _ => r % M) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hr ⊢
    refine ⟨Nat.mod_lt r hM, ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, ← Nat.gcd_rec M r]
    exact hr.2.symm.gcd_eq_one
  · intro a ha b hb hab
    simp only [Finset.mem_filter, Finset.mem_Icc] at ha hb
    have hda : a / M = q ∨ a = q * M + M := by
      rcases lt_or_eq_of_le ha.1.2 with hlt | heq
      · left
        have h1 : q * M ≤ a := by omega
        have h2 : a < (q + 1) * M := by nlinarith
        exact Nat.div_eq_of_lt_le h1 h2
      · right; exact heq
    have hdb : b / M = q ∨ b = q * M + M := by
      rcases lt_or_eq_of_le hb.1.2 with hlt | heq
      · left
        have h1 : q * M ≤ b := by omega
        have h2 : b < (q + 1) * M := by nlinarith
        exact Nat.div_eq_of_lt_le h1 h2
      · right; exact heq
    have hmq : M * q = q * M := mul_comm M q
    rcases hda with hda | rfl <;> rcases hdb with hdb | rfl
    · have ea := Nat.div_add_mod a M
      have eb := Nat.div_add_mod b M
      rw [hda] at ea; rw [hdb] at eb
      omega
    · exfalso
      have hmod : (q * M + M) % M = 0 := by
        rw [show q * M + M = (q + 1) * M by ring, Nat.mul_mod_left]
      rw [hmod] at hab
      have ea := Nat.div_add_mod a M
      rw [hda, hab] at ea
      omega
    · exfalso
      have hmod : (q * M + M) % M = 0 := by
        rw [show q * M + M = (q + 1) * M by ring, Nat.mul_mod_left]
      rw [hmod] at hab
      have eb := Nat.div_add_mod b M
      rw [hdb, ← hab] at eb
      omega
    · rfl
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    by_cases hx0 : x = 0
    · refine ⟨q * M + M, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by omega, le_refl _⟩, ?_⟩
        rw [show q * M + M = (q + 1) * M by ring]
        subst hx0
        have hM1 : M = 1 := by simpa [Nat.coprime_zero_right] using hx.2
        subst hM1; exact Nat.coprime_one_right _
      · rw [show q * M + M = (q + 1) * M by ring, Nat.mul_mod_left, hx0]
    · refine ⟨q * M + x, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec]
        have hmod : (q * M + x) % M = x := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hx.1]
        rw [hmod, Nat.gcd_comm]
        exact hx.2.gcd_eq_one
      · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hx.1]

lemma card_coprime_mul (M q : ℕ) (hM : 0 < M) :
    ((Finset.Icc 1 (q * M)).filter (fun r => Nat.Coprime r M)).card = q * M.totient := by
  induction q with
  | zero =>
    rw [zero_mul, zero_mul, Finset.Icc_eq_empty (by omega), Finset.filter_empty, Finset.card_empty]
  | succ q ih =>
    have hsplit : Finset.Icc 1 ((q + 1) * M) =
        Finset.Icc 1 (q * M) ∪ Finset.Icc (q * M + 1) (q * M + M) := by
      ext r
      simp only [Finset.mem_Icc, Finset.mem_union]
      have : (q + 1) * M = q * M + M := by ring
      omega
    have hdisj : Disjoint (Finset.Icc 1 (q * M)) (Finset.Icc (q * M + 1) (q * M + M)) := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      simp only [Finset.mem_Icc] at hr1 hr2
      omega
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      ih, card_coprime_block M q hM]
    ring

lemma card_coprime_Icc_approx (M X : ℕ) (hM : 0 < M) :
    |(((Finset.Icc 1 X).filter (fun r => Nat.Coprime r M)).card : ℝ) -
        (M.totient : ℝ) / (M : ℝ) * (X : ℝ)| ≤ (M : ℝ) := by
  set q := X / M
  set rem := X % M
  have hX : X = q * M + rem := by rw [mul_comm]; exact (Nat.div_add_mod X M).symm
  have hrem_lt : rem < M := Nat.mod_lt X hM
  have hsplit : Finset.Icc 1 X = Finset.Icc 1 (q * M) ∪ Finset.Icc (q * M + 1) X := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (q * M)) (Finset.Icc (q * M + 1) X) := by
    rw [Finset.disjoint_left]
    intro r h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  have hcard : ((Finset.Icc 1 X).filter (fun r => Nat.Coprime r M)).card =
      q * M.totient + ((Finset.Icc (q * M + 1) X).filter (fun r => Nat.Coprime r M)).card := by
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      card_coprime_mul M q hM]
  set rcard := ((Finset.Icc (q * M + 1) X).filter (fun r => Nat.Coprime r M)).card
  have hrcard_le : rcard ≤ rem := by
    calc rcard ≤ (Finset.Icc (q * M + 1) X).card := Finset.card_filter_le _ _
      _ = X + 1 - (q * M + 1) := Nat.card_Icc _ _
      _ = rem := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM
  have htot_le : (M.totient : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.totient_le M
  have hdiff :
      (((Finset.Icc 1 X).filter (fun r => Nat.Coprime r M)).card : ℝ) -
        (M.totient : ℝ) / (M : ℝ) * (X : ℝ) =
      (rcard : ℝ) - (M.totient : ℝ) / (M : ℝ) * (rem : ℝ) := by
    rw [hcard, hX]
    push_cast
    field_simp [hMpos.ne']
    ring
  rw [hdiff, abs_le]
  have h1 : (0 : ℝ) ≤ (rcard : ℝ) := Nat.cast_nonneg rcard
  have h2 : (rcard : ℝ) ≤ (M : ℝ) := by
    have : rcard ≤ M := hrcard_le.trans hrem_lt.le
    exact_mod_cast this
  have h3 : (0 : ℝ) ≤ (M.totient : ℝ) / (M : ℝ) * (rem : ℝ) :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have h4 : (M.totient : ℝ) / (M : ℝ) * (rem : ℝ) ≤ (M : ℝ) := by
    have hq1 : (M.totient : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hMpos).2 htot_le
    have hremM : (rem : ℝ) ≤ (M : ℝ) := by exact_mod_cast hrem_lt.le
    nlinarith
  constructor <;> linarith

lemma totient_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ((∏ p ∈ S, p).totient : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) = ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q S hq ih =>
    have hq_prime : q.Prime := hS q (Finset.mem_insert_self q S)
    have hS' : ∀ p ∈ S, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime q (∏ p ∈ S, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hp_prime := hS' p hp
      have hne : q ≠ p := fun h => hq (h ▸ hp)
      exact (Nat.coprime_primes hq_prime hp_prime).2 hne
    rw [Finset.prod_insert hq, Nat.totient_mul hcop, Nat.totient_prime hq_prime,
      Finset.prod_insert hq, Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm, ih hS']
    congr 1
    have hqp : (q : ℝ) ≠ 0 := by exact_mod_cast hq_prime.ne_zero
    rw [Nat.cast_sub hq_prime.one_le, Nat.cast_one]
    field_simp [hqp]

/-- Smooth probability product factor `∏_{p ∈ S} (1 - 1/p)`. -/
noncomputable def rhoSet (S : Finset ℕ) : ℝ := ∏ p ∈ S, (1 - 1 / (p : ℝ))

/-- Smooth probability mass on numbers supported on prime set `S`. -/
noncomputable def muSet (S : Finset ℕ) (s : ℕ) : ℝ :=
  if isSmoothOn S s then rhoSet S / (s : ℝ) else 0

noncomputable def mu (y s : ℕ) : ℝ := muSet (primesUpTo y) s

lemma rhoSet_nonneg (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) : 0 ≤ rhoSet S := by
  apply Finset.prod_nonneg
  intro p hp
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p hp).one_le
  have : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ hp1 (by positivity)
  linarith

lemma muSet_nonneg (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (s : ℕ) : 0 ≤ muSet S s := by
  unfold muSet
  split_ifs
  · exact div_nonneg (rhoSet_nonneg S hS) (Nat.cast_nonneg s)
  · exact le_refl 0

lemma isSmoothOn_one (S : Finset ℕ) : isSmoothOn S 1 :=
  ⟨Nat.zero_lt_one, fun _ hp hdvd => absurd (Nat.eq_one_of_dvd_one hdvd) hp.ne_one⟩

lemma isSmoothOn_mul {S1 S2 : Finset ℕ} {s1 s2 : ℕ}
    (h1 : isSmoothOn S1 s1) (h2 : isSmoothOn S2 s2) :
    isSmoothOn (S1 ∪ S2) (s1 * s2) := by
  refine ⟨Nat.mul_pos h1.1 h2.1, fun p hp hdvd => ?_⟩
  rcases hp.dvd_mul.1 hdvd with hd1 | hd2
  · exact Finset.mem_union_left _ (h1.2 p hp hd1)
  · exact Finset.mem_union_right _ (h2.2 p hp hd2)

lemma isSmoothOn_coprime {S1 S2 : Finset ℕ} (hdisj : Disjoint S1 S2)
    {s1 s2 : ℕ} (h1 : isSmoothOn S1 s1) (h2 : isSmoothOn S2 s2) :
    Nat.Coprime s1 s2 := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
  have hp1 : p ∈ S1 := h1.2 p hp (hdvd.trans (Nat.gcd_dvd_left s1 s2))
  have hp2 : p ∈ S2 := h2.2 p hp (hdvd.trans (Nat.gcd_dvd_right s1 s2))
  exact Finset.disjoint_left.1 hdisj hp1 hp2

/-- Self-contained product of two nonnegative `HasSum`s on `ℕ`. -/
lemma hasSum_prod_mul_of_nonneg {f g : ℕ → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ y, 0 ≤ g y) :
    HasSum (fun p : ℕ × ℕ => f p.1 * g p.2) (a * b) := by
  have ha0 : 0 ≤ a := hf.nonneg hf0
  have hb0 : 0 ≤ b := hg.nonneg hg0
  have hsumm : Summable (fun p : ℕ × ℕ => f p.1 * g p.2) := by
    refine summable_of_sum_le (fun p => mul_nonneg (hf0 p.1) (hg0 p.2)) (c := a * b) fun s => ?_
    have hsub : s ⊆ s.image Prod.fst ×ˢ s.image Prod.snd := fun p hp =>
      Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
    calc ∑ p ∈ s, f p.1 * g p.2
        ≤ ∑ p ∈ s.image Prod.fst ×ˢ s.image Prod.snd, f p.1 * g p.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => mul_nonneg (hf0 p.1) (hg0 p.2))
      _ = (∑ x ∈ s.image Prod.fst, f x) * (∑ y ∈ s.image Prod.snd, g y) := by
          rw [Finset.sum_product, Finset.sum_mul_sum]
      _ ≤ a * b := mul_le_mul (sum_le_hasSum (s.image Prod.fst) (fun x _ => hf0 x) hf)
          (sum_le_hasSum (s.image Prod.snd) (fun y _ => hg0 y) hg)
          (Finset.sum_nonneg (fun y _ => hg0 y)) ha0
  rw [hsumm.hasSum_iff, hsumm.tsum_prod' (fun b => hg.summable.mul_left (f b))]
  simp_rw [tsum_mul_left]
  rw [tsum_mul_right, hf.tsum_eq, hg.tsum_eq]

lemma hasSum_muSet_singleton (p : ℕ) (hp : p.Prime) : HasSum (muSet {p}) 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 hp.pos
  have hlt : |(1 / (p : ℝ))| < 1 := by
    rw [abs_of_pos (div_pos one_pos hp_pos), div_lt_one hp_pos]
    exact_mod_cast hp.one_lt
  have hgeom : HasSum (fun e : ℕ => (1 - 1 / (p : ℝ)) * (1 / (p : ℝ)) ^ e) 1 := by
    have h1 := (hasSum_geometric_of_abs_lt_one hlt).mul_left (1 - 1 / (p : ℝ))
    have hne : (1 : ℝ) - 1 / (p : ℝ) ≠ 0 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have : 1 / (p : ℝ) < 1 := (div_lt_one hp_pos).2 (by linarith)
      linarith
    rwa [mul_inv_cancel₀ hne] at h1
  have hinj : Function.Injective (fun e : ℕ => p ^ e) := Nat.pow_right_injective hp.two_le
  have hcomp : HasSum (fun e : ℕ => muSet {p} (p ^ e)) 1 := by
    convert hgeom using 1
    ext e
    have hsm : isSmoothOn {p} (p ^ e) := by
      refine ⟨pow_pos hp.pos e, fun q hq hdvd => ?_⟩
      rw [Finset.mem_singleton]
      exact (Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow hdvd)
    simp only [muSet, if_pos hsm, rhoSet, Finset.prod_singleton, Nat.cast_pow, div_eq_mul_inv,
      one_mul, inv_pow]
  rw [← hinj.hasSum_iff]
  · exact hcomp
  · intro s hs
    unfold muSet
    rw [if_neg]
    intro hsm
    apply hs
    refine ⟨s.factorization p, ?_⟩
    apply Nat.eq_of_factorization_eq (pow_ne_zero _ hp.ne_zero) hsm.1.ne'
    intro q
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization, Finsupp.single_apply]
    by_cases hpq : p = q
    · subst hpq; simp
    · rw [if_neg hpq, mul_zero]
      by_contra hne
      have hq_mem : q ∈ s.primeFactors := by
        rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.2 (Ne.symm hne)
      have hqp := hsm.2 q (Nat.prime_of_mem_primeFactors hq_mem) (Nat.dvd_of_mem_primeFactors hq_mem)
      rw [Finset.mem_singleton] at hqp
      exact hpq hqp.symm

lemma tsum_muSet_singleton_mul (p : ℕ) (hp : p.Prime) (f : ℕ → ℝ) :
    ∑' s : ℕ, muSet {p} s * f s =
      ∑' e : ℕ, (1 - 1 / (p : ℝ)) / (p : ℝ) ^ e * f (p ^ e) := by
  have hinj : Function.Injective (fun e : ℕ => p ^ e) := Nat.pow_right_injective hp.two_le
  have hsupp : Function.support (fun s => muSet {p} s * f s) ⊆ Set.range (fun e : ℕ => p ^ e) := by
    intro s hs
    simp only [Function.mem_support, ne_eq] at hs
    have hsm : isSmoothOn {p} s := by
      by_contra hnot; exact hs (by simp [muSet, hnot])
    refine ⟨s.factorization p, ?_⟩
    apply Nat.eq_of_factorization_eq (pow_ne_zero _ hp.ne_zero) hsm.1.ne'
    intro q
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization, Finsupp.single_apply]
    by_cases hpq : p = q
    · subst hpq; simp
    · rw [if_neg hpq, mul_zero]
      by_contra hne
      have hq_mem : q ∈ s.primeFactors := by
        rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.2 (Ne.symm hne)
      have hqp := hsm.2 q (Nat.prime_of_mem_primeFactors hq_mem) (Nat.dvd_of_mem_primeFactors hq_mem)
      rw [Finset.mem_singleton] at hqp
      exact hpq hqp.symm
  rw [← hinj.tsum_eq hsupp]
  congr 1; ext e
  have hsm : isSmoothOn {p} (p ^ e) := by
    refine ⟨pow_pos hp.pos e, fun q hq hdvd => ?_⟩
    rw [Finset.mem_singleton]
    exact (Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow hdvd)
  simp [muSet, if_pos hsm, rhoSet]

/-- Splitting a number supported on `S1 ∪ S2` into coprime factors on `S1` and `S2`. -/
def smoothPartOn (S : Finset ℕ) (k : ℕ) : ℕ := ∏ p ∈ S, p ^ (k.factorization p)

lemma smoothPartOn_pos {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (k : ℕ) : 0 < smoothPartOn S k :=
  Finset.prod_pos (fun p hp => pow_pos (hS p hp).pos _)

lemma factorization_smoothPartOn {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (k q : ℕ) :
    (smoothPartOn S k).factorization q = if q ∈ S then k.factorization q else 0 := by
  rw [smoothPartOn, Nat.factorization_prod (fun p hp => pow_ne_zero _ (hS p hp).ne_zero)]
  simp only [Finsupp.finsetSum_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  by_cases hq : q ∈ S
  · rw [if_pos hq, Finset.sum_eq_single q]
    · simp [(hS q hq).factorization]
    · intro p hp hpq; simp [(hS p hp).factorization, hpq]
    · intro h; exact absurd hq h
  · rw [if_neg hq, Finset.sum_eq_zero]
    intro p hp
    have hpq : p ≠ q := fun h => hq (h ▸ hp)
    simp [(hS p hp).factorization, hpq]

lemma isSmoothOn_smoothPartOn {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (k : ℕ) :
    isSmoothOn S (smoothPartOn S k) := by
  refine ⟨smoothPartOn_pos hS k, fun p hp hdvd => ?_⟩
  have hpos : 0 < (smoothPartOn S k).factorization p :=
    Nat.Prime.factorization_pos_of_dvd hp (smoothPartOn_pos hS k).ne' hdvd
  rw [factorization_smoothPartOn hS] at hpos
  by_contra hnot; rw [if_neg hnot] at hpos; omega

lemma smoothPartOn_union_mul {S1 S2 : Finset ℕ}
    (h1 : ∀ p ∈ S1, p.Prime) (h2 : ∀ p ∈ S2, p.Prime) (hdisj : Disjoint S1 S2)
    {s : ℕ} (hs : isSmoothOn (S1 ∪ S2) s) :
    smoothPartOn S1 s * smoothPartOn S2 s = s := by
  apply Nat.eq_of_factorization_eq
    (mul_ne_zero (smoothPartOn_pos h1 s).ne' (smoothPartOn_pos h2 s).ne') hs.1.ne'
  intro q
  rw [Nat.factorization_mul (smoothPartOn_pos h1 s).ne' (smoothPartOn_pos h2 s).ne',
    Finsupp.add_apply, factorization_smoothPartOn h1, factorization_smoothPartOn h2]
  by_cases hq1 : q ∈ S1
  · have hq2 : q ∉ S2 := Finset.disjoint_left.1 hdisj hq1
    simp [hq1, hq2]
  · by_cases hq2 : q ∈ S2
    · simp [hq1, hq2]
    · simp only [hq1, hq2, ↓reduceIte, add_zero]
      by_contra hne
      have hq_mem : q ∈ s.primeFactors := by
        rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.2 (Ne.symm hne)
      have hmem := hs.2 q (Nat.prime_of_mem_primeFactors hq_mem) (Nat.dvd_of_mem_primeFactors hq_mem)
      rcases Finset.mem_union.1 hmem with h | h
      · exact hq1 h
      · exact hq2 h

lemma muSet_union_mul {S1 S2 : Finset ℕ} (hdisj : Disjoint S1 S2)
    {s1 s2 : ℕ} (hs1 : isSmoothOn S1 s1) (hs2 : isSmoothOn S2 s2) :
    muSet (S1 ∪ S2) (s1 * s2) = muSet S1 s1 * muSet S2 s2 := by
  have hsm := isSmoothOn_mul hs1 hs2
  simp only [muSet, if_pos hsm, if_pos hs1, if_pos hs2, rhoSet,
    Finset.prod_union hdisj, Nat.cast_mul, mul_div_mul_comm]

/-- Canonical bijection between pairs of `S1`-smooth and `S2`-smooth numbers and `(S1 ∪ S2)`-smooth numbers. -/
def smoothUnionEquiv {S1 S2 : Finset ℕ}
    (h1 : ∀ p ∈ S1, p.Prime) (h2 : ∀ p ∈ S2, p.Prime) (hdisj : Disjoint S1 S2) :
    {s // isSmoothOn S1 s} × {s // isSmoothOn S2 s} ≃ {s // isSmoothOn (S1 ∪ S2) s} where
  toFun p := ⟨p.1.1 * p.2.1, isSmoothOn_mul p.1.2 p.2.2⟩
  invFun s := (⟨smoothPartOn S1 s.1, isSmoothOn_smoothPartOn h1 s.1⟩,
               ⟨smoothPartOn S2 s.1, isSmoothOn_smoothPartOn h2 s.1⟩)
  left_inv := by
    rintro ⟨⟨s1, hs1'⟩, ⟨s2, hs2'⟩⟩
    ext1 <;> apply Subtype.ext
    · apply Nat.eq_of_factorization_eq (smoothPartOn_pos h1 _).ne' hs1'.1.ne'
      intro q
      rw [factorization_smoothPartOn h1, Nat.factorization_mul hs1'.1.ne' hs2'.1.ne', Finsupp.add_apply]
      split_ifs with hq
      · have h20 : s2.factorization q = 0 := by
          by_contra hne
          have hqm : q ∈ s2.primeFactors := by
            rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.2 hne
          exact Finset.disjoint_left.1 hdisj hq
            (hs2'.2 q (Nat.prime_of_mem_primeFactors hqm) (Nat.dvd_of_mem_primeFactors hqm))
        omega
      · by_contra hne
        have hqm : q ∈ s1.primeFactors := by
          rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.2 (Ne.symm hne)
        exact hq (hs1'.2 q (Nat.prime_of_mem_primeFactors hqm) (Nat.dvd_of_mem_primeFactors hqm))
    · apply Nat.eq_of_factorization_eq (smoothPartOn_pos h2 _).ne' hs2'.1.ne'
      intro q
      rw [factorization_smoothPartOn h2, Nat.factorization_mul hs1'.1.ne' hs2'.1.ne', Finsupp.add_apply]
      split_ifs with hq
      · have h10 : s1.factorization q = 0 := by
          by_contra hne
          have hqm : q ∈ s1.primeFactors := by
            rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.2 hne
          exact Finset.disjoint_right.1 hdisj hq
            (hs1'.2 q (Nat.prime_of_mem_primeFactors hqm) (Nat.dvd_of_mem_primeFactors hqm))
        omega
      · by_contra hne
        have hqm : q ∈ s2.primeFactors := by
          rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.2 (Ne.symm hne)
        exact hq (hs2'.2 q (Nat.prime_of_mem_primeFactors hqm) (Nat.dvd_of_mem_primeFactors hqm))
  right_inv := by
    rintro ⟨s, hs⟩
    exact Subtype.ext (smoothPartOn_union_mul h1 h2 hdisj hs)

lemma hasSum_muSet_union {S1 S2 : Finset ℕ}
    (h1 : ∀ p ∈ S1, p.Prime) (h2 : ∀ p ∈ S2, p.Prime) (hdisj : Disjoint S1 S2)
    (hs1 : HasSum (muSet S1) 1) (hs2 : HasSum (muSet S2) 1) :
    HasSum (muSet (S1 ∪ S2)) 1 := by
  have hprod : HasSum (fun p : ℕ × ℕ => muSet S1 p.1 * muSet S2 p.2) 1 := by
    simpa only [mul_one] using hasSum_prod_mul_of_nonneg hs1 hs2 (muSet_nonneg S1 h1) (muSet_nonneg S2 h2)
  let emb : {s // isSmoothOn S1 s} × {s // isSmoothOn S2 s} → ℕ × ℕ := fun p => (p.1.1, p.2.1)
  have hemb_inj : Function.Injective emb := by
    rintro ⟨⟨a1, _⟩, ⟨a2, _⟩⟩ ⟨⟨b1, _⟩, ⟨b2, _⟩⟩ h; cases h; rfl
  have hsub_prod : HasSum (fun p : {s // isSmoothOn S1 s} × {s // isSmoothOn S2 s} =>
      muSet S1 p.1.1 * muSet S2 p.2.1) 1 := by
    exact (hemb_inj.hasSum_iff (f := fun p : ℕ × ℕ => muSet S1 p.1 * muSet S2 p.2) (by
      rintro ⟨a, b⟩ hab
      by_cases ha : isSmoothOn S1 a
      · by_cases hb : isSmoothOn S2 b
        · exact absurd ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩ hab
        · simp [muSet, hb]
      · simp [muSet, ha])).2 hprod
  let e := smoothUnionEquiv h1 h2 hdisj
  have hsub_u : HasSum (fun s : {s // isSmoothOn (S1 ∪ S2) s} => muSet (S1 ∪ S2) s.1) 1 := by
    rw [← e.hasSum_iff]
    convert hsub_prod using 1
    ext ⟨⟨s1, hs1'⟩, ⟨s2, hs2'⟩⟩
    exact muSet_union_mul hdisj hs1' hs2'
  exact (Subtype.val_injective.hasSum_iff (f := muSet (S1 ∪ S2)) (by
    intro s hs
    have hnot : ¬isSmoothOn (S1 ∪ S2) s := fun h => hs ⟨⟨s, h⟩, rfl⟩
    simp [muSet, hnot])).1 hsub_u

lemma hasSum_muSet (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) : HasSum (muSet S) 1 := by
  induction S using Finset.induction_on with
  | empty =>
    have h1 : muSet ∅ = fun s => if s = 1 then (1 : ℝ) else 0 := by
      ext s
      unfold muSet
      by_cases hsm : isSmoothOn ∅ s
      · rw [if_pos hsm]
        have hs1 : s = 1 := by
          by_contra hne
          obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
          exact Finset.notMem_empty p (hsm.2 p hp hdvd)
        subst hs1; simp [rhoSet]
      · rw [if_neg hsm]
        by_cases hs1 : s = 1
        · subst hs1; exact absurd (isSmoothOn_one ∅) hsm
        · rw [if_neg hs1]
    rw [h1]
    exact hasSum_ite_eq 1 (1 : ℝ)
  | @insert p S hp ih =>
    have hpu : insert p S = {p} ∪ S := by ext x; simp
    rw [hpu]
    refine hasSum_muSet_union
      (fun q hq => by rw [Finset.mem_singleton.1 hq]; exact hS p (Finset.mem_insert_self p S))
      (fun q hq => hS q (Finset.mem_insert_of_mem hq))
      (Finset.disjoint_singleton_left.2 hp)
      (hasSum_muSet_singleton p (hS p (Finset.mem_insert_self p S)))
      (ih (fun q hq => hS q (Finset.mem_insert_of_mem hq)))

lemma summable_muSet (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) : Summable (muSet S) :=
  (hasSum_muSet S hS).summable

lemma tsum_muSet (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) : ∑' s, muSet S s = 1 :=
  (hasSum_muSet S hS).tsum_eq

lemma summable_muSet_mul_bounded {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {f : ℕ → ℝ} {C : ℝ} (hf0 : ∀ s, 0 ≤ f s) (hfC : ∀ s, f s ≤ C) :
    Summable (fun s => muSet S s * f s) := by
  refine Summable.of_nonneg_of_le (fun s => mul_nonneg (muSet_nonneg S hS s) (hf0 s))
    (fun s => mul_le_mul_of_nonneg_left (hfC s) (muSet_nonneg S hS s))
    ((summable_muSet S hS).mul_right C)

/-- Product factorization of smooth expectations over disjoint prime sets `S1 ∪ S2`. -/
lemma muSet_union_tsum {S1 S2 : Finset ℕ}
    (h1 : ∀ p ∈ S1, p.Prime) (h2 : ∀ p ∈ S2, p.Prime) (hdisj : Disjoint S1 S2)
    {f : ℕ → ℝ} {C : ℝ} (hf0 : ∀ s, 0 ≤ f s) (hfC : ∀ s, f s ≤ C) :
    ∑' s : ℕ, muSet (S1 ∪ S2) s * f s =
      ∑' s1 : ℕ, muSet S1 s1 * ∑' s2 : ℕ, muSet S2 s2 * f (s1 * s2) := by
  let e := smoothUnionEquiv h1 h2 hdisj
  have hsum_prod : Summable (fun p : ℕ × ℕ => muSet S1 p.1 * (muSet S2 p.2 * f (p.1 * p.2))) := by
    refine Summable.of_nonneg_of_le
      (fun p => mul_nonneg (muSet_nonneg S1 h1 p.1) (mul_nonneg (muSet_nonneg S2 h2 p.2) (hf0 _)))
      (fun p => ?_)
      ((hasSum_prod_mul_of_nonneg (hasSum_muSet S1 h1) (hasSum_muSet S2 h2)
        (muSet_nonneg S1 h1) (muSet_nonneg S2 h2)).summable.mul_right C)
    calc muSet S1 p.1 * (muSet S2 p.2 * f (p.1 * p.2))
        = (muSet S1 p.1 * muSet S2 p.2) * f (p.1 * p.2) := by ring
      _ ≤ (muSet S1 p.1 * muSet S2 p.2) * C :=
          mul_le_mul_of_nonneg_left (hfC _) (mul_nonneg (muSet_nonneg S1 h1 p.1) (muSet_nonneg S2 h2 p.2))
  have hlhs : ∑' s : ℕ, muSet (S1 ∪ S2) s * f s =
      ∑' s : {s // isSmoothOn (S1 ∪ S2) s}, muSet (S1 ∪ S2) s.1 * f s.1 := by
    symm
    exact Subtype.val_injective.tsum_eq (f := fun s => muSet (S1 ∪ S2) s * f s) (by
      intro s hs
      simp only [Function.mem_support, ne_eq] at hs
      have hsm : isSmoothOn (S1 ∪ S2) s := by
        by_contra hnot; exact hs (by simp [muSet, hnot])
      exact ⟨⟨s, hsm⟩, rfl⟩)
  rw [hlhs, ← e.tsum_eq]
  let emb : {s // isSmoothOn S1 s} × {s // isSmoothOn S2 s} → ℕ × ℕ := fun p => (p.1.1, p.2.1)
  have hemb_inj : Function.Injective emb := by
    rintro ⟨⟨a1, _⟩, ⟨a2, _⟩⟩ ⟨⟨b1, _⟩, ⟨b2, _⟩⟩ h; cases h; rfl
  have hstep : ∑' p : {s // isSmoothOn S1 s} × {s // isSmoothOn S2 s},
      muSet (S1 ∪ S2) (e p).1 * f (e p).1 =
      ∑' p : ℕ × ℕ, muSet S1 p.1 * (muSet S2 p.2 * f (p.1 * p.2)) := by
    calc ∑' p : {s // isSmoothOn S1 s} × {s // isSmoothOn S2 s},
          muSet (S1 ∪ S2) (e p).1 * f (e p).1
        = ∑' p : {s // isSmoothOn S1 s} × {s // isSmoothOn S2 s},
            muSet S1 (emb p).1 * (muSet S2 (emb p).2 * f ((emb p).1 * (emb p).2)) := by
          congr 1; ext ⟨⟨s1, hs1'⟩, ⟨s2, hs2'⟩⟩
          change muSet (S1 ∪ S2) (s1 * s2) * f (s1 * s2) = muSet S1 s1 * (muSet S2 s2 * f (s1 * s2))
          rw [muSet_union_mul hdisj hs1' hs2', mul_assoc]
      _ = ∑' p : ℕ × ℕ, muSet S1 p.1 * (muSet S2 p.2 * f (p.1 * p.2)) :=
          hemb_inj.tsum_eq (f := fun p : ℕ × ℕ => muSet S1 p.1 * (muSet S2 p.2 * f (p.1 * p.2))) (by
            rintro ⟨a, b⟩ hab
            simp only [Function.mem_support, ne_eq] at hab
            have ha : isSmoothOn S1 a := by
              by_contra hnot; exact hab (by simp [muSet, hnot])
            have hb : isSmoothOn S2 b := by
              by_contra hnot; exact hab (by simp [muSet, hnot])
            exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩)
  rw [hstep, hsum_prod.tsum_prod' (fun s1 =>
    (summable_muSet_mul_bounded h2 (C := C) (fun s2 => hf0 (s1 * s2)) (fun s2 => hfC (s1 * s2))).mul_left (muSet S1 s1))]
  congr 1; ext s1
  dsimp only
  exact tsum_mul_left

/-- Asymptotic density of `{1 ≤ k < N | smoothPart y k = s}` for a fixed `y`-smooth `s`. -/
lemma tendsto_density_smooth_eq (y s : ℕ) (hs : isSmooth y s) :
    Filter.Tendsto
      (fun N : ℕ => (((Finset.Ico 1 N).filter (fun k => smoothPart y k = s)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds (mu y s)) := by
  have hMpos : 0 < primorial y := primorial_pos y
  have htot : ((primorial y).totient : ℝ) / (primorial y : ℝ) = rhoSet (primesUpTo y) :=
    totient_prod_primes (primesUpTo y) (fun p hp => (mem_primesUpTo.1 hp).2)
  have hcard_eq : ∀ N : ℕ, 1 ≤ N →
      ((Finset.Ico 1 N).filter (fun k => smoothPart y k = s)).card =
      ((Finset.Icc 1 ((N - 1) / s)).filter (fun r => Nat.Coprime r (primorial y))).card := by
    intro N hN
    refine Finset.card_bij (fun k _ => k / s) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc] at hk ⊢
      obtain ⟨r, hr, hcop, hk_eq⟩ := (smoothPart_eq_iff hk.1.1 hs).1 hk.2
      have hdiv : k / s = r := by rw [hk_eq, Nat.mul_div_cancel_left _ hs.1]
      rw [hdiv]
      refine ⟨⟨hr, ?_⟩, hcop⟩
      rw [Nat.le_div_iff_mul_le hs.1]
      have : s * r ≤ N - 1 := by omega
      linarith
    · intro k1 hk1 k2 hk2 heq
      simp only [Finset.mem_filter, Finset.mem_Ico] at hk1 hk2
      obtain ⟨r1, _, _, hk1_eq⟩ := (smoothPart_eq_iff hk1.1.1 hs).1 hk1.2
      obtain ⟨r2, _, _, hk2_eq⟩ := (smoothPart_eq_iff hk2.1.1 hs).1 hk2.2
      rw [hk1_eq, hk2_eq, Nat.mul_div_cancel_left _ hs.1, Nat.mul_div_cancel_left _ hs.1] at heq
      rw [hk1_eq, hk2_eq, heq]
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_Icc] at hr
      refine ⟨s * r, ?_, Nat.mul_div_cancel_left _ hs.1⟩
      simp only [Finset.mem_filter, Finset.mem_Ico]
      have hsr_pos : 1 ≤ s * r := Nat.mul_pos hs.1 hr.1.1
      have hsr_lt : s * r < N := by
        have hle : r * s ≤ N - 1 := (Nat.le_div_iff_mul_le hs.1).1 hr.1.2
        have hcomm : s * r = r * s := mul_comm s r
        omega
      exact ⟨⟨hsr_pos, hsr_lt⟩, (smoothPart_eq_iff hsr_pos hs).2 ⟨r, hr.1.1, hr.2, rfl⟩⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C : ℝ := (primorial y : ℝ) + 2
  obtain ⟨N0, hN0⟩ := exists_nat_gt (C / ε)
  refine ⟨max N0 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := (le_max_right N0 1).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  rw [Real.dist_eq, hcard_eq N hN1]
  have happrox := card_coprime_Icc_approx (primorial y) ((N - 1) / s) hMpos
  rw [htot] at happrox
  have hX_lo : ((N : ℝ) - 1) / (s : ℝ) - 1 ≤ (((N - 1) / s : ℕ) : ℝ) := by
    have hspos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.2 hs.1
    rw [sub_le_iff_le_add, div_le_iff₀ hspos]
    have h1 : N - 1 < ((N - 1) / s + 1) * s := by
      have := Nat.div_add_mod (N - 1) s
      have := Nat.mod_lt (N - 1) hs.1
      nlinarith
    have h2 : ((N - 1 : ℕ) : ℝ) ≤ ((((N - 1) / s : ℕ) : ℝ) + 1) * (s : ℝ) := by
      exact_mod_cast h1.le
    rw [Nat.cast_sub hN1, Nat.cast_one] at h2
    exact h2
  have hX_hi : (((N - 1) / s : ℕ) : ℝ) ≤ (N : ℝ) / (s : ℝ) := by
    have hspos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.2 hs.1
    rw [le_div_iff₀ hspos]
    have h1 : ((N - 1) / s) * s ≤ N := (Nat.div_mul_le_self (N - 1) s).trans (Nat.sub_le N 1)
    exact_mod_cast h1
  have hrho0 : 0 ≤ rhoSet (primesUpTo y) :=
    rhoSet_nonneg _ (fun p hp => (mem_primesUpTo.1 hp).2)
  have hrho1 : rhoSet (primesUpTo y) ≤ 1 := by
    apply Finset.prod_le_one
    · intro p hp
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_primesUpTo.1 hp).2.one_le
      have : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ hp1 (by positivity)
      linarith
    · intro p hp
      have hpp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 (mem_primesUpTo.1 hp).2.pos
      have : (0 : ℝ) < 1 / (p : ℝ) := div_pos one_pos hpp
      linarith
  have hmu_eq : mu y s = rhoSet (primesUpTo y) / (s : ℝ) := by
    unfold mu muSet; exact if_pos hs
  have hdiff_num :
      |(((Finset.Icc 1 ((N - 1) / s)).filter (fun r => Nat.Coprime r (primorial y))).card : ℝ) -
        mu y s * (N : ℝ)| ≤ C := by
    rw [hmu_eq]
    have htri :
        |(((Finset.Icc 1 ((N - 1) / s)).filter (fun r => Nat.Coprime r (primorial y))).card : ℝ) -
          rhoSet (primesUpTo y) / (s : ℝ) * (N : ℝ)| ≤
        |(((Finset.Icc 1 ((N - 1) / s)).filter (fun r => Nat.Coprime r (primorial y))).card : ℝ) -
          rhoSet (primesUpTo y) * (((N - 1) / s : ℕ) : ℝ)| +
        |rhoSet (primesUpTo y) * (((N - 1) / s : ℕ) : ℝ) -
          rhoSet (primesUpTo y) / (s : ℝ) * (N : ℝ)| := by
      have := abs_add_le
        ((((Finset.Icc 1 ((N - 1) / s)).filter (fun r => Nat.Coprime r (primorial y))).card : ℝ) -
          rhoSet (primesUpTo y) * (((N - 1) / s : ℕ) : ℝ))
        (rhoSet (primesUpTo y) * (((N - 1) / s : ℕ) : ℝ) -
          rhoSet (primesUpTo y) / (s : ℝ) * (N : ℝ))
      simpa using this
    have hterm2 : |rhoSet (primesUpTo y) * (((N - 1) / s : ℕ) : ℝ) -
        rhoSet (primesUpTo y) / (s : ℝ) * (N : ℝ)| ≤ 2 := by
      have hfac : rhoSet (primesUpTo y) * (((N - 1) / s : ℕ) : ℝ) -
          rhoSet (primesUpTo y) / (s : ℝ) * (N : ℝ) =
          rhoSet (primesUpTo y) * ((((N - 1) / s : ℕ) : ℝ) - (N : ℝ) / (s : ℝ)) := by ring
      rw [hfac, abs_mul, abs_of_nonneg hrho0]
      have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs.1
      have h1s : 1 / (s : ℝ) ≤ 1 := div_le_one_of_le₀ hs1 (by positivity)
      have habs : |(((N - 1) / s : ℕ) : ℝ) - (N : ℝ) / (s : ℝ)| ≤ 2 := by
        rw [abs_le]
        constructor
        · have : ((N : ℝ) - 1) / (s : ℝ) - 1 - (N : ℝ) / (s : ℝ) = -(1 / (s : ℝ)) - 1 := by ring
          linarith
        · linarith
      nlinarith
    linarith
  have hdiv :
      |(((Finset.Icc 1 ((N - 1) / s)).filter (fun r => Nat.Coprime r (primorial y))).card : ℝ) / (N : ℝ) -
        mu y s| ≤ C / (N : ℝ) := by
    have : (((Finset.Icc 1 ((N - 1) / s)).filter (fun r => Nat.Coprime r (primorial y))).card : ℝ) / (N : ℝ) -
        mu y s =
      ((((Finset.Icc 1 ((N - 1) / s)).filter (fun r => Nat.Coprime r (primorial y))).card : ℝ) -
        mu y s * (N : ℝ)) / (N : ℝ) := by
      field_simp [hNpos.ne']
    rw [this, abs_div, abs_of_pos hNpos]
    exact div_le_div_of_nonneg_right hdiff_num hNpos.le
  have hCN : C / (N : ℝ) < ε := by
    rw [div_lt_iff₀ hNpos]
    have hN0' : C / ε < (N : ℝ) := lt_of_lt_of_le hN0 (by exact_mod_cast (le_max_left N0 1).trans hN)
    have := (div_lt_iff₀ hε).1 hN0'
    linarith
  exact lt_of_le_of_lt hdiv hCN

/-- Exact limiting density of ANY `y`-smooth predicate `P (smoothPart y k)`. -/
lemma tendsto_density_smooth (y : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    Filter.Tendsto
      (fun N : ℕ => (((Finset.Ico 1 N).filter (fun k => P (smoothPart y k))).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds (∑' s : ℕ, if P s then mu y s else 0)) := by
  have hpy : ∀ p ∈ primesUpTo y, p.Prime := fun p hp => (mem_primesUpTo.1 hp).2
  have hsum_mu : HasSum (mu y) 1 := hasSum_muSet (primesUpTo y) hpy
  have hmu_nn : ∀ s, 0 ≤ mu y s := muSet_nonneg (primesUpTo y) hpy
  have hsum_P : Summable (fun s : ℕ => if P s then mu y s else 0) := by
    refine Summable.of_nonneg_of_le (fun s => by split_ifs; exact hmu_nn s; exact le_refl 0)
      (fun s => by split_ifs; exact le_refl _; exact hmu_nn s) hsum_mu.summable
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htend := hsum_mu.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨B, hB⟩ := htend (ε / 3) (by linarith)
  set F : Finset ℕ := (Finset.range B).filter (fun s => isSmooth y s)
  have hF_mass : 1 - ε / 3 < ∑ s ∈ F, mu y s := by
    have h1 := hB B (le_refl B)
    rw [Real.dist_eq, abs_lt] at h1
    have heq : ∑ s ∈ Finset.range B, mu y s = ∑ s ∈ F, mu y s := by
      symm; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hsm : isSmooth y s
      · rw [if_pos hsm]
      · rw [if_neg hsm]; unfold mu muSet; exact (if_neg hsm).symm
    linarith
  -- Tail of P outside F is < ε/3
  have hcompl_le : ∀ (f : ℕ → ℝ), (∀ s, 0 ≤ f s) → (∀ s, f s ≤ mu y s) →
      (∑' s : ℕ, f s) - ∑ s ∈ F, f s ≤ 1 - ∑ s ∈ F, mu y s := by
    intro f hf0 hfle
    have hf_sum : Summable f := Summable.of_nonneg_of_le hf0 hfle hsum_mu.summable
    have hdiff_f := hf_sum.sum_add_tsum_compl (s := F)
    have hdiff_mu := hsum_mu.summable.sum_add_tsum_compl (s := F)
    rw [hsum_mu.tsum_eq] at hdiff_mu
    have hsub : (∑' s : (↑(F : Set ℕ)ᶜ : Set ℕ), f s.1) ≤ ∑' s : (↑(F : Set ℕ)ᶜ : Set ℕ), mu y s.1 :=
      Summable.tsum_le_tsum (fun s => hfle s.1) (hf_sum.subtype _) (hsum_mu.summable.subtype _)
    linarith
  have htail_P : (∑' s : ℕ, if P s then mu y s else 0) -
      ∑ s ∈ F.filter P, mu y s < ε / 3 := by
    have hfin : ∑ s ∈ F.filter P, mu y s = ∑ s ∈ F, (if P s then mu y s else 0) :=
      Finset.sum_filter _ _
    rw [hfin]
    have hle := hcompl_le (fun s => if P s then mu y s else 0)
      (fun s => by split_ifs; exact hmu_nn s; exact le_refl 0)
      (fun s => by split_ifs; exact le_refl _; exact hmu_nn s)
    linarith
  have hFP_le_tsum : ∑ s ∈ F.filter P, mu y s ≤ ∑' s : ℕ, if P s then mu y s else 0 := by
    have h1 : ∑ s ∈ F.filter P, mu y s = ∑ s ∈ F.filter P, (if P s then mu y s else 0) :=
      Finset.sum_congr rfl (fun s hs => by rw [if_pos (Finset.mem_filter.1 hs).2])
    rw [h1]
    exact hsum_P.sum_le_tsum (F.filter P) (fun s _ => by split_ifs; exact hmu_nn s; exact le_refl 0)
  have htend_F : Filter.Tendsto
      (fun N : ℕ => (((Finset.Ico 1 N).filter (fun k => smoothPart y k ∈ F)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds (∑ s ∈ F, mu y s)) := by
    have hsum_t : Filter.Tendsto
        (fun N : ℕ => ∑ s ∈ F, (((Finset.Ico 1 N).filter (fun k => smoothPart y k = s)).card : ℝ) / (N : ℝ))
        Filter.atTop (nhds (∑ s ∈ F, mu y s)) :=
      tendsto_finset_sum F (fun s hs => tendsto_density_smooth_eq y s (Finset.mem_filter.1 hs).2)
    refine hsum_t.congr fun N => ?_
    rw [← Finset.sum_div]
    congr 1
    norm_cast
    have hpart : (Finset.Ico 1 N).filter (fun k => smoothPart y k ∈ F) =
        F.biUnion (fun s => (Finset.Ico 1 N).filter (fun k => smoothPart y k = s)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_biUnion]
      exact ⟨fun ⟨hk, hmem⟩ => ⟨smoothPart y k, hmem, hk, rfl⟩,
             fun ⟨s, hmem, hk, heq⟩ => ⟨hk, heq ▸ hmem⟩⟩
    rw [hpart, Finset.card_biUnion]
    intro s1 _ s2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_filter] at hk1 hk2
    exact hne (hk1.2.symm.trans hk2.2)
  have htend_FP : Filter.Tendsto
      (fun N : ℕ => (((Finset.Ico 1 N).filter (fun k => smoothPart y k ∈ F ∧ P (smoothPart y k))).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds (∑ s ∈ F.filter P, mu y s)) := by
    have hsum_t : Filter.Tendsto
        (fun N : ℕ => ∑ s ∈ F.filter P, (((Finset.Ico 1 N).filter (fun k => smoothPart y k = s)).card : ℝ) / (N : ℝ))
        Filter.atTop (nhds (∑ s ∈ F.filter P, mu y s)) :=
      tendsto_finset_sum (F.filter P) (fun s hs =>
        tendsto_density_smooth_eq y s (Finset.mem_filter.1 (Finset.mem_filter.1 hs).1).2)
    refine hsum_t.congr fun N => ?_
    rw [← Finset.sum_div]
    congr 1
    norm_cast
    have hpart : (Finset.Ico 1 N).filter (fun k => smoothPart y k ∈ F ∧ P (smoothPart y k)) =
        (F.filter P).biUnion (fun s => (Finset.Ico 1 N).filter (fun k => smoothPart y k = s)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨hk, hmem, hP⟩; exact ⟨smoothPart y k, ⟨hmem, hP⟩, hk, rfl⟩
      · rintro ⟨s, ⟨hmem, hP⟩, hk, heq⟩; exact ⟨hk, heq ▸ hmem, heq ▸ hP⟩
    rw [hpart, Finset.card_biUnion]
    intro s1 _ s2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_filter] at hk1 hk2
    exact hne (hk1.2.symm.trans hk2.2)
  rw [Metric.tendsto_atTop] at htend_F htend_FP
  obtain ⟨N1, hN1⟩ := htend_F (ε / 3) (by linarith)
  obtain ⟨N2, hN2⟩ := htend_FP (ε / 3) (by linarith)
  refine ⟨max (max N1 N2) 1, fun N hN => ?_⟩
  have h1 := hN1 N ((le_max_left N1 N2).trans ((le_max_left _ 1).trans hN))
  have h2 := hN2 N ((le_max_right N1 N2).trans ((le_max_left _ 1).trans hN))
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ 1).trans hN))
  rw [Real.dist_eq, abs_lt] at h1 h2 ⊢
  have hlo : (((Finset.Ico 1 N).filter (fun k => smoothPart y k ∈ F ∧ P (smoothPart y k))).card : ℝ) / (N : ℝ) ≤
      (((Finset.Ico 1 N).filter (fun k => P (smoothPart y k))).card : ℝ) / (N : ℝ) := by
    apply div_le_div_of_nonneg_right _ hNpos.le
    exact_mod_cast Finset.card_le_card (fun k hk => by
      simp only [Finset.mem_filter] at hk ⊢; exact ⟨hk.1, hk.2.2⟩)
  have hhi : (((Finset.Ico 1 N).filter (fun k => P (smoothPart y k))).card : ℝ) / (N : ℝ) ≤
      (((Finset.Ico 1 N).filter (fun k => smoothPart y k ∈ F ∧ P (smoothPart y k))).card : ℝ) / (N : ℝ) +
      (1 - (((Finset.Ico 1 N).filter (fun k => smoothPart y k ∈ F)).card : ℝ) / (N : ℝ)) := by
    have hnat : ((Finset.Ico 1 N).filter (fun k => P (smoothPart y k))).card +
        ((Finset.Ico 1 N).filter (fun k => smoothPart y k ∈ F)).card ≤
        ((Finset.Ico 1 N).filter (fun k => smoothPart y k ∈ F ∧ P (smoothPart y k))).card + N := by
      have hcomp : ((Finset.Ico 1 N).filter (fun k => smoothPart y k ∈ F)).card +
          ((Finset.Ico 1 N).filter (fun k => smoothPart y k ∉ F)).card = (Finset.Ico 1 N).card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 (fun _ _ h1 h2 => h2 h1))]
        congr 1; ext k; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      have hcard_Ico : (Finset.Ico 1 N).card ≤ N := by rw [Nat.card_Ico]; omega
      have hsub : (Finset.Ico 1 N).filter (fun k => P (smoothPart y k)) ⊆
          (Finset.Ico 1 N).filter (fun k => smoothPart y k ∈ F ∧ P (smoothPart y k)) ∪
          (Finset.Ico 1 N).filter (fun k => smoothPart y k ∉ F) := by
        intro k hk; simp only [Finset.mem_filter, Finset.mem_union] at hk ⊢
        by_cases hF : smoothPart y k ∈ F
        · left; exact ⟨hk.1, hF, hk.2⟩
        · right; exact ⟨hk.1, hF⟩
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      omega
    have hreal : (((Finset.Ico 1 N).filter (fun k => P (smoothPart y k))).card : ℝ) +
        (((Finset.Ico 1 N).filter (fun k => smoothPart y k ∈ F)).card : ℝ) ≤
        (((Finset.Ico 1 N).filter (fun k => smoothPart y k ∈ F ∧ P (smoothPart y k))).card : ℝ) + (N : ℝ) := by
      exact_mod_cast hnat
    have := div_le_div_of_nonneg_right hreal hNpos.le
    rw [add_div, add_div, div_self hNpos.ne'] at this
    linarith
  constructor <;> linarith

/-- `{1 ≤ k < N | roughPart y k = 1}` (i.e. `y`-smooth numbers) has density `0`. -/
lemma tendsto_density_roughPart_eq_one (y : ℕ) :
    Filter.Tendsto
      (fun N : ℕ => (((Finset.Ico 1 N).filter (fun k => roughPart y k = 1)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0) := by
  have hpy : ∀ p ∈ primesUpTo y, p.Prime := fun p hp => (mem_primesUpTo.1 hp).2
  have hsum_mu : HasSum (mu y) 1 := hasSum_muSet (primesUpTo y) hpy
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htend := hsum_mu.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨B, hB⟩ := htend (ε / 3) (by linarith)
  set F : Finset ℕ := (Finset.range B).filter (fun s => isSmooth y s)
  have hF_mass : 1 - ε / 3 < ∑ s ∈ F, mu y s := by
    have h1 := hB B (le_refl B)
    rw [Real.dist_eq, abs_lt] at h1
    have heq : ∑ s ∈ Finset.range B, mu y s = ∑ s ∈ F, mu y s := by
      symm; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hsm : isSmooth y s
      · rw [if_pos hsm]
      · rw [if_neg hsm]; unfold mu muSet; exact (if_neg hsm).symm
    linarith
  have htend_notF := tendsto_density_smooth y (fun s => s ∉ F)
  have htsum_notF : (∑' s : ℕ, if s ∉ F then mu y s else 0) < ε / 3 := by
    have h1 := hsum_mu.summable.sum_add_tsum_compl (s := F)
    rw [hsum_mu.tsum_eq] at h1
    have h2 : (∑' s : ℕ, if s ∉ F then mu y s else 0) = ∑' s : (↑(F : Set ℕ)ᶜ : Set ℕ), mu y s.1 := by
      symm
      calc ∑' s : (↑(F : Set ℕ)ᶜ : Set ℕ), mu y s.1
          = ∑' s : (↑(F : Set ℕ)ᶜ : Set ℕ), (if s.1 ∉ F then mu y s.1 else 0) := by
            congr 1; ext ⟨s, hs⟩
            simp only [Set.mem_compl_iff, Finset.mem_coe] at hs
            rw [if_pos hs]
        _ = ∑' s : ℕ, if s ∉ F then mu y s else 0 :=
            Subtype.val_injective.tsum_eq (f := fun s => if s ∉ F then mu y s else 0) (by
              intro s hs
              simp only [Function.mem_support, ne_eq] at hs
              have hnot : s ∉ F := by
                intro hF; exact hs (if_neg (not_not.2 hF))
              exact ⟨⟨s, hnot⟩, rfl⟩)
    linarith
  rw [Metric.tendsto_atTop] at htend_notF
  obtain ⟨N1, hN1⟩ := htend_notF (ε / 3) (by linarith)
  obtain ⟨N2, hN2⟩ := exists_nat_gt ((F.card : ℝ) / (ε / 3))
  refine ⟨max (max N1 N2) 1, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ 1).trans hN))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hsub : (Finset.Ico 1 N).filter (fun k => roughPart y k = 1) ⊆
      F ∪ (Finset.Ico 1 N).filter (fun k => smoothPart y k ∉ F) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_union] at hk ⊢
    by_cases hF : smoothPart y k ∈ F
    · left
      have heq : k = smoothPart y k := by
        have := smoothPart_mul_roughPart y k
        rw [hk.2, mul_one] at this; exact this.symm
      rwa [heq]
    · right; exact ⟨hk.1, hF⟩
  have hcard_le : (((Finset.Ico 1 N).filter (fun k => roughPart y k = 1)).card : ℝ) / (N : ℝ) ≤
      (F.card : ℝ) / (N : ℝ) +
      (((Finset.Ico 1 N).filter (fun k => smoothPart y k ∉ F)).card : ℝ) / (N : ℝ) := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hNpos.le
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h1 := hN1 N ((le_max_left N1 N2).trans ((le_max_left _ 1).trans hN))
  rw [Real.dist_eq, abs_lt] at h1
  have hFN : (F.card : ℝ) / (N : ℝ) < ε / 3 := by
    rw [div_lt_iff₀ hNpos]
    have hN2' : (F.card : ℝ) / (ε / 3) < (N : ℝ) :=
      lt_of_lt_of_le hN2 (by exact_mod_cast (le_max_right N1 N2).trans ((le_max_left _ 1).trans hN))
    have := (div_lt_iff₀ (by linarith : 0 < ε / 3)).1 hN2'
    linarith
  linarith [hcard_le, h1.2, htsum_notF, hFN]

/-- Number of bi-unitary abundant integers in `[1, N)`. -/
def countAbundant (N : ℕ) : ℕ :=
  ((Finset.Ico 1 N).filter (fun k => 2 * k < usigma k)).card

lemma a_eq_countAbundant (n : ℕ) : a n = countAbundant (10 ^ n) := by
  unfold a countAbundant; congr 1; ext k; simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]; constructor
  · rintro ⟨hl,hh⟩
    refine ⟨⟨?_,hl⟩,hh⟩
    cases k with
    | zero => simp [usigma_zero] at hh
    | succ k => omega
  · exact fun h => ⟨h.1.2,h.2⟩
lemma two_lt_g_iff {k : ℕ} (hk : 1 ≤ k) : 2 < g k ↔ 2 * k < usigma k := by
  unfold g
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [lt_div_iff₀ hkpos]
  exact_mod_cast Iff.rfl

/-- Lower smooth density `P(g(k_{≤y}) ≥ 2)`. -/
noncomputable def d_ge (y : ℕ) : ℝ := ∑' s : ℕ, if 2 ≤ g s then mu y s else 0

/-- Candidate limiting density `d = sup_y d_ge(y)`. -/
noncomputable def d_lim : ℝ := ⨆ y : ℕ, d_ge y

lemma d_ge_le_one (y : ℕ) : d_ge y ≤ 1 := by
  have hpy : ∀ p ∈ primesUpTo y, p.Prime := fun p hp => (mem_primesUpTo.1 hp).2
  have hsum := hasSum_muSet (primesUpTo y) hpy
  calc d_ge y
      ≤ ∑' s, mu y s := Summable.tsum_le_tsum
          (fun s => by split_ifs; exact le_refl _; exact muSet_nonneg _ hpy s)
          (Summable.of_nonneg_of_le (fun s => by split_ifs; exact muSet_nonneg _ hpy s; exact le_refl 0)
            (fun s => by split_ifs; exact le_refl _; exact muSet_nonneg _ hpy s) hsum.summable)
          hsum.summable
    _ = 1 := hsum.tsum_eq

lemma d_ge_nonneg (y : ℕ) : 0 ≤ d_ge y := by
  have hpy : ∀ p ∈ primesUpTo y, p.Prime := fun p hp => (mem_primesUpTo.1 hp).2
  exact tsum_nonneg (fun s => by split_ifs; exact muSet_nonneg _ hpy s; exact le_refl 0)

lemma d_ge_mono : Monotone d_ge := by
  intro y1 y2 hy
  have hsub : primesUpTo y1 ⊆ primesUpTo y2 := by
    intro p hp; rw [mem_primesUpTo] at hp ⊢; exact ⟨hp.1.trans hy, hp.2⟩
  set S1 := primesUpTo y1
  set S2 := primesUpTo y2 \ primesUpTo y1
  have hunion : primesUpTo y2 = S1 ∪ S2 := (Finset.union_sdiff_of_subset hsub).symm
  have hdisj : Disjoint S1 S2 := Finset.disjoint_sdiff
  have h1 : ∀ p ∈ S1, p.Prime := fun p hp => (mem_primesUpTo.1 hp).2
  have h2 : ∀ p ∈ S2, p.Prime := fun p hp => (mem_primesUpTo.1 (Finset.mem_sdiff.1 hp).1).2
  have h_eq1 : d_ge y1 = ∑' s : ℕ, muSet S1 s * (if 2 ≤ g s then (1 : ℝ) else 0) := by
    unfold d_ge mu; congr 1; ext s; split_ifs <;> ring
  have h_eq2 : d_ge y2 = ∑' s : ℕ, muSet (S1 ∪ S2) s * (if 2 ≤ g s then (1 : ℝ) else 0) := by
    unfold d_ge mu; rw [hunion]; congr 1; ext s; split_ifs <;> ring
  rw [h_eq1, h_eq2, muSet_union_tsum h1 h2 hdisj (C := 1)
    (fun s => by split_ifs <;> norm_num) (fun s => by split_ifs <;> norm_num)]
  refine Summable.tsum_le_tsum (fun s1 => ?_)
    (summable_muSet_mul_bounded h1 (C := 1) (fun _ => by split_ifs <;> norm_num) (fun _ => by split_ifs <;> norm_num))
    (summable_muSet_mul_bounded h1 (C := 1)
      (fun s1 => tsum_nonneg (fun s2 => mul_nonneg (muSet_nonneg S2 h2 s2) (by split_ifs <;> norm_num)))
      (fun s1 => by
        calc ∑' s2, muSet S2 s2 * (if 2 ≤ g (s1 * s2) then (1 : ℝ) else 0)
            ≤ ∑' s2, muSet S2 s2 := Summable.tsum_le_tsum
              (fun s2 => by split_ifs; simp; simp [muSet_nonneg S2 h2 s2])
              (summable_muSet_mul_bounded h2 (C := 1) (fun _ => by split_ifs <;> norm_num) (fun _ => by split_ifs <;> norm_num))
              (summable_muSet S2 h2)
          _ = 1 := tsum_muSet S2 h2))
  by_cases hs1 : isSmoothOn S1 s1
  · apply mul_le_mul_of_nonneg_left _ (muSet_nonneg S1 h1 s1)
    by_cases hg1 : 2 ≤ g s1
    · rw [if_pos hg1]
      calc (1 : ℝ) = ∑' s2, muSet S2 s2 := (tsum_muSet S2 h2).symm
        _ ≤ ∑' s2, muSet S2 s2 * (if 2 ≤ g (s1 * s2) then (1 : ℝ) else 0) := by
          refine Summable.tsum_le_tsum (fun s2 => ?_) (summable_muSet S2 h2)
            (summable_muSet_mul_bounded h2 (C := 1) (fun _ => by split_ifs <;> norm_num) (fun _ => by split_ifs <;> norm_num))
          by_cases hs2 : isSmoothOn S2 s2
          · have hcop : Nat.Coprime s1 s2 := isSmoothOn_coprime hdisj hs1 hs2
            have hg12 : 2 ≤ g (s1 * s2) := by
              rw [g_mul hcop]
              have := g_ge_one hs2.1
              nlinarith
            rw [if_pos hg12, mul_one]
          · simp [muSet, hs2]
    · rw [if_neg hg1]
      exact tsum_nonneg (fun s2 => mul_nonneg (muSet_nonneg S2 h2 s2) (by split_ifs <;> norm_num))
  · simp [muSet, hs1]

lemma d_ge_le_d_lim (y : ℕ) : d_ge y ≤ d_lim :=
  le_ciSup ⟨1, Set.forall_mem_range.2 d_ge_le_one⟩ y

lemma d_lim_le_one : d_lim ≤ 1 :=
  ciSup_le d_ge_le_one

lemma eventually_d_ge_sub_lt_density (y : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in Filter.atTop, d_ge y - ε < (countAbundant N : ℝ) / (N : ℝ) := by
  have h1 := tendsto_density_smooth y (fun s => 2 ≤ g s)
  have h2 := tendsto_density_roughPart_eq_one y
  have hsub := h1.sub h2
  rw [sub_zero] at hsub
  have hev := (Metric.tendsto_atTop.1 hsub) ε hε
  filter_upwards [Filter.eventually_ge_atTop (max hev.choose 1)] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ 1).trans hN))
  have hdist := hev.choose_spec N ((le_max_left _ 1).trans hN)
  rw [Real.dist_eq, abs_lt] at hdist
  have hset : (Finset.Ico 1 N).filter (fun k => 2 ≤ g (smoothPart y k)) ⊆
      (Finset.Ico 1 N).filter (fun k => 2 * k < usigma k) ∪
      (Finset.Ico 1 N).filter (fun k => roughPart y k = 1) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union] at hk ⊢
    by_cases hr1 : roughPart y k = 1
    · right; exact ⟨hk.1, hr1⟩
    · left
      refine ⟨hk.1, (two_lt_g_iff hk.1.1).1 ?_⟩
      rw [g_eq_smooth_mul_rough hk.1.1]
      have hr_pos : 0 < roughPart y k := (isRough_roughPart (y := y) hk.1.1).1
      have hr2 : 2 ≤ roughPart y k := by omega
      have hgt := g_gt_one hr2
      nlinarith
  have hcard := (Finset.card_le_card hset).trans (Finset.card_union_le _ _)
  have hreal : (((Finset.Ico 1 N).filter (fun k => 2 ≤ g (smoothPart y k))).card : ℝ) / (N : ℝ) -
      (((Finset.Ico 1 N).filter (fun k => roughPart y k = 1)).card : ℝ) / (N : ℝ) ≤
      (countAbundant N : ℝ) / (N : ℝ) := by
    rw [← sub_div]
    apply div_le_div_of_nonneg_right _ hNpos.le
    have : (((Finset.Ico 1 N).filter (fun k => 2 ≤ g (smoothPart y k))).card : ℝ) ≤
        (countAbundant N : ℝ) +
        (((Finset.Ico 1 N).filter (fun k => roughPart y k = 1)).card : ℝ) := by
      exact_mod_cast hcard
    linarith
  unfold d_ge at *
  linarith

/-! ### Section 3: Cube-free majorant `G`, `H_t`, and rough-part moment/Markov bounds -/

noncomputable def G_pe (p e : ℕ) : ℝ :=
  if e = 0 then 1 else if e = 1 then ((p : ℝ) + 1) / (p : ℝ) else (p : ℝ) / ((p : ℝ) - 1)

noncomputable def G (r : ℕ) : ℝ :=
  ∏ p ∈ r.primeFactors, G_pe p (r.factorization p)

noncomputable def H_pe (t p e : ℕ) : ℝ :=
  if e = 0 then 1
  else if e = 1 then (((p : ℝ) + 1) / (p : ℝ)) ^ t - 1
  else if e = 2 then ((p : ℝ) / ((p : ℝ) - 1)) ^ t - (((p : ℝ) + 1) / (p : ℝ)) ^ t
  else 0

noncomputable def H (t d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, H_pe t p (d.factorization p)

lemma G_pe_nonneg {p : ℕ} (hp : p.Prime) (e : ℕ) : 0 ≤ G_pe p e := by
  unfold G_pe
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  split_ifs <;> positivity

lemma g_prime_pow_le_G_pe {p : ℕ} (hp : p.Prime) (e : ℕ) : g (p ^ e) ≤ G_pe p e := by
  unfold G_pe
  split_ifs with h0 h1
  · subst h0; simp [g_one]
  · subst h1; rw [pow_one, g_prime_pow_one hp]
  · exact (g_prime_pow_lt hp).le

lemma g_eq_prod_primeFactors {r : ℕ} (hr : 0 < r) :
    g r = ∏ p ∈ r.primeFactors, g (p ^ (r.factorization p)) := by
  conv_lhs => rw [← Nat.factorization_prod_pow_eq_self hr.ne']
  rw [Finsupp.prod, Nat.support_factorization]
  suffices h : ∀ (S : Finset ℕ) (f : ℕ → ℕ), (∀ p ∈ S, p.Prime) →
      g (∏ p ∈ S, p ^ f p) = ∏ p ∈ S, g (p ^ f p) by
    exact h r.primeFactors (fun p => r.factorization p) (fun p hp => Nat.prime_of_mem_primeFactors hp)
  intro S f hS
  induction S using Finset.induction_on with
  | empty => simp [g_one]
  | @insert q S hq ih =>
    have hq_p := hS q (Finset.mem_insert_self q S)
    have hS' : ∀ p ∈ S, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime (q ^ f q) (∏ p ∈ S, p ^ f p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hp_p := hS' p hp
      have hne : q ≠ p := fun h => hq (h ▸ hp)
      exact ((Nat.coprime_primes hq_p hp_p).2 hne).pow _ _
    rw [Finset.prod_insert hq, g_mul hcop, ih hS', Finset.prod_insert hq]

lemma g_le_G {r : ℕ} (hr : 0 < r) : g r ≤ G r := by
  rw [g_eq_prod_primeFactors hr, G]
  exact Finset.prod_le_prod (fun p _ => g_nonneg _)
    (fun p hp => g_prime_pow_le_G_pe (Nat.prime_of_mem_primeFactors hp) _)

lemma H_pe_nonneg (t : ℕ) {p : ℕ} (hp : p.Prime) (e : ℕ) : 0 ≤ H_pe t p e := by
  unfold H_pe
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hppos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp1pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  split_ifs
  · norm_num
  · have h1 : (1 : ℝ) ≤ ((p : ℝ) + 1) / (p : ℝ) := by rw [le_div_iff₀ hppos]; linarith
    have : (1 : ℝ) ≤ (((p : ℝ) + 1) / (p : ℝ)) ^ t := one_le_pow₀ h1
    linarith
  · have h1 : ((p : ℝ) + 1) / (p : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
      rw [div_le_div_iff₀ hppos hp1pos]; nlinarith
    have h0 : (0 : ℝ) ≤ ((p : ℝ) + 1) / (p : ℝ) := by positivity
    have := pow_le_pow_left₀ h0 h1 t
    linarith
  · norm_num

lemma H_nonneg (t d : ℕ) : 0 ≤ H t d := by
  unfold H
  exact Finset.prod_nonneg (fun p hp => H_pe_nonneg t (Nat.prime_of_mem_primeFactors hp) _)

lemma H_one (t : ℕ) : H t 1 = 1 := by simp [H]

lemma H_mul (t : ℕ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hcop : Nat.Coprime m n) :
    H t (m * n) = H t m * H t n := by
  unfold H
  rw [Nat.primeFactors_mul hm hn]
  have hdisj : Disjoint m.primeFactors n.primeFactors := hcop.disjoint_primeFactors
  rw [Finset.prod_union hdisj]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply]
    have h0 : n.factorization p = 0 :=
      Finsupp.notMem_support_iff.1 (by rw [Nat.support_factorization]; exact Finset.disjoint_left.1 hdisj hp)
    rw [h0, add_zero]
  · refine Finset.prod_congr rfl fun p hp => ?_
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply]
    have h0 : m.factorization p = 0 :=
      Finsupp.notMem_support_iff.1 (by rw [Nat.support_factorization]; exact Finset.disjoint_right.1 hdisj hp)
    rw [h0, zero_add]

lemma H_prime_pow (t : ℕ) {p : ℕ} (hp : p.Prime) (e : ℕ) : H t (p ^ e) = H_pe t p e := by
  by_cases he : e = 0
  · subst he; simp [H, H_pe]
  · unfold H
    rw [Nat.primeFactors_pow p he, hp.primeFactors, Finset.prod_singleton,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization_self, mul_one]

lemma sum_H_prime_pow (t : ℕ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, H t d = G_pe p e ^ t := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, H_prime_pow t hp]
  rcases e with _ | _ | e
  · simp [H_pe, G_pe]
  · simp [Finset.sum_range_succ, H_pe, G_pe]
  · rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
    have hrest : ∑ x ∈ Finset.range e, H_pe t p (x + 1 + 1 + 1) = 0 :=
      Finset.sum_eq_zero (fun x _ => by simp [H_pe])
    rw [hrest, zero_add]
    simp [H_pe, G_pe]

lemma G_pow_eq_sum_H (t : ℕ) {r : ℕ} (hr : 0 < r) :
    G r ^ t = ∑ d ∈ r.divisors, H t d := by
  have hsum_mul : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → Nat.Coprime m n →
      ∑ d ∈ (m * n).divisors, H t d = (∑ d ∈ m.divisors, H t d) * (∑ d ∈ n.divisors, H t d) := by
    intro m n hm hn hcop
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) ↑(m.divisors ×ˢ n.divisors) := by
      rintro ⟨a1, a2⟩ ha ⟨b1, b2⟩ hb heq
      dsimp only at heq
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Nat.mem_divisors] at ha hb
      have h12 : a1 ∣ b1 :=
        ((hcop.coprime_dvd_left ha.1.1).coprime_dvd_right hb.2.1).dvd_of_dvd_mul_right (heq ▸ dvd_mul_right a1 a2)
      have h21 : b1 ∣ a1 :=
        ((hcop.coprime_dvd_left hb.1.1).coprime_dvd_right ha.2.1).dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right b1 b2)
      have eq1 : a1 = b1 := Nat.dvd_antisymm h12 h21
      have ha1_pos : 0 < a1 := Nat.pos_of_dvd_of_pos ha.1.1 (Nat.pos_of_ne_zero hm)
      exact Prod.ext eq1 (Nat.eq_of_mul_eq_mul_left ha1_pos (eq1 ▸ heq))
    have hbij : (m.divisors ×ˢ n.divisors).image (fun p : ℕ × ℕ => p.1 * p.2) = (m * n).divisors := by
      ext d
      simp only [Finset.mem_image, Finset.mem_product, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨a, b⟩, ⟨⟨ha, _⟩, ⟨hb, _⟩⟩, rfl⟩
        exact ⟨mul_dvd_mul ha hb, mul_ne_zero hm hn⟩
      · rintro ⟨hd, _⟩
        have ha : d.gcd m ∣ m := Nat.gcd_dvd_right d m
        have hb : d.gcd n ∣ n := Nat.gcd_dvd_right d n
        have heq : d.gcd m * d.gcd n = d := by
          have := Nat.Coprime.gcd_mul d hcop
          rw [Nat.gcd_eq_left hd] at this; exact this.symm
        exact ⟨(d.gcd m, d.gcd n), ⟨⟨ha, hm⟩, ⟨hb, hn⟩⟩, heq⟩
    rw [← hbij, Finset.sum_image hinj, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p hp => ?_
    rcases Finset.mem_product.1 hp with ⟨hp1, hp2⟩
    have hd1 := Nat.mem_divisors.1 hp1
    have hd2 := Nat.mem_divisors.1 hp2
    have hp1_ne : p.1 ≠ 0 := (Nat.pos_of_dvd_of_pos hd1.1 (Nat.pos_of_ne_zero hm)).ne'
    have hp2_ne : p.2 ≠ 0 := (Nat.pos_of_dvd_of_pos hd2.1 (Nat.pos_of_ne_zero hn)).ne'
    exact H_mul t hp1_ne hp2_ne ((hcop.coprime_dvd_left hd1.1).coprime_dvd_right hd2.1)
  have hprod_div : ∀ (S : Finset ℕ) (f : ℕ → ℕ), (∀ p ∈ S, p.Prime) →
      ∑ d ∈ (∏ p ∈ S, p ^ f p).divisors, H t d = ∏ p ∈ S, G_pe p (f p) ^ t := by
    intro S f hS
    induction S using Finset.induction_on with
    | empty => simp [H_one]
    | @insert q S hq ih =>
      have hq_p := hS q (Finset.mem_insert_self q S)
      have hS' : ∀ p ∈ S, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
      have hcop : Nat.Coprime (q ^ f q) (∏ p ∈ S, p ^ f p) := by
        refine Nat.Coprime.prod_right fun p hp => ?_
        exact ((Nat.coprime_primes hq_p (hS' p hp)).2 (fun h => hq (h ▸ hp))).pow _ _
      have hne1 : q ^ f q ≠ 0 := pow_ne_zero _ hq_p.ne_zero
      have hne2 : ∏ p ∈ S, p ^ f p ≠ 0 :=
        Finset.prod_ne_zero_iff.2 (fun p hp => pow_ne_zero _ (hS' p hp).ne_zero)
      rw [Finset.prod_insert hq, hsum_mul hne1 hne2 hcop, sum_H_prime_pow t hq_p, ih hS',
        Finset.prod_insert hq]
  rw [G, ← Finset.prod_pow]
  conv_rhs => rw [← Nat.factorization_prod_pow_eq_self hr.ne', Finsupp.prod, Nat.support_factorization]
  exact (hprod_div r.primeFactors (fun p => r.factorization p)
    (fun p hp => Nat.prime_of_mem_primeFactors hp)).symm

/-- Primes in `(y, D]`. -/
def primesIn (y D : ℕ) : Finset ℕ := (Finset.Ioc y D).filter Nat.Prime

/-- Finite Euler product upper bound on `∑_{1 ≤ d ≤ D, isRough y d} H(t, d) / d`. -/
lemma sum_H_div_le_prod (t y D : ℕ) :
    ∑ d ∈ (Finset.Icc 1 D).filter (fun d => isRough y d), H t d / (d : ℝ) ≤
      ∏ p ∈ primesIn y D, (1 + H_pe t p 1 / (p : ℝ) + H_pe t p 2 / (p : ℝ) ^ 2) := by
  suffices h : ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime) →
      ∀ (A : Finset ℕ), (∀ d ∈ A, isSmoothOn S d) →
        ∑ d ∈ A, H t d / (d : ℝ) ≤
          ∏ p ∈ S, (1 + H_pe t p 1 / (p : ℝ) + H_pe t p 2 / (p : ℝ) ^ 2) by
    refine h (primesIn y D) (fun p hp => (Finset.mem_filter.1 hp).2)
      ((Finset.Icc 1 D).filter (fun d => isRough y d)) ?_
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd
    refine ⟨hd.2.1, fun p hp hdvd => ?_⟩
    simp only [primesIn, Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨hd.2.2 p hp hdvd, (Nat.le_of_dvd hd.2.1 hdvd).trans hd.1.2⟩, hp⟩
  intro S hS
  induction S using Finset.induction_on with
  | empty =>
    intro A hA
    rw [Finset.prod_empty]
    have hsub : A ⊆ {1} := by
      intro d hd
      rw [Finset.mem_singleton]
      have hsm := hA d hd
      by_contra hne
      obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
      exact Finset.notMem_empty p (hsm.2 p hp hdvd)
    calc ∑ d ∈ A, H t d / (d : ℝ)
        ≤ ∑ d ∈ ({1} : Finset ℕ), H t d / (d : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => div_nonneg (H_nonneg t d) (Nat.cast_nonneg d))
      _ = 1 := by simp [H_one]
  | @insert q S hq ih =>
    intro A hA
    have hq_p : q.Prime := hS q (Finset.mem_insert_self q S)
    have hS' : ∀ p ∈ S, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert hq]
    set A0 := A.filter (fun d => d.factorization q = 0)
    set A1 := A.filter (fun d => d.factorization q = 1)
    set A2 := A.filter (fun d => d.factorization q = 2)
    have hsum_split : ∑ d ∈ A, H t d / (d : ℝ) =
        ∑ d ∈ A0, H t d / (d : ℝ) + ∑ d ∈ A1, H t d / (d : ℝ) + ∑ d ∈ A2, H t d / (d : ℝ) := by
      have hA_filt : ∑ d ∈ A, H t d / (d : ℝ) =
          ∑ d ∈ A.filter (fun d => d.factorization q ≤ 2), H t d / (d : ℝ) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot => ?_
        simp only [Finset.mem_filter, not_and, not_le] at hnot
        have hgt : 2 < d.factorization q := hnot hd
        have hq_mem : q ∈ d.primeFactors := by
          rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.2 (by omega)
        have h0 : H t d = 0 := by
          unfold H
          refine Finset.prod_eq_zero hq_mem ?_
          unfold H_pe
          have : d.factorization q ≠ 0 := by omega
          have : d.factorization q ≠ 1 := by omega
          have : d.factorization q ≠ 2 := by omega
          simp [*]
        rw [h0, zero_div]
      rw [hA_filt]
      have hdisj01 : Disjoint A0 A1 := Finset.disjoint_filter.2 (fun _ _ h0 h1 => by omega)
      have hdisj012 : Disjoint (A0 ∪ A1) A2 := Finset.disjoint_left.2 fun d hd1 hd2 => by
        simp only [Finset.mem_union, A0, A1, A2, Finset.mem_filter] at hd1 hd2; omega
      have hunion : A.filter (fun d => d.factorization q ≤ 2) = (A0 ∪ A1) ∪ A2 := by
        ext d; simp only [Finset.mem_union, A0, A1, A2, Finset.mem_filter]
        constructor
        · rintro ⟨hd, hle⟩
          have : d.factorization q = 0 ∨ d.factorization q = 1 ∨ d.factorization q = 2 := by omega
          rcases this with h | h | h
          · exact Or.inl (Or.inl ⟨hd, h⟩)
          · exact Or.inl (Or.inr ⟨hd, h⟩)
          · exact Or.inr ⟨hd, h⟩
        · rintro ((⟨hd, h⟩ | ⟨hd, h⟩) | ⟨hd, h⟩) <;> exact ⟨hd, by omega⟩
      rw [hunion, Finset.sum_union hdisj012, Finset.sum_union hdisj01]
    rw [hsum_split]
    have hbound : ∀ (e : ℕ) (Ae : Finset ℕ), Ae ⊆ A → (∀ d ∈ Ae, d.factorization q = e) →
        ∑ d ∈ Ae, H t d / (d : ℝ) ≤
          (H_pe t q e / (q : ℝ) ^ e) *
            ∏ p ∈ S, (1 + H_pe t p 1 / (p : ℝ) + H_pe t p 2 / (p : ℝ) ^ 2) := by
      intro e Ae hAe he
      set Be := Ae.image (fun d => d / q ^ e)
      have hBe_sm : ∀ m ∈ Be, isSmoothOn S m := by
        intro m hm
        rcases Finset.mem_image.1 hm with ⟨d, hd, rfl⟩
        have hsm := hA d (hAe hd)
        have hqe_dvd : q ^ e ∣ d := by rw [← he d hd]; exact Nat.ordProj_dvd d q
        have hm_pos : 0 < d / q ^ e := Nat.div_pos (Nat.le_of_dvd hsm.1 hqe_dvd) (pow_pos hq_p.pos e)
        refine ⟨hm_pos, fun p hp hdvd => ?_⟩
        have hp_mem := hsm.2 p hp (hdvd.trans (Nat.div_dvd_of_dvd hqe_dvd))
        rcases Finset.mem_insert.1 hp_mem with hpq | hpS
        · exfalso
          subst hpq
          have hmul : p ^ e * (d / p ^ e) = d := Nat.mul_div_cancel' hqe_dvd
          have hfac := congrArg (fun n => n.factorization p) hmul
          rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hm_pos.ne', Finsupp.add_apply,
            Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization_self, mul_one,
            he d hd] at hfac
          have hpos := Nat.Prime.factorization_pos_of_dvd hp hm_pos.ne' hdvd
          omega
        · exact hpS
      have hinj : Set.InjOn (fun d => d / q ^ e) ↑Ae := by
        intro d1 hd1 d2 hd2 heq
        dsimp only at heq
        have h1 : q ^ e ∣ d1 := by rw [← he d1 hd1]; exact Nat.ordProj_dvd d1 q
        have h2 : q ^ e ∣ d2 := by rw [← he d2 hd2]; exact Nat.ordProj_dvd d2 q
        rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
      have hsum_eq : ∑ d ∈ Ae, H t d / (d : ℝ) =
          (H_pe t q e / (q : ℝ) ^ e) * ∑ m ∈ Be, H t m / (m : ℝ) := by
        rw [Finset.mul_sum, Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hsm := hA d (hAe hd)
        have hqe_dvd : q ^ e ∣ d := by rw [← he d hd]; exact Nat.ordProj_dvd d q
        have hm_pos : 0 < d / q ^ e := Nat.div_pos (Nat.le_of_dvd hsm.1 hqe_dvd) (pow_pos hq_p.pos e)
        have hcop : Nat.Coprime (q ^ e) (d / q ^ e) := by
          have hm_sm := hBe_sm (d / q ^ e) (Finset.mem_image_of_mem _ hd)
          by_cases he0 : e = 0
          · subst he0; simp
          · rw [Nat.coprime_pow_left_iff (Nat.pos_of_ne_zero he0)]
            exact hq_p.coprime_iff_not_dvd.2 (fun hdvd => hq (hm_sm.2 q hq_p hdvd))
        have hd_eq : d = q ^ e * (d / q ^ e) := (Nat.mul_div_cancel' hqe_dvd).symm
        conv_lhs => rw [hd_eq]
        rw [H_mul t (pow_ne_zero _ hq_p.ne_zero) hm_pos.ne' hcop, H_prime_pow t hq_p e,
          Nat.cast_mul, Nat.cast_pow]
        ring
      rw [hsum_eq]
      exact mul_le_mul_of_nonneg_left (ih hS' Be hBe_sm)
        (div_nonneg (H_pe_nonneg t hq_p e) (by positivity))
    have hb0 := hbound 0 A0 (Finset.filter_subset _ _) (fun d hd => (Finset.mem_filter.1 hd).2)
    have hb1 := hbound 1 A1 (Finset.filter_subset _ _) (fun d hd => (Finset.mem_filter.1 hd).2)
    have hb2 := hbound 2 A2 (Finset.filter_subset _ _) (fun d hd => (Finset.mem_filter.1 hd).2)
    have h0_simp : H_pe t q 0 / (q : ℝ) ^ 0 = 1 := by simp [H_pe]
    have h1_simp : H_pe t q 1 / (q : ℝ) ^ 1 = H_pe t q 1 / (q : ℝ) := by rw [pow_one]
    rw [h0_simp, one_mul] at hb0
    rw [h1_simp] at hb1
    linarith

lemma H_pe_factor_le_one {p : ℕ} (hp : p.Prime) :
    H_pe 1 p 1 / (p : ℝ) + H_pe 1 p 2 / (p : ℝ) ^ 2 ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  simp only [H_pe, show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega,
    show (2 : ℕ) ≠ 1 by omega, ↓reduceIte, pow_one]
  rw [div_add_div _ _ hp0.ne' (pow_ne_zero 2 hp0.ne')]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  field_simp [hp0.ne', hp1.ne']
  nlinarith

lemma exp_sub_one_le_mul_exp {u : ℝ} (_hu : 0 ≤ u) :
    Real.exp u - 1 ≤ u * Real.exp u := by
  have h := Real.add_one_le_exp (-u)
  rw [Real.exp_neg] at h
  have hexp : 0 < Real.exp u := Real.exp_pos u
  have hmul : (1 - u) * Real.exp u ≤ (Real.exp u)⁻¹ * Real.exp u :=
    mul_le_mul_of_nonneg_right (by linarith) hexp.le
  rw [inv_mul_cancel₀ hexp.ne'] at hmul
  linarith

lemma H_pe_factor_le (t : ℕ) {y p : ℕ} (hy : 2 ≤ y) (hp : p.Prime) (hpy : y < p) :
    H_pe t p 1 / (p : ℝ) + H_pe t p 2 / (p : ℝ) ^ 2 ≤
      (t : ℝ) * Real.exp ((t : ℝ) / ((y : ℝ) - 1)) / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hy1 : (0 : ℝ) < (y : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
    linarith
  have hyp : (y : ℝ) - 1 ≤ (p : ℝ) - 1 := by
    have : (y : ℝ) < (p : ℝ) := by exact_mod_cast hpy
    linarith
  simp only [H_pe, show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega,
    show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
  have h1 : (((p : ℝ) + 1) / (p : ℝ)) ^ t ≤ ((p : ℝ) / ((p : ℝ) - 1)) ^ t := by
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_div_iff₀ hp0 hp1]; nlinarith
  have hcomb : ((((p : ℝ) + 1) / (p : ℝ)) ^ t - 1) / (p : ℝ) +
      (((p : ℝ) / ((p : ℝ) - 1)) ^ t - (((p : ℝ) + 1) / (p : ℝ)) ^ t) / (p : ℝ) ^ 2 ≤
      (((p : ℝ) / ((p : ℝ) - 1)) ^ t - 1) / (p : ℝ) := by
    have hcoeff : 0 ≤ 1 / (p : ℝ) - 1 / (p : ℝ) ^ 2 := by
      rw [sub_nonneg, div_le_div_iff₀ (by positivity) hp0]; nlinarith
    have hid : ((((p : ℝ) + 1) / (p : ℝ)) ^ t - 1) / (p : ℝ) +
        (((p : ℝ) / ((p : ℝ) - 1)) ^ t - (((p : ℝ) + 1) / (p : ℝ)) ^ t) / (p : ℝ) ^ 2 =
        (1 / (p : ℝ) - 1 / (p : ℝ) ^ 2) * ((((p : ℝ) + 1) / (p : ℝ)) ^ t - 1) +
        (1 / (p : ℝ) ^ 2) * (((p : ℝ) / ((p : ℝ) - 1)) ^ t - 1) := by ring
    rw [hid]
    have hle := mul_le_mul_of_nonneg_left (sub_le_sub_right h1 1) hcoeff
    have hring : (1 / (p : ℝ) - 1 / (p : ℝ) ^ 2) * (((p : ℝ) / ((p : ℝ) - 1)) ^ t - 1) +
        (1 / (p : ℝ) ^ 2) * (((p : ℝ) / ((p : ℝ) - 1)) ^ t - 1) =
        (((p : ℝ) / ((p : ℝ) - 1)) ^ t - 1) / (p : ℝ) := by ring
    linarith
  have hpow_le : ((p : ℝ) / ((p : ℝ) - 1)) ^ t ≤ Real.exp ((t : ℝ) / ((p : ℝ) - 1)) := by
    have hbase : (p : ℝ) / ((p : ℝ) - 1) = 1 + 1 / ((p : ℝ) - 1) := by field_simp [hp1.ne']; ring
    rw [hbase]
    calc (1 + 1 / ((p : ℝ) - 1)) ^ t
        ≤ (Real.exp (1 / ((p : ℝ) - 1))) ^ t :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / ((p : ℝ) - 1))]) t
      _ = Real.exp ((t : ℝ) * (1 / ((p : ℝ) - 1))) := (Real.exp_nat_mul _ t).symm
      _ = Real.exp ((t : ℝ) / ((p : ℝ) - 1)) := by rw [mul_one_div]
  have hexp_bound : ((p : ℝ) / ((p : ℝ) - 1)) ^ t - 1 ≤
      (t : ℝ) / ((p : ℝ) - 1) * Real.exp ((t : ℝ) / ((y : ℝ) - 1)) := by
    have hmono : Real.exp ((t : ℝ) / ((p : ℝ) - 1)) ≤ Real.exp ((t : ℝ) / ((y : ℝ) - 1)) :=
      Real.exp_le_exp.2 (div_le_div_of_nonneg_left (Nat.cast_nonneg t) hy1 hyp)
    calc ((p : ℝ) / ((p : ℝ) - 1)) ^ t - 1
        ≤ Real.exp ((t : ℝ) / ((p : ℝ) - 1)) - 1 := by linarith
      _ ≤ ((t : ℝ) / ((p : ℝ) - 1)) * Real.exp ((t : ℝ) / ((p : ℝ) - 1)) :=
          exp_sub_one_le_mul_exp (by positivity)
      _ ≤ ((t : ℝ) / ((p : ℝ) - 1)) * Real.exp ((t : ℝ) / ((y : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
  calc ((((p : ℝ) + 1) / (p : ℝ)) ^ t - 1) / (p : ℝ) +
        (((p : ℝ) / ((p : ℝ) - 1)) ^ t - (((p : ℝ) + 1) / (p : ℝ)) ^ t) / (p : ℝ) ^ 2
      ≤ (((p : ℝ) / ((p : ℝ) - 1)) ^ t - 1) / (p : ℝ) := hcomb
    _ ≤ ((t : ℝ) / ((p : ℝ) - 1) * Real.exp ((t : ℝ) / ((y : ℝ) - 1))) / (p : ℝ) :=
        div_le_div_of_nonneg_right hexp_bound hp0.le
    _ = (t : ℝ) * Real.exp ((t : ℝ) / ((y : ℝ) - 1)) / ((p : ℝ) * ((p : ℝ) - 1)) := by
        field_simp [hp0.ne', hp1.ne']

lemma sum_inv_mul_sub_one_le (y D : ℕ) (hy : 1 ≤ y) :
    ∑ n ∈ Finset.Ioc y D, 1 / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 1 / (y : ℝ) := by
  by_cases hDy : D ≤ y
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    positivity
  · have htel : ∀ k, ∑ n ∈ Finset.Ioc y (y + k), 1 / ((n : ℝ) * ((n : ℝ) - 1)) =
        1 / (y : ℝ) - 1 / ((y + k : ℕ) : ℝ) := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        have hsp : Finset.Ioc y (y + (k + 1)) = insert (y + k + 1) (Finset.Ioc y (y + k)) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        have hnot : y + k + 1 ∉ Finset.Ioc y (y + k) := by simp
        rw [hsp, Finset.sum_insert hnot, ihk]
        have h1 : (0 : ℝ) < ((y + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < y + k)
        have h2 : (0 : ℝ) < ((y + k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < y + k + 1)
        push_cast at h1 h2 ⊢
        field_simp [h1.ne', h2.ne']
        ring
    have hDeq : D = y + (D - y) := by omega
    rw [hDeq, htel (D - y)]
    have : (0 : ℝ) ≤ 1 / ((y + (D - y) : ℕ) : ℝ) := by positivity
    linarith

lemma sum_prime_inv_prod_le (y D : ℕ) (hy : 1 ≤ y) :
    ∑ p ∈ primesIn y D, 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 / (y : ℝ) := by
  calc ∑ p ∈ primesIn y D, 1 / ((p : ℝ) * ((p : ℝ) - 1))
      ≤ ∑ n ∈ Finset.Ioc y D, 1 / ((n : ℝ) * ((n : ℝ) - 1)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun n hn _ => by
          have h1 : (2 : ℝ) ≤ (n : ℝ) := by
            have := (Finset.mem_Ioc.1 hn).1; exact_mod_cast (by omega : 2 ≤ n)
          have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
          positivity)
    _ ≤ 1 / (y : ℝ) := sum_inv_mul_sub_one_le y D hy

lemma sum_prime_inv_prod_199_le (D : ℕ) :
    ∑ p ∈ primesIn 199 D, 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 / 594 := by
  set A : Finset ℕ := (Finset.Icc 34 D).image (fun m => 6 * m - 1)
  set B : Finset ℕ := (Finset.Icc 34 D).image (fun m => 6 * m + 1)
  have hsub : primesIn 199 D ⊆ A ∪ B := by
    intro p hp
    simp only [primesIn, Finset.mem_filter, Finset.mem_Ioc] at hp
    rcases hp with ⟨⟨hp199, hpD⟩, hp_prime⟩
    have hnot2 : ¬(2 ∣ p) := fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_prime).1 hd; omega
    have hnot3 : ¬(3 ∣ p) := fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp_prime).1 hd; omega
    have hmod : p % 6 = 1 ∨ p % 6 = 5 := by omega
    rw [Finset.mem_union]
    rcases hmod with h1 | h5
    · right
      exact Finset.mem_image.2 ⟨p / 6, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
    · left
      exact Finset.mem_image.2 ⟨p / 6 + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
  have hpos : ∀ n : ℕ, n ∈ A ∪ B → 0 ≤ 1 / ((n : ℝ) * ((n : ℝ) - 1)) := by
    intro n hn
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by
      rcases Finset.mem_union.1 hn with h | h
      · rcases Finset.mem_image.1 h with ⟨m, hm, rfl⟩
        have := (Finset.mem_Icc.1 hm).1; exact_mod_cast (by omega : 2 ≤ 6 * m - 1)
      · rcases Finset.mem_image.1 h with ⟨m, hm, rfl⟩
        have := (Finset.mem_Icc.1 hm).1; exact_mod_cast (by omega : 2 ≤ 6 * m + 1)
    have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    positivity
  have hinj1 : Set.InjOn (fun m : ℕ => 6 * m - 1) ↑(Finset.Icc 34 D) := by
    intro a ha b hb h; dsimp only at h; simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; omega
  have hinj2 : Set.InjOn (fun m : ℕ => 6 * m + 1) ↑(Finset.Icc 34 D) := by
    intro a _ b _ h; dsimp only at h; omega
  have hterm : ∀ m ∈ Finset.Icc 34 D,
      1 / (((6 * m - 1 : ℕ) : ℝ) * (((6 * m - 1 : ℕ) : ℝ) - 1)) +
      1 / (((6 * m + 1 : ℕ) : ℝ) * (((6 * m + 1 : ℕ) : ℝ) - 1)) ≤
      (1 / 18 : ℝ) * (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) := by
    intro m hm
    have hm34 : 34 ≤ m := (Finset.mem_Icc.1 hm).1
    have hmr : (34 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm34
    have hcast1 : ((6 * m - 1 : ℕ) : ℝ) = 6 * (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hcast2 : ((6 * m + 1 : ℕ) : ℝ) = 6 * (m : ℝ) + 1 := by push_cast; ring
    rw [hcast1, hcast2]
    have h1 : 1 / ((6 * (m : ℝ) - 1) * (6 * (m : ℝ) - 1 - 1)) ≤
        1 / ((6 * (m : ℝ) - 6) * (6 * (m : ℝ))) :=
      div_le_div_of_nonneg_left zero_le_one (by nlinarith) (by nlinarith)
    have h2 : 1 / ((6 * (m : ℝ) + 1) * (6 * (m : ℝ) + 1 - 1)) ≤
        1 / ((6 * (m : ℝ) - 6) * (6 * (m : ℝ))) :=
      div_le_div_of_nonneg_left zero_le_one (by nlinarith) (by nlinarith)
    have hid : 1 / ((6 * (m : ℝ) - 6) * (6 * (m : ℝ))) +
        1 / ((6 * (m : ℝ) - 6) * (6 * (m : ℝ))) =
        (1 / 18 : ℝ) * (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) := by
      have hm0 : (m : ℝ) ≠ 0 := by linarith
      have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hm0, hm1]; ring
    linarith
  have hunion_le : ∑ n ∈ A ∪ B, 1 / ((n : ℝ) * ((n : ℝ) - 1)) ≤
      ∑ n ∈ A, 1 / ((n : ℝ) * ((n : ℝ) - 1)) + ∑ n ∈ B, 1 / ((n : ℝ) * ((n : ℝ) - 1)) := by
    have h1 := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun n : ℕ => 1 / ((n : ℝ) * ((n : ℝ) - 1)))
    have h2 : 0 ≤ ∑ n ∈ A ∩ B, 1 / ((n : ℝ) * ((n : ℝ) - 1)) :=
      Finset.sum_nonneg (fun n hn => hpos n (Finset.mem_union_left _ (Finset.mem_inter.1 hn).1))
    linarith
  calc ∑ p ∈ primesIn 199 D, 1 / ((p : ℝ) * ((p : ℝ) - 1))
      ≤ ∑ n ∈ A ∪ B, 1 / ((n : ℝ) * ((n : ℝ) - 1)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n hn _ => hpos n hn)
    _ ≤ ∑ n ∈ A, 1 / ((n : ℝ) * ((n : ℝ) - 1)) + ∑ n ∈ B, 1 / ((n : ℝ) * ((n : ℝ) - 1)) :=
        hunion_le
    _ = ∑ m ∈ Finset.Icc 34 D,
          (1 / (((6 * m - 1 : ℕ) : ℝ) * (((6 * m - 1 : ℕ) : ℝ) - 1)) +
           1 / (((6 * m + 1 : ℕ) : ℝ) * (((6 * m + 1 : ℕ) : ℝ) - 1))) := by
        rw [Finset.sum_image hinj1, Finset.sum_image hinj2, Finset.sum_add_distrib]
    _ ≤ ∑ m ∈ Finset.Icc 34 D, (1 / 18 : ℝ) * (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (1 / 18 : ℝ) * ∑ m ∈ Finset.Icc 34 D, (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / 18 : ℝ) * (1 / 33) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        have hIcc : Finset.Icc 34 D = Finset.Ioc 33 D := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
        rw [hIcc]
        have hconv : ∑ m ∈ Finset.Ioc 33 D, (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) =
            ∑ m ∈ Finset.Ioc 33 D, 1 / ((m : ℝ) * ((m : ℝ) - 1)) := by
          refine Finset.sum_congr rfl fun m hm => ?_
          have hm1 : (33 : ℝ) < (m : ℝ) := by exact_mod_cast (Finset.mem_Ioc.1 hm).1
          have hm0 : (m : ℝ) ≠ 0 := by linarith
          have hms : (m : ℝ) - 1 ≠ 0 := by linarith
          field_simp [hm0, hms]; ring
        rw [hconv]
        simpa using sum_inv_mul_sub_one_le 33 D (by omega)
    _ = 1 / 594 := by norm_num

lemma prod_H_bound_general (y D : ℕ) (hy : 2 ≤ y) :
    ∑ d ∈ (Finset.Icc 1 D).filter (fun d => isRough y d), H 1 d / (d : ℝ) ≤
      Real.exp (1 / (y : ℝ)) := by
  calc ∑ d ∈ (Finset.Icc 1 D).filter (fun d => isRough y d), H 1 d / (d : ℝ)
      ≤ ∏ p ∈ primesIn y D, (1 + H_pe 1 p 1 / (p : ℝ) + H_pe 1 p 2 / (p : ℝ) ^ 2) :=
        sum_H_div_le_prod 1 y D
    _ ≤ ∏ p ∈ primesIn y D, Real.exp (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
        refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
        · have hp_p := (Finset.mem_filter.1 hp).2
          have := H_pe_nonneg 1 hp_p 1
          have := H_pe_nonneg 1 hp_p 2
          positivity
        · have hp_p := (Finset.mem_filter.1 hp).2
          calc 1 + H_pe 1 p 1 / (p : ℝ) + H_pe 1 p 2 / (p : ℝ) ^ 2
              ≤ 1 + 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by linarith [H_pe_factor_le_one hp_p]
            _ ≤ Real.exp (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
                linarith [Real.add_one_le_exp (1 / ((p : ℝ) * ((p : ℝ) - 1)))]
    _ = Real.exp (∑ p ∈ primesIn y D, 1 / ((p : ℝ) * ((p : ℝ) - 1))) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (1 / (y : ℝ)) := Real.exp_le_exp.2 (sum_prime_inv_prod_le y D (by omega))

lemma exp_le_inv_one_sub {u : ℝ} (hu : u < 1) : Real.exp u ≤ 1 / (1 - u) := by
  have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  rw [Real.exp_neg] at h1
  have hpos : 0 < 1 - u := by linarith
  have hexp : 0 < Real.exp u := Real.exp_pos u
  rw [le_div_iff₀ hpos]
  have := mul_le_mul_of_nonneg_left h1 hexp.le
  rw [mul_inv_cancel₀ hexp.ne'] at this
  linarith

lemma prod_H_bound_199_one (D : ℕ) :
    ∑ d ∈ (Finset.Icc 1 D).filter (fun d => isRough 199 d), H 1 d / (d : ℝ) ≤ 594 / 593 := by
  calc ∑ d ∈ (Finset.Icc 1 D).filter (fun d => isRough 199 d), H 1 d / (d : ℝ)
      ≤ ∏ p ∈ primesIn 199 D, (1 + H_pe 1 p 1 / (p : ℝ) + H_pe 1 p 2 / (p : ℝ) ^ 2) :=
        sum_H_div_le_prod 1 199 D
    _ ≤ ∏ p ∈ primesIn 199 D, Real.exp (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
        refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
        · have hp_p := (Finset.mem_filter.1 hp).2
          have := H_pe_nonneg 1 hp_p 1
          have := H_pe_nonneg 1 hp_p 2
          positivity
        · have hp_p := (Finset.mem_filter.1 hp).2
          calc 1 + H_pe 1 p 1 / (p : ℝ) + H_pe 1 p 2 / (p : ℝ) ^ 2
              ≤ 1 + 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by linarith [H_pe_factor_le_one hp_p]
            _ ≤ Real.exp (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
                linarith [Real.add_one_le_exp (1 / ((p : ℝ) * ((p : ℝ) - 1)))]
    _ = Real.exp (∑ p ∈ primesIn 199 D, 1 / ((p : ℝ) * ((p : ℝ) - 1))) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (1 / 594) := Real.exp_le_exp.2 (sum_prime_inv_prod_199_le D)
    _ ≤ 1 / (1 - 1 / 594) := exp_le_inv_one_sub (by norm_num)
    _ = 594 / 593 := by norm_num

lemma prod_H_bound_199 (t D : ℕ) (ht : 4 * t < 594) :
    ∑ d ∈ (Finset.Icc 1 D).filter (fun d => isRough 199 d), H t d / (d : ℝ) ≤
      (594 - 3 * (t : ℝ)) / (594 - 4 * (t : ℝ)) := by
  have ht198 : (t : ℝ) < 198 := by exact_mod_cast (by omega : t < 198)
  have hexp_t : Real.exp ((t : ℝ) / ((199 : ℕ) - 1 : ℝ)) ≤ 198 / (198 - (t : ℝ)) := by
    have h1 : (t : ℝ) / ((199 : ℕ) - 1 : ℝ) = (t : ℝ) / 198 := by norm_num
    rw [h1]
    calc Real.exp ((t : ℝ) / 198)
        ≤ 1 / (1 - (t : ℝ) / 198) := exp_le_inv_one_sub (by linarith)
      _ = 198 / (198 - (t : ℝ)) := by field_simp [(by linarith : 198 - (t : ℝ) ≠ 0)]
  have hc_lt : (t : ℝ) / (3 * (198 - (t : ℝ))) < 1 := by
    rw [div_lt_one (by linarith)]
    have : (4 * t : ℝ) < 594 := by exact_mod_cast ht
    linarith
  calc ∑ d ∈ (Finset.Icc 1 D).filter (fun d => isRough 199 d), H t d / (d : ℝ)
      ≤ ∏ p ∈ primesIn 199 D, (1 + H_pe t p 1 / (p : ℝ) + H_pe t p 2 / (p : ℝ) ^ 2) :=
        sum_H_div_le_prod t 199 D
    _ ≤ ∏ p ∈ primesIn 199 D,
          Real.exp ((t : ℝ) * Real.exp ((t : ℝ) / ((199 : ℕ) - 1 : ℝ)) / ((p : ℝ) * ((p : ℝ) - 1))) := by
        refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
        · have hp_p := (Finset.mem_filter.1 hp).2
          have := H_pe_nonneg t hp_p 1
          have := H_pe_nonneg t hp_p 2
          positivity
        · have hp_mem := Finset.mem_filter.1 hp
          have h1 := H_pe_factor_le t (by omega : 2 ≤ 199) hp_mem.2 (Finset.mem_Ioc.1 hp_mem.1).1
          calc 1 + H_pe t p 1 / (p : ℝ) + H_pe t p 2 / (p : ℝ) ^ 2
              ≤ 1 + (t : ℝ) * Real.exp ((t : ℝ) / ((199 : ℕ) - 1 : ℝ)) / ((p : ℝ) * ((p : ℝ) - 1)) := by
                linarith
            _ ≤ Real.exp ((t : ℝ) * Real.exp ((t : ℝ) / ((199 : ℕ) - 1 : ℝ)) / ((p : ℝ) * ((p : ℝ) - 1))) := by
                linarith [Real.add_one_le_exp
                  ((t : ℝ) * Real.exp ((t : ℝ) / ((199 : ℕ) - 1 : ℝ)) / ((p : ℝ) * ((p : ℝ) - 1)))]
    _ = Real.exp (∑ p ∈ primesIn 199 D,
          (t : ℝ) * Real.exp ((t : ℝ) / ((199 : ℕ) - 1 : ℝ)) / ((p : ℝ) * ((p : ℝ) - 1))) :=
        (Real.exp_sum _ _).symm
    _ = Real.exp ((t : ℝ) * Real.exp ((t : ℝ) / ((199 : ℕ) - 1 : ℝ)) *
          ∑ p ∈ primesIn 199 D, 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
        apply congrArg Real.exp
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
    _ ≤ Real.exp ((t : ℝ) * (198 / (198 - (t : ℝ))) * (1 / 594)) := by
        apply Real.exp_le_exp.2
        have hsum_nn : 0 ≤ ∑ p ∈ primesIn 199 D, 1 / ((p : ℝ) * ((p : ℝ) - 1)) :=
          Finset.sum_nonneg (fun p hp => by
            have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.1 hp).2.two_le
            have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
            positivity)
        have h1 : (t : ℝ) * Real.exp ((t : ℝ) / ((199 : ℕ) - 1 : ℝ)) ≤
            (t : ℝ) * (198 / (198 - (t : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_t (Nat.cast_nonneg t)
        have hfac_nn : 0 ≤ (t : ℝ) * (198 / (198 - (t : ℝ))) :=
          mul_nonneg (Nat.cast_nonneg t) (div_nonneg (by norm_num) (by linarith))
        calc (t : ℝ) * Real.exp ((t : ℝ) / ((199 : ℕ) - 1 : ℝ)) *
              ∑ p ∈ primesIn 199 D, 1 / ((p : ℝ) * ((p : ℝ) - 1))
            ≤ (t : ℝ) * (198 / (198 - (t : ℝ))) *
              ∑ p ∈ primesIn 199 D, 1 / ((p : ℝ) * ((p : ℝ) - 1)) :=
              mul_le_mul_of_nonneg_right h1 hsum_nn
          _ ≤ (t : ℝ) * (198 / (198 - (t : ℝ))) * (1 / 594) :=
              mul_le_mul_of_nonneg_left (sum_prime_inv_prod_199_le D) hfac_nn
    _ = Real.exp ((t : ℝ) / (3 * (198 - (t : ℝ)))) := by
        congr 1; field_simp [(by linarith : 198 - (t : ℝ) ≠ 0)]; ring
    _ ≤ 1 / (1 - (t : ℝ) / (3 * (198 - (t : ℝ)))) := exp_le_inv_one_sub hc_lt
    _ = (594 - 3 * (t : ℝ)) / (594 - 4 * (t : ℝ)) := by
        have hne1 : 198 - (t : ℝ) ≠ 0 := by linarith
        have hne2 : 594 - 4 * (t : ℝ) ≠ 0 := by
          have : (4 * t : ℝ) < 594 := by exact_mod_cast ht
          linarith
        field_simp [hne1, hne2]; ring

/-- Global Markov bound on `g(roughPart y k) > 1 + δ` for ALL `y ≥ 2`, `N ≥ 1`. -/
lemma global_markov_rough {y N : ℕ} (hy : 2 ≤ y) (hN : 1 ≤ N) {δ : ℝ} (hδ : 0 < δ) :
    (((Finset.Ico 1 N).filter (fun k => 1 + δ < g (roughPart y k))).card : ℝ) / (N : ℝ) ≤
      1 / (δ * ((y : ℝ) - 1)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hy1 : (0 : ℝ) < (y : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
    linarith
  have hsum_le : ∑ k ∈ Finset.Ico 1 N, (g (roughPart y k) - 1) ≤
      (N : ℝ) * (Real.exp (1 / (y : ℝ)) - 1) := by
    have hstep1 : ∑ k ∈ Finset.Ico 1 N, (g (roughPart y k) - 1) ≤
        ∑ k ∈ Finset.Ico 1 N, ∑ d ∈ (roughPart y k).divisors.erase 1, H 1 d := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk_pos : 0 < k := (Finset.mem_Ico.1 hk).1
      have hr_pos : 0 < roughPart y k := (isRough_roughPart (y := y) hk_pos).1
      have h1_mem : 1 ∈ (roughPart y k).divisors := Nat.one_mem_divisors.2 hr_pos.ne'
      have hsum_eq : ∑ d ∈ (roughPart y k).divisors, H 1 d =
          ∑ d ∈ (roughPart y k).divisors.erase 1, H 1 d + 1 := by
        rw [← H_one 1]; exact (Finset.sum_erase_add _ _ h1_mem).symm
      have hg := g_le_G hr_pos
      have hG := G_pow_eq_sum_H 1 hr_pos
      rw [pow_one] at hG
      linarith
    have hstep2 : ∑ k ∈ Finset.Ico 1 N, ∑ d ∈ (roughPart y k).divisors.erase 1, H 1 d ≤
        ∑ d ∈ (Finset.Icc 2 N).filter (fun d => isRough y d),
          H 1 d * (((Finset.Ico 1 N).filter (fun k => d ∣ k)).card : ℝ) := by
      have hinner : ∀ k ∈ Finset.Ico 1 N,
          ∑ d ∈ (roughPart y k).divisors.erase 1, H 1 d ≤
          ∑ d ∈ (Finset.Icc 2 N).filter (fun d => isRough y d),
            if d ∣ k then H 1 d else 0 := by
        intro k hk
        rw [← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ => H_nonneg 1 d)
        intro d hd
        simp only [Finset.mem_erase, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc] at hd ⊢
        have hk1 := (Finset.mem_Ico.1 hk).1
        have hkN := (Finset.mem_Ico.1 hk).2
        have hr_dvd_k : roughPart y k ∣ k := ⟨smoothPart y k, by rw [mul_comm, smoothPart_mul_roughPart]⟩
        have hd_dvd_k : d ∣ k := hd.2.1.trans hr_dvd_k
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_k hk1
        have hd_le : d ≤ N := (Nat.le_of_dvd hk1 hd_dvd_k).trans hkN.le
        have hrough : isRough y d := ⟨hd_pos, fun p hp hpd =>
          (isRough_roughPart (y := y) hk1).2 p hp (hpd.trans hd.2.1)⟩
        exact ⟨⟨⟨by omega, hd_le⟩, hrough⟩, hd_dvd_k⟩
      calc ∑ k ∈ Finset.Ico 1 N, ∑ d ∈ (roughPart y k).divisors.erase 1, H 1 d
          ≤ ∑ k ∈ Finset.Ico 1 N, ∑ d ∈ (Finset.Icc 2 N).filter (fun d => isRough y d),
              if d ∣ k then H 1 d else 0 := Finset.sum_le_sum hinner
        _ = ∑ d ∈ (Finset.Icc 2 N).filter (fun d => isRough y d),
              ∑ k ∈ Finset.Ico 1 N, if d ∣ k then H 1 d else 0 := Finset.sum_comm
        _ = ∑ d ∈ (Finset.Icc 2 N).filter (fun d => isRough y d),
              H 1 d * (((Finset.Ico 1 N).filter (fun k => d ∣ k)).card : ℝ) := by
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero, mul_comm]
    have hstep3 : ∑ d ∈ (Finset.Icc 2 N).filter (fun d => isRough y d),
          H 1 d * (((Finset.Ico 1 N).filter (fun k => d ∣ k)).card : ℝ) ≤
        (N : ℝ) * ∑ d ∈ (Finset.Icc 2 N).filter (fun d => isRough y d), H 1 d / (d : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd => ?_
      have hd_pos : 0 < d := (Finset.mem_filter.1 hd).2.1
      have hd_posR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd_pos
      have hcard_dvd : ((Finset.Ico 1 N).filter (fun k => d ∣ k)).card ≤ N / d := by
        calc ((Finset.Ico 1 N).filter (fun k => d ∣ k)).card
            ≤ ((Finset.Icc 1 (N / d)).image (fun m => d * m)).card := by
              refine Finset.card_le_card fun k hk => ?_
              simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_Icc] at hk ⊢
              rcases hk.2 with ⟨m, rfl⟩
              have hm1 : 1 ≤ m := by
                by_contra h0; have : m = 0 := by omega
                rw [this, mul_zero] at hk; omega
              have hmle : m ≤ N / d := (Nat.le_div_iff_mul_le hd_pos).2 (by linarith)
              exact ⟨m, ⟨hm1, hmle⟩, rfl⟩
          _ ≤ (Finset.Icc 1 (N / d)).card := Finset.card_image_le
          _ = N / d := by rw [Nat.card_Icc, Nat.add_sub_cancel]
      have hleR : (((Finset.Ico 1 N).filter (fun k => d ∣ k)).card : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
        calc (((Finset.Ico 1 N).filter (fun k => d ∣ k)).card : ℝ)
            ≤ ((N / d : ℕ) : ℝ) := by exact_mod_cast hcard_dvd
          _ ≤ (N : ℝ) / (d : ℝ) := by
              rw [le_div_iff₀ hd_posR]
              exact_mod_cast Nat.div_mul_le_self N d
      have := mul_le_mul_of_nonneg_left hleR (H_nonneg 1 d)
      linarith [show H 1 d * ((N : ℝ) / (d : ℝ)) = (N : ℝ) * (H 1 d / (d : ℝ)) by ring]
    have hstep4 : ∑ d ∈ (Finset.Icc 2 N).filter (fun d => isRough y d), H 1 d / (d : ℝ) ≤
        Real.exp (1 / (y : ℝ)) - 1 := by
      have hsplit : (Finset.Icc 1 N).filter (fun d => isRough y d) =
          insert 1 ((Finset.Icc 2 N).filter (fun d => isRough y d)) := by
        ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
        constructor
        · rintro ⟨⟨h1, h2⟩, hr⟩
          by_cases hd1 : d = 1
          · left; exact hd1
          · right; exact ⟨⟨by omega, h2⟩, hr⟩
        · rintro (rfl | ⟨⟨h2, hN'⟩, hr⟩)
          · exact ⟨⟨le_refl 1, hN⟩, ⟨Nat.zero_lt_one, fun _ hp hdvd => absurd (Nat.eq_one_of_dvd_one hdvd) hp.ne_one⟩⟩
          · exact ⟨⟨by omega, hN'⟩, hr⟩
      have hnot1 : 1 ∉ (Finset.Icc 2 N).filter (fun d => isRough y d) := by simp
      have hbound := prod_H_bound_general y N hy
      rw [hsplit, Finset.sum_insert hnot1, H_one, Nat.cast_one, div_one] at hbound
      linarith
    calc ∑ k ∈ Finset.Ico 1 N, (g (roughPart y k) - 1)
        ≤ (N : ℝ) * ∑ d ∈ (Finset.Icc 2 N).filter (fun d => isRough y d), H 1 d / (d : ℝ) :=
          hstep1.trans (hstep2.trans hstep3)
      _ ≤ (N : ℝ) * (Real.exp (1 / (y : ℝ)) - 1) := mul_le_mul_of_nonneg_left hstep4 hNpos.le
  have hexp_y : Real.exp (1 / (y : ℝ)) - 1 ≤ 1 / ((y : ℝ) - 1) := by
    have hlt : 1 / (y : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < y)
    have h1 := exp_le_inv_one_sub hlt
    have hy0 : (y : ℝ) ≠ 0 := by exact_mod_cast (by omega : y ≠ 0)
    have : 1 / (1 - 1 / (y : ℝ)) - 1 = 1 / ((y : ℝ) - 1) := by field_simp [hy0, hy1.ne']; ring
    linarith
  have hmarkov : δ * (((Finset.Ico 1 N).filter (fun k => 1 + δ < g (roughPart y k))).card : ℝ) ≤
      ∑ k ∈ Finset.Ico 1 N, (g (roughPart y k) - 1) := by
    calc δ * (((Finset.Ico 1 N).filter (fun k => 1 + δ < g (roughPart y k))).card : ℝ)
        = ∑ _k ∈ (Finset.Ico 1 N).filter (fun k => 1 + δ < g (roughPart y k)), δ := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ k ∈ (Finset.Ico 1 N).filter (fun k => 1 + δ < g (roughPart y k)),
            (g (roughPart y k) - 1) :=
          Finset.sum_le_sum (fun k hk => by linarith [(Finset.mem_filter.1 hk).2])
      _ ≤ ∑ k ∈ Finset.Ico 1 N, (g (roughPart y k) - 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun k hk _ => by
            have := g_ge_one (isRough_roughPart (y := y) (Finset.mem_Ico.1 hk).1).1; linarith)
  rw [div_le_div_iff₀ hNpos (by positivity)]
  have hcomb : δ * (((Finset.Ico 1 N).filter (fun k => 1 + δ < g (roughPart y k))).card : ℝ) ≤
      (N : ℝ) * (1 / ((y : ℝ) - 1)) :=
    hmarkov.trans (hsum_le.trans (mul_le_mul_of_nonneg_left hexp_y hNpos.le))
  have := mul_le_mul_of_nonneg_right hcomb hy1.le
  have : (N : ℝ) * (1 / ((y : ℝ) - 1)) * ((y : ℝ) - 1) = (N : ℝ) := by field_simp [hy1.ne']
  nlinarith

/-- Conditional rough-part moment bound at `y = 199` for any fixed `199`-smooth `s`. -/
lemma cond_moment_rough_199 {s : ℕ} (hs : isSmooth 199 s)
    (t : ℕ) (C : ℝ) (hC : ∀ D : ℕ, ∑ d ∈ (Finset.Icc 1 D).filter (fun d => isRough 199 d), H t d / (d : ℝ) ≤ C)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in Filter.atTop,
      (∑ k ∈ (Finset.Ico 1 N).filter (fun k => smoothPart 199 k = s), g (roughPart 199 k) ^ t) / (N : ℝ) ≤
        mu 199 s * C + ε := by
  have hMpos : 0 < primorial 199 := primorial_pos 199
  have htot : ((primorial 199).totient : ℝ) / (primorial 199 : ℝ) = rhoSet (primesUpTo 199) :=
    totient_prod_primes (primesUpTo 199) (fun p hp => (mem_primesUpTo.1 hp).2)
  have hrho0 : 0 ≤ rhoSet (primesUpTo 199) :=
    rhoSet_nonneg _ (fun p hp => (mem_primesUpTo.1 hp).2)
  have hmu_eq : mu 199 s = rhoSet (primesUpTo 199) / (s : ℝ) := by
    unfold mu muSet; exact if_pos hs
  let S : ℕ → ℝ := fun D => ∑ d ∈ (Finset.Icc 1 D).filter (fun d => isRough 199 d), H t d / (d : ℝ)
  have hS_mono : Monotone S := by
    intro D1 D2 hD
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ => div_nonneg (H_nonneg t d) (Nat.cast_nonneg d))
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd ⊢
    exact ⟨⟨hd.1.1, hd.1.2.trans hD⟩, hd.2⟩
  have hS_tend : Filter.Tendsto S Filter.atTop (nhds (⨆ D, S D)) :=
    tendsto_atTop_ciSup hS_mono ⟨C, Set.forall_mem_range.2 hC⟩
  rw [Metric.tendsto_atTop] at hS_tend
  obtain ⟨D0, hD0⟩ := hS_tend (ε / 2 * (s : ℝ))
    (mul_pos (half_pos hε) (Nat.cast_pos.2 hs.1))
  have htail_D0 : ∀ D ≥ D0, S D - S D0 < ε / 2 * (s : ℝ) := by
    intro D hD
    have h1 := hD0 D0 (le_refl D0)
    rw [Real.dist_eq, abs_lt] at h1
    have h2 : S D ≤ ⨆ n, S n := le_ciSup ⟨C, Set.forall_mem_range.2 hC⟩ D
    linarith
  set E0 : ℝ := (primorial 199 : ℝ) * ∑ d ∈ (Finset.Icc 1 D0).filter (fun d => isRough 199 d), H t d
  obtain ⟨N0, hN0⟩ := exists_nat_gt (E0 / (ε / 2))
  refine Filter.eventually_atTop.2 ⟨max N0 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := (le_max_right N0 1).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set X := (N - 1) / s
  have hsum_bij :
      ∑ k ∈ (Finset.Ico 1 N).filter (fun k => smoothPart 199 k = s), g (roughPart 199 k) ^ t =
      ∑ r ∈ (Finset.Icc 1 X).filter (fun r => Nat.Coprime r (primorial 199)), g r ^ t := by
    refine Finset.sum_bij (fun k _ => k / s) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc] at hk ⊢
      obtain ⟨r, hr, hcop, hk_eq⟩ := (smoothPart_eq_iff hk.1.1 hs).1 hk.2
      rw [hk_eq, Nat.mul_div_cancel_left _ hs.1]
      refine ⟨⟨hr, (Nat.le_div_iff_mul_le hs.1).2 ?_⟩, hcop⟩
      have hcomm : r * s = s * r := mul_comm r s
      omega
    · intro k1 hk1 k2 hk2 heq
      simp only [Finset.mem_filter, Finset.mem_Ico] at hk1 hk2
      obtain ⟨r1, _, _, hk1_eq⟩ := (smoothPart_eq_iff hk1.1.1 hs).1 hk1.2
      obtain ⟨r2, _, _, hk2_eq⟩ := (smoothPart_eq_iff hk2.1.1 hs).1 hk2.2
      rw [hk1_eq, hk2_eq, Nat.mul_div_cancel_left _ hs.1, Nat.mul_div_cancel_left _ hs.1] at heq
      rw [hk1_eq, hk2_eq, heq]
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_Icc] at hr
      refine ⟨s * r, ?_, Nat.mul_div_cancel_left _ hs.1⟩
      simp only [Finset.mem_filter, Finset.mem_Ico]
      have hsr_pos : 1 ≤ s * r := Nat.mul_pos hs.1 hr.1.1
      have hsr_lt : s * r < N := by
        have := (Nat.le_div_iff_mul_le hs.1).1 hr.1.2
        have hcomm : s * r = r * s := mul_comm s r
        omega
      exact ⟨⟨hsr_pos, hsr_lt⟩, (smoothPart_eq_iff hsr_pos hs).2 ⟨r, hr.1.1, hr.2, rfl⟩⟩
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ico] at hk
      rw [roughPart, hk.2]
  rw [hsum_bij]
  set R_X := (Finset.Icc 1 X).filter (fun r => Nat.Coprime r (primorial 199))
  have hswap : ∑ r ∈ R_X, g r ^ t ≤
      ∑ d ∈ (Finset.Icc 1 (max X D0)).filter (fun d => isRough 199 d),
        H t d * (((Finset.Icc 1 (X / d)).filter (fun m => Nat.Coprime m (primorial 199))).card : ℝ) := by
    have h1 : ∑ r ∈ R_X, g r ^ t ≤
        ∑ r ∈ R_X, ∑ d ∈ (Finset.Icc 1 (max X D0)).filter (fun d => isRough 199 d),
          if d ∣ r then H t d else 0 := by
      refine Finset.sum_le_sum fun r hr => ?_
      have hr1 : 0 < r := (Finset.mem_Icc.1 (Finset.mem_filter.1 hr).1).1
      have hrX : r ≤ X := (Finset.mem_Icc.1 (Finset.mem_filter.1 hr).1).2
      have hrcop : Nat.Coprime r (primorial 199) := (Finset.mem_filter.1 hr).2
      have hrough_r : isRough 199 r := (isRough_iff_coprime_primorial hr1).2 hrcop
      calc g r ^ t ≤ G r ^ t := pow_le_pow_left₀ (g_nonneg r) (g_le_G hr1) t
        _ = ∑ d ∈ r.divisors, H t d := G_pow_eq_sum_H t hr1
        _ ≤ ∑ d ∈ ((Finset.Icc 1 (max X D0)).filter (fun d => isRough 199 d)).filter (fun d => d ∣ r), H t d := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ => H_nonneg t d)
            intro d hd
            rcases Nat.mem_divisors.1 hd with ⟨hdvd, _⟩
            have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hr1
            simp only [Finset.mem_filter, Finset.mem_Icc]
            exact ⟨⟨⟨hd_pos, (Nat.le_of_dvd hr1 hdvd).trans (hrX.trans (le_max_left X D0))⟩,
              ⟨hd_pos, fun p hp hpd => hrough_r.2 p hp (hpd.trans hdvd)⟩⟩, hdvd⟩
        _ = ∑ d ∈ (Finset.Icc 1 (max X D0)).filter (fun d => isRough 199 d),
              if d ∣ r then H t d else 0 := Finset.sum_filter _ _
    refine h1.trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun d hd => ?_
    rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (H_nonneg t d)
    have hd_rough : isRough 199 d := (Finset.mem_filter.1 hd).2
    have hd_cop : Nat.Coprime d (primorial 199) := (isRough_iff_coprime_primorial hd_rough.1).1 hd_rough
    have hcard_eq : (R_X.filter (fun r => d ∣ r)).card =
        ((Finset.Icc 1 (X / d)).filter (fun m => Nat.Coprime m (primorial 199))).card := by
      refine Finset.card_bij (fun r _ => r / d) ?_ ?_ ?_
      · intro r hr
        simp only [R_X, Finset.mem_filter, Finset.mem_Icc] at hr ⊢
        rcases hr.2 with ⟨m, rfl⟩
        rw [Nat.mul_div_cancel_left _ hd_rough.1]
        have hm1 : 1 ≤ m := by
          by_contra h0; have : m = 0 := by omega
          rw [this, mul_zero] at hr; omega
        refine ⟨⟨hm1, (Nat.le_div_iff_mul_le hd_rough.1).2 (by linarith)⟩, ?_⟩
        exact hr.1.2.coprime_mul_left
      · intro r1 hr1 r2 hr2 heq
        simp only [Finset.mem_filter] at hr1 hr2
        rw [← Nat.mul_div_cancel' hr1.2, ← Nat.mul_div_cancel' hr2.2, heq]
      · intro m hm
        simp only [R_X, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
        refine ⟨d * m, ⟨⟨⟨Nat.mul_pos hd_rough.1 hm.1.1, ?_⟩, hd_cop.mul_left hm.2⟩, dvd_mul_right d m⟩,
          Nat.mul_div_cancel_left _ hd_rough.1⟩
        have := (Nat.le_div_iff_mul_le hd_rough.1).1 hm.1.2; linarith
    rw [hcard_eq]
  have hsplit_D :
      (Finset.Icc 1 (max X D0)).filter (fun d => isRough 199 d) =
      (Finset.Icc 1 D0).filter (fun d => isRough 199 d) ∪
      (Finset.Ioc D0 (max X D0)).filter (fun d => isRough 199 d) := by
    ext d; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    have hDmax : D0 ≤ max X D0 := le_max_right X D0
    constructor
    · rintro ⟨⟨h1, h2⟩, hr⟩
      by_cases hd : d ≤ D0
      · exact Or.inl ⟨⟨h1, hd⟩, hr⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hr⟩
    · rintro (⟨⟨h1, h2⟩, hr⟩ | ⟨⟨h1, h2⟩, hr⟩)
      · exact ⟨⟨h1, h2.trans hDmax⟩, hr⟩
      · exact ⟨⟨by omega, h2⟩, hr⟩
  have hdisj_D : Disjoint ((Finset.Icc 1 D0).filter (fun d => isRough 199 d))
      ((Finset.Ioc D0 (max X D0)).filter (fun d => isRough 199 d)) := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  rw [hsplit_D, Finset.sum_union hdisj_D] at hswap
  have hpart1 :
      ∑ d ∈ (Finset.Icc 1 D0).filter (fun d => isRough 199 d),
        H t d * (((Finset.Icc 1 (X / d)).filter (fun m => Nat.Coprime m (primorial 199))).card : ℝ) ≤
      rhoSet (primesUpTo 199) * (X : ℝ) * S D0 + E0 := by
    have h1 : ∀ d ∈ (Finset.Icc 1 D0).filter (fun d => isRough 199 d),
        H t d * (((Finset.Icc 1 (X / d)).filter (fun m => Nat.Coprime m (primorial 199))).card : ℝ) ≤
        rhoSet (primesUpTo 199) * (X : ℝ) * (H t d / (d : ℝ)) + (primorial 199 : ℝ) * H t d := by
      intro d hd
      have hd_pos : 0 < d := (Finset.mem_filter.1 hd).2.1
      have hd_posR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd_pos
      have happrox := card_coprime_Icc_approx (primorial 199) (X / d) hMpos
      rw [htot, abs_le] at happrox
      have hXd : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) := by
        rw [le_div_iff₀ hd_posR]; exact_mod_cast Nat.div_mul_le_self X d
      have hcard_ub : (((Finset.Icc 1 (X / d)).filter (fun m => Nat.Coprime m (primorial 199))).card : ℝ) ≤
          rhoSet (primesUpTo 199) * ((X : ℝ) / (d : ℝ)) + (primorial 199 : ℝ) := by
        have := mul_le_mul_of_nonneg_left hXd hrho0
        linarith
      have hmul := mul_le_mul_of_nonneg_left hcard_ub (H_nonneg t d)
      linarith [show H t d * (rhoSet (primesUpTo 199) * ((X : ℝ) / (d : ℝ)) + (primorial 199 : ℝ)) =
        rhoSet (primesUpTo 199) * (X : ℝ) * (H t d / (d : ℝ)) + (primorial 199 : ℝ) * H t d by ring]
    calc ∑ d ∈ (Finset.Icc 1 D0).filter (fun d => isRough 199 d),
          H t d * (((Finset.Icc 1 (X / d)).filter (fun m => Nat.Coprime m (primorial 199))).card : ℝ)
        ≤ ∑ d ∈ (Finset.Icc 1 D0).filter (fun d => isRough 199 d),
            (rhoSet (primesUpTo 199) * (X : ℝ) * (H t d / (d : ℝ)) + (primorial 199 : ℝ) * H t d) :=
          Finset.sum_le_sum h1
      _ = rhoSet (primesUpTo 199) * (X : ℝ) * S D0 + E0 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hpart2 :
      ∑ d ∈ (Finset.Ioc D0 (max X D0)).filter (fun d => isRough 199 d),
        H t d * (((Finset.Icc 1 (X / d)).filter (fun m => Nat.Coprime m (primorial 199))).card : ℝ) ≤
      (X : ℝ) * (S (max X D0) - S D0) := by
    have hdiff_S : S (max X D0) - S D0 =
        ∑ d ∈ (Finset.Ioc D0 (max X D0)).filter (fun d => isRough 199 d), H t d / (d : ℝ) := by
      dsimp only [S]
      rw [hsplit_D, Finset.sum_union hdisj_D]; ring
    rw [hdiff_S, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd_pos : 0 < d := (Finset.mem_filter.1 hd).2.1
    have hd_posR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd_pos
    have hcard_le : (((Finset.Icc 1 (X / d)).filter (fun m => Nat.Coprime m (primorial 199))).card : ℝ) ≤
        (X : ℝ) / (d : ℝ) := by
      have h1 : ((Finset.Icc 1 (X / d)).filter (fun m => Nat.Coprime m (primorial 199))).card ≤ X / d := by
        calc _ ≤ (Finset.Icc 1 (X / d)).card := Finset.card_filter_le _ _
          _ = X / d := by rw [Nat.card_Icc, Nat.add_sub_cancel]
      calc (((Finset.Icc 1 (X / d)).filter (fun m => Nat.Coprime m (primorial 199))).card : ℝ)
          ≤ ((X / d : ℕ) : ℝ) := by exact_mod_cast h1
        _ ≤ (X : ℝ) / (d : ℝ) := by
            rw [le_div_iff₀ hd_posR]; exact_mod_cast Nat.div_mul_le_self X d
    have := mul_le_mul_of_nonneg_left hcard_le (H_nonneg t d)
    linarith [show H t d * ((X : ℝ) / (d : ℝ)) = (X : ℝ) * (H t d / (d : ℝ)) by ring]
  have hX_le : (X : ℝ) ≤ (N : ℝ) / (s : ℝ) := by
    have hspos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.2 hs.1
    rw [le_div_iff₀ hspos]
    exact_mod_cast (Nat.div_mul_le_self (N - 1) s).trans (Nat.sub_le N 1)
  have hS_D0_le : S D0 ≤ C := hC D0
  have hS_D0_nn : 0 ≤ S D0 :=
    Finset.sum_nonneg (fun d _ => div_nonneg (H_nonneg t d) (Nat.cast_nonneg d))
  have hE0_N : E0 / (N : ℝ) ≤ ε / 2 := by
    rw [div_le_iff₀ hNpos]
    have hN0' : E0 / (ε / 2) < (N : ℝ) :=
      lt_of_lt_of_le hN0 (by exact_mod_cast (le_max_left N0 1).trans hN)
    have := (div_lt_iff₀ (by linarith : 0 < ε / 2)).1 hN0'
    linarith
  have htail_val : S (max X D0) - S D0 ≤ ε / 2 * (s : ℝ) :=
    (htail_D0 (max X D0) (le_max_right X D0)).le
  have htail_N : (X : ℝ) * (S (max X D0) - S D0) / (N : ℝ) ≤ ε / 2 := by
    have h1 : (X : ℝ) * (S (max X D0) - S D0) ≤ ((N : ℝ) / (s : ℝ)) * (ε / 2 * (s : ℝ)) := by
      have hnn : 0 ≤ S (max X D0) - S D0 := sub_nonneg.2 (hS_mono (le_max_right X D0))
      calc (X : ℝ) * (S (max X D0) - S D0)
          ≤ ((N : ℝ) / (s : ℝ)) * (S (max X D0) - S D0) := mul_le_mul_of_nonneg_right hX_le hnn
        _ ≤ ((N : ℝ) / (s : ℝ)) * (ε / 2 * (s : ℝ)) :=
            mul_le_mul_of_nonneg_left htail_val (div_nonneg hNpos.le (Nat.cast_nonneg s))
    have hsne : (s : ℝ) ≠ 0 := by exact_mod_cast hs.1.ne'
    have hsimp : ((N : ℝ) / (s : ℝ)) * (ε / 2 * (s : ℝ)) = (N : ℝ) * (ε / 2) := by field_simp [hsne]
    rw [div_le_iff₀ hNpos]
    linarith
  have hmain_N : rhoSet (primesUpTo 199) * (X : ℝ) * S D0 / (N : ℝ) ≤ mu 199 s * C := by
    rw [hmu_eq, div_le_iff₀ hNpos]
    have h1 : rhoSet (primesUpTo 199) * (X : ℝ) * S D0 ≤
        rhoSet (primesUpTo 199) * ((N : ℝ) / (s : ℝ)) * C := by
      calc rhoSet (primesUpTo 199) * (X : ℝ) * S D0
          ≤ rhoSet (primesUpTo 199) * ((N : ℝ) / (s : ℝ)) * S D0 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX_le hrho0) hS_D0_nn
        _ ≤ rhoSet (primesUpTo 199) * ((N : ℝ) / (s : ℝ)) * C :=
            mul_le_mul_of_nonneg_left hS_D0_le (mul_nonneg hrho0 (div_nonneg hNpos.le (Nat.cast_nonneg s)))
    linarith [show rhoSet (primesUpTo 199) * ((N : ℝ) / (s : ℝ)) * C =
      rhoSet (primesUpTo 199) / (s : ℝ) * C * (N : ℝ) by ring]
  have htot_sum := hswap.trans (add_le_add hpart1 hpart2)
  have hdiv_all := div_le_div_of_nonneg_right htot_sum hNpos.le
  rw [add_div, add_div] at hdiv_all
  linarith

/-- Conditional rough-part Markov (`t = 1`, subtracting `1`) at `y = 199`. -/
lemma cond_markov_rough_199 {s : ℕ} (hs : isSmooth 199 s) {α : ℝ} (hα : 1 < α)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in Filter.atTop,
      (((Finset.Ico 1 N).filter (fun k => smoothPart 199 k = s ∧ α < g (roughPart 199 k))).card : ℝ) / (N : ℝ) ≤
        mu 199 s * (1 / (593 * (α - 1))) + ε := by
  have hα1 : 0 < α - 1 := by linarith
  have hmom := cond_moment_rough_199 hs 1 (594 / 593) prod_H_bound_199_one (ε := ε * (α - 1) / 2) (by positivity)
  have hden := tendsto_density_smooth_eq 199 s hs
  have hev_den := (Metric.tendsto_atTop.1 hden) (ε * (α - 1) / 2) (by positivity)
  filter_upwards [hmom, Filter.eventually_ge_atTop (max hev_den.choose 1)] with N hN_mom hN_den
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ 1).trans hN_den))
  have hdist := hev_den.choose_spec N ((le_max_left _ 1).trans hN_den)
  rw [Real.dist_eq, abs_lt] at hdist
  have hmarkov : (α - 1) *
      (((Finset.Ico 1 N).filter (fun k => smoothPart 199 k = s ∧ α < g (roughPart 199 k))).card : ℝ) ≤
      ∑ k ∈ (Finset.Ico 1 N).filter (fun k => smoothPart 199 k = s), (g (roughPart 199 k) - 1) := by
    calc (α - 1) * (((Finset.Ico 1 N).filter (fun k => smoothPart 199 k = s ∧ α < g (roughPart 199 k))).card : ℝ)
        = ∑ _k ∈ (Finset.Ico 1 N).filter (fun k => smoothPart 199 k = s ∧ α < g (roughPart 199 k)), (α - 1) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ k ∈ (Finset.Ico 1 N).filter (fun k => smoothPart 199 k = s ∧ α < g (roughPart 199 k)),
            (g (roughPart 199 k) - 1) :=
          Finset.sum_le_sum (fun k hk => by linarith [(Finset.mem_filter.1 hk).2.2])
      _ ≤ ∑ k ∈ (Finset.Ico 1 N).filter (fun k => smoothPart 199 k = s), (g (roughPart 199 k) - 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => by
            simp only [Finset.mem_filter] at hk ⊢; exact ⟨hk.1, hk.2.1⟩)
            (fun k hk _ => by
              have := g_ge_one (isRough_roughPart (y := 199) (Finset.mem_Ico.1 (Finset.mem_filter.1 hk).1).1).1
              linarith)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hmarkov
  have hdiv := div_le_div_of_nonneg_right hmarkov hNpos.le
  rw [mul_div_assoc, sub_div] at hdiv
  simp only [pow_one] at hN_mom
  have hcomb : (α - 1) *
      ((((Finset.Ico 1 N).filter (fun k => smoothPart 199 k = s ∧ α < g (roughPart 199 k))).card : ℝ) / (N : ℝ)) ≤
      mu 199 s * (1 / 593) + ε * (α - 1) := by
    linarith
  have hfin := div_le_div_of_nonneg_right hcomb hα1.le
  rw [mul_div_cancel_left₀ _ hα1.ne', add_div, mul_div_cancel_right₀ _ hα1.ne'] at hfin
  have heq : mu 199 s * (1 / 593) / (α - 1) = mu 199 s * (1 / (593 * (α - 1))) := by
    field_simp [hα1.ne']
  linarith

/-- Conditional rough-part Chernoff bound for integer exponent `t` (`4*t < 594`) at `y = 199`. -/
lemma cond_chernoff_rough_199 {s : ℕ} (hs : isSmooth 199 s)
    (t : ℕ) (ht : 4 * t < 594) {α : ℝ} (hα : 1 < α) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in Filter.atTop,
      (((Finset.Ico 1 N).filter (fun k => smoothPart 199 k = s ∧ α < g (roughPart 199 k))).card : ℝ) / (N : ℝ) ≤
        mu 199 s * (((594 - 3 * (t : ℝ)) / (594 - 4 * (t : ℝ))) / α ^ t) + ε := by
  have hαpos : 0 < α ^ t := pow_pos (by linarith) t
  have hmom := cond_moment_rough_199 hs t ((594 - 3 * (t : ℝ)) / (594 - 4 * (t : ℝ)))
    (prod_H_bound_199 t · ht) (ε := ε * α ^ t) (by positivity)
  filter_upwards [hmom, Filter.eventually_ge_atTop 1] with N hN_mom hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hmarkov : α ^ t *
      (((Finset.Ico 1 N).filter (fun k => smoothPart 199 k = s ∧ α < g (roughPart 199 k))).card : ℝ) ≤
      ∑ k ∈ (Finset.Ico 1 N).filter (fun k => smoothPart 199 k = s), g (roughPart 199 k) ^ t := by
    calc α ^ t * (((Finset.Ico 1 N).filter (fun k => smoothPart 199 k = s ∧ α < g (roughPart 199 k))).card : ℝ)
        = ∑ _k ∈ (Finset.Ico 1 N).filter (fun k => smoothPart 199 k = s ∧ α < g (roughPart 199 k)), α ^ t := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ k ∈ (Finset.Ico 1 N).filter (fun k => smoothPart 199 k = s ∧ α < g (roughPart 199 k)),
            g (roughPart 199 k) ^ t :=
          Finset.sum_le_sum (fun k hk =>
            pow_le_pow_left₀ (by linarith) (Finset.mem_filter.1 hk).2.2.le t)
      _ ≤ ∑ k ∈ (Finset.Ico 1 N).filter (fun k => smoothPart 199 k = s), g (roughPart 199 k) ^ t :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => by
            simp only [Finset.mem_filter] at hk ⊢; exact ⟨hk.1, hk.2.1⟩)
            (fun k _ _ => pow_nonneg (g_nonneg _) t)
  have hdiv := div_le_div_of_nonneg_right hmarkov hNpos.le
  rw [mul_div_assoc] at hdiv
  have hcomb := hdiv.trans hN_mom
  have hfin := div_le_div_of_nonneg_right hcomb hαpos.le
  rw [mul_div_cancel_left₀ _ hαpos.ne', add_div, mul_div_cancel_right₀ _ hαpos.ne', mul_div_assoc] at hfin
  exact hfin

/-! ### Section 4: Anti-concentration (prime blocks, LYM/Sperner, Chebyshev) and convergence -/

/-- Prime reciprocals above any threshold `M` are not summable. -/
lemma not_summable_primes_gt (M : ℕ) :
    ¬Summable (fun n : ℕ => if n.Prime ∧ M < n then (1 : ℝ) / (n : ℝ) else 0) := by
  intro hsum
  have hfin : Summable (fun n : ℕ => if n.Prime ∧ n ≤ M then (1 : ℝ) / (n : ℝ) else 0) := by
    refine summable_of_ne_finset_zero (s := Finset.range (M + 1)) ?_
    intro n hn
    rw [Finset.mem_range] at hn
    rw [if_neg (by omega)]
  have hall : Summable (fun n : ℕ => if n.Prime then (1 : ℝ) / (n : ℝ) else 0) := by
    have hadd := hsum.add hfin
    refine hadd.congr fun n => ?_
    by_cases hp : n.Prime
    · by_cases hlt : M < n
      · rw [if_pos ⟨hp, hlt⟩, if_neg (by omega), if_pos hp, add_zero]
      · rw [if_neg (by omega), if_pos ⟨hp, by omega⟩, if_pos hp, zero_add]
    · simp [hp]
  have hprimes : Summable (fun p : Nat.Primes => (1 : ℝ) / (p : ℕ)) := by
    have hcomp := hall.comp_injective (Subtype.val_injective (p := Nat.Prime))
    refine hcomp.congr fun p => ?_
    simp [p.prop]
  exact Nat.Primes.not_summable_one_div hprimes

/-- For any threshold `M ≥ 3`, there is a finite set of primes `> M` whose reciprocals sum in `[1/2, 1]`. -/
lemma exists_prime_block (M : ℕ) (hM : 3 ≤ M) :
    ∃ I : Finset ℕ, (∀ p ∈ I, p.Prime ∧ M < p) ∧
      (1 / 2 : ℝ) ≤ ∑ p ∈ I, (1 / (p : ℝ)) ∧ (∑ p ∈ I, (1 / (p : ℝ))) ≤ 1 := by
  let f : ℕ → ℝ := fun n => if n.Prime ∧ M < n then (1 : ℝ) / (n : ℝ) else 0
  have hf_nn : ∀ n, 0 ≤ f n := fun n => by dsimp only [f]; split_ifs <;> positivity
  have hex : ∃ N : ℕ, (1 / 2 : ℝ) ≤ ∑ n ∈ Finset.range N, f n := by
    by_contra hall
    push Not at hall
    exact not_summable_primes_gt M (summable_of_sum_range_le hf_nn (fun N => (hall N).le))
  let N0 := Nat.find hex
  have hN0_ge : (1 / 2 : ℝ) ≤ ∑ n ∈ Finset.range N0, f n := Nat.find_spec hex
  have hN0_pos : 0 < N0 := by
    by_contra h0
    have : N0 = 0 := by omega
    rw [this, Finset.range_zero, Finset.sum_empty] at hN0_ge
    norm_num at hN0_ge
  have hprev : ∑ n ∈ Finset.range (N0 - 1), f n < 1 / 2 := by
    have := Nat.find_min hex (Nat.sub_lt hN0_pos Nat.zero_lt_one)
    linarith
  have hlast : f (N0 - 1) ≤ 1 / 3 := by
    dsimp only [f]
    split_ifs with h
    · have h3 : (3 : ℝ) ≤ ((N0 - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ N0 - 1)
      exact one_div_le_one_div_of_le (by norm_num) h3
    · norm_num
  have hsum_le : ∑ n ∈ Finset.range N0, f n ≤ 1 := by
    have hsplit : N0 = (N0 - 1) + 1 := by omega
    conv_lhs => rw [hsplit, Finset.sum_range_succ]
    linarith
  refine ⟨(Finset.range N0).filter (fun n => n.Prime ∧ M < n), ?_, ?_, ?_⟩
  · intro p hp; exact (Finset.mem_filter.1 hp).2
  · rw [Finset.sum_filter]; exact hN0_ge
  · rw [Finset.sum_filter]; exact hsum_le

/-- Existence of `K` pairwise disjoint finite prime blocks (all primes `≥ 3`), each with reciprocal sum in `[1/2, 1]`. -/
lemma exists_prime_blocks (K : ℕ) :
    ∃ I : Fin K → Finset ℕ,
      (∀ r, ∀ p ∈ I r, p.Prime ∧ 3 ≤ p) ∧
      Pairwise (fun r1 r2 => Disjoint (I r1) (I r2)) ∧
      (∀ r, (1 / 2 : ℝ) ≤ ∑ p ∈ I r, (1 / (p : ℝ)) ∧ (∑ p ∈ I r, (1 / (p : ℝ))) ≤ 1) := by
  induction K with
  | zero =>
    exact ⟨fun r => Fin.elim0 r, fun r => Fin.elim0 r, fun r => Fin.elim0 r, fun r => Fin.elim0 r⟩
  | succ K ih =>
    obtain ⟨I, hI_p, hI_disj, hI_sum⟩ := ih
    let M := max 3 ((Finset.univ.biUnion I).sup id)
    have hM3 : 3 ≤ M := le_max_left 3 _
    obtain ⟨J, hJ_p, hJ_lo, hJ_hi⟩ := exists_prime_block M hM3
    let I' : Fin (K + 1) → Finset ℕ := Fin.snoc I J
    refine ⟨I', ?_, ?_, ?_⟩
    · intro r p
      refine Fin.lastCases ?_ ?_ r
      · intro hp
        simp only [I', Fin.snoc_last] at hp
        have ⟨hpr, hgt⟩ := hJ_p p hp
        exact ⟨hpr, by omega⟩
      · intro r0 hp
        simp only [I', Fin.snoc_castSucc] at hp
        exact hI_p r0 p hp
    · intro r1 r2
      refine Fin.lastCases ?_ ?_ r1 <;> refine Fin.lastCases ?_ ?_ r2
      · intro h; exact absurd rfl h
      · intro r0 _
        change Disjoint (I' (Fin.last K)) (I' r0.castSucc)
        simp only [I', Fin.snoc_last, Fin.snoc_castSucc]
        rw [Finset.disjoint_left]
        intro p hpJ hpI
        have hgt := (hJ_p p hpJ).2
        have hmem : p ∈ Finset.univ.biUnion I := Finset.mem_biUnion.2 ⟨r0, Finset.mem_univ r0, hpI⟩
        have hle : p ≤ (Finset.univ.biUnion I).sup id := Finset.le_sup (f := id) hmem
        have : p ≤ M := hle.trans (le_max_right 3 _)
        omega
      · intro r0 _
        change Disjoint (I' r0.castSucc) (I' (Fin.last K))
        simp only [I', Fin.snoc_last, Fin.snoc_castSucc]
        rw [Finset.disjoint_right]
        intro p hpJ hpI
        have hgt := (hJ_p p hpJ).2
        have hmem : p ∈ Finset.univ.biUnion I := Finset.mem_biUnion.2 ⟨r0, Finset.mem_univ r0, hpI⟩
        have hle : p ≤ (Finset.univ.biUnion I).sup id := Finset.le_sup (f := id) hmem
        have : p ≤ M := hle.trans (le_max_right 3 _)
        omega
      · intro r0 s0 hne'
        change Disjoint (I' s0.castSucc) (I' r0.castSucc)
        simp only [I', Fin.snoc_castSucc]
        exact hI_disj (fun h => hne' (congrArg Fin.castSucc h))
    · intro r
      refine Fin.lastCases ?_ ?_ r
      · simp only [I', Fin.snoc_last]; exact ⟨hJ_lo, hJ_hi⟩
      · intro r0; simp only [I', Fin.snoc_castSucc]; exact hI_sum r0

/-- Central binomial bound `choose m (m/2) / 2^m ≤ 1 / √(m + 1)`. -/
lemma choose_middle_div_pow_le (m : ℕ) :
    (m.choose (m / 2) : ℝ) / (2 : ℝ) ^ m ≤ 1 / Real.sqrt ((m : ℝ) + 1) := by
  have heven : ∀ k : ℕ, ((2 * k).choose k : ℝ) ^ 2 * (2 * (k : ℝ) + 1) ≤ ((2 : ℝ) ^ (2 * k)) ^ 2 := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      have hsymm : (2 * k + 1).choose k = (2 * k + 1).choose (k + 1) := by
        have := Nat.choose_symm (by omega : k ≤ 2 * k + 1)
        simpa [show 2 * k + 1 - k = k + 1 by omega] using this.symm
      have h2 : (2 * k + 2).choose (k + 1) = 2 * (2 * k + 1).choose (k + 1) := by
        rw [Nat.choose_succ_succ, hsymm]; ring
      have hstep_nat : (k + 1) * (2 * k + 2).choose (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
        have habs : ∀ n j, (n + 1) * n.choose j = (j + 1) * (n + 1).choose (j + 1) := by
          intro n
          induction n with
          | zero =>
            intro j; cases j with
            | zero => simp
            | succ j => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < j + 2)]
          | succ n ihn =>
            intro j
            cases j with
            | zero => simp
            | succ j =>
              have h1 := ihn (j + 1)
              have h2 := ihn j
              have h3 : (n + 1).choose (j + 1) = n.choose j + n.choose (j + 1) :=
                Nat.choose_succ_succ n j
              have h4 : (n + 2).choose (j + 2) = (n + 1).choose (j + 1) + (n + 1).choose (j + 2) :=
                Nat.choose_succ_succ (n + 1) (j + 1)
              calc (n + 1 + 1) * (n + 1).choose (j + 1)
                  = (n + 1) * (n + 1).choose (j + 1) + (n + 1).choose (j + 1) := by ring
                _ = (n + 1) * n.choose j + (n + 1) * n.choose (j + 1) + (n + 1).choose (j + 1) := by
                    rw [h3]; ring
                _ = (j + 1) * (n + 1).choose (j + 1) + (j + 1 + 1) * (n + 1).choose (j + 1 + 1) +
                    (n + 1).choose (j + 1) := by rw [h2, h1]
                _ = (j + 1 + 1) * ((n + 1).choose (j + 1) + (n + 1).choose (j + 2)) := by ring
                _ = (j + 1 + 1) * (n + 1 + 1).choose (j + 1 + 1) := by rw [← h4]
        have h1 := habs (2 * k) k
        rw [h2]; linarith
      have hstep : ((k : ℝ) + 1) * ((2 * (k + 1)).choose (k + 1) : ℝ) =
          2 * (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ) := by
        have : (2 * (k + 1)).choose (k + 1) = (2 * k + 2).choose (k + 1) := rfl
        rw [this]
        exact_mod_cast hstep_nat
      have hk1_pos : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 := by positivity
      have hmul : (((k : ℝ) + 1) ^ 2) * (((2 * (k + 1)).choose (k + 1) : ℝ) ^ 2 * (2 * ((k + 1 : ℕ) : ℝ) + 1)) ≤
          (((k : ℝ) + 1) ^ 2) * ((2 : ℝ) ^ (2 * (k + 1))) ^ 2 := by
        have hlhs : (((k : ℝ) + 1) ^ 2) * (((2 * (k + 1)).choose (k + 1) : ℝ) ^ 2 * (2 * ((k + 1 : ℕ) : ℝ) + 1)) =
            4 * (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3) * (((2 * k).choose k : ℝ) ^ 2 * (2 * (k : ℝ) + 1)) := by
          push_cast
          calc ((k : ℝ) + 1) ^ 2 * (((2 * (k + 1)).choose (k + 1) : ℝ) ^ 2 * (2 * ((k : ℝ) + 1) + 1))
              = (((k : ℝ) + 1) * ((2 * (k + 1)).choose (k + 1) : ℝ)) ^ 2 * (2 * (k : ℝ) + 3) := by ring
            _ = (2 * (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ)) ^ 2 * (2 * (k : ℝ) + 3) := by rw [hstep]
            _ = 4 * (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3) * (((2 * k).choose k : ℝ) ^ 2 * (2 * (k : ℝ) + 1)) := by ring
        rw [hlhs]
        have h1 : 4 * (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3) * (((2 * k).choose k : ℝ) ^ 2 * (2 * (k : ℝ) + 1)) ≤
            4 * (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3) * ((2 : ℝ) ^ (2 * k)) ^ 2 :=
          mul_le_mul_of_nonneg_left ih (by positivity)
        have h2 : (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3) ≤ (2 * (k : ℝ) + 2) ^ 2 := by nlinarith
        have h3 : 4 * (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3) * ((2 : ℝ) ^ (2 * k)) ^ 2 ≤
            4 * (2 * (k : ℝ) + 2) ^ 2 * ((2 : ℝ) ^ (2 * k)) ^ 2 := by
          have : 0 ≤ 4 * ((2 : ℝ) ^ (2 * k)) ^ 2 := by positivity
          nlinarith
        have h4 : 4 * (2 * (k : ℝ) + 2) ^ 2 * ((2 : ℝ) ^ (2 * k)) ^ 2 =
            ((k : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ (2 * (k + 1))) ^ 2 := by
          rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]; norm_num; ring
        linarith
      exact le_of_mul_le_mul_left hmul hk1_pos
  have hsq : ((m.choose (m / 2) : ℝ) / (2 : ℝ) ^ m) ^ 2 ≤ 1 / ((m : ℝ) + 1) := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk : (k + k) / 2 = k := by omega
      rw [hk, show k + k = 2 * k by ring]
      simpa [Nat.cast_mul, Nat.cast_ofNat] using heven k
    · have hk : (2 * k + 1) / 2 = k := by omega
      rw [hk]
      have hsymm : (2 * k + 1).choose k = (2 * k + 1).choose (k + 1) := by
        have := Nat.choose_symm (by omega : k ≤ 2 * k + 1)
        simpa [show 2 * k + 1 - k = k + 1 by omega] using this.symm
      have h2 : (2 * (k + 1)).choose (k + 1) = 2 * (2 * k + 1).choose k := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Nat.choose_succ_succ, ← hsymm]; ring
      have h2r : ((2 * (k + 1)).choose (k + 1) : ℝ) = 2 * ((2 * k + 1).choose k : ℝ) := by
        exact_mod_cast h2
      have hev := heven (k + 1)
      rw [h2r, show 2 * (k + 1) = (2 * k + 1) + 1 by ring, pow_succ (2 : ℝ) (2 * k + 1)] at hev
      have hev' : 4 * ((2 * k + 1).choose k : ℝ) ^ 2 * (2 * (k : ℝ) + 3) ≤
          4 * ((2 : ℝ) ^ (2 * k + 1)) ^ 2 := by
        push_cast at hev; nlinarith
      have hnn : 0 ≤ ((2 * k + 1).choose k : ℝ) ^ 2 := sq_nonneg _
      push_cast
      nlinarith
  have hsqrt : (m.choose (m / 2) : ℝ) / (2 : ℝ) ^ m ≤ Real.sqrt (1 / ((m : ℝ) + 1)) :=
    Real.le_sqrt_of_sq_le hsq
  rwa [Real.sqrt_div zero_le_one, Real.sqrt_one] at hsqrt

/-- Sperner's theorem via Mathlib's LYM inequality (`Finset.sum_card_slice_div_choose_le_one`). -/
lemma sperner_antichain_bound {n : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (hA : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) :
    (𝒜.card : ℝ) / (2 : ℝ) ^ n ≤ 1 / Real.sqrt ((n : ℝ) + 1) := by
  have hlym := Finset.sum_card_slice_div_choose_le_one (𝕜 := ℝ) hA
  simp only [Fintype.card_fin] at hlym
  have hcard_eq : (𝒜.card : ℝ) = ∑ r ∈ Finset.range (n + 1), ((𝒜.slice r).card : ℝ) := by
    norm_cast
    have hbi : 𝒜 = (Finset.range (n + 1)).biUnion (fun r => 𝒜.slice r) := by
      ext s
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_slice]
      constructor
      · intro hs
        have hle : s.card ≤ n := by
          calc s.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ s)
            _ = n := Finset.card_fin n
        exact ⟨s.card, Nat.lt_succ_of_le hle, hs, rfl⟩
      · rintro ⟨_, _, hs, _⟩; exact hs
    conv_lhs => rw [hbi]
    rw [Finset.card_biUnion]
    intro r1 _ r2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    exact hne ((Finset.mem_slice.1 hs1).2.symm.trans (Finset.mem_slice.1 hs2).2)
  have hmid_pos : (0 : ℝ) < (n.choose (n / 2) : ℝ) :=
    Nat.cast_pos.2 (Nat.choose_pos (Nat.div_le_self n 2))
  have hcard_le : (𝒜.card : ℝ) ≤ (n.choose (n / 2) : ℝ) := by
    rw [← div_le_one hmid_pos, hcard_eq, Finset.sum_div]
    refine le_trans ?_ hlym
    refine Finset.sum_le_sum fun r hr => ?_
    have hr_le : r ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
    have hch_pos : (0 : ℝ) < (n.choose r : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hr_le)
    have hch_le : (n.choose r : ℝ) ≤ (n.choose (n / 2) : ℝ) := by
      exact_mod_cast Nat.choose_le_middle r n
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hch_pos hch_le
  calc (𝒜.card : ℝ) / (2 : ℝ) ^ n
      ≤ (n.choose (n / 2) : ℝ) / (2 : ℝ) ^ n := div_le_div_of_nonneg_right hcard_le (by positivity)
    _ ≤ 1 / Real.sqrt ((n : ℝ) + 1) := choose_middle_div_pow_le n

/-- Fair-coin average over a list of multiplicative steps `as`. -/
noncomputable def avgCoin : List ℝ → (ℝ → ℝ) → ℝ
  | [], f => f 1
  | a :: as, f => (1 / 2 : ℝ) * avgCoin as f + (1 / 2 : ℝ) * avgCoin as (fun x => f (a * x))

lemma avgCoin_eq_finset_sum (as : List ℝ) (f : ℝ → ℝ) :
    avgCoin as f =
      (∑ T : Finset (Fin as.length), f (∏ i ∈ T, as.get i)) / (2 : ℝ) ^ as.length := by
  induction as generalizing f with
  | nil =>
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext T; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      ext i; exact Fin.elim0 i
    change f 1 = (∑ T : Finset (Fin 0), f (∏ i ∈ T, [].get i)) / (2 : ℝ) ^ 0
    rw [pow_zero, div_one, huniv, Finset.sum_singleton, Finset.prod_empty]
  | cons a as ih =>
    simp only [avgCoin, List.length_cons, ih]
    let succE : Fin as.length ↪ Fin (as.length + 1) := ⟨Fin.succ, Fin.succ_injective _⟩
    let e0 : Finset (Fin as.length) ↪ Finset (Fin (as.length + 1)) :=
      ⟨fun T => T.map succE, fun T1 T2 h => Finset.map_injective _ h⟩
    let e1 : Finset (Fin as.length) ↪ Finset (Fin (as.length + 1)) :=
      ⟨fun T => insert 0 (T.map succE), fun T1 T2 h => by
        have h01 : (0 : Fin (as.length + 1)) ∉ T1.map succE := by
          simp [succE]
        have h02 : (0 : Fin (as.length + 1)) ∉ T2.map succE := by
          simp [succE]
        have her := congrArg (fun S => S.erase 0) h
        simp only [Finset.erase_insert h01, Finset.erase_insert h02] at her
        exact Finset.map_injective _ her⟩
    have hunion : (Finset.univ : Finset (Finset (Fin (as.length + 1)))) =
        Finset.univ.map e0 ∪ Finset.univ.map e1 := by
      ext T
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, true_and, true_iff]
      by_cases h0 : (0 : Fin (as.length + 1)) ∈ T
      · right
        refine ⟨(T.erase 0).preimage Fin.succ (fun _ _ _ _ h => Fin.succ_injective _ h), ?_⟩
        ext i
        refine Fin.cases ?_ ?_ i
        · change (0 : Fin (as.length + 1)) ∈ insert 0 _ ↔ 0 ∈ T
          simp [h0]
        · intro j
          change j.succ ∈ insert 0 (((T.erase 0).preimage Fin.succ _).map succE) ↔ j.succ ∈ T
          rw [Finset.mem_insert, or_iff_right (Fin.succ_ne_zero j), Finset.mem_map]
          constructor
          · rintro ⟨k, hk, hkj⟩
            have hkj' : k.succ = j.succ := hkj
            rw [← Fin.succ_injective _ hkj']
            exact (Finset.mem_erase.1 (Finset.mem_preimage.1 hk)).2
          · intro hj
            exact ⟨j, Finset.mem_preimage.2 (Finset.mem_erase.2 ⟨Fin.succ_ne_zero j, hj⟩), rfl⟩
      · left
        refine ⟨T.preimage Fin.succ (fun _ _ _ _ h => Fin.succ_injective _ h), ?_⟩
        ext i
        refine Fin.cases ?_ ?_ i
        · change (0 : Fin (as.length + 1)) ∈ (T.preimage Fin.succ _).map succE ↔ 0 ∈ T
          simp [succE, h0]
        · intro j
          change j.succ ∈ (T.preimage Fin.succ _).map succE ↔ j.succ ∈ T
          rw [Finset.mem_map]
          constructor
          · rintro ⟨k, hk, hkj⟩
            have hkj' : k.succ = j.succ := hkj
            rw [← Fin.succ_injective _ hkj']
            exact Finset.mem_preimage.1 hk
          · intro hj
            exact ⟨j, Finset.mem_preimage.2 hj, rfl⟩
    have hdisj : Disjoint (Finset.univ.map e0) (Finset.univ.map e1) := by
      rw [Finset.disjoint_left]
      intro T hT0 hT1
      rcases Finset.mem_map.1 hT0 with ⟨S0, _, rfl⟩
      rcases Finset.mem_map.1 hT1 with ⟨S1, _, heq⟩
      have h0 : (0 : Fin (as.length + 1)) ∈ e1 S1 := Finset.mem_insert_self 0 _
      rw [heq] at h0
      change (0 : Fin (as.length + 1)) ∈ S0.map succE at h0
      simp [succE] at h0
    rw [hunion, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
    have hs0 : ∑ T : Finset (Fin as.length), f (∏ i ∈ e0 T, (a :: as).get i) =
        ∑ T : Finset (Fin as.length), f (∏ i ∈ T, as.get i) := by
      refine Finset.sum_congr rfl fun T _ => ?_
      congr 1
      change ∏ i ∈ T.map succE, (a :: as).get i = _
      rw [Finset.prod_map]
      rfl
    have hs1 : ∑ T : Finset (Fin as.length), f (∏ i ∈ e1 T, (a :: as).get i) =
        ∑ T : Finset (Fin as.length), f (a * ∏ i ∈ T, as.get i) := by
      refine Finset.sum_congr rfl fun T _ => ?_
      congr 1
      have h0not : (0 : Fin (as.length + 1)) ∉ T.map succE := by simp [succE]
      change ∏ i ∈ insert 0 (T.map succE), (a :: as).get i = _
      rw [Finset.prod_insert h0not, Finset.prod_map]
      rfl
    rw [hs0, hs1, pow_succ]
    ring

/-- Interval indicator `1_{(L, (1+δ)*L]}`. -/
noncomputable def indIoc (L δ x : ℝ) : ℝ :=
  if L < x ∧ x ≤ (1 + δ) * L then 1 else 0

lemma indIoc_nonneg (L δ x : ℝ) : 0 ≤ indIoc L δ x := by
  unfold indIoc; split_ifs <;> norm_num

lemma indIoc_le_one (L δ x : ℝ) : indIoc L δ x ≤ 1 := by
  unfold indIoc; split_ifs <;> norm_num

lemma avgCoin_nonneg (as : List ℝ) {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ avgCoin as f := by
  induction as generalizing f with
  | nil => exact hf 1
  | cons a as ih =>
    simp only [avgCoin]
    exact add_nonneg (mul_nonneg (by norm_num) (ih hf))
      (mul_nonneg (by norm_num) (ih (fun x => hf (a * x))))

lemma avgCoin_le_one (as : List ℝ) {f : ℝ → ℝ} (hf : ∀ x, f x ≤ 1) : avgCoin as f ≤ 1 := by
  induction as generalizing f with
  | nil => exact hf 1
  | cons a as ih =>
    simp only [avgCoin]
    have h1 := ih hf
    have h2 := ih (fun x => hf (a * x))
    linarith

lemma avgCoin_indIoc_le {L δ c : ℝ} (hL : 0 < L) (hδ : 0 < δ) (hc : 0 < c)
    (as : List ℝ) (has : ∀ a ∈ as, 1 + δ < a) :
    avgCoin as (fun x => indIoc L δ (c * x)) ≤ 1 / Real.sqrt ((as.length : ℝ) + 1) := by
  rw [avgCoin_eq_finset_sum]
  set 𝒜 : Finset (Finset (Fin as.length)) :=
    Finset.univ.filter (fun T => L < c * ∏ i ∈ T, as.get i ∧ c * ∏ i ∈ T, as.get i ≤ (1 + δ) * L)
  have hsum_eq : ∑ T : Finset (Fin as.length), indIoc L δ (c * ∏ i ∈ T, as.get i) = (𝒜.card : ℝ) := by
    simp only [indIoc, 𝒜, Finset.sum_boole]
  rw [hsum_eq]
  refine sperner_antichain_bound ?_
  intro T1 hT1 T2 hT2 hne hsub
  simp only [Finset.mem_coe, 𝒜, Finset.mem_filter, Finset.mem_univ, true_and] at hT1 hT2
  have hssub : T1 ⊂ T2 := Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩
  obtain ⟨i0, hi0_mem, hi0_not⟩ := Finset.exists_of_ssubset hssub
  have hprod_ge : (1 + δ) * (∏ i ∈ T1, as.get i) < ∏ i ∈ T2, as.get i := by
    have hunion : T2 = T1 ∪ (T2 \ T1) := (Finset.union_sdiff_of_subset hsub).symm
    have hdisj : Disjoint T1 (T2 \ T1) := Finset.disjoint_sdiff
    rw [hunion, Finset.prod_union hdisj]
    have hprod1_pos : 0 < ∏ i ∈ T1, as.get i :=
      Finset.prod_pos (fun i _ => by linarith [has (as.get i) (List.get_mem as i)])
    have hi0_sdiff : i0 ∈ T2 \ T1 := Finset.mem_sdiff.2 ⟨hi0_mem, hi0_not⟩
    have hrest_ge : 1 ≤ ∏ i ∈ (T2 \ T1).erase i0, as.get i :=
      Finset.one_le_prod (fun i _ => by linarith [has (as.get i) (List.get_mem as i)])
    have hsdiff_gt : 1 + δ < ∏ i ∈ T2 \ T1, as.get i := by
      rw [← Finset.mul_prod_erase _ _ hi0_sdiff]
      have ha0 : 1 + δ < as.get i0 := has (as.get i0) (List.get_mem as i0)
      nlinarith
    nlinarith
  have := mul_lt_mul_of_pos_left hprod_ge hc
  nlinarith

/-- Binomial recursion identity (Pascal's rule). -/
lemma binom_step (n : ℕ) (p : ℝ) (F : ℕ → ℝ) :
    (1 - p) * (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) * F j) +
    p * (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) * F (j + 1)) =
    ∑ j ∈ Finset.range (n + 2), ((n + 1).choose j : ℝ) * p ^ j * (1 - p) ^ (n + 1 - j) * F j := by
  rw [Finset.mul_sum, Finset.mul_sum]
  rw [Finset.sum_range_succ' (f := fun j => ((n + 1).choose j : ℝ) * p ^ j * (1 - p) ^ (n + 1 - j) * F j)]
  rw [Finset.sum_range_succ' (f := fun j => (1 - p) * ((n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) * F j))]
  rw [Finset.sum_range_succ (f := fun j => p * ((n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) * F (j + 1)))]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero, Nat.choose_self,
    Nat.sub_self, one_mul, mul_one]
  -- Match the middle sum `range n` and boundary terms `j = 0`, `j = n + 1`
  have hmid : ∑ k ∈ Finset.range n,
      (1 - p) * ((n.choose (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (n - (k + 1)) * F (k + 1)) +
      ∑ k ∈ Finset.range n,
      p * ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) * F (k + 1)) =
      ∑ k ∈ Finset.range n,
      (((n + 1).choose (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (n + 1 - (k + 1)) * F (k + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_lt : k < n := Finset.mem_range.1 hk
    have hch : ((n + 1).choose (k + 1) : ℝ) = (n.choose k : ℝ) + (n.choose (k + 1) : ℝ) := by
      exact_mod_cast Nat.choose_succ_succ n k
    have hexp1 : n + 1 - (k + 1) = n - k := by omega
    have hexp2 : n - k = (n - (k + 1)) + 1 := by omega
    rw [hch, hexp1, hexp2, pow_succ, pow_succ]
    ring
  have hlast : ∑ k ∈ Finset.range (n + 1),
      ((n + 1).choose (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (n + 1 - (k + 1)) * F (k + 1) =
      (∑ k ∈ Finset.range n,
        ((n + 1).choose (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (n + 1 - (k + 1)) * F (k + 1)) +
      p ^ (n + 1) * F (n + 1) := by
    rw [Finset.sum_range_succ]
    simp [Nat.choose_self]
  rw [hlast, ← hmid, pow_succ, pow_succ]
  ring

/-- Binomial moments: sum = 1, mean = K*p, second central moment = K*p*(1-p). -/
lemma binom_sum_one (K : ℕ) (p : ℝ) :
    ∑ j ∈ Finset.range (K + 1), (K.choose j : ℝ) * p ^ j * (1 - p) ^ (K - j) = 1 := by
  induction K with
  | zero => simp
  | succ K ih =>
    have h := binom_step K p (fun _ => 1)
    simp only [mul_one] at h
    rw [← h, ih]; ring

lemma binom_sum_mean (K : ℕ) (p : ℝ) :
    ∑ j ∈ Finset.range (K + 1), (K.choose j : ℝ) * p ^ j * (1 - p) ^ (K - j) * (j : ℝ) = (K : ℝ) * p := by
  induction K with
  | zero => simp
  | succ K ih =>
    have h := binom_step K p (fun j => (j : ℝ))
    rw [← h, ih]
    have hshift : ∑ j ∈ Finset.range (K + 1), (K.choose j : ℝ) * p ^ j * (1 - p) ^ (K - j) * ((j + 1 : ℕ) : ℝ) =
        (K : ℝ) * p + 1 := by
      have : ∀ j, (K.choose j : ℝ) * p ^ j * (1 - p) ^ (K - j) * ((j + 1 : ℕ) : ℝ) =
          (K.choose j : ℝ) * p ^ j * (1 - p) ^ (K - j) * (j : ℝ) +
          (K.choose j : ℝ) * p ^ j * (1 - p) ^ (K - j) := fun j => by push_cast; ring
      simp_rw [this]
      rw [Finset.sum_add_distrib, ih, binom_sum_one]
    rw [hshift]; push_cast; ring

lemma binom_sum_sq (K : ℕ) (p : ℝ) :
    ∑ j ∈ Finset.range (K + 1), (K.choose j : ℝ) * p ^ j * (1 - p) ^ (K - j) * (j : ℝ) ^ 2 =
      (K : ℝ) * p * (1 - p) + ((K : ℝ) * p) ^ 2 := by
  induction K with
  | zero => simp
  | succ K ih =>
    have h := binom_step K p (fun j => (j : ℝ) ^ 2)
    rw [← h, ih]
    have hshift : ∑ j ∈ Finset.range (K + 1), (K.choose j : ℝ) * p ^ j * (1 - p) ^ (K - j) * ((j + 1 : ℕ) : ℝ) ^ 2 =
        ((K : ℝ) * p * (1 - p) + ((K : ℝ) * p) ^ 2) + 2 * ((K : ℝ) * p) + 1 := by
      have : ∀ j, (K.choose j : ℝ) * p ^ j * (1 - p) ^ (K - j) * ((j + 1 : ℕ) : ℝ) ^ 2 =
          (K.choose j : ℝ) * p ^ j * (1 - p) ^ (K - j) * (j : ℝ) ^ 2 +
          2 * ((K.choose j : ℝ) * p ^ j * (1 - p) ^ (K - j) * (j : ℝ)) +
          (K.choose j : ℝ) * p ^ j * (1 - p) ^ (K - j) := fun j => by push_cast; ring
      simp_rw [this]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ih, binom_sum_mean, binom_sum_one]
    rw [hshift]; push_cast; ring

lemma binom_chebyshev_sqrt (K : ℕ) (hK : 1 ≤ K) :
    ∑ j ∈ Finset.range (K + 1),
      (K.choose j : ℝ) * (1 / 10 : ℝ) ^ j * (9 / 10 : ℝ) ^ (K - j) / Real.sqrt ((j : ℝ) + 1) ≤
      40 / (K : ℝ) + 1 / Real.sqrt ((K : ℝ) / 20 + 1) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hK
  have hvar : ∑ j ∈ Finset.range (K + 1),
      (K.choose j : ℝ) * (1 / 10 : ℝ) ^ j * (9 / 10 : ℝ) ^ (K - j) * ((j : ℝ) - (K : ℝ) / 10) ^ 2 =
      (K : ℝ) * (1 / 10) * (9 / 10) := by
    have h1 : ∀ j, (K.choose j : ℝ) * (1 / 10 : ℝ) ^ j * (9 / 10 : ℝ) ^ (K - j) * ((j : ℝ) - (K : ℝ) / 10) ^ 2 =
        (K.choose j : ℝ) * (1 / 10 : ℝ) ^ j * (9 / 10 : ℝ) ^ (K - j) * (j : ℝ) ^ 2 -
        2 * ((K : ℝ) / 10) * ((K.choose j : ℝ) * (1 / 10 : ℝ) ^ j * (9 / 10 : ℝ) ^ (K - j) * (j : ℝ)) +
        ((K : ℝ) / 10) ^ 2 * ((K.choose j : ℝ) * (1 / 10 : ℝ) ^ j * (9 / 10 : ℝ) ^ (K - j)) := fun j => by ring
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h910 : (1 : ℝ) - 1 / 10 = 9 / 10 := by norm_num
    have hsq := binom_sum_sq K (1 / 10); rw [h910] at hsq
    have hmn := binom_sum_mean K (1 / 10); rw [h910] at hmn
    have hon := binom_sum_one K (1 / 10); rw [h910] at hon
    rw [hsq, hmn, hon]; ring
  -- Pointwise bound: 1 / √(j + 1) ≤ ((j - K/10) / (K/20))^2 + 1 / √(K/20 + 1)!
  have hpt : ∀ j : ℕ, 1 / Real.sqrt ((j : ℝ) + 1) ≤
      ((j : ℝ) - (K : ℝ) / 10) ^ 2 / ((K : ℝ) / 20) ^ 2 + 1 / Real.sqrt ((K : ℝ) / 20 + 1) := by
    intro j
    by_cases hj : (j : ℝ) < (K : ℝ) / 20
    · have hsq1 : ((K : ℝ) / 20) ^ 2 ≤ ((j : ℝ) - (K : ℝ) / 10) ^ 2 := by nlinarith
      have hge1 : 1 ≤ ((j : ℝ) - (K : ℝ) / 10) ^ 2 / ((K : ℝ) / 20) ^ 2 :=
        (one_le_div (by positivity)).2 hsq1
      have hle1 : 1 / Real.sqrt ((j : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (Real.sqrt_pos.2 (by positivity))]
        exact Real.one_le_sqrt.2 (by linarith [Nat.cast_nonneg (α := ℝ) j])
      have hpos2 : 0 ≤ 1 / Real.sqrt ((K : ℝ) / 20 + 1) := by positivity
      linarith
    · push Not at hj
      have hsqrt_le : Real.sqrt ((K : ℝ) / 20 + 1) ≤ Real.sqrt ((j : ℝ) + 1) :=
        Real.sqrt_le_sqrt (by linarith)
      have hdiv_le : 1 / Real.sqrt ((j : ℝ) + 1) ≤ 1 / Real.sqrt ((K : ℝ) / 20 + 1) :=
        one_div_le_one_div_of_le (Real.sqrt_pos.2 (by linarith)) hsqrt_le
      have hnn : 0 ≤ ((j : ℝ) - (K : ℝ) / 10) ^ 2 / ((K : ℝ) / 20) ^ 2 := by positivity
      linarith
  calc ∑ j ∈ Finset.range (K + 1),
        (K.choose j : ℝ) * (1 / 10 : ℝ) ^ j * (9 / 10 : ℝ) ^ (K - j) / Real.sqrt ((j : ℝ) + 1)
      ≤ ∑ j ∈ Finset.range (K + 1),
          ((K.choose j : ℝ) * (1 / 10 : ℝ) ^ j * (9 / 10 : ℝ) ^ (K - j) *
            (((j : ℝ) - (K : ℝ) / 10) ^ 2 / ((K : ℝ) / 20) ^ 2 + 1 / Real.sqrt ((K : ℝ) / 20 + 1))) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [div_eq_mul_inv, ← one_div]
        exact mul_le_mul_of_nonneg_left (hpt j) (by positivity)
    _ = (∑ j ∈ Finset.range (K + 1),
          (K.choose j : ℝ) * (1 / 10 : ℝ) ^ j * (9 / 10 : ℝ) ^ (K - j) * ((j : ℝ) - (K : ℝ) / 10) ^ 2) /
          ((K : ℝ) / 20) ^ 2 +
        (∑ j ∈ Finset.range (K + 1),
          (K.choose j : ℝ) * (1 / 10 : ℝ) ^ j * (9 / 10 : ℝ) ^ (K - j)) *
          (1 / Real.sqrt ((K : ℝ) / 20 + 1)) := by
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib, Finset.sum_div, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by ring
    _ = ((K : ℝ) * (1 / 10) * (9 / 10)) / ((K : ℝ) / 20) ^ 2 + 1 / Real.sqrt ((K : ℝ) / 20 + 1) := by
        have h910 : (1 : ℝ) - 1 / 10 = 9 / 10 := by norm_num
        have hon := binom_sum_one K (1 / 10); rw [h910] at hon
        rw [hvar, hon, one_mul]
    _ ≤ 40 / (K : ℝ) + 1 / Real.sqrt ((K : ℝ) / 20 + 1) := by
        have hval : ((K : ℝ) * (1 / 10) * (9 / 10)) / ((K : ℝ) / 20) ^ 2 = 36 / (K : ℝ) := by
          field_simp [hKpos.ne']; ring
        rw [hval]
        have : 36 / (K : ℝ) ≤ 40 / (K : ℝ) := div_le_div_of_nonneg_right (by norm_num) hKpos.le
        linarith

/-- Iterated expectation over a list of block distributions. -/
noncomputable def foldExpect : List (ℕ → ℝ) → (ℝ → ℝ) → ℝ
  | [], f => f 1
  | w :: ws, f => ∑' s : ℕ, w s * foldExpect ws (fun x => f (g s * x))

lemma foldExpect_nonneg (ws : List (ℕ → ℝ)) (hws : ∀ w ∈ ws, ∀ s, 0 ≤ w s)
    {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ foldExpect ws f := by
  induction ws generalizing f with
  | nil => exact hf 1
  | cons w ws ih =>
    simp only [foldExpect]
    exact tsum_nonneg (fun s => mul_nonneg (hws w (List.mem_cons_self ..) s)
      (ih (fun w' hw' => hws w' (List.mem_cons_of_mem w hw')) (fun x => hf (g s * x))))

lemma foldExpect_le_one (ws : List (ℕ → ℝ))
    (hws_nn : ∀ w ∈ ws, ∀ s, 0 ≤ w s) (hws_sum : ∀ w ∈ ws, HasSum w 1)
    {f : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    foldExpect ws f ≤ 1 := by
  induction ws generalizing f with
  | nil => exact hf1 1
  | cons w ws ih =>
    simp only [foldExpect]
    have hw_nn := hws_nn w (List.mem_cons_self ..)
    have hw_sum := hws_sum w (List.mem_cons_self ..)
    have hws_nn' := fun w' hw' => hws_nn w' (List.mem_cons_of_mem w hw')
    have hws_sum' := fun w' hw' => hws_sum w' (List.mem_cons_of_mem w hw')
    have hle : ∀ s, w s * foldExpect ws (fun x => f (g s * x)) ≤ w s := fun s => by
      have h1 := ih hws_nn' hws_sum' (fun x => hf0 (g s * x)) (fun x => hf1 (g s * x))
      calc w s * foldExpect ws (fun x => f (g s * x)) ≤ w s * 1 := mul_le_mul_of_nonneg_left h1 (hw_nn s)
        _ = w s := mul_one _
    calc ∑' s, w s * foldExpect ws (fun x => f (g s * x))
        ≤ ∑' s, w s := Summable.tsum_le_tsum hle
          (Summable.of_nonneg_of_le (fun s => mul_nonneg (hw_nn s) (foldExpect_nonneg ws hws_nn' (fun x => hf0 _)))
            hle hw_sum.summable)
          hw_sum.summable
      _ = 1 := hw_sum.tsum_eq

/-- A block distribution admits a fair-coin mixture decomposition with weight `1/10`. -/
def HasBlockDecomp (δ : ℝ) (w : ℕ → ℝ) : Prop :=
  ∃ nu rho : ℕ → ℝ,
    (∀ s, 0 ≤ nu s) ∧ HasSum nu 1 ∧ (∀ s, 0 < nu s → 1 + δ < g s) ∧
    (∀ s, 0 ≤ rho s) ∧ HasSum rho 1 ∧ (∀ s, 0 < rho s → 0 < g s) ∧
    ∀ s, w s = (1 / 10 : ℝ) * ((1 / 2 : ℝ) * (if s = 1 then 1 else 0) + (1 / 2 : ℝ) * nu s) +
      (9 / 10 : ℝ) * rho s

lemma foldExpect_le_binom {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    (ws : List (ℕ → ℝ)) (hws : ∀ w ∈ ws, HasBlockDecomp δ w)
    (as : List ℝ) (has : ∀ a ∈ as, 1 + δ < a) {c : ℝ} (hc : 0 < c) :
    foldExpect ws (fun x => avgCoin as (fun y => indIoc L δ (c * x * y))) ≤
      ∑ j ∈ Finset.range (ws.length + 1),
        (ws.length.choose j : ℝ) * (1 / 10 : ℝ) ^ j * (9 / 10 : ℝ) ^ (ws.length - j) /
          Real.sqrt (((as.length + j : ℕ) : ℝ) + 1) := by
  induction ws generalizing as c with
  | nil =>
    simp only [foldExpect, List.length_nil, Nat.zero_add, Finset.range_one, Finset.sum_singleton,
      Nat.choose_self, Nat.cast_one, pow_zero, Nat.sub_self, mul_one, add_zero, one_mul]
    exact avgCoin_indIoc_le hL hδ hc as has
  | cons w ws ih =>
    obtain ⟨nu, rho, hnu0, hnu1, hnu_gt, hrho0, hrho1, hrho_pos, hdecomp⟩ :=
      hws w (List.mem_cons_self ..)
    have hws' : ∀ w' ∈ ws, HasBlockDecomp δ w' := fun w' hw' => hws w' (List.mem_cons_of_mem w hw')
    have hws_nn : ∀ w' ∈ ws, ∀ s, 0 ≤ w' s := by
      intro w' hw' s
      obtain ⟨nu', rho', hnu0', _, _, hrho0', _, _, hd'⟩ := hws' w' hw'
      rw [hd' s]
      have : (0 : ℝ) ≤ if s = 1 then 1 else 0 := by split_ifs <;> norm_num
      have := hnu0' s; have := hrho0' s; linarith
    have hws_sum : ∀ w' ∈ ws, HasSum w' 1 := by
      intro w' hw'
      obtain ⟨nu', rho', _, hnu1', _, _, hrho1', _, hd'⟩ := hws' w' hw'
      have h1 : HasSum (fun s : ℕ => (1 / 2 : ℝ) * (if s = 1 then (1 : ℝ) else 0)) (1 / 2) := by
        simpa using (hasSum_ite_eq 1 (1 : ℝ)).mul_left (1 / 2 : ℝ)
      have h2 : HasSum (fun s : ℕ => (1 / 2 : ℝ) * nu' s) (1 / 2) := by
        simpa using hnu1'.mul_left (1 / 2 : ℝ)
      have h3 : HasSum (fun s : ℕ => (1 / 10 : ℝ) * ((1 / 2 : ℝ) * (if s = 1 then (1 : ℝ) else 0) + (1 / 2 : ℝ) * nu' s)) (1 / 10) := by
        have h12 := (h1.add h2).mul_left (1 / 10 : ℝ)
        have hval : (1 / 10 : ℝ) * (1 / 2 + 1 / 2) = 1 / 10 := by norm_num
        rwa [hval] at h12
      have h4 : HasSum (fun s : ℕ => (9 / 10 : ℝ) * rho' s) (9 / 10) := by
        simpa using hrho1'.mul_left (9 / 10 : ℝ)
      have htot := h3.add h4
      have hval1 : (1 / 10 : ℝ) + 9 / 10 = 1 := by norm_num
      rw [hval1] at htot
      exact htot.congr_fun (fun s => hd' s)
    set G : ℕ → ℝ := fun s => foldExpect ws (fun x => avgCoin as (fun y => indIoc L δ (c * (g s * x) * y)))
    have hG0 : ∀ s, 0 ≤ G s := fun s =>
      foldExpect_nonneg ws hws_nn (fun x => avgCoin_nonneg as (fun y => indIoc_nonneg ..))
    have hG1 : ∀ s, G s ≤ 1 := fun s =>
      foldExpect_le_one ws hws_nn hws_sum
        (fun x => avgCoin_nonneg as (fun y => indIoc_nonneg ..))
        (fun x => avgCoin_le_one as (fun y => indIoc_le_one ..))
    -- Decompose foldExpect (w :: ws) = (1/10) * ∑' s, nu s * ((1/2)*G 1 + (1/2)*G s) + (9/10) * ∑' s, rho s * G s
    have hsum_d1 : Summable (fun s : ℕ => (if s = 1 then (1 : ℝ) else 0) * G s) := by
      refine summable_of_ne_finset_zero (s := {1}) ?_
      intro s hs; rw [Finset.mem_singleton] at hs; simp [hs]
    have hsum_nu : Summable (fun s : ℕ => nu s * G s) :=
      Summable.of_nonneg_of_le (fun s => mul_nonneg (hnu0 s) (hG0 s))
        (fun s => by calc nu s * G s ≤ nu s * 1 := mul_le_mul_of_nonneg_left (hG1 s) (hnu0 s)
          _ = nu s := mul_one _) hnu1.summable
    have hsum_rho : Summable (fun s : ℕ => rho s * G s) :=
      Summable.of_nonneg_of_le (fun s => mul_nonneg (hrho0 s) (hG0 s))
        (fun s => by calc rho s * G s ≤ rho s * 1 := mul_le_mul_of_nonneg_left (hG1 s) (hrho0 s)
          _ = rho s := mul_one _) hrho1.summable
    have hsplit : foldExpect (w :: ws) (fun x => avgCoin as (fun y => indIoc L δ (c * x * y))) =
        (1 / 10 : ℝ) * (∑' s : ℕ, nu s * ((1 / 2 : ℝ) * G 1 + (1 / 2 : ℝ) * G s)) +
        (9 / 10 : ℝ) * (∑' s : ℕ, rho s * G s) := by
      change ∑' s : ℕ, w s * G s = _
      have hterm : ∀ s, w s * G s =
          (1 / 10 : ℝ) * ((1 / 2 : ℝ) * ((if s = 1 then (1 : ℝ) else 0) * G s) + (1 / 2 : ℝ) * (nu s * G s)) +
          (9 / 10 : ℝ) * (rho s * G s) := fun s => by rw [hdecomp s]; ring
      simp_rw [hterm]
      rw [Summable.tsum_add (((hsum_d1.mul_left _).add (hsum_nu.mul_left _)).mul_left _) (hsum_rho.mul_left _),
        tsum_mul_left, tsum_mul_left,
        Summable.tsum_add (hsum_d1.mul_left _) (hsum_nu.mul_left _),
        tsum_mul_left, tsum_mul_left]
      have hd1_val : (∑' s : ℕ, (if s = 1 then (1 : ℝ) else 0) * G s) = G 1 := by
        have : (fun s : ℕ => (if s = 1 then (1 : ℝ) else 0) * G s) = fun s => if s = 1 then G 1 else 0 := by
          ext s; split_ifs with h <;> simp [h]
        rw [this, tsum_ite_eq]
      rw [hd1_val]
      congr 1
      have hnu_comb : ∑' s : ℕ, nu s * ((1 / 2 : ℝ) * G 1 + (1 / 2 : ℝ) * G s) =
          (1 / 2 : ℝ) * G 1 + (1 / 2 : ℝ) * ∑' s : ℕ, nu s * G s := by
        have h1 : ∀ s, nu s * ((1 / 2 : ℝ) * G 1 + (1 / 2 : ℝ) * G s) =
            ((1 / 2 : ℝ) * G 1) * nu s + (1 / 2 : ℝ) * (nu s * G s) := fun s => by ring
        simp_rw [h1]
        rw [Summable.tsum_add (hnu1.summable.mul_left _) (hsum_nu.mul_left _),
          tsum_mul_left, tsum_mul_left, hnu1.tsum_eq, mul_one]
      rw [hnu_comb]
    rw [hsplit]
    -- Bound the `rho` term using IH with same `as` and `c' = c * g s`!
    set B0 := ∑ j ∈ Finset.range (ws.length + 1),
      (ws.length.choose j : ℝ) * (1 / 10 : ℝ) ^ j * (9 / 10 : ℝ) ^ (ws.length - j) /
        Real.sqrt (((as.length + j : ℕ) : ℝ) + 1)
    set B1 := ∑ j ∈ Finset.range (ws.length + 1),
      (ws.length.choose j : ℝ) * (1 / 10 : ℝ) ^ j * (9 / 10 : ℝ) ^ (ws.length - j) /
        Real.sqrt ((((as.length + 1) + j : ℕ) : ℝ) + 1)
    have hrho_le : ∑' s : ℕ, rho s * G s ≤ B0 := by
      have hpt : ∀ s, rho s * G s ≤ rho s * B0 := by
        intro s
        by_cases hrp : 0 < rho s
        · refine mul_le_mul_of_nonneg_left ?_ hrp.le
          have hc' : 0 < c * g s := mul_pos hc (hrho_pos s hrp)
          have hih := ih hws' as has hc'
          have hG_eq : G s = foldExpect ws (fun x => avgCoin as (fun y => indIoc L δ (c * g s * x * y))) := by
            dsimp only [G]; congr 1; ext x; congr 1; ext y; congr 1; ring
          rw [hG_eq]
          exact hih
        · have hr0 : rho s = 0 := le_antisymm (not_lt.1 hrp) (hrho0 s)
          rw [hr0, zero_mul, zero_mul]
      calc ∑' s, rho s * G s
          ≤ ∑' s, rho s * B0 := Summable.tsum_le_tsum hpt hsum_rho (hrho1.summable.mul_right B0)
        _ = B0 := by rw [tsum_mul_right, hrho1.tsum_eq, one_mul]
    -- Bound the `nu` term using IH with `g s :: as`!
    have hnu_le : ∑' s : ℕ, nu s * ((1 / 2 : ℝ) * G 1 + (1 / 2 : ℝ) * G s) ≤ B1 := by
      -- First prove foldExpect is linear: (1/2) * G 1 + (1/2) * G s = foldExpect ws (avgCoin (g s :: as) ...)
      have hlin : ∀ (ws' : List (ℕ → ℝ)), (∀ w' ∈ ws', ∀ s, 0 ≤ w' s) → (∀ w' ∈ ws', HasSum w' 1) →
          ∀ (f1 f2 : ℝ → ℝ), (∀ x, 0 ≤ f1 x) → (∀ x, f1 x ≤ 1) → (∀ x, 0 ≤ f2 x) → (∀ x, f2 x ≤ 1) →
          (1 / 2 : ℝ) * foldExpect ws' f1 + (1 / 2 : ℝ) * foldExpect ws' f2 =
            foldExpect ws' (fun x => (1 / 2 : ℝ) * f1 x + (1 / 2 : ℝ) * f2 x) := by
        intro ws' hnn' hsum'
        induction ws' with
        | nil => intro f1 f2 _ _ _ _; rfl
        | cons u us ihu =>
          intro f1 f2 hf10 hf11 hf20 hf21
          simp only [foldExpect]
          have hu_nn := hnn' u (List.mem_cons_self ..)
          have hu_sum := hsum' u (List.mem_cons_self ..)
          have hus_nn := fun w' hw' => hnn' w' (List.mem_cons_of_mem u hw')
          have hus_sum := fun w' hw' => hsum' w' (List.mem_cons_of_mem u hw')
          have hs1 : Summable (fun s => u s * foldExpect us (fun x => f1 (g s * x))) :=
            Summable.of_nonneg_of_le
              (fun s => mul_nonneg (hu_nn s) (foldExpect_nonneg us hus_nn (fun x => hf10 _)))
              (fun s => by
                have hle := foldExpect_le_one us hus_nn hus_sum (fun x => hf10 (g s * x)) (fun x => hf11 (g s * x))
                calc u s * foldExpect us (fun x => f1 (g s * x)) ≤ u s * 1 := mul_le_mul_of_nonneg_left hle (hu_nn s)
                  _ = u s := mul_one _) hu_sum.summable
          have hs2 : Summable (fun s => u s * foldExpect us (fun x => f2 (g s * x))) :=
            Summable.of_nonneg_of_le
              (fun s => mul_nonneg (hu_nn s) (foldExpect_nonneg us hus_nn (fun x => hf20 _)))
              (fun s => by
                have hle := foldExpect_le_one us hus_nn hus_sum (fun x => hf20 (g s * x)) (fun x => hf21 (g s * x))
                calc u s * foldExpect us (fun x => f2 (g s * x)) ≤ u s * 1 := mul_le_mul_of_nonneg_left hle (hu_nn s)
                  _ = u s := mul_one _) hu_sum.summable
          rw [← tsum_mul_left, ← tsum_mul_left, ← Summable.tsum_add (hs1.mul_left _) (hs2.mul_left _)]
          congr 1; ext s
          have hsub := ihu hus_nn hus_sum (fun x => f1 (g s * x)) (fun x => f2 (g s * x))
            (fun x => hf10 _) (fun x => hf11 _) (fun x => hf20 _) (fun x => hf21 _)
          calc (1 / 2 : ℝ) * (u s * foldExpect us (fun x => f1 (g s * x))) +
                (1 / 2 : ℝ) * (u s * foldExpect us (fun x => f2 (g s * x)))
              = u s * ((1 / 2 : ℝ) * foldExpect us (fun x => f1 (g s * x)) +
                (1 / 2 : ℝ) * foldExpect us (fun x => f2 (g s * x))) := by ring
            _ = u s * foldExpect us (fun x => (1 / 2 : ℝ) * f1 (g s * x) + (1 / 2 : ℝ) * f2 (g s * x)) := by rw [hsub]
      have hpt : ∀ s, nu s * ((1 / 2 : ℝ) * G 1 + (1 / 2 : ℝ) * G s) ≤ nu s * B1 := by
        intro s
        by_cases hnp : 0 < nu s
        · refine mul_le_mul_of_nonneg_left ?_ hnp.le
          have hlin_s := hlin ws hws_nn hws_sum
            (fun x => avgCoin as (fun y => indIoc L δ (c * (g 1 * x) * y)))
            (fun x => avgCoin as (fun y => indIoc L δ (c * (g s * x) * y)))
            (fun x => avgCoin_nonneg as (fun y => indIoc_nonneg ..))
            (fun x => avgCoin_le_one as (fun y => indIoc_le_one ..))
            (fun x => avgCoin_nonneg as (fun y => indIoc_nonneg ..))
            (fun x => avgCoin_le_one as (fun y => indIoc_le_one ..))
          rw [show (1 / 2 : ℝ) * G 1 + (1 / 2 : ℝ) * G s =
              foldExpect ws (fun x => avgCoin (g s :: as) (fun y => indIoc L δ (c * x * y))) from by
            dsimp only [G]
            rw [hlin_s]
            congr 1; ext x
            simp only [avgCoin, g_one, one_mul]
            congr 1; congr 1; congr 1; ext y; congr 1; ring]
          have has' : ∀ a ∈ g s :: as, 1 + δ < a := by
            intro a ha; rcases List.mem_cons.1 ha with rfl | h
            · exact hnu_gt s hnp
            · exact has a h
          simpa only [List.length_cons] using ih hws' (g s :: as) has' hc
        · have hn0 : nu s = 0 := le_antisymm (not_lt.1 hnp) (hnu0 s)
          rw [hn0, zero_mul, zero_mul]
      have hsum_lhs : Summable (fun s => nu s * ((1 / 2 : ℝ) * G 1 + (1 / 2 : ℝ) * G s)) :=
        Summable.of_nonneg_of_le
          (fun s => mul_nonneg (hnu0 s) (by linarith [hG0 1, hG0 s]))
          (fun s => by
            have h1 : (1 / 2 : ℝ) * G 1 + (1 / 2 : ℝ) * G s ≤ 1 := by linarith [hG1 1, hG1 s]
            calc nu s * _ ≤ nu s * 1 := mul_le_mul_of_nonneg_left h1 (hnu0 s)
              _ = nu s := mul_one _)
          hnu1.summable
      calc ∑' s, nu s * ((1 / 2 : ℝ) * G 1 + (1 / 2 : ℝ) * G s)
          ≤ ∑' s, nu s * B1 := Summable.tsum_le_tsum hpt hsum_lhs (hnu1.summable.mul_right B1)
        _ = B1 := by rw [tsum_mul_right, hnu1.tsum_eq, one_mul]
    have hcomb : (1 / 10 : ℝ) * (∑' s, nu s * ((1 / 2 : ℝ) * G 1 + (1 / 2 : ℝ) * G s)) +
        (9 / 10 : ℝ) * (∑' s, rho s * G s) ≤ (9 / 10 : ℝ) * B0 + (1 / 10 : ℝ) * B1 := by
      linarith
    refine hcomb.trans ?_
    have hstep := binom_step ws.length (1 / 10 : ℝ) (fun j => 1 / Real.sqrt (((as.length + j : ℕ) : ℝ) + 1))
    have h910 : (1 : ℝ) - 1 / 10 = 9 / 10 := by norm_num
    rw [h910] at hstep
    simp only [List.length_cons]
    have hB0_eq : B0 = ∑ j ∈ Finset.range (ws.length + 1),
        (ws.length.choose j : ℝ) * (1 / 10 : ℝ) ^ j * (9 / 10 : ℝ) ^ (ws.length - j) *
          (1 / Real.sqrt (((as.length + j : ℕ) : ℝ) + 1)) := by
      refine Finset.sum_congr rfl fun j _ => by ring
    have hB1_eq : B1 = ∑ j ∈ Finset.range (ws.length + 1),
        (ws.length.choose j : ℝ) * (1 / 10 : ℝ) ^ j * (9 / 10 : ℝ) ^ (ws.length - j) *
          (1 / Real.sqrt (((as.length + (j + 1) : ℕ) : ℝ) + 1)) := by
      refine Finset.sum_congr rfl fun j _ => by
        rw [show (as.length + 1) + j = as.length + (j + 1) by omega]; ring
    have hrhs_eq : ∑ j ∈ Finset.range (ws.length + 2),
        ((ws.length + 1).choose j : ℝ) * (1 / 10 : ℝ) ^ j * (9 / 10 : ℝ) ^ (ws.length + 1 - j) /
          Real.sqrt (((as.length + j : ℕ) : ℝ) + 1) =
        ∑ j ∈ Finset.range (ws.length + 2),
        ((ws.length + 1).choose j : ℝ) * (1 / 10 : ℝ) ^ j * (9 / 10 : ℝ) ^ (ws.length + 1 - j) *
          (1 / Real.sqrt (((as.length + j : ℕ) : ℝ) + 1)) := by
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hB0_eq, hB1_eq, hrhs_eq, hstep]

/-- Each prime block `I` (`p ≥ 3`, `p ≤ y0`, `∑ 1/p ∈ [1/2, 1]`) satisfies `HasBlockDecomp (1/(2*y0)) (muSet I)`. -/
lemma muSet_hasBlockDecomp {I : Finset ℕ} {y0 : ℕ} (hy0 : 3 ≤ y0)
    (hI_p : ∀ p ∈ I, p.Prime ∧ 3 ≤ p ∧ p ≤ y0)
    (hI_lo : (1 / 2 : ℝ) ≤ ∑ p ∈ I, (1 / (p : ℝ)))
    (hI_hi : (∑ p ∈ I, (1 / (p : ℝ))) ≤ 1) :
    HasBlockDecomp (1 / (2 * (y0 : ℝ))) (muSet I) := by
  have hI_prime : ∀ p ∈ I, p.Prime := fun p hp => (hI_p p hp).1
  have hsum_w : HasSum (muSet I) 1 := hasSum_muSet I hI_prime
  have hw_nn : ∀ s, 0 ≤ muSet I s := muSet_nonneg I hI_prime
  -- Lower bound w 1 = ∏_{p ∈ I} (1 - 1/p) ≥ exp(-2) ≥ 1/10 ≥ 1/20
  have hw1_ge : (1 / 10 : ℝ) ≤ muSet I 1 := by
    have h1 : muSet I 1 = rhoSet I := by
      unfold muSet; rw [if_pos (isSmoothOn_one I), Nat.cast_one, div_one]
    rw [h1, rhoSet]
    have hprod_ge : Real.exp (-2 * ∑ p ∈ I, (1 / (p : ℝ))) ≤ ∏ p ∈ I, (1 - 1 / (p : ℝ)) := by
      rw [Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) (fun p hp => ?_)
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hI_p p hp).2.1
      have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
      have h1 : Real.exp (-2 * (1 / (p : ℝ))) = (Real.exp (2 / (p : ℝ)))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [h1]
      have h2 : 1 + 2 / (p : ℝ) ≤ Real.exp (2 / (p : ℝ)) := by
        linarith [Real.add_one_le_exp (2 / (p : ℝ))]
      have h4 : (1 - 1 / (p : ℝ)) * (1 + 2 / (p : ℝ)) ≥ 1 := by
        have : (1 - 1 / (p : ℝ)) * (1 + 2 / (p : ℝ)) - 1 = (1 / (p : ℝ)) * (1 - 2 / (p : ℝ)) := by ring
        have h2p : 2 / (p : ℝ) ≤ 1 := by rw [div_le_one hp0]; linarith
        nlinarith [div_pos one_pos hp0]
      have hinv : (Real.exp (2 / (p : ℝ)))⁻¹ ≤ (1 + 2 / (p : ℝ))⁻¹ :=
        inv_anti₀ (by positivity) h2
      have hle_inv : (1 + 2 / (p : ℝ))⁻¹ ≤ 1 - 1 / (p : ℝ) := by
        rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith
      linarith
    have hexp_ge : (1 / 10 : ℝ) ≤ Real.exp (-2) := by
      rw [Real.exp_neg]
      have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have he2 : Real.exp 2 ≤ 9 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 10)]
      have := inv_anti₀ (Real.exp_pos 2) he2
      linarith
    have hexp_mono : Real.exp (-2) ≤ Real.exp (-2 * ∑ p ∈ I, (1 / (p : ℝ))) :=
      Real.exp_le_exp.2 (by linarith)
    linarith
  -- Total mass on single primes p ∈ I: Q = ∑_{p ∈ I} muSet I p = muSet I 1 * ∑_{p ∈ I} 1/p ≥ 1/20
  set Q : ℝ := ∑ p ∈ I, muSet I p
  have hQ_eq : Q = muSet I 1 * ∑ p ∈ I, (1 / (p : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_sm : isSmoothOn I p := by
      refine ⟨(hI_prime p hp).pos, fun q hq hdvd => ?_⟩
      rwa [(Nat.prime_dvd_prime_iff_eq hq (hI_prime p hp)).1 hdvd]
    have h1 : muSet I 1 = rhoSet I := by
      unfold muSet; rw [if_pos (isSmoothOn_one I), Nat.cast_one, div_one]
    unfold muSet
    rw [if_pos hp_sm, if_pos (isSmoothOn_one I), Nat.cast_one, div_one]
    ring
  have hQ_ge : (1 / 20 : ℝ) ≤ Q := by rw [hQ_eq]; nlinarith
  have hQ_pos : 0 < Q := by linarith
  have h1_not_I : (1 : ℕ) ∉ I := fun h => (hI_prime 1 h).ne_one rfl
  let nu : ℕ → ℝ := fun s => if s ∈ I then muSet I s / Q else 0
  let rho : ℕ → ℝ := fun s =>
    (muSet I s - (1 / 20 : ℝ) * (if s = 1 then 1 else 0) - (1 / 20 : ℝ) * nu s) / (9 / 10 : ℝ)
  refine ⟨nu, rho, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s; dsimp only [nu]; split_ifs
    · exact div_nonneg (hw_nn s) hQ_pos.le
    · exact le_refl 0
  · have hfin : HasSum nu (∑ s ∈ I, nu s) :=
      hasSum_sum_of_ne_finset_zero (fun s hs => by simp [nu, hs])
    have hsum_nu : ∑ s ∈ I, nu s = 1 := by
      have heq : ∑ s ∈ I, nu s = (∑ s ∈ I, muSet I s) / Q := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun s hs => by simp [nu, hs]
      rw [heq, div_self hQ_pos.ne']
    rwa [hsum_nu] at hfin
  · intro s hs
    dsimp only [nu] at hs
    split_ifs at hs with hsI
    · have ⟨hp, _, hpy0⟩ := hI_p s hsI
      rw [g_prime_pow_one hp]
      have hspos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.2 hp.pos
      have hy0pos : (0 : ℝ) < (y0 : ℝ) := by exact_mod_cast (by omega : 0 < y0)
      have hsy0 : (s : ℝ) ≤ (y0 : ℝ) := by exact_mod_cast hpy0
      have : ((s : ℝ) + 1) / (s : ℝ) = 1 + 1 / (s : ℝ) := by field_simp [hspos.ne']
      rw [this]
      have h1 : 1 / (y0 : ℝ) ≤ 1 / (s : ℝ) := one_div_le_one_div_of_le hspos hsy0
      have h2 : 1 / (2 * (y0 : ℝ)) < 1 / (y0 : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) hy0pos]; linarith
      linarith
    · linarith
  · intro s
    dsimp only [rho]
    apply div_nonneg _ (by norm_num)
    by_cases hs1 : s = 1
    · subst hs1
      simp only [↓reduceIte, mul_one, nu, h1_not_I, mul_zero, sub_zero]
      linarith
    · by_cases hsI : s ∈ I
      · simp only [hs1, ↓reduceIte, mul_zero, sub_zero, nu, hsI]
        have h1 : (1 / 20 : ℝ) * (muSet I s / Q) ≤ muSet I s := by
          rw [show (1 / 20 : ℝ) * (muSet I s / Q) = muSet I s * ((1 / 20) / Q) by ring]
          have hle1 : (1 / 20 : ℝ) / Q ≤ 1 := (div_le_one hQ_pos).2 hQ_ge
          nlinarith [hw_nn s]
        linarith
      · simp only [hs1, ↓reduceIte, mul_zero, sub_zero, nu, hsI]
        exact hw_nn s
  · have h1 : HasSum (fun s : ℕ => (1 / 20 : ℝ) * (if s = 1 then (1 : ℝ) else 0)) (1 / 20) := by
      simpa using (hasSum_ite_eq 1 (1 : ℝ)).mul_left (1 / 20 : ℝ)
    have hnu_sum : HasSum nu 1 := by
      have hfin : HasSum nu (∑ s ∈ I, nu s) :=
        hasSum_sum_of_ne_finset_zero (fun s hs => by simp [nu, hs])
      have hsum_nu : ∑ s ∈ I, nu s = 1 := by
        have heq : ∑ s ∈ I, nu s = (∑ s ∈ I, muSet I s) / Q := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun s hs => by simp [nu, hs]
        rw [heq, div_self hQ_pos.ne']
      rwa [hsum_nu] at hfin
    have h2 : HasSum (fun s : ℕ => (1 / 20 : ℝ) * nu s) (1 / 20) := by
      simpa using hnu_sum.mul_left (1 / 20 : ℝ)
    have hnum := (hsum_w.sub h1).sub h2
    have hdiv := hnum.div_const (9 / 10 : ℝ)
    have hval : (1 - (1 / 20 : ℝ) - 1 / 20) / (9 / 10 : ℝ) = 1 := by norm_num
    rw [hval] at hdiv
    exact hdiv
  · intro s hs
    have hw_pos : 0 < muSet I s := by
      by_contra hle
      have hw0 : muSet I s = 0 := le_antisymm (not_lt.1 hle) (hw_nn s)
      have hnu0' : 0 ≤ nu s := by dsimp only [nu]; split_ifs; exact div_nonneg (hw_nn s) hQ_pos.le; exact le_refl 0
      have hd0' : (0 : ℝ) ≤ if s = 1 then 1 else 0 := by split_ifs <;> norm_num
      have : rho s ≤ 0 := by
        dsimp only [rho]
        apply div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)
      linarith
    have hsm : isSmoothOn I s := by
      by_contra hnot
      have : muSet I s = 0 := by simp [muSet, hnot]
      linarith
    linarith [g_ge_one hsm.1]
  · intro s
    dsimp only [rho]
    ring

/-- Relating `foldExpect` over `K` disjoint prime blocks to `muSet` on their union. -/
lemma muSet_biUnion_eq_foldExpect {K : ℕ} (I : Fin K → Finset ℕ)
    (hI_p : ∀ r, ∀ p ∈ I r, p.Prime)
    (hI_disj : Pairwise (fun r1 r2 => Disjoint (I r1) (I r2)))
    {f : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    ∑' s : ℕ, muSet (Finset.univ.biUnion I) s * f (g s) =
      foldExpect (List.ofFn (fun r => muSet (I r))) f := by
  induction K generalizing f with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.biUnion_empty, List.ofFn_zero, foldExpect]
    have h1 : (fun s : ℕ => muSet ∅ s * f (g s)) = fun s => if s = 1 then f 1 else 0 := by
      ext s
      unfold muSet
      by_cases hsm : isSmoothOn ∅ s
      · have hs1 : s = 1 := by
          by_contra hne
          obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
          exact Finset.notMem_empty p (hsm.2 p hp hdvd)
        subst hs1; rw [if_pos hsm]; simp [rhoSet, g_one]
      · rw [if_neg hsm, zero_mul]
        by_cases hs1 : s = 1
        · subst hs1; exact absurd (isSmoothOn_one ∅) hsm
        · rw [if_neg hs1]
    rw [h1, tsum_ite_eq]
  | succ K ih =>
    let I0 := I 0
    let Irest : Fin K → Finset ℕ := fun r => I r.succ
    have hunion : Finset.univ.biUnion I = I0 ∪ Finset.univ.biUnion Irest := by
      ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨r, hr⟩
        refine Fin.cases ?_ ?_ r hr
        · intro h; exact Or.inl h
        · intro r' h; exact Or.inr ⟨r', h⟩
      · rintro (h | ⟨r', h⟩)
        · exact ⟨0, h⟩
        · exact ⟨r'.succ, h⟩
    have hdisj0 : Disjoint I0 (Finset.univ.biUnion Irest) := by
      rw [Finset.disjoint_biUnion_right]
      intro r _
      exact hI_disj (Fin.succ_ne_zero r).symm
    have hrest_p : ∀ p ∈ Finset.univ.biUnion Irest, p.Prime := by
      intro p hp
      rcases Finset.mem_biUnion.1 hp with ⟨r, _, hpr⟩
      exact hI_p r.succ p hpr
    rw [hunion, muSet_union_tsum (hI_p 0) hrest_p hdisj0 (C := 1)
      (fun s => hf0 (g s)) (fun s => hf1 (g s)), List.ofFn_succ, foldExpect]
    congr 1; ext s1
    by_cases hs1 : isSmoothOn I0 s1
    · congr 1
      have heq_inner : ∑' s2 : ℕ, muSet (Finset.univ.biUnion Irest) s2 * f (g (s1 * s2)) =
          ∑' s2 : ℕ, muSet (Finset.univ.biUnion Irest) s2 * f (g s1 * g s2) := by
        congr 1; ext s2
        by_cases hs2 : isSmoothOn (Finset.univ.biUnion Irest) s2
        · rw [g_mul (isSmoothOn_coprime hdisj0 hs1 hs2)]
        · simp [muSet, hs2]
      rw [heq_inner]
      exact ih Irest (fun r => hI_p r.succ)
        (fun r1 r2 hne => hI_disj (fun h => hne (Fin.succ_injective _ h)))
        (fun x => hf0 (g s1 * x)) (fun x => hf1 (g s1 * x))
    · have h0 : muSet (I 0) s1 = 0 := by unfold muSet; exact if_neg hs1
      rw [h0, zero_mul, zero_mul]

/-- Anti-concentration: for every `η > 0`, there exist `y0 ≥ 3` and `δ > 0` such that for ALL `y ≥ y0`,
    `μ_y {s | 2/(1+δ) < g s < 2} < η`. -/
lemma anti_concentration_near_two {η : ℝ} (hη : 0 < η) :
    ∃ y0 : ℕ, ∃ δ : ℝ, 3 ≤ y0 ∧ 0 < δ ∧
      ∀ y : ℕ, y0 ≤ y →
        (∑' s : ℕ, if 2 / (1 + δ) < g s ∧ g s < 2 then mu y s else 0) < η := by
  -- Pick K so that 40 / K + 1 / √(K/20 + 1) < η
  obtain ⟨K0, hK0⟩ := exists_nat_gt (max (80 / η) (80 / (η ^ 2)))
  let K := max K0 1
  have hK1 : 1 ≤ K := le_max_right K0 1
  have hKr : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hK1
  have hK_gt1 : 80 / η < (K : ℝ) :=
    lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hK0 (by exact_mod_cast le_max_left K0 1))
  have hK_gt2 : 80 / (η ^ 2) < (K : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hK0 (by exact_mod_cast le_max_left K0 1))
  have h40 : 40 / (K : ℝ) < η / 2 := by
    rw [div_lt_iff₀ hKr]
    have := (div_lt_iff₀ hη).1 hK_gt1
    linarith
  have hsqrt : 1 / Real.sqrt ((K : ℝ) / 20 + 1) < η / 2 := by
    have hsq : 4 / (η ^ 2) < (K : ℝ) / 20 + 1 := by
      have := (div_lt_iff₀ (sq_pos_of_pos hη)).1 hK_gt2
      rw [div_lt_iff₀ (sq_pos_of_pos hη)]
      nlinarith
    have hlt_sq : (2 / η) ^ 2 < (Real.sqrt ((K : ℝ) / 20 + 1)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), div_pow]; norm_num; linarith
    have hlt : 2 / η < Real.sqrt ((K : ℝ) / 20 + 1) := by
      nlinarith [Real.sqrt_nonneg ((K : ℝ) / 20 + 1), div_pos (by norm_num : (0 : ℝ) < 2) hη]
    rw [div_lt_iff₀ (Real.sqrt_pos.2 (by positivity))]
    have := (div_lt_iff₀ hη).1 hlt
    linarith
  obtain ⟨I, hI_p, hI_disj, hI_sum⟩ := exists_prime_blocks K
  let y0 := max 3 ((Finset.univ.biUnion I).sup id)
  have hy0_3 : 3 ≤ y0 := le_max_left 3 _
  let δ : ℝ := 1 / (2 * (y0 : ℝ))
  have hδ : 0 < δ := by
    have : (3 : ℝ) ≤ (y0 : ℝ) := by exact_mod_cast hy0_3
    positivity
  refine ⟨y0, δ, hy0_3, hδ, fun y hy => ?_⟩
  let S_blocks := Finset.univ.biUnion I
  have hsub : S_blocks ⊆ primesUpTo y := by
    intro p hp
    rcases Finset.mem_biUnion.1 hp with ⟨r, _, hpr⟩
    have hle : p ≤ (Finset.univ.biUnion I).sup id := Finset.le_sup (f := id) hp
    exact mem_primesUpTo.2 ⟨(hle.trans (le_max_right 3 _)).trans hy, (hI_p r p hpr).1⟩
  let S_rest := primesUpTo y \ S_blocks
  have hunion : primesUpTo y = S_rest ∪ S_blocks := by
    rw [Finset.union_comm]; exact (Finset.union_sdiff_of_subset hsub).symm
  have hdisj : Disjoint S_rest S_blocks := Finset.sdiff_disjoint
  have hrest_p : ∀ p ∈ S_rest, p.Prime := fun p hp => (mem_primesUpTo.1 (Finset.mem_sdiff.1 hp).1).2
  have hblocks_p : ∀ p ∈ S_blocks, p.Prime := fun p hp => by
    rcases Finset.mem_biUnion.1 hp with ⟨r, _, hpr⟩; exact (hI_p r p hpr).1
  have hpy : ∀ p ∈ primesUpTo y, p.Prime := fun p hp => (mem_primesUpTo.1 hp).2
  set L : ℝ := 2 / (1 + δ)
  have hL : 0 < L := by positivity
  have h1dL : (1 + δ) * L = 2 := by
    dsimp only [L]; field_simp [(by linarith : 1 + δ ≠ 0)]
  -- Bound indicator by indIoc L δ (g s)
  have hle_ind : (∑' s : ℕ, if 2 / (1 + δ) < g s ∧ g s < 2 then mu y s else 0) ≤
      ∑' s : ℕ, muSet (S_rest ∪ S_blocks) s * indIoc L δ (g s) := by
    have h1 : ∀ s, (if 2 / (1 + δ) < g s ∧ g s < 2 then mu y s else 0) ≤
        muSet (S_rest ∪ S_blocks) s * indIoc L δ (g s) := by
      intro s
      unfold mu
      rw [hunion]
      have hnn := muSet_nonneg (S_rest ∪ S_blocks) (by rw [← hunion]; exact hpy) s
      unfold indIoc
      rw [h1dL]
      split_ifs with h1 h2
      · rw [mul_one]
      · exfalso; exact h2 ⟨h1.1, h1.2.le⟩
      · rw [mul_one]; exact hnn
      · rw [mul_zero]
    refine Summable.tsum_le_tsum h1 ?_ (summable_muSet_mul_bounded (by rw [← hunion]; exact hpy)
      (C := 1) (fun s => indIoc_nonneg ..) (fun s => indIoc_le_one ..))
    refine Summable.of_nonneg_of_le
      (fun s => by split_ifs; exact muSet_nonneg _ hpy s; exact le_refl 0)
      (fun s => by split_ifs; exact le_refl _; exact muSet_nonneg _ hpy s)
      (summable_muSet _ hpy)
  -- Factor over S_rest ∪ S_blocks and apply foldExpect_le_binom + binom_chebyshev_sqrt!
  have hfac := muSet_union_tsum hrest_p hblocks_p hdisj (C := 1)
    (fun s => indIoc_nonneg L δ (g s)) (fun s => indIoc_le_one L δ (g s))
  rw [hfac] at hle_ind
  set B : ℝ := 40 / (K : ℝ) + 1 / Real.sqrt ((K : ℝ) / 20 + 1)
  have hinner_le : ∀ s1 : ℕ, isSmoothOn S_rest s1 →
      (∑' s2 : ℕ, muSet S_blocks s2 * indIoc L δ (g (s1 * s2))) ≤ B := by
    intro s1 hs1
    have hrewrite : ∑' s2 : ℕ, muSet S_blocks s2 * indIoc L δ (g (s1 * s2)) =
        ∑' s2 : ℕ, muSet S_blocks s2 * indIoc L δ (g s1 * g s2) := by
      congr 1; ext s2
      by_cases hs2 : isSmoothOn S_blocks s2
      · rw [g_mul (isSmoothOn_coprime hdisj hs1 hs2)]
      · simp [muSet, hs2]
    rw [hrewrite, muSet_biUnion_eq_foldExpect I (fun r p hp => (hI_p r p hp).1) hI_disj
      (fun x => indIoc_nonneg L δ (g s1 * x)) (fun x => indIoc_le_one L δ (g s1 * x))]
    have hdecomp : ∀ w ∈ List.ofFn (fun r => muSet (I r)), HasBlockDecomp δ w := by
      intro w hw
      rcases List.mem_ofFn.1 hw with ⟨r, rfl⟩
      refine muSet_hasBlockDecomp hy0_3 ?_ (hI_sum r).1 (hI_sum r).2
      intro p hp
      have hmem : p ∈ Finset.univ.biUnion I := Finset.mem_biUnion.2 ⟨r, Finset.mem_univ r, hp⟩
      exact ⟨(hI_p r p hp).1, (hI_p r p hp).2, (Finset.le_sup (f := id) hmem).trans (le_max_right 3 _)⟩
    have hc : 0 < g s1 := lt_of_lt_of_le zero_lt_one (g_ge_one hs1.1)
    have hbin := foldExpect_le_binom hL hδ (List.ofFn (fun r => muSet (I r))) hdecomp [] (by simp) hc
    simp only [avgCoin, mul_one, List.length_ofFn, List.length_nil, zero_add] at hbin
    exact hbin.trans (binom_chebyshev_sqrt K hK1)
  have houter : (∑' s1 : ℕ, muSet S_rest s1 * ∑' s2 : ℕ, muSet S_blocks s2 * indIoc L δ (g (s1 * s2))) ≤ B := by
    calc ∑' s1 : ℕ, muSet S_rest s1 * ∑' s2 : ℕ, muSet S_blocks s2 * indIoc L δ (g (s1 * s2))
        ≤ ∑' s1 : ℕ, muSet S_rest s1 * B := by
          refine Summable.tsum_le_tsum (fun s1 => ?_) ?_ ((summable_muSet S_rest hrest_p).mul_right B)
          · by_cases hs1 : isSmoothOn S_rest s1
            · exact mul_le_mul_of_nonneg_left (hinner_le s1 hs1) (muSet_nonneg S_rest hrest_p s1)
            · simp [muSet, hs1]
          · refine summable_muSet_mul_bounded hrest_p (C := 1)
              (fun s1 => tsum_nonneg (fun s2 => mul_nonneg (muSet_nonneg S_blocks hblocks_p s2) (indIoc_nonneg ..)))
              (fun s1 => by
                calc ∑' s2, muSet S_blocks s2 * indIoc L δ (g (s1 * s2))
                    ≤ ∑' s2, muSet S_blocks s2 := Summable.tsum_le_tsum
                      (fun s2 => by
                        calc muSet S_blocks s2 * indIoc L δ (g (s1 * s2))
                            ≤ muSet S_blocks s2 * 1 := mul_le_mul_of_nonneg_left (indIoc_le_one ..) (muSet_nonneg _ hblocks_p s2)
                          _ = muSet S_blocks s2 := mul_one _)
                      (summable_muSet_mul_bounded hblocks_p (C := 1) (fun _ => indIoc_nonneg ..) (fun _ => indIoc_le_one ..))
                      (summable_muSet S_blocks hblocks_p)
                  _ = 1 := tsum_muSet S_blocks hblocks_p)
      _ = B := by rw [tsum_mul_right, tsum_muSet S_rest hrest_p, one_mul]
  linarith

/-- Convergence of the natural density of bi-unitary abundant numbers to `d_lim`. -/
lemma tendsto_countAbundant :
    Filter.Tendsto (fun N : ℕ => (countAbundant N : ℝ) / (N : ℝ)) Filter.atTop (nhds d_lim) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Lower bound: pick y_lo with d_lim - ε/2 < d_ge y_lo
  have hex_lo : ∃ y_lo : ℕ, d_lim - ε / 2 < d_ge y_lo := by
    by_contra hall
    push Not at hall
    have hle : d_lim ≤ d_lim - ε / 2 := ciSup_le hall
    linarith
  obtain ⟨y_lo, hy_lo⟩ := hex_lo
  have hev_lo := eventually_d_ge_sub_lt_density y_lo (ε := ε / 2) (by linarith)
  -- Upper bound: anti-concentration + global Markov
  obtain ⟨y0, δ, hy0_3, hδ, hanti⟩ := anti_concentration_near_two (η := ε / 4) (by linarith)
  obtain ⟨y1, hy1⟩ := exists_nat_gt (4 / (ε * δ) + 1)
  let y := max y0 (max y1 2)
  have hy_ge_y0 : y0 ≤ y := le_max_left y0 _
  have hy_ge_2 : 2 ≤ y := (le_max_right y1 2).trans (le_max_right y0 _)
  have hanti_y := hanti y hy_ge_y0
  have hmarkov_bound : 1 / (δ * ((y : ℝ) - 1)) < ε / 4 := by
    have hy1_le : (y1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (le_max_left y1 2).trans (le_max_right y0 _)
    have hgt : 4 / (ε * δ) < (y : ℝ) - 1 := by linarith
    have hy1pos : 0 < (y : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy_ge_2
      linarith
    rw [div_lt_iff₀ (mul_pos hδ hy1pos)]
    have := (div_lt_iff₀ (mul_pos hε hδ)).1 hgt
    nlinarith
  have htend_ge := tendsto_density_smooth y (fun s => 2 ≤ g s)
  have htend_mid := tendsto_density_smooth y (fun s => 2 / (1 + δ) < g s ∧ g s < 2)
  have hev_ge := (Metric.tendsto_atTop.1 htend_ge) (ε / 4) (by linarith)
  have hev_mid := (Metric.tendsto_atTop.1 htend_mid) (ε / 4) (by linarith)
  rw [Filter.eventually_atTop] at hev_lo
  obtain ⟨N_lo, hN_lo⟩ := hev_lo
  refine ⟨max (max N_lo 1) (max hev_ge.choose hev_mid.choose), fun N hN => ?_⟩
  have hN1 : 1 ≤ N := (le_max_right N_lo 1).trans ((le_max_left _ _).trans hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hlo_N := hN_lo N ((le_max_left N_lo 1).trans ((le_max_left _ _).trans hN))
  have hge_N := hev_ge.choose_spec N ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
  have hmid_N := hev_mid.choose_spec N ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  rw [Real.dist_eq, abs_lt] at hge_N hmid_N ⊢
  -- Split {k ∈ Ico 1 N | 2 * k < usigma k} into 3 subsets
  have hsub3 : (Finset.Ico 1 N).filter (fun k => 2 * k < usigma k) ⊆
      ((Finset.Ico 1 N).filter (fun k => 2 ≤ g (smoothPart y k)) ∪
       (Finset.Ico 1 N).filter (fun k => 2 / (1 + δ) < g (smoothPart y k) ∧ g (smoothPart y k) < 2)) ∪
      (Finset.Ico 1 N).filter (fun k => 1 + δ < g (roughPart y k)) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union] at hk ⊢
    have hgk : 2 < g k := (two_lt_g_iff hk.1.1).2 hk.2
    rw [g_eq_smooth_mul_rough (y := y) hk.1.1] at hgk
    by_cases h1 : 2 ≤ g (smoothPart y k)
    · exact Or.inl (Or.inl ⟨hk.1, h1⟩)
    · push Not at h1
      by_cases h2 : 2 / (1 + δ) < g (smoothPart y k)
      · exact Or.inl (Or.inr ⟨hk.1, h2, h1⟩)
      · push Not at h2
        right
        refine ⟨hk.1, ?_⟩
        by_contra h3
        push Not at h3
        have h1d_pos : 0 < 1 + δ := by linarith
        have hprod : g (smoothPart y k) * g (roughPart y k) ≤ (2 / (1 + δ)) * (1 + δ) :=
          mul_le_mul h2 h3 (g_nonneg _) (by positivity)
        have : (2 / (1 + δ)) * (1 + δ) = 2 := div_mul_cancel₀ 2 h1d_pos.ne'
        linarith
  have hcard3 : countAbundant N ≤
      ((Finset.Ico 1 N).filter (fun k => 2 ≤ g (smoothPart y k))).card +
      ((Finset.Ico 1 N).filter (fun k => 2 / (1 + δ) < g (smoothPart y k) ∧ g (smoothPart y k) < 2)).card +
      ((Finset.Ico 1 N).filter (fun k => 1 + δ < g (roughPart y k))).card := by
    calc countAbundant N
        ≤ (((Finset.Ico 1 N).filter (fun k => 2 ≤ g (smoothPart y k)) ∪
            (Finset.Ico 1 N).filter (fun k => 2 / (1 + δ) < g (smoothPart y k) ∧ g (smoothPart y k) < 2)) ∪
           (Finset.Ico 1 N).filter (fun k => 1 + δ < g (roughPart y k))).card := Finset.card_le_card hsub3
      _ ≤ ((Finset.Ico 1 N).filter (fun k => 2 ≤ g (smoothPart y k)) ∪
           (Finset.Ico 1 N).filter (fun k => 2 / (1 + δ) < g (smoothPart y k) ∧ g (smoothPart y k) < 2)).card +
          ((Finset.Ico 1 N).filter (fun k => 1 + δ < g (roughPart y k))).card := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hreal3 : (countAbundant N : ℝ) / (N : ℝ) ≤
      (((Finset.Ico 1 N).filter (fun k => 2 ≤ g (smoothPart y k))).card : ℝ) / (N : ℝ) +
      (((Finset.Ico 1 N).filter (fun k => 2 / (1 + δ) < g (smoothPart y k) ∧ g (smoothPart y k) < 2)).card : ℝ) / (N : ℝ) +
      (((Finset.Ico 1 N).filter (fun k => 1 + δ < g (roughPart y k))).card : ℝ) / (N : ℝ) := by
    rw [← add_div, ← add_div]
    apply div_le_div_of_nonneg_right _ hNpos.le
    exact_mod_cast hcard3
  have hmk := global_markov_rough hy_ge_2 hN1 hδ
  have hdge_le : (∑' s : ℕ, if 2 ≤ g s then mu y s else 0) ≤ d_lim := d_ge_le_d_lim y
  constructor
  · linarith [hy_lo, hlo_N]
  · linarith [hreal3, hge_N.2, hmid_N.2, hanti_y, hmk, hmarkov_bound, hdge_le]

lemma tendsto_a_div_ten_pow :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (10 : ℝ) ^ n) Filter.atTop (nhds d_lim) := by
  have hpow : Filter.Tendsto (fun n : ℕ => (10 : ℕ) ^ n) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.2 (fun b => ⟨b, fun n hn => hn.trans (Nat.lt_pow_self (by omega : 1 < 10)).le⟩)
  have hcomp := tendsto_countAbundant.comp hpow
  refine hcomp.congr fun n => ?_
  simp [Function.comp, a_eq_countAbundant]

end Analytic

end UnitaryDensity
theorem OMA.solution : OMA.R_oeis_a302993_R1.H2 := ⟨_, UnitaryDensity.tendsto_a_div_ten_pow⟩
