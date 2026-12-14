import OMAStatements.S_mo_483769

open Filter Finset Nat ArithmeticFunction
open scoped BigOperators Topology
namespace OMA.S_mo_483769

lemma oma_powerful {s : ℕ} (hs : s ≠ 0) (hp : ∀ p ∈ s.primeFactors, 2 ≤ s.factorization p) :
    ∃ a b : ℕ, s = a ^ 2 * b ^ 3 := by
  let e := fun p => s.factorization p
  let a := ∏ p ∈ s.primeFactors, p ^ (e p / 2 - e p % 2)
  let b := ∏ p ∈ s.primeFactors, p ^ (e p % 2)
  refine ⟨a,b,?_⟩
  dsimp [a,b]
  rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  calc
    s = ∏ p ∈ s.primeFactors, p ^ e p := (Nat.prod_factorization_pow_eq_self hs).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro p h
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      have := hp p h
      dsimp [e]
      omega

noncomputable def omaCandidates (ε x : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (⌊x⌋₊ + 1)).filter fun n => n ∈ {n : ℕ |
    0 < n ∧ (n : ℝ) ≤ x ∧
    1 + ε < (cardFactors n : ℝ) / (cardDistinctFactors n : ℝ) ∧
    (∃ s q : ℕ, n = s * q ∧ Nat.Coprime s q ∧
      (∀ p ∈ s.primeFactors, 2 ≤ s.factorization p) ∧ Squarefree q ∧ q < s ∧ 1 < q)}

@[simp] lemma oma_mem_candidates {ε x : ℝ} {n : ℕ} :
    n ∈ omaCandidates ε x ↔
    0 < n ∧ (n : ℝ) ≤ x ∧
    1 + ε < (cardFactors n : ℝ) / (cardDistinctFactors n : ℝ) ∧
    (∃ s q : ℕ, n = s * q ∧ Nat.Coprime s q ∧
      (∀ p ∈ s.primeFactors, 2 ≤ s.factorization p) ∧ Squarefree q ∧ q < s ∧ 1 < q) := by
  classical
  simp only [omaCandidates, Finset.mem_filter, Finset.mem_range, Set.mem_ofPred_eq, Nat.lt_succ_iff]
  exact ⟨And.right, fun h => ⟨Nat.le_floor h.2.1,h⟩⟩

lemma oma_count_card (ε x : ℝ) : count ε x = (omaCandidates ε x).card := by
  rw [← Set.ncard_coe_finset]
  unfold count
  congr 1
  ext n
  exact oma_mem_candidates.symm

lemma oma_summable_weights (a b c : ℝ) (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) :
    Summable (fun t : ℕ × ℕ × ℕ => (t.1 : ℝ) ^ (-a) *
      ((t.2.1 : ℝ) ^ (-b) * (t.2.2 : ℝ) ^ (-c))) := by
  let w (r : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ (-r)
  have hs (r : ℝ) (hr : 1 < r) : Summable (w r) := Real.summable_nat_rpow.mpr (by linarith)
  have hw0 (r : ℝ) : 0 ≤ w r := fun n => Real.rpow_nonneg (by positivity) _
  let v (t : ℕ × ℕ) : ℝ := w b t.1 * w c t.2
  have hv : Summable v := Summable.mul_of_nonneg (hs b hb) (hs c hc) (hw0 b) (hw0 c)
  have hv0 : 0 ≤ v := fun t => mul_nonneg (hw0 b t.1) (hw0 c t.2)
  exact Summable.mul_of_nonneg (hs a ha) hv (hw0 a) hv0

set_option maxHeartbeats 1000000 in
lemma oma_upper (ε δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → (count ε x : ℝ) ≤ C * x ^ (3 / 4 + δ) := by
  classical
  let α : ℝ := 1 / 2 + δ
  let w : ℕ × ℕ × ℕ → ℝ := fun t => (t.1 : ℝ) ^ (-(2 * α)) *
    ((t.2.1 : ℝ) ^ (-(3 * α)) * (t.2.2 : ℝ) ^ (-(α + 1 / 2)))
  have hw0 (t) : 0 ≤ w t := by dsimp [w]; positivity
  have hw : Summable w := oma_summable_weights (2 * α) (3 * α) (α + 1/2)
    (by dsimp [α]; linarith) (by dsimp [α]; linarith) (by dsimp [α]; linarith)
  let W := ∑' t, w t
  have hW : 0 ≤ W := tsum_nonneg hw0
  refine ⟨W + 1, by positivity, ?_⟩
  intro x hx
  let S := omaCandidates ε x
  have hex (n : S) : ∃ t : ℕ × ℕ × ℕ,
      n.val = t.1 ^ 2 * t.2.1 ^ 3 * t.2.2 ∧ t.2.2 ^ 2 ≤ n.val := by
    obtain ⟨_, _, _, s, q, hnq, _, hp, _, hqs, _⟩ := oma_mem_candidates.mp n.property
    have hs0 : s ≠ 0 := by omega
    obtain ⟨a,b,hab⟩ := oma_powerful hs0 hp
    refine ⟨(a,b,q), by simp [hnq, hab], ?_⟩
    rw [hnq,pow_two]
    exact Nat.mul_le_mul_right q hqs.le
  choose f hf using hex
  have hfinj : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    rw [(hf i).1, (hf j).1, h]
  let T := S.attach.image f
  have hT : T.card = S.card := by simp [T, Finset.card_image_of_injective _ hfinj]
  have hbnd (t) (ht : t ∈ T) : 1 ≤ x ^ (3 / 4 + δ) * w t := by
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp ht
    have h := hf n
    have hn := oma_mem_candidates.mp n.property
    generalize f n = t at h ⊢
    rcases t with ⟨a,b,q⟩
    change n.val = a ^ 2 * b ^ 3 * q ∧ q ^ 2 ≤ n.val at h
    have hn0 := hn.1
    have ha : 0 < (a : ℝ) := by
      have : a ≠ 0 := by intro he; simp [he] at h; omega
      exact_mod_cast Nat.pos_of_ne_zero this
    have hb : 0 < (b : ℝ) := by
      have : b ≠ 0 := by intro he; simp [he] at h; omega
      exact_mod_cast Nat.pos_of_ne_zero this
    have hq : 0 < (q : ℝ) := by
      have : q ≠ 0 := by intro he; simp [he] at h; omega
      exact_mod_cast Nat.pos_of_ne_zero this
    have he : (n.val : ℝ) = (a : ℝ)^2 * (b : ℝ)^3 * (q : ℝ) := by exact_mod_cast h.1
    have hq2 : (q : ℝ)^2 ≤ x := (by exact_mod_cast h.2 : (q : ℝ)^2 ≤ (n.val : ℝ)).trans hn.2.1
    have hr : (q : ℝ) ^ (1/2 : ℝ) ≤ x ^ (1/4 : ℝ) := by
      have hh := Real.rpow_le_rpow (by positivity) hq2 (by norm_num : 0 ≤ (1/4 : ℝ))
      rw [← Real.rpow_natCast_mul hq.le] at hh
      norm_num at hh
      exact hh
    have hprod : (a : ℝ) ^ (2 * α) * ((b : ℝ) ^ (3 * α) * (q : ℝ) ^ (α + 1/2)) =
        (n.val : ℝ) ^ α * (q : ℝ) ^ (1/2 : ℝ) := by
      rw [he, Real.mul_rpow (by positivity) hq.le, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast_mul ha.le, ← Real.rpow_natCast_mul hb.le, Real.rpow_add hq]
      push_cast
      ring
    change 1 ≤ x ^ (3 / 4 + δ) * ((a : ℝ) ^ (-(2 * α)) *
      ((b : ℝ) ^ (-(3 * α)) * (q : ℝ) ^ (-(α + 1/2))))
    rw [Real.rpow_neg ha.le, Real.rpow_neg hb.le, Real.rpow_neg hq.le, ← mul_inv, ← mul_inv,
      hprod, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
    calc
      _ ≤ x ^ α * x ^ (1/4 : ℝ) := mul_le_mul (Real.rpow_le_rpow (by positivity) hn.2.1
          (by dsimp [α]; positivity)) hr (by positivity) (by positivity)
      _ = x ^ (3/4 + δ) := by rw [← Real.rpow_add (by linarith : 0 < x)]; congr 1; dsimp [α]; ring
  rw [oma_count_card, ← hT]
  calc
    (T.card : ℝ) = ∑ t ∈ T, (1 : ℝ) := by simp
    _ ≤ ∑ t ∈ T, x ^ (3 / 4 + δ) * w t := Finset.sum_le_sum hbnd
    _ = x ^ (3 / 4 + δ) * ∑ t ∈ T, w t := by rw [Finset.mul_sum]
    _ ≤ x ^ (3 / 4 + δ) * W := mul_le_mul_of_nonneg_left (hw.sum_le_tsum T (fun t _ => hw0 t)) (by positivity)
    _ ≤ (W + 1) * x ^ (3 / 4 + δ) := by nlinarith [Real.rpow_nonneg (by linarith : 0 ≤ x) (3/4+δ)]

lemma oma_event_power {r : ℝ} (hr : 0 < r) (C : ℝ) : ∀ᶠ x : ℝ in atTop, C ≤ x ^ r :=
  (tendsto_atTop.1 (tendsto_rpow_atTop hr)) C

lemma oma_prime_growth {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ∀ᶠ x : ℝ in atTop, 2 * x ^ r ≤ (⌊x⌋₊.primeCounting : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := (isLittleO_log_rpow_atTop (show 0 < 1 - r by linarith)).bound
    (show 0 < Real.log 2 / 8 by positivity)
  filter_upwards [hlog, eventually_ge_atTop (8 : ℝ)] with x hx hx8
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx1.le),
    abs_of_nonneg (by positivity)] at hx
  have hxpow : x ^ (1-r) ≤ x := by
    simpa using Real.rpow_le_rpow_of_exponent_le hx1.le (show 1-r ≤ 1 by linarith)
  have hxl : Real.log x ≤ Real.log 2 / 8 * x :=
    hx.trans (mul_le_mul_of_nonneg_left hxpow (by positivity))
  have hxl' : Real.log (x+2) ≤ Real.log 2 + Real.log x := by
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hx0.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  have hlarge : 2 * x ^ r * Real.log x ≤ Real.log 2 / 4 * x := calc
    _ ≤ 2 * x ^ r * (Real.log 2 / 8 * x ^ (1-r)) :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    _ = Real.log 2 / 4 * (x ^ r * x ^ (1-r)) := by ring
    _ = _ := by rw [← Real.rpow_add hx0, show r + (1-r) = 1 by ring, Real.rpow_one]
  apply le_trans _ (Chebyshev.pi_ge' hx1)
  apply (le_div_iff₀ (Real.log_pos hx1)).2
  nlinarith [mul_nonneg (show 0 ≤ x-8 by linarith) hlog2.le]

noncomputable def omaPrimeInterval (u v : ℝ) : Finset ℕ := ⌊v⌋₊.primesLE \ ⌊u⌋₊.primesLE

lemma oma_mem_primes {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (p : ℕ) :
    p ∈ omaPrimeInterval u v ↔ p.Prime ∧ u < (p : ℝ) ∧ (p : ℝ) ≤ v := by
  simp only [omaPrimeInterval, Finset.mem_sdiff, Nat.mem_primesLE, Nat.le_floor_iff hv,
    Nat.le_floor_iff hu, not_and]
  rw [← not_le]
  tauto

lemma oma_prime_interval_growth {a c b : ℝ} (ha : 0 ≤ a) (hac : a < c) (hcb : c < b) :
    ∀ᶠ x : ℝ in atTop, x ^ c ≤ ((omaPrimeInterval (x ^ a) (x ^ b)).card : ℝ) := by
  have hb : 0 < b := by linarith
  have hc : 0 < c := by linarith
  have hr : 0 < c / b := by positivity
  have hr' : c / b < 1 := (div_lt_one hb).2 hcb
  have hbig := (tendsto_rpow_atTop hb).eventually (oma_prime_growth hr hr')
  filter_upwards [hbig, oma_event_power (show 0 < c-a by linarith) 2,
    eventually_ge_atTop (1 : ℝ)] with x hx hxa hx1
  have hx0 : 0 < x := by linarith
  change 2 * (x ^ b) ^ (c/b) ≤ (⌊x ^ b⌋₊.primeCounting : ℝ) at hx
  rw [← Real.rpow_mul hx0.le, show b * (c/b) = c by field_simp] at hx
  have hsmall : (⌊x ^ a⌋₊.primesLE.card : ℝ) ≤ x ^ a + 1 := by
    have hsub : ⌊x ^ a⌋₊.primesLE ⊆ Finset.range (⌊x ^ a⌋₊ + 1) := by
      intro p hp
      have := (Nat.mem_primesLE.mp hp).1
      simp only [Finset.mem_range]
      omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    have hc' : (⌊x ^ a⌋₊.primesLE.card : ℝ) ≤ (⌊x ^ a⌋₊ : ℝ)+1 := by exact_mod_cast hcard
    linarith [Nat.floor_le (show 0 ≤ x ^ a by positivity)]
  have hsmall' : x ^ a + 1 ≤ x ^ c := by
    have hxge : 1 ≤ x ^ a := Real.one_le_rpow hx1 ha
    have hmul := mul_le_mul_of_nonneg_left hxa (show 0 ≤ x ^ a by positivity)
    rw [← Real.rpow_add hx0, show a+(c-a)=c by ring] at hmul
    linarith
  have hsub : ⌊x ^ a⌋₊.primesLE ⊆ ⌊x ^ b⌋₊.primesLE := by
    intro p hp
    obtain ⟨hp1,hp2⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hp1.trans (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))), hp2⟩
  have hadd : (omaPrimeInterval (x ^ a) (x ^ b)).card + ⌊x ^ a⌋₊.primesLE.card =
      ⌊x ^ b⌋₊.primeCounting := (Finset.card_sdiff_add_card_eq_card hsub).trans
        (Nat.primesLE_card_eq_primeCounting _)
  have hadd' : ((omaPrimeInterval (x ^ a) (x ^ b)).card : ℝ) + (⌊x ^ a⌋₊.primesLE.card : ℝ) =
      (⌊x ^ b⌋₊.primeCounting : ℝ) := by exact_mod_cast hadd
  linarith

lemma oma_prime_dvd_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ∣ q) : p = q :=
  ((hq.dvd_iff_eq hp.ne_one).1 h).symm

lemma oma_prime_coprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ≠ q) : p.Coprime q :=
  hp.coprime_iff_not_dvd.2 fun d => h (oma_prime_dvd_eq hp hq d)

lemma oma_family {ε : ℝ} {k p q : ℕ} (hk : 2 ≤ k) (hkε : 3 * (1 + ε) < (k : ℝ))
    (hp : p.Prime) (hq : q.Prime) (hp2 : 2 < p) (hpq : p < q) :
    1 + ε < (cardFactors (2 ^ k * p ^ 2 * q) : ℝ) / (cardDistinctFactors (2 ^ k * p ^ 2 * q) : ℝ) ∧
    (2 ^ k * p ^ 2).Coprime q ∧
    (∀ l ∈ (2 ^ k * p ^ 2).primeFactors, 2 ≤ (2 ^ k * p ^ 2).factorization l) ∧ Squarefree q := by
  have h2p := oma_prime_coprime Nat.prime_two hp (by omega)
  have h2q := oma_prime_coprime Nat.prime_two hq (by omega)
  have hpq' := oma_prime_coprime hp hq hpq.ne
  have hcp : (2 ^ k).Coprime (p ^ 2) := h2p.pow k 2
  have hcq : (2 ^ k * p ^ 2).Coprime q := (h2q.pow_left k).mul_left (hpq'.pow_left 2)
  have h2nz : (2 ^ k : ℕ) ≠ 0 := by positivity
  have hpnz : p ^ 2 ≠ 0 := pow_ne_zero _ hp.ne_zero
  refine ⟨?_, hcq, ?_, (Nat.prime_iff.mp hq).squarefree⟩
  · rw [cardFactors_mul (mul_ne_zero h2nz hpnz) hq.ne_zero, cardFactors_mul h2nz hpnz,
      cardFactors_apply_prime_pow Nat.prime_two, cardFactors_apply_prime_pow hp, cardFactors_apply_prime hq,
      cardDistinctFactors_mul hcq, cardDistinctFactors_mul hcp,
      cardDistinctFactors_apply_prime_pow Nat.prime_two (by omega : k ≠ 0),
      cardDistinctFactors_apply_prime_pow hp (by decide : (2 : ℕ) ≠ 0), cardDistinctFactors_apply_prime hq]
    push_cast
    apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 3)).2
    linarith
  · intro l hl
    have hl' := Nat.prime_of_mem_primeFactors hl
    have hld : l ∣ 2 ^ k * p ^ 2 := Nat.dvd_of_mem_primeFactors hl
    rw [Nat.factorization_mul h2nz hpnz, Nat.factorization_pow, Nat.factorization_pow,
      Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, nsmul_eq_mul, nsmul_eq_mul]
    rcases hl'.dvd_mul.mp hld with h | h
    · have he := oma_prime_dvd_eq hl' Nat.prime_two (hl'.dvd_of_dvd_pow h)
      subst l
      rw [Nat.prime_two.factorization_self]
      norm_num
      omega
    · have he := oma_prime_dvd_eq hl' hp (hl'.dvd_of_dvd_pow h)
      subst l
      rw [hp.factorization_self]
      norm_num

lemma oma_family_inj {k : ℕ} {u v : ℕ × ℕ} {B : ℝ}
    (hu : u.1.Prime ∧ 2 < u.1 ∧ (u.1 : ℝ) ≤ B ∧ B < (u.2 : ℝ))
    (hv : v.1.Prime ∧ 2 < v.1 ∧ (v.1 : ℝ) ≤ B ∧ B < (v.2 : ℝ) ∧ v.2.Prime)
    (h : 2 ^ k * u.1 ^ 2 * u.2 = 2 ^ k * v.1 ^ 2 * v.2) : u = v := by
  have hd : u.1 ∣ 2 ^ k * u.1 ^ 2 * u.2 := by
    use 2 ^ k * u.1 * u.2
    ring
  rw [h] at hd
  rcases hu.1.dvd_mul.mp hd with hd | hd
  · rcases hu.1.dvd_mul.mp hd with hd | hd
    · have he := oma_prime_dvd_eq hu.1 Nat.prime_two (hu.1.dvd_of_dvd_pow hd)
      omega
    · have he := oma_prime_dvd_eq hu.1 hv.1 (hu.1.dvd_of_dvd_pow hd)
      apply Prod.ext he
      rw [he] at h
      exact Nat.eq_of_mul_eq_mul_left (by have := hv.1.pos; positivity) h
  · have he := oma_prime_dvd_eq hu.1 hv.2.2.2.2 hd
    have h' : (u.1 : ℝ) = (v.2 : ℝ) := by exact_mod_cast he
    linarith [hu.2.2.1, hv.2.2.2.1]

lemma oma_lower (ε δ : ℝ) (hd : 0 < δ) (hd' : δ < 1/20) :
    ∀ᶠ x : ℝ in atTop, x ^ (3 / 4 - 3 * δ) ≤ (count ε x : ℝ) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max (3 * (1 + ε)) (2 : ℝ))
  have hk2 : 2 ≤ k := by exact_mod_cast ((le_max_right _ _).trans hk.le : (2 : ℝ) ≤ (k : ℝ))
  have hkε := (le_max_left _ _).trans_lt hk
  have hP := oma_prime_interval_growth (a := 1/4-δ) (c := 1/4-δ/2) (b := 1/4)
    (by linarith) (by linarith) (by linarith)
  have hQ := oma_prime_interval_growth (a := 1/4) (c := 1/2-5/2*δ) (b := 1/2-2*δ)
    (by norm_num) (by linarith) (by linarith)
  filter_upwards [hP, hQ, eventually_ge_atTop (2 : ℝ),
    oma_event_power (show 0 < 1/4-δ by linarith) 2,
    oma_event_power (show 0 < 2*δ by linarith) ((2 : ℝ)^k)] with x hP hQ hx ha hkx
  have hx0 : 0 < x := by linarith
  let P := omaPrimeInterval (x ^ (1/4-δ)) (x ^ (1/4 : ℝ))
  let Q := omaPrimeInterval (x ^ (1/4 : ℝ)) (x ^ (1/2-2*δ))
  have hprops {u : ℕ × ℕ} (hu : u ∈ P ×ˢ Q) :
      u.1.Prime ∧ 2 < u.1 ∧ (u.1 : ℝ) ≤ x ^ (1/4 : ℝ) ∧
      x ^ (1/4 : ℝ) < (u.2 : ℝ) ∧ u.2.Prime := by
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp hu
    obtain ⟨hp, hp', hp''⟩ := (oma_mem_primes (by positivity) (by positivity) _).1 hp
    obtain ⟨hq, hq', _⟩ := (oma_mem_primes (by positivity) (by positivity) _).1 hq
    exact ⟨hp, by exact_mod_cast ha.trans_lt hp', hp'', hq', hq⟩
  let f : ℕ × ℕ → ℕ := fun u => 2 ^ k * u.1 ^ 2 * u.2
  have hcard : (P ×ˢ Q).card ≤ (omaCandidates ε x).card := by
    apply Finset.card_le_card_of_injOn f
    · intro u hu
      change u ∈ P ×ˢ Q at hu
      obtain ⟨hp, hp2, hpb, hqb, hq⟩ := hprops hu
      have hpq : u.1 < u.2 := by exact_mod_cast hpb.trans_lt hqb
      obtain ⟨hpu, hqu⟩ := Finset.mem_product.mp hu
      have hlu := ((oma_mem_primes (by positivity) (by positivity) _).1 hpu).2.1
      have hqu' := ((oma_mem_primes (by positivity) (by positivity) _).1 hqu).2.2
      have hpsq : (u.1 : ℝ)^2 ≤ x ^ (1/2 : ℝ) := by
        rw [show (1/2 : ℝ) = (1/4 : ℝ) * (2 : ℕ) by norm_num, Real.rpow_mul_natCast hx0.le]
        exact pow_le_pow_left₀ (by positivity) hpb 2
      have hpsq' : x ^ (1/2-2*δ) < (u.1 : ℝ)^2 := by
        rw [show 1/2-2*δ = (1/4-δ) * (2 : ℕ) by push_cast; ring,
          Real.rpow_mul_natCast hx0.le]
        exact pow_lt_pow_left₀ hlu (by positivity) (by decide)
      have htwo : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      have hqs : u.2 < 2 ^ k * u.1 ^ 2 := by
        exact_mod_cast (hqu'.trans_lt (hpsq'.trans_le (le_mul_of_one_le_left (by positivity) htwo)))
      have hbound : (f u : ℝ) ≤ x := by
        dsimp [f]; push_cast
        calc
          _ ≤ x ^ (2*δ) * x ^ (1/2 : ℝ) * x ^ (1/2-2*δ) := by gcongr
          _ = x := by rw [← Real.rpow_add hx0, ← Real.rpow_add hx0,
            show 2*δ + 1/2 + (1/2-2*δ) = 1 by ring, Real.rpow_one]
      obtain ⟨hr, hcop, hpow, hsq⟩ := oma_family hk2 hkε hp hq hp2 hpq
      change f u ∈ omaCandidates ε x
      exact oma_mem_candidates.mpr ⟨by dsimp [f]; have := hp.pos; have := hq.pos; positivity,
        hbound, hr, _, _, rfl, hcop, hpow, hsq, hqs, hq.one_lt⟩
    · intro u hu v hv huv
      obtain ⟨hp, hp2, hb, hqb, _⟩ := hprops hu
      exact oma_family_inj ⟨hp,hp2,hb,hqb⟩ (hprops hv) huv
  have hs : (x ^ (1/4-δ/2)) * (x ^ (1/2-5/2*δ)) ≤ (P.card : ℝ) * (Q.card : ℝ) :=
    mul_le_mul hP hQ (by positivity) (by positivity)
  rw [← Real.rpow_add hx0, show 1/4-δ/2+(1/2-5/2*δ) = 3/4-3*δ by ring, ← Nat.cast_mul,
    ← Finset.card_product] at hs
  rw [oma_count_card]
  exact hs.trans (by exact_mod_cast hcard)

end OMA.S_mo_483769

open OMA.S_mo_483769

theorem OMA.solution : type_of% @OMA.S_mo_483769.main := by
  intro ε hε
  apply Metric.tendsto_nhds.2
  intro η hη
  let δ := min (η / 5) (1 / 100 : ℝ)
  have hd' : δ ≤ η / 5 := min_le_left _ _
  have hd'' : δ ≤ 1 / 100 := min_le_right _ _
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  obtain ⟨C, hC, hupper⟩ := oma_upper ε δ hd
  filter_upwards [oma_lower ε δ hd (by linarith), oma_event_power hd C,
    eventually_ge_atTop (2 : ℝ)] with x hlo hCx hx
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hlo' : 3/4-3*δ ≤ Real.log (count ε x : ℝ) / Real.log x := by
    have hh := Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hlo
    rw [Real.log_rpow hx0] at hh
    exact (le_div_iff₀ hlog).2 hh
  have hhi : (count ε x : ℝ) ≤ x ^ (3/4+2*δ) := calc
    _ ≤ C * x ^ (3/4+δ) := hupper x (by linarith)
    _ ≤ x ^ δ * x ^ (3/4+δ) := mul_le_mul_of_nonneg_right hCx (by positivity)
    _ = _ := by rw [← Real.rpow_add hx0]; congr 1; ring
  have hhi' : Real.log (count ε x : ℝ) / Real.log x ≤ 3/4+2*δ := by
    have hh := Real.log_le_log ((Real.rpow_pos_of_pos hx0 _).trans_le hlo) hhi
    rw [Real.log_rpow hx0] at hh
    exact (div_le_iff₀ hlog).2 hh
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩
