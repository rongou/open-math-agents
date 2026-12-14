import OMAStatements.S_oeis_a285655
import Mathlib.NumberTheory.SumPrimeReciprocals

open Filter Finset OMA.S_oeis_a285655

namespace OMA.A285655Proof

def rich (m : ℕ) : Prop := 6 ≤ m.primeFactors.card

instance (m : ℕ) : Decidable (rich m) := inferInstanceAs (Decidable (6 ≤ m.primeFactors.card))

def sparse (N : ℕ) : ℕ := ((range N).filter fun j => ¬ rich (j+1)).card

lemma huge_prime_sum (B : ℝ) : ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime) ∧
    B < ∑ p ∈ P, (1 : ℝ) / p := by
  classical
  by_contra! h
  apply not_summable_one_div_on_primes
  refine summable_of_sum_le (c := B) (fun p => ?_) (fun P => ?_)
  · by_cases hp : p.Prime <;> simp [Set.indicator, hp]
  · calc
      _ = ∑ p ∈ P.filter Nat.Prime, (1 : ℝ) / p := by simp only [sum_filter, Set.indicator, Set.mem_ofPred_eq]
      _ ≤ B := h _ (fun p hp => (mem_filter.mp hp).2)

lemma div_lower (N p : ℕ) (hp : 0 < p) : (N : ℝ) / p - 1 ≤ (N / p : ℕ) := by
  have he : (N / p : ℕ) * p + N % p = N := by
    rw [Nat.mul_comm (N / p), Nat.div_add_mod]
  have he' : ((N / p : ℕ) : ℝ) * p + (N % p : ℕ) = N := by exact_mod_cast he
  have hl : ((N % p : ℕ) : ℝ) < p := by exact_mod_cast Nat.mod_lt N hp
  have hp' : (0 : ℝ) < p := by positivity
  apply sub_le_iff_le_add.mpr
  apply (div_le_iff₀ hp').2
  nlinarith

lemma moment_estimate (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (N : ℕ) :
    let f := fun (p j : ℕ) => if p ∣ j + 1 then (1 : ℝ) else 0
    let M := ∑ p ∈ P, (1 : ℝ) / p
    ∑ j ∈ range N, ((∑ p ∈ P, f p j) - M)^2 ≤ (N : ℝ) * M + 2 * M * P.card := by
  classical
  dsimp only
  let f := fun (p j : ℕ) => if p ∣ j + 1 then (1 : ℝ) else 0
  let r := fun p : ℕ => (1 : ℝ) / p
  let M := ∑ p ∈ P, r p
  let X := fun j => ∑ p ∈ P, f p j
  change ∑ j ∈ range N, (X j - M)^2 ≤ (N : ℝ) * M + 2 * M * P.card
  have hcount (p : ℕ) : ∑ j ∈ range N, f p j = (N / p : ℕ) := by
    change (∑ j ∈ range N, if p ∣ j + 1 then (1 : ℝ) else 0) = _
    rw [sum_boole, Nat.card_multiples]
  have hM : 0 ≤ M := sum_nonneg (fun _ _ => by dsimp [r]; positivity)
  have hfirst : (N : ℝ) * M - P.card ≤ ∑ j ∈ range N, X j := by
    dsimp only [X]
    rw [sum_comm]
    simp_rw [hcount]
    calc
      (N : ℝ) * M - P.card = ∑ p ∈ P, ((N : ℝ) / p - 1) := by
        simp [M, r, sum_sub_distrib, mul_sum, div_eq_mul_inv]
      _ ≤ _ := sum_le_sum fun p hp => div_lower N p (hP p hp).pos
  have hpair (p q : ℕ) (hp : p ∈ P) (hq : q ∈ P) :
      ∑ j ∈ range N, f p j * f q j ≤ (N : ℝ) * (r p * r q) + (if p = q then (N : ℝ) * r p else 0) := by
    by_cases he : p = q
    · subst q
      have hf (j : ℕ) : f p j * f p j = f p j := by by_cases hh : p ∣ j+1 <;> simp [f, hh]
      simp only [hf, hcount]
      calc
        ((N / p : ℕ) : ℝ) ≤ (N : ℝ) * r p := by simpa [r, div_eq_mul_inv] using (Nat.cast_div_le (α := ℝ) (m := N) (n := p))
        _ ≤ _ := le_add_of_nonneg_left (by dsimp [r]; positivity)
    · have hc : p.Coprime q := (hP p hp).coprime_iff_not_dvd.mpr fun hd =>
        he ((Nat.prime_dvd_prime_iff_eq (hP p hp) (hP q hq)).1 hd)
      have hf (j : ℕ) : f p j * f q j = f (p*q) j := by
        have hh : p*q ∣ j+1 ↔ p ∣ j+1 ∧ q ∣ j+1 :=
          ⟨fun h => ⟨dvd_trans (dvd_mul_right p q) h, dvd_trans (dvd_mul_left q p) h⟩,
           fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
        by_cases h₁ : p ∣ j+1 <;> by_cases h₂ : q ∣ j+1 <;> simp [f, hh, h₁, h₂]
      simp only [hf, hcount, if_neg he, add_zero]
      simpa [r, Nat.cast_mul, div_eq_mul_inv, mul_inv_rev, mul_comm, mul_left_comm] using
        (Nat.cast_div_le (α := ℝ) (m := N) (n := p*q))
  have hsecond : ∑ j ∈ range N, X j ^ 2 ≤ (N : ℝ) * (M^2 + M) := by
    have hh (j : ℕ) : X j ^ 2 = ∑ p ∈ P, ∑ q ∈ P, f p j * f q j := by
      dsimp only [X]
      rw [pow_two, sum_mul]
      simp only [mul_sum]
    simp only [hh]
    rw [sum_comm]
    simp_rw [sum_comm (s := range N)]
    calc
      _ ≤ ∑ p ∈ P, ∑ q ∈ P, ((N : ℝ) * (r p * r q) + (if p = q then (N : ℝ) * r p else 0)) :=
        sum_le_sum fun p hp => sum_le_sum fun q hq => hpair p q hp hq
      _ = ∑ p ∈ P, ((N : ℝ) * r p * M + (N : ℝ) * r p) := by
        apply sum_congr rfl
        intro p hp
        rw [sum_add_distrib]
        simp only [← mul_assoc, ← mul_sum, M]
        simp [hp]
      _ = _ := by rw [sum_add_distrib, ← sum_mul, ← mul_sum, pow_two, mul_add]; ring
  have hexp (j : ℕ) : (X j - M)^2 = X j ^ 2 - 2 * M * X j + M^2 := by ring
  simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  simp only [sum_const, card_range, nsmul_eq_mul]
  have hm := mul_le_mul_of_nonneg_left hfirst (show 0 ≤ 2 * M by positivity)
  linarith

lemma sparse_bound (e : ℝ) (he : 0 < e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, (sparse N : ℝ) ≤ e * N + C := by
  classical
  obtain ⟨P, hP, hlarge⟩ := huge_prime_sum (max 12 (4 / e))
  let M := ∑ p ∈ P, (1 : ℝ) / p
  have hk : 12 < M := lt_of_le_of_lt (le_max_left _ _) hlarge
  have hM : 0 < M := lt_trans (by norm_num) hk
  have heM : 4 / e < M := lt_of_le_of_lt (le_max_right _ _) hlarge
  let B := M^2 / 4
  have hB : 0 < B := by dsimp [B]; positivity
  have hcoeff : M ≤ e * B := by
    have h := (div_lt_iff₀ he).mp heM
    dsimp [B]
    nlinarith [mul_pos hM (show 0 < M * e - 4 by linarith)]
  refine ⟨2 * M * P.card / B, by positivity, fun N => ?_⟩
  let X := fun j : ℕ => ∑ p ∈ P, if p ∣ j + 1 then (1 : ℝ) else 0
  have hm : ∑ j ∈ range N, (X j - M)^2 ≤ (N : ℝ) * M + 2 * M * P.card := moment_estimate P hP N
  have hbad (j : ℕ) (hj : ¬ rich (j+1)) : B ≤ (X j - M)^2 := by
    have hcard : (P.filter fun p => p ∣ j+1).card ≤ 6 := by
      apply le_trans (card_le_card ?_) (Nat.le_of_lt (Nat.lt_of_not_ge hj))
      intro p hp
      obtain ⟨hpP, hpd⟩ := mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨hP p hpP, hpd, by omega⟩
    have hx : X j ≤ 6 := by
      dsimp only [X]
      rw [sum_boole]
      exact_mod_cast hcard
    dsimp [B]
    nlinarith [mul_nonneg (show 0 ≤ M - X j - M/2 by linarith) (show 0 ≤ M - X j + M/2 by linarith)]
  have hsum : (sparse N : ℝ) * B ≤ ∑ j ∈ range N, (X j - M)^2 := by
    let S := (range N).filter fun j => ¬ rich (j+1)
    calc
      _ = ∑ j ∈ S, B := by simp [S, sparse, nsmul_eq_mul]
      _ ≤ ∑ j ∈ S, (X j - M)^2 := sum_le_sum fun j hj => hbad j (mem_filter.mp hj).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ => sq_nonneg _)
  have hmul : (sparse N : ℝ) * B ≤ (e * N + 2 * M * P.card / B) * B := by
    calc
      (sparse N : ℝ) * B ≤ _ := hsum
      _ ≤ _ := hm
      _ ≤ (e * N + 2 * M * P.card / B) * B := by
        rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hB)]
        have hh := mul_le_mul_of_nonneg_left hcoeff (show (0 : ℝ) ≤ N by positivity)
        linarith
  simpa only [mul_div_cancel_right₀ _ (ne_of_gt hB)] using (le_div_iff₀ hB).2 hmul

def goodPool (N : ℕ) : Finset ℕ := (range N).filter fun j => rich (j+1)

lemma goodPool_count (N : ℕ) : (goodPool N).card + sparse N = N := by
  simpa only [goodPool, sparse, card_range] using
    (card_filter_add_card_filter_not (s := range N) (fun j => rich (j+1)))

lemma rich_mul {a b : ℕ} (hb : 0 < a*b) (ha : rich a ∨ rich b) : rich (a*b) := by
  rcases ha with h | h
  · exact h.trans (card_le_card (Nat.primeFactors_mono (dvd_mul_right a b) hb.ne'))
  · exact h.trans (card_le_card (Nat.primeFactors_mono (dvd_mul_left b a) hb.ne'))

def pool (b : ℕ → ℕ) (n : ℕ) : Set ℕ :=
  {m | 0 < m ∧ (∀ i ≤ n, b i ≠ m) ∧ rich (b n * m)}

def Rule (b : ℕ → ℕ) : Prop := b 0 = 1 ∧ ∀ n, IsLeast (pool b n) (b (n+1))

lemma shift_rule {a : ℕ → ℕ} (ha : IsA285655 a) : Rule (fun n => a (n+1)) := by
  refine ⟨ha.1, fun n => ?_⟩
  have hs := ha.2 (n+1+1) (by omega)
  have hpool : pool (fun i => a (i+1)) n =
      {m : ℕ | 0 < m ∧ (∀ k : ℕ, 1 ≤ k → k < n+1+1 → a k ≠ m) ∧
        6 ≤ (a (n+1+1-1) * m).primeFactors.card} := by
    ext m
    simp only [pool, Set.mem_setOf_eq, Nat.add_sub_cancel, rich]
    constructor
    · rintro ⟨hp, hu, hr⟩
      refine ⟨hp, fun k hk hk' => ?_, hr⟩
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      exact hu i (by omega)
    · rintro ⟨hp, hu, hr⟩
      exact ⟨hp, fun i hi => hu (i+1) (by omega) (by omega), hr⟩
  rw [hpool]
  exact hs

lemma greedy_pos {b : ℕ → ℕ} (hb : Rule b) (n : ℕ) : 0 < b n := by
  cases n with
  | zero => rw [hb.1]; exact Nat.zero_lt_one
  | succ n => exact (hb.2 n).1.1

lemma greedy_injective {b : ℕ → ℕ} (hb : Rule b) : Function.Injective b := by
  have hlt (i j : ℕ) (hij : i < j) : b i ≠ b j := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    exact (hb.2 j).1.2.1 i (by omega)
  intro i j he
  rcases lt_trichotomy i j with h | rfl | h
  · exact ((hlt i j h) he).elim
  · rfl
  · exact ((hlt j i h) he.symm).elim

lemma greedy_upper {b : ℕ → ℕ} (hb : Rule b) (n : ℕ) : b n ≤ n+1 + sparse (b n) := by
  cases n with
  | zero => rw [hb.1]; omega
  | succ n =>
    have hgood : (goodPool (b (n+1))).card ≤ ((range (n+2)).image b).card := by
      apply card_le_card_of_injOn (· + 1)
      · intro j hj
        have hj' : j ∈ goodPool (b (n+1)) := hj
        obtain ⟨hjlt, hjr⟩ := mem_filter.mp hj'
        have hjle : j+1 ≤ b (n+1) := Nat.succ_le_of_lt (mem_range.mp hjlt)
        change j+1 ∈ (range (n+2)).image b
        by_cases he : j+1 = b (n+1)
        · exact mem_image.mpr ⟨n+1, mem_range.mpr (by omega), he.symm⟩
        · by_contra hn
          have hu (i : ℕ) (hi : i ≤ n) : b i ≠ j+1 := by
            intro hi'
            exact hn (mem_image.mpr ⟨i, mem_range.mpr (by omega), hi'⟩)
          have hp : 0 < j+1 := by omega
          have hmul := rich_mul (Nat.mul_pos (greedy_pos hb n) hp) (Or.inr hjr)
          have hh := (hb.2 n).2 (show j+1 ∈ pool b n from ⟨hp, hu, hmul⟩)
          exact he (le_antisymm hjle hh)
      · intro i _ j _ hij
        change i+1 = j+1 at hij
        omega
    have hc : ((range (n+2)).image b).card ≤ n+2 := by
      simpa only [card_range] using (card_image_le (s := range (n+2)) (f := b))
    have hsum := goodPool_count (b (n+1))
    omega

lemma greedy_lower {b : ℕ → ℕ} (hb : Rule b) (n N : ℕ)
    (hN : ∀ i < n, b i ≤ N) : n ≤ b n + sparse N := by
  let G := (range n).filter fun i => rich (b i)
  let B := (range n).filter fun i => ¬ rich (b i)
  have hsum : G.card + B.card = n := by
    simpa only [G, B, card_range] using
      (card_filter_add_card_filter_not (s := range n) (fun i => rich (b i)))
  have hinj := greedy_injective hb
  have hp := greedy_pos hb
  have hG : G.card ≤ b n := by
    rw [← card_range (b n)]
    apply card_le_card_of_injOn (fun i => b (i+1)-1)
    · intro i hi
      have hi' : i ∈ G := hi
      obtain ⟨hiN, hr⟩ := mem_filter.mp hi'
      have hiN' := mem_range.mp hiN
      have hle : b (i+1) ≤ b n := by
        apply (hb.2 i).2
        refine ⟨hp n, fun j hj he => ?_, rich_mul (Nat.mul_pos (hp i) (hp n)) (Or.inl hr)⟩
        have := hinj he
        omega
      change b (i+1)-1 ∈ range (b n)
      simp only [mem_range]
      have := hp (i+1)
      omega
    · intro i _ j _ hij
      change b (i+1)-1 = b (j+1)-1 at hij
      have hi := hp (i+1)
      have hj := hp (j+1)
      have := hinj (show b (i+1) = b (j+1) by omega)
      omega
  have hB : B.card ≤ sparse N := by
    unfold sparse
    apply card_le_card_of_injOn (fun i => b i - 1)
    · intro i hi
      have hi' : i ∈ B := hi
      obtain ⟨hiN, hr⟩ := mem_filter.mp hi'
      have hb' := hN i (mem_range.mp hiN)
      have hpi := hp i
      change b i - 1 ∈ (range N).filter (fun j => ¬ rich (j+1))
      rw [mem_filter, mem_range, show b i - 1 + 1 = b i by omega]
      exact ⟨by omega, hr⟩
    · intro i _ j _ hij
      change b i - 1 = b j - 1 at hij
      have hi := hp i
      have hj := hp j
      exact hinj (by omega)
  omega

end OMA.A285655Proof

open OMA.A285655Proof

set_option maxHeartbeats 500000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a285655.main := by
  intro a ha
  let b := fun n : ℕ => a (n+1)
  have hb : Rule b := shift_rule ha
  have hup (n : ℕ) : (b n : ℝ) ≤ (n : ℝ) + 1 + sparse (b n) := by
    exact_mod_cast greedy_upper hb n
  obtain ⟨C₀, hC₀, hc⟩ := sparse_bound (1/2) (by norm_num)
  obtain ⟨A, hA⟩ := exists_nat_gt (2 + 2*C₀)
  have Apos : (0 : ℝ) < A := by linarith
  have crude (n : ℕ) : (b n : ℝ) ≤ (A : ℝ) * ((n : ℝ)+1) := by
    calc
      _ ≤ 2 * ((n : ℝ)+1) + 2*C₀ := by linarith [hup n, hc (b n)]
      _ ≤ (2 + 2*C₀) * ((n : ℝ)+1) := by
        nlinarith [mul_nonneg hC₀ (show (0 : ℝ) ≤ n by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_right hA.le (by positivity)
  have hlow (n : ℕ) : (n : ℝ) ≤ (b n : ℝ) + sparse (A*(n+1)) := by
    have hl := greedy_lower hb n (A*(n+1)) (fun i hi => by
      have hi' : (i : ℝ) ≤ n := by exact_mod_cast hi.le
      have hh : (A : ℝ) * ((i : ℝ)+1) ≤ (A : ℝ) * ((n : ℝ)+1) :=
        mul_le_mul_of_nonneg_left (by linarith) Apos.le
      exact_mod_cast (crude i).trans hh)
    exact_mod_cast hl
  apply Asymptotics.isEquivalent_of_tendsto_one
  rw [Metric.tendsto_atTop]
  intro δ hδ
  let e := δ / (2 * (A : ℝ))
  have he : 0 < e := by dsimp [e]; positivity
  have heA : e * (A : ℝ) = δ/2 := by
    dsimp only [e]
    field_simp [ne_of_gt Apos]
  obtain ⟨C, _, hd⟩ := sparse_bound e he
  obtain ⟨T, hT⟩ := exists_nat_gt ((C+1)/(δ/2))
  refine ⟨max T 1, fun j hj => ?_⟩
  have hj1 : 1 ≤ j := (le_max_right T 1).trans hj
  have hjT : T ≤ j := (le_max_left T 1).trans hj
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hn' : (T : ℝ) ≤ (n : ℝ)+1 := by exact_mod_cast hjT
  have ht : C+1 < δ/2 * ((n : ℝ)+1) := by
    have ht := (div_lt_iff₀ (show 0 < δ / 2 by positivity)).mp hT
    have hh := mul_le_mul_of_nonneg_left hn' (show 0 ≤ δ/2 by positivity)
    linarith
  have upper : (b n : ℝ) ≤ (n : ℝ)+1 + (δ/2)*((n : ℝ)+1)+C := by
    have hh := mul_le_mul_of_nonneg_left (crude n) he.le
    rw [← mul_assoc, heA] at hh
    linarith [hup n, hd (b n)]
  have lower : (n : ℝ) ≤ (b n : ℝ) + (δ/2)*((n : ℝ)+1)+C := by
    have hs := hd (A*(n+1))
    push_cast at hs
    rw [← mul_assoc, heA] at hs
    linarith [hlow n]
  change dist ((b n : ℝ) / ((n+1 : ℕ) : ℝ)) 1 < δ
  rw [Nat.cast_add, Nat.cast_one, Real.dist_eq, abs_lt]
  have hpos : 0 < (n : ℝ)+1 := by positivity
  constructor
  · have h : 1-δ < (b n : ℝ) / ((n : ℝ)+1) := (lt_div_iff₀ hpos).2 (by linarith)
    linarith
  · have h : (b n : ℝ) / ((n : ℝ)+1) < 1+δ := (div_lt_iff₀ hpos).2 (by linarith)
    linarith
