import OMAStatements.S_oeis_a377157

namespace OMA.S_oeis_a377157

open Finset

abbrev Rule (b : ℕ → ℕ) := ∀ n : ℕ, 3 < n →
  IsLeast {m : ℕ | 0 < m ∧ (∀ i : ℕ, 0 < i → i < n → b i ≠ m) ∧
    Ok m (b (n - 1)) (b (n - 2))} (b n)

lemma gcd_gt {p x y : ℕ} (hp : 1 < p) (hx : p ∣ x) (hy : p ∣ y) (hy0 : 0 < y) :
    1 < Nat.gcd x y :=
  hp.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hy0) (Nat.dvd_gcd hx hy))

lemma next_least (l : List ℕ) (hu : 1 < l.headD 0) (hv : 1 < (l.drop 1).headD 0) :
    IsLeast {x : ℕ | 0 < x ∧ x ∉ l ∧ Ok x (l.headD 0) ((l.drop 1).headD 0)} (next l) := by
  classical
  let u := l.headD 0
  let v := (l.drop 1).headD 0
  let M := u * v * (l.sum + 1)
  have hu0 : 0 < u := by change 1 < u at hu; omega
  have hv0 : 0 < v := by change 1 < v at hv; omega
  have hM : l.sum < M := by
    have hp : 0 < u * v := Nat.mul_pos hu0 hv0
    have hle := Nat.mul_le_mul_right (l.sum + 1) (show 1 ≤ u * v by omega)
    simp only [one_mul] at hle
    exact lt_of_lt_of_le (by omega) hle
  have hud : u ∣ M := by dsimp [M]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hvd : v ∣ M := by dsimp [M]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hs : ({x : ℕ | 0 < x ∧ x ∉ l ∧ Ok x u v} : Set ℕ).Nonempty := by
    by_cases h : u.Prime ∨ v.Prime
    · refine ⟨M+1, by omega, fun e => ?_, ?_⟩
      · exact (not_le_of_gt (show l.sum < M+1 by omega)) (List.le_sum_of_mem e)
      · exact ⟨fun _ => (Nat.add_coprime_iff_right hud).2 (Nat.coprime_one_left _),
          fun _ => (Nat.add_coprime_iff_right hvd).2 (Nat.coprime_one_left _),
          fun hu' hv' => (h.elim hu' hv').elim⟩
    · refine ⟨M, by omega, fun e => (not_le_of_gt hM) (List.le_sum_of_mem e), ?_⟩
      exact ⟨fun hp => (h (.inl hp)).elim, fun hp => (h (.inr hp)).elim,
        fun _ _ => ⟨gcd_gt hu hud dvd_rfl hu0, gcd_gt hv hvd dvd_rfl hv0⟩⟩
  have h := hs.isLeast_natFind
  change IsLeast _ (sInf _)
  rw [h.csInf_eq]
  exact h

lemma terms_one (k : ℕ) : 1 ∈ terms k := by
  induction k with
  | zero => simp [terms]
  | succ k ih => exact List.mem_cons_of_mem _ ih

lemma terms_heads (k : ℕ) : 1 < (terms k).headD 0 ∧ 1 < ((terms k).drop 1).headD 0 := by
  induction k with
  | zero => norm_num [terms]
  | succ k ih =>
    have hn := (next_least (terms k) ih.1 ih.2).1
    change 0 < next (terms k) ∧ next (terms k) ∉ terms k ∧ _ at hn
    have hne : next (terms k) ≠ 1 := fun h => hn.2.1 (h.symm ▸ terms_one k)
    exact ⟨by have := hn.1; change 1 < next (terms k); omega, ih.1⟩

lemma a_step (k : ℕ) : a (k+4) = next (terms k) := by
  rw [a, if_neg (by omega), show k+4-3 = k+1 by omega]
  rfl

lemma first_head (k : ℕ) : (terms k).headD 0 = a (k+3) := by
  cases k with
  | zero => rfl
  | succ k => exact (a_step k).symm

lemma second_head (k : ℕ) : ((terms k).drop 1).headD 0 = a (k+2) := by
  cases k with
  | zero => rfl
  | succ k => exact first_head k

lemma terms_mem (k m : ℕ) : m ∈ terms k ↔ ∃ i : ℕ, 0 < i ∧ i ≤ k+3 ∧ a i = m := by
  induction k with
  | zero =>
    constructor
    · simp only [terms, List.mem_cons, List.not_mem_nil, or_false]
      rintro (rfl | rfl | rfl)
      · exact ⟨3, by omega, by omega, rfl⟩
      · exact ⟨2, by omega, by omega, rfl⟩
      · exact ⟨1, by omega, by omega, rfl⟩
    · rintro ⟨i, hi, hi3, rfl⟩
      rw [a, if_pos hi3]
      simp only [terms, List.mem_cons, List.not_mem_nil, or_false]
      omega
  | succ k ih =>
    rw [terms, List.mem_cons, ih, ← a_step]
    constructor
    · rintro (he | ⟨i, hi, hi', he⟩)
      · exact ⟨k+4, by omega, by omega, he.symm⟩
      · exact ⟨i, hi, by omega, he⟩
    · rintro ⟨i, hi, hi', he⟩
      by_cases h : i ≤ k+3
      · exact Or.inr ⟨i, hi, h, he⟩
      · have hi4 : i = k+4 := by omega
        exact Or.inl ((hi4 ▸ he).symm)

lemma a_rule : Rule a := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k+4 := ⟨n-4, by omega⟩
  have h := next_least (terms k) (terms_heads k).1 (terms_heads k).2
  rw [first_head, second_head, ← a_step] at h
  have eq (m : ℕ) : m ∉ terms k ↔ ∀ i : ℕ, 0 < i → i < k+4 → a i ≠ m := by
    rw [terms_mem]
    constructor
    · exact fun hn i hi hi' e => hn ⟨i, hi, by omega, e⟩
    · rintro hn ⟨i, hi, hi', e⟩
      exact hn i hi (by omega) e
  simpa only [eq, show ∀ k : ℕ, k+4-1 = k+3 by omega,
    show ∀ k : ℕ, k+4-2 = k+2 by omega] using h

lemma pos_inj {b : ℕ → ℕ} (h : ∀ n : ℕ, 0 < n → n ≤ 3 → b n = n)
    (r : Rule b) : (∀ n, 0 < n → 0 < b n) ∧ Set.InjOn b (Set.Ioi 0) := by
  constructor
  · intro n hn
    by_cases h3 : n ≤ 3
    · simpa [h n hn h3] using hn
    · exact (r n (by omega)).1.1
  · have aux : ∀ i j, 0 < i → i < j → b i ≠ b j := by
      intro i j hi hij
      by_cases h3 : j ≤ 3
      · rw [h i hi (by omega), h j (by omega) h3]
        omega
      · exact (r j (by omega)).1.2.1 i hi hij
    intro i hi j hj e
    have hi' : 0 < i := hi
    have hj' : 0 < j := hj
    obtain hij | hij | hij := lt_trichotomy i j
    · exact (aux i j hi' hij e).elim
    · exact hij
    · exact (aux j i hj' hij e.symm).elim

lemma escape {b : ℕ → ℕ} (inj : Set.InjOn b (Set.Ioi 0)) (m : ℕ)
    (pos : ∀ n, 0 < n → 0 < b n) : ∃ N, ∀ n, N < n → m < b n := by
  induction m with
  | zero => exact ⟨0, pos⟩
  | succ m ih =>
    obtain ⟨N, hN⟩ := ih
    by_cases hex : ∃ i, 0 < i ∧ b i = m + 1
    · obtain ⟨i, hi, ei⟩ := hex
      refine ⟨max N i, fun n hn => ?_⟩
      have hn' : 0 < n := by omega
      have hne : b n ≠ m + 1 := fun e => by
        have : n = i := inj hn' hi (e.trans ei.symm)
        omega
      have := hN n (by omega)
      omega
    · refine ⟨N, fun n hn => ?_⟩
      have := hN n hn
      have hne : b n ≠ m + 1 := fun e => hex ⟨n, by omega, e⟩
      omega

lemma of_cofinal {b : ℕ → ℕ} (r : Rule b)
    (pos : ∀ n, 0 < n → 0 < b n) (inj : Set.InjOn b (Set.Ioi 0))
    (hp : ∀ N, ∃ n, N < n ∧ Nat.Prime (b n)) :
    Set.SurjOn b (Set.Ioi 0) (Set.Ioi 0) := by
  intro m hm
  have hm' : 0 < m := hm
  by_contra ha
  have hnew : ∀ i, 0 < i → b i ≠ m := fun i hi e => ha ⟨i, hi, e⟩
  obtain ⟨N, hN⟩ := escape inj m pos
  obtain ⟨n, hn, hp'⟩ := hp (N + 3)
  have el : Ok m (b (n + 1 - 1)) (b (n + 1 - 2)) := by
    rw [show n + 1 - 1 = n by omega, show n + 1 - 2 = n - 1 by omega]
    refine ⟨?_, ?_, fun h _ => (h hp').elim⟩
    · intro h
      exact (h.coprime_iff_not_dvd.mpr (fun d => (not_le_of_gt (hN n (by omega))) (Nat.le_of_dvd hm' d))).symm
    · intro h
      exact (h.coprime_iff_not_dvd.mpr (fun d => (not_le_of_gt (hN (n - 1) (by omega))) (Nat.le_of_dvd hm' d))).symm
  have hle : b (n+1) ≤ m := (r (n+1) (by omega)).2 ⟨hm', fun i hi _ => hnew i hi, el⟩
  exact (not_le_of_gt (hN (n+1) (by omega))) hle

lemma small_totient (C H : ℕ) : ∃ P : ℕ, 1 < P ∧
    (∀ p, Nat.Prime p → p ∣ P → C < p) ∧ H * P.totient < P := by
  classical
  let f : ℕ → ℝ := fun p => if Nat.Prime p ∧ C < p then 1 / (p : ℝ) else 0
  have hn : ¬ Summable f := by
    intro hs
    apply not_summable_one_div_on_primes
    apply hs.congr_atTop
    refine Filter.eventually_atTop.2 ⟨C+1, fun n hn => ?_⟩
    have hh : C < n := by omega
    by_cases hp : n.Prime <;> simp [f, hp, hh, Set.indicator]
  have hex : ∃ s : Finset ℕ, (H : ℝ) < ∑ p ∈ s, f p := by
    by_contra! h
    apply hn
    exact summable_of_sum_le (fun p => by dsimp [f]; split <;> positivity) h
  obtain ⟨s, hs⟩ := hex
  let t := s.filter (fun p => Nat.Prime p ∧ C < p)
  have ht : ∀ p ∈ t, Nat.Prime p ∧ C < p := fun p hp => (mem_filter.mp hp).2
  have hsum : (H : ℝ) < ∑ p ∈ t, (p : ℝ)⁻¹ := by
    simpa [t, f, Finset.sum_filter, one_div] using hs
  let P := ∏ p ∈ t, p
  have pf : P.primeFactors = t := Nat.primeFactors_prod (fun p hp => (ht p hp).1)
  have hne : t.Nonempty := by
    by_contra h
    have he : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp [he] at hsum
    exact (not_lt_of_ge (Nat.cast_nonneg H)) hsum
  have hP : 1 < P := by
    obtain ⟨p, hp⟩ := hne
    have hd : p ∣ P := Finset.dvd_prod_of_mem id hp
    have hp0 : 0 < P := Finset.prod_pos (fun p hp => (ht p hp).1.pos)
    exact lt_of_lt_of_le (ht p hp).1.one_lt (Nat.le_of_dvd hp0 hd)
  refine ⟨P, hP, ?_, ?_⟩
  · intro p hp hd
    have hp' : p ∈ P.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩
    exact (ht p (pf ▸ hp')).2
  let S : ℝ := ∑ p ∈ t, (p : ℝ)⁻¹
  have prodle : (∏ p ∈ t, (1 - (p : ℝ)⁻¹)) ≤ Real.exp (-S) := by
    dsimp [S]
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    apply Finset.prod_le_prod
    · intro p hp
      have hpr : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (ht p hp).1.one_lt.le
      exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hpr)
    · intro p hp
      exact Real.one_sub_le_exp_neg _
  have he : (H : ℝ) < Real.exp S := hsum.trans_le (by linarith [Real.add_one_le_exp S])
  have hprod : (H : ℝ) * (∏ p ∈ t, (1 - (p : ℝ)⁻¹)) < 1 := calc
    _ ≤ (H : ℝ) * Real.exp (-S) := mul_le_mul_of_nonneg_left prodle (by positivity)
    _ < Real.exp S * Real.exp (-S) := mul_lt_mul_of_pos_right he (Real.exp_pos _)
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hcast : (P.totient : ℝ) = (P : ℝ) * ∏ p ∈ t, (1 - (p : ℝ)⁻¹) := by
    simpa only [map_natCast, map_mul, map_prod, map_sub, map_one, map_inv₀, pf] using
      (congrArg (Rat.castHom ℝ) (Nat.totient_eq_mul_prod_factors P))
  have hpos : (0 : ℝ) < (P : ℝ) := by positivity
  exact_mod_cast (show (H : ℝ) * (P.totient : ℝ) < (P : ℝ) by
    rw [hcast, mul_left_comm]
    simpa using mul_lt_mul_of_pos_left hprod hpos)

lemma unused_mul {b : ℕ → ℕ} {p n : ℕ} (hp : 0 < p) (hn : 0 < n) :
    ∃ m, 0 < m ∧ m ≤ p*n ∧ p ∣ m ∧ ∀ i, 0 < i → i < n → b i ≠ m := by
  classical
  let f := fun k : ℕ => p*(k+1)
  let s := (range n).image f
  let t := (Ico 1 n).image b
  have hs : s.card = n := by
    have hf : Function.Injective f := by
      intro i j h
      dsimp [f] at h
      have := Nat.eq_of_mul_eq_mul_left hp h
      omega
    simp [s, card_image_of_injective _ hf]
  have ht : t.card ≤ n-1 := by
    simpa [t, Nat.card_Ico] using (card_image_le (s := Ico 1 n) (f := b))
  have hlt : t.card < s.card := by omega
  obtain ⟨m, hm, hmt⟩ := exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hm
  have hk' := mem_range.mp hk
  refine ⟨f k, by dsimp [f]; positivity, Nat.mul_le_mul_left _ (by omega), ⟨k+1, rfl⟩, ?_⟩
  intro i hi hin e
  exact hmt (mem_image.mpr ⟨i, mem_Ico.mpr ⟨hi, hin⟩, e⟩)

lemma sparse_impossible {b : ℕ → ℕ} {C P : ℕ} (hC : 0 < C) (hP : 1 < P)
    (hl : (4*C+1) * P.totient < P)
    (bound : ∀ n, 0 < n → b n ≤ C*n)
    (inj : Set.InjOn b (Set.Ioi 0)) (K : ℕ)
    (pairs : ∀ n, K < n → P.Coprime (b n) ∨ P.Coprime (b (n+1))) : False := by
  classical
  let L := P*(K+1)
  let X := 4*C*L
  let j := fun k => if P.Coprime (b (K+2*k+1)) then K+2*k+1 else K+2*k+2
  have jlo : ∀ k, K+2*k+1 ≤ j k := fun k => by dsimp [j]; split <;> omega
  have jhi : ∀ k, j k ≤ K+2*k+2 := fun k => by dsimp [j]; split <;> omega
  have jp : ∀ k, 0 < j k := fun k => by have := jlo k; omega
  have jin : Function.Injective j := by
    intro i k e
    have := jlo i
    have := jhi i
    have := jlo k
    have := jhi k
    omega
  have ain : Function.Injective (fun k => b (j k)) := fun i k e => jin (inj (jp i) (jp k) e)
  have sub : (range L).image (fun k => b (j k)) ⊆ (Ico 0 X).filter P.Coprime := by
    intro m hm
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hm
    have hK : K+1 ≤ L := by
      dsimp [L]
      calc
        K+1 = 1*(K+1) := by simp
        _ ≤ P*(K+1) := Nat.mul_le_mul_right _ (by omega)
    have hik : j k < 4*L := by
      have := jhi k
      have := mem_range.mp hk
      omega
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.zero_le _, ?_⟩, ?_⟩
    · calc
        b (j k) ≤ C*j k := bound _ (jp k)
        _ < C*(4*L) := Nat.mul_lt_mul_of_pos_left hik hC
        _ = X := by dsimp [X]; ring
    · have hh := pairs (K+2*k+1) (by omega)
      dsimp [j]
      split
      · assumption
      · exact hh.resolve_left (by assumption)
  have hcard := card_le_card sub
  rw [card_image_of_injective _ ain, card_range] at hcard
  have hlim := Nat.Ico_filter_coprime_le 0 X (by omega : P ≠ 0)
  simp only [zero_add] at hlim
  have hx : X / P = 4*C*(K+1) := by
    rw [show X = (4*C*(K+1))*P by dsimp [X, L]; ring, Nat.mul_div_cancel _ (by omega : 0 < P)]
  rw [hx] at hlim
  have haux : 4*C*(K+1)+1 ≤ (4*C+1)*(K+1) := by
    rw [Nat.add_mul, one_mul]
    omega
  exact (not_lt_of_ge (hcard.trans hlim)) (calc
    P.totient * (4*C*(K+1)+1) ≤ P.totient * ((4*C+1)*(K+1)) := Nat.mul_le_mul_left _ haux
    _ = ((4*C+1)*P.totient)*(K+1) := by ring
    _ < P*(K+1) := Nat.mul_lt_mul_of_pos_right hl (by omega))

lemma cofinal_primes {b : ℕ → ℕ} (r : Rule b)
    (pos : ∀ n, 0 < n → 0 < b n) (inj : Set.InjOn b (Set.Ioi 0)) :
    ∀ N, ∃ n, N < n ∧ Nat.Prime (b n) := by
  by_contra! hh
  obtain ⟨B, hB⟩ := hh
  let C := (range (B+6)).sup b + 1
  have hC : 0 < C := by dsimp [C]; omega
  have hpre : ∀ i, i < B+6 → b i ≤ C := fun i hi =>
    (Finset.le_sup (f := b) (mem_range.mpr hi)).trans (Nat.le_succ _)
  have hnew : ∀ p, C < p → p.Prime → ∀ i, 0 < i → b i ≠ p := by
    intro p hp hprime i _ e
    by_cases hi : i ≤ B
    · have := hpre i (by omega)
      omega
    · exact hB i (by omega) (e.symm ▸ hprime)
  have sel : ∀ n m, B+4 < n → 0 < m → (∀ i, 0 < i → i < n → b i ≠ m) →
      1 < Nat.gcd m (b (n-1)) → 1 < Nat.gcd m (b (n-2)) → b n ≤ m := by
    intro n m hn hm hmn hu hv
    exact (r n (by omega)).2 ⟨hm, hmn, fun h => (hB _ (by omega) h).elim,
      fun h => (hB _ (by omega) h).elim, fun _ _ => ⟨hu, hv⟩⟩
  have adjacent : ∀ n, B+4 < n → ∃ p, p.Prime ∧ p ∣ b n ∧ p ∣ b (n-1) := by
    intro n hn
    have hg := (r n (by omega)).1.2.2.2.2 (hB _ (by omega)) (hB _ (by omega))
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show (b n).gcd (b (n-1)) ≠ 1 by have := hg.1; omega)
    exact ⟨p, hp, hd.trans (Nat.gcd_dvd_left _ _), hd.trans (Nat.gcd_dvd_right _ _)⟩
  have common : ∀ n m p : ℕ, B+4 < n → 0 < m → 1 < p → p ∣ m →
      p ∣ b (n-1) → p ∣ b (n-2) → (∀ i, 0 < i → i < n → b i ≠ m) → b n ≤ m := by
    intro n m p hn hm hp hpm hpu hpv hf
    exact sel n m hn hm hf (gcd_gt hp hpm hpu (pos _ (by omega)))
      (gcd_gt hp hpm hpv (pos _ (by omega)))
  have bound : ∀ n, 0 < n → b n ≤ C*n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hd : n < B+6
      · exact (hpre n hd).trans (by simpa using Nat.mul_le_mul_left C (show 1 ≤ n by omega))
      · obtain ⟨p, hp, hpu, hpv⟩ := adjacent (n-1) (by omega)
        rw [show n-1-1 = n-2 by omega] at hpv
        by_cases hpc : C < p
        · have hle := common n p p (by omega) hp.pos hp.one_lt dvd_rfl hpu hpv
            (fun i hi _ => hnew p hpc hp i hi)
          exact hle.trans ((Nat.le_of_dvd (pos _ (by omega)) hpu).trans
            ((ih (n-1) (by omega) (by omega)).trans (Nat.mul_le_mul_left C (by omega))))
        · obtain ⟨m, hm, hle, hpm, hf⟩ := unused_mul (b := b) hp.pos hn
          exact (common n m p (by omega) hm hp.one_lt hpm hpu hpv hf).trans
            (hle.trans (Nat.mul_le_mul_right n (by omega)))
  obtain ⟨P, hP, hpf, hsmall⟩ := small_totient C (4*C+1)
  obtain ⟨N, hN⟩ := escape inj P pos
  let D := N+B+6
  let e := C*D+1
  let m := P^e
  have hm : 0 < m := by dsimp [m]; positivity
  have hPm : P ∣ m := by dsimp [m, e]; rw [pow_succ]; exact dvd_mul_left _ _
  have hmnew : ∀ n, 0 < n → b n ≠ m := by
    intro n hn eq
    by_cases hnd : n ≤ D
    · have hle := (bound n hn).trans (Nat.mul_le_mul_left C hnd)
      have he : e < m := Nat.lt_pow_self hP
      dsimp [e] at he
      omega
    · have hnd' : N+B+6 < n := by simpa [D] using (not_le.mp hnd)
      obtain ⟨p, hp, hpa, hpb⟩ := adjacent n (by omega)
      rw [eq] at hpa
      have hd : p ∣ P := hp.dvd_of_dvd_pow hpa
      have hpc := hpf p hp hd
      have hu : b (n+1) ≤ p := by
        apply common (n+1) p p (by omega) hp.pos hp.one_lt dvd_rfl
        · simpa [eq] using hpa
        · rwa [show n+1-2 = n-1 by omega]
        · exact fun i hi _ => hnew p hpc hp i hi
      exact (not_le_of_gt (hN _ (by omega))) (hu.trans (Nat.le_of_dvd (by omega) hd))
  obtain ⟨K, hK⟩ := escape inj m pos
  apply sparse_impossible hC hP hsmall bound inj (K+B+4)
  intro n hn
  by_contra! ht
  obtain ⟨p, hp, hd, ha⟩ := Nat.Prime.not_coprime_iff_dvd.mp ht.1
  obtain ⟨q, hq, hd', ha'⟩ := Nat.Prime.not_coprime_iff_dvd.mp ht.2
  have hu : b (n+2) ≤ m := by
    apply sel (n+2) m (by omega) hm (fun i hi _ => hmnew i hi)
    · rw [show n+2-1 = n+1 by omega]
      exact gcd_gt hq.one_lt (hd'.trans hPm) ha' (pos _ (by omega))
    · rw [show n+2-2 = n by omega]
      exact gcd_gt hp.one_lt (hd.trans hPm) ha (pos _ (by omega))
  exact (not_le_of_gt (hK _ (by omega))) hu

end OMA.S_oeis_a377157

open OMA.S_oeis_a377157 in
theorem OMA.solution : type_of% @OMA.S_oeis_a377157.main := by
  have h : ∀ n, 0 < n → n ≤ 3 → a n = n := fun n _ hn => if_pos hn
  obtain ⟨pos, inj⟩ := pos_inj h a_rule
  have eq : Set.Ici (1 : ℕ) = Set.Ioi 0 := by ext n; exact Nat.succ_le_iff
  change Set.BijOn a (Set.Ici 1) (Set.Ici 1)
  rw [eq]
  exact ⟨fun _ hn => pos _ hn, inj, of_cofinal a_rule pos inj (cofinal_primes a_rule pos inj)⟩
