import OMAReductions.R_oeis_a120292_R1

/-!
# Repeated factors in A120292

Credit: @Eloitor

Write N for the sum of the first n shifted primes minus one and D for
their product. If the reduced numerator contains a square and a further
factor, some odd prime t satisfies 2 * t^(k+3) ≤ N, where k is its
multiplicity in D. But four times N is smaller than the square of the
next prime. Thus k+1 primes q congruent to -1 modulo t with
q^2 ≤ 8 * t^(k+3) would all occur among the first n primes, a contradiction.

The table certifies the required counts for t^(k+3) < 4096^3. Together
with Chebyshev's estimate this proves the step for 2 ≤ n ≤ 110000.
Beyond the table the two hypotheses concern the first prime and the
subsequent primes in the progression respectively.
-/

namespace OMA.R_oeis_a120292_R1_H1_R1

open OMA.A120292 OMA.S_oeis_a120292

/-- Adding the next shifted prime keeps four times the numerator below
the square of the first omitted prime. Consecutive odd primes differ by at least two. -/
lemma sum_bounds (n : ℕ) (hn : 2 ≤ n) :
    let N := (∑ i ∈ Finset.range n, (Nat.nth Nat.Prime i + 1)) - 1
    0 < N ∧ 2 ∣ N ∧ 4 * N < (Nat.nth Nat.Prime n)^2 := by
  induction n, hn using Nat.le_induction with
  | base =>
    norm_num [Finset.sum_range_succ, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
      Nat.nth_prime_two_eq_five]
  | succ n hn ih =>
    have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
    have hlt := mono (by omega : 0 < n)
    rw [Nat.nth_prime_zero_eq_two] at hlt
    have hnext := mono (Nat.lt_succ_self n)
    obtain ⟨b, hb⟩ := (Nat.prime_nth_prime n).odd_of_ne_two hlt.ne'
    obtain ⟨c, hc⟩ := (Nat.prime_nth_prime (n+1)).odd_of_ne_two (hlt.trans hnext).ne'
    have hgap : Nat.nth Nat.Prime n + 2 ≤ Nat.nth Nat.Prime (n+1) := by
      rw [hb, hc] at hnext ⊢
      omega
    have hs := Nat.pow_le_pow_left hgap 2
    dsimp only at ih ⊢
    rw [Finset.sum_range_succ]
    have hi := ih.2.2
    rw [show (Nat.nth Nat.Prime n + 2)^2 =
      (Nat.nth Nat.Prime n)^2 + 4 * (Nat.nth Nat.Prime n + 1) by ring] at hs
    refine ⟨by omega, ?_, by omega⟩
    obtain ⟨d,hd⟩ := ih.2.1
    exact ⟨d + b + 1, by omega⟩

/-- If the reduced numerator contains a square and a further factor,
choose the smaller of the repeated prime and a prime of the cofactor. -/
lemma obstruction {N D p : ℕ} (hN : 0 < N) (he : 2 ∣ N) (hD : 0 < D)
    (ho : Odd (N / N.gcd D)) (hp : p.Prime)
    (hs : p^(D.factorization p + 2) ∣ N) (hbad : ¬ N ∣ p^2 * D) :
    ∃ t : ℕ, t.Prime ∧ Odd t ∧ 2 * t^(D.factorization t + 3) ≤ N := by
  let G := N.gcd D
  let A := N / G
  have hG : 0 < G := Nat.gcd_pos_of_pos_left D hN
  have hAG : A * G = N := Nat.div_mul_cancel (Nat.gcd_dvd_left N D)
  have hA : 0 < A := Nat.div_pos (Nat.le_of_dvd hN (Nat.gcd_dvd_left _ _)) hG
  have val (u : ℕ) : A.factorization u = N.factorization u - D.factorization u :=
    reduced_valuation hN.ne' hD.ne'
  have hsq : p^2 ∣ A := by
    apply (hp.pow_dvd_iff_le_factorization hA.ne').mpr
    rw [val]
    have := (hp.pow_dvd_iff_le_factorization hN.ne').mp hs
    omega
  obtain ⟨m, hm⟩ := hsq
  have hm1 : m ≠ 1 := by
    intro hm1
    apply hbad
    rw [hm1, mul_one] at hm
    calc
      N = p^2 * G := by rw [← hm, hAG]
      _ ∣ p^2 * D := Nat.mul_dvd_mul_left (p^2) (Nat.gcd_dvd_right N D)
  obtain ⟨q,hq,hqm⟩ := Nat.exists_prime_and_dvd hm1
  have hmpos : 0 < m := Nat.pos_of_ne_zero (fun hz => by rw [hz,mul_zero] at hm; omega)
  let t := min p q
  have ht : t.Prime := by rcases min_choice p q with h|h <;> unfold t <;> rw [h] <;> assumption
  have htA : t ∣ A := by
    rw [hm]
    unfold t
    rcases min_choice p q with h|h <;> rw [h]
    · exact dvd_mul_of_dvd_left (dvd_pow_self p (by decide : 2 ≠ 0)) _
    · exact dvd_mul_of_dvd_right hqm _
  have hot : Odd t := ht.odd_of_ne_two (fun h => ho.not_two_dvd_nat (h ▸ htA))
  have hsize : t^3 ≤ A := by
    rw [hm, pow_succ]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (min_le_left _ _) 2)
      ((min_le_right _ _).trans (Nat.le_of_dvd hmpos hqm))
  have htv : 1 ≤ A.factorization t :=
    (ht.pow_dvd_iff_le_factorization hA.ne').mp (by simpa using htA)
  rw [val] at htv
  have htd : t^D.factorization t ∣ G := by
    apply Nat.dvd_gcd
    · exact (ht.pow_dvd_iff_le_factorization hN.ne').mpr (by omega)
    · exact Nat.ordProj_dvd D t
  have h2g : 2 ∣ G := by
    have hprod : 2 ∣ A * G := by rwa [hAG]
    exact (Nat.prime_two.dvd_mul.mp hprod).resolve_left ho.not_two_dvd_nat
  have hgsize : 2 * t^D.factorization t ≤ G :=
    Nat.le_of_dvd hG (((Nat.coprime_two_left.mpr hot).pow_right _).mul_dvd_of_dvd_of_dvd h2g htd)
  refine ⟨t,ht,hot,?_⟩
  rw [pow_add, ← mul_assoc]
  conv_rhs => rw [← hAG, mul_comm A]
  exact Nat.mul_le_mul hgsize hsize

/-- Count distinct primes in the required class by their indices in the product. -/
lemma count_le_val {n t : ℕ} (ht : t.Prime) (S : Finset ℕ)
    (hS : ∀ q ∈ S, Nat.Prime q ∧ t ∣ q+1 ∧ q < Nat.nth Nat.Prime n) :
    S.card ≤ (∏ i ∈ Finset.range n, (Nat.nth Nat.Prime i + 1)).factorization t := by
  let I := S.image (Nat.count Nat.Prime)
  have hc : I.card = S.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy he
    simpa only [Nat.nth_count (hS x hx).1, Nat.nth_count (hS y hy).1] using
      congrArg (Nat.nth Nat.Prime) he
  have hi : I ⊆ Finset.range n := by
    intro i h
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
    rw [Finset.mem_range, ← Nat.nth_lt_nth Nat.infinite_setOfPred_prime, Nat.nth_count (hS q hq).1]
    exact (hS q hq).2.2
  rw [Nat.factorization_prod_apply (fun _ _ => Nat.succ_ne_zero _)]
  calc
    S.card = ∑ _i ∈ I, (1 : ℕ) := by simp [hc]
    _ ≤ ∑ i ∈ I, (Nat.nth Nat.Prime i + 1).factorization t := by
      apply Finset.sum_le_sum
      intro i h
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
      rw [Nat.nth_count (hS q hq).1]
      exact (ht.dvd_iff_one_le_factorization (Nat.succ_ne_zero _)).mp (hS q hq).2.1
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => Nat.zero_le _)

/-- Each row lists distinct primes for one modulus, in order of the
successively larger thresholds for which they serve as witnesses. -/
lemma verify_table {B : ℕ} (rows : List (List ℕ))
    (ok : ∀ j ∈ List.range (B/2),
      let t := 2*j+1
      Nat.Prime t → 2 < t →
      let L := rows.getD j []
      B^3 < t^(L.length + 3) ∧ L.Nodup ∧
        ∀ i ∈ List.range L.length,
          let q := L.getD i 0
          q.Prime ∧ t ∣ q+1 ∧ q^2 ≤ 8 * t^(i+3))
    {t k : ℕ} (ht : t.Prime) (ht2 : 2 < t) (h : t^(k+3) < B^3) :
    ∃ S : Finset ℕ, k < S.card ∧
      ∀ q ∈ S, Nat.Prime q ∧ t ∣ q+1 ∧ q^2 ≤ 8 * t^(k+3) := by
  have htB : t < B := by
    by_contra! hbt
    exact h.not_ge ((Nat.pow_le_pow_left hbt 3).trans (Nat.pow_le_pow_right ht.pos (by omega)))
  obtain ⟨j,rfl⟩ := ht.odd_of_ne_two (by omega)
  let L := rows.getD j []
  obtain ⟨hl,hd,hq⟩ := ok j (List.mem_range.mpr (by omega)) ht ht2
  have hk : k < L.length := by
    by_contra! hkl
    exact h.not_ge (hl.le.trans (Nat.pow_le_pow_right ht.pos (Nat.add_le_add_right hkl 3)))
  refine ⟨(L.take (k+1)).toFinset, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup (show (L.take (k+1)).Nodup from hd.take), List.length_take]
    omega
  intro q hqS
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hqS)
  rw [List.length_take] at hi
  have hiL : i < L.length := by omega
  have hw := hq i (List.mem_range.mpr hiL)
  dsimp only at hw
  rw [List.getD_eq_getElem _ _ hiL] at hw
  rw [List.getElem_take]
  exact ⟨hw.1,hw.2.1,hw.2.2.trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right ht.pos (by omega)))⟩

/-- A bounded primality test for the kernel computation. -/
lemma prime_test (a : ℕ) :
    a.Prime ↔ 2 ≤ a ∧ ∀ d ∈ List.range (a.sqrt + 1), 2 ≤ d → ¬ d ∣ a := by
  rw [Nat.prime_def_le_sqrt]
  simp only [List.mem_range, Nat.lt_succ_iff]
  exact and_congr_right (fun _ => ⟨fun h d hd h2 => h d h2 hd, fun h d h2 hd => h d hd h2⟩)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma finite_range {t k : ℕ} (ht : t.Prime) (ht2 : 2 < t) (h : t^(k+3) < 4096^3) :
    ∃ S : Finset ℕ, k < S.card ∧
      ∀ q ∈ S, Nat.Prime q ∧ t ∣ q+1 ∧ q^2 ≤ 8 * t^(k+3) := by
  refine verify_table
    [[], [5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149, 167, 173], [19, 29, 59, 79, 89, 109, 139, 149, 179, 199, 229, 239, 269], [13, 41, 83, 97, 139, 167, 181, 223, 251, 293], [], [43, 109, 131, 197, 241, 263, 307, 373], [103, 181, 233, 311, 337, 389, 467], [], [67, 101, 271, 373, 509, 577], [37, 113, 151, 227, 379, 569],
     [], [137, 229, 367, 643, 827], [], [], [173, 347, 463, 521, 811], [61, 433, 557, 619, 743], [], [], [73, 443, 739, 887], [],
     [163, 409, 491, 983], [257, 601, 773, 859], [], [281, 563, 751, 1033], [], [], [211, 317, 953, 1483], [], [], [353, 1061, 1297, 2477],
     [487, 853, 1097, 1951], [], [], [401, 937, 1607], [], [283, 709, 1277], [1021, 1459, 4817], [], [], [157, 631, 947],
     [], [331, 829, 1327], [], [], [1423, 1601, 3203], [], [], [], [193, 1163, 2521], [],
     [1009, 2221, 2423], [617, 823, 2677], [], [641, 1069, 1283], [653, 1307, 2179], [], [677, 1129, 2711], [], [], [],
     [], [], [], [761, 1523, 1777], [], [523, 1571, 2357], [], [], [547, 821, 4657], [277, 1667, 3613],
     [], [], [], [], [1489, 1787], [1811, 2113], [], [], [313, 941], [],
     [], [977, 1303], [], [1669, 2003], [], [], [691, 2767], [], [], [1789, 3221],
     [1447, 3257], [], [], [], [], [4201, 4583], [1543, 6947], [], [787, 1181], [397, 1193],
     [], [], [], [], [], [421, 2531], [], [], [], [],
     [], [1783, 3121], [], [907, 1361], [457, 1373], [], [3727, 5591], [], [], [1433, 2389],
     [3373, 4337], [], [], [], [], [3011, 4517], [], [], [3083, 4111], [],
     [], [1051, 4733], [], [], [1613, 2689], [541, 3251], [], [], [3323, 3877], [],
     [1123, 3371], [1697, 5659], [], [], [], [], [1171, 5273], [], [], [],
     [], [], [], [613, 4297], [], [3109, 6841], [1877, 2503], [], [1901, 3169], [],
     [], [], [], [], [], [661, 2647], [], [], [673, 8087], [],
     [], [], [], [2081, 3469], [2791, 14657], [], [3529, 5647], [], [], [2153, 5743],
     [], [], [], [733, 8807], [], [], [2237, 7459], [], [], [757, 2273],
     [], [1531, 2297], [], [], [2333, 3889], [], [], [], [2381, 5557], [],
     [8821, 9623], [], [], [], [3271, 8179], [], [], [], [], [6703, 7541],
     [5051, 7577], [], [], [], [], [1723, 5171], [3463, 7793], [], [], [877, 2633],
     [], [2657, 10631], [], [], [2693, 5387], [], [], [], [2741, 5483], [],
     [5531, 8297], [2777, 6481], [], [1867, 2801], [], [], [], [], [], [4789, 13411],
     [], [], [], [5843, 9739], [], [4909, 8837], [], [], [], [997, 5987],
     [], [2011, 12071], [], [], [9161, 11197], [], [], [], [], [],
     [2083], [3137], [], [], [], [], [], [], [], [],
     [4327], [], [], [1093], [], [], [], [], [5569], [],
     [], [2251], [], [], [3413], [4567], [], [], [1153], [],
     [], [], [], [2347], [], [], [2371], [], [], [3593],
     [1201], [], [], [1213], [], [], [3677], [], [2467], [1237],
     [], [], [], [], [], [12619], [], [], [], [],
     [7691], [9001], [], [3881], [], [], [3917], [], [], [7907],
     [1321], [], [], [], [], [], [9421], [], [2707], [],
     [], [2731], [], [], [], [1381], [], [], [], [],
     [2803], [], [], [], [4253], [], [], [], [], [8627],
     [], [], [], [1453], [], [], [4397], [], [], [8867],
     [], [2971], [], [], [], [6007], [], [], [10597], [],
     [13697], [], [], [], [6151], [], [4637], [], [], [],
     [], [], [], [4721], [], [], [], [], [3187], [],
     [], [], [], [], [8089], [1621], [], [], [], [],
     [8209], [4937], [], [3307], [1657], [], [], [], [], [8389],
     [], [], [], [], [], [], [6823], [], [13711], [5153],
     [], [8629], [], [], [], [], [], [], [1753], [],
     [19381], [5297], [], [3547], [], [], [], [], [], [],
     [], [], [], [5441], [], [3643], [], [], [], [7351],
     [], [], [], [], [5573], [], [], [], [1873], [],
     [16937], [], [], [22727], [], [], [5717], [], [], [],
     [], [], [], [1933], [], [17477], [], [], [3907], [],
     [], [3931], [], [], [], [7927], [], [], [1993], [],
     [], [], [], [], [2017], [], [4051], [], [], [6113],
     [8167], [], [], [], [], [28867], [6197], [], [], [8311],
     [], [], [], [], [31469], [12611], [], [], [], [],
     [4243], [46771], [], [], [2137], [], [], [], [], [],
     [], [], [], [6521], [], [4363], [21859], [], [6581], [],
     [], [19853], [], [], [6653], [], [], [], [6701], [],
     [], [6737], [], [], [42901], [], [], [], [], [],
     [], [], [], [], [], [4603], [6917], [], [], [],
     [], [4651], [], [], [], [2341], [], [], [], [],
     [4723], [], [], [7121], [], [], [19087], [], [], [],
     [14411], [], [], [], [], [], [16981], [], [19471], [],
     [], [22013], [], [], [12289], [14771], [], [], [2473], [],
     [], [], [], [], [22481], [], [], [], [], [12589],
     [], [], [], [], [], [], [], [], [5107], [2557],
     [], [12829], [], [], [12889], [25819], [], [], [2593], [],
     [13009], [7817], [], [5227], [], [], [], [], [], [23741],
     [10567], [], [], [15923], [], [], [], [], [], [],
     [], [], [], [], [], [], [], [], [], [],
     [5443], [], [], [13669], [], [], [8237], [], [], [],
     [11047], [], [], [], [], [], [], [], [], [2797],
     [], [], [], [], [22543], [], [], [], [], [],
     [], [8537], [], [17123], [2857], [], [8597], [], [], [14389],
     [], [], [], [8681], [], [40627], [20341], [], [], [2917],
     [], [], [], [], [], [20593], [], [], [], [],
     [5923], [11863], [], [14869], [8933], [], [14929], [], [], [17987],
     [], [], [], [], [], [6043], [], [], [], [],
     [], [6091], [], [], [], [3061], [], [], [], [],
     [], [9257], [], [], [9293], [], [6211], [], [], [24943],
     [], [], [], [18803], [], [28277], [], [], [], [9473],
     [], [9497], [], [], [], [], [], [], [19163], [],
     [19211], [], [], [6427], [3217], [], [6451], [], [], [16189],
     [12967], [], [], [3253], [], [], [], [], [6547], [],
     [], [], [], [], [], [], [], [], [3313], [],
     [], [43237], [], [90017], [50069], [], [], [], [], [],
     [], [], [], [], [], [], [44017], [], [10181], [10193],
     [], [], [], [], [10253], [], [], [], [], [],
     [6883], [10337], [], [], [], [], [31193], [], [], [],
     [24373], [], [], [20963], [], [], [35059], [], [], [3517],
     [], [], [], [], [], [], [], [], [21323], [],
     [], [64187], [], [28591], [10733], [], [], [], [], [],
     [14407], [], [], [], [], [7243], [], [], [], [],
     [], [10937], [], [], [], [25633], [], [], [], [],
     [], [], [], [66491], [], [], [], [], [], [],
     [14887], [], [], [3733], [], [41161], [14983], [], [7507], [11273],
     [], [], [], [], [30223], [], [], [], [], [],
     [7603], [], [], [19069], [], [], [57389], [], [], [],
     [], [], [], [], [], [7723], [11597], [], [], [],
     [], [], [], [], [19489], [15607], [], [], [], [],
     [], [], [], [], [], [], [31567], [], [], [23747],
     [], [], [], [27817], [], [], [27901], [], [11981], [15991],
     [], [8011], [], [], [], [4021], [], [], [12101], [],
     [], [], [], [12161], [4057], [], [], [], [], [20389],
     [], [], [], [], [], [], [53377], [], [], [],
     [], [12377], [], [], [12413], [], [], [], [], [],
     [20809], [12497], [], [33391], [4177], [], [], [], [], [37781],
     [], [], [], [], [], [8443], [16903], [], [], [],
     [], [], [], [], [38321], [4261], [], [], [4273], [],
     [8563], [42859], [], [], [], [], [12917], [], [], [],
     [25931], [], [], [], [], [], [], [], [], [4357],
     [], [], [], [], [], [], [], [], [], [],
     [], [13217], [], [13241], [], [], [22129], [], [], [],
     [4441], [], [], [], [], [], [], [], [13421], [17911],
     [], [8971], [], [], [], [27011], [], [], [], [],
     [], [], [], [9067], [13613], [], [9091], [], [], [],
     [4561], [], [], [13721], [], [], [13757], [], [9187], [],
     [], [], [], [], [36943], [4621], [], [], [], [],
     [], [], [], [], [], [], [13997], [], [], [14033],
     [46819], [], [], [14081], [], [9403], [], [], [28283], [],
     [], [], [], [], [], [42677], [], [], [57047], [],
     [28571], [47659], [], [], [47779], [], [23929], [], [], [95959],
     [], [], [], [], [], [9643], [], [], [24169], [],
     [], [14537], [], [], [], [], [], [], [14621], [],
     [117167], [], [], [9787], [], [], [], [], [], [14753],
     [], [], [], [4933], [], [], [49459], [], [9907], [],
     [], [], [], [], [], [], [], [], [], [],
     [], [15017], [], [], [], [], [], [], [], [],
     [45377], [], [], [], [], [25309], [], [], [], [5077],
     [], [61031], [], [], [107057], [5101], [], [], [5113], [],
     [], [], [], [], [], [], [], [], [], [15473],
     [], [], [], [], [], [31091], [20743], [], [], [],
     [], [], [], [], [31307], [], [], [], [5233], [],
     [26209], [], [], [], [], [], [10531], [], [], [],
     [], [], [], [15881], [], [], [], [], [10627], [31907],
     [], [10651], [], [], [], [32051], [], [], [16061], [],
     [], [16097], [], [59113], [80669], [], [10771], [], [], [16193],
     [], [], [], [5413], [], [27109], [65111], [], [], [5437],
     [], [], [], [], [49121], [32771], [], [], [], [],
     [27409], [], [], [], [16493], [], [27529], [], [], [],
     [], [], [], [33203], [], [], [], [], [16661], [],
     [], [], [], [], [44623], [5581], [], [], [33563], [],
     [50417], [39241], [], [], [], [], [], [], [], [33827],
     [], [], [], [], [], [], [50993], [], [17021], [],
     [], [28429], [], [], [], [5701], [], [], [34283], [],
     [11443], [], [], [], [], [], [], [], [], [28789],
     [], [], [], [17321], [], [], [], [], [11587], [],
     [], [17417], [], [], [52361], [], [], [], [87509], [],
     [], [], [], [29269], [], [], [], [], [], [29389],
     [], [], [], [], [], [], [23623], [], [11827], [],
     [], [29629], [], [], [53441], [23767], [], [], [], [],
     [], [], [], [], [], [], [], [], [], [29989],
     [24007], [], [], [], [], [12043], [], [], [], [6037],
     [], [54413], [], [], [], [], [], [], [6073], [],
     [12163], [], [], [], [24391], [], [], [], [], [],
     [6121], [], [], [6133], [], [], [], [], [], [24631],
     [], [30829], [], [], [67957], [], [], [], [], [],
     [], [], [], [], [6217], [], [], [], [], [18713],
     [24967], [], [], [], [], [], [], [], [12547], [],
     [], [], [], [], [], [], [], [], [], [],
     [], [25303], [], [19001], [6337], [], [], [], [], [],
     [6361], [], [], [6373], [], [12763], [], [], [], [],
     [], [32029], [], [], [32089], [], [], [], [19301], [],
     [38651], [], [], [], [19373], [], [], [], [], [],
     [], [], [], [], [], [13003], [45541], [], [19541], [19553],
     [], [], [], [], [], [39251], [], [], [], [],
     [], [], [], [], [], [], [], [], [], [19793],
     [26407], [], [], [19841], [], [], [46381], [], [], [6637],
     [], [13291], [], [], [19973], [6661], [], [], [], [],
     [], [80231], [], [33469], [], [], [], [], [], [33589],
     [60497], [], [], [], [], [74161], [47221], [], [], [],
     [], [], [], [], [20333], [6781], [], [], [], [],
     [], [], [], [13627], [], [], [20477], [], [], [],
     [], [], [], [], [], [], [68659], [], [], [],
     [], [], [], [], [20693], [], [], [], [48397], [],
     [62297], [48481], [], [41603], [27751], [], [], [], [], [],
     [], [], [], [], [], [13963], [], [], [], [6997],
     [], [], [], [], [], [28087], [], [], [21101], [],
     [], [], [], [14107], [7057], [], [56527], [], [], [42467],
     [42491], [], [], [92221], [], [], [], [], [21341], [135241],
     [], [], [], [], [], [49993], [], [], [], [],
     [14323], [28663], [], [], [], [], [21557], [], [], [],
     [], [], [], [7213], [], [], [50581], [], [21701], [],
     [], [21737], [], [], [], [50833], [], [], [21821], [],
     [], [51001], [], [], [], [], [], [], [], [58543],
     [], [], [], [], [], [14683], [22037], [], [44123], [],
     [], [], [], [], [], [29527], [], [], [7393], [],
     [66617], [], [], [], [7417], [], [], [], [], [37189],
     [], [], [], [52177], [], [], [22397], [], [], [7477],
     [], [], [], [], [], [], [], [], [], [],
     [45131], [], [], [60271], [7537], [], [], [], [], [83137],
     [], [], [], [], [], [], [53101], [], [15187], [],
     [], [22817], [], [], [], [], [], [], [], [],
     [68777], [22937], [], [], [], [], [15331], [], [], [],
     [], [], [], [23081], [], [69317], [23117], [], [], [],
     [], [15451], [], [], [], [], [], [], [7753], [],
     [69857], [], [], [], [23333], [], [], [], [], [],
     [], [], [], [78139], [], [15643], [], [], [15667], [125407],
     [], [23537], [], [], [47147], [94343], [], [], [], [],
     [], [31543], [], [15787], [], [], [], [], [], [],
     [], [], [], [7933], [], [], [], [], [], [],
     [], [], [], [], [63823], [], [], [], [], [],
     [40009], [56041], [], [96167], [], [], [24077], [], [], [24113],
     [176923], [], [], [8053], [], [], [], [], [], [],
     [], [], [], [], [64783], [8101], [], [], [97367], [],
     [], [], [], [], [], [], [65167], [], [], [24473],
     [], [], [], [], [], [16363], [57301], []] ?_ ht ht2 h
  simp only [prime_test]
  decide +kernel

/-- Below a fixed power of two, Chebyshev gives a convenient linear
bound for the prime at a specified index. -/
lemma prime_bound {n x : ℕ} (h : 22*n + 22 < x) (hx : x+1 ≤ 2^22) :
    Nat.nth Nat.Prime n ≤ x := by
  have hc : n < Nat.primeCounting x := by
    by_contra! hle
    have hu := (Chebyshev.psi_ge x).trans (Chebyshev.psi_le_primeCounting_mul_log _)
    have hlog : Real.log ((x : ℝ) + 1) ≤ Real.log ((2 : ℝ)^22) := by
      apply Real.log_le_log (by positivity)
      exact_mod_cast hx
    have hlog' : Real.log (x : ℝ) ≤ Real.log ((x : ℝ) + 1) :=
      Real.log_le_log (by exact_mod_cast (show 0 < x by omega)) (by linarith)
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hr : (Nat.primeCounting x : ℝ) ≤ n := by exact_mod_cast hle
    have hcast : 22 * (n : ℝ) + 22 < x := by exact_mod_cast h
    rw [Real.log_pow] at hlog
    push_cast at hlog
    have hmul := mul_le_mul_of_nonneg_left (hlog'.trans hlog)
      (Nat.cast_nonneg (α := ℝ) (Nat.primeCounting x))
    have hle' := mul_le_mul_of_nonneg_right hr (mul_nonneg (by norm_num : (0 : ℝ) ≤ 22) hl.le)
    linarith only [hu,hlog,hmul,hle',mul_lt_mul_of_pos_right hcast hl]
  exact Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count (p := Nat.Prime) (n := x+1) hc)

/-- Summing the linear prime estimate gives a bound for the full initial interval. -/
lemma sum_small {n : ℕ} (hn : n ≤ 110000) :
    (∑ i ∈ Finset.range n, (Nat.nth Nat.Prime i + 1)) ≤ 2 * 4096^3 := by
  calc
    _ ≤ ∑ i ∈ Finset.range n, (22*i+24) := by
      refine Finset.sum_le_sum (fun i hi => ?_)
      rw [Finset.mem_range] at hi
      have := prime_bound (n := i) (x := 22*i+23) (by omega) (by omega)
      omega
    _ = 11*n*n + 13*n := by
      clear hn
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    _ ≤ 11*110000*110000 + 13*110000 := by gcongr
    _ ≤ _ := by norm_num

/-- Only progression counts at thresholds below the first omitted prime
are needed for a given index. -/
lemma step_at (n : ℕ) (hn : 2 ≤ n)
    (cover : ∀ t k : ℕ, t.Prime → 2 < t → 4096^3 ≤ t^(k+3) →
      2 * 4096^3 < (∑ i ∈ Finset.range n, (Nat.nth Nat.Prime i + 1)) →
      8 * t^(k+3) < (Nat.nth Nat.Prime n)^2 →
      ∃ S : Finset ℕ, k < S.card ∧
        ∀ q ∈ S, Nat.Prime q ∧ t ∣ q+1 ∧ q^2 ≤ 8 * t^(k+3)) :
    let P := fun i : Fin n => Nat.nth Nat.Prime (i : ℕ) + 1
    let N := (∑ i, P i) - 1
    let D := ∏ i, P i
    ∀ p : ℕ, p.Prime → Odd p → p^(D.factorization p + 2) ∣ N → N ∣ p^2 * D := by
  have ho := odd_after_first hn
  rw [reduced_numerator n (by omega)] at ho
  dsimp only at ho ⊢
  rw [Fin.sum_univ_eq_sum_range (fun i => Nat.nth Nat.Prime i + 1),
    Fin.prod_univ_eq_prod_range (fun i => Nat.nth Nat.Prime i + 1)] at ho ⊢
  intro p hp _ hs
  by_contra hbad
  obtain ⟨hN,he,hupper⟩ := sum_bounds n hn
  obtain ⟨t,ht,hot,hlo⟩ := obstruction hN he
    (Finset.prod_pos (fun i _ => Nat.succ_pos _)) ho hp hs hbad
  let k := (∏ i ∈ Finset.range n, (Nat.nth Nat.Prime i + 1)).factorization t
  have hlim : 8 * t^(k+3) < (Nat.nth Nat.Prime n)^2 := by
    change 2 * t^(k+3) ≤ _ at hlo
    omega
  have ht2 : 2 < t := by
    have := ht.two_le
    obtain ⟨c,hc⟩ := hot
    omega
  have supply : ∃ S : Finset ℕ, k < S.card ∧
      ∀ q ∈ S, Nat.Prime q ∧ t ∣ q+1 ∧ q^2 ≤ 8 * t^(k+3) := by
    by_cases small : t^(k+3) < 4096^3
    · exact finite_range ht ht2 small
    change 2 * t^(k+3) ≤ _ at hlo
    exact cover t k ht ht2 (le_of_not_gt small) (by omega) hlim
  obtain ⟨S,hcard,hS⟩ := supply
  apply hcard.not_ge
  apply count_le_val ht S
  intro q hq
  obtain ⟨hqP,hqd,hsize⟩ := hS q hq
  refine ⟨hqP,hqd,?_⟩
  by_contra! h
  exact (hsize.trans_lt hlim).not_ge (Nat.pow_le_pow_left h 2)

/-- Unconditional range of the step, certified by the table above. -/
theorem initial_segment (n : ℕ) (hn : 2 ≤ n) (hx : n ≤ 110000) :
    let P := fun i : Fin n => Nat.nth Nat.Prime (i : ℕ) + 1
    let N := (∑ i, P i) - 1
    let D := ∏ i, P i
    ∀ p : ℕ, p.Prime → Odd p → p^(D.factorization p + 2) ∣ N → N ∣ p^2 * D := by
  apply step_at n hn
  intro t k _ _ _ hsum _
  exact (hsum.not_ge (sum_small hx)).elim

/-- The first prime in the progression for large prime moduli. -/
def H1 : Prop :=
  ∀ t : ℕ, t.Prime → 4096 ≤ t →
    ∃ q : ℕ, q.Prime ∧ t ∣ q+1 ∧ q^2 ≤ 8 * t^3

/-- A lower bound on the number of primes in the same progression at
the larger thresholds, starting with the second prime. -/
def H2 : Prop :=
  ∀ t k : ℕ, t.Prime → 2 < t → 1 ≤ k → 4096^3 ≤ t^(k+3) →
    ∃ S : Finset ℕ, k < S.card ∧
      ∀ q ∈ S, Nat.Prime q ∧ t ∣ q+1 ∧ q^2 ≤ 8 * t^(k+3)

theorem main : H1 → H2 → OMA.R_oeis_a120292_R1.H1 := by
  intro first later n hn
  apply step_at n hn
  intro t k ht ht2 hlarge _ _
  by_cases hk : k = 0
  · rw [hk] at hlarge ⊢
    have htB : 4096 ≤ t := by
      by_contra! h
      exact hlarge.not_gt (Nat.pow_lt_pow_left h (by decide : 3 ≠ 0))
    obtain ⟨q,hq⟩ := first t ht htB
    exact ⟨{q}, by simp, by simpa using hq⟩
  exact later t k ht ht2 (by omega) hlarge

end OMA.R_oeis_a120292_R1_H1_R1
