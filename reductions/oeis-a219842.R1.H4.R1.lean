import OMAReductions.R_oeis_a219842_R1
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.ReduceModChar
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.AlmostPrime
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

-- Credit: @mattdax
/-!
# Three certified families above 100 million

Let `u` be 1037 times the product of the primes through 79, and let `M = u²`.
The two primes `18M ± 1` work for every input `n = 3(a + b)` with `ab = M`.
Since `1037 = 17 · 61`, two prime exponents of M are four and the other twenty
are two. Thus M has `5² · 3²⁰` divisors. Exchanging complementary divisors is
the only duplication. The central pair `(u, u)` occurs once.

Lucas order certificates below establish both primalities by repeated squaring.
The cardinality proof counts the image of the divisor set without enumerating
its elements. For `n = 3k`, membership is equivalent to `t² + 4M = k²` for
some natural number `t`. The second hypothesis is restricted to the remaining
multiples of three. For the other residue classes a modular decoding argument
counts disjoint inputs from twelve further twin pairs. Two hundred additional
splits, with both primes certified by the same Lucas criterion, cover every
nonmultiple of three in the first interval of length 300.

The growing sieve uses a primorial for the smallest primes and counts the
forbidden residues of larger primes in dyadic intervals. For each input above
100 million it gives eight splits where both candidates survive to a cutoff of
order (log n)^(9/8). A short-summand version gives upper and lower bounds on the least prime factor
of either candidate if it is composite.

The PowerSieve section improves the simultaneous cutoff and gives uniform
almost-prime versions of the target with prime factors counted with multiplicity.

* For n > 357, uniform_cutoff gives fifteen splits avoiding all primes p with
  p^30 ≤ n on both sides. The estimate counts the error in a residue class by
  the same sieve with one fewer prime and a proportionally shorter interval.
* For n > 357, uniform_nineteen gives fifteen choices of x with at most
  nineteen factors in the two neighbors together. Each factor p has p^80 > n.
  These choices can differ from the choices in uniform_cutoff.
* For n ≥ 2^22106, fifteen gives more than 100n/(floor(log₂ n))⁴ unordered
  splits whose product is squarefree, has at most fifteen prime factors and
  avoids all primes p with p^35 ≤ n. In addition, the number of splits raised
  to the power 252 is greater than n^251.
* The last lemma, of_correlation, gives a sufficient inequality for an exact
  twin witness. The weighted count must exceed the contribution of all
  proper prime powers. This lower bound remains to be proved.

The exact prime conditions in H1 and H2 are unchanged.
-/
namespace OMA.R_oeis_a219842_R1_H4_R1

private theorem factor_in_list {q : ℕ} (hq : q.Prime) (fs : List (ℕ × ℕ))
    (hd : q ∣ (fs.map (fun f => f.1 ^ f.2)).prod) : ∃ f ∈ fs, q ∣ f.1 := by
  induction fs with
  | nil => exact (hq.not_dvd_one (by simpa using hd)).elim
  | cons f fs ih =>
    simp only [List.map_cons, List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · exact ⟨f, List.mem_cons_self, hq.dvd_of_dvd_pow h⟩
    · obtain ⟨z, hz, hzq⟩ := ih h
      exact ⟨z, List.mem_cons_of_mem _ hz, hzq⟩

/-- Lucas's order criterion, with the factorization of `p - 1` supplied as prime powers. -/
private theorem prime_by_order (p g : ℕ) (fs : List (ℕ × ℕ))
    (hf : p - 1 = (fs.map (fun f => f.1 ^ f.2)).prod)
    (hpow : (g : ZMod p) ^ (p - 1) = 1)
    (tests : ∀ f ∈ fs, f.1.Prime ∧ (g : ZMod p) ^ ((p - 1) / f.1) ≠ 1) : p.Prime := by
  apply lucas_primality p g hpow
  intro q hq hd
  obtain ⟨f, hmem, hdiv⟩ := factor_in_list hq fs (hf ▸ hd)
  obtain ⟨hp, ht⟩ := tests f hmem
  exact (Nat.prime_dvd_prime_iff_eq hq hp).mp hdiv ▸ ht

private theorem prime_46567 : Nat.Prime 46567 := by
  apply prime_by_order _ 3 [(2, 1), (3, 2), (13, 1), (199, 1)] (by decide)
  · change (3 : ZMod 46567) ^ 46566 = 1
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> constructor
    all_goals first
      | (apply Nat.prime_def_minFac.mpr; decide +kernel)
      | (simp only [Nat.reduceSub, Nat.reduceDiv, Nat.cast_ofNat]; reduce_mod_char; decide)

private theorem prime_103841 : Nat.Prime 103841 := by
  apply prime_by_order _ 3 [(2, 5), (5, 1), (11, 1), (59, 1)] (by decide)
  · change (3 : ZMod 103841) ^ 103840 = 1
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> constructor
    all_goals first
      | (apply Nat.prime_def_minFac.mpr; decide +kernel)
      | (simp only [Nat.reduceSub, Nat.reduceDiv, Nat.cast_ofNat]; reduce_mod_char; decide)

private theorem prime_739493 : Nat.Prime 739493 := by
  apply prime_by_order _ 2 [(2, 2), (13, 1), (14221, 1)] (by decide)
  · change (2 : ZMod 739493) ^ 739492 = 1
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> constructor
    all_goals first
      | (apply Nat.prime_def_minFac.mpr; decide +kernel)
      | (simp only [Nat.reduceSub, Nat.reduceDiv, Nat.cast_ofNat]; reduce_mod_char; decide)

private theorem prime_1478987 : Nat.Prime 1478987 := by
  apply prime_by_order _ 2 [(2, 1), (739493, 1)] (by decide)
  · change (2 : ZMod 1478987) ^ 1478986 = 1
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> constructor
    all_goals first
      | exact prime_739493
      | (apply Nat.prime_def_minFac.mpr; decide +kernel)
      | (simp only [Nat.reduceSub, Nat.reduceDiv, Nat.cast_ofNat]; reduce_mod_char; decide)

private theorem prime_1676413 : Nat.Prime 1676413 := by
  apply prime_by_order _ 2 [(2, 2), (3, 2), (46567, 1)] (by decide)
  · change (2 : ZMod 1676413) ^ 1676412 = 1
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> constructor
    all_goals first
      | exact prime_46567
      | (apply Nat.prime_def_minFac.mpr; decide +kernel)
      | (simp only [Nat.reduceSub, Nat.reduceDiv, Nat.cast_ofNat]; reduce_mod_char; decide)

private theorem prime_400157759 : Nat.Prime 400157759 := by
  apply prime_by_order _ 17 [(2, 1), (7, 1), (11, 1), (13, 1), (101, 1), (1979, 1)] (by decide)
  · change (17 : ZMod 400157759) ^ 400157758 = 1
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> constructor
    all_goals first
      | (apply Nat.prime_def_minFac.mpr; decide +kernel)
      | (simp only [Nat.reduceSub, Nat.reduceDiv, Nat.cast_ofNat]; reduce_mod_char; decide)

private theorem prime_1238016811 : Nat.Prime 1238016811 := by
  apply prime_by_order _ 2 [(2, 1), (3, 1), (5, 1), (131, 1), (199, 1), (1583, 1)] (by decide)
  · change (2 : ZMod 1238016811) ^ 1238016810 = 1
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> constructor
    all_goals first
      | (apply Nat.prime_def_minFac.mpr; decide +kernel)
      | (simp only [Nat.reduceSub, Nat.reduceDiv, Nat.cast_ofNat]; reduce_mod_char; decide)

private theorem prime_2644830271 : Nat.Prime 2644830271 := by
  apply prime_by_order _ 3 [(2, 1), (3, 2), (5, 1), (283, 1), (103841, 1)] (by decide)
  · change (3 : ZMod 2644830271) ^ 2644830270 = 1
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> constructor
    all_goals first
      | exact prime_103841
      | (apply Nat.prime_def_minFac.mpr; decide +kernel)
      | (simp only [Nat.reduceSub, Nat.reduceDiv, Nat.cast_ofNat]; reduce_mod_char; decide)

private theorem prime_443515176107 : Nat.Prime 443515176107 := by
  apply prime_by_order _ 2 [(2, 1), (179, 1), (739, 1), (1676413, 1)] (by decide)
  · change (2 : ZMod 443515176107) ^ 443515176106 = 1
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> constructor
    all_goals first
      | exact prime_1676413
      | (apply Nat.prime_def_minFac.mpr; decide +kernel)
      | (simp only [Nat.reduceSub, Nat.reduceDiv, Nat.cast_ofNat]; reduce_mod_char; decide)

private theorem prime_6209212465499 : Nat.Prime 6209212465499 := by
  apply prime_by_order _ 6 [(2, 1), (7, 1), (443515176107, 1)] (by decide)
  · change (6 : ZMod 6209212465499) ^ 6209212465498 = 1
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> constructor
    all_goals first
      | exact prime_443515176107
      | (apply Nat.prime_def_minFac.mpr; decide +kernel)
      | (simp only [Nat.reduceSub, Nat.reduceDiv, Nat.cast_ofNat]; reduce_mod_char; decide)

private theorem prime_682241352138637 : Nat.Prime 682241352138637 := by
  apply prime_by_order _ 2 [(2, 2), (3, 1), (19, 1), (2417, 1), (1238016811, 1)] (by decide)
  · change (2 : ZMod 682241352138637) ^ 682241352138636 = 1
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> constructor
    all_goals first
      | exact prime_1238016811
      | (apply Nat.prime_def_minFac.mpr; decide +kernel)
      | (simp only [Nat.reduceSub, Nat.reduceDiv, Nat.cast_ofNat]; reduce_mod_char; decide)

private theorem prime_2847675403826670839 : Nat.Prime 2847675403826670839 := by
  apply prime_by_order _ 7 [(2, 1), (2087, 1), (682241352138637, 1)] (by decide)
  · change (7 : ZMod 2847675403826670839) ^ 2847675403826670838 = 1
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> constructor
    all_goals first
      | exact prime_682241352138637
      | (apply Nat.prime_def_minFac.mpr; decide +kernel)
      | (simp only [Nat.reduceSub, Nat.reduceDiv, Nat.cast_ofNat]; reduce_mod_char; decide)

private theorem prime_39867455653573391747 : Nat.Prime 39867455653573391747 := by
  apply prime_by_order _ 2 [(2, 1), (7, 1), (2847675403826670839, 1)] (by decide)
  · change (2 : ZMod 39867455653573391747) ^ 39867455653573391746 = 1
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> constructor
    all_goals first
      | exact prime_2847675403826670839
      | (apply Nat.prime_def_minFac.mpr; decide +kernel)
      | (simp only [Nat.reduceSub, Nat.reduceDiv, Nat.cast_ofNat]; reduce_mod_char; decide)

private theorem prime_3784777035016336372109699 : Nat.Prime 3784777035016336372109699 := by
  apply prime_by_order _ 2 [(2, 1), (7, 1), (6781, 1), (39867455653573391747, 1)] (by decide)
  · change (2 : ZMod 3784777035016336372109699) ^ 3784777035016336372109698 = 1
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> constructor
    all_goals first
      | exact prime_39867455653573391747
      | (apply Nat.prime_def_minFac.mpr; decide +kernel)
      | (simp only [Nat.reduceSub, Nat.reduceDiv, Nat.cast_ofNat]; reduce_mod_char; decide)

private theorem lower_prime : Nat.Prime 200403918579971328398163416232285793948618145079980910741959192929799 := by
  apply prime_by_order _ 83 [(2, 1), (401, 1), (6793, 1), (1478987, 1), (400157759, 1), (2644830271, 1), (6209212465499, 1), (3784777035016336372109699, 1)] (by decide)
  · change (83 : ZMod 200403918579971328398163416232285793948618145079980910741959192929799) ^ 200403918579971328398163416232285793948618145079980910741959192929798 = 1
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> constructor
    all_goals first
      | exact prime_1478987
      | exact prime_400157759
      | exact prime_2644830271
      | exact prime_6209212465499
      | exact prime_3784777035016336372109699
      | (apply Nat.prime_def_minFac.mpr; decide +kernel)
      | (simp only [Nat.reduceSub, Nat.reduceDiv, Nat.cast_ofNat]; reduce_mod_char; decide)

private theorem upper_prime : Nat.Prime 200403918579971328398163416232285793948618145079980910741959192929801 := by
  apply prime_by_order _ 197 [(2, 3), (3, 4), (5, 2), (7, 2), (11, 2), (13, 2), (17, 4), (19, 2), (23, 2), (29, 2), (31, 2), (37, 2), (41, 2), (43, 2), (47, 2), (53, 2), (59, 2), (61, 4), (67, 2), (71, 2), (73, 2), (79, 2)] (by decide)
  · change (197 : ZMod 200403918579971328398163416232285793948618145079980910741959192929801) ^ 200403918579971328398163416232285793948618145079980910741959192929800 = 1
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> constructor
    all_goals first
      | (apply Nat.prime_def_minFac.mpr; decide +kernel)
      | (simp only [Nat.reduceSub, Nat.reduceDiv, Nat.cast_ofNat]; reduce_mod_char; decide)

/-- A sum and a product determine a pair of natural numbers up to exchange. -/
private theorem root_choices {a b u v : ℕ} (hs : a + b = u + v) (hp : a * b = u * v) :
    a = u ∨ a = v := by
  zify at hs hp ⊢
  have h : ((a : ℤ) - u) * (a - v) = 0 := by linear_combination (a : ℤ) * hs - hp
  rcases mul_eq_zero.mp h with h | h <;> omega

/-- At most two divisors produce any one input; complementary divisors produce the same input. -/
private theorem count_sums (m : ℕ) :
    m.divisors.card ≤ 2 * (m.divisors.image (fun d => 3 * (d + m / d))).card := by
  apply Finset.card_le_mul_card_image
  intro n hn
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hn
  apply le_trans (Finset.card_le_card (t := {u, m / u}) ?_) Finset.card_le_two
  intro a ha
  obtain ⟨ha, he⟩ := Finset.mem_filter.mp ha
  have hp (d : ℕ) (hd : d ∈ m.divisors) : d * (m / d) = m :=
    Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  have h := root_choices (show a + m / a = u + m / u by omega) ((hp a ha).trans (hp u hu).symm)
  simpa only [Finset.mem_insert, Finset.mem_singleton] using h

/-- A square difference yields a positive factor pair with the prescribed sum. -/
private theorem split_of_discriminant {m k t : ℕ} (hm : 0 < m) (h : t ^ 2 + 4 * m = k ^ 2) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ k = a + b ∧ a * b = m := by
  have ht : t < k := by
    by_contra! hn
    have := Nat.pow_le_pow_left hn 2
    omega
  have modsq (x : ℕ) : x ^ 2 % 2 = x % 2 := by
    rw [Nat.pow_mod]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> rw [h]
  have same : t % 2 = k % 2 := by
    have eq := congrArg (fun j : ℕ => j % 2) h
    change (t ^ 2 + 4 * m) % 2 = k ^ 2 % 2 at eq
    rw [Nat.add_mod, Nat.mul_mod 4 m 2, modsq, modsq] at eq
    simpa using eq
  let a := k / 2 - t / 2
  have hk : k = 2 * a + t := by dsimp [a]; omega
  have hab : a * (a + t) = m := by rw [hk] at h; nlinarith only [h]
  exact ⟨a, a + t, by omega, by omega, by omega, hab⟩

/-- Membership in the image of the divisor-sum map is exactly a square test,
including the inputs with `k² < 4m`, where a natural subtraction would truncate. -/
theorem member_iff_discriminant {m k : ℕ} (hm : 0 < m) :
    3 * k ∈ m.divisors.image (fun d => 3 * (d + m / d)) ↔
      ∃ t : ℕ, t ^ 2 + 4 * m = k ^ 2 := by
  constructor
  · intro hn
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hn
    let b := m / a
    have hp : a * b = m := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)
    have hk : k = a + b := by dsimp [b]; omega
    rw [← hp, hk]
    rcases le_total a b with h | h
    · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h
      exact ⟨t, by rw [ht]; ring⟩
    · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h
      exact ⟨t, by rw [ht]; ring⟩
  · rintro ⟨t, ht⟩
    obtain ⟨a, b, ha, _, hk, hp⟩ := split_of_discriminant hm ht
    apply Finset.mem_image.mpr
    refine ⟨a, Nat.mem_divisors.mpr ⟨⟨b, hp.symm⟩, hm.ne'⟩, ?_⟩
    rw [← hp, Nat.mul_div_cancel_left _ ha, hk]

private theorem divisors_prime_power {p : ℕ} (h : p.Prime) (e : ℕ) :
    (p ^ e).divisors.card = e + 1 := by
  rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow h]

/-- Except at the square root, both complementary divisors occur in each fiber. -/
private theorem count_sums_upper {m u : ℕ} (hm : m = u * u) (hpos : 0 < m) :
    2 * ((m.divisors.image (fun d => 3 * (d + m / d))).card - 1) ≤ m.divisors.card := by
  let f := fun d => 3 * (d + m / d)
  let s := m.divisors.image f
  let fiber := fun n => m.divisors.filter (fun d => f d = n)
  have htwo (n : ℕ) (hn : n ∈ s.erase (6 * u)) : 2 ≤ (fiber n).card := by
    obtain ⟨hne, hs⟩ := Finset.mem_erase.mp hn
    obtain ⟨d, hd, heq⟩ := Finset.mem_image.mp hs
    let e := m / d
    have hde : d * e = m := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    have hep : 0 < e := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hde.trans_ne hpos.ne'))
    have hed : e ∈ m.divisors := Nat.mem_divisors.mpr ⟨⟨d, by rwa [mul_comm, eq_comm]⟩, hpos.ne'⟩
    have hediv : m / e = d := by rw [← hde, Nat.mul_div_cancel _ hep]
    have hswap : f e = n := by dsimp [f] at heq ⊢; rw [hediv]; dsimp [e]; omega
    have hdiff : d ≠ e := by
      intro h
      have hu : d * d = u * u := by simpa only [← h] using hde.trans hm
      have hdu : d = u := Nat.mul_self_inj.mp hu
      apply hne
      change 3 * (d + e) = n at heq
      omega
    have hsub : ({d, e} : Finset ℕ) ⊆ fiber n := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hd, heq⟩
      · exact Finset.mem_filter.mpr ⟨hed, hswap⟩
    exact (Finset.card_pair hdiff).symm.trans_le (Finset.card_le_card hsub)
  change 2 * (s.card - 1) ≤ _
  calc
    _ ≤ 2 * (s.erase (6 * u)).card := Nat.mul_le_mul_left _ Finset.pred_card_le_card_erase
    _ = ∑ _i ∈ s.erase (6 * u), 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ i ∈ s.erase (6 * u), (fiber i).card := Finset.sum_le_sum htwo
    _ ≤ ∑ i ∈ s, (fiber i).card := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (by simp)
    _ = _ := (Finset.card_eq_sum_card_image f m.divisors).symm

private theorem count_factors (fs : List (ℕ × ℕ))
    (hp : ∀ f ∈ fs, f.1.Prime)
    (hc : (fs.map (fun f : ℕ × ℕ => f.1 ^ f.2)).Pairwise Nat.Coprime) :
    ((fs.map (fun f : ℕ × ℕ => f.1 ^ f.2)).prod).divisors.card = (fs.map (fun f : ℕ × ℕ => f.2 + 1)).prod := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hc
    simp only [List.map_cons, List.prod_cons]
    rw [(Nat.coprime_list_prod_right_iff.mpr hhead).card_divisors_mul,
      divisors_prime_power (hp f List.mem_cons_self), ih (fun g hg => hp g (List.mem_cons_of_mem _ hg)) htail]

private theorem divisor_count : (11133551032220629355453523124015877441589896948887828374553288496100 : ℕ).divisors.card = 87169610025 := by
  let fs : List (ℕ × ℕ) := [(2, 2), (3, 2), (5, 2), (7, 2), (11, 2), (13, 2), (17, 4), (19, 2), (23, 2), (29, 2), (31, 2), (37, 2), (41, 2), (43, 2), (47, 2), (53, 2), (59, 2), (61, 4), (67, 2), (71, 2), (73, 2), (79, 2)]
  have heq : 11133551032220629355453523124015877441589896948887828374553288496100 = (fs.map (fun f : ℕ × ℕ => f.1 ^ f.2)).prod := by decide
  rw [heq, count_factors fs _ (by decide)]
  · decide
  · intro f hf
    have h : fs.all (fun g => decide g.1.Prime) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp h f hf)

/-- Every factor pair of the certified product supplies an actual tail witness. -/
private theorem from_product {a b : ℕ} (hm : a * b = 11133551032220629355453523124015877441589896948887828374553288496100) :
    100000000 < 3 * (a + b) ∧ (18 * a * b + 1).Prime ∧ (18 * a * b - 1).Prime := by
  rw [Nat.mul_assoc, hm]
  refine ⟨?_, upper_prime, lower_prime⟩
  by_contra! h
  have lim := Nat.mul_le_mul (show a ≤ 100000000 by omega) (show b ≤ 100000000 by omega)
  omega

/-- Exactly this many distinct normalized sums arise from this single product.
Every corresponding original input is above the cutoff and has the required two primes. -/
theorem certified_family :
    let m : ℕ := 11133551032220629355453523124015877441589896948887828374553288496100
    let S := m.divisors.image (fun d => 3 * (d + m / d))
    S.card = 43584805013 ∧
    ∀ n ∈ S, 100000000 < n ∧ 3 ∣ n ∧
      ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime := by
  intro m S
  constructor
  · have lo := count_sums m
    have hi := count_sums_upper (m := m) (u := 3336697623732277805491350682632810) (by decide) (by decide)
    change m.divisors.card ≤ 2 * S.card at lo
    change 2 * (S.card - 1) ≤ m.divisors.card at hi
    have hc : m.divisors.card = 87169610025 := divisor_count
    omega
  · intro n hn
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hn
    let b := m / a
    have hm : a * b = m := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)
    have ha' := Nat.pos_of_mem_divisors ha
    have hb : 0 < b := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hm.trans_ne (by decide : m ≠ 0)))
    obtain ⟨hbound, hp, hq⟩ := from_product hm
    have hcenter : 2 * (3 * a) * (3 * b) = 18 * a * b := by ring
    exact ⟨hbound, ⟨a + b, rfl⟩, 3 * a, 3 * b, by omega, by omega, by dsimp [b]; omega,
      hcenter.symm ▸ hp, hcenter.symm ▸ hq⟩


private theorem modular_decode {L : ℕ} (hL : 0 < L) (d x : ℕ) (hd : d ∈ L.divisors) :
    (9*L*x+d) % (9*L) = d := by
  have hle := Nat.le_of_dvd hL (Nat.dvd_of_mem_divisors hd)
  simp [Nat.add_mod, Nat.mod_eq_of_lt (show d < 9*L by omega)]

/-- Membership can be checked with one remainder and a test for each multiplier. -/
theorem modular_family_iff (L : ℕ) (hL : 0 < L) (T : Finset ℕ) (n : ℕ) :
    n ∈ (T ×ˢ L.divisors).image (fun z => 9*L*(z.1^2*(L/z.2))+z.2) ↔
    (let d := n%(9*L)
     ∃ t ∈ T, d ∣ L ∧ n=9*L*(t^2*(L/d))+d) := by
  constructor
  · intro hn
    obtain ⟨⟨t,d⟩,hz,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨ht,hd⟩ := Finset.mem_product.mp hz
    dsimp only
    rw [modular_decode hL d _ hd]
    exact ⟨t,ht,Nat.dvd_of_mem_divisors hd,rfl⟩
  · rintro ⟨t,ht,hd,he⟩
    exact Finset.mem_image.mpr ⟨(t,n%(9*L)),Finset.mem_product.mpr
      ⟨ht,Nat.mem_divisors.mpr ⟨hd,hL.ne'⟩⟩,he.symm⟩

/-- The remainder modulo 9L recovers the divisor. Once the divisor is known,
the quotient determines the positive square multiplier. Thus different
centers in the family never produce the same input. -/
theorem modular_family_card (L : ℕ) (hL : 0 < L) (T : Finset ℕ) :
    ((T ×ˢ L.divisors).image (fun z => 9*L*(z.1^2*(L/z.2))+z.2)).card =
      T.card * L.divisors.card := by
  rw [Finset.card_image_of_injOn, Finset.card_product]
  rintro ⟨t,d⟩ hx ⟨u,e⟩ hy h
  obtain ⟨_,hd⟩ := Finset.mem_product.mp hx
  obtain ⟨_,he⟩ := Finset.mem_product.mp hy
  change 9*L*(t^2*(L/d))+d = 9*L*(u^2*(L/e))+e at h
  have hde : d=e := by
    have eq := congrArg (fun n => n%(9*L)) h
    simpa only [modular_decode hL d _ hd, modular_decode hL e _ he] using eq
  subst e
  have hq := Nat.div_pos (Nat.le_of_dvd hL (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd)
  have hsq : t^2=u^2 := Nat.eq_of_mul_eq_mul_right hq
    (Nat.eq_of_mul_eq_mul_left (show 0 < 9*L by omega) (Nat.add_right_cancel h))
  have ht : t=u := Nat.mul_self_inj.mp (by simpa [pow_two] using hsq)
  simp [ht]

/-- Every member of the modular family has a normalized twin witness above
the cutoff, provided that the indicated centers have twin primes. -/
theorem modular_family_witness (L : ℕ) (hL : 100000000 < L) (h3 : ¬ 3 ∣ L) (T : Finset ℕ)
    (primes : ∀ t ∈ T, 0 < t ∧ (18*(L*t)^2+1).Prime ∧ (18*(L*t)^2-1).Prime)
    {n : ℕ} (hn : n ∈ (T ×ˢ L.divisors).image (fun z => 9*L*(z.1^2*(L/z.2))+z.2)) :
    100000300 < n ∧ ¬ 3 ∣ n ∧ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n=3*a+b ∧
      (6*a*b+1).Prime ∧ (6*a*b-1).Prime := by
  obtain ⟨⟨t,d⟩,hz,rfl⟩ := Finset.mem_image.mp hn
  obtain ⟨ht,hd⟩ := Finset.mem_product.mp hz
  obtain ⟨htpos,hp,hm⟩ := primes t ht
  have hdvd := Nat.dvd_of_mem_divisors hd
  have hdpos := Nat.pos_of_mem_divisors hd
  have hdiv := Nat.div_mul_cancel hdvd
  have hq := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hdpos
  have hy : 0 < t^2*(L/d) := by positivity
  have hbound := Nat.le_mul_of_pos_right (9*L) hy
  let a := 3*L*(t^2*(L/d))
  have hcenter : 6*a*d=18*(L*t)^2 := by
    calc
      6*a*d = 18*L*t^2*((L/d)*d) := by dsimp [a]; ring
      _ = _ := by rw [hdiv]; ring
  change 100000300 < 9*L*(t^2*(L/d))+d ∧ ¬ 3 ∣ 9*L*(t^2*(L/d))+d ∧ _
  refine ⟨by omega, ?_, a,d,by dsimp [a]; positivity,hdpos,?_,hcenter.symm ▸ hp,hcenter.symm ▸ hm⟩
  · have he : 9*L*(t^2*(L/d))=3*a := by dsimp [a]; ring
    rw [he]; intro h; exact h3 ((show 3 ∣ d by omega).trans hdvd)
  · dsimp [a]; ring

/-- Direct witness from the decoded positive divisor and a certified multiplier. -/
private theorem decoded_witness {L t d n : ℕ} (hL : 0 < L) (hd : d ∣ L)
    (heq : n=9*L*(t^2*(L/d))+d)
    (hp : 0 < t ∧ (18*(L*t)^2+1).Prime ∧ (18*(L*t)^2-1).Prime) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n=3*a+b ∧ (6*a*b+1).Prime ∧ (6*a*b-1).Prime := by
  let a := 3*L*(t^2*(L/d))
  have hdpos := Nat.pos_of_dvd_of_pos hd hL
  have hq := Nat.div_pos (Nat.le_of_dvd hL hd) hdpos
  have ht := hp.1
  have hcenter : 6*a*d=18*(L*t)^2 := by
    calc
      6*a*d = 18*L*t^2*((L/d)*d) := by dsimp [a]; ring
      _ = _ := by rw [Nat.div_mul_cancel hd]; ring
  refine ⟨a,d,by dsimp [a]; positivity,hdpos,?_,hcenter.symm ▸ hp.2.1,hcenter.symm ▸ hp.2.2⟩
  rw [heq]; dsimp [a]; ring




private theorem binpow_eq {M : Type*} [Monoid M] (n : ℕ) (g : M) : npowBinRec n g = g^n := by
  induction n with
  | zero => simp [npowBinRec_zero]
  | succ n ih => rw [npowBinRec_succ, ih, pow_succ]

/-- A Lucas certificate in which factors carry primality proofs. Binary
exponentiation keeps all arithmetic inside the residue ring. -/
private theorem lucas (p g : ℕ) (fs : List ({q : ℕ // q.Prime} × ℕ))
    (checks : (decide (p-1=(fs.map (fun f => f.1.val^f.2)).prod) &&
      decide (npowBinRec (p-1) (g : ZMod p) = 1) &&
      fs.all (fun f => decide (npowBinRec ((p-1)/f.1.val) (g : ZMod p) ≠ 1))) = true := by decide +kernel) :
    p.Prime := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at checks
  obtain ⟨⟨hf,hpow⟩,ht⟩ := checks
  apply prime_by_order p g (fs.map fun f => (f.1.val,f.2))
  · simpa [List.map_map, Function.comp_def] using hf
  · simpa only [binpow_eq] using hpow
  · intro f h
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    exact ⟨z.1.property, by simpa only [decide_eq_true_eq,binpow_eq] using List.all_eq_true.mp ht z hz⟩



namespace NonmultipleCertificates

/-- For small primes reduce the least-factor test in the kernel.
The Lucas tests above are likewise discharged separately at each use. -/
private theorem small (p : ℕ)
    (test : 2 ≤ p ∧ p.minFac = p := by decide +kernel) : p.Prime :=
  Nat.prime_def_minFac.mpr test



private theorem c0 : Nat.Prime 2 := small _

private theorem c1 : Nat.Prime 3 := small _

private theorem c2 : Nat.Prime 5 := small _

private theorem c3 : Nat.Prime 7 := small _

private theorem c4 : Nat.Prime 11 := small _

private theorem c5 : Nat.Prime 13 := small _

private theorem c6 : Nat.Prime 17 := small _

private theorem c7 : Nat.Prime 19 := small _

private theorem c8 : Nat.Prime 23 := small _

private theorem c9 : Nat.Prime 29 := small _

private theorem c10 : Nat.Prime 31 := small _

private theorem c11 : Nat.Prime 37 := small _

private theorem c12 : Nat.Prime 41 := small _

private theorem c13 : Nat.Prime 43 := small _

private theorem c14 : Nat.Prime 47 := small _

private theorem c15 : Nat.Prime 53 := small _

private theorem c16 : Nat.Prime 59 := small _

private theorem c17 : Nat.Prime 61 := small _

private theorem c18 : Nat.Prime 67 := small _

private theorem c19 : Nat.Prime 71 := small _

private theorem c20 : Nat.Prime 73 := small _

private theorem c21 : Nat.Prime 79 := small _

private theorem c22 : Nat.Prime 83 := small _

private theorem c23 : Nat.Prime 89 := small _

private theorem c24 : Nat.Prime 97 := small _

private theorem c25 : Nat.Prime 101 := small _

private theorem c26 : Nat.Prime 103 := small _

private theorem c27 : Nat.Prime 107 := small _

private theorem c28 : Nat.Prime 109 := small _

private theorem c29 : Nat.Prime 113 := small _

private theorem c30 : Nat.Prime 127 := small _

private theorem c31 : Nat.Prime 131 := small _

private theorem c32 : Nat.Prime 137 := small _

private theorem c33 : Nat.Prime 139 := small _

private theorem c34 : Nat.Prime 149 := small _

private theorem c35 : Nat.Prime 151 := small _

private theorem c36 : Nat.Prime 157 := small _

private theorem c37 : Nat.Prime 163 := small _

private theorem c38 : Nat.Prime 167 := small _

private theorem c39 : Nat.Prime 173 := small _

private theorem c40 : Nat.Prime 179 := small _

private theorem c41 : Nat.Prime 181 := small _

private theorem c42 : Nat.Prime 191 := small _

private theorem c43 : Nat.Prime 193 := small _

private theorem c44 : Nat.Prime 197 := small _

private theorem c45 : Nat.Prime 199 := small _

private theorem c46 : Nat.Prime 211 := small _

private theorem c47 : Nat.Prime 223 := small _

private theorem c48 : Nat.Prime 227 := small _

private theorem c49 : Nat.Prime 229 := small _

private theorem c50 : Nat.Prime 233 := small _

private theorem c51 : Nat.Prime 239 := small _

private theorem c52 : Nat.Prime 241 := small _

private theorem c53 : Nat.Prime 251 := small _

private theorem c54 : Nat.Prime 257 := small _

private theorem c55 : Nat.Prime 263 := small _

private theorem c56 : Nat.Prime 269 := small _

private theorem c57 : Nat.Prime 271 := small _

private theorem c58 : Nat.Prime 277 := small _

private theorem c59 : Nat.Prime 281 := small _

private theorem c60 : Nat.Prime 283 := small _

private theorem c61 : Nat.Prime 293 := small _

private theorem c62 : Nat.Prime 307 := small _

private theorem c63 : Nat.Prime 311 := small _

private theorem c64 : Nat.Prime 313 := small _

private theorem c65 : Nat.Prime 317 := small _

private theorem c66 : Nat.Prime 331 := small _

private theorem c67 : Nat.Prime 337 := small _

private theorem c68 : Nat.Prime 347 := small _

private theorem c69 : Nat.Prime 353 := small _

private theorem c70 : Nat.Prime 367 := small _

private theorem c71 : Nat.Prime 373 := small _

private theorem c72 : Nat.Prime 379 := small _

private theorem c73 : Nat.Prime 383 := small _

private theorem c74 : Nat.Prime 389 := small _

private theorem c75 : Nat.Prime 397 := small _

private theorem c76 : Nat.Prime 401 := small _

private theorem c77 : Nat.Prime 409 := small _

private theorem c78 : Nat.Prime 419 := small _

private theorem c79 : Nat.Prime 421 := small _

private theorem c80 : Nat.Prime 431 := small _

private theorem c81 : Nat.Prime 439 := small _

private theorem c82 : Nat.Prime 443 := small _

private theorem c83 : Nat.Prime 449 := small _

private theorem c84 : Nat.Prime 457 := small _

private theorem c85 : Nat.Prime 461 := small _

private theorem c86 : Nat.Prime 463 := small _

private theorem c87 : Nat.Prime 467 := small _

private theorem c88 : Nat.Prime 479 := small _

private theorem c89 : Nat.Prime 487 := small _

private theorem c90 : Nat.Prime 491 := small _

private theorem c91 : Nat.Prime 499 := small _

private theorem c92 : Nat.Prime 503 := small _

private theorem c93 : Nat.Prime 521 := small _

private theorem c94 : Nat.Prime 523 := small _

private theorem c95 : Nat.Prime 541 := small _

private theorem c96 : Nat.Prime 557 := small _

private theorem c97 : Nat.Prime 563 := small _

private theorem c98 : Nat.Prime 569 := small _

private theorem c99 : Nat.Prime 571 := small _

private theorem c100 : Nat.Prime 577 := small _

private theorem c101 : Nat.Prime 587 := small _

private theorem c102 : Nat.Prime 593 := small _

private theorem c103 : Nat.Prime 599 := small _

private theorem c104 : Nat.Prime 607 := small _

private theorem c105 : Nat.Prime 613 := small _

private theorem c106 : Nat.Prime 617 := small _

private theorem c107 : Nat.Prime 619 := small _

private theorem c108 : Nat.Prime 641 := small _

private theorem c109 : Nat.Prime 643 := small _

private theorem c110 : Nat.Prime 647 := small _

private theorem c111 : Nat.Prime 659 := small _

private theorem c112 : Nat.Prime 661 := small _

private theorem c113 : Nat.Prime 673 := small _

private theorem c114 : Nat.Prime 677 := small _

private theorem c115 : Nat.Prime 683 := small _

private theorem c116 : Nat.Prime 691 := small _

private theorem c117 : Nat.Prime 701 := small _

private theorem c118 : Nat.Prime 709 := small _

private theorem c119 : Nat.Prime 719 := small _

private theorem c120 : Nat.Prime 727 := small _

private theorem c121 : Nat.Prime 733 := small _

private theorem c122 : Nat.Prime 739 := small _

private theorem c123 : Nat.Prime 743 := small _

private theorem c124 : Nat.Prime 751 := small _

private theorem c125 : Nat.Prime 757 := small _

private theorem c126 : Nat.Prime 761 := small _

private theorem c127 : Nat.Prime 769 := small _

private theorem c128 : Nat.Prime 773 := small _

private theorem c129 : Nat.Prime 787 := small _

private theorem c130 : Nat.Prime 809 := small _

private theorem c131 : Nat.Prime 821 := small _

private theorem c132 : Nat.Prime 823 := small _

private theorem c133 : Nat.Prime 829 := small _

private theorem c134 : Nat.Prime 857 := small _

private theorem c135 : Nat.Prime 859 := small _

private theorem c136 : Nat.Prime 863 := small _

private theorem c137 : Nat.Prime 881 := small _

private theorem c138 : Nat.Prime 883 := small _

private theorem c139 : Nat.Prime 887 := small _

private theorem c140 : Nat.Prime 911 := small _

private theorem c141 : Nat.Prime 919 := small _

private theorem c142 : Nat.Prime 929 := small _

private theorem c143 : Nat.Prime 937 := small _

private theorem c144 : Nat.Prime 967 := small _

private theorem c145 : Nat.Prime 971 := small _

private theorem c146 : Nat.Prime 977 := small _

private theorem c147 : Nat.Prime 991 := small _

private theorem c148 : Nat.Prime 997 := small _

private theorem c149 : Nat.Prime 1009 := small _

private theorem c150 : Nat.Prime 1013 := small _

private theorem c151 : Nat.Prime 1021 := small _

private theorem c152 : Nat.Prime 1031 := small _

private theorem c153 : Nat.Prime 1039 := small _

private theorem c154 : Nat.Prime 1049 := small _

private theorem c155 : Nat.Prime 1061 := small _

private theorem c156 : Nat.Prime 1069 := small _

private theorem c157 : Nat.Prime 1087 := small _

private theorem c158 : Nat.Prime 1093 := small _

private theorem c159 : Nat.Prime 1097 := small _

private theorem c160 : Nat.Prime 1103 := small _

private theorem c161 : Nat.Prime 1117 := small _

private theorem c162 : Nat.Prime 1123 := small _

private theorem c163 : Nat.Prime 1129 := small _

private theorem c164 : Nat.Prime 1151 := small _

private theorem c165 : Nat.Prime 1171 := small _

private theorem c166 : Nat.Prime 1181 := small _

private theorem c167 : Nat.Prime 1187 := small _

private theorem c168 : Nat.Prime 1193 := small _

private theorem c169 : Nat.Prime 1201 := small _

private theorem c170 : Nat.Prime 1223 := small _

private theorem c171 : Nat.Prime 1229 := small _

private theorem c172 : Nat.Prime 1277 := small _

private theorem c173 : Nat.Prime 1279 := small _

private theorem c174 : Nat.Prime 1289 := small _

private theorem c175 : Nat.Prime 1303 := small _

private theorem c176 : Nat.Prime 1307 := small _

private theorem c177 : Nat.Prime 1327 := small _

private theorem c178 : Nat.Prime 1367 := small _

private theorem c179 : Nat.Prime 1373 := small _

private theorem c180 : Nat.Prime 1381 := small _

private theorem c181 : Nat.Prime 1409 := small _

private theorem c182 : Nat.Prime 1423 := small _

private theorem c183 : Nat.Prime 1427 := small _

private theorem c184 : Nat.Prime 1429 := small _

private theorem c185 : Nat.Prime 1433 := small _

private theorem c186 : Nat.Prime 1439 := small _

private theorem c187 : Nat.Prime 1447 := small _

private theorem c188 : Nat.Prime 1451 := small _

private theorem c189 : Nat.Prime 1453 := small _

private theorem c190 : Nat.Prime 1459 := small _

private theorem c191 : Nat.Prime 1481 := small _

private theorem c192 : Nat.Prime 1483 := small _

private theorem c193 : Nat.Prime 1487 := small _

private theorem c194 : Nat.Prime 1489 := small _

private theorem c195 : Nat.Prime 1493 := small _

private theorem c196 : Nat.Prime 1499 := small _

private theorem c197 : Nat.Prime 1523 := small _

private theorem c198 : Nat.Prime 1531 := small _

private theorem c199 : Nat.Prime 1543 := small _

private theorem c200 : Nat.Prime 1567 := small _

private theorem c201 : Nat.Prime 1571 := small _

private theorem c202 : Nat.Prime 1583 := small _

private theorem c203 : Nat.Prime 1597 := small _

private theorem c204 : Nat.Prime 1601 := small _

private theorem c205 : Nat.Prime 1613 := small _

private theorem c206 : Nat.Prime 1619 := small _

private theorem c207 : Nat.Prime 1621 := small _

private theorem c208 : Nat.Prime 1627 := small _

private theorem c209 : Nat.Prime 1667 := small _

private theorem c210 : Nat.Prime 1669 := small _

private theorem c211 : Nat.Prime 1697 := small _

private theorem c212 : Nat.Prime 1699 := small _

private theorem c213 : Nat.Prime 1709 := small _

private theorem c214 : Nat.Prime 1721 := small _

private theorem c215 : Nat.Prime 1723 := small _

private theorem c216 : Nat.Prime 1753 := small _

private theorem c217 : Nat.Prime 1801 := small _

private theorem c218 : Nat.Prime 1831 := small _

private theorem c219 : Nat.Prime 1873 := small _

private theorem c220 : Nat.Prime 1889 := small _

private theorem c221 : Nat.Prime 1901 := small _

private theorem c222 : Nat.Prime 1913 := small _

private theorem c223 : Nat.Prime 1931 := small _

private theorem c224 : Nat.Prime 1951 := small _

private theorem c225 : Nat.Prime 1973 := small _

private theorem c226 : Nat.Prime 1979 := small _

private theorem c227 : Nat.Prime 1999 := small _

private theorem c228 : Nat.Prime 2011 := small _

private theorem c229 : Nat.Prime 2027 := small _

private theorem c230 : Nat.Prime 2029 := small _

private theorem c231 : Nat.Prime 2039 := small _

private theorem c232 : Nat.Prime 2053 := small _

private theorem c233 : Nat.Prime 2129 := small _

private theorem c234 : Nat.Prime 2131 := small _

private theorem c235 : Nat.Prime 2141 := small _

private theorem c236 : Nat.Prime 2161 := small _

private theorem c237 : Nat.Prime 2207 := small _

private theorem c238 : Nat.Prime 2213 := small _

private theorem c239 : Nat.Prime 2221 := small _

private theorem c240 : Nat.Prime 2239 := small _

private theorem c241 : Nat.Prime 2267 := small _

private theorem c242 : Nat.Prime 2273 := small _

private theorem c243 : Nat.Prime 2281 := small _

private theorem c244 : Nat.Prime 2293 := small _

private theorem c245 : Nat.Prime 2309 := small _

private theorem c246 : Nat.Prime 2339 := small _

private theorem c247 : Nat.Prime 2371 := small _

private theorem c248 : Nat.Prime 2417 := small _

private theorem c249 : Nat.Prime 2459 := small _

private theorem c250 : Nat.Prime 2467 := small _

private theorem c251 : Nat.Prime 2473 := small _

private theorem c252 : Nat.Prime 2531 := small _

private theorem c253 : Nat.Prime 2539 := small _

private theorem c254 : Nat.Prime 2557 := small _

private theorem c255 : Nat.Prime 2671 := small _

private theorem c256 : Nat.Prime 2707 := small _

private theorem c257 : Nat.Prime 2713 := small _

private theorem c258 : Nat.Prime 2719 := small _

private theorem c259 : Nat.Prime 2729 := small _

private theorem c260 : Nat.Prime 2731 := small _

private theorem c261 : Nat.Prime 2843 := small _

private theorem c262 : Nat.Prime 2851 := small _

private theorem c263 : Nat.Prime 2857 := small _

private theorem c264 : Nat.Prime 2879 := small _

private theorem c265 : Nat.Prime 2887 := small _

private theorem c266 : Nat.Prime 2897 := small _

private theorem c267 : Nat.Prime 2909 := small _

private theorem c268 : Nat.Prime 2917 := small _

private theorem c269 : Nat.Prime 2963 := small _

private theorem c270 : Nat.Prime 3001 := small _

private theorem c271 : Nat.Prime 3061 := small _

private theorem c272 : Nat.Prime 3083 := small _

private theorem c273 : Nat.Prime 3089 := small _

private theorem c274 : Nat.Prime 3109 := small _

private theorem c275 : Nat.Prime 3121 := small _

private theorem c276 : Nat.Prime 3137 := small _

private theorem c277 : Nat.Prime 3221 := small _

private theorem c278 : Nat.Prime 3251 := small _

private theorem c279 : Nat.Prime 3259 := small _

private theorem c280 : Nat.Prime 3299 := small _

private theorem c281 : Nat.Prime 3313 := small _

private theorem c282 : Nat.Prime 3371 := small _

private theorem c283 : Nat.Prime 3433 := small _

private theorem c284 : Nat.Prime 3461 := small _

private theorem c285 : Nat.Prime 3463 := small _

private theorem c286 : Nat.Prime 3491 := small _

private theorem c287 : Nat.Prime 3511 := small _

private theorem c288 : Nat.Prime 3557 := small _

private theorem c289 : Nat.Prime 3617 := small _

private theorem c290 : Nat.Prime 3623 := small _

private theorem c291 : Nat.Prime 3631 := small _

private theorem c292 : Nat.Prime 3637 := small _

private theorem c293 : Nat.Prime 3643 := small _

private theorem c294 : Nat.Prime 3677 := small _

private theorem c295 : Nat.Prime 3697 := small _

private theorem c296 : Nat.Prime 3709 := small _

private theorem c297 : Nat.Prime 3719 := small _

private theorem c298 : Nat.Prime 3727 := small _

private theorem c299 : Nat.Prime 3797 := small _

private theorem c300 : Nat.Prime 3803 := small _

private theorem c301 : Nat.Prime 3823 := small _

private theorem c302 : Nat.Prime 3863 := small _

private theorem c303 : Nat.Prime 3919 := small _

private theorem c304 : Nat.Prime 3931 := small _

private theorem c305 : Nat.Prime 4007 := small _

private theorem c306 : Nat.Prime 4049 := small _

private theorem c307 : Nat.Prime 4057 := small _

private theorem c308 : Nat.Prime 4091 := small _

private theorem c309 : Nat.Prime 4177 := small _

private theorem c310 : Nat.Prime 4243 := small _

private theorem c311 : Nat.Prime 4253 := small _

private theorem c312 : Nat.Prime 4357 := small _

private theorem c313 : Nat.Prime 4363 := small _

private theorem c314 : Nat.Prime 4391 := small _

private theorem c315 : Nat.Prime 4517 := small _

private theorem c316 : Nat.Prime 4603 := small _

private theorem c317 : Nat.Prime 4721 := small _

private theorem c318 : Nat.Prime 4801 := small _

private theorem c319 : Nat.Prime 4817 := small _

private theorem c320 : Nat.Prime 4889 := small _

private theorem c321 : Nat.Prime 4967 := small _

private theorem c322 : Nat.Prime 4993 := small _

private theorem c323 : Nat.Prime 4999 := small _

private theorem c324 : Nat.Prime 5003 := small _

private theorem c325 : Nat.Prime 5009 := small _

private theorem c326 : Nat.Prime 5051 := small _

private theorem c327 : Nat.Prime 5107 := small _

private theorem c328 : Nat.Prime 5113 := small _

private theorem c329 : Nat.Prime 5119 := small _

private theorem c330 : Nat.Prime 5189 := small _

private theorem c331 : Nat.Prime 5197 := small _

private theorem c332 : Nat.Prime 5279 := small _

private theorem c333 : Nat.Prime 5323 := small _

private theorem c334 : Nat.Prime 5347 := small _

private theorem c335 : Nat.Prime 5351 := small _

private theorem c336 : Nat.Prime 5387 := small _

private theorem c337 : Nat.Prime 5399 := small _

private theorem c338 : Nat.Prime 5437 := small _

private theorem c339 : Nat.Prime 5441 := small _

private theorem c340 : Nat.Prime 5449 := small _

private theorem c341 : Nat.Prime 5527 := small _

private theorem c342 : Nat.Prime 5531 := small _

private theorem c343 : Nat.Prime 5573 := small _

private theorem c344 : Nat.Prime 5639 := small _

private theorem c345 : Nat.Prime 5651 := small _

private theorem c346 : Nat.Prime 5659 := small _

private theorem c347 : Nat.Prime 5779 := small _

private theorem c348 : Nat.Prime 5783 := small _

private theorem c349 : Nat.Prime 5801 := small _

private theorem c350 : Nat.Prime 5807 := small _

private theorem c351 : Nat.Prime 5881 := small _

private theorem c352 : Nat.Prime 5939 := small _

private theorem c353 : Nat.Prime 5987 := small _

private theorem c354 : Nat.Prime 6047 := small _

private theorem c355 : Nat.Prime 6053 := small _

private theorem c356 : Nat.Prime 6101 := small _

private theorem c357 : Nat.Prime 6131 := small _

private theorem c358 : Nat.Prime 6247 := small _

private theorem c359 : Nat.Prime 6323 := small _

private theorem c360 : Nat.Prime 6353 := small _

private theorem c361 : Nat.Prime 6529 := small _

private theorem c362 : Nat.Prime 6569 := small _

private theorem c363 : Nat.Prime 6571 := small _

private theorem c364 : Nat.Prime 6577 := small _

private theorem c365 : Nat.Prime 6803 := small _

private theorem c366 : Nat.Prime 6827 := small _

private theorem c367 : Nat.Prime 6833 := small _

private theorem c368 : Nat.Prime 6857 := small _

private theorem c369 : Nat.Prime 7193 := small _

private theorem c370 : Nat.Prime 7297 := small _

private theorem c371 : Nat.Prime 7309 := small _

private theorem c372 : Nat.Prime 7369 := small _

private theorem c373 : Nat.Prime 7393 := small _

private theorem c374 : Nat.Prime 7529 := small _

private theorem c375 : Nat.Prime 7547 := small _

private theorem c376 : Nat.Prime 7559 := small _

private theorem c377 : Nat.Prime 7591 := small _

private theorem c378 : Nat.Prime 7699 := small _

private theorem c379 : Nat.Prime 7717 := small _

private theorem c380 : Nat.Prime 7723 := small _

private theorem c381 : Nat.Prime 7727 := small _

private theorem c382 : Nat.Prime 7823 := small _

private theorem c383 : Nat.Prime 7879 := small _

private theorem c384 : Nat.Prime 8059 := small _

private theorem c385 : Nat.Prime 8117 := small _

private theorem c386 : Nat.Prime 8171 := small _

private theorem c387 : Nat.Prime 8297 := small _

private theorem c388 : Nat.Prime 8389 := small _

private theorem c389 : Nat.Prime 8431 := small _

private theorem c390 : Nat.Prime 8447 := small _

private theorem c391 : Nat.Prime 8461 := small _

private theorem c392 : Nat.Prime 8923 := small _

private theorem c393 : Nat.Prime 8963 := small _

private theorem c394 : Nat.Prime 9181 := small _

private theorem c395 : Nat.Prime 9203 := small _

private theorem c396 : Nat.Prime 9337 := small _

private theorem c397 : Nat.Prime 9413 := small _

private theorem c398 : Nat.Prime 9467 := small _

private theorem c399 : Nat.Prime 9719 := small _

private theorem c400 : Nat.Prime 9721 := small _

private theorem c401 : Nat.Prime 9851 := small _

private theorem c402 : Nat.Prime 9901 := small _

private theorem c403 : Nat.Prime 10061 :=
  lucas _ 3 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 1), (⟨_, c92⟩, 1)]

private theorem c404 : Nat.Prime 10091 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c149⟩, 1)]

private theorem c405 : Nat.Prime 10103 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c326⟩, 1)]

private theorem c406 : Nat.Prime 10253 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c4⟩, 1), (⟨_, c50⟩, 1)]

private theorem c407 : Nat.Prime 10313 :=
  lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c174⟩, 1)]

private theorem c408 : Nat.Prime 10337 :=
  lucas _ 3 [(⟨_, c0⟩, 5), (⟨_, c6⟩, 1), (⟨_, c7⟩, 1)]

private theorem c409 : Nat.Prime 10531 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 4), (⟨_, c2⟩, 1), (⟨_, c5⟩, 1)]

private theorem c410 : Nat.Prime 10613 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c3⟩, 1), (⟨_, c72⟩, 1)]

private theorem c411 : Nat.Prime 10883 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c339⟩, 1)]

private theorem c412 : Nat.Prime 10979 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c4⟩, 1), (⟨_, c91⟩, 1)]

private theorem c413 : Nat.Prime 11057 :=
  lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c116⟩, 1)]

private theorem c414 : Nat.Prime 11117 :=
  lucas _ 3 [(⟨_, c0⟩, 2), (⟨_, c3⟩, 1), (⟨_, c75⟩, 1)]

private theorem c415 : Nat.Prime 11173 :=
  lucas _ 5 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c3⟩, 2), (⟨_, c7⟩, 1)]

private theorem c416 : Nat.Prime 11197 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c63⟩, 1)]

private theorem c417 : Nat.Prime 11261 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 1), (⟨_, c97⟩, 1)]

private theorem c418 : Nat.Prime 11299 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c56⟩, 1)]

private theorem c419 : Nat.Prime 11329 :=
  lucas _ 7 [(⟨_, c0⟩, 6), (⟨_, c1⟩, 1), (⟨_, c16⟩, 1)]

private theorem c420 : Nat.Prime 11497 :=
  lucas _ 7 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c88⟩, 1)]

private theorem c421 : Nat.Prime 11633 :=
  lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c120⟩, 1)]

private theorem c422 : Nat.Prime 11731 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c6⟩, 1), (⟨_, c8⟩, 1)]

private theorem c423 : Nat.Prime 11789 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c3⟩, 1), (⟨_, c79⟩, 1)]

private theorem c424 : Nat.Prime 11839 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c225⟩, 1)]

private theorem c425 : Nat.Prime 11909 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c5⟩, 1), (⟨_, c49⟩, 1)]

private theorem c426 : Nat.Prime 11933 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c7⟩, 1), (⟨_, c36⟩, 1)]

private theorem c427 : Nat.Prime 12049 :=
  lucas _ 13 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c53⟩, 1)]

private theorem c428 : Nat.Prime 12263 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c357⟩, 1)]

private theorem c429 : Nat.Prime 12589 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c154⟩, 1)]

private theorem c430 : Nat.Prime 12791 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c173⟩, 1)]

private theorem c431 : Nat.Prime 12893 :=
  lucas _ 3 [(⟨_, c0⟩, 2), (⟨_, c4⟩, 1), (⟨_, c61⟩, 1)]

private theorem c432 : Nat.Prime 12907 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 3), (⟨_, c51⟩, 1)]

private theorem c433 : Nat.Prime 12953 :=
  lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c206⟩, 1)]

private theorem c434 : Nat.Prime 12959 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c4⟩, 1), (⟨_, c7⟩, 1), (⟨_, c10⟩, 1)]

private theorem c435 : Nat.Prime 13001 :=
  lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c2⟩, 3), (⟨_, c5⟩, 1)]

private theorem c436 : Nat.Prime 13159 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c6⟩, 1), (⟨_, c13⟩, 1)]

private theorem c437 : Nat.Prime 13487 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c4⟩, 1), (⟨_, c105⟩, 1)]

private theorem c438 : Nat.Prime 13627 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c125⟩, 1)]

private theorem c439 : Nat.Prime 13687 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c243⟩, 1)]

private theorem c440 : Nat.Prime 13807 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c5⟩, 1), (⟨_, c16⟩, 1)]

private theorem c441 : Nat.Prime 13859 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c5⟩, 2), (⟨_, c12⟩, 1)]

private theorem c442 : Nat.Prime 13913 :=
  lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c11⟩, 1), (⟨_, c14⟩, 1)]

private theorem c443 : Nat.Prime 14387 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c369⟩, 1)]

private theorem c444 : Nat.Prime 14503 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c248⟩, 1)]

private theorem c445 : Nat.Prime 14537 :=
  lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c8⟩, 1), (⟨_, c21⟩, 1)]

private theorem c446 : Nat.Prime 14549 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c292⟩, 1)]

private theorem c447 : Nat.Prime 14831 :=
  lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c192⟩, 1)]

private theorem c448 : Nat.Prime 15233 :=
  lucas _ 3 [(⟨_, c0⟩, 7), (⟨_, c3⟩, 1), (⟨_, c6⟩, 1)]

private theorem c449 : Nat.Prime 15361 :=
  lucas _ 7 [(⟨_, c0⟩, 10), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1)]

private theorem c450 : Nat.Prime 15373 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c3⟩, 1), (⟨_, c17⟩, 1)]

private theorem c451 : Nat.Prime 15377 :=
  lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c10⟩, 2)]

private theorem c452 : Nat.Prime 15583 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c3⟩, 2), (⟨_, c15⟩, 1)]

private theorem c453 : Nat.Prime 15601 :=
  lucas _ 23 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c2⟩, 2), (⟨_, c5⟩, 1)]

private theorem c454 : Nat.Prime 15647 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c382⟩, 1)]

private theorem c455 : Nat.Prime 16229 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c307⟩, 1)]

private theorem c456 : Nat.Prime 16253 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c6⟩, 1), (⟨_, c51⟩, 1)]

private theorem c457 : Nat.Prime 16381 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c5⟩, 1)]

private theorem c458 : Nat.Prime 16573 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c180⟩, 1)]

private theorem c459 : Nat.Prime 16759 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c3⟩, 2), (⟨_, c7⟩, 1)]

private theorem c460 : Nat.Prime 17053 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c3⟩, 2), (⟨_, c9⟩, 1)]

private theorem c461 : Nat.Prime 17231 :=
  lucas _ 13 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c215⟩, 1)]

private theorem c462 : Nat.Prime 17467 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c12⟩, 1), (⟨_, c19⟩, 1)]

private theorem c463 : Nat.Prime 17609 :=
  lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c10⟩, 1), (⟨_, c19⟩, 1)]

private theorem c464 : Nat.Prime 17863 :=
  lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c5⟩, 1), (⟨_, c49⟩, 1)]

private theorem c465 : Nat.Prime 17929 :=
  lucas _ 11 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 3), (⟨_, c22⟩, 1)]

private theorem c466 : Nat.Prime 18181 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c25⟩, 1)]

private theorem c467 : Nat.Prime 18379 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c151⟩, 1)]

private theorem c468 : Nat.Prime 18427 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c11⟩, 1), (⟨_, c22⟩, 1)]

private theorem c469 : Nat.Prime 18457 :=
  lucas _ 5 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c127⟩, 1)]

private theorem c470 : Nat.Prime 18691 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c23⟩, 1)]

private theorem c471 : Nat.Prime 18797 :=
  lucas _ 3 [(⟨_, c0⟩, 2), (⟨_, c11⟩, 1), (⟨_, c30⟩, 1)]

private theorem c472 : Nat.Prime 18911 :=
  lucas _ 14 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c10⟩, 1), (⟨_, c17⟩, 1)]

private theorem c473 : Nat.Prime 18913 :=
  lucas _ 7 [(⟨_, c0⟩, 5), (⟨_, c1⟩, 1), (⟨_, c44⟩, 1)]

private theorem c474 : Nat.Prime 19417 :=
  lucas _ 5 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c130⟩, 1)]

private theorem c475 : Nat.Prime 19603 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 4), (⟨_, c4⟩, 2)]

private theorem c476 : Nat.Prime 19861 :=
  lucas _ 11 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c66⟩, 1)]

private theorem c477 : Nat.Prime 20123 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c403⟩, 1)]

private theorem c478 : Nat.Prime 20183 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c404⟩, 1)]

private theorem c479 : Nat.Prime 20333 :=
  lucas _ 3 [(⟨_, c0⟩, 2), (⟨_, c5⟩, 1), (⟨_, c6⟩, 1), (⟨_, c8⟩, 1)]

private theorem c480 : Nat.Prime 20477 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c329⟩, 1)]

private theorem c481 : Nat.Prime 20627 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c407⟩, 1)]

private theorem c482 : Nat.Prime 20771 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c10⟩, 1), (⟨_, c18⟩, 1)]

private theorem c483 : Nat.Prime 20849 :=
  lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c175⟩, 1)]

private theorem c484 : Nat.Prime 20887 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c16⟩, 2)]

private theorem c485 : Nat.Prime 20903 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c195⟩, 1)]

private theorem c486 : Nat.Prime 21023 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c8⟩, 1), (⟨_, c84⟩, 1)]

private theorem c487 : Nat.Prime 21149 :=
  lucas _ 3 [(⟨_, c0⟩, 2), (⟨_, c6⟩, 1), (⟨_, c63⟩, 1)]

private theorem c488 : Nat.Prime 21863 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c6⟩, 1), (⟨_, c109⟩, 1)]

private theorem c489 : Nat.Prime 22093 :=
  lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c55⟩, 1)]

private theorem c490 : Nat.Prime 22349 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c11⟩, 1), (⟨_, c35⟩, 1)]

private theorem c491 : Nat.Prime 22391 :=
  lucas _ 13 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c240⟩, 1)]

private theorem c492 : Nat.Prime 22481 :=
  lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c2⟩, 1), (⟨_, c59⟩, 1)]

private theorem c493 : Nat.Prime 22859 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c4⟩, 1), (⟨_, c153⟩, 1)]

private theorem c494 : Nat.Prime 22907 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c5⟩, 1), (⟨_, c137⟩, 1)]

private theorem c495 : Nat.Prime 23773 :=
  lucas _ 5 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c60⟩, 1)]

private theorem c496 : Nat.Prime 24043 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c305⟩, 1)]

private theorem c497 : Nat.Prime 24421 :=
  lucas _ 7 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c4⟩, 1), (⟨_, c11⟩, 1)]

private theorem c498 : Nat.Prime 24469 :=
  lucas _ 14 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c231⟩, 1)]

private theorem c499 : Nat.Prime 24671 :=
  lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c250⟩, 1)]

private theorem c500 : Nat.Prime 24809 :=
  lucas _ 6 [(⟨_, c0⟩, 3), (⟨_, c3⟩, 1), (⟨_, c82⟩, 1)]

private theorem c501 : Nat.Prime 24989 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c358⟩, 1)]

private theorem c502 : Nat.Prime 25733 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c3⟩, 1), (⟨_, c141⟩, 1)]

private theorem c503 : Nat.Prime 25951 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 2), (⟨_, c39⟩, 1)]

private theorem c504 : Nat.Prime 26309 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c364⟩, 1)]

private theorem c505 : Nat.Prime 26701 :=
  lucas _ 22 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 2), (⟨_, c23⟩, 1)]

private theorem c506 : Nat.Prime 27197 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c5⟩, 1), (⟨_, c94⟩, 1)]

private theorem c507 : Nat.Prime 27749 :=
  lucas _ 3 [(⟨_, c0⟩, 2), (⟨_, c3⟩, 1), (⟨_, c147⟩, 1)]

private theorem c508 : Nat.Prime 28181 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 1), (⟨_, c181⟩, 1)]

private theorem c509 : Nat.Prime 28571 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c263⟩, 1)]

private theorem c510 : Nat.Prime 29663 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c447⟩, 1)]

private theorem c511 : Nat.Prime 29671 :=
  lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c8⟩, 1), (⟨_, c13⟩, 1)]

private theorem c512 : Nat.Prime 29833 :=
  lucas _ 5 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c4⟩, 1), (⟨_, c29⟩, 1)]

private theorem c513 : Nat.Prime 30467 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c448⟩, 1)]

private theorem c514 : Nat.Prime 30893 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c380⟩, 1)]

private theorem c515 : Nat.Prime 31249 :=
  lucas _ 23 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 2), (⟨_, c3⟩, 1), (⟨_, c10⟩, 1)]

private theorem c516 : Nat.Prime 32237 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c384⟩, 1)]

private theorem c517 : Nat.Prime 32569 :=
  lucas _ 7 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c8⟩, 1), (⟨_, c16⟩, 1)]

private theorem c518 : Nat.Prime 33289 :=
  lucas _ 29 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c7⟩, 1), (⟨_, c20⟩, 1)]

private theorem c519 : Nat.Prime 33941 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 1), (⟨_, c211⟩, 1)]

private theorem c520 : Nat.Prime 33967 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 3), (⟨_, c6⟩, 1), (⟨_, c11⟩, 1)]

private theorem c521 : Nat.Prime 34019 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c20⟩, 1), (⟨_, c50⟩, 1)]

private theorem c522 : Nat.Prime 34537 :=
  lucas _ 5 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c186⟩, 1)]

private theorem c523 : Nat.Prime 34631 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c285⟩, 1)]

private theorem c524 : Nat.Prime 35461 :=
  lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c44⟩, 1)]

private theorem c525 : Nat.Prime 35923 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c353⟩, 1)]

private theorem c526 : Nat.Prime 36691 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c170⟩, 1)]

private theorem c527 : Nat.Prime 37057 :=
  lucas _ 5 [(⟨_, c0⟩, 6), (⟨_, c1⟩, 1), (⟨_, c43⟩, 1)]

private theorem c528 : Nat.Prime 37313 :=
  lucas _ 3 [(⟨_, c0⟩, 6), (⟨_, c4⟩, 1), (⟨_, c15⟩, 1)]

private theorem c529 : Nat.Prime 38053 :=
  lucas _ 5 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c3⟩, 1), (⟨_, c35⟩, 1)]

private theorem c530 : Nat.Prime 38197 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c155⟩, 1)]

private theorem c531 : Nat.Prime 38371 :=
  lucas _ 10 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c173⟩, 1)]

private theorem c532 : Nat.Prime 38567 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c4⟩, 1), (⟨_, c216⟩, 1)]

private theorem c533 : Nat.Prime 39139 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c4⟩, 1), (⟨_, c102⟩, 1)]

private theorem c534 : Nat.Prime 40177 :=
  lucas _ 10 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 4), (⟨_, c10⟩, 1)]

private theorem c535 : Nat.Prime 40529 :=
  lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c6⟩, 1), (⟨_, c34⟩, 1)]

private theorem c536 : Nat.Prime 41051 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 2), (⟨_, c131⟩, 1)]

private theorem c537 : Nat.Prime 41117 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c7⟩, 1), (⟨_, c95⟩, 1)]

private theorem c538 : Nat.Prime 41131 :=
  lucas _ 10 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c84⟩, 1)]

private theorem c539 : Nat.Prime 41771 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c309⟩, 1)]

private theorem c540 : Nat.Prime 42083 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c15⟩, 1), (⟨_, c75⟩, 1)]

private theorem c541 : Nat.Prime 43573 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c291⟩, 1)]

private theorem c542 : Nat.Prime 44699 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c490⟩, 1)]

private theorem c543 : Nat.Prime 44879 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c7⟩, 1), (⟨_, c166⟩, 1)]

private theorem c544 : Nat.Prime 44959 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c16⟩, 1), (⟨_, c30⟩, 1)]

private theorem c545 : Nat.Prime 44963 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c492⟩, 1)]

private theorem c546 : Nat.Prime 45553 :=
  lucas _ 5 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c5⟩, 1), (⟨_, c20⟩, 1)]

private theorem c547 : Nat.Prime 46271 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c112⟩, 1)]

private theorem c548 : Nat.Prime 48619 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c11⟩, 1), (⟨_, c20⟩, 1)]

private theorem c549 : Nat.Prime 48733 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c10⟩, 1), (⟨_, c31⟩, 1)]

private theorem c550 : Nat.Prime 49139 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c21⟩, 1), (⟨_, c63⟩, 1)]

private theorem c551 : Nat.Prime 49603 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c166⟩, 1)]

private theorem c552 : Nat.Prime 50131 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c96⟩, 1)]

private theorem c553 : Nat.Prime 50627 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c6⟩, 1), (⟨_, c194⟩, 1)]

private theorem c554 : Nat.Prime 51151 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 2), (⟨_, c4⟩, 1), (⟨_, c10⟩, 1)]

private theorem c555 : Nat.Prime 51539 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c20⟩, 1), (⟨_, c69⟩, 1)]

private theorem c556 : Nat.Prime 51659 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c8⟩, 1), (⟨_, c162⟩, 1)]

private theorem c557 : Nat.Prime 51913 :=
  lucas _ 10 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 2), (⟨_, c3⟩, 1), (⟨_, c26⟩, 1)]

private theorem c558 : Nat.Prime 52163 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c4⟩, 1), (⟨_, c247⟩, 1)]

private theorem c559 : Nat.Prime 53593 :=
  lucas _ 5 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c9⟩, 1)]

private theorem c560 : Nat.Prime 55381 :=
  lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c5⟩, 1), (⟨_, c19⟩, 1)]

private theorem c561 : Nat.Prime 56269 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 3), (⟨_, c93⟩, 1)]

private theorem c562 : Nat.Prime 56377 :=
  lucas _ 5 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 5), (⟨_, c9⟩, 1)]

private theorem c563 : Nat.Prime 57143 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c509⟩, 1)]

private theorem c564 : Nat.Prime 57637 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c204⟩, 1)]

private theorem c565 : Nat.Prime 58013 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c444⟩, 1)]

private theorem c566 : Nat.Prime 58309 :=
  lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c13⟩, 1), (⟨_, c29⟩, 1)]

private theorem c567 : Nat.Prime 58997 :=
  lucas _ 3 [(⟨_, c0⟩, 2), (⟨_, c3⟩, 3), (⟨_, c13⟩, 1)]

private theorem c568 : Nat.Prime 59467 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c4⟩, 1), (⟨_, c6⟩, 1), (⟨_, c15⟩, 1)]

private theorem c569 : Nat.Prime 61843 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c4⟩, 1), (⟨_, c143⟩, 1)]

private theorem c570 : Nat.Prime 63857 :=
  lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c5⟩, 1), (⟨_, c62⟩, 1)]

private theorem c571 : Nat.Prime 65963 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c5⟩, 1), (⟨_, c13⟩, 1), (⟨_, c16⟩, 1)]

private theorem c572 : Nat.Prime 66293 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c458⟩, 1)]

private theorem c573 : Nat.Prime 68041 :=
  lucas _ 22 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 5), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1)]

private theorem c574 : Nat.Prime 68213 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c460⟩, 1)]

private theorem c575 : Nat.Prime 69259 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c6⟩, 1), (⟨_, c24⟩, 1)]

private theorem c576 : Nat.Prime 69431 :=
  lucas _ 13 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c15⟩, 1), (⟨_, c31⟩, 1)]

private theorem c577 : Nat.Prime 71359 :=
  lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c212⟩, 1)]

private theorem c578 : Nat.Prime 72101 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 2), (⟨_, c3⟩, 1), (⟨_, c26⟩, 1)]

private theorem c579 : Nat.Prime 72229 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c5⟩, 1), (⟨_, c86⟩, 1)]

private theorem c580 : Nat.Prime 74203 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c22⟩, 1), (⟨_, c34⟩, 1)]

private theorem c581 : Nat.Prime 76511 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c158⟩, 1)]

private theorem c582 : Nat.Prime 78101 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 2), (⟨_, c4⟩, 1), (⟨_, c19⟩, 1)]

private theorem c583 : Nat.Prime 78989 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c3⟩, 2), (⟨_, c5⟩, 1), (⟨_, c10⟩, 1)]

private theorem c584 : Nat.Prime 80911 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c9⟩, 1), (⟨_, c10⟩, 1)]

private theorem c585 : Nat.Prime 80923 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c437⟩, 1)]

private theorem c586 : Nat.Prime 81943 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c224⟩, 1)]

private theorem c587 : Nat.Prime 81967 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c7⟩, 1), (⟨_, c119⟩, 1)]

private theorem c588 : Nat.Prime 86381 :=
  lucas _ 3 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c106⟩, 1)]

private theorem c589 : Nat.Prime 87151 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 2), (⟨_, c3⟩, 1), (⟨_, c22⟩, 1)]

private theorem c590 : Nat.Prime 88003 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c320⟩, 1)]

private theorem c591 : Nat.Prime 90089 :=
  lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c417⟩, 1)]

private theorem c592 : Nat.Prime 90709 :=
  lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c376⟩, 1)]

private theorem c593 : Nat.Prime 92507 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c8⟩, 1), (⟨_, c228⟩, 1)]

private theorem c594 : Nat.Prime 92993 :=
  lucas _ 3 [(⟨_, c0⟩, 6), (⟨_, c189⟩, 1)]

private theorem c595 : Nat.Prime 95873 :=
  lucas _ 3 [(⟨_, c0⟩, 7), (⟨_, c3⟩, 1), (⟨_, c27⟩, 1)]

private theorem c596 : Nat.Prime 96461 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c5⟩, 1), (⟨_, c15⟩, 1)]

private theorem c597 : Nat.Prime 96697 :=
  lucas _ 7 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 2), (⟨_, c6⟩, 1), (⟨_, c21⟩, 1)]

private theorem c598 : Nat.Prime 97771 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c279⟩, 1)]

private theorem c599 : Nat.Prime 101833 :=
  lucas _ 5 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c310⟩, 1)]

private theorem c600 : Nat.Prime 103079 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c555⟩, 1)]

private theorem c601 : Nat.Prime 103093 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c4⟩, 2), (⟨_, c19⟩, 1)]

private theorem c602 : Nat.Prime 103387 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c461⟩, 1)]

private theorem c603 : Nat.Prime 104009 :=
  lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c435⟩, 1)]

private theorem c604 : Nat.Prime 107441 :=
  lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c2⟩, 1), (⟨_, c6⟩, 1), (⟨_, c21⟩, 1)]

private theorem c605 : Nat.Prime 108179 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c381⟩, 1)]

private theorem c606 : Nat.Prime 109717 :=
  lucas _ 5 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c12⟩, 1), (⟨_, c47⟩, 1)]

private theorem c607 : Nat.Prime 111143 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c17⟩, 1), (⟨_, c140⟩, 1)]

private theorem c608 : Nat.Prime 111487 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c6⟩, 1), (⟨_, c158⟩, 1)]

private theorem c609 : Nat.Prime 113159 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c9⟩, 1), (⟨_, c224⟩, 1)]

private theorem c610 : Nat.Prime 115331 :=
  lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c7⟩, 1), (⟨_, c104⟩, 1)]

private theorem c611 : Nat.Prime 116959 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c25⟩, 1), (⟨_, c43⟩, 1)]

private theorem c612 : Nat.Prime 117619 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c475⟩, 1)]

private theorem c613 : Nat.Prime 120739 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c477⟩, 1)]

private theorem c614 : Nat.Prime 121507 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c55⟩, 1)]

private theorem c615 : Nat.Prime 122953 :=
  lucas _ 5 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c14⟩, 1), (⟨_, c28⟩, 1)]

private theorem c616 : Nat.Prime 123457 :=
  lucas _ 5 [(⟨_, c0⟩, 6), (⟨_, c1⟩, 1), (⟨_, c109⟩, 1)]

private theorem c617 : Nat.Prime 125339 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c9⟩, 1), (⟨_, c236⟩, 1)]

private theorem c618 : Nat.Prime 125387 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c19⟩, 1), (⟨_, c138⟩, 1)]

private theorem c619 : Nat.Prime 126107 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c6⟩, 1), (⟨_, c296⟩, 1)]

private theorem c620 : Nat.Prime 130079 :=
  lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c5⟩, 1), (⟨_, c324⟩, 1)]

private theorem c621 : Nat.Prime 134191 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 3), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c19⟩, 1)]

private theorem c622 : Nat.Prime 138863 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c576⟩, 1)]

private theorem c623 : Nat.Prime 138889 :=
  lucas _ 38 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 3), (⟨_, c109⟩, 1)]

private theorem c624 : Nat.Prime 139369 :=
  lucas _ 11 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c350⟩, 1)]

private theorem c625 : Nat.Prime 141443 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c405⟩, 1)]

private theorem c626 : Nat.Prime 142601 :=
  lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c2⟩, 2), (⟨_, c8⟩, 1), (⟨_, c10⟩, 1)]

private theorem c627 : Nat.Prime 144203 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c578⟩, 1)]

private theorem c628 : Nat.Prime 145349 :=
  lucas _ 10 [(⟨_, c0⟩, 2), (⟨_, c3⟩, 1), (⟨_, c9⟩, 1), (⟨_, c40⟩, 1)]

private theorem c629 : Nat.Prime 149759 :=
  lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c7⟩, 1), (⟨_, c97⟩, 1)]

private theorem c630 : Nat.Prime 152231 :=
  lucas _ 14 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c5⟩, 1), (⟨_, c165⟩, 1)]

private theorem c631 : Nat.Prime 154321 :=
  lucas _ 7 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c109⟩, 1)]

private theorem c632 : Nat.Prime 154799 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c413⟩, 1)]

private theorem c633 : Nat.Prime 155521 :=
  lucas _ 34 [(⟨_, c0⟩, 7), (⟨_, c1⟩, 5), (⟨_, c2⟩, 1)]

private theorem c634 : Nat.Prime 166667 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c38⟩, 1), (⟨_, c91⟩, 1)]

private theorem c635 : Nat.Prime 167309 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c35⟩, 1), (⟨_, c58⟩, 1)]

private theorem c636 : Nat.Prime 168067 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c396⟩, 1)]

private theorem c637 : Nat.Prime 171233 :=
  lucas _ 3 [(⟨_, c0⟩, 5), (⟨_, c335⟩, 1)]

private theorem c638 : Nat.Prime 171793 :=
  lucas _ 5 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 2), (⟨_, c168⟩, 1)]

private theorem c639 : Nat.Prime 174047 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c6⟩, 1), (⟨_, c329⟩, 1)]

private theorem c640 : Nat.Prime 178859 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c11⟩, 1), (⟨_, c248⟩, 1)]

private theorem c641 : Nat.Prime 180179 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c591⟩, 1)]

private theorem c642 : Nat.Prime 180503 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c431⟩, 1)]

private theorem c643 : Nat.Prime 182057 :=
  lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c3⟩, 1), (⟨_, c278⟩, 1)]

private theorem c644 : Nat.Prime 182887 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c4⟩, 1), (⟨_, c6⟩, 1), (⟨_, c37⟩, 1)]

private theorem c645 : Nat.Prime 185813 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c4⟩, 1), (⟨_, c12⟩, 1), (⟨_, c26⟩, 1)]

private theorem c646 : Nat.Prime 186229 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c3⟩, 1), (⟨_, c122⟩, 1)]

private theorem c647 : Nat.Prime 191747 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c595⟩, 1)]

private theorem c648 : Nat.Prime 192923 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c596⟩, 1)]

private theorem c649 : Nat.Prime 192961 :=
  lucas _ 11 [(⟨_, c0⟩, 6), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c18⟩, 1)]

private theorem c650 : Nat.Prime 193423 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c516⟩, 1)]

private theorem c651 : Nat.Prime 196181 :=
  lucas _ 3 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 1), (⟨_, c6⟩, 1), (⟨_, c100⟩, 1)]

private theorem c652 : Nat.Prime 197369 :=
  lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c499⟩, 1)]

private theorem c653 : Nat.Prime 198413 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c551⟩, 1)]

private theorem c654 : Nat.Prime 201547 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c416⟩, 1)]

private theorem c655 : Nat.Prime 207041 :=
  lucas _ 3 [(⟨_, c0⟩, 6), (⟨_, c2⟩, 1), (⟨_, c110⟩, 1)]

private theorem c656 : Nat.Prime 208333 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 4), (⟨_, c109⟩, 1)]

private theorem c657 : Nat.Prime 208609 :=
  lucas _ 13 [(⟨_, c0⟩, 5), (⟨_, c1⟩, 1), (⟨_, c12⟩, 1), (⟨_, c15⟩, 1)]

private theorem c658 : Nat.Prime 213349 :=
  lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c8⟩, 1), (⟨_, c128⟩, 1)]

private theorem c659 : Nat.Prime 217661 :=
  lucas _ 3 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 1), (⟨_, c411⟩, 1)]

private theorem c660 : Nat.Prime 225509 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c562⟩, 1)]

private theorem c661 : Nat.Prime 229841 :=
  lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c2⟩, 1), (⟨_, c5⟩, 2), (⟨_, c6⟩, 1)]

private theorem c662 : Nat.Prime 232777 :=
  lucas _ 5 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 2), (⟨_, c15⟩, 1), (⟨_, c17⟩, 1)]

private theorem c663 : Nat.Prime 234977 :=
  lucas _ 3 [(⟨_, c0⟩, 5), (⟨_, c3⟩, 1), (⟨_, c154⟩, 1)]

private theorem c664 : Nat.Prime 235849 :=
  lucas _ 7 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c10⟩, 1), (⟨_, c65⟩, 1)]

private theorem c665 : Nat.Prime 236407 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c10⟩, 2), (⟨_, c12⟩, 1)]

private theorem c666 : Nat.Prime 237043 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c5⟩, 1), (⟨_, c150⟩, 1)]

private theorem c667 : Nat.Prime 238729 :=
  lucas _ 11 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c3⟩, 3), (⟨_, c9⟩, 1)]

private theorem c668 : Nat.Prime 246133 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 3), (⟨_, c13⟩, 1), (⟨_, c15⟩, 1)]

private theorem c669 : Nat.Prime 251231 :=
  lucas _ 13 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c11⟩, 1), (⟨_, c24⟩, 1)]

private theorem c670 : Nat.Prime 254927 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c31⟩, 1), (⟨_, c33⟩, 1)]

private theorem c671 : Nat.Prime 260417 :=
  lucas _ 3 [(⟨_, c0⟩, 6), (⟨_, c5⟩, 1), (⟨_, c64⟩, 1)]

private theorem c672 : Nat.Prime 268817 :=
  lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c15⟩, 1), (⟨_, c65⟩, 1)]

private theorem c673 : Nat.Prime 270271 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 3), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c5⟩, 1)]

private theorem c674 : Nat.Prime 271003 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c10⟩, 2), (⟨_, c14⟩, 1)]

private theorem c675 : Nat.Prime 275491 :=
  lucas _ 10 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c271⟩, 1)]

private theorem c676 : Nat.Prime 277007 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c13⟩, 1), (⟨_, c277⟩, 1)]

private theorem c677 : Nat.Prime 277859 :=
  lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c23⟩, 1), (⟨_, c47⟩, 1)]

private theorem c678 : Nat.Prime 290083 :=
  lucas _ 14 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c5⟩, 1), (⟨_, c297⟩, 1)]

private theorem c679 : Nat.Prime 294053 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c4⟩, 1), (⟨_, c12⟩, 1), (⟨_, c37⟩, 1)]

private theorem c680 : Nat.Prime 300491 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c35⟩, 1), (⟨_, c45⟩, 1)]

private theorem c681 : Nat.Prime 303029 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c4⟩, 1), (⟨_, c19⟩, 1), (⟨_, c24⟩, 1)]

private theorem c682 : Nat.Prime 304459 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c111⟩, 1)]

private theorem c683 : Nat.Prime 308537 :=
  lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c532⟩, 1)]

private theorem c684 : Nat.Prime 310559 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c10⟩, 1), (⟨_, c325⟩, 1)]

private theorem c685 : Nat.Prime 320513 :=
  lucas _ 3 [(⟨_, c0⟩, 10), (⟨_, c64⟩, 1)]

private theorem c686 : Nat.Prime 325877 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c54⟩, 1), (⟨_, c65⟩, 1)]

private theorem c687 : Nat.Prime 327869 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c587⟩, 1)]

private theorem c688 : Nat.Prime 332069 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c4⟩, 1), (⟨_, c375⟩, 1)]

private theorem c689 : Nat.Prime 334619 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c635⟩, 1)]

private theorem c690 : Nat.Prime 340079 :=
  lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c8⟩, 1), (⟨_, c373⟩, 1)]

private theorem c691 : Nat.Prime 344791 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 3), (⟨_, c2⟩, 1), (⟨_, c172⟩, 1)]

private theorem c692 : Nat.Prime 346891 :=
  lucas _ 14 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c10⟩, 1), (⟨_, c71⟩, 1)]

private theorem c693 : Nat.Prime 348433 :=
  lucas _ 11 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c6⟩, 1), (⟨_, c17⟩, 1)]

private theorem c694 : Nat.Prime 349981 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c7⟩, 1), (⟨_, c62⟩, 1)]

private theorem c695 : Nat.Prime 350767 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c5⟩, 1), (⟨_, c196⟩, 1)]

private theorem c696 : Nat.Prime 360907 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c5⟩, 1), (⟨_, c112⟩, 1)]

private theorem c697 : Nat.Prime 368327 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c504⟩, 1)]

private theorem c698 : Nat.Prime 378683 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c9⟩, 1), (⟨_, c361⟩, 1)]

private theorem c699 : Nat.Prime 380377 :=
  lucas _ 10 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 4), (⟨_, c101⟩, 1)]

private theorem c700 : Nat.Prime 385901 :=
  lucas _ 7 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 2), (⟨_, c6⟩, 1), (⟨_, c48⟩, 1)]

private theorem c701 : Nat.Prime 392363 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c651⟩, 1)]

private theorem c702 : Nat.Prime 427351 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 2), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c11⟩, 1)]

private theorem c703 : Nat.Prime 434977 :=
  lucas _ 5 [(⟨_, c0⟩, 5), (⟨_, c1⟩, 1), (⟨_, c8⟩, 1), (⟨_, c44⟩, 1)]

private theorem c704 : Nat.Prime 443341 :=
  lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 3), (⟨_, c2⟩, 1), (⟨_, c131⟩, 1)]

private theorem c705 : Nat.Prime 448159 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c29⟩, 1), (⟨_, c112⟩, 1)]

private theorem c706 : Nat.Prime 448999 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c4⟩, 1), (⟨_, c365⟩, 1)]

private theorem c707 : Nat.Prime 450377 :=
  lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c7⟩, 1), (⟨_, c269⟩, 1)]

private theorem c708 : Nat.Prime 450451 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c2⟩, 2), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c5⟩, 1)]

private theorem c709 : Nat.Prime 452519 :=
  lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c4⟩, 1), (⟨_, c18⟩, 1), (⟨_, c62⟩, 1)]

private theorem c710 : Nat.Prime 467491 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c452⟩, 1)]

private theorem c711 : Nat.Prime 478063 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 4), (⟨_, c5⟩, 1), (⟨_, c48⟩, 1)]

private theorem c712 : Nat.Prime 487013 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c28⟩, 1), (⟨_, c161⟩, 1)]

private theorem c713 : Nat.Prime 505051 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 2), (⟨_, c3⟩, 1), (⟨_, c5⟩, 1), (⟨_, c11⟩, 1)]

private theorem c714 : Nat.Prime 510203 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c281⟩, 1)]

private theorem c715 : Nat.Prime 511223 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c82⟩, 1), (⟨_, c100⟩, 1)]

private theorem c716 : Nat.Prime 512821 :=
  lucas _ 14 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c11⟩, 1)]

private theorem c717 : Nat.Prime 518741 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 1), (⟨_, c11⟩, 1), (⟨_, c117⟩, 1)]

private theorem c718 : Nat.Prime 536971 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c254⟩, 1)]

private theorem c719 : Nat.Prime 540541 :=
  lucas _ 14 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 3), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c5⟩, 1)]

private theorem c720 : Nat.Prime 543901 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 2), (⟨_, c3⟩, 2), (⟨_, c11⟩, 1)]

private theorem c721 : Nat.Prime 544171 :=
  lucas _ 10 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c4⟩, 1), (⟨_, c6⟩, 1), (⟨_, c24⟩, 1)]

private theorem c722 : Nat.Prime 545089 :=
  lucas _ 7 [(⟨_, c0⟩, 6), (⟨_, c1⟩, 1), (⟨_, c6⟩, 1), (⟨_, c38⟩, 1)]

private theorem c723 : Nat.Prime 555557 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c623⟩, 1)]

private theorem c724 : Nat.Prime 564973 :=
  lucas _ 5 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c8⟩, 2), (⟨_, c23⟩, 1)]

private theorem c725 : Nat.Prime 580183 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c597⟩, 1)]

private theorem c726 : Nat.Prime 599681 :=
  lucas _ 3 [(⟨_, c0⟩, 7), (⟨_, c2⟩, 1), (⟨_, c143⟩, 1)]

private theorem c727 : Nat.Prime 600983 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c680⟩, 1)]

private theorem c728 : Nat.Prime 606059 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c681⟩, 1)]

private theorem c729 : Nat.Prime 624769 :=
  lucas _ 7 [(⟨_, c0⟩, 7), (⟨_, c1⟩, 1), (⟨_, c208⟩, 1)]

private theorem c730 : Nat.Prime 638717 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c5⟩, 1), (⟨_, c19⟩, 1), (⟨_, c39⟩, 1)]

private theorem c731 : Nat.Prime 689929 :=
  lucas _ 26 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c6⟩, 1), (⟨_, c7⟩, 1), (⟨_, c23⟩, 1)]

private theorem c732 : Nat.Prime 694919 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 3), (⟨_, c150⟩, 1)]

private theorem c733 : Nat.Prime 702211 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c23⟩, 1), (⟨_, c55⟩, 1)]

private theorem c734 : Nat.Prime 713927 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c56⟩, 1), (⟨_, c177⟩, 1)]

private theorem c735 : Nat.Prime 723227 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c556⟩, 1)]

private theorem c736 : Nat.Prime 724639 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c8⟩, 1), (⟨_, c16⟩, 1), (⟨_, c23⟩, 1)]

private theorem c737 : Nat.Prime 726589 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c478⟩, 1)]

private theorem c738 : Nat.Prime 728293 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c32⟩, 1), (⟨_, c82⟩, 1)]

private theorem c739 : Nat.Prime 730283 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c558⟩, 1)]

private theorem c740 : Nat.Prime 745343 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c5⟩, 1), (⟨_, c28⟩, 1), (⟨_, c55⟩, 1)]

private theorem c741 : Nat.Prime 749027 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c51⟩, 1), (⟨_, c200⟩, 1)]

private theorem c742 : Nat.Prime 751879 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c539⟩, 1)]

private theorem c743 : Nat.Prime 775193 :=
  lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c4⟩, 1), (⟨_, c8⟩, 1), (⟨_, c73⟩, 1)]

private theorem c744 : Nat.Prime 782329 :=
  lucas _ 13 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c11⟩, 1), (⟨_, c137⟩, 1)]

private theorem c745 : Nat.Prime 794993 :=
  lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c4⟩, 1), (⟨_, c315⟩, 1)]

private theorem c746 : Nat.Prime 812183 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c565⟩, 1)]

private theorem c747 : Nat.Prime 819431 :=
  lucas _ 14 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c586⟩, 1)]

private theorem c748 : Nat.Prime 825827 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c6⟩, 1), (⟨_, c27⟩, 1), (⟨_, c48⟩, 1)]

private theorem c749 : Nat.Prime 828731 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c424⟩, 1)]

private theorem c750 : Nat.Prime 855293 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c11⟩, 1), (⟨_, c347⟩, 1)]

private theorem c751 : Nat.Prime 862417 :=
  lucas _ 5 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 2), (⟨_, c15⟩, 1), (⟨_, c29⟩, 1)]

private theorem c752 : Nat.Prime 863983 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c3⟩, 1), (⟨_, c368⟩, 1)]

private theorem c753 : Nat.Prime 872383 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c482⟩, 1)]

private theorem c754 : Nat.Prime 893023 :=
  lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c5⟩, 1), (⟨_, c27⟩, 2)]

private theorem c755 : Nat.Prime 902971 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c21⟩, 1), (⟨_, c30⟩, 1)]

private theorem c756 : Nat.Prime 909091 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 3), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c5⟩, 1), (⟨_, c11⟩, 1)]

private theorem c757 : Nat.Prime 912337 :=
  lucas _ 5 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c22⟩, 1), (⟨_, c49⟩, 1)]

private theorem c758 : Nat.Prime 952381 :=
  lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c4⟩, 1), (⟨_, c5⟩, 1), (⟨_, c11⟩, 1)]

private theorem c759 : Nat.Prime 1020407 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c714⟩, 1)]

private theorem c760 : Nat.Prime 1038953 :=
  lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c17⟩, 1), (⟨_, c233⟩, 1)]

private theorem c761 : Nat.Prime 1055251 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c2⟩, 3), (⟨_, c3⟩, 1), (⟨_, c18⟩, 1)]

private theorem c762 : Nat.Prime 1075463 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c56⟩, 1), (⟨_, c227⟩, 1)]

private theorem c763 : Nat.Prime 1146713 :=
  lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c3⟩, 1), (⟨_, c480⟩, 1)]

private theorem c764 : Nat.Prime 1149427 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c570⟩, 1)]

private theorem c765 : Nat.Prime 1162789 :=
  lucas _ 7 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c4⟩, 1), (⟨_, c8⟩, 1), (⟨_, c73⟩, 1)]

private theorem c766 : Nat.Prime 1190701 :=
  lucas _ 11 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 5), (⟨_, c2⟩, 2), (⟨_, c3⟩, 2)]

private theorem c767 : Nat.Prime 1220239 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 3), (⟨_, c16⟩, 1), (⟨_, c73⟩, 1)]

private theorem c768 : Nat.Prime 1224739 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c573⟩, 1)]

private theorem c769 : Nat.Prime 1233593 :=
  lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c57⟩, 1), (⟨_, c98⟩, 1)]

private theorem c770 : Nat.Prime 1282051 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c2⟩, 2), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c11⟩, 1)]

private theorem c771 : Nat.Prime 1347113 :=
  lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c5⟩, 1), (⟨_, c433⟩, 1)]

private theorem c772 : Nat.Prime 1390681 :=
  lucas _ 7 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c302⟩, 1)]

private theorem c773 : Nat.Prime 1394417 :=
  lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c589⟩, 1)]

private theorem c774 : Nat.Prime 1428571 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 3), (⟨_, c2⟩, 1), (⟨_, c4⟩, 1), (⟨_, c5⟩, 1), (⟨_, c11⟩, 1)]

private theorem c775 : Nat.Prime 1437047 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c5⟩, 1), (⟨_, c7⟩, 1), (⟨_, c267⟩, 1)]

private theorem c776 : Nat.Prime 1441049 :=
  lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c3⟩, 1), (⟨_, c502⟩, 1)]

private theorem c777 : Nat.Prime 1455827 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c17⟩, 1), (⟨_, c426⟩, 1)]

private theorem c778 : Nat.Prime 1457201 :=
  lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c2⟩, 2), (⟨_, c293⟩, 1)]

private theorem c779 : Nat.Prime 1460567 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c739⟩, 1)]

private theorem c780 : Nat.Prime 1525639 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c23⟩, 1), (⟨_, c263⟩, 1)]

private theorem c781 : Nat.Prime 1538461 :=
  lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 3), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c11⟩, 1)]

private theorem c782 : Nat.Prime 1549319 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c10⟩, 1), (⟨_, c501⟩, 1)]

private theorem c783 : Nat.Prime 1555633 :=
  lucas _ 5 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 3), (⟨_, c5⟩, 1), (⟨_, c58⟩, 1)]

private theorem c784 : Nat.Prime 1587301 :=
  lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 2), (⟨_, c4⟩, 1), (⟨_, c5⟩, 1), (⟨_, c11⟩, 1)]

private theorem c785 : Nat.Prime 1607987 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c16⟩, 1), (⟨_, c438⟩, 1)]

private theorem c786 : Nat.Prime 1615511 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c5⟩, 1), (⟨_, c6⟩, 2), (⟨_, c13⟩, 1)]

private theorem c787 : Nat.Prime 1657463 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c749⟩, 1)]

private theorem c788 : Nat.Prime 1686749 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c3⟩, 1), (⟨_, c27⟩, 1), (⟨_, c97⟩, 1)]

private theorem c789 : Nat.Prime 1695061 :=
  lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 3), (⟨_, c2⟩, 1), (⟨_, c13⟩, 1), (⟨_, c20⟩, 1)]

private theorem c790 : Nat.Prime 1740499 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c678⟩, 1)]

private theorem c791 : Nat.Prime 1754387 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c122⟩, 1), (⟨_, c167⟩, 1)]

private theorem c792 : Nat.Prime 1761169 :=
  lucas _ 17 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c526⟩, 1)]

private theorem c793 : Nat.Prime 1780873 :=
  lucas _ 5 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c580⟩, 1)]

private theorem c794 : Nat.Prime 1785713 :=
  lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c50⟩, 1), (⟨_, c88⟩, 1)]

private theorem c795 : Nat.Prime 1835129 :=
  lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c42⟩, 1), (⟨_, c169⟩, 1)]

private theorem c796 : Nat.Prime 1851851 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 2), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c5⟩, 1), (⟨_, c11⟩, 1)]

private theorem c797 : Nat.Prime 1856297 :=
  lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c5⟩, 2), (⟨_, c179⟩, 1)]

private theorem c798 : Nat.Prime 1923079 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c685⟩, 1)]

private theorem c799 : Nat.Prime 1958651 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 2), (⟨_, c13⟩, 1), (⟨_, c140⟩, 1)]

private theorem c800 : Nat.Prime 1994947 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c50⟩, 1), (⟨_, c183⟩, 1)]

private theorem c801 : Nat.Prime 2027449 :=
  lucas _ 17 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 2), (⟨_, c9⟩, 1), (⟨_, c145⟩, 1)]

private theorem c802 : Nat.Prime 2096071 :=
  lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c28⟩, 1), (⟨_, c108⟩, 1)]

private theorem c803 : Nat.Prime 2105269 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c4⟩, 1), (⟨_, c12⟩, 1), (⟨_, c74⟩, 1)]

private theorem c804 : Nat.Prime 2121569 :=
  lucas _ 3 [(⟨_, c0⟩, 5), (⟨_, c38⟩, 1), (⟨_, c75⟩, 1)]

private theorem c805 : Nat.Prime 2122333 :=
  lucas _ 7 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c14⟩, 1), (⟨_, c15⟩, 1), (⟨_, c19⟩, 1)]

private theorem c806 : Nat.Prime 2133031 :=
  lucas _ 15 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c24⟩, 1), (⟨_, c121⟩, 1)]

private theorem c807 : Nat.Prime 2138813 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c5⟩, 1), (⟨_, c538⟩, 1)]

private theorem c808 : Nat.Prime 2168711 :=
  lucas _ 23 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c32⟩, 1), (⟨_, c202⟩, 1)]

private theorem c809 : Nat.Prime 2222219 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c81⟩, 1), (⟨_, c252⟩, 1)]

private theorem c810 : Nat.Prime 2264153 :=
  lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c4⟩, 2), (⟨_, c246⟩, 1)]

private theorem c811 : Nat.Prime 2307989 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c6⟩, 1), (⟨_, c519⟩, 1)]

private theorem c812 : Nat.Prime 2380951 :=
  lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c2⟩, 2), (⟨_, c4⟩, 1), (⟨_, c5⟩, 1), (⟨_, c11⟩, 1)]

private theorem c813 : Nat.Prime 2380957 :=
  lucas _ 5 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c653⟩, 1)]

private theorem c814 : Nat.Prime 2499997 :=
  lucas _ 5 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c656⟩, 1)]

private theorem c815 : Nat.Prime 2516603 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c4⟩, 1), (⟨_, c20⟩, 1), (⟨_, c200⟩, 1)]

private theorem c816 : Nat.Prime 2525099 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c29⟩, 1), (⟨_, c415⟩, 1)]

private theorem c817 : Nat.Prime 2531981 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 1), (⟨_, c4⟩, 1), (⟨_, c6⟩, 1), (⟨_, c114⟩, 1)]

private theorem c818 : Nat.Prime 2613353 :=
  lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c3⟩, 1), (⟨_, c8⟩, 1), (⟨_, c230⟩, 1)]

private theorem c819 : Nat.Prime 2623331 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c7⟩, 1), (⟨_, c440⟩, 1)]

private theorem c820 : Nat.Prime 2633509 :=
  lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c42⟩, 1), (⟨_, c73⟩, 1)]

private theorem c821 : Nat.Prime 2750171 :=
  lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c15⟩, 1), (⟨_, c330⟩, 1)]

private theorem c822 : Nat.Prime 2796397 :=
  lucas _ 5 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c87⟩, 1), (⟨_, c91⟩, 1)]

private theorem c823 : Nat.Prime 2807537 :=
  lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c48⟩, 1), (⟨_, c128⟩, 1)]

private theorem c824 : Nat.Prime 2864473 :=
  lucas _ 5 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c5⟩, 1), (⟨_, c394⟩, 1)]

private theorem c825 : Nat.Prime 2958707 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c77⟩, 1), (⟨_, c289⟩, 1)]

private theorem c826 : Nat.Prime 2978267 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c13⟩, 1), (⟨_, c523⟩, 1)]

private theorem c827 : Nat.Prime 3333331 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c5⟩, 1), (⟨_, c11⟩, 1)]

private theorem c828 : Nat.Prime 3373499 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c788⟩, 1)]

private theorem c829 : Nat.Prime 3448273 :=
  lucas _ 7 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c7⟩, 2), (⟨_, c45⟩, 1)]

private theorem c830 : Nat.Prime 3475543 :=
  lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c22⟩, 1), (⟨_, c148⟩, 1)]

private theorem c831 : Nat.Prime 3481099 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c725⟩, 1)]

private theorem c832 : Nat.Prime 3489533 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c753⟩, 1)]

private theorem c833 : Nat.Prime 3507671 :=
  lucas _ 13 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c695⟩, 1)]

private theorem c834 : Nat.Prime 3535391 :=
  lucas _ 13 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c9⟩, 1), (⟨_, c20⟩, 1), (⟨_, c38⟩, 1)]

private theorem c835 : Nat.Prime 3550301 :=
  lucas _ 3 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 2), (⟨_, c5⟩, 1), (⟨_, c260⟩, 1)]

private theorem c836 : Nat.Prime 3571423 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c26⟩, 1), (⟨_, c347⟩, 1)]

private theorem c837 : Nat.Prime 3571429 :=
  lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c6⟩, 1), (⟨_, c12⟩, 1), (⟨_, c17⟩, 1)]

private theorem c838 : Nat.Prime 3571433 :=
  lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c21⟩, 1), (⟨_, c345⟩, 1)]

private theorem c839 : Nat.Prime 3653509 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c682⟩, 1)]

private theorem c840 : Nat.Prime 3655261 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 3), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c144⟩, 1)]

private theorem c841 : Nat.Prime 3670259 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c795⟩, 1)]

private theorem c842 : Nat.Prime 3832303 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c730⟩, 1)]

private theorem c843 : Nat.Prime 3991139 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c22⟩, 1), (⟨_, c496⟩, 1)]

private theorem c844 : Nat.Prime 4000957 :=
  lucas _ 5 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c9⟩, 1), (⟨_, c420⟩, 1)]

private theorem c845 : Nat.Prime 4030613 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c8⟩, 1), (⟨_, c43⟩, 1), (⟨_, c48⟩, 1)]

private theorem c846 : Nat.Prime 4111951 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 2), (⟨_, c21⟩, 1), (⟨_, c68⟩, 1)]

private theorem c847 : Nat.Prime 4162693 :=
  lucas _ 5 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c692⟩, 1)]

private theorem c848 : Nat.Prime 4166671 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c623⟩, 1)]

private theorem c849 : Nat.Prime 4189987 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c662⟩, 1)]

private theorem c850 : Nat.Prime 4243139 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c804⟩, 1)]

private theorem c851 : Nat.Prime 4317121 :=
  lucas _ 22 [(⟨_, c0⟩, 6), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c196⟩, 1)]

private theorem c852 : Nat.Prime 4545461 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 1), (⟨_, c6⟩, 1), (⟨_, c9⟩, 1), (⟨_, c85⟩, 1)]

private theorem c853 : Nat.Prime 4611289 :=
  lucas _ 13 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c4⟩, 1), (⟨_, c462⟩, 1)]

private theorem c854 : Nat.Prime 4716869 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c5⟩, 1), (⟨_, c592⟩, 1)]

private theorem c855 : Nat.Prime 4726597 :=
  lucas _ 5 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c561⟩, 1)]

private theorem c856 : Nat.Prime 4816153 :=
  lucas _ 7 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 3), (⟨_, c4⟩, 1), (⟨_, c229⟩, 1)]

private theorem c857 : Nat.Prime 4880957 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c767⟩, 1)]

private theorem c858 : Nat.Prime 4999999 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c42⟩, 1), (⟨_, c313⟩, 1)]

private theorem c859 : Nat.Prime 5181353 :=
  lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c4⟩, 1), (⟨_, c24⟩, 1), (⟨_, c104⟩, 1)]

private theorem c860 : Nat.Prime 5226707 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c818⟩, 1)]

private theorem c861 : Nat.Prime 5246663 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c819⟩, 1)]

private theorem c862 : Nat.Prime 5314691 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c27⟩, 1), (⟨_, c321⟩, 1)]

private theorem c863 : Nat.Prime 5412217 :=
  lucas _ 5 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c660⟩, 1)]

private theorem c864 : Nat.Prime 5555567 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c6⟩, 1), (⟨_, c15⟩, 1), (⟨_, c272⟩, 1)]

private theorem c865 : Nat.Prime 5638663 :=
  lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c6⟩, 1), (⟨_, c468⟩, 1)]

private theorem c866 : Nat.Prime 5892559 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c62⟩, 1), (⟨_, c84⟩, 1)]

private theorem c867 : Nat.Prime 6071971 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c10⟩, 1), (⟨_, c361⟩, 1)]

private theorem c868 : Nat.Prime 6541069 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c722⟩, 1)]

private theorem c869 : Nat.Prime 6666679 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 3), (⟨_, c616⟩, 1)]

private theorem c870 : Nat.Prime 6740197 :=
  lucas _ 5 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c8⟩, 1), (⟨_, c497⟩, 1)]

private theorem c871 : Nat.Prime 6818191 :=
  lucas _ 12 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c6⟩, 1), (⟨_, c9⟩, 1), (⟨_, c85⟩, 1)]

private theorem c872 : Nat.Prime 7130051 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 2), (⟨_, c626⟩, 1)]

private theorem c873 : Nat.Prime 7142851 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 3), (⟨_, c2⟩, 2), (⟨_, c4⟩, 1), (⟨_, c5⟩, 1), (⟨_, c11⟩, 1)]

private theorem c874 : Nat.Prime 7220867 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c99⟩, 1), (⟨_, c359⟩, 1)]

private theorem c875 : Nat.Prime 8322283 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c6⟩, 1), (⟨_, c506⟩, 1)]

private theorem c876 : Nat.Prime 8335771 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c677⟩, 1)]

private theorem c877 : Nat.Prime 8465339 :=
  lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 2), (⟨_, c588⟩, 1)]

private theorem c878 : Nat.Prime 8958853 :=
  lucas _ 5 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c3⟩, 1), (⟨_, c20⟩, 1), (⟨_, c89⟩, 1)]

private theorem c879 : Nat.Prime 9090901 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 3), (⟨_, c2⟩, 2), (⟨_, c3⟩, 1), (⟨_, c5⟩, 1), (⟨_, c11⟩, 1)]

private theorem c880 : Nat.Prime 9090919 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c713⟩, 1)]

private theorem c881 : Nat.Prime 9483499 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c8⟩, 1), (⟨_, c494⟩, 1)]

private theorem c882 : Nat.Prime 10150801 :=
  lucas _ 13 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c2⟩, 2), (⟨_, c4⟩, 1), (⟨_, c127⟩, 1)]

private theorem c883 : Nat.Prime 10163353 :=
  lucas _ 5 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c20⟩, 1), (⟨_, c349⟩, 1)]

private theorem c884 : Nat.Prime 10438873 :=
  lucas _ 5 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c8⟩, 1), (⟨_, c472⟩, 1)]

private theorem c885 : Nat.Prime 10696097 :=
  lucas _ 3 [(⟨_, c0⟩, 5), (⟨_, c36⟩, 1), (⟨_, c233⟩, 1)]

private theorem c886 : Nat.Prime 10705169 :=
  lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c10⟩, 1), (⟨_, c29⟩, 1), (⟨_, c42⟩, 1)]

private theorem c887 : Nat.Prime 11111099 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c6⟩, 1), (⟨_, c39⟩, 1), (⟨_, c220⟩, 1)]

private theorem c888 : Nat.Prime 11111119 :=
  lucas _ 13 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c9⟩, 1), (⟨_, c570⟩, 1)]

private theorem c889 : Nat.Prime 11111131 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c616⟩, 1)]

private theorem c890 : Nat.Prime 11111141 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 1), (⟨_, c723⟩, 1)]

private theorem c891 : Nat.Prime 11127563 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c15⟩, 1), (⟨_, c29⟩, 1), (⟨_, c142⟩, 1)]

private theorem c892 : Nat.Prime 11642177 :=
  lucas _ 3 [(⟨_, c0⟩, 6), (⟨_, c3⟩, 1), (⟨_, c5⟩, 1), (⟨_, c227⟩, 1)]

private theorem c893 : Nat.Prime 12113053 :=
  lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c627⟩, 1)]

private theorem c894 : Nat.Prime 12480931 :=
  lucas _ 10 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c217⟩, 1)]

private theorem c895 : Nat.Prime 12863897 :=
  lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c785⟩, 1)]

private theorem c896 : Nat.Prime 13823729 :=
  lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c752⟩, 1)]

private theorem c897 : Nat.Prime 14247203 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c16⟩, 1), (⟨_, c613⟩, 1)]

private theorem c898 : Nat.Prime 14285717 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c837⟩, 1)]

private theorem c899 : Nat.Prime 14864887 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c748⟩, 1)]

private theorem c900 : Nat.Prime 14876039 :=
  lucas _ 31 [(⟨_, c0⟩, 1), (⟨_, c232⟩, 1), (⟨_, c290⟩, 1)]

private theorem c901 : Nat.Prime 14980541 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 1), (⟨_, c741⟩, 1)]

private theorem c902 : Nat.Prime 15500011 :=
  lucas _ 17 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c7⟩, 1), (⟨_, c19⟩, 1), (⟨_, c73⟩, 1)]

private theorem c903 : Nat.Prime 16666669 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 3), (⟨_, c631⟩, 1)]

private theorem c904 : Nat.Prime 17186839 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c824⟩, 1)]

private theorem c905 : Nat.Prime 17947883 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c44⟩, 1), (⟨_, c546⟩, 1)]

private theorem c906 : Nat.Prime 18320629 :=
  lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c6⟩, 1), (⟨_, c10⟩, 1), (⟨_, c266⟩, 1)]

private theorem c907 : Nat.Prime 18352981 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 4), (⟨_, c2⟩, 1), (⟨_, c419⟩, 1)]

private theorem c908 : Nat.Prime 19524377 :=
  lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c21⟩, 1), (⟨_, c514⟩, 1)]

private theorem c909 : Nat.Prime 19949471 :=
  lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c800⟩, 1)]

private theorem c910 : Nat.Prime 20000003 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c4⟩, 1), (⟨_, c756⟩, 1)]

private theorem c911 : Nat.Prime 20000023 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c10⟩, 1), (⟨_, c449⟩, 1)]

private theorem c912 : Nat.Prime 21410339 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c886⟩, 1)]

private theorem c913 : Nat.Prime 21748123 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 3), (⟨_, c4⟩, 1), (⟨_, c7⟩, 1), (⟨_, c12⟩, 1), (⟨_, c14⟩, 1)]

private theorem c914 : Nat.Prime 22255127 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c891⟩, 1)]

private theorem c915 : Nat.Prime 24064829 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c150⟩, 1), (⟨_, c352⟩, 1)]

private theorem c916 : Nat.Prime 24671707 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c846⟩, 1)]

private theorem c917 : Nat.Prime 25000009 :=
  lucas _ 14 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c4⟩, 1), (⟨_, c59⟩, 1), (⟨_, c67⟩, 1)]

private theorem c918 : Nat.Prime 25000033 :=
  lucas _ 5 [(⟨_, c0⟩, 5), (⟨_, c1⟩, 1), (⟨_, c671⟩, 1)]

private theorem c919 : Nat.Prime 25344349 :=
  lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c6⟩, 1), (⟨_, c60⟩, 1), (⟨_, c81⟩, 1)]

private theorem c920 : Nat.Prime 28015093 :=
  lucas _ 11 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 3), (⟨_, c3⟩, 1), (⟨_, c527⟩, 1)]

private theorem c921 : Nat.Prime 28571507 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c12⟩, 1), (⟨_, c693⟩, 1)]

private theorem c922 : Nat.Prime 32142941 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 1), (⟨_, c32⟩, 1), (⟨_, c422⟩, 1)]

private theorem c923 : Nat.Prime 32857819 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c744⟩, 1)]

private theorem c924 : Nat.Prime 32980081 :=
  lucas _ 11 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c18⟩, 1), (⟨_, c61⟩, 1)]

private theorem c925 : Nat.Prime 33198437 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c203⟩, 1), (⟨_, c331⟩, 1)]

private theorem c926 : Nat.Prime 33333319 :=
  lucas _ 13 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c796⟩, 1)]

private theorem c927 : Nat.Prime 33333347 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c175⟩, 1), (⟨_, c430⟩, 1)]

private theorem c928 : Nat.Prime 33333359 :=
  lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c46⟩, 1), (⟨_, c583⟩, 1)]

private theorem c929 : Nat.Prime 33333373 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c7⟩, 1), (⟨_, c549⟩, 1)]

private theorem c930 : Nat.Prime 33333403 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c864⟩, 1)]

private theorem c931 : Nat.Prime 33339629 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c3⟩, 1), (⟨_, c766⟩, 1)]

private theorem c932 : Nat.Prime 33914767 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c83⟩, 1), (⟨_, c429⟩, 1)]

private theorem c933 : Nat.Prime 33916997 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c8⟩, 1), (⟨_, c39⟩, 1), (⟨_, c234⟩, 1)]

private theorem c934 : Nat.Prime 39268297 :=
  lucas _ 5 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 2), (⟨_, c22⟩, 1), (⟨_, c363⟩, 1)]

private theorem c935 : Nat.Prime 41095913 :=
  lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c4⟩, 1), (⟨_, c5⟩, 1), (⟨_, c525⟩, 1)]

private theorem c936 : Nat.Prime 43325257 :=
  lucas _ 10 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c5⟩, 1), (⟨_, c622⟩, 1)]

private theorem c937 : Nat.Prime 47205349 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c7⟩, 1), (⟨_, c655⟩, 1)]

private theorem c938 : Nat.Prime 47450099 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c28⟩, 1), (⟨_, c659⟩, 1)]

private theorem c939 : Nat.Prime 48733973 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c3⟩, 1), (⟨_, c790⟩, 1)]

private theorem c940 : Nat.Prime 49032337 :=
  lucas _ 5 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c24⟩, 1), (⟨_, c409⟩, 1)]

private theorem c941 : Nat.Prime 49999991 :=
  lucas _ 13 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c858⟩, 1)]

private theorem c942 : Nat.Prime 50000021 :=
  lucas _ 10 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c7⟩, 1), (⟨_, c471⟩, 1)]

private theorem c943 : Nat.Prime 50000059 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 3), (⟨_, c7⟩, 1), (⟨_, c549⟩, 1)]

private theorem c944 : Nat.Prime 50000063 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c838⟩, 1)]

private theorem c945 : Nat.Prime 52034023 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 3), (⟨_, c15⟩, 1), (⟨_, c466⟩, 1)]

private theorem c946 : Nat.Prime 57939913 :=
  lucas _ 5 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 2), (⟨_, c9⟩, 1), (⟨_, c507⟩, 1)]

private theorem c947 : Nat.Prime 63380269 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c3⟩, 1), (⟨_, c37⟩, 1), (⟨_, c199⟩, 1)]

private theorem c948 : Nat.Prime 63878281 :=
  lucas _ 7 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c11⟩, 1), (⟨_, c443⟩, 1)]

private theorem c949 : Nat.Prime 65410691 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c868⟩, 1)]

private theorem c950 : Nat.Prime 65890843 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c9⟩, 1), (⟨_, c698⟩, 1)]

private theorem c951 : Nat.Prime 66499931 :=
  lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c13⟩, 1), (⟨_, c489⟩, 1)]

private theorem c952 : Nat.Prime 75685999 :=
  lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c9⟩, 1), (⟨_, c703⟩, 1)]

private theorem c953 : Nat.Prime 78214177 :=
  lucas _ 5 [(⟨_, c0⟩, 5), (⟨_, c1⟩, 2), (⟨_, c16⟩, 1), (⟨_, c316⟩, 1)]

private theorem c954 : Nat.Prime 78321151 :=
  lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c2⟩, 2), (⟨_, c639⟩, 1)]

private theorem c955 : Nat.Prime 79422227 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c5⟩, 2), (⟨_, c663⟩, 1)]

private theorem c956 : Nat.Prime 80612261 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 1), (⟨_, c845⟩, 1)]

private theorem c957 : Nat.Prime 80659499 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c9⟩, 1), (⟨_, c772⟩, 1)]

private theorem c958 : Nat.Prime 83439407 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c304⟩, 1), (⟨_, c410⟩, 1)]

private theorem c959 : Nat.Prime 88111963 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 4), (⟨_, c720⟩, 1)]

private theorem c960 : Nat.Prime 90940273 :=
  lucas _ 5 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c64⟩, 1), (⟨_, c355⟩, 1)]

private theorem c961 : Nat.Prime 92727473 :=
  lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c124⟩, 1), (⟨_, c379⟩, 1)]

private theorem c962 : Nat.Prime 98686829 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c916⟩, 1)]

private theorem c963 : Nat.Prime 99999931 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c827⟩, 1)]

private theorem c964 : Nat.Prime 100000037 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c917⟩, 1)]

private theorem c965 : Nat.Prime 100000127 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c944⟩, 1)]

private theorem c966 : Nat.Prime 100000217 :=
  lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c78⟩, 1), (⟨_, c512⟩, 1)]

private theorem c967 : Nat.Prime 100000223 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c6⟩, 1), (⟨_, c23⟩, 1), (⟨_, c317⟩, 1)]

private theorem c968 : Nat.Prime 101869057 :=
  lucas _ 7 [(⟨_, c0⟩, 9), (⟨_, c1⟩, 3), (⟨_, c372⟩, 1)]

private theorem c969 : Nat.Prime 107143021 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 3), (⟨_, c2⟩, 1), (⟨_, c653⟩, 1)]

private theorem c970 : Nat.Prime 114649607 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c11⟩, 1), (⟨_, c782⟩, 1)]

private theorem c971 : Nat.Prime 120000007 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c3⟩, 1), (⟨_, c758⟩, 1)]

private theorem c972 : Nat.Prime 122092939 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c4⟩, 1), (⟨_, c20⟩, 1), (⟨_, c390⟩, 1)]

private theorem c973 : Nat.Prime 124050587 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c4⟩, 1), (⟨_, c865⟩, 1)]

private theorem c974 : Nat.Prime 132999863 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c951⟩, 1)]

private theorem c975 : Nat.Prime 139581877 :=
  lucas _ 5 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c12⟩, 1), (⟨_, c535⟩, 1)]

private theorem c976 : Nat.Prime 141790937 :=
  lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c3⟩, 1), (⟨_, c817⟩, 1)]

private theorem c977 : Nat.Prime 142857317 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c3⟩, 1), (⟨_, c165⟩, 1), (⟨_, c312⟩, 1)]

private theorem c978 : Nat.Prime 145932991 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c732⟩, 1)]

private theorem c979 : Nat.Prime 165884749 :=
  lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c896⟩, 1)]

private theorem c980 : Nat.Prime 177522421 :=
  lucas _ 13 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c825⟩, 1)]

private theorem c981 : Nat.Prime 189635441 :=
  lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c2⟩, 1), (⟨_, c16⟩, 1), (⟨_, c534⟩, 1)]

private theorem c982 : Nat.Prime 200000081 :=
  lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c7⟩, 1), (⟨_, c471⟩, 1)]

private theorem c983 : Nat.Prime 200000083 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c927⟩, 1)]

private theorem c984 : Nat.Prime 200000237 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c943⟩, 1)]

private theorem c985 : Nat.Prime 200000239 :=
  lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c929⟩, 1)]

private theorem c986 : Nat.Prime 203999951 :=
  lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 2), (⟨_, c3⟩, 1), (⟨_, c4⟩, 2), (⟨_, c319⟩, 1)]

private theorem c987 : Nat.Prime 208108337 :=
  lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c98⟩, 1), (⟨_, c493⟩, 1)]

private theorem c988 : Nat.Prime 208205801 :=
  lucas _ 6 [(⟨_, c0⟩, 3), (⟨_, c2⟩, 2), (⟨_, c4⟩, 1), (⟨_, c6⟩, 1), (⟨_, c7⟩, 1), (⟨_, c61⟩, 1)]

private theorem c989 : Nat.Prime 216191299 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c58⟩, 1), (⟨_, c620⟩, 1)]

private theorem c990 : Nat.Prime 220258037 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c15⟩, 1), (⟨_, c760⟩, 1)]

private theorem c991 : Nat.Prime 255813713 :=
  lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c3⟩, 2), (⟨_, c4⟩, 1), (⟨_, c510⟩, 1)]

private theorem c992 : Nat.Prime 292857421 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c857⟩, 1)]

private theorem c993 : Nat.Prime 323529457 :=
  lucas _ 5 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c870⟩, 1)]

private theorem c994 : Nat.Prime 333430841 :=
  lucas _ 6 [(⟨_, c0⟩, 3), (⟨_, c2⟩, 1), (⟨_, c876⟩, 1)]

private theorem c995 : Nat.Prime 352324421 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c815⟩, 1)]

private theorem c996 : Nat.Prime 354253111 :=
  lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c16⟩, 1), (⟨_, c55⟩, 1), (⟨_, c126⟩, 1)]

private theorem c997 : Nat.Prime 363761093 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c960⟩, 1)]

private theorem c998 : Nat.Prime 400001099 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c921⟩, 1)]

private theorem c999 : Nat.Prime 400001101 :=
  lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 2), (⟨_, c106⟩, 1), (⟨_, c236⟩, 1)]

private theorem c1000 : Nat.Prime 400001111 :=
  lucas _ 22 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c7⟩, 1), (⟨_, c803⟩, 1)]

private theorem c1001 : Nat.Prime 400001113 :=
  lucas _ 5 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 3), (⟨_, c3⟩, 3), (⟨_, c337⟩, 1)]

private theorem c1002 : Nat.Prime 436375837 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 4), (⟨_, c5⟩, 1), (⟨_, c64⟩, 1), (⟨_, c66⟩, 1)]

private theorem c1003 : Nat.Prime 462500911 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c12⟩, 1), (⟨_, c617⟩, 1)]

private theorem c1004 : Nat.Prime 469421767 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c4⟩, 1), (⟨_, c8⟩, 1), (⟨_, c600⟩, 1)]

private theorem c1005 : Nat.Prime 469565053 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c4⟩, 1), (⟨_, c26⟩, 1), (⟨_, c522⟩, 1)]

private theorem c1006 : Nat.Prime 480195841 :=
  lucas _ 7 [(⟨_, c0⟩, 8), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c8⟩, 1), (⟨_, c338⟩, 1)]

private theorem c1007 : Nat.Prime 481120639 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c6⟩, 1), (⟨_, c854⟩, 1)]

private theorem c1008 : Nat.Prime 500001179 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c6⟩, 1), (⟨_, c216⟩, 1), (⟨_, c388⟩, 1)]

private theorem c1009 : Nat.Prime 545083843 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c114⟩, 1), (⟨_, c621⟩, 1)]

private theorem c1010 : Nat.Prime 587500981 :=
  lucas _ 10 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c4⟩, 2), (⟨_, c585⟩, 1)]

private theorem c1011 : Nat.Prime 596518829 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c303⟩, 1), (⟨_, c529⟩, 1)]

private theorem c1012 : Nat.Prime 600000017 :=
  lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c712⟩, 1)]

private theorem c1013 : Nat.Prime 600000019 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c109⟩, 1), (⟨_, c633⟩, 1)]

private theorem c1014 : Nat.Prime 600000761 :=
  lucas _ 6 [(⟨_, c0⟩, 3), (⟨_, c2⟩, 1), (⟨_, c152⟩, 1), (⟨_, c446⟩, 1)]

private theorem c1015 : Nat.Prime 600000763 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c965⟩, 1)]

private theorem c1016 : Nat.Prime 600000809 :=
  lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c4⟩, 1), (⟨_, c871⟩, 1)]

private theorem c1017 : Nat.Prime 600000811 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c7⟩, 1), (⟨_, c15⟩, 1), (⟨_, c476⟩, 1)]

private theorem c1018 : Nat.Prime 600001607 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c41⟩, 1), (⟨_, c787⟩, 1)]

private theorem c1019 : Nat.Prime 600001609 :=
  lucas _ 29 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c7⟩, 1), (⟨_, c38⟩, 1), (⟨_, c383⟩, 1)]

private theorem c1020 : Nat.Prime 648347197 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c22⟩, 1), (⟨_, c594⟩, 1)]

private theorem c1021 : Nat.Prime 666861683 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c994⟩, 1)]

private theorem c1022 : Nat.Prime 800000447 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c10⟩, 1), (⟨_, c12⟩, 1), (⟨_, c544⟩, 1)]

private theorem c1023 : Nat.Prime 800000449 :=
  lucas _ 7 [(⟨_, c0⟩, 6), (⟨_, c1⟩, 1), (⟨_, c5⟩, 1), (⟨_, c685⟩, 1)]

private theorem c1024 : Nat.Prime 831646261 :=
  lucas _ 7 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c23⟩, 1), (⟨_, c557⟩, 1)]

private theorem c1025 : Nat.Prime 888026333 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c7⟩, 1), (⟨_, c192⟩, 1), (⟨_, c383⟩, 1)]

private theorem c1026 : Nat.Prime 1000000409 :=
  lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c4⟩, 1), (⟨_, c282⟩, 2)]

private theorem c1027 : Nat.Prime 1000000411 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c927⟩, 1)]

private theorem c1028 : Nat.Prime 1000001789 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c254⟩, 1), (⟨_, c598⟩, 1)]

private theorem c1029 : Nat.Prime 1000001791 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c889⟩, 1)]

private theorem c1030 : Nat.Prime 1000002359 :=
  lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c1008⟩, 1)]

private theorem c1031 : Nat.Prime 1000002361 :=
  lucas _ 11 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c9⟩, 1), (⟨_, c536⟩, 1)]

private theorem c1032 : Nat.Prime 1107142381 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c72⟩, 1), (⟨_, c455⟩, 1)]

private theorem c1033 : Nat.Prime 1182165641 :=
  lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c2⟩, 1), (⟨_, c23⟩, 1), (⟨_, c688⟩, 1)]

private theorem c1034 : Nat.Prime 1198797011 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c17⟩, 1), (⟨_, c40⟩, 1), (⟨_, c412⟩, 1)]

private theorem c1035 : Nat.Prime 1200000071 :=
  lucas _ 14 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c971⟩, 1)]

private theorem c1036 : Nat.Prime 1200000073 :=
  lucas _ 5 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c90⟩, 1), (⟨_, c599⟩, 1)]

private theorem c1037 : Nat.Prime 1200001091 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c15⟩, 1), (⟨_, c810⟩, 1)]

private theorem c1038 : Nat.Prime 1200001093 :=
  lucas _ 5 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c9⟩, 1), (⟨_, c77⟩, 1), (⟨_, c389⟩, 1)]

private theorem c1039 : Nat.Prime 1200001739 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c5⟩, 2), (⟨_, c835⟩, 1)]

private theorem c1040 : Nat.Prime 1200001741 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c20⟩, 1), (⟨_, c533⟩, 1)]

private theorem c1041 : Nat.Prime 1200002231 :=
  lucas _ 21 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c8⟩, 1), (⟨_, c740⟩, 1)]

private theorem c1042 : Nat.Prime 1200002233 :=
  lucas _ 5 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c4⟩, 1), (⟨_, c5⟩, 1), (⟨_, c65⟩, 1), (⟨_, c160⟩, 1)]

private theorem c1043 : Nat.Prime 1320001201 :=
  lucas _ 11 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 2), (⟨_, c2⟩, 2), (⟨_, c3⟩, 3), (⟨_, c156⟩, 1)]

private theorem c1044 : Nat.Prime 1400002421 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 1), (⟨_, c15⟩, 1), (⟨_, c41⟩, 1), (⟨_, c370⟩, 1)]

private theorem c1045 : Nat.Prime 1400002423 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c3⟩, 2), (⟨_, c5⟩, 2), (⟨_, c7⟩, 1), (⟨_, c192⟩, 1)]

private theorem c1046 : Nat.Prime 1600000319 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c12⟩, 1), (⟨_, c27⟩, 1), (⟨_, c28⟩, 1), (⟨_, c51⟩, 1)]

private theorem c1047 : Nat.Prime 1600000321 :=
  lucas _ 7 [(⟨_, c0⟩, 6), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c14⟩, 1), (⟨_, c524⟩, 1)]

private theorem c1048 : Nat.Prime 1600000511 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c44⟩, 1), (⟨_, c746⟩, 1)]

private theorem c1049 : Nat.Prime 1600000513 :=
  lucas _ 13 [(⟨_, c0⟩, 9), (⟨_, c1⟩, 1), (⟨_, c4⟩, 1), (⟨_, c59⟩, 1), (⟨_, c67⟩, 1)]

private theorem c1050 : Nat.Prime 1714288097 :=
  lucas _ 3 [(⟨_, c0⟩, 5), (⟨_, c10⟩, 1), (⟨_, c23⟩, 1), (⟨_, c474⟩, 1)]

private theorem c1051 : Nat.Prime 1734865313 :=
  lucas _ 3 [(⟨_, c0⟩, 5), (⟨_, c74⟩, 1), (⟨_, c624⟩, 1)]

private theorem c1052 : Nat.Prime 1762498537 :=
  lucas _ 5 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c24⟩, 1), (⟨_, c82⟩, 1), (⟨_, c213⟩, 1)]

private theorem c1053 : Nat.Prime 1800004697 :=
  lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c3⟩, 1), (⟨_, c922⟩, 1)]

private theorem c1054 : Nat.Prime 1800004699 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c132⟩, 1), (⟨_, c614⟩, 1)]

private theorem c1055 : Nat.Prime 1800004859 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c268⟩, 1), (⟨_, c683⟩, 1)]

private theorem c1056 : Nat.Prime 1800004861 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c11⟩, 1), (⟨_, c673⟩, 1)]

private theorem c1057 : Nat.Prime 2000000279 :=
  lucas _ 14 [(⟨_, c0⟩, 1), (⟨_, c10⟩, 1), (⟨_, c19⟩, 1), (⟨_, c51⟩, 1), (⟨_, c221⟩, 1)]

private theorem c1058 : Nat.Prime 2000002259 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c43⟩, 1), (⟨_, c859⟩, 1)]

private theorem c1059 : Nat.Prime 2000002261 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c8⟩, 1), (⟨_, c18⟩, 1), (⟨_, c24⟩, 1), (⟨_, c47⟩, 1)]

private theorem c1060 : Nat.Prime 2000002439 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c977⟩, 1)]

private theorem c1061 : Nat.Prime 2000002441 :=
  lucas _ 7 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c11⟩, 1), (⟨_, c708⟩, 1)]

private theorem c1062 : Nat.Prime 2000002619 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c107⟩, 1), (⟨_, c786⟩, 1)]

private theorem c1063 : Nat.Prime 2000003699 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 2), (⟨_, c4⟩, 1), (⟨_, c11⟩, 1), (⟨_, c12⟩, 1), (⟨_, c170⟩, 1)]

private theorem c1064 : Nat.Prime 2000003701 :=
  lucas _ 18 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 2), (⟨_, c869⟩, 1)]

private theorem c1065 : Nat.Prime 2050000717 :=
  lucas _ 5 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c24⟩, 1), (⟨_, c792⟩, 1)]

private theorem c1066 : Nat.Prime 2154542869 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 3), (⟨_, c909⟩, 1)]

private theorem c1067 : Nat.Prime 2200000967 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c495⟩, 1), (⟨_, c547⟩, 1)]

private theorem c1068 : Nat.Prime 2200000969 :=
  lucas _ 7 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 2), (⟨_, c4⟩, 1), (⟨_, c8⟩, 2), (⟨_, c16⟩, 1), (⟨_, c23⟩, 1)]

private theorem c1069 : Nat.Prime 2200003277 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c11⟩, 1), (⟨_, c899⟩, 1)]

private theorem c1070 : Nat.Prime 2200003279 :=
  lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c4⟩, 1), (⟨_, c9⟩, 1), (⟨_, c764⟩, 1)]

private theorem c1071 : Nat.Prime 2344767889 :=
  lucas _ 11 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c28⟩, 1), (⟨_, c705⟩, 1)]

private theorem c1072 : Nat.Prime 2364331283 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1033⟩, 1)]

private theorem c1073 : Nat.Prime 2392926113 :=
  lucas _ 3 [(⟨_, c0⟩, 5), (⟨_, c377⟩, 1), (⟨_, c401⟩, 1)]

private theorem c1074 : Nat.Prime 2400001727 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c491⟩, 1), (⟨_, c559⟩, 1)]

private theorem c1075 : Nat.Prime 2400001729 :=
  lucas _ 13 [(⟨_, c0⟩, 6), (⟨_, c1⟩, 1), (⟨_, c20⟩, 1), (⟨_, c637⟩, 1)]

private theorem c1076 : Nat.Prime 2400003887 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c7⟩, 1), (⟨_, c17⟩, 1), (⟨_, c46⟩, 1), (⟨_, c117⟩, 1)]

private theorem c1077 : Nat.Prime 2400003889 :=
  lucas _ 7 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c16⟩, 1), (⟨_, c82⟩, 1), (⟨_, c222⟩, 1)]

private theorem c1078 : Nat.Prime 2446262477 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c3⟩, 2), (⟨_, c894⟩, 1)]

private theorem c1079 : Nat.Prime 2620727537 :=
  lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c3⟩, 1), (⟨_, c13⟩, 1), (⟨_, c721⟩, 1)]

private theorem c1080 : Nat.Prime 2669853479 :=
  lucas _ 13 [(⟨_, c0⟩, 1), (⟨_, c8⟩, 3), (⟨_, c606⟩, 1)]

private theorem c1081 : Nat.Prime 2747249023 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c949⟩, 1)]

private theorem c1082 : Nat.Prime 2799999971 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c198⟩, 1), (⟨_, c644⟩, 1)]

private theorem c1083 : Nat.Prime 2799999973 :=
  lucas _ 14 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c20⟩, 1), (⟨_, c25⟩, 1), (⟨_, c32⟩, 1)]

private theorem c1084 : Nat.Prime 2800000811 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c6⟩, 1), (⟨_, c70⟩, 1), (⟨_, c543⟩, 1)]

private theorem c1085 : Nat.Prime 2800000813 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c15⟩, 1), (⟨_, c31⟩, 1), (⟨_, c318⟩, 1)]

private theorem c1086 : Nat.Prime 2800004171 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c22⟩, 1), (⟨_, c828⟩, 1)]

private theorem c1087 : Nat.Prime 2800004173 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c9⟩, 1), (⟨_, c764⟩, 1)]

private theorem c1088 : Nat.Prime 2800006019 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c17⟩, 1), (⟨_, c45⟩, 1), (⟨_, c610⟩, 1)]

private theorem c1089 : Nat.Prime 2800006021 :=
  lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c3⟩, 2), (⟨_, c94⟩, 1), (⟨_, c104⟩, 1)]

private theorem c1090 : Nat.Prime 3000003959 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c22⟩, 1), (⟨_, c81⟩, 1), (⟨_, c351⟩, 1)]

private theorem c1091 : Nat.Prime 3000003961 :=
  lucas _ 13 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c918⟩, 1)]

private theorem c1092 : Nat.Prime 3000004589 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c3⟩, 1), (⟨_, c969⟩, 1)]

private theorem c1093 : Nat.Prime 3000004619 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c5⟩, 1), (⟨_, c21⟩, 1), (⟨_, c779⟩, 1)]

private theorem c1094 : Nat.Prime 3000004621 :=
  lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c6⟩, 1), (⟨_, c7⟩, 1), (⟨_, c632⟩, 1)]

private theorem c1095 : Nat.Prime 3000007499 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c301⟩, 1), (⟨_, c701⟩, 1)]

private theorem c1096 : Nat.Prime 3000007501 :=
  lucas _ 10 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 4), (⟨_, c3⟩, 1), (⟨_, c563⟩, 1)]

private theorem c1097 : Nat.Prime 3000007739 :=
  lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c5⟩, 1), (⟨_, c235⟩, 1), (⟨_, c378⟩, 1)]

private theorem c1098 : Nat.Prime 3000007741 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c121⟩, 1), (⟨_, c574⟩, 1)]

private theorem c1099 : Nat.Prime 3249999967 :=
  lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c201⟩, 1), (⟨_, c691⟩, 1)]

private theorem c1100 : Nat.Prime 3473649889 :=
  lucas _ 14 [(⟨_, c0⟩, 5), (⟨_, c1⟩, 1), (⟨_, c8⟩, 1), (⟨_, c12⟩, 1), (⟨_, c531⟩, 1)]

private theorem c1101 : Nat.Prime 3480000661 :=
  lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c30⟩, 1), (⟨_, c630⟩, 1)]

private theorem c1102 : Nat.Prime 3600000539 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c141⟩, 1), (⟨_, c799⟩, 1)]

private theorem c1103 : Nat.Prime 3600000541 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c910⟩, 1)]

private theorem c1104 : Nat.Prime 3600001439 :=
  lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c4⟩, 2), (⟨_, c900⟩, 1)]

private theorem c1105 : Nat.Prime 3600001441 :=
  lucas _ 29 [(⟨_, c0⟩, 5), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c7⟩, 1), (⟨_, c471⟩, 1)]

private theorem c1106 : Nat.Prime 3600007379 :=
  lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c4⟩, 1), (⟨_, c12⟩, 1), (⟨_, c843⟩, 1)]

private theorem c1107 : Nat.Prime 3600007381 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c6⟩, 1), (⟨_, c8⟩, 1), (⟨_, c554⟩, 1)]

private theorem c1108 : Nat.Prime 3600007559 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 2), (⟨_, c7⟩, 1), (⟨_, c13⟩, 1), (⟨_, c545⟩, 1)]

private theorem c1109 : Nat.Prime 3600007561 :=
  lucas _ 7 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c24⟩, 1), (⟨_, c601⟩, 1)]

private theorem c1110 : Nat.Prime 3800002697 :=
  lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c3⟩, 1), (⟨_, c306⟩, 1), (⟨_, c459⟩, 1)]

private theorem c1111 : Nat.Prime 3800002699 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c7⟩, 1), (⟨_, c888⟩, 1)]

private theorem c1112 : Nat.Prime 4000000559 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c1057⟩, 1)]

private theorem c1113 : Nat.Prime 4000000561 :=
  lucas _ 13 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c903⟩, 1)]

private theorem c1114 : Nat.Prime 4000005239 :=
  lucas _ 17 [(⟨_, c0⟩, 1), (⟨_, c1062⟩, 1)]

private theorem c1115 : Nat.Prime 4000009199 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c351⟩, 1), (⟨_, c690⟩, 1)]

private theorem c1116 : Nat.Prime 4000009201 :=
  lucas _ 31 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c2⟩, 2), (⟨_, c4⟩, 1), (⟨_, c7⟩, 1), (⟨_, c12⟩, 1), (⟨_, c74⟩, 1)]

private theorem c1117 : Nat.Prime 4200008609 :=
  lucas _ 3 [(⟨_, c0⟩, 5), (⟨_, c255⟩, 1), (⟨_, c550⟩, 1)]

private theorem c1118 : Nat.Prime 4200008611 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c6⟩, 1), (⟨_, c8⟩, 1), (⟨_, c554⟩, 1)]

private theorem c1119 : Nat.Prime 4300004213 :=
  lucas _ 3 [(⟨_, c0⟩, 2), (⟨_, c3⟩, 2), (⟨_, c202⟩, 1), (⟨_, c441⟩, 1)]

private theorem c1120 : Nat.Prime 4400008271 :=
  lucas _ 14 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c24⟩, 1), (⟨_, c97⟩, 1), (⟨_, c164⟩, 1)]

private theorem c1121 : Nat.Prime 4400008273 :=
  lucas _ 5 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 2), (⟨_, c4⟩, 1), (⟨_, c6⟩, 1), (⟨_, c15⟩, 1), (⟨_, c272⟩, 1)]

private theorem c1122 : Nat.Prime 4600002713 :=
  lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c15⟩, 1), (⟨_, c230⟩, 1), (⟨_, c334⟩, 1)]

private theorem c1123 : Nat.Prime 4750008217 :=
  lucas _ 7 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c6⟩, 1), (⟨_, c892⟩, 1)]

private theorem c1124 : Nat.Prime 4800002591 :=
  lucas _ 13 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c49⟩, 1), (⟨_, c802⟩, 1)]

private theorem c1125 : Nat.Prime 4800002593 :=
  lucas _ 5 [(⟨_, c0⟩, 5), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c30⟩, 1), (⟨_, c328⟩, 1)]

private theorem c1126 : Nat.Prime 4800004799 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c31⟩, 1), (⟨_, c906⟩, 1)]

private theorem c1127 : Nat.Prime 4800004801 :=
  lucas _ 13 [(⟨_, c0⟩, 6), (⟨_, c1⟩, 1), (⟨_, c2⟩, 2), (⟨_, c25⟩, 1), (⟨_, c402⟩, 1)]

private theorem c1128 : Nat.Prime 4999999799 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c344⟩, 1), (⟨_, c704⟩, 1)]

private theorem c1129 : Nat.Prime 4999999801 :=
  lucas _ 7 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c2⟩, 2), (⟨_, c209⟩, 1), (⟨_, c323⟩, 1)]

private theorem c1130 : Nat.Prime 5000006699 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c479⟩, 1), (⟨_, c615⟩, 1)]

private theorem c1131 : Nat.Prime 5000006701 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c2⟩, 2), (⟨_, c5⟩, 1), (⟨_, c702⟩, 1)]

private theorem c1132 : Nat.Prime 5000013449 :=
  lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c283⟩, 1), (⟨_, c643⟩, 1)]

private theorem c1133 : Nat.Prime 5000013451 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c2⟩, 2), (⟨_, c890⟩, 1)]

private theorem c1134 : Nat.Prime 5200002131 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c119⟩, 1), (⟨_, c735⟩, 1)]

private theorem c1135 : Nat.Prime 5200002133 :=
  lucas _ 5 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c5⟩, 1), (⟨_, c927⟩, 1)]

private theorem c1136 : Nat.Prime 5269969339 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c46⟩, 1), (⟨_, c847⟩, 1)]

private theorem c1137 : Nat.Prime 5400002591 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c127⟩, 1), (⟨_, c733⟩, 1)]

private theorem c1138 : Nat.Prime 5400002593 :=
  lucas _ 10 [(⟨_, c0⟩, 5), (⟨_, c1⟩, 3), (⟨_, c10⟩, 1), (⟨_, c11⟩, 1), (⟨_, c340⟩, 1)]

private theorem c1139 : Nat.Prime 5400009449 :=
  lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c142⟩, 1), (⟨_, c737⟩, 1)]

private theorem c1140 : Nat.Prime 5400009451 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 3), (⟨_, c2⟩, 2), (⟨_, c4⟩, 1), (⟨_, c21⟩, 1), (⟨_, c316⟩, 1)]

private theorem c1141 : Nat.Prime 5400011987 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c56⟩, 2), (⟨_, c528⟩, 1)]

private theorem c1142 : Nat.Prime 5400011989 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 3), (⟨_, c3⟩, 1), (⟨_, c6⟩, 1), (⟨_, c23⟩, 1), (⟨_, c317⟩, 1)]

private theorem c1143 : Nat.Prime 5519993707 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c115⟩, 1), (⟨_, c706⟩, 1)]

private theorem c1144 : Nat.Prime 6000003299 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c20⟩, 1), (⟨_, c935⟩, 1)]

private theorem c1145 : Nat.Prime 6000003301 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 2), (⟨_, c39⟩, 1), (⟨_, c43⟩, 1), (⟨_, c103⟩, 1)]

private theorem c1146 : Nat.Prime 6000007439 :=
  lucas _ 19 [(⟨_, c0⟩, 1), (⟨_, c6⟩, 1), (⟨_, c251⟩, 1), (⟨_, c577⟩, 1)]

private theorem c1147 : Nat.Prime 6000007441 :=
  lucas _ 11 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c838⟩, 1)]

private theorem c1148 : Nat.Prime 6000008279 :=
  lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c4⟩, 1), (⟨_, c336⟩, 1), (⟨_, c553⟩, 1)]

private theorem c1149 : Nat.Prime 6000008281 :=
  lucas _ 13 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c116⟩, 1), (⟨_, c408⟩, 1)]

private theorem c1150 : Nat.Prime 6000009179 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1092⟩, 1)]

private theorem c1151 : Nat.Prime 6000009181 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c4⟩, 1), (⟨_, c249⟩, 1), (⟨_, c295⟩, 1)]

private theorem c1152 : Nat.Prime 6000012059 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c20⟩, 1), (⟨_, c44⟩, 1), (⟨_, c657⟩, 1)]

private theorem c1153 : Nat.Prime 6000012061 :=
  lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c25⟩, 1), (⟨_, c625⟩, 1)]

private theorem c1154 : Nat.Prime 6200004401 :=
  lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c2⟩, 2), (⟨_, c902⟩, 1)]

private theorem c1155 : Nat.Prime 6200004403 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c10⟩, 1), (⟨_, c888⟩, 1)]

private theorem c1156 : Nat.Prime 6219350647 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c11⟩, 1), (⟨_, c920⟩, 1)]

private theorem c1157 : Nat.Prime 6600000791 :=
  lucas _ 23 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c356⟩, 1), (⟨_, c605⟩, 1)]

private theorem c1158 : Nat.Prime 6600000793 :=
  lucas _ 15 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c837⟩, 1)]

private theorem c1159 : Nat.Prime 6600002441 :=
  lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c2⟩, 1), (⟨_, c375⟩, 1), (⟨_, c488⟩, 1)]

private theorem c1160 : Nat.Prime 6600002443 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c4⟩, 1), (⟨_, c964⟩, 1)]

private theorem c1161 : Nat.Prime 6600004421 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 1), (⟨_, c49⟩, 1), (⟨_, c776⟩, 1)]

private theorem c1162 : Nat.Prime 6600004423 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c4⟩, 1), (⟨_, c8⟩, 1), (⟨_, c14⟩, 1), (⟨_, c593⟩, 1)]

private theorem c1163 : Nat.Prime 6600017027 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c8⟩, 1), (⟨_, c9⟩, 1), (⟨_, c30⟩, 1), (⟨_, c37⟩, 1), (⟨_, c51⟩, 1)]

private theorem c1164 : Nat.Prime 6600017029 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c4⟩, 1), (⟨_, c121⟩, 1), (⟨_, c574⟩, 1)]

private theorem c1165 : Nat.Prime 6800008091 :=
  lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c102⟩, 1), (⟨_, c763⟩, 1)]

private theorem c1166 : Nat.Prime 6800008093 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c6⟩, 1), (⟨_, c929⟩, 1)]

private theorem c1167 : Nat.Prime 7200001079 :=
  lucas _ 13 [(⟨_, c0⟩, 1), (⟨_, c1102⟩, 1)]

private theorem c1168 : Nat.Prime 7200013607 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c178⟩, 1), (⟨_, c820⟩, 1)]

private theorem c1169 : Nat.Prime 7200013609 :=
  lucas _ 7 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 2), (⟨_, c12⟩, 1), (⟨_, c80⟩, 1), (⟨_, c346⟩, 1)]

private theorem c1170 : Nat.Prime 7400012579 :=
  lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c16⟩, 1), (⟨_, c878⟩, 1)]

private theorem c1171 : Nat.Prime 7400014577 :=
  lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c1003⟩, 1)]

private theorem c1172 : Nat.Prime 7400014579 :=
  lucas _ 10 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 3), (⟨_, c4⟩, 1), (⟨_, c11⟩, 1), (⟨_, c28⟩, 1), (⟨_, c273⟩, 1)]

private theorem c1173 : Nat.Prime 7600008131 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c4⟩, 1), (⟨_, c5⟩, 1), (⟨_, c862⟩, 1)]

private theorem c1174 : Nat.Prime 7600008133 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c7⟩, 1), (⟨_, c12⟩, 1), (⟨_, c674⟩, 1)]

private theorem c1175 : Nat.Prime 7685604317 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c5⟩, 1), (⟨_, c73⟩, 1), (⟨_, c700⟩, 1)]

private theorem c1176 : Nat.Prime 7719971899 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c6⟩, 1), (⟨_, c952⟩, 1)]

private theorem c1177 : Nat.Prime 7800010763 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c406⟩, 1), (⟨_, c699⟩, 1)]

private theorem c1178 : Nat.Prime 7900001579 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 2), (⟨_, c956⟩, 1)]

private theorem c1179 : Nat.Prime 8000005919 :=
  lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c17⟩, 1), (⟨_, c47⟩, 1), (⟨_, c679⟩, 1)]

private theorem c1180 : Nat.Prime 8000005921 :=
  lucas _ 13 [(⟨_, c0⟩, 5), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c46⟩, 1), (⟨_, c583⟩, 1)]

private theorem c1181 : Nat.Prime 8000010479 :=
  lucas _ 13 [(⟨_, c0⟩, 1), (⟨_, c1114⟩, 1)]

private theorem c1182 : Nat.Prime 8000010481 :=
  lucas _ 23 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 2), (⟨_, c4⟩, 1), (⟨_, c569⟩, 1)]

private theorem c1183 : Nat.Prime 8000020799 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c20⟩, 1), (⟨_, c81⟩, 1), (⟨_, c207⟩, 1)]

private theorem c1184 : Nat.Prime 8000020801 :=
  lucas _ 7 [(⟨_, c0⟩, 6), (⟨_, c1⟩, 2), (⟨_, c2⟩, 2), (⟨_, c723⟩, 1)]

private theorem c1185 : Nat.Prime 8200002869 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1065⟩, 1)]

private theorem c1186 : Nat.Prime 8200002871 :=
  lucas _ 15 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 3), (⟨_, c2⟩, 1), (⟨_, c6⟩, 1), (⟨_, c12⟩, 1), (⟨_, c541⟩, 1)]

private theorem c1187 : Nat.Prime 8200007789 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c3⟩, 1), (⟨_, c992⟩, 1)]

private theorem c1188 : Nat.Prime 8200010249 :=
  lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c6⟩, 1), (⟨_, c226⟩, 1), (⟨_, c513⟩, 1)]

private theorem c1189 : Nat.Prime 8200010251 :=
  lucas _ 14 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c2⟩, 3), (⟨_, c12⟩, 1), (⟨_, c26⟩, 1), (⟨_, c136⟩, 1)]

private theorem c1190 : Nat.Prime 8400009071 :=
  lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c12⟩, 1), (⟨_, c270⟩, 1), (⟨_, c366⟩, 1)]

private theorem c1191 : Nat.Prime 8400009073 :=
  lucas _ 19 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c5⟩, 1), (⟨_, c798⟩, 1)]

private theorem c1192 : Nat.Prime 8600008427 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1119⟩, 1)]

private theorem c1193 : Nat.Prime 8600008429 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c4⟩, 1), (⟨_, c13⟩, 1), (⟨_, c713⟩, 1)]

private theorem c1194 : Nat.Prime 8600010491 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c6⟩, 1), (⟨_, c53⟩, 1), (⟨_, c654⟩, 1)]

private theorem c1195 : Nat.Prime 8600010493 :=
  lucas _ 11 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c11⟩, 1), (⟨_, c13⟩, 1), (⟨_, c708⟩, 1)]

private theorem c1196 : Nat.Prime 8750009887 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c13⟩, 1), (⟨_, c932⟩, 1)]

private theorem c1197 : Nat.Prime 8800006511 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c37⟩, 1), (⟨_, c214⟩, 1), (⟨_, c276⟩, 1)]

private theorem c1198 : Nat.Prime 8800006513 :=
  lucas _ 10 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c4⟩, 1), (⟨_, c46⟩, 1), (⟨_, c583⟩, 1)]

private theorem c1199 : Nat.Prime 8999998199 :=
  lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c19⟩, 1), (⟨_, c947⟩, 1)]

private theorem c1200 : Nat.Prime 8999998201 :=
  lucas _ 7 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 2), (⟨_, c2⟩, 2), (⟨_, c858⟩, 1)]

private theorem c1201 : Nat.Prime 9000014039 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c397⟩, 1), (⟨_, c711⟩, 1)]

private theorem c1202 : Nat.Prime 9000014041 :=
  lucas _ 11 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c124⟩, 1), (⟨_, c518⟩, 1)]

private theorem c1203 : Nat.Prime 9200005427 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1122⟩, 1)]

private theorem c1204 : Nat.Prime 9200005429 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c7⟩, 1), (⟨_, c8⟩, 1), (⟨_, c791⟩, 1)]

private theorem c1205 : Nat.Prime 9400015697 :=
  lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c1010⟩, 1)]

private theorem c1206 : Nat.Prime 9400015699 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c14⟩, 1), (⟨_, c17⟩, 1), (⟨_, c27⟩, 1), (⟨_, c327⟩, 1)]

private theorem c1207 : Nat.Prime 9599995679 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c5⟩, 1), (⟨_, c139⟩, 1), (⟨_, c568⟩, 1)]

private theorem c1208 : Nat.Prime 9599995681 :=
  lucas _ 17 [(⟨_, c0⟩, 5), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c4⟩, 1), (⟨_, c10⟩, 1), (⟨_, c23⟩, 1), (⟨_, c111⟩, 1)]

private theorem c1209 : Nat.Prime 9600018719 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c12⟩, 1), (⟨_, c196⟩, 1), (⟨_, c582⟩, 1)]

private theorem c1210 : Nat.Prime 9600018721 :=
  lucas _ 7 [(⟨_, c0⟩, 5), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c68⟩, 1), (⟨_, c564⟩, 1)]

private theorem c1211 : Nat.Prime 9750009457 :=
  lucas _ 7 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 2), (⟨_, c4⟩, 1), (⟨_, c6⟩, 1), (⟨_, c30⟩, 1), (⟨_, c262⟩, 1)]

private theorem c1212 : Nat.Prime 9799999901 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 2), (⟨_, c42⟩, 1), (⟨_, c52⟩, 1), (⟨_, c233⟩, 1)]

private theorem c1213 : Nat.Prime 9799999903 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c3⟩, 2), (⟨_, c4⟩, 1), (⟨_, c20⟩, 1), (⟨_, c25⟩, 1), (⟨_, c32⟩, 1)]

private theorem c1214 : Nat.Prime 9800018717 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c10⟩, 1), (⟨_, c13⟩, 1), (⟨_, c113⟩, 1), (⟨_, c260⟩, 1)]

private theorem c1215 : Nat.Prime 9800018719 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c3⟩, 2), (⟨_, c297⟩, 1), (⟨_, c393⟩, 1)]

private theorem c1216 : Nat.Prime 9800020187 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c4⟩, 1), (⟨_, c18⟩, 1), (⟨_, c168⟩, 1), (⟨_, c343⟩, 1)]

private theorem c1217 : Nat.Prime 9800020189 :=
  lucas _ 10 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c3⟩, 2), (⟨_, c864⟩, 1)]

private theorem c1218 : Nat.Prime 9999995699 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c11⟩, 1), (⟨_, c143⟩, 1), (⟨_, c219⟩, 1)]

private theorem c1219 : Nat.Prime 9999995701 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 2), (⟨_, c926⟩, 1)]

private theorem c1220 : Nat.Prime 10199996327 :=
  lucas _ 10 [(⟨_, c0⟩, 1), (⟨_, c5⟩, 1), (⟨_, c22⟩, 1), (⟨_, c855⟩, 1)]

private theorem c1221 : Nat.Prime 10199996329 :=
  lucas _ 7 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c6⟩, 1), (⟨_, c7⟩, 1), (⟨_, c55⟩, 1), (⟨_, c324⟩, 1)]

private theorem c1222 : Nat.Prime 10199997551 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 2), (⟨_, c986⟩, 1)]

private theorem c1223 : Nat.Prime 10199997553 :=
  lucas _ 5 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c6⟩, 1), (⟨_, c15⟩, 1), (⟨_, c664⟩, 1)]

private theorem c1224 : Nat.Prime 10200022031 :=
  lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c4⟩, 1), (⟨_, c961⟩, 1)]

private theorem c1225 : Nat.Prime 10200022033 :=
  lucas _ 7 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c6⟩, 1), (⟨_, c78⟩, 1), (⟨_, c512⟩, 1)]

private theorem c1226 : Nat.Prime 10500014909 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c28⟩, 1), (⟨_, c118⟩, 1), (⟨_, c520⟩, 1)]

private theorem c1227 : Nat.Prime 11000001539 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c6⟩, 1), (⟨_, c993⟩, 1)]

private theorem c1228 : Nat.Prime 11000001541 :=
  lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c4⟩, 1), (⟨_, c903⟩, 1)]

private theorem c1229 : Nat.Prime 11000022989 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c515⟩, 1), (⟨_, c590⟩, 1)]

private theorem c1230 : Nat.Prime 11000022991 :=
  lucas _ 19 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c4⟩, 1), (⟨_, c930⟩, 1)]

private theorem c1231 : Nat.Prime 11000024309 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c3⟩, 2), (⟨_, c5⟩, 1), (⟨_, c851⟩, 1)]

private theorem c1232 : Nat.Prime 11000024311 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c4⟩, 1), (⟨_, c16⟩, 1), (⟨_, c724⟩, 1)]

private theorem c1233 : Nat.Prime 11200013327 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c18⟩, 1), (⟨_, c45⟩, 1), (⟨_, c55⟩, 1), (⟨_, c203⟩, 1)]

private theorem c1234 : Nat.Prime 11200013329 :=
  lucas _ 11 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c929⟩, 1)]

private theorem c1235 : Nat.Prime 11200015007 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c7⟩, 1), (⟨_, c9⟩, 1), (⟨_, c883⟩, 1)]

private theorem c1236 : Nat.Prime 11200015009 :=
  lucas _ 11 [(⟨_, c0⟩, 5), (⟨_, c1⟩, 2), (⟨_, c3⟩, 1), (⟨_, c5⟩, 1), (⟨_, c702⟩, 1)]

private theorem c1237 : Nat.Prime 12210647831 :=
  lucas _ 13 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c148⟩, 1), (⟨_, c768⟩, 1)]

private theorem c1238 : Nat.Prime 12400009547 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c211⟩, 1), (⟨_, c839⟩, 1)]

private theorem c1239 : Nat.Prime 12400009549 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c10⟩, 1), (⟨_, c928⟩, 1)]

private theorem c1240 : Nat.Prime 12600002267 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c7⟩, 1), (⟨_, c10⟩, 1), (⟨_, c885⟩, 1)]

private theorem c1241 : Nat.Prime 12600002269 :=
  lucas _ 10 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c3⟩, 1), (⟨_, c6⟩, 1), (⟨_, c188⟩, 1), (⟨_, c229⟩, 1)]

private theorem c1242 : Nat.Prime 12600028097 :=
  lucas _ 3 [(⟨_, c0⟩, 6), (⟨_, c32⟩, 1), (⟨_, c775⟩, 1)]

private theorem c1243 : Nat.Prime 12600028099 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c3⟩, 1), (⟨_, c967⟩, 1)]

private theorem c1244 : Nat.Prime 12999989729 :=
  lucas _ 3 [(⟨_, c0⟩, 5), (⟨_, c4⟩, 1), (⟨_, c21⟩, 1), (⟨_, c710⟩, 1)]

private theorem c1245 : Nat.Prime 12999999869 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1099⟩, 1)]

private theorem c1246 : Nat.Prime 12999999871 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c4⟩, 1), (⟨_, c5⟩, 1), (⟨_, c20⟩, 1), (⟨_, c25⟩, 1), (⟨_, c32⟩, 1)]

private theorem c1247 : Nat.Prime 13000002989 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c3⟩, 1), (⟨_, c49⟩, 1), (⟨_, c801⟩, 1)]

private theorem c1248 : Nat.Prime 13000002991 :=
  lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c5⟩, 1), (⟨_, c244⟩, 1), (⟨_, c445⟩, 1)]

private theorem c1249 : Nat.Prime 13200008051 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 2), (⟨_, c16⟩, 1), (⟨_, c130⟩, 1), (⟨_, c342⟩, 1)]

private theorem c1250 : Nat.Prime 13200008053 :=
  lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c204⟩, 1), (⟨_, c392⟩, 1)]

private theorem c1251 : Nat.Prime 13200012011 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c1043⟩, 1)]

private theorem c1252 : Nat.Prime 13200012013 :=
  lucas _ 5 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c4⟩, 1), (⟨_, c9⟩, 1), (⟨_, c77⟩, 1), (⟨_, c389⟩, 1)]

private theorem c1253 : Nat.Prime 13399992629 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c4⟩, 1), (⟨_, c113⟩, 1), (⟨_, c709⟩, 1)]

private theorem c1254 : Nat.Prime 13600003127 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c37⟩, 1), (⟨_, c257⟩, 1), (⟨_, c451⟩, 1)]

private theorem c1255 : Nat.Prime 13600003129 :=
  lucas _ 13 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c6⟩, 1), (⟨_, c244⟩, 1), (⟨_, c445⟩, 1)]

private theorem c1256 : Nat.Prime 13800015041 :=
  lucas _ 13 [(⟨_, c0⟩, 6), (⟨_, c2⟩, 1), (⟨_, c3⟩, 3), (⟨_, c16⟩, 1), (⟨_, c234⟩, 1)]

private theorem c1257 : Nat.Prime 13800015043 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c4⟩, 1), (⟨_, c8⟩, 1), (⟨_, c880⟩, 1)]

private theorem c1258 : Nat.Prime 14400002159 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c1167⟩, 1)]

private theorem c1259 : Nat.Prime 14400002161 :=
  lucas _ 11 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c910⟩, 1)]

private theorem c1260 : Nat.Prime 14800025159 :=
  lucas _ 19 [(⟨_, c0⟩, 1), (⟨_, c1170⟩, 1)]

private theorem c1261 : Nat.Prime 14800025161 :=
  lucas _ 7 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 4), (⟨_, c2⟩, 1), (⟨_, c11⟩, 1), (⟨_, c616⟩, 1)]

private theorem c1262 : Nat.Prime 15200005319 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c256⟩, 1), (⟨_, c823⟩, 1)]

private theorem c1263 : Nat.Prime 15200005321 :=
  lucas _ 11 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 3), (⟨_, c2⟩, 1), (⟨_, c6⟩, 1), (⟨_, c7⟩, 1), (⟨_, c541⟩, 1)]

private theorem c1264 : Nat.Prime 15200024471 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c10⟩, 1), (⟨_, c940⟩, 1)]

private theorem c1265 : Nat.Prime 15200024473 :=
  lucas _ 5 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 2), (⟨_, c7⟩, 1), (⟨_, c14⟩, 1), (⟨_, c665⟩, 1)]

private theorem c1266 : Nat.Prime 15399988757 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c7⟩, 1), (⟨_, c399⟩, 1), (⟨_, c483⟩, 1)]

private theorem c1267 : Nat.Prime 15399988759 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 4), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c30⟩, 1), (⟨_, c400⟩, 1)]

private theorem c1268 : Nat.Prime 15399996149 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c54⟩, 1), (⟨_, c901⟩, 1)]

private theorem c1269 : Nat.Prime 15399996151 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 2), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c8⟩, 1), (⟨_, c9⟩, 1), (⟨_, c227⟩, 1)]

private theorem c1270 : Nat.Prime 15400016939 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c11⟩, 1), (⟨_, c987⟩, 1)]

private theorem c1271 : Nat.Prime 15400016941 :=
  lucas _ 10 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 2), (⟨_, c4⟩, 1), (⟨_, c10⟩, 1), (⟨_, c449⟩, 1)]

private theorem c1272 : Nat.Prime 15400030337 :=
  lucas _ 3 [(⟨_, c0⟩, 7), (⟨_, c12⟩, 1), (⟨_, c47⟩, 1), (⟨_, c436⟩, 1)]

private theorem c1273 : Nat.Prime 15400030339 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 3), (⟨_, c3⟩, 1), (⟨_, c4⟩, 2), (⟨_, c28⟩, 1), (⟨_, c273⟩, 1)]

private theorem c1274 : Nat.Prime 15600021527 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c1177⟩, 1)]

private theorem c1275 : Nat.Prime 15600021529 :=
  lucas _ 23 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c5⟩, 1), (⟨_, c116⟩, 1), (⟨_, c408⟩, 1)]

private theorem c1276 : Nat.Prime 15600033851 :=
  lucas _ 14 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 2), (⟨_, c6⟩, 1), (⟨_, c907⟩, 1)]

private theorem c1277 : Nat.Prime 15600033853 :=
  lucas _ 5 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c5⟩, 1), (⟨_, c966⟩, 1)]

private theorem c1278 : Nat.Prime 15800003159 :=
  lucas _ 13 [(⟨_, c0⟩, 1), (⟨_, c1178⟩, 1)]

private theorem c1279 : Nat.Prime 15800003161 :=
  lucas _ 11 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c14⟩, 1), (⟨_, c21⟩, 1), (⟨_, c524⟩, 1)]

private theorem c1280 : Nat.Prime 15960340079 :=
  lucas _ 13 [(⟨_, c0⟩, 1), (⟨_, c6⟩, 1), (⟨_, c1004⟩, 1)]

private theorem c1281 : Nat.Prime 16000024319 :=
  lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c199⟩, 1), (⟨_, c242⟩, 1), (⟨_, c243⟩, 1)]

private theorem c1282 : Nat.Prime 16000024321 :=
  lucas _ 11 [(⟨_, c0⟩, 8), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c653⟩, 1)]

private theorem c1283 : Nat.Prime 16000029119 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c9⟩, 1), (⟨_, c68⟩, 1), (⟨_, c745⟩, 1)]

private theorem c1284 : Nat.Prime 16000029121 :=
  lucas _ 7 [(⟨_, c0⟩, 6), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c8⟩, 1), (⟨_, c736⟩, 1)]

private theorem c1285 : Nat.Prime 16200018629 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c8⟩, 1), (⟨_, c9⟩, 1), (⟨_, c867⟩, 1)]

private theorem c1286 : Nat.Prime 16200018631 :=
  lucas _ 15 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 4), (⟨_, c2⟩, 1), (⟨_, c911⟩, 1)]

private theorem c1287 : Nat.Prime 16200020411 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c286⟩, 1), (⟨_, c572⟩, 1)]

private theorem c1288 : Nat.Prime 16200020413 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 4), (⟨_, c944⟩, 1)]

private theorem c1289 : Nat.Prime 16400015579 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1187⟩, 1)]

private theorem c1290 : Nat.Prime 16400015581 :=
  lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c5⟩, 1), (⟨_, c12⟩, 1), (⟨_, c716⟩, 1)]

private theorem c1291 : Nat.Prime 16400027879 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c5⟩, 1), (⟨_, c7⟩, 1), (⟨_, c925⟩, 1)]

private theorem c1292 : Nat.Prime 16400027881 :=
  lucas _ 14 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 4), (⟨_, c2⟩, 1), (⟨_, c12⟩, 1), (⟨_, c616⟩, 1)]

private theorem c1293 : Nat.Prime 16600033199 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c187⟩, 1), (⟨_, c747⟩, 1)]

private theorem c1294 : Nat.Prime 16600033201 :=
  lucas _ 13 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c2⟩, 2), (⟨_, c22⟩, 1), (⟨_, c634⟩, 1)]

private theorem c1295 : Nat.Prime 17200025627 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c48⟩, 1), (⟨_, c863⟩, 1)]

private theorem c1296 : Nat.Prime 17200025629 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c9⟩, 1), (⟨_, c13⟩, 1), (⟨_, c764⟩, 1)]

private theorem c1297 : Nat.Prime 17399991647 :=
  lucas _ 10 [(⟨_, c0⟩, 1), (⟨_, c7⟩, 1), (⟨_, c291⟩, 1), (⟨_, c619⟩, 1)]

private theorem c1298 : Nat.Prime 17399991649 :=
  lucas _ 11 [(⟨_, c0⟩, 5), (⟨_, c1⟩, 1), (⟨_, c5⟩, 1), (⟨_, c8⟩, 1), (⟨_, c9⟩, 1), (⟨_, c485⟩, 1)]

private theorem c1299 : Nat.Prime 17999996759 :=
  lucas _ 19 [(⟨_, c0⟩, 1), (⟨_, c123⟩, 1), (⟨_, c893⟩, 1)]

private theorem c1300 : Nat.Prime 17999996761 :=
  lucas _ 7 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c941⟩, 1)]

private theorem c1301 : Nat.Prime 18000035099 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c6⟩, 1), (⟨_, c29⟩, 1), (⟨_, c108⟩, 1), (⟨_, c371⟩, 1)]

private theorem c1302 : Nat.Prime 18000035101 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c2⟩, 2), (⟨_, c68⟩, 1), (⟨_, c564⟩, 1)]

private theorem c1303 : Nat.Prime 18599982887 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c223⟩, 1), (⟨_, c856⟩, 1)]

private theorem c1304 : Nat.Prime 18599982889 :=
  lucas _ 13 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c10⟩, 1), (⟨_, c72⟩, 1), (⟨_, c571⟩, 1)]

private theorem c1305 : Nat.Prime 18620080027 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c171⟩, 1), (⟨_, c816⟩, 1)]

private theorem c1306 : Nat.Prime 18674856089 :=
  lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c3⟩, 2), (⟨_, c79⟩, 1), (⟨_, c609⟩, 1)]

private theorem c1307 : Nat.Prime 18999985559 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c18⟩, 1), (⟨_, c976⟩, 1)]

private theorem c1308 : Nat.Prime 18999985561 :=
  lucas _ 11 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c7⟩, 1), (⟨_, c10⟩, 1), (⟨_, c672⟩, 1)]

private theorem c1309 : Nat.Prime 19000032869 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1123⟩, 1)]

private theorem c1310 : Nat.Prime 19000032871 :=
  lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c5⟩, 2), (⟨_, c7⟩, 2), (⟨_, c192⟩, 1)]

private theorem c1311 : Nat.Prime 19200008831 :=
  lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c9⟩, 1), (⟨_, c28⟩, 1), (⟨_, c39⟩, 1), (⟨_, c287⟩, 1)]

private theorem c1312 : Nat.Prime 19200008833 :=
  lucas _ 13 [(⟨_, c0⟩, 7), (⟨_, c1⟩, 1), (⟨_, c18⟩, 1), (⟨_, c112⟩, 1), (⟨_, c163⟩, 1)]

private theorem c1313 : Nat.Prime 19599992747 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c21⟩, 1), (⟨_, c973⟩, 1)]

private theorem c1314 : Nat.Prime 19599992749 :=
  lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c3⟩, 3), (⟨_, c784⟩, 1)]

private theorem c1315 : Nat.Prime 20200031309 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c16⟩, 1), (⟨_, c32⟩, 1), (⟨_, c729⟩, 1)]

private theorem c1316 : Nat.Prime 20200031311 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c13⟩, 1), (⟨_, c25⟩, 1), (⟨_, c44⟩, 1), (⟨_, c129⟩, 1)]

private theorem c1317 : Nat.Prime 20399995307 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c9⟩, 1), (⟨_, c184⟩, 1), (⟨_, c668⟩, 1)]

private theorem c1318 : Nat.Prime 20399995309 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c6⟩, 1), (⟨_, c22⟩, 1), (⟨_, c454⟩, 1)]

private theorem c1319 : Nat.Prime 20400008567 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c15⟩, 2), (⟨_, c717⟩, 1)]

private theorem c1320 : Nat.Prime 20400008569 :=
  lucas _ 14 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c6⟩, 1), (⟨_, c942⟩, 1)]

private theorem c1321 : Nat.Prime 20800021631 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c284⟩, 1), (⟨_, c727⟩, 1)]

private theorem c1322 : Nat.Prime 20800021633 :=
  lucas _ 11 [(⟨_, c0⟩, 7), (⟨_, c1⟩, 1), (⟨_, c5⟩, 1), (⟨_, c848⟩, 1)]

private theorem c1323 : Nat.Prime 20800040351 :=
  lucas _ 17 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 2), (⟨_, c14⟩, 1), (⟨_, c21⟩, 1), (⟨_, c41⟩, 1), (⟨_, c107⟩, 1)]

private theorem c1324 : Nat.Prime 20800040353 :=
  lucas _ 5 [(⟨_, c0⟩, 5), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c5⟩, 1), (⟨_, c813⟩, 1)]

private theorem c1325 : Nat.Prime 20999985509 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c13⟩, 1), (⟨_, c972⟩, 1)]

private theorem c1326 : Nat.Prime 20999985511 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c963⟩, 1)]

private theorem c1327 : Nat.Prime 21000023519 :=
  lucas _ 13 [(⟨_, c0⟩, 1), (⟨_, c9⟩, 1), (⟨_, c16⟩, 1), (⟨_, c241⟩, 1), (⟨_, c256⟩, 1)]

private theorem c1328 : Nat.Prime 21000023521 :=
  lucas _ 58 [(⟨_, c0⟩, 5), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c13⟩, 1), (⟨_, c628⟩, 1)]

private theorem c1329 : Nat.Prime 21000029819 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1226⟩, 1)]

private theorem c1330 : Nat.Prime 21000029821 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c852⟩, 1)]

private theorem c1331 : Nat.Prime 21599992439 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c8⟩, 1), (⟨_, c1005⟩, 1)]

private theorem c1332 : Nat.Prime 21599992441 :=
  lucas _ 7 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 3), (⟨_, c2⟩, 1), (⟨_, c5⟩, 1), (⟨_, c781⟩, 1)]

private theorem c1333 : Nat.Prime 21799978199 :=
  lucas _ 23 [(⟨_, c0⟩, 1), (⟨_, c27⟩, 1), (⟨_, c968⟩, 1)]

private theorem c1334 : Nat.Prime 21799978201 :=
  lucas _ 38 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 3), (⟨_, c2⟩, 2), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c5⟩, 1), (⟨_, c11⟩, 1), (⟨_, c28⟩, 1)]

private theorem c1335 : Nat.Prime 21999979319 :=
  lucas _ 13 [(⟨_, c0⟩, 1), (⟨_, c13⟩, 1), (⟨_, c991⟩, 1)]

private theorem c1336 : Nat.Prime 21999979321 :=
  lucas _ 13 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c4⟩, 1), (⟨_, c8⟩, 1), (⟨_, c53⟩, 1), (⟨_, c265⟩, 1)]

private theorem c1337 : Nat.Prime 22200002219 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c298⟩, 1), (⟨_, c826⟩, 1)]

private theorem c1338 : Nat.Prime 22200002221 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c4⟩, 1), (⟨_, c11⟩, 1), (⟨_, c756⟩, 1)]

private theorem c1339 : Nat.Prime 22399987007 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c10⟩, 1), (⟨_, c26⟩, 1), (⟨_, c833⟩, 1)]

private theorem c1340 : Nat.Prime 22399987009 :=
  lucas _ 19 [(⟨_, c0⟩, 6), (⟨_, c1⟩, 1), (⟨_, c3⟩, 2), (⟨_, c812⟩, 1)]

private theorem c1341 : Nat.Prime 22400024639 :=
  lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c166⟩, 1), (⟨_, c881⟩, 1)]

private theorem c1342 : Nat.Prime 22400024641 :=
  lucas _ 17 [(⟨_, c0⟩, 6), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 2), (⟨_, c10⟩, 1), (⟨_, c449⟩, 1)]

private theorem c1343 : Nat.Prime 22566698779 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c5⟩, 2), (⟨_, c914⟩, 1)]

private theorem c1344 : Nat.Prime 23400042119 :=
  lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c13⟩, 1), (⟨_, c19⟩, 1), (⟨_, c842⟩, 1)]

private theorem c1345 : Nat.Prime 23400042121 :=
  lucas _ 43 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c3⟩, 2), (⟨_, c5⟩, 1), (⟨_, c18⟩, 1), (⟨_, c197⟩, 1)]

private theorem c1346 : Nat.Prime 23500006109 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c8⟩, 2), (⟨_, c134⟩, 1), (⟨_, c434⟩, 1)]

private theorem c1347 : Nat.Prime 23799996191 :=
  lucas _ 19 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c238⟩, 1), (⟨_, c762⟩, 1)]

private theorem c1348 : Nat.Prime 23799996193 :=
  lucas _ 11 [(⟨_, c0⟩, 5), (⟨_, c1⟩, 1), (⟨_, c3⟩, 3), (⟨_, c6⟩, 2), (⟨_, c12⟩, 1), (⟨_, c17⟩, 1)]

private theorem c1349 : Nat.Prime 24000033359 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c1050⟩, 1)]

private theorem c1350 : Nat.Prime 24000033361 :=
  lucas _ 7 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c339⟩, 1), (⟨_, c467⟩, 1)]

private theorem c1351 : Nat.Prime 24600020171 :=
  lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c4⟩, 1), (⟨_, c6⟩, 1), (⟨_, c11⟩, 1), (⟨_, c38⟩, 1), (⟨_, c233⟩, 1)]

private theorem c1352 : Nat.Prime 24600020173 :=
  lucas _ 5 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c3⟩, 2), (⟨_, c5⟩, 1), (⟨_, c12⟩, 1), (⟨_, c15⟩, 1), (⟨_, c191⟩, 1)]

private theorem c1353 : Nat.Prime 25200021419 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c4⟩, 1), (⟨_, c5⟩, 1), (⟨_, c959⟩, 1)]

private theorem c1354 : Nat.Prime 25200021421 :=
  lucas _ 10 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c11⟩, 1), (⟨_, c719⟩, 1)]

private theorem c1355 : Nat.Prime 25599994367 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c465⟩, 1), (⟨_, c734⟩, 1)]

private theorem c1356 : Nat.Prime 25599994369 :=
  lucas _ 19 [(⟨_, c0⟩, 9), (⟨_, c1⟩, 1), (⟨_, c5⟩, 1), (⟨_, c770⟩, 1)]

private theorem c1357 : Nat.Prime 25600002047 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c294⟩, 1), (⟨_, c831⟩, 1)]

private theorem c1358 : Nat.Prime 25600002049 :=
  lucas _ 11 [(⟨_, c0⟩, 11), (⟨_, c1⟩, 4), (⟨_, c631⟩, 1)]

private theorem c1359 : Nat.Prime 25999979459 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1244⟩, 1)]

private theorem c1360 : Nat.Prime 25999979461 :=
  lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c5⟩, 1), (⟨_, c92⟩, 1), (⟨_, c398⟩, 1)]

private theorem c1361 : Nat.Prime 26199973799 :=
  lucas _ 17 [(⟨_, c0⟩, 1), (⟨_, c36⟩, 1), (⟨_, c958⟩, 1)]

private theorem c1362 : Nat.Prime 26199973801 :=
  lucas _ 31 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 3), (⟨_, c2⟩, 2), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c5⟩, 1), (⟨_, c11⟩, 1), (⟨_, c31⟩, 1)]

private theorem c1363 : Nat.Prime 26599972601 :=
  lucas _ 6 [(⟨_, c0⟩, 3), (⟨_, c2⟩, 2), (⟨_, c974⟩, 1)]

private theorem c1364 : Nat.Prime 26599972603 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c7⟩, 1), (⟨_, c13⟩, 1), (⟨_, c743⟩, 1)]

private theorem c1365 : Nat.Prime 26600017289 :=
  lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c5⟩, 2), (⟨_, c22⟩, 1), (⟨_, c666⟩, 1)]

private theorem c1366 : Nat.Prime 26600017291 :=
  lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c7⟩, 1), (⟨_, c66⟩, 1), (⟨_, c218⟩, 1)]

private theorem c1367 : Nat.Prime 26799985259 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1253⟩, 1)]

private theorem c1368 : Nat.Prime 26999999459 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c50⟩, 1), (⟨_, c946⟩, 1)]

private theorem c1369 : Nat.Prime 26999999461 :=
  lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 3), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c8⟩, 1), (⟨_, c684⟩, 1)]

private theorem c1370 : Nat.Prime 27161760007 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c9⟩, 1), (⟨_, c945⟩, 1)]

private theorem c1371 : Nat.Prime 27599991719 :=
  lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c5⟩, 1), (⟨_, c351⟩, 1), (⟨_, c642⟩, 1)]

private theorem c1372 : Nat.Prime 27599991721 :=
  lucas _ 47 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c8⟩, 1), (⟨_, c774⟩, 1)]

private theorem c1373 : Nat.Prime 28199976593 :=
  lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c1052⟩, 1)]

private theorem c1374 : Nat.Prime 28954496539 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c4⟩, 1), (⟨_, c129⟩, 1), (⟨_, c645⟩, 1)]

private theorem c1375 : Nat.Prime 29218514869 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c7⟩, 1), (⟨_, c275⟩, 1), (⟨_, c439⟩, 1)]

private theorem c1376 : Nat.Prime 29399971187 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c21⟩, 1), (⟨_, c99⟩, 1), (⟨_, c686⟩, 1)]

private theorem c1377 : Nat.Prime 29399971189 :=
  lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c3⟩, 2), (⟨_, c12⟩, 1), (⟨_, c134⟩, 1), (⟨_, c182⟩, 1)]

private theorem c1378 : Nat.Prime 30200039561 :=
  lucas _ 7 [(⟨_, c0⟩, 3), (⟨_, c2⟩, 1), (⟨_, c69⟩, 1), (⟨_, c807⟩, 1)]

private theorem c1379 : Nat.Prime 30200039563 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c3⟩, 2), (⟨_, c4⟩, 1), (⟨_, c35⟩, 1), (⟨_, c569⟩, 1)]

private theorem c1380 : Nat.Prime 30599958689 :=
  lucas _ 3 [(⟨_, c0⟩, 5), (⟨_, c5⟩, 1), (⟨_, c25⟩, 1), (⟨_, c738⟩, 1)]

private theorem c1381 : Nat.Prime 30599958691 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c6⟩, 2), (⟨_, c636⟩, 1)]

private theorem c1382 : Nat.Prime 30999986669 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c3⟩, 1), (⟨_, c1032⟩, 1)]

private theorem c1383 : Nat.Prime 30999986671 :=
  lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c10⟩, 1), (⟨_, c926⟩, 1)]

private theorem c1384 : Nat.Prime 31199954447 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c6⟩, 1), (⟨_, c14⟩, 1), (⟨_, c908⟩, 1)]

private theorem c1385 : Nat.Prime 31199954449 :=
  lucas _ 7 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c5⟩, 1), (⟨_, c13⟩, 1), (⟨_, c765⟩, 1)]

private theorem c1386 : Nat.Prime 32200003541 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 1), (⟨_, c12⟩, 1), (⟨_, c934⟩, 1)]

private theorem c1387 : Nat.Prime 32200003543 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c8⟩, 1), (⟨_, c11⟩, 1), (⟨_, c37⟩, 1), (⟨_, c341⟩, 1)]

private theorem c1388 : Nat.Prime 32600007497 :=
  lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c3⟩, 1), (⟨_, c205⟩, 1), (⟨_, c696⟩, 1)]

private theorem c1389 : Nat.Prime 32600007499 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c37⟩, 1), (⟨_, c244⟩, 1), (⟨_, c445⟩, 1)]

private theorem c1390 : Nat.Prime 32999987129 :=
  lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c11⟩, 1), (⟨_, c87⟩, 1), (⟨_, c667⟩, 1)]

private theorem c1391 : Nat.Prime 32999987131 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c4⟩, 1), (⟨_, c40⟩, 2), (⟨_, c275⟩, 1)]

private theorem c1392 : Nat.Prime 33599975807 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c55⟩, 1), (⟨_, c948⟩, 1)]

private theorem c1393 : Nat.Prime 33599975809 :=
  lucas _ 23 [(⟨_, c0⟩, 7), (⟨_, c1⟩, 1), (⟨_, c3⟩, 2), (⟨_, c794⟩, 1)]

private theorem c1394 : Nat.Prime 34199969561 :=
  lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c2⟩, 1), (⟨_, c25⟩, 1), (⟨_, c877⟩, 1)]

private theorem c1395 : Nat.Prime 34199969563 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c4⟩, 1), (⟨_, c7⟩, 1), (⟨_, c879⟩, 1)]

private theorem c1396 : Nat.Prime 34800006611 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c1101⟩, 1)]

private theorem c1397 : Nat.Prime 34800006613 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c9⟩, 1), (⟨_, c898⟩, 1)]

private theorem c1398 : Nat.Prime 34800015659 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c575⟩, 1), (⟨_, c669⟩, 1)]

private theorem c1399 : Nat.Prime 34800015661 :=
  lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c9⟩, 1), (⟨_, c17⟩, 1), (⟨_, c687⟩, 1)]

private theorem c1400 : Nat.Prime 34812484673 :=
  lucas _ 5 [(⟨_, c0⟩, 6), (⟨_, c3⟩, 1), (⟨_, c6⟩, 1), (⟨_, c12⟩, 1), (⟨_, c608⟩, 1)]

private theorem c1401 : Nat.Prime 34999961849 :=
  lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c80⟩, 1), (⟨_, c882⟩, 1)]

private theorem c1402 : Nat.Prime 34999961851 :=
  lucas _ 10 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c2⟩, 2), (⟨_, c3⟩, 1), (⟨_, c887⟩, 1)]

private theorem c1403 : Nat.Prime 35000039549 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1196⟩, 1)]

private theorem c1404 : Nat.Prime 35000039551 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 2), (⟨_, c3⟩, 1), (⟨_, c8⟩, 1), (⟨_, c18⟩, 1), (⟨_, c24⟩, 1), (⟨_, c47⟩, 1)]

private theorem c1405 : Nat.Prime 35999976599 :=
  lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c36⟩, 1), (⟨_, c970⟩, 1)]

private theorem c1406 : Nat.Prime 35999976601 :=
  lucas _ 29 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 2), (⟨_, c2⟩, 2), (⟨_, c3⟩, 3), (⟨_, c566⟩, 1)]

private theorem c1407 : Nat.Prime 37800005669 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c258⟩, 1), (⟨_, c830⟩, 1)]

private theorem c1408 : Nat.Prime 37800005671 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 3), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c910⟩, 1)]

private theorem c1409 : Nat.Prime 37999951739 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c46⟩, 1), (⟨_, c895⟩, 1)]

private theorem c1410 : Nat.Prime 37999951741 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 3), (⟨_, c2⟩, 1), (⟨_, c7⟩, 1), (⟨_, c63⟩, 1), (⟨_, c425⟩, 1)]

private theorem c1411 : Nat.Prime 38599985717 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c76⟩, 1), (⟨_, c915⟩, 1)]

private theorem c1412 : Nat.Prime 38599985719 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c3⟩, 1), (⟨_, c43⟩, 1), (⟨_, c784⟩, 1)]

private theorem c1413 : Nat.Prime 38999966459 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c6⟩, 1), (⟨_, c157⟩, 1), (⟨_, c761⟩, 1)]

private theorem c1414 : Nat.Prime 38999966461 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c5⟩, 1), (⟨_, c873⟩, 1)]

private theorem c1415 : Nat.Prime 39000037829 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1211⟩, 1)]

private theorem c1416 : Nat.Prime 39000037831 :=
  lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c5⟩, 1), (⟨_, c7⟩, 1), (⟨_, c148⟩, 1), (⟨_, c332⟩, 1)]

private theorem c1417 : Nat.Prime 42000018059 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c13⟩, 1), (⟨_, c99⟩, 1), (⟨_, c750⟩, 1)]

private theorem c1418 : Nat.Prime 42000018061 :=
  lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c5⟩, 1), (⟨_, c98⟩, 1), (⟨_, c171⟩, 1)]

private theorem c1419 : Nat.Prime 42205822003 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c1071⟩, 1)]

private theorem c1420 : Nat.Prime 42799989299 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c4⟩, 1), (⟨_, c12⟩, 1), (⟨_, c938⟩, 1)]

private theorem c1421 : Nat.Prime 42799989301 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 2), (⟨_, c8⟩, 1), (⟨_, c9⟩, 1), (⟨_, c27⟩, 1), (⟨_, c227⟩, 1)]

private theorem c1422 : Nat.Prime 43999913759 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c58⟩, 1), (⟨_, c955⟩, 1)]

private theorem c1423 : Nat.Prime 43999913761 :=
  lucas _ 35 [(⟨_, c0⟩, 5), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c4⟩, 1), (⟨_, c210⟩, 1), (⟨_, c322⟩, 1)]

private theorem c1424 : Nat.Prime 45599957591 :=
  lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c4⟩, 1), (⟨_, c13⟩, 1), (⟨_, c253⟩, 1), (⟨_, c299⟩, 1)]

private theorem c1425 : Nat.Prime 45599957593 :=
  lucas _ 5 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c7⟩, 2), (⟨_, c742⟩, 1)]

private theorem c1426 : Nat.Prime 46599960389 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c34⟩, 1), (⟨_, c295⟩, 1), (⟨_, c487⟩, 1)]

private theorem c1427 : Nat.Prime 46599960391 :=
  lucas _ 12 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c29⟩, 1), (⟨_, c50⟩, 1), (⟨_, c567⟩, 1)]

private theorem c1428 : Nat.Prime 46799934479 :=
  lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c4⟩, 2), (⟨_, c11⟩, 1), (⟨_, c860⟩, 1)]

private theorem c1429 : Nat.Prime 46799934481 :=
  lucas _ 17 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c5⟩, 1), (⟨_, c8⟩, 1), (⟨_, c34⟩, 1), (⟨_, c190⟩, 1)]

private theorem c1430 : Nat.Prime 47000012219 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1346⟩, 1)]

private theorem c1431 : Nat.Prime 47000012221 :=
  lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c13⟩, 1), (⟨_, c14⟩, 1), (⟨_, c469⟩, 1)]

private theorem c1432 : Nat.Prime 47399943119 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c4⟩, 1), (⟨_, c1066⟩, 1)]

private theorem c1433 : Nat.Prime 47399943121 :=
  lucas _ 7 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c21⟩, 1), (⟨_, c814⟩, 1)]

private theorem c1434 : Nat.Prime 49564094009 :=
  lucas _ 7 [(⟨_, c0⟩, 3), (⟨_, c4⟩, 1), (⟨_, c5⟩, 1), (⟨_, c936⟩, 1)]

private theorem c1435 : Nat.Prime 49799922311 :=
  lucas _ 23 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c35⟩, 1), (⟨_, c924⟩, 1)]

private theorem c1436 : Nat.Prime 49799922313 :=
  lucas _ 5 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c22⟩, 1), (⟨_, c836⟩, 1)]

private theorem c1437 : Nat.Prime 50399938007 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c4⟩, 1), (⟨_, c27⟩, 1), (⟨_, c912⟩, 1)]

private theorem c1438 : Nat.Prime 50399938009 :=
  lucas _ 17 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 2), (⟨_, c3⟩, 1), (⟨_, c176⟩, 1), (⟨_, c581⟩, 1)]

private theorem c1439 : Nat.Prime 53599970519 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c1367⟩, 1)]

private theorem c1440 : Nat.Prime 53599970521 :=
  lucas _ 14 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c7⟩, 1), (⟨_, c18⟩, 1), (⟨_, c611⟩, 1)]

private theorem c1441 : Nat.Prime 55199937071 :=
  lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c1143⟩, 1)]

private theorem c1442 : Nat.Prime 55199937073 :=
  lucas _ 10 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c3⟩, 2), (⟨_, c8⟩, 1), (⟨_, c759⟩, 1)]

private theorem c1443 : Nat.Prime 56399953187 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1373⟩, 1)]

private theorem c1444 : Nat.Prime 56399953189 :=
  lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c9⟩, 1), (⟨_, c14⟩, 1), (⟨_, c829⟩, 1)]

private theorem c1445 : Nat.Prime 57834183403 :=
  lucas _ 14 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c237⟩, 1), (⟨_, c777⟩, 1)]

private theorem c1446 : Nat.Prime 60999990239 :=
  lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c4⟩, 1), (⟨_, c7⟩, 1), (⟨_, c978⟩, 1)]

private theorem c1447 : Nat.Prime 60999990241 :=
  lucas _ 13 [(⟨_, c0⟩, 5), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 2), (⟨_, c6⟩, 1), (⟨_, c12⟩, 1), (⟨_, c17⟩, 2)]

private theorem c1448 : Nat.Prime 61599956879 :=
  lucas _ 13 [(⟨_, c0⟩, 1), (⟨_, c45⟩, 1), (⟨_, c135⟩, 1), (⟨_, c641⟩, 1)]

private theorem c1449 : Nat.Prime 61599956881 :=
  lucas _ 17 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c827⟩, 1)]

private theorem c1450 : Nat.Prime 69624969347 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1400⟩, 1)]

private theorem c1451 : Nat.Prime 73199773811 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c456⟩, 1), (⟨_, c707⟩, 1)]

private theorem c1452 : Nat.Prime 73199773813 :=
  lucas _ 5 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c4⟩, 1), (⟨_, c14⟩, 1), (⟨_, c17⟩, 1), (⟨_, c650⟩, 1)]

private theorem c1453 : Nat.Prime 75434312477 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c386⟩, 1), (⟨_, c811⟩, 1)]

private theorem c1454 : Nat.Prime 77199718991 :=
  lucas _ 13 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c1176⟩, 1)]

private theorem c1455 : Nat.Prime 77199718993 :=
  lucas _ 5 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c4⟩, 1), (⟨_, c31⟩, 1), (⟨_, c43⟩, 1), (⟨_, c348⟩, 1)]

private theorem c1456 : Nat.Prime 80599883129 :=
  lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c7⟩, 1), (⟨_, c12⟩, 1), (⟨_, c133⟩, 1), (⟨_, c453⟩, 1)]

private theorem c1457 : Nat.Prime 80599883131 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c5⟩, 1), (⟨_, c10⟩, 1), (⟨_, c809⟩, 1)]

private theorem c1458 : Nat.Prime 81318317081 :=
  lucas _ 12 [(⟨_, c0⟩, 3), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c5⟩, 1), (⟨_, c22⟩, 1), (⟨_, c498⟩, 1)]

private theorem c1459 : Nat.Prime 86999779019 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c252⟩, 1), (⟨_, c904⟩, 1)]

private theorem c1460 : Nat.Prime 86999779021 :=
  lucas _ 14 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c6⟩, 1), (⟨_, c9⟩, 1), (⟨_, c530⟩, 1)]

private theorem c1461 : Nat.Prime 101999517539 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c16⟩, 1), (⟨_, c486⟩, 1), (⟨_, c537⟩, 1)]

private theorem c1462 : Nat.Prime 101999517541 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c6⟩, 1), (⟨_, c7⟩, 2), (⟨_, c676⟩, 1)]

private theorem c1463 : Nat.Prime 102199729169 :=
  lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c9⟩, 1), (⟨_, c990⟩, 1)]

private theorem c1464 : Nat.Prime 102199729171 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c20⟩, 1), (⟨_, c728⟩, 1)]

private theorem c1465 : Nat.Prime 104799681407 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c517⟩, 1), (⟨_, c661⟩, 1)]

private theorem c1466 : Nat.Prime 104799681409 :=
  lucas _ 7 [(⟨_, c0⟩, 7), (⟨_, c1⟩, 1), (⟨_, c25⟩, 1), (⟨_, c31⟩, 1), (⟨_, c481⟩, 1)]

private theorem c1467 : Nat.Prime 121579723313 :=
  lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c18⟩, 1), (⟨_, c30⟩, 1), (⟨_, c754⟩, 1)]

private theorem c1468 : Nat.Prime 137357391761 :=
  lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c2⟩, 1), (⟨_, c130⟩, 1), (⟨_, c805⟩, 1)]

private theorem c1469 : Nat.Prime 201005793493 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c1073⟩, 1)]

private theorem c1470 : Nat.Prime 215107286309 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c205⟩, 1), (⟨_, c931⟩, 1)]

private theorem c1471 : Nat.Prime 288448416527 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c17⟩, 1), (⟨_, c1072⟩, 1)]

private theorem c1472 : Nat.Prime 298162178749 :=
  lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c3⟩, 1), (⟨_, c457⟩, 1), (⟨_, c579⟩, 1)]

private theorem c1473 : Nat.Prime 406200578023 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c1343⟩, 1)]

private theorem c1474 : Nat.Prime 467341418989 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 5), (⟨_, c31⟩, 1), (⟨_, c841⟩, 1)]

private theorem c1475 : Nat.Prime 497496703387 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c33⟩, 1), (⟨_, c1011⟩, 1)]

private theorem c1476 : Nat.Prime 537111296801 :=
  lucas _ 12 [(⟨_, c0⟩, 5), (⟨_, c2⟩, 2), (⟨_, c5⟩, 1), (⟨_, c9⟩, 1), (⟨_, c793⟩, 1)]

private theorem c1477 : Nat.Prime 610532391551 :=
  lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 2), (⟨_, c1237⟩, 1)]

private theorem c1478 : Nat.Prime 1033116867199 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 3), (⟨_, c5⟩, 1), (⟨_, c168⟩, 1), (⟨_, c769⟩, 1)]

private theorem c1479 : Nat.Prime 1074222593603 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1476⟩, 1)]

private theorem c1480 : Nat.Prime 1122568290119 :=
  lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c4⟩, 1), (⟨_, c261⟩, 1), (⟨_, c905⟩, 1)]

private theorem c1481 : Nat.Prime 1383738194693 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c3⟩, 1), (⟨_, c8⟩, 1), (⟨_, c18⟩, 1), (⟨_, c280⟩, 1), (⟨_, c400⟩, 1)]

private theorem c1482 : Nat.Prime 1592153765633 :=
  lucas _ 3 [(⟨_, c0⟩, 8), (⟨_, c1156⟩, 1)]

private theorem c1483 : Nat.Prime 1710855788497 :=
  lucas _ 5 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c67⟩, 1), (⟨_, c274⟩, 1), (⟨_, c521⟩, 1)]

private theorem c1484 : Nat.Prime 2180859392669 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c4⟩, 1), (⟨_, c505⟩, 1), (⟨_, c797⟩, 1)]

private theorem c1485 : Nat.Prime 2216558957447 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c333⟩, 1), (⟨_, c988⟩, 1)]

private theorem c1486 : Nat.Prime 2460451583267 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c12⟩, 1), (⟨_, c13⟩, 1), (⟨_, c289⟩, 1), (⟨_, c648⟩, 1)]

private theorem c1487 : Nat.Prime 4132467468797 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1478⟩, 1)]

private theorem c1488 : Nat.Prime 6565305058903 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 3), (⟨_, c1467⟩, 1)]

private theorem c1489 : Nat.Prime 18642831870079 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c5⟩, 1), (⟨_, c9⟩, 1), (⟨_, c1081⟩, 1)]

private theorem c1490 : Nat.Prime 18692784832009 :=
  lucas _ 13 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c7⟩, 1), (⟨_, c511⟩, 1), (⟨_, c652⟩, 1)]

private theorem c1491 : Nat.Prime 24794804812783 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c1487⟩, 1)]

private theorem c1492 : Nat.Prime 32969437256923 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c7⟩, 1), (⟨_, c40⟩, 1), (⟨_, c84⟩, 1), (⟨_, c834⟩, 1)]

private theorem c1493 : Nat.Prime 57417371594567 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c821⟩, 1), (⟨_, c884⟩, 1)]

private theorem c1494 : Nat.Prime 66265481460193 :=
  lucas _ 17 [(⟨_, c0⟩, 5), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c40⟩, 1), (⟨_, c44⟩, 1), (⟨_, c822⟩, 1)]

private theorem c1495 : Nat.Prime 171139255273061 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 1), (⟨_, c64⟩, 1), (⟨_, c367⟩, 1), (⟨_, c844⟩, 1)]

private theorem c1496 : Nat.Prime 185420918088863 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c18⟩, 1), (⟨_, c1481⟩, 1)]

private theorem c1497 : Nat.Prime 226478662206149 :=
  lucas _ 3 [(⟨_, c0⟩, 2), (⟨_, c4⟩, 1), (⟨_, c23⟩, 1), (⟨_, c1445⟩, 1)]

private theorem c1498 : Nat.Prime 255526514152691 :=
  lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c4⟩, 1), (⟨_, c26⟩, 1), (⟨_, c612⟩, 1), (⟨_, c647⟩, 1)]

private theorem c1499 : Nat.Prime 275039981830883 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c17⟩, 1), (⟨_, c22⟩, 1), (⟨_, c1370⟩, 1)]

private theorem c1500 : Nat.Prime 324920053892153 :=
  lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c7⟩, 1), (⟨_, c354⟩, 1), (⟨_, c470⟩, 1), (⟨_, c473⟩, 1)]

private theorem c1501 : Nat.Prime 426747573032303 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c9⟩, 1), (⟨_, c85⟩, 1), (⟨_, c1280⟩, 1)]

private theorem c1502 : Nat.Prime 439106931969613 :=
  lucas _ 5 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c649⟩, 1), (⟨_, c981⟩, 1)]

private theorem c1503 : Nat.Prime 552476876036179 :=
  lucas _ 10 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c6⟩, 1), (⟨_, c607⟩, 1), (⟨_, c939⟩, 1)]

private theorem c1504 : Nat.Prime 5327421991968277 :=
  lucas _ 5 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c6⟩, 1), (⟨_, c38⟩, 1), (⟨_, c80⟩, 1), (⟨_, c81⟩, 1), (⟨_, c675⟩, 1)]

private theorem c1505 : Nat.Prime 78573881604302753 :=
  lucas _ 3 [(⟨_, c0⟩, 5), (⟨_, c159⟩, 1), (⟨_, c360⟩, 1), (⟨_, c995⟩, 1)]

private theorem c1506 : Nat.Prime 107540388404140357 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c3⟩, 1), (⟨_, c1501⟩, 1)]

private theorem c1507 : Nat.Prime 178284107220618809 :=
  lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c9⟩, 1), (⟨_, c69⟩, 1), (⟨_, c428⟩, 1), (⟨_, c980⟩, 1)]

private theorem c1508 : Nat.Prime 219990374750031433 :=
  lucas _ 5 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c463⟩, 1), (⟨_, c689⟩, 1), (⟨_, c783⟩, 1)]

private theorem c1509 : Nat.Prime 616760839406458031 :=
  lucas _ 23 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c193⟩, 1), (⟨_, c239⟩, 1), (⟨_, c1306⟩, 1)]

private theorem c1510 : Nat.Prime 1991556429958924291 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c9⟩, 1), (⟨_, c10⟩, 1), (⟨_, c41⟩, 1), (⟨_, c73⟩, 1), (⟨_, c853⟩, 1)]

private theorem c1511 : Nat.Prime 2017315830151425313 :=
  lucas _ 7 [(⟨_, c0⟩, 5), (⟨_, c1⟩, 4), (⟨_, c17⟩, 1), (⟨_, c23⟩, 1), (⟨_, c55⟩, 1), (⟨_, c1009⟩, 1)]

private theorem c1512 : Nat.Prime 10100464795291468159 :=
  lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c4⟩, 1), (⟨_, c36⟩, 1), (⟨_, c1500⟩, 1)]

private theorem c1513 : Nat.Prime 58616115676809853739 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c71⟩, 1), (⟨_, c1505⟩, 1)]

private theorem c1514 : Nat.Prime 65169475372909056343 :=
  lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c25⟩, 1), (⟨_, c1506⟩, 1)]

private theorem c1515 : Nat.Prime 108132021121860536329 :=
  lucas _ 34 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 4), (⟨_, c4⟩, 1), (⟨_, c8⟩, 1), (⟨_, c51⟩, 1), (⟨_, c94⟩, 1), (⟨_, c540⟩, 1), (⟨_, c618⟩, 1)]

private theorem c1516 : Nat.Prime 596200513270522847303 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c120⟩, 1), (⟨_, c604⟩, 1), (⟨_, c1434⟩, 1)]

private theorem c1517 : Nat.Prime 1238958224122558577173 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c1078⟩, 1), (⟨_, c1419⟩, 1)]

private theorem c1518 : Nat.Prime 1339769369694575895157 :=
  lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c8⟩, 1), (⟨_, c508⟩, 1), (⟨_, c1493⟩, 1)]

private theorem c1519 : Nat.Prime 2996319663800894273971 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c61⟩, 1), (⟨_, c106⟩, 1), (⟨_, c1503⟩, 1)]

private theorem c1520 : Nat.Prime 4864300651766951949649 :=
  lucas _ 11 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c288⟩, 1), (⟨_, c954⟩, 1), (⟨_, c997⟩, 1)]

private theorem c1521 : Nat.Prime 9210903627000922690453 :=
  lucas _ 5 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c3⟩, 2), (⟨_, c30⟩, 1), (⟨_, c552⟩, 1), (⟨_, c1486⟩, 1)]

private theorem c1522 : Nat.Prime 97222669106383127627149 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c13⟩, 1), (⟨_, c17⟩, 1), (⟨_, c979⟩, 1), (⟨_, c1305⟩, 1)]

private theorem c1523 : Nat.Prime 2036258905585782305635787 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c715⟩, 1), (⟨_, c1510⟩, 1)]

private theorem c1524 : Nat.Prime 7109093048019031036183189 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c3⟩, 2), (⟨_, c226⟩, 1), (⟨_, c442⟩, 1), (⟨_, c1502⟩, 1)]

private theorem c1525 : Nat.Prime 48726800158192165871351629 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c7⟩, 1), (⟨_, c146⟩, 1), (⟨_, c962⟩, 1), (⟨_, c1485⟩, 1)]

private theorem c1526 : Nat.Prime 60679544701277291543299703 :=
  lucas _ 10 [(⟨_, c0⟩, 1), (⟨_, c5⟩, 1), (⟨_, c76⟩, 1), (⟨_, c1374⟩, 1), (⟨_, c1469⟩, 1)]

private theorem c1527 : Nat.Prime 803740830477953582978584259 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1453⟩, 1), (⟨_, c1504⟩, 1)]

private theorem c1528 : Nat.Prime 2970665001477348171190628177 :=
  lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c58⟩, 1), (⟨_, c95⟩, 1), (⟨_, c1517⟩, 1)]

private theorem c1529 : Nat.Prime 4823994395720518026603879083 :=
  lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c500⟩, 1), (⟨_, c1522⟩, 1)]

private theorem c1530 : Nat.Prime 11781794027719336420408663583 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c4⟩, 1), (⟨_, c55⟩, 1), (⟨_, c1523⟩, 1)]

private theorem c1531 : Nat.Prime 36130411861768396738759476473 :=
  lucas _ 5 [(⟨_, c0⟩, 3), (⟨_, c3⟩, 1), (⟨_, c17⟩, 1), (⟨_, c98⟩, 1), (⟨_, c602⟩, 1), (⟨_, c989⟩, 1), (⟨_, c1024⟩, 1)]

private theorem c1532 : Nat.Prime 8239094127100168468662882803039 :=
  lucas _ 13 [(⟨_, c0⟩, 1), (⟨_, c6⟩, 1), (⟨_, c11⟩, 1), (⟨_, c14⟩, 1), (⟨_, c603⟩, 1), (⟨_, c1518⟩, 1)]

private theorem c1533 : Nat.Prime 16955786573317666383440365058423 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c5⟩, 1), (⟨_, c548⟩, 1), (⟨_, c913⟩, 1), (⟨_, c1509⟩, 1)]

private theorem c1534 : Nat.Prime 85805995236661661383494930938831 :=
  lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c8⟩, 1), (⟨_, c849⟩, 1), (⟨_, c1006⟩, 1), (⟨_, c1496⟩, 1)]

private theorem c1535 : Nat.Prime 111133966015531314169837157819209 :=
  lucas _ 37 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c47⟩, 1), (⟨_, c996⟩, 1), (⟨_, c1513⟩, 1)]

private theorem c1536 : Nat.Prime 574532850542143222147631351049839 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c362⟩, 1), (⟨_, c1495⟩, 1), (⟨_, c1498⟩, 1)]

private theorem c1537 : Nat.Prime 817422035011717560427690928074391 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c771⟩, 1), (⟨_, c1526⟩, 1)]

private theorem c1538 : Nat.Prime 65384168370336185974223137375389223 :=
  lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c30⟩, 1), (⟨_, c1534⟩, 1)]

private theorem c1539 : Nat.Prime 578662581506698308967845603596722051 :=
  lucas _ 13 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 2), (⟨_, c10⟩, 1), (⟨_, c64⟩, 1), (⟨_, c1021⟩, 1), (⟨_, c1516⟩, 1)]

private theorem c1540 : Nat.Prime 975978489548396001039509919968293439 :=
  lucas _ 13 [(⟨_, c0⟩, 1), (⟨_, c314⟩, 1), (⟨_, c1535⟩, 1)]

private theorem c1541 : Nat.Prime 13050810677663295219660166428504986557 :=
  lucas _ 5 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c4⟩, 1), (⟨_, c59⟩, 1), (⟨_, c874⟩, 1), (⟨_, c1525⟩, 1)]

private theorem c1542 : Nat.Prime 14486612024095567113850087023756201623 :=
  lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c6⟩, 1), (⟨_, c418⟩, 1), (⟨_, c1490⟩, 1), (⟨_, c1511⟩, 1)]

private theorem c1543 : Nat.Prime 45120704534524175659645486649668276841 :=
  lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c2⟩, 1), (⟨_, c19⟩, 1), (⟨_, c143⟩, 1), (⟨_, c1533⟩, 1)]

private theorem c1544 : Nat.Prime 86919672144573402683100522142537209739 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c1542⟩, 1)]

private theorem c1545 : Nat.Prime 154398673498852533468238780824733311821 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 1), (⟨_, c751⟩, 1), (⟨_, c1468⟩, 1), (⟨_, c1514⟩, 1)]

private theorem c1546 : Nat.Prime 175406139913355979311608171207085247423997 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c8⟩, 1), (⟨_, c503⟩, 1), (⟨_, c1497⟩, 1), (⟨_, c1515⟩, 1)]

private theorem c1547 : Nat.Prime 1353293169871535103467531750979571046499329 :=
  lucas _ 3 [(⟨_, c0⟩, 10), (⟨_, c953⟩, 1), (⟨_, c1100⟩, 1), (⟨_, c1520⟩, 1)]

private theorem c1548 : Nat.Prime 11289958406095882214746870579583907372678499 :=
  lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c17⟩, 1), (⟨_, c185⟩, 1), (⟨_, c861⟩, 1), (⟨_, c1473⟩, 1), (⟨_, c1512⟩, 1)]

private theorem c1549 : Nat.Prime 34626546003442216032502413731759691248103457 :=
  lucas _ 7 [(⟨_, c0⟩, 5), (⟨_, c1⟩, 1), (⟨_, c244⟩, 1), (⟨_, c264⟩, 1), (⟨_, c1175⟩, 1), (⟨_, c1524⟩, 1)]

private theorem c1550 : Nat.Prime 106338957907767152926354626661426139063108453 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c5⟩, 2), (⟨_, c210⟩, 1), (⟨_, c646⟩, 1), (⟨_, c840⟩, 1), (⟨_, c897⟩, 1), (⟨_, c975⟩, 1), (⟨_, c1450⟩, 1)]

private theorem c1551 : Nat.Prime 308037595243434324150869346291812164920605681 :=
  lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c2⟩, 1), (⟨_, c1474⟩, 1), (⟨_, c1532⟩, 1)]

private theorem c1552 : Nat.Prime 17389283907286538013982075886050869326779736299 :=
  lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c88⟩, 1), (⟨_, c542⟩, 1), (⟨_, c1543⟩, 1)]

private theorem c1553 : Nat.Prime 534251685977746277842422736763719344458741910629 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c789⟩, 1), (⟨_, c1484⟩, 1), (⟨_, c1531⟩, 1)]

private theorem c1554 : Nat.Prime 3037509214756879606246146592675962339518268851677 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c17⟩, 1), (⟨_, c24⟩, 1), (⟨_, c414⟩, 1), (⟨_, c1458⟩, 1), (⟨_, c1470⟩, 1), (⟨_, c1508⟩, 1)]

private theorem c1555 : Nat.Prime 10174820217982484033054174358945150711912626585209 :=
  lucas _ 51 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 2), (⟨_, c3⟩, 1), (⟨_, c19⟩, 1), (⟨_, c391⟩, 1), (⟨_, c584⟩, 1), (⟨_, c808⟩, 1), (⟨_, c1479⟩, 1), (⟨_, c1507⟩, 1)]

private theorem c1556 : Nat.Prime 75289713487312826291598072907190966565801432550781 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 1), (⟨_, c1471⟩, 1), (⟨_, c1541⟩, 1)]

private theorem c1557 : Nat.Prime 253114614102833333212762841624952960685451868697617199 :=
  lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c52⟩, 1), (⟨_, c640⟩, 1), (⟨_, c670⟩, 1), (⟨_, c1482⟩, 1), (⟨_, c1527⟩, 1)]

private theorem c1558 : Nat.Prime 50526249968943403608399147445180775920312003165945089551 :=
  lucas _ 13 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 2), (⟨_, c90⟩, 1), (⟨_, c806⟩, 1), (⟨_, c937⟩, 1), (⟨_, c1051⟩, 1), (⟨_, c1530⟩, 1)]

private theorem c1559 : Nat.Prime 1334626603734254359510070903138057482115650165747689751693 :=
  lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c11⟩, 1), (⟨_, c773⟩, 1), (⟨_, c1492⟩, 1), (⟨_, c1538⟩, 1)]

private theorem c1560 : Nat.Prime 1765137791925156383883503131460763030077411440938962943987601424751430642325867565375713163332907092287487999999999999 :=
  lucas _ 97 [(⟨_, c0⟩, 1), (⟨_, c35⟩, 1), (⟨_, c73⟩, 1), (⟨_, c249⟩, 1), (⟨_, c629⟩, 1), (⟨_, c755⟩, 1), (⟨_, c1002⟩, 1), (⟨_, c1494⟩, 1), (⟨_, c1528⟩, 1), (⟨_, c1553⟩, 1)]

private theorem c1561 : Nat.Prime 1765137791925156383883503131460763030077411440938962943987601424751430642325867565375713163332907092287488000000000001 :=
  lucas _ 223 [(⟨_, c0⟩, 25), (⟨_, c1⟩, 2), (⟨_, c2⟩, 12), (⟨_, c3⟩, 8), (⟨_, c4⟩, 8), (⟨_, c5⟩, 6), (⟨_, c6⟩, 4), (⟨_, c7⟩, 4), (⟨_, c8⟩, 4), (⟨_, c9⟩, 4), (⟨_, c10⟩, 4), (⟨_, c11⟩, 2), (⟨_, c12⟩, 2), (⟨_, c13⟩, 2), (⟨_, c14⟩, 2), (⟨_, c15⟩, 2), (⟨_, c16⟩, 2), (⟨_, c17⟩, 2), (⟨_, c18⟩, 2), (⟨_, c19⟩, 2), (⟨_, c20⟩, 2), (⟨_, c21⟩, 2), (⟨_, c22⟩, 2), (⟨_, c23⟩, 2), (⟨_, c72⟩, 2)]

private theorem c1562 : Nat.Prime 65134897069851693843964189537235008474823799593440002643931234672019175287440851078326463437521016222719999999999999999 :=
  lucas _ 101 [(⟨_, c0⟩, 1), (⟨_, c134⟩, 1), (⟨_, c288⟩, 1), (⟨_, c374⟩, 1), (⟨_, c438⟩, 1), (⟨_, c694⟩, 1), (⟨_, c832⟩, 1), (⟨_, c933⟩, 1), (⟨_, c950⟩, 1), (⟨_, c957⟩, 1), (⟨_, c1537⟩, 1), (⟨_, c1539⟩, 1)]

private theorem c1563 : Nat.Prime 65134897069851693843964189537235008474823799593440002643931234672019175287440851078326463437521016222720000000000000001 :=
  lucas _ 97 [(⟨_, c0⟩, 25), (⟨_, c1⟩, 2), (⟨_, c2⟩, 16), (⟨_, c3⟩, 8), (⟨_, c4⟩, 6), (⟨_, c5⟩, 6), (⟨_, c6⟩, 4), (⟨_, c7⟩, 4), (⟨_, c8⟩, 4), (⟨_, c9⟩, 4), (⟨_, c10⟩, 4), (⟨_, c11⟩, 2), (⟨_, c12⟩, 2), (⟨_, c13⟩, 2), (⟨_, c14⟩, 2), (⟨_, c15⟩, 2), (⟨_, c16⟩, 2), (⟨_, c17⟩, 2), (⟨_, c18⟩, 2), (⟨_, c19⟩, 2), (⟨_, c20⟩, 2), (⟨_, c21⟩, 2), (⟨_, c22⟩, 2), (⟨_, c23⟩, 2), (⟨_, c150⟩, 2)]

private theorem c1564 : Nat.Prime 232617328068323148814897983121712912739297027735507394039807283967749160567192049084824402934608608534274047999999999999 :=
  lucas _ 101 [(⟨_, c0⟩, 1), (⟨_, c28⟩, 1), (⟨_, c46⟩, 1), (⟨_, c311⟩, 1), (⟨_, c484⟩, 1), (⟨_, c850⟩, 1), (⟨_, c919⟩, 1), (⟨_, c1007⟩, 1), (⟨_, c1488⟩, 1), (⟨_, c1489⟩, 1), (⟨_, c1521⟩, 1), (⟨_, c1540⟩, 1)]

private theorem c1565 : Nat.Prime 232617328068323148814897983121712912739297027735507394039807283967749160567192049084824402934608608534274048000000000001 :=
  lucas _ 101 [(⟨_, c0⟩, 25), (⟨_, c1⟩, 4), (⟨_, c2⟩, 12), (⟨_, c3⟩, 10), (⟨_, c4⟩, 6), (⟨_, c5⟩, 6), (⟨_, c6⟩, 4), (⟨_, c7⟩, 4), (⟨_, c8⟩, 4), (⟨_, c9⟩, 4), (⟨_, c10⟩, 4), (⟨_, c11⟩, 2), (⟨_, c12⟩, 2), (⟨_, c13⟩, 4), (⟨_, c14⟩, 2), (⟨_, c15⟩, 4), (⟨_, c16⟩, 2), (⟨_, c17⟩, 2), (⟨_, c18⟩, 2), (⟨_, c19⟩, 2), (⟨_, c20⟩, 2), (⟨_, c21⟩, 2), (⟨_, c22⟩, 2), (⟨_, c23⟩, 2)]

private theorem c1566 : Nat.Prime 272084222253584671270793383429281409734077099446451548354861353831337114516711526878557961056239749221580799999999999999 :=
  lucas _ 101 [(⟨_, c0⟩, 1), (⟨_, c421⟩, 1), (⟨_, c778⟩, 1), (⟨_, c1472⟩, 1), (⟨_, c1550⟩, 1), (⟨_, c1557⟩, 1)]

private theorem c1567 : Nat.Prime 272084222253584671270793383429281409734077099446451548354861353831337114516711526878557961056239749221580800000000000001 :=
  lucas _ 239 [(⟨_, c0⟩, 33), (⟨_, c1⟩, 2), (⟨_, c2⟩, 14), (⟨_, c3⟩, 8), (⟨_, c4⟩, 6), (⟨_, c5⟩, 6), (⟨_, c6⟩, 4), (⟨_, c7⟩, 4), (⟨_, c8⟩, 4), (⟨_, c9⟩, 4), (⟨_, c10⟩, 4), (⟨_, c11⟩, 2), (⟨_, c12⟩, 2), (⟨_, c13⟩, 2), (⟨_, c14⟩, 2), (⟨_, c15⟩, 2), (⟨_, c16⟩, 2), (⟨_, c17⟩, 2), (⟨_, c18⟩, 2), (⟨_, c19⟩, 2), (⟨_, c20⟩, 2), (⟨_, c21⟩, 2), (⟨_, c22⟩, 2), (⟨_, c23⟩, 2), (⟨_, c110⟩, 2)]

private theorem c1568 : Nat.Prime 490989013213630455437354981106669939348982583639666550111077745334562040940862107164088246706761993591922687999999999999 :=
  lucas _ 97 [(⟨_, c0⟩, 1), (⟨_, c89⟩, 1), (⟨_, c136⟩, 1), (⟨_, c308⟩, 1), (⟨_, c726⟩, 1), (⟨_, c875⟩, 1), (⟨_, c1477⟩, 1), (⟨_, c1547⟩, 1), (⟨_, c1549⟩, 1)]

private theorem c1569 : Nat.Prime 490989013213630455437354981106669939348982583639666550111077745334562040940862107164088246706761993591922688000000000001 :=
  lucas _ 101 [(⟨_, c0⟩, 25), (⟨_, c1⟩, 4), (⟨_, c2⟩, 12), (⟨_, c3⟩, 12), (⟨_, c4⟩, 8), (⟨_, c5⟩, 6), (⟨_, c6⟩, 4), (⟨_, c7⟩, 4), (⟨_, c8⟩, 4), (⟨_, c9⟩, 4), (⟨_, c10⟩, 4), (⟨_, c11⟩, 2), (⟨_, c12⟩, 2), (⟨_, c13⟩, 4), (⟨_, c14⟩, 2), (⟨_, c15⟩, 2), (⟨_, c16⟩, 2), (⟨_, c17⟩, 2), (⟨_, c18⟩, 2), (⟨_, c19⟩, 2), (⟨_, c20⟩, 2), (⟨_, c21⟩, 2), (⟨_, c22⟩, 2), (⟨_, c23⟩, 2)]

private theorem c1570 : Nat.Prime 528820000435741952238491241066477481576564441801372558993496596878211413799642542598229544389157626629324799999999999999 :=
  lucas _ 101 [(⟨_, c0⟩, 1), (⟨_, c866⟩, 1), (⟨_, c1136⟩, 1), (⟨_, c1475⟩, 1), (⟨_, c1480⟩, 1), (⟨_, c1544⟩, 1), (⟨_, c1546⟩, 1)]

private theorem c1571 : Nat.Prime 528820000435741952238491241066477481576564441801372558993496596878211413799642542598229544389157626629324800000000000001 :=
  lucas _ 103 [(⟨_, c0⟩, 35), (⟨_, c1⟩, 2), (⟨_, c2⟩, 14), (⟨_, c3⟩, 8), (⟨_, c4⟩, 8), (⟨_, c5⟩, 6), (⟨_, c6⟩, 4), (⟨_, c7⟩, 4), (⟨_, c8⟩, 4), (⟨_, c9⟩, 4), (⟨_, c10⟩, 4), (⟨_, c11⟩, 2), (⟨_, c12⟩, 4), (⟨_, c13⟩, 2), (⟨_, c14⟩, 2), (⟨_, c15⟩, 2), (⟨_, c16⟩, 2), (⟨_, c17⟩, 2), (⟨_, c18⟩, 2), (⟨_, c19⟩, 2), (⟨_, c20⟩, 2), (⟨_, c21⟩, 2), (⟨_, c22⟩, 2), (⟨_, c23⟩, 2)]

private theorem c1572 : Nat.Prime 699128494816285146516413291964013142556228707308293243856523247371510381435426447436220601210101680898867199999999999999 :=
  lucas _ 97 [(⟨_, c0⟩, 1), (⟨_, c82⟩, 1), (⟨_, c658⟩, 1), (⟨_, c757⟩, 1), (⟨_, c1554⟩, 1), (⟨_, c1559⟩, 1)]

private theorem c1573 : Nat.Prime 699128494816285146516413291964013142556228707308293243856523247371510381435426447436220601210101680898867200000000000001 :=
  lucas _ 149 [(⟨_, c0⟩, 27), (⟨_, c1⟩, 2), (⟨_, c2⟩, 14), (⟨_, c3⟩, 8), (⟨_, c4⟩, 6), (⟨_, c5⟩, 6), (⟨_, c6⟩, 4), (⟨_, c7⟩, 4), (⟨_, c8⟩, 4), (⟨_, c9⟩, 4), (⟨_, c10⟩, 4), (⟨_, c11⟩, 2), (⟨_, c12⟩, 2), (⟨_, c13⟩, 2), (⟨_, c14⟩, 2), (⟨_, c15⟩, 2), (⟨_, c16⟩, 2), (⟨_, c17⟩, 2), (⟨_, c18⟩, 2), (⟨_, c19⟩, 2), (⟨_, c20⟩, 2), (⟨_, c21⟩, 2), (⟨_, c22⟩, 2), (⟨_, c23⟩, 2), (⟨_, c387⟩, 2)]

private theorem c1574 : Nat.Prime 710907073698882048307594183867249787965019928424753426026562827446420279911900873909926907222022645080424447999999999999 :=
  lucas _ 97 [(⟨_, c0⟩, 1), (⟨_, c52⟩, 1), (⟨_, c87⟩, 1), (⟨_, c423⟩, 1), (⟨_, c464⟩, 1), (⟨_, c718⟩, 1), (⟨_, c923⟩, 1), (⟨_, c1548⟩, 1), (⟨_, c1556⟩, 1)]

private theorem c1575 : Nat.Prime 710907073698882048307594183867249787965019928424753426026562827446420279911900873909926907222022645080424448000000000001 :=
  lucas _ 101 [(⟨_, c0⟩, 27), (⟨_, c1⟩, 2), (⟨_, c2⟩, 12), (⟨_, c3⟩, 8), (⟨_, c4⟩, 8), (⟨_, c5⟩, 6), (⟨_, c6⟩, 4), (⟨_, c7⟩, 4), (⟨_, c8⟩, 4), (⟨_, c9⟩, 4), (⟨_, c10⟩, 4), (⟨_, c11⟩, 2), (⟨_, c12⟩, 2), (⟨_, c13⟩, 2), (⟨_, c14⟩, 2), (⟨_, c15⟩, 2), (⟨_, c16⟩, 2), (⟨_, c17⟩, 2), (⟨_, c18⟩, 2), (⟨_, c19⟩, 2), (⟨_, c20⟩, 2), (⟨_, c21⟩, 2), (⟨_, c22⟩, 2), (⟨_, c23⟩, 2), (⟨_, c300⟩, 2)]

private theorem c1576 : Nat.Prime 741252441934546065033299714803765776372410654681697244285771496449888149258571072930890929131601054549286911999999999999 :=
  lucas _ 101 [(⟨_, c0⟩, 1), (⟨_, c161⟩, 1), (⟨_, c259⟩, 1), (⟨_, c427⟩, 1), (⟨_, c1020⟩, 1), (⟨_, c1551⟩, 1), (⟨_, c1558⟩, 1)]

private theorem c1577 : Nat.Prime 741252441934546065033299714803765776372410654681697244285771496449888149258571072930890929131601054549286912000000000001 :=
  lucas _ 103 [(⟨_, c0⟩, 25), (⟨_, c1⟩, 2), (⟨_, c2⟩, 12), (⟨_, c3⟩, 8), (⟨_, c4⟩, 6), (⟨_, c5⟩, 6), (⟨_, c6⟩, 4), (⟨_, c7⟩, 4), (⟨_, c8⟩, 4), (⟨_, c9⟩, 4), (⟨_, c10⟩, 4), (⟨_, c11⟩, 4), (⟨_, c12⟩, 2), (⟨_, c13⟩, 2), (⟨_, c14⟩, 2), (⟨_, c15⟩, 2), (⟨_, c16⟩, 2), (⟨_, c17⟩, 2), (⟨_, c18⟩, 2), (⟨_, c19⟩, 2), (⟨_, c20⟩, 2), (⟨_, c21⟩, 2), (⟨_, c22⟩, 2), (⟨_, c23⟩, 2), (⟨_, c245⟩, 2)]

private theorem c1578 : Nat.Prime 829013348086445501354337781508632588417273879543721477406075286973223086688289532944046469567704275050897407999999999999 :=
  lucas _ 97 [(⟨_, c0⟩, 1), (⟨_, c638⟩, 1), (⟨_, c697⟩, 1), (⟨_, c1080⟩, 1), (⟨_, c1375⟩, 1), (⟨_, c1483⟩, 1), (⟨_, c1529⟩, 1), (⟨_, c1555⟩, 1)]

private theorem c1579 : Nat.Prime 829013348086445501354337781508632588417273879543721477406075286973223086688289532944046469567704275050897408000000000001 :=
  lucas _ 107 [(⟨_, c0⟩, 25), (⟨_, c1⟩, 2), (⟨_, c2⟩, 12), (⟨_, c3⟩, 10), (⟨_, c4⟩, 6), (⟨_, c5⟩, 6), (⟨_, c6⟩, 4), (⟨_, c7⟩, 4), (⟨_, c8⟩, 4), (⟨_, c9⟩, 4), (⟨_, c10⟩, 4), (⟨_, c11⟩, 2), (⟨_, c12⟩, 2), (⟨_, c13⟩, 2), (⟨_, c14⟩, 2), (⟨_, c15⟩, 2), (⟨_, c16⟩, 2), (⟨_, c17⟩, 2), (⟨_, c18⟩, 2), (⟨_, c19⟩, 2), (⟨_, c20⟩, 2), (⟨_, c21⟩, 2), (⟨_, c22⟩, 2), (⟨_, c23⟩, 2), (⟨_, c432⟩, 2)]

private theorem c1580 : Nat.Prime 963537024065769184839746331271631140855719706727273003066654749240066029581596242936262092523271792053321727999999999999 :=
  lucas _ 97 [(⟨_, c0⟩, 1), (⟨_, c36⟩, 1), (⟨_, c51⟩, 1), (⟨_, c103⟩, 1), (⟨_, c147⟩, 1), (⟨_, c232⟩, 1), (⟨_, c395⟩, 1), (⟨_, c731⟩, 1), (⟨_, c780⟩, 1), (⟨_, c872⟩, 1), (⟨_, c1034⟩, 1), (⟨_, c1499⟩, 1), (⟨_, c1519⟩, 1), (⟨_, c1545⟩, 1)]

private theorem c1581 : Nat.Prime 963537024065769184839746331271631140855719706727273003066654749240066029581596242936262092523271792053321728000000000001 :=
  lucas _ 227 [(⟨_, c0⟩, 29), (⟨_, c1⟩, 4), (⟨_, c2⟩, 12), (⟨_, c3⟩, 8), (⟨_, c4⟩, 6), (⟨_, c5⟩, 6), (⟨_, c6⟩, 4), (⟨_, c7⟩, 4), (⟨_, c8⟩, 4), (⟨_, c9⟩, 4), (⟨_, c10⟩, 4), (⟨_, c11⟩, 2), (⟨_, c12⟩, 2), (⟨_, c13⟩, 2), (⟨_, c14⟩, 2), (⟨_, c15⟩, 2), (⟨_, c16⟩, 2), (⟨_, c17⟩, 2), (⟨_, c18⟩, 2), (⟨_, c19⟩, 2), (⟨_, c20⟩, 2), (⟨_, c21⟩, 2), (⟨_, c22⟩, 2), (⟨_, c23⟩, 2), (⟨_, c385⟩, 2)]

private theorem c1582 : Nat.Prime 981644844876990152366216625486586701347102564312601811576555887064189940558323517035141740044642120925388799999999999999 :=
  lucas _ 97 [(⟨_, c0⟩, 1), (⟨_, c450⟩, 1), (⟨_, c560⟩, 1), (⟨_, c1025⟩, 1), (⟨_, c1079⟩, 1), (⟨_, c1491⟩, 1), (⟨_, c1536⟩, 1), (⟨_, c1552⟩, 1)]

private theorem c1583 : Nat.Prime 981644844876990152366216625486586701347102564312601811576555887064189940558323517035141740044642120925388800000000000001 :=
  lucas _ 101 [(⟨_, c0⟩, 25), (⟨_, c1⟩, 2), (⟨_, c2⟩, 14), (⟨_, c3⟩, 10), (⟨_, c4⟩, 6), (⟨_, c5⟩, 6), (⟨_, c6⟩, 4), (⟨_, c7⟩, 4), (⟨_, c8⟩, 4), (⟨_, c9⟩, 4), (⟨_, c10⟩, 4), (⟨_, c11⟩, 2), (⟨_, c12⟩, 2), (⟨_, c13⟩, 2), (⟨_, c14⟩, 2), (⟨_, c15⟩, 6), (⟨_, c16⟩, 2), (⟨_, c17⟩, 2), (⟨_, c18⟩, 2), (⟨_, c19⟩, 2), (⟨_, c20⟩, 2), (⟨_, c21⟩, 2), (⟨_, c22⟩, 2), (⟨_, c23⟩, 2)]

theorem pairs_prime (t : ℕ) (ht : t ∈ ({4169, 25325, 47859, 51760, 69531, 72160, 82970, 83666, 85433, 90349, 97404, 98315} : Finset ℕ)) :
    0 < t ∧ (18*(2375314713970007959756383472299865270890012548416000000*t)^2+1).Prime ∧
      (18*(2375314713970007959756383472299865270890012548416000000*t)^2-1).Prime := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl

  · exact ⟨by decide, c1561, c1560⟩
  · exact ⟨by decide, c1563, c1562⟩
  · exact ⟨by decide, c1565, c1564⟩
  · exact ⟨by decide, c1567, c1566⟩
  · exact ⟨by decide, c1569, c1568⟩
  · exact ⟨by decide, c1571, c1570⟩
  · exact ⟨by decide, c1573, c1572⟩
  · exact ⟨by decide, c1575, c1574⟩
  · exact ⟨by decide, c1577, c1576⟩
  · exact ⟨by decide, c1579, c1578⟩
  · exact ⟨by decide, c1581, c1580⟩
  · exact ⟨by decide, c1583, c1582⟩


private theorem block_100000000 (n : ℕ) (hl : 100000000 < n) (hu : n ≤ 100000015) :
    ¬ 3 ∣ n → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3*a+b ∧ (6*a*b+1).Prime ∧ (6*a*b-1).Prime := by
  interval_cases n
  · exact fun _ => ⟨31, 99999908, by decide, by decide, by decide, c1304, c1303⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨16, 99999955, by decide, by decide, by decide, c1208, c1207⟩
  · exact fun _ => ⟨33333309, 77, by decide, by decide, by decide, c1267, c1266⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨1, 100000003, by decide, by decide, by decide, c1013, c1012⟩
  · exact fun _ => ⟨33333319, 50, by decide, by decide, by decide, c1219, c1218⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333300, 109, by decide, by decide, by decide, c1334, c1333⟩
  · exact fun _ => ⟨52, 99999854, by decide, by decide, by decide, c1385, c1384⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨2, 100000006, by decide, by decide, by decide, c1036, c1035⟩
  · exact fun _ => ⟨33333333, 14, by decide, by decide, by decide, c1083, c1082⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨17, 99999964, by decide, by decide, by decide, c1221, c1220⟩
private theorem block_100000015 (n : ℕ) (hl : 100000015 < n) (hu : n ≤ 100000030) :
    ¬ 3 ∣ n → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3*a+b ∧ (6*a*b+1).Prime ∧ (6*a*b-1).Prime := by
  interval_cases n
  · exact fun _ => ⟨33333302, 110, by decide, by decide, by decide, c1336, c1335⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨51, 99999865, by decide, by decide, by decide, c1381, c1380⟩
  · exact fun _ => ⟨33333308, 95, by decide, by decide, by decide, c1308, c1307⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333332, 25, by decide, by decide, by decide, c1129, c1128⟩
  · exact fun _ => ⟨33333212, 386, by decide, by decide, by decide, c1455, c1454⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333268, 220, by decide, by decide, by decide, c1423, c1422⟩
  · exact fun _ => ⟨15, 99999980, by decide, by decide, by decide, c1200, c1199⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨17, 99999976, by decide, by decide, by decide, c1223, c1222⟩
  · exact fun _ => ⟨33333340, 8, by decide, by decide, by decide, c1047, c1046⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333299, 133, by decide, by decide, by decide, c1364, c1363⟩
private theorem block_100000030 (n : ℕ) (hl : 100000030 < n) (hu : n ≤ 100000045) :
    ¬ 3 ∣ n → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3*a+b ∧ (6*a*b+1).Prime ∧ (6*a*b-1).Prime := by
  interval_cases n
  · exact fun _ => ⟨33333300, 131, by decide, by decide, by decide, c1362, c1361⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨6, 100000015, by decide, by decide, by decide, c1103, c1102⟩
  · exact fun _ => ⟨33333338, 20, by decide, by decide, by decide, c1113, c1112⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨35, 99999931, by decide, by decide, by decide, c1326, c1325⟩
  · exact fun _ => ⟨170, 99999527, by decide, by decide, by decide, c1462, c1461⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨29, 99999952, by decide, by decide, by decide, c1298, c1297⟩
  · exact fun _ => ⟨33333344, 8, by decide, by decide, by decide, c1049, c1048⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333347, 1, by decide, by decide, by decide, c983, c982⟩
  · exact fun _ => ⟨33333343, 14, by decide, by decide, by decide, c1085, c1084⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨11, 100000012, by decide, by decide, by decide, c1158, c1157⟩
private theorem block_100000045 (n : ℕ) (hl : 100000045 < n) (hu : n ≤ 100000060) :
    ¬ 3 ∣ n → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3*a+b ∧ (6*a*b+1).Prime ∧ (6*a*b-1).Prime := by
  interval_cases n
  · exact fun _ => ⟨33333347, 5, by decide, by decide, by decide, c1027, c1026⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333333, 49, by decide, by decide, by decide, c1213, c1212⟩
  · exact fun _ => ⟨49, 99999902, by decide, by decide, by decide, c1377, c1376⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333307, 130, by decide, by decide, by decide, c1360, c1359⟩
  · exact fun _ => ⟨33333325, 77, by decide, by decide, by decide, c1269, c1268⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333314, 112, by decide, by decide, by decide, c1340, c1339⟩
  · exact fun _ => ⟨33333348, 11, by decide, by decide, by decide, c1068, c1067⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨122, 99999691, by decide, by decide, by decide, c1452, c1451⟩
  · exact fun _ => ⟨6, 100000040, by decide, by decide, by decide, c1105, c1104⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333352, 4, by decide, by decide, by decide, c1023, c1022⟩
private theorem block_100000060 (n : ℕ) (hl : 100000060 < n) (hu : n ≤ 100000075) :
    ¬ 3 ∣ n → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3*a+b ∧ (6*a*b+1).Prime ∧ (6*a*b-1).Prime := by
  interval_cases n
  · exact fun _ => ⟨33333321, 98, by decide, by decide, by decide, c1314, c1313⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333291, 190, by decide, by decide, by decide, c1410, c1409⟩
  · exact fun _ => ⟨33333333, 65, by decide, by decide, by decide, c1246, c1245⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333297, 175, by decide, by decide, by decide, c1402, c1401⟩
  · exact fun _ => ⟨33333347, 26, by decide, by decide, by decide, c1135, c1134⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333338, 55, by decide, by decide, by decide, c1228, c1227⟩
  · exact fun _ => ⟨11, 100000037, by decide, by decide, by decide, c1160, c1159⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨30, 99999982, by decide, by decide, by decide, c1300, c1299⟩
  · exact fun _ => ⟨36, 99999965, by decide, by decide, by decide, c1332, c1331⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨9, 100000048, by decide, by decide, by decide, c1138, c1137⟩
private theorem block_100000075 (n : ℕ) (hl : 100000075 < n) (hu : n ≤ 100000090) :
    ¬ 3 ∣ n → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3*a+b ∧ (6*a*b+1).Prime ∧ (6*a*b-1).Prime := by
  interval_cases n
  · exact fun _ => ⟨33333345, 41, by decide, by decide, by decide, c1186, c1185⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨8, 100000054, by decide, by decide, by decide, c1125, c1124⟩
  · exact fun _ => ⟨34, 99999977, by decide, by decide, by decide, c1318, c1317⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨21, 100000018, by decide, by decide, by decide, c1241, c1240⟩
  · exact fun _ => ⟨57, 99999911, by decide, by decide, by decide, c1395, c1394⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨4, 100000072, by decide, by decide, by decide, c1075, c1074⟩
  · exact fun _ => ⟨10, 100000055, by decide, by decide, by decide, c1145, c1144⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨24, 100000015, by decide, by decide, by decide, c1259, c1258⟩
  · exact fun _ => ⟨33333341, 65, by decide, by decide, by decide, c1248, c1247⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333357, 19, by decide, by decide, by decide, c1111, c1110⟩
private theorem block_100000090 (n : ℕ) (hl : 100000090 < n) (hu : n ≤ 100000105) :
    ¬ 3 ∣ n → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3*a+b ∧ (6*a*b+1).Prime ∧ (6*a*b-1).Prime := by
  interval_cases n
  · exact fun _ => ⟨33333341, 68, by decide, by decide, by decide, c1255, c1254⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨83, 99999844, by decide, by decide, by decide, c1436, c1435⟩
  · exact fun _ => ⟨78, 99999860, by decide, by decide, by decide, c1429, c1428⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨56, 99999928, by decide, by decide, by decide, c1393, c1392⟩
  · exact fun _ => ⟨2, 100000091, by decide, by decide, by decide, c1038, c1037⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333340, 79, by decide, by decide, by decide, c1279, c1278⟩
  · exact fun _ => ⟨11, 100000067, by decide, by decide, by decide, c1162, c1161⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333357, 31, by decide, by decide, by decide, c1155, c1154⟩
  · exact fun _ => ⟨33333328, 119, by decide, by decide, by decide, c1348, c1347⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333353, 46, by decide, by decide, by decide, c1204, c1203⟩
private theorem block_100000105 (n : ℕ) (hl : 100000105 < n) (hu : n ≤ 100000120) :
    ¬ 3 ∣ n → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3*a+b ∧ (6*a*b+1).Prime ∧ (6*a*b-1).Prime := by
  interval_cases n
  · exact fun _ => ⟨33333326, 128, by decide, by decide, by decide, c1356, c1355⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨46, 99999970, by decide, by decide, by decide, c1372, c1371⟩
  · exact fun _ => ⟨65, 99999914, by decide, by decide, by decide, c1414, c1413⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333345, 76, by decide, by decide, by decide, c1263, c1262⟩
  · exact fun _ => ⟨33333319, 155, by decide, by decide, by decide, c1383, c1382⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333358, 40, by decide, by decide, by decide, c1180, c1179⟩
  · exact fun _ => ⟨60, 99999935, by decide, by decide, by decide, c1406, c1405⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨79, 99999880, by decide, by decide, by decide, c1433, c1432⟩
  · exact fun _ => ⟨33333358, 44, by decide, by decide, by decide, c1198, c1197⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333373, 1, by decide, by decide, by decide, c985, c984⟩
private theorem block_100000120 (n : ℕ) (hl : 100000120 < n) (hu : n ≤ 100000135) :
    ¬ 3 ∣ n → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3*a+b ∧ (6*a*b+1).Prime ∧ (6*a*b-1).Prime := by
  interval_cases n
  · exact fun _ => ⟨37, 100000010, by decide, by decide, by decide, c1338, c1337⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333371, 10, by decide, by decide, by decide, c1059, c1058⟩
  · exact fun _ => ⟨8, 100000100, by decide, by decide, by decide, c1127, c1126⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨55, 99999961, by decide, by decide, by decide, c1391, c1390⟩
  · exact fun _ => ⟨22, 100000061, by decide, by decide, by decide, c1250, c1249⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨84, 99999877, by decide, by decide, by decide, c1438, c1437⟩
  · exact fun _ => ⟨1, 100000127, by decide, by decide, by decide, c1015, c1014⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333374, 10, by decide, by decide, by decide, c1061, c1060⟩
  · exact fun _ => ⟨45, 99999998, by decide, by decide, by decide, c1369, c1368⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨76, 99999907, by decide, by decide, by decide, c1425, c1424⟩
private theorem block_100000135 (n : ℕ) (hl : 100000135 < n) (hu : n ≤ 100000150) :
    ¬ 3 ∣ n → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3*a+b ∧ (6*a*b+1).Prime ∧ (6*a*b-1).Prime := by
  interval_cases n
  · exact fun _ => ⟨33333336, 128, by decide, by decide, by decide, c1358, c1357⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨1, 100000135, by decide, by decide, by decide, c1017, c1016⟩
  · exact fun _ => ⟨33333359, 62, by decide, by decide, by decide, c1239, c1238⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333366, 43, by decide, by decide, by decide, c1193, c1192⟩
  · exact fun _ => ⟨32, 100000046, by decide, by decide, by decide, c1312, c1311⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨34, 100000042, by decide, by decide, by decide, c1320, c1319⟩
  · exact fun _ => ⟨33333369, 38, by decide, by decide, by decide, c1174, c1173⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨5, 100000132, by decide, by decide, by decide, c1091, c1090⟩
  · exact fun _ => ⟨33333305, 233, by decide, by decide, by decide, c1427, c1426⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨14, 100000108, by decide, by decide, by decide, c1191, c1190⟩
private theorem block_100000150 (n : ℕ) (hl : 100000150 < n) (hu : n ≤ 100000165) :
    ¬ 3 ∣ n → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3*a+b ∧ (6*a*b+1).Prime ∧ (6*a*b-1).Prime := by
  interval_cases n
  · exact fun _ => ⟨2, 100000145, by decide, by decide, by decide, c1040, c1039⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333373, 34, by decide, by decide, by decide, c1166, c1165⟩
  · exact fun _ => ⟨10, 100000124, by decide, by decide, by decide, c1147, c1146⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333321, 193, by decide, by decide, by decide, c1412, c1411⟩
  · exact fun _ => ⟨22, 100000091, by decide, by decide, by decide, c1252, c1251⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333378, 25, by decide, by decide, by decide, c1131, c1130⟩
  · exact fun _ => ⟨33333383, 11, by decide, by decide, by decide, c1070, c1069⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨92, 99999886, by decide, by decide, by decide, c1442, c1441⟩
  · exact fun _ => ⟨33333383, 14, by decide, by decide, by decide, c1087, c1086⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333374, 43, by decide, by decide, by decide, c1195, c1194⟩
private theorem block_100000165 (n : ℕ) (hl : 100000165 < n) (hu : n ≤ 100000180) :
    ¬ 3 ∣ n → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3*a+b ∧ (6*a*b+1).Prime ∧ (6*a*b-1).Prime := by
  interval_cases n
  · exact fun _ => ⟨33333375, 41, by decide, by decide, by decide, c1189, c1188⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨10, 100000138, by decide, by decide, by decide, c1149, c1148⟩
  · exact fun _ => ⟨5, 100000154, by decide, by decide, by decide, c1094, c1093⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333377, 40, by decide, by decide, by decide, c1182, c1181⟩
  · exact fun _ => ⟨33333337, 161, by decide, by decide, by decide, c1387, c1386⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨4, 100000162, by decide, by decide, by decide, c1077, c1076⟩
  · exact fun _ => ⟨33333373, 56, by decide, by decide, by decide, c1234, c1233⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333365, 82, by decide, by decide, by decide, c1290, c1289⟩
  · exact fun _ => ⟨23, 100000109, by decide, by decide, by decide, c1257, c1256⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333391, 7, by decide, by decide, by decide, c1045, c1044⟩
private theorem block_100000180 (n : ℕ) (hl : 100000180 < n) (hu : n ≤ 100000195) :
    ¬ 3 ∣ n → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3*a+b ∧ (6*a*b+1).Prime ∧ (6*a*b-1).Prime := by
  interval_cases n
  · exact fun _ => ⟨145, 99999746, by decide, by decide, by decide, c1460, c1459⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨10, 100000153, by decide, by decide, by decide, c1151, c1150⟩
  · exact fun _ => ⟨33333393, 5, by decide, by decide, by decide, c1029, c1028⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333341, 163, by decide, by decide, by decide, c1389, c1388⟩
  · exact fun _ => ⟨33333370, 77, by decide, by decide, by decide, c1271, c1270⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333325, 214, by decide, by decide, by decide, c1421, c1420⟩
  · exact fun _ => ⟨33333378, 56, by decide, by decide, by decide, c1236, c1235⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨2, 100000186, by decide, by decide, by decide, c1042, c1041⟩
  · exact fun _ => ⟨58, 100000019, by decide, by decide, by decide, c1397, c1396⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333395, 10, by decide, by decide, by decide, c1064, c1063⟩
private theorem block_100000195 (n : ℕ) (hl : 100000195 < n) (hu : n ≤ 100000210) :
    ¬ 3 ∣ n → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3*a+b ∧ (6*a*b+1).Prime ∧ (6*a*b-1).Prime := by
  interval_cases n
  · exact fun _ => ⟨27, 100000115, by decide, by decide, by decide, c1286, c1285⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333355, 133, by decide, by decide, by decide, c1366, c1365⟩
  · exact fun _ => ⟨94, 99999917, by decide, by decide, by decide, c1444, c1443⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨15, 100000156, by decide, by decide, by decide, c1202, c1201⟩
  · exact fun _ => ⟨9, 100000175, by decide, by decide, by decide, c1140, c1139⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨63, 100000015, by decide, by decide, by decide, c1408, c1407⟩
  · exact fun _ => ⟨41, 100000082, by decide, by decide, by decide, c1352, c1351⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨27, 100000126, by decide, by decide, by decide, c1288, c1287⟩
  · exact fun _ => ⟨33333368, 104, by decide, by decide, by decide, c1322, c1321⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333396, 22, by decide, by decide, by decide, c1121, c1120⟩
private theorem block_100000210 (n : ℕ) (hl : 100000210 < n) (hu : n ≤ 100000225) :
    ¬ 3 ∣ n → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3*a+b ∧ (6*a*b+1).Prime ∧ (6*a*b-1).Prime := by
  interval_cases n
  · exact fun _ => ⟨42, 100000085, by decide, by decide, by decide, c1354, c1353⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333315, 268, by decide, by decide, by decide, c1440, c1439⟩
  · exact fun _ => ⟨33333389, 47, by decide, by decide, by decide, c1206, c1205⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨26, 100000138, by decide, by decide, by decide, c1275, c1274⟩
  · exact fun _ => ⟨35, 100000112, by decide, by decide, by decide, c1328, c1327⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨58, 100000045, by decide, by decide, by decide, c1399, c1398⟩
  · exact fun _ => ⟨33333232, 524, by decide, by decide, by decide, c1466, c1465⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333370, 112, by decide, by decide, by decide, c1342, c1341⟩
  · exact fun _ => ⟨6, 100000205, by decide, by decide, by decide, c1107, c1106⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨12, 100000189, by decide, by decide, by decide, c1169, c1168⟩
private theorem block_100000225 (n : ℕ) (hl : 100000225 < n) (hu : n ≤ 100000240) :
    ¬ 3 ∣ n → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3*a+b ∧ (6*a*b+1).Prime ∧ (6*a*b-1).Prime := by
  interval_cases n
  · exact fun _ => ⟨7, 100000205, by decide, by decide, by decide, c1118, c1117⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨6, 100000210, by decide, by decide, by decide, c1109, c1108⟩
  · exact fun _ => ⟨33333405, 14, by decide, by decide, by decide, c1089, c1088⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨10, 100000201, by decide, by decide, by decide, c1153, c1152⟩
  · exact fun _ => ⟨33333384, 80, by decide, by decide, by decide, c1282, c1281⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333399, 37, by decide, by decide, by decide, c1172, c1171⟩
  · exact fun _ => ⟨33333383, 86, by decide, by decide, by decide, c1296, c1295⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333387, 76, by decide, by decide, by decide, c1265, c1264⟩
  · exact fun _ => ⟨33333310, 308, by decide, by decide, by decide, c1449, c1448⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333397, 49, by decide, by decide, by decide, c1215, c1214⟩
private theorem block_100000240 (n : ℕ) (hl : 100000240 < n) (hu : n ≤ 100000255) :
    ¬ 3 ∣ n → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3*a+b ∧ (6*a*b+1).Prime ∧ (6*a*b-1).Prime := by
  interval_cases n
  · exact fun _ => ⟨33333412, 5, by decide, by decide, by decide, c1031, c1030⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨16, 100000195, by decide, by decide, by decide, c1210, c1209⟩
  · exact fun _ => ⟨33333390, 74, by decide, by decide, by decide, c1261, c1260⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333245, 511, by decide, by decide, by decide, c1464, c1463⟩
  · exact fun _ => ⟨35, 100000142, by decide, by decide, by decide, c1330, c1329⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨9, 100000222, by decide, by decide, by decide, c1142, c1141⟩
  · exact fun _ => ⟨33333410, 20, by decide, by decide, by decide, c1116, c1115⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333390, 82, by decide, by decide, by decide, c1292, c1291⟩
  · exact fun _ => ⟨70, 100000043, by decide, by decide, by decide, c1418, c1417⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333402, 49, by decide, by decide, by decide, c1217, c1216⟩
private theorem block_100000255 (n : ℕ) (hl : 100000255 < n) (hu : n ≤ 100000270) :
    ¬ 3 ∣ n → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3*a+b ∧ (6*a*b+1).Prime ∧ (6*a*b-1).Prime := by
  interval_cases n
  · exact fun _ => ⟨33333385, 101, by decide, by decide, by decide, c1316, c1315⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333285, 403, by decide, by decide, by decide, c1457, c1456⟩
  · exact fun _ => ⟨40, 100000139, by decide, by decide, by decide, c1350, c1349⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333342, 235, by decide, by decide, by decide, c1431, c1430⟩
  · exact fun _ => ⟨33333394, 80, by decide, by decide, by decide, c1284, c1283⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333403, 55, by decide, by decide, by decide, c1230, c1229⟩
  · exact fun _ => ⟨5, 100000250, by decide, by decide, by decide, c1096, c1095⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨17, 100000216, by decide, by decide, by decide, c1225, c1224⟩
  · exact fun _ => ⟨33333391, 95, by decide, by decide, by decide, c1310, c1309⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨3, 100000261, by decide, by decide, by decide, c1054, c1053⟩
private theorem block_100000270 (n : ℕ) (hl : 100000270 < n) (hu : n ≤ 100000285) :
    ¬ 3 ∣ n → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3*a+b ∧ (6*a*b+1).Prime ∧ (6*a*b-1).Prime := by
  interval_cases n
  · exact fun _ => ⟨1, 100000268, by decide, by decide, by decide, c1019, c1018⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨5, 100000258, by decide, by decide, by decide, c1098, c1097⟩
  · exact fun _ => ⟨33333399, 77, by decide, by decide, by decide, c1273, c1272⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333407, 55, by decide, by decide, by decide, c1232, c1231⟩
  · exact fun _ => ⟨33333425, 2, by decide, by decide, by decide, c999, c998⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨3, 100000270, by decide, by decide, by decide, c1056, c1055⟩
  · exact fun _ => ⟨33333426, 2, by decide, by decide, by decide, c1001, c1000⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333377, 151, by decide, by decide, by decide, c1379, c1378⟩
  · exact fun _ => ⟨33333400, 83, by decide, by decide, by decide, c1294, c1293⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨30, 100000195, by decide, by decide, by decide, c1302, c1301⟩
private theorem block_100000285 (n : ℕ) (hl : 100000285 < n) (hu : n ≤ 100000300) :
    ¬ 3 ∣ n → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3*a+b ∧ (6*a*b+1).Prime ∧ (6*a*b-1).Prime := by
  interval_cases n
  · exact fun _ => ⟨21, 100000223, by decide, by decide, by decide, c1243, c1242⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333371, 175, by decide, by decide, by decide, c1404, c1403⟩
  · exact fun _ => ⟨33333328, 305, by decide, by decide, by decide, c1447, c1446⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨11, 100000258, by decide, by decide, by decide, c1164, c1163⟩
  · exact fun _ => ⟨65, 100000097, by decide, by decide, by decide, c1416, c1415⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333423, 25, by decide, by decide, by decide, c1133, c1132⟩
  · exact fun _ => ⟨26, 100000217, by decide, by decide, by decide, c1277, c1276⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨39, 100000180, by decide, by decide, by decide, c1345, c1344⟩
  · exact fun _ => ⟨33333398, 104, by decide, by decide, by decide, c1324, c1323⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333420, 40, by decide, by decide, by decide, c1184, c1183⟩

/-- All 200 eligible inputs have twin witnesses. -/
theorem window (n : ℕ) (hl : 100000000 < n) (hu : n ≤ 100000300) :
    ¬ 3 ∣ n → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3*a+b ∧ (6*a*b+1).Prime ∧ (6*a*b-1).Prime := by
  by_cases h : n ≤ 100000015
  · exact block_100000000 n (by omega) h
  by_cases h : n ≤ 100000030
  · exact block_100000015 n (by omega) h
  by_cases h : n ≤ 100000045
  · exact block_100000030 n (by omega) h
  by_cases h : n ≤ 100000060
  · exact block_100000045 n (by omega) h
  by_cases h : n ≤ 100000075
  · exact block_100000060 n (by omega) h
  by_cases h : n ≤ 100000090
  · exact block_100000075 n (by omega) h
  by_cases h : n ≤ 100000105
  · exact block_100000090 n (by omega) h
  by_cases h : n ≤ 100000120
  · exact block_100000105 n (by omega) h
  by_cases h : n ≤ 100000135
  · exact block_100000120 n (by omega) h
  by_cases h : n ≤ 100000150
  · exact block_100000135 n (by omega) h
  by_cases h : n ≤ 100000165
  · exact block_100000150 n (by omega) h
  by_cases h : n ≤ 100000180
  · exact block_100000165 n (by omega) h
  by_cases h : n ≤ 100000195
  · exact block_100000180 n (by omega) h
  by_cases h : n ≤ 100000210
  · exact block_100000195 n (by omega) h
  by_cases h : n ≤ 100000225
  · exact block_100000210 n (by omega) h
  by_cases h : n ≤ 100000240
  · exact block_100000225 n (by omega) h
  by_cases h : n ≤ 100000255
  · exact block_100000240 n (by omega) h
  by_cases h : n ≤ 100000270
  · exact block_100000255 n (by omega) h
  by_cases h : n ≤ 100000285
  · exact block_100000270 n (by omega) h
  exact block_100000285 n (by omega) hu



end NonmultipleCertificates


private theorem smooth_divisor_count : (2375314713970007959756383472299865270890012548416000000 : ℕ).divisors.card = 14491975680 := by
  let fs : List (ℕ × ℕ) := [(2, 12), (5, 6), (7, 4), (11, 3), (13, 3), (17, 2), (19, 2), (23, 2), (29, 2), (31, 2), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1)]
  have he : 2375314713970007959756383472299865270890012548416000000 = (fs.map (fun f : ℕ × ℕ => f.1 ^ f.2)).prod := by decide
  rw [he, count_factors fs _ (by decide)]
  · decide
  · intro f hf
    have h : fs.all (fun g => decide g.1.Prime) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp h f hf)

/-- Exact disjoint coverage from twelve certified twin-prime pairs. -/
theorem certified_nonmultiples :
    let L : ℕ := 2375314713970007959756383472299865270890012548416000000
    let T : Finset ℕ := {4169, 25325, 47859, 51760, 69531, 72160, 82970, 83666, 85433, 90349, 97404, 98315}
    let S := (T ×ˢ L.divisors).image (fun z => 9*L*(z.1^2*(L/z.2))+z.2)
    S.card = 173903708160 ∧ ∀ n ∈ S, 100000300 < n ∧ ¬ 3 ∣ n ∧
      ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n=3*a+b ∧ (6*a*b+1).Prime ∧ (6*a*b-1).Prime := by
  intro L T S
  constructor
  · change ((T ×ˢ L.divisors).image _).card = _
    rw [modular_family_card L (by decide) T, show L.divisors.card = 14491975680 from smooth_divisor_count]
    have ht : T.card = 12 := by decide
    rw [ht]
  · exact fun _ hn => modular_family_witness L (by decide) (by decide) T NonmultipleCertificates.pairs_prime hn



/-- Count disjoint covered inputs without unfolding either of the large
divisor sets. The 200 short-interval inputs alternate between residues 2 and 1. -/
private theorem count_three_families (P Q : ℕ → Prop) (lift : ∀ n, Q n → P n)
    {A B : Finset ℕ}
    (hA : A.card = 43584805013 ∧ ∀ n ∈ A, 100000000 < n ∧ 3 ∣ n ∧ P n)
    (hB : B.card = 173903708160 ∧ ∀ n ∈ B, 100000300 < n ∧ ¬ 3 ∣ n ∧ Q n)
    (w : ∀ n, 100000000 < n → n ≤ 100000300 → ¬ 3 ∣ n → Q n) :
    ∃ S : Finset ℕ, S.card = 217488513373 ∧ ∀ n ∈ S, 100000000 < n ∧ P n := by
  let f (i : ℕ) := 100000001 + 3*(i/2) + 2*(i%2)
  let W := (Finset.range 200).image f
  have hW : W.card = 200 := by
    rw [show W = (Finset.range 200).image f from rfl, Finset.card_image_of_injOn, Finset.card_range]
    intro i _ j _ h
    dsimp [f] at h
    omega
  have hw {n : ℕ} (hn : n ∈ W) : 100000000 < n ∧ n ≤ 100000300 ∧ ¬ 3 ∣ n := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hn
    have := Finset.mem_range.mp hi
    dsimp [f]; omega
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun a ha hb => (hB.2 a hb).2.1 (hA.2 a ha).2.1
  have hWAB : Disjoint (A ∪ B) W := by
    apply Finset.disjoint_left.mpr
    intro n h hn
    obtain ha|hb := Finset.mem_union.mp h
    · exact (hw hn).2.2 (hA.2 n ha).2.1
    · exact (Nat.not_lt_of_ge (hw hn).2.1) (hB.2 n hb).1
  refine ⟨(A ∪ B) ∪ W, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hWAB, Finset.card_union_of_disjoint hAB, hA.1, hB.1, hW]
  · intro n hn
    rcases Finset.mem_union.mp hn with hab|hc
    · rcases Finset.mem_union.mp hab with ha|hb
      · exact ⟨(hA.2 n ha).1,(hA.2 n ha).2.2⟩
      · exact ⟨by have := (hB.2 n hb).1; omega,lift n (hB.2 n hb).2.2⟩
    · obtain ⟨hl,hu,h3⟩ := hw hc
      exact ⟨hl, lift n (w n hl hu h3)⟩

/-- Combined count for the original positive-summand twin-prime statement. -/
theorem certified_tail_inputs :
    ∃ S : Finset ℕ, S.card = 217488513373 ∧ ∀ n ∈ S, 100000000 < n ∧
      ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n=x+y ∧ (2*x*y+1).Prime ∧ (2*x*y-1).Prime := by
  apply count_three_families _ (fun n => ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n=3*a+b ∧
    (6*a*b+1).Prime ∧ (6*a*b-1).Prime) _ certified_family certified_nonmultiples
    NonmultipleCertificates.window
  rintro n ⟨a,b,ha,hb,he,hp,hm⟩
  have h : 2*(3*a)*b=6*a*b := by ring
  exact ⟨3*a,b,by omega,hb,he,h.symm ▸ hp,h.symm ▸ hm⟩

/-- At a sieving prime p ≥ 5, the exact number of excluded split residues is
the sum of the numbers of square roots of n²−2 and n²+2 in the residue field. -/
theorem excluded_residues {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (n : ZMod p) :
    ({a : ZMod p | 6*a*(n-3*a)=1 ∨ 6*a*(n-3*a) = -1}.toFinset.card : ℤ) =
      2 + quadraticChar (ZMod p) (n^2-2) + quadraticChar (ZMod p) (n^2+2) := by
  classical
  let f (a : ZMod p) := 6*a-n
  let S (c : ZMod p) := {x : ZMod p | x^2=c}.toFinset
  let A := {a : ZMod p | 6*a*(n-3*a)=1 ∨ 6*a*(n-3*a) = -1}.toFinset
  have hcast {k : ℕ} (hk : 0 < k) (hkp : k < p) : (k : ZMod p) ≠ 0 :=
    fun hz => (Nat.not_dvd_of_pos_of_lt hk hkp) ((ZMod.natCast_eq_zero_iff k p).mp hz)
  have h2 : (2 : ZMod p) ≠ 0 := hcast (k := 2) (by decide) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := hcast (k := 3) (by decide) (by omega)
  have h4 : (4 : ZMod p) ≠ 0 := hcast (k := 4) (by decide) (by omega)
  have h6 : (6 : ZMod p) ≠ 0 := by convert mul_ne_zero h2 h3 using 1; norm_num
  have hf : Function.Injective f := fun a b h => mul_left_cancel₀ h6 (sub_left_inj.mp h)
  have identity (a : ZMod p) : (f a)^2 = n^2-2*(6*a*(n-3*a)) := by dsimp [f]; ring
  have eqv (a : ZMod p) : a ∈ A ↔ f a ∈ S (n^2-2) ∪ S (n^2+2) := by
    simp only [A,S,Set.mem_toFinset,Set.mem_ofPred_eq,Finset.mem_union,identity]
    constructor
    · rintro (h|h)
      · left; rw [h]; ring
      · right; rw [h]; ring
    · rintro (h|h)
      · left; apply mul_left_cancel₀ h2; linear_combination -h
      · right; apply mul_left_cancel₀ h2; linear_combination -h
  have hs : A.image f = S (n^2-2) ∪ S (n^2+2) := by
    ext x
    constructor
    · rintro hx
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      exact (eqv a).mp ha
    · intro hx
      have he : f ((x+n)/6) = x := by dsimp [f]; field_simp; ring
      exact Finset.mem_image.mpr ⟨_,(eqv _).mpr (by rw [he]; exact hx), he⟩
  have hdis : Disjoint (S (n^2-2)) (S (n^2+2)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [S,Set.mem_toFinset,Set.mem_ofPred_eq] at ha hb
    apply h4
    linear_combination ha - hb
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have cnt (c : ZMod p) : ((S c).card : ℤ)=quadraticChar (ZMod p) c + 1 :=
    quadraticChar_card_sqrts hchar c
  change (A.card : ℤ) = _
  rw [← Finset.card_image_of_injective A hf, hs, Finset.card_union_of_disjoint hdis, Nat.cast_add, cnt, cnt]
  ring

/-- At least p−4 split residues survive every individual prime sieve p ≥ 5. -/
theorem local_sieve_bound {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (n : ZMod p) :
    p-4 ≤ {a : ZMod p | 6*a*(n-3*a) ≠ 1 ∧ 6*a*(n-3*a) ≠ -1}.toFinset.card := by
  classical
  let A := {a : ZMod p | 6*a*(n-3*a)=1 ∨ 6*a*(n-3*a) = -1}.toFinset
  have bound (x : ZMod p) : quadraticChar (ZMod p) x ≤ 1 := by
    rcases quadraticChar_isQuadratic (ZMod p) x with h|h|h <;> omega
  have hc := excluded_residues hp n
  have hcard : A.card ≤ 4 := by
    change (A.card : ℤ) = _ at hc
    have h₁ := bound (n^2-2)
    have h₂ := bound (n^2+2)
    omega
  have he : {a : ZMod p | 6*a*(n-3*a) ≠ 1 ∧ 6*a*(n-3*a) ≠ -1}.toFinset =
      Finset.univ \ A := by ext x; simp [A, not_or]
  rw [he, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card]
  omega


/-- A uniform lower bound for the number of positive splits left by any finite
set of sieving primes ≥ 5. All splits here have both summands positive. -/
theorem simultaneous_sieve (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p)
    (n : ℕ) (hn : 6*(∏ i : P, (i : ℕ)) ≤ n) :
    ∃ A : Finset ℕ, (∏ i : P, ((i : ℕ)-4)) ≤ A.card ∧
      ∀ a ∈ A, 0 < a ∧ 3*a < n ∧ ∀ p ∈ P,
        (6*a*(n-3*a) : ℕ) % p ≠ 1 % p ∧ (6*a*(n-3*a)+1 : ℕ) % p ≠ 0 := by
  classical
  let instPrime (i : P) : Fact (Nat.Prime i.val) := ⟨(hP i i.property).1⟩
  let M := ∏ i : P, (i : ℕ)
  have hM : 0 < M := Finset.prod_pos fun i _ => (hP i i.property).1.pos
  let good (i : P) := {x : ZMod i.val | 6*x*((n : ZMod i.val)-3*x) ≠ 1 ∧
      6*x*((n : ZMod i.val)-3*x) ≠ -1}.toFinset
  let V := Fintype.piFinset good
  have hz (i : P) (_ : i ∈ (Finset.univ : Finset P)) : i.val ≠ 0 := (hP i i.property).1.ne_zero
  have hcop : Set.Pairwise (↑(Finset.univ : Finset P) : Set P) (fun (i j : P) => i.val.Coprime j.val) := by
    intro i _ j _ hij
    exact (Nat.coprime_primes (hP i i.property).1 (hP j j.property).1).mpr (mt Subtype.ext hij)
  let lift (f : ∀ i : P, ZMod i.val) :=
    Nat.chineseRemainderOfFinset (fun i => (f i).val) Subtype.val Finset.univ hz hcop
  have hcast (f : ∀ i : P, ZMod i.val) (i : P) : ((M+(lift f).val : ℕ) : ZMod i.val)=f i := by
    have hd : i.val ∣ M := Finset.dvd_prod_of_mem (fun j : P => j.val) (Finset.mem_univ i)
    have hr := (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((lift f).property i (Finset.mem_univ i))
    rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff ..).mpr hd, zero_add, hr, ZMod.natCast_zmod_val]
  let enc (f : ∀ i : P, ZMod i.val) := M+(lift f).val
  have hinj : Function.Injective enc := by
    intro f g he
    funext i
    rw [← hcast f i, ← hcast g i]
    exact congrArg (fun a : ℕ => (a : ZMod i.val)) he
  refine ⟨V.image enc, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Fintype.card_piFinset]
    exact Finset.prod_le_prod' fun i _ => local_sieve_bound (hP i i.property).2 (n : ZMod i.val)
  · intro a ha
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp ha
    have hlo : M ≤ enc f := Nat.le_add_right _ _
    have hlt : (lift f).val < M := Nat.chineseRemainderOfFinset_lt_prod _ _ hz hcop
    have hup : 3*enc f < n := by dsimp [enc]; change 6*M ≤ n at hn; omega
    refine ⟨by omega,hup,?_⟩
    intro p hp
    let i : P := ⟨p,hp⟩
    have hc : (enc f : ZMod p) = f i := hcast f i
    have hg := Fintype.mem_piFinset.mp hf i
    have hgf : 6*f i*((n : ZMod p)-3*f i) ≠ 1 ∧ 6*f i*((n : ZMod p)-3*f i) ≠ -1 := by
      simpa only [good, Set.mem_toFinset, Set.mem_ofPred_eq] using hg
    have hval : ((6*enc f*(n-3*enc f) : ℕ) : ZMod p) = 6*f i*((n : ZMod p)-3*f i) := by
      push_cast [Nat.cast_sub (by omega : 3*enc f ≤ n)]
      rw [hc]
    constructor
    · intro hb
      have he := (ZMod.natCast_eq_natCast_iff' _ _ p).mpr hb
      rw [hval, Nat.cast_one] at he
      exact hgf.1 he
    · intro hb
      have hd := Nat.dvd_iff_mod_eq_zero.mpr hb
      have he := (ZMod.natCast_eq_zero_iff _ p).mpr hd
      rw [Nat.cast_add, hval, Nat.cast_one] at he
      exact hgf.2 (eq_neg_of_add_eq_zero_left he)

/-- Between D=2^j and 2D the product of the primes divides (2D choose D).
Taking powers of 2 bounds the number of these primes. -/
theorem dyadic_prime_count (j : ℕ) :
    j * (((Finset.Ioc (2^j) (2*2^j)).filter Nat.Prime).card) ≤ 2*2^j := by
  let D := 2^j
  let P := (Finset.Ioc D (2*D)).filter Nat.Prime
  have hprod : (∏ p ∈ P, p) ∣ (D+D).choose D := by
    apply Finset.prod_primes_dvd
    · intro p hp; exact (Finset.mem_filter.mp hp).2.prime
    · intro p hp
      obtain ⟨hi,hp'⟩ := Finset.mem_filter.mp hp
      obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hi
      exact hp'.dvd_choose_add hl hl (by omega)
  have bound : D^P.card ≤ ∏ p ∈ P, p :=
    Finset.pow_card_le_prod P _ _ (fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1.le)
  apply (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp
  change 2^(j*P.card) ≤ 2^(2*D)
  rw [pow_mul]
  exact bound.trans ((Nat.le_of_dvd (Nat.choose_pos (Nat.le_add_left D D)) hprod).trans
    (by simpa only [two_mul] using Nat.choose_le_two_pow (D+D) D))

/-- Bound hits in an initial interval by cutting it into blocks of length D.
The residues of M*(t+1) are distinct within each block. -/
private theorem progression_hits {p : ℕ} [Fact p.Prime] (M X D K : ℕ)
    (hpM : ¬ p ∣ M) (hD : 0 < D) (hDp : D ≤ p) (hX : X ≤ K*D) (S : Finset (ZMod p)) :
    ((Finset.range X).filter (fun t => ((M*(t+1) : ℕ) : ZMod p) ∈ S)).card ≤ K*S.card := by
  classical
  let block (j : ℕ) := (Finset.range D).filter
    (fun i => ((M*(j*D+i+1) : ℕ) : ZMod p) ∈ S)
  have hM : (M : ZMod p) ≠ 0 := fun h => hpM ((ZMod.natCast_eq_zero_iff M p).mp h)
  have hc (j : ℕ) : (block j).card ≤ S.card := by
    apply Finset.card_le_card_of_injOn (fun i => ((M*(j*D+i+1) : ℕ) : ZMod p))
    · intro i hi; exact (Finset.mem_filter.mp hi).2
    · intro a ha b hb he
      change ((M*(j*D+a+1) : ℕ) : ZMod p) = ((M*(j*D+b+1) : ℕ) : ZMod p) at he
      push_cast at he
      have eq := add_left_cancel (add_right_cancel (mul_left_cancel₀ hM he))
      have hab := (ZMod.natCast_eq_natCast_iff' a b p).mp eq
      have lt (i : ℕ) (hi : i ∈ block j) : i < p :=
        (Finset.mem_range.mp (Finset.mem_filter.mp hi).1).trans_le hDp
      simpa [Nat.mod_eq_of_lt (lt a ha), Nat.mod_eq_of_lt (lt b hb)] using hab
  let covered := (Finset.range K).biUnion (fun j => (block j).image (fun i => j*D+i))
  have sub : (Finset.range X).filter (fun t => ((M*(t+1) : ℕ) : ZMod p) ∈ S) ⊆ covered := by
    intro t ht
    obtain ⟨hr,hv⟩ := Finset.mem_filter.mp ht
    have hlt := Finset.mem_range.mp hr
    have he : t/D*D+t%D=t := Nat.div_add_mod' t D
    refine Finset.mem_biUnion.mpr ⟨t/D, Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hD).mpr (by omega)), ?_⟩
    exact Finset.mem_image.mpr ⟨t%D, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt _ hD), by simpa only [he] using hv⟩, he⟩
  apply (Finset.card_le_card sub).trans
  simpa only [Finset.card_range] using
    Finset.card_biUnion_le_card_mul (Finset.range K) (fun j => (block j).image (fun i => j*D+i))
      S.card (fun j _ => Finset.card_image_le.trans (hc j))

/-- At most four residue classes of the split variable can be forbidden at a prime. -/
private theorem bad_card {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (n : ℕ) :
    {x : ZMod p | 6*x*((n : ZMod p)-3*x)=1 ∨ 6*x*((n : ZMod p)-3*x) = -1}.toFinset.card ≤ 4 := by
  have hc := excluded_residues hp (n : ZMod p)
  have bound (x : ZMod p) : quadraticChar (ZMod p) x ≤ 1 := by
    rcases quadraticChar_isQuadratic (ZMod p) x with h|h|h <;> omega
  have h₁ := bound ((n : ZMod p)^2-2)
  have h₂ := bound ((n : ZMod p)^2+2)
  omega

/-- Presieve the multiples of M. Each further prime removes at most four
residues per block. The surplus counts distinct surviving splits. -/
theorem presieved_progression_count (n M X z : ℕ) (P : Finset ℕ)
    (hM : 0 < M) (hroom : 3*M*X < n)
    (hsmall : ∀ p, p.Prime → p ≤ z → p ∣ 6*M ∨ p ∈ P)
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p ∧ ¬ p ∣ M) :
    ∃ A : Finset ℕ, X ≤ A.card + ∑ p ∈ P, 4*((X+p-1)/p) ∧
      ∀ a ∈ A, 0 < a ∧ 3*a < n ∧ a ≤ M*X ∧ ∀ p, p.Prime → p ≤ z →
        ¬ p ∣ 6*a*(n-3*a)-1 ∧ ¬ p ∣ 6*a*(n-3*a)+1 := by
  classical
  let bad (p t : ℕ) :=
    let x : ZMod p := (M*(t+1) : ℕ)
    6*x*((n : ZMod p)-3*x)=1 ∨ 6*x*((n : ZMod p)-3*x) = -1
  let hits (p : ℕ) := (Finset.range X).filter (bad p)
  have bound (p : ℕ) (hp : p ∈ P) : (hits p).card ≤ 4*((X+p-1)/p) := by
    obtain ⟨hprime,h5,hm⟩ := hP p hp
    let inst : Fact p.Prime := ⟨hprime⟩
    let S := {x : ZMod p | 6*x*((n : ZMod p)-3*x)=1 ∨ 6*x*((n : ZMod p)-3*x) = -1}.toFinset
    let K := (X+p-1)/p
    have hcap : X ≤ K*p := by
      have h := Nat.mod_add_div (X+p-1) p
      have := Nat.mod_lt (X+p-1) hprime.pos
      dsimp [K]; rw [Nat.mul_comm _ p]; omega
    have hb := progression_hits M X p K hm hprime.pos le_rfl hcap S
    have eq : hits p = (Finset.range X).filter (fun t => ((M*(t+1):ℕ) : ZMod p) ∈ S) := by
      ext; simp [hits,bad,S]
    rw [eq]
    exact hb.trans (by simpa only [Nat.mul_comm K] using Nat.mul_le_mul_left K (bad_card h5 n))
  let T := Finset.range X \ P.biUnion hits
  let f (t : ℕ) := M*(t+1)
  have hinj : Function.Injective f := by
    intro t u he
    exact Nat.succ_inj.mp (Nat.eq_of_mul_eq_mul_left hM he)
  refine ⟨T.image f, ?_, ?_⟩
  · have hbad := Finset.card_biUnion_le.trans (Finset.sum_le_sum bound)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_sdiff_of_subset, Finset.card_range]
    · omega
    · intro t ht
      obtain ⟨p,_,h⟩ := Finset.mem_biUnion.mp ht
      exact (Finset.mem_filter.mp h).1
  intro u hu
  obtain ⟨t,hgood,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨ht,htgood⟩ := Finset.mem_sdiff.mp hgood
  have htx := Finset.mem_range.mp ht
  let a := M*(t+1)
  have ha : 0 < a := Nat.mul_pos hM (by omega)
  have haX : a ≤ M*X := Nat.mul_le_mul_left M (by omega)
  have hlt : 3*a < n := by rw [Nat.mul_assoc] at hroom; omega
  let b := n-3*a
  have hb : 0 < b := by dsimp [b]; omega
  refine ⟨ha,hlt,haX,?_⟩
  intro p hp hpz
  let inst : Fact p.Prime := ⟨hp⟩
  let v := 6*a*b
  have hpos : 0 < v := by dsimp [v]; positivity
  have safe : (v : ZMod p) ≠ 1 ∧ (v : ZMod p) ≠ -1 := by
    rcases hsmall p hp hpz with hd | hmem
    · have hv : p ∣ v := by
        have he : v=(6*M)*((t+1)*b) := by dsimp [v,a]; ring
        rw [he]; exact dvd_mul_of_dvd_left hd _
      rw [(ZMod.natCast_eq_zero_iff ..).mpr hv]
      simp
    · have hg : ¬ bad p t := fun h => htgood (Finset.mem_biUnion.mpr
          ⟨p,hmem,Finset.mem_filter.mpr ⟨ht,h⟩⟩)
      change ¬ (6*(a : ZMod p)*((n : ZMod p)-3*a)=1 ∨ 6*(a : ZMod p)*((n : ZMod p)-3*a) = -1) at hg
      have he : (v : ZMod p) = 6*(a : ZMod p)*((n : ZMod p)-3*a) := by
        dsimp [v,b]; push_cast [Nat.cast_sub hlt.le]; rfl
      rw [he]; exact not_or.mp hg
  change ¬ p ∣ v-1 ∧ ¬ p ∣ v+1
  constructor
  · intro h
    have he := (ZMod.natCast_eq_zero_iff _ p).mpr h
    rw [Nat.cast_sub (by omega), Nat.cast_one, sub_eq_zero] at he
    exact safe.1 he
  · intro h
    have he := (ZMod.natCast_eq_zero_iff _ p).mpr h
    rw [Nat.cast_add, Nat.cast_one] at he
    exact safe.2 (eq_neg_of_add_eq_zero_left he)

/-- Sum the error budgets for dyadic prime intervals. A prime in (2^j,2^(j+1)]
meets at most 2^(J-j) blocks when the progression has length 2^J. -/
private theorem dyadic_budget (r s J : ℕ) (hJ : r+s ≤ J) :
    r*(∑ p ∈ (Finset.Ioc (2^r) (2^(r+s))).filter Nat.Prime, 4*((2^J+p-1)/p)) ≤
      8*s*2^J := by
  induction s with
  | zero => simp
  | succ s ih =>
    let j := r+s
    let D := 2^j
    let K := 2^(J-j)
    let P := (Finset.Ioc D (2*D)).filter Nat.Prime
    have hj : j ≤ J := by dsimp [j]; omega
    have he : D*K = 2^J := by dsimp [D,K]; rw [← pow_add, Nat.add_sub_of_le hj]
    have hD : 0 < D := by dsimp [D]; positivity
    have loc (p : ℕ) (hp : p ∈ P) : 4*((2^J+p-1)/p) ≤ 4*K := by
      have hlt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
      have hpos : 0 < p := by omega
      apply Nat.mul_le_mul_left
      apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul hpos).mpr
      have hprod := Nat.mul_le_mul_right K hlt.le
      rw [he, Nat.mul_comm p K] at hprod
      rw [Nat.succ_mul]; omega
    have localSum : r*(∑ p ∈ P, 4*((2^J+p-1)/p)) ≤ 8*2^J := by
      have hc : r*P.card ≤ 2*D :=
        (Nat.mul_le_mul_right P.card (show r ≤ j by dsimp [j]; omega)).trans (dyadic_prime_count j)
      calc
        _ ≤ r*(∑ _p ∈ P, 4*K) := Nat.mul_le_mul_left _ (Finset.sum_le_sum loc)
        _ = (r*P.card)*(4*K) := by simp [Nat.mul_assoc]
        _ ≤ (2*D)*(4*K) := Nat.mul_le_mul_right _ hc
        _ = _ := by rw [← he]; ring
    have hu : 2^(r+(s+1)) = 2*D := by dsimp [D,j]; rw [← Nat.add_assoc, pow_succ, Nat.mul_comm]
    have hi := ih (by omega)
    rw [hu, ← Finset.Ioc_union_Ioc_eq_Ioc
      (show 2^r ≤ D from Nat.pow_le_pow_right (by decide) (Nat.le_add_right r s)) (by omega : D ≤ 2*D),
      Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter
        (Finset.Ioc_disjoint_Ioc_of_le (le_refl D))), Nat.mul_add]
    change r*(∑ p ∈ (Finset.Ioc (2^r) (2^(r+s))).filter Nat.Prime, 4*((2^J+p-1)/p)) +
      r*(∑ p ∈ P, 4*((2^J+p-1)/p)) ≤ 8*(s+1)*2^J
    nlinarith only [hi,localSum]

/-- The sieve reaches 2^(r+s) with only the primes through 2^r in its modulus.
The total contribution of all s further dyadic bands is strictly below one full
progression when 8s < r. -/
theorem sieve_beyond_primorial (n r s : ℕ) (hr : 2 ≤ r) (hs : 8*s < r)
    (hroom : 3*primorial (2^r)*2^(r+s) < n) :
    ∃ A : Finset ℕ, (r-8*s)*2^(r+s) ≤ r*A.card ∧
      ∀ a ∈ A, 0 < a ∧ 3*a < n ∧ a ≤ primorial (2^r)*2^(r+s) ∧ ∀ p, p.Prime → p ≤ 2^(r+s) →
        ¬ p ∣ 6*a*(n-3*a)-1 ∧ ¬ p ∣ 6*a*(n-3*a)+1 := by
  let B := 2^r
  let X := 2^(r+s)
  let P := (Finset.Ioc B X).filter Nat.Prime
  have hsmall (p : ℕ) (hp : p.Prime) (hz : p ≤ X) : p ∣ 6*primorial B ∨ p ∈ P := by
    by_cases h : p ≤ B
    · exact Or.inl (dvd_mul_of_dvd_right (hp.dvd_primorial_iff.mpr h) _)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega,hz⟩,hp⟩)
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ 5 ≤ p ∧ ¬ p ∣ primorial B := by
    obtain ⟨hrange,hprime⟩ := Finset.mem_filter.mp hp
    have hlo := (Finset.mem_Ioc.mp hrange).1
    have hB : 4 ≤ B := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hr
    exact ⟨hprime,by omega,fun h => (Nat.not_le_of_gt hlo) (hprime.dvd_primorial_iff.mp h)⟩
  obtain ⟨A,hcount,hw⟩ := presieved_progression_count n (primorial B) X X P (primorial_pos _) hroom hsmall hP
  refine ⟨A,?_,hw⟩
  have hsum := dyadic_budget r s (r+s) le_rfl
  change r*(∑ p ∈ P, 4*((X+p-1)/p)) ≤ 8*s*X at hsum
  have hmul := Nat.mul_le_mul_left r hcount
  rw [Nat.mul_add] at hmul
  have he : (r-8*s)*X + (8*s)*X = r*X := by rw [← Nat.add_mul, Nat.sub_add_cancel hs.le]
  change (r-8*s)*X ≤ r*A.card
  omega

/-- The small-input floor of the growing bound. The 360 multiples of 85085
are presieved through 17, and the seven remaining primes remove at most 352. -/
private theorem sieve_through_46 (n : ℕ) (hn : 100000000 < n) :
    ∃ A : Finset ℕ, 8 ≤ A.card ∧ ∀ a ∈ A, 0 < a ∧ 3*a < n ∧ ∀ p, p.Prime → p ≤ 46 →
      ¬ p ∣ 6*a*(n-3*a)-1 ∧ ¬ p ∣ 6*a*(n-3*a)+1 := by
  let P : Finset ℕ := {19,23,29,31,37,41,43}
  have hsmall (p : ℕ) (hp : p.Prime) (hl : p ≤ 46) : p ∣ 6*85085 ∨ p ∈ P := by
    have h : ∀ p ∈ Finset.range 47, p.Prime → p ∣ 6*85085 ∨ p ∈ P := by decide
    exact h p (Finset.mem_range.mpr (by omega)) hp
  obtain ⟨A,hc,hw⟩ := presieved_progression_count n 85085 360 46 P (by decide) (by omega) hsmall (by decide)
  have hs : (∑ p ∈ P, 4*((360+p-1)/p)) = 352 := by decide
  rw [hs] at hc
  refine ⟨A,by omega,?_⟩
  intro a ha
  obtain ⟨h₁,h₂,_,h₃⟩ := hw a ha
  exact ⟨h₁,h₂,h₃⟩

private theorem eight_of_surplus {r s c : ℕ} (hr : 6 ≤ r) (hs : 8*s < r)
    (hc : (r-8*s)*2^(r+s) ≤ r*c) : 8 ≤ c := by
  have dbl (k : ℕ) (hk : 6 ≤ k) : 8*k ≤ 2^k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ]; omega
  have hz := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (Nat.le_add_right r s)
  have hcoef := Nat.le_mul_of_pos_left (2^(r+s)) (by omega : 0 < r-8*s)
  have hcard : 8*r ≤ r*c := (dbl r hr).trans (hz.trans (hcoef.trans hc))
  exact Nat.le_of_mul_le_mul_left (by simpa only [Nat.mul_comm 8 r] using hcard) (by omega : 0 < r)

/-- An input-dependent cutoff for simultaneous roughness. The parameter r is
the floor of the base-two logarithm of one quarter of the binary logarithm of n. -/
theorem growing_cutoff (n : ℕ) (hn : 100000000 < n) :
    let r := Nat.log 2 (Nat.log 2 n / 4)
    let z := max 46 (2^(r+(r-1)/8))
    ∃ A : Finset ℕ, 8 ≤ A.card ∧ ∀ a ∈ A, 0 < a ∧ 3*a < n ∧ ∀ p, p.Prime → p ≤ z →
      ¬ p ∣ 6*a*(n-3*a)-1 ∧ ¬ p ∣ 6*a*(n-3*a)+1 := by
  let L := Nat.log 2 n
  let r := Nat.log 2 (L/4)
  let B := 2^r
  let s := (r-1)/8
  have hL : 16 ≤ L := (Nat.le_log_iff_pow_le (by decide) (by omega : n ≠ 0)).mpr (by omega)
  have hr : 2 ≤ r := (Nat.le_log_iff_pow_le (by decide) (by omega : L/4 ≠ 0)).mpr (by omega)
  have hB : B ≤ L/4 := Nat.pow_log_le_self 2 (by omega)
  have hs : 8*s < r := by dsimp [s]; omega
  have hb : r < B := Nat.lt_two_pow_self
  have hexp : 2+2*B+(r+s) ≤ L := by omega
  have hsize : 3*primorial B*2^(r+s) < n := by
    calc
      _ ≤ 3*4^B*2^(r+s) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (primorial_le_four_pow _))
      _ < 4*4^B*2^(r+s) := by gcongr; norm_num
      _ = 2^(2+2*B+(r+s)) := by rw [pow_add 2 (2+2*B), pow_add 2 2 (2*B), pow_mul 2 2 B]; rfl
      _ ≤ 2^L := Nat.pow_le_pow_right (by decide) hexp
      _ ≤ n := Nat.pow_log_le_self 2 (by omega)
  change ∃ A : Finset ℕ, 8 ≤ A.card ∧ ∀ a ∈ A, 0 < a ∧ 3*a < n ∧ ∀ p, p.Prime →
    p ≤ max 46 (2^(r+s)) → ¬ p ∣ 6*a*(n-3*a)-1 ∧ ¬ p ∣ 6*a*(n-3*a)+1
  rcases le_total 46 (2^(r+s)) with h|h
  · rw [max_eq_right h]
    obtain ⟨A,hc,hw⟩ := sieve_beyond_primorial n r s hr hs hsize
    have hr6 : 6 ≤ r := by
      by_contra! hsmall
      have h0 : s=0 := by dsimp [s]; omega
      have hh := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show r ≤ 5 by omega)
      rw [h0,Nat.add_zero] at h; omega
    refine ⟨A,eight_of_surplus hr6 hs hc,?_⟩
    intro a ha
    obtain ⟨h₁,h₂,_,h₃⟩ := hw a ha
    exact ⟨h₁,h₂,h₃⟩
  · rw [max_eq_left h]; exact sieve_through_46 n hn

/-- A common integer rate bound for both choices of the summand size. -/
theorem parameterized_cutoff_rate (L k : ℕ) (hk : 0 < k) :
    let r := Nat.log 2 (L/(4*k))
    let z := 2^(r+(r-1)/8)
    L^9 ≤ 2^35*k^9*z^8 := by
  intro r z
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (L/(4*k))
  have hh := (Nat.div_lt_iff_lt_mul (by omega : 0 < 4*k)).mp h
  change L < 2^(r+1)*(4*k) at hh
  have hB : L ≤ k*(8*2^r) := hh.le.trans (by rw [pow_succ]; ring_nf; rfl)
  have he : 3*9+r*9 ≤ 35+(r+(r-1)/8)*8 := by omega
  have hpow : (8*2^r)^9 ≤ 2^35*z^8 := calc
    _ = 2^(3*9+r*9) := by rw [mul_pow, pow_add, pow_mul, pow_mul]; rfl
    _ ≤ 2^(35+(r+(r-1)/8)*8) := Nat.pow_le_pow_right (by decide) he
    _ = _ := by rw [pow_add, pow_mul]
  calc
    _ ≤ (k*(8*2^r))^9 := Nat.pow_le_pow_left hB _
    _ = k^9*(8*2^r)^9 := mul_pow ..
    _ ≤ k^9*(2^35*z^8) := Nat.mul_le_mul_left _ hpow
    _ = _ := by ring

/-- The cutoff in growing_cutoff is at least (floor(log₂ n))^(9/8) / 2^(35/8). -/
theorem cutoff_rate (n : ℕ) :
    let L := Nat.log 2 n
    let r := Nat.log 2 (L/4)
    let z := max 46 (2^(r+(r-1)/8))
    L^9 ≤ 2^35*z^8 := by
  intro L r z
  have h := parameterized_cutoff_rate L 1 (by decide)
  simp only [mul_one, one_pow] at h
  exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_max_right ..) 8))

/-- Allow any fixed k ≥ 1. Keeping the first original summand 3a below
the kth root of n still permits a cutoff of order (log n)^(9/8). -/
theorem short_summand_sieve (n k : ℕ) (hk : 0 < k) (hn : 256*k ≤ Nat.log 2 n) :
    let r := Nat.log 2 (Nat.log 2 n / (4*k))
    let z := 2^(r+(r-1)/8)
    ∃ A : Finset ℕ, 8 ≤ A.card ∧ ∀ a ∈ A, 0 < a ∧ 3*a < n ∧ (3*a)^k < n ∧
      ∀ p, p.Prime → p ≤ z → ¬ p ∣ 6*a*(n-3*a)-1 ∧ ¬ p ∣ 6*a*(n-3*a)+1 := by
  intro r z
  let B := 2^r
  let s := (r-1)/8
  let L := Nat.log 2 n
  have h4 : 0 < 4*k := by omega
  have hlarge : 64 ≤ L/(4*k) := (Nat.le_div_iff_mul_le h4).mpr (by dsimp [L]; omega)
  have hr : 6 ≤ r := (Nat.le_log_iff_pow_le (by decide) (by omega : L/(4*k) ≠ 0)).mpr hlarge
  have hB : B ≤ L/(4*k) := Nat.pow_log_le_self 2 (by omega : L/(4*k) ≠ 0)
  have hBL := (Nat.le_div_iff_mul_le h4).mp hB
  have hpow : (4*B)*k ≤ L := by simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hBL
  have hs : 8*s < r := by dsimp [s]; omega
  have hb : r < B := Nat.lt_two_pow_self
  have hexp : 2+2*B+(r+s) ≤ 4*B := by omega
  have hcap : 3*primorial B*z < 2^(4*B) := by
    calc
      _ ≤ 3*4^B*z := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (primorial_le_four_pow _))
      _ < 4*4^B*z := by dsimp [z]; gcongr; norm_num
      _ = 2^(2+2*B+(r+s)) := by rw [pow_add 2 (2+2*B), pow_add 2 2 (2*B), pow_mul 2 2 B]; rfl
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hexp
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn; omega
  have hp : (3*primorial B*z)^k < n := calc
    _ < (2^(4*B))^k := Nat.pow_lt_pow_left hcap (by omega)
    _ = 2^((4*B)*k) := (pow_mul ..).symm
    _ ≤ 2^L := Nat.pow_le_pow_right (by decide) hpow
    _ ≤ n := Nat.pow_log_le_self _ hn0
  have hroom : 3*primorial B*z < n := (Nat.le_self_pow hk.ne' _).trans_lt hp
  obtain ⟨A,hc,hw⟩ := sieve_beyond_primorial n r s (by omega) hs hroom
  refine ⟨A,eight_of_surplus hr hs hc,?_⟩
  intro a ha
  obtain ⟨ha,hlt,hshort,hrough⟩ := hw a ha
  have he : 3*a ≤ 3*primorial B*z := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hshort
  exact ⟨ha,hlt,(Nat.pow_le_pow_left he _).trans_lt hp,hrough⟩

/-- If one of the two sifted candidates is composite, it has a prime factor
strictly above z whose 2k-th power is at most 3^k n^(k+1). -/
theorem residual_factor {n a k z v : ℕ} (ha : 0 < a) (hb : 3*a < n) (hshort : (3*a)^k < n)
    (hv : v = 6*a*(n-3*a)-1 ∨ v = 6*a*(n-3*a)+1)
    (hsift : ∀ p, p.Prime → p ≤ z → ¬ p ∣ v) (hc : ¬ v.Prime) :
    ∃ p, p.Prime ∧ p ∣ v ∧ z < p ∧ p^(2*k) ≤ 3^k*n^(k+1) := by
  let x := 3*a
  have hx : 0 < x := by dsimp [x]; omega
  have hp := Nat.mul_pos hx (show 0 < n-3*a by omega)
  have hm : 6*a*(n-3*a)=2*(x*(n-3*a)) := by dsimp [x]; ring
  have hlow : 1 < v := by
    have h3 : 3 ≤ x*(n-3*a) :=
      (show 3 ≤ x by dsimp [x]; omega).trans (Nat.le_mul_of_pos_right _ (by omega))
    rcases hv with h|h <;> omega
  have hle := Nat.mul_le_mul_left x (Nat.sub_le n (3*a))
  have hxn := Nat.mul_pos hx (show 0 < n by omega)
  have hupper : v ≤ 3*(x*n) := by rcases hv with h|h <;> omega
  have hp' := Nat.minFac_prime (by omega : v ≠ 1)
  have hd := Nat.minFac_dvd v
  refine ⟨v.minFac,hp',hd,by by_contra! h; exact hsift _ hp' h hd,?_⟩
  calc
    v.minFac^(2*k) = (v.minFac^2)^k := pow_mul ..
    _ ≤ (3*(x*n))^k := Nat.pow_le_pow_left ((Nat.minFac_sq_le_self (by omega) hc).trans hupper) _
    _ = 3^k*(x^k*n^k) := by simp only [mul_pow]
    _ ≤ 3^k*(n*n^k) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hshort.le)
    _ = _ := by rw [pow_succ']

namespace PowerSieve
open Finset
open Real (log exp)
open scoped ArithmeticFunction

private theorem count_log (n : ℕ) :
    ∑ a ∈ Ioc 0 n, log a =
      ∑ d ∈ Ioc 0 n, ↑(n/d) * ArithmeticFunction.vonMangoldt d := by
  have h (a : ℕ) (ha : a ∈ Ioc 0 n) : log a =
      ∑ d ∈ Ioc 0 n, if d ∣ a then ArithmeticFunction.vonMangoldt d else 0 := by
    rw [← sum_filter, ← ArithmeticFunction.vonMangoldt_sum]
    congr 1
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Ioc]
    obtain ⟨ha,han⟩ := mem_Ioc.mp ha
    constructor
    · rintro ⟨hd,_⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd ha,(Nat.le_of_dvd ha hd).trans han⟩,hd⟩
    · rintro ⟨_,hd⟩; exact ⟨hd,ha.ne'⟩
  rw [sum_congr rfl h, sum_comm]
  refine sum_congr rfl (fun d _ => ?_)
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have he : (Ioc 0 n).filter (d ∣ ·) = (range n.succ).filter fun k => k ≠ 0 ∧ d ∣ k := by
    ext k; simp only [mem_filter, mem_Ioc, mem_range]; omega
  rw [he, Nat.card_multiples']

private theorem sum_log_bounds (n : ℕ) (hn : 1 ≤ n) :
    n*log n - n + 1 ≤ ∑ a ∈ Ioc 0 n, log a ∧
    ∑ a ∈ Ioc 0 n, log a ≤ n*log n - n + 1 + log n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hq : (0:ℝ) < (n+1)/(n:ℝ) := by positivity
    have h₁ := Real.log_le_sub_one_of_pos hq
    have h₂ := Real.one_sub_inv_le_log_of_pos hq
    rw [Real.log_div (by positivity) hn'.ne'] at h₁ h₂
    rw [inv_div] at h₂
    have hu : (n:ℝ)*(log (n+1) - log n) ≤ 1 := by
      apply (mul_le_mul_of_nonneg_left h₁ hn'.le).trans; field_simp; linarith
    have hl : 1 ≤ ((n:ℝ)+1)*(log (n+1) - log n) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left h₂ (by positivity)); field_simp; linarith
    rw [show Ioc 0 (n+1)=insert (n+1) (Ioc 0 n) by ext; simp; omega,
      sum_insert (by simp)]
    push_cast
    constructor <;> linarith

private theorem log_upper (x : ℝ) (hx : 256 ≤ x) :
    log x ≤ 3/8 * Real.sqrt x := by
  have hs : 16 ≤ Real.sqrt x := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hx0 : 0 < Real.sqrt x := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hx0 (by norm_num : (0:ℝ)<16))
  have hl : log 16 ≤ 14/5 := by
    rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow]
    push_cast; linarith [Real.log_two_lt_d9]
  rw [Real.log_div hx0.ne' (by norm_num), Real.log_sqrt (by linarith)] at h
  linarith

private theorem psi_sharp (n : ℕ) (hn : 256 ≤ n) :
    Chebyshev.psi n ≤ 161/100 * n := by
  have hn' : (256:ℝ) ≤ n := by exact_mod_cast hn
  have hlog := log_upper (n:ℝ) hn'
  have hsq := Real.sq_sqrt (Nat.cast_nonneg n)
  have hs : (16:ℝ) ≤ Real.sqrt n :=
    (Real.le_sqrt (by norm_num) (Nat.cast_nonneg n)).mpr (by linarith)
  have h4 : log 4 ≤ 139/100 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
  let P := Nat.primesLE n
  let R := P.filter fun p => p^2 ≤ n
  have hcard : R.card ≤ Nat.sqrt n / 2 + 1 := by
    rw [←card_range (Nat.sqrt n / 2 + 1)]
    apply card_le_card_of_injOn (fun p : ℕ => (p-1)/2)
    · intro p h
      have hle : p ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by simpa [pow_two] using (mem_filter.mp h).2)
      change (p-1)/2 ∈ range (Nat.sqrt n / 2 + 1)
      rw [mem_range]; omega
    · intro p hp q hq he
      have hp' := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
      have hq' := Nat.prime_of_mem_primesLE (mem_filter.mp hq).1
      change (p-1)/2=(q-1)/2 at he
      have hp2 := hp'.two_le
      have hq2 := hq'.two_le
      have hop := hp'.eq_two_or_odd
      have hoq := hq'.eq_two_or_odd
      omega
  have hcard' : (R.card:ℝ) ≤ 9/16 * Real.sqrt n := by
    have hle : (Nat.sqrt n:ℝ) ≤ Real.sqrt n := by
      apply (Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr
      exact_mod_cast (by simpa [pow_two] using Nat.sqrt_le n : Nat.sqrt n ^ 2 ≤ n)
    have hbound : 2*(R.card:ℝ) ≤ (Nat.sqrt n:ℝ)+2 :=
      by exact_mod_cast (show 2*R.card ≤ Nat.sqrt n + 2 by omega)
    linarith
  have hstep : Chebyshev.psi n ≤ Chebyshev.theta n + R.card*log n := by
    rw [Chebyshev.psi_eq_sum_mul_log_prime, Chebyshev.theta_eq_sum_primesLE_log]
    have hr : (R.card:ℝ)*log n = ∑ p ∈ P, if p^2 ≤ n then log n else 0 := by
      rw [←sum_filter,sum_const,nsmul_eq_mul]
    rw [hr,←sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    have hpr := Nat.prime_of_mem_primesLE hp
    have hp0 : (0:ℝ) < p := by exact_mod_cast hpr.pos
    have hlogp := Real.log_natCast_nonneg p
    split
    · have h := Real.log_le_log (pow_pos hp0 (Nat.log p n))
        (show (p:ℝ)^(Nat.log p n) ≤ (n:ℝ) by exact_mod_cast (Nat.pow_log_le_self p (by omega : n ≠ 0)))
      rw [Real.log_pow] at h
      linarith
    · next h =>
      have hsmall : Nat.log p n ≤ 1 := by
        by_contra! h'
        exact h ((Nat.pow_le_pow_right hpr.pos h').trans (Nat.pow_log_le_self p (by omega)))
      have hcast : (Nat.log p n:ℝ) ≤ 1 := by exact_mod_cast hsmall
      linarith [mul_le_mul_of_nonneg_right hcast hlogp]
  have htheta := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (α := ℝ) n)
  have hm := mul_le_mul hcard' hlog (Real.log_natCast_nonneg n) (by positivity)
  linarith [mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α := ℝ) n)]

private theorem same_coprime {x y : ℕ} (T : Finset ℕ)
    (hcop : Set.Pairwise (↑T : Set ℕ) Nat.Coprime)
    (h : ∀ p ∈ T, x%p=y%p) : x % (∏ p ∈ T, p) = y % (∏ p ∈ T, p) := by
  induction T using Finset.induction_on with
  | empty => simp [Nat.mod_one]
  | @insert p T hp ih =>
    have hc : p.Coprime (∏ q ∈ T, q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact hcop (mem_insert_self _ _) (mem_insert_of_mem hq) (by rintro rfl; exact hp hq)
    rw [prod_insert hp]
    apply (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
    exact ⟨h p (mem_insert_self ..),ih
      (fun _ hx _ hy => hcop (mem_insert_of_mem hx) (mem_insert_of_mem hy))
      (fun q hq => h q (mem_insert_of_mem hq))⟩

private theorem mul_rate_budget {v x e r : ℝ} (hV : 0 ≤ v) (hx : 0 ≤ x)
    (he : 1 ≤ e) (hr : 0 ≤ r) :
    (1+e)*v*x ≤ ((1-r)+e*(1+3*r))*v*x := by
  have hh := mul_nonneg (sub_nonneg.mpr he) hr
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith) hV) hx

private theorem fibers_error {s : Finset ℕ} (f : ℕ → ℝ) (p : ℕ) (v e y : ℝ)
    (h : ∀ b ∈ s, |f b - (y/p)*v| ≤ 3*e*(y/p)*v) :
    |(∑ b ∈ s, f b) - (s.card/(p:ℝ))*y*v| ≤ 3*e*(s.card/(p:ℝ))*y*v := by
  have hsum := (Finset.abs_sum_le_sum_abs (fun b => f b - (y/p)*v) s).trans (Finset.sum_le_sum h)
  rw [sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at hsum
  rw [show (s.card/(p:ℝ))*y*v=(s.card:ℝ)*(y/p*v) by ring,
    show 3*e*(s.card/(p:ℝ))*y*v=(s.card:ℝ)*(3*e*(y/p)*v) by ring]
  exact hsum

private theorem rough_almost {z v K : ℕ} (hz : 0 < z) (hv : v ≠ 0)
    (hu : v < z^(K+1)) (hs : ∀ p, p.Prime → p ≤ z → ¬ p ∣ v) :
    Nat.IsAtMostAlmostPrime K v := by
  have pow_prod (l : List ℕ) (hl : ∀ p ∈ l, z ≤ p) : z^l.length ≤ l.prod := by
    induction l with
    | nil => simp
    | cons p l ih =>
      rw [List.length_cons, pow_succ', List.prod_cons]
      exact Nat.mul_le_mul (hl p List.mem_cons_self) (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))
  have hfact := pow_prod v.primeFactorsList (fun p hp => le_of_not_gt fun h =>
    hs p (Nat.prime_of_mem_primeFactorsList hp) h.le (Nat.dvd_of_mem_primeFactorsList hp))
  rw [Nat.prod_primeFactorsList hv] at hfact
  rw [Nat.IsAtMostAlmostPrime, ArithmeticFunction.cardFactors_apply]
  refine ⟨hv,?_⟩
  by_contra! h
  exact (Nat.not_le_of_gt hu) ((Nat.pow_le_pow_right hz h).trans hfact)

private theorem both_almost {z v K : ℕ} (hz : 0 < z) (hv : 2 ≤ v)
    (hu : v+1 < z^(K+1)) (hs : ∀ p, p.Prime → p ≤ z → ¬ p ∣ v-1 ∧ ¬ p ∣ v+1) :
    Nat.IsAtMostAlmostPrime K (v-1) ∧ Nat.IsAtMostAlmostPrime K (v+1) :=
  ⟨rough_almost hz (by omega) (by omega) (fun p hp h => (hs p hp h).1),
   rough_almost hz (by omega) hu (fun p hp h => (hs p hp h).2)⟩

private theorem wheel_splits (z n : ℕ)
    (hroom : 3 * primorial z * 15 < n) :
    ∃ A : Finset ℕ, 15 ≤ A.card ∧ ∀ a ∈ A, 0 < a ∧ 3*a < n ∧
      ∀ p, p.Prime → p ≤ z → ¬ p ∣ 6*a*(n-3*a)-1 ∧ ¬ p ∣ 6*a*(n-3*a)+1 := by
  let M := primorial z
  have hM : 0 < M := primorial_pos _
  change 3*M*15 < n at hroom
  let f (t : ℕ) := M*(t+1)
  have hinj : Function.Injective f := by
    intro x y h
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hM h)
  refine ⟨(range 15).image f,by rw [card_image_of_injective _ hinj,card_range],?_⟩
  intro a ha
  obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
  have hlow : 0 < f t := Nat.mul_pos hM (Nat.succ_pos _)
  have hhigh : f t ≤ M*15 := Nat.mul_le_mul_left M (mem_range.mp ht)
  have hlt : 3*f t < n := by omega
  let v := 6*f t*(n-3*f t)
  have hv : 2 ≤ v := by
    exact le_trans (show 2 ≤ 6*f t by omega) (Nat.le_mul_of_pos_right _ (by omega))
  refine ⟨hlow,hlt,?_⟩
  intro p hp hpz
  have hdv : p ∣ v :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (hp.dvd_primorial_iff.mpr hpz) _) _) _
  constructor
  · intro d
    have h := Nat.dvd_sub hdv d
    rw [show v - (v-1) = 1 by omega] at h
    exact hp.not_dvd_one h
  · intro d
    have h := Nat.dvd_sub d hdv
    rw [show v+1-v = 1 by omega] at h
    exact hp.not_dvd_one h

private theorem wheel_room (z n : ℕ) (hr : 2^(2*z+6) ≤ n) :
    3 * primorial z * 15 < n := by
  apply lt_of_lt_of_le _ hr
  have he : (2:ℕ)^(2*z+6)=4^z*64 := by rw [pow_add,pow_mul]; rfl
  rw [he]
  have hp := primorial_le_four_pow z
  have hpos := primorial_pos z
  omega

private theorem anti {M Q : ℕ} {x y : ℕ × ℕ}
    (hx : x.1^2 + M*x.2^2 = Q) (hy : y.1^2 + M*y.2^2 = Q)
    (h : x.1 < y.1) : y.2 < x.2 := by
  by_contra! h'
  have h₁ := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
  have h₂ := Nat.mul_le_mul_left M (Nat.pow_le_pow_left h' 2)
  omega

private theorem unique_first {M Q : ℕ} {x y : ℕ × ℕ} (hm : 0 < M)
    (hx : x.1^2 + M*x.2^2 = Q) (hy : y.1^2 + M*y.2^2 = Q)
    (h : x.1 = y.1) : x = y := by
  apply Prod.ext h
  rw [h] at hx
  exact (Nat.pow_left_injective (by decide : 2 ≠ 0))
    (Nat.eq_of_mul_eq_mul_left hm (show M*x.2^2=M*y.2^2 by omega))

private theorem chord {M Q : ℕ} {x y : ℕ × ℕ}
    (hx : x.1^2 + M*x.2^2 = Q) (hy : y.1^2 + M*y.2^2 = Q)
    {d e : ℕ} (h₁ : x.1 + d = y.1) (h₂ : y.2 + e = x.2) :
    2*x.1*d + d^2 = M*(2*y.2*e + e^2) := by
  rw [←h₂] at hx
  rw [←h₁] at hy
  nlinarith only [hx,hy]

private theorem unique_chord {M Q : ℕ} {x y z w : ℕ × ℕ} (hm : 0 < M)
    (hx : x.1^2 + M*x.2^2 = Q) (hy : y.1^2 + M*y.2^2 = Q)
    (hz : z.1^2 + M*z.2^2 = Q) (hw : w.1^2 + M*w.2^2 = Q)
    (hxy : x.1 < y.1) (hzw : z.1 < w.1)
    (he : (y.1-x.1,x.2-y.2) = (w.1-z.1,z.2-w.2)) : x = z := by
  have hv := anti hx hy hxy
  have hu := anti hz hw hzw
  rw [Prod.mk.injEq] at he
  let d := y.1-x.1
  let e := x.2-y.2
  have hd : 0 < d := by unfold d; omega
  have h₁ := chord hx hy (d:=d) (e:=e) (by dsimp [d]; omega) (by dsimp [e]; omega)
  have h₂ := chord hz hw (d:=d) (e:=e) (by dsimp [d]; omega) (by dsimp [e]; omega)
  have h₃ : x.2 = y.2+e := by dsimp [e]; omega
  have h₄ : z.2 = w.2+e := by dsimp [e]; omega
  apply unique_first hm hx hz
  rcases lt_trichotomy x.1 z.1 with h|h|h
  · have hh := anti hx hz h
    have hleft := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left h
      (by decide : 0 < 2)) hd
    have hright := Nat.mul_le_mul_left M (Nat.add_le_add_right
      (Nat.mul_le_mul_right e (Nat.mul_le_mul_left 2 (show w.2 ≤ y.2 by omega))) (e^2))
    omega
  · exact h
  · have hh := anti hz hx h
    have hleft := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left h
      (by decide : 0 < 2)) hd
    have hright := Nat.mul_le_mul_left M (Nat.add_le_add_right
      (Nat.mul_le_mul_right e (Nat.mul_le_mul_left 2 (show y.2 ≤ w.2 by omega))) (e^2))
    omega

theorem points {n M Q b : ℕ} (hm : 0 < M) (hb : 0 < b) (S : Finset (ℕ × ℕ))
    (hS : ∀ x ∈ S, x.1 ≤ n ∧ x.2 ≤ n ∧ x.1^2 + M*x.2^2 = Q) :
    S.card ≤ b^2 + (2*n/b+1) := by
  classical
  let key (x : ℕ × ℕ) := (x.1 + n - x.2) / b
  let near (x : ℕ × ℕ) := ∃ y ∈ S, x.1 < y.1 ∧ key x = key y
  let A := S.filter near
  let B := S.filter fun x => ¬ near x
  have hA : A.card ≤ b^2 := by
    have hnt : ∀ x ∈ A, ∃ y ∈ S, x.1 < y.1 ∧ key x = key y :=
      fun _ h => (mem_filter.mp h).2
    choose! nextPt hn hx hkey using hnt
    let F (x : ℕ × ℕ) := ((nextPt x).1-x.1, x.2-(nextPt x).2)
    rw [pow_two,←card_range b,←card_product]
    apply card_le_card_of_injOn F
    · intro x h
      have hs := hS _ (mem_filter.mp h).1
      have ht := hS _ (hn x h)
      have hl := hx x h
      have hg := anti hs.2.2 ht.2.2 hl
      have hv := hkey x h
      unfold key at hv
      have h₁ := Nat.lt_mul_div_succ ((nextPt x).1+n-(nextPt x).2) hb
      have h₂ := Nat.mul_div_le (x.1+n-x.2) b
      rw [←hv,Nat.mul_add,mul_one] at h₁
      change F x ∈ range b ×ˢ range b
      have hdist : (nextPt x).1+n-(nextPt x).2 < x.1+n-x.2+b := by omega
      simp only [F,mem_product,mem_range]
      omega
    · intro x hx' z hz' he
      exact unique_chord hm (hS _ (mem_filter.mp hx').1).2.2 (hS _ (hn x hx')).2.2
        (hS _ (mem_filter.mp hz').1).2.2 (hS _ (hn z hz')).2.2 (hx x hx') (hx z hz') he
  have hB : B.card ≤ 2*n/b+1 := by
    rw [←card_range (2*n/b+1)]
    apply card_le_card_of_injOn key
    · intro x h
      have hs := hS _ (mem_filter.mp h).1
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
    · intro x hx z hz he
      obtain ⟨h₁,h₁'⟩ := mem_filter.mp hx
      obtain ⟨h₂,h₂'⟩ := mem_filter.mp hz
      rcases lt_trichotomy x.1 z.1 with h|h|h
      · exact False.elim (h₁' ⟨z,h₂,h,he⟩)
      · exact unique_first hm (hS _ h₁).2.2 (hS _ h₂).2.2 h
      · exact False.elim (h₂' ⟨x,h₁,h,he.symm⟩)
  have hc : A.card+B.card=S.card := card_filter_add_card_filter_not near
  omega

private theorem sum_sq_inv (s t : ℕ) (hs : 1 ≤ s) (ht : s ≤ t) :
    (∑ p ∈ Ioc s t, (1:ℝ)/(p:ℝ)^2) ≤ 1/(s:ℝ)-1/t := by
  induction t, ht using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    rw [sum_Ioc_succ_top ht]
    push_cast
    have hpos : (0:ℝ) < t := by exact_mod_cast hs.trans ht
    have h : (1:ℝ)/((t:ℝ)+1)^2 ≤ 1/t-1/((t:ℝ)+1) := by
      field_simp; linarith
    linarith

private theorem log_factorization {m : ℕ} (hm : m ≠ 0) :
    log m = ∑ p ∈ m.primeFactors, (m.factorization p : ℝ)*log p := by
  have hprod : (∏ p ∈ m.primeFactors, p^m.factorization p) = m := Nat.prod_factorization_pow_eq_self hm
  have hx : (∏ p ∈ m.primeFactors, (p:ℝ)^m.factorization p) = (m:ℝ) := by exact_mod_cast hprod
  calc
    _ = log (∏ p ∈ m.primeFactors, (p:ℝ)^m.factorization p) := congrArg log hx.symm
    _ = _ := by
      rw [Real.log_prod (fun p hp => pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero))]
      exact sum_congr rfl fun p _ => Real.log_pow _ _

private theorem split_dvd_square {p : ℕ} (hp : p.Prime) {u v : ℤ}
    (h2 : (p:ℤ)^2 ∣ u*v)
    (h3 : (p:ℤ) ∣ u → (p:ℤ) ∣ v → (p:ℤ)^3 ∣ u*v) :
    (p:ℤ)^2 ∣ u ∨ (p:ℤ)^2 ∣ v := by
  have hpr := Nat.prime_iff_prime_int.mp hp
  by_cases hu : (p:ℤ) ∣ u
  · by_cases hv : (p:ℤ) ∣ v
    · have h := h3 hu hv
      obtain ⟨i,rfl⟩ := hu
      obtain ⟨k,rfl⟩ := hv
      rw [show (p:ℤ)*i*(p*k) = (p:ℤ)^2*(i*k) by ring,pow_succ] at h
      have hpk := (mul_dvd_mul_iff_left (pow_ne_zero 2 hpr.ne_zero)).mp h
      rcases hpr.dvd_or_dvd hpk with hi|hk
      · exact Or.inl (by rw [pow_two]; exact mul_dvd_mul_left _ hi)
      · exact Or.inr (by rw [pow_two]; exact mul_dvd_mul_left _ hk)
    · exact Or.inl ((hpr.coprime_iff_not_dvd.mpr hv).pow_left.dvd_of_dvd_mul_right h2)
  · exact Or.inr ((hpr.coprime_iff_not_dvd.mpr hu).pow_left.dvd_of_dvd_mul_left h2)

private theorem class_count (A R : Finset ℕ) (d : ℕ) (C : ℝ)
    (hR : ∀ b ∈ R, b < d)
    (hC : ∀ b, b < d → ((A.filter fun x => x%d=b).card:ℝ) ≤ C) :
    ((A.filter fun x => x%d ∈ R).card:ℝ) ≤ R.card * C := by
  rw [← sum_card_fiberwise_eq_card_filter A R (fun a => a%d),Nat.cast_sum]
  apply le_trans (sum_le_sum fun b hb => hC b (hR b hb))
  rw [sum_const,nsmul_eq_mul]

private theorem upper_grid {S : Finset ℕ} (f : ℕ → ℕ) (hp : ∀ p ∈ S, 0 < f p) (B : ℕ)
    (hc : ∑ p ∈ S, (1000000 / f p + 1) ≤ B) :
    (∑ p ∈ S, (1:ℝ)/(f p:ℝ)) ≤ (B:ℝ)/1000000 := by
  apply le_trans _ (div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (by norm_num : (0:ℝ) ≤ 1000000))
  rw [Nat.cast_sum,sum_div]
  apply sum_le_sum
  intro p h
  have hh := Nat.lt_mul_div_succ 1000000 (hp p h)
  rw [div_le_div_iff₀ (by exact_mod_cast hp p h : (0:ℝ)<f p) (by norm_num),one_mul,mul_comm]
  exact_mod_cast hh.le

private theorem log37 : log 37 < 3612/1000 := by
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 37^19) (by norm_num : (37:ℝ)^19 ≤ 2^99)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith [Real.log_two_lt_d9]

private theorem upper_square_sum {M : Finset ℕ} {i k : ℕ} (hl : i ≤ k)
    (hM : M ⊆ Ioc (2^i) (2^k)) :
    (∑ p ∈ M, (1:ℝ)/p^2) ≤ 1/2^i := by
  apply le_trans (sum_le_sum_of_subset_of_nonneg hM (fun _ _ _ => by positivity))
  have h := sum_sq_inv (2^i) (2^k) (one_le_pow₀ (by decide))
    (Nat.pow_le_pow_right (by decide) hl)
  push_cast at h
  exact h.trans (sub_le_self _ (by positivity))

private theorem split_low {u z : ℕ} (hz : z ≤ 256) (hu : 256 ≤ u) (f : ℕ → ℝ) :
    ∑ p ∈ (Ioc z u).filter Nat.Prime, f p =
      (∑ p ∈ (Ioc z 256).filter Nat.Prime, f p) +
        ∑ p ∈ (Ioc 256 u).filter Nat.Prime, f p := by
  rw [←sum_union (disjoint_filter_filter (Ioc_disjoint_Ioc_of_le le_rfl)),
    ← filter_union,Ioc_union_Ioc_eq_Ioc hz hu]

private theorem wheel_squares {U z : ℕ} {B : ℝ} (hz : z ≤ 256)
    (hB : (∑ p ∈ (Ioc z 256).filter Nat.Prime, (1:ℝ)/p^2) ≤ B-1/256) (hu : 256 ≤ U) :
    (∑ p ∈ (Ioc z U).filter Nat.Prime, (1:ℝ)/p^2) ≤ B := by
  rw [split_low hz hu]
  have h : (∑ p ∈ (Ioc 256 U).filter Nat.Prime, (1:ℝ)/p^2) ≤ 1/256 := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => div_nonneg (by norm_num) (sq_nonneg _)))
    have hs := sum_sq_inv 256 U (by decide) hu
    exact (hs.trans (sub_le_self _ (by positivity))).trans (by norm_num)
  linarith [hB]

private theorem log_interval {x l u A B : ℝ} (hp : 0 < l) (hl : l ≤ x) (hu : x ≤ u)
    (h₁ : log (l/8) + A/l ≤ B) (h₂ : log (u/8) + A/u ≤ B) :
    log (x/8) + A/x ≤ B := by
  have hx := hp.trans_le hl
  have hv := hx.trans_le hu
  rcases le_total x A with h|h
  · have ht := Real.log_le_sub_one_of_pos (show 0 < x/l by positivity)
    rw [Real.log_div hx.ne' hp.ne'] at ht
    have hg : x/l - 1 + A/x ≤ A/l := by
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h)]
    rw [Real.log_div (by positivity) (by norm_num)] at h₁ ⊢
    linarith
  · have ht := Real.one_sub_inv_le_log_of_pos (show 0 < u/x by positivity)
    rw [Real.log_div hv.ne' hx.ne', inv_div] at ht
    have hg : A/x ≤ 1 - x/u + A/u := by
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu)]
    rw [Real.log_div (by positivity) (by norm_num)] at h₂ ⊢
    linarith

private theorem wheel_numeric {k m : ℕ} {C B f : ℝ} (hk : 9 ≤ k)
    (hr : 0 < 16 - 4*((m:ℝ)+10)/k)
    (hB : 4*(B+1/512)+15/262144 ≤ 1-f)
    (hC : log ((k:ℝ)/8) + (8+f*(m+10))/k ≤ 4*f-C+699/1000-1/512) :
    let X := ((2^(k+9):ℕ):ℝ)
    let R := 16 - 4*((m:ℝ)+10)/k
    4*(X*(log ((k:ℝ)/8)+8/k+C-699/1000)+2^k)+R*(4*(X*B+2^k)+15) ≤ R*X := by
  intro X R
  have hX : X = 2^k*512 := by unfold X; push_cast; rw [pow_add]; norm_num
  have hXpos : 0 < X := by rw [hX]; positivity
  have hXlb : 262144 ≤ X := by
    unfold X
    exact_mod_cast (show 262144 ≤ (2:ℕ)^(k+9) from
      Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 18 ≤ k+9 by omega))
  have he : 4*(X*B+2^k)+15 ≤ (1-f)*X := by
    have hv := mul_le_mul_of_nonneg_right hB hXpos.le
    linarith
  have h : 4*(log ((k:ℝ)/8)+8/k+C-699/1000+1/512) ≤ R*f := by
    unfold R
    simp only [div_eq_mul_inv] at hC ⊢
    linarith
  have hw := mul_le_mul_of_nonneg_right h hXpos.le
  have he' := mul_le_mul_of_nonneg_left he (show 0 ≤ R from hr.le)
  linarith

private theorem coprime5005 {p : ℕ} (hp : p.Prime) (hl : 13 < p) : p.Coprime 5005 := by
  apply hp.coprime_iff_not_dvd.mpr
  rw [show (5005:ℕ)=5*7*11*13 by decide,hp.dvd_mul,hp.dvd_mul,hp.dvd_mul]
  have hh : ∀ i : ℕ, 0 < i → i ≤ 13 → ¬p ∣ i := fun i hi hle =>
    Nat.not_dvd_of_pos_of_lt hi (hle.trans_lt hl)
  exact not_or.mpr ⟨not_or.mpr ⟨not_or.mpr ⟨hh 5 (by decide) (by decide),
    hh 7 (by decide) (by decide)⟩,hh 11 (by decide) (by decide)⟩,hh 13 (by decide) (by decide)⟩

set_option maxRecDepth 4000 in
private theorem low_prime_cost :
    (∑ p ∈ (Ioc 13 256).filter Nat.Prime, (1:ℝ)/p) ≤ 64/100 := by
  have h := upper_grid (S := (Ioc 13 256).filter Nat.Prime) id
    (fun p hp => (mem_filter.mp hp).2.pos) 640000 (by decide +kernel)
  exact h.trans (by norm_num)

set_option maxRecDepth 4000 in
private theorem low_square_cost :
    (∑ p ∈ (Ioc 13 256).filter Nat.Prime, (1:ℝ)/p^2) ≤ 1/50 - 1/256 := by
  have h := upper_grid (S := (Ioc 13 256).filter Nat.Prime) (fun p => p^2)
    (fun p hp => pow_pos (mem_filter.mp hp).2.pos _) 16093 (by decide +kernel)
  simp only [Nat.cast_pow] at h
  exact h.trans (by norm_num)

set_option maxRecDepth 4000 in
private theorem high_prime_cost :
    (∑ p ∈ (Ioc 97 256).filter Nat.Prime, (1:ℝ)/p) ≤ 181/1000 := by
  have h := upper_grid (S := (Ioc 97 256).filter Nat.Prime) id
    (fun p hp => (mem_filter.mp hp).2.pos) 181000 (by decide +kernel)
  exact h.trans (by norm_num)

set_option maxRecDepth 4000 in
private theorem high_square_cost :
    (∑ p ∈ (Ioc 97 256).filter Nat.Prime, (1:ℝ)/p^2) ≤ 21/4000 - 1/256 := by
  have h := upper_grid (S := (Ioc 97 256).filter Nat.Prime) (fun p => p^2)
    (fun p hp => pow_pos (mem_filter.mp hp).2.pos _) 1300 (by decide +kernel)
  simp only [Nat.cast_pow] at h
  exact h.trans (by norm_num)

set_option maxRecDepth 4000 in
private theorem last_prime_cost :
    (∑ p ∈ (Ioc 181 256).filter Nat.Prime, (1:ℝ)/p) ≤ 56/1000 := by
  have h := upper_grid (S := (Ioc 181 256).filter Nat.Prime) id
    (fun p hp => (mem_filter.mp hp).2.pos) 56000 (by decide +kernel)
  exact h.trans (by norm_num)

set_option maxRecDepth 4000 in
private theorem last_square_cost :
    (∑ p ∈ (Ioc 181 256).filter Nat.Prime, (1:ℝ)/p^2) ≤ 17/4000 - 1/256 := by
  have h := upper_grid (S := (Ioc 181 256).filter Nat.Prime) (fun p => p^2)
    (fun p hp => pow_pos (mem_filter.mp hp).2.pos _) 300 (by decide +kernel)
  simp only [Nat.cast_pow] at h
  exact h.trans (by norm_num)

set_option maxRecDepth 4000 in
private theorem small_square_cost :
    (∑ p ∈ (Ioc 10 256).filter Nat.Prime, (1:ℝ)/p^2) ≤ 35/1000 := by
  have h := upper_grid (S := (Ioc 10 256).filter Nat.Prime) (fun p => p^2)
    (fun p hp => pow_pos (mem_filter.mp hp).2.pos _) 35000 (by decide +kernel)
  simp only [Nat.cast_pow] at h
  exact h.trans (by norm_num)

private theorem wheel35_dvd (p : ℕ) (hp : p.Prime) (hl : p ≤ 10) : p ∣ 6*35 := by
  have h2 := hp.two_le
  interval_cases p <;> first | decide | norm_num at hp

private theorem log_density_term (u p : ℝ) (hp : 256 ≤ p) (hu : u*p ≤ 4) :
    -(4*(1/p)+20*(1/p^2)) ≤ log (1-u) := by
  have hp0 : 0 < p := by linarith
  have h1 : 0 < 1-u := by nlinarith
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos h1)
  field_simp
  nlinarith only [hu,hp, mul_le_mul_of_nonneg_right hu hp0.le,
    mul_le_mul_of_nonneg_left (show u*p ≤ 4 by assumption) (by positivity : 0 ≤ p+4),
    mul_nonneg (sub_nonneg.mpr (show (20:ℝ) ≤ p by linarith)) (sub_nonneg.mpr hu)]

theorem abundance {j n N M : ℕ} (hj : 650 ≤ j) (hN : 34*j ≤ N)
    (hn : n < 2^(N+5)) (hs : 2^N < j^4 * (400*M)) : n^251 < M^252 := by
  have hjump : 400^12*j^48 ≤ 2^j := by
    clear hN hs
    induction j, hj using Nat.le_induction with
    | base => decide +kernel
    | succ i hi ih =>
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < (650:ℕ)^48)
      calc
        _ = 400^12*(650*(i+1))^48 := by rw [mul_pow]; ring
        _ ≤ 400^12*(651*i)^48 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        _ = 651^48*(400^12*i^48) := by rw [mul_pow]; ring
        _ ≤ (650^48*2)*2^i := Nat.mul_le_mul (by decide) ih
        _ = _ := by rw [pow_succ (2:ℕ) i]; ring
  have hpower : 2^(N*12-j) < M^12 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^j)
    rw [←pow_add,Nat.add_sub_of_le (by omega : j ≤ N*12),pow_mul]
    apply (Nat.pow_lt_pow_left hs (by decide : 12 ≠ 0)).trans_le
    rw [mul_pow,mul_pow,←pow_mul]
    calc
      _ = 400^12*j^48*M^12 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hjump
  calc
    _ < (2^(N+5))^251 := Nat.pow_lt_pow_left hn (by decide)
    _ ≤ (2^(N*12-j))^21 := by
      rw [←pow_mul,←pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ (M^12)^21 := Nat.pow_le_pow_left hpower.le _
    _ = M^252 := by rw [←pow_mul]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
/-- The elementary mass bound for Λ(d)/d and its partial summation formula. -/
private theorem prime_estimates :
    let mass (n : ℕ) : ℝ := ∑ d ∈ Ioc 0 n, ArithmeticFunction.vonMangoldt d / d
    let potential (n : ℕ) : ℝ :=
      log (log n) + (mass n - log n - 2/3)/log n
    (∀ (n : ℕ) (_hn : 256 ≤ n),
        log n - 1 ≤ mass n ∧ mass n ≤ log n + 2/3) ∧
    (∀ (s t : ℕ) (_hs : 256 ≤ s) (_ht : s ≤ t) (c : ℝ),
        (∑ m ∈ Ioc s t, (ArithmeticFunction.vonMangoldt m / m) * (1 / log m - c))
          ≤ (potential t - c*mass t) - (potential s - c*mass s)) ∧
    (∀ (s t : ℕ) (_hs : 256 ≤ s) (_ht : s ≤ t) (c : ℝ) (_hc : c ≤ 1/log t),
        (∑ p ∈ (Ioc s t).filter Nat.Prime, (1-c*log p)/p)
          ≤ log (log t/log s) - c*(log t-log s) + 5/3 * (1/log s - c)) := by
  intro mass potential

  have mass_compare (n : ℕ) :
      (∑ a ∈ Ioc 0 n, log a) ≤ n * mass n ∧
      n * mass n ≤ (∑ a ∈ Ioc 0 n, log a) + Chebyshev.psi n := by
    unfold mass; rw [count_log, mul_sum, Chebyshev.psi, Nat.floor_natCast, ← sum_add_distrib]
    constructor
    · refine sum_le_sum fun d hd => ?_
      have hpos : (0:ℝ) < d := by exact_mod_cast (mem_Ioc.mp hd).1
      have h : (↑(n/d) : ℝ) ≤ (n:ℝ)/d := by
        rw [le_div_iff₀ hpos]; exact_mod_cast Nat.div_mul_le_self _ _
      rw [← mul_div_assoc, mul_comm (n:ℝ),mul_div_assoc, mul_comm]
      exact mul_le_mul_of_nonneg_left h ArithmeticFunction.vonMangoldt_nonneg
    · refine sum_le_sum fun d hd => ?_
      have hpos : (0:ℝ) < d := by exact_mod_cast (mem_Ioc.mp hd).1
      have h : (n:ℝ)/d ≤ ↑(n/d)+1 := by
        rw [div_le_iff₀ hpos]
        exact_mod_cast (by rw [Nat.mul_comm]; exact (Nat.lt_mul_div_succ n (mem_Ioc.mp hd).1).le :
          n ≤ (n/d+1)*d)
      rw [← add_one_mul, ← mul_div_assoc, mul_comm (n:ℝ), mul_div_assoc, mul_comm]
      exact mul_le_mul_of_nonneg_right h ArithmeticFunction.vonMangoldt_nonneg

  have mass_bounds (n : ℕ) (hn : 256 ≤ n) :
      log n - 1 ≤ mass n ∧ mass n ≤ log n + 2/3 := by
    have hn' : (256:ℝ) ≤ n := by exact_mod_cast hn
    have hpos : (0:ℝ) < n := by linarith
    obtain ⟨hl,hu⟩ := mass_compare n
    obtain ⟨hl',hu'⟩ := sum_log_bounds n (by omega)
    constructor
    · apply le_of_mul_le_mul_left _ hpos; linarith
    · have hpsi := psi_sharp n hn
      have hlog := log_upper (n:ℝ) hn'
      have hsq := Real.sq_sqrt hpos.le
      have hs : (16:ℝ) ≤ Real.sqrt n :=
        (Real.le_sqrt (by norm_num) hpos.le).mpr (by linarith)
      have hbound : log n + 1 ≤ 3/100*(n:ℝ) := by
        linarith [mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg n)]
      apply le_of_mul_le_mul_left _ hpos
      linarith

  have potential_step (n : ℕ) (hn : 256 ≤ n) :
      (ArithmeticFunction.vonMangoldt (n+1) / ((n:ℝ)+1)) / log ((n:ℝ)+1)
        ≤ potential (n+1) - potential n := by
    have hlog : 0 < log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hle : log n ≤ log ((n:ℝ)+1) := Real.log_le_log (by positivity) (by linarith)
    have hlog' := hlog.trans_le hle
    have hstep := Real.one_sub_inv_le_log_of_pos (div_pos hlog' hlog)
    rw [inv_div, Real.log_div hlog'.ne' hlog.ne'] at hstep
    have hcor : (mass n - log n - 2/3)/log n ≤ (mass n - log n - 2/3)/log ((n:ℝ)+1) :=
      (div_le_div_iff₀ hlog hlog').mpr (mul_le_mul_of_nonpos_left hle (by linarith [(mass_bounds n hn).2]))
    have he : mass (n+1) = mass n + ArithmeticFunction.vonMangoldt (n+1)/((n:ℝ)+1) := by
      unfold mass
      rw [show Ioc 0 (n+1)=insert (n+1) (Ioc 0 n) by ext; simp; omega, sum_insert (by simp)]
      push_cast
      ring
    unfold potential
    rw [he]
    push_cast
    apply le_trans _ (show _ ≤ log (log ((n:ℝ)+1)) +
        (mass n + ArithmeticFunction.vonMangoldt (n+1)/((n:ℝ)+1) - log ((n:ℝ)+1) - 2/3) / log ((n:ℝ)+1)
        - (log (log n) + (mass n - log n - 2/3) / log n) from
      sub_le_sub_left (add_le_add_right hcor _) _)
    field_simp at hstep ⊢
    linarith only [mul_le_mul_of_nonneg_left hstep (show (0:ℝ) ≤ n+1 by positivity)]

  have sum_potential (s t : ℕ) (hs : 256 ≤ s) (ht : s ≤ t) (c : ℝ) :
      (∑ m ∈ Ioc s t, (ArithmeticFunction.vonMangoldt m / m) * (1 / log m - c))
        ≤ (potential t - c*mass t) - (potential s - c*mass s) := by
    induction t, ht using Nat.le_induction with
    | base => simp
    | succ t ht ih =>
      rw [sum_Ioc_succ_top ht]
      have hp := potential_step t (hs.trans ht)
      have he : mass (t+1) = mass t + ArithmeticFunction.vonMangoldt (t+1)/((t:ℝ)+1) := by
        unfold mass; rw [sum_Ioc_succ_top (Nat.zero_le _)]; push_cast; ring
      rw [he]
      push_cast
      simp only [div_eq_mul_inv] at hp ih ⊢
      linarith

  have prime_cost (s t : ℕ) (hs : 256 ≤ s) (ht : s ≤ t) (c : ℝ) (hc : c ≤ 1/log t) :
      (∑ p ∈ (Ioc s t).filter Nat.Prime, (1-c*log p)/p)
        ≤ log (log t/log s) - c*(log t-log s) + 5/3 * (1/log s - c) := by
    have hpos (x : ℕ) (hx : s ≤ x) : 0 < log x :=
      Real.log_pos (by exact_mod_cast (show 1 < x by omega))
    have hp := hpos s le_rfl
    have hp' := hpos t ht
    have hmono (x : ℕ) (hl : s ≤ x) (hu : x ≤ t) : c ≤ 1/log x :=
      hc.trans (one_div_le_one_div_of_le (hpos x hl) (Real.log_le_log
        (by exact_mod_cast (show 0 < x by omega)) (by exact_mod_cast hu)))
    apply le_trans _ (le_trans (sum_potential s t hs ht c) _)
    · rw [sum_filter]
      apply sum_le_sum
      intro x hx
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
      split_ifs with hx'
      · rw [ArithmeticFunction.vonMangoldt_apply_prime hx']
        have hlog := hpos x hl.le
        have hx0 : (0:ℝ) < x := by exact_mod_cast hx'.pos
        apply le_of_eq
        field_simp
      · exact mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
          (sub_nonneg.mpr (hmono x hl.le hu))
    · have hhi := mul_nonpos_of_nonpos_of_nonneg
        (show mass t - log t - 2/3 ≤ 0 by linarith [(mass_bounds t (hs.trans ht)).2])
        (sub_nonneg.mpr hc)
      have hlo := mul_nonneg (show 0 ≤ mass s - log s + 1 by linarith [(mass_bounds s hs).1])
          (sub_nonneg.mpr (hmono s le_rfl ht))
      rw [Real.log_div hp'.ne' hp.ne']
      unfold potential
      simp only [div_eq_mul_inv] at hhi hlo ⊢
      linarith
  exact ⟨@mass_bounds,@sum_potential,@prime_cost⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
/-- Track accumulated rounding error by a weighted sum over dyadic bands. -/
private theorem sieve_weights :
    let mass (n : ℕ) : ℝ := ∑ d ∈ Ioc 0 n, ArithmeticFunction.vonMangoldt d / d
    let potential (n : ℕ) : ℝ :=
      log (log n) + (mass n - log n - 2/3)/log n
    let rate (B : ℕ → Finset ℕ) (p : ℕ) : ℝ := (B p).card / (p : ℝ)
    let band (j : ℕ) : Finset ℕ := (Ioc (2^j) (2*2^j)).filter Nat.Prime
    let guardLog (t : ℝ) : ℝ :=
      max (log (26/25)) (min (log (3/2)) (log (3/2)+(log (16*log 2)-t)/10))
    let scale (j : ℕ) : ℝ :=
      if j ≤ 8 then j+1 else exp (guardLog (potential (2^j))) * (exp (potential (2^j))/log 2)
    let budget (j N : ℕ) : ℝ := (17*scale j/((N:ℝ)+1))^18
    let factor (B : ℕ → Finset ℕ) (p : ℕ) : ℝ :=
      (1+3*rate B p)/(1-rate B p)
    (∀ {j : ℕ} (_hj : 9 ≤ j),
        scale j ≤ 3/2*(j:ℝ)) ∧
    (∀ {j : ℕ} (_hj : 650 ≤ j),
        scale j ≤ 26/25*(j:ℝ)) ∧
    (∀ (j : ℕ),
        0 < scale j) ∧
    (∀ (j N : ℕ),
        0 < budget j N) ∧
    (∀ {j N : ℕ} (_h : N+1 ≤ 17*(j+1)),
        1 ≤ budget j N) ∧
    (∀ {j N : ℕ} (_h : 17*(j+1) ≤ N+1),
        budget j (N-(j+1)) ≤ 3*budget j N) ∧
    (∀ (N : ℕ),
        1 ≤ budget 2 N * 2^N) ∧
    (∀ (B : ℕ → Finset ℕ) (p : ℕ),
        0 ≤ rate B p) ∧
    (∀ {B : ℕ → Finset ℕ} {p : ℕ} (_hp : 5 ≤ p) (_hc : (B p).card ≤ 4),
        rate B p < 1) ∧
    (∀ {B : ℕ → Finset ℕ} {p : ℕ} (_hp : 5 ≤ p) (_hc : (B p).card ≤ 4),
        1 ≤ factor B p) ∧
    (∀ {j p : ℕ} (_hj : 2 ≤ j) (_hp : p ∈ band j),
        5 ≤ p) ∧
    (∀ (B : ℕ → Finset ℕ) (j : ℕ) (_hj : 2 ≤ j)
        (_hc : ∀ p ∈ band j, (B p).card ≤ 4),
        (∏ p ∈ band j, factor B p) ≤ (scale (j+1)/scale j)^18) := by
  intro mass potential rate band guardLog scale budget factor
  have mass_bounds : ∀ (n : ℕ) (_hn : 256 ≤ n),
        log n - 1 ≤ mass n ∧ mass n ≤ log n + 2/3 := @prime_estimates.1
  have sum_potential : ∀ (s t : ℕ) (_hs : 256 ≤ s) (_ht : s ≤ t) (c : ℝ),
        (∑ m ∈ Ioc s t, (ArithmeticFunction.vonMangoldt m / m) * (1 / log m - c))
          ≤ (potential t - c*mass t) - (potential s - c*mass s) := @prime_estimates.2.1

  have guard_step {t u : ℝ} (h : t ≤ u) :
      guardLog t - guardLog u ≤ (u-t)/10 := by
    unfold guardLog
    rcases le_total (log (26/25)) (min (log (3/2)) (log (3/2)+(log (16*log 2)-t)/10)) with h₁|h₁
    · rw [max_eq_right h₁]
      have h₂ := le_max_right (log (26/25)) (min (log (3/2)) (log (3/2)+(log (16*log 2)-u)/10))
      apply le_trans (sub_le_sub_left h₂ _)
      rcases le_total (log (3/2)) (log (3/2)+(log (16*log 2)-u)/10) with hu|hu
      · rw [min_eq_left hu]
        linarith [min_le_left (log (3/2)) (log (3/2)+(log (16*log 2)-t)/10)]
      · rw [min_eq_right hu]
        linarith [min_le_right (log (3/2)) (log (3/2)+(log (16*log 2)-t)/10)]
    · rw [max_eq_left h₁]
      linarith [le_max_left (log (26/25)) (min (log (3/2)) (log (3/2)+(log (16*log 2)-u)/10))]

  have guard_bounds (t : ℝ) : 26/25 ≤ exp (guardLog t) ∧ exp (guardLog t) ≤ 3/2 := by
    constructor
    · rw [←Real.log_le_iff_le_exp (by norm_num)]
      exact le_max_left _ _
    · rw [←Real.le_log_iff_exp_le (by norm_num)]
      exact max_le (Real.log_le_log (by norm_num) (by norm_num)) (min_le_left _ _)

  have guard_early {t : ℝ} (h : t ≤ log (16*log 2)) : 3/2 ≤ exp (guardLog t) := by
    rw [←Real.log_le_iff_le_exp (by norm_num)]
    exact le_max_of_le_right (le_min le_rfl (by linarith))

  have guard_mid {t : ℝ} (h : t ≤ log (96*log 2)) : 5/4 ≤ exp (guardLog t) := by
    have hp := Real.log_pos (by norm_num : (1:ℝ)<2)
    rw [←Real.log_le_iff_le_exp (by norm_num)]
    apply le_max_of_le_right
    refine le_min (Real.log_le_log (by norm_num) (by norm_num)) ?_
    have ht := Real.log_le_log (by norm_num : (0:ℝ)<6)
      (by norm_num : (6:ℝ) ≤ ((3/2)/(5/4))^10)
    rw [Real.log_pow,Real.log_div (by norm_num) (by norm_num)] at ht
    push_cast at ht
    rw [show (96:ℝ)*log 2 = 6*(16*log 2) by ring,Real.log_mul (by norm_num) (by positivity)] at h
    linarith

  have guard_late {t : ℝ} (h : log (640*log 2) ≤ t) : exp (guardLog t) ≤ 26/25 := by
    have hp := Real.log_pos (by norm_num : (1:ℝ)<2)
    rw [←Real.le_log_iff_exp_le (by norm_num)]
    refine max_le le_rfl (min_le_of_right_le ?_)
    have ht := Real.log_le_log (by norm_num : (0:ℝ)<((3/2)/(26/25))^10)
      (by norm_num : ((3/2)/(26/25):ℝ)^10 ≤ 40)
    rw [Real.log_pow,Real.log_div (by norm_num) (by norm_num)] at ht
    push_cast at ht
    rw [show (640:ℝ)*log 2 = 40*(16*log 2) by ring,Real.log_mul (by norm_num) (by positivity)] at h
    linarith

  have scale_eq {j : ℕ} (hj : 9 ≤ j) :
      scale j = exp (guardLog (potential (2^j))) * (exp (potential (2^j))/log 2) := by
    unfold scale; rw [if_neg (by omega)]

  have pot_bounds {j : ℕ} (hj : 9 ≤ j) :
      ((j:ℝ)-5/2) ≤ exp (potential (2^j))/log 2 ∧
      exp (potential (2^j))/log 2 ≤ (j:ℝ) ∧
      (20/27)*(j:ℝ) ≤ exp (potential (2^j))/log 2 := by
    have hr : (9:ℝ) ≤ j := by exact_mod_cast hj
    have hln : 0 < log 2 := Real.log_pos (by norm_num)
    have hle : 256 ≤ (2:ℕ)^j := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 8 ≤ j by omega)
    have he : log ((2^j:ℕ):ℝ) = (j:ℝ)*log 2 := by push_cast; rw [Real.log_pow]
    have hp : 6 ≤ log ((2^j:ℕ):ℝ) := by rw [he]; nlinarith [Real.log_two_gt_d9]
    have hpos : 0 < log ((2^j:ℕ):ℝ) := by linarith
    have hconst : 5/18 ≤ log (27/20) := by
      have h := Real.log_le_log (by norm_num : (0:ℝ)<2^3) (by norm_num : (2:ℝ)^3 ≤ (27/20)^7)
      rw [Real.log_pow,Real.log_pow] at h
      push_cast at h
      linarith [Real.log_two_gt_d9]
    obtain ⟨hl,hu⟩ := mass_bounds _ hle
    have h₁ : log ((20/27)*log ((2^j:ℕ):ℝ)) ≤ potential (2^j) := by
      rw [show (20:ℝ)/27 = (27/20)⁻¹ by norm_num,Real.log_mul (by positivity) hpos.ne',
        Real.log_inv]
      unfold potential
      have hh : -(5/18) ≤ (mass (2^j) - log ((2^j:ℕ):ℝ) - 2/3)/log ((2^j:ℕ):ℝ) := by
        rw [le_div_iff₀ hpos]; linarith
      linarith
    have h₂ : potential (2^j) ≤ log (log ((2^j:ℕ):ℝ)) := by
      unfold potential
      exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le)
    have hlo := Real.exp_le_exp.mpr h₁
    have hhi := Real.exp_le_exp.mpr h₂
    rw [Real.exp_log (by positivity)] at hlo
    rw [Real.exp_log hpos] at hhi
    rw [he] at hlo hhi
    refine ⟨?_,(div_le_iff₀ hln).mpr hhi,(le_div_iff₀ hln).mpr (by linarith)⟩
    unfold potential; rw [le_div_iff₀ hln,Real.exp_add,Real.exp_log hpos]
    have hv := Real.add_one_le_exp ((mass (2^j) - log ((2^j:ℕ):ℝ) - 2/3)/log ((2^j:ℕ):ℝ))
    have hv' := mul_le_mul_of_nonneg_left hv hpos.le
    rw [mul_add,mul_div_cancel₀ _ hpos.ne'] at hv'
    linarith [Real.log_two_gt_d9]

  have scale_tail {j : ℕ} (hj : 9 ≤ j) : scale j ≤ 3/2*(j:ℝ) := by
    have hln := Real.log_pos (by norm_num : (1:ℝ)<2)
    rw [scale_eq hj]
    exact mul_le_mul (guard_bounds _).2 (pot_bounds hj).2.1 (by positivity) (by norm_num)

  have scale_bounds (j : ℕ) : (j:ℝ)+1 ≤ scale j ∧ scale j ≤ 3/2*((j:ℝ)+1) := by
    by_cases hsmall : j ≤ 8
    · unfold scale; rw [if_pos hsmall]; constructor <;> linarith [(Nat.cast_nonneg (α:=ℝ) j)]
    have hj : 9 ≤ j := by omega
    have hr : (9:ℝ) ≤ j := by exact_mod_cast hj
    have hln := Real.log_pos (by norm_num : (1:ℝ)<2)
    refine ⟨?_,by linarith [scale_tail hj]⟩
    rw [scale_eq hj]
    obtain ⟨ha,hb,hc⟩ := pot_bounds hj
    have hp := (div_le_iff₀ hln).mp hb
    by_cases h16 : j ≤ 16
    · have h16' : (j:ℝ) ≤ 16 := by exact_mod_cast h16
      have he := guard_early ((Real.le_log_iff_exp_le (by positivity)).mpr
        (hp.trans (mul_le_mul_of_nonneg_right h16' hln.le)))
      apply le_trans _ (mul_le_mul he hc (by positivity) (by positivity))
      linarith
    by_cases h96 : j ≤ 96
    · have h96' : (j:ℝ) ≤ 96 := by exact_mod_cast h96
      have ht : (17:ℝ) ≤ j := by exact_mod_cast (show 17 ≤ j by omega)
      have he := guard_mid ((Real.le_log_iff_exp_le (by positivity)).mpr
        (hp.trans (mul_le_mul_of_nonneg_right h96' hln.le)))
      apply le_trans _ (mul_le_mul he ha (by linarith) (by positivity))
      linarith
    have ht : (97:ℝ) ≤ j := by exact_mod_cast (show 97 ≤ j by omega)
    apply le_trans _ (mul_le_mul (guard_bounds _).1 ha (by linarith) (by positivity))
    linarith

  have scale_late {j : ℕ} (hj : 650 ≤ j) : scale j ≤ 26/25*(j:ℝ) := by
    have hln := Real.log_pos (by norm_num : (1:ℝ)<2)
    have ht : (650:ℝ) ≤ j := by exact_mod_cast hj
    obtain ⟨ha,hb,_⟩ := pot_bounds (show 9 ≤ j by omega)
    have hh : log (640*log 2) ≤ potential (2^j) := by
      rw [Real.log_le_iff_le_exp (by positivity)]
      exact (mul_le_mul_of_nonneg_right (by linarith : 640 ≤ (j:ℝ)-5/2) hln.le).trans
        ((le_div_iff₀ hln).mp ha)
    rw [scale_eq (by omega)]
    exact mul_le_mul (guard_late hh) hb (by positivity) (by norm_num)

  have scale_pos (j : ℕ) : 0 < scale j := lt_of_lt_of_le (by positivity) (scale_bounds j).1

  have budget_pos (j N : ℕ) : 0 < budget j N := by
    have h := scale_pos j
    unfold budget
    positivity

  have budget_large {j N : ℕ} (h : N+1 ≤ 17*(j+1)) : 1 ≤ budget j N := by
    apply one_le_pow₀
    rw [one_le_div (by positivity)]
    have hr : (N:ℝ)+1 ≤ 17*(j+1) := by exact_mod_cast h
    linarith [(scale_bounds j).1]

  have budget_restrict {j N : ℕ} (h : 17*(j+1) ≤ N+1) :
      budget j (N-(j+1)) ≤ 3*budget j N := by
    have hle : j+1 ≤ N := by omega
    have hN : ((N:ℝ)+1) ≤ (17/16:ℝ)*((N-(j+1):ℕ)+1 : ℝ) := by
      have h' : (17:ℝ)*(j+1) ≤ (N:ℝ)+1 := by exact_mod_cast h
      rw [Nat.cast_sub hle,Nat.cast_add,Nat.cast_one]; linarith
    have hs : (17/16:ℝ)^18 ≤ 3 := by norm_num
    have hp := scale_pos j
    unfold budget
    calc
      _ ≤ ((17/16:ℝ)*(17*scale j/(N+1)))^18 := by
        apply pow_le_pow_left₀ (by positivity)
        rw [←mul_div_assoc]
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        linarith only [mul_le_mul_of_nonneg_left hN (by positivity : (0:ℝ) ≤ 17*scale j)]
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hs (by positivity)

  have budget_base (N : ℕ) : 1 ≤ budget 2 N * 2^N := by
    induction N with
    | zero => norm_num [budget,scale]
    | succ N ih =>
      by_cases h : N+1+1 ≤ 17*(2+1)
      · exact one_le_mul_of_one_le_of_one_le (budget_large h) (one_le_pow₀ (by norm_num))
      have hratio : ((N:ℝ)+2) ≤ (32/31:ℝ)*((N:ℝ)+1) := by
        have hn : (50:ℝ) ≤ N := by exact_mod_cast (show 50 ≤ N by omega)
        linarith
      have hs : (32/31:ℝ)^18 ≤ 2 := by norm_num
      have hstep : budget 2 N ≤ 2*budget 2 (N+1) := by
        unfold budget
        rw [show scale 2=3 by norm_num [scale]]
        push_cast
        calc
          _ ≤ ((32/31:ℝ)*(17*3/((N:ℝ)+1+1)))^18 := by
            apply pow_le_pow_left₀ (by positivity)
            rw [← mul_div_assoc]
            apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
            linarith
          _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hs (by positivity)
      rw [pow_succ]
      exact ih.trans (by nlinarith only [mul_le_mul_of_nonneg_right hstep (by positivity : (0:ℝ) ≤ 2^N)])

  have rate_nonneg (B : ℕ → Finset ℕ) (p : ℕ) : 0 ≤ rate B p := by
    unfold rate; positivity

  have rate_lt_one {B : ℕ → Finset ℕ} {p : ℕ} (hp : 5 ≤ p) (hc : (B p).card ≤ 4) :
      rate B p < 1 := by
    have hpos : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    unfold rate; rw [ div_lt_one hpos]
    exact_mod_cast (show (B p).card < p by omega)

  have factor_ge_one {B : ℕ → Finset ℕ} {p : ℕ} (hp : 5 ≤ p) (hc : (B p).card ≤ 4) :
      1 ≤ factor B p := by
    unfold factor; rw [one_le_div (sub_pos.mpr (rate_lt_one hp hc))]
    linarith [rate_nonneg B p]

  have band_lower {j p : ℕ} (hj : 2 ≤ j) (hp : p ∈ band j) : 5 ≤ p := by
    have h := (mem_Ioc.mp (mem_filter.mp hp).1).1
    have ht : 4 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hj
    omega

  have factor_bound {B : ℕ → Finset ℕ} {p : ℕ} (hp : 5 ≤ p)
      (hc : (B p).card ≤ 4) : factor B p ≤ ((p:ℝ)+12)/(p-4) := by
    have h5 : (5:ℝ) ≤ p := by exact_mod_cast hp
    have hpos : 0 < (p:ℝ)-4 := by linarith
    have hrate : rate B p * p ≤ 4 := by
      unfold rate; rw [div_mul_cancel₀ _ (by linarith : (p:ℝ) ≠ 0)]
      exact_mod_cast hc
    unfold factor; rw [div_le_div_iff₀ (sub_pos.mpr (rate_lt_one hp hc)) hpos]
    linarith

  have initial_product {j : ℕ} (hj : 2 ≤ j) (hu : j ≤ 8) :
      (∏ p ∈ band j, (p+12)) * (j+1)^18 ≤ (j+2)^18 * (∏ p ∈ band j, (p-4)) := by
    interval_cases j <;> decide +kernel

  have initial_weight (B : ℕ → Finset ℕ) {j : ℕ} (hj : 2 ≤ j) (hu : j ≤ 8)
      (hc : ∀ p ∈ band j, (B p).card ≤ 4) :
      (∏ p ∈ band j, factor B p) ≤ (scale (j+1)/scale j)^18 := by
    have hpos : 0 < ∏ p ∈ band j, ((p:ℝ)-4) := by
      refine prod_pos fun p hp => sub_pos.mpr ?_
      exact_mod_cast (band_lower hj hp)
    have hbound : (∏ p ∈ band j, ((p:ℝ)+12)) * ((j:ℝ)+1)^18 ≤
        ((j:ℝ)+2)^18 * (∏ p ∈ band j, ((p:ℝ)-4)) := by
      have he : (∏ p ∈ band j, ((p:ℝ)-4)) = ∏ p ∈ band j, ((p-4:ℕ):ℝ) := by
        refine prod_congr rfl fun p hp => ?_
        rw [Nat.cast_sub ((by decide : 4 ≤ 5).trans (band_lower hj hp)),Nat.cast_ofNat]
      rw [he]
      exact_mod_cast initial_product hj hu
    rw [show scale j=(j:ℝ)+1 by unfold scale; rw [if_pos hu]]
    have hlo : (j:ℝ)+2 ≤ scale (j+1) := by
      have h := (scale_bounds (j+1)).1; push_cast at h; linarith
    have hprod := prod_le_prod (s:=band j) (f:=factor B)
      (fun p hp => zero_le_one.trans (factor_ge_one (band_lower hj hp) (hc p hp)))
      (fun p hp => factor_bound (band_lower hj hp) (hc p hp))
    conv_rhs at hprod => rw [prod_div_distrib]
    apply hprod.trans
    apply le_trans _ (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hlo
      (by positivity : (0:ℝ) ≤ j+1)) 18)
    rw [div_pow,div_le_div_iff₀ hpos (by positivity)]
    exact hbound

  have band_reciprocal {j : ℕ} (hj : 9 ≤ j) :
      (∑ p ∈ band j, (1:ℝ)/p) ≤ potential (2^(j+1))-potential (2^j) := by
    have hs : 256 ≤ (2:ℕ)^j := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 8 ≤ j by omega)
    have ht : (2:ℕ)^j ≤ 2^(j+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h := sum_potential _ _ hs ht 0
    simp only [zero_mul,sub_zero] at h
    apply le_trans _ h
    unfold band
    rw [pow_succ' (2:ℕ) j, sum_filter]
    refine sum_le_sum fun p hp => ?_
    split_ifs with hpr
    · have hpos : 0 < log p := Real.log_pos (by exact_mod_cast hpr.one_lt)
      have hpos' : (0:ℝ) < p := by exact_mod_cast hpr.pos
      rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]
      apply le_of_eq
      field_simp
    · have hl : 1 < p := by have h := (mem_Ioc.mp hp).1; omega
      exact mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
        (one_div_pos.mpr (Real.log_pos (by exact_mod_cast hl))).le

  have band_weight (B : ℕ → Finset ℕ) (j : ℕ) (hj : 2 ≤ j)
      (hc : ∀ p ∈ band j, (B p).card ≤ 4) :
      (∏ p ∈ band j, factor B p) ≤ (scale (j+1)/scale j)^18 := by
    by_cases hu : j ≤ 8
    · exact initial_weight B hj hu hc
    have h9 : 9 ≤ j := by omega
    have hpos (p : ℕ) (hp : p ∈ band j) : 0 < factor B p :=
      zero_lt_one.trans_le (factor_ge_one (band_lower hj hp) (hc p hp))
    have hlogp (p : ℕ) (hp : p ∈ band j) : log (factor B p) ≤ (81/5)*((1:ℝ)/p) := by
      have h512 : 512 ≤ (2:ℕ)^j := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h9
      have hl : (512:ℝ) ≤ p := by exact_mod_cast (h512.trans (mem_Ioc.mp (mem_filter.mp hp).1).1.le)
      apply (Real.log_le_sub_one_of_pos (hpos p hp)).trans
      apply (sub_le_sub (factor_bound (band_lower hj hp) (hc p hp)) (le_refl (1:ℝ))).trans
      have h0 : (0:ℝ) < p := by linarith
      have h4 : (0:ℝ) < (p:ℝ)-4 := by linarith
      field_simp
      linarith
    have hp := scale_pos j
    have hp' := scale_pos (j+1)
    have hpos' := band_reciprocal h9
    have hmono : potential (2^j) ≤ potential (2^(j+1)) :=
      sub_nonneg.mp ((sum_nonneg (fun _ _ => by positivity)).trans hpos')
    have hratio : 9/10*(potential (2^(j+1))-potential (2^j)) ≤ log (scale (j+1)/scale j) := by
      rw [Real.log_div hp'.ne' hp.ne',scale_eq (by omega : 9 ≤ j+1),scale_eq h9]
      have hln := Real.log_pos (by norm_num : (1:ℝ)<2)
      rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
        Real.log_div (by positivity) hln.ne',Real.log_div (by positivity) hln.ne',
        Real.log_exp,Real.log_exp,Real.log_exp,Real.log_exp]
      linarith [guard_step hmono]
    apply (Real.log_le_log_iff (prod_pos hpos) (by positivity)).mp
    rw [Real.log_prod (fun p hp => (hpos p hp).ne'),Real.log_pow,Nat.cast_ofNat]
    apply (sum_le_sum hlogp).trans
    rw [←mul_sum]
    linarith
  exact ⟨@scale_tail,@scale_late,@scale_pos,@budget_pos,@budget_large,@budget_restrict,@budget_base,@rate_nonneg,@rate_lt_one,@factor_ge_one,@band_lower,@band_weight⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
private theorem uniform_progressions :
    let sift (B : ℕ → Finset ℕ) (A P : Finset ℕ) : Finset ℕ :=
      A.filter fun x => ∀ p ∈ P, x % p ∉ B p
    let Uniform (A P : Finset ℕ) (Y : ℝ) : Prop :=
      ∀ T ⊆ P, ∀ r : ℕ → ℕ, (∀ p ∈ T, r p < p) →
        |((A.filter fun x => ∀ p ∈ T, x % p = r p).card : ℝ) -
          Y / (∏ p ∈ T, (p : ℝ))| ≤ 1
    (∀ {A P : Finset ℕ} {Y : ℝ} (_h : Uniform A P Y),
        |(A.card : ℝ) - Y| ≤ 1) ∧
    (∀ {A P Q : Finset ℕ} {Y : ℝ}
        (_h : Uniform A P Y) (_hs : Q ⊆ P),
        Uniform A Q Y) ∧
    (∀ {A P : Finset ℕ} {Y : ℝ} {p b : ℕ}
        (_h : Uniform A (insert p P) Y) (_hn : p ∉ P) (_hb : b < p),
        Uniform (A.filter (fun x => x % p = b)) P (Y/p)) ∧
    (∀ (B : ℕ → Finset ℕ) (A P : Finset ℕ) (p : ℕ),
        ((sift B A (insert p P)).card : ℝ) = (sift B A P).card -
          ∑ b ∈ B p, ((sift B (A.filter (fun x => x%p=b)) P).card : ℝ)) ∧
    (∀ (X : ℕ) (P : Finset ℕ) (_hp : ∀ p ∈ P, 0 < p)
        (_hcP : Set.Pairwise (↑P : Set ℕ) Nat.Coprime),
        Uniform (range X) P X) ∧
    (∀ (X : ℕ) (P : Finset ℕ) (_hp : ∀ p ∈ P, p.Prime),
        Uniform (range X) P X) := by
  intro sift Uniform

  have uniform_empty {A P : Finset ℕ} {Y : ℝ} (h : Uniform A P Y) :
      |(A.card : ℝ) - Y| ≤ 1 := by
    simpa using h ∅ (empty_subset _) (fun _ => 0) (by simp)

  have uniform_mono {A P Q : Finset ℕ} {Y : ℝ}
      (h : Uniform A P Y) (hs : Q ⊆ P) : Uniform A Q Y :=
    fun T hT => h T (hT.trans hs)

  have uniform_restrict {A P : Finset ℕ} {Y : ℝ} {p b : ℕ}
      (h : Uniform A (insert p P) Y) (hn : p ∉ P) (hb : b < p) :
      Uniform (A.filter (fun x => x % p = b)) P (Y/p) := by
    intro T hT r hr
    have hpt : p ∉ T := fun hp => hn (hT hp)
    let f (q : ℕ) := if q = p then b else r q
    have hs : ∀ q ∈ T, f q = r q := fun q hq => if_neg (by rintro rfl; exact hpt hq)
    have hvalid : ∀ q ∈ insert p T, f q < q := by
      intro q hq
      rcases mem_insert.mp hq with rfl|hq
      · simpa [f] using hb
      · rw [hs q hq]; exact hr q hq
    have eq : (A.filter fun x => x % p = b).filter (fun x => ∀ q ∈ T, x % q = r q) =
        A.filter (fun x => ∀ q ∈ insert p T, x % q = f q) := by
      ext x
      simp only [mem_filter, forall_mem_insert, and_assoc]
      rw [show f p=b by simp [f]]
      exact and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun q =>
        forall_congr' fun hq => by rw [hs q hq]
    rw [eq]
    have H := h (insert p T) (insert_subset_insert p hT) f hvalid
    rw [prod_insert hpt] at H
    simpa only [div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm] using H

  have split_count (B : ℕ → Finset ℕ) (A P : Finset ℕ) (p : ℕ) :
      ((sift B A (insert p P)).card : ℝ) = (sift B A P).card -
        ∑ b ∈ B p, ((sift B (A.filter (fun x => x%p=b)) P).card : ℝ) := by
    classical
    let W := sift B A P
    have he (b : ℕ) : sift B (A.filter (fun x => x%p=b)) P = W.filter (fun x => x%p=b) := by
      ext x
      simp [sift,W,and_assoc,and_comm]
    have hc : sift B A (insert p P) = W.filter (fun x => x%p ∉ B p) := by
      ext x
      simp [sift,W,and_left_comm,and_comm]
    have hcount := sum_card_fiberwise_eq_card_filter W (B p) (fun x => x%p)
    have htotal := card_filter_add_card_filter_not (s := W) (fun x => x%p ∈ B p)
    rw [hc, eq_sub_iff_add_eq]
    simp_rw [he]
    rw [← Nat.cast_sum, hcount, ← Nat.cast_add, add_comm, htotal]

  have uniform_coprime (X : ℕ) (P : Finset ℕ) (hp : ∀ p ∈ P, 0 < p)
      (hcP : Set.Pairwise (↑P : Set ℕ) Nat.Coprime) :
      Uniform (range X) P X := by
    intro T hT r hr
    have hposT (p : ℕ) (hq : p ∈ T) := hp p (hT hq)
    let M := ∏ p ∈ T, p
    have hM : 0 < M := Finset.prod_pos fun p hq => hposT p hq
    have hn (p : ℕ) (hq : p ∈ T) : id p ≠ 0 := (hposT p hq).ne'
    have hcop : Set.Pairwise (↑T : Set ℕ) Nat.Coprime := by
      intro p hp q hq hne; exact hcP (hT hp) (hT hq) hne
    let c := Nat.chineseRemainderOfFinset r id T hn hcop
    have hc : c.val < M := Nat.chineseRemainderOfFinset_lt_prod r id hn hcop
    let S := (range X).filter fun x => ∀ p ∈ T, x%p=r p
    have lower : X/M ≤ S.card := by
      rw [← card_range (X/M)]
      apply card_le_card_of_injOn (fun t => M*t + c.val)
      · intro t ht
        have ht' := Finset.mem_range.mp ht
        have hle := Nat.mul_le_mul_left M (show t+1 ≤ X/M by omega)
        rw [Nat.mul_add, Nat.mul_one] at hle
        have hd := Nat.mul_div_le X M
        refine mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega),?_⟩
        intro p hq
        have he : c.val % p = r p := Nat.mod_eq_of_modEq (c.property p hq) (hr p hq)
        have hpM : p ∣ M := Finset.dvd_prod_of_mem (fun p : ℕ => p) hq
        have hzero := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hpM t)
        rw [Nat.add_mod,hzero,zero_add,Nat.mod_mod,he]
      · intro i _ j _ h
        exact Nat.eq_of_mul_eq_mul_left hM (Nat.add_right_cancel h)
    have upper : S.card ≤ X/M + 1 := by
      rw [← card_range (X/M + 1)]
      apply card_le_card_of_injOn (fun x => x/M)
      · intro x hx
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hx).1).le))
      · intro x hx y hy h
        have he : x%M = y%M := same_coprime T hcop fun p hq =>
          ((mem_filter.mp hx).2 p hq).trans ((mem_filter.mp hy).2 p hq).symm
        change x/M=y/M at h
        have eq := Nat.mod_add_div x M
        rw [he, h, Nat.mod_add_div] at eq
        exact eq.symm
    have hM' : (0:ℝ) < M := by exact_mod_cast hM
    have hu : (X:ℝ)/M ≤ ↑(X/M)+1 := by
      apply (div_le_iff₀ hM').mpr
      exact_mod_cast (by rw [Nat.mul_comm]; exact (Nat.lt_mul_div_succ X hM).le :
        X ≤ (X/M+1)*M)
    have hl : ((X/M:ℕ):ℝ) ≤ (X:ℝ)/M := by
      apply (le_div_iff₀ hM').mpr
      exact_mod_cast Nat.div_mul_le_self X M
    have hl' : ((X/M:ℕ):ℝ) ≤ S.card := by exact_mod_cast lower
    have hu' : (S.card:ℝ) ≤ ((X/M:ℕ):ℝ)+1 := by exact_mod_cast upper
    rw [← Nat.cast_prod]
    change |(S.card:ℝ)-(X:ℝ)/M| ≤ 1
    rw [abs_le]
    constructor <;> linarith

  have uniform_range (X : ℕ) (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
      Uniform (range X) P X := by
    exact uniform_coprime X P (fun p h => (hp p h).pos) (fun _ ha _ hb hne =>
      (Nat.coprime_primes (hp _ ha) (hp _ hb)).mpr hne)
  exact ⟨@uniform_empty,@uniform_mono,@uniform_restrict,@split_count,@uniform_coprime,@uniform_range⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
/-- Transfer uniform residue counts to sifted sets by deleting a prime at a time. -/
private theorem sieve_estimates :
    let mass (n : ℕ) : ℝ := ∑ d ∈ Ioc 0 n, ArithmeticFunction.vonMangoldt d / d
    let potential (n : ℕ) : ℝ :=
      log (log n) + (mass n - log n - 2/3)/log n
    let sift (B : ℕ → Finset ℕ) (A P : Finset ℕ) : Finset ℕ :=
      A.filter fun x => ∀ p ∈ P, x % p ∉ B p
    let rate (B : ℕ → Finset ℕ) (p : ℕ) : ℝ := (B p).card / (p : ℝ)
    let density (B : ℕ → Finset ℕ) (P : Finset ℕ) : ℝ :=
      ∏ p ∈ P, (1 - rate B p)
    let Uniform (A P : Finset ℕ) (Y : ℝ) : Prop :=
      ∀ T ⊆ P, ∀ r : ℕ → ℕ, (∀ p ∈ T, r p < p) →
        |((A.filter fun x => ∀ p ∈ T, x % p = r p).card : ℝ) -
          Y / (∏ p ∈ T, (p : ℝ))| ≤ 1
    let primesTo (j : ℕ) : Finset ℕ := (Ioc 4 (2^j)).filter Nat.Prime
    let guardLog (t : ℝ) : ℝ :=
      max (log (26/25)) (min (log (3/2)) (log (3/2)+(log (16*log 2)-t)/10))
    let scale (j : ℕ) : ℝ :=
      if j ≤ 8 then j+1 else exp (guardLog (potential (2^j))) * (exp (potential (2^j))/log 2)
    let budget (j N : ℕ) : ℝ := (17*scale j/((N:ℝ)+1))^18
    (∀ {B : ℕ → Finset ℕ} {P : Finset ℕ}
        (_h : ∀ p ∈ P, 5 ≤ p ∧ (B p).card ≤ 4),
        0 < density B P) ∧
    (∀ {j p : ℕ} (_hp : p ∈ primesTo j),
        p.Prime ∧ 5 ≤ p) ∧
    (∀ (B : ℕ → Finset ℕ)
        (_hgood : ∀ p, p.Prime → 5 ≤ p → (B p).card ≤ 4 ∧ ∀ b ∈ B p, b < p)
        (j : ℕ) (_hj : 2 ≤ j) (A : Finset ℕ) (Y : ℝ) (N : ℕ) (_hN : 2^N ≤ Y)
        (_hd : Uniform A (primesTo j) Y),
        |((sift B A (primesTo j)).card : ℝ) - Y * density B (primesTo j)| ≤
          budget j N * Y * density B (primesTo j)) ∧
    (∀ (B : ℕ → Finset ℕ)
        (_hc : ∀ p, p.Prime → 5 ≤ p → (B p).card ≤ 4) (j : ℕ) (_hj : 2 ≤ j),
        1 ≤ (scale j)^18 * density B (primesTo j)) ∧
    (∀ (B : ℕ → Finset ℕ)
        (_hgood : ∀ p, p.Prime → 5 ≤ p → (B p).card ≤ 4 ∧ ∀ b ∈ B p, b < p)
        (j N : ℕ) (_hj : 2 ≤ j) (_hN : 26*j ≤ N+1),
        let S := sift B (range (2^N)) (primesTo j)
        ((2:ℝ)^N * density B (primesTo j) ≤ 4*(S.card:ℝ)) ∧ 16 ≤ S.card) := by
  intro mass potential sift rate density Uniform primesTo guardLog scale budget
  let band (j : ℕ) : Finset ℕ := (Ioc (2^j) (2*2^j)).filter Nat.Prime
  let factor (B : ℕ → Finset ℕ) (p : ℕ) : ℝ :=
    (1+3*rate B p)/(1-rate B p)
  have scale_tail : ∀ {j : ℕ} (_hj : 9 ≤ j),
        scale j ≤ 3/2*(j:ℝ) := @sieve_weights.1
  have scale_pos : ∀ (j : ℕ),
        0 < scale j := @sieve_weights.2.2.1
  have budget_pos : ∀ (j N : ℕ),
        0 < budget j N := @sieve_weights.2.2.2.1
  have budget_large : ∀ {j N : ℕ} (_h : N+1 ≤ 17*(j+1)),
        1 ≤ budget j N := @sieve_weights.2.2.2.2.1
  have budget_restrict : ∀ {j N : ℕ} (_h : 17*(j+1) ≤ N+1),
        budget j (N-(j+1)) ≤ 3*budget j N := @sieve_weights.2.2.2.2.2.1
  have budget_base : ∀ (N : ℕ),
        1 ≤ budget 2 N * 2^N := @sieve_weights.2.2.2.2.2.2.1
  have rate_nonneg : ∀ (B : ℕ → Finset ℕ) (p : ℕ),
        0 ≤ rate B p := @sieve_weights.2.2.2.2.2.2.2.1
  have rate_lt_one : ∀ {B : ℕ → Finset ℕ} {p : ℕ} (_hp : 5 ≤ p) (_hc : (B p).card ≤ 4),
        rate B p < 1 := @sieve_weights.2.2.2.2.2.2.2.2.1
  have factor_ge_one : ∀ {B : ℕ → Finset ℕ} {p : ℕ} (_hp : 5 ≤ p) (_hc : (B p).card ≤ 4),
        1 ≤ factor B p := @sieve_weights.2.2.2.2.2.2.2.2.2.1
  have band_lower : ∀ {j p : ℕ} (_hj : 2 ≤ j) (_hp : p ∈ band j),
        5 ≤ p := @sieve_weights.2.2.2.2.2.2.2.2.2.2.1
  have band_weight : ∀ (B : ℕ → Finset ℕ) (j : ℕ) (_hj : 2 ≤ j)
        (_hc : ∀ p ∈ band j, (B p).card ≤ 4),
        (∏ p ∈ band j, factor B p) ≤ (scale (j+1)/scale j)^18 := @sieve_weights.2.2.2.2.2.2.2.2.2.2.2
  have uniform_empty : ∀ {A P : Finset ℕ} {Y : ℝ} (_h : Uniform A P Y),
        |(A.card : ℝ) - Y| ≤ 1 := @uniform_progressions.1
  have uniform_mono : ∀ {A P Q : Finset ℕ} {Y : ℝ}
        (_h : Uniform A P Y) (_hs : Q ⊆ P),
        Uniform A Q Y := @uniform_progressions.2.1
  have uniform_restrict : ∀ {A P : Finset ℕ} {Y : ℝ} {p b : ℕ}
        (_h : Uniform A (insert p P) Y) (_hn : p ∉ P) (_hb : b < p),
        Uniform (A.filter (fun x => x % p = b)) P (Y/p) := @uniform_progressions.2.2.1
  have split_count : ∀ (B : ℕ → Finset ℕ) (A P : Finset ℕ) (p : ℕ),
        ((sift B A (insert p P)).card : ℝ) = (sift B A P).card -
          ∑ b ∈ B p, ((sift B (A.filter (fun x => x%p=b)) P).card : ℝ) := @uniform_progressions.2.2.2.1
  have uniform_range : ∀ (X : ℕ) (P : Finset ℕ) (_hp : ∀ p ∈ P, p.Prime),
        Uniform (range X) P X := @uniform_progressions.2.2.2.2.2

  have error_step {u v y e old new deleted : ℝ}
      (hu : 0 ≤ u) (hu' : u < 1) (hv : 0 ≤ v) (hy : 0 ≤ y) (he : 0 ≤ e)
      (hold : |old - y*v| ≤ e*y*v) (hsplit : new = old - deleted)
      (hnew : 0 ≤ new) (hdel : 0 ≤ deleted)
      (hrec : 1 ≤ e ∨ |deleted - u*y*v| ≤ 3*e*u*y*v) :
      |new - y*((1-u)*v)| ≤ e*((1+3*u)/(1-u))*y*((1-u)*v) := by
    rw [show e*((1+3*u)/(1-u))*y*((1-u)*v) = e*(1+3*u)*y*v by
      have hne : 1-u ≠ 0 := by linarith
      field_simp]
    rcases hrec with h|h
    · have hm := mul_rate_budget hv hy h hu
      have hlow := mul_nonneg (mul_nonneg (sub_nonneg.mpr h) hy) hv
      have hterm := mul_nonneg (mul_nonneg (mul_nonneg he hu) hy) hv
      have hterm' := mul_nonneg (mul_nonneg hu hy) hv
      rw [abs_le] at hold ⊢
      constructor <;> linarith
    · rw [abs_le] at hold h ⊢
      constructor <;> linarith

  have density_pos {B : ℕ → Finset ℕ} {P : Finset ℕ}
      (h : ∀ p ∈ P, 5 ≤ p ∧ (B p).card ≤ 4) : 0 < density B P :=
    Finset.prod_pos fun p hp => sub_pos.mpr (rate_lt_one (h p hp).1 (h p hp).2)

  have prefix_ok {j p : ℕ} (hp : p ∈ primesTo j) : p.Prime ∧ 5 ≤ p := by
    obtain ⟨h,hp⟩ := mem_filter.mp hp
    exact ⟨hp,(mem_Ioc.mp h).1⟩

  have by_band (B : ℕ → Finset ℕ)
      (hgood : ∀ p, p.Prime → 5 ≤ p → (B p).card ≤ 4 ∧ ∀ b ∈ B p, b < p)
      (j : ℕ) (hj : 2 ≤ j)
      (hprev : ∀ (A : Finset ℕ) (Y : ℝ) (N : ℕ), 2^N ≤ Y → Uniform A (primesTo j) Y →
        |((sift B A (primesTo j)).card : ℝ) - Y * density B (primesTo j)| ≤
          budget j N * Y * density B (primesTo j))
      (T : Finset ℕ) (hT : T ⊆ band j) (A : Finset ℕ) (Y : ℝ) (N : ℕ)
      (hN : 2^N ≤ Y) (hd : Uniform A (primesTo j ∪ T) Y) :
      |((sift B A (primesTo j ∪ T)).card : ℝ) - Y * density B (primesTo j ∪ T)| ≤
        (budget j N * ∏ p ∈ T, factor B p) * Y * density B (primesTo j ∪ T) := by
    induction T using Finset.induction_on generalizing A Y N with
    | empty => simpa using hprev A Y N hN (by simpa using hd)
    | @insert p T hp ih =>
      obtain ⟨hpb,hT'⟩ := insert_subset_iff.mp hT
      have h5 := band_lower hj hpb
      obtain ⟨hrange,hprime⟩ := mem_filter.mp hpb
      obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hrange
      obtain ⟨hcard,hres⟩ := hgood p hprime h5
      let P := primesTo j ∪ T
      have hnot : p ∉ P := by
        intro hmem
        obtain h|h := mem_union.mp hmem
        · exact (Nat.not_le_of_gt hlo) (mem_Ioc.mp (mem_filter.mp h).1).2
        · exact hp h
      have hP (q : ℕ) (hq : q ∈ P) : 5 ≤ q ∧ (B q).card ≤ 4 := by
        obtain h|h := mem_union.mp hq
        · obtain ⟨hpr,h5q⟩ := prefix_ok h
          exact ⟨h5q,(hgood q hpr h5q).1⟩
        · have hq' := hT' h
          exact ⟨band_lower hj hq',(hgood q (mem_filter.mp hq').2 (band_lower hj hq')).1⟩
      let W := ∏ q ∈ T, factor B q
      have hw : 1 ≤ W := Finset.one_le_prod fun q hq =>
        factor_ge_one (band_lower hj (hT' hq)) (hgood q (mem_filter.mp (hT' hq)).2
          (band_lower hj (hT' hq))).1
      have hy : 0 < Y := lt_of_lt_of_le (by positivity) hN
      have hv := density_pos hP
      have hbudget := budget_pos j N
      have hem : 0 ≤ budget j N * W := mul_nonneg hbudget.le (by linarith)
      rw [union_insert] at hd ⊢
      have hprev' := ih hT' A Y N hN (uniform_mono hd (subset_insert p P))
      have hden : density B (insert p P) = (1-rate B p)*density B P := prod_insert hnot
      rw [prod_insert hp, mul_comm (factor B p), ← mul_assoc (budget j N), hden]
      let F (b : ℕ) : ℝ := (sift B (A.filter (fun x => x%p=b)) P).card
      apply error_step (rate_nonneg B p) (rate_lt_one h5 hcard) hv.le hy.le hem hprev'
        (split_count B A P p) (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
      rcases le_total (N+1) (17*(j+1)) with hshort|hlong
      · exact Or.inl (one_le_mul_of_one_le_of_one_le (budget_large hshort) hw)
      right
      apply fibers_error F p (density B P) (budget j N*W) Y
      intro b hb
      have hrs := uniform_restrict hd hnot (hres b hb)
      have hshift : (2:ℝ)^(N-(j+1)) ≤ Y/p := by
        apply (le_div_iff₀ (by exact_mod_cast hprime.pos : (0:ℝ) < p)).mpr
        have hp' : (p:ℝ) ≤ 2^(j+1) := by exact_mod_cast (by rw [pow_succ']; exact hhi : p ≤ 2^(j+1))
        calc
          _ ≤ (2:ℝ)^(N-(j+1)) * 2^(j+1) := by gcongr
          _ = 2^N := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
          _ ≤ _ := hN
      have hc := ih hT' _ _ _ hshift hrs
      apply hc.trans
      have hw' : 0 ≤ W := by linarith
      have he := mul_le_mul_of_nonneg_right (budget_restrict hlong) hw'
      rw [mul_assoc] at he
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (by positivity)) hv.le

  have next_primes (j : ℕ) (hj : 2 ≤ j) :
      primesTo (j+1) = primesTo j ∪ band j := by
    have hD : 4 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hj
    unfold primesTo band
    rw [pow_succ', ← filter_union, Ioc_union_Ioc_eq_Ioc hD (by omega)]

  have band_cost (B : ℕ → Finset ℕ) (j N : ℕ) (hj : 2 ≤ j)
      (hc : ∀ p ∈ band j, (B p).card ≤ 4) :
      budget j N * (∏ p ∈ band j, factor B p) ≤ budget (j+1) N := by
    apply (mul_le_mul_of_nonneg_left (band_weight B j hj hc) (budget_pos j N).le).trans
    unfold budget
    rw [← mul_pow]
    have hj0 := scale_pos j
    exact le_of_eq (by congr 1; field_simp)

  have discrepancy (B : ℕ → Finset ℕ)
      (hgood : ∀ p, p.Prime → 5 ≤ p → (B p).card ≤ 4 ∧ ∀ b ∈ B p, b < p)
      (j : ℕ) (hj : 2 ≤ j) (A : Finset ℕ) (Y : ℝ) (N : ℕ) (hN : 2^N ≤ Y)
      (hd : Uniform A (primesTo j) Y) :
      |((sift B A (primesTo j)).card : ℝ) - Y * density B (primesTo j)| ≤
        budget j N * Y * density B (primesTo j) := by
    induction j, hj using Nat.le_induction generalizing A Y N with
    | base =>
      have h := uniform_empty hd
      have hb := (budget_base N).trans (mul_le_mul_of_nonneg_left hN (budget_pos 2 N).le)
      rw [show primesTo 2=∅ by decide]
      simpa [sift,density] using (h.trans hb)
    | succ j hj ih =>
      have hc (p : ℕ) (hp : p ∈ band j) := (hgood p (mem_filter.mp hp).2 (band_lower hj hp)).1
      have hy : 0 < Y := lt_of_lt_of_le (by positivity) hN
      have hv : 0 < density B (primesTo (j+1)) := density_pos (fun p hp =>
        ⟨(prefix_ok hp).2,(hgood p (prefix_ok hp).1 (prefix_ok hp).2).1⟩)
      rw [next_primes j hj] at hd hv ⊢
      exact (by_band B hgood j hj ih (band j) (Subset.refl _) A Y N hN hd).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (band_cost B j N hj hc) hy.le) hv.le)

  have density_lower (B : ℕ → Finset ℕ)
      (hc : ∀ p, p.Prime → 5 ≤ p → (B p).card ≤ 4) (j : ℕ) (hj : 2 ≤ j) :
      1 ≤ (scale j)^18 * density B (primesTo j) := by
    induction j, hj using Nat.le_induction with
    | base => rw [show primesTo 2 = ∅ by decide]; norm_num [density,scale]
    | succ j hj ih =>
      have hcard (p : ℕ) (hp : p ∈ band j) := hc p (mem_filter.mp hp).2 (band_lower hj hp)
      have hpos := density_pos (B := B) (P := primesTo j) (fun p hp =>
        ⟨(prefix_ok hp).2,hc p (prefix_ok hp).1 (prefix_ok hp).2⟩)
      have hpos' := density_pos (B := B) (P := band j) fun p hp => ⟨band_lower hj hp,hcard p hp⟩
      have hdis : Disjoint (primesTo j) (band j) := by
        apply disjoint_filter_filter
        exact Ioc_disjoint_Ioc_of_le le_rfl
      have hstep : 1 ≤ ((scale (j+1)/scale j)^18) * density B (band j) := by
        apply le_trans _ (mul_le_mul_of_nonneg_right (band_weight B j hj hcard) hpos'.le)
        unfold density
        rw [← prod_mul_distrib]
        apply Finset.one_le_prod
        intro p hp
        unfold factor; rw [ div_mul_cancel₀ _ (sub_pos.mpr (rate_lt_one (band_lower hj hp) (hcard p hp))).ne']
        linarith [rate_nonneg B p]
      have h := one_le_mul_of_one_le_of_one_le ih hstep
      rw [next_primes j hj, show density B (primesTo j ∪ band j) =
        density B (primesTo j) * density B (band j) from prod_union hdis]
      apply h.trans
      have hj0 := scale_pos j
      apply le_of_eq
      rw [div_pow]
      field_simp

  have plentiful (B : ℕ → Finset ℕ)
      (hgood : ∀ p, p.Prime → 5 ≤ p → (B p).card ≤ 4 ∧ ∀ b ∈ B p, b < p)
      (j N : ℕ) (hj : 2 ≤ j) (hN : 26*j ≤ N+1) :
      let S := sift B (range (2^N)) (primesTo j)
      ((2:ℝ)^N * density B (primesTo j) ≤ 4*(S.card:ℝ)) ∧ 16 ≤ S.card := by
    intro S
    let V := density B (primesTo j)
    have hv : 0 < V := density_pos (fun p hp =>
      ⟨(prefix_ok hp).2,(hgood p (prefix_ok hp).1 (prefix_ok hp).2).1⟩)
    have hlen : (2:ℝ)^N ≤ ((2^N:ℕ):ℝ) := by simp
    have hd := discrepancy B hgood j hj _ _ N hlen (uniform_range _ _ fun p hp => (prefix_ok hp).1)
    push_cast at hd
    change |(S.card:ℝ)-2^N*V| ≤ budget j N * 2^N*V at hd
    have hsb : scale j ≤ 3/2*(j:ℝ) := by
      by_cases he : j ≤ 8
      · have ht : (2:ℝ) ≤ j := by exact_mod_cast hj
        unfold scale; rw [if_pos he]; linarith
      exact scale_tail (by omega)
    have hbudget : budget j N ≤ 3/4 := by
      have hp := scale_pos j
      have hr : 17*scale j/((N:ℝ)+1) ≤ 51/52 := by
        have h : (26:ℝ)*j ≤ (N:ℝ)+1 := by exact_mod_cast hN
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      exact (pow_le_pow_left₀ (by positivity) hr 18).trans (by norm_num)
    have hhalf : (2:ℝ)^N * V ≤ 4*(S.card:ℝ) := by
      have hh := mul_le_mul_of_nonneg_right hbudget (show 0 ≤ (2:ℝ)^N * V by positivity)
      linarith [(abs_le.mp hd).1]
    refine ⟨hhalf,?_⟩
    have hsize : 64*(scale j)^18 ≤ (2:ℝ)^N := by
      have hj' (i : ℕ) (hi : 2 ≤ i) : 3/2*(i:ℝ) ≤ 2^i := by
        induction i, hi using Nat.le_induction with
        | base => norm_num
        | succ i hi ih =>
          have ht : (2:ℝ) ≤ i := by exact_mod_cast hi
          rw [pow_succ]; push_cast; linarith only [ih, ht]
      have hscale := hsb.trans (hj' j hj)
      have hpos := scale_pos j
      calc
        _ ≤ 64*((2:ℝ)^j)^18 := by gcongr
        _ = 2^(6+j*18) := by rw [pow_add (2:ℝ) 6,pow_mul (2:ℝ) j]; norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    have hden : 1 ≤ (scale j)^18 * V := density_lower B (fun p hp h5 => (hgood p hp h5).1) j hj
    have hs : (16:ℝ) ≤ S.card := by
      linarith [mul_le_mul_of_nonneg_right hsize hv.le]
    exact_mod_cast hs
  exact ⟨@density_pos,@prefix_ok,@discrepancy,@density_lower,@plentiful⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
private theorem root_safety :
    let primesTo (j : ℕ) : Finset ℕ := (Ioc 4 (2^j)).filter Nat.Prime
    let forbidden (n p : ℕ) : Finset ℕ :=
      (range p).filter fun a =>
        let x : ZMod p := a
        6*x*((n : ZMod p)-3*x)=1 ∨ 6*x*((n : ZMod p)-3*x) = -1
    (∀ (n p : ℕ) (_hp : p.Prime) (_h5 : 5 ≤ p),
        (forbidden n p).card ≤ 4 ∧ ∀ b ∈ forbidden n p, b < p) ∧
    (∀ {n a j : ℕ} (_ha : 0 < a) (_hlt : 3*a < n)
        (_hs : ∀ p ∈ primesTo j, a%p ∉ forbidden n p),
        ∀ p, p.Prime → p ≤ 2^j → ¬ p ∣ 6*a*(n-3*a)-1 ∧ ¬ p ∣ 6*a*(n-3*a)+1) := by
  intro primesTo forbidden

  have forbidden_ok (n p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
      (forbidden n p).card ≤ 4 ∧ ∀ b ∈ forbidden n p, b < p := by
    let inst : Fact p.Prime := ⟨hp⟩
    let S := {x : ZMod p | 6*x*((n : ZMod p)-3*x)=1 ∨ 6*x*((n : ZMod p)-3*x) = -1}.toFinset
    have hlt (b : ℕ) (hb : b ∈ forbidden n p) := mem_range.mp (mem_filter.mp hb).1
    refine ⟨le_trans (b := S.card) ?_ (bad_card h5 n),hlt⟩
    apply card_le_card_of_injOn (fun x : ℕ => (x : ZMod p))
    · intro b hb
      change (b : ZMod p) ∈ S
      simpa only [S,Set.mem_toFinset,Set.mem_ofPred_eq] using (mem_filter.mp hb).2
    · intro a ha b hb h
      exact ((ZMod.natCast_eq_natCast_iff a b p).mp h).eq_of_lt_of_lt (hlt a ha) (hlt b hb)

  have safe_split {n a j : ℕ} (ha : 0 < a) (hlt : 3*a < n)
      (hs : ∀ p ∈ primesTo j, a%p ∉ forbidden n p) :
      ∀ p, p.Prime → p ≤ 2^j → ¬ p ∣ 6*a*(n-3*a)-1 ∧ ¬ p ∣ 6*a*(n-3*a)+1 := by
    intro p hp hpz
    let inst : Fact p.Prime := ⟨hp⟩
    let v := 6*a*(n-3*a)
    have hv : 0 < v := Nat.mul_pos (by omega) (by omega)
    have safe : (v : ZMod p) ≠ 1 ∧ (v : ZMod p) ≠ -1 := by
      by_cases h5 : 5 ≤ p
      · have hmem : p ∈ primesTo j := mem_filter.mpr ⟨mem_Ioc.mpr ⟨h5,hpz⟩,hp⟩
        apply not_or.mp
        intro h
        apply hs p hmem
        apply mem_filter.mpr
        refine ⟨mem_range.mpr (Nat.mod_lt a hp.pos),?_⟩
        have hc : ((a%p : ℕ) : ZMod p) = (a : ZMod p) :=
          (ZMod.natCast_eq_natCast_iff' ..).mpr (Nat.mod_mod _ _)
        have he : (v : ZMod p) = 6*(a : ZMod p)*((n : ZMod p)-3*a) := by
          dsimp [v]; push_cast [Nat.cast_sub hlt.le]; rfl
        rw [he] at h
        simpa only [hc] using h
      · have hd : p ∣ 6 := by
          have hl := hp.two_le
          have hu : p ≤ 4 := by omega
          have h4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hp
          rcases show p = 2 ∨ p = 3 by omega with rfl|rfl <;> decide
        have hdiv : p ∣ v := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
        rw [(ZMod.natCast_eq_zero_iff ..).mpr hdiv]; simp
    change ¬ p ∣ v-1 ∧ ¬ p ∣ v+1
    constructor
    · intro h
      have he := (ZMod.natCast_eq_zero_iff _ p).mpr h
      rw [Nat.cast_sub (by omega), Nat.cast_one, sub_eq_zero] at he
      exact safe.1 he
    · intro h
      have he := (ZMod.natCast_eq_zero_iff _ p).mpr h
      rw [Nat.cast_add, Nat.cast_one] at he
      exact safe.2 (eq_neg_of_add_eq_zero_left he)
  exact ⟨@forbidden_ok,@safe_split⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
theorem power_sieve (n j : ℕ) (hj : 2 ≤ j) (hn : 2^(26*j+1) ≤ n) :
    ∃ A : Finset ℕ, 15 ≤ A.card ∧ ∀ a ∈ A, 0 < a ∧ 3*a < n ∧
      ∀ p, p.Prime → p ≤ 2^j → ¬ p ∣ 6*a*(n-3*a)-1 ∧ ¬ p ∣ 6*a*(n-3*a)+1 := by
  let sift (B : ℕ → Finset ℕ) (A P : Finset ℕ) : Finset ℕ :=
    A.filter fun x => ∀ p ∈ P, x % p ∉ B p
  let rate (B : ℕ → Finset ℕ) (p : ℕ) : ℝ := (B p).card / (p : ℝ)
  let density (B : ℕ → Finset ℕ) (P : Finset ℕ) : ℝ :=
    ∏ p ∈ P, (1 - rate B p)
  let primesTo (j : ℕ) : Finset ℕ := (Ioc 4 (2^j)).filter Nat.Prime
  let forbidden (n p : ℕ) : Finset ℕ :=
    (range p).filter fun a =>
      let x : ZMod p := a
      6*x*((n : ZMod p)-3*x)=1 ∨ 6*x*((n : ZMod p)-3*x) = -1
  have plentiful : ∀ (B : ℕ → Finset ℕ)
        (_hgood : ∀ p, p.Prime → 5 ≤ p → (B p).card ≤ 4 ∧ ∀ b ∈ B p, b < p)
        (j N : ℕ) (_hj : 2 ≤ j) (_hN : 26*j ≤ N+1),
        let S := sift B (range (2^N)) (primesTo j)
        ((2:ℝ)^N * density B (primesTo j) ≤ 4*(S.card:ℝ)) ∧ 16 ≤ S.card := @sieve_estimates.2.2.2.2
  have forbidden_ok : ∀ (n p : ℕ) (_hp : p.Prime) (_h5 : 5 ≤ p),
        (forbidden n p).card ≤ 4 ∧ ∀ b ∈ forbidden n p, b < p := @root_safety.1
  have safe_split : ∀ {n a j : ℕ} (_ha : 0 < a) (_hlt : 3*a < n)
        (_hs : ∀ p ∈ primesTo j, a%p ∉ forbidden n p),
        ∀ p, p.Prime → p ≤ 2^j → ¬ p ∣ 6*a*(n-3*a)-1 ∧ ¬ p ∣ 6*a*(n-3*a)+1 := @root_safety.2
  let N := 26*j-1
  let S := sift (forbidden n) (range (2^N)) (primesTo j)
  have hc : 16 ≤ S.card := (plentiful (forbidden n) (forbidden_ok n) j N hj (by dsimp [N]; omega)).2
  have hspace : 4*2^N ≤ n := by
    rw [show 4*2^N = 2^(26*j+1) by
      rw [show 26*j+1=2+N by dsimp [N]; omega,pow_add]; rfl]
    exact hn
  refine ⟨S.erase 0,?_,?_⟩
  · by_cases hm : 0 ∈ S
    · rw [card_erase_of_mem hm]; omega
    · rw [erase_eq_of_notMem hm]; omega
  · intro a ha
    obtain ⟨h0,hmem⟩ := mem_erase.mp ha
    obtain ⟨hr,hs⟩ := mem_filter.mp hmem
    have hlt := mem_range.mp hr
    exact ⟨by omega, by omega, safe_split (by omega) (by omega) hs⟩

theorem uniform_cutoff (n : ℕ) (hn : 357 < n) :
    ∃ z : ℕ, 0 < z ∧ n < z^30 ∧ ∃ A : Finset ℕ, 15 ≤ A.card ∧ ∀ a ∈ A,
      0 < a ∧ 3*a < n ∧
      ∀ p, p.Prime → p ≤ z → ¬ p ∣ 6*a*(n-3*a)-1 ∧ ¬ p ∣ 6*a*(n-3*a)+1 := by
  have hn0 : n ≠ 0 := by omega
  by_cases h₁ : n < 2^16
  · exact ⟨3,by decide,h₁.trans_le (by decide),wheel_splits 3 n
      (lt_of_le_of_lt (by decide +kernel) hn)⟩
  by_cases h₂ : n < 2^69
  · exact ⟨5,by decide,h₂.trans_le (by decide),wheel_splits 5 n (wheel_room 5 n (le_of_not_gt h₁))⟩
  by_cases h₃ : n < 2^148
  · exact ⟨32,by decide,h₃.trans_le (by decide),wheel_splits 32 n (lt_of_lt_of_le (by decide +kernel : 3*primorial 32*15 < 2^69) (le_of_not_gt h₂))⟩
  by_cases h₃' : n < 2^181
  · exact ⟨80,by decide,h₃'.trans_le (by decide),wheel_splits 80 n
      (lt_of_lt_of_le (by decide +kernel : 3*primorial 80*15 < 2^148) (le_of_not_gt h₃))⟩
  let L := Nat.log 2 n
  by_cases h₄ : L < 209
  · have hmid := Nat.lt_pow_of_log_lt (by decide : 1 < 2) (show Nat.log 2 n < 209 from h₄)
    exact ⟨131,by decide,hmid.trans_le (by decide),wheel_splits 131 n
      (lt_of_lt_of_le (by decide +kernel : 3*primorial 131*15 < 2^181) (le_of_not_gt h₃'))⟩
  let j := (L-1)/26
  have hj : 7 ≤ j := by dsimp [j]; omega
  have hscale : 2^(26*j+1) ≤ n := (Nat.le_log_iff_pow_le (by decide) hn0).mp
    (show 26*j+1 ≤ L by dsimp [j]; omega)
  have hu : n < (2^j)^30 := by
    have hnext : n < 2^(L+1) := Nat.lt_pow_succ_log_self (by decide) n
    rw [← pow_mul]
    exact hnext.trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [j]; omega))
  exact ⟨2^j,by positivity,hu,power_sieve n j (by omega) hscale⟩

theorem almost_splits (n : ℕ) (hn : 357 < n) :
    ∃ A : Finset ℕ, 15 ≤ A.card ∧ ∀ a ∈ A, 0 < a ∧ 3*a < n ∧
      Nat.IsAtMostAlmostPrime 59 (6*a*(n-3*a)-1) ∧
      Nat.IsAtMostAlmostPrime 59 (6*a*(n-3*a)+1) := by
  obtain ⟨z,hz,hbound,A,hcard,hA⟩ := uniform_cutoff n hn
  have hu : n^2 < z^(59+1) := by
    rw [show 59+1=30*2 by decide,pow_mul]
    exact Nat.pow_lt_pow_left hbound (by decide)
  refine ⟨A,hcard,?_⟩
  intro a ha
  obtain ⟨h0,hlt,hs⟩ := hA a ha
  let b := n-3*a
  have hb : 0 < b := by dsimp [b]; omega
  have he : n=3*a+b := by dsimp [b]; omega
  have hv : 2 ≤ 6*a*b := le_trans (show 2 ≤ 6*a by omega) (Nat.le_mul_of_pos_right _ hb)
  have hsize : 6*a*b+1 < n^2 := by rw [he]; nlinarith
  exact ⟨h0,hlt,both_almost hz hv (hsize.trans hu) hs⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
private theorem pair_facts :
    let forbidden (n p : ℕ) : Finset ℕ :=
      (range p).filter fun a =>
        let x : ZMod p := a
        6*x*((n : ZMod p)-3*x)=1 ∨ 6*x*((n : ZMod p)-3*x) = -1
    let center (n a : ℕ) := 6*a*(n-3*a)
    let pairValue (n a : ℕ) := (center n a)^2 - 1
    (∀ {n a : ℕ} (_ha : 0 < a) (_hb : 3*a < n),
        2 ≤ center n a ∧ center n a + 1 < n^2) ∧
    (∀ {n a : ℕ} (_ha : 0 < a) (_hb : 3*a < n),
        pairValue n a = (center n a-1)*(center n a+1)) ∧
    (∀ {n a p : ℕ} (_ha : 0 < a) (_hb : 3*a < n)
        (_hd : p ∣ pairValue n a),
        (center n a : ZMod p)^2 = 1) ∧
    (∀ {n a : ℕ} (_hb : 3*a < n) (p : ℕ),
        (center n a : ZMod p) = 6*a*((n:ZMod p)-3*a)) ∧
    (∀ {n a p : ℕ} (_ha : 0 < a) (_hb : 3*a < n)
        (_hp : p.Prime) (_hd : p ∣ pairValue n a),
        a%p ∈ forbidden n p) ∧
    (∀ {n a : ℕ} (_hb : 3*a < n),
        (center n a : ℤ) = 6*a*((n:ℤ)-3*a)) ∧
    (∀ {n a p : ℕ} (_ha : 0 < a) (_han : 3*a < n)
        (_hp : p.Prime) (_hp2 : 2 < p) (_hd : p^2 ∣ pairValue n a),
        p^2 ∣ center n a-1 ∨ p^2 ∣ center n a+1) := by
  intro forbidden center pairValue

  have center_bounds {n a : ℕ} (ha : 0 < a) (hb : 3*a < n) :
      2 ≤ center n a ∧ center n a + 1 < n^2 := by
    let b := n-3*a
    have hpos : 0 < b := by dsimp [b]; omega
    have he : n = 3*a+b := by dsimp [b]; omega
    change 2 ≤ 6*a*b ∧ 6*a*b+1 < n^2
    refine ⟨le_trans (show 2 ≤ 6*a by omega) (Nat.le_mul_of_pos_right _ hpos),?_⟩
    rw [he]; nlinarith

  have pair_eq {n a : ℕ} (ha : 0 < a) (hb : 3*a < n) :
      pairValue n a = (center n a-1)*(center n a+1) := by
    have h := (center_bounds ha hb).1
    unfold pairValue
    rw [Nat.sub_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one,pow_two]; omega

  have root_mod {n a p : ℕ} (ha : 0 < a) (hb : 3*a < n)
      (hd : p ∣ pairValue n a) : (center n a : ZMod p)^2 = 1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    have hc := (center_bounds ha hb).1
    unfold pairValue at h
    rw [Nat.cast_sub (by nlinarith),Nat.cast_pow,Nat.cast_one, sub_eq_zero] at h
    exact h

  have center_mod {n a : ℕ} (hb : 3*a < n) (p : ℕ) :
      (center n a : ZMod p) = 6*a*((n:ZMod p)-3*a) := by
    unfold center
    push_cast [Nat.cast_sub hb.le]
    rfl

  have bad_residue {n a p : ℕ} (ha : 0 < a) (hb : 3*a < n)
      (hp : p.Prime) (hd : p ∣ pairValue n a) : a%p ∈ forbidden n p := by
    let inst : Fact p.Prime := ⟨hp⟩
    have h := root_mod ha hb hd
    rw [center_mod hb p,sq_eq_one_iff] at h
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt a hp.pos),?_⟩
    have hr : ((a%p : ℕ) : ZMod p) = a :=
      (ZMod.natCast_eq_natCast_iff' ..).mpr (Nat.mod_mod _ _)
    simpa only [hr] using h

  have center_int {n a : ℕ} (hb : 3*a < n) :
      (center n a : ℤ) = 6*a*((n:ℤ)-3*a) := by
    unfold center
    push_cast [Nat.cast_sub hb.le]
    rfl

  have square_side {n a p : ℕ} (ha : 0 < a) (han : 3*a < n)
      (hp : p.Prime) (hp2 : 2 < p) (hd : p^2 ∣ pairValue n a) :
      p^2 ∣ center n a-1 ∨ p^2 ∣ center n a+1 := by
    rw [pair_eq ha han] at hd
    by_cases h : p ∣ center n a-1
    · have hh : ¬p ∣ center n a+1 := by
        intro h'
        have hsub := Nat.dvd_sub h' h
        rw [show center n a+1-(center n a-1)=2 by
          have ht := (center_bounds ha han).1
          omega] at hsub
        exact Nat.not_dvd_of_pos_of_lt (by decide) hp2 hsub
      exact Or.inl (hp.prime.pow_dvd_of_dvd_mul_right 2 hh hd)
    · exact Or.inr (hp.prime.pow_dvd_of_dvd_mul_left 2 h hd)
  exact ⟨@center_bounds,@pair_eq,@root_mod,@center_mod,@bad_residue,@center_int,@square_side⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
private theorem sieve_residues :
    let mass (n : ℕ) : ℝ := ∑ d ∈ Ioc 0 n, ArithmeticFunction.vonMangoldt d / d
    let potential (n : ℕ) : ℝ :=
      log (log n) + (mass n - log n - 2/3)/log n
    let sift (B : ℕ → Finset ℕ) (A P : Finset ℕ) : Finset ℕ :=
      A.filter fun x => ∀ p ∈ P, x % p ∉ B p
    let rate (B : ℕ → Finset ℕ) (p : ℕ) : ℝ := (B p).card / (p : ℝ)
    let density (B : ℕ → Finset ℕ) (P : Finset ℕ) : ℝ :=
      ∏ p ∈ P, (1 - rate B p)
    let primesTo (j : ℕ) : Finset ℕ := (Ioc 4 (2^j)).filter Nat.Prime
    let guardLog (t : ℝ) : ℝ :=
      max (log (26/25)) (min (log (3/2)) (log (3/2)+(log (16*log 2)-t)/10))
    let scale (j : ℕ) : ℝ :=
      if j ≤ 8 then j+1 else exp (guardLog (potential (2^j))) * (exp (potential (2^j))/log 2)
    let budget (j N : ℕ) : ℝ := (17*scale j/((N:ℝ)+1))^18
    let forbidden (n p : ℕ) : Finset ℕ :=
      (range p).filter fun a =>
        let x : ZMod p := a
        6*x*((n : ZMod p)-3*x)=1 ∨ 6*x*((n : ZMod p)-3*x) = -1
    let medium (j k : ℕ) : Finset ℕ := (Ioc (2^j) (2^k)).filter Nat.Prime
    let center (n a : ℕ) := 6*a*(n-3*a)
    let pairValue (n a : ℕ) := (center n a)^2 - 1
    let survivors (n j N : ℕ) : Finset ℕ :=
      sift (forbidden n) (range (2^N)) (primesTo j)
    let expected (n j N : ℕ) : ℝ := 2^N * density (forbidden n) (primesTo j)
    let positiveSieve (n j N : ℕ) := (survivors n j N).erase 0
    (∀ {j k p : ℕ} (_h : p ∈ medium j k),
        p.Prime ∧ 2^j < p ∧ p ≤ 2^k) ∧
    (∀ (n j N : ℕ),
        0 < expected n j N) ∧
    (∀ (n j N : ℕ) (_hj : 9 ≤ j) (_hn : 33*j ≤ N+1 ∨ (650 ≤ j ∧ 23*j ≤ N+1)),
        99/100 * expected n j N ≤ (survivors n j N).card) ∧
    (∀ {n j N a : ℕ} (_hn : 4*2^N ≤ n)
        (_ha : a ∈ positiveSieve n j N),
        0 < a ∧ 3*a < n ∧ a < 2^N) ∧
    (∀ {n j k N p b : ℕ} (_hj : 9 ≤ j)
        (_hn : k + 33*j ≤ N+1 ∨ (650 ≤ j ∧ k + 23*j ≤ N+1)) (_hp : p ∈ medium j k) (_hb : b < p),
        (((survivors n j N).filter (fun x => x%p=b)).card : ℝ) ≤
          101/100 * expected n j N / p) ∧
    (∀ {n j k N p b : ℕ} (_hj : 9 ≤ j)
        {e : ℝ} (_hn : k ≤ N) (_hc : budget j (N-k) ≤ e) (_hp : p ∈ medium j k) (_hb : b < p),
        (((survivors n j N).filter (fun x => x%p=b)).card : ℝ) ≤
          (1+e) * expected n j N / p) ∧
    (∀ {n a N j : ℕ} (_hspace : 4*2^N ≤ n) (_ha : a ∈ positiveSieve n j N),
        ∀ p, p.Prime → p ≤ 2^j → ¬ p ∣ pairValue n a) ∧
    (∀ {n j k N p b : ℕ} (_hj : 9 ≤ j)
        (_hn : k + 33*j ≤ N+1 ∨ (650 ≤ j ∧ k + 23*j ≤ N+1)) (_hp : p ∈ medium j k) (_hs : p^2 ≤ 2^k) (_hb : b < p^2),
        (((positiveSieve n j N).filter (fun x => x%(p^2)=b)).card : ℝ) ≤
          101/100 * expected n j N / (p:ℝ)^2) ∧
    (∀ {n j N m : ℕ} (_hj : 9 ≤ j) (_hm : m+9*j+16 ≤ N),
        65536*2^m ≤ expected n j N) ∧
    (∀ {n j N m : ℕ} (_hj : 650 ≤ j) (_hm : m+j+32 ≤ N),
        4294967296*2^m ≤ expected n j N) ∧
    (∀ {n j N M : ℕ} (_hj : 650 ≤ j) (_hl : 34*j ≤ Nat.log 2 n)
        (_hn : n < 2^(N+5)) (_hN : 34*j ≤ N) (_hM : expected n j N / 400 < M),
        100*n < M * (Nat.log 2 n)^4 ∧ n^251 < M^252) := by
  intro mass potential sift rate density primesTo guardLog scale budget forbidden medium center pairValue survivors expected positiveSieve
  let Uniform (A P : Finset ℕ) (Y : ℝ) : Prop :=
    ∀ T ⊆ P, ∀ r : ℕ → ℕ, (∀ p ∈ T, r p < p) →
      |((A.filter fun x => ∀ p ∈ T, x % p = r p).card : ℝ) -
        Y / (∏ p ∈ T, (p : ℝ))| ≤ 1
  have prime_cost : ∀ (s t : ℕ) (_hs : 256 ≤ s) (_ht : s ≤ t) (c : ℝ) (_hc : c ≤ 1/log t),
        (∑ p ∈ (Ioc s t).filter Nat.Prime, (1-c*log p)/p)
          ≤ log (log t/log s) - c*(log t-log s) + 5/3 * (1/log s - c) := @prime_estimates.2.2
  have scale_tail : ∀ {j : ℕ} (_hj : 9 ≤ j),
        scale j ≤ 3/2*(j:ℝ) := @sieve_weights.1
  have scale_late : ∀ {j : ℕ} (_hj : 650 ≤ j),
        scale j ≤ 26/25*(j:ℝ) := @sieve_weights.2.1
  have scale_pos : ∀ (j : ℕ),
        0 < scale j := @sieve_weights.2.2.1
  have uniform_restrict : ∀ {A P : Finset ℕ} {Y : ℝ} {p b : ℕ}
        (_h : Uniform A (insert p P) Y) (_hn : p ∉ P) (_hb : b < p),
        Uniform (A.filter (fun x => x % p = b)) P (Y/p) := @uniform_progressions.2.2.1
  have uniform_coprime : ∀ (X : ℕ) (P : Finset ℕ) (_hp : ∀ p ∈ P, 0 < p)
        (_hcP : Set.Pairwise (↑P : Set ℕ) Nat.Coprime),
        Uniform (range X) P X := @uniform_progressions.2.2.2.2.1
  have uniform_range : ∀ (X : ℕ) (P : Finset ℕ) (_hp : ∀ p ∈ P, p.Prime),
        Uniform (range X) P X := @uniform_progressions.2.2.2.2.2
  have density_pos : ∀ {B : ℕ → Finset ℕ} {P : Finset ℕ}
        (_h : ∀ p ∈ P, 5 ≤ p ∧ (B p).card ≤ 4),
        0 < density B P := @sieve_estimates.1
  have prefix_ok : ∀ {j p : ℕ} (_hp : p ∈ primesTo j),
        p.Prime ∧ 5 ≤ p := @sieve_estimates.2.1
  have discrepancy : ∀ (B : ℕ → Finset ℕ)
        (_hgood : ∀ p, p.Prime → 5 ≤ p → (B p).card ≤ 4 ∧ ∀ b ∈ B p, b < p)
        (j : ℕ) (_hj : 2 ≤ j) (A : Finset ℕ) (Y : ℝ) (N : ℕ) (_hN : 2^N ≤ Y)
        (_hd : Uniform A (primesTo j) Y),
        |((sift B A (primesTo j)).card : ℝ) - Y * density B (primesTo j)| ≤
          budget j N * Y * density B (primesTo j) := @sieve_estimates.2.2.1
  have density_lower : ∀ (B : ℕ → Finset ℕ)
        (_hc : ∀ p, p.Prime → 5 ≤ p → (B p).card ≤ 4) (j : ℕ) (_hj : 2 ≤ j),
        1 ≤ (scale j)^18 * density B (primesTo j) := @sieve_estimates.2.2.2.1
  have forbidden_ok : ∀ (n p : ℕ) (_hp : p.Prime) (_h5 : 5 ≤ p),
        (forbidden n p).card ≤ 4 ∧ ∀ b ∈ forbidden n p, b < p := @root_safety.1
  have safe_split : ∀ {n a j : ℕ} (_ha : 0 < a) (_hlt : 3*a < n)
        (_hs : ∀ p ∈ primesTo j, a%p ∉ forbidden n p),
        ∀ p, p.Prime → p ≤ 2^j → ¬ p ∣ 6*a*(n-3*a)-1 ∧ ¬ p ∣ 6*a*(n-3*a)+1 := @root_safety.2
  have pair_eq : ∀ {n a : ℕ} (_ha : 0 < a) (_hb : 3*a < n),
        pairValue n a = (center n a-1)*(center n a+1) := @pair_facts.2.1

  have medium_mem {j k p : ℕ} (h : p ∈ medium j k) :
      p.Prime ∧ 2^j < p ∧ p ≤ 2^k := ⟨(mem_filter.mp h).2,mem_Ioc.mp (mem_filter.mp h).1⟩

  have budget_small {j N : ℕ} (hj : 9 ≤ j) (hn : 33*j ≤ N+1 ∨ (650 ≤ j ∧ 23*j ≤ N+1)) :
      budget j N ≤ 1/100 := by
    have hs := scale_pos j
    have hr : 17*scale j/((N:ℝ)+1) ≤ 17/22 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      rcases hn with h|⟨hj',h⟩
      · have h' : (33:ℝ)*j ≤ (N:ℝ)+1 := by exact_mod_cast h
        linarith [scale_tail hj]
      · have h' : (23:ℝ)*j ≤ (N:ℝ)+1 := by exact_mod_cast h
        linarith [scale_late hj',Nat.cast_nonneg (α:=ℝ) j]
    exact (pow_le_pow_left₀ (by positivity) hr 18).trans (by norm_num)

  have expected_pos (n j N : ℕ) : 0 < expected n j N :=
    mul_pos (by positivity) (density_pos fun p hp =>
      ⟨(prefix_ok hp).2,(forbidden_ok n p (prefix_ok hp).1 (prefix_ok hp).2).1⟩)

  have many_survivors (n j N : ℕ) (hj : 9 ≤ j) (hn : 33*j ≤ N+1 ∨ (650 ≤ j ∧ 23*j ≤ N+1)) :
      99/100 * expected n j N ≤ (survivors n j N).card := by
    have hlen : (2:ℝ)^N ≤ ((2^N:ℕ):ℝ) := by simp
    have hd := discrepancy (forbidden n) (forbidden_ok n) j (by omega) _ _ N hlen
      (uniform_range _ _ fun p hp => (prefix_ok hp).1)
    push_cast at hd
    change |((survivors n j N).card:ℝ)-expected n j N| ≤ _ at hd
    rw [mul_assoc] at hd
    change _ ≤ budget j N * expected n j N at hd
    have he := mul_le_mul_of_nonneg_right (budget_small hj hn) (expected_pos n j N).le
    linarith [(abs_le.mp hd).1]

  have member_bounds {n j N a : ℕ} (hn : 4*2^N ≤ n)
      (ha : a ∈ positiveSieve n j N) : 0 < a ∧ 3*a < n ∧ a < 2^N := by
    obtain ⟨h0,h⟩ := mem_erase.mp ha
    have hlt := mem_range.mp (mem_filter.mp h).1
    omega

  have residue_count {n j k N p b : ℕ} (hj : 9 ≤ j)
      (hn : k + 33*j ≤ N+1 ∨ (650 ≤ j ∧ k + 23*j ≤ N+1)) (hp : p ∈ medium j k) (hb : b < p) :
      (((survivors n j N).filter (fun x => x%p=b)).card : ℝ) ≤
        101/100 * expected n j N / p := by
    obtain ⟨hpr,hl,hu⟩ := medium_mem hp
    have hm : p ∉ primesTo j := fun h => (Nat.not_le_of_gt hl) (mem_Ioc.mp (mem_filter.mp h).1).2
    have hpos : (0:ℝ) < p := by exact_mod_cast hpr.pos
    have hun := uniform_range (2^N) (insert p (primesTo j)) (by
      intro q hq
      rcases mem_insert.mp hq with rfl|h
      · exact hpr
      · exact (prefix_ok h).1)
    have hd := uniform_restrict hun hm hb
    push_cast at hd
    have hlen : (2:ℝ)^(N-k) ≤ 2^N / (p:ℝ) := by
      rw [le_div_iff₀ hpos]
      have hle : (p:ℝ) ≤ 2^k := by exact_mod_cast hu
      exact (mul_le_mul_of_nonneg_left hle (by positivity : (0:ℝ) ≤ 2^(N-k))).trans
        (by rw [←pow_add,Nat.sub_add_cancel (by omega)])
    have heq : (survivors n j N).filter (fun x => x%p=b) =
        sift (forbidden n) ((range (2^N)).filter fun x => x%p=b) (primesTo j) := by
      ext; simp [survivors,sift,and_assoc,and_comm]
    rw [heq]
    have h := (abs_le.mp (discrepancy (forbidden n) (forbidden_ok n) j (by omega) _ _ _ hlen hd)).2
    have hc := budget_small hj (show 33*j ≤ N-k+1 ∨ (650 ≤ j ∧ 23*j ≤ N-k+1) by omega)
    have hc' := mul_le_mul_of_nonneg_right hc (div_pos (expected_pos n j N) hpos).le
    unfold expected at hc' ⊢
    simp only [div_eq_mul_inv] at h hc' ⊢
    linarith

  have short_residue {n j k N p b : ℕ} (hj : 9 ≤ j)
      {e : ℝ} (hn : k ≤ N) (hc : budget j (N-k) ≤ e) (hp : p ∈ medium j k) (hb : b < p) :
      (((survivors n j N).filter (fun x => x%p=b)).card : ℝ) ≤
        (1+e) * expected n j N / p := by
    obtain ⟨hpr,hl,hu⟩ := medium_mem hp
    have hm : p ∉ primesTo j := fun h => (Nat.not_le_of_gt hl) (mem_Ioc.mp (mem_filter.mp h).1).2
    have hpos : (0:ℝ) < p := by exact_mod_cast hpr.pos
    have hun := uniform_range (2^N) (insert p (primesTo j)) (by
      intro q hq
      rcases mem_insert.mp hq with rfl|h
      · exact hpr
      · exact (prefix_ok h).1)
    have hd := uniform_restrict hun hm hb
    push_cast at hd
    have hlen : (2:ℝ)^(N-k) ≤ 2^N / (p:ℝ) := by
      rw [le_div_iff₀ hpos]
      have hle : (p:ℝ) ≤ 2^k := by exact_mod_cast hu
      exact (mul_le_mul_of_nonneg_left hle (by positivity : (0:ℝ) ≤ 2^(N-k))).trans
        (by rw [←pow_add,Nat.sub_add_cancel (by omega)])
    have heq : (survivors n j N).filter (fun x => x%p=b) =
        sift (forbidden n) ((range (2^N)).filter fun x => x%p=b) (primesTo j) := by
      ext; simp [survivors,sift,and_assoc,and_comm]
    rw [heq]
    have h := (abs_le.mp (discrepancy (forbidden n) (forbidden_ok n) j (by omega) _ _ _ hlen hd)).2
    have hc' := mul_le_mul_of_nonneg_right hc (div_pos (expected_pos n j N) hpos).le
    unfold expected at hc' ⊢
    simp only [div_eq_mul_inv] at h hc' ⊢
    linarith

  have rough_pair {n a N j : ℕ} (hspace : 4*2^N ≤ n) (ha : a ∈ positiveSieve n j N) :
      ∀ p, p.Prime → p ≤ 2^j → ¬ p ∣ pairValue n a := by
    obtain ⟨h0,hlt,_⟩ := member_bounds hspace ha
    have hs := safe_split h0 hlt (mem_filter.mp (mem_erase.mp ha).2).2
    intro p hp hpz
    rw [pair_eq h0 hlt,hp.dvd_mul]
    exact not_or.mpr (hs p hp hpz)

  have square_residue_count {n j k N p b : ℕ} (hj : 9 ≤ j)
      (hn : k + 33*j ≤ N+1 ∨ (650 ≤ j ∧ k + 23*j ≤ N+1)) (hp : p ∈ medium j k) (hs : p^2 ≤ 2^k) (hb : b < p^2) :
      (((positiveSieve n j N).filter (fun x => x%(p^2)=b)).card : ℝ) ≤
        101/100 * expected n j N / (p:ℝ)^2 := by
    obtain ⟨hpr,hl,_⟩ := medium_mem hp
    let d := p^2
    have hd : 0 < d := pow_pos hpr.pos _
    have hp' : p ≤ d := Nat.le_self_pow (by decide) _
    have hm : d ∉ primesTo j := fun h =>
      (Nat.not_le_of_gt hl) (hp'.trans (mem_Ioc.mp (mem_filter.mp h).1).2)
    have hc (r : ℕ) (hr : r ∈ primesTo j) : d.Coprime r :=
      ((Nat.coprime_primes hpr (prefix_ok hr).1).mpr (by
        have h := (mem_Ioc.mp (mem_filter.mp hr).1).2; omega)).pow_left 2
    have hpos : (0:ℝ) < d := by exact_mod_cast hd
    have hun := uniform_coprime (2^N) (insert d (primesTo j)) (by
      intro q hq
      rcases mem_insert.mp hq with rfl|h
      · exact hd
      · exact (prefix_ok h).1.pos) (by
        intro r hr s ht hne
        rcases mem_insert.mp hr with rfl|hr <;> rcases mem_insert.mp ht with rfl|ht
        · contradiction
        · exact hc s ht
        · exact (hc r hr).symm
        · exact (Nat.coprime_primes (prefix_ok hr).1 (prefix_ok ht).1).mpr hne)
    have hres := uniform_restrict hun hm hb
    rw [show ((2^N:ℕ):ℝ)=2^N by simp] at hres
    have hlen : (2:ℝ)^(N-k) ≤ 2^N / (d:ℝ) := by
      rw [le_div_iff₀ hpos]
      have hle : (d:ℝ) ≤ 2^k := by exact_mod_cast hs
      exact (mul_le_mul_of_nonneg_left hle (by positivity : (0:ℝ) ≤ 2^(N-k))).trans
        (by rw [←pow_add,Nat.sub_add_cancel (by omega)])
    have hsub : (positiveSieve n j N).filter (fun x => x%(p^2)=b) ⊆
        sift (forbidden n) ((range (2^N)).filter fun x => x%d=b) (primesTo j) := by
      intro x hx
      obtain ⟨ha,hb'⟩ := mem_filter.mp hx
      obtain ⟨hr,hs'⟩ := mem_filter.mp (mem_erase.mp ha).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hr,hb'⟩,hs'⟩
    apply (Nat.cast_le.mpr (card_le_card hsub)).trans
    have h := (abs_le.mp (discrepancy (forbidden n) (forbidden_ok n) j (by omega) _ _ _ hlen hres)).2
    have hbudget := budget_small hj (show 33*j ≤ N-k+1 ∨ (650 ≤ j ∧ 23*j ≤ N-k+1) by omega)
    have hc' := mul_le_mul_of_nonneg_right hbudget (div_pos (expected_pos n j N) hpos).le
    rw [←Nat.cast_pow]
    change _ ≤ 101/100 * expected n j N / (d:ℝ)
    unfold expected at hc' ⊢
    simp only [div_eq_mul_inv] at h hc' ⊢
    linarith

  have scale_square {j : ℕ} (hj : 9 ≤ j) : scale j ^ 2 ≤ 2^j := by
    have h : (3/2 * (j:ℝ))^2 ≤ 2^j := by
      induction j, hj using Nat.le_induction with
      | base => norm_num
      | succ j hj ih =>
        rw [pow_succ (2:ℝ) j]
        push_cast
        have h' : (9:ℝ) ≤ j := by exact_mod_cast hj
        nlinarith
    exact (pow_le_pow_left₀ (scale_pos j).le (scale_tail hj) 2).trans h

  have large_density {n j N m : ℕ} (hj : 9 ≤ j) (hm : m+9*j+16 ≤ N) :
      65536*2^m ≤ expected n j N := by
    have hV : 0 < density (forbidden n) (primesTo j) := density_pos fun p hp =>
      ⟨(prefix_ok hp).2,(forbidden_ok n p (prefix_ok hp).1 (prefix_ok hp).2).1⟩
    have hl := density_lower (forbidden n) (fun p hp h5 => (forbidden_ok n p hp h5).1) j (by omega)
    have hsize : 65536*2^m*(scale j)^18 ≤ 2^N := by
      calc
        _ = 65536*2^m*((scale j)^2)^9 := by rw [← pow_mul]
        _ ≤ 65536*2^m*((2:ℝ)^j)^9 := by gcongr; exact scale_square hj
        _ = 2^(16+m+j*9) := by rw [pow_add (2:ℝ) (16+m),pow_mul,pow_add]; norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    unfold expected
    have h₁ := mul_le_mul_of_nonneg_right hsize hV.le
    have h₂ := mul_le_mul_of_nonneg_left hl (by positivity : (0:ℝ) ≤ 65536*2^m)
    linarith

  have scale_eighteen {j : ℕ} (hj : 650 ≤ j) : scale j ^ 18 ≤ 2^j := by
    have h : (3/2 * (j:ℝ))^18 ≤ 2^j := by
      induction j, hj using Nat.le_induction with
      | base =>
        apply le_trans (b := (2:ℝ)^200) (by norm_num)
        exact pow_le_pow_right₀ (by norm_num) (by decide)
      | succ j hj ih =>
        rw [pow_succ (2:ℝ) j]
        push_cast
        have h' : (650:ℝ) ≤ j := by exact_mod_cast hj
        calc
          _ ≤ ((3/2 * (j:ℝ))*(33/32))^18 := by
            apply pow_le_pow_left₀ (by positivity)
            linarith
          _ ≤ _ := by rw [mul_pow]; exact mul_le_mul ih (by norm_num) (by positivity) (by positivity)
    exact (pow_le_pow_left₀ (scale_pos j).le (scale_tail (by omega)) 18).trans h

  have late_density {n j N m : ℕ} (hj : 650 ≤ j) (hm : m+j+32 ≤ N) :
      4294967296*2^m ≤ expected n j N := by
    have hV : 0 < density (forbidden n) (primesTo j) := density_pos fun p hp =>
      ⟨(prefix_ok hp).2,(forbidden_ok n p (prefix_ok hp).1 (prefix_ok hp).2).1⟩
    have hl := density_lower (forbidden n) (fun p hp h5 => (forbidden_ok n p hp h5).1) j (by omega)
    have hsize : 4294967296*2^m*(scale j)^18 ≤ 2^N := by
      calc
        _ ≤ 4294967296*2^m*((2:ℝ)^j) := mul_le_mul_of_nonneg_left (scale_eighteen hj) (by positivity)
        _ = 2^(32+m+j) := by rw [pow_add (2:ℝ) (32+m),pow_add]; norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    unfold expected
    have h₁ := mul_le_mul_of_nonneg_right hsize hV.le
    have h₂ := mul_le_mul_of_nonneg_left hl (by positivity : (0:ℝ) ≤ 4294967296*2^m)
    linarith

  have initial_density (B : ℕ → Finset ℕ)
      (hc : ∀ p, p.Prime → 5 ≤ p → (B p).card ≤ 4) :
      1 ≤ 512 * density B (primesTo 8) := by
    have hbase : (∏ p ∈ primesTo 8, p) ≤ 512 * (∏ p ∈ primesTo 8, (p-4)) := by decide +kernel
    have hpos : 0 < ∏ p ∈ primesTo 8, (p:ℝ) :=
      prod_pos fun p hp => by exact_mod_cast (prefix_ok hp).1.pos
    have hl : ∏ p ∈ primesTo 8, ((p-4:ℕ):ℝ) ≤
        density B (primesTo 8) * ∏ p ∈ primesTo 8, (p:ℝ) := by
      unfold density
      rw [← prod_mul_distrib]
      refine prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun p hp => ?_
      obtain ⟨hpr,h5⟩ := prefix_ok hp
      have h4 : 4 ≤ p := by omega
      have hcard : ((B p).card:ℝ) ≤ 4 := by exact_mod_cast hc p hpr h5
      have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hpr.ne_zero
      unfold rate; rw [Nat.cast_sub h4,sub_mul,div_mul_cancel₀ _ hp0]
      push_cast; linarith
    have hb : (∏ p ∈ primesTo 8, (p:ℝ)) ≤ 512 * ∏ p ∈ primesTo 8, ((p-4:ℕ):ℝ) := by
      have h := (Nat.cast_le (α := ℝ)).mpr hbase
      rw [Nat.cast_prod,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_prod] at h
      exact h
    apply le_of_mul_le_mul_right _ hpos
    linarith

  have density_fourth (B : ℕ → Finset ℕ)
      (hc : ∀ p, p.Prime → 5 ≤ p → (B p).card ≤ 4) {j : ℕ} (hj : 8 ≤ j) :
      1 ≤ (j:ℝ)^4 * density B (primesTo j) := by
    let P := medium 8 j
    have hle : (2:ℕ)^8 ≤ 2^j := Nat.pow_le_pow_right (by decide) hj
    have hset : primesTo j = primesTo 8 ∪ P := by
      unfold primesTo P medium
      rw [← filter_union, Ioc_union_Ioc_eq_Ioc (by decide) hle]
    have hd : Disjoint (primesTo 8) P := by
      apply disjoint_filter_filter
      exact Ioc_disjoint_Ioc_of_le le_rfl
    have hV : 0 < density B P := density_pos (by
      intro p hp
      obtain ⟨hpr,hl,_⟩ := medium_mem hp
      have h5 : 5 ≤ p := by omega
      exact ⟨h5,hc p hpr h5⟩)
    have hpos (p : ℕ) (hp : p ∈ P) : 0 < 1-rate B p := by
      obtain ⟨hpr,hl,_⟩ := medium_mem hp
      unfold rate; rw [sub_pos,div_lt_one (by exact_mod_cast hpr.pos : (0:ℝ) < p)]
      have h := hc p hpr (by omega)
      exact_mod_cast (show (B p).card < p by omega)
    have hlog : -(4*(∑ p ∈ P, (1:ℝ)/p)+20*(∑ p ∈ P, (1:ℝ)/p^2)) ≤
        log (density B P) := by
      unfold density
      rw [Real.log_prod (fun p hp => (hpos p hp).ne'),mul_sum,mul_sum,←sum_add_distrib,←sum_neg_distrib]
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hpr,hl,_⟩ := medium_mem hp
      apply log_density_term
      · exact_mod_cast hl.le
      · unfold rate; rw [div_mul_cancel₀ _ (by exact_mod_cast hpr.ne_zero : (p:ℝ) ≠ 0)]
        exact_mod_cast hc p hpr (by omega)
    have hj' : (8:ℝ) ≤ j := by exact_mod_cast hj
    have hj0 : (0:ℝ) < j := by linarith
    have h₂ : (∑ p ∈ P, (1:ℝ)/p^2) ≤ 1/256 := by
      apply le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => div_nonneg (by norm_num) (sq_nonneg _)))
      have h := sum_sq_inv (2^8) (2^j) (by decide) hle
      exact (h.trans (sub_le_self _ (by positivity))).trans (by norm_num)
    have h₁ : (∑ p ∈ P, (1:ℝ)/p) ≤ log j - 3*log 2 + 31/100 := by
      have h := prime_cost (2^8) (2^j) (by decide) hle 0 (by
        have hpos : 0 < log ((2^j:ℕ):ℝ) :=
          Real.log_pos (by exact_mod_cast (show 1 < (2:ℕ)^j by omega))
        exact (one_div_pos.mpr hpos).le)
      have ha : log ((2^8:ℕ):ℝ) = 8*log 2 := by rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_ofNat]
      have hb : log ((2^j:ℕ):ℝ) = j*log 2 := by push_cast; rw [Real.log_pow]
      have hln := Real.log_two_gt_d9
      have heq : log ((j:ℝ)*log 2/(8*log 2)) = log j - 3*log 2 := by
        rw [mul_div_mul_right _ _ (by linarith : log 2 ≠ 0), Real.log_div hj0.ne' (by norm_num)]
        rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]; norm_num
      rw [ha,hb,heq] at h
      simp only [zero_mul,sub_zero] at h
      have hsmall : 5/3*(1/(8*log 2)) ≤ 31/100 := by
        have h2 : 0 < log 2 := by linarith
        field_simp; linarith
      exact h.trans (by linarith)
    have hx : (512:ℝ) ≤ j^4 * density B P := by
      apply (Real.log_le_log_iff (by norm_num) (by positivity)).mp
      rw [Real.log_mul (by positivity) hV.ne',show (512:ℝ)=2^9 by norm_num,Real.log_pow,Real.log_pow]
      push_cast
      linarith [Real.log_two_gt_d9]
    have hstart := initial_density B hc
    have hstartpos : 0 ≤ density B (primesTo 8) := by linarith
    rw [hset,show density B (primesTo 8 ∪ P) = density B (primesTo 8) * density B P from prod_union hd]
    linarith [mul_le_mul_of_nonneg_right hx hstartpos]

  have lower_count {n j N M : ℕ} (hj : 650 ≤ j) (hl : 34*j ≤ Nat.log 2 n)
      (hn : n < 2^(N+5)) (hN : 34*j ≤ N) (hM : expected n j N / 400 < M) :
      100*n < M * (Nat.log 2 n)^4 ∧ n^251 < M^252 := by
    have hv := density_fourth (forbidden n) (fun p hp h5 => (forbidden_ok n p hp h5).1)
      (by omega : 8 ≤ j)
    have hx : (2:ℝ)^N ≤ j^4 * expected n j N := by
      unfold expected
      linarith [mul_le_mul_of_nonneg_left hv (by positivity : (0:ℝ) ≤ 2^N)]
    have hjp : (0:ℝ)<j := by exact_mod_cast (show 0 < j by omega)
    have hs : (2:ℕ)^N < j^4 * (400*M) := by
      have hh := mul_lt_mul_of_pos_left ((div_lt_iff₀ (by norm_num)).mp hM)
        (by positivity : (0:ℝ)<(j:ℝ)^4)
      exact_mod_cast (show (2:ℝ)^N < (j:ℝ)^4 * (400*(M:ℝ)) by linarith)
    constructor
    · calc
        _ < 100*2^(N+5) := Nat.mul_lt_mul_of_pos_left hn (by decide)
        _ = 3200*2^N := by rw [pow_add]; ring
        _ ≤ 3200*(j^4 * (400*M)) := Nat.mul_le_mul_left _ hs.le
        _ ≤ M*(34*j)^4 := by ring_nf; omega
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 4)
    · exact abundance hj hN hn hs
  exact ⟨@medium_mem,@expected_pos,@many_survivors,@member_bounds,@residue_count,@short_residue,@rough_pair,@square_residue_count,@large_density,@late_density,@lower_count⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
/-- For repeated roots, charge the residue twice. Only cubes then require removal. -/
private theorem double_roots :
    let forbidden (n p : ℕ) : Finset ℕ :=
      (range p).filter fun a =>
        let x : ZMod p := a
        6*x*((n : ZMod p)-3*x)=1 ∨ 6*x*((n : ZMod p)-3*x) = -1
    let center (n a : ℕ) := 6*a*(n-3*a)
    let pairValue (n a : ℕ) := (center n a)^2 - 1
    let critical (n p a : ℕ) : Prop := (6:ZMod p)*a = n
    let _criticalDecidable (n p a : ℕ) : Decidable (critical n p a) :=
      inferInstanceAs (Decidable ((6:ZMod p)*a = n))
    let highPower (n p a : ℕ) : Prop := p^2 ∣ pairValue n a ∧ (critical n p a → p^3 ∣ pairValue n a)
    let heavy (n p : ℕ) := (forbidden n p).filter (critical n p)
    (∀ {n p : ℕ} (_hp : p.Prime) (_h7 : 7 ≤ p)
        (A : Finset ℕ) (_hA : ∀ a ∈ A, 0 < a ∧ 3*a < n ∧ highPower n p a),
        (A.image fun a => a%(p^2)).card ≤ 4) ∧
    (∀ (n p : ℕ) (_hp : p.Prime) (_h7 : 7 ≤ p),
        (forbidden n p).card + (heavy n p).card ≤ 4) := by
  intro forbidden center pairValue critical _criticalDecidable highPower heavy
  have forbidden_ok : ∀ (n p : ℕ) (_hp : p.Prime) (_h5 : 5 ≤ p),
        (forbidden n p).card ≤ 4 ∧ ∀ b ∈ forbidden n p, b < p := @root_safety.1
  have center_bounds : ∀ {n a : ℕ} (_ha : 0 < a) (_hb : 3*a < n),
        2 ≤ center n a ∧ center n a + 1 < n^2 := @pair_facts.1
  have root_mod : ∀ {n a p : ℕ} (_ha : 0 < a) (_hb : 3*a < n)
        (_hd : p ∣ pairValue n a),
        (center n a : ZMod p)^2 = 1 := @pair_facts.2.2.1
  have center_int : ∀ {n a : ℕ} (_hb : 3*a < n),
        (center n a : ℤ) = 6*a*((n:ℤ)-3*a) := @pair_facts.2.2.2.2.2.1

  have quotient_mod {n a b p : ℕ} (ha : 0 < a) (han : 3*a < n)
      (hb : 0 < b) (hbn : 3*b < n) (hp : p.Prime) (h7 : 7 ≤ p)
      (hda : highPower n p a) (hdb : highPower n p b)
      (he : (center n a : ZMod p) = center n b) :
      a%(p^2) = b%(p^2) ∨ (p:ℤ)^2 ∣ (n:ℤ)-3*(a+b) := by
    let inst : Fact p.Prime := ⟨hp⟩
    have hpr := Nat.prime_iff_prime_int.mp hp
    have hr := root_mod ha han ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hda.1)
    have hzero : (center n a : ZMod p) ≠ 0 := by
      intro h; rw [h,zero_pow (by decide : 2 ≠ 0)] at hr; exact zero_ne_one hr
    have hcast (i : ℕ) (hi : 0 < i) (hi' : i < p) : (i:ZMod p) ≠ 0 :=
      fun h => (Nat.not_dvd_of_pos_of_lt hi hi') ((ZMod.natCast_eq_zero_iff _ _).mp h)
    have h2 : (2:ZMod p) ≠ 0 := hcast 2 (by decide) (by omega)
    have h6 : (6:ZMod p) ≠ 0 := hcast 6 (by decide) (by omega)
    let D : ℤ := 6*((center n a:ℤ)+center n b)
    have hcop : IsCoprime (p:ℤ) D := by
      apply hpr.coprime_iff_not_dvd.mpr
      intro hd
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hd
      unfold D at h
      push_cast at h
      rw [←he,←two_mul] at h
      exact (mul_ne_zero h6 (mul_ne_zero h2 hzero)) h
    have hdiff (k : ℕ) (h₁ : p^k ∣ pairValue n a) (h₂ : p^k ∣ pairValue n b) :
        (p:ℤ)^k ∣ (b-(a:ℤ))*((n:ℤ)-3*(a+b)) := by
      have hdiv := dvd_sub (Int.natCast_dvd_natCast.mpr h₂) (Int.natCast_dvd_natCast.mpr h₁)
      have hca := (center_bounds ha han).1
      have hcb := (center_bounds hb hbn).1
      unfold pairValue at hdiv
      rw [Nat.cast_pow,Nat.cast_sub (by nlinarith),
        Nat.cast_sub (by nlinarith),Nat.cast_pow,Nat.cast_pow] at hdiv
      apply hcop.pow_left.dvd_of_dvd_mul_right
      have heq : (b-(a:ℤ))*((n:ℤ)-3*(a+b))*D =
          ((center n b:ℤ)^2-↑(1:ℕ))-((center n a:ℤ)^2-↑(1:ℕ)) := by
        unfold D; rw [center_int hbn, center_int han]; ring
      rw [heq]; exact hdiv
    have hh := split_dvd_square hp (hdiff 2 hda.1 hdb.1) (by
      intro h₁ h₂
      have hr₁ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr h₁
      have hr₂ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr h₂
      push_cast at hr₁ hr₂
      exact hdiff 3 (hda.2 (by unfold critical; linear_combination -hr₂ - 3*hr₁))
        (hdb.2 (by unfold critical; linear_combination -hr₂ + 3*hr₁)))
    rcases hh with h|h
    · left; apply Nat.modEq_iff_dvd.mpr; rwa [Nat.cast_pow]
    · exact Or.inr h

  have two_residues {n p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p)
      (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a ∧ 3*a < n ∧ highPower n p a)
      (hs : ∀ a ∈ A, ∀ b ∈ A, (center n a : ZMod p) = center n b) :
      (A.image fun a => a%(p^2)).card ≤ 2 := by
    rcases A.eq_empty_or_nonempty with rfl|⟨a,ha⟩
    · simp
    let R := A.image fun a => a%(p^2)
    let r := a%(p^2)
    have hdis (b : ℕ) (hb : b ∈ A) (hr : b%(p^2) ≠ r) : (p:ℤ)^2 ∣ (n:ℤ)-3*(a+b) := by
      obtain ⟨h0,hl,hd⟩ := hA a ha
      obtain ⟨hb0,hbl,hbd⟩ := hA b hb
      exact (quotient_mod h0 hl hb0 hbl hp h7 hd hbd (hs a ha b hb)).resolve_left
        (Ne.symm hr)
    have hu : (R.erase r).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨hx',hx⟩ := mem_erase.mp hx
      obtain ⟨hy',hy⟩ := mem_erase.mp hy
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hy
      have h := dvd_sub (hdis b hb hx') (hdis c hc hy')
      rw [show ((n:ℤ)-3*(a+b))-(n-3*(a+c))=3*(c-(b:ℤ)) by ring] at h
      have h3 : ¬ (p:ℤ) ∣ 3 := by
        exact_mod_cast Nat.not_dvd_of_pos_of_lt (by decide : 0 < (3:ℕ)) (by omega : 3 < p)
      apply Nat.modEq_iff_dvd.mpr
      rw [Nat.cast_pow]
      exact ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr h3).pow_left.dvd_of_dvd_mul_left h
    have hr : r ∈ R := mem_image_of_mem _ ha
    rw [card_erase_of_mem hr] at hu
    change R.card ≤ 2
    omega

  have high_residues {n p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p)
      (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a ∧ 3*a < n ∧ highPower n p a) :
      (A.image fun a => a%(p^2)).card ≤ 4 := by
    let inst : Fact p.Prime := ⟨hp⟩
    let T (r : ZMod p) := A.filter fun a => (center n a : ZMod p) = r
    have bound (r : ZMod p) : ((T r).image fun a => a%(p^2)).card ≤ 2 :=
      two_residues hp h7 _ (fun a ha => hA a (mem_filter.mp ha).1)
        (fun _ ha _ hb => (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    have hsplit : A = T 1 ∪ T (-1) := by
      ext a
      simp only [T,mem_union,mem_filter]
      constructor
      · intro ha
        obtain ⟨h0,hlt,hd⟩ := hA a ha
        have hr := root_mod h0 hlt ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hd.1)
        rcases sq_eq_one_iff.mp hr with h|h
        · exact Or.inl ⟨ha,h⟩
        · exact Or.inr ⟨ha,h⟩
      · tauto
    rw [hsplit,image_union]
    exact le_trans (card_union_le _ _) (Nat.add_le_add (bound _) (bound _))

  have root_multiplicity_bound (n p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) :
      (forbidden n p).card + (heavy n p).card ≤ 4 := by
    let inst : Fact p.Prime := ⟨hp⟩
    have h5 : 5 ≤ p := by omega
    obtain ⟨hcard,hb⟩ := forbidden_ok n p hp h5
    have h6 : (6:ZMod p) ≠ 0 :=
      fun h => (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 6) (by omega : 6 < p))
        ((ZMod.natCast_eq_zero_iff 6 p).mp h)
    have hsingle : (heavy n p).card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b h
      obtain ⟨ha,h₁⟩ := mem_filter.mp ha
      obtain ⟨hb',h₂⟩ := mem_filter.mp h
      unfold critical at h₁ h₂
      have he : (a:ZMod p) = b := mul_left_cancel₀ h6 (h₁.trans h₂.symm)
      exact ((ZMod.natCast_eq_natCast_iff ..).mp he).eq_of_lt_of_lt (hb a ha) (hb b hb')
    rcases (heavy n p).eq_empty_or_nonempty with he|⟨a,ha⟩
    · rw [he,card_empty,Nat.add_zero]; exact hcard
    obtain ⟨ha,hcrit⟩ := mem_filter.mp ha
    unfold critical at hcrit
    have he : 6*(a:ZMod p)*((n:ZMod p)-3*a)=1 ∨ 6*(a:ZMod p)*((n:ZMod p)-3*a)= -1 :=
      (mem_filter.mp ha).2
    have hdis : (n:ZMod p)^2-2 = 0 ∨ (n:ZMod p)^2+2 = 0 := by
      have hid : (n:ZMod p)^2 = 2*(6*(a:ZMod p)*(n-3*a)) := by rw [←hcrit]; ring
      rcases he with h|h
      · left; rw [hid,h]; ring
      · right; rw [hid,h]; ring
    let S := {x : ZMod p | 6*x*((n : ZMod p)-3*x)=1 ∨ 6*x*((n : ZMod p)-3*x) = -1}.toFinset
    have hs : (forbidden n p).card ≤ S.card := by
      apply card_le_card_of_injOn (fun x : ℕ => (x : ZMod p))
      · intro b hb'
        change (b : ZMod p) ∈ S
        simpa only [S,Set.mem_toFinset,Set.mem_ofPred_eq] using (mem_filter.mp hb').2
      · intro x hx y hy h
        exact ((ZMod.natCast_eq_natCast_iff x y p).mp h).eq_of_lt_of_lt (hb x hx) (hb y hy)
    have hx : (S.card:ℤ) = 2 + quadraticChar (ZMod p) ((n:ZMod p)^2-2) +
        quadraticChar (ZMod p) ((n:ZMod p)^2+2) := excluded_residues h5 (n:ZMod p)
    have hbound (x : ZMod p) : quadraticChar (ZMod p) x ≤ 1 := by
      rcases quadraticChar_isQuadratic (ZMod p) x with h|h|h <;> omega
    have h₁ := hbound ((n : ZMod p)^2-2)
    have h₂ := hbound ((n : ZMod p)^2+2)
    rcases hdis with hd|hd <;> rw [hd] at hx <;> simp only [quadraticChar_zero] at hx <;> omega
  exact ⟨@high_residues,@root_multiplicity_bound⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
/-- Linear weights charge the factors up to the second cutoff. -/
private theorem weight_estimates :
    let forbidden (n p : ℕ) : Finset ℕ :=
      (range p).filter fun a =>
        let x : ZMod p := a
        6*x*((n : ZMod p)-3*x)=1 ∨ 6*x*((n : ZMod p)-3*x) = -1
    let cost (U p : ℕ) : ℝ := 1 - (1 / log U) * log p
    let center (n a : ℕ) := 6*a*(n-3*a)
    let pairValue (n a : ℕ) := (center n a)^2 - 1
    let critical (n p a : ℕ) : Prop := (6:ZMod p)*a = n
    let _criticalDecidable (n p a : ℕ) : Decidable (critical n p a) :=
      inferInstanceAs (Decidable ((6:ZMod p)*a = n))
    let highPower (n p a : ℕ) : Prop := p^2 ∣ pairValue n a ∧ (critical n p a → p^3 ∣ pairValue n a)
    let _highPowerDecidable (n p a : ℕ) : Decidable (highPower n p a) := by
      unfold highPower; infer_instance
    let heavy (n p : ℕ) := (forbidden n p).filter (critical n p)
    let visits (n p a : ℕ) : ℝ :=
      (if a%p ∈ forbidden n p then 1 else 0) + (if a%p ∈ heavy n p then 1 else 0)
    let weight (n z U a : ℕ) : ℝ :=
      ∑ p ∈ (Ioc z U).filter Nat.Prime, visits n p a * cost U p
    let exceptional (n z U : ℕ) (A : Finset ℕ) :=
      ((Ioc z U).filter Nat.Prime).biUnion (fun p => A.filter (highPower n p))
    (∀ {U p : ℕ} (_hp : p.Prime) (_hu : p ≤ U),
        0 ≤ cost U p) ∧
    (∀ (n z U a : ℕ),
        0 ≤ weight n z U a) ∧
    (∀ {n p : ℕ} (_hp : p.Prime) (_h7 : 7 ≤ p)
        (A : Finset ℕ) (C : ℝ) (_h0 : 0 ≤ C)
        (_hC : ∀ b, b < p → ((A.filter fun x => x%p=b).card:ℝ) ≤ C),
        ∑ a ∈ A, visits n p a ≤ 4*C) ∧
    (∀ {n z U : ℕ} (_hz : 6 ≤ z)
        (A : Finset ℕ) {Y δ C : ℝ} (_hy : 0 ≤ Y) (_hd : 0 ≤ δ)
        (_hC : ∀ p ∈ (Ioc z U).filter Nat.Prime, ∀ b, b < p →
          ((A.filter fun x => x%p=b).card:ℝ) ≤ Y/p+δ)
        (_hwt : (∑ p ∈ (Ioc z U).filter Nat.Prime, cost U p / p) ≤ C),
        ∑ a ∈ A, weight n z U a ≤ 4*(Y*C+δ*U)) ∧
    (∀ {n z U : ℕ} (_hz : 6 ≤ z) (A : Finset ℕ)
        (_hA : ∀ a ∈ A, 0 < a ∧ 3*a < n)
        (F : ℕ → ℝ) (_h0 : ∀ p ∈ (Ioc z U).filter Nat.Prime, 0 ≤ F p)
        (_hC : ∀ p ∈ (Ioc z U).filter Nat.Prime, ∀ b, b < p^2 →
          ((A.filter fun x => x%(p^2)=b).card:ℝ) ≤ F p),
        ((exceptional n z U A).card:ℝ) ≤ 4 * ∑ p ∈ (Ioc z U).filter Nat.Prime, F p) ∧
    (∀ {n z U a : ℕ} (_ha : 0 < a) (_hb : 3*a < n)
        (_hu : 1 < U) (_hr : ∀ p, p.Prime → p ≤ z → ¬ p ∣ pairValue n a)
        (_hf : ∀ p ∈ (Ioc z U).filter Nat.Prime, ¬ highPower n p a),
        (ArithmeticFunction.cardFactors (pairValue n a):ℝ) ≤
          1/log U * log (pairValue n a) + weight n z U a) ∧
    (∀ {n k a : ℕ} {D : ℝ} (_ha : 0 < a) (_hb : 3*a < n)
        (_hk : 0 < k) (_hd : 4*((Nat.log 2 n : ℝ)+1) ≤ D*k),
        1/log ((2^k:ℕ):ℝ) * log (pairValue n a) < D) := by
  intro forbidden cost center pairValue critical _criticalDecidable highPower _highPowerDecidable heavy visits weight exceptional
  have forbidden_ok : ∀ (n p : ℕ) (_hp : p.Prime) (_h5 : 5 ≤ p),
        (forbidden n p).card ≤ 4 ∧ ∀ b ∈ forbidden n p, b < p := @root_safety.1
  have center_bounds : ∀ {n a : ℕ} (_ha : 0 < a) (_hb : 3*a < n),
        2 ≤ center n a ∧ center n a + 1 < n^2 := @pair_facts.1
  have bad_residue : ∀ {n a p : ℕ} (_ha : 0 < a) (_hb : 3*a < n)
        (_hp : p.Prime) (_hd : p ∣ pairValue n a),
        a%p ∈ forbidden n p := @pair_facts.2.2.2.2.1
  have high_residues : ∀ {n p : ℕ} (_hp : p.Prime) (_h7 : 7 ≤ p)
        (A : Finset ℕ) (_hA : ∀ a ∈ A, 0 < a ∧ 3*a < n ∧ highPower n p a),
        (A.image fun a => a%(p^2)).card ≤ 4 := @double_roots.1
  have root_multiplicity_bound : ∀ (n p : ℕ) (_hp : p.Prime) (_h7 : 7 ≤ p),
        (forbidden n p).card + (heavy n p).card ≤ 4 := @double_roots.2

  have cost_nonneg {U p : ℕ} (hp : p.Prime) (hu : p ≤ U) : 0 ≤ cost U p := by
    have hpos : 0 < log U :=
      Real.log_pos (by exact_mod_cast (hp.one_lt.trans_le hu))
    have hle : log p ≤ log U := Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hu)
    unfold cost; rw [ one_div, inv_mul_eq_div, sub_nonneg, div_le_one hpos]
    exact hle

  have visits_nonneg (n p a : ℕ) : 0 ≤ visits n p a := by
    unfold visits; split_ifs <;> norm_num

  have weight_nonneg (n z U a : ℕ) : 0 ≤ weight n z U a := by
    apply sum_nonneg
    intro p hp
    exact mul_nonneg (visits_nonneg _ _ _) (cost_nonneg (mem_filter.mp hp).2
      (mem_Ioc.mp (mem_filter.mp hp).1).2)

  have visits_cover {n p a : ℕ} (ha : 0 < a) (hb : 3*a < n)
      (hp : p.Prime) (hd : p ∣ pairValue n a) (hf : ¬ highPower n p a) :
      ((pairValue n a).factorization p:ℝ) ≤ visits n p a := by
    have hbad := bad_residue ha hb hp hd
    have hc := (center_bounds ha hb).1
    have hne : pairValue n a ≠ 0 := (Nat.sub_pos_of_lt (by nlinarith : 1 < (center n a)^2)).ne'
    have hpow (k : ℕ) := hp.pow_dvd_iff_le_factorization (k := k) hne
    unfold visits
    rw [if_pos hbad]
    by_cases hcrit : critical n p a
    · have hx : critical n p (a%p) := by
        unfold critical at *
        rwa [(ZMod.natCast_eq_natCast_iff' ..).mpr (Nat.mod_mod a p)]
      rw [if_pos (show a%p ∈ heavy n p from mem_filter.mpr ⟨hbad,hx⟩)]
      have h : (pairValue n a).factorization p ≤ 2 := by
        by_contra! h
        exact hf ⟨(hpow 2).mpr (by omega),fun _ => (hpow 3).mpr h⟩
      exact_mod_cast h
    · have h : (pairValue n a).factorization p ≤ 1 := by
        by_contra! h
        exact hf ⟨(hpow 2).mpr h,fun hc' => (hcrit hc').elim⟩
      exact le_trans (by exact_mod_cast h : ((pairValue n a).factorization p:ℝ) ≤ 1)
        (le_add_of_nonneg_right (by split <;> norm_num))

  have sum_visits {n p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p)
      (A : Finset ℕ) (C : ℝ) (h0 : 0 ≤ C)
      (hC : ∀ b, b < p → ((A.filter fun x => x%p=b).card:ℝ) ≤ C) :
      ∑ a ∈ A, visits n p a ≤ 4*C := by
    unfold visits
    rw [sum_add_distrib,sum_boole,sum_boole]
    have hR := (forbidden_ok n p hp (by omega)).2
    apply le_trans (add_le_add (class_count A _ _ _ hR hC)
      (class_count A (heavy n p) _ _ (fun b h => hR b (mem_filter.mp h).1) hC))
    rw [←add_mul,←Nat.cast_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast root_multiplicity_bound n p hp h7) h0

  have sum_cost_estimate {n z U : ℕ} (hz : 6 ≤ z)
      (A : Finset ℕ) {Y δ C : ℝ} (hy : 0 ≤ Y) (hd : 0 ≤ δ)
      (hC : ∀ p ∈ (Ioc z U).filter Nat.Prime, ∀ b, b < p →
        ((A.filter fun x => x%p=b).card:ℝ) ≤ Y/p+δ)
      (hwt : (∑ p ∈ (Ioc z U).filter Nat.Prime, cost U p / p) ≤ C) :
      ∑ a ∈ A, weight n z U a ≤ 4*(Y*C+δ*U) := by
    let P := (Ioc z U).filter Nat.Prime
    have hcard : (P.card:ℝ) ≤ U := by
      have h := card_le_card (show P ⊆ Ioc 0 U from
        fun p hp => mem_Ioc.mpr ⟨(mem_filter.mp hp).2.pos,(mem_Ioc.mp (mem_filter.mp hp).1).2⟩)
      rw [Nat.card_Ioc,Nat.sub_zero] at h
      exact_mod_cast h
    unfold weight
    rw [sum_comm]
    calc
      _ ≤ ∑ p ∈ P, 4*(Y*(cost U p / p) + δ) := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨hl,hpr⟩ := mem_filter.mp hp
        obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hl
        have hnonneg := cost_nonneg hpr hhi
        have hle : cost U p ≤ 1 := by
          have hu : 0 < log U := Real.log_pos (by exact_mod_cast (hpr.one_lt.trans_le hhi))
          exact sub_le_self _ (mul_nonneg (by positivity) (Real.log_natCast_nonneg _))
        rw [←sum_mul]
        apply le_trans (mul_le_mul_of_nonneg_right
          (sum_visits hpr (by omega) A _ (by positivity) (hC p hp)) hnonneg)
        simp only [div_eq_mul_inv]
        linarith [mul_le_mul_of_nonneg_left hle hd]
      _ ≤ _ := by
        rw [←mul_sum,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
        change (∑ p ∈ P, cost U p / p) ≤ C at hwt
        linarith [mul_le_mul_of_nonneg_left hwt hy,mul_le_mul_of_nonneg_left hcard hd]

  have exception_count {n z U : ℕ} (hz : 6 ≤ z) (A : Finset ℕ)
      (hA : ∀ a ∈ A, 0 < a ∧ 3*a < n)
      (F : ℕ → ℝ) (h0 : ∀ p ∈ (Ioc z U).filter Nat.Prime, 0 ≤ F p)
      (hC : ∀ p ∈ (Ioc z U).filter Nat.Prime, ∀ b, b < p^2 →
        ((A.filter fun x => x%(p^2)=b).card:ℝ) ≤ F p) :
      ((exceptional n z U A).card:ℝ) ≤ 4 * ∑ p ∈ (Ioc z U).filter Nat.Prime, F p := by
    apply (Nat.cast_le.mpr (card_biUnion_le (s := (Ioc z U).filter Nat.Prime)
      (t := fun p => A.filter (highPower n p)))).trans
    rw [Nat.cast_sum,mul_sum]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hl,hpr⟩ := mem_filter.mp hp
    have h7 := hz.trans_lt (mem_Ioc.mp hl).1
    let B := A.filter (highPower n p)
    let R := B.image fun a => a%(p^2)
    have hr : R.card ≤ 4 := high_residues hpr h7 B (by
      intro a ha
      obtain ⟨ha,h⟩ := mem_filter.mp ha
      exact ⟨(hA a ha).1,(hA a ha).2,h⟩)
    have hsub : B ⊆ A.filter fun x => x%(p^2) ∈ R := fun x hx =>
      mem_filter.mpr ⟨(mem_filter.mp hx).1,mem_image_of_mem _ hx⟩
    have hR (b : ℕ) (hb : b ∈ R) : b < p^2 := by
      obtain ⟨a,_,rfl⟩ := mem_image.mp hb
      exact Nat.mod_lt _ (pow_pos hpr.pos 2)
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans
      ((class_count A R _ _ hR (hC p hp)).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (h0 p hp)))

  have weighted_factors {n z U a : ℕ} (ha : 0 < a) (hb : 3*a < n)
      (hu : 1 < U) (hr : ∀ p, p.Prime → p ≤ z → ¬ p ∣ pairValue n a)
      (hf : ∀ p ∈ (Ioc z U).filter Nat.Prime, ¬ highPower n p a) :
      (ArithmeticFunction.cardFactors (pairValue n a):ℝ) ≤
        1/log U * log (pairValue n a) + weight n z U a := by
    let m := pairValue n a
    let P := (Ioc z U).filter Nat.Prime
    let T := P.filter fun p => p ∣ m
    have hmin := (center_bounds ha hb).1
    have hm : m ≠ 0 := (Nat.sub_pos_of_lt (by nlinarith : 1 < (center n a)^2)).ne'
    have hT : T ⊆ m.primeFactors := by
      intro p hp
      obtain ⟨hp,hd⟩ := mem_filter.mp hp
      exact (mem_filter.mp hp).2.mem_primeFactors hd hm
    have hcost : (∑ p ∈ m.primeFactors, (m.factorization p:ℝ)*cost U p) ≤ weight n z U a := by
      rw [←sum_sdiff hT]
      apply add_le_of_nonpos_of_le
      · refine sum_nonpos fun p hp => ?_
        obtain ⟨hp,hnt⟩ := mem_sdiff.mp hp
        obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
        have hbig : U < p := by
          by_contra! h
          have hgt : z < p := lt_of_not_ge fun hc => hr p hpr hc hd
          exact hnt (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hgt,h⟩,hpr⟩,hd⟩)
        have hl : 0 < log U := Real.log_pos (by exact_mod_cast hu)
        have hle : log U ≤ log p :=
          Real.log_le_log (by exact_mod_cast (show 0 < U by omega)) (by exact_mod_cast hbig.le)
        apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
        unfold cost; rw [sub_nonpos,one_div,inv_mul_eq_div,one_le_div hl]
        exact hle
      · apply le_trans (b := ∑ p ∈ T, visits n p a * cost U p)
        · refine sum_le_sum fun p hp => ?_
          obtain ⟨hp,hd⟩ := mem_filter.mp hp
          obtain ⟨hr,hpr⟩ := mem_filter.mp hp
          exact mul_le_mul_of_nonneg_right (visits_cover ha hb hpr hd (hf p hp))
            (cost_nonneg hpr (mem_Ioc.mp hr).2)
        · apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          intro p hp _
          obtain ⟨hr,hpr⟩ := mem_filter.mp hp
          exact mul_nonneg (visits_nonneg _ _ _) (cost_nonneg hpr (mem_Ioc.mp hr).2)
    change (ArithmeticFunction.cardFactors m:ℝ) ≤ 1/log U * log m + weight n z U a
    rw [ArithmeticFunction.cardFactors_eq_sum_factorization,Finsupp.sum,Nat.cast_sum,
      Nat.support_factorization,log_factorization hm,←sub_le_iff_le_add',mul_sum,←sum_sub_distrib]
    refine le_trans (le_of_eq ?_) hcost
    refine sum_congr rfl fun p _ => ?_
    unfold cost
    ring

  have pair_log_bound {n k a : ℕ} {D : ℝ} (ha : 0 < a) (hb : 3*a < n)
      (hk : 0 < k) (hd : 4*((Nat.log 2 n : ℝ)+1) ≤ D*k) :
      1/log ((2^k:ℕ):ℝ) * log (pairValue n a) < D := by
    obtain ⟨hmin,hmax⟩ := center_bounds ha hb
    have hnz : 0 < pairValue n a := Nat.sub_pos_of_lt (by nlinarith : 1 < (center n a)^2)
    have hu : pairValue n a < 2^((Nat.log 2 n + 1)*4) := by
      have h1 : center n a < n^2 := by omega
      have h2 := Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n) (by decide : 4 ≠ 0)
      have h3 := Nat.pow_lt_pow_left h1 (by decide : 2 ≠ 0)
      unfold pairValue
      rw [←pow_mul] at h3 h2
      exact (Nat.sub_le _ _).trans_lt (h3.trans h2)
    have hlog := Real.log_lt_log (by exact_mod_cast hnz : (0:ℝ) < pairValue n a)
      (show (pairValue n a:ℝ) < 2^((Nat.log 2 n + 1)*4) by exact_mod_cast hu)
    have hl : 0 < log ((2^k:ℕ):ℝ) :=
      Real.log_pos (by exact_mod_cast (one_lt_pow₀ (by decide : 1 < (2:ℕ)) hk.ne'))
    rw [one_div,inv_mul_eq_div,div_lt_iff₀ hl]
    push_cast
    rw [Real.log_pow]
    rw [Real.log_pow] at hlog
    push_cast at hlog
    linarith [mul_le_mul_of_nonneg_right hd (Real.log_pos (by norm_num : (1:ℝ)<2)).le]
  exact ⟨@cost_nonneg,@weight_nonneg,@sum_visits,@sum_cost_estimate,@exception_count,@weighted_factors,@pair_log_bound⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
private theorem sifted_splits :
    let forbidden (n p : ℕ) : Finset ℕ :=
      (range p).filter fun a =>
        let x : ZMod p := a
        6*x*((n : ZMod p)-3*x)=1 ∨ 6*x*((n : ZMod p)-3*x) = -1
    let cost (U p : ℕ) : ℝ := 1 - (1 / log U) * log p
    let center (n a : ℕ) := 6*a*(n-3*a)
    let pairValue (n a : ℕ) := (center n a)^2 - 1
    let critical (n p a : ℕ) : Prop := (6:ZMod p)*a = n
    let _criticalDecidable (n p a : ℕ) : Decidable (critical n p a) :=
      inferInstanceAs (Decidable ((6:ZMod p)*a = n))
    let highPower (n p a : ℕ) : Prop := p^2 ∣ pairValue n a ∧ (critical n p a → p^3 ∣ pairValue n a)
    let _highPowerDecidable (n p a : ℕ) : Decidable (highPower n p a) := by
      unfold highPower; infer_instance
    let heavy (n p : ℕ) := (forbidden n p).filter (critical n p)
    let visits (n p a : ℕ) : ℝ :=
      (if a%p ∈ forbidden n p then 1 else 0) + (if a%p ∈ heavy n p then 1 else 0)
    let weight (n z U a : ℕ) : ℝ :=
      ∑ p ∈ (Ioc z U).filter Nat.Prime, visits n p a * cost U p
    let exceptional (n z U : ℕ) (A : Finset ℕ) :=
      ((Ioc z U).filter Nat.Prime).biUnion (fun p => A.filter (highPower n p))
    (∀ {n z k K : ℕ} (A : Finset ℕ) {D R : ℝ}
        (_hk : 0 < k) (_hd : 4*((Nat.log 2 n:ℝ)+1) ≤ D*k) (_hr : 0 < R) (_hK : D+R ≤ K+1) (_hcut : n < Nat.pow z 80)
        (_ha : ∀ a ∈ A, 0 < a ∧ 3*a < n ∧ ∀ p, p.Prime → p ≤ z → ¬ p ∣ pairValue n a)
        (_hcost : (∑ a ∈ A, weight n z (2^k) a) + R*((exceptional n z (2^k) A).card+15)
          ≤ R*(A.card:ℝ)),
        ∃ S : Finset ℕ, 15 ≤ S.card ∧ ∀ a ∈ S, 0 < a ∧ 3*a < n ∧
          Nat.IsAtMostAlmostPrime K (pairValue n a) ∧
          ∀ p, p.Prime → p ∣ pairValue n a → n < Nat.pow p 80) ∧
    (∀ {n z k K M : ℕ} (A E : Finset ℕ) {D R : ℝ}
        (_hk : 0 < k) (_hd : 4*((Nat.log 2 n:ℝ)+1) ≤ D*k) (_hr : 0 < R) (_hK : D+R ≤ K+1)
        (_ha : ∀ a ∈ A, 0 < a ∧ 3*a < n ∧ ∀ p, p.Prime → p ≤ z → ¬ p ∣ pairValue n a)
        (_he : ∀ a ∈ A, a ∉ E → Squarefree (pairValue n a))
        (_hcut : n < Nat.pow z 35)
        (_hcost : (∑ a ∈ A, weight n z (2^k) a) + R*((E.card:ℝ)+M)
          ≤ R*(A.card:ℝ)),
        ∃ S : Finset ℕ, M ≤ S.card ∧ ∀ a ∈ S, a ∈ A ∧ 0 < a ∧ 3*a < n ∧
          Nat.IsAtMostAlmostPrime K (pairValue n a) ∧ Squarefree (pairValue n a) ∧
          ∀ p, p.Prime → p ∣ pairValue n a → n < Nat.pow p 35) := by
  intro forbidden cost center pairValue critical _criticalDecidable highPower _highPowerDecidable heavy visits weight exceptional
  have center_bounds : ∀ {n a : ℕ} (_ha : 0 < a) (_hb : 3*a < n),
        2 ≤ center n a ∧ center n a + 1 < n^2 := @pair_facts.1
  have weight_nonneg : ∀ (n z U a : ℕ),
        0 ≤ weight n z U a := @weight_estimates.2.1
  have weighted_factors : ∀ {n z U a : ℕ} (_ha : 0 < a) (_hb : 3*a < n)
        (_hu : 1 < U) (_hr : ∀ p, p.Prime → p ≤ z → ¬ p ∣ pairValue n a)
        (_hf : ∀ p ∈ (Ioc z U).filter Nat.Prime, ¬ highPower n p a),
        (ArithmeticFunction.cardFactors (pairValue n a):ℝ) ≤
          1/log U * log (pairValue n a) + weight n z U a := @weight_estimates.2.2.2.2.2.1
  have pair_log_bound : ∀ {n k a : ℕ} {D : ℝ} (_ha : 0 < a) (_hb : 3*a < n)
        (_hk : 0 < k) (_hd : 4*((Nat.log 2 n : ℝ)+1) ≤ D*k),
        1/log ((2^k:ℕ):ℝ) * log (pairValue n a) < D := @weight_estimates.2.2.2.2.2.2

  have enough_weight {n z k K : ℕ} (A : Finset ℕ) {D R : ℝ}
      (hk : 0 < k) (hd : 4*((Nat.log 2 n:ℝ)+1) ≤ D*k) (hr : 0 < R) (hK : D+R ≤ K+1) (hcut : n < Nat.pow z 80)
      (ha : ∀ a ∈ A, 0 < a ∧ 3*a < n ∧ ∀ p, p.Prime → p ≤ z → ¬ p ∣ pairValue n a)
      (hcost : (∑ a ∈ A, weight n z (2^k) a) + R*((exceptional n z (2^k) A).card+15)
        ≤ R*(A.card:ℝ)) :
      ∃ S : Finset ℕ, 15 ≤ S.card ∧ ∀ a ∈ S, 0 < a ∧ 3*a < n ∧
        Nat.IsAtMostAlmostPrime K (pairValue n a) ∧
        ∀ p, p.Prime → p ∣ pairValue n a → n < Nat.pow p 80 := by
    classical
    let E := exceptional n z (2^k) A
    let G := A \ E
    let S := G.filter fun a => weight n z (2^k) a ≤ R
    let B := G.filter fun a => ¬ weight n z (2^k) a ≤ R
    have hc : (A.card:ℝ) ≤ S.card + (B.card:ℝ) + E.card := by
      have hab : S.card+B.card=G.card := card_filter_add_card_filter_not (s:=G)
        (fun a => weight n z (2^k) a ≤ R)
      have hle : A.card ≤ S.card+B.card+E.card := by
        rw [hab]
        exact le_trans (card_le_card (show A ⊆ G ∪ E by
          intro a h; by_cases he : a ∈ E
          · exact mem_union_right _ he
          · exact mem_union_left _ (mem_sdiff.mpr ⟨h,he⟩))) (card_union_le _ _)
      exact_mod_cast hle
    have hB : R*(B.card:ℝ) ≤ ∑ a ∈ A, weight n z (2^k) a := by
      have hsub : B ⊆ A := (filter_subset _ _).trans sdiff_subset
      calc
        _ = ∑ _a ∈ B, R := by rw [sum_const,nsmul_eq_mul,mul_comm]
        _ ≤ ∑ a ∈ B, weight n z (2^k) a := sum_le_sum fun _ h => (lt_of_not_ge (mem_filter.mp h).2).le
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => weight_nonneg _ _ _ _)
    have hs : (15:ℝ) ≤ S.card := by
      apply le_of_mul_le_mul_left _ hr
      change (∑ a ∈ A, weight n z (2^k) a) + R*((E.card:ℝ)+15) ≤ R*(A.card:ℝ) at hcost
      linarith [mul_le_mul_of_nonneg_left hc hr.le]
    refine ⟨S,by exact_mod_cast hs,?_⟩
    intro a h
    obtain ⟨hg,hw⟩ := mem_filter.mp h
    obtain ⟨ha',he⟩ := mem_sdiff.mp hg
    obtain ⟨h0,hlt,hsafe⟩ := ha a ha'
    have hf : ∀ p ∈ (Ioc z (2^k)).filter Nat.Prime, ¬ highPower n p a :=
      fun p hp hh => he (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨ha',hh⟩⟩)
    have hlog := pair_log_bound h0 hlt hk hd
    have hwt := weighted_factors h0 hlt (one_lt_pow₀ (by decide : 1 < (2:ℕ)) hk.ne') hsafe hf
    have hmin := (center_bounds h0 hlt).1
    have hm : pairValue n a ≠ 0 := (Nat.sub_pos_of_lt (by nlinarith : 1 < (center n a)^2)).ne'
    have hcap : (ArithmeticFunction.cardFactors (pairValue n a):ℝ) < K+1 := by linarith
    refine ⟨h0,hlt,⟨hm,Nat.le_of_lt_succ (by exact_mod_cast hcap)⟩,?_⟩
    intro p hp hdiv
    exact hcut.trans_le (Nat.pow_le_pow_left
      (lt_of_not_ge (fun h => hsafe p hp h hdiv)).le 80)

  have enough_squarefree {n z k K M : ℕ} (A E : Finset ℕ) {D R : ℝ}
      (hk : 0 < k) (hd : 4*((Nat.log 2 n:ℝ)+1) ≤ D*k) (hr : 0 < R) (hK : D+R ≤ K+1)
      (ha : ∀ a ∈ A, 0 < a ∧ 3*a < n ∧ ∀ p, p.Prime → p ≤ z → ¬ p ∣ pairValue n a)
      (he : ∀ a ∈ A, a ∉ E → Squarefree (pairValue n a))
      (hcut : n < Nat.pow z 35)
      (hcost : (∑ a ∈ A, weight n z (2^k) a) + R*((E.card:ℝ)+M)
        ≤ R*(A.card:ℝ)) :
      ∃ S : Finset ℕ, M ≤ S.card ∧ ∀ a ∈ S, a ∈ A ∧ 0 < a ∧ 3*a < n ∧
        Nat.IsAtMostAlmostPrime K (pairValue n a) ∧ Squarefree (pairValue n a) ∧
        ∀ p, p.Prime → p ∣ pairValue n a → n < Nat.pow p 35 := by
    classical
    let G := A \ E
    let S := G.filter fun a => weight n z (2^k) a ≤ R
    let B := G.filter fun a => ¬ weight n z (2^k) a ≤ R
    have hc : (A.card:ℝ) ≤ S.card + (B.card:ℝ) + E.card := by
      have hab : S.card+B.card=G.card := card_filter_add_card_filter_not (s:=G)
        (fun a => weight n z (2^k) a ≤ R)
      have hle : A.card ≤ S.card+B.card+E.card := by
        rw [hab]
        exact le_trans (card_le_card (show A ⊆ G ∪ E by
          intro a h; by_cases he : a ∈ E
          · exact mem_union_right _ he
          · exact mem_union_left _ (mem_sdiff.mpr ⟨h,he⟩))) (card_union_le _ _)
      exact_mod_cast hle
    have hB : R*(B.card:ℝ) ≤ ∑ a ∈ A, weight n z (2^k) a := by
      have hsub : B ⊆ A := (filter_subset _ _).trans sdiff_subset
      calc
        _ = ∑ _a ∈ B, R := by rw [sum_const,nsmul_eq_mul,mul_comm]
        _ ≤ ∑ a ∈ B, weight n z (2^k) a := sum_le_sum fun _ h => (lt_of_not_ge (mem_filter.mp h).2).le
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => weight_nonneg _ _ _ _)
    have hs : (M:ℝ) ≤ S.card := by
      apply le_of_mul_le_mul_left _ hr
      change (∑ a ∈ A, weight n z (2^k) a) + R*((E.card:ℝ)+M) ≤ R*(A.card:ℝ) at hcost
      linarith [mul_le_mul_of_nonneg_left hc hr.le]
    refine ⟨S,by exact_mod_cast hs,?_⟩
    intro a h
    obtain ⟨hg,hw⟩ := mem_filter.mp h
    obtain ⟨ha',hne⟩ := mem_sdiff.mp hg
    obtain ⟨h0,hlt,hsafe⟩ := ha a ha'
    have hsf := he a ha' hne
    have hf : ∀ p ∈ (Ioc z (2^k)).filter Nat.Prime, ¬ highPower n p a := by
      intro p hp hh
      apply Nat.squarefree_iff_prime_squarefree.mp hsf p (mem_filter.mp hp).2
      rw [←pow_two]
      exact hh.1
    have hlog := pair_log_bound h0 hlt hk hd
    have hwt := weighted_factors h0 hlt (one_lt_pow₀ (by decide : 1 < (2:ℕ)) hk.ne') hsafe hf
    have hmin := (center_bounds h0 hlt).1
    have hm : pairValue n a ≠ 0 := (Nat.sub_pos_of_lt (by nlinarith : 1 < (center n a)^2)).ne'
    have hcap : (ArithmeticFunction.cardFactors (pairValue n a):ℝ) < K+1 := by linarith
    refine ⟨ha',h0,hlt,⟨hm,Nat.le_of_lt_succ (by exact_mod_cast hcap)⟩,hsf,?_⟩
    intro p hp hdiv
    exact hcut.trans_le (Nat.pow_le_pow_left
      (lt_of_not_ge (fun h => hsafe p hp h hdiv)).le 35)
  exact ⟨@enough_weight,@enough_squarefree⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
private theorem progression_estimates :
    let sift (B : ℕ → Finset ℕ) (A P : Finset ℕ) : Finset ℕ :=
      A.filter fun x => ∀ p ∈ P, x % p ∉ B p
    let primesTo (j : ℕ) : Finset ℕ := (Ioc 4 (2^j)).filter Nat.Prime
    let forbidden (n p : ℕ) : Finset ℕ :=
      (range p).filter fun a =>
        let x : ZMod p := a
        6*x*((n : ZMod p)-3*x)=1 ∨ 6*x*((n : ZMod p)-3*x) = -1
    let survivors (n j N : ℕ) : Finset ℕ :=
      sift (forbidden n) (range (2^N)) (primesTo j)
    let positiveSieve (n j N : ℕ) := (survivors n j N).erase 0
    let progression (M X : ℕ) := (Icc 1 X).image fun x => M*x
    (∀ {M : ℕ} (_hm : 0 < M) (X : ℕ),
        (progression M X).card = X) ∧
    (∀ {M d : ℕ} (_hm : 0 < M) (_hd : 0 < d) (_hc : d.Coprime M)
        (X r : ℕ),
        (((progression M X).filter fun a => a%d=r).card:ℝ) ≤ (X:ℝ)/d+1) ∧
    (∀ {n j N p b : ℕ} (_hp : p.Prime),
        (((positiveSieve n j N).filter (fun x => x%(p^2)=b)).card : ℝ) ≤
          2^N / (p:ℝ)^2+1) ∧
    (∀ {n j N p b : ℕ} (_hp : p.Prime),
        (((positiveSieve n j N).filter (fun x => x%p=b)).card : ℝ) ≤
          2^N / (p:ℝ)+1) := by
  intro sift primesTo forbidden survivors positiveSieve progression

  have prog_card {M : ℕ} (hm : 0 < M) (X : ℕ) : (progression M X).card = X := by
    unfold progression
    rw [card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hm h),Nat.card_Icc]
    omega

  have prog_mod {M d : ℕ} (hm : 0 < M) (hd : 0 < d) (hc : d.Coprime M)
      (X r : ℕ) :
      (((progression M X).filter fun a => a%d=r).card:ℝ) ≤ (X:ℝ)/d+1 := by
    have hb : ((progression M X).filter fun a => a%d=r).card ≤ X/d+1 := by
      rw [←card_range (X/d+1)]
      apply card_le_card_of_injOn (fun a : ℕ => a/M/d)
      · intro a ha
        obtain ⟨ha,_⟩ := mem_filter.mp ha
        obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
        change M*x/M/d ∈ range (X/d+1)
        rw [mem_range,Nat.mul_div_cancel_left _ hm]
        exact Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp hx).2)
      · intro a ha b hb he
        obtain ⟨ha,ha'⟩ := mem_filter.mp ha
        obtain ⟨hb,hb'⟩ := mem_filter.mp hb
        obtain ⟨x,_,rfl⟩ := mem_image.mp ha
        obtain ⟨y,_,rfl⟩ := mem_image.mp hb
        have hr : x%d=y%d := Nat.ModEq.cancel_left_of_coprime hc (ha'.trans hb'.symm)
        change M*x/M/d=M*y/M/d at he
        rw [Nat.mul_div_cancel_left _ hm,Nat.mul_div_cancel_left _ hm] at he
        have h := Nat.mod_add_div x d
        rw [hr,he,Nat.mod_add_div] at h
        rw [h]
    have hdiv : ((X/d:ℕ):ℝ) ≤ (X:ℝ)/d := by
      rw [le_div_iff₀ (by exact_mod_cast hd : (0:ℝ) < d)]
      exact_mod_cast Nat.div_mul_le_self X d
    exact (Nat.cast_le.mpr hb).trans (by push_cast; linarith)

  have large_square_residue {n j N p b : ℕ} (hp : p.Prime) :
      (((positiveSieve n j N).filter (fun x => x%(p^2)=b)).card : ℝ) ≤
        2^N / (p:ℝ)^2+1 := by
    have hsub : (positiveSieve n j N).filter (fun x => x%(p^2)=b) ⊆
        (progression 1 (2^N)).filter (fun x => x%(p^2)=b) := by
      intro x hx
      obtain ⟨ha,hb'⟩ := mem_filter.mp hx
      obtain ⟨h0,hs'⟩ := mem_erase.mp ha
      have hl := mem_range.mp (mem_filter.mp hs').1
      exact mem_filter.mpr ⟨mem_image.mpr ⟨x,mem_Icc.mpr ⟨by omega,hl.le⟩,one_mul _⟩,hb'⟩
    apply (Nat.cast_le.mpr (card_le_card hsub)).trans
    simpa using prog_mod (by decide : 0 < (1:ℕ)) (pow_pos hp.pos 2) (by simp) (2^N) b

  have large_prime_residue {n j N p b : ℕ} (hp : p.Prime) :
      (((positiveSieve n j N).filter (fun x => x%p=b)).card : ℝ) ≤
        2^N / (p:ℝ)+1 := by
    have hsub : (positiveSieve n j N).filter (fun x => x%p=b) ⊆
        (progression 1 (2^N)).filter (fun x => x%p=b) := by
      intro x hx
      obtain ⟨ha,hb'⟩ := mem_filter.mp hx
      obtain ⟨h0,hs'⟩ := mem_erase.mp ha
      have hl := mem_range.mp (mem_filter.mp hs').1
      exact mem_filter.mpr ⟨mem_image.mpr ⟨x,mem_Icc.mpr ⟨by omega,hl.le⟩,one_mul _⟩,hb'⟩
    apply (Nat.cast_le.mpr (card_le_card hsub)).trans
    simpa using prog_mod (by decide : 0 < (1:ℕ)) hp.pos (by simp) (2^N) b
  exact ⟨@prog_card,@prog_mod,@large_square_residue,@large_prime_residue⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
private theorem aux_large_19 :
    let center (n a : ℕ) := 6*a*(n-3*a)
    let pairValue (n a : ℕ) := (center n a)^2 - 1
    (∀ (n : ℕ) (_hn : 598 ≤ Nat.log 2 n),
        ∃ S : Finset ℕ, 15 ≤ S.card ∧ ∀ a ∈ S, 0 < a ∧ 3*a < n ∧
          Nat.IsAtMostAlmostPrime 19 (pairValue n a) ∧
          ∀ p, p.Prime → p ∣ pairValue n a → n < Nat.pow p 80) := by
  intro center pairValue
  let sift (B : ℕ → Finset ℕ) (A P : Finset ℕ) : Finset ℕ :=
    A.filter fun x => ∀ p ∈ P, x % p ∉ B p
  let rate (B : ℕ → Finset ℕ) (p : ℕ) : ℝ := (B p).card / (p : ℝ)
  let density (B : ℕ → Finset ℕ) (P : Finset ℕ) : ℝ :=
    ∏ p ∈ P, (1 - rate B p)
  let primesTo (j : ℕ) : Finset ℕ := (Ioc 4 (2^j)).filter Nat.Prime
  let forbidden (n p : ℕ) : Finset ℕ :=
    (range p).filter fun a =>
      let x : ZMod p := a
      6*x*((n : ZMod p)-3*x)=1 ∨ 6*x*((n : ZMod p)-3*x) = -1
  let medium (j k : ℕ) : Finset ℕ := (Ioc (2^j) (2^k)).filter Nat.Prime
  let cost (U p : ℕ) : ℝ := 1 - (1 / log U) * log p
  let survivors (n j N : ℕ) : Finset ℕ :=
    sift (forbidden n) (range (2^N)) (primesTo j)
  let expected (n j N : ℕ) : ℝ := 2^N * density (forbidden n) (primesTo j)
  let positiveSieve (n j N : ℕ) := (survivors n j N).erase 0
  let critical (n p a : ℕ) : Prop := (6:ZMod p)*a = n
  let _criticalDecidable (n p a : ℕ) : Decidable (critical n p a) :=
    inferInstanceAs (Decidable ((6:ZMod p)*a = n))
  let highPower (n p a : ℕ) : Prop := p^2 ∣ pairValue n a ∧ (critical n p a → p^3 ∣ pairValue n a)
  let _highPowerDecidable (n p a : ℕ) : Decidable (highPower n p a) := by
    unfold highPower; infer_instance
  let heavy (n p : ℕ) := (forbidden n p).filter (critical n p)
  let visits (n p a : ℕ) : ℝ :=
    (if a%p ∈ forbidden n p then 1 else 0) + (if a%p ∈ heavy n p then 1 else 0)
  let weight (n z U a : ℕ) : ℝ :=
    ∑ p ∈ (Ioc z U).filter Nat.Prime, visits n p a * cost U p
  let exceptional (n z U : ℕ) (A : Finset ℕ) :=
    ((Ioc z U).filter Nat.Prime).biUnion (fun p => A.filter (highPower n p))
  have prime_cost : ∀ (s t : ℕ) (_hs : 256 ≤ s) (_ht : s ≤ t) (c : ℝ) (_hc : c ≤ 1/log t),
        (∑ p ∈ (Ioc s t).filter Nat.Prime, (1-c*log p)/p)
          ≤ log (log t/log s) - c*(log t-log s) + 5/3 * (1/log s - c) := @prime_estimates.2.2
  have medium_mem : ∀ {j k p : ℕ} (_h : p ∈ medium j k),
        p.Prime ∧ 2^j < p ∧ p ≤ 2^k := @sieve_residues.1
  have expected_pos : ∀ (n j N : ℕ),
        0 < expected n j N := @sieve_residues.2.1
  have many_survivors : ∀ (n j N : ℕ) (_hj : 9 ≤ j) (_hn : 33*j ≤ N+1 ∨ (650 ≤ j ∧ 23*j ≤ N+1)),
        99/100 * expected n j N ≤ (survivors n j N).card := @sieve_residues.2.2.1
  have member_bounds : ∀ {n j N a : ℕ} (_hn : 4*2^N ≤ n)
        (_ha : a ∈ positiveSieve n j N),
        0 < a ∧ 3*a < n ∧ a < 2^N := @sieve_residues.2.2.2.1
  have residue_count : ∀ {n j k N p b : ℕ} (_hj : 9 ≤ j)
        (_hn : k + 33*j ≤ N+1 ∨ (650 ≤ j ∧ k + 23*j ≤ N+1)) (_hp : p ∈ medium j k) (_hb : b < p),
        (((survivors n j N).filter (fun x => x%p=b)).card : ℝ) ≤
          101/100 * expected n j N / p := @sieve_residues.2.2.2.2.1
  have rough_pair : ∀ {n a N j : ℕ} (_hspace : 4*2^N ≤ n) (_ha : a ∈ positiveSieve n j N),
        ∀ p, p.Prime → p ≤ 2^j → ¬ p ∣ pairValue n a := @sieve_residues.2.2.2.2.2.2.1
  have square_residue_count : ∀ {n j k N p b : ℕ} (_hj : 9 ≤ j)
        (_hn : k + 33*j ≤ N+1 ∨ (650 ≤ j ∧ k + 23*j ≤ N+1)) (_hp : p ∈ medium j k) (_hs : p^2 ≤ 2^k) (_hb : b < p^2),
        (((positiveSieve n j N).filter (fun x => x%(p^2)=b)).card : ℝ) ≤
          101/100 * expected n j N / (p:ℝ)^2 := @sieve_residues.2.2.2.2.2.2.2.1
  have large_density : ∀ {n j N m : ℕ} (_hj : 9 ≤ j) (_hm : m+9*j+16 ≤ N),
        65536*2^m ≤ expected n j N := @sieve_residues.2.2.2.2.2.2.2.2.1
  have sum_cost_estimate : ∀ {n z U : ℕ} (_hz : 6 ≤ z)
        (A : Finset ℕ) {Y δ C : ℝ} (_hy : 0 ≤ Y) (_hd : 0 ≤ δ)
        (_hC : ∀ p ∈ (Ioc z U).filter Nat.Prime, ∀ b, b < p →
          ((A.filter fun x => x%p=b).card:ℝ) ≤ Y/p+δ)
        (_hwt : (∑ p ∈ (Ioc z U).filter Nat.Prime, cost U p / p) ≤ C),
        ∑ a ∈ A, weight n z U a ≤ 4*(Y*C+δ*U) := @weight_estimates.2.2.2.1
  have exception_count : ∀ {n z U : ℕ} (_hz : 6 ≤ z) (A : Finset ℕ)
        (_hA : ∀ a ∈ A, 0 < a ∧ 3*a < n)
        (F : ℕ → ℝ) (_h0 : ∀ p ∈ (Ioc z U).filter Nat.Prime, 0 ≤ F p)
        (_hC : ∀ p ∈ (Ioc z U).filter Nat.Prime, ∀ b, b < p^2 →
          ((A.filter fun x => x%(p^2)=b).card:ℝ) ≤ F p),
        ((exceptional n z U A).card:ℝ) ≤ 4 * ∑ p ∈ (Ioc z U).filter Nat.Prime, F p := @weight_estimates.2.2.2.2.1
  have enough_weight : ∀ {n z k K : ℕ} (A : Finset ℕ) {D R : ℝ}
        (_hk : 0 < k) (_hd : 4*((Nat.log 2 n:ℝ)+1) ≤ D*k) (_hr : 0 < R) (_hK : D+R ≤ K+1) (_hcut : n < Nat.pow z 80)
        (_ha : ∀ a ∈ A, 0 < a ∧ 3*a < n ∧ ∀ p, p.Prime → p ≤ z → ¬ p ∣ pairValue n a)
        (_hcost : (∑ a ∈ A, weight n z (2^k) a) + R*((exceptional n z (2^k) A).card+15)
          ≤ R*(A.card:ℝ)),
        ∃ S : Finset ℕ, 15 ≤ S.card ∧ ∀ a ∈ S, 0 < a ∧ 3*a < n ∧
          Nat.IsAtMostAlmostPrime K (pairValue n a) ∧
          ∀ p, p.Prime → p ∣ pairValue n a → n < Nat.pow p 80 := @sifted_splits.1
  have large_square_residue : ∀ {n j N p b : ℕ} (_hp : p.Prime),
        (((positiveSieve n j N).filter (fun x => x%(p^2)=b)).card : ℝ) ≤
          2^N / (p:ℝ)^2+1 := @progression_estimates.2.2.1

  have general_cost {j k : ℕ} (hj : 9 ≤ j) (hl : 33*j ≤ k) (hu : k ≤ 37*j) :
      (∑ p ∈ medium j k, cost (2^k) p / p) ≤ 291/100 := by
    have hs : 256 ≤ (2:ℕ)^j := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 8 ≤ j by omega)
    have ht : (2:ℕ)^j ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    have h := prime_cost _ _ hs ht _ le_rfl
    apply h.trans
    have hs' : log ((2^j:ℕ):ℝ) = j * log 2 := by push_cast; rw [Real.log_pow]
    have ht' : log ((2^k:ℕ):ℝ) = k * log 2 := by push_cast; rw [Real.log_pow]
    have hj' : (9:ℝ) ≤ j := by exact_mod_cast hj
    have hl' : (33:ℝ)*j ≤ k := by exact_mod_cast hl
    have hu' : (k:ℝ) ≤ 37*j := by exact_mod_cast hu
    have hln := Real.log_two_gt_d9
    have hpos : 6.23 ≤ log ((2^j:ℕ):ℝ) := by rw [hs']; nlinarith
    have hl'' : 33*log ((2^j:ℕ):ℝ) ≤ log ((2^k:ℕ):ℝ) := by
      rw [hs',ht',←mul_assoc]; exact mul_le_mul_of_nonneg_right hl' (by linarith)
    have hu'' : log ((2^k:ℕ):ℝ) ≤ 37*log ((2^j:ℕ):ℝ) := by
      rw [hs',ht',←mul_assoc]; exact mul_le_mul_of_nonneg_right hu' (by linarith)
    generalize log ((2^j:ℕ):ℝ) = a at *
    generalize log ((2^k:ℕ):ℝ) = b at *
    have ha : 0 < a := by linarith
    have hb : 0 < b := by linarith
    have hlog := (Real.log_le_log (div_pos hb ha) ((div_le_iff₀ ha).mpr hu'')).trans log37.le
    have hlow : 32/33 ≤ 1/b*(b-a) := by rw [one_div,inv_mul_eq_div,le_div_iff₀ hb]; linarith
    have hhi : 1/a ≤ 1/6.23 := one_div_le_one_div_of_le (by norm_num) hpos
    linarith [one_div_pos.mpr hb]

  have deep_cost_total {n j k N : ℕ} (hj : 9 ≤ j) (hl : 33*j ≤ k)
      (hu : k ≤ 37*j) (hn : k+33*j ≤ N+1) :
      (∑ a ∈ positiveSieve n j N, weight n (2^j) (2^k) a) ≤
        1176/100 * expected n j N := by
    have hz : 6 ≤ (2:ℕ)^j :=
      (by decide : 6 ≤ 2^9).trans (Nat.pow_le_pow_right (by decide) hj)
    have hpos := expected_pos n j N
    apply (sum_cost_estimate (n:=n) hz _ (Y:=101/100*expected n j N) (δ:=0)
      (by positivity) le_rfl _ (general_cost hj hl hu)).trans
    · linarith
    · intro p hp b hb
      rw [add_zero]
      have hs : ((positiveSieve n j N).filter fun x => x%p=b) ⊆
          ((survivors n j N).filter fun x => x%p=b) := filter_subset_filter _ (erase_subset _ _)
      exact (Nat.cast_le.mpr (card_le_card hs)).trans (residue_count (by omega) (Or.inl hn) hp hb)

  have deep_exceptions {n j k N : ℕ} (hj : 9 ≤ j) (hl : 33*j ≤ k)
      (hn : k+33*j ≤ N+1) (hspace : 4*2^N ≤ n) :
      ((exceptional n (2^j) (2^k) (positiveSieve n j N)).card:ℝ) ≤
        1/120 * expected n j N := by
    let A := positiveSieve n j N
    let P := medium j k
    let Q := expected n j N
    let i := k/2
    let T := P.filter fun p => 2^i < p
    let F (p : ℕ) := 101/100*Q*(1/(p:ℝ)^2) +
      if 2^i < p then (2:ℝ)^N*(1/(p:ℝ)^2)+1 else 0
    have hpos : 0 < Q := expected_pos _ _ _
    have hz : 6 ≤ (2:ℕ)^j :=
      (by decide : 6 ≤ 2^9).trans (Nat.pow_le_pow_right (by decide) hj)
    have hA (a : ℕ) (h : a ∈ A) : 0 < a ∧ 3*a < n :=
      ⟨(member_bounds hspace h).1,(member_bounds hspace h).2.1⟩
    have hF (p : ℕ) (_ : p ∈ P) : 0 ≤ F p := by unfold F; split <;> positivity
    have hC (p : ℕ) (hp : p ∈ P) (b : ℕ) (hb : b < p^2) :
        ((A.filter fun x => x%(p^2)=b).card:ℝ) ≤ F p := by
      unfold F
      split
      · apply le_trans (large_square_residue (n:=n) (j:=j) (N:=N) (b:=b) (medium_mem hp).1)
        rw [←mul_div_assoc,mul_one,←mul_div_assoc,mul_one]
        exact le_add_of_nonneg_left (by positivity)
      · next h =>
        have hs : p^2 ≤ 2^k := by
          apply (Nat.pow_le_pow_left (le_of_not_gt h) 2).trans
          rw [←pow_mul]; exact Nat.pow_le_pow_right (by decide) (by dsimp [i]; omega)
        rw [add_zero,←mul_div_assoc,mul_one]
        exact square_residue_count (by omega) (Or.inl hn) hp hs hb
    apply (exception_count hz A hA F hF hC).trans
    change 4*(∑ p ∈ P, F p) ≤ 1/120*Q
    unfold F
    rw [sum_add_distrib,←sum_filter,sum_add_distrib,←mul_sum,←mul_sum,sum_const,nsmul_eq_mul,mul_one]
    have hcard : (T.card:ℝ) ≤ 2^k := by
      have h := card_le_card (show T ⊆ Ioc 0 (2^k) from fun p hp =>
        mem_Ioc.mpr ⟨(medium_mem (mem_filter.mp hp).1).1.pos,(medium_mem (mem_filter.mp hp).1).2.2⟩)
      rw [Nat.card_Ioc,Nat.sub_zero] at h
      exact_mod_cast h
    have h₁ : (∑ p ∈ P, (1:ℝ)/p^2) ≤ 1/512 := by
      apply (upper_square_sum (show j ≤ k by omega) (show P ⊆ Ioc _ _ from filter_subset _ _)).trans
      exact one_div_le_one_div_of_le (by norm_num)
        (by exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hj))
    have h₂ : (∑ p ∈ T, (1:ℝ)/p^2) ≤ 1/2^i :=
      upper_square_sum (by dsimp [i]; omega : i ≤ k) (fun p hp =>
        mem_Ioc.mpr ⟨(mem_filter.mp hp).2,(medium_mem (mem_filter.mp hp).1).2.2⟩)
    have h₃ : (2:ℝ)^N*(1/2^i) = 2^(N-i) := by
      rw [←mul_div_assoc,mul_one,div_eq_iff (by positivity),←pow_add,Nat.sub_add_cancel (by dsimp [i]; omega)]
    have h₄ : 65536*2^(N-i) ≤ Q := large_density hj (by dsimp [i]; omega)
    have h₅ : 65536*2^k ≤ Q := large_density hj (by omega)
    have h₆ := mul_le_mul_of_nonneg_left h₁ hpos.le
    have h₇ := mul_le_mul_of_nonneg_left h₂ (by positivity : (0:ℝ) ≤ 2^N)
    rw [h₃] at h₇
    change 4*(101/100*Q*(∑ p ∈ P, (1:ℝ)/p^2) +
      (2^N*(∑ p ∈ T, (1:ℝ)/p^2)+(T.card:ℝ))) ≤ 1/120*Q
    linarith

  have large_19 (n : ℕ) (hn : 598 ≤ Nat.log 2 n) :
      ∃ S : Finset ℕ, 15 ≤ S.card ∧ ∀ a ∈ S, 0 < a ∧ 3*a < n ∧
        Nat.IsAtMostAlmostPrime 19 (pairValue n a) ∧
        ∀ p, p.Prime → p ∣ pairValue n a → n < Nat.pow p 80 := by
    let L := Nat.log 2 n
    let k := L/2+1
    let j := (k-3)/33
    let N := 2*k-4
    change 598 ≤ L at hn
    have hk : 300 ≤ k := by dsimp [k]; omega
    have hj : 9 ≤ j := by dsimp [j]; omega
    have hl : 33*j ≤ k := by dsimp [j]; omega
    have hu : k ≤ 37*j := by dsimp [j]; omega
    have hsize : k + 33*j ≤ N+1 := by dsimp [j,N]; omega
    have hn0 : n ≠ 0 := by rintro rfl; simp [L] at hn
    have hspace : 4*2^N ≤ n := by
      rw [show (4:ℕ)*2^N=2^(2+N) by rw [pow_add]; rfl]
      exact (Nat.le_log_iff_pow_le (by decide) hn0).mp (show 2+N ≤ L by dsimp [N,k]; omega)
    have hd : 4*((Nat.log 2 n:ℝ)+1) ≤ 8*k := by
      exact_mod_cast (show 4*(L+1) ≤ 8*k by dsimp [k]; omega)
    let A := positiveSieve n j N
    have hsafe (a : ℕ) (ha : a ∈ A) : 0 < a ∧ 3*a < n ∧
        ∀ p, p.Prime → p ≤ 2^j → ¬ p ∣ pairValue n a :=
      ⟨(member_bounds hspace ha).1,(member_bounds hspace ha).2.1,rough_pair hspace ha⟩
    have hcut : n < ((2:ℕ)^j)^80 := by
      rw [← pow_mul]
      exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).trans_le
        (Nat.pow_le_pow_right (by decide) (by change L+1 ≤ _; dsimp [k] at hu; omega))
    apply enough_weight A (by omega) hd (by norm_num : (0:ℝ)<12) (by norm_num) hcut hsafe
    have hsup : 65536*(2:ℝ)^0 ≤ expected n j N := large_density hj (by omega)
    rw [pow_zero,mul_one] at hsup
    have hs : 99/100 * expected n j N ≤ (A.card:ℝ) + 1 := by
      apply (many_survivors n j N (by omega) (by omega)).trans
      have hc : (survivors n j N).card ≤ A.card+1 := by
        unfold A positiveSieve
        by_cases h0 : 0 ∈ survivors n j N
        · rw [card_erase_of_mem h0]; omega
        · rw [erase_eq_of_notMem h0]; omega
      exact_mod_cast hc
    have hw := deep_cost_total (n:=n) hj hl hu hsize
    have he := deep_exceptions hj hl hsize hspace
    unfold A at hs ⊢
    linarith
  exact @large_19

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
private theorem sieved_progressions :
    let cost (U p : ℕ) : ℝ := 1 - (1 / log U) * log p
    let center (n a : ℕ) := 6*a*(n-3*a)
    let pairValue (n a : ℕ) := (center n a)^2 - 1
    (∀ {n M z X k K : ℕ} {D R C B : ℝ}
        (_hm : 0 < M) (_hz : 6 ≤ z)
        (_hd : ∀ p, p.Prime → p ≤ z → p ∣ 6*M) (_hc : ∀ p : ℕ, p.Prime → z < p → p.Coprime M)
        (_hn : 3*M*X < n) (_hcut : n < Nat.pow z 80) (_hk : 0 < k) (_hD : 4*((Nat.log 2 n:ℝ)+1) ≤ D*k)
        (_hr : 0 < R) (_hK : D+R ≤ K+1)
        (_hcost : (∑ p ∈ (Ioc z (2^k)).filter Nat.Prime, cost (2^k) p / p) ≤ C)
        (_hsq : (∑ p ∈ (Ioc z (2^k)).filter Nat.Prime, (1:ℝ)/p^2) ≤ B)
        (_hbound : 4*((X:ℝ)*C+2^k)+R*(4*(X*B+2^k)+15) ≤ R*X),
        ∃ S : Finset ℕ, 15 ≤ S.card ∧ ∀ a ∈ S, 0 < a ∧ 3*a < n ∧
          Nat.IsAtMostAlmostPrime K (pairValue n a) ∧
          ∀ p, p.Prime → p ∣ pairValue n a → n < Nat.pow p 80) ∧
    (∀ {n M m z k : ℕ} {C B f : ℝ}
        (_hm : 0 < M) (_hm' : 3*M < 2^m)
        (_hz : 6 ≤ z) (_hz' : z ≤ 256)
        (_hd : ∀ p, p.Prime → p ≤ z → p ∣ 6*M) (_hc : ∀ p : ℕ, p.Prime → z < p → p.Coprime M)
        (_hn : Nat.log 2 n = m+(k+9)) (_hk : 9 ≤ k) (_hcut : n < Nat.pow z 80)
        (_hr : 0 < 16 - 4*((m:ℝ)+10)/k)
        (_hcost : (∑ p ∈ (Ioc z 256).filter Nat.Prime, (1:ℝ)/p) ≤ C)
        (_hsq : (∑ p ∈ (Ioc z 256).filter Nat.Prime, (1:ℝ)/p^2) ≤ B-1/256)
        (_hB : 4*(B+1/512)+15/262144 ≤ 1-f)
        (_hC : log ((k:ℝ)/8) + (8+f*(m+10))/k ≤ 4*f-C+699/1000-1/512),
        ∃ S : Finset ℕ, 15 ≤ S.card ∧ ∀ a ∈ S, 0 < a ∧ 3*a < n ∧
          Nat.IsAtMostAlmostPrime 19 (pairValue n a) ∧
          ∀ p, p.Prime → p ∣ pairValue n a → n < Nat.pow p 80) := by
  intro cost center pairValue
  let forbidden (n p : ℕ) : Finset ℕ :=
    (range p).filter fun a =>
      let x : ZMod p := a
      6*x*((n : ZMod p)-3*x)=1 ∨ 6*x*((n : ZMod p)-3*x) = -1
  let critical (n p a : ℕ) : Prop := (6:ZMod p)*a = n
  let _criticalDecidable (n p a : ℕ) : Decidable (critical n p a) :=
    inferInstanceAs (Decidable ((6:ZMod p)*a = n))
  let highPower (n p a : ℕ) : Prop := p^2 ∣ pairValue n a ∧ (critical n p a → p^3 ∣ pairValue n a)
  let _highPowerDecidable (n p a : ℕ) : Decidable (highPower n p a) := by
    unfold highPower; infer_instance
  let heavy (n p : ℕ) := (forbidden n p).filter (critical n p)
  let visits (n p a : ℕ) : ℝ :=
    (if a%p ∈ forbidden n p then 1 else 0) + (if a%p ∈ heavy n p then 1 else 0)
  let weight (n z U a : ℕ) : ℝ :=
    ∑ p ∈ (Ioc z U).filter Nat.Prime, visits n p a * cost U p
  let exceptional (n z U : ℕ) (A : Finset ℕ) :=
    ((Ioc z U).filter Nat.Prime).biUnion (fun p => A.filter (highPower n p))
  let progression (M X : ℕ) := (Icc 1 X).image fun x => M*x
  have prime_cost : ∀ (s t : ℕ) (_hs : 256 ≤ s) (_ht : s ≤ t) (c : ℝ) (_hc : c ≤ 1/log t),
        (∑ p ∈ (Ioc s t).filter Nat.Prime, (1-c*log p)/p)
          ≤ log (log t/log s) - c*(log t-log s) + 5/3 * (1/log s - c) := @prime_estimates.2.2
  have center_bounds : ∀ {n a : ℕ} (_ha : 0 < a) (_hb : 3*a < n),
        2 ≤ center n a ∧ center n a + 1 < n^2 := @pair_facts.1
  have sum_cost_estimate : ∀ {n z U : ℕ} (_hz : 6 ≤ z)
        (A : Finset ℕ) {Y δ C : ℝ} (_hy : 0 ≤ Y) (_hd : 0 ≤ δ)
        (_hC : ∀ p ∈ (Ioc z U).filter Nat.Prime, ∀ b, b < p →
          ((A.filter fun x => x%p=b).card:ℝ) ≤ Y/p+δ)
        (_hwt : (∑ p ∈ (Ioc z U).filter Nat.Prime, cost U p / p) ≤ C),
        ∑ a ∈ A, weight n z U a ≤ 4*(Y*C+δ*U) := @weight_estimates.2.2.2.1
  have exception_count : ∀ {n z U : ℕ} (_hz : 6 ≤ z) (A : Finset ℕ)
        (_hA : ∀ a ∈ A, 0 < a ∧ 3*a < n)
        (F : ℕ → ℝ) (_h0 : ∀ p ∈ (Ioc z U).filter Nat.Prime, 0 ≤ F p)
        (_hC : ∀ p ∈ (Ioc z U).filter Nat.Prime, ∀ b, b < p^2 →
          ((A.filter fun x => x%(p^2)=b).card:ℝ) ≤ F p),
        ((exceptional n z U A).card:ℝ) ≤ 4 * ∑ p ∈ (Ioc z U).filter Nat.Prime, F p := @weight_estimates.2.2.2.2.1
  have enough_weight : ∀ {n z k K : ℕ} (A : Finset ℕ) {D R : ℝ}
        (_hk : 0 < k) (_hd : 4*((Nat.log 2 n:ℝ)+1) ≤ D*k) (_hr : 0 < R) (_hK : D+R ≤ K+1) (_hcut : n < Nat.pow z 80)
        (_ha : ∀ a ∈ A, 0 < a ∧ 3*a < n ∧ ∀ p, p.Prime → p ≤ z → ¬ p ∣ pairValue n a)
        (_hcost : (∑ a ∈ A, weight n z (2^k) a) + R*((exceptional n z (2^k) A).card+15)
          ≤ R*(A.card:ℝ)),
        ∃ S : Finset ℕ, 15 ≤ S.card ∧ ∀ a ∈ S, 0 < a ∧ 3*a < n ∧
          Nat.IsAtMostAlmostPrime K (pairValue n a) ∧
          ∀ p, p.Prime → p ∣ pairValue n a → n < Nat.pow p 80 := @sifted_splits.1
  have prog_card : ∀ {M : ℕ} (_hm : 0 < M) (X : ℕ),
        (progression M X).card = X := @progression_estimates.1
  have prog_mod : ∀ {M d : ℕ} (_hm : 0 < M) (_hd : 0 < d) (_hc : d.Coprime M)
        (X r : ℕ),
        (((progression M X).filter fun a => a%d=r).card:ℝ) ≤ (X:ℝ)/d+1 := @progression_estimates.2.1

  have prog_safety {n M z X a : ℕ} (hm : 0 < M)
      (hd : ∀ p, p.Prime → p ≤ z → p ∣ 6*M) (hn : 3*M*X < n) (ha : a ∈ progression M X) :
      0 < a ∧ 3*a < n ∧ ∀ p, p.Prime → p ≤ z → ¬ p ∣ pairValue n a := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
    obtain ⟨h0,hlt⟩ := mem_Icc.mp ht
    have ht0 : 0 < M*t := Nat.mul_pos hm h0
    have hn' : 3*(M*t) < n := by
      rw [←Nat.mul_assoc]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hlt) hn
    have hmin := (center_bounds ht0 hn').1
    refine ⟨ht0,hn',?_⟩
    intro p hp hl h
    have hd₁ := hd p hp hl
    have hd' : p ∣ center n (M*t) := by
      unfold center; rw [← Nat.mul_assoc]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd₁ _) _
    have hh := Nat.dvd_sub (dvd_pow hd' (by decide : 2 ≠ 0)) h
    unfold pairValue at hh
    rw [show center n (M*t)^2-(center n (M*t)^2-1)=1 by
      have h1 : 1 ≤ center n (M*t)^2 := by nlinarith
      omega] at hh
    exact hp.not_dvd_one hh

  have progression_sieve {n M z X k K : ℕ} {D R C B : ℝ}
      (hm : 0 < M) (hz : 6 ≤ z)
      (hd : ∀ p, p.Prime → p ≤ z → p ∣ 6*M) (hc : ∀ p : ℕ, p.Prime → z < p → p.Coprime M)
      (hn : 3*M*X < n) (hcut : n < Nat.pow z 80) (hk : 0 < k) (hD : 4*((Nat.log 2 n:ℝ)+1) ≤ D*k)
      (hr : 0 < R) (hK : D+R ≤ K+1)
      (hcost : (∑ p ∈ (Ioc z (2^k)).filter Nat.Prime, cost (2^k) p / p) ≤ C)
      (hsq : (∑ p ∈ (Ioc z (2^k)).filter Nat.Prime, (1:ℝ)/p^2) ≤ B)
      (hbound : 4*((X:ℝ)*C+2^k)+R*(4*(X*B+2^k)+15) ≤ R*X) :
      ∃ S : Finset ℕ, 15 ≤ S.card ∧ ∀ a ∈ S, 0 < a ∧ 3*a < n ∧
        Nat.IsAtMostAlmostPrime K (pairValue n a) ∧
        ∀ p, p.Prime → p ∣ pairValue n a → n < Nat.pow p 80 := by
    let A := progression M X
    let U := (2:ℕ)^k
    let P := (Ioc z U).filter Nat.Prime
    have hsafe (a : ℕ) (ha : a ∈ A) := prog_safety hm hd hn ha
    apply enough_weight A hk hD hr hK hcut hsafe
    have hw := sum_cost_estimate (n := n) (Y := X) (δ := 1) hz A
      (by positivity) (by norm_num) (by
        intro p hp b _
        obtain ⟨hl,hpr⟩ := mem_filter.mp hp
        exact prog_mod hm hpr.pos (hc p hpr (mem_Ioc.mp hl).1) X b) hcost
    have hA (a : ℕ) (h : a ∈ A) : 0 < a ∧ 3*a < n :=
      ⟨(hsafe a h).1,(hsafe a h).2.1⟩
    have hcard : (P.card:ℝ) ≤ U := by
      have h := card_le_card (show P ⊆ Ioc 0 U from fun p hp =>
        mem_Ioc.mpr ⟨(mem_filter.mp hp).2.pos,(mem_Ioc.mp (mem_filter.mp hp).1).2⟩)
      rw [Nat.card_Ioc,Nat.sub_zero] at h
      exact_mod_cast h
    have hsum := exception_count (z:=z) (U:=U) hz A hA
      (fun p => (X:ℝ)/(p:ℝ)^2+1) (by intros; positivity) (by
        intro p hp b _
        obtain ⟨hl,hpr⟩ := mem_filter.mp hp
        have h := prog_mod hm (pow_pos hpr.pos 2)
          ((hc p hpr (mem_Ioc.mp hl).1).pow_left 2) X b
        rw [show ((p^2:ℕ):ℝ)=(p:ℝ)^2 by simp] at h
        exact h)
    simp_rw [show ∀ p : ℕ, (X:ℝ)/(p:ℝ)^2+1 = (X:ℝ)*(1/(p:ℝ)^2)+1 from
      fun p => by ring] at hsum
    rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,mul_one] at hsum

    have he : ((exceptional n z U A).card:ℝ) ≤ 4*((X:ℝ)*B+2^k) := by
      apply hsum.trans
      have hs := mul_le_mul_of_nonneg_left hsq (by positivity : (0:ℝ)≤X)
      change (P.card:ℝ) ≤ ((2^k:ℕ):ℝ) at hcard
      push_cast at hcard
      unfold P U at *
      linarith
    rw [show A.card=X from prog_card hm X]
    push_cast at hw
    exact (add_le_add hw (mul_le_mul_of_nonneg_left (add_le_add_left he 15) hr.le)).trans
      (by simpa using hbound)

  have wheel_prime_cost {k z : ℕ} {C : ℝ} (hz : z ≤ 256)
      (hC : (∑ p ∈ (Ioc z 256).filter Nat.Prime, (1:ℝ)/p) ≤ C) (hk : 9 ≤ k) :
      (∑ p ∈ (Ioc z (2^k)).filter Nat.Prime, cost (2^k) p / p) ≤
        log ((k:ℝ)/8) + 8/k + C - 699/1000 := by
    have hu : 256 ≤ (2:ℕ)^k :=
      Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 8 ≤ k by omega)
    have hu' : 0 < log ((2^k:ℕ):ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < (2:ℕ)^k by omega))
    rw [split_low hz hu]
    have h₁ : (∑ p ∈ (Ioc z 256).filter Nat.Prime, cost (2^k) p / p) ≤ C := by
      apply le_trans _ hC
      apply sum_le_sum
      intro p hp
      exact div_le_div_of_nonneg_right
        (sub_le_self _ (mul_nonneg (one_div_pos.mpr hu').le (Real.log_natCast_nonneg _))) (by positivity)
    apply (add_le_add h₁ (prime_cost 256 (2^k) (by decide) hu _ le_rfl)).trans
    have ha : log ((256:ℕ):ℝ) = 8*log 2 := by
      rw [show (256:ℕ)=2^8 by decide,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_ofNat]
    have hb : log ((2^k:ℕ):ℝ) = k*log 2 := by push_cast; rw [Real.log_pow]
    have hln := Real.log_two_gt_d9
    have h2 : 0 < log 2 := by linarith
    have hkp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    rw [ha,hb,mul_div_mul_right _ _ h2.ne']
    rw [show (1:ℝ)/(k*log 2)*(k*log 2-8*log 2) = 1-8/k by field_simp]
    have hsmall : 5/3*(1/(8*log 2)) ≤ 301/1000 := by field_simp; linarith
    linarith [show 0 ≤ 1/((k:ℝ)*log 2) by positivity]

  have wheel_sieve {n M m z k : ℕ} {C B f : ℝ}
      (hm : 0 < M) (hm' : 3*M < 2^m)
      (hz : 6 ≤ z) (hz' : z ≤ 256)
      (hd : ∀ p, p.Prime → p ≤ z → p ∣ 6*M) (hc : ∀ p : ℕ, p.Prime → z < p → p.Coprime M)
      (hn : Nat.log 2 n = m+(k+9)) (hk : 9 ≤ k) (hcut : n < Nat.pow z 80)
      (hr : 0 < 16 - 4*((m:ℝ)+10)/k)
      (hcost : (∑ p ∈ (Ioc z 256).filter Nat.Prime, (1:ℝ)/p) ≤ C)
      (hsq : (∑ p ∈ (Ioc z 256).filter Nat.Prime, (1:ℝ)/p^2) ≤ B-1/256)
      (hB : 4*(B+1/512)+15/262144 ≤ 1-f)
      (hC : log ((k:ℝ)/8) + (8+f*(m+10))/k ≤ 4*f-C+699/1000-1/512) :
      ∃ S : Finset ℕ, 15 ≤ S.card ∧ ∀ a ∈ S, 0 < a ∧ 3*a < n ∧
        Nat.IsAtMostAlmostPrime 19 (pairValue n a) ∧
        ∀ p, p.Prime → p ∣ pairValue n a → n < Nat.pow p 80 := by
    have hn0 : n ≠ 0 := by rintro rfl; simp at hn
    have hspace : 3*M*2^(k+9) < n := by
      apply lt_of_lt_of_le _ (Nat.pow_log_le_self 2 hn0)
      rw [hn,pow_add 2 m]
      exact Nat.mul_lt_mul_of_pos_right hm' (by positivity)
    have hkp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hu : 256 ≤ (2:ℕ)^k :=
      Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 8 ≤ k by omega)
    refine progression_sieve (D := 4+4*((m:ℝ)+10)/k) hm hz hd hc hspace hcut (by omega) ?_
      hr ?_ (wheel_prime_cost hz' hcost hk) (wheel_squares hz' hsq hu)
      (wheel_numeric hk hr hB hC)
    · rw [hn,add_mul,div_mul_cancel₀ _ hkp.ne']
      push_cast
      linarith
    · push_cast; linarith
  exact ⟨@progression_sieve,@wheel_sieve⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
theorem uniform_nineteen (n : ℕ) (hn : 357 < n) :
    ∃ X : Finset ℕ, 15 ≤ X.card ∧ ∀ x ∈ X, 0 < x ∧ x < n ∧ 3 ∣ x ∧
      Nat.IsAtMostAlmostPrime 19 ((2*x*(n-x)-1)*(2*x*(n-x)+1)) ∧
      ∀ p, p.Prime → p ∣ (2*x*(n-x)-1)*(2*x*(n-x)+1) → n < Nat.pow p 80 := by
  let cost (U p : ℕ) : ℝ := 1 - (1 / log U) * log p
  let center (n a : ℕ) := 6*a*(n-3*a)
  let pairValue (n a : ℕ) := (center n a)^2 - 1
  let progression (M X : ℕ) := (Icc 1 X).image fun x => M*x
  have center_bounds : ∀ {n a : ℕ} (_ha : 0 < a) (_hb : 3*a < n),
        2 ≤ center n a ∧ center n a + 1 < n^2 := @pair_facts.1
  have pair_eq : ∀ {n a : ℕ} (_ha : 0 < a) (_hb : 3*a < n),
        pairValue n a = (center n a-1)*(center n a+1) := @pair_facts.2.1
  have prog_card : ∀ {M : ℕ} (_hm : 0 < M) (X : ℕ),
        (progression M X).card = X := @progression_estimates.1
  have large_19 : ∀ (n : ℕ) (_hn : 598 ≤ Nat.log 2 n),
        ∃ S : Finset ℕ, 15 ≤ S.card ∧ ∀ a ∈ S, 0 < a ∧ 3*a < n ∧
          Nat.IsAtMostAlmostPrime 19 (pairValue n a) ∧
          ∀ p, p.Prime → p ∣ pairValue n a → n < Nat.pow p 80 := @aux_large_19
  have progression_sieve : ∀ {n M z X k K : ℕ} {D R C B : ℝ}
        (_hm : 0 < M) (_hz : 6 ≤ z)
        (_hd : ∀ p, p.Prime → p ≤ z → p ∣ 6*M) (_hc : ∀ p : ℕ, p.Prime → z < p → p.Coprime M)
        (_hn : 3*M*X < n) (_hcut : n < Nat.pow z 80) (_hk : 0 < k) (_hD : 4*((Nat.log 2 n:ℝ)+1) ≤ D*k)
        (_hr : 0 < R) (_hK : D+R ≤ K+1)
        (_hcost : (∑ p ∈ (Ioc z (2^k)).filter Nat.Prime, cost (2^k) p / p) ≤ C)
        (_hsq : (∑ p ∈ (Ioc z (2^k)).filter Nat.Prime, (1:ℝ)/p^2) ≤ B)
        (_hbound : 4*((X:ℝ)*C+2^k)+R*(4*(X*B+2^k)+15) ≤ R*X),
        ∃ S : Finset ℕ, 15 ≤ S.card ∧ ∀ a ∈ S, 0 < a ∧ 3*a < n ∧
          Nat.IsAtMostAlmostPrime K (pairValue n a) ∧
          ∀ p, p.Prime → p ∣ pairValue n a → n < Nat.pow p 80 := @sieved_progressions.1
  have wheel_sieve : ∀ {n M m z k : ℕ} {C B f : ℝ}
        (_hm : 0 < M) (_hm' : 3*M < 2^m)
        (_hz : 6 ≤ z) (_hz' : z ≤ 256)
        (_hd : ∀ p, p.Prime → p ≤ z → p ∣ 6*M) (_hc : ∀ p : ℕ, p.Prime → z < p → p.Coprime M)
        (_hn : Nat.log 2 n = m+(k+9)) (_hk : 9 ≤ k) (_hcut : n < Nat.pow z 80)
        (_hr : 0 < 16 - 4*((m:ℝ)+10)/k)
        (_hcost : (∑ p ∈ (Ioc z 256).filter Nat.Prime, (1:ℝ)/p) ≤ C)
        (_hsq : (∑ p ∈ (Ioc z 256).filter Nat.Prime, (1:ℝ)/p^2) ≤ B-1/256)
        (_hB : 4*(B+1/512)+15/262144 ≤ 1-f)
        (_hC : log ((k:ℝ)/8) + (8+f*(m+10))/k ≤ 4*f-C+699/1000-1/512),
        ∃ S : Finset ℕ, 15 ≤ S.card ∧ ∀ a ∈ S, 0 < a ∧ 3*a < n ∧
          Nat.IsAtMostAlmostPrime 19 (pairValue n a) ∧
          ∀ p, p.Prime → p ∣ pairValue n a → n < Nat.pow p 80 := @sieved_progressions.2

  have first_wheel (n : ℕ) (hl : 33 ≤ Nat.log 2 n) (hu : Nat.log 2 n ≤ 250) :
      ∃ S : Finset ℕ, 15 ≤ S.card ∧ ∀ a ∈ S, 0 < a ∧ 3*a < n ∧
        Nat.IsAtMostAlmostPrime 19 (pairValue n a) ∧
        ∀ p, p.Prime → p ∣ pairValue n a → n < Nat.pow p 80 := by
    let k := Nat.log 2 n-24
    have hk : 9 ≤ k := by dsimp [k]; omega
    have h₁ : (9:ℝ) ≤ k := by exact_mod_cast hk
    have h₂ : (k:ℝ) ≤ 226 := by exact_mod_cast (show k ≤ 226 by dsimp [k]; omega)
    refine wheel_sieve (m:=15) (M:=5005) (z:=13) (k:=k) (f:=912/1000)
      (by decide) (by decide) (by decide) (by decide) ?_ (fun p => coprime5005 (p:=p))
      (by dsimp [k]; omega) hk ?_ ?_ low_prime_cost low_square_cost (by norm_num) ?_
    · intro p hp hl
      have h2 := hp.two_le
      interval_cases p <;> first | decide | norm_num at hp
    · exact (Nat.lt_pow_of_log_lt (by decide : 1 < 2)
        (show Nat.log 2 n < 251 by omega)).trans_le (by decide : 2^251 ≤ (13:ℕ)^80)
    · rw [sub_pos,div_lt_iff₀ (by linarith : (0:ℝ)<k)]
      push_cast; linarith
    · apply log_interval (by norm_num) h₁ h₂
      · have ht := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 9/8)
        push_cast
        linarith
      · have ht := Real.log_le_log (by norm_num : (0:ℝ) < 226/8) (by norm_num : (226:ℝ)/8 ≤ 2^5)
        rw [Real.log_pow] at ht
        push_cast at ht ⊢
        linarith [Real.log_two_lt_d9]

  have second_wheel (n : ℕ) (hl : 250 ≤ Nat.log 2 n) (hu : Nat.log 2 n ≤ 500) :
      ∃ S : Finset ℕ, 15 ≤ S.card ∧ ∀ a ∈ S, 0 < a ∧ 3*a < n ∧
        Nat.IsAtMostAlmostPrime 19 (pairValue n a) ∧
        ∀ p, p.Prime → p ∣ pairValue n a → n < Nat.pow p 80 := by
    let k := Nat.log 2 n-132
    have hk : 118 ≤ k := by dsimp [k]; omega
    have h₁ : (118:ℝ) ≤ k := by exact_mod_cast hk
    have h₂ : (k:ℝ) ≤ 465 := by exact_mod_cast (show k ≤ 465 by dsimp [k]; omega)
    refine wheel_sieve (m:=123) (M:=primorial 97) (z:=97) (k:=k) (f:=971/1000)
      (primorial_pos _) (by decide +kernel) (by decide) (by decide)
      (fun _ hp h => dvd_mul_of_dvd_right (hp.dvd_primorial_iff.mpr h) _)
      (fun _ hp h => hp.coprime_iff_not_dvd.mpr (fun d => (Nat.not_le_of_gt h) (hp.dvd_primorial_iff.mp d)))
      (by dsimp [k]; omega) (by omega) ?_ ?_ high_prime_cost high_square_cost (by norm_num) ?_
    · exact (Nat.lt_pow_of_log_lt (by decide : 1 < 2)
        (show Nat.log 2 n < 501 by omega)).trans_le (by decide +kernel : 2^501 ≤ (97:ℕ)^80)
    · rw [sub_pos,div_lt_iff₀ (by linarith : (0:ℝ)<k)]
      push_cast; linarith
    · apply log_interval (by norm_num) h₁ h₂
      · have ht := Real.log_le_log (by norm_num : (0:ℝ) < 118/8) (by norm_num : (118:ℝ)/8 ≤ 2^4)
        rw [Real.log_pow] at ht
        push_cast at ht ⊢
        linarith [Real.log_two_lt_d9]
      · have ht := Real.log_le_log (by norm_num : (0:ℝ) < (465/8)^10)
          (by norm_num : ((465:ℝ)/8)^10 ≤ 2^59)
        rw [Real.log_pow,Real.log_pow] at ht
        push_cast at ht ⊢
        linarith [Real.log_two_lt_d9]

  have third_wheel (n : ℕ) (hl : 500 ≤ Nat.log 2 n) (hu : Nat.log 2 n ≤ 597) :
      ∃ S : Finset ℕ, 15 ≤ S.card ∧ ∀ a ∈ S, 0 < a ∧ 3*a < n ∧
        Nat.IsAtMostAlmostPrime 19 (pairValue n a) ∧
        ∀ p, p.Prime → p ∣ pairValue n a → n < Nat.pow p 80 := by
    let k := Nat.log 2 n-253
    have hk : 247 ≤ k := by dsimp [k]; omega
    have h₁ : (247:ℝ) ≤ k := by exact_mod_cast hk
    have h₂ : (k:ℝ) ≤ 344 := by exact_mod_cast (show k ≤ 344 by dsimp [k]; omega)
    refine wheel_sieve (m:=244) (M:=primorial 181) (z:=181) (k:=k) (f:=975/1000)
      (primorial_pos _) (by decide +kernel) (by decide) (by decide)
      (fun _ hp h => dvd_mul_of_dvd_right (hp.dvd_primorial_iff.mpr h) _)
      (fun _ hp h => hp.coprime_iff_not_dvd.mpr (fun d => (Nat.not_le_of_gt h) (hp.dvd_primorial_iff.mp d)))
      (by dsimp [k]; omega) (by omega) ?_ ?_ last_prime_cost last_square_cost (by norm_num) ?_
    · exact (Nat.lt_pow_of_log_lt (by decide : 1 < 2)
        (show Nat.log 2 n < 598 by omega)).trans_le (by decide +kernel : 2^598 ≤ (181:ℕ)^80)
    · rw [sub_pos,div_lt_iff₀ (by linarith : (0:ℝ)<k)]
      push_cast; linarith
    · apply log_interval (by norm_num) h₁ h₂
      · have ht := Real.log_le_log (by norm_num : (0:ℝ) < 247/8) (by norm_num : (247:ℝ)/8 ≤ 2^5)
        rw [Real.log_pow] at ht
        push_cast at ht ⊢
        linarith [Real.log_two_lt_d9]
      · have ht := Real.log_le_log (by norm_num : (0:ℝ) < (344/8)^11)
          (by norm_num : ((344:ℝ)/8)^11 ≤ 2^60)
        rw [Real.log_pow,Real.log_pow] at ht
        push_cast at ht ⊢
        linarith [Real.log_two_lt_d9]

  have small_prime_cost :
      (∑ p ∈ (Ioc 10 256).filter Nat.Prime, cost 256 p / p) ≤ 51/100 := by
    have h := upper_grid (S := (Ioc 10 256).filter Nat.Prime) id
      (fun p hp => (mem_filter.mp hp).2.pos) 810000 (by decide +kernel)
    have hu : (∑ p ∈ (Ioc 10 256).filter Nat.Prime, (1:ℝ)/p) ≤ 81/100 :=
      h.trans (by norm_num)
    apply le_trans _ ((mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 5/8)).trans (by norm_num))
    rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    have hl := (mem_Ioc.mp (mem_filter.mp hp).1).1
    have h1 : 0 < log ((256:ℕ):ℝ) := Real.log_pos (by norm_num)
    have h2 := Real.log_le_log (by norm_num : (0:ℝ) < 2^3)
      (show (2:ℝ)^3 ≤ p by exact_mod_cast (show (2:ℕ)^3 ≤ p by omega))
    have hb : log ((256:ℕ):ℝ) = 8*log 2 := by
      rw [show (256:ℕ)=2^8 by decide,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_ofNat]
    rw [Real.log_pow] at h2
    push_cast at h2
    have hc : cost 256 p ≤ 5/8 := by
      unfold cost; rw [one_div,inv_mul_eq_div,sub_le_comm,le_div_iff₀ h1,hb]
      linarith
    rw [←mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right hc (by positivity)

  have small_wheel (n : ℕ) (hl : 21 ≤ Nat.log 2 n) (hu : Nat.log 2 n ≤ 32) :
      ∃ S : Finset ℕ, 15 ≤ S.card ∧ ∀ a ∈ S, 0 < a ∧ 3*a < n ∧
        Nat.IsAtMostAlmostPrime 19 (pairValue n a) ∧
        ∀ p, p.Prime → p ∣ pairValue n a → n < Nat.pow p 80 := by
    have h0 : n ≠ 0 := by rintro rfl; simp at hl
    have hspace : 3*35*16384 < n :=
      lt_of_lt_of_le (by decide : 3*35*16384 < 2^21) ((Nat.le_log_iff_pow_le (by decide) h0).mp hl)
    refine progression_sieve (D:=17) (R:=3) (k:=8) (by decide) (by decide) wheel35_dvd ?_
      hspace ?_ (by decide) ?_ (by norm_num) (by norm_num) small_prime_cost small_square_cost (by norm_num)
    · intro p hp h
      apply hp.coprime_iff_not_dvd.mpr
      rw [show (35:ℕ)=5*7 by decide,hp.dvd_mul]
      exact not_or.mpr ⟨Nat.not_dvd_of_pos_of_lt (by decide) (by omega),
        Nat.not_dvd_of_pos_of_lt (by decide) (by omega)⟩
    · exact (Nat.lt_pow_of_log_lt (by decide : 1 < 2)
        (show Nat.log 2 n < 33 by omega)).trans_le (by decide : 2^33 ≤ (10:ℕ)^80)
    · have h : (Nat.log 2 n:ℝ) ≤ 32 := by exact_mod_cast hu
      push_cast
      linarith

  have tiny_sieve (n z M : ℕ) (hm : 0 < M) (hz : 0 < z)
      (hn : 3*M*15 < n) (hcut : n < Nat.pow z 80) (hb : 6*M*15*n+1 < z^10)
      (hd : ∀ p, p.Prime → p ≤ z → p ∣ 6*M) :
      ∃ S : Finset ℕ, 15 ≤ S.card ∧ ∀ a ∈ S, 0 < a ∧ 3*a < n ∧
        Nat.IsAtMostAlmostPrime 18 (pairValue n a) ∧
        ∀ p, p.Prime → p ∣ pairValue n a → n < Nat.pow p 80 := by
    refine ⟨progression M 15,by rw [prog_card hm],?_⟩
    intro a ha
    obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
    obtain ⟨ht0,h15⟩ := mem_Icc.mp ht
    have h0 : 0 < M*t := Nat.mul_pos hm ht0
    have hlt : 3*(M*t) < n := by
      rw [←Nat.mul_assoc]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ h15) hn
    have hmin := (center_bounds h0 hlt).1
    have hu : center n (M*t)+1 < z^(9+1) := by
      apply lt_of_le_of_lt _ hb
      unfold center
      rw [← Nat.mul_assoc 6 M t]
      exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left _ h15) (Nat.sub_le _ _)) _
    have hs (p : ℕ) (hp : p.Prime) (h : p ≤ z) :
        ¬p ∣ center n (M*t)-1 ∧ ¬p ∣ center n (M*t)+1 := by
      have hv : p ∣ center n (M*t) := by
        unfold center; rw [←Nat.mul_assoc 6 M t]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hd p hp h) _) _
      constructor
      · intro e
        have hh := Nat.dvd_sub hv e
        rw [show center n (M*t)-(center n (M*t)-1)=1 by omega] at hh
        exact hp.not_dvd_one hh
      · intro e
        have hh := Nat.dvd_sub e hv
        rw [show center n (M*t)+1-center n (M*t)=1 by omega] at hh
        exact hp.not_dvd_one hh
    obtain ⟨h₁,h₂⟩ := both_almost hz hmin hu hs
    refine ⟨h0,hlt,?_,?_⟩
    · rw [pair_eq h0 hlt]
      exact h₁.mul h₂
    · intro p hp hdiv
      have hle : z < p := by
        rw [pair_eq h0 hlt,hp.dvd_mul] at hdiv
        exact lt_of_not_ge (fun h => not_or.mpr (hs p hp h) hdiv)
      exact hcut.trans_le (Nat.pow_le_pow_left hle.le 80)

  have bounded_18 (n : ℕ) (hn : 357 < n) (hu : Nat.log 2 n < 21) :
      ∃ S : Finset ℕ, 15 ≤ S.card ∧ ∀ a ∈ S, 0 < a ∧ 3*a < n ∧
        Nat.IsAtMostAlmostPrime 18 (pairValue n a) ∧
        ∀ p, p.Prime → p ∣ pairValue n a → n < Nat.pow p 80 := by
    have hmid := Nat.lt_pow_of_log_lt (by decide : 1 < 2) hu
    by_cases hsmall : n ≤ 1575
    · refine tiny_sieve n 4 1 (by decide) (by decide) (by omega) ?_ ?_ ?_
      · exact hmid.trans_le (by decide)
      · exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left _ hsmall) _) (by decide)
      · intro p hp hl
        have h2 := hp.two_le
        interval_cases p <;> first | decide | norm_num at hp
    · refine tiny_sieve n 10 35 (by decide) (by decide) (by omega) ?_ ?_ ?_
      · exact hmid.trans_le (by decide)
      · exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left _ hmid.le) _) (by decide)
      · intro p hp hl
        have h2 := hp.two_le
        interval_cases p <;> first | decide | norm_num at hp
  have hs : ∃ S : Finset ℕ, 15 ≤ S.card ∧ ∀ a ∈ S, 0 < a ∧ 3*a < n ∧
      Nat.IsAtMostAlmostPrime 19 (pairValue n a) ∧
      ∀ p, p.Prime → p ∣ pairValue n a → n < Nat.pow p 80 := by
    rcases lt_or_ge (Nat.log 2 n) 21 with h₁|h₁
    · obtain ⟨S,hS,ha⟩ := bounded_18 n hn h₁
      refine ⟨S,hS,?_⟩
      intro a hm
      obtain ⟨h0,hlt,⟨hne,hcard⟩,hcut⟩ := ha a hm
      exact ⟨h0,hlt,⟨hne,hcard.trans (by decide)⟩,hcut⟩
    rcases lt_or_ge (Nat.log 2 n) 33 with h₂|h₂
    · exact small_wheel n h₁ (by omega)
    rcases lt_or_ge (Nat.log 2 n) 250 with h₃|h₃
    · exact first_wheel n h₂ h₃.le
    rcases lt_or_ge (Nat.log 2 n) 500 with h₅|h₅
    · exact second_wheel n h₃ h₅.le
    rcases lt_or_ge (Nat.log 2 n) 598 with h₄|h₄
    · exact third_wheel n h₅ (by omega)
    exact large_19 n h₄
  obtain ⟨S,hcard,hS⟩ := hs
  have hinj : Function.Injective (fun a : ℕ => 3*a) := fun _ _ h => by dsimp at h; omega
  refine ⟨S.image (fun a => 3*a),by rw [card_image_of_injective _ hinj]; exact hcard,?_⟩
  intro x hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨h0,hlt,hf⟩ := hS a ha
  refine ⟨by omega,hlt,dvd_mul_right 3 a,?_⟩
  have he : 2*(3*a)*(n-3*a) = center n a := by unfold center; ring
  rw [he,←pair_eq h0 hlt]
  exact hf

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
/-- A large square divisor places n−6a on an ellipse. Each short chord vector occurs at most once. -/
private theorem aux_large_squares :
    let center (n a : ℕ) := 6*a*(n-3*a)
    let pairValue (n a : ℕ) := (center n a)^2 - 1
    (∀ {n j k t : ℕ} (_hj : 650 ≤ j) (_hl : 17*j ≤ k) (_hu : k < 18*j)
        (_ht : t = 2*k-2*j) (_hn : n < 2^(2*k))
        (S : Finset ℕ) (_hS : ∀ a ∈ S, 0 < a ∧ 6*a ≤ n ∧
          ∃ p : ℕ, p.Prime ∧ 2^t < p ∧ p^2 ∣ pairValue n a),
        S.card ≤ 2^t) := by
  intro center pairValue
  have center_bounds : ∀ {n a : ℕ} (_ha : 0 < a) (_hb : 3*a < n),
        2 ≤ center n a ∧ center n a + 1 < n^2 := @pair_facts.1
  have square_side : ∀ {n a p : ℕ} (_ha : 0 < a) (_han : 3*a < n)
        (_hp : p.Prime) (_hp2 : 2 < p) (_hd : p^2 ∣ pairValue n a),
        p^2 ∣ center n a-1 ∨ p^2 ∣ center n a+1 := @pair_facts.2.2.2.2.2.2

  have ellipse_cover {n T R a p : ℕ} (ha : 0 < a) (han : 6*a ≤ n)
      (hp : p.Prime) (hp2 : 2 < p) (ht : T < p) (hs : n ≤ T*R)
      (hd : p^2 ∣ pairValue n a) :
      ∃ m ∈ Icc 1 (R^2), ∃ Q ∈ ({n^2-2,n^2+2} : Finset ℕ),
        p ≤ n ∧ (n-6*a)^2+2*m*p^2=Q := by
    have hlt : 3*a < n := by omega
    obtain ⟨hmin,hmax⟩ := center_bounds ha hlt
    have he : (n-6*a)^2 + 2*center n a = n^2 := by
      unfold center
      have h₁ : n-6*a+6*a=n := by omega
      have h₂ : n-3*a=n-6*a+3*a := by omega
      rw [h₂]
      calc
        _ = (n-6*a+6*a)^2 := by ring
        _ = _ := by rw [h₁]
    have hm (m : ℕ) (hm₁ : 0 < p^2*m) (hm₂ : p^2*m < n^2) : m ∈ Icc 1 (R^2) ∧ p ≤ n := by
      have hmpos := Nat.pos_of_mul_pos_left hm₁
      have hp' := (Nat.le_mul_of_pos_right (p^2) hmpos).trans hm₂.le
      refine ⟨mem_Icc.mpr ⟨hmpos,?_⟩,le_of_not_gt (fun h =>
        (Nat.not_le_of_gt (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0))) hp')⟩
      have he' := Nat.pow_le_pow_left (hs.trans (Nat.mul_le_mul_right R ht.le)) 2
      rw [mul_pow] at he'
      exact Nat.le_of_mul_le_mul_left (hm₂.le.trans he') (by positivity)
    rcases square_side ha hlt hp hp2 hd with ⟨m,h⟩|⟨m,h⟩
    · obtain ⟨hmem,hp'⟩ := hm m (by omega) (by omega)
      refine ⟨m,hmem,n^2-2,by simp,hp',?_⟩
      rw [show 2*m*p^2 = 2*(p^2*m) by ring]
      omega
    · obtain ⟨hmem,hp'⟩ := hm m (by omega) (by omega)
      refine ⟨m,hmem,n^2+2,by simp,hp',?_⟩
      rw [show 2*m*p^2 = 2*(p^2*m) by ring]
      omega

  have large_squares {n T R b : ℕ} (ht : 2 ≤ T) (hs : n ≤ T*R) (hb : 0 < b)
      (S : Finset ℕ) (hS : ∀ a ∈ S, 0 < a ∧ 6*a ≤ n ∧
        ∃ p : ℕ, p.Prime ∧ T < p ∧ p^2 ∣ pairValue n a) :
      S.card ≤ R^2*2*(b^2+(2*n/b+1)) := by
    let sides : Finset ℕ := {n^2-2,n^2+2}
    let I := Icc 1 (R^2) ×ˢ sides
    let F (e : ℕ × ℕ) := (Icc 0 n ×ˢ Icc 0 n).filter
      (fun x : ℕ × ℕ => x.1^2 + 2*e.1*x.2^2 = e.2)
    let f (a : ℕ) := n-6*a
    have hinj : Set.InjOn f (↑S : Set ℕ) := by
      intro a ha c hc he
      have h₁ := (hS a ha).2.1
      have h₂ := (hS c hc).2.1
      dsimp [f] at he
      omega
    have hsub : S.image f ⊆ I.biUnion (fun e => (F e).image Prod.fst) := by
      intro y hy
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
      obtain ⟨ha,han,p,hp,hpt,hd⟩ := hS a ha
      obtain ⟨m,hm,Q,hQ,hpn,he⟩ := ellipse_cover ha han hp (ht.trans_lt hpt) hpt hs hd
      exact mem_biUnion.mpr ⟨(m,Q),mem_product.mpr ⟨hm,hQ⟩,mem_image.mpr ⟨(n-6*a,p),
        mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
          mem_Icc.mpr ⟨by omega,hpn⟩⟩,he⟩,rfl⟩⟩
    have hI : I.card ≤ R^2 * 2 := by
      have hx : sides.card ≤ 2 := (card_insert_le _ _).trans (by simp)
      unfold I
      rw [card_product,Nat.card_Icc]
      apply Nat.mul_le_mul (by omega) hx
    rw [←card_image_iff.mpr hinj]
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    calc
      _ ≤ ∑ _e ∈ I, (b^2+(2*n/b+1)) := by
        apply sum_le_sum
        intro e he
        have hm := (mem_Icc.mp (mem_product.mp he).1).1
        apply card_image_le.trans
        apply points (M:=2*e.1) (Q:=e.2) (by omega) hb
        intro x hx
        obtain ⟨hy,hz⟩ := mem_filter.mp hx
        obtain ⟨h₁,h₂⟩ := mem_product.mp hy
        exact ⟨(mem_Icc.mp h₁).2,(mem_Icc.mp h₂).2,hz⟩
      _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ hI

  have ellipse_size {n j k t : ℕ} (hj : 650 ≤ j) (hl : 17*j ≤ k) (hu : k < 18*j)
      (ht : t = 2*k-2*j) (hn : n < 2^(2*k))
      (S : Finset ℕ) (hS : ∀ a ∈ S, 0 < a ∧ 6*a ≤ n ∧
        ∃ p : ℕ, p.Prime ∧ 2^t < p ∧ p^2 ∣ pairValue n a) :
      S.card ≤ 2^t := by
    have hT : 2 ≤ (2:ℕ)^t :=
      Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 1 ≤ t)
    have hR : n ≤ 2^t*2^(2*j) := by
      rw [←pow_add,show t+2*j=2*k by omega]; exact hn.le
    have hs := large_squares (b:=2^(12*j)) hT hR (by positivity) S hS
    have hb : 2*n / 2^(12*j) ≤ 2^(24*j) := by
      apply Nat.div_le_of_le_mul
      rw [←pow_add]
      calc
        _ ≤ 2*2^(2*k) := Nat.mul_le_mul_left 2 hn.le
        _ = 2^(2*k+1) := by rw [pow_succ,Nat.mul_comm]
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    have h₁ : 1 ≤ (2:ℕ)^(24*j) := one_le_pow₀ (by decide)
    have h₂ : ((2:ℕ)^(12*j))^2 = 2^(24*j) := by rw [←pow_mul,show 12*j*2=24*j by omega]
    apply hs.trans
    apply le_trans (Nat.mul_le_mul_left _ (show ((2:ℕ)^(12*j))^2+(2*n/2^(12*j)+1) ≤ 2^(24*j)*4 by omega))
    rw [←pow_mul,←pow_succ,show (4:ℕ)=2^2 by decide,←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact @ellipse_size

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
/-- The cost of the progression for p depends on its length. Increase the rounding allowance only at the two thresholds that need it. -/
private theorem late_estimates :
    let sift (B : ℕ → Finset ℕ) (A P : Finset ℕ) : Finset ℕ :=
      A.filter fun x => ∀ p ∈ P, x % p ∉ B p
    let rate (B : ℕ → Finset ℕ) (p : ℕ) : ℝ := (B p).card / (p : ℝ)
    let density (B : ℕ → Finset ℕ) (P : Finset ℕ) : ℝ :=
      ∏ p ∈ P, (1 - rate B p)
    let primesTo (j : ℕ) : Finset ℕ := (Ioc 4 (2^j)).filter Nat.Prime
    let forbidden (n p : ℕ) : Finset ℕ :=
      (range p).filter fun a =>
        let x : ZMod p := a
        6*x*((n : ZMod p)-3*x)=1 ∨ 6*x*((n : ZMod p)-3*x) = -1
    let cost (U p : ℕ) : ℝ := 1 - (1 / log U) * log p
    let center (n a : ℕ) := 6*a*(n-3*a)
    let pairValue (n a : ℕ) := (center n a)^2 - 1
    let survivors (n j N : ℕ) : Finset ℕ :=
      sift (forbidden n) (range (2^N)) (primesTo j)
    let expected (n j N : ℕ) : ℝ := 2^N * density (forbidden n) (primesTo j)
    let positiveSieve (n j N : ℕ) := (survivors n j N).erase 0
    let critical (n p a : ℕ) : Prop := (6:ZMod p)*a = n
    let _criticalDecidable (n p a : ℕ) : Decidable (critical n p a) :=
      inferInstanceAs (Decidable ((6:ZMod p)*a = n))
    let highPower (n p a : ℕ) : Prop := p^2 ∣ pairValue n a ∧ (critical n p a → p^3 ∣ pairValue n a)
    let _highPowerDecidable (n p a : ℕ) : Decidable (highPower n p a) := by
      unfold highPower; infer_instance
    let heavy (n p : ℕ) := (forbidden n p).filter (critical n p)
    let visits (n p a : ℕ) : ℝ :=
      (if a%p ∈ forbidden n p then 1 else 0) + (if a%p ∈ heavy n p then 1 else 0)
    let weight (n z U a : ℕ) : ℝ :=
      ∑ p ∈ (Ioc z U).filter Nat.Prime, visits n p a * cost U p
    let exceptional (n z U : ℕ) (A : Finset ℕ) :=
      ((Ioc z U).filter Nat.Prime).biUnion (fun p => A.filter (highPower n p))
    (∀ {n j k N : ℕ} (_hj : 650 ≤ j) (_hl : 17*j ≤ k)
        (_hu : 25*k ≤ 426*j) (_hn : k+17*j ≤ N+1),
        (∑ a ∈ positiveSieve n j N, weight n (2^j) (2^k) a) ≤
          787/100 * expected n j N) ∧
    (∀ {n j k N t : ℕ} (_hj : 650 ≤ j) (_hl : 3*j ≤ k)
        (_hn : k+23*j ≤ N+1) (_hspace : 4*2^N ≤ n)
        (_ht : k ≤ t) (_hroom : t+j+32 ≤ N),
        ((exceptional n (2^j) (2^t) (positiveSieve n j N)).card:ℝ) ≤
          1/1000 * expected n j N) := by
  intro sift rate density primesTo forbidden cost center pairValue survivors expected positiveSieve critical _criticalDecidable highPower _highPowerDecidable heavy visits weight exceptional
  let mass (n : ℕ) : ℝ := ∑ d ∈ Ioc 0 n, ArithmeticFunction.vonMangoldt d / d
  let potential (n : ℕ) : ℝ :=
    log (log n) + (mass n - log n - 2/3)/log n
  let guardLog (t : ℝ) : ℝ :=
    max (log (26/25)) (min (log (3/2)) (log (3/2)+(log (16*log 2)-t)/10))
  let scale (j : ℕ) : ℝ :=
    if j ≤ 8 then j+1 else exp (guardLog (potential (2^j))) * (exp (potential (2^j))/log 2)
  let budget (j N : ℕ) : ℝ := (17*scale j/((N:ℝ)+1))^18
  let medium (j k : ℕ) : Finset ℕ := (Ioc (2^j) (2^k)).filter Nat.Prime
  have prime_cost : ∀ (s t : ℕ) (_hs : 256 ≤ s) (_ht : s ≤ t) (c : ℝ) (_hc : c ≤ 1/log t),
        (∑ p ∈ (Ioc s t).filter Nat.Prime, (1-c*log p)/p)
          ≤ log (log t/log s) - c*(log t-log s) + 5/3 * (1/log s - c) := @prime_estimates.2.2
  have scale_late : ∀ {j : ℕ} (_hj : 650 ≤ j),
        scale j ≤ 26/25*(j:ℝ) := @sieve_weights.2.1
  have scale_pos : ∀ (j : ℕ),
        0 < scale j := @sieve_weights.2.2.1
  have medium_mem : ∀ {j k p : ℕ} (_h : p ∈ medium j k),
        p.Prime ∧ 2^j < p ∧ p ≤ 2^k := @sieve_residues.1
  have expected_pos : ∀ (n j N : ℕ),
        0 < expected n j N := @sieve_residues.2.1
  have member_bounds : ∀ {n j N a : ℕ} (_hn : 4*2^N ≤ n)
        (_ha : a ∈ positiveSieve n j N),
        0 < a ∧ 3*a < n ∧ a < 2^N := @sieve_residues.2.2.2.1
  have short_residue : ∀ {n j k N p b : ℕ} (_hj : 9 ≤ j)
        {e : ℝ} (_hn : k ≤ N) (_hc : budget j (N-k) ≤ e) (_hp : p ∈ medium j k) (_hb : b < p),
        (((survivors n j N).filter (fun x => x%p=b)).card : ℝ) ≤
          (1+e) * expected n j N / p := @sieve_residues.2.2.2.2.2.1
  have square_residue_count : ∀ {n j k N p b : ℕ} (_hj : 9 ≤ j)
        (_hn : k + 33*j ≤ N+1 ∨ (650 ≤ j ∧ k + 23*j ≤ N+1)) (_hp : p ∈ medium j k) (_hs : p^2 ≤ 2^k) (_hb : b < p^2),
        (((positiveSieve n j N).filter (fun x => x%(p^2)=b)).card : ℝ) ≤
          101/100 * expected n j N / (p:ℝ)^2 := @sieve_residues.2.2.2.2.2.2.2.1
  have late_density : ∀ {n j N m : ℕ} (_hj : 650 ≤ j) (_hm : m+j+32 ≤ N),
        4294967296*2^m ≤ expected n j N := @sieve_residues.2.2.2.2.2.2.2.2.2.1
  have cost_nonneg : ∀ {U p : ℕ} (_hp : p.Prime) (_hu : p ≤ U),
        0 ≤ cost U p := @weight_estimates.1
  have sum_visits : ∀ {n p : ℕ} (_hp : p.Prime) (_h7 : 7 ≤ p)
        (A : Finset ℕ) (C : ℝ) (_h0 : 0 ≤ C)
        (_hC : ∀ b, b < p → ((A.filter fun x => x%p=b).card:ℝ) ≤ C),
        ∑ a ∈ A, visits n p a ≤ 4*C := @weight_estimates.2.2.1
  have exception_count : ∀ {n z U : ℕ} (_hz : 6 ≤ z) (A : Finset ℕ)
        (_hA : ∀ a ∈ A, 0 < a ∧ 3*a < n)
        (F : ℕ → ℝ) (_h0 : ∀ p ∈ (Ioc z U).filter Nat.Prime, 0 ≤ F p)
        (_hC : ∀ p ∈ (Ioc z U).filter Nat.Prime, ∀ b, b < p^2 →
          ((A.filter fun x => x%(p^2)=b).card:ℝ) ≤ F p),
        ((exceptional n z U A).card:ℝ) ≤ 4 * ∑ p ∈ (Ioc z U).filter Nat.Prime, F p := @weight_estimates.2.2.2.2.1
  have large_square_residue : ∀ {n j N p b : ℕ} (_hp : p.Prime),
        (((positiveSieve n j N).filter (fun x => x%(p^2)=b)).card : ℝ) ≤
          2^N / (p:ℝ)^2+1 := @progression_estimates.2.2.1

  have late_primes {j k : ℕ} (hj : 650 ≤ j) (hl : 17*j ≤ k) (hu : 25*k ≤ 426*j) :
      (∑ p ∈ medium j k, cost (2^k) p / p) ≤ 19/10 ∧
      (∑ p ∈ medium (11*j) k, cost (2^k) p / p) ≤ 86/1000 ∧
      (∑ p ∈ medium (15*j) k, cost (2^k) p / p) ≤ 11/1000 := by
    have bound (r : ℕ) (hr : 0 < r) (hu' : r ≤ 17) (L : ℝ) (hL : log (426/(25*r)) ≤ L) :
        (∑ p ∈ medium (r*j) k, cost (2^k) p / p) ≤
          L - (1-r/17) + 5/3*(1/(450*r)) := by
      have hrl := Nat.mul_le_mul_right j hr
      have hrh := Nat.mul_le_mul_right j hu'
      have hs : 256 ≤ (2:ℕ)^(r*j) :=
        Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 8 ≤ r*j by omega)
      have ht : (2:ℕ)^(r*j) ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
      apply (prime_cost _ _ hs ht _ le_rfl).trans
      have hr' : (0:ℝ) < r := by exact_mod_cast hr
      have hs' : log ((2^(r*j):ℕ):ℝ) = r * ((j:ℝ) * log 2) := by
        push_cast; rw [Real.log_pow,Nat.cast_mul,mul_assoc]
      have ht' : log ((2^k:ℕ):ℝ) = k * log 2 := by push_cast; rw [Real.log_pow]
      have hj' : (650:ℝ) ≤ j := by exact_mod_cast hj
      have hl' : (17:ℝ)*j ≤ k := by exact_mod_cast hl
      have hu' : 25*(k:ℝ) ≤ 426*j := by exact_mod_cast hu
      have hln := Real.log_two_gt_d9
      have hpos : 450*r ≤ log ((2^(r*j):ℕ):ℝ) := by
        rw [hs',mul_comm (450:ℝ)]
        exact mul_le_mul_of_nonneg_left (by nlinarith) hr'.le
      have hlow : 17*log ((2^(r*j):ℕ):ℝ) ≤ r*log ((2^k:ℕ):ℝ) := by
        rw [hs',ht',mul_left_comm,←mul_assoc (17:ℝ)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl' (by linarith)) hr'.le
      have hhi : 25*r*log ((2^k:ℕ):ℝ) ≤ 426*log ((2^(r*j):ℕ):ℝ) := by
        rw [hs',ht',mul_assoc,mul_left_comm,mul_left_comm (426:ℝ),←mul_assoc (25:ℝ),←mul_assoc (426:ℝ)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu' (by linarith)) hr'.le
      generalize log ((2^(r*j):ℕ):ℝ) = a at *
      generalize log ((2^k:ℕ):ℝ) = b at *
      have ha : 0 < a := by nlinarith
      have hb : 0 < b := by nlinarith
      have hlog := (Real.log_le_log (div_pos hb ha)
        (show b/a ≤ 426/(25*r) by rw [div_le_div_iff₀ ha (by positivity)]; linarith)).trans hL
      have h₁ : 1-(r:ℝ)/17 ≤ 1/b*(b-a) := by rw [one_div,inv_mul_eq_div,le_div_iff₀ hb]; linarith
      have h₂ : 1/a ≤ 1/(450*r) := one_div_le_one_div_of_le (by positivity) hpos
      linarith [one_div_pos.mpr hb]
    have h1 : log (426/(25*1)) ≤ 2837/1000 := by
      have h := Real.log_le_log (by norm_num : (0:ℝ) < (426/(25*1))^11)
        (by norm_num : ((426:ℝ)/(25*1))^11 ≤ 2^45)
      rw [Real.log_pow,Real.log_pow] at h
      push_cast at h
      linarith [Real.log_two_lt_d9]
    have b1 := bound 1 (by decide) (by decide) (2837/1000) (by simpa only [Nat.cast_ofNat,Nat.cast_one] using h1)
    have h11 : log (426/(25*11)) ≤ 438/1000 := by
      have h := Real.log_le_log (by norm_num : (0:ℝ) < (426/(25*11))^19)
        (by norm_num : ((426:ℝ)/(25*11))^19 ≤ 2^12)
      rw [Real.log_pow,Real.log_pow] at h
      push_cast at h
      linarith [Real.log_two_lt_d9]
    have b11 := bound 11 (by decide) (by decide) (438/1000) (by simpa only [Nat.cast_ofNat,Nat.cast_one] using h11)
    have h15 : log (426/(25*15)) ≤ 128/1000 := by
      have h := Real.log_le_log (by norm_num : (0:ℝ) < (426/(25*15))^38)
        (by norm_num : ((426:ℝ)/(25*15))^38 ≤ 2^7)
      rw [Real.log_pow,Real.log_pow] at h
      push_cast at h
      linarith [Real.log_two_lt_d9]
    have b15 := bound 15 (by decide) (by decide) (128/1000) (by simpa only [Nat.cast_ofNat,Nat.cast_one] using h15)

    rw [one_mul] at b1
    refine ⟨b1.trans ?_,b11.trans ?_,b15.trans ?_⟩ <;> norm_num

  have band_price {n j k N : ℕ} (hj : 650 ≤ j) (hl : 17*j ≤ k)
      (hu : 25*k ≤ 426*j) (hn : k+17*j ≤ N+1) :
      (∑ a ∈ positiveSieve n j N, weight n (2^j) (2^k) a) ≤
        787/100 * expected n j N := by
    let A := positiveSieve n j N
    let Q := expected n j N
    let Z := 2^(11*j)
    let W := 2^(15*j)
    let P := medium j k
    let B (p : ℕ) : ℝ :=
      101/100 + (if Z < p then 28/100 else 0) + (if W < p then 203/100 else 0)
    have hQ : 0 < Q := expected_pos n j N
    have hz : 6 ≤ (2:ℕ)^j :=
      (by decide : 6 ≤ 2^9).trans (Nat.pow_le_pow_right (by decide) (by omega : 9 ≤ j))
    have hB (p : ℕ) : 0 ≤ B p := by unfold B; split_ifs <;> norm_num
    have ht (p : ℕ) (hp : p ∈ P) (b : ℕ) (hb : b < p) :
        ((A.filter (fun x => x%p=b)).card:ℝ) ≤ B p * Q / p := by
      have hs : (A.filter fun x => x%p=b) ⊆
          ((survivors n j N).filter fun x => x%p=b) := filter_subset_filter _ (erase_subset _ _)
      apply (Nat.cast_le.mpr (card_le_card hs)).trans
      have bound (i d : ℕ) (e : ℝ) (hd : 0 < d) (hroom : i+d*j ≤ N+1)
          (he : ((442:ℝ)/(25*d))^18 ≤ e) (hpe : p ≤ 2^i) (hval : 1+e ≤ B p) :
          (((survivors n j N).filter (fun x => x%p=b)).card:ℝ) ≤ B p * Q / p := by
        have hdj := Nat.mul_le_mul_right j hd
        have hi : i ≤ N := by omega
        have hmem : p ∈ medium j i :=
          mem_filter.mpr ⟨mem_Ioc.mpr ⟨(medium_mem hp).2.1,hpe⟩,(medium_mem hp).1⟩
        have h₁ : budget j (N-i) ≤ e := by
          have hd' : (0:ℝ) < d := by exact_mod_cast hd
          have hh : (d:ℝ)*j ≤ ((N-i:ℕ):ℝ)+1 := by exact_mod_cast (show d*j ≤ N-i+1 by omega)
          have hpos := scale_pos j
          apply le_trans _ he
          apply pow_le_pow_left₀ (by positivity : 0 ≤ 17*scale j/(((N-i:ℕ):ℝ)+1))
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith only [hh,mul_le_mul_of_nonneg_left (scale_late hj) hd'.le]
        exact (short_residue (by omega) hi h₁ hmem hb).trans
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hval hQ.le) (by positivity))
      by_cases hw : W < p
      · apply bound k 17 (203/100) (by decide) hn (by norm_num) (medium_mem hp).2.2
        unfold B; rw [if_pos hw]; split <;> norm_num
      by_cases hz' : Z < p
      · apply bound (15*j) 19 (28/100) (by decide) (by omega) (by norm_num) (le_of_not_gt hw)
        unfold B; rw [if_neg hw,if_pos hz']; norm_num
      apply bound (11*j) 23 (1/100) (by decide) (by omega) (by norm_num) (le_of_not_gt hz')
      unfold B; rw [if_neg hw,if_neg hz']; norm_num
    let f (p : ℕ) : ℝ := cost (2^k) p / p
    have ht' (p : ℕ) (hp : p ∈ P) :
        ∑ a ∈ A, visits n p a * cost (2^k) p ≤ 4*Q*(B p*f p) := by
      obtain ⟨hpr,hmin,hmax⟩ := medium_mem hp
      have hb := hB p
      rw [←sum_mul]
      apply (mul_le_mul_of_nonneg_right
        (sum_visits hpr (by omega) A _ (by positivity) (ht p hp)) (cost_nonneg hpr hmax)).trans
      unfold f; exact le_of_eq (by ring)
    have hfilter (i : ℕ) (hi : j ≤ i) : (P.filter fun p => 2^i < p) = medium i k := by
      have h := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hi
      ext p
      simp only [P,medium,mem_filter,mem_Ioc]
      exact ⟨fun ⟨⟨⟨_,u⟩,pr⟩,v⟩ => ⟨⟨v,u⟩,pr⟩,
        fun ⟨⟨v,u⟩,pr⟩ => ⟨⟨⟨lt_of_le_of_lt h v,u⟩,pr⟩,v⟩⟩
    have hsum : ∑ p ∈ P, B p*f p ≤ 787/400 := by
      obtain ⟨h₁,h₂,h₃⟩ := late_primes hj hl hu
      change (∑ p ∈ P, f p) ≤ 19/10 at h₁
      change (∑ p ∈ medium (11*j) k, f p) ≤ 86/1000 at h₂
      change (∑ p ∈ medium (15*j) k, f p) ≤ 11/1000 at h₃
      unfold B Z W
      simp only [add_mul,ite_mul,zero_mul,sum_add_distrib,←sum_filter,←mul_sum]
      rw [hfilter (11*j) (by omega),hfilter (15*j) (by omega)]
      linarith
    unfold weight
    rw [sum_comm]
    apply (sum_le_sum ht').trans
    rw [←mul_sum]
    apply (mul_le_mul_of_nonneg_left hsum (by positivity : (0:ℝ) ≤ 4*Q)).trans
    unfold Q; exact le_of_eq (by ring)

  have late_exceptions {n j k N t : ℕ} (hj : 650 ≤ j) (hl : 3*j ≤ k)
      (hn : k+23*j ≤ N+1) (hspace : 4*2^N ≤ n)
      (ht : k ≤ t) (hroom : t+j+32 ≤ N) :
      ((exceptional n (2^j) (2^t) (positiveSieve n j N)).card:ℝ) ≤
        1/1000 * expected n j N := by
    let A := positiveSieve n j N
    let P := medium j t
    let Q := expected n j N
    let i := k/2
    let T := P.filter fun p => 2^i < p
    let F (p : ℕ) := 101/100*Q*(1/(p:ℝ)^2) +
      if 2^i < p then (2:ℝ)^N*(1/(p:ℝ)^2)+1 else 0
    have hpos : 0 < Q := expected_pos _ _ _
    have hz : 6 ≤ (2:ℕ)^j :=
      (by decide : 6 ≤ 2^9).trans (Nat.pow_le_pow_right (by decide) (by omega : 9 ≤ j))
    have hA (a : ℕ) (h : a ∈ A) : 0 < a ∧ 3*a < n :=
      ⟨(member_bounds hspace h).1,(member_bounds hspace h).2.1⟩
    have hF (p : ℕ) (_ : p ∈ P) : 0 ≤ F p := by unfold F; split <;> positivity
    have hC (p : ℕ) (hp : p ∈ P) (b : ℕ) (hb : b < p^2) :
        ((A.filter fun x => x%(p^2)=b).card:ℝ) ≤ F p := by
      unfold F
      split
      · apply le_trans (large_square_residue (n:=n) (j:=j) (N:=N) (b:=b) (medium_mem hp).1)
        rw [←mul_div_assoc,mul_one,←mul_div_assoc,mul_one]
        exact le_add_of_nonneg_left (by positivity)
      · next h =>
        have hs : p^2 ≤ 2^k := by
          apply (Nat.pow_le_pow_left (le_of_not_gt h) 2).trans
          rw [←pow_mul]; exact Nat.pow_le_pow_right (by decide) (by dsimp [i]; omega)
        rw [add_zero,←mul_div_assoc,mul_one]
        have hp' : p ∈ medium j k := mem_filter.mpr ⟨mem_Ioc.mpr
          ⟨(medium_mem hp).2.1,(Nat.le_self_pow (by decide : 2 ≠ 0) p).trans hs⟩,(medium_mem hp).1⟩
        exact square_residue_count (by omega) (Or.inr ⟨hj,hn⟩) hp' hs hb
    apply (exception_count hz A hA F hF hC).trans
    change 4*(∑ p ∈ P, F p) ≤ 1/1000*Q
    unfold F
    rw [sum_add_distrib,←sum_filter,sum_add_distrib,←mul_sum,←mul_sum,sum_const,nsmul_eq_mul,mul_one]
    have hcard : (T.card:ℝ) ≤ 2^t := by
      have h := card_le_card (show T ⊆ Ioc 0 (2^t) from fun p hp =>
        mem_Ioc.mpr ⟨(medium_mem (mem_filter.mp hp).1).1.pos,(medium_mem (mem_filter.mp hp).1).2.2⟩)
      rw [Nat.card_Ioc,Nat.sub_zero] at h
      exact_mod_cast h
    have h₁ : (∑ p ∈ P, (1:ℝ)/p^2) ≤ 1/65536 := by
      apply (upper_square_sum (show j ≤ t by omega) (show P ⊆ Ioc _ _ from filter_subset _ _)).trans
      exact one_div_le_one_div_of_le (by norm_num)
        (by exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 16 ≤ j)))
    have h₂ : (∑ p ∈ T, (1:ℝ)/p^2) ≤ 1/2^i :=
      upper_square_sum (by dsimp [i]; omega : i ≤ t) (fun p hp =>
        mem_Ioc.mpr ⟨(mem_filter.mp hp).2,(medium_mem (mem_filter.mp hp).1).2.2⟩)
    have h₃ : (2:ℝ)^N*(1/2^i) = 2^(N-i) := by
      rw [←mul_div_assoc,mul_one,div_eq_iff (by positivity),←pow_add,Nat.sub_add_cancel (by dsimp [i]; omega)]
    have h₄ : 4294967296*2^(N-i) ≤ Q := late_density hj (by dsimp [i]; omega)
    have h₅ : 4294967296*2^t ≤ Q := late_density hj (by omega)
    have h₆ := mul_le_mul_of_nonneg_left h₁ hpos.le
    have h₇ := mul_le_mul_of_nonneg_left h₂ (by positivity : (0:ℝ) ≤ 2^N)
    rw [h₃] at h₇
    change 4*(101/100*Q*(∑ p ∈ P, (1:ℝ)/p^2) +
      (2^N*(∑ p ∈ T, (1:ℝ)/p^2)+(T.card:ℝ))) ≤ 1/1000*Q
    linarith
  exact ⟨@band_price,@late_exceptions⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
/-- Bound repeated factors using the small-prime sieve, the exceptional divisors of n⁴−4 and the ellipse estimate. -/
private theorem aux_remove_squares :
    let sift (B : ℕ → Finset ℕ) (A P : Finset ℕ) : Finset ℕ :=
      A.filter fun x => ∀ p ∈ P, x % p ∉ B p
    let rate (B : ℕ → Finset ℕ) (p : ℕ) : ℝ := (B p).card / (p : ℝ)
    let density (B : ℕ → Finset ℕ) (P : Finset ℕ) : ℝ :=
      ∏ p ∈ P, (1 - rate B p)
    let primesTo (j : ℕ) : Finset ℕ := (Ioc 4 (2^j)).filter Nat.Prime
    let forbidden (n p : ℕ) : Finset ℕ :=
      (range p).filter fun a =>
        let x : ZMod p := a
        6*x*((n : ZMod p)-3*x)=1 ∨ 6*x*((n : ZMod p)-3*x) = -1
    let center (n a : ℕ) := 6*a*(n-3*a)
    let pairValue (n a : ℕ) := (center n a)^2 - 1
    let survivors (n j N : ℕ) : Finset ℕ :=
      sift (forbidden n) (range (2^N)) (primesTo j)
    let expected (n j N : ℕ) : ℝ := 2^N * density (forbidden n) (primesTo j)
    let positiveSieve (n j N : ℕ) := (survivors n j N).erase 0
    (∀ {n j k t N : ℕ} (_hj : 650 ≤ j) (_hl : 17*j ≤ k) (_hu : k < 18*j)
        (_hs : 6*2^N ≤ n) (_hr : k+17*j ≤ N+1) (_ht : t = 2*k-2*j) (_hm : t+j+32 ≤ N)
        (_hn : n < 2^(2*k)),
        ∃ E : Finset ℕ, (E.card:ℝ) ≤ 3/1000 * expected n j N ∧
          ∀ a ∈ positiveSieve n j N, a ∉ E → Squarefree (pairValue n a)) := by
  intro sift rate density primesTo forbidden center pairValue survivors expected positiveSieve
  let medium (j k : ℕ) : Finset ℕ := (Ioc (2^j) (2^k)).filter Nat.Prime
  let critical (n p a : ℕ) : Prop := (6:ZMod p)*a = n
  let _criticalDecidable (n p a : ℕ) : Decidable (critical n p a) :=
    inferInstanceAs (Decidable ((6:ZMod p)*a = n))
  let highPower (n p a : ℕ) : Prop := p^2 ∣ pairValue n a ∧ (critical n p a → p^3 ∣ pairValue n a)
  let _highPowerDecidable (n p a : ℕ) : Decidable (highPower n p a) := by
    unfold highPower; infer_instance
  let exceptional (n z U : ℕ) (A : Finset ℕ) :=
    ((Ioc z U).filter Nat.Prime).biUnion (fun p => A.filter (highPower n p))
  let singular (n j t : ℕ) := (medium j t).filter fun p => p ∣ n^4-4
  let criticalHits (n j N t : ℕ) : Finset ℕ :=
    (singular n j t).biUnion (fun p =>
      (positiveSieve n j N).filter (fun a => a%p ∈ forbidden n p))
  have forbidden_ok : ∀ (n p : ℕ) (_hp : p.Prime) (_h5 : 5 ≤ p),
        (forbidden n p).card ≤ 4 ∧ ∀ b ∈ forbidden n p, b < p := @root_safety.1
  have root_mod : ∀ {n a p : ℕ} (_ha : 0 < a) (_hb : 3*a < n)
        (_hd : p ∣ pairValue n a),
        (center n a : ZMod p)^2 = 1 := @pair_facts.2.2.1
  have center_mod : ∀ {n a : ℕ} (_hb : 3*a < n) (p : ℕ),
        (center n a : ZMod p) = 6*a*((n:ZMod p)-3*a) := @pair_facts.2.2.2.1
  have bad_residue : ∀ {n a p : ℕ} (_ha : 0 < a) (_hb : 3*a < n)
        (_hp : p.Prime) (_hd : p ∣ pairValue n a),
        a%p ∈ forbidden n p := @pair_facts.2.2.2.2.1
  have medium_mem : ∀ {j k p : ℕ} (_h : p ∈ medium j k),
        p.Prime ∧ 2^j < p ∧ p ≤ 2^k := @sieve_residues.1
  have expected_pos : ∀ (n j N : ℕ),
        0 < expected n j N := @sieve_residues.2.1
  have member_bounds : ∀ {n j N a : ℕ} (_hn : 4*2^N ≤ n)
        (_ha : a ∈ positiveSieve n j N),
        0 < a ∧ 3*a < n ∧ a < 2^N := @sieve_residues.2.2.2.1
  have residue_count : ∀ {n j k N p b : ℕ} (_hj : 9 ≤ j)
        (_hn : k + 33*j ≤ N+1 ∨ (650 ≤ j ∧ k + 23*j ≤ N+1)) (_hp : p ∈ medium j k) (_hb : b < p),
        (((survivors n j N).filter (fun x => x%p=b)).card : ℝ) ≤
          101/100 * expected n j N / p := @sieve_residues.2.2.2.2.1
  have rough_pair : ∀ {n a N j : ℕ} (_hspace : 4*2^N ≤ n) (_ha : a ∈ positiveSieve n j N),
        ∀ p, p.Prime → p ≤ 2^j → ¬ p ∣ pairValue n a := @sieve_residues.2.2.2.2.2.2.1
  have late_density : ∀ {n j N m : ℕ} (_hj : 650 ≤ j) (_hm : m+j+32 ≤ N),
        4294967296*2^m ≤ expected n j N := @sieve_residues.2.2.2.2.2.2.2.2.2.1
  have large_prime_residue : ∀ {n j N p b : ℕ} (_hp : p.Prime),
        (((positiveSieve n j N).filter (fun x => x%p=b)).card : ℝ) ≤
          2^N / (p:ℝ)+1 := @progression_estimates.2.2.2
  have ellipse_size : ∀ {n j k t : ℕ} (_hj : 650 ≤ j) (_hl : 17*j ≤ k) (_hu : k < 18*j)
        (_ht : t = 2*k-2*j) (_hn : n < 2^(2*k))
        (S : Finset ℕ) (_hS : ∀ a ∈ S, 0 < a ∧ 6*a ≤ n ∧
          ∃ p : ℕ, p.Prime ∧ 2^t < p ∧ p^2 ∣ pairValue n a),
        S.card ≤ 2^t := @aux_large_squares
  have late_exceptions : ∀ {n j k N t : ℕ} (_hj : 650 ≤ j) (_hl : 3*j ≤ k)
        (_hn : k+23*j ≤ N+1) (_hspace : 4*2^N ≤ n)
        (_ht : k ≤ t) (_hroom : t+j+32 ≤ N),
        ((exceptional n (2^j) (2^t) (positiveSieve n j N)).card:ℝ) ≤
          1/1000 * expected n j N := @late_estimates.2

  have critical_divisor {n a p : ℕ} (ha : 0 < a) (han : 3*a < n)
      (hd : p ∣ pairValue n a) (hc : critical n p a) : p ∣ n^4-4 := by
    have hr := root_mod ha han hd
    have hn : (n:ZMod p)^2 = 2*(center n a : ZMod p) := by
      rw [center_mod han p]
      unfold critical at hc
      linear_combination (6*(a:ZMod p) - n) * hc
    have hz' : (n:ZMod p)^4 = 4 := by
      rw [show 4 = 2*2 by decide,pow_mul,hn,mul_pow,hr]; norm_num
    apply (ZMod.natCast_eq_zero_iff ..).mp
    have h4 : 4 ≤ n^4 := le_trans (show 4 ≤ n by omega) (Nat.le_self_pow (by decide) _)
    rw [Nat.cast_sub h4,Nat.cast_pow,hz']; norm_num

  have singular_bound {n j k t : ℕ} (hj : 0 < j) (hu : k ≤ 46*j)
      (hn : 4 ≤ n) (hn' : n < 2^(2*k)) : (singular n j t).card ≤ 368 := by
    let P := singular n j t
    have hd : (∏ p ∈ P, p) ∣ n^4-4 := Finset.prod_primes_dvd _
      (fun p hp => (medium_mem (mem_filter.mp hp).1).1.prime) (fun p hp => (mem_filter.mp hp).2)
    have hpos : 0 < n^4-4 := by
      have h := Nat.pow_le_pow_left hn 4
      omega
    have hpow : (2:ℕ)^(j*P.card) ≤ 2^(2*k*4) := by
      rw [pow_mul, pow_mul]
      apply (pow_card_le_prod P (fun x => x) (2^j) (fun p hp =>
        (medium_mem (mem_filter.mp hp).1).2.1.le)).trans
      exact (Nat.le_of_dvd hpos hd).trans ((Nat.sub_le _ _).trans (Nat.pow_le_pow_left hn'.le 4))
    have h := (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp hpow
    exact Nat.le_of_mul_le_mul_left (show j*P.card ≤ j*368 by omega) hj

  have critical_bound {n j k N t : ℕ} (hj : 650 ≤ j) (hl : 17*j ≤ k)
      (hu : k ≤ 46*j) (hn : k+17*j ≤ N+1) (hn4 : 4 ≤ n) (hn' : n < 2^(2*k)) :
      ((criticalHits n j N t).card:ℝ) ≤ 1/1000 * expected n j N := by
    let A := positiveSieve n j N
    let Q := expected n j N
    let C : ℝ := 101/100*Q/16777216 + 2^(N-11*j)+1
    have hpos : 0 < Q := expected_pos _ _ _
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hband : 16777216 ≤ (2:ℕ)^j :=
      Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 24 ≤ j)
    have hres (p : ℕ) (hp : p ∈ medium j t) (b : ℕ) (hb : b < p) :
        ((A.filter fun a => a%p=b).card:ℝ) ≤ C := by
      obtain ⟨hpr,hmin,_⟩ := medium_mem hp
      have hpr' : (0:ℝ) < p := by exact_mod_cast hpr.pos
      rcases le_or_gt p (2^(11*j)) with h|h
      · have hp' : p ∈ medium j (11*j) := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hmin,h⟩,hpr⟩
        have hh : A.filter (fun a => a%p=b) ⊆ (survivors n j N).filter (fun a => a%p=b) :=
          filter_subset_filter _ (erase_subset _ _)
        apply (Nat.cast_le.mpr (card_le_card hh)).trans
        apply (residue_count (n:=n) (by omega) (Or.inr ⟨hj,by omega⟩) hp' hb).trans
        have hle : (16777216:ℝ) ≤ p := by exact_mod_cast (hband.trans hmin.le)
        apply (div_le_div_of_nonneg_left (by positivity : 0 ≤ 101/100*Q) (by norm_num) hle).trans
        unfold C; linarith [show (0:ℝ) < 2^(N-11*j) by positivity]
      · apply (large_prime_residue (n:=n) (j:=j) (N:=N) (b:=b) hpr).trans
        have hle : (2:ℝ)^(11*j) ≤ p := by exact_mod_cast h.le
        have hv : (2:ℝ)^N/p ≤ (2:ℝ)^(N-11*j) := by
          apply (div_le_div_of_nonneg_left (by positivity : (0:ℝ) ≤ 2^N) (by positivity) hle).trans
          rw [div_le_iff₀ (by positivity),←pow_add,Nat.sub_add_cancel (by omega)]
        unfold C; linarith
    have hcount (p : ℕ) (hp : p ∈ singular n j t) :
        ((A.filter fun a => a%p ∈ forbidden n p).card:ℝ) ≤ 4*C := by
      have hp' := (mem_filter.mp hp).1
      obtain ⟨hpr,hmin,_⟩ := medium_mem hp'
      obtain ⟨hcard,hmem⟩ := forbidden_ok n p hpr (by omega)
      exact (class_count A (forbidden n p) p C hmem (hres p hp')).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hC)
    have hv := (Nat.cast_le (α:=ℝ)).mpr (card_biUnion_le (s:=singular n j t)
      (t:=fun p => A.filter fun a => a%p ∈ forbidden n p))
    rw [Nat.cast_sum] at hv
    apply (hv.trans (sum_le_sum hcount)).trans
    rw [sum_const,nsmul_eq_mul]
    have hs : ((singular n j t).card:ℝ) ≤ 368 := by
      exact_mod_cast singular_bound (t:=t) (by omega) hu hn4 hn'
    apply (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 4*C)).trans
    have hq : 4294967296*2^(N-11*j) ≤ Q := late_density hj (by omega)
    have hq' : (1:ℝ) ≤ 2^(N-11*j) := one_le_pow₀ (by norm_num)
    unfold C Q at *
    linarith

  have remove_squares {n j k t N : ℕ} (hj : 650 ≤ j) (hl : 17*j ≤ k) (hu : k < 18*j)
      (hs : 6*2^N ≤ n) (hr : k+17*j ≤ N+1) (ht : t = 2*k-2*j) (hm : t+j+32 ≤ N)
      (hn : n < 2^(2*k)) :
      ∃ E : Finset ℕ, (E.card:ℝ) ≤ 3/1000 * expected n j N ∧
        ∀ a ∈ positiveSieve n j N, a ∉ E → Squarefree (pairValue n a) := by
    classical
    let A := positiveSieve n j N
    let B := exceptional n (2^j) (2^t) A
    let C := criticalHits n j N t
    let D := A.filter fun a => ∃ p : ℕ, p.Prime ∧ 2^t < p ∧ p^2 ∣ pairValue n a
    let Q := expected n j N
    have hs' : 4*2^N ≤ n := by omega
    have hB : (B.card:ℝ) ≤ 1/1000 * Q :=
      late_exceptions (k:=11*j) hj (by omega) (by omega) hs' (by omega) hm
    have hn4 : 4 ≤ n := by have h : 1 ≤ (2:ℕ)^N := one_le_pow₀ (by decide); omega
    have hC : (C.card:ℝ) ≤ 1/1000 * Q :=
      critical_bound hj hl (by omega) hr hn4 hn
    have hD : (D.card:ℝ) ≤ 1/1000 * Q := by
      have hcount : D.card ≤ 2^t := by
        apply ellipse_size hj hl hu ht hn
        intro a ha
        obtain ⟨ha',hdiv⟩ := mem_filter.mp ha
        obtain ⟨h0,_,hmax⟩ := member_bounds hs' ha'
        exact ⟨h0,by omega,hdiv⟩
      have hsize : 4294967296*2^t ≤ Q := late_density hj hm
      have hle : (D.card:ℝ) ≤ 2^t := by exact_mod_cast hcount
      linarith [show (0:ℝ) < 2^t by positivity]
    refine ⟨B ∪ C ∪ D,?_,?_⟩
    · have h₁ := card_union_le B C
      have h₂ := card_union_le (B ∪ C) D
      have h : ((B ∪ C ∪ D).card:ℝ) ≤ (B.card:ℝ)+C.card+D.card := by
        exact_mod_cast (show (B ∪ C ∪ D).card ≤ B.card+C.card+D.card by omega)
      unfold Q at *
      linarith
    intro a ha he
    have hsafe := rough_pair hs' ha
    obtain ⟨ha0,hlt,_⟩ := member_bounds hs' ha
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hd
    rw [←pow_two] at hd
    have hdiv := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hd
    have hmin : 2^j < p := lt_of_not_ge (fun h => hsafe p hp h hdiv)
    apply he
    by_cases hpt : 2^t < p
    · exact mem_union_right _ (mem_filter.mpr ⟨ha,p,hp,hpt,hd⟩)
    have hpM : p ∈ medium j t := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hmin,le_of_not_gt hpt⟩,hp⟩
    apply mem_union_left
    by_cases hc : critical n p a
    · have hsg := critical_divisor ha0 hlt hdiv hc
      exact mem_union_right _ (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hpM,hsg⟩,
        mem_filter.mpr ⟨ha,bad_residue ha0 hlt hp hdiv⟩⟩)
    · exact mem_union_left _ (mem_biUnion.mpr ⟨p,hpM,
        mem_filter.mpr ⟨ha,hd,fun h => False.elim (hc h)⟩⟩)
  exact @remove_squares

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
theorem fifteen (n : ℕ) (hn : 22106 ≤ Nat.log 2 n) :
    ∃ X : Finset ℕ, 100*n < X.card * (Nat.log 2 n)^4 ∧ n^251 < X.card^252 ∧
      ∀ x ∈ X, 0 < x ∧ 2*x ≤ n ∧ 3 ∣ x ∧
        Nat.IsAtMostAlmostPrime 15 ((2*x*(n-x)-1)*(2*x*(n-x)+1)) ∧
        Squarefree ((2*x*(n-x)-1)*(2*x*(n-x)+1)) ∧
        ∀ p, p.Prime → p ∣ (2*x*(n-x)-1)*(2*x*(n-x)+1) → n < Nat.pow p 35 := by
  let sift (B : ℕ → Finset ℕ) (A P : Finset ℕ) : Finset ℕ :=
    A.filter fun x => ∀ p ∈ P, x % p ∉ B p
  let rate (B : ℕ → Finset ℕ) (p : ℕ) : ℝ := (B p).card / (p : ℝ)
  let density (B : ℕ → Finset ℕ) (P : Finset ℕ) : ℝ :=
    ∏ p ∈ P, (1 - rate B p)
  let primesTo (j : ℕ) : Finset ℕ := (Ioc 4 (2^j)).filter Nat.Prime
  let forbidden (n p : ℕ) : Finset ℕ :=
    (range p).filter fun a =>
      let x : ZMod p := a
      6*x*((n : ZMod p)-3*x)=1 ∨ 6*x*((n : ZMod p)-3*x) = -1
  let cost (U p : ℕ) : ℝ := 1 - (1 / log U) * log p
  let center (n a : ℕ) := 6*a*(n-3*a)
  let pairValue (n a : ℕ) := (center n a)^2 - 1
  let survivors (n j N : ℕ) : Finset ℕ :=
    sift (forbidden n) (range (2^N)) (primesTo j)
  let expected (n j N : ℕ) : ℝ := 2^N * density (forbidden n) (primesTo j)
  let positiveSieve (n j N : ℕ) := (survivors n j N).erase 0
  let critical (n p a : ℕ) : Prop := (6:ZMod p)*a = n
  let _criticalDecidable (n p a : ℕ) : Decidable (critical n p a) :=
    inferInstanceAs (Decidable ((6:ZMod p)*a = n))
  let heavy (n p : ℕ) := (forbidden n p).filter (critical n p)
  let visits (n p a : ℕ) : ℝ :=
    (if a%p ∈ forbidden n p then 1 else 0) + (if a%p ∈ heavy n p then 1 else 0)
  let weight (n z U a : ℕ) : ℝ :=
    ∑ p ∈ (Ioc z U).filter Nat.Prime, visits n p a * cost U p
  have pair_eq : ∀ {n a : ℕ} (_ha : 0 < a) (_hb : 3*a < n),
        pairValue n a = (center n a-1)*(center n a+1) := @pair_facts.2.1
  have expected_pos : ∀ (n j N : ℕ),
        0 < expected n j N := @sieve_residues.2.1
  have many_survivors : ∀ (n j N : ℕ) (_hj : 9 ≤ j) (_hn : 33*j ≤ N+1 ∨ (650 ≤ j ∧ 23*j ≤ N+1)),
        99/100 * expected n j N ≤ (survivors n j N).card := @sieve_residues.2.2.1
  have member_bounds : ∀ {n j N a : ℕ} (_hn : 4*2^N ≤ n)
        (_ha : a ∈ positiveSieve n j N),
        0 < a ∧ 3*a < n ∧ a < 2^N := @sieve_residues.2.2.2.1
  have rough_pair : ∀ {n a N j : ℕ} (_hspace : 4*2^N ≤ n) (_ha : a ∈ positiveSieve n j N),
        ∀ p, p.Prime → p ≤ 2^j → ¬ p ∣ pairValue n a := @sieve_residues.2.2.2.2.2.2.1
  have late_density : ∀ {n j N m : ℕ} (_hj : 650 ≤ j) (_hm : m+j+32 ≤ N),
        4294967296*2^m ≤ expected n j N := @sieve_residues.2.2.2.2.2.2.2.2.2.1
  have lower_count : ∀ {n j N M : ℕ} (_hj : 650 ≤ j) (_hl : 34*j ≤ Nat.log 2 n)
        (_hn : n < 2^(N+5)) (_hN : 34*j ≤ N) (_hM : expected n j N / 400 < M),
        100*n < M * (Nat.log 2 n)^4 ∧ n^251 < M^252 := @sieve_residues.2.2.2.2.2.2.2.2.2.2
  have enough_squarefree : ∀ {n z k K M : ℕ} (A E : Finset ℕ) {D R : ℝ}
        (_hk : 0 < k) (_hd : 4*((Nat.log 2 n:ℝ)+1) ≤ D*k) (_hr : 0 < R) (_hK : D+R ≤ K+1)
        (_ha : ∀ a ∈ A, 0 < a ∧ 3*a < n ∧ ∀ p, p.Prime → p ≤ z → ¬ p ∣ pairValue n a)
        (_he : ∀ a ∈ A, a ∉ E → Squarefree (pairValue n a))
        (_hcut : n < Nat.pow z 35)
        (_hcost : (∑ a ∈ A, weight n z (2^k) a) + R*((E.card:ℝ)+M)
          ≤ R*(A.card:ℝ)),
        ∃ S : Finset ℕ, M ≤ S.card ∧ ∀ a ∈ S, a ∈ A ∧ 0 < a ∧ 3*a < n ∧
          Nat.IsAtMostAlmostPrime K (pairValue n a) ∧ Squarefree (pairValue n a) ∧
          ∀ p, p.Prime → p ∣ pairValue n a → n < Nat.pow p 35 := @sifted_splits.2
  have band_price : ∀ {n j k N : ℕ} (_hj : 650 ≤ j) (_hl : 17*j ≤ k)
        (_hu : 25*k ≤ 426*j) (_hn : k+17*j ≤ N+1),
        (∑ a ∈ positiveSieve n j N, weight n (2^j) (2^k) a) ≤
          787/100 * expected n j N := @late_estimates.1
  have remove_squares : ∀ {n j k t N : ℕ} (_hj : 650 ≤ j) (_hl : 17*j ≤ k) (_hu : k < 18*j)
        (_hs : 6*2^N ≤ n) (_hr : k+17*j ≤ N+1) (_ht : t = 2*k-2*j) (_hm : t+j+32 ≤ N)
        (_hn : n < 2^(2*k)),
        ∃ E : Finset ℕ, (E.card:ℝ) ≤ 3/1000 * expected n j N ∧
          ∀ a ∈ positiveSieve n j N, a ∉ E → Squarefree (pairValue n a) := @aux_remove_squares
  let L := Nat.log 2 n
  let k := L/2+1
  let j := (k-4)/17
  let N := 2*k-5
  let t := 2*k-2*j
  change 22106 ≤ L at hn
  have hk : 11054 ≤ k := by dsimp [k]; omega
  have hj : 650 ≤ j := by dsimp [j]; omega
  have hl : 17*j+4 ≤ k := by dsimp [j]; omega
  have hu : 25*k ≤ 426*j := by dsimp [j]; omega
  have hsize : k + 17*j ≤ N+1 := by dsimp [N]; omega
  have ht : t+j+32 ≤ N := by dsimp [N,t]; omega
  have hn0 : n ≠ 0 := by rintro rfl; simp [L] at hn
  have hn' : n < 2^(2*k) :=
    Nat.lt_pow_of_log_lt (by decide) (show L < 2*k by dsimp [k]; omega)
  have hspace : 6*2^N ≤ n := by
    apply (Nat.mul_le_mul_right (2^N) (by decide : 6 ≤ 2^3)).trans
    rw [←pow_add]
    exact (Nat.le_log_iff_pow_le (by decide) hn0).mp (show 3+N ≤ L by dsimp [N,k]; omega)
  have hcut : n < ((2:ℕ)^j)^35 := by
    rw [←pow_mul]
    exact hn'.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hd : 4*((Nat.log 2 n:ℝ)+1) ≤ 8*k := by
    exact_mod_cast (show 4*(L+1) ≤ 8*k by dsimp [k]; omega)
  let A := positiveSieve n j N
  let Q := expected n j N
  let M := ⌊Q/400⌋₊+1
  have hQ : 0 < Q := expected_pos _ _ _
  have hM : Q/400 < M := by dsimp [M]; push_cast; exact Nat.lt_floor_add_one _
  have hM' : (M:ℝ) ≤ Q/400+1 := by
    dsimp [M]
    push_cast
    linarith [Nat.floor_le (by positivity : (0:ℝ) ≤ Q/400)]
  have hs' : 4*2^N ≤ n := by omega
  have hsafe (a : ℕ) (ha : a ∈ A) : 0 < a ∧ 3*a < n ∧
      ∀ p, p.Prime → p ≤ 2^j → ¬ p ∣ pairValue n a :=
    ⟨(member_bounds hs' ha).1,(member_bounds hs' ha).2.1,rough_pair hs' ha⟩
  obtain ⟨E,hE,hfree⟩ := remove_squares hj (by omega : 17*j ≤ k) (by omega)
    hspace hsize (rfl : t=2*k-2*j) ht hn'
  have hcount : 99/100 * Q ≤ (A.card:ℝ) + 1 := by
    apply (many_survivors n j N (by omega) (Or.inr ⟨hj,by omega⟩)).trans
    have hc : (survivors n j N).card ≤ A.card+1 := by
      unfold A positiveSieve
      by_cases h0 : 0 ∈ survivors n j N
      · rw [card_erase_of_mem h0]; omega
      · rw [erase_eq_of_notMem h0]; omega
    exact_mod_cast hc
  have hcost : (∑ a ∈ A, weight n (2^j) (2^k) a)+8*((E.card:ℝ)+M) ≤ 8*A.card := by
    have hw := band_price (n:=n) hj (by omega) hu hsize
    have hsup : 4294967296*(2:ℝ)^0 ≤ Q := late_density hj (by omega)
    rw [pow_zero,mul_one] at hsup
    unfold A Q at *
    linarith
  obtain ⟨S,hcard,hS⟩ := enough_squarefree (K:=15) A E (by omega) hd
    (by norm_num : (0:ℝ)<8) (by norm_num) hsafe hfree hcut hcost
  obtain ⟨h₁,h₂⟩ := lower_count hj (by change 34*j ≤ L; dsimp [k] at hl; omega)
    (show n < 2^(N+5) by rwa [show N+5=2*k by dsimp [N]; omega])
    (by dsimp [N]; omega) (hM.trans_le (Nat.cast_le.mpr hcard))
  have hinj : Function.Injective (fun a : ℕ => 3*a) := fun _ _ he => by dsimp at he; omega
  refine ⟨S.image (fun a => 3*a),?_,?_,?_⟩
  · rw [card_image_of_injective _ hinj]; exact h₁
  · rw [card_image_of_injective _ hinj]; exact h₂
  intro x hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨haA,h0,hlt,hf⟩ := hS a ha
  refine ⟨by omega,?_,dvd_mul_right 3 a,?_⟩
  · have hmax := (member_bounds hs' haA).2.2
    omega
  · have he : 2*(3*a)*(n-3*a) = center n a := by unfold center; ring
    rw [he,←pair_eq h0 hlt]; exact hf

open ArithmeticFunction (vonMangoldt)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 10000000 in
/-- A sufficient inequality for exact twins. The lower neighbor is never
a square. On the upper side squares are counted by the ellipse bound.
For higher powers the base is at most b². This leaves a lower bound for
the von Mangoldt correlation as an open analytic problem. -/
theorem of_correlation {n b : ℕ} (hn : 357 < n) (hb : n ≤ b^3)
    (hl : 16*(b:ℝ)^2*(log n)^2 <
      ∑ a ∈ Icc 1 (n/6), vonMangoldt (6*a*(n-3*a)+1)*vonMangoldt (6*a*(n-3*a)-1)) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x+y ∧
      (2*x*y+1).Prime ∧ (2*x*y-1).Prime := by
  classical
  let center (n a : ℕ) := 6*a*(n-3*a)
  obtain ⟨center_bounds,_,_,_,_,_,_⟩ := pair_facts
  change ∀ {n a : ℕ}, 0 < a → 3*a < n → 2 ≤ center n a ∧ center n a + 1 < n^2 at center_bounds
  let powers (n b m : ℕ) : ℝ :=
    ∑ p ∈ Icc 2 (b^2), ∑ k ∈ Icc 1 (Nat.log p (n^2)), if p^k=m then log p else 0

  have powers_nonneg (n b m : ℕ) : 0 ≤ powers n b m := by
    unfold powers
    apply sum_nonneg
    intro p _
    apply sum_nonneg
    intro k _
    split
    · exact Real.log_natCast_nonneg _
    · exact le_rfl

  have powers_cover {n b m : ℕ} (hn : 1 < n) (hb : n ≤ b^3) (hm : m < n^2)
      (hp : ¬m.Prime) (hsq : ¬IsSquare m) :
      vonMangoldt m ≤ powers n b m := by
    by_cases hh : vonMangoldt m = 0
    · rw [hh]; exact powers_nonneg _ _ _
    obtain ⟨p,k,hpr,hk,hpk⟩ := (isPrimePow_nat_iff m).mp
      (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hh)
    have hk3 : 3 ≤ k := by
      by_contra! h
      interval_cases k
      · rw [pow_one] at hpk; exact hp (hpk ▸ hpr)
      · exact hsq ⟨p,by rw [←hpk,pow_two]⟩
    have hpb : p ≤ b^2 := by
      have he : (b^3)^2 = (b^2)^3 := by rw [←pow_mul,←pow_mul]
      apply le_of_not_gt
      intro h
      have hm' := (Nat.pow_le_pow_right hpr.pos hk3).trans_lt (show p^k < n^2 by omega)
      have hle := hm'.trans_le (Nat.pow_le_pow_left hb 2)
      rw [he] at hle
      exact (Nat.not_le_of_gt hle) (Nat.pow_le_pow_left h.le 3)
    have hkl : k ≤ Nat.log p (n^2) :=
      (Nat.le_log_iff_pow_le hpr.one_lt (by positivity)).mpr (hpk.trans_le hm.le)
    rw [←hpk,ArithmeticFunction.vonMangoldt_apply_pow hk.ne',
      ArithmeticFunction.vonMangoldt_apply_prime hpr]
    unfold powers
    apply le_trans _ (single_le_sum (f:=fun q => ∑ e ∈ Icc 1 (Nat.log q (n^2)),
      if q^e=p^k then log q else 0) (s:=Icc 2 (b^2))
      (fun q _ => sum_nonneg fun e _ => by split <;> first | exact Real.log_natCast_nonneg _ | exact le_rfl)
      (mem_Icc.mpr ⟨hpr.two_le,hpb⟩))
    have he := single_le_sum (s:=Icc 1 (Nat.log p (n^2)))
      (f:=fun e => if p^e=p^k then log p else 0)
      (fun e _ => by split <;> first | exact Real.log_natCast_nonneg _ | exact le_rfl)
      (mem_Icc.mpr ⟨hk,hkl⟩)
    simpa using he

  have sum_powers {n : ℕ} (hn : 1 < n) (b : ℕ) (A : Finset ℕ) (f : ℕ → ℕ)
      (hi : Set.InjOn f (↑A : Set ℕ)) :
      ∑ a ∈ A, powers n b (f a) ≤ (b:ℝ)^2*(2*log n) := by
    unfold powers
    rw [sum_comm]
    have bound (p : ℕ) (hp : p ∈ Icc 2 (b^2)) :
        (∑ a ∈ A, ∑ k ∈ Icc 1 (Nat.log p (n^2)), if p^k=f a then log p else 0) ≤ 2*log n := by
      rw [sum_comm]
      refine le_trans (b := ∑ _k ∈ Icc 1 (Nat.log p (n^2)), log p) ?_ ?_
      · apply sum_le_sum
        intro k _
        have hc : (A.filter (fun a => p^k=f a)).card ≤ 1 := by
          apply card_le_one.mpr
          intro a ha b hb
          exact hi (mem_filter.mp ha).1 (mem_filter.mp hb).1
            ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
        rw [←sum_filter,sum_const,nsmul_eq_mul]
        exact mul_le_of_le_one_left (Real.log_natCast_nonneg _) (by exact_mod_cast hc)
      rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
      have h2 := (mem_Icc.mp hp).1
      have hpow := Nat.pow_log_le_self p (by positivity : n^2 ≠ 0)
      have hpp : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
      have hlog := Real.log_le_log (by positivity : (0:ℝ) < p^(Nat.log p (n^2)))
        (show (p:ℝ)^(Nat.log p (n^2)) ≤ (n:ℝ)^2 by exact_mod_cast hpow)
      rw [Real.log_pow,Real.log_pow] at hlog
      push_cast at hlog
      exact hlog
    apply (sum_le_sum bound).trans
    rw [sum_const,nsmul_eq_mul,Nat.card_Icc]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show b^2+1-2 ≤ b^2 by omega))
      (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _))

  have center_inc {n a b : ℕ} (h : a < b) (hb : 6*b ≤ n) : center n a < center n b := by
    have he : center n a + 6*(b-a)*(n-3*a-3*b) = center n b := by
      unfold center
      apply Int.ofNat_inj.mp
      push_cast [Nat.cast_sub (by omega : a ≤ b), Nat.cast_sub (by omega : 3*a ≤ n),
        Nat.cast_sub (by omega : 3*b ≤ n),Nat.cast_sub (by omega : 3*b ≤ n-3*a)]
      ring
    have hpos : 0 < 6*(b-a)*(n-3*a-3*b) := by
      exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
    omega

  have center_inj {n : ℕ} (A : Finset ℕ) (ha : ∀ x ∈ A, 0 < x ∧ 6*x ≤ n) :
      Set.InjOn (fun x => center n x+1) (↑A : Set ℕ) ∧
      Set.InjOn (fun x => center n x-1) (↑A : Set ℕ) := by
    constructor <;> intro x hx y hy he <;> dsimp at he
    · rcases lt_trichotomy x y with h|h|h
      · have := center_inc h (ha y hy).2; omega
      · exact h
      · have := center_inc h (ha x hx).2; omega
    · obtain ⟨hx₀,hx'⟩ := ha x hx
      obtain ⟨hy₀,hy'⟩ := ha y hy
      have hv := (center_bounds hx₀ (by omega : 3*x<n)).1
      have hw := (center_bounds hy₀ (by omega : 3*y<n)).1
      rcases lt_trichotomy x y with h|h|h
      · have := center_inc h hy'; omega
      · exact h
      · have := center_inc h hx'; omega

  have minus_not_square {n a : ℕ} (ha : 0 < a) (hb : 6*a ≤ n) : ¬IsSquare (center n a-1) := by
    rintro ⟨u,hu⟩
    have h := (center_bounds ha (by omega : 3*a<n)).1
    have hc : 3 ∣ center n a := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 6) _) _
    have hmod : (u*u)%3=2 := by omega
    rw [Nat.mul_mod] at hmod
    have hle := Nat.mod_lt u (by decide : 0 < 3)
    interval_cases u%3 <;> norm_num at hmod

  have square_vonMangoldt {m n : ℕ} (hm : m < n^2) (hne : m ≠ 0) (hsq : IsSquare m) :
      vonMangoldt m ≤ log n := by
    obtain ⟨u,hu⟩ := hsq
    have hpos : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; simp [hu] at hne)
    rw [hu,←pow_two] at hm ⊢
    rw [ArithmeticFunction.vonMangoldt_apply_pow (by decide : 2 ≠ 0)]
    have hle : u ≤ n := le_of_not_gt (fun h => (not_lt.mpr (Nat.pow_le_pow_left h.le 2)) hm)
    exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by positivity) (by exact_mod_cast hle))

  have plus_squares {n b : ℕ} (hb : 0 < b) (hn : n ≤ b^3) (S : Finset ℕ)
      (hS : ∀ a ∈ S, 0 < a ∧ 6*a ≤ n ∧ IsSquare (center n a+1)) :
      S.card ≤ 4*b^2 := by
    have hex : ∀ a ∈ S, ∃ p : ℕ, center n a+1 = p^2 := by
      intro a ha
      obtain ⟨p,hp⟩ := (hS a ha).2.2
      exact ⟨p,by rwa [pow_two]⟩
    choose! f hf using hex
    let F (a : ℕ) := (n-6*a,f a)
    have hinj : Set.InjOn F (↑S : Set ℕ) := by
      intro x hx y hy he
      have hv := (hS x hx).2.1
      have hw := (hS y hy).2.1
      have hm := congrArg Prod.fst he
      dsimp [F] at hm
      omega
    rw [←card_image_iff.mpr hinj]
    apply le_trans (points (M:=2) (Q:=n^2+2) (n:=n) (by decide) hb (S.image F) ?_)
    · have hd : 2*n / b ≤ 2*b^2 := by
        apply Nat.div_le_of_le_mul
        nlinarith only [hn]
      nlinarith
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨ha₀,hb',_⟩ := hS a ha
    have hv := (center_bounds ha₀ (by omega : 3*a<n)).2
    have he := hf a ha
    refine ⟨Nat.sub_le _ _,?_,?_⟩
    · change f a ≤ n
      exact le_of_not_gt (fun h => (not_lt.mpr (Nat.pow_le_pow_left h.le 2)) (he.symm.trans_lt hv))
    · change (n-6*a)^2+2*(f a)^2=n^2+2
      rw [←he]
      unfold center
      have h₁ : n-6*a+6*a=n := by omega
      have h₂ : n-3*a=n-6*a+3*a := by omega
      rw [h₂]
      calc
        _ = (n-6*a+6*a)^2+2 := by ring
        _ = _ := by rw [h₁]

  let correlation (n : ℕ) : ℝ :=
    ∑ a ∈ Icc 1 (n/6), vonMangoldt (center n a+1) * vonMangoldt (center n a-1)

  let twinSplits (n : ℕ) : Finset ℕ :=
    (Icc 1 (n/6)).filter fun a => (center n a+1).Prime ∧ (center n a-1).Prime

  have log_bound {n m : ℕ} (h : 0 < m) (hu : m < n^2) :
      vonMangoldt m ≤ 2*log n := by
    have hlog := Real.log_le_log (by exact_mod_cast h : (0:ℝ) < m)
      (show (m:ℝ) ≤ (n:ℝ)^2 by exact_mod_cast hu.le)
    rw [Real.log_pow] at hlog
    push_cast at hlog
    exact ArithmeticFunction.vonMangoldt_le_log.trans hlog

  have pointwise {n b a : ℕ} (hn : 1 < n) (hb : n ≤ b^3)
      (ha : 0 < a) (han : 6*a ≤ n) :
      let u := center n a + 1
      let v := center n a - 1
      vonMangoldt u * vonMangoldt v ≤
        (if u.Prime ∧ v.Prime then 4*(log n)^2 else 0) +
        (powers n b u + powers n b v + (if IsSquare u then log n else 0)) * (2*log n) := by
    intro u v
    obtain ⟨hl,hmax⟩ := center_bounds ha (by omega : 3*a<n)
    have hu : u<n^2 := hmax
    have hv : v<n^2 := by dsimp [v]; omega
    have hv0 : 0<v := by dsimp [v]; omega
    have hu0 : 0<u := by dsimp [u]; omega
    have hlu := log_bound hu0 hu
    have hlv := log_bound hv0 hv
    have hu' := powers_nonneg n b u
    have hv' := powers_nonneg n b v
    have hlog := Real.log_natCast_nonneg n
    have hlog' : 0 ≤ 2*log n := by positivity
    have hsq : 0 ≤ if IsSquare u then log n else 0 := by split <;> first | assumption | exact le_rfl
    by_cases ht : u.Prime ∧ v.Prime
    · rw [if_pos ht]
      apply le_add_of_le_of_nonneg
      · apply (mul_le_mul hlu hlv ArithmeticFunction.vonMangoldt_nonneg hlog').trans
        exact le_of_eq (by ring)
      · exact mul_nonneg (by linarith) hlog'
    · rw [if_neg ht,zero_add]
      rcases not_and_or.mp ht with hp|hp
      · apply (mul_le_mul_of_nonneg_left hlv ArithmeticFunction.vonMangoldt_nonneg).trans
        refine mul_le_mul_of_nonneg_right ?_ hlog'
        by_cases h : IsSquare u
        · rw [if_pos h]
          linarith [square_vonMangoldt hu hu0.ne' h]
        · rw [if_neg h]
          linarith [powers_cover hn hb hu hp h]
      · rw [mul_comm]
        apply (mul_le_mul_of_nonneg_left hlu ArithmeticFunction.vonMangoldt_nonneg).trans
        apply mul_le_mul_of_nonneg_right _ hlog'
        have h : ¬IsSquare v := minus_not_square ha han
        linarith [powers_cover hn hb hv hp h]

  have correlation_bound {n b : ℕ} (hn : 1 < n) (hb : n ≤ b^3) :
      correlation n ≤ (4*(twinSplits n).card + 16*(b:ℝ)^2)*(log n)^2 := by
    let A := Icc 1 (n/6)
    have hA (a : ℕ) (ha : a ∈ A) : 0 < a ∧ 6*a ≤ n := by
      obtain ⟨ha,h⟩ := mem_Icc.mp ha
      omega
    let u (a : ℕ) := center n a + 1
    let v (a : ℕ) := center n a - 1
    have hb' : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; norm_num at hb; omega)
    let S := A.filter fun a => IsSquare (u a)
    have hs : S.card ≤ 4*b^2 := plus_squares (n:=n) hb' hb S (by
      intro a ha
      obtain ⟨ha,hh⟩ := mem_filter.mp ha
      exact ⟨(hA a ha).1,(hA a ha).2,hh⟩)
    have hsr : (S.card:ℝ) ≤ 4*(b:ℝ)^2 := by exact_mod_cast hs
    have hc : correlation n ≤ ∑ a ∈ A, ((if (u a).Prime ∧ (v a).Prime then 4*(log n)^2 else 0) +
        (powers n b (u a) + powers n b (v a) + (if IsSquare (u a) then log n else 0)) * (2*log n)) :=
      sum_le_sum (fun a ha => pointwise hn hb (hA a ha).1 (hA a ha).2)
    apply hc.trans
    rw [sum_add_distrib,←sum_mul,sum_add_distrib,sum_add_distrib,←sum_filter,←sum_filter,
      sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul]
    change (↑(twinSplits n).card:ℝ) * (4*(log n)^2) +
      ((∑ a ∈ A, powers n b (u a)) + (∑ a ∈ A, powers n b (v a)) + (S.card:ℝ)*log n) * (2*log n) ≤ _
    obtain ⟨hi,hj⟩ := center_inj A hA
    have ht := Real.log_natCast_nonneg n
    have hh := add_le_add (add_le_add (sum_powers hn b A u hi) (sum_powers hn b A v hj))
      (mul_le_mul_of_nonneg_right hsr ht)
    linarith only [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 2*log n)]

  change 16*(b:ℝ)^2*(log n)^2 < correlation n at hl
  have hh := correlation_bound (by omega : 1 < n) hb
  have hne : 0 < (twinSplits n).card := by
    by_contra! hz
    rw [show (twinSplits n).card=0 by omega,Nat.cast_zero,mul_zero,zero_add] at hh
    exact (not_lt.mpr hh) hl
  obtain ⟨a,ha⟩ := card_pos.mp hne
  obtain ⟨ha,hp,hm⟩ := mem_filter.mp ha
  obtain ⟨ha,h₁⟩ := mem_Icc.mp ha
  refine ⟨3*a,n-3*a,by omega,by omega,by omega,?_⟩
  rw [show 2*(3*a)*(n-3*a)=center n a by unfold center; ring]
  exact ⟨hp,hm⟩

end PowerSieve

/-- The remaining nonmultiples of three, after removing the initial interval
and the twelve disjoint divisor families. Membership is decoded by a remainder. -/
def H1 : Prop :=
  let L : ℕ := 2375314713970007959756383472299865270890012548416000000
  let T : Finset ℕ := {4169, 25325, 47859, 51760, 69531, 72160, 82970, 83666, 85433, 90349, 97404, 98315}
  ∀ n : ℕ, 100000300 < n → ¬ 3 ∣ n →
    (let d := n % (9*L)
     ¬ ∃ t ∈ T, d ∣ L ∧ n = 9*L*(t^2*(L/d))+d) →
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3*a+b ∧ (6*a*b+1).Prime ∧ (6*a*b-1).Prime

/-- Remaining multiples of 3. The inequality excludes precisely the sums whose
factor pair is supplied by the fixed product in `certified_family`. -/
def H2 : Prop :=
  ∀ k : ℕ, 100000000 < 3 * k → (∀ t : ℕ, t ^ 2 + 4 * 11133551032220629355453523124015877441589896948887828374553288496100 ≠ k ^ 2) →
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ k = a + b ∧ (18 * a * b + 1).Prime ∧
      (18 * a * b - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a219842_R1.H4 := by
  intro hother hrest n _ hn
  by_cases hd : 3 ∣ n
  · obtain ⟨k, rfl⟩ := hd
    have normalized : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ k = a + b ∧
        (18 * a * b + 1).Prime ∧ (18 * a * b - 1).Prime := by
      by_cases h : ∃ t : ℕ, t ^ 2 + 4 * 11133551032220629355453523124015877441589896948887828374553288496100 = k ^ 2
      · obtain ⟨t, ht⟩ := h
        obtain ⟨a, b, ha, hb, hs, hm⟩ := split_of_discriminant (by decide) ht
        exact ⟨a, b, ha, hb, hs, (from_product hm).2⟩
      · exact hrest k hn (by simpa using h)
    obtain ⟨a, b, ha, hb, hk, hp, hm⟩ := normalized
    have he : 2 * (3 * a) * (3 * b) = 18 * a * b := by ring
    exact ⟨3 * a, 3 * b, by omega, by omega, by omega, he.symm ▸ hp, he.symm ▸ hm⟩
  · have hw : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n=3*a+b ∧ (6*a*b+1).Prime ∧ (6*a*b-1).Prime := by
      by_cases hsmall : n ≤ 100000300
      · exact NonmultipleCertificates.window n hn hsmall hd
      let L : ℕ := 2375314713970007959756383472299865270890012548416000000
      let T : Finset ℕ := {4169, 25325, 47859, 51760, 69531, 72160, 82970, 83666, 85433, 90349, 97404, 98315}
      let d := n % (9*L)
      by_cases hmem : ∃ t ∈ T, d ∣ L ∧ n=9*L*(t^2*(L/d))+d
      · obtain ⟨t,ht,hdiv,heq⟩ := hmem
        exact decoded_witness (L := L) (t := t) (d := d) (by decide) hdiv heq
          (NonmultipleCertificates.pairs_prime t ht)
      · exact hother n (by omega) hd hmem
    obtain ⟨a,b,ha,hb,hs,hp,hm⟩ := hw
    have he : 2 * (3 * a) * b = 6 * a * b := by ring
    exact ⟨3 * a, b, by omega, hb, hs, he.symm ▸ hp, he.symm ▸ hm⟩

end OMA.R_oeis_a219842_R1_H4_R1
