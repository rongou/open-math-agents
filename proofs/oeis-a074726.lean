import OMAStatements.S_oeis_a074726

/- For F₃₇₂ = 144 * c, the block of divisors divisible by c has sum 403 * c.
   All other divisors together sum to less than c, too little to balance that odd block.
   Cofactor values from Blair Kelly’s Fibonacci tables (Hisanori Mishima’s mirror);
   primality is independently certified below by the Lucas criterion. -/

namespace Fib372

def kk0 : ℕ := 3088157796873773547669117729957481127725608822261078393326139444385132283
def kk1 : ℕ := 1277682166683398240657475270979512258057761200769995197900761044429099
def kk2 : ℕ := 20026680146764028286610687800428098529095459188545199735117494701
def kk3 : ℕ := 6652610759338544562976149210748686789835816109210327352449
def kk4 : ℕ := 417943008244855464048242555241137119640394448025707
def kk5 : ℕ := 1720103892858691866051698575586316988143164113999420665082659670522518681631
def kk6 : ℕ := 11769478820197666460041227382760558490061543
def kk7 : ℕ := 3896231838594719926832941515743
def kk8 : ℕ := 1723932747703012794967692344594875759750655796801625957278315155790720000000
def kk9 : ℕ := 3089485210937298915712710294972895626793289958425852970032822859840000000
def kk10 : ℕ := 859886421593527043
def kk11 : ℕ := 1277702734051819237267456697672826975514181124245596761800174880000000
def kk12 : ℕ := 20026688621501868922687409054433024694579641445855748617557600000
def kk13 : ℕ := 6652611364625996619226139503523850945763662512948909136000
def kk14 : ℕ := 417943020014564881589890798454371811577770999892000
def kk15 : ℕ := 11769478820204160193459467864079801513000176
def kk16 : ℕ := 3896231838595579817785635593688
def kk17 : ℕ := 859886421593527044


private def mpow (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, n =>
    let r := mpow m a k (n / 2)
    if n % 2 = 0 then r * r % m else r * r * a % m

private theorem mpow_cast (m a k n : ℕ) (hn : n < 2 ^ k) :
    (mpow m a k n : ZMod m) = (a : ZMod m) ^ n := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    simp [this, mpow]
  | succ k ih =>
    have hhalf : n / 2 < 2 ^ k := by
      rw [pow_succ] at hn
      omega
    by_cases he : n % 2 = 0
    · simp only [mpow, he, if_true, ZMod.natCast_mod, Nat.cast_mul, ih _ hhalf]
      rw [← pow_add]
      congr 1
      omega
    · simp only [mpow, he, if_false, ZMod.natCast_mod, Nat.cast_mul, ih _ hhalf]
      rw [← pow_add, ← pow_succ]
      congr 1
      omega

private theorem prime_mem_of_dvd_prod {q : ℕ} (hq : q.Prime) (l : List ℕ)
    (hp : ∀ r ∈ l, r.Prime) (hd : q ∣ l.prod) : q ∈ l := by
  induction l with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons p l ih =>
    rcases hq.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (hp p (by simp))).mp h))
    · exact List.mem_cons.mpr (Or.inr (ih (fun r hr => hp r (by simp [hr])) h))

private theorem prime_from_certificate {p : ℕ} (a : ℕ) (l : List ℕ)
    (hlim : p - 1 < 2 ^ 64) (hp1 : 1 < p) (hprod : l.prod = p - 1)
    (hp : ∀ r ∈ l, r.Prime) (hfull : mpow p a 64 (p - 1) = 1)
    (hpart : ∀ r ∈ l, mpow p a 64 ((p - 1) / r) ≠ 1) : p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · rw [← mpow_cast p a 64 (p - 1) hlim, hfull, Nat.cast_one]
  · intro q hq hqd
    have hmem : q ∈ l := prime_mem_of_dvd_prod hq l hp (hprod.symm ▸ hqd)
    have hb : (p - 1) / q < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self ..) hlim
    rw [← mpow_cast p a 64 ((p - 1) / q) hb]
    intro he
    have hz := congrArg ZMod.val he
    have hr : mpow p a 64 ((p - 1) / q) < p := by
      unfold mpow
      split <;> exact Nat.mod_lt _ (by omega)
    rw [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hp1] at hz
    exact hpart q hmem hz

private theorem prime_557 : Nat.Prime 557 := by norm_num

private theorem prime_2 : Nat.Prime 2 := by norm_num

private theorem prime_151 : Nat.Prime 151 := by norm_num

set_option maxRecDepth 2000 in
private theorem prime_2417 : Nat.Prime 2417 := by
  refine prime_from_certificate 3 [2, 2, 2, 2, 151] (by decide) (by decide) (by decide) ?_ (by rfl) ?_
  · intro r hr
    have h : r = 2 ∨ r = 151 := by simpa using hr
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_151
  · intro r hr
    have h : r = 2 ∨ r = 151 := by simpa using hr
    rcases h with rfl | rfl
    all_goals decide

private theorem prime_3 : Nat.Prime 3 := by norm_num

private theorem prime_7 : Nat.Prime 7 := by norm_num

private theorem prime_31 : Nat.Prime 31 := by norm_num

set_option maxRecDepth 2000 in
private theorem prime_63799 : Nat.Prime 63799 := by
  refine prime_from_certificate 6 [2, 3, 7, 7, 7, 31] (by decide) (by decide) (by decide) ?_ (by rfl) ?_
  · intro r hr
    have h : r = 2 ∨ r = 3 ∨ r = 7 ∨ r = 31 := by simpa using hr
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_31
  · intro r hr
    have h : r = 2 ∨ r = 3 ∨ r = 7 ∨ r = 31 := by simpa using hr
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide

private theorem prime_11 : Nat.Prime 11 := by norm_num

private theorem prime_19 : Nat.Prime 19 := by norm_num

private theorem prime_29 : Nat.Prime 29 := by norm_num

set_option maxRecDepth 2000 in
private theorem prime_1103 : Nat.Prime 1103 := by
  refine prime_from_certificate 5 [2, 19, 29] (by decide) (by decide) (by decide) ?_ (by rfl) ?_
  · intro r hr
    have h : r = 2 ∨ r = 19 ∨ r = 29 := by simpa using hr
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_29
  · intro r hr
    have h : r = 2 ∨ r = 19 ∨ r = 29 := by simpa using hr
    rcases h with rfl | rfl | rfl
    all_goals decide

set_option maxRecDepth 2000 in
private theorem prime_2207 : Nat.Prime 2207 := by
  refine prime_from_certificate 5 [2, 1103] (by decide) (by decide) (by decide) ?_ (by rfl) ?_
  · intro r hr
    have h : r = 2 ∨ r = 1103 := by simpa using hr
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_1103
  · intro r hr
    have h : r = 2 ∨ r = 1103 := by simpa using hr
    rcases h with rfl | rfl
    all_goals decide

set_option maxRecDepth 2000 in
private theorem prime_3010349 : Nat.Prime 3010349 := by
  refine prime_from_certificate 2 [2, 2, 11, 31, 2207] (by decide) (by decide) (by decide) ?_ (by rfl) ?_
  · intro r hr
    have h : r = 2 ∨ r = 11 ∨ r = 31 ∨ r = 2207 := by simpa using hr
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_31
    · exact prime_2207
  · intro r hr
    have h : r = 2 ∨ r = 11 ∨ r = 31 ∨ r = 2207 := by simpa using hr
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide

private theorem prime_97 : Nat.Prime 97 := by norm_num

private theorem prime_113 : Nat.Prime 113 := by norm_num

set_option maxRecDepth 2000 in
private theorem prime_7459 : Nat.Prime 7459 := by
  refine prime_from_certificate 2 [2, 3, 11, 113] (by decide) (by decide) (by decide) ?_ (by rfl) ?_
  · intro r hr
    have h : r = 2 ∨ r = 3 ∨ r = 11 ∨ r = 113 := by simpa using hr
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_113
  · intro r hr
    have h : r = 2 ∨ r = 3 ∨ r = 11 ∨ r = 113 := by simpa using hr
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide

set_option maxRecDepth 2000 in
private theorem prime_15917507 : Nat.Prime 15917507 := by
  refine prime_from_certificate 2 [2, 11, 97, 7459] (by decide) (by decide) (by decide) ?_ (by rfl) ?_
  · intro r hr
    have h : r = 2 ∨ r = 11 ∨ r = 97 ∨ r = 7459 := by simpa using hr
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_97
    · exact prime_7459
  · intro r hr
    have h : r = 2 ∨ r = 11 ∨ r = 97 ∨ r = 7459 := by simpa using hr
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide

private theorem prime_13 : Nat.Prime 13 := by norm_num

private theorem prime_131 : Nat.Prime 131 := by norm_num

set_option maxRecDepth 2000 in
private theorem prime_1049 : Nat.Prime 1049 := by
  refine prime_from_certificate 3 [2, 2, 2, 131] (by decide) (by decide) (by decide) ?_ (by rfl) ?_
  · intro r hr
    have h : r = 2 ∨ r = 131 := by simpa using hr
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_131
  · intro r hr
    have h : r = 2 ∨ r = 131 := by simpa using hr
    rcases h with rfl | rfl
    all_goals decide

set_option maxRecDepth 2000 in
private theorem prime_35510749 : Nat.Prime 35510749 := by
  refine prime_from_certificate 6 [2, 2, 3, 7, 13, 31, 1049] (by decide) (by decide) (by decide) ?_ (by rfl) ?_
  · intro r hr
    have h : r = 2 ∨ r = 3 ∨ r = 7 ∨ r = 13 ∨ r = 31 ∨ r = 1049 := by simpa using hr
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_13
    · exact prime_31
    · exact prime_1049
  · intro r hr
    have h : r = 2 ∨ r = 3 ∨ r = 7 ∨ r = 13 ∨ r = 31 ∨ r = 1049 := by simpa using hr
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide

private theorem prime_5 : Nat.Prime 5 := by norm_num

private theorem prime_47 : Nat.Prime 47 := by norm_num

private theorem prime_61 : Nat.Prime 61 := by norm_num

set_option maxRecDepth 2000 in
private theorem prime_3020733700601 : Nat.Prime 3020733700601 := by
  refine prime_from_certificate 13 [2, 2, 2, 5, 5, 7, 11, 31, 47, 61, 2207] (by decide) (by decide) (by decide) ?_ (by rfl) ?_
  · intro r hr
    have h : r = 2 ∨ r = 5 ∨ r = 7 ∨ r = 11 ∨ r = 31 ∨ r = 47 ∨ r = 61 ∨ r = 2207 := by simpa using hr
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_31
    · exact prime_47
    · exact prime_61
    · exact prime_2207
  · intro r hr
    have h : r = 2 ∨ r = 5 ∨ r = 7 ∨ r = 11 ∨ r = 31 ∨ r = 47 ∨ r = 61 ∨ r = 2207 := by simpa using hr
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide

set_option maxRecDepth 2000 in
private theorem prime_4531100550901 : Nat.Prime 4531100550901 := by
  refine prime_from_certificate 2 [2, 2, 3, 5, 5, 7, 11, 31, 47, 61, 2207] (by decide) (by decide) (by decide) ?_ (by rfl) ?_
  · intro r hr
    have h : r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 11 ∨ r = 31 ∨ r = 47 ∨ r = 61 ∨ r = 2207 := by simpa using hr
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_31
    · exact prime_47
    · exact prime_61
    · exact prime_2207
  · intro r hr
    have h : r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 11 ∨ r = 31 ∨ r = 47 ∨ r = 61 ∨ r = 2207 := by simpa using hr
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide

private theorem prime_277 : Nat.Prime 277 := by norm_num

private theorem prime_17 : Nat.Prime 17 := by norm_num

private theorem prime_53 : Nat.Prime 53 := by norm_num

set_option maxRecDepth 2000 in
private theorem prime_6361 : Nat.Prime 6361 := by
  refine prime_from_certificate 19 [2, 2, 2, 3, 5, 53] (by decide) (by decide) (by decide) ?_ (by rfl) ?_
  · intro r hr
    have h : r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 53 := by simpa using hr
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_53
  · intro r hr
    have h : r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 53 := by simpa using hr
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide

set_option maxRecDepth 2000 in
private theorem prime_8713 : Nat.Prime 8713 := by
  refine prime_from_certificate 5 [2, 2, 2, 3, 3, 11, 11] (by decide) (by decide) (by decide) ?_ (by rfl) ?_
  · intro r hr
    have h : r = 2 ∨ r = 3 ∨ r = 11 := by simpa using hr
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
  · intro r hr
    have h : r = 2 ∨ r = 3 ∨ r = 11 := by simpa using hr
    rcases h with rfl | rfl | rfl
    all_goals decide

set_option maxRecDepth 2000 in
private theorem prime_557633 : Nat.Prime 557633 := by
  refine prime_from_certificate 3 [2, 2, 2, 2, 2, 2, 8713] (by decide) (by decide) (by decide) ?_ (by rfl) ?_
  · intro r hr
    have h : r = 2 ∨ r = 8713 := by simpa using hr
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_8713
  · intro r hr
    have h : r = 2 ∨ r = 8713 := by simpa using hr
    rcases h with rfl | rfl
    all_goals decide

set_option maxRecDepth 2000 in
private theorem prime_361804558327 : Nat.Prime 361804558327 := by
  refine prime_from_certificate 6 [2, 3, 17, 6361, 557633] (by decide) (by decide) (by decide) ?_ (by rfl) ?_
  · intro r hr
    have h : r = 2 ∨ r = 3 ∨ r = 17 ∨ r = 6361 ∨ r = 557633 := by simpa using hr
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_6361
    · exact prime_557633
  · intro r hr
    have h : r = 2 ∨ r = 3 ∨ r = 17 ∨ r = 6361 ∨ r = 557633 := by simpa using hr
    rcases h with rfl | rfl | rfl | rfl | rfl
    all_goals decide

set_option maxRecDepth 2000 in
private theorem prime_10854136749811 : Nat.Prime 10854136749811 := by
  refine prime_from_certificate 3 [2, 3, 5, 361804558327] (by decide) (by decide) (by decide) ?_ (by rfl) ?_
  · intro r hr
    have h : r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 361804558327 := by simpa using hr
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_361804558327
  · intro r hr
    have h : r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 361804558327 := by simpa using hr
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide

set_option maxRecDepth 2000 in
private theorem prime_859886421593527043 : Nat.Prime kk10 := by
  refine prime_from_certificate 6 [2, 11, 13, 277, 10854136749811] (by decide) (by decide) (by decide) ?_ (by rfl) ?_
  · intro r hr
    have h : r = 2 ∨ r = 11 ∨ r = 13 ∨ r = 277 ∨ r = 10854136749811 := by simpa using hr
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_13
    · exact prime_277
    · exact prime_10854136749811
  · intro r hr
    have h : r = 2 ∨ r = 11 ∨ r = 13 ∨ r = 277 ∨ r = 10854136749811 := by simpa using hr
    rcases h with rfl | rfl | rfl | rfl | rfl
    all_goals decide


private theorem sum_dvd_block {m c : ℕ} (hm : m ≠ 0) (hc : c ≠ 0) :
    (∑ d ∈ (c * m).divisors.filter (fun d => c ∣ d), d) =
    c * ∑ d ∈ m.divisors, d := by
  classical
  have heq : (c * m).divisors.filter (fun d => c ∣ d) = m.divisors.image (c * ·) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
    constructor
    · rintro ⟨⟨hd, _⟩, a, rfl⟩
      exact ⟨a, ⟨(mul_dvd_mul_iff_left hc).mp hd, hm⟩, rfl⟩
    · rintro ⟨a, ⟨ha, _⟩, rfl⟩
      exact ⟨⟨(mul_dvd_mul_iff_left hc).mpr ha, mul_ne_zero hc hm⟩, dvd_mul_right c a⟩
  rw [heq, Finset.sum_image, Finset.mul_sum]
  exact (mul_right_injective₀ hc).injOn

private theorem dvd_sum_dvd_block (S : Finset ℕ) (c : ℕ) :
    c ∣ ∑ d ∈ S.filter (fun d => c ∣ d), d :=
  Finset.dvd_sum fun _ hd => (Finset.mem_filter.mp hd).2

private theorem block_arithmetic (c D R r a : ℕ) (hD : D < 404 * c)
    (hR : r ≤ R) (h₁ : 403 * c + R = D) (h₂ : 2 * (c * a + r) = D) : False := by
  by_cases hsmall : a ≤ 201
  · have hca : c * a ≤ c * 201 := Nat.mul_le_mul_left c hsmall
    omega
  · have hca : c * 202 ≤ c * a := Nat.mul_le_mul_left c (by omega)
    omega

private theorem no_partition {c D : ℕ} (hc : c ≠ 0) (hD : D < 404 * c)
    (htot : ∑ d ∈ (c * 144).divisors, d = D)
    (h144 : ∑ d ∈ (144 : ℕ).divisors, d = 403) :
    ¬ ∃ S : Finset ℕ, S ⊆ (c * 144).divisors ∧ 2 * ∑ d ∈ S, d = D := by
  classical
  intro ⟨S, hS, hpart⟩
  let R := ∑ d ∈ (c * 144).divisors.filter (fun d => ¬ c ∣ d), d
  let r := ∑ d ∈ S.filter (fun d => ¬ c ∣ d), d
  have hbound : r ≤ R := by
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset_filter _ hS)
  obtain ⟨a, ha⟩ := dvd_sum_dvd_block S c
  have h₁ : 403 * c + R = D := by
    have hb : (∑ d ∈ (c * 144).divisors.filter (fun d => c ∣ d), d) = c * 403 :=
      (sum_dvd_block (m := 144) (by decide) hc).trans (congrArg (c * ·) h144)
    calc
      403 * c + R = c * 403 + R := congrArg (· + R) (Nat.mul_comm 403 c)
      _ = (∑ d ∈ (c * 144).divisors.filter (fun d => c ∣ d), d) + R :=
        congrArg (· + R) hb.symm
      _ = D := (Finset.sum_filter_add_sum_filter_not _ (fun d => c ∣ d) (fun d => d)).trans htot
  have h₂ : 2 * (c * a + r) = D := by
    have hs := Finset.sum_filter_add_sum_filter_not S (fun d => c ∣ d) (fun d => d)
    exact (congrArg (fun x => 2 * (x + r)) ha.symm).trans
      ((congrArg (2 * ·) hs).trans hpart)
  exact block_arithmetic c D R r a hD hbound h₁ h₂

open ArithmeticFunction

private def cofactor : ℕ := kk5

private def total : ℕ := 694744897324314156371980014871734931179514286111055260783161007783660160000000

private theorem sigma_144 : sigma 1 144 = 403 := by
  rw [show (144 : ℕ) = 2 ^ 4 * 3 ^ 2 by decide,
    isMultiplicative_sigma.map_mul_of_coprime (by decide : (2 ^ 4 : ℕ).Coprime (3 ^ 2)),
    sigma_one_apply_prime_pow Nat.prime_two, sigma_one_apply_prime_pow Nat.prime_three]
  norm_num [Finset.sum_range_succ, kk0, kk1, kk2, kk3, kk4, kk5, kk6, kk7, kk8, kk9, kk10, kk11, kk12, kk13, kk14, kk15, kk16, kk17]

private theorem sigma_prime_val {p : ℕ} (hp : p.Prime) : sigma 1 p = 1 + p := by
  calc
    sigma 1 p = sigma 1 (p ^ 1) := by rw [pow_one]
    _ = 1 + p := by rw [sigma_one_apply_prime_pow hp]; simp [Finset.sum_range_succ]

private theorem sigma_mul_prime {p m : ℕ} (hp : p.Prime) (hc : p.Coprime m) :
    sigma 1 (p * m) = (1 + p) * sigma 1 m := by
  rw [isMultiplicative_sigma.map_mul_of_coprime hc, sigma_prime_val hp]

private theorem sigma_stage_8 : sigma 1 kk10 = kk17 := by
  exact sigma_prime_val prime_859886421593527043

private theorem sigma_stage_7 : sigma 1 kk7 = kk16 := by
  calc
    sigma 1 kk7 = sigma 1 (4531100550901 * kk10) :=
      congrArg (sigma 1) (show (kk7 : ℕ) = 4531100550901 * kk10 by rfl)
    _ = (1 + 4531100550901) * sigma 1 kk10 := sigma_mul_prime prime_4531100550901 (by decide)
    _ = (1 + 4531100550901) * kk17 := congrArg ((1 + 4531100550901) * ·) sigma_stage_8
    _ = _ := rfl

private theorem sigma_stage_6 : sigma 1 kk6 = kk15 := by
  calc
    sigma 1 kk6 = sigma 1 (3020733700601 * kk7) :=
      congrArg (sigma 1) (show (kk6 : ℕ) = 3020733700601 * kk7 by rfl)
    _ = (1 + 3020733700601) * sigma 1 kk7 := sigma_mul_prime prime_3020733700601 (by decide)
    _ = (1 + 3020733700601) * kk16 := congrArg ((1 + 3020733700601) * ·) sigma_stage_7
    _ = _ := rfl

private theorem sigma_stage_5 : sigma 1 kk4 = kk14 := by
  calc
    sigma 1 kk4 = sigma 1 (35510749 * kk6) :=
      congrArg (sigma 1) (show (kk4 : ℕ) = 35510749 * kk6 by rfl)
    _ = (1 + 35510749) * sigma 1 kk6 := sigma_mul_prime prime_35510749 (by decide)
    _ = (1 + 35510749) * kk15 := congrArg ((1 + 35510749) * ·) sigma_stage_6
    _ = _ := rfl

private theorem sigma_stage_4 : sigma 1 kk3 = kk13 := by
  calc
    sigma 1 kk3 = sigma 1 (15917507 * kk4) :=
      congrArg (sigma 1) (show (kk3 : ℕ) = 15917507 * kk4 by rfl)
    _ = (1 + 15917507) * sigma 1 kk4 := sigma_mul_prime prime_15917507 (by decide)
    _ = (1 + 15917507) * kk14 := congrArg ((1 + 15917507) * ·) sigma_stage_5
    _ = _ := rfl

private theorem sigma_stage_3 : sigma 1 kk2 = kk12 := by
  calc
    sigma 1 kk2 = sigma 1 (3010349 * kk3) :=
      congrArg (sigma 1) (show (kk2 : ℕ) = 3010349 * kk3 by rfl)
    _ = (1 + 3010349) * sigma 1 kk3 := sigma_mul_prime prime_3010349 (by decide)
    _ = (1 + 3010349) * kk13 := congrArg ((1 + 3010349) * ·) sigma_stage_4
    _ = _ := rfl

private theorem sigma_stage_2 : sigma 1 kk1 = kk11 := by
  calc
    sigma 1 kk1 = sigma 1 (63799 * kk2) :=
      congrArg (sigma 1) (show (kk1 : ℕ) = 63799 * kk2 by rfl)
    _ = (1 + 63799) * sigma 1 kk2 := sigma_mul_prime prime_63799 (by decide)
    _ = (1 + 63799) * kk12 := congrArg ((1 + 63799) * ·) sigma_stage_3
    _ = _ := rfl

private theorem sigma_stage_1 : sigma 1 kk0 = kk9 := by
  calc
    sigma 1 kk0 = sigma 1 (2417 * kk1) :=
      congrArg (sigma 1) (show (kk0 : ℕ) = 2417 * kk1 by rfl)
    _ = (1 + 2417) * sigma 1 kk1 := sigma_mul_prime prime_2417 (by decide)
    _ = (1 + 2417) * kk11 := congrArg ((1 + 2417) * ·) sigma_stage_2
    _ = _ := rfl

private theorem sigma_stage_0 : sigma 1 kk5 = kk8 := by
  calc
    sigma 1 kk5 = sigma 1 (557 * kk0) :=
      congrArg (sigma 1) (show (kk5 : ℕ) = 557 * kk0 by rfl)
    _ = (1 + 557) * sigma 1 kk0 := sigma_mul_prime prime_557 (by decide)
    _ = (1 + 557) * kk9 := congrArg ((1 + 557) * ·) sigma_stage_1
    _ = _ := rfl

private theorem sigma_mul_checked (m n : ℕ) (h : m.Coprime n) :
    sigma 1 (m * n) = sigma 1 m * sigma 1 n :=
  ArithmeticFunction.IsMultiplicative.map_mul_of_coprime
    (m := m) (n := n) (isMultiplicative_sigma (k := 1)) h

private theorem total_sigma : sigma 1 (cofactor * 144) = total := by
  have hcop : Nat.Coprime 144 cofactor := by decide
  calc
    sigma 1 (cofactor * 144) = sigma 1 cofactor * sigma 1 144 :=
      sigma_mul_checked cofactor 144 hcop.symm
    _ = kk8 * 403 := congrArg₂ (· * ·) sigma_stage_0 sigma_144
    _ = total := rfl

private theorem fib372_value : Nat.fib 372 = cofactor * 144 := by
  norm_num [cofactor, kk0, kk1, kk2, kk3, kk4, kk5, kk6, kk7, kk8, kk9, kk10, kk11, kk12, kk13, kk14, kk15, kk16, kk17]

end Fib372

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a074726.main) := by
  intro h
  have h₀ : 2 * (Fib372.cofactor * 144) < Fib372.total := by decide
  have h₁ : 2 * (Fib372.cofactor * 144) <
      ArithmeticFunction.sigma 1 (Fib372.cofactor * 144) := Fib372.total_sigma.symm ▸ h₀
  have hab : 2 * Nat.fib 372 < ArithmeticFunction.sigma 1 (Nat.fib 372) :=
    Fib372.fib372_value.symm ▸ h₁
  have hz : OMA.S_oeis_a074726.IsZumkeller (Fib372.cofactor * 144) :=
    Fib372.fib372_value ▸ ((h 372 (by decide) (by decide)).mp hab)
  obtain ⟨S, hS, hpart⟩ := hz.2
  have ht := (ArithmeticFunction.sigma_one_apply _).symm.trans Fib372.total_sigma
  exact Fib372.no_partition (c := Fib372.cofactor) (D := Fib372.total) (by decide)
    (by decide) ht ((ArithmeticFunction.sigma_one_apply _).symm.trans Fib372.sigma_144)
    ⟨S, hS, hpart.trans ht⟩

