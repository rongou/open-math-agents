import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1

/-!
Reduction CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R1.H2.R1.H3.R1.H1.R1 of step H1 of CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R1.H2.R1.H3.R1
(90 surviving Collatz residue classes modulo 8192 = 2^13).

Lifts each class 7 bits to 11520 classes modulo 2^20 = 1048576, certifies 4946 classes
(42.93% eliminated; 19.75% on top of mod-65536 exclusions) via Terras cylinder
descent below n within 32 steps (for n >= 100000), and partitions the 6574 surviving classes
across H1..H4 via Nat.testBit.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1

open CollatzConjecture

def H1 : Prop :=
  ∀ (n k : ℕ) (b : ℕ → Bool) (o e c : ℕ → ℕ), 100000 ≤ n →
  n % 8192 ∈ ([27, 47, 155, 239, 251, 415, 559, 703, 751, 767, 859, 1051, 1179, 1255, 1263, 1275, 1439, 1487, 1583, 1775, 1791, 1883, 2043] : List ℕ) →
  (0xc7f7d776f7f7d576f6f6d7763777d756c5c5c500c5c5c504c4c4c5040505c504f7f7d576f6f6d7763777d756c7f7d7768262e2e28062e2e282626262820282e2bfffffffbfbf9fffafffffffbbffffff05c504c5c5c500c5c5c504c4c4c50405f6d7763777d756c7f7d776f7f7d576f6e2e28062e2e282626262820282e28262ffdfdfcfffd7ffffffddffffffdfffff14171413171714031717141313131410504c4c4c5040505c504c5c5c500c5c5cfffffefffffffefefe7ffebffffffeef504c4c4c5040505c504c5c5c500c5c5cfaead8fefaeedefefaaedededaeec6eeebbb7bfbeabb7b7b6bbb1bbbebab63fb7f7f3fff5fffffff77ffffff7ffffffffefaeedefefaaedededaeec6eefaead8282e28262e2e28062e2e2826262628207bfbeabb7b7b6bbb1bbbebab63fbebbbc5040505c504c5c5c500c5c5c504c4c405c504c5c5c500c5c5c504c4c4c504051bbbebab63fbebbb7bfbeabb7b7b6bbbebab63fbebbb7bfbeabb7b7b6bbb1bbb : ℕ).testBit (([27, 47, 155, 239, 251, 415, 559, 703, 751, 767, 859, 1051, 1179, 1255, 1263, 1275, 1439, 1487, 1583, 1775, 1791, 1883, 2043] : List ℕ).idxOf (n % 8192) * 128 + n / 8192 % 128) = true →
  2510 ≤ k → 971 ≤ o k → 1539 ≤ e k →
  1054 * o k < 665 * e k → 306 * e k < 485 * o k →
  o 0 = 0 → e 0 = 0 → c 0 = 0 →
  (∀ i < k, o (i + 1) = o i + (if b i then 1 else 0) ∧
    e (i + 1) = e i + (if b i then 0 else 1) ∧
    c (i + 1) = if b i then 3 * c i + 2 ^ e i else c i) →
  (∀ i ≤ k, let z := 3 ^ o i * n + c i
    2 ^ e i ∣ z ∧ n ≤ z / 2 ^ e i) →
  (∀ i < k, b i = decide (((3 ^ o i * n + c i) / 2 ^ e i) % 2 = 1)) →
  (3 : ℕ) ^ o k < 2 ^ e k → n ^ o k * 2 ^ e k ≤ (3 * n + 1) ^ o k →
  2 ^ e k * n = 3 ^ o k * n + c k → False

def H2 : Prop :=
  ∀ (n k : ℕ) (b : ℕ → Bool) (o e c : ℕ → ℕ), 100000 ≤ n →
  n % 8192 ∈ ([2279, 2287, 2299, 2463, 2511, 2727, 2751, 2799, 2815, 3099, 3227, 3303, 3311, 3323, 3487, 3535, 3611, 3631, 3751, 3775, 3823, 3839, 3931] : List ℕ) →
  (0x76f7f7d576f6f6d7763777d756c7f7d7ffffffbfffffffbfbf9fffafffffffbbebbb7bfbeabb7b7b6bbb1bbbebab63fbc4c4c5040505c504c5c5c500c5c5c504c5c504c4c4c5040505c504c5c5c500c5bdfdf55dbdbdb5dd8dddf5d5b1fdf5dd282e28262e2e28062e2e282626262820a0989898a080a0b8a098b8b8a018b8b84c5c5c500c5c5c504c4c4c5040505c507bfbeabb7b7b6bbb1bbbebab63fbebbbfffffeeffffffefffffffefefe7ffebfe282626262820282e28262e2e28062e26d7763777d756c7f7d776f7f7d576f6ff7d776f7f7d576f6f6d7763777d756c78b8b8a0989898a080a0b8a098b8b8a0126262820282e28262e2e28062e2e28267b7b6bbb1bbbebab63fbebbb7bfbeabbe2e282626262820282e28262e2e280620b8a098b8b8a018b8b8a0989898a080ac504c4c4c5040505c504c5c5c500c5c52820282e28262e2e28062e2e28262626ffdfdfcfffd7ffffffddffffffdfffff282e28262e2e28062e2e282626262820 : ℕ).testBit (([2279, 2287, 2299, 2463, 2511, 2727, 2751, 2799, 2815, 3099, 3227, 3303, 3311, 3323, 3487, 3535, 3611, 3631, 3751, 3775, 3823, 3839, 3931] : List ℕ).idxOf (n % 8192) * 128 + n / 8192 % 128) = true →
  2510 ≤ k → 971 ≤ o k → 1539 ≤ e k →
  1054 * o k < 665 * e k → 306 * e k < 485 * o k →
  o 0 = 0 → e 0 = 0 → c 0 = 0 →
  (∀ i < k, o (i + 1) = o i + (if b i then 1 else 0) ∧
    e (i + 1) = e i + (if b i then 0 else 1) ∧
    c (i + 1) = if b i then 3 * c i + 2 ^ e i else c i) →
  (∀ i ≤ k, let z := 3 ^ o i * n + c i
    2 ^ e i ∣ z ∧ n ≤ z / 2 ^ e i) →
  (∀ i < k, b i = decide (((3 ^ o i * n + c i) / 2 ^ e i) % 2 = 1)) →
  (3 : ℕ) ^ o k < 2 ^ e k → n ^ o k * 2 ^ e k ≤ (3 * n + 1) ^ o k →
  2 ^ e k * n = 3 ^ o k * n + c k → False

def H3 : Prop :=
  ∀ (n k : ℕ) (b : ℕ → Bool) (o e c : ℕ → ℕ), 100000 ≤ n →
  n % 8192 ∈ ([4123, 4143, 4335, 4347, 4511, 4635, 4655, 4775, 4799, 4847, 4863, 5147, 5167, 5351, 5359, 5535, 5583, 5659, 5679, 5823, 5887, 6139] : List ℕ) →
  (0x3171714131313141014171413171714fdfdfcfffd7ffffffddffffffdffffffb8a018b8b8a0989898a080a0b8a098b87f7d776f7f7d576f6f6d7763777d756cc504c4c4c5040505c504c5c5c500c5c5daeec6eefaead8fefaeedefefaaedede7ffffffddffffffdfffffffdfdfcfffdffffefffffffffffffffffffffffffff7b6bbb1bbbebab63fbebbb7bfbeabb7b13171714031717141313131410141714f5d5b1fdf5ddbdfdf55dbdbdb5dd8dddffffffbfffffffbfbf9fffafffffffbbfffffefefe7ffebffffffeeffffffefffefaaedededaeec6eefaead8fefaeede504c5c5c500c5c5c504c4c4c5040505c62e2e282626262820282e28262e2e280505c504c5c5c500c5c5c504c4c4c5040f6d7763777d756c7f7d776f7f7d576f6fefefe7ffebffffffeeffffffeffffffaedededaeec6eefaead8fefaeedefefa098b8b8a018b8b8a0989898a080a0b8a8b8a018b8b8a0989898a080a0b8a098b : ℕ).testBit (([4123, 4143, 4335, 4347, 4511, 4635, 4655, 4775, 4799, 4847, 4863, 5147, 5167, 5351, 5359, 5535, 5583, 5659, 5679, 5823, 5887, 6139] : List ℕ).idxOf (n % 8192) * 128 + n / 8192 % 128) = true →
  2510 ≤ k → 971 ≤ o k → 1539 ≤ e k →
  1054 * o k < 665 * e k → 306 * e k < 485 * o k →
  o 0 = 0 → e 0 = 0 → c 0 = 0 →
  (∀ i < k, o (i + 1) = o i + (if b i then 1 else 0) ∧
    e (i + 1) = e i + (if b i then 0 else 1) ∧
    c (i + 1) = if b i then 3 * c i + 2 ^ e i else c i) →
  (∀ i ≤ k, let z := 3 ^ o i * n + c i
    2 ^ e i ∣ z ∧ n ≤ z / 2 ^ e i) →
  (∀ i < k, b i = decide (((3 ^ o i * n + c i) / 2 ^ e i) % 2 = 1)) →
  (3 : ℕ) ^ o k < 2 ^ e k → n ^ o k * 2 ^ e k ≤ (3 * n + 1) ^ o k →
  2 ^ e k * n = 3 ^ o k * n + c k → False

def H4 : Prop :=
  ∀ (n k : ℕ) (b : ℕ → Bool) (o e c : ℕ → ℕ), 100000 ≤ n →
  n % 8192 ∈ ([6171, 6191, 6383, 6395, 6703, 6823, 6847, 6895, 6911, 7163, 7195, 7323, 7407, 7419, 7583, 7707, 7727, 7871, 7919, 7935, 8027, 8187] : List ℕ) →
  (0x82e28262e2e28062e2e282626262820214131313141014171413171714031717ffffffffffffffffdfffffffffffffff8b8a0989898a080a0b8a098b8b8a018bfefaaedededaeec6eefaead8fefaeede04c4c4c5040505c504c5c5c500c5c5c5f6d7763777d756c7f7d776f7f7d576f66eefaead8fefaeedefefaaedededaeec0989898a080a0b8a098b8b8a018b8b8ab5dd8dddf5d5b1fdf5ddbdfdf55dbdbd4171413171714031717141313131410117171413131314101417141317171403062e2e282626262820282e28262e2e28fdf5ddbdfdf55dbdbdb5dd8dddf5d5b1f7d576f6f6d7763777d756c7f7d776f7080a0b8a098b8b8a018b8b8a0989898a7d776f7f7d576f6f6d7763777d756c7f5c504c5c5c500c5c5c504c4c4c50405076f6f6d7763777d756c7f7d776f7f7d5b7bfbeabb7b7b6bbb1bbbebab63fbebb3131410141714131717140317171413141014171413171714031717141313131 : ℕ).testBit (([6171, 6191, 6383, 6395, 6703, 6823, 6847, 6895, 6911, 7163, 7195, 7323, 7407, 7419, 7583, 7707, 7727, 7871, 7919, 7935, 8027, 8187] : List ℕ).idxOf (n % 8192) * 128 + n / 8192 % 128) = true →
  2510 ≤ k → 971 ≤ o k → 1539 ≤ e k →
  1054 * o k < 665 * e k → 306 * e k < 485 * o k →
  o 0 = 0 → e 0 = 0 → c 0 = 0 →
  (∀ i < k, o (i + 1) = o i + (if b i then 1 else 0) ∧
    e (i + 1) = e i + (if b i then 0 else 1) ∧
    c (i + 1) = if b i then 3 * c i + 2 ^ e i else c i) →
  (∀ i ≤ k, let z := 3 ^ o i * n + c i
    2 ^ e i ∣ z ∧ n ≤ z / 2 ^ e i) →
  (∀ i < k, b i = decide (((3 ^ o i * n + c i) / 2 ^ e i) % 2 = 1)) →
  (3 : ℕ) ^ o k < 2 ^ e k → n ^ o k * 2 ^ e k ≤ (3 * n + 1) ^ o k →
  2 ^ e k * n = 3 ^ o k * n + c k → False

section Helpers

private def M1 : ℕ := 0xc7f7d776f7f7d576f6f6d7763777d756c5c5c500c5c5c504c4c4c5040505c504f7f7d576f6f6d7763777d756c7f7d7768262e2e28062e2e282626262820282e2bfffffffbfbf9fffafffffffbbffffff05c504c5c5c500c5c5c504c4c4c50405f6d7763777d756c7f7d776f7f7d576f6e2e28062e2e282626262820282e28262ffdfdfcfffd7ffffffddffffffdfffff14171413171714031717141313131410504c4c4c5040505c504c5c5c500c5c5cfffffefffffffefefe7ffebffffffeef504c4c4c5040505c504c5c5c500c5c5cfaead8fefaeedefefaaedededaeec6eeebbb7bfbeabb7b7b6bbb1bbbebab63fb7f7f3fff5fffffff77ffffff7ffffffffefaeedefefaaedededaeec6eefaead8282e28262e2e28062e2e2826262628207bfbeabb7b7b6bbb1bbbebab63fbebbbc5040505c504c5c5c500c5c5c504c4c405c504c5c5c500c5c5c504c4c4c504051bbbebab63fbebbb7bfbeabb7b7b6bbbebab63fbebbb7bfbeabb7b7b6bbb1bbb
private def M2 : ℕ := 0x76f7f7d576f6f6d7763777d756c7f7d7ffffffbfffffffbfbf9fffafffffffbbebbb7bfbeabb7b7b6bbb1bbbebab63fbc4c4c5040505c504c5c5c500c5c5c504c5c504c4c4c5040505c504c5c5c500c5bdfdf55dbdbdb5dd8dddf5d5b1fdf5dd282e28262e2e28062e2e282626262820a0989898a080a0b8a098b8b8a018b8b84c5c5c500c5c5c504c4c4c5040505c507bfbeabb7b7b6bbb1bbbebab63fbebbbfffffeeffffffefffffffefefe7ffebfe282626262820282e28262e2e28062e26d7763777d756c7f7d776f7f7d576f6ff7d776f7f7d576f6f6d7763777d756c78b8b8a0989898a080a0b8a098b8b8a0126262820282e28262e2e28062e2e28267b7b6bbb1bbbebab63fbebbb7bfbeabbe2e282626262820282e28262e2e280620b8a098b8b8a018b8b8a0989898a080ac504c4c4c5040505c504c5c5c500c5c52820282e28262e2e28062e2e28262626ffdfdfcfffd7ffffffddffffffdfffff282e28262e2e28062e2e282626262820
private def M3 : ℕ := 0x3171714131313141014171413171714fdfdfcfffd7ffffffddffffffdffffffb8a018b8b8a0989898a080a0b8a098b87f7d776f7f7d576f6f6d7763777d756cc504c4c4c5040505c504c5c5c500c5c5daeec6eefaead8fefaeedefefaaedede7ffffffddffffffdfffffffdfdfcfffdffffefffffffffffffffffffffffffff7b6bbb1bbbebab63fbebbb7bfbeabb7b13171714031717141313131410141714f5d5b1fdf5ddbdfdf55dbdbdb5dd8dddffffffbfffffffbfbf9fffafffffffbbfffffefefe7ffebffffffeeffffffefffefaaedededaeec6eefaead8fefaeede504c5c5c500c5c5c504c4c4c5040505c62e2e282626262820282e28262e2e280505c504c5c5c500c5c5c504c4c4c5040f6d7763777d756c7f7d776f7f7d576f6fefefe7ffebffffffeeffffffeffffffaedededaeec6eefaead8fefaeedefefa098b8b8a018b8b8a0989898a080a0b8a8b8a018b8b8a0989898a080a0b8a098b
private def M4 : ℕ := 0x82e28262e2e28062e2e282626262820214131313141014171413171714031717ffffffffffffffffdfffffffffffffff8b8a0989898a080a0b8a098b8b8a018bfefaaedededaeec6eefaead8fefaeede04c4c4c5040505c504c5c5c500c5c5c5f6d7763777d756c7f7d776f7f7d576f66eefaead8fefaeedefefaaedededaeec0989898a080a0b8a098b8b8a018b8b8ab5dd8dddf5d5b1fdf5ddbdfdf55dbdbd4171413171714031717141313131410117171413131314101417141317171403062e2e282626262820282e28262e2e28fdf5ddbdfdf55dbdbdb5dd8dddf5d5b1f7d576f6f6d7763777d756c7f7d776f7080a0b8a098b8b8a018b8b8a0989898a7d776f7f7d576f6f6d7763777d756c7f5c504c5c5c500c5c5c504c4c4c50405076f6f6d7763777d756c7f7d776f7f7d5b7bfbeabb7b7b6bbb1bbbebab63fbebb3131410141714131717140317171413141014171413171714031717141313131

private def G1 : List ℕ := [27, 47, 155, 239, 251, 415, 559, 703, 751, 767, 859, 1051, 1179, 1255, 1263, 1275, 1439, 1487, 1583, 1775, 1791, 1883, 2043]
private def G2 : List ℕ := [2279, 2287, 2299, 2463, 2511, 2727, 2751, 2799, 2815, 3099, 3227, 3303, 3311, 3323, 3487, 3535, 3611, 3631, 3751, 3775, 3823, 3839, 3931]
private def G3 : List ℕ := [4123, 4143, 4335, 4347, 4511, 4635, 4655, 4775, 4799, 4847, 4863, 5147, 5167, 5351, 5359, 5535, 5583, 5659, 5679, 5823, 5887, 6139]
private def G4 : List ℕ := [6171, 6191, 6383, 6395, 6703, 6823, 6847, 6895, 6911, 7163, 7195, 7323, 7407, 7419, 7583, 7707, 7727, 7871, 7919, 7935, 8027, 8187]

private lemma s13_cover :
    ∀ c ∈ ([27, 47, 155, 231, 239, 251, 415, 463, 539, 559, 679, 703, 751, 767, 859, 1019] : List ℕ),
      ∀ q < 8,
        (c + 1024 * q) % 4096 ∈ ([231, 463, 1019, 1703, 2203, 2587, 2907, 3119] : List ℕ) ∨
        (c + 1024 * q) ∈ ([539, 679, 1071, 1563, 1727, 2075, 2095, 2607, 3067, 4091, 4251, 4955, 5275, 5371, 5871, 5979, 6375, 6559, 6607, 7399, 7631, 7847] : List ℕ) ∨
        (c + 1024 * q) ∈ G1 ++ G2 ++ G3 ++ G4 := by
  decide +kernel

private def dropsAux (r : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _ => false
  | rem + 1, m, v, e, ep, p2, p3 =>
    if 0 < m ∧ ep < 20 ∧ p3 < p2 ∧ p2 * v + p3 * 100000 < p2 * 100000 + p3 * r then true
    else if v % 2 = 0 then
      dropsAux r rem (m + 1) (v / 2) (e + 1) e (p2 * 2) p3
    else
      dropsAux r rem (m + 1) (3 * v + 1) e e p2 (p3 * 3)

private def checkClass (mask c0 idx : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | count + 1, t =>
    (mask.testBit (idx * 128 + t) || dropsAux (c0 + 8192 * t) 35 0 (c0 + 8192 * t) 0 0 1 1) &&
    checkClass mask c0 idx count (t + 1)

private def checkGroups (mask : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | idx, c0 :: cs => checkClass mask c0 idx 128 0 && checkGroups mask (idx + 1) cs

private lemma filter_range_succ_even (r t : ℕ) :
    ((Finset.range (t + 1)).filter (fun i => collatzStep^[i] r % 2 = 0)).card =
      ((Finset.range t).filter (fun i => collatzStep^[i] r % 2 = 0)).card +
        if collatzStep^[t] r % 2 = 0 then 1 else 0 := by
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    intro hm
    rw [Finset.mem_filter, Finset.mem_range] at hm
    omega
  · simp

private lemma filter_range_succ_odd (r t : ℕ) :
    ((Finset.range (t + 1)).filter (fun i => collatzStep^[i] r % 2 = 1)).card =
      ((Finset.range t).filter (fun i => collatzStep^[i] r % 2 = 1)).card +
        if collatzStep^[t] r % 2 = 0 then 0 else 1 := by
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h1 h2
  · omega
  · rw [Finset.card_insert_of_notMem]
    intro hm
    rw [Finset.mem_filter, Finset.mem_range] at hm
    omega
  · simp
  · omega

private lemma dropsAux_sound (r : ℕ) : ∀ rem m v e ep p2 p3 o : ℕ,
    v = collatzStep^[m] r →
    e = ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card →
    o = ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 1)).card →
    (0 < m → ep = ((Finset.range (m - 1)).filter (fun i => collatzStep^[i] r % 2 = 0)).card) →
    p2 = 2 ^ e →
    p3 = 3 ^ o →
    dropsAux r rem m v e ep p2 p3 = true →
    ∃ m' : ℕ, m' ≤ m + rem ∧
      (∀ i < m', ((Finset.range i).filter (fun j => collatzStep^[j] r % 2 = 0)).card < 20) ∧
      3 ^ ((Finset.range m').filter (fun i => collatzStep^[i] r % 2 = 1)).card <
        2 ^ ((Finset.range m').filter (fun i => collatzStep^[i] r % 2 = 0)).card ∧
      2 ^ ((Finset.range m').filter (fun i => collatzStep^[i] r % 2 = 0)).card * collatzStep^[m'] r +
        3 ^ ((Finset.range m').filter (fun i => collatzStep^[i] r % 2 = 1)).card * 100000 <
      2 ^ ((Finset.range m').filter (fun i => collatzStep^[i] r % 2 = 0)).card * 100000 +
        3 ^ ((Finset.range m').filter (fun i => collatzStep^[i] r % 2 = 1)).card * r
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by cases h
  | rem + 1, m, v, e, ep, p2, p3, o, hv, he, ho, hep, hp2, hp3, h => by
    change (if 0 < m ∧ ep < 20 ∧ p3 < p2 ∧ p2 * v + p3 * 100000 < p2 * 100000 + p3 * r then true
      else if v % 2 = 0 then
        dropsAux r rem (m + 1) (v / 2) (e + 1) e (p2 * 2) p3
      else
        dropsAux r rem (m + 1) (3 * v + 1) e e p2 (p3 * 3)) = true at h
    split_ifs at h with hcond hev
    · refine ⟨m, Nat.le_add_right m (rem + 1), ?_, ?_, ?_⟩
      · intro i hi
        exact lt_of_le_of_lt (OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1.sv_mono r (by omega : i ≤ m - 1))
          (hep hcond.1 ▸ hcond.2.1)
      · exact ho ▸ he ▸ hp3 ▸ hp2 ▸ hcond.2.2.1
      · exact hv ▸ ho ▸ he ▸ hp3 ▸ hp2 ▸ hcond.2.2.2
    · have hv' : v / 2 = collatzStep^[m + 1] r := by
        rw [Function.iterate_succ_apply', ← hv]
        unfold collatzStep
        rw [if_pos (Nat.even_iff.mpr hev)]
      have he' : e + 1 = ((Finset.range (m + 1)).filter (fun i => collatzStep^[i] r % 2 = 0)).card := by
        rw [filter_range_succ_even, if_pos (hv ▸ hev), he]
      have ho' : o = ((Finset.range (m + 1)).filter (fun i => collatzStep^[i] r % 2 = 1)).card := by
        rw [filter_range_succ_odd, if_pos (hv ▸ hev), Nat.add_zero, ho]
      have hep' : 0 < m + 1 → e = ((Finset.range ((m + 1) - 1)).filter (fun i => collatzStep^[i] r % 2 = 0)).card := by
        intro _
        simpa using he
      have hp2' : p2 * 2 = 2 ^ (e + 1) := by rw [hp2, pow_succ]
      obtain ⟨m', hm', h1, h2, h3⟩ :=
        dropsAux_sound r rem (m + 1) (v / 2) (e + 1) e (p2 * 2) p3 o hv' he' ho' hep' hp2' hp3 h
      exact ⟨m', by omega, h1, h2, h3⟩
    · have hv' : 3 * v + 1 = collatzStep^[m + 1] r := by
        rw [Function.iterate_succ_apply', ← hv]
        unfold collatzStep
        rw [if_neg (by rw [Nat.even_iff]; exact hev)]
      have he' : e = ((Finset.range (m + 1)).filter (fun i => collatzStep^[i] r % 2 = 0)).card := by
        rw [filter_range_succ_even, if_neg (hv ▸ hev), Nat.add_zero, he]
      have ho' : o + 1 = ((Finset.range (m + 1)).filter (fun i => collatzStep^[i] r % 2 = 1)).card := by
        rw [filter_range_succ_odd, if_neg (hv ▸ hev), ho]
      have hep' : 0 < m + 1 → e = ((Finset.range ((m + 1) - 1)).filter (fun i => collatzStep^[i] r % 2 = 0)).card := by
        intro _
        simpa using he
      have hp3' : p3 * 3 = 3 ^ (o + 1) := by rw [hp3, pow_succ]
      obtain ⟨m', hm', h1, h2, h3⟩ :=
        dropsAux_sound r rem (m + 1) (3 * v + 1) e e p2 (p3 * 3) (o + 1) hv' he' ho' hep' hp2 hp3' h
      exact ⟨m', by omega, h1, h2, h3⟩

private lemma checkClass_sound (mask c0 idx : ℕ) : ∀ count t : ℕ,
    checkClass mask c0 idx count t = true →
    ∀ t' : ℕ, t ≤ t' → t' < t + count →
      mask.testBit (idx * 128 + t') = true ∨
        dropsAux (c0 + 8192 * t') 35 0 (c0 + 8192 * t') 0 0 1 1 = true
  | 0, _, _, _, ht1, ht2 => by omega
  | count + 1, t, hchk, t', ht1, ht2 => by
    change ((mask.testBit (idx * 128 + t) || dropsAux (c0 + 8192 * t) 35 0 (c0 + 8192 * t) 0 0 1 1) &&
      checkClass mask c0 idx count (t + 1)) = true at hchk
    rcases Bool.and_eq_true_iff.mp hchk with ⟨hhead, htail⟩
    rcases eq_or_lt_of_le ht1 with rfl | hgt
    · exact Bool.or_eq_true_iff.mp hhead
    · exact checkClass_sound mask c0 idx count (t + 1) htail t' (by omega) (by omega)

private lemma checkGroups_sound (mask : ℕ) : ∀ (idx : ℕ) (gs : List ℕ),
    checkGroups mask idx gs = true →
    ∀ x ∈ gs, ∀ t < 128,
      mask.testBit ((idx + gs.idxOf x) * 128 + t) = true ∨
        dropsAux (x + 8192 * t) 35 0 (x + 8192 * t) 0 0 1 1 = true
  | _, [], _, _, hx, _, _ => by cases hx
  | idx, c0 :: cs, hchk, x, hx, t, ht => by
    change (checkClass mask c0 idx 128 0 && checkGroups mask (idx + 1) cs) = true at hchk
    rcases Bool.and_eq_true_iff.mp hchk with ⟨hhead, htail⟩
    by_cases heq : c0 = x
    · subst heq
      rw [List.idxOf_cons_self, Nat.add_zero]
      exact checkClass_sound mask c0 idx 128 0 hhead t (Nat.zero_le _) ht
    · have hx' : x ∈ cs := (List.mem_cons.mp hx).resolve_left (Ne.symm heq)
      rw [List.idxOf_cons_ne _ heq, show idx + (cs.idxOf x + 1) = (idx + 1) + cs.idxOf x by omega]
      exact checkGroups_sound mask (idx + 1) cs htail x hx' t ht

private lemma groups_ok :
    checkGroups M1 0 G1 = true ∧ checkGroups M2 0 G2 = true ∧
    checkGroups M3 0 G3 = true ∧ checkGroups M4 0 G4 = true := by
  decide +kernel

private lemma solve_group {n k : ℕ} {b : ℕ → Bool} {o e c : ℕ → ℕ}
    {mask : ℕ} {gs : List ℕ}
    (hn : 100000 ≤ n)
    (hmem : n % 8192 ∈ gs)
    (hchk : checkGroups mask 0 gs = true)
    (hk : 2510 ≤ k) (ho : 971 ≤ o k) (he : 1539 ≤ e k)
    (hlow : 1054 * o k < 665 * e k) (hhigh : 306 * e k < 485 * o k)
    (ho0 : o 0 = 0) (he0 : e 0 = 0) (hc0 : c 0 = 0)
    (hcount : ∀ i < k, o (i + 1) = o i + (if b i then 1 else 0) ∧
      e (i + 1) = e i + (if b i then 0 else 1) ∧
      c (i + 1) = if b i then 3 * c i + 2 ^ e i else c i)
    (hInt : ∀ i ≤ k, let z := 3 ^ o i * n + c i
      2 ^ e i ∣ z ∧ n ≤ z / 2 ^ e i)
    (hParity : ∀ i < k, b i = decide (((3 ^ o i * n + c i) / 2 ^ e i) % 2 = 1))
    (h32 : (3 : ℕ) ^ o k < 2 ^ e k) (hbound : n ^ o k * 2 ^ e k ≤ (3 * n + 1) ^ o k)
    (hret : 2 ^ e k * n = 3 ^ o k * n + c k)
    (hh : ∀ (n' k' : ℕ) (b' : ℕ → Bool) (o' e' c' : ℕ → ℕ), 100000 ≤ n' →
      n' % 8192 ∈ gs →
      mask.testBit (gs.idxOf (n' % 8192) * 128 + n' / 8192 % 128) = true →
      2510 ≤ k' → 971 ≤ o' k' → 1539 ≤ e' k' →
      1054 * o' k' < 665 * e' k' → 306 * e' k' < 485 * o' k' →
      o' 0 = 0 → e' 0 = 0 → c' 0 = 0 →
      (∀ i < k', o' (i + 1) = o' i + (if b' i then 1 else 0) ∧
        e' (i + 1) = e' i + (if b' i then 0 else 1) ∧
        c' (i + 1) = if b' i then 3 * c' i + 2 ^ e' i else c' i) →
      (∀ i ≤ k', let z := 3 ^ o' i * n' + c' i
        2 ^ e' i ∣ z ∧ n' ≤ z / 2 ^ e' i) →
      (∀ i < k', b' i = decide (((3 ^ o' i * n' + c' i) / 2 ^ e' i) % 2 = 1)) →
      (3 : ℕ) ^ o' k' < 2 ^ e' k' → n' ^ o' k' * 2 ^ e' k' ≤ (3 * n' + 1) ^ o' k' →
      2 ^ e' k' * n' = 3 ^ o' k' * n' + c' k' → False) :
    False := by
  have ht : n / 8192 % 128 < 128 := Nat.mod_lt _ (by norm_num)
  have hres := checkGroups_sound mask 0 gs hchk (n % 8192) hmem (n / 8192 % 128) ht
  rw [Nat.zero_add] at hres
  rcases hres with hbit | hdrop
  · exact hh n k b o e c hn hmem hbit hk ho he hlow hhigh ho0 he0 hc0 hcount hInt hParity h32 hbound hret
  · have hb_eq : n % 8192 + 8192 * (n / 8192 % 128) = n % 1048576 := by
      have h1 : n % 1048576 % 8192 = n % 8192 := Nat.mod_mod_of_dvd n (by norm_num)
      have h2 : n % 1048576 / 8192 = n / 8192 % 128 := by
        rw [show (1048576 : ℕ) = 8192 * 128 by norm_num]
        exact Nat.mod_mul_right_div_self n 8192 128
      rw [← h1, ← h2, add_comm]
      exact Nat.div_add_mod (n % 1048576) 8192
    rw [hb_eq] at hdrop
    set r := n % 1048576
    obtain ⟨m', hm_le, hlt, hr_lt, hc_lt⟩ :=
      dropsAux_sound r 35 0 r 0 0 1 1 0 rfl (by simp) (by simp) (fun h => by omega) rfl rfl hdrop
    have hmod : n % 2 ^ 20 = r % 2 ^ 20 := by
      rw [show (2 : ℕ) ^ 20 = 1048576 by norm_num]
      exact (Nat.mod_mod n 1048576).symm
    have hpar := (OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1.sv_terras n r m' 20 hmod hlt).2
    have hlt_n := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1.sv_lin _ _ _ _ _ _ _ (OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1.sv_affine n r m' hpar) hc_lt hr_lt hn
    have hpre := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1.prefix_eq_collatz n k b o e c ho0 he0 hc0 hcount hInt hParity
    have hge := (hInt m' (by omega)).2
    rw [(hpre m' (by omega)).1] at hge
    omega

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4 n k b o e c hn h10 h12 h13 _ _ hk ho he hlow hhigh ho0 he0 hc0 hcount hInt hParity h32 hbound hret
  have h8192_eq : n % 8192 = n % 1024 + 1024 * (n / 1024 % 8) := by
    have ha : n % 8192 % 1024 = n % 1024 := Nat.mod_mod_of_dvd n (by norm_num)
    have hb : n % 8192 / 1024 = n / 1024 % 8 := by
      rw [show (8192 : ℕ) = 1024 * 8 by norm_num]
      exact Nat.mod_mul_right_div_self n 1024 8
    rw [← ha, ← hb, add_comm]
    exact (Nat.div_add_mod (n % 8192) 1024).symm
  have h12' : n % 8192 % 4096 ∉ ([231, 463, 1019, 1703, 2203, 2587, 2907, 3119] : List ℕ) := by
    rw [Nat.mod_mod_of_dvd n (by norm_num)]
    exact h12
  have hmem := ((s13_cover (n % 1024) h10 (n / 1024 % 8) (Nat.mod_lt _ (by norm_num))).resolve_left
    (by rw [← h8192_eq]; exact h12')).resolve_left (by rw [← h8192_eq]; exact h13)
  rw [← h8192_eq] at hmem
  simp only [List.mem_append] at hmem
  rcases hmem with ((m1 | m2) | m3) | m4
  · exact solve_group hn m1 groups_ok.1 hk ho he hlow hhigh ho0 he0 hc0 hcount hInt hParity h32 hbound hret h1
  · exact solve_group hn m2 groups_ok.2.1 hk ho he hlow hhigh ho0 he0 hc0 hcount hInt hParity h32 hbound hret h2
  · exact solve_group hn m3 groups_ok.2.2.1 hk ho he hlow hhigh ho0 he0 hc0 hcount hInt hParity h32 hbound hret h3
  · exact solve_group hn m4 groups_ok.2.2.2 hk ho he hlow hhigh ho0 he0 hc0 hcount hInt hParity h32 hbound hret h4

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
