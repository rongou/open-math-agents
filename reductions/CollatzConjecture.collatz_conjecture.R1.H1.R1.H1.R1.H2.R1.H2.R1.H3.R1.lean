import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
Reduction CollatzConjecture.collatz_conjecture.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1 of step H3 of CollatzConjecture.collatz_conjecture.R1.H1.R1.H1.R1.H2.R1.H2.R1
(87 surviving Collatz residue classes modulo 8192 = 2^13).

Lifts each class 7 bits to 11136 classes modulo 2^20 = 1048576, certifies 4863 classes
(43.67% eliminated) via Terras cylinder contradiction within 20 even steps,
and partitions the 6273 surviving classes across H1..H4 via Nat.testBit.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1

open CollatzConjecture

def H1 : Prop := ∀ n : ℕ, 10000 ≤ n →
  n % 8192 ∈ ([31, 47, 127, 155, 159, 251, 495, 603, 639, 991, 1055, 1151, 1179, 1183, 1275, 1487, 1519, 1627, 1663, 1743, 1903, 2175] : List ℕ) →
  (0xbb7b7b6bbb1bbbebab63fbebbb7bfbea2626262820282e28262e2e28062e2e28fdf5ddbdfdf55dbdbdb5dd8dddf5d5b1fffefffffffefefe7ffebffffffeefffb8a0989898a080a0b8a098b8b8a018b85c5c504c4c4c5040505c504c5c5c500c05c504c5c5c500c5c5c504c4c4c50405e2e28062e2e282626262820282e2826240505c504c5c5c500c5c5c504c4c4c50504c4c4c5040505c504c5c5c500c5c5c2e28262e2e28062e2e28262626282028ffffffddffffffdfffffffdfdfcfffd7bebab63fbebbb7bfbeabb7b7b6bbb1bbd7ffffffddffffffdfffffffdfdfcfff5c504c4c4c5040505c504c5c5c500c5c6f6f6d7763777d756c7f7d776f7f7d577bfbeabb7b7b6bbb1bbbebab63fbebbbb1bbbebab63fbebbb7bfbeabb7b7b6bb05c504c5c5c500c5c5c504c4c4c5040562e2e282626262820282e28262e2e2801bbbebab63fbebbb7bfbeabb7b7b6bbb6d7763777d756c7f7d776f7f7d576f6f : ℕ).testBit (([31, 47, 127, 155, 159, 251, 495, 603, 639, 991, 1055, 1151, 1179, 1183, 1275, 1487, 1519, 1627, 1663, 1743, 1903, 2175] : List ℕ).idxOf (n % 8192) * 128 + n / 8192 % 128) = true →
  (∀ t : ℕ, n ≤ collatzStep^[t] n) →
  (∀ B : ℕ, ∃ t : ℕ, B < collatzStep^[t] n) →
  (∀ k t : ℕ,
    ((Finset.range t).filter (fun i => collatzStep^[i] (n % 2 ^ k) % 2 = 0)).card ≤ k →
    2 ^ ((Finset.range t).filter (fun i => collatzStep^[i] (n % 2 ^ k) % 2 = 0)).card ≤
    3 ^ ((Finset.range t).filter (fun i => collatzStep^[i] (n % 2 ^ k) % 2 = 1)).card) →
  (∀ t : ℕ, 0 < t →
    let e := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card
    let o := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card
    306 * t < 791 * o ∧ 791 * e < 485 * t ∧ o ≤ e + 1) →
  False

def H2 : Prop := ∀ n : ℕ, 10000 ≤ n →
  n % 8192 ∈ ([2207, 2299, 2511, 2543, 2651, 2687, 2767, 2847, 2927, 3103, 3199, 3227, 3231, 3323, 3375, 3535, 3567, 3615, 3711, 3791, 3871, 3951] : List ℕ) →
  (0xc5c500c5c5c504c4c4c5040505c504c5c4c5040505c504c5c5c500c5c5c504c47d756c7f7d776f7f7d576f6f6d776377ffffffffffffffffffffffffffefffffc4c4c5040505c504c5c5c500c5c5c5046f6f6d7763777d756c7f7d776f7f7d57a0989898a080a0b8a098b8b8a018b8b8c5c5c500c5c5c504c4c4c5040505c5047bfbeabb7b7b6bbb1bbbebab63fbebbbfdfcfffd7ffffffddffffffdfffffffd6d7763777d756c7f7d776f7f7d576f6f7ffebffffffeeffffffefffffffefefeeefaead8fefaeedefefaaedededaeec64c4c4c5040505c504c5c5c500c5c5c506262820282e28262e2e28062e2e28262e2e28062e2e282626262820282e28262c6eefaead8fefaeedefefaaedededaee098b8b8a018b8b8a0989898a080a0b8ac504c5c5c500c5c5c504c4c4c50405050b8a098b8b8a018b8b8a0989898a080a2820282e28262e2e28062e2e28262626fdfcfffd7ffffffddffffffdfffffffd : ℕ).testBit (([2207, 2299, 2511, 2543, 2651, 2687, 2767, 2847, 2927, 3103, 3199, 3227, 3231, 3323, 3375, 3535, 3567, 3615, 3711, 3791, 3871, 3951] : List ℕ).idxOf (n % 8192) * 128 + n / 8192 % 128) = true →
  (∀ t : ℕ, n ≤ collatzStep^[t] n) →
  (∀ B : ℕ, ∃ t : ℕ, B < collatzStep^[t] n) →
  (∀ k t : ℕ,
    ((Finset.range t).filter (fun i => collatzStep^[i] (n % 2 ^ k) % 2 = 0)).card ≤ k →
    2 ^ ((Finset.range t).filter (fun i => collatzStep^[i] (n % 2 ^ k) % 2 = 0)).card ≤
    3 ^ ((Finset.range t).filter (fun i => collatzStep^[i] (n % 2 ^ k) % 2 = 1)).card) →
  (∀ t : ℕ, 0 < t →
    let e := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card
    let o := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card
    306 * t < 791 * o ∧ 791 * e < 485 * t ∧ o ≤ e + 1) →
  False

def H3 : Prop := ∀ n : ℕ, 10000 ≤ n →
  n % 8192 ∈ ([4127, 4143, 4255, 4347, 4399, 4591, 4639, 4699, 4735, 4815, 4895, 5087, 5151, 5167, 5247, 5279, 5423, 5583, 5663, 5759, 5839, 5999] : List ℕ) →
  (0xf7f7d576f6f6d7763777d756c7f7d776c5c5c504c4c4c5040505c504c5c5c500d5b1fdf5ddbdfdf55dbdbdb5dd8dddf5b8a018b8b8a0989898a080a0b8a098b8daeec6eefaead8fefaeedefefaaedede98a080a0b8a098b8b8a018b8b8a09898ededaeec6eefaead8fefaeedefefaaedd7763777d756c7f7d776f7f7d576f6f613171714031717141313131410141714b6bbb1bbbebab63fbebbb7bfbeabb7b7b8b8a018b8b8a0989898a080a0b8a098500c5c5c504c4c4c5040505c504c5c5c5040505c504c5c5c500c5c5c504c4c4cb7b6bbb1bbbebab63fbebbb7bfbeabb7aeedefefaaedededaeec6eefaead8fef89898a080a0b8a098b8b8a018b8b8a09ffd7ffffffddffffffdfffffffdfdfcf8b8b8a018b8b8a0989898a080a0b8a09fefefe7ffebffffffeeffffffeffffffffeeffffffefffffffefefe7ffebffff098b8b8a018b8b8a0989898a080a0b8a41714131717140317171413131314101 : ℕ).testBit (([4127, 4143, 4255, 4347, 4399, 4591, 4639, 4699, 4735, 4815, 4895, 5087, 5151, 5167, 5247, 5279, 5423, 5583, 5663, 5759, 5839, 5999] : List ℕ).idxOf (n % 8192) * 128 + n / 8192 % 128) = true →
  (∀ t : ℕ, n ≤ collatzStep^[t] n) →
  (∀ B : ℕ, ∃ t : ℕ, B < collatzStep^[t] n) →
  (∀ k t : ℕ,
    ((Finset.range t).filter (fun i => collatzStep^[i] (n % 2 ^ k) % 2 = 0)).card ≤ k →
    2 ^ ((Finset.range t).filter (fun i => collatzStep^[i] (n % 2 ^ k) % 2 = 0)).card ≤
    3 ^ ((Finset.range t).filter (fun i => collatzStep^[i] (n % 2 ^ k) % 2 = 1)).card) →
  (∀ t : ℕ, 0 < t →
    let e := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card
    let o := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card
    306 * t < 791 * o ∧ 791 * e < 485 * t ∧ o ≤ e + 1) →
  False

def H4 : Prop := ∀ n : ℕ, 10000 ≤ n →
  n % 8192 ∈ ([6111, 6175, 6191, 6271, 6303, 6395, 6639, 6783, 6863, 6943, 7135, 7199, 7295, 7323, 7327, 7419, 7471, 7663, 7711, 7807, 7887] : List ℕ) →
  (0xffffffdfffffffdfdfcfffd7ffffffddebffffffeeffffffefffffffefefe7fffefaaedededaeec6eefaead8fefaeede41014171413171714031717141313131eefaead8fefaeedefefaaedededaeec60989898a080a0b8a098b8b8a018b8b8afbeabb7b7b6bbb1bbbebab63fbebbb7b417141317171403171714131313141015dbdbdb5dd8dddf5d5b1fdf5ddbdfdf562e2e28062e2e282626262820282e282141014171413171714031717141313137d576f6f6d7763777d756c7f7d776f7f7d756c7f7d776f7f7d576f6f6d7763778262e2e28062e2e282626262820282e2eec6eefaead8fefaeedefefaaedededa76f6f6d7763777d756c7f7d776f7f7d5feffffffffffffffffffffffffffffff8a080a0b8a098b8b8a018b8b8a09898931314101417141317171403171714131282626262820282e28262e2e28062e2e71714031717141313131410141714131 : ℕ).testBit (([6111, 6175, 6191, 6271, 6303, 6395, 6639, 6783, 6863, 6943, 7135, 7199, 7295, 7323, 7327, 7419, 7471, 7663, 7711, 7807, 7887] : List ℕ).idxOf (n % 8192) * 128 + n / 8192 % 128) = true →
  (∀ t : ℕ, n ≤ collatzStep^[t] n) →
  (∀ B : ℕ, ∃ t : ℕ, B < collatzStep^[t] n) →
  (∀ k t : ℕ,
    ((Finset.range t).filter (fun i => collatzStep^[i] (n % 2 ^ k) % 2 = 0)).card ≤ k →
    2 ^ ((Finset.range t).filter (fun i => collatzStep^[i] (n % 2 ^ k) % 2 = 0)).card ≤
    3 ^ ((Finset.range t).filter (fun i => collatzStep^[i] (n % 2 ^ k) % 2 = 1)).card) →
  (∀ t : ℕ, 0 < t →
    let e := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card
    let o := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card
    306 * t < 791 * o ∧ 791 * e < 485 * t ∧ o ≤ e + 1) →
  False

section Helpers

private def M1 : ℕ := 0xbb7b7b6bbb1bbbebab63fbebbb7bfbea2626262820282e28262e2e28062e2e28fdf5ddbdfdf55dbdbdb5dd8dddf5d5b1fffefffffffefefe7ffebffffffeefffb8a0989898a080a0b8a098b8b8a018b85c5c504c4c4c5040505c504c5c5c500c05c504c5c5c500c5c5c504c4c4c50405e2e28062e2e282626262820282e2826240505c504c5c5c500c5c5c504c4c4c50504c4c4c5040505c504c5c5c500c5c5c2e28262e2e28062e2e28262626282028ffffffddffffffdfffffffdfdfcfffd7bebab63fbebbb7bfbeabb7b7b6bbb1bbd7ffffffddffffffdfffffffdfdfcfff5c504c4c4c5040505c504c5c5c500c5c6f6f6d7763777d756c7f7d776f7f7d577bfbeabb7b7b6bbb1bbbebab63fbebbbb1bbbebab63fbebbb7bfbeabb7b7b6bb05c504c5c5c500c5c5c504c4c4c5040562e2e282626262820282e28262e2e2801bbbebab63fbebbb7bfbeabb7b7b6bbb6d7763777d756c7f7d776f7f7d576f6f
private def M2 : ℕ := 0xc5c500c5c5c504c4c4c5040505c504c5c4c5040505c504c5c5c500c5c5c504c47d756c7f7d776f7f7d576f6f6d776377ffffffffffffffffffffffffffefffffc4c4c5040505c504c5c5c500c5c5c5046f6f6d7763777d756c7f7d776f7f7d57a0989898a080a0b8a098b8b8a018b8b8c5c5c500c5c5c504c4c4c5040505c5047bfbeabb7b7b6bbb1bbbebab63fbebbbfdfcfffd7ffffffddffffffdfffffffd6d7763777d756c7f7d776f7f7d576f6f7ffebffffffeeffffffefffffffefefeeefaead8fefaeedefefaaedededaeec64c4c4c5040505c504c5c5c500c5c5c506262820282e28262e2e28062e2e28262e2e28062e2e282626262820282e28262c6eefaead8fefaeedefefaaedededaee098b8b8a018b8b8a0989898a080a0b8ac504c5c5c500c5c5c504c4c4c50405050b8a098b8b8a018b8b8a0989898a080a2820282e28262e2e28062e2e28262626fdfcfffd7ffffffddffffffdfffffffd
private def M3 : ℕ := 0xf7f7d576f6f6d7763777d756c7f7d776c5c5c504c4c4c5040505c504c5c5c500d5b1fdf5ddbdfdf55dbdbdb5dd8dddf5b8a018b8b8a0989898a080a0b8a098b8daeec6eefaead8fefaeedefefaaedede98a080a0b8a098b8b8a018b8b8a09898ededaeec6eefaead8fefaeedefefaaedd7763777d756c7f7d776f7f7d576f6f613171714031717141313131410141714b6bbb1bbbebab63fbebbb7bfbeabb7b7b8b8a018b8b8a0989898a080a0b8a098500c5c5c504c4c4c5040505c504c5c5c5040505c504c5c5c500c5c5c504c4c4cb7b6bbb1bbbebab63fbebbb7bfbeabb7aeedefefaaedededaeec6eefaead8fef89898a080a0b8a098b8b8a018b8b8a09ffd7ffffffddffffffdfffffffdfdfcf8b8b8a018b8b8a0989898a080a0b8a09fefefe7ffebffffffeeffffffeffffffffeeffffffefffffffefefe7ffebffff098b8b8a018b8b8a0989898a080a0b8a41714131717140317171413131314101
private def M4 : ℕ := 0xffffffdfffffffdfdfcfffd7ffffffddebffffffeeffffffefffffffefefe7fffefaaedededaeec6eefaead8fefaeede41014171413171714031717141313131eefaead8fefaeedefefaaedededaeec60989898a080a0b8a098b8b8a018b8b8afbeabb7b7b6bbb1bbbebab63fbebbb7b417141317171403171714131313141015dbdbdb5dd8dddf5d5b1fdf5ddbdfdf562e2e28062e2e282626262820282e282141014171413171714031717141313137d576f6f6d7763777d756c7f7d776f7f7d756c7f7d776f7f7d576f6f6d7763778262e2e28062e2e282626262820282e2eec6eefaead8fefaeedefefaaedededa76f6f6d7763777d756c7f7d776f7f7d5feffffffffffffffffffffffffffffff8a080a0b8a098b8b8a018b8b8a09898931314101417141317171403171714131282626262820282e28262e2e28062e2e71714031717141313131410141714131

private def G1 : List ℕ := [31, 47, 127, 155, 159, 251, 495, 603, 639, 991, 1055, 1151, 1179, 1183, 1275, 1487, 1519, 1627, 1663, 1743, 1903, 2175]
private def G2 : List ℕ := [2207, 2299, 2511, 2543, 2651, 2687, 2767, 2847, 2927, 3103, 3199, 3227, 3231, 3323, 3375, 3535, 3567, 3615, 3711, 3791, 3871, 3951]
private def G3 : List ℕ := [4127, 4143, 4255, 4347, 4399, 4591, 4639, 4699, 4735, 4815, 4895, 5087, 5151, 5167, 5247, 5279, 5423, 5583, 5663, 5759, 5839, 5999]
private def G4 : List ℕ := [6111, 6175, 6191, 6271, 6303, 6395, 6639, 6783, 6863, 6943, 7135, 7199, 7295, 7323, 7327, 7419, 7471, 7663, 7711, 7807, 7887]

private lemma s13_cover :
    ∀ c ∈ ([31, 47, 127, 155, 159, 251, 303, 463, 495, 543, 603, 639, 719, 799, 879, 991] : List ℕ),
      ∀ q < 8, (c + 1024 * q) ∈ ([303, 463, 543, 719, 799, 879, 1071, 1327, 1567, 1823, 2015, 2079, 2095, 2203, 2351, 2591, 3039, 3119, 3675, 4063, 4223, 4251, 4559, 4975, 5275, 5371, 5615, 5723, 5919, 6299, 6447, 6607, 6687, 6747, 7023, 7215, 7631, 7771, 7967, 8047, 8159] : List ℕ) ∨
        (c + 1024 * q) ∈ G1 ++ G2 ++ G3 ++ G4 := by
  decide +kernel

private def cylDropsAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => false
  | rem + 1, t, v, e, p2, p3 =>
    if e ≤ 20 ∧ p3 < p2 then true
    else if v % 2 = 0 then
      cylDropsAux rem (t + 1) (v / 2) (e + 1) (p2 * 2) p3
    else
      cylDropsAux rem (t + 1) (3 * v + 1) e p2 (p3 * 3)

private def checkClass (mask c0 idx : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | count + 1, t =>
    (mask.testBit (idx * 128 + t) || cylDropsAux 36 0 (c0 + 8192 * t) 0 1 1) &&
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

private lemma cylDropsAux_sound (r : ℕ) : ∀ rem t v e o p2 p3 : ℕ,
    v = collatzStep^[t] r →
    e = ((Finset.range t).filter (fun i => collatzStep^[i] r % 2 = 0)).card →
    o = ((Finset.range t).filter (fun i => collatzStep^[i] r % 2 = 1)).card →
    p2 = 2 ^ e →
    p3 = 3 ^ o →
    cylDropsAux rem t v e p2 p3 = true →
    ∃ t' : ℕ,
      ((Finset.range t').filter (fun i => collatzStep^[i] r % 2 = 0)).card ≤ 20 ∧
      3 ^ ((Finset.range t').filter (fun i => collatzStep^[i] r % 2 = 1)).card <
        2 ^ ((Finset.range t').filter (fun i => collatzStep^[i] r % 2 = 0)).card
  | 0, _, _, _, _, _, _, _, _, _, _, _, h => by cases h
  | rem + 1, t, v, e, o, p2, p3, hv, he, ho, hp2, hp3, h => by
    change (if e ≤ 20 ∧ p3 < p2 then true
      else if v % 2 = 0 then
        cylDropsAux rem (t + 1) (v / 2) (e + 1) (p2 * 2) p3
      else
        cylDropsAux rem (t + 1) (3 * v + 1) e p2 (p3 * 3)) = true at h
    split_ifs at h with hcond hev
    · exact ⟨t, he ▸ hcond.1, ho ▸ he ▸ hp3 ▸ hp2 ▸ hcond.2⟩
    · have hv' : v / 2 = collatzStep^[t + 1] r := by
        rw [Function.iterate_succ_apply', ← hv]
        unfold collatzStep
        rw [if_pos (Nat.even_iff.mpr hev)]
      have he' : e + 1 = ((Finset.range (t + 1)).filter (fun i => collatzStep^[i] r % 2 = 0)).card := by
        rw [filter_range_succ_even, if_pos (hv ▸ hev), he]
      have ho' : o = ((Finset.range (t + 1)).filter (fun i => collatzStep^[i] r % 2 = 1)).card := by
        rw [filter_range_succ_odd, if_pos (hv ▸ hev), Nat.add_zero, ho]
      have hp2' : p2 * 2 = 2 ^ (e + 1) := by rw [hp2, pow_succ]
      exact cylDropsAux_sound r rem (t + 1) (v / 2) (e + 1) o (p2 * 2) p3 hv' he' ho' hp2' hp3 h
    · have hv' : 3 * v + 1 = collatzStep^[t + 1] r := by
        rw [Function.iterate_succ_apply', ← hv]
        unfold collatzStep
        rw [if_neg (by rw [Nat.even_iff]; exact hev)]
      have he' : e = ((Finset.range (t + 1)).filter (fun i => collatzStep^[i] r % 2 = 0)).card := by
        rw [filter_range_succ_even, if_neg (hv ▸ hev), Nat.add_zero, he]
      have ho' : o + 1 = ((Finset.range (t + 1)).filter (fun i => collatzStep^[i] r % 2 = 1)).card := by
        rw [filter_range_succ_odd, if_neg (hv ▸ hev), ho]
      have hp3' : p3 * 3 = 3 ^ (o + 1) := by rw [hp3, pow_succ]
      exact cylDropsAux_sound r rem (t + 1) (3 * v + 1) e (o + 1) p2 (p3 * 3) hv' he' ho' hp2 hp3' h

private lemma checkClass_sound (mask c0 idx : ℕ) : ∀ count t : ℕ,
    checkClass mask c0 idx count t = true →
    ∀ t' : ℕ, t ≤ t' → t' < t + count →
      mask.testBit (idx * 128 + t') = true ∨
        cylDropsAux 36 0 (c0 + 8192 * t') 0 1 1 = true
  | 0, _, _, _, ht1, ht2 => by omega
  | count + 1, t, hchk, t', ht1, ht2 => by
    change ((mask.testBit (idx * 128 + t) || cylDropsAux 36 0 (c0 + 8192 * t) 0 1 1) &&
      checkClass mask c0 idx count (t + 1)) = true at hchk
    rcases Bool.and_eq_true_iff.mp hchk with ⟨hhead, htail⟩
    rcases eq_or_lt_of_le ht1 with rfl | hgt
    · exact Bool.or_eq_true_iff.mp hhead
    · exact checkClass_sound mask c0 idx count (t + 1) htail t' (by omega) (by omega)

private lemma checkGroups_sound (mask : ℕ) : ∀ (idx : ℕ) (gs : List ℕ),
    checkGroups mask idx gs = true →
    ∀ x ∈ gs, ∀ t < 128,
      mask.testBit ((idx + gs.idxOf x) * 128 + t) = true ∨
        cylDropsAux 36 0 (x + 8192 * t) 0 1 1 = true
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

private lemma solve_group {n mask : ℕ} {gs : List ℕ}
    (hn : 10000 ≤ n)
    (hmem : n % 8192 ∈ gs)
    (hchk : checkGroups mask 0 gs = true)
    (hmin : ∀ t : ℕ, n ≤ collatzStep^[t] n)
    (hunb : ∀ B : ℕ, ∃ t : ℕ, B < collatzStep^[t] n)
    (hcyl : ∀ k t : ℕ,
      ((Finset.range t).filter (fun i => collatzStep^[i] (n % 2 ^ k) % 2 = 0)).card ≤ k →
      2 ^ ((Finset.range t).filter (fun i => collatzStep^[i] (n % 2 ^ k) % 2 = 0)).card ≤
      3 ^ ((Finset.range t).filter (fun i => collatzStep^[i] (n % 2 ^ k) % 2 = 1)).card)
    (hlin : ∀ t : ℕ, 0 < t →
      let e := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      306 * t < 791 * o ∧ 791 * e < 485 * t ∧ o ≤ e + 1)
    (hh : ∀ n' : ℕ, 10000 ≤ n' → n' % 8192 ∈ gs →
      mask.testBit (gs.idxOf (n' % 8192) * 128 + n' / 8192 % 128) = true →
      (∀ t : ℕ, n' ≤ collatzStep^[t] n') →
      (∀ B : ℕ, ∃ t : ℕ, B < collatzStep^[t] n') →
      (∀ k t : ℕ,
        ((Finset.range t).filter (fun i => collatzStep^[i] (n' % 2 ^ k) % 2 = 0)).card ≤ k →
        2 ^ ((Finset.range t).filter (fun i => collatzStep^[i] (n' % 2 ^ k) % 2 = 0)).card ≤
        3 ^ ((Finset.range t).filter (fun i => collatzStep^[i] (n' % 2 ^ k) % 2 = 1)).card) →
      (∀ t : ℕ, 0 < t →
        let e := ((Finset.range t).filter (fun i => collatzStep^[i] n' % 2 = 0)).card
        let o := ((Finset.range t).filter (fun i => collatzStep^[i] n' % 2 = 1)).card
        306 * t < 791 * o ∧ 791 * e < 485 * t ∧ o ≤ e + 1) →
      False) :
    False := by
  have ht : n / 8192 % 128 < 128 := Nat.mod_lt _ (by norm_num)
  have hres := checkGroups_sound mask 0 gs hchk (n % 8192) hmem (n / 8192 % 128) ht
  rw [Nat.zero_add] at hres
  rcases hres with hbit | hdrop
  · exact hh n hn hmem hbit hmin hunb hcyl hlin
  · have hb_eq : n % 8192 + 8192 * (n / 8192 % 128) = n % 2 ^ 20 := by
      have hpow : (2 : ℕ) ^ 20 = 1048576 := by norm_num
      rw [hpow]
      have h1 : n % 1048576 % 8192 = n % 8192 := Nat.mod_mod_of_dvd n (by norm_num)
      have h2 : n % 1048576 / 8192 = n / 8192 % 128 := by
        rw [show (1048576 : ℕ) = 8192 * 128 by norm_num]
        exact Nat.mod_mul_right_div_self n 8192 128
      rw [← h1, ← h2, add_comm]
      exact Nat.div_add_mod (n % 1048576) 8192
    rw [hb_eq] at hdrop
    obtain ⟨t', he, hlt⟩ := cylDropsAux_sound (n % 2 ^ 20) 36 0 (n % 2 ^ 20) 0 0 1 1
      rfl (by simp) (by simp) rfl rfl hdrop
    exact absurd (hcyl 20 t' he) (not_le.mpr hlt)

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 n hn h10 h13 _ _ hmin hunb hcyl hlin
  have h8192_eq : n % 8192 = n % 1024 + 1024 * (n / 1024 % 8) := by
    have ha : n % 8192 % 1024 = n % 1024 := Nat.mod_mod_of_dvd n (by norm_num)
    have hb : n % 8192 / 1024 = n / 1024 % 8 := by
      rw [show (8192 : ℕ) = 1024 * 8 by norm_num]
      exact Nat.mod_mul_right_div_self n 1024 8
    rw [← ha, ← hb, add_comm]
    exact (Nat.div_add_mod (n % 8192) 1024).symm
  have hmem := (s13_cover (n % 1024) h10 (n / 1024 % 8) (Nat.mod_lt _ (by norm_num))).resolve_left
    (by rw [← h8192_eq]; exact h13)
  rw [← h8192_eq] at hmem
  simp only [List.mem_append] at hmem
  rcases hmem with ((m1 | m2) | m3) | m4
  · exact solve_group hn m1 groups_ok.1 hmin hunb hcyl hlin h1
  · exact solve_group hn m2 groups_ok.2.1 hmin hunb hcyl hlin h2
  · exact solve_group hn m3 groups_ok.2.2.1 hmin hunb hcyl hlin h3
  · exact solve_group hn m4 groups_ok.2.2.2 hmin hunb hcyl hlin h4

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
