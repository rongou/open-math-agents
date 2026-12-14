import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
Reduction CollatzConjecture.collatz_conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1 of step
CollatzConjecture.collatz_conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.

The 87 surviving classes modulo 8192 in `H3` (`G3` minus `X3`) lift to 11136 classes modulo
`2 ^ 20 = 1048576`. Kernel verification via `affLoop` + `sv_terras`/`sv_affine`/`sv_lin` proves
that every `n ≥ 10000000000` in `4863` of these `11136` classes (`43.67%`
of the mod-8192 classes, subsuming all parent mod-32768/65536 exclusions plus further lifts)
descends strictly below `n` within `35 ≤ 492531` steps, contradicting the non-descent hypothesis.
The remaining `6273` classes are packed into four `Nat.testBit` bitmasks `H1..H4`.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1

open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∃ M : ℕ, 10000000000 ≤ M ∧
    ∀ n t : ℕ, M ≤ n → n % 8192 ∈ ([31, 47, 127, 155, 159, 251, 495, 603, 639, 991, 1055, 1151, 1179, 1183, 1275, 1487, 1519, 1627, 1663, 1743, 1903, 2175] : List ℕ) →
      Nat.testBit 0xbb7b7b6bbb1bbbebab63fbebbb7bfbea2626262820282e28262e2e28062e2e28fdf5ddbdfdf55dbdbdb5dd8dddf5d5b1fffefffffffefefe7ffebffffffeefffb8a0989898a080a0b8a098b8b8a018b85c5c504c4c4c5040505c504c5c5c500c05c504c5c5c500c5c5c504c4c4c50405e2e28062e2e282626262820282e2826240505c504c5c5c500c5c5c504c4c4c50504c4c4c5040505c504c5c5c500c5c5c2e28262e2e28062e2e28262626282028ffffffddffffffdfffffffdfdfcfffd7bebab63fbebbb7bfbeabb7b7b6bbb1bbd7ffffffddffffffdfffffffdfdfcfff5c504c4c4c5040505c504c5c5c500c5c6f6f6d7763777d756c7f7d776f7f7d577bfbeabb7b7b6bbb1bbbebab63fbebbbb1bbbebab63fbebbb7bfbeabb7b7b6bb05c504c5c5c500c5c5c504c4c4c5040562e2e282626262820282e28262e2e2801bbbebab63fbebbb7bfbeabb7b7b6bbb6d7763777d756c7f7d776f7f7d576f6f (128 * ([31, 47, 127, 155, 159, 251, 495, 603, 639, 991, 1055, 1151, 1179, 1183, 1275, 1487, 1519, 1627, 1663, 1743, 1903, 2175] : List ℕ).idxOf (n % 8192) + n % 1048576 / 8192) = true →
      (∀ s ≤ t, n ≤ collatzStep^[s] n) →
      let e := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      190537 ≤ o → 301994 ≤ e → 492531 ≤ t →
      176251 * o < 111202 * e → 79335 * e < 125743 * o →
      3 ^ o < 2 ^ e → 2 ^ e * n ^ o ≤ (3 * n + 1) ^ o → False

def H2 : Prop :=
  ∃ M : ℕ, 10000000000 ≤ M ∧
    ∀ n t : ℕ, M ≤ n → n % 8192 ∈ ([2207, 2299, 2511, 2543, 2651, 2687, 2767, 2847, 2927, 3103, 3199, 3227, 3231, 3323, 3375, 3535, 3567, 3615, 3711, 3791, 3871, 3951] : List ℕ) →
      Nat.testBit 0xc5c500c5c5c504c4c4c5040505c504c5c4c5040505c504c5c5c500c5c5c504c47d756c7f7d776f7f7d576f6f6d776377ffffffffffffffffffffffffffefffffc4c4c5040505c504c5c5c500c5c5c5046f6f6d7763777d756c7f7d776f7f7d57a0989898a080a0b8a098b8b8a018b8b8c5c5c500c5c5c504c4c4c5040505c5047bfbeabb7b7b6bbb1bbbebab63fbebbbfdfcfffd7ffffffddffffffdfffffffd6d7763777d756c7f7d776f7f7d576f6f7ffebffffffeeffffffefffffffefefeeefaead8fefaeedefefaaedededaeec64c4c4c5040505c504c5c5c500c5c5c506262820282e28262e2e28062e2e28262e2e28062e2e282626262820282e28262c6eefaead8fefaeedefefaaedededaee098b8b8a018b8b8a0989898a080a0b8ac504c5c5c500c5c5c504c4c4c50405050b8a098b8b8a018b8b8a0989898a080a2820282e28262e2e28062e2e28262626fdfcfffd7ffffffddffffffdfffffffd (128 * ([2207, 2299, 2511, 2543, 2651, 2687, 2767, 2847, 2927, 3103, 3199, 3227, 3231, 3323, 3375, 3535, 3567, 3615, 3711, 3791, 3871, 3951] : List ℕ).idxOf (n % 8192) + n % 1048576 / 8192) = true →
      (∀ s ≤ t, n ≤ collatzStep^[s] n) →
      let e := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      190537 ≤ o → 301994 ≤ e → 492531 ≤ t →
      176251 * o < 111202 * e → 79335 * e < 125743 * o →
      3 ^ o < 2 ^ e → 2 ^ e * n ^ o ≤ (3 * n + 1) ^ o → False

def H3 : Prop :=
  ∃ M : ℕ, 10000000000 ≤ M ∧
    ∀ n t : ℕ, M ≤ n → n % 8192 ∈ ([4127, 4143, 4255, 4347, 4399, 4591, 4639, 4699, 4735, 4815, 4895, 5087, 5151, 5167, 5247, 5279, 5423, 5583, 5663, 5759, 5839, 5999] : List ℕ) →
      Nat.testBit 0xf7f7d576f6f6d7763777d756c7f7d776c5c5c504c4c4c5040505c504c5c5c500d5b1fdf5ddbdfdf55dbdbdb5dd8dddf5b8a018b8b8a0989898a080a0b8a098b8daeec6eefaead8fefaeedefefaaedede98a080a0b8a098b8b8a018b8b8a09898ededaeec6eefaead8fefaeedefefaaedd7763777d756c7f7d776f7f7d576f6f613171714031717141313131410141714b6bbb1bbbebab63fbebbb7bfbeabb7b7b8b8a018b8b8a0989898a080a0b8a098500c5c5c504c4c4c5040505c504c5c5c5040505c504c5c5c500c5c5c504c4c4cb7b6bbb1bbbebab63fbebbb7bfbeabb7aeedefefaaedededaeec6eefaead8fef89898a080a0b8a098b8b8a018b8b8a09ffd7ffffffddffffffdfffffffdfdfcf8b8b8a018b8b8a0989898a080a0b8a09fefefe7ffebffffffeeffffffeffffffffeeffffffefffffffefefe7ffebffff098b8b8a018b8b8a0989898a080a0b8a41714131717140317171413131314101 (128 * ([4127, 4143, 4255, 4347, 4399, 4591, 4639, 4699, 4735, 4815, 4895, 5087, 5151, 5167, 5247, 5279, 5423, 5583, 5663, 5759, 5839, 5999] : List ℕ).idxOf (n % 8192) + n % 1048576 / 8192) = true →
      (∀ s ≤ t, n ≤ collatzStep^[s] n) →
      let e := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      190537 ≤ o → 301994 ≤ e → 492531 ≤ t →
      176251 * o < 111202 * e → 79335 * e < 125743 * o →
      3 ^ o < 2 ^ e → 2 ^ e * n ^ o ≤ (3 * n + 1) ^ o → False

def H4 : Prop :=
  ∃ M : ℕ, 10000000000 ≤ M ∧
    ∀ n t : ℕ, M ≤ n → n % 8192 ∈ ([6111, 6175, 6191, 6271, 6303, 6395, 6639, 6783, 6863, 6943, 7135, 7199, 7295, 7323, 7327, 7419, 7471, 7663, 7711, 7807, 7887] : List ℕ) →
      Nat.testBit 0xffffffdfffffffdfdfcfffd7ffffffddebffffffeeffffffefffffffefefe7fffefaaedededaeec6eefaead8fefaeede41014171413171714031717141313131eefaead8fefaeedefefaaedededaeec60989898a080a0b8a098b8b8a018b8b8afbeabb7b7b6bbb1bbbebab63fbebbb7b417141317171403171714131313141015dbdbdb5dd8dddf5d5b1fdf5ddbdfdf562e2e28062e2e282626262820282e282141014171413171714031717141313137d576f6f6d7763777d756c7f7d776f7f7d756c7f7d776f7f7d576f6f6d7763778262e2e28062e2e282626262820282e2eec6eefaead8fefaeedefefaaedededa76f6f6d7763777d756c7f7d776f7f7d5feffffffffffffffffffffffffffffff8a080a0b8a098b8b8a018b8b8a09898931314101417141317171403171714131282626262820282e28262e2e28062e2e71714031717141313131410141714131 (128 * ([6111, 6175, 6191, 6271, 6303, 6395, 6639, 6783, 6863, 6943, 7135, 7199, 7295, 7323, 7327, 7419, 7471, 7663, 7711, 7807, 7887] : List ℕ).idxOf (n % 8192) + n % 1048576 / 8192) = true →
      (∀ s ≤ t, n ≤ collatzStep^[s] n) →
      let e := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      190537 ≤ o → 301994 ≤ e → 492531 ≤ t →
      176251 * o < 111202 * e → 79335 * e < 125743 * o →
      3 ^ o < 2 ^ e → 2 ^ e * n ^ o ≤ (3 * n + 1) ^ o → False

section Helpers

private def G3 : List ℕ := [31, 47, 127, 155, 159, 251, 303, 463, 495, 543, 603, 639, 719, 799, 879, 991]
private def X3 : List ℕ := [303, 463, 543, 719, 799, 879, 1071, 1327, 1567, 1823, 2015, 2079, 2095, 2203, 2351, 2591, 3039, 3119, 3675, 4063, 4223, 4251, 4559, 4975, 5275, 5371, 5615, 5723, 5919, 6299, 6447, 6607, 6687, 6747, 7023, 7215, 7631, 7771, 7967, 8047, 8159]
private def B1 : List ℕ := [31, 47, 127, 155, 159, 251, 495, 603, 639, 991, 1055, 1151, 1179, 1183, 1275, 1487, 1519, 1627, 1663, 1743, 1903, 2175]
private def B2 : List ℕ := [2207, 2299, 2511, 2543, 2651, 2687, 2767, 2847, 2927, 3103, 3199, 3227, 3231, 3323, 3375, 3535, 3567, 3615, 3711, 3791, 3871, 3951]
private def B3 : List ℕ := [4127, 4143, 4255, 4347, 4399, 4591, 4639, 4699, 4735, 4815, 4895, 5087, 5151, 5167, 5247, 5279, 5423, 5583, 5663, 5759, 5839, 5999]
private def B4 : List ℕ := [6111, 6175, 6191, 6271, 6303, 6395, 6639, 6783, 6863, 6943, 7135, 7199, 7295, 7323, 7327, 7419, 7471, 7663, 7711, 7807, 7887]

private def m1 : ℕ := 0xbb7b7b6bbb1bbbebab63fbebbb7bfbea2626262820282e28262e2e28062e2e28fdf5ddbdfdf55dbdbdb5dd8dddf5d5b1fffefffffffefefe7ffebffffffeefffb8a0989898a080a0b8a098b8b8a018b85c5c504c4c4c5040505c504c5c5c500c05c504c5c5c500c5c5c504c4c4c50405e2e28062e2e282626262820282e2826240505c504c5c5c500c5c5c504c4c4c50504c4c4c5040505c504c5c5c500c5c5c2e28262e2e28062e2e28262626282028ffffffddffffffdfffffffdfdfcfffd7bebab63fbebbb7bfbeabb7b7b6bbb1bbd7ffffffddffffffdfffffffdfdfcfff5c504c4c4c5040505c504c5c5c500c5c6f6f6d7763777d756c7f7d776f7f7d577bfbeabb7b7b6bbb1bbbebab63fbebbbb1bbbebab63fbebbb7bfbeabb7b7b6bb05c504c5c5c500c5c5c504c4c4c5040562e2e282626262820282e28262e2e2801bbbebab63fbebbb7bfbeabb7b7b6bbb6d7763777d756c7f7d776f7f7d576f6f
private def m2 : ℕ := 0xc5c500c5c5c504c4c4c5040505c504c5c4c5040505c504c5c5c500c5c5c504c47d756c7f7d776f7f7d576f6f6d776377ffffffffffffffffffffffffffefffffc4c4c5040505c504c5c5c500c5c5c5046f6f6d7763777d756c7f7d776f7f7d57a0989898a080a0b8a098b8b8a018b8b8c5c5c500c5c5c504c4c4c5040505c5047bfbeabb7b7b6bbb1bbbebab63fbebbbfdfcfffd7ffffffddffffffdfffffffd6d7763777d756c7f7d776f7f7d576f6f7ffebffffffeeffffffefffffffefefeeefaead8fefaeedefefaaedededaeec64c4c4c5040505c504c5c5c500c5c5c506262820282e28262e2e28062e2e28262e2e28062e2e282626262820282e28262c6eefaead8fefaeedefefaaedededaee098b8b8a018b8b8a0989898a080a0b8ac504c5c5c500c5c5c504c4c4c50405050b8a098b8b8a018b8b8a0989898a080a2820282e28262e2e28062e2e28262626fdfcfffd7ffffffddffffffdfffffffd
private def m3 : ℕ := 0xf7f7d576f6f6d7763777d756c7f7d776c5c5c504c4c4c5040505c504c5c5c500d5b1fdf5ddbdfdf55dbdbdb5dd8dddf5b8a018b8b8a0989898a080a0b8a098b8daeec6eefaead8fefaeedefefaaedede98a080a0b8a098b8b8a018b8b8a09898ededaeec6eefaead8fefaeedefefaaedd7763777d756c7f7d776f7f7d576f6f613171714031717141313131410141714b6bbb1bbbebab63fbebbb7bfbeabb7b7b8b8a018b8b8a0989898a080a0b8a098500c5c5c504c4c4c5040505c504c5c5c5040505c504c5c5c500c5c5c504c4c4cb7b6bbb1bbbebab63fbebbb7bfbeabb7aeedefefaaedededaeec6eefaead8fef89898a080a0b8a098b8b8a018b8b8a09ffd7ffffffddffffffdfffffffdfdfcf8b8b8a018b8b8a0989898a080a0b8a09fefefe7ffebffffffeeffffffeffffffffeeffffffefffffffefefe7ffebffff098b8b8a018b8b8a0989898a080a0b8a41714131717140317171413131314101
private def m4 : ℕ := 0xffffffdfffffffdfdfcfffd7ffffffddebffffffeeffffffefffffffefefe7fffefaaedededaeec6eefaead8fefaeede41014171413171714031717141313131eefaead8fefaeedefefaaedededaeec60989898a080a0b8a098b8b8a018b8b8afbeabb7b7b6bbb1bbbebab63fbebbb7b417141317171403171714131313141015dbdbdb5dd8dddf5d5b1fdf5ddbdfdf562e2e28062e2e282626262820282e282141014171413171714031717141313137d576f6f6d7763777d756c7f7d776f7f7d756c7f7d776f7f7d576f6f6d7763778262e2e28062e2e282626262820282e2eec6eefaead8fefaeedefefaaedededa76f6f6d7763777d756c7f7d776f7f7d5feffffffffffffffffffffffffffffff8a080a0b8a098b8b8a018b8b8a09898931314101417141317171403171714131282626262820282e28262e2e28062e2e71714031717141313131410141714131

private def affLoop (r0 K e o cur p3 p2 : ℕ) : ℕ → Bool
  | 0 => false
  | rem + 1 =>
    if cur % 2 = 0 then
      let e' := e + 1
      let p2' := p2 * 2
      if K < e' then false
      else
        let cur' := cur / 2
        if p3 < p2' && p2' * cur' + p3 * 10000000000 < p2' * 10000000000 + p3 * r0 then true
        else affLoop r0 K e' o cur' p3 p2' rem
    else
      affLoop r0 K e (o + 1) (3 * cur + 1) (p3 * 3) p2 rem

private def certOk (r : ℕ) : Bool := affLoop r 20 0 0 r 1 1 35

private lemma base_split : G3.all (fun s => (List.range 8).all (fun k =>
    let x := s + 1024 * k
    decide (x ∈ X3) || decide (x ∈ B1) || decide (x ∈ B2) || decide (x ∈ B3) || decide (x ∈ B4))) = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
private lemma cover_1 : B1.all (fun s => (List.range 128).all (fun j =>
    Nat.testBit m1 (128 * B1.idxOf s + j) || certOk (s + 8192 * j))) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
private lemma cover_2 : B2.all (fun s => (List.range 128).all (fun j =>
    Nat.testBit m2 (128 * B2.idxOf s + j) || certOk (s + 8192 * j))) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
private lemma cover_3 : B3.all (fun s => (List.range 128).all (fun j =>
    Nat.testBit m3 (128 * B3.idxOf s + j) || certOk (s + 8192 * j))) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
private lemma cover_4 : B4.all (fun s => (List.range 128).all (fun j =>
    Nat.testBit m4 (128 * B4.idxOf s + j) || certOk (s + 8192 * j))) = true := by
  decide +kernel

private lemma affLoop_sound (r K m rem : ℕ)
    (he : ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card ≤ K)
    (h : affLoop r K
      ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card
      ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 1)).card
      (collatzStep^[m] r)
      (3 ^ ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 1)).card)
      (2 ^ ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card)
      rem = true) :
    ∃ m0, 1 ≤ m0 ∧ m0 ≤ m + rem ∧
      ((Finset.range (m0 - 1)).filter (fun i => collatzStep^[i] r % 2 = 0)).card < K ∧
      3 ^ ((Finset.range m0).filter (fun i => collatzStep^[i] r % 2 = 1)).card <
        2 ^ ((Finset.range m0).filter (fun i => collatzStep^[i] r % 2 = 0)).card ∧
      2 ^ ((Finset.range m0).filter (fun i => collatzStep^[i] r % 2 = 0)).card * collatzStep^[m0] r +
        3 ^ ((Finset.range m0).filter (fun i => collatzStep^[i] r % 2 = 1)).card * 10000000000 <
      2 ^ ((Finset.range m0).filter (fun i => collatzStep^[i] r % 2 = 0)).card * 10000000000 +
        3 ^ ((Finset.range m0).filter (fun i => collatzStep^[i] r % 2 = 1)).card * r := by
  induction rem generalizing m with
  | zero => simp [affLoop] at h
  | succ rem' ih =>
    have hni0 : m ∉ (Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0) := by simp
    have hni1 : m ∉ (Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 1) := by simp
    by_cases hm0 : collatzStep^[m] r % 2 = 0
    · unfold affLoop at h
      rw [if_pos hm0] at h
      dsimp only at h
      have he1 : ((Finset.range (m + 1)).filter (fun i => collatzStep^[i] r % 2 = 0)).card =
          ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card + 1 := by
        rw [Finset.range_add_one, Finset.filter_insert, if_pos hm0, Finset.card_insert_of_notMem hni0]
      have ho1 : ((Finset.range (m + 1)).filter (fun i => collatzStep^[i] r % 2 = 1)).card =
          ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 1)).card := by
        rw [Finset.range_add_one, Finset.filter_insert, if_neg (by omega)]
      have hstep : collatzStep^[m + 1] r = collatzStep^[m] r / 2 := by
        rw [Function.iterate_succ_apply', sv_even hm0]
      by_cases hlt : K < ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card + 1
      · rw [if_pos hlt] at h
        exact False.elim (Bool.false_ne_true h)
      · rw [if_neg hlt] at h
        have hle : ((Finset.range (m + 1)).filter (fun i => collatzStep^[i] r % 2 = 0)).card ≤ K := by omega
        by_cases hcond : (decide (3 ^ ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 1)).card <
            2 ^ ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card * 2) &&
            decide (2 ^ ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card * 2 * (collatzStep^[m] r / 2) +
              3 ^ ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 1)).card * 10000000000 <
              2 ^ ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card * 2 * 10000000000 +
              3 ^ ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 1)).card * r)) = true
        · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hcond
          refine ⟨m + 1, by omega, by omega, by simpa using (by omega : ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card < K), ?_, ?_⟩
          · rw [he1, ho1, pow_succ]
            exact hcond.1
          · rw [he1, ho1, pow_succ, hstep]
            exact hcond.2
        · have hcondF : (decide (3 ^ ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 1)).card <
              2 ^ ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card * 2) &&
              decide (2 ^ ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card * 2 * (collatzStep^[m] r / 2) +
                3 ^ ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 1)).card * 10000000000 <
                2 ^ ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card * 2 * 10000000000 +
                3 ^ ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 1)).card * r)) = false :=
            Bool.eq_false_iff.mpr hcond
          rw [if_neg (by rw [hcondF]; exact Bool.false_ne_true)] at h
          rw [← pow_succ, ← he1, ← ho1, ← hstep] at h
          obtain ⟨m0, h1, h2, h3, h4, h5⟩ := ih (m + 1) hle h
          exact ⟨m0, h1, by omega, h3, h4, h5⟩
    · have hm1 : collatzStep^[m] r % 2 = 1 := by omega
      unfold affLoop at h
      rw [if_neg hm0] at h
      have he1 : ((Finset.range (m + 1)).filter (fun i => collatzStep^[i] r % 2 = 0)).card =
          ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card := by
        rw [Finset.range_add_one, Finset.filter_insert, if_neg hm0]
      have ho1 : ((Finset.range (m + 1)).filter (fun i => collatzStep^[i] r % 2 = 1)).card =
          ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 1)).card + 1 := by
        rw [Finset.range_add_one, Finset.filter_insert, if_pos hm1, Finset.card_insert_of_notMem hni1]
      have hstep : collatzStep^[m + 1] r = 3 * collatzStep^[m] r + 1 := by
        rw [Function.iterate_succ_apply', sv_odd hm1]
      rw [← pow_succ, ← he1, ← ho1, ← hstep] at h
      obtain ⟨m0, h1, h2, h3, h4, h5⟩ := ih (m + 1) (by omega) h
      exact ⟨m0, h1, by omega, h3, h4, h5⟩

private lemma certOk_sound {n t : ℕ} (hn10 : 10000000000 ≤ n) (ht : 492531 ≤ t)
    (hmin : ∀ s ≤ t, n ≤ collatzStep^[s] n)
    (hcert : certOk (n % 1048576) = true) :
    False := by
  have hloop := affLoop_sound (n % 1048576) 20 0 35 (by simp) (by simpa [certOk] using hcert)
  obtain ⟨m0, _h1, hm0, he, hr, hc⟩ := hloop
  have hmod : n % 2 ^ 20 = (n % 1048576) % 2 ^ 20 := by
    rw [show (2 : ℕ) ^ 20 = 1048576 by norm_num, Nat.mod_mod]
  have hlt : ∀ i < m0, ((Finset.range i).filter (fun j => collatzStep^[j] (n % 1048576) % 2 = 0)).card < 20 :=
    fun i hi => lt_of_le_of_lt (sv_mono (n % 1048576) (by omega : i ≤ m0 - 1)) he
  have hpar := (sv_terras n (n % 1048576) m0 20 hmod hlt).2
  have hdesc := sv_lin _ _ _ _ _ _ _ (sv_affine n (n % 1048576) m0 hpar) hc hr hn10
  have hle := hmin m0 (by omega)
  omega

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro hyp1 hyp2 hyp3 hyp4
  obtain ⟨M1, hM1, hp1⟩ := hyp1
  obtain ⟨M2, hM2, hp2⟩ := hyp2
  obtain ⟨M3, hM3, hp3⟩ := hyp3
  obtain ⟨M4, hM4, hp4⟩ := hyp4
  refine ⟨max M1 (max M2 (max M3 M4)), by omega, ?_⟩
  intro n t hn h1024 h8192 _h32768 _h65536 hmin e o ho he ht hlo hue hr ha
  have hn10 : 10000000000 ≤ n := by omega
  have hk : n % 8192 / 1024 ∈ List.range 8 := by
    rw [List.mem_range]
    have : n % 8192 < 8192 := Nat.mod_lt _ (by decide)
    omega
  have hbs := List.all_eq_true.mp (List.all_eq_true.mp base_split (n % 1024) h1024)
    (n % 8192 / 1024) hk
  dsimp only at hbs
  have hdecomp8 : n % 1024 + 1024 * (n % 8192 / 1024) = n % 8192 := by omega
  rw [hdecomp8] at hbs
  have hj : n % 1048576 / 8192 ∈ List.range 128 := by
    rw [List.mem_range]
    have : n % 1048576 < 1048576 := Nat.mod_lt _ (by decide)
    omega
  have hdecomp20 : n % 8192 + 8192 * (n % 1048576 / 8192) = n % 1048576 := by omega
  rcases Bool.or_eq_true_iff.mp hbs with hx123 | h4
  · rcases Bool.or_eq_true_iff.mp hx123 with hx12 | h3
    · rcases Bool.or_eq_true_iff.mp hx12 with hx1 | h2
      · rcases Bool.or_eq_true_iff.mp hx1 with hx | h1
        · exact False.elim (h8192 (of_decide_eq_true hx))
        · have hs := of_decide_eq_true h1
          have hc := List.all_eq_true.mp (List.all_eq_true.mp cover_1 (n % 8192) hs)
            (n % 1048576 / 8192) hj
          rw [hdecomp20] at hc
          rcases Bool.or_eq_true_iff.mp hc with hm | hcert
          · exact hp1 n t (by omega) hs hm hmin ho he ht hlo hue hr ha
          · exact certOk_sound hn10 ht hmin hcert
      · have hs := of_decide_eq_true h2
        have hc := List.all_eq_true.mp (List.all_eq_true.mp cover_2 (n % 8192) hs)
          (n % 1048576 / 8192) hj
        rw [hdecomp20] at hc
        rcases Bool.or_eq_true_iff.mp hc with hm | hcert
        · exact hp2 n t (by omega) hs hm hmin ho he ht hlo hue hr ha
        · exact certOk_sound hn10 ht hmin hcert
    · have hs := of_decide_eq_true h3
      have hc := List.all_eq_true.mp (List.all_eq_true.mp cover_3 (n % 8192) hs)
        (n % 1048576 / 8192) hj
      rw [hdecomp20] at hc
      rcases Bool.or_eq_true_iff.mp hc with hm | hcert
      · exact hp3 n t (by omega) hs hm hmin ho he ht hlo hue hr ha
      · exact certOk_sound hn10 ht hmin hcert
  · have hs := of_decide_eq_true h4
    have hc := List.all_eq_true.mp (List.all_eq_true.mp cover_4 (n % 8192) hs)
      (n % 1048576 / 8192) hj
    rw [hdecomp20] at hc
    rcases Bool.or_eq_true_iff.mp hc with hm | hcert
    · exact hp4 n t (by omega) hs hm hmin ho he ht hlo hue hr ha
    · exact certOk_sound hn10 ht hmin hcert

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
