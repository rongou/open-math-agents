import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1

/-!
Reduction CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R2.H3.R1.H3.R1.H3.R1.H2.R1.H2.R1 of step
CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R2.H3.R1.H3.R1.H3.R1.H2.R1.H2.

The 94 surviving classes modulo 8192 in `H2` (`G2` minus `X2`) lift to 12032 classes modulo
`2 ^ 20 = 1048576`. Kernel verification via `affLoop` + `sv_terras`/`sv_affine`/`sv_lin` proves
that every `n ≥ 600000` in `4882` of these `12032` classes (`40.58%`
of the mod-8192 classes, subsuming all parent mod-32768/65536 exclusions plus further lifts)
descends strictly below `n` within `35` steps. The remaining `7150` classes are packed into four
`Nat.testBit` bitmasks `H1..H4`.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1

open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ n k : ℕ, 600000 ≤ n → n % 8192 ∈ ([63, 91, 111, 167, 327, 415, 447, 511, 763, 795, 859, 895, 1007, 1115, 1255, 1351, 1439, 1471, 1535, 1819, 1883, 1919, 2111, 2139] : List ℕ) →
    Nat.testBit 0xbb7b7b6bbb1bbbebab63fbebbb7bfbeadf5ddbdfdf55dbdbdb5dd8dddf5d5b1f777d756c7f7d776f7f7d576f6f6d7763c5c5c500c5c5c504c4c4c5040505c504ffffffffffffffffffffffff7fffffffdaeec6eefaead8fefaeedefefaaededeffffffffffbffffffffffffffffffffff6d7763777d756c7f7d776f7f7d576f6a0989898a080a0b8a098b8b8a018b8b814171413171714031717141313131410141014171413171714031717141313133171714031717141313131410141714100c5c5c504c4c4c5040505c504c5c5c5504c4c4c5040505c504c5c5c500c5c5c77d756c7f7d776f7f7d576f6f6d776370a0b8a098b8b8a018b8b8a0989898a08effffffefffffffefefe7ffebffffffe7bfbeabb7b7b6bbb1bbbebab63fbebbb282e28262e2e28062e2e282626262820576f6f6d7763777d756c7f7d776f7f7de7ffebffffffeeffffffefffffffefeffd7ffffffddffffffdfffffffdfdfcffaeec6eefaead8fefaeedefefaaededed14131717140317171413131314101417 (128 * ([63, 91, 111, 167, 327, 415, 447, 511, 763, 795, 859, 895, 1007, 1115, 1255, 1351, 1439, 1471, 1535, 1819, 1883, 1919, 2111, 2139] : List ℕ).idxOf (n % 8192) + n % 1048576 / 8192) = true →
    5948 ≤ k → collatzStep^[k] n = n →
    let e := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 0)).card
    let o := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card
    2301 ≤ o → 3647 ≤ e → 1054 * o < 665 * e → 1636 * e < 2593 * o →
    3 ^ o < 2 ^ e → 2 ^ e * n ^ o ≤ (3 * n + 1) ^ o → ∃ i : ℕ, collatzStep^[i] n < n

def H2 : Prop :=
  ∀ n k : ℕ, 600000 ≤ n → n % 8192 ∈ ([2159, 2215, 2279, 2375, 2463, 2495, 2559, 2727, 2811, 2843, 2943, 3055, 3163, 3183, 3239, 3303, 3399, 3487, 3519, 3583, 3611, 3751, 3867, 3931] : List ℕ) →
    Nat.testBit 0x76f7f7d576f6f6d7763777d756c7f7d78fefaeedefefaaedededaeec6eefaeadc5c504c4c4c5040505c504c5c5c500c5282e28262e2e28062e2e282626262820abb7b7b6bbb1bbbebab63fbebbb7bfbe76f6f6d7763777d756c7f7d776f7f7d54c5c5c500c5c5c504c4c4c5040505c5017171403171714131313141014171413e282626262820282e28262e2e28062e298a080a0b8a098b8b8a018b8b8a098981014171413171714031717141313131462e2e282626262820282e28262e2e280ddbdfdf55dbdbdb5dd8dddf5d5b1fdf5ddffffffdfffffffdfdfcfffd7ffffffb5dd8dddf5d5b1fdf5ddbdfdf55dbdbdad8fefaeedefefaaedededaeec6eefaee2e282626262820282e28262e2e28062ffffffffffffffffffffffffffffffeffefaeedefefaaedededaeec6eefaead8c504c4c4c5040505c504c5c5c500c5c5dbdfdf55dbdbdb5dd8dddf5d5b1fdf5d282e28262e2e28062e2e2826262628206d7763777d756c7f7d776f7f7d576f6fec6eefaead8fefaeedefefaaedededae (128 * ([2159, 2215, 2279, 2375, 2463, 2495, 2559, 2727, 2811, 2843, 2943, 3055, 3163, 3183, 3239, 3303, 3399, 3487, 3519, 3583, 3611, 3751, 3867, 3931] : List ℕ).idxOf (n % 8192) + n % 1048576 / 8192) = true →
    5948 ≤ k → collatzStep^[k] n = n →
    let e := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 0)).card
    let o := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card
    2301 ≤ o → 3647 ≤ e → 1054 * o < 665 * e → 1636 * e < 2593 * o →
    3 ^ o < 2 ^ e → 2 ^ e * n ^ o ≤ (3 * n + 1) ^ o → ∃ i : ℕ, collatzStep^[i] n < n

def H3 : Prop :=
  ∀ n k : ℕ, 600000 ≤ n → n % 8192 ∈ ([4187, 4207, 4263, 4423, 4511, 4543, 4607, 4635, 4775, 4891, 4991, 5211, 5231, 5287, 5351, 5447, 5535, 5567, 5631, 5659, 5915, 6015, 6207] : List ℕ) →
    Nat.testBit 0x5c5c504c4c4c5040505c504c5c5c500c31717140317171413131314101417141ffffff77ffffff7fffffff7f7f3fff5fc504c4c4c5040505c504c5c5c500c5c582e28262e2e28062e2e2826262628202bfffffffbfbf9fffafffffffbbffffff7ffffffddffffffdfffffffdfdfcfffddbdfdf55dbdbdb5dd8dddf5d5b1fdf5d7b6bbb1bbbebab63fbebbb7bfbeabb7b03171714131313141014171413171714e2e282626262820282e28262e2e28062bb7b7b6bbb1bbbebab63fbebbb7bfbead8fefaeedefefaaedededaeec6eefaea17171403171714131313141014171413504c5c5c500c5c5c504c4c4c5040505c505c504c5c5c500c5c5c504c4c4c5040ddf5d5b1fdf5ddbdfdf55dbdbdb5dd8d0989898a080a0b8a098b8b8a018b8b8af6d7763777d756c7f7d776f7f7d576f63141014171413171714031717141313155dbdbdb5dd8dddf5d5b1fdf5ddbdfdf7b7b6bbb1bbbebab63fbebbb7bfbeabb2e28262e2e28062e2e28262626282028 (128 * ([4187, 4207, 4263, 4423, 4511, 4543, 4607, 4635, 4775, 4891, 4991, 5211, 5231, 5287, 5351, 5447, 5535, 5567, 5631, 5659, 5915, 6015, 6207] : List ℕ).idxOf (n % 8192) + n % 1048576 / 8192) = true →
    5948 ≤ k → collatzStep^[k] n = n →
    let e := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 0)).card
    let o := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card
    2301 ≤ o → 3647 ≤ e → 1054 * o < 665 * e → 1636 * e < 2593 * o →
    3 ^ o < 2 ^ e → 2 ^ e * n ^ o ≤ (3 * n + 1) ^ o → ∃ i : ℕ, collatzStep^[i] n < n

def H4 : Prop :=
  ∀ n k : ℕ, 600000 ≤ n → n % 8192 ∈ ([6235, 6255, 6311, 6471, 6591, 6655, 6823, 6907, 6939, 7039, 7151, 7231, 7279, 7335, 7583, 7615, 7679, 7707, 7931, 7963, 8027, 8063, 8175] : List ℕ) →
    Nat.testBit 0x8a0989898a080a0b8a098b8b8a018b8b262820282e28262e2e28062e2e28262614131313141014171413171714031717fbfffffffbfbf9fffafffffffbbfffff500c5c5c504c4c4c5040505c504c5c5cf6d7763777d756c7f7d776f7f7d576f6e7ffebffffffeeffffffefffffffefeffffd7ffffffddffffffdfffffffdfdfc6eefaead8fefaeedefefaaedededaeec55dbdbdb5dd8dddf5d5b1fdf5ddbdfdf7b7b6bbb1bbbebab63fbebbb7bfbeabbb8b8a0989898a080a0b8a098b8b8a018c504c4c4c5040505c504c5c5c500c5c5bbbebab63fbebbb7bfbeabb7b7b6bbb1ffffff77ffffff7fffffff7f7f3fff5f28062e2e282626262820282e28262e2e7d776f7f7d576f6f6d7763777d756c7fe7ffebffffffeeffffffefffffffefefbfffffffbfbf9fffafffffffbbfffffffff7f7f3fff5fffffff77ffffff7ffff4171413171714031717141313131410128262e2e28062e2e282626262820282e7ffebffffffeeffffffefffffffefefe (128 * ([6235, 6255, 6311, 6471, 6591, 6655, 6823, 6907, 6939, 7039, 7151, 7231, 7279, 7335, 7583, 7615, 7679, 7707, 7931, 7963, 8027, 8063, 8175] : List ℕ).idxOf (n % 8192) + n % 1048576 / 8192) = true →
    5948 ≤ k → collatzStep^[k] n = n →
    let e := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 0)).card
    let o := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card
    2301 ≤ o → 3647 ≤ e → 1054 * o < 665 * e → 1636 * e < 2593 * o →
    3 ^ o < 2 ^ e → 2 ^ e * n ^ o ≤ (3 * n + 1) ^ o → ∃ i : ℕ, collatzStep^[i] n < n

section Helpers

private def G2 : List ℕ := [63, 91, 111, 167, 231, 327, 415, 447, 511, 539, 679, 763, 795, 859, 895, 1007]
private def X2 : List ℕ := [231, 539, 679, 1087, 1135, 1191, 1563, 1703, 1787, 2031, 2587, 2907, 3135, 3835, 3967, 4079, 4159, 4327, 4859, 4955, 5103, 5183, 5799, 5883, 5979, 6127, 6375, 6559, 6683, 7003, 7259, 7399, 7495, 7847]
private def B1 : List ℕ := [63, 91, 111, 167, 327, 415, 447, 511, 763, 795, 859, 895, 1007, 1115, 1255, 1351, 1439, 1471, 1535, 1819, 1883, 1919, 2111, 2139]
private def B2 : List ℕ := [2159, 2215, 2279, 2375, 2463, 2495, 2559, 2727, 2811, 2843, 2943, 3055, 3163, 3183, 3239, 3303, 3399, 3487, 3519, 3583, 3611, 3751, 3867, 3931]
private def B3 : List ℕ := [4187, 4207, 4263, 4423, 4511, 4543, 4607, 4635, 4775, 4891, 4991, 5211, 5231, 5287, 5351, 5447, 5535, 5567, 5631, 5659, 5915, 6015, 6207]
private def B4 : List ℕ := [6235, 6255, 6311, 6471, 6591, 6655, 6823, 6907, 6939, 7039, 7151, 7231, 7279, 7335, 7583, 7615, 7679, 7707, 7931, 7963, 8027, 8063, 8175]

private def m1 : ℕ := 0xbb7b7b6bbb1bbbebab63fbebbb7bfbeadf5ddbdfdf55dbdbdb5dd8dddf5d5b1f777d756c7f7d776f7f7d576f6f6d7763c5c5c500c5c5c504c4c4c5040505c504ffffffffffffffffffffffff7fffffffdaeec6eefaead8fefaeedefefaaededeffffffffffbffffffffffffffffffffff6d7763777d756c7f7d776f7f7d576f6a0989898a080a0b8a098b8b8a018b8b814171413171714031717141313131410141014171413171714031717141313133171714031717141313131410141714100c5c5c504c4c4c5040505c504c5c5c5504c4c4c5040505c504c5c5c500c5c5c77d756c7f7d776f7f7d576f6f6d776370a0b8a098b8b8a018b8b8a0989898a08effffffefffffffefefe7ffebffffffe7bfbeabb7b7b6bbb1bbbebab63fbebbb282e28262e2e28062e2e282626262820576f6f6d7763777d756c7f7d776f7f7de7ffebffffffeeffffffefffffffefeffd7ffffffddffffffdfffffffdfdfcffaeec6eefaead8fefaeedefefaaededed14131717140317171413131314101417
private def m2 : ℕ := 0x76f7f7d576f6f6d7763777d756c7f7d78fefaeedefefaaedededaeec6eefaeadc5c504c4c4c5040505c504c5c5c500c5282e28262e2e28062e2e282626262820abb7b7b6bbb1bbbebab63fbebbb7bfbe76f6f6d7763777d756c7f7d776f7f7d54c5c5c500c5c5c504c4c4c5040505c5017171403171714131313141014171413e282626262820282e28262e2e28062e298a080a0b8a098b8b8a018b8b8a098981014171413171714031717141313131462e2e282626262820282e28262e2e280ddbdfdf55dbdbdb5dd8dddf5d5b1fdf5ddffffffdfffffffdfdfcfffd7ffffffb5dd8dddf5d5b1fdf5ddbdfdf55dbdbdad8fefaeedefefaaedededaeec6eefaee2e282626262820282e28262e2e28062ffffffffffffffffffffffffffffffeffefaeedefefaaedededaeec6eefaead8c504c4c4c5040505c504c5c5c500c5c5dbdfdf55dbdbdb5dd8dddf5d5b1fdf5d282e28262e2e28062e2e2826262628206d7763777d756c7f7d776f7f7d576f6fec6eefaead8fefaeedefefaaedededae
private def m3 : ℕ := 0x5c5c504c4c4c5040505c504c5c5c500c31717140317171413131314101417141ffffff77ffffff7fffffff7f7f3fff5fc504c4c4c5040505c504c5c5c500c5c582e28262e2e28062e2e2826262628202bfffffffbfbf9fffafffffffbbffffff7ffffffddffffffdfffffffdfdfcfffddbdfdf55dbdbdb5dd8dddf5d5b1fdf5d7b6bbb1bbbebab63fbebbb7bfbeabb7b03171714131313141014171413171714e2e282626262820282e28262e2e28062bb7b7b6bbb1bbbebab63fbebbb7bfbead8fefaeedefefaaedededaeec6eefaea17171403171714131313141014171413504c5c5c500c5c5c504c4c4c5040505c505c504c5c5c500c5c5c504c4c4c5040ddf5d5b1fdf5ddbdfdf55dbdbdb5dd8d0989898a080a0b8a098b8b8a018b8b8af6d7763777d756c7f7d776f7f7d576f63141014171413171714031717141313155dbdbdb5dd8dddf5d5b1fdf5ddbdfdf7b7b6bbb1bbbebab63fbebbb7bfbeabb2e28262e2e28062e2e28262626282028
private def m4 : ℕ := 0x8a0989898a080a0b8a098b8b8a018b8b262820282e28262e2e28062e2e28262614131313141014171413171714031717fbfffffffbfbf9fffafffffffbbfffff500c5c5c504c4c4c5040505c504c5c5cf6d7763777d756c7f7d776f7f7d576f6e7ffebffffffeeffffffefffffffefeffffd7ffffffddffffffdfffffffdfdfc6eefaead8fefaeedefefaaedededaeec55dbdbdb5dd8dddf5d5b1fdf5ddbdfdf7b7b6bbb1bbbebab63fbebbb7bfbeabbb8b8a0989898a080a0b8a098b8b8a018c504c4c4c5040505c504c5c5c500c5c5bbbebab63fbebbb7bfbeabb7b7b6bbb1ffffff77ffffff7fffffff7f7f3fff5f28062e2e282626262820282e28262e2e7d776f7f7d576f6f6d7763777d756c7fe7ffebffffffeeffffffefffffffefefbfffffffbfbf9fffafffffffbbfffffffff7f7f3fff5fffffff77ffffff7ffff4171413171714031717141313131410128262e2e28062e2e282626262820282e7ffebffffffeeffffffefffffffefefe

private def affLoop (r0 K e o cur p3 p2 : ℕ) : ℕ → Bool
  | 0 => false
  | rem + 1 =>
    if cur % 2 = 0 then
      let e' := e + 1
      let p2' := p2 * 2
      if K < e' then false
      else
        let cur' := cur / 2
        if p3 < p2' && p2' * cur' + p3 * 600000 < p2' * 600000 + p3 * r0 then true
        else affLoop r0 K e' o cur' p3 p2' rem
    else
      affLoop r0 K e (o + 1) (3 * cur + 1) (p3 * 3) p2 rem

private def certOk (r : ℕ) : Bool := affLoop r 20 0 0 r 1 1 35

private lemma base_split : G2.all (fun s => (List.range 8).all (fun k =>
    let x := s + 1024 * k
    decide (x ∈ X2) || decide (x ∈ B1) || decide (x ∈ B2) || decide (x ∈ B3) || decide (x ∈ B4))) = true := by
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
        3 ^ ((Finset.range m0).filter (fun i => collatzStep^[i] r % 2 = 1)).card * 600000 <
      2 ^ ((Finset.range m0).filter (fun i => collatzStep^[i] r % 2 = 0)).card * 600000 +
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
              3 ^ ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 1)).card * 600000 <
              2 ^ ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card * 2 * 600000 +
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
                3 ^ ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 1)).card * 600000 <
                2 ^ ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card * 2 * 600000 +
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

private lemma certOk_sound {n : ℕ} (hn : 600000 ≤ n) (hcert : certOk (n % 1048576) = true) :
    ∃ i : ℕ, collatzStep^[i] n < n := by
  have hloop := affLoop_sound (n % 1048576) 20 0 35 (by simp) (by simpa [certOk] using hcert)
  obtain ⟨m0, _h1, _hm0, he, hr, hc⟩ := hloop
  have hmod : n % 2 ^ 20 = (n % 1048576) % 2 ^ 20 := by
    rw [show (2 : ℕ) ^ 20 = 1048576 by norm_num, Nat.mod_mod]
  have hlt : ∀ i < m0, ((Finset.range i).filter (fun j => collatzStep^[j] (n % 1048576) % 2 = 0)).card < 20 :=
    fun i hi => lt_of_le_of_lt (sv_mono (n % 1048576) (by omega : i ≤ m0 - 1)) he
  have hpar := (sv_terras n (n % 1048576) m0 20 hmod hlt).2
  exact ⟨m0, sv_lin _ _ _ _ _ _ _ (sv_affine n (n % 1048576) m0 hpar) hc hr hn⟩

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro hyp1 hyp2 hyp3 hyp4 n k hn h1024 h8192 _h32768 _h65536
    hk hper e o ho he hlow hhigh h32 hbound
  have hkk : n % 8192 / 1024 ∈ List.range 8 := by
    rw [List.mem_range]
    have : n % 8192 < 8192 := Nat.mod_lt _ (by decide)
    omega
  have hbs := List.all_eq_true.mp (List.all_eq_true.mp base_split (n % 1024) h1024)
    (n % 8192 / 1024) hkk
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
          · exact hyp1 n k hn hs hm hk hper ho he hlow hhigh h32 hbound
          · exact certOk_sound hn hcert
      · have hs := of_decide_eq_true h2
        have hc := List.all_eq_true.mp (List.all_eq_true.mp cover_2 (n % 8192) hs)
          (n % 1048576 / 8192) hj
        rw [hdecomp20] at hc
        rcases Bool.or_eq_true_iff.mp hc with hm | hcert
        · exact hyp2 n k hn hs hm hk hper ho he hlow hhigh h32 hbound
        · exact certOk_sound hn hcert
    · have hs := of_decide_eq_true h3
      have hc := List.all_eq_true.mp (List.all_eq_true.mp cover_3 (n % 8192) hs)
        (n % 1048576 / 8192) hj
      rw [hdecomp20] at hc
      rcases Bool.or_eq_true_iff.mp hc with hm | hcert
      · exact hyp3 n k hn hs hm hk hper ho he hlow hhigh h32 hbound
      · exact certOk_sound hn hcert
  · have hs := of_decide_eq_true h4
    have hc := List.all_eq_true.mp (List.all_eq_true.mp cover_4 (n % 8192) hs)
      (n % 1048576 / 8192) hj
    rw [hdecomp20] at hc
    rcases Bool.or_eq_true_iff.mp hc with hm | hcert
    · exact hyp4 n k hn hs hm hk hper ho he hlow hhigh h32 hbound
    · exact certOk_sound hn hcert

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1
