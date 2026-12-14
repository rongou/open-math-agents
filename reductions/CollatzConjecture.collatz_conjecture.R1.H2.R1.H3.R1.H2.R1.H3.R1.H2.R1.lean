import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1

/-!
Reduction CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R1.H2.R1.H3.R1.H2.R1 of step
CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R1.H2.R1.H3.R1.H2.

The 87 surviving classes modulo 8192 in `H2` (`G2` minus `X12`/`X13`) lift to 11136 classes modulo
`2 ^ 20 = 1048576`. Kernel verification via `affLoop` + `sv_terras`/`sv_affine`/`sv_lin` proves
that every `n ≥ 100000` in `4708` of these `11136` classes (`42.28%`
of the mod-8192 classes, subsuming all parent mod-32768/65536 exclusions plus further lifts)
descends strictly below `n` within `35 ≤ 2510` steps, contradicting `hInt` and `prefix_eq_collatz`.
The remaining `6428` classes are packed into four `Nat.testBit` bitmasks `H1..H4`.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1

open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ (n k : ℕ) (b : ℕ → Bool) (o e c : ℕ → ℕ), 100000 ≤ n →
    n % 8192 ∈ ([167, 223, 283, 487, 603, 763, 871, 895, 959, 1023, 1307, 1511, 1627, 1743, 1895, 1903, 1919, 2047, 2215, 2255, 2535, 2651] : List ℕ) →
    Nat.testBit 0x98b8b8a018b8b8a0989898a080a0b8a413131314101417141317171403171710a0b8a098b8b8a018b8b8a0989898a086d7763777d756c7f7d776f7f7d576f6fffffffffffffffefffffffffffffffff777d756c7f7d776f7f7d576f6f6d77632626262820282e28262e2e28062e2e28ffbfffffffbfbf9fffafffffffbbfffffdf5ddbdfdf55dbdbdb5dd8dddf5d5b1b8a0989898a080a0b8a098b8b8a018b817141317171403171714131313141014f5fffffff77ffffff7fffffff7f7f3fff6f6d7763777d756c7f7d776f7f7d576fffbfffffffbfbf9fffafffffffbbfff00c5c5c504c4c4c5040505c504c5c5c5fffffff77ffffff7fffffff7f7f3fff50a0b8a098b8b8a018b8b8a0989898a085c504c4c4c5040505c504c5c5c500c5c0b8a098b8b8a018b8b8a0989898a080adbdb5dd8dddf5d5b1fdf5ddbdfdf55db5d5b1fdf5ddbdfdf55dbdbdb5dd8dddfe7ffebffffffeeffffffefffffffefef (128 * ([167, 223, 283, 487, 603, 763, 871, 895, 959, 1023, 1307, 1511, 1627, 1743, 1895, 1903, 1919, 2047, 2215, 2255, 2535, 2651] : List ℕ).idxOf (n % 8192) + n % 1048576 / 8192) = true →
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
    n % 8192 ∈ ([2767, 2811, 2847, 2919, 2927, 2943, 3007, 3071, 3239, 3279, 3355, 3375, 3615, 3791, 3871, 3943, 3951, 4031, 4095, 4263, 4303, 4319] : List ℕ) →
    Nat.testBit 0x5c500c5c5c504c4c4c5040505c504c5c7141313131410141714131717140317155dbdbdb5dd8dddf5d5b1fdf5ddbdfdffffffffffffffffffffffffffffffeff28062e2e282626262820282e28262e2ec5c500c5c5c504c4c4c5040505c504c5fffffffffffffffffffffffffbffffffc4c5040505c504c5c5c500c5c5c504c47d756c7f7d776f7f7d576f6f6d776377c4c4c5040505c504c5c5c500c5c5c504c5c5c500c5c5c504c4c4c5040505c504b1bbbebab63fbebbb7bfbeabb7b7b6bb1417141317171403171714131313141098a080a0b8a098b8b8a018b8b8a09898ffffffbfbf9fffafffffffbbffffffbf5ddbdfdf55dbdbdb5dd8dddf5d5b1fdfddffffffdfffffffdfdfcfffd7ffffff4c4c4c5040505c504c5c5c500c5c5c50bbbebab63fbebbb7bfbeabb7b7b6bbb16262820282e28262e2e28062e2e28262ad8fefaeedefefaaedededaeec6eefaee2e28062e2e282626262820282e28262 (128 * ([2767, 2811, 2847, 2919, 2927, 2943, 3007, 3071, 3239, 3279, 3355, 3375, 3615, 3791, 3871, 3943, 3951, 4031, 4095, 4263, 4303, 4319] : List ℕ).idxOf (n % 8192) + n % 1048576 / 8192) = true →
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
    n % 8192 ∈ ([4379, 4399, 4583, 4639, 4699, 4815, 4895, 4967, 4991, 5055, 5119, 5287, 5343, 5403, 5423, 5663, 5839, 5991, 5999, 6015, 6079, 6143] : List ℕ) →
    Nat.testBit 0xffffefffffffefefe7ffebffffffeeff0505c504c5c5c500c5c5c504c4c4c50431717140317171413131314101417141f7f7d576f6f6d7763777d756c7f7d7766c7f7d776f7f7d576f6f6d7763777d75c5c5c504c4c4c5040505c504c5c5c500b8a018b8b8a0989898a080a0b8a098b898a080a0b8a098b8b8a018b8b8a09898ededaeec6eefaead8fefaeedefefaaedb8a018b8b8a0989898a080a0b8a098b803171714131313141014171413171714fd7ffffffddffffffdfffffffdfdfcff56c7f7d776f7f7d576f6f6d7763777d7d8fefaeedefefaaedededaeec6eefaeaedaeec6eefaead8fefaeedefefaaeded500c5c5c504c4c4c5040505c504c5c5c5040505c504c5c5c500c5c5c504c4c4caeedefefaaedededaeec6eefaead8fef89898a080a0b8a098b8b8a018b8b8a09b5dd8dddf5d5b1fdf5ddbdfdf55dbdbd8b8b8a018b8b8a0989898a080a0b8a0940505c504c5c5c500c5c5c504c4c4c50 (128 * ([4379, 4399, 4583, 4639, 4699, 4815, 4895, 4967, 4991, 5055, 5119, 5287, 5343, 5403, 5423, 5663, 5839, 5991, 5999, 6015, 6079, 6143] : List ℕ).idxOf (n % 8192) + n % 1048576 / 8192) = true →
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
    n % 8192 ∈ ([6311, 6351, 6367, 6427, 6863, 6907, 6943, 7015, 7039, 7103, 7167, 7335, 7451, 7471, 7711, 7887, 7931, 8039, 8063, 8127, 8191] : List ℕ) →
    Nat.testBit 0xffffffffffffffffffffffffffffffff56c7f7d776f7f7d576f6f6d7763777d7262820282e28262e2e28062e2e282626fffffffbbffffffbfffffffbfbf9fffa500c5c5c504c4c4c5040505c504c5c5cffffffdfffffffdfdfcfffd7ffffffddfefaaedededaeec6eefaead8fefaeedeeefaead8fefaeedefefaaedededaeec6a098b8b8a018b8b8a0989898a080a0b855dbdbdb5dd8dddf5d5b1fdf5ddbdfdfffffffffdfffffffffffffffffffffff5c504c4c4c5040505c504c5c5c500c5cbbbebab63fbebbb7bfbeabb7b7b6bbb198b8b8a018b8b8a0989898a080a0b8a07d576f6f6d7763777d756c7f7d776f7f28062e2e282626262820282e28262e2e7d756c7f7d776f7f7d576f6f6d7763778b8a0989898a080a0b8a098b8b8a018b080a0b8a098b8b8a018b8b8a0989898abdb5dd8dddf5d5b1fdf5ddbdfdf55dbd41714131717140317171413131314101 (128 * ([6311, 6351, 6367, 6427, 6863, 6907, 6943, 7015, 7039, 7103, 7167, 7335, 7451, 7471, 7711, 7887, 7931, 8039, 8063, 8127, 8191] : List ℕ).idxOf (n % 8192) + n % 1048576 / 8192) = true →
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

private def G2 : List ℕ := [167, 207, 223, 283, 303, 487, 543, 603, 719, 763, 799, 871, 879, 895, 959, 1023]
private def X12 : List ℕ := [879, 1231, 1787, 1823, 2351, 2591, 3295, 3559, 3675]
private def X13 : List ℕ := [207, 303, 543, 719, 799, 1191, 1247, 1327, 1567, 1983, 2271, 2331, 3835, 3967, 4859, 5607, 5723, 6631, 6747, 7023, 7375, 7967, 8047]
private def B1 : List ℕ := [167, 223, 283, 487, 603, 763, 871, 895, 959, 1023, 1307, 1511, 1627, 1743, 1895, 1903, 1919, 2047, 2215, 2255, 2535, 2651]
private def B2 : List ℕ := [2767, 2811, 2847, 2919, 2927, 2943, 3007, 3071, 3239, 3279, 3355, 3375, 3615, 3791, 3871, 3943, 3951, 4031, 4095, 4263, 4303, 4319]
private def B3 : List ℕ := [4379, 4399, 4583, 4639, 4699, 4815, 4895, 4967, 4991, 5055, 5119, 5287, 5343, 5403, 5423, 5663, 5839, 5991, 5999, 6015, 6079, 6143]
private def B4 : List ℕ := [6311, 6351, 6367, 6427, 6863, 6907, 6943, 7015, 7039, 7103, 7167, 7335, 7451, 7471, 7711, 7887, 7931, 8039, 8063, 8127, 8191]

private def m1 : ℕ := 0x98b8b8a018b8b8a0989898a080a0b8a413131314101417141317171403171710a0b8a098b8b8a018b8b8a0989898a086d7763777d756c7f7d776f7f7d576f6fffffffffffffffefffffffffffffffff777d756c7f7d776f7f7d576f6f6d77632626262820282e28262e2e28062e2e28ffbfffffffbfbf9fffafffffffbbfffffdf5ddbdfdf55dbdbdb5dd8dddf5d5b1b8a0989898a080a0b8a098b8b8a018b817141317171403171714131313141014f5fffffff77ffffff7fffffff7f7f3fff6f6d7763777d756c7f7d776f7f7d576fffbfffffffbfbf9fffafffffffbbfff00c5c5c504c4c4c5040505c504c5c5c5fffffff77ffffff7fffffff7f7f3fff50a0b8a098b8b8a018b8b8a0989898a085c504c4c4c5040505c504c5c5c500c5c0b8a098b8b8a018b8b8a0989898a080adbdb5dd8dddf5d5b1fdf5ddbdfdf55db5d5b1fdf5ddbdfdf55dbdbdb5dd8dddfe7ffebffffffeeffffffefffffffefef
private def m2 : ℕ := 0x5c500c5c5c504c4c4c5040505c504c5c7141313131410141714131717140317155dbdbdb5dd8dddf5d5b1fdf5ddbdfdffffffffffffffffffffffffffffffeff28062e2e282626262820282e28262e2ec5c500c5c5c504c4c4c5040505c504c5fffffffffffffffffffffffffbffffffc4c5040505c504c5c5c500c5c5c504c47d756c7f7d776f7f7d576f6f6d776377c4c4c5040505c504c5c5c500c5c5c504c5c5c500c5c5c504c4c4c5040505c504b1bbbebab63fbebbb7bfbeabb7b7b6bb1417141317171403171714131313141098a080a0b8a098b8b8a018b8b8a09898ffffffbfbf9fffafffffffbbffffffbf5ddbdfdf55dbdbdb5dd8dddf5d5b1fdfddffffffdfffffffdfdfcfffd7ffffff4c4c4c5040505c504c5c5c500c5c5c50bbbebab63fbebbb7bfbeabb7b7b6bbb16262820282e28262e2e28062e2e28262ad8fefaeedefefaaedededaeec6eefaee2e28062e2e282626262820282e28262
private def m3 : ℕ := 0xffffefffffffefefe7ffebffffffeeff0505c504c5c5c500c5c5c504c4c4c50431717140317171413131314101417141f7f7d576f6f6d7763777d756c7f7d7766c7f7d776f7f7d576f6f6d7763777d75c5c5c504c4c4c5040505c504c5c5c500b8a018b8b8a0989898a080a0b8a098b898a080a0b8a098b8b8a018b8b8a09898ededaeec6eefaead8fefaeedefefaaedb8a018b8b8a0989898a080a0b8a098b803171714131313141014171413171714fd7ffffffddffffffdfffffffdfdfcff56c7f7d776f7f7d576f6f6d7763777d7d8fefaeedefefaaedededaeec6eefaeaedaeec6eefaead8fefaeedefefaaeded500c5c5c504c4c4c5040505c504c5c5c5040505c504c5c5c500c5c5c504c4c4caeedefefaaedededaeec6eefaead8fef89898a080a0b8a098b8b8a018b8b8a09b5dd8dddf5d5b1fdf5ddbdfdf55dbdbd8b8b8a018b8b8a0989898a080a0b8a0940505c504c5c5c500c5c5c504c4c4c50
private def m4 : ℕ := 0xffffffffffffffffffffffffffffffff56c7f7d776f7f7d576f6f6d7763777d7262820282e28262e2e28062e2e282626fffffffbbffffffbfffffffbfbf9fffa500c5c5c504c4c4c5040505c504c5c5cffffffdfffffffdfdfcfffd7ffffffddfefaaedededaeec6eefaead8fefaeedeeefaead8fefaeedefefaaedededaeec6a098b8b8a018b8b8a0989898a080a0b855dbdbdb5dd8dddf5d5b1fdf5ddbdfdfffffffffdfffffffffffffffffffffff5c504c4c4c5040505c504c5c5c500c5cbbbebab63fbebbb7bfbeabb7b7b6bbb198b8b8a018b8b8a0989898a080a0b8a07d576f6f6d7763777d756c7f7d776f7f28062e2e282626262820282e28262e2e7d756c7f7d776f7f7d576f6f6d7763778b8a0989898a080a0b8a098b8b8a018b080a0b8a098b8b8a018b8b8a0989898abdb5dd8dddf5d5b1fdf5ddbdfdf55dbd41714131717140317171413131314101

private def affLoop (r0 K e o cur p3 p2 : ℕ) : ℕ → Bool
  | 0 => false
  | rem + 1 =>
    if cur % 2 = 0 then
      let e' := e + 1
      let p2' := p2 * 2
      if K < e' then false
      else
        let cur' := cur / 2
        if p3 < p2' && p2' * cur' + p3 * 100000 < p2' * 100000 + p3 * r0 then true
        else affLoop r0 K e' o cur' p3 p2' rem
    else
      affLoop r0 K e (o + 1) (3 * cur + 1) (p3 * 3) p2 rem

private def certOk (r : ℕ) : Bool := affLoop r 20 0 0 r 1 1 35

private lemma base_split : G2.all (fun s => (List.range 8).all (fun k =>
    let x := s + 1024 * k
    decide (x % 4096 ∈ X12) || decide (x ∈ X13) ||
      decide (x ∈ B1) || decide (x ∈ B2) || decide (x ∈ B3) || decide (x ∈ B4))) = true := by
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
        3 ^ ((Finset.range m0).filter (fun i => collatzStep^[i] r % 2 = 1)).card * 100000 <
      2 ^ ((Finset.range m0).filter (fun i => collatzStep^[i] r % 2 = 0)).card * 100000 +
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
              3 ^ ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 1)).card * 100000 <
              2 ^ ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card * 2 * 100000 +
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
                3 ^ ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 1)).card * 100000 <
                2 ^ ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card * 2 * 100000 +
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

private lemma certOk_sound {n k : ℕ} {b : ℕ → Bool} {o e c : ℕ → ℕ}
    (hn : 100000 ≤ n) (hk : 2510 ≤ k)
    (ho0 : o 0 = 0) (he0 : e 0 = 0) (hc0 : c 0 = 0)
    (hcount : ∀ i < k, o (i + 1) = o i + (if b i then 1 else 0) ∧
      e (i + 1) = e i + (if b i then 0 else 1) ∧
      c (i + 1) = if b i then 3 * c i + 2 ^ e i else c i)
    (hInt : ∀ i ≤ k, let z := 3 ^ o i * n + c i
      2 ^ e i ∣ z ∧ n ≤ z / 2 ^ e i)
    (hParity : ∀ i < k, b i = decide (((3 ^ o i * n + c i) / 2 ^ e i) % 2 = 1))
    (hcert : certOk (n % 1048576) = true) :
    False := by
  have hpre := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1.prefix_eq_collatz
    n k b o e c ho0 he0 hc0 hcount hInt hParity
  have hloop := affLoop_sound (n % 1048576) 20 0 35 (by simp) (by simpa [certOk] using hcert)
  obtain ⟨m0, _h1, hm0, he, hr, hc⟩ := hloop
  have hmod : n % 2 ^ 20 = (n % 1048576) % 2 ^ 20 := by
    rw [show (2 : ℕ) ^ 20 = 1048576 by norm_num, Nat.mod_mod]
  have hlt : ∀ i < m0, ((Finset.range i).filter (fun j => collatzStep^[j] (n % 1048576) % 2 = 0)).card < 20 :=
    fun i hi => lt_of_le_of_lt (sv_mono (n % 1048576) (by omega : i ≤ m0 - 1)) he
  have hpar := (sv_terras n (n % 1048576) m0 20 hmod hlt).2
  have hdesc := sv_lin _ _ _ _ _ _ _ (sv_affine n (n % 1048576) m0 hpar) hc hr hn
  have hge := (hInt m0 (by omega)).2
  rw [(hpre m0 (by omega)).1] at hge
  omega

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro hyp1 hyp2 hyp3 hyp4 n k b o e c hn h1024 h4096 h8192 _h32768 _h65536
    hk ho he hlow hhigh ho0 he0 hc0 hcount hInt hParity h32 hbound hret
  have hmod4096 : (n % 8192) % 4096 = n % 4096 := Nat.mod_mod_of_dvd n (by decide)
  have hmod1024 : (n % 8192) % 1024 = n % 1024 := Nat.mod_mod_of_dvd n (by decide)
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
      · rcases Bool.or_eq_true_iff.mp hx1 with hx12_13 | h1
        · rcases Bool.or_eq_true_iff.mp hx12_13 with hx12 | hx13
          · rw [hmod4096] at hx12
            exact False.elim (h4096 (of_decide_eq_true hx12))
          · exact False.elim (h8192 (of_decide_eq_true hx13))
        · have hs := of_decide_eq_true h1
          have hc := List.all_eq_true.mp (List.all_eq_true.mp cover_1 (n % 8192) hs)
            (n % 1048576 / 8192) hj
          rw [hdecomp20] at hc
          rcases Bool.or_eq_true_iff.mp hc with hm | hcert
          · exact hyp1 n k b o e c hn hs hm hk ho he hlow hhigh ho0 he0 hc0 hcount hInt hParity h32 hbound hret
          · exact certOk_sound hn hk ho0 he0 hc0 hcount hInt hParity hcert
      · have hs := of_decide_eq_true h2
        have hc := List.all_eq_true.mp (List.all_eq_true.mp cover_2 (n % 8192) hs)
          (n % 1048576 / 8192) hj
        rw [hdecomp20] at hc
        rcases Bool.or_eq_true_iff.mp hc with hm | hcert
        · exact hyp2 n k b o e c hn hs hm hk ho he hlow hhigh ho0 he0 hc0 hcount hInt hParity h32 hbound hret
        · exact certOk_sound hn hk ho0 he0 hc0 hcount hInt hParity hcert
    · have hs := of_decide_eq_true h3
      have hc := List.all_eq_true.mp (List.all_eq_true.mp cover_3 (n % 8192) hs)
        (n % 1048576 / 8192) hj
      rw [hdecomp20] at hc
      rcases Bool.or_eq_true_iff.mp hc with hm | hcert
      · exact hyp3 n k b o e c hn hs hm hk ho he hlow hhigh ho0 he0 hc0 hcount hInt hParity h32 hbound hret
      · exact certOk_sound hn hk ho0 he0 hc0 hcount hInt hParity hcert
  · have hs := of_decide_eq_true h4
    have hc := List.all_eq_true.mp (List.all_eq_true.mp cover_4 (n % 8192) hs)
      (n % 1048576 / 8192) hj
    rw [hdecomp20] at hc
    rcases Bool.or_eq_true_iff.mp hc with hm | hcert
    · exact hyp4 n k b o e c hn hs hm hk ho he hlow hhigh ho0 he0 hc0 hcount hInt hParity h32 hbound hret
    · exact certOk_sound hn hk ho0 he0 hc0 hcount hInt hParity hcert

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
