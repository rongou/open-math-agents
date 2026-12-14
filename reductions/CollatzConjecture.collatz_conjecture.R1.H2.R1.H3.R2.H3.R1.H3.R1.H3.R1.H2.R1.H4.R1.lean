import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1

/-!
Reduction CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R2.H3.R1.H3.R1.H3.R1.H2.R1.H4.R1 of step H4 of CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R2.H3.R1.H3.R1.H3.R1.H2.R1
(93 surviving Collatz residue classes modulo 8192 = 2^13).

Lifts each class 7 bits to 11904 classes modulo 2^20 = 1048576, certifies 5029 classes
(42.25% eliminated; 19.53% on top of mod-65536 exclusions) via Terras cylinder
descent below n within 32 steps (for n >= 600000), and partitions the 6875 surviving classes
across H1..H4 via Nat.testBit.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1

open CollatzConjecture

def H1 : Prop :=
  ∀ n k : ℕ, 600000 ≤ n →
  n % 8192 ∈ ([239, 283, 479, 667, 671, 743, 751, 767, 831, 1263, 1279, 1307, 1407, 1503, 1639, 1691, 1695, 1767, 1775, 1791, 1959, 2043, 2255, 2287] : List ℕ) →
  (0xffdfdfcfffd7ffffffddffffffdfffff0a0b8a098b8b8a018b8b8a0989898a08c7f7d776f7f7d576f6f6d7763777d75671413131314101417141317171403171f7f7d576f6f6d7763777d756c7f7d7768262e2e28062e2e282626262820282e2c5c500c5c5c504c4c4c5040505c504c5b7bfbeabb7b7b6bbb1bbbebab63fbebb101417141317171403171714131313146f6d7763777d756c7f7d776f7f7d576faeedefefaaedededaeec6eefaead8fefbdbdb5dd8dddf5d5b1fdf5ddbdfdf55df5fffffff77ffffff7fffffff7f7f3ff5b1fdf5ddbdfdf55dbdbdb5dd8dddf5dffdfdfcfffd7ffffffddffffffdfffff2e28262e2e28062e2e28262626282028faead8fefaeedefefaaedededaeec6eeebbb7bfbeabb7b7b6bbb1bbbebab63fbfbebbb7bfbeabb7b7b6bbb1bbbebab63413131314101417141317171403171715d5b1fdf5ddbdfdf55dbdbdb5dd8dddf9898a080a0b8a098b8b8a018b8b8a098dbdb5dd8dddf5d5b1fdf5ddbdfdf55dbc5040505c504c5c5c500c5c5c504c4c4 : ℕ).testBit (([239, 283, 479, 667, 671, 743, 751, 767, 831, 1263, 1279, 1307, 1407, 1503, 1639, 1691, 1695, 1767, 1775, 1791, 1959, 2043, 2255, 2287] : List ℕ).idxOf (n % 8192) * 128 + n / 8192 % 128) = true →
  5948 ≤ k →
  collatzStep^[k] n = n →
  let e := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 0)).card
  let o := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card
  2301 ≤ o →
  3647 ≤ e →
  1054 * o < 665 * e →
  1636 * e < 2593 * o →
  3 ^ o < 2 ^ e →
  2 ^ e * n ^ o ≤ (3 * n + 1) ^ o →
  ∃ i : ℕ, collatzStep^[i] n < n

def H2 : Prop :=
  ∀ n k : ℕ, 600000 ≤ n →
  n % 8192 ∈ ([2303, 2527, 2715, 2719, 2791, 2799, 2815, 2879, 2983, 3263, 3279, 3311, 3327, 3355, 3739, 3743, 3815, 3823, 3839, 4007, 4287, 4303, 4335] : List ℕ) →
  (0xaedededaeec6eefaead8fefaeedefefa71413131314101417141317171403171062e2e282626262820282e28262e2e28262e2e28062e2e282626262820282e28ffffffbfffffffbfbf9fffafffffffbbebbb7bfbeabb7b7b6bbb1bbbebab63fba080a0b8a098b8b8a018b8b8a098989862820282e28262e2e28062e2e28262625d5b1fdf5ddbdfdf55dbdbdb5dd8dddfb1bbbebab63fbebbb7bfbeabb7b7b6bb3777d756c7f7d776f7f7d576f6f6d776fffffeeffffffefffffffefefe7ffebf1417141317171403171714131313141003171714131313141014171413171714e282626262820282e28262e2e28062e23fbebbb7bfbeabb7b7b6bbb1bbbebab68b8b8a0989898a080a0b8a098b8b8a0126262820282e28262e2e28062e2e2826faead8fefaeedefefaaedededaeec6ee2e2e28062e2e282626262820282e282671714131313141014171413171714031fffffbfbf9fffafffffffbbffffffbff262e2e28062e2e282626262820282e28 : ℕ).testBit (([2303, 2527, 2715, 2719, 2791, 2799, 2815, 2879, 2983, 3263, 3279, 3311, 3327, 3355, 3739, 3743, 3815, 3823, 3839, 4007, 4287, 4303, 4335] : List ℕ).idxOf (n % 8192) * 128 + n / 8192 % 128) = true →
  5948 ≤ k →
  collatzStep^[k] n = n →
  let e := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 0)).card
  let o := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card
  2301 ≤ o →
  3647 ≤ e →
  1054 * o < 665 * e →
  1636 * e < 2593 * o →
  3 ^ o < 2 ^ e →
  2 ^ e * n ^ o ≤ (3 * n + 1) ^ o →
  ∃ i : ℕ, collatzStep^[i] n < n

def H3 : Prop :=
  ∀ n k : ℕ, 600000 ≤ n →
  n % 8192 ∈ ([4351, 4379, 4575, 4763, 4767, 4839, 4847, 4863, 5311, 5359, 5375, 5403, 5503, 5599, 5735, 5791, 5863, 5887, 6055, 6139, 6351, 6383, 6399] : List ℕ) →
  (0x3777d756c7f7d776f7f7d576f6f6d776b7bfbeabb7b7b6bbb1bbbebab63fbebbbdb5dd8dddf5d5b1fdf5ddbdfdf55dbd03171714131313141014171413171714bbb7bfbeabb7b7b6bbb1bbbebab63fbefdfdfcfffd7ffffffddffffffdfffffffaead8fefaeedefefaaedededaeec6eeffefefe7ffebffffffeeffffffefffff014171413171714031717141313131412e282626262820282e28262e2e28062e040505c504c5c5c500c5c5c504c4c4c5ededaeec6eefaead8fefaeedefefaaed500c5c5c504c4c4c5040505c504c5c5cffffefffffffffffffffffffffffffff82e28262e2e28062e2e2826262628202ffffffbfffffffbfbf9fffafffffffbbfffffefefe7ffebffffffeeffffffeff8b8b8a0989898a080a0b8a098b8b8a01b7bfbeabb7b7b6bbb1bbbebab63fbebbfffff7fffffff7f7f3fff5fffffff77fdf55dbdbdb5dd8dddf5d5b1fdf5ddbdf40505c504c5c5c500c5c5c504c4c4c50c4c5040505c504c5c5c500c5c5c504c4 : ℕ).testBit (([4351, 4379, 4575, 4763, 4767, 4839, 4847, 4863, 5311, 5359, 5375, 5403, 5503, 5599, 5735, 5791, 5863, 5887, 6055, 6139, 6351, 6383, 6399] : List ℕ).idxOf (n % 8192) * 128 + n / 8192 % 128) = true →
  5948 ≤ k →
  collatzStep^[k] n = n →
  let e := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 0)).card
  let o := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card
  2301 ≤ o →
  3647 ≤ e →
  1054 * o < 665 * e →
  1636 * e < 2593 * o →
  3 ^ o < 2 ^ e →
  2 ^ e * n ^ o ≤ (3 * n + 1) ^ o →
  ∃ i : ℕ, collatzStep^[i] n < n

def H4 : Prop :=
  ∀ n k : ℕ, 600000 ≤ n →
  n % 8192 ∈ ([6427, 6527, 6623, 6759, 6811, 6887, 6895, 6911, 6975, 7163, 7359, 7407, 7423, 7451, 7551, 7647, 7783, 7835, 7839, 7919, 7935, 7999, 8187] : List ℕ) →
  (0x82e28262e2e28062e2e282626262820231717141313131410141714131717140ffffffffffffffffdfffffffffffffff8b8a0989898a080a0b8a098b8b8a018b576f6f6d7763777d756c7f7d776f7f7d5c500c5c5c504c4c4c5040505c504c5c2e282626262820282e28262e2e28062e04c5c5c500c5c5c504c4c4c5040505c5b8b8a0989898a080a0b8a098b8b8a018a098b8b8a018b8b8a0989898a080a0b8fddffffffdfffffffdfdfcfffd7fffffb5dd8dddf5d5b1fdf5ddbdfdf55dbdbd63fbebbb7bfbeabb7b7b6bbb1bbbebab062e2e282626262820282e28262e2e2818b8b8a0989898a080a0b8a098b8b8a0fdf5ddbdfdf55dbdbdb5dd8dddf5d5b1f7d576f6f6d7763777d756c7f7d776f7ffffffbfffffffbfbf9fffafffffffbbbebbb7bfbeabb7b7b6bbb1bbbebab63f0282e28262e2e28062e2e28262626282d776f7f7d576f6f6d7763777d756c7f7080a0b8a098b8b8a018b8b8a0989898a8b8a0989898a080a0b8a098b8b8a018b : ℕ).testBit (([6427, 6527, 6623, 6759, 6811, 6887, 6895, 6911, 6975, 7163, 7359, 7407, 7423, 7451, 7551, 7647, 7783, 7835, 7839, 7919, 7935, 7999, 8187] : List ℕ).idxOf (n % 8192) * 128 + n / 8192 % 128) = true →
  5948 ≤ k →
  collatzStep^[k] n = n →
  let e := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 0)).card
  let o := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card
  2301 ≤ o →
  3647 ≤ e →
  1054 * o < 665 * e →
  1636 * e < 2593 * o →
  3 ^ o < 2 ^ e →
  2 ^ e * n ^ o ≤ (3 * n + 1) ^ o →
  ∃ i : ℕ, collatzStep^[i] n < n

section Helpers

private def M1 : ℕ := 0xffdfdfcfffd7ffffffddffffffdfffff0a0b8a098b8b8a018b8b8a0989898a08c7f7d776f7f7d576f6f6d7763777d75671413131314101417141317171403171f7f7d576f6f6d7763777d756c7f7d7768262e2e28062e2e282626262820282e2c5c500c5c5c504c4c4c5040505c504c5b7bfbeabb7b7b6bbb1bbbebab63fbebb101417141317171403171714131313146f6d7763777d756c7f7d776f7f7d576faeedefefaaedededaeec6eefaead8fefbdbdb5dd8dddf5d5b1fdf5ddbdfdf55df5fffffff77ffffff7fffffff7f7f3ff5b1fdf5ddbdfdf55dbdbdb5dd8dddf5dffdfdfcfffd7ffffffddffffffdfffff2e28262e2e28062e2e28262626282028faead8fefaeedefefaaedededaeec6eeebbb7bfbeabb7b7b6bbb1bbbebab63fbfbebbb7bfbeabb7b7b6bbb1bbbebab63413131314101417141317171403171715d5b1fdf5ddbdfdf55dbdbdb5dd8dddf9898a080a0b8a098b8b8a018b8b8a098dbdb5dd8dddf5d5b1fdf5ddbdfdf55dbc5040505c504c5c5c500c5c5c504c4c4
private def M2 : ℕ := 0xaedededaeec6eefaead8fefaeedefefa71413131314101417141317171403171062e2e282626262820282e28262e2e28262e2e28062e2e282626262820282e28ffffffbfffffffbfbf9fffafffffffbbebbb7bfbeabb7b7b6bbb1bbbebab63fba080a0b8a098b8b8a018b8b8a098989862820282e28262e2e28062e2e28262625d5b1fdf5ddbdfdf55dbdbdb5dd8dddfb1bbbebab63fbebbb7bfbeabb7b7b6bb3777d756c7f7d776f7f7d576f6f6d776fffffeeffffffefffffffefefe7ffebf1417141317171403171714131313141003171714131313141014171413171714e282626262820282e28262e2e28062e23fbebbb7bfbeabb7b7b6bbb1bbbebab68b8b8a0989898a080a0b8a098b8b8a0126262820282e28262e2e28062e2e2826faead8fefaeedefefaaedededaeec6ee2e2e28062e2e282626262820282e282671714131313141014171413171714031fffffbfbf9fffafffffffbbffffffbff262e2e28062e2e282626262820282e28
private def M3 : ℕ := 0x3777d756c7f7d776f7f7d576f6f6d776b7bfbeabb7b7b6bbb1bbbebab63fbebbbdb5dd8dddf5d5b1fdf5ddbdfdf55dbd03171714131313141014171413171714bbb7bfbeabb7b7b6bbb1bbbebab63fbefdfdfcfffd7ffffffddffffffdfffffffaead8fefaeedefefaaedededaeec6eeffefefe7ffebffffffeeffffffefffff014171413171714031717141313131412e282626262820282e28262e2e28062e040505c504c5c5c500c5c5c504c4c4c5ededaeec6eefaead8fefaeedefefaaed500c5c5c504c4c4c5040505c504c5c5cffffefffffffffffffffffffffffffff82e28262e2e28062e2e2826262628202ffffffbfffffffbfbf9fffafffffffbbfffffefefe7ffebffffffeeffffffeff8b8b8a0989898a080a0b8a098b8b8a01b7bfbeabb7b7b6bbb1bbbebab63fbebbfffff7fffffff7f7f3fff5fffffff77fdf55dbdbdb5dd8dddf5d5b1fdf5ddbdf40505c504c5c5c500c5c5c504c4c4c50c4c5040505c504c5c5c500c5c5c504c4
private def M4 : ℕ := 0x82e28262e2e28062e2e282626262820231717141313131410141714131717140ffffffffffffffffdfffffffffffffff8b8a0989898a080a0b8a098b8b8a018b576f6f6d7763777d756c7f7d776f7f7d5c500c5c5c504c4c4c5040505c504c5c2e282626262820282e28262e2e28062e04c5c5c500c5c5c504c4c4c5040505c5b8b8a0989898a080a0b8a098b8b8a018a098b8b8a018b8b8a0989898a080a0b8fddffffffdfffffffdfdfcfffd7fffffb5dd8dddf5d5b1fdf5ddbdfdf55dbdbd63fbebbb7bfbeabb7b7b6bbb1bbbebab062e2e282626262820282e28262e2e2818b8b8a0989898a080a0b8a098b8b8a0fdf5ddbdfdf55dbdbdb5dd8dddf5d5b1f7d576f6f6d7763777d756c7f7d776f7ffffffbfffffffbfbf9fffafffffffbbbebbb7bfbeabb7b7b6bbb1bbbebab63f0282e28262e2e28062e2e28262626282d776f7f7d576f6f6d7763777d756c7f7080a0b8a098b8b8a018b8b8a0989898a8b8a0989898a080a0b8a098b8b8a018b

private def G1 : List ℕ := [239, 283, 479, 667, 671, 743, 751, 767, 831, 1263, 1279, 1307, 1407, 1503, 1639, 1691, 1695, 1767, 1775, 1791, 1959, 2043, 2255, 2287]
private def G2 : List ℕ := [2303, 2527, 2715, 2719, 2791, 2799, 2815, 2879, 2983, 3263, 3279, 3311, 3327, 3355, 3739, 3743, 3815, 3823, 3839, 4007, 4287, 4303, 4335]
private def G3 : List ℕ := [4351, 4379, 4575, 4763, 4767, 4839, 4847, 4863, 5311, 5359, 5375, 5403, 5503, 5599, 5735, 5791, 5863, 5887, 6055, 6139, 6351, 6383, 6399]
private def G4 : List ℕ := [6427, 6527, 6623, 6759, 6811, 6887, 6895, 6911, 6975, 7163, 7359, 7407, 7423, 7451, 7551, 7647, 7783, 7835, 7839, 7919, 7935, 7999, 8187]

private lemma s13_cover :
    ∀ c ∈ ([191, 207, 239, 255, 283, 383, 479, 615, 667, 671, 743, 751, 767, 831, 935, 1019] : List ℕ),
      ∀ q < 8,
        (c + 1024 * q) ∈ ([191, 207, 255, 383, 615, 935, 1019, 1215, 1231, 1855, 2239, 2331, 2431, 2663, 3067, 3455, 3551, 3687, 3903, 4091, 4479, 4711, 4927, 5031, 5115, 5327, 5787, 5871, 5951, 6335, 6815, 7079, 7375, 7911, 8103] : List ℕ) ∨
        (c + 1024 * q) ∈ G1 ++ G2 ++ G3 ++ G4 := by
  decide +kernel

private def dropsAux (r : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _ => false
  | rem + 1, m, v, e, ep, p2, p3 =>
    if 0 < m ∧ ep < 20 ∧ p3 < p2 ∧ p2 * v + p3 * 600000 < p2 * 600000 + p3 * r then true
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
    ∃ m' : ℕ,
      (∀ i < m', ((Finset.range i).filter (fun j => collatzStep^[j] r % 2 = 0)).card < 20) ∧
      3 ^ ((Finset.range m').filter (fun i => collatzStep^[i] r % 2 = 1)).card <
        2 ^ ((Finset.range m').filter (fun i => collatzStep^[i] r % 2 = 0)).card ∧
      2 ^ ((Finset.range m').filter (fun i => collatzStep^[i] r % 2 = 0)).card * collatzStep^[m'] r +
        3 ^ ((Finset.range m').filter (fun i => collatzStep^[i] r % 2 = 1)).card * 600000 <
      2 ^ ((Finset.range m').filter (fun i => collatzStep^[i] r % 2 = 0)).card * 600000 +
        3 ^ ((Finset.range m').filter (fun i => collatzStep^[i] r % 2 = 1)).card * r
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by cases h
  | rem + 1, m, v, e, ep, p2, p3, o, hv, he, ho, hep, hp2, hp3, h => by
    change (if 0 < m ∧ ep < 20 ∧ p3 < p2 ∧ p2 * v + p3 * 600000 < p2 * 600000 + p3 * r then true
      else if v % 2 = 0 then
        dropsAux r rem (m + 1) (v / 2) (e + 1) e (p2 * 2) p3
      else
        dropsAux r rem (m + 1) (3 * v + 1) e e p2 (p3 * 3)) = true at h
    split_ifs at h with hcond hev
    · refine ⟨m, ?_, ?_, ?_⟩
      · intro i hi
        exact lt_of_le_of_lt (OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1.sv_mono r (by omega : i ≤ m - 1))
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
      exact dropsAux_sound r rem (m + 1) (v / 2) (e + 1) e (p2 * 2) p3 o hv' he' ho' hep' hp2' hp3 h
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
      exact dropsAux_sound r rem (m + 1) (3 * v + 1) e e p2 (p3 * 3) (o + 1) hv' he' ho' hep' hp2 hp3' h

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

private lemma solve_group {n k : ℕ} {mask : ℕ} {gs : List ℕ}
    (hn : 600000 ≤ n)
    (hmem : n % 8192 ∈ gs)
    (hchk : checkGroups mask 0 gs = true)
    (hk : 5948 ≤ k) (hper : collatzStep^[k] n = n)
    (ho : 2301 ≤ ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card)
    (he : 3647 ≤ ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 0)).card)
    (hlow : 1054 * ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card <
      665 * ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 0)).card)
    (hhigh : 1636 * ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 0)).card <
      2593 * ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card)
    (h32 : 3 ^ ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card <
      2 ^ ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 0)).card)
    (hbound : 2 ^ ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 0)).card *
        n ^ ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card ≤
      (3 * n + 1) ^ ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card)
    (hh : ∀ n' k' : ℕ, 600000 ≤ n' →
      n' % 8192 ∈ gs →
      mask.testBit (gs.idxOf (n' % 8192) * 128 + n' / 8192 % 128) = true →
      5948 ≤ k' →
      collatzStep^[k'] n' = n' →
      let e := ((Finset.range k').filter (fun i => collatzStep^[i] n' % 2 = 0)).card
      let o := ((Finset.range k').filter (fun i => collatzStep^[i] n' % 2 = 1)).card
      2301 ≤ o → 3647 ≤ e → 1054 * o < 665 * e → 1636 * e < 2593 * o →
      3 ^ o < 2 ^ e → 2 ^ e * n' ^ o ≤ (3 * n' + 1) ^ o →
      ∃ i : ℕ, collatzStep^[i] n' < n') :
    ∃ i : ℕ, collatzStep^[i] n < n := by
  have ht : n / 8192 % 128 < 128 := Nat.mod_lt _ (by norm_num)
  have hres := checkGroups_sound mask 0 gs hchk (n % 8192) hmem (n / 8192 % 128) ht
  rw [Nat.zero_add] at hres
  rcases hres with hbit | hdrop
  · exact hh n k hn hmem hbit hk hper ho he hlow hhigh h32 hbound
  · have hb_eq : n % 8192 + 8192 * (n / 8192 % 128) = n % 1048576 := by
      have h1 : n % 1048576 % 8192 = n % 8192 := Nat.mod_mod_of_dvd n (by norm_num)
      have h2 : n % 1048576 / 8192 = n / 8192 % 128 := by
        rw [show (1048576 : ℕ) = 8192 * 128 by norm_num]
        exact Nat.mod_mul_right_div_self n 8192 128
      rw [← h1, ← h2, add_comm]
      exact Nat.div_add_mod (n % 1048576) 8192
    rw [hb_eq] at hdrop
    set r := n % 1048576
    obtain ⟨m', hlt, hr_lt, hc_lt⟩ :=
      dropsAux_sound r 35 0 r 0 0 1 1 0 rfl (by simp) (by simp) (fun h => by omega) rfl rfl hdrop
    have hmod : n % 2 ^ 20 = r % 2 ^ 20 := by
      rw [show (2 : ℕ) ^ 20 = 1048576 by norm_num]
      exact (Nat.mod_mod n 1048576).symm
    have hpar := (OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1.sv_terras n r m' 20 hmod hlt).2
    exact ⟨m', OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1.sv_lin _ _ _ _ _ _ _ (OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1.sv_affine n r m' hpar) hc_lt hr_lt hn⟩

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 n k hn h10 h13 _ _ hk hper e o ho he hlow hhigh h32 hbound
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
  · exact solve_group hn m1 groups_ok.1 hk hper ho he hlow hhigh h32 hbound h1
  · exact solve_group hn m2 groups_ok.2.1 hk hper ho he hlow hhigh h32 hbound h2
  · exact solve_group hn m3 groups_ok.2.2.1 hk hper ho he hlow hhigh h32 hbound h3
  · exact solve_group hn m4 groups_ok.2.2.2 hk hper ho he hlow hhigh h32 hbound h4

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1
