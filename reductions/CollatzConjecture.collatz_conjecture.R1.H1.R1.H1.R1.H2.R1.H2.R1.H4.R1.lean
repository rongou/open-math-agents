import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
Reduction CollatzConjecture.collatz_conjecture.R1.H1.R1.H1.R1.H2.R1.H2.R1.H4.R1 of step
CollatzConjecture.collatz_conjecture.R1.H1.R1.H1.R1.H2.R1.H2.R1.H4.

The 93 surviving classes modulo 8192 in `H4` (`G4` minus `X4`) lift to 11904 classes modulo
`2 ^ 20 = 1048576`. Kernel verification via `cylLoop` contradicts the cylinder hypothesis `hcyl`
at `k = 20` for `5029` of these `11904` classes (`42.25%` of the mod-8192
classes, subsuming all parent mod-32768/65536 exclusions plus further contracting lifts). The
remaining `6875` classes are packed into four `Nat.testBit` bitmasks `H1..H4`.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1

open CollatzConjecture

def H1 : Prop :=
  ∀ n : ℕ, 10000 ≤ n → n % 8192 ∈ ([239, 283, 479, 667, 671, 743, 751, 767, 831, 1263, 1279, 1307, 1407, 1503, 1639, 1691, 1695, 1767, 1775, 1791, 1959, 2043, 2255, 2287] : List ℕ) →
    Nat.testBit 0xffdfdfcfffd7ffffffddffffffdfffff0a0b8a098b8b8a018b8b8a0989898a08c7f7d776f7f7d576f6f6d7763777d75671413131314101417141317171403171f7f7d576f6f6d7763777d756c7f7d7768262e2e28062e2e282626262820282e2c5c500c5c5c504c4c4c5040505c504c5b7bfbeabb7b7b6bbb1bbbebab63fbebb101417141317171403171714131313146f6d7763777d756c7f7d776f7f7d576faeedefefaaedededaeec6eefaead8fefbdbdb5dd8dddf5d5b1fdf5ddbdfdf55df5fffffff77ffffff7fffffff7f7f3ff5b1fdf5ddbdfdf55dbdbdb5dd8dddf5dffdfdfcfffd7ffffffddffffffdfffff2e28262e2e28062e2e28262626282028faead8fefaeedefefaaedededaeec6eeebbb7bfbeabb7b7b6bbb1bbbebab63fbfbebbb7bfbeabb7b7b6bbb1bbbebab63413131314101417141317171403171715d5b1fdf5ddbdfdf55dbdbdb5dd8dddf9898a080a0b8a098b8b8a018b8b8a098dbdb5dd8dddf5d5b1fdf5ddbdfdf55dbc5040505c504c5c5c500c5c5c504c4c4 (128 * ([239, 283, 479, 667, 671, 743, 751, 767, 831, 1263, 1279, 1307, 1407, 1503, 1639, 1691, 1695, 1767, 1775, 1791, 1959, 2043, 2255, 2287] : List ℕ).idxOf (n % 8192) + n % 1048576 / 8192) = true →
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

def H2 : Prop :=
  ∀ n : ℕ, 10000 ≤ n → n % 8192 ∈ ([2303, 2527, 2715, 2719, 2791, 2799, 2815, 2879, 2983, 3263, 3279, 3311, 3327, 3355, 3739, 3743, 3815, 3823, 3839, 4007, 4287, 4303, 4335] : List ℕ) →
    Nat.testBit 0xaedededaeec6eefaead8fefaeedefefa71413131314101417141317171403171062e2e282626262820282e28262e2e28262e2e28062e2e282626262820282e28ffffffbfffffffbfbf9fffafffffffbbebbb7bfbeabb7b7b6bbb1bbbebab63fba080a0b8a098b8b8a018b8b8a098989862820282e28262e2e28062e2e28262625d5b1fdf5ddbdfdf55dbdbdb5dd8dddfb1bbbebab63fbebbb7bfbeabb7b7b6bb3777d756c7f7d776f7f7d576f6f6d776fffffeeffffffefffffffefefe7ffebf1417141317171403171714131313141003171714131313141014171413171714e282626262820282e28262e2e28062e23fbebbb7bfbeabb7b7b6bbb1bbbebab68b8b8a0989898a080a0b8a098b8b8a0126262820282e28262e2e28062e2e2826faead8fefaeedefefaaedededaeec6ee2e2e28062e2e282626262820282e282671714131313141014171413171714031fffffbfbf9fffafffffffbbffffffbff262e2e28062e2e282626262820282e28 (128 * ([2303, 2527, 2715, 2719, 2791, 2799, 2815, 2879, 2983, 3263, 3279, 3311, 3327, 3355, 3739, 3743, 3815, 3823, 3839, 4007, 4287, 4303, 4335] : List ℕ).idxOf (n % 8192) + n % 1048576 / 8192) = true →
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

def H3 : Prop :=
  ∀ n : ℕ, 10000 ≤ n → n % 8192 ∈ ([4351, 4379, 4575, 4763, 4767, 4839, 4847, 4863, 5311, 5359, 5375, 5403, 5503, 5599, 5735, 5791, 5863, 5887, 6055, 6139, 6351, 6383, 6399] : List ℕ) →
    Nat.testBit 0x3777d756c7f7d776f7f7d576f6f6d776b7bfbeabb7b7b6bbb1bbbebab63fbebbbdb5dd8dddf5d5b1fdf5ddbdfdf55dbd03171714131313141014171413171714bbb7bfbeabb7b7b6bbb1bbbebab63fbefdfdfcfffd7ffffffddffffffdfffffffaead8fefaeedefefaaedededaeec6eeffefefe7ffebffffffeeffffffefffff014171413171714031717141313131412e282626262820282e28262e2e28062e040505c504c5c5c500c5c5c504c4c4c5ededaeec6eefaead8fefaeedefefaaed500c5c5c504c4c4c5040505c504c5c5cffffefffffffffffffffffffffffffff82e28262e2e28062e2e2826262628202ffffffbfffffffbfbf9fffafffffffbbfffffefefe7ffebffffffeeffffffeff8b8b8a0989898a080a0b8a098b8b8a01b7bfbeabb7b7b6bbb1bbbebab63fbebbfffff7fffffff7f7f3fff5fffffff77fdf55dbdbdb5dd8dddf5d5b1fdf5ddbdf40505c504c5c5c500c5c5c504c4c4c50c4c5040505c504c5c5c500c5c5c504c4 (128 * ([4351, 4379, 4575, 4763, 4767, 4839, 4847, 4863, 5311, 5359, 5375, 5403, 5503, 5599, 5735, 5791, 5863, 5887, 6055, 6139, 6351, 6383, 6399] : List ℕ).idxOf (n % 8192) + n % 1048576 / 8192) = true →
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

def H4 : Prop :=
  ∀ n : ℕ, 10000 ≤ n → n % 8192 ∈ ([6427, 6527, 6623, 6759, 6811, 6887, 6895, 6911, 6975, 7163, 7359, 7407, 7423, 7451, 7551, 7647, 7783, 7835, 7839, 7919, 7935, 7999, 8187] : List ℕ) →
    Nat.testBit 0x82e28262e2e28062e2e282626262820231717141313131410141714131717140ffffffffffffffffdfffffffffffffff8b8a0989898a080a0b8a098b8b8a018b576f6f6d7763777d756c7f7d776f7f7d5c500c5c5c504c4c4c5040505c504c5c2e282626262820282e28262e2e28062e04c5c5c500c5c5c504c4c4c5040505c5b8b8a0989898a080a0b8a098b8b8a018a098b8b8a018b8b8a0989898a080a0b8fddffffffdfffffffdfdfcfffd7fffffb5dd8dddf5d5b1fdf5ddbdfdf55dbdbd63fbebbb7bfbeabb7b7b6bbb1bbbebab062e2e282626262820282e28262e2e2818b8b8a0989898a080a0b8a098b8b8a0fdf5ddbdfdf55dbdbdb5dd8dddf5d5b1f7d576f6f6d7763777d756c7f7d776f7ffffffbfffffffbfbf9fffafffffffbbbebbb7bfbeabb7b7b6bbb1bbbebab63f0282e28262e2e28062e2e28262626282d776f7f7d576f6f6d7763777d756c7f7080a0b8a098b8b8a018b8b8a0989898a8b8a0989898a080a0b8a098b8b8a018b (128 * ([6427, 6527, 6623, 6759, 6811, 6887, 6895, 6911, 6975, 7163, 7359, 7407, 7423, 7451, 7551, 7647, 7783, 7835, 7839, 7919, 7935, 7999, 8187] : List ℕ).idxOf (n % 8192) + n % 1048576 / 8192) = true →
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

private def G4 : List ℕ := [191, 207, 239, 255, 283, 383, 479, 615, 667, 671, 743, 751, 767, 831, 935, 1019]
private def X4 : List ℕ := [191, 207, 255, 383, 615, 935, 1019, 1215, 1231, 1855, 2239, 2331, 2431, 2663, 3067, 3455, 3551, 3687, 3903, 4091, 4479, 4711, 4927, 5031, 5115, 5327, 5787, 5871, 5951, 6335, 6815, 7079, 7375, 7911, 8103]
private def B1 : List ℕ := [239, 283, 479, 667, 671, 743, 751, 767, 831, 1263, 1279, 1307, 1407, 1503, 1639, 1691, 1695, 1767, 1775, 1791, 1959, 2043, 2255, 2287]
private def B2 : List ℕ := [2303, 2527, 2715, 2719, 2791, 2799, 2815, 2879, 2983, 3263, 3279, 3311, 3327, 3355, 3739, 3743, 3815, 3823, 3839, 4007, 4287, 4303, 4335]
private def B3 : List ℕ := [4351, 4379, 4575, 4763, 4767, 4839, 4847, 4863, 5311, 5359, 5375, 5403, 5503, 5599, 5735, 5791, 5863, 5887, 6055, 6139, 6351, 6383, 6399]
private def B4 : List ℕ := [6427, 6527, 6623, 6759, 6811, 6887, 6895, 6911, 6975, 7163, 7359, 7407, 7423, 7451, 7551, 7647, 7783, 7835, 7839, 7919, 7935, 7999, 8187]

private def m1 : ℕ := 0xffdfdfcfffd7ffffffddffffffdfffff0a0b8a098b8b8a018b8b8a0989898a08c7f7d776f7f7d576f6f6d7763777d75671413131314101417141317171403171f7f7d576f6f6d7763777d756c7f7d7768262e2e28062e2e282626262820282e2c5c500c5c5c504c4c4c5040505c504c5b7bfbeabb7b7b6bbb1bbbebab63fbebb101417141317171403171714131313146f6d7763777d756c7f7d776f7f7d576faeedefefaaedededaeec6eefaead8fefbdbdb5dd8dddf5d5b1fdf5ddbdfdf55df5fffffff77ffffff7fffffff7f7f3ff5b1fdf5ddbdfdf55dbdbdb5dd8dddf5dffdfdfcfffd7ffffffddffffffdfffff2e28262e2e28062e2e28262626282028faead8fefaeedefefaaedededaeec6eeebbb7bfbeabb7b7b6bbb1bbbebab63fbfbebbb7bfbeabb7b7b6bbb1bbbebab63413131314101417141317171403171715d5b1fdf5ddbdfdf55dbdbdb5dd8dddf9898a080a0b8a098b8b8a018b8b8a098dbdb5dd8dddf5d5b1fdf5ddbdfdf55dbc5040505c504c5c5c500c5c5c504c4c4
private def m2 : ℕ := 0xaedededaeec6eefaead8fefaeedefefa71413131314101417141317171403171062e2e282626262820282e28262e2e28262e2e28062e2e282626262820282e28ffffffbfffffffbfbf9fffafffffffbbebbb7bfbeabb7b7b6bbb1bbbebab63fba080a0b8a098b8b8a018b8b8a098989862820282e28262e2e28062e2e28262625d5b1fdf5ddbdfdf55dbdbdb5dd8dddfb1bbbebab63fbebbb7bfbeabb7b7b6bb3777d756c7f7d776f7f7d576f6f6d776fffffeeffffffefffffffefefe7ffebf1417141317171403171714131313141003171714131313141014171413171714e282626262820282e28262e2e28062e23fbebbb7bfbeabb7b7b6bbb1bbbebab68b8b8a0989898a080a0b8a098b8b8a0126262820282e28262e2e28062e2e2826faead8fefaeedefefaaedededaeec6ee2e2e28062e2e282626262820282e282671714131313141014171413171714031fffffbfbf9fffafffffffbbffffffbff262e2e28062e2e282626262820282e28
private def m3 : ℕ := 0x3777d756c7f7d776f7f7d576f6f6d776b7bfbeabb7b7b6bbb1bbbebab63fbebbbdb5dd8dddf5d5b1fdf5ddbdfdf55dbd03171714131313141014171413171714bbb7bfbeabb7b7b6bbb1bbbebab63fbefdfdfcfffd7ffffffddffffffdfffffffaead8fefaeedefefaaedededaeec6eeffefefe7ffebffffffeeffffffefffff014171413171714031717141313131412e282626262820282e28262e2e28062e040505c504c5c5c500c5c5c504c4c4c5ededaeec6eefaead8fefaeedefefaaed500c5c5c504c4c4c5040505c504c5c5cffffefffffffffffffffffffffffffff82e28262e2e28062e2e2826262628202ffffffbfffffffbfbf9fffafffffffbbfffffefefe7ffebffffffeeffffffeff8b8b8a0989898a080a0b8a098b8b8a01b7bfbeabb7b7b6bbb1bbbebab63fbebbfffff7fffffff7f7f3fff5fffffff77fdf55dbdbdb5dd8dddf5d5b1fdf5ddbdf40505c504c5c5c500c5c5c504c4c4c50c4c5040505c504c5c5c500c5c5c504c4
private def m4 : ℕ := 0x82e28262e2e28062e2e282626262820231717141313131410141714131717140ffffffffffffffffdfffffffffffffff8b8a0989898a080a0b8a098b8b8a018b576f6f6d7763777d756c7f7d776f7f7d5c500c5c5c504c4c4c5040505c504c5c2e282626262820282e28262e2e28062e04c5c5c500c5c5c504c4c4c5040505c5b8b8a0989898a080a0b8a098b8b8a018a098b8b8a018b8b8a0989898a080a0b8fddffffffdfffffffdfdfcfffd7fffffb5dd8dddf5d5b1fdf5ddbdfdf55dbdbd63fbebbb7bfbeabb7b7b6bbb1bbbebab062e2e282626262820282e28262e2e2818b8b8a0989898a080a0b8a098b8b8a0fdf5ddbdfdf55dbdbdb5dd8dddf5d5b1f7d576f6f6d7763777d756c7f7d776f7ffffffbfffffffbfbf9fffafffffffbbbebbb7bfbeabb7b7b6bbb1bbbebab63f0282e28262e2e28062e2e28262626282d776f7f7d576f6f6d7763777d756c7f7080a0b8a098b8b8a018b8b8a0989898a8b8a0989898a080a0b8a098b8b8a018b

private lemma step_even {y : ℕ} (h : y % 2 = 0) : collatzStep y = y / 2 := by
  unfold collatzStep
  split_ifs with he
  · rfl
  · exfalso; apply he; exact ⟨y / 2, by omega⟩

private lemma step_odd {y : ℕ} (h : y % 2 = 1) : collatzStep y = 3 * y + 1 := by
  unfold collatzStep
  split_ifs with he
  · obtain ⟨r, hr⟩ := he; omega
  · rfl

private def cylLoop (K e o cur p3 p2 : ℕ) : ℕ → Bool
  | 0 => false
  | rem + 1 =>
    if cur % 2 = 0 then
      let e' := e + 1
      let p2' := p2 * 2
      if K < e' then false
      else if p3 < p2' then true
      else cylLoop K e' o (cur / 2) p3 p2' rem
    else
      cylLoop K e (o + 1) (3 * cur + 1) (p3 * 3) p2 rem

private def certOk (r : ℕ) : Bool := cylLoop 20 0 0 r 1 1 35

private lemma base_split : G4.all (fun s => (List.range 8).all (fun k =>
    let x := s + 1024 * k
    decide (x ∈ X4) || decide (x ∈ B1) || decide (x ∈ B2) || decide (x ∈ B3) || decide (x ∈ B4))) = true := by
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

private lemma cylLoop_sound (r K m rem : ℕ)
    (he : ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card ≤ K)
    (h : cylLoop K
      ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card
      ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 1)).card
      (collatzStep^[m] r)
      (3 ^ ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 1)).card)
      (2 ^ ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card)
      rem = true) :
    ∃ m0, ((Finset.range m0).filter (fun i => collatzStep^[i] r % 2 = 0)).card ≤ K ∧
      3 ^ ((Finset.range m0).filter (fun i => collatzStep^[i] r % 2 = 1)).card <
        2 ^ ((Finset.range m0).filter (fun i => collatzStep^[i] r % 2 = 0)).card := by
  induction rem generalizing m with
  | zero => simp [cylLoop] at h
  | succ rem' ih =>
    have hni0 : m ∉ (Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0) := by simp
    have hni1 : m ∉ (Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 1) := by simp
    by_cases hm0 : collatzStep^[m] r % 2 = 0
    · unfold cylLoop at h
      rw [if_pos hm0] at h
      dsimp only at h
      have he1 : ((Finset.range (m + 1)).filter (fun i => collatzStep^[i] r % 2 = 0)).card =
          ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card + 1 := by
        rw [Finset.range_add_one, Finset.filter_insert, if_pos hm0, Finset.card_insert_of_notMem hni0]
      have ho1 : ((Finset.range (m + 1)).filter (fun i => collatzStep^[i] r % 2 = 1)).card =
          ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 1)).card := by
        rw [Finset.range_add_one, Finset.filter_insert, if_neg (by omega)]
      by_cases hlt : K < ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card + 1
      · rw [if_pos hlt] at h
        exact False.elim (Bool.false_ne_true h)
      · rw [if_neg hlt] at h
        have hle : ((Finset.range (m + 1)).filter (fun i => collatzStep^[i] r % 2 = 0)).card ≤ K := by omega
        by_cases hrat : 3 ^ ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 1)).card <
            2 ^ ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card * 2
        · refine ⟨m + 1, hle, ?_⟩
          rw [he1, ho1, pow_succ]
          exact hrat
        · rw [if_neg hrat] at h
          have hstep : collatzStep^[m + 1] r = collatzStep^[m] r / 2 := by
            rw [Function.iterate_succ_apply', step_even hm0]
          rw [← pow_succ, ← he1, ← ho1, ← hstep] at h
          exact ih (m + 1) hle h
    · have hm1 : collatzStep^[m] r % 2 = 1 := by omega
      unfold cylLoop at h
      rw [if_neg hm0] at h
      have he1 : ((Finset.range (m + 1)).filter (fun i => collatzStep^[i] r % 2 = 0)).card =
          ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card := by
        rw [Finset.range_add_one, Finset.filter_insert, if_neg hm0]
      have ho1 : ((Finset.range (m + 1)).filter (fun i => collatzStep^[i] r % 2 = 1)).card =
          ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 1)).card + 1 := by
        rw [Finset.range_add_one, Finset.filter_insert, if_pos hm1, Finset.card_insert_of_notMem hni1]
      have hstep : collatzStep^[m + 1] r = 3 * collatzStep^[m] r + 1 := by
        rw [Function.iterate_succ_apply', step_odd hm1]
      rw [← pow_succ, ← he1, ← ho1, ← hstep] at h
      exact ih (m + 1) (by omega) h

private lemma certOk_sound {n : ℕ} (hcert : certOk (n % 1048576) = true)
    (hcyl : ∀ k t : ℕ,
      ((Finset.range t).filter (fun i => collatzStep^[i] (n % 2 ^ k) % 2 = 0)).card ≤ k →
      2 ^ ((Finset.range t).filter (fun i => collatzStep^[i] (n % 2 ^ k) % 2 = 0)).card ≤
      3 ^ ((Finset.range t).filter (fun i => collatzStep^[i] (n % 2 ^ k) % 2 = 1)).card) :
    False := by
  have hloop := cylLoop_sound (n % 1048576) 20 0 35 (by simp) (by simpa [certOk] using hcert)
  obtain ⟨m0, he0, hratio0⟩ := hloop
  have h20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
  have h := hcyl 20 m0 (by rw [h20]; exact he0)
  rw [h20] at h
  exact absurd h (not_le.mpr hratio0)

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro hyp1 hyp2 hyp3 hyp4 n hn h1024 h8192 _h32768 _h65536 hmin hunb hcyl hlin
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
          · exact hyp1 n hn hs hm hmin hunb hcyl hlin
          · exact certOk_sound hcert hcyl
      · have hs := of_decide_eq_true h2
        have hc := List.all_eq_true.mp (List.all_eq_true.mp cover_2 (n % 8192) hs)
          (n % 1048576 / 8192) hj
        rw [hdecomp20] at hc
        rcases Bool.or_eq_true_iff.mp hc with hm | hcert
        · exact hyp2 n hn hs hm hmin hunb hcyl hlin
        · exact certOk_sound hcert hcyl
    · have hs := of_decide_eq_true h3
      have hc := List.all_eq_true.mp (List.all_eq_true.mp cover_3 (n % 8192) hs)
        (n % 1048576 / 8192) hj
      rw [hdecomp20] at hc
      rcases Bool.or_eq_true_iff.mp hc with hm | hcert
      · exact hyp3 n hn hs hm hmin hunb hcyl hlin
      · exact certOk_sound hcert hcyl
  · have hs := of_decide_eq_true h4
    have hc := List.all_eq_true.mp (List.all_eq_true.mp cover_4 (n % 8192) hs)
      (n % 1048576 / 8192) hj
    rw [hdecomp20] at hc
    rcases Bool.or_eq_true_iff.mp hc with hm | hcert
    · exact hyp4 n hn hs hm hmin hunb hcyl hlin
    · exact certOk_sound hcert hcyl

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
