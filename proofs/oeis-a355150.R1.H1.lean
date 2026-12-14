import OMAReductions.R_oeis_a355150_R1

-- Step oeis-a355150.R1.H1: projection of the merged root proof proofs/oeis-a355150.lean,
-- copied verbatim below (credit to its authors as stated in its header), with its final
-- theorem renamed from OMA.solution to OMA.rootSolution_oeis_a355150.
/-!
# Proof of OEIS A355150: Hamming weight of A354169

Follows De Vlieger, Scheuerle, Sigrist, Sloane, and Trump (2022, arXiv:2209.04108):
1. Establishes greedy `IsLeast` step selection rules (`decide_pow2_*`, `decide_pair2`,
   `decide_pair3_*`) via `testBit` extensionality without brute-force search up to `2^65`.
2. Verifies the prefix `0..96` (`S R(1) R(2)`) against `initCodes` via `decide` on small
   exponent lists, establishing `FreeState 97 66 32 33` and the block structure of `R(2)` (`49..96`).
3. Proves the uniform atom doubling transitions `vw_step` (`V, W -> V W`) and `xu_step`
   (`X U -> V W X U`) by induction across block lists, yielding the infinite decomposition
   `S R(1) R(2) ...` and showing `wt (A354169 n) ∈ {1, 2}` for all `n >= 1`.
4. Connects the resulting atom weight sequence to Scheuerle's fast doubling generator `fseqList`,
   concluding `(Nat.digits 2 (A354169 n)).sum = fseq n` for all `n`.
-/

namespace OMA.P_oeis_a355150

open OMA.S_oeis_a355150

/-! ## Section 1: Bitwise & Hamming-weight toolkit -/

private def wt (n : ℕ) : ℕ :=
  (Nat.digits 2 n).sum

private lemma land_eq_zero_iff {x y : ℕ} :
    x &&& y = 0 ↔ ∀ i, x.testBit i = false ∨ y.testBit i = false := by
  constructor
  · intro h i
    have hi := congrArg (fun z => z.testBit i) h
    rw [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hi
    exact hi
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff]
    exact h i

private lemma two_pow_land_eq_zero_iff {e y : ℕ} :
    2 ^ e &&& y = 0 ↔ y.testBit e = false := by
  rw [land_eq_zero_iff]
  constructor
  · intro h
    rcases h e with h1 | h2
    · simp at h1
    · exact h2
  · intro hy i
    by_cases hi : e = i
    · subst hi; exact Or.inr hy
    · exact Or.inl (by simp [hi])

private lemma testBit_two_pow_pair {u v i : ℕ} (huv : u < v) :
    (2 ^ u + 2 ^ v).testBit i = (decide (i = u) || decide (i = v)) := by
  rcases lt_trichotomy i v with hiv | rfl | hiv
  · rw [Nat.add_comm, Nat.testBit_two_pow_add_gt hiv, Nat.testBit_two_pow]
    have hiv' : i ≠ v := Nat.ne_of_lt hiv
    simp [hiv', eq_comm]
  · rw [Nat.add_comm, Nat.testBit_two_pow_add_eq]
    have hu : (2 ^ u).testBit i = false := by
      rw [Nat.testBit_two_pow]
      simp [Nat.ne_of_lt huv]
    simp [hu]
  · have hlt : 2 ^ u + 2 ^ v < 2 ^ i := by
      have h1 : 2 ^ u < 2 ^ v := Nat.pow_lt_pow_right (by omega) huv
      have h2 : 2 ^ (v + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hiv
      rw [Nat.pow_succ] at h2
      omega
    have hf := Nat.testBit_lt_two_pow hlt
    have hiu : i ≠ u := by omega
    have hiv' : i ≠ v := by omega
    simp [hf, hiu, hiv']

private lemma testBit_two_pow_pair_sym {u v i : ℕ} (huv : u ≠ v) :
    (2 ^ u + 2 ^ v).testBit i = (decide (i = u) || decide (i = v)) := by
  rcases lt_or_gt_of_ne huv with h | h
  · exact testBit_two_pow_pair h
  · rw [Nat.add_comm, testBit_two_pow_pair h, Bool.or_comm]

private lemma testBit_triple_ordered {a b c i : ℕ} (hab : a < b) (hbc : b < c) :
    (2 ^ a + 2 ^ b + 2 ^ c).testBit i = (decide (i = a) || decide (i = b) || decide (i = c)) := by
  rcases lt_trichotomy i c with hic | rfl | hic
  · rw [Nat.add_comm (2 ^ a + 2 ^ b) (2 ^ c), Nat.testBit_two_pow_add_gt hic,
      testBit_two_pow_pair hab]
    have hic' : i ≠ c := Nat.ne_of_lt hic
    simp [hic']
  · rw [Nat.add_comm (2 ^ a + 2 ^ b) (2 ^ i), Nat.testBit_two_pow_add_eq]
    have hab' : (2 ^ a + 2 ^ b).testBit i = false := by
      rw [testBit_two_pow_pair hab]
      have h1 : i ≠ a := by omega
      have h2 : i ≠ b := by omega
      simp [h1, h2]
    simp [hab']
  · have hlt : 2 ^ a + 2 ^ b + 2 ^ c < 2 ^ i := by
      have h1 : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hab
      have h2 : 2 ^ (b + 1) ≤ 2 ^ c := Nat.pow_le_pow_right (by omega) hbc
      have h3 : 2 ^ (c + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hic
      have hpos : 0 < 2 ^ c := Nat.two_pow_pos c
      rw [Nat.pow_succ] at h1 h2 h3
      omega
    have hf := Nat.testBit_lt_two_pow hlt
    have hia : i ≠ a := by omega
    have hib : i ≠ b := by omega
    have hic' : i ≠ c := by omega
    simp [hf, hia, hib, hic']

private lemma testBit_triple {x y z i : ℕ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (2 ^ x + 2 ^ y + 2 ^ z).testBit i = (decide (i = x) || decide (i = y) || decide (i = z)) := by
  rcases lt_or_gt_of_ne hxy with hxy' | hyx' <;>
  rcases lt_or_gt_of_ne hxz with hxz' | hzx' <;>
  rcases lt_or_gt_of_ne hyz with hyz' | hzy'
  · exact testBit_triple_ordered hxy' hyz'
  · rw [show 2 ^ x + 2 ^ y + 2 ^ z = 2 ^ x + 2 ^ z + 2 ^ y by ring]
    rw [testBit_triple_ordered hxz' hzy']
    exact (by decide : ∀ a b c : Bool, (a || c || b) = (a || b || c)) _ _ _
  · exfalso; omega
  · rw [show 2 ^ x + 2 ^ y + 2 ^ z = 2 ^ z + 2 ^ x + 2 ^ y by ring]
    rw [testBit_triple_ordered hzx' hxy']
    exact (by decide : ∀ a b c : Bool, (c || a || b) = (a || b || c)) _ _ _
  · rw [show 2 ^ x + 2 ^ y + 2 ^ z = 2 ^ y + 2 ^ x + 2 ^ z by ring]
    rw [testBit_triple_ordered hyx' hxz']
    exact (by decide : ∀ a b c : Bool, (b || a || c) = (a || b || c)) _ _ _
  · exfalso; omega
  · rw [show 2 ^ x + 2 ^ y + 2 ^ z = 2 ^ y + 2 ^ z + 2 ^ x by ring]
    rw [testBit_triple_ordered hyz' hzx']
    exact (by decide : ∀ a b c : Bool, (b || c || a) = (a || b || c)) _ _ _
  · rw [show 2 ^ x + 2 ^ y + 2 ^ z = 2 ^ z + 2 ^ y + 2 ^ x by ring]
    rw [testBit_triple_ordered hzy' hyx']
    exact (by decide : ∀ a b c : Bool, (c || b || a) = (a || b || c)) _ _ _

private lemma pair_land_eq_zero_iff {u v y : ℕ} (huv : u < v) :
    (2 ^ u + 2 ^ v) &&& y = 0 ↔ y.testBit u = false ∧ y.testBit v = false := by
  rw [land_eq_zero_iff]
  constructor
  · intro h
    constructor
    · rcases h u with h1 | h2
      · simp [testBit_two_pow_pair huv] at h1
      · exact h2
    · rcases h v with h1 | h2
      · simp [testBit_two_pow_pair huv] at h1
      · exact h2
  · intro ⟨hu, hv⟩ i
    by_cases hiu : i = u
    · subst hiu; exact Or.inr hu
    · by_cases hiv : i = v
      · subst hiv; exact Or.inr hv
      · exact Or.inl (by simp [testBit_two_pow_pair huv, hiu, hiv])

private lemma pair_lt_pow2 {u v E : ℕ} (huv : u < v) (hvE : v < E) :
    2 ^ u + 2 ^ v < 2 ^ E := by
  have h1 : 2 ^ u < 2 ^ v := Nat.pow_lt_pow_right (by omega) huv
  have h2 : 2 ^ (v + 1) ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) hvE
  rw [Nat.pow_succ] at h2
  omega

private lemma pair_lt_pair_of_fst {x y z : ℕ} (hyz : y < z) :
    2 ^ x + 2 ^ y < 2 ^ x + 2 ^ z := by
  have := Nat.pow_lt_pow_right (by omega : 1 < 2) hyz
  omega

private lemma pair_lt_pair_of_snd {x y z : ℕ} (hxy : x < y) :
    2 ^ x + 2 ^ z < 2 ^ y + 2 ^ z := by
  have := Nat.pow_lt_pow_right (by omega : 1 < 2) hxy
  omega

private lemma wt_two_pow (e : ℕ) : wt (2 ^ e) = 1 := by
  unfold wt
  induction e with
  | zero => decide
  | succ e ih =>
    have hmul : 2 ^ (e + 1) = 0 + 2 * 2 ^ e := by rw [Nat.pow_succ]; ring
    rw [hmul, Nat.digits_add 2 (by omega) 0 (2 ^ e) (by omega) (Or.inr (by positivity))]
    simp only [List.sum_cons, zero_add, ih]

private lemma wt_two_pow_pair {u v : ℕ} (huv : u < v) : wt (2 ^ u + 2 ^ v) = 2 := by
  unfold wt
  induction u generalizing v with
  | zero =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v ≠ 0)
    have hmul : 2 ^ 0 + 2 ^ (k + 1) = 1 + 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
    rw [hmul, Nat.digits_add 2 (by omega) 1 (2 ^ k) (by omega) (Or.inl (by omega))]
    have hw := wt_two_pow k
    unfold wt at hw
    simp only [List.sum_cons, hw]
  | succ u ih =>
    have hv0 : v ≠ 0 := by omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv0
    have huk : u < k := by omega
    have hmul : 2 ^ (u + 1) + 2 ^ (k + 1) = 0 + 2 * (2 ^ u + 2 ^ k) := by
      rw [Nat.pow_succ, Nat.pow_succ]; ring
    rw [hmul, Nat.digits_add 2 (by omega) 0 (2 ^ u + 2 ^ k) (by omega) (Or.inr (by positivity))]
    simpa only [List.sum_cons, zero_add] using ih huk

/-! ## Section 2: `twoUpPrefix`, `A354169`, and greedy step lemmas -/

private lemma twoUpPrefix_length (n : ℕ) : (twoUpPrefix n).length = n + 1 := by
  induction n with
  | zero => simp [twoUpPrefix]
  | succ n ih => simp [twoUpPrefix, ih]

private lemma twoUpPrefix_prefix_succ (n : ℕ) : twoUpPrefix n <+: twoUpPrefix (n + 1) :=
  ⟨[twoUpNext (twoUpPrefix n)], rfl⟩

private lemma twoUpPrefix_prefix_le {k n : ℕ} (hkn : k ≤ n) :
    twoUpPrefix k <+: twoUpPrefix n := by
  induction hkn with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (twoUpPrefix_prefix_succ _)

private lemma prefix_getD_eq {α : Type*} (d : α) {l₁ l₂ : List α} (h : l₁ <+: l₂)
    {i : ℕ} (hi : i < l₁.length) : l₁.getD i d = l₂.getD i d := by
  rcases h with ⟨t, rfl⟩
  simp [List.getD, List.getElem?_append_left hi]

private lemma twoUpPrefix_getD {k n : ℕ} (hkn : k ≤ n) :
    (twoUpPrefix n).getD k 0 = A354169 k := by
  unfold A354169
  have hk : k < (twoUpPrefix k).length := by rw [twoUpPrefix_length]; omega
  exact (prefix_getD_eq 0 (twoUpPrefix_prefix_le hkn) hk).symm

private lemma mem_twoUpPrefix_iff {n m : ℕ} :
    m ∈ twoUpPrefix n ↔ ∃ k ≤ n, A354169 k = m := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [twoUpPrefix_length] at hi
    refine ⟨i, Nat.lt_succ_iff.mp hi, ?_⟩
    rw [← twoUpPrefix_getD (Nat.lt_succ_iff.mp hi)]
    simp [List.getD, hi, twoUpPrefix_length]
  · rintro ⟨k, hkn, rfl⟩
    have hk : k < (twoUpPrefix n).length := by rw [twoUpPrefix_length]; omega
    refine ⟨k, hk, ?_⟩
    have := twoUpPrefix_getD hkn
    simpa [List.getD, hk] using this

private lemma A354169_zero : A354169 0 = 0 := by
  simp [A354169, twoUpPrefix]

private def TwoUpCand (n m : ℕ) : Prop :=
  (∀ i < n, m ≠ A354169 i) ∧ ∀ i, (n + 1) / 2 ≤ i → i < n → m &&& A354169 i = 0

private lemma twoUpCand_nonempty (n : ℕ) : {m : ℕ | TwoUpCand n m}.Nonempty := by
  let E := 1 + (Finset.range n).sup A354169
  refine ⟨2 ^ E, fun i hi => ?_, fun i _ hi => ?_⟩
  · have hle : A354169 i ≤ (Finset.range n).sup A354169 :=
      Finset.le_sup (f := A354169) (Finset.mem_range.mpr hi)
    have hlt : A354169 i < 2 ^ E :=
      lt_of_le_of_lt hle (lt_of_lt_of_le (by dsimp [E]; omega) Nat.lt_two_pow_self)
    exact ne_of_gt hlt
  · have hle : A354169 i ≤ (Finset.range n).sup A354169 :=
      Finset.le_sup (f := A354169) (Finset.mem_range.mpr hi)
    have hlt : A354169 i < 2 ^ E :=
      lt_of_le_of_lt hle (lt_of_lt_of_le (by dsimp [E]; omega) Nat.lt_two_pow_self)
    rw [two_pow_land_eq_zero_iff]
    exact Nat.testBit_lt_two_pow hlt

private lemma A354169_isLeast {n : ℕ} (hn : 1 ≤ n) :
    IsLeast {m : ℕ | TwoUpCand n m} (A354169 n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have heq : A354169 (k + 1) = twoUpNext (twoUpPrefix k) := by
    unfold A354169
    rw [twoUpPrefix]
    have hlen : (twoUpPrefix k).length = k + 1 := twoUpPrefix_length k
    simp [List.getD, hlen]
  have hset :
      {m : ℕ | m ∉ twoUpPrefix k ∧
        ∀ i, ((twoUpPrefix k).length + 1) / 2 ≤ i → i < (twoUpPrefix k).length →
          m &&& (twoUpPrefix k).getD i 0 = 0} =
      {m : ℕ | TwoUpCand (k + 1) m} := by
    ext m
    rw [twoUpPrefix_length]
    simp only [Set.mem_ofPred_eq, TwoUpCand, mem_twoUpPrefix_iff]
    constructor
    · rintro ⟨hmem, hdisj⟩
      refine ⟨fun i hi heq => hmem ⟨i, Nat.lt_succ_iff.mp hi, heq.symm⟩, fun i hi1 hi2 => ?_⟩
      have hdis := hdisj i hi1 hi2
      rwa [twoUpPrefix_getD (Nat.lt_succ_iff.mp hi2)] at hdis
    · rintro ⟨hne, hdisj⟩
      refine ⟨fun ⟨i, hik, heq⟩ => hne i (Nat.lt_succ_of_le hik) heq.symm, fun i hi1 hi2 => ?_⟩
      rw [twoUpPrefix_getD (Nat.lt_succ_iff.mp hi2)]
      exact hdisj i hi1 hi2
  rw [heq, twoUpNext, hset]
  exact ⟨Nat.sInf_mem (twoUpCand_nonempty (k + 1)), fun _ hm => Nat.sInf_le hm⟩

private lemma A354169_ne {n i : ℕ} (hi : i < n) : A354169 n ≠ A354169 i :=
  (A354169_isLeast (by omega : 1 ≤ n)).1.1 i hi

private lemma A354169_disjoint {i j : ℕ} (hi : (j + 1) / 2 ≤ i) (hij : i < j) :
    A354169 j &&& A354169 i = 0 :=
  (A354169_isLeast (by omega : 1 ≤ j)).1.2 i hi hij

private def FreeBit (n e : ℕ) : Prop :=
  ∀ i, (n + 1) / 2 ≤ i → i < n → (A354169 i).testBit e = false

private lemma freeBit_odd {m e : ℕ} (hm : 1 ≤ m) :
    FreeBit (2 * m) e ↔ FreeBit (2 * m - 1) e ∧ (A354169 (2 * m - 1)).testBit e = false := by
  unfold FreeBit
  have h1 : (2 * m - 1 + 1) / 2 = m := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  rw [h1, h2]
  constructor
  · intro h
    refine ⟨fun i hi1 hi2 => h i hi1 (by omega), h (2 * m - 1) (by omega) (by omega)⟩
  · rintro ⟨h, hlast⟩ i hi1 hi2
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by omega : i < (2 * m - 1) + 1)) with hlt | rfl
    · exact h i hi1 hlt
    · exact hlast

private lemma freeBit_even {m e : ℕ} (hm : 1 ≤ m) :
    FreeBit (2 * m + 1) e ↔
      (FreeBit (2 * m) e ∨ (A354169 m).testBit e = true) ∧ (A354169 (2 * m)).testBit e = false := by
  unfold FreeBit
  have h1 : (2 * m + 1) / 2 = m := by omega
  have h2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  rw [h1, h2]
  constructor
  · intro h
    refine ⟨?_, h (2 * m) (by omega) (by omega)⟩
    by_cases hmbit : (A354169 m).testBit e = true
    · exact Or.inr hmbit
    · left
      intro i hi1 hi2
      rcases eq_or_lt_of_le hi1 with rfl | hgt
      · exact Bool.eq_false_iff.mpr hmbit
      · exact h i hgt (by omega)
  · rintro ⟨hprev, hlast⟩ i hi1 hi2
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi2) with hlt | rfl
    · rcases hprev with hF | hmtrue
      · exact hF i (by omega) (by omega)
      · have hdis : A354169 i &&& A354169 m = 0 := A354169_disjoint (by omega) (by omega)
        have hdis' := land_eq_zero_iff.mp hdis e
        rcases hdis' with hi_f | hm_f
        · exact hi_f
        · simp [hmtrue] at hm_f
    · exact hlast

private lemma cand_testBit_free {n m E : ℕ} (hm : TwoUpCand n m) (hlt : m < 2 ^ E) {e : ℕ}
    (he : m.testBit e = true) : e < E ∧ FreeBit n e := by
  refine ⟨?_, fun i hi1 hi2 => ?_⟩
  · by_contra hge
    have he2 : E ≤ e := Nat.le_of_not_lt hge
    have hlt2 : m < 2 ^ e := lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) he2)
    have hf := Nat.testBit_lt_two_pow hlt2
    simp [he] at hf
  · have hdis := land_eq_zero_iff.mp (hm.2 i hi1 hi2) e
    rcases hdis with h1 | h2
    · simp [he] at h1
    · exact h2

private lemma two_pow_cand_upper {n E : ℕ} (hbound : ∀ k < n, A354169 k < 2 ^ E) :
    TwoUpCand n (2 ^ E) := by
  refine ⟨fun i hi => ne_of_gt (hbound i hi), fun i _ hi => ?_⟩
  rw [two_pow_land_eq_zero_iff]
  exact Nat.testBit_lt_two_pow (hbound i hi)

private lemma eq_of_testBit_zero {m : ℕ} (hm : ∀ e, m.testBit e = false) : m = 0 := by
  apply Nat.eq_of_testBit_eq
  intro e
  rw [hm e, Nat.zero_testBit]

private lemma eq_of_testBit_one {m u : ℕ} (hm0 : m ≠ 0)
    (hm : ∀ e, m.testBit e = true → e = u) : m = 2 ^ u := by
  obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hm0
  have hiu : i = u := hm i hi
  subst hiu
  apply Nat.eq_of_testBit_eq
  intro e
  rw [Nat.testBit_two_pow]
  by_cases he : i = e
  · subst he; simp [hi]
  · simp only [decide_eq_false he]
    by_contra htrue
    exact he (hm e (Bool.eq_true_of_not_eq_false htrue)).symm

private lemma eq_of_testBit_two {m u v : ℕ} (huv : u ≠ v) (hm0 : m ≠ 0)
    (hm : ∀ e, m.testBit e = true → e = u ∨ e = v) :
    m = 2 ^ u ∨ m = 2 ^ v ∨ m = 2 ^ u + 2 ^ v := by
  by_cases hu : m.testBit u = true <;> by_cases hv : m.testBit v = true
  · right; right
    apply Nat.eq_of_testBit_eq
    intro e
    rw [testBit_two_pow_pair_sym huv]
    by_cases heu : e = u
    · subst heu; simp [hu]
    · by_cases hev : e = v
      · subst hev; simp [hv]
      · simp only [heu, hev, decide_false, Bool.or_self]
        by_contra htrue
        rcases hm e (Bool.eq_true_of_not_eq_false htrue) with h | h <;> contradiction
  · left
    exact eq_of_testBit_one hm0 (fun e he => (hm e he).elim id (fun h => by rw [h] at he; simp [hv] at he))
  · right; left
    exact eq_of_testBit_one hm0 (fun e he => (hm e he).elim (fun h => by rw [h] at he; simp [hu] at he) id)
  · exfalso
    apply hm0
    apply eq_of_testBit_zero
    intro e
    by_contra htrue
    have htrue' := Bool.eq_true_of_not_eq_false htrue
    rcases hm e htrue' with rfl | rfl
    · exact hu htrue'
    · exact hv htrue'

private lemma eq_of_testBit_three {m x y z : ℕ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hm0 : m ≠ 0) (hm : ∀ e, m.testBit e = true → e = x ∨ e = y ∨ e = z) :
    m = 2 ^ x ∨ m = 2 ^ y ∨ m = 2 ^ z ∨
      m = 2 ^ x + 2 ^ y ∨ m = 2 ^ x + 2 ^ z ∨ m = 2 ^ y + 2 ^ z ∨
      m = 2 ^ x + 2 ^ y + 2 ^ z := by
  by_cases hz : m.testBit z = true
  · have hm' : ∃ m', m = m' + 2 ^ z ∧ ∀ e, m'.testBit e = true → e = x ∨ e = y := by
      -- construct `m'` via `(m &&& (2^x + 2^y))`? Better: direct `Nat.eq_of_testBit_eq` on each of 4 subcases!
      by_cases hx : m.testBit x = true <;> by_cases hy : m.testBit y = true
      · refine ⟨2 ^ x + 2 ^ y, ?_, fun e he => ?_⟩
        · apply Nat.eq_of_testBit_eq
          intro e
          rw [testBit_triple hxy hxz hyz]
          by_cases hex : e = x
          · subst hex; simp [hx]
          · by_cases hey : e = y
            · subst hey; simp [hy]
            · by_cases hez : e = z
              · subst hez; simp [hz]
              · simp only [hex, hey, hez, decide_false, Bool.or_self]
                by_contra htrue
                rcases hm e (Bool.eq_true_of_not_eq_false htrue) with h | h | h <;> contradiction
        · rw [testBit_two_pow_pair_sym hxy] at he
          simpa using he
      · refine ⟨2 ^ x, ?_, fun e he => ?_⟩
        · apply Nat.eq_of_testBit_eq
          intro e
          rw [testBit_two_pow_pair_sym hxz]
          by_cases hex : e = x
          · subst hex; simp [hx]
          · by_cases hez : e = z
            · subst hez; simp [hz]
            · simp only [hex, hez, decide_false, Bool.or_self]
              by_contra htrue
              rcases hm e (Bool.eq_true_of_not_eq_false htrue) with h | h | h
              · exact hex h
              · subst h; exact hy (Bool.eq_true_of_not_eq_false htrue)
              · exact hez h
        · rw [Nat.testBit_two_pow, decide_eq_true_eq] at he; exact Or.inl he.symm
      · refine ⟨2 ^ y, ?_, fun e he => ?_⟩
        · apply Nat.eq_of_testBit_eq
          intro e
          rw [testBit_two_pow_pair_sym hyz]
          by_cases hey : e = y
          · subst hey; simp [hy]
          · by_cases hez : e = z
            · subst hez; simp [hz]
            · simp only [hey, hez, decide_false, Bool.or_self]
              by_contra htrue
              rcases hm e (Bool.eq_true_of_not_eq_false htrue) with h | h | h
              · subst h; exact hx (Bool.eq_true_of_not_eq_false htrue)
              · exact hey h
              · exact hez h
        · rw [Nat.testBit_two_pow, decide_eq_true_eq] at he; exact Or.inr he.symm
      · refine ⟨0, ?_, fun e he => by simp [Nat.zero_testBit] at he⟩
        rw [Nat.zero_add]
        exact eq_of_testBit_one hm0 (fun e he => by
          rcases hm e he with rfl | rfl | rfl
          · simp [he] at hx
          · simp [he] at hy
          · rfl)
    rcases hm' with ⟨m', hm_eq, hm'_bits⟩
    by_cases hm'0 : m' = 0
    · rw [hm'0, Nat.zero_add] at hm_eq
      exact Or.inr (Or.inr (Or.inl hm_eq))
    · rcases eq_of_testBit_two hxy hm'0 hm'_bits with h1 | h2 | h3
      · rw [h1] at hm_eq; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hm_eq))))
      · rw [h2] at hm_eq; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hm_eq)))))
      · rw [h3] at hm_eq; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hm_eq)))))
  · rcases eq_of_testBit_two hxy hm0 (fun e he => by
        rcases hm e he with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · simp [he] at hz) with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))

/-! ### Exact `FreeState` & step selection lemmas -/

private structure FreeState (n E : ℕ) (F : List ℕ) : Prop where
  hn : 1 ≤ n
  bound : ∀ k < n, A354169 k < 2 ^ E
  hasPow : ∀ e < E, ∃ k < n, A354169 k = 2 ^ e
  freeLt : ∀ e ∈ F, e < E
  freeSpec : ∀ e < E, FreeBit n e ↔ e ∈ F

private lemma step_pow2_of_no_cand {n E : ℕ} (hn : 1 ≤ n)
    (hbound : ∀ k < n, A354169 k < 2 ^ E)
    (hnone : ∀ m < 2 ^ E, ¬ TwoUpCand n m) :
    A354169 n = 2 ^ E := by
  have hleast := A354169_isLeast hn
  have hle : A354169 n ≤ 2 ^ E := hleast.2 (two_pow_cand_upper hbound)
  by_contra hne
  exact hnone (A354169 n) (lt_of_le_of_ne hle hne) hleast.1

private lemma step_pair_of_min {n E a b : ℕ} (hn : 1 ≤ n) (hab : a < b) (_hbE : b < E)
    (hunused : ∀ k < n, A354169 k ≠ 2 ^ a + 2 ^ b)
    (hdisj : FreeBit n a ∧ FreeBit n b)
    (hmin : ∀ m < 2 ^ a + 2 ^ b, ¬ TwoUpCand n m) :
    A354169 n = 2 ^ a + 2 ^ b := by
  have hleast := A354169_isLeast hn
  have hcand : TwoUpCand n (2 ^ a + 2 ^ b) := by
    refine ⟨fun i hi => (hunused i hi).symm, fun i hi1 hi2 => ?_⟩
    rw [pair_land_eq_zero_iff hab]
    exact ⟨hdisj.1 i hi1 hi2, hdisj.2 i hi1 hi2⟩
  have hle : A354169 n ≤ 2 ^ a + 2 ^ b := hleast.2 hcand
  by_contra hne
  exact hmin (A354169 n) (lt_of_le_of_ne hle hne) hleast.1

private lemma twoUpCand_ne_zero {n : ℕ} (hn : 1 ≤ n) {m : ℕ} (hm : TwoUpCand n m) : m ≠ 0 := by
  have h0 := hm.1 0 hn
  rwa [A354169_zero] at h0

private lemma decide_pow2_empty {n E : ℕ} (hs : FreeState n E []) :
    A354169 n = 2 ^ E := by
  apply step_pow2_of_no_cand hs.hn hs.bound
  intro m hm hcand
  have hm0 := twoUpCand_ne_zero hs.hn hcand
  obtain ⟨e, he⟩ := Nat.exists_testBit_of_ne_zero hm0
  have h := cand_testBit_free hcand hm he
  simpa using (hs.freeSpec e h.1).mp h.2

private lemma decide_pow2_one {n E u : ℕ} (hs : FreeState n E [u]) :
    A354169 n = 2 ^ E := by
  apply step_pow2_of_no_cand hs.hn hs.bound
  intro m hm hcand
  have hm0 := twoUpCand_ne_zero hs.hn hcand
  have hmu : m = 2 ^ u := eq_of_testBit_one hm0 (fun e he => by
    have h := cand_testBit_free hcand hm he
    simpa using (hs.freeSpec e h.1).mp h.2)
  have huE : u < E := hs.freeLt u (by simp)
  obtain ⟨k, hkn, hk⟩ := hs.hasPow u huE
  exact hcand.1 k hkn (hmu.trans hk.symm)

private lemma decide_pow2_two {n E u v : ℕ} (huv : u ≠ v) (hs : FreeState n E [u, v])
    (hused : ∃ k < n, A354169 k = 2 ^ u + 2 ^ v) :
    A354169 n = 2 ^ E := by
  apply step_pow2_of_no_cand hs.hn hs.bound
  intro m hm hcand
  have hm0 := twoUpCand_ne_zero hs.hn hcand
  have hm_sub : ∀ e, m.testBit e = true → e = u ∨ e = v := fun e he => by
    have h := cand_testBit_free hcand hm he
    simpa using (hs.freeSpec e h.1).mp h.2
  rcases eq_of_testBit_two huv hm0 hm_sub with rfl | rfl | rfl
  · obtain ⟨k, hkn, hk⟩ := hs.hasPow u (hs.freeLt u (by simp))
    exact hcand.1 k hkn hk.symm
  · obtain ⟨k, hkn, hk⟩ := hs.hasPow v (hs.freeLt v (by simp))
    exact hcand.1 k hkn hk.symm
  · rcases hused with ⟨k, hkn, hk⟩
    exact hcand.1 k hkn hk.symm

private lemma decide_pair2 {n E u v : ℕ} (huv : u < v) (hs : FreeState n E [u, v])
    (hunused : ∀ k < n, A354169 k ≠ 2 ^ u + 2 ^ v) :
    A354169 n = 2 ^ u + 2 ^ v := by
  have huE := hs.freeLt u (by simp)
  have hvE := hs.freeLt v (by simp)
  have hfree : FreeBit n u ∧ FreeBit n v :=
    ⟨(hs.freeSpec u huE).mpr (by simp), (hs.freeSpec v hvE).mpr (by simp)⟩
  apply step_pair_of_min hs.hn huv hvE hunused hfree
  intro m hm hcand
  have hm0 := twoUpCand_ne_zero hs.hn hcand
  have hltE : m < 2 ^ E := lt_trans hm (pair_lt_pow2 huv hvE)
  have hm_sub : ∀ e, m.testBit e = true → e = u ∨ e = v := fun e he => by
    have h := cand_testBit_free hcand hltE he
    simpa using (hs.freeSpec e h.1).mp h.2
  rcases eq_of_testBit_two (Nat.ne_of_lt huv) hm0 hm_sub with rfl | rfl | rfl
  · obtain ⟨k, hkn, hk⟩ := hs.hasPow u huE
    exact hcand.1 k hkn hk.symm
  · obtain ⟨k, hkn, hk⟩ := hs.hasPow v hvE
    exact hcand.1 k hkn hk.symm
  · exact Nat.lt_irrefl _ hm

private lemma decide_pair3_ordered_first {n E x y z : ℕ} (hxy : x < y) (hyz : y < z)
    (hs : FreeState n E [x, y, z]) (hunused : ∀ k < n, A354169 k ≠ 2 ^ x + 2 ^ y) :
    A354169 n = 2 ^ x + 2 ^ y := by
  have hxE := hs.freeLt x (by simp)
  have hyE := hs.freeLt y (by simp)
  have hzE := hs.freeLt z (by simp)
  have hfree : FreeBit n x ∧ FreeBit n y :=
    ⟨(hs.freeSpec x hxE).mpr (by simp), (hs.freeSpec y hyE).mpr (by simp)⟩
  apply step_pair_of_min hs.hn hxy hyE hunused hfree
  intro m hm hcand
  have hm0 := twoUpCand_ne_zero hs.hn hcand
  have hltE : m < 2 ^ E := lt_trans hm (pair_lt_pow2 hxy hyE)
  have hm_sub : ∀ e, m.testBit e = true → e = x ∨ e = y ∨ e = z := fun e he => by
    have h := cand_testBit_free hcand hltE he
    simpa [or_assoc] using (hs.freeSpec e h.1).mp h.2
  rcases eq_of_testBit_three (by omega) (by omega) (by omega) hm0 hm_sub with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨k, hkn, hk⟩ := hs.hasPow x hxE; exact hcand.1 k hkn hk.symm
  · obtain ⟨k, hkn, hk⟩ := hs.hasPow y hyE; exact hcand.1 k hkn hk.symm
  · obtain ⟨k, hkn, hk⟩ := hs.hasPow z hzE; exact hcand.1 k hkn hk.symm
  · exact Nat.lt_irrefl _ hm
  · exact absurd hm (not_lt.mpr (Nat.le_of_lt (pair_lt_pair_of_fst hyz)))
  · have := Nat.pow_lt_pow_right (by omega : 1 < 2) (lt_trans hxy hyz)
    have := Nat.pow_lt_pow_right (by omega : 1 < 2) hyz
    omega
  · have := Nat.two_pow_pos z; omega

private lemma decide_pair3_ordered_second {n E x y z : ℕ} (hxy : x < y) (hyz : y < z)
    (hs : FreeState n E [x, y, z])
    (hxy_used : ∃ k < n, A354169 k = 2 ^ x + 2 ^ y)
    (hxz_unused : ∀ k < n, A354169 k ≠ 2 ^ x + 2 ^ z) :
    A354169 n = 2 ^ x + 2 ^ z := by
  have hxE := hs.freeLt x (by simp)
  have hyE := hs.freeLt y (by simp)
  have hzE := hs.freeLt z (by simp)
  have hxz : x < z := lt_trans hxy hyz
  have hfree : FreeBit n x ∧ FreeBit n z :=
    ⟨(hs.freeSpec x hxE).mpr (by simp), (hs.freeSpec z hzE).mpr (by simp)⟩
  apply step_pair_of_min hs.hn hxz hzE hxz_unused hfree
  intro m hm hcand
  have hm0 := twoUpCand_ne_zero hs.hn hcand
  have hltE : m < 2 ^ E := lt_trans hm (pair_lt_pow2 hxz hzE)
  have hm_sub : ∀ e, m.testBit e = true → e = x ∨ e = y ∨ e = z := fun e he => by
    have h := cand_testBit_free hcand hltE he
    simpa [or_assoc] using (hs.freeSpec e h.1).mp h.2
  rcases eq_of_testBit_three (by omega) (by omega) (by omega) hm0 hm_sub with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨k, hkn, hk⟩ := hs.hasPow x hxE; exact hcand.1 k hkn hk.symm
  · obtain ⟨k, hkn, hk⟩ := hs.hasPow y hyE; exact hcand.1 k hkn hk.symm
  · obtain ⟨k, hkn, hk⟩ := hs.hasPow z hzE; exact hcand.1 k hkn hk.symm
  · rcases hxy_used with ⟨k, hkn, hk⟩; exact hcand.1 k hkn hk.symm
  · exact Nat.lt_irrefl _ hm
  · exact absurd hm (not_lt.mpr (Nat.le_of_lt (pair_lt_pair_of_snd hxy)))
  · have := Nat.two_pow_pos y; omega

private lemma decide_pair3_anc {n E g h i : ℕ} (hgi : g < i) (hhi : h < i) (hgh : g ≠ h)
    (hs : FreeState n E [g, h, i])
    (hgh_used : ∃ k < n, A354169 k = 2 ^ g + 2 ^ h)
    (hhi_used : ∃ k < n, A354169 k = 2 ^ h + 2 ^ i)
    (hgi_unused : ∀ k < n, A354169 k ≠ 2 ^ g + 2 ^ i) :
    A354169 n = 2 ^ g + 2 ^ i := by
  have hgE := hs.freeLt g (by simp)
  have hhE := hs.freeLt h (by simp)
  have hiE := hs.freeLt i (by simp)
  have hfree : FreeBit n g ∧ FreeBit n i :=
    ⟨(hs.freeSpec g hgE).mpr (by simp), (hs.freeSpec i hiE).mpr (by simp)⟩
  apply step_pair_of_min hs.hn hgi hiE hgi_unused hfree
  intro m hm hcand
  have hm0 := twoUpCand_ne_zero hs.hn hcand
  have hltE : m < 2 ^ E := lt_trans hm (pair_lt_pow2 hgi hiE)
  have hm_sub : ∀ e, m.testBit e = true → e = g ∨ e = h ∨ e = i := fun e he => by
    have h' := cand_testBit_free hcand hltE he
    simpa [or_assoc] using (hs.freeSpec e h'.1).mp h'.2
  rcases eq_of_testBit_three hgh (Nat.ne_of_lt hgi) (Nat.ne_of_lt hhi) hm0 hm_sub with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨k, hkn, hk⟩ := hs.hasPow g hgE; exact hcand.1 k hkn hk.symm
  · obtain ⟨k, hkn, hk⟩ := hs.hasPow h hhE; exact hcand.1 k hkn hk.symm
  · obtain ⟨k, hkn, hk⟩ := hs.hasPow i hiE; exact hcand.1 k hkn hk.symm
  · rcases hgh_used with ⟨k, hkn, hk⟩; exact hcand.1 k hkn hk.symm
  · exact Nat.lt_irrefl _ hm
  · rcases hhi_used with ⟨k, hkn, hk⟩; exact hcand.1 k hkn hk.symm
  · have := Nat.two_pow_pos h; omega

/-! ### `FreeState` transitions (odd and even steps) -/

private lemma freeState_succ_bound_pow2 {n E : ℕ} (hs : FreeState n E F) (hAn : A354169 n = 2 ^ E) :
    (∀ k < n + 1, A354169 k < 2 ^ (E + 1)) ∧ (∀ e < E + 1, ∃ k < n + 1, A354169 k = 2 ^ e) := by
  have hpow : 2 ^ E < 2 ^ (E + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self E)
  refine ⟨fun k hk => ?_, fun e he => ?_⟩
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
    · exact lt_trans (hs.bound k hlt) hpow
    · rw [hAn]; exact hpow
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp he) with hlt | rfl
    · obtain ⟨k, hk, hkeq⟩ := hs.hasPow e hlt
      exact ⟨k, Nat.lt_succ_of_lt hk, hkeq⟩
    · exact ⟨n, Nat.lt_succ_self n, hAn⟩

private lemma freeState_succ_bound_pair {n E u v : ℕ} (hs : FreeState n E F)
    (huv : u < v) (hvE : v < E) (hAn : A354169 n = 2 ^ u + 2 ^ v) :
    (∀ k < n + 1, A354169 k < 2 ^ E) ∧ (∀ e < E, ∃ k < n + 1, A354169 k = 2 ^ e) := by
  refine ⟨fun k hk => ?_, fun e he => ?_⟩
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
    · exact hs.bound k hlt
    · rw [hAn]; exact pair_lt_pow2 huv hvE
  · obtain ⟨k, hk, hkeq⟩ := hs.hasPow e he
    exact ⟨k, Nat.lt_succ_of_lt hk, hkeq⟩

private lemma freeState_odd_pow2 {m E : ℕ} {F : List ℕ} (hm : 1 ≤ m)
    (hs : FreeState (2 * m - 1) E F) (hAn : A354169 (2 * m - 1) = 2 ^ E) :
    FreeState (2 * m) (E + 1) F := by
  have hbn := freeState_succ_bound_pow2 hs hAn
  have hbd : ∀ k < 2 * m, A354169 k < 2 ^ (E + 1) := fun k hk => hbn.1 k (by omega)
  have hpow : ∀ e < E + 1, ∃ k < 2 * m, A354169 k = 2 ^ e := fun e he =>
    let ⟨k, hk, hkeq⟩ := hbn.2 e he; ⟨k, by omega, hkeq⟩
  refine ⟨by omega, hbd, hpow, fun e he => Nat.lt_succ_of_lt (hs.freeLt e he), fun e he => ?_⟩
  rw [freeBit_odd hm, hAn]
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp he) with hlt | rfl
  · have hne : E ≠ e := Nat.ne_of_gt hlt
    simp [hne, hs.freeSpec e hlt]
  · simp only [Nat.testBit_two_pow, decide_true, Bool.true_eq_false, and_false, false_iff]
    intro hmem
    have := hs.freeLt e hmem
    omega

private lemma freeState_odd_pair {m E u v : ℕ} {F F' : List ℕ} (hm : 1 ≤ m)
    (hs : FreeState (2 * m - 1) E F) (huv : u < v) (hvE : v < E)
    (hAn : A354169 (2 * m - 1) = 2 ^ u + 2 ^ v)
    (hF' : ∀ e ∈ F', e < E)
    (hspec : ∀ e < E, e ∈ F' ↔ (e ∈ F ∧ e ≠ u ∧ e ≠ v)) :
    FreeState (2 * m) E F' := by
  have hbn := freeState_succ_bound_pair hs huv hvE hAn
  have hbd : ∀ k < 2 * m, A354169 k < 2 ^ E := fun k hk => hbn.1 k (by omega)
  have hpow : ∀ e < E, ∃ k < 2 * m, A354169 k = 2 ^ e := fun e he =>
    let ⟨k, hk, hkeq⟩ := hbn.2 e he; ⟨k, by omega, hkeq⟩
  refine ⟨by omega, hbd, hpow, hF', fun e he => ?_⟩
  rw [freeBit_odd hm, hAn, testBit_two_pow_pair huv, hs.freeSpec e he, hspec e he]
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]

private lemma freeState_even_pow2 {m E : ℕ} {F F' : List ℕ} (hm : 1 ≤ m)
    (hs : FreeState (2 * m) E F) (hAn : A354169 (2 * m) = 2 ^ E)
    (hF' : ∀ e ∈ F', e < E + 1)
    (hspec : ∀ e < E, e ∈ F' ↔ (e ∈ F ∨ (A354169 m).testBit e = true))
    (hEnot : E ∉ F') :
    FreeState (2 * m + 1) (E + 1) F' := by
  have hbn := freeState_succ_bound_pow2 hs hAn
  refine ⟨by omega, hbn.1, hbn.2, hF', fun e he => ?_⟩
  rw [freeBit_even hm, hAn]
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp he) with hlt | rfl
  · have hne : E ≠ e := Nat.ne_of_gt hlt
    simp [hne, hs.freeSpec e hlt, hspec e hlt]
  · simp [hEnot]

private lemma freeState_even_pair {m E u v : ℕ} {F F' : List ℕ} (hm : 1 ≤ m)
    (hs : FreeState (2 * m) E F) (huv : u < v) (hvE : v < E)
    (hAn : A354169 (2 * m) = 2 ^ u + 2 ^ v)
    (hF' : ∀ e ∈ F', e < E)
    (hspec : ∀ e < E, e ∈ F' ↔ ((e ∈ F ∨ (A354169 m).testBit e = true) ∧ e ≠ u ∧ e ≠ v)) :
    FreeState (2 * m + 1) E F' := by
  have hbn := freeState_succ_bound_pair hs huv hvE hAn
  refine ⟨by omega, hbn.1, hbn.2, hF', fun e he => ?_⟩
  rw [freeBit_even hm, hAn, testBit_two_pow_pair huv, hs.freeSpec e he, hspec e he]
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]

/-! ## Section 3: Exact finite verification of `S R(1) R(2)` (`0..96`) -/

private def initCodes : List (List ℕ) :=
  [ [], [0], [1], [2], [3], [0, 1], [4], [5],
    [6], [2, 3], [7], [8], [9], [0, 4], [10], [1, 5],
    [11], [12], [13], [2, 6], [14], [3, 7], [15], [16],
    [17], [8, 9], [18], [19], [20], [0, 10], [21], [1, 4],
    [22], [5, 11], [23], [24], [25], [12, 13], [26], [27],
    [28], [2, 14], [29], [3, 6], [30], [7, 15], [31], [32],
    [33], [16, 17], [34], [35], [36], [8, 18], [37], [9, 19],
    [38], [39], [40], [0, 20], [41], [10, 21], [42], [43],
    [44], [1, 22], [45], [4, 5], [46], [11, 23], [47], [48],
    [49], [24, 25], [50], [51], [52], [12, 26], [53], [13, 27],
    [54], [55], [56], [2, 28], [57], [14, 29], [58], [59],
    [60], [3, 30], [61], [6, 7], [62], [15, 31], [63], [64],
    [65] ]

private def codeVal : List ℕ → ℕ
  | [] => 0
  | [e] => 2 ^ e
  | [u, v] => 2 ^ u + 2 ^ v
  | _ => 0

private def isCanonCode : List ℕ → Bool
  | [] => true
  | [_] => true
  | [u, v] => decide (u < v)
  | _ => false

private lemma codeVal_inj {c₁ c₂ : List ℕ} (h1 : isCanonCode c₁ = true)
    (h2 : isCanonCode c₂ = true) (heq : codeVal c₁ = codeVal c₂) : c₁ = c₂ := by
  rcases c₁ with _ | ⟨a, _ | ⟨b, _ | ⟨z, _⟩⟩⟩ <;>
  rcases c₂ with _ | ⟨c, _ | ⟨d, _ | ⟨w, _⟩⟩⟩ <;>
  simp only [isCanonCode, Bool.false_eq_true, decide_eq_true_eq] at h1 h2
  · rfl
  · simp [codeVal] at heq; exact absurd heq (ne_of_lt (Nat.two_pow_pos c))
  · simp [codeVal] at heq; exact absurd heq (ne_of_lt (by positivity))
  · simp [codeVal] at heq
  · simp only [codeVal] at heq
    have hac := Nat.pow_right_injective (by omega : 1 < 2) heq
    subst hac; rfl
  · simp only [codeVal] at heq
    have hw := congrArg wt heq
    rw [wt_two_pow, wt_two_pow_pair h2] at hw
    omega
  · simp [codeVal] at heq
  · simp only [codeVal] at heq
    have hw := congrArg wt heq
    rw [wt_two_pow_pair h1, wt_two_pow] at hw
    omega
  · simp only [codeVal] at heq
    have ha := congrArg (fun z => z.testBit a) heq
    have hb := congrArg (fun z => z.testBit b) heq
    rw [testBit_two_pow_pair h1, testBit_two_pow_pair h2] at ha hb
    simp only [decide_true, Bool.true_or, Bool.or_true] at ha hb
    symm at ha hb
    simp only [Bool.or_eq_true, decide_eq_true_eq] at ha hb
    have hab_eq : a = c ∧ b = d := by omega
    rcases hab_eq with ⟨rfl, rfl⟩
    rfl

private lemma codeVal_lt {c : List ℕ} (hc : isCanonCode c = true) (E : ℕ)
    (hlt : c.all (fun e => decide (e < E)) = true) : codeVal c < 2 ^ E := by
  rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨z, _⟩⟩⟩
  · simp [codeVal]
  · simp only [List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq] at hlt
    exact Nat.pow_lt_pow_right (by omega) hlt
  · simp only [isCanonCode, decide_eq_true_eq] at hc
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hlt
    exact pair_lt_pow2 hc hlt.2
  · simp [isCanonCode] at hc

private lemma testBit_codeVal {c : List ℕ} (hc : isCanonCode c = true) (e : ℕ) :
    (codeVal c).testBit e = c.contains e := by
  rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨z, _⟩⟩⟩
  · simp [codeVal, Nat.zero_testBit]
  · simp [codeVal, Nat.testBit_two_pow, eq_comm]
  · simp only [isCanonCode, decide_eq_true_eq] at hc
    simp [codeVal, testBit_two_pow_pair hc]
  · simp [isCanonCode] at hc

private def freeList (prev : List (List ℕ)) (E : ℕ) : List ℕ :=
  let win := prev.drop ((prev.length + 1) / 2)
  (List.range E).filter (fun e => win.all (fun c => !c.contains e))

private def freeListRev (n : ℕ) (revPrev : List (List ℕ)) (E : ℕ) : List ℕ :=
  let win := revPrev.take (n - (n + 1) / 2)
  (List.range E).filter (fun e => win.all (fun c => !c.contains e))

private lemma freeListRev_eq (prev : List (List ℕ)) (E : ℕ) :
    freeListRev prev.length prev.reverse E = freeList prev E := by
  unfold freeListRev freeList
  apply List.filter_congr
  intro e _
  have htake : prev.reverse.take (prev.length - (prev.length + 1) / 2) =
      (prev.drop ((prev.length + 1) / 2)).reverse := by
    rw [List.reverse_drop]
  rw [htake]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_reverse]

private def endExp : List (List ℕ) → ℕ → ℕ
  | [], E => E
  | cur :: rest, E => endExp rest (if cur == [E] then E + 1 else E)

private def verifyInitRev (n : ℕ) (revPrev rem : List (List ℕ)) (E : ℕ) : Bool :=
  match rem with
  | [] => true
  | cur :: rest =>
    let F := freeListRev n revPrev E
    let stepOk :=
      if cur == [E] then
        match F with
        | [] => true
        | [_] => true
        | [u, v] => decide (u ≠ v) && revPrev.contains [u, v]
        | _ => false
      else
        match cur with
        | [u, v] =>
          decide (u < v) && !revPrev.contains [u, v] &&
          match F with
          | [a, b] => decide (a = u ∧ b = v)
          | [x, y, z] =>
            decide (x < y ∧ y < z) &&
              ((decide (u = x ∧ v = y)) ||
               (decide (u = x ∧ v = z) && revPrev.contains [x, y]))
          | _ => false
        | _ => false
    let nextE := if cur == [E] then E + 1 else E
    isCanonCode cur && cur.all (fun e => decide (e < nextE)) &&
      stepOk && verifyInitRev (n + 1) (cur :: revPrev) rest nextE

set_option maxRecDepth 4096 in
private lemma initCodes_ok :
    verifyInitRev 1 [[]] initCodes.tail 0 = true := by
  decide

private lemma initCodes_len : initCodes.length = 97 := rfl

private lemma endExp_append (r₁ r₂ : List (List ℕ)) (E : ℕ) :
    endExp (r₁ ++ r₂) E = endExp r₂ (endExp r₁ E) := by
  induction r₁ generalizing E with
  | nil => rfl
  | cons cur rest ih => exact ih _

set_option maxRecDepth 4096 in
private lemma initCodes_endExp : endExp initCodes.tail 0 = 66 := by
  have h1 : endExp (initCodes.tail.take 48) 0 = 34 := rfl
  have h2 : endExp (initCodes.tail.drop 48) 34 = 66 := rfl
  rw [← List.take_append_drop 48 initCodes.tail, endExp_append, h1, h2]

private lemma initCodes_canon : ∀ c ∈ initCodes, isCanonCode c = true :=
  fun c hc => List.all_eq_true.mp (by decide : initCodes.all isCanonCode = true) c hc

private lemma verifyInit_step {prev rem : List (List ℕ)} {E : ℕ}
    (hverify : verifyInitRev prev.length prev.reverse rem E = true)
    (hlen : 1 ≤ prev.length)
    (hprev_canon : ∀ c ∈ prev, isCanonCode c = true)
    (hprev_A : ∀ k (hk : k < prev.length), A354169 k = codeVal (prev[k]'hk))
    (hbound : ∀ k < prev.length, A354169 k < 2 ^ E)
    (hpow : ∀ e < E, ∃ k < prev.length, A354169 k = 2 ^ e) :
    (∀ k (hk : k < (prev ++ rem).length), A354169 k = codeVal ((prev ++ rem)[k]'hk)) ∧
      (∀ k < (prev ++ rem).length, A354169 k < 2 ^ endExp rem E) ∧
      (∀ e < endExp rem E, ∃ k < (prev ++ rem).length, A354169 k = 2 ^ e) := by
  induction rem generalizing prev E with
  | nil =>
    exact ⟨by simpa using hprev_A, by simpa [endExp] using hbound, by simpa [endExp] using hpow⟩
  | cons cur rest ih =>
    simp only [verifyInitRev, Bool.and_eq_true] at hverify
    rcases hverify with ⟨⟨⟨hcan, hltE⟩, hstep⟩, hrest⟩
    set n := prev.length
    set F := freeList prev E
    have hF_rev : freeListRev n prev.reverse E = F := freeListRev_eq prev E
    rw [hF_rev] at hstep
    have hFreeState : FreeState n E F := by
      refine ⟨hlen, hbound, hpow, ?_, ?_⟩
      · intro e he
        simp only [F, freeList, List.mem_filter, List.mem_range] at he
        exact he.1
      · intro e heE
        simp only [F, freeList, FreeBit, List.mem_filter, List.mem_range, heE, true_and,
          List.all_eq_true, Bool.not_eq_true']
        constructor
        · intro hfree c hc
          rw [List.mem_drop_iff_getElem] at hc
          rcases hc with ⟨i, hi, rfl⟩
          have hidx : (n + 1) / 2 + i < prev.length := by omega
          have hA := hprev_A ((n + 1) / 2 + i) hidx
          have hbit := hfree ((n + 1) / 2 + i) (by omega) hidx
          rw [hA, testBit_codeVal (hprev_canon _ (List.getElem_mem hidx))] at hbit
          simpa using hbit
        · intro hall i hi1 hi2
          have hA := hprev_A i hi2
          have hc_canon := hprev_canon _ (List.getElem_mem hi2)
          rw [hA, testBit_codeVal hc_canon]
          have hc_mem : prev[i]'hi2 ∈ prev.drop ((n + 1) / 2) := by
            rw [List.mem_drop_iff_getElem]
            exact ⟨i - (n + 1) / 2, by omega, by congr 1; omega⟩
          simpa using hall _ hc_mem
    have hrev_mem : ∀ c, prev.reverse.contains c = prev.contains c := by
      intro c; apply Bool.eq_iff_iff.mpr; simp [List.contains_eq_mem]
    simp only [hrev_mem] at hstep
    have hcur_eq : A354169 n = codeVal cur := by
      by_cases hpow2 : cur = [E]
      · subst hpow2
        simp only [beq_self_eq_true, ↓reduceIte] at hstep
        have heq : A354169 n = 2 ^ E := by
          rcases hF : F with _ | ⟨u, _ | ⟨v, _ | ⟨w, t⟩⟩⟩
          · rw [hF] at hFreeState; exact decide_pow2_empty hFreeState
          · rw [hF] at hFreeState; exact decide_pow2_one hFreeState
          · rw [hF] at hstep
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem] at hstep
            rw [hF] at hFreeState
            refine decide_pow2_two hstep.1 hFreeState ?_
            obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hstep.2
            exact ⟨k, hk, by rw [hprev_A k hk, hkeq]; rfl⟩
          · rw [hF] at hstep; simp at hstep
        simpa [codeVal] using heq
      · have hne : (cur == [E]) = false := beq_false_of_ne hpow2
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at hstep
        rcases cur with _ | ⟨u, _ | ⟨v, _ | ⟨z, _⟩⟩⟩
        · simp at hstep
        · simp at hstep
        · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
            List.contains_eq_mem, decide_eq_false_iff_not] at hstep
          rcases hstep with ⟨⟨huv, hunused_mem⟩, hFstep⟩
          have hunused : ∀ k < n, A354169 k ≠ 2 ^ u + 2 ^ v := by
            intro k hkn heq
            rw [hprev_A k hkn] at heq
            have heq' : codeVal (prev[k]'hkn) = codeVal [u, v] := heq
            have hc := codeVal_inj (hprev_canon _ (List.getElem_mem hkn)) hcan heq'
            rw [← hc] at hunused_mem
            exact hunused_mem (List.getElem_mem hkn)
          rcases hF : F with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
          · rw [hF] at hFstep; simp at hFstep
          · rw [hF] at hFstep; simp at hFstep
          · rw [hF] at hFstep
            simp only [decide_eq_true_eq] at hFstep
            rcases hFstep with ⟨rfl, rfl⟩
            rw [hF] at hFreeState
            simpa [codeVal] using decide_pair2 huv hFreeState hunused
          · rw [hF] at hFstep
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hFstep
            rcases hFstep with ⟨⟨hxy, hyz⟩, hcase⟩
            rw [hF] at hFreeState
            rcases hcase with ⟨rfl, rfl⟩ | ⟨⟨rfl, rfl⟩, hxy_mem⟩
            · exact decide_pair3_ordered_first hxy hyz hFreeState hunused
            · obtain ⟨k, hkn, hk⟩ := List.mem_iff_getElem.mp hxy_mem
              have hxy_used : ∃ k < n, A354169 k = 2 ^ u + 2 ^ b :=
                ⟨k, hkn, by rw [hprev_A k hkn, hk]; rfl⟩
              exact decide_pair3_ordered_second hxy hyz hFreeState hxy_used hunused
          · rw [hF] at hFstep; simp at hFstep
        · simp at hstep
    set nextE := if cur == [E] then E + 1 else E
    have hprev1_canon : ∀ c ∈ prev ++ [cur], isCanonCode c = true := by
      intro c hc
      rw [List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | rfl
      · exact hprev_canon c hc
      · exact hcan
    have hprev1_A : ∀ k (hk : k < (prev ++ [cur]).length),
        A354169 k = codeVal ((prev ++ [cur])[k]'hk) := by
      intro k hk
      simp only [List.length_append, List.length_singleton] at hk
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
      · rw [List.getElem_append_left hlt]
        exact hprev_A k hlt
      · rw [List.getElem_append_right (le_refl _)]
        simp [n, hcur_eq]
    have hbound1 : ∀ k < (prev ++ [cur]).length, A354169 k < 2 ^ nextE := by
      intro k hk
      simp only [List.length_append, List.length_singleton] at hk
      by_cases hpow2 : cur = [E]
      · have hne : nextE = E + 1 := by simp [nextE, hpow2]
        rw [hne]
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
        · exact lt_trans (hbound k hlt) (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self E))
        · rw [hcur_eq, hpow2]; simp [codeVal]; exact Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self E)
      · have hne : nextE = E := by simp [nextE, hpow2]
        rw [hne]
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
        · exact hbound k hlt
        · rw [hcur_eq]; exact codeVal_lt hcan E (by simpa [nextE, hpow2] using hltE)
    have hpow1 : ∀ e < nextE, ∃ k < (prev ++ [cur]).length, A354169 k = 2 ^ e := by
      intro e he
      by_cases hpow2 : cur = [E]
      · have hne : nextE = E + 1 := by simp [nextE, hpow2]
        rw [hne] at he
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp he) with hlt | rfl
        · obtain ⟨k, hkn, hk⟩ := hpow e hlt
          exact ⟨k, by simp only [List.length_append, List.length_singleton]; omega, hk⟩
        · exact ⟨n, by simp [n], by rw [hcur_eq, hpow2]; rfl⟩
      · have hne : nextE = E := by simp [nextE, hpow2]
        rw [hne] at he
        obtain ⟨k, hkn, hk⟩ := hpow e he
        exact ⟨k, by simp only [List.length_append, List.length_singleton]; omega, hk⟩
    have hrest' : verifyInitRev (prev ++ [cur]).length (prev ++ [cur]).reverse rest nextE = true := by
      simpa [List.length_append, List.length_singleton, List.reverse_append, n] using hrest
    obtain ⟨ihA, ihB, ihP⟩ := ih hrest' (by simp) hprev1_canon hprev1_A hbound1 hpow1
    refine ⟨fun k hk => ?_, fun k hk => ?_, fun e he => ?_⟩
    · have hk' : k < ((prev ++ [cur]) ++ rest).length := by simpa [List.append_assoc] using hk
      simpa [List.append_assoc] using ihA k hk'
    · exact ihB k (by simpa [List.append_assoc] using hk)
    · obtain ⟨k, hk, hkeq⟩ := ihP e he
      exact ⟨k, by simpa [List.append_assoc] using hk, hkeq⟩

private lemma A354169_init_all :
    (∀ k (hk : k < 97), A354169 k = codeVal (initCodes[k]'(by rw [initCodes_len]; exact hk))) ∧
      (∀ k < 97, A354169 k < 2 ^ 66) ∧
      (∀ e < 66, ∃ k < 97, A354169 k = 2 ^ e) := by
  have hcons : [[]] ++ initCodes.tail = initCodes := rfl
  have hok : verifyInitRev ([[]] : List (List ℕ)).length ([[]] : List (List ℕ)).reverse
      initCodes.tail 0 = true := initCodes_ok
  obtain ⟨h1, h2, h3⟩ := verifyInit_step hok (by decide) (by decide) (fun j hj => by
    have hj0 : j = 0 := by simp at hj; exact hj
    subst hj0; simp [A354169_zero, codeVal]) (fun j hj => by
    have hj0 : j = 0 := by simp at hj; exact hj
    subst hj0; simp [A354169_zero]) (fun e he => by omega)
  have hlen97 : ([[]] ++ initCodes.tail).length = 97 := by rw [hcons, initCodes_len]
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun e he => ?_⟩
  · have h1k := h1 k (by rw [hlen97]; exact hk)
    simpa only [hcons] using h1k
  · rw [← initCodes_endExp]
    exact h2 k (by rw [hlen97]; exact hk)
  · obtain ⟨k, hk, hkeq⟩ := h3 e (by rw [initCodes_endExp]; exact he)
    exact ⟨k, by rw [← hlen97]; exact hk, hkeq⟩

private lemma A354169_init {k : ℕ} (hk : k < 97) :
    A354169 k = codeVal (initCodes[k]'(by rw [initCodes_len]; exact hk)) :=
  A354169_init_all.1 k hk

/-! ## Section 4: Uniform atom doubling `R(k) -> R(k+1)` (`k >= 2`) -/

private def virginBit (N x : ℕ) : Prop :=
  ∀ k < N, (A354169 k).testBit x = true → wt (A354169 k) = 1

private def onceWithBit (N h i : ℕ) : Prop :=
  ∀ k < N, (A354169 k).testBit i = true → wt (A354169 k) = 1 ∨ A354169 k = 2 ^ h + 2 ^ i

private lemma virginBit_ne_pair {N x y : ℕ} (hy : virginBit N y) (hxy : x ≠ y) :
    ∀ k < N, A354169 k ≠ 2 ^ x + 2 ^ y := by
  intro k hk heq
  have hbit : (A354169 k).testBit y = true := by
    rw [heq, testBit_two_pow_pair_sym hxy]; simp
  have hw := hy k hk hbit
  rw [heq] at hw
  rcases lt_or_gt_of_ne hxy with hlt | hlt
  · rw [wt_two_pow_pair hlt] at hw; omega
  · rw [Nat.add_comm, wt_two_pow_pair hlt] at hw; omega

private lemma onceWithBit_ne_pair {N g h i : ℕ} (hi : onceWithBit N h i)
    (hgi : g < i) (_hhi : h < i) (hgh : g ≠ h) :
    ∀ k < N, A354169 k ≠ 2 ^ g + 2 ^ i := by
  intro k hk heq
  have hbit : (A354169 k).testBit i = true := by
    rw [heq, testBit_two_pow_pair hgi]; simp
  rcases hi k hk hbit with hw | hpair
  · rw [heq, wt_two_pow_pair hgi] at hw; omega
  · rw [heq, Nat.add_right_cancel_iff] at hpair
    exact hgh (Nat.pow_right_injective (by omega : 1 < 2) hpair)

private lemma virginBit_mono {N M x : ℕ} (h : virginBit M x) (hNM : N ≤ M) : virginBit N x :=
  fun k hk hbit => h k (lt_of_lt_of_le hk hNM) hbit

private lemma onceWithBit_mono {N M h i : ℕ} (hw : onceWithBit M h i) (hNM : N ≤ M) :
    onceWithBit N h i :=
  fun k hk hbit => hw k (lt_of_lt_of_le hk hNM) hbit

private lemma virginBit_step_pow2 {n E x : ℕ} (hbound : ∀ k < n, A354169 k < 2 ^ E)
    (hAn : A354169 n = 2 ^ E) :
    virginBit (n + 1) E ∧ (x < E → virginBit n x → virginBit (n + 1) x) := by
  refine ⟨fun k hk hbit => ?_, fun hxE hvx k hk hbit => ?_⟩
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
    · have hf := Nat.testBit_lt_two_pow (hbound k hlt)
      simp [hbit] at hf
    · rw [hAn, wt_two_pow]
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
    · exact hvx k hlt hbit
    · rw [hAn, Nat.testBit_two_pow] at hbit
      have := of_decide_eq_true hbit
      omega

private lemma virginBit_step_pair {n u v x : ℕ} (huv : u < v)
    (hAn : A354169 n = 2 ^ u + 2 ^ v) (hx : x ≠ u ∧ x ≠ v)
    (hvx : virginBit n x) : virginBit (n + 1) x := by
  intro k hk hbit
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
  · exact hvx k hlt hbit
  · rw [hAn, testBit_two_pow_pair huv] at hbit
    simp [hx.1, hx.2] at hbit

private lemma onceWithBit_step_pow2 {n E h i : ℕ} (hiE : i < E)
    (hAn : A354169 n = 2 ^ E) (hwi : onceWithBit n h i) : onceWithBit (n + 1) h i := by
  intro k hk hbit
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
  · exact hwi k hlt hbit
  · rw [hAn, Nat.testBit_two_pow] at hbit
    have := of_decide_eq_true hbit
    omega

private lemma onceWithBit_step_pair {n u v h i : ℕ} (huv : u < v)
    (hAn : A354169 n = 2 ^ u + 2 ^ v) (hi : i ≠ u ∧ i ≠ v)
    (hwi : onceWithBit n h i) : onceWithBit (n + 1) h i := by
  intro k hk hbit
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
  · exact hwi k hlt hbit
  · rw [hAn, testBit_two_pow_pair huv] at hbit
    simp [hi.1, hi.2] at hbit

private lemma onceWithBit_become {n h i : ℕ} (_hhi : h < i) (hvi : virginBit n i)
    (hAn : A354169 n = 2 ^ h + 2 ^ i) : onceWithBit (n + 1) h i := by
  intro k hk hbit
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
  · exact Or.inl (hvi k hlt hbit)
  · exact Or.inr hAn

private lemma window_preserve_testBit {N M q : ℕ} (hqN : q < N)
    (hwin : ∀ n, N ≤ n → n < M → (n + 1) / 2 ≤ q) (e : ℕ)
    (hq_bit : (A354169 q).testBit e = true) :
    ∀ n, N ≤ n → n < M → (A354169 n).testBit e = false := by
  intro n hn1 hn2
  have hdis := A354169_disjoint (hwin n hn1 hn2) (lt_of_lt_of_le hqN hn1)
  have hdis' := land_eq_zero_iff.mp hdis e
  rcases hdis' with hn_f | hq_f
  · exact hn_f
  · simp [hq_bit] at hq_f

private inductive BlockKind
  | vw (b c d e f : ℕ)
  | xu (b c d e f g h i j : ℕ)

private def BlockKind.len : BlockKind → ℕ
  | .vw .. => 6
  | .xu .. => 12

private def BlockKind.wt1Count : BlockKind → ℕ
  | .vw .. => 4
  | .xu .. => 8

private def BlockKind.lastPair : BlockKind → ℕ × ℕ
  | .vw _ _ d _ f => (f, d + 3)
  | .xu _ _ _ _ _ _ _ _ j => (j + 6, j + 7)

private def RealizesBlock (N p : ℕ) : BlockKind → Prop
  | .vw b c d e f =>
      7 ≤ p ∧ b < c ∧ c < d ∧ e < f ∧ f < d + 2 ∧
      A354169 p = 2 ^ b + 2 ^ c ∧
      A354169 (p + 1) = 2 ^ d ∧ A354169 (p + 2) = 2 ^ (d + 1) ∧ A354169 (p + 3) = 2 ^ (d + 2) ∧
      A354169 (p + 4) = 2 ^ e + 2 ^ f ∧ A354169 (p + 5) = 2 ^ (d + 3) ∧
      virginBit N d ∧ virginBit N (d + 1) ∧ virginBit N (d + 2) ∧ virginBit N (d + 3)
  | .xu b c d e f g h i j =>
      13 ≤ p ∧ b < c ∧ c < j ∧ d < e ∧ e < j + 2 ∧ f < g ∧ g < j + 4 ∧ g < i ∧ h < i ∧ i < j + 5 ∧
      A354169 p = 2 ^ b + 2 ^ c ∧
      A354169 (p + 1) = 2 ^ j ∧ A354169 (p + 2) = 2 ^ (j + 1) ∧ A354169 (p + 3) = 2 ^ (j + 2) ∧
      A354169 (p + 4) = 2 ^ d + 2 ^ e ∧ A354169 (p + 5) = 2 ^ (j + 3) ∧
      A354169 (p + 6) = 2 ^ f + 2 ^ g ∧ A354169 (p + 7) = 2 ^ (j + 4) ∧
      A354169 (p + 8) = 2 ^ h + 2 ^ i ∧
      A354169 (p + 9) = 2 ^ (j + 5) ∧ A354169 (p + 10) = 2 ^ (j + 6) ∧ A354169 (p + 11) = 2 ^ (j + 7) ∧
      virginBit N j ∧ virginBit N (j + 1) ∧ virginBit N (j + 2) ∧ virginBit N (j + 3) ∧
      virginBit N (j + 4) ∧ virginBit N (j + 5) ∧ virginBit N (j + 6) ∧ virginBit N (j + 7) ∧
      onceWithBit N h i ∧ (∃ m < p + 8, A354169 m = 2 ^ g + 2 ^ h) ∧ g ≠ h

private def RealizesBlocks (N : ℕ) : ℕ → List BlockKind → Prop
  | _, [] => True
  | p, bk :: bs => RealizesBlock N p bk ∧ RealizesBlocks N (p + bk.len) bs

private def blocksLen : List BlockKind → ℕ
  | [] => 0
  | bk :: bs => bk.len + blocksLen bs

private lemma realizations_advance {N M : ℕ} (_hNM : N ≤ M) :
    ∀ bs {p : ℕ}, p + blocksLen bs ≤ N →
      (∀ n, N ≤ n → n < M → (n + 1) / 2 ≤ p) →
      RealizesBlocks N p bs → RealizesBlocks M p bs := by
  intro bs
  induction bs with
  | nil => intro _ _ _ _; trivial
  | cons bk bs ih =>
    intro p hlen hwin hbs
    rcases hbs with ⟨hbk, hrest⟩
    have hwin_sub : ∀ q, p ≤ q → q < p + bk.len →
        ∀ n, N ≤ n → n < M → (n + 1) / 2 ≤ q := fun q hq1 _ n hn1 hn2 =>
      le_trans (hwin n hn1 hn2) hq1
    have hlen_bk : p + bk.len ≤ N := by
      have : blocksLen (bk :: bs) = bk.len + blocksLen bs := rfl
      omega
    have hextend_v : ∀ q x, p ≤ q → q < p + bk.len → A354169 q = 2 ^ x →
        virginBit N x → virginBit M x := by
      intro q x hq1 hq2 hAq hvx k hk hbit
      rcases Nat.lt_or_ge k N with hkN | hkN
      · exact hvx k hkN hbit
      · have hqN : q < N := lt_of_lt_of_le hq2 hlen_bk
        have hqbit : (A354169 q).testBit x = true := by rw [hAq, Nat.testBit_two_pow]; simp
        have hf := window_preserve_testBit hqN (hwin_sub q hq1 hq2) x hqbit k hkN hk
        simp [hf] at hbit
    have hextend_w : ∀ q h i, p ≤ q → q < p + bk.len → h < i → A354169 q = 2 ^ h + 2 ^ i →
        onceWithBit N h i → onceWithBit M h i := by
      intro q h i hq1 hq2 hhi hAq hwi k hk hbit
      rcases Nat.lt_or_ge k N with hkN | hkN
      · exact hwi k hkN hbit
      · have hqN : q < N := lt_of_lt_of_le hq2 hlen_bk
        have hqbit : (A354169 q).testBit i = true := by
          rw [hAq, testBit_two_pow_pair hhi]; simp
        have hf := window_preserve_testBit hqN (hwin_sub q hq1 hq2) i hqbit k hkN hk
        simp [hf] at hbit
    have hbk' : RealizesBlock M p bk := by
      cases bk with
      | vw b c d e f =>
        rcases hbk with ⟨hp, hbc, hcd, hef, hfd, hp0, hp1, hp2, hp3, hp4, hp5, vd, vd1, vd2, vd3⟩
        exact ⟨hp, hbc, hcd, hef, hfd, hp0, hp1, hp2, hp3, hp4, hp5,
          hextend_v (p + 1) d (by omega) (by simp [BlockKind.len]) hp1 vd,
          hextend_v (p + 2) (d + 1) (by omega) (by simp [BlockKind.len]) hp2 vd1,
          hextend_v (p + 3) (d + 2) (by omega) (by simp [BlockKind.len]) hp3 vd2,
          hextend_v (p + 5) (d + 3) (by omega) (by simp [BlockKind.len]) hp5 vd3⟩
      | xu b c d e f g h i j =>
        rcases hbk with ⟨hp, h1, h2, h3, h4, h5, h6, h7, h8, h9,
          hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11,
          vj, vj1, vj2, vj3, vj4, vj5, vj6, vj7, whi, hanc, hgh⟩
        exact ⟨hp, h1, h2, h3, h4, h5, h6, h7, h8, h9,
          hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11,
          hextend_v (p + 1) j (by omega) (by simp [BlockKind.len]) hp1 vj,
          hextend_v (p + 2) (j + 1) (by omega) (by simp [BlockKind.len]) hp2 vj1,
          hextend_v (p + 3) (j + 2) (by omega) (by simp [BlockKind.len]) hp3 vj2,
          hextend_v (p + 5) (j + 3) (by omega) (by simp [BlockKind.len]) hp5 vj3,
          hextend_v (p + 7) (j + 4) (by omega) (by simp [BlockKind.len]) hp7 vj4,
          hextend_v (p + 9) (j + 5) (by omega) (by simp [BlockKind.len]) hp9 vj5,
          hextend_v (p + 10) (j + 6) (by omega) (by simp [BlockKind.len]) hp10 vj6,
          hextend_v (p + 11) (j + 7) (by omega) (by simp [BlockKind.len]) hp11 vj7,
          hextend_w (p + 8) h i (by omega) (by simp [BlockKind.len]) h8 hp8 whi, hanc, hgh⟩
    have hwin_next : ∀ n, N ≤ n → n < M → (n + 1) / 2 ≤ p + bk.len := fun n hn1 hn2 =>
      le_trans (hwin n hn1 hn2) (by omega)
    exact ⟨hbk', ih (by unfold blocksLen at hlen; omega) hwin_next hrest⟩

/-! ### Local step macro helpers (`vw_step` and `xu_step`) -/

private lemma advance_pair_then_pow2 {m E u v : ℕ} (hm : 1 ≤ m) (huv : u < v)
    (hs : FreeState (2 * m - 1) E [u, v]) (hunused : ∀ k < 2 * m - 1, A354169 k ≠ 2 ^ u + 2 ^ v)
    (x y : ℕ) (hAm : A354169 m = 2 ^ x + 2 ^ y) (hxy : x < y) (hyE : y < E) :
    A354169 (2 * m - 1) = 2 ^ u + 2 ^ v ∧ A354169 (2 * m) = 2 ^ E ∧
      FreeState (2 * m + 1) (E + 1) [x, y] := by
  have hvE := hs.freeLt v (by simp)
  have h1 := decide_pair2 huv hs hunused
  have hs1 := freeState_odd_pair hm hs huv hvE h1 (F' := []) (by simp) (by
    intro e _
    simp only [List.not_mem_nil, List.mem_cons, or_false, false_iff]
    rintro ⟨rfl | rfl, h1, h2⟩ <;> omega)
  have h2 := decide_pow2_empty hs1
  have hs2 := freeState_even_pow2 hm hs1 h2 (F' := [x, y])
    (fun e he => by simp at he; rcases he with rfl | rfl <;> omega)
    (fun e _ => by simp [hAm, testBit_two_pow_pair hxy])
    (by simp; omega)
  exact ⟨h1, h2, hs2⟩

private lemma advance_used_pair_pow2s {m E x y d : ℕ} (hm : 1 ≤ m) (hxy : x < y) (hdE : d < E)
    (hs : FreeState (2 * m + 1) E [x, y])
    (hused : ∃ k < 2 * m + 1, A354169 k = 2 ^ x + 2 ^ y)
    (hAm1 : A354169 (m + 1) = 2 ^ d) :
    A354169 (2 * m + 1) = 2 ^ E ∧ A354169 (2 * m + 2) = 2 ^ (E + 1) ∧
      FreeState (2 * m + 3) (E + 2) [x, y, d] := by
  have hxE := hs.freeLt x (by simp)
  have hyE := hs.freeLt y (by simp)
  have h1 := decide_pow2_two (Nat.ne_of_lt hxy) hs hused
  have hm1 : 1 ≤ m + 1 := by omega
  have hs1 := freeState_odd_pow2 hm1 hs (by simpa [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] using h1)
  have hused2 : ∃ k < 2 * m + 2, A354169 k = 2 ^ x + 2 ^ y :=
    let ⟨k, hk, hkeq⟩ := hused; ⟨k, by omega, hkeq⟩
  have h2 := decide_pow2_two (Nat.ne_of_lt hxy) (by simpa [show 2 * (m + 1) = 2 * m + 2 by omega] using hs1) hused2
  have hs2 := freeState_even_pow2 hm1 (by simpa [show 2 * (m + 1) = 2 * m + 2 by omega] using hs1) h2
    (F' := [x, y, d])
    (fun e he => by simp at he; rcases he with rfl | rfl | rfl <;> omega)
    (fun e _ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, hAm1, Nat.testBit_two_pow,
        decide_eq_true_eq]
      tauto)
    (by simp; omega)
  exact ⟨h1, h2, by simpa [show 2 * (m + 1) + 1 = 2 * m + 3 by omega] using hs2⟩

private lemma advance_pair_then_pow2_to_one {m E u v d : ℕ} (hm : 1 ≤ m) (huv : u < v) (hdE : d < E)
    (hs : FreeState (2 * m - 1) E [u, v]) (hunused : ∀ k < 2 * m - 1, A354169 k ≠ 2 ^ u + 2 ^ v)
    (hAm : A354169 m = 2 ^ d) :
    A354169 (2 * m - 1) = 2 ^ u + 2 ^ v ∧ A354169 (2 * m) = 2 ^ E ∧
      FreeState (2 * m + 1) (E + 1) [d] := by
  have hvE := hs.freeLt v (by simp)
  have h1 := decide_pair2 huv hs hunused
  have hs1 := freeState_odd_pair hm hs huv hvE h1 (F' := []) (by simp) (by
    intro e _
    simp only [List.not_mem_nil, List.mem_cons, or_false, false_iff]
    rintro ⟨rfl | rfl, h1, h2⟩ <;> omega)
  have h2 := decide_pow2_empty hs1
  have hs2 := freeState_even_pow2 hm hs1 h2 (F' := [d])
    (fun e he => by simp at he; subst he; omega)
    (fun e _ => by
      simp only [List.mem_singleton, List.mem_nil_iff, false_or, hAm, Nat.testBit_two_pow,
        decide_eq_true_eq]
      exact eq_comm)
    (by simp; omega)
  exact ⟨h1, h2, hs2⟩

private lemma pair_unused_of_pow2_in_range {n _E a b : ℕ}
    (_hva : virginBit n a) (hvb : virginBit n b) (hab : a < b) :
    ∀ k < n, A354169 k ≠ 2 ^ a + 2 ^ b :=
  virginBit_ne_pair hvb (Nat.ne_of_lt hab)

private lemma advance_triple_then_pow2_general {m E x y z : ℕ} {F' : List ℕ} (hm : 1 ≤ m)
    (hxy : x < y) (hyz : y < z)
    (hs : FreeState (2 * m + 3) E [x, y, z])
    (hxy_used : ∃ k < 2 * m + 3, A354169 k = 2 ^ x + 2 ^ y)
    (hxz_unused : ∀ k < 2 * m + 3, A354169 k ≠ 2 ^ x + 2 ^ z)
    (hF' : ∀ e ∈ F', e < E + 1)
    (hspec : ∀ e < E, e ∈ F' ↔ (e = y ∨ (A354169 (m + 2)).testBit e = true))
    (hEnot : E ∉ F') :
    A354169 (2 * m + 3) = 2 ^ x + 2 ^ z ∧ A354169 (2 * m + 4) = 2 ^ E ∧
      FreeState (2 * m + 5) (E + 1) F' := by
  have hyE := hs.freeLt y (by simp)
  have hzE := hs.freeLt z (by simp)
  have h1 := decide_pair3_ordered_second hxy hyz hs hxy_used hxz_unused
  have hm2 : 1 ≤ m + 2 := by omega
  have hs1 := freeState_odd_pair hm2
    (by simpa [show 2 * (m + 2) - 1 = 2 * m + 3 by omega] using hs)
    (lt_trans hxy hyz) hzE
    (by simpa [show 2 * (m + 2) - 1 = 2 * m + 3 by omega] using h1)
    (F' := [y]) (fun e he => by simp at he; subst he; exact hyE) (fun e _ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro rfl; exact ⟨Or.inr (Or.inl rfl), by omega, by omega⟩
      · rintro ⟨rfl | rfl | rfl, h1, h2⟩ <;> [contradiction; rfl; contradiction])
  have h2 := decide_pow2_one (by simpa [show 2 * (m + 2) = 2 * m + 4 by omega] using hs1)
  have hs2 := freeState_even_pow2 hm2
    (by simpa [show 2 * (m + 2) = 2 * m + 4 by omega] using hs1) h2 hF'
    (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact hspec e he)
    hEnot
  exact ⟨h1, h2, by simpa [show 2 * (m + 2) + 1 = 2 * m + 5 by omega] using hs2⟩

private lemma advance_triple_then_pow2 {m E x y z w : ℕ} (hm : 1 ≤ m)
    (hxy : x < y) (hyz : y < z) (hwE : w < E)
    (hs : FreeState (2 * m + 3) E [x, y, z])
    (hxy_used : ∃ k < 2 * m + 3, A354169 k = 2 ^ x + 2 ^ y)
    (hxz_unused : ∀ k < 2 * m + 3, A354169 k ≠ 2 ^ x + 2 ^ z)
    (hAm2 : A354169 (m + 2) = 2 ^ w) :
    A354169 (2 * m + 3) = 2 ^ x + 2 ^ z ∧ A354169 (2 * m + 4) = 2 ^ E ∧
      FreeState (2 * m + 5) (E + 1) [y, w] := by
  have hyE := hs.freeLt y (by simp)
  exact advance_triple_then_pow2_general hm hxy hyz hs hxy_used hxz_unused
    (fun e he => by simp at he; rcases he with rfl | rfl <;> omega)
    (fun e _ => by simp [hAm2, Nat.testBit_two_pow, eq_comm])
    (by simp; omega)

private lemma advance_one_then_pair {m E x y z : ℕ} (hm : 1 ≤ m) (hyz : y < z)
    (hxE : x < E) (hyE : y < E) (hzE : z < E)
    (hs : FreeState (2 * m + 1) E [x])
    (hAm1 : A354169 (m + 1) = 2 ^ y + 2 ^ z)
    {F' : List ℕ} (hF' : ∀ e ∈ F', e = x ∨ e = y ∨ e = z)
    (hF'_rev : ∀ e, (e = x ∨ e = y ∨ e = z) → e ∈ F') :
    A354169 (2 * m + 1) = 2 ^ E ∧ A354169 (2 * m + 2) = 2 ^ (E + 1) ∧
      FreeState (2 * m + 3) (E + 2) F' := by
  have h1 := decide_pow2_one hs
  have hm1 : 1 ≤ m + 1 := by omega
  have hs1 := freeState_odd_pow2 hm1 hs (by simpa [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] using h1)
  have h2 := decide_pow2_one (by simpa [show 2 * (m + 1) = 2 * m + 2 by omega] using hs1)
  have hs2 := freeState_even_pow2 hm1
    (by simpa [show 2 * (m + 1) = 2 * m + 2 by omega] using hs1) h2
    (F' := F')
    (fun e he => by rcases hF' e he with rfl | rfl | rfl <;> omega)
    (fun e _ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, hAm1, testBit_two_pow_pair hyz,
        Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · intro he; exact hF' e he
      · intro he; exact hF'_rev e he)
    (fun hmem => by rcases hF' (E + 1) hmem with h | h | h <;> omega)
  exact ⟨h1, h2, by simpa [show 2 * (m + 1) + 1 = 2 * m + 3 by omega] using hs2⟩

private lemma virgin_lift {n m x : ℕ} (_hnm : n ≤ m) (hv : virginBit n x)
    (hno : ∀ k, n ≤ k → k < m → (A354169 k).testBit x = false) : virginBit m x := by
  intro k hk hbit
  rcases Nat.lt_or_ge k n with hkn | hkn
  · exact hv k hkn hbit
  · have := hno k hkn hk
    simp [this] at hbit

private lemma bound_succ_of_lt {idx B : ℕ} (hidx : 1 ≤ idx)
    (hpre : ∀ k < idx - 1, A354169 k < B) (hlast : A354169 (idx - 1) < B) :
    ∀ k < idx, A354169 k < B := by
  intro k hk
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by omega : k < (idx - 1) + 1)) with hlt | rfl
  · exact hpre k hlt
  · exact hlast

private lemma bound_le_pow {n e₁ e₂ : ℕ} (hle : e₁ ≤ e₂)
    (h : ∀ k < n, A354169 k < 2 ^ e₁) : ∀ k < n, A354169 k < 2 ^ e₂ :=
  fun k hk => lt_of_lt_of_le (h k hk) (Nat.pow_le_pow_right (by omega) hle)

private lemma virgin_window {idx M e_val : ℕ} (hM : idx < M) (hidx : M ≤ 2 * idx + 1)
    (hAidx : A354169 idx = 2 ^ e_val) (hbd : ∀ k < idx, A354169 k < 2 ^ e_val) :
    virginBit M e_val := by
  have hv_base : virginBit (idx + 1) e_val := (virginBit_step_pow2 (x := 0) hbd hAidx).1
  refine virgin_lift (by omega) hv_base (fun k hk1 hk2 => ?_)
  have hwin : ∀ n, idx + 1 ≤ n → n < M → (n + 1) / 2 ≤ idx := fun n _ _ => by omega
  exact window_preserve_testBit (Nat.lt_succ_self idx) hwin e_val
    (by rw [hAidx, Nat.testBit_two_pow]; simp) k hk1 hk2

private lemma vw_step {p E t u b c d e f : ℕ}
    (hs : FreeState (2 * p - 1) E [t, u]) (htu : t < u)
    (hunused : ∀ k < 2 * p - 1, A354169 k ≠ 2 ^ t + 2 ^ u)
    (hblk : RealizesBlock (2 * p - 1) p (.vw b c d e f)) :
    FreeState (2 * p + 11) (E + 8) [f, d + 3] ∧
      RealizesBlock (2 * p + 11) (2 * p - 1) (.vw t u E b d) ∧
      RealizesBlock (2 * p + 11) (2 * p + 5) (.vw c (d + 1) (E + 4) e (d + 2)) ∧
      ∀ k < 2 * p + 11, A354169 k ≠ 2 ^ f + 2 ^ (d + 3) := by
  rcases hblk with ⟨hp7, hbc, hcd, hef, hfd, hp0, hp1, hp2, hp3, hp4, hp5, vd, vd1, vd2, vd3⟩
  have hp1_pos : 1 ≤ p := by omega
  have hltE := hs.bound
  have pow_lt_of : ∀ k x, k < 2 * p - 1 → A354169 k = 2 ^ x → x < E := fun k x hk hAk => by
    have := hltE k hk; rw [hAk] at this
    exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp this
  have hd_lt : d < E := pow_lt_of (p + 1) d (by omega) hp1
  have hd1_lt : d + 1 < E := pow_lt_of (p + 2) (d + 1) (by omega) hp2
  have hd2_lt : d + 2 < E := pow_lt_of (p + 3) (d + 2) (by omega) hp3
  have hd3_lt : d + 3 < E := pow_lt_of (p + 5) (d + 3) (by omega) hp5
  have hcE : c < E := lt_trans hcd hd_lt
  have htu_lt : u < E := hs.freeLt u (by simp)
  -- Steps `2p-1 .. 2p`: `[t, u]`, `[E]`, free `[b, c]`
  obtain ⟨h2p_1, h2p, hs1⟩ := advance_pair_then_pow2 hp1_pos htu hs hunused b c hp0 hbc hcE
  -- Steps `2p+1 .. 2p+2`: `[E+1]`, `[E+2]`, free `[b, c, d]`
  have hbc_used : ∃ k < 2 * p + 1, A354169 k = 2 ^ b + 2 ^ c := ⟨p, by omega, hp0⟩
  obtain ⟨h2p1, h2p2, hs2⟩ := advance_used_pair_pow2s hp1_pos hbc (by omega : d < E + 1) hs1 hbc_used hp1
  -- Lift `virginBit` on `d` to `2p + 3`:
  have vd_2p3 : virginBit (2 * p + 3) d := virgin_lift (by omega) vd (fun k hk1 hk2 =>
    window_preserve_testBit (by omega : p + 1 < 2 * p - 1)
      (fun n _ hn2 => by omega) d (by rw [hp1, Nat.testBit_two_pow]; simp) k hk1 hk2)
  have hbd_unused : ∀ k < 2 * p + 3, A354169 k ≠ 2 ^ b + 2 ^ d :=
    virginBit_ne_pair vd_2p3 (by omega)
  -- Steps `2p+3 .. 2p+4`: `[b, d]`, `[E+3]`, free `[c, d+1]`
  have hbc_used2 : ∃ k < 2 * p + 3, A354169 k = 2 ^ b + 2 ^ c := ⟨p, by omega, hp0⟩
  obtain ⟨h2p3, h2p4, hs3⟩ := advance_triple_then_pow2 hp1_pos hbc hcd (by omega : d + 1 < E + 3)
    hs2 hbc_used2 hbd_unused hp2
  -- Lift `virginBit` on `d + 1` to `2p + 5`:
  have vd1_2p5 : virginBit (2 * p + 5) (d + 1) := virgin_lift (by omega) vd1 (fun k hk1 hk2 =>
    window_preserve_testBit (by omega : p + 2 < 2 * p - 1)
      (fun n _ hn2 => by omega) (d + 1) (by rw [hp2, Nat.testBit_two_pow]; simp) k hk1 hk2)
  have hcd1_unused : ∀ k < 2 * p + 5, A354169 k ≠ 2 ^ c + 2 ^ (d + 1) :=
    virginBit_ne_pair vd1_2p5 (by omega)
  -- Steps `2p+5 .. 2p+6` (`m = p + 3`): `[c, d+1]`, `[E+4]`, free `[d+2]`
  have hp3_pos : 1 ≤ p + 3 := by omega
  have hs3' : FreeState (2 * (p + 3) - 1) (E + 4) [c, d + 1] := by
    simpa [show 2 * (p + 3) - 1 = 2 * p + 5 by omega] using hs3
  have hcd1_unused' : ∀ k < 2 * (p + 3) - 1, A354169 k ≠ 2 ^ c + 2 ^ (d + 1) := by
    simpa [show 2 * (p + 3) - 1 = 2 * p + 5 by omega] using hcd1_unused
  obtain ⟨h2p5, h2p6, hs4⟩ := advance_pair_then_pow2_to_one hp3_pos (by omega : c < d + 1)
    (by omega : d + 2 < E + 4) hs3' hcd1_unused' hp3
  -- Steps `2p+7 .. 2p+8`: `[E+5]`, `[E+6]`, free `[e, f, d+2]`
  have he_lt : e < E + 5 := by omega
  have hf_lt : f < E + 5 := by omega
  obtain ⟨h2p7, h2p8, hs5⟩ := advance_one_then_pair hp3_pos hef (by omega : d + 2 < E + 5)
    he_lt hf_lt (by simpa [show 2 * (p + 3) + 1 = 2 * p + 7 by omega] using hs4) hp4
    (F' := [e, f, d + 2])
    (fun x hx => by simp at hx; tauto) (fun x hx => by simp; tauto)
  have h2p7' : A354169 (2 * p + 7) = 2 ^ (E + 5) := by
    simpa [show 2 * (p + 3) + 1 = 2 * p + 7 by omega] using h2p7
  have h2p8' : A354169 (2 * p + 8) = 2 ^ (E + 6) := by
    simpa [show 2 * (p + 3) + 2 = 2 * p + 8 by omega] using h2p8
  have hbd7 : ∀ k < 2 * p + 7, A354169 k < 2 ^ (E + 5) := by
    simpa [show 2 * (p + 3) + 1 = 2 * p + 7 by omega] using hs4.bound
  have hE6_bd : ∀ k < 2 * p + 8, A354169 k < 2 ^ (E + 6) :=
    bound_succ_of_lt (by omega)
      (bound_le_pow (by omega : E + 5 ≤ E + 6) hbd7)
      (by rw [show 2 * p + 8 - 1 = 2 * p + 7 by omega, h2p7']
          exact Nat.pow_lt_pow_right (by omega) (by omega))
  -- Lift `virginBit` on `d + 2` to `2p + 7`, then `2p + 8`, then `2p + 9`:
  have vd2_2p7 : virginBit (2 * p + 7) (d + 2) := virgin_lift (by omega) vd2 (fun k hk1 hk2 =>
    window_preserve_testBit (by omega : p + 3 < 2 * p - 1)
      (fun n _ hn2 => by omega) (d + 2) (by rw [hp3, Nat.testBit_two_pow]; simp) k hk1 hk2)
  have vd2_2p8 : virginBit (2 * p + 8) (d + 2) :=
    (virginBit_step_pow2 hbd7 h2p7').2 (by omega : d + 2 < E + 5) vd2_2p7
  have vd2_2p9 : virginBit (2 * p + 9) (d + 2) :=
    (virginBit_step_pow2 hE6_bd h2p8').2 (by omega : d + 2 < E + 6) vd2_2p8
  have hed2_unused : ∀ k < 2 * p + 9, A354169 k ≠ 2 ^ e + 2 ^ (d + 2) :=
    virginBit_ne_pair vd2_2p9 (by omega)
  have hef_used : ∃ k < 2 * (p + 3) + 3, A354169 k = 2 ^ e + 2 ^ f := ⟨p + 4, by omega, hp4⟩
  -- Steps `2p+9 .. 2p+10`: `[e, d+2]`, `[E+7]`, free `[f, d+3]`
  obtain ⟨h2p9, h2p10, hs6⟩ := advance_triple_then_pow2 hp3_pos hef hfd (by omega : d + 3 < E + 7)
    (by simpa [show 2 * (p + 3) + 3 = 2 * p + 9 by omega] using hs5) hef_used
    (by simpa [show 2 * (p + 3) + 3 = 2 * p + 9 by omega] using hed2_unused) hp5
  have h2p5' : A354169 (2 * p + 5) = 2 ^ c + 2 ^ (d + 1) := by
    simpa [show 2 * (p + 3) - 1 = 2 * p + 5 by omega] using h2p5
  have h2p6' : A354169 (2 * p + 6) = 2 ^ (E + 4) := by
    simpa [show 2 * (p + 3) = 2 * p + 6 by omega] using h2p6
  have h2p9' : A354169 (2 * p + 9) = 2 ^ e + 2 ^ (d + 2) := by
    simpa [show 2 * (p + 3) + 3 = 2 * p + 9 by omega] using h2p9
  have h2p10' : A354169 (2 * p + 10) = 2 ^ (E + 7) := by
    simpa [show 2 * (p + 3) + 4 = 2 * p + 10 by omega] using h2p10
  have hs6' : FreeState (2 * p + 11) (E + 8) [f, d + 3] := by
    simpa [show 2 * (p + 3) + 5 = 2 * p + 11 by omega, show E + 7 + 1 = E + 8 by omega] using hs6
  -- `virginBit` on `E..E+7` up to `2p+11`:
  have hE0_bd : ∀ k < 2 * p, A354169 k < 2 ^ E :=
    bound_succ_of_lt (by omega)
      (by simpa [show 2 * p - 1 = (2 * p - 1) by rfl] using hs.bound)
      (by rw [show 2 * p - 1 = (2 * p - 1) by rfl, h2p_1]; exact pair_lt_pow2 htu htu_lt)
  have hE0 : virginBit (2 * p + 11) E :=
    virgin_window (by omega) (by omega) h2p hE0_bd
  have hE1 : virginBit (2 * p + 11) (E + 1) :=
    virgin_window (by omega) (by omega) h2p1 hs1.bound
  have hE2_bd : ∀ k < 2 * p + 2, A354169 k < 2 ^ (E + 2) :=
    bound_succ_of_lt (by omega)
      (bound_le_pow (by omega : E + 1 ≤ E + 2) hs1.bound)
      (by rw [show 2 * p + 2 - 1 = 2 * p + 1 by omega, h2p1]
          exact Nat.pow_lt_pow_right (by omega) (by omega))
  have hE2 : virginBit (2 * p + 11) (E + 2) :=
    virgin_window (by omega) (by omega) h2p2 hE2_bd
  have hE3_bd : ∀ k < 2 * p + 4, A354169 k < 2 ^ (E + 3) :=
    bound_succ_of_lt (by omega)
      hs2.bound
      (by rw [show 2 * p + 4 - 1 = 2 * p + 3 by omega, h2p3]
          exact lt_trans (pair_lt_pow2 (lt_trans hbc hcd) hd_lt)
            (Nat.pow_lt_pow_right (by omega) (by omega)))
  have hE3 : virginBit (2 * p + 11) (E + 3) :=
    virgin_window (by omega) (by omega) h2p4 hE3_bd
  have hE4_bd : ∀ k < 2 * p + 6, A354169 k < 2 ^ (E + 4) :=
    bound_succ_of_lt (by omega)
      (by simpa [show 2 * (p + 3) - 1 = 2 * p + 5 by omega] using hs3'.bound)
      (by rw [show 2 * p + 6 - 1 = 2 * p + 5 by omega, h2p5']
          exact lt_trans (pair_lt_pow2 (by omega) hd1_lt)
            (Nat.pow_lt_pow_right (by omega) (by omega)))
  have hE4 : virginBit (2 * p + 11) (E + 4) :=
    virgin_window (by omega) (by omega) h2p6' hE4_bd
  have hE5 : virginBit (2 * p + 11) (E + 5) :=
    virgin_window (by omega) (by omega) h2p7' hbd7
  have hE6 : virginBit (2 * p + 11) (E + 6) :=
    virgin_window (by omega) (by omega) h2p8' hE6_bd
  have hE7_bd : ∀ k < 2 * p + 10, A354169 k < 2 ^ (E + 7) :=
    bound_succ_of_lt (by omega)
      (by simpa [show 2 * (p + 3) + 3 = 2 * p + 9 by omega] using hs5.bound)
      (by rw [show 2 * p + 10 - 1 = 2 * p + 9 by omega, h2p9']
          exact lt_trans (pair_lt_pow2 (lt_trans hef hfd) hd2_lt)
            (Nat.pow_lt_pow_right (by omega) (by omega)))
  have hE7 : virginBit (2 * p + 11) (E + 7) :=
    virgin_window (by omega) (by omega) h2p10' hE7_bd
  have vd3_2p11 : virginBit (2 * p + 11) (d + 3) :=
    virgin_lift (by omega) vd3 (fun k hk1 hk2 =>
      window_preserve_testBit (by omega : p + 5 < 2 * p - 1)
        (fun n _ hn2 => by omega) (d + 3) (by rw [hp5, Nat.testBit_two_pow]; simp) k hk1 hk2)
  have hfd3_unused : ∀ k < 2 * p + 11, A354169 k ≠ 2 ^ f + 2 ^ (d + 3) :=
    virginBit_ne_pair vd3_2p11 (by omega)
  refine ⟨hs6', ?_, ?_, hfd3_unused⟩
  · refine ⟨by omega, htu, htu_lt, lt_trans hbc hcd, by omega,
      h2p_1, ?_, ?_, ?_, ?_, ?_, hE0, hE1, hE2, hE3⟩
    · rw [show (2 * p - 1) + 1 = 2 * p by omega]; exact h2p
    · rw [show (2 * p - 1) + 2 = 2 * p + 1 by omega]; exact h2p1
    · rw [show (2 * p - 1) + 3 = 2 * p + 2 by omega]; exact h2p2
    · rw [show (2 * p - 1) + 4 = 2 * p + 3 by omega]; exact h2p3
    · rw [show (2 * p - 1) + 5 = 2 * p + 4 by omega]; exact h2p4
  · exact ⟨by omega, by omega, by omega, lt_trans hef hfd, by omega,
      h2p5', h2p6', h2p7', h2p8', h2p9', h2p10', hE4, hE5, hE6, hE7⟩

private lemma xu_step {p E t u b c d e f g h i j : ℕ}
    (hs : FreeState (2 * p - 1) E [t, u]) (htu : t < u)
    (hunused : ∀ k < 2 * p - 1, A354169 k ≠ 2 ^ t + 2 ^ u)
    (hblk : RealizesBlock (2 * p - 1) p (.xu b c d e f g h i j)) :
    FreeState (2 * p + 23) (E + 16) [j + 6, j + 7] ∧
      RealizesBlocks (2 * p + 23) (2 * p - 1)
        [ .vw t u E b j,
          .vw c (j + 1) (E + 4) d (j + 2),
          .xu e (j + 3) f (j + 4) g i h (j + 5) (E + 8) ] ∧
      ∀ k < 2 * p + 23, A354169 k ≠ 2 ^ (j + 6) + 2 ^ (j + 7) := by
  rcases hblk with ⟨hp13, hbc, hcj, hde, hej2, hfg, hgj4, hgi, hhi, hij5,
    hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11,
    vj, vj1, vj2, vj3, vj4, vj5, vj6, vj7, whi, hanc, hgh⟩
  have pow_lt_of : ∀ k x, k < 2 * p - 1 → A354169 k = 2 ^ x → x < E := fun k x hk hAk => by
    have := hs.bound k hk; rw [hAk] at this
    exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp this
  have hj_lt : j < E := pow_lt_of (p + 1) j (by omega) hp1
  have hj1_lt : j + 1 < E := pow_lt_of (p + 2) (j + 1) (by omega) hp2
  have hj2_lt : j + 2 < E := pow_lt_of (p + 3) (j + 2) (by omega) hp3
  have hj3_lt : j + 3 < E := pow_lt_of (p + 5) (j + 3) (by omega) hp5
  have hj4_lt : j + 4 < E := pow_lt_of (p + 7) (j + 4) (by omega) hp7
  have hj5_lt : j + 5 < E := pow_lt_of (p + 9) (j + 5) (by omega) hp9
  have hj6_lt : j + 6 < E := pow_lt_of (p + 10) (j + 6) (by omega) hp10
  have hj7_lt : j + 7 < E := pow_lt_of (p + 11) (j + 7) (by omega) hp11
  have hvw_first : RealizesBlock (2 * p - 1) p (.vw b c j d e) :=
    ⟨by omega, hbc, hcj, hde, hej2, hp0, hp1, hp2, hp3, hp4, hp5, vj, vj1, vj2, vj3⟩
  obtain ⟨hs_mid, hblk1, hblk2, hunused_mid⟩ := vw_step hs htu hunused hvw_first
  -- Lift `hblk1` and `hblk2` from `2p + 11` to `2p + 23`:
  have hpair_blks : RealizesBlocks (2 * p + 23) (2 * p - 1)
      [.vw t u E b j, .vw c (j + 1) (E + 4) d (j + 2)] := by
    refine realizations_advance (by omega : 2 * p + 11 ≤ 2 * p + 23)
      [.vw t u E b j, .vw c (j + 1) (E + 4) d (j + 2)]
      (by simp [BlockKind.len, blocksLen]; omega) (fun n _ hn2 => by omega) ?_
    exact ⟨hblk1, by simpa [BlockKind.len, show (2 * p - 1) + 6 = 2 * p + 5 by omega] using hblk2, trivial⟩
  -- Steps `2p+11 .. 2p+12` (`m = p + 6`, `E' = E + 8`): `[e, j+3]`, `[E+8]`, free `[f, g]`
  have hm6 : 1 ≤ p + 6 := by omega
  have hs_mid' : FreeState (2 * (p + 6) - 1) (E + 8) [e, j + 3] := by
    simpa [show 2 * (p + 6) - 1 = 2 * p + 11 by omega] using hs_mid
  have hunused_mid' : ∀ k < 2 * (p + 6) - 1, A354169 k ≠ 2 ^ e + 2 ^ (j + 3) := by
    simpa [show 2 * (p + 6) - 1 = 2 * p + 11 by omega] using hunused_mid
  obtain ⟨h2p11, h2p12, hs7⟩ := advance_pair_then_pow2 hm6 (by omega : e < j + 3)
    hs_mid' hunused_mid' f g hp6 hfg (lt_trans hgj4 (by omega))
  -- Steps `2p+13 .. 2p+14`: `[E+9]`, `[E+10]`, free `[f, g, j+4]`
  have hfg_used : ∃ k < 2 * (p + 6) + 1, A354169 k = 2 ^ f + 2 ^ g := ⟨p + 6, by omega, hp6⟩
  obtain ⟨h2p13, h2p14, hs8⟩ := advance_used_pair_pow2s hm6 hfg (by omega : j + 4 < E + 9)
    hs7 hfg_used hp7
  -- Lift `virginBit` on `j + 4` to `2p + 15`:
  have vj4_2p15 : virginBit (2 * p + 15) (j + 4) := virgin_lift (by omega) vj4 (fun k hk1 hk2 =>
    window_preserve_testBit (by omega : p + 7 < 2 * p - 1)
      (fun n _ hn2 => by omega) (j + 4) (by rw [hp7, Nat.testBit_two_pow]; simp) k hk1 hk2)
  have hfj4_unused : ∀ k < 2 * (p + 6) + 3, A354169 k ≠ 2 ^ f + 2 ^ (j + 4) := by
    simpa [show 2 * (p + 6) + 3 = 2 * p + 15 by omega] using virginBit_ne_pair vj4_2p15 (by omega)
  have hfg_used2 : ∃ k < 2 * (p + 6) + 3, A354169 k = 2 ^ f + 2 ^ g := ⟨p + 6, by omega, hp6⟩
  -- Steps `2p+15 .. 2p+16`: `[f, j+4]`, `[E+11]`, free `[g, h, i]`
  obtain ⟨h2p15, h2p16, hs9⟩ := advance_triple_then_pow2_general hm6 hfg hgj4
    hs8 hfg_used2 hfj4_unused (F' := [g, h, i])
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> omega)
    (fun x _ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, hp8, testBit_two_pow_pair hhi,
        Bool.or_eq_true, decide_eq_true_eq])
    (fun hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h' | h' | h' <;> omega)
  -- Step `2p+17`: `[g, i]` via `decide_pair3_anc`, leaving `[h]`
  have whi_2p17 : onceWithBit (2 * p + 17) h i := fun k hk hbit => by
    rcases Nat.lt_or_ge k (2 * p - 1) with hlt | hge
    · exact whi k hlt hbit
    · have hf := window_preserve_testBit (by omega : p + 8 < 2 * p - 1)
        (fun n _ hn2 => by omega) i (by rw [hp8, testBit_two_pow_pair hhi]; simp) k hge hk
      simp [hf] at hbit
  have hgh_used : ∃ k < 2 * p + 17, A354169 k = 2 ^ g + 2 ^ h :=
    let ⟨m, hm, hmeq⟩ := hanc; ⟨m, by omega, hmeq⟩
  have hhi_used : ∃ k < 2 * p + 17, A354169 k = 2 ^ h + 2 ^ i := ⟨p + 8, by omega, hp8⟩
  have hgi_unused : ∀ k < 2 * p + 17, A354169 k ≠ 2 ^ g + 2 ^ i :=
    onceWithBit_ne_pair whi_2p17 hgi hhi hgh
  have h2p17 : A354169 (2 * p + 17) = 2 ^ g + 2 ^ i :=
    decide_pair3_anc hgi hhi hgh (by simpa [show 2 * (p + 6) + 5 = 2 * p + 17 by omega] using hs9)
      hgh_used hhi_used hgi_unused
  have hs9_17 : FreeState (2 * (p + 9) - 1) (E + 12) [g, h, i] := by
    simpa [show 2 * (p + 6) + 5 = 2 * (p + 9) - 1 by omega, show E + 9 + 2 + 1 = E + 12 by omega]
      using hs9
  have hs10_odd := freeState_odd_pair (by omega : 1 ≤ p + 9) hs9_17 hgi (by omega)
    (by simpa [show 2 * (p + 9) - 1 = 2 * p + 17 by omega] using h2p17)
    (F' := [h]) (fun x hx => by simp at hx; subst hx; omega)
    (fun x _ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro rfl; exact ⟨Or.inr (Or.inl rfl), hgh.symm, Nat.ne_of_lt hhi⟩
      · rintro ⟨rfl | rfl | rfl, hx1, hx2⟩
        · exact absurd rfl hx1
        · rfl
        · exact absurd rfl hx2)
  -- Step `2p+18`: `[E+12]`, freeing `j+5` -> `[h, j+5]`
  have h2p18_ev := decide_pow2_one hs10_odd
  have hs10 := freeState_even_pow2 (by omega : 1 ≤ p + 9) hs10_odd h2p18_ev (F' := [h, j + 5])
    (fun x hx => by simp at hx; rcases hx with rfl | rfl <;> omega)
    (fun x _ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, hp9, Nat.testBit_two_pow,
        decide_eq_true_eq]
      exact ⟨fun hx => hx.elim Or.inl (fun hx2 => Or.inr hx2.symm),
        fun hx => hx.elim Or.inl (fun hx2 => Or.inr hx2.symm)⟩)
    (by simp; omega)
  -- Lift `virginBit` on `j + 5` to `2p + 19`:
  have vj5_2p19 : virginBit (2 * p + 19) (j + 5) := virgin_lift (by omega) vj5 (fun k hk1 hk2 =>
    window_preserve_testBit (by omega : p + 9 < 2 * p - 1)
      (fun n _ hn2 => by omega) (j + 5) (by rw [hp9, Nat.testBit_two_pow]; simp) k hk1 hk2)
  have hhj5_unused : ∀ k < 2 * (p + 10) - 1, A354169 k ≠ 2 ^ h + 2 ^ (j + 5) := by
    simpa [show 2 * (p + 10) - 1 = 2 * p + 19 by omega] using virginBit_ne_pair vj5_2p19 (by omega)
  -- Steps `2p+19 .. 2p+20` (`m = p + 10`): `[h, j+5]`, `[E+13]`, leaving `[j+6]`
  obtain ⟨h2p19, h2p20, hs11⟩ := advance_pair_then_pow2_to_one (by omega : 1 ≤ p + 10)
    (by omega : h < j + 5) (by omega : j + 6 < E + 13)
    (by simpa [show 2 * (p + 9) + 1 = 2 * (p + 10) - 1 by omega] using hs10)
    hhj5_unused hp10
  -- Steps `2p+21 .. 2p+22` (`m = p + 11`): `[E+14]`, `[E+15]`, leaving `[j+6, j+7]`
  have hs11' : FreeState (2 * (p + 11) - 1) (E + 14) [j + 6] := by
    simpa [show 2 * (p + 10) + 1 = 2 * (p + 11) - 1 by omega] using hs11
  have h2p21 := decide_pow2_one hs11'
  have hs12_odd := freeState_odd_pow2 (by omega : 1 ≤ p + 11) hs11' h2p21
  have h2p22 := decide_pow2_one hs12_odd
  have hs12 := freeState_even_pow2 (by omega : 1 ≤ p + 11) hs12_odd h2p22 (F' := [j + 6, j + 7])
    (fun x hx => by simp at hx; rcases hx with rfl | rfl <;> omega)
    (fun x _ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, hp11, Nat.testBit_two_pow,
        decide_eq_true_eq]
      exact ⟨fun hx => hx.elim Or.inl (fun hx2 => Or.inr hx2.symm),
        fun hx => hx.elim Or.inl (fun hx2 => Or.inr hx2.symm)⟩)
    (by simp; omega)
  -- Normalize all `h2p11 .. h2p22` indices and exponents:
  have h2p11' : A354169 (2 * p + 11) = 2 ^ e + 2 ^ (j + 3) := by
    simpa [show 2 * (p + 6) - 1 = 2 * p + 11 by omega] using h2p11
  have h2p12' : A354169 (2 * p + 12) = 2 ^ (E + 8) := by
    simpa [show 2 * (p + 6) = 2 * p + 12 by omega] using h2p12
  have h2p13' : A354169 (2 * p + 13) = 2 ^ (E + 9) := by
    simpa [show 2 * (p + 6) + 1 = 2 * p + 13 by omega] using h2p13
  have h2p14' : A354169 (2 * p + 14) = 2 ^ (E + 10) := by
    simpa [show 2 * (p + 6) + 2 = 2 * p + 14 by omega] using h2p14
  have h2p15' : A354169 (2 * p + 15) = 2 ^ f + 2 ^ (j + 4) := by
    simpa [show 2 * (p + 6) + 3 = 2 * p + 15 by omega] using h2p15
  have h2p16' : A354169 (2 * p + 16) = 2 ^ (E + 11) := by
    simpa [show 2 * (p + 6) + 4 = 2 * p + 16 by omega, show E + 9 + 2 = E + 11 by omega] using h2p16
  have h2p18' : A354169 (2 * p + 18) = 2 ^ (E + 12) := by
    simpa [show 2 * (p + 9) = 2 * p + 18 by omega] using h2p18_ev
  have h2p19' : A354169 (2 * p + 19) = 2 ^ h + 2 ^ (j + 5) := by
    simpa [show 2 * (p + 10) - 1 = 2 * p + 19 by omega] using h2p19
  have h2p20' : A354169 (2 * p + 20) = 2 ^ (E + 13) := by
    simpa [show 2 * (p + 10) = 2 * p + 20 by omega] using h2p20
  have h2p21' : A354169 (2 * p + 21) = 2 ^ (E + 14) := by
    simpa [show 2 * (p + 11) - 1 = 2 * p + 21 by omega] using h2p21
  have h2p22' : A354169 (2 * p + 22) = 2 ^ (E + 15) := by
    simpa [show 2 * (p + 11) = 2 * p + 22 by omega] using h2p22
  have hs12' : FreeState (2 * p + 23) (E + 16) [j + 6, j + 7] := by
    simpa [show 2 * (p + 11) + 1 = 2 * p + 23 by omega, show E + 14 + 1 + 1 = E + 16 by omega]
      using hs12
  -- Normalized `FreeState` bounds for `virginBit` on `E+8 .. E+15`:
  have hs7_bd : ∀ k < 2 * p + 13, A354169 k < 2 ^ (E + 9) := by
    simpa [show 2 * (p + 6) + 1 = 2 * p + 13 by omega] using hs7.bound
  have hs8_bd : ∀ k < 2 * p + 15, A354169 k < 2 ^ (E + 11) := by
    simpa [show 2 * (p + 6) + 3 = 2 * p + 15 by omega] using hs8.bound
  have hs9_bd : ∀ k < 2 * p + 17, A354169 k < 2 ^ (E + 12) := by
    simpa [show 2 * (p + 6) + 5 = 2 * p + 17 by omega] using hs9.bound
  have hs10_bd : ∀ k < 2 * p + 19, A354169 k < 2 ^ (E + 13) := by
    simpa [show 2 * (p + 9) + 1 = 2 * p + 19 by omega] using hs10.bound
  have hs11_bd : ∀ k < 2 * p + 21, A354169 k < 2 ^ (E + 14) := by
    simpa [show 2 * (p + 10) + 1 = 2 * p + 21 by omega] using hs11.bound
  have hs_mid_bd : ∀ k < 2 * p + 11, A354169 k < 2 ^ (E + 8) := hs_mid.bound
  -- `virginBit` on `E+8 .. E+15` up to `2p + 23`:
  have hE8 : virginBit (2 * p + 23) (E + 8) :=
    virgin_window (by omega) (by omega) h2p12'
      (bound_succ_of_lt (by omega) hs_mid_bd
        (by rw [show 2 * p + 12 - 1 = 2 * p + 11 by omega, h2p11']
            exact pair_lt_pow2 (by omega) (by omega)))
  have hE9 : virginBit (2 * p + 23) (E + 9) :=
    virgin_window (by omega) (by omega) h2p13' hs7_bd
  have hE10 : virginBit (2 * p + 23) (E + 10) :=
    virgin_window (by omega) (by omega) h2p14'
      (bound_succ_of_lt (by omega) (bound_le_pow (by omega) hs7_bd)
        (by rw [show 2 * p + 14 - 1 = 2 * p + 13 by omega, h2p13']
            exact Nat.pow_lt_pow_right (by omega) (by omega)))
  have hE11 : virginBit (2 * p + 23) (E + 11) :=
    virgin_window (by omega) (by omega) h2p16'
      (bound_succ_of_lt (by omega) hs8_bd
        (by rw [show 2 * p + 16 - 1 = 2 * p + 15 by omega, h2p15']
            exact lt_trans (pair_lt_pow2 (lt_trans hfg hgj4) hj4_lt)
              (Nat.pow_lt_pow_right (by omega) (by omega))))
  have hE12 : virginBit (2 * p + 23) (E + 12) :=
    virgin_window (by omega) (by omega) h2p18'
      (bound_succ_of_lt (by omega) hs9_bd
        (by rw [show 2 * p + 18 - 1 = 2 * p + 17 by omega, h2p17]
            exact lt_trans (pair_lt_pow2 hgi (lt_trans hij5 hj5_lt))
              (Nat.pow_lt_pow_right (by omega) (by omega))))
  have hE13 : virginBit (2 * p + 23) (E + 13) :=
    virgin_window (by omega) (by omega) h2p20'
      (bound_succ_of_lt (by omega) hs10_bd
        (by rw [show 2 * p + 20 - 1 = 2 * p + 19 by omega, h2p19']
            exact lt_trans (pair_lt_pow2 (lt_trans hhi hij5) hj5_lt)
              (Nat.pow_lt_pow_right (by omega) (by omega))))
  have hE14 : virginBit (2 * p + 23) (E + 14) :=
    virgin_window (by omega) (by omega) h2p21' hs11_bd
  have hE15 : virginBit (2 * p + 23) (E + 15) :=
    virgin_window (by omega) (by omega) h2p22'
      (bound_succ_of_lt (by omega) (bound_le_pow (by omega) hs11_bd)
        (by rw [show 2 * p + 22 - 1 = 2 * p + 21 by omega, h2p21']
            exact Nat.pow_lt_pow_right (by omega) (by omega)))
  -- Lift `virginBit` on `j + 5` to `2p + 19` already done (`vj5_2p19`), build `onceWithBit`:
  have wh_2p20 : onceWithBit (2 * p + 20) h (j + 5) :=
    onceWithBit_become (by omega) vj5_2p19 h2p19'
  have wh_2p21 : onceWithBit (2 * p + 21) h (j + 5) :=
    onceWithBit_step_pow2 (by omega : j + 5 < E + 13) h2p20' wh_2p20
  have wh_2p22 : onceWithBit (2 * p + 22) h (j + 5) :=
    onceWithBit_step_pow2 (by omega : j + 5 < E + 14) h2p21' wh_2p21
  have wh_2p23 : onceWithBit (2 * p + 23) h (j + 5) :=
    onceWithBit_step_pow2 (by omega : j + 5 < E + 15) h2p22' wh_2p22
  -- Lift `vj7` to `2p + 23` and prove `2^(j+6) + 2^(j+7)` unused:
  have vj7_2p23 : virginBit (2 * p + 23) (j + 7) := virgin_lift (by omega) vj7 (fun k hk1 hk2 =>
    window_preserve_testBit (by omega : p + 11 < 2 * p - 1)
      (fun n _ hn2 => by omega) (j + 7) (by rw [hp11, Nat.testBit_two_pow]; simp) k hk1 hk2)
  have hj67_unused : ∀ k < 2 * p + 23, A354169 k ≠ 2 ^ (j + 6) + 2 ^ (j + 7) :=
    virginBit_ne_pair vj7_2p23 (by omega)
  have hxu_last : RealizesBlock (2 * p + 23) (2 * p + 11)
      (.xu e (j + 3) f (j + 4) g i h (j + 5) (E + 8)) := by
    refine ⟨by omega, by omega, by omega, by omega, by omega, hgi, by omega, hij5,
      by omega, by omega, h2p11', h2p12', h2p13', h2p14', h2p15', h2p16', h2p17, h2p18',
      h2p19', h2p20', h2p21', h2p22', hE8, hE9, hE10, hE11, hE12, hE13, hE14, hE15,
      wh_2p23, ⟨p + 8, by omega, by rw [hp8, Nat.add_comm]⟩, by omega⟩
  refine ⟨hs12', ?_, hj67_unused⟩
  rcases hpair_blks with ⟨hb1, hb2, _⟩
  exact ⟨hb1, hb2, by simpa [BlockKind.len, show (2 * p - 1) + 6 + 6 = 2 * p + 11 by omega] using hxu_last,
    trivial⟩

/-! ## Section 5: Base `R(2)` verification and `R(k)` atom decomposition -/

private def BlockKind.shape : BlockKind → Bool
  | .vw .. => false
  | .xu .. => true

private def doubleShapes : List Bool → List Bool
  | [] => []
  | false :: rest => false :: false :: doubleShapes rest
  | true :: rest => false :: false :: true :: doubleShapes rest

private def codeWt : List ℕ → ℕ
  | [] => 0
  | [_] => 1
  | [_, _] => 2
  | _ => 0

private lemma wt_codeVal {c : List ℕ} (hc : isCanonCode c = true) :
    wt (codeVal c) = codeWt c := by
  rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨z, _⟩⟩⟩
  · simp [codeVal, codeWt, wt]
  · simp [codeVal, codeWt, wt_two_pow]
  · simp only [isCanonCode, decide_eq_true_eq] at hc
    simp [codeVal, codeWt, wt_two_pow_pair hc]
  · simp [isCanonCode] at hc

private lemma init_virginBit (x : ℕ)
    (hdec : (initCodes.all fun c => !c.contains x || decide (c.length == 1)) = true) :
    virginBit 97 x := by
  intro k hk hbit
  have hmem : initCodes[k]'(by rw [initCodes_len]; exact hk) ∈ initCodes := List.getElem_mem _
  have hcan := initCodes_canon _ hmem
  have hall := List.all_eq_true.mp hdec _ hmem
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hall
  rw [A354169_init hk, testBit_codeVal hcan] at hbit
  rw [A354169_init hk]
  rcases hall with hnot | hlen1
  · rw [hbit] at hnot; cases hnot
  · rcases hc : initCodes[k]'(by rw [initCodes_len]; exact hk) with _ | ⟨a, _ | ⟨b, _⟩⟩
    · simp [hc] at hlen1
    · exact wt_two_pow a
    · simp [hc] at hlen1

private lemma init_onceWithBit (h i : ℕ) (_hhi : h < i)
    (hdec : (initCodes.all fun c =>
      !c.contains i || decide (c.length == 1) || decide (c == [h, i])) = true) :
    onceWithBit 97 h i := by
  intro k hk hbit
  have hmem : initCodes[k]'(by rw [initCodes_len]; exact hk) ∈ initCodes := List.getElem_mem _
  have hcan := initCodes_canon _ hmem
  have hall := List.all_eq_true.mp hdec _ hmem
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hall
  rw [A354169_init hk, testBit_codeVal hcan] at hbit
  rw [A354169_init hk]
  rcases hall with (hnot | hlen1) | heq
  · rw [hbit] at hnot; cases hnot
  · left
    rcases hc : initCodes[k]'(by rw [initCodes_len]; exact hk) with _ | ⟨a, _ | ⟨b, _⟩⟩
    · simp [hc] at hlen1
    · exact wt_two_pow a
    · simp [hc] at hlen1
  · right
    simp only [beq_iff_eq] at heq
    rw [heq]; rfl

private lemma init_unused_pair (u v : ℕ) (huv : u < v)
    (hdec : (!initCodes.contains [u, v]) = true) :
    ∀ k < 97, A354169 k ≠ 2 ^ u + 2 ^ v := by
  intro k hk heq
  rw [A354169_init hk] at heq
  have hmem : initCodes[k]'(by rw [initCodes_len]; exact hk) ∈ initCodes := List.getElem_mem _
  have hcan := initCodes_canon _ hmem
  have hc : isCanonCode [u, v] = true := by simp [isCanonCode, huv]
  have heq' : codeVal (initCodes[k]'(by rw [initCodes_len]; exact hk)) = codeVal [u, v] := heq
  have hceq := codeVal_inj hcan hc heq'
  rw [← hceq] at hdec
  simp [List.contains_eq_mem, hmem] at hdec

private lemma getElem_congr_idx {α : Type*} {l : List α} {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (h : i = j) : l[i]'hi = l[j]'hj := by
  subst h; rfl

private lemma init_freeState : FreeState 97 66 [32, 33] := by
  have hfree_rev : freeListRev 97 initCodes.reverse 66 = [32, 33] := by decide
  have hfree : freeList initCodes 66 = [32, 33] := by
    rw [← freeListRev_eq initCodes 66, initCodes_len]
    exact hfree_rev
  refine ⟨by omega, A354169_init_all.2.1, A354169_init_all.2.2,
    fun e he => by simp at he; rcases he with rfl | rfl <;> omega, fun e heE => ?_⟩
  have he_spec : e ∈ freeList initCodes 66 ↔ FreeBit 97 e := by
    simp only [freeList, FreeBit, List.mem_filter, List.mem_range, heE, true_and,
      List.all_eq_true, Bool.not_eq_true']
    constructor
    · intro hall i hi1 hi2
      have hidx : i < initCodes.length := by rw [initCodes_len]; exact hi2
      have hmem : initCodes[i]'hidx ∈ initCodes.drop ((initCodes.length + 1) / 2) := by
        rw [List.mem_drop_iff_getElem]
        have hidx2 : (initCodes.length + 1) / 2 + (i - 49) < initCodes.length := by
          rw [initCodes_len]; omega
        refine ⟨i - 49, by rw [initCodes_len]; omega, ?_⟩
        exact getElem_congr_idx hidx2 hidx (by rw [initCodes_len]; omega)
      rw [A354169_init hi2, testBit_codeVal (initCodes_canon _ (List.getElem_mem hidx))]
      simpa using hall _ hmem
    · intro hfree c hc
      rw [List.mem_drop_iff_getElem] at hc
      rcases hc with ⟨j, hj, rfl⟩
      have hlen : (initCodes.length + 1) / 2 + j < 97 := by
        rw [initCodes_len] at hj ⊢; omega
      have hbit := hfree _ (by rw [initCodes_len]; omega) hlen
      have hidx : (initCodes.length + 1) / 2 + j < initCodes.length := by
        rw [initCodes_len]; exact hlen
      rw [A354169_init hlen, testBit_codeVal (initCodes_canon _ (List.getElem_mem hidx))] at hbit
      simpa using hbit
  rw [← he_spec, hfree]

private def R2Blocks : List BlockKind :=
  [ .vw 16 17 34 8 18,
    .vw 9 19 38 0 20,
    .xu 10 21 1 22 4 5 11 23 42,
    .vw 24 25 50 12 26,
    .vw 13 27 54 2 28,
    .xu 14 29 3 30 6 7 15 31 58 ]

private lemma R2_virgin (x : ℕ) (hx1 : 34 ≤ x) (hx2 : x ≤ 65) : virginBit 97 x := by
  have hall : ((List.range 32).all fun d =>
      initCodes.all fun c => !c.contains (d + 34) || decide (c.length == 1)) = true := by decide
  refine init_virginBit x ?_
  have hd : x - 34 ∈ List.range 32 := List.mem_range.mpr (by omega)
  simpa [show x - 34 + 34 = x by omega] using List.all_eq_true.mp hall (x - 34) hd

private lemma R2_realizes : RealizesBlocks 97 49 R2Blocks := by
  have hAt : ∀ (k : ℕ) (hk : k < 97) (c : List ℕ),
      initCodes[k]'(by rw [initCodes_len]; exact hk) = c → A354169 k = codeVal c := by
    intro k hk c hc; rw [A354169_init hk, hc]
  have v := fun x h1 h2 => R2_virgin x h1 h2
  have w11_23 : onceWithBit 97 11 23 := init_onceWithBit 11 23 (by omega) (by decide)
  have w15_31 : onceWithBit 97 15 31 := init_onceWithBit 15 31 (by omega) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨by omega, by omega, by omega, by omega, by omega,
      hAt 49 (by omega) _ rfl, hAt 50 (by omega) _ rfl, hAt 51 (by omega) _ rfl,
      hAt 52 (by omega) _ rfl, hAt 53 (by omega) _ rfl, hAt 54 (by omega) _ rfl,
      v 34 (by omega) (by omega), v 35 (by omega) (by omega),
      v 36 (by omega) (by omega), v 37 (by omega) (by omega)⟩
  · exact ⟨by omega, by omega, by omega, by omega, by omega,
      hAt 55 (by omega) _ rfl, hAt 56 (by omega) _ rfl, hAt 57 (by omega) _ rfl,
      hAt 58 (by omega) _ rfl, hAt 59 (by omega) _ rfl, hAt 60 (by omega) _ rfl,
      v 38 (by omega) (by omega), v 39 (by omega) (by omega),
      v 40 (by omega) (by omega), v 41 (by omega) (by omega)⟩
  · exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega,
      hAt 61 (by omega) _ rfl, hAt 62 (by omega) _ rfl, hAt 63 (by omega) _ rfl,
      hAt 64 (by omega) _ rfl, hAt 65 (by omega) _ rfl, hAt 66 (by omega) _ rfl,
      hAt 67 (by omega) _ rfl, hAt 68 (by omega) _ rfl, hAt 69 (by omega) _ rfl,
      hAt 70 (by omega) _ rfl, hAt 71 (by omega) _ rfl, hAt 72 (by omega) _ rfl,
      v 42 (by omega) (by omega), v 43 (by omega) (by omega),
      v 44 (by omega) (by omega), v 45 (by omega) (by omega),
      v 46 (by omega) (by omega), v 47 (by omega) (by omega),
      v 48 (by omega) (by omega), v 49 (by omega) (by omega),
      w11_23, ⟨33, by omega, hAt 33 (by omega) _ rfl⟩, by omega⟩
  · exact ⟨by omega, by omega, by omega, by omega, by omega,
      hAt 73 (by omega) _ rfl, hAt 74 (by omega) _ rfl, hAt 75 (by omega) _ rfl,
      hAt 76 (by omega) _ rfl, hAt 77 (by omega) _ rfl, hAt 78 (by omega) _ rfl,
      v 50 (by omega) (by omega), v 51 (by omega) (by omega),
      v 52 (by omega) (by omega), v 53 (by omega) (by omega)⟩
  · exact ⟨by omega, by omega, by omega, by omega, by omega,
      hAt 79 (by omega) _ rfl, hAt 80 (by omega) _ rfl, hAt 81 (by omega) _ rfl,
      hAt 82 (by omega) _ rfl, hAt 83 (by omega) _ rfl, hAt 84 (by omega) _ rfl,
      v 54 (by omega) (by omega), v 55 (by omega) (by omega),
      v 56 (by omega) (by omega), v 57 (by omega) (by omega)⟩
  · exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega,
      hAt 85 (by omega) _ rfl, hAt 86 (by omega) _ rfl, hAt 87 (by omega) _ rfl,
      hAt 88 (by omega) _ rfl, hAt 89 (by omega) _ rfl, hAt 90 (by omega) _ rfl,
      hAt 91 (by omega) _ rfl, hAt 92 (by omega) _ rfl, hAt 93 (by omega) _ rfl,
      hAt 94 (by omega) _ rfl, hAt 95 (by omega) _ rfl, hAt 96 (by omega) _ rfl,
      v 58 (by omega) (by omega), v 59 (by omega) (by omega),
      v 60 (by omega) (by omega), v 61 (by omega) (by omega),
      v 62 (by omega) (by omega), v 63 (by omega) (by omega),
      v 64 (by omega) (by omega), v 65 (by omega) (by omega),
      w15_31, ⟨45, by omega, hAt 45 (by omega) _ rfl⟩, by omega⟩

private lemma blocksLen_append (bs₁ bs₂ : List BlockKind) :
    blocksLen (bs₁ ++ bs₂) = blocksLen bs₁ + blocksLen bs₂ := by
  induction bs₁ with
  | nil => simp [blocksLen]
  | cons bk rest ih => simp [blocksLen, ih, Nat.add_assoc]

private lemma realizesBlocks_append {N p : ℕ} {bs₁ bs₂ : List BlockKind}
    (h1 : RealizesBlocks N p bs₁) (h2 : RealizesBlocks N (p + blocksLen bs₁) bs₂) :
    RealizesBlocks N p (bs₁ ++ bs₂) := by
  induction bs₁ generalizing p with
  | nil => simpa [blocksLen] using h2
  | cons bk rest ih =>
    rcases h1 with ⟨hbk, hrest⟩
    exact ⟨hbk, ih hrest (by simpa [blocksLen, Nat.add_assoc] using h2)⟩

private lemma blocks_doubling : ∀ (bs : List BlockKind) {N p E t u : ℕ},
    N ≤ 2 * p - 1 →
    p + blocksLen bs ≤ N →
    FreeState (2 * p - 1) E [t, u] → t < u →
    (∀ k < 2 * p - 1, A354169 k ≠ 2 ^ t + 2 ^ u) →
    RealizesBlocks N p bs →
    ∃ bs' E' t' u',
      RealizesBlocks (2 * (p + blocksLen bs) - 1) (2 * p - 1) bs' ∧
      FreeState (2 * (p + blocksLen bs) - 1) E' [t', u'] ∧
      t' < u' ∧
      (∀ k < 2 * (p + blocksLen bs) - 1, A354169 k ≠ 2 ^ t' + 2 ^ u') ∧
      blocksLen bs' = 2 * blocksLen bs ∧
      bs'.map BlockKind.shape = doubleShapes (bs.map BlockKind.shape) := by
  intro bs
  induction bs with
  | nil =>
    intro N p E t u _ _ hs htu hunused _
    refine ⟨[], E, t, u, trivial, ?_, htu, ?_, by simp [blocksLen], rfl⟩
    · simpa [blocksLen] using hs
    · simpa [blocksLen] using hunused
  | cons bk rest ih =>
    intro N p E t u hNp hlen hs htu hunused ⟨hbk, hrest⟩
    have hlen_bk : p + bk.len ≤ N := by
      have : blocksLen (bk :: rest) = bk.len + blocksLen rest := rfl
      omega
    have hlen_sub : p + bk.len + blocksLen rest ≤ N := by
      simpa [blocksLen, Nat.add_assoc] using hlen
    have hbk_lift : RealizesBlocks (2 * p - 1) p [bk] :=
      realizations_advance hNp [bk] hlen_bk (fun n _ hn2 => by omega) ⟨hbk, trivial⟩
    rcases hbk_lift with ⟨hbk_N, _⟩
    have hpos_p : 1 ≤ p := by
      cases bk with
      | vw => exact le_trans (by omega : 1 ≤ 7) hbk_N.1
      | xu => exact le_trans (by omega : 1 ≤ 13) hbk_N.1
    cases bk with
    | vw b c d e f =>
      have hfd : f < d + 2 := hbk_N.2.2.2.2.1
      obtain ⟨hs1, hb1, hb2, hunused1⟩ := vw_step hs htu hunused hbk_N
      have hs1' : FreeState (2 * (p + 6) - 1) (E + 8) [f, d + 3] := by
        simpa [show 2 * (p + 6) - 1 = 2 * p + 11 by omega] using hs1
      have hunused1' : ∀ k < 2 * (p + 6) - 1, A354169 k ≠ 2 ^ f + 2 ^ (d + 3) := by
        simpa [show 2 * (p + 6) - 1 = 2 * p + 11 by omega] using hunused1
      obtain ⟨bs', E', t', u', hbs', hs', htu', hunused', hblen', hshape'⟩ :=
        ih (N := N) (p := p + 6) (by omega) hlen_sub hs1' (by omega) hunused1' hrest
      set M := 2 * (p + blocksLen (BlockKind.vw b c d e f :: rest)) - 1
      have hM_eq : M = 2 * (p + 6 + blocksLen rest) - 1 := by
        simp [M, blocksLen, BlockKind.len, Nat.add_assoc]
      have hbs'_M : RealizesBlocks M (2 * p + 11) bs' := by
        simpa [← hM_eq, show 2 * (p + 6) - 1 = 2 * p + 11 by omega] using hbs'
      let pre : List BlockKind :=
        [.vw t u E b d, .vw c (d + 1) (E + 4) e (d + 2)]
      have hpre_init : RealizesBlocks (2 * p + 11) (2 * p - 1) pre :=
        ⟨hb1, by simpa [BlockKind.len, show (2 * p - 1) + 6 = 2 * p + 5 by omega] using hb2, trivial⟩
      have hpre_M : RealizesBlocks M (2 * p - 1) pre := by
        refine realizations_advance (by omega) pre
          (by simp [pre, blocksLen, BlockKind.len]; omega) (fun n _ hn2 => by omega) hpre_init
      have hjoin := realizesBlocks_append hpre_M
        (by simpa [pre, blocksLen, BlockKind.len, show (2 * p - 1) + (6 + 6) = 2 * p + 11 by omega]
          using hbs'_M)
      refine ⟨pre ++ bs', E', t', u', hjoin, ?_, htu', ?_, ?_, ?_⟩
      · simpa [hM_eq] using hs'
      · simpa [hM_eq] using hunused'
      · simp [pre, blocksLen, BlockKind.len, hblen', Nat.mul_add]; omega
      · simp [pre, BlockKind.shape, doubleShapes, hshape']
    | xu b c d e f g h i j =>
      obtain ⟨hs1, hpre_init, hunused1⟩ := xu_step hs htu hunused hbk_N
      have hs1' : FreeState (2 * (p + 12) - 1) (E + 16) [j + 6, j + 7] := by
        simpa [show 2 * (p + 12) - 1 = 2 * p + 23 by omega] using hs1
      have hunused1' : ∀ k < 2 * (p + 12) - 1, A354169 k ≠ 2 ^ (j + 6) + 2 ^ (j + 7) := by
        simpa [show 2 * (p + 12) - 1 = 2 * p + 23 by omega] using hunused1
      obtain ⟨bs', E', t', u', hbs', hs', htu', hunused', hblen', hshape'⟩ :=
        ih (N := N) (p := p + 12) (by omega) hlen_sub hs1' (by omega) hunused1' hrest
      set M := 2 * (p + blocksLen (BlockKind.xu b c d e f g h i j :: rest)) - 1
      have hM_eq : M = 2 * (p + 12 + blocksLen rest) - 1 := by
        simp [M, blocksLen, BlockKind.len, Nat.add_assoc]
      have hbs'_M : RealizesBlocks M (2 * p + 23) bs' := by
        simpa [← hM_eq, show 2 * (p + 12) - 1 = 2 * p + 23 by omega] using hbs'
      let pre : List BlockKind :=
        [ .vw t u E b j,
          .vw c (j + 1) (E + 4) d (j + 2),
          .xu e (j + 3) f (j + 4) g i h (j + 5) (E + 8) ]
      have hpre_M : RealizesBlocks M (2 * p - 1) pre := by
        refine realizations_advance (by omega) pre
          (by simp [pre, blocksLen, BlockKind.len]; omega) (fun n _ hn2 => by omega) hpre_init
      have hjoin := realizesBlocks_append hpre_M
        (by simpa [pre, blocksLen, BlockKind.len, show (2 * p - 1) + (6 + (6 + 12)) = 2 * p + 23 by omega]
          using hbs'_M)
      refine ⟨pre ++ bs', E', t', u', hjoin, ?_, htu', ?_, ?_, ?_⟩
      · simpa [hM_eq] using hs'
      · simpa [hM_eq] using hunused'
      · simp [pre, blocksLen, BlockKind.len, hblen', Nat.mul_add]; omega
      · simp [pre, BlockKind.shape, doubleShapes, hshape']

private def rStart (m : ℕ) : ℕ := 48 * 2 ^ m + 1

private def rShapes : ℕ → List Bool
  | 0 => [false, false, true, false, false, true]
  | m + 1 => doubleShapes (rShapes m)

private lemma rStart_succ (m : ℕ) : rStart (m + 1) = 2 * rStart m - 1 := by
  simp only [rStart, Nat.pow_succ]; omega

private lemma rStart_add (m : ℕ) : rStart m + 48 * 2 ^ m = rStart (m + 1) := by
  simp only [rStart, Nat.pow_succ]; omega

private lemma rShapes_ne_nil (m : ℕ) : rShapes m ≠ [] := by
  induction m with
  | zero => decide
  | succ m ih =>
    rcases h : rShapes m with _ | ⟨x, xs⟩
    · exact absurd h ih
    · cases x <;> simp [rShapes, h, doubleShapes]

private lemma R_exists (m : ℕ) :
    ∃ bs E t u,
      RealizesBlocks (rStart (m + 1)) (rStart m) bs ∧
      FreeState (rStart (m + 1)) E [t, u] ∧
      t < u ∧
      (∀ k < rStart (m + 1), A354169 k ≠ 2 ^ t + 2 ^ u) ∧
      blocksLen bs = 48 * 2 ^ m ∧
      bs.map BlockKind.shape = rShapes m := by
  induction m with
  | zero =>
    exact ⟨R2Blocks, 66, 32, 33, R2_realizes, init_freeState, by omega,
      init_unused_pair 32 33 (by omega) (by decide), rfl, rfl⟩
  | succ m ih =>
    rcases ih with ⟨bs, E, t, u, hbs, hs, htu, hunused, hlen, hshape⟩
    have hs' : FreeState (2 * rStart m - 1) E [t, u] := by
      rwa [← rStart_succ]
    have hunused' : ∀ k < 2 * rStart m - 1, A354169 k ≠ 2 ^ t + 2 ^ u := by
      rwa [← rStart_succ]
    have hlen_le : rStart m + blocksLen bs ≤ rStart (m + 1) := by
      rw [hlen, rStart_add]
    obtain ⟨bs', E', t', u', hbs', hs', htu', hunused', hlen', hshape'⟩ :=
      blocks_doubling bs (by rw [rStart_succ]) hlen_le hs' htu hunused' hbs
    have hM : 2 * (rStart m + blocksLen bs) - 1 = rStart (m + 2) := by
      rw [hlen, rStart_add, ← rStart_succ]
    refine ⟨bs', E', t', u', ?_, ?_, htu', ?_, ?_, ?_⟩
    · simpa [hM, rStart_succ] using hbs'
    · simpa [hM] using hs'
    · simpa [hM] using hunused'
    · rw [hlen', hlen, Nat.pow_succ]; omega
    · rw [hshape', hshape, rShapes]

/-! ## Section 6: Hamming weight and Scheuerle `fseq` correspondence -/

private lemma realizesBlock_vw_wts {N p b c d e f : ℕ}
    (h : RealizesBlock N p (.vw b c d e f)) :
    wt (A354169 p) = 2 ∧ wt (A354169 (p + 1)) = 1 ∧ wt (A354169 (p + 2)) = 1 ∧
      wt (A354169 (p + 3)) = 1 ∧ wt (A354169 (p + 4)) = 2 ∧ wt (A354169 (p + 5)) = 1 := by
  rcases h with ⟨_, hbc, _, hef, _, hp0, hp1, hp2, hp3, hp4, hp5, _⟩
  exact ⟨by rw [hp0, wt_two_pow_pair hbc], by rw [hp1, wt_two_pow],
    by rw [hp2, wt_two_pow], by rw [hp3, wt_two_pow],
    by rw [hp4, wt_two_pow_pair hef], by rw [hp5, wt_two_pow]⟩

private lemma realizesBlock_xu_wts {N p b c d e f g h i j : ℕ}
    (hb : RealizesBlock N p (.xu b c d e f g h i j)) :
    wt (A354169 p) = 2 ∧ wt (A354169 (p + 1)) = 1 ∧ wt (A354169 (p + 2)) = 1 ∧
      wt (A354169 (p + 3)) = 1 ∧ wt (A354169 (p + 4)) = 2 ∧ wt (A354169 (p + 5)) = 1 ∧
      wt (A354169 (p + 6)) = 2 ∧ wt (A354169 (p + 7)) = 1 ∧ wt (A354169 (p + 8)) = 2 ∧
      wt (A354169 (p + 9)) = 1 ∧ wt (A354169 (p + 10)) = 1 ∧ wt (A354169 (p + 11)) = 1 := by
  rcases hb with ⟨_, hbc, _, hde, _, hfg, _, _, hhi, _,
    hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11, _⟩
  exact ⟨by rw [hp0, wt_two_pow_pair hbc], by rw [hp1, wt_two_pow],
    by rw [hp2, wt_two_pow], by rw [hp3, wt_two_pow],
    by rw [hp4, wt_two_pow_pair hde], by rw [hp5, wt_two_pow],
    by rw [hp6, wt_two_pow_pair hfg], by rw [hp7, wt_two_pow],
    by rw [hp8, wt_two_pow_pair hhi], by rw [hp9, wt_two_pow],
    by rw [hp10, wt_two_pow], by rw [hp11, wt_two_pow]⟩

private lemma realizesBlock_head_wt {N p : ℕ} {bk : BlockKind}
    (h : RealizesBlock N p bk) : wt (A354169 p) = 2 := by
  cases bk with
  | vw => exact (realizesBlock_vw_wts h).1
  | xu => exact (realizesBlock_xu_wts h).1

private def fseqMatchesA (m N : ℕ) : Prop :=
  (OMA.S_oeis_a355150.fseqList m).length = N + 1 ∧
    ∀ j ≤ N, (OMA.S_oeis_a355150.fseqList m).getD j 0 = wt (A354169 j)

private def PrevEndCond (p : ℕ) : Prop :=
  (wt (A354169 (p - 2)) = 1 ∧ wt (A354169 (p - 1)) = 1) ∨
    (wt (A354169 (p - 2)) = 2 ∧ wt (A354169 (p - 1)) = 1 ∧ wt (A354169 (2 * p - 3)) = 2)

private def fseqRun : ℕ → List ℕ → List ℕ
  | 0, l => l
  | k + 1, l => fseqRun k (OMA.S_oeis_a355150.fseqStep l)

private lemma fseqRun_eq (k m : ℕ) :
    fseqRun k (OMA.S_oeis_a355150.fseqList m) = OMA.S_oeis_a355150.fseqList (m + k) := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    simpa [fseqRun, OMA.S_oeis_a355150.fseqList, Nat.add_assoc, Nat.add_comm] using ih (m + 1)

private lemma fseq_init30_codes :
    OMA.S_oeis_a355150.fseqList 30 = (initCodes ++ [[32, 33]]).map codeWt := by
  have h6 : OMA.S_oeis_a355150.fseqList 6 = (initCodes.take 26).map codeWt := by decide
  have h14 : OMA.S_oeis_a355150.fseqList 14 = (initCodes.take 50).map codeWt := by
    rw [show (14 : ℕ) = 6 + 8 by rfl, ← fseqRun_eq, h6]; decide
  have h22 : OMA.S_oeis_a355150.fseqList 22 = (initCodes.take 74).map codeWt := by
    rw [show (22 : ℕ) = 14 + 8 by rfl, ← fseqRun_eq, h14]; decide
  rw [show (30 : ℕ) = 22 + 8 by rfl, ← fseqRun_eq, h22]
  decide

private lemma fseqMatchesA_30 : fseqMatchesA 30 97 := by
  have h97 : A354169 97 = 2 ^ 32 + 2 ^ 33 :=
    decide_pair2 (by omega) init_freeState (init_unused_pair 32 33 (by omega) (by decide))
  have hlen : (initCodes ++ [[32, 33]]).length = 98 := by rw [List.length_append, initCodes_len]; rfl
  refine ⟨?_, ?_⟩
  · rw [fseq_init30_codes, List.length_map, hlen]
  · intro j hj
    rw [fseq_init30_codes]
    have hj_lt : j < ((initCodes ++ [[32, 33]]).map codeWt).length := by rw [List.length_map, hlen]; omega
    simp only [List.getD, List.getElem?_eq_getElem hj_lt, List.getElem_map, Option.getD_some]
    rcases lt_or_eq_of_le hj with hlt | rfl
    · have hj_c : j < initCodes.length := by rw [initCodes_len]; exact hlt
      rw [List.getElem_append_left hj_c, A354169_init hlt]
      exact (wt_codeVal (initCodes_canon _ (List.getElem_mem hj_c))).symm
    · have hlen_c : initCodes.length ≤ 97 := by rw [initCodes_len]
      rw [List.getElem_append_right hlen_c]
      simp only [initCodes_len, Nat.sub_self, List.getElem_singleton, h97,
        wt_two_pow_pair (by omega : 32 < 33)]
      rfl

private lemma prevEndCond_49 : PrevEndCond 49 := by
  left
  have h47 : A354169 47 = 2 ^ 32 := by rw [A354169_init (by omega)]; rfl
  have h48 : A354169 48 = 2 ^ 33 := by rw [A354169_init (by omega)]; rfl
  exact ⟨by rw [h47, wt_two_pow], by rw [h48, wt_two_pow]⟩

private lemma getD_append_left' {l suf : List ℕ} {j : ℕ} (hj : j < l.length) :
    (l ++ suf).getD j 0 = l.getD j 0 := by
  simp [List.getD, List.getElem?_append_left hj]

private lemma getD_append_right' {l suf : List ℕ} {j : ℕ} (hj : l.length ≤ j) :
    (l ++ suf).getD j 0 = suf.getD (j - l.length) 0 := by
  rw [List.getD, List.getD, List.getElem?_append_right hj]

private lemma fseqStep_true_of {l : List ℕ}
    (h1 : l.getD (l.length - 1) 0 = 2)
    (h2 : (l.getD ((l.length - 1 - 3) / 2) 0 = 1 ∧ l.getD ((l.length - 1 - 1) / 2) 0 = 2) ∨
      (l.getD ((l.length - 1 - 3) / 2) 0 = 2 ∧ l.getD ((l.length - 1 - 1) / 2) 0 = 1 ∧
        l.getD (l.length - 1 - 2) 0 = 1)) :
    OMA.S_oeis_a355150.fseqStep l = l ++ [1, 2] := by
  unfold OMA.S_oeis_a355150.fseqStep
  dsimp only
  rw [if_pos ⟨h1, h2⟩]

private lemma fseqStep_false_of {l : List ℕ}
    (hneg : ¬ (l.getD (l.length - 1) 0 = 2 ∧
      ((l.getD ((l.length - 1 - 3) / 2) 0 = 1 ∧ l.getD ((l.length - 1 - 1) / 2) 0 = 2) ∨
        (l.getD ((l.length - 1 - 3) / 2) 0 = 2 ∧ l.getD ((l.length - 1 - 1) / 2) 0 = 1 ∧
          l.getD (l.length - 1 - 2) 0 = 1)))) :
    OMA.S_oeis_a355150.fseqStep l = l ++ [1, 1, 1, 2] := by
  unfold OMA.S_oeis_a355150.fseqStep
  dsimp only
  rw [if_neg hneg]

private lemma fseqMatchesA_step_false {m N : ℕ} (hN : 3 ≤ N)
    (hm : fseqMatchesA m N)
    (hneg : ¬ (wt (A354169 N) = 2 ∧
      ((wt (A354169 ((N - 3) / 2)) = 1 ∧ wt (A354169 ((N - 1) / 2)) = 2) ∨
        (wt (A354169 ((N - 3) / 2)) = 2 ∧ wt (A354169 ((N - 1) / 2)) = 1 ∧
          wt (A354169 (N - 2)) = 1))))
    (w1 : wt (A354169 (N + 1)) = 1) (w2 : wt (A354169 (N + 2)) = 1)
    (w3 : wt (A354169 (N + 3)) = 1) (w4 : wt (A354169 (N + 4)) = 2) :
    fseqMatchesA (m + 1) (N + 4) := by
  rcases hm with ⟨hlen, hget⟩
  have hstep : OMA.S_oeis_a355150.fseqList (m + 1) = OMA.S_oeis_a355150.fseqList m ++ [1, 1, 1, 2] := by
    change OMA.S_oeis_a355150.fseqStep (OMA.S_oeis_a355150.fseqList m) = _
    refine fseqStep_false_of ?_
    rw [hlen]
    have hn_eq : N + 1 - 1 = N := by omega
    rw [hn_eq, hget N (by omega), hget ((N - 3) / 2) (by omega), hget ((N - 1) / 2) (by omega),
      hget (N - 2) (by omega)]
    exact hneg
  refine ⟨?_, ?_⟩
  · rw [hstep, List.length_append, hlen]; rfl
  · intro j hj
    rw [hstep]
    rcases le_or_gt j N with hle | hgt
    · rw [getD_append_left' (by rw [hlen]; omega), hget j hle]
    · rw [getD_append_right' (by rw [hlen]; omega), hlen]
      rcases (by omega : j = N + 1 ∨ j = N + 2 ∨ j = N + 3 ∨ j = N + 4) with rfl | rfl | rfl | rfl
      · simp [List.getD, w1]
      · simp [List.getD, w2]
      · simp [List.getD, w3]
      · simp [List.getD, w4]

private lemma fseqMatchesA_step_true {m N : ℕ} (hN : 3 ≤ N)
    (hm : fseqMatchesA m N)
    (hpos : wt (A354169 N) = 2 ∧
      ((wt (A354169 ((N - 3) / 2)) = 1 ∧ wt (A354169 ((N - 1) / 2)) = 2) ∨
        (wt (A354169 ((N - 3) / 2)) = 2 ∧ wt (A354169 ((N - 1) / 2)) = 1 ∧
          wt (A354169 (N - 2)) = 1)))
    (w1 : wt (A354169 (N + 1)) = 1) (w2 : wt (A354169 (N + 2)) = 2) :
    fseqMatchesA (m + 1) (N + 2) := by
  rcases hm with ⟨hlen, hget⟩
  have hstep : OMA.S_oeis_a355150.fseqList (m + 1) = OMA.S_oeis_a355150.fseqList m ++ [1, 2] := by
    change OMA.S_oeis_a355150.fseqStep (OMA.S_oeis_a355150.fseqList m) = _
    refine fseqStep_true_of ?_ ?_
    · rw [hlen, show N + 1 - 1 = N by omega, hget N (by omega)]; exact hpos.1
    · rw [hlen, show N + 1 - 1 = N by omega, hget ((N - 3) / 2) (by omega),
        hget ((N - 1) / 2) (by omega), hget (N - 2) (by omega)]
      exact hpos.2
  refine ⟨?_, ?_⟩
  · rw [hstep, List.length_append, hlen]; rfl
  · intro j hj
    rw [hstep]
    rcases le_or_gt j N with hle | hgt
    · rw [getD_append_left' (by rw [hlen]; omega), hget j hle]
    · rw [getD_append_right' (by rw [hlen]; omega), hlen]
      rcases (by omega : j = N + 1 ∨ j = N + 2) with rfl | rfl
      · simp [List.getD, w1]
      · simp [List.getD, w2]

private lemma fseq_vw_step {m p : ℕ} (hp : 7 ≤ p)
    (hm : fseqMatchesA m (2 * p - 1)) (hprev : PrevEndCond p)
    (in0 : wt (A354169 p) = 2) (in1 : wt (A354169 (p + 1)) = 1)
    (in2 : wt (A354169 (p + 2)) = 1) (in3 : wt (A354169 (p + 3)) = 1)
    (in4 : wt (A354169 (p + 4)) = 2) (in5 : wt (A354169 (p + 5)) = 1)
    (_out0 : wt (A354169 (2 * p - 1)) = 2) (out1 : wt (A354169 (2 * p)) = 1)
    (out2 : wt (A354169 (2 * p + 1)) = 1) (out3 : wt (A354169 (2 * p + 2)) = 1)
    (out4 : wt (A354169 (2 * p + 3)) = 2) (out5 : wt (A354169 (2 * p + 4)) = 1)
    (out6 : wt (A354169 (2 * p + 5)) = 2) (out7 : wt (A354169 (2 * p + 6)) = 1)
    (out8 : wt (A354169 (2 * p + 7)) = 1) (out9 : wt (A354169 (2 * p + 8)) = 1)
    (out10 : wt (A354169 (2 * p + 9)) = 2) (out11 : wt (A354169 (2 * p + 10)) = 1)
    (out12 : wt (A354169 (2 * p + 11)) = 2) :
    fseqMatchesA (m + 4) (2 * p + 11) ∧ PrevEndCond (p + 6) := by
  have hm1 : fseqMatchesA (m + 1) (2 * p + 3) := by
    have hneg : ¬ (wt (A354169 (2 * p - 1)) = 2 ∧
        ((wt (A354169 ((2 * p - 1 - 3) / 2)) = 1 ∧ wt (A354169 ((2 * p - 1 - 1) / 2)) = 2) ∨
          (wt (A354169 ((2 * p - 1 - 3) / 2)) = 2 ∧ wt (A354169 ((2 * p - 1 - 1) / 2)) = 1 ∧
            wt (A354169 (2 * p - 1 - 2)) = 1))) := by
      rw [show (2 * p - 1 - 3) / 2 = p - 2 by omega, show (2 * p - 1 - 1) / 2 = p - 1 by omega,
        show 2 * p - 1 - 2 = 2 * p - 3 by omega]
      rcases hprev with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ <;> omega
    simpa [show (2 * p - 1) + 1 = 2 * p by omega, show (2 * p - 1) + 2 = 2 * p + 1 by omega,
      show (2 * p - 1) + 3 = 2 * p + 2 by omega, show (2 * p - 1) + 4 = 2 * p + 3 by omega] using
      fseqMatchesA_step_false (by omega) hm hneg
        (by simpa [show (2 * p - 1) + 1 = 2 * p by omega] using out1)
        (by simpa [show (2 * p - 1) + 2 = 2 * p + 1 by omega] using out2)
        (by simpa [show (2 * p - 1) + 3 = 2 * p + 2 by omega] using out3)
        (by simpa [show (2 * p - 1) + 4 = 2 * p + 3 by omega] using out4)
  have hm2 : fseqMatchesA (m + 2) (2 * p + 5) := by
    have hpos : wt (A354169 (2 * p + 3)) = 2 ∧
        ((wt (A354169 ((2 * p + 3 - 3) / 2)) = 1 ∧ wt (A354169 ((2 * p + 3 - 1) / 2)) = 2) ∨
          (wt (A354169 ((2 * p + 3 - 3) / 2)) = 2 ∧ wt (A354169 ((2 * p + 3 - 1) / 2)) = 1 ∧
            wt (A354169 (2 * p + 3 - 2)) = 1)) := by
      rw [show (2 * p + 3 - 3) / 2 = p by omega, show (2 * p + 3 - 1) / 2 = p + 1 by omega,
        show 2 * p + 3 - 2 = 2 * p + 1 by omega]
      exact ⟨out4, Or.inr ⟨in0, in1, out2⟩⟩
    exact fseqMatchesA_step_true (by omega) hm1 hpos out5 out6
  have hm3 : fseqMatchesA (m + 3) (2 * p + 9) := by
    have hneg : ¬ (wt (A354169 (2 * p + 5)) = 2 ∧
        ((wt (A354169 ((2 * p + 5 - 3) / 2)) = 1 ∧ wt (A354169 ((2 * p + 5 - 1) / 2)) = 2) ∨
          (wt (A354169 ((2 * p + 5 - 3) / 2)) = 2 ∧ wt (A354169 ((2 * p + 5 - 1) / 2)) = 1 ∧
            wt (A354169 (2 * p + 5 - 2)) = 1))) := by
      rw [show (2 * p + 5 - 3) / 2 = p + 1 by omega, show (2 * p + 5 - 1) / 2 = p + 2 by omega]
      omega
    exact fseqMatchesA_step_false (by omega) hm2 hneg out7 out8 out9 out10
  have hm4 : fseqMatchesA (m + 4) (2 * p + 11) := by
    have hpos : wt (A354169 (2 * p + 9)) = 2 ∧
        ((wt (A354169 ((2 * p + 9 - 3) / 2)) = 1 ∧ wt (A354169 ((2 * p + 9 - 1) / 2)) = 2) ∨
          (wt (A354169 ((2 * p + 9 - 3) / 2)) = 2 ∧ wt (A354169 ((2 * p + 9 - 1) / 2)) = 1 ∧
            wt (A354169 (2 * p + 9 - 2)) = 1)) := by
      rw [show (2 * p + 9 - 3) / 2 = p + 3 by omega, show (2 * p + 9 - 1) / 2 = p + 4 by omega]
      exact ⟨out10, Or.inl ⟨in3, in4⟩⟩
    exact fseqMatchesA_step_true (by omega) hm3 hpos out11 out12
  refine ⟨hm4, Or.inr ⟨?_, ?_, ?_⟩⟩
  · rw [show p + 6 - 2 = p + 4 by omega]; exact in4
  · rw [show p + 6 - 1 = p + 5 by omega]; exact in5
  · rw [show 2 * (p + 6) - 3 = 2 * p + 9 by omega]; exact out10

private lemma fseq_xu_step {m p : ℕ} (hp : 13 ≤ p)
    (hm : fseqMatchesA m (2 * p - 1)) (hprev : PrevEndCond p)
    (in0 : wt (A354169 p) = 2) (in1 : wt (A354169 (p + 1)) = 1)
    (in2 : wt (A354169 (p + 2)) = 1) (in3 : wt (A354169 (p + 3)) = 1)
    (in4 : wt (A354169 (p + 4)) = 2) (in5 : wt (A354169 (p + 5)) = 1)
    (in6 : wt (A354169 (p + 6)) = 2) (in7 : wt (A354169 (p + 7)) = 1)
    (in8 : wt (A354169 (p + 8)) = 2) (_in9 : wt (A354169 (p + 9)) = 1)
    (in10 : wt (A354169 (p + 10)) = 1) (in11 : wt (A354169 (p + 11)) = 1)
    (out0 : wt (A354169 (2 * p - 1)) = 2) (out1 : wt (A354169 (2 * p)) = 1)
    (out2 : wt (A354169 (2 * p + 1)) = 1) (out3 : wt (A354169 (2 * p + 2)) = 1)
    (out4 : wt (A354169 (2 * p + 3)) = 2) (out5 : wt (A354169 (2 * p + 4)) = 1)
    (out6 : wt (A354169 (2 * p + 5)) = 2) (out7 : wt (A354169 (2 * p + 6)) = 1)
    (out8 : wt (A354169 (2 * p + 7)) = 1) (out9 : wt (A354169 (2 * p + 8)) = 1)
    (out10 : wt (A354169 (2 * p + 9)) = 2) (out11 : wt (A354169 (2 * p + 10)) = 1)
    (out12 : wt (A354169 (2 * p + 11)) = 2) (out13 : wt (A354169 (2 * p + 12)) = 1)
    (out14 : wt (A354169 (2 * p + 13)) = 1) (out15 : wt (A354169 (2 * p + 14)) = 1)
    (out16 : wt (A354169 (2 * p + 15)) = 2) (out17 : wt (A354169 (2 * p + 16)) = 1)
    (out18 : wt (A354169 (2 * p + 17)) = 2) (out19 : wt (A354169 (2 * p + 18)) = 1)
    (out20 : wt (A354169 (2 * p + 19)) = 2) (out21 : wt (A354169 (2 * p + 20)) = 1)
    (out22 : wt (A354169 (2 * p + 21)) = 1) (out23 : wt (A354169 (2 * p + 22)) = 1)
    (out24 : wt (A354169 (2 * p + 23)) = 2) :
    fseqMatchesA (m + 8) (2 * p + 23) ∧ PrevEndCond (p + 12) := by
  obtain ⟨hm4, hprev6⟩ := fseq_vw_step (by omega) hm hprev
    in0 in1 in2 in3 in4 in5
    out0 out1 out2 out3 out4 out5 out6 out7 out8 out9 out10 out11 out12
  have hm5 : fseqMatchesA (m + 5) (2 * p + 15) := by
    have hneg : ¬ (wt (A354169 (2 * p + 11)) = 2 ∧
        ((wt (A354169 ((2 * p + 11 - 3) / 2)) = 1 ∧ wt (A354169 ((2 * p + 11 - 1) / 2)) = 2) ∨
          (wt (A354169 ((2 * p + 11 - 3) / 2)) = 2 ∧ wt (A354169 ((2 * p + 11 - 1) / 2)) = 1 ∧
            wt (A354169 (2 * p + 11 - 2)) = 1))) := by
      rw [show (2 * p + 11 - 3) / 2 = p + 4 by omega, show (2 * p + 11 - 1) / 2 = p + 5 by omega,
        show 2 * p + 11 - 2 = 2 * p + 9 by omega]
      omega
    exact fseqMatchesA_step_false (by omega) hm4 hneg out13 out14 out15 out16
  have hm6 : fseqMatchesA (m + 6) (2 * p + 17) := by
    have hpos : wt (A354169 (2 * p + 15)) = 2 ∧
        ((wt (A354169 ((2 * p + 15 - 3) / 2)) = 1 ∧ wt (A354169 ((2 * p + 15 - 1) / 2)) = 2) ∨
          (wt (A354169 ((2 * p + 15 - 3) / 2)) = 2 ∧ wt (A354169 ((2 * p + 15 - 1) / 2)) = 1 ∧
            wt (A354169 (2 * p + 15 - 2)) = 1)) := by
      rw [show (2 * p + 15 - 3) / 2 = p + 6 by omega, show (2 * p + 15 - 1) / 2 = p + 7 by omega,
        show 2 * p + 15 - 2 = 2 * p + 13 by omega]
      exact ⟨out16, Or.inr ⟨in6, in7, out14⟩⟩
    exact fseqMatchesA_step_true (by omega) hm5 hpos out17 out18
  have hm7 : fseqMatchesA (m + 7) (2 * p + 19) := by
    have hpos : wt (A354169 (2 * p + 17)) = 2 ∧
        ((wt (A354169 ((2 * p + 17 - 3) / 2)) = 1 ∧ wt (A354169 ((2 * p + 17 - 1) / 2)) = 2) ∨
          (wt (A354169 ((2 * p + 17 - 3) / 2)) = 2 ∧ wt (A354169 ((2 * p + 17 - 1) / 2)) = 1 ∧
            wt (A354169 (2 * p + 17 - 2)) = 1)) := by
      rw [show (2 * p + 17 - 3) / 2 = p + 7 by omega, show (2 * p + 17 - 1) / 2 = p + 8 by omega]
      exact ⟨out18, Or.inl ⟨in7, in8⟩⟩
    exact fseqMatchesA_step_true (by omega) hm6 hpos out19 out20
  have hm8 : fseqMatchesA (m + 8) (2 * p + 23) := by
    have hneg : ¬ (wt (A354169 (2 * p + 19)) = 2 ∧
        ((wt (A354169 ((2 * p + 19 - 3) / 2)) = 1 ∧ wt (A354169 ((2 * p + 19 - 1) / 2)) = 2) ∨
          (wt (A354169 ((2 * p + 19 - 3) / 2)) = 2 ∧ wt (A354169 ((2 * p + 19 - 1) / 2)) = 1 ∧
            wt (A354169 (2 * p + 19 - 2)) = 1))) := by
      rw [show (2 * p + 19 - 3) / 2 = p + 8 by omega, show (2 * p + 19 - 1) / 2 = p + 9 by omega,
        show 2 * p + 19 - 2 = 2 * p + 17 by omega]
      omega
    exact fseqMatchesA_step_false (by omega) hm7 hneg out21 out22 out23 out24
  refine ⟨hm8, Or.inl ⟨?_, ?_⟩⟩
  · rw [show p + 12 - 2 = p + 10 by omega]; exact in10
  · rw [show p + 12 - 1 = p + 11 by omega]; exact in11

private lemma eq_vw_of_shape_false (bk : BlockKind) (h : bk.shape = false) :
    ∃ b c d e f, bk = .vw b c d e f := by
  cases bk with
  | vw => exact ⟨_, _, _, _, _, rfl⟩
  | xu => simp [BlockKind.shape] at h

private lemma eq_xu_of_shape_true (bk : BlockKind) (h : bk.shape = true) :
    ∃ b c d e f g h' i j, bk = .xu b c d e f g h' i j := by
  cases bk with
  | vw => simp [BlockKind.shape] at h
  | xu => exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩

private lemma fseq_of_doubled_blocks : ∀ (bs : List BlockKind) {N₁ N₂ p m : ℕ} (bs' : List BlockKind),
    RealizesBlocks N₁ p bs →
    RealizesBlocks N₂ (2 * p - 1) bs' →
    bs'.map BlockKind.shape = doubleShapes (bs.map BlockKind.shape) →
    fseqMatchesA m (2 * p - 1) →
    PrevEndCond p →
    wt (A354169 (2 * (p + blocksLen bs) - 1)) = 2 →
    ∃ m', fseqMatchesA m' (2 * (p + blocksLen bs) - 1) ∧
      (bs ≠ [] → PrevEndCond (p + blocksLen bs)) := by
  intro bs
  induction bs with
  | nil =>
    intro N₁ N₂ p m bs' _ _ _ hm _ _
    exact ⟨m, by simpa [blocksLen] using hm, fun h => absurd rfl h⟩
  | cons bk rest ih =>
    intro N₁ N₂ p m bs' ⟨hbk, hrest⟩ hbs' hshape hm hprev hfinal
    cases bk with
    | vw b c d e f =>
      rcases bs' with _ | ⟨b1, _ | ⟨b2, rest'⟩⟩
      · simp [BlockKind.shape, doubleShapes] at hshape
      · simp [BlockKind.shape, doubleShapes] at hshape
      · simp only [List.map_cons, BlockKind.shape, doubleShapes, List.cons.injEq] at hshape
        rcases hshape with ⟨hb1_s, hb2_s, hrest_s⟩
        obtain ⟨b₁, c₁, d₁, e₁, f₁, rfl⟩ := eq_vw_of_shape_false b1 hb1_s
        obtain ⟨b₂, c₂, d₂, e₂, f₂, rfl⟩ := eq_vw_of_shape_false b2 hb2_s
        rcases hbs' with ⟨hb1, hb2, hrest'⟩
        have hp7 : 7 ≤ p := hbk.1
        have hb2' : RealizesBlock N₂ (2 * p + 5) (.vw b₂ c₂ d₂ e₂ f₂) := by
          simpa [BlockKind.len, show (2 * p - 1) + 6 = 2 * p + 5 by omega] using hb2
        have hrest'' : RealizesBlocks N₂ (2 * p + 11) rest' := by
          simpa [BlockKind.len, show (2 * p - 1) + 6 + 6 = 2 * p + 11 by omega] using hrest'
        have hw_2p11 : wt (A354169 (2 * p + 11)) = 2 := by
          cases rest with
          | nil =>
            simpa [blocksLen, BlockKind.len, show 2 * (p + 6) - 1 = 2 * p + 11 by omega] using hfinal
          | cons nxt rest2 =>
            cases rest' with
            | nil =>
              have : doubleShapes (BlockKind.shape nxt :: rest2.map BlockKind.shape) = [] := hrest_s.symm
              cases hn : nxt.shape <;> simp [hn, doubleShapes] at this
            | cons nxt' _ =>
              exact realizesBlock_head_wt hrest''.1
        obtain ⟨in0, in1, in2, in3, in4, in5⟩ := realizesBlock_vw_wts hbk
        obtain ⟨o0, o1, o2, o3, o4, o5⟩ := realizesBlock_vw_wts hb1
        obtain ⟨o6, o7, o8, o9, o10, o11⟩ := realizesBlock_vw_wts hb2'
        obtain ⟨hm4, hprev6⟩ := fseq_vw_step hp7 hm hprev
          in0 in1 in2 in3 in4 in5
          o0 (by simpa [show (2 * p - 1) + 1 = 2 * p by omega] using o1)
          (by simpa [show (2 * p - 1) + 2 = 2 * p + 1 by omega] using o2)
          (by simpa [show (2 * p - 1) + 3 = 2 * p + 2 by omega] using o3)
          (by simpa [show (2 * p - 1) + 4 = 2 * p + 3 by omega] using o4)
          (by simpa [show (2 * p - 1) + 5 = 2 * p + 4 by omega] using o5)
          o6 o7 o8 o9 o10 o11 hw_2p11
        have h2p6 : 2 * (p + 6) - 1 = 2 * p + 11 := by omega
        obtain ⟨m', hm', hprev_rest⟩ := ih (p := p + 6) rest'
          (by simpa [BlockKind.len] using hrest)
          (by rwa [h2p6]) hrest_s (by rwa [h2p6]) hprev6
          (by simpa [blocksLen, BlockKind.len, Nat.add_assoc] using hfinal)
        refine ⟨m', by simpa [blocksLen, BlockKind.len, Nat.add_assoc] using hm', fun _ => ?_⟩
        cases rest with
        | nil => simpa [blocksLen, BlockKind.len] using hprev6
        | cons _ _ =>
          simpa [blocksLen, BlockKind.len, Nat.add_assoc] using hprev_rest (by simp)
    | xu b c d e f g h i j =>
      rcases bs' with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest'⟩⟩⟩
      · simp [BlockKind.shape, doubleShapes] at hshape
      · simp [BlockKind.shape, doubleShapes] at hshape
      · simp [BlockKind.shape, doubleShapes] at hshape
      · simp only [List.map_cons, BlockKind.shape, doubleShapes, List.cons.injEq] at hshape
        rcases hshape with ⟨hb1_s, hb2_s, hb3_s, hrest_s⟩
        obtain ⟨b₁, c₁, d₁, e₁, f₁, rfl⟩ := eq_vw_of_shape_false b1 hb1_s
        obtain ⟨b₂, c₂, d₂, e₂, f₂, rfl⟩ := eq_vw_of_shape_false b2 hb2_s
        obtain ⟨b₃, c₃, d₃, e₃, f₃, g₃, h₃, i₃, j₃, rfl⟩ := eq_xu_of_shape_true b3 hb3_s
        rcases hbs' with ⟨hb1, hb2, hb3, hrest'⟩
        have hp13 : 13 ≤ p := hbk.1
        have hb2' : RealizesBlock N₂ (2 * p + 5) (.vw b₂ c₂ d₂ e₂ f₂) := by
          simpa [BlockKind.len, show (2 * p - 1) + 6 = 2 * p + 5 by omega] using hb2
        have hb3' : RealizesBlock N₂ (2 * p + 11) (.xu b₃ c₃ d₃ e₃ f₃ g₃ h₃ i₃ j₃) := by
          simpa [BlockKind.len, show (2 * p - 1) + 6 + 6 = 2 * p + 11 by omega] using hb3
        have hrest'' : RealizesBlocks N₂ (2 * p + 23) rest' := by
          simpa [BlockKind.len, show (2 * p - 1) + 6 + 6 + 12 = 2 * p + 23 by omega] using hrest'
        have hw_2p23 : wt (A354169 (2 * p + 23)) = 2 := by
          cases rest with
          | nil =>
            simpa [blocksLen, BlockKind.len, show 2 * (p + 12) - 1 = 2 * p + 23 by omega] using hfinal
          | cons nxt rest2 =>
            cases rest' with
            | nil =>
              have : doubleShapes (BlockKind.shape nxt :: rest2.map BlockKind.shape) = [] := hrest_s.symm
              cases hn : nxt.shape <;> simp [hn, doubleShapes] at this
            | cons nxt' _ =>
              exact realizesBlock_head_wt hrest''.1
        obtain ⟨in0, in1, in2, in3, in4, in5, in6, in7, in8, in9, in10, in11⟩ :=
          realizesBlock_xu_wts hbk
        obtain ⟨o0, o1, o2, o3, o4, o5⟩ := realizesBlock_vw_wts hb1
        obtain ⟨o6, o7, o8, o9, o10, o11⟩ := realizesBlock_vw_wts hb2'
        obtain ⟨o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23⟩ :=
          realizesBlock_xu_wts hb3'
        obtain ⟨hm8, hprev12⟩ := fseq_xu_step hp13 hm hprev
          in0 in1 in2 in3 in4 in5 in6 in7 in8 in9 in10 in11
          o0 (by simpa [show (2 * p - 1) + 1 = 2 * p by omega] using o1)
          (by simpa [show (2 * p - 1) + 2 = 2 * p + 1 by omega] using o2)
          (by simpa [show (2 * p - 1) + 3 = 2 * p + 2 by omega] using o3)
          (by simpa [show (2 * p - 1) + 4 = 2 * p + 3 by omega] using o4)
          (by simpa [show (2 * p - 1) + 5 = 2 * p + 4 by omega] using o5)
          o6 o7 o8 o9 o10 o11
          o12 o13 o14 o15 o16 o17 o18 o19 o20 o21 o22 o23 hw_2p23
        have h2p12 : 2 * (p + 12) - 1 = 2 * p + 23 := by omega
        obtain ⟨m', hm', hprev_rest⟩ := ih (p := p + 12) rest'
          (by simpa [BlockKind.len] using hrest)
          (by rwa [h2p12]) hrest_s (by rwa [h2p12]) hprev12
          (by simpa [blocksLen, BlockKind.len, Nat.add_assoc] using hfinal)
        refine ⟨m', by simpa [blocksLen, BlockKind.len, Nat.add_assoc] using hm', fun _ => ?_⟩
        cases rest with
        | nil => simpa [blocksLen, BlockKind.len] using hprev12
        | cons _ _ =>
          simpa [blocksLen, BlockKind.len, Nat.add_assoc] using hprev_rest (by simp)

private lemma R_fseq (m : ℕ) :
    ∃ M, fseqMatchesA M (rStart (m + 1)) ∧ PrevEndCond (rStart m) := by
  induction m with
  | zero => exact ⟨30, fseqMatchesA_30, prevEndCond_49⟩
  | succ m ih =>
    rcases ih with ⟨M, hM, hprev⟩
    obtain ⟨bs0, _, _, _, hbs0, _, _, _, hlen0, hsh0⟩ := R_exists m
    obtain ⟨bs1, _, _, _, hbs1, _, _, _, _, hsh1⟩ := R_exists (m + 1)
    obtain ⟨bs2, _, _, _, hbs2, _, _, _, _, hsh2⟩ := R_exists (m + 2)
    have hshape_rel : bs1.map BlockKind.shape = doubleShapes (bs0.map BlockKind.shape) := by
      rw [hsh1, hsh0, rShapes]
    have hbs0_ne : bs0 ≠ [] := by
      intro hnil
      rw [hnil] at hsh0
      exact rShapes_ne_nil m hsh0.symm
    have hhead2 : wt (A354169 (rStart (m + 2))) = 2 := by
      rcases bs2 with _ | ⟨bk2, _⟩
      · exact absurd hsh2.symm (rShapes_ne_nil (m + 2))
      · exact realizesBlock_head_wt hbs2.1
    have h1 : 2 * rStart m - 1 = rStart (m + 1) := (rStart_succ m).symm
    have h2 : rStart m + blocksLen bs0 = rStart (m + 1) := by
      rw [hlen0, rStart_add]
    have h3 : 2 * (rStart m + blocksLen bs0) - 1 = rStart (m + 2) := by
      rw [h2, ← rStart_succ]
    obtain ⟨M', hM', hprev'⟩ := fseq_of_doubled_blocks bs0 bs1 hbs0
      (by rwa [h1]) hshape_rel (by rwa [h1]) hprev (by rwa [h3])
    exact ⟨M', by simpa [h3] using hM', by simpa [h2] using hprev' hbs0_ne⟩

private lemma fseqStep_prefix (l : List ℕ) :
    ∀ j < l.length, (OMA.S_oeis_a355150.fseqStep l).getD j 0 = l.getD j 0 := by
  intro j hj
  unfold OMA.S_oeis_a355150.fseqStep
  dsimp only
  split_ifs <;> exact getD_append_left' hj

private lemma fseqStep_length (l : List ℕ) :
    (OMA.S_oeis_a355150.fseqStep l).length = l.length + 2 ∨
      (OMA.S_oeis_a355150.fseqStep l).length = l.length + 4 := by
  unfold OMA.S_oeis_a355150.fseqStep
  dsimp only
  split_ifs with h
  · left; simp
  · right; simp

private lemma fseqList_length_ge (m : ℕ) :
    6 + 2 * m ≤ (OMA.S_oeis_a355150.fseqList m).length := by
  induction m with
  | zero => decide
  | succ m ih =>
    change 6 + 2 * (m + 1) ≤ (OMA.S_oeis_a355150.fseqStep (OMA.S_oeis_a355150.fseqList m)).length
    rcases fseqStep_length (OMA.S_oeis_a355150.fseqList m) with h | h <;> omega

private lemma fseqList_len_mono {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) :
    (OMA.S_oeis_a355150.fseqList m₁).length ≤ (OMA.S_oeis_a355150.fseqList m₂).length := by
  induction m₂ with
  | zero =>
    have : m₁ = 0 := by omega
    subst this; exact le_refl _
  | succ m₂ ih =>
    rcases lt_or_eq_of_le hle with hlt | rfl
    · have h1 := ih (Nat.lt_succ_iff.mp hlt)
      change _ ≤ (OMA.S_oeis_a355150.fseqStep (OMA.S_oeis_a355150.fseqList m₂)).length
      rcases fseqStep_length (OMA.S_oeis_a355150.fseqList m₂) with h | h <;> omega
    · exact le_refl _

private lemma fseqList_mono {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) :
    ∀ j < (OMA.S_oeis_a355150.fseqList m₁).length,
      (OMA.S_oeis_a355150.fseqList m₂).getD j 0 = (OMA.S_oeis_a355150.fseqList m₁).getD j 0 := by
  induction m₂ with
  | zero =>
    have hm : m₁ = 0 := by omega
    subst hm; intro _ _; rfl
  | succ m₂ ih =>
    rcases lt_or_eq_of_le hle with hlt | rfl
    · have hm1 : m₁ ≤ m₂ := Nat.lt_succ_iff.mp hlt
      intro j hj
      have hlen_le := fseqList_len_mono hm1
      change (OMA.S_oeis_a355150.fseqStep (OMA.S_oeis_a355150.fseqList m₂)).getD j 0 = _
      rw [fseqStep_prefix _ j (lt_of_lt_of_le hj hlen_le), ih hm1 j hj]
    · intro _ _; rfl

private lemma fseqList_vals (m : ℕ) :
    ∀ j, 1 ≤ j → j < (OMA.S_oeis_a355150.fseqList m).length →
      (OMA.S_oeis_a355150.fseqList m).getD j 0 = 1 ∨
        (OMA.S_oeis_a355150.fseqList m).getD j 0 = 2 := by
  induction m with
  | zero =>
    intro j hj1 hj2
    have hlen0 : (OMA.S_oeis_a355150.fseqList 0).length = 6 := rfl
    rw [hlen0] at hj2
    rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with rfl | rfl | rfl | rfl | rfl <;>
      decide
  | succ m ih =>
    intro j hj1 hj2
    rcases lt_or_ge j (OMA.S_oeis_a355150.fseqList m).length with hlt | hge
    · change (OMA.S_oeis_a355150.fseqStep (OMA.S_oeis_a355150.fseqList m)).getD j 0 = 1 ∨
        (OMA.S_oeis_a355150.fseqStep (OMA.S_oeis_a355150.fseqList m)).getD j 0 = 2
      simp only [fseqStep_prefix _ j hlt]
      exact ih j hj1 hlt
    · change (OMA.S_oeis_a355150.fseqStep (OMA.S_oeis_a355150.fseqList m)).getD j 0 = 1 ∨
        (OMA.S_oeis_a355150.fseqStep (OMA.S_oeis_a355150.fseqList m)).getD j 0 = 2
      change j < (OMA.S_oeis_a355150.fseqStep (OMA.S_oeis_a355150.fseqList m)).length at hj2
      unfold OMA.S_oeis_a355150.fseqStep at hj2 ⊢
      dsimp only at hj2 ⊢
      split_ifs at hj2 ⊢ with hcond
      · rw [getD_append_right' hge]
        have hd : j - (OMA.S_oeis_a355150.fseqList m).length = 0 ∨
            j - (OMA.S_oeis_a355150.fseqList m).length = 1 := by simp at hj2; omega
        rcases hd with h | h <;> simp [List.getD, h]
      · rw [getD_append_right' hge]
        have hd : j - (OMA.S_oeis_a355150.fseqList m).length = 0 ∨
            j - (OMA.S_oeis_a355150.fseqList m).length = 1 ∨
            j - (OMA.S_oeis_a355150.fseqList m).length = 2 ∨
            j - (OMA.S_oeis_a355150.fseqList m).length = 3 := by simp at hj2; omega
        rcases hd with h | h | h | h <;> simp [List.getD, h]

private lemma main_eq_fseq (n : ℕ) :
    OMA.S_oeis_a355150.a n = OMA.S_oeis_a355150.fseq n := by
  obtain ⟨M, ⟨hlenM, hgetM⟩, _⟩ := R_fseq n
  have hn_lt : n < rStart (n + 1) := by
    have hp := Nat.lt_two_pow_self (n := n)
    simp only [rStart, Nat.pow_succ]; omega
  have h1 : wt (A354169 n) = (OMA.S_oeis_a355150.fseqList M).getD n 0 :=
    (hgetM n (le_of_lt hn_lt)).symm
  have hMn : (OMA.S_oeis_a355150.fseqList M).getD n 0 = (OMA.S_oeis_a355150.fseqList n).getD n 0 := by
    rcases le_or_gt n M with hle | hgt
    · exact fseqList_mono hle n (by have := fseqList_length_ge n; omega)
    · exact (fseqList_mono (le_of_lt hgt) n (by rw [hlenM]; omega)).symm
  simpa [OMA.S_oeis_a355150.a, wt, OMA.S_oeis_a355150.fseq] using h1.trans hMn

private lemma main_vals (n : ℕ) (hn : 1 ≤ n) :
    OMA.S_oeis_a355150.a n = 1 ∨ OMA.S_oeis_a355150.a n = 2 := by
  rw [main_eq_fseq n]
  exact fseqList_vals n n hn (by have := fseqList_length_ge n; omega)

end OMA.P_oeis_a355150

theorem OMA.rootSolution_oeis_a355150 : type_of% @OMA.S_oeis_a355150.main :=
  ⟨OMA.P_oeis_a355150.main_eq_fseq, OMA.P_oeis_a355150.main_vals⟩

theorem OMA.solution : OMA.R_oeis_a355150_R1.H1 :=
  OMA.rootSolution_oeis_a355150.1
