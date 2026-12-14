import OMAStatements.S_oeis_a373317

namespace OEISA373317Proof

open OMA.S_oeis_a373317

/-- An imbalance is at most the total letter sum. -/
lemma le_sum_of_hasImbalance {n : ℕ} {w : List ℕ} (h : hasImbalance n w) : n ≤ w.sum := by
  obtain ⟨i, hi⟩ := h
  have htd := List.sum_take_add_sum_drop w i.val
  subst hi
  unfold Nat.dist
  omega

/-- A group below one thousand has letter sum at most `314`. -/
lemma triple_sum_le_fin : ∀ m : Fin 1000, (triple m.val).sum ≤ 314 := by
  decide +kernel

lemma triple_sum_le (m : ℕ) (hm : m < 1000) : (triple m).sum ≤ 314 :=
  triple_sum_le_fin ⟨m, hm⟩

lemma scaleNames_sum_le : ∀ j : Fin 22, (ranks scaleNames[j.val]!).sum ≤ 216 := by
  decide +kernel

lemma scale_sum_le (extra : ℕ → List Char) (hextra : ∀ i, (ranks (extra i)).sum ≤ 216)
    (i : ℕ) : (scale extra i).sum ≤ 216 := by
  unfold scale
  split_ifs with hi
  · exact scaleNames_sum_le ⟨i, hi⟩
  · exact hextra i

lemma spell_zero (extra : ℕ → List Char) : ∀ f i, spell extra f i 0 = [] := by
  intro f
  induction f with
  | zero => intro i; rfl
  | succ f ih => intro i; simp [spell, ih]

/-- Every group contributes at most `314 + 216 = 530`. -/
lemma spell_sum_le (extra : ℕ → List Char) (hextra : ∀ i, (ranks (extra i)).sum ≤ 216) :
    ∀ f i n k, n < 1000 ^ k → (spell extra f i n).sum ≤ 530 * k := by
  intro f
  induction f with
  | zero => intro i n k _; simp [spell]
  | succ f ih =>
    intro i n k hn
    rcases k with _ | k
    · have hn0 : n = 0 := by simpa using hn
      subst hn0
      simp [spell_zero]
    · have hdiv : n / 1000 < 1000 ^ k := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num)]
        simpa [pow_succ] using hn
      have h1 := ih (i + 1) (n / 1000) k hdiv
      have h2 : (if n % 1000 = 0 then [] else triple (n % 1000) ++ scale extra i).sum
          ≤ 530 := by
        split_ifs
        · simp
        · rw [List.sum_append]
          have := triple_sum_le (n % 1000) (Nat.mod_lt _ (by norm_num))
          have := scale_sum_le extra hextra i
          omega
      simp only [spell, List.sum_append]
      omega

lemma scale_zero (extra : ℕ → List Char) : scale extra 0 = [] := rfl

lemma spell_top (extra : ℕ → List Char) (f n : ℕ) :
    spell extra (f + 1) 0 n =
      spell extra f 1 (n / 1000) ++ (if n % 1000 = 0 then [] else triple (n % 1000)) := by
  simp only [spell, scale_zero, List.append_nil]

lemma key (k : ℕ) (hk : 1 ≤ k) : 530 * k + 314 < 1000 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · norm_num
    · have h1 := ih hk'
      have h2 : 1 ≤ 1000 ^ k := Nat.one_le_pow _ _ (by norm_num)
      rw [pow_succ]
      omega

lemma terms_lt {n : ℕ} (h : n ∈ terms) : n ≤ 236 := by
  simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at h
  omega

lemma small_case : ∀ m : Fin 315, 0 < m.val →
    (hasImbalance m.val (triple m.val) ↔ m.val ∈ terms) := by
  unfold hasImbalance
  decide +kernel

theorem main_proof : ∀ (extra : ℕ → List Char),
    (∀ i, (ranks (extra i)).sum ≤ 216) →
    ∀ fuel n : ℕ, 0 < n → n < 1000 ^ fuel →
      (hasImbalance n (spell extra fuel 0 n) ↔ n ∈ terms) := by
  intro extra hextra fuel n hn hfuel
  rcases fuel with _ | f
  · simp at hfuel
    omega
  rw [spell_top]
  by_cases hsmall : n < 1000
  · have hq : n / 1000 = 0 := Nat.div_eq_of_lt hsmall
    have hr : n % 1000 = n := Nat.mod_eq_of_lt hsmall
    have hne : n ≠ 0 := by omega
    rw [hq, spell_zero, hr, if_neg hne, List.nil_append]
    by_cases h315 : n < 315
    · exact small_case ⟨n, h315⟩ hn
    · constructor
      · intro himb
        have := le_sum_of_hasImbalance himb
        have := triple_sum_le n hsmall
        omega
      · intro hmem
        have := terms_lt hmem
        omega
  · push_neg at hsmall
    set k := Nat.log 1000 n with hk
    have hlow : 1000 ^ k ≤ n := Nat.pow_log_le_self 1000 (by omega)
    have hhigh : n < 1000 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · rw [h0] at hhigh
        omega
      · exact h0
    have hdiv : n / 1000 < 1000 ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]
      simpa [pow_succ] using hhigh
    have h1 := spell_sum_le extra hextra f 1 (n / 1000) k hdiv
    have h2 : (if n % 1000 = 0 then [] else triple (n % 1000)).sum ≤ 314 := by
      split_ifs
      · simp
      · exact triple_sum_le (n % 1000) (Nat.mod_lt _ (by norm_num))
    have h3 := key k hk1
    constructor
    · intro himb
      have h4 := le_sum_of_hasImbalance himb
      rw [List.sum_append] at h4
      omega
    · intro hmem
      have := terms_lt hmem
      omega

end OEISA373317Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a373317.main := OEISA373317Proof.main_proof
