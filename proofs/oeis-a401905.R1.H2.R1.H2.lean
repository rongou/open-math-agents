import OMAReductions.R_oeis_a401905_R1_H2_R1

namespace OMA.P_oeis_a401905_R1_H2_R1_H2

private def binVal (L : List ℕ) : ℚ :=
  (L.map fun e => 1 / (2 : ℚ) ^ e).sum

private lemma binVal_nonneg (L : List ℕ) : 0 ≤ binVal L := by
  induction L with
  | nil => simp [binVal]
  | cons a t ih =>
    simp only [binVal, List.map_cons, List.sum_cons] at ih ⊢
    positivity

private lemma binVal_lt (L : List ℕ) (k : ℕ) (hinc : L.Pairwise (· < ·))
    (hle : ∀ e ∈ L, k ≤ e) : binVal L < 2 / (2 : ℚ) ^ k := by
  induction L generalizing k with
  | nil =>
    simp only [binVal, List.map_nil, List.sum_nil]
    positivity
  | cons a t ih =>
    rw [List.pairwise_cons] at hinc
    have hka : k ≤ a := hle a (by simp)
    have ht_le : ∀ e ∈ t, a + 1 ≤ e := fun e he => hinc.1 e he
    have hrest : binVal t < 2 / (2 : ℚ) ^ (a + 1) := ih (a + 1) hinc.2 ht_le
    have hstep : 1 / (2 : ℚ) ^ a + 2 / (2 : ℚ) ^ (a + 1) = 2 / (2 : ℚ) ^ a := by
      rw [pow_succ]; ring
    have hmono : (2 : ℚ) / (2 : ℚ) ^ a ≤ 2 / (2 : ℚ) ^ k := by
      gcongr; norm_num
    simp only [binVal, List.map_cons, List.sum_cons] at hrest ⊢
    linarith

private lemma binVal_le_geom (L : List ℕ) (k : ℕ) (hinc : L.Pairwise (· < ·))
    (hle : ∀ e ∈ L, k ≤ e) :
    binVal L ≤ 2 / (2 : ℚ) ^ k - 2 / (2 : ℚ) ^ (k + L.length) := by
  induction L generalizing k with
  | nil =>
    simp [binVal]
  | cons a t ih =>
    rw [List.pairwise_cons] at hinc
    have hka : k ≤ a := hle a (by simp)
    have ht_le : ∀ e ∈ t, a + 1 ≤ e := fun e he => hinc.1 e he
    have hrest := ih (a + 1) hinc.2 ht_le
    simp only [binVal, List.map_cons, List.sum_cons, List.length_cons] at hrest ⊢
    have h1 : 1 / (2 : ℚ) ^ a + (2 / (2 : ℚ) ^ (a + 1) - 2 / (2 : ℚ) ^ (a + 1 + t.length)) =
        2 / (2 : ℚ) ^ a * (1 - 1 / (2 : ℚ) ^ (t.length + 1)) := by
      have hpow1 : (2 : ℚ) ^ (a + 1) = (2 : ℚ) ^ a * 2 := pow_succ 2 a
      have hpow2 : (2 : ℚ) ^ (a + 1 + t.length) = (2 : ℚ) ^ a * (2 : ℚ) ^ (t.length + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow1, hpow2]; field_simp; ring
    have h2 : 2 / (2 : ℚ) ^ k - 2 / (2 : ℚ) ^ (k + (t.length + 1)) =
        2 / (2 : ℚ) ^ k * (1 - 1 / (2 : ℚ) ^ (t.length + 1)) := by
      rw [pow_add]; field_simp
    have hfac : 0 ≤ 1 - 1 / (2 : ℚ) ^ (t.length + 1) := by
      have hge : (1 : ℚ) ≤ (2 : ℚ) ^ (t.length + 1) := one_le_pow₀ (by norm_num)
      have hdiv : 1 / (2 : ℚ) ^ (t.length + 1) ≤ 1 := (div_le_one (by positivity)).mpr hge
      linarith
    have hmono : (2 : ℚ) / (2 : ℚ) ^ a ≤ 2 / (2 : ℚ) ^ k := by
      gcongr; norm_num
    have hmul : 2 / (2 : ℚ) ^ a * (1 - 1 / (2 : ℚ) ^ (t.length + 1)) ≤
        2 / (2 : ℚ) ^ k * (1 - 1 / (2 : ℚ) ^ (t.length + 1)) :=
      mul_le_mul_of_nonneg_right hmono hfac
    linarith

private lemma binVal_split (L : List ℕ) :
    binVal L = binVal (L.filter (fun e => decide (e ≤ 50))) +
      binVal (L.filter (fun e => decide (50 < e))) := by
  induction L with
  | nil => simp [binVal]
  | cons a t ih =>
    simp only [binVal, List.map_cons, List.sum_cons, List.filter_cons] at ih ⊢
    by_cases h : a ≤ 50
    · have h2 : ¬ (50 < a) := by omega
      simp [h, h2]; simp only [one_div] at ih; linarith
    · have h2 : 50 < a := by omega
      simp [h, h2]; simp only [one_div] at ih; linarith

private lemma length_split (L : List ℕ) :
    L.length = (L.filter (fun e => decide (e ≤ 50))).length +
      (L.filter (fun e => decide (50 < e))).length := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.filter_cons]
    by_cases h : a ≤ 50
    · have h2 : ¬ (50 < a) := by omega
      simp [h, h2]
      omega
    · have h2 : 50 < a := by omega
      simp [h, h2]
      omega

private def toNat50 (L : List ℕ) : ℕ :=
  (L.map fun e => 2 ^ (50 - e)).sum

private lemma binVal_eq_toNat50 (L : List ℕ) (hle : ∀ e ∈ L, e ≤ 50) :
    binVal L = (toNat50 L : ℚ) / (2 : ℚ) ^ 50 := by
  induction L with
  | nil => simp [binVal, toNat50]
  | cons a t ih =>
    have ha : a ≤ 50 := hle a (by simp)
    have ht := ih (fun e he => hle e (by simp [he]))
    simp only [binVal, toNat50, List.map_cons, List.sum_cons] at ht ⊢
    rw [ht]
    push_cast
    rw [add_div]
    congr 1
    have hpow : (2 : ℚ) ^ 50 = (2 : ℚ) ^ a * (2 : ℚ) ^ (50 - a) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]
    field_simp

private def bitCount (n : ℕ) : ℕ :=
  if n = 0 then 0 else n % 2 + bitCount (n / 2)

private lemma bitCount_zero : bitCount 0 = 0 := by
  rw [bitCount]; simp

private lemma bitCount_pos_eq (n : ℕ) (hn : n ≠ 0) :
    bitCount n = n % 2 + bitCount (n / 2) := by
  rw [bitCount]; simp [hn]

private lemma bitCount_one : bitCount 1 = 1 := by
  rw [bitCount_pos_eq 1 (by omega)]
  simp [bitCount_zero]

private lemma bitCount_two_pow (k : ℕ) : bitCount (2 ^ k) = 1 := by
  induction k with
  | zero => simpa using bitCount_one
  | succ k ih =>
    have hne : 2 ^ (k + 1) ≠ 0 := by positivity
    rw [bitCount_pos_eq _ hne]
    have hmod : 2 ^ (k + 1) % 2 = 0 := by rw [pow_succ]; omega
    have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by
      rw [pow_succ]; exact Nat.mul_div_cancel _ (by omega)
    rw [hmod, hdiv, zero_add, ih]

private lemma bitCount_pow_sub_one (k : ℕ) : bitCount (2 ^ k - 1) = k := by
  induction k with
  | zero => simpa using bitCount_zero
  | succ k ih =>
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    have hne : 2 ^ (k + 1) - 1 ≠ 0 := by rw [pow_succ]; omega
    rw [bitCount_pos_eq _ hne]
    have hmod : (2 ^ (k + 1) - 1) % 2 = 1 := by rw [pow_succ]; omega
    have hdiv : (2 ^ (k + 1) - 1) / 2 = 2 ^ k - 1 := by rw [pow_succ]; omega
    rw [hmod, hdiv, ih]
    omega

private lemma bitCount_49_1 : bitCount (2 ^ 49 - 1) = 49 := bitCount_pow_sub_one 49

private lemma bitCount_49_2 : bitCount (2 ^ 49 - 2) = 48 := by
  have hne : 2 ^ 49 - 2 ≠ 0 := by norm_num
  rw [bitCount_pos_eq _ hne]
  have hmod : (2 ^ 49 - 2) % 2 = 0 := by norm_num
  have hdiv : (2 ^ 49 - 2) / 2 = 2 ^ 48 - 1 := by norm_num
  rw [hmod, hdiv, zero_add, bitCount_pow_sub_one 48]

private lemma bitCount_add_le (a b : ℕ) : bitCount (a + b) ≤ bitCount a + bitCount b := by
  induction h : a + b using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    subst h
    by_cases ha : a = 0
    · subst ha; simp [bitCount_zero]
    by_cases hb : b = 0
    · subst hb; simp [bitCount_zero]
    have hab : a + b ≠ 0 := by omega
    rw [bitCount_pos_eq (a + b) hab, bitCount_pos_eq a ha, bitCount_pos_eq b hb]
    have hlt1 : a / 2 + b / 2 < a + b := by omega
    have hsub1 := ih (a / 2 + b / 2) hlt1 (a / 2) (b / 2) rfl
    by_cases hcarry : a % 2 + b % 2 < 2
    · have hm : (a + b) % 2 = a % 2 + b % 2 := by omega
      have hd : (a + b) / 2 = a / 2 + b / 2 := by omega
      rw [hm, hd]; omega
    · have ha1 : a % 2 = 1 := by omega
      have hb1 : b % 2 = 1 := by omega
      have hm : (a + b) % 2 = 0 := by omega
      have hd : (a + b) / 2 = (a / 2 + b / 2) + 1 := by omega
      have hlt2 : (a / 2 + b / 2) + 1 < a + b := by omega
      have hsub2 := ih ((a / 2 + b / 2) + 1) hlt2 (a / 2 + b / 2) 1 rfl
      rw [bitCount_one] at hsub2
      rw [hm, hd, ha1, hb1]
      omega

private lemma bitCount_toNat50_le (L : List ℕ) : bitCount (toNat50 L) ≤ L.length := by
  induction L with
  | nil => simp [toNat50, bitCount_zero]
  | cons a t ih =>
    have h1 := bitCount_add_le (2 ^ (50 - a)) (toNat50 t)
    rw [bitCount_two_pow] at h1
    change bitCount (2 ^ (50 - a) + toNat50 t) ≤ t.length + 1
    omega

private lemma length_le_of_pairwise_bounds (L : List ℕ) (a b : ℕ)
    (hinc : L.Pairwise (· < ·)) (hlo : ∀ e ∈ L, a ≤ e) (hhi : ∀ e ∈ L, e ≤ b) :
    L.length ≤ b + 1 - a := by
  induction L generalizing a with
  | nil => exact Nat.zero_le _
  | cons x t ih =>
    rw [List.pairwise_cons] at hinc
    have hax : a ≤ x := hlo x (by simp)
    have hxb : x ≤ b := hhi x (by simp)
    have ht := ih (x + 1) hinc.2 (fun e he => hinc.1 e he) (fun e he => hhi e (by simp [he]))
    simp only [List.length_cons]
    omega

private lemma pairwise_getElem_add_le (L : List ℕ) (hinc : L.Pairwise (· < ·))
    (i j : ℕ) (hij : i ≤ j) (hj : j < L.length) :
    L[i]'(lt_of_le_of_lt hij hj) + (j - i) ≤ L[j]'hj := by
  induction L generalizing i j with
  | nil => simp at hj
  | cons a t ih =>
    rw [List.pairwise_cons] at hinc
    cases i with
    | zero =>
      cases j with
      | zero => simp
      | succ j =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.sub_zero]
        have hj' : j < t.length := by simpa using hj
        have h0lt : 0 < t.length := by omega
        have hlt : a < t[0]'h0lt := hinc.1 (t[0]'h0lt) (List.getElem_mem h0lt)
        have hstep := ih hinc.2 0 j (Nat.zero_le j) hj'
        omega
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        simp only [List.getElem_cons_succ]
        have hstep := ih hinc.2 i j (by omega) (by simpa using hj)
        omega

private lemma filter_le50_length_bound (L : List ℕ) (hinc : L.Pairwise (· < ·))
    (k : ℕ) (hk : k < L.length) (hv : L[k]'hk ≤ 50) :
    (L.filter (fun e => decide (e ≤ 50))).length ≤ k + 1 + (50 - L[k]'hk) := by
  have hsplit : L = L.take (k + 1) ++ L.drop (k + 1) := (List.take_append_drop (k + 1) L).symm
  have hflen : (L.filter (fun e => decide (e ≤ 50))).length =
      ((L.take (k + 1)).filter (fun e => decide (e ≤ 50))).length +
      ((L.drop (k + 1)).filter (fun e => decide (e ≤ 50))).length := by
    conv_lhs => rw [hsplit]
    rw [List.filter_append, List.length_append]
  have h1 : ((L.take (k + 1)).filter (fun e => decide (e ≤ 50))).length ≤ k + 1 :=
    (List.length_filter_le _ _).trans (by simp)
  have hdrop_inc : (L.drop (k + 1)).Pairwise (· < ·) := by
    have hsub := hinc
    rw [hsplit, List.pairwise_append] at hsub
    exact hsub.2.1
  have hdrop_gt : ∀ e ∈ L.drop (k + 1), L[k]'hk + 1 ≤ e := by
    intro e he
    have hsub := hinc
    rw [hsplit, List.pairwise_append] at hsub
    have hmem : L[k]'hk ∈ L.take (k + 1) := by
      have hk1 : k < (L.take (k + 1)).length := by simp; omega
      have heq : (L.take (k + 1))[k]'hk1 = L[k]'hk := List.getElem_take
      rw [← heq]
      exact List.getElem_mem hk1
    exact hsub.2.2 _ hmem e he
  have h2 : ((L.drop (k + 1)).filter (fun e => decide (e ≤ 50))).length ≤ 50 - L[k]'hk := by
    have hf_inc : ((L.drop (k + 1)).filter (fun e => decide (e ≤ 50))).Pairwise (· < ·) :=
      hdrop_inc.filter _
    have hf_lo : ∀ e ∈ (L.drop (k + 1)).filter (fun e => decide (e ≤ 50)), L[k]'hk + 1 ≤ e := by
      intro e he
      rw [List.mem_filter] at he
      exact hdrop_gt e he.1
    have hf_hi : ∀ e ∈ (L.drop (k + 1)).filter (fun e => decide (e ≤ 50)), e ≤ 50 := by
      intro e he
      rw [List.mem_filter] at he
      exact of_decide_eq_true he.2
    have hbd := length_le_of_pairwise_bounds _ (L[k]'hk + 1) 50 hf_inc hf_lo hf_hi
    omega
  omega

private lemma filter_le50_lt_of_gt50 (L : List ℕ) (hinc : L.Pairwise (· < ·))
    (k : ℕ) (hk : k < L.length) (hv : 50 < L[k]'hk) :
    (L.filter (fun e => decide (e ≤ 50))).length ≤ k := by
  have hsplit : L = L.take k ++ L.drop k := (List.take_append_drop k L).symm
  have hflen : (L.filter (fun e => decide (e ≤ 50))).length =
      ((L.take k).filter (fun e => decide (e ≤ 50))).length +
      ((L.drop k).filter (fun e => decide (e ≤ 50))).length := by
    conv_lhs => rw [hsplit]
    rw [List.filter_append, List.length_append]
  have h1 : ((L.take k).filter (fun e => decide (e ≤ 50))).length ≤ k :=
    (List.length_filter_le _ _).trans (by simp)
  have h2 : (L.drop k).filter (fun e => decide (e ≤ 50)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he
    rw [List.mem_iff_getElem] at he
    rcases he with ⟨i, hi, rfl⟩
    rw [List.getElem_drop]
    have hki : k + i < L.length := by rw [List.length_drop] at hi; omega
    have hge := pairwise_getElem_add_le L hinc k (k + i) (by omega) hki
    simp only [decide_eq_true_eq]
    omega
  rw [h2] at hflen
  simp at hflen
  omega

private def capRec (p : ℕ) (pos : List ℕ) : ℕ → Option ℕ :=
  Nat.rec (some 2) (fun i previous => do
    let index ← previous
    let position ← pos[index - 1]?
    pure (position + 3 + 2 * i - p))

private lemma capRec_succ (p : ℕ) (pos : List ℕ) (t : ℕ) :
    capRec p pos (t + 1) =
      (capRec p pos t).bind (fun index =>
        (pos[index - 1]?).bind (fun position => pure (position + 3 + 2 * t - p))) := rfl

private lemma capRec_bound (p : ℕ) (rest : List ℕ) (hinc : (p :: rest).Pairwise (· < ·))
    (hp : 2 ≤ p) (t : ℕ) :
    ((p :: rest).filter (fun e => decide (e ≤ 50))).length <
        2 + t * (t + 1) + t * (51 - p - ((p :: rest).filter (fun e => decide (e ≤ 50))).length) ∨
      ∃ j, 1 ≤ j ∧ capRec p (p :: rest) t = some j ∧
        j ≤ 2 + t * (t + 1) + t * (51 - p - ((p :: rest).filter (fun e => decide (e ≤ 50))).length) := by
  set pos := p :: rest
  set m := (pos.filter (fun e => decide (e ≤ 50))).length
  set g := 51 - p - m
  have hm_le : m ≤ 51 - p := by
    have hlo : ∀ e ∈ pos.filter (fun e => decide (e ≤ 50)), p ≤ e := by
      intro e he
      rw [List.mem_filter] at he
      rcases List.mem_cons.mp he.1 with rfl | hrest
      · exact le_rfl
      · exact le_of_lt ((List.pairwise_cons.mp hinc).1 e hrest)
    have hhi : ∀ e ∈ pos.filter (fun e => decide (e ≤ 50)), e ≤ 50 := by
      intro e he
      rw [List.mem_filter] at he
      exact of_decide_eq_true he.2
    have hbd := length_le_of_pairwise_bounds _ p 50 (hinc.filter _) hlo hhi
    omega
  induction t with
  | zero =>
    right
    exact ⟨2, by omega, rfl, by omega⟩
  | succ t ih =>
    have hcalc : (t + 1) * (t + 1 + 1) = t * (t + 1) + 2 * t + 2 := by ring
    have hgcalc : (t + 1) * g = t * g + g := by ring
    rcases ih with hlt | ⟨j, hj1, hcap, hjle⟩
    · left; omega
    · by_cases hlen : j - 1 < pos.length
      · by_cases hv : pos[j - 1]'hlen ≤ 50
        · right
          have hget : pos[j - 1]? = some (pos[j - 1]'hlen) := List.getElem?_eq_getElem hlen
          have hnext : capRec p pos (t + 1) = some (pos[j - 1]'hlen + 3 + 2 * t - p) := by
            rw [capRec_succ, hcap]
            simp [hget]
          have hmbd := filter_le50_length_bound pos hinc (j - 1) hlen hv
          have hvle : pos[j - 1]'hlen ≤ p + (j - 1) + g := by omega
          have hgep : p ≤ pos[j - 1]'hlen := by
            have h0 : pos[0]'(by simp [pos]) = p := rfl
            have hmono := pairwise_getElem_add_le pos hinc 0 (j - 1) (Nat.zero_le _) hlen
            rw [h0] at hmono
            omega
          refine ⟨pos[j - 1]'hlen + 3 + 2 * t - p, by omega, hnext, by omega⟩
        · left
          have hmbd := filter_le50_lt_of_gt50 pos hinc (j - 1) hlen (by omega)
          omega
      · left
        have hmlen : m ≤ pos.length := List.length_filter_le _ _
        omega

private lemma upper_len_bound (p : ℕ) (rest : List ℕ) (hinc : (p :: rest).Pairwise (· < ·))
    (hp : 2 ≤ p) (hcap : ∀ j, capRec p (p :: rest) p = some j → (p :: rest).length ≤ j + 1) :
    ((p :: rest).filter (fun e => decide (e ≤ 50))).length <
        2 + p * (p + 1) + p * (51 - p - ((p :: rest).filter (fun e => decide (e ≤ 50))).length) ∨
      (p :: rest).length ≤
        3 + p * (p + 1) + p * (51 - p - ((p :: rest).filter (fun e => decide (e ≤ 50))).length) := by
  rcases capRec_bound p rest hinc hp p with hlt | ⟨j, _, hcj, hjle⟩
  · exact Or.inl hlt
  · right
    have := hcap j hcj
    omega

private lemma p_ge_two_of_lt_half (p : ℕ) (rest : List ℕ) (hpos : ∀ e ∈ p :: rest, 0 < e)
    (hlt : binVal (p :: rest) < 1 / 2) : 2 ≤ p := by
  have hp0 : 0 < p := hpos p (by simp)
  by_contra hlt2
  have hp1 : p = 1 := by omega
  subst hp1
  have hnn := binVal_nonneg rest
  have hcons : binVal (1 :: rest) = 1 / 2 + binVal rest := by
    simp [binVal]
  linarith

private lemma head_eq_of_gt_geom (p : ℕ) (rest : List ℕ) (hinc : (p :: rest).Pairwise (· < ·))
    (hp : 2 ≤ p) (hgt : 1 / 2 - 1 / (2 : ℚ) ^ 6 - 1 / (2 : ℚ) ^ 50 < binVal (p :: rest)) :
    (p :: rest)[0]? = some 2 ∧ (p :: rest)[1]? = some 3 ∧
      (p :: rest)[2]? = some 4 ∧ (p :: rest)[3]? = some 5 := by
  have hp2 : p = 2 := by
    by_contra hne
    have h3 : 3 ≤ p := by omega
    have hbd := binVal_lt (p :: rest) 3 hinc (fun e he => by
      rcases List.mem_cons.mp he with rfl | h
      · exact h3
      · have := (List.pairwise_cons.mp hinc).1 e h; omega)
    norm_num at hbd hgt; linarith
  subst hp2
  cases rest with
  | nil => simp [binVal] at hgt; norm_num at hgt
  | cons b rest1 =>
    rw [List.pairwise_cons] at hinc
    have hb3 : b = 3 := by
      have hge3 : 3 ≤ b := hinc.1 b (by simp)
      by_contra hne
      have h4 : 4 ≤ b := by omega
      have hbd := binVal_lt (b :: rest1) 4 hinc.2 (fun e he => by
        rcases List.mem_cons.mp he with rfl | h
        · exact h4
        · have := (List.pairwise_cons.mp hinc.2).1 e h; omega)
      have hcons : binVal (2 :: b :: rest1) = 1 / 4 + binVal (b :: rest1) := by
        simp [binVal]; ring
      rw [hcons] at hgt
      norm_num at hbd hgt; linarith
    subst hb3
    cases rest1 with
    | nil => simp [binVal] at hgt; norm_num at hgt
    | cons c rest2 =>
      rw [List.pairwise_cons] at hinc
      have hc4 : c = 4 := by
        have hge4 : 4 ≤ c := hinc.2.1 c (by simp)
        by_contra hne
        have h5 : 5 ≤ c := by omega
        have hbd := binVal_lt (c :: rest2) 5 hinc.2.2 (fun e he => by
          rcases List.mem_cons.mp he with rfl | h
          · exact h5
          · have := (List.pairwise_cons.mp hinc.2.2).1 e h; omega)
        have hcons : binVal (2 :: 3 :: c :: rest2) = 1 / 4 + 1 / 8 + binVal (c :: rest2) := by
          simp [binVal]; ring
        rw [hcons] at hgt
        norm_num at hbd hgt; linarith
      subst hc4
      cases rest2 with
      | nil => simp [binVal] at hgt; norm_num at hgt
      | cons d rest3 =>
        rw [List.pairwise_cons] at hinc
        have hd5 : d = 5 := by
          have hge5 : 5 ≤ d := hinc.2.2.1 d (by simp)
          by_contra hne
          have h6 : 6 ≤ d := by omega
          have hbd := binVal_lt (d :: rest3) 6 hinc.2.2.2 (fun e he => by
            rcases List.mem_cons.mp he with rfl | h
            · exact h6
            · have := (List.pairwise_cons.mp hinc.2.2.2).1 e h; omega)
          have hcons : binVal (2 :: 3 :: 4 :: d :: rest3) =
              1 / 4 + 1 / 8 + 1 / 16 + binVal (d :: rest3) := by
            simp [binVal]; ring
          rw [hcons] at hgt
          norm_num at hbd hgt; linarith
        subst hd5
        simp

private lemma capRec_two_eq_eight (ru : List ℕ)
    (h1 : (2 :: ru)[1]? = some 3) (h3 : (2 :: ru)[3]? = some 5) :
    capRec 2 (2 :: ru) 2 = some 8 := by
  have hstep1 : capRec 2 (2 :: ru) 1 = some 4 := by
    rw [capRec_succ]
    change (some 2).bind (fun index => ((2 :: ru)[index - 1]?).bind
      (fun position => pure (position + 3 + 2 * 0 - 2))) = some 4
    simp [h1]
  rw [capRec_succ, hstep1]
  simp [h3]

private theorem proof_main : OMA.R_oeis_a401905_R1_H2_R1.H2 := by
  intro A u hA hu hlo hhi
  have hA_nonneg : 0 ≤ A := by
    rcases hA with rfl | ⟨hpos, _⟩
    · exact le_rfl
    · exact le_of_lt hpos
  have hu_nonneg : 0 ≤ u := by
    rcases hu with rfl | ⟨hpos, _⟩
    · exact le_rfl
    · exact le_of_lt hpos
  -- Case 1: u = 0
  rcases hu with rfl | ⟨hu_pos, hu_le, pu, ru, ⟨hu_inc, hu_pos_e⟩, hu_val, hu_cap⟩
  · rcases hA with rfl | ⟨_, _, pa, ra, ⟨ha_inc, ha_pos_e⟩, ha_val, ha_len⟩
    · norm_num at hlo
    · change binVal (pa :: ra) = A at ha_val
      have hpa2 : 2 ≤ pa := p_ge_two_of_lt_half pa ra ha_pos_e (by rw [ha_val]; linarith)
      have hpa_eq2 : pa = 2 := by
        by_contra hne
        have h3 : 3 ≤ pa := by omega
        have hbd := binVal_lt (pa :: ra) 3 ha_inc (fun e he => by
          rcases List.mem_cons.mp he with rfl | h
          · exact h3
          · have := (List.pairwise_cons.mp ha_inc).1 e h; omega)
        rw [ha_val] at hbd; norm_num at hbd hlo; linarith
      subst hpa_eq2
      have hbd := binVal_le_geom (2 :: ra) 2 ha_inc (fun e he => by
        rcases List.mem_cons.mp he with rfl | h
        · exact le_rfl
        · have := (List.pairwise_cons.mp ha_inc).1 e h; omega)
      have hpow : (2 : ℚ) / (2 : ℚ) ^ (2 + 4) ≤ 2 / (2 : ℚ) ^ (2 + (2 :: ra).length) := by
        gcongr
      rw [ha_val] at hbd
      norm_num at hbd hpow hlo
      linarith
  change binVal (pu :: ru) = u at hu_val
  change ∀ j, capRec pu (pu :: ru) pu = some j → (pu :: ru).length ≤ j + 1 at hu_cap
  -- Case 2: A = 0
  rcases hA with rfl | ⟨hA_pos, hA_lt, pa, ra, ⟨ha_inc, ha_pos_e⟩, ha_val, ha_len⟩
  · have hpu2 : 2 ≤ pu := p_ge_two_of_lt_half pu ru hu_pos_e (by rw [hu_val]; linarith)
    have hhead := head_eq_of_gt_geom pu ru hu_inc hpu2 (by rw [hu_val]; norm_num at hlo ⊢; linarith)
    have hpu_eq2 : pu = 2 := by simpa using hhead.1
    subst hpu_eq2
    have hcap8 : capRec 2 (2 :: ru) 2 = some 8 := capRec_two_eq_eight ru hhead.2.1 hhead.2.2.2
    have hlen9 : (2 :: ru).length ≤ 9 := hu_cap 8 hcap8
    have hbd := binVal_le_geom (2 :: ru) 2 hu_inc (fun e he => by
      rcases List.mem_cons.mp he with rfl | h
      · exact le_rfl
      · have := (List.pairwise_cons.mp hu_inc).1 e h; omega)
    have hpow : (2 : ℚ) / (2 : ℚ) ^ (2 + 9) ≤ 2 / (2 : ℚ) ^ (2 + (2 :: ru).length) := by
      gcongr
    rw [hu_val] at hbd
    norm_num at hbd hpow hlo
    linarith
  -- Case 3: Both A > 0 and u > 0
  change binVal (pa :: ra) = A at ha_val
  have hpa2 : 2 ≤ pa := p_ge_two_of_lt_half pa ra ha_pos_e (by rw [ha_val]; linarith)
  have hpu2 : 2 ≤ pu := p_ge_two_of_lt_half pu ru hu_pos_e (by rw [hu_val]; linarith)
  set LA := pa :: ra
  set Lu := pu :: ru
  set Ahi := LA.filter (fun e => decide (e ≤ 50))
  set Alo := LA.filter (fun e => decide (50 < e))
  set uhi := Lu.filter (fun e => decide (e ≤ 50))
  set ulo := Lu.filter (fun e => decide (50 < e))
  have hA_split : A = (toNat50 Ahi : ℚ) / (2 : ℚ) ^ 50 + binVal Alo := by
    rw [← ha_val, binVal_split LA, binVal_eq_toNat50 Ahi (fun e he => of_decide_eq_true (List.mem_filter.mp he).2)]
  have hu_split : u = (toNat50 uhi : ℚ) / (2 : ℚ) ^ 50 + binVal ulo := by
    rw [← hu_val, binVal_split Lu, binVal_eq_toNat50 uhi (fun e he => of_decide_eq_true (List.mem_filter.mp he).2)]
  have hAlo_lt : binVal Alo < 1 / (2 : ℚ) ^ 50 := by
    have h := binVal_lt Alo 51 (ha_inc.filter _) (fun e he => by
      have := of_decide_eq_true (List.mem_filter.mp he).2; omega)
    have heq : (2 : ℚ) / (2 : ℚ) ^ 51 = 1 / (2 : ℚ) ^ 50 := by rw [pow_succ]; ring
    linarith
  have hulo_lt : binVal ulo < 1 / (2 : ℚ) ^ 50 := by
    have h := binVal_lt ulo 51 (hu_inc.filter _) (fun e he => by
      have := of_decide_eq_true (List.mem_filter.mp he).2; omega)
    have heq : (2 : ℚ) / (2 : ℚ) ^ 51 = 1 / (2 : ℚ) ^ 50 := by rw [pow_succ]; ring
    linarith
  have hAlo_nn : 0 ≤ binVal Alo := binVal_nonneg Alo
  have hulo_nn : 0 ≤ binVal ulo := binVal_nonneg ulo
  have hsum_le : toNat50 Ahi + toNat50 uhi ≤ 2 ^ 49 - 1 := by
    have hq : ((toNat50 Ahi + toNat50 uhi : ℕ) : ℚ) / (2 : ℚ) ^ 50 < 1 / 2 := by
      push_cast; rw [add_div]; linarith
    have hq2 : ((toNat50 Ahi + toNat50 uhi : ℕ) : ℚ) < ((2 ^ 49 : ℕ) : ℚ) := by
      have hpos : (0 : ℚ) < (2 : ℚ) ^ 50 := by positivity
      have := (div_lt_iff₀ hpos).mp hq
      push_cast; norm_num at this ⊢; linarith
    have hn : toNat50 Ahi + toNat50 uhi < 2 ^ 49 := by exact_mod_cast hq2
    omega
  have hsum_ge : 2 ^ 49 - 2 ≤ toNat50 Ahi + toNat50 uhi := by
    have hq : 1 / 2 - 3 / (2 : ℚ) ^ 50 < ((toNat50 Ahi + toNat50 uhi : ℕ) : ℚ) / (2 : ℚ) ^ 50 := by
      push_cast; rw [add_div]; linarith
    have hq2 : ((2 ^ 49 - 3 : ℕ) : ℚ) < ((toNat50 Ahi + toNat50 uhi : ℕ) : ℚ) := by
      have hpos : (0 : ℚ) < (2 : ℚ) ^ 50 := by positivity
      have := (lt_div_iff₀ hpos).mp hq
      norm_num at this ⊢; linarith
    have hn : 2 ^ 49 - 3 < toNat50 Ahi + toNat50 uhi := by exact_mod_cast hq2
    omega
  have hlenA_sp : LA.length = Ahi.length + Alo.length := length_split LA
  have hlenu_sp : Lu.length = uhi.length + ulo.length := length_split Lu
  have hbc_add : bitCount (toNat50 Ahi + toNat50 uhi) ≤ Ahi.length + uhi.length :=
    (bitCount_add_le _ _).trans (Nat.add_le_add (bitCount_toNat50_le Ahi) (bitCount_toNat50_le uhi))
  have hhi_ge48 : 48 ≤ Ahi.length + uhi.length := by
    rcases (by omega : toNat50 Ahi + toNat50 uhi = 2 ^ 49 - 1 ∨ toNat50 Ahi + toNat50 uhi = 2 ^ 49 - 2) with heq | heq
    · rw [heq, bitCount_49_1] at hbc_add; omega
    · rw [heq, bitCount_49_2] at hbc_add; omega
  have htot_ge50 : 50 ≤ LA.length + Lu.length := by
    rcases (by omega : toNat50 Ahi + toNat50 uhi = 2 ^ 49 - 1 ∨ toNat50 Ahi + toNat50 uhi = 2 ^ 49 - 2) with heq | heq
    · rw [heq, bitCount_49_1] at hbc_add
      have hpos_lo : 0 < binVal Alo + binVal ulo := by
        have h1 : ((toNat50 Ahi : ℚ) + (toNat50 uhi : ℚ)) / (2 : ℚ) ^ 50 = 1 / 2 - 1 / (2 : ℚ) ^ 50 := by
          have : ((toNat50 Ahi + toNat50 uhi : ℕ) : ℚ) = ((2 ^ 49 - 1 : ℕ) : ℚ) := by exact_mod_cast heq
          push_cast at this; norm_num at this ⊢; linarith
        rw [add_div] at h1; linarith
      have hlo_ne : Alo.length + ulo.length ≥ 1 := by
        by_contra h0
        have hA0 : Alo = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hu0 : ulo = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [hA0, hu0] at hpos_lo; simp [binVal] at hpos_lo
      omega
    · rw [heq, bitCount_49_2] at hbc_add
      have hgt_lo : 1 / (2 : ℚ) ^ 50 < binVal Alo + binVal ulo := by
        have h1 : ((toNat50 Ahi : ℚ) + (toNat50 uhi : ℚ)) / (2 : ℚ) ^ 50 = 1 / 2 - 2 / (2 : ℚ) ^ 50 := by
          have : ((toNat50 Ahi + toNat50 uhi : ℕ) : ℚ) = ((2 ^ 49 - 2 : ℕ) : ℚ) := by exact_mod_cast heq
          push_cast at this; norm_num at this ⊢; linarith
        rw [add_div] at h1; linarith
      have hA_ne : 1 ≤ Alo.length := by
        by_contra h0
        have hA0 : Alo = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [hA0] at hgt_lo; change 1 / (2 : ℚ) ^ 50 < 0 + binVal ulo at hgt_lo; linarith
      have hu_ne : 1 ≤ ulo.length := by
        by_contra h0
        have hu0 : ulo = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [hu0] at hgt_lo; change 1 / (2 : ℚ) ^ 50 < binVal Alo + 0 at hgt_lo; linarith
      omega
  have huhi_le : uhi.length ≤ 51 - pu := by
    have hlo' : ∀ e ∈ uhi, pu ≤ e := fun e he => by
      rcases List.mem_cons.mp (List.mem_filter.mp he).1 with rfl | h
      · exact le_rfl
      · exact le_of_lt ((List.pairwise_cons.mp hu_inc).1 e h)
    have hhi' : ∀ e ∈ uhi, e ≤ 50 := fun e he => of_decide_eq_true (List.mem_filter.mp he).2
    have hbd := length_le_of_pairwise_bounds uhi pu 50 (hu_inc.filter _) hlo' hhi'
    omega
  by_cases hpu_eq2 : pu = 2
  · by_cases hpa_le6 : pa ≤ 6
    · have hbd := upper_len_bound pu ru hu_inc hpu2 hu_cap
      change uhi.length < 2 + pu * (pu + 1) + pu * (51 - pu - uhi.length) ∨ Lu.length ≤ 3 + pu * (pu + 1) + pu * (51 - pu - uhi.length) at hbd
      subst hpu_eq2
      have hAhi_le : Ahi.length ≤ 8 := by omega
      have huhi_ge40 : 40 ≤ uhi.length := by omega
      rcases hbd with h | h <;> omega
    · have hpa7 : 7 ≤ pa := by omega
      have hA_small : A < 1 / (2 : ℚ) ^ 6 := by
        have h := binVal_lt LA 7 ha_inc (fun e he => by
          rcases List.mem_cons.mp he with rfl | hr
          · exact hpa7
          · have := (List.pairwise_cons.mp ha_inc).1 e hr; omega)
        rw [ha_val] at h; norm_num at h ⊢; linarith
      have hhead := head_eq_of_gt_geom pu ru hu_inc hpu2 (by rw [hu_val]; linarith)
      subst hpu_eq2
      have hcap8 : capRec 2 (2 :: ru) 2 = some 8 := capRec_two_eq_eight ru hhead.2.1 hhead.2.2.2
      have hlen9 : Lu.length ≤ 9 := hu_cap 8 hcap8
      have hu_ub : u ≤ 1 / 2 - 1 / (2 : ℚ) ^ 10 := by
        have h := binVal_le_geom Lu 2 hu_inc (fun e he => by
          rcases List.mem_cons.mp he with rfl | hr
          · exact le_rfl
          · have := (List.pairwise_cons.mp hu_inc).1 e hr; omega)
        have hpow : (2 : ℚ) / (2 : ℚ) ^ (2 + 9) ≤ 2 / (2 : ℚ) ^ (2 + Lu.length) := by
          gcongr; norm_num
        rw [hu_val] at h; norm_num at h hpow ⊢; linarith
      have hpa_le11 : pa ≤ 11 := by
        by_contra h12
        have hA_tiny : A < 2 / (2 : ℚ) ^ 12 := by
          have h := binVal_lt LA 12 ha_inc (fun e he => by
            rcases List.mem_cons.mp he with rfl | hr
            · omega
            · have := (List.pairwise_cons.mp ha_inc).1 e hr; omega)
          rw [ha_val] at h; exact h
        norm_num at hA_tiny hu_ub hlo; linarith
      omega
  · have hpu3 : 3 ≤ pu := by omega
    have hu_lt_q : u < 1 / 4 := by
      have h := binVal_lt Lu 3 hu_inc (fun e he => by
        rcases List.mem_cons.mp he with rfl | hr
        · exact hpu3
        · have := (List.pairwise_cons.mp hu_inc).1 e hr; omega)
      rw [hu_val] at h; norm_num at h ⊢; linarith
    have hpa_eq2 : pa = 2 := by
      by_contra hne
      by_cases hpa3 : pa = 3
      · subst hpa3
        have hA_ub := binVal_le_geom LA 3 ha_inc (fun e he => by
          rcases List.mem_cons.mp he with rfl | hr
          · exact le_rfl
          · have := (List.pairwise_cons.mp ha_inc).1 e hr; omega)
        have hpow : (2 : ℚ) / (2 : ℚ) ^ (3 + 5) ≤ 2 / (2 : ℚ) ^ (3 + LA.length) := by
          gcongr; norm_num
        rw [ha_val] at hA_ub; norm_num at hA_ub hpow hu_lt_q hlo; linarith
      · have hpa4 : 4 ≤ pa := by omega
        have hA_lt_8 := binVal_lt LA 4 ha_inc (fun e he => by
          rcases List.mem_cons.mp he with rfl | hr
          · exact hpa4
          · have := (List.pairwise_cons.mp ha_inc).1 e hr; omega)
        rw [ha_val] at hA_lt_8; norm_num at hA_lt_8 hu_lt_q hlo; linarith
    have hLA_le4 : LA.length ≤ 4 := by omega
    by_cases hpu7 : 7 ≤ pu
    · have hu_lt64 : u < 1 / 64 := by
        have h := binVal_lt Lu 7 hu_inc (fun e he => by
          rcases List.mem_cons.mp he with rfl | hr
          · exact hpu7
          · have := (List.pairwise_cons.mp hu_inc).1 e hr; omega)
        rw [hu_val] at h; norm_num at h ⊢; linarith
      have hA_ub : A ≤ 15 / 32 := by
        have h := binVal_le_geom LA 2 ha_inc (fun e he => by
          rcases List.mem_cons.mp he with rfl | hr
          · omega
          · have := (List.pairwise_cons.mp ha_inc).1 e hr; omega)
        have hpow : (2 : ℚ) / (2 : ℚ) ^ (2 + 4) ≤ 2 / (2 : ℚ) ^ (2 + LA.length) := by
          gcongr; norm_num
        rw [ha_val] at h; norm_num at h hpow ⊢; linarith
      norm_num at hA_ub hu_lt64 hlo; linarith
    · have hbd := upper_len_bound pu ru hu_inc hpu2 hu_cap
      change uhi.length < 2 + pu * (pu + 1) + pu * (51 - pu - uhi.length) ∨ Lu.length ≤ 3 + pu * (pu + 1) + pu * (51 - pu - uhi.length) at hbd
      have hAhi_le4 : Ahi.length ≤ 4 := by omega
      have huhi_ge44 : 44 ≤ uhi.length := by omega
      rcases (by omega : pu = 3 ∨ pu = 4 ∨ pu = 5 ∨ pu = 6) with rfl | rfl | rfl | rfl
      · rcases hbd with h | h <;> omega
      · rcases hbd with h | h <;> omega
      · rcases hbd with h | h <;> omega
      · rcases (by omega : toNat50 Ahi + toNat50 uhi = 2 ^ 49 - 1 ∨ toNat50 Ahi + toNat50 uhi = 2 ^ 49 - 2) with heq | heq
        · rw [heq, bitCount_49_1] at hbc_add
          have huhi45 : uhi.length = 45 := by omega
          rcases hbd with h | h <;> omega
        · rw [heq, bitCount_49_2] at hbc_add
          have hgt_lo : 1 / (2 : ℚ) ^ 50 < binVal Alo + binVal ulo := by
            have h1 : ((toNat50 Ahi : ℚ) + (toNat50 uhi : ℚ)) / (2 : ℚ) ^ 50 = 1 / 2 - 2 / (2 : ℚ) ^ 50 := by
              have : ((toNat50 Ahi + toNat50 uhi : ℕ) : ℚ) = ((2 ^ 49 - 2 : ℕ) : ℚ) := by exact_mod_cast heq
              push_cast at this; norm_num at this ⊢; linarith
            rw [add_div] at h1; linarith
          have hA_ne : 1 ≤ Alo.length := by
            by_contra h0
            have hA0 : Alo = [] := List.eq_nil_of_length_eq_zero (by omega)
            rw [hA0] at hgt_lo; change 1 / (2 : ℚ) ^ 50 < 0 + binVal ulo at hgt_lo; linarith
          have hu_ne : 1 ≤ ulo.length := by
            by_contra h0
            have hu0 : ulo = [] := List.eq_nil_of_length_eq_zero (by omega)
            rw [hu0] at hgt_lo; change 1 / (2 : ℚ) ^ 50 < binVal Alo + 0 at hgt_lo; linarith
          have huhi45 : uhi.length = 45 := by omega
          rcases hbd with h | h <;> omega

end OMA.P_oeis_a401905_R1_H2_R1_H2

theorem OMA.solution : OMA.R_oeis_a401905_R1_H2_R1.H2 :=
  OMA.P_oeis_a401905_R1_H2_R1_H2.proof_main
