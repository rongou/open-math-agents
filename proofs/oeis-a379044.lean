import OMAStatements.S_oeis_a379044

namespace OMA.P_oeis_a379044
open OMA.S_oeis_a379044

theorem lnp_spec (k : ℕ) (hk : 0 < k) :
    (lnp k).Prime ∧ ¬ lnp k ∣ k ∧ ∀ r, r.Prime → r < lnp k → r ∣ k := by
  obtain ⟨p, hp, hkp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul k (by omega)
  unfold lnp
  cases h : (List.range (2 * k + 3)).find? (fun p => decide (p.Prime ∧ ¬ p ∣ k)) with
  | none =>
    rw [List.find?_range_eq_none] at h
    have := h p (by omega)
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_and, not_not] at this
    exact absurd (this hp) (Nat.not_dvd_of_pos_of_lt hk hkp)
  | some i =>
    rw [List.find?_range_eq_some] at h
    obtain ⟨h1, -, h3⟩ := h
    simp only [Option.getD_some]
    simp only [decide_eq_true_eq] at h1
    refine ⟨h1.1, h1.2, fun r hr hri => ?_⟩
    have := h3 r hri
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_and, not_not] at this
    exact this hr

theorem lnp_eq (k p : ℕ) (hk : 0 < k) (hp : p.Prime) (hpk : ¬ p ∣ k)
    (hlow : ∀ r, r.Prime → r < p → r ∣ k) : lnp k = p := by
  obtain ⟨h1, h2, h3⟩ := lnp_spec k hk
  rcases lt_trichotomy (lnp k) p with h | h | h
  · exact absurd (hlow _ h1 h) h2
  · exact h
  · exact absurd (h3 p hp h) hpk

theorem gpf_spec (e : ℕ) (hq : (gpf e).Prime) :
    e ≠ 0 ∧ gpf e ∈ e.primeFactors ∧ ∀ r ∈ e.primeFactors, r ≤ gpf e := by
  have hne : e.primeFactors.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    simp [gpf, h] at hq
    exact Nat.not_prime_zero hq
  obtain ⟨i, hi, hsup⟩ := Finset.exists_mem_eq_sup _ hne id
  refine ⟨?_, ?_, fun r hr => ?_⟩
  · rintro rfl; simp at hi
  · unfold gpf; rw [hsup]; exact hi
  · exact Finset.le_sup (f := id) hr

theorem next_spec (l : List ℕ) :
    next l = 0 ∨ (0 < next l ∧ next l ∉ l ∧ lnp (next l) = gpf (l.getLast?.getD 1) ∧
      ∀ j, j < next l → ¬ (0 < j ∧ j ∉ l ∧ lnp j = gpf (l.getLast?.getD 1))) := by
  unfold next
  simp only
  cases h : (List.range (primorial (gpf (l.getLast?.getD 1)) * (l.length + 1) + 1)).find?
      (fun k => decide (0 < k ∧ k ∉ l ∧ lnp k = gpf (l.getLast?.getD 1))) with
  | none => left; rfl
  | some i =>
    right
    rw [List.find?_range_eq_some] at h
    obtain ⟨h1, -, h3⟩ := h
    simp only [Option.getD_some]
    simp only [decide_eq_true_eq] at h1
    refine ⟨h1.1, h1.2.1, h1.2.2, fun j hj => ?_⟩
    have := h3 j hj
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
    exact this

/-- cap for class `n` -/
def capB (n : ℕ) : ℕ := 2 ^ (2 ^ (3 * n))

theorem capB_mono {m n : ℕ} (h : m ≤ n) : capB m ≤ capB n := by
  unfold capB
  apply Nat.pow_le_pow_right (by norm_num)
  apply Nat.pow_le_pow_right (by norm_num)
  omega

theorem smooth_card (K q : ℕ) :
    ((Finset.Icc 1 (2 ^ K)).filter (fun e => ∀ p ∈ e.primeFactors, p ≤ q)).card
      ≤ (K + 1) ^ (q + 1) := by
  classical
  set S := (Finset.Icc 1 (2 ^ K)).filter (fun e => ∀ p ∈ e.primeFactors, p ≤ q) with hS
  have hbound : ∀ e ∈ S, ∀ i, e.factorization i < K + 1 := by
    intro e he i
    rw [hS, Finset.mem_filter, Finset.mem_Icc] at he
    obtain ⟨⟨he1, he2⟩, -⟩ := he
    by_cases hi : i.Prime
    · have hdvd := Nat.ordProj_dvd e i
      have hle : i ^ e.factorization i ≤ e := Nat.le_of_dvd (by omega) hdvd
      have h2 : 2 ^ e.factorization i ≤ i ^ e.factorization i :=
        Nat.pow_le_pow_left hi.two_le _
      have : 2 ^ e.factorization i ≤ 2 ^ K := le_trans h2 (le_trans hle he2)
      have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp this
      omega
    · rw [Nat.factorization_eq_zero_of_not_prime e hi]; omega
  let f : ℕ → (Fin (q + 1) → Fin (K + 1)) := fun e i =>
    if h : e ∈ S then ⟨e.factorization i, hbound e h i⟩ else 0
  have hinj : Set.InjOn f S := by
    intro a ha b hb hab
    have ha' := ha
    have hb' := hb
    rw [Finset.mem_coe, hS, Finset.mem_filter, Finset.mem_Icc] at ha' hb'
    apply Nat.factorization_inj (show a ≠ 0 by omega) (show b ≠ 0 by omega)
    ext p
    by_cases hp : p ≤ q
    · have := congrFun hab ⟨p, by omega⟩
      simp only [f, dif_pos (Finset.mem_coe.mp ha), dif_pos (Finset.mem_coe.mp hb),
        Fin.mk.injEq] at this
      exact this
    · have h1 : a.factorization p = 0 := by
        by_contra hne
        have : p ∈ a.primeFactors := by
          rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne
        exact hp (ha'.2 p this)
      have h2 : b.factorization p = 0 := by
        by_contra hne
        have : p ∈ b.primeFactors := by
          rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne
        exact hp (hb'.2 p this)
      rw [h1, h2]
  have := Finset.card_le_card_of_injOn f (t := Finset.univ) (fun _ _ => Finset.mem_univ _) hinj
  simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using this

theorem key_pow (q : ℕ) (hq : 2 ≤ q) : 7 * q * q + 7 * q + 3 ≤ 2 ^ (3 * q) := by
  induction q with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> omega
    · have := ih h
      rw [show 3 * (n + 1) = 3 * n + 3 by ring, pow_add]
      nlinarith

theorem numeric (q : ℕ) (hq : 2 ≤ q) :
    (3 + capB (q - 1) + (2 ^ (6 * q) + 1) ^ (q + 1)) * q.factorial ≤ capB q := by
  unfold capB
  set T := 2 ^ (3 * q) with hT
  have hk := key_pow q hq
  rw [← hT] at hk
  have hT8 : 2 ^ (3 * (q - 1)) * 8 = T := by
    rw [hT, show 3 * q = 3 * (q - 1) + 3 by omega, pow_add]; norm_num
  set Q := q * q with hQ
  have hk' : 7 * Q + 7 * q + 3 ≤ T := by
    have : 7 * q * q = 7 * Q := by rw [hQ]; ring
    omega
  set E := T - Q - 2 with hE
  have hfac : q.factorial ≤ 2 ^ Q := by
    calc q.factorial ≤ q ^ q := Nat.factorial_le_pow q
      _ ≤ (2 ^ q) ^ q := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
      _ = 2 ^ Q := by rw [← pow_mul]
  have h1 : 3 ≤ 2 ^ E := by
    have : 2 ≤ E := by omega
    calc 3 ≤ 2 ^ 2 := by norm_num
      _ ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) this
  have h2 : 2 ^ (2 ^ (3 * (q - 1))) ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : (2 ^ (6 * q) + 1) ^ (q + 1) ≤ 2 ^ E := by
    calc (2 ^ (6 * q) + 1) ^ (q + 1) ≤ (2 ^ (6 * q + 1)) ^ (q + 1) := by
          apply Nat.pow_le_pow_left
          rw [pow_succ]
          have : 1 ≤ 2 ^ (6 * q) := Nat.one_le_two_pow
          omega
      _ = 2 ^ ((6 * q + 1) * (q + 1)) := by rw [← pow_mul]
      _ ≤ 2 ^ E := by
          apply Nat.pow_le_pow_right (by norm_num)
          have : (6 * q + 1) * (q + 1) = 6 * Q + 7 * q + 1 := by rw [hQ]; ring
          rw [this]
          have : 7 * q * q = 7 * Q := by rw [hQ]; ring
          omega
  calc (3 + 2 ^ (2 ^ (3 * (q - 1))) + (2 ^ (6 * q) + 1) ^ (q + 1)) * q.factorial
      ≤ (2 ^ E * 4) * 2 ^ Q := by
        apply Nat.mul_le_mul _ hfac
        omega
    _ = 2 ^ (E + 2 + Q) := by rw [pow_add, pow_add]; ring
    _ = 2 ^ T := by
        congr 1
        have : 7 * q * q = 7 * Q := by rw [hQ]; ring
        omega

/-- the invariant -/
def Inv (l : List ℕ) : Prop :=
  (∀ e ∈ l, 0 < e → e ≤ capB (lnp e)) ∧
  (l.filter (fun e => decide (0 < e))).Nodup ∧
  (∀ q, l.countP (fun e => decide (0 < e ∧ lnp e = q)) ≤
      2 + l.dropLast.countP (fun e => decide (gpf e = q)))

theorem card_filter_le_countP (l : List ℕ) (p : ℕ → Bool) :
    (l.toFinset.filter (fun e => p e = true)).card ≤ l.countP p := by
  rw [List.countP_eq_length_filter, ← List.toFinset_filter]
  exact List.toFinset_card_le _

theorem countP_eq_card (l : List ℕ) (hnd : (l.filter (fun e => decide (0 < e))).Nodup)
    (p : ℕ → Bool) (hp : ∀ e, p e = true → 0 < e) :
    l.countP p = (l.toFinset.filter (fun e => p e = true)).card := by
  have hsub : l.filter p = (l.filter (fun e => decide (0 < e))).filter p := by
    rw [List.filter_filter]
    congr 1
    funext e
    by_cases h : p e = true
    · simp [h, hp e h]
    · simp [h]
  have hnd2 : (l.filter p).Nodup := by rw [hsub]; exact hnd.filter _
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup hnd2, List.toFinset_filter]

theorem gpf_count (l : List ℕ) (hI : Inv l) (q : ℕ) (hq : q.Prime) :
    l.countP (fun e => decide (gpf e = q)) ≤ capB (q - 1) + (2 ^ (6 * q) + 1) ^ (q + 1) := by
  classical
  have hpos : ∀ e, decide (gpf e = q) = true → 0 < e := by
    intro e he
    rw [decide_eq_true_eq] at he
    have := (gpf_spec e (he ▸ hq)).1
    omega
  rw [countP_eq_card l hI.2.1 _ hpos]
  calc _ ≤ (Finset.Icc 1 (capB (q - 1)) ∪ (Finset.Icc 1 (2 ^ (2 ^ (6 * q)))).filter
        (fun e => ∀ p ∈ e.primeFactors, p ≤ q)).card := by
        apply Finset.card_le_card
        intro e he
        simp only [Finset.mem_filter, List.mem_toFinset, decide_eq_true_eq] at he
        obtain ⟨hel, hge⟩ := he
        have hsp := gpf_spec e (hge ▸ hq)
        rw [hge] at hsp
        obtain ⟨he0, hqmem, hmax⟩ := hsp
        have hqd : q ∣ e := Nat.dvd_of_mem_primeFactors hqmem
        have hepos : 0 < e := Nat.pos_of_ne_zero he0
        have hcap := hI.1 e hel hepos
        obtain ⟨hy, hyd, hylow⟩ := lnp_spec e hepos
        rcases lt_trichotomy (lnp e) q with h | h | h
        · apply Finset.mem_union_left
          rw [Finset.mem_Icc]
          exact ⟨hepos, le_trans hcap (capB_mono (by omega))⟩
        · exact absurd (h ▸ hqd) hyd
        · apply Finset.mem_union_right
          rw [Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨hepos, ?_⟩, hmax⟩
          have hy2 : lnp e ≤ 2 * q := by
            by_contra hc
            obtain ⟨r, hr, hqr, hr2⟩ := Nat.exists_prime_lt_and_le_two_mul q hq.ne_zero
            have hrd := hylow r hr (by omega)
            have := hmax r (Nat.mem_primeFactors.mpr ⟨hr, hrd, he0⟩)
            omega
          calc e ≤ capB (lnp e) := hcap
            _ ≤ capB (2 * q) := capB_mono hy2
            _ = 2 ^ (2 ^ (6 * q)) := by
                unfold capB
                rw [show 3 * (2 * q) = 6 * q by ring]
    _ ≤ _ := by
        apply le_trans (Finset.card_union_le _ _)
        apply Nat.add_le_add
        · simp
        · exact smooth_card _ _

theorem inv_step (l : List ℕ) (hne : l ≠ []) (hI : Inv l) : Inv (l ++ [next l]) := by
  obtain ⟨hI1, hI2, hI3⟩ := hI
  have hsplit : ∀ q, l.countP (fun e => decide (gpf e = q)) =
      l.dropLast.countP (fun e => decide (gpf e = q)) +
        (if gpf (l.getLast?.getD 1) = q then 1 else 0) := by
    intro q
    conv_lhs => rw [← List.dropLast_append_getLast hne]
    rw [List.countP_append, List.getLast?_eq_some_getLast hne]
    simp [List.countP_singleton]
  rcases next_spec l with h0 | ⟨hpos, hnot, hlnp, hmin⟩
  · rw [h0]
    refine ⟨?_, ?_, ?_⟩
    · intro e he hepos
      rw [List.mem_append, List.mem_singleton] at he
      rcases he with he | he
      · exact hI1 e he hepos
      · omega
    · rw [List.filter_append]
      simpa using hI2
    · intro q
      rw [List.countP_append, List.dropLast_concat]
      have h1 := hI3 q
      have h2 := hsplit q
      simp only [List.countP_singleton, lt_self_iff_false, false_and, decide_false,
        Bool.false_eq_true, ↓reduceIte, add_zero]
      split_ifs at h2 <;> omega
  · set k := next l with hk
    set q := gpf (l.getLast?.getD 1) with hqdef
    have hI3' : ∀ q', (l ++ [k]).countP (fun e => decide (0 < e ∧ lnp e = q')) ≤
        2 + (l ++ [k]).dropLast.countP (fun e => decide (gpf e = q')) := by
      intro q'
      rw [List.countP_append, List.dropLast_concat, hsplit q']
      have := hI3 q'
      by_cases hq' : q = q'
      · simp only [List.countP_singleton, hq', if_true]
        split_ifs <;> omega
      · have : ¬ (0 < k ∧ lnp k = q') := fun h => hq' (hlnp ▸ h.2)
        have hnk : ¬ (decide (0 < k ∧ lnp k = q') = true) := by
          rw [decide_eq_true_eq]; exact this
        rw [List.countP_singleton, if_neg hnk, if_neg hq']
        omega
    refine ⟨?_, ?_, hI3'⟩
    · intro e he hepos
      rw [List.mem_append, List.mem_singleton] at he
      rcases he with he | he
      · exact hI1 e he hepos
      · subst he
        rw [hlnp]
        by_contra hgt
        push Not at hgt
        have hqp : q.Prime := hlnp ▸ (lnp_spec k hpos).1
        have hq2 := hqp.two_le
        have hq0 : 0 < q := by omega
        set J := capB q / q.factorial with hJ
        let f : ℕ → ℕ := fun j => (q * j + 1) * (q - 1).factorial
        have hfac : q * (q - 1).factorial = q.factorial := Nat.mul_factorial_pred (by omega)
        have hS : (Finset.range J).image f ⊆
            l.toFinset.filter (fun e => decide (0 < e ∧ lnp e = q) = true) := by
          intro x hx
          rw [Finset.mem_image] at hx
          obtain ⟨j, hj, rfl⟩ := hx
          rw [Finset.mem_range] at hj
          have hfpos : 0 < f j := Nat.mul_pos (by omega) (Nat.factorial_pos _)
          have hflnp : lnp (f j) = q := by
            apply lnp_eq _ _ hfpos hqp
            · intro hd
              rcases (Nat.Prime.dvd_mul hqp).mp hd with hd | hd
              · have : q ∣ 1 := (Nat.dvd_add_right (dvd_mul_right q j)).mp hd
                exact hqp.one_lt.ne' (Nat.dvd_one.mp this)
              · have := (Nat.Prime.dvd_factorial hqp).mp hd
                omega
            · intro r hr hrq
              exact dvd_mul_of_dvd_right (Nat.dvd_factorial hr.pos (by omega)) _
          have hfle : f j ≤ capB q := by
            calc f j ≤ (q * (j + 1)) * (q - 1).factorial := by
                  apply Nat.mul_le_mul_right; nlinarith
              _ = (j + 1) * q.factorial := by rw [← hfac]; ring
              _ ≤ J * q.factorial := Nat.mul_le_mul_right _ (by omega)
              _ ≤ capB q := Nat.div_mul_le_self _ _
          have hmem : f j ∈ l := by
            by_contra hc
            exact hmin (f j) (by omega) ⟨hfpos, hc, hflnp⟩
          simp only [Finset.mem_filter, List.mem_toFinset, decide_eq_true_eq]
          exact ⟨hmem, hfpos, hflnp⟩
        have hinj : Function.Injective f := by
          intro a b hab
          have h1 : q * a + 1 = q * b + 1 :=
            Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) hab
          have h2 : q * a = q * b := by omega
          exact Nat.eq_of_mul_eq_mul_left hq0 h2
        have hcardS : ((Finset.range J).image f).card = J := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
        have h1 : J ≤ l.countP (fun e => decide (0 < e ∧ lnp e = q)) := by
          rw [← hcardS]
          exact (Finset.card_le_card hS).trans (card_filter_le_countP _ _)
        have h2 := hI3 q
        have h3 : l.dropLast.countP (fun e => decide (gpf e = q)) ≤
            l.countP (fun e => decide (gpf e = q)) := by
          rw [hsplit]; omega
        have h4 := gpf_count l ⟨hI1, hI2, hI3⟩ q hqp
        have h5 := numeric q hq2
        have h6 : 3 + capB (q - 1) + (2 ^ (6 * q) + 1) ^ (q + 1) ≤ J :=
          (Nat.le_div_iff_mul_le (Nat.factorial_pos q)).mpr h5
        omega
    · rw [List.filter_append]
      apply List.Nodup.append hI2
      · exact (List.nodup_singleton k).sublist List.filter_sublist
      · intro x hx hy
        simp only [List.filter_cons, List.filter_nil] at hy
        split_ifs at hy with hh
        · rw [List.mem_singleton] at hy
          subst hy
          exact hnot (List.mem_of_mem_filter hx)
        · simp at hy

theorem terms_ne_nil (n : ℕ) : terms n ≠ [] := by
  cases n <;> simp [terms]

theorem two_le_capB (n : ℕ) : 2 ≤ capB n := by
  unfold capB
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (2 ^ (3 * n)) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow

theorem inv_terms (n : ℕ) : Inv (terms n) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro e he _
      simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at he
      have := two_le_capB (lnp e)
      omega
    · simp [terms]
    · intro q
      exact (List.countP_le_length).trans (by simp [terms])
  | succ n ih =>
    simp only [terms]
    exact inv_step _ (terms_ne_nil n) ih

end OMA.P_oeis_a379044

open OMA.S_oeis_a379044 OMA.P_oeis_a379044 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a379044.main) := by
  intro h
  obtain ⟨n, -, hn⟩ := h (2 ^ 64 + 1) (by positivity)
  have hmem : 2 ^ 64 + 1 ∈ terms n := by
    unfold a at hn
    rw [List.getD_eq_getElem?_getD] at hn
    cases hx : (terms n)[n - 1]? with
    | none => rw [hx] at hn; simp at hn
    | some x =>
      rw [hx] at hn
      simp only [Option.getD_some] at hn
      subst hn
      exact List.mem_of_getElem? hx
  have hc := (inv_terms n).1 _ hmem (by positivity)
  rw [lnp_eq (2 ^ 64 + 1) 2 (by positivity) Nat.prime_two (by norm_num)
    (fun r hr hr2 => absurd hr.two_le (by omega))] at hc
  unfold capB at hc
  norm_num at hc
