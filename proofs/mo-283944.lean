import OMAStatements.S_mo_283944

-- SPDX-License-Identifier: Apache-2.0
-- Credit: @Zamirk, assisted by OpenAI Codex (GPT-6).
-- Adapted from @Moriae1337, with the single-residue construction in #261806.
-- https://github.com/lefttosolve2/open-math-agents/blob/549593d990c668fdb8c97514b9b5221a9f43c7ea/proofs/mo-283944.lean
-- Earlier Lean proofs by @Solfanbtc and @Carson1903. Statement by @max-otc.
-- zhoraster's 2017 solution: https://math.stackexchange.com/a/2481429
-- Use the two carry tests at the same exponent. Their small residues force
-- a contradiction by strict separation, with no case split on a quotient.

-- Kummer's criterion, in the contrapositive direction.
private lemma noCarry {r A B : ℕ} (hr : r.Prime) (hle : B ≤ A)
    (hn : ¬r ∣ A.choose B) (k : ℕ) (hk : 0 < k) : B % r^k ≤ A % r^k := by
  by_contra! h
  apply hn
  apply Nat.dvd_of_factorization_pos
  rw [Nat.factorization_choose hr hle (b := k + Nat.log r A + 1) (by omega)]
  apply Finset.card_ne_zero.mpr
  refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hk, by omega⟩, ?_⟩⟩
  by_contra! hsmall
  have he := Nat.add_mod B (A - B) (r^k)
  rw [Nat.add_sub_of_le hle, Nat.mod_eq_of_lt hsmall] at he
  rw [he] at h
  exact (Nat.le_add_right _ _).not_gt h

-- The powers of x fill the residue class of 1 modulo r^s.
-- In particular, one of them is exactly 1+r^s modulo r^(s+t).
private lemma hit {r x s t : ℕ} (hr : r.Prime) (ho : Odd r) (hs : 0 < s)
    (ht : 0 < t) (hx : x ≡ 1 [MOD r]) (hv : emultiplicity r (x-1) = s)
    (hd : x ≡ 1 [MOD r^s]) :
    ∃ i : ℕ, ¬r ∣ i ∧ x^i % r^(s+t) = 1 + r^s := by
  have hD := Nat.one_lt_pow hs.ne' hr.one_lt
  have hE := Nat.one_lt_pow ht.ne' hr.one_lt
  have hnx : ¬r ∣ x := fun h =>
    Nat.not_dvd_of_pos_of_lt Nat.one_pos hr.one_lt ((hx.dvd_iff dvd_rfl).mp h)
  have hcop := hr.coprime_iff_not_dvd.mpr hnx
  -- Lifting the exponent gives the exact period r^u at each level s+u.
  have period (j : ℕ) (u : ℕ) :
      r^(s+u) ∣ x^j - 1 ↔ r^u ∣ j := by
    have e := Nat.emultiplicity_pow_sub_pow hr ho hx.symm.dvd' hnx j
    rw [one_pow, hv] at e
    rw [pow_dvd_iff_le_emultiplicity, e, Nat.cast_add,
      ENat.add_le_add_iff_left (by simp), pow_dvd_iff_le_emultiplicity]
  -- Index the admissible residues 1 + j*r^s by their quotient j.
  let f : Fin (r^t) → Fin (r^t) := fun i =>
    ⟨x^i.val % r^(s+t) / r^s, (Nat.div_lt_iff_lt_mul (by omega)).mpr (by
      rw [mul_comm, ← pow_add]
      exact Nat.mod_lt _ (pow_pos hr.pos _))⟩
  have rem (i : ℕ) : x^i % r^(s+t) % r^s = 1 := by
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow r (by omega : s ≤ s+t))]
    exact Nat.mod_eq_of_modEq (by simpa using hd.pow i) hD
  have inj : Function.Injective f := by
    intro i j he
    have e : x^i.val ≡ x^j.val [MOD r^(s+t)] :=
      Nat.ext_div_modEq (n := r^s) (congrArg Fin.val he) ((rem _).trans (rem _).symm)
    wlog hij : i ≤ j generalizing i j
    · exact (this he.symm e.symm (le_of_not_ge hij)).symm
    have hh : x^(j.val-i.val) ≡ 1 [MOD r^(s+t)] := by
      apply Nat.ModEq.cancel_left_of_coprime (hcop.pow (s+t) i.val)
      rw [mul_one, ← pow_add, Nat.add_sub_of_le hij]
      exact e.symm
    have hdiv := (period _ t).mp hh.symm.dvd'
    apply Fin.ext
    by_contra hne
    have := Nat.le_of_dvd (by change i.val ≤ j.val at hij; omega) hdiv
    omega
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective inj ⟨1, hE⟩
  have hval : x^i.val % r^(s+t) = 1 + r^s := by
    have eq : x^i.val % r^(s+t) / r^s = 1 := congrArg Fin.val hi
    simpa only [rem, eq, mul_one] using (Nat.mod_add_div (x^i.val % r^(s+t)) (r^s)).symm
  refine ⟨i.val, ?_, hval⟩
  intro h
  have bad := (period i.val 1).mpr (by simpa using h)
  have ex := Nat.mod_le (x^i.val) (r^(s+t))
  have m := (Nat.mod_modEq (x^i.val) (r^(s+t))).of_dvd
    (pow_dvd_pow r (by omega : s+1 ≤ s+t))
  rw [hval] at m
  have e := (Nat.modEq_iff_dvd' (by omega : 1 ≤ x^i.val)).mpr bad
  exact (pow_lt_pow_right₀ hr.one_lt (Nat.lt_succ_self s)).not_ge
    (Nat.le_of_dvd (by omega) (Nat.left_modEq_add_iff.mp (e.trans m.symm)))

-- Raising principal units to an exponent prime to r preserves their distance.
private lemma separate {r i k a b : ℕ} (hr : r.Prime) (ho : Odd r) (hi : ¬r ∣ i)
    (ha : a ≡ 1 [MOD r]) (hb : b ≡ 1 [MOD r]) (hlt : b < a) (hm : a < r^k)
    (h : a^i ≡ b^i [MOD r^k]) : False := by
  have hna : ¬r ∣ a := fun d =>
    Nat.not_dvd_of_pos_of_lt Nat.one_pos hr.one_lt ((ha.dvd_iff dvd_rfl).mp d)
  have hd := pow_dvd_iff_le_emultiplicity.mp h.symm.dvd'
  rw [Nat.emultiplicity_pow_sub_pow hr ho (hb.trans ha.symm).dvd' hna i,
    emultiplicity_eq_zero.mpr hi, add_zero] at hd
  exact (Nat.le_of_dvd (by omega : 0 < a-b) (pow_dvd_iff_le_emultiplicity.mpr hd)).not_gt
    (by omega)

theorem OMA.solution : type_of% @OMA.S_mo_283944.main := by
  intro p q r hr hp hq h
  by_contra! hn
  let : Fact r.Prime := ⟨hr⟩
  have ho := hr.odd_of_ne_two (by omega)
  have ht : 0 < r-1 := by omega
  let x := p^(r-1)
  let y := q^(r-1)
  have fermat (a : ℕ) (ha : 0 < a) (har : a < r) : a^(r-1) ≡ 1 [MOD r] :=
    Nat.ModEq.pow_card_sub_one_eq_one hr
      (hr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha har)).symm
  have hx : x ≡ 1 [MOD r] := fermat p (by omega) hp
  have hy : y ≡ 1 [MOD r] := fermat q (by omega) (by omega)
  have h1 : 1 < y := Nat.one_lt_pow ht.ne' h
  have h2 : y < x := Nat.pow_lt_pow_left hq ht.ne'
  let s := padicValNat r (x-1)
  have hv : emultiplicity r (x-1) = s :=
    (padicValNat_eq_emultiplicity_of_ne_one hr.ne_one (by omega)).symm
  have hs : 0 < s := one_le_padicValNat_of_dvd (by omega) hx.symm.dvd'
  obtain ⟨i,hi,hit⟩ := hit hr ho hs (show 0 < x by omega) hx hv
    ((Nat.modEq_iff_dvd' (by omega : 1 ≤ x)).mpr pow_padicValNat_dvd).symm
  have hm : x < r^(s+x) := lt_of_le_of_lt (by omega : x ≤ s+x) (Nat.lt_pow_self hr.one_lt)
  have hpos : 0 < i := Nat.pos_of_ne_zero (fun e => hi (e.symm ▸ dvd_zero r))
  have nh := hn _ (Nat.mul_pos ht hpos)
  rw [pow_mul, pow_mul] at nh
  have bound := noCarry hr (Nat.pow_le_pow_left h2.le i) nh
  have low := bound s hs
  have high := bound (s+x) (by omega)
  have D := Nat.one_lt_pow hs.ne' hr.one_lt
  have mod := Nat.mod_mod_of_dvd (x^i) (pow_dvd_pow r (by omega : s ≤ s+x))
  rw [hit, Nat.add_mod_right, Nat.mod_eq_of_lt D] at mod
  rw [← mod] at low
  rw [hit] at high
  have small := Nat.mod_mod_of_dvd (y^i) (pow_dvd_pow r (by omega : s ≤ s+x))
  have ge : 1 ≤ y^i % r^s := Nat.pos_of_ne_zero fun eq =>
    hr.not_dvd_one (((hy.pow i).trans (by rw [one_pow])).dvd_iff dvd_rfl |>.mp
      ((dvd_pow_self _ hs.ne').trans (Nat.dvd_of_mod_eq_zero eq)))
  have diff : y^i % r^(s+x) ≠ 1 + r^s :=
    fun e => separate hr ho hi hx hy h2 hm (hit.trans e.symm)
  have lt : y^i % r^(s+x) < r^s := by
    by_contra! he
    rw [Nat.mod_eq_sub_mod he, Nat.mod_eq_of_lt (by omega)] at small
    omega
  rw [Nat.mod_eq_of_lt lt] at small
  exact separate hr ho hi hy (Nat.ModEq.refl 1) h1 (h2.trans hm)
    (by rw [Nat.ModEq, one_pow, Nat.mod_eq_of_lt (by omega : 1 < r^(s+x))]; omega)
