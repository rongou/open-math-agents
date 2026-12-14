import OMAReductions.R_mo_479382_R1

-- Step mo-479382.R1.H2: hypothesis H2 of reduction mo-479382.R1
-- Credit: @aren209

private lemma h2_w_bounds (ε : ℝ) (hε : 0 < ε) (k : ℕ) (hk : 16 ≤ k) (p : ℕ)
    (hp : p ∈ OMA.S_mo_479382.bigPrimes k) :
    1 ≤ ⌊((p : ℝ) ^ (1 - min (ε / 2) (1 / 8)) - 1) / 2⌋ ∧
      ⌊((p : ℝ) ^ (1 - min (ε / 2) (1 / 8)) - 1) / 2⌋ < (p : ℤ) := by
  set δ : ℝ := min (ε / 2) (1 / 8)
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδle : δ ≤ 1 / 8 := min_le_right _ _
  have hmem := Finset.mem_filter.mp hp
  have hprime : p.Prime := hmem.2.1
  have hklt : k < p ^ 2 := hmem.2.2
  have hp4 : 4 ≤ p := by nlinarith
  have hp4R : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp4
  have h34 : (3 : ℝ) ≤ (4 : ℝ) ^ ((7 : ℝ) / 8) := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 8 ≠ 0) (by positivity) ?_
    have hpow : ((4 : ℝ) ^ ((7 : ℝ) / 8)) ^ (8 : ℕ) = (4 : ℝ) ^ (7 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hpow]
    norm_num
  have h4p : (4 : ℝ) ^ ((7 : ℝ) / 8) ≤ (p : ℝ) ^ ((7 : ℝ) / 8) :=
    Real.rpow_le_rpow (by norm_num) hp4R (by norm_num)
  have hexp : (p : ℝ) ^ ((7 : ℝ) / 8) ≤ (p : ℝ) ^ (1 - δ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have h3p : (3 : ℝ) ≤ (p : ℝ) ^ (1 - δ) := le_trans h34 (le_trans h4p hexp)
  have hlo : 1 ≤ ⌊((p : ℝ) ^ (1 - δ) - 1) / 2⌋ := by
    apply Int.le_floor.mpr
    norm_num
    linarith
  have hceil1 := OMA.R_mo_479382_R1.W_spec_ceil δ p
  have hceil2 := OMA.R_mo_479382_R1.ceil_le_self δ hδ0 p hprime.pos
  exact ⟨hlo, by linarith⟩

private lemma h2_card_shift (M : ℕ) (hM : 0 < M) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ x, P (x % M) ↔ P x) (j : ℕ) :
    ((Finset.range M).filter (fun a => P (a + j))).card = ((Finset.range M).filter P).card := by
  refine Finset.card_bij (fun a _ => (a + j) % M) ?hmem ?hinj ?hsurj
  · intro a ha
    rcases Finset.mem_filter.mp ha with ⟨_, haP⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hM), (hP (a + j)).mpr haP⟩
  · intro a1 h1 a2 h2 heq
    have ha1 : a1 < M := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
    have ha2 : a2 < M := Finset.mem_range.mp (Finset.mem_filter.mp h2).1
    have hmod : a1 ≡ a2 [MOD M] := Nat.ModEq.add_right_cancel' j heq
    rw [Nat.ModEq, Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2] at hmod
    exact hmod
  · intro b hb
    rcases Finset.mem_filter.mp hb with ⟨hbR, hbP⟩
    have hbM : b < M := Finset.mem_range.mp hbR
    let a : ℕ := (b + (M - j % M)) % M
    have haM : a < M := Nat.mod_lt _ hM
    have hjM : j % M ≤ M := le_of_lt (Nat.mod_lt _ hM)
    have hsum : (a + j) % M = b := by
      have h1 : a + j ≡ b + (M - j % M) + j [MOD M] :=
        Nat.ModEq.add_right j (Nat.mod_modEq _ M)
      have h2 : b + (M - j % M) + j = b + M * (1 + j / M) := by
        have hj := Nat.mod_add_div j M
        calc b + (M - j % M) + j
            = b + ((M - j % M) + j % M) + M * (j / M) := by omega
          _ = b + M + M * (j / M) := by rw [Nat.sub_add_cancel hjM]
          _ = b + M * (1 + j / M) := by ring
      rw [Nat.ModEq] at h1
      rw [h1, h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hbM]
    refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr haM, ?_⟩, hsum⟩
    rw [← hP (a + j), hsum]
    exact hbP

private lemma h2_crt_card_ge (S : Finset ℕ) (hprime : ∀ p ∈ S, p.Prime)
    (w : ℕ → ℕ) (hw2 : ∀ p ∈ S, w p < p) :
    ∏ p ∈ S, w p ≤
      ((Finset.range (∏ p ∈ S, p)).filter (fun x => ∀ p ∈ S, 1 ≤ x % p ∧ x % p ≤ w p)).card := by
  let T : Finset (∀ p ∈ S, ℕ) := S.pi (fun p => Finset.Icc 1 (w p))
  have hs : ∀ p ∈ S, (id p) ≠ 0 := fun p hp => (hprime p hp).ne_zero
  have pp : Set.Pairwise S (Function.onFun Nat.Coprime id) := fun p hp q hq hpq =>
    (Nat.coprime_primes (hprime p hp) (hprime q hq)).mpr hpq
  let φ : (∀ p ∈ S, ℕ) → ℕ := fun f =>
    (Nat.chineseRemainderOfFinset (fun p => if hp : p ∈ S then f p hp else 0) id S hs pp).1
  have hmaps : Set.MapsTo φ (T : Set _)
      (((Finset.range (∏ p ∈ S, p)).filter (fun x => ∀ p ∈ S, 1 ≤ x % p ∧ x % p ≤ w p) : Finset ℕ) : Set ℕ) := by
    intro f hf
    have hfmem := Finset.mem_pi.mp hf
    have hspec :=
      (Nat.chineseRemainderOfFinset (fun p => if hp : p ∈ S then f p hp else 0) id S hs pp).2
    have hlt : φ f < ∏ p ∈ S, p :=
      Nat.chineseRemainderOfFinset_lt_prod (fun p => if hp : p ∈ S then f p hp else 0) id hs pp
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, fun p hp => ?_⟩)
    have hIcc := Finset.mem_Icc.mp (hfmem p hp)
    have hmod : (φ f) % p = f p hp := by
      have hm : (φ f) % p = (if hp' : p ∈ S then f p hp' else 0) % p := hspec p hp
      rw [hm, dif_pos hp, Nat.mod_eq_of_lt (lt_of_le_of_lt hIcc.2 (hw2 p hp))]
    rw [hmod]
    exact hIcc
  have hinj : (T : Set _).InjOn φ := by
    intro f1 hf1 f2 hf2 hfeq
    have hf1mem := Finset.mem_pi.mp hf1
    have hf2mem := Finset.mem_pi.mp hf2
    have hspec1 :=
      (Nat.chineseRemainderOfFinset (fun p => if hp : p ∈ S then f1 p hp else 0) id S hs pp).2
    have hspec2 :=
      (Nat.chineseRemainderOfFinset (fun p => if hp : p ∈ S then f2 p hp else 0) id S hs pp).2
    funext p hp
    have hIcc1 := Finset.mem_Icc.mp (hf1mem p hp)
    have hIcc2 := Finset.mem_Icc.mp (hf2mem p hp)
    have hm1 : (φ f1) % p = f1 p hp := by
      have hm := hspec1 p hp
      dsimp only [id_eq] at hm
      rw [hm, dif_pos hp, Nat.mod_eq_of_lt (lt_of_le_of_lt hIcc1.2 (hw2 p hp))]
    have hm2 : (φ f2) % p = f2 p hp := by
      have hm := hspec2 p hp
      dsimp only [id_eq] at hm
      rw [hm, dif_pos hp, Nat.mod_eq_of_lt (lt_of_le_of_lt hIcc2.2 (hw2 p hp))]
    rw [← hm1, ← hm2, hfeq]
  have hcard : T.card ≤
      ((Finset.range (∏ p ∈ S, p)).filter (fun x => ∀ p ∈ S, 1 ≤ x % p ∧ x % p ≤ w p)).card :=
    Finset.card_le_card_of_injOn φ hmaps hinj
  have hTcard : T.card = ∏ p ∈ S, w p := by
    rw [Finset.card_pi]
    refine Finset.prod_congr rfl fun p _ => ?_
    simp [Nat.card_Icc]
  rwa [hTcard] at hcard

theorem OMA.solution : OMA.R_mo_479382_R1.H2 := by
  intro ε hε
  refine ⟨16, fun k hk => ?_⟩
  dsimp only
  let W : ℕ → ℤ := fun p => ⌊((p : ℝ) ^ (1 - min (ε / 2) (1 / 8)) - 1) / 2⌋
  let L : ℕ := ⌊(OMA.S_mo_479382.bigM k : ℝ) ^ ε / 2⌋.toNat
  let w : ℕ → ℕ := fun p => (W p).toNat
  have hW : ∀ p ∈ OMA.S_mo_479382.bigPrimes k, 1 ≤ W p ∧ W p < (p : ℤ) :=
    fun p hp => h2_w_bounds ε hε k hk p hp
  have hw_cast : ∀ p ∈ OMA.S_mo_479382.bigPrimes k, (w p : ℤ) = W p :=
    fun p hp => Int.toNat_of_nonneg (le_trans (by norm_num) (hW p hp).1)
  have hw_lt : ∀ p ∈ OMA.S_mo_479382.bigPrimes k, w p < p := by
    intro p hp
    have hlt : (w p : ℤ) < (p : ℤ) := by rw [hw_cast p hp]; exact (hW p hp).2
    exact_mod_cast hlt
  have hprime : ∀ p ∈ OMA.S_mo_479382.bigPrimes k, p.Prime :=
    fun p hp => (Finset.mem_filter.mp hp).2.1
  have hMpos : 0 < OMA.S_mo_479382.bigM k := by
    simpa [OMA.S_mo_479382.bigM] using Finset.prod_pos fun p hp => (hprime p hp).pos
  let Good : ℕ → Prop := fun x => ∀ p ∈ OMA.S_mo_479382.bigPrimes k, 1 ≤ x % p ∧ x % p ≤ w p
  have hGood_mod : ∀ x, Good (x % OMA.S_mo_479382.bigM k) ↔ Good x := by
    intro x
    refine forall₂_congr fun p hp => ?_
    have hdvd : p ∣ OMA.S_mo_479382.bigM k := Finset.dvd_prod_of_mem _ hp
    rw [Nat.mod_mod_of_dvd _ hdvd]
  have hN_eq : ∀ a : ℕ,
      ((Finset.range L).filter (fun j : ℕ => ∀ p ∈ OMA.S_mo_479382.bigPrimes k,
        1 ≤ ((a : ℤ) + (j : ℤ)) % (p : ℤ) ∧ ((a : ℤ) + (j : ℤ)) % (p : ℤ) ≤ W p)).card =
      ((Finset.range L).filter (fun j : ℕ => Good (a + j))).card := by
    intro a
    congr 1
    refine Finset.filter_congr fun j _ => ?_
    refine forall₂_congr fun p hp => ?_
    have hcast : ((a : ℤ) + (j : ℤ)) % (p : ℤ) = (((a + j) % p : ℕ) : ℤ) := by
      rw [← Nat.cast_add, ← Int.natCast_emod]
    rw [hcast, ← hw_cast p hp]
    exact ⟨fun ⟨h1, h2⟩ => ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩,
      fun ⟨h1, h2⟩ => ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩⟩
  have hsum_nat :
      L * ∏ p ∈ OMA.S_mo_479382.bigPrimes k, w p ≤
        ∑ a ∈ Finset.range (OMA.S_mo_479382.bigM k),
          ((Finset.range L).filter (fun j : ℕ => ∀ p ∈ OMA.S_mo_479382.bigPrimes k,
            1 ≤ ((a : ℤ) + (j : ℤ)) % (p : ℤ) ∧ ((a : ℤ) + (j : ℤ)) % (p : ℤ) ≤ W p)).card := by
    have hswap :
        ∑ a ∈ Finset.range (OMA.S_mo_479382.bigM k),
          ((Finset.range L).filter (fun j : ℕ => Good (a + j))).card =
        ∑ j ∈ Finset.range L, ((Finset.range (OMA.S_mo_479382.bigM k)).filter Good).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.card_filter, ← Finset.card_filter]
      exact h2_card_shift (OMA.S_mo_479382.bigM k) hMpos Good hGood_mod j
    have hcrt : ∏ p ∈ OMA.S_mo_479382.bigPrimes k, w p ≤
        ((Finset.range (OMA.S_mo_479382.bigM k)).filter Good).card := by
      simpa [OMA.S_mo_479382.bigM] using h2_crt_card_ge (OMA.S_mo_479382.bigPrimes k) hprime w hw_lt
    calc L * ∏ p ∈ OMA.S_mo_479382.bigPrimes k, w p
        ≤ L * ((Finset.range (OMA.S_mo_479382.bigM k)).filter Good).card :=
          Nat.mul_le_mul_left L hcrt
      _ = ∑ _j ∈ Finset.range L, ((Finset.range (OMA.S_mo_479382.bigM k)).filter Good).card := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ = ∑ a ∈ Finset.range (OMA.S_mo_479382.bigM k),
            ((Finset.range L).filter (fun j : ℕ => Good (a + j))).card := hswap.symm
      _ = ∑ a ∈ Finset.range (OMA.S_mo_479382.bigM k),
            ((Finset.range L).filter (fun j : ℕ => ∀ p ∈ OMA.S_mo_479382.bigPrimes k,
              1 ≤ ((a : ℤ) + (j : ℤ)) % (p : ℤ) ∧ ((a : ℤ) + (j : ℤ)) % (p : ℤ) ≤ W p)).card :=
          Finset.sum_congr rfl fun a _ => (hN_eq a).symm
  have hcast_lhs :
      (L : ℤ) * (∏ p ∈ OMA.S_mo_479382.bigPrimes k, W p) =
        ((L * ∏ p ∈ OMA.S_mo_479382.bigPrimes k, w p : ℕ) : ℤ) := by
    push_cast
    congr 1
    exact (Finset.prod_congr rfl fun p hp => (hw_cast p hp).symm)
  have hcast_rhs :
      (∑ a ∈ Finset.range (OMA.S_mo_479382.bigM k),
        (((Finset.range L).filter (fun j : ℕ => ∀ p ∈ OMA.S_mo_479382.bigPrimes k,
          1 ≤ ((a : ℤ) + (j : ℤ)) % (p : ℤ) ∧ ((a : ℤ) + (j : ℤ)) % (p : ℤ) ≤ W p)).card : ℤ)) =
        ((∑ a ∈ Finset.range (OMA.S_mo_479382.bigM k),
          ((Finset.range L).filter (fun j : ℕ => ∀ p ∈ OMA.S_mo_479382.bigPrimes k,
            1 ≤ ((a : ℤ) + (j : ℤ)) % (p : ℤ) ∧ ((a : ℤ) + (j : ℤ)) % (p : ℤ) ≤ W p)).card : ℕ) : ℤ) := by
    push_cast
    rfl
  rw [hcast_lhs, hcast_rhs]
  exact_mod_cast hsum_nat
