import OMAStatements.S_mo_262804

namespace OMA.P_mo_262804

open OMA.S_mo_262804

noncomputable section

private lemma part1 (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (𝔓 : Ideal S) :
    (redHom (R := R) 𝔓).ker = inertiaGroup R S 𝔓 := by
  ext σ
  simp only [MonoidHom.mem_ker, RingEquiv.ext_iff]
  constructor
  · intro h s
    have hs := h (Ideal.Quotient.mk 𝔓 s)
    change Ideal.Quotient.mk 𝔓 (σ.1 s) = Ideal.Quotient.mk 𝔓 s at hs
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem] at hs
    exact hs
  · intro h x
    refine Quotient.inductionOn x fun s => ?_
    change Ideal.Quotient.mk 𝔓 (σ.1 s) = Ideal.Quotient.mk 𝔓 s
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact h s

private lemma part2 (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (𝔓 : Ideal S)
    (roots : Finset S)
    (hpres : ∀ σ : decompGroup R S 𝔓, ∀ α ∈ roots, σ.1 α ∈ roots)
    (hfaith : ∀ σ : decompGroup R S 𝔓, (∀ α ∈ roots, σ.1 α = α) → σ = 1)
    (hinj : Set.InjOn (Ideal.Quotient.mk 𝔓) (roots : Set S)) :
    (∀ σ ∈ inertiaGroup R S 𝔓, σ = 1) ∧
    Function.Injective (redHom (R := R) 𝔓) ∧
    (∀ σ : decompGroup R S 𝔓, ∀ α : S,
      Ideal.Quotient.mk 𝔓 (σ.1 α) = redHom (R := R) 𝔓 σ (Ideal.Quotient.mk 𝔓 α)) := by
  have htriv : ∀ σ ∈ inertiaGroup R S 𝔓, σ = 1 := by
    intro σ hσ
    apply hfaith σ
    intro α hα
    apply hinj (hpres σ α hα) hα
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact hσ α
  refine ⟨htriv, ?_, fun _ _ => rfl⟩
  rw [← MonoidHom.ker_eq_bot_iff, part1]
  ext σ
  simp only [Subgroup.mem_bot]
  exact ⟨htriv σ, fun h => h ▸ (inertiaGroup R S 𝔓).one_mem⟩

private lemma zpow_smul_mod {G α : Type*} [Group G] [MulAction G α]
    (τ : G) (x : α) (d : ℕ) (hd : 0 < d) (hfix : (τ ^ d) • x = x) :
    ∀ k : ℤ, (τ ^ k) • x = (τ ^ (k % (d : ℤ)).toNat) • x := by
  have hmul : ∀ q : ℤ, (τ ^ ((d : ℤ) * q)) • x = x := by
    intro q
    rw [zpow_mul, zpow_natCast]
    induction q using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [zpow_add, zpow_one, mul_smul, hfix]
      exact ih
    | pred n ih =>
      rw [zpow_sub, zpow_one, mul_smul]
      have hinv : (τ ^ d)⁻¹ • x = x := by
        calc (τ ^ d)⁻¹ • x = (τ ^ d)⁻¹ • ((τ ^ d) • x) := by rw [hfix]
          _ = x := inv_smul_smul _ _
      rw [hinv]
      exact ih
  intro k
  have hdiv : (d : ℤ) * (k / (d : ℤ)) + k % (d : ℤ) = k := Int.mul_ediv_add_emod k (d : ℤ)
  have hrem_nn : 0 ≤ k % (d : ℤ) := Int.emod_nonneg k (by omega)
  have hcast : ((k % (d : ℤ)).toNat : ℤ) = k % (d : ℤ) := Int.toNat_of_nonneg hrem_nn
  calc (τ ^ k) • x = (τ ^ ((d : ℤ) * (k / (d : ℤ)) + k % (d : ℤ))) • x := by rw [hdiv]
    _ = (τ ^ (k % (d : ℤ)) * τ ^ ((d : ℤ) * (k / (d : ℤ)))) • x := by
        rw [add_comm, zpow_add]
    _ = (τ ^ (k % (d : ℤ))) • ((τ ^ ((d : ℤ) * (k / (d : ℤ)))) • x) := mul_smul _ _ _
    _ = (τ ^ (k % (d : ℤ))) • x := by rw [hmul]
    _ = (τ ^ (k % (d : ℤ)).toNat) • x := by rw [← zpow_natCast, hcast]

private lemma part3 (G α : Type) [Group G] [MulAction G α] (τ : G)
    (hgen : ∀ g : G, ∃ k : ℤ, τ ^ k = g) (B : Finset α)
    (hpres : ∀ g : G, ∀ x ∈ B, g • x ∈ B)
    (htrans : ∀ x ∈ B, ∀ y ∈ B, ∃ g : G, g • x = y) :
    IsSingleCycle B.card τ B := by
  by_cases hB : B.Nonempty
  · obtain ⟨x0, hx0⟩ := hB
    have hex : ∃ d : ℕ, 0 < d ∧ (τ ^ d) • x0 = x0 := by
      let f : Fin (B.card + 1) → B := fun i => ⟨(τ ^ i.val) • x0, hpres _ x0 hx0⟩
      have hnotinj : ¬ Function.Injective f := by
        intro hinj
        have hle := Fintype.card_le_of_injective f hinj
        simp only [Fintype.card_fin, Fintype.card_coe] at hle
        omega
      rw [Function.Injective] at hnotinj
      simp only [not_forall, exists_prop] at hnotinj
      obtain ⟨i, j, hfeq, hij⟩ := hnotinj
      have heq : (τ ^ i.val) • x0 = (τ ^ j.val) • x0 := congrArg Subtype.val hfeq
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
      · refine ⟨j.val - i.val, by omega, ?_⟩
        have h1 : (τ ^ i.val) • ((τ ^ (j.val - i.val)) • x0) = (τ ^ i.val) • x0 := by
          rw [← mul_smul, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt), ← heq]
        exact (MulAction.injective (τ ^ i.val)) h1
      · refine ⟨i.val - j.val, by omega, ?_⟩
        have h1 : (τ ^ j.val) • ((τ ^ (i.val - j.val)) • x0) = (τ ^ j.val) • x0 := by
          rw [← mul_smul, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt), heq]
        exact (MulAction.injective (τ ^ j.val)) h1
    classical
    let d := Nat.find hex
    have hd_spec : 0 < d ∧ (τ ^ d) • x0 = x0 := Nat.find_spec hex
    have hd_min : ∀ t : ℕ, 0 < t → t < d → (τ ^ t) • x0 ≠ x0 := by
      intro t ht0 htd hfix
      exact Nat.find_min hex htd ⟨ht0, hfix⟩
    have himg : Finset.image (fun t : Fin d => (τ ^ t.val) • x0) Finset.univ = B := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨t, rfl⟩
        exact hpres _ x0 hx0
      · intro hy
        obtain ⟨g, rfl⟩ := htrans x0 hx0 y hy
        obtain ⟨k, rfl⟩ := hgen g
        have hmod := zpow_smul_mod τ x0 d hd_spec.1 hd_spec.2 k
        have hlt : (k % (d : ℤ)).toNat < d := by
          have h1 := Int.emod_lt_of_pos k (by omega : (0 : ℤ) < d)
          omega
        exact ⟨⟨(k % (d : ℤ)).toNat, hlt⟩, hmod.symm⟩
    have hcard : B.card = d := by
      rw [← himg, Finset.card_image_of_injective]
      · simp
      · intro a b hab
        dsimp only at hab
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
        · have hfix : (τ ^ (b.val - a.val)) • x0 = x0 := by
            apply MulAction.injective (τ ^ a.val)
            dsimp only
            rw [← mul_smul, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt), ← hab]
          exact hd_min (b.val - a.val) (by omega) (by omega) hfix
        · have hfix : (τ ^ (a.val - b.val)) • x0 = x0 := by
            apply MulAction.injective (τ ^ b.val)
            dsimp only
            rw [← mul_smul, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt), hab]
          exact hd_min (a.val - b.val) (by omega) (by omega) hfix
    have hcomm : ∀ g : G, ∀ t : ℕ, (τ ^ t) * g = g * (τ ^ t) := by
      intro g t
      obtain ⟨k, rfl⟩ := hgen g
      rw [← zpow_natCast, ← zpow_add, add_comm, zpow_add]
    have hfix_iff : ∀ x ∈ B, ∀ t : ℕ, (τ ^ t) • x = x ↔ (τ ^ t) • x0 = x0 := by
      intro x hx t
      obtain ⟨g, rfl⟩ := htrans x0 hx0 x hx
      rw [← mul_smul, hcomm g t, mul_smul]
      exact ⟨fun h => MulAction.injective g h, fun h => congrArg (g • ·) h⟩
    refine ⟨rfl, ?_, ?_, ?_⟩
    · intro x hx
      rw [hcard, hfix_iff x hx]
      exact hd_spec.2
    · intro x hx t ht0 htd
      rw [hcard] at htd
      rw [ne_eq, hfix_iff x hx]
      exact hd_min t ht0 htd
    · intro x hx y hy
      obtain ⟨g, rfl⟩ := htrans x hx y hy
      obtain ⟨k, rfl⟩ := hgen g
      have hfix_x : (τ ^ d) • x = x := (hfix_iff x hx d).mpr hd_spec.2
      have hmod := zpow_smul_mod τ x d hd_spec.1 hfix_x k
      have hlt : (k % (d : ℤ)).toNat < d := by
        have h1 := Int.emod_lt_of_pos k (by omega : (0 : ℤ) < d)
        omega
      exact ⟨(k % (d : ℤ)).toNat, hcard ▸ hlt, hmod.symm⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hB
    subst hB
    refine ⟨rfl, by simp, by simp, by simp⟩

private lemma rat_ne_sq_2 (r : ℚ) : r ^ 2 ≠ 2 := by
  intro h
  have h1 : (r.num : ℚ) ^ 2 = 2 * (r.den : ℚ) ^ 2 := by
    have hr := Rat.num_div_den r
    rw [← hr, div_pow] at h
    have hden : (r.den : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr r.den_nz)
    field_simp at h
    linarith
  have hz : r.num ^ 2 = 2 * (r.den : ℤ) ^ 2 := by exact_mod_cast h1
  have hn : r.num.natAbs ^ 2 = 2 * r.den ^ 2 := by
    have := congrArg Int.natAbs hz
    simpa [Int.natAbs_pow, Int.natAbs_mul] using this
  have hdvd : 2 ∣ r.num.natAbs := by
    have h2 : 2 ∣ r.num.natAbs ^ 2 := ⟨r.den ^ 2, hn⟩
    exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
  obtain ⟨k, hk⟩ := hdvd
  rw [hk] at hn
  have hden2 : 2 ∣ r.den := by
    have h2 : 2 ∣ r.den ^ 2 := ⟨k ^ 2, by nlinarith⟩
    exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
  have hcop : Nat.Coprime r.num.natAbs r.den := r.reduced
  have h21 : 2 ∣ 1 := hcop ▸ Nat.dvd_gcd (hk ▸ dvd_mul_right 2 k) hden2
  omega

private lemma rat_ne_sq_3 (r : ℚ) : r ^ 2 ≠ 3 := by
  intro h
  have h1 : (r.num : ℚ) ^ 2 = 3 * (r.den : ℚ) ^ 2 := by
    have hr := Rat.num_div_den r
    rw [← hr, div_pow] at h
    have hden : (r.den : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr r.den_nz)
    field_simp at h
    linarith
  have hz : r.num ^ 2 = 3 * (r.den : ℤ) ^ 2 := by exact_mod_cast h1
  have hn : r.num.natAbs ^ 2 = 3 * r.den ^ 2 := by
    have := congrArg Int.natAbs hz
    simpa [Int.natAbs_pow, Int.natAbs_mul] using this
  have h3p : Nat.Prime 3 := by decide
  have hdvd : 3 ∣ r.num.natAbs := h3p.dvd_of_dvd_pow ⟨r.den ^ 2, hn⟩
  obtain ⟨k, hk⟩ := hdvd
  rw [hk] at hn
  have hden3 : 3 ∣ r.den := by
    have hsq : 3 * (3 * k ^ 2) = 3 * r.den ^ 2 := by rw [← hn]; ring
    have h2 : 3 ∣ r.den ^ 2 := ⟨k ^ 2, by omega⟩
    exact h3p.dvd_of_dvd_pow h2
  have h31 : 3 ∣ 1 := r.reduced ▸ Nat.dvd_gcd (hk ▸ dvd_mul_right 3 k) hden3
  omega

private lemma rat_ne_sq_6 (r : ℚ) : r ^ 2 ≠ 6 := by
  intro h
  have h1 : (r.num : ℚ) ^ 2 = 6 * (r.den : ℚ) ^ 2 := by
    have hr := Rat.num_div_den r
    rw [← hr, div_pow] at h
    have hden : (r.den : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr r.den_nz)
    field_simp at h
    linarith
  have hz : r.num ^ 2 = 6 * (r.den : ℤ) ^ 2 := by exact_mod_cast h1
  have hn : r.num.natAbs ^ 2 = 6 * r.den ^ 2 := by
    have := congrArg Int.natAbs hz
    simpa [Int.natAbs_pow, Int.natAbs_mul] using this
  have hdvd : 2 ∣ r.num.natAbs := Nat.prime_two.dvd_of_dvd_pow ⟨3 * r.den ^ 2, by rw [hn]; ring⟩
  obtain ⟨k, hk⟩ := hdvd
  rw [hk] at hn
  have hden2 : 2 ∣ r.den := by
    have hsq : 2 * (2 * k ^ 2) = 2 * (3 * r.den ^ 2) := by
      rw [show 2 * (3 * r.den ^ 2) = 6 * r.den ^ 2 by ring, ← hn]; ring
    have h2 : 2 ∣ 3 * r.den ^ 2 := ⟨k ^ 2, mul_left_cancel₀ (by decide : 2 ≠ 0) hsq.symm⟩
    have h3 : 2 ∣ r.den ^ 2 := (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 3) h2)
    exact Nat.prime_two.dvd_of_dvd_pow h3
  have h21 : 2 ∣ 1 := r.reduced ▸ Nat.dvd_gcd (hk ▸ dvd_mul_right 2 k) hden2
  omega

private lemma q4_no_rat_root (r : ℚ) : r ^ 4 - 10 * r ^ 2 + 1 ≠ 0 := by
  intro h
  have hsq : (r ^ 2 - 5) ^ 2 = 24 := by linarith [show (r ^ 2 - 5) ^ 2 - 24 = r ^ 4 - 10 * r ^ 2 + 1 by ring]
  have h6 : ((r ^ 2 - 5) / 2) ^ 2 = 6 := by linarith
  exact rat_ne_sq_6 ((r ^ 2 - 5) / 2) h6

private def q4Poly : Polynomial ℚ :=
  Polynomial.X ^ 4 - Polynomial.C 10 * Polynomial.X ^ 2 + 1

private lemma q4Poly_natDegree : q4Poly.natDegree = 4 := by
  unfold q4Poly
  have h1 : (Polynomial.X ^ 4 - Polynomial.C (10 : ℚ) * Polynomial.X ^ 2 : Polynomial ℚ).natDegree = 4 := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · simp
    · simp only [Polynomial.natDegree_X_pow]
      have hle : (Polynomial.C (10 : ℚ) * Polynomial.X ^ 2).natDegree ≤ 2 := by
        calc (Polynomial.C (10 : ℚ) * Polynomial.X ^ 2).natDegree
            ≤ (Polynomial.C (10 : ℚ)).natDegree + (Polynomial.X ^ 2).natDegree :=
              Polynomial.natDegree_mul_le
          _ = 2 := by simp
      omega
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · exact h1
  · rw [h1]; simp

private lemma q4Poly_monic : q4Poly.Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, q4Poly_natDegree]
  simp [q4Poly, Polynomial.coeff_one]

private lemma q4Poly_irreducible : Irreducible q4Poly := by
  refine ⟨?_, ?_⟩
  · intro hu
    have hd := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [q4Poly_natDegree] at hd
    omega
  · intro a b hab
    by_contra hnot
    rw [not_or] at hnot
    rcases hnot with ⟨ha, hb⟩
    have ha0 : a ≠ 0 := by
      intro h; rw [h, zero_mul] at hab; exact q4Poly_monic.ne_zero hab
    have hb0 : b ≠ 0 := by
      intro h; rw [h, mul_zero] at hab; exact q4Poly_monic.ne_zero hab
    have hdeg_sum : a.natDegree + b.natDegree = 4 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, q4Poly_natDegree]
    have ha_pos : 1 ≤ a.natDegree := by
      by_contra hlt
      have hd0 : a.natDegree = 0 := by omega
      have haeq := Polynomial.eq_C_of_natDegree_eq_zero hd0
      have hc0 : a.coeff 0 ≠ 0 := by
        intro hc; rw [hc, map_zero] at haeq; exact ha0 haeq
      exact ha (haeq ▸ Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
    have hb_pos : 1 ≤ b.natDegree := by
      by_contra hlt
      have hd0 : b.natDegree = 0 := by omega
      have hbeq := Polynomial.eq_C_of_natDegree_eq_zero hd0
      have hc0 : b.coeff 0 ≠ 0 := by
        intro hc; rw [hc, map_zero] at hbeq; exact hb0 hbeq
      exact hb (hbeq ▸ Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
    have hno_lin : ∀ p : Polynomial ℚ, p.natDegree = 1 → (∃ q, q4Poly = p * q) → False := by
      intro p hp ⟨q, hpq⟩
      have hlc : p.coeff 1 ≠ 0 := by
        rw [← hp]; exact Polynomial.leadingCoeff_ne_zero.mpr (by intro h; simp [h] at hp)
      let r : ℚ := -p.coeff 0 / p.coeff 1
      have hpeval : p.eval r = 0 := by
        have hpeq : p = Polynomial.C (p.coeff 1) * Polynomial.X + Polynomial.C (p.coeff 0) := by
          ext k
          rcases k with _ | _ | k
          · simp
          · simp
          · have hgt : p.natDegree < k + 2 := by omega
            simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        rw [hpeq]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, r]
        field_simp
        ring
      have hq4eval : q4Poly.eval r = 0 := by
        rw [hpq, Polynomial.eval_mul, hpeval, zero_mul]
      have hq4val : q4Poly.eval r = r ^ 4 - 10 * r ^ 2 + 1 := by simp [q4Poly]
      exact q4_no_rat_root r (hq4val ▸ hq4eval)
    have hcases : a.natDegree = 1 ∨ b.natDegree = 1 ∨ (a.natDegree = 2 ∧ b.natDegree = 2) := by
      omega
    rcases hcases with ha1 | hb1 | ⟨ha2, hb2⟩
    · exact hno_lin a ha1 ⟨b, hab⟩
    · exact hno_lin b hb1 ⟨a, mul_comm a b ▸ hab⟩
    · let c := a.leadingCoeff
      have hc0 : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr ha0
      let a' := Polynomial.C c⁻¹ * a
      let b' := Polynomial.C c * b
      have hab' : a' * b' = q4Poly := by
        dsimp only [a', b']
        have h1 : Polynomial.C c⁻¹ * a * (Polynomial.C c * b) =
            Polynomial.C (c⁻¹ * c) * (a * b) := by
          rw [map_mul]; ring
        rw [h1, inv_mul_cancel₀ hc0, map_one, one_mul, hab]
      have ha'2 : a'.natDegree = 2 := by
        rw [Polynomial.natDegree_C_mul (inv_ne_zero hc0), ha2]
      have hb'2 : b'.natDegree = 2 := by
        rw [Polynomial.natDegree_C_mul hc0, hb2]
      have ha'lc : a'.coeff 2 = 1 := by
        dsimp only [a']
        rw [Polynomial.coeff_C_mul]
        have : a.coeff 2 = c := by rw [← ha2]; rfl
        rw [this, inv_mul_cancel₀ hc0]
      have hb'lc : b'.coeff 2 = 1 := by
        have hlc4 : (a' * b').coeff 4 = 1 := by rw [hab']; simp [q4Poly, Polynomial.coeff_one]
        have hmul4 : (a' * b').coeff (a'.natDegree + b'.natDegree) =
            a'.leadingCoeff * b'.leadingCoeff := Polynomial.coeff_mul_degree_add_degree a' b'
        rw [ha'2, hb'2] at hmul4
        rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff, ha'2, hb'2, ha'lc, one_mul] at hmul4
        rw [← hmul4]
        exact hlc4
      let c1 := a'.coeff 1
      let c0 := a'.coeff 0
      let d1 := b'.coeff 1
      let d0 := b'.coeff 0
      have ha'eq : a' = Polynomial.X ^ 2 + Polynomial.C c1 * Polynomial.X + Polynomial.C c0 := by
        ext k
        rcases k with _ | _ | _ | k
        · simp [c0]
        · simp [c1]
        · simp [ha'lc]
        · have hgt : a'.natDegree < k + 3 := by omega
          simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
      have hb'eq : b' = Polynomial.X ^ 2 + Polynomial.C d1 * Polynomial.X + Polynomial.C d0 := by
        ext k
        rcases k with _ | _ | _ | k
        · simp [d0]
        · simp [d1]
        · simp [hb'lc]
        · have hgt : b'.natDegree < k + 3 := by omega
          simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
      have hprod : a' * b' =
          Polynomial.X ^ 4 + Polynomial.C (c1 + d1) * Polynomial.X ^ 3 +
          Polynomial.C (c0 + d0 + c1 * d1) * Polynomial.X ^ 2 +
          Polynomial.C (c1 * d0 + c0 * d1) * Polynomial.X + Polynomial.C (c0 * d0) := by
        rw [ha'eq, hb'eq]
        simp only [map_add, map_mul]
        ring
      have hprod_eq : Polynomial.X ^ 4 + Polynomial.C (c1 + d1) * Polynomial.X ^ 3 +
          Polynomial.C (c0 + d0 + c1 * d1) * Polynomial.X ^ 2 +
          Polynomial.C (c1 * d0 + c0 * d1) * Polynomial.X + Polynomial.C (c0 * d0) = q4Poly :=
        hprod.symm.trans hab'
      have h3 : c1 + d1 = 0 := by
        have h := congrArg (fun p : Polynomial ℚ => p.coeff 3) hprod_eq
        simp only [q4Poly, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one] at h
        norm_num at h
        linarith
      have h2 : c0 + d0 + c1 * d1 = -10 := by
        have h := congrArg (fun p : Polynomial ℚ => p.coeff 2) hprod_eq
        simp only [q4Poly, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one] at h
        norm_num at h
        linarith
      have h1 : c1 * d0 + c0 * d1 = 0 := by
        have h := congrArg (fun p : Polynomial ℚ => p.coeff 1) hprod_eq
        simp only [q4Poly, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one] at h
        norm_num at h
        linarith
      have h0 : c0 * d0 = 1 := by
        have h := congrArg (fun p : Polynomial ℚ => p.coeff 0) hprod_eq
        simp only [q4Poly, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one] at h
        norm_num at h
        linarith
      have hd1 : d1 = -c1 := by linarith
      rw [hd1] at h1 h2
      have hfac : c1 * (d0 - c0) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with hc1 | hdc
      · rw [hc1] at h2
        have hsq : ((c0 + 5) / 2) ^ 2 = 6 := by
          have : c0 ^ 2 + 10 * c0 + 1 = 0 := by
            have : d0 = -10 - c0 := by linarith
            rw [this] at h0
            linarith
          linarith
        exact rat_ne_sq_6 ((c0 + 5) / 2) hsq
      · have hd0 : d0 = c0 := by linarith
        rw [hd0] at h0 h2
        have hc0sq : (c0 - 1) * (c0 + 1) = 0 := by linarith
        rcases mul_eq_zero.mp hc0sq with hpos | hneg
        · have hc01 : c0 = 1 := by linarith
          rw [hc01] at h2
          exact rat_ne_sq_3 (c1 / 2) (by linarith)
        · have hc0m1 : c0 = -1 := by linarith
          rw [hc0m1] at h2
          exact rat_ne_sq_2 (c1 / 2) (by linarith)

private def eval0Hom (k : Type) [Field k] :
    (Polynomial k ⧸ Ideal.span ({Polynomial.X} : Set (Polynomial k))) →+* k :=
  Ideal.Quotient.lift (Ideal.span ({Polynomial.X} : Set (Polynomial k))) (Polynomial.evalRingHom 0)
    (fun p hp => by
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      simp)

private def eval0Equiv (k : Type) [Field k] :
    (Polynomial k ⧸ Ideal.span ({Polynomial.X} : Set (Polynomial k))) ≃+* k where
  toFun := eval0Hom k
  invFun := fun c => Ideal.Quotient.mk _ (Polynomial.C c)
  left_inv x := by
    refine Quotient.inductionOn x fun p => ?_
    change Ideal.Quotient.mk _ (Polynomial.C (p.eval 0)) = Ideal.Quotient.mk _ p
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    have hdvd : Polynomial.X - Polynomial.C 0 ∣ p - Polynomial.C (p.eval 0) :=
      Polynomial.dvd_iff_isRoot.mpr (by simp)
    simp only [map_zero, sub_zero] at hdvd
    obtain ⟨q, hq⟩ := hdvd
    exact ⟨-q, by rw [mul_neg, ← hq, neg_sub]⟩
  right_inv c := by simp [eval0Hom]
  map_mul' := (eval0Hom k).map_mul
  map_add' := (eval0Hom k).map_add

private structure Biquad (A : Type) where
  c0 : A
  c1 : A
  c2 : A
  c3 : A

private lemma biquad_ext {A : Type} {x y : Biquad A}
    (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2) (h3 : x.c3 = y.c3) : x = y := by
  cases x; cases y; simp_all

private instance {A : Type} [CommRing A] : Zero (Biquad A) := ⟨⟨0, 0, 0, 0⟩⟩
private instance {A : Type} [CommRing A] : One (Biquad A) := ⟨⟨1, 0, 0, 0⟩⟩
private instance {A : Type} [CommRing A] : Add (Biquad A) :=
  ⟨fun x y => ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩⟩
private instance {A : Type} [CommRing A] : Neg (Biquad A) :=
  ⟨fun x => ⟨-x.c0, -x.c1, -x.c2, -x.c3⟩⟩
private instance {A : Type} [CommRing A] : Sub (Biquad A) :=
  ⟨fun x y => ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3⟩⟩
private instance {A : Type} [CommRing A] : Mul (Biquad A) :=
  ⟨fun x y =>
    ⟨x.c0 * y.c0 + 2 * x.c1 * y.c1 + 3 * x.c2 * y.c2 + 6 * x.c3 * y.c3,
     x.c0 * y.c1 + x.c1 * y.c0 + 3 * x.c2 * y.c3 + 3 * x.c3 * y.c2,
     x.c0 * y.c2 + x.c2 * y.c0 + 2 * x.c1 * y.c3 + 2 * x.c3 * y.c1,
     x.c0 * y.c3 + x.c3 * y.c0 + x.c1 * y.c2 + x.c2 * y.c1⟩⟩

private lemma biquad_zero_c0 {A : Type} [CommRing A] : (0 : Biquad A).c0 = 0 := rfl
private lemma biquad_zero_c1 {A : Type} [CommRing A] : (0 : Biquad A).c1 = 0 := rfl
private lemma biquad_zero_c2 {A : Type} [CommRing A] : (0 : Biquad A).c2 = 0 := rfl
private lemma biquad_zero_c3 {A : Type} [CommRing A] : (0 : Biquad A).c3 = 0 := rfl
private lemma biquad_one_c0 {A : Type} [CommRing A] : (1 : Biquad A).c0 = 1 := rfl
private lemma biquad_one_c1 {A : Type} [CommRing A] : (1 : Biquad A).c1 = 0 := rfl
private lemma biquad_one_c2 {A : Type} [CommRing A] : (1 : Biquad A).c2 = 0 := rfl
private lemma biquad_one_c3 {A : Type} [CommRing A] : (1 : Biquad A).c3 = 0 := rfl
private lemma biquad_add_c0 {A : Type} [CommRing A] (x y : Biquad A) : (x + y).c0 = x.c0 + y.c0 := rfl
private lemma biquad_add_c1 {A : Type} [CommRing A] (x y : Biquad A) : (x + y).c1 = x.c1 + y.c1 := rfl
private lemma biquad_add_c2 {A : Type} [CommRing A] (x y : Biquad A) : (x + y).c2 = x.c2 + y.c2 := rfl
private lemma biquad_add_c3 {A : Type} [CommRing A] (x y : Biquad A) : (x + y).c3 = x.c3 + y.c3 := rfl
private lemma biquad_neg_c0 {A : Type} [CommRing A] (x : Biquad A) : (-x).c0 = -x.c0 := rfl
private lemma biquad_neg_c1 {A : Type} [CommRing A] (x : Biquad A) : (-x).c1 = -x.c1 := rfl
private lemma biquad_neg_c2 {A : Type} [CommRing A] (x : Biquad A) : (-x).c2 = -x.c2 := rfl
private lemma biquad_neg_c3 {A : Type} [CommRing A] (x : Biquad A) : (-x).c3 = -x.c3 := rfl
private lemma biquad_sub_c0 {A : Type} [CommRing A] (x y : Biquad A) : (x - y).c0 = x.c0 - y.c0 := rfl
private lemma biquad_sub_c1 {A : Type} [CommRing A] (x y : Biquad A) : (x - y).c1 = x.c1 - y.c1 := rfl
private lemma biquad_sub_c2 {A : Type} [CommRing A] (x y : Biquad A) : (x - y).c2 = x.c2 - y.c2 := rfl
private lemma biquad_sub_c3 {A : Type} [CommRing A] (x y : Biquad A) : (x - y).c3 = x.c3 - y.c3 := rfl
private lemma biquad_mul_c0 {A : Type} [CommRing A] (x y : Biquad A) :
    (x * y).c0 = x.c0 * y.c0 + 2 * x.c1 * y.c1 + 3 * x.c2 * y.c2 + 6 * x.c3 * y.c3 := rfl
private lemma biquad_mul_c1 {A : Type} [CommRing A] (x y : Biquad A) :
    (x * y).c1 = x.c0 * y.c1 + x.c1 * y.c0 + 3 * x.c2 * y.c3 + 3 * x.c3 * y.c2 := rfl
private lemma biquad_mul_c2 {A : Type} [CommRing A] (x y : Biquad A) :
    (x * y).c2 = x.c0 * y.c2 + x.c2 * y.c0 + 2 * x.c1 * y.c3 + 2 * x.c3 * y.c1 := rfl
private lemma biquad_mul_c3 {A : Type} [CommRing A] (x y : Biquad A) :
    (x * y).c3 = x.c0 * y.c3 + x.c3 * y.c0 + x.c1 * y.c2 + x.c2 * y.c1 := rfl

private instance {A : Type} [CommRing A] : CommRing (Biquad A) :=
  { (inferInstance : Zero (Biquad A)), (inferInstance : One (Biquad A)),
    (inferInstance : Add (Biquad A)), (inferInstance : Neg (Biquad A)),
    (inferInstance : Sub (Biquad A)), (inferInstance : Mul (Biquad A)) with
    nsmul := nsmulRec
    zsmul := zsmulRec
    add_assoc := fun a b c => biquad_ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
    zero_add := fun a => biquad_ext (zero_add _) (zero_add _) (zero_add _) (zero_add _)
    add_zero := fun a => biquad_ext (add_zero _) (add_zero _) (add_zero _) (add_zero _)
    neg_add_cancel := fun a => biquad_ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
    add_comm := fun a b => biquad_ext (add_comm _ _) (add_comm _ _) (add_comm _ _) (add_comm _ _)
    sub_eq_add_neg := fun a b => biquad_ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
    left_distrib := fun a b c => biquad_ext
      (by simp only [biquad_mul_c0, biquad_add_c0, biquad_add_c1, biquad_add_c2, biquad_add_c3]; ring)
      (by simp only [biquad_mul_c1, biquad_add_c0, biquad_add_c1, biquad_add_c2, biquad_add_c3]; ring)
      (by simp only [biquad_mul_c2, biquad_add_c0, biquad_add_c1, biquad_add_c2, biquad_add_c3]; ring)
      (by simp only [biquad_mul_c3, biquad_add_c0, biquad_add_c1, biquad_add_c2, biquad_add_c3]; ring)
    right_distrib := fun a b c => biquad_ext
      (by simp only [biquad_mul_c0, biquad_add_c0, biquad_add_c1, biquad_add_c2, biquad_add_c3]; ring)
      (by simp only [biquad_mul_c1, biquad_add_c0, biquad_add_c1, biquad_add_c2, biquad_add_c3]; ring)
      (by simp only [biquad_mul_c2, biquad_add_c0, biquad_add_c1, biquad_add_c2, biquad_add_c3]; ring)
      (by simp only [biquad_mul_c3, biquad_add_c0, biquad_add_c1, biquad_add_c2, biquad_add_c3]; ring)
    zero_mul := fun a => biquad_ext
      (by simp only [biquad_mul_c0, biquad_zero_c0, biquad_zero_c1, biquad_zero_c2, biquad_zero_c3]; ring)
      (by simp only [biquad_mul_c1, biquad_zero_c0, biquad_zero_c1, biquad_zero_c2, biquad_zero_c3]; ring)
      (by simp only [biquad_mul_c2, biquad_zero_c0, biquad_zero_c1, biquad_zero_c2, biquad_zero_c3]; ring)
      (by simp only [biquad_mul_c3, biquad_zero_c0, biquad_zero_c1, biquad_zero_c2, biquad_zero_c3]; ring)
    mul_zero := fun a => biquad_ext
      (by simp only [biquad_mul_c0, biquad_zero_c0, biquad_zero_c1, biquad_zero_c2, biquad_zero_c3]; ring)
      (by simp only [biquad_mul_c1, biquad_zero_c0, biquad_zero_c1, biquad_zero_c2, biquad_zero_c3]; ring)
      (by simp only [biquad_mul_c2, biquad_zero_c0, biquad_zero_c1, biquad_zero_c2, biquad_zero_c3]; ring)
      (by simp only [biquad_mul_c3, biquad_zero_c0, biquad_zero_c1, biquad_zero_c2, biquad_zero_c3]; ring)
    mul_assoc := fun a b c => biquad_ext
      (by simp only [biquad_mul_c0, biquad_mul_c1, biquad_mul_c2, biquad_mul_c3]; ring)
      (by simp only [biquad_mul_c0, biquad_mul_c1, biquad_mul_c2, biquad_mul_c3]; ring)
      (by simp only [biquad_mul_c0, biquad_mul_c1, biquad_mul_c2, biquad_mul_c3]; ring)
      (by simp only [biquad_mul_c0, biquad_mul_c1, biquad_mul_c2, biquad_mul_c3]; ring)
    one_mul := fun a => biquad_ext
      (by simp only [biquad_mul_c0, biquad_one_c0, biquad_one_c1, biquad_one_c2, biquad_one_c3]; ring)
      (by simp only [biquad_mul_c1, biquad_one_c0, biquad_one_c1, biquad_one_c2, biquad_one_c3]; ring)
      (by simp only [biquad_mul_c2, biquad_one_c0, biquad_one_c1, biquad_one_c2, biquad_one_c3]; ring)
      (by simp only [biquad_mul_c3, biquad_one_c0, biquad_one_c1, biquad_one_c2, biquad_one_c3]; ring)
    mul_one := fun a => biquad_ext
      (by simp only [biquad_mul_c0, biquad_one_c0, biquad_one_c1, biquad_one_c2, biquad_one_c3]; ring)
      (by simp only [biquad_mul_c1, biquad_one_c0, biquad_one_c1, biquad_one_c2, biquad_one_c3]; ring)
      (by simp only [biquad_mul_c2, biquad_one_c0, biquad_one_c1, biquad_one_c2, biquad_one_c3]; ring)
      (by simp only [biquad_mul_c3, biquad_one_c0, biquad_one_c1, biquad_one_c2, biquad_one_c3]; ring)
    mul_comm := fun a b => biquad_ext
      (by simp only [biquad_mul_c0]; ring)
      (by simp only [biquad_mul_c1]; ring)
      (by simp only [biquad_mul_c2]; ring)
      (by simp only [biquad_mul_c3]; ring) }

private def biquadC {A : Type} [CommRing A] : A →+* Biquad A where
  toFun a := ⟨a, 0, 0, 0⟩
  map_one' := rfl
  map_mul' a b := biquad_ext (by simp [biquad_mul_c0]) (by simp [biquad_mul_c1])
    (by simp [biquad_mul_c2]) (by simp [biquad_mul_c3])
  map_zero' := rfl
  map_add' a b := biquad_ext rfl (by simp [biquad_add_c1])
    (by simp [biquad_add_c2]) (by simp [biquad_add_c3])

private instance {A : Type} [CommRing A] : Algebra A (Biquad A) :=
  RingHom.toAlgebra biquadC

private lemma biquad_algebraMap {A : Type} [CommRing A] (a : A) :
    algebraMap A (Biquad A) a = biquadC a := rfl

private lemma biquadRat_norm_ne_zero (x : Biquad ℚ) (hx : x ≠ 0) :
    let p := x.c0 ^ 2 - 2 * x.c1 ^ 2 + 3 * x.c2 ^ 2 - 6 * x.c3 ^ 2
    let q := 2 * (x.c0 * x.c2 - 2 * x.c1 * x.c3)
    p ^ 2 - 3 * q ^ 2 ≠ 0 := by
  intro p q h
  have hq0 : q = 0 := by
    by_contra hq
    exact rat_ne_sq_3 (p / q) (by field_simp; linarith)
  have hp0 : p = 0 := by
    rw [hq0] at h
    nlinarith
  have h1 : x.c0 * x.c2 = 2 * x.c1 * x.c3 := by dsimp only [q] at hq0; linarith
  have h2 : x.c0 ^ 2 - 2 * x.c1 ^ 2 + 3 * x.c2 ^ 2 - 6 * x.c3 ^ 2 = 0 := hp0
  have hfac : (x.c0 ^ 2 - 2 * x.c1 ^ 2) * (x.c0 ^ 2 - 6 * x.c3 ^ 2) = 0 := by
    have hmul : x.c0 ^ 2 * (x.c0 ^ 2 - 2 * x.c1 ^ 2 + 3 * x.c2 ^ 2 - 6 * x.c3 ^ 2) = 0 := by
      rw [h2, mul_zero]
    have hsq : x.c0 ^ 2 * x.c2 ^ 2 = 4 * x.c1 ^ 2 * x.c3 ^ 2 := by
      have := congrArg (· ^ 2) h1
      linarith
    have hmul_eq : (x.c0 ^ 2 - 2 * x.c1 ^ 2) * (x.c0 ^ 2 - 6 * x.c3 ^ 2) =
        x.c0 ^ 2 * (x.c0 ^ 2 - 2 * x.c1 ^ 2 + 3 * x.c2 ^ 2 - 6 * x.c3 ^ 2) -
        3 * (x.c0 ^ 2 * x.c2 ^ 2 - 4 * x.c1 ^ 2 * x.c3 ^ 2) := by ring
    rw [hmul_eq, hmul, sub_eq_zero.mpr hsq, mul_zero, sub_zero]
  rcases mul_eq_zero.mp hfac with h01 | h03
  · have hc1 : x.c1 = 0 := by
      by_contra hc1
      exact rat_ne_sq_2 (x.c0 / x.c1) (by field_simp; linarith)
    have hc0 : x.c0 = 0 := by rw [hc1] at h01; nlinarith
    rw [hc0, hc1] at h2
    have hc3 : x.c3 = 0 := by
      by_contra hc3
      exact rat_ne_sq_2 (x.c2 / x.c3) (by field_simp; linarith)
    have hc2 : x.c2 = 0 := by rw [hc3] at h2; nlinarith
    exact hx (biquad_ext hc0 hc1 hc2 hc3)
  · have hc3 : x.c3 = 0 := by
      by_contra hc3
      exact rat_ne_sq_6 (x.c0 / x.c3) (by field_simp; linarith)
    have hc0 : x.c0 = 0 := by rw [hc3] at h03; nlinarith
    rw [hc0, hc3] at h2
    have hc2 : x.c2 = 0 := by
      by_contra hc2
      exact rat_ne_sq_6 (2 * x.c1 / x.c2) (by field_simp; linarith)
    have hc1 : x.c1 = 0 := by rw [hc2] at h2; nlinarith
    exact hx (biquad_ext hc0 hc1 hc2 hc3)

private lemma biquadRat_exists_inv (x : Biquad ℚ) (hx : x ≠ 0) : ∃ y : Biquad ℚ, x * y = 1 := by
  let p := x.c0 ^ 2 - 2 * x.c1 ^ 2 + 3 * x.c2 ^ 2 - 6 * x.c3 ^ 2
  let q := 2 * (x.c0 * x.c2 - 2 * x.c1 * x.c3)
  let N := p ^ 2 - 3 * q ^ 2
  have hN : N ≠ 0 := biquadRat_norm_ne_zero x hx
  let y1 : Biquad ℚ := ⟨x.c0, -x.c1, x.c2, -x.c3⟩
  let y2 : Biquad ℚ := ⟨p, 0, -q, 0⟩
  have hxy1 : x * y1 = ⟨p, 0, q, 0⟩ := by
    apply biquad_ext <;>
      (simp only [biquad_mul_c0, biquad_mul_c1, biquad_mul_c2, biquad_mul_c3, y1, p, q]; ring)
  have hxy : x * (y1 * y2) = ⟨N, 0, 0, 0⟩ := by
    rw [← mul_assoc, hxy1]
    apply biquad_ext <;>
      (simp only [biquad_mul_c0, biquad_mul_c1, biquad_mul_c2, biquad_mul_c3, y2, N]; ring)
  refine ⟨⟨N⁻¹, 0, 0, 0⟩ * (y1 * y2), ?_⟩
  rw [mul_left_comm, hxy]
  apply biquad_ext <;>
    simp [biquad_mul_c0, biquad_mul_c1, biquad_mul_c2, biquad_mul_c3,
      biquad_one_c0, biquad_one_c1, biquad_one_c2, biquad_one_c3, inv_mul_cancel₀ hN]

private instance : Nontrivial (Biquad ℚ) :=
  ⟨⟨1, 0, fun h => by have := congrArg Biquad.c0 h; norm_num [biquad_one_c0, biquad_zero_c0] at this⟩⟩

private instance : NoZeroDivisors (Biquad ℚ) where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} hab := by
    by_contra h
    rw [not_or] at h
    obtain ⟨y, hy⟩ := biquadRat_exists_inv a h.1
    have hb0 : b = 0 := by
      calc b = 1 * b := (one_mul b).symm
        _ = (a * y) * b := by rw [hy]
        _ = y * (a * b) := by ring
        _ = 0 := by rw [hab, mul_zero]
    exact h.2 hb0

private instance : IsDomain (Biquad ℚ) := NoZeroDivisors.to_isDomain (Biquad ℚ)

private def biquadPolyHom : Biquad (Polynomial ℚ) →+* Polynomial (Biquad ℚ) where
  toFun x :=
    x.c0.map biquadC +
    x.c1.map biquadC * Polynomial.C ⟨0, 1, 0, 0⟩ +
    x.c2.map biquadC * Polynomial.C ⟨0, 0, 1, 0⟩ +
    x.c3.map biquadC * Polynomial.C ⟨0, 0, 0, 1⟩
  map_one' := by
    simp [biquad_one_c0, biquad_one_c1, biquad_one_c2, biquad_one_c3]
  map_zero' := by
    simp [biquad_zero_c0, biquad_zero_c1, biquad_zero_c2, biquad_zero_c3]
  map_add' x y := by
    simp only [biquad_add_c0, biquad_add_c1, biquad_add_c2, biquad_add_c3, Polynomial.map_add]
    ring
  map_mul' x y := by
    let U : Polynomial (Biquad ℚ) := Polynomial.C ⟨0, 1, 0, 0⟩
    let V : Polynomial (Biquad ℚ) := Polynomial.C ⟨0, 0, 1, 0⟩
    have hUV : Polynomial.C (⟨0, 0, 0, 1⟩ : Biquad ℚ) = U * V := by
      rw [← map_mul]; congr 1
      apply biquad_ext <;> simp [biquad_mul_c0, biquad_mul_c1, biquad_mul_c2, biquad_mul_c3]
    have hU2 : U * U = 2 := by
      rw [← map_mul, ← map_ofNat Polynomial.C 2]; congr 1
      rw [← map_ofNat biquadC 2]
      apply biquad_ext <;> simp [biquad_mul_c0, biquad_mul_c1, biquad_mul_c2, biquad_mul_c3, biquadC]
    have hV2 : V * V = 3 := by
      rw [← map_mul, ← map_ofNat Polynomial.C 3]; congr 1
      rw [← map_ofNat biquadC 3]
      apply biquad_ext <;> simp [biquad_mul_c0, biquad_mul_c1, biquad_mul_c2, biquad_mul_c3, biquadC]
    change (x * y).c0.map biquadC + (x * y).c1.map biquadC * U +
      (x * y).c2.map biquadC * V + (x * y).c3.map biquadC * Polynomial.C ⟨0, 0, 0, 1⟩ =
      (x.c0.map biquadC + x.c1.map biquadC * U + x.c2.map biquadC * V +
        x.c3.map biquadC * Polynomial.C ⟨0, 0, 0, 1⟩) *
      (y.c0.map biquadC + y.c1.map biquadC * U + y.c2.map biquadC * V +
        y.c3.map biquadC * Polynomial.C ⟨0, 0, 0, 1⟩)
    rw [hUV]
    simp only [biquad_mul_c0, biquad_mul_c1, biquad_mul_c2, biquad_mul_c3,
      Polynomial.map_add, Polynomial.map_mul, Polynomial.map_ofNat]
    have hU2' : U ^ 2 = 2 := by rw [sq, hU2]
    have hV2' : V ^ 2 = 3 := by rw [sq, hV2]
    calc _ = (x.c0.map biquadC * y.c0.map biquadC + x.c1.map biquadC * y.c1.map biquadC * U ^ 2 +
              x.c2.map biquadC * y.c2.map biquadC * V ^ 2 +
              x.c3.map biquadC * y.c3.map biquadC * (U ^ 2 * V ^ 2)) +
             (x.c0.map biquadC * y.c1.map biquadC + x.c1.map biquadC * y.c0.map biquadC +
              x.c2.map biquadC * y.c3.map biquadC * V ^ 2 +
              x.c3.map biquadC * y.c2.map biquadC * V ^ 2) * U +
             (x.c0.map biquadC * y.c2.map biquadC + x.c2.map biquadC * y.c0.map biquadC +
              x.c1.map biquadC * y.c3.map biquadC * U ^ 2 +
              x.c3.map biquadC * y.c1.map biquadC * U ^ 2) * V +
             (x.c0.map biquadC * y.c3.map biquadC + x.c3.map biquadC * y.c0.map biquadC +
              x.c1.map biquadC * y.c2.map biquadC + x.c2.map biquadC * y.c1.map biquadC) * (U * V) := by
          rw [hU2', hV2']; ring
      _ = _ := by ring

private lemma biquadPolyHom_injective : Function.Injective biquadPolyHom := by
  intro x y hxy
  apply biquad_ext <;>
  · ext n
    have h := congrArg (fun p : Polynomial (Biquad ℚ) => p.coeff n) hxy
    simp only [biquadPolyHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      Polynomial.coeff_add, Polynomial.coeff_mul_C, Polynomial.coeff_map] at h
    first
      | (have hc := congrArg Biquad.c0 h
         simpa [biquadC, biquad_add_c0, biquad_mul_c0] using hc)
      | (have hc := congrArg Biquad.c1 h
         simpa [biquadC, biquad_add_c1, biquad_mul_c1] using hc)
      | (have hc := congrArg Biquad.c2 h
         simpa [biquadC, biquad_add_c2, biquad_mul_c2] using hc)
      | (have hc := congrArg Biquad.c3 h
         simpa [biquadC, biquad_add_c3, biquad_mul_c3] using hc)

private instance : IsDomain (Biquad (Polynomial ℚ)) :=
  Function.Injective.isDomain biquadPolyHom biquadPolyHom_injective

private def eval0Biquad : Biquad (Polynomial ℚ) →+* Biquad ℚ where
  toFun x := ⟨x.c0.eval 0, x.c1.eval 0, x.c2.eval 0, x.c3.eval 0⟩
  map_one' := biquad_ext (by simp [biquad_one_c0]) (by simp [biquad_one_c1])
    (by simp [biquad_one_c2]) (by simp [biquad_one_c3])
  map_mul' x y := biquad_ext (by simp [biquad_mul_c0]) (by simp [biquad_mul_c1])
    (by simp [biquad_mul_c2]) (by simp [biquad_mul_c3])
  map_zero' := biquad_ext (by simp [biquad_zero_c0]) (by simp [biquad_zero_c1])
    (by simp [biquad_zero_c2]) (by simp [biquad_zero_c3])
  map_add' x y := biquad_ext (by simp [biquad_add_c0]) (by simp [biquad_add_c1])
    (by simp [biquad_add_c2]) (by simp [biquad_add_c3])

private lemma eval0Biquad_ker_isMaximal : (RingHom.ker eval0Biquad).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, ?_⟩
  · intro h1
    rw [RingHom.mem_ker, map_one] at h1
    have := congrArg Biquad.c0 h1
    norm_num [biquad_one_c0, biquad_zero_c0] at this
  · intro J x hle hxker hxJ
    have hx0 : eval0Biquad x ≠ 0 := by simpa [RingHom.mem_ker] using hxker
    obtain ⟨y, hy⟩ := biquadRat_exists_inv (eval0Biquad x) hx0
    let yP : Biquad (Polynomial ℚ) := ⟨Polynomial.C y.c0, Polynomial.C y.c1, Polynomial.C y.c2, Polynomial.C y.c3⟩
    have hyP : eval0Biquad yP = y := biquad_ext (by simp [yP, eval0Biquad]) (by simp [yP, eval0Biquad])
      (by simp [yP, eval0Biquad]) (by simp [yP, eval0Biquad])
    have hdiff : 1 - x * yP ∈ RingHom.ker eval0Biquad := by
      rw [RingHom.mem_ker, map_sub, map_one, map_mul, hyP, hy, sub_self]
    have h1J : (1 - x * yP) + x * yP ∈ J := J.add_mem (hle hdiff) (J.mul_mem_right yP hxJ)
    simpa using h1J

private lemma part4 :
    let 𝔭 : Ideal (Polynomial ℚ) := Ideal.span {Polynomial.X};
    Irreducible (biquadPoly.map (Ideal.Quotient.mk 𝔭)) ∧
    (biquadPoly.map (Ideal.Quotient.mk 𝔭)).natDegree = 4 ∧
    ∃ (S : Type) (_ : CommRing S) (_ : IsDomain S) (_ : Algebra (Polynomial ℚ) S)
      (𝔓 : Ideal S) (_ : 𝔓.IsMaximal) (roots : Finset S),
      Ideal.comap (algebraMap (Polynomial ℚ) S) 𝔓 = 𝔭 ∧
      roots.card = 4 ∧
      (∀ α ∈ roots, Polynomial.aeval α biquadPoly = 0) ∧
      Set.InjOn (Ideal.Quotient.mk 𝔓) (roots : Set S) ∧
      (∀ σ : decompGroup (Polynomial ℚ) S 𝔓, ∀ α ∈ roots, σ.1 α ∈ roots) ∧
      (∀ α ∈ roots, ∀ β ∈ roots,
        ∃ σ : decompGroup (Polynomial ℚ) S 𝔓, σ.1 α = β) ∧
      (∀ σ : decompGroup (Polynomial ℚ) S 𝔓, σ * σ = 1) ∧
      ¬ IsCyclic (decompGroup (Polynomial ℚ) S 𝔓) ∧
      (∀ σ : decompGroup (Polynomial ℚ) S 𝔓,
        ¬ ∃ α ∈ roots, σ.1 (σ.1 α) ≠ α) := by
  intro 𝔭
  have hmap : (biquadPoly.map (Ideal.Quotient.mk 𝔭)).map (eval0Equiv ℚ).toRingHom = q4Poly := by
    rw [Polynomial.map_map]
    unfold biquadPoly q4Poly
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, Polynomial.map_one, RingHom.comp_apply]
    have h10 : (eval0Equiv ℚ).toRingHom (Ideal.Quotient.mk 𝔭 (10 : Polynomial ℚ)) = 10 := by
      rw [map_ofNat, map_ofNat]
    rw [h10]
  have hirr : Irreducible (biquadPoly.map (Ideal.Quotient.mk 𝔭)) := by
    refine ⟨?_, ?_⟩
    · intro hu
      exact q4Poly_irreducible.1 (hmap ▸ hu.map (Polynomial.mapRingHom (eval0Equiv ℚ).toRingHom))
    · intro a b hab
      have hq : q4Poly = a.map (eval0Equiv ℚ).toRingHom * b.map (eval0Equiv ℚ).toRingHom := by
        rw [← hmap, hab, Polynomial.map_mul]
      have hback : ∀ p : Polynomial (Polynomial ℚ ⧸ 𝔭),
          (p.map (eval0Equiv ℚ).toRingHom).map (eval0Equiv ℚ).symm.toRingHom = p := by
        intro p
        rw [Polynomial.map_map]
        have hcomp : (eval0Equiv ℚ).symm.toRingHom.comp (eval0Equiv ℚ).toRingHom = RingHom.id _ := by
          apply RingHom.ext; intro x; exact (eval0Equiv ℚ).symm_apply_apply x
        rw [hcomp, Polynomial.map_id]
      rcases q4Poly_irreducible.2 hq with ha | hb
      · left; exact hback a ▸ ha.map (Polynomial.mapRingHom (eval0Equiv ℚ).symm.toRingHom)
      · right; exact hback b ▸ hb.map (Polynomial.mapRingHom (eval0Equiv ℚ).symm.toRingHom)
  have hdeg : (biquadPoly.map (Ideal.Quotient.mk 𝔭)).natDegree = 4 := by
    have hmap' : (biquadPoly.map (Ideal.Quotient.mk 𝔭)).map (eval0Equiv ℚ).toRingHom = q4Poly := hmap
    have hinj_e : Function.Injective (eval0Equiv ℚ).toRingHom := (eval0Equiv ℚ).injective
    rw [← Polynomial.natDegree_map_eq_of_injective hinj_e, hmap', q4Poly_natDegree]
  refine ⟨hirr, hdeg, ?_⟩
  classical
  let 𝔓 : Ideal (Biquad (Polynomial ℚ)) := RingHom.ker eval0Biquad
  have : 𝔓.IsMaximal := eval0Biquad_ker_isMaximal
  let r1 : Biquad (Polynomial ℚ) := ⟨0, 1, 1, 0⟩
  let r2 : Biquad (Polynomial ℚ) := ⟨0, 1, -1, 0⟩
  let r3 : Biquad (Polynomial ℚ) := ⟨0, -1, 1, 0⟩
  let r4 : Biquad (Polynomial ℚ) := ⟨0, -1, -1, 0⟩
  let roots : Finset (Biquad (Polynomial ℚ)) := {r1, r2, r3, r4}
  have hcomap : Ideal.comap (algebraMap (Polynomial ℚ) (Biquad (Polynomial ℚ))) 𝔓 = 𝔭 := by
    ext p
    simp only [Ideal.mem_comap, 𝔓, RingHom.mem_ker, 𝔭, Ideal.mem_span_singleton]
    constructor
    · intro hp
      have h0 : p.eval 0 = 0 := congrArg Biquad.c0 hp
      have hdvd := Polynomial.dvd_iff_isRoot.mpr h0
      simpa using hdvd
    · rintro ⟨q, rfl⟩
      exact biquad_ext (by simp [eval0Biquad, biquad_algebraMap, biquadC, biquad_zero_c0])
        (by simp [eval0Biquad, biquad_algebraMap, biquadC, biquad_zero_c1])
        (by simp [eval0Biquad, biquad_algebraMap, biquadC, biquad_zero_c2])
        (by simp [eval0Biquad, biquad_algebraMap, biquadC, biquad_zero_c3])
  have h12 : r1 ≠ r2 := fun h => by have := congrArg Biquad.c2 h; norm_num at this
  have h13 : r1 ≠ r3 := fun h => by have := congrArg Biquad.c1 h; norm_num at this
  have h14 : r1 ≠ r4 := fun h => by have := congrArg Biquad.c1 h; norm_num at this
  have h23 : r2 ≠ r3 := fun h => by have := congrArg Biquad.c1 h; norm_num at this
  have h24 : r2 ≠ r4 := fun h => by have := congrArg Biquad.c1 h; norm_num at this
  have h34 : r3 ≠ r4 := fun h => by have := congrArg Biquad.c2 h; norm_num at this
  have hcard : roots.card = 4 := by
    simp [roots, h12, h13, h14, h23, h24, h34]
  have hroots_eq : ∀ α ∈ roots, Polynomial.aeval α biquadPoly = 0 := by
    have hgen : ∀ (s1 s2 : Polynomial ℚ), s1 * s1 = 1 → s2 * s2 = 1 →
        Polynomial.aeval (⟨0, s1, s2, 0⟩ : Biquad (Polynomial ℚ)) biquadPoly = 0 := by
      intro s1 s2 hs1 hs2
      let α : Biquad (Polynomial ℚ) := ⟨0, s1, s2, 0⟩
      have hα2 : α ^ 2 = ⟨5, 0, 0, 2 * s1 * s2⟩ := by
        rw [sq]
        apply biquad_ext
        · simp only [biquad_mul_c0, α, mul_zero, zero_add, add_zero]
          calc 2 * s1 * s1 + 3 * s2 * s2 = 2 * (s1 * s1) + 3 * (s2 * s2) := by ring
            _ = 2 * 1 + 3 * 1 := by rw [hs1, hs2]
            _ = 5 := by ring
        · simp [biquad_mul_c1, α]
        · simp [biquad_mul_c2, α]
        · simp only [biquad_mul_c3, α, mul_zero, zero_add, add_zero]; ring
      have hα4 : α ^ 4 = ⟨49, 0, 0, 20 * s1 * s2⟩ := by
        rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, hα2]
        apply biquad_ext
        · simp only [biquad_mul_c0, mul_zero, add_zero]
          calc 5 * 5 + 6 * (2 * s1 * s2) * (2 * s1 * s2)
              = 25 + 24 * (s1 * s1) * (s2 * s2) := by ring
            _ = 25 + 24 * 1 * 1 := by rw [hs1, hs2]
            _ = 49 := by ring
        · simp [biquad_mul_c1]
        · simp [biquad_mul_c2]
        · simp only [biquad_mul_c3, mul_zero, add_zero]; ring
      unfold biquadPoly
      simp only [map_add, map_sub, map_mul, map_pow, map_one, Polynomial.aeval_X,
        Polynomial.aeval_C]
      change α ^ 4 - algebraMap (Polynomial ℚ) (Biquad (Polynomial ℚ)) 10 * α ^ 2 + 1 = 0
      rw [hα4, hα2]
      apply biquad_ext <;>
        (simp only [biquad_add_c0, biquad_add_c1, biquad_add_c2, biquad_add_c3,
          biquad_sub_c0, biquad_sub_c1, biquad_sub_c2, biquad_sub_c3,
          biquad_mul_c0, biquad_mul_c1, biquad_mul_c2, biquad_mul_c3,
          biquad_one_c0, biquad_one_c1, biquad_one_c2, biquad_one_c3,
          biquad_zero_c0, biquad_zero_c1, biquad_zero_c2, biquad_zero_c3,
          biquad_algebraMap, biquadC, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]; ring)
    intro α hα
    simp only [roots, Finset.mem_insert, Finset.mem_singleton] at hα
    rcases hα with rfl | rfl | rfl | rfl
    · exact hgen 1 1 (by ring) (by ring)
    · exact hgen 1 (-1) (by ring) (by ring)
    · exact hgen (-1) 1 (by ring) (by ring)
    · exact hgen (-1) (-1) (by ring) (by ring)
  have hinj : Set.InjOn (Ideal.Quotient.mk 𝔓) (roots : Set (Biquad (Polynomial ℚ))) := by
    intro a ha b hb hab
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem] at hab
    have hker : eval0Biquad a = eval0Biquad b := sub_eq_zero.mp (map_sub eval0Biquad a b ▸ hab)
    simp only [Finset.mem_coe, roots, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
    all_goals first
      | rfl
      | (exfalso; have := congrArg Biquad.c1 hker; simp [eval0Biquad, r1, r2, r3, r4] at this; norm_num at this; done)
      | (exfalso; have := congrArg Biquad.c2 hker; simp [eval0Biquad, r1, r2, r3, r4] at this; norm_num at this)
  let σu_ae : Biquad (Polynomial ℚ) ≃ₐ[Polynomial ℚ] Biquad (Polynomial ℚ) :=
    { toFun := fun x => ⟨x.c0, -x.c1, x.c2, -x.c3⟩
      invFun := fun x => ⟨x.c0, -x.c1, x.c2, -x.c3⟩
      left_inv := fun x => biquad_ext rfl (neg_neg _) rfl (neg_neg _)
      right_inv := fun x => biquad_ext rfl (neg_neg _) rfl (neg_neg _)
      map_mul' := fun x y => biquad_ext (by simp only [biquad_mul_c0]; ring)
        (by simp only [biquad_mul_c1]; ring) (by simp only [biquad_mul_c2]; ring)
        (by simp only [biquad_mul_c3]; ring)
      map_add' := fun x y => biquad_ext rfl (by simp only [biquad_add_c1]; ring) rfl
        (by simp only [biquad_add_c3]; ring)
      commutes' := fun p => biquad_ext rfl (by simp [biquad_algebraMap, biquadC]) rfl
        (by simp [biquad_algebraMap, biquadC]) }
  let σv_ae : Biquad (Polynomial ℚ) ≃ₐ[Polynomial ℚ] Biquad (Polynomial ℚ) :=
    { toFun := fun x => ⟨x.c0, x.c1, -x.c2, -x.c3⟩
      invFun := fun x => ⟨x.c0, x.c1, -x.c2, -x.c3⟩
      left_inv := fun x => biquad_ext rfl rfl (neg_neg _) (neg_neg _)
      right_inv := fun x => biquad_ext rfl rfl (neg_neg _) (neg_neg _)
      map_mul' := fun x y => biquad_ext (by simp only [biquad_mul_c0]; ring)
        (by simp only [biquad_mul_c1]; ring) (by simp only [biquad_mul_c2]; ring)
        (by simp only [biquad_mul_c3]; ring)
      map_add' := fun x y => biquad_ext rfl rfl (by simp only [biquad_add_c2]; ring)
        (by simp only [biquad_add_c3]; ring)
      commutes' := fun p => biquad_ext rfl rfl (by simp [biquad_algebraMap, biquadC])
        (by simp [biquad_algebraMap, biquadC]) }
  let σu : decompGroup (Polynomial ℚ) (Biquad (Polynomial ℚ)) 𝔓 :=
    ⟨σu_ae, fun x => by
      simp only [𝔓, RingHom.mem_ker, eval0Biquad, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, σu_ae, AlgEquiv.coe_mk, Equiv.coe_fn_mk, Polynomial.eval_neg]
      constructor <;> intro h <;>
      · have h0 := congrArg Biquad.c0 h
        have h1 := congrArg Biquad.c1 h
        have h2 := congrArg Biquad.c2 h
        have h3 := congrArg Biquad.c3 h
        simp only [biquad_zero_c0, biquad_zero_c1, biquad_zero_c2, biquad_zero_c3] at h0 h1 h2 h3
        apply biquad_ext <;>
          simp only [biquad_zero_c0, biquad_zero_c1, biquad_zero_c2, biquad_zero_c3] <;> linarith⟩
  let σv : decompGroup (Polynomial ℚ) (Biquad (Polynomial ℚ)) 𝔓 :=
    ⟨σv_ae, fun x => by
      simp only [𝔓, RingHom.mem_ker, eval0Biquad, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, σv_ae, AlgEquiv.coe_mk, Equiv.coe_fn_mk, Polynomial.eval_neg]
      constructor <;> intro h <;>
      · have h0 := congrArg Biquad.c0 h
        have h1 := congrArg Biquad.c1 h
        have h2 := congrArg Biquad.c2 h
        have h3 := congrArg Biquad.c3 h
        simp only [biquad_zero_c0, biquad_zero_c1, biquad_zero_c2, biquad_zero_c3] at h0 h1 h2 h3
        apply biquad_ext <;>
          simp only [biquad_zero_c0, biquad_zero_c1, biquad_zero_c2, biquad_zero_c3] <;> linarith⟩
  have hchar : ∀ σ : decompGroup (Polynomial ℚ) (Biquad (Polynomial ℚ)) 𝔓,
      σ = 1 ∨ σ = σu ∨ σ = σv ∨ σ = σu * σv := by
    intro σ
    let u : Biquad (Polynomial ℚ) := ⟨0, 1, 0, 0⟩
    let v : Biquad (Polynomial ℚ) := ⟨0, 0, 1, 0⟩
    have hu2 : u * u = algebraMap (Polynomial ℚ) (Biquad (Polynomial ℚ)) 2 := by
      apply biquad_ext <;> simp [u, biquad_mul_c0, biquad_mul_c1, biquad_mul_c2, biquad_mul_c3, biquad_algebraMap, biquadC]
    have hv2 : v * v = algebraMap (Polynomial ℚ) (Biquad (Polynomial ℚ)) 3 := by
      apply biquad_ext <;> simp [v, biquad_mul_c0, biquad_mul_c1, biquad_mul_c2, biquad_mul_c3, biquad_algebraMap, biquadC]
    have hsu2 : σ.1 u * σ.1 u = u * u := by
      rw [← map_mul, hu2, σ.1.commutes]
    have hsv2 : σ.1 v * σ.1 v = v * v := by
      rw [← map_mul, hv2, σ.1.commutes]
    have hsu : σ.1 u = u ∨ σ.1 u = -u := by
      have h0 : (σ.1 u - u) * (σ.1 u + u) = 0 := by
        calc (σ.1 u - u) * (σ.1 u + u) = σ.1 u * σ.1 u - u * u := by ring
          _ = 0 := sub_eq_zero.mpr hsu2
      rcases mul_eq_zero.mp h0 with h | h
      · left; exact sub_eq_zero.mp h
      · right; exact eq_neg_of_add_eq_zero_left h
    have hsv : σ.1 v = v ∨ σ.1 v = -v := by
      have h0 : (σ.1 v - v) * (σ.1 v + v) = 0 := by
        calc (σ.1 v - v) * (σ.1 v + v) = σ.1 v * σ.1 v - v * v := by ring
          _ = 0 := sub_eq_zero.mpr hsv2
      rcases mul_eq_zero.mp h0 with h | h
      · left; exact sub_eq_zero.mp h
      · right; exact eq_neg_of_add_eq_zero_left h
    have hdecomp : ∀ x : Biquad (Polynomial ℚ),
        x = algebraMap _ _ x.c0 + algebraMap _ _ x.c1 * u +
          algebraMap _ _ x.c2 * v + algebraMap _ _ x.c3 * (u * v) := by
      intro x
      apply biquad_ext <;> simp [u, v, biquad_add_c0, biquad_add_c1, biquad_add_c2, biquad_add_c3, biquad_mul_c0, biquad_mul_c1, biquad_mul_c2, biquad_mul_c3, biquad_algebraMap, biquadC]
    rcases hsu with hsu | hsu <;> rcases hsv with hsv | hsv
    · left; apply Subtype.ext; ext x
      conv_lhs => rw [hdecomp x]
      simp only [map_add, map_mul, AlgEquiv.commutes, hsu, hsv]
      exact (hdecomp x).symm
    · right; right; left; apply Subtype.ext; ext x
      conv_lhs => rw [hdecomp x]
      simp only [map_add, map_mul, AlgEquiv.commutes, hsu, hsv]
      apply biquad_ext <;> simp [u, v, σv, σv_ae, biquad_add_c0, biquad_add_c1, biquad_add_c2, biquad_add_c3, biquad_mul_c0, biquad_mul_c1, biquad_mul_c2, biquad_mul_c3, biquad_neg_c0, biquad_neg_c1, biquad_neg_c2, biquad_neg_c3, biquad_algebraMap, biquadC]
    · right; left; apply Subtype.ext; ext x
      conv_lhs => rw [hdecomp x]
      simp only [map_add, map_mul, AlgEquiv.commutes, hsu, hsv]
      apply biquad_ext <;> simp [u, v, σu, σu_ae, biquad_add_c0, biquad_add_c1, biquad_add_c2, biquad_add_c3, biquad_mul_c0, biquad_mul_c1, biquad_mul_c2, biquad_mul_c3, biquad_neg_c0, biquad_neg_c1, biquad_neg_c2, biquad_neg_c3, biquad_algebraMap, biquadC]
    · right; right; right; apply Subtype.ext; ext x
      conv_lhs => rw [hdecomp x]
      simp only [map_add, map_mul, AlgEquiv.commutes, hsu, hsv]
      apply biquad_ext <;> simp [u, v, σu, σu_ae, σv, σv_ae, biquad_add_c0, biquad_add_c1, biquad_add_c2, biquad_add_c3, biquad_mul_c0, biquad_mul_c1, biquad_mul_c2, biquad_mul_c3, biquad_neg_c0, biquad_neg_c1, biquad_neg_c2, biquad_neg_c3, biquad_algebraMap, biquadC]
  have hsq : ∀ σ : decompGroup (Polynomial ℚ) (Biquad (Polynomial ℚ)) 𝔓, σ * σ = 1 := by
    intro σ
    rcases hchar σ with rfl | rfl | rfl | rfl
    · simp
    · apply Subtype.ext; ext x; apply biquad_ext <;> simp [σu, σu_ae]
    · apply Subtype.ext; ext x; apply biquad_ext <;> simp [σv, σv_ae]
    · apply Subtype.ext; ext x; apply biquad_ext <;> simp [σu, σu_ae, σv, σv_ae]
  have hpres : ∀ σ : decompGroup (Polynomial ℚ) (Biquad (Polynomial ℚ)) 𝔓,
      ∀ α ∈ roots, σ.1 α ∈ roots := by
    intro σ α hα
    simp only [roots, Finset.mem_insert, Finset.mem_singleton] at hα ⊢
    rcases hchar σ with rfl | rfl | rfl | rfl <;> rcases hα with rfl | rfl | rfl | rfl
    all_goals simp [σu, σu_ae, σv, σv_ae, r1, r2, r3, r4]
  have htrans : ∀ α ∈ roots, ∀ β ∈ roots,
      ∃ σ : decompGroup (Polynomial ℚ) (Biquad (Polynomial ℚ)) 𝔓, σ.1 α = β := by
    intro α hα β hβ
    simp only [roots, Finset.mem_insert, Finset.mem_singleton] at hα hβ
    rcases hα with rfl | rfl | rfl | rfl <;> rcases hβ with rfl | rfl | rfl | rfl
    · exact ⟨1, rfl⟩
    · exact ⟨σv, biquad_ext rfl rfl (by simp [σv, σv_ae, r1, r2]) rfl⟩
    · exact ⟨σu, biquad_ext rfl (by simp [σu, σu_ae, r1, r3]) rfl rfl⟩
    · exact ⟨σu * σv, biquad_ext rfl (by simp [σu, σu_ae, σv, σv_ae, r1, r4])
        (by simp [σu, σu_ae, σv, σv_ae, r1, r4]) rfl⟩
    · exact ⟨σv, biquad_ext rfl rfl (by simp [σv, σv_ae, r1, r2]) rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨σu * σv, biquad_ext rfl (by simp [σu, σu_ae, σv, σv_ae, r2, r3])
        (by simp [σu, σu_ae, σv, σv_ae, r2, r3]) rfl⟩
    · exact ⟨σu, biquad_ext rfl (by simp [σu, σu_ae, r2, r4]) rfl rfl⟩
    · exact ⟨σu, biquad_ext rfl (by simp [σu, σu_ae, r1, r3]) rfl rfl⟩
    · exact ⟨σu * σv, biquad_ext rfl (by simp [σu, σu_ae, σv, σv_ae, r2, r3])
        (by simp [σu, σu_ae, σv, σv_ae, r2, r3]) rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨σv, biquad_ext rfl rfl (by simp [σv, σv_ae, r3, r4]) rfl⟩
    · exact ⟨σu * σv, biquad_ext rfl (by simp [σu, σu_ae, σv, σv_ae, r1, r4])
        (by simp [σu, σu_ae, σv, σv_ae, r1, r4]) rfl⟩
    · exact ⟨σu, biquad_ext rfl (by simp [σu, σu_ae, r2, r4]) rfl rfl⟩
    · exact ⟨σv, biquad_ext rfl rfl (by simp [σv, σv_ae, r3, r4]) rfl⟩
    · exact ⟨1, rfl⟩
  have hnotcyc : ¬ IsCyclic (decompGroup (Polynomial ℚ) (Biquad (Polynomial ℚ)) 𝔓) := by
    rintro ⟨⟨g, hg⟩⟩
    have hgpow : ∀ k : ℤ, g ^ k = 1 ∨ g ^ k = g := by
      intro k
      have hsqg : g ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact hsq g
      have h2 : (2 : ℤ) * (k / 2) + k % 2 = k := Int.mul_ediv_add_emod k 2
      rw [← h2, zpow_add, zpow_mul, hsqg, one_zpow, one_mul]
      have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · left; rw [h0, zpow_zero]
      · right; rw [h1, zpow_one]
    have hσu_ne1 : σu ≠ 1 := by
      intro h
      have h1 := congrArg (fun τ : decompGroup (Polynomial ℚ) (Biquad (Polynomial ℚ)) 𝔓 =>
        (τ.1 r1).c1.eval 0) h
      norm_num [σu, σu_ae, r1] at h1
    have hσv_ne1 : σv ≠ 1 := by
      intro h
      have h1 := congrArg (fun τ : decompGroup (Polynomial ℚ) (Biquad (Polynomial ℚ)) 𝔓 =>
        (τ.1 r1).c2.eval 0) h
      norm_num [σv, σv_ae, r1] at h1
    have hσu_nev : σu ≠ σv := by
      intro h
      have h1 := congrArg (fun τ : decompGroup (Polynomial ℚ) (Biquad (Polynomial ℚ)) 𝔓 =>
        (τ.1 r1).c1.eval 0) h
      norm_num [σu, σu_ae, σv, σv_ae, r1] at h1
    obtain ⟨ku, hku⟩ := hg σu
    obtain ⟨kv, hkv⟩ := hg σv
    dsimp only at hku hkv
    have hgu : g = σu := by
      rcases hgpow ku with h0 | h1
      · exact absurd (h0.symm.trans hku).symm hσu_ne1
      · exact h1.symm.trans hku
    have hgv : g = σv := by
      rcases hgpow kv with h0 | h1
      · exact absurd (h0.symm.trans hkv).symm hσv_ne1
      · exact h1.symm.trans hkv
    exact hσu_nev (hgu.symm.trans hgv)
  refine ⟨Biquad (Polynomial ℚ), inferInstance, inferInstance, inferInstance, 𝔓, inferInstance,
    roots, hcomap, hcard, hroots_eq, hinj, hpres, htrans, hsq, hnotcyc, ?_⟩
  intro σ ⟨α, _, hne⟩
  have h1 : σ.1 (σ.1 α) = α := by
    have := congrArg (fun τ : decompGroup (Polynomial ℚ) (Biquad (Polynomial ℚ)) 𝔓 => τ.1 α)
      (hsq σ)
    exact this
  exact hne h1

private lemma part5 (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    (𝔓 : Ideal S) [𝔓.IsMaximal] [Finite (inertiaGroup R S 𝔓)]
    (χ : inertiaGroup R S 𝔓 →* (S ⧸ 𝔓)ˣ) (hχ : Function.Injective χ) :
    IsCyclic (inertiaGroup R S 𝔓) := by
  have : Field (S ⧸ 𝔓) := Ideal.Quotient.field 𝔓
  exact isCyclic_of_injective_ringHom ((Units.coeHom (S ⧸ 𝔓)).comp χ)
    (Units.val_injective.comp hχ)

private lemma part6 (I α : Type) [Group I] [Finite I] [MulAction I α]
    (τ : I) (hgen : ∀ g : I, ∃ k : ℤ, τ ^ k = g)
    (m : ℕ) (d e : Fin m → ℕ)
    (B : (i : Fin m) → Fin (d i) → Finset α)
    (hd : ∀ i, 1 ≤ d i) (he : ∀ i, 1 ≤ e i)
    (hcard : ∀ i j, (B i j).card = e i)
    (hpres : ∀ i j, ∀ g : I, ∀ x ∈ B i j, g • x ∈ B i j)
    (htrans : ∀ i j, ∀ x ∈ B i j, ∀ y ∈ B i j, ∃ g : I, g • x = y)
    (hfaith : ∀ g : I, (∀ i j, ∀ x ∈ B i j, g • x = x) → g = 1) :
    (∀ i j, IsSingleCycle (e i) τ (B i j)) ∧
    Nat.card I = Finset.univ.lcm e := by
  have hcyc : ∀ i j, IsSingleCycle (e i) τ (B i j) := fun i j =>
    hcard i j ▸ part3 I α τ hgen (B i j) (hpres i j) (htrans i j)
  refine ⟨hcyc, ?_⟩
  let L := Finset.univ.lcm e
  have hord_eq : Nat.card I = orderOf τ := by
    rw [← orderOf_eq_card_of_forall_mem_zpowers]
    intro g
    obtain ⟨k, rfl⟩ := hgen g
    exact ⟨k, rfl⟩
  rw [hord_eq]
  have hdvd1 : orderOf τ ∣ L := by
    rw [orderOf_dvd_iff_pow_eq_one]
    apply hfaith
    intro i j x hx
    have heL : e i ∣ L := Finset.dvd_lcm (Finset.mem_univ i)
    obtain ⟨q, hq⟩ := heL
    rw [hq, pow_mul]
    clear hq
    induction q with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_smul, ih, (hcyc i j).2.1 x hx]
  have hdvd2 : L ∣ orderOf τ := by
    apply Finset.lcm_dvd
    intro i _
    let j0 : Fin (d i) := ⟨0, hd i⟩
    have hne : (B i j0).Nonempty := Finset.card_pos.mp (by rw [hcard]; exact he i)
    obtain ⟨x, hx⟩ := hne
    have hfix : (τ ^ orderOf τ) • x = x := by rw [pow_orderOf_eq_one, one_smul]
    have hmod : (τ ^ (orderOf τ % e i)) • x = x := by
      have hm := zpow_smul_mod τ x (e i) (he i) ((hcyc i j0).2.1 x hx) (orderOf τ : ℤ)
      rw [zpow_natCast] at hm
      have hcast : ((orderOf τ : ℤ) % (e i : ℤ)).toNat = orderOf τ % e i := by
        rw [← Int.natCast_emod, Int.toNat_natCast]
      rw [hcast] at hm
      exact hm.symm.trans hfix
    have hlt : orderOf τ % e i < e i := Nat.mod_lt _ (he i)
    by_contra hndvd
    have hpos : 0 < orderOf τ % e i := Nat.pos_of_ne_zero (fun h => hndvd (Nat.dvd_of_mod_eq_zero h))
    exact (hcyc i j0).2.2.1 x hx (orderOf τ % e i) hpos hlt hmod
  exact Nat.dvd_antisymm hdvd1 hdvd2

private lemma part7 (k : Type) [Field k] (e : ℕ) (ζ : k)
    (he : 1 ≤ e) (hζe : ζ ^ e = 1) (hζprim : ∀ t : ℕ, 0 < t → t < e → ζ ^ t ≠ 1) :
    ∃ (S : Type) (_ : CommRing S) (_ : IsDomain S) (_ : Algebra (Polynomial k) S)
      (𝔓 : Ideal S) (_ : 𝔓.IsMaximal) (roots : Finset S)
      (τ : inertiaGroup (Polynomial k) S 𝔓),
      Ideal.comap (algebraMap (Polynomial k) S) 𝔓 = Ideal.span {Polynomial.X} ∧
      roots.card = e ∧
      (∀ α ∈ roots, Polynomial.aeval α
        (Polynomial.X ^ e - Polynomial.C (Polynomial.X : Polynomial k)) = 0) ∧
      (∀ x ∈ roots, (τ.1.1 ^ e) x = x) ∧
      (∀ x ∈ roots, ∀ t : ℕ, 0 < t → t < e → (τ.1.1 ^ t) x ≠ x) ∧
      (∀ x ∈ roots, ∀ y ∈ roots, ∃ t : ℕ, t < e ∧ (τ.1.1 ^ t) x = y) := by
  classical
  let : Algebra (Polynomial k) (Polynomial k) :=
    RingHom.toAlgebra (Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ e))
  let 𝔓 : Ideal (Polynomial k) := Ideal.span {Polynomial.X}
  have h𝔓max : 𝔓.IsMaximal := by
    have hker : RingHom.ker (Polynomial.evalRingHom (0 : k)) = 𝔓 := by
      ext p
      simp only [RingHom.mem_ker, Polynomial.coe_evalRingHom, 𝔓, Ideal.mem_span_singleton]
      constructor
      · intro h
        have hdvd := Polynomial.dvd_iff_isRoot.mpr h
        simpa using hdvd
      · rintro ⟨q, rfl⟩; simp
    rw [← hker]
    exact RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨Polynomial.C c, by simp⟩)
  have hcomap : Ideal.comap (algebraMap (Polynomial k) (Polynomial k)) 𝔓 =
      Ideal.span {Polynomial.X} := by
    ext p
    simp only [Ideal.mem_comap, 𝔓, Ideal.mem_span_singleton]
    have heval0 : (algebraMap (Polynomial k) (Polynomial k) p).eval 0 = p.eval 0 := by
      change (Polynomial.eval₂ Polynomial.C (Polynomial.X ^ e) p).eval 0 = p.eval 0
      induction p using Polynomial.induction_on' with
      | add p1 p2 h1 h2 => simp [Polynomial.eval₂_add, Polynomial.eval_add, h1, h2]
      | monomial n c =>
        simp only [Polynomial.eval₂_monomial, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_monomial]
        cases n with
        | zero => simp
        | succ m =>
          rw [zero_pow (by omega : e ≠ 0), zero_pow (Nat.succ_ne_zero m)]
    constructor
    · rintro ⟨q, hq⟩
      have h0 : p.eval 0 = 0 := by
        rw [← heval0, hq, Polynomial.eval_mul, Polynomial.eval_X, zero_mul]
      simpa using Polynomial.dvd_iff_isRoot.mpr h0
    · rintro ⟨q, rfl⟩
      have h0 : (algebraMap (Polynomial k) (Polynomial k) (Polynomial.X * q)).eval 0 = 0 := by
        rw [heval0]; simp
      simpa using Polynomial.dvd_iff_isRoot.mpr h0
  have hζne0 : ζ ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega : e ≠ 0)] at hζe
    exact zero_ne_one hζe
  let τ_hom : Polynomial k →+* Polynomial k :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.C ζ * Polynomial.X)
  let τ_inv : Polynomial k →+* Polynomial k :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.C ζ⁻¹ * Polynomial.X)
  have hτ_comp : ∀ (a b : k) (p : Polynomial k),
      Polynomial.eval₂RingHom Polynomial.C (Polynomial.C a * Polynomial.X)
        (Polynomial.eval₂RingHom Polynomial.C (Polynomial.C b * Polynomial.X) p) =
      Polynomial.eval₂RingHom Polynomial.C (Polynomial.C (a * b) * Polynomial.X) p := by
    intro a b p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add]
      rw [hp, hq]
    | monomial n c =>
      simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, Polynomial.eval₂_mul,
        Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X, mul_pow]
      have h1 : Polynomial.C c * (Polynomial.C b ^ n * (Polynomial.C a ^ n * Polynomial.X ^ n)) =
          (Polynomial.C c * Polynomial.C b ^ n * Polynomial.C a ^ n) * Polynomial.X ^ n := by ring
      have h2 : Polynomial.C c * (Polynomial.C (a * b) ^ n * Polynomial.X ^ n) =
          (Polynomial.C c * Polynomial.C (a * b) ^ n) * Polynomial.X ^ n := by ring
      rw [h1, h2]
      congr 1
      simp only [← map_pow, ← map_mul]
      congr 1
      ring
  let τ_ae : Polynomial k ≃ₐ[Polynomial k] Polynomial k :=
    { toFun := τ_hom
      invFun := τ_inv
      left_inv := fun p => by
        change Polynomial.eval₂RingHom Polynomial.C (Polynomial.C ζ⁻¹ * Polynomial.X)
          (Polynomial.eval₂RingHom Polynomial.C (Polynomial.C ζ * Polynomial.X) p) = p
        rw [hτ_comp, inv_mul_cancel₀ hζne0, map_one, one_mul]
        exact Polynomial.eval₂_C_X
      right_inv := fun p => by
        change Polynomial.eval₂RingHom Polynomial.C (Polynomial.C ζ * Polynomial.X)
          (Polynomial.eval₂RingHom Polynomial.C (Polynomial.C ζ⁻¹ * Polynomial.X) p) = p
        rw [hτ_comp, mul_inv_cancel₀ hζne0, map_one, one_mul]
        exact Polynomial.eval₂_C_X
      map_mul' := τ_hom.map_mul
      map_add' := τ_hom.map_add
      commutes' := fun p => by
        change τ_hom (Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ e) p) =
          Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ e) p
        induction p using Polynomial.induction_on' with
        | add p1 p2 h1 h2 =>
          simp only [map_add]
          rw [h1, h2]
        | monomial n c =>
          simp only [τ_hom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
            Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X,
            mul_pow, ← map_pow, hζe, map_one, one_mul] }
  have hτ_eval0 : ∀ p : Polynomial k, (τ_ae p).eval 0 = p.eval 0 := by
    intro p
    change (Polynomial.eval₂ Polynomial.C (Polynomial.C ζ * Polynomial.X) p).eval 0 = p.eval 0
    induction p using Polynomial.induction_on' with
    | add p1 p2 h1 h2 => simp [Polynomial.eval₂_add, Polynomial.eval_add, h1, h2]
    | monomial n c =>
      simp only [Polynomial.eval₂_monomial, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_monomial]
      cases n with
      | zero => simp
      | succ m =>
        rw [mul_zero, zero_pow (Nat.succ_ne_zero m)]
  let τD : decompGroup (Polynomial k) (Polynomial k) 𝔓 :=
    ⟨τ_ae, fun p => by
      simp only [𝔓, Ideal.mem_span_singleton]
      constructor
      · rintro ⟨q, rfl⟩
        have h0 : (τ_ae (Polynomial.X * q)).eval 0 = 0 := by rw [hτ_eval0]; simp
        simpa using Polynomial.dvd_iff_isRoot.mpr h0
      · rintro ⟨q, hq⟩
        have h0 : p.eval 0 = 0 := by rw [← hτ_eval0, hq]; simp
        simpa using Polynomial.dvd_iff_isRoot.mpr h0⟩
  let τ : inertiaGroup (Polynomial k) (Polynomial k) 𝔓 :=
    ⟨τD, fun p => by
      change τ_ae p - p ∈ 𝔓
      simp only [𝔓, Ideal.mem_span_singleton]
      have h0 : (τ_ae p - p).eval 0 = 0 := by rw [Polynomial.eval_sub, hτ_eval0, sub_self]
      simpa using Polynomial.dvd_iff_isRoot.mpr h0⟩
  let roots : Finset (Polynomial k) :=
    Finset.univ.image (fun j : Fin e => Polynomial.C (ζ ^ j.val) * Polynomial.X)
  have hroots_inj : Function.Injective (fun j : Fin e => Polynomial.C (ζ ^ j.val) * Polynomial.X) := by
    intro a b hab
    have hc := congrArg (fun p : Polynomial k => p.coeff 1) hab
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one] at hc
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have h1 : ζ ^ (b.val - a.val) = 1 := by
        apply mul_left_cancel₀ (pow_ne_zero a.val hζne0)
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt), mul_one, hc]
      exact hζprim (b.val - a.val) (by omega) (by omega) h1
    · have h1 : ζ ^ (a.val - b.val) = 1 := by
        apply mul_left_cancel₀ (pow_ne_zero b.val hζne0)
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt), mul_one, ← hc]
      exact hζprim (a.val - b.val) (by omega) (by omega) h1
  have hcard : roots.card = e := by
    rw [Finset.card_image_of_injective _ hroots_inj]
    simp
  have hpow : ∀ (t : ℕ) (c : k), (τ.1.1 ^ t) (Polynomial.C c * Polynomial.X) =
      Polynomial.C (ζ ^ t * c) * Polynomial.X := by
    intro t c
    induction t with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih]
      change Polynomial.eval₂RingHom Polynomial.C (Polynomial.C ζ * Polynomial.X)
        (Polynomial.C (ζ ^ n * c) * Polynomial.X) = _
      simp only [Polynomial.coe_eval₂RingHom, map_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X, pow_succ']
      ring
  refine ⟨Polynomial k, inferInstance, inferInstance, inferInstance, 𝔓, h𝔓max, roots, τ,
    hcomap, hcard, ?_, ?_, ?_, ?_⟩
  · intro α hα
    simp only [roots, Finset.mem_image, Finset.mem_univ, true_and] at hα
    obtain ⟨j, rfl⟩ := hα
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, mul_pow, ← map_pow]
    have hje : (ζ ^ j.val) ^ e = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζe, one_pow]
    rw [hje, map_one, one_mul]
    change Polynomial.X ^ e - Polynomial.eval₂ Polynomial.C (Polynomial.X ^ e) Polynomial.X = 0
    simp
  · intro x hx
    simp only [roots, Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨j, rfl⟩ := hx
    rw [hpow, hζe, one_mul]
  · intro x hx t ht0 hte
    simp only [roots, Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨j, rfl⟩ := hx
    rw [hpow]
    intro heq
    have hc := congrArg (fun p : Polynomial k => p.coeff 1) heq
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one] at hc
    have h1 : ζ ^ t = 1 := by
      apply mul_right_cancel₀ (pow_ne_zero j.val hζne0)
      rw [one_mul]
      exact hc
    exact hζprim t ht0 hte h1
  · intro x hx y hy
    simp only [roots, Finset.mem_image, Finset.mem_univ, true_and] at hx hy
    obtain ⟨jx, rfl⟩ := hx
    obtain ⟨jy, rfl⟩ := hy
    let t := (jy.val + e - jx.val) % e
    refine ⟨t, Nat.mod_lt _ (by omega), ?_⟩
    rw [hpow]
    congr 2
    have hsum : (t + jx.val) % e = jy.val := by
      have h1 : (jy.val + e - jx.val + jx.val) % e = jy.val := by
        rw [Nat.sub_add_cancel (by omega : jx.val ≤ jy.val + e), Nat.add_mod_right,
          Nat.mod_eq_of_lt jy.isLt]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      exact h1
    rw [← pow_add, ← Nat.div_add_mod (t + jx.val) e, pow_add, pow_mul, hζe, one_pow, one_mul, hsum]

private theorem main_proved : type_of% @OMA.S_mo_262804.main :=
  ⟨part1, part2, part3, part4, part5, part6, part7⟩

end

end OMA.P_mo_262804

theorem OMA.solution : type_of% @OMA.S_mo_262804.main :=
  OMA.P_mo_262804.main_proved
