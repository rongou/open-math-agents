import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R4_H2_R1_H2_R1

-- Proof of CollatzConjecture.collatz_conjecture.R3.H2.R1.H3.R4.H2.R1.H2.R1.H1
-- (Universal 3-adic Non-Periodic Seed Lift: Mazur RepunitResidues + SyrPeriodicFiber)
-- Credit: @Twalways

/-!
# Proof of Universal 3-adic Non-Periodic Seed Lift

For every `b % 6 = 5`, floor `B`, conductor `q`, and target residue `y`:
1. **Repunit residue surjectivity (`4^v` mod `3^(q+1)`)**: using lifting-the-exponent
   (`padicValNat.pow_sub_pow`), `v ↦ ((4^v * (2*b) - 1) / 3 : ZMod (3^q))` is injective on every
   block `[a0, a0 + 3^q)`, hence surjective onto `ZMod (3^q)`.
2. **Two distinct candidates in the same 3-adic class**: applying surjectivity on `[a0, a0 + 3^q)`
   and `[a0 + 3^q, a0 + 2 * 3^q)` (with `a0 = B + 2`) produces `B < M1 < M2` both odd, both
   satisfying `3 * Mi + 1 = 2 ^ (1 + 2 * vi) * b` and `Mi % 3^q = y % 3^q`.
3. **Syracuse periodic fiber uniqueness**: any non-empty 3-adic cycle `3^|u| * M + off(u) = 2^(∑ u) * M`
   implies `accStep^[|u|] M = M`. Since `accStep M1 = b = accStep M2` and `M1 ≠ M2`, at most one of
   `M1, M2` can be Syracuse-periodic.
-/

open CollatzConjecture

private def oddPart : ℕ → ℕ
  | 0 => 0
  | n + 1 => if (n + 1) % 2 = 0 then oddPart ((n + 1) / 2) else n + 1

private def accStep (x : ℕ) : ℕ := oddPart (3 * x + 1)

private def affPair (u : List ℕ) : ℕ × ℕ :=
  u.foldr (fun e (p : ℕ × ℕ) => (3 * p.1, p.1 + 2 ^ e * p.2)) (1, 0)

private lemma affPair_fst (u : List ℕ) : (affPair u).1 = 3 ^ u.length := by
  induction u with
  | nil => rfl
  | cons e es ih =>
    simp only [affPair, List.foldr_cons, List.length_cons, pow_succ']
    exact congrArg (3 * ·) ih

private lemma oddPart_of_odd {y : ℕ} (hy : y % 2 = 1) : oddPart y = y := by
  cases y with
  | zero => omega
  | succ n =>
    conv_lhs => unfold oddPart
    have hne : (n + 1) % 2 ≠ 0 := by omega
    simp [hne]

private lemma oddPart_two_pow_mul : ∀ e y : ℕ, y % 2 = 1 → oddPart (2 ^ e * y) = y
  | 0, y, hy => by simpa using oddPart_of_odd hy
  | e + 1, y, hy => by
    have hpos : 0 < 2 ^ (e + 1) * y := Nat.mul_pos (by positivity) (by omega)
    have hev : (2 ^ (e + 1) * y) % 2 = 0 := by rw [pow_succ', mul_assoc]; omega
    have hdiv : (2 ^ (e + 1) * y) / 2 = 2 ^ e * y := by rw [pow_succ', mul_assoc]; omega
    cases h : 2 ^ (e + 1) * y with
    | zero => omega
    | succ n =>
      conv_lhs => unfold oddPart
      rw [← h, if_pos hev, hdiv]
      exact oddPart_two_pow_mul e y hy

private lemma accStep_of_eq {x y e : ℕ} (hy : y % 2 = 1) (heq : 3 * x + 1 = 2 ^ e * y) :
    accStep x = y := by
  unfold accStep
  rw [heq]
  exact oddPart_two_pow_mul e y hy

private lemma affine_implies_accStep_iterate (u : List ℕ) :
    ∀ m M : ℕ, M % 2 = 1 → (∀ e ∈ u, 1 ≤ e) →
      3 ^ u.length * m + (affPair u).2 = 2 ^ u.sum * M →
      m % 2 = 1 ∧ accStep^[u.length] m = M := by
  induction u with
  | nil =>
    intro m M hModd _ heq
    simp only [affPair, List.foldr_nil, List.length_nil, List.sum_nil, pow_zero, one_mul,
      add_zero] at heq
    subst heq
    exact ⟨hModd, rfl⟩
  | cons e es ih =>
    intro m M hModd hall heq
    have he1 : 1 ≤ e := hall e (List.mem_cons_self)
    have hes : ∀ a ∈ es, 1 ≤ a := fun a ha => hall a (List.mem_cons_of_mem e ha)
    have hstep_eq : (affPair (e :: es)).2 = 3 ^ es.length + 2 ^ e * (affPair es).2 := by
      simp only [affPair, List.foldr_cons]
      rw [show (es.foldr (fun e (p : ℕ × ℕ) => (3 * p.1, p.1 + 2 ^ e * p.2)) (1, 0)).1 = 3 ^ es.length
        from affPair_fst es]
    rw [hstep_eq, List.length_cons, List.sum_cons, pow_succ', pow_add] at heq
    have hrewrite : 3 ^ es.length * (3 * m + 1) + 2 ^ e * (affPair es).2 =
        2 ^ e * (2 ^ es.sum * M) := by
      linarith only [heq]
    have hdvd_mul : 2 ^ e ∣ 3 ^ es.length * (3 * m + 1) := by
      have hsub : 3 ^ es.length * (3 * m + 1) = 2 ^ e * (2 ^ es.sum * M) - 2 ^ e * (affPair es).2 := by
        omega
      rw [hsub, ← Nat.mul_sub_left_distrib]
      exact dvd_mul_right _ _
    have hcop : Nat.Coprime (2 ^ e) (3 ^ es.length) :=
      (show Nat.Coprime 2 3 by decide).pow e es.length
    have hdvd : 2 ^ e ∣ (3 * m + 1) := hcop.dvd_of_dvd_mul_left hdvd_mul
    have hmodd : m % 2 = 1 := by
      have h2d : 2 ∣ (3 * m + 1) := dvd_trans (dvd_pow_self 2 (by omega)) hdvd
      omega
    set m1 : ℕ := (3 * m + 1) / 2 ^ e
    have hm1_eq : 3 * m + 1 = 2 ^ e * m1 := (Nat.mul_div_cancel' hdvd).symm
    have hnext : 3 ^ es.length * m1 + (affPair es).2 = 2 ^ es.sum * M := by
      have hmul : 2 ^ e * (3 ^ es.length * m1 + (affPair es).2) = 2 ^ e * (2 ^ es.sum * M) := by
        calc 2 ^ e * (3 ^ es.length * m1 + (affPair es).2)
            = 3 ^ es.length * (2 ^ e * m1) + 2 ^ e * (affPair es).2 := by ring
          _ = 3 ^ es.length * (3 * m + 1) + 2 ^ e * (affPair es).2 := by rw [← hm1_eq]
          _ = 2 ^ e * (2 ^ es.sum * M) := hrewrite
      exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul
    obtain ⟨hm1_odd, hiter⟩ := ih m1 M hModd hes hnext
    refine ⟨hmodd, ?_⟩
    rw [List.length_cons, Function.iterate_succ_apply, accStep_of_eq hm1_odd hm1_eq, hiter]

private lemma syrPeriodic_eq_of_accStep_eq {M1 M2 : ℕ}
    (h1 : ∃ j, 1 ≤ j ∧ accStep^[j] M1 = M1)
    (h2 : ∃ j, 1 ≤ j ∧ accStep^[j] M2 = M2)
    (himg : accStep M1 = accStep M2) : M1 = M2 := by
  obtain ⟨j1, hj1, hper1⟩ := h1
  obtain ⟨j2, hj2, hper2⟩ := h2
  have hp1 : Function.IsPeriodicPt accStep (j1 * j2) M1 :=
    Function.IsPeriodicPt.mul_const hper1 j2
  have hp2 : Function.IsPeriodicPt accStep (j1 * j2) M2 := by
    rw [mul_comm]; exact Function.IsPeriodicPt.mul_const hper2 j1
  have hpos : 1 ≤ j1 * j2 := Nat.mul_pos hj1 hj2
  obtain ⟨n, hn⟩ : ∃ n, j1 * j2 = n + 1 := ⟨j1 * j2 - 1, by omega⟩
  rw [hn] at hp1 hp2
  rw [← hp1.eq, ← hp2.eq, Function.iterate_succ_apply, Function.iterate_succ_apply, himg]

private lemma not_pow_succ_dvd_four_pow_sub_one {q c : ℕ} (hc : 0 < c) (hcq : c < 3 ^ q) :
    ¬ (3 : ℤ) ^ (q + 1) ∣ 4 ^ c - 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro h
  have h1 : 1 < 4 ^ c := Nat.one_lt_pow hc.ne' (by norm_num)
  have hN : 3 ^ (q + 1) ∣ 4 ^ c - 1 := by
    exact_mod_cast (show ((3 ^ (q + 1) : ℕ) : ℤ) ∣ ((4 ^ c - 1 : ℕ) : ℤ) by
      push_cast [h1.le]
      exact h)
  have hval : padicValNat 3 (4 ^ c - 1 ^ c) = padicValNat 3 (4 - 1) + padicValNat 3 c :=
    padicValNat.pow_sub_pow (by decide) (by norm_num) (by norm_num) (by norm_num) hc.ne'
  norm_num at hval
  rw [padicValNat_dvd_iff_le (by omega), hval] at hN
  have hcv : 3 ^ q ∣ c := (pow_dvd_pow 3 (by omega)).trans pow_padicValNat_dvd
  exact absurd (Nat.le_of_dvd hc hcv) (by omega)

private lemma exists_four_pow_mul_sub_one_div_three_mod {c : ℕ} (hc1 : c % 3 = 1)
    (a0 q y : ℕ) :
    ∃ v : ℕ, a0 ≤ v ∧ v < a0 + 3 ^ q ∧ ((4 ^ v * c - 1) / 3) % 3 ^ q = y % 3 ^ q := by
  have hcz : (c : ℤ) ≡ 1 [ZMOD 3] := by
    rw [Int.ModEq]; omega
  obtain ⟨k, hk⟩ : (3 : ℤ) ∣ (c : ℤ) - 1 := hcz.symm.dvd
  have hcop3 : IsCoprime (3 : ℤ) (c : ℤ) := ⟨-k, 1, by linarith⟩
  have hmod1 : ∀ v : ℕ, (4 ^ v * c) % 3 = 1 := by
    intro v
    have h4 : 4 ^ v % 3 = 1 := by rw [Nat.pow_mod]; norm_num
    rw [Nat.mul_mod, h4, hc1]
  have hr : ∀ v : ℕ, 3 * (((4 : ℤ) ^ v * c - 1) / 3) = (4 : ℤ) ^ v * c - 1 := by
    intro v
    refine Int.mul_ediv_cancel' ?_
    have h4 : (3 : ℤ) ∣ (4 : ℤ) ^ v - 1 := by simpa using sub_dvd_pow_sub_pow (4 : ℤ) 1 v
    have : (4 : ℤ) ^ v * c - 1 = ((4 : ℤ) ^ v - 1) * c + ((c : ℤ) - 1) := by ring
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_left h4 _) ⟨k, hk⟩
  have key : ∀ v v', a0 ≤ v → v < v' → v' < a0 + 3 ^ q →
      ¬ (3 : ℤ) ^ q ∣ ((4 : ℤ) ^ v' * c - 1) / 3 - ((4 : ℤ) ^ v * c - 1) / 3 := by
    intro v v' hav hvv' hv' h
    have h3 := mul_dvd_mul_left (3 : ℤ) h
    rw [mul_sub, hr, hr, ← pow_succ'] at h3
    have he : (4 : ℤ) ^ v' * c - 1 - ((4 : ℤ) ^ v * c - 1) =
        (4 : ℤ) ^ v * c * ((4 : ℤ) ^ (v' - v) - 1) := by
      rw [show (4 : ℤ) ^ v' = (4 : ℤ) ^ v * (4 : ℤ) ^ (v' - v) by
        rw [← pow_add, Nat.add_sub_cancel' hvv'.le]]
      ring
    rw [he] at h3
    have hcop : IsCoprime ((3 : ℤ) ^ (q + 1)) ((4 : ℤ) ^ v * c) :=
      ((show IsCoprime (3 : ℤ) 4 from ⟨-1, 1, by norm_num⟩).pow_right.mul_right hcop3).pow_left
    exact not_pow_succ_dvd_four_pow_sub_one (q := q) (c := v' - v) (by omega) (by omega)
      (hcop.dvd_of_dvd_mul_left h3)
  let f : ∀ v ∈ Finset.Ico a0 (a0 + 3 ^ q), ZMod (3 ^ q) :=
    fun v _ => ((((4 : ℤ) ^ v * c - 1) / 3 : ℤ) : ZMod (3 ^ q))
  have hinj : ∀ v₁ v₂ h₁ h₂, f v₁ h₁ = f v₂ h₂ → v₁ = v₂ := by
    intro v₁ v₂ h₁ h₂ he
    simp only [f, Finset.mem_Ico] at h₁ h₂ he
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at he
    rcases lt_trichotomy v₁ v₂ with hlt | heq | hgt
    · exact absurd he (key _ _ h₁.1 hlt h₂.2)
    · exact heq
    · exact absurd (dvd_sub_comm.mp he) (key _ _ h₂.1 hgt h₁.2)
  obtain ⟨v, hv, hvy⟩ := Finset.surj_on_of_inj_on_of_card_le f
    (fun _ _ => Finset.mem_univ _) hinj (by simp) ((y : ℤ) : ZMod (3 ^ q)) (Finset.mem_univ _)
  rw [Finset.mem_Ico] at hv
  refine ⟨v, hv.1, hv.2, ?_⟩
  have hcast_eq : (((4 ^ v * c - 1) / 3 : ℕ) : ℤ) = ((4 : ℤ) ^ v * c - 1) / 3 := by
    set qn : ℕ := (4 ^ v * c - 1) / 3
    have hpos : 1 ≤ 4 ^ v * c := by
      have : 1 ≤ c := by omega
      exact Nat.mul_pos (by positivity) this
    have hn : 3 * qn = 4 ^ v * c - 1 := by
      have := hmod1 v; omega
    have h1 : (3 : ℤ) * (qn : ℤ) = (4 : ℤ) ^ v * c - 1 := by
      zify [hpos] at hn
      exact hn
    have h2 := hr v
    linarith
  dsimp only [f] at hvy
  rw [← hcast_eq] at hvy
  have hz : (((4 ^ v * c - 1) / 3 : ℕ) : ZMod (3 ^ q)) = (y : ZMod (3 ^ q)) := by
    simpa only [Int.cast_natCast] using hvy.symm
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp hz

theorem OMA.solution :
    OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R4_H2_R1_H2_R1.H1 := by
  classical
  intro b B q y hb5
  have hb_odd : b % 2 = 1 := by omega
  have hc1 : (2 * b) % 3 = 1 := by omega
  let a0 : ℕ := B + 2
  obtain ⟨v1, hv1_lo, hv1_hi, hv1_mod⟩ :=
    exists_four_pow_mul_sub_one_div_three_mod hc1 a0 q y
  obtain ⟨v2, hv2_lo, hv2_hi, hv2_mod⟩ :=
    exists_four_pow_mul_sub_one_div_three_mod hc1 (a0 + 3 ^ q) q y
  let M1 : ℕ := (4 ^ v1 * (2 * b) - 1) / 3
  let M2 : ℕ := (4 ^ v2 * (2 * b) - 1) / 3
  have hcand : ∀ v : ℕ, a0 ≤ v →
      let M := (4 ^ v * (2 * b) - 1) / 3
      B < M ∧ M % 2 = 1 ∧ 1 ≤ 1 + 2 * v ∧ 3 * M + 1 = 2 ^ (1 + 2 * v) * b ∧ accStep M = b := by
    intro v hv
    dsimp only
    have hpow : 4 ^ v * (2 * b) = 2 ^ (1 + 2 * v) * b := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, pow_add, pow_one]; ring
    have hmod : (4 ^ v * (2 * b)) % 3 = 1 := by
      have h4 : 4 ^ v % 3 = 1 := by rw [Nat.pow_mod]; norm_num
      rw [Nat.mul_mod, h4, hc1]
    have h3eq : 3 * ((4 ^ v * (2 * b) - 1) / 3) + 1 = 2 ^ (1 + 2 * v) * b := by
      rw [← hpow]; omega
    have h2dvd : 2 ∣ 2 ^ (1 + 2 * v) * b :=
      dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) b
    have hodd : ((4 ^ v * (2 * b) - 1) / 3) % 2 = 1 := by omega
    have hgtB : B < (4 ^ v * (2 * b) - 1) / 3 := by
      have h1 : v < 2 ^ v := Nat.lt_two_pow_self
      have h2 : 2 ^ v ≤ 4 ^ v := Nat.pow_le_pow_left (by omega) v
      have h3 : 5 ≤ b := by omega
      have h4 : 3 * ((4 ^ v * (2 * b) - 1) / 3) + 1 = 4 ^ v * (2 * b) := by rw [h3eq, ← hpow]
      have h5 : B + 2 < 4 ^ v := by omega
      nlinarith
    exact ⟨hgtB, hodd, by omega, h3eq, accStep_of_eq hb_odd h3eq⟩
  obtain ⟨hB1, hodd1, ha1, h3eq1, hacc1⟩ := hcand v1 hv1_lo
  obtain ⟨hB2, hodd2, ha2, h3eq2, hacc2⟩ := hcand v2 (by omega)
  have hM1_lt_M2 : M1 < M2 := by
    have hvlt : v1 < v2 := by omega
    have hpowlt : 2 ^ (1 + 2 * v1) * b < 2 ^ (1 + 2 * v2) * b :=
      Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by omega) (by omega)) (by omega)
    dsimp only [M1, M2]
    omega
  by_cases hnp1 : ∀ u : List ℕ, u ≠ [] → (∀ e ∈ u, 1 ≤ e) →
      3 ^ u.length * M1 + (affPair u).2 ≠ 2 ^ u.sum * M1
  · exact ⟨M1, 1 + 2 * v1, hB1, hodd1, ha1, h3eq1, hv1_mod, hnp1⟩
  · push Not at hnp1
    obtain ⟨u1, hu1_ne, hu1_pos, hu1_eq⟩ := hnp1
    have hper1 : ∃ j, 1 ≤ j ∧ accStep^[j] M1 = M1 :=
      ⟨u1.length, List.length_pos_iff.mpr hu1_ne,
        (affine_implies_accStep_iterate u1 M1 M1 hodd1 hu1_pos hu1_eq).2⟩
    refine ⟨M2, 1 + 2 * v2, hB2, hodd2, ha2, h3eq2, hv2_mod, ?_⟩
    intro u2 hu2_ne hu2_pos hu2_eq
    have hper2 : ∃ j, 1 ≤ j ∧ accStep^[j] M2 = M2 :=
      ⟨u2.length, List.length_pos_iff.mpr hu2_ne,
        (affine_implies_accStep_iterate u2 M2 M2 hodd2 hu2_pos hu2_eq).2⟩
    have heq := syrPeriodic_eq_of_accStep_eq hper1 hper2 (hacc1.trans hacc2.symm)
    omega
