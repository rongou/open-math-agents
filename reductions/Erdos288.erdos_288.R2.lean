import FormalConjectures.ErdosProblems.«288»

/-! A strict length inequality for disjoint harmonic intervals reduces the remaining
finiteness question to bounding the earlier right endpoint for strictly longer earlier
intervals. The overlap and finite-fibre bridge below is taken from @MBimrose's R5,
PR #133603 (parts A–C), crediting Nayak for the overlapping case, @ppleskov and
the Kürschák team for valuations, and Naitik Gupta for prime exclusion. -/
namespace OMA.R_Erdos288_erdos_288_R2
namespace Bridge
open scoped BigOperators

/-PART A: fibre bound and `sep_finite_of_bounded` -/

theorem den_eq_of_add_eq_int (q r : ℚ) (n : ℤ) (h : q + r = n) : q.den = r.den := by
  have hq : q = (n : ℚ) - r := by linarith
  rw [hq, sub_eq_add_neg, add_comm, Rat.add_intCast_den, Rat.den_neg_eq_den]

theorem den_eq_of_sol : ∀ a b c d N : ℕ, (1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
    (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
      = ((N : ℕ) : ℚ)) →
    (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹).den = (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹).den := by
  intro a b c d N h
  exact den_eq_of_add_eq_int _ _ N (by exact_mod_cast h.2.2.2.2)

/-- If `v_p(q) = -k` (k ≥ 0) then `v_p(den q) = k`. -/
lemma padicValNat_den_of_val {p : ℕ} [hp : Fact p.Prime] (q : ℚ) (k : ℕ)
    (hq : padicValRat p q = -(k : ℤ)) : padicValNat p q.den = k := by
  have hdef : padicValRat p q = padicValInt p q.num - padicValNat p q.den := rfl
  rw [hdef] at hq
  have hnum : padicValInt p q.num = 0 := by
    by_contra hne
    have h1 : 0 < padicValInt p q.num := Nat.pos_of_ne_zero hne
    have hden : 0 < padicValNat p q.den := by omega
    have hd1 : p ∣ q.num.natAbs := dvd_of_one_le_padicValNat (p := p) (n := q.num.natAbs) h1
    have hd2 : p ∣ q.den := dvd_of_one_le_padicValNat hden
    have hcop := q.reduced
    have : p ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd hd1 hd2
    rw [hcop] at this
    exact hp.out.one_lt.ne' (Nat.dvd_one.mp this)
  rw [hnum] at hq
  omega

/-- Write `y = 2^(v₂ y) * m` with `m` odd. -/
lemma two_adic_decomp (y : ℕ) (hy : y ≠ 0) :
    ∃ m, y = 2 ^ padicValNat 2 y * m ∧ ¬ 2 ∣ m := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨m, hm⟩ := (pow_padicValNat_dvd : 2 ^ padicValNat 2 y ∣ y)
  refine ⟨m, hm, ?_⟩
  rintro ⟨r, rfl⟩
  apply pow_succ_padicValNat_not_dvd (p := 2) hy
  exact ⟨r, by conv_lhs => rw [hm]
               ring⟩

/-- In an interval of positive integers, the element of maximal 2-adic valuation is unique. -/
lemma two_adic_max_unique (c d y z : ℕ) (hc : 1 ≤ c) (hy : y ∈ Finset.Icc c d)
    (hz : z ∈ Finset.Icc c d) (hyz : padicValNat 2 y = padicValNat 2 z)
    (hmax : ∀ w ∈ Finset.Icc c d, padicValNat 2 w ≤ padicValNat 2 y) : y = z := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Finset.mem_Icc] at hy hz
  have hy0 : y ≠ 0 := by omega
  have hz0 : z ≠ 0 := by omega
  obtain ⟨m, hm, hmo⟩ := two_adic_decomp y hy0
  obtain ⟨n, hn, hno⟩ := two_adic_decomp z hz0
  set k := padicValNat 2 y with hk
  rw [← hyz] at hn
  have hpos : 0 < 2 ^ k := by positivity
  have key : ∀ m n : ℕ, ¬ 2 ∣ m → ¬ 2 ∣ n → m < n → c ≤ 2 ^ k * m → 2 ^ k * n ≤ d → False := by
    intro m n hmo hno hlt h1 h2
    have he : 2 ∣ m + 1 := by omega
    obtain ⟨r, hr⟩ := he
    set w := 2 ^ k * (m + 1) with hw
    have hwmem : w ∈ Finset.Icc c d := by
      rw [Finset.mem_Icc]
      constructor
      · have : 2 ^ k * m ≤ 2 ^ k * (m + 1) := Nat.mul_le_mul_left _ (by omega)
        omega
      · have : 2 ^ k * (m + 1) ≤ 2 ^ k * n := Nat.mul_le_mul_left _ (by omega)
        omega
    have hw0 : w ≠ 0 := by positivity
    have hdvd : 2 ^ (k + 1) ∣ w := ⟨r, by rw [hw, hr, pow_succ]; ring⟩
    have := (padicValNat_dvd_iff_le hw0).mp hdvd
    have := hmax w hwmem
    omega
  have hmn : m = n := by
    rcases lt_trichotomy m n with h | h | h
    · exact (key m n hmo hno h (hm ▸ hy.1) (hn ▸ hz.2)).elim
    · exact h
    · exact (key n m hno hmo h (hn ▸ hz.1) (hm ▸ hy.2)).elim
  rw [hm, hn, hmn]

/-- The 2-adic valuation of `den H(c,d)` is the maximal 2-adic valuation in `[c,d]`. -/
theorem two_adic_den_interval : ∀ c d : ℕ, 1 ≤ c → c ≤ d → ∃ y ∈ Finset.Icc c d,
    padicValNat 2 (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹).den = padicValNat 2 y ∧
      ∀ z ∈ Finset.Icc c d, padicValNat 2 z ≤ padicValNat 2 y := by
  intro c d hc hcd
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hne : (Finset.Icc c d).Nonempty := ⟨c, Finset.mem_Icc.mpr ⟨le_rfl, hcd⟩⟩
  obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image (Finset.Icc c d) (padicValNat 2) hne
  refine ⟨y, hy, ?_, hmax⟩
  set k := padicValNat 2 y with hk
  have hy1 : 1 ≤ y := le_trans hc (Finset.mem_Icc.mp hy).1
  set T := (Finset.Icc c d).erase y with hT
  have hsplit : (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
      = ((y : ℕ) : ℚ)⁻¹ + ∑ x ∈ T, ((x : ℚ))⁻¹ := by
    rw [← Finset.add_sum_erase _ _ hy]
  let F : ℕ → ℚ := fun i => ((max i 1 : ℕ) : ℚ)⁻¹
  have hFT : ∑ x ∈ T, ((x : ℚ))⁻¹ = ∑ x ∈ T, F x := by
    apply Finset.sum_congr rfl
    intro x hx
    have hx1 : 1 ≤ x := le_trans hc (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hx)).1
    simp only [F, max_eq_left hx1]
  have hFy : F y = ((y : ℕ) : ℚ)⁻¹ := by simp only [F, max_eq_left hy1]
  have hvy : padicValRat 2 (((y : ℕ) : ℚ)⁻¹) = -(k : ℤ) := by
    rw [padicValRat.inv, padicValRat.of_nat]
  have hFpos : ∀ i, 0 < F i := by
    intro i
    have : 1 ≤ max i 1 := le_max_right _ _
    simp only [F]; positivity
  have hypos : (0 : ℚ) < ((y : ℕ) : ℚ)⁻¹ := by
    have : (0 : ℚ) < (y : ℚ) := by exact_mod_cast hy1
    positivity
  have hv : padicValRat 2 (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹) = -(k : ℤ) := by
    rcases T.eq_empty_or_nonempty with hTe | hTne
    · rw [hsplit, hTe, Finset.sum_empty, add_zero, hvy]
    have hlt : padicValRat 2 (F y) < padicValRat 2 (∑ i ∈ T, F i) := by
      apply padicValRat.lt_sum_of_lt hTne _ hFpos
      intro i hi
      have hiI := Finset.mem_erase.mp hi
      have hi1 : 1 ≤ i := le_trans hc (Finset.mem_Icc.mp hiI.2).1
      have hFi : F i = ((i : ℕ) : ℚ)⁻¹ := by simp only [F, max_eq_left hi1]
      rw [hFy, hFi, hvy, padicValRat.inv, padicValRat.of_nat]
      have hle := hmax i hiI.2
      have hneq : padicValNat 2 i ≠ k := by
        intro heq
        exact hiI.1 (two_adic_max_unique c d y i hc hy hiI.2 heq.symm hmax).symm
      have : padicValNat 2 i < k := lt_of_le_of_ne hle hneq
      omega
    have hTpos : 0 < ∑ i ∈ T, F i := Finset.sum_pos (fun i _ => hFpos i) hTne
    rw [hsplit, hFT, ← hvy]
    apply padicValRat.add_eq_of_lt (by positivity) hypos.ne' hTpos.ne'
    rw [← hFy]; exact hlt
  exact padicValNat_den_of_val _ k hv

/-- A positive rational is at least `1/den`. -/
lemma inv_den_le_of_pos (q : ℚ) (hq : 0 < q) : ((q.den : ℚ))⁻¹ ≤ q := by
  have hnum : (1 : ℤ) ≤ q.num := Rat.num_pos.mpr hq
  have hden : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  rw [inv_eq_one_div]
  conv_rhs => rw [← Rat.num_div_den q]
  apply div_le_div_of_nonneg_right _ hden.le
  exact_mod_cast hnum

/-- Upper bound: `H c d ≤ (d - c + 1) / c`. -/
lemma H_le (c d : ℕ) (hc : 1 ≤ c) (hcd : c ≤ d) :
    (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹) ≤ ((d - c + 1 : ℕ) : ℚ) / c := by
  have hcpos : (0 : ℚ) < c := by exact_mod_cast hc
  calc ∑ x ∈ Finset.Icc c d, ((x : ℚ))⁻¹ ≤ ∑ _x ∈ Finset.Icc c d, ((c : ℚ))⁻¹ := by
        apply Finset.sum_le_sum
        intro x hx
        rw [Finset.mem_Icc] at hx
        apply inv_anti₀ hcpos
        exact_mod_cast hx.1
    _ = ((d - c + 1 : ℕ) : ℚ) / c := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, div_eq_mul_inv]
        congr 2
        omega

lemma H_pos' (c d : ℕ) (hc : 1 ≤ c) (hcd : c ≤ d) :
    0 < (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹) := by
  apply Finset.sum_pos
  · intro x hx
    rw [Finset.mem_Icc] at hx
    have : (0 : ℚ) < x := by exact_mod_cast (show 0 < x by omega)
    exact inv_pos.mpr this
  · exact ⟨c, Finset.mem_Icc.mpr ⟨le_rfl, hcd⟩⟩

theorem upper_le_L_den : ∀ a b c d N : ℕ, (1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
    (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
      = ((N : ℕ) : ℚ)) →
    c ≤ (d - c + 1) * (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹).den := by
  intro a b c d N hS
  rw [den_eq_of_sol a b c d N hS]
  obtain ⟨ha, hab, hbc, hcd, _⟩ := hS
  have hc : 1 ≤ c := by omega
  have hpos := H_pos' c d hc hcd
  have h1 := inv_den_le_of_pos _ hpos
  have h2 := H_le c d hc hcd
  have hcpos : (0 : ℚ) < c := by exact_mod_cast hc
  have hDpos : (0 : ℚ) < (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹).den := by
    exact_mod_cast (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹).den_pos
  have h3 : ((∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹).den : ℚ)⁻¹ ≤ ((d - c + 1 : ℕ) : ℚ) / c :=
    h1.trans h2
  rw [inv_le_iff_one_le_mul₀ hDpos, div_mul_eq_mul_div, le_div_iff₀ hcpos, one_mul] at h3
  have : (c : ℚ) ≤ ((d - c + 1 : ℕ) : ℚ) * (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹).den := by
    linarith
  exact_mod_cast this

/-- An interval `[c,d]` of positive integers contains a multiple of `2^⌊log₂(d-c+1)⌋`,
hence `2^⌊log₂(d-c+1)⌋ ∣ den H(c,d)`. -/
theorem two_pow_log_dvd_den : ∀ c d : ℕ, 1 ≤ c → c ≤ d →
    2 ^ (Nat.log 2 (d - c + 1)) ∣ (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹).den := by
  intro c d hc hcd
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set k := Nat.log 2 (d - c + 1) with hk
  have hpk : 2 ^ k ≤ d - c + 1 := Nat.pow_log_le_self 2 (by omega)
  have hpos : 0 < 2 ^ k := by positivity
  set m := 2 ^ k * (d / 2 ^ k) with hm
  have hm1 : m ≤ d := Nat.mul_div_le d (2 ^ k)
  have hm2 : d < m + 2 ^ k := by
    have := Nat.lt_mul_div_succ d hpos
    rw [hm]; nlinarith
  have hmem : m ∈ Finset.Icc c d := Finset.mem_Icc.mpr ⟨by omega, hm1⟩
  have hm0 : m ≠ 0 := by omega
  obtain ⟨y, hy, hv, hmax⟩ := two_adic_den_interval c d hc hcd
  have h1 : k ≤ padicValNat 2 m := (padicValNat_dvd_iff_le hm0).mp ⟨d / 2 ^ k, rfl⟩
  have h2 := hmax m hmem
  have hD0 : (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹).den ≠ 0 :=
    (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹).den_nz
  exact (padicValNat_dvd_iff_le hD0).mpr (by omega)

theorem block_len_lt_two_den : ∀ a b c d N : ℕ, (1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
    (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
      = ((N : ℕ) : ℚ)) →
    d - c + 1 < 2 * (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹).den := by
  intro a b c d N hS
  rw [den_eq_of_sol a b c d N hS]
  obtain ⟨ha, hab, hbc, hcd, _⟩ := hS
  have hdvd := two_pow_log_dvd_den c d (by omega) hcd
  have hle := Nat.le_of_dvd (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹).den_pos hdvd
  have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (d - c + 1)
  rw [pow_succ] at hlt
  omega

theorem upper_lt_den_sq : ∀ a b c d N : ℕ, (1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
    (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
      = ((N : ℕ) : ℚ)) →
    d < 4 * (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹).den ^ 2 := by
  intro a b c d N hS
  have h1 := upper_le_L_den a b c d N hS
  have h2 := block_len_lt_two_den a b c d N hS
  have hcd := hS.2.2.2.1
  set D := (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹).den
  set L := d - c + 1 with hL
  have hdL : d + 1 = c + L := by omega
  have hD : 1 ≤ D := (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹).den_pos
  have h3 : c ≤ L * D := h1
  nlinarith

/-- The `ℕ+`-indexed interval sum equals `H` on the underlying naturals. -/
lemma pnat_Icc_sum_eq_H (u v : ℕ+) :
    (∑ x ∈ Set.Icc u v, ((x : ℚ))⁻¹) = (∑ x ∈ Finset.Icc (u : ℕ) (v : ℕ), ((x : ℕ) : ℚ)⁻¹) := by
  rw [Set.toFinset_Icc]
  rw [← PNat.map_subtype_embedding_Icc]
  exact (Finset.sum_map (Finset.Icc u v) (Function.Embedding.subtype _)
    (fun x : ℕ => ((x : ℚ))⁻¹)).symm

/-- Every separated solution gives an `S` tuple. -/
lemma S_of_sep (I : Fin 2 → ℕ+ × ℕ+)
    (hI : (∀ j, (I j).1 ≤ (I j).2 ∧ ∃ n : ℕ+,
      (∑ j, ∑ x ∈ Set.Icc (I j).1 (I j).2, (x⁻¹ : ℚ)) = n) ∧ (I 0).2 < (I 1).1) :
    ∃ N : ℕ, (1 ≤ ((I 0).1 : ℕ) ∧ ((I 0).1 : ℕ) ≤ ((I 0).2 : ℕ) ∧ ((I 0).2 : ℕ) < ((I 1).1 : ℕ) ∧
      ((I 1).1 : ℕ) ≤ ((I 1).2 : ℕ) ∧
      (∑ x ∈ Finset.Icc ((I 0).1 : ℕ) ((I 0).2 : ℕ), ((x : ℕ) : ℚ)⁻¹) +
        (∑ x ∈ Finset.Icc ((I 1).1 : ℕ) ((I 1).2 : ℕ), ((x : ℕ) : ℚ)⁻¹) = ((N : ℕ) : ℚ)) := by
  obtain ⟨hj, hsep⟩ := hI
  obtain ⟨h0, n, hn⟩ := hj 0
  obtain ⟨h1, -⟩ := hj 1
  refine ⟨(n : ℕ), (I 0).1.pos, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast h0
  · exact_mod_cast hsep
  · exact_mod_cast h1
  · rw [Fin.sum_univ_two, pnat_Icc_sum_eq_H, pnat_Icc_sum_eq_H] at hn
    rw [hn]

theorem sep_finite_of_bounded :
    (∃ B, ∀ a b c d N : ℕ, (1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
      (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
        = ((N : ℕ) : ℚ)) → b ≤ B) →
    Set.Finite {I : Fin 2 → ℕ+ × ℕ+ | (∀ j, (I j).1 ≤ (I j).2 ∧ ∃ n:ℕ+,
      (∑ j, ∑ x ∈ Set.Icc (I j).1 (I j).2, (x⁻¹:ℚ)) = n) ∧ (I 0).2 < (I 1).1} := by
  rintro ⟨B, hB⟩
  -- uniform bound on the denominators `den H(a,b)` for `a, b ≤ B`
  set M : ℕ := (Finset.range (B + 1) ×ˢ Finset.range (B + 1)).sup
    (fun p => (∑ x ∈ Finset.Icc p.1 p.2, ((x : ℕ) : ℚ)⁻¹).den) with hM
  set K : ℕ := B + 4 * M ^ 2 + 1 with hK
  have hKpos : 0 < K := by omega
  let k : ℕ+ := ⟨K, hKpos⟩
  apply Set.Finite.subset (Set.Finite.pi (t := fun _ : Fin 2 => Set.Iic (k, k))
    (fun _ => Set.finite_Iic _))
  intro I hI
  obtain ⟨N, hS⟩ := S_of_sep I hI
  have hb := hB _ _ _ _ _ hS
  have hab := hS.2.1
  have hbc := hS.2.2.1
  have hcd := hS.2.2.2.1
  have hd := upper_lt_den_sq _ _ _ _ _ hS
  have hDM : (∑ x ∈ Finset.Icc ((I 0).1 : ℕ) ((I 0).2 : ℕ), ((x : ℕ) : ℚ)⁻¹).den ≤ M := by
    have hmem : (((I 0).1 : ℕ), ((I 0).2 : ℕ)) ∈ Finset.range (B + 1) ×ˢ Finset.range (B + 1) := by
      simp only [Finset.mem_product, Finset.mem_range]; omega
    exact Finset.le_sup (f := fun p : ℕ × ℕ => (∑ x ∈ Finset.Icc p.1 p.2, ((x : ℕ) : ℚ)⁻¹).den) hmem
  have hDM2 : 4 * (∑ x ∈ Finset.Icc ((I 0).1 : ℕ) ((I 0).2 : ℕ), ((x : ℕ) : ℚ)⁻¹).den ^ 2
      ≤ 4 * M ^ 2 := by
    have := Nat.pow_le_pow_left hDM 2
    omega
  have hle : ∀ x : ℕ+, (x : ℕ) ≤ K → x ≤ k := fun x hx => by
    rw [← PNat.coe_le_coe]; exact hx
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Iic, forall_true_left]
  intro j
  fin_cases j
  · exact ⟨hle _ (by simp; omega), hle _ (by simp; omega)⟩
  · exact ⟨hle _ (by simp; omega), hle _ (by simp; omega)⟩

/-PART B: Sylvester–Schur, analytic part

VERBATIM EXCERPT (with the prime-counting function `pc k` unfolded in place) of the merged
asset `Erdos683.erdos_683.variant.sylvester_schur` (credit sw-7tq, senamakel; P. Erdős,
A theorem of Sylvester and Schur, J. London Math. Soc. 9 (1934), 282–288).
-/

section inlinedPart

open Nat Finset

namespace SylvesterSchurOMA

/-- A prime `p` with `p ≤ k`, `N < 3p`, `N < p²` and `2k ≤ N` does not divide `N.choose k`. -/
lemma factorization_choose_eq_zero_of_third {p N k : ℕ} (hp : p.Prime) (hpk : p ≤ k)
    (h3 : N < 3 * p) (hsq : N < p ^ 2) (h2k : 2 * k ≤ N) :
    (N.choose k).factorization p = 0 := by
  have hkN : k ≤ N := by omega
  have hlog : Nat.log p N < 2 := Nat.log_lt_of_lt_pow (by omega) hsq
  rw [Nat.factorization_choose hp hkN hlog]
  have hk1 : k % p = k - p := by
    rw [Nat.mod_eq_sub_mod hpk, Nat.mod_eq_of_lt (by omega)]
  have hk2 : (N - k) % p = N - k - p := by
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i hi
  rw [Finset.mem_Ico] at hi
  have : i = 1 := by omega
  subst this
  simp only [pow_one, hk1, hk2]
  omega

/-- Under the hypothesis that every prime factor of `N.choose k` is at most `k`,
`N.choose k ≤ N ^ π(k)`. -/
lemma choose_le_pow_primeCounting {N k : ℕ} (hN : 0 < N) (hkN : k ≤ N)
    (H : ∀ p, p.Prime → p ∣ N.choose k → p ≤ k) :
    N.choose k ≤ N ^ ((Finset.range (k + 1)).filter Nat.Prime).card := by
  have hC : N.choose k ≠ 0 := (Nat.choose_pos hkN).ne'
  calc N.choose k = ∏ p ∈ (N.choose k).primeFactors, p ^ (N.choose k).factorization p :=
        (Nat.prod_factorization_pow_eq_self hC).symm
    _ ≤ ∏ _p ∈ (N.choose k).primeFactors, N :=
        Finset.prod_le_prod' fun p _ => Nat.pow_factorization_choose_le hN
    _ = N ^ (N.choose k).primeFactors.card := Finset.prod_const _
    _ ≤ N ^ ((Finset.range (k + 1)).filter Nat.Prime).card := by
        apply Nat.pow_le_pow_right hN
        apply Finset.card_le_card
        intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpk := H p hpp (Nat.dvd_of_mem_primeFactors hp)
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hpp⟩

/-- Counting bound: `N ^ k ≤ 2 ^ k * k! * N ^ π(k)` when no prime above `k` divides `N.choose k`. -/
lemma counting_bound {N k : ℕ} (h2k : 2 * k ≤ N) (hN : 0 < N)
    (H : ∀ p, p.Prime → p ∣ N.choose k → p ≤ k) :
    N ^ k ≤ 2 ^ k * k ! * N ^ ((Finset.range (k + 1)).filter Nat.Prime).card := by
  have h1 : (N + 1 - k) ^ k ≤ N.descFactorial k := Nat.pow_sub_le_descFactorial N k
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h1
  have h2 : N ≤ 2 * (N + 1 - k) := by omega
  calc N ^ k ≤ (2 * (N + 1 - k)) ^ k := Nat.pow_le_pow_left h2 k
    _ = 2 ^ k * (N + 1 - k) ^ k := mul_pow _ _ _
    _ ≤ 2 ^ k * (k ! * N.choose k) := Nat.mul_le_mul_left _ h1
    _ ≤ 2 ^ k * (k ! * N ^ ((Finset.range (k + 1)).filter Nat.Prime).card) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (choose_le_pow_primeCounting hN (by omega) H))
    _ = 2 ^ k * k ! * N ^ ((Finset.range (k + 1)).filter Nat.Prime).card := by ring

/-- Upper bound when no prime above `k` divides `N.choose k`. -/
lemma choose_le_upper {N k : ℕ} (h2k : 2 * k ≤ N)
    (H : ∀ p, p.Prime → p ∣ N.choose k → p ≤ k) :
    N.choose k ≤ N ^ ((Finset.range (Nat.sqrt N + 1)).filter Nat.Prime).card
      * 4 ^ (min k (N / 3)) := by
  have hN : 0 < N ∨ N = 0 := by omega
  rcases hN with hN | hN
  swap
  · subst hN
    have : k = 0 := by omega
    subst this
    show 1 ≤ 0 ^ ((Finset.range (Nat.sqrt 0 + 1)).filter Nat.Prime).card * 4 ^ (min 0 (0 / 3))
    decide
  set f := (N.choose k).factorization with hf
  set m := min k (N / 3) with hm
  rw [← Nat.prod_pow_factorization_choose N k (by omega),
    ← Finset.prod_filter_mul_prod_filter_not (Finset.range (N + 1)) (· ≤ Nat.sqrt N)]
  apply Nat.mul_le_mul
  · -- small primes
    calc ∏ p ∈ (Finset.range (N + 1)).filter (· ≤ Nat.sqrt N), p ^ f p
        ≤ ∏ p ∈ (Finset.range (N + 1)).filter (· ≤ Nat.sqrt N), (if p.Prime then N else 1) := by
          apply Finset.prod_le_prod'
          intro p _
          split_ifs with hp
          · exact Nat.pow_factorization_choose_le hN
          · simp [hf, Nat.factorization_eq_zero_of_not_prime _ hp]
      _ = ∏ p ∈ ((Finset.range (N + 1)).filter (· ≤ Nat.sqrt N)).filter Nat.Prime, N :=
          (Finset.prod_filter _ _).symm
      _ = N ^ (((Finset.range (N + 1)).filter (· ≤ Nat.sqrt N)).filter Nat.Prime).card :=
          Finset.prod_const _
      _ ≤ N ^ ((Finset.range (Nat.sqrt N + 1)).filter Nat.Prime).card := by
          apply Nat.pow_le_pow_right hN
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
          exact ⟨by omega, hp.2⟩
  · -- large primes
    calc ∏ p ∈ (Finset.range (N + 1)).filter (fun p => ¬ p ≤ Nat.sqrt N), p ^ f p
        ≤ ∏ p ∈ (Finset.range (N + 1)).filter (fun p => ¬ p ≤ Nat.sqrt N),
            (if p.Prime ∧ p ≤ m then p else 1) := by
          apply Finset.prod_le_prod'
          intro p hpS
          simp only [Finset.mem_filter, Finset.mem_range] at hpS
          have hp1 : 1 ≤ p := by have := hpS.2; omega
          have hsq : N < p ^ 2 := by
            have := Nat.sqrt_lt'.1 (show Nat.sqrt N < p by omega)
            exact this
          have hle1 : f p ≤ 1 := Nat.factorization_choose_le_one hsq
          rcases Nat.eq_zero_or_pos (f p) with h0 | hpos
          · rw [h0, pow_zero]; split_ifs
            · exact hp1
            · exact le_refl 1
          · have hne : (N.choose k).factorization p ≠ 0 := by rw [← hf]; omega
            have hp : p.Prime := by
              by_contra hnp
              exact hne (Nat.factorization_eq_zero_of_not_prime _ hnp)
            have hdvd : p ∣ N.choose k := Nat.dvd_of_factorization_pos hne
            have hpk := H p hp hdvd
            have h3 : 3 * p ≤ N := by
              by_contra hlt
              have := factorization_choose_eq_zero_of_third hp hpk (by omega) hsq h2k
              rw [← hf] at this
              omega
            have hpm : p ≤ m := by
              rw [hm]; apply le_min hpk; omega
            have : f p = 1 := by omega
            rw [this, pow_one, if_pos ⟨hp, hpm⟩]
      _ = ∏ p ∈ ((Finset.range (N + 1)).filter (fun p => ¬ p ≤ Nat.sqrt N)).filter
            (fun p => p.Prime ∧ p ≤ m), p := (Finset.prod_filter _ _).symm
      _ ≤ ∏ p ∈ (Finset.range (m + 1)).filter Nat.Prime, p := by
          apply Finset.prod_le_prod_of_subset_of_one_le'
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
            exact ⟨by omega, hp.2.1⟩
          · intro p hp _
            simp only [Finset.mem_filter] at hp
            exact hp.2.one_lt.le
      _ = primorial m := rfl
      _ ≤ 4 ^ m := primorial_le_four_pow m

/-- Lower bound: `4^k N^k ≤ 2k (2k)^k * N.choose k` for `2k ≤ N`. -/
lemma lower_bound {N k : ℕ} (hk : 0 < k) (h2k : 2 * k ≤ N) :
    4 ^ k * N ^ k ≤ 2 * k * (2 * k) ^ k * N.choose k := by
  have key : (2 * k).descFactorial k * N ^ k ≤ N.descFactorial k * (2 * k) ^ k := by
    have e1 : N ^ k = ∏ _i ∈ Finset.range k, N := by simp
    have e2 : (2 * k) ^ k = ∏ _i ∈ Finset.range k, (2 * k) := by simp
    rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range, e1, e2,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod'
    intro i hi
    rw [Finset.mem_range] at hi
    obtain ⟨a, ha⟩ : ∃ a, 2 * k = a + i := ⟨2 * k - i, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, N = b + i := ⟨N - i, by omega⟩
    have hab : a ≤ b := by omega
    rw [ha, hb, Nat.add_sub_cancel, Nat.add_sub_cancel]
    nlinarith
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    mul_assoc, mul_assoc] at key
  have key' := Nat.le_of_mul_le_mul_left key (Nat.factorial_pos k)
  have h4 := Nat.four_pow_le_two_mul_self_mul_centralBinom k hk
  rw [Nat.centralBinom_eq_two_mul_choose] at h4
  calc 4 ^ k * N ^ k ≤ 2 * k * (2 * k).choose k * N ^ k := Nat.mul_le_mul_right _ h4
    _ = 2 * k * ((2 * k).choose k * N ^ k) := by ring
    _ ≤ 2 * k * (N.choose k * (2 * k) ^ k) := Nat.mul_le_mul_left _ key'
    _ = 2 * k * (2 * k) ^ k * N.choose k := by ring

lemma pc_eq_count (x : ℕ) :
    ((Finset.range (x + 1)).filter Nat.Prime).card = Nat.count Nat.Prime (x + 1) := by
  rw [Nat.count_eq_card_filter_range]

lemma pc_wheel {x : ℕ} (hx : 30 ≤ x) :
    ((Finset.range (x + 1)).filter Nat.Prime).card ≤ 10 + 8 * ((x - 30) / 30 + 1) := by
  rw [pc_eq_count]
  have h := Nat.primeCounting'_add_le (a := 30) (k := 31) (by norm_num) (by norm_num) (x - 30)
  have h31 : Nat.primeCounting' 31 = 10 := by decide
  have ht : Nat.totient 30 = 8 := by decide
  rw [h31, ht] at h
  have : 31 + (x - 30) = x + 1 := by omega
  rw [this] at h
  exact h

set_option maxRecDepth 100000 in
lemma three_pc_lt {k : ℕ} (hk : 34 ≤ k) : 3 * ((Finset.range (k + 1)).filter Nat.Prime).card < k := by
  rcases lt_or_ge k 160 with h | h
  · have key : ∀ k < 160, 34 ≤ k → 3 * ((Finset.range (k + 1)).filter Nat.Prime).card < k := by
      decide
    exact key k h hk
  · have := pc_wheel (x := k) (by omega)
    omega

lemma not_large_region {N k : ℕ} (hk : 34 ≤ k) (h2k : 2 * k ≤ N)
    (H : ∀ p, p.Prime → p ∣ N.choose k → p ≤ k) : N ^ 2 < (2 * k) ^ 3 := by
  by_contra hge'
  have hge := not_lt.1 hge'
  have hN : 0 < N := by omega
  have hc := counting_bound h2k hN H
  have h3 := three_pc_lt hk
  set pk := ((Finset.range (k + 1)).filter Nat.Prime).card with hpkdef
  have hpk : pk ≤ k := by omega
  have hfac : k ! ≤ k ^ k := Nat.factorial_le_pow k
  have h1 : N ^ (k - pk) * N ^ pk ≤ (2 * k) ^ k * N ^ pk := by
    rw [← pow_add, Nat.sub_add_cancel hpk, mul_pow]
    calc N ^ k ≤ 2 ^ k * k ! * N ^ pk := hc
      _ ≤ 2 ^ k * k ^ k * N ^ pk := by gcongr
  have h2 : N ^ (k - pk) ≤ (2 * k) ^ k :=
    Nat.le_of_mul_le_mul_right h1 (by positivity)
  have h4 : ((2 * k) ^ 3) ^ (k - pk) ≤ (N ^ 2) ^ (k - pk) := Nat.pow_le_pow_left hge _
  have h5 : (N ^ 2) ^ (k - pk) ≤ ((2 * k) ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact Nat.pow_le_pow_left h2 2
  rw [← pow_mul, ← pow_mul] at h4
  rw [← pow_mul, ← pow_mul] at h5
  have h6 : (2 * k) ^ (3 * (k - pk)) ≤ (2 * k) ^ (k * 2) := le_trans h4 h5
  have h7 := (Nat.pow_le_pow_iff_right (show 1 < 2 * k by omega)).1 h6
  omega

lemma poly1 : ∀ j ≥ 14, 48 * (j + 3) ^ 2 ≤ 2 ^ j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have e : 2 ^ (j + 1) = 2 ^ j * 2 := pow_succ 2 j
    have h : (j + 1 + 3) ^ 2 ≤ 2 * (j + 3) ^ 2 := by nlinarith
    rw [e]; linarith

lemma poly2 : ∀ j ≥ 14, 32 * (j + 4) ^ 2 ≤ 2 ^ j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have e : 2 ^ (j + 1) = 2 ^ j * 2 := pow_succ 2 j
    have h : (j + 1 + 4) ^ 2 ≤ 2 * (j + 4) ^ 2 := by nlinarith
    rw [e]; linarith

lemma poly3 : ∀ j ≥ 14, 128 * (j + 8) ^ 2 ≤ 4 * 2 ^ j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have e : 2 ^ (j + 1) = 2 ^ j * 2 := pow_succ 2 j
    have h : (j + 1 + 8) ^ 2 ≤ 2 * (j + 8) ^ 2 := by nlinarith
    rw [e]; linarith

lemma poly4 : ∀ j ≥ 14, 8 * (3 * j + 6) ^ 4 ≤ 50625 * 2 ^ j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have e : 2 ^ (j + 1) = 2 ^ j * 2 := pow_succ 2 j
    have h16 : 16 * (3 * (j + 1) + 6) ≤ 17 * (3 * j + 6) := by omega
    have h4 := Nat.pow_le_pow_left h16 4
    rw [mul_pow, mul_pow] at h4
    norm_num at h4
    rw [e]
    generalize (3 * (j + 1) + 6) ^ 4 = y at h4 ⊢
    generalize (3 * j + 6) ^ 4 = x at h4 ih
    generalize 2 ^ j = P at ih ⊢
    omega

/-- `2^(k/4) * 4^k ≤ 5^k`. -/
lemma five_pow (k : ℕ) : 2 ^ (k / 4) * 4 ^ k ≤ 5 ^ k := by
  obtain ⟨q, t, ht, rfl⟩ : ∃ q t, t < 4 ∧ k = 4 * q + t := ⟨k / 4, k % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod k 4).symm⟩
  have hq : (4 * q + t) / 4 = q := by omega
  rw [hq, pow_add, pow_add, pow_mul, pow_mul]
  have h1 : 2 ^ q * (4 ^ 4) ^ q ≤ (5 ^ 4) ^ q := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by norm_num) q
  have h2 : 4 ^ t ≤ 5 ^ t := Nat.pow_le_pow_left (by norm_num) t
  calc 2 ^ q * ((4 ^ 4) ^ q * 4 ^ t) = (2 ^ q * (4 ^ 4) ^ q) * 4 ^ t := by ring
    _ ≤ (5 ^ 4) ^ q * 5 ^ t := Nat.mul_le_mul h1 h2

/-- `2^(k/2) * 2^k ≤ 3^k`. -/
lemma three_pow (k : ℕ) : 2 ^ (k / 2) * 2 ^ k ≤ 3 ^ k := by
  obtain ⟨q, t, ht, rfl⟩ : ∃ q t, t < 2 ∧ k = 2 * q + t := ⟨k / 2, k % 2, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod k 2).symm⟩
  have hq : (2 * q + t) / 2 = q := by omega
  rw [hq, pow_add, pow_add, pow_mul, pow_mul]
  have h1 : 2 ^ q * (2 ^ 2) ^ q ≤ (3 ^ 2) ^ q := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by norm_num) q
  have h2 : 2 ^ t ≤ 3 ^ t := Nat.pow_le_pow_left (by norm_num) t
  calc 2 ^ q * ((2 ^ 2) ^ q * 2 ^ t) = (2 ^ q * (2 ^ 2) ^ q) * 2 ^ t := by ring
    _ ≤ (3 ^ 2) ^ q * 3 ^ t := Nat.mul_le_mul h1 h2

lemma aux_lin (j : ℕ) : 114 * j + 228 ≤ 48 * (j + 3) ^ 2 := by nlinarith

lemma four_pow_eq (k : ℕ) : 4 ^ k = 2 ^ k * 2 ^ k := by
  rw [← mul_pow]; norm_num

lemma middle_region {N k : ℕ} (hk : 2 ^ 14 ≤ k) (h2k : 2 * k ≤ N) (hsm : N ^ 2 < (2 * k) ^ 3)
    (H : ∀ p, p.Prime → p ∣ N.choose k → p ≤ k) : False := by
  have hk' : 16384 ≤ k := by norm_num at hk; exact hk
  have hk0 : 0 < k := by omega
  have hN0 : 0 < N := by omega
  set j := Nat.log 2 k with hjdef
  have hj14 : 14 ≤ j := Nat.le_log_of_pow_le (by norm_num) hk
  have hjk : 2 ^ j ≤ k := Nat.pow_log_le_self 2 (by omega)
  have hkj : k < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
  set r := Nat.sqrt N with hrdef
  have hr2 : r ^ 2 ≤ N := Nat.sqrt_le' N
  have hr30 : 30 ≤ r := Nat.le_sqrt'.2 (by omega)
  set s := ((Finset.range (r + 1)).filter Nat.Prime).card with hsdef
  have hs : s ≤ 18 + r / 3 := by have := pc_wheel hr30; omega
  set L := Nat.log 2 N + 1 with hLdef
  have hNL : N < 2 ^ L := Nat.lt_pow_succ_log_self (by norm_num) N
  have hLb : ∀ e, N < 2 ^ e → L ≤ e := fun e he => by
    have := Nat.log_lt_of_lt_pow (by omega : N ≠ 0) he
    omega
  have hup : 2 * k * N ^ s < 2 ^ (L * (s + 1)) := by
    have h1 : 2 * k < 2 ^ L := by omega
    have h2 : N ^ s ≤ (2 ^ L) ^ s := Nat.pow_le_pow_left hNL.le s
    calc 2 * k * N ^ s < 2 ^ L * (2 ^ L) ^ s :=
          Nat.mul_lt_mul_of_lt_of_le h1 h2 (by positivity)
      _ = 2 ^ (L * (s + 1)) := by rw [← pow_mul, ← pow_add]; ring_nf
  have hLs : L * (s + 1) ≤ 19 * L + L * r / 3 := by
    calc L * (s + 1) ≤ L * (19 + r / 3) := Nat.mul_le_mul_left _ (by omega)
      _ = 19 * L + L * (r / 3) := by ring
      _ ≤ 19 * L + L * r / 3 := by
          have := Nat.mul_div_le_mul_div_assoc L r 3
          omega
  have fin : ∀ E, 2 ^ E ≤ 2 * k * N ^ s → L * (s + 1) ≤ E → False := fun E h1 h2 => by
    have h3 := lt_of_le_of_lt h1 hup
    have h4 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h3
    omega
  have hstar : 4 ^ k * N ^ k ≤ 2 * k * (2 * k) ^ k * (N ^ s * 4 ^ (min k (N / 3))) :=
    le_trans (lower_bound hk0 h2k) (Nat.mul_le_mul_left _ (choose_le_upper h2k H))
  have hb : N ^ k ≤ 2 * k * (2 * k) ^ k * N ^ s := by
    have hm4 : 4 ^ (min k (N / 3)) ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) (min_le_left _ _)
    have h1 : N ^ k * 4 ^ k ≤ (2 * k * (2 * k) ^ k * N ^ s) * 4 ^ k := by
      calc N ^ k * 4 ^ k = 4 ^ k * N ^ k := by ring
        _ ≤ 2 * k * (2 * k) ^ k * (N ^ s * 4 ^ (min k (N / 3))) := hstar
        _ ≤ 2 * k * (2 * k) ^ k * (N ^ s * 4 ^ k) := by gcongr
        _ = (2 * k * (2 * k) ^ k * N ^ s) * 4 ^ k := by ring
    exact Nat.le_of_mul_le_mul_right h1 (by positivity)
  have hkk : 0 < k ^ k := by positivity
  rcases lt_or_ge N (3 * k) with hN3 | hN3
  · -- `N < 3k`
    have hL3 : L ≤ j + 3 := hLb _ (by
      have : 2 ^ (j + 3) = 8 * 2 ^ j := by ring
      have : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
      omega)
    have hLr : 4 * (L * r) ≤ k := by
      have : (4 * (L * r)) ^ 2 ≤ k ^ 2 := by
        calc (4 * (L * r)) ^ 2 = 16 * L ^ 2 * r ^ 2 := by ring
          _ ≤ 16 * (j + 3) ^ 2 * (3 * k) := by gcongr; omega
          _ = 48 * (j + 3) ^ 2 * k := by ring
          _ ≤ 2 ^ j * k := Nat.mul_le_mul_right _ (poly1 j hj14)
          _ ≤ k * k := Nat.mul_le_mul_right _ hjk
          _ = k ^ 2 := by ring
      exact (Nat.pow_le_pow_iff_left (by norm_num)).1 this
    have hL456 : 456 * L ≤ k := by have := poly1 j hj14; nlinarith
    rcases le_or_gt (2 * N) (5 * k) with h5 | h5
    · -- `2N ≤ 5k`
      have hm : min k (N / 3) = N / 3 := min_eq_right (by omega)
      rw [hm] at hstar
      have h1 : 4 ^ k * N ^ k ≤ (2 * k * N ^ s * 4 ^ (N / 3)) * N ^ k := by
        calc 4 ^ k * N ^ k ≤ 2 * k * (2 * k) ^ k * (N ^ s * 4 ^ (N / 3)) := hstar
          _ ≤ 2 * k * N ^ k * (N ^ s * 4 ^ (N / 3)) := by gcongr
          _ = (2 * k * N ^ s * 4 ^ (N / 3)) * N ^ k := by ring
      have h2 : 4 ^ k ≤ 2 * k * N ^ s * 4 ^ (N / 3) :=
        Nat.le_of_mul_le_mul_right h1 (by positivity)
      have h3 : 4 ^ (k - N / 3) * 4 ^ (N / 3) ≤ (2 * k * N ^ s) * 4 ^ (N / 3) := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]; exact h2
      have h4 := Nat.le_of_mul_le_mul_right h3 (by positivity)
      have h5' : 2 ^ (2 * (k - N / 3)) ≤ 2 * k * N ^ s := by
        rw [pow_mul]; norm_num; exact h4
      apply fin _ h5'
      generalize L * (s + 1) = A at hLs ⊢
      generalize L * r = B at hLs hLr
      omega
    · -- `5k < 2N < 6k`
      have h1 : 5 ^ k * k ^ k ≤ (2 * k * 4 ^ k * N ^ s) * k ^ k := by
        calc 5 ^ k * k ^ k = (5 * k) ^ k := (mul_pow _ _ _).symm
          _ ≤ (2 * N) ^ k := Nat.pow_le_pow_left (by omega) k
          _ = 2 ^ k * N ^ k := mul_pow _ _ _
          _ ≤ 2 ^ k * (2 * k * (2 * k) ^ k * N ^ s) := Nat.mul_le_mul_left _ hb
          _ = (2 * k * 4 ^ k * N ^ s) * k ^ k := by rw [mul_pow, four_pow_eq]; ring
      have h2 := Nat.le_of_mul_le_mul_right h1 hkk
      have h3 : 2 ^ (k / 4) * 4 ^ k ≤ (2 * k * N ^ s) * 4 ^ k := by
        calc 2 ^ (k / 4) * 4 ^ k ≤ 5 ^ k := five_pow k
          _ ≤ 2 * k * 4 ^ k * N ^ s := h2
          _ = (2 * k * N ^ s) * 4 ^ k := by ring
      apply fin _ (Nat.le_of_mul_le_mul_right h3 (by positivity))
      generalize L * (s + 1) = A at hLs ⊢
      generalize L * r = B at hLs hLr
      omega
  · -- `N ≥ 3k`
    rcases lt_or_ge N (8 * k) with h8 | h8
    · have hL4 : L ≤ j + 4 := hLb _ (by
        have : 2 ^ (j + 4) = 16 * 2 ^ j := by ring
        have : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
        omega)
      have hLr : 2 * (L * r) ≤ k := by
        have : (2 * (L * r)) ^ 2 ≤ k ^ 2 := by
          calc (2 * (L * r)) ^ 2 = 4 * L ^ 2 * r ^ 2 := by ring
            _ ≤ 4 * (j + 4) ^ 2 * (8 * k) := by gcongr; omega
            _ = 32 * (j + 4) ^ 2 * k := by ring
            _ ≤ 2 ^ j * k := Nat.mul_le_mul_right _ (poly2 j hj14)
            _ ≤ k * k := Nat.mul_le_mul_right _ hjk
            _ = k ^ 2 := by ring
        exact (Nat.pow_le_pow_iff_left (by norm_num)).1 this
      have hL114 : 114 * L ≤ k := by have := poly2 j hj14; nlinarith
      have h1 : 2 ^ (k / 2) * 2 ^ k * 2 ^ k * k ^ k ≤ ((2 * k * N ^ s) * 2 ^ k * 2 ^ k) * k ^ k := by
        calc 2 ^ (k / 2) * 2 ^ k * 2 ^ k * k ^ k ≤ 3 ^ k * 2 ^ k * k ^ k := by
              gcongr; exact three_pow k
          _ = (6 * k) ^ k := by rw [mul_pow, show (6 : ℕ) = 3 * 2 by norm_num, mul_pow]
          _ ≤ (2 * N) ^ k := Nat.pow_le_pow_left (by omega) k
          _ = 2 ^ k * N ^ k := mul_pow _ _ _
          _ ≤ 2 ^ k * (2 * k * (2 * k) ^ k * N ^ s) := Nat.mul_le_mul_left _ hb
          _ = ((2 * k * N ^ s) * 2 ^ k * 2 ^ k) * k ^ k := by rw [mul_pow]; ring
      have h2 := Nat.le_of_mul_le_mul_right h1 hkk
      have h3 := Nat.le_of_mul_le_mul_right h2 (by positivity)
      have h4 := Nat.le_of_mul_le_mul_right h3 (by positivity)
      apply fin _ h4
      generalize L * (s + 1) = A at hLs ⊢
      generalize L * r = B at hLs hLr
      omega
    rcases lt_or_ge N (128 * k) with h128 | h128
    · have hL8 : L ≤ j + 8 := hLb _ (by
        have : 2 ^ (j + 8) = 256 * 2 ^ j := by ring
        have : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
        omega)
      have hLr : L * r ≤ 2 * k := by
        have : (L * r) ^ 2 ≤ (2 * k) ^ 2 := by
          calc (L * r) ^ 2 = L ^ 2 * r ^ 2 := by ring
            _ ≤ (j + 8) ^ 2 * (128 * k) := by gcongr; omega
            _ = 128 * (j + 8) ^ 2 * k := by ring
            _ ≤ 4 * 2 ^ j * k := Nat.mul_le_mul_right _ (poly3 j hj14)
            _ ≤ 4 * k * k := by gcongr
            _ = (2 * k) ^ 2 := by ring
        exact (Nat.pow_le_pow_iff_left (by norm_num)).1 this
      have hL19 : 19 * L ≤ k := by have := poly3 j hj14; nlinarith
      have h1 : 4 ^ k * 2 ^ k * k ^ k ≤ ((2 * k * N ^ s) * 2 ^ k) * k ^ k := by
        calc 4 ^ k * 2 ^ k * k ^ k = (8 * k) ^ k := by
              rw [mul_pow, show (8 : ℕ) = 4 * 2 by norm_num, mul_pow]
          _ ≤ N ^ k := Nat.pow_le_pow_left (by omega) k
          _ ≤ 2 * k * (2 * k) ^ k * N ^ s := hb
          _ = ((2 * k * N ^ s) * 2 ^ k) * k ^ k := by rw [mul_pow]; ring
      have h2 := Nat.le_of_mul_le_mul_right h1 hkk
      have h3 := Nat.le_of_mul_le_mul_right h2 (by positivity)
      have h4 : 2 ^ (2 * k) ≤ 2 * k * N ^ s := by rw [pow_mul]; norm_num; exact h3
      apply fin _ h4
      generalize L * (s + 1) = A at hLs ⊢
      generalize L * r = B at hLs hLr
      omega
    · have hL6 : L ≤ 3 * j + 6 := hLb _ (by
        have e1 : (2 * k) ^ 3 < (2 ^ (j + 2)) ^ 3 := by
          apply Nat.pow_lt_pow_left _ (by norm_num)
          have : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by ring
          omega
        have e2 : (2 ^ (j + 2)) ^ 3 = 2 ^ (3 * j + 6) := by rw [← pow_mul]; ring_nf
        have e3 : N ≤ N ^ 2 := by nlinarith
        omega)
      have hLr : L * r ≤ 15 * k := by
        have : (L * r) ^ 4 ≤ (15 * k) ^ 4 := by
          calc (L * r) ^ 4 = L ^ 4 * (r ^ 2) ^ 2 := by ring
            _ ≤ (3 * j + 6) ^ 4 * N ^ 2 := by gcongr
            _ ≤ (3 * j + 6) ^ 4 * (2 * k) ^ 3 := by gcongr
            _ = 8 * (3 * j + 6) ^ 4 * k ^ 3 := by ring
            _ ≤ 50625 * 2 ^ j * k ^ 3 := Nat.mul_le_mul_right _ (poly4 j hj14)
            _ ≤ 50625 * k * k ^ 3 := by gcongr
            _ = (15 * k) ^ 4 := by ring
        exact (Nat.pow_le_pow_iff_left (by norm_num)).1 this
      have hL38 : 38 * L ≤ k := by
        have h1 := poly1 j hj14
        have h2 : 114 * j + 228 ≤ 48 * (j + 3) ^ 2 := aux_lin j
        omega
      have h1 : 64 ^ k * 2 ^ k * k ^ k ≤ ((2 * k * N ^ s) * 2 ^ k) * k ^ k := by
        calc 64 ^ k * 2 ^ k * k ^ k = (128 * k) ^ k := by
              rw [mul_pow, show (128 : ℕ) = 64 * 2 by norm_num, mul_pow]
          _ ≤ N ^ k := Nat.pow_le_pow_left h128 k
          _ ≤ 2 * k * (2 * k) ^ k * N ^ s := hb
          _ = ((2 * k * N ^ s) * 2 ^ k) * k ^ k := by rw [mul_pow]; ring
      have h2 := Nat.le_of_mul_le_mul_right h1 hkk
      have h3 := Nat.le_of_mul_le_mul_right h2 (by positivity)
      have h4 : 2 ^ (6 * k) ≤ 2 * k * N ^ s := by
        have e : (64 : ℕ) = 2 ^ 6 := by norm_num
        rw [e, ← pow_mul] at h3; exact h3
      apply fin _ h4
      generalize L * (s + 1) = A at hLs ⊢
      generalize L * r = B at hLs hLr
      omega

/-- **Sylvester–Schur for `k ≥ 2^14`** (wrapper around the asset's two analytic regions). -/
theorem sylvester_large (k N : ℕ) (hk : 2 ^ 14 ≤ k) (h2k : 2 * k ≤ N) :
    ∃ p, p.Prime ∧ k < p ∧ p ∣ N.choose k := by
  by_contra hcon
  have H : ∀ p, p.Prime → p ∣ N.choose k → p ≤ k := fun p hp hd => by
    by_contra h
    exact hcon ⟨p, hp, by omega, hd⟩
  have hk34 : 34 ≤ k := le_trans (by norm_num) hk
  have hsm := not_large_region hk34 h2k H
  exact middle_region hk h2k hsm H

end SylvesterSchurOMA

end inlinedPart

/-PART C: Sylvester–Schur in the range `2k ≤ N < 3k`, overlap bound, `target_of_bounded` -/

namespace Erdos288NL2

/-- For `2 ≤ N < 65789` there is a prime `p ≤ N` with `2N < 3p` (a 27-prime chain
`2, 3, 5, 7, 11, 17, …, 43867, 65789`, each entry at most `3/2` (plus `1/2`) times the previous,
unrolled into an explicit case split). -/
lemma small_prime (N : ℕ) (h2 : 2 ≤ N) (hN : N < 65789) :
    ∃ p, p.Prime ∧ p ≤ N ∧ 2 * N < 3 * p := by
  have key : ∀ p q : ℕ, p.Prime → 2 * q ≤ 3 * p + 1 → p ≤ N → N < q →
      ∃ p, p.Prime ∧ p ≤ N ∧ 2 * N < 3 * p :=
    fun p q hp hpq h1 h2 => ⟨p, hp, h1, by omega⟩
  rcases lt_or_ge N 3 with h | g1
  · exact key 2 3 (by norm_num) (by norm_num) h2 h
  rcases lt_or_ge N 5 with h | g2
  · exact key 3 5 (by norm_num) (by norm_num) g1 h
  rcases lt_or_ge N 7 with h | g3
  · exact key 5 7 (by norm_num) (by norm_num) g2 h
  rcases lt_or_ge N 11 with h | g4
  · exact key 7 11 (by norm_num) (by norm_num) g3 h
  rcases lt_or_ge N 17 with h | g5
  · exact key 11 17 (by norm_num) (by norm_num) g4 h
  rcases lt_or_ge N 23 with h | g6
  · exact key 17 23 (by norm_num) (by norm_num) g5 h
  rcases lt_or_ge N 31 with h | g7
  · exact key 23 31 (by norm_num) (by norm_num) g6 h
  rcases lt_or_ge N 47 with h | g8
  · exact key 31 47 (by norm_num) (by norm_num) g7 h
  rcases lt_or_ge N 71 with h | g9
  · exact key 47 71 (by norm_num) (by norm_num) g8 h
  rcases lt_or_ge N 107 with h | g10
  · exact key 71 107 (by norm_num) (by norm_num) g9 h
  rcases lt_or_ge N 157 with h | g11
  · exact key 107 157 (by norm_num) (by norm_num) g10 h
  rcases lt_or_ge N 233 with h | g12
  · exact key 157 233 (by norm_num) (by norm_num) g11 h
  rcases lt_or_ge N 349 with h | g13
  · exact key 233 349 (by norm_num) (by norm_num) g12 h
  rcases lt_or_ge N 523 with h | g14
  · exact key 349 523 (by norm_num) (by norm_num) g13 h
  rcases lt_or_ge N 773 with h | g15
  · exact key 523 773 (by norm_num) (by norm_num) g14 h
  rcases lt_or_ge N 1153 with h | g16
  · exact key 773 1153 (by norm_num) (by norm_num) g15 h
  rcases lt_or_ge N 1723 with h | g17
  · exact key 1153 1723 (by norm_num) (by norm_num) g16 h
  rcases lt_or_ge N 2579 with h | g18
  · exact key 1723 2579 (by norm_num) (by norm_num) g17 h
  rcases lt_or_ge N 3863 with h | g19
  · exact key 2579 3863 (by norm_num) (by norm_num) g18 h
  rcases lt_or_ge N 5791 with h | g20
  · exact key 3863 5791 (by norm_num) (by norm_num) g19 h
  rcases lt_or_ge N 8681 with h | g21
  · exact key 5791 8681 (by norm_num) (by norm_num) g20 h
  rcases lt_or_ge N 13009 with h | g22
  · exact key 8681 13009 (by norm_num) (by norm_num) g21 h
  rcases lt_or_ge N 19507 with h | g23
  · exact key 13009 19507 (by norm_num) (by norm_num) g22 h
  rcases lt_or_ge N 29251 with h | g24
  · exact key 19507 29251 (by norm_num) (by norm_num) g23 h
  rcases lt_or_ge N 43867 with h | g25
  · exact key 29251 43867 (by norm_num) (by norm_num) g24 h
  · exact key 43867 65789 (by norm_num) (by norm_num) g25 hN

/-- **Sylvester–Schur for `2k ≤ N < 3k`**: some element of `[N-k+1, N]` has a prime factor
exceeding `k`. -/
theorem syl_light (k N : ℕ) (hk : 1 ≤ k) (h2k : 2 * k ≤ N) (h3k : N < 3 * k) :
    ∃ p, p.Prime ∧ k < p ∧ ∃ x ∈ Finset.Icc (N - k + 1) N, p ∣ x := by
  rcases lt_or_ge k 16384 with hks | hkl
  · obtain ⟨p, hp, hpN, hlt⟩ := small_prime N (by omega) (by omega)
    exact ⟨p, hp, by omega, p, Finset.mem_Icc.mpr ⟨by omega, hpN⟩, dvd_refl p⟩
  · by_contra hcon
    have H : ∀ p, p.Prime → p ∣ N.choose k → p ≤ k := by
      intro p hp hd
      by_contra hpk
      apply hcon
      refine ⟨p, hp, by omega, ?_⟩
      have hdvd : p ∣ N.descFactorial k := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
        exact dvd_mul_of_dvd_right hd _
      rw [Nat.descFactorial_eq_prod_range] at hdvd
      obtain ⟨i, hi, hpi⟩ := ((hp.prime).dvd_finsetProd_iff (fun i => N - i)).mp hdvd
      rw [Finset.mem_range] at hi
      exact ⟨N - i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hpi⟩
    have hsm : N ^ 2 < (2 * k) ^ 3 := by
      have h1 : N ^ 2 < (3 * k) ^ 2 := Nat.pow_lt_pow_left h3k (by norm_num)
      have h2 : (3 * k) ^ 2 ≤ (2 * k) ^ 3 := by nlinarith
      omega
    exact SylvesterSchurOMA.middle_region (by norm_num; omega) h2k hsm H

/-Ultrametric engine (Kürschák infrastructure; credit sw-i9h.5.1 keystone288 team / @ppleskov) -/

section engine

variable {p : ℕ} [hp : Fact p.Prime]

/-- A finite sum of positive rationals whose `p`-adic valuations all exceed `c` has
`p`-adic valuation exceeding `c`. -/
theorem lt_padicValRat_sum {F : ℕ → ℚ} {c : ℤ} :
    ∀ s : Finset ℕ, (∀ i ∈ s, 0 < F i) → (∀ i ∈ s, c < padicValRat p (F i)) →
      s.Nonempty → c < padicValRat p (∑ i ∈ s, F i) := by
  intro s
  induction s using Finset.cons_induction with
  | empty => intro _ _ hne; exact (hne.ne_empty rfl).elim
  | cons a S ha ih =>
    intro hpos h hne
    rw [Finset.cons_eq_insert] at hpos h ⊢
    rw [Finset.sum_insert ha]
    have hposS : ∀ i ∈ S, 0 < F i := fun i hi => hpos i (Finset.mem_insert_of_mem hi)
    have ha_pos : 0 < F a := hpos a (Finset.mem_insert_self a S)
    have ha_val : c < padicValRat p (F a) := h a (Finset.mem_insert_self a S)
    rcases S.eq_empty_or_nonempty with he | hS
    · rw [he, Finset.sum_empty, add_zero]; exact ha_val
    · have hSval : c < padicValRat p (∑ i ∈ S, F i) :=
        ih hposS (fun i hi => h i (Finset.mem_insert_of_mem hi)) hS
      have hSpos : 0 < ∑ i ∈ S, F i := Finset.sum_pos hposS hS
      have hne0 : F a + ∑ i ∈ S, F i ≠ 0 := (add_pos ha_pos hSpos).ne'
      exact lt_of_lt_of_le (lt_min ha_val hSval) (padicValRat.min_le_padicValRat_add hne0)

/-- The ultrametric lemma with a unique minimum: if one term has strictly smaller
`p`-adic valuation than all the others, the sum has the valuation of that term. -/
theorem padicValRat_sum_of_unique_min {F : ℕ → ℚ} {s : Finset ℕ} {j : ℕ}
    (hj : j ∈ s) (hpos : ∀ i ∈ s, 0 < F i)
    (hmin : ∀ i ∈ s, i ≠ j → padicValRat p (F j) < padicValRat p (F i)) :
    padicValRat p (∑ i ∈ s, F i) = padicValRat p (F j) := by
  have hFj : F j ≠ 0 := (hpos j hj).ne'
  rw [← Finset.insert_erase hj, Finset.sum_insert (Finset.notMem_erase j s)]
  rcases (s.erase j).eq_empty_or_nonempty with he | hne
  · rw [he, Finset.sum_empty, add_zero]
  · have hpos' : ∀ i ∈ s.erase j, 0 < F i := fun i hi => hpos i (Finset.mem_of_mem_erase hi)
    have hlt : padicValRat p (F j) < padicValRat p (∑ i ∈ s.erase j, F i) :=
      lt_padicValRat_sum (s.erase j) hpos'
        (fun i hi => hmin i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)) hne
    have hsum_pos : 0 < ∑ i ∈ s.erase j, F i := Finset.sum_pos hpos' hne
    exact padicValRat.add_eq_of_lt (add_pos_of_pos_of_nonneg (hpos j hj) hsum_pos.le).ne'
      hFj hsum_pos.ne' hlt

end engine

/-- In a block `[lo,hi]` of length `< D`, `D > 0`, at most one element is divisible by `D`. -/
theorem eq_of_dvd_of_mem_Icc {lo hi D u v : ℕ} (hu : u ∈ Finset.Icc lo hi)
    (hv : v ∈ Finset.Icc lo hi) (_hD : 0 < D) (hshort : hi - lo < D)
    (hdu : D ∣ u) (hdv : D ∣ v) : u = v := by
  rw [Finset.mem_Icc] at hu hv
  rcases le_total u v with h | h
  · have hsub : D ∣ v - u := Nat.dvd_sub hdv hdu
    have h0 : v - u = 0 := Nat.eq_zero_of_dvd_of_lt hsub (by omega)
    omega
  · have hsub : D ∣ u - v := Nat.dvd_sub hdu hdv
    have h0 : u - v = 0 := Nat.eq_zero_of_dvd_of_lt hsub (by omega)
    omega

/-The overlapping case is bounded, unconditionally -/

/-- `H a b` as a sum over a larger window `[u,e] ⊇ [a,b]`. -/
lemma H_eq_window (a b u e : ℕ) (hu : u ≤ a) (he : b ≤ e) :
    (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹)
      = ∑ y ∈ Finset.Icc u e, (if y ∈ Finset.Icc a b then ((y : ℚ))⁻¹ else 0) := by
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.Icc_subset_Icc hu he)]
  try rfl

/-- If an odd prime divides exactly one element of the union `[u,e]` of two intersecting
blocks, their reciprocal sums cannot add up to a natural number.  The prime-exclusion idea is
credited to the merged k_intervals.R1 (Naitik Gupta, PR #2237). -/
theorem overlap_contra (a b c d N p x : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (ha : 1 ≤ a) (hab : a ≤ b) (hc : 1 ≤ c) (hcd : c ≤ d) (hint : max a c ≤ min b d)
    (hsum : (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
      = (N : ℚ))
    (hx : x ∈ Finset.Icc (min a c) (max b d)) (hpx : p ∣ x)
    (huniq : ∀ y ∈ Finset.Icc (min a c) (max b d), y ≠ x → ¬ p ∣ y) : False := by
  set u := min a c with hu
  set e := max b d with he
  let F : ℕ → ℚ := fun y => (if y ∈ Finset.Icc a b then ((y : ℚ))⁻¹ else 0) +
    (if y ∈ Finset.Icc c d then ((y : ℚ))⁻¹ else 0)
  have hsplit : (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
      = ∑ y ∈ Finset.Icc u e, F y := by
    rw [H_eq_window a b u e (by omega) (by omega), H_eq_window c d u e (by omega) (by omega),
      ← Finset.sum_add_distrib]
  -- each term is `μ / y` with `μ ∈ {1, 2}`
  have hF : ∀ y ∈ Finset.Icc u e, 0 < F y ∧ padicValRat p (F y) = -(padicValNat p y : ℤ) := by
    intro y hy
    rw [Finset.mem_Icc] at hy
    have hy0 : (0 : ℚ) < y := by exact_mod_cast (show 0 < y by omega)
    have hinv : 0 < ((y : ℚ))⁻¹ := inv_pos.mpr hy0
    have hv : padicValRat p (((y : ℚ))⁻¹) = -(padicValNat p y : ℤ) := by
      rw [padicValRat.inv, padicValRat.of_nat]
    have h2 : padicValRat p (2 : ℚ) = 0 := by
      have : ((2 : ℕ) : ℚ) = (2 : ℚ) := by norm_num
      rw [← this, padicValRat.of_nat]
      have : ¬ p ∣ 2 := by
        intro h
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h)
      simp [padicValNat.eq_zero_of_not_dvd this]
    by_cases h1 : y ∈ Finset.Icc a b <;> by_cases h2' : y ∈ Finset.Icc c d
    · have : F y = 2 * ((y : ℚ))⁻¹ := by simp only [F, if_pos h1, if_pos h2']; ring
      rw [this, padicValRat.mul (by norm_num) hinv.ne', h2, hv, zero_add]
      exact ⟨by positivity, rfl⟩
    · have : F y = ((y : ℚ))⁻¹ := by simp only [F, if_pos h1, if_neg h2']; ring
      rw [this, hv]; exact ⟨hinv, rfl⟩
    · have : F y = ((y : ℚ))⁻¹ := by simp only [F, if_neg h1, if_pos h2']; ring
      rw [this, hv]; exact ⟨hinv, rfl⟩
    · exfalso
      simp only [Finset.mem_Icc, not_and_or, not_le] at h1 h2'
      omega
  have hx0 : x ≠ 0 := by rw [Finset.mem_Icc] at hx; omega
  have hvx : 1 ≤ padicValNat p x := one_le_padicValNat_of_dvd hx0 hpx
  have hval : padicValRat p (∑ y ∈ Finset.Icc u e, F y) = padicValRat p (F x) := by
    apply padicValRat_sum_of_unique_min hx (fun y hy => (hF y hy).1)
    intro y hy hyx
    rw [(hF x hx).2, (hF y hy).2, padicValNat.eq_zero_of_not_dvd (huniq y hy hyx)]
    simp only [Nat.cast_zero, neg_zero]
    omega
  rw [← hsplit, hsum, (hF x hx).2, padicValRat.of_nat] at hval
  omega

/-- **Overlapping blocks are tiny.**  If two intersecting blocks `[a,b]`, `[c,d]` of positive
integers have reciprocal sums adding up to a positive integer, then `max b d ≤ 3`. -/
theorem overlap_le3 (a b c d N : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hc : 1 ≤ c) (hcd : c ≤ d)
    (hint : max a c ≤ min b d) (hN : 1 ≤ N)
    (hsum : (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
      = (N : ℚ)) :
    max b d ≤ 3 := by
  by_contra hcon
  push_neg at hcon
  set u := min a c with hu
  set e := max b d with he
  rcases le_or_gt u (e / 2 + 1) with hA | hB
  · -- Bertrand: a prime `q ∈ (e/2, e]` lies in `[u, e]` and is its only multiple there
    obtain ⟨q, hq, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (e / 2) (by omega)
    haveI := Fact.mk hq
    refine overlap_contra a b c d N q q (by omega) ha hab hc hcd hint hsum
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (dvd_refl q) ?_
    intro y hy hyq hqy
    rw [Finset.mem_Icc] at hy
    obtain ⟨k, rfl⟩ := hqy
    rcases Nat.lt_or_ge k 2 with hk | hk
    · interval_cases k
      · omega
      · exact hyq (by ring)
    · have : q * 2 ≤ q * k := Nat.mul_le_mul_left _ hk
      omega
  · -- short case: the size bound gives `u ≤ 2L`, then Sylvester–Schur on `[u, e]`
    set L := e - u + 1 with hL
    have h1 := H_le a b ha hab
    have h2 := H_le c d hc hcd
    rw [le_div_iff₀ (by exact_mod_cast ha)] at h1
    rw [le_div_iff₀ (by exact_mod_cast hc)] at h2
    have hp1 := (H_pos' a b ha hab).le
    have hp2 := (H_pos' c d hc hcd).le
    have hua : (u : ℚ) ≤ a := by exact_mod_cast (show u ≤ a by omega)
    have huc : (u : ℚ) ≤ c := by exact_mod_cast (show u ≤ c by omega)
    have hx1 : ((b - a + 1 : ℕ) : ℚ) ≤ L := by exact_mod_cast (show b - a + 1 ≤ L by omega)
    have hx2 : ((d - c + 1 : ℕ) : ℚ) ≤ L := by exact_mod_cast (show d - c + 1 ≤ L by omega)
    have hm1 := mul_le_mul_of_nonneg_left hua hp1
    have hm2 := mul_le_mul_of_nonneg_left huc hp2
    have hNq : (1 : ℚ) ≤ N := by exact_mod_cast hN
    have hu0 : (0 : ℚ) ≤ u := by positivity
    have hsz : (u : ℚ) ≤ 2 * L := by nlinarith
    have hsz' : u ≤ 2 * L := by exact_mod_cast hsz
    obtain ⟨p, hp, hLp, x, hx, hpx⟩ := syl_light L e (by omega) (by omega) (by omega)
    haveI := Fact.mk hp
    have hxI : x ∈ Finset.Icc u e := by
      rw [Finset.mem_Icc] at hx ⊢; omega
    refine overlap_contra a b c d N p x (by omega) ha hab hc hcd hint hsum hxI hpx ?_
    intro y hy hyx hpy
    exact hyx (eq_of_dvd_of_mem_Icc hy hxI hp.pos (by omega) hpy hpx)

end Erdos288NL2

/-`target_of_bounded` -/

open Erdos288NL2 in
theorem target_of_bounded :
    (∃ B, ∀ a b c d N : ℕ, (1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
      (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
        = ((N : ℕ) : ℚ)) → b ≤ B) → type_of% @Erdos288.erdos_288 := by
  intro hB
  have hsep := sep_finite_of_bounded hB
  show Set.Finite {I : Fin 2 → ℕ+ × ℕ+ | ∀ j, (I j).1 ≤ (I j).2 ∧
      ∃ n : ℕ+, (∑ j : Fin 2, ∑ nⱼ ∈ Set.Icc (I j).1 (I j).2, (nⱼ⁻¹ : ℚ)) = n}
  let sw : (Fin 2 → ℕ+ × ℕ+) → (Fin 2 → ℕ+ × ℕ+) := fun I => I ∘ Equiv.swap 0 1
  have hsw0 : ∀ I, sw I 0 = I 1 := fun I => by simp [sw]
  have hsw1 : ∀ I, sw I 1 = I 0 := fun I => by simp [sw]
  have hswsw : ∀ I, sw (sw I) = I := fun I => by
    funext j; fin_cases j <;> simp [sw]
  have hbox := Set.Finite.pi (t := fun _ : Fin 2 => Set.Iic ((3 : ℕ+), (3 : ℕ+)))
    (fun _ => Set.finite_Iic _)
  refine ((hsep.union (hsep.image sw)).union hbox).subset ?_
  intro I hI
  rcases lt_or_ge (I 0).2 (I 1).1 with h01 | h01
  · exact Or.inl (Or.inl ⟨hI, h01⟩)
  rcases lt_or_ge (I 1).2 (I 0).1 with h10 | h10
  · refine Or.inl (Or.inr ⟨sw I, ⟨fun j => ?_, ?_⟩, hswsw I⟩)
    · obtain ⟨n, hn⟩ := (hI 0).2
      refine ⟨?_, n, ?_⟩
      · fin_cases j
        · simpa [hsw0] using (hI 1).1
        · simpa [hsw1] using (hI 0).1
      · rw [Fin.sum_univ_two, hsw0, hsw1, add_comm, ← Fin.sum_univ_two (f := fun j =>
          ∑ nⱼ ∈ Set.Icc (I j).1 (I j).2, (nⱼ⁻¹ : ℚ))]
        exact hn
    · rw [hsw0, hsw1]; exact h10
  · right
    obtain ⟨h0, n, hn⟩ := hI 0
    have h1 := (hI 1).1
    rw [Fin.sum_univ_two, pnat_Icc_sum_eq_H, pnat_Icc_sum_eq_H] at hn
    have h0' : ((I 0).1 : ℕ) ≤ ((I 0).2 : ℕ) := by exact_mod_cast h0
    have h1' : ((I 1).1 : ℕ) ≤ ((I 1).2 : ℕ) := by exact_mod_cast h1
    have h01' : ((I 1).1 : ℕ) ≤ ((I 0).2 : ℕ) := by exact_mod_cast h01
    have h10' : ((I 0).1 : ℕ) ≤ ((I 1).2 : ℕ) := by exact_mod_cast h10
    have hle := overlap_le3 ((I 0).1 : ℕ) ((I 0).2 : ℕ) ((I 1).1 : ℕ) ((I 1).2 : ℕ) (n : ℕ)
      (I 0).1.pos h0' (I 1).1.pos h1' (by omega) n.pos hn
    have hle3 : ∀ x : ℕ+, (x : ℕ) ≤ 3 → x ≤ 3 := fun x hx => by
      rw [← PNat.coe_le_coe]; exact hx
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Iic, forall_true_left]
    intro j
    fin_cases j
    · exact ⟨hle3 _ (by simp; omega), hle3 _ (by simp; omega)⟩
    · exact ⟨hle3 _ (by simp; omega), hle3 _ (by simp; omega)⟩

end Bridge

/-- In every separated solution the earlier interval has more terms. -/
def H1 : Prop :=
  ∀ a b c d n : ℕ, 1 ≤ a → a ≤ b → b < c → c ≤ d →
    (∑ x ∈ Finset.Icc a b, (x : ℚ)⁻¹) +
      (∑ x ∈ Finset.Icc c d, (x : ℚ)⁻¹) = (n : ℚ) → d-c < b-a

/-- The earlier right endpoints of separated solutions with the earlier interval
strictly longer are bounded by one constant. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ a b c d n : ℕ, 1 ≤ a → a ≤ b → b < c → c ≤ d →
    d-c < b-a → (∑ x ∈ Finset.Icc a b, (x : ℚ)⁻¹) +
      (∑ x ∈ Finset.Icc c d, (x : ℚ)⁻¹) = (n : ℚ) → b ≤ B

theorem main : H1 → H2 → type_of% @Erdos288.erdos_288 := by
  rintro strict ⟨B, bounded⟩
  apply Bridge.target_of_bounded
  refine ⟨B, ?_⟩
  rintro a b c d n ⟨ha,ab,bc,cd,eq⟩
  exact bounded a b c d n ha ab bc cd (strict a b c d n ha ab bc cd eq) eq

end OMA.R_Erdos288_erdos_288_R2
