import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-!
# Reduction R2.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1: Type Ib CRT and AP-Discrepancy Reduction

Reduces the zero-mean Type Ib PNT-in-AP discrepancy
`R2.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2` via the Chinese Remainder Theorem
(`Nat.Coprime (b * d) W`) and the triangle inequality to:
- `H1`: Weighted Bombieri-Vinogradov / level-1/2 AP-discrepancy bound over moduli `W * (b * d)`.
- `H2`: Elementary AP-count and small-`n` (`n + m i₁ ≤ U`) remainder bound for `b * d ∣ (n + c₁)`.
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

open HardyLittlewood Filter Finset ArithmeticFunction
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius

private lemma crt_coprime_residue {W d c₁ c₂ : ℕ} (hW : 0 < W) (hd : 0 < d)
    (hcop : Nat.Coprime d W) (r : ZMod W) (hr : IsUnit (r + (c₂ : ZMod W)))
    (hΔ : Nat.Coprime (if c₁ ≤ c₂ then c₂ - c₁ else c₁ - c₂) d) :
    ∃ a : ℕ, Nat.Coprime a (W * d) ∧
      ∀ n : ℕ, ((n : ZMod W) = r ∧ d ∣ (n + c₁)) ↔
        ((n + c₂ : ℕ) : ZMod (W * d)) = (a : ZMod (W * d)) := by
  have : NeZero W := ⟨hW.ne'⟩
  have : NeZero d := ⟨hd.ne'⟩
  have : NeZero (W * d) := ⟨(Nat.mul_pos hW hd).ne'⟩
  let e : ZMod (W * d) ≃+* ZMod W × ZMod d := ZMod.chineseRemainder hcop.symm
  let a_z : ZMod (W * d) := e.symm (r + (c₂ : ZMod W), (c₂ : ZMod d) - (c₁ : ZMod d))
  refine ⟨a_z.val, ?_, ?_⟩
  · have hcast : (a_z.val : ZMod (W * d)) = a_z := ZMod.natCast_zmod_val a_z
    rw [← ZMod.isUnit_iff_coprime, hcast]
    have hu2 : IsUnit ((c₂ : ZMod d) - (c₁ : ZMod d)) := by
      by_cases hle : c₁ ≤ c₂
      · rw [if_pos hle] at hΔ
        have h1 : IsUnit (((c₂ - c₁ : ℕ) : ZMod d)) := (ZMod.isUnit_iff_coprime _ _).mpr hΔ
        rwa [Nat.cast_sub hle] at h1
      · rw [if_neg hle] at hΔ
        have hle' : c₂ ≤ c₁ := le_of_not_ge hle
        have h1 : IsUnit (((c₁ - c₂ : ℕ) : ZMod d)) := (ZMod.isUnit_iff_coprime _ _).mpr hΔ
        rw [Nat.cast_sub hle'] at h1
        have h2 : IsUnit (-((c₁ : ZMod d) - (c₂ : ZMod d))) := h1.neg
        simpa [neg_sub] using h2
    have hprod : IsUnit (r + (c₂ : ZMod W), (c₂ : ZMod d) - (c₁ : ZMod d)) :=
      Prod.isUnit_iff.mpr ⟨hr, hu2⟩
    exact hprod.map e.symm.toMonoidHom
  · intro n
    have hcast : (a_z.val : ZMod (W * d)) = a_z := ZMod.natCast_zmod_val a_z
    rw [hcast, ← e.injective.eq_iff]
    have he_nat : e ((n + c₂ : ℕ) : ZMod (W * d)) =
        (((n + c₂ : ℕ) : ZMod W), ((n + c₂ : ℕ) : ZMod d)) := by
      rw [map_natCast]
      rfl
    rw [he_nat, e.apply_symm_apply, Prod.mk.injEq]
    constructor
    · rintro ⟨hnW, hnd⟩
      constructor
      · push_cast
        rw [hnW]
      · have h0 : ((n + c₁ : ℕ) : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff (n + c₁) d).mpr hnd
        push_cast at h0 ⊢
        linear_combination h0
    · rintro ⟨h1, h2⟩
      constructor
      · push_cast at h1
        exact add_right_cancel h1
      · rw [← ZMod.natCast_eq_zero_iff]
        push_cast at h2 ⊢
        linear_combination h2

private lemma eventually_u_cube_div_lt (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      C * (((Nat.sqrt (Nat.sqrt N) + 1 : ℕ) : ℝ) ^ 3 / (N : ℝ)) < ε := by
  set M : ℝ := C + 1
  have hMpos : 0 < M := by positivity
  have hlim : Tendsto (fun N : ℕ => (4096 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlt := (tendsto_order.mp hlim).2 ((ε / M) ^ 4) (by positivity)
  filter_upwards [hlt, eventually_ge_atTop 1] with N hN hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  set y : ℕ := Nat.sqrt (Nat.sqrt N)
  have hy1 : 1 ≤ y := by
    have hsq1 : 1 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
    exact Nat.le_sqrt.mpr (by omega)
  have hy4 : (y + 1) ^ 4 ≤ 16 * N := by
    have hy2 : y ^ 2 ≤ Nat.sqrt N := by simpa [sq] using Nat.sqrt_le (Nat.sqrt N)
    have hsq2 : (Nat.sqrt N) ^ 2 ≤ N := by simpa [sq] using Nat.sqrt_le N
    have h1 : y + 1 ≤ 2 * y := by omega
    have h2 : (y + 1) ^ 4 ≤ (2 * y) ^ 4 := Nat.pow_le_pow_left h1 4
    have h3 : (2 * y) ^ 4 = 16 * (y ^ 2) ^ 2 := by ring
    have h4 : (y ^ 2) ^ 2 ≤ (Nat.sqrt N) ^ 2 := Nat.pow_le_pow_left hy2 2
    nlinarith
  have hy4R : (((y + 1 : ℕ) : ℝ) ^ 4) ≤ 16 * (N : ℝ) := by exact_mod_cast hy4
  have hpow4 : ((((y + 1 : ℕ) : ℝ) ^ 3 / (N : ℝ)) ^ 4) < (ε / M) ^ 4 := by
    have hstep : ((((y + 1 : ℕ) : ℝ) ^ 3 / (N : ℝ)) ^ 4) ≤ (4096 : ℝ) / (N : ℝ) := by
      rw [div_pow, ← pow_mul]
      have h12 : (((y + 1 : ℕ) : ℝ) ^ (3 * 4)) ≤ (16 * (N : ℝ)) ^ 3 := by
        have hrew : (((y + 1 : ℕ) : ℝ) ^ (3 * 4)) = ((((y + 1 : ℕ) : ℝ) ^ 4) ^ 3) := by ring
        rw [hrew]
        exact pow_le_pow_left₀ (by positivity) hy4R 3
      calc
        (((y + 1 : ℕ) : ℝ) ^ (3 * 4)) / (N : ℝ) ^ 4
            ≤ (16 * (N : ℝ)) ^ 3 / (N : ℝ) ^ 4 :=
              div_le_div_of_nonneg_right h12 (by positivity)
        _ = (4096 : ℝ) / (N : ℝ) := by
              field_simp [hNpos.ne']
              ring
    linarith
  have hlt1 : (((y + 1 : ℕ) : ℝ) ^ 3 / (N : ℝ)) < ε / M :=
    lt_of_pow_lt_pow_left₀ 4 (by positivity) hpow4
  have hC_le : C ≤ M := by dsimp [M]; linarith
  calc
    C * (((y + 1 : ℕ) : ℝ) ^ 3 / (N : ℝ))
        ≤ M * (((y + 1 : ℕ) : ℝ) ^ 3 / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hC_le (by positivity)
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hlt1 hMpos
    _ = ε := mul_div_cancel₀ ε hMpos.ne'

/-- Weighted Bombieri-Vinogradov / level-1/2 AP-discrepancy bound over moduli `W * (b * d)`
with `b, d ≤ ⌊N^(1/4)⌋ + 1` coprime to `W`. -/
def H1 : Prop :=
  ∀ (W c₂ : ℕ), 0 < W → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    let U := Nat.sqrt (Nat.sqrt N) + 1
    ∀ (a_of : ℕ → ℕ → ℕ), (∀ b d, Nat.Coprime (a_of b d) (W * (b * d))) →
      (1 / (N : ℝ)) *
        ∑ b ∈ (Finset.Icc 1 U).filter (fun b => Nat.Coprime b W),
          ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W),
            Λ b *
              |(∑ k ∈ (Finset.Ioc 0 (N + c₂)).filter
                  (fun k : ℕ => (k : ZMod (W * (b * d))) = (a_of b d : ZMod (W * (b * d)))), Λ k) -
                ((N + c₂ : ℕ) : ℝ) / ((W * (b * d)).totient : ℝ)| < ε

/-- Elementary AP-count and small-`n` (`n + c₁ ≤ U`) remainder bound for `b * d ∣ (n + c₁)`
with `b, d ≤ ⌊N^(1/4)⌋ + 1` coprime to `W`. -/
def H2 : Prop :=
  ∀ (W c₁ c₂ : ℕ), 0 < W → ∀ (r : ZMod W), ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    let U := Nat.sqrt (Nat.sqrt N) + 1
    ((W.totient : ℝ) / (N : ℝ)) *
      ∑ b ∈ (Finset.Icc 1 U).filter (fun b => Nat.Coprime b W),
        ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W),
          Λ b *
            (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) *
                |((N + c₂ : ℕ) : ℝ) / ((W * (b * d) : ℕ) : ℝ) -
                  (((Finset.Ioc 0 N).filter
                    (fun n : ℕ => (n : ZMod W) = r ∧ U < n + c₁ ∧ b * d ∣ (n + c₁))).card : ℝ)| +
              (W.totient : ℝ) / (W : ℝ) *
                ∑ n ∈ (Finset.Ioc 0 N).filter
                    (fun n : ℕ => (n : ZMod W) = r ∧ n + c₁ ≤ U ∧ b * d ∣ (n + c₁)),
                  Λ (n + c₂)) < ε

theorem main : H1 → H2 →
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro hH1 hH2 k m hzero heven hinj hlocal i₁ i₂ hne ε hε
  set Δ : ℕ := if m i₁ ≤ m i₂ then m i₂ - m i₁ else m i₁ - m i₂
  have hΔpos : 0 < Δ := by
    have hneq : m i₁ ≠ m i₂ := fun h => hne (hinj h)
    dsimp [Δ]
    split_ifs <;> omega
  let s₀ : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} :=
    ((Finset.Icc 3 Δ).filter Nat.Prime).attach.map
      ⟨fun x : {n : ℕ // n ∈ (Finset.Icc 3 Δ).filter Nat.Prime} =>
          ⟨x.1, (Finset.mem_filter.mp x.2).2, (Finset.mem_Icc.mp (Finset.mem_filter.mp x.2).1).1⟩,
       fun x y h => Subtype.ext (Subtype.mk.inj h)⟩
  filter_upwards [eventually_ge_atTop s₀] with s hs
  intro W r hr
  have hWpos : 0 < W := by
    dsimp [W]
    have hprod : 0 < ∏ q ∈ s, (q : ℕ) :=
      Finset.prod_pos fun q _ => q.2.1.pos
    omega
  have hWtot_pos : (0 : ℝ) < (W.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hWpos
  have hWtot_le : (W.totient : ℝ) / (W : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hWpos)]
    exact_mod_cast Nat.totient_le W
  have hΔ_cop : ∀ q, Nat.Coprime q W → Nat.Coprime Δ q := by
    intro q hcop
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
    have hpΔ : p ∣ Δ := dvd_trans hpdvd (Nat.gcd_dvd_left Δ q)
    have hpq : p ∣ q := dvd_trans hpdvd (Nat.gcd_dvd_right Δ q)
    have hpW : p ∣ W := by
      by_cases hp2 : p = 2
      · rw [hp2]; exact dvd_mul_right 2 _
      · have hp3 : 3 ≤ p := by
          have := hp.two_le
          omega
        have hp_le : p ≤ Δ := Nat.le_of_dvd hΔpos hpΔ
        let pq : {q : ℕ // q.Prime ∧ 3 ≤ q} := ⟨p, hp, hp3⟩
        have hpq_s0 : pq ∈ s₀ := by
          simp only [s₀, Finset.mem_map, Finset.mem_attach, true_and,
            Subtype.exists, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨p, ⟨⟨hp3, hp_le⟩, hp⟩, rfl⟩
        have hpq_s : pq ∈ s := hs hpq_s0
        exact dvd_mul_of_dvd_right
          (Finset.dvd_prod_of_mem (fun q : {q : ℕ // q.Prime ∧ 3 ≤ q} => (q : ℕ)) hpq_s) 2
    exact hp.not_dvd_one (hcop.symm ▸ Nat.dvd_gcd hpW hpq)
  have hBV := hH1 W (m i₂) hWpos (ε / (3 * (W.totient : ℝ))) (by positivity)
  have hAP := hH2 W (m i₁) (m i₂) hWpos r (ε / 3) (by positivity)
  set K_tail : ℝ := ∑ k ∈ Finset.Ioc 0 (m i₂), Λ k
  have hK_tail_nonneg : 0 ≤ K_tail := Finset.sum_nonneg fun k _ => vonMangoldt_nonneg
  have htail := eventually_u_cube_div_lt ((W.totient : ℝ) * K_tail) (ε / 3) (by positivity) (by positivity)
  filter_upwards [hBV, hAP, htail, eventually_ge_atTop 1] with N hBVN hAPN htailN hN1
  set U := Nat.sqrt (Nat.sqrt N) + 1
  set S := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
  set D := (Finset.Icc 1 U).filter (fun x => Nat.Coprime x W)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hCRT_each : ∀ b ∈ D, ∀ d ∈ D, ∃ a : ℕ, Nat.Coprime a (W * (b * d)) ∧
      ∀ n : ℕ, ((n : ZMod W) = r ∧ b * d ∣ (n + m i₁)) ↔
        ((n + m i₂ : ℕ) : ZMod (W * (b * d))) = (a : ZMod (W * (b * d))) := by
    intro b hb d hd
    have hb1 : 0 < b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
    have hd1 : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hcop_b : Nat.Coprime b W := (Finset.mem_filter.mp hb).2
    have hcop_d : Nat.Coprime d W := (Finset.mem_filter.mp hd).2
    have hcop_bd : Nat.Coprime (b * d) W := hcop_b.mul_left hcop_d
    exact crt_coprime_residue hWpos (Nat.mul_pos hb1 hd1) hcop_bd r (hr i₂) (hΔ_cop (b * d) hcop_bd)
  let a_of : ℕ → ℕ → ℕ := fun b d =>
    if h : b ∈ D ∧ d ∈ D then (hCRT_each b h.1 d h.2).choose else 1
  have ha_cop : ∀ b d, Nat.Coprime (a_of b d) (W * (b * d)) := by
    intro b d
    dsimp [a_of]
    split_ifs with h
    · exact (hCRT_each b h.1 d h.2).choose_spec.1
    · exact Nat.coprime_one_left _
  have ha_iff : ∀ b ∈ D, ∀ d ∈ D, ∀ n : ℕ,
      ((n : ZMod W) = r ∧ b * d ∣ (n + m i₁)) ↔
        ((n + m i₂ : ℕ) : ZMod (W * (b * d))) = (a_of b d : ZMod (W * (b * d))) := by
    intro b hb d hd n
    have h : b ∈ D ∧ d ∈ D := ⟨hb, hd⟩
    simpa [a_of, h] using (hCRT_each b hb d hd).choose_spec.2 n
  have hsplit_bd : ∀ b ∈ D, ∀ d ∈ D,
      |∑ n ∈ S.filter (fun n => U < n + m i₁ ∧ b * d ∣ (n + m i₁)),
          ((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) -
            ((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ))| ≤
        (W.totient : ℝ) / (W : ℝ) *
          |(∑ k ∈ (Finset.Ioc 0 (N + m i₂)).filter
              (fun k : ℕ => (k : ZMod (W * (b * d))) = (a_of b d : ZMod (W * (b * d)))), Λ k) -
            ((N + m i₂ : ℕ) : ℝ) / ((W * (b * d)).totient : ℝ)| +
        (W.totient : ℝ) / (W : ℝ) * K_tail +
        (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) *
            |((N + m i₂ : ℕ) : ℝ) / ((W * (b * d) : ℕ) : ℝ) -
              (((Finset.Ioc 0 N).filter
                (fun n : ℕ => (n : ZMod W) = r ∧ U < n + m i₁ ∧ b * d ∣ (n + m i₁))).card : ℝ)| +
          (W.totient : ℝ) / (W : ℝ) *
            ∑ n ∈ (Finset.Ioc 0 N).filter
                (fun n : ℕ => (n : ZMod W) = r ∧ n + m i₁ ≤ U ∧ b * d ∣ (n + m i₁)),
              Λ (n + m i₂)) := by
    intro b hb d hd
    have hb1 : 0 < b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
    have hd1 : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hbd1 : 0 < b * d := Nat.mul_pos hb1 hd1
    have hcop_bd : Nat.Coprime (b * d) W :=
      (Finset.mem_filter.mp hb).2.mul_left (Finset.mem_filter.mp hd).2
    set F_hi := (Finset.Ioc 0 N).filter
      (fun n : ℕ => (n : ZMod W) = r ∧ U < n + m i₁ ∧ b * d ∣ (n + m i₁))
    set F_lo := (Finset.Ioc 0 N).filter
      (fun n : ℕ => (n : ZMod W) = r ∧ n + m i₁ ≤ U ∧ b * d ∣ (n + m i₁))
    set F_all := (Finset.Ioc 0 N).filter
      (fun n : ℕ => (n : ZMod W) = r ∧ b * d ∣ (n + m i₁))
    set P : ℕ → Prop := fun k => (k : ZMod (W * (b * d))) = (a_of b d : ZMod (W * (b * d)))
    have hF_hi_eq : S.filter (fun n => U < n + m i₁ ∧ b * d ∣ (n + m i₁)) = F_hi := by
      ext n
      simp only [S, F_hi, Finset.mem_filter]
      tauto
    have hF_split : ∑ n ∈ F_all, Λ (n + m i₂) =
        (∑ n ∈ F_hi, Λ (n + m i₂)) + (∑ n ∈ F_lo, Λ (n + m i₂)) := by
      have hunion : F_all = F_hi ∪ F_lo := by
        ext n
        simp only [F_all, F_hi, F_lo, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨hn, hrn, hdvd⟩
          by_cases hlt : U < n + m i₁
          · exact Or.inl ⟨hn, hrn, hlt, hdvd⟩
          · exact Or.inr ⟨hn, hrn, Nat.le_of_not_lt hlt, hdvd⟩
        · rintro (⟨hn, hrn, _, hdvd⟩ | ⟨hn, hrn, _, hdvd⟩) <;> exact ⟨hn, hrn, hdvd⟩
      have hdisj : Disjoint F_hi F_lo := by
        rw [Finset.disjoint_left]
        intro n h1 h2
        simp only [F_hi, F_lo, Finset.mem_filter] at h1 h2
        omega
      rw [hunion, Finset.sum_union hdisj]
    have hbij : ∑ n ∈ F_all, Λ (n + m i₂) =
        ∑ k ∈ (Finset.Ioc (m i₂) (N + m i₂)).filter P, Λ k := by
      refine Finset.sum_bij (fun n _ => n + m i₂) ?_ ?_ ?_ ?_
      · intro n hn
        simp only [F_all, Finset.mem_filter, Finset.mem_Ioc] at hn ⊢
        exact ⟨⟨by omega, by omega⟩, (ha_iff b hb d hd n).mp hn.2⟩
      · intro n₁ _ n₂ _ h; omega
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_Ioc] at hk
        refine ⟨k - m i₂, ?_, by omega⟩
        simp only [F_all, Finset.mem_filter, Finset.mem_Ioc]
        have hadd : k - m i₂ + m i₂ = k := by omega
        exact ⟨⟨by omega, by omega⟩, (ha_iff b hb d hd (k - m i₂)).mpr (by rw [hadd]; exact hk.2)⟩
      · intro _ _; rfl
    have hIoc_split :
        (∑ k ∈ (Finset.Ioc 0 (N + m i₂)).filter P, Λ k) =
          (∑ k ∈ (Finset.Ioc 0 (m i₂)).filter P, Λ k) +
          (∑ k ∈ (Finset.Ioc (m i₂) (N + m i₂)).filter P, Λ k) := by
      have hunion : Finset.Ioc 0 (N + m i₂) =
          Finset.Ioc 0 (m i₂) ∪ Finset.Ioc (m i₂) (N + m i₂) := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Ioc 0 (m i₂)) (Finset.Ioc (m i₂) (N + m i₂)) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_Ioc] at hk1 hk2; omega
      rw [hunion, Finset.filter_union,
        Finset.sum_union (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    have htot_eq :
        (W.totient : ℝ) / (W : ℝ) * (((N + m i₂ : ℕ) : ℝ) / ((W * (b * d)).totient : ℝ)) =
          ((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) *
            (((N + m i₂ : ℕ) : ℝ) / ((W * (b * d) : ℕ) : ℝ)) := by
      rw [Nat.totient_mul hcop_bd.symm]
      have hWt0 : (W.totient : ℝ) ≠ 0 := hWtot_pos.ne'
      have hbdt0 : ((b * d).totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hbd1).ne'
      have hW0 : (W : ℝ) ≠ 0 := by exact_mod_cast hWpos.ne'
      have hbd0 : ((b * d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hbd1.ne'
      push_cast
      field_simp [hWt0, hbdt0, hW0, hbd0]
    have hrew :
        ∑ n ∈ F_hi, ((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) -
            ((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ)) =
          (W.totient : ℝ) / (W : ℝ) *
            ((∑ k ∈ (Finset.Ioc 0 (N + m i₂)).filter P, Λ k) -
              ((N + m i₂ : ℕ) : ℝ) / ((W * (b * d)).totient : ℝ)) -
          (W.totient : ℝ) / (W : ℝ) * (∑ k ∈ (Finset.Ioc 0 (m i₂)).filter P, Λ k) -
          (W.totient : ℝ) / (W : ℝ) * (∑ n ∈ F_lo, Λ (n + m i₂)) +
          ((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) *
            (((N + m i₂ : ℕ) : ℝ) / ((W * (b * d) : ℕ) : ℝ) - (F_hi.card : ℝ)) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
        mul_comm (F_hi.card : ℝ)]
      have hhi : ∑ n ∈ F_hi, Λ (n + m i₂) =
          (∑ k ∈ (Finset.Ioc 0 (N + m i₂)).filter P, Λ k) -
            (∑ k ∈ (Finset.Ioc 0 (m i₂)).filter P, Λ k) -
            (∑ n ∈ F_lo, Λ (n + m i₂)) := by
        linarith [hF_split, hbij, hIoc_split]
      rw [hhi]
      linear_combination htot_eq
    rw [hF_hi_eq, hrew]
    have htail_le : ∑ k ∈ (Finset.Ioc 0 (m i₂)).filter P, Λ k ≤ K_tail :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => vonMangoldt_nonneg
    have htail_nonneg : 0 ≤ ∑ k ∈ (Finset.Ioc 0 (m i₂)).filter P, Λ k :=
      Finset.sum_nonneg fun _ _ => vonMangoldt_nonneg
    have hlo_nonneg : 0 ≤ ∑ n ∈ F_lo, Λ (n + m i₂) :=
      Finset.sum_nonneg fun _ _ => vonMangoldt_nonneg
    have hWratio_nonneg : 0 ≤ (W.totient : ℝ) / (W : ℝ) := by positivity
    have hbdratio_nonneg : 0 ≤ ((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) := by positivity
    set X1 : ℝ := (W.totient : ℝ) / (W : ℝ) *
      ((∑ k ∈ (Finset.Ioc 0 (N + m i₂)).filter P, Λ k) -
        ((N + m i₂ : ℕ) : ℝ) / ((W * (b * d)).totient : ℝ))
    set X2 : ℝ := (W.totient : ℝ) / (W : ℝ) * (∑ k ∈ (Finset.Ioc 0 (m i₂)).filter P, Λ k)
    set X3 : ℝ := (W.totient : ℝ) / (W : ℝ) * (∑ n ∈ F_lo, Λ (n + m i₂))
    set X4 : ℝ := ((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) *
      (((N + m i₂ : ℕ) : ℝ) / ((W * (b * d) : ℕ) : ℝ) - (F_hi.card : ℝ))
    have htri : |X1 - X2 - X3 + X4| ≤ |X1| + |X2| + |X3| + |X4| := by
      have h1 := abs_add_le (X1 - X2 - X3) X4
      have h2 := abs_sub (X1 - X2) X3
      have h3 := abs_sub X1 X2
      linarith
    have hX1 : |X1| = (W.totient : ℝ) / (W : ℝ) *
        |(∑ k ∈ (Finset.Ioc 0 (N + m i₂)).filter P, Λ k) -
          ((N + m i₂ : ℕ) : ℝ) / ((W * (b * d)).totient : ℝ)| := by
      dsimp [X1]; rw [abs_mul, abs_of_nonneg hWratio_nonneg]
    have hX2 : |X2| ≤ (W.totient : ℝ) / (W : ℝ) * K_tail := by
      dsimp [X2]
      rw [abs_mul, abs_of_nonneg hWratio_nonneg, abs_of_nonneg htail_nonneg]
      exact mul_le_mul_of_nonneg_left htail_le hWratio_nonneg
    have hX3 : |X3| = (W.totient : ℝ) / (W : ℝ) * (∑ n ∈ F_lo, Λ (n + m i₂)) := by
      dsimp [X3]; rw [abs_mul, abs_of_nonneg hWratio_nonneg, abs_of_nonneg hlo_nonneg]
    have hX4 : |X4| = ((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) *
        |((N + m i₂ : ℕ) : ℝ) / ((W * (b * d) : ℕ) : ℝ) - (F_hi.card : ℝ)| := by
      dsimp [X4]; rw [abs_mul, abs_of_nonneg hbdratio_nonneg]
    linarith
  have hmain_le :
      |((W.totient : ℝ) / (N : ℝ)) *
        ∑ b ∈ D, ∑ d ∈ D, (μ d : ℝ) * Λ b *
          ∑ n ∈ S.filter (fun n => U < n + m i₁ ∧ b * d ∣ (n + m i₁)),
            ((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) -
              ((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ))| ≤
        (W.totient : ℝ) * ((W.totient : ℝ) / (W : ℝ)) *
          ((1 / (N : ℝ)) *
            ∑ b ∈ D, ∑ d ∈ D, Λ b *
              |(∑ k ∈ (Finset.Ioc 0 (N + m i₂)).filter
                  (fun k : ℕ => (k : ZMod (W * (b * d))) = (a_of b d : ZMod (W * (b * d)))), Λ k) -
                ((N + m i₂ : ℕ) : ℝ) / ((W * (b * d)).totient : ℝ)|) +
        ((W.totient : ℝ) / (N : ℝ)) * ((W.totient : ℝ) / (W : ℝ)) * K_tail *
          (∑ b ∈ D, ∑ d ∈ D, Λ b) +
        ((W.totient : ℝ) / (N : ℝ)) *
          ∑ b ∈ D, ∑ d ∈ D, Λ b *
            (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) *
                |((N + m i₂ : ℕ) : ℝ) / ((W * (b * d) : ℕ) : ℝ) -
                  (((Finset.Ioc 0 N).filter
                    (fun n : ℕ => (n : ZMod W) = r ∧ U < n + m i₁ ∧ b * d ∣ (n + m i₁))).card : ℝ)| +
              (W.totient : ℝ) / (W : ℝ) *
                ∑ n ∈ (Finset.Ioc 0 N).filter
                    (fun n : ℕ => (n : ZMod W) = r ∧ n + m i₁ ≤ U ∧ b * d ∣ (n + m i₁)),
                  Λ (n + m i₂)) := by
    have hcoeff_nonneg : 0 ≤ (W.totient : ℝ) / (N : ℝ) := by positivity
    rw [abs_mul, abs_of_nonneg hcoeff_nonneg]
    have hsum_abs :
        |∑ b ∈ D, ∑ d ∈ D, (μ d : ℝ) * Λ b *
          ∑ n ∈ S.filter (fun n => U < n + m i₁ ∧ b * d ∣ (n + m i₁)),
            ((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) -
              ((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ))| ≤
        ∑ b ∈ D, ∑ d ∈ D, Λ b *
          ((W.totient : ℝ) / (W : ℝ) *
            |(∑ k ∈ (Finset.Ioc 0 (N + m i₂)).filter
                (fun k : ℕ => (k : ZMod (W * (b * d))) = (a_of b d : ZMod (W * (b * d)))), Λ k) -
              ((N + m i₂ : ℕ) : ℝ) / ((W * (b * d)).totient : ℝ)| +
           (W.totient : ℝ) / (W : ℝ) * K_tail +
           (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) *
              |((N + m i₂ : ℕ) : ℝ) / ((W * (b * d) : ℕ) : ℝ) -
                (((Finset.Ioc 0 N).filter
                  (fun n : ℕ => (n : ZMod W) = r ∧ U < n + m i₁ ∧ b * d ∣ (n + m i₁))).card : ℝ)| +
            (W.totient : ℝ) / (W : ℝ) *
              ∑ n ∈ (Finset.Ioc 0 N).filter
                  (fun n : ℕ => (n : ZMod W) = r ∧ n + m i₁ ≤ U ∧ b * d ∣ (n + m i₁)),
                Λ (n + m i₂))) := by
      calc
        |∑ b ∈ D, ∑ d ∈ D, (μ d : ℝ) * Λ b *
            ∑ n ∈ S.filter (fun n => U < n + m i₁ ∧ b * d ∣ (n + m i₁)),
              ((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) -
                ((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ))|
            ≤ ∑ b ∈ D, |∑ d ∈ D, (μ d : ℝ) * Λ b *
                ∑ n ∈ S.filter (fun n => U < n + m i₁ ∧ b * d ∣ (n + m i₁)),
                  ((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) -
                    ((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ))| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ b ∈ D, ∑ d ∈ D, |(μ d : ℝ) * Λ b *
                ∑ n ∈ S.filter (fun n => U < n + m i₁ ∧ b * d ∣ (n + m i₁)),
                  ((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) -
                    ((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ))| :=
              Finset.sum_le_sum fun b _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ _ := by
              apply Finset.sum_le_sum
              intro b hb
              apply Finset.sum_le_sum
              intro d hd
              rw [abs_mul, abs_mul, abs_of_nonneg (vonMangoldt_nonneg (n := b))]
              have hμ : |(μ d : ℝ)| ≤ 1 := by
                by_cases hsq : Squarefree d
                · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
                  push_cast
                  rw [abs_pow, abs_neg, abs_one, one_pow]
                · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
                  norm_num
              have hΛb : 0 ≤ Λ b := vonMangoldt_nonneg
              calc
                |(μ d : ℝ)| * Λ b *
                    |∑ n ∈ S.filter (fun n => U < n + m i₁ ∧ b * d ∣ (n + m i₁)),
                      ((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) -
                        ((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ))|
                    ≤ 1 * Λ b *
                        |∑ n ∈ S.filter (fun n => U < n + m i₁ ∧ b * d ∣ (n + m i₁)),
                          ((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) -
                            ((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ))| := by
                      gcongr
                _ = Λ b *
                      |∑ n ∈ S.filter (fun n => U < n + m i₁ ∧ b * d ∣ (n + m i₁)),
                        ((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) -
                          ((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ))| := by ring
                _ ≤ _ := mul_le_mul_of_nonneg_left (hsplit_bd b hb d hd) hΛb
    have hexpand :
        ((W.totient : ℝ) / (N : ℝ)) *
          ∑ b ∈ D, ∑ d ∈ D, Λ b *
            ((W.totient : ℝ) / (W : ℝ) *
              |(∑ k ∈ (Finset.Ioc 0 (N + m i₂)).filter
                  (fun k : ℕ => (k : ZMod (W * (b * d))) = (a_of b d : ZMod (W * (b * d)))), Λ k) -
                ((N + m i₂ : ℕ) : ℝ) / ((W * (b * d)).totient : ℝ)| +
             (W.totient : ℝ) / (W : ℝ) * K_tail +
             (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) *
                |((N + m i₂ : ℕ) : ℝ) / ((W * (b * d) : ℕ) : ℝ) -
                  (((Finset.Ioc 0 N).filter
                    (fun n : ℕ => (n : ZMod W) = r ∧ U < n + m i₁ ∧ b * d ∣ (n + m i₁))).card : ℝ)| +
              (W.totient : ℝ) / (W : ℝ) *
                ∑ n ∈ (Finset.Ioc 0 N).filter
                    (fun n : ℕ => (n : ZMod W) = r ∧ n + m i₁ ≤ U ∧ b * d ∣ (n + m i₁)),
                  Λ (n + m i₂))) =
          (W.totient : ℝ) * ((W.totient : ℝ) / (W : ℝ)) *
            ((1 / (N : ℝ)) *
              ∑ b ∈ D, ∑ d ∈ D, Λ b *
                |(∑ k ∈ (Finset.Ioc 0 (N + m i₂)).filter
                    (fun k : ℕ => (k : ZMod (W * (b * d))) = (a_of b d : ZMod (W * (b * d)))), Λ k) -
                  ((N + m i₂ : ℕ) : ℝ) / ((W * (b * d)).totient : ℝ)|) +
          ((W.totient : ℝ) / (N : ℝ)) * ((W.totient : ℝ) / (W : ℝ)) * K_tail *
            (∑ b ∈ D, ∑ d ∈ D, Λ b) +
          ((W.totient : ℝ) / (N : ℝ)) *
            ∑ b ∈ D, ∑ d ∈ D, Λ b *
              (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) *
                  |((N + m i₂ : ℕ) : ℝ) / ((W * (b * d) : ℕ) : ℝ) -
                    (((Finset.Ioc 0 N).filter
                      (fun n : ℕ => (n : ZMod W) = r ∧ U < n + m i₁ ∧ b * d ∣ (n + m i₁))).card : ℝ)| +
                (W.totient : ℝ) / (W : ℝ) *
                  ∑ n ∈ (Finset.Ioc 0 N).filter
                      (fun n : ℕ => (n : ZMod W) = r ∧ n + m i₁ ≤ U ∧ b * d ∣ (n + m i₁)),
                    Λ (n + m i₂)) := by
      have hdist : ∀ b d : ℕ,
          Λ b *
            ((W.totient : ℝ) / (W : ℝ) *
              |(∑ k ∈ (Finset.Ioc 0 (N + m i₂)).filter
                  (fun k : ℕ => (k : ZMod (W * (b * d))) = (a_of b d : ZMod (W * (b * d)))), Λ k) -
                ((N + m i₂ : ℕ) : ℝ) / ((W * (b * d)).totient : ℝ)| +
             (W.totient : ℝ) / (W : ℝ) * K_tail +
             (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) *
                |((N + m i₂ : ℕ) : ℝ) / ((W * (b * d) : ℕ) : ℝ) -
                  (((Finset.Ioc 0 N).filter
                    (fun n : ℕ => (n : ZMod W) = r ∧ U < n + m i₁ ∧ b * d ∣ (n + m i₁))).card : ℝ)| +
              (W.totient : ℝ) / (W : ℝ) *
                ∑ n ∈ (Finset.Ioc 0 N).filter
                    (fun n : ℕ => (n : ZMod W) = r ∧ n + m i₁ ≤ U ∧ b * d ∣ (n + m i₁)),
                  Λ (n + m i₂))) =
          (W.totient : ℝ) / (W : ℝ) *
            (Λ b *
              |(∑ k ∈ (Finset.Ioc 0 (N + m i₂)).filter
                  (fun k : ℕ => (k : ZMod (W * (b * d))) = (a_of b d : ZMod (W * (b * d)))), Λ k) -
                ((N + m i₂ : ℕ) : ℝ) / ((W * (b * d)).totient : ℝ)|) +
          ((W.totient : ℝ) / (W : ℝ) * K_tail) * Λ b +
          Λ b *
            (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) *
                |((N + m i₂ : ℕ) : ℝ) / ((W * (b * d) : ℕ) : ℝ) -
                  (((Finset.Ioc 0 N).filter
                    (fun n : ℕ => (n : ZMod W) = r ∧ U < n + m i₁ ∧ b * d ∣ (n + m i₁))).card : ℝ)| +
              (W.totient : ℝ) / (W : ℝ) *
                ∑ n ∈ (Finset.Ioc 0 N).filter
                    (fun n : ℕ => (n : ZMod W) = r ∧ n + m i₁ ≤ U ∧ b * d ∣ (n + m i₁)),
                  Λ (n + m i₂)) := by
        intro b d; ring
      simp_rw [hdist, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    calc
      ((W.totient : ℝ) / (N : ℝ)) *
          |∑ b ∈ D, ∑ d ∈ D, (μ d : ℝ) * Λ b *
            ∑ n ∈ S.filter (fun n => U < n + m i₁ ∧ b * d ∣ (n + m i₁)),
              ((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) -
                ((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ))|
          ≤ ((W.totient : ℝ) / (N : ℝ)) * _ := mul_le_mul_of_nonneg_left hsum_abs hcoeff_nonneg
      _ = _ := hexpand
  -- Term 1: BV bound
  have hT1 :
      (W.totient : ℝ) * ((W.totient : ℝ) / (W : ℝ)) *
        ((1 / (N : ℝ)) *
          ∑ b ∈ D, ∑ d ∈ D, Λ b *
            |(∑ k ∈ (Finset.Ioc 0 (N + m i₂)).filter
                (fun k : ℕ => (k : ZMod (W * (b * d))) = (a_of b d : ZMod (W * (b * d)))), Λ k) -
              ((N + m i₂ : ℕ) : ℝ) / ((W * (b * d)).totient : ℝ)|) < ε / 3 := by
    have hBV_inst := hBVN a_of ha_cop
    have hsum_nonneg :
        0 ≤ (1 / (N : ℝ)) *
          ∑ b ∈ D, ∑ d ∈ D, Λ b *
            |(∑ k ∈ (Finset.Ioc 0 (N + m i₂)).filter
                (fun k : ℕ => (k : ZMod (W * (b * d))) = (a_of b d : ZMod (W * (b * d)))), Λ k) -
              ((N + m i₂ : ℕ) : ℝ) / ((W * (b * d)).totient : ℝ)| := by
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun d _ => ?_)
      exact mul_nonneg vonMangoldt_nonneg (abs_nonneg _)
    calc
      (W.totient : ℝ) * ((W.totient : ℝ) / (W : ℝ)) *
          ((1 / (N : ℝ)) *
            ∑ b ∈ D, ∑ d ∈ D, Λ b *
              |(∑ k ∈ (Finset.Ioc 0 (N + m i₂)).filter
                  (fun k : ℕ => (k : ZMod (W * (b * d))) = (a_of b d : ZMod (W * (b * d)))), Λ k) -
                ((N + m i₂ : ℕ) : ℝ) / ((W * (b * d)).totient : ℝ)|)
          ≤ (W.totient : ℝ) * 1 *
              ((1 / (N : ℝ)) *
                ∑ b ∈ D, ∑ d ∈ D, Λ b *
                  |(∑ k ∈ (Finset.Ioc 0 (N + m i₂)).filter
                      (fun k : ℕ => (k : ZMod (W * (b * d))) = (a_of b d : ZMod (W * (b * d)))), Λ k) -
                    ((N + m i₂ : ℕ) : ℝ) / ((W * (b * d)).totient : ℝ)|) := by
            gcongr
      _ = (W.totient : ℝ) *
            ((1 / (N : ℝ)) *
              ∑ b ∈ D, ∑ d ∈ D, Λ b *
                |(∑ k ∈ (Finset.Ioc 0 (N + m i₂)).filter
                    (fun k : ℕ => (k : ZMod (W * (b * d))) = (a_of b d : ZMod (W * (b * d)))), Λ k) -
                  ((N + m i₂ : ℕ) : ℝ) / ((W * (b * d)).totient : ℝ)|) := by ring
      _ < (W.totient : ℝ) * (ε / (3 * (W.totient : ℝ))) :=
            mul_lt_mul_of_pos_left hBV_inst hWtot_pos
      _ = ε / 3 := by field_simp [hWtot_pos.ne']
  -- Term 2: small k ≤ m i₂ tail
  have hT2 :
      ((W.totient : ℝ) / (N : ℝ)) * ((W.totient : ℝ) / (W : ℝ)) * K_tail *
        (∑ b ∈ D, ∑ d ∈ D, Λ b) < ε / 3 := by
    have hD_card : (D.card : ℝ) ≤ (U : ℝ) := by
      have hsub : D.card ≤ (Finset.Icc 1 U).card := Finset.card_le_card (Finset.filter_subset _ _)
      rw [Nat.card_Icc] at hsub
      exact_mod_cast (by omega : D.card ≤ U)
    have hsum_le : ∑ b ∈ D, ∑ d ∈ D, Λ b ≤ (U : ℝ) ^ 3 := by
      calc
        ∑ b ∈ D, ∑ d ∈ D, Λ b
            ≤ ∑ b ∈ D, ∑ _d ∈ D, (U : ℝ) := by
              apply Finset.sum_le_sum
              intro b hb
              apply Finset.sum_le_sum
              intro d _
              have hb1 : 1 ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
              have hbU : b ≤ U := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2
              have hlog_le : Real.log (b : ℝ) ≤ (b : ℝ) := by
                have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
                linarith [Real.log_le_sub_one_of_pos hbpos]
              have hbU_R : (b : ℝ) ≤ (U : ℝ) := by exact_mod_cast hbU
              exact le_trans ArithmeticFunction.vonMangoldt_le_log (le_trans hlog_le hbU_R)
        _ = (D.card : ℝ) * ((D.card : ℝ) * (U : ℝ)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (U : ℝ) * ((U : ℝ) * (U : ℝ)) := by gcongr
        _ = (U : ℝ) ^ 3 := by ring
    calc
      ((W.totient : ℝ) / (N : ℝ)) * ((W.totient : ℝ) / (W : ℝ)) * K_tail *
          (∑ b ∈ D, ∑ d ∈ D, Λ b)
          ≤ ((W.totient : ℝ) / (N : ℝ)) * 1 * K_tail * ((U : ℝ) ^ 3) := by
            gcongr
      _ = ((W.totient : ℝ) * K_tail) * (((U : ℝ) ^ 3) / (N : ℝ)) := by ring
      _ < ε / 3 := htailN
  -- Term 3: H2 bound
  have hT3 :
      ((W.totient : ℝ) / (N : ℝ)) *
        ∑ b ∈ D, ∑ d ∈ D, Λ b *
          (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) *
              |((N + m i₂ : ℕ) : ℝ) / ((W * (b * d) : ℕ) : ℝ) -
                (((Finset.Ioc 0 N).filter
                  (fun n : ℕ => (n : ZMod W) = r ∧ U < n + m i₁ ∧ b * d ∣ (n + m i₁))).card : ℝ)| +
            (W.totient : ℝ) / (W : ℝ) *
              ∑ n ∈ (Finset.Ioc 0 N).filter
                  (fun n : ℕ => (n : ZMod W) = r ∧ n + m i₁ ≤ U ∧ b * d ∣ (n + m i₁)),
                Λ (n + m i₂)) < ε / 3 := hAPN
  linarith

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
