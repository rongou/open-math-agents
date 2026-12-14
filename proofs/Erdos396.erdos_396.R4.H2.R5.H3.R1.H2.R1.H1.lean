import OMAReductions.R_Erdos396_erdos_396_R4_H2_R5_H3_R1_H2_R1
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R9.H2.R1.H2.R1.H1

For any fixed digit depth `R`, prime `p ∈ (Q, Y]` (`p ≥ 3`, `Nat.Coprime M (p ^ (R + 1))`),
and shift `i ≤ k`, the residue `r = (M * (t + 1) - 1 - i) % p ^ (R + 1)` determines both
`p ∣ M * (t + 1) - 1 - i` and all base-`p` digits `1 ≤ s ≤ R`. By induction on `R`, at most
`((p + 1) / 2) ^ R` residues `r < p ^ (R + 1)` have `r % p = 0` and all digits `< p / 2`.
Since `Nat.Coprime (p ^ (R + 1)) M`, each residue hits at most `T / p ^ (R + 1) + 1` values
of `t < T`. Because `((p + 1) / 2) / p ≤ 2 / 3` for every `p ≥ 3`, choosing `R` so that
`(k + 1) * Y * (2 / 3) ^ R ≤ η / 2` and `T₁` so that `(k + 1) * Y * Y ^ R ≤ (η / 2) * T₁`
yields `(bad_med.card : ℝ) ≤ η * T` for all `T ≥ T₁`.
-/

open Finset
open scoped Classical

private lemma card_filter_modEq_le (T q r : ℕ) (_hq : 0 < q) :
    ((Finset.range T).filter (fun t => t % q = r)).card ≤ T / q + 1 := by
  let f : ℕ → ℕ := fun t => t / q
  have hinj : Set.InjOn f ((Finset.range T).filter (fun t => t % q = r)) := by
    intro a ha b hb hab
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    dsimp only [f] at hab
    rw [← Nat.div_add_mod a q, ← Nat.div_add_mod b q, hab, ha', hb']
  have hsub : ((Finset.range T).filter (fun t => t % q = r)).image f ⊆ Finset.range (T / q + 1) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
    have htT : t < T := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
    have hle : t / q ≤ T / q := Nat.div_le_div_right (le_of_lt htT)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
  calc ((Finset.range T).filter (fun t => t % q = r)).card
      = (((Finset.range T).filter (fun t => t % q = r)).image f).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (T / q + 1)).card := Finset.card_le_card hsub
    _ = T / q + 1 := Finset.card_range _

private lemma digit_mod_pow (x p s R : ℕ) (hs : s ≤ R) :
    ((x % p ^ (R + 1)) / p ^ s) % p = (x / p ^ s) % p := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · have hpow : p ^ (R + 1) = p ^ s * (p * p ^ (R - s)) := by
      have h : R + 1 = s + (1 + (R - s)) := by omega
      conv_lhs => rw [h, pow_add, pow_add, pow_one]
    have h1 : x = p ^ (R + 1) * (x / p ^ (R + 1)) + x % p ^ (R + 1) := (Nat.div_add_mod x _).symm
    have hdiv : x / p ^ s = p * (p ^ (R - s) * (x / p ^ (R + 1))) + (x % p ^ (R + 1)) / p ^ s := by
      have hpos : 0 < p ^ s := pow_pos hp s
      have h1' : x = p ^ s * (p * (p ^ (R - s) * (x / p ^ (R + 1)))) + x % p ^ (R + 1) := by
        calc x = p ^ (R + 1) * (x / p ^ (R + 1)) + x % p ^ (R + 1) := h1
          _ = p ^ s * (p * (p ^ (R - s) * (x / p ^ (R + 1)))) + x % p ^ (R + 1) := by
            rw [hpow]; ring
      conv_lhs => rw [h1']
      rw [Nat.mul_add_div hpos]
    rw [hdiv, Nat.mul_add_mod]

private lemma goodRem_card_le (p R : ℕ) (hp : 3 ≤ p) :
    ((Finset.range (p ^ (R + 1))).filter
      (fun r => r % p = 0 ∧ ∀ s ∈ Finset.Icc 1 R, 2 * ((r / p ^ s) % p) < p)).card ≤
    ((p + 1) / 2) ^ R := by
  induction R with
  | zero =>
    have hsub : (Finset.range (p ^ (0 + 1))).filter
        (fun r => r % p = 0 ∧ ∀ s ∈ Finset.Icc 1 0, 2 * ((r / p ^ s) % p) < p) ⊆ {0} := by
      intro r hr
      simp only [Finset.mem_filter] at hr
      rcases hr with ⟨hrlt, hmod, _⟩
      have hrp : r < p := by simpa using Finset.mem_range.mp hrlt
      rw [Nat.mod_eq_of_lt hrp] at hmod
      exact Finset.mem_singleton.mpr hmod
    refine (Finset.card_le_card (t := {0}) ?_).trans (by simp)
    convert hsub
  | succ R ih =>
    let S := (Finset.range (p ^ (R + 2))).filter
      (fun r => r % p = 0 ∧ ∀ s ∈ Finset.Icc 1 (R + 1), 2 * ((r / p ^ s) % p) < p)
    let Tset := (Finset.range (p ^ (R + 1))).filter
      (fun r => r % p = 0 ∧ ∀ s ∈ Finset.Icc 1 R, 2 * ((r / p ^ s) % p) < p)
    let f : ℕ → ℕ × ℕ := fun r => (r / p ^ (R + 1), r % p ^ (R + 1))
    have hinj : Set.InjOn f (S : Set ℕ) := by
      intro a _ b _ hab
      dsimp only [f] at hab
      have h1 : a / p ^ (R + 1) = b / p ^ (R + 1) := congrArg Prod.fst hab
      have h2 : a % p ^ (R + 1) = b % p ^ (R + 1) := congrArg Prod.snd hab
      rw [← Nat.div_add_mod a (p ^ (R + 1)), ← Nat.div_add_mod b (p ^ (R + 1)), h1, h2]
    have hmaps : S.image f ⊆ Finset.range ((p + 1) / 2) ×ˢ Tset := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨r, hr, rfl⟩
      simp only [S, Finset.mem_filter] at hr
      rcases hr with ⟨hrlt, hrmod, hrdig⟩
      have hrlt' : r < p ^ (R + 2) := Finset.mem_range.mp hrlt
      have htop_lt : r / p ^ (R + 1) < p := by
        rw [Nat.div_lt_iff_lt_mul (pow_pos (by omega) (R + 1))]
        simpa [pow_succ'] using hrlt'
      have htop_dig := hrdig (R + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      rw [Nat.mod_eq_of_lt htop_lt] at htop_dig
      dsimp only [f]
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      simp only [Tset, Finset.mem_filter]
      refine ⟨Finset.mem_range.mpr (Nat.mod_lt r (pow_pos (by omega) (R + 1))), ?_, ?_⟩
      · have hdvd : p ∣ p ^ (R + 1) := dvd_pow_self p (Nat.succ_ne_zero R)
        rw [Nat.mod_mod_of_dvd r hdvd]
        exact hrmod
      · intro s hs
        have hs1 := (Finset.mem_Icc.mp hs).1
        have hsR := (Finset.mem_Icc.mp hs).2
        rw [digit_mod_pow r p s R hsR]
        exact hrdig s (Finset.mem_Icc.mpr ⟨hs1, by omega⟩)
    calc S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range ((p + 1) / 2) ×ˢ Tset).card := Finset.card_le_card hmaps
      _ = ((p + 1) / 2) * Tset.card := by rw [Finset.card_product, Finset.card_range]
      _ ≤ ((p + 1) / 2) * ((p + 1) / 2) ^ R := Nat.mul_le_mul_left _ ih
      _ = ((p + 1) / 2) ^ (R + 1) := by rw [pow_succ']

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R5_H3_R1_H2_R1.H1 := by
  intro k B Q Y M η hη hB2 h2kB hBQ hQY hM hM_smooth
  -- Pick R such that ((k + 1) * (Y + 1) : ℝ) * (2 / 3) ^ R ≤ η / 2
  have hC_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) * ((Y + 1 : ℕ) : ℝ) := by positivity
  have htarget_pos : (0 : ℝ) < (η / 2) / (((k + 1 : ℕ) : ℝ) * ((Y + 1 : ℕ) : ℝ)) := by positivity
  obtain ⟨R, hR⟩ := exists_pow_lt_of_lt_one htarget_pos (show (2 / 3 : ℝ) < 1 by norm_num)
  have hR_bound : ((k + 1 : ℕ) : ℝ) * ((Y + 1 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ R ≤ η / 2 := by
    have h1 := (lt_div_iff₀' hC_pos).mp hR
    linarith
  -- Pick T₁ such that ((k + 1) * (Y + 1) : ℝ) * (Y : ℝ) ^ R ≤ (η / 2) * T₁
  obtain ⟨T1, hT1⟩ := exists_nat_gt ((((k + 1 : ℕ) : ℝ) * ((Y + 1 : ℕ) : ℝ) * ((Y : ℝ) ^ R)) / (η / 2))
  refine ⟨T1, fun T hTT1 => ?_⟩
  let P : Finset ℕ := (Finset.Ioc Q Y).filter Nat.Prime
  let bad_ip : ℕ → ℕ → Finset ℕ := fun i p =>
    (Finset.range T).filter (fun t =>
      p ∣ M * (t + 1) - 1 - i ∧ ∀ s ∈ Finset.Icc 1 R, 2 * (((M * (t + 1) - 1 - i) / p ^ s) % p) < p)
  let bad_med : Finset ℕ :=
    (Finset.range (k + 1)).biUnion fun i => P.biUnion fun p => bad_ip i p
  refine ⟨bad_med, ?_, ?_⟩
  · have hP_card : P.card ≤ Y + 1 := by
      calc P.card ≤ (Finset.Ioc Q Y).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = Y - Q := Nat.card_Ioc Q Y
        _ ≤ Y + 1 := by omega
    have hbad_ip_le : ∀ i ∈ Finset.range (k + 1), ∀ p ∈ P,
        ((bad_ip i p).card : ℝ) ≤ (T : ℝ) * (2 / 3 : ℝ) ^ R + (Y : ℝ) ^ R := by
      intro i hi p hpP
      have hik : i ≤ k := by have := Finset.mem_range.mp hi; omega
      have hp : p.Prime := (Finset.mem_filter.mp hpP).2
      have hpQ : Q < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpP).1).1
      have hpY : p ≤ Y := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpP).1).2
      have hp3 : 3 ≤ p := by omega
      let q : ℕ := p ^ (R + 1)
      have hq_pos : 0 < q := pow_pos hp.pos (R + 1)
      let G : Finset ℕ := (Finset.range q).filter
        (fun r => r % p = 0 ∧ ∀ s ∈ Finset.Icc 1 R, 2 * ((r / p ^ s) % p) < p)
      let hit : ℕ → Finset ℕ := fun r =>
        (Finset.range T).filter (fun t => (M * (t + 1) - 1 - i) % q = r)
      have hsub : bad_ip i p ⊆ G.biUnion hit := by
        intro t ht
        simp only [bad_ip, Finset.mem_filter] at ht
        rcases ht with ⟨htT, hpdvd, hdig⟩
        let r : ℕ := (M * (t + 1) - 1 - i) % q
        refine Finset.mem_biUnion.mpr ⟨r, ?_, Finset.mem_filter.mpr ⟨htT, rfl⟩⟩
        simp only [G, Finset.mem_filter]
        refine ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq_pos), ?_, ?_⟩
        · have hdvd : p ∣ q := dvd_pow_self p (Nat.succ_ne_zero R)
          rw [Nat.mod_mod_of_dvd _ hdvd]
          exact Nat.mod_eq_zero_of_dvd hpdvd
        · intro s hs
          have hsR : s ≤ R := (Finset.mem_Icc.mp hs).2
          rw [digit_mod_pow _ p s R hsR]
          exact hdig s hs
      have hcop : Nat.Coprime q M := by
        apply Nat.Coprime.pow_left
        rw [hp.coprime_iff_not_dvd]
        intro hd
        have := hM_smooth p hp hd
        omega
      have hhit_le : ∀ r ∈ G, (hit r).card ≤ T / q + 1 := by
        intro r _
        by_cases hne : (hit r).Nonempty
        · obtain ⟨t0, ht0⟩ := hne
          have ht0_mod : (M * (t0 + 1) - 1 - i) % q = r := (Finset.mem_filter.mp ht0).2
          have hsub_mod : hit r ⊆ (Finset.range T).filter (fun t => t % q = t0 % q) := by
            intro t ht
            rcases Finset.mem_filter.mp ht with ⟨htT, ht_mod⟩
            refine Finset.mem_filter.mpr ⟨htT, ?_⟩
            have hMt : 1 + i ≤ M * (t + 1) := by
              have : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (by omega); omega
            have hMt0 : 1 + i ≤ M * (t0 + 1) := by
              have : M ≤ M * (t0 + 1) := Nat.le_mul_of_pos_right M (by omega); omega
            have hmeq : M * (t + 1) - 1 - i ≡ M * (t0 + 1) - 1 - i [MOD q] :=
              ht_mod.trans ht0_mod.symm
            have hZ : (q : ℤ) ∣ (M : ℤ) * ((t : ℤ) - (t0 : ℤ)) := by
              have hd := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmeq)
              have hc1 : ((M * (t + 1) - 1 - i : ℕ) : ℤ) = (M : ℤ) * ((t : ℤ) + 1) - 1 - (i : ℤ) := by
                rw [Nat.sub_sub, Int.ofNat_sub hMt]; push_cast; ring
              have hc2 : ((M * (t0 + 1) - 1 - i : ℕ) : ℤ) = (M : ℤ) * ((t0 : ℤ) + 1) - 1 - (i : ℤ) := by
                rw [Nat.sub_sub, Int.ofNat_sub hMt0]; push_cast; ring
              rw [hc1, hc2] at hd
              have hd' := dvd_neg.mpr hd
              rwa [show -(((M : ℤ) * ((t0 : ℤ) + 1) - 1 - (i : ℤ)) -
                  ((M : ℤ) * ((t : ℤ) + 1) - 1 - (i : ℤ))) =
                  (M : ℤ) * ((t : ℤ) - (t0 : ℤ)) by ring] at hd'
            have hcopZ : IsCoprime (q : ℤ) (M : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
            have hdZ : (q : ℤ) ∣ (t : ℤ) - (t0 : ℤ) := hcopZ.dvd_of_dvd_mul_left hZ
            exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (by simpa [neg_sub] using dvd_neg.mpr hdZ))
          exact (Finset.card_le_card hsub_mod).trans (card_filter_modEq_le T q (t0 % q) hq_pos)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
          exact Nat.zero_le _
      have hcard_nat : (bad_ip i p).card ≤ ((p + 1) / 2) ^ R * (T / q + 1) := by
        calc (bad_ip i p).card ≤ (G.biUnion hit).card := Finset.card_le_card hsub
          _ ≤ ∑ r ∈ G, (hit r).card := Finset.card_biUnion_le
          _ ≤ ∑ _r ∈ G, (T / q + 1) := Finset.sum_le_sum hhit_le
          _ = G.card * (T / q + 1) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ((p + 1) / 2) ^ R * (T / q + 1) := Nat.mul_le_mul_right _ (goodRem_card_le p R hp3)
      have hdiv_real : ((T / q : ℕ) : ℝ) ≤ (T : ℝ) / (p : ℝ) ^ (R + 1) := by
        rw [le_div_iff₀ (by positivity)]
        have hnat : T / q * q ≤ T := Nat.div_mul_le_self T q
        have hnat' : ((T / q : ℕ) : ℝ) * (q : ℝ) ≤ (T : ℝ) := by exact_mod_cast hnat
        simpa [q] using hnat'
      have hratio : (((p + 1) / 2 : ℕ) : ℝ) / (p : ℝ) ≤ 2 / 3 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hnat : ((p + 1) / 2) * 3 ≤ 2 * p := by omega
        exact_mod_cast hnat
      have hhalf_le_Y : (((p + 1) / 2 : ℕ) : ℝ) ≤ (Y : ℝ) := by
        have : (p + 1) / 2 ≤ Y := by omega
        exact_mod_cast this
      calc ((bad_ip i p).card : ℝ)
          ≤ ((((p + 1) / 2 : ℕ) : ℝ) ^ R) * (((T / q : ℕ) : ℝ) + 1) := by exact_mod_cast hcard_nat
        _ ≤ ((((p + 1) / 2 : ℕ) : ℝ) ^ R) * ((T : ℝ) / (p : ℝ) ^ (R + 1) + 1) := by
            gcongr
        _ = (T : ℝ) / (p : ℝ) * ((((p + 1) / 2 : ℕ) : ℝ) / (p : ℝ)) ^ R +
              ((((p + 1) / 2 : ℕ) : ℝ)) ^ R := by
            rw [pow_succ', div_pow]
            have hp0 : (p : ℝ) ≠ 0 := by positivity
            field_simp
        _ ≤ (T : ℝ) * (2 / 3 : ℝ) ^ R + (Y : ℝ) ^ R := by
            have h1 : (T : ℝ) / (p : ℝ) ≤ (T : ℝ) := div_le_self (by positivity) (by exact_mod_cast hp.one_le)
            have h2 : ((((p + 1) / 2 : ℕ) : ℝ) / (p : ℝ)) ^ R ≤ (2 / 3 : ℝ) ^ R :=
              pow_le_pow_left₀ (by positivity) hratio R
            have h3 : (T : ℝ) / (p : ℝ) * ((((p + 1) / 2 : ℕ) : ℝ) / (p : ℝ)) ^ R ≤
                (T : ℝ) * (2 / 3 : ℝ) ^ R :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
            have h4 : ((((p + 1) / 2 : ℕ) : ℝ)) ^ R ≤ (Y : ℝ) ^ R :=
              pow_le_pow_left₀ (by positivity) hhalf_le_Y R
            linarith
    have htotal_nat : bad_med.card ≤ ∑ i ∈ Finset.range (k + 1), ∑ p ∈ P, (bad_ip i p).card := by
      calc bad_med.card ≤ ∑ i ∈ Finset.range (k + 1), (P.biUnion fun p => bad_ip i p).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ i ∈ Finset.range (k + 1), ∑ p ∈ P, (bad_ip i p).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
    calc (bad_med.card : ℝ)
        ≤ ∑ i ∈ Finset.range (k + 1), ∑ p ∈ P, ((bad_ip i p).card : ℝ) := by
          exact_mod_cast htotal_nat
      _ ≤ ∑ i ∈ Finset.range (k + 1), ∑ _p ∈ P, ((T : ℝ) * (2 / 3 : ℝ) ^ R + (Y : ℝ) ^ R) := by
          apply Finset.sum_le_sum
          intro i hi
          exact Finset.sum_le_sum fun p hp => hbad_ip_le i hi p hp
      _ = ((k + 1 : ℕ) : ℝ) * (P.card : ℝ) * ((T : ℝ) * (2 / 3 : ℝ) ^ R + (Y : ℝ) ^ R) := by
          simp [Finset.sum_const, mul_assoc]
          ring
      _ ≤ ((k + 1 : ℕ) : ℝ) * ((Y + 1 : ℕ) : ℝ) * ((T : ℝ) * (2 / 3 : ℝ) ^ R + (Y : ℝ) ^ R) := by
          gcongr
      _ = (((k + 1 : ℕ) : ℝ) * ((Y + 1 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ R) * (T : ℝ) +
            ((k + 1 : ℕ) : ℝ) * ((Y + 1 : ℕ) : ℝ) * (Y : ℝ) ^ R := by ring
      _ ≤ (η / 2) * (T : ℝ) + (η / 2) * (T : ℝ) := by
          have hpart1 : (((k + 1 : ℕ) : ℝ) * ((Y + 1 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ R) * (T : ℝ) ≤
              (η / 2) * (T : ℝ) :=
            mul_le_mul_of_nonneg_right hR_bound (by positivity)
          have hpart2 : ((k + 1 : ℕ) : ℝ) * ((Y + 1 : ℕ) : ℝ) * (Y : ℝ) ^ R ≤ (η / 2) * (T : ℝ) := by
            have hT1' : ((k + 1 : ℕ) : ℝ) * ((Y + 1 : ℕ) : ℝ) * (Y : ℝ) ^ R < (η / 2) * (T1 : ℝ) := by
              have := (div_lt_iff₀ (show (0 : ℝ) < η / 2 by positivity)).mp hT1
              linarith
            have hTle : (T1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hTT1
            have : (η / 2) * (T1 : ℝ) ≤ (η / 2) * (T : ℝ) := by gcongr
            linarith
          linarith
      _ = η * (T : ℝ) := by ring
  · intro t htT ht_not_bad p hp hpQ hpY
    dsimp only
    intro i hik hpdvd
    by_contra hnone
    push Not at hnone
    apply ht_not_bad
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega), ?_⟩
    refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpQ, hpY⟩, hp⟩, ?_⟩
    simp only [bad_ip, Finset.mem_filter]
    exact ⟨Finset.mem_range.mpr htT, hpdvd, fun s hs => hnone s (Finset.mem_Icc.mp hs).1⟩
