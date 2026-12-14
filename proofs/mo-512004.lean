import OMAStatements.S_mo_512004
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_512004

/-- Embedding of two-variable coefficient functions into iterated power series. -/
noncomputable def embPS (f : FPS2) : PowerSeries (PowerSeries ℚ) :=
  PowerSeries.mk fun i => PowerSeries.mk fun j => f (i, j)

theorem embPS_coeff (f : FPS2) (i j : ℕ) :
    PowerSeries.coeff j (PowerSeries.coeff i (embPS f)) = f (i, j) := by
  simp [embPS, PowerSeries.coeff_mk]

theorem embPS_inj {f g : FPS2} (h : embPS f = embPS g) : f = g := by
  funext p
  obtain ⟨i, j⟩ := p
  rw [← embPS_coeff f i j, ← embPS_coeff g i j, h]

theorem embPS_mul (f g : FPS2) : embPS (fpsMul f g) = embPS f * embPS g := by
  ext i j
  rw [embPS_coeff, PowerSeries.coeff_mul, map_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [fpsMul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [embPS_coeff, embPS_coeff]

theorem embPS_add (f g : FPS2) : embPS (fpsAdd f g) = embPS f + embPS g := by
  ext i j
  simp [embPS_coeff, fpsAdd]

theorem embPS_one : embPS fpsOne = 1 := by
  ext i j
  rw [embPS_coeff, PowerSeries.coeff_one]
  simp only [fpsOne]
  by_cases hi : i = 0
  · subst hi; simp [PowerSeries.coeff_one]
  · simp [hi]

theorem monom_mul_apply (i j : ℕ) (h : FPS2) (p : ℕ × ℕ) :
    fpsMul (fpsMonom i j) h p = if i ≤ p.1 ∧ j ≤ p.2 then h (p.1 - i, p.2 - j) else 0 := by
  simp only [fpsMul, fpsMonom, ite_mul, one_mul, zero_mul]
  split_ifs with hij
  · rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb; simp [hb]
      · intro hj; exact absurd (Finset.mem_range.mpr (by omega)) hj
    · intro a _ ha
      exact Finset.sum_eq_zero fun b _ => by simp [ha]
    · intro hi; exact absurd (Finset.mem_range.mpr (by omega)) hi
  · refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
    rw [Finset.mem_range] at ha hb
    rw [if_neg]
    rintro ⟨rfl, rfl⟩
    exact hij ⟨by omega, by omega⟩

theorem monom_mul_monom (a b c d : ℕ) :
    fpsMul (fpsMonom a b) (fpsMonom c d) = fpsMonom (a + c) (b + d) := by
  funext p
  rw [monom_mul_apply]
  obtain ⟨p1, p2⟩ := p
  simp only [fpsMonom]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem mul_vanish (n : ℕ) (g h : FPS2) (hg : InMaxIdeal n g) (hh : InMaxIdeal n h)
    (i j : ℕ) (hij : i + j < 2 * n) : fpsMul g h (i, j) = 0 := by
  refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
  rw [Finset.mem_range] at ha hb
  simp only
  by_cases hab : a + b < n
  · by_cases hd : n ∣ a + b
    · obtain ⟨c, hc⟩ := hd
      rcases c with _ | c
      · have ha0 : a = 0 := by omega
        have hb0 : b = 0 := by omega
        subst ha0 hb0; rw [hg.2, zero_mul]
      · rw [Nat.mul_succ] at hc; omega
    · rw [hg.1 a b hd, zero_mul]
  · have hlt : i - a + (j - b) < n := by omega
    by_cases hd : n ∣ i - a + (j - b)
    · obtain ⟨c, hc⟩ := hd
      rcases c with _ | c
      · have ha0 : i - a = 0 := by omega
        have hb0 : j - b = 0 := by omega
        rw [ha0, hb0, hh.2, mul_zero]
      · rw [Nat.mul_succ] at hc; omega
    · rw [hh.1 _ _ hd, mul_zero]

theorem sq_vanish (n : ℕ) (f : FPS2) (hf : InMaxIdealSq n f) :
    ∀ i j : ℕ, i + j < 2 * n → f (i, j) = 0 := by
  obtain ⟨k, g, h, hg, hh, rfl⟩ := hf
  intro i j hij
  exact Finset.sum_eq_zero fun idx _ => mul_vanish n _ _ (hg idx) (hh idx) i j hij

theorem gen_mem (n r : ℕ) (hn : 1 ≤ n) (hr : r ≤ n) : InMaxIdeal n (veroneseGen n r) := by
  refine ⟨fun i j hd => ?_, ?_⟩
  · simp only [veroneseGen, fpsMonom]
    rw [if_neg]
    rintro ⟨rfl, rfl⟩
    exact hd (by rw [Nat.sub_add_cancel hr])
  · simp only [veroneseGen, fpsMonom]
    rw [if_neg]
    omega

theorem decomp (n : ℕ) (hn : 1 ≤ n) (f : FPS2) (hf : InVeroneseRing n f)
    (hv : ∀ i j : ℕ, i + j < 2 * n → f (i, j) = 0) :
    ∃ h0 hn : FPS2, InMaxIdeal n h0 ∧ InMaxIdeal n hn ∧
      f = fpsAdd (fpsMul (veroneseGen n 0) h0) (fpsMul (veroneseGen n n) hn) := by
  refine ⟨fun p => f (p.1 + n, p.2), fun p => if p.1 < n then f (p.1, p.2 + n) else 0,
    ⟨fun i j hd => ?_, ?_⟩, ⟨fun i j hd => ?_, ?_⟩, ?_⟩
  · apply hf
    intro h; apply hd
    have : n ∣ i + n + j - n := Nat.dvd_sub h (dvd_refl n)
    rwa [show i + n + j - n = i + j by omega] at this
  · exact hv _ _ (by simp; omega)
  · simp only
    split_ifs
    · apply hf
      intro h; apply hd
      have : n ∣ i + (j + n) - n := Nat.dvd_sub h (dvd_refl n)
      rwa [show i + (j + n) - n = i + j by omega] at this
    · rfl
  · simp only
    rw [if_pos (by omega)]
    exact hv _ _ (by omega)
  · funext p
    obtain ⟨i, j⟩ := p
    simp only [fpsAdd, veroneseGen, monom_mul_apply, Nat.sub_zero, Nat.sub_self]
    by_cases hi : n ≤ i
    · rw [if_pos ⟨hi, Nat.zero_le _⟩, Nat.sub_add_cancel hi]
      split_ifs with h1 h2
      · omega
      · simp
      · simp
    · rw [if_neg (fun h => hi h.1)]
      split_ifs with h1 h2
      · simp only [zero_add, Nat.sub_add_cancel h1.2]
      · omega
      · simp only [zero_add]
        exact hv _ _ (by simp at h1; omega)

theorem sq_iff (n : ℕ) (hn : 1 ≤ n) (f : FPS2) (hf : InVeroneseRing n f) :
    InMaxIdealSq n f ↔ ∀ i j : ℕ, i + j < 2 * n → f (i, j) = 0 := by
  refine ⟨sq_vanish n f, fun hv => ?_⟩
  obtain ⟨h0, hn', m0, mn, he⟩ := decomp n hn f hf hv
  refine ⟨2, ![veroneseGen n 0, veroneseGen n n], ![h0, hn'], ?_, ?_, ?_⟩
  · intro idx; fin_cases idx
    · exact gen_mem n 0 hn (Nat.zero_le _)
    · exact gen_mem n n hn le_rfl
  · intro idx; fin_cases idx
    · exact m0
    · exact mn
  · rw [he]; funext p
    simp [Fin.sum_univ_two, fpsAdd]

end OMA.S_mo_512004

open OMA.S_mo_512004 in
theorem OMA.solution : type_of% @OMA.S_mo_512004.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    refine ⟨?_, ?_, ?_⟩
    · intro m a ha
      simp only [chartToExp, expToChart]
      refine ⟨by rw [Nat.sub_add_cancel ha]; exact Dvd.intro_left m rfl, ?_⟩
      rw [Nat.sub_add_cancel ha, Nat.mul_div_cancel _ hn]
    · intro i j hd
      simp only [chartToExp, expToChart]
      rw [Nat.div_mul_cancel hd]
      exact ⟨by omega, by rw [Prod.mk.injEq]; omega⟩
    · intro m
      refine ⟨fun r => by omega, fun i j hij => ⟨⟨j, by omega⟩, ⟨by simp; omega, rfl⟩, ?_⟩⟩
      rintro r ⟨-, hr⟩
      ext; exact hr
  · refine ⟨fun f g h => embPS_inj (by rw [embPS_mul, embPS_mul, embPS_mul, embPS_mul, mul_assoc]),
      fun f g => embPS_inj (by rw [embPS_mul, embPS_mul, mul_comm]),
      fun f => embPS_inj (by rw [embPS_mul, embPS_one, one_mul]),
      fun f g h => embPS_inj (by rw [embPS_mul, embPS_add, embPS_add, embPS_mul, embPS_mul, mul_add]),
      fun n => ⟨fun i j _ => rfl, fun i j hd => ?_, fun f g hf hg => ⟨?_, ?_, ?_⟩⟩,
      fun f i j hd => absurd (one_dvd _) hd⟩
    · simp only [fpsOne]
      rw [if_neg]
      rintro ⟨rfl, rfl⟩
      exact hd (dvd_zero n)
    · intro i j hd; simp [fpsAdd, hf i j hd, hg i j hd]
    · intro i j hd; simp [fpsNeg, hf i j hd]
    · intro i j hd
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
      rw [Finset.mem_range] at ha hb
      by_cases h1 : n ∣ a + b
      · have h2 : ¬ n ∣ i - a + (j - b) := by
          intro h2; apply hd
          have := Nat.dvd_add h1 h2
          rwa [show a + b + (i - a + (j - b)) = i + j by omega] at this
        simp only; rw [hg _ _ h2, mul_zero]
      · simp only; rw [hf _ _ h1, zero_mul]
  · intro n r s r' s' hr hs hr' hs' he
    simp only [veroneseGen, monom_mul_monom]
    congr 1; omega
  · simp only [veroneseGen, monom_mul_monom]
  · intro n hn f hf
    exact ⟨sq_iff n hn f hf, decomp n hn f hf⟩
  · intro n hn
    refine ⟨fun f g => rfl, fun c f => rfl, fun v => ⟨⟨fun i j hd => ?_, ?_⟩, ?_⟩, ?_, by omega⟩
    · refine Finset.sum_eq_zero fun r _ => ?_
      simp only [fpsSmul, veroneseGen, fpsMonom]
      rw [if_neg, mul_zero]
      rintro ⟨rfl, rfl⟩
      exact hd (by rw [Nat.sub_add_cancel (Nat.lt_succ_iff.mp r.2)])
    · refine Finset.sum_eq_zero fun r _ => ?_
      simp only [fpsSmul, veroneseGen, fpsMonom]
      rw [if_neg, mul_zero]
      have := r.2
      omega
    · funext r
      simp only [degNMap, degNSection, fpsSmul, veroneseGen, fpsMonom]
      rw [Finset.sum_eq_single r]
      · rw [if_pos ⟨rfl, rfl⟩, mul_one]
      · intro b _ hb
        rw [if_neg, mul_zero]
        rintro ⟨-, h⟩
        exact hb (Fin.ext h.symm)
      · simp
    · intro f hf
      constructor
      · intro h0
        rw [sq_iff n hn f hf.1]
        intro i j hij
        by_cases hd : n ∣ i + j
        · obtain ⟨c, hc⟩ := hd
          rcases c with _ | _ | c
          · have hi : i = 0 := by omega
            have hj : j = 0 := by omega
            subst hi hj; exact hf.2
          · have := congrFun h0 ⟨j, by omega⟩
            simp only [degNMap] at this
            rwa [show n - j = i by omega] at this
          · nlinarith
        · exact hf.1 i j hd
      · intro hs
        funext r
        exact sq_vanish n f hs _ _ (by have := r.2; omega)
  · intro n k hn hk
    exact ⟨by nlinarith, Nat.zero_le _⟩
