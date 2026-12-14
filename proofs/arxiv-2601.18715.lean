import OMAStatements.S_arxiv_2601_18715
import Mathlib

namespace OMA.P_arxiv_2601_18715

open OMA.S_arxiv_2601_18715

/-! ### Part 1: Basic `mex`, `sinkNim`, `wallNim`, and Periodicity Lemmas -/

private lemma mex_not_mem (A : Finset ℕ) : mex A ∉ A :=
  Nat.sInf_mem (Infinite.exists_notMem_finset A)

private lemma q2 (q m : ℕ) : (2 * q + 2) * m = 2 * m + 2 * q * m := by ring
private lemma q3 (q m : ℕ) : (2 * q + 3) * m = 3 * m + 2 * q * m := by ring
private lemma q5 (q m : ℕ) : (5 + 4 * q) * m = 5 * m + 2 * (2 * q * m) := by ring
private lemma c2 (q m k : ℕ) : (2 * (q : ℤ) + 2) * (m : ℤ) + (k : ℤ) = (((2 * q + 2) * m + k : ℕ) : ℤ) := by push_cast; ring
private lemma c3 (q m k : ℕ) : (2 * (q : ℤ) + 3) * (m : ℤ) + (k : ℤ) = (((2 * q + 3) * m + k : ℕ) : ℤ) := by push_cast; ring
private lemma qz (q m : ℕ) : q = 0 → 2 * q * m = 0 := fun h => by simp [h]
private lemma qp (q m : ℕ) : q ≠ 0 → 2 * m ≤ 2 * q * m := fun h => by have h1 : 1 ≤ q := Nat.pos_of_ne_zero h; nlinarith

private lemma mex_le_of_not_mem {A : Finset ℕ} {n : ℕ} (hn : n ∉ A) : mex A ≤ n :=
  Nat.sInf_le hn

private lemma mem_of_lt_mex {A : Finset ℕ} {u : ℕ} (hu : u < mex A) : u ∈ A := by
  by_contra h
  exact absurd (mex_le_of_not_mem h) (by omega)

private lemma mex_eq_iff {A : Finset ℕ} {v : ℕ} :
    mex A = v ↔ v ∉ A ∧ ∀ u < v, u ∈ A := by
  constructor
  · intro h; subst h; exact ⟨mex_not_mem A, fun _ hu => mem_of_lt_mex hu⟩
  · rintro ⟨hv, hlt⟩
    apply le_antisymm (mex_le_of_not_mem hv)
    by_contra h
    exact mex_not_mem A (hlt _ (by omega))

private lemma mex_eq_zero_iff {A : Finset ℕ} : mex A = 0 ↔ 0 ∉ A := by
  rw [mex_eq_iff]; simp

private lemma mex3_eval (a b c : ℕ) :
    mex ({a, b, c} : Finset ℕ) =
      if a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 then 0
      else if a ≠ 1 ∧ b ≠ 1 ∧ c ≠ 1 then 1
      else if a ≠ 2 ∧ b ≠ 2 ∧ c ≠ 2 then 2
      else 3 := by
  split_ifs with h0 h1 h2
  · rw [mex_eq_zero_iff]; simp; omega
  · rw [mex_eq_iff]; refine ⟨by simp; omega, fun u hu => ?_⟩
    have hu0 : u = 0 := by omega
    subst hu0; simp; omega
  · rw [mex_eq_iff]; refine ⟨by simp; omega, fun u hu => ?_⟩
    have hu01 : u = 0 ∨ u = 1 := by omega
    rcases hu01 with rfl | rfl <;> simp <;> omega
  · rw [mex_eq_iff]; refine ⟨by simp; omega, fun u hu => ?_⟩
    have hu012 : u = 0 ∨ u = 1 ∨ u = 2 := by omega
    rcases hu012 with rfl | rfl | rfl <;> simp <;> omega

private lemma sinkNim_succ (m δ x : ℕ) (hm : 1 ≤ m) :
    sinkNim m δ (x + 1) =
      mex {sinkNim m δ (x + 1 - m),
           sinkNim m δ (x + 1 - (m + δ)),
           sinkNim m δ (x + 1 - (2 * m + δ))} := by
  rw [sinkNim]
  exact dif_neg (by omega)

private lemma sinkNim_eq_of_rec (m δ : ℕ) (hm : 1 ≤ m) (f : ℕ → ℕ)
    (hf0 : f 0 = 0)
    (hrec : ∀ x : ℕ, 1 ≤ x →
      f x = mex {f (x - m), f (x - (m + δ)), f (x - (2 * m + δ))}) :
    ∀ x : ℕ, sinkNim m δ x = f x := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rcases x with _ | y
    · rw [sinkNim]; exact hf0.symm
    · rw [sinkNim_succ m δ y hm, hrec (y + 1) (by omega),
          ih (y + 1 - m) (by omega),
          ih (y + 1 - (m + δ)) (by omega),
          ih (y + 1 - (2 * m + δ)) (by omega)]

private lemma sinkNim_ne_zero_of_le (m δ x : ℕ) (hm : 1 ≤ m) (hx1 : 1 ≤ x) (hx2 : x ≤ 2 * m + δ) :
    sinkNim m δ x ≠ 0 := by
  obtain ⟨y, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
  rw [sinkNim_succ m δ y hm, ne_eq, mex_eq_zero_iff]
  push Not
  have hsub : y + 1 - (2 * m + δ) = 0 := by omega
  rw [hsub]
  simp [sinkNim]

private lemma wallNim_zero_iff_sinkNim_zero (m δ : ℕ) (hm : 1 ≤ m) (hδ : 1 ≤ δ) :
    ∀ x : ℕ, wallNim m δ x = 0 ↔ sinkNim m δ (x + (2 * m + δ) + 1) = 0 := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rcases x with _ | y
    · -- `x = 0`: `wallNim m δ 0 = 0`, and `sinkNim m δ (2*m + δ + 1)` has all 3 options in `[1, 2*m + δ]`
      simp only [wallNim, true_iff]
      rw [show 0 + (2 * m + δ) + 1 = (2 * m + δ) + 1 by omega, sinkNim_succ m δ (2 * m + δ) hm, mex_eq_zero_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, ?_, ?_⟩
      · exact (sinkNim_ne_zero_of_le m δ _ hm (by omega) (by omega)).symm
      · exact (sinkNim_ne_zero_of_le m δ _ hm (by omega) (by omega)).symm
      · exact (sinkNim_ne_zero_of_le m δ _ hm (by omega) (by omega)).symm
    · -- `x = y + 1`
      have hwall : wallNim m δ (y + 1) = 0 ↔
          (m ≤ y + 1 → wallNim m δ (y + 1 - m) ≠ 0) ∧
          (m + δ ≤ y + 1 → wallNim m δ (y + 1 - (m + δ)) ≠ 0) ∧
          (2 * m + δ ≤ y + 1 → wallNim m δ (y + 1 - (2 * m + δ)) ≠ 0) := by
        rw [wallNim, dif_neg (by omega), mex_eq_zero_iff]
        simp only [Finset.mem_union, not_or]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          refine ⟨fun hm1 => ?_, fun hm2 => ?_, fun hm3 => ?_⟩
          · rw [if_pos hm1, Finset.mem_singleton] at h1; exact Ne.symm h1
          · rw [if_pos hm2, Finset.mem_singleton] at h2; exact Ne.symm h2
          · rw [if_pos hm3, Finset.mem_singleton] at h3; exact Ne.symm h3
        · rintro ⟨h1, h2, h3⟩
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · split_ifs with hm1
            · rw [Finset.mem_singleton]; exact Ne.symm (h1 hm1)
            · simp
          · split_ifs with hm2
            · rw [Finset.mem_singleton]; exact Ne.symm (h2 hm2)
            · simp
          · split_ifs with hm3
            · rw [Finset.mem_singleton]; exact Ne.symm (h3 hm3)
            · simp
      have hsink : sinkNim m δ (y + 1 + (2 * m + δ) + 1) = 0 ↔
          sinkNim m δ (y + 1 + (2 * m + δ) + 1 - m) ≠ 0 ∧
          sinkNim m δ (y + 1 + (2 * m + δ) + 1 - (m + δ)) ≠ 0 ∧
          sinkNim m δ (y + 1 + (2 * m + δ) + 1 - (2 * m + δ)) ≠ 0 := by
        rw [sinkNim_succ m δ (y + 1 + (2 * m + δ)) hm, mex_eq_zero_iff]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ne_eq]
        tauto
      rw [hwall, hsink]
      have hopt : ∀ s : ℕ, 1 ≤ s → s ≤ 2 * m + δ →
          ((s ≤ y + 1 → wallNim m δ (y + 1 - s) ≠ 0) ↔
           sinkNim m δ (y + 1 + (2 * m + δ) + 1 - s) ≠ 0) := by
        intro s hs1 hs2
        by_cases hsy : s ≤ y + 1
        · have heq : y + 1 + (2 * m + δ) + 1 - s = (y + 1 - s) + (2 * m + δ) + 1 := by omega
          rw [heq, ne_eq, ne_eq, ← ih (y + 1 - s) (by omega)]
          exact ⟨fun h => h hsy, fun h _ => h⟩
        · have hne : sinkNim m δ (y + 1 + (2 * m + δ) + 1 - s) ≠ 0 :=
            sinkNim_ne_zero_of_le m δ _ hm (by omega) (by omega)
          exact ⟨fun _ => hne, fun _ h => absurd h hsy⟩
      have h1 := hopt m hm (by omega)
      have h2 := hopt (m + δ) (by omega) (by omega)
      have h3 := hopt (2 * m + δ) (by omega) le_rfl
      exact and_congr h1 (and_congr h2 h3)

private lemma least_period_of_unique_zero_one (f : ℕ → ℕ) (p : ℕ) (hp : 0 < p)
    (hper : ∀ x : ℕ, 1 ≤ x → f (x + p) = f x)
    (h_at_p : f p = 0 ∧ f (p + 1) = 1)
    (h_uniq : ∀ r : ℕ, 1 ≤ r → r < p → ¬ (f r = 0 ∧ f (r + 1) = 1)) :
    ∀ q : ℕ, 0 < q → (∀ x : ℕ, 1 ≤ x → f (x + q) = f x) → p ≤ q := by
  intro q hq hqper
  by_contra hlt
  have hqp : q < p := by omega
  have hfq : f q = 0 := by
    have h1 := hper q (by omega)
    have h2 := hqper p (by omega)
    rw [Nat.add_comm q p] at h1
    omega
  have hfq1 : f (q + 1) = 1 := by
    have h1 := hqper 1 le_rfl
    have h2 := hper 1 le_rfl
    rw [Nat.add_comm 1 q] at h1
    rw [Nat.add_comm 1 p] at h2
    omega
  exact h_uniq q (by omega) hqp ⟨hfq, hfq1⟩

/-! ### Part 2: Case (i) (`δ % (2 * m) ≤ m`, Linear Period `3m + 2δ - d`) -/

private def w1 (m δ r : ℕ) : ℕ :=
  let d := δ % (2 * m)
  let a := δ / (2 * m) + 1
  if r < 2 * m * a then
    if (r / m) % 2 = 0 then 1 else 2
  else if r < 2 * m * a + d then 3
  else
    if ((r - (2 * m * a + d)) / m) % 2 = 0 then 0 else 3

private def f1 (m δ x : ℕ) : ℕ :=
  let d := δ % (2 * m)
  let p := 3 * m + 2 * δ - d
  if x = 0 then 0 else w1 m δ ((x - 1) % p)

private lemma add_div_parity (t m : ℕ) (hm : 1 ≤ m) :
    ((t + m) / m) % 2 = 1 - (t / m) % 2 := by
  rw [Nat.add_div_right t (by omega)]; omega

private lemma sub_div_parity (t m : ℕ) (hm : 1 ≤ m) (ht : m ≤ t) :
    ((t - m) / m) % 2 = 1 - (t / m) % 2 := by
  have h := add_div_parity (t - m) m hm
  rw [Nat.sub_add_cancel ht] at h; omega

private lemma div_eq_of_bounds (a m d : ℕ) (hm : 1 ≤ m) (hlo : d * m ≤ a) (hhi : a < (d + 1) * m) :
    a / m = d := by
  have h1 := Nat.div_le_div_right (c := m) hlo
  rw [Nat.mul_div_cancel _ (by omega)] at h1
  have h2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hhi
  omega

set_option maxHeartbeats 1000000 in
private lemma case1_main (m δ : ℕ) (hm : 1 ≤ m) (hδ : 1 ≤ δ) (hd : δ % (2 * m) ≤ m) :
    let p := 3 * m + 2 * δ - δ % (2 * m)
    0 < p ∧
    (∀ x : ℕ, 1 ≤ x → sinkNim m δ (x + p) = sinkNim m δ x) ∧
    (∀ q : ℕ, 0 < q → (∀ x : ℕ, 1 ≤ x → sinkNim m δ (x + q) = sinkNim m δ x) → p ≤ q) := by
  set d := δ % (2 * m)
  set q := δ / (2 * m)
  set a := q + 1
  set p := 3 * m + 2 * δ - d
  have hδeq : δ = 2 * m * q + d := by
    have := Nat.div_add_mod δ (2 * m); dsimp only [d, q]; omega
  have h2ma : 2 * m * a = δ - d + 2 * m := by
    dsimp only [a]; rw [Nat.mul_add, Nat.mul_one]; omega
  have h4ma : 4 * m * a = 2 * (2 * m * a) := by ring
  have h2am : 2 * a * m = 2 * m * a := by ring
  have h2a1m : (2 * a - 1) * m = 2 * m * a - m := by rw [Nat.sub_mul, Nat.one_mul, h2am]
  have h2am2 : 2 * (a - 1) * m = 2 * m * a - 2 * m := by
    rw [Nat.mul_sub, Nat.mul_one, Nat.sub_mul, h2am]
  have h2am2_1 : (2 * (a - 1) + 1) * m = 2 * m * a - m := by
    rw [Nat.add_mul, Nat.one_mul, h2am2]; omega
  have hpeq : p = 4 * m * a - m + d := by
    dsimp only [p]; omega
  have ha : 1 ≤ a := Nat.succ_pos q
  have hD1 : ∀ y, 2 * m * a - m ≤ y → y < 2 * m * a → y / m = 2 * a - 1 := fun y h1 h2 =>
    div_eq_of_bounds _ m _ hm (by rw [h2a1m]; omega) (by rw [Nat.sub_add_cancel (by omega)]; omega)
  have hD2 : ∀ y, 2 * m * a - 2 * m ≤ y → y < 2 * m * a - m → y / m = 2 * (a - 1) := fun y h1 h2 =>
    div_eq_of_bounds _ m _ hm (by rw [h2am2]; omega) (by rw [h2am2_1]; omega)
  have hp_pos : 0 < p := by omega
  have hw1_def : ∀ r : ℕ, w1 m δ r =
      if r < 2 * m * a then (if (r / m) % 2 = 0 then 1 else 2)
      else if r < 2 * m * a + d then 3
      else if ((r - (2 * m * a + d)) / m) % 2 = 0 then 0 else 3 := fun _ => rfl
  have hle_s3 : 2 * m + δ = 2 * m * a + d := by omega
  have hle_s2 : m + δ = 2 * m * a - m + d := by omega
  have h_w1_eq : ∀ y : ℕ, 1 ≤ y → f1 m δ y = w1 m δ ((y - 1) % p) := fun y hy => by
    unfold f1; exact if_neg (by omega)
  have hsink : ∀ x, sinkNim m δ x = f1 m δ x := by
    refine sinkNim_eq_of_rec m δ hm (f1 m δ) rfl fun x hx => ?_
    rw [mex3_eval]
    by_cases hsmall : x ≤ 2 * m + δ
    · -- Subcase 1: `1 ≤ x ≤ 2*m + δ`, so `x - (2*m + δ) = 0` (`f1 = 0`)
      have h3 : f1 m δ (x - (2 * m + δ)) = 0 := by
        rw [show x - (2 * m + δ) = 0 by omega]; rfl
      have hr : (x - 1) % p = x - 1 := Nat.mod_eq_of_lt (by omega)
      rw [h_w1_eq x hx, hr, h3]
      by_cases h1 : x - 1 < 2 * m * a
      · -- `(1^m 2^m)^a`
        have hfx : w1 m δ (x - 1) = if ((x - 1) / m) % 2 = 0 then 1 else 2 := by
          rw [hw1_def]; exact if_pos h1
        rw [hfx]
        by_cases hpar : ((x - 1) / m) % 2 = 0
        · -- Value `1`: need `f1 (x - m) ≠ 1` and `f1 (x - (m + δ)) ≠ 1`
          rw [if_pos hpar]
          have hf_s1 : f1 m δ (x - m) ≠ 1 := by
            by_cases hxm : x ≤ m
            · rw [show x - m = 0 by omega]; simp [f1]
            · rw [h_w1_eq (x - m) (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [hw1_def]; rw [if_pos (by omega)]
              have hsub : x - m - 1 = x - 1 - m := by omega
              rw [hsub, sub_div_parity (x - 1) m hm (by omega), hpar]
              simp
          have hf_s2 : f1 m δ (x - (m + δ)) ≠ 1 := by
            by_cases hxm2 : x ≤ m + δ
            · rw [show x - (m + δ) = 0 by omega]; simp [f1]
            · -- Impossible! If `x > m + δ = 2*m*a - m + d` and `x - 1 < 2*m*a`, then `x - 1 ≥ 2*m*a - m`,
              -- so `(x - 1) / m = 2*a - 1` which is ODD, contradicting `hpar`!
              have hdiv : (x - 1) / m = 2 * a - 1 := hD1 _ (by omega) (by omega)
              omega
          split_ifs <;> omega
        · -- Value `2`: need `f1 (x - m) = 1` and `f1 (x - (m + δ)) ≠ 2`
          rw [if_neg hpar]
          have hxm_gt : m < x := by
            by_contra hle
            have : (x - 1) / m = 0 := Nat.div_eq_of_lt (by omega)
            omega
          have hf_s1 : f1 m δ (x - m) = 1 := by
            rw [h_w1_eq (x - m) (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hw1_def]; rw [if_pos (by omega)]
            have hsub : x - m - 1 = x - 1 - m := by omega
            rw [hsub, sub_div_parity (x - 1) m hm (by omega)]
            have : ((x - 1) / m) % 2 = 1 := by omega
            rw [this]; simp
          have hf_s2 : f1 m δ (x - (m + δ)) ≠ 2 := by
            by_cases hxm2 : x ≤ m + δ
            · rw [show x - (m + δ) = 0 by omega]; simp [f1]
            · rw [h_w1_eq (x - (m + δ)) (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [hw1_def]; rw [if_pos (by omega)]
              have hltm : x - (m + δ) - 1 < m := by omega
              rw [Nat.div_eq_of_lt hltm]; simp
          rw [hf_s1]; split_ifs <;> omega
      · -- `3^d` (`2*m*a ≤ x - 1 < 2*m*a + d`)
        have hfx : w1 m δ (x - 1) = 3 := by
          rw [hw1_def]; rw [if_neg h1, if_pos (by omega)]
        rw [hfx]
        have hf_s1 : f1 m δ (x - m) = 2 := by
          rw [h_w1_eq (x - m) (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hw1_def]; rw [if_pos (by omega)]
          have hdiv : (x - m - 1) / m = 2 * a - 1 := hD1 _ (by omega) (by omega)
          rw [hdiv, if_neg (show (2 * a - 1) % 2 ≠ 0 by omega)]
        have hf_s2 : f1 m δ (x - (m + δ)) = 1 := by
          rw [h_w1_eq (x - (m + δ)) (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hw1_def]; rw [if_pos (by omega)]
          have hltm : x - (m + δ) - 1 < m := by omega
          rw [Nat.div_eq_of_lt hltm]; simp
        rw [hf_s1, hf_s2]; simp
    set r := (x - 1) % p
    have hr_lt : r < p := Nat.mod_lt _ hp_pos
    have hshift : ∀ s : ℕ, s ≤ 2 * m + δ →
        f1 m δ (x - s) = w1 m δ ((r + (p - s)) % p) := by
      intro s hs
      rw [h_w1_eq (x - s) (by omega)]
      congr 1
      have h1 : x - s - 1 + s = x - 1 := by omega
      have h2 : (x - s - 1) % p = ((x - 1) % p + (p - s)) % p := by
        have hmod : (x - s - 1 + p) % p = ((x - 1) + (p - s)) % p := by
          congr 1; omega
        rw [Nat.add_mod_right] at hmod
        rw [hmod]; simp [Nat.add_mod]
      exact h2
    rw [h_w1_eq x hx, hshift m (by omega), hshift (m + δ) (by omega), hshift (2 * m + δ) le_rfl]
    -- Now pure modular arithmetic on `r < p = 4*m*a - m + d`!
    -- `p - s1 = p - m`, `p - s2 = 2*m*a`, `p - s3 = 2*m*a - m`.
    have hps1 : p - m = 4 * m * a - 2 * m + d := by omega
    have hps2 : p - (m + δ) = 2 * m * a := by omega
    have hps3 : p - (2 * m + δ) = 2 * m * a - m := by omega
    by_cases h1 : r < 2 * m * a
    · -- Zone A: `r < 2*m*a`, value `1` if `(r/m) % 2 = 0` else `2`
      have hwr : w1 m δ r = if (r / m) % 2 = 0 then 1 else 2 := by rw [hw1_def]; exact if_pos h1
      rw [hwr]
      by_cases hpar : (r / m) % 2 = 0
      · rw [if_pos hpar]
        -- Need: `0 ∈ {v1, v2, v3}` and `1 ∉ {v1, v2, v3}`
        by_cases hrm : r < m
        · -- `0 ≤ r < m`: `r + p - m = p - m + r` (`0`!), `r + p - s2 = 2ma + r` (`3` or `0`), `r + p - s3 = 2ma - m + r` (`2`!)
          have hv1 : w1 m δ ((r + (p - m)) % p) = 0 := by
            rw [Nat.mod_eq_of_lt (by omega)]
            rw [hw1_def]; rw [if_neg (by omega), if_neg (by omega)]
            have hsub : r + (p - m) - (2 * m * a + d) = 2 * m * (a - 1) + r := by
              have : 2 * m * (a - 1) = 2 * m * a - 2 * m := by rw [Nat.mul_sub, Nat.mul_one]
              omega
            rw [hsub]
            have hdiv : (2 * m * (a - 1) + r) / m = 2 * (a - 1) := by
              rw [show 2 * m * (a - 1) + r = r + m * (2 * (a - 1)) by ring,
                  Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hrm, zero_add]
            rw [hdiv]; simp
          have hv2 : w1 m δ ((r + (p - (m + δ))) % p) ≠ 1 := by
            rw [Nat.mod_eq_of_lt (by omega)]
            rw [hw1_def]; rw [if_neg (by omega)]
            split_ifs <;> omega
          have hv3 : w1 m δ ((r + (p - (2 * m + δ))) % p) ≠ 1 := by
            rw [Nat.mod_eq_of_lt (by omega)]
            rw [hw1_def]; rw [if_pos (by omega)]
            have hdiv : (r + (p - (2 * m + δ))) / m = 2 * a - 1 := hD1 _ (by omega) (by omega)
            rw [hdiv, if_neg (show (2 * a - 1) % 2 ≠ 0 by omega)]; decide
          rw [hv1]; split_ifs <;> omega
        · -- `m ≤ r < 2*m*a`, `(r/m) % 2 = 0` (so `r ≥ 2*m` and `r < 2*m*a - m`)
          have hr_hi : r < 2 * m * a - m := by
            by_contra hge
            have hdiv : r / m = 2 * a - 1 := hD1 _ (by omega) (by omega)
            omega
          have hv1 : w1 m δ ((r + (p - m)) % p) = 2 := by
            rw [show (r + (p - m)) % p = r - m by
              rw [show r + (p - m) = (r - m) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]
            rw [hw1_def]; rw [if_pos (by omega), sub_div_parity r m hm (by omega), hpar]; simp
          -- `r + (p - s2) = r + 2ma` and `r + (p - s3) = r + 2ma - m`; one of them is in `[2ma + d, p)` with EVEN quotient -> `0`, and neither is `1`!
          -- Specifically, since `r ≥ 2m`, `r + 2ma - m ≥ 2ma + m ≥ 2ma + d`, and `r + 2ma - m < 4ma - 2m < p`!
          -- Look at `r + (p - s2)` vs `r + (p - s3)`:
          -- `r + (p - s3) = 2ma + d + (r - m - d)`: wait if `r < m + d` impossible since `r ≥ 2m ≥ m + d`!
          have hr2m : 2 * m ≤ r := by
            have : 2 ≤ r / m := by
              have hge1 : 1 ≤ r / m := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
              omega
            exact (Nat.le_div_iff_mul_le (by omega)).mp this
          -- Both `u3 = r + (p - s3) - (2ma + d) = r - m - d` and `u2 = r + (p - s2) - (2ma + d) = r - d`
          -- lie in `[0, p - (2ma + d))` (wait: for `u2`, `r < 2ma - m` -> `r + 2ma < 4ma - m ≤ p`!).
          -- And `u2 = u3 + m`, so one of `(u3 / m) % 2` and `(u2 / m) % 2` is `0`! Thus one of `v2, v3` is `0` and the other is `3`!
          have hv3_eq : w1 m δ ((r + (p - (2 * m + δ))) % p) =
              if ((r - m - d) / m) % 2 = 0 then 0 else 3 := by
            rw [Nat.mod_eq_of_lt (by omega), hw1_def, if_neg (by omega), if_neg (by omega),
                show r + (p - (2 * m + δ)) - (2 * m * a + d) = r - m - d by omega]
          have hv2_eq : w1 m δ ((r + (p - (m + δ))) % p) =
              if ((r - d) / m) % 2 = 0 then 0 else 3 := by
            rw [Nat.mod_eq_of_lt (by omega), hw1_def, if_neg (by omega), if_neg (by omega),
                show r + (p - (m + δ)) - (2 * m * a + d) = r - d by omega]
          have hflip : ((r - d) / m) % 2 = 1 - ((r - m - d) / m) % 2 := by
            rw [show r - d = (r - m - d) + m by omega]; exact add_div_parity _ m hm
          rw [hv1, hv2_eq, hv3_eq, hflip]
          split_ifs <;> omega
      · -- `w1 r = 2`, `(r/m) % 2 = 1`, so `m ≤ r < 2*m*a`
        rw [if_neg hpar]
        have hrm : m ≤ r := by
          by_contra hlt; have : r / m = 0 := Nat.div_eq_of_lt (by omega); omega
        have hv1 : w1 m δ ((r + (p - m)) % p) = 1 := by
          rw [show (r + (p - m)) % p = r - m by
            rw [show r + (p - m) = (r - m) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]
          rw [hw1_def]; rw [if_pos (by omega), sub_div_parity r m hm hrm]
          have : (r / m) % 2 = 1 := by omega
          rw [this]; simp
        -- Need: `0 ∈ {v2, v3}` and `2 ∉ {v2, v3}`
        by_cases hrd : r < m + d
        · -- `m ≤ r < m + d`: `r + (p - s3) = 2ma + r - m ∈ [2ma, 2ma + d)` -> `3`;
          -- `r + (p - s2) = 2ma + r ∈ [2ma + m, 2ma + m + d)`:
          -- `u2 = r - d ∈ [m - d, m)`, so `u2 / m = 0` -> `0`!
          have hv3 : w1 m δ ((r + (p - (2 * m + δ))) % p) = 3 := by
            rw [Nat.mod_eq_of_lt (by omega)]
            rw [hw1_def]; rw [if_neg (by omega), if_pos (by omega)]
          have hv2 : w1 m δ ((r + (p - (m + δ))) % p) = 0 := by
            rw [Nat.mod_eq_of_lt (by omega)]
            rw [hw1_def]; rw [if_neg (by omega), if_neg (by omega)]
            rw [show r + (p - (m + δ)) - (2 * m * a + d) = r - d by omega,
                Nat.div_eq_of_lt (by omega)]; simp
          rw [hv1, hv2, hv3]; simp
        · -- `m + d ≤ r < 2*m*a`
          by_cases hwrap : r + 2 * m * a < p
          · -- Neither wraps past `p`: both in `[2ma + d, p)`, opposite parity -> one `0`, one `3`!
            have hv3_eq : w1 m δ ((r + (p - (2 * m + δ))) % p) =
                if ((r - m - d) / m) % 2 = 0 then 0 else 3 := by
              rw [Nat.mod_eq_of_lt (by omega), hw1_def, if_neg (by omega), if_neg (by omega),
                  show r + (p - (2 * m + δ)) - (2 * m * a + d) = r - m - d by omega]
            have hv2_eq : w1 m δ ((r + (p - (m + δ))) % p) =
                if ((r - d) / m) % 2 = 0 then 0 else 3 := by
              rw [Nat.mod_eq_of_lt (by omega), hw1_def, if_neg (by omega), if_neg (by omega),
                  show r + (p - (m + δ)) - (2 * m * a + d) = r - d by omega]
            have hflip : ((r - d) / m) % 2 = 1 - ((r - m - d) / m) % 2 := by
              rw [show r - d = (r - m - d) + m by omega]; exact add_div_parity _ m hm
            rw [hv1, hv2_eq, hv3_eq, hflip]
            split_ifs <;> omega
          · -- `r + 2ma ≥ p = 4ma - m + d`, so `2ma - m + d ≤ r < 2ma`!
            -- Then `r + (p - s2) - p = r - (2ma - m + d) < m` -> `1`!
            -- And `r + (p - s3) = 2ma + r - m ∈ [4ma - 2m + d, 4ma - m) ⊆ [p - m, p)`:
            -- wait `u3 = r - m - d ∈ [2ma - 2m, 2ma - m - d)`, quotient = `2*(a - 1)` (EVEN!) -> `0`!
            have hv2 : w1 m δ ((r + (p - (m + δ))) % p) = 1 := by
              rw [show (r + (p - (m + δ))) % p = r + 2 * m * a - p by
                rw [show r + (p - (m + δ)) = (r + 2 * m * a - p) + p by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]
              rw [hw1_def]; rw [if_pos (by omega), Nat.div_eq_of_lt (by omega)]; simp
            have hv3 : w1 m δ ((r + (p - (2 * m + δ))) % p) = 0 := by
              rw [Nat.mod_eq_of_lt (by omega)]
              rw [hw1_def]; rw [if_neg (by omega), if_neg (by omega)]
              rw [hD2 _ (by omega) (by omega)]; simp
            rw [hv1, hv2, hv3]; simp
    by_cases h2 : r < 2 * m * a + d
    · -- Zone B: `3^d` (`2ma ≤ r < 2ma + d`)
      have hwr : w1 m δ r = 3 := by rw [hw1_def]; rw [if_neg h1, if_pos h2]
      rw [hwr]
      have hv1 : w1 m δ ((r + (p - m)) % p) = 2 := by
        rw [show (r + (p - m)) % p = r - m by
          rw [show r + (p - m) = (r - m) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]
        rw [hw1_def]; rw [if_pos (by omega)]
        have hdiv : (r - m) / m = 2 * a - 1 := hD1 _ (by omega) (by omega)
        rw [hdiv, if_neg (show (2 * a - 1) % 2 ≠ 0 by omega)]
      have hv2 : w1 m δ ((r + (p - (m + δ))) % p) = 1 := by
        rw [show (r + (p - (m + δ))) % p = r + 2 * m * a - p by
          rw [show r + (p - (m + δ)) = (r + 2 * m * a - p) + p by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]
        rw [hw1_def]; rw [if_pos (by omega), Nat.div_eq_of_lt (by omega)]; simp
      have hv3 : w1 m δ ((r + (p - (2 * m + δ))) % p) = 0 := by
        rw [Nat.mod_eq_of_lt (by omega)]
        rw [hw1_def]; rw [if_neg (by omega), if_neg (by omega)]
        rw [hD2 _ (by omega) (by omega)]; simp
      rw [hv1, hv2, hv3]; simp
    · -- Zone C: `0^m (3^m 0^m)^(a-1)` (`2ma + d ≤ r < p`)
      set u := r - (2 * m * a + d)
      have hwr : w1 m δ r = if (u / m) % 2 = 0 then 0 else 3 := by
        rw [hw1_def]; rw [if_neg h1, if_neg h2]
      rw [hwr]
      -- `r + (p - s3) % p = u` (lies in `[0, 2ma - m) ⊂ [0, 2ma)`!), `r + (p - s2) % p = u + m ∈ [m, 2ma)`!
      have hv3_eq : w1 m δ ((r + (p - (2 * m + δ))) % p) = if (u / m) % 2 = 0 then 1 else 2 := by
        rw [show (r + (p - (2 * m + δ))) % p = u by
          rw [show r + (p - (2 * m + δ)) = u + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]
        rw [hw1_def]; rw [if_pos (by omega)]
      have hv2_eq : w1 m δ ((r + (p - (m + δ))) % p) = if ((u + m) / m) % 2 = 0 then 1 else 2 := by
        rw [show (r + (p - (m + δ))) % p = u + m by
          rw [show r + (p - (m + δ)) = (u + m) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]
        rw [hw1_def]; rw [if_pos (by omega)]
      rw [add_div_parity u m hm] at hv2_eq
      -- `r + (p - m) % p = r - m`:
      by_cases hpar : (u / m) % 2 = 0
      · -- `w1 r = 0`: need `v1 ≠ 0` (and `v2 = 2, v3 = 1`!)
        rw [if_pos hpar]
        have hv1 : w1 m δ ((r + (p - m)) % p) ≠ 0 := by
          rw [show (r + (p - m)) % p = r - m by
            rw [show r + (p - m) = (r - m) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]
          by_cases hum : u < m
          · rw [hw1_def]
            by_cases hlt1 : r - m < 2 * m * a
            · rw [if_pos hlt1]; split_ifs <;> omega
            · rw [if_neg hlt1, if_pos (by omega)]; omega
          · rw [hw1_def]; rw [if_neg (by omega), if_neg (by omega)]
            rw [show r - m - (2 * m * a + d) = u - m by omega, sub_div_parity u m hm (by omega), hpar]
            simp
        rw [hv2_eq, hv3_eq, hpar]; simp; exact hv1
      · -- `w1 r = 3`: `u ≥ m` and `v1 = 0`, `v2 = 1`, `v3 = 2`!
        rw [if_neg hpar]
        have hum : m ≤ u := by
          by_contra hlt; have : u / m = 0 := Nat.div_eq_of_lt (by omega); omega
        have hv1 : w1 m δ ((r + (p - m)) % p) = 0 := by
          rw [show (r + (p - m)) % p = r - m by
            rw [show r + (p - m) = (r - m) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]
          rw [hw1_def]; rw [if_neg (by omega), if_neg (by omega)]
          rw [show r - m - (2 * m * a + d) = u - m by omega, sub_div_parity u m hm hum]
          have : (u / m) % 2 = 1 := by omega
          rw [this]; simp
        have hpar1 : (u / m) % 2 = 1 := by omega
        rw [hv1, hv2_eq, hv3_eq, hpar1]; simp
  have hper : ∀ x : ℕ, 1 ≤ x → f1 m δ (x + p) = f1 m δ x := by
    intro x hx
    unfold f1
    rw [if_neg (by omega), if_neg (by omega)]
    congr 1
    rw [show x + p - 1 = (x - 1) + p by omega, Nat.add_mod_right]
  refine ⟨hp_pos, fun x hx => by rw [hsink, hsink]; exact hper x hx, ?_⟩
  intro q hq hqper
  apply least_period_of_unique_zero_one (f1 m δ) p hp_pos hper
  · constructor
    · unfold f1; rw [if_neg (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hw1_def]; rw [if_neg (by omega), if_neg (by omega)]
      rw [hD2 _ (by omega) (by omega)]; simp
    · unfold f1; rw [if_neg (by omega), show p + 1 - 1 = p by omega, Nat.mod_self]
      rw [hw1_def]; rw [if_pos (by omega)]; simp
  · intro r hr1 hrp ⟨h0, h1⟩
    unfold f1 at h0 h1
    rw [if_neg (by omega), Nat.mod_eq_of_lt (by omega)] at h0
    rw [if_neg (by omega), show r + 1 - 1 = r by omega, Nat.mod_eq_of_lt hrp] at h1
    rw [hw1_def] at h0 h1
    by_cases ha1 : r - 1 < 2 * m * a
    · rw [if_pos ha1] at h0
      by_cases hp : ((r - 1) / m) % 2 = 0 <;> simp [hp] at h0
    · rw [if_neg ha1] at h0
      by_cases ha2 : r - 1 < 2 * m * a + d
      · rw [if_pos ha2] at h0; omega
      · rw [if_neg ha2] at h0
        rw [if_neg (by omega), if_neg (by omega)] at h1
        split_ifs at h1; omega
  · exact hq
  · intro x hx; have := hqper x hx; rwa [hsink, hsink] at this

/-! ### Part 3: Case (ii) (`m < δ % (2 * m) < 2 * m`, Quadratic Period) -/

private def blkLen (m k q α : ℕ) : ℕ :=
  if α < m - k then (4 + 4 * q) * m + 2 * k else (5 + 4 * q) * m + 2 * k

private def blkVal (m k q α p : ℕ) : ℕ :=
  if p < m - α then 1
  else if p < m then 0
  else if p < 2 * m - α then 2
  else if p < 2 * m - α + 2 * q * m then
    if ((p - (2 * m - α)) / m) % 2 = 0 then 1 else 2
  else
    let t := p - (2 * m - α + 2 * q * m)
    if α ≤ m - k then
      let γ := α + k
      if t < γ then 1
      else if t < m then 3
      else if t < m + γ then 2
      else if t < 2 * m + k then 0
      else if t < 2 * m + k + 2 * q * m then
        if ((t - (2 * m + k)) / m) % 2 = 0 then 3 else 0
      else if t < 2 * m + k + 2 * q * m + γ then 3
      else 0
    else
      let β := α + k - m
      if t < m then 1
      else if t < 2 * m then 2
      else if t < 2 * m + β then 1
      else if t < 2 * m + k then 0
      else if t < 3 * m then 3
      else if t < 3 * m + β then 2
      else if t < 3 * m + k then 3
      else if t < 4 * m + k then 0
      else if t < 4 * m + k + 2 * q * m then
        if ((t - (4 * m + k)) / m) % 2 = 0 then 3 else 0
      else 3

private lemma blkLen_gt_s3 (m k q α : ℕ) (hm : 1 ≤ m) (hk1 : 1 ≤ k) :
    (2 * q + 3) * m + k < blkLen m k q α := by
  unfold blkLen; split_ifs <;> nlinarith

private lemma blkVal_A1 (m k q α p : ℕ) (h : p < m - α) : blkVal m k q α p = 1 := by
  unfold blkVal; exact if_pos h

private lemma blkVal_A2 (m k q α p : ℕ) (h1 : m - α ≤ p) (h2 : p < m) : blkVal m k q α p = 0 := by
  unfold blkVal; repeat (first | rw [if_neg (by omega)] | rw [if_pos (by omega)])

private lemma blkVal_A3 (m k q α p : ℕ) (h1 : m ≤ p) (h2 : p < 2 * m - α) : blkVal m k q α p = 2 := by
  unfold blkVal; repeat (first | rw [if_neg (by omega)] | rw [if_pos (by omega)])

private lemma blkVal_ins12 (m k q α p : ℕ) (hαlt : α < m) (h1 : 2 * m - α ≤ p) (h2 : p < 2 * m - α + 2 * q * m) :
    blkVal m k q α p = if ((p - (2 * m - α)) / m) % 2 = 0 then 1 else 2 := by
  unfold blkVal; repeat (first | rw [if_neg (by omega)] | rw [if_pos (by omega)])

private lemma blkVal_B1 (m k q α p : ℕ) (hα : α ≤ m - k) (h0 : 2 * m - α + 2 * q * m ≤ p)
    (h1 : p - (2 * m - α + 2 * q * m) < α + k) : blkVal m k q α p = 1 := by
  unfold blkVal; repeat (first | rw [if_neg (by omega)] | rw [if_pos (by omega)])

private lemma blkVal_B2 (m k q α p : ℕ) (hα : α ≤ m - k) (h0 : 2 * m - α + 2 * q * m ≤ p)
    (h1 : α + k ≤ p - (2 * m - α + 2 * q * m)) (h2 : p - (2 * m - α + 2 * q * m) < m) : blkVal m k q α p = 3 := by
  unfold blkVal; repeat (first | rw [if_neg (by omega)] | rw [if_pos (by omega)])

private lemma blkVal_B3 (m k q α p : ℕ) (hkm : k ≤ m) (hα : α ≤ m - k) (h0 : 2 * m - α + 2 * q * m ≤ p)
    (h1 : m ≤ p - (2 * m - α + 2 * q * m)) (h2 : p - (2 * m - α + 2 * q * m) < m + (α + k)) : blkVal m k q α p = 2 := by
  unfold blkVal; repeat (first | rw [if_neg (by omega)] | rw [if_pos (by omega)])

private lemma blkVal_B4 (m k q α p : ℕ) (hα : α ≤ m - k) (h0 : 2 * m - α + 2 * q * m ≤ p)
    (h1 : m + (α + k) ≤ p - (2 * m - α + 2 * q * m)) (h2 : p - (2 * m - α + 2 * q * m) < 2 * m + k) : blkVal m k q α p = 0 := by
  unfold blkVal; repeat (first | rw [if_neg (by omega)] | rw [if_pos (by omega)])

private lemma blkVal_Bins (m k q α p : ℕ) (hα : α ≤ m - k) (h0 : 2 * m - α + 2 * q * m ≤ p)
    (h1 : 2 * m + k ≤ p - (2 * m - α + 2 * q * m)) (h2 : p - (2 * m - α + 2 * q * m) < 2 * m + k + 2 * q * m) :
    blkVal m k q α p = if ((p - (2 * m - α + 2 * q * m) - (2 * m + k)) / m) % 2 = 0 then 3 else 0 := by
  unfold blkVal; repeat (first | rw [if_neg (by omega)] | rw [if_pos (by omega)])

private lemma blkVal_B5 (m k q α p : ℕ) (hα : α ≤ m - k) (h0 : 2 * m - α + 2 * q * m ≤ p)
    (h1 : 2 * m + k + 2 * q * m ≤ p - (2 * m - α + 2 * q * m)) (h2 : p - (2 * m - α + 2 * q * m) < 2 * m + k + 2 * q * m + (α + k)) :
    blkVal m k q α p = 3 := by
  unfold blkVal; repeat (first | rw [if_neg (by omega)] | rw [if_pos (by omega)])

private lemma blkVal_BZ (m k q α p : ℕ) (hα : α ≤ m - k) (h0 : 2 * m - α + 2 * q * m ≤ p)
    (h1 : 2 * m + k + 2 * q * m + (α + k) ≤ p - (2 * m - α + 2 * q * m)) :
    blkVal m k q α p = 0 := by
  unfold blkVal; repeat (first | rw [if_neg (by omega)] | rw [if_pos (by omega)])

private lemma blkVal_C1 (m k q α p : ℕ) (hαlt : α < m) (_hkm : k < m) (hα : m - k < α) (h0 : 2 * m - α + 2 * q * m ≤ p)
    (h1 : p - (2 * m - α + 2 * q * m) < m) : blkVal m k q α p = 1 := by
  unfold blkVal; repeat (first | rw [if_neg (by omega)] | rw [if_pos (by omega)])

private lemma blkVal_C2 (m k q α p : ℕ) (hαlt : α < m) (_hkm : k < m) (hα : m - k < α) (h0 : 2 * m - α + 2 * q * m ≤ p)
    (h1 : m ≤ p - (2 * m - α + 2 * q * m)) (h2 : p - (2 * m - α + 2 * q * m) < 2 * m) : blkVal m k q α p = 2 := by
  unfold blkVal; repeat (first | rw [if_neg (by omega)] | rw [if_pos (by omega)])

private lemma blkVal_C3 (m k q α p : ℕ) (hαlt : α < m) (_hkm : k < m) (hα : m - k < α) (h0 : 2 * m - α + 2 * q * m ≤ p)
    (h1 : 2 * m ≤ p - (2 * m - α + 2 * q * m)) (h2 : p - (2 * m - α + 2 * q * m) < 2 * m + (α + k - m)) : blkVal m k q α p = 1 := by
  unfold blkVal; repeat (first | rw [if_neg (by omega)] | rw [if_pos (by omega)])

private lemma blkVal_C4 (m k q α p : ℕ) (hαlt : α < m) (hkm : k < m) (hα : m - k < α) (h0 : 2 * m - α + 2 * q * m ≤ p)
    (h1 : 2 * m + (α + k - m) ≤ p - (2 * m - α + 2 * q * m)) (h2 : p - (2 * m - α + 2 * q * m) < 2 * m + k) : blkVal m k q α p = 0 := by
  unfold blkVal; repeat (first | rw [if_neg (by omega)] | rw [if_pos (by omega)])

private lemma blkVal_C5 (m k q α p : ℕ) (hαlt : α < m) (hkm : k < m) (hα : m - k < α) (h0 : 2 * m - α + 2 * q * m ≤ p)
    (h1 : 2 * m + k ≤ p - (2 * m - α + 2 * q * m)) (h2 : p - (2 * m - α + 2 * q * m) < 3 * m) : blkVal m k q α p = 3 := by
  unfold blkVal; repeat (first | rw [if_neg (by omega)] | rw [if_pos (by omega)])

private lemma blkVal_C6 (m k q α p : ℕ) (hαlt : α < m) (hkm : k < m) (hα : m - k < α) (h0 : 2 * m - α + 2 * q * m ≤ p)
    (h1 : 3 * m ≤ p - (2 * m - α + 2 * q * m)) (h2 : p - (2 * m - α + 2 * q * m) < 3 * m + (α + k - m)) : blkVal m k q α p = 2 := by
  unfold blkVal; repeat (first | rw [if_neg (by omega)] | rw [if_pos (by omega)])

private lemma blkVal_C7 (m k q α p : ℕ) (hαlt : α < m) (hkm : k < m) (hα : m - k < α) (h0 : 2 * m - α + 2 * q * m ≤ p)
    (h1 : 3 * m + (α + k - m) ≤ p - (2 * m - α + 2 * q * m)) (h2 : p - (2 * m - α + 2 * q * m) < 3 * m + k) : blkVal m k q α p = 3 := by
  unfold blkVal; repeat (first | rw [if_neg (by omega)] | rw [if_pos (by omega)])

private lemma blkVal_C8 (m k q α p : ℕ) (hαlt : α < m) (_hkm : k < m) (hα : m - k < α) (h0 : 2 * m - α + 2 * q * m ≤ p)
    (h1 : 3 * m + k ≤ p - (2 * m - α + 2 * q * m)) (h2 : p - (2 * m - α + 2 * q * m) < 4 * m + k) : blkVal m k q α p = 0 := by
  unfold blkVal; repeat (first | rw [if_neg (by omega)] | rw [if_pos (by omega)])

private lemma blkVal_Cins (m k q α p : ℕ) (hαlt : α < m) (hkm : k < m) (hα : m - k < α) (h0 : 2 * m - α + 2 * q * m ≤ p)
    (h1 : 4 * m + k ≤ p - (2 * m - α + 2 * q * m)) (h2 : p - (2 * m - α + 2 * q * m) < 4 * m + k + 2 * q * m) :
    blkVal m k q α p = if ((p - (2 * m - α + 2 * q * m) - (4 * m + k)) / m) % 2 = 0 then 3 else 0 := by
  unfold blkVal; repeat (first | rw [if_neg (by omega)] | rw [if_pos (by omega)])

private lemma blkVal_C9 (m k q α p : ℕ) (hαlt : α < m) (hkm : k < m) (hα : m - k < α) (h0 : 2 * m - α + 2 * q * m ≤ p)
    (h1 : 4 * m + k + 2 * q * m ≤ p - (2 * m - α + 2 * q * m)) : blkVal m k q α p = 3 := by
  unfold blkVal; repeat rw [if_neg (by omega)]

/-- Helper: value inside `blkVal` for `B`-block (`α ≤ m - k`) at `pos ≥ (2*q + 3)*m + k`
    satisfies the mex rule using ONLY positions inside the SAME block! -/
private lemma blk_mex_B_tail_lo (m k q α pos : ℕ) (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k < m)
    (hα : α ≤ m - k) (hlo : (2 * q + 3) * m + k ≤ pos) (_hhi : pos < blkLen m k q α)
    (hsplit : pos - (2 * m - α + 2 * q * m) < 2 * m + k + 2 * q * m) :
    blkVal m k q α pos =
      mex {blkVal m k q α (pos - m),
           blkVal m k q α (pos - ((2 * q + 2) * m + k)),
           blkVal m k q α (pos - ((2 * q + 3) * m + k))} := by
  have := q2 q m
  have := q3 q m
  have hαlt : α < m := by omega
  set base := 2 * m - α + 2 * q * m
  set γ := α + k
  set t := pos - base
  rw [mex3_eval]
  by_cases hB4 : t < 2 * m + k
  · rw [blkVal_B4 m k q α pos hα (by omega) (by omega) hB4]
    have hv1 : blkVal m k q α (pos - m) ≠ 0 := by
      by_cases htm : t - m < m
      · rw [blkVal_B2 m k q α (pos - m) hα (by omega) (by omega) (by omega)]; omega
      · rw [blkVal_B3 m k q α (pos - m) (le_of_lt hkm) hα (by omega) (by omega) (by omega)]; omega
    rw [blkVal_A3 m k q α (pos - ((2 * q + 2) * m + k)) (by omega) (by omega),
        blkVal_A1 m k q α (pos - ((2 * q + 3) * m + k)) (by omega)]
    split_ifs <;> omega
  · rw [blkVal_Bins m k q α pos hα (by omega) (by omega) hsplit]
    set u := t - (2 * m + k)
    change (if (u / m) % 2 = 0 then 3 else 0) = _
    by_cases hum : u < m
    · rw [Nat.div_eq_of_lt hum]; simp only [Nat.zero_mod, ↓reduceIte]
      have hv2 : blkVal m k q α (pos - ((2 * q + 2) * m + k)) = 1 := by
        rw [blkVal_ins12 m k q α (pos - ((2 * q + 2) * m + k)) hαlt (by omega) (by omega),
            show pos - ((2 * q + 2) * m + k) - (2 * m - α) = u by omega, Nat.div_eq_of_lt hum]; simp
      by_cases huα : u < α
      · rw [blkVal_B3 m k q α (pos - m) (le_of_lt hkm) hα (by omega) (by omega) (by omega),
            hv2, blkVal_A2 m k q α (pos - ((2 * q + 3) * m + k)) (by omega) (by omega)]; simp
      · rw [blkVal_B4 m k q α (pos - m) hα (by omega) (by omega) (by omega),
            hv2, blkVal_A3 m k q α (pos - ((2 * q + 3) * m + k)) (by omega) (by omega)]; simp
    · have hv1 : blkVal m k q α (pos - m) = if ((u - m) / m) % 2 = 0 then 3 else 0 := by
        rw [blkVal_Bins m k q α (pos - m) hα (by omega) (by omega) (by omega),
            show pos - m - base - (2 * m + k) = u - m by omega]
      have hv2 : blkVal m k q α (pos - ((2 * q + 2) * m + k)) = if (u / m) % 2 = 0 then 1 else 2 := by
        rw [blkVal_ins12 m k q α (pos - ((2 * q + 2) * m + k)) hαlt (by omega) (by omega),
            show pos - ((2 * q + 2) * m + k) - (2 * m - α) = u by omega]
      have hv3 : blkVal m k q α (pos - ((2 * q + 3) * m + k)) = if ((u - m) / m) % 2 = 0 then 1 else 2 := by
        rw [blkVal_ins12 m k q α (pos - ((2 * q + 3) * m + k)) hαlt (by omega) (by omega),
            show pos - ((2 * q + 3) * m + k) - (2 * m - α) = u - m by omega]
      rw [hv1, hv2, hv3, sub_div_parity u m hm (by omega)]
      split_ifs <;> omega

private lemma blk_mex_B_tail_hi (m k q α pos : ℕ) (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k < m)
    (hα : α ≤ m - k) (hlo : (2 * q + 3) * m + k ≤ pos) (hhi : pos < blkLen m k q α)
    (hsplit : ¬ (pos - (2 * m - α + 2 * q * m) < 2 * m + k + 2 * q * m)) :
    blkVal m k q α pos =
      mex {blkVal m k q α (pos - m),
           blkVal m k q α (pos - ((2 * q + 2) * m + k)),
           blkVal m k q α (pos - ((2 * q + 3) * m + k))} := by
  have := q2 q m
  have := q3 q m
  have hqm4 : (4 + 4 * q) * m = 4 * m + 2 * (2 * q * m) := by ring
  have := q5 q m
  have hqm_zero := qz q m
  have hqm_pos := qp q m
  have h2q1m : (2 * q - 1) * m = 2 * q * m - m := by rw [Nat.sub_mul, Nat.one_mul]
  have hαlt : α < m := by omega
  set base := 2 * m - α + 2 * q * m
  set γ := α + k
  set t := pos - base
  rw [mex3_eval]
  by_cases hB5 : t < 2 * m + k + 2 * q * m + γ
  · rw [blkVal_B5 m k q α pos hα (by omega) (by omega) hB5]
    set v := t - (2 * m + k + 2 * q * m)
    have hv2 : blkVal m k q α (pos - ((2 * q + 2) * m + k)) = 1 :=
      blkVal_B1 m k q α _ hα (by omega) (by omega)
    by_cases hq0 : q = 0
    · have h2qm0 := hqm_zero hq0
      by_cases hvα : v < α
      · rw [blkVal_B3 m k q α (pos - m) (le_of_lt hkm) hα (by omega) (by omega) (by omega),
            hv2, blkVal_A2 m k q α (pos - ((2 * q + 3) * m + k)) (by omega) (by omega)]; simp
      · rw [blkVal_B4 m k q α (pos - m) hα (by omega) (by omega) (by omega),
            hv2, blkVal_A3 m k q α (pos - ((2 * q + 3) * m + k)) (by omega) (by omega)]; simp
    · have h2qm_ge := hqm_pos hq0
      have hdiv1 : (pos - m - base - (2 * m + k)) / m = 2 * q - 1 :=
        div_eq_of_bounds _ m (2 * q - 1) hm (by omega) (by rw [Nat.sub_add_cancel (by omega)]; omega)
      have hv1 : blkVal m k q α (pos - m) = 0 := by
        rw [blkVal_Bins m k q α (pos - m) hα (by omega) (by omega) (by omega),
            hdiv1, if_neg (show (2 * q - 1) % 2 ≠ 0 by omega)]
      have hdiv3 : (pos - ((2 * q + 3) * m + k) - (2 * m - α)) / m = 2 * q - 1 :=
        div_eq_of_bounds _ m (2 * q - 1) hm (by omega) (by rw [Nat.sub_add_cancel (by omega)]; omega)
      have hv3 : blkVal m k q α (pos - ((2 * q + 3) * m + k)) = 2 := by
        rw [blkVal_ins12 m k q α (pos - ((2 * q + 3) * m + k)) hαlt (by omega) (by omega),
            hdiv3, if_neg (show (2 * q - 1) % 2 ≠ 0 by omega)]
      rw [hv1, hv2, hv3]; simp
  · rw [blkVal_BZ m k q α pos hα (by omega) (by omega)]
    have hαeq : α = m - k := by
      by_contra hne; unfold blkLen at hhi; rw [if_pos (by omega)] at hhi; omega
    have hLp : blkLen m k q α = (5 + 4 * q) * m + 2 * k := by unfold blkLen; rw [if_neg (by omega)]
    rw [blkVal_B5 m k q α (pos - m) hα (by omega) (by omega) (by omega),
        blkVal_B3 m k q α (pos - ((2 * q + 2) * m + k)) (le_of_lt hkm) hα (by omega) (by omega) (by omega),
        blkVal_B1 m k q α (pos - ((2 * q + 3) * m + k)) hα (by omega) (by omega)]; simp

private lemma blk_mex_C_tail_lo (m k q α pos : ℕ) (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k < m)
    (hα1 : m - k < α) (hα2 : α < m) (hlo : (2 * q + 3) * m + k ≤ pos) (_hhi : pos < blkLen m k q α)
    (hsplit : pos - (2 * m - α + 2 * q * m) < 4 * m + k) :
    blkVal m k q α pos =
      mex {blkVal m k q α (pos - m),
           blkVal m k q α (pos - ((2 * q + 2) * m + k)),
           blkVal m k q α (pos - ((2 * q + 3) * m + k))} := by
  have := q2 q m
  have := q3 q m
  have hqm_zero := qz q m
  have hqm_pos := qp q m
  set base := 2 * m - α + 2 * q * m
  set β := α + k - m
  set t := pos - base
  rw [mex3_eval]
  have hv_first1 : ∀ p : ℕ, 2 * m - α ≤ p → p < 3 * m - α → blkVal m k q α p = 1 := by
    intro p hp1 hp2
    by_cases hq0 : q = 0
    · have := hqm_zero hq0; exact blkVal_C1 m k q α p hα2 hkm hα1 (by omega) (by omega)
    · have := hqm_pos hq0
      rw [blkVal_ins12 m k q α p hα2 hp1 (by omega), Nat.div_eq_of_lt (by omega)]; simp
  by_cases hC4 : t < 2 * m + k
  · rw [blkVal_C4 m k q α pos hα2 hkm hα1 (by omega) (by omega) hC4,
        blkVal_C2 m k q α (pos - m) hα2 hkm hα1 (by omega) (by omega) (by omega),
        blkVal_A3 m k q α (pos - ((2 * q + 2) * m + k)) (by omega) (by omega),
        blkVal_A1 m k q α (pos - ((2 * q + 3) * m + k)) (by omega)]; simp
  · by_cases hC5 : t < 3 * m
    · rw [blkVal_C5 m k q α pos hα2 hkm hα1 (by omega) (by omega) hC5,
          blkVal_C2 m k q α (pos - m) hα2 hkm hα1 (by omega) (by omega) (by omega),
          hv_first1 (pos - ((2 * q + 2) * m + k)) (by omega) (by omega),
          blkVal_A2 m k q α (pos - ((2 * q + 3) * m + k)) (by omega) (by omega)]; simp
    · by_cases hC6 : t < 3 * m + β
      · rw [blkVal_C6 m k q α pos hα2 hkm hα1 (by omega) (by omega) hC6,
            blkVal_C3 m k q α (pos - m) hα2 hkm hα1 (by omega) (by omega) (by omega),
            hv_first1 (pos - ((2 * q + 2) * m + k)) (by omega) (by omega),
            blkVal_A2 m k q α (pos - ((2 * q + 3) * m + k)) (by omega) (by omega)]; simp
      · by_cases hC7 : t < 3 * m + k
        · rw [blkVal_C7 m k q α pos hα2 hkm hα1 (by omega) (by omega) hC7,
              blkVal_C4 m k q α (pos - m) hα2 hkm hα1 (by omega) (by omega) (by omega),
              hv_first1 (pos - ((2 * q + 2) * m + k)) (by omega) (by omega),
              blkVal_A3 m k q α (pos - ((2 * q + 3) * m + k)) (by omega) (by omega)]; simp
        · rw [blkVal_C8 m k q α pos hα2 hkm hα1 (by omega) (by omega) hsplit]
          have hv1 : blkVal m k q α (pos - m) ≠ 0 := by
            by_cases h1 : t - m < 3 * m
            · rw [blkVal_C5 m k q α (pos - m) hα2 hkm hα1 (by omega) (by omega) (by omega)]; omega
            · by_cases h2 : t - m < 3 * m + β
              · rw [blkVal_C6 m k q α (pos - m) hα2 hkm hα1 (by omega) (by omega) (by omega)]; omega
              · rw [blkVal_C7 m k q α (pos - m) hα2 hkm hα1 (by omega) (by omega) (by omega)]; omega
          have hv2 : blkVal m k q α (pos - ((2 * q + 2) * m + k)) = 2 := by
            by_cases hq0 : q = 0
            · have := hqm_zero hq0; exact blkVal_C2 m k q α _ hα2 hkm hα1 (by omega) (by omega) (by omega)
            · have := hqm_pos hq0
              rw [blkVal_ins12 m k q α _ hα2 (by omega) (by omega),
                  div_eq_of_bounds _ m 1 hm (by omega) (by omega)]; simp
          rw [hv2, hv_first1 (pos - ((2 * q + 3) * m + k)) (by omega) (by omega)]
          split_ifs <;> omega

private lemma blk_mex_C_tail_hi (m k q α pos : ℕ) (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k < m)
    (hα1 : m - k < α) (hα2 : α < m) (hlo : (2 * q + 3) * m + k ≤ pos) (hhi : pos < blkLen m k q α)
    (hsplit : ¬ (pos - (2 * m - α + 2 * q * m) < 4 * m + k)) :
    blkVal m k q α pos =
      mex {blkVal m k q α (pos - m),
           blkVal m k q α (pos - ((2 * q + 2) * m + k)),
           blkVal m k q α (pos - ((2 * q + 3) * m + k))} := by
  have := q2 q m
  have := q3 q m
  have := q5 q m
  have hqm_zero := qz q m
  have hqm_pos := qp q m
  have h2q1m : (2 * q - 1) * m = 2 * q * m - m := by rw [Nat.sub_mul, Nat.one_mul]
  have hL : blkLen m k q α = (5 + 4 * q) * m + 2 * k := by unfold blkLen; rw [if_neg (by omega)]
  set base := 2 * m - α + 2 * q * m
  set β := α + k - m
  set t := pos - base
  rw [mex3_eval]
  by_cases hins : t < 4 * m + k + 2 * q * m
  · rw [blkVal_Cins m k q α pos hα2 hkm hα1 (by omega) (by omega) hins]
    set u := t - (4 * m + k)
    change (if (u / m) % 2 = 0 then 3 else 0) = _
    have h12_band : ∀ z : ℕ, z < 2 * q * m + 2 * m →
        blkVal m k q α (2 * m - α + z) = if (z / m) % 2 = 0 then 1 else 2 := by
      intro z hz
      by_cases hz1 : z < 2 * q * m
      · rw [blkVal_ins12 m k q α _ hα2 (by omega) (by omega), show 2 * m - α + z - (2 * m - α) = z by omega]
      · by_cases hz2 : z < 2 * q * m + m
        · rw [blkVal_C1 m k q α _ hα2 hkm hα1 (by omega) (by omega),
              div_eq_of_bounds z m (2 * q) hm (by omega) (by rw [show (2 * q + 1) * m = 2 * q * m + m by ring]; omega)]; simp
        · rw [blkVal_C2 m k q α _ hα2 hkm hα1 (by omega) (by omega) (by omega),
              div_eq_of_bounds z m (2 * q + 1) hm
                (by rw [show (2 * q + 1) * m = 2 * q * m + m by ring]; omega)
                (by rw [show (2 * q + 1 + 1) * m = 2 * q * m + 2 * m by ring]; omega),
              if_neg (by omega)]
    have hv3 : blkVal m k q α (pos - ((2 * q + 3) * m + k)) = if ((u + m) / m) % 2 = 0 then 1 else 2 := by
      rw [show pos - ((2 * q + 3) * m + k) = 2 * m - α + (u + m) by omega]
      exact h12_band (u + m) (by omega)
    have hv2 : blkVal m k q α (pos - ((2 * q + 2) * m + k)) = if ((u + 2 * m) / m) % 2 = 0 then 1 else 2 := by
      rw [show pos - ((2 * q + 2) * m + k) = 2 * m - α + (u + 2 * m) by omega]
      exact h12_band (u + 2 * m) (by omega)
    rw [add_div_parity u m hm] at hv3
    rw [show u + 2 * m = (u + m) + m by omega, add_div_parity (u + m) m hm, add_div_parity u m hm] at hv2
    have hv1 : blkVal m k q α (pos - m) = if (u / m) % 2 = 0 then 0 else 3 := by
      by_cases hum : u < m
      · rw [Nat.div_eq_of_lt hum]; simp only [Nat.zero_mod, ↓reduceIte]
        exact blkVal_C8 m k q α (pos - m) hα2 hkm hα1 (by omega) (by omega) (by omega)
      · rw [blkVal_Cins m k q α (pos - m) hα2 hkm hα1 (by omega) (by omega) (by omega),
            show pos - m - base - (4 * m + k) = u - m by omega, sub_div_parity u m hm (by omega)]
        split_ifs <;> omega
    rw [hv1, hv2, hv3]; split_ifs <;> omega
  · rw [blkVal_C9 m k q α pos hα2 hkm hα1 (by omega) (by omega)]
    have hv2 : blkVal m k q α (pos - ((2 * q + 2) * m + k)) = 1 :=
      blkVal_C3 m k q α _ hα2 hkm hα1 (by omega) (by omega) (by omega)
    have hv3 : blkVal m k q α (pos - ((2 * q + 3) * m + k)) = 2 :=
      blkVal_C2 m k q α _ hα2 hkm hα1 (by omega) (by omega) (by omega)
    have hv1 : blkVal m k q α (pos - m) = 0 := by
      by_cases hq0 : q = 0
      · have := hqm_zero hq0; exact blkVal_C8 m k q α (pos - m) hα2 hkm hα1 (by omega) (by omega) (by omega)
      · have := hqm_pos hq0
        rw [blkVal_Cins m k q α (pos - m) hα2 hkm hα1 (by omega) (by omega) (by omega),
            div_eq_of_bounds _ m (2 * q - 1) hm (by omega) (by rw [Nat.sub_add_cancel (by omega)]; omega),
            if_neg (by omega)]
    rw [hv1, hv2, hv3]; simp

private def blkEval (m k q α_prev : ℕ) (isSink : Bool) (t : ℤ) : ℕ :=
  if t < 0 then if isSink then 0 else blkVal m k q α_prev (t + blkLen m k q α_prev).toNat
  else blkVal m k q ((α_prev + k) % m) t.toNat

private lemma blkEval_nat (m k q α_prev : ℕ) (isSink : Bool) (n : ℕ) :
    blkEval m k q α_prev isSink (n : ℤ) = blkVal m k q ((α_prev + k) % m) n := by
  unfold blkEval; rw [if_neg (by omega), Int.toNat_natCast]

private lemma blkEval_sub_nonneg (m k q α_prev : ℕ) (isSink : Bool) (a b : ℕ) (h : b ≤ a) :
    blkEval m k q α_prev isSink ((a : ℤ) - (b : ℤ)) = blkVal m k q ((α_prev + k) % m) (a - b) := by
  unfold blkEval; rw [if_neg (by omega)]; congr 1; omega

private lemma blkEval_sub_sink (m k q α_prev : ℕ) (isSink : Bool) (a b : ℕ) (h : a < b) (hs : isSink = true) :
    blkEval m k q α_prev isSink ((a : ℤ) - (b : ℤ)) = 0 := by
  unfold blkEval; rw [if_pos (by omega), if_pos hs]

private lemma blkEval_sub_prev (m k q α_prev : ℕ) (isSink : Bool) (a b : ℕ)
    (hm : 1 ≤ m) (hk1 : 1 ≤ k) (h1 : a < b) (h2 : b ≤ (2 * q + 3) * m + k) (hs : isSink ≠ true) :
    blkEval m k q α_prev isSink ((a : ℤ) - (b : ℤ)) = blkVal m k q α_prev (blkLen m k q α_prev + a - b) := by
  unfold blkEval; rw [if_pos (by omega), if_neg hs]; congr 1
  have hgt := blkLen_gt_s3 m k q α_prev hm hk1; omega

private lemma blkEval_sub_prev' (m k q α_prev : ℕ) (isSink : Bool) (a b : ℕ)
    (hm : 1 ≤ m) (hk1 : 1 ≤ k) (h1 : a < b) (h2 : b ≤ (2 * q + 3) * m + k) (hs : isSink ≠ true) :
    blkEval m k q α_prev isSink ((a : ℤ) - (b : ℤ)) = blkVal m k q α_prev (blkLen m k q α_prev - (b - a)) := by
  rw [blkEval_sub_prev m k q α_prev isSink a b hm hk1 h1 h2 hs]; congr 1; omega

private lemma eq_mex3_of (a b c d : ℕ)
    (h : a = if b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 then 0
             else if b ≠ 1 ∧ c ≠ 1 ∧ d ≠ 1 then 1
             else if b ≠ 2 ∧ c ≠ 2 ∧ d ≠ 2 then 2 else 3) :
    a = mex {b, c, d} := by rw [mex3_eval]; exact h

private lemma blkEval_ins12_v0 (m k q α_prev : ℕ) (isSink : Bool)
    (hm : 1 ≤ m) (pos : ℕ)
    (hlo : 2 * m - (α_prev + k) % m ≤ pos) (hhi : pos < 2 * m - (α_prev + k) % m + 2 * q * m) :
    blkEval m k q α_prev isSink pos =
      if ((pos - (2 * m - (α_prev + k) % m)) / m) % 2 = 0 then 1 else 2 := by
  rw [blkEval_nat, blkVal_ins12 m k q ((α_prev + k) % m) pos (Nat.mod_lt _ (by omega)) hlo hhi]

private lemma blkEval_ins12_v1 (m k q α_prev : ℕ) (isSink : Bool)
    (hm : 1 ≤ m) (pos : ℕ)
    (hlo : 2 * m - (α_prev + k) % m ≤ pos) (hhi : pos < 2 * m - (α_prev + k) % m + 2 * q * m) :
    blkEval m k q α_prev isSink ((pos : ℤ) - (m : ℤ)) =
      let α := (α_prev + k) % m
      let u := pos - (2 * m - α)
      if u < m then (if u < α then 0 else 2) else (if (u / m) % 2 = 0 then 2 else 1) := by
  set α := (α_prev + k) % m
  have hαlt : α < m := Nat.mod_lt _ (by omega)
  set u := pos - (2 * m - α)
  dsimp only
  change blkEval m k q α_prev isSink ((pos : ℤ) - (m : ℤ)) =
    if u < m then (if u < α then 0 else 2) else (if (u / m) % 2 = 0 then 2 else 1)
  rw [blkEval_sub_nonneg _ _ _ _ _ _ _ (by omega)]
  by_cases hum : u < m
  · rw [if_pos hum]
    by_cases huα : u < α
    · rw [if_pos huα, blkVal_A2 m k q α _ (by omega) (by omega)]
    · rw [if_neg huα, blkVal_A3 m k q α _ (by omega) (by omega)]
  · rw [if_neg hum, blkVal_ins12 m k q α _ hαlt (by omega) (by omega),
        show pos - m - (2 * m - α) = u - m by omega, sub_div_parity u m hm (by omega)]
    split_ifs <;> omega

private lemma blk_mex_head_ins12_B_sink (m k q α_prev : ℕ) (isSink : Bool)
    (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k < m)
    (hSink : isSink = true → α_prev = m - k) (hs : isSink = true)
    (pos : ℕ) (hlo : 2 * m - (α_prev + k) % m ≤ pos) (hhi : pos < 2 * m - (α_prev + k) % m + 2 * q * m) :
    blkEval m k q α_prev isSink pos =
      mex {blkEval m k q α_prev isSink (pos - m),
           blkEval m k q α_prev isSink (pos - ((2 * q + 2) * m + k)),
           blkEval m k q α_prev isSink (pos - ((2 * q + 3) * m + k))} := by
  have := q2 q m
  have := q3 q m
  have hs2z := c2 q m k
  have hs3z := c3 q m k
  have hα0 : (α_prev + k) % m = 0 := by rw [hSink hs, Nat.sub_add_cancel (by omega), Nat.mod_self]
  rw [hs2z, hs3z,
      blkEval_ins12_v0 m k q α_prev isSink hm pos hlo hhi,
      blkEval_ins12_v1 m k q α_prev isSink hm pos hlo hhi,
      blkEval_sub_sink m k q α_prev isSink pos ((2 * q + 2) * m + k) (by omega) hs,
      blkEval_sub_sink m k q α_prev isSink pos ((2 * q + 3) * m + k) (by omega) hs]
  dsimp only
  rw [hα0]
  by_cases hum : pos - (2 * m - 0) < m
  · rw [Nat.div_eq_of_lt hum, if_pos hum, if_neg (Nat.not_lt_zero _)]
    apply eq_mex3_of; decide
  · rw [if_neg hum]
    split_ifs <;> (apply eq_mex3_of; decide)

private lemma blk_mex_head_ins12_B_lt (m k q α_prev : ℕ) (isSink : Bool)
    (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k < m) (hprev_lt : α_prev < m - k) (hs : isSink ≠ true)
    (pos : ℕ) (hlo : 2 * m - (α_prev + k) % m ≤ pos) (hhi : pos < 2 * m - (α_prev + k) % m + 2 * q * m) :
    blkEval m k q α_prev isSink pos =
      mex {blkEval m k q α_prev isSink (pos - m),
           blkEval m k q α_prev isSink (pos - ((2 * q + 2) * m + k)),
           blkEval m k q α_prev isSink (pos - ((2 * q + 3) * m + k))} := by
  have hprev_le : α_prev ≤ m - k := le_of_lt hprev_lt
  set α := (α_prev + k) % m
  have := q2 q m
  have := q3 q m
  have hqm4 : (4 + 4 * q) * m = 4 * m + 2 * (2 * q * m) := by ring
  have hs2z := c2 q m k
  have hs3z := c3 q m k
  have hαeq : α = α_prev + k := Nat.mod_eq_of_lt (by omega)
  have hLp : blkLen m k q α_prev = (4 + 4 * q) * m + 2 * k := by unfold blkLen; rw [if_pos hprev_lt]
  set u := pos - (2 * m - α)
  rw [hs2z, hs3z,
      blkEval_ins12_v0 m k q α_prev isSink hm pos hlo hhi,
      blkEval_ins12_v1 m k q α_prev isSink hm pos hlo hhi]
  dsimp only
  rw [show blkEval m k q α_prev isSink ((pos : ℤ) - (((2 * q + 2) * m + k : ℕ) : ℤ)) =
          if u < k then 0 else if ((u - k) / m) % 2 = 0 then 3 else 0 by
        rw [blkEval_sub_prev _ _ _ _ _ _ _ hm hk1 (by omega) (by omega) hs, hLp]
        by_cases huk : u < k
        · rw [if_pos huk, blkVal_B4 m k q α_prev _ hprev_le (by omega) (by omega) (by omega)]
        · rw [if_neg huk, blkVal_Bins m k q α_prev _ hprev_le (by omega) (by omega) (by omega),
              show (4 + 4 * q) * m + 2 * k + pos - ((2 * q + 2) * m + k) - (2 * m - α_prev + 2 * q * m) - (2 * m + k) = u - k by omega],
      show blkEval m k q α_prev isSink ((pos : ℤ) - (((2 * q + 3) * m + k : ℕ) : ℤ)) =
          if u < α then 2 else if u < m + k then 0 else if ((u - k - m) / m) % 2 = 0 then 3 else 0 by
        rw [blkEval_sub_prev _ _ _ _ _ _ _ hm hk1 (by omega) le_rfl hs, hLp]
        by_cases huα : u < α
        · rw [if_pos huα, blkVal_B3 m k q α_prev _ (le_of_lt hkm) hprev_le (by omega) (by omega) (by omega)]
        · rw [if_neg huα]
          by_cases humk : u < m + k
          · rw [if_pos humk, blkVal_B4 m k q α_prev _ hprev_le (by omega) (by omega) (by omega)]
          · rw [if_neg humk, blkVal_Bins m k q α_prev _ hprev_le (by omega) (by omega) (by omega),
                show (4 + 4 * q) * m + 2 * k + pos - ((2 * q + 3) * m + k) - (2 * m - α_prev + 2 * q * m) - (2 * m + k) = u - k - m by omega]]
  by_cases humk : m + k ≤ u
  · rw [if_neg (show ¬ u < m by omega), if_neg (show ¬ u < k by omega),
        if_neg (show ¬ u < α by omega), if_neg (show ¬ u < m + k by omega),
        sub_div_parity (u - k) m hm (by omega)]
    split_ifs <;> first | omega | (apply eq_mex3_of; decide)
  · by_cases hum : u < m
    · rw [Nat.div_eq_of_lt hum, if_pos hum]
      split_ifs <;> first | omega | (apply eq_mex3_of; decide)
    · rw [if_neg hum, if_neg (show ¬ u < k by omega), if_neg (show ¬ u < α by omega),
          if_pos (show u < m + k by omega), Nat.div_eq_of_lt (show u - k < m by omega)]
      split_ifs <;> (apply eq_mex3_of; decide)

private lemma blk_mex_head_ins12_B_eq (m k q α_prev : ℕ) (isSink : Bool)
    (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k < m) (hprev_eq : α_prev = m - k) (hs : isSink ≠ true)
    (pos : ℕ) (hlo : 2 * m - (α_prev + k) % m ≤ pos) (hhi : pos < 2 * m - (α_prev + k) % m + 2 * q * m) :
    blkEval m k q α_prev isSink pos =
      mex {blkEval m k q α_prev isSink (pos - m),
           blkEval m k q α_prev isSink (pos - ((2 * q + 2) * m + k)),
           blkEval m k q α_prev isSink (pos - ((2 * q + 3) * m + k))} := by
  have hprev_le : α_prev ≤ m - k := le_of_eq hprev_eq
  set α := (α_prev + k) % m
  have := q2 q m
  have := q3 q m
  have := q5 q m
  have hs2z := c2 q m k
  have hs3z := c3 q m k
  have hα0 : α = 0 := by dsimp only [α]; rw [hprev_eq, Nat.sub_add_cancel (by omega), Nat.mod_self]
  have hLp : blkLen m k q α_prev = (5 + 4 * q) * m + 2 * k := if_neg (by omega)
  set u := pos - (2 * m - α)
  have h30_band : ∀ z : ℕ, z < 2 * q * m + 2 * m →
      blkVal m k q α_prev (2 * m - α_prev + 2 * q * m + (2 * m + k + z)) =
        if (z / m) % 2 = 0 then 3 else 0 := by
    intro z hz
    by_cases hz1 : z < 2 * q * m
    · rw [blkVal_Bins m k q α_prev _ hprev_le (by omega) (by omega) (by omega),
          show 2 * m - α_prev + 2 * q * m + (2 * m + k + z) - (2 * m - α_prev + 2 * q * m) - (2 * m + k) = z by omega]
    · by_cases hz2 : z < 2 * q * m + m
      · rw [blkVal_B5 m k q α_prev _ hprev_le (by omega) (by omega) (by omega),
            div_eq_of_bounds z m (2 * q) hm (by omega) (by rw [show (2 * q + 1) * m = 2 * q * m + m by ring]; omega)]; simp
      · rw [blkVal_BZ m k q α_prev _ hprev_le (by omega) (by omega),
            div_eq_of_bounds z m (2 * q + 1) hm
              (by rw [show (2 * q + 1) * m = 2 * q * m + m by ring]; omega)
              (by rw [show (2 * q + 1 + 1) * m = 2 * q * m + 2 * m by ring]; omega),
            if_neg (by omega)]
  rw [hs2z, hs3z,
      blkEval_ins12_v0 m k q α_prev isSink hm pos hlo hhi,
      blkEval_ins12_v1 m k q α_prev isSink hm pos hlo hhi]
  dsimp only
  rw [show blkEval m k q α_prev isSink ((pos : ℤ) - (((2 * q + 2) * m + k : ℕ) : ℤ)) =
          if ((2 * m - k + u) / m) % 2 = 0 then 3 else 0 by
        rw [blkEval_sub_prev _ _ _ _ _ _ _ hm hk1 (by omega) (by omega) hs, hLp,
            show (5 + 4 * q) * m + 2 * k + pos - ((2 * q + 2) * m + k) = 2 * m - α_prev + 2 * q * m + (2 * m + k + (2 * m - k + u)) by omega]
        exact h30_band (2 * m - k + u) (by omega),
      show blkEval m k q α_prev isSink ((pos : ℤ) - (((2 * q + 3) * m + k : ℕ) : ℤ)) =
          if ((m - k + u) / m) % 2 = 0 then 3 else 0 by
        rw [blkEval_sub_prev _ _ _ _ _ _ _ hm hk1 (by omega) le_rfl hs, hLp,
            show (5 + 4 * q) * m + 2 * k + pos - ((2 * q + 3) * m + k) = 2 * m - α_prev + 2 * q * m + (2 * m + k + (m - k + u)) by omega]
        exact h30_band (m - k + u) (by omega),
      show 2 * m - k + u = (m - k + u) + m by omega, add_div_parity _ m hm]
  rw [show (α_prev + k) % m = α from rfl, show pos - (2 * m - α) = u from rfl, hα0]
  by_cases hum : u < m
  · rw [Nat.div_eq_of_lt hum, if_pos hum, if_neg (Nat.not_lt_zero _)]
    split_ifs <;> first | omega | (apply eq_mex3_of; decide)
  · rw [if_neg hum]
    split_ifs <;> first | omega | (apply eq_mex3_of; decide)

private lemma blkEval_ins12_C_v2 (m k q α_prev : ℕ) (isSink : Bool)
    (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k < m) (hαp : α_prev < m)
    (hprev_gt : m - k < α_prev) (hs : isSink ≠ true)
    (pos : ℕ) (hlo : 2 * m - (α_prev + k) % m ≤ pos) (hhi : pos < 2 * m - (α_prev + k) % m + 2 * q * m) :
    blkEval m k q α_prev isSink ((pos : ℤ) - (((2 * q + 2) * m + k : ℕ) : ℤ)) =
      let u := pos - (2 * m - (α_prev + k) % m)
      if u < k then 0 else if ((u - k) / m) % 2 = 0 then 3 else 0 := by
  set α := (α_prev + k) % m
  have := q2 q m
  have := q3 q m
  have := q5 q m
  have hαeq : α = α_prev + k - m := by
    dsimp only [α]; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have hLp : blkLen m k q α_prev = (5 + 4 * q) * m + 2 * k := if_neg (by omega)
  set u := pos - (2 * m - α)
  dsimp only
  rw [blkEval_sub_prev _ _ _ _ _ _ _ hm hk1 (by omega) (by omega) hs, hLp]
  by_cases huk : u < k
  · rw [if_pos huk, blkVal_C8 m k q α_prev _ hαp hkm hprev_gt (by omega) (by omega) (by omega)]
  · rw [if_neg huk, blkVal_Cins m k q α_prev _ hαp hkm hprev_gt (by omega) (by omega) (by omega),
        show (5 + 4 * q) * m + 2 * k + pos - ((2 * q + 2) * m + k) - (2 * m - α_prev + 2 * q * m) - (4 * m + k) = u - k by omega]

private lemma blkEval_ins12_C_v3 (m k q α_prev : ℕ) (isSink : Bool)
    (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k < m) (hαp : α_prev < m)
    (hprev_gt : m - k < α_prev) (hs : isSink ≠ true)
    (pos : ℕ) (hlo : 2 * m - (α_prev + k) % m ≤ pos) (hhi : pos < 2 * m - (α_prev + k) % m + 2 * q * m) :
    blkEval m k q α_prev isSink ((pos : ℤ) - (((2 * q + 3) * m + k : ℕ) : ℤ)) =
      let α := (α_prev + k) % m
      let u := pos - (2 * m - α)
      if u < α then 2 else if u < k then 3 else if u < m + k then 0 else if ((u - k - m) / m) % 2 = 0 then 3 else 0 := by
  set α := (α_prev + k) % m
  have := q3 q m
  have := q5 q m
  have hαeq : α = α_prev + k - m := by
    dsimp only [α]; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have hLp : blkLen m k q α_prev = (5 + 4 * q) * m + 2 * k := if_neg (by omega)
  set u := pos - (2 * m - α)
  dsimp only
  rw [blkEval_sub_prev _ _ _ _ _ _ _ hm hk1 (by omega) le_rfl hs, hLp]
  by_cases huα : u < α
  · rw [if_pos huα, blkVal_C6 m k q α_prev _ hαp hkm hprev_gt (by omega) (by omega) (by omega)]
  · rw [if_neg huα]
    by_cases huk : u < k
    · rw [if_pos huk, blkVal_C7 m k q α_prev _ hαp hkm hprev_gt (by omega) (by omega) (by omega)]
    · rw [if_neg huk]
      by_cases humk : u < m + k
      · rw [if_pos humk, blkVal_C8 m k q α_prev _ hαp hkm hprev_gt (by omega) (by omega) (by omega)]
      · rw [if_neg humk, blkVal_Cins m k q α_prev _ hαp hkm hprev_gt (by omega) (by omega) (by omega),
            show (5 + 4 * q) * m + 2 * k + pos - ((2 * q + 3) * m + k) - (2 * m - α_prev + 2 * q * m) - (4 * m + k) = u - k - m by omega]

private lemma blk_mex_head_ins12_C (m k q α_prev : ℕ) (isSink : Bool)
    (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k < m) (hαp : α_prev < m)
    (hSink : isSink = true → α_prev = m - k) (hprev_gt : m - k < α_prev)
    (pos : ℕ) (hlo : 2 * m - (α_prev + k) % m ≤ pos) (hhi : pos < 2 * m - (α_prev + k) % m + 2 * q * m) :
    blkEval m k q α_prev isSink pos =
      mex {blkEval m k q α_prev isSink (pos - m),
           blkEval m k q α_prev isSink (pos - ((2 * q + 2) * m + k)),
           blkEval m k q α_prev isSink (pos - ((2 * q + 3) * m + k))} := by
  have hs : isSink ≠ true := fun h => by have := hSink h; omega
  have hs2z := c2 q m k
  have hs3z := c3 q m k
  set α := (α_prev + k) % m
  have hαeq : α = α_prev + k - m := by
    dsimp only [α]; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  set u := pos - (2 * m - α)
  rw [hs2z, hs3z,
      blkEval_ins12_v0 m k q α_prev isSink hm pos hlo hhi,
      blkEval_ins12_v1 m k q α_prev isSink hm pos hlo hhi,
      blkEval_ins12_C_v2 m k q α_prev isSink hm hk1 hkm hαp hprev_gt hs pos hlo hhi,
      blkEval_ins12_C_v3 m k q α_prev isSink hm hk1 hkm hαp hprev_gt hs pos hlo hhi]
  dsimp only
  rw [show (α_prev + k) % m = α from rfl, show pos - (2 * m - α) = u from rfl]
  by_cases humk : m + k ≤ u
  · rw [if_neg (show ¬ u < m by omega), if_neg (show ¬ u < k by omega),
        if_neg (show ¬ u < α by omega), if_neg (show ¬ u < m + k by omega),
        sub_div_parity (u - k) m hm (by omega)]
    split_ifs <;> first | omega | (apply eq_mex3_of; decide)
  · by_cases hum : u < m
    · rw [Nat.div_eq_of_lt hum, if_pos hum]
      split_ifs <;> first | omega | (apply eq_mex3_of; decide)
    · rw [if_neg hum, if_neg (show ¬ u < k by omega), if_neg (show ¬ u < α by omega),
          if_pos (show u < m + k by omega), Nat.div_eq_of_lt (show u - k < m by omega)]
      split_ifs <;> first | omega | (apply eq_mex3_of; decide)

private lemma blkEval_A_v0 (m k q α_prev : ℕ) (isSink : Bool)
    (pos : ℕ) (hpos : pos < 2 * m - (α_prev + k) % m) :
    blkEval m k q α_prev isSink pos =
      if pos < m - (α_prev + k) % m then 1 else if pos < m then 0 else 2 := by
  set α := (α_prev + k) % m
  rw [blkEval_nat]
  by_cases h1 : pos < m - α
  · rw [if_pos h1, blkVal_A1 m k q α pos h1]
  · rw [if_neg h1]
    by_cases h2 : pos < m
    · rw [if_pos h2, blkVal_A2 m k q α pos (by omega) h2]
    · rw [if_neg h2, blkVal_A3 m k q α pos (by omega) hpos]

private lemma blk_mex_head_A_B_sink (m k q α_prev : ℕ) (isSink : Bool)
    (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k < m)
    (hSink : isSink = true → α_prev = m - k) (hs : isSink = true)
    (pos : ℕ) (hpos : pos < 2 * m - (α_prev + k) % m) :
    blkEval m k q α_prev isSink pos =
      mex {blkEval m k q α_prev isSink (pos - m),
           blkEval m k q α_prev isSink (pos - ((2 * q + 2) * m + k)),
           blkEval m k q α_prev isSink (pos - ((2 * q + 3) * m + k))} := by
  have := q2 q m
  have := q3 q m
  have hs2z := c2 q m k
  have hs3z := c3 q m k
  have hα0 : (α_prev + k) % m = 0 := by rw [hSink hs, Nat.sub_add_cancel (by omega), Nat.mod_self]
  rw [hs2z, hs3z,
      blkEval_A_v0 m k q α_prev isSink pos hpos,
      blkEval_sub_sink m k q α_prev isSink pos ((2 * q + 2) * m + k) (by omega) hs,
      blkEval_sub_sink m k q α_prev isSink pos ((2 * q + 3) * m + k) (by omega) hs,
      hα0, Nat.sub_zero]
  by_cases h1 : pos < m
  · rw [if_pos h1, blkEval_sub_sink m k q α_prev isSink pos m h1 hs]; apply eq_mex3_of; decide
  · rw [if_neg h1, if_neg h1,
        show blkEval m k q α_prev isSink ((pos : ℤ) - (m : ℤ)) = 1 by
          rw [blkEval_sub_nonneg _ _ _ _ _ _ _ (by omega)]; exact blkVal_A1 m k q _ _ (by omega)]
    apply eq_mex3_of; decide

private lemma blk_mex_head_A_B_lt (m k q α_prev : ℕ) (isSink : Bool)
    (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k < m) (hαp : α_prev < m)
    (hprev_lt : α_prev < m - k) (hs : isSink ≠ true)
    (pos : ℕ) (hpos : pos < 2 * m - (α_prev + k) % m) :
    blkEval m k q α_prev isSink pos =
      mex {blkEval m k q α_prev isSink (pos - m),
           blkEval m k q α_prev isSink (pos - ((2 * q + 2) * m + k)),
           blkEval m k q α_prev isSink (pos - ((2 * q + 3) * m + k))} := by
  have hprev_le : α_prev ≤ m - k := le_of_lt hprev_lt
  set α := (α_prev + k) % m
  have := q2 q m
  have := q3 q m
  have hqm4 : (4 + 4 * q) * m = 4 * m + 2 * (2 * q * m) := by ring
  have hqm_zero := qz q m
  have hqm_pos := qp q m
  have h2q1m : (2 * q - 1) * m = 2 * q * m - m := by rw [Nat.sub_mul, Nat.one_mul]
  have hs2z := c2 q m k
  have hs3z := c3 q m k
  have hαeq : α = α_prev + k := Nat.mod_eq_of_lt (by omega)
  have hLp : blkLen m k q α_prev = (4 + 4 * q) * m + 2 * k := by unfold blkLen; rw [if_pos hprev_lt]
  rw [hs2z, hs3z, blkEval_A_v0 m k q α_prev isSink pos hpos]
  by_cases hp1 : pos < m - α
  · rw [if_pos hp1,
        show blkEval m k q α_prev isSink ((pos : ℤ) - (m : ℤ)) = 0 by
          rw [blkEval_sub_prev _ _ _ _ _ _ _ hm hk1 (by omega) (by omega) hs, hLp]
          by_cases hq0 : q = 0
          · have := hqm_zero hq0; exact blkVal_B4 m k q α_prev _ hprev_le (by omega) (by omega) (by omega)
          · have := hqm_pos hq0
            rw [blkVal_Bins m k q α_prev _ hprev_le (by omega) (by omega) (by omega),
                div_eq_of_bounds _ m (2 * q - 1) hm (by omega) (by rw [Nat.sub_add_cancel (by omega)]; omega),
                if_neg (by omega)],
        show blkEval m k q α_prev isSink ((pos : ℤ) - (((2 * q + 2) * m + k : ℕ) : ℤ)) = 3 by
          rw [blkEval_sub_prev _ _ _ _ _ _ _ hm hk1 (by omega) (by omega) hs, hLp]
          exact blkVal_B2 m k q α_prev _ hprev_le (by omega) (by omega) (by omega),
        show blkEval m k q α_prev isSink ((pos : ℤ) - (((2 * q + 3) * m + k : ℕ) : ℤ)) = 2 by
          rw [blkEval_sub_prev _ _ _ _ _ _ _ hm hk1 (by omega) le_rfl hs, hLp]
          by_cases hq0 : q = 0
          · have := hqm_zero hq0; exact blkVal_A3 m k q α_prev _ (by omega) (by omega)
          · have := hqm_pos hq0
            rw [blkVal_ins12 m k q α_prev _ hαp (by omega) (by omega),
                div_eq_of_bounds _ m (2 * q - 1) hm (by omega) (by rw [Nat.sub_add_cancel (by omega)]; omega),
                if_neg (by omega)]]
    apply eq_mex3_of; decide
  · rw [if_neg hp1]
    by_cases hp2 : pos < m
    · rw [if_pos hp2,
          show blkEval m k q α_prev isSink ((pos : ℤ) - (m : ℤ)) = 3 by
            rw [blkEval_sub_prev _ _ _ _ _ _ _ hm hk1 hp2 (by omega) hs, hLp]
            exact blkVal_B5 m k q α_prev _ hprev_le (by omega) (by omega) (by omega),
          show blkEval m k q α_prev isSink ((pos : ℤ) - (((2 * q + 2) * m + k : ℕ) : ℤ)) = 2 by
            rw [blkEval_sub_prev _ _ _ _ _ _ _ hm hk1 (by omega) (by omega) hs, hLp]
            exact blkVal_B3 m k q α_prev _ (le_of_lt hkm) hprev_le (by omega) (by omega) (by omega),
          show blkEval m k q α_prev isSink ((pos : ℤ) - (((2 * q + 3) * m + k : ℕ) : ℤ)) = 1 by
            rw [blkEval_sub_prev _ _ _ _ _ _ _ hm hk1 (by omega) le_rfl hs, hLp]
            exact blkVal_B1 m k q α_prev _ hprev_le (by omega) (by omega)]
      apply eq_mex3_of; decide
    · rw [if_neg hp2,
          show blkEval m k q α_prev isSink ((pos : ℤ) - (m : ℤ)) = 1 by
            rw [blkEval_sub_nonneg _ _ _ _ _ _ _ (by omega)]; exact blkVal_A1 m k q α _ (by omega),
          show blkEval m k q α_prev isSink ((pos : ℤ) - (((2 * q + 2) * m + k : ℕ) : ℤ)) = 0 by
            rw [blkEval_sub_prev _ _ _ _ _ _ _ hm hk1 (by omega) (by omega) hs, hLp]
            exact blkVal_B4 m k q α_prev _ hprev_le (by omega) (by omega) (by omega),
          show blkEval m k q α_prev isSink ((pos : ℤ) - (((2 * q + 3) * m + k : ℕ) : ℤ)) = 3 by
            rw [blkEval_sub_prev _ _ _ _ _ _ _ hm hk1 (by omega) le_rfl hs, hLp]
            exact blkVal_B2 m k q α_prev _ hprev_le (by omega) (by omega) (by omega)]
      apply eq_mex3_of; decide

private lemma blkEval_A_B_eq_lo_v2 (m k q α_prev : ℕ) (isSink : Bool)
    (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k < m)
    (hprev_eq : α_prev = m - k) (hs : isSink ≠ true)
    (pos : ℕ) (hp1 : pos < m) :
    blkEval m k q α_prev isSink ((pos : ℤ) - (((2 * q + 2) * m + k : ℕ) : ℤ)) ≠ 1 := by
  have hprev_le : α_prev ≤ m - k := le_of_eq hprev_eq
  have := q2 q m
  have := q3 q m
  have := q5 q m
  have hqm_zero := qz q m
  have hqm_pos := qp q m
  have hLp : blkLen m k q α_prev = (5 + 4 * q) * m + 2 * k := if_neg (by omega)
  rw [blkEval_sub_prev _ _ _ _ _ _ _ hm hk1 (by omega) (by omega) hs, hLp]
  by_cases hpk : pos < k
  · rw [blkVal_B4 m k q α_prev _ hprev_le (by omega) (by omega) (by omega)]; omega
  · by_cases hq0 : q = 0
    · have := hqm_zero hq0; rw [blkVal_B5 m k q α_prev _ hprev_le (by omega) (by omega) (by omega)]; omega
    · have := hqm_pos hq0; rw [blkVal_Bins m k q α_prev _ hprev_le (by omega) (by omega) (by omega)]; split_ifs <;> omega

private lemma blk_mex_head_A_B_eq_lo (m k q α_prev : ℕ) (isSink : Bool)
    (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k < m)
    (hprev_eq : α_prev = m - k) (hs : isSink ≠ true)
    (pos : ℕ) (hp1 : pos < m) :
    blkEval m k q α_prev isSink pos =
      mex {blkEval m k q α_prev isSink (pos - m),
           blkEval m k q α_prev isSink (pos - ((2 * q + 2) * m + k)),
           blkEval m k q α_prev isSink (pos - ((2 * q + 3) * m + k))} := by
  have hprev_le : α_prev ≤ m - k := le_of_eq hprev_eq
  set α := (α_prev + k) % m
  have := q2 q m
  have := q3 q m
  have := q5 q m
  have hs2z := c2 q m k
  have hs3z := c3 q m k
  have hα0 : α = 0 := by dsimp only [α]; rw [hprev_eq, Nat.sub_add_cancel (by omega), Nat.mod_self]
  have hLp : blkLen m k q α_prev = (5 + 4 * q) * m + 2 * k := if_neg (by omega)
  rw [hs2z, hs3z, blkEval_A_v0 m k q α_prev isSink pos (by omega), show (α_prev + k) % m = α from rfl, hα0, Nat.sub_zero,
      if_pos hp1,
      show blkEval m k q α_prev isSink ((pos : ℤ) - (m : ℤ)) = 0 by
        rw [blkEval_sub_prev _ _ _ _ _ _ _ hm hk1 hp1 (by omega) hs, hLp]
        exact blkVal_BZ m k q α_prev _ hprev_le (by omega) (by omega),
      show blkEval m k q α_prev isSink ((pos : ℤ) - (((2 * q + 3) * m + k : ℕ) : ℤ)) = 2 by
        rw [blkEval_sub_prev _ _ _ _ _ _ _ hm hk1 (by omega) le_rfl hs, hLp]
        exact blkVal_B3 m k q α_prev _ (le_of_lt hkm) hprev_le (by omega) (by omega) (by omega)]
  have hv2 := blkEval_A_B_eq_lo_v2 m k q α_prev isSink hm hk1 hkm hprev_eq hs pos hp1
  generalize blkEval m k q α_prev isSink ((pos : ℤ) - (((2 * q + 2) * m + k : ℕ) : ℤ)) = v2 at hv2 ⊢
  apply eq_mex3_of; split_ifs <;> omega

private lemma blkEval_A_B_eq_hi_1_v2 (m k q α_prev : ℕ) (isSink : Bool)
    (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k < m)
    (hprev_eq : α_prev = m - k) (hs : isSink ≠ true)
    (pos : ℕ) (hp1 : ¬ pos < m) (hpk : pos < m + k) :
    blkEval m k q α_prev isSink ((pos : ℤ) - (((2 * q + 2) * m + k : ℕ) : ℤ)) = 3 := by
  have hprev_le : α_prev ≤ m - k := le_of_eq hprev_eq
  have := q2 q m
  have := q3 q m
  have := q5 q m
  have hqm_zero := qz q m
  have hqm_pos := qp q m
  have hLp : blkLen m k q α_prev = (5 + 4 * q) * m + 2 * k := if_neg (by omega)
  rw [blkEval_sub_prev _ _ _ _ _ _ _ hm hk1 (by omega) (by omega) hs, hLp]
  by_cases hq0 : q = 0
  · have := hqm_zero hq0; exact blkVal_B5 m k q α_prev _ hprev_le (by omega) (by omega) (by omega)
  · have := hqm_pos hq0
    rw [blkVal_Bins m k q α_prev _ hprev_le (by omega) (by omega) (by omega),
        Nat.div_eq_of_lt (by omega)]; simp

private lemma blk_mex_head_A_B_eq_hi_1 (m k q α_prev : ℕ) (isSink : Bool)
    (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k < m)
    (hprev_eq : α_prev = m - k) (hs : isSink ≠ true)
    (pos : ℕ) (hp1 : ¬ pos < m) (hpk : pos < m + k) :
    blkEval m k q α_prev isSink pos =
      mex {blkEval m k q α_prev isSink (pos - m),
           blkEval m k q α_prev isSink (pos - ((2 * q + 2) * m + k)),
           blkEval m k q α_prev isSink (pos - ((2 * q + 3) * m + k))} := by
  have hprev_le : α_prev ≤ m - k := le_of_eq hprev_eq
  set α := (α_prev + k) % m
  have := q3 q m
  have := q5 q m
  have hs2z := c2 q m k
  have hs3z := c3 q m k
  have hα0 : α = 0 := by dsimp only [α]; rw [hprev_eq, Nat.sub_add_cancel (by omega), Nat.mod_self]
  have hLp : blkLen m k q α_prev = (5 + 4 * q) * m + 2 * k := if_neg (by omega)
  rw [hs2z, hs3z, blkEval_A_v0 m k q α_prev isSink pos (by omega), show (α_prev + k) % m = α from rfl, hα0, Nat.sub_zero,
      if_neg hp1, if_neg hp1,
      show blkEval m k q α_prev isSink ((pos : ℤ) - (m : ℤ)) = 1 by
        rw [blkEval_sub_nonneg _ _ _ _ _ _ _ (by omega)]; exact blkVal_A1 m k q α _ (by omega),
      show blkEval m k q α_prev isSink ((pos : ℤ) - (((2 * q + 3) * m + k : ℕ) : ℤ)) = 0 by
        rw [blkEval_sub_prev _ _ _ _ _ _ _ hm hk1 (by omega) le_rfl hs, hLp]
        exact blkVal_B4 m k q α_prev _ hprev_le (by omega) (by omega) (by omega),
      blkEval_A_B_eq_hi_1_v2 m k q α_prev isSink hm hk1 hkm hprev_eq hs pos hp1 hpk]
  apply eq_mex3_of; decide

private lemma blkEval_A_B_eq_hi_2_v3 (m k q α_prev : ℕ) (isSink : Bool)
    (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k < m)
    (hprev_eq : α_prev = m - k) (hs : isSink ≠ true)
    (pos : ℕ) (hpk : ¬ pos < m + k) (hpos : pos < 2 * m) :
    blkEval m k q α_prev isSink ((pos : ℤ) - (((2 * q + 3) * m + k : ℕ) : ℤ)) = 3 := by
  have hprev_le : α_prev ≤ m - k := le_of_eq hprev_eq
  have := q3 q m
  have := q5 q m
  have hqm_zero := qz q m
  have hqm_pos := qp q m
  have hLp : blkLen m k q α_prev = (5 + 4 * q) * m + 2 * k := if_neg (by omega)
  rw [blkEval_sub_prev _ _ _ _ _ _ _ hm hk1 (by omega) le_rfl hs, hLp]
  by_cases hq0 : q = 0
  · have := hqm_zero hq0; exact blkVal_B5 m k q α_prev _ hprev_le (by omega) (by omega) (by omega)
  · have := hqm_pos hq0
    rw [blkVal_Bins m k q α_prev _ hprev_le (by omega) (by omega) (by omega),
        Nat.div_eq_of_lt (by omega)]; simp

private lemma blkEval_A_B_eq_hi_2_v2 (m k q α_prev : ℕ) (isSink : Bool)
    (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k < m)
    (hprev_eq : α_prev = m - k) (hs : isSink ≠ true)
    (pos : ℕ) (hpk : ¬ pos < m + k) (hpos : pos < 2 * m) :
    blkEval m k q α_prev isSink ((pos : ℤ) - (((2 * q + 2) * m + k : ℕ) : ℤ)) = 0 := by
  have hprev_le : α_prev ≤ m - k := le_of_eq hprev_eq
  have := q2 q m
  have := q3 q m
  have := q5 q m
  have hqm_zero := qz q m
  have hqm_pos := qp q m
  have hLp : blkLen m k q α_prev = (5 + 4 * q) * m + 2 * k := if_neg (by omega)
  rw [blkEval_sub_prev _ _ _ _ _ _ _ hm hk1 (by omega) (by omega) hs, hLp]
  by_cases hq0 : q = 0
  · have := hqm_zero hq0; exact blkVal_BZ m k q α_prev _ hprev_le (by omega) (by omega)
  · have := hqm_pos hq0
    rw [blkVal_Bins m k q α_prev _ hprev_le (by omega) (by omega) (by omega),
        div_eq_of_bounds _ m 1 hm (by omega) (by omega)]; simp

private lemma blk_mex_head_A_B_eq_hi_2 (m k q α_prev : ℕ) (isSink : Bool)
    (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k < m)
    (hprev_eq : α_prev = m - k) (hs : isSink ≠ true)
    (pos : ℕ) (hp1 : ¬ pos < m) (hpk : ¬ pos < m + k) (hpos : pos < 2 * m - (α_prev + k) % m) :
    blkEval m k q α_prev isSink pos =
      mex {blkEval m k q α_prev isSink (pos - m),
           blkEval m k q α_prev isSink (pos - ((2 * q + 2) * m + k)),
           blkEval m k q α_prev isSink (pos - ((2 * q + 3) * m + k))} := by
  set α := (α_prev + k) % m
  have hs2z := c2 q m k
  have hs3z := c3 q m k
  have hα0 : α = 0 := by dsimp only [α]; rw [hprev_eq, Nat.sub_add_cancel (by omega), Nat.mod_self]
  rw [hs2z, hs3z, blkEval_A_v0 m k q α_prev isSink pos hpos, show (α_prev + k) % m = α from rfl, hα0, Nat.sub_zero,
      if_neg hp1, if_neg hp1,
      show blkEval m k q α_prev isSink ((pos : ℤ) - (m : ℤ)) = 1 by
        rw [blkEval_sub_nonneg _ _ _ _ _ _ _ (by omega)]; exact blkVal_A1 m k q α _ (by omega),
      blkEval_A_B_eq_hi_2_v3 m k q α_prev isSink hm hk1 hkm hprev_eq hs pos hpk (by omega),
      blkEval_A_B_eq_hi_2_v2 m k q α_prev isSink hm hk1 hkm hprev_eq hs pos hpk (by omega)]
  apply eq_mex3_of; decide

private lemma blkEval_A_C_lo_v1 (m k q α_prev : ℕ) (isSink : Bool)
    (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k < m) (hαp : α_prev < m)
    (hprev_gt : m - k < α_prev) (hs : isSink ≠ true)
    (pos : ℕ) (hp1 : pos < m - (α_prev + k) % m) :
    blkEval m k q α_prev isSink ((pos : ℤ) - (m : ℤ)) = 0 := by
  set α := (α_prev + k) % m
  have := q3 q m
  have := q5 q m
  have hqm_zero := qz q m
  have hqm_pos := qp q m
  have h2q1m : (2 * q - 1) * m = 2 * q * m - m := by rw [Nat.sub_mul, Nat.one_mul]
  have hαeq : α = α_prev + k - m := by
    dsimp only [α]; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have hLp : blkLen m k q α_prev = (5 + 4 * q) * m + 2 * k := if_neg (by omega)
  rw [blkEval_sub_prev _ _ _ _ _ _ _ hm hk1 (by omega) (by omega) hs, hLp]
  by_cases hq0 : q = 0
  · have := hqm_zero hq0; exact blkVal_C8 m k q α_prev _ hαp hkm hprev_gt (by omega) (by omega) (by omega)
  · have := hqm_pos hq0
    rw [blkVal_Cins m k q α_prev _ hαp hkm hprev_gt (by omega) (by omega) (by omega),
        div_eq_of_bounds _ m (2 * q - 1) hm (by omega) (by rw [Nat.sub_add_cancel (by omega)]; omega),
        if_neg (by omega)]

private lemma blk_mex_head_A_C_lo (m k q α_prev : ℕ) (isSink : Bool)
    (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k < m) (hαp : α_prev < m)
    (hprev_gt : m - k < α_prev) (hs : isSink ≠ true)
    (pos : ℕ) (hp1 : pos < m - (α_prev + k) % m) :
    blkEval m k q α_prev isSink pos =
      mex {blkEval m k q α_prev isSink (pos - m),
           blkEval m k q α_prev isSink (pos - ((2 * q + 2) * m + k)),
           blkEval m k q α_prev isSink (pos - ((2 * q + 3) * m + k))} := by
  set α := (α_prev + k) % m
  have := q2 q m
  have := q3 q m
  have := q5 q m
  have hs2z := c2 q m k
  have hs3z := c3 q m k
  have hαeq : α = α_prev + k - m := by
    dsimp only [α]; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have hLp : blkLen m k q α_prev = (5 + 4 * q) * m + 2 * k := if_neg (by omega)
  rw [hs2z, hs3z, blkEval_A_v0 m k q α_prev isSink pos (by omega), if_pos hp1,
      blkEval_A_C_lo_v1 m k q α_prev isSink hm hk1 hkm hαp hprev_gt hs pos hp1,
      show blkEval m k q α_prev isSink ((pos : ℤ) - (((2 * q + 3) * m + k : ℕ) : ℤ)) = 2 by
        rw [blkEval_sub_prev _ _ _ _ _ _ _ hm hk1 (by omega) le_rfl hs, hLp]
        exact blkVal_C2 m k q α_prev _ hαp hkm hprev_gt (by omega) (by omega) (by omega)]
  have hv2 : blkEval m k q α_prev isSink ((pos : ℤ) - (((2 * q + 2) * m + k : ℕ) : ℤ)) ≠ 1 := by
    rw [blkEval_sub_prev _ _ _ _ _ _ _ hm hk1 (by omega) (by omega) hs, hLp]
    by_cases hpk : α + pos < k
    · rw [blkVal_C4 m k q α_prev _ hαp hkm hprev_gt (by omega) (by omega) (by omega)]; omega
    · rw [blkVal_C5 m k q α_prev _ hαp hkm hprev_gt (by omega) (by omega) (by omega)]; omega
  generalize blkEval m k q α_prev isSink ((pos : ℤ) - (((2 * q + 2) * m + k : ℕ) : ℤ)) = v2 at hv2 ⊢
  apply eq_mex3_of; split_ifs <;> omega

private lemma blk_mex_head_A_C_hi (m k q α_prev : ℕ) (isSink : Bool)
    (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k < m) (hαp : α_prev < m)
    (hprev_gt : m - k < α_prev) (hs : isSink ≠ true)
    (pos : ℕ) (hp1 : ¬ pos < m - (α_prev + k) % m) (hpos : pos < 2 * m - (α_prev + k) % m) :
    blkEval m k q α_prev isSink pos =
      mex {blkEval m k q α_prev isSink (pos - m),
           blkEval m k q α_prev isSink (pos - ((2 * q + 2) * m + k)),
           blkEval m k q α_prev isSink (pos - ((2 * q + 3) * m + k))} := by
  set α := (α_prev + k) % m
  have := q2 q m
  have := q3 q m
  have := q5 q m
  have hs2z := c2 q m k
  have hs3z := c3 q m k
  have hαeq : α = α_prev + k - m := by
    dsimp only [α]; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have hLp : blkLen m k q α_prev = (5 + 4 * q) * m + 2 * k := if_neg (by omega)
  rw [hs2z, hs3z, blkEval_A_v0 m k q α_prev isSink pos hpos, if_neg hp1]
  by_cases hp2 : pos < m
  · rw [if_pos hp2,
        show blkEval m k q α_prev isSink ((pos : ℤ) - (m : ℤ)) = 3 by
          rw [blkEval_sub_prev _ _ _ _ _ _ _ hm hk1 hp2 (by omega) hs, hLp]
          exact blkVal_C9 m k q α_prev _ hαp hkm hprev_gt (by omega) (by omega),
        show blkEval m k q α_prev isSink ((pos : ℤ) - (((2 * q + 2) * m + k : ℕ) : ℤ)) = 2 by
          rw [blkEval_sub_prev _ _ _ _ _ _ _ hm hk1 (by omega) (by omega) hs, hLp]
          exact blkVal_C6 m k q α_prev _ hαp hkm hprev_gt (by omega) (by omega) (by omega),
        show blkEval m k q α_prev isSink ((pos : ℤ) - (((2 * q + 3) * m + k : ℕ) : ℤ)) = 1 by
          rw [blkEval_sub_prev _ _ _ _ _ _ _ hm hk1 (by omega) le_rfl hs, hLp]
          exact blkVal_C3 m k q α_prev _ hαp hkm hprev_gt (by omega) (by omega) (by omega)]
    apply eq_mex3_of; decide
  · rw [if_neg hp2,
        show blkEval m k q α_prev isSink ((pos : ℤ) - (m : ℤ)) = 1 by
          rw [blkEval_sub_nonneg _ _ _ _ _ _ _ (by omega)]; exact blkVal_A1 m k q α _ (by omega)]
    by_cases hmk : α + pos < m + k
    · rw [show blkEval m k q α_prev isSink ((pos : ℤ) - (((2 * q + 2) * m + k : ℕ) : ℤ)) = 3 by
            rw [blkEval_sub_prev _ _ _ _ _ _ _ hm hk1 (by omega) (by omega) hs, hLp]
            exact blkVal_C7 m k q α_prev _ hαp hkm hprev_gt (by omega) (by omega) (by omega),
          show blkEval m k q α_prev isSink ((pos : ℤ) - (((2 * q + 3) * m + k : ℕ) : ℤ)) = 0 by
            rw [blkEval_sub_prev _ _ _ _ _ _ _ hm hk1 (by omega) le_rfl hs, hLp]
            exact blkVal_C4 m k q α_prev _ hαp hkm hprev_gt (by omega) (by omega) (by omega)]
      apply eq_mex3_of; decide
    · rw [show blkEval m k q α_prev isSink ((pos : ℤ) - (((2 * q + 2) * m + k : ℕ) : ℤ)) = 0 by
            rw [blkEval_sub_prev _ _ _ _ _ _ _ hm hk1 (by omega) (by omega) hs, hLp]
            exact blkVal_C8 m k q α_prev _ hαp hkm hprev_gt (by omega) (by omega) (by omega),
          show blkEval m k q α_prev isSink ((pos : ℤ) - (((2 * q + 3) * m + k : ℕ) : ℤ)) = 3 by
            rw [blkEval_sub_prev _ _ _ _ _ _ _ hm hk1 (by omega) le_rfl hs, hLp]
            exact blkVal_C5 m k q α_prev _ hαp hkm hprev_gt (by omega) (by omega) (by omega)]
      apply eq_mex3_of; decide

private lemma blkVal_prev_tail_B_short (m k q α_prev w : ℕ)
    (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k < m) (hprev_lt : α_prev < m - k)
    (hw1 : 1 ≤ w) (hw2 : w ≤ m + (α_prev + k) + k) :
    blkVal m k q α_prev (blkLen m k q α_prev - w) =
      if w ≤ α_prev + k then 3
      else if q = 0 then (if w ≤ m + k then 0 else 2)
      else (if w ≤ m + (α_prev + k) then 0 else 3) := by
  have hqm4 : (4 + 4 * q) * m = 4 * m + 2 * (2 * q * m) := by ring
  have hqm_zero := qz q m
  have hqm_pos := qp q m
  have h2q1m : (2 * q - 1) * m = 2 * q * m - m := by rw [Nat.sub_mul, Nat.one_mul]
  have h2q2m : (2 * q - 2) * m = 2 * q * m - 2 * m := by rw [Nat.sub_mul]
  have hLp : blkLen m k q α_prev = (4 + 4 * q) * m + 2 * k := by unfold blkLen; rw [if_pos hprev_lt]
  rw [hLp]
  by_cases h1 : w ≤ α_prev + k
  · rw [if_pos h1, blkVal_B5 m k q α_prev _ (by omega) (by omega) (by omega) (by omega)]
  · rw [if_neg h1]
    by_cases hq0 : q = 0
    · have := hqm_zero hq0; rw [if_pos hq0]
      by_cases h2 : w ≤ m + k
      · rw [if_pos h2, blkVal_B4 m k q α_prev _ (by omega) (by omega) (by omega) (by omega)]
      · rw [if_neg h2, blkVal_B3 m k q α_prev _ (le_of_lt hkm) (by omega) (by omega) (by omega) (by omega)]
    · have := hqm_pos hq0; rw [if_neg hq0]
      rw [blkVal_Bins m k q α_prev _ (by omega) (by omega) (by omega) (by omega)]
      by_cases h2 : w ≤ m + (α_prev + k)
      · rw [if_pos h2,
            div_eq_of_bounds _ m (2 * q - 1) hm (by omega) (by rw [Nat.sub_add_cancel (by omega)]; omega),
            if_neg (by omega)]
      · rw [if_neg h2,
            div_eq_of_bounds _ m (2 * q - 2) hm (by omega) (by rw [show 2 * q - 2 + 1 = 2 * q - 1 by omega]; omega),
            if_pos (by omega)]

private lemma blkVal_prev_tail_C (m k q α_prev w : ℕ)
    (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k < m) (hprev_gt : m - k < α_prev) (hαp : α_prev < m)
    (hw1 : 1 ≤ w) (hw2 : w ≤ m + (α_prev + k - m) + k) :
    blkVal m k q α_prev (blkLen m k q α_prev - w) =
      if w ≤ α_prev + k - m then 3
      else if w ≤ m + (α_prev + k - m) then 0
      else if q = 0 ∧ m + k < w then 2
      else 3 := by
  have := q5 q m
  have hqm_zero := qz q m
  have hqm_pos := qp q m
  have h2q1m : (2 * q - 1) * m = 2 * q * m - m := by rw [Nat.sub_mul, Nat.one_mul]
  have h2q2m : (2 * q - 2) * m = 2 * q * m - 2 * m := by rw [Nat.sub_mul]
  have hLp : blkLen m k q α_prev = (5 + 4 * q) * m + 2 * k := if_neg (by omega)
  rw [hLp]
  by_cases h1 : w ≤ α_prev + k - m
  · rw [if_pos h1, blkVal_C9 m k q α_prev _ hαp hkm hprev_gt (by omega) (by omega)]
  · rw [if_neg h1]
    by_cases h2 : w ≤ m + (α_prev + k - m)
    · rw [if_pos h2]
      by_cases hq0 : q = 0
      · have := hqm_zero hq0; exact blkVal_C8 m k q α_prev _ hαp hkm hprev_gt (by omega) (by omega) (by omega)
      · have := hqm_pos hq0
        rw [blkVal_Cins m k q α_prev _ hαp hkm hprev_gt (by omega) (by omega) (by omega),
            div_eq_of_bounds _ m (2 * q - 1) hm (by omega) (by rw [Nat.sub_add_cancel (by omega)]; omega),
            if_neg (by omega)]
    · rw [if_neg h2]
      by_cases hq0 : q = 0
      · have := hqm_zero hq0
        by_cases hmk : m + k < w
        · rw [if_pos ⟨hq0, hmk⟩, blkVal_C6 m k q α_prev _ hαp hkm hprev_gt (by omega) (by omega) (by omega)]
        · rw [if_neg (by omega), blkVal_C7 m k q α_prev _ hαp hkm hprev_gt (by omega) (by omega) (by omega)]
      · have := hqm_pos hq0
        rw [if_neg (by omega), blkVal_Cins m k q α_prev _ hαp hkm hprev_gt (by omega) (by omega) (by omega),
            div_eq_of_bounds _ m (2 * q - 2) hm (by omega) (by rw [show 2 * q - 2 + 1 = 2 * q - 1 by omega]; omega),
            if_pos (by omega)]

private lemma blkEval_B123_v0 (m k q α_prev : ℕ) (isSink : Bool)
    (hm : 1 ≤ m) (hkm : k < m) (hαle : (α_prev + k) % m ≤ m - k)
    (pos : ℕ) (hlo : 2 * m - (α_prev + k) % m + 2 * q * m ≤ pos) (hhi : pos < (2 * q + 3) * m + k) :
    blkEval m k q α_prev isSink pos =
      let α := (α_prev + k) % m
      let t := pos - (2 * m - α + 2 * q * m)
      if t < α + k then 1 else if t < m then 3 else 2 := by
  set α := (α_prev + k) % m
  have := q3 q m
  have hαlt : α < m := Nat.mod_lt _ (by omega)
  set t := pos - (2 * m - α + 2 * q * m)
  dsimp only; rw [blkEval_nat]
  by_cases h1 : t < α + k
  · rw [if_pos h1, blkVal_B1 m k q α pos hαle hlo h1]
  · rw [if_neg h1]
    by_cases h2 : t < m
    · rw [if_pos h2, blkVal_B2 m k q α pos hαle hlo (by omega) h2]
    · rw [if_neg h2, blkVal_B3 m k q α pos (le_of_lt hkm) hαle hlo (by omega) (by omega)]

private lemma blkEval_B123_v1 (m k q α_prev : ℕ) (isSink : Bool)
    (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k < m) (hαle : (α_prev + k) % m ≤ m - k)
    (pos : ℕ) (hlo : 2 * m - (α_prev + k) % m + 2 * q * m ≤ pos) (hhi : pos < (2 * q + 3) * m + k) :
    blkEval m k q α_prev isSink ((pos : ℤ) - (m : ℤ)) =
      let α := (α_prev + k) % m
      let t := pos - (2 * m - α + 2 * q * m)
      if t < α + k then (if q = 0 ∧ t < α then 0 else 2) else if t < m then 2 else 1 := by
  set α := (α_prev + k) % m
  have := q3 q m
  have hqm_zero := qz q m
  have hqm_pos := qp q m
  have h2q1m : (2 * q - 1) * m = 2 * q * m - m := by rw [Nat.sub_mul, Nat.one_mul]
  have hαlt : α < m := Nat.mod_lt _ (by omega)
  set t := pos - (2 * m - α + 2 * q * m)
  dsimp only; rw [blkEval_sub_nonneg _ _ _ _ _ _ _ (by omega)]
  by_cases h2 : t < m
  · by_cases hq0 : q = 0
    · have := hqm_zero hq0
      by_cases htα : t < α
      · rw [if_pos (by omega), if_pos ⟨hq0, htα⟩, blkVal_A2 m k q α _ (by omega) (by omega)]
      · rw [blkVal_A3 m k q α _ (by omega) (by omega)]; split_ifs <;> omega
    · have := hqm_pos hq0
      rw [blkVal_ins12 m k q α _ hαlt (by omega) (by omega),
          div_eq_of_bounds _ m (2 * q - 1) hm (by omega) (by rw [Nat.sub_add_cancel (by omega)]; omega),
          if_neg (by omega)]; split_ifs <;> omega
  · rw [if_neg (by omega), if_neg h2, blkVal_B1 m k q α _ hαle (by omega) (by omega)]

private lemma blkEval_v2_ge (m k q α_prev : ℕ) (isSink : Bool)
    (hm : 1 ≤ m) (pos : ℕ) (hge : (2 * q + 2) * m + k ≤ pos) (hhi : pos < (2 * q + 3) * m + k) :
    blkEval m k q α_prev isSink ((pos : ℤ) - (((2 * q + 2) * m + k : ℕ) : ℤ)) =
      let α := (α_prev + k) % m
      let t := pos - (2 * m - α + 2 * q * m)
      if t < m + k then 1 else 0 := by
  set α := (α_prev + k) % m
  have := q2 q m
  have := q3 q m
  have hαlt : α < m := Nat.mod_lt _ (by omega)
  set t := pos - (2 * m - α + 2 * q * m)
  dsimp only; rw [blkEval_sub_nonneg _ _ _ _ _ _ _ hge]
  by_cases hmk : t < m + k
  · rw [if_pos hmk, blkVal_A1 m k q α _ (by omega)]
  · rw [if_neg hmk, blkVal_A2 m k q α _ (by omega) (by omega)]

private lemma blk_mex_head_B123_sink (m k q α_prev : ℕ) (isSink : Bool)
    (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k < m)
    (hSink : isSink = true → α_prev = m - k) (hs : isSink = true)
    (hαle : (α_prev + k) % m ≤ m - k)
    (pos : ℕ) (hlo : 2 * m - (α_prev + k) % m + 2 * q * m ≤ pos) (hhi : pos < (2 * q + 3) * m + k) :
    blkEval m k q α_prev isSink pos =
      mex {blkEval m k q α_prev isSink (pos - m),
           blkEval m k q α_prev isSink (pos - ((2 * q + 2) * m + k)),
           blkEval m k q α_prev isSink (pos - ((2 * q + 3) * m + k))} := by
  have := q2 q m
  have := q3 q m
  have hs2z := c2 q m k
  have hs3z := c3 q m k
  have hα0 : (α_prev + k) % m = 0 := by rw [hSink hs, Nat.sub_add_cancel (by omega), Nat.mod_self]
  set t := pos - (2 * m - (α_prev + k) % m + 2 * q * m)
  rw [hs2z, hs3z,
      blkEval_B123_v0 m k q α_prev isSink hm hkm hαle pos hlo hhi,
      blkEval_B123_v1 m k q α_prev isSink hm hk1 hkm hαle pos hlo hhi,
      blkEval_sub_sink m k q α_prev isSink pos ((2 * q + 3) * m + k) hhi hs]
  dsimp only
  by_cases h1 : t < (α_prev + k) % m + k
  · rw [if_pos h1, if_pos h1,
        blkEval_sub_sink m k q α_prev isSink pos ((2 * q + 2) * m + k) (by omega) hs, hα0]
    split_ifs <;> first | omega | (apply eq_mex3_of; decide)
  · rw [if_neg h1, if_neg h1,
        blkEval_v2_ge m k q α_prev isSink hm pos (by omega) hhi]
    dsimp only
    split_ifs <;> first | omega | (apply eq_mex3_of; decide)

private lemma blk_mex_head_B123_B_lt (m k q α_prev : ℕ) (isSink : Bool)
    (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k < m) (hprev_lt : α_prev < m - k) (hs : isSink ≠ true)
    (hαle : (α_prev + k) % m ≤ m - k)
    (pos : ℕ) (hlo : 2 * m - (α_prev + k) % m + 2 * q * m ≤ pos) (hhi : pos < (2 * q + 3) * m + k) :
    blkEval m k q α_prev isSink pos =
      mex {blkEval m k q α_prev isSink (pos - m),
           blkEval m k q α_prev isSink (pos - ((2 * q + 2) * m + k)),
           blkEval m k q α_prev isSink (pos - ((2 * q + 3) * m + k))} := by
  set α := (α_prev + k) % m
  have := q2 q m
  have := q3 q m
  have hs2z := c2 q m k
  have hs3z := c3 q m k
  have hαeq : α = α_prev + k := Nat.mod_eq_of_lt (by omega)
  set t := pos - (2 * m - α + 2 * q * m)
  rw [hs2z, hs3z,
      blkEval_B123_v0 m k q α_prev isSink hm hkm hαle pos hlo hhi,
      blkEval_B123_v1 m k q α_prev isSink hm hk1 hkm hαle pos hlo hhi,
      blkEval_sub_prev' m k q α_prev isSink pos ((2 * q + 3) * m + k) hm hk1 hhi le_rfl hs,
      show (2 * q + 3) * m + k - pos = m + (α + k) - t by omega,
      blkVal_prev_tail_B_short m k q α_prev (m + (α + k) - t) hm hk1 hkm hprev_lt (by omega) (by omega)]
  dsimp only
  by_cases h1 : t < α + k
  · rw [if_pos h1, if_pos h1,
        blkEval_sub_prev' m k q α_prev isSink pos ((2 * q + 2) * m + k) hm hk1 (by omega) (by omega) hs,
        show (2 * q + 2) * m + k - pos = (α + k) - t by omega,
        blkVal_prev_tail_B_short m k q α_prev (α + k - t) hm hk1 hkm hprev_lt (by omega) (by omega)]
    split_ifs <;> first | omega | (apply eq_mex3_of; decide)
  · rw [if_neg h1, if_neg h1,
        blkEval_v2_ge m k q α_prev isSink hm pos (by omega) hhi]
    dsimp only
    split_ifs <;> first | omega | (apply eq_mex3_of; decide)

private lemma blk_mex_head_B123_B_eq (m k q α_prev : ℕ) (isSink : Bool)
    (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k < m) (hprev_eq : α_prev = m - k) (hs : isSink ≠ true)
    (hαle : (α_prev + k) % m ≤ m - k)
    (pos : ℕ) (hlo : 2 * m - (α_prev + k) % m + 2 * q * m ≤ pos) (hhi : pos < (2 * q + 3) * m + k) :
    blkEval m k q α_prev isSink pos =
      mex {blkEval m k q α_prev isSink (pos - m),
           blkEval m k q α_prev isSink (pos - ((2 * q + 2) * m + k)),
           blkEval m k q α_prev isSink (pos - ((2 * q + 3) * m + k))} := by
  have hprev_le : α_prev ≤ m - k := le_of_eq hprev_eq
  set α := (α_prev + k) % m
  have := q2 q m
  have := q3 q m
  have := q5 q m
  have hs2z := c2 q m k
  have hs3z := c3 q m k
  have hα0 : α = 0 := by dsimp only [α]; rw [hprev_eq, Nat.sub_add_cancel (by omega), Nat.mod_self]
  have hLp : blkLen m k q α_prev = (5 + 4 * q) * m + 2 * k := if_neg (by omega)
  set t := pos - (2 * m - α + 2 * q * m)
  have htail : ∀ w : ℕ, 1 ≤ w → w ≤ m + (α + k) → blkVal m k q α_prev (blkLen m k q α_prev - w) = if w ≤ m then 0 else 3 := by
    intro w hw1 hw2; rw [hLp]
    by_cases hwm : w ≤ m
    · rw [if_pos hwm, blkVal_BZ m k q α_prev _ hprev_le (by omega) (by omega)]
    · rw [if_neg hwm, blkVal_B5 m k q α_prev _ hprev_le (by omega) (by omega) (by omega)]
  rw [hs2z, hs3z,
      blkEval_B123_v0 m k q α_prev isSink hm hkm hαle pos hlo hhi,
      blkEval_B123_v1 m k q α_prev isSink hm hk1 hkm hαle pos hlo hhi,
      blkEval_sub_prev' m k q α_prev isSink pos ((2 * q + 3) * m + k) hm hk1 hhi le_rfl hs,
      show (2 * q + 3) * m + k - pos = m + (α + k) - t by omega,
      htail (m + (α + k) - t) (by omega) (by omega)]
  dsimp only
  by_cases h1 : t < α + k
  · rw [if_pos h1, if_pos h1,
        blkEval_sub_prev' m k q α_prev isSink pos ((2 * q + 2) * m + k) hm hk1 (by omega) (by omega) hs,
        show (2 * q + 2) * m + k - pos = (α + k) - t by omega,
        htail (α + k - t) (by omega) (by omega), hα0]
    split_ifs <;> first | omega | (apply eq_mex3_of; decide)
  · rw [if_neg h1, if_neg h1,
        blkEval_v2_ge m k q α_prev isSink hm pos (by omega) hhi]
    dsimp only
    split_ifs <;> first | omega | (apply eq_mex3_of; decide)

private lemma blk_mex_head_B123_C (m k q α_prev : ℕ) (isSink : Bool)
    (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k < m) (hαp : α_prev < m)
    (hSink : isSink = true → α_prev = m - k)
    (hαle : (α_prev + k) % m ≤ m - k) (hprev_gt : m - k < α_prev)
    (pos : ℕ) (hlo : 2 * m - (α_prev + k) % m + 2 * q * m ≤ pos) (hhi : pos < (2 * q + 3) * m + k) :
    blkEval m k q α_prev isSink pos =
      mex {blkEval m k q α_prev isSink (pos - m),
           blkEval m k q α_prev isSink (pos - ((2 * q + 2) * m + k)),
           blkEval m k q α_prev isSink (pos - ((2 * q + 3) * m + k))} := by
  set α := (α_prev + k) % m
  have := q2 q m
  have := q3 q m
  have hs2z := c2 q m k
  have hs3z := c3 q m k
  have hs : isSink ≠ true := fun h => by have := hSink h; omega
  have hαeq : α = α_prev + k - m := by
    dsimp only [α]; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  set t := pos - (2 * m - α + 2 * q * m)
  rw [hs2z, hs3z,
      blkEval_B123_v0 m k q α_prev isSink hm hkm hαle pos hlo hhi,
      blkEval_B123_v1 m k q α_prev isSink hm hk1 hkm hαle pos hlo hhi,
      blkEval_sub_prev' m k q α_prev isSink pos ((2 * q + 3) * m + k) hm hk1 hhi le_rfl hs,
      show (2 * q + 3) * m + k - pos = m + (α + k) - t by omega,
      blkVal_prev_tail_C m k q α_prev (m + (α + k) - t) hm hk1 hkm hprev_gt hαp (by omega) (by omega)]
  dsimp only
  by_cases h1 : t < α + k
  · rw [if_pos h1, if_pos h1,
        blkEval_sub_prev' m k q α_prev isSink pos ((2 * q + 2) * m + k) hm hk1 (by omega) (by omega) hs,
        show (2 * q + 2) * m + k - pos = (α + k) - t by omega,
        blkVal_prev_tail_C m k q α_prev (α + k - t) hm hk1 hkm hprev_gt hαp (by omega) (by omega)]
    split_ifs <;> first | omega | (apply eq_mex3_of; decide)
  · rw [if_neg h1, if_neg h1,
        blkEval_v2_ge m k q α_prev isSink hm pos (by omega) hhi]
    dsimp only
    split_ifs <;> first | omega | (apply eq_mex3_of; decide)

private lemma blkEval_C123_v0 (m k q α_prev : ℕ) (isSink : Bool)
    (hm : 1 ≤ m) (hkm : k < m) (hαgt : m - k < (α_prev + k) % m)
    (pos : ℕ) (hlo : 2 * m - (α_prev + k) % m + 2 * q * m ≤ pos) (hhi : pos < (2 * q + 3) * m + k) :
    blkEval m k q α_prev isSink pos =
      let α := (α_prev + k) % m
      let t := pos - (2 * m - α + 2 * q * m)
      if t < m then 1 else if t < 2 * m then 2 else 1 := by
  set α := (α_prev + k) % m
  have := q3 q m
  have hαlt : α < m := Nat.mod_lt _ (by omega)
  set t := pos - (2 * m - α + 2 * q * m)
  dsimp only; rw [blkEval_nat]
  by_cases h1 : t < m
  · rw [if_pos h1, blkVal_C1 m k q α pos hαlt hkm hαgt hlo h1]
  · rw [if_neg h1]
    by_cases h2 : t < 2 * m
    · rw [if_pos h2, blkVal_C2 m k q α pos hαlt hkm hαgt hlo (by omega) h2]
    · rw [if_neg h2, blkVal_C3 m k q α pos hαlt hkm hαgt hlo (by omega) (by omega)]

private lemma blkEval_C123_v1 (m k q α_prev : ℕ) (isSink : Bool)
    (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k < m) (hαgt : m - k < (α_prev + k) % m)
    (pos : ℕ) (hlo : 2 * m - (α_prev + k) % m + 2 * q * m ≤ pos) (hhi : pos < (2 * q + 3) * m + k) :
    blkEval m k q α_prev isSink ((pos : ℤ) - (m : ℤ)) =
      let α := (α_prev + k) % m
      let t := pos - (2 * m - α + 2 * q * m)
      if t < m then (if q = 0 ∧ t < α then 0 else 2) else if t < 2 * m then 1 else 2 := by
  set α := (α_prev + k) % m
  have := q3 q m
  have hqm_zero := qz q m
  have hqm_pos := qp q m
  have h2q1m : (2 * q - 1) * m = 2 * q * m - m := by rw [Nat.sub_mul, Nat.one_mul]
  have hαlt : α < m := Nat.mod_lt _ (by omega)
  set t := pos - (2 * m - α + 2 * q * m)
  dsimp only; rw [blkEval_sub_nonneg _ _ _ _ _ _ _ (by omega)]
  by_cases h1 : t < m
  · rw [if_pos h1]
    by_cases hq0 : q = 0
    · have := hqm_zero hq0
      by_cases htα : t < α
      · rw [if_pos ⟨hq0, htα⟩, blkVal_A2 m k q α _ (by omega) (by omega)]
      · rw [if_neg (by omega), blkVal_A3 m k q α _ (by omega) (by omega)]
    · have := hqm_pos hq0
      rw [if_neg (by omega), blkVal_ins12 m k q α _ hαlt (by omega) (by omega),
          div_eq_of_bounds _ m (2 * q - 1) hm (by omega) (by rw [Nat.sub_add_cancel (by omega)]; omega),
          if_neg (by omega)]
  · rw [if_neg h1]
    by_cases h2 : t < 2 * m
    · rw [if_pos h2, blkVal_C1 m k q α _ hαlt hkm hαgt (by omega) (by omega)]
    · rw [if_neg h2, blkVal_C2 m k q α _ hαlt hkm hαgt (by omega) (by omega) (by omega)]

private lemma blk_mex_head_C123_B (m k q α_prev : ℕ) (isSink : Bool)
    (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k < m) (hαp : α_prev < m)
    (hSink : isSink = true → α_prev = m - k)
    (hαgt : m - k < (α_prev + k) % m) (hprev_lt : α_prev < m - k)
    (pos : ℕ) (hlo : 2 * m - (α_prev + k) % m + 2 * q * m ≤ pos) (hhi : pos < (2 * q + 3) * m + k) :
    blkEval m k q α_prev isSink pos =
      mex {blkEval m k q α_prev isSink (pos - m),
           blkEval m k q α_prev isSink (pos - ((2 * q + 2) * m + k)),
           blkEval m k q α_prev isSink (pos - ((2 * q + 3) * m + k))} := by
  set α := (α_prev + k) % m
  have := q2 q m
  have := q3 q m
  have hs2z := c2 q m k
  have hs3z := c3 q m k
  have hs : isSink ≠ true := fun h => by have := hSink h; omega
  have hαeq : α = α_prev + k := Nat.mod_eq_of_lt (by omega)
  set t := pos - (2 * m - α + 2 * q * m)
  set β := α + k - m
  rw [hs2z, hs3z,
      blkEval_C123_v0 m k q α_prev isSink hm hkm hαgt pos hlo hhi,
      blkEval_C123_v1 m k q α_prev isSink hm hk1 hkm hαgt pos hlo hhi,
      blkEval_sub_prev' m k q α_prev isSink pos ((2 * q + 3) * m + k) hm hk1 hhi le_rfl hs,
      show (2 * q + 3) * m + k - pos = 2 * m + β - t by omega,
      blkVal_prev_tail_B_short m k q α_prev (2 * m + β - t) hm hk1 hkm hprev_lt (by omega) (by omega)]
  dsimp only
  rw [show (α_prev + k) % m = α from rfl, show pos - (2 * m - α + 2 * q * m) = t from rfl]
  by_cases h1 : t < m + β
  · rw [blkEval_sub_prev' m k q α_prev isSink pos ((2 * q + 2) * m + k) hm hk1 (by omega) (by omega) hs,
        show (2 * q + 2) * m + k - pos = m + β - t by omega,
        blkVal_prev_tail_B_short m k q α_prev (m + β - t) hm hk1 hkm hprev_lt (by omega) (by omega)]
    by_cases htm : t < m
    · rw [if_pos htm, if_pos htm]
      by_cases hq0 : q = 0
      · simp only [hq0, true_and, ↓reduceIte]; split_ifs <;> first | omega | (apply eq_mex3_of; decide)
      · simp only [hq0, false_and, ↓reduceIte]; split_ifs <;> first | omega | (apply eq_mex3_of; decide)
    · rw [if_neg htm, if_neg htm, if_pos (show t < 2 * m by omega), if_pos (show t < 2 * m by omega)]
      by_cases hq0 : q = 0
      · simp only [hq0, ↓reduceIte]; split_ifs <;> first | omega | (apply eq_mex3_of; decide)
      · simp only [hq0, ↓reduceIte]; split_ifs <;> first | omega | (apply eq_mex3_of; decide)
  · rw [blkEval_v2_ge m k q α_prev isSink hm pos (by omega) hhi]
    dsimp only
    rw [show (α_prev + k) % m = α from rfl, show pos - (2 * m - α + 2 * q * m) = t from rfl,
        if_neg (show ¬ t < m by omega), if_neg (show ¬ t < m by omega)]
    by_cases h2m : t < 2 * m
    · rw [if_pos h2m, if_pos h2m]; split_ifs <;> first | omega | (apply eq_mex3_of; decide)
    · rw [if_neg h2m, if_neg h2m]; split_ifs <;> first | omega | (apply eq_mex3_of; decide)

private lemma blk_mex_head_C123_C_lo1 (m k q α_prev : ℕ) (isSink : Bool)
    (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k < m) (hαp : α_prev < m)
    (hSink : isSink = true → α_prev = m - k)
    (hαgt : m - k < (α_prev + k) % m) (hprev_gt : m - k < α_prev)
    (pos : ℕ) (hlo : 2 * m - (α_prev + k) % m + 2 * q * m ≤ pos) (hhi : pos < (2 * q + 3) * m + k)
    (h1 : pos - (2 * m - (α_prev + k) % m + 2 * q * m) < m + ((α_prev + k) % m + k - m))
    (htm : pos - (2 * m - (α_prev + k) % m + 2 * q * m) < m) :
    blkEval m k q α_prev isSink pos =
      mex {blkEval m k q α_prev isSink (pos - m),
           blkEval m k q α_prev isSink (pos - ((2 * q + 2) * m + k)),
           blkEval m k q α_prev isSink (pos - ((2 * q + 3) * m + k))} := by
  set α := (α_prev + k) % m
  have := q2 q m
  have := q3 q m
  have hs2z := c2 q m k
  have hs3z := c3 q m k
  have hs : isSink ≠ true := fun h => by have := hSink h; omega
  have hαeq : α = α_prev + k - m := by
    dsimp only [α]; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  set t := pos - (2 * m - α + 2 * q * m)
  set β := α + k - m
  rw [hs2z, hs3z,
      blkEval_C123_v0 m k q α_prev isSink hm hkm hαgt pos hlo hhi,
      blkEval_C123_v1 m k q α_prev isSink hm hk1 hkm hαgt pos hlo hhi,
      blkEval_sub_prev' m k q α_prev isSink pos ((2 * q + 3) * m + k) hm hk1 hhi le_rfl hs,
      show (2 * q + 3) * m + k - pos = 2 * m + β - t by omega,
      blkVal_prev_tail_C m k q α_prev (2 * m + β - t) hm hk1 hkm hprev_gt hαp (by omega) (by omega),
      blkEval_sub_prev' m k q α_prev isSink pos ((2 * q + 2) * m + k) hm hk1 (by omega) (by omega) hs,
      show (2 * q + 2) * m + k - pos = m + β - t by omega,
      blkVal_prev_tail_C m k q α_prev (m + β - t) hm hk1 hkm hprev_gt hαp (by omega) (by omega)]
  dsimp only
  rw [show (α_prev + k) % m = α from rfl, show pos - (2 * m - α + 2 * q * m) = t from rfl,
      if_pos htm, if_pos htm]
  by_cases hq0 : q = 0
  · simp only [hq0, true_and]; split_ifs <;> first | omega | (apply eq_mex3_of; decide)
  · simp only [hq0, false_and, ↓reduceIte]; split_ifs <;> first | omega | (apply eq_mex3_of; decide)

private lemma blk_mex_head_C123_C_lo2 (m k q α_prev : ℕ) (isSink : Bool)
    (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k < m) (hαp : α_prev < m)
    (hSink : isSink = true → α_prev = m - k)
    (hαgt : m - k < (α_prev + k) % m) (hprev_gt : m - k < α_prev)
    (pos : ℕ) (hlo : 2 * m - (α_prev + k) % m + 2 * q * m ≤ pos) (hhi : pos < (2 * q + 3) * m + k)
    (h1 : pos - (2 * m - (α_prev + k) % m + 2 * q * m) < m + ((α_prev + k) % m + k - m))
    (htm : ¬ pos - (2 * m - (α_prev + k) % m + 2 * q * m) < m) :
    blkEval m k q α_prev isSink pos =
      mex {blkEval m k q α_prev isSink (pos - m),
           blkEval m k q α_prev isSink (pos - ((2 * q + 2) * m + k)),
           blkEval m k q α_prev isSink (pos - ((2 * q + 3) * m + k))} := by
  set α := (α_prev + k) % m
  have := q2 q m
  have := q3 q m
  have hs2z := c2 q m k
  have hs3z := c3 q m k
  have hs : isSink ≠ true := fun h => by have := hSink h; omega
  have hαeq : α = α_prev + k - m := by
    dsimp only [α]; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  set t := pos - (2 * m - α + 2 * q * m)
  set β := α + k - m
  rw [hs2z, hs3z,
      blkEval_C123_v0 m k q α_prev isSink hm hkm hαgt pos hlo hhi,
      blkEval_C123_v1 m k q α_prev isSink hm hk1 hkm hαgt pos hlo hhi,
      blkEval_sub_prev' m k q α_prev isSink pos ((2 * q + 3) * m + k) hm hk1 hhi le_rfl hs,
      show (2 * q + 3) * m + k - pos = 2 * m + β - t by omega,
      blkVal_prev_tail_C m k q α_prev (2 * m + β - t) hm hk1 hkm hprev_gt hαp (by omega) (by omega),
      blkEval_sub_prev' m k q α_prev isSink pos ((2 * q + 2) * m + k) hm hk1 (by omega) (by omega) hs,
      show (2 * q + 2) * m + k - pos = m + β - t by omega,
      blkVal_prev_tail_C m k q α_prev (m + β - t) hm hk1 hkm hprev_gt hαp (by omega) (by omega)]
  dsimp only
  rw [show (α_prev + k) % m = α from rfl, show pos - (2 * m - α + 2 * q * m) = t from rfl,
      if_neg htm, if_neg htm, if_pos (show t < 2 * m by omega), if_pos (show t < 2 * m by omega)]
  by_cases hq0 : q = 0
  · simp only [hq0, true_and]; split_ifs <;> first | omega | (apply eq_mex3_of; decide)
  · simp only [hq0, false_and, ↓reduceIte]; split_ifs <;> first | omega | (apply eq_mex3_of; decide)

private lemma blk_mex_head_C123_C_hi (m k q α_prev : ℕ) (isSink : Bool)
    (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k < m) (hαp : α_prev < m)
    (hSink : isSink = true → α_prev = m - k)
    (hαgt : m - k < (α_prev + k) % m) (hprev_gt : m - k < α_prev)
    (pos : ℕ) (hlo : 2 * m - (α_prev + k) % m + 2 * q * m ≤ pos) (hhi : pos < (2 * q + 3) * m + k)
    (h1 : ¬ pos - (2 * m - (α_prev + k) % m + 2 * q * m) < m + ((α_prev + k) % m + k - m)) :
    blkEval m k q α_prev isSink pos =
      mex {blkEval m k q α_prev isSink (pos - m),
           blkEval m k q α_prev isSink (pos - ((2 * q + 2) * m + k)),
           blkEval m k q α_prev isSink (pos - ((2 * q + 3) * m + k))} := by
  set α := (α_prev + k) % m
  have := q2 q m
  have := q3 q m
  have hs2z := c2 q m k
  have hs3z := c3 q m k
  have hs : isSink ≠ true := fun h => by have := hSink h; omega
  have hαeq : α = α_prev + k - m := by
    dsimp only [α]; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  set t := pos - (2 * m - α + 2 * q * m)
  set β := α + k - m
  rw [hs2z, hs3z,
      blkEval_C123_v0 m k q α_prev isSink hm hkm hαgt pos hlo hhi,
      blkEval_C123_v1 m k q α_prev isSink hm hk1 hkm hαgt pos hlo hhi,
      blkEval_sub_prev' m k q α_prev isSink pos ((2 * q + 3) * m + k) hm hk1 hhi le_rfl hs,
      show (2 * q + 3) * m + k - pos = 2 * m + β - t by omega,
      blkVal_prev_tail_C m k q α_prev (2 * m + β - t) hm hk1 hkm hprev_gt hαp (by omega) (by omega),
      blkEval_v2_ge m k q α_prev isSink hm pos (by omega) hhi]
  dsimp only
  rw [show (α_prev + k) % m = α from rfl, show pos - (2 * m - α + 2 * q * m) = t from rfl,
      if_neg (show ¬ t < m by omega), if_neg (show ¬ t < m by omega)]
  by_cases h2m : t < 2 * m
  · rw [if_pos h2m, if_pos h2m]; split_ifs <;> first | omega | (apply eq_mex3_of; decide)
  · rw [if_neg h2m, if_neg h2m]; split_ifs <;> first | omega | (apply eq_mex3_of; decide)

/-- Complete local mex theorem for any pair of consecutive blocks (or sink → block 0)! -/
private lemma blk_mex_ok (m k q α_prev : ℕ) (isSink : Bool)
    (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k < m) (hαp : α_prev < m)
    (hSink : isSink = true → α_prev = m - k) :
    let α := (α_prev + k) % m
    let Lprev := blkLen m k q α_prev
    let eval (t : ℤ) : ℕ :=
      if t < 0 then if isSink then 0 else blkVal m k q α_prev (t + Lprev).toNat
      else blkVal m k q α t.toNat
    ∀ pos : ℕ, pos < blkLen m k q α →
      eval pos = mex {eval (pos - m), eval (pos - ((2 * q + 2) * m + k)), eval (pos - ((2 * q + 3) * m + k))} := by
  intro α Lprev eval pos hpos
  have hαlt : α < m := Nat.mod_lt _ (by omega)
  by_cases h1 : pos < 2 * m - α
  · by_cases hs : isSink = true
    · exact blk_mex_head_A_B_sink m k q α_prev isSink hm hk1 hkm hSink hs pos h1
    by_cases hlt : α_prev < m - k
    · exact blk_mex_head_A_B_lt m k q α_prev isSink hm hk1 hkm hαp hlt hs pos h1
    by_cases heq : α_prev = m - k
    · by_cases hp1 : pos < m
      · exact blk_mex_head_A_B_eq_lo m k q α_prev isSink hm hk1 hkm heq hs pos hp1
      by_cases hpk : pos < m + k
      · exact blk_mex_head_A_B_eq_hi_1 m k q α_prev isSink hm hk1 hkm heq hs pos hp1 hpk
      exact blk_mex_head_A_B_eq_hi_2 m k q α_prev isSink hm hk1 hkm heq hs pos hp1 hpk h1
    by_cases hp1 : pos < m - α
    · exact blk_mex_head_A_C_lo m k q α_prev isSink hm hk1 hkm hαp (by omega) hs pos hp1
    exact blk_mex_head_A_C_hi m k q α_prev isSink hm hk1 hkm hαp (by omega) hs pos hp1 h1
  by_cases h2 : pos < 2 * m - α + 2 * q * m
  · by_cases hs : isSink = true
    · exact blk_mex_head_ins12_B_sink m k q α_prev isSink hm hk1 hkm hSink hs pos (by omega) h2
    by_cases hlt : α_prev < m - k
    · exact blk_mex_head_ins12_B_lt m k q α_prev isSink hm hk1 hkm hlt hs pos (by omega) h2
    by_cases heq : α_prev = m - k
    · exact blk_mex_head_ins12_B_eq m k q α_prev isSink hm hk1 hkm heq hs pos (by omega) h2
    exact blk_mex_head_ins12_C m k q α_prev isSink hm hk1 hkm hαp hSink (by omega) pos (by omega) h2
  by_cases h3 : pos < (2 * q + 3) * m + k
  · by_cases hαle : α ≤ m - k
    · by_cases hs : isSink = true
      · exact blk_mex_head_B123_sink m k q α_prev isSink hm hk1 hkm hSink hs hαle pos (by omega) h3
      by_cases hlt : α_prev < m - k
      · exact blk_mex_head_B123_B_lt m k q α_prev isSink hm hk1 hkm hlt hs hαle pos (by omega) h3
      by_cases heq : α_prev = m - k
      · exact blk_mex_head_B123_B_eq m k q α_prev isSink hm hk1 hkm heq hs hαle pos (by omega) h3
      exact blk_mex_head_B123_C m k q α_prev isSink hm hk1 hkm hαp hSink hαle (by omega) pos (by omega) h3
    by_cases hlt : α_prev < m - k
    · exact blk_mex_head_C123_B m k q α_prev isSink hm hk1 hkm hαp hSink (by omega) hlt pos (by omega) h3
    have hgt : m - k < α_prev := by
      by_contra hle
      apply hαle
      show (α_prev + k) % m ≤ m - k
      rw [show α_prev = m - k by omega, Nat.sub_add_cancel hkm.le, Nat.mod_self]; omega
    by_cases hc : pos - (2 * m - α + 2 * q * m) < m + (α + k - m)
    · by_cases htm : pos - (2 * m - α + 2 * q * m) < m
      · exact blk_mex_head_C123_C_lo1 m k q α_prev isSink hm hk1 hkm hαp hSink (by omega) hgt pos (by omega) h3 hc htm
      exact blk_mex_head_C123_C_lo2 m k q α_prev isSink hm hk1 hkm hαp hSink (by omega) hgt pos (by omega) h3 hc htm
    exact blk_mex_head_C123_C_hi m k q α_prev isSink hm hk1 hkm hαp hSink (by omega) hgt pos (by omega) h3 hc
  -- `pos ≥ s3`: all 3 moves stay in the SAME block!
  have hev : ∀ d_s : ℕ, d_s ≤ pos → eval ((pos : ℤ) - d_s) = blkVal m k q α (pos - d_s) := by
    intro d_s hd; dsimp only [eval]; rw [if_neg (by omega)]; congr 1; omega
  have hev0 : eval pos = blkVal m k q α pos := by dsimp only [eval]; rw [if_neg (by omega)]; simp
  have hqm_23 : (2 * q + 2) * m + k ≤ (2 * q + 3) * m + k := by nlinarith
  rw [hev0, c2, c3, hev m (by omega), hev ((2 * q + 2) * m + k) (by omega), hev ((2 * q + 3) * m + k) (by omega)]
  by_cases hαle : α ≤ m - k
  · by_cases hsplit : pos - (2 * m - α + 2 * q * m) < 2 * m + k + 2 * q * m
    · exact blk_mex_B_tail_lo m k q α pos hm hk1 hkm hαle (by omega) hpos hsplit
    exact blk_mex_B_tail_hi m k q α pos hm hk1 hkm hαle (by omega) hpos hsplit
  by_cases hsplit : pos - (2 * m - α + 2 * q * m) < 4 * m + k
  · exact blk_mex_C_tail_lo m k q α pos hm hk1 hkm (by omega) hαlt (by omega) hpos hsplit
  exact blk_mex_C_tail_hi m k q α pos hm hk1 hkm (by omega) hαlt (by omega) hpos hsplit

/-! ### Part 4: Block Offset Sequence, Period Length Formula, and Minimality for Case (ii) -/

private def blkOff (m k q : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => blkOff m k q i + blkLen m k q ((k * i) % m)

private lemma blkOff_strictMono (m k q : ℕ) (hm : 1 ≤ m) (hk1 : 1 ≤ k) :
    StrictMono (blkOff m k q) := by
  apply strictMono_nat_of_lt_succ
  intro i
  simp only [blkOff]
  have := blkLen_gt_s3 m k q ((k * i) % m) hm hk1
  omega

private lemma blkOff_ge (m k q : ℕ) (hm : 1 ≤ m) (hk1 : 1 ≤ k) :
    ∀ i : ℕ, i ≤ blkOff m k q i := by
  intro i
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    simp only [blkOff]
    have := blkLen_gt_s3 m k q ((k * i) % m) hm hk1
    omega

private lemma exists_blk_idx (m k q : ℕ) (hm : 1 ≤ m) (hk1 : 1 ≤ k) (n : ℕ) :
    ∃ i : ℕ, blkOff m k q i ≤ n ∧ n < blkOff m k q (i + 1) := by
  have hEx : ∃ j : ℕ, n < blkOff m k q j := ⟨n + 1, lt_of_lt_of_le (Nat.lt_succ_self n) (blkOff_ge m k q hm hk1 (n + 1))⟩
  let j := Nat.find hEx
  have hj_gt : n < blkOff m k q j := Nat.find_spec hEx
  have hj_pos : 0 < j := by
    by_contra h0; have : j = 0 := by omega
    rw [this] at hj_gt; simp [blkOff] at hj_gt
  refine ⟨j - 1, ?_, ?_⟩
  · have hle := Nat.find_min hEx (show j - 1 < j by omega)
    omega
  · rwa [Nat.sub_add_cancel hj_pos]

private lemma blk_idx_unique (m k q : ℕ) (hm : 1 ≤ m) (hk1 : 1 ≤ k) {n i₁ i₂ : ℕ}
    (h1 : blkOff m k q i₁ ≤ n ∧ n < blkOff m k q (i₁ + 1))
    (h2 : blkOff m k q i₂ ≤ n ∧ n < blkOff m k q (i₂ + 1)) :
    i₁ = i₂ := by
  have hsm := blkOff_strictMono m k q hm hk1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hsm.monotone (show i₁ + 1 ≤ i₂ by omega); omega
  · have := hsm.monotone (show i₂ + 1 ≤ i₁ by omega); omega

private noncomputable def f2 (m k q x : ℕ) : ℕ :=
  if x = 0 then 0
  else
    if hm : 1 ≤ m ∧ 1 ≤ k then
      let i := Classical.choose (exists_blk_idx m k q hm.1 hm.2 (x - 1))
      blkVal m k q ((k * i) % m) ((x - 1) - blkOff m k q i)
    else 0

private lemma f2_eq_at (m k q : ℕ) (hm : 1 ≤ m) (hk1 : 1 ≤ k) {x i : ℕ} (_hx : 1 ≤ x)
    (hi : blkOff m k q i ≤ x - 1 ∧ x - 1 < blkOff m k q (i + 1)) :
    f2 m k q x = blkVal m k q ((k * i) % m) ((x - 1) - blkOff m k q i) := by
  unfold f2
  rw [if_neg (by omega), dif_pos ⟨hm, hk1⟩]
  have hch := Classical.choose_spec (exists_blk_idx m k q hm hk1 (x - 1))
  have heq := blk_idx_unique m k q hm hk1 hch hi
  rw [heq]

private lemma f2_rec (m k q : ℕ) (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k < m) :
    ∀ x : ℕ, 1 ≤ x →
      f2 m k q x = mex {f2 m k q (x - m),
                        f2 m k q (x - ((2 * q + 2) * m + k)),
                        f2 m k q (x - ((2 * q + 3) * m + k))} := by
  intro x hx
  obtain ⟨i, hi_lo, hi_hi⟩ := exists_blk_idx m k q hm hk1 (x - 1)
  set pos := (x - 1) - blkOff m k q i
  have hpos_lt : pos < blkLen m k q ((k * i) % m) := by simp only [blkOff] at hi_hi; omega
  have hfx : f2 m k q x = blkVal m k q ((k * i) % m) pos := f2_eq_at m k q hm hk1 hx ⟨hi_lo, hi_hi⟩
  rcases i with _ | j
  · -- Block `0`: `isSink = true`, `α_prev = m - k`, `α = 0`!
    have hmain := blk_mex_ok m k q (m - k) true hm hk1 hkm (by omega) (fun _ => rfl) pos
    have hα0 : (m - k + k) % m = (k * 0) % m := by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]; simp
    rw [hα0] at hmain
    have hmain' := hmain hpos_lt
    dsimp only at hmain'
    rw [if_neg (by omega)] at hmain'
    simp only [Int.toNat_natCast] at hmain'
    have hoff0 : blkOff m k q 0 = 0 := rfl
    have hopt : ∀ s : ℕ, 1 ≤ s →
        f2 m k q (x - s) = if (pos : ℤ) - (s : ℤ) < 0 then 0 else blkVal m k q ((k * 0) % m) ((pos : ℤ) - (s : ℤ)).toNat := by
      intro s hs
      by_cases hxs : x ≤ s
      · rw [if_pos (by omega), show x - s = 0 by omega]; rfl
      · rw [if_neg (by omega), show ((pos : ℤ) - (s : ℤ)).toNat = (x - s - 1) - blkOff m k q 0 by omega]
        exact f2_eq_at m k q hm hk1 (by omega) ⟨by omega, by omega⟩
    have hs2z := c2 q m k
    have hs3z := c3 q m k
    rw [hs2z, hs3z] at hmain'
    rw [hfx, hopt m hm, hopt ((2 * q + 2) * m + k) (by omega), hopt ((2 * q + 3) * m + k) (by omega)]
    exact hmain'
  · -- Block `j + 1`: `isSink = false`, `α_prev = (k * j) % m`, `α = (k * (j + 1)) % m`!
    set α_prev := (k * j) % m
    have hα_next : (α_prev + k) % m = (k * (j + 1)) % m := by
      dsimp only [α_prev]; rw [Nat.mod_add_mod, Nat.mul_add, Nat.mul_one]
    have hmain := blk_mex_ok m k q α_prev false hm hk1 hkm (Nat.mod_lt _ (by omega)) (by simp) pos
    rw [hα_next] at hmain
    have hmain' := hmain hpos_lt
    dsimp only at hmain'
    rw [if_neg (by omega)] at hmain'
    simp only [Int.toNat_natCast] at hmain'
    have hLprev : blkLen m k q α_prev = blkOff m k q (j + 1) - blkOff m k q j := by
      dsimp only [α_prev]; simp only [blkOff]; omega
    have hgt := blkLen_gt_s3 m k q α_prev hm hk1
    have hopt : ∀ s : ℕ, 1 ≤ s → s ≤ (2 * q + 3) * m + k →
        f2 m k q (x - s) =
          if (pos : ℤ) - (s : ℤ) < 0 then blkVal m k q α_prev ((pos : ℤ) - (s : ℤ) + blkLen m k q α_prev).toNat
          else blkVal m k q ((k * (j + 1)) % m) ((pos : ℤ) - (s : ℤ)).toNat := by
      intro s hs1 hs2
      by_cases hlt : pos < s
      · rw [if_pos (by omega)]
        have hxs_pos : 1 ≤ x - s := by omega
        have hinj : blkOff m k q j ≤ x - s - 1 ∧ x - s - 1 < blkOff m k q (j + 1) := ⟨by omega, by omega⟩
        rw [f2_eq_at m k q hm hk1 hxs_pos hinj]
        congr 1; omega
      · rw [if_neg (by omega)]
        have hxs_pos : 1 ≤ x - s := by omega
        have hinj1 : blkOff m k q (j + 1) ≤ x - s - 1 ∧ x - s - 1 < blkOff m k q (j + 1 + 1) := ⟨by omega, by omega⟩
        rw [f2_eq_at m k q hm hk1 hxs_pos hinj1]
        congr 1; omega
    have hs2z := c2 q m k
    have hs3z := c3 q m k
    have hqm_23 : (2 * q + 2) * m + k ≤ (2 * q + 3) * m + k := by nlinarith
    have hqm_13 : m ≤ (2 * q + 3) * m + k := by nlinarith
    rw [hs2z, hs3z] at hmain'
    rw [hfx, hopt m hm hqm_13, hopt ((2 * q + 2) * m + k) (by omega) hqm_23,
        hopt ((2 * q + 3) * m + k) (by omega) le_rfl]
    simpa only [Bool.false_eq_true, ↓reduceIte] using hmain'

private lemma blkOff_add_M (m k q : ℕ) (hm : 1 ≤ m) :
    let g := Nat.gcd m k
    let M := m / g
    ∀ i : ℕ, blkOff m k q (i + M) = blkOff m k q i + blkOff m k q M := by
  intro g M i
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left k (by omega)
  have hdiv_m : g ∣ m := Nat.gcd_dvd_left m k
  have hdiv_k : g ∣ k := Nat.gcd_dvd_right m k
  have hkM : m ∣ k * M := by
    obtain ⟨M', hM'⟩ := hdiv_m
    obtain ⟨K', hK'⟩ := hdiv_k
    have hMeq : M = M' := by dsimp only [M]; rw [hM', Nat.mul_div_cancel_left _ hg_pos]
    rw [hMeq, hK', hM']; exact ⟨K', by ring⟩
  induction i with
  | zero => simp [blkOff]
  | succ i ih =>
    simp only [Nat.succ_add, blkOff]
    rw [ih, show (k * (i + M)) % m = (k * i) % m by
      rw [Nat.mul_add]; obtain ⟨c, hc⟩ := hkM; rw [hc, Nat.add_mul_mod_self_left]]
    ring

private lemma blkOff_M_formula (m k q : ℕ) (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k < m) :
    let g := Nat.gcd m k
    let M := m / g
    blkOff m k q M = m * ((4 + 4 * q) * m + 3 * k) / g := by
  intro g M
  set K := k / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left k (by omega)
  have hm_eq : g * M = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m k)
  have hk_eq : g * K = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right m k)
  have hcop : Nat.Coprime M K := by
    have := Nat.coprime_div_gcd_div_gcd hg_pos
    exact this
  have hM_pos : 0 < M := by nlinarith
  have hKM : K < M := by nlinarith
  -- Express `blkOff m k q M` as `∑ i ∈ range M, blkLen m k q ((k * i) % m)`
  have hsum : ∀ n : ℕ, blkOff m k q n = ∑ i ∈ Finset.range n, blkLen m k q ((k * i) % m) := by
    intro n; induction n with
    | zero => simp [blkOff]
    | succ n ih => simp [blkOff, Finset.sum_range_succ, ih]
  rw [hsum M]
  -- Map `i ↦ (K * i) % M` is a bijection on `Finset.range M`!
  have hmod_eq : ∀ i : ℕ, (k * i) % m = g * ((K * i) % M) := by
    intro i
    rw [← hk_eq, ← hm_eq, Nat.mul_assoc, Nat.mul_mod_mul_left]
  have hbij : (∑ i ∈ Finset.range M, blkLen m k q ((k * i) % m)) =
      ∑ j ∈ Finset.range M, blkLen m k q (g * j) := by
    have hinj : Set.InjOn (fun i => K * i % M) (Finset.range M) := fun a ha b hb h =>
      (Nat.ModEq.cancel_left_of_coprime hcop h).eq_of_lt_of_lt (by simpa using ha) (by simpa using hb)
    have himg : (Finset.range M).image (fun i => K * i % M) = Finset.range M :=
      Finset.eq_of_subset_of_card_le (fun x hx => by
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx; exact Finset.mem_range.2 (Nat.mod_lt _ hM_pos))
        (by rw [Finset.card_image_of_injOn hinj])
    simp only [hmod_eq]
    rw [← Finset.sum_image (f := fun j => blkLen m k q (g * j)) hinj, himg]
  rw [hbij]
  -- Split `∑ j ∈ range M, blkLen m k q (g * j)` at `M - K`!
  have hgm : g * (M - K) = m - k := by rw [Nat.mul_sub, hm_eq, hk_eq]
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.sub_le M K)]
  have hS1 : (∑ j ∈ Finset.range (M - K), blkLen m k q (g * j)) = (M - K) * ((4 + 4 * q) * m + 2 * k) := by
    rw [Finset.sum_congr rfl fun j hj => by
      have hj' := Finset.mem_range.mp hj
      unfold blkLen; rw [if_pos (by rw [← hgm]; exact Nat.mul_lt_mul_of_pos_left hj' hg_pos : g * j < m - k)]]
    simp
  have hS2 : (∑ j ∈ Finset.Ico (M - K) M, blkLen m k q (g * j)) = K * ((5 + 4 * q) * m + 2 * k) := by
    rw [Finset.sum_congr rfl fun j hj => by
      have hj' := (Finset.mem_Ico.mp hj).1
      unfold blkLen; rw [if_neg (by rw [← hgm]; exact not_lt.mpr (Nat.mul_le_mul_left g hj') : ¬ (g * j < m - k))]]
    simp [Nat.sub_sub_self (le_of_lt hKM)]
  rw [hS1, hS2]
  have hlhs : (M - K) * ((4 + 4 * q) * m + 2 * k) + K * ((5 + 4 * q) * m + 2 * k) =
      M * ((4 + 4 * q) * m + 2 * k) + K * m := by
    rw [Nat.sub_mul]
    have : K * ((4 + 4 * q) * m + 2 * k) ≤ M * ((4 + 4 * q) * m + 2 * k) :=
      Nat.mul_le_mul_right _ (le_of_lt hKM)
    have : K * ((5 + 4 * q) * m + 2 * k) = K * ((4 + 4 * q) * m + 2 * k) + K * m := by ring
    omega
  rw [hlhs]
  symm
  apply Nat.div_eq_of_eq_mul_left hg_pos
  calc m * ((4 + 4 * q) * m + 3 * k)
      = (g * M) * ((4 + 4 * q) * m + 2 * k) + (g * K) * m := by rw [hm_eq, hk_eq]; ring
    _ = (M * ((4 + 4 * q) * m + 2 * k) + K * m) * g := by ring

private lemma blkVal_no_zero_one (m k q α pos : ℕ) (_hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k < m)
    (hαlt : α < m) (h0 : blkVal m k q α pos = 0) (h1 : blkVal m k q α (pos + 1) = 1) : False := by
  by_cases hA1 : pos < m - α
  · rw [blkVal_A1 m k q α pos hA1] at h0; omega
  · by_cases hA2 : pos < m
    · by_cases hA2' : pos + 1 < m
      · rw [blkVal_A2 m k q α (pos + 1) (by omega) hA2'] at h1; omega
      · rw [blkVal_A3 m k q α (pos + 1) (by omega) (by omega)] at h1; omega
    · by_cases hA3 : pos < 2 * m - α
      · rw [blkVal_A3 m k q α pos (by omega) hA3] at h0; omega
      · by_cases hI12 : pos < 2 * m - α + 2 * q * m
        · rw [blkVal_ins12 m k q α pos hαlt (by omega) hI12] at h0; by_cases hp : ((pos - (2 * m - α)) / m) % 2 = 0 <;> simp [hp] at h0
        · set base := 2 * m - α + 2 * q * m
          set t := pos - base
          by_cases hαle : α ≤ m - k
          · have ht_ge : m + (α + k) ≤ t := by
              by_contra hlt
              by_cases hb1 : t < α + k
              · rw [blkVal_B1 m k q α pos hαle (by omega) hb1] at h0; omega
              · by_cases hb2 : t < m
                · rw [blkVal_B2 m k q α pos hαle (by omega) (by omega) hb2] at h0; omega
                · rw [blkVal_B3 m k q α pos (le_of_lt hkm) hαle (by omega) (by omega) (by omega)] at h0; omega
            by_cases hb4 : t + 1 < 2 * m + k
            · rw [blkVal_B4 m k q α (pos + 1) hαle (by omega) (by omega) (by omega)] at h1; omega
            · by_cases hbi : t + 1 < 2 * m + k + 2 * q * m
              · rw [blkVal_Bins m k q α (pos + 1) hαle (by omega) (by omega) (by omega)] at h1; by_cases hp : ((pos + 1 - (2 * m - α + 2 * q * m) - (2 * m + k)) / m) % 2 = 0 <;> simp [hp] at h1
              · by_cases hb5 : t + 1 < 2 * m + k + 2 * q * m + (α + k)
                · rw [blkVal_B5 m k q α (pos + 1) hαle (by omega) (by omega) (by omega)] at h1; omega
                · rw [blkVal_BZ m k q α (pos + 1) hαle (by omega) (by omega)] at h1; omega
          · have hαgt : m - k < α := by omega
            have ht_ge : 2 * m + (α + k - m) ≤ t := by
              by_contra hlt
              by_cases hc1 : t < m
              · rw [blkVal_C1 m k q α pos hαlt hkm hαgt (by omega) hc1] at h0; omega
              · by_cases hc2 : t < 2 * m
                · rw [blkVal_C2 m k q α pos hαlt hkm hαgt (by omega) (by omega) hc2] at h0; omega
                · rw [blkVal_C3 m k q α pos hαlt hkm hαgt (by omega) (by omega) (by omega)] at h0; omega
            by_cases hc4 : t + 1 < 2 * m + k
            · rw [blkVal_C4 m k q α (pos + 1) hαlt hkm hαgt (by omega) (by omega) (by omega)] at h1; omega
            · by_cases hc5 : t + 1 < 3 * m
              · rw [blkVal_C5 m k q α (pos + 1) hαlt hkm hαgt (by omega) (by omega) (by omega)] at h1; omega
              · by_cases hc6 : t + 1 < 3 * m + (α + k - m)
                · rw [blkVal_C6 m k q α (pos + 1) hαlt hkm hαgt (by omega) (by omega) (by omega)] at h1; omega
                · by_cases hc7 : t + 1 < 3 * m + k
                  · rw [blkVal_C7 m k q α (pos + 1) hαlt hkm hαgt (by omega) (by omega) (by omega)] at h1; omega
                  · by_cases hc8 : t + 1 < 4 * m + k
                    · rw [blkVal_C8 m k q α (pos + 1) hαlt hkm hαgt (by omega) (by omega) (by omega)] at h1; omega
                    · by_cases hci : t + 1 < 4 * m + k + 2 * q * m
                      · rw [blkVal_Cins m k q α (pos + 1) hαlt hkm hαgt (by omega) (by omega) (by omega)] at h1; by_cases hp : ((pos + 1 - (2 * m - α + 2 * q * m) - (4 * m + k)) / m) % 2 = 0 <;> simp [hp] at h1
                      · rw [blkVal_C9 m k q α (pos + 1) hαlt hkm hαgt (by omega) (by omega)] at h1; omega

private lemma case2_main (m δ : ℕ) (hm : 1 ≤ m) (hδ : 1 ≤ δ) (hd : m < δ % (2 * m)) :
    let d := δ % (2 * m)
    let p := m * (m + 2 * δ + d) / Nat.gcd m d
    0 < p ∧
    (∀ x : ℕ, 1 ≤ x → sinkNim m δ (x + p) = sinkNim m δ x) ∧
    (∀ q' : ℕ, 0 < q' → (∀ x : ℕ, 1 ≤ x → sinkNim m δ (x + q') = sinkNim m δ x) → p ≤ q') := by
  set d := δ % (2 * m)
  set q := δ / (2 * m)
  set k := d - m
  have hd_lt : d < 2 * m := Nat.mod_lt δ (by omega)
  have hk1 : 1 ≤ k := by omega
  have hkm : k < m := by omega
  have hδ_eq : δ = 2 * q * m + m + k := by
    have h2qm : 2 * m * q = 2 * q * m := by ring
    have := Nat.div_add_mod δ (2 * m); dsimp only [d, q, k] at *; omega
  have hgcd_eq : Nat.gcd m d = Nat.gcd m k := by
    rw [show d = k + m by omega, Nat.gcd_add_self_right]
  set g := Nat.gcd m k
  set M := m / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left k (by omega)
  have hm_eq : g * M = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m k)
  have hM_pos : 0 < M := by nlinarith
  set p := m * (m + 2 * δ + d) / Nat.gcd m d
  have hp_eq : p = blkOff m k q M := by
    dsimp only [p]
    rw [hgcd_eq, blkOff_M_formula m k q hm hk1 hkm]
    congr 1; rw [hδ_eq, show d = m + k by omega]; ring
  have hp_pos : 0 < p := by
    rw [hp_eq]
    have := blkOff_strictMono m k q hm hk1 hM_pos
    simp [blkOff] at this; omega
  have hsink : ∀ x, sinkNim m δ x = f2 m k q x := by
    apply sinkNim_eq_of_rec m δ hm (f2 m k q) rfl
    intro x hx
    rw [show m + δ = (2 * q + 2) * m + k by rw [hδ_eq]; ring,
        show 2 * m + δ = (2 * q + 3) * m + k by rw [hδ_eq]; ring]
    exact f2_rec m k q hm hk1 hkm x hx
  have hper : ∀ x : ℕ, 1 ≤ x → f2 m k q (x + p) = f2 m k q x := by
    intro x hx
    obtain ⟨i, hi_lo, hi_hi⟩ := exists_blk_idx m k q hm hk1 (x - 1)
    have hadd_i := blkOff_add_M m k q hm i
    have hadd_i1 := blkOff_add_M m k q hm (i + 1)
    rw [show (i + 1) + M = (i + M) + 1 by omega] at hadd_i1
    rw [f2_eq_at m k q hm hk1 hx ⟨hi_lo, hi_hi⟩]
    have hi' : blkOff m k q (i + M) ≤ x + p - 1 ∧ x + p - 1 < blkOff m k q (i + M + 1) := by
      rw [hadd_i, hadd_i1, ← hp_eq]; exact ⟨by omega, by omega⟩
    rw [f2_eq_at m k q hm hk1 (by omega) hi']
    have hαeq : (k * (i + M)) % m = (k * i) % m := by
      rw [Nat.mul_add]
      obtain ⟨K', hK'⟩ := Nat.gcd_dvd_right m k
      have : k * M = m * K' := by calc k * M = (g * K') * M := by rw [hK']
        _ = (g * M) * K' := by ring
        _ = m * K' := by rw [hm_eq]
      rw [this, Nat.add_mul_mod_self_left]
    rw [hαeq, hadd_i, ← hp_eq]
    congr 1; omega
  refine ⟨hp_pos, fun x hx => by rw [hsink, hsink]; exact hper x hx, ?_⟩
  intro q' hq' hq'per
  apply least_period_of_unique_zero_one (f2 m k q) p hp_pos hper
  · -- At `p`: `f2 p = 0` (end of `Z = 0^m` of block `M - 1`) and `f2 (p + 1) = 1` (start of `A1 = 1^m` of block `M`)!
    have hαM1 : (k * (M - 1)) % m = m - k := by
      obtain ⟨K', hK'⟩ := Nat.gcd_dvd_right m k
      have hKM : k * M = m * K' := by calc k * M = (g * K') * M := by rw [hK']
        _ = (g * M) * K' := by ring
        _ = m * K' := by rw [hm_eq]
      have hK'pos : 1 ≤ K' := by nlinarith
      have heq : k * (M - 1) = m * (K' - 1) + (m - k) := by
        have hle : m ≤ m * K' := Nat.le_mul_of_pos_right m hK'pos
        rw [Nat.mul_sub, Nat.mul_one, Nat.mul_sub, Nat.mul_one, hKM]; omega
      rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    constructor
    · have hi : blkOff m k q (M - 1) ≤ p - 1 ∧ p - 1 < blkOff m k q ((M - 1) + 1) := by
        rw [Nat.sub_add_cancel hM_pos, ← hp_eq]
        have := blkOff_strictMono m k q hm hk1 (show M - 1 < M by omega)
        exact ⟨by omega, by omega⟩
      rw [f2_eq_at m k q hm hk1 (by omega) hi, hαM1]
      have hlen : blkOff m k q M = blkOff m k q (M - 1) + blkLen m k q (m - k) := by
        have := (show blkOff m k q ((M - 1) + 1) = blkOff m k q (M - 1) + blkLen m k q ((k * (M - 1)) % m) from rfl)
        rw [Nat.sub_add_cancel hM_pos, hαM1] at this; exact this
      have := q5 q m
      have hLp : blkLen m k q (m - k) = (5 + 4 * q) * m + 2 * k := by unfold blkLen; rw [if_neg (by omega)]
      exact blkVal_BZ m k q (m - k) _ le_rfl (by omega) (by omega)
    · rw [show p + 1 = 1 + p by omega, hper 1 le_rfl]
      have h0 : blkOff m k q 0 ≤ 1 - 1 ∧ 1 - 1 < blkOff m k q 1 := by
        simp only [blkOff, mul_zero, Nat.zero_mod, Nat.sub_self, zero_add]
        exact ⟨le_rfl, by have := blkLen_gt_s3 m k q 0 hm hk1; omega⟩
      rw [f2_eq_at m k q hm hk1 le_rfl h0]
      simp [blkVal, blkOff, show 0 < m by omega]
  · -- Uniqueness: for `1 ≤ r < p`, `f2 r = 0 → f2 (r + 1) ≠ 1`!
    intro r hr1 hrp ⟨h0, h1⟩
    obtain ⟨i, hi_lo, hi_hi⟩ := exists_blk_idx m k q hm hk1 (r - 1)
    have hiM : i < M := by
      by_contra hge
      have := (blkOff_strictMono m k q hm hk1).monotone (show M ≤ i by omega)
      omega
    set α := (k * i) % m
    have hαlt : α < m := Nat.mod_lt _ (by omega)
    set pos := (r - 1) - blkOff m k q i
    have hpos_lt : pos < blkLen m k q α := by dsimp only [pos, α]; simp only [blkOff] at hi_hi; omega
    rw [f2_eq_at m k q hm hk1 hr1 ⟨hi_lo, hi_hi⟩] at h0
    by_cases hlast : pos + 1 = blkLen m k q α
    · -- `r - 1` is the LAST position of block `i` (`pos = blkLen - 1`)!
      -- Only a wrap `B`-block (`α = m - k`) ends in `0`!
      have hαeq : α = m - k := by
        have hqm4 : (4 + 4 * q) * m = 4 * m + 2 * (2 * q * m) := by ring
        have := q5 q m
        by_contra hne
        unfold blkLen at hlast
        by_cases hlt : α < m - k
        · rw [if_pos hlt] at hlast
          rw [blkVal_B5 m k q α pos (by omega) (by omega) (by omega) (by omega)] at h0; omega
        · rw [if_neg hlt] at hlast
          rw [blkVal_C9 m k q α pos hαlt hkm (by omega) (by omega) (by omega)] at h0; omega
      -- Now `α = (k * i) % m = m - k` with `i < M` forces `i = M - 1`!
      have hi_eq : i = M - 1 := by
        have hdvd : m ∣ k * (i + 1) := by
          have hαeq' : k * i % m = m - k := hαeq
          have : (k * (i + 1)) % m = 0 := by
            rw [Nat.mul_add, Nat.mul_one, Nat.add_mod, hαeq', Nat.mod_eq_of_lt hkm,
                Nat.sub_add_cancel (le_of_lt hkm), Nat.mod_self]
          exact Nat.dvd_of_mod_eq_zero this
        have hM_dvd : M ∣ i + 1 := by
          set K := k / g
          have hk_eq : g * K = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right m k)
          have hcop : Nat.Coprime M K := Nat.coprime_div_gcd_div_gcd hg_pos
          have hdvd' : g * M ∣ g * (K * (i + 1)) := by rwa [hm_eq, ← Nat.mul_assoc, hk_eq]
          have hdvd'' : M ∣ K * (i + 1) := (Nat.mul_dvd_mul_iff_left hg_pos).mp hdvd'
          exact hcop.dvd_of_dvd_mul_left hdvd''
        have hle : M ≤ i + 1 := Nat.le_of_dvd (by omega) hM_dvd
        omega
      -- Then `r = blkOff (i + 1) = blkOff M = p`, contradicting `r < p`!
      have hr_eq : r = blkOff m k q (i + 1) := by dsimp only [pos, α] at hlast; simp only [blkOff]; omega
      rw [hi_eq, Nat.sub_add_cancel hM_pos, ← hp_eq] at hr_eq
      omega
    · -- `pos + 1 < blkLen m k q α`: BOTH `r` and `r + 1` lie in the SAME block `i`!
      have hi1 : blkOff m k q i ≤ (r + 1) - 1 ∧ (r + 1) - 1 < blkOff m k q (i + 1) := by
        dsimp only [pos, α] at hlast hpos_lt; simp only [blkOff] at hi_hi ⊢; exact ⟨by omega, by omega⟩
      rw [f2_eq_at m k q hm hk1 (by omega) hi1] at h1
      rw [show r + 1 - 1 - blkOff m k q i = pos + 1 by omega] at h1
      exact blkVal_no_zero_one m k q α pos hm hk1 hkm hαlt h0 h1
  · exact hq'
  · intro x hx; have := hq'per x hx; rwa [hsink, hsink] at this

/-! ### Part 5: Final Assembly -/

private theorem main_proof : type_of% @OMA.S_arxiv_2601_18715.main := by
  intro m δ hm hδ
  have hwall_corr := wallNim_zero_iff_sinkNim_zero m δ hm hδ
  by_cases hd : δ % (2 * m) ≤ m
  · obtain ⟨hp_pos, hper, hmin⟩ := case1_main m δ hm hδ hd
    have hp_eq : additiveSinkPeriod m δ = 3 * m + 2 * δ - δ % (2 * m) := by
      unfold additiveSinkPeriod; exact if_pos hd
    rw [hp_eq]
    refine ⟨hp_pos, hper, hmin, hwall_corr, fun x => ?_⟩
    rw [hwall_corr (x + (3 * m + 2 * δ - δ % (2 * m))), hwall_corr x,
        show x + (3 * m + 2 * δ - δ % (2 * m)) + (2 * m + δ) + 1 =
             (x + (2 * m + δ) + 1) + (3 * m + 2 * δ - δ % (2 * m)) by omega,
        hper (x + (2 * m + δ) + 1) (by omega)]
  · obtain ⟨hp_pos, hper, hmin⟩ := case2_main m δ hm hδ (by omega)
    have hp_eq : additiveSinkPeriod m δ = m * (m + 2 * δ + δ % (2 * m)) / Nat.gcd m (δ % (2 * m)) := by
      unfold additiveSinkPeriod; exact if_neg hd
    rw [hp_eq]
    refine ⟨hp_pos, hper, hmin, hwall_corr, fun x => ?_⟩
    set p := m * (m + 2 * δ + δ % (2 * m)) / Nat.gcd m (δ % (2 * m))
    rw [hwall_corr (x + p), hwall_corr x,
        show x + p + (2 * m + δ) + 1 = (x + (2 * m + δ) + 1) + p by omega,
        hper (x + (2 * m + δ) + 1) (by omega)]

end OMA.P_arxiv_2601_18715

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_18715.main :=
  OMA.P_arxiv_2601_18715.main_proof
