import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R1_H2_R1

/-!
Separate the obstruction from prime divisors above the square-root scale
from the carry tests below that scale. A residue count handles primes up
to an arbitrarily large fixed cutoff.
-/

-- Credit: OpenAI Codex, building on the reduction by @scott-cmd11.

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R1_H2_R1_H1_R2

open Finset
open scoped Classical

private lemma cancel_prime_power {p A b : ℕ} (hp : p.Prime)
    (hA : ¬ p ∣ A) (d : ℕ) (h : p ^ d ∣ A * b) : p ^ d ∣ b := by
  induction d generalizing b with
  | zero => simp
  | succ d ih =>
    have hp' : p ∣ p ^ (d + 1) := ⟨p ^ d, by rw [pow_succ, Nat.mul_comm]⟩
    obtain ⟨c, hc⟩ := (hp.dvd_mul.mp (dvd_trans hp' h)).resolve_left hA
    subst b
    obtain ⟨e, he⟩ := h
    have hce : A * c = p ^ d * e := by
      apply mul_left_cancel₀ hp.ne_zero
      calc
        p * (A * c) = A * (p * c) := by ring
        _ = p ^ (d + 1) * e := he
        _ = p * (p ^ d * e) := by rw [pow_succ]; ring
    obtain ⟨z, hz⟩ := ih (show p ^ d ∣ A * c from ⟨e, hce⟩)
    exact ⟨z, calc
      p * c = p * (p ^ d * z) := by rw [hz]
      _ = p ^ (d + 1) * z := by rw [pow_succ]; ring⟩

private lemma prime_avoids_factorial {p b : ℕ} (hp : p.Prime)
    (hb : b < p) : ¬ p ∣ b.factorial := by
  induction b with
  | zero => simp [hp.ne_one]
  | succ b ih =>
    intro h
    rw [Nat.factorial_succ] at h
    rcases hp.dvd_mul.mp h with h | h
    · exact Nat.not_dvd_of_pos_of_lt (by omega) hb h
    · exact ih (by omega) h

private lemma prime_avoids_power {p A : ℕ} (hp : p.Prime)
    (hA : ¬ p ∣ A) (d : ℕ) : ¬ p ∣ A ^ d := by
  induction d with
  | zero => simp [hp.ne_one]
  | succ d ih =>
    rw [pow_succ, hp.dvd_mul]
    exact not_or.mpr ⟨ih, hA⟩

private lemma low_residue_count (p d : ℕ) (hp : 0 < p) :
    ((range (p ^ d)).filter (fun x =>
      ∀ j ≤ d, 1 ≤ j → 2 * (x % p ^ j) < p ^ j)).card
      ≤ ((p + 1) / 2) ^ d := by
  classical
  induction d with
  | zero =>
    calc
      _ ≤ (range (p ^ 0)).card := card_le_card (filter_subset _ _)
      _ = _ := by simp
  | succ d ih =>
    let L := (range (p ^ d)).filter (fun x =>
      ∀ j ≤ d, 1 ≤ j → 2 * (x % p ^ j) < p ^ j)
    have hcard : ((range (p ^ (d + 1))).filter (fun x =>
        ∀ j ≤ d + 1, 1 ≤ j → 2 * (x % p ^ j) < p ^ j)).card
        ≤ ((range ((p + 1) / 2)).product L).card := by
      refine card_le_card_of_injOn (fun x : ℕ => (x / p ^ d, x % p ^ d)) ?_ ?_
      · intro x hx
        obtain ⟨hx, hlow⟩ := mem_filter.mp hx
        have hxlt := mem_range.mp hx
        have htop : 2 * x < p ^ (d + 1) := by
          simpa only [Nat.mod_eq_of_lt hxlt] using
            hlow (d + 1) (le_refl _) (by omega)
        have hdigit : x / p ^ d < (p + 1) / 2 := by
          by_contra! h
          have hq : p ≤ 2 * (x / p ^ d) := by omega
          have hh := Nat.mul_le_mul_left (p ^ d) hq
          rw [show p ^ d * (2 * (x / p ^ d)) =
            2 * (p ^ d * (x / p ^ d)) by ring] at hh
          have hle : p ^ (d + 1) ≤ 2 * x := by
            rw [pow_succ]
            exact hh.trans (Nat.mul_le_mul_left 2 (Nat.mul_div_le x (p ^ d)))
          exact (not_lt_of_ge hle) htop
        refine mem_product.mpr ⟨mem_range.mpr hdigit, mem_filter.mpr
          ⟨mem_range.mpr (Nat.mod_lt _ (pow_pos hp _)), ?_⟩⟩
        intro j hj hj₁
        rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p hj)]
        exact hlow j (by omega) hj₁
      · intro x _ y _ hxy
        have hq := congrArg Prod.fst hxy
        have hr := congrArg Prod.snd hxy
        change x / p ^ d = y / p ^ d at hq
        change x % p ^ d = y % p ^ d at hr
        calc
          x = x % p ^ d + p ^ d * (x / p ^ d) := (Nat.mod_add_div _ _).symm
          _ = y % p ^ d + p ^ d * (y / p ^ d) := by rw [hq, hr]
          _ = y := Nat.mod_add_div _ _
    calc
      _ ≤ ((range ((p + 1) / 2)).product L).card := hcard
      _ = ((p + 1) / 2) * L.card := by simp
      _ ≤ ((p + 1) / 2) * ((p + 1) / 2) ^ d := Nat.mul_le_mul_left _ ih
      _ = ((p + 1) / 2) ^ (d + 1) := by rw [pow_succ, Nat.mul_comm]

private lemma eq_of_same_block {A a p d x y : ℕ} (hp : p.Prime)
    (hA : ¬ p ∣ A) (hxy : x ≤ y) (hx : p ∣ A * x + a) (hy : p ∣ A * y + a)
    (hblock : x / p ^ (d + 1) = y / p ^ (d + 1))
    (hres : ((A * x + a) / p) % p ^ d = ((A * y + a) / p) % p ^ d) :
    x = y := by
  let X := A * x + a
  let Y := A * y + a
  let Q := p ^ d
  let M := p ^ (d + 1)
  change p ∣ X at hx
  change p ∣ Y at hy
  change x / M = y / M at hblock
  change X / p % Q = Y / p % Q at hres
  have h₁ : Y / p - X / p = Q * (Y / p / Q - X / p / Q) := by
    rw [Nat.mul_sub_left_distrib]
    have hX := Nat.mod_add_div (X / p) Q
    have hY := Nat.mod_add_div (Y / p) Q
    omega
  have h₂ : Y - X = p * (Y / p - X / p) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_div_cancel' hy, Nat.mul_div_cancel' hx]
  have h₃ : Y - X = A * (y - x) := by
    dsimp only [Y, X]
    rw [Nat.mul_sub_left_distrib]
    omega
  have hdvd : p ^ (d + 1) ∣ A * (y - x) := by
    refine ⟨Y / p / Q - X / p / Q, ?_⟩
    rw [← h₃, h₂, h₁, pow_succ p d]
    change p * (p ^ d * (Y / p / Q - X / p / Q)) =
      p ^ d * p * (Y / p / Q - X / p / Q)
    ring
  have hlt : y - x < M := by
    have hx' := Nat.mod_add_div x M
    have hy' := Nat.mod_add_div y M
    have hylt := Nat.mod_lt y (show 0 < M from pow_pos hp.pos _)
    rw [hblock] at hx'
    omega
  by_contra hne
  exact Nat.not_dvd_of_pos_of_lt (by omega : 0 < y - x) hlt
    (cancel_prime_power hp hA (d + 1) hdvd)

private lemma progression_count (A a p d T : ℕ) (hp : p.Prime)
    (hA : ¬ p ∣ A) :
    ((range T).filter (fun u => p ∣ A * u + a ∧
      ∀ j ≤ d, 1 ≤ j → 2 * (((A * u + a) / p) % p ^ j) < p ^ j)).card
      ≤ (T / p ^ (d + 1) + 1) * ((p + 1) / 2) ^ d := by
  classical
  let M := p ^ (d + 1)
  let L := (range (p ^ d)).filter (fun x =>
    ∀ j ≤ d, 1 ≤ j → 2 * (x % p ^ j) < p ^ j)
  have hcard : ((range T).filter (fun u => p ∣ A * u + a ∧
      ∀ j ≤ d, 1 ≤ j → 2 * (((A * u + a) / p) % p ^ j) < p ^ j)).card
      ≤ ((range (T / M + 1)).product L).card := by
    refine card_le_card_of_injOn
      (fun u : ℕ => (u / M, ((A * u + a) / p) % p ^ d)) ?_ ?_
    · intro u hu
      obtain ⟨hu, _, hlow⟩ := mem_filter.mp hu
      have hq : u / M ≤ T / M := Nat.div_le_div_right (mem_range.mp hu).le
      have hblock : u / M ∈ range (T / M + 1) :=
        mem_range.mpr (Nat.lt_succ_of_le hq)
      refine mem_product.mpr ⟨hblock, mem_filter.mpr
        ⟨mem_range.mpr (Nat.mod_lt _ (pow_pos hp.pos _)), ?_⟩⟩
      intro j hj hj₁
      rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p hj)]
      exact hlow j hj hj₁
    · intro x hx y hy hxy
      have hblock := congrArg Prod.fst hxy
      have hres := congrArg Prod.snd hxy
      have hxd := (mem_filter.mp hx).2.1
      have hyd := (mem_filter.mp hy).2.1
      rcases le_total x y with h | h
      · exact eq_of_same_block hp hA h hxd hyd hblock hres
      · exact (eq_of_same_block hp hA h hyd hxd hblock.symm hres.symm).symm
  calc
    _ ≤ ((range (T / M + 1)).product L).card := hcard
    _ = (T / M + 1) * L.card := by simp
    _ ≤ (T / M + 1) * ((p + 1) / 2) ^ d :=
      Nat.mul_le_mul_left _ (low_residue_count p d hp.pos)

private lemma scaled_progression_count (A a p t T : ℕ) (hp : p.Prime)
    (hp₃ : 3 ≤ p) (hA : ¬ p ∣ A) (hT : p ^ (4 * t + 1) ≤ T) :
    (2 ^ t * 2 ^ t) * ((range T).filter (fun u => p ∣ A * u + a ∧
      ∀ j ≤ 4 * t, 1 ≤ j → 2 * (((A * u + a) / p) % p ^ j) < p ^ j)).card
      ≤ 2 * T := by
  let s := (p + 1) / 2
  let M := p ^ (4 * t + 1)
  have hs : 3 * s ≤ 2 * p := by dsimp [s]; omega
  have hs₄ : 4 * s ^ 4 ≤ p ^ 4 := by
    have h : 81 * s ^ 4 ≤ 16 * p ^ 4 := by
      simpa only [mul_pow, show (3 : ℕ) ^ 4 = 81 by decide,
        show (2 : ℕ) ^ 4 = 16 by decide] using Nat.pow_le_pow_left hs 4
    omega
  have hr : (2 ^ t * 2 ^ t) * s ^ (4 * t) ≤ p ^ (4 * t) := by
    calc
      _ = (4 * s ^ 4) ^ t := by
        rw [mul_pow, ← pow_mul]
        congr 1
        exact (mul_pow (2 : ℕ) 2 t).symm
      _ ≤ (p ^ 4) ^ t := Nat.pow_le_pow_left hs₄ t
      _ = _ := (pow_mul p 4 t).symm
  have hM : p ^ (4 * t) ≤ M := Nat.pow_le_pow_right hp.pos (by omega)
  have hmul : (T / M + 1) * p ^ (4 * t) ≤ 2 * T := by
    calc
      _ ≤ (T / M + 1) * M := Nat.mul_le_mul_left _ hM
      _ = M * (T / M) + M := by ring
      _ ≤ 2 * T := by
        have h := Nat.mul_div_le T M
        change M ≤ T at hT
        omega
  calc
    _ ≤ (2 ^ t * 2 ^ t) * ((T / M + 1) * s ^ (4 * t)) :=
      Nat.mul_le_mul_left _ (progression_count A a p (4 * t) T hp hA)
    _ = (T / M + 1) * ((2 ^ t * 2 ^ t) * s ^ (4 * t)) := by ring
    _ ≤ (T / M + 1) * p ^ (4 * t) := Nat.mul_le_mul_left _ hr
    _ ≤ 2 * T := hmul

private lemma small_prime_loss (A B k t T : ℕ) (a : ℕ → ℕ)
    (hB : 2 ≤ B) (hA : ∀ p : ℕ, p.Prime → B < p → ¬ p ∣ A)
    (hT : (2 ^ t) ^ (4 * t + 1) ≤ T) :
    2 ^ t * ((range T).filter (fun u =>
      ∃ p : ℕ, p.Prime ∧ B < p ∧ p ≤ 2 ^ t ∧ ∃ i ≤ k,
        p ∣ A * u + a i ∧
        ∀ j ≤ 4 * t, 1 ≤ j → 2 * (((A * u + a i) / p) % p ^ j) < p ^ j)).card
      ≤ 2 * (k + 1) * T := by
  classical
  let P := 2 ^ t
  let Bad := (range T).filter (fun u =>
    ∃ p : ℕ, p.Prime ∧ B < p ∧ p ≤ P ∧ ∃ i ≤ k,
      p ∣ A * u + a i ∧
      ∀ j ≤ 4 * t, 1 ≤ j → 2 * (((A * u + a i) / p) % p ^ j) < p ^ j)
  let I := (range P).product (range (k + 1))
  let V := fun z : ℕ × ℕ =>
    if (z.1 + 1).Prime ∧ B < z.1 + 1 then
      (range T).filter (fun u => z.1 + 1 ∣ A * u + a z.2 ∧
        ∀ j ≤ 4 * t, 1 ≤ j →
          2 * (((A * u + a z.2) / (z.1 + 1)) % (z.1 + 1) ^ j)
            < (z.1 + 1) ^ j)
    else ∅
  have hsub : Bad ⊆ I.biUnion V := by
    intro u hu
    obtain ⟨hu, p, hp, hpB, hpP, i, hi, hd, hlow⟩ := mem_filter.mp hu
    have hp0 := hp.pos
    have hindex : (p - 1, i) ∈ I :=
      mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩
    refine mem_biUnion.mpr ⟨(p - 1, i), hindex, ?_⟩
    have he : p - 1 + 1 = p := by omega
    simp only [V, he, if_pos (And.intro hp hpB), mem_filter]
    exact ⟨hu, hd, hlow⟩
  have hv : ∀ z ∈ I, (P * P) * (V z).card ≤ 2 * T := by
    intro z hz
    have hzP : z.1 + 1 ≤ P := by
      have h := mem_range.mp (mem_product.mp hz).1
      omega
    by_cases h : (z.1 + 1).Prime ∧ B < z.1 + 1
    · simp only [V, if_pos h]
      exact scaled_progression_count A (a z.2) (z.1 + 1) t T h.1
        (by have := h.2; omega) (hA _ h.1 h.2)
        ((Nat.pow_le_pow_left hzP _).trans hT)
    · simp only [V, if_neg h, card_empty, Nat.mul_zero, Nat.zero_le]
  have hsum : (P * P) * Bad.card ≤ (P * (k + 1)) * (2 * T) := by
    calc
      _ ≤ (P * P) * (I.biUnion V).card := Nat.mul_le_mul_left _ (card_le_card hsub)
      _ ≤ (P * P) * (∑ z ∈ I, (V z).card) := Nat.mul_le_mul_left _ (by
        first | exact card_biUnion_le | exact card_biUnion_le _ _ | exact?)
      _ = ∑ z ∈ I, (P * P) * (V z).card := by rw [Finset.mul_sum]
      _ ≤ ∑ _z ∈ I, 2 * T := sum_le_sum hv
      _ = _ := by simp [I, Nat.mul_comm]
  have hcancel : P * (P * Bad.card) ≤ P * (2 * (k + 1) * T) := by
    calc
      _ = (P * P) * Bad.card := by ring
      _ ≤ (P * (k + 1)) * (2 * T) := hsum
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left hcancel (show 0 < P from pow_pos (by decide) t)

private lemma carry_of_lt_square {m p : ℕ} (hp : 0 < p)
    (hd : p ∣ m) (hlt : m < p ^ 2) (hge : p ^ 2 ≤ 2 * m) :
    ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * ((m / p) % p ^ j) := by
  have hmul : p * (m / p) = m := Nat.mul_div_cancel' hd
  have hq : m / p < p := by
    by_contra! h
    have hh := Nat.mul_le_mul_left p h
    rw [hmul, ← pow_two] at hh
    omega
  have hc : p ≤ 2 * (m / p) := by
    apply Nat.le_of_mul_le_mul_left _ hp
    calc
      p * p = p ^ 2 := (pow_two p).symm
      _ ≤ 2 * m := hge
      _ = 2 * (p * (m / p)) := congrArg (fun x : ℕ => 2 * x) hmul.symm
      _ = p * (2 * (m / p)) := by ring
  exact ⟨1, le_rfl, by simpa only [pow_one, Nat.mod_eq_of_lt hq] using hc⟩

def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ D : ℕ, 1 ≤ D ∧
    ∀ B₀ : ℕ, ∃ B ≥ max B₀ (2 * k), ∀ T₀ : ℕ, ∃ T ≥ T₀,
      let m := fun u i : ℕ => B.factorial ^ (k + 1) * (u + 1) - 1 - i
      T < D * ((range T).filter (fun u =>
        ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p → p ∣ m u i →
          p ^ 2 ≤ 2 * m u i)).card

def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ E : ℕ, 1 ≤ E ∧
    ∀ P : ℕ, ∃ B₀ : ℕ, ∀ B ≥ max B₀ (2 * k), ∃ T₀ : ℕ, ∀ T ≥ T₀,
      let m := fun u i : ℕ => B.factorial ^ (k + 1) * (u + 1) - 1 - i
      let F := (range T).filter (fun u =>
        ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p → p ∣ m u i →
          p ^ 2 ≤ 2 * m u i)
      F.card ≤ E * (F.filter (fun u =>
        ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p → P < p →
          p ^ 2 ≤ m u i → p ∣ m u i →
          ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((m u i) / p) % p ^ j))).card

theorem main : H1 → H2 →
    OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R1_H2_R1.H1 := by
  classical
  intro h1 h2 k hk
  obtain ⟨D, hD, hDensity⟩ := h1 k hk
  obtain ⟨E, hE, hRetention⟩ := h2 k hk
  let C := 2 * (D * E)
  let t := 4 * (k + 1) * (D * E)
  have hC : 2 ≤ C := by
    have hDE : 0 < D * E := Nat.mul_pos (by omega) (by omega)
    dsimp [C]
    omega
  refine ⟨C, hC, ?_⟩
  intro B₁
  obtain ⟨B₀, hLarge⟩ := hRetention (2 ^ t)
  obtain ⟨B, hB, hWindows⟩ := hDensity (max B₀ B₁)
  have hBk : 2 * k ≤ B := (le_max_right _ _).trans hB
  have hB₀ : max B₀ (2 * k) ≤ B :=
    max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hB)) hBk
  have hB₁ : max B₁ (2 * k) ≤ B :=
    max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hB)) hBk
  obtain ⟨U, hU⟩ := hLarge B hB₀
  refine ⟨B, hB₁, ?_⟩
  intro T₀
  obtain ⟨T, hT, hF⟩ := hWindows (max T₀ (max U ((2 ^ t) ^ (4 * t + 1))))
  have hUT : U ≤ T := (le_max_left _ _).trans ((le_max_right _ _).trans hT)
  have hpow : (2 ^ t) ^ (4 * t + 1) ≤ T :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hT)
  have hG := hU T hUT
  let A := B.factorial ^ (k + 1)
  let m := fun u i : ℕ => A * (u + 1) - 1 - i
  let a := fun i : ℕ => A - (i + 1)
  let F := (range T).filter (fun u =>
    ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p → p ∣ m u i → p ^ 2 ≤ 2 * m u i)
  let G := F.filter (fun u =>
    ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p → 2 ^ t < p →
      p ^ 2 ≤ m u i → p ∣ m u i →
      ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((m u i) / p) % p ^ j))
  let Bad := (range T).filter (fun u =>
    ∃ p : ℕ, p.Prime ∧ B < p ∧ p ≤ 2 ^ t ∧ ∃ i ≤ k,
      p ∣ A * u + a i ∧
      ∀ j ≤ 4 * t, 1 ≤ j → 2 * (((A * u + a i) / p) % p ^ j) < p ^ j)
  let S := G \ Bad
  change T < D * F.card at hF
  change F.card ≤ E * G.card at hG
  have hA : k + 1 ≤ A := by
    have hpw : B.factorial ^ 1 ≤ B.factorial ^ (k + 1) :=
      Nat.pow_le_pow_right (Nat.factorial_pos B) (by omega)
    rw [pow_one] at hpw
    exact (show k + 1 ≤ B by omega).trans ((Nat.self_le_factorial B).trans hpw)
  have hm (u i : ℕ) (hi : i ≤ k) : m u i = A * u + a i := by
    change A * (u + 1) - 1 - i = A * u + (A - (i + 1))
    rw [Nat.mul_succ]
    omega
  have hBad : 2 ^ t * Bad.card ≤ 2 * (k + 1) * T :=
    small_prime_loss A B k t T a (by omega)
      (fun p hp hpB => prime_avoids_power hp (prime_avoids_factorial hp hpB) (k + 1))
      hpow
  have htP : t ≤ 2 ^ t := (show t < 2 ^ t from Nat.lt_two_pow_self).le
  have hCBad : C * Bad.card ≤ T := by
    have h : (2 * (k + 1)) * (C * Bad.card) ≤ (2 * (k + 1)) * T := by
      calc
        _ = t * Bad.card := by dsimp [C, t]; ring
        _ ≤ 2 ^ t * Bad.card := Nat.mul_le_mul_right _ htP
        _ ≤ _ := hBad
    exact Nat.le_of_mul_le_mul_left h (by positivity)
  have hCG : 2 * T < C * G.card := by
    have h : T < (D * E) * G.card := by
      calc
        T < D * F.card := hF
        _ ≤ D * (E * G.card) := Nat.mul_le_mul_left _ hG
        _ = _ := by ring
    dsimp only [C]
    rw [mul_assoc]
    omega
  have hsub : G ⊆ S ∪ Bad := by
    intro u hu
    by_cases hb : u ∈ Bad
    · exact mem_union.mpr (Or.inr hb)
    · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hu, hb⟩))
  have hcard : G.card ≤ S.card + Bad.card :=
    (card_le_card hsub).trans (card_union_le _ _)
  have hCS : T < C * S.card := by
    have hh := Nat.mul_le_mul_left C hcard
    rw [Nat.mul_add] at hh
    omega
  have hST : S ⊆ range T := by
    intro u hu
    have huG : u ∈ G := (mem_sdiff.mp hu).1
    have huF : u ∈ F := (mem_filter.mp huG).1
    exact (mem_filter.mp huF).1
  refine ⟨T, (le_max_left _ _).trans hT, S, hST, hCS, ?_⟩
  intro u hu
  change ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k, p ∣ m u i →
    ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((m u i) / p) % p ^ j)
  intro p hp hpB i hi hd
  have huG : u ∈ G := (mem_sdiff.mp hu).1
  have huF : u ∈ F := (mem_filter.mp huG).1
  by_cases hpP : p ≤ 2 ^ t
  · by_contra hn
    apply (mem_sdiff.mp hu).2
    refine mem_filter.mpr ⟨hST hu, p, hp, hpB, hpP, i, hi, ?_, ?_⟩
    · rw [← hm u i hi]
      exact hd
    · intro j _ hj
      rw [← hm u i hi]
      exact lt_of_not_ge (fun hc => hn ⟨j, hj, hc⟩)
  · by_cases hmid : p ^ 2 ≤ m u i
    · exact (mem_filter.mp huG).2 i hi p hp hpB (lt_of_not_ge hpP) hmid hd
    · exact carry_of_lt_square hp.pos hd (lt_of_not_ge hmid)
        ((mem_filter.mp huF).2 i hi p hp hpB hd)

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R1_H2_R1_H1_R2
