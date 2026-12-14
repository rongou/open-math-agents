import OMAReductions.R_PartitionParity_bellaiche_nicolas_even_explicit_R1_H2_R1

-- Reduction PartitionParity.bellaiche_nicolas.even_explicit.R1.H2.R1.H1.R1 of step PartitionParity.bellaiche_nicolas.even_explicit.R1.H2.R1.H1
-- Credit: @zepedroc

/-!
# The support of `Δ ^ ((4 ^ m - 1) / 3)` modulo 2 from three facts on the Hecke operators

Modulo 2, `Δ = ∑ q ^ (j ^ 2)` over the odd `j`. For a prime `p` the Hecke operator is
`T_p f = ∑ (a (p n) + a (n / p)) q ^ n`, where `a (n / p)` is read as `0` when `p` does not
divide `n`. Let `F` be the span of the odd powers of `Δ`.

Nicolas and Serre (*Formes modulaires modulo 2 : l'ordre de nilpotence des opérateurs de Hecke*,
C. R. Acad. Sci. Paris 350 (2012), 343-348) prove that the order of nilpotence of `Δ ^ k` is
`n_3(k) + n_5(k) + 1`. This file isolates the three inputs of their proof which are needed for
`k = (4 ^ m - 1) / 3` (where `n_3(k) = 0` and `n_5(k) = 2 ^ (m - 1) - 1`):

* `H1` (their section 2, formula (7)): `T_p` maps `F` into `F` for every odd prime `p`;
* `H2` (their Corollaire 5.3): a form of `F` killed by `T_3` and `T_5` is `0` or `Δ`;
* `H3` (their Propositions 4.3 and 4.4 for this `k`): `T_3 ^ a T_5 ^ b` kills
  `Δ ^ ((4 ^ m - 1) / 3)` as soon as `2 ^ (m - 1) ≤ a + b`.

and proves the rest:

* the Hecke operators at distinct primes commute, and `T_p Δ = 0` for `p` odd;
* hence, if `T_3 ^ a T_5 ^ b f = 0` for all `a + b ≥ h + 1`, then `g = T_3 ^ a T_5 ^ b f` with
  `a + b ≥ h` is killed by `T_3` and `T_5`, so `g` is `0` or `Δ`, so
  `T_3 ^ a T_5 ^ b (T_p f) = T_p g = 0`: every `T_p` lowers the bound `h` by one;
* the forms of `F` have no coefficient of even index, and
  `a_n(f) = a_(n / p)(T_p f) + a_(n / p ^ 2)(f)` when `p` divides `n`; by induction on `h`, a form
  `f` of `F` with `T_3 ^ a T_5 ^ b f = 0` for all `a + b ≥ h` has `a_n(f) = 0` for every `n` with
  at least `h` primes of odd exponent.

The three hypotheses were also tested by machine: `H1` for `p ≤ 31` and the odd `k < 30` (up to
the coefficient of index `6 k + 40`), `H2` on the span of the `Δ ^ k`, `k` odd, `k ≤ 5500`, and
`H3` for `m ≤ 7`, the last two through the recurrences of Nicolas and Serre for `T_3` and `T_5`.
-/

namespace OMA.R_PartitionParity_bellaiche_nicolas_even_explicit_R1_H2_R1_H1_R1

open scoped Classical

/- ### Linearity of the Hecke operators -/

private lemma hecke_zero {T : ℕ → PowerSeries (ZMod 2) → PowerSeries (ZMod 2)}
    (hT : ∀ (p : ℕ) (f : PowerSeries (ZMod 2)) (n : ℕ), PowerSeries.coeff n (T p f) =
      PowerSeries.coeff (p * n) f + if p ∣ n then PowerSeries.coeff (n / p) f else 0)
    (p : ℕ) : T p 0 = 0 := by
  ext n
  rw [hT]
  simp

private lemma hecke_add {T : ℕ → PowerSeries (ZMod 2) → PowerSeries (ZMod 2)}
    (hT : ∀ (p : ℕ) (f : PowerSeries (ZMod 2)) (n : ℕ), PowerSeries.coeff n (T p f) =
      PowerSeries.coeff (p * n) f + if p ∣ n then PowerSeries.coeff (n / p) f else 0)
    (p : ℕ) (f g : PowerSeries (ZMod 2)) : T p (f + g) = T p f + T p g := by
  ext n
  simp only [hT, map_add]
  split_ifs <;> ring

private lemma hecke_smul {T : ℕ → PowerSeries (ZMod 2) → PowerSeries (ZMod 2)}
    (hT : ∀ (p : ℕ) (f : PowerSeries (ZMod 2)) (n : ℕ), PowerSeries.coeff n (T p f) =
      PowerSeries.coeff (p * n) f + if p ∣ n then PowerSeries.coeff (n / p) f else 0)
    (p : ℕ) (c : ZMod 2) (f : PowerSeries (ZMod 2)) : T p (c • f) = c • T p f := by
  ext n
  simp only [hT, map_smul, smul_eq_mul]
  split_ifs <;> ring

private lemma hecke_mem_span {T : ℕ → PowerSeries (ZMod 2) → PowerSeries (ZMod 2)}
    (hT : ∀ (p : ℕ) (f : PowerSeries (ZMod 2)) (n : ℕ), PowerSeries.coeff n (T p f) =
      PowerSeries.coeff (p * n) f + if p ∣ n then PowerSeries.coeff (n / p) f else 0)
    {D : PowerSeries (ZMod 2)} {p : ℕ}
    (hS : ∀ k : ℕ, T p (D ^ (2 * k + 1)) ∈
      Submodule.span (ZMod 2) (Set.range fun r : ℕ => D ^ (2 * r + 1))) :
    ∀ f ∈ Submodule.span (ZMod 2) (Set.range fun r : ℕ => D ^ (2 * r + 1)),
      T p f ∈ Submodule.span (ZMod 2) (Set.range fun r : ℕ => D ^ (2 * r + 1)) := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r, rfl⟩ := hx
    exact hS r
  | zero => rw [hecke_zero hT]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [hecke_add hT]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [hecke_smul hT]; exact Submodule.smul_mem _ c hx

/- ### The Hecke operators at distinct primes commute -/

private lemma hecke_comm {T : ℕ → PowerSeries (ZMod 2) → PowerSeries (ZMod 2)}
    (hT : ∀ (p : ℕ) (f : PowerSeries (ZMod 2)) (n : ℕ), PowerSeries.coeff n (T p f) =
      PowerSeries.coeff (p * n) f + if p ∣ n then PowerSeries.coeff (n / p) f else 0)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (f : PowerSeries (ZMod 2)) :
    T p (T q f) = T q (T p f) := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have h1 : ∀ n : ℕ, q ∣ p * n ↔ q ∣ n := fun n => hcop.symm.dvd_mul_left
  have h2 : ∀ n : ℕ, p ∣ q * n ↔ p ∣ n := fun n => hcop.dvd_mul_left
  ext n
  rw [hT p (T q f) n, hT q f (p * n), hT q (T p f) n, hT p f (q * n)]
  by_cases hpn : p ∣ n
  · by_cases hqn : q ∣ n
    · rw [if_pos ((h1 n).mpr hqn), if_pos hpn, if_pos ((h2 n).mpr hpn), if_pos hqn,
        hT q f (n / p), hT p f (n / q)]
      obtain ⟨t, rfl⟩ : p * q ∣ n := hcop.mul_dvd_of_dvd_of_dvd hpn hqn
      have e1 : p * (p * q * t) / q = p * (p * t) := by
        rw [show p * (p * q * t) = q * (p * (p * t)) by ring]
        exact Nat.mul_div_cancel_left _ hq.pos
      have e2 : p * q * t / p = q * t := by
        rw [mul_assoc]
        exact Nat.mul_div_cancel_left _ hp.pos
      have e3 : q * (p * q * t) / p = q * (q * t) := by
        rw [show q * (p * q * t) = p * (q * (q * t)) by ring]
        exact Nat.mul_div_cancel_left _ hp.pos
      have e4 : p * q * t / q = p * t := by
        rw [show p * q * t = q * (p * t) by ring]
        exact Nat.mul_div_cancel_left _ hq.pos
      rw [e1, e2, e3, e4, if_pos (dvd_mul_right q t), if_pos (dvd_mul_right p t),
        Nat.mul_div_cancel_left t hq.pos, Nat.mul_div_cancel_left t hp.pos,
        show q * (p * (p * q * t)) = p * (q * (p * q * t)) by ring]
      ring
    · rw [if_neg (fun h => hqn ((h1 n).mp h)), if_pos hpn, if_pos ((h2 n).mpr hpn), if_neg hqn,
        hT q f (n / p)]
      obtain ⟨s, rfl⟩ := hpn
      have hqs : ¬ q ∣ s := fun h => hqn (Dvd.dvd.mul_left h p)
      rw [Nat.mul_div_cancel_left s hp.pos, if_neg hqs,
        show q * (p * s) / p = q * s by
          rw [show q * (p * s) = p * (q * s) by ring]
          exact Nat.mul_div_cancel_left _ hp.pos,
        show q * (p * (p * s)) = p * (q * (p * s)) by ring]
      ring
  · by_cases hqn : q ∣ n
    · rw [if_pos ((h1 n).mpr hqn), if_neg hpn, if_neg (fun h => hpn ((h2 n).mp h)), if_pos hqn,
        hT p f (n / q)]
      obtain ⟨s, rfl⟩ := hqn
      have hps : ¬ p ∣ s := fun h => hpn (Dvd.dvd.mul_left h q)
      rw [Nat.mul_div_cancel_left s hq.pos, if_neg hps,
        show p * (q * s) / q = p * s by
          rw [show p * (q * s) = q * (p * s) by ring]
          exact Nat.mul_div_cancel_left _ hq.pos,
        show q * (p * (q * s)) = p * (q * (q * s)) by ring]
      ring
    · rw [if_neg (fun h => hqn ((h1 n).mp h)), if_neg hpn, if_neg (fun h => hpn ((h2 n).mp h)),
        if_neg hqn, show q * (p * n) = p * (q * n) by ring]

private lemma iterate_comm_apply {α : Type*} (F G : α → α) (h : ∀ x, F (G x) = G (F x))
    (a : ℕ) (x : α) : F (G^[a] x) = G^[a] (F x) := by
  induction a generalizing x with
  | zero => rfl
  | succ a ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, h]

private lemma iterate_pred {α : Type*} (F : α → α) (P : α → Prop) (h : ∀ x, P x → P (F x))
    (a : ℕ) : ∀ x, P x → P (F^[a] x) := by
  induction a with
  | zero => intro x hx; exact hx
  | succ a ih => intro x hx; rw [Function.iterate_succ_apply]; exact ih (F x) (h x hx)

/- ### `T_p Δ = 0` for `p` odd -/

private lemma hecke_delta {T : ℕ → PowerSeries (ZMod 2) → PowerSeries (ZMod 2)}
    (hT : ∀ (p : ℕ) (f : PowerSeries (ZMod 2)) (n : ℕ), PowerSeries.coeff n (T p f) =
      PowerSeries.coeff (p * n) f + if p ∣ n then PowerSeries.coeff (n / p) f else 0)
    {D : PowerSeries (ZMod 2)}
    (hD : ∀ i : ℕ, PowerSeries.coeff i D =
      if ∃ j : ℕ, Odd j ∧ i = j ^ 2 then (1 : ZMod 2) else 0)
    {p : ℕ} (hp : p.Prime) (hpo : Odd p) : T p D = 0 := by
  have key : ∀ n : ℕ, (∃ j : ℕ, Odd j ∧ p * n = j ^ 2) ↔
      (p ∣ n ∧ ∃ j : ℕ, Odd j ∧ n / p = j ^ 2) := by
    intro n
    constructor
    · rintro ⟨j, hj, hjn⟩
      have hpj : p ∣ j := hp.dvd_of_dvd_pow (Dvd.intro n hjn)
      obtain ⟨c, rfl⟩ := hpj
      have hn : n = p * c ^ 2 := by
        apply Nat.eq_of_mul_eq_mul_left hp.pos
        rw [hjn]; ring
      refine ⟨⟨c ^ 2, hn⟩, c, (Nat.odd_mul.mp hj).2, ?_⟩
      rw [hn, Nat.mul_div_cancel_left _ hp.pos]
    · rintro ⟨⟨s, rfl⟩, c, hc, hsc⟩
      rw [Nat.mul_div_cancel_left _ hp.pos] at hsc
      exact ⟨p * c, hpo.mul hc, by rw [hsc]; ring⟩
  ext n
  rw [map_zero, hT, hD]
  by_cases hA : ∃ j : ℕ, Odd j ∧ p * n = j ^ 2
  · obtain ⟨hpn, hB⟩ := (key n).mp hA
    rw [if_pos hA, if_pos hpn, hD, if_pos hB]
    decide
  · rw [if_neg hA, zero_add]
    by_cases hpn : p ∣ n
    · rw [if_pos hpn, hD, if_neg (fun hB => hA ((key n).mpr ⟨hpn, hB⟩))]
    · rw [if_neg hpn]

/- ### The odd powers of `Δ` have no coefficient of even index -/

private lemma coeff_mul_self_odd (g : PowerSeries (ZMod 2)) {n : ℕ} (hn : Odd n) :
    PowerSeries.coeff n (g * g) = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_involution (fun a _ => a.swap) ?_ ?_ ?_ ?_
  · intro a _
    rw [Prod.fst_swap, Prod.snd_swap, mul_comm]
    exact CharTwo.add_self_eq_zero _
  · intro a ha _ hswap
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
    have h12 : a.2 = a.1 := congrArg Prod.fst hswap
    rw [Nat.odd_iff] at hn
    omega
  · intro a ha
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at ha ⊢
    rw [Prod.fst_swap, Prod.snd_swap, add_comm]
    exact ha
  · intro a _
    exact Prod.swap_swap a

private lemma delta_pow_coeff_even {D : PowerSeries (ZMod 2)}
    (hD : ∀ i : ℕ, PowerSeries.coeff i D =
      if ∃ j : ℕ, Odd j ∧ i = j ^ 2 then (1 : ZMod 2) else 0)
    (k : ℕ) {n : ℕ} (hn : Even n) : PowerSeries.coeff n (D ^ (2 * k + 1)) = 0 := by
  rw [show D ^ (2 * k + 1) = D * (D ^ k * D ^ k) by ring, PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun a ha => ?_
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
  by_cases h1 : Odd a.1
  · have h2 : Odd a.2 := by
      rw [Nat.odd_iff] at h1 ⊢
      rw [Nat.even_iff] at hn
      omega
    rw [coeff_mul_self_odd _ h2, mul_zero]
  · have h0 : PowerSeries.coeff a.1 D = 0 := by
      rw [hD, if_neg]
      rintro ⟨j, hj, hjs⟩
      apply h1
      rw [hjs]
      exact hj.pow
    rw [h0, zero_mul]

private lemma span_coeff_even {D : PowerSeries (ZMod 2)}
    (hD : ∀ i : ℕ, PowerSeries.coeff i D =
      if ∃ j : ℕ, Odd j ∧ i = j ^ 2 then (1 : ZMod 2) else 0) :
    ∀ f ∈ Submodule.span (ZMod 2) (Set.range fun r : ℕ => D ^ (2 * r + 1)),
      ∀ n : ℕ, Even n → PowerSeries.coeff n f = 0 := by
  intro f hf n hn
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r, rfl⟩ := hx
    exact delta_pow_coeff_even hD r hn
  | zero => rw [map_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, hx, smul_zero]

/- ### Every `T_p` lowers the order of nilpotence under `T_3` and `T_5` -/

private lemma descent {T : ℕ → PowerSeries (ZMod 2) → PowerSeries (ZMod 2)}
    (hT : ∀ (p : ℕ) (f : PowerSeries (ZMod 2)) (n : ℕ), PowerSeries.coeff n (T p f) =
      PowerSeries.coeff (p * n) f + if p ∣ n then PowerSeries.coeff (n / p) f else 0)
    {D : PowerSeries (ZMod 2)}
    (hD : ∀ i : ℕ, PowerSeries.coeff i D =
      if ∃ j : ℕ, Odd j ∧ i = j ^ 2 then (1 : ZMod 2) else 0)
    (hS : ∀ p k : ℕ, p.Prime → Odd p → T p (D ^ (2 * k + 1)) ∈
      Submodule.span (ZMod 2) (Set.range fun r : ℕ => D ^ (2 * r + 1)))
    (hK : ∀ f ∈ Submodule.span (ZMod 2) (Set.range fun r : ℕ => D ^ (2 * r + 1)),
      T 3 f = 0 → T 5 f = 0 → f = 0 ∨ f = D)
    {h : ℕ} {f : PowerSeries (ZMod 2)}
    (hf : f ∈ Submodule.span (ZMod 2) (Set.range fun r : ℕ => D ^ (2 * r + 1)))
    (hP : ∀ a b : ℕ, h + 1 ≤ a + b → (T 3)^[a] ((T 5)^[b] f) = 0)
    {p : ℕ} (hp : p.Prime) (hpo : Odd p) :
    ∀ a b : ℕ, h ≤ a + b → (T 3)^[a] ((T 5)^[b] (T p f)) = 0 := by
  intro a b hab
  have c3 : ∀ g, T p (T 3 g) = T 3 (T p g) := by
    intro g
    by_cases h3 : p = 3
    · rw [h3]
    · exact hecke_comm hT hp Nat.prime_three h3 g
  have c5 : ∀ g, T p (T 5 g) = T 5 (T p g) := by
    intro g
    by_cases h5 : p = 5
    · rw [h5]
    · exact hecke_comm hT hp Nat.prime_five h5 g
  have c53 : ∀ g, T 5 (T 3 g) = T 3 (T 5 g) :=
    fun g => hecke_comm hT Nat.prime_five Nat.prime_three (by norm_num) g
  have m3 := hecke_mem_span hT (fun k => hS 3 k Nat.prime_three ⟨1, rfl⟩)
  have m5 := hecke_mem_span hT (fun k => hS 5 k Nat.prime_five ⟨2, rfl⟩)
  have hy_mem : (T 5)^[b] f ∈ Submodule.span (ZMod 2) (Set.range fun r : ℕ => D ^ (2 * r + 1)) :=
    iterate_pred (T 5) _ m5 b f hf
  have hg_mem : (T 3)^[a] ((T 5)^[b] f) ∈
      Submodule.span (ZMod 2) (Set.range fun r : ℕ => D ^ (2 * r + 1)) :=
    iterate_pred (T 3) _ m3 a _ hy_mem
  have h3g : T 3 ((T 3)^[a] ((T 5)^[b] f)) = 0 := by
    rw [← Function.iterate_succ_apply' (T 3) a]
    exact hP (a + 1) b (by omega)
  have h5g : T 5 ((T 3)^[a] ((T 5)^[b] f)) = 0 := by
    rw [iterate_comm_apply (T 5) (T 3) c53 a, ← Function.iterate_succ_apply' (T 5) b]
    exact hP a (b + 1) (by omega)
  have hTg : T p ((T 3)^[a] ((T 5)^[b] f)) = 0 := by
    rcases hK _ hg_mem h3g h5g with h0 | h1
    · rw [h0]; exact hecke_zero hT p
    · rw [h1]; exact hecke_delta hT hD hp hpo
  rw [← iterate_comm_apply (T p) (T 5) c5 b f, ← iterate_comm_apply (T p) (T 3) c3 a]
  exact hTg

/- ### Primes with odd exponent -/

private lemma factorization_pow_mul_of_ne {p r u e : ℕ} (hp : p.Prime) (hu : u ≠ 0)
    (hrp : r ≠ p) : (p ^ e * u).factorization r = u.factorization r := by
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hu, Nat.Prime.factorization_pow hp,
    Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm hrp), zero_add]

private lemma oddCount_le_pow_mul {p u : ℕ} (hp : p.Prime) (hu : u ≠ 0) (hpu : ¬ p ∣ u)
    (e : ℕ) :
    (u.primeFactors.filter fun r => Odd (u.factorization r)).card ≤
      ((p ^ e * u).primeFactors.filter fun r => Odd ((p ^ e * u).factorization r)).card := by
  apply Finset.card_le_card
  intro r hr
  rw [Finset.mem_filter, Nat.mem_primeFactors] at hr ⊢
  obtain ⟨⟨hr, hru, _⟩, hodd⟩ := hr
  have hrp : r ≠ p := by
    rintro rfl
    exact hpu hru
  refine ⟨⟨hr, Dvd.dvd.mul_left hru _, mul_ne_zero (pow_ne_zero _ hp.ne_zero) hu⟩, ?_⟩
  rw [factorization_pow_mul_of_ne hp hu hrp]
  exact hodd

private lemma oddCount_pow_mul_le {p u : ℕ} (hp : p.Prime) (hu : u ≠ 0) (e : ℕ) :
    ((p ^ e * u).primeFactors.filter fun r => Odd ((p ^ e * u).factorization r)).card ≤
      (u.primeFactors.filter fun r => Odd (u.factorization r)).card + 1 := by
  refine le_trans (Finset.card_le_card ?_) (Finset.card_insert_le p _)
  intro r hr
  rw [Finset.mem_filter, Nat.mem_primeFactors] at hr
  obtain ⟨⟨hr, hrd, _⟩, hodd⟩ := hr
  by_cases hrp : r = p
  · rw [hrp]
    exact Finset.mem_insert_self _ _
  · apply Finset.mem_insert_of_mem
    rw [Finset.mem_filter, Nat.mem_primeFactors]
    have hru : r ∣ u := by
      rcases (Nat.Prime.dvd_mul hr).mp hrd with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow h)) hrp
      · exact h
    refine ⟨⟨hr, hru, hu⟩, ?_⟩
    rw [← factorization_pow_mul_of_ne hp hu hrp]
    exact hodd

/- ### The support bound -/

private lemma support_bound {T : ℕ → PowerSeries (ZMod 2) → PowerSeries (ZMod 2)}
    (hT : ∀ (p : ℕ) (f : PowerSeries (ZMod 2)) (n : ℕ), PowerSeries.coeff n (T p f) =
      PowerSeries.coeff (p * n) f + if p ∣ n then PowerSeries.coeff (n / p) f else 0)
    {D : PowerSeries (ZMod 2)}
    (hD : ∀ i : ℕ, PowerSeries.coeff i D =
      if ∃ j : ℕ, Odd j ∧ i = j ^ 2 then (1 : ZMod 2) else 0)
    (hS : ∀ p k : ℕ, p.Prime → Odd p → T p (D ^ (2 * k + 1)) ∈
      Submodule.span (ZMod 2) (Set.range fun r : ℕ => D ^ (2 * r + 1)))
    (hK : ∀ f ∈ Submodule.span (ZMod 2) (Set.range fun r : ℕ => D ^ (2 * r + 1)),
      T 3 f = 0 → T 5 f = 0 → f = 0 ∨ f = D) :
    ∀ h : ℕ, ∀ f ∈ Submodule.span (ZMod 2) (Set.range fun r : ℕ => D ^ (2 * r + 1)),
      (∀ a b : ℕ, h ≤ a + b → (T 3)^[a] ((T 5)^[b] f) = 0) →
      ∀ n : ℕ, h ≤ (n.primeFactors.filter fun p => Odd (n.factorization p)).card →
        PowerSeries.coeff n f = 0 := by
  intro h
  induction h with
  | zero =>
    intro f _ hP n _
    have h0 := hP 0 0 (le_refl _)
    rw [Function.iterate_zero_apply, Function.iterate_zero_apply] at h0
    rw [h0, map_zero]
  | succ h ih =>
    intro f hf hP n hn
    rcases Nat.even_or_odd n with he | ho
    · exact span_coeff_even hD f hf n he
    have hpos : 0 < (n.primeFactors.filter fun p => Odd (n.factorization p)).card := by omega
    obtain ⟨p, hpmem⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter, Nat.mem_primeFactors] at hpmem
    obtain ⟨⟨hp, hpn, hn0⟩, hodd⟩ := hpmem
    have hpo : Odd p := ho.of_dvd_nat hpn
    have hg_mem := hecke_mem_span hT (fun k => hS p k hp hpo) f hf
    have hgP := descent hT hD hS hK hf hP hp hpo
    have ihg := ih (T p f) hg_mem hgP
    have inner : ∀ i u : ℕ, u ≠ 0 → ¬ p ∣ u →
        h ≤ (u.primeFactors.filter fun r => Odd (u.factorization r)).card →
        PowerSeries.coeff (p ^ (2 * i + 1) * u) f = 0 := by
      intro i
      induction i with
      | zero =>
        intro u _ hpu hcu
        have h1 := hT p f u
        rw [if_neg hpu, add_zero] at h1
        rw [show p ^ (2 * 0 + 1) * u = p * u by ring, ← h1]
        exact ihg u hcu
      | succ i ihi =>
        intro u hu hpu hcu
        have e1 : p ^ (2 * i + 2) * u = p * (p ^ (2 * i + 1) * u) := by ring
        have e2 : p ^ (2 * i + 2) * u / p = p ^ (2 * i + 1) * u := by
          rw [e1]
          exact Nat.mul_div_cancel_left _ hp.pos
        have h1 := hT p f (p ^ (2 * i + 2) * u)
        rw [if_pos ⟨p ^ (2 * i + 1) * u, e1⟩, e2,
          ihg _ (le_trans hcu (oddCount_le_pow_mul hp hu hpu (2 * i + 2))),
          ihi u hu hpu hcu, add_zero] at h1
        rw [show p ^ (2 * (i + 1) + 1) * u = p * (p ^ (2 * i + 2) * u) by ring]
        exact h1.symm
    obtain ⟨i, hi⟩ := hodd
    have hu0 : n / p ^ n.factorization p ≠ 0 := (Nat.ordCompl_pos p hn0).ne'
    have hpu : ¬ p ∣ n / p ^ n.factorization p := Nat.not_dvd_ordCompl hp hn0
    have hn_eq : p ^ n.factorization p * (n / p ^ n.factorization p) = n :=
      Nat.ordProj_mul_ordCompl_eq_self n p
    have hcu : h ≤ ((n / p ^ n.factorization p).primeFactors.filter fun r =>
        Odd ((n / p ^ n.factorization p).factorization r)).card := by
      have hle := oddCount_pow_mul_le hp hu0 (n.factorization p)
      rw [hn_eq] at hle
      omega
    have key := inner i _ hu0 hpu hcu
    rw [← hi, hn_eq] at key
    exact key

/- The next lemma is the one of the same name in the reduction this file imports. -/
private lemma three_mul_k_add_one (t : ℕ) : 3 * ((4 ^ t - 1) / 3) + 1 = 4 ^ t := by
  have h3dvd : 3 ∣ 4 ^ t - 1 := by
    induction t with
    | zero => simp
    | succ t ih =>
      have hpos : 1 ≤ 4 ^ t := Nat.one_le_pow t 4 (by omega)
      have heq : 4 ^ (t + 1) - 1 = 4 * (4 ^ t - 1) + 3 := by
        rw [pow_succ]; omega
      rw [heq]
      exact dvd_add (dvd_mul_of_dvd_right ih 4) (dvd_refl 3)
  have hpos : 1 ≤ 4 ^ t := Nat.one_le_pow t 4 (by omega)
  have := Nat.mul_div_cancel' h3dvd
  omega

/-- For every odd prime `p`, the Hecke operator `T_p` maps an odd power of `Δ` modulo 2 into the
span of the odd powers of `Δ` (Nicolas and Serre, C. R. Acad. Sci. Paris 350 (2012), section 2,
formula (7): for `k` odd, `T_p (Δ ^ k)` is a polynomial in `Δ` of degree at most `k - 2` whose
exponents are congruent to `p k` modulo 8). -/
def H1 : Prop := ∀ p k : ℕ, p.Prime → Odd p →
  (PowerSeries.mk fun n : ℕ =>
    PowerSeries.coeff (p * n) ((PowerSeries.mk fun i : ℕ =>
      if ∃ j : ℕ, Odd j ∧ i = j ^ 2 then (1 : ZMod 2) else 0) ^ (2 * k + 1)) +
    if p ∣ n then PowerSeries.coeff (n / p) ((PowerSeries.mk fun i : ℕ =>
      if ∃ j : ℕ, Odd j ∧ i = j ^ 2 then (1 : ZMod 2) else 0) ^ (2 * k + 1)) else 0) ∈
  Submodule.span (ZMod 2) (Set.range fun r : ℕ => (PowerSeries.mk fun i : ℕ =>
    if ∃ j : ℕ, Odd j ∧ i = j ^ 2 then (1 : ZMod 2) else 0) ^ (2 * r + 1))

/-- A form in the span of the odd powers of `Δ` modulo 2 which is killed by `T_3` and by `T_5`
is `0` or `Δ` (Nicolas and Serre, C. R. Acad. Sci. Paris 350 (2012), Corollaire 5.3). -/
def H2 : Prop := ∀ f : PowerSeries (ZMod 2),
  f ∈ Submodule.span (ZMod 2) (Set.range fun r : ℕ => (PowerSeries.mk fun i : ℕ =>
    if ∃ j : ℕ, Odd j ∧ i = j ^ 2 then (1 : ZMod 2) else 0) ^ (2 * r + 1)) →
  (PowerSeries.mk fun n : ℕ =>
    PowerSeries.coeff (3 * n) f + if 3 ∣ n then PowerSeries.coeff (n / 3) f else 0) = 0 →
  (PowerSeries.mk fun n : ℕ =>
    PowerSeries.coeff (5 * n) f + if 5 ∣ n then PowerSeries.coeff (n / 5) f else 0) = 0 →
  f = 0 ∨ f = PowerSeries.mk fun i : ℕ =>
    if ∃ j : ℕ, Odd j ∧ i = j ^ 2 then (1 : ZMod 2) else 0

/-- `T_3 ^ a T_5 ^ b` kills `Δ ^ ((4 ^ m - 1) / 3)` modulo 2 as soon as `2 ^ (m - 1) ≤ a + b`
(Nicolas and Serre, C. R. Acad. Sci. Paris 350 (2012), Propositions 4.3 and 4.4: `T_3` and `T_5`
lower `h = n_3 + n_5`, and `h ((4 ^ m - 1) / 3) = 2 ^ (m - 1) - 1`). -/
def H3 : Prop := ∀ m a b : ℕ, 1 ≤ m → 2 ^ (m - 1) ≤ a + b →
  (fun f : PowerSeries (ZMod 2) => PowerSeries.mk fun n : ℕ =>
    PowerSeries.coeff (3 * n) f + if 3 ∣ n then PowerSeries.coeff (n / 3) f else 0)^[a]
  ((fun f : PowerSeries (ZMod 2) => PowerSeries.mk fun n : ℕ =>
    PowerSeries.coeff (5 * n) f + if 5 ∣ n then PowerSeries.coeff (n / 5) f else 0)^[b]
  ((PowerSeries.mk fun i : ℕ =>
    if ∃ j : ℕ, Odd j ∧ i = j ^ 2 then (1 : ZMod 2) else 0) ^ ((4 ^ m - 1) / 3))) = 0

theorem main : H1 → H2 → H3 → OMA.R_PartitionParity_bellaiche_nicolas_even_explicit_R1_H2_R1.H1 := by
  intro hS hK hN
  unfold OMA.R_PartitionParity_bellaiche_nicolas_even_explicit_R1_H2_R1.H1
  intro m n hm hne
  by_contra hlt
  rw [not_lt] at hlt
  apply hne
  have h3k : 3 * ((4 ^ m - 1) / 3) + 1 = 4 ^ m := three_mul_k_add_one m
  obtain ⟨c, hc⟩ : 4 ∣ 4 ^ m := dvd_pow_self 4 (by omega)
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (4 ^ m - 1) / 3 = 2 * r + 1 :=
    ⟨((4 ^ m - 1) / 3 - 1) / 2, by omega⟩
  refine support_bound
    (T := fun p f => PowerSeries.mk fun n : ℕ =>
      PowerSeries.coeff (p * n) f + if p ∣ n then PowerSeries.coeff (n / p) f else 0)
    (D := PowerSeries.mk fun i : ℕ => if ∃ j : ℕ, Odd j ∧ i = j ^ 2 then (1 : ZMod 2) else 0)
    (fun p f n => PowerSeries.coeff_mk _ _) (fun i => PowerSeries.coeff_mk _ _) hS hK
    (2 ^ (m - 1)) _ ?_ (fun a b hab => hN m a b hm hab) n hlt
  rw [hr]
  exact Submodule.subset_span ⟨r, rfl⟩

end OMA.R_PartitionParity_bellaiche_nicolas_even_explicit_R1_H2_R1_H1_R1
