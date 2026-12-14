import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R1_H2_R1_H2_R2
import Mathlib

open scoped BigOperators

private theorem two_factorization (p : ℕ) :
    (2 : ℕ).factorization p = if p = 2 then 1 else 0 := by
  by_cases hp : p = 2
  · subst p
    simp [Nat.prime_two.factorization, Finsupp.single_apply]
  · have hp' : 2 ≠ p := Ne.symm hp
    simp [Nat.prime_two.factorization, Finsupp.single_apply, hp, hp']

private theorem split_product (s : Finset ℕ) (f : ℕ → ℕ) {p : ℕ}
    (hp : p ∈ s) :
    f p * (∏ x ∈ s.erase p, f x) = ∏ x ∈ s, f x := by
  rw [← Finset.prod_insert (Finset.notMem_erase p s),
    Finset.insert_erase hp]

private theorem product_dvd_product (s : Finset ℕ) (f g : ℕ → ℕ)
    (h : ∀ p ∈ s, f p ∣ g p) :
    (∏ p ∈ s, f p) ∣ ∏ p ∈ s, g p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    obtain ⟨u, hu⟩ := h p (Finset.mem_insert_self p s)
    obtain ⟨v, hv⟩ := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    rw [Finset.prod_insert hp, Finset.prod_insert hp]
    refine ⟨u * v, ?_⟩
    rw [hu, hv]
    ring

private theorem three_dvd_one_add_pow {p e : ℕ} (hp : p % 3 = 2)
    (he : Odd e) : 3 ∣ 1 + p ^ e := by
  have hnat : 2 + 3 * (p / 3) = p := by
    simpa only [hp] using (Nat.mod_add_div p 3)
  have hcast := congrArg (fun m : ℕ => (m : ZMod 3)) hnat
  have hc : (2 : ZMod 3) + (3 : ZMod 3) * ((p / 3 : ℕ) : ZMod 3) =
      (p : ZMod 3) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hcast
  rw [show (3 : ZMod 3) = 0 by decide, zero_mul, add_zero] at hc
  have hp' : (p : ZMod 3) = -1 := hc.symm.trans (by decide)
  obtain ⟨k, hk⟩ := he
  have hk' : e = 2 * k + 1 := by omega
  have hpow : (p : ZMod 3) ^ e = -1 := by
    rw [hp', hk', pow_add, pow_mul, show (-1 : ZMod 3) ^ 2 = 1 by decide,
      one_pow, one_mul, pow_one]
  have hz : ((1 + p ^ e : ℕ) : ZMod 3) = 0 := by
    push_cast
    rw [hpow] <;> decide
  rwa [ZMod.natCast_eq_zero_iff] at hz

private theorem prime_dvd_two_pow_add_one {a q : ℕ} (ha : a ≠ 0)
    (hq : q.Prime) (hdvd : q ∣ 1 + 2 ^ a) :
    q ≠ 2 ∧ 2 ^ (a.factorization 2 + 1) ∣ q - 1 := by
  have hq2 : q ≠ 2 := by
    intro h
    subst q
    have ht : 2 ∣ 2 ^ a := by
      cases a with
      | zero => exact (ha rfl).elim
      | succ b => exact ⟨2 ^ b, by simp [pow_succ, mul_comm]⟩
    obtain ⟨x, hx⟩ := ht
    obtain ⟨y, hy⟩ := hdvd
    omega
  have hqnot : ¬ q ∣ 2 := by
    intro h
    have hle := Nat.le_of_dvd (by decide : 0 < 2) h
    have hge := hq.two_le
    exact hq2 (by omega)
  letI : Fact q.Prime := ⟨hq⟩
  have ht : (2 : ZMod q) ≠ 0 := by
    intro h
    have hc : ((2 : ℕ) : ZMod q) = 0 := by
      simpa only [Nat.cast_ofNat] using h
    exact hqnot ((ZMod.natCast_eq_zero_iff _ _).mp hc)
  have hz : (1 : ZMod q) + (2 : ZMod q) ^ a = 0 := by
    have hc : ((1 + 2 ^ a : ℕ) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using hc
  have hneg : (2 : ZMod q) ^ a = -1 := by
    linear_combination hz
  have hne : (2 : ZMod q) ^ a ≠ 1 := by
    intro h
    apply ht
    linear_combination hz - h
  let d := orderOf (2 : ZMod q)
  have hd₂ : d ∣ 2 * a := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, hneg]
    ring
  have hdq : d ∣ q - 1 := by
    apply orderOf_dvd_of_pow_eq_one
    first
    | exact ZMod.pow_card_sub_one_eq_one ht
    | exact ZMod.pow_card_sub_one_eq_one _ ht
    | simpa only [ZMod.card] using (FiniteField.pow_card_sub_one_eq_one ht)
    | simpa only [ZMod.card] using (FiniteField.pow_card_sub_one_eq_one _ ht)
  have h₂a : 2 * a ≠ 0 := Nat.mul_ne_zero (by decide) ha
  have hd0 : d ≠ 0 := by
    intro h
    simpa [h, h₂a] using hd₂
  have hnd : ¬ d ∣ a := by
    rintro ⟨k, hk⟩
    apply hne
    rw [hk, pow_mul]
    change ((2 : ZMod q) ^ orderOf (2 : ZMod q)) ^ k = 1
    rw [pow_orderOf_eq_one, one_pow]
  have hle : d.factorization ≤ (2 * a).factorization :=
    (Nat.factorization_le_iff_dvd hd0 h₂a).mpr hd₂
  have hmul : (2 * a).factorization = (2 : ℕ).factorization + a.factorization :=
    Nat.factorization_mul (by decide) ha
  refine ⟨hq2, dvd_trans ?_ hdq⟩
  apply (Nat.prime_two.pow_dvd_iff_le_factorization hd0).mpr
  by_contra h
  apply hnd
  apply (Nat.factorization_le_iff_dvd hd0 ha).mp
  intro p
  by_cases hp : p = 2
  · subst p
    omega
  · have hp' := hle p
    rw [hmul, Finsupp.add_apply, two_factorization, if_neg hp, zero_add] at hp'
    exact hp'

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R1_H2_R1_H2_R2.H3 := by
  classical
  intro n hn ha
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn.2
  have ha0 : n.factorization 2 ≠ 0 := by omega
  have h2dvd : 2 ∣ n := by
    have h := (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mpr ha
    simpa only [pow_one] using h
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  let f : ℕ → ℕ := fun p => 1 + p ^ n.factorization p
  have hprod : f 2 * (∏ p ∈ n.primeFactors.erase 2, f p) = 2 * n :=
    (split_product n.primeFactors f h2mem).trans
      (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
  constructor
  · intro q hq hqdiv
    obtain ⟨hq2, horder⟩ := prime_dvd_two_pow_add_one ha0 hq hqdiv
    refine ⟨horder, Finset.mem_erase.mpr ⟨hq2, ?_⟩⟩
    have hqn : q ∣ 2 * n :=
      dvd_trans hqdiv ⟨∏ p ∈ n.primeFactors.erase 2, f p, hprod.symm⟩
    have hqnot : ¬ q ∣ 2 := by
      intro h
      have hle := Nat.le_of_dvd (by decide : 0 < 2) h
      have hge := hq.two_le
      exact hq2 (by omega)
    exact Nat.mem_primeFactors.mpr ⟨hq, (hq.dvd_mul.mp hqn).resolve_left hqnot, hn0⟩
  · have hodd :
        3 ^ ((n.primeFactors.erase 2).filter
          (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ∣
          ∏ p ∈ n.primeFactors.erase 2, f p := by
      calc
        _ = ∏ p ∈ n.primeFactors.erase 2,
            (if p % 3 = 2 ∧ Odd (n.factorization p) then 3 else 1) := by
          rw [← Finset.prod_filter] <;> simp
        _ ∣ _ := by
          apply product_dvd_product
          intro p _
          split_ifs with hp
          · exact three_dvd_one_add_pow hp.1 hp.2
          · exact one_dvd _
    have hf0 : f 2 ≠ 0 := by
      simp [f]
    have hf : 3 ^ (f 2).factorization 3 ∣ f 2 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization hf0).mpr le_rfl
    have hd :
        3 ^ (((n.primeFactors.erase 2).filter
          (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card +
          (f 2).factorization 3) ∣ 2 * n := by
      rw [pow_add, ← hprod]
      exact Nat.mul_dvd_mul hodd hf |>.trans (dvd_of_eq (mul_comm _ _))
    have hb := (Nat.prime_three.pow_dvd_iff_le_factorization
      (Nat.mul_ne_zero (by decide : (2 : ℕ) ≠ 0) hn0)).mp hd
    rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn0,
      Finsupp.add_apply, two_factorization, if_neg (by decide : (3 : ℕ) ≠ 2),
      zero_add] at hb
    exact hb
