import OMAStatements.S_oeis_a354139
import Mathlib

namespace OMA.A354139Proof

/-- The `n`-th power map `ℕ → ZMod q`. -/
def F (q n x : ℕ) : ZMod q := (x : ZMod q) ^ n

theorem icc_eq_range (n k m : ℕ) :
    ∑ i ∈ Finset.Icc 1 m, (k + i) ^ n = ∑ i ∈ Finset.range m, (k + 1 + i) ^ n := by
  have h : Finset.Icc 1 m = Finset.Ico 1 (m + 1) := by
    ext i
    simp
  rw [h, Finset.sum_Ico_eq_sum_range]
  simp [add_assoc]

theorem cast_window (q n k m : ℕ) :
    ((∑ i ∈ Finset.Icc 1 m, (k + i) ^ n : ℕ) : ZMod q) =
      ∑ i ∈ Finset.range m, F q n (k + 1 + i) := by
  rw [icc_eq_range, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [F, Nat.cast_pow]

theorem shift_sum {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a m : ℕ) :
    (∑ i ∈ Finset.range m, f (a + i)) + f (a + m) =
      f a + ∑ i ∈ Finset.range m, f (a + 1 + i) := by
  have hadd (i : ℕ) : a + (i + 1) = a + 1 + i := by omega
  rw [← Finset.sum_range_succ (fun i => f (a + i)) m, Finset.sum_range_succ',
    Nat.add_zero, add_comm (f a)]
  exact congrArg (fun x => x + f a) (Finset.sum_congr rfl fun i _ => congrArg f (hadd i))

/-- `x ≡ y (mod p)` gives `x ^ n ≡ y ^ n (mod p ^ e)` when `p ^ (e - 1) ∣ n`. -/
theorem F_congr {p e n x y : ℕ} (he : 1 ≤ e) (hn : p ^ (e - 1) ∣ n)
    (hxy : x ≡ y [MOD p]) : F (p ^ e) n x = F (p ^ e) n y := by
  obtain ⟨c, rfl⟩ := hn
  have h1 : (p : ℤ) ∣ (x : ℤ) - (y : ℤ) := Nat.modEq_iff_dvd.mp hxy.symm
  have h2 := dvd_sub_pow_of_dvd_sub h1 (e - 1)
  rw [Nat.sub_add_cancel he] at h2
  have h3 : (((x : ℤ) ^ p ^ (e - 1) : ℤ) : ZMod (p ^ e)) =
      (((y : ℤ) ^ p ^ (e - 1) : ℤ) : ZMod (p ^ e)) := by
    rw [eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub]
    exact_mod_cast h2
  push_cast at h3
  simp only [F, pow_mul, h3]

theorem F_mod {p e n : ℕ} (he : 1 ≤ e) (hn : p ^ (e - 1) ∣ n) (x : ℕ) :
    F (p ^ e) n (x % p) = F (p ^ e) n x :=
  F_congr he hn (Nat.mod_modEq x p)

theorem F_val_cast {p e n : ℕ} (he : 1 ≤ e) (hn : p ^ (e - 1) ∣ n) (x : ℕ) :
    F (p ^ e) n ((x : ZMod p).val) = F (p ^ e) n x := by
  rw [ZMod.val_natCast]
  exact F_mod he hn x

theorem sum_range_zmod {p : ℕ} [NeZero p] {M : Type*} [AddCommMonoid M] (G : ZMod p → M) :
    ∑ i ∈ Finset.range p, G (i : ZMod p) = ∑ y : ZMod p, G y := by
  refine Finset.sum_nbij' (fun i => (i : ZMod p)) (fun y => y.val) ?_ ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_univ _
  · intro y _
    exact Finset.mem_range.mpr (ZMod.val_lt y)
  · intro i hi
    exact ZMod.val_cast_of_lt (Finset.mem_range.mp hi)
  · intro y _
    exact ZMod.natCast_zmod_val y
  · intro i _
    rfl

/-- Any `p` consecutive terms sum to the full period sum. -/
theorem block {p e n : ℕ} [Fact p.Prime] (he : 1 ≤ e) (hn : p ^ (e - 1) ∣ n) (b : ℕ) :
    ∑ i ∈ Finset.range p, F (p ^ e) n (b + i) = ∑ y : ZMod p, F (p ^ e) n y.val := by
  calc ∑ i ∈ Finset.range p, F (p ^ e) n (b + i)
      = ∑ i ∈ Finset.range p, F (p ^ e) n (((b : ZMod p) + (i : ZMod p)).val) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Nat.cast_add, F_val_cast he hn]
    _ = ∑ y : ZMod p, F (p ^ e) n (((b : ZMod p) + y).val) :=
        sum_range_zmod (fun y : ZMod p => F (p ^ e) n (((b : ZMod p) + y).val))
    _ = ∑ y : ZMod p, F (p ^ e) n y.val :=
        Equiv.sum_comp (Equiv.addLeft (b : ZMod p)) (fun y : ZMod p => F (p ^ e) n y.val)

theorem window_mul {p e n : ℕ} [Fact p.Prime] (he : 1 ≤ e) (hn : p ^ (e - 1) ∣ n) (b t : ℕ) :
    ∑ i ∈ Finset.range (p * t), F (p ^ e) n (b + i) =
      (t : ZMod (p ^ e)) * ∑ y : ZMod p, F (p ^ e) n y.val := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h2 : ∑ x ∈ Finset.range p, F (p ^ e) n (b + (p * t + x)) =
        ∑ y : ZMod p, F (p ^ e) n y.val := by
      rw [← block he hn (b + p * t)]
      exact Finset.sum_congr rfl fun i _ => by rw [add_assoc]
    rw [mul_add_one, Finset.sum_range_add, ih, h2]
    push_cast
    ring

/-- The lift of Fermat's identity computes each nonzero term of the period sum. -/
theorem S_caseA {p e n : ℕ} [hp : Fact p.Prime] (he : 1 ≤ e) (hn : p ^ (e - 1) ∣ n)
    (hpn : (p - 1) ∣ n) (hn0 : n ≠ 0) :
    ∑ y : ZMod p, F (p ^ e) n y.val = ((p - 1 : ℕ) : ZMod (p ^ e)) := by
  have hcop : Nat.Coprime (p - 1) p := by
    rw [Nat.coprime_comm, hp.out.coprime_iff_not_dvd]
    have := hp.out.two_le
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  obtain ⟨c, hc⟩ := (hcop.pow_right (e - 1)).mul_dvd_of_dvd_of_dvd hpn hn
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
  simp only [ZMod.val_zero, F, Nat.cast_zero, zero_pow hn0, zero_add]
  have hterm (y : ZMod p) (hy : y ∈ (Finset.univ : Finset (ZMod p)).erase 0) :
      (y.val : ZMod (p ^ e)) ^ n = 1 := by
    have hf := ZMod.pow_card_sub_one_eq_one (Finset.ne_of_mem_erase hy)
    have hm : y.val ^ (p - 1) ≡ 1 [MOD p] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simpa [ZMod.natCast_zmod_val] using hf
    have hl := F_congr he (dvd_refl (p ^ (e - 1))) hm
    rw [hc, pow_mul, pow_mul]
    simpa [F] using congrArg (fun z : ZMod (p ^ e) => z ^ c) hl
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]

/-- The period sum when `(p - 1)` does not divide `n` vanishes modulo `p ^ e`. -/
theorem S_caseB {p e n : ℕ} [hp : Fact p.Prime] (he : 1 ≤ e) (hn : p ^ (e - 1) ∣ n)
    (hpn : ¬ (p - 1) ∣ n) :
    ∑ y : ZMod p, F (p ^ e) n y.val = 0 := by
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_units, Nat.card_zmod] at hζ
  have hζn : (ζ : ZMod p) ^ n ≠ 1 := by
    intro h
    apply hpn
    rw [← hζ, orderOf_dvd_iff_pow_eq_one]
    exact Units.ext (by rw [Units.val_pow_eq_pow_val, h, Units.val_one])
  have hmul : ∀ y : ZMod p, F (p ^ e) n ((ζ : ZMod p) * y).val =
      F (p ^ e) n (ζ : ZMod p).val * F (p ^ e) n y.val := by
    intro y
    rw [ZMod.val_mul, F_mod he hn]
    simp only [F, Nat.cast_mul, mul_pow]
  have hsum : ∑ y : ZMod p, F (p ^ e) n y.val =
      F (p ^ e) n (ζ : ZMod p).val * ∑ y : ZMod p, F (p ^ e) n y.val := by
    rw [Finset.mul_sum]
    calc ∑ y : ZMod p, F (p ^ e) n y.val
        = ∑ y : ZMod p, F (p ^ e) n ((ζ : ZMod p) * y).val :=
          (Equiv.sum_comp (Units.mulLeft ζ) (fun y : ZMod p => F (p ^ e) n y.val)).symm
      _ = ∑ y : ZMod p, F (p ^ e) n (ζ : ZMod p).val * F (p ^ e) n y.val :=
          Finset.sum_congr rfl fun y _ => hmul y
  have hval : (ζ : ZMod p).val ≠ 0 := fun h => Units.ne_zero ζ ((ZMod.val_eq_zero _).mp h)
  have hpos : 1 ≤ (ζ : ZMod p).val ^ n := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hval)
  have hunit : IsUnit (F (p ^ e) n (ζ : ZMod p).val - 1) := by
    have heq : F (p ^ e) n (ζ : ZMod p).val - 1 =
        (((ζ : ZMod p).val ^ n - 1 : ℕ) : ZMod (p ^ e)) := by
      rw [F, Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_one]
    rw [heq, ZMod.isUnit_natCast_iff_not_dvd_pow hp.out (by omega)]
    intro hdvd
    apply hζn
    have h1 : (((ζ : ZMod p).val ^ n - 1 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_one, ZMod.natCast_zmod_val, sub_eq_zero] at h1
    exact h1
  have h2 : (F (p ^ e) n (ζ : ZMod p).val - 1) * ∑ y : ZMod p, F (p ^ e) n y.val = 0 := by
    rw [sub_mul, one_mul, ← hsum, sub_self]
  exact hunit.mul_right_eq_zero.mp h2

/-- Comparing consecutive windows modulo `p` forces their length to be a multiple of `p`. -/
theorem dvd_of_valid {n p m : ℕ} (hp : p.Prime) (hn0 : n ≠ 0)
    (hV : ∀ k, 0 < k → p ∣ ∑ i ∈ Finset.Icc 1 m, (k + i) ^ n) : p ∣ m := by
  have hwin k hk := (ZMod.natCast_eq_zero_iff _ p).mpr (hV k hk)
  simp_rw [cast_window] at hwin
  have h1 := hwin (p - 1) (by have := hp.two_le; omega)
  have h2 := hwin p hp.pos
  rw [Nat.sub_add_cancel hp.one_le] at h1
  have hs := shift_sum (F p n) p m
  rw [h1, h2] at hs
  simp only [F, Nat.cast_add, ZMod.natCast_self, zero_add, add_zero, zero_pow hn0] at hs
  apply hp.dvd_of_dvd_pow (n := n)
  rwa [← ZMod.natCast_eq_zero_iff, Nat.cast_pow]

/-- The valid window lengths modulo a prime power `p ^ e ∣ n`. -/
theorem valid_p_iff {n p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hpe : p ^ e ∣ n) (hn0 : n ≠ 0)
    (m : ℕ) :
    (∀ k, 0 < k → p ^ e ∣ ∑ i ∈ Finset.Icc 1 m, (k + i) ^ n) ↔
      p ^ (if (p - 1) ∣ n then e + 1 else 1) ∣ m := by
  have : Fact p.Prime := ⟨hp⟩
  have hpe1 : p ^ (e - 1) ∣ n := (pow_dvd_pow p (Nat.sub_le e 1)).trans hpe
  have hcop : Nat.Coprime (p ^ e) (p - 1) := by
    apply Nat.Coprime.pow_left
    exact (Nat.Prime.coprime_iff_not_dvd hp).mpr
      (Nat.not_dvd_of_pos_of_lt (by have := hp.two_le; omega) (by have := hp.two_le; omega))
  have hconv : ∀ k, (p ^ e ∣ ∑ i ∈ Finset.Icc 1 m, (k + i) ^ n) ↔
      ∑ i ∈ Finset.range m, F (p ^ e) n (k + 1 + i) = 0 := by
    intro k
    rw [← ZMod.natCast_eq_zero_iff, cast_window]
  have hpd : p ∣ p ^ e := dvd_pow_self p (by omega)
  by_cases hm : p ∣ m
  · obtain ⟨t, rfl⟩ := hm
    simp_rw [hconv, window_mul he hpe1]
    rw [show (∀ k : ℕ, 0 < k → (t : ZMod (p ^ e)) *
      (∑ y : ZMod p, F (p ^ e) n y.val) = 0) ↔
      (t : ZMod (p ^ e)) * (∑ y : ZMod p, F (p ^ e) n y.val) = 0 from
      ⟨fun h => h 1 Nat.one_pos, fun h _ _ => h⟩]
    by_cases hpn : (p - 1) ∣ n
    · rw [if_pos hpn, S_caseA he hpe1 hpn hn0, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff,
        hcop.dvd_mul_right, pow_succ', Nat.mul_dvd_mul_iff_left hp.pos]
    · simp [hpn, S_caseB he hpe1 hpn]
  · have hnwin : ¬ (∀ k, 0 < k → p ^ e ∣ ∑ i ∈ Finset.Icc 1 m, (k + i) ^ n) :=
      fun h => hm (dvd_of_valid hp hn0 fun k hk => hpd.trans (h k hk))
    have hndvd : ¬ p ^ (if (p - 1) ∣ n then e + 1 else 1) ∣ m := by
      intro h
      exact hm ((dvd_pow_self p (by split <;> omega)).trans h)
    exact iff_of_false hnwin hndvd

theorem prod_dvd_iff {n : ℕ} (c : ℕ → ℕ) (m : ℕ) :
    (∏ p ∈ n.primeFactors, p ^ c p) ∣ m ↔ ∀ p ∈ n.primeFactors, p ^ c p ∣ m := by
  rw [← Finset.lcm_eq_prod, Finset.lcm_dvd_iff]
  intro p hp q hq hpq
  exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
    (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _

/-- CRT step: the prime-power decomposition of `n` tests divisibility of each window. -/
theorem valid_iff {n : ℕ} (hn0 : n ≠ 0) (m : ℕ) :
    (∀ k, 0 < k → n ∣ ∑ i ∈ Finset.Icc 1 m, (k + i) ^ n) ↔
      ∀ p ∈ n.primeFactors, p ^ (if (p - 1) ∣ n then n.factorization p + 1 else 1) ∣ m := by
  have hd (x : ℕ) :
      n ∣ x ↔ ∀ p ∈ n.primeFactors, p ^ n.factorization p ∣ x := by
    have hf : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n :=
      Nat.prod_factorization_pow_eq_self hn0
    rw [← prod_dvd_iff, hf]
  constructor
  · intro h p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have he := (hpp.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors hp)
    exact (valid_p_iff hpp he (Nat.ordProj_dvd n p) hn0 m).mp
      (fun k hk => (hd _).mp (h k hk) p hp)
  · intro h k hk
    apply (hd _).mpr
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have he := (hpp.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors hp)
    exact (valid_p_iff hpp he (Nat.ordProj_dvd n p) hn0 m).mpr (h p hp) k hk

theorem D_eq (n : ℕ) :
    UniqueFactorizationMonoid.radical n * OMA.S_oeis_a354139.A193267 n =
      ∏ p ∈ n.primeFactors, p ^ (if (p - 1) ∣ n then n.factorization p + 1 else 1) := by
  rw [Nat.radical_eq_prod_primeFactors, OMA.S_oeis_a354139.A193267, Finset.prod_filter,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  split_ifs <;> ring

end OMA.A354139Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a354139.main := by
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hiff : ∀ m, (∀ k, 0 < k → n ∣ ∑ i ∈ Finset.Icc 1 m, (k + i) ^ n) ↔
      (∏ p ∈ n.primeFactors, p ^ (if (p - 1) ∣ n then n.factorization p + 1 else 1)) ∣ m :=
    fun m => (OMA.A354139Proof.valid_iff hn0 m).trans (OMA.A354139Proof.prod_dvd_iff _ m).symm
  have hDpos : 0 < ∏ p ∈ n.primeFactors,
      p ^ (if (p - 1) ∣ n then n.factorization p + 1 else 1) :=
    Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  rw [OMA.S_oeis_a354139.a, OMA.S_oeis_a354139.A007947, OMA.A354139Proof.D_eq]
  apply le_antisymm
  · exact Nat.sInf_le ⟨hDpos, (hiff _).mpr dvd_rfl⟩
  · refine le_csInf ⟨_, hDpos, (hiff _).mpr dvd_rfl⟩ ?_
    rintro m ⟨hm, hV⟩
    exact Nat.le_of_dvd hm ((hiff m).mp hV)
