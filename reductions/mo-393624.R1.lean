import OMAStatements.S_mo_393624
import Mathlib

/-!
# A progression forcing prime exponents above 100

Source: https://mathoverflow.net/questions/393624
Credit: Mark Fischler (question), @Cameron-Lyons (modular sieve and proof).

For each exponent 4 and each odd prime up to 100, a finite residue certificate
excludes the same value 1688 modulo a divisor of the stated period. Every
exponent above two is divisible by four or by an odd prime. Consequently
every anti-Fermat number in this progression has a representation at a prime
exponent exceeding 100, and has none at any exponent from 3 through 100.
An explicit 101st root of 1688 modulo the period produces arbitrarily large
offsets whose least exponent is exactly 101, with three distinct bases.

The two remaining estimates count missing integers off the progression and
missing large-prime representations on it. The sieve identifies the latter
with the actual missing integers there, so these estimates together are
equivalent to the density question.
-/

namespace OMA.R_mo_393624_R1

open OMA.S_mo_393624 Filter

/-- If the residues of all powers belong to the displayed table, checking the
small table suffices to rule out all triples of unbounded natural numbers. -/
private lemma certificate {e m M k : ℕ} (hm : 0 < m) (hd : m ∣ M)
    (hk : k ≡ 1688 [MOD M]) (s : Finset ℕ)
    (ht : ∀ x : Fin m, x.val ^ e % m ∈ s)
    (hs : ∀ u ∈ s, ∀ v ∈ s, ∀ w ∈ s, (u + v) % m ≠ (w + 1688) % m)
    (a b c : ℕ) : a ^ e + b ^ e ≠ c ^ e + k := by
  intro h
  have mem (x : ℕ) : x ^ e % m ∈ s := by
    rw [Nat.pow_mod x]
    exact ht ⟨x % m, Nat.mod_lt x hm⟩
  apply hs _ (mem a) _ (mem b) _ (mem c)
  have hk' : k % m = 1688 % m := hk.of_dvd hd
  calc
    _ = (a ^ e + b ^ e) % m := (Nat.add_mod _ _ _).symm
    _ = (c ^ e + k) % m := congrArg (· % m) h
    _ = _ := by rw [Nat.add_mod (c ^ e) k, Nat.add_mod (c ^ e % m) 1688, hk', Nat.mod_mod]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
/-- The finite sieve. The constants are the actual power residues; every entry
and every missing ternary sum are checked by the Lean kernel. -/
private lemma excluded {k e : ℕ} (hk : k ≡ 1688 [MOD 2498289029536361548185631203782140684244550848861835])
    (he : e ∈ ({3, 4, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97} : Finset ℕ)) (a b c : ℕ) :
    a ^ e + b ^ e ≠ c ^ e + k := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certificate (m := 9) (by decide) (by decide) hk
      {0, 1, 8} (by decide) (by decide) a b c
  · exact certificate (m := 5) (by decide) (by decide) hk
      {0, 1} (by decide) (by decide) a b c
  · exact certificate (m := 11) (by decide) (by decide) hk
      {0, 1, 10} (by decide) (by decide) a b c
  · exact certificate (m := 49) (by decide) (by decide) hk
      {0, 1, 18, 19, 30, 31, 48} (by decide) (by decide) a b c
  · exact certificate (m := 23) (by decide) (by decide) hk
      {0, 1, 22} (by decide) (by decide) a b c
  · exact certificate (m := 79) (by decide) (by decide) hk
      {0, 1, 23, 24, 55, 56, 78} (by decide) (by decide) a b c
  · exact certificate (m := 103) (by decide) (by decide) hk
      {0, 1, 46, 47, 56, 57, 102} (by decide) (by decide) a b c
  · exact certificate (m := 229) (by decide) (by decide) hk
      {0, 1, 18, 89, 94, 95, 107, 122, 134, 135, 140, 211, 228} (by decide) (by decide) a b c
  · exact certificate (m := 47) (by decide) (by decide) hk
      {0, 1, 46} (by decide) (by decide) a b c
  · exact certificate (m := 59) (by decide) (by decide) hk
      {0, 1, 58} (by decide) (by decide) a b c
  · exact certificate (m := 311) (by decide) (by decide) hk
      {0, 1, 6, 36, 52, 95, 216, 259, 275, 305, 310} (by decide) (by decide) a b c
  · exact certificate (m := 149) (by decide) (by decide) hk
      {0, 1, 44, 105, 148} (by decide) (by decide) a b c
  · exact certificate (m := 83) (by decide) (by decide) hk
      {0, 1, 82} (by decide) (by decide) a b c
  · exact certificate (m := 173) (by decide) (by decide) hk
      {0, 1, 80, 93, 172} (by decide) (by decide) a b c
  · exact certificate (m := 283) (by decide) (by decide) hk
      {0, 1, 44, 45, 238, 239, 282} (by decide) (by decide) a b c
  · exact certificate (m := 107) (by decide) (by decide) hk
      {0, 1, 106} (by decide) (by decide) a b c
  · exact certificate (m := 709) (by decide) (by decide) hk
      {0, 1, 91, 96, 187, 227, 228, 481, 482, 522, 613, 618, 708} (by decide) (by decide) a b c
  · exact certificate (m := 367) (by decide) (by decide) hk
      {0, 1, 83, 84, 283, 284, 366} (by decide) (by decide) a b c
  · exact certificate (m := 269) (by decide) (by decide) hk
      {0, 1, 82, 187, 268} (by decide) (by decide) a b c
  · exact certificate (m := 569) (by decide) (by decide) hk
      {0, 1, 76, 86, 277, 292, 483, 493, 568} (by decide) (by decide) a b c
  · exact certificate (m := 293) (by decide) (by decide) hk
      {0, 1, 138, 155, 292} (by decide) (by decide) a b c
  · exact certificate (m := 317) (by decide) (by decide) hk
      {0, 1, 114, 203, 316} (by decide) (by decide) a b c
  · exact certificate (m := 167) (by decide) (by decide) hk
      {0, 1, 166} (by decide) (by decide) a b c
  · exact certificate (m := 179) (by decide) (by decide) hk
      {0, 1, 178} (by decide) (by decide) a b c
  · exact certificate (m := 389) (by decide) (by decide) hk
      {0, 1, 115, 274, 388} (by decide) (by decide) a b c

private lemma divisor_shape (n : ℕ) (hn : 2 < n) :
    4 ∣ n ∨ ∃ p, p.Prime ∧ 2 < p ∧ p ∣ n := by
  by_cases h4 : 4 ∣ n
  · exact Or.inl h4
  right
  by_cases even : 2 ∣ n
  · obtain ⟨d, rfl⟩ := even
    have hodd : ¬ 2 ∣ d := by
      rintro ⟨t, rfl⟩
      exact h4 ⟨t, by omega⟩
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (n := d) (by omega)
    exact ⟨p, hp, lt_of_le_of_ne hp.two_le (by rintro rfl; exact hodd hd),
      hd.trans (dvd_mul_left d 2)⟩
  · obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (n := n) (by omega)
    exact ⟨p, hp, lt_of_le_of_ne hp.two_le (by rintro rfl; exact even hd), hd⟩

/-- A composite-exponent witness also represents the same number at any
dividing exponent by replacing the bases by powers. -/
private lemma descend {a b c n d k : ℕ} (hd : d ∣ n)
    (h : a ^ n + b ^ n = c ^ n + k) :
    (a ^ (n / d)) ^ d + (b ^ (n / d)) ^ d = (c ^ (n / d)) ^ d + k := by
  simpa only [← pow_mul, Nat.div_mul_cancel hd] using h

set_option maxRecDepth 8000 in
/-- Stronger than exclusion at bounded exponents: on this progression, every
exponent giving a representation has a prime divisor greater than 100. -/
lemma large_prime_divisor {k a b c n : ℕ} (hk : k ≡ 1688 [MOD 2498289029536361548185631203782140684244550848861835])
    (hn : 2 < n) (h : a ^ n + b ^ n = c ^ n + k) :
    ∃ p, p.Prime ∧ 100 < p ∧ p ∣ n := by
  rcases divisor_shape n hn with dvd4 | ⟨p, hp, ho, hd⟩
  · exact False.elim (excluded hk (e := 4) (by decide) _ _ _ (descend dvd4 h))
  refine ⟨p, hp, ?_, hd⟩
  by_contra! hle
  have tested : ∀ i : Fin 101, i.val.Prime → 2 < i.val →
      i.val ∈ ({3, 4, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97} : Finset ℕ) := by decide
  exact excluded hk (tested ⟨p, by omega⟩ hp ho) _ _ _ (descend hd h)

/-- On this explicit arithmetic progression prime exponents above 100 already
characterize representability. -/
lemma on_progression {k : ℕ} (hk : k ≡ 1688 [MOD 2498289029536361548185631203782140684244550848861835]) :
    AntiFermat k ↔ ∃ p a b c : ℕ, p.Prime ∧ 100 < p ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      a ^ p + b ^ p = c ^ p + k := by
  constructor
  · rintro ⟨a, b, c, n, ha, hb, hc, hn, he⟩
    have h : a ^ n + b ^ n = c ^ n + k := by exact_mod_cast he
    obtain ⟨p, hp, hgt, hd⟩ := large_prime_divisor hk hn h
    exact ⟨p, _, _, _, hp, hgt, pow_pos ha _, pow_pos hb _, pow_pos hc _, descend hd h⟩
  · rintro ⟨p, a, b, c, hp, hgt, ha, hb, hc, h⟩
    exact ⟨a, b, c, p, ha, hb, hc, by omega, by exact_mod_cast h⟩

/-- The sieve cutoff is attained infinitely often. Even if the exponent-101
witness must use three distinct bases greater than one, no smaller admissible
exponent can represent these offsets using any positive bases. -/
lemma least_exponent_101 (B : ℕ) :
    ∃ k > B, (k ≡ 1688 [MOD 2498289029536361548185631203782140684244550848861835]) ∧
      (∃ a b c : ℕ, 1 < c ∧ c < b ∧ b < a ∧ a ^ 101 + b ^ 101 = c ^ 101 + k) ∧
      ∀ a b c n : ℕ, 2 < n → n < 101 → a ^ n + b ^ n ≠ c ^ n + k := by
  let period : ℕ := 2498289029536361548185631203782140684244550848861835
  let root : ℕ := 627687147936539796989669405904575310859267544804528
  let a := root + period * (B + 2)
  let b := period + 2
  let k := a ^ 101 + (b ^ 101 - 2 ^ 101)
  have hb : 2 < b := by dsimp [b, period]; omega
  have hba : b < a := by dsimp [a, b, root, period]; omega
  have haB : B < a := by dsimp [a, root, period]; omega
  have hpow : 2 ^ 101 ≤ b ^ 101 := Nat.pow_le_pow_left hb.le _
  have heq : a ^ 101 + b ^ 101 = 2 ^ 101 + k := by dsimp [k]; omega
  have ha : a ≡ root [MOD period] := by simp [a, Nat.ModEq, Nat.add_mod]
  have hb' : b ≡ 2 [MOD period] := by simp [b, Nat.ModEq]
  have hr : root ^ 101 ≡ 1688 [MOD period] := by decide
  have hk : k ≡ 1688 [MOD period] := by
    apply Nat.ModEq.add_left_cancel' (2 ^ 101)
    rw [← heq, Nat.add_comm (2 ^ 101) 1688]
    exact ((ha.pow 101).add (hb'.pow 101)).trans (hr.add_right _)
  refine ⟨k, haB.trans_le ((Nat.le_self_pow (by decide : 101 ≠ 0) a).trans
    (Nat.le_add_right _ _)), hk, ⟨a, b, 2, by decide, hb, hba, heq⟩, ?_⟩
  intro x y z n hn hn' eqn
  obtain ⟨p, _, hp, hd⟩ := large_prime_divisor hk hn eqn
  have := Nat.le_of_dvd (by omega : 0 < n) hd
  omega

/-- The exceptional integers outside the sieve progression have density zero. -/
def H1 : Prop := Tendsto
    (fun M : ℕ => ({k : ℕ | 1 ≤ k ∧ k ≤ M ∧ ¬ (k ≡ 1688 [MOD 2498289029536361548185631203782140684244550848861835]) ∧ ¬ AntiFermat k}.ncard : ℝ) / M)
    atTop (nhds 0)

/-- Almost all integers on the progression admit a positive three-term
representation using a prime exponent above 100. -/
def H2 : Prop := Tendsto
    (fun M : ℕ => ({k : ℕ | 1 ≤ k ∧ k ≤ M ∧ (k ≡ 1688 [MOD 2498289029536361548185631203782140684244550848861835]) ∧
      ¬ ∃ p a b c : ℕ, p.Prime ∧ 100 < p ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
        a ^ p + b ^ p = c ^ p + k}.ncard : ℝ) / M) atTop (nhds 0)

lemma density_iff : (type_of% @OMA.S_mo_393624.main) ↔ H1 ∧ H2 := by
  classical
  let P (k : ℕ) := k ≡ 1688 [MOD 2498289029536361548185631203782140684244550848861835]
  let A (k : ℕ) := AntiFermat k
  let hi (k : ℕ) := ∃ p a b c : ℕ, p.Prime ∧ 100 < p ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
    a ^ p + b ^ p = c ^ p + k
  let bad₁ (M : ℕ) := {k : ℕ | 1 ≤ k ∧ k ≤ M ∧ ¬ P k ∧ ¬ A k}
  let bad₂ (M : ℕ) := {k : ℕ | 1 ≤ k ∧ k ≤ M ∧ P k ∧ ¬ hi k}
  let good (M : ℕ) := {k : ℕ | 1 ≤ k ∧ k ≤ M ∧ A k}
  have counts (M : ℕ) : (good M).ncard + (bad₁ M).ncard + (bad₂ M).ncard = M := by
    have fin (s : Set ℕ) (h : s ⊆ Set.Icc 1 M) : s.Finite := (Set.finite_Icc 1 M).subset h
    have f₁ : (bad₁ M).Finite := fin _ fun _ h => ⟨h.1, h.2.1⟩
    have f₂ : (bad₂ M).Finite := fin _ fun _ h => ⟨h.1, h.2.1⟩
    have fg : (good M).Finite := fin _ fun _ h => ⟨h.1, h.2.1⟩
    have hd₁ : Disjoint (good M) (bad₁ M) := Set.disjoint_left.mpr fun _ h h' => h'.2.2.2 h.2.2
    have hd₂ : Disjoint (good M ∪ bad₁ M) (bad₂ M) := by
      refine Set.disjoint_left.mpr ?_
      rintro k (hg | hb) hk
      · exact hk.2.2.2 ((on_progression hk.2.2.1).mp hg.2.2)
      · exact hb.2.2.1 hk.2.2.1
    have union : good M ∪ bad₁ M ∪ bad₂ M = Set.Icc 1 M := by
      ext k
      simp only [Set.mem_union, good, bad₁, bad₂, Set.mem_ofPred_eq, Set.mem_Icc]
      have h : P k → (A k ↔ hi k) := fun hp => on_progression hp
      tauto
    rw [← Set.ncard_union_eq hd₁ fg f₁, ← Set.ncard_union_eq hd₂ (fg.union f₁) f₂, union]
    simp
  let f (M : ℕ) : ℝ := (good M).ncard / (M : ℝ)
  let u (M : ℕ) : ℝ := (bad₁ M).ncard / (M : ℝ)
  let v (M : ℕ) : ℝ := (bad₂ M).ncard / (M : ℝ)
  have weights : ∀ᶠ M in atTop, f M + u M + v M = 1 := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with M hM
    dsimp [f, u, v]
    have he : ((good M).ncard : ℝ) + (bad₁ M).ncard + (bad₂ M).ncard = M := by
      exact_mod_cast counts M
    field_simp
    linarith
  have hu (M : ℕ) : 0 ≤ u M := by dsimp [u]; positivity
  have hv (M : ℕ) : 0 ≤ v M := by dsimp [v]; positivity
  change Tendsto f atTop (nhds 1) ↔ Tendsto u atTop (nhds 0) ∧ Tendsto v atTop (nhds 0)
  constructor
  · intro h
    have total : Tendsto (fun M => 1 - f M) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h
    constructor
    · apply squeeze_zero' (Eventually.of_forall hu) _ total
      filter_upwards [weights] with M hM
      linarith [hv M]
    · apply squeeze_zero' (Eventually.of_forall hv) _ total
      filter_upwards [weights] with M hM
      linarith [hu M]
  · rintro ⟨h₁, h₂⟩
    have limit := (tendsto_const_nhds (x := (1 : ℝ))).sub (h₁.add h₂)
    simp only [add_zero, sub_zero] at limit
    apply limit.congr'
    filter_upwards [weights] with M hM
    linarith

theorem main : H1 → H2 → type_of% @OMA.S_mo_393624.main := by
  intro h₁ h₂
  exact density_iff.mpr ⟨h₁, h₂⟩


end OMA.R_mo_393624_R1
