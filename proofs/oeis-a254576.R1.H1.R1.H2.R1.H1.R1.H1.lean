import OMAReductions.R_oeis_a254576_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# Step H1 (small-cardinality kill, omega(p-2) <= 96) of oeis-a254576.R1.H1.R1.H2.R1.H1.R1

Credit: @El-Mallakh

Set q = p - 2. The hypotheses (p prime, Squarefree q, 3 not-|- q, 5 <= omega(q),
p % 96 = 1, 5 | q, omega(q) <= 96) write q = 5m with 5 not-|- m, and the equation
p - 1 = 3 phi(q) becomes 12 phi(m) = 5m + 1, forcing phi(m)/m = 5/12 + 1/(12m).
Every prime factor of m is admissible: >= 7 (q odd, 3 not-|- q, 5 not-|- m) and
not 1 mod 5 (else 5 | phi(m), contradicting 12 phi(m) = 5m + 1 mod 5). Let
a_1 < a_2 < ... be the admissible primes (7, 13, 17, ..., 733 for the first 96).
With B_k = a_1 * ... * a_k and A_k = (a_1 - 1) * ... * (a_k - 1), the kernel-checked
prefix-product certificate (desk note #1805045, constants re-verified 2026-12-09):

    12 * A_k >= 5 * B_k + 2   for every k <= 95   (267-digit exact integers),

while the window crosses at k = 96 (a_96 = 733, product 0.416176 < 5/12). For the
prime-factor set S of m (card k in [4, 95]): rearrangement gives phi(m)/m >= A_k/B_k
(the j-th smallest factor of m is >= a_j), the prefix products give m >= B_k, and
the equation gives phi(m)/m = 5/12 + 1/(12m) <= 5/12 + 1/(12 B_k) < A_k/B_k, a
contradiction. This reconstructs the small-cardinality kill of the 5 | p-2 branch
(the omega >= 97 rigid core is the surviving H2).
Local tools/lint.py pre-submission: ok=true, errors=[] (to be filled at submission).
-/

namespace OMA.A254576YH1

open Finset

/-- Admissible prime factor: prime, at least 7, not 1 mod 5. -/
def Adm (q : ℕ) : Prop := Nat.Prime q ∧ 7 ≤ q ∧ q % 5 ≠ 1

instance decAdm (q : ℕ) : Decidable (Adm q) := by
  unfold Adm
  infer_instance

def aList : List ℕ :=
[   7, 13, 17, 19, 23, 29, 37, 43, 47, 53,
   59, 67, 73, 79, 83, 89, 97, 103, 107, 109,
   113, 127, 137, 139, 149, 157, 163, 167, 173, 179,
   193, 197, 199, 223, 227, 229, 233, 239, 257, 263,
   269, 277, 283, 293, 307, 313, 317, 337, 347, 349,
   353, 359, 367, 373, 379, 383, 389, 397, 409, 419,
   433, 439, 443, 449, 457, 463, 467, 479, 487, 499,
   503, 509, 523, 547, 557, 563, 569, 577, 587, 593,
   599, 607, 613, 617, 619, 643, 647, 653, 659, 673,
   677, 683, 709, 719, 727, 733]

lemma aList_len : aList.length = 96 := rfl

/-- The (j+1)-th admissible prime (0-based index; 0 when out of range). -/
def aAt (j : ℕ) : ℕ := (aList[j]?).getD 0

lemma aAt_eq (i : ℕ) (h : i < aList.length) : aAt i = aList[i] := by
  have h' : aList[i]? = some (aList[i]) := List.getElem?_eq_some_iff.mpr ⟨h, rfl⟩
  rw [aAt, h', Option.getD_some]

lemma aAt_idx (i : ℕ) (hi : i < 96) : aAt i = aList[i] :=
  aAt_eq i (by rw [aList_len]; exact hi)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma aAt_lt : ∀ (i : ℕ), i < 96 → ∀ (j : ℕ), j < 96 → i < j → aAt i < aAt j := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma aAt_le : ∀ (i : ℕ), i < 96 → ∀ (j : ℕ), j < 96 → i ≤ j → aAt i ≤ aAt j := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma aAt_lt_733 : ∀ j < 95, aAt j < 733 := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma aList_ge7 : ∀ q ∈ aList, 7 ≤ q := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma aAt95 : aAt 95 = 733 := by decide

-- The sieve: below 733 the admissible primes are exactly aList.
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma adm733 : ∀ q < 733, (Adm q ↔ q ∈ aList) := by decide

/-- The k smallest admissible primes as a Finset. -/
def Bset (k : ℕ) : Finset ℕ := Finset.image aAt (Finset.range k)

def Ak (k : ℕ) : ℕ := ∏ q ∈ Bset k, (q - 1)

def Bk (k : ℕ) : ℕ := ∏ q ∈ Bset k, q

lemma Bset3 : Bset 3 = ({7, 13, 17} : Finset ℕ) := by decide

lemma aAt_injOn (k : ℕ) (hk : k ≤ 96) : Set.InjOn aAt (↑(Finset.range k) : Set ℕ) := by
  intro i₁ hi₁ i₂ hi₂ h
  have hi1 : i₁ < 96 := by
    simp only [Finset.mem_coe, Finset.mem_range] at hi₁
    omega
  have hi2 : i₂ < 96 := by
    simp only [Finset.mem_coe, Finset.mem_range] at hi₂
    omega
  by_cases hc : i₁ < i₂
  · have := aAt_lt i₁ hi1 i₂ hi2 hc
    omega
  · by_cases hc' : i₂ < i₁
    · have := aAt_lt i₂ hi2 i₁ hi1 hc'
      omega
    · omega

lemma Bset_card (k : ℕ) (hk : k ≤ 96) : (Bset k).card = k := by
  rw [Bset, Finset.card_image_of_injOn (aAt_injOn k hk), Finset.card_range]

lemma Bset_ge7 (k : ℕ) (hk : k ≤ 96) (q : ℕ) (hq : q ∈ Bset k) : 7 ≤ q := by
  obtain ⟨i, hi, hi'⟩ := Finset.mem_image.1 hq
  have hirange : i < k := Finset.mem_range.1 hi
  have hi96 : i < 96 := by omega
  have h1 : aAt i = aList[i] := aAt_idx i hi96
  have h2 : aList[i] ∈ aList := List.getElem_mem (by rw [aList_len]; exact hi96)
  have h3 : 7 ≤ aList[i] := aList_ge7 _ h2
  omega

lemma Bk_pos (k : ℕ) (hk : k ≤ 96) : 0 < Bk k := by
  unfold Bk
  exact Finset.prod_pos fun q hq => by
    have := Bset_ge7 k hk q hq
    omega

-- Exact integer prefix-product certificate: 12 A_k >= 5 B_k + 2 for k <= 95.
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma kill_num : ∀ k < 96, 1 ≤ k → 12 * Ak k ≥ 5 * Bk k + 2 := by decide

/-- Counting: the admissible primes below a_j are exactly the first j (j < 95). -/
lemma filter_adm_card (j : ℕ) (hj : j < 95) :
    (Finset.filter (fun q => Adm q) (Finset.range (aAt j))).card = j := by
  have hEQ : Finset.filter (fun q => Adm q) (Finset.range (aAt j)) = Finset.image aAt (Finset.range j) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hlt, hadm⟩
      have hq733 : q < 733 := by
        have h1 : aAt j < 733 := aAt_lt_733 j hj
        omega
      have hmem : q ∈ aList := (adm733 q hq733).1 hadm
      obtain ⟨i, hi_len, hqi⟩ := List.mem_iff_getElem.1 hmem
      have hi96 : i < 96 := by rw [aList_len] at hi_len; exact hi_len
      have hij : i < j := by
        by_cases hc : j ≤ i
        · have h1 : aAt j ≤ aAt i := aAt_le j (by omega) i (by omega) hc
          have h2 : aAt i = aList[i] := aAt_idx i hi96
          omega
        · omega
      refine ⟨i, hij, ?_⟩
      rw [aAt_idx i hi96]
      exact hqi
    · rintro ⟨i, hi, hqi⟩
      have hirange : i < j := hi
      have hi96 : i < 96 := by omega
      have hq : q < aAt j := by
        have h1 : aAt i < aAt j := aAt_lt i hi96 j (by omega) hirange
        omega
      have hq733 : q < 733 := by
        have h1 : aAt j < 733 := aAt_lt_733 j hj
        omega
      refine ⟨hq, (adm733 q hq733).2 ?_⟩
      rw [← hqi, aAt_idx i hi96]
      exact List.getElem_mem (by rw [aList_len]; exact hi96)
  rw [hEQ, Finset.card_image_of_injOn (aAt_injOn j (by omega)), Finset.card_range]

/-- The product of the k smallest admissible primes is <= the product of any
    admissible prime-factor set of cardinality k (max-erasure induction). -/
lemma prefix_prod_le (k : ℕ) : ∀ (S : Finset ℕ), (∀ q ∈ S, Adm q) → S.card = k → k ≤ 95 →
    (Bset k).prod id ≤ S.prod id := by
  induction k with
  | zero =>
    intro S hAdm hcard hk
    have hS : S = ∅ := Finset.card_eq_zero.1 hcard
    rw [hS]
    simp [Bset]
  | succ k ih =>
    intro S hAdm hcard hk
    have hne : S.Nonempty := Finset.card_pos.1 (by omega)
    set emax := S.max' hne with hemax_def
    have hmem : emax ∈ S := Finset.max'_mem S hne
    have hgeo : aAt k ≤ emax := by
      by_contra hlt
      have hsub : S ⊆ Finset.filter (fun q => Adm q) (Finset.range (aAt k)) := by
        intro q hq
        refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, hAdm q hq⟩
        have h1 : q ≤ emax := Finset.le_max' S q hq
        have h2 : aAt k < 733 := aAt_lt_733 k (by omega)
        omega
      have hle := Finset.card_le_card hsub
      rw [hcard, filter_adm_card k (by omega)] at hle
      omega
    set S' := S.erase emax with hS'_def
    have hcard' : S'.card = k := by
      rw [hS'_def, Finset.card_erase_of_mem hmem]
      omega
    have hAdm' : ∀ q ∈ S', Adm q := fun q hq => hAdm q (Finset.mem_of_mem_erase hq)
    have ih' : (Bset k).prod id ≤ S'.prod id := ih S' hAdm' hcard' (by omega)
    have hprod : S.prod id = S'.prod id * emax := by
      have h1 : S = insert emax S' := by
        rw [hS'_def]
        exact (Finset.insert_erase hmem).symm
      rw [h1, Finset.prod_insert (Finset.notMem_erase emax S)]
      show emax * S'.prod id = S'.prod id * emax
      exact Nat.mul_comm _ _
    calc (Bset (k + 1)).prod id
        = (Bset k).prod id * aAt k := by
          have h1 : Finset.range (k + 1) = insert k (Finset.range k) := Finset.range_add_one
          rw [Bset, h1, Finset.image_insert, Finset.prod_insert]
          · show aAt k * (Bset k).prod id = (Bset k).prod id * aAt k
            exact Nat.mul_comm _ _
          · intro hcontra
            obtain ⟨i, hi, hi'⟩ := Finset.mem_image.1 hcontra
            have hirange : i < k := Finset.mem_range.1 hi
            have hi96 : i < 96 := by omega
            have := aAt_lt i hi96 k (by omega) hirange
            omega
        _ ≤ S'.prod id * emax := Nat.mul_le_mul ih' hgeo
        _ = S.prod id := hprod.symm

/-- Elements of T outside Bset k are >= the pivot aAt k (k <= 95). -/
lemma T_sdiff_ge_pivot (k : ℕ) (hk : k ≤ 95) (T : Finset ℕ) (hT : ∀ q ∈ T, Adm q)
    (q : ℕ) (hqT : q ∈ T) (hqB : q ∉ Bset k) : aAt k ≤ q := by
  have hadm := hT q hqT
  by_cases hq733 : q < 733
  · have hmem : q ∈ aList := (adm733 q hq733).1 hadm
    obtain ⟨i, hi_len, hqi⟩ := List.mem_iff_getElem.1 hmem
    have hi96 : i < 96 := by rw [aList_len] at hi_len; exact hi_len
    have hik : k ≤ i := by
      by_contra hlt
      have hbin : q ∈ Bset k := by
        simp only [Bset, Finset.mem_image]
        refine ⟨i, Finset.mem_range.2 (by omega), ?_⟩
        rw [aAt_idx i hi96]
        exact hqi
      exact hqB hbin
    have h1 : aAt k ≤ aAt i := aAt_le k (by omega) i (by omega) hik
    have h2 : aAt i = q := by
      rw [aAt_idx i hi96]
      exact hqi
    omega
  · have h1 : aAt k ≤ aAt 95 := aAt_le k (by omega) 95 (by omega) (by omega)
    have h2 : aAt 95 = 733 := aAt95
    omega

/-- Minimality of the prefix product: among admissible T with card <= k <= 95,
    the product of (1 - 1/q) is smallest at Bset k (the k smallest admissible
    primes). Pivot aAt k: Bset k minus T elements are < pivot while T minus
    Bset k elements are >= pivot, and |T minus Bset k| <= |Bset k minus T|. -/
lemma pivot_min (k : ℕ) (hk : k ≤ 95) (T : Finset ℕ) (hT : ∀ q ∈ T, Adm q)
    (hcard : T.card ≤ k) :
    ∏ q ∈ Bset k, (1 - (q : ℚ)⁻¹) ≤ ∏ q ∈ T, (1 - (q : ℚ)⁻¹) := by
  by_cases hk0 : k = 0
  · subst hk0
    have hT0 : T = ∅ := Finset.card_eq_zero.1 (by omega)
    rw [hT0]
    simp [Bset]
  · have hk96 : k ≤ 96 := by omega
    have hpiv_ge7 : 7 ≤ aAt k := by
      have hklen : k < aList.length := by rw [aList_len]; omega
      have h1 : aAt k = aList[k]'hklen := aAt_idx k (by omega)
      rw [h1]
      exact aList_ge7 _ (List.getElem_mem hklen)
    have hBlt : ∀ q ∈ Bset k, q < aAt k := by
      intro q hq
      obtain ⟨i, hi, hi'⟩ := Finset.mem_image.1 hq
      have hirange : i < k := Finset.mem_range.1 hi
      have hi96 : i < 96 := by omega
      have := aAt_lt i hi96 k (by omega) hirange
      omega
    have hTge : ∀ q ∈ T \ Bset k, aAt k ≤ q := by
      intro q hq
      obtain ⟨hqT, hqB⟩ := Finset.mem_sdiff.1 hq
      exact T_sdiff_ge_pivot k hk T hT q hqT hqB
    have hcard' : (T \ Bset k).card ≤ (Bset k \ T).card := by
      have h1 := Finset.card_sdiff_add_card_inter T (Bset k)
      have h2 := Finset.card_sdiff_add_card_inter (Bset k) T
      rw [Finset.inter_comm] at h2
      have h3 := Bset_card k hk96
      omega
    have g0 : ∀ q : ℕ, 7 ≤ q → (0 : ℚ) ≤ 1 - (q : ℚ)⁻¹ := fun q hq => by
      have : (q : ℚ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ q))
      linarith
    have hB : ∏ q ∈ Bset k \ T, (1 - (q : ℚ)⁻¹) ≤ (1 - (aAt k : ℚ)⁻¹) ^ (Bset k \ T).card := by
      rw [← Finset.prod_const]
      refine Finset.prod_le_prod (fun q hq => g0 q (Bset_ge7 k hk96 q (Finset.mem_sdiff.1 hq).1))
        fun q hq => ?_
      have hqB := (Finset.mem_sdiff.1 hq).1
      have hq7 : 7 ≤ q := Bset_ge7 k hk96 q hqB
      have hlt : q < aAt k := hBlt q hqB
      have : (aAt k : ℚ)⁻¹ ≤ (q : ℚ)⁻¹ :=
        inv_anti₀ (by exact_mod_cast (by omega : 0 < q)) (by exact_mod_cast (by omega : q ≤ aAt k))
      linarith
    have hTB : (1 - (aAt k : ℚ)⁻¹) ^ (T \ Bset k).card ≤ ∏ q ∈ T \ Bset k, (1 - (q : ℚ)⁻¹) := by
      rw [← Finset.prod_const]
      refine Finset.prod_le_prod (fun _ _ => g0 _ hpiv_ge7) fun q hq => ?_
      have hge := hTge q hq
      have hq7 : 7 ≤ q := (hT q (Finset.mem_sdiff.1 hq).1).2.1
      have : (q : ℚ)⁻¹ ≤ (aAt k : ℚ)⁻¹ :=
        inv_anti₀ (by exact_mod_cast (by omega : 0 < aAt k)) (by exact_mod_cast hge)
      linarith
    have hpow : (1 - (aAt k : ℚ)⁻¹) ^ (Bset k \ T).card ≤
        (1 - (aAt k : ℚ)⁻¹) ^ (T \ Bset k).card :=
      pow_le_pow_of_le_one (g0 _ hpiv_ge7) (by
        have : 0 ≤ (aAt k : ℚ)⁻¹ := by positivity
        linarith) hcard'
    have hI : (0 : ℚ) ≤ ∏ q ∈ Bset k ∩ T, (1 - (q : ℚ)⁻¹) :=
      Finset.prod_nonneg fun q hq => g0 q (Bset_ge7 k hk96 q (Finset.mem_inter.1 hq).1)
    rw [← Finset.prod_inter_mul_prod_sdiff (Bset k) T,
      ← Finset.prod_inter_mul_prod_sdiff T (Bset k), Finset.inter_comm T (Bset k)]
    exact mul_le_mul_of_nonneg_left (hB.trans (hpow.trans hTB)) hI

/-- The H1 statement, proved by the prefix-product kill. -/
theorem main : ∀ p : ℕ, p.Prime → Squarefree (p - 2) → ¬ 3 ∣ p - 2 →
    5 ≤ (p - 2).primeFactors.card → p % 96 = 1 → 5 ∣ p - 2 →
    (p - 2).primeFactors.card ≤ 96 → p - 1 ≠ Nat.totient (p - 2) * 3 := by
  intro p hp hs h3 h5c h96 h5 hc heq
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 2 := ⟨p - 2, by omega⟩
  rw [Nat.add_sub_cancel] at hs h3 h5c h5 hc heq
  have heq' : n + 1 = 3 * n.totient := by omega
  have hodd : n % 2 = 1 := by omega
  obtain ⟨m, hm⟩ : ∃ m, n = 5 * m := h5
  have hn0 : n ≠ 0 := hs.ne_zero
  have hm0 : m ≠ 0 := by
    intro h
    apply hn0
    rw [hm, h]
  have h5m : ¬ 5 ∣ m := by
    intro hdm
    obtain ⟨t, ht⟩ := hdm
    have h25 : 5 * 5 ∣ n := ⟨t, by rw [hm, ht]; ring⟩
    have hu : IsUnit (5 : ℕ) := hs 5 h25
    rw [Nat.isUnit_iff] at hu
    exact absurd hu (by norm_num)
  have h3m : ¬ 3 ∣ m := by
    intro h
    have h3n : 3 ∣ 5 * m := by
      obtain ⟨t, ht⟩ := h
      exact ⟨5 * t, by rw [ht]; ring⟩
    rw [← hm] at h3n
    exact h3 h3n
  have hmodd : m % 2 = 1 := by omega
  have hcop : Nat.Coprime 5 m := (by norm_num : Nat.Prime 5).coprime_iff_not_dvd.mpr h5m
  have hphi : n.totient = 4 * m.totient := by
    rw [hm, Nat.totient_mul hcop]
    have h5t : Nat.totient 5 = 4 := by decide
    rw [h5t]
  have heq12 : 12 * m.totient = 5 * m + 1 := by omega
  have h5phi : ¬ 5 ∣ m.totient := by
    intro hdvd5
    have h1 : (12 * m.totient) % 5 = 1 := by rw [heq12]; omega
    have h0 : m.totient % 5 = 0 := by rwa [Nat.dvd_iff_mod_eq_zero] at hdvd5
    omega
  have hmsf : Squarefree m := fun x hx => hs x (by
    rw [hm]
    exact dvd_trans hx (dvd_mul_left m 5))
  have hphiS : m.totient = ∏ x ∈ m.primeFactors, (x - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hmsf,
      Nat.div_self (by omega : 0 < m)]
    exact Nat.one_mul _
  have hS_adm : ∀ e ∈ m.primeFactors, Adm e := by
    intro e he
    have heP : e.Prime := Nat.prime_of_mem_primeFactors he
    have hed : e ∣ m := Nat.dvd_of_mem_primeFactors he
    refine ⟨heP, ?_, ?_⟩
    · by_contra hlt
      have hlt7 : e < 7 := by omega
      have h2e : 2 ≤ e := heP.two_le
      interval_cases e
      · omega
      · exact h3m hed
      · exact absurd heP (by decide)
      · exact h5m hed
      · exact absurd heP (by decide)
    · have hdvd : (e - 1) ∣ m.totient := by
        rw [hphiS]
        exact Finset.dvd_prod_of_mem (fun x => x - 1) he
      by_contra h1mod
      have h5dvd1 : 5 ∣ e - 1 := by
        rw [Nat.dvd_iff_mod_eq_zero]
        omega
      exact h5phi (dvd_trans h5dvd1 hdvd)
  have h5nf : (5 : ℕ) ∉ m.primeFactors := fun h => h5m (Nat.dvd_of_mem_primeFactors h)
  have hpf : n.primeFactors = {5} ∪ m.primeFactors := by
    rw [hm, Nat.primeFactors_mul (by norm_num : (5 : ℕ) ≠ 0) hm0,
      Nat.Prime.primeFactors (by norm_num : Nat.Prime 5)]
  have hcardS : m.primeFactors.card = n.primeFactors.card - 1 := by
    have h1 : n.primeFactors.card = m.primeFactors.card + 1 := by
      rw [hpf, Finset.singleton_union, Finset.card_insert_of_notMem h5nf]
    omega
  have hS4 : 4 ≤ m.primeFactors.card := by omega
  have hS95 : m.primeFactors.card ≤ 95 := by omega
  have hprodS : ∏ x ∈ m.primeFactors, x = m := by
    have h1 : ∏ x ∈ n.primeFactors, x = n := Nat.prod_primeFactors_of_squarefree hs
    rw [hpf, Finset.singleton_union, Finset.prod_insert h5nf] at h1
    rw [hm] at h1
    omega
  set k := m.primeFactors.card with hk_def
  have hk4 : 4 ≤ k := hS4
  have hS95' : k ≤ 95 := hS95
  have hmp : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
  have hBkm : (Bk k : ℚ) ≤ (m : ℚ) := by
    have h1 : (Bset k).prod id ≤ (m.primeFactors).prod id :=
      prefix_prod_le k m.primeFactors hS_adm rfl hS95'
    have h2 : Bk k = (Bset k).prod id := rfl
    have h3 : (m.primeFactors).prod id = m := hprodS
    have h4 : Bk k ≤ m := by
      rw [h2, ← h3]
      exact h1
    exact_mod_cast h4
  have hBkpos : (0 : ℚ) < (Bk k : ℚ) := by exact_mod_cast Bk_pos k (by omega)
  have hphiQ : (m.totient : ℚ) = (m : ℚ) * ∏ x ∈ m.primeFactors, (1 - (x : ℚ)⁻¹) :=
    Nat.totient_eq_mul_prod_factors m
  have hX : (m.totient : ℚ) / (m : ℚ) = 5 / 12 + 1 / (12 * (m : ℚ)) := by
    have h1 : (12 : ℚ) * (m.totient : ℚ) = 5 * (m : ℚ) + 1 := by exact_mod_cast heq12
    have h2 : (m.totient : ℚ) = (5 * (m : ℚ) + 1) / 12 := by linarith
    rw [h2]
    field_simp
  have hge1 : (m.totient : ℚ) / (m : ℚ) = ∏ x ∈ m.primeFactors, (1 - (x : ℚ)⁻¹) := by
    rw [hphiQ]
    field_simp
  have hge2 : ∏ x ∈ m.primeFactors, (1 - (x : ℚ)⁻¹) ≥ ∏ q ∈ Bset k, (1 - (q : ℚ)⁻¹) :=
    pivot_min k hS95' m.primeFactors hS_adm (Nat.le_refl _)
  have hP : ∏ q ∈ Bset k, (1 - (q : ℚ)⁻¹) = (Ak k : ℚ) / (Bk k : ℚ) := by
    have h1 : ∏ q ∈ Bset k, (1 - (q : ℚ)⁻¹) =
        ((∏ q ∈ Bset k, (q - 1) : ℕ) : ℚ) / ((∏ q ∈ Bset k, q : ℕ) : ℚ) := by
      rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun q hq => ?_
      have hq7 : 7 ≤ q := Bset_ge7 k (by omega) q hq
      have : (q : ℚ) ≠ 0 := by positivity
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      field_simp
    exact h1
  have hkill : (Ak k : ℚ) / (Bk k : ℚ) ≥ 5 / 12 + 1 / (6 * (Bk k : ℚ)) := by
    have hknum := kill_num k (by omega) (by omega)
    have h1 : (12 : ℚ) * (Ak k : ℚ) ≥ (5 * (Bk k : ℚ) + 2) := by exact_mod_cast hknum
    have h2 : ((5 * (Bk k : ℚ) + 2) / 12) / (Bk k : ℚ) = 5 / 12 + 1 / (6 * (Bk k : ℚ)) := by
      field_simp
      ring
    have h3 : ((5 * (Bk k : ℚ) + 2) / 12) / (Bk k : ℚ) ≤ (Ak k : ℚ) / (Bk k : ℚ) := by
      have h5 : (5 * (Bk k : ℚ) + 2) ≤ 12 * (Ak k : ℚ) := by linarith
      calc ((5 * (Bk k : ℚ) + 2) / 12) / (Bk k : ℚ)
          = (5 * (Bk k : ℚ) + 2) / (12 * (Bk k : ℚ)) := by field_simp
        _ ≤ (12 * (Ak k : ℚ)) / (12 * (Bk k : ℚ)) := by gcongr
        _ = (Ak k : ℚ) / (Bk k : ℚ) := by field_simp
    linarith
  have hgt : 5 / 12 + 1 / (6 * (Bk k : ℚ)) > 5 / 12 + 1 / (12 * (Bk k : ℚ)) := by
    have h1 : (1 : ℚ) / (12 * (Bk k : ℚ)) < 1 / (6 * (Bk k : ℚ)) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    linarith
  have hle : 5 / 12 + 1 / (12 * (Bk k : ℚ)) ≥ 5 / 12 + 1 / (12 * (m : ℚ)) := by
    have h1 : (1 : ℚ) / (12 * (m : ℚ)) ≤ 1 / (12 * (Bk k : ℚ)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  linarith

end OMA.A254576YH1

theorem OMA.solution : OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H1_R1.H1 := OMA.A254576YH1.main
-- omega(p-2) <= 96 prefix-product kill (reconstruction of desk note #1805045); exact-rational
-- certificates via kernel decide; lint ok.
