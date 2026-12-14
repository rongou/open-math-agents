import OMAReductions.R_oeis_a397340_R1
open OMA.S_oeis_a397340
namespace GreedyExtension

/-- All tests on a proposed next term that are visible in the finite prefix. -/
def Available (a : ℕ → ℕ) (n z : ℕ) : Prop :=
  Squarefree z ∧ 1 < z ∧ ¬ z.Prime ∧ (∀ i < n, a i ≠ z) ∧
  ∀ i, n = i+1 → ∀ p : ℕ, p.Prime → p ∣ a i →
    ((i ≠ 0 ∧ p ∣ a (i-1)) ↔ ¬p ∣ z)


theorem valid_available {a : ℕ → ℕ} (h : Valid a) (n : ℕ) : Available a n (a n) := by
  refine ⟨(h.2.1 n).1, (h.2.1 n).2.1, (h.2.1 n).2.2, ?_, ?_⟩
  · intro i hi he
    exact (Nat.ne_of_lt hi) (h.1 he)
  · rintro i rfl p hp hpi
    exact h.2.2 p hp i hpi


theorem fresh_available (a : ℕ → ℕ) (n : ℕ) (ha : ∀ i < n, 0 < a i) :
    ∃ z, Available a n z := by
  classical
  cases n with
  | zero =>
    refine ⟨6, ?_⟩
    have h₆ : Squarefree (6 : ℕ) := by
      change Squarefree (2*3 : ℕ)
      rw [Nat.squarefree_mul (by decide : Nat.Coprime 2 3)]
      exact ⟨Nat.prime_two.prime.irreducible.squarefree, Nat.prime_three.prime.irreducible.squarefree⟩
    norm_num [Available, h₆]
  | succ i =>
    let S := (a i).primeFactors.filter (fun p => ¬(i ≠ 0 ∧ p ∣ a (i-1)))
    let M := (Finset.range (i+1)).sup a
    obtain ⟨p,hpB,hp⟩ := Nat.exists_infinite_primes (M+1)
    obtain ⟨q,hqB,hq⟩ := Nat.exists_infinite_primes (p+1)
    let T := insert p (insert q S)
    have hbound {j} (hj : j < i+1) : a j < p := by
      have hh : a j ≤ M := Finset.le_sup (Finset.mem_range.mpr hj)
      omega
    have hTi : ∀ r ∈ T, Nat.Prime r := by
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact hp
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact hq
      exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1
    let z := ∏ t ∈ T, t
    have hs : Squarefree z := by
      apply Finset.squarefree_prod_of_pairwise_isCoprime
      · intro t ht u hu hne
        apply Nat.coprime_iff_isRelPrime.mp
        apply (hTi _ ht).coprime_iff_not_dvd.mpr
        exact fun hd => hne ((hTi _ hu).dvd_iff_eq (hTi _ ht).ne_one |>.mp hd).symm
      · intro t ht
        exact (hTi _ ht).prime.irreducible.squarefree
    have hpd : p ∣ z := Finset.dvd_prod_of_mem id (by simp [T])
    have hqd : q ∣ z := Finset.dvd_prod_of_mem id (by simp [T])
    have hqz := Nat.le_of_dvd (Nat.pos_of_ne_zero hs.ne_zero) hqd
    have hcomp : ¬z.Prime := by
      intro h
      have hzp := (h.dvd_iff_eq hp.ne_one).mp hpd
      omega
    refine ⟨z, hs, by have := hp.one_lt; omega, hcomp, ?_, ?_⟩
    · intro j hj
      have := hbound hj
      omega
    · rintro j hej r hr hd
      obtain rfl : i = j := by omega
      have hri := Nat.le_of_dvd (ha i (by omega)) hd
      have hbi := hbound (j := i) (by omega)
      have hrp : r ≠ p := by omega
      have hrq : r ≠ q := by omega
      have hzd : (r ∣ z) ↔ ¬(i ≠ 0 ∧ r ∣ a (i-1)) := by
        have hmem : r ∈ z.primeFactors ↔ r ∣ z := by
          simp [Nat.mem_primeFactors_of_ne_zero hs.ne_zero, hr]
        rw [← hmem, show z.primeFactors = T from Nat.primeFactors_prod hTi]
        simp [T, S, hrp, hrq, Nat.mem_primeFactors_of_ne_zero (show a i ≠ 0 from (ha i (by omega)).ne'), hr, hd]
      tauto

theorem available_congr {a b : ℕ → ℕ} {n z : ℕ} (he : ∀ i < n, a i = b i) :
    Available a n z ↔ Available b n z := by
  unfold Available
  have hh : (∀ i < n, a i ≠ z) ↔ (∀ i < n, b i ≠ z) := by
    constructor <;> intro H i hi
    · simpa only [← he i hi] using H i hi
    · simpa only [he i hi] using H i hi
  rw [hh]
  congr! 5 with j
  by_cases hj : n = j+1
  · rw [he j (by omega), he (j-1) (by omega)]
  · simp [hj]

theorem valid_of_available {a : ℕ → ℕ} (ha : ∀ n, Available a n (a n)) : Valid a := by
  refine ⟨?_, fun n => ⟨(ha n).1, (ha n).2.1, (ha n).2.2.1⟩, ?_⟩
  · intro j k he
    by_contra hb
    rcases lt_or_gt_of_ne hb with h | h
    · exact (ha k).2.2.2.1 j h he
    · exact (ha j).2.2.2.1 k h he.symm
  · intro p hp n hd
    exact (ha (n+1)).2.2.2.2 n rfl p hp hd

theorem finite_extension : OMA.R_oeis_a397340_R1.H1 := by
  classical
  intro a ha n z hz
  let next := fun (i : ℕ) (u : ℕ → ℕ) =>
    if i < n then a i else if i = n then z else
      if h : ∃ v, Available u i v then h.choose else 1
  let step := fun (i : ℕ) (prev : ∀ j < i, ℕ) =>
    next i (fun j => if hj : j < i then prev j hj else 1)
  let b := fun i => Nat.strongRecOn (motive := fun _ => ℕ) i step
  have hb (i : ℕ) : b i = next i (fun j => if j < i then b j else 1) := by
    exact Nat.strongRecOn_eq step i
  have hprefix (i : ℕ) (hi : i < n) : b i = a i := by
    rw [hb]; simp [next, hi]
  have hcenter : b n = z := by rw [hb]; simp [next]
  refine ⟨b, valid_of_available ?_, hprefix, hcenter⟩
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hlt : i < n
    · rw [hprefix i hlt]
      exact (available_congr (fun j hj => hprefix j (by omega))).mpr (valid_available ha i)
    by_cases he : i = n
    · subst i
      rw [hcenter]
      exact (available_congr hprefix).mpr hz
    let u := fun j => if j < i then b j else 1
    have hu : ∀ j < i, u j = b j := by intro j hj; simp [u, hj]
    obtain ⟨v,hv⟩ := fresh_available u i (by
      intro j hj
      rw [hu j hj]
      exact lt_trans Nat.zero_lt_one (ih j hj).2.1)
    have hex : ∃ v, Available u i v := ⟨v,hv⟩
    have hchosen : b i = hex.choose := by
      rw [hb]
      change next i u = _
      simp [next, hlt, he, hex]
    rw [hchosen]
    exact (available_congr hu).mp hex.choose_spec


end GreedyExtension

theorem OMA.solution : OMA.R_oeis_a397340_R1.H1 := GreedyExtension.finite_extension

