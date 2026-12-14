import OMAStatements.S_oeis_a285331

-- Credit: @Aranduil
namespace OMA.R_oeis_a285331_R1

open OMA.S_oeis_a285331

/-- All indices receive positive, pairwise distinct values. -/
def H1 : Prop := (∀ k, 0 < A285332 k) ∧ Function.Injective A285332

/-- Only squarefree values without a smaller valid left parent require a reachability proof. -/
def H2 : Prop :=
  ∀ m : ℕ, 2 < m → Squarefree m →
    (¬ ∃ n : ℕ, 1 < n ∧ n < m ∧ A019565 n = m) → m ∈ Set.range A285332

theorem successor_spec {n : ℕ} (hn : 1 < n) :
    n < A065642 n ∧ (A065642 n).primeFactors = n.primeFactors ∧
      ∀ m : ℕ, n < m → m.primeFactors = n.primeFactors → A065642 n ≤ m := by
  let s : Set ℕ := {m | n < m ∧ m.primeFactors = n.primeFactors}
  have hs : s.Nonempty := ⟨n ^ 2, by nlinarith, Nat.primeFactors_pow n (by decide : 2 ≠ 0)⟩
  have hmin := Nat.sInf_mem hs
  change n < sInf s ∧ (sInf s).primeFactors = n.primeFactors at hmin
  simp only [A065642, if_neg (by omega : n ≠ 1)]
  exact ⟨hmin.1, hmin.2, fun _ h h' ↦ Nat.sInf_le (s := s) ⟨h, h'⟩⟩

theorem tree_rec {n : ℕ} (hn : 2 ≤ n) :
    A285332 n = if n % 2 = 0 then A019565 (A285332 (n / 2))
      else A065642 (A285332 (n / 2)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [A285332]

private theorem prime_product_squarefree (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    Squarefree (∏ p ∈ s, p) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    apply Nat.coprime_iff_isRelPrime.mp
    exact (Nat.coprime_primes (hs p hp) (hs q hq)).mpr hpq
  · exact fun p hp ↦ (hs p hp).squarefree

/-- Every nonsquarefree m > 2 has a strictly smaller right parent in its radical class. -/
private theorem right_parent {m : ℕ} (hm : 2 < m) (hs : ¬ Squarefree m) :
    ∃ n : ℕ, 1 < n ∧ n < m ∧ A065642 n = m := by
  classical
  let r := ∏ p ∈ m.primeFactors, p
  have hrsq : Squarefree r := prime_product_squarefree _ fun _ hp ↦ Nat.prime_of_mem_primeFactors hp
  have hrpf : r.primeFactors = m.primeFactors := Nat.primeFactors_prod_primeFactors m
  have hrle : r ≤ m := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m)
  have hrlt : r < m := lt_of_le_of_ne hrle (fun e ↦ hs (e ▸ hrsq))
  have hr1 : 1 < r := by
    by_contra! h
    have hr : r = 1 := by have := hrsq.ne_zero; omega
    rw [hr, Nat.primeFactors_one] at hrpf
    have := Nat.primeFactors_eq_empty.mp hrpf.symm
    omega
  let candidates := (Finset.range m).filter fun n : ℕ ↦ 1 < n ∧ n.primeFactors = m.primeFactors
  have hrmem : r ∈ candidates := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrlt, hr1, hrpf⟩
  let n := candidates.max' ⟨r, hrmem⟩
  have hn := Finset.mem_filter.mp (candidates.max'_mem ⟨r, hrmem⟩)
  have hnm : n < m := Finset.mem_range.mp hn.1
  obtain ⟨hinc, hpf, hmin⟩ := successor_spec hn.2.1
  refine ⟨n, hn.2.1, hnm, le_antisymm (hmin m hnm hn.2.2.symm) ?_⟩
  by_contra! hlt
  have hmemb : A065642 n ∈ candidates :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, lt_trans hn.2.1 hinc, hpf.trans hn.2.2⟩
  exact hinc.not_ge (candidates.le_max' _ hmemb)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a285331.main := by
  rintro ⟨hpos, hinj⟩ hex
  refine ⟨fun n _ ↦ hpos n, hinj.injOn, ?_⟩
  intro m hm
  change 0 < m at hm
  suffices h : m ∈ Set.range A285332 by
    obtain ⟨k, hk⟩ := h
    exact ⟨k, Set.mem_univ _, hk⟩
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hzero : A285332 0 = 1 := by rw [A285332]
    have hone : A285332 1 = 2 := by rw [A285332]
    by_cases hsmall : m ≤ 2
    · rcases (by omega : m = 1 ∨ m = 2) with rfl | rfl
      · exact ⟨0, hzero⟩
      · exact ⟨1, hone⟩
    have grow (n : ℕ) (hn : 1 < n) (hnm : n < m) :
        A019565 n ∈ Set.range A285332 ∧ A065642 n ∈ Set.range A285332 := by
      obtain ⟨k, hk⟩ := ih n hnm (by omega)
      have hkpos : 0 < k := by
        by_contra! hc
        have : k = 0 := by omega
        simpa [this, hzero] using hk.trans_gt hn
      constructor
      · refine ⟨2 * k, ?_⟩
        rw [tree_rec (by omega)]
        simp [hk]
      · refine ⟨2 * k + 1, ?_⟩
        rw [tree_rec (by omega)]
        simp [show (2 * k + 1) / 2 = k by omega, hk]
    by_cases hs : Squarefree m
    · by_cases hp : ∃ n : ℕ, 1 < n ∧ n < m ∧ A019565 n = m
      · obtain ⟨n, hn, hnm, rfl⟩ := hp
        exact (grow n hn hnm).1
      · exact hex m (by omega) hs hp
    · obtain ⟨n, hn, hnm, eq⟩ := right_parent (by omega : 2 < m) hs
      exact eq ▸ (grow n hn hnm).2

end OMA.R_oeis_a285331_R1
