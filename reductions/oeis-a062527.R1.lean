import OMAStatements.S_oeis_a062527

namespace OMA.R_oeis_a062527_R1

open OMA.S_oeis_a062527 Finset

/-- The interior column bound, restricted to values with no dominant prime-power
component. The cutoff is in the range of the interior theorem of Matomäki,
Radziwiłł, Shao, Tao and Teräväinen. -/
def H1 : Prop := ∃ A : ℕ, ∀ m ≥ 2,
  (∀ p : ℕ, p.Prime → (p^m.factorization p)^2 < m) →
  ∀ s : Finset ℕ, (∀ k ∈ s, 5 ≤ k ∧ ∃ n : ℕ, 2*k ≤ n ∧ n.choose k = m ∧
    Real.exp (Real.log (n : ℝ) ^ ((3:ℝ)/4)) ≤ k) → s.card ≤ A

/-- The near-edge column bound on the same restricted family. -/
def H2 : Prop := ∃ B : ℕ, ∀ m ≥ 2,
  (∀ p : ℕ, p.Prime → (p^m.factorization p)^2 < m) →
  ∀ s : Finset ℕ, (∀ k ∈ s, 5 ≤ k ∧ ∃ n : ℕ, 2*k ≤ n ∧ n.choose k = m ∧
    (k : ℝ) < Real.exp (Real.log (n : ℝ) ^ ((3:ℝ)/4))) → s.card ≤ B

lemma row_monotone {n i k : ℕ} (hi : i ≤ k) (hk : k ≤ n/2) : n.choose i ≤ n.choose k := by
  induction hi with
  | refl => exact le_rfl
  | step h ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

lemma folded {n k m : ℕ} (hk : k ≤ n) (hm : 2 ≤ m) (eq : n.choose k = m) :
    1 ≤ min k (n-k) ∧ 2*min k (n-k) ≤ n ∧ n.choose (min k (n-k)) = m ∧ n ≤ m := by
  have pos : 1 ≤ k := by
    by_contra! h
    rw [show k=0 by omega, Nat.choose_zero_right] at eq
    omega
  have lt : k < n := by
    by_contra! h
    rw [show k=n by omega, Nat.choose_self] at eq
    omega
  have he : n.choose (min k (n-k)) = m := by
    rcases le_total k (n-k) with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h, Nat.choose_symm hk]
  have lo : 1 ≤ min k (n-k) := by omega
  have hi : 2*min k (n-k) ≤ n := by omega
  have bound := row_monotone (n:=n) lo (by omega)
  rw [Nat.choose_one_right, he] at bound
  exact ⟨lo, hi, he, bound⟩

lemma increasing_row {n r k : ℕ} (hk : 0 < k) (hn : k ≤ n) (hr : n < r) :
    n.choose k < r.choose k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  apply lt_of_lt_of_le _ (Nat.choose_le_choose (j+1) hr)
  rw [Nat.choose_succ_succ]
  have := Nat.choose_pos (show j ≤ n by omega)
  omega

lemma unique_row {n r k : ℕ} (hk : 0 < k) (hn : k ≤ n) (hr : k ≤ r)
    (eq : n.choose k = r.choose k) : n=r := by
  rcases lt_trichotomy n r with h | h | h
  · exact ((increasing_row hk hn h).ne eq).elim
  · exact h
  · exact ((increasing_row hk hr h).ne eq.symm).elim

lemma cubic_bound {n : ℕ} (hn : 10 ≤ n) : n^2 < n.choose 3 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hn
  have e := Nat.descFactorial_eq_factorial_mul_choose (10+a) 3
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one] at e
  rw [show 10+a-2 = 8+a by omega, show 10+a-1 = 9+a by omega] at e
  norm_num at e
  nlinarith [Nat.zero_le (a^2), Nat.zero_le (a^3)]

/-- Each full prime-power component of a binomial coefficient is at most its
row index. Beyond the four outer columns, its square is already too small. -/
lemma components_small {n k : ℕ} (hk : 5 ≤ k) (hn : 2*k ≤ n) (p : ℕ) :
    (p^(n.choose k).factorization p)^2 < n.choose k := by
  have h := Nat.pow_factorization_choose_le (p:=p) (k:=k) (by omega : 0<n)
  exact (Nat.pow_le_pow_left h 2).trans_lt ((cubic_bound (by omega : 10 ≤ n)).trans_le
    (row_monotone (by omega : 3 ≤ k) (by omega)))

/-- Two reflected entries account for each occupied left-half column at most. -/
lemma count_by_columns {m : ℕ} (hm : 2 ≤ m) (F : Finset ℕ)
    (cover : ∀ n k : ℕ, 1 ≤ k → 2*k ≤ n → n.choose k = m → k ∈ F) :
    pascalMultiplicity m ≤ 2*F.card := by
  classical
  let s := ((range (m+1)) ×ˢ (range (m+1))).filter
    (fun z : ℕ × ℕ => z.2 ≤ z.1 ∧ z.1.choose z.2 = m)
  have rep : {z : ℕ × ℕ | z.2 ≤ z.1 ∧ z.1.choose z.2 = m} = (s : Set (ℕ × ℕ)) := by
    ext z
    simp only [s, Set.mem_ofPred_eq, mem_coe, mem_filter, mem_product, mem_range]
    constructor
    · rintro ⟨hk,he⟩
      have := (folded hk hm he).2.2.2
      exact ⟨⟨by omega, by omega⟩, hk, he⟩
    · exact And.right
  rw [pascalMultiplicity, rep, Set.ncard_coe_finset]
  let f (z : ℕ × ℕ) := (min z.2 (z.1-z.2), decide (z.2 ≤ z.1-z.2))
  have h := card_le_card_of_injOn (s:=s) (t:=F ×ˢ (univ : Finset Bool)) f (by
    intro z hz
    obtain ⟨hk,he⟩ := (mem_filter.mp hz).2
    obtain ⟨lo,hi,eq,_⟩ := folded hk hm he
    exact mem_product.mpr ⟨cover _ _ lo hi eq, mem_univ _⟩) (by
    rintro ⟨n,k⟩ hz ⟨r,j⟩ hw same
    obtain ⟨hk,he⟩ := (mem_filter.mp hz).2
    obtain ⟨hj,hv⟩ := (mem_filter.mp hw).2
    change k ≤ n at hk
    change n.choose k = m at he
    change j ≤ r at hj
    change r.choose j = m at hv
    obtain ⟨lo,hi,eq,_⟩ := folded hk hm he
    obtain ⟨_,hi',eq',_⟩ := folded hj hm hv
    have depth : min k (n-k) = min j (r-j) := congrArg Prod.fst same
    have side : decide (k ≤ n-k) = decide (j ≤ r-j) := congrArg Prod.snd same
    rw [← depth] at eq' hi'
    have nr := unique_row lo (by omega) (by omega) (eq.trans eq'.symm)
    subst r
    have iffSide : k ≤ n-k ↔ j ≤ n-j := by simpa using side
    have : k=j := by omega
    subst j
    rfl)
  simpa [Nat.mul_comm] using h

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a062527.main := by
  classical
  rintro ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨2*(4+A+B), fun m hm => ?_⟩
  let initial := Icc 1 4
  have size : initial.card=4 := by decide
  by_cases bal : ∀ p : ℕ, p.Prime → (p^m.factorization p)^2 < m
  · let inner := (range (m+1)).filter (fun k => 5 ≤ k ∧ ∃ n : ℕ, 2*k ≤ n ∧ n.choose k=m ∧
        Real.exp (Real.log (n:ℝ)^((3:ℝ)/4)) ≤ k)
    let outer := (range (m+1)).filter (fun k => 5 ≤ k ∧ ∃ n : ℕ, 2*k ≤ n ∧ n.choose k=m ∧
        (k:ℝ) < Real.exp (Real.log (n:ℝ)^((3:ℝ)/4)))
    have hi := ha m hm bal inner (fun k hk => (mem_filter.mp hk).2)
    have ho := hb m hm bal outer (fun k hk => (mem_filter.mp hk).2)
    have h := count_by_columns hm ((initial ∪ inner) ∪ outer) (by
      intro n k lo half eq
      by_cases early : k≤4
      · exact mem_union_left _ (mem_union_left _ (mem_Icc.mpr ⟨lo, early⟩))
      have row := (folded (by omega : k ≤ n) hm eq).2.2.2
      have mem : k ∈ range (m+1) := mem_range.mpr (by omega)
      by_cases deep : Real.exp (Real.log (n:ℝ)^((3:ℝ)/4)) ≤ k
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem, by omega, n, half, eq, deep⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨mem, by omega, n, half, eq, lt_of_not_ge deep⟩))
    have u := card_union_le initial inner
    have v := card_union_le (initial ∪ inner) outer
    omega
  · have h := count_by_columns hm initial (by
      intro n k lo half eq
      apply mem_Icc.mpr
      refine ⟨lo, ?_⟩
      by_contra! hk
      exact bal (fun p _ => eq ▸ components_small hk half p))
    omega

end OMA.R_oeis_a062527_R1
