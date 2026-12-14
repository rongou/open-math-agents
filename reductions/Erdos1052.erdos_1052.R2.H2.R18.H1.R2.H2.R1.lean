import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R18_H1_R2

/-! A bounded rank and a bound on the active Mersenne vertices control the number of non-Mersenne vertices by induction on rank. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H1_R2_H2_R1

/-- Bound the Mersenne vertices used as odd divisors of support shifts. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (¬ ∃ C : ℕ, (7 * 43 * 601 * 1201).Coprime C ∧ (c = 7^3 * C ∨ c = 7^4 * C)) →
    ∃ M : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1 + q^b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
        (S.filter (fun r => (1+r).primeFactors.erase 2 = ∅ ∧ ∃ p ∈ S, r ∣ 1+p)).card ≤ M

/-- The odd-divisor graph on a balanced support has uniformly bounded depth. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (¬ ∃ C : ℕ, (7 * 43 * 601 * 1201).Coprime C ∧ (c = 7^3 * C ∨ c = 7^4 * C)) →
    ∃ L : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1 + q^b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
        ∃ rank : ℕ → Fin (L+1), ∀ p ∈ S, ∀ r ∈ S, r ≠ 2 → r ∣ 1+p → rank r < rank p

/-- Each occurrence of r in a shift consumes one copy on the right.
The squarefree support contributes at most one copy beyond the fixed core. -/
lemma shift_capacity {c a u r : ℕ} {S : Finset ℕ} (hc : c ≠ 0)
    (hr : r.Prime) (hr2 : r ≠ 2) (hp : ∀ p ∈ S, p.Prime)
    (bal : u*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*∏ p ∈ S, p) :
    (S.filter (fun p => r ∣ 1+p)).card ≤ c.factorization r + 1 := by
  classical
  have nz := Finset.prod_ne_zero_iff.mpr (fun p h => (hp p h).ne_zero)
  have nzs : ∀ p ∈ S, 1+p ≠ 0 := by omega
  have supply := (Nat.factorization_le_iff_dvd (Finset.prod_ne_zero_iff.mpr nzs)
    (Nat.mul_ne_zero (Nat.mul_ne_zero (by decide) (Nat.mul_ne_zero (by positivity) hc)) nz)).mpr
    (bal ▸ dvd_mul_left (∏ p ∈ S, (1+p)) u) r
  have hz := Nat.factorization_eq_zero_of_not_dvd
    (show ¬r ∣ 2 from fun hd => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd))
  have hpow : ((2:ℕ)^a).factorization r = 0 := by
    rw [Nat.factorization_pow, Finsupp.smul_apply, hz, smul_zero]
  rw [Nat.factorization_prod_apply nzs, Nat.factorization_mul (by positivity) nz,
    Finsupp.add_apply, Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
    Nat.factorization_mul (by positivity) hc, Finsupp.add_apply, hz, hpow,
    Nat.factorization_prod_apply (fun p h => (hp p h).ne_zero)] at supply
  have simple : (∑ p ∈ S, p.factorization r) ≤ 1 := by
    calc
      _ = ∑ p ∈ S, (if p = r then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro p h
        simp [(hp p h).factorization, Finsupp.single_apply]
      _ ≤ 1 := by by_cases h : r ∈ S <;> simp [h]
  have count : (S.filter (fun p => r ∣ 1+p)).card ≤ ∑ p ∈ S, (1+p).factorization r := by
    rw [Finset.card_filter]
    apply Finset.sum_le_sum
    intro p h
    split_ifs with hd
    · exact hr.factorization_pos_of_dvd (by omega) hd
    · omega
  omega


theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H1_R2.H2 := by
  classical
  intro anchors depth c odd pow exc
  obtain ⟨M, hm⟩ := anchors c odd pow exc
  obtain ⟨L, hl⟩ := depth c odd pow exc
  let C := c.primeFactors.erase 2
  let K := ∑ r ∈ c.primeFactors, c.factorization r
  let B : ℕ → ℕ := Nat.rec 0 (fun _ prev => (C.card + M + prev) * (K+1))
  refine ⟨∅, B (L+1), by simp, ?_⟩
  intro a S b u ha hs sub hp bal
  obtain ⟨rank, hrank⟩ := hl a S ha hs sub hp bal
  let A := S.filter (fun r => (1+r).primeFactors.erase 2 = ∅ ∧ ∃ p ∈ S, r ∣ 1+p)
  have hA : A.card ≤ M := hm a S ha hs sub hp bal
  let T := fun n : ℕ => S.filter (fun p => (1+p).primeFactors.erase 2 ≠ ∅ ∧ (rank p).val < n)
  let F := fun r : ℕ => S.filter (fun p => r ∣ 1+p)
  have hbound : ∀ n, (T n).card ≤ B n := by
    intro n
    induction n with
    | zero => simp [T,B]
    | succ n ih =>
      let D := C ∪ A ∪ T n
      have cover : T (n+1) ⊆ D.biUnion F := by
        intro p h
        obtain ⟨ps, pne, small⟩ := Finset.mem_filter.mp h
        obtain ⟨r, hr⟩ := Finset.nonempty_iff_ne_empty.mpr pne
        obtain ⟨r2, rf⟩ := Finset.mem_erase.mp hr
        have prime := Nat.prime_of_mem_primeFactors rf
        have dvd := Nat.dvd_of_mem_primeFactors rf
        refine Finset.mem_biUnion.mpr ⟨r, ?_, Finset.mem_filter.mpr ⟨ps,dvd⟩⟩
        by_cases rc : r ∣ c
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_erase.mpr ⟨r2,Nat.mem_primeFactors.mpr ⟨prime,rc,odd.pos.ne'⟩⟩))
        have rs : r ∈ S := by
          have div := dvd.trans (Finset.dvd_prod_of_mem (fun t : ℕ => 1+t) ps)
          have rhs := div.trans (dvd_mul_left (∏ t ∈ S, (1+t)) u)
          rw [bal] at rhs
          have no : ¬ r ∣ 2 := fun e => r2 ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp e)
          rcases prime.dvd_mul.mp rhs with left | right
          · rcases prime.dvd_mul.mp left with e | e
            · exact (no e).elim
            rcases prime.dvd_mul.mp e with e | e
            · exact (no (prime.dvd_of_dvd_pow e)).elim
            exact (rc e).elim
          obtain ⟨q,hq,dq⟩ := (prime.prime.dvd_finsetProd_iff id).mp right
          exact ((Nat.prime_dvd_prime_iff_eq prime (hp q hq).1).mp dq).symm ▸ hq
        by_cases mer : (1+r).primeFactors.erase 2 = ∅
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨rs,mer,p,ps,dvd⟩))
        have lt : (rank r).val < (rank p).val := hrank p ps r rs r2 dvd
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨rs,mer,by omega⟩)
      have cap (r : ℕ) (hr : r ∈ D) : (F r).card ≤ K+1 := by
        have good (r) (rs : r ∈ S) : Nat.Prime r ∧ r ≠ 2 :=
          ⟨(hp r rs).1, by have := (Finset.mem_Icc.mp (sub rs)).1; omega⟩
        have rg : Nat.Prime r ∧ r ≠ 2 := by
          rcases Finset.mem_union.mp hr with h | h
          · rcases Finset.mem_union.mp h with h | h
            · exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp h).2,(Finset.mem_erase.mp h).1⟩
            exact good r (Finset.mem_filter.mp h).1
          exact good r (Finset.mem_filter.mp h).1
        have v : c.factorization r ≤ K := by
          by_cases h : r ∈ c.primeFactors
          · exact Finset.single_le_sum (f := fun t => c.factorization t) (by simp) h
          have hz : r ∉ c.factorization.support := by simpa using h
          simp [Finsupp.notMem_support_iff.mp hz]
        exact (shift_capacity odd.pos.ne' rg.1 rg.2 (fun p h => (hp p h).1) bal).trans (by omega)
      have size : D.card ≤ C.card + M + B n := by
        have := Finset.card_union_le (C ∪ A) (T n)
        have := Finset.card_union_le C A
        dsimp [D]
        omega
      calc
        _ ≤ (D.biUnion F).card := Finset.card_le_card cover
        _ ≤ ∑ r ∈ D, (F r).card := Finset.card_biUnion_le
        _ ≤ ∑ _r ∈ D, (K+1) := Finset.sum_le_sum cap
        _ = D.card * (K+1) := by simp
        _ ≤ B (n+1) := Nat.mul_le_mul_right _ size
  apply (Finset.card_le_card _).trans (hbound (L+1))
  intro p h
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2.1,(rank p).isLt⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H1_R2_H2_R1
