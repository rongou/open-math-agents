import OMAStatements.S_oeis_a206246

namespace OMA.R_oeis_a206246_R1

/-- Lower bound for the population left by sieving up to half the argument. -/
def H1 : Prop := ∀ B : ℕ, ∃ N > B,
  N / (10 * Nat.log 2 N) ≤ ((Finset.Ico N (2*N)).filter
    (fun n => n < 2 * (n^2+1).minFac)).card

/-- Upper bound for balanced products of two primes one above a square. -/
def H2 : Prop := ∃ T : ℕ, ∀ N ≥ T,
  (Set.ncard {n : ℕ | n ∈ Finset.Ico N (2*N) ∧
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n < 2*q ∧ q ≤ n ∧ n < r ∧
      r ≤ 2*n+1 ∧ n^2+1 = q*r}) < N / (10 * Nat.log 2 N)

-- uses note #588349
theorem infinite_iff_quadratic_primes :
    ({k : ℕ | ∃ p : ℕ, p.Prime ∧ p ∣ k ^ 2 + 1 ∧
      (∀ q : ℕ, q.Prime → q ∣ k ^ 2 + 1 → q ≤ p) ∧
      ((p : ℤ) - (k : ℤ)) ^ 2 + 1 = (p : ℤ)}).Infinite ↔
      ({r : ℕ | (r ^ 2 + 1).Prime}).Infinite := by
  constructor
  · intro h
    apply Set.infinite_of_forall_exists_gt
    intro B
    obtain ⟨k, hk, hlarge⟩ := h.exists_gt (B ^ 2 + B + 1)
    obtain ⟨p, hPrime, _, _, hEq⟩ := hk
    let r := ((p : ℤ) - (k : ℤ)).natAbs
    have hAbs : Int.natAbs ((p : ℤ) - (k : ℤ)) ^ 2 + 1 = p := by
      have he : ((Int.natAbs ((p : ℤ) - (k : ℤ)) : ℕ) : ℤ) ^ 2 + 1 = (p : ℤ) := by
        by_cases hz : 0 ≤ (p : ℤ) - (k : ℤ)
        · rwa [Int.natAbs_of_nonneg hz]
        · have hneg : 0 ≤ -((p : ℤ) - (k : ℤ)) := by omega
          rw [← Int.natAbs_neg ((p : ℤ) - (k : ℤ)), Int.natAbs_of_nonneg hneg]
          simpa only [neg_sq] using hEq
      exact_mod_cast he
    have hPr : (r ^ 2 + 1).Prime := by change (Int.natAbs _ ^ 2 + 1).Prime; rwa [hAbs]
    refine ⟨r, hPr, ?_⟩
    by_contra! hsmall
    have hrp : r ^ 2 + 1 = p := hAbs
    have hpBound : p ≤ B ^ 2 + 1 := by
      rw [← hrp]
      gcongr
    have hkr : (k : ℤ) - (p : ℤ) ≤ (r : ℤ) := by
      have habs : ((k : ℤ) - (p : ℤ)).natAbs = r := by
        rw [show (k : ℤ) - (p : ℤ) = -((p : ℤ) - (k : ℤ)) by ring, Int.natAbs_neg]
      have h : (k : ℤ) - (p : ℤ) ≤ (((k : ℤ) - (p : ℤ)).natAbs : ℤ) := Int.le_natAbs
      simpa only [habs] using h
    omega
  · intro h
    apply Set.infinite_of_forall_exists_gt
    intro B
    obtain ⟨r, hr, hLarge⟩ := h.exists_gt (B + 1)
    have hrpos : 0 < r := by omega
    let s := r - 1
    have hsr : s + 1 = r := by dsimp [s]; omega
    let p := r ^ 2 + 1
    let k := s ^ 2 + s + 1
    have hPr : p.Prime := hr
    have hfactor : k ^ 2 + 1 = p * (s ^ 2 + 1) := by
      dsimp [k, p]
      rw [← hsr]
      ring
    refine ⟨k, ⟨p, hPr, ?_, ?_, ?_⟩, ?_⟩
    · rw [hfactor]
      exact dvd_mul_right p _
    · intro q hq hqDiv
      rw [hfactor] at hqDiv
      rcases hq.dvd_mul.mp hqDiv with hqp | hqs
      · exact Nat.le_of_dvd hPr.pos hqp
      · have hl := Nat.le_of_dvd (Nat.zero_lt_succ (s ^ 2)) hqs
        have hsp : s ^ 2 + 1 ≤ p := by dsimp [p]; rw [← hsr]; nlinarith
        exact hl.trans hsp
    · dsimp [p, k]
      rw [← hsr]
      push_cast
      ring
    · dsimp [k, s]
      omega

/-- A sifted composite factors across the square root. Its cofactor is
prime because three surviving factors have product greater than n²+1. -/
lemma balanced {n : ℕ} (hn : 10 ≤ n) (rough : n < 2*(n^2+1).minFac)
    (no : ¬ (n^2+1).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n < 2*q ∧ q ≤ n ∧ n < r ∧
      r ≤ 2*n+1 ∧ n^2+1=q*r := by
  let q := (n^2+1).minFac
  have hp : q.Prime := Nat.minFac_prime (by nlinarith)
  have hq : n < 2*q := rough
  obtain ⟨r,hr⟩ := Nat.minFac_dvd (n^2+1)
  change n^2+1=q*r at hr
  have sq : q^2 ≤ n^2+1 := Nat.minFac_sq_le_self (by positivity) no
  have qn : q ≤ n := by
    by_contra! h
    nlinarith [Nat.pow_le_pow_left (show n+1 ≤ q by omega) 2]
  have nr : n < r := by
    by_contra! h
    nlinarith [Nat.mul_le_mul qn h]
  have rmax : r ≤ 2*n+1 := by
    by_contra! h
    nlinarith [Nat.mul_le_mul (show 2*n+2 ≤ r by omega) (show n+1 ≤ 2*q by omega)]
  refine ⟨q,r,hp,?_,hq,qn,nr,rmax,hr⟩
  by_contra non
  have p := Nat.minFac_prime (show r ≠ 1 by omega)
  have div : r.minFac ∣ n^2+1 := hr ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd r) q
  have le : q ≤ r.minFac := Nat.minFac_le_of_dvd p.two_le div
  have sqr := (Nat.pow_le_pow_left le 2).trans (Nat.minFac_sq_le_self (by omega) non)
  nlinarith [Nat.mul_le_mul_left q (show 5 ≤ q by omega)]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a206246.main := by
  classical
  intro mass pairs
  obtain ⟨T,hT⟩ := pairs
  apply infinite_iff_quadratic_primes.mpr
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨N,hN,lower⟩ := mass (max (max b T) 10)
  let S := (Finset.Ico N (2*N)).filter (fun n => n < 2*(n^2+1).minFac)
  let D := {n : ℕ | n ∈ Finset.Ico N (2*N) ∧ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧
    n < 2*q ∧ q ≤ n ∧ n < r ∧ r ≤ 2*n+1 ∧ n^2+1 = q*r}
  have upper : D.ncard < N / (10 * Nat.log 2 N) := hT N (by omega)
  change N / (10 * Nat.log 2 N) ≤ S.card at lower
  have fin : D.Finite := (Finset.Ico N (2*N)).finite_toSet.subset (fun _ h => h.1)
  by_contra! empty
  have sub : (S : Set ℕ) ⊆ D := by
    intro n hn
    obtain ⟨interval,rough⟩ := Finset.mem_filter.mp (show n ∈ S from hn)
    have lo := (Finset.mem_Ico.mp interval).1
    have no : ¬ (n^2+1).Prime := by
      intro hp
      have hh := empty n hp
      omega
    exact ⟨interval,balanced (by omega) rough no⟩
  have card := Set.ncard_le_ncard sub fin
  rw [Set.ncard_coe_finset] at card
  omega

end OMA.R_oeis_a206246_R1
