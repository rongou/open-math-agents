import OMAStatements.S_oeis_a350400

-- Reduction oeis-a350400.R1 of A350400: a(n) is the least k with A350399(k) = n, or 0 if there is no such k.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a350400_R1

open OMA.S_oeis_a350400

private lemma aPositiveOfWitness {n k : ℕ} (hk : 0 < k) (hn : b k = n) : 0 < a n :=
  (show a n ∈ {k : ℕ | 0 < k ∧ b k = n} from Nat.sInf_mem ⟨k,hk,hn⟩).1

private lemma symmetricResidue {k t : ℕ} (hk : k%2=1) (ht : t*t<k) :
    (k-t)*(k+t)%(2*k) = k-t*t := by
  have htk : t ≤ k := (Nat.le_mul_self t).trans ht.le
  have hprodAdd : (k-t)*(k+t) + t*t = k*k := by
    zify [htk]
    ring
  have hprod : (k-t)*(k+t) = k*k-t*t := by omega
  have hsq : k*k = (2*k)*(k/2)+k := by
    calc
      k*k = (2*(k/2)+1)*k := congrArg (fun x : ℕ => x*k) (by omega)
      _ = (2*k)*(k/2)+k := by ring
  rw [hprod, hsq, Nat.add_sub_assoc ht.le, add_comm ((2*k)*(k/2)), Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by omega)

private lemma countLowerFromSymmetricPattern (k d n : ℕ) (hd : 0 < d) (hk : k%2=1)
    (h : ∀ i : Fin n, let t := (i.val+1)*d
      t*t < k ∧ (k-t).Prime ∧ (k+t).Prime ∧ (k-t*t).Prime) : n ≤ b k := by
  let T (i : Fin n) := (i.val+1)*d
  have hT (i : Fin n) : T i * T i < k ∧ (k-T i).Prime ∧ (k+T i).Prime ∧ (k-T i*T i).Prime := h i
  have hle (i : Fin n) : T i ≤ k := (Nat.le_mul_self (T i)).trans (hT i).1.le
  let f : Fin n → ↥((Finset.range (k + 1)).filter
    (fun p => p.Prime ∧ (2 * k - p).Prime ∧ (p * (2 * k - p) % (2 * k)).Prime)) := fun i => by
    have hq : 2*k - (k-T i) = k+T i := by have := hle i; omega
    refine ⟨k-T i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _)),
      (hT i).2.1, ?_, ?_⟩⟩
    · rw [hq]
      exact (hT i).2.2.1
    · rw [hq, symmetricResidue hk (hT i).1]
      exact (hT i).2.2.2
  have hf : Function.Injective f := by
    intro i j he
    have hv : k-T i = k-T j := congrArg Subtype.val he
    have ht : T i = T j := by have := hle i; have := hle j; omega
    have hi := Nat.eq_of_mul_eq_mul_right hd ht
    apply Fin.ext
    omega
  simpa only [b, Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective f hf

private lemma patternGivesCount (m k d : ℕ) (hk : k % 2 = 1) (hd : 0 < d)
    (hp : ∀ i : Fin m, let t := (i.1 + 1) * d
      t*t < k ∧ (k-t).Prime ∧ (k+t).Prime ∧ (k-t*t).Prime) : m ≤ b k := by
  let candidates := (Finset.range (k+1)).filter
    (fun p => p.Prime ∧ (2*k-p).Prime ∧ (p*(2*k-p) % (2*k)).Prime)
  let f (i : Fin m) : ↥candidates := ⟨k - (i.1 + 1) * d, by
    let t := (i.1 + 1) * d
    change k-t ∈ candidates
    obtain ⟨ht, hleft, hright, hres⟩ := hp i
    change t*t < k at ht
    change (k-t).Prime at hleft
    change (k+t).Prime at hright
    change (k-t*t).Prime at hres
    have htk : t ≤ k := (Nat.le_mul_self t).trans ht.le
    have hsum : 2*k - (k-t) = k+t := by omega
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by omega), hleft, ?_⟩
    rw [hsum, symmetricResidue hk ht]
    exact ⟨hright, hres⟩⟩
  have hf : Function.Injective f := by
    intro i j he
    have heq : k - (i.1+1)*d = k - (j.1+1)*d := congrArg Subtype.val he
    have hi : (i.1+1)*d ≤ k := (Nat.le_mul_self _).trans (hp i).1.le
    have hj : (j.1+1)*d ≤ k := (Nat.le_mul_self _).trans (hp j).1.le
    have he' : (i.1+1)*d = (j.1+1)*d := by omega
    have hs : i.1 + 1 = j.1 + 1 := Nat.eq_of_mul_eq_mul_right hd he'
    exact Fin.ext (by omega)
  simpa only [Fintype.card_fin, Fintype.card_coe, candidates, b] using
    Fintype.card_le_of_injective f hf

/-- The finite counts covered by Israel's inverse table. -/
def H1 : Prop :=
  ∀ n ≤ 1000, ∃ k : ℕ, 0 < k ∧ b k = n

/-- The required linear and quadratic prime patterns are a special case
of the Tao–Ziegler polynomial progression theorem. -/
def H2 : Prop :=
  ∀ m : ℕ, ∃ k d : ℕ, k % 2 = 1 ∧ 0 < d ∧
    ∀ i : Fin m, let t := (i.1 + 1) * d
      t*t < k ∧ (k-t).Prime ∧ (k+t).Prime ∧ (k-t*t).Prime

/-- A large attainable count can be decreased by one with at most a
factor-three increase in the input. -/
def H3 : Prop :=
  ∀ k : ℕ, 0 < k → 1000 < b k →
    ∃ j : ℕ, 0 < j ∧ j ≤ 3*k ∧ b j + 1 = b k

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a350400.main := by
  intro hbase hpatt hstep n
  by_cases hsmall : n ≤ 1000
  · obtain ⟨k, hk, hb⟩ := hbase n hsmall
    exact aPositiveOfWitness hk hb
  have descend : ∀ m : ℕ, n ≤ m → ∀ k : ℕ, 0 < k → b k = m →
      ∃ j : ℕ, 0 < j ∧ j ≤ 3^(m-n)*k ∧ b j = n := by
    intro m
    induction m with
    | zero => omega
    | succ m ih =>
      intro hn k hk hb
      by_cases he : n = m+1
      · have hexp : m+1-n = 0 := by omega
        exact ⟨k, hk, by simp [hexp], hb.trans he.symm⟩
      · obtain ⟨j, hj, hjle, hbj⟩ := hstep k hk (by omega)
        obtain ⟨l, hl, hlle, hbl⟩ := ih (by omega) j hj (by omega)
        refine ⟨l, hl, ?_, hbl⟩
        calc
          l ≤ 3^(m-n)*j := hlle
          _ ≤ 3^(m-n)*(3*k) := Nat.mul_le_mul_left _ hjle
          _ = 3^(m+1-n)*k := by rw [show m+1-n = m-n+1 by omega, pow_succ, Nat.mul_assoc]
  obtain ⟨k, d, hk, hd, hp⟩ := hpatt n
  obtain ⟨j, hj, _, hb⟩ := descend (b k) (patternGivesCount n k d hk hd hp) k (by omega) rfl
  exact aPositiveOfWitness hj hb

end OMA.R_oeis_a350400_R1
