import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1

/-!
# Generation 4 of the halves below the long run

This is H2 of the parent. Every prime met so far in the descent below the fork number
w = ordCompl[2] (o+1) is a large prime of S with a squarefree clean half. Go one generation lower,
to the odd halves ordCompl₂(1 + v) of the generation-3 primes v.

* Exceptional (proved here): some such v lies in the budget set B of R2. Two seeds never
  share such a v. Each prime met is larger than c, so v_v(c·∏S) = 1, and `demand_budget`
  makes each prime's feeder in S unique, one generation after the other, up to the feeder of
  the chain. Two seeds above the same feeder is impossible: the lower one would be the odd half
  of a link of the higher one's chain while dividing 2^a + 1 (`half_support`). So there are
  at most |B| of them.
* Otherwise every such v has a clean half: squarefree, with large primes of S that do not
  divide 2^a + 1. H1: all of these halves are prime. H2: some half is not prime.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1

open scoped BigOperators Classical
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H1_R1_H1_R1

/-- Every generation-4 half is prime. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 28 ≤ a.factorization 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q => q ∣ 2^(2^a.factorization 2)+1∧∃ s o : ℕ, Odd o∧q = 2^(s+29)*o+1∧a.factorization 2 - 27 ≤ s∧max 29 (max c M) < 2^s*o∧(∀ l∈({3,5,11,13,19,29} : Finset ℕ), l ∣ o)∧(∀ e : ℕ, 1 ≤ e → e ≤ s+28 → 2^e*o+1∈S)∧ordCompl[2] (o+1) ≠ 1∧¬ (ordCompl[2] (o+1)).Prime∧Squarefree (ordCompl[2] (o+1))∧(∀ p∈(ordCompl[2] (o+1)).primeFactors, max c M < p∧p∈S∧¬ p ∣ 2^a+1∧Squarefree (ordCompl[2] (1+p))∧∀ r∈(ordCompl[2] (1+p)).primeFactors, max c M < r∧r∈S∧¬ r ∣ 2^a+1)∧(∃ p∈(ordCompl[2] (o+1)).primeFactors, ¬ (ordCompl[2] (1+p)).Prime)∧(∀ p∈(ordCompl[2] (o+1)).primeFactors, ∀ r∈(ordCompl[2] (1+p)).primeFactors, Squarefree (ordCompl[2] (1+r))∧∀ x∈(ordCompl[2] (1+r)).primeFactors, max c M < x∧x∈S∧¬ x ∣ 2^a+1)∧(∃ p∈(ordCompl[2] (o+1)).primeFactors, ∃ r∈(ordCompl[2] (1+p)).primeFactors, ¬ (ordCompl[2] (1+r)).Prime)∧(∀ p∈(ordCompl[2] (o+1)).primeFactors, ∀ r∈(ordCompl[2] (1+p)).primeFactors, ∀ x∈(ordCompl[2] (1+r)).primeFactors, Squarefree (ordCompl[2] (1+x))∧∀ y∈(ordCompl[2] (1+x)).primeFactors, max c M < y∧y∈S∧¬ y ∣ 2^a+1)∧(∃ p∈(ordCompl[2] (o+1)).primeFactors, ∃ r∈(ordCompl[2] (1+p)).primeFactors, ∃ x∈(ordCompl[2] (1+r)).primeFactors, ¬ (ordCompl[2] (1+x)).Prime)∧(∀ p∈(ordCompl[2] (o+1)).primeFactors, ∀ r∈(ordCompl[2] (1+p)).primeFactors, ∀ x∈(ordCompl[2] (1+r)).primeFactors, ∀ y∈(ordCompl[2] (1+x)).primeFactors, Squarefree (ordCompl[2] (1+y))∧∀ z∈(ordCompl[2] (1+y)).primeFactors, max c M < z∧z∈S∧¬ z ∣ 2^a+1)∧∀ p∈(ordCompl[2] (o+1)).primeFactors, ∀ r∈(ordCompl[2] (1+p)).primeFactors, ∀ x∈(ordCompl[2] (1+r)).primeFactors, ∀ y∈(ordCompl[2] (1+x)).primeFactors, (ordCompl[2] (1+y)).Prime)).card ≤ K

/-- Some generation-4 half is not prime. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 28 ≤ a.factorization 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q => q ∣ 2^(2^a.factorization 2)+1∧∃ s o : ℕ, Odd o∧q = 2^(s+29)*o+1∧a.factorization 2 - 27 ≤ s∧max 29 (max c M) < 2^s*o∧(∀ l∈({3,5,11,13,19,29} : Finset ℕ), l ∣ o)∧(∀ e : ℕ, 1 ≤ e → e ≤ s+28 → 2^e*o+1∈S)∧ordCompl[2] (o+1) ≠ 1∧¬ (ordCompl[2] (o+1)).Prime∧Squarefree (ordCompl[2] (o+1))∧(∀ p∈(ordCompl[2] (o+1)).primeFactors, max c M < p∧p∈S∧¬ p ∣ 2^a+1∧Squarefree (ordCompl[2] (1+p))∧∀ r∈(ordCompl[2] (1+p)).primeFactors, max c M < r∧r∈S∧¬ r ∣ 2^a+1)∧(∃ p∈(ordCompl[2] (o+1)).primeFactors, ¬ (ordCompl[2] (1+p)).Prime)∧(∀ p∈(ordCompl[2] (o+1)).primeFactors, ∀ r∈(ordCompl[2] (1+p)).primeFactors, Squarefree (ordCompl[2] (1+r))∧∀ x∈(ordCompl[2] (1+r)).primeFactors, max c M < x∧x∈S∧¬ x ∣ 2^a+1)∧(∃ p∈(ordCompl[2] (o+1)).primeFactors, ∃ r∈(ordCompl[2] (1+p)).primeFactors, ¬ (ordCompl[2] (1+r)).Prime)∧(∀ p∈(ordCompl[2] (o+1)).primeFactors, ∀ r∈(ordCompl[2] (1+p)).primeFactors, ∀ x∈(ordCompl[2] (1+r)).primeFactors, Squarefree (ordCompl[2] (1+x))∧∀ y∈(ordCompl[2] (1+x)).primeFactors, max c M < y∧y∈S∧¬ y ∣ 2^a+1)∧(∃ p∈(ordCompl[2] (o+1)).primeFactors, ∃ r∈(ordCompl[2] (1+p)).primeFactors, ∃ x∈(ordCompl[2] (1+r)).primeFactors, ¬ (ordCompl[2] (1+x)).Prime)∧(∀ p∈(ordCompl[2] (o+1)).primeFactors, ∀ r∈(ordCompl[2] (1+p)).primeFactors, ∀ x∈(ordCompl[2] (1+r)).primeFactors, ∀ y∈(ordCompl[2] (1+x)).primeFactors, Squarefree (ordCompl[2] (1+y))∧∀ z∈(ordCompl[2] (1+y)).primeFactors, max c M < z∧z∈S∧¬ z ∣ 2^a+1)∧∃ p∈(ordCompl[2] (o+1)).primeFactors, ∃ r∈(ordCompl[2] (1+p)).primeFactors, ∃ x∈(ordCompl[2] (1+r)).primeFactors, ∃ y∈(ordCompl[2] (1+x)).primeFactors, ¬ (ordCompl[2] (1+y)).Prime)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  classical
  intro h1 h2 c hc hpow
  obtain ⟨M₁, K₁, hK₁⟩ := h1 c hc hpow
  obtain ⟨M₂, K₂, hK₂⟩ := h2 c hc hpow
  let M := max M₁ M₂
  let Z := max c M
  let budget := ∑ p ∈ Finset.range (Z+1), (c.factorization p+1)
  refine ⟨M, budget + (K₁ + K₂), ?_⟩
  intro a S
  dsimp only
  intro ha ht card box hp bal
  specialize hK₁ a S ha ht card box hp bal
  specialize hK₂ a S ha ht card box hp bal
  set t := a.factorization 2 with ht_def
  let F := 2^(2^t)+1
  let A₁ := S.filter (fun q => q ∣ F ∧
        ∃ s o : ℕ, Odd o ∧ q = 2^(s+29)*o+1 ∧ t - 27 ≤ s ∧
          max 29 (max c M₁) < 2^s*o ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ o) ∧
          (∀ e : ℕ, 1 ≤ e → e ≤ s+28 → 2^e*o+1 ∈ S) ∧
          ordCompl[2] (o+1) ≠ 1 ∧ ¬ (ordCompl[2] (o+1)).Prime ∧ Squarefree (ordCompl[2] (o+1)) ∧
          (∀ p ∈ (ordCompl[2] (o+1)).primeFactors, max c M₁ < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            Squarefree (ordCompl[2] (1+p)) ∧
            ∀ r ∈ (ordCompl[2] (1+p)).primeFactors, max c M₁ < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1) ∧
          (∃ p ∈ (ordCompl[2] (o+1)).primeFactors, ¬ (ordCompl[2] (1+p)).Prime) ∧
          (∀ p ∈ (ordCompl[2] (o+1)).primeFactors, ∀ r ∈ (ordCompl[2] (1+p)).primeFactors,
            Squarefree (ordCompl[2] (1+r)) ∧
            ∀ x ∈ (ordCompl[2] (1+r)).primeFactors, max c M₁ < x ∧ x ∈ S ∧ ¬ x ∣ 2^a+1) ∧
          (∃ p ∈ (ordCompl[2] (o+1)).primeFactors, ∃ r ∈ (ordCompl[2] (1+p)).primeFactors, ¬ (ordCompl[2] (1+r)).Prime) ∧
          (∀ p ∈ (ordCompl[2] (o+1)).primeFactors, ∀ r ∈ (ordCompl[2] (1+p)).primeFactors, ∀ x ∈ (ordCompl[2] (1+r)).primeFactors,
            Squarefree (ordCompl[2] (1+x)) ∧
            ∀ y ∈ (ordCompl[2] (1+x)).primeFactors, max c M₁ < y ∧ y ∈ S ∧ ¬ y ∣ 2^a+1) ∧
          (∃ p ∈ (ordCompl[2] (o+1)).primeFactors, ∃ r ∈ (ordCompl[2] (1+p)).primeFactors, ∃ x ∈ (ordCompl[2] (1+r)).primeFactors, ¬ (ordCompl[2] (1+x)).Prime) ∧
          (∀ p ∈ (ordCompl[2] (o+1)).primeFactors, ∀ r ∈ (ordCompl[2] (1+p)).primeFactors, ∀ x ∈ (ordCompl[2] (1+r)).primeFactors, ∀ y ∈ (ordCompl[2] (1+x)).primeFactors,
            Squarefree (ordCompl[2] (1+y)) ∧
            ∀ z ∈ (ordCompl[2] (1+y)).primeFactors, max c M₁ < z ∧ z ∈ S ∧ ¬ z ∣ 2^a+1) ∧
          ∀ p ∈ (ordCompl[2] (o+1)).primeFactors, ∀ r ∈ (ordCompl[2] (1+p)).primeFactors, ∀ x ∈ (ordCompl[2] (1+r)).primeFactors, ∀ y ∈ (ordCompl[2] (1+x)).primeFactors, (ordCompl[2] (1+y)).Prime)
  let A₂ := S.filter (fun q => q ∣ F ∧
        ∃ s o : ℕ, Odd o ∧ q = 2^(s+29)*o+1 ∧ t - 27 ≤ s ∧
          max 29 (max c M₂) < 2^s*o ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ o) ∧
          (∀ e : ℕ, 1 ≤ e → e ≤ s+28 → 2^e*o+1 ∈ S) ∧
          ordCompl[2] (o+1) ≠ 1 ∧ ¬ (ordCompl[2] (o+1)).Prime ∧ Squarefree (ordCompl[2] (o+1)) ∧
          (∀ p ∈ (ordCompl[2] (o+1)).primeFactors, max c M₂ < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            Squarefree (ordCompl[2] (1+p)) ∧
            ∀ r ∈ (ordCompl[2] (1+p)).primeFactors, max c M₂ < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1) ∧
          (∃ p ∈ (ordCompl[2] (o+1)).primeFactors, ¬ (ordCompl[2] (1+p)).Prime) ∧
          (∀ p ∈ (ordCompl[2] (o+1)).primeFactors, ∀ r ∈ (ordCompl[2] (1+p)).primeFactors,
            Squarefree (ordCompl[2] (1+r)) ∧
            ∀ x ∈ (ordCompl[2] (1+r)).primeFactors, max c M₂ < x ∧ x ∈ S ∧ ¬ x ∣ 2^a+1) ∧
          (∃ p ∈ (ordCompl[2] (o+1)).primeFactors, ∃ r ∈ (ordCompl[2] (1+p)).primeFactors, ¬ (ordCompl[2] (1+r)).Prime) ∧
          (∀ p ∈ (ordCompl[2] (o+1)).primeFactors, ∀ r ∈ (ordCompl[2] (1+p)).primeFactors, ∀ x ∈ (ordCompl[2] (1+r)).primeFactors,
            Squarefree (ordCompl[2] (1+x)) ∧
            ∀ y ∈ (ordCompl[2] (1+x)).primeFactors, max c M₂ < y ∧ y ∈ S ∧ ¬ y ∣ 2^a+1) ∧
          (∃ p ∈ (ordCompl[2] (o+1)).primeFactors, ∃ r ∈ (ordCompl[2] (1+p)).primeFactors, ∃ x ∈ (ordCompl[2] (1+r)).primeFactors, ¬ (ordCompl[2] (1+x)).Prime) ∧
          (∀ p ∈ (ordCompl[2] (o+1)).primeFactors, ∀ r ∈ (ordCompl[2] (1+p)).primeFactors, ∀ x ∈ (ordCompl[2] (1+r)).primeFactors, ∀ y ∈ (ordCompl[2] (1+x)).primeFactors,
            Squarefree (ordCompl[2] (1+y)) ∧
            ∀ z ∈ (ordCompl[2] (1+y)).primeFactors, max c M₂ < z ∧ z ∈ S ∧ ¬ z ∣ 2^a+1) ∧
          ∃ p ∈ (ordCompl[2] (o+1)).primeFactors, ∃ r ∈ (ordCompl[2] (1+p)).primeFactors, ∃ x ∈ (ordCompl[2] (1+r)).primeFactors, ∃ y ∈ (ordCompl[2] (1+x)).primeFactors, ¬ (ordCompl[2] (1+y)).Prime)
  change A₁.card ≤ K₁ at hK₁
  change A₂.card ≤ K₂ at hK₂
  have pc : c ≤ Z := le_max_left ..
  have l1 : M₁ ≤ M := le_max_left ..
  have l2 : M₂ ≤ M := le_max_right ..
  have prime (q) (h : q ∈ S) := (hp q h).1
  have odd (q) (h : q ∈ S) : q ≠ 2 := by
    rintro rfl
    exact (hp _ h).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c)
  let d := fun r : ℕ => ordCompl[2] (1+r)
  let core := ordCompl[2] (∏ p ∈ c.primeFactors, (1+p^c.factorization p))
  have ledger := odd_balance_eq (by omega : 0 < a) hc (fun p h => ⟨prime p h, odd p h⟩) bal
  change (2^a+1)*core*(∏ r ∈ S, d r) = c * ∏ p ∈ S, p at ledger
  have div : (∏ r ∈ S, d r) ∣ c * ∏ p ∈ S, p := ledger ▸ dvd_mul_left _ _
  have pos (r : ℕ) (_ : r ∈ S) : d r ≠ 0 := (Nat.ordCompl_pos 2 (by omega : 1+r ≠ 0)).ne'
  have separate (w : ℕ) (hw : w ∈ S) : (2^a+1) * d w ∣ c * ∏ p ∈ S, p := by
    rw [← ledger, mul_assoc]
    exact Nat.mul_dvd_mul_left _ ((Finset.dvd_prod_of_mem d hw).trans (dvd_mul_left _ _))
  have Fdvd : F ∣ 2^a+1 := fermat_dvd_pow (by omega)
  obtain ⟨B, hB, hclean⟩ := exceptional_parents Z hc.pos.ne' prime pos div
  have uniq (p : ℕ) (pp : p.Prime) (pz : Z < p) (r₁ r₂ : ℕ) (h₁ : r₁ ∈ S) (h₂ : r₂ ∈ S)
      (d₁ : p ∣ d r₁) (d₂ : p ∣ d r₂) : r₁ = r₂ := by
    have nc : ¬ p ∣ c := fun h => by
      have := Nat.le_of_dvd hc.pos h
      omega
    have one := demand_budget hc.pos.ne' prime pos div pp
    rw [Nat.factorization_eq_zero_of_not_dvd nc] at one
    have le1 : (S.filter (fun r => p ∣ d r)).card ≤ 1 := by
      split at one <;> omega
    exact Finset.card_le_one.mp le1 _ (Finset.mem_filter.mpr ⟨h₁, d₁⟩) _
      (Finset.mem_filter.mpr ⟨h₂, d₂⟩)
  let chainUp := fun (q f : ℕ) => ∃ i : ℕ, q = 2^i*(f-1)+1 ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ i → 2^j*(f-1)+1 ∈ S
  let rel := fun (q z : ℕ) => z.Prime ∧ Z < z ∧
      ∃ y3 ∈ S, z ∣ d y3 ∧ y3.Prime ∧ Z < y3 ∧
      ∃ y2 ∈ S, y3 ∣ d y2 ∧ y2.Prime ∧ Z < y2 ∧
      ∃ y1 ∈ S, y2 ∣ d y1 ∧ y1.Prime ∧ Z < y1 ∧
      ∃ f ∈ S, y1 ∣ d f ∧ chainUp q f
  let X := S.filter (fun q => q ∣ 2^a+1 ∧ Z < q ∧ ∃ z ∈ B, rel q z)
  have lower (x f i j : ℕ) (xs : x ∈ S) (xd : x ∣ 2^a+1) (xz : Z < x) (hxi : x = 2^i*(f-1)+1)
      (hyj : ∀ l : ℕ, 1 ≤ l → l ≤ j → 2^l*(f-1)+1 ∈ S) (lt : i < j) : False := by
    have ws := hyj (i+1) (by omega) (by omega)
    have xo : Odd (2^i*(f-1)+1) := hxi ▸ (prime x xs).odd_of_ne_two (odd x xs)
    have hdw : d (2^(i+1)*(f-1)+1) = x := (odd_half xo).trans hxi.symm
    have sep := separate _ ws
    rw [hdw] at sep
    have big : ∀ p ∈ x.primeFactors, c ≤ Z ∧ Z < p := by
      intro p hp'
      rw [(prime x xs).primeFactors, Finset.mem_singleton] at hp'
      exact ⟨pc, hp' ▸ xz⟩
    have := (half_support (seed := 2^a+1) (h := x) hc.pos.ne' (by positivity)
      (prime x xs).ne_zero prime sep big).2 x
      (Nat.mem_primeFactors.mpr ⟨prime x xs, dvd_refl _, (prime x xs).ne_zero⟩)
    exact this.2.2 xd
  have hX : X.card ≤ B.card := by
    apply Finset.card_le_card_of_forall_subsingleton rel
    · intro q hq
      obtain ⟨-, -, -, z, zB, hr⟩ := Finset.mem_filter.mp hq
      exact ⟨z, zB, hr⟩
    · intro z _ x hx y hy
      obtain ⟨hxX, zp, zz, a3, a3s, za3, a3p, a3z, a2, a2s, za2, a2p, a2z, a1, a1s, za1, a1p, a1z, fx, fxs, dx, i, hxi, hxc⟩ := hx
      obtain ⟨hyX, -, -, b3, b3s, zb3, -, -, b2, b2s, zb2, -, -, b1, b1s, zb1, -, -, fy, fys, dy, j, hyj, hyc⟩ := hy
      obtain ⟨xs, xd, xz, -⟩ := Finset.mem_filter.mp hxX
      obtain ⟨ys, yd, yz, -⟩ := Finset.mem_filter.mp hyX
      have e3 := uniq z zp zz a3 b3 a3s b3s za3 zb3
      subst e3
      have e2 := uniq a3 a3p a3z a2 b2 a2s b2s za2 zb2
      subst e2
      have e1 := uniq a2 a2p a2z a1 b1 a1s b1s za1 zb1
      subst e1
      have ef := uniq a1 a1p a1z fx fy fxs fys dx dy
      subst ef
      rcases lt_trichotomy i j with h | h | h
      · exact (lower x fx i j xs xd xz hxi hyc h).elim
      · rw [hxi, hyj, h]
      · exact (lower y fx j i ys yd yz hyj hxc h).elim
  have incl : S.filter (fun q => q ∣ F ∧
        ∃ s o : ℕ, Odd o ∧ q = 2^(s+29)*o+1 ∧ t - 27 ≤ s ∧
          max 29 (max c M) < 2^s*o ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ o) ∧
          (∀ e : ℕ, 1 ≤ e → e ≤ s+28 → 2^e*o+1 ∈ S) ∧
          ordCompl[2] (o+1) ≠ 1 ∧ ¬ (ordCompl[2] (o+1)).Prime ∧ Squarefree (ordCompl[2] (o+1)) ∧
          (∀ p ∈ (ordCompl[2] (o+1)).primeFactors, max c M < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            Squarefree (ordCompl[2] (1+p)) ∧
            ∀ r ∈ (ordCompl[2] (1+p)).primeFactors, max c M < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1) ∧
          (∃ p ∈ (ordCompl[2] (o+1)).primeFactors, ¬ (ordCompl[2] (1+p)).Prime) ∧
          (∀ p ∈ (ordCompl[2] (o+1)).primeFactors, ∀ r ∈ (ordCompl[2] (1+p)).primeFactors,
            Squarefree (ordCompl[2] (1+r)) ∧
            ∀ x ∈ (ordCompl[2] (1+r)).primeFactors, max c M < x ∧ x ∈ S ∧ ¬ x ∣ 2^a+1) ∧
          (∃ p ∈ (ordCompl[2] (o+1)).primeFactors, ∃ r ∈ (ordCompl[2] (1+p)).primeFactors, ¬ (ordCompl[2] (1+r)).Prime) ∧
          (∀ p ∈ (ordCompl[2] (o+1)).primeFactors, ∀ r ∈ (ordCompl[2] (1+p)).primeFactors, ∀ x ∈ (ordCompl[2] (1+r)).primeFactors,
            Squarefree (ordCompl[2] (1+x)) ∧
            ∀ y ∈ (ordCompl[2] (1+x)).primeFactors, max c M < y ∧ y ∈ S ∧ ¬ y ∣ 2^a+1) ∧
          ∃ p ∈ (ordCompl[2] (o+1)).primeFactors, ∃ r ∈ (ordCompl[2] (1+p)).primeFactors, ∃ x ∈ (ordCompl[2] (1+r)).primeFactors, ¬ (ordCompl[2] (1+x)).Prime) ⊆ X ∪ (A₁ ∪ A₂) := by
    intro q qh
    obtain ⟨qs, qf, s, o, oodd, qo, hs, mlt, six, run, w1, np, sf, I1, T1, I2, T2, I3, T3⟩ :=
      Finset.mem_filter.mp qh
    have mem (e : ℕ) (lo : 1 ≤ e) (hi : e ≤ s+29) : 2^e*o+1 ∈ S := by
      rcases hi.eq_or_lt with rfl | lt
      · exact qo ▸ qs
      · exact run e lo (by omega)
    have rs := mem 1 le_rfl (by omega)
    have half : d (2^1*o+1) = ordCompl[2] (o+1) := bottom_half o
    have cl0 (p : ℕ) (h0 : p ∈ (ordCompl[2] (o+1)).primeFactors) :
        Z < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 := ⟨(I1 p h0).1, (I1 p h0).2.1, (I1 p h0).2.2.1⟩
    have cl1 (p : ℕ) (h0 : p ∈ (ordCompl[2] (o+1)).primeFactors) (r : ℕ) (h1 : r ∈ (ordCompl[2] (1+p)).primeFactors) :
        Z < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1 := (I1 p h0).2.2.2.2 r h1
    have cl2 (p : ℕ) (h0 : p ∈ (ordCompl[2] (o+1)).primeFactors) (r : ℕ) (h1 : r ∈ (ordCompl[2] (1+p)).primeFactors) (x : ℕ) (h2 : x ∈ (ordCompl[2] (1+r)).primeFactors) :
        Z < x ∧ x ∈ S ∧ ¬ x ∣ 2^a+1 := (I2 p h0 r h1).2 x h2
    have cl3 (p : ℕ) (h0 : p ∈ (ordCompl[2] (o+1)).primeFactors) (r : ℕ) (h1 : r ∈ (ordCompl[2] (1+p)).primeFactors) (x : ℕ) (h2 : x ∈ (ordCompl[2] (1+r)).primeFactors) (y : ℕ) (h3 : y ∈ (ordCompl[2] (1+x)).primeFactors) :
        Z < y ∧ y ∈ S ∧ ¬ y ∣ 2^a+1 := (I3 p h0 r h1 x h2).2 y h3
    by_cases ex : ∃ p ∈ (ordCompl[2] (o+1)).primeFactors, ∃ r ∈ (ordCompl[2] (1+p)).primeFactors, ∃ x ∈ (ordCompl[2] (1+r)).primeFactors, ∃ y ∈ (ordCompl[2] (1+x)).primeFactors, y ∈ B
    · apply Finset.mem_union_left
      obtain ⟨p, h0, r, h1, x, h2, y, h3, vB⟩ := ex
      have qz : Z < q := by
        have : 2^s*o < q := by
          rw [qo]
          have : 2^s*o ≤ 2^(s+29)*o :=
            Nat.mul_le_mul_right o (Nat.pow_le_pow_right (by norm_num) (by omega))
          omega
        have : Z ≤ max 29 (max c M) := le_max_right ..
        omega
      refine Finset.mem_filter.mpr ⟨qs, qf.trans Fdvd, qz, y, vB,
        Nat.prime_of_mem_primeFactors h3,
        (cl3 p h0 r h1 x h2 y h3).1,
        x,
        (cl2 p h0 r h1 x h2).2.1,
        Nat.dvd_of_mem_primeFactors h3,
        Nat.prime_of_mem_primeFactors h2,
        (cl2 p h0 r h1 x h2).1,
        r,
        (cl1 p h0 r h1).2.1,
        Nat.dvd_of_mem_primeFactors h2,
        Nat.prime_of_mem_primeFactors h1,
        (cl1 p h0 r h1).1,
        p,
        (cl0 p h0).2.1,
        Nat.dvd_of_mem_primeFactors h1,
        Nat.prime_of_mem_primeFactors h0,
        (cl0 p h0).1,
        2^1*o+1,
        rs,
        by rw [half]; exact Nat.dvd_of_mem_primeFactors h0,
        s+28,
        ?_,
        ?_⟩
      · rw [qo, Nat.add_sub_cancel, ← mul_assoc, ← pow_add]
      · intro j j1 ji
        rw [Nat.add_sub_cancel, ← mul_assoc, ← pow_add]
        exact mem _ (by omega) (by omega)
    apply Finset.mem_union_right
    push Not at ex
    have clean (p : ℕ) (h0 : p ∈ (ordCompl[2] (o+1)).primeFactors) (r : ℕ) (h1 : r ∈ (ordCompl[2] (1+p)).primeFactors) (x : ℕ) (h2 : x ∈ (ordCompl[2] (1+r)).primeFactors) (y : ℕ) (h3 : y ∈ (ordCompl[2] (1+x)).primeFactors) :
        Squarefree (d y) ∧ ∀ u ∈ (d y).primeFactors, Z < u ∧ u ∈ S ∧ ¬ u ∣ 2^a+1 := by
      have m := cl3 p h0 r h1 x h2 y h3
      exact half_support (seed := 2^a+1) (h := d y) hc.pos.ne' (by positivity) (pos _ m.2.1)
        prime (separate _ m.2.1) (fun u hu => ⟨pc, hclean _ m.2.1 (ex p h0 r h1 x h2 y h3) u hu⟩)
    have mm (Mi : ℕ) (h : Mi ≤ M) : max 29 (max c Mi) < 2^s*o :=
      lt_of_le_of_lt (max_le_max_left 29 (max_le_max_left c h)) mlt
    have lift (Mi : ℕ) (h : Mi ≤ M) {y : ℕ} (hy : max c M < y) : max c Mi < y :=
      lt_of_le_of_lt (max_le_max_left c h) hy
    have ext (Mi : ℕ) (h : Mi ≤ M) : (∀ p ∈ (ordCompl[2] (o+1)).primeFactors, max c Mi < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            Squarefree (ordCompl[2] (1+p)) ∧
            ∀ r ∈ (ordCompl[2] (1+p)).primeFactors, max c Mi < r ∧ r ∈ S ∧ ¬ r ∣ 2^a+1) ∧
          (∀ p ∈ (ordCompl[2] (o+1)).primeFactors, ∀ r ∈ (ordCompl[2] (1+p)).primeFactors,
            Squarefree (ordCompl[2] (1+r)) ∧
            ∀ x ∈ (ordCompl[2] (1+r)).primeFactors, max c Mi < x ∧ x ∈ S ∧ ¬ x ∣ 2^a+1) ∧
          (∀ p ∈ (ordCompl[2] (o+1)).primeFactors, ∀ r ∈ (ordCompl[2] (1+p)).primeFactors, ∀ x ∈ (ordCompl[2] (1+r)).primeFactors,
            Squarefree (ordCompl[2] (1+x)) ∧
            ∀ y ∈ (ordCompl[2] (1+x)).primeFactors, max c Mi < y ∧ y ∈ S ∧ ¬ y ∣ 2^a+1) ∧
          (∀ p ∈ (ordCompl[2] (o+1)).primeFactors, ∀ r ∈ (ordCompl[2] (1+p)).primeFactors, ∀ x ∈ (ordCompl[2] (1+r)).primeFactors, ∀ y ∈ (ordCompl[2] (1+x)).primeFactors,
            Squarefree (ordCompl[2] (1+y)) ∧
            ∀ z ∈ (ordCompl[2] (1+y)).primeFactors, max c Mi < z ∧ z ∈ S ∧ ¬ z ∣ 2^a+1) :=
      ⟨fun p pf => ⟨lift Mi h (I1 p pf).1, (I1 p pf).2.1, (I1 p pf).2.2.1, (I1 p pf).2.2.2.1,
          fun r rf => ⟨lift Mi h ((I1 p pf).2.2.2.2 r rf).1, ((I1 p pf).2.2.2.2 r rf).2⟩⟩,
        fun p h0 r h1 => ⟨(I2 p h0 r h1).1,
          fun x hu => ⟨lift Mi h ((I2 p h0 r h1).2 x hu).1, ((I2 p h0 r h1).2 x hu).2⟩⟩,
        fun p h0 r h1 x h2 => ⟨(I3 p h0 r h1 x h2).1,
          fun y hu => ⟨lift Mi h ((I3 p h0 r h1 x h2).2 y hu).1, ((I3 p h0 r h1 x h2).2 y hu).2⟩⟩,
        fun p h0 r h1 x h2 y h3 => ⟨(clean p h0 r h1 x h2 y h3).1,
          fun z hu => ⟨lift Mi h ((clean p h0 r h1 x h2 y h3).2 z hu).1, ((clean p h0 r h1 x h2 y h3).2 z hu).2⟩⟩⟩
    by_cases allp : ∀ p ∈ (ordCompl[2] (o+1)).primeFactors, ∀ r ∈ (ordCompl[2] (1+p)).primeFactors, ∀ x ∈ (ordCompl[2] (1+r)).primeFactors, ∀ y ∈ (ordCompl[2] (1+x)).primeFactors, (ordCompl[2] (1+y)).Prime
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨qs, qf, s, o, oodd, qo, hs, mm M₁ l1, six, run, w1, np, sf,
        (ext M₁ l1).1, T1, (ext M₁ l1).2.1, T2, (ext M₁ l1).2.2.1, T3, (ext M₁ l1).2.2.2, allp⟩)
    · push Not at allp
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨qs, qf, s, o, oodd, qo, hs, mm M₂ l2, six, run, w1, np, sf,
        (ext M₂ l2).1, T1, (ext M₂ l2).2.1, T2, (ext M₂ l2).2.2.1, T3, (ext M₂ l2).2.2.2, allp⟩)
  have bb : B.card ≤ budget := hB
  exact (Finset.card_le_card incl).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add (hX.trans bb) ((Finset.card_union_le ..).trans (Nat.add_le_add hK₁ hK₂))))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
