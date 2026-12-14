import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H2_R2_H1_R1

/-!
# The non-Mersenne fork prime starts a walk to a Mersenne prime of S

This is H2 of the Mersenne fork split: besides a Mersenne fork prime, some fork prime p' is not
of the form 2^i - 1, so D p' ≠ 1 (D x = ordCompl₂(1 + x)). Write w → x when w, x ∈ S, x ∣ D w.

Proved here (as in the walk reduction): the seed reaches p' through the run and the bottom;
each node has at most one parent and seeds have none (`demand_budget`, `half_support`), so at
most |B| seeds reach the budget set B of R2; otherwise the descent from p' (values drop,
D x < x) stops at a Mersenne prime x = 2^j - 1 of S, j prime. As D p' ≠ 1 the walk has at
least one step; split on its length:
* H1: one step: a Mersenne prime of S (j prime) divides D p'.
* H2: at least two steps: a clean prime factor y of D p' starts a walk of length ≥ 1 to a
  Mersenne prime of S (j prime).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H2_R2_H1_R1_H2_R1

open scoped BigOperators Classical
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2


/-- The non-Mersenne fork prime p' has a Mersenne prime of S dividing D p'. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 28 ≤ a.factorization 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q => q ∣ 2^(2^a.factorization 2)+1 ∧
        ∃ m : ℕ, q = 2^29*m+1 ∧ 2 ^ (a.factorization 2 - 27) ∣ m ∧ max 29 (max c M) < m ∧
          (∀ j < 28, 2^(j+1)*m+1 ∈ S) ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ m) ∧
          ¬ (m+1).Prime ∧ Squarefree (m+1) ∧
          (∀ p ∈ (m+1).primeFactors, max c M < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            ∀ n : ℕ, 1 ≤ n → n ≤ 29 → ¬ p ∣ 2^n-1) ∧
          (∃ p ∈ (m+1).primeFactors, ∀ j : ℕ, 1 + p ≠ 2^j) ∧
(∃ p ∈ (m+1).primeFactors, ∃ j : ℕ, 1 + p = 2^j ∧ 29 < j ∧ j.Prime ∧ 31 ≤ j) ∧
          ∃ p ∈ (m+1).primeFactors, ∃ x j : ℕ, (∀ i : ℕ, 1 + p ≠ 2^i) ∧ j.Prime ∧ 1 + x = 2^j ∧
            x ∈ S ∧ max c M < x ∧ ¬ x ∣ 2^a+1 ∧ x ∣ ordCompl[2] (1+p))).card ≤ K

/-- The non-Mersenne fork prime p' starts a walk of length ≥ 2 to a Mersenne prime of S. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 28 ≤ a.factorization 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q => q ∣ 2^(2^a.factorization 2)+1 ∧
        ∃ m : ℕ, q = 2^29*m+1 ∧ 2 ^ (a.factorization 2 - 27) ∣ m ∧ max 29 (max c M) < m ∧
          (∀ j < 28, 2^(j+1)*m+1 ∈ S) ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ m) ∧
          ¬ (m+1).Prime ∧ Squarefree (m+1) ∧
          (∀ p ∈ (m+1).primeFactors, max c M < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            ∀ n : ℕ, 1 ≤ n → n ≤ 29 → ¬ p ∣ 2^n-1) ∧
          (∃ p ∈ (m+1).primeFactors, ∀ j : ℕ, 1 + p ≠ 2^j) ∧
(∃ p ∈ (m+1).primeFactors, ∃ j : ℕ, 1 + p = 2^j ∧ 29 < j ∧ j.Prime ∧ 31 ≤ j) ∧
          ∃ p ∈ (m+1).primeFactors, ∃ y x j : ℕ, (∀ i : ℕ, 1 + p ≠ 2^i) ∧ j.Prime ∧ 1 + x = 2^j ∧
            y ∈ S ∧ max c M < y ∧ ¬ y ∣ 2^a+1 ∧ y ∣ ordCompl[2] (1+p) ∧
            Relation.TransGen (fun w z => w ∈ S ∧ z ∈ S ∧ max c M < z ∧ ¬ z ∣ 2^a+1 ∧
              z ∣ ordCompl[2] (1+w)) y x)).card ≤ K

theorem odd_half {i y : ℕ} (h : Odd (2^i*y+1)) :
    ordCompl[2] (1 + (2^(i+1)*y+1)) = 2^i*y+1 := by
  have shift : 1 + (2^(i+1)*y+1) = 2^1*(2^i*y+1) := by ring
  rw [shift, Nat.ordCompl_self_pow_mul _ _ Nat.prime_two]
  apply (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr
  right
  intro hd
  exact (Nat.not_even_iff_odd.mpr h) (even_iff_two_dvd.mpr hd)

theorem fermat_dvd_pow {a : ℕ} (ha : a ≠ 0) : 2^(2^a.factorization 2)+1 ∣ 2^a+1 := by
  have e := Nat.ordProj_mul_ordCompl_eq_self a 2
  have hodd : Odd (ordCompl[2] a) := Nat.odd_iff.mpr (by
    have := Nat.not_dvd_ordCompl Nat.prime_two ha
    omega)
  have h := hodd.nat_add_dvd_pow_add_pow (2^(2^a.factorization 2)) 1
  rwa [one_pow, ← pow_mul, e] at h

/-- 2 has order larger than 29 modulo every prime factor of the bottom half m + 1. -/
theorem fork_order {S : Finset ℕ} {m p n : ℕ} (hS : ∀ q ∈ S, q.Prime) (m0 : 0 < m)
    (chain : ∀ j < 28, 2^(j+1)*m+1 ∈ S) (top : 2^29*m+1 ∈ S) (hp : p ∈ (m+1).primeFactors)
    (n1 : 1 ≤ n) (n29 : n ≤ 29) : ¬ p ∣ 2^n-1 := by
  intro hd
  have ws : 2^n*m+1 ∈ S := by
    rcases n29.eq_or_lt with h | h
    · rw [h]; exact top
    · have := chain (n-1) (by omega)
      rwa [Nat.sub_add_cancel n1] at this
  have pp := Nat.prime_of_mem_primeFactors hp
  have ph := Nat.dvd_of_mem_primeFactors hp
  have hN : 1 ≤ 2^n := Nat.one_le_two_pow
  have eq : 2^n*(m+1) = (2^n*m+1) + (2^n-1) := by
    zify [hN]
    ring
  have pw : p ∣ 2^n*m+1 := by
    have := Dvd.dvd.mul_left ph (2^n)
    rw [eq] at this
    exact (Nat.dvd_add_left hd).mp this
  have peq := (Nat.prime_dvd_prime_iff_eq pp (hS _ ws)).mp pw
  have ple := Nat.le_of_dvd (by omega) ph
  have h2 : 2 ≤ 2^n := by
    calc 2 = 2^1 := rfl
      _ ≤ 2^n := Nat.pow_le_pow_right (by norm_num) n1
  have := Nat.mul_le_mul_right m h2
  omega

theorem mersenne_of_half {p : ℕ} (h : ordCompl[2] (1+p) = 1) :
    1 + p = 2^((1+p).factorization 2) := by
  have := Nat.ordProj_mul_ordCompl_eq_self (1+p) 2
  rw [h, mul_one] at this
  exact this.symm

/-- The odd half of 1 + x is smaller than x for odd x ≥ 3. -/
theorem half_lt {x : ℕ} (hx : Odd x) (x3 : 3 ≤ x) : ordCompl[2] (1+x) < x := by
  obtain ⟨y, rfl⟩ := hx
  have shift : 1 + (2*y+1) = 2^1*(y+1) := by ring
  rw [shift, Nat.ordCompl_self_pow_mul _ _ Nat.prime_two]
  have := Nat.ordCompl_le (y+1) 2
  omega

theorem mersenne_exp_prime {x j : ℕ} (hx : x.Prime) (e : 1 + x = 2^j) : j.Prime := by
  have hform : x = mersenne j := by unfold mersenne; omega
  exact Nat.Prime.of_mersenne (hform ▸ hx)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H2_R2_H1_R1.H2 := by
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
        ∃ m : ℕ, q = 2^29*m+1 ∧ 2 ^ (t - 27) ∣ m ∧ max 29 (max c M₁) < m ∧
          (∀ j < 28, 2^(j+1)*m+1 ∈ S) ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ m) ∧
          ¬ (m+1).Prime ∧ Squarefree (m+1) ∧
          (∀ p ∈ (m+1).primeFactors, max c M₁ < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            ∀ n : ℕ, 1 ≤ n → n ≤ 29 → ¬ p ∣ 2^n-1) ∧
          (∃ p ∈ (m+1).primeFactors, ∀ j : ℕ, 1 + p ≠ 2^j) ∧
(∃ p ∈ (m+1).primeFactors, ∃ j : ℕ, 1 + p = 2^j ∧ 29 < j ∧ j.Prime ∧ 31 ≤ j) ∧
          ∃ p ∈ (m+1).primeFactors, ∃ x j : ℕ, (∀ i : ℕ, 1 + p ≠ 2^i) ∧ j.Prime ∧ 1 + x = 2^j ∧
            x ∈ S ∧ max c M₁ < x ∧ ¬ x ∣ 2^a+1 ∧ x ∣ ordCompl[2] (1+p))
  let A₂ := S.filter (fun q => q ∣ F ∧
        ∃ m : ℕ, q = 2^29*m+1 ∧ 2 ^ (t - 27) ∣ m ∧ max 29 (max c M₂) < m ∧
          (∀ j < 28, 2^(j+1)*m+1 ∈ S) ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ m) ∧
          ¬ (m+1).Prime ∧ Squarefree (m+1) ∧
          (∀ p ∈ (m+1).primeFactors, max c M₂ < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            ∀ n : ℕ, 1 ≤ n → n ≤ 29 → ¬ p ∣ 2^n-1) ∧
          (∃ p ∈ (m+1).primeFactors, ∀ j : ℕ, 1 + p ≠ 2^j) ∧
(∃ p ∈ (m+1).primeFactors, ∃ j : ℕ, 1 + p = 2^j ∧ 29 < j ∧ j.Prime ∧ 31 ≤ j) ∧
          ∃ p ∈ (m+1).primeFactors, ∃ y x j : ℕ, (∀ i : ℕ, 1 + p ≠ 2^i) ∧ j.Prime ∧ 1 + x = 2^j ∧
            y ∈ S ∧ max c M₂ < y ∧ ¬ y ∣ 2^a+1 ∧ y ∣ ordCompl[2] (1+p) ∧
            Relation.TransGen (fun w z => w ∈ S ∧ z ∈ S ∧ max c M₂ < z ∧ ¬ z ∣ 2^a+1 ∧
              z ∣ ordCompl[2] (1+w)) y x)
  change A₁.card ≤ K₁ at hK₁
  change A₂.card ≤ K₂ at hK₂
  have pc : c ≤ Z := le_max_left ..
  have z1 : max c M₁ ≤ Z := max_le pc ((le_max_left M₁ M₂).trans (le_max_right ..))
  have z2 : max c M₂ ≤ Z := max_le pc ((le_max_right M₁ M₂).trans (le_max_right ..))
  have m1 : max 29 (max c M₁) ≤ max 29 (max c M) :=
    max_le_max_left 29 (max_le_max_left c (le_max_left M₁ M₂))
  have m2 : max 29 (max c M₂) ≤ max 29 (max c M) :=
    max_le_max_left 29 (max_le_max_left c (le_max_right M₁ M₂))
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
  -- the feeding forest
  let E := fun w x : ℕ => w ∈ S ∧ x ∈ S ∧ x ∣ d w
  have par (x w₁ w₂ : ℕ) (xs : x ∈ S) (s1 : w₁ ∈ S) (s2 : w₂ ∈ S)
      (d1 : x ∣ d w₁) (d2 : x ∣ d w₂) : w₁ = w₂ := by
    have nc : ¬ x ∣ c := fun h => (hp x xs).2 (dvd_mul_of_dvd_right h _)
    have one := demand_budget hc.pos.ne' prime pos div (prime x xs)
    rw [Nat.factorization_eq_zero_of_not_dvd nc] at one
    have le1 : (S.filter (fun r => x ∣ d r)).card ≤ 1 := by
      split at one <;> omega
    exact Finset.card_le_one.mp le1 _ (Finset.mem_filter.mpr ⟨s1, d1⟩) _
      (Finset.mem_filter.mpr ⟨s2, d2⟩)
  have fed (q w : ℕ) (qs : q ∈ S) (qd : q ∣ 2^a+1) (qz : Z < q) (ws : w ∈ S)
      (h : q ∣ d w) : False := by
    have sep : (2^a+1) * q ∣ c * ∏ p ∈ S, p :=
      (Nat.mul_dvd_mul_left _ h).trans (separate w ws)
    have big : ∀ p ∈ q.primeFactors, c ≤ Z ∧ Z < p := by
      intro p hp'
      rw [(prime q qs).primeFactors, Finset.mem_singleton] at hp'
      exact ⟨pc, hp' ▸ qz⟩
    have := (half_support (seed := 2^a+1) (h := q) hc.pos.ne' (by positivity)
      (prime q qs).ne_zero prime sep big).2 q
      (Nat.mem_primeFactors.mpr ⟨prime q qs, dvd_refl _, (prime q qs).ne_zero⟩)
    exact this.2.2 qd
  have root_unique : ∀ q₁ x : ℕ, Relation.ReflTransGen E q₁ x →
      q₁ ∈ S → q₁ ∣ 2^a+1 → Z < q₁ →
      ∀ q₂ : ℕ, Relation.ReflTransGen E q₂ x → q₂ ∈ S → q₂ ∣ 2^a+1 → Z < q₂ → q₁ = q₂ := by
    intro q₁ x hx
    induction hx with
    | refl =>
      intro s1 d1 z1' q₂ h2 _ _ _
      rcases Relation.ReflTransGen.cases_tail h2 with h | ⟨w, -, e⟩
      · exact h
      · exact (fed q₁ w s1 d1 z1' e.1 e.2.2).elim
    | @tail w x' _ hwx ih =>
      intro s1 d1 z1' q₂ h2 s2 d2 z2'
      rcases Relation.ReflTransGen.cases_tail h2 with h | ⟨w', hw', e⟩
      · subst h
        exact (fed x' w s2 d2 z2' hwx.1 hwx.2.2).elim
      · have := par x' w w' hwx.2.1 hwx.1 e.1 hwx.2.2 e.2.2
        subst this
        exact ih s1 d1 z1' q₂ hw' s2 d2 z2'
  let X := S.filter (fun q => q ∣ 2^a+1 ∧ Z < q ∧ ∃ x ∈ B, Relation.ReflTransGen E q x)
  have hX : X.card ≤ B.card := by
    apply Finset.card_le_card_of_forall_subsingleton (fun q x => Relation.ReflTransGen E q x)
    · intro q hq
      obtain ⟨-, -, -, x, xB, hr⟩ := Finset.mem_filter.mp hq
      exact ⟨x, xB, hr⟩
    · intro x _ y hy z hz
      obtain ⟨yX, ry⟩ := hy
      obtain ⟨zX, rz⟩ := hz
      obtain ⟨ys, yd, yz, -⟩ := Finset.mem_filter.mp yX
      obtain ⟨zs, zd, zz, -⟩ := Finset.mem_filter.mp zX
      exact root_unique y x ry ys yd yz z rz zs zd zz
  have incl : S.filter (fun q => q ∣ F ∧
        ∃ m : ℕ, q = 2^29*m+1 ∧ 2 ^ (t - 27) ∣ m ∧ max 29 (max c M) < m ∧
          (∀ j < 28, 2^(j+1)*m+1 ∈ S) ∧
          (∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ m) ∧
          ¬ (m+1).Prime ∧ Squarefree (m+1) ∧
          (∀ p ∈ (m+1).primeFactors, max c M < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
            ∀ n : ℕ, 1 ≤ n → n ≤ 29 → ¬ p ∣ 2^n-1) ∧
          (∃ p ∈ (m+1).primeFactors, ∀ j : ℕ, 1 + p ≠ 2^j) ∧
∃ p ∈ (m+1).primeFactors, ∃ j : ℕ, 1 + p = 2^j ∧ 29 < j ∧ j.Prime ∧ 31 ≤ j) ⊆ X ∪ (A₁ ∪ A₂) := by
    intro q qh
    obtain ⟨qs, qf, m, qm, hdv, hlt, chain, six, np, sf, fork, ⟨p', p'f, nm⟩, mrs⟩ := Finset.mem_filter.mp qh
    have two : 2 ∣ m := (pow_dvd_pow 2 (by omega : 1 ≤ t - 27)).trans (by simpa using hdv)
    have top : 2^29*m+1 ∈ S := qm ▸ qs
    have mem (e : ℕ) (e1 : 1 ≤ e) (e29 : e ≤ 29) : 2^e*m+1 ∈ S := by
      rcases e29.eq_or_lt with h | h
      · rw [h]; exact top
      · have := chain (e-1) (by omega)
        rwa [Nat.sub_add_cancel e1] at this
    have qz : Z < q := by
      have : m ≤ 2^29*m := Nat.le_mul_of_pos_left m (by positivity)
      have : Z ≤ max 29 (max c M) := le_max_right ..
      omega
    have reach_chain : ∀ l : ℕ, l ≤ 28 → Relation.ReflTransGen E q (2^(29-l)*m+1) := by
      intro l
      induction l with
      | zero =>
        intro _
        rw [Nat.sub_zero, ← qm]
      | succ l ih =>
        intro hl
        refine (ih (by omega)).tail ⟨mem _ (by omega) (by omega), mem _ (by omega) (by omega), ?_⟩
        have lodd : Odd (2^(29-(l+1))*m+1) := by
          apply Even.add_one
          exact (even_iff_two_dvd.mpr two).mul_left _
        have ex : 29-l = (29-(l+1))+1 := by omega
        show 2^(29-(l+1))*m+1 ∣ ordCompl[2] (1 + (2^(29-l)*m+1))
        rw [ex, odd_half lodd]
    have reach_r : Relation.ReflTransGen E q (2^1*m+1) := reach_chain 28 le_rfl
    have hne : m+1 ≠ 1 := by omega
    have mo : Odd (2^0*m+1) := by
      apply Even.add_one
      exact (even_iff_two_dvd.mpr two).mul_left _
    have reach_p : Relation.ReflTransGen E q p' := reach_r.tail ⟨mem 1 le_rfl (by norm_num),
      (fork p' p'f).2.1, by
      show p' ∣ ordCompl[2] (1 + (2^(0+1)*m+1))
      rw [odd_half mo]
      simpa using Nat.dvd_of_mem_primeFactors p'f⟩
    -- walk down from p
    let R := fun w y : ℕ => w ∈ S ∧ y ∈ S ∧ Z < y ∧ ¬ y ∣ 2^a+1 ∧ y ∣ ordCompl[2] (1+w)
    have descend : ∀ x : ℕ, x ∈ S → Z < x → ¬ x ∣ 2^a+1 → Relation.ReflTransGen E q x →
        (∃ y ∈ B, Relation.ReflTransGen E q y) ∨
        (∃ y, Relation.ReflTransGen R x y ∧ ordCompl[2] (1+y) = 1) := by
      intro x
      induction x using Nat.strong_induction_on with
      | _ x ih =>
        intro xs xz xn rq
        by_cases xB : x ∈ B
        · exact Or.inl ⟨x, xB, rq⟩
        have cleanH := half_support (seed := 2^a+1) (h := d x) hc.pos.ne'
          (by positivity) (pos _ xs) prime (separate _ xs)
          (fun r hr => ⟨pc, hclean _ xs xB r hr⟩)
        by_cases one : d x = 1
        · exact Or.inr ⟨x, Relation.ReflTransGen.refl, one⟩
        obtain ⟨r, rp, rd⟩ := Nat.exists_prime_and_dvd one
        have rmem : r ∈ (d x).primeFactors := Nat.mem_primeFactors.mpr ⟨rp, rd, pos _ xs⟩
        obtain ⟨rz, rs', rn⟩ := cleanH.2 r rmem
        have x3 : 3 ≤ x := by
          have := (prime x xs).two_le
          have := odd x xs
          omega
        have lt : r < x := (Nat.le_of_dvd (Nat.pos_of_ne_zero (pos _ xs)) rd).trans_lt
          (half_lt ((prime x xs).odd_of_ne_two (odd x xs)) x3)
        rcases ih r lt rs' rz rn (rq.tail ⟨xs, rs', rd⟩) with h | ⟨y, hy, hy1⟩
        · exact Or.inl h
        · exact Or.inr ⟨y, Relation.ReflTransGen.head ⟨xs, rs', rz, rn, rd⟩ hy, hy1⟩
    rcases descend p' (fork p' p'f).2.1 (fork p' p'f).1 (fork p' p'f).2.2.1 reach_p with
      ⟨y, yB, ry⟩ | ⟨y, ry, y1⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨qs, qf.trans Fdvd, qz, y, yB, ry⟩)
    apply Finset.mem_union_right
    have lift (Mv : ℕ) (zv : max c Mv ≤ Z) : ∀ x z : ℕ, Relation.TransGen R x z →
        Relation.TransGen (fun w y => w ∈ S ∧ y ∈ S ∧ max c Mv < y ∧ ¬ y ∣ 2^a+1 ∧
          y ∣ ordCompl[2] (1+w)) x z := by
      intro x z h
      induction h with
      | single h => exact Relation.TransGen.single ⟨h.1, h.2.1, zv.trans_lt h.2.2.1, h.2.2.2⟩
      | tail _ h ih => exact Relation.TransGen.tail ih ⟨h.1, h.2.1, zv.trans_lt h.2.2.1, h.2.2.2⟩
    have mrs1 := mrs
    have mrs2 := mrs
    rcases Relation.ReflTransGen.cases_head ry with hpy | ⟨w, hw, hwy⟩
    · subst hpy
      exact (nm _ (mersenne_of_half y1)).elim
    have ys : y ∈ S := by
      rcases Relation.ReflTransGen.cases_tail hwy with h | ⟨_, _, h⟩
      · exact h ▸ hw.2.1
      · exact h.2.1
    have jp := mersenne_exp_prime (prime y ys) (mersenne_of_half y1)
    rcases Relation.ReflTransGen.cases_head hwy with hwy' | ⟨w', hw', hw'y⟩
    · apply Finset.mem_union_left
      subst hwy'
      obtain ⟨p, pf, j, e, jb, jpp, j31⟩ := mrs1
      exact Finset.mem_filter.mpr ⟨qs, qf, m, qm, hdv, m1.trans_lt hlt, chain, six, np, sf,
          fun p pf => ⟨z1.trans_lt (fork p pf).1, (fork p pf).2⟩,
        ⟨p', p'f, nm⟩, ⟨p, pf, j, e, jb, jpp, j31⟩, p', p'f, w, _, nm, jp, mersenne_of_half y1, hw.2.1,
        z1.trans_lt hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2⟩
    · apply Finset.mem_union_right
      obtain ⟨p, pf, j, e, jb, jpp, j31⟩ := mrs2
      exact Finset.mem_filter.mpr ⟨qs, qf, m, qm, hdv, m2.trans_lt hlt, chain, six, np, sf,
          fun p pf => ⟨z2.trans_lt (fork p pf).1, (fork p pf).2⟩,
        ⟨p', p'f, nm⟩, ⟨p, pf, j, e, jb, jpp, j31⟩, p', p'f, w, y, _, nm, jp, mersenne_of_half y1, hw.2.1,
        z2.trans_lt hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2,
        lift M₂ z2 w y (Relation.TransGen.head' hw' hw'y)⟩
  have bb : B.card ≤ budget := hB
  exact (Finset.card_le_card incl).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add (hX.trans bb) ((Finset.card_union_le ..).trans (Nat.add_le_add hK₁ hK₂))))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H2_R2_H1_R1_H2_R1
