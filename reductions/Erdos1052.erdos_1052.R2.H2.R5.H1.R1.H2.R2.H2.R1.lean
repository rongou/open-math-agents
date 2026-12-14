import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R1_H2_R2_H2_R1

-- Eliminating one prime from the balance determines both that prime and its successor.
def H1 : Prop :=
  ∀ (u v p : ℕ) (S : Finset ℕ), p ∈ S → 0 < u →
    u * (∏ r ∈ S, (1 + r)) = v * ∏ r ∈ S, r →
    let R := S.erase p
    let x := u * ∏ r ∈ R, (1 + r)
    let y := v * ∏ r ∈ R, r
    x < y ∧ (y - x) ∣ x ∧ x / (y - x) = p ∧ y / (y - x) = 1 + p

-- Sieve the remaining primes by the factors already consumed in the shifted product.
-- For an integral prime completion, any nonempty set of unused primes of the
-- indicated residue class must already meet a bounded initial interval.
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ A : ℕ, ∀ a : ℕ, ∀ R : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      let x := u * ∏ r ∈ R, (1 + r)
      let y := (2 * b) * ∏ r ∈ R, r
      let t := x / (y - x)
      let n := y / (y - x)
      5 ≤ a → 3 ≤ R.card → R ⊆ Finset.Icc 3 u →
      (∀ r ∈ R, r.Prime ∧ ¬ r ∣ b) →
      x < y → (y - x) ∣ x → t.Prime → t ∉ R → t ∈ Finset.Icc 3 u → ¬ t ∣ b →
      Odd a → (∀ D : Finset ℕ,
        (∀ d ∈ D, d ∣ a ∧ ∃ l j : ℕ, l.Prime ∧ l % 6 = 5 ∧ d = l ^ (j + 1)) →
        D.card ≤ c.primeFactors.card + c.factorization 3) →
      (∀ q ∈ n.primeFactors.erase 2, q ∈ R ∧ ¬ q ^ 2 ∣ n ∧ q % 3 = 1) →
      (∃ q ∈ R, ¬ q ∣ x) → ∃ q ∈ R, ¬ q ∣ x ∧ q ≤ A

-- At a simple prime in the remaining product, the balance has exactly one
-- copy available. It divides the successor precisely when it is unused in x.
def H3 : Prop :=
  ∀ (x b p : ℕ) (R : Finset ℕ), (∀ r ∈ R, r.Prime ∧ ¬ r ∣ b ∧ r ≠ 2) →
    x * (1 + p) = ((2 * b) * ∏ r ∈ R, r) * p →
    p.Prime → p ∉ R → ∀ q ∈ R, q ∣ 1 + p ↔ ¬ q ∣ x

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R1_H2_R2.H2 := by
  intro eliminate sieve unused c hc powerful
  obtain ⟨A, bound⟩ := sieve c hc powerful
  refine ⟨A, ?_⟩
  intro a S b u ha size interval primes balance odd layers p hp T nonempty internal residues
  let R := S.erase p
  let x := u * ∏ r ∈ R, (1 + r)
  let y := (2 * b) * ∏ r ∈ R, r
  have sub : R ⊆ S := Finset.erase_subset ..
  have out : p ∉ R := by simp [R]
  have pos : 0 < u := Finset.prod_pos (fun q _ => by positivity)
  obtain ⟨lt, dvd, ht, hn⟩ := eliminate u (2*b) p S hp pos balance
  change x < y at lt
  change (y-x) ∣ x at dvd
  change x / (y-x) = p at ht
  change y / (y-x) = 1+p at hn
  have reduced : x * (1+p) = y*p := by
    dsimp only [x,y,R]
    rw [← Finset.prod_erase_mul S (fun r => 1+r) hp,
      ← Finset.prod_erase_mul S (fun r => r) hp] at balance
    simpa only [id_eq, Nat.mul_assoc] using balance
  have iffUnused := unused x b p R (fun r hr => ⟨(primes r (sub hr)).1,
    (primes r (sub hr)).2, by have h := (Finset.mem_Icc.mp (interval (sub hr))).1; omega⟩)
    reduced (primes p hp).1 out
  have inside (q : ℕ) (hq : q ∈ T) : q ∈ R := by
    have d := Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp hq).2
    apply Finset.mem_erase.mpr
    refine ⟨?_, (internal q hq).1⟩
    rintro rfl
    have one : q ∣ 1 := (Nat.dvd_add_left (dvd_refl q)).mp d
    exact (primes q hp).1.not_dvd_one one
  have card : R.card = S.card - 1 := Finset.card_erase_of_mem hp
  have B := bound a R ha (by omega) (sub.trans interval) (fun r hr => primes r (sub hr))
    lt dvd (ht.symm ▸ (primes p hp).1) (ht.symm ▸ out) (ht.symm ▸ interval hp)
    (ht.symm ▸ (primes p hp).2) odd layers
  rw [hn] at B
  obtain ⟨r, hr⟩ := nonempty
  obtain ⟨q, hq, free, small⟩ := B
    (fun z hz => ⟨inside z hz, (internal z hz).2, residues z hz⟩)
    ⟨r, inside r hr, (iffUnused r (inside r hr)).mp
      (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp hr).2)⟩
  refine ⟨q, Finset.mem_erase.mpr ⟨?_, Nat.mem_primeFactors.mpr
    ⟨(primes q (sub hq)).1, (iffUnused q hq).mpr free, by omega⟩⟩, small⟩
  have h := (Finset.mem_Icc.mp (interval (sub hq))).1
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R1_H2_R2_H2_R1
