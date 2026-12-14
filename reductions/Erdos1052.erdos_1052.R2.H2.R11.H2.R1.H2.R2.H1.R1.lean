import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R1_H2_R2

/-! Paths of support primes linked by divisibility of their shifts. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R1_H2_R2_H1_R1

/-- Bound the starting vertices of paths within the set of shifted multiples. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^13 →
    let K := ∏ p ∈ c.primeFactors, (1 + p^c.factorization p)
    (∀ p : ℕ, p.Prime → ¬ p ∣ 2*c → ¬ p^2 ∣ K) →
    ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 ((2^a+1)*K) →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c) →
      (2^a+1)*K*(∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S, q) →
        let T := S.filter (fun q => ∃ p ∈ S, p ∣ 1+q)
        (T.filter (fun q => ¬ ∃ p ∈ T, p < q ∧ p ∣ 1+q)).card ≤ B

/-- Bound the length of an increasing chain of support primes linked by shifts. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^13 →
    let K := ∏ p ∈ c.primeFactors, (1 + p^c.factorization p)
    (∀ p : ℕ, p.Prime → ¬ p ∣ 2*c → ¬ p^2 ∣ K) →
    ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 ((2^a+1)*K) →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c) →
      (2^a+1)*K*(∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S, q) →
        ∀ (v : ℕ → ℕ) (n : ℕ), (∀ i ≤ n, v i ∈ S) →
          (∀ i < n, v i < v (i+1) ∧ v i ∣ 1+v (i+1)) → n ≤ B

/-- A squarefree support factor outside the core cannot occur in two shifts. -/
lemma uniqueShift :
  ∀ (u b : ℕ) (S : Finset ℕ), 0 < b → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u * (∏ q ∈ S, (1+q)) = b * ∏ q ∈ S, q →
    ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ∣ 1+q → p ∣ 1+r → q = r := by
  intro u b S _ primes bal p hp q hq r hr hqdiv hrdiv
  by_contra ne
  have hr' : r ∈ S.erase q := Finset.mem_erase.mpr ⟨Ne.symm ne,hr⟩
  have square : p*p ∣ ∏ i ∈ S, (1+i) := by
    rw [← Finset.mul_prod_erase S (fun i => 1+i) hq,
      ← Finset.mul_prod_erase (S.erase q) (fun i => 1+i) hr', ← Nat.mul_assoc]
    exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul hqdiv hrdiv) _
  have twice := square.trans (dvd_mul_left (∏ i ∈ S, (1+i)) u)
  rw [bal, ← Finset.mul_prod_erase S (fun i => i) hp] at twice
  have cancel : p*p ∣ p*(b * ∏ i ∈ S.erase p, i) := by
    simpa only [id_eq, mul_left_comm b p] using twice
  have pp := (primes p hp).1
  rcases pp.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left pp.pos cancel) with hb | h
  · exact (primes p hp).2 hb
  · obtain ⟨i,hi,hd⟩ := (pp.prime.dvd_finsetProd_iff id).mp h
    obtain ⟨hne,hi⟩ := Finset.mem_erase.mp hi
    exact hne (((Nat.dvd_prime (primes i hi).1).mp hd).resolve_left pp.ne_one).symm

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R1_H2_R2.H1 := by
  classical
  intro starts length c hc powerful exc K sieve
  obtain ⟨B, hB⟩ := starts c hc powerful exc sieve
  obtain ⟨D, hD⟩ := length c hc powerful exc sieve
  refine ⟨B * (D+1), ?_⟩
  intro a S ha hs sub primes bal
  let T := S.filter (fun q => ∃ p ∈ S, p ∣ 1+q)
  let L := T.filter (fun q => ¬ ∃ p ∈ T, p < q ∧ p ∣ 1+q)
  have memS {p} (hp : p ∈ T) : p ∈ S := (Finset.mem_filter.mp hp).1
  have hb : ∀ p ∈ S, Nat.Prime p ∧ ¬ p ∣ 2*(2^a*c) := by
    intro p hp
    obtain ⟨pp, hn⟩ := primes p hp
    refine ⟨pp, fun hd => ?_⟩
    rcases pp.dvd_mul.mp hd with h | h
    · apply hn
      exact dvd_mul_of_dvd_left (h.trans (dvd_pow_self 2 (by omega : a ≠ 0))) c
    · exact hn h
  have hcpos : 0 < c := by obtain ⟨k,h⟩ := hc; omega
  have hu := uniqueShift ((2^a+1)*K) (2*(2^a*c)) S (by positivity) hb bal
  let f (p : ℕ) := if h : ∃ q ∈ T, p ∣ 1+q then h.choose else p
  have next {p q} (hp : p ∈ T) (hq : q ∈ T) (hd : p ∣ 1+q) : f p = q := by
    have h : ∃ r ∈ T, p ∣ 1+r := ⟨q,hq,hd⟩
    simp only [f, dif_pos h]
    exact hu p (memS hp) _ (memS h.choose_spec.1) q (memS hq) h.choose_spec.2 hd
  have path : ∀ q ∈ T, ∃ x ∈ L, ∃ n : ℕ, f^[n] x = q ∧
      (∀ i ≤ n, f^[i] x ∈ T) ∧
      (∀ i < n, f^[i] x < f^[i+1] x ∧ f^[i] x ∣ 1+f^[i+1] x) := by
    intro q
    induction q using Nat.strong_induction_on with
    | h q ih =>
      intro hq
      by_cases pred : ∃ p ∈ T, p < q ∧ p ∣ 1+q
      · obtain ⟨p,hp,lt,hd⟩ := pred
        obtain ⟨x,hx,n,en,verts,edges⟩ := ih p lt hp
        have last : f^[n+1] x = q := by
          rw [Function.iterate_succ_apply', en, next hp hq hd]
        refine ⟨x,hx,n+1,last,?_,?_⟩
        · intro i hi
          rcases Nat.eq_or_lt_of_le hi with rfl | hi
          · rwa [last]
          · exact verts i (by omega)
        · intro i hi
          by_cases e : i = n
          · subst i
            rw [last, en]
            exact ⟨lt, hd⟩
          · exact edges i (by omega)
      · refine ⟨q,Finset.mem_filter.mpr ⟨hq,pred⟩,0,rfl,?_,by simp⟩
        intro i hi
        simpa [show i = 0 by omega] using hq
  let pairs := L ×ˢ Finset.range (D+1)
  have cover : T ⊆ pairs.image (fun z => f^[z.2] z.1) := by
    intro q hq
    obtain ⟨x,hx,n,en,verts,edges⟩ := path q hq
    have hn := hD a S ha hs sub primes bal (fun i => f^[i] x) n
      (fun i hi => memS (verts i hi)) edges
    exact Finset.mem_image.mpr ⟨(x,n),Finset.mem_product.mpr
      ⟨hx,Finset.mem_range.mpr (by omega)⟩,en⟩
  calc
    T.card ≤ _ := Finset.card_le_card cover
    _ ≤ pairs.card := Finset.card_image_le
    _ = L.card * (D+1) := by simp [pairs]
    _ ≤ B * (D+1) := Nat.mul_le_mul_right _ (hB a S ha hs sub primes bal)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R1_H2_R2_H1_R1
