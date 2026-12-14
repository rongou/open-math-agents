import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R3_H2_R2

open scoped BigOperators Classical

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R3_H2_R2_H2_R2

private theorem prime_dvd_product {p : ℕ} (hp : p.Prime)
    (T : Finset ℕ) (f : ℕ → ℕ) :
    p ∣ (∏ q ∈ T, f q) ↔ ∃ q ∈ T, p ∣ f q := by
  induction T using Finset.induction_on with
  | empty =>
      have hn : ¬ p ∣ 1 := by
        intro hd
        have hle := Nat.le_of_dvd (by omega : 0 < (1 : ℕ)) hd
        have hp₂ := hp.two_le
        omega
      simp [hn]
  | @insert q T hq ih =>
      rw [Finset.prod_insert hq, hp.dvd_mul, ih]
      constructor
      · rintro (hd | ⟨r, hr, hd⟩)
        · exact ⟨q, Finset.mem_insert_self _ _, hd⟩
        · exact ⟨r, Finset.mem_insert_of_mem hr, hd⟩
      · rintro ⟨r, hr, hd⟩
        rcases Finset.mem_insert.mp hr with rfl | hr
        · exact Or.inl hd
        · exact Or.inr ⟨r, hr, hd⟩

private theorem child_lt {b p q : ℕ} (hb : 2 ∣ b)
    (hp : p.Prime) (hpb : ¬ p ∣ b) (hq : q.Prime) (hqb : ¬ q ∣ b)
    (hd : p ∣ 1 + q) : p < q := by
  have outside_odd (r : ℕ) (hr : r.Prime) (hrb : ¬ r ∣ b) : ¬ 2 ∣ r := by
    intro hd₂
    rcases (Nat.dvd_prime hr).mp hd₂ with h | h
    · omega
    · exact hrb (h ▸ hb)
  have hqmod : q % 2 ≠ 0 := by
    simpa only [Nat.dvd_iff_mod_eq_zero] using outside_odd q hq hqb
  have hEven : 2 ∣ 1 + q := by
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  obtain ⟨k, hk⟩ := hd
  have hk₀ : k ≠ 0 := by
    intro h
    simp only [h, mul_zero] at hk
    omega
  have hk₁ : k ≠ 1 := by
    intro h
    have he : 1 + q = p := by simpa [h] using hk
    exact outside_odd p hp hpb (he ▸ hEven)
  have hle := Nat.mul_le_mul_left p (show 2 ≤ k by omega)
  rw [← hk, Nat.mul_two] at hle
  have hp₂ := hp.two_le
  omega

private theorem prime_product_factors (T : Finset ℕ) (p : ℕ) :
    (∀ q ∈ T, q.Prime) →
      (∏ q ∈ T, q).factorization p = (if p ∈ T then 1 else 0) := by
  induction T using Finset.induction_on with
  | empty =>
      intro _
      simp
  | @insert q T hq ih =>
      intro hT
      have hprime := hT q (Finset.mem_insert_self _ _)
      have htail : ∀ r ∈ T, r.Prime :=
        fun r hr => hT r (Finset.mem_insert_of_mem hr)
      have hn : (∏ r ∈ T, r) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun r hr => (htail r hr).ne_zero)
      have hf : q.factorization = Finsupp.single q 1 := by
        first
        | exact hprime.factorization
        | exact Nat.factorization_prime hprime
        | exact?
      rw [Finset.prod_insert hq, Nat.factorization_mul hprime.ne_zero hn,
        Finsupp.add_apply, ih htail, hf]
      by_cases hpq : p = q
      · subst p
        simp [hq]
      · simp [Finsupp.single_apply, Finset.mem_insert, hpq, Ne.symm hpq]

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ A : ℕ, ∀ a : ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let R := (Finset.Icc 3 u).filter (fun p => p.Prime ∧ ¬ p ∣ b ∧ p ∣ u)
      let E : ℕ → ℕ → Prop := fun q p => p.Prime ∧ ¬ p ∣ b ∧ p ∣ 1 + q
      let T := (Finset.Icc 3 u).filter
        (fun p => ∃ r ∈ R, Relation.ReflTransGen E r p)
      let L := u * (∏ q ∈ T, (1 + q))
      5 ≤ a → R.card = 1 → 4 ≤ T.card →
      (∀ p : ℕ, p.Prime → p ∣ b → L.factorization p = (2 * b).factorization p) →
      (∀ p ∈ T, L.factorization p = 1) →
      a ≤ A

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ A : ℕ, ∀ a : ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let R := (Finset.Icc 3 u).filter (fun p => p.Prime ∧ ¬ p ∣ b ∧ p ∣ u)
      let E : ℕ → ℕ → Prop := fun q p => p.Prime ∧ ¬ p ∣ b ∧ p ∣ 1 + q
      let T := (Finset.Icc 3 u).filter
        (fun p => ∃ r ∈ R, Relation.ReflTransGen E r p)
      let L := u * (∏ q ∈ T, (1 + q))
      5 ≤ a → 2 ≤ R.card → 4 ≤ T.card →
      (∀ p : ℕ, p.Prime → p ∣ b → L.factorization p = (2 * b).factorization p) →
      (∀ p ∈ T, L.factorization p = 1) →
      a ≤ A

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R3_H2_R2.H2 := by
  intro h1 h2 c hc hcFactors
  obtain ⟨A₁, hA₁⟩ := h1 c hc hcFactors
  obtain ⟨A₂, hA₂⟩ := h2 c hc hcFactors
  refine ⟨max A₁ A₂, ?_⟩
  intro a S
  dsimp only
  intro ha hcard hsub hS heq
  let b := 2 ^ a * c
  let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
  let R := (Finset.Icc 3 u).filter (fun p => p.Prime ∧ ¬ p ∣ b ∧ p ∣ u)
  let E : ℕ → ℕ → Prop := fun q p => p.Prime ∧ ¬ p ∣ b ∧ p ∣ 1 + q
  let T := (Finset.Icc 3 u).filter
    (fun p => ∃ r ∈ R, Relation.ReflTransGen E r p)
  let L := u * (∏ q ∈ T, (1 + q))
  change S ⊆ Finset.Icc 3 u at hsub
  change (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) at hS
  change u * (∏ q ∈ S, (1 + q)) = (2 * b) * (∏ q ∈ S, q) at heq
  have hb₂ : 2 ∣ b := by
    refine ⟨2 ^ (a - 1) * c, ?_⟩
    calc
      b = 2 ^ ((a - 1) + 1) * c :=
        congrArg (fun k : ℕ => 2 ^ k * c) (by omega)
      _ = 2 * (2 ^ (a - 1) * c) := by rw [pow_succ', mul_assoc]
  have avoids_double {p : ℕ} (hp : p.Prime) (hpb : ¬ p ∣ b) :
      ¬ p ∣ 2 * b := by
    intro hd
    exact (hp.dvd_mul.mp hd).elim (fun h => hpb (dvd_trans h hb₂)) hpb
  have mem_iff {p : ℕ} (hp : p.Prime) (hpb : ¬ p ∣ b) :
      p ∈ S ↔ p ∣ u ∨ ∃ q ∈ S, p ∣ 1 + q := by
    calc
      p ∈ S ↔ p ∣ (∏ q ∈ S, q) := by
        rw [prime_dvd_product hp S (fun q => q)]
        constructor
        · intro hin
          exact ⟨p, hin, dvd_refl p⟩
        · rintro ⟨q, hq, hd⟩
          rcases (Nat.dvd_prime (hS q hq).1).mp hd with h | h
          · have hp₂ := hp.two_le
            omega
          · simpa only [h] using hq
      _ ↔ p ∣ (2 * b) * (∏ q ∈ S, q) := by
        constructor
        · intro hd
          exact hp.dvd_mul.mpr (Or.inr hd)
        · intro hd
          exact (hp.dvd_mul.mp hd).resolve_left (avoids_double hp hpb)
      _ ↔ p ∣ u ∨ ∃ q ∈ S, p ∣ 1 + q := by
        rw [← heq, hp.dvd_mul, prime_dvd_product hp S (fun q => 1 + q)]
  have from_seed {r p : ℕ} (hr : r ∈ R) (hpath : Relation.ReflTransGen E r p) :
      p ∈ S := by
    have hrdata : r.Prime ∧ ¬ r ∣ b ∧ r ∣ u := (Finset.mem_filter.mp hr).2
    have hrS : r ∈ S :=
      (mem_iff hrdata.1 hrdata.2.1).mpr (Or.inl hrdata.2.2)
    induction hpath with
    | refl => exact hrS
    | tail _ hstep ih =>
        obtain ⟨hp, hpb, hd⟩ := hstep
        exact (mem_iff hp hpb).mpr (Or.inr ⟨_, ih, hd⟩)
  have has_seed : ∀ n p : ℕ, u - p = n → p ∈ S →
      ∃ r ∈ R, Relation.ReflTransGen E r p := by
    intro n
    first
    | refine Nat.strong_induction_on n ?_
    | refine Nat.strongRecOn n ?_
    intro k ih p hk hpS
    obtain ⟨hp, hpb⟩ := hS p hpS
    rcases (mem_iff hp hpb).mp hpS with hu | ⟨q, hqS, hd⟩
    · have hpR : p ∈ R := Finset.mem_filter.mpr ⟨hsub hpS, hp, hpb, hu⟩
      exact ⟨p, hpR, Relation.ReflTransGen.refl⟩
    · obtain ⟨hq, hqb⟩ := hS q hqS
      have hpq := child_lt hb₂ hp hpb hq hqb hd
      have hqu := (Finset.mem_Icc.mp (hsub hqS)).2
      have hmeasure : u - q < k := by omega
      obtain ⟨r, hr, hpath⟩ := ih (u - q) hmeasure q rfl hqS
      exact ⟨r, hr, hpath.tail ⟨hp, hpb, hd⟩⟩
  have hTS : T = S := by
    ext p
    change p ∈ (Finset.Icc 3 u).filter
      (fun q => ∃ r ∈ R, Relation.ReflTransGen E r q) ↔ p ∈ S
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨_, r, hr, hpath⟩
      exact from_seed hr hpath
    · intro hpS
      exact ⟨hsub hpS, has_seed (u - p) p rfl hpS⟩
  have hL : L = u * (∏ q ∈ S, (1 + q)) := by
    change u * (∏ q ∈ T, (1 + q)) = _
    rw [hTS]
  have hc₀ : c ≠ 0 := by
    obtain ⟨k, hk⟩ := hc
    omega
  have hb₀ : b ≠ 0 := mul_ne_zero (pow_ne_zero _ (by omega)) hc₀
  have h₂b₀ : 2 * b ≠ 0 := mul_ne_zero (by omega) hb₀
  have hprod : (∏ q ∈ S, q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun q hq => (hS q hq).1.ne_zero)
  have counters (p : ℕ) :
      L.factorization p = (2 * b).factorization p + (if p ∈ S then 1 else 0) := by
    rw [hL, heq, Nat.factorization_mul h₂b₀ hprod, Finsupp.add_apply,
      prime_product_factors S p (fun q hq => (hS q hq).1)]
  have hbase (p : ℕ) (_ : p.Prime) (hpb : p ∣ b) :
      L.factorization p = (2 * b).factorization p := by
    have hpS : p ∉ S := fun hs => (hS p hs).2 hpb
    simpa only [if_neg hpS, add_zero] using counters p
  have hvisit (p : ℕ) (hpT : p ∈ T) : L.factorization p = 1 := by
    have hpS : p ∈ S := hTS ▸ hpT
    obtain ⟨hp, hpb⟩ := hS p hpS
    have hn := avoids_double hp hpb
    have hz : (2 * b).factorization p = 0 := by
      first
      | exact Nat.factorization_eq_zero_of_not_dvd hn
      | exact?
    simpa only [hz, if_pos hpS, zero_add] using counters p
  have hsize : 4 ≤ T.card := by
    simpa only [hTS] using hcard
  obtain ⟨p, hpS⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  obtain ⟨r, hr, _⟩ := has_seed (u - p) p rfl hpS
  have hRpos : 0 < R.card := Finset.card_pos.mpr ⟨r, hr⟩
  by_cases hR : R.card = 1
  · exact (hA₁ a ha hR hsize hbase hvisit).trans (le_max_left _ _)
  · have hR₂ : 2 ≤ R.card := by omega
    exact (hA₂ a ha hR₂ hsize hbase hvisit).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R3_H2_R2_H2_R2
