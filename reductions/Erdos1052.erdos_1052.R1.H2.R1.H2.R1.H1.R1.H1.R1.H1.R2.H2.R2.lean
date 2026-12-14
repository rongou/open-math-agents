import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2

/-!
Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.R2 of step
Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.
Credit: @perturbedmuffin

Bounded number of prime factors bounds the exponent of two (Subbarao and Warren).
Unitary perfection reads ∏ (1 + p ^ e(p)) = 2 * ∏ p ^ e(p), that is
1 * ∏ (1 + x) = 2 * ∏ x over the list of prime-power components x of n.
When that list has at most K entries, peeling off its least entry bounds every entry,
in particular 2 ^ a, by a constant depending only on K (bounded_length), and then
a / 2 ^ r ≤ a is bounded too. The prime factors are split by their residue modulo 4,
the classes of the 2-ledger (a simple prime 1 mod 4 spends one factor 2, a prime
3 mod 4 at least two); |S| ≤ 44 is already a hypothesis of the branch.
  * H1: for fixed z and r, the number of prime factors 3 mod 4 is bounded;
  * H2: once that number is at most K, the number of prime factors 1 mod 4 is bounded
    (H2 omits the last clause about S.card ≤ 2 of the step, to stay within the length
    limit; it is therefore slightly stronger).
The peeling lemmas product_estimate, product_le_shift, minimum_bound and bounded_length
are copied from the merged reduction Erdos1052.erdos_1052.R2.H2.R4.H1.R3 (credit @bennybuoy).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R2

/-- For fixed z and r, the number of prime factors congruent to 3 modulo 4 is bounded. -/
def H1 : Prop := ∀ z r : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 44 → z ∈ S → (∀ w ∈ S, z ≤ w) →
    2100 ≤ z → z < 1100108 →
    padicValNat 2 (padicValNat 2 n) = r →
    let D := ((Nat.fermatNumber r).primeFactors.filter (fun q => q % 3 = 2))
    D.Nonempty → D ⊆ S →
    (∀ q ∈ D, Even (n.factorization q)) →
    (S \ D).card ≤ 43 → (r = 12 → 8 ≤ S.card) →
    let e := n.factorization 65537
    (r = 4 → 16 ∣ e ∧ e % 64 ≠ 32 ∧
      e % 128 ≠ 64 ∧ (S.card ≤ 2 →
        8192 ∣ e ∧ 65537^8192 ≤ n)) →
    (S.card ≤ 2 →
      (r = 4 → ¬ 65537 ∣ padicValNat 2 n) ∧ r ≠ 6 ∧
      (15 ≤ r → Nat.Coprime (padicValNat 2 n) (2^padicValNat 2 n+1)) ∧
      (r = 4 →
        (¬ 3967 ∣ n → ∃ p : ℕ, p.Prime ∧ 2735 ≤ p ∧ p ≠ 65537 ∧ S = {p,65537} ∧
          (p%3=1 → p ≤ 30862) ∧ (p%3≠1 → p ≤ 15433)) ∧
        (let A := (65537^e+1)/2
         (∀ p : ℕ, p.Prime → p ∣ A → n.factorization p = 1 ∧ 49152 ∣ p-1) ∧
           Squarefree A ∧ A ∣ n ∧ Nat.Coprime A (n/A) ∧ Nat.Coprime A e ∧
           Nat.Coprime A (2^padicValNat 2 n+1) ∧ 65537^e*A ∣ n ∧
           65537^8192*((65537^8192+1)/2) ≤ n))) →
    (n.primeFactors.filter (· % 4 = 3)).card ≤ K

/-- For fixed z and r, with at most K prime factors congruent to 3 modulo 4, the number of
prime factors congruent to 1 modulo 4 is bounded. -/
def H2 : Prop := ∀ z r K : ℕ, ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 44 → z ∈ S → (∀ w ∈ S, z ≤ w) →
    2100 ≤ z → z < 1100108 →
    padicValNat 2 (padicValNat 2 n) = r →
    let D := ((Nat.fermatNumber r).primeFactors.filter (fun q => q % 3 = 2))
    D.Nonempty → D ⊆ S →
    (∀ q ∈ D, Even (n.factorization q)) →
    (S \ D).card ≤ 43 → (r = 12 → 8 ≤ S.card) →
    let e := n.factorization 65537
    (r = 4 → 16 ∣ e ∧ e % 64 ≠ 32 ∧
      e % 128 ≠ 64 ∧ (S.card ≤ 2 →
        8192 ∣ e ∧ 65537^8192 ≤ n)) →
    (n.primeFactors.filter (· % 4 = 3)).card ≤ K →
    (n.primeFactors.filter (· % 4 = 1)).card ≤ L

/-- The relative excess of the shifted product is controlled by its smallest entry. -/
lemma product_estimate (m : ℕ) (X : List ℕ)
    (hm : ∀ x ∈ X, m ≤ x) (positive : ∀ x ∈ X, 0 < x) :
    m * (X.map (fun x => 1 + x)).prod ≤ (m + 3 ^ X.length) * X.prod := by
  induction X with
  | nil => simp
  | cons y Y ih =>
    have hy : m ≤ y := hm y (by simp)
    have yp : 0 < y := positive y (by simp)
    have rest := ih (fun x hx => hm x (List.mem_cons_of_mem _ hx))
      (fun x hx => positive x (List.mem_cons_of_mem _ hx))
    let V := 3 ^ Y.length
    have vp : 0 < V := by dsimp [V]; positivity
    have error : m + V ≤ 2 * V * y := calc
      m + V ≤ y + V := Nat.add_le_add_right hy V
      _ ≤ V*y + V*y := Nat.add_le_add (Nat.le_mul_of_pos_left y vp) (Nat.le_mul_of_pos_right V yp)
      _ = 2 * V * y := by ring
    have factor : (1+y) * (m+V) ≤ (m+3*V)*y := by nlinarith only [error]
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    change m * ((1+y) * (Y.map (fun x => 1+x)).prod) ≤ (m+V*3)*(y*Y.prod)
    calc
      _ = (1+y) * (m * (Y.map (fun x => 1+x)).prod) := by ring
      _ ≤ (1+y) * ((m+V)*Y.prod) := Nat.mul_le_mul_left _ rest
      _ = ((1+y)*(m+V))*Y.prod := by ring
      _ ≤ ((m+3*V)*y)*Y.prod := Nat.mul_le_mul_right _ factor
      _ = _ := by ring

lemma product_le_shift (X : List ℕ) :
    X.prod ≤ (X.map (fun x => 1+x)).prod := by
  induction X with
  | nil => simp
  | cons x X ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul (by omega) ih

lemma minimum_bound {P Q m : ℕ} {X : List ℕ}
    (hP : 0 < P) (mem : m ∈ X) (least : ∀ x ∈ X, m ≤ x)
    (positive : ∀ x ∈ X, 0 < x)
    (balance : P * (X.map (fun x => 1+x)).prod = Q * X.prod) :
    m ≤ P * 3 ^ X.length := by
  have denom : 0 < X.prod := List.prod_pos positive
  have strict : X.prod < (X.map (fun x => 1+x)).prod := by
    cases X with
    | nil => simp at mem
    | cons y Y =>
      have rest : 0 < Y.prod := List.prod_pos (fun x hx => positive x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.prod_cons]
      exact (Nat.mul_lt_mul_of_pos_right (show y < 1+y by omega) rest).trans_le
        (Nat.mul_le_mul_left _ (product_le_shift Y))
  have ratio : P < Q := by
    by_contra! h
    have lo := Nat.mul_lt_mul_of_pos_left strict hP
    have hi := Nat.mul_le_mul_right X.prod h
    omega
  have estimate := product_estimate m X least positive
  have cancel : m * Q ≤ P * (m + 3 ^ X.length) := by
    apply Nat.le_of_mul_le_mul_right _ denom
    calc
      (m*Q)*X.prod = m*(Q*X.prod) := by ring
      _ = P*(m*(X.map (fun x => 1+x)).prod) := by rw [← balance]; ring
      _ ≤ P*((m + 3 ^ X.length)*X.prod) := Nat.mul_le_mul_left P estimate
      _ = (P * (m + 3 ^ X.length))*X.prod := by ring
  have comparison := (Nat.mul_le_mul_left m (Nat.succ_le_of_lt ratio)).trans cancel
  nlinarith only [comparison]

/-- The bound can be chosen uniformly for all numerators P ≤ A and all Q. -/
lemma bounded_length (K A : ℕ) : ∃ M : ℕ,
    ∀ P Q : ℕ, 0 < P → P ≤ A → ∀ X : List ℕ, X.length ≤ K →
    (∀ x ∈ X, 0 < x) → P * (X.map (fun x => 1+x)).prod = Q * X.prod →
    ∀ x ∈ X, x ≤ M := by
  induction K generalizing A with
  | zero =>
    refine ⟨0, ?_⟩
    intro P Q hP hA X len pos bal x hx
    have : X = [] := List.length_eq_zero_iff.mp (by omega)
    simp [this] at hx
  | succ K ih =>
    let L := A * 3 ^ (K+1)
    obtain ⟨M, peel⟩ := ih (A*(1+L))
    refine ⟨max L M, ?_⟩
    intro P Q hP hA X len pos bal x hx
    obtain ⟨m, hm, least⟩ := X.toFinset.exists_min_image id ⟨x, List.mem_toFinset.mpr hx⟩
    have member := List.mem_toFinset.mp hm
    have small : m ≤ L := (minimum_bound hP member
      (fun t ht => least t (List.mem_toFinset.mpr ht)) pos bal).trans
      (Nat.mul_le_mul hA (Nat.pow_le_pow_right (by decide : 0 < 3) len))
    let Y := X.erase m
    have perm : X.Perm (m :: Y) := List.perm_cons_erase member
    have remLen : Y.length ≤ K := by
      have h := perm.length_eq
      simp only [List.length_cons] at h
      omega
    have remPos : ∀ y ∈ Y, 0 < y :=
      fun y hy => pos y (perm.mem_iff.mpr (List.mem_cons_of_mem _ hy))
    have remBal : (P*(1+m)) * (Y.map (fun t => 1+t)).prod = (Q*m)*Y.prod := by
      have hp := (perm.map (fun t => 1+t)).prod_eq
      have hq := perm.prod_eq
      rw [hp,hq] at bal
      simp only [List.map_cons,List.prod_cons] at bal
      simpa only [Nat.mul_assoc] using bal
    rcases List.mem_cons.mp (perm.mem_iff.mp hx) with eq | tail
    · exact eq ▸ small.trans (Nat.le_max_left L M)
    · exact (peel _ _ (Nat.mul_pos hP (by omega)) (Nat.mul_le_mul hA (by omega))
        Y remLen remPos remBal x tail).trans (Nat.le_max_right L M)

/-- Every prime factor of n is 2 or an odd prime congruent to 1 or 3 modulo 4. -/
lemma card_primeFactors_le_mod4 (n : ℕ) :
    n.primeFactors.card ≤ 1 + (n.primeFactors.filter (· % 4 = 3)).card +
      (n.primeFactors.filter (· % 4 = 1)).card := by
  have hsub : n.primeFactors ⊆ insert 2 (n.primeFactors.filter (· % 4 = 3) ∪
      n.primeFactors.filter (· % 4 = 1)) := by
    intro p hp
    rcases eq_or_ne p 2 with rfl | hp2
    · exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem ?_
      have hodd : p % 2 = 1 :=
        Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors hp).eq_two_or_odd'.resolve_left hp2)
      rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h | h
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h⟩)
  calc n.primeFactors.card
      ≤ (insert 2 (n.primeFactors.filter (· % 4 = 3) ∪
          n.primeFactors.filter (· % 4 = 1))).card := Finset.card_le_card hsub
    _ ≤ (n.primeFactors.filter (· % 4 = 3) ∪
          n.primeFactors.filter (· % 4 = 1)).card + 1 := Finset.card_insert_le _ _
    _ ≤ (n.primeFactors.filter (· % 4 = 3)).card +
          (n.primeFactors.filter (· % 4 = 1)).card + 1 :=
        Nat.add_le_add_right (Finset.card_union_le _ _) 1
    _ = 1 + (n.primeFactors.filter (· % 4 = 3)).card +
          (n.primeFactors.filter (· % 4 = 1)).card := by omega

/-- A unitary perfect number with at most K prime factors has 2 ^ a bounded by the
constant of bounded_length, hence a bounded. -/
lemma exponent_le_of_card {n K M : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hM : ∀ P Q : ℕ, 0 < P → P ≤ 1 → ∀ X : List ℕ, X.length ≤ K →
      (∀ x ∈ X, 0 < x) → P * (X.map (fun x => 1+x)).prod = Q * X.prod →
      ∀ x ∈ X, x ≤ M)
    (hω : n.primeFactors.card ≤ K) : padicValNat 2 n ≤ M := by
  have hn : n ≠ 0 := h.2.ne'
  have hlen : (n.primeFactors.toList.map (fun p => p ^ n.factorization p)).length ≤ K := by
    rw [List.length_map, Finset.length_toList]
    exact hω
  have hpos : ∀ x ∈ n.primeFactors.toList.map (fun p => p ^ n.factorization p), 0 < x := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_toList.mp hp)).pos _
  have e1 : ((n.primeFactors.toList.map (fun p => p ^ n.factorization p)).map
      (fun x => 1 + x)).prod = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [List.map_map]
    exact Finset.prod_map_toList _ _
  have e2 : (n.primeFactors.toList.map (fun p => p ^ n.factorization p)).prod =
      ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
    Finset.prod_map_toList _ _
  have hbal : 1 * ((n.primeFactors.toList.map (fun p => p ^ n.factorization p)).map
      (fun x => 1 + x)).prod =
      2 * (n.primeFactors.toList.map (fun p => p ^ n.factorization p)).prod := by
    rw [one_mul, e1, e2, OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul h,
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_primeFactors_pow_self hn]
  by_cases h2pf : 2 ∈ n.primeFactors
  · have hmem : 2 ^ padicValNat 2 n ∈
        n.primeFactors.toList.map (fun p => p ^ n.factorization p) := by
      rw [← Nat.factorization_def n Nat.prime_two]
      exact List.mem_map.mpr ⟨2, Finset.mem_toList.mpr h2pf, rfl⟩
    have hle := hM 1 2 Nat.one_pos le_rfl _ hlen hpos hbal _ hmem
    exact Nat.lt_two_pow_self.le.trans hle
  · have h2 : ¬ 2 ∣ n := fun hd => h2pf (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hn⟩)
    have h0 : padicValNat 2 n = 0 := by
      rw [← Nat.factorization_def n Nat.prime_two]
      exact Nat.factorization_eq_zero_of_not_dvd h2
    omega

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.H2 := by
  intro hK hL z r
  obtain ⟨K, hK⟩ := hK z r
  obtain ⟨L, hL⟩ := hL z r K
  obtain ⟨M, hM⟩ := bounded_length (1 + K + L) 1
  refine ⟨M, fun n hn hnsq S hS x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 => ?_⟩
  have c3 := hK n hn hnsq S hS x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29
  have c1 := hL n hn hnsq S hS x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 c3
  have hω : n.primeFactors.card ≤ 1 + K + L := by
    have := card_primeFactors_le_mod4 n
    omega
  exact (Nat.div_le_self _ _).trans (exponent_le_of_card hn hM hω)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R2
