import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H2_R1_H2_R2

/-
# Large smaller siblings and disjoint descents to Mersenne primes

Call a prime in S a child of x when it divides x+1. The balance equation
makes the parent unique. Two uniform estimates hold for each cutoff T.

* At most T nonmaximum children r have u ≤ r^T. In the induced forest of
  high vertices, the product of the leaves is at most u. Matching every
  internal vertex to its largest child leaves at least as many unmatched
  children as the number we need to bound.
* At most twice (T+1 plus the sum of v_g(c)+1 over g ≤ T) exceptional
  vertices suffice to make every other row factor exactly into an odd
  power of two and distinct children above T congruent to 1 modulo 3.

From each remaining start follow the largest child until meeting an
exceptional row or a leaf. These paths are disjoint even when the starts
are nested in the original forest. A nonexceptional leaf m has m+1 = 2^k
with k an odd prime. The start itself has at least two children, so the
last edge exists. The open estimates count such endpoints separately
according to whether the last edge has a sibling. Reversing the paths
shows that both estimates are necessary as well as jointly sufficient.

The factorization of a row and the valuation of a product of distinct
primes are used directly from the imported ancestor reductions.
-/

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H2.R3.H2.R1.H2.R2.H4.R1 of step Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H2.R3.H2.R1.H2.R2.H4
-- Credit: @Eloitor

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H2_R1_H2_R2_H4_R1

open Finset
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3 (support_val)

/-- The last step uses just one odd factor. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ T₀ K : ℕ, ∀ T ≥ T₀, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      u.factorization 2 + (∏ p ∈ S, (1 + p)).factorization 2 = a + 1 →
      2 * (S.filter (fun p => p % 8 = 7)).card + S.card ≤ a + 1 →
      c.primeFactors.card + S.card ≤ a + 1 →
      let start := fun r : ℕ => r ∈ S ∧ r^T < u ∧
        (∃ p ∈ S, r ∣ 1 + p ∧ ∃ s ∈ S, r < s ∧ s ∣ 1 + p) ∧
        (∃ g₁ ∈ S, ∃ g₂ ∈ S, T < g₁ ∧ g₁ < g₂ ∧ 2 * g₁ * g₂ ∣ 1 + r) ∧
        ∀ g : ℕ, g.Prime → g ≠ 2 → g ∣ 1 + r → T < g ∧ g ∈ S
      let children := fun x : ℕ => S.filter fun g => g ∣ 1+x
      let clean := fun x : ℕ =>
        T < x ∧ x%3 = 1 ∧ Odd ((1+x).factorization 2) ∧
        1+x = 2^((1+x).factorization 2) * (∏ g ∈ children x, g) ∧
        ∀ g ∈ children x, T < g ∧ g%3 = 1
      let step := fun x y : ℕ => x ∈ S ∧ clean x ∧ y ∈ children x ∧
        ∀ t ∈ children x, t ≤ y
      (S.filter fun m =>
        (∃ k : ℕ, k.Prime ∧ Odd k ∧ T < m ∧ 1+m = 2^k) ∧
        ∃ q : ℕ, step q m ∧ 1+q = 2^((1+q).factorization 2) * m ∧
          ∃ r : ℕ, start r ∧ Relation.ReflTransGen step r q).card ≤ K

/-- The final Mersenne prime is the largest of at least two children. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ T₀ K : ℕ, ∀ T ≥ T₀, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      u.factorization 2 + (∏ p ∈ S, (1 + p)).factorization 2 = a + 1 →
      2 * (S.filter (fun p => p % 8 = 7)).card + S.card ≤ a + 1 →
      c.primeFactors.card + S.card ≤ a + 1 →
      let start := fun r : ℕ => r ∈ S ∧ r^T < u ∧
        (∃ p ∈ S, r ∣ 1 + p ∧ ∃ s ∈ S, r < s ∧ s ∣ 1 + p) ∧
        (∃ g₁ ∈ S, ∃ g₂ ∈ S, T < g₁ ∧ g₁ < g₂ ∧ 2 * g₁ * g₂ ∣ 1 + r) ∧
        ∀ g : ℕ, g.Prime → g ≠ 2 → g ∣ 1 + r → T < g ∧ g ∈ S
      let children := fun x : ℕ => S.filter fun g => g ∣ 1+x
      let clean := fun x : ℕ =>
        T < x ∧ x%3 = 1 ∧ Odd ((1+x).factorization 2) ∧
        1+x = 2^((1+x).factorization 2) * (∏ g ∈ children x, g) ∧
        ∀ g ∈ children x, T < g ∧ g%3 = 1
      let step := fun x y : ℕ => x ∈ S ∧ clean x ∧ y ∈ children x ∧
        ∀ t ∈ children x, t ≤ y
      (S.filter fun m =>
        (∃ k : ℕ, k.Prime ∧ Odd k ∧ T < m ∧ 1+m = 2^k) ∧
        ∃ q : ℕ, step q m ∧ (∃ g ∈ children q, g < m) ∧
          ∃ r : ℕ, start r ∧ Relation.ReflTransGen step r q).card ≤ K

lemma half_shift {p : ℕ} (hp : p.Prime) (lo : 3 ≤ p) :
    1+p = 2*((1+p)/2) := by
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
  omega

lemma child_lt {p q : ℕ} (hp : p.Prime) (lo : 3 ≤ p) (hq : q.Prime)
    (hd : q ∣ 1+p) : q < p := by
  by_cases two : q = 2
  · omega
  rw [half_shift hp lo] at hd
  have div := (hq.dvd_mul.mp hd).resolve_left (fun h =>
    two ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))
  have := Nat.le_of_dvd (by omega : 0 < (1+p)/2) div
  omega

/-- Count uses of each odd prime directly in the product of successors. -/
lemma shift_count (c a u : ℕ) (S : Finset ℕ) (q : ℕ) (h : q.Prime) (hne : q ≠ 2)
    (hc : 0 < c) (hp : ∀ p ∈ S, p.Prime)
    (he : u * (∏ p ∈ S, (1+p)) = (2 * (2^a*c)) * (∏ p ∈ S, p)) :
    (S.filter (fun p => q ∣ 1+p)).card ≤ c.factorization q + if q ∈ S then 1 else 0 := by
  have hS : 0 < ∏ p ∈ S, p := prod_pos fun p pm => (hp p pm).pos
  have hu : u ≠ 0 := by
    intro e
    rw [e, zero_mul] at he
    exact (by positivity : 0 < (2 * (2^a*c)) * (∏ p ∈ S, p)).ne he
  have hn : ∀ p ∈ S, 1 + p ≠ 0 := by intros; omega
  have eq := congrArg (fun n : ℕ => n.factorization q) he
  rw [Nat.factorization_mul hu (prod_ne_zero_iff.mpr hn), Finsupp.add_apply,
      Nat.factorization_prod hn, Finsupp.finsetSum_apply,
      Nat.factorization_mul (by positivity) hS.ne', Finsupp.add_apply, support_val hp,
      Nat.factorization_mul (by decide : 2 ≠ 0) (by positivity), Finsupp.add_apply,
      Nat.factorization_mul (by positivity) hc.ne', Finsupp.add_apply,
      Nat.prime_two.factorization, Nat.prime_two.factorization_pow,
      Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne hne] at eq
  rw [card_filter]
  refine le_trans (b := ∑ p ∈ S, (1+p).factorization q) (sum_le_sum ?_) (by omega)
  intro p pm
  split_ifs with d
  · exact h.factorization_pos_of_dvd (hn p pm) d
  · exact Nat.zero_le _

/-- If H is closed upwards under divisibility of successors, the product of
its leaves is at most the initial supply u. Each occupied row uses at most
half its successor to supply odd primes. -/
lemma leaves_product {S H E : Finset ℕ} {u b : ℕ} (hu : 0 < u)
    (hp : ∀ p ∈ S, p.Prime) (lo : ∀ p ∈ S, 3 ≤ p)
    (bal : u * (∏ p ∈ S, (1+p)) = 2*b * ∏ p ∈ S, p)
    (hs : H ⊆ S) (es : E ⊆ H)
    (cover : ∀ q ∈ H, ∀ p ∈ S, q ∣ 1+p → p ∈ E) :
    (∏ q ∈ H \ E, q) ≤ u := by
  have pos : 0 < ∏ p ∈ E, (1+p)/2 :=
    prod_pos fun p pm => by have := lo p (hs (es pm)); omega
  have div : (∏ q ∈ H, q) ∣ u * ∏ p ∈ E, (1+p)/2 := by
    refine prod_primes_dvd _ (fun q qm => (hp q (hs qm)).prime) ?_
    intro q qm
    have d : q ∣ u * ∏ p ∈ S, (1+p) := by
      rw [bal]
      exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun p => p) (hs qm)) _
    have hq := hp q (hs qm)
    rcases hq.dvd_mul.mp d with du | ds
    · exact dvd_mul_of_dvd_left du _
    obtain ⟨p, pm, pd⟩ := (hq.prime.dvd_finsetProd_iff _).mp ds
    have pe := cover q qm p pm pd
    rw [half_shift (hp p pm) (lo p pm)] at pd
    have qlo := lo q (hs qm)
    have half := (hq.dvd_mul.mp pd).resolve_left (fun h => by
      have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega)
    exact dvd_mul_of_dvd_right (half.trans (dvd_prod_of_mem (fun p => (1+p)/2) pe)) _
  have bound : (∏ q ∈ H, q) ≤ u * ∏ p ∈ E, p :=
    (Nat.le_of_dvd (Nat.mul_pos hu pos) div).trans (Nat.mul_le_mul_left u
      (prod_le_prod' fun p pm => by have := lo p (hs (es pm)); omega))
  rw [← prod_sdiff es] at bound
  exact Nat.le_of_mul_le_mul_right bound (prod_pos fun p pm => (hp p (hs (es pm))).pos)

/-- Uniform bound for all nonmaximum children above a moving threshold,
including children with no further descendants. -/
lemma high_count {S R : Finset ℕ} {u b N : ℕ} (hu : 1 < u)
    (hp : ∀ p ∈ S, p.Prime) (lo : ∀ p ∈ S, 3 ≤ p)
    (bal : u * (∏ p ∈ S, (1+p)) = 2*b * ∏ p ∈ S, p)
    (unique : ∀ q ∈ S, ∀ p ∈ S, ∀ t ∈ S, q ∣ 1+p → q ∣ 1+t → p=t)
    (rs : R ⊆ S) (high : ∀ r ∈ R, u ≤ r^N)
    (fork : ∀ r ∈ R, ∃ p ∈ S, r ∣ 1+p ∧ ∃ s ∈ S, r<s ∧ s ∣ 1+p) :
    R.card ≤ N := by
  let H := S.filter fun r => u ≤ r^N
  let D := fun p : ℕ => H.filter fun q => q ∣ 1+p
  let E := S.filter fun p => (D p).Nonempty
  have hs : H ⊆ S := filter_subset _ _
  have rsH : R ⊆ H := fun r hr => mem_filter.mpr ⟨rs hr, high r hr⟩
  have es : E ⊆ H := by
    intro p pm
    obtain ⟨ps, q, qm⟩ := mem_filter.mp pm
    obtain ⟨qh, d⟩ := mem_filter.mp qm
    have lt := child_lt (hp p ps) (lo p ps) (hp q (hs qh)) d
    exact mem_filter.mpr ⟨ps, (mem_filter.mp qh).2.trans (Nat.pow_le_pow_left lt.le N)⟩
  have leaf := leaves_product (by omega : 0 < u) hp lo bal hs es
    (fun q qm p pm d => mem_filter.mpr ⟨pm, q, mem_filter.mpr ⟨qm, d⟩⟩)
  have size : (H \ E).card ≤ N := by
    apply (pow_le_pow_iff_right₀ hu).mp
    calc
      u ^ (H \ E).card = ∏ _q ∈ H \ E, u := by rw [prod_const]
      _ ≤ ∏ q ∈ H \ E, q^N := prod_le_prod' fun q hq =>
        (mem_filter.mp (mem_sdiff.mp hq).1).2
      _ = (∏ q ∈ H \ E, q)^N := by rw [prod_pow]
      _ ≤ u^N := Nat.pow_le_pow_left leaf N
  have image : E.card ≤ (H \ R).card := by
    have mx : ∀ p ∈ E, ∃ q ∈ D p, ∀ t ∈ D p, t ≤ q := by
      intro p pm
      have ne : (D p).Nonempty := (mem_filter.mp pm).2
      exact ⟨_, max'_mem _ ne, fun t tm => le_max' _ t tm⟩
    choose! f hf top using mx
    refine card_le_card_of_injOn f ?_ ?_
    · intro p pm
      obtain ⟨qh, d⟩ := mem_filter.mp (hf p pm)
      refine mem_sdiff.mpr ⟨qh, ?_⟩
      intro qr
      obtain ⟨t, tm, dt, s, sm, lt, sd⟩ := fork _ qr
      have eq := unique _ (hs qh) p (hs (es pm)) t tm d dt
      subst t
      have sh : s ∈ H := mem_filter.mpr
        ⟨sm, (mem_filter.mp qh).2.trans (Nat.pow_le_pow_left lt.le N)⟩
      exact lt.not_ge (top p pm s (mem_filter.mpr ⟨sh,sd⟩))
    · intro p pm t tm eq
      obtain ⟨qh, d⟩ := mem_filter.mp (hf p pm)
      rw [eq] at d qh
      exact unique _ (hs qh) p (hs (es pm)) t (hs (es tm)) d (mem_filter.mp (hf t tm)).2
  rw [card_sdiff_of_subset rsH] at image
  rw [card_sdiff_of_subset es] at size
  have := card_le_card rsH
  omega

open Relation (ReflTransGen)

/-- In a relation with at most one predecessor, paths from distinct
vertices with no predecessor can never meet. -/
lemma source_eq {D : ℕ → ℕ → Prop} (prev : ∀ x y z, D x z → D y z → x=y)
    {r s z : ℕ} (nr : ∀ x, ¬ D x r) (ns : ∀ x, ¬ D x s)
    (a : ReflTransGen D r z) (b : ReflTransGen D s z) : r = s := by
  induction a with
  | refl =>
    rcases b.cases_tail with eq | ⟨y, _, e⟩
    · exact eq
    · exact (nr y e).elim
  | @tail x y _ e ih =>
    rcases b.cases_tail with eq | ⟨w, bw, ew⟩
    · subst y
      exact (ns x e).elim
    · have eq := prev x w y e ew
      subst w
      exact ih bw

lemma count_sources {D : ℕ → ℕ → Prop} (prev : ∀ x y z, D x z → D y z → x=y)
    {R Z : Finset ℕ} (start : ∀ r ∈ R, ∀ x, ¬ D x r)
    (hit : ∀ r ∈ R, ∃ z ∈ Z, ReflTransGen D r z) : R.card ≤ Z.card := by
  choose! f hf path using hit
  apply card_le_card_of_injOn f (fun r rm => hf r rm)
  intro r rm s sm eq
  have a := path r rm
  rw [eq] at a
  exact source_eq prev (start r rm) (start s sm) a (path s sm)

lemma descend {D : ℕ → ℕ → Prop} {S : Finset ℕ}
    (down : ∀ x y, D x y → y ∈ S ∧ y < x) (r : ℕ) (rm : r ∈ S) :
    ∃ z ∈ S, ReflTransGen D r z ∧ ∀ t, ¬ D z t := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases ex : ∃ t, D r t
    · obtain ⟨t, e⟩ := ex
      obtain ⟨tm, lt⟩ := down _ _ e
      obtain ⟨z, zm, path, leaf⟩ := ih t lt tm
      exact ⟨z, zm, .head e path, leaf⟩
    · exact ⟨r, rm, .refl, fun t e => ex ⟨t,e⟩⟩

lemma mod_three {p : ℕ} (hp : p.Prime) (h : 3 < p) (avoid : ¬ 3 ∣ 1+p) :
    p % 3 = 1 := by
  have nd : ¬ 3 ∣ p := fun d =>
    h.ne ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp d)
  omega

lemma odd_exp {x e : ℕ} {D : Finset ℕ}
    (eq : 1+x = 2^e * ∏ g ∈ D, g) (hx : x%3 = 1)
    (hd : ∀ g ∈ D, g%3 = 1) : Odd e := by
  have prod : (∏ g ∈ D, g) % 3 = 1 := by
    clear eq
    induction D using Finset.induction_on with
    | empty => simp
    | @insert g D hn ih =>
      rw [prod_insert hn, Nat.mul_mod, hd g (mem_insert_self _ _),
        ih (fun t tm => hd t (mem_insert_of_mem tm))]
  by_contra he
  obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.mp he
  have power : (2^(k+k)) % 3 = 1 := by
    rw [← two_mul, pow_mul, Nat.pow_mod]
    norm_num
  have con := congrArg (fun t => t % 3) eq
  change (1+x)%3 = (2^(k+k) * ∏ g ∈ D, g)%3 at con
  rw [Nat.mul_mod, power, prod] at con
  omega

open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H2_R1
  (one_add_eq_two_pow_mul_prod_children)

/-- A fixed cutoff costs only a bounded number of rows. Remove small
vertices and rows meeting a small odd prime, then their immediate parents.
All remaining rows have exact squarefree odd part and odd dyadic exponent. -/
lemma sieve {c a L : ℕ} {S : Finset ℕ}
    (hc : 0 < c) (lc : c ≤ L) (l3 : 3 ≤ L)
    (hp : ∀ p ∈ S, p.Prime) (lo : ∀ p ∈ S, 3 ≤ p)
    (bal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p ∈ S, (1+p)) = 2*(2^a*c) * ∏ p ∈ S, p)
    (once : ∀ q ∈ S, (S.filter fun p => q ∣ 1+p).card ≤ 1) :
    ∃ W : Finset ℕ, W.card ≤ 2 * (L+1 + ∑ g ∈ range (L+1), (c.factorization g + 1)) ∧
      ∀ x ∈ S, x ∉ W →
        let D := S.filter fun g => g ∣ 1+x
        L < x ∧ x%3 = 1 ∧ Odd ((1+x).factorization 2) ∧
        1+x = 2^((1+x).factorization 2) * (∏ g ∈ D, g) ∧
        ∀ g ∈ D, L < g ∧ g%3 = 1 := by
  let P := fun g : ℕ => S.filter fun x => g ∣ 1+x
  let I := range (L+1)
  let A := S.filter (fun x => x ≤ L)
  let F := fun g : ℕ => if g.Prime ∧ g ≠ 2 then P g else ∅
  let B := A ∪ I.biUnion F
  have asub : A ⊆ I := fun x xm => mem_range.mpr (by have := (mem_filter.mp xm).2; omega)
  have bs : B ⊆ S := by
    intro x xm
    rcases mem_union.mp xm with xa | xb
    · exact (mem_filter.mp xa).1
    obtain ⟨g, _, xg⟩ := mem_biUnion.mp xb
    simp only [F] at xg
    split_ifs at xg
    · exact (mem_filter.mp xg).1
    · simp at xg
  have budget := fun g hg h2 => shift_count c a _ S g hg h2 hc hp bal
  have size : B.card ≤ L+1 + ∑ g ∈ I, (c.factorization g + 1) := by
    refine (card_union_le _ _).trans (Nat.add_le_add ?_ (card_biUnion_le.trans ?_))
    · simpa only [I, card_range] using card_le_card asub
    apply sum_le_sum
    intro g _
    unfold F
    split_ifs with h
    · exact (budget g h.1 h.2).trans (by split <;> omega)
    · simp
  have twice : (B.biUnion P).card ≤ B.card := by
    refine card_biUnion_le.trans ?_
    simpa using (sum_le_sum (s := B) (f := fun g => (P g).card)
      (g := fun _ => 1) (fun g gm => once g (bs gm)))
  have large : ∀ x ∈ S, x ∉ B → L < x := by
    intro x xm nb
    exact lt_of_not_ge (fun le => nb (mem_union_left _ (mem_filter.mpr ⟨xm,le⟩)))
  have avoid : ∀ x ∈ S, x ∉ B → ∀ g : ℕ, g.Prime → g ≠ 2 → g ∣ 1+x → L < g := by
    intro x xm nb g gp g2 d
    by_contra! h
    apply nb
    refine mem_union_right _ (mem_biUnion.mpr ⟨g,mem_range.mpr (by omega),?_⟩)
    simp only [F, if_pos (And.intro gp g2)]
    exact mem_filter.mpr ⟨xm,d⟩
  have residue : ∀ x ∈ S, x ∉ B → x%3 = 1 := by
    intro x xm nb
    exact mod_three (hp x xm) (l3.trans_lt (large x xm nb))
      (fun d => l3.not_gt (avoid x xm nb 3 (by decide) (by decide) d))
  refine ⟨B ∪ B.biUnion P, (card_union_le _ _).trans (by unfold I at size; omega), ?_⟩
  intro x xm nw D
  have nb : x ∉ B := fun h => nw (mem_union_left _ h)
  have all : ∀ g ∈ D, L < g ∧ g%3 = 1 := by
    intro g gm
    obtain ⟨gs, d⟩ := mem_filter.mp gm
    have ng : g ∉ B := fun bg => nw (mem_union_right _
      (mem_biUnion.mpr ⟨g,bg,mem_filter.mpr ⟨xm,d⟩⟩))
    exact ⟨large g gs ng, residue g gs ng⟩
  have eq := one_add_eq_two_pow_mul_prod_children hc hp lo bal xm (by
    intro g gp g2 d
    have gt := lc.trans_lt (avoid x xm nb g gp g2 d)
    refine ⟨gt, ?_⟩
    by_contra ng
    have count := budget g gp g2
    rw [if_neg ng, Nat.factorization_eq_zero_of_not_dvd
      (fun h => gt.not_ge (Nat.le_of_dvd hc h))] at count
    have pos := card_pos.mpr (show (P g).Nonempty from ⟨x, mem_filter.mpr ⟨xm,d⟩⟩)
    unfold P at pos
    omega)
  exact ⟨large x xm nb, residue x xm nb,
    odd_exp eq (residue x xm nb) (fun g gm => (all g gm).2), eq, all⟩

set_option maxHeartbeats 1200000 in
/-- The two endpoint bounds are necessary as well. Reverse the edges:
each vertex has at most one largest child, and a Mersenne prime has none. -/
theorem necessary
    (h : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H2_R1_H2_R2.H4) :
    H1 ∧ H2 := by
  constructor <;> intro c hc hpow
  all_goals
    obtain ⟨L, K, bound⟩ := h c hc hpow
    refine ⟨L, K, ?_⟩
    intro T LT a S b u a5 s4 sub pr bal val mod8 core start children clean step
    have old := bound a S a5 s4 sub pr bal val mod8 core
    have det : ∀ x y z, step z x → step z y → x=y := by
      intro x y z zx zy
      exact le_antisymm (zy.2.2.2 _ zx.2.2.1) (zx.2.2.2 _ zy.2.2.1)
    refine le_trans (count_sources (D := Function.swap step) det ?_ ?_) old
    · intro m mm t edge
      obtain ⟨_, ⟨k, _, _, _, eq⟩, _⟩ := mem_filter.mp mm
      obtain ⟨ts, d⟩ := mem_filter.mp edge.2.2.1
      rw [eq] at d
      have := Nat.le_of_dvd (by decide : 0 < 2) ((pr t ts).1.dvd_of_dvd_pow d)
      have := (mem_Icc.mp (sub ts)).1
      omega
    · intro m mm
      obtain ⟨_, _, q, qm, _, r, rs, path⟩ := mem_filter.mp mm
      obtain ⟨rm, _, sib, ⟨x, xs, y, ys, tx, xy, d⟩, high⟩ := rs
      refine ⟨r, mem_filter.mpr ⟨rm, sib, ⟨x, xs, y, ys, LT.trans_lt tx, xy, d⟩, ?_⟩,
        Relation.reflTransGen_swap.mpr (path.tail qm)⟩
      intro g gp g2 gd
      obtain ⟨tg, gs⟩ := high g gp g2 gd
      exact ⟨LT.trans_lt tg, gs⟩

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H2_R1_H2_R2.H4 := by
  intro h₁ h₂ c hc hpow
  obtain ⟨L, A, ha⟩ := h₁ c hc hpow
  obtain ⟨M, B, hb⟩ := h₂ c hc hpow
  let T := max (max L M) (max c 3)
  let C := 2 * (T+1 + ∑ g ∈ range (T+1), (c.factorization g + 1))
  refine ⟨T, T + (C + (A+B)), ?_⟩
  intro a S b u a5 s4 sub pr bal val mod8 core
  have hp : ∀ p ∈ S, p.Prime := fun p pm => (pr p pm).1
  have lo : ∀ p ∈ S, 3 ≤ p := fun p pm => (mem_Icc.mp (sub pm)).1
  have hu : 1 < u := by
    obtain ⟨x, xm⟩ := card_pos.mp (by omega : 0 < S.card)
    have := mem_Icc.mp (sub xm)
    omega
  have once : ∀ q ∈ S, (S.filter fun p => q ∣ 1+p).card ≤ 1 := by
    intro q qm
    have qlo := lo q qm
    have bd := shift_count c a u S q (hp q qm) (by omega) hc.pos hp bal
    have nd : ¬ q ∣ c := fun d => (pr q qm).2 (dvd_mul_of_dvd_right d _)
    simpa only [Nat.factorization_eq_zero_of_not_dvd nd, if_pos qm, zero_add] using bd
  have unique : ∀ q ∈ S, ∀ p ∈ S, ∀ t ∈ S, q ∣ 1+p → q ∣ 1+t → p=t :=
    fun q qm p pm t tm d e => card_le_one.mp (once q qm)
      p (mem_filter.mpr ⟨pm,d⟩) t (mem_filter.mpr ⟨tm,e⟩)
  obtain ⟨W, wc, good⟩ := sieve (L := T) hc.pos (by unfold T; omega)
    (by unfold T; omega) hp lo bal once
  let fork := fun r : ℕ =>
    (∃ p ∈ S, r ∣ 1 + p ∧ ∃ s ∈ S, r < s ∧ s ∣ 1 + p) ∧
    (∃ g₁ ∈ S, ∃ g₂ ∈ S, T < g₁ ∧ g₁ < g₂ ∧ 2 * g₁ * g₂ ∣ 1 + r) ∧
    ∀ g : ℕ, g.Prime → g ≠ 2 → g ∣ 1 + r → T < g ∧ g ∈ S
  let R := S.filter fork
  let U := R.filter fun r => u ≤ r^T
  let V := R.filter fun r => r^T < u
  have big : U.card ≤ T :=
    high_count hu hp lo bal unique (fun r rm => (mem_filter.mp (mem_filter.mp rm).1).1)
      (fun r rm => (mem_filter.mp rm).2) (fun r rm => (mem_filter.mp (mem_filter.mp rm).1).2.1)
  let start := fun r : ℕ => r ∈ S ∧ r^T < u ∧ fork r
  let children := fun x : ℕ => S.filter fun g => g ∣ 1+x
  let clean := fun x : ℕ =>
    T < x ∧ x%3 = 1 ∧ Odd ((1+x).factorization 2) ∧
    1+x = 2^((1+x).factorization 2) * (∏ g ∈ children x, g) ∧
    ∀ g ∈ children x, T < g ∧ g%3 = 1
  let step := fun x y : ℕ => x ∈ S ∧ clean x ∧ y ∈ children x ∧
    ∀ t ∈ children x, t ≤ y
  let leaf := fun m : ℕ => ∃ k : ℕ, k.Prime ∧ Odd k ∧ T < m ∧ 1+m = 2^k
  let reach := fun q : ℕ => ∃ r : ℕ, start r ∧ ReflTransGen step r q
  let X := S.filter fun m => leaf m ∧
    ∃ q : ℕ, step q m ∧ 1+q = 2^((1+q).factorization 2) * m ∧ reach q
  let Y := S.filter fun m => leaf m ∧
    ∃ q : ℕ, step q m ∧ (∃ g ∈ children q, g < m) ∧ reach q
  have xa : X.card ≤ A := ha T (by unfold T; omega) a S a5 s4 sub pr bal val mod8 core
  have yb : Y.card ≤ B := hb T (by unfold T; omega) a S a5 s4 sub pr bal val mod8 core
  have prev : ∀ x y z, step x z → step y z → x=y := by
    rintro x y z ⟨xs, _, xz, _⟩ ⟨ys, _, yz, _⟩
    obtain ⟨zs, d⟩ := mem_filter.mp xz
    exact unique z zs x xs y ys d (mem_filter.mp yz).2
  have src : ∀ r ∈ V, ∀ x, ¬ step x r := by
    intro r rm x edge
    obtain ⟨rs, ⟨p, ps, d, s, sm, lt, sd⟩, _⟩ := mem_filter.mp (mem_filter.mp rm).1
    have eq := unique r rs p ps x edge.1 d (mem_filter.mp edge.2.2.1).2
    subst p
    exact lt.not_ge (edge.2.2.2 s (mem_filter.mpr ⟨sm,sd⟩))
  have down : ∀ x y, step x y → y ∈ S ∧ y < x := by
    rintro x y ⟨xm, _, d, _⟩
    obtain ⟨ym, yd⟩ := mem_filter.mp d
    exact ⟨ym, child_lt (hp x xm) (lo x xm) (hp y ym) yd⟩
  have small : V.card ≤ (W ∪ (X ∪ Y)).card := by
    refine count_sources prev src ?_
    intro r rm
    obtain ⟨rr, lt⟩ := mem_filter.mp rm
    obtain ⟨rs, rf⟩ := mem_filter.mp rr
    obtain ⟨m, ms, path, stop⟩ := descend down r rs
    refine ⟨m, ?_, path⟩
    by_cases w : m ∈ W
    · exact mem_union_left _ w
    have cleanM : clean m := good m ms w
    have empty : children m = ∅ := by
      by_contra ne
      have ex := nonempty_iff_ne_empty.mpr ne
      exact stop _ ⟨ms, cleanM, max'_mem _ ex, fun t tm => le_max' _ t tm⟩
    have ml : leaf m := by
      have eq := cleanM.2.2.2.1
      rw [empty, prod_empty, mul_one] at eq
      have form : m = mersenne ((1+m).factorization 2) := by unfold mersenne; omega
      exact ⟨_, Nat.Prime.of_mersenne (form ▸ hp m ms), cleanM.2.2.1, cleanM.1, eq⟩
    rcases path.cases_tail with eq | ⟨q, pathq, edge⟩
    · subst r
      obtain ⟨g, gm, t, _, _, _, d⟩ := rf.2.1
      have gmem : g ∈ children m :=
        mem_filter.mpr ⟨gm, (dvd_mul_of_dvd_left (dvd_mul_left g 2) t).trans d⟩
      simp [empty] at gmem
    have rq : reach q := ⟨r, ⟨rs, lt, rf⟩, pathq⟩
    apply mem_union_right
    by_cases another : ∃ g ∈ children q, g < m
    · exact mem_union_right _ (mem_filter.mpr ⟨ms, ml, q, edge, another, rq⟩)
    have single : children q = {m} := by
      ext g
      rw [mem_singleton]
      constructor
      · intro gm
        exact (edge.2.2.2 g gm).eq_of_not_lt (fun h => another ⟨g,gm,h⟩)
      · rintro rfl
        exact edge.2.2.1
    have eq := edge.2.1.2.2.2.1
    rw [single, prod_singleton] at eq
    exact mem_union_left _ (mem_filter.mpr ⟨ms, ml, q, edge, eq, rq⟩)
  have cover : R ⊆ U ∪ V := by
    intro r rm
    rcases le_or_gt u (r^T) with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨rm,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨rm,h⟩)
  exact (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add big
    (small.trans ((card_union_le _ _).trans (Nat.add_le_add wc
      ((card_union_le _ _).trans (Nat.add_le_add xa yb)))))))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H2_R1_H2_R2_H4_R1
