import OMAReductions.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R2
import Mathlib

/-!
Represent each ideal class by a Minkowski-bounded ideal. Encoding its prime factors
gives a distinct tuple of positive integers whose product is at most the norm.
For a fixed tail with product q, the first entry has at most floor(B/q) choices.
The sum of the reciprocals of all tail products is a power of a harmonic number.
-/

open scoped BigOperators
open Ideal NumberField Module UniqueFactorizationMonoid Finset

noncomputable section
namespace MinkowskiClassBound

private abbrev Atom (F : Type*) [Field F] [NumberField F] :=
  {P : Ideal (𝓞 F) // Prime P}

variable {F : Type*} [Field F] [NumberField F]

private def below (P : Atom F) : Nat.Primes := by
  letI : P.1.IsPrime := Ideal.isPrime_of_prime P.2
  letI : NeZero P.1 := ⟨P.2.ne_zero⟩
  exact ⟨(P.1.under ℤ).absNorm, Nat.absNorm_under_prime P.1⟩

private def abovePrime (F : Type*) [Field F] [NumberField F] (p : Nat.Primes) :=
  (Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 F)

private lemma mem_over (P : Atom F) : P.1 ∈ abovePrime F (below P) :=
  ⟨Ideal.isPrime_of_prime P.2, Int.liesOver_span_absNorm P.1⟩

/-- Each prime above p contributes at least one to the degree formula. -/
private def indexOver (p : Nat.Primes) : ↥(abovePrime F p) ↪ Fin (finrank ℚ F) := by
  classical
  let : Fact p.1.Prime := ⟨p.2⟩
  let q : Ideal ℤ := Ideal.span {(p.1 : ℤ)}
  let : q.IsMaximal := inferInstanceAs (Ideal.span {(p.1 : ℤ)}).IsMaximal
  have h : Fintype.card (q.primesOver (𝓞 F)) ≤ finrank ℚ F := calc
    _ = ∑ _ : q.primesOver (𝓞 F), 1 := by simp
    _ ≤ ∑ u : q.primesOver (𝓞 F), u.1.ramificationIdx ℤ * u.1.inertiaDeg ℤ := by
      apply Finset.sum_le_sum
      intro u _
      let : u.1.IsPrime := u.2.1
      exact Nat.mul_pos (by apply Ideal.ramificationIdx_pos) (by apply Ideal.inertiaDeg_pos)
    _ = _ := (Ideal.sum_ramification_inertia_eq_finrank q (𝓞 F)).trans (RingOfIntegers.rank F)
  exact (Fintype.equivFin (q.primesOver (𝓞 F))).toEmbedding.trans (Fin.castLEEmb h)

private def label (P : Atom F) : Fin (finrank ℚ F) × Nat.Primes :=
  (indexOver (below P) ⟨P.1, mem_over P⟩, below P)

private lemma same_index {p q : Nat.Primes} {A B : Ideal (𝓞 F)}
    (ha : A ∈ abovePrime F p) (hb : B ∈ abovePrime F q) (ep : p = q)
    (ei : indexOver p ⟨A,ha⟩ = indexOver q ⟨B,hb⟩) : A = B := by
  subst q
  exact congrArg Subtype.val ((indexOver p).injective ei)

private lemma label_injective : Function.Injective (label (F := F)) := by
  intro A B h
  exact Subtype.ext (same_index (mem_over A) (mem_over B) (congrArg Prod.snd h)
    (congrArg Prod.fst h))

private lemma below_le_norm (P : Atom F) : (below P : ℕ) ≤ P.1.absNorm := by
  apply Nat.le_of_dvd
  · exact Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr P.2.ne_zero)
  · exact Int.absNorm_under_dvd_absNorm P.1

private def atoms (I : Ideal (𝓞 F)) : Multiset (Atom F) :=
  (normalizedFactors I).attach.map fun p => ⟨p.1, prime_of_normalized_factor _ p.2⟩

private lemma atoms_map (I : Ideal (𝓞 F)) :
    (atoms I).map Subtype.val = normalizedFactors I := by
  simp [atoms, Multiset.map_map]

private lemma atoms_prod (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    ((atoms I).map Subtype.val).prod = I := by
  rw [atoms_map, Ideal.prod_normalizedFactors_eq_self hI]

private def entries {d : ℕ} (m : Multiset (Fin d × Nat.Primes)) (i : Fin d) : Multiset ℕ :=
  (m.filter (fun a => a.1 = i)).map fun a => a.2.1

private def column {d : ℕ} (m : Multiset (Fin d × Nat.Primes)) (i : Fin d) : ℕ :=
  (entries m i).prod

private lemma entries_count {d : ℕ} (m : Multiset (Fin d × Nat.Primes))
    (i : Fin d) (p : Nat.Primes) : (entries m i).count p.1 = m.count (i,p) := by
  induction m using Multiset.induction_on with
  | empty => simp [entries]
  | cons a m ih =>
    obtain ⟨j,q⟩ := a
    by_cases hi : j = i
    · subst j
      by_cases hp : q = p
      · subst q
        simpa [entries, Multiset.count_cons] using ih
      · have hn : q.1 ≠ p.1 := fun h => hp (Subtype.ext h)
        simpa [entries, Multiset.count_cons, hp, Ne.symm hp, hn, Ne.symm hn] using ih
    · simpa [entries, Multiset.count_cons, hi, Ne.symm hi] using ih

/-- Factoring a coordinate recovers the primes recorded in that position. -/
private lemma decode {d : ℕ} (m : Multiset (Fin d × Nat.Primes)) (i : Fin d) :
    normalizedFactors (column m i) = entries m i := by
  apply normalizedFactors_prod_of_prime
  intro n hn
  obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hn
  exact a.2.2.prime

private lemma column_injective {d : ℕ} : Function.Injective (@column d) := by
  intro u v h
  apply Multiset.ext.mpr
  rintro ⟨i,p⟩
  rw [← entries_count u i p, ← entries_count v i p, ← decode, ← decode, congrFun h i]

private lemma column_cons {d : ℕ} (a : Fin d × Nat.Primes)
    (m : Multiset (Fin d × Nat.Primes)) (i : Fin d) :
    column (a ::ₘ m) i = (if a.1 = i then a.2.1 else 1) * column m i := by
  by_cases h : a.1 = i <;> simp [column, entries, h]

private lemma column_prod {d : ℕ} (m : Multiset (Fin d × Nat.Primes)) :
    (∏ i, column m i) = (m.map fun a => a.2.1).prod := by
  induction m using Multiset.induction_on with
  | empty => simp [column, entries]
  | cons a m ih =>
    simp only [column_cons, Finset.prod_mul_distrib, ih, Multiset.map_cons, Multiset.prod_cons]
    simp

private def tuple (I : Ideal (𝓞 F)) : Fin (finrank ℚ F) → ℕ :=
  column ((atoms I).map label)

private lemma tuple_inj : Set.InjOn (tuple (F := F)) {I | I ≠ ⊥} := by
  intro I hi J hj h
  have h1 := column_injective h
  have h2 := Multiset.map_injective label_injective h1
  exact (atoms_prod I hi).symm.trans ((congrArg (fun m : Multiset (Atom F) =>
    (m.map Subtype.val).prod) h2).trans (atoms_prod J hj))

private lemma tuple_prod_le (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    (∏ i, tuple I i) ≤ I.absNorm := by
  rw [tuple, column_prod, Multiset.map_map]
  have bound (m : Multiset (Atom F)) :
      (m.map fun P => (below P : ℕ)).prod ≤ (m.map fun P => P.1.absNorm).prod := by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons P m ih => simpa only [Multiset.map_cons, Multiset.prod_cons] using
        Nat.mul_le_mul (below_le_norm P) ih
  apply (bound (atoms I)).trans_eq
  calc
    _ = Ideal.absNorm (((atoms I).map Subtype.val).prod) := by
      rw [map_multiset_prod, Multiset.map_map]
      rfl
    _ = I.absNorm := congrArg (fun J : Ideal (𝓞 F) => J.absNorm) (atoms_prod I hI)

private lemma tuple_pos (I : Ideal (𝓞 F)) (i : Fin (finrank ℚ F)) :
    0 < tuple I i := by
  change 0 < (entries _ _).prod
  apply Nat.pos_of_ne_zero
  rw [Ne, Multiset.prod_eq_zero_iff]
  rintro h
  obtain ⟨a, _, e⟩ := Multiset.mem_map.mp h
  exact a.2.2.ne_zero e

/-- A product bound leaves at most floor(B/q) choices for the first coordinate
when the remaining coordinates have product q. -/
private lemma count_successor {α : Type*} [Fintype α] {k : ℕ} {B : ℝ}
    (hB : 1 ≤ B) (u : α → Fin (k+1) → ℕ) (hu : Function.Injective u)
    (hp : ∀ a i, 0 < u a i) (hb : ∀ a, (↑(∏ i, u a i) : ℝ) ≤ B) :
    (Fintype.card α : ℝ) ≤ B * (1 + Real.log B)^k := by
  classical
  let T := Finset.Icc 1 ⌊B⌋₊
  let S := Fintype.piFinset fun _ : Fin k => T
  let tail (a : α) (i : Fin k) := u a i.succ
  have hmap : (↑(univ : Finset α) : Set α).MapsTo tail S := by
    intro a _
    apply Fintype.mem_piFinset.mpr
    intro i
    apply Finset.mem_Icc.mpr
    refine ⟨hp a i.succ, Nat.le_floor ?_⟩
    have h : u a i.succ ≤ ∏ j, u a j :=
      Finset.single_le_prod' (fun j _ => hp a j) (Finset.mem_univ i.succ)
    exact (show (u a i.succ : ℝ) ≤ ↑(∏ j, u a j) by exact_mod_cast h).trans (hb a)
  let fiber (y : Fin k → ℕ) := univ.filter fun a => tail a = y
  have split : Fintype.card α = ∑ y ∈ S, (fiber y).card := by
    simpa only [Finset.card_univ, fiber] using Finset.card_eq_sum_card_fiberwise hmap
  have size (y : Fin k → ℕ) (hy : y ∈ S) :
      ((fiber y).card : ℝ) ≤ B / ∏ i, (y i : ℝ) := by
    have pos : 0 < ∏ i, (y i : ℝ) := Finset.prod_pos fun i _ => by
      exact_mod_cast (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hy i)).1
    have hnat : (fiber y).card ≤ ⌊B / ∏ i, (y i : ℝ)⌋₊ := calc
      _ ≤ (Finset.Icc 1 ⌊B / ∏ i, (y i : ℝ)⌋₊).card := by
        apply Finset.card_le_card_of_injOn (fun a => u a 0)
        · intro a ha
          have eqtail : tail a = y := (Finset.mem_filter.mp ha).2
          have bound : (u a 0 : ℝ) * (∏ i, (tail a i : ℝ)) ≤ B := by
            simpa only [Fin.prod_univ_succ, Nat.cast_mul, Nat.cast_prod, tail] using hb a
          rw [eqtail] at bound
          exact Finset.mem_Icc.mpr ⟨hp a 0, Nat.le_floor ((le_div_iff₀ pos).mpr bound)⟩
        · intro a ha b hbb eqhead
          apply hu
          funext i
          refine Fin.cases eqhead (fun j => ?_) i
          exact congrFun ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hbb).2.symm) j
      _ = _ := by simp
    exact (show ((fiber y).card : ℝ) ≤ ↑⌊B / ∏ i, (y i : ℝ)⌋₊ by exact_mod_cast hnat).trans
      (Nat.floor_le (div_nonneg (zero_le_one.trans hB) pos.le))
  have harmonic_bound : (∑ n ∈ T, (n : ℝ)⁻¹) ≤ 1 + Real.log B := by
    simpa only [T, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      harmonic_floor_le_one_add_log B hB
  calc
    (Fintype.card α : ℝ) = ∑ y ∈ S, ((fiber y).card : ℝ) := by exact_mod_cast split
    _ ≤ ∑ y ∈ S, B / ∏ i, (y i : ℝ) := Finset.sum_le_sum size
    _ = B * (∑ n ∈ T, (n : ℝ)⁻¹)^k := by
      rw [Finset.sum_pow', Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      simp only [div_eq_mul_inv, Finset.prod_inv_distrib]
    _ ≤ B * (1 + Real.log B)^k := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => by positivity) harmonic_bound k)
      (zero_le_one.trans hB)

private lemma count_tuples {α : Type*} [Fintype α] {m : ℕ} {B : ℝ}
    (hm : 0 < m) (hB : 1 ≤ B) (u : α → Fin m → ℕ) (hu : Function.Injective u)
    (hp : ∀ a i, 0 < u a i) (hb : ∀ a, (↑(∏ i, u a i) : ℝ) ≤ B) :
    (Fintype.card α : ℝ) ≤ B * (1 + Real.log B)^(m-1) := by
  cases m with
  | zero => omega
  | succ k => simpa using count_successor hB u hu hp hb

end MinkowskiClassBound
open MinkowskiClassBound NumberField.InfinitePlace Real
open scoped nonZeroDivisors

theorem OMA.solution : OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R2.H1 := by
  classical
  intro K _ _ _
  let m := finrank ℚ K
  let B := (4 / π)^nrComplexPlaces K *
    ((m.factorial : ℝ) / (m : ℝ)^m * sqrt |(discr K : ℝ)|)
  change m ≤ 4 → (classNumber K : ℝ) ≤ B * (1 + log B)^(m-1)
  intro _
  choose J Jclass Jbound using (exists_ideal_in_class_of_norm_le (K := K))
  have jne (a : ClassGroup (𝓞 K)) : (J a).val ≠ ⊥ :=
    mem_nonZeroDivisors_iff_ne_zero.mp (J a).property
  have hB : 1 ≤ B := (show (1 : ℝ) ≤ ((J 1).val.absNorm : ℝ) by
    exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors (J 1)).trans (Jbound 1)
  apply count_tuples (m := m) finrank_pos hB (fun a => tuple (J a).val)
  · intro a b h
    have eqI : (J a).val = (J b).val := tuple_inj (jne a) (jne b) h
    exact (Jclass a).symm.trans ((congrArg ClassGroup.mk0 (Subtype.ext eqI)).trans (Jclass b))
  · exact fun a i => tuple_pos (J a).val i
  · intro a
    exact (show (↑(∏ i, tuple (J a).val i) : ℝ) ≤ ((J a).val.absNorm : ℝ) by
      exact_mod_cast tuple_prod_le (J a).val (jne a)).trans (Jbound a)
