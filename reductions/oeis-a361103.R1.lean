import OMAStatements.S_oeis_a361103
import Mathlib

/-!
Source: https://oeis.org/A361103 and https://oeis.org/A360519.

Reduce coverage to a recurring transition test on finite sets of primes. Every prime
recurs, and a new prime first enters in two successive semiprimes with explicitly
described entrance and exit factors. An oriented occurrence of this pair supplies
the transition, leaving the footprints without arbitrarily late oriented pairs.

The use of a sufficiently large fresh prime follows the technique of
Applegate, Havermann, Selcoe, Shevelev, Sloane and Zumkeller, The Yellowstone Permutation, §2
(https://neilsloane.com/doc/Yellow.pdf), for a different greedy sequence.
-/

namespace OMA.R_oeis_a361103_R1
open Finset OMA.S_oeis_a361103


private lemma good {r : ℕ → ℕ} (hr : IsA360519 r) {n : ℕ} (hn : 2 ≤ n) :
    Admissible (r (n-2)) (r (n-1)) (((range n).image r)) (r n) :=
  (hr.2.2 n hn).1

private lemma least {r : ℕ → ℕ} (hr : IsA360519 r) {n m : ℕ} (hn : 2 ≤ n)
    (hm : Admissible (r (n-2)) (r (n-1)) (((range n).image r)) m) : r n ≤ m :=
  le_of_not_gt (fun h => (hr.2.2 n hn).2 m h hm)

private lemma noDup {r : ℕ → ℕ} (hr : IsA360519 r) : Function.Injective r := by
  suffices h : ∀ i j : ℕ, i < j → r i ≠ r j by
    intro i j hij
    rcases lt_trichotomy i j with hlt | he | hgt
    · exact False.elim (h i j hlt hij)
    · exact he
    · exact False.elim (h j i hgt hij.symm)
  intro i j hij he
  by_cases hj : 2 ≤ j
  · exact (good hr hj).2.2.2 (mem_image.mpr ⟨i, mem_range.mpr hij, he⟩)
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    simp [hr.1, hr.2.1] at he

private lemma term_pos {r : ℕ → ℕ} (hr : IsA360519 r) (n : ℕ) : 0 < r n := by
  rcases n with _ | _ | n
  · simp [hr.1]
  · simp [hr.2.1]
  · obtain ⟨p, hp⟩ := (good hr (by omega : 2 ≤ n+2)).1
    have hp' : p ∈ Ker (r (n+2)) := (mem_inter.mp hp).1
    exact Nat.pos_of_ne_zero (fun hz => by simp [Ker, hz] at hp')

private lemma pairKer {p q e : ℕ} (hp : p.Prime) (hq : q.Prime) (he : 0 < e) :
    Ker (p*q^e) = {p,q} := by
  rw [Ker, Nat.primeFactors_mul hp.ne_zero (pow_ne_zero _ hq.ne_zero),
    hp.primeFactors, Nat.primeFactors_prime_pow he.ne' hq]
  simp

private lemma pairValid {r : ℕ → ℕ} {n p q m : ℕ}
    (hker : Ker m = {p,q})
    (hp : p ∈ Ker (r (n-1))) (hp' : p ∉ Ker (r (n-2)))
    (hq₁ : q ∉ Ker (r (n-1))) (hq₂ : q ∉ Ker (r (n-2)))
    (hnew : m ∉ ((range n).image r)) : Admissible (r (n-2)) (r (n-1)) (((range n).image r)) m := by
  refine ⟨⟨p, ?_⟩, ?_, ⟨q, by simp [hker], hq₁⟩, hnew⟩
  · exact mem_inter.mpr ⟨by simp [hker], hp⟩
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t ht
    rcases (show t = p ∨ t = q by simpa [hker] using (mem_inter.mp ht).1) with rfl | rfl
    · exact hp' (mem_inter.mp ht).2
    · exact hq₂ (mem_inter.mp ht).2

private lemma inherited {r : ℕ → ℕ} (hr : IsA360519 r) {n : ℕ} (hn : 2 ≤ n) :
    ∃ p, p ∈ Ker (r n) ∧ p ∈ Ker (r (n-1)) ∧ p ∉ Ker (r (n-2)) := by
  obtain ⟨p,hp⟩ := (good hr hn).1
  refine ⟨p,(mem_inter.mp hp).1,(mem_inter.mp hp).2,?_⟩
  intro hp'
  have hh : p ∈ Ker (r n) ∩ Ker (r (n-2)) := mem_inter.mpr ⟨(mem_inter.mp hp).1,hp'⟩
  simp [(good hr hn).2.1] at hh

private lemma firstTerm {r : ℕ → ℕ} (hr : IsA360519 r) {q n : ℕ} (hn : 2 ≤ n)
    (hq : q ∈ Ker (r n)) (hf : ∀ i < n, q ∉ Ker (r i)) :
    ∃ p, p.Prime ∧ p ≠ q ∧ r n = p*q ∧ p ∈ Ker (r (n-1)) := by
  obtain ⟨p,hp,hp₁,hp₂⟩ := inherited hr hn
  have hpq : p ≠ q := by
    intro h
    subst q
    exact hf (n-1) (by omega) hp₁
  obtain ⟨hP,hd,_⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨hQ,hqd,_⟩ := Nat.mem_primeFactors.mp hq
  have hm : p*q ∉ ((range n).image r) := by
    intro h
    obtain ⟨i,hi,he⟩ := mem_image.mp h
    exact hf i (mem_range.mp hi) (hQ.mem_primeFactors
      (by rw [he]; exact dvd_mul_left q p) (term_pos hr i).ne')
  have hk : Ker (p*q) = {p,q} := by simpa using pairKer (e := 1) hP hQ (by decide)
  have hle := least hr hn (pairValid hk hp₁ hp₂ (hf _ (by omega)) (hf _ (by omega)) hm)
  have hdiv := ((Nat.coprime_primes hP hQ).mpr hpq).mul_dvd_of_dvd_of_dvd hd hqd
  exact ⟨p,hP,hpq,le_antisymm hle (Nat.le_of_dvd (term_pos hr n) hdiv),hp₁⟩

private lemma largeFactors {r : ℕ → ℕ} (hr : IsA360519 r) (B : ℕ) :
    ∃ q n, B < q ∧ q ∈ Ker (r n) := by
  by_contra! h
  obtain ⟨q,hqB,hq⟩ := Nat.exists_infinite_primes (B+1)
  have hnever (i : ℕ) : q ∉ Ker (r i) := h q i (by omega)
  have hinf : (Set.range r).Infinite := (Set.infinite_range_iff (noDup hr)).2 inferInstance
  obtain ⟨m,⟨n,rfl⟩,hgt⟩ := Set.infinite_iff_exists_gt.mp hinf (max 6 (B*q))
  have hn : 2 ≤ n := by
    by_contra! ht
    interval_cases n <;> simp [hr.1,hr.2.1] at hgt
  obtain ⟨p,hp,hp₁,hp₂⟩ := inherited hr hn
  have hP := Nat.prime_of_mem_primeFactors hp
  have hnew : p*q ∉ ((range n).image r) := by
    intro hh
    obtain ⟨i,_,he⟩ := mem_image.mp hh
    exact hnever i (hq.mem_primeFactors (by rw [he]; exact dvd_mul_left q p)
      (term_pos hr i).ne')
  have hk : Ker (p*q) = {p,q} := by simpa using pairKer (e := 1) hP hq (by decide)
  have hle := least hr hn (pairValid hk hp₁ hp₂ (hnever _) (hnever _) hnew)
  have hpB : p ≤ B := le_of_not_gt (fun hB => h p n hB hp)
  have := Nat.mul_le_mul_right q hpB
  omega

theorem freshPrime {r : ℕ → ℕ} (hr : IsA360519 r) (B N : ℕ) :
    ∃ q n, B < q ∧ N < n ∧ 2 ≤ n ∧ q ∈ Ker (r n) ∧ ∀ i < n, q ∉ Ker (r i) := by
  classical
  let M := (Finset.range (max N 1 + 1)).sup r
  obtain ⟨q,j,hq,hmem⟩ := largeFactors hr (max M B)
  let h : ∃ i, q ∈ Ker (r i) := ⟨j,hmem⟩
  let n := Nat.find h
  have hhere : q ∈ Ker (r n) := Nat.find_spec h
  have hnot : max N 1 < n := by
    by_contra! hn
    have hnM : r n ≤ M := Finset.le_sup (f := r) (mem_range.mpr (by omega))
    have hqr := Nat.le_of_mem_primeFactors hhere
    omega
  exact ⟨q,n,by omega,by omega,by omega,hhere,
    fun i hi hm => (not_le_of_gt hi) (Nat.find_min' h hm)⟩

theorem primeRecurs {r : ℕ → ℕ} (hr : IsA360519 r) {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∃ n, N < n ∧ p ∈ Ker (r n) := by
  classical
  by_contra! h
  let M := (Finset.range (N+1)).sup r
  let e := M+1
  have he : 0 < e := by dsimp [e]; omega
  have hMp : M < p^e := by
    have he' : e < 2^e := Nat.lt_two_pow_self
    have hp' := Nat.pow_le_pow_left hp.two_le e
    have hMe : M < e := Nat.lt_succ_self M
    exact hMe.trans (he'.trans_le hp')
  have hnever (j : ℕ) : ¬ p^e ∣ r j := by
    intro hd
    by_cases hj : j ≤ N
    · have hjM : r j ≤ M := le_sup (f := r) (mem_range.mpr (by omega))
      exact (not_le_of_gt hMp) ((Nat.le_of_dvd (term_pos hr j) hd).trans hjM)
    · have hd' : p ∣ p^e := dvd_pow_self p he.ne'
      exact h j (by omega) (hp.mem_primeFactors (hd'.trans hd) (term_pos hr j).ne')
  obtain ⟨q,n,hq,hn,hn₂,hqmem,hf⟩ := freshPrime hr (p^e) (N+2)
  obtain ⟨s,hs,_,heq,hs₁⟩ := firstTerm hr hn₂ hqmem hf
  have hsm : s ∈ Ker (r n) := by
    exact hs.mem_primeFactors (by rw [heq]; exact dvd_mul_right _ _) (term_pos hr n).ne'
  have hs₂ : s ∉ Ker (r (n-2)) := by
    intro hx
    have hz := mem_inter.mpr ⟨hsm,hx⟩
    rw [(good hr hn₂).2.1] at hz
    exact Finset.notMem_empty _ hz
  have hnew : s*p^e ∉ ((range n).image r) := by
    intro hh
    obtain ⟨j,_,heq⟩ := mem_image.mp hh
    exact hnever j (heq ▸ dvd_mul_left (p^e) s)
  have hle := least hr hn₂ (pairValid (pairKer hs hp he) hs₁ hs₂
    (h _ (by omega)) (h _ (by omega)) hnew)
  rw [heq] at hle
  exact (not_lt_of_ge hle) (Nat.mul_lt_mul_of_pos_left hq hs.pos)

theorem freshTransition {r : ℕ → ℕ} (hr : IsA360519 r) (B N : ℕ) :
    ∃ q s t n, B < q ∧ N < n ∧ 2 ≤ n ∧
      s.Prime ∧ q.Prime ∧ t.Prime ∧ s ≠ q ∧ s ≠ t ∧ q ≠ t ∧
      s ∈ Ker (r (n-1)) ∧ t ∉ Ker (r (n-1)) ∧
      r n = s*q ∧ r (n+1) = q*t ∧ (∀ i < n, q ∉ Ker (r i)) ∧
      ∀ u : ℕ, u.Prime → u ∉ Ker (r (n-1)) → u ≠ q → t ≤ u := by
  classical
  obtain ⟨q,n,hq,hn,hn₂,hqK,hf⟩ := freshPrime hr B N
  obtain ⟨s,hs,hsq,hns,hsK⟩ := firstTerm hr hn₂ hqK hf
  have hQ := Nat.prime_of_mem_primeFactors hqK
  have hker : Ker (r n) = {s,q} := by
    rw [hns]
    simpa using pairKer (e := 1) hs hQ (by decide)
  let C (u : ℕ) := u.Prime ∧ u ∉ Ker (r (n-1)) ∧ u ≠ q
  have hC : ∃ u, C u := by
    obtain ⟨u,huB,hu⟩ := Nat.exists_infinite_primes (r (n-1)+q+1)
    exact ⟨u,hu,fun h => by have := Nat.le_of_mem_primeFactors h; omega,by omega⟩
  let t := Nat.find hC
  have htSpec : t.Prime ∧ t ∉ Ker (r (n-1)) ∧ t ≠ q := Nat.find_spec hC
  obtain ⟨ht,htK,htq⟩ := htSpec
  have hst : s ≠ t := fun he => htK (he ▸ hsK)
  have hmin (u : ℕ) (hu : u.Prime) (huK : u ∉ Ker (r (n-1))) (huq : u ≠ q) : t ≤ u :=
    Nat.find_min' hC ⟨hu,huK,huq⟩
  have hn2 : n+1-2 = n-1 := by omega
  have hn1 : n+1-1 = n := by omega
  have hnew : q*t ∉ ((range (n+1)).image r) := by
    intro h
    obtain ⟨i,hi,he⟩ := mem_image.mp h
    have hin := mem_range.mp hi
    have hm : q ∈ Ker (r i) :=
      hQ.mem_primeFactors (by rw [he]; exact dvd_mul_right q t) (term_pos hr i).ne'
    rcases lt_or_eq_of_le (show i ≤ n by omega) with hlt | heq
    · exact hf i hlt hm
    · subst i
      have htK' : t ∈ Ker (r n) := ht.mem_primeFactors (by rw [he]; exact dvd_mul_left t q)
        (term_pos hr n).ne'
      rw [hker] at htK'
      simp [htq, hst.symm] at htK'
  have hk : Ker (q*t) = {q,t} := by simpa using pairKer (e := 1) hQ ht (by decide)
  have hv := pairValid (n := n+1) hk
    (by simpa [hn1] using hqK) (by rw [hn2]; exact hf _ (by omega))
    (by simp [hn1,hker,htq,hst.symm]) (by simpa [hn2] using htK) hnew
  have hle := least hr (show 2 ≤ n+1 by omega) hv
  have hgood := good hr (show 2 ≤ n+1 by omega)
  rw [hn1,hn2] at hgood
  obtain ⟨p,hp⟩ := hgood.1
  have hpEq : p = q := by
    rcases (show p = s ∨ p = q by simpa [hker] using (mem_inter.mp hp).2) with h | h
    · subst p
      have hh := mem_inter.mpr ⟨(mem_inter.mp hp).1,hsK⟩
      simp [hgood.2.1] at hh
    · exact h
  have hqNext : q ∈ Ker (r (n+1)) := hpEq ▸ (mem_inter.mp hp).1
  obtain ⟨u,hu,huNot⟩ := hgood.2.2.1
  have huP := Nat.prime_of_mem_primeFactors hu
  have huNe : u ≠ q := fun he => huNot (he ▸ hqK)
  have huK : u ∉ Ker (r (n-1)) := by
    intro hu'
    have hh := mem_inter.mpr ⟨hu,hu'⟩
    simp [hgood.2.1] at hh
  have hdiv := ((Nat.coprime_primes hQ huP).mpr huNe.symm).mul_dvd_of_dvd_of_dvd
    (Nat.dvd_of_mem_primeFactors hqNext) (Nat.dvd_of_mem_primeFactors hu)
  have hge := (Nat.mul_le_mul_left q (hmin u huP huK huNe)).trans
    (Nat.le_of_dvd (term_pos hr (n+1)) hdiv)
  exact ⟨q,s,t,n,hq,hn,hn₂,hs,hQ,ht,hsq,hst,htq.symm,hsK,htK,hns,
    le_antisymm hle hge,hf,hmin⟩


/-- A return to only part of a specified prime footprint, after a disjoint term. -/
private def ProperReturn (r : ℕ → ℕ) (S : Finset ℕ) (i : ℕ) : Prop :=
  S ∩ Ker (r i) = ∅ ∧ (S ∩ Ker (r (i+1))).Nonempty ∧
    ∃ p ∈ S, p ∉ Ker (r (i+1))

private lemma tailAbove {r : ℕ → ℕ} (hr : IsA360519 r) (m : ℕ) :
    ∃ N, ∀ i > N, m < r i := by
  classical
  let l := Function.invFun r
  have hl : Function.LeftInverse l r := Function.leftInverse_invFun (noDup hr)
  refine ⟨(range (m+1)).sup l, fun i hi => ?_⟩
  by_contra! h
  have hb := Finset.le_sup (f := l) (b := r i) (mem_range.mpr (by omega : r i < m+1))
  rw [hl i] at hb
  exact (not_le_of_gt hi) hb

theorem covers_of_returns {r : ℕ → ℕ} (hr : IsA360519 r) {m : ℕ}
    (h : ∀ N, ∃ i > N, ProperReturn r (Ker m) i) : ∃ n, r n = m := by
  by_contra! hmiss
  obtain ⟨N,hN⟩ := tailAbove hr m
  obtain ⟨i,hi,hd,hh,hp⟩ := h N
  have h1 : i+2-1 = i+1 := by omega
  have h2 : i+2-2 = i := by omega
  have hv : Admissible (r (i+2-2)) (r (i+2-1)) (((range (i+2)).image r)) m := by
    rw [h1,h2]
    exact ⟨hh,hd,hp,fun h => by obtain ⟨j,_,hj⟩ := mem_image.mp h; exact hmiss j hj⟩
  exact (not_lt_of_ge (least hr (by omega) hv)) (hN _ (by omega))

/-- A first-prime transition covers a footprint if its entrance prime is outside that
footprint and its exit prime is inside. -/
theorem freshPairReturn {r : ℕ → ℕ} {S : Finset ℕ} {q s t n : ℕ}
    (hq : q.Prime) (hs : s.Prime) (ht : t.Prime)
    (h₁ : r n = s*q) (h₂ : r (n+1) = q*t)
    (hqs : q ∉ S) (hss : s ∉ S) (hts : t ∈ S) (hS : 2 ≤ S.card) :
    ProperReturn r S n := by
  have hk₁ : Ker (r n) = {s,q} := by rw [h₁]; simpa using pairKer (e := 1) hs hq (by decide)
  have hk₂ : Ker (r (n+1)) = {q,t} := by
    rw [h₂]; simpa using pairKer (e := 1) hq ht (by decide)
  simp only [ProperReturn,hk₁,hk₂]
  refine ⟨?_,⟨t,by simp [hts]⟩,?_⟩
  · ext p
    have hn : p ∈ S → p ≠ s ∧ p ≠ q :=
      fun hp => ⟨fun he => hss (he ▸ hp), fun he => hqs (he ▸ hp)⟩
    simp only [mem_inter,mem_insert,mem_singleton,notMem_empty,iff_false]
    exact fun ⟨hp,h⟩ => h.elim (hn hp).1 (hn hp).2
  · by_contra! h
    have hb : S ⊆ {t} := by
      intro p hp
      rcases (show p = q ∨ p = t by simpa using h p hp) with he | he
      · exact False.elim (hqs (he ▸ hp))
      · simpa using he
    have := Finset.card_le_card hb
    simp at this
    omega


/-- The orientation of a fresh-prime pair that yields a proper return. -/
private def OrientedPair (r : ℕ → ℕ) (S : Finset ℕ) (i : ℕ) : Prop :=
  ∃ q s t : ℕ, q.Prime ∧ s.Prime ∧ t.Prime ∧
    (∀ j < i, q ∉ Ker (r j)) ∧
    r i = s*q ∧ r (i+1) = q*t ∧ q ∉ S ∧ s ∉ S ∧ t ∈ S

/-- Every finite prime footprint has arbitrarily late disjoint terms. -/
def H1 : Prop :=
  ∀ r : ℕ → ℕ, IsA360519 r → ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → 2 ≤ S.card →
    ∀ N, ∃ i > N, S ∩ Ker (r i) = ∅

/-- A footprint that has arbitrarily late oriented fresh-prime pairs is already
covered. For the other footprints the remaining task is to find arbitrarily late
returns that hit some, but not all, of the footprint. -/
def H2 : Prop :=
  ∀ r : ℕ → ℕ, IsA360519 r → ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → 2 ≤ S.card →
    (∀ N, ∃ i > N, S ∩ Ker (r i) = ∅) →
    (¬ ∀ N, ∃ i > N, OrientedPair r S i) →
    ∀ N, ∃ i > N, ProperReturn r S i

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a361103.main := by
  intro h₁ h₂ r hr m hm
  rcases hm with rfl | hm
  · exact ⟨0,hr.1⟩
  apply covers_of_returns hr
  by_cases hpair : ∀ N, ∃ i > N, OrientedPair r (Ker m) i
  · intro N
    obtain ⟨i,hi,q,s,t,hq,hs,ht,_,he₁,he₂,hqs,hss,hts⟩ := hpair N
    exact ⟨i,hi,freshPairReturn hq hs ht he₁ he₂ hqs hss hts hm⟩
  · have hP : ∀ p ∈ Ker m, p.Prime := fun _ hp => Nat.prime_of_mem_primeFactors hp
    exact h₂ r hr (Ker m) hP hm (h₁ r hr (Ker m) hP hm) hpair


/-- If a value is omitted, every sufficiently late return to its footprint hits
the entire footprint simultaneously. This holds even when some prime factors
keep recurring on their own in transitions that do not start disjointly. -/
theorem missing_synchronizes {r : ℕ → ℕ} (hr : IsA360519 r) {m : ℕ}
    (hm : ∀ j, r j ≠ m) :
    ∃ N, ∀ i > N, Ker m ∩ Ker (r i) = ∅ →
      (Ker m ∩ Ker (r (i+1))).Nonempty → Ker m ⊆ Ker (r (i+1)) := by
  by_contra! h
  apply hm _ (Classical.choose_spec (covers_of_returns hr ?_))
  intro N
  obtain ⟨i,hi,hd,ho,hnot⟩ := h N
  exact ⟨i,hi,hd,ho,by simpa [Finset.subset_iff] using hnot⟩

theorem returns_of_covers {r : ℕ → ℕ} (hr : IsA360519 r)
    (hc : ∀ m, IsA361102 m → ∃ n, r n = m) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hcard : 2 ≤ S.card) (N : ℕ) :
    ∃ i > N, ProperReturn r S i := by
  classical
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  let M := (Finset.range (N+3)).sup r
  let m := (∏ u ∈ S, u) * p^(M+1)
  have hpP := hS p hp
  have hprod : 0 < ∏ u ∈ S, u := Finset.prod_pos fun u hu => (hS u hu).pos
  have hKm : Ker m = S := by
    simp only [Ker,m]
    rw [Nat.primeFactors_mul hprod.ne' (pow_ne_zero _ hpP.ne_zero),
      Nat.primeFactors_prod hS, Nat.primeFactors_prime_pow (by omega) hpP]
    exact Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hp)
  have hlarge : M < m := by
    calc
      M < p^(M+1) := lt_trans (by omega : M < M+1) (Nat.lt_pow_self hpP.one_lt)
      _ ≤ m := Nat.le_mul_of_pos_left _ hprod
  have hm : IsA361102 m := Or.inr (by change 2 ≤ (Ker m).card; rwa [hKm])
  obtain ⟨n,hn⟩ := hc m hm
  have hlate : N+3 ≤ n := by
    by_contra! h
    have hle := Finset.le_sup (f := r) (Finset.mem_range.mpr h)
    exact (not_lt_of_ge (hn ▸ hle)) hlarge
  have hv := good hr (show 2 ≤ n by omega)
  unfold Admissible at hv
  rw [hn, hKm] at hv
  have he : n-2+1 = n-1 := by omega
  exact ⟨n-2,by omega,hv.2.1,by simpa [he] using hv.1,by simpa [he] using hv.2.2.1⟩


/-- Conversely coverage implies both residual conditions: arbitrarily large
integers with each prescribed footprint yield arbitrarily late proper returns. -/
theorem residuals_of_coverage (h : type_of% @OMA.S_oeis_a361103.main) : H1 ∧ H2 := by
  constructor
  · intro r hr S hS hcard N
    obtain ⟨i,hi,hd,_⟩ := returns_of_covers hr (h r hr) hS hcard N
    exact ⟨i,hi,hd⟩
  · intro r hr S hS hcard _ _ N
    exact returns_of_covers hr (h r hr) hS hcard N

end OMA.R_oeis_a361103_R1
