import OMAReductions.R_oeis_a360519_R1
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Order.Lattice.Nat
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.Real.Sqrt

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a360519.lean (author @Lavi246)
-- The declarations below are copied verbatim from that merged proof (all of it; only its final theorem OMA.solution is renamed to OMA.rootSolution_oeis_a360519), followed by this step's proof.


-- Problem: The Enots–Wolley permutation conjecture for the seeds 1,6.
-- Source: https://oeis.org/A360519
-- Credit: @Lavi246
-- Registered statement by @max-otc. The episode and exchange method is due
-- to Nathan Nichols (arXiv:2609.18054v5). Earlier project work in PR #162329
-- treats the recurrence, prime introductions, prime recurrence and injectivity.
-- The exchange here works in prime rank using elementary Chebyshev bounds.

/-! Factor a suitable source into its full target part, one simple prime
outside the target, and the retained part. -/

namespace A360519ExchangeFactors

open Finset

def targetPart (T : Finset ℕ) (f : ℕ) : ℕ :=
  (f.factorization.filter (· ∈ T)).prod (· ^ ·)

def outsidePart (T : Finset ℕ) (f : ℕ) : ℕ :=
  (f.factorization.filter (· ∉ T)).prod (· ^ ·)

theorem split_parts {T : Finset ℕ} {f : ℕ} (hf : f ≠ 0) :
    targetPart T f * outsidePart T f = f := by
  rw [targetPart, outsidePart, Finsupp.prod_filter_mul_prod_filter_not,
    Nat.prod_factorization_pow_eq_self hf]

private theorem filtered_factorization {f : ℕ} {P : ℕ → Prop} [DecidablePred P] :
    ((f.factorization.filter P).prod (· ^ ·)).factorization = f.factorization.filter P := by
  apply Nat.prod_pow_factorization_eq_self
  intro p hp
  rw [Finsupp.support_filter, Finset.mem_filter, Nat.support_factorization] at hp
  exact Nat.prime_of_mem_primeFactors hp.1

theorem targetPart_support (T : Finset ℕ) (f : ℕ) :
    (targetPart T f).primeFactors = f.primeFactors ∩ T := by
  rw [← Nat.support_factorization, targetPart, filtered_factorization,
    Finsupp.support_filter, Nat.support_factorization]
  ext p
  simp only [Finset.mem_filter, Finset.mem_inter]

theorem outsidePart_support (T : Finset ℕ) (f : ℕ) :
    (outsidePart T f).primeFactors = f.primeFactors \ T := by
  rw [← Nat.support_factorization, outsidePart, filtered_factorization,
    Finsupp.support_filter, Nat.support_factorization]
  ext p
  simp only [Finset.mem_filter, Finset.mem_sdiff]

theorem remove_simple_outside_prime {T : Finset ℕ} {f r : ℕ}
    (hf : f ≠ 0) (hfull : T ⊆ f.primeFactors)
    (hr : r ∈ f.primeFactors) (hrT : r ∉ T) (hsimple : ¬ r ^ 2 ∣ f) :
    ∃ v, f = targetPart T f * v * r ∧ (targetPart T f).primeFactors = T ∧
      Disjoint v.primeFactors T ∧ r ∉ v.primeFactors := by
  let c := targetPart T f
  let b := outsidePart T f
  have hsplit : c * b = f := split_parts hf
  have hct : c.primeFactors = T := by
    rw [targetPart_support, Finset.inter_eq_right.mpr hfull]
  have hbs : b.primeFactors = f.primeFactors \ T := outsidePart_support T f
  have hbr : r ∈ b.primeFactors := by rw [hbs]; exact Finset.mem_sdiff.mpr ⟨hr, hrT⟩
  obtain ⟨v, hv⟩ := Nat.dvd_of_mem_primeFactors hbr
  have hvb : v ∣ b := ⟨r, by rw [hv, Nat.mul_comm]⟩
  have hvc : Disjoint v.primeFactors T := by
    refine Finset.disjoint_left.mpr fun p hp ht => ?_
    have hb0 : b ≠ 0 := fun h => hf (by rw [← hsplit, h, mul_zero])
    have hpb := (Nat.prime_of_mem_primeFactors hp).mem_primeFactors
      ((Nat.dvd_of_mem_primeFactors hp).trans hvb) hb0
    rw [hbs] at hpb
    exact (Finset.mem_sdiff.mp hpb).2 ht
  have hrv : r ∉ v.primeFactors := by
    intro hm
    obtain ⟨u, hu⟩ := Nat.dvd_of_mem_primeFactors hm
    apply hsimple
    refine ⟨c * u, ?_⟩
    rw [← hsplit, hv, hu, pow_two]
    ac_rfl
  refine ⟨v, ?_, hct, hvc, hrv⟩
  change f = c * v * r
  rw [← hsplit, hv]
  ac_rfl

def largePrimes (Y n : ℕ) : Finset ℕ := n.primeFactors.filter (Y < ·)

private theorem largePrimes_mul {Y a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    largePrimes Y (a * b) = largePrimes Y a ∪ largePrimes Y b := by
  rw [largePrimes, Nat.primeFactors_mul ha hb, Finset.filter_union]
  rfl

private theorem largePrimes_empty {Y n : ℕ} (hn : ∀ p ∈ n.primeFactors, p ≤ Y) :
    largePrimes Y n = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨h, hY⟩ := Finset.mem_filter.mp hp
  exact (not_lt_of_ge (hn p h)) hY

private theorem largePrimes_prime {Y p : ℕ} (hp : p.Prime) (hY : Y < p) :
    largePrimes Y p = {p} := by
  simp [largePrimes, hp.primeFactors, hY]

/-- The source and the destination have the same number of large primes.
The exchanged primes are both large and absent from the retained part. -/
theorem preserves_large_count {Y c v r t ell : ℕ}
    (hc0 : c ≠ 0) (hv0 : v ≠ 0) (hr : r.Prime) (ht : t.Prime) (hell : ell.Prime)
    (hc : ∀ p ∈ c.primeFactors, p ≤ Y) (htY : t ≤ Y)
    (hrY : Y < r) (hellY : Y < ell) (hrv : r ∉ v.primeFactors) (hellv : ell ∉ v.primeFactors) :
    (largePrimes Y (c * v * r)).card = (largePrimes Y (t * v * ell)).card := by
  have ht0 : largePrimes Y t = ∅ :=
    largePrimes_empty (by simpa [ht.primeFactors] using htY)
  have hr' : r ∉ largePrimes Y v := fun h => hrv (Finset.mem_filter.mp h).1
  have hell' : ell ∉ largePrimes Y v := fun h => hellv (Finset.mem_filter.mp h).1
  rw [largePrimes_mul (mul_ne_zero hc0 hv0) hr.ne_zero,
    largePrimes_mul hc0 hv0, largePrimes_empty hc, Finset.empty_union,
    largePrimes_prime hr hrY, largePrimes_mul (mul_ne_zero ht.ne_zero hv0) hell.ne_zero,
    largePrimes_mul ht.ne_zero hv0, ht0, Finset.empty_union, largePrimes_prime hell hellY]
  rw [Finset.union_comm _ {r}, Finset.union_comm _ {ell}, Finset.singleton_union,
    Finset.singleton_union, Finset.card_insert_of_notMem hr', Finset.card_insert_of_notMem hell']


end A360519ExchangeFactors

/-! Private A360519 checkpoint. The four definitions in `Registered` are the exact
    definitions of the registered statement, in a separate namespace so no
    statement placeholder is loaded. Compare `absence-20261205/a360519-official-statement.lean`.
    Prime existence uses the same elementary fresh-prime construction as the public
    A360519 recurrence work. It does not establish the surjectivity conjecture. -/

namespace A360519Verified

namespace Registered

def InC (m : ℕ) : Prop := m = 1 ∨ 2 ≤ m.primeFactors.card

noncomputable def next : List ℕ → ℕ
  | x :: y :: l => sInf {m : ℕ | InC m ∧ m ∉ (x :: y :: l) ∧ 1 < Nat.gcd m x ∧
      Nat.Coprime m y ∧ ¬ (m.primeFactors ⊆ x.primeFactors)}
  | _ => 0

noncomputable def build : ℕ → List ℕ
  | 0 => [6, 1]
  | n + 1 => next (build n) :: build n

noncomputable def a (n : ℕ) : ℕ := (build n).reverse.getD (n - 1) 0

end Registered

open Registered

def Admissible (x y : ℕ) (tail : List ℕ) (m : ℕ) : Prop :=
  InC m ∧ m ∉ (x :: y :: tail) ∧ 1 < Nat.gcd m x ∧ Nat.Coprime m y ∧
    ¬ m.primeFactors ⊆ x.primeFactors

def HasNewPrime (x y : ℕ) : Prop := ∃ p, p ∈ x.primeFactors ∧ p ∉ y.primeFactors

theorem InC.ne_zero {m : ℕ} (hm : InC m) : m ≠ 0 := by
  intro h
  subst m
  simp [Registered.InC] at hm

theorem exists_candidate {x y : ℕ} (hy : y ≠ 0) (hnew : HasNewPrime x y)
    (tail : List ℕ) : ∃ m, Admissible x y tail m := by
  rcases hnew with ⟨p, hpx, hpny⟩
  obtain ⟨hp, hpdvd, hx⟩ := Nat.mem_primeFactors.mp hpx
  have hp_y : ¬ p ∣ y := fun h => hpny (hp.mem_primeFactors h hy)
  let bound := (x :: y :: tail).toFinset.sup id
  obtain ⟨q, hq, hqp⟩ := Nat.exists_infinite_primes (bound + x + y + p + 1)
  have hq_x : ¬ q ∣ x := fun h => by have := Nat.le_of_dvd (Nat.pos_of_ne_zero hx) h; omega
  have hq_y : ¬ q ∣ y := fun h => by have := Nat.le_of_dvd (Nat.pos_of_ne_zero hy) h; omega
  have hqp_ne : q ≠ p := by omega
  have hbig : q ≤ q * p := Nat.le_mul_of_pos_right q hp.pos
  have hg : Nat.gcd (q * p) x = p :=
    Nat.gcd_mul_of_coprime_of_dvd (hqp.coprime_iff_not_dvd.mpr hq_x) hpdvd
  have hcard : 2 ≤ (q * p).primeFactors.card := by
    rw [Nat.primeFactors_mul hqp.ne_zero hp.ne_zero, hqp.primeFactors, hp.primeFactors]
    simp [hqp_ne]
  refine ⟨q * p, Or.inr hcard, ?_, by simpa [hg] using hp.one_lt, ?_, ?_⟩
  · intro hmem
    have hle : q * p ≤ bound := Finset.le_sup (f := id) (List.mem_toFinset.mpr hmem)
    omega
  · exact Nat.coprime_mul_iff_left.mpr ⟨hqp.coprime_iff_not_dvd.mpr hq_y,
      hp.coprime_iff_not_dvd.mpr hp_y⟩
  · intro hsub
    have hqmem := hqp.mem_primeFactors (dvd_mul_right q p) (mul_ne_zero hqp.ne_zero hp.ne_zero)
    exact hq_x (Nat.dvd_of_mem_primeFactors (hsub hqmem))

theorem next_admissible {x y : ℕ} (hy : y ≠ 0) (hnew : HasNewPrime x y)
    (tail : List ℕ) : Admissible x y tail (next (x :: y :: tail)) := by
  exact Nat.sInf_mem (s := {m | Admissible x y tail m}) (exists_candidate hy hnew tail)

theorem next_le {x y m : ℕ} {tail : List ℕ} (hm : Admissible x y tail m) :
    next (x :: y :: tail) ≤ m := by
  exact Nat.sInf_le (s := {n | Admissible x y tail n}) hm

theorem HasNewPrime.of_admissible {x y m : ℕ} {tail : List ℕ}
    (hm : Admissible x y tail m) : HasNewPrime m x := by
  classical
  by_contra h
  exact hm.2.2.2.2 (fun p hp => Classical.byContradiction fun hn => h ⟨p, hp, hn⟩)

theorem build_good (n : ℕ) :
    ∃ x y tail, build n = x :: y :: tail ∧ InC x ∧ InC y ∧ HasNewPrime x y ∧
      (build n).Nodup ∧ ∀ z ∈ build n, InC z := by
  induction n with
  | zero =>
    have h6 : InC 6 := Or.inr (by
      rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.primeFactors_mul (by decide) (by decide),
        Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
      simp)
    have h2 : 2 ∈ (6 : ℕ).primeFactors := Nat.prime_two.mem_primeFactors (by decide) (by decide)
    refine ⟨6, 1, [], rfl, h6, Or.inl rfl, ⟨2, h2, by simp⟩, ?_, ?_⟩
    · simp [build]
    · intro z hz
      simp [build] at hz
      rcases hz with rfl | rfl
      · exact h6
      · exact Or.inl rfl
  | succ n ih =>
    obtain ⟨x, y, tail, eq, hx, hy, hnew, hnodup, hmem⟩ := ih
    have hnext : Admissible x y tail (next (build n)) := by
      rw [eq]
      exact next_admissible (InC.ne_zero hy) hnew tail
    refine ⟨next (build n), x, y :: tail, by simp only [build, eq], hnext.1, hx,
      HasNewPrime.of_admissible hnext, ?_, ?_⟩
    · rw [build, List.nodup_cons]
      exact ⟨by simpa only [eq] using hnext.2.1, hnodup⟩
    · intro z hz
      simp only [build, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hnext.1
      · exact hmem z hz

theorem length_build (n : ℕ) : (build n).length = n + 2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [build, List.length_cons, ih]

theorem getD_stable {k start finish : ℕ} (ht : start ≤ finish) (hk : k < start + 2) :
    (build finish).reverse.getD k 0 = (build start).reverse.getD k 0 := by
  induction finish, ht using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [build, List.reverse_cons, List.getD_append (h := by simp only [List.length_reverse, length_build]; omega)]
    exact ih

theorem getD_eq_a {n k : ℕ} (hk : k < n + 2) : (build n).reverse.getD k 0 = a (k + 1) := by
  let t := min n (k + 1)
  have ht₁ : t ≤ n := min_le_left ..
  have ht₂ : t ≤ k + 1 := min_le_right ..
  have hk' : k < t + 2 := by dsimp [t]; omega
  rw [getD_stable ht₁ hk', a, Nat.add_sub_cancel, getD_stable ht₂ hk']

theorem greedy_step (n : ℕ) : a (n + 3) = next (build n) := by
  have h := @getD_eq_a (n + 1) (n + 2) (by omega)
  rw [build, List.reverse_cons,
    List.getD_append_right (h := by simp [length_build]), List.length_reverse, length_build] at h
  simpa using h.symm

theorem greedy_range_containment {n : ℕ} (hn : 1 ≤ n) : InC (a n) := by
  obtain ⟨x, y, tail, eq, hx, hy, hp, hd, hmember⟩ := build_good n
  have hidx : n - 1 < (build n).reverse.length := by
    rw [List.length_reverse, length_build]
    omega
  apply hmember
  rw [a, List.getD_eq_getElem _ _ hidx, ← List.mem_reverse]
  exact List.getElem_mem hidx

theorem greedy_injective {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (he : a i = a j) : i = j := by
  let N := max i j
  have hlen : (build N).reverse.length = N + 2 := by simp only [List.length_reverse, length_build]
  have hi' : i - 1 < N + 2 := by dsimp [N]; omega
  have hj' : j - 1 < N + 2 := by dsimp [N]; omega
  have hgi := getD_eq_a hi'
  have hgj := getD_eq_a hj'
  rw [show i - 1 + 1 = i by omega] at hgi
  rw [show j - 1 + 1 = j by omega] at hgj
  have hget : (build N).reverse.getD (i - 1) 0 = (build N).reverse.getD (j - 1) 0 :=
    hgi.trans (he.trans hgj.symm)
  obtain ⟨x, y, tail, eq, hx, hy, hp, hnodup, hm⟩ := build_good N
  have hin : i - 1 < (build N).reverse.length := by simpa only [hlen] using hi'
  have hjn : j - 1 < (build N).reverse.length := by simpa only [hlen] using hj'
  rw [List.getD_eq_getElem _ _ hin, List.getD_eq_getElem _ _ hjn] at hget
  have hrev : (build N).reverse.Nodup := List.nodup_reverse.mpr hnodup
  have hidx := (List.Nodup.getElem_inj_iff hrev).mp hget
  omega

theorem last_two (n : ℕ) : ∃ tail, build n = a (n + 2) :: a (n + 1) :: tail := by
  induction n with
  | zero =>
    have h1 := @getD_eq_a 0 0 (by decide)
    have h2 := @getD_eq_a 0 1 (by decide)
    change 1 = a 1 at h1
    change 6 = a 2 at h2
    exact ⟨[], by rw [← h1, ← h2]; rfl⟩
  | succ n ih =>
    obtain ⟨tail, h⟩ := ih
    refine ⟨a (n + 1) :: tail, ?_⟩
    rw [build, ← greedy_step, h]

theorem greedy_admissible (n : ℕ) : ∃ tail, build n = a (n + 2) :: a (n + 1) :: tail ∧
    Admissible (a (n + 2)) (a (n + 1)) tail (a (n + 3)) := by
  obtain ⟨tail, ht⟩ := last_two n
  obtain ⟨x, y, l, heq, hx, hy, hp, hn, hm⟩ := build_good n
  have h : x :: y :: l = a (n + 2) :: a (n + 1) :: tail := heq.symm.trans ht
  obtain ⟨hx', ht'⟩ := List.cons.inj h
  obtain ⟨hy', hl'⟩ := List.cons.inj ht'
  subst x
  subst y
  subst l
  refine ⟨tail, ht, ?_⟩
  rw [greedy_step, ht]
  exact next_admissible (InC.ne_zero hy) hp tail


end A360519Verified

/-! A concrete proper destination for a rank exchange in A360519. The analytic
rank comparison supplies the strict bound on the inserted prime. -/

namespace A360519Verified.Exchange

open Registered

/-- A term meets the target support but fails to contain all of it. -/
def Proper (T : Finset ℕ) (m : ℕ) : Prop :=
  (∃ p ∈ T, p ∈ m.primeFactors) ∧ ∃ q ∈ T, q ∉ m.primeFactors

/-- An outside prime of the source supplies overlap after a free predecessor
or novelty after a full predecessor. -/
def Protected (T : Finset ℕ) (f b h : ℕ) : Prop :=
  h ∈ f.primeFactors ∧ h ∉ T ∧
    ((Disjoint b.primeFactors T ∧ h ∈ b.primeFactors) ∨
      (T ⊆ b.primeFactors ∧ h ∉ b.primeFactors))

theorem exists_protected (n : ℕ) {T : Finset ℕ}
    (hprev : Disjoint (a (n + 2)).primeFactors T ∨ T ⊆ (a (n + 2)).primeFactors) :
    ∃ h, Protected T (a (n + 3)) (a (n + 2)) h := by
  obtain ⟨tail, _, hsource⟩ := greedy_admissible n
  rcases hprev with hfree | hfull
  · obtain ⟨h, hp, hdvd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hsource.2.2.1)
    obtain ⟨hdvdSource, hdvdPrev⟩ := Nat.dvd_gcd_iff.mp hdvd
    have hmSource := hp.mem_primeFactors hdvdSource (InC.ne_zero hsource.1)
    have hmPrev := hp.mem_primeFactors hdvdPrev
      (InC.ne_zero (greedy_range_containment (by omega : 1 ≤ n + 2)))
    exact ⟨h, hmSource, fun hmT => Finset.disjoint_left.mp hfree hmPrev hmT,
      Or.inl ⟨hfree, hmPrev⟩⟩
  · obtain ⟨h, hmSource, hnPrev⟩ := HasNewPrime.of_admissible hsource
    exact ⟨h, hmSource, fun hmT => hnPrev (hfull hmT), Or.inr ⟨hfull, hnPrev⟩⟩

/-- Every smaller value satisfying the three local selection conditions and
the ambient range condition occurs at a positive earlier index. -/
theorem earlier_of_lt (n : ℕ) {w : ℕ} (hlt : w < a (n + 3)) (hc : InC w)
    (hoverlap : 1 < Nat.gcd w (a (n + 2))) (havoid : Nat.Coprime w (a (n + 1)))
    (hnew : HasNewPrime w (a (n + 2))) :
    ∃ j, 1 ≤ j ∧ j < n + 3 ∧ a j = w := by
  obtain ⟨tail, ht⟩ := last_two n
  have hmem : w ∈ build n := by
    by_contra hn
    have hadm : Admissible (a (n + 2)) (a (n + 1)) tail w := by
      obtain ⟨p, hpw, hpnot⟩ := hnew
      exact ⟨hc, by simpa only [ht] using hn, hoverlap, havoid, fun hsub => hpnot (hsub hpw)⟩
    have hle := next_le hadm
    rw [greedy_step, ht] at hlt
    exact (not_lt_of_ge hle) hlt
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem (List.mem_reverse.mpr hmem)
  have hk' : k < n + 2 := by simpa only [List.length_reverse, length_build] using hk
  have ha := getD_eq_a hk'
  rw [List.getD_eq_getElem _ _ hk, hget] at ha
  exact ⟨k + 1, by omega, by omega, ha.symm⟩

/-- The concrete replacement in the rank exchange. Here `c` is the full
target part of the source and `v` is its target-free retained part. The
rank-window argument provides `ell < (c / t) * r`. -/
theorem earlier_proper_replacement (n : ℕ) {T : Finset ℕ} {c v r t ell h : ℕ}
    (hT : 2 ≤ T.card) (hf : a (n + 3) = c * v * r) (hc : c.primeFactors = T)
    (hv : Disjoint v.primeFactors T) (ht : t ∈ T) (hr : r.Prime)
    (hell : ell.Prime) (hellT : ell ∉ T)
    (hprotected : Protected T (a (n + 3)) (a (n + 2)) h) (hrh : r ≠ h)
    (hellAvoid : ¬ ell ∣ a (n + 1) * v) (hellBound : ell < (c / t) * r) :
    (t * v * ell).primeFactors ∩ T = {t} ∧
      ∃ j, 1 ≤ j ∧ j < n + 3 ∧ a j = t * v * ell ∧ Proper T (a j) := by
  obtain ⟨tail, _, hsource⟩ := greedy_admissible n
  have hf0 : c * v * r ≠ 0 := hf ▸ InC.ne_zero hsource.1
  have hc0 : c ≠ 0 := fun he => hf0 (by simp [he])
  have hv0 : v ≠ 0 := fun he => hf0 (by simp [he])
  have htC : t ∈ c.primeFactors := hc.symm ▸ ht
  obtain ⟨htp, htd, _⟩ := Nat.mem_primeFactors.mp htC
  obtain ⟨hhF, hhT, hprev⟩ := hprotected
  obtain ⟨hhp, hhdF, _⟩ := Nat.mem_primeFactors.mp hhF
  have hhd : h ∣ v := by
    rw [hf] at hhdF
    rcases hhp.dvd_mul.mp hhdF with hcv | hhr
    · rcases hhp.dvd_mul.mp hcv with hhc | hhv
      · exact (hhT (hc ▸ hhp.mem_primeFactors hhc hc0)).elim
      · exact hhv
    · exact (hrh ((Nat.prime_dvd_prime_iff_eq hhp hr).mp hhr).symm).elim
  let w := t * v * ell
  have hw0 : w ≠ 0 := mul_ne_zero (mul_ne_zero htp.ne_zero hv0) hell.ne_zero
  have htdw : t ∣ w := dvd_trans (dvd_mul_right t v) (dvd_mul_right (t * v) ell)
  have hhdw : h ∣ w := dvd_trans (dvd_trans hhd (dvd_mul_left v t))
    (dvd_mul_right (t * v) ell)
  have htw := htp.mem_primeFactors htdw hw0
  have hhw := hhp.mem_primeFactors hhdw hw0
  have htwo : ({t, h} : Finset ℕ) ⊆ w.primeFactors := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact htw
    · rwa [Finset.mem_singleton.mp hp]
  have hwC : InC w := Or.inr (by
    have hcard := Finset.card_le_card htwo
    simpa [show t ≠ h from fun e => hhT (e ▸ ht)] using hcard)
  have hinter : w.primeFactors ∩ T = {t} := by
    ext p
    dsimp [w]
    rw [Nat.primeFactors_mul (mul_ne_zero htp.ne_zero hv0) hell.ne_zero,
      Nat.primeFactors_mul htp.ne_zero hv0, htp.primeFactors, hell.primeFactors]
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨(rfl | hpv) | rfl, hpT⟩
      · rfl
      · exact (Finset.disjoint_left.mp hv hpv hpT).elim
      · exact (hellT hpT).elim
    · rintro rfl
      exact ⟨Or.inl (Or.inl rfl), ht⟩
  have hproper : Proper T w := by
    refine ⟨⟨t, ht, htw⟩, ?_⟩
    by_contra hn
    have hsub : T ⊆ w.primeFactors ∩ T := by
      intro q hq
      exact Finset.mem_inter.mpr ⟨by
        by_contra hqw
        exact hn ⟨q, hq, hqw⟩, hq⟩
    have hcard := Finset.card_le_card hsub
    rw [hinter, Finset.card_singleton] at hcard
    omega
  have hlt : w < a (n + 3) := by
    calc
      w = (t * v) * ell := rfl
      _ < (t * v) * ((c / t) * r) := Nat.mul_lt_mul_of_pos_left hellBound
        (Nat.mul_pos htp.pos (Nat.pos_of_ne_zero hv0))
      _ = (t * (c / t)) * v * r := by ac_rfl
      _ = a (n + 3) := by rw [Nat.mul_div_cancel' htd, hf]
  have htvf : t * v ∣ a (n + 3) := by
    rw [hf, ← Nat.mul_div_cancel' htd]
    rw [show t * (c / t) * v * r = (t * v) * ((c / t) * r) by ac_rfl]
    exact dvd_mul_right _ _
  have hwavoid : Nat.Coprime w (a (n + 1)) := by
    have hndvd : ¬ ell ∣ a (n + 1) := fun hd => hellAvoid (dvd_trans hd (dvd_mul_right _ _))
    exact Nat.coprime_mul_iff_left.mpr
      ⟨hsource.2.2.2.1.coprime_dvd_left htvf, hell.coprime_iff_not_dvd.mpr hndvd⟩
  have hlocal : 1 < Nat.gcd w (a (n + 2)) ∧ HasNewPrime w (a (n + 2)) := by
    have hg := Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left (n := a (n + 2)) hw0)
    rcases hprev with ⟨hfree, hhPrev⟩ | ⟨hfull, hhNew⟩
    · have hd := Nat.dvd_gcd hhdw (Nat.dvd_of_mem_primeFactors hhPrev)
      exact ⟨hhp.one_lt.trans_le (Nat.le_of_dvd hg hd),
        ⟨t, htw, fun hh => Finset.disjoint_left.mp hfree hh ht⟩⟩
    · have hd := Nat.dvd_gcd htdw (Nat.dvd_of_mem_primeFactors (hfull ht))
      exact ⟨htp.one_lt.trans_le (Nat.le_of_dvd hg hd), ⟨h, hhw, hhNew⟩⟩
  obtain ⟨j, hj, hjlt, hja⟩ := earlier_of_lt n hlt hwC hlocal.1 hwavoid hlocal.2
  exact ⟨hinter, j, hj, hjlt, hja, hja.symm ▸ hproper⟩


end A360519Verified.Exchange

/-! The one-based prime-rank window gives actual earlier proper terms.
This module uses the finite rank inequality produced by the analytic argument. -/

namespace A360519Verified.RankEndpoints

open Exchange Registered

/-- Rank `j > 0` is realized by the prime at zero-based index `j - 1`. -/
theorem inclusive_rank_nth {j : ℕ} (hj : 0 < j) :
    Nat.primeCounting (Nat.nth Nat.Prime (j - 1)) = j := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]
  simp only [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime,
    Nat.prime_nth_prime, if_true]
  omega

/-- A strict bound on inclusive ranks implies a strict bound on the prime itself,
even when the upper numerical endpoint is prime. -/
theorem nth_lt_of_lt_inclusive_rank {j m : ℕ} (hj : 0 < j)
    (hjm : j < Nat.primeCounting m) : Nat.nth Nat.Prime (j - 1) < m := by
  have hcount := Nat.count_succ Nat.Prime m
  change j < Nat.count Nat.Prime (m + 1) at hjm
  rw [hcount] at hjm
  apply Nat.nth_lt_of_lt_count
  split at hjm <;> omega

/-- Translate the integer inequalities defining the exchange window directly
into a prime in the required size range. -/
theorem prime_in_window {r d j : ℕ} (hd : 2 ≤ d)
    (hlo : 63 * d * r.primeCounting < 100 * j)
    (hhi : 100 * j < 64 * d * r.primeCounting)
    (hgrowth : 64 * d * r.primeCounting < 100 * (d * r).primeCounting) :
    (Nat.nth Nat.Prime (j - 1)).Prime ∧
      r < Nat.nth Nat.Prime (j - 1) ∧ Nat.nth Nat.Prime (j - 1) < d * r ∧
      (Nat.nth Nat.Prime (j - 1)).primeCounting = j := by
  have hj : 0 < j := by omega
  have hirank : r.primeCounting < j := by
    have hcoef : 126 * r.primeCounting ≤ 63 * d * r.primeCounting := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 63 hd)
    omega
  have hupper : j < (d * r).primeCounting := by omega
  have hrank := inclusive_rank_nth hj
  refine ⟨Nat.prime_nth_prime _, ?_, nth_lt_of_lt_inclusive_rank hj hupper, hrank⟩
  by_contra! h
  have hmono := Nat.monotone_primeCounting h
  omega

/-- Every allowed integer rank produces an actual earlier proper term. -/
theorem earlier_proper_at_rank (n : ℕ) {T : Finset ℕ} {c v r t h j : ℕ}
    (hT : 2 ≤ T.card) (hf : a (n + 3) = c * v * r) (hc : c.primeFactors = T)
    (hv : Disjoint v.primeFactors T) (ht : t ∈ T)
    (hr : r.Prime) (hrT : ∀ u ∈ T, u < r) (hrh : r ≠ h)
    (hprotected : Protected T (a (n + 3)) (a (n + 2)) h)
    (hd : 2 ≤ c / t) (hlo : 63 * (c / t) * r.primeCounting < 100 * j)
    (hhi : 100 * j < 64 * (c / t) * r.primeCounting)
    (hgrowth : 64 * (c / t) * r.primeCounting < 100 * (c / t * r).primeCounting)
    (havoid : ¬ Nat.nth Nat.Prime (j - 1) ∣ a (n + 1) * v) :
    let ell := Nat.nth Nat.Prime (j - 1)
    (t * v * ell).primeFactors ∩ T = {t} ∧
      ∃ k, 1 ≤ k ∧ k < n + 3 ∧ a k = t * v * ell ∧ Proper T (a k) := by
  obtain ⟨hell, hrl, hupper, _⟩ := prime_in_window hd hlo hhi hgrowth
  have hellT : Nat.nth Nat.Prime (j - 1) ∉ T := fun hmem =>
    (not_lt_of_gt hrl) (hrT _ hmem)
  exact earlier_proper_replacement n hT hf hc hv ht hr hell hellT
    hprotected hrh havoid hupper


end A360519Verified.RankEndpoints

/-! At a fixed historical destination the inserted prime, full target part
and removed rank uniquely determine the whole exchange. -/

namespace A360519ExchangeInjectivity

open A360519Verified A360519Verified.Registered

theorem inclusive_rank_injective {r s : ℕ} (hr : r.Prime) (hs : s.Prime)
    (hcount : r.primeCounting = s.primeCounting) : r = s := by
  change Nat.count Nat.Prime (r + 1) = Nat.count Nat.Prime (s + 1) at hcount
  rw [Nat.count_succ Nat.Prime r, Nat.count_succ Nat.Prime s, if_pos hr, if_pos hs] at hcount
  exact Nat.count_injective hr hs (Nat.add_right_cancel hcount)

/-- The exact inverse data needed to count each incoming weight once. -/
theorem incoming_reconstruct {T : Finset ℕ}
    {n₁ n₂ c₁ c₂ v₁ v₂ r₁ r₂ t₁ t₂ ell₁ ell₂ : ℕ}
    (ha₁ : a (n₁ + 3) = c₁ * v₁ * r₁) (ha₂ : a (n₂ + 3) = c₂ * v₂ * r₂)
    (hr₁ : r₁.Prime) (hr₂ : r₂.Prime) (ht₁ : t₁.Prime) (hell₁ : ell₁.Prime)
    (hpath₁ : (t₁ * v₁ * ell₁).primeFactors ∩ T = {t₁})
    (hpath₂ : (t₂ * v₂ * ell₂).primeFactors ∩ T = {t₂})
    (hvalue : t₁ * v₁ * ell₁ = t₂ * v₂ * ell₂)
    (hell : ell₁ = ell₂) (hc : c₁ = c₂) (hi : r₁.primeCounting = r₂.primeCounting) :
    n₁ = n₂ ∧ t₁ = t₂ ∧ r₁ = r₂ ∧ v₁ = v₂ := by
  have hsingle : ({t₁} : Finset ℕ) = {t₂} := by rw [← hpath₁, hvalue, hpath₂]
  have hm : t₁ ∈ ({t₂} : Finset ℕ) := hsingle ▸ Finset.mem_singleton_self t₁
  have ht : t₁ = t₂ := Finset.mem_singleton.mp hm
  have hrc := inclusive_rank_injective hr₁ hr₂ hi
  have h0 : t₁ * v₁ * ell₁ = t₁ * v₂ * ell₁ := by simpa only [← ht, ← hell] using hvalue
  have hv := Nat.eq_of_mul_eq_mul_left ht₁.pos (Nat.eq_of_mul_eq_mul_right hell₁.pos h0)
  have hagree : a (n₁ + 3) = a (n₂ + 3) := by rw [ha₁, ha₂, hc, hv, hrc]
  have hstep := greedy_injective (by omega) (by omega) hagree
  exact ⟨Nat.add_right_cancel hstep, ht, hrc, hv⟩


end A360519ExchangeInjectivity

/-! The elementary rescaling lemma and forward rank count used in the
A360519 argument. These lemmas need no prime-distribution imports. -/

namespace A360519PowerScales

theorem consecutivePowers (u p x : Nat) (hu : 0 < u) (hp : 1 < p) (hx : u ≤ x) :
    ∃ i, p ^ i * u ≤ x ∧ x < p ^ (i + 1) * u := by
  have search : ∀ j, x < p ^ j * u → ∃ i, p ^ i * u ≤ x ∧ x < p ^ (i + 1) * u := by
    intro j
    induction j with
    | zero => simp [Nat.not_lt.mpr hx]
    | succ j ih =>
      intro h
      by_cases hj : p ^ j * u ≤ x
      · exact ⟨j, hj, h⟩
      · exact ih (Nat.lt_of_not_ge hj)
  exact search x (Nat.lt_of_lt_of_le (Nat.lt_pow_self hp)
    (Nat.le_mul_of_pos_right _ hu))

theorem above (u p x : Nat) (hu : 0 < u) (hp : 1 < p) (hx : u ≤ x) :
    ∃ i, 0 < i ∧ x < p ^ i * u ∧ p ^ i * u ≤ p * x := by
  obtain ⟨i, hl, hr⟩ := consecutivePowers u p x hu hp hx
  refine ⟨i + 1, Nat.zero_lt_succ _, hr, ?_⟩
  simpa only [Nat.pow_succ', Nat.mul_assoc] using Nat.mul_le_mul_left p hl

theorem below (u p x : Nat) (hu : 0 < u) (hp : 1 < p) (hx : u < x) :
    ∃ i, p ^ i * u < x ∧ x ≤ p * (p ^ i * u) ∧ (p * u < x → 0 < i) := by
  obtain ⟨i, hl, hr⟩ := consecutivePowers u p (x - 1) hu hp (by omega)
  rw [Nat.pow_succ', Nat.mul_assoc] at hr
  refine ⟨i, by omega, by omega, fun h => ?_⟩
  cases i with
  | zero => simp at hr; omega
  | succ i => exact Nat.zero_lt_succ _

/-- Integer ranks satisfying the strict forward exchange inequalities. -/
def forwardRanks (scaledRank : Nat) : List Nat :=
  List.range' (63 * scaledRank / 100 + 1)
    ((64 * scaledRank - 1) / 100 - 63 * scaledRank / 100)

theorem memForwardRanks {i c : Nat} :
    i ∈ forwardRanks c ↔ 63 * c < 100 * i ∧ 100 * i < 64 * c := by
  rw [forwardRanks, List.mem_range'_1]
  omega

theorem forwardRanksLength (c : Nat) : c ≤ 100 * ((forwardRanks c).length + 1) := by
  simp only [forwardRanks, List.length_range']
  omega

/-- The uniform strict exchange factor, after clearing natural denominators. -/
theorem rankExchangeGap (p q : Nat) (hp : 2 ≤ p) (hq : 3 ≤ q) :
    10395 * (p * q) ≤ 6237 * ((p - 1) * (q - 1) * (p + q)) := by
  let b := (p - 1) * (q - 1)
  have pb : p ≤ b := calc
    p ≤ (p - 1) * 2 := by omega
    _ ≤ b := Nat.mul_le_mul_left _ (by omega)
  have qb : 2 * q ≤ 3 * b := calc
    2 * q ≤ 3 * (q - 1) := by omega
    _ ≤ (p - 1) * (3 * (q - 1)) := Nat.le_mul_of_pos_left _ (by omega)
    _ = 3 * b := by dsimp [b]; ac_rfl
  have first : 3 * (p * q) ≤ (3 * b) * q := by
    simpa only [Nat.mul_assoc] using
      Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right q pb)
  have second : 2 * (p * q) ≤ (3 * b) * p := by
    have hb := Nat.mul_le_mul_right p qb
    simpa only [show 2 * q * p = 2 * (p * q) by ac_rfl] using hb
  have bound : 5 * (p * q) ≤ 3 * (b * (p + q)) := by
    have h := Nat.add_le_add first second
    rw [← Nat.mul_add, ← Nat.add_mul] at h
    simpa only [Nat.mul_assoc, Nat.add_comm] using h
  simpa only [b, ← Nat.mul_assoc] using Nat.mul_le_mul_left 2079 bound

end A360519PowerScales

/-! Finite integer-window bounds for the outgoing and incoming exchanges. -/

namespace A360519RankWindows

open Finset

/-- The possible ranks for a given `scale = d * rank r`. -/
def outgoing (scale : ℕ) : Finset ℕ :=
  Ioo (63 * scale / 100) ((64 * scale + 99) / 100)

theorem mem_outgoing {scale j : ℕ} :
    j ∈ outgoing scale ↔ 63 * scale < 100 * j ∧ 100 * j < 64 * scale := by
  rw [outgoing, Finset.mem_Ioo]
  omega

theorem outgoing_count (scale : ℕ) :
    scale ≤ 100 * ((outgoing scale).card + 1) := by
  rw [outgoing, Nat.card_Ioo]
  omega

/-- Excluding forbidden ranks costs at most one unit of cardinality per rank. -/
theorem outgoing_count_excluding (scale : ℕ) (forbidden : Finset ℕ) :
    scale ≤ 100 * (((outgoing scale) \ forbidden).card + forbidden.card + 1) := by
  have hc := Finset.card_le_card_sdiff_add_card (s := outgoing scale) (t := forbidden)
  have ho := outgoing_count scale
  omega

private theorem card_le_width (s : Finset ℕ) {a b : ℚ} (hab : a ≤ b)
    (hwin : ∀ i ∈ s, a < (i : ℚ) ∧ (i : ℚ) < b) :
    (s.card : ℚ) ≤ b - a + 1 := by
  by_cases hn : s.Nonempty
  · let m := s.min' hn
    let M := s.max' hn
    have hm : m ∈ s := s.min'_mem hn
    have hM : M ∈ s := s.max'_mem hn
    have hsub : s ⊆ Icc m M := fun i hi =>
      Finset.mem_Icc.mpr ⟨s.min'_le i hi, s.le_max' i hi⟩
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard
    have hle : m ≤ M := s.min'_le M hM
    have hcard' : s.card + m ≤ M + 1 := by omega
    have hcast : (s.card : ℚ) + (m : ℚ) ≤ (M : ℚ) + 1 := by exact_mod_cast hcard'
    linarith only [hcast, (hwin m hm).1, (hwin M hM).2]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty, Nat.cast_zero]
    linarith

/-- Incoming reciprocal sum. In the exchange window `b - a = a / 63`. -/
theorem incoming_reciprocal (s : Finset ℕ) {a b : ℚ} (ha : 0 < a)
    (hwidth : b - a = a / 63)
    (hwin : ∀ i ∈ s, a < (i : ℚ) ∧ (i : ℚ) < b) :
    (∑ i ∈ s, (1 : ℚ) / (i : ℚ)) ≤ 1 / 63 + 1 / a := by
  have hab : a ≤ b := by linarith
  have hcard := card_le_width s hab hwin
  calc
    _ ≤ ∑ _i ∈ s, (1 : ℚ) / a := by
      exact Finset.sum_le_sum fun i hi => one_div_le_one_div_of_le ha (hwin i hi).1.le
    _ = (s.card : ℚ) / a := by simp [div_eq_mul_inv]
    _ ≤ (b - a + 1) / a := div_le_div_of_nonneg_right hcard ha.le
    _ = 1 / 63 + 1 / a := by rw [hwidth]; field_simp


end A360519RankWindows

/-! The rational outgoing weight of the integer-rank exchanges from one full source.
The eligible removals and forbidden ranks are supplied by the source construction. -/

namespace A360519OutgoingWeights

open Finset

/-- Each edge has the same weight for a fixed source and removed rank. -/
def edgeWeight (c k i : ℕ) : ℚ := 1 / ((c : ℚ) * k * i)

def allowedRanks (c t i : ℕ) (forbidden : Finset ℕ) : Finset ℕ :=
  A360519RankWindows.outgoing (c / t * i) \ forbidden

theorem mem_allowedRanks {c t i j : ℕ} {forbidden : Finset ℕ} :
    j ∈ allowedRanks c t i forbidden ↔
      (63 * (c / t) * i < 100 * j ∧ 100 * j < 64 * (c / t) * i) ∧ j ∉ forbidden := by
  rw [allowedRanks, Finset.mem_sdiff, A360519RankWindows.mem_outgoing]
  simp only [Nat.mul_assoc]

/-- The rank sum for one choice of removed prime and target prime. -/
def targetWeight (c k t i : ℕ) (forbidden : Finset ℕ) : ℚ :=
  ∑ _j ∈ allowedRanks c t i forbidden, edgeWeight c k i

def rankError (c k i : ℕ) (forbidden : Finset ℕ) : ℚ :=
  ((forbidden.card : ℚ) + 1) / ((c : ℚ) * k * i)

/-- The lost weight comes from the forbidden ranks and one unit of rounding. -/
theorem targetWeight_lower {c k t i : ℕ} (forbidden : Finset ℕ)
    (hc : 0 < c) (hk : 0 < k) (ht : 0 < t) (hi : 0 < i) (htd : t ∣ c) :
    1 / (100 * (t : ℚ) * k) ≤ targetWeight c k t i forbidden + rankError c k i forbidden := by
  let s := allowedRanks c t i forbidden
  let denom : ℚ := (c : ℚ) * k * i
  have hcQ : (0 : ℚ) < c := by exact_mod_cast hc
  have hkQ : (0 : ℚ) < k := by exact_mod_cast hk
  have htQ : (0 : ℚ) < t := by exact_mod_cast ht
  have hiQ : (0 : ℚ) < i := by exact_mod_cast hi
  have hdpos : 0 < denom := mul_pos (mul_pos hcQ hkQ) hiQ
  have hcount : c / t * i ≤ 100 * (s.card + forbidden.card + 1) :=
    A360519RankWindows.outgoing_count_excluding (c / t * i) forbidden
  have hcountQ : ((c / t : ℕ) : ℚ) * i ≤ 100 * ((s.card : ℚ) + forbidden.card + 1) := by
    exact_mod_cast hcount
  have hquot : ((c / t : ℕ) : ℚ) = (c : ℚ) / t := by
    apply (eq_div_iff htQ.ne').2
    have hmul : (t : ℚ) * ((c / t : ℕ) : ℚ) = (c : ℚ) := by
      exact_mod_cast Nat.mul_div_cancel' htd
    simpa only [mul_comm] using hmul
  have hdivide : ((c / t : ℕ) : ℚ) * i / 100 ≤ (s.card : ℚ) + forbidden.card + 1 := by
    apply (div_le_iff₀ (by norm_num : (0 : ℚ) < 100)).2
    rw [mul_comm ((s.card : ℚ) + forbidden.card + 1) 100]
    exact hcountQ
  calc
    _ = (((c / t : ℕ) : ℚ) * i / 100) / denom := by
      rw [hquot]
      dsimp [denom]
      field_simp [hcQ.ne', hkQ.ne', htQ.ne', hiQ.ne']
    _ ≤ ((s.card : ℚ) + forbidden.card + 1) / denom :=
      div_le_div_of_nonneg_right hdivide hdpos.le
    _ = targetWeight c k t i forbidden + rankError c k i forbidden := by
      simp [s, denom, targetWeight, edgeWeight, rankError, div_eq_mul_inv, add_mul, add_assoc]

/-- Sum one weight per eligible triple of removed prime, target prime and inserted rank. -/
def outgoingWeight (c k : ℕ) (eligible targets : Finset ℕ)
    (rank : ℕ → ℕ) (forbidden : ℕ → Finset ℕ) : ℚ :=
  ∑ r ∈ eligible, ∑ t ∈ targets, targetWeight c k t (rank r) (forbidden r)

def twoTargetError (c k : ℕ) (eligible : Finset ℕ)
    (rank : ℕ → ℕ) (forbidden : ℕ → Finset ℕ) : ℚ :=
  ∑ r ∈ eligible, 2 * rankError c k (rank r) (forbidden r)

def outgoingRate (p q : ℕ) : ℚ :=
  (99 / 10000 : ℚ) * (1 / (p : ℚ) + 1 / (q : ℚ))

/-- Summing over the two distinct target primes gives the manuscript's rate
when at most one of the at least one hundred removals is protected. -/
theorem outgoingWeight_lower {c k p q : ℕ} (eligible : Finset ℕ)
    (rank : ℕ → ℕ) (forbidden : ℕ → Finset ℕ)
    (hc : 0 < c) (hk : 100 ≤ k) (heligible : k ≤ eligible.card + 1)
    (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q) (hpd : p ∣ c) (hqd : q ∣ c)
    (hrank : ∀ r ∈ eligible, 0 < rank r) :
    outgoingRate p q ≤
      outgoingWeight c k eligible {p, q} rank forbidden + twoTargetError c k eligible rank forbidden := by
  let rate : ℚ := 1 / (100 * (p : ℚ) * k) + 1 / (100 * (q : ℚ) * k)
  have hk0 : 0 < k := by omega
  have hkQ : (0 : ℚ) < k := by exact_mod_cast hk0
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hp
  have hqQ : (0 : ℚ) < q := by exact_mod_cast hq
  have hcount : 99 * k ≤ 100 * eligible.card := by omega
  have hcountQ : (99 : ℚ) * k ≤ 100 * (eligible.card : ℚ) := by exact_mod_cast hcount
  have hratio : (99 / 100 : ℚ) ≤ (eligible.card : ℚ) / k := by
    apply (div_le_div_iff₀ (by norm_num : (0 : ℚ) < 100) hkQ).2
    rw [mul_comm (eligible.card : ℚ) 100]
    exact hcountQ
  have hnonneg : 0 ≤ 1 / (100 * (p : ℚ)) + 1 / (100 * (q : ℚ)) :=
    add_nonneg (one_div_nonneg.mpr (mul_nonneg (by norm_num) hpQ.le))
      (one_div_nonneg.mpr (mul_nonneg (by norm_num) hqQ.le))
  calc
    outgoingRate p q =
        (99 / 100 : ℚ) * (1 / (100 * (p : ℚ)) + 1 / (100 * (q : ℚ))) := by
      unfold outgoingRate
      field_simp [hpQ.ne', hqQ.ne']
      ring
    _ ≤ ((eligible.card : ℚ) / k) * (1 / (100 * (p : ℚ)) + 1 / (100 * (q : ℚ))) :=
      mul_le_mul_of_nonneg_right hratio hnonneg
    _ = (eligible.card : ℚ) * rate := by
      dsimp [rate]
      field_simp [hpQ.ne', hqQ.ne', hkQ.ne']
    _ = ∑ _r ∈ eligible, rate := by simp
    _ ≤ ∑ r ∈ eligible,
        ((∑ t ∈ ({p, q} : Finset ℕ), targetWeight c k t (rank r) (forbidden r)) +
          2 * rankError c k (rank r) (forbidden r)) := by
      apply Finset.sum_le_sum
      intro r hr
      rw [Finset.sum_pair hpq]
      dsimp only [rate]
      linarith only [targetWeight_lower (forbidden r) hc hk0 hp (hrank r hr) hpd,
        targetWeight_lower (forbidden r) hc hk0 hq (hrank r hr) hqd]
    _ = _ := Finset.sum_add_distrib

/-- Removing the protected prime deletes at most one choice. -/
theorem card_le_erase_add_one (large : Finset ℕ) (h : ℕ) :
    large.card ≤ (large.erase h).card + 1 := by
  by_cases hm : h ∈ large
  · exact (Finset.card_erase_add_one hm).ge
  · rw [Finset.erase_eq_of_notMem hm]
    omega

/-- The sum of reciprocal full target parts is bounded by `1/((p-1)*(q-1))`.
This is the corresponding upper rate after applying the incoming rank bound. -/
def incomingRate (p q : ℕ) : ℚ :=
  1 / (63 * ((p : ℚ) - 1) * ((q : ℚ) - 1))

/-- Transfer the verified cleared-denominator comparison to the rational rates. -/
theorem rate_gap {p q : ℕ} (hp : 2 ≤ p) (hq : 3 ≤ q) :
    (10395 / 10000 : ℚ) * incomingRate p q ≤ outgoingRate p q := by
  have hp0 : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  have hq0 : (0 : ℚ) < q := by exact_mod_cast (show 0 < q by omega)
  have hp1 : (1 : ℚ) < p := by exact_mod_cast (show 1 < p by omega)
  have hq1 : (1 : ℚ) < q := by exact_mod_cast (show 1 < q by omega)
  have hcast : (10395 : ℚ) * ((p : ℚ) * q) ≤
      6237 * ((((p - 1 : ℕ) : ℚ) * ((q - 1 : ℕ) : ℚ)) * ((p : ℚ) + q)) := by
    exact_mod_cast A360519PowerScales.rankExchangeGap p q hp hq
  rw [Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_sub (show 1 ≤ q by omega),
    Nat.cast_one] at hcast
  have hleft : (10395 / 10000 : ℚ) * incomingRate p q =
      10395 / (10000 * 63 * ((p : ℚ) - 1) * ((q : ℚ) - 1)) := by
    unfold incomingRate
    field_simp [(sub_pos.mpr hp1).ne', (sub_pos.mpr hq1).ne']
  have hright : outgoingRate p q = 99 * ((p : ℚ) + q) / (10000 * ((p : ℚ) * q)) := by
    unfold outgoingRate
    field_simp [hp0.ne', hq0.ne']
    ring
  have hdenom : (0 : ℚ) < 10000 * 63 * ((p : ℚ) - 1) * ((q : ℚ) - 1) :=
    mul_pos (mul_pos (by norm_num) (sub_pos.mpr hp1)) (sub_pos.mpr hq1)
  have hdenom' : (0 : ℚ) < 10000 * ((p : ℚ) * q) :=
    mul_pos (by norm_num) (mul_pos hp0 hq0)
  rw [hleft, hright, div_le_div_iff₀ hdenom hdenom']
  calc
    _ = 10000 * ((10395 : ℚ) * ((p : ℚ) * q)) := by ring
    _ ≤ 10000 * (6237 * (((p : ℚ) - 1) * ((q : ℚ) - 1) * ((p : ℚ) + q))) :=
      mul_le_mul_of_nonneg_left hcast (by norm_num)
    _ = _ := by ring

/-- A uniform positive slack remains when the two finite errors fit inside
the margin afforded by the strict comparison of the limiting rates. -/
theorem strict_comparison {p q : ℕ} (hp : 2 ≤ p) (hq : 3 ≤ q)
    {outgoing incoming outgoingError incomingError : ℚ}
    (hout : outgoingRate p q ≤ outgoing + outgoingError)
    (hin : incoming ≤ incomingRate p q + incomingError)
    (herr : outgoingError + incomingError < (395 / 10000 : ℚ) * incomingRate p q) :
    incoming < outgoing := by
  linarith only [hout, hin, herr, rate_gap hp hq]


end A360519OutgoingWeights

/-! Each permitted rank in a concrete source row gives a distinct earlier
proper destination with the same number of large prime factors. -/

namespace A360519SourceRows

open A360519Verified A360519Verified.Registered
open A360519Verified.Exchange A360519Verified.RankEndpoints A360519ExchangeFactors
open A360519OutgoingWeights

def forbiddenRanks (D : ℕ) : Finset ℕ :=
  D.primeFactors.image Nat.primeCounting

theorem forbidden_card_le (D : ℕ) : (forbiddenRanks D).card ≤ D.primeFactors.card :=
  Finset.card_image_le

theorem avoids_of_not_forbidden {D j : ℕ} (hD : D ≠ 0) (hj : 0 < j)
    (hfresh : j ∉ forbiddenRanks D) : ¬ Nat.nth Nat.Prime (j - 1) ∣ D := by
  intro hdiv
  have hp := Nat.prime_nth_prime (j - 1)
  exact hfresh (Finset.mem_image.mpr
    ⟨_, hp.mem_primeFactors hdiv hD, inclusive_rank_nth hj⟩)

theorem multiplier_ge_two {c t : ℕ} {T : Finset ℕ}
    (hcT : c.primeFactors = T) (hcard : 2 ≤ T.card) (ht : t ∈ T) :
    2 ≤ c / t := by
  have htC := hcT.symm ▸ ht
  obtain ⟨p, q, hp, hq, hpq⟩ := Finset.one_lt_card_iff.mp hcard
  have hu : ∃ u ∈ T, u ≠ t := by
    by_cases h : t = p
    · exact ⟨q, hq, h ▸ hpq.symm⟩
    · exact ⟨p, hp, fun e => h e.symm⟩
  obtain ⟨u, hu, hut⟩ := hu
  have huC := hcT.symm ▸ hu
  have htp := Nat.prime_of_mem_primeFactors htC
  have hup := Nat.prime_of_mem_primeFactors huC
  have hdvd : t * u ∣ c := ((Nat.coprime_primes htp hup).mpr hut.symm).mul_dvd_of_dvd_of_dvd
    (Nat.dvd_of_mem_primeFactors htC) (Nat.dvd_of_mem_primeFactors huC)
  have hc0 := (Nat.mem_primeFactors.mp htC).2.2
  have htu := Nat.le_of_dvd (Nat.pos_of_ne_zero hc0) hdvd
  have hteq := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors htC)
  have : u ≤ c / t := Nat.le_of_mul_le_mul_left (hteq.symm ▸ htu) htp.pos
  exact hup.two_le.trans this

theorem allowed_rank_yields_edge
    {n Y c v r t h j : ℕ} {T : Finset ℕ}
    (hT : 2 ≤ T.card) (hf : a (n + 3) = c * v * r) (hc : c.primeFactors = T)
    (hv : Disjoint v.primeFactors T) (ht : t ∈ T)
    (hr : r.Prime) (hrY : Y < r) (hbound : ∀ u ∈ T, u ≤ Y)
    (hrv : r ∉ v.primeFactors) (hrh : r ≠ h)
    (hprotected : Protected T (a (n + 3)) (a (n + 2)) h)
    (hgrowth : 64 * (c / t) * r.primeCounting < 100 * (c / t * r).primeCounting)
    (hj : j ∈ allowedRanks c t r.primeCounting (forbiddenRanks (a (n + 1) * v))) :
    let ell := Nat.nth Nat.Prime (j - 1)
    let w := t * v * ell
    (w.primeFactors ∩ T = {t}) ∧
      (largePrimes Y (a (n + 3))).card = (largePrimes Y w).card ∧
      ell ∈ largePrimes Y w ∧
      ∃ k, 1 ≤ k ∧ k < n + 3 ∧ a k = w ∧ Proper T (a k) := by
  let ell := Nat.nth Nat.Prime (j - 1)
  let w := t * v * ell
  obtain ⟨⟨hlo, hhi⟩, hforbidden⟩ := mem_allowedRanks.mp hj
  have hjpos : 0 < j := by omega
  have hd := multiplier_ge_two hc hT ht
  have htC := hc.symm ▸ ht
  have htp := Nat.prime_of_mem_primeFactors htC
  have hc0 := (Nat.mem_primeFactors.mp htC).2.2
  have hain : ∀ k, 1 ≤ k → a k ≠ 0 := fun k hk => InC.ne_zero (greedy_range_containment hk)
  have hv0 : v ≠ 0 := fun e => hain (n + 3) (by omega) (by simp [hf, e])
  have hD0 : a (n + 1) * v ≠ 0 := mul_ne_zero (hain _ (by omega)) hv0
  have havoids := avoids_of_not_forbidden hD0 hjpos hforbidden
  have hellv : ell ∉ v.primeFactors := fun hm =>
    havoids ((Nat.dvd_of_mem_primeFactors hm).trans (dvd_mul_left _ _))
  obtain ⟨hell, hrell, _, _⟩ := prime_in_window hd hlo hhi hgrowth
  have hellY := hrY.trans hrell
  have hsmall := fun u hu => (hbound u hu).trans_lt hrY
  obtain ⟨hpath, hprevious⟩ := earlier_proper_at_rank n hT hf hc hv ht hr
    hsmall hrh hprotected hd hlo hhi hgrowth havoids
  have hcard : (largePrimes Y (a (n + 3))).card = (largePrimes Y w).card := by
    rw [hf]
    exact preserves_large_count hc0 hv0 hr htp hell
      (by simpa only [hc] using hbound) (hbound t ht) hrY hellY hrv hellv
  have hw0 := mul_ne_zero (mul_ne_zero htp.ne_zero hv0) hell.ne_zero
  have hem : ell ∈ largePrimes Y w :=
    Finset.mem_filter.mpr ⟨hell.mem_primeFactors (dvd_mul_left _ _) hw0, hellY⟩
  exact ⟨hpath, hcard, hem, hprevious⟩


end A360519SourceRows

/-! Enumerate the same exchanges by source rows and destination fibers. -/

namespace A360519ExchangeRows

open Finset A360519OutgoingWeights

/-- Source index, removed prime, target prime, inserted rank. -/
abbrev Edge := Σ _n : ℕ, Σ _r : ℕ, Σ _t : ℕ, ℕ

def edges (sources : Finset ℕ) (eligible : ℕ → Finset ℕ) (targets : Finset ℕ)
    (c rank : ℕ → ℕ) (forbidden : ℕ → ℕ → Finset ℕ) : Finset Edge :=
  sources.sigma fun n => (eligible n).sigma fun r =>
    targets.sigma fun t => allowedRanks (c n) t (rank r) (forbidden n r)

theorem mem_edges {sources targets : Finset ℕ} {eligible : ℕ → Finset ℕ}
    {c rank : ℕ → ℕ} {forbidden : ℕ → ℕ → Finset ℕ} {e : Edge} :
    e ∈ edges sources eligible targets c rank forbidden ↔
      e.1 ∈ sources ∧ e.2.1 ∈ eligible e.1 ∧ e.2.2.1 ∈ targets ∧
        e.2.2.2 ∈ allowedRanks (c e.1) e.2.2.1 (rank e.2.1) (forbidden e.1 e.2.1) := by
  simp only [edges, Finset.mem_sigma]

def weight (c k rank : ℕ → ℕ) (e : Edge) : ℚ :=
  edgeWeight (c e.1) (k e.1) (rank e.2.1)

theorem sum_edges_eq_sum_rows (sources targets : Finset ℕ) (eligible : ℕ → Finset ℕ)
    (c k rank : ℕ → ℕ) (forbidden : ℕ → ℕ → Finset ℕ) :
    (∑ e ∈ edges sources eligible targets c rank forbidden, weight c k rank e) =
      ∑ n ∈ sources, outgoingWeight (c n) (k n) (eligible n) targets rank (forbidden n) := by
  simp only [edges, Finset.sum_sigma, weight, outgoingWeight, targetWeight]

theorem compare_rows_with_destinations {sources targets P : Finset ℕ}
    {eligible : ℕ → Finset ℕ} {c k rank : ℕ → ℕ} {forbidden : ℕ → ℕ → Finset ℕ}
    {destination : Edge → ℕ} {lower upper : ℚ}
    (hmap : ∀ e ∈ edges sources eligible targets c rank forbidden, destination e ∈ P)
    (hout : ∀ n ∈ sources, lower ≤
      outgoingWeight (c n) (k n) (eligible n) targets rank (forbidden n))
    (hin : ∀ w ∈ P, (∑ e ∈ (edges sources eligible targets c rank forbidden).filter
      (fun e => destination e = w), weight c k rank e) ≤ upper) :
    (sources.card : ℚ) * lower ≤ (P.card : ℚ) * upper := by
  calc
    _ = ∑ _n ∈ sources, lower := by simp
    _ ≤ ∑ n ∈ sources, outgoingWeight (c n) (k n) (eligible n) targets rank (forbidden n) :=
      Finset.sum_le_sum hout
    _ = ∑ e ∈ edges sources eligible targets c rank forbidden, weight c k rank e :=
      (sum_edges_eq_sum_rows sources targets eligible c k rank forbidden).symm
    _ = ∑ w ∈ P, ∑ e ∈ (edges sources eligible targets c rank forbidden).filter
        (fun e => destination e = w), weight c k rank e :=
      (Finset.sum_fiberwise_of_maps_to hmap (weight c k rank)).symm
    _ ≤ ∑ _w ∈ P, upper := Finset.sum_le_sum hin
    _ = _ := by simp


end A360519ExchangeRows

/-! The finite exchange family for eligible full terms of the registered sequence. -/

namespace A360519ConcreteRows

open A360519Verified A360519Verified.Registered A360519Verified.Exchange
open A360519ExchangeFactors A360519SourceRows A360519ExchangeRows

noncomputable def source (n : ℕ) := a (n + 3)
noncomputable def part (T : Finset ℕ) (n : ℕ) := targetPart T (source n)
noncomputable def retained (T : Finset ℕ) (n r : ℕ) := outsidePart T (source n) / r
noncomputable def largeCount (Y n : ℕ) := (largePrimes Y (source n)).card
noncomputable def eligible (Y : ℕ) (protect : ℕ → ℕ) (n : ℕ) :=
  (largePrimes Y (source n)).erase (protect n)
noncomputable def forbidden (T : Finset ℕ) (n r : ℕ) :=
  forbiddenRanks (a (n + 1) * retained T n r)
noncomputable def rowEdges (S : Finset ℕ) (T : Finset ℕ) (Y p q : ℕ) (protect : ℕ → ℕ) :=
  edges S (eligible Y protect) {p, q} (part T) Nat.primeCounting (forbidden T)

noncomputable def inserted (e : Edge) := Nat.nth Nat.Prime (e.2.2.2 - 1)
noncomputable def destination (T : Finset ℕ) (e : Edge) :=
  e.2.2.1 * retained T e.1 e.2.1 * inserted e

structure Suitable (T : Finset ℕ) (Y K n : ℕ) : Prop where
  full : T ⊆ (source n).primeFactors
  part_le : part T n ≤ K
  count_ge : 100 ≤ largeCount Y n
  simple : ∀ r ∈ largePrimes Y (source n), ¬ r ^ 2 ∣ source n

theorem source_ne_zero (n : ℕ) : source n ≠ 0 :=
  InC.ne_zero (greedy_range_containment (show 1 ≤ n + 3 by omega))

theorem part_support {T : Finset ℕ} {Y K n : ℕ} (h : Suitable T Y K n) :
    (part T n).primeFactors = T := by
  rw [part, targetPart_support, Finset.inter_eq_right.mpr h.full]

theorem canonical_row {T : Finset ℕ} {Y K n r : ℕ} (h : Suitable T Y K n)
    (hY : ∀ t ∈ T, t ≤ Y) (hr : r ∈ largePrimes Y (source n)) :
    source n = part T n * retained T n r * r ∧
      Disjoint (retained T n r).primeFactors T ∧
      r ∉ (retained T n r).primeFactors := by
  obtain ⟨hrf, hry⟩ := Finset.mem_filter.mp hr
  have hrT : r ∉ T := fun ht => (not_lt_of_ge (hY r ht)) hry
  obtain ⟨v, hfv, _, hv, hrv⟩ :=
    remove_simple_outside_prime (source_ne_zero n) h.full hrf hrT (h.simple r hr)
  have hsplit := split_parts (T := T) (source_ne_zero n)
  change part T n * outsidePart T (source n) = source n at hsplit
  have hc : 0 < part T n := by
    by_contra! hz
    have hzero : part T n = 0 := by omega
    exact source_ne_zero n (by rw [← hsplit, hzero, zero_mul])
  have hdiv : outsidePart T (source n) = v * r := by
    apply Nat.eq_of_mul_eq_mul_left hc
    rw [hsplit, hfv, Nat.mul_assoc]
    rfl
  have hret : retained T n r = v := by
    rw [retained, hdiv, Nat.mul_div_cancel _ (Nat.prime_of_mem_primeFactors hrf).pos]
  simpa only [hret] using (show
    source n = part T n * v * r ∧ Disjoint v.primeFactors T ∧ r ∉ v.primeFactors
    from ⟨hfv, hv, hrv⟩)

theorem valid_destination {S T : Finset ℕ} {Y K p q : ℕ} {protect : ℕ → ℕ}
    (hT : 2 ≤ T.card) (hp : p ∈ T) (hq : q ∈ T) (hY : ∀ t ∈ T, t ≤ Y)
    (hs : ∀ n ∈ S, Suitable T Y K n)
    (hprotect : ∀ n ∈ S, Protected T (source n) (a (n + 2)) (protect n))
    (hgrowth : ∀ r d : ℕ, Y < r → 2 ≤ d → d ≤ K →
      64 * d * r.primeCounting < 100 * (d * r).primeCounting)
    {e : Edge} (he : e ∈ rowEdges S T Y p q protect) :
    (destination T e).primeFactors ∩ T = {e.2.2.1} ∧
      largeCount Y e.1 = (largePrimes Y (destination T e)).card ∧
      inserted e ∈ largePrimes Y (destination T e) ∧
      ∃ k, 1 ≤ k ∧ k < e.1 + 3 ∧ a k = destination T e ∧ Proper T (a k) := by
  obtain ⟨hn, hel, ht, hj⟩ := mem_edges.mp he
  have hsource := hs e.1 hn
  have hr := (Finset.mem_erase.mp hel).2
  have hrp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1
  have hlarge := (Finset.mem_filter.mp hr).2
  have htT : e.2.2.1 ∈ T := by
    rcases Finset.mem_insert.mp ht with ht | ht
    · exact ht.symm ▸ hp
    · exact (Finset.mem_singleton.mp ht).symm ▸ hq
  have hc := part_support hsource
  have hd : 2 ≤ part T e.1 / e.2.2.1 := multiplier_ge_two hc hT htT
  obtain ⟨hf, hv, hrv⟩ := canonical_row hsource hY hr
  exact allowed_rank_yields_edge hT hf hc hv htT hrp hlarge hY hrv
    (Finset.mem_erase.mp hel).1 (hprotect e.1 hn)
    (hgrowth _ _ hlarge hd ((Nat.div_le_self _ _).trans hsource.part_le)) hj


end A360519ConcreteRows

/-! The reverse rank window and its weighted reciprocal sum. -/

namespace A360519IncomingWeights

open Finset

def incomingRanks (d j : ℕ) : Finset ℕ :=
  (Icc 1 (100 * j)).filter fun i => 63 * d * i < 100 * j ∧ 100 * j < 64 * d * i

theorem mem_incomingRanks {d j i : ℕ} (hd : 0 < d) :
    i ∈ incomingRanks d j ↔ 63 * d * i < 100 * j ∧ 100 * j < 64 * d * i := by
  rw [incomingRanks, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · exact And.right
  · intro h
    have hi : 0 < i := by
      by_contra! hzero
      have he : i = 0 := by omega
      simp [he] at h
    have hm : 0 < 63 * d := Nat.mul_pos (by decide) hd
    exact ⟨⟨hi, (Nat.le_mul_of_pos_left _ hm).trans h.1.le⟩, h⟩

theorem sum_incoming_ranks {d j : ℕ} (hd : 0 < d) (hj : 0 < j) :
    (∑ i ∈ incomingRanks d j, (1 : ℚ) / (i : ℚ)) ≤
      1 / 63 + (64 * (d : ℚ)) / (100 * (j : ℚ)) := by
  let a : ℚ := (100 * (j : ℚ)) / (64 * (d : ℚ))
  let b : ℚ := (100 * (j : ℚ)) / (63 * (d : ℚ))
  have da : (0 : ℚ) < 64 * (d : ℚ) := by positivity
  have db : (0 : ℚ) < 63 * (d : ℚ) := by positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hwidth : b - a = a / 63 := by
    dsimp [a,b]
    field_simp [ne_of_gt da, ne_of_gt db]
    ring
  have hwin : ∀ i ∈ incomingRanks d j, a < (i : ℚ) ∧ (i : ℚ) < b := by
    intro i hi
    obtain ⟨hupper, hlower⟩ := (mem_incomingRanks hd).mp hi
    constructor
    · apply (div_lt_iff₀ da).mpr
      rw [mul_comm (i : ℚ)]
      exact_mod_cast hlower
    · apply (lt_div_iff₀ db).mpr
      rw [mul_comm (i : ℚ)]
      exact_mod_cast hupper
  have h := A360519RankWindows.incoming_reciprocal (incomingRanks d j) ha hwidth hwin
  simpa only [a, one_div, inv_div] using h

theorem weighted_ranks_le {d j c κ : ℕ} (hd : 0 < d) (hj : 0 < j)
    (herror : (64 * (d : ℚ)) / (100 * (j : ℚ)) ≤ ε) :
    (∑ i ∈ incomingRanks d j, (1 : ℚ) / ((c : ℚ) * κ * i)) ≤
      (1 / ((c : ℚ) * κ)) * (1 / 63 + ε) := by
  calc
    _ = (1 / ((c : ℚ) * κ)) * ∑ i ∈ incomingRanks d j, (1 : ℚ) / (i : ℚ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [one_div, mul_inv_rev]
      ac_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((sum_incoming_ranks hd hj).trans (add_le_add_right herror _)) (by positivity)


end A360519IncomingWeights

/-! Sum the weights of distinct incoming keys for one destination.
The preserved large-prime count cancels the number of possible inserted primes. -/

namespace A360519IncomingAggregate

open Finset A360519IncomingWeights

theorem incoming_weight_le {E : Type*} [DecidableEq E] (edges : Finset E)
    (L C : Finset ℕ) (d j : ℕ → ℕ) (ell c i : E → ℕ)
    {κ : ℕ} {ε : ℚ} (hκ : 0 < κ) (hL : L.card ≤ κ) (hε : 0 ≤ ε)
    (hd : ∀ v ∈ C, 0 < d v) (hj : ∀ v ∈ L, 0 < j v)
    (herror : ∀ e ∈ L, ∀ v ∈ C, 64 * (d v : ℚ) / (100 * (j e : ℚ)) ≤ ε)
    (hkeys : ∀ e ∈ edges, ell e ∈ L ∧ c e ∈ C ∧ i e ∈ incomingRanks (d (c e)) (j (ell e)))
    (hinj : Set.InjOn (fun e => (ell e, c e, i e)) (↑edges : Set E)) :
    (∑ e ∈ edges, (1 : ℚ) / ((c e : ℚ) * κ * i e)) ≤
      (∑ v ∈ C, (1 : ℚ) / (v : ℚ)) * (1 / 63 + ε) := by
  let Key := Sigma fun _ : ℕ => Sigma fun _ : ℕ => ℕ
  let key (e : E) : Key := ⟨ell e, ⟨c e, i e⟩⟩
  let value (k : Key) : ℚ := (1 : ℚ) / ((k.2.1 : ℚ) * κ * k.2.2)
  let allKeys := L.sigma fun e => C.sigma fun v => incomingRanks (d v) (j e)
  have hkeyInj : Set.InjOn key (↑edges : Set E) := by
    intro e he f hf h
    apply hinj he hf
    exact congrArg (fun u : Key => (u.1, u.2.1, u.2.2)) h
  have hsubset : edges.image key ⊆ allKeys := by
    intro k hk
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hel, hc, hi⟩ := hkeys e he
    exact Finset.mem_sigma.mpr ⟨hel, Finset.mem_sigma.mpr ⟨hc, hi⟩⟩
  have hκQ : (0 : ℚ) < κ := by exact_mod_cast hκ
  let total := (∑ v ∈ C, (1 : ℚ) / (v : ℚ)) * (1 / 63 + ε)
  have hnonneg : 0 ≤ total := by
    dsimp [total]
    exact mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
  have hfactor :
      (∑ v ∈ C, (1 / ((v : ℚ) * κ)) * (1 / 63 + ε)) = total / κ := by
    dsimp [total]
    simp only [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v _
    rw [mul_inv]
    ring
  calc
    _ = ∑ k ∈ edges.image key, value k := (Finset.sum_image hkeyInj).symm
    _ ≤ ∑ k ∈ allKeys, value k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun k _ _ => by dsimp [value]; positivity)
    _ = ∑ e ∈ L, ∑ v ∈ C, ∑ n ∈ incomingRanks (d v) (j e), (1 : ℚ) / ((v : ℚ) * κ * n) := by
      simp only [allKeys, Finset.sum_sigma, value]
    _ ≤ ∑ _e ∈ L, ∑ v ∈ C, (1 / ((v : ℚ) * κ)) * (1 / 63 + ε) := by
      refine Finset.sum_le_sum fun e he => Finset.sum_le_sum fun v hv => ?_
      exact weighted_ranks_le (c := v) (κ := κ) (hd v hv) (hj e he) (herror e he v hv)
    _ = (L.card : ℚ) * (total / κ) := by
      rw [hfactor]
      simp
    _ ≤ (κ : ℚ) * (total / κ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hL) (div_nonneg hnonneg hκQ.le)
    _ = total := by field_simp


end A360519IncomingAggregate

/-! The incoming weight of the actual rank exchanges at a fixed destination. -/

namespace A360519ConcreteIncoming

open Finset
open A360519Verified.Registered A360519Verified.Exchange A360519Verified.RankEndpoints
open A360519ConcreteRows A360519ExchangeRows A360519ExchangeFactors A360519SourceRows
open A360519OutgoingWeights A360519IncomingWeights A360519IncomingAggregate

/-- The bounded full target parts over which the reciprocal weights are summed. -/
def boundedParts (T : Finset ℕ) (K : ℕ) : Finset ℕ :=
  (Icc 1 K).filter fun c => c.primeFactors = T

theorem mem_boundedParts {T : Finset ℕ} {K c : ℕ} :
    c ∈ boundedParts T K ↔ 1 ≤ c ∧ c ≤ K ∧ c.primeFactors = T := by
  simp only [boundedParts, Finset.mem_filter, Finset.mem_Icc, and_assoc]

theorem part_mem_boundedParts {T : Finset ℕ} {Y K n : ℕ}
    (hT : 2 ≤ T.card) (hs : Suitable T Y K n) : part T n ∈ boundedParts T K := by
  have hc := part_support hs
  have hc0 : part T n ≠ 0 := by
    intro he
    have hEmpty : T = ∅ := by simpa [he] using hc.symm
    rw [hEmpty, Finset.card_empty] at hT
    omega
  exact mem_boundedParts.mpr ⟨Nat.pos_of_ne_zero hc0, hs.part_le, hc⟩

/-- The inserted prime, full part and removed rank inject the destination
fiber into the finite reverse-window sums. The common large-prime count is
the large-prime count of the destination itself. -/
theorem incoming_fiber_le {S T C : Finset ℕ} {Y K p q w : ℕ}
    {protect : ℕ → ℕ} {ε : ℚ}
    (hT : 2 ≤ T.card) (hp : p ∈ T) (hq : q ∈ T) (hY : ∀ t ∈ T, t ≤ Y)
    (hs : ∀ n ∈ S, Suitable T Y K n)
    (hprotect : ∀ n ∈ S, Protected T (source n) (a (n + 2)) (protect n))
    (hgrowth : ∀ r d : ℕ, Y < r → 2 ≤ d → d ≤ K →
      64 * d * r.primeCounting < 100 * (d * r).primeCounting)
    (hpart : ∀ n ∈ S, part T n ∈ C)
    (hsupport : ∀ c ∈ C, c.primeFactors = T)
    (hε : 0 ≤ ε)
    (herror : ∀ ell ∈ largePrimes Y w, ∀ c ∈ C,
      64 * (c : ℚ) / (100 * (ell.primeCounting : ℚ)) ≤ ε) :
    (∑ e ∈ (rowEdges S T Y p q protect).filter (fun e => destination T e = w),
        weight (part T) (largeCount Y) Nat.primeCounting e) ≤
      (∑ c ∈ C, (1 : ℚ) / (c : ℚ)) * (1 / 63 + ε) := by
  let E := (rowEdges S T Y p q protect).filter (fun e => destination T e = w)
  let L := largePrimes Y w
  change (∑ e ∈ E, weight (part T) (largeCount Y) Nat.primeCounting e) ≤ _
  by_cases hE : E.Nonempty
  · obtain ⟨e₀, he₀⟩ := hE
    let t := e₀.2.2.1
    have edge_mem (e : Edge) (he : e ∈ E) : e ∈ rowEdges S T Y p q protect :=
      (Finset.mem_filter.mp he).1
    have edge_value (e : Edge) (he : e ∈ E) : destination T e = w :=
      (Finset.mem_filter.mp he).2
    have valid (e : Edge) (he : e ∈ E) :
        w.primeFactors ∩ T = {e.2.2.1} ∧ largeCount Y e.1 = L.card ∧ inserted e ∈ L := by
      have hv := valid_destination hT hp hq hY hs hprotect hgrowth (edge_mem e he)
      rw [edge_value e he] at hv
      exact ⟨hv.1, hv.2.1, hv.2.2.1⟩
    have htarget (e : Edge) (he : e ∈ E) : e.2.2.1 = t := by
      have heq : ({e.2.2.1} : Finset ℕ) = {t} := (valid e he).1.symm.trans (valid e₀ he₀).1
      exact Finset.mem_singleton.mp (heq ▸ Finset.mem_singleton_self _)
    have htT : t ∈ T := by
      change e₀.2.2.1 ∈ T
      have ht := (mem_edges.mp (edge_mem e₀ he₀)).2.2.1
      rcases Finset.mem_insert.mp ht with he | he
      · exact he.symm ▸ hp
      · exact (Finset.mem_singleton.mp he).symm ▸ hq
    have hlarge (e : Edge) (he : e ∈ E) : e.2.1 ∈ largePrimes Y (source e.1) :=
      (Finset.mem_erase.mp (mem_edges.mp (edge_mem e he)).2.1).2
    have hwindow (e : Edge) (he : e ∈ E) :
        63 * (part T e.1 / e.2.2.1) * e.2.1.primeCounting < 100 * e.2.2.2 ∧
          100 * e.2.2.2 < 64 * (part T e.1 / e.2.2.1) * e.2.1.primeCounting :=
      (mem_allowedRanks.mp (mem_edges.mp (edge_mem e he)).2.2.2).1
    have hinsert (e : Edge) (he : e ∈ E) : (inserted e).primeCounting = e.2.2.2 :=
      inclusive_rank_nth (by have hlo := (hwindow e he).1; omega)
    have hκ : 0 < L.card := Finset.card_pos.mpr ⟨inserted e₀, (valid e₀ he₀).2.2⟩
    have hdp : ∀ c ∈ C, 0 < c / t := by
      intro c hc
      have hm := multiplier_ge_two (hsupport c hc) hT htT
      omega
    have hjp : ∀ ell ∈ L, 0 < ell.primeCounting := by
      intro ell hell
      have hprime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hell).1
      exact Nat.pos_of_ne_zero fun h0 =>
        (not_le_of_gt hprime.one_lt) (Nat.primeCounting_eq_zero_iff.mp h0)
    have hkeys : ∀ e ∈ E, inserted e ∈ L ∧ part T e.1 ∈ C ∧
        e.2.1.primeCounting ∈ incomingRanks (part T e.1 / t) (inserted e).primeCounting := by
      intro e he
      have hc := hpart e.1 (mem_edges.mp (edge_mem e he)).1
      refine ⟨(valid e he).2.2, hc, (mem_incomingRanks (hdp _ hc)).mpr ?_⟩
      rw [hinsert e he, ← htarget e he]
      exact hwindow e he
    have hinj : Set.InjOn
        (fun e : Edge => (inserted e, part T e.1, e.2.1.primeCounting)) (↑E : Set Edge) := by
      intro e he f hf hkey
      have he' : e ∈ E := he
      have hf' : f ∈ E := hf
      have hell := congrArg (fun u : ℕ × ℕ × ℕ => u.1) hkey
      have hc := congrArg (fun u : ℕ × ℕ × ℕ => u.2.1) hkey
      have hi := congrArg (fun u : ℕ × ℕ × ℕ => u.2.2) hkey
      have hs₁ := hs e.1 (mem_edges.mp (edge_mem e he')).1
      have hs₂ := hs f.1 (mem_edges.mp (edge_mem f hf')).1
      have hr₁ := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hlarge e he')).1
      have hr₂ := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hlarge f hf')).1
      have ht : e.2.2.1.Prime := by
        rw [htarget e he']
        apply Nat.prime_of_mem_primeFactors (n := part T e.1)
        rw [part_support hs₁]
        exact htT
      have hℓ : (inserted e).Prime :=
        Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (valid e he').2.2).1
      have hpath₁ : (destination T e).primeFactors ∩ T = {e.2.2.1} := by
        rw [edge_value e he']
        exact (valid e he').1
      have hpath₂ : (destination T f).primeFactors ∩ T = {f.2.2.1} := by
        rw [edge_value f hf']
        exact (valid f hf').1
      obtain ⟨hn, ht', hr, _⟩ := A360519ExchangeInjectivity.incoming_reconstruct
        (canonical_row hs₁ hY (hlarge e he')).1 (canonical_row hs₂ hY (hlarge f hf')).1
        hr₁ hr₂ ht hℓ hpath₁ hpath₂ ((edge_value e he').trans (edge_value f hf').symm)
        hell hc hi
      have hj := (hinsert e he').symm.trans
        ((congrArg Nat.primeCounting hell).trans (hinsert f hf'))
      rcases e with ⟨n, r, t₁, j⟩
      rcases f with ⟨m, s, t₂, k⟩
      change n = m at hn
      change r = s at hr
      change t₁ = t₂ at ht'
      change j = k at hj
      subst m
      subst s
      subst t₂
      subst k
      rfl
    have herror' : ∀ ell ∈ L, ∀ c ∈ C,
        64 * ((c / t : ℕ) : ℚ) / (100 * (ell.primeCounting : ℚ)) ≤ ε := by
      intro ell hell c hc
      have hcast : ((c / t : ℕ) : ℚ) ≤ c := by exact_mod_cast Nat.div_le_self c t
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcast (by norm_num))
        (by positivity)).trans (herror ell hell c hc)
    calc
      _ = ∑ e ∈ E, (1 : ℚ) / ((part T e.1 : ℚ) * L.card * e.2.1.primeCounting) := by
        apply Finset.sum_congr rfl
        intro e he
        unfold weight edgeWeight
        rw [(valid e he).2.1]
      _ ≤ _ := incoming_weight_le E L C (fun c => c / t) Nat.primeCounting inserted
        (fun e => part T e.1) (fun e => e.2.1.primeCounting) hκ le_rfl hε
        hdp hjp herror' hkeys hinj
  · rw [Finset.not_nonempty_iff_eq_empty.mp hE, Finset.sum_empty]
    exact mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)


end A360519ConcreteIncoming

/-! Uniform finite error bound for the outgoing rank exchanges. -/

namespace A360519ExchangeError

open Finset A360519OutgoingWeights

/-- A lower bound on the removed prime ranks and an upper bound on the
number of forbidden ranks control the total error from both target primes. -/
theorem twoTargetError_le {c κ B I : ℕ} {eligible : Finset ℕ}
    {rank : ℕ → ℕ} {forbidden : ℕ → Finset ℕ}
    (hc : 1 ≤ c) (hκ : 0 < κ) (hI : 0 < I) (hcard : eligible.card ≤ κ)
    (hbound : ∀ r ∈ eligible, (forbidden r).card ≤ B)
    (hfloor : ∀ r ∈ eligible, I ≤ rank r) :
    twoTargetError c κ eligible rank forbidden ≤ 2 * ((B : ℚ) + 1) / I := by
  have hcQ : (1 : ℚ) ≤ c := by exact_mod_cast hc
  have hκQ : (0 : ℚ) < κ := by exact_mod_cast hκ
  have hIQ : (0 : ℚ) < I := by exact_mod_cast hI
  have hcardQ : (eligible.card : ℚ) ≤ κ := by exact_mod_cast hcard
  have hbase : (κ : ℚ) ≤ (c : ℚ) * κ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hcQ hκQ.le
  have hnum : (0 : ℚ) ≤ 2 * ((B : ℚ) + 1) :=
    mul_nonneg (by norm_num) (add_nonneg (Nat.cast_nonneg B) zero_le_one)
  have hden := mul_pos hκQ hIQ
  calc
    twoTargetError c κ eligible rank forbidden ≤
        ∑ _r ∈ eligible, 2 * ((B : ℚ) + 1) / ((κ : ℚ) * I) := by
      unfold twoTargetError
      apply Finset.sum_le_sum
      intro r hr
      have hrQ : (I : ℚ) ≤ rank r := by exact_mod_cast hfloor r hr
      have hbQ : ((forbidden r).card : ℚ) ≤ B := by exact_mod_cast hbound r hr
      have hprod : (κ : ℚ) * I ≤ (c : ℚ) * κ * rank r :=
        (mul_le_mul_of_nonneg_left hrQ hκQ.le).trans
          (mul_le_mul_of_nonneg_right hbase (hIQ.le.trans hrQ))
      calc
        2 * rankError c κ (rank r) (forbidden r) =
            2 * (((forbidden r).card : ℚ) + 1) / ((c : ℚ) * κ * rank r) := by
          rw [rankError, ← mul_div_assoc]
        _ ≤ 2 * ((B : ℚ) + 1) / ((c : ℚ) * κ * rank r) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (add_le_add_left hbQ 1) (by norm_num))
            (hden.le.trans hprod)
        _ ≤ 2 * ((B : ℚ) + 1) / ((κ : ℚ) * I) :=
          div_le_div_of_nonneg_left hnum hden hprod
    _ = (eligible.card : ℚ) * (2 * ((B : ℚ) + 1) / ((κ : ℚ) * I)) := by simp
    _ ≤ (κ : ℚ) * (2 * ((B : ℚ) + 1) / ((κ : ℚ) * I)) :=
      mul_le_mul_of_nonneg_right hcardQ (div_nonneg hnum hden.le)
    _ = 2 * ((B : ℚ) + 1) / I := by
      rw [← mul_div_assoc, mul_div_mul_left _ _ hκQ.ne']


end A360519ExchangeError

/-! Translate the uniform rank and exclusion bounds to the outgoing weight
on each concrete suitable source. -/

namespace A360519ConcreteOutgoing

open A360519ConcreteRows A360519OutgoingWeights A360519ExchangeError

theorem actual_row_lower {T : Finset ℕ} {Y K n p q I B : ℕ} {protect : ℕ → ℕ}
    (hs : Suitable T Y K n) (hp : p ∈ T) (hq : q ∈ T) (hpq : p ≠ q)
    (hI : 0 < I) (hrank : ∀ r ∈ eligible Y protect n, I ≤ r.primeCounting)
    (hforbid : ∀ r ∈ eligible Y protect n, (forbidden T n r).card ≤ B) :
    outgoingRate p q - 2 * ((B : ℚ) + 1) / I ≤ outgoingWeight (part T n)
      (largeCount Y n) (eligible Y protect n) {p, q} Nat.primeCounting (forbidden T n) := by
  have hsupport := part_support hs
  have hpC : p ∈ (part T n).primeFactors := hsupport.symm ▸ hp
  have hqC : q ∈ (part T n).primeFactors := hsupport.symm ▸ hq
  have hc := Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hpC).2.2
  have hκ : 0 < largeCount Y n := lt_of_lt_of_le (by decide : 0 < 100) hs.count_ge
  have hk := card_le_erase_add_one (A360519ExchangeFactors.largePrimes Y (source n)) (protect n)
  have hk' : (eligible Y protect n).card ≤ largeCount Y n := Finset.card_erase_le
  have hout := outgoingWeight_lower (eligible Y protect n) Nat.primeCounting (forbidden T n)
    hc hs.count_ge hk (Nat.prime_of_mem_primeFactors hpC).pos
    (Nat.prime_of_mem_primeFactors hqC).pos hpq (Nat.dvd_of_mem_primeFactors hpC)
    (Nat.dvd_of_mem_primeFactors hqC) (fun r hr => hI.trans_le (hrank r hr))
  have herr := twoTargetError_le hc hκ hI hk' hforbid hrank
  linarith only [hout, herr]


end A360519ConcreteOutgoing

/-! The discrete cutoff and episode arguments in the A360519 proof.
The support predicate is indexed by sequence position. The formalization
separates the local greedy rule from the quantitative prime estimates. -/

namespace A360519Episodes

def Eventually (P : Nat → Prop) : Prop :=
  ∃ bound, ∀ n, bound ≤ n → P n

def Cofinal (P : Nat → Prop) : Prop :=
  ∀ bound, ∃ n, bound ≤ n ∧ P n

theorem eventually_no_bounded_occurrences
    (a : Nat → Nat) (unique : ∀ {i j}, a i = a j → i = j) (P : Nat → Prop)
    (height : Nat) (bounded : ∀ i, P i → a i < height) :
    Eventually fun i => ¬ P i := by
  classical
  induction height generalizing P with
  | zero =>
    exact ⟨0, fun i _ hi => Nat.not_lt_zero _ (bounded i hi)⟩
  | succ height ih =>
    obtain ⟨N, hN⟩ := ih (fun i => P i ∧ a i ≠ height) (by
      intro i hi
      have hb := bounded i hi.1
      omega)
    by_cases h : ∃ i, P i ∧ a i = height
    · obtain ⟨j, _, hj⟩ := h
      refine ⟨max N (j + 1), fun i hi hPi => ?_⟩
      have hNi : N ≤ i := Nat.le_trans (Nat.le_max_left _ _) hi
      have hjlt : j < i := Nat.le_trans (Nat.le_max_right _ _) hi
      by_cases hei : a i = height
      · exact Nat.ne_of_gt hjlt (unique (hei.trans hj.symm))
      · exact hN i hNi ⟨hPi, hei⟩
    · exact ⟨N, fun i hi hPi => hN i hi ⟨hPi, fun he => h ⟨i, hPi, he⟩⟩⟩

theorem omitted_value_eventually_blocked
    (a : Nat → Nat) (unique : ∀ {i j}, a i = a j → i = j)
    (admissible : Nat → Nat → Prop) (start m : Nat)
    (least : ∀ i x, start ≤ i → admissible i x → (∀ j, j < i → a j ≠ x) →
      a i ≤ x)
    (omitted : ∀ i, a i ≠ m) :
    Eventually fun i => ¬ admissible i m := by
  obtain ⟨N, hN⟩ := eventually_no_bounded_occurrences a unique
    (fun i => start ≤ i ∧ admissible i m) m (by
      intro i hi
      exact Nat.lt_of_le_of_ne (least i m hi.1 hi.2 fun j _ => omitted j) (omitted i))
  exact ⟨max N start, fun i hi hm =>
    hN i (Nat.le_trans (Nat.le_max_left _ _) hi)
      ⟨Nat.le_trans (Nat.le_max_right _ _) hi, hm⟩⟩

section Supports

variable {Prime : Type} (target : Prime → Prop) (support : Nat → Prime → Prop)

def Covered (i : Nat) : Prop :=
  ∃ p, target p ∧ support i p

def Full (i : Nat) : Prop :=
  ∀ p, target p → support i p

def Proper (i : Nat) : Prop :=
  Covered target support i ∧ ¬ Full target support i

def AdmissibleAt (i : Nat) : Prop :=
  Covered target support (i + 1) ∧ ¬ Covered target support i ∧
    ∃ p, target p ∧ ¬ support (i + 1) p

theorem start_full {i : Nat}
    (free : ¬ Covered target support i) (covered : Covered target support (i + 1))
    (blocked : ¬ AdmissibleAt target support i) :
    Full target support (i + 1) := by
  classical
  intro p hp
  apply Classical.byContradiction
  intro h
  exact blocked ⟨covered, free, p, hp, h⟩

theorem free_two_after_full {i : Nat}
    (h : Full target support i) (lag : ∀ p, support i p → ¬ support (i + 2) p) :
    ¬ Covered target support (i + 2) := by
  rintro ⟨p, hp, hq⟩
  exact lag p (h p hp) hq

theorem full_start_short_episode {i : Nat}
    (free : ¬ Covered target support i) (covered : Covered target support (i + 1))
    (blocked : ¬ AdmissibleAt target support i)
    (lag : ∀ j p, support j p → ¬ support (j + 2) p) :
    Full target support (i + 1) ∧ ¬ Covered target support (i + 3) := by
  have h := start_full target support free covered blocked
  exact ⟨h, free_two_after_full target support h (lag (i + 1))⟩

theorem proper_after_free_has_full_predecessor {start : Nat}
    (startsFree : ¬ Covered target support start)
    (blocked : ∀ i, start ≤ i → ¬ AdmissibleAt target support i)
    (lag : ∀ j p, support j p → ¬ support (j + 2) p) :
    ∀ k, Proper target support (start + k + 1) → Full target support (start + k) := by
  classical
  intro k
  induction k with
  | zero =>
    intro hp
    exact False.elim (hp.2 (start_full target support startsFree hp.1
      (blocked start (Nat.le_refl start))))
  | succ k ih =>
    intro hp
    by_cases hcov : Covered target support (start + k + 1)
    · by_cases hfull : Full target support (start + k + 1)
      · exact hfull
      · have h := ih ⟨hcov, hfull⟩
        exact False.elim (free_two_after_full target support h (lag (start + k)) hp.1)
    · exact False.elim (hp.2 (start_full target support hcov hp.1
        (blocked (start + k + 1) (by omega))))

noncomputable def countOn (P : Nat → Prop) (start : Nat) : Nat → Nat
  | 0 => 0
  | len + 1 =>
    haveI := Classical.propDecidable (P (start + len))
    countOn P start len + if P (start + len) then 1 else 0

theorem count_next_le_count_previous
    (P F : Nat → Prop) (start : Nat) (base : ¬ P start)
    (predecessor : ∀ k, P (start + k + 1) → F (start + k)) :
    ∀ k, countOn P start (k + 1) ≤ countOn F start k := by
  classical
  intro k
  induction k with
  | zero => simp [countOn, base]
  | succ k ih =>
    change countOn P start (k + 1) + (if P (start + k + 1) then 1 else 0) ≤
      countOn F start k + (if F (start + k) then 1 else 0)
    by_cases hp : P (start + k + 1)
    · simp only [if_pos hp, if_pos (predecessor k hp)]
      omega
    · simp only [if_neg hp]
      omega

theorem proper_count_le_full_count {start : Nat}
    (startsFree : ¬ Covered target support start)
    (blocked : ∀ i, start ≤ i → ¬ AdmissibleAt target support i)
    (lag : ∀ j p, support j p → ¬ support (j + 2) p) :
    ∀ k, countOn (Proper target support) start (k + 1) ≤
      countOn (Full target support) start k :=
  count_next_le_count_previous _ _ start (fun h => startsFree h.1)
    (proper_after_free_has_full_predecessor target support startsFree blocked lag)

theorem eventual_cover_of_finite_starts
    (recurs : Cofinal (Covered target support))
    (finiteStarts : Eventually fun i =>
      ¬ (¬ Covered target support i ∧ Covered target support (i + 1))) :
    Eventually (Covered target support) := by
  classical
  obtain ⟨N, hN⟩ := finiteStarts
  refine ⟨N, fun i hi => ?_⟩
  apply Classical.byContradiction
  intro h
  have hf (j : Nat) : ¬ Covered target support (i + j) := by
    induction j with
    | zero => simpa using h
    | succ j ih =>
      exact fun hj => hN (i + j) (by omega) ⟨ih, hj⟩
  obtain ⟨k, hk, kc⟩ := recurs i
  have hk' : i + (k - i) = k := by omega
  apply hf (k - i)
  rwa [hk']

/-! At a large prime debut, the new prime is outside both putative covers.
The other prime cannot lie in their intersection. -/
theorem no_disjoint_eventual_covers
    (otherTarget : Prime → Prop)
    (disjoint : ∀ p, target p → ¬ otherTarget p)
    (debuts : ∀ bound, ∃ n, bound ≤ n ∧ ∃ old fresh : Prime,
      ¬ target fresh ∧ ¬ otherTarget fresh ∧ ∀ p, support n p → p = old ∨ p = fresh)
    (left : Eventually (Covered target support))
    (right : Eventually (Covered otherTarget support)) : False := by
  obtain ⟨L, hL⟩ := left
  obtain ⟨R, hR⟩ := right
  obtain ⟨n, hn, old, fresh, hft, hfu, hparts⟩ := debuts (max L R)
  obtain ⟨p, hp, hpn⟩ := hL n (Nat.le_trans (Nat.le_max_left _ _) hn)
  obtain ⟨q, hq, hqn⟩ := hR n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hoT : target old := by
    rcases hparts p hpn with he | he
    · exact he ▸ hp
    · exact False.elim (hft (he ▸ hp))
  have hoU : otherTarget old := by
    rcases hparts q hqn with he | he
    · exact he ▸ hq
    · exact False.elim (hfu (he ▸ hq))
  exact disjoint old hoT hoU

end Supports

/-! The closing argument for coverage. The analytic estimate enters only
through the eventual-cover property for each omitted eligible value. -/
theorem coverage_from_omission_and_debuts {Prime : Type}
    (a : Nat → Nat) (eligible : Nat → Prop) (factors : Nat → Prime → Prop)
    (omittedCover : ∀ m, eligible m → (∀ n, a n ≠ m) →
      Eventually (Covered (factors m) (fun n => factors (a n))))
    (outsidePair : ∀ m N, ∃ q, eligible q ∧ (∀ n, n < N → a n ≠ q) ∧
      (∀ p, factors m p → ¬ factors q p))
    (debuts : ∀ m q N, ∃ n, N ≤ n ∧ ∃ old fresh : Prime,
      ¬ factors m fresh ∧ ¬ factors q fresh ∧
      ∀ p, factors (a n) p → p = old ∨ p = fresh) :
    ∀ m, eligible m → ∃ n, a n = m := by
  classical
  intro m hm
  apply Classical.byContradiction
  intro h
  have neverM : ∀ n, a n ≠ m := fun n hn => h ⟨n, hn⟩
  obtain ⟨N, hN⟩ := omittedCover m hm neverM
  obtain ⟨q, hq, early, disjoint⟩ := outsidePair m N
  have neverQ : ∀ n, a n ≠ q := by
    intro n hn
    by_cases hlt : n < N
    · exact early n hlt hn
    · obtain ⟨p, hpM, hpN⟩ := hN n (by omega)
      exact disjoint p hpM (hn ▸ hpN)
  exact no_disjoint_eventual_covers (factors m) (fun n => factors (a n))
    (factors q) disjoint (debuts m q) ⟨N, hN⟩ (omittedCover q hq neverQ)

end A360519Episodes

/-! The support and episode predicates for the exact A360519 greedy recurrence.
`term i` uses a zero-based index and equals the registered `a (i+1)`.
At step `i`, the available history ends at `term (i+1)` and the choice is
`term (i+2)`. -/

namespace A360519EpisodeAdapter

open A360519Verified A360519Verified.Registered A360519Episodes

noncomputable def term (i : ℕ) : ℕ := a (i + 1)

def primeSupport (m p : ℕ) : Prop := p ∈ m.primeFactors

noncomputable def support (i p : ℕ) : Prop := primeSupport (term i) p

abbrev Local (i m : ℕ) : Prop := AdmissibleAt (primeSupport m) support i

abbrev IsCovered (m i : ℕ) : Prop := Covered (primeSupport m) support i

abbrev IsFull (m i : ℕ) : Prop := Full (primeSupport m) support i

abbrev IsProper (m i : ℕ) : Prop := Proper (primeSupport m) support i

def Starts (m i : ℕ) : Prop := ¬ IsCovered m i ∧ IsCovered m (i + 1)

theorem term_injective {i j : ℕ} (h : term i = term j) : i = j := by
  have he : i + 1 = j + 1 := greedy_injective (by omega) (by omega) h
  omega

theorem term_inC (i : ℕ) : InC (term i) := greedy_range_containment (by omega)

theorem term_ne_zero (i : ℕ) : term i ≠ 0 := InC.ne_zero (term_inC i)

theorem term_zero : term 0 = 1 := by
  have h := @getD_eq_a 0 0 (by decide)
  change 1 = term 0 at h
  exact h.symm

theorem mem_build_iff {i m : ℕ} : m ∈ build i ↔ ∃ j, j < i + 2 ∧ term j = m := by
  constructor
  · intro hm
    rw [← List.mem_reverse] at hm
    obtain ⟨j, hlen, he⟩ := List.getElem_of_mem hm
    have hj : j < i + 2 := by simpa only [List.length_reverse, length_build] using hlen
    refine ⟨j, hj, ?_⟩
    have hget := @getD_eq_a i j hj
    rw [List.getD_eq_getElem _ _ hlen] at hget
    exact hget.symm.trans he
  · rintro ⟨j, hj, he⟩
    rw [← List.mem_reverse, List.mem_iff_getElem]
    have hlen : j < (build i).reverse.length := by simpa only [List.length_reverse, length_build] using hj
    refine ⟨j, hlen, ?_⟩
    have hget := @getD_eq_a i j hj
    rw [List.getD_eq_getElem _ _ hlen] at hget
    exact hget.trans he

theorem gcd_gt_one_iff {m x : ℕ} (hm : m ≠ 0) (hx : x ≠ 0) :
    1 < Nat.gcd m x ↔ ∃ p, primeSupport m p ∧ primeSupport x p := by
  rw [← Nat.nonempty_primeFactors, Nat.primeFactors_gcd hm hx]
  simp only [Finset.Nonempty, Finset.mem_inter, primeSupport]

theorem coprime_iff_not_covered {m : ℕ} {i : ℕ} (hm : m ≠ 0) :
    Nat.Coprime m (term i) ↔ ¬ IsCovered m i := by
  rw [← Nat.disjoint_primeFactors hm (term_ne_zero i), Finset.disjoint_left]
  exact ⟨fun h ⟨p, hp, hpi⟩ => h hp hpi, fun h p hp hpi => h ⟨p, hp, hpi⟩⟩

theorem local_inC {i m : ℕ} (h : Local i m) : InC m := by
  rcases h with ⟨⟨p, hpm, hpi⟩, _, ⟨q, hqm, hqi⟩⟩
  exact Or.inr (Finset.one_lt_card_iff.mpr ⟨p, q, hpm, hqm, fun he => hqi (he ▸ hpi)⟩)

theorem local_iff_admissible {i m : ℕ} {tail : List ℕ}
    (hm : InC m) (hun : m ∉ term (i + 1) :: term i :: tail) :
    Local i m ↔ Admissible (term (i + 1)) (term i) tail m := by
  classical
  constructor
  · rintro ⟨hshare, hfree, q, hqm, hqi⟩
    exact ⟨hm, hun, (gcd_gt_one_iff (InC.ne_zero hm) (term_ne_zero (i + 1))).mpr hshare,
      (coprime_iff_not_covered (InC.ne_zero hm)).mpr hfree, fun hsub => hqi (hsub hqm)⟩
  · intro ha
    exact ⟨(gcd_gt_one_iff (InC.ne_zero hm) (term_ne_zero (i + 1))).mp ha.2.2.1,
      (coprime_iff_not_covered (InC.ne_zero hm)).mp ha.2.2.2.1, HasNewPrime.of_admissible ha⟩

theorem selected_local (i : ℕ) : Local i (term (i + 2)) := by
  obtain ⟨tail, _, ha⟩ := greedy_admissible i
  exact (local_iff_admissible ha.1 ha.2.1).mpr ha

theorem greedy_le_of_local {i m : ℕ} (hm : Local i m)
    (hun : ∀ j, j < i + 2 → term j ≠ m) : term (i + 2) ≤ m := by
  obtain ⟨tail, he⟩ := last_two i
  have ht : build i = term (i + 1) :: term i :: tail := he
  have hmem : m ∉ term (i + 1) :: term i :: tail := by
    rw [← ht, mem_build_iff]
    rintro ⟨j, hj, h⟩
    exact hun j hj h
  have hle := next_le ((local_iff_admissible (local_inC hm) hmem).mp hm)
  change a (i + 3) ≤ m
  rw [greedy_step, ht]
  exact hle

theorem earlier_of_local_lt {i m : ℕ} (hm : Local i m) (hlt : m < term (i + 2)) :
    ∃ j, j < i + 2 ∧ term j = m := by
  classical
  by_contra h
  exact (Nat.not_le_of_gt hlt) (greedy_le_of_local hm fun j hj he => h ⟨j, hj, he⟩)

theorem lag (i p : ℕ) (h : support i p) : ¬ support (i + 2) p :=
  fun hn => (selected_local i).2.1 ⟨p, hn, h⟩

theorem omitted_eventually_blocked {m : ℕ} (hom : ∀ n, term n ≠ m) :
    Eventually fun i => ¬ Local i m := by
  obtain ⟨N, hN⟩ := omitted_value_eventually_blocked term (@term_injective)
    (fun n x => Local (n - 2) x) 2 m (by
      intro n x hn hlocal hun
      have he : n - 2 + 2 = n := by omega
      have hle := greedy_le_of_local hlocal (fun j hj => hun j (by omega))
      simpa only [he] using hle) hom
  refine ⟨N, fun i hi => ?_⟩
  simpa only [Nat.add_sub_cancel] using hN (i + 2) (by omega)

theorem omitted_ne_one {m : ℕ} (hom : ∀ n, term n ≠ m) : m ≠ 1 :=
  fun he => hom 0 (term_zero.trans he.symm)

theorem omitted_support_nonempty {m : ℕ} (hm : InC m) (hom : ∀ n, term n ≠ m) :
    ∃ p, primeSupport m p := by
  rcases hm with he | hcard
  · exact False.elim (omitted_ne_one hom he)
  · obtain ⟨p, _, hp, _, _⟩ := Finset.one_lt_card_iff.mp hcard
    exact ⟨p, hp⟩

theorem start_full_and_short {m i : ℕ} (hs : Starts m i) (hb : ¬ Local i m) :
    IsFull m (i + 1) ∧ ¬ IsCovered m (i + 3) :=
  full_start_short_episode (primeSupport m) support hs.1 hs.2 hb lag

theorem proper_predecessor {m start : ℕ} (hfree : ¬ IsCovered m start)
    (hb : ∀ i, start ≤ i → ¬ Local i m) {k : ℕ} (hproper : IsProper m (start + k + 1)) :
    IsFull m (start + k) :=
  proper_after_free_has_full_predecessor (primeSupport m) support hfree hb lag k hproper

theorem proper_count_le_full {m start : ℕ} (hfree : ¬ IsCovered m start)
    (hb : ∀ i, start ≤ i → ¬ Local i m) (k : ℕ) :
    countOn (IsProper m) start (k + 1) ≤ countOn (IsFull m) start k :=
  proper_count_le_full_count (primeSupport m) support hfree hb lag k

theorem full_predecessor_free_or_full {m start i : ℕ}
    (hfree : ¬ IsCovered m start) (hb : ∀ j, start ≤ j → ¬ Local j m)
    (hstart : start ≤ i) (hne : ∃ p, primeSupport m p) (hf : IsFull m (i + 1)) :
    ¬ IsCovered m i ∨ IsFull m i := by
  classical
  by_cases hcov : IsCovered m i
  · right
    by_contra hfull
    have hi : start < i := lt_of_le_of_ne hstart (fun h => hfree (h.symm ▸ hcov))
    let k := i - start - 1
    have he : start + k + 1 = i := by dsimp [k]; omega
    have hp : IsProper m (start + k + 1) := he.symm ▸ ⟨hcov, hfull⟩
    have hprev := proper_predecessor hfree hb hp
    obtain ⟨p, hp⟩ := hne
    have hfree' : ¬ support (start + k + 2) p := lag (start + k) p (hprev p hp)
    rw [show start + k + 2 = i + 1 by omega] at hfree'
    exact hfree' (hf p hp)
  · exact Or.inl hcov

theorem proper_predecessors {m start i : ℕ} (hfree : ¬ IsCovered m start)
    (hb : ∀ j, start ≤ j → ¬ Local j m) (hstart : start ≤ i)
    (hp : IsProper m (i + 2)) : ¬ IsCovered m i ∧ IsFull m (i + 1) := by
  let k := i + 1 - start
  have he : start + k = i + 1 := by dsimp [k]; omega
  have hproper : IsProper m (start + k + 1) := by simpa only [he] using hp
  have hf : IsFull m (i + 1) := by simpa only [he] using proper_predecessor hfree hb hproper
  obtain ⟨p, hpm, hpi⟩ := hp.1
  refine ⟨?_, hf⟩
  rcases full_predecessor_free_or_full hfree hb hstart ⟨p, hpm⟩ hf with h | h
  · exact h
  · exact False.elim (lag i p (h p hpm) hpi)

/-- The protected outside prime of a full greedy choice. If the predecessor is
    free, the prime supplies overlap. If it is full, the prime supplies novelty. -/
theorem full_protected_prime {m i : ℕ} (hfreeOrFull : ¬ IsCovered m (i + 1) ∨ IsFull m (i + 1)) :
    ∃ p, support (i + 2) p ∧ ¬ primeSupport m p ∧
      ((¬ IsCovered m (i + 1) ∧ support (i + 1) p) ∨
        (IsFull m (i + 1) ∧ ¬ support (i + 1) p)) := by
  rcases hfreeOrFull with hfree | hfull
  · obtain ⟨p, hp, hprev⟩ := (selected_local i).1
    exact ⟨p, hp, fun hpm => hfree ⟨p, hpm, hprev⟩, Or.inl ⟨hfree, hprev⟩⟩
  · obtain ⟨p, hp, hprev⟩ := (selected_local i).2.2
    exact ⟨p, hp, fun hpm => hprev (hfull p hpm), Or.inr ⟨hfull, hprev⟩⟩

theorem omitted_covered_cofinal {m : ℕ} (hm : InC m) (hom : ∀ n, term n ≠ m)
    (recurs : ∀ p, p.Prime → Cofinal fun i => support i p) : Cofinal (IsCovered m) := by
  obtain ⟨p, hp⟩ := omitted_support_nonempty hm hom
  intro N
  obtain ⟨i, hi, hpi⟩ := recurs p (Nat.prime_of_mem_primeFactors hp) N
  exact ⟨i, hi, p, hp, hpi⟩

theorem starts_cofinal_of_not_eventual_cover {m : ℕ} (hc : Cofinal (IsCovered m))
    (hnot : ¬ Eventually (IsCovered m)) : Cofinal (Starts m) := by
  classical
  intro N
  by_contra h
  apply hnot
  exact eventual_cover_of_finite_starts (primeSupport m) support hc
    ⟨N, fun i hi hs => h ⟨i, hi, hs⟩⟩

theorem full_cofinal_of_starts_cofinal {m : ℕ} (hstarts : Cofinal (Starts m))
    (hblocked : Eventually fun i => ¬ Local i m) : Cofinal (IsFull m) := by
  obtain ⟨N, hN⟩ := hblocked
  intro B
  obtain ⟨i, hi, hs⟩ := hstarts (max B N)
  exact ⟨i + 1, by omega, (start_full_and_short hs (hN i (by omega))).1⟩

theorem exists_outside_pair (m N : ℕ) :
    ∃ q, InC q ∧ (∀ n, n < N → term n ≠ q) ∧
      ∀ p, primeSupport m p → ¬ primeSupport q p := by
  let B := (build N).toFinset.sup id + m + 1
  obtain ⟨r, hr, hrp⟩ := Nat.exists_infinite_primes B
  obtain ⟨s, hs, hsp⟩ := Nat.exists_infinite_primes (r + 1)
  have hne : r ≠ s := by omega
  have hfac : (r * s).primeFactors = {r, s} := by
    rw [Nat.primeFactors_mul hrp.ne_zero hsp.ne_zero, hrp.primeFactors, hsp.primeFactors]
    ext t
    simp
  refine ⟨r * s, Or.inr (by rw [hfac]; simp [hne]), ?_, ?_⟩
  · intro n hn he
    have hterm : term n ∈ build N := mem_build_iff.mpr ⟨n, by omega, rfl⟩
    have hle : term n ≤ (build N).toFinset.sup id := Finset.le_sup (f := id) (List.mem_toFinset.mpr hterm)
    have hprod := Nat.le_mul_of_pos_right r hsp.pos
    dsimp [B] at hr
    omega
  · intro p hp hq
    have hp_le := Nat.le_of_mem_primeFactors hp
    change p ∈ (r * s).primeFactors at hq
    rw [hfac] at hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    dsimp [B] at hr
    omega

/-- The remaining episode exclusion is sufficient for the exact registered proposition.
Prime recurrence and large two-prime debuts give the two qualitative inputs. -/
theorem main_of_finite_starts
    (recurs : ∀ p, p.Prime → Cofinal fun i => support i p)
    (debuts : ∀ m q N, ∃ i, N ≤ i ∧ ∃ old fresh : ℕ,
      ¬ primeSupport m fresh ∧ ¬ primeSupport q fresh ∧
      ∀ p, support i p → p = old ∨ p = fresh)
    (finiteStarts : ∀ m, InC m → (∀ i, term i ≠ m) → Eventually fun i => ¬ Starts m i) :
    (∀ m, InC m ↔ ∃ n, 1 ≤ n ∧ a n = m) ∧
      (∀ i j, 1 ≤ i → 1 ≤ j → a i = a j → i = j) := by
  have hsur : ∀ m, InC m → ∃ i, term i = m :=
    coverage_from_omission_and_debuts term InC primeSupport (by
      intro m hm hom
      exact eventual_cover_of_finite_starts (primeSupport m) support
        (omitted_covered_cofinal hm hom recurs) (finiteStarts m hm hom)) exists_outside_pair debuts
  refine ⟨fun m => ⟨?_, ?_⟩, fun _ _ hi hj he => greedy_injective hi hj he⟩
  · intro hm
    obtain ⟨i, hi⟩ := hsur m hm
    exact ⟨i + 1, by omega, hi⟩
  · rintro ⟨i, hi, he⟩
    rw [← he]
    exact greedy_range_containment hi


end A360519EpisodeAdapter

/-! Finite coprime counting for the A360519 proper-record sieve. -/

namespace A360519CoprimeSieve

open Finset

noncomputable def sifted (s : Finset ℕ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 N).filter fun n => ∀ p ∈ s, ¬p ∣ n

def density (s : Finset ℕ) : ℚ := ∏ p ∈ s, (1 - (p : ℚ)⁻¹)

private theorem mem_sifted {s : Finset ℕ} {N n : ℕ} :
    n ∈ sifted s N ↔ 1 ≤ n ∧ n ≤ N ∧ ∀ p ∈ s, ¬p ∣ n := by
  classical
  simp [sifted, and_assoc]

private theorem sifted_insert (p : ℕ) (s : Finset ℕ) (N : ℕ) :
    sifted (insert p s) N = (sifted s N).filter (fun n => ¬ p ∣ n) := by
  ext n
  simp only [mem_sifted, mem_filter, forall_mem_insert]
  exact ⟨fun ⟨h1, hN, hp, hs⟩ => ⟨⟨h1, hN, hs⟩, hp⟩,
    fun ⟨⟨h1, hN, hs⟩, hp⟩ => ⟨h1, hN, hp, hs⟩⟩

private theorem sifted_multiples_card {s : Finset ℕ} {p : ℕ} (N : ℕ)
    (hs : ∀ q ∈ s, Nat.Prime q) (hp : Nat.Prime p) (hps : p ∉ s) :
    ((sifted s N).filter (fun n => p ∣ n)).card = (sifted s (N / p)).card := by
  have hq (q : ℕ) (hq : q ∈ s) : ¬q ∣ p := by
    intro h
    have he := (Nat.prime_dvd_prime_iff_eq (hs q hq) hp).mp h
    exact hps (he ▸ hq)
  symm
  refine Finset.card_bij (fun k _ => p * k) ?_ ?_ ?_
  · intro k hk
    obtain ⟨hk1, hkN, hks⟩ := mem_sifted.mp hk
    have hpk : p * k ≤ N := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hp.pos).mp hkN
    have hkp : 1 ≤ p * k := Nat.mul_pos hp.pos hk1
    exact mem_filter.mpr ⟨mem_sifted.mpr ⟨hkp, hpk, fun q hqs hd =>
      ((hs q hqs).dvd_mul.mp hd).elim (hq q hqs) (hks q hqs)⟩, ⟨k, rfl⟩⟩
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hp.pos hab
  · intro n hn
    obtain ⟨hn, k, rfl⟩ := mem_filter.mp hn
    obtain ⟨hn1, hnN, hns⟩ := mem_sifted.mp hn
    have hk1 : 1 ≤ k := by
      by_contra! h
      have hk0 : k = 0 := by omega
      simp [hk0] at hn1
    have hkN : k ≤ N / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [mul_comm] using hnN)
    refine ⟨k, mem_sifted.mpr ⟨hk1, hkN, fun q hqs hqk => ?_⟩, rfl⟩
    exact hns q hqs (dvd_mul_of_dvd_right hqk p)

private theorem density_bounds {s : Finset ℕ} (hs : ∀ q ∈ s, Nat.Prime q) :
    0 ≤ density s ∧ density s ≤ 1 := by
  have hfactor (q : ℕ) (hq : q ∈ s) : 0 ≤ 1 - (q : ℚ)⁻¹ ∧ 1 - (q : ℚ)⁻¹ ≤ 1 := by
    have hq1 : (1 : ℚ) ≤ q := by
      exact_mod_cast (show 1 ≤ q from (hs q hq).pos)
    have hq0 : (0 : ℚ) < q := lt_of_lt_of_le (by decide) hq1
    exact ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ hq1), sub_le_self _ (inv_nonneg.mpr hq0.le)⟩
  exact ⟨Finset.prod_nonneg (fun q hq => (hfactor q hq).1),
    Finset.prod_le_one (fun q hq => (hfactor q hq).1) (fun q hq => (hfactor q hq).2)⟩

private theorem floor_error (N : ℕ) {p : ℕ} (hp : 0 < p) :
    0 ≤ (N : ℚ) / p - ((N / p : ℕ) : ℚ) ∧
      (N : ℚ) / p - ((N / p : ℕ) : ℚ) ≤ 1 := by
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hp
  have hlo : (↑(N / p) : ℚ) ≤ (N : ℚ) / p := by
    refine (le_div_iff₀ hpQ).mpr ?_
    exact_mod_cast Nat.div_mul_le_self N p
  have hhi : (N : ℚ) / p < (↑(N / p) : ℚ) + 1 := by
    refine (div_lt_iff₀ hpQ).mpr ?_
    have hNat : N < (N / p + 1) * p := by simpa [mul_comm] using Nat.lt_mul_div_succ N hp
    exact_mod_cast hNat
  exact ⟨sub_nonneg.mpr hlo, sub_le_iff_le_add.mpr (by simpa [add_comm] using hhi.le)⟩

/-- Counting up to an integer cutoff incurs at most one floor error per nonempty subset. -/
theorem sifted_discrepancy (s : Finset ℕ) (N : ℕ) (hs : ∀ q ∈ s, Nat.Prime q) :
    |((sifted s N).card : ℚ) - (N : ℚ) * density s| ≤ 2 ^ s.card - 1 := by
  induction s using Finset.induction_on generalizing N with
  | empty => simp [sifted, density]
  | @insert p s hps ih =>
    have hp : Nat.Prime p := hs p (mem_insert_self p s)
    have hs' : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (mem_insert_of_mem hq)
    have hcard : (sifted (insert p s) N).card + (sifted s (N / p)).card = (sifted s N).card := by
      rw [sifted_insert, ← sifted_multiples_card N hs' hp hps, add_comm]
      exact Finset.card_filter_add_card_filter_not (s := sifted s N) (fun n => p ∣ n)
    have hcardQ : ((sifted (insert p s) N).card : ℚ) =
        ((sifted s N).card : ℚ) - ((sifted s (N / p)).card : ℚ) := by
      apply eq_sub_of_add_eq
      exact_mod_cast hcard
    have hr : density (insert p s) = (1 - (p : ℚ)⁻¹) * density s := by
      exact Finset.prod_insert hps
    have hErr : |((N : ℚ) / p - ((N / p : ℕ) : ℚ)) * density s| ≤ 1 := by
      obtain ⟨h0, h1⟩ := floor_error N hp.pos
      obtain ⟨hd0, hd1⟩ := density_bounds hs'
      rw [abs_of_nonneg (mul_nonneg h0 hd0)]
      simpa using (mul_le_mul h1 hd1 hd0 (show (0 : ℚ) ≤ 1 by decide))
    let a : ℚ := ((sifted s N).card : ℚ) - (N : ℚ) * density s
    let b : ℚ := ((sifted s (N / p)).card : ℚ) - ((N / p : ℕ) : ℚ) * density s
    let d : ℚ := ((N : ℚ) / p - ((N / p : ℕ) : ℚ)) * density s
    calc
      _ = |a - b + d| := by
        rw [hcardQ, hr]
        dsimp [a, b, d]
        ring_nf
      _ ≤ |a - b| + |d| := abs_add_le _ _
      _ ≤ |a| + |b| + 1 := by
        refine add_le_add ?_ hErr
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)
      _ ≤ (2 : ℚ) ^ (insert p s).card - 1 := by
        rw [Finset.card_insert_of_notMem hps, pow_succ]
        have ha : |a| ≤ (2 : ℚ) ^ s.card - 1 := ih N hs'
        have hb : |b| ≤ (2 : ℚ) ^ s.card - 1 := ih (N / p) hs'
        calc
          _ ≤ ((2 : ℚ) ^ s.card - 1) + ((2 : ℚ) ^ s.card - 1) + 1 :=
            add_le_add (add_le_add ha hb) le_rfl
          _ = _ := by ring

/-- The finite coprimality error for the proper-record modulus in A360519. -/
theorem coprime_discrepancy {D : ℕ} (hD : D ≠ 0) (N : ℕ) :
    |(((Icc 1 N).filter (fun n => Nat.Coprime D n)).card : ℚ) -
      (N : ℚ) * density D.primeFactors| ≤ 2 ^ D.primeFactors.card - 1 := by
  have hset : (Icc 1 N).filter (fun n => Nat.Coprime D n) = sifted D.primeFactors N := by
    ext n
    simp only [mem_filter, Finset.mem_Icc, mem_sifted, and_assoc]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor
    · intro hc p hp hpn
      exact (Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨p, Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp, hpn⟩) hc
    · intro hc
      by_contra hn
      obtain ⟨p, hp, hpD, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
      exact hc p (hp.mem_primeFactors hpD hD) hpn
  rw [hset]
  exact sifted_discrepancy D.primeFactors N (fun _ => Nat.prime_of_mem_primeFactors)

end A360519CoprimeSieve

namespace A360519ProperRecord

open A360519Verified A360519Verified.Registered
open Finset

def ProperFor (T : Finset ℕ) (p w : ℕ) : Prop :=
  p ∣ w ∧ ∀ q ∈ T, q ∣ w → q = p

private theorem prime_avoids {D u q : ℕ} (hcop : Nat.Coprime D u)
    (hq : q.Prime) (hqd : q ∣ D) : ¬ q ∣ u :=
  fun hqu => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q, hq, hqd, hqu⟩) hcop

theorem proper_alternative_mem {x y p u D : ℕ} {tail : List ℕ} {T : Finset ℕ}
    (hp : p.Prime) (hpT : p ∈ T) (hT : ∀ q ∈ T, q.Prime ∧ q ∣ D)
    (hx : x ∣ D) (hy : y ∣ D) (hpx : p ∣ x) (hpy : ¬ p ∣ y)
    (hu : 1 < u) (hcop : Nat.Coprime D u)
    (hsmaller : p * u < next (x :: y :: tail)) :
    p * u ∈ x :: y :: tail ∧ ProperFor T p (p * u) := by
  have hu0 : u ≠ 0 := by omega
  have hpNotU : ¬ p ∣ u := prime_avoids hcop hp (hT p hpT).2
  obtain ⟨q, hq, hqu⟩ := Nat.exists_prime_and_dvd (by omega : u ≠ 1)
  have hqp : q ≠ p := fun he => hpNotU (he ▸ hqu)
  have hqNotX : ¬ q ∣ x := fun h => prime_avoids hcop hq (h.trans hx) hqu
  have hnonzero := mul_ne_zero hp.ne_zero hu0
  have hpW : p ∣ p * u := dvd_mul_right p u
  have hqW : q ∈ (p * u).primeFactors :=
    hq.mem_primeFactors (dvd_mul_of_dvd_right hqu p) hnonzero
  have hpWmem : p ∈ (p * u).primeFactors := hp.mem_primeFactors hpW hnonzero
  have hcard : 2 ≤ (p * u).primeFactors.card := by
    have hpair : ({p, q} : Finset ℕ) ⊆ (p * u).primeFactors := by
      intro r hr
      simp only [mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact hpWmem
      · exact hqW
    have hbound := Finset.card_le_card hpair
    simpa [hqp.symm] using hbound
  have hoverlap : 1 < Nat.gcd (p * u) x :=
    hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hnonzero))
      (Nat.dvd_gcd hpW hpx))
  have hdisjoint : Nat.Coprime (p * u) y :=
    Nat.coprime_mul_iff_left.mpr ⟨hp.coprime_iff_not_dvd.mpr hpy, hcop.symm.of_dvd_right hy⟩
  have hnovel : ¬ (p * u).primeFactors ⊆ x.primeFactors :=
    fun h => hqNotX (Nat.dvd_of_mem_primeFactors (h hqW))
  refine ⟨?_, hpW, ?_⟩
  · by_contra hfresh
    have hadm : Admissible x y tail (p * u) := ⟨Or.inr hcard, hfresh, hoverlap, hdisjoint, hnovel⟩
    exact (not_le_of_gt hsmaller) (next_le hadm)
  · intro r hr hrw
    have hprime := (hT r hr).1
    rcases hprime.dvd_mul.mp hrw with hrp | hru
    · exact (Nat.prime_dvd_prime_iff_eq hprime hp).mp hrp
    · exact (prime_avoids hcop hprime (hT r hr).2 hru).elim

noncomputable def properHistory (T : Finset ℕ) (p n : ℕ) : Finset ℕ :=
  open Classical in (build n).toFinset.filter (ProperFor T p)

theorem proper_card_ge_candidates {n p D : ℕ} {T s : Finset ℕ}
    (hp : p.Prime) (hpT : p ∈ T) (hT : ∀ q ∈ T, q.Prime ∧ q ∣ D)
    (hx : a (n + 2) ∣ D) (hy : a (n + 1) ∣ D)
    (hpx : p ∣ a (n + 2)) (hpy : ¬ p ∣ a (n + 1))
    (hs : ∀ u ∈ s, 1 < u ∧ Nat.Coprime D u ∧ p * u < a (n + 3)) :
    s.card ≤ (properHistory T p n).card := by
  classical
  obtain ⟨tail, hhistory⟩ := last_two n
  have hinj : Function.Injective (fun u : ℕ => p * u) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h
  rw [← Finset.card_image_of_injective s hinj]
  apply Finset.card_le_card
  intro w hw
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨hu1, huD, hlt⟩ := hs u hu
  rw [greedy_step n, hhistory] at hlt
  obtain ⟨hmem, hproper⟩ := proper_alternative_mem hp hpT hT hx hy hpx hpy hu1 huD hlt
  refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ?_, hproper⟩
  simpa only [hhistory] using hmem

/-- The finite proper-record lower bound before estimating the density and tail error. -/
theorem proper_card_ge_density {n p D M : ℕ} {T : Finset ℕ}
    (hp : p.Prime) (hpT : p ∈ T) (hT : ∀ q ∈ T, q.Prime ∧ q ∣ D) (hD : D ≠ 0)
    (hx : a (n + 2) ∣ D) (hy : a (n + 1) ∣ D)
    (hpx : p ∣ a (n + 2)) (hpy : ¬ p ∣ a (n + 1))
    (hsmall : p * M < a (n + 3)) :
    (M : ℚ) * A360519CoprimeSieve.density D.primeFactors - 2 ^ D.primeFactors.card ≤
      ((properHistory T p n).card : ℚ) := by
  let all := (Icc 1 M).filter (fun u => Nat.Coprime D u)
  let s := all.erase 1
  have hsize : all.card ≤ s.card + 1 := by
    by_cases h : 1 ∈ all
    · exact (Finset.card_erase_add_one h).ge
    · rw [show s = all from Finset.erase_eq_of_notMem h]
      omega
  have hhistory : s.card ≤ (properHistory T p n).card := by
    apply proper_card_ge_candidates hp hpT hT hx hy hpx hpy
    intro u hu
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hu
    obtain ⟨hrange, hc⟩ := Finset.mem_filter.mp hmem
    obtain ⟨hu1, huM⟩ := Finset.mem_Icc.mp hrange
    exact ⟨by omega, hc, (Nat.mul_le_mul_left p huM).trans_lt hsmall⟩
  have herror : -((all.card : ℚ) - (M : ℚ) * A360519CoprimeSieve.density D.primeFactors) ≤
      (2 : ℚ) ^ D.primeFactors.card - 1 := by
    calc
      _ ≤ |-((all.card : ℚ) - (M : ℚ) * A360519CoprimeSieve.density D.primeFactors)| := le_abs_self _
      _ = |(all.card : ℚ) - (M : ℚ) * A360519CoprimeSieve.density D.primeFactors| := abs_neg _
      _ ≤ _ := A360519CoprimeSieve.coprime_discrepancy hD M
  have hsQ : (all.card : ℚ) ≤ (s.card : ℚ) + 1 := by exact_mod_cast hsize
  have hhQ : (s.card : ℚ) ≤ ((properHistory T p n).card : ℚ) := by exact_mod_cast hhistory
  linarith only [herror, hsQ, hhQ]


end A360519ProperRecord

/-! Apply the exact coprime count at a proper record in the real recurrence. -/

namespace A360519RecordSieve

open A360519Verified A360519Verified.Registered A360519EpisodeAdapter
open Finset

noncomputable def priorProperIndices (m k : ℕ) : Finset ℕ :=
  open Classical in (Finset.range k).filter (IsProper m)

theorem count_record_modulus {m start n p q : ℕ}
    (hfree : ¬ IsCovered m start) (hblocked : ∀ i, start ≤ i → ¬ Local i m)
    (hstart : start ≤ n) (hproper : IsProper m (n + 2))
    (hp : primeSupport m p) (hq : primeSupport m q) (hpq : p ≠ q) :
    let D := term n * term (n + 1) * m
    let M := (term (n + 2) - 1) / p
    (M : ℚ) * A360519CoprimeSieve.density D.primeFactors - 2 ^ D.primeFactors.card ≤
      ((priorProperIndices m (n + 2)).card : ℚ) := by
  classical
  let D := term n * term (n + 1) * m
  let M := (term (n + 2) - 1) / p
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hm0 := (Nat.mem_primeFactors.mp hp).2.2
  have hD0 : D ≠ 0 := mul_ne_zero (mul_ne_zero (term_ne_zero _) (term_ne_zero _)) hm0
  obtain ⟨ha, hb⟩ := proper_predecessors hfree hblocked hstart hproper
  have hT : ∀ r ∈ m.primeFactors, r.Prime ∧ r ∣ D :=
    fun r hr => ⟨Nat.prime_of_mem_primeFactors hr,
      (Nat.dvd_of_mem_primeFactors hr).trans (dvd_mul_left m (term n * term (n + 1)))⟩
  have hx : a (n + 2) ∣ D := by
    change term (n + 1) ∣ D
    exact (dvd_mul_left (term (n + 1)) (term n)).trans (dvd_mul_right _ m)
  have hy : a (n + 1) ∣ D := (dvd_mul_right (term n) (term (n + 1))).trans (dvd_mul_right _ m)
  have hpb : p ∣ a (n + 2) := Nat.dvd_of_mem_primeFactors (hb p hp)
  have hpa : ¬ p ∣ a (n + 1) := fun h =>
    ha ⟨p, hp, hp'.mem_primeFactors h (term_ne_zero n)⟩
  have hsmall : p * M < a (n + 3) := by
    have h := Nat.div_mul_le_self (term (n + 2) - 1) p
    have h0 := term_ne_zero (n + 2)
    change p * M < term (n + 2)
    rw [Nat.mul_comm]
    exact h.trans_lt (by omega)
  have hcard :
      (A360519ProperRecord.properHistory m.primeFactors p n).card ≤
        (priorProperIndices m (n + 2)).card := by
    have hsub : A360519ProperRecord.properHistory m.primeFactors p n ⊆
        (priorProperIndices m (n + 2)).image term := by
      intro w hw
      obtain ⟨hm, hprop⟩ := Finset.mem_filter.mp hw
      obtain ⟨j, hj, he⟩ := mem_build_iff.mp (List.mem_toFinset.mp hm)
      have hwp : primeSupport w p := hp'.mem_primeFactors hprop.1 (by rw [← he]; exact term_ne_zero j)
      have hpj : support j p := by simpa only [support, he] using hwp
      have hjprop : IsProper m j := by
        refine ⟨⟨p, hp, hpj⟩, fun h => hpq.symm ?_⟩
        have hqj := Nat.dvd_of_mem_primeFactors (h q hq)
        rw [he] at hqj
        exact hprop.2 q hq hqj
      refine Finset.mem_image.mpr ⟨j, ?_, he⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hjprop⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  change (M : ℚ) * _ - _ ≤ _
  exact (A360519ProperRecord.proper_card_ge_density hp' hp hT hD0 hx hy hpb hpa hsmall).trans
    (by exact_mod_cast hcard)


end A360519RecordSieve

/-! A full choice above an omission cutoff forces a historical proper value
within a fixed multiplicative factor. The replacement retains just the
protected outside prime along with a positive power of one target prime. -/

namespace A360519EpisodeHeights

open A360519Verified A360519Verified.Registered A360519Episodes A360519EpisodeAdapter

theorem historical_proper_near_full {m i p q : ℕ} (hp : primeSupport m p)
    (hq : primeSupport m q) (hpq : p ≠ q) (hf : IsFull m (i + 2))
    (hprev : ¬ IsCovered m (i + 1) ∨ IsFull m (i + 1)) :
    ∃ j, j < i + 2 ∧ IsProper m j ∧ term (i + 2) < p * term j := by
  obtain ⟨r, hrf, hrm, hrprev⟩ := full_protected_prime hprev
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hq' := Nat.prime_of_mem_primeFactors hq
  have hr' := Nat.prime_of_mem_primeFactors hrf
  have hpr : p ≠ r := fun he => hrm (he ▸ hp)
  have hqr : q ≠ r := fun he => hrm (he ▸ hq)
  have hprd : p * r ∣ term (i + 2) :=
    ((Nat.coprime_primes hp' hr').mpr hpr).mul_dvd_of_dvd_of_dvd
      (Nat.dvd_of_mem_primeFactors (hf p hp)) (Nat.dvd_of_mem_primeFactors hrf)
  have hqprd : q * (p * r) ∣ term (i + 2) :=
    (Nat.coprime_mul_iff_right.mpr ⟨(Nat.coprime_primes hq' hp').mpr hpq.symm,
      (Nat.coprime_primes hq' hr').mpr hqr⟩).mul_dvd_of_dvd_of_dvd
        (Nat.dvd_of_mem_primeFactors (hf q hq)) hprd
  have hpr_lt : p * r < term (i + 2) :=
    ((Nat.lt_mul_iff_one_lt_left (Nat.mul_pos hp'.pos hr'.pos)).mpr hq'.one_lt).trans_le
      (Nat.le_of_dvd (Nat.pos_of_ne_zero (term_ne_zero (i + 2))) hqprd)
  have hr_lt : r < term (i + 2) := (Nat.le_mul_of_pos_left _ hp'.pos).trans_lt hpr_lt
  obtain ⟨k, hkl, hku, hkpos⟩ :=
    A360519PowerScales.below r p (term (i + 2)) hr'.pos hp'.one_lt hr_lt
  let w := p ^ k * r
  have hws : ∀ s, primeSupport w s ↔ s = p ∨ s = r := by
    intro s
    simp [primeSupport, w, Nat.primeFactors_mul (pow_ne_zero _ hp'.ne_zero) hr'.ne_zero,
      Nat.primeFactors_prime_pow (Nat.ne_of_gt (hkpos hpr_lt)) hp', hr'.primeFactors]
  have hwp : primeSupport w p := (hws p).mpr (Or.inl rfl)
  have hwr : primeSupport w r := (hws r).mpr (Or.inr rfl)
  have hwq : ¬ primeSupport w q := fun hwq => ((hws q).mp hwq).elim hpq.symm hqr
  have hwfree : ¬ IsCovered w i := by
    rintro ⟨s, hsw, hsi⟩
    rcases (hws s).mp hsw with he | he
    · exact lag i p (he ▸ hsi) (hf p hp)
    · exact lag i r (he ▸ hsi) hrf
  have hwlocal : Local i w := by
    rcases hrprev with ⟨hfprev, hro⟩ | ⟨hfprev, hrn⟩
    · exact ⟨⟨r, hwr, hro⟩, hwfree, p, hwp, fun h => hfprev ⟨p, hp, h⟩⟩
    · exact ⟨⟨p, hwp, hfprev p hp⟩, hwfree, r, hwr, hrn⟩
  have hnear : term (i + 2) < p * w := by
    apply Nat.lt_of_le_of_ne hku
    intro he
    have hq_dvd := Nat.dvd_of_mem_primeFactors (hf q hq)
    rw [he] at hq_dvd
    rcases hq'.dvd_mul.mp hq_dvd with h | h
    · exact hpq.symm ((Nat.prime_dvd_prime_iff_eq hq' hp').mp h)
    · exact hwq (hq'.mem_primeFactors h (mul_ne_zero (pow_ne_zero _ hp'.ne_zero) hr'.ne_zero))
  obtain ⟨j, hj, hw⟩ := earlier_of_local_lt hwlocal hkl
  refine ⟨j, hj, ⟨⟨p, hp, ?_⟩, ?_⟩, ?_⟩
  · simpa only [support, hw] using hwp
  · intro h
    apply hwq
    simpa only [support, hw] using h q hq
  · rwa [hw]

theorem historical_proper_near_full_after_free {m start i p q : ℕ}
    (hfree : ¬ IsCovered m start) (hb : ∀ j, start ≤ j → ¬ Local j m)
    (hstart : start ≤ i + 1) (hp : primeSupport m p) (hq : primeSupport m q)
    (hpq : p ≠ q) (hf : IsFull m (i + 2)) :
    ∃ j, j < i + 2 ∧ IsProper m j ∧ term (i + 2) < p * term j :=
  historical_proper_near_full hp hq hpq hf
    (full_predecessor_free_or_full hfree hb hstart ⟨p, hp⟩ hf)

theorem unbounded_proper_of_omission_and_cofinal_starts {m : ℕ}
    (hm : InC m) (hom : ∀ n, term n ≠ m) (hstarts : Cofinal (Starts m)) :
    ∀ X, ∃ j, IsProper m j ∧ X < term j := by
  have hcard : 2 ≤ m.primeFactors.card := hm.resolve_left (omitted_ne_one hom)
  obtain ⟨p, q, hp, hq, hpq⟩ := Finset.one_lt_card_iff.mp hcard
  obtain ⟨cutoff, hcutoff⟩ := omitted_eventually_blocked hom
  obtain ⟨start, hs, hstart⟩ := hstarts cutoff
  have hfull := full_cofinal_of_starts_cofinal hstarts ⟨cutoff, hcutoff⟩
  intro X
  obtain ⟨B, hB⟩ := eventually_no_bounded_occurrences term (@term_injective)
    (fun j => term j < p * X) (p * X) (fun _ h => h)
  obtain ⟨n, hn, hnf⟩ := hfull (max B (start + 2))
  let i := n - 2
  have he : i + 2 = n := by dsimp [i]; omega
  have hnf' : IsFull m (i + 2) := he.symm ▸ hnf
  obtain ⟨j, _, hj, hnear⟩ := historical_proper_near_full_after_free hstart.1
    (fun j hj => hcutoff j (hs.trans hj)) (by omega) hp hq hpq hnf'
  refine ⟨j, hj, ?_⟩
  rw [he] at hnear
  have hbound : p * X ≤ term n := Nat.le_of_not_gt (hB n (by omega))
  exact Nat.lt_of_not_ge (fun h => (not_lt_of_ge ((Nat.mul_le_mul_left p h).trans hbound)) hnear)

def ProperRecord (m i : ℕ) : Prop :=
  IsProper m i ∧ ∀ j, j < i → IsProper m j → term j < term i

theorem proper_records_cofinal {m : ℕ} (hu : ∀ X, ∃ j, IsProper m j ∧ X < term j) :
    Cofinal (ProperRecord m) := by
  classical
  intro N
  let B := (build N).toFinset.sup id
  let j := Nat.find (hu B)
  have hspec : IsProper m j ∧ B < term j := Nat.find_spec (hu B)
  refine ⟨j, ?_, hspec.1, ?_⟩
  · by_contra h
    have hin : term j ∈ build N := mem_build_iff.mpr ⟨j, by omega, rfl⟩
    have hle : term j ≤ B := Finset.le_sup (f := id) (List.mem_toFinset.mpr hin)
    exact (not_lt_of_ge hle) hspec.2
  · intro i hi hip
    have hle : term i ≤ B := Nat.le_of_not_gt (fun h => Nat.find_min (hu B) hi ⟨hip, h⟩)
    exact hle.trans_lt hspec.2

theorem proper_records_cofinal_of_omission_and_cofinal_starts {m : ℕ}
    (hm : InC m) (hom : ∀ n, term n ≠ m) (hstarts : Cofinal (Starts m)) :
    Cofinal (ProperRecord m) :=
  proper_records_cofinal (unbounded_proper_of_omission_and_cofinal_starts hm hom hstarts)


end A360519EpisodeHeights

/-! Count actual proper values and the rows for sufficiently late full terms. -/

namespace A360519EpisodeBalance

open Finset
open A360519Verified A360519Verified.Registered
open A360519EpisodeAdapter A360519EpisodeHeights A360519RecordSieve

noncomputable def priorProperValues (m k : ℕ) : Finset ℕ :=
  (priorProperIndices m k).image term

/-- A row index is the lag-two index of the corresponding full term. -/
noncomputable def priorFullRows (m start k : ℕ) : Finset ℕ :=
  open Classical in (Ico start (k - 2)).filter fun n => IsFull m (n + 2)

theorem priorProperValues_card (m k : ℕ) :
    (priorProperValues m k).card = (priorProperIndices m k).card :=
  Finset.card_image_of_injective _ (fun _ _ h => term_injective h)

theorem mem_priorProperValues {m k j : ℕ} (hj : 1 ≤ j) (hjK : j < k + 1)
    (hp : IsProper m (j - 1)) : a j ∈ priorProperValues m k := by
  classical
  refine Finset.mem_image.mpr ⟨j - 1, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), hp⟩, ?_⟩
  change a (j - 1 + 1) = a j
  congr 1
  omega

theorem proper_le_full_add_cutoff {m start k : ℕ}
    (hfree : ¬ IsCovered m start) (hb : ∀ i, start ≤ i → ¬ Local i m) :
    (priorProperValues m k).card ≤ (priorFullRows m start k).card + (start + 3) := by
  classical
  rw [priorProperValues_card]
  let s := priorProperIndices m k
  let early := s.filter (· < start + 3)
  let late := s.filter (¬ · < start + 3)
  have hsplit : early.card + late.card = s.card :=
    Finset.card_filter_add_card_filter_not _ (s := s)
  have hEarly : early.card ≤ start + 3 := by
    have hsub : early ⊆ Finset.range (start + 3) := fun j hj =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    simpa only [Finset.card_range] using Finset.card_le_card hsub
  have hLate : late.card ≤ (priorFullRows m start k).card := by
    let f (j : ℕ) := j - 3
    have hmap : Set.MapsTo f (↑late : Set ℕ) (↑(priorFullRows m start k) : Set ℕ) := by
      intro j hj
      obtain ⟨hjProper, hjLate⟩ := Finset.mem_filter.mp hj
      obtain ⟨hjK, hjP⟩ := Finset.mem_filter.mp hjProper
      have hj' := Finset.mem_range.mp hjK
      let i := j - 2
      have hji : i + 2 = j := by dsimp [i]; omega
      have hiStart : start ≤ i := by dsimp [i]; omega
      have hprev := (proper_predecessors hfree hb hiStart (hji.symm ▸ hjP)).2
      change f j ∈ priorFullRows m start k
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by dsimp [f]; omega,
        by dsimp [f]; omega⟩, ?_⟩
      have he : f j + 2 = i + 1 := by dsimp [f, i]; omega
      rwa [he]
    have hinj : Set.InjOn f (↑late : Set ℕ) := by
      intro a ha b hb he
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      change a - 3 = b - 3 at he
      omega
    exact Finset.card_le_card_of_injOn f hmap hinj
  change s.card ≤ _
  omega


end A360519EpisodeBalance

/-! A fixed rational margin absorbs the vanishing errors in the exchange. -/

namespace A360519ExchangeClosure

open A360519OutgoingWeights

/-- Once the counts and both weight errors are controlled, the same edges
cannot satisfy the outgoing and incoming totals. -/
theorem no_exchange_within_errors {p q F G P : ℕ} {outError inError : ℚ}
    (hp : 2 ≤ p) (hq : 3 ≤ q) (hF : 0 < F)
    (hG : (99 / 100 : ℚ) * F ≤ (G : ℚ))
    (hP : (P : ℚ) ≤ (101 / 100 : ℚ) * F)
    (hout : outError ≤ incomingRate p q / 200)
    (hin : inError ≤ incomingRate p q / 200)
    (hweight : (G : ℚ) * (outgoingRate p q - outError) ≤
      (P : ℚ) * (incomingRate p q + inError)) : False := by
  let β := incomingRate p q
  have hpQ : (1 : ℚ) < p := by exact_mod_cast (show 1 < p by omega)
  have hqQ : (1 : ℚ) < q := by exact_mod_cast (show 1 < q by omega)
  have hβ : 0 < β := by
    dsimp [β, incomingRate]
    exact one_div_pos.mpr (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hpQ)) (sub_pos.mpr hqQ))
  have hlo : (2069 / 2000 : ℚ) * β ≤ outgoingRate p q - outError := by
    have hr := rate_gap hp hq
    change (10395 / 10000 : ℚ) * β ≤ _ at hr
    change outError ≤ β / 200 at hout
    linarith only [hr, hout]
  have hhi : incomingRate p q + inError ≤ (201 / 200 : ℚ) * β := by
    change β + inError ≤ _
    change inError ≤ β / 200 at hin
    linarith only [hin]
  have hFQ : (0 : ℚ) < F := by exact_mod_cast hF
  have hstrict : (101 / 100 : ℚ) * F * ((201 / 200 : ℚ) * β) <
      (99 / 100 : ℚ) * F * ((2069 / 2000 : ℚ) * β) := by
    have hm := mul_pos hFQ hβ
    nlinarith only [hm]
  have htotal :
      (99 / 100 : ℚ) * F * ((2069 / 2000 : ℚ) * β) ≤
        (101 / 100 : ℚ) * F * ((201 / 200 : ℚ) * β) := by
    calc
      _ ≤ (G : ℚ) * ((2069 / 2000 : ℚ) * β) := mul_le_mul_of_nonneg_right hG (by positivity)
      _ ≤ (G : ℚ) * (outgoingRate p q - outError) := mul_le_mul_of_nonneg_left hlo (by positivity)
      _ ≤ (P : ℚ) * (incomingRate p q + inError) := hweight
      _ ≤ (P : ℚ) * ((201 / 200 : ℚ) * β) := mul_le_mul_of_nonneg_left hhi (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right hP (by positivity)
  exact (not_le_of_gt hstrict) htotal


end A360519ExchangeClosure

/-! Finite reciprocal sums over naturals having a fixed exact prime support.
Canonical exponent tuples embed every such family in a box of positive
exponents, so finite geometric sums give a uniform bound. -/

namespace A360519TargetReciprocal

open Finset
open scoped BigOperators

section OrderedField

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem sum_factorization_geometric (T C : Finset ℕ) (x : ℕ → F)
    (hC : ∀ c ∈ C, c ≠ 0 ∧ c.primeFactors = T)
    (hx : ∀ p ∈ T, 0 ≤ x p ∧ x p < 1) :
    (∑ c ∈ C, ∏ p ∈ T, x p ^ c.factorization p) ≤ ∏ p ∈ T, x p / (1 - x p) := by
  classical
  let exponents (c : ℕ) (p : T) : ℕ := c.factorization p
  let indices := Ico 1 (C.sup id)
  let weight (e : T → ℕ) : F := ∏ p : T, x p ^ e p
  have hexp : Set.InjOn exponents C := by
    intro a ha b hb he
    have hpa := Nat.prod_primeFactors_pow_factorization (hC a ha).1
    have hpb := Nat.prod_primeFactors_pow_factorization (hC b hb).1
    rw [(hC a ha).2] at hpa
    rw [(hC b hb).2] at hpb
    calc
      a = ∏ p ∈ T, p ^ a.factorization p := hpa
      _ = ∏ p ∈ T, p ^ b.factorization p := by
        refine prod_congr rfl fun p hp => ?_
        exact congrArg (fun n => p ^ n) (congrFun he (⟨p, hp⟩ : T))
      _ = b := hpb.symm
  have hsub : C.image exponents ⊆ Fintype.piFinset (fun _ : T => indices) := by
    intro e he
    obtain ⟨c, hc, rfl⟩ := mem_image.mp he
    refine Fintype.mem_piFinset.mpr fun p => mem_Ico.mpr ⟨?_, ?_⟩
    · have hp : (p : ℕ) ∈ c.primeFactors := (hC c hc).2.symm ▸ p.property
      exact (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd (hC c hc).1
        (Nat.dvd_of_mem_primeFactors hp)
    · exact (Nat.factorization_lt (p : ℕ) (hC c hc).1).trans_le (le_sup (f := id) hc)
  calc
    (∑ c ∈ C, ∏ p ∈ T, x p ^ c.factorization p) = ∑ e ∈ C.image exponents, weight e := by
      rw [sum_image hexp]
      exact sum_congr rfl fun c _ => (prod_coe_sort T (fun p => x p ^ c.factorization p)).symm
    _ ≤ ∑ e ∈ Fintype.piFinset (fun _ : T => indices), weight e :=
      sum_le_sum_of_subset_of_nonneg hsub fun e _ _ =>
        prod_nonneg fun p _ => pow_nonneg (hx p p.property).1 _
    _ = ∏ p : T, ∑ e ∈ indices, x p ^ e := sum_prod_piFinset _ _
    _ ≤ ∏ p : T, x p / (1 - x p) := by
      refine prod_le_prod (fun p _ => sum_nonneg fun e _ => pow_nonneg (hx p p.property).1 e) ?_
      intro p _
      simpa only [pow_one] using
        (geom_sum_Ico_le_of_lt_one (m := 1) (n := C.sup id) (hx p p.property).1 (hx p p.property).2)
    _ = ∏ p ∈ T, x p / (1 - x p) := prod_coe_sort T (fun p : ℕ => x p / (1 - x p))

theorem sum_reciprocal_of_factorization (T C : Finset ℕ) (g : ℕ → F)
    (hC : ∀ c ∈ C, c ≠ 0 ∧ c.primeFactors = T)
    (hg : ∀ p ∈ T, 1 < g p)
    (hprod : ∀ c ∈ C, g c = ∏ p ∈ T, g p ^ c.factorization p) :
    (∑ c ∈ C, 1 / g c) ≤ ∏ p ∈ T, 1 / (g p - 1) := by
  have hpos : ∀ p ∈ T, 0 < g p := fun p hp => zero_lt_one.trans (hg p hp)
  calc
    (∑ c ∈ C, 1 / g c) = ∑ c ∈ C, ∏ p ∈ T, (1 / g p) ^ c.factorization p := by
      refine sum_congr rfl fun c hc => ?_
      rw [hprod c hc, one_div, ← prod_inv_distrib]
      simp only [one_div, inv_pow]
    _ ≤ ∏ p ∈ T, (1 / g p) / (1 - 1 / g p) :=
      sum_factorization_geometric T C (fun p => 1 / g p) hC fun p hp =>
        ⟨div_nonneg zero_le_one (hpos p hp).le, (div_lt_one (hpos p hp)).mpr (hg p hp)⟩
    _ = ∏ p ∈ T, 1 / (g p - 1) := by
      refine prod_congr rfl fun p hp => ?_
      have hne := (hpos p hp).ne'
      have hden : 1 - 1 / g p = (g p - 1) / g p := by rw [sub_div, div_self hne]
      rw [hden, div_div_eq_mul_div, one_div_mul_cancel hne]

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem cast_eq_prod_target_powers {T : Finset ℕ} {n : ℕ}
    (hn : n ≠ 0) (hT : n.primeFactors = T) :
    (n : F) = ∏ p ∈ T, (p : F) ^ n.factorization p := by
  have h := Nat.prod_primeFactors_pow_factorization hn
  rw [hT] at h
  simpa only [Nat.cast_prod, Nat.cast_pow] using congrArg (fun k : ℕ => (k : F)) h

theorem sum_reciprocal (T C : Finset ℕ) (hT : ∀ p ∈ T, p.Prime)
    (hC : ∀ c ∈ C, c ≠ 0 ∧ c.primeFactors = T) :
    (∑ c ∈ C, (1 : F) / (c : F)) ≤ ∏ p ∈ T, (1 : F) / ((p : F) - 1) :=
  sum_reciprocal_of_factorization T C (fun c => (c : F)) hC
    (fun p hp => Nat.one_lt_cast.mpr (hT p hp).one_lt)
    (fun c hc => cast_eq_prod_target_powers (hC c hc).1 (hC c hc).2)

theorem target_product_le_pair {T : Finset ℕ} {p q : ℕ} (hT : ∀ t ∈ T, t.Prime)
    (hp : p ∈ T) (hq : q ∈ T) (hpq : p ≠ q) :
    (∏ t ∈ T, (1 : F) / ((t : F) - 1)) ≤ (1 / ((p : F) - 1)) * (1 / ((q : F) - 1)) := by
  have hsub : ({p, q} : Finset ℕ) ⊆ T := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with he | he
    · simpa only [he] using hp
    · simpa only [he] using hq
  have hden : ∀ t ∈ T, (0 : F) < (t : F) - 1 :=
    fun t ht => sub_pos.mpr (Nat.one_lt_cast.mpr (hT t ht).one_lt)
  have hle := prod_le_prod_of_subset_of_le_one (f := fun t : ℕ => (1 : F) / ((t : F) - 1)) hsub
    (fun t ht => div_nonneg zero_le_one (hden t ht).le) (by
      intro t ht _
      apply (div_le_one (hden t ht)).mpr
      apply (le_sub_iff_add_le).mpr
      have htwo : ((2 : ℕ) : F) ≤ (t : F) := Nat.cast_le.mpr (hT t ht).two_le
      simpa only [Nat.cast_ofNat, one_add_one_eq_two] using htwo)
  rwa [prod_pair hpq] at hle

end OrderedField


end A360519TargetReciprocal

/-! The exchange contradiction at one sufficiently large proper record. -/

namespace A360519FiniteContradiction

open Finset
open A360519Verified A360519Verified.Registered A360519Verified.Exchange
open A360519EpisodeAdapter A360519EpisodeBalance
open A360519ConcreteRows A360519ConcreteOutgoing A360519ConcreteIncoming
open A360519ExchangeRows A360519OutgoingWeights A360519ExchangeFactors

theorem no_suitable_exchange {m start k Y K p q I B : ℕ} {S : Finset ℕ} {protect : ℕ → ℕ}
    (hT : 2 ≤ m.primeFactors.card) (hp : primeSupport m p) (hq : primeSupport m q) (hpq : p < q)
    (hfree : ¬ IsCovered m start) (hblocked : ∀ i, start ≤ i → ¬ Local i m)
    (hY : ∀ t ∈ m.primeFactors, t ≤ Y)
    (hS : S ⊆ priorFullRows m start k)
    (hs : ∀ n ∈ S, Suitable m.primeFactors Y K n)
    (hprotect : ∀ n ∈ S, Protected m.primeFactors (source n) (a (n + 2)) (protect n))
    (hgrowth : ∀ r d : ℕ, Y < r → 2 ≤ d → d ≤ K →
      64 * d * r.primeCounting < 100 * (d * r).primeCounting)
    (hI : 0 < I)
    (hrank : ∀ r : ℕ, r.Prime → Y < r → I ≤ r.primeCounting)
    (hforbid : ∀ n ∈ S, ∀ r ∈ eligible Y protect n, (forbidden m.primeFactors n r).card ≤ B)
    (hfull : 100 * (start + 3) ≤ (priorFullRows m start k).card)
    (hgood : (99 / 100 : ℚ) * ((priorFullRows m start k).card : ℚ) ≤ (S.card : ℚ))
    (hout : 2 * ((B : ℚ) + 1) / I ≤ incomingRate p q / 200)
    (hin : 64 * (K : ℚ) / (100 * (I : ℚ)) ≤ 1 / (63 * 200 : ℚ)) : False := by
  classical
  let T := m.primeFactors
  let C := boundedParts T K
  let P := priorProperValues m k
  let β := incomingRate p q
  let ε : ℚ := 1 / (63 * 200)
  have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
  have hq3 : 3 ≤ q := by omega
  have hpQ : (1 : ℚ) < p := by exact_mod_cast (show 1 < p by omega)
  have hqQ : (1 : ℚ) < q := by exact_mod_cast (show 1 < q by omega)
  have hpart : ∀ n ∈ S, part T n ∈ C := fun n hn => part_mem_boundedParts hT (hs n hn)
  have hsupport : ∀ c ∈ C, c.primeFactors = T :=
    fun _ hc => (mem_boundedParts.mp hc).2.2
  have hε : 0 ≤ ε := by norm_num [ε]
  have hCsum : (∑ c ∈ C, (1 : ℚ) / (c : ℚ)) ≤
      (1 / ((p : ℚ) - 1)) * (1 / ((q : ℚ) - 1)) :=
    (A360519TargetReciprocal.sum_reciprocal T C (fun _ h => Nat.prime_of_mem_primeFactors h)
      (fun c hc => ⟨by have := (mem_boundedParts.mp hc).1; omega, hsupport c hc⟩)).trans
      (A360519TargetReciprocal.target_product_le_pair
        (fun _ h => Nat.prime_of_mem_primeFactors h) hp hq hpq.ne)
  have hP : (P.card : ℚ) ≤ (101 / 100 : ℚ) * (priorFullRows m start k).card := by
    have h := proper_le_full_add_cutoff (k := k) hfree hblocked
    have hQ : (P.card : ℚ) ≤ (priorFullRows m start k).card + ((start + 3 : ℕ) : ℚ) := by
      exact_mod_cast h
    have hfullQ : (100 : ℚ) * ((start + 3 : ℕ) : ℚ) ≤ (priorFullRows m start k).card := by
      exact_mod_cast hfull
    linarith only [hQ, hfullQ]
  have hweight : (S.card : ℚ) * (outgoingRate p q - 2 * ((B : ℚ) + 1) / I) ≤
      (P.card : ℚ) * (β + β / 200) := by
    apply compare_rows_with_destinations (targets := {p, q}) (eligible := eligible Y protect)
      (c := part T) (k := largeCount Y) (rank := Nat.primeCounting) (forbidden := forbidden T)
      (destination := destination T)
    · intro e he
      have hn := (mem_edges.mp he).1
      have hnk := (Finset.mem_Ico.mp (Finset.mem_filter.mp (hS hn)).1).2
      obtain ⟨_, _, _, j, hj, hjn, hjv, hjproper⟩ :=
        valid_destination hT hp hq hY hs hprotect hgrowth he
      rw [← hjv]
      apply mem_priorProperValues hj (by omega)
      have hterm : term (j - 1) = a j := by
        change a (j - 1 + 1) = a j
        congr 1
        omega
      obtain ⟨⟨t, ht, hta⟩, u, hu, hun⟩ := hjproper
      exact ⟨⟨t, ht, by simpa only [support, primeSupport, hterm] using hta⟩, fun h =>
        hun (by simpa only [support, primeSupport, hterm] using h u hu)⟩
    · intro n hn
      apply actual_row_lower (hs n hn) hp hq hpq.ne hI ?_ (hforbid n hn)
      intro r hr
      obtain ⟨hd, hy⟩ := Finset.mem_filter.mp (Finset.mem_erase.mp hr).2
      exact hrank r (Nat.prime_of_mem_primeFactors hd) hy
    · intro w _
      have hεerr : ∀ ell ∈ largePrimes Y w, ∀ c ∈ C,
          64 * (c : ℚ) / (100 * (ell.primeCounting : ℚ)) ≤ ε := by
        intro ell hell c hc
        obtain ⟨hp', hY'⟩ := Finset.mem_filter.mp hell
        have hi' := hrank ell (Nat.prime_of_mem_primeFactors hp') hY'
        have hiQ : (I : ℚ) ≤ ell.primeCounting := by exact_mod_cast hi'
        have hcQ : (c : ℚ) ≤ K := by exact_mod_cast (mem_boundedParts.mp hc).2.1
        have hI0 : (0 : ℚ) < I := by exact_mod_cast hI
        calc
          _ ≤ 64 * (K : ℚ) / (100 * (ell.primeCounting : ℚ)) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcQ (by norm_num)) (by positivity)
          _ ≤ 64 * (K : ℚ) / (100 * (I : ℚ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_left hiQ (by norm_num))
          _ ≤ ε := hin
      calc
        _ ≤ (∑ c ∈ C, (1 : ℚ) / (c : ℚ)) * (1 / 63 + ε) :=
          incoming_fiber_le hT hp hq hY hs hprotect hgrowth hpart hsupport hε hεerr
        _ ≤ (1 / ((p : ℚ) - 1)) * (1 / ((q : ℚ) - 1)) * (1 / 63 + ε) :=
          mul_le_mul_of_nonneg_right hCsum (by positivity)
        _ = β + β / 200 := by
          dsimp [β, ε, incomingRate]
          field_simp [(sub_pos.mpr hpQ).ne', (sub_pos.mpr hqQ).ne']
  exact A360519ExchangeClosure.no_exchange_within_errors hp2 hq3 (by omega)
    hgood hP hout le_rfl hweight


end A360519FiniteContradiction

/-! Elementary bounds on the number of distinct prime factors of a modulus,
including a uniform power bound for the inclusion-exclusion floor error. -/

namespace A360519ModulusGrowth

open Finset

theorem base_pow_le_of_primeFactors {D R : ℕ} {s : Finset ℕ} (hD : 0 < D)
    (hs : s ⊆ D.primeFactors) (hR : ∀ q ∈ s, R ≤ q) :
    R ^ s.card ≤ D := by
  calc
    R ^ s.card = ∏ _q ∈ s, R := (Finset.prod_const R).symm
    _ ≤ ∏ q ∈ s, q := Finset.prod_le_prod' hR
    _ ≤ D := Nat.le_of_dvd hD
      ((Finset.prod_dvd_prod_of_subset s D.primeFactors id hs).trans (Nat.prod_primeFactors_dvd D))

theorem two_pow_count_le {D : ℕ} (hD : 0 < D) :
    2 ^ D.primeFactors.card ≤ D :=
  base_pow_le_of_primeFactors hD (fun _ h => h) fun _ hp =>
    (Nat.prime_of_mem_primeFactors hp).two_le

/-- For any fixed positive power, the floor-error base is bounded by the
modulus times a constant depending only on the power. -/
theorem floor_error_pow_le {D : ℕ} (hD : 0 < D) (k : ℕ) :
    (2 ^ D.primeFactors.card) ^ k ≤ (2 ^ k) ^ (2 ^ k) * D := by
  let R := 2 ^ k
  let small := D.primeFactors.filter fun q => q < R
  let large := D.primeFactors.filter fun q => ¬ q < R
  have hsc : small.card ≤ R := by
    have hs : small ⊆ Finset.range R := fun q hq =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hq).2
    simpa using Finset.card_le_card hs
  have hl : R ^ large.card ≤ D :=
    base_pow_le_of_primeFactors hD (fun _ hq => (Finset.mem_filter.mp hq).1)
      fun _ hq => Nat.le_of_not_gt (Finset.mem_filter.mp hq).2
  have hcard : small.card + large.card = D.primeFactors.card :=
    Finset.card_filter_add_card_filter_not (s := D.primeFactors) fun q => q < R
  have hs' : R ^ small.card ≤ R ^ R :=
    Nat.pow_le_pow_right (by dsimp [R]; exact Nat.pow_pos (by decide)) hsc
  calc
    (2 ^ D.primeFactors.card) ^ k = R ^ D.primeFactors.card := by
      dsimp [R]
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ = R ^ small.card * R ^ large.card := by rw [← hcard, pow_add]
    _ ≤ R ^ R * D := Nat.mul_le_mul hs' hl


end A360519ModulusGrowth

/-! Prime appearances and two-prime debut terms for the exact A360519 recurrence. -/

namespace A360519EpisodeDebuts

open A360519Verified.Registered A360519Episodes A360519EpisodeAdapter

theorem primeSupport_mul_primes {a b p : ℕ} (ha : a.Prime) (hb : b.Prime) :
    primeSupport (a * b) p ↔ p = a ∨ p = b := by
  simp only [primeSupport, Nat.primeFactors_mul ha.ne_zero hb.ne_zero,
    ha.primeFactors, hb.primeFactors, Finset.mem_union, Finset.mem_singleton]

theorem product_local {i b q : ℕ} (hbo : support (i + 1) b) (hbn : ¬ support i b)
    (hq : q.Prime) (hqo : ¬ support i q) (hqn : ¬ support (i + 1) q) : Local i (b * q) := by
  have hb := Nat.prime_of_mem_primeFactors hbo
  refine ⟨⟨b, (primeSupport_mul_primes hb hq).mpr (Or.inl rfl), hbo⟩, ?_,
    q, (primeSupport_mul_primes hb hq).mpr (Or.inr rfl), hqn⟩
  rintro ⟨p, hp, hpi⟩
  rcases (primeSupport_mul_primes hb hq).mp hp with rfl | rfl
  · exact hbn hpi
  · exact hqo hpi

theorem fresh_product_bound {i b q : ℕ} (hbo : support (i + 1) b) (hbn : ¬ support i b)
    (hq : q.Prime) (hfresh : ∀ j, j < i + 2 → ¬ support j q) : term (i + 2) ≤ b * q := by
  apply greedy_le_of_local (product_local hbo hbn hq (hfresh i (by omega)) (hfresh (i + 1) (by omega)))
  intro j hj he
  apply hfresh j hj
  change primeSupport (term j) q
  rw [he]
  exact (primeSupport_mul_primes (Nat.prime_of_mem_primeFactors hbo) hq).mpr (Or.inr rfl)

theorem active_prime {i : ℕ} (hi : 1 ≤ i) : ∃ b, support (i + 1) b ∧ ¬ support i b := by
  obtain ⟨b, hb, hprev⟩ := (selected_local (i - 1)).2.2
  rw [show i - 1 + 2 = i + 1 by omega] at hb
  rw [show i - 1 + 1 = i by omega] at hprev
  exact ⟨b, hb, hprev⟩

theorem term_le_prefix_sup {N j : ℕ} (hj : j < N + 2) :
    term j ≤ (build N).toFinset.sup id :=
  Finset.le_sup (f := id) (List.mem_toFinset.mpr (mem_build_iff.mpr ⟨j, hj, rfl⟩))

theorem large_prime_occurs (B N : ℕ) : ∃ j, N ≤ j ∧ ∃ p, B ≤ p ∧ support j p := by
  classical
  by_contra h
  have hbounded : ∀ j p, N ≤ j → support j p → p < B :=
    fun j p hj hp => Nat.lt_of_not_ge (fun hB => h ⟨j, hj, p, hB, hp⟩)
  let K := (build N).toFinset.sup id
  obtain ⟨q, hq, hqp⟩ := Nat.exists_infinite_primes (K + B + 1)
  have hqFresh : ∀ j, ¬ support j q := by
    intro j hjq
    by_cases hj : N ≤ j
    · have := hbounded j q hj hjq
      omega
    · have hle : term j ≤ K := term_le_prefix_sup (N := N) (by omega)
      have := Nat.le_of_mem_primeFactors hjq
      omega
  obtain ⟨L, hL⟩ := eventually_no_bounded_occurrences term (@term_injective)
    (fun j => term j < B * q) (B * q) (fun _ hj => hj)
  let i := max (max N L) 1
  have hi : 1 ≤ i := by dsimp [i]; omega
  have hNi : N ≤ i + 1 := by dsimp [i]; omega
  have hLi : L ≤ i + 2 := by dsimp [i]; omega
  obtain ⟨b, hb, hbi⟩ := active_prime hi
  have hle := fresh_product_bound hb hbi hqp (fun j _ => hqFresh j)
  exact hL (i + 2) hLi (hle.trans_lt (Nat.mul_lt_mul_of_pos_right (hbounded (i + 1) b hNi hb) hqp.pos))

def Debut (i q : ℕ) : Prop := support i q ∧ ∀ j, j < i → ¬ support j q

theorem debut_product {i q : ℕ} (hd : Debut (i + 2) q) :
    ∃ b, support (i + 1) b ∧ term (i + 2) = b * q := by
  obtain ⟨b, hbf, hbp⟩ := (selected_local i).1
  have hb := Nat.prime_of_mem_primeFactors hbf
  have hq := Nat.prime_of_mem_primeFactors hd.1
  have hbq : b ≠ q := fun he => hd.2 (i + 1) (by omega) (he ▸ hbp)
  have hdvd : b * q ∣ term (i + 2) := ((Nat.coprime_primes hb hq).mpr hbq).mul_dvd_of_dvd_of_dvd
    (Nat.dvd_of_mem_primeFactors hbf) (Nat.dvd_of_mem_primeFactors hd.1)
  exact ⟨b, hbp, Nat.le_antisymm (fresh_product_bound hbp (fun h => lag i b h hbf) hq hd.2)
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (term_ne_zero (i + 2))) hdvd)⟩

theorem cofinal_large_debuts (B N : ℕ) : ∃ i, N ≤ i ∧ ∃ q b, B ≤ q ∧ Debut (i + 2) q ∧
    support (i + 1) b ∧ term (i + 2) = b * q := by
  classical
  let K := (build N).toFinset.sup id
  obtain ⟨j, _, q, hq, hqj⟩ := large_prime_occurs (K + B + 1) 0
  have hex : ∃ k, support k q := ⟨j, hqj⟩
  let k := Nat.find hex
  have hd : Debut k q := ⟨Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  have hk : N + 2 ≤ k := by
    apply Nat.le_of_not_gt
    intro he
    have hle : term k ≤ K := term_le_prefix_sup he
    have := Nat.le_of_mem_primeFactors hd.1
    omega
  let i := k - 2
  have he : i + 2 = k := by dsimp [i]; omega
  have hd' : Debut (i + 2) q := he.symm ▸ hd
  obtain ⟨b, hb, hf⟩ := debut_product hd'
  exact ⟨i, by dsimp [i]; omega, q, b, by omega, hd', hb, hf⟩

theorem two_prime_debuts_outside (m q N : ℕ) :
    ∃ i, N ≤ i ∧ ∃ old fresh : ℕ,
      ¬ primeSupport m fresh ∧ ¬ primeSupport q fresh ∧
      ∀ p, support i p → p = old ∨ p = fresh := by
  obtain ⟨i, hi, r, b, hr, hd, hb, hf⟩ := cofinal_large_debuts (m + q + 1) N
  refine ⟨i + 2, by omega, b, r, ?_, ?_, ?_⟩
  · intro hrm
    have := Nat.le_of_mem_primeFactors hrm
    omega
  · intro hrq
    have := Nat.le_of_mem_primeFactors hrq
    omega
  · intro p hp
    apply (primeSupport_mul_primes (Nat.prime_of_mem_primeFactors hb)
      (Nat.prime_of_mem_primeFactors hd.1)).mp
    simpa only [support, hf] using hp

theorem prime_recurs (p : ℕ) (hp : p.Prime) : Cofinal fun i => support i p := by
  classical
  intro N
  by_contra hever
  have hLate : ∀ j, N ≤ j → ¬ support j p := fun j hj h => hever ⟨j, hj, h⟩
  let K := (build N).toFinset.sup id
  let E := K + 1
  have hE : E ≠ 0 := by dsimp [E]; omega
  have hK : K < p ^ E := Nat.lt_trans (by dsimp [E]; omega) (Nat.lt_pow_self hp.one_lt)
  obtain ⟨L, hL⟩ := eventually_no_bounded_occurrences term (@term_injective)
    (fun j => term j < p ^ E * p) (p ^ E * p) (fun _ hj => hj)
  obtain ⟨i, hi, q, b, _, hdebut, hb_prev, hdebut_term⟩ := cofinal_large_debuts (p + 1) (max N L)
  have hq := Nat.prime_of_mem_primeFactors hdebut.1
  have hb := Nat.prime_of_mem_primeFactors hb_prev
  have hqp_local : Local (i + 1) (q * p) := product_local hdebut.1
    (hdebut.2 (i + 1) (by omega)) hp (hLate (i + 1) (by omega)) (hLate (i + 2) (by omega))
  have hW_le : term (i + 3) ≤ q * p := by
    apply greedy_le_of_local hqp_local
    intro j hj he
    by_cases h : j < i + 2
    · apply hdebut.2 j h
      change primeSupport (term j) q
      rw [he]
      exact (primeSupport_mul_primes hq hp).mpr (Or.inl rfl)
    · apply hLate j (by omega)
      change primeSupport (term j) p
      rw [he]
      exact (primeSupport_mul_primes hq hp).mpr (Or.inr rfl)
  have hqW : support (i + 3) q := by
    obtain ⟨t, htW, htD⟩ := (selected_local (i + 1)).1
    have htD' : primeSupport (b * q) t := by simpa only [support, hdebut_term] using htD
    rcases (primeSupport_mul_primes hb hq).mp htD' with he | he
    · exact False.elim (lag (i + 1) b hb_prev (he ▸ htW))
    · exact he ▸ htW
  obtain ⟨u, huW, huD⟩ := (selected_local (i + 1)).2.2
  have hu := Nat.prime_of_mem_primeFactors huW
  have hqu : q ≠ u := fun he => huD (he ▸ hdebut.1)
  have hqu_dvd : q * u ∣ term (i + 3) := ((Nat.coprime_primes hq hu).mpr hqu).mul_dvd_of_dvd_of_dvd
    (Nat.dvd_of_mem_primeFactors hqW) (Nat.dvd_of_mem_primeFactors huW)
  have hu_le : u ≤ p := Nat.le_of_mul_le_mul_left
    ((Nat.le_of_dvd (Nat.pos_of_ne_zero (term_ne_zero (i + 3))) hqu_dvd).trans hW_le) hq.pos
  have hu_lt : u < p := Nat.lt_of_le_of_ne hu_le (fun he => hLate (i + 3) (by omega) (he ▸ huW))
  let w := p ^ E * u
  have hws : ∀ t, primeSupport w t ↔ t = p ∨ t = u := by
    intro t
    simp only [primeSupport, w, Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hu.ne_zero,
      Nat.primeFactors_prime_pow hE hp, hu.primeFactors, Finset.mem_union, Finset.mem_singleton]
  have hwp : primeSupport w p := (hws p).mpr (Or.inl rfl)
  have hwu : primeSupport w u := (hws u).mpr (Or.inr rfl)
  have hlocal : Local (i + 2) w := by
    refine ⟨⟨u, hwu, huW⟩, ?_, p, hwp, hLate (i + 3) (by omega)⟩
    rintro ⟨t, hwt, htD⟩
    rcases (hws t).mp hwt with he | he
    · exact hLate (i + 2) (by omega) (he ▸ htD)
    · exact huD (he ▸ htD)
  have hGreedy : term (i + 4) ≤ w := by
    apply greedy_le_of_local hlocal
    intro j _ he
    have hpj : support j p := by simpa only [support, he] using hwp
    have hj : j < N := Nat.lt_of_not_ge fun h => hLate j h hpj
    have hjle : term j ≤ K := term_le_prefix_sup (N := N) (by omega)
    have hwpow : p ^ E ≤ w := Nat.le_mul_of_pos_right _ hu.pos
    exact (Nat.not_le_of_gt (hK.trans_le hwpow)) (he ▸ hjle)
  exact hL (i + 4) (by omega) (hGreedy.trans_lt (Nat.mul_lt_mul_of_pos_left hu_lt (Nat.pow_pos hp.pos)))

theorem main_of_episode_exclusion
    (finiteStarts : ∀ m, InC m → (∀ i, term i ≠ m) → Eventually fun i => ¬ Starts m i) :
    (∀ m, InC m ↔ ∃ n, 1 ≤ n ∧ a n = m) ∧
      (∀ i j, 1 ≤ i → 1 ≤ j → a i = a j → i = j) :=
  main_of_finite_starts prime_recurs two_prime_debuts_outside finiteStarts


end A360519EpisodeDebuts

/-! Bound complete large-prime debut windows using the greatest historical
multiple of a fixed prime. -/

namespace A360519CompletedDebuts

open A360519EpisodeAdapter A360519EpisodeDebuts

private theorem next_after_debut_le {i q r : ℕ} (hd : Debut (i + 2) q)
    (hr : r.Prime) (hrA : ¬ support (i + 1) r) (hrB : ¬ support (i + 2) r) :
    term (i + 3) ≤ q * r := by
  have hq := Nat.prime_of_mem_primeFactors hd.1
  have hqr := (primeSupport_mul_primes hq hr).mpr (Or.inl rfl)
  have hrq := (primeSupport_mul_primes hq hr).mpr (Or.inr rfl)
  apply greedy_le_of_local
    (product_local hd.1 (hd.2 (i + 1) (by omega)) hr hrA hrB)
  intro k hk he
  by_cases h : k < i + 2
  · exact hd.2 k h (by simpa only [support, he] using hqr)
  · have heq : k = i + 2 := by omega
    exact hrB (by simpa only [support, ← heq, he] using hrq)

/-- A complete debut above the historical prime-height cap forces its second
successor under the fixed bound `p * U`. Distinct debut windows therefore
have distinct witnesses in this finite range. -/
theorem completed_debut_bound {i N q p U : ℕ} (hp : p.Prime) (hpU : p ≤ U)
    (hlarge : U < q) (hcomplete : i + 4 ≤ N) (hd : Debut (i + 2) q)
    (hbound : ∀ j, j ≤ N → support j p → term j ≤ U) :
    term (i + 4) ≤ p * U := by
  obtain ⟨b, hbA, hB⟩ := debut_product hd
  have hb := Nat.prime_of_mem_primeFactors hbA
  have hq := Nat.prime_of_mem_primeFactors hd.1
  have hnotp {j : ℕ} (hj : j ≤ N) (hqj : support j q) : ¬ support j p := fun hpj =>
    (not_le_of_gt hlarge) ((Nat.le_of_mem_primeFactors hqj).trans (hbound j hj hpj))
  have hpB := hnotp (by omega) hd.1
  have hqW : support (i + 3) q := by
    obtain ⟨t, htW, htB⟩ := (selected_local (i + 1)).1
    have htbq := (primeSupport_mul_primes hb hq).mp
      (show primeSupport (b * q) t by simpa only [support, hB] using htB)
    rcases htbq with he | he
    · exact False.elim (lag (i + 1) b hbA (he ▸ htW))
    · exact he ▸ htW
  have hpW := hnotp (by omega) hqW
  have hr : ∃ r, r.Prime ∧ r ≤ U ∧ ¬ support (i + 1) r ∧ ¬ support (i + 2) r := by
    by_cases hpA : support (i + 1) p
    · have hA := hbound (i + 1) (by omega) hpA
      have hTwo : 2 ≤ term (i + 1) := hb.two_le.trans (Nat.le_of_mem_primeFactors hbA)
      have hThree : 2 < term (i + 1) := by
        by_contra! h
        have hA2 := Nat.le_antisymm h hTwo
        have hpTwo := hp.two_le
        have hbTwo := hb.two_le
        have hpa := Nat.le_of_mem_primeFactors hpA
        have hba := Nat.le_of_mem_primeFactors hbA
        have hpEq : p = b := by omega
        apply hpB
        have hbs : primeSupport (b * q) b := (primeSupport_mul_primes hb hq).mpr (Or.inl rfl)
        simpa only [support, hB, hpEq] using hbs
      obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd (show term (i + 1) - 1 ≠ 1 by omega)
      have hrA : ¬ r ∣ term (i + 1) := by
        intro hdvd
        have hdif := Nat.dvd_sub hdvd hrd
        have hone : term (i + 1) - (term (i + 1) - 1) = 1 := by omega
        exact hr.not_dvd_one (hone ▸ hdif)
      have hru : r ≤ U := (Nat.le_of_dvd (by omega) hrd).trans (by omega)
      refine ⟨r, hr, hru, fun h => hrA (Nat.dvd_of_mem_primeFactors h), ?_⟩
      intro h
      rcases (primeSupport_mul_primes hb hq).mp
          (show primeSupport (b * q) r by simpa only [support, hB] using h) with he | he
      · exact hrA (he.symm ▸ Nat.dvd_of_mem_primeFactors hbA)
      · omega
    · exact ⟨p, hp, hpU, hpA, hpB⟩
  obtain ⟨r, hrp, hru, hrA, hrB⟩ := hr
  have hW := (next_after_debut_le hd hrp hrA hrB).trans (Nat.mul_le_mul_left q hru)
  obtain ⟨u, huW, huB⟩ := (selected_local (i + 1)).2.2
  have hu := Nat.prime_of_mem_primeFactors huW
  have hqu : q ≠ u := fun h => huB (h ▸ hd.1)
  have hdvd := ((Nat.coprime_primes hq hu).mpr hqu).mul_dvd_of_dvd_of_dvd
    (Nat.dvd_of_mem_primeFactors hqW) (Nat.dvd_of_mem_primeFactors huW)
  have huU : u ≤ U := Nat.le_of_mul_le_mul_left
    ((Nat.le_of_dvd (Nat.pos_of_ne_zero (term_ne_zero (i + 3))) hdvd).trans hW) hq.pos
  obtain ⟨j, hj, hvU, hvpU⟩ := A360519PowerScales.above u p U hu.pos hp.one_lt huU
  let v := p ^ j * u
  have hvs : ∀ t, primeSupport v t ↔ t = p ∨ t = u := by
    intro t
    simp only [primeSupport, v, Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hu.ne_zero,
      Nat.primeFactors_prime_pow (by omega : j ≠ 0) hp, hu.primeFactors,
      Finset.mem_union, Finset.mem_singleton]
  have hvp : primeSupport v p := (hvs p).mpr (Or.inl rfl)
  have hvu : primeSupport v u := (hvs u).mpr (Or.inr rfl)
  have hloc : Local (i + 2) v := by
    refine ⟨⟨u, hvu, huW⟩, ?_, p, hvp, hpW⟩
    rintro ⟨s, hs, hsB⟩
    rcases (hvs s).mp hs with he | he
    · exact hpB (he ▸ hsB)
    · exact huB (he ▸ hsB)
  refine (greedy_le_of_local hloc ?_).trans hvpU
  intro k hk he
  have hpk : support k p := by simpa only [support, he] using hvp
  have hkv := hbound k (by omega) hpk
  rw [he] at hkv
  exact (not_le_of_gt hvU) hkv


end A360519CompletedDebuts

/-! The exact least unseen prime and prefix height for the registered [1, 6]
seeds. A prefix of length `k` contains the terms with zero-based indices `< k`. -/

namespace A360519EpisodePrimeFront

open A360519Verified A360519Verified.Registered A360519EpisodeAdapter A360519EpisodeDebuts

def Unseen (k p : ℕ) : Prop := p.Prime ∧ ∀ j, j < k → ¬ support j p

theorem exists_unseen (k : ℕ) : ∃ p, Unseen k p := by
  let B := (build k).toFinset.sup id
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (B + 1)
  refine ⟨p, hprime, fun j hj hpj => ?_⟩
  have hterm : term j ≤ B := term_le_prefix_sup (N := k) (by omega)
  have hle := Nat.le_of_mem_primeFactors hpj
  omega

noncomputable def leastUnseen (k : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_unseen k)

theorem leastUnseen_is_unseen (k : ℕ) : Unseen k (leastUnseen k) := by
  classical
  exact Nat.find_spec (exists_unseen k)

theorem leastUnseen_le {k p : ℕ} (hp : Unseen k p) : leastUnseen k ≤ p := by
  classical
  exact Nat.find_min' (exists_unseen k) hp

theorem prime_below_leastUnseen_appears {k p : ℕ} (hp : p.Prime) (hlt : p < leastUnseen k) :
    ∃ j, j < k ∧ support j p := by
  classical
  by_contra h
  exact (Nat.not_le_of_gt hlt) (leastUnseen_le ⟨hp, fun j hj hpj => h ⟨j, hj, hpj⟩⟩)

theorem debut_le_of_unseen {i q r : ℕ} (hd : Debut (i + 2) q) (hr : Unseen (i + 2) r) : q ≤ r := by
  obtain ⟨b, hb, hf⟩ := debut_product hd
  have hb' := Nat.prime_of_mem_primeFactors hb
  have hbf : support (i + 2) b := by
    change primeSupport (term (i + 2)) b
    rw [hf]
    exact (primeSupport_mul_primes hb' (Nat.prime_of_mem_primeFactors hd.1)).mpr (Or.inl rfl)
  have hmin := fresh_product_bound hb (fun h => lag i b h hbf) hr.1 hr.2
  rw [hf] at hmin
  exact Nat.le_of_mul_le_mul_left hmin hb'.pos

theorem debut_eq_leastUnseen {i q : ℕ} (hd : Debut (i + 2) q) : leastUnseen (i + 2) = q :=
  Nat.le_antisymm (leastUnseen_le ⟨Nat.prime_of_mem_primeFactors hd.1, hd.2⟩)
    (debut_le_of_unseen hd (leastUnseen_is_unseen (i + 2)))

theorem term_one : term 1 = 6 := by
  have h := @getD_eq_a 0 1 (by decide)
  change 6 = term 1 at h
  exact h.symm

theorem seed_support_one (p : ℕ) : support 1 p ↔ p = 2 ∨ p = 3 := by
  rw [support, term_one]
  exact primeSupport_mul_primes Nat.prime_two Nat.prime_three

theorem seed_support_zero (p : ℕ) : ¬ support 0 p := by
  simp [support, term_zero, primeSupport]

theorem leastUnseen_gt_three {k : ℕ} (hk : 2 ≤ k) : 3 < leastUnseen k := by
  have hu := leastUnseen_is_unseen k
  have htwo := hu.1.two_le
  have h2 : leastUnseen k ≠ 2 := by
    intro he
    apply hu.2 1 (by omega)
    rw [he]
    exact (seed_support_one 2).mpr (Or.inl rfl)
  have h3 : leastUnseen k ≠ 3 := by
    intro he
    apply hu.2 1 (by omega)
    rw [he]
    exact (seed_support_one 3).mpr (Or.inr rfl)
  omega

theorem seen_lt_leastUnseen {k j p : ℕ} (hk : 2 ≤ k) (hj : j < k) (hp : support j p) :
    p < leastUnseen k := by
  classical
  have hex : ∃ d, support d p := ⟨j, hp⟩
  let d := Nat.find hex
  have hdj : d ≤ j := Nat.find_min' hex hp
  have hd : Debut d p := ⟨Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  have hu := leastUnseen_is_unseen k
  have hne : p ≠ leastUnseen k := fun he => hu.2 j hj (he ▸ hp)
  by_cases h : 2 ≤ d
  · let i := d - 2
    have he : i + 2 = d := by dsimp [i]; omega
    have hd' : Debut (i + 2) p := he.symm ▸ hd
    exact Nat.lt_of_le_of_ne (debut_le_of_unseen hd' ⟨hu.1, fun l hl => hu.2 l (by omega)⟩) hne
  · have hdsmall : d = 0 ∨ d = 1 := by omega
    rcases hdsmall with h0 | h1
    · exact False.elim (seed_support_zero p (h0 ▸ hd.1))
    · have hsmall := (seed_support_one p).mp (h1 ▸ hd.1)
      have hbig := leastUnseen_gt_three hk
      omega

theorem active_prime_all (i : ℕ) : ∃ b, support (i + 1) b ∧ ¬ support i b := by
  cases i with
  | zero => exact ⟨2, (seed_support_one 2).mpr (Or.inl rfl), seed_support_zero 2⟩
  | succ i => exact active_prime (by omega)

noncomputable def prefixHeight (k : ℕ) : ℕ := (Finset.range k).sup term

theorem term_le_prefixHeight {k j : ℕ} (hj : j < k) : term j ≤ prefixHeight k :=
  Finset.le_sup (Finset.mem_range.mpr hj)

theorem term_lt_leastUnseen_sq {k j : ℕ} (hk : 2 ≤ k) (hj : j < k) :
    term j < (leastUnseen k) ^ 2 := by
  by_cases h : 2 ≤ j
  · let i := j - 2
    have he : i + 2 = j := by dsimp [i]; omega
    obtain ⟨b, hb, hbnot⟩ := active_prime_all i
    have hu := leastUnseen_is_unseen k
    have hprod := fresh_product_bound hb hbnot hu.1 (fun l hl => hu.2 l (by omega))
    have hb_lt := seen_lt_leastUnseen hk (by omega) hb
    have hlt := hprod.trans_lt (Nat.mul_lt_mul_of_pos_right hb_lt hu.1.pos)
    simpa only [he, pow_two] using hlt
  · have hq := leastUnseen_gt_three hk
    have hq' : 4 ≤ leastUnseen k := hq
    have hs : 16 ≤ (leastUnseen k) ^ 2 := by
      simpa only [pow_two] using Nat.mul_le_mul hq' hq'
    have hseed : j = 0 ∨ j = 1 := by omega
    rcases hseed with rfl | rfl
    · rw [term_zero]; omega
    · rw [term_one]; omega

theorem prefixHeight_lt_leastUnseen_sq {k : ℕ} (hk : 2 ≤ k) :
    prefixHeight k < (leastUnseen k) ^ 2 := by
  have hbound : prefixHeight k ≤ (leastUnseen k) ^ 2 - 1 := Finset.sup_le (by
    intro j hj
    have hlt := term_lt_leastUnseen_sq hk (Finset.mem_range.mp hj)
    omega)
  have hpos : 0 < (leastUnseen k) ^ 2 := Nat.pow_pos (leastUnseen_is_unseen k).1.pos
  omega

theorem prefixHeight_le_max (k : ℕ) : prefixHeight k ≤ max 6 ((leastUnseen k) ^ 2) := by
  by_cases hk : 2 ≤ k
  · exact (Nat.le_of_lt (prefixHeight_lt_leastUnseen_sq hk)).trans (Nat.le_max_right ..)
  · apply Finset.sup_le
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hseed : j = 0 ∨ j = 1 := by omega
    rcases hseed with rfl | rfl
    · rw [term_zero]; omega
    · exact term_one.trans_le (Nat.le_max_left ..)


end A360519EpisodePrimeFront

/-! Count large prime debuts in the exact finite prefix. -/

namespace A360519PrimeFrontCount

open A360519EpisodeAdapter A360519EpisodeDebuts A360519EpisodePrimeFront
open Finset

theorem prime_front_count {k p U : ℕ} (hk : 2 ≤ k) (hp : p.Prime) (hpU : p ≤ U)
    (hU : 6 ≤ U) (hbound : ∀ j, j < k → support j p → term j ≤ U) :
    (leastUnseen k).primeCounting ≤ U.primeCounting + p * U + 3 := by
  classical
  let Q := leastUnseen k
  let all := Q.primesBelow
  let large := all.filter fun q => U < q
  let small := all.filter fun q => ¬ U < q
  have hfirst (q : large) : ∃ i, i < k ∧ support i q := by
    have hm := (Finset.mem_filter.mp q.property).1
    have hq := Nat.mem_primesBelow.mp hm
    exact prime_below_leastUnseen_appears hq.2 hq.1
  let birth (q : large) := Nat.find (hfirst q)
  have hbirth (q : large) : birth q < k ∧ Debut (birth q) q := by
    have hs := Nat.find_spec (hfirst q)
    refine ⟨hs.1, hs.2, ?_⟩
    intro i hi hq
    exact Nat.find_min (hfirst q) hi ⟨hi.trans hs.1, hq⟩
  have hlarge (q : large) : U < q := (Finset.mem_filter.mp q.property).2
  have hbirth2 (q : large) : 2 ≤ birth q := by
    by_contra! hn
    have hd := (hbirth q).2.1
    have hq := hlarge q
    by_cases hzero : birth q = 0
    · exact seed_support_zero q (hzero ▸ hd)
    · have hone : birth q = 1 := by omega
      rcases (seed_support_one q).mp (hone ▸ hd) with hq2 | hq3 <;> omega
  have hunique (q : large) : leastUnseen (birth q) = q := by
    let d := birth q - 2
    have he : birth q = d + 2 := by have := hbirth2 q; dsimp [d]; omega
    have hb := (hbirth q).2
    rw [he] at hb ⊢
    exact debut_eq_leastUnseen hb
  have hcomplete (q : large) (hdone : birth q + 2 < k) :
      term (birth q + 2) ≤ p * U := by
    let d := birth q - 2
    have he : birth q = d + 2 := by have := hbirth2 q; dsimp [d]; omega
    have hdebut := (hbirth q).2
    rw [he] at hdebut hdone ⊢
    have hh : d + 4 ≤ k - 1 := by omega
    exact A360519CompletedDebuts.completed_debut_bound hp hpU (hlarge q) hh hdebut
      (fun j hj => hbound j (by omega))
  let witness (q : large) :=
    if birth q + 2 < k then term (birth q + 2) else p * U + 1 + (birth q - (k - 2))
  have witness_inj : Function.Injective witness := by
    intro q r he
    have hqbirth := (hbirth q).1
    have hrbirth := (hbirth r).1
    have hb : birth q = birth r := by
      dsimp only [witness] at he
      by_cases hq : birth q + 2 < k <;> by_cases hr : birth r + 2 < k
      · rw [if_pos hq, if_pos hr] at he
        have := term_injective he
        omega
      · rw [if_pos hq, if_neg hr] at he
        have hl := hcomplete q hq
        omega
      · rw [if_neg hq, if_pos hr] at he
        have hl := hcomplete r hr
        omega
      · rw [if_neg hq, if_neg hr] at he
        omega
    apply Subtype.ext
    exact (hunique q).symm.trans ((congrArg leastUnseen hb).trans (hunique r))
  have hlargeCard : large.card ≤ p * U + 2 := by
    let W := Icc 1 (p * U + 2)
    rw [← Finset.card_attach]
    have hmaps : Set.MapsTo witness (↑large.attach : Set ↥large) (↑W : Set ℕ) := by
      intro q _
      have hqbirth := (hbirth q).1
      change witness q ∈ W
      apply Finset.mem_Icc.mpr
      dsimp only [witness]
      split
      · rename_i hdone
        have hn := term_ne_zero (birth q + 2)
        have hl := hcomplete q hdone
        omega
      · omega
    exact (Finset.card_le_card_of_injOn witness hmaps witness_inj.injOn).trans (by simp [W])
  have hsmallCard : small.card ≤ U.primeCounting := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    apply Finset.card_le_card
    intro q hq
    obtain ⟨hprime, hn⟩ := Finset.mem_filter.mp hq
    exact Nat.mem_primesLE.mpr ⟨by omega, (Nat.mem_primesBelow.mp hprime).2⟩
  have htotal : large.card + small.card = all.card :=
    Finset.card_filter_add_card_filter_not (s := all) (fun q => U < q)
  have hcount : Q.primeCounting = all.card + 1 := by
    change Q.primeCounting = Q.primesBelow.card + 1
    rw [Nat.primesBelow_card_eq_primeCounting']
    change Nat.count Nat.Prime (Q + 1) = Nat.count Nat.Prime Q + 1
    rw [Nat.count_succ, if_pos (leastUnseen_is_unseen k).1]
  change Q.primeCounting ≤ _
  omega


end A360519PrimeFrontCount

/-! Exact factorial and divisor sums for the elementary Chebyshev lower bound. -/

namespace A360519FactorialChebyshev

open Finset
open scoped ArithmeticFunction.vonMangoldt

private theorem logFactorial (n : ℕ) :
    Real.log (n.factorial : ℝ) = ∑ k ∈ Ioc 0 n, Real.log (k : ℝ) := by
  rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod, Real.log_prod]
  · refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      have hk' := Finset.mem_range.mp hk
      exact Finset.mem_Ioc.mpr (by omega)
    · intro a _ b _ h
      omega
    · intro k hk
      have hk' := Finset.mem_Ioc.mp hk
      exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _
      rfl
  · intro k _
    exact_mod_cast (Nat.succ_ne_zero k)

private theorem cardMultiples (m d : ℕ) (hd : 0 < d) :
    ((Ioc 0 m).filter (fun k => d ∣ k)).card = m / d := by
  have hcard : (Ioc 0 (m / d)).card = m / d := by simp
  rw [← hcard]
  refine Finset.card_bij (fun k _ => k / d) ?_ ?_ ?_
  · intro k hk
    obtain ⟨hk, hdvd⟩ := Finset.mem_filter.mp hk
    obtain ⟨hk0, hkm⟩ := Finset.mem_Ioc.mp hk
    refine Finset.mem_Ioc.mpr ⟨?_, Nat.div_le_div_right hkm⟩
    exact Nat.div_pos (Nat.le_of_dvd hk0 hdvd) hd
  · intro a ha b hb hab
    have ha' := Nat.div_mul_cancel (Finset.mem_filter.mp ha).2
    have hb' := Nat.div_mul_cancel (Finset.mem_filter.mp hb).2
    rw [← ha', ← hb', hab]
  · intro k hk
    obtain ⟨hk0, hkm⟩ := Finset.mem_Ioc.mp hk
    refine ⟨k * d, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact Nat.mul_pos hk0 hd
    · exact (Nat.le_div_iff_mul_le hd).mp hkm
    · exact Nat.dvd_mul_left d k
    · exact Nat.mul_div_cancel k hd

/-- Express a log factorial by von Mangoldt weights on a possibly larger interval. -/
theorem logFactorial_eq_sum (m n : ℕ) (hmn : m ≤ n) :
    Real.log (m.factorial : ℝ) = ∑ d ∈ Ioc 0 n, (m / d : ℕ) * Λ d := by
  rw [logFactorial]
  calc
    ∑ k ∈ Ioc 0 m, Real.log (k : ℝ) =
        ∑ k ∈ Ioc 0 m, ∑ d ∈ Ioc 0 n, if d ∣ k then Λ d else 0 := by
      refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [← ArithmeticFunction.vonMangoldt_sum, ← Finset.sum_filter]
      obtain ⟨hk0, hkm⟩ := Finset.mem_Ioc.mp hk
      congr 1
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨hdk, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdk hk0, (Nat.le_of_dvd hk0 hdk).trans (hkm.trans hmn)⟩,
          hdk⟩
      · rintro ⟨_, hdk⟩
        exact ⟨hdk, hk0.ne'⟩
    _ = ∑ d ∈ Ioc 0 n, (m / d : ℕ) * Λ d := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun d hd => ?_)
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        cardMultiples m d (Finset.mem_Ioc.mp hd).1]

/-- The period-30 bound reduces the factorial expression to the von Mangoldt sum. -/
theorem factorialCombination_le (n : ℕ)
    (hwheel : ∀ u : ℕ, u + u / 30 ≤ u / 2 + u / 3 + u / 5 + 1) :
    Real.log (n.factorial : ℝ) + Real.log ((n / 30).factorial : ℝ) ≤
      Real.log ((n / 2).factorial : ℝ) + Real.log ((n / 3).factorial : ℝ) +
      Real.log ((n / 5).factorial : ℝ) + ∑ d ∈ Ioc 0 n, Λ d := by
  rw [logFactorial_eq_sum n n le_rfl, logFactorial_eq_sum (n / 30) n (Nat.div_le_self ..),
    logFactorial_eq_sum (n / 2) n (Nat.div_le_self ..),
    logFactorial_eq_sum (n / 3) n (Nat.div_le_self ..),
    logFactorial_eq_sum (n / 5) n (Nat.div_le_self ..)]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun d _ => ?_)
  have hnat : n / d + (n / 30) / d ≤ (n / 2) / d + (n / 3) / d + (n / 5) / d + 1 := by
    simpa only [Nat.div_div_eq_div_mul, Nat.mul_comm d] using hwheel (n / d)
  have hreal : ((n / d : ℕ) : ℝ) + ((n / 30 / d : ℕ) : ℝ) ≤
      ((n / 2 / d : ℕ) : ℝ) + ((n / 3 / d : ℕ) : ℝ) + ((n / 5 / d : ℕ) : ℝ) + 1 := by
    exact_mod_cast hnat
  simpa only [add_mul, one_mul] using
    mul_le_mul_of_nonneg_right hreal (ArithmeticFunction.vonMangoldt_nonneg (n := d))

end A360519FactorialChebyshev

/-! The limiting slope of the period-30 factorial expression at multiples of 30. -/

namespace A360519FactorialSlope

open Filter Real
open scoped Topology

private noncomputable def logFactorial (n : ℕ) : ℝ := log (n.factorial : ℝ)

private noncomputable def scaleError (k n : ℕ) : ℝ :=
  logFactorial (k * n) / (n : ℝ) - (k : ℝ) * log (n : ℝ) -
    ((k : ℝ) * log (k : ℝ) - k)

private theorem scaleError_tendsto {k : ℕ} (hk : 0 < k) :
    Tendsto (scaleError k) atTop (𝓝 0) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hmul : Tendsto (fun n : ℕ => k * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hk) tendsto_id
  have hSt : Tendsto (fun n : ℕ => log (Stirling.stirlingSeq (k * n))) atTop (𝓝 (log (√π))) :=
    (Real.continuousAt_log (Real.sqrt_pos.2 Real.pi_pos).ne').tendsto.comp
      (Stirling.tendsto_stirlingSeq_sqrt_pi.comp hmul)
  have hlog : Tendsto (fun n : ℕ => log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hcast
  have hconst : Tendsto (fun n : ℕ => log (2 * (k : ℝ)) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hcast
  have hRem : Tendsto (fun n : ℕ => log (Stirling.stirlingSeq (k * n)) / (n : ℝ) +
      (1 / 2) * (log (2 * (k : ℝ)) / (n : ℝ) + log (n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
    simpa using (hSt.div_atTop hcast).add ((hconst.add hlog).const_mul (1 / 2 : ℝ))
  refine hRem.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hkn' : 0 < ((k * n : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_pos hk hn)
  have hs := Stirling.log_stirlingSeq_formula (k * n)
  rw [Real.log_div hkn'.ne' (Real.exp_ne_zero 1), Real.log_exp, Nat.cast_mul,
    Real.log_mul hk'.ne' hn'.ne'] at hs
  have hf : logFactorial (k * n) = log (Stirling.stirlingSeq (k * n)) +
      1 / 2 * log (2 * ((k : ℝ) * (n : ℝ))) +
      (k : ℝ) * (n : ℝ) * (log (k : ℝ) + log (n : ℝ) - 1) := by
    unfold logFactorial
    linarith only [hs]
  rw [scaleError, hf, show (2 : ℝ) * ((k : ℝ) * (n : ℝ)) = (2 * (k : ℝ)) * (n : ℝ) by ring,
    Real.log_mul (mul_pos two_pos hk').ne' hn'.ne']
  field_simp [hn'.ne']
  ring

private noncomputable def rawSlope : ℝ :=
  30 * log 30 - 15 * log 15 - 10 * log 10 - 6 * log 6

/-- The factorial expression evaluated at the integer `30*n`. -/
noncomputable def factorialDifference (n : ℕ) : ℝ :=
  log ((30 * n).factorial : ℝ) + log (n.factorial : ℝ) - log ((15 * n).factorial : ℝ) -
    log ((10 * n).factorial : ℝ) - log ((6 * n).factorial : ℝ)

/-- Divide the factorial combination at `30*n` by `n`; all `log n` terms cancel. -/
theorem factorialCombination_tendsto :
    Tendsto (fun n : ℕ => factorialDifference n / (n : ℝ))
      atTop (𝓝 (14 * log 2 + 9 * log 3 + 5 * log 5)) := by
  have h30 : log 30 = log 2 + log 3 + log 5 := by
    rw [show (30 : ℝ) = (2 * 3) * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  have h15 : log 15 = log 3 + log 5 := by
    rw [show (15 : ℝ) = 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h10 : log 10 = log 2 + log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h6 : log 6 = log 2 + log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hslope : rawSlope = 14 * log 2 + 9 * log 3 + 5 * log 5 := by
    rw [rawSlope, h30, h15, h10, h6]
    ring
  have herr : Tendsto (fun n : ℕ =>
      scaleError 30 n + scaleError 1 n - scaleError 15 n - scaleError 10 n - scaleError 6 n)
      atTop (𝓝 0) := by
    simpa using ((((scaleError_tendsto (k := 30) (by decide)).add
      (scaleError_tendsto (k := 1) (by decide))).sub
      (scaleError_tendsto (k := 15) (by decide))).sub
      (scaleError_tendsto (k := 10) (by decide))).sub
      (scaleError_tendsto (k := 6) (by decide))
  rw [← hslope, ← zero_add rawSlope]
  refine (herr.add_const rawSlope).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [factorialDifference, logFactorial, scaleError, rawSlope]
  field_simp [hn']
  ring

/-- A monotone function controlling the factorial expression has an eventual linear lower bound. -/
theorem eventually_lower_of_monotone (P : ℕ → ℝ) (hP : Monotone P)
    (hbound : ∀ m : ℕ, factorialDifference m ≤ P (30 * m))
    {a : ℝ} (ha : 0 ≤ a) (haG : 30 * a < 14 * log 2 + 9 * log 3 + 5 * log 5) :
    ∀ᶠ n : ℕ in atTop, a * (n : ℝ) ≤ P n := by
  let G := 14 * log 2 + 9 * log 3 + 5 * log 5
  let b := (30 * a + G) / 2
  have hb : 30 * a < b := by dsimp [b, G]; linarith
  have hbG : b < G := by dsimp [b, G]; linarith
  have hF := factorialCombination_tendsto.eventually (lt_mem_nhds hbG)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hF
  obtain ⟨M, hM⟩ := exists_nat_gt (29 * a / (b - 30 * a))
  filter_upwards [eventually_ge_atTop (30 * max (max N M) 1)] with n hn
  let m := n / 30
  have hmLarge : max (max N M) 1 ≤ m := by dsimp [m]; omega
  have hmN : N ≤ m := (le_max_left N M).trans ((le_max_left _ _).trans hmLarge)
  have hmM : M ≤ m := (le_max_right N M).trans ((le_max_left _ _).trans hmLarge)
  have hm1 : 1 ≤ m := (le_max_right _ _).trans hmLarge
  have hmPos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hbM : 29 * a < (b - 30 * a) * (m : ℝ) := by
    have hmM' : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmM
    simpa only [mul_comm (m : ℝ)] using
      (div_lt_iff₀ (sub_pos.mpr hb)).mp (hM.trans_le hmM')
  have hnBound : (n : ℝ) ≤ 30 * (m : ℝ) + 29 := by
    exact_mod_cast (show n ≤ 30 * m + 29 by dsimp [m]; omega)
  calc
    a * (n : ℝ) ≤ a * (30 * (m : ℝ) + 29) := mul_le_mul_of_nonneg_left hnBound ha
    _ ≤ b * (m : ℝ) := by nlinarith only [hbM]
    _ ≤ factorialDifference m := (le_div_iff₀ hmPos).mp (hN m hmN).le
    _ ≤ P (30 * m) := hbound m
    _ ≤ P n := hP (by dsimp [m]; omega)

end A360519FactorialSlope

/-! From two Chebyshev coefficients to the uniform prime-rank comparison. -/

namespace A360519PrimeRankGrowth

open Filter Real
open scoped Topology

/-- A quantitative comparison at `r` and `d*r` using real logarithms of natural arguments. -/
theorem rankGrowth_of_bounds (f : ℕ → ℕ) {a b η c : ℝ} {r d : ℕ}
    (hc : 0 < c) (hmargin : c * b * (1 + η) < a) (hη : 0 ≤ η)
    (hr : 1 < r) (hd : 1 ≤ d) (hlog : log (d : ℝ) ≤ η * log (r : ℝ))
    (hUpper : (f r : ℝ) * log (r : ℝ) ≤ b * (r : ℝ))
    (hLower : a * ((d * r : ℕ) : ℝ) ≤ (f (d * r) : ℝ) * log ((d * r : ℕ) : ℝ)) :
    c * (d : ℝ) * (f r : ℝ) < (f (d * r) : ℝ) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hr' : 1 < (r : ℝ) := by exact_mod_cast hr
  have hdr' : 1 < ((d * r : ℕ) : ℝ) := by
    exact_mod_cast hr.trans_le (Nat.le_mul_of_pos_left r (show 0 < d by omega))
  have hlogTotal : log ((d * r : ℕ) : ℝ) ≤ (1 + η) * log (r : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul hd'.ne' (zero_lt_one.trans hr').ne', add_mul, one_mul]
    linarith
  have hscaled : c * (d : ℝ) * (f r : ℝ) * ((1 + η) * log (r : ℝ)) ≤
      c * b * (1 + η) * ((d * r : ℕ) : ℝ) := by
    have hp : 0 ≤ c * (d : ℝ) * (1 + η) :=
      mul_nonneg (mul_nonneg hc.le hd'.le) (by linarith)
    rw [Nat.cast_mul]
    calc
      _ = c * (d : ℝ) * (1 + η) * ((f r : ℝ) * log (r : ℝ)) := by ring
      _ ≤ c * (d : ℝ) * (1 + η) * (b * (r : ℝ)) :=
        mul_le_mul_of_nonneg_left hUpper hp
      _ = _ := by ring
  apply (mul_lt_mul_iff_left₀ (Real.log_pos hdr')).mp
  calc
    c * (d : ℝ) * (f r : ℝ) * log ((d * r : ℕ) : ℝ) ≤
        c * (d : ℝ) * (f r : ℝ) * ((1 + η) * log (r : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogTotal (by positivity)
    _ ≤ c * b * (1 + η) * ((d * r : ℕ) : ℝ) := hscaled
    _ < a * ((d * r : ℕ) : ℝ) := mul_lt_mul_of_pos_right hmargin (zero_lt_one.trans hdr')
    _ ≤ (f (d * r) : ℝ) * log ((d * r : ℕ) : ℝ) := hLower

/-- The two scales guarantee the required log ratio uniformly in the exchange window. -/
theorem eventually_scale_log_ratio (N : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, (N : ℝ) < (log x) ^ 3 ∧ 1 < (log x) ^ 3 ∧
      log ((log (log x)) ^ 4) ≤ η * log ((log x) ^ 3) := by
  have hLL := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hsmall := (Real.isLittleO_log_id_atTop.bound (show 0 < 3 * η / 4 by positivity))
  have hsmall' := hLL.eventually hsmall
  have hX := Real.tendsto_log_atTop.eventually (eventually_gt_atTop ((N : ℝ) + 1))
  have hL := hLL.eventually (eventually_gt_atTop (0 : ℝ))
  filter_upwards [hX, hL, hsmall'] with x hx hL hsmall
  change (N : ℝ) + 1 < log x at hx
  change 0 < log (log x) at hL
  change ‖log (log (log x))‖ ≤ (3 * η / 4) * ‖log (log x)‖ at hsmall
  have hX1 : 1 < log x := by linarith [show 0 ≤ (N : ℝ) by positivity]
  have hpow : log x ≤ (log x) ^ 3 := le_self_pow₀ hX1.le (by decide)
  have hsmall' : log (log (log x)) ≤ (3 * η / 4) * log (log x) :=
    (le_norm_self _).trans (by simpa only [Real.norm_eq_abs, abs_of_pos hL] using hsmall)
  refine ⟨by linarith, hX1.trans_le hpow, ?_⟩
  rw [Real.log_pow, Real.log_pow]
  norm_num
  linarith

/-- Eventual Chebyshev coefficients with ratio greater than `c` imply the uniform rank bound. -/
theorem eventually_rankGrowth (f : ℕ → ℕ) {a b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hmargin : c * b < a) (N : ℕ)
    (hlower : ∀ n : ℕ, N ≤ n → a * (n : ℝ) ≤ (f n : ℝ) * log (n : ℝ))
    (hupper : ∀ n : ℕ, N ≤ n → (f n : ℝ) * log (n : ℝ) ≤ b * (n : ℝ)) :
    ∀ᶠ x : ℝ in atTop, ∀ r d : ℕ,
      (log x) ^ 3 < (r : ℝ) → 2 ≤ d → (d : ℝ) ≤ (log (log x)) ^ 4 →
      c * (d : ℝ) * (f r : ℝ) < (f (d * r) : ℝ) := by
  let η := (a - c * b) / (2 * (c * b))
  have hη : 0 < η := div_pos (sub_pos.mpr hmargin) (by positivity)
  have hηgap : c * b * (1 + η) < a := by
    have heq : η * (2 * (c * b)) = a - c * b :=
      div_mul_cancel₀ _ (by positivity)
    calc
      c * b * (1 + η) = c * b + η * (2 * (c * b)) / 2 := by ring
      _ = c * b + (a - c * b) / 2 := by rw [heq]
      _ < a := by linarith
  filter_upwards [eventually_scale_log_ratio N hη] with x hx r d hr hd hscale
  have hNr : N ≤ r := by exact_mod_cast (hx.1.trans hr).le
  have hr1 : 1 < r := by exact_mod_cast hx.2.1.trans hr
  have hd0 : 0 < d := by omega
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd0
  have hlog : log (d : ℝ) ≤ η * log (r : ℝ) := calc
    _ ≤ log ((log (log x)) ^ 4) := Real.log_le_log hd' hscale
    _ ≤ η * log ((log x) ^ 3) := hx.2.2
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_log (zero_lt_one.trans hx.2.1) hr.le) hη.le
  exact rankGrowth_of_bounds f hc hηgap hη.le hr1 (by omega) hlog (hupper r hNr)
    (hlower (d * r) (hNr.trans (Nat.le_mul_of_pos_left r hd0)))

end A360519PrimeRankGrowth

/-!
The period-30 coefficient used in the elementary Chebyshev bound for the
private A360519 proof.
-/

namespace A360519Wheel30

private def good (r : Nat) : Prop :=
  r / 2 + r / 3 + r / 5 ≤ r ∧ r ≤ r / 2 + r / 3 + r / 5 + 1

private instance (r : Nat) : Decidable (good r) := inferInstanceAs
  (Decidable (r / 2 + r / 3 + r / 5 ≤ r ∧ r ≤ r / 2 + r / 3 + r / 5 + 1))

private theorem goodRemainder : ∀ r : Fin 30, good r := by decide

theorem floorWeight (n : Nat) :
    n / 2 + n / 3 + n / 5 ≤ n + n / 30 ∧
      n + n / 30 ≤ n / 2 + n / 3 + n / 5 + 1 := by
  let r := n % 30
  let q := n / 30
  have hr : r < 30 := Nat.mod_lt _ (by decide)
  have hn : n = 30 * q + r := by
    dsimp [r, q]
    omega
  have h2 : n / 2 = 15 * q + r / 2 := by omega
  have h3 : n / 3 = 10 * q + r / 3 := by omega
  have h5 : n / 5 = 6 * q + r / 5 := by omega
  have h30 : n / 30 = q := rfl
  have hg : good r := goodRemainder ⟨r, hr⟩
  unfold good at hg
  omega

theorem floorWeightAfterDivision (n d : Nat) :
    n / (2 * d) + n / (3 * d) + n / (5 * d) ≤ n / d + n / (30 * d) ∧
      n / d + n / (30 * d) ≤ n / (2 * d) + n / (3 * d) + n / (5 * d) + 1 := by
  simpa only [Nat.div_div_eq_div_mul, Nat.mul_comm d] using floorWeight (n / d)

end A360519Wheel30

/-! The Chebyshev coefficients and the rank bound used in the weighted exchange. -/

namespace A360519ChebyshevPrimeCounting

open Filter Real

noncomputable def lowerCoefficient : ℝ := (14 * log 2 + 9 * log 3 + 5 * log 5) / 30

/-- Elementary eventual lower bound for the prime-counting function. -/
theorem eventually_primeCounting_lower {a : ℝ} (ha : 0 ≤ a) (hcoef : a < lowerCoefficient) :
    ∀ᶠ n : ℕ in atTop, a * (n : ℝ) ≤ (Nat.primeCounting n : ℝ) * log (n : ℝ) := by
  let P := fun n : ℕ => Chebyshev.psi (n : ℝ)
  have hmono : Monotone P := by
    intro m n hmn
    exact Chebyshev.psi_mono (by exact_mod_cast hmn)
  have hbound : ∀ m : ℕ, A360519FactorialSlope.factorialDifference m ≤ P (30 * m) := by
    intro m
    have h := A360519FactorialChebyshev.factorialCombination_le (30 * m)
      (fun u => (A360519Wheel30.floorWeight u).2)
    have h30 : 30 * m / 30 = m := by omega
    have h2 : 30 * m / 2 = 15 * m := by omega
    have h3 : 30 * m / 3 = 10 * m := by omega
    have h5 : 30 * m / 5 = 6 * m := by omega
    rw [h30, h2, h3, h5] at h
    change A360519FactorialSlope.factorialDifference m ≤ Chebyshev.psi ((30 * m : ℕ) : ℝ)
    rw [A360519FactorialSlope.factorialDifference, Chebyshev.psi, Nat.floor_natCast]
    linarith only [h]
  have hcoef' : 30 * a < 14 * log 2 + 9 * log 3 + 5 * log 5 := by
    unfold lowerCoefficient at hcoef
    linarith
  exact (A360519FactorialSlope.eventually_lower_of_monotone P hmono hbound ha hcoef').mono
    (fun n hn => hn.trans (Chebyshev.psi_le_primeCounting_mul_log n))

private theorem coefficientMargin : (16 : ℝ) / 25 * log 4 < lowerCoefficient := by
  have h3 : log ((2 : ℝ) ^ (3 : ℕ)) < log ((3 : ℝ) ^ (2 : ℕ)) :=
    Real.strictMonoOn_log (by norm_num) (by norm_num) (by norm_num)
  have h5 : log ((2 : ℝ) ^ (11 : ℕ)) < log ((5 : ℝ) ^ (5 : ℕ)) :=
    Real.strictMonoOn_log (by norm_num) (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h3 h5
  have h4 : log 4 = 2 * log 2 := by
    calc
      log 4 = log ((2 : ℝ) * 2) := congrArg log (by norm_num)
      _ = 2 * log 2 := by
        rw [Real.log_mul (by norm_num) (by norm_num)]
        ring
  have h2 : 0 < log 2 := Real.log_pos (by norm_num)
  unfold lowerCoefficient
  rw [h4]
  norm_num at h3 h5 ⊢
  linarith

/-- For all sufficiently large `x`, every permitted multiplier has uniform prime-rank growth. -/
theorem eventually_uniformPrimeRankGrowth :
    ∀ᶠ x : ℝ in atTop, ∀ r d : ℕ,
      (log x) ^ 3 < (r : ℝ) → 2 ≤ d → (d : ℝ) ≤ (log (log x)) ^ 4 →
      (16 : ℝ) / 25 * (d : ℝ) * (Nat.primeCounting r : ℝ) < (Nat.primeCounting (d * r) : ℝ) := by
  let c : ℝ := 16 / 25
  let a := (c * log 4 + lowerCoefficient) / 2
  let ε := (a - c * log 4) / (2 * c)
  let b := log 4 + ε
  have hc : 0 < c := by norm_num [c]
  have h4 : 0 < log 4 := Real.log_pos (by norm_num)
  have hmargin : c * log 4 < lowerCoefficient := coefficientMargin
  have hmid : c * log 4 < a := left_lt_add_div_two.mpr hmargin
  have haLower : 0 ≤ a := ((mul_pos hc h4).trans hmid).le
  have haUpper : a < lowerCoefficient := add_div_two_lt_right.mpr hmargin
  have hε : 0 < ε := div_pos (sub_pos.mpr hmid) (by positivity)
  have hb : 0 < b := add_pos h4 hε
  have hgap : c * b < a := by
    have heq : ε * (2 * c) = a - c * log 4 := div_mul_cancel₀ _ (by positivity)
    calc
      c * b = c * log 4 + ε * (2 * c) / 2 := by dsimp only [b]; ring
      _ = c * log 4 + (a - c * log 4) / 2 := by rw [heq]
      _ < a := add_sub_div_two_lt hmid
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hU := hcast.eventually (Chebyshev.eventually_primeCounting_le hε)
  have hupper : ∀ᶠ n : ℕ in atTop,
      (Nat.primeCounting n : ℝ) * log (n : ℝ) ≤ b * n := by
    filter_upwards [hU, eventually_ge_atTop (2 : ℕ)] with n hn hn2
    change (Nat.primeCounting ⌊(n : ℝ)⌋₊ : ℝ) ≤ b * (n : ℝ) / log (n : ℝ) at hn
    rw [Nat.floor_natCast] at hn
    exact (le_div_iff₀ (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))).mp hn
  obtain ⟨N₁, h₁⟩ := eventually_atTop.mp (eventually_primeCounting_lower haLower haUpper)
  obtain ⟨N₂, h₂⟩ := eventually_atTop.mp hupper
  exact A360519PrimeRankGrowth.eventually_rankGrowth Nat.primeCounting hb hc hgap (max N₁ N₂)
    (fun n hn => h₁ n ((le_max_left N₁ N₂).trans hn))
    (fun n hn => h₂ n ((le_max_right N₁ N₂).trans hn))

end A360519ChebyshevPrimeCounting

/-! Polynomial prefix bound in the largest occurrence of a fixed prime.
Using a square-root bound for prime counts avoids a sharper inverse-rank
asymptotic that the later argument does not need. -/

namespace A360519PrimeFrontPolynomial

open Filter
open A360519EpisodeAdapter A360519EpisodePrimeFront A360519PrimeFrontCount
open A360519ChebyshevPrimeCounting

theorem eventually_le_primeCounting_sq :
    ∀ᶠ n : ℕ in atTop, n ≤ n.primeCounting ^ 2 := by
  let a : ℝ := lowerCoefficient / 2
  have hcoef : 0 < lowerCoefficient := by
    have h2 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    have h3 := Real.log_pos (show (1 : ℝ) < 3 by norm_num)
    have h5 := Real.log_pos (show (1 : ℝ) < 5 by norm_num)
    unfold lowerCoefficient
    linarith
  have ha : 0 < a := half_pos hcoef
  have hlt : a < lowerCoefficient := half_lt_self hcoef
  have hsmall := Asymptotics.isLittleO_iff.mp
    (isLittleO_log_rpow_atTop (r := (1 : ℝ) / 2) (by norm_num)) ha
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_primeCounting_lower ha.le hlt, hcast.eventually hsmall,
    eventually_ge_atTop (1 : ℕ)] with n hprime hlog hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let x := Real.sqrt (n : ℝ)
  have hx : 0 < x := Real.sqrt_pos.2 hnR
  have hx2 : x * x = (n : ℝ) := by
    rw [← pow_two]
    exact Real.sq_sqrt hnR.le
  have hlog' : Real.log (n : ℝ) ≤ a * x := by
    change ‖Real.log (n : ℝ)‖ ≤ a * ‖(n : ℝ) ^ ((1 : ℝ) / 2)‖ at hlog
    simp only [← Real.sqrt_eq_rpow, Real.norm_eq_abs] at hlog
    rw [abs_of_nonneg (Real.sqrt_nonneg _)] at hlog
    exact (le_abs_self _).trans hlog
  have hs : x ≤ (n.primeCounting : ℝ) := by
    apply le_of_mul_le_mul_right _ (mul_pos ha hx)
    calc
      x * (a * x) = a * (n : ℝ) := by rw [← hx2]; ring
      _ ≤ (n.primeCounting : ℝ) * Real.log (n : ℝ) := hprime
      _ ≤ (n.primeCounting : ℝ) * (a * x) :=
        mul_le_mul_of_nonneg_left hlog' (Nat.cast_nonneg _)
  have hsq : (n : ℝ) ≤ (n.primeCounting : ℝ) ^ 2 := by
    rw [← hx2, pow_two]
    exact mul_le_mul hs hs hx.le (Nat.cast_nonneg _)
  exact_mod_cast hsq

theorem prefixHeight_polynomial :
    ∃ C : ℕ, ∀ k p U : ℕ, 2 ≤ k → p.Prime → p ≤ U → 6 ≤ U →
      (∀ j, j < k → support j p → term j ≤ U) →
      prefixHeight k ≤ C + ((p + 5) * U) ^ 4 := by
  obtain ⟨A, hA⟩ := eventually_atTop.mp eventually_le_primeCounting_sq
  refine ⟨A ^ 2, ?_⟩
  intro k p U hk hp hpU hU hbound
  let Q := leastUnseen k
  have hcount := prime_front_count hk hp hpU hU hbound
  change Q.primeCounting ≤ _ at hcount
  have htriv : U.primeCounting ≤ U + 1 := Nat.count_le _
  have hQcount : Q.primeCounting ≤ (p + 5) * U := by
    rw [add_mul, show 5 * U = U * 5 from Nat.mul_comm _ _]
    omega
  have hprefix : prefixHeight k < Q ^ 2 := prefixHeight_lt_leastUnseen_sq hk
  by_cases hq : A ≤ Q
  · have hl := hA Q hq
    have hpowers : Q ^ 2 ≤ ((p + 5) * U) ^ 4 := by
      calc
        _ ≤ (Q.primeCounting ^ 2) ^ 2 := Nat.pow_le_pow_left hl 2
        _ = Q.primeCounting ^ 4 := by rw [← pow_mul]
        _ ≤ _ := Nat.pow_le_pow_left hQcount 4
    omega
  · have : Q ^ 2 ≤ A ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega


end A360519PrimeFrontPolynomial

/-! Connect the proper records to concrete numerical bounds for the prefix. -/

namespace A360519RecordPrefix

open A360519EpisodeAdapter A360519EpisodeHeights A360519EpisodePrimeFront
open A360519PrimeFrontPolynomial

theorem full_lt_scaled_record {m start k j p q : ℕ}
    (hfree : ¬ IsCovered m start) (hblocked : ∀ i, start ≤ i → ¬ Local i m)
    (hrecord : ProperRecord m k)
    (hp : primeSupport m p) (hq : primeSupport m q) (hpq : p ≠ q)
    (hj : start + 2 ≤ j) (hjk : j ≤ k) (hfull : IsFull m j) :
    term j < p * term k := by
  let i := j - 2
  have he : i + 2 = j := by dsimp [i]; omega
  obtain ⟨l, hlj, hproper, hnear⟩ := historical_proper_near_full_after_free
    hfree hblocked (show start ≤ i + 1 by dsimp [i]; omega) hp hq hpq
    (show IsFull m (i + 2) from he.symm ▸ hfull)
  rw [he] at hlj hnear
  exact hnear.trans (Nat.mul_lt_mul_of_pos_left (hrecord.2 l (hlj.trans_le hjk) hproper)
    (Nat.prime_of_mem_primeFactors hp).pos)

theorem record_prime_cap {m start k p q : ℕ} (hfree : ¬ IsCovered m start)
    (hblocked : ∀ i, start ≤ i → ¬ Local i m) (hrecord : ProperRecord m k)
    (hp : primeSupport m p) (hq : primeSupport m q) (hpq : p ≠ q) :
    ∀ j, j ≤ k → support j p →
      term j ≤ max (prefixHeight (start + 2)) (p * term k) := by
  classical
  intro j hj hpj
  by_cases he : j < start + 2
  · exact (term_le_prefixHeight he).trans (le_max_left _ _)
  · by_cases hf : IsFull m j
    · exact (full_lt_scaled_record hfree hblocked hrecord hp hq hpq (by omega) hj hf).le.trans
        (le_max_right _ _)
    · have hproper : IsProper m j := ⟨⟨p, hp, hpj⟩, hf⟩
      have ht : term j ≤ term k := by
        rcases hj.lt_or_eq with h | rfl
        · exact (hrecord.2 j h hproper).le
        · exact le_rfl
      have hm := Nat.le_mul_of_pos_left (term k) (Nat.prime_of_mem_primeFactors hp).pos
      exact ht.trans (hm.trans (le_max_right _ _))

/-- A polynomial cap on all values through a proper record. The early prefix
only enters through a constant and can later be absorbed into the record height. -/
theorem record_prefix_polynomial :
    ∃ C : ℕ, ∀ m start k p q : ℕ, 1 ≤ k →
      ¬ IsCovered m start → (∀ i, start ≤ i → ¬ Local i m) →
      ProperRecord m k → primeSupport m p → primeSupport m q → p ≠ q →
      prefixHeight (k + 1) ≤
        C + ((p + 5) * max 6 (max p (max (prefixHeight (start + 2)) (p * term k)))) ^ 4 := by
  obtain ⟨C, hC⟩ := prefixHeight_polynomial
  refine ⟨C, ?_⟩
  intro m start k p q hk hfree hb hr hp hq hpq
  let U := max 6 (max p (max (prefixHeight (start + 2)) (p * term k)))
  have hpU : p ≤ U := (le_max_left _ _).trans (le_max_right _ _)
  have h6 : 6 ≤ U := le_max_left _ _
  apply hC (k + 1) p U (by omega) (Nat.prime_of_mem_primeFactors hp) hpU h6
  intro j hj hjp
  exact (record_prime_cap hfree hb hr hp hq hpq j (by omega) hjp).trans
    ((le_max_right _ _).trans (le_max_right _ _))


end A360519RecordPrefix

/-! Absorb fixed constants and bound the actual sieve moduli by fixed powers. -/

namespace A360519RecordScales

open A360519EpisodeAdapter A360519EpisodeHeights A360519EpisodePrimeFront
open A360519RecordPrefix

theorem prefixHeight_at_record :
    ∃ C : ℕ, ∀ m start k p q : ℕ, 1 ≤ k →
      ¬ IsCovered m start → (∀ i, start ≤ i → ¬ Local i m) →
      ProperRecord m k → primeSupport m p → primeSupport m q → p ≠ q →
      6 ≤ p * term k → p ≤ p * term k → prefixHeight (start + 2) ≤ p * term k →
      C + (p + 5) ^ 4 ≤ p * term k →
      prefixHeight (k + 1) ≤ (p * term k) ^ 5 := by
  obtain ⟨C, hC⟩ := record_prefix_polynomial
  refine ⟨C, ?_⟩
  intro m start k p q hk hfree hblocked hrecord hp hq hpq h6 hpX hstart hlarge
  let X := p * term k
  have h := hC m start k p q hk hfree hblocked hrecord hp hq hpq
  rw [max_eq_right hstart, max_eq_right hpX, max_eq_right h6] at h
  change prefixHeight (k + 1) ≤ C + ((p + 5) * X) ^ 4 at h
  have hx : 1 ≤ X := by dsimp [X]; omega
  have hpow : 1 ≤ X ^ 4 := Nat.pow_pos (by omega)
  calc
    _ ≤ C + ((p + 5) * X) ^ 4 := h
    _ ≤ (C + (p + 5) ^ 4) * X ^ 4 := by
      rw [mul_pow, add_mul]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by omega)) _
    _ ≤ X ^ 5 := by
      rw [show X ^ 5 = X * X ^ 4 from pow_succ' X 4]
      exact Nat.mul_le_mul_right _ hlarge

theorem record_modulus_le {m n X : ℕ} (hm : m ≤ X)
    (hprefix : prefixHeight (n + 3) ≤ X ^ 5) :
    term n * term (n + 1) * m ≤ X ^ 11 := by
  have hn := (term_le_prefixHeight (k := n + 3) (j := n) (by omega)).trans hprefix
  have hn' := (term_le_prefixHeight (k := n + 3) (j := n + 1) (by omega)).trans hprefix
  calc
    _ ≤ X ^ 5 * X ^ 5 * X := Nat.mul_le_mul (Nat.mul_le_mul hn hn') hm
    _ = X ^ 11 := by rw [← pow_add, ← pow_succ]

theorem forbidden_modulus_le {n v X : ℕ} (hprev : term n ≤ X ^ 5) (hv : v ≤ X) :
    term n * v ≤ X ^ 6 :=
  (Nat.mul_le_mul hprev hv).trans_eq (pow_succ X 5).symm

theorem cutoff_division_lower {H p : ℕ} (hp : 0 < p) (hH : p + 1 ≤ H) :
    H ≤ 2 * (p * ((H - 1) / p)) := by
  let M := (H - 1) / p
  have hM : 1 ≤ M := Nat.div_pos (by omega) hp
  have hf := Nat.lt_mul_div_succ (H - 1) hp
  change H - 1 < p * (M + 1) at hf
  have hpM := Nat.le_mul_of_pos_right p (show 0 < M by omega)
  rw [Nat.mul_add, Nat.mul_one] at hf
  change H ≤ 2 * (p * M)
  omega


end A360519RecordScales

/-! Reciprocal primes on real intervals for the A360519 suitability sieve. -/

namespace A360519ReciprocalPrimes

open Filter Finset MeasureTheory

noncomputable section

/-- The number of primes no greater than the real cutoff. -/
def primeCount (t : ℝ) : ℝ := (Nat.primeCounting ⌊t⌋₊ : ℝ)

/-- The sum of reciprocal primes in the half-open real window `(a,b]`. -/
def reciprocalPrimeWindow (a b : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (p : ℝ)⁻¹

private def primeIndicator (n : ℕ) : ℝ :=
  if n.Prime then 1 else 0

private theorem prefix_indicator (t : ℝ) :
    (∑ n ∈ Finset.Icc 0 ⌊t⌋₊, primeIndicator n) = primeCount t := by
  calc
    (∑ n ∈ Finset.Icc 0 ⌊t⌋₊, primeIndicator n) =
        ∑ n ∈ (Finset.Icc 0 ⌊t⌋₊).filter Nat.Prime, (1 : ℝ) := by
      simp only [Finset.sum_filter, primeIndicator]
    _ = primeCount t := by
      rw [← Nat.primesLE_eq_filter_Icc_zero]
      simp [primeCount]

private theorem window_indicator (a b : ℝ) :
    reciprocalPrimeWindow a b =
      ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (n : ℝ)⁻¹ * primeIndicator n := by
  rw [reciprocalPrimeWindow, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hp : n.Prime <;> simp [primeIndicator, hp]

private theorem continuousOn_inv_sq {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Icc a b) := by
  intro t ht
  have ht0 : t ≠ 0 := ne_of_gt (ha.trans_le ht.1)
  exact ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 ht0)).continuousWithinAt

/-- Abel summation with weight `1/t`, including the exact prime-rank boundary terms. -/
theorem reciprocalPrimeWindow_eq_integral {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    reciprocalPrimeWindow a b =
      primeCount b / b - primeCount a / a + ∫ t in a..b, (t ^ 2)⁻¹ * primeCount t := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hdiff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ (fun u : ℝ => u⁻¹) t := by
    intro t ht
    exact (hasDerivAt_inv (ne_of_gt (ha0.trans_le ht.1))).differentiableAt
  have hint : IntegrableOn (deriv (fun t : ℝ => t⁻¹)) (Set.Icc a b) := by
    rw [deriv_inv']
    exact (continuousOn_inv_sq ha0).neg.integrableOn_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul primeIndicator ha0.le hab hdiff hint
  simp_rw [prefix_indicator, deriv_inv, neg_mul] at habel
  rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_neg] at habel
  rw [window_indicator, habel]
  simp only [div_eq_mul_inv, sub_neg_eq_add]
  ring

private theorem integral_weight_integrable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => (t ^ 2)⁻¹ * primeCount t) volume a b := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
  simpa only [prefix_indicator] using
    integrableOn_mul_sum_Icc primeIndicator (m := 0) ha.le
      (continuousOn_inv_sq (b := b) ha).integrableOn_Icc

private theorem integral_comparison_integrable {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) (k : ℝ) :
    IntervalIntegrable (fun t : ℝ => k * (t⁻¹ / Real.log t)) volume a b := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
  apply ContinuousOn.integrableOn_Icc
  intro t ht
  have ht1 : 1 < t := ha.trans_le ht.1
  have ht0 : t ≠ 0 := ne_of_gt (zero_lt_one.trans ht1)
  have htLog : Real.log t ≠ 0 := ne_of_gt (Real.log_pos ht1)
  exact (continuousAt_const.mul
    ((continuousAt_id.inv₀ ht0).div (Real.continuousAt_log ht0) htLog)).continuousWithinAt

private theorem primeCount_lower {t : ℝ} (ht : 22 ≤ t) :
    (1 / 4 : ℝ) * t / Real.log t ≤ primeCount t := by
  have ht1 : 1 < t := by linarith
  have hlog2Lo : (1 / 2 : ℝ) ≤ Real.log 2 := by
    convert Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2) using 1
    norm_num
  have hlog2Hi : Real.log 2 ≤ 1 := by
    convert Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) using 1
    norm_num
  have hlog8 : Real.log 8 ≤ 3 := by
    have h8 : (8 : ℝ) = 2 ^ (3 : ℕ) := by norm_num
    rw [h8, Real.log_pow]
    norm_num
    linarith only [hlog2Hi]
  have hquot : 0 < (t + 2) / 8 := by linarith
  have hlog : Real.log (t + 2) ≤ 3 + (t + 2) / 8 - 1 := by
    calc
      Real.log (t + 2) = Real.log 8 + Real.log ((t + 2) / 8) := by
        rw [← Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) hquot.ne']
        congr 1
        ring
      _ ≤ _ := by linarith only [hlog8, Real.log_le_sub_one_of_pos hquot]
  have hmul := mul_le_mul_of_nonneg_left hlog2Lo (show 0 ≤ t - 1 by linarith)
  calc
    (1 / 4 : ℝ) * t / Real.log t ≤ ((t - 1) * Real.log 2 - Real.log (t + 2)) / Real.log t :=
      div_le_div_of_nonneg_right (by linarith only [hmul, hlog, ht]) (Real.log_pos ht1).le
    _ ≤ primeCount t := Chebyshev.pi_ge' ht1

private theorem eventually_primeCount_upper :
    ∀ᶠ t : ℝ in atTop, primeCount t ≤ (3 / 2 : ℝ) * t / Real.log t := by
  have hlog4 : Real.log 4 < (3 / 2 : ℝ) := by
    rw [Real.log_four_eq]
    linarith only [Real.log_two_lt_d9]
  have hcoef : Real.log 4 + ((3 / 2 : ℝ) - Real.log 4) = 3 / 2 := by ring
  filter_upwards [Chebyshev.eventually_primeCounting_le (sub_pos.mpr hlog4)] with t ht
  simpa only [primeCount, hcoef] using ht

private theorem primeCount_boundary {t : ℝ} (ht : 0 < t) (hlog : 1 ≤ Real.log t)
    (hprime : primeCount t ≤ (3 / 2 : ℝ) * t / Real.log t) :
    0 ≤ primeCount t / t ∧ primeCount t / t ≤ 3 / 2 := by
  have hlog0 : 0 < Real.log t := zero_lt_one.trans_le hlog
  refine ⟨div_nonneg (Nat.cast_nonneg _) ht.le, ?_⟩
  calc
    primeCount t / t ≤ ((3 / 2 : ℝ) * t / Real.log t) / t :=
      div_le_div_of_nonneg_right hprime ht.le
    _ = (3 / 2 : ℝ) / Real.log t := by field_simp [ht.ne', hlog0.ne']
    _ ≤ 3 / 2 := (div_le_iff₀ hlog0).mpr (by linarith only [hlog])

/-- For all sufficiently large left endpoints, the reciprocal sum is bounded on
both sides by fixed multiples of the log-log increment, with fixed additive errors. -/
theorem eventually_reciprocalPrimeWindow_bounds :
    ∀ᶠ a : ℝ in atTop, ∀ b : ℝ, a ≤ b →
      (1 / 4 : ℝ) * (Real.log (Real.log b) - Real.log (Real.log a)) - 3 / 2 ≤
          reciprocalPrimeWindow a b ∧
        reciprocalPrimeWindow a b ≤
          (3 / 2 : ℝ) * (Real.log (Real.log b) - Real.log (Real.log a)) + 3 / 2 := by
  obtain ⟨A, hA⟩ := eventually_atTop.mp eventually_primeCount_upper
  filter_upwards [eventually_ge_atTop (22 : ℝ), eventually_ge_atTop (Real.exp 1),
    eventually_ge_atTop A] with a ha22 haExp haA
  intro b hab
  have ha : 1 < a := by linarith
  have hb : 1 < b := ha.trans_le hab
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hb0 : 0 < b := ha0.trans_le hab
  have hLogA : 1 ≤ Real.log a := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) haExp
  have hLogB : 1 ≤ Real.log b := hLogA.trans (Real.log_le_log ha0 hab)
  have hPoint (t : ℝ) (ht : t ∈ Set.Icc a b) :
      (1 / 4 : ℝ) * (t⁻¹ / Real.log t) ≤ (t ^ 2)⁻¹ * primeCount t ∧
        (t ^ 2)⁻¹ * primeCount t ≤ (3 / 2 : ℝ) * (t⁻¹ / Real.log t) := by
    have ht1 := ha.trans_le ht.1
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have hlogt := Real.log_pos ht1
    have hscale (k : ℝ) : (t ^ 2)⁻¹ * (k * t / Real.log t) = k * (t⁻¹ / Real.log t) := by
      field_simp [ht0.ne', hlogt.ne']
    have hw : 0 ≤ (t ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg t)
    constructor
    · rw [← hscale]
      exact mul_le_mul_of_nonneg_left (primeCount_lower (ha22.trans ht.1)) hw
    · rw [← hscale]
      exact mul_le_mul_of_nonneg_left (hA t (haA.trans ht.1)) hw
  have hInt := integral_weight_integrable ha0 hab
  have hlo := intervalIntegral.integral_mono_on hab
    (integral_comparison_integrable ha hab (1 / 4)) hInt (fun t ht => (hPoint t ht).1)
  have hhi := intervalIntegral.integral_mono_on hab
    hInt (integral_comparison_integrable ha hab (3 / 2)) (fun t ht => (hPoint t ht).2)
  rw [intervalIntegral.integral_const_mul, integral_inv_div_log ha hb] at hlo hhi
  obtain ⟨hA0, hA1⟩ := primeCount_boundary ha0 hLogA (hA a haA)
  obtain ⟨hB0, hB1⟩ := primeCount_boundary hb0 hLogB (hA b (haA.trans hab))
  rw [reciprocalPrimeWindow_eq_integral ha hab]
  exact ⟨by linarith only [hlo, hA1, hB0], by linarith only [hhi, hA0, hB1]⟩


end

end A360519ReciprocalPrimes

/-! A uniform coprime density bound for polynomial moduli in A360519. -/

namespace A360519Density

open Finset Filter
open A360519ReciprocalPrimes

noncomputable section

/-- The real reciprocal sum of a finite set of natural moduli. -/
def reciprocalSum (s : Finset ℕ) : ℝ := ∑ q ∈ s, (q : ℝ)⁻¹

/-- The real product of the individual coprime densities. -/
def density (s : Finset ℕ) : ℝ := ∏ q ∈ s, (1 - (q : ℝ)⁻¹)

private def logCorrection (q : ℕ) : ℝ := ((q : ℝ) - 1)⁻¹ - (q : ℝ)⁻¹

private theorem factor_pos {q : ℕ} (hq : 2 ≤ q) : 0 < 1 - (q : ℝ)⁻¹ := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hq')

private theorem log_factor_le {q : ℕ} (hq : 2 ≤ q) :
    -Real.log (1 - (q : ℝ)⁻¹) ≤ (q : ℝ)⁻¹ + logCorrection q := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hpos : (0 : ℝ) < q := zero_lt_one.trans hq'
  have hsub : 0 < (q : ℝ) - 1 := sub_pos.mpr hq'
  have hdiv : 1 - (q : ℝ)⁻¹ = ((q : ℝ) - 1) / q := by
    rw [sub_div, div_self hpos.ne', one_div]
  have he : (1 - (q : ℝ)⁻¹)⁻¹ - 1 = ((q : ℝ) - 1)⁻¹ := by
    rw [hdiv, inv_div]
    calc
      (q : ℝ) / ((q : ℝ) - 1) - 1 =
          (q : ℝ) / ((q : ℝ) - 1) - ((q : ℝ) - 1) / ((q : ℝ) - 1) := by
        rw [div_self hsub.ne']
      _ = _ := by
        have hnum : (q : ℝ) - ((q : ℝ) - 1) = 1 := by ring
        rw [← sub_div, hnum, one_div]
  have hlog := Real.one_sub_inv_le_log_of_pos (factor_pos hq)
  unfold logCorrection
  linarith only [hlog, he]

private theorem logCorrection_nonneg {q : ℕ} (hq : 2 ≤ q) : 0 ≤ logCorrection q := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  refine sub_nonneg.mpr ((inv_le_inv₀ (zero_lt_one.trans hq') (sub_pos.mpr hq')).mpr ?_)
  exact sub_le_self _ zero_le_one

private theorem sum_logCorrection_interval (M : ℕ) :
    (∑ q ∈ Finset.Ico 2 (2 + M), logCorrection q) = 1 - ((M : ℝ) + 1)⁻¹ := by
  rw [Finset.sum_Ico_eq_sum_range, show 2 + M - 2 = M by omega]
  have hshift (n : ℕ) :
      logCorrection (2 + n) = ((n : ℝ) + 1)⁻¹ - (((n + 1 : ℕ) : ℝ) + 1)⁻¹ := by
    simp only [logCorrection, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    have hlo : (2 : ℝ) + (n : ℝ) - 1 = (n : ℝ) + 1 := by ring
    have hhi : (2 : ℝ) + (n : ℝ) = (n : ℝ) + 1 + 1 := by ring
    rw [hlo, hhi]
  simp_rw [hshift]
  rw [Finset.sum_range_sub' (fun n : ℕ => ((n : ℝ) + 1)⁻¹)]
  norm_num

private theorem sum_logCorrection_le (s : Finset ℕ) (hs : ∀ q ∈ s, 2 ≤ q) :
    (∑ q ∈ s, logCorrection q) ≤ 1 := by
  let M := s.sup id
  have hsub : s ⊆ Finset.Ico 2 (2 + M) := by
    intro q hq
    have hqM : q ≤ M := Finset.le_sup (f := id) hq
    exact Finset.mem_Ico.mpr ⟨hs q hq, by omega⟩
  calc
    (∑ q ∈ s, logCorrection q) ≤ ∑ q ∈ Finset.Ico 2 (2 + M), logCorrection q :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun _ hq _ => logCorrection_nonneg (Finset.mem_Ico.mp hq).1)
    _ = 1 - ((M : ℝ) + 1)⁻¹ := sum_logCorrection_interval M
    _ ≤ 1 := sub_le_self _ (inv_nonneg.mpr (add_nonneg (Nat.cast_nonneg _) zero_le_one))

/-- The logarithmic correction to the reciprocal sum is at most one, uniformly
over all finite sets of integer moduli at least two. -/
theorem density_from_reciprocal (s : Finset ℕ) (hs : ∀ q ∈ s, 2 ≤ q) :
    Real.exp (-(reciprocalSum s + 1)) ≤ density s := by
  have hpos : 0 < density s := Finset.prod_pos (fun q hq => factor_pos (hs q hq))
  have hlog : Real.log (density s) = ∑ q ∈ s, Real.log (1 - (q : ℝ)⁻¹) :=
    Real.log_prod (fun q hq => (factor_pos (hs q hq)).ne')
  have hterm := Finset.sum_le_sum (s := s) (fun q hq => log_factor_le (hs q hq))
  rw [Finset.sum_neg_distrib, Finset.sum_add_distrib] at hterm
  have herr := sum_logCorrection_le s hs
  calc
    Real.exp (-(reciprocalSum s + 1)) ≤ Real.exp (Real.log (density s)) := by
      apply Real.exp_le_exp.mpr
      rw [hlog, reciprocalSum]
      linarith only [hterm, herr]
    _ = density s := Real.exp_log hpos

private theorem reciprocalSum_prefix_add_window {a b : ℝ} (hab : a ≤ b) :
    reciprocalSum (Nat.primesLE ⌊b⌋₊) =
      reciprocalSum (Nat.primesLE ⌊a⌋₊) + reciprocalPrimeWindow a b := by
  have hDiff : Nat.primesLE ⌊b⌋₊ \ Nat.primesLE ⌊a⌋₊ =
      (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
    ext q
    simp only [Finset.mem_sdiff, Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hqb, hprime⟩, hqa⟩
      exact ⟨⟨lt_of_not_ge (fun h => hqa ⟨h, hprime⟩), hqb⟩, hprime⟩
    · rintro ⟨⟨hqa, hqb⟩, hprime⟩
      exact ⟨⟨hqb, hprime⟩, fun h => hqa.not_ge h.1⟩
  have h := Finset.sum_sdiff (f := fun q : ℕ => (q : ℝ)⁻¹)
    (Nat.primesLE_mono (Nat.floor_mono hab))
  rw [hDiff] at h
  simpa only [reciprocalSum, reciprocalPrimeWindow, add_comm] using h.symm

/-- The upper reciprocal-prime estimate with one fixed additive constant. -/
theorem eventually_reciprocalSum_prefix_le :
    ∃ C : ℝ, ∀ᶠ y : ℝ in atTop,
      reciprocalSum (Nat.primesLE ⌊y⌋₊) ≤ C + (3 / 2 : ℝ) * Real.log (Real.log y) := by
  obtain ⟨A, hA⟩ := eventually_atTop.mp eventually_reciprocalPrimeWindow_bounds
  refine ⟨reciprocalSum (Nat.primesLE ⌊A⌋₊) + 3 / 2 -
    (3 / 2 : ℝ) * Real.log (Real.log A), ?_⟩
  filter_upwards [eventually_ge_atTop A] with y hy
  have hWin := (hA A le_rfl y hy).2
  rw [reciprocalSum_prefix_add_window hy]
  linarith only [hWin]

/-- The reciprocal sum of the distinct prime factors of a polynomial modulus, using
the prefix estimate at `log X`. The large factors contribute at most `B`. -/
theorem reciprocalSum_primeFactors_le {X B C : ℝ} {D : ℕ}
    (hX : 0 < X) (hy : 0 < Real.log X) (hL : 1 ≤ Real.log (Real.log X))
    (hD : 0 < D) (hcap : (D : ℝ) ≤ X ^ B)
    (hprefix : reciprocalSum (Nat.primesLE ⌊Real.log X⌋₊) ≤
      C + (3 / 2 : ℝ) * Real.log (Real.log (Real.log X))) :
    reciprocalSum D.primeFactors ≤ C + B + (3 / 2 : ℝ) * Real.log (Real.log (Real.log X)) := by
  let y := Real.log X
  let L := Real.log y
  let large := D.primeFactors.filter (fun q : ℕ => y < (q : ℝ))
  let small := D.primeFactors.filter (fun q : ℕ => ¬y < (q : ℝ))
  have hlarge : large ⊆ D.primeFactors := Finset.filter_subset _ _
  have hlarge' (q : ℕ) (hq : q ∈ large) : y < (q : ℝ) := (Finset.mem_filter.mp hq).2
  have hpositive (q : ℕ) (hq : q ∈ large) : 0 < q :=
    (Nat.prime_of_mem_primeFactors (hlarge hq)).pos
  have hprodDvd : (∏ q ∈ large, q) ∣ D :=
    (Finset.prod_dvd_prod_of_subset large D.primeFactors id hlarge).trans
      (Nat.prod_primeFactors_dvd D)
  have hprodPos : 0 < (∏ q ∈ large, q) := Finset.prod_pos hpositive
  have hprodLe : (∏ q ∈ large, q) ≤ D := Nat.le_of_dvd hD hprodDvd
  have hlogD : Real.log (D : ℝ) ≤ B * y := by
    have hD' : (0 : ℝ) < D := by exact_mod_cast hD
    have h := Real.log_le_log hD' hcap
    rwa [Real.log_rpow hX] at h
  have hlogs : (large.card : ℝ) * L ≤ Real.log (D : ℝ) := by
    calc
      (large.card : ℝ) * L = ∑ q ∈ large, L := by simp [nsmul_eq_mul]
      _ ≤ ∑ q ∈ large, Real.log (q : ℝ) :=
        Finset.sum_le_sum (fun q hq => Real.log_le_log hy (hlarge' q hq).le)
      _ = Real.log ((∏ q ∈ large, q : ℕ) : ℝ) := by
        rw [Nat.cast_prod]
        exact (Real.log_prod
          (fun q hq => by exact_mod_cast (Nat.ne_of_gt (hpositive q hq)))).symm
      _ ≤ Real.log (D : ℝ) :=
        Real.log_le_log (by exact_mod_cast hprodPos) (by exact_mod_cast hprodLe)
  have hcard : (large.card : ℝ) ≤ B * y := by
    change 1 ≤ L at hL
    calc
      (large.card : ℝ) = (large.card : ℝ) * 1 := (mul_one _).symm
      _ ≤ (large.card : ℝ) * L := mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg _)
      _ ≤ B * y := hlogs.trans hlogD
  have htail : reciprocalSum large ≤ B := by
    calc
      reciprocalSum large ≤ ∑ q ∈ large, y⁻¹ :=
        Finset.sum_le_sum (fun q hq =>
          (inv_le_inv₀ (hy.trans (hlarge' q hq)) hy).mpr (hlarge' q hq).le)
      _ = (large.card : ℝ) / y := by simp [nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ B := (div_le_iff₀ hy).mpr hcard
  have hsmall : small ⊆ Nat.primesLE ⌊y⌋₊ := by
    intro q hq
    obtain ⟨hqD, hqy⟩ := Finset.mem_filter.mp hq
    exact Nat.mem_primesLE.mpr
      ⟨(Nat.le_floor_iff hy.le).mpr (le_of_not_gt hqy), Nat.prime_of_mem_primeFactors hqD⟩
  have hsmallSum : reciprocalSum small ≤ reciprocalSum (Nat.primesLE ⌊y⌋₊) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsmall
      (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
  have hsplit : reciprocalSum large + reciprocalSum small = reciprocalSum D.primeFactors :=
    Finset.sum_filter_add_sum_filter_not D.primeFactors (fun q : ℕ => y < (q : ℝ))
      (fun q : ℕ => (q : ℝ)⁻¹)
  change reciprocalSum (Nat.primesLE ⌊y⌋₊) ≤ C + (3 / 2 : ℝ) * Real.log L at hprefix
  change reciprocalSum D.primeFactors ≤ C + B + (3 / 2 : ℝ) * Real.log L
  linarith only [hsplit, hsmallSum, hprefix, htail]

/-- The pointwise coprime density bound for `D ≤ X^B` from the reciprocal-prime
prefix estimate. The hypotheses make the thresholds explicit. -/
theorem density_lower_of_prefix {X B C : ℝ} {D : ℕ}
    (hX : 0 < X) (hy : 0 < Real.log X) (hL : 1 ≤ Real.log (Real.log X))
    (hD : 0 < D) (hcap : (D : ℝ) ≤ X ^ B)
    (hprefix : reciprocalSum (Nat.primesLE ⌊Real.log X⌋₊) ≤
      C + (3 / 2 : ℝ) * Real.log (Real.log (Real.log X))) :
    Real.exp (-(C + B + 1)) * (Real.log (Real.log X)) ^ (-(3 / 2) : ℝ) ≤
      density D.primeFactors := by
  have hRec := reciprocalSum_primeFactors_le hX hy hL hD hcap hprefix
  have hLpos : 0 < Real.log (Real.log X) := zero_lt_one.trans_le hL
  have hs (q : ℕ) (hq : q ∈ D.primeFactors) : 2 ≤ q :=
    (Nat.prime_of_mem_primeFactors hq).two_le
  rw [Real.rpow_def_of_pos hLpos, ← Real.exp_add]
  exact (Real.exp_le_exp.mpr (by linarith only [hRec])).trans
    (density_from_reciprocal D.primeFactors hs)

/-- For each fixed `B`, eventually all positive moduli at most `X^B` have
coprime density at least a fixed positive multiple of `(log log X)^(-3/2)`. -/
theorem eventually_density_lower (B : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, ∀ D : ℕ, 0 < D → (D : ℝ) ≤ X ^ B →
      c * (Real.log (Real.log X)) ^ (-(3 / 2) : ℝ) ≤ density D.primeFactors := by
  obtain ⟨C, hprefix⟩ := eventually_reciprocalSum_prefix_le
  refine ⟨Real.exp (-(C + B + 1)), Real.exp_pos _, ?_⟩
  have hLogLog := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [eventually_ge_atTop (2 : ℝ), hLogLog.eventually (eventually_ge_atTop (1 : ℝ)),
    Real.tendsto_log_atTop.eventually hprefix] with X hX hL hsum
  intro D hD hcap
  have hX1 : 1 < X := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) hX
  exact density_lower_of_prefix (zero_lt_one.trans hX1) (Real.log_pos hX1) hL hD hcap hsum


end

end A360519Density

/-! Convert the finite proper-record sieve to a quantitative lower bound. -/

namespace A360519RecordDensity

open A360519EpisodeAdapter A360519RecordSieve A360519RecordScales

theorem density_cast (s : Finset ℕ) :
    (A360519CoprimeSieve.density s : ℝ) = A360519Density.density s := by
  simp only [A360519CoprimeSieve.density, A360519Density.density,
    Rat.cast_prod, Rat.cast_sub, Rat.cast_one, Rat.cast_inv, Rat.cast_natCast]

theorem exists_floor_error_majorant :
    ∃ C : ℝ, 0 < C ∧ ∀ X D : ℕ, 1 ≤ X → 0 < D → D ≤ X ^ 11 →
      (2 : ℝ) ^ D.primeFactors.card ≤ C * Real.sqrt (X : ℝ) := by
  let A : ℕ := (2 ^ 22) ^ (2 ^ 22)
  let C : ℝ := (A : ℝ) + 1
  have hC : 1 ≤ C := by dsimp [C]; linarith [Nat.cast_nonneg (α := ℝ) A]
  refine ⟨C, zero_lt_one.trans_le hC, ?_⟩
  intro X D _hX hD hcap
  have hpow := A360519ModulusGrowth.floor_error_pow_le hD 22
  change (2 ^ D.primeFactors.card) ^ 22 ≤ A * D at hpow
  have hrat : ((2 : ℝ) ^ D.primeFactors.card) ^ 22 ≤ (A : ℝ) * (X : ℝ) ^ 11 :=
    by exact_mod_cast hpow.trans (Nat.mul_le_mul_left A hcap)
  have hA : (A : ℝ) ≤ C ^ 22 := by
    have hAC : (A : ℝ) ≤ C := by dsimp [C]; linarith
    exact hAC.trans (le_self_pow₀ hC (by decide : (22 : ℕ) ≠ 0))
  have hsqrt : (Real.sqrt (X : ℝ)) ^ 22 = (X : ℝ) ^ 11 := by
    rw [show (22 : ℕ) = 2 * 11 by decide, pow_mul, Real.sq_sqrt (Nat.cast_nonneg X)]
  apply le_of_pow_le_pow_left₀ (n := 22) (by decide) (by positivity)
  rw [mul_pow, hsqrt]
  exact hrat.trans (mul_le_mul_of_nonneg_right hA (by positivity))

/-- In the finite sieve inequality, once the floor error is at most half of
the main lower contribution, at least a quarter of the height-scaled
density survives. -/
theorem record_count_ge {m start n p q X : ℕ} {ρ : ℝ}
    (hfree : ¬ IsCovered m start) (hblocked : ∀ i, start ≤ i → ¬ Local i m)
    (hstart : start ≤ n) (hproper : IsProper m (n + 2))
    (hp : primeSupport m p) (hq : primeSupport m q) (hpq : p ≠ q)
    (hX : X = p * term (n + 2)) (hH : p + 1 ≤ term (n + 2)) (hρ : 0 ≤ ρ)
    (hD : ρ ≤ A360519Density.density (term n * term (n + 1) * m).primeFactors)
    (herror : (2 : ℝ) ^ (term n * term (n + 1) * m).primeFactors.card ≤
      ρ * (X : ℝ) / (4 * (p : ℝ) ^ 2)) :
    ρ * (X : ℝ) / (4 * (p : ℝ) ^ 2) ≤ (priorProperIndices m (n + 2)).card := by
  let H := term (n + 2)
  let M := (H - 1) / p
  let D := term n * term (n + 1) * m
  have hp0 := (Nat.prime_of_mem_primeFactors hp).pos
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
  have hM : X ≤ 2 * (p ^ 2 * M) := by
    have h := Nat.mul_le_mul_left p (cutoff_division_lower hp0 hH)
    change p * H ≤ p * (2 * (p * M)) at h
    rw [hX, pow_two]
    simpa only [show p * (2 * (p * M)) = 2 * (p * p * M) by ac_rfl] using h
  have hMR : (X : ℝ) / (2 * (p : ℝ) ^ 2) ≤ (M : ℝ) := by
    apply (div_le_iff₀ (by positivity)).mpr
    have h' : (X : ℝ) ≤ 2 * ((p : ℝ) ^ 2 * (M : ℝ)) := by exact_mod_cast hM
    rwa [show (M : ℝ) * (2 * (p : ℝ) ^ 2) = 2 * ((p : ℝ) ^ 2 * M) by ring]
  have hmain : ρ * (X : ℝ) / (2 * (p : ℝ) ^ 2) ≤
      (M : ℝ) * A360519Density.density D.primeFactors := by
    rw [mul_div_assoc]
    calc
      _ ≤ ρ * (M : ℝ) := mul_le_mul_of_nonneg_left hMR hρ
      _ ≤ _ := by rw [mul_comm ρ]; exact mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _)
  have hcountQ : (M : ℚ) * A360519CoprimeSieve.density D.primeFactors -
      2 ^ D.primeFactors.card ≤ ((priorProperIndices m (n + 2)).card : ℚ) :=
    count_record_modulus hfree hblocked hstart hproper hp hq hpq
  have hcount : (M : ℝ) * (A360519CoprimeSieve.density D.primeFactors : ℝ) -
      (2 : ℝ) ^ D.primeFactors.card ≤ ((priorProperIndices m (n + 2)).card : ℝ) := by
    exact_mod_cast hcountQ
  rw [density_cast] at hcount
  change (2 : ℝ) ^ D.primeFactors.card ≤ _ at herror
  have heq : ρ * (X : ℝ) / (2 * (p : ℝ) ^ 2) =
      2 * (ρ * (X : ℝ) / (4 * (p : ℝ) ^ 2)) := by
    field_simp [hpR.ne']
    ring
  linarith only [hmain, hcount, herror, heq]


end A360519RecordDensity

/-! An absolute exclusion bound at scale `X/L²` is eventually smaller than
one percent of a lower full-row bound at scale `X/L^(3/2)`. -/

namespace A360519RelativeCounts

open Filter

theorem hundred_mul_bad_le_full {a C X L F bad : ℝ} (hX : 0 ≤ X) (hL : 0 < L)
    (hsize : 100 * C ≤ a * Real.sqrt L)
    (hF : a * X / L ^ (3 / 2 : ℝ) ≤ F) (hbad : bad ≤ C * X / L ^ 2) : 100 * bad ≤ F := by
  have hsplit : L ^ (3 / 2 : ℝ) = L * Real.sqrt L := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hL,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hratio : (100 * C) * X / L ^ 2 ≤ a * X / L ^ (3 / 2 : ℝ) := by
    apply (div_le_div_iff₀ (pow_pos hL 2) (Real.rpow_pos_of_pos hL _)).mpr
    calc
      _ = (100 * C) * (X * (L * Real.sqrt L)) := by rw [hsplit]; ring
      _ ≤ (a * Real.sqrt L) * (X * (L * Real.sqrt L)) :=
        mul_le_mul_of_nonneg_right hsize (mul_nonneg hX (mul_nonneg hL.le (Real.sqrt_nonneg _)))
      _ = (a * X * L) * (Real.sqrt L * Real.sqrt L) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hL.le, pow_two]; ring
  calc
    100 * bad ≤ 100 * (C * X / L ^ 2) := mul_le_mul_of_nonneg_left hbad (by norm_num)
    _ = (100 * C) * X / L ^ 2 := by ring
    _ ≤ _ := hratio.trans hF

theorem eventually_mul_loglog_sq_le_sqrt {M : ℝ} (hM : 0 < M) :
    ∀ᶠ X : ℝ in atTop, M * (Real.log (Real.log X)) ^ 2 ≤ Real.sqrt X := by
  have hsmall := Asymptotics.isLittleO_iff.mp
    (isLittleO_log_rpow_rpow_atTop (s := (1 / 2 : ℝ)) 2 (by norm_num)) (inv_pos.mpr hM)
  have hLogLog := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [hsmall, eventually_ge_atTop (2 : ℝ),
    hLogLog.eventually (eventually_ge_atTop (0 : ℝ))] with X hnorm hX hL
  have hlog0 : 0 < Real.log X := Real.log_pos (by linarith only [hX])
  have hLL : Real.log (Real.log X) ≤ Real.log X :=
    (Real.log_le_sub_one_of_pos hlog0).trans (sub_le_self _ zero_le_one)
  have hpower : (Real.log X) ^ (2 : ℕ) ≤ M⁻¹ * Real.sqrt X := by
    change ‖(Real.log X) ^ (2 : ℝ)‖ ≤ M⁻¹ * ‖X ^ (1 / 2 : ℝ)‖ at hnorm
    simpa only [Real.rpow_ofNat, ← Real.sqrt_eq_rpow, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg (Real.log X)), abs_of_nonneg (Real.sqrt_nonneg X)] using hnorm
  calc
    _ ≤ M * (Real.log X) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL hLL 2) hM.le
    _ ≤ M * (M⁻¹ * Real.sqrt X) := mul_le_mul_of_nonneg_left hpower hM.le
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul]

theorem eventually_full_lower_bound {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B) :
    ∀ᶠ X : ℝ in atTop, B ≤ a * X / (Real.log (Real.log X)) ^ (3 / 2 : ℝ) := by
  have hLogLog := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [eventually_mul_loglog_sq_le_sqrt zero_lt_one,
    hLogLog.eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_ge_atTop (1 : ℝ), eventually_ge_atTop ((B / a) ^ 2)] with X hsmall hL hX hsize
  let L := Real.log (Real.log X)
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  have hsqrt : 0 < Real.sqrt X := Real.sqrt_pos.mpr (zero_lt_one.trans_le hX)
  have hdenpos : 0 < L ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _
  have hden : L ^ (3 / 2 : ℝ) ≤ Real.sqrt X := by
    calc
      _ ≤ L ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      _ = L ^ (2 : ℕ) := Real.rpow_ofNat L 2
      _ ≤ _ := by simpa only [one_mul, L] using hsmall
  have hdivide : B / a ≤ Real.sqrt X := (Real.le_sqrt (div_nonneg hB ha.le) hX0).mpr hsize
  calc
    B ≤ a * Real.sqrt X := by simpa only [mul_comm] using (div_le_iff₀ ha).mp hdivide
    _ = a * X / Real.sqrt X := (eq_div_iff hsqrt.ne').mpr (by rw [mul_assoc, Real.mul_self_sqrt hX0])
    _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg ha.le hX0) hdenpos hden

/-- The quantitative deductions hold uniformly over any full and excluded counts
at a sufficiently large value of the height parameter. -/
theorem eventually_relative_count_bounds {a C B : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (hB : 0 ≤ B) :
    ∀ᶠ X : ℝ in atTop, ∀ F bad : ℝ,
      a * X / (Real.log (Real.log X)) ^ (3 / 2 : ℝ) ≤ F →
      bad ≤ C * X / (Real.log (Real.log X)) ^ 2 → B ≤ F ∧ 100 * bad ≤ F := by
  have hLogLog := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hpos := hLogLog.eventually (eventually_ge_atTop (1 : ℝ))
  have hlo := hLogLog.eventually (eventually_ge_atTop ((100 * C / a) ^ 2))
  filter_upwards [eventually_full_lower_bound ha hB, hpos, hlo,
    eventually_ge_atTop (0 : ℝ)] with X hFull hL hlarge hX
  intro F bad hF hbad
  change (1 : ℝ) ≤ Real.log (Real.log X) at hL
  change (100 * C / a) ^ 2 ≤ Real.log (Real.log X) at hlarge
  have hsqrt : 100 * C / a ≤ Real.sqrt (Real.log (Real.log X)) :=
    (Real.le_sqrt (div_nonneg (mul_nonneg (by norm_num) hC) ha.le)
      (zero_le_one.trans hL)).mpr hlarge
  have hsize : 100 * C ≤ a * Real.sqrt (Real.log (Real.log X)) :=
    ((div_le_iff₀ ha).mp hsqrt).trans_eq (mul_comm (Real.sqrt (Real.log (Real.log X))) a)
  exact ⟨hFull.trans hF, hundred_mul_bad_le_full hX (zero_lt_one.trans_le hL) hsize hF hbad⟩

theorem eventually_good_count_bounds (start : ℕ) {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C) :
    ∀ᶠ X : ℝ in atTop, ∀ F G : ℕ, G ≤ F →
      a * X / (Real.log (Real.log X)) ^ (3 / 2 : ℝ) ≤ (F : ℝ) →
      ((F - G : ℕ) : ℝ) ≤ C * X / (Real.log (Real.log X)) ^ 2 →
      100 * (start + 3) ≤ F ∧ (99 / 100 : ℚ) * (F : ℚ) ≤ (G : ℚ) := by
  filter_upwards [eventually_relative_count_bounds (B := ((100 * (start + 3) : ℕ) : ℝ))
    ha hC (Nat.cast_nonneg _)] with X hX
  intro F G hGF hF hbad
  obtain ⟨hcut, herr⟩ := hX (F : ℝ) ((F - G : ℕ) : ℝ) hF hbad
  constructor
  · exact_mod_cast hcut
  · have hen : 100 * (F - G) ≤ F := by exact_mod_cast herr
    have he : (100 : ℚ) * ((F - G : ℕ) : ℚ) ≤ (F : ℚ) := by exact_mod_cast hen
    have hsum : ((F - G : ℕ) : ℚ) + (G : ℚ) = (F : ℚ) := by
      exact_mod_cast Nat.sub_add_cancel hGF
    linarith only [he, hsum]


end A360519RelativeCounts

/-! The uniform lower bound on the actual full-row count at large proper records. -/

namespace A360519FullCount

open Filter
open A360519EpisodeAdapter A360519RecordSieve A360519EpisodeBalance A360519RecordDensity
open A360519RelativeCounts

theorem eventually_record_full_count {m start p q : ℕ}
    (hfree : ¬ IsCovered m start) (hblocked : ∀ i, start ≤ i → ¬ Local i m)
    (hp : primeSupport m p) (hq : primeSupport m q) (hpq : p ≠ q) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, start ≤ n →
      IsProper m (n + 2) → X = p * term (n + 2) → p + 1 ≤ term (n + 2) →
      term n * term (n + 1) * m ≤ X ^ 11 →
      b * (X : ℝ) / (Real.log (Real.log (X : ℝ))) ^ (3 / 2 : ℝ) ≤
        (priorFullRows m start (n + 2)).card := by
  obtain ⟨a, ha, hdensity⟩ := A360519Density.eventually_density_lower 11
  obtain ⟨Z, hZ, hfloor⟩ := exists_floor_error_majorant
  have hpR : (0 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  let d := 4 * (p : ℝ) ^ 2
  let b := a / d
  have hd : 0 < d := by dsimp [d]; positivity
  have hb : 0 < b := div_pos ha hd
  have hZA : 0 < Z / b := div_pos hZ hb
  refine ⟨b / 2, half_pos hb, ?_⟩
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hcut := eventually_full_lower_bound (a := b) (B := 2 * ((start + 3 : ℕ) : ℝ)) hb (by positivity)
  filter_upwards [hcast.eventually hdensity, hcast.eventually (eventually_mul_loglog_sq_le_sqrt hZA),
    hcast.eventually (hlog.eventually (eventually_ge_atTop (1 : ℝ))),
    eventually_ge_atTop (1 : ℕ), hcast.eventually hcut] with X hden hdom hL hX hcutX
  intro n hn hproper hXeq hH hDcap
  let D := term n * term (n + 1) * m
  let L := Real.log (Real.log (X : ℝ))
  let W := L ^ (3 / 2 : ℝ)
  have hm0 := (Nat.mem_primeFactors.mp hp).2.2
  have hD0 : 0 < D := Nat.pos_of_ne_zero (mul_ne_zero
    (mul_ne_zero (term_ne_zero n) (term_ne_zero (n + 1))) hm0)
  have hXP : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hW : 0 < W := Real.rpow_pos_of_pos hL0 _
  have hW2 : W ≤ L ^ (2 : ℕ) := by
    have h := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ L from hL)
      (by norm_num : (3 / 2 : ℝ) ≤ 2)
    simpa only [Real.rpow_ofNat] using h
  have hZA' : Z * W ≤ b * Real.sqrt (X : ℝ) := by
    have h := (mul_le_mul_of_nonneg_left hW2 hZA.le).trans hdom
    have h' := mul_le_mul_of_nonneg_right h hb.le
    rw [show (Z / b * W) * b = Z * W by field_simp [hb.ne']] at h'
    simpa only [mul_comm (Real.sqrt (X : ℝ))] using h'
  have herror : (2 : ℝ) ^ D.primeFactors.card ≤ b * (X : ℝ) / W := by
    refine (hfloor X D hX hD0 hDcap).trans ?_
    apply (le_div_iff₀ hW).mpr
    calc
      _ = (Z * W) * Real.sqrt (X : ℝ) := by ring
      _ ≤ (b * Real.sqrt (X : ℝ)) * Real.sqrt (X : ℝ) :=
        mul_le_mul_of_nonneg_right hZA' (Real.sqrt_nonneg _)
      _ = _ := by rw [mul_assoc, ← pow_two, Real.sq_sqrt hXP.le]
  have hdecD : (D : ℝ) ≤ (X : ℝ) ^ (11 : ℝ) := by
    rw [Real.rpow_ofNat]
    exact_mod_cast hDcap
  have hρ : a / W ≤ A360519Density.density D.primeFactors := by
    have h := hden D hD0 hdecD
    rwa [Real.rpow_neg hL0.le, ← div_eq_mul_inv] at h
  have hrewrite : (a / W) * (X : ℝ) / d = b * (X : ℝ) / W := by
    dsimp only [b]
    field_simp [hW.ne', hd.ne']
  have hP := record_count_ge hfree hblocked hn hproper hp hq hpq hXeq hH
    (div_nonneg ha.le hW.le) hρ (by rwa [← hrewrite] at herror)
  change (a / W) * (X : ℝ) / d ≤ _ at hP
  rw [hrewrite] at hP
  have hUpper := proper_le_full_add_cutoff (k := n + 2) hfree hblocked
  rw [priorProperValues_card] at hUpper
  have hUpperR : ((priorProperIndices m (n + 2)).card : ℝ) ≤
      ((priorFullRows m start (n + 2)).card : ℝ) + ((start + 3 : ℕ) : ℝ) := by
    exact_mod_cast hUpper
  change 2 * ((start + 3 : ℕ) : ℝ) ≤ b * (X : ℝ) / W at hcutX
  change (b / 2) * (X : ℝ) / W ≤ _
  rw [show (b / 2) * (X : ℝ) / W = (b * (X : ℝ) / W) / 2 by ring]
  linarith only [hP, hUpperR, hcutX]


end A360519FullCount

/-! The finite Bernoulli fourth moment and the sieve moment comparison for A360519. -/

namespace A360519FourthMoment

/-- The shifted moment of a sum of independent centered Bernoulli variables.
The list contains the success probabilities. -/
def shiftedMoment : List Rat → Rat → Nat → Rat
  | [], shift, degree => shift ^ degree
  | p :: ps, shift, degree =>
    (1 - p) * shiftedMoment ps (shift - p) degree +
      p * shiftedMoment ps (shift + 1 - p) degree

private def variance (p : Rat) : Rat := p * (1 - p)

private def secondMoment : List Rat → Rat
  | [] => 0
  | p :: ps => variance p + secondMoment ps

private def thirdMoment : List Rat → Rat
  | [] => 0
  | p :: ps => variance p * (1 - 2 * p) + thirdMoment ps

private def fourthMoment : List Rat → Rat
  | [] => 0
  | p :: ps =>
    fourthMoment ps + 6 * variance p * secondMoment ps +
      (variance p - 3 * variance p ^ 2)

private theorem shiftedMoment_four (ps : List Rat) (shift : Rat) :
    shiftedMoment ps shift 4 =
      shift ^ 4 + 6 * shift ^ 2 * secondMoment ps +
        4 * shift * thirdMoment ps + fourthMoment ps := by
  induction ps generalizing shift with
  | nil => simp [shiftedMoment, secondMoment, thirdMoment, fourthMoment]
  | cons p ps ih =>
    simp only [shiftedMoment, ih, secondMoment, thirdMoment, fourthMoment, variance]
    grind

private theorem secondMoment_bounds (ps : List Rat)
    (hp : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) :
    0 ≤ secondMoment ps ∧ secondMoment ps ≤ ps.sum := by
  induction ps with
  | nil => simp [secondMoment]
  | cons p ps ih =>
    have ⟨hp0, hp1⟩ := hp p (List.mem_cons_self ..)
    have ⟨hv0, hvsum⟩ := ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
    have hp' : 0 ≤ 1 - p := by grind
    have hv : 0 ≤ variance p := Rat.mul_nonneg hp0 hp'
    have hvp : variance p ≤ p := by
      have hs := Rat.mul_nonneg hp0 hp0
      unfold variance
      grind
    simp only [secondMoment, List.sum_cons]
    grind

private theorem fourthMoment_le (ps : List Rat)
    (hp : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) :
    fourthMoment ps ≤ ps.sum + 3 * ps.sum ^ 2 := by
  induction ps with
  | nil => simp [fourthMoment]
  | cons p ps ih =>
    have ⟨hp0, hp1⟩ := hp p (List.mem_cons_self ..)
    have hps : ∀ q ∈ ps, 0 ≤ q ∧ q ≤ 1 := fun q hq =>
      hp q (List.mem_cons_of_mem _ hq)
    have hq := ih hps
    have ⟨hv0, hvsum⟩ := secondMoment_bounds ps hps
    have hp' : 0 ≤ 1 - p := by grind
    have hv : 0 ≤ variance p := Rat.mul_nonneg hp0 hp'
    have hpp := Rat.mul_nonneg hp0 hp0
    have hvp : variance p ≤ p := by
      unfold variance
      grind
    have hvs : variance p * secondMoment ps ≤ p * ps.sum :=
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hvsum hv)
        (Rat.mul_le_mul_of_nonneg_right hvp (Rat.le_trans hv0 hvsum))
    have hvv := Rat.mul_nonneg hv hv
    simp only [fourthMoment, List.sum_cons]
    grind

/-- The fourth centered moment is at most `μ + 3 * μ²`, where `μ` is the mean
of the sum of the uncentered variables. -/
theorem shiftedMoment_zero_four_le (ps : List Rat)
    (hp : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) :
    shiftedMoment ps 0 4 ≤ ps.sum + 3 * ps.sum ^ 2 := by
  simpa [shiftedMoment_four, Rat.pow_succ, Rat.zero_add] using fourthMoment_le ps hp

section FiniteModel

variable {ι : Type} [DecidableEq ι]

def bit (b : Bool) : Rat := if b then 1 else 0

private def insertTrial (i : ι) (b : Bool) (x : ι → Bool) (j : ι) : Bool :=
  if j = i then b else x j

/-- Finite evaluation under the product of the Bernoulli laws for the listed indices. -/
def modelMean (p : ι → Rat) : List ι → ((ι → Bool) → Rat) → Rat
  | [], f => f (fun _ => false)
  | i :: is, f =>
    (1 - p i) * modelMean p is (fun x => f (insertTrial i false x)) +
      p i * modelMean p is (fun x => f (insertTrial i true x))

/-- An uncentered product with one indicator per slot. Slots can repeat. -/
def jointIndicator (slots : List ι) (x : ι → Bool) : Rat :=
  (slots.map (fun i => bit (x i))).prod

private theorem jointIndicator_insert_true (i : ι) (slots : List ι) (x : ι → Bool) :
    jointIndicator slots (insertTrial i true x) =
      jointIndicator (slots.filter (fun j => decide (j ≠ i))) x := by
  induction slots with
  | nil => rfl
  | cons j js ih =>
    by_cases h : j = i
    · subst j
      change bit (insertTrial i true x i) * jointIndicator js (insertTrial i true x) =
        jointIndicator ((i :: js).filter (fun j => decide (j ≠ i))) x
      simpa [insertTrial, bit, Rat.one_mul] using ih
    · simp only [jointIndicator, List.map_cons, List.prod_cons, insertTrial,
        List.filter_cons, h, ne_eq, not_false_eq_true, decide_true]
      exact congrArg (bit (x j) * ·) ih

private theorem jointIndicator_insert_false (i : ι) (slots : List ι) (x : ι → Bool) :
    jointIndicator slots (insertTrial i false x) = if i ∈ slots then 0 else jointIndicator slots x := by
  induction slots with
  | nil => simp [jointIndicator]
  | cons j js ih =>
    by_cases h : j = i
    · subst j
      simp [jointIndicator, insertTrial, bit]
    · have h' : i ≠ j := Ne.symm h
      simp only [jointIndicator, List.map_cons, List.prod_cons, insertTrial, if_neg h,
        List.mem_cons, h', false_or]
      change bit (x j) * jointIndicator js (insertTrial i false x) = _
      rw [ih]
      split
      · exact Rat.mul_zero _
      · rfl

private theorem zero_modelMean (p : ι → Rat) (trials : List ι) :
    modelMean p trials (fun _ => 0) = 0 := by
  induction trials with
  | nil => rfl
  | cons i is ih => simp [modelMean, ih]

private theorem filter_remove_absent (i : ι) (slots : List ι) (hi : i ∉ slots) :
    slots.filter (fun j => decide (j ≠ i)) = slots := by
  apply List.filter_eq_self.mpr
  intro j hj
  simp [show j ≠ i from fun h => hi (h ▸ hj)]

/-- The independent mean of a joint indicator uses each selected index once. -/
theorem modelMean_jointIndicator (p : ι → Rat) (trials slots : List ι)
    (hd : trials.Nodup) (hs : ∀ i ∈ slots, i ∈ trials) :
    modelMean p trials (jointIndicator slots) =
      ((trials.filter (fun i => decide (i ∈ slots))).map p).prod := by
  induction trials generalizing slots with
  | nil =>
    cases slots with
    | nil => rfl
    | cons i is => exact (List.not_mem_nil (hs i (List.mem_cons_self ..))).elim
  | cons i is ih =>
    have ⟨hi, hd'⟩ := List.nodup_cons.mp hd
    by_cases h : i ∈ slots
    · have hs' : ∀ j ∈ slots.filter (fun j => decide (j ≠ i)), j ∈ is := by
        intro j hj
        have ⟨hj', hji⟩ := List.mem_filter.mp hj
        exact (List.mem_cons.mp (hs j hj')).resolve_left (by simpa using hji)
      have hf :
          is.filter (fun j => decide (j ∈ slots.filter (fun k => decide (k ≠ i)))) =
            is.filter (fun j => decide (j ∈ slots)) := by
        apply List.filter_congr
        intro j hj
        have hji : j ≠ i := fun hji => hi (hji ▸ hj)
        simp [List.mem_filter, hji]
      have hfilter : decide (i ∈ slots) = true := decide_eq_true h
      simp only [modelMean, jointIndicator_insert_true, jointIndicator_insert_false,
        if_pos h, zero_modelMean, Rat.mul_zero, Rat.zero_add,
        List.filter_cons, if_pos hfilter, List.map_cons, List.prod_cons]
      rw [ih _ hd' hs', hf]
    · have hs' : ∀ j ∈ slots, j ∈ is := by
        intro j hj
        exact (List.mem_cons.mp (hs j hj)).resolve_left (fun hji => h (hji ▸ hj))
      have hfilter : ¬ (decide (i ∈ slots) = true) := by simp [h]
      simp only [modelMean, jointIndicator_insert_true, jointIndicator_insert_false, if_neg h,
        filter_remove_absent i slots h, List.filter_cons, if_neg hfilter, ih _ hd' hs']
      grind

/-- The sum of the centered indicators for the given indices. -/
def centeredSum (p : ι → Rat) (trials : List ι) (x : ι → Bool) : Rat :=
  (trials.map (fun i => bit (x i) - p i)).sum

private theorem centeredSum_insert (p : ι → Rat) (trials : List ι) (i : ι)
    (b : Bool) (x : ι → Bool) (hi : i ∉ trials) :
    centeredSum p trials (insertTrial i b x) = centeredSum p trials x := by
  unfold centeredSum
  congr 1
  apply List.map_congr_left
  intro j hj
  have hji : j ≠ i := fun hji => hi (hji ▸ hj)
  simp [insertTrial, hji]

/-- The recursively computed moments are exactly those of the finite product model. -/
theorem modelMean_shiftedMoment (p : ι → Rat) (trials : List ι) (hd : trials.Nodup)
    (shift : Rat) (degree : Nat) :
    modelMean p trials (fun x => (shift + centeredSum p trials x) ^ degree) =
      shiftedMoment (trials.map p) shift degree := by
  induction trials generalizing shift with
  | nil => simp [modelMean, centeredSum, shiftedMoment]
  | cons i is ih =>
    have ⟨hi, hd'⟩ := List.nodup_cons.mp hd
    have hinsert (b : Bool) :
        (fun x => (shift + centeredSum p (i :: is) (insertTrial i b x)) ^ degree) =
          fun x => (shift + bit b - p i + centeredSum p is x) ^ degree := by
      funext x
      have h := centeredSum_insert p is i b x hi
      change (shift + ((bit (insertTrial i b x i) - p i) +
        centeredSum p is (insertTrial i b x))) ^ degree = _
      rw [h]
      simp only [insertTrial]
      congr 1
      grind
    simp only [modelMean, hinsert, ih hd', List.map_cons, shiftedMoment, bit,
      Bool.false_eq_true, if_false, if_true, Rat.add_zero]

end FiniteModel

section Discrepancy

variable {ι : Type}

private def centeredProduct (p : ι → Rat) (slots : List ι) (x : ι → Bool) : Rat :=
  (slots.map (fun i => bit (x i) - p i)).prod

private theorem mixedProduct_discrepancy
    (D : ((ι → Bool) → Rat) → Rat) (p : ι → Rat) (trials : List ι)
    (hlinear : ∀ (f g : (ι → Bool) → Rat) (c : Rat),
      D (fun x => f x + c * g x) = D f + c * D g)
    (hp : ∀ i ∈ trials, 0 ≤ p i ∧ p i ≤ 1)
    (hjoint : ∀ slots : List ι, (∀ i ∈ slots, i ∈ trials) →
      -1 ≤ D (jointIndicator slots) ∧ D (jointIndicator slots) ≤ 1)
    (centered raw : List ι) (hc : ∀ i ∈ centered, i ∈ trials)
    (hr : ∀ i ∈ raw, i ∈ trials) :
    let d := D (fun x => jointIndicator raw x * centeredProduct p centered x);
    -((2 : Rat) ^ centered.length) ≤ d ∧ d ≤ (2 : Rat) ^ centered.length := by
  induction centered generalizing raw with
  | nil =>
    simpa [centeredProduct, Rat.mul_one, Rat.pow_succ] using hjoint raw hr
  | cons i is ih =>
    have hi := hc i (List.mem_cons_self ..)
    have his : ∀ j ∈ is, j ∈ trials := fun j hj => hc j (List.mem_cons_of_mem i hj)
    have hir : ∀ j ∈ i :: raw, j ∈ trials := by
      intro j hj
      rcases List.mem_cons.mp hj with heq | hmem
      · exact heq ▸ hi
      · exact hr j hmem
    have heq :
        (fun x => jointIndicator raw x * centeredProduct p (i :: is) x) =
          fun x => jointIndicator (i :: raw) x * centeredProduct p is x +
            (-p i) * (jointIndicator raw x * centeredProduct p is x) := by
      funext x
      change jointIndicator raw x * ((bit (x i) - p i) * centeredProduct p is x) =
        bit (x i) * jointIndicator raw x * centeredProduct p is x +
          (-p i) * (jointIndicator raw x * centeredProduct p is x)
      grind
    obtain ⟨hlo, hhi⟩ := ih raw his hr
    obtain ⟨hlo', hhi'⟩ := ih (i :: raw) his hir
    obtain ⟨hp0, hp1⟩ := hp i hi
    have hpow : 0 ≤ (2 : Rat) ^ is.length := Rat.pow_nonneg (by decide)
    have hmul := Rat.mul_le_mul_of_nonneg_right hp1 hpow
    have hloMul := Rat.mul_le_mul_of_nonneg_left hlo hp0
    have hhiMul := Rat.mul_le_mul_of_nonneg_left hhi hp0
    dsimp only
    rw [heq, hlinear, List.length_cons, Rat.pow_succ]
    grind

private theorem sum_map_mul_right {α : Type} (xs : List α) (f : α → Rat) (a : Rat) :
    (xs.map (fun x => f x * a)).sum = (xs.map f).sum * a := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Rat.add_mul]

private theorem linear_sum
    (D : ((ι → Bool) → Rat) → Rat)
    (hlinear : ∀ (f g : (ι → Bool) → Rat) (c : Rat),
      D (fun x => f x + c * g x) = D f + c * D g)
    {α : Type} (xs : List α) (f : α → (ι → Bool) → Rat) :
    D (fun x => (xs.map (fun i => f i x)).sum) = (xs.map (fun i => D (f i))).sum := by
  induction xs with
  | nil =>
    have h := hlinear (fun _ => 0) (fun _ => 0) 1
    simp only [List.map_nil, List.sum_nil, Rat.mul_zero, Rat.add_zero, Rat.one_mul] at *
    grind
  | cons i is ih =>
    change D (fun x => f i x + (is.map (fun j => f j x)).sum) =
      D (f i) + (is.map (fun j => D (f j))).sum
    simpa only [Rat.one_mul, ih] using hlinear (f i) (fun x => (is.map (fun j => f j x)).sum) 1

private theorem sum_map_bounds {α : Type} (xs : List α) (f : α → Rat) (B : Rat)
    (h : ∀ i ∈ xs, -B ≤ f i ∧ f i ≤ B) :
    -((xs.length : Rat) * B) ≤ (xs.map f).sum ∧ (xs.map f).sum ≤ (xs.length : Rat) * B := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    have ⟨hlo, hhi⟩ := h i (List.mem_cons_self ..)
    have ⟨hlo', hhi'⟩ := ih (fun j hj => h j (List.mem_cons_of_mem i hj))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Rat.natCast_add]
    grind

private theorem product_power_discrepancy
    (D : ((ι → Bool) → Rat) → Rat) (p : ι → Rat) (trials : List ι)
    (hlinear : ∀ (f g : (ι → Bool) → Rat) (c : Rat),
      D (fun x => f x + c * g x) = D f + c * D g)
    (hp : ∀ i ∈ trials, 0 ≤ p i ∧ p i ≤ 1)
    (hjoint : ∀ slots : List ι, (∀ i ∈ slots, i ∈ trials) →
      -1 ≤ D (jointIndicator slots) ∧ D (jointIndicator slots) ≤ 1)
    (degree : Nat) (slots : List ι) (hs : ∀ i ∈ slots, i ∈ trials) :
    let d := D (fun x => centeredProduct p slots x * centeredSum p trials x ^ degree)
    let B := (2 : Rat) ^ slots.length * (2 * (trials.length : Rat)) ^ degree;
    -B ≤ d ∧ d ≤ B := by
  induction degree generalizing slots with
  | zero =>
    simpa [jointIndicator, Rat.one_mul, Rat.mul_one] using
      mixedProduct_discrepancy D p trials hlinear hp hjoint slots [] hs
        (fun _ h => (List.not_mem_nil h).elim)
  | succ n ih =>
    let f (i : ι) (x : ι → Bool) : Rat :=
      centeredProduct p (i :: slots) x * centeredSum p trials x ^ n
    have hsplit :
        (fun x => centeredProduct p slots x * centeredSum p trials x ^ (n + 1)) =
          fun x => (trials.map (fun i => f i x)).sum := by
      funext x
      have hf (i : ι) :
          f i x = (bit (x i) - p i) *
            (centeredProduct p slots x * centeredSum p trials x ^ n) := by
        change (bit (x i) - p i) * centeredProduct p slots x * centeredSum p trials x ^ n = _
        grind
      simp only [hf, sum_map_mul_right, Rat.pow_succ]
      change centeredProduct p slots x *
        (centeredSum p trials x ^ n * centeredSum p trials x) =
        centeredSum p trials x * (centeredProduct p slots x * centeredSum p trials x ^ n)
      grind
    have hbound (i : ι) (hi : i ∈ trials) :
        ∀ j ∈ i :: slots, j ∈ trials := by
      intro j hj
      rcases List.mem_cons.mp hj with heq | hmem
      · exact heq ▸ hi
      · exact hs j hmem
    have hsum := sum_map_bounds trials (fun i => D (f i))
      ((2 : Rat) ^ (slots.length + 1) * (2 * (trials.length : Rat)) ^ n)
      (fun i hi => ih (i :: slots) (hbound i hi))
    dsimp only
    rw [hsplit, linear_sum D hlinear]
    have hB : (trials.length : Rat) * ((2 : Rat) ^ (slots.length + 1) *
        (2 * (trials.length : Rat)) ^ n) =
      (2 : Rat) ^ slots.length * (2 * (trials.length : Rat)) ^ (n + 1) := by
      rw [Rat.pow_succ (q := 2) (n := slots.length),
        Rat.pow_succ (q := 2 * (trials.length : Rat)) (n := n)]
      grind
    rwa [hB] at hsum

/-- The fourth-power discrepancy is at most 16 per ordered tuple, including tuples
with repeated slots. The hypotheses concern only the uncentered joint indicators. -/
theorem centeredFourth_discrepancy
    (D : ((ι → Bool) → Rat) → Rat) (p : ι → Rat) (trials : List ι)
    (hlinear : ∀ (f g : (ι → Bool) → Rat) (c : Rat),
      D (fun x => f x + c * g x) = D f + c * D g)
    (hp : ∀ i ∈ trials, 0 ≤ p i ∧ p i ≤ 1)
    (hjoint : ∀ slots : List ι, (∀ i ∈ slots, i ∈ trials) →
      -1 ≤ D (jointIndicator slots) ∧ D (jointIndicator slots) ≤ 1) :
    let d := D (fun x => centeredSum p trials x ^ 4);
    -(16 * (trials.length : Rat) ^ 4) ≤ d ∧ d ≤ 16 * (trials.length : Rat) ^ 4 := by
  have h := product_power_discrepancy D p trials hlinear hp hjoint 4 []
    (fun _ him => (List.not_mem_nil him).elim)
  simp only [centeredProduct, List.map_nil, List.prod_nil, List.length_nil, Rat.pow_zero,
    Rat.one_mul] at h
  have hB : (2 * (trials.length : Rat)) ^ 4 = 16 * (trials.length : Rat) ^ 4 := by grind
  rwa [hB] at h

end Discrepancy

section Sample

variable {ι : Type}

private theorem sample_linear (samples : List (ι → Bool))
    (f g : (ι → Bool) → Rat) (c : Rat) :
    (samples.map (fun x => f x + c * g x)).sum =
      (samples.map f).sum + c * (samples.map g).sum := by
  induction samples with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    grind

variable [DecidableEq ι]

private theorem model_linear (p : ι → Rat) (trials : List ι)
    (f g : (ι → Bool) → Rat) (c : Rat) :
    modelMean p trials (fun x => f x + c * g x) =
      modelMean p trials f + c * modelMean p trials g := by
  induction trials generalizing f g with
  | nil => rfl
  | cons i is ih =>
    simp only [modelMean, ih]
    grind

/-- The empirical fourth moment is bounded by the independent moment and the
floor error, provided each uncentered joint count is within one of its model value. -/
theorem sample_fourthMoment_le (p : ι → Rat) (trials : List ι) (samples : List (ι → Bool))
    (hd : trials.Nodup) (hp : ∀ i ∈ trials, 0 ≤ p i ∧ p i ≤ 1)
    (hjoint : ∀ slots : List ι, (∀ i ∈ slots, i ∈ trials) →
      let d := (samples.map (jointIndicator slots)).sum -
        (samples.length : Rat) * ((trials.filter (fun i => decide (i ∈ slots))).map p).prod;
      -1 ≤ d ∧ d ≤ 1) :
    let μ := (trials.map p).sum
    (samples.map (fun x => centeredSum p trials x ^ 4)).sum ≤
      (samples.length : Rat) * (μ + 3 * μ ^ 2) + 16 * (trials.length : Rat) ^ 4 := by
  let D (f : (ι → Bool) → Rat) : Rat :=
    (samples.map f).sum - (samples.length : Rat) * modelMean p trials f
  have hlinear (f g : (ι → Bool) → Rat) (c : Rat) :
      D (fun x => f x + c * g x) = D f + c * D g := by
    simp only [D, sample_linear, model_linear]
    grind
  have htest (slots : List ι) (hs : ∀ i ∈ slots, i ∈ trials) :
      -1 ≤ D (jointIndicator slots) ∧ D (jointIndicator slots) ≤ 1 := by
    simpa only [D, modelMean_jointIndicator p trials slots hd hs] using hjoint slots hs
  have herr := (centeredFourth_discrepancy D p trials hlinear hp htest).2
  have hind :
      modelMean p trials (fun x => centeredSum p trials x ^ 4) ≤
        (trials.map p).sum + 3 * (trials.map p).sum ^ 2 := by
    have h := modelMean_shiftedMoment p trials hd 0 4
    rw [show (fun x => (0 + centeredSum p trials x) ^ 4) =
      (fun x => centeredSum p trials x ^ 4) from funext (by simp)] at h
    rw [h]
    exact shiftedMoment_zero_four_le (trials.map p) (by
      intro q hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      exact hp i hi)
  have hmul := Rat.mul_le_mul_of_nonneg_left hind (Rat.natCast_nonneg (a := samples.length))
  dsimp only [D] at herr
  dsimp only
  grind

end Sample

private theorem gcd_list_prod (p : Nat) (ps : List Nat) (h : ∀ q ∈ ps, p.gcd q = 1) :
    p.gcd ps.prod = 1 := by
  induction ps with
  | nil => simp
  | cons q qs ih =>
    rw [List.prod_cons, Nat.gcd_mul_right_right_of_gcd_eq_one (h q (List.mem_cons_self ..))]
    exact ih (fun r hr => h r (List.mem_cons_of_mem q hr))

private theorem list_prod_dvd_iff (ps : List Nat) (n : Nat)
    (hpair : ps.Pairwise (fun p q => p.gcd q = 1)) :
    ps.prod ∣ n ↔ ∀ p ∈ ps, p ∣ n := by
  induction ps generalizing n with
  | nil => simp
  | cons p ps ih =>
    have ⟨hcop, hpair'⟩ := List.pairwise_cons.mp hpair
    constructor
    · intro hd q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Nat.dvd_trans (Nat.dvd_mul_right _ _) hd
      · exact (ih n hpair').mp (Nat.dvd_trans (Nat.dvd_mul_left _ _) hd) q hq
    · intro hd
      have htail := (ih n hpair').mpr (fun q hq => hd q (List.mem_cons_of_mem p hq))
      obtain ⟨k, rfl⟩ := hd p (List.mem_cons_self ..)
      rw [← Nat.dvd_gcd_mul_iff_dvd_mul, Nat.gcd_comm ps.prod p, gcd_list_prod p ps hcop,
        Nat.one_mul] at htail
      obtain ⟨l, rfl⟩ := htail
      exact ⟨l, (Nat.mul_assoc ..).symm⟩

private theorem list_prod_pos (ps : List Nat) (hpos : ∀ p ∈ ps, 0 < p) :
    0 < ps.prod := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    exact Nat.mul_pos (hpos p (List.mem_cons_self ..))
      (ih (fun q hq => hpos q (List.mem_cons_of_mem p hq)))

private theorem model_prod_inv (ps : List Nat) :
    (ps.map (fun i : Nat => (i : Rat)⁻¹)).prod = (ps.prod : Rat)⁻¹ := by
  induction ps with
  | nil =>
    change (1 : Rat) = (1 : Rat)⁻¹
    exact (Rat.inv_eq_of_mul_eq_one (Rat.one_mul 1)).symm
  | cons p ps ih =>
    rw [List.map_cons, List.prod_cons, List.prod_cons, Rat.natCast_mul, Rat.inv_mul_rev, ih,
      Rat.mul_comm]

private theorem jointIndicator_all (slots : List Nat) (x : Nat → Bool) :
    jointIndicator slots x = bit (slots.all x) := by
  induction slots with
  | nil => rfl
  | cons i is ih =>
    change bit (x i) * jointIndicator is x = bit (x i && is.all x)
    rw [ih]
    cases h : x i <;> simp [bit]

private theorem multiples_floor (N d : Nat) :
    ((List.range' 1 N).map (fun n => bit (decide (d ∣ n)))).sum = ((N / d : Nat) : Rat) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [← List.range'_append_1 (s := 1) (m := N) (n := 1)]
    simp only [List.map_append, List.sum_append, List.range'_succ, List.range'_zero, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero, Nat.add_comm 1 N, ih]
    by_cases hd : d ∣ N + 1
    · rw [Nat.succ_div_of_dvd hd, Rat.natCast_add]
      simp [bit, hd]
    · simp [bit, hd, Nat.succ_div_of_not_dvd hd]

private theorem floor_inv_error (N d : Nat) (hd : 0 < d) :
    let e := ((N / d : Nat) : Rat) - (N : Rat) * (d : Rat)⁻¹;
    -1 ≤ e ∧ e ≤ 1 := by
  have h : (N : Rat) = ((N / d : Nat) : Rat) * (d : Rat) + ((N % d : Nat) : Rat) := by
    simpa only [Rat.natCast_add, Rat.natCast_mul] using
      congrArg (fun n : Nat => (n : Rat)) (Nat.div_add_mod' N d).symm
  have hpos : 0 < (d : Rat) := Rat.natCast_pos.mpr hd
  have hdi : 0 < (d : Rat)⁻¹ := Rat.inv_pos.mpr hpos
  have hexact := Rat.mul_inv_cancel (d : Rat) (Rat.ne_of_gt hpos)
  have hmod : ((N % d : Nat) : Rat) ≤ (d : Rat) := Rat.natCast_le_natCast.mpr
    (Nat.le_of_lt (Nat.mod_lt N hd))
  have hm := Rat.mul_le_mul_of_nonneg_right hmod (Rat.le_of_lt hdi)
  have hnonneg := Rat.mul_nonneg (Rat.natCast_nonneg (a := N % d)) (Rat.le_of_lt hdi)
  have hscaled :
      (N : Rat) * (d : Rat)⁻¹ =
        ((N / d : Nat) : Rat) + ((N % d : Nat) : Rat) * (d : Rat)⁻¹ := by
    calc
      (N : Rat) * (d : Rat)⁻¹ =
        (((N / d : Nat) : Rat) * (d : Rat) + ((N % d : Nat) : Rat)) * (d : Rat)⁻¹ :=
          congrArg (· * (d : Rat)⁻¹) h
      _ = _ := by rw [Rat.add_mul, Rat.mul_assoc, hexact, Rat.mul_one]
  dsimp only
  grind

/-- The sieve fourth-moment estimate on positive integers through the cutoff.
The listed moduli are positive and pairwise coprime, so it applies to distinct primes. -/
theorem divisor_fourthMoment_le (N : Nat) (trials : List Nat)
    (hd : trials.Nodup) (hpos : ∀ p ∈ trials, 0 < p)
    (hpair : trials.Pairwise (fun p q => p.gcd q = 1)) :
    let p := fun i : Nat => (i : Rat)⁻¹
    let μ := (trials.map p).sum
    ((List.range' 1 N).map (fun n =>
      centeredSum p trials (fun i => decide (i ∣ n)) ^ 4)).sum ≤
      (N : Rat) * (μ + 3 * μ ^ 2) + 16 * (trials.length : Rat) ^ 4 := by
  let p (i : Nat) : Rat := (i : Rat)⁻¹
  let samples := (List.range' 1 N).map (fun n i : Nat => decide (i ∣ n))
  have hn : samples.length = N := by simp [samples]
  have hp (i : Nat) (hi : i ∈ trials) : 0 ≤ p i ∧ p i ≤ 1 := by
    have h0 := Rat.natCast_pos.mpr (hpos i hi)
    have h1 : (1 : Rat) ≤ (i : Rat) := Rat.natCast_le_natCast.mpr (hpos i hi)
    have hv := Rat.inv_pos.mpr h0
    have hb := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt hv)
    rw [Rat.one_mul, Rat.mul_inv_cancel _ (Rat.ne_of_gt h0)] at hb
    exact ⟨Rat.le_of_lt hv, hb⟩
  have hjoint (slots : List Nat) (hs : ∀ i ∈ slots, i ∈ trials) :
      let e := (samples.map (jointIndicator slots)).sum -
        (samples.length : Rat) * ((trials.filter (fun i => decide (i ∈ slots))).map p).prod;
      -1 ≤ e ∧ e ≤ 1 := by
    let chosen := trials.filter (fun i => decide (i ∈ slots))
    have hn' (n : Nat) :
        jointIndicator slots (fun i => decide (i ∣ n)) = bit (decide (chosen.prod ∣ n)) := by
      rw [jointIndicator_all]
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, decide_eq_true_eq,
        list_prod_dvd_iff chosen n (hpair.filter _)]
      constructor
      · intro h i hi
        exact h i (decide_eq_true_eq.mp (List.mem_filter.mp hi).2)
      · intro h i hi
        exact h i (by simp [chosen, hs i hi, hi])
    have hcount : (samples.map (jointIndicator slots)).sum = ((N / chosen.prod : Nat) : Rat) := by
      dsimp only [samples]
      rw [List.map_map]
      change ((List.range' 1 N).map (fun n => jointIndicator slots (fun i => decide (i ∣ n)))).sum = _
      simp only [hn', multiples_floor]
    have hprod : 0 < chosen.prod := list_prod_pos chosen
      (fun i hi => hpos i (List.mem_filter.mp hi).1)
    dsimp only
    rw [hcount, hn]
    simpa only [chosen, p, model_prod_inv] using floor_inv_error N chosen.prod hprod
  have h := sample_fourthMoment_le p trials samples hd hp hjoint
  simp only [samples, List.length_map, List.length_range', List.map_map] at h
  exact h

/-- The number of selected moduli that divide `n`. -/
def divisorCount (trials : List Nat) (n : Nat) : Nat :=
  (trials.filter (fun p => decide (p ∣ n))).length

theorem centeredSum_eq_divisorCount (trials : List Nat) (n : Nat) :
    centeredSum (fun i : Nat => (i : Rat)⁻¹) trials (fun i => decide (i ∣ n)) =
      (divisorCount trials n : Rat) - (trials.map (fun i : Nat => (i : Rat)⁻¹)).sum := by
  induction trials with
  | nil => simp [centeredSum, divisorCount]
  | cons p ps ih =>
    change (bit (decide (p ∣ n)) - (p : Rat)⁻¹) +
      centeredSum (fun i : Nat => (i : Rat)⁻¹) ps (fun i => decide (i ∣ n)) = _
    rw [ih]
    by_cases hp : p ∣ n
    · have hb : decide (p ∣ n) = true := decide_eq_true hp
      simp only [bit, hb, if_true, divisorCount, List.filter_cons, List.length_cons,
        Rat.natCast_add, List.map_cons, List.sum_cons]
      grind
    · have hb : decide (p ∣ n) = false := decide_eq_false hp
      simp only [bit, hb, Bool.false_eq_true, if_false, divisorCount, List.filter_cons,
        List.map_cons, List.sum_cons]
      grind

private theorem filter_length_mul_le {α : Type} (xs : List α) (good : α → Bool)
    (f : α → Rat) (c : Rat)
    (h0 : ∀ i ∈ xs, 0 ≤ f i) (hgood : ∀ i ∈ xs, good i = true → c ≤ f i) :
    (((xs.filter good).length : Nat) : Rat) * c ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    have hi' := ih (fun j hj => h0 j (List.mem_cons_of_mem i hj))
      (fun j hj => hgood j (List.mem_cons_of_mem i hj))
    have hi := h0 i (List.mem_cons_self ..)
    by_cases hg : good i = true
    · have hc := hgood i (List.mem_cons_self ..) hg
      simp only [List.filter_cons, if_pos hg, List.length_cons, Rat.natCast_add,
        List.map_cons, List.sum_cons]
      grind
    · simp only [List.filter_cons, if_neg hg, List.map_cons, List.sum_cons]
      grind

private theorem pow_mono_nonneg (a b : Rat) (ha : 0 ≤ a) (hab : a ≤ b) (k : Nat) :
    a ^ k ≤ b ^ k := by
  induction k with
  | zero => simp
  | succ k hk =>
    rw [Rat.pow_succ, Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hk ha)
      (Rat.mul_le_mul_of_nonneg_left hab (Rat.pow_nonneg (Rat.le_trans ha hab)))

/-- A finite low-count sieve bound with a general integer threshold. For the
A360519 threshold, use `B = 99` and a reciprocal mean of at least 198. -/
theorem divisor_lowCount_le (N B : Nat) (trials : List Nat)
    (hd : trials.Nodup) (hpos : ∀ p ∈ trials, 0 < p)
    (hpair : trials.Pairwise (fun p q => p.gcd q = 1))
    (hmean : 2 * (B : Rat) ≤ (trials.map (fun i : Nat => (i : Rat)⁻¹)).sum) :
    let μ := (trials.map (fun i : Nat => (i : Rat)⁻¹)).sum
    let bad := (List.range' 1 N).filter (fun n => decide (divisorCount trials n ≤ B))
    (bad.length : Rat) * (μ / 2) ^ 4 ≤
      (N : Rat) * (μ + 3 * μ ^ 2) + 16 * (trials.length : Rat) ^ 4 := by
  let μ := (trials.map (fun i : Nat => (i : Rat)⁻¹)).sum
  let f (n : Nat) : Rat := centeredSum (fun i : Nat => (i : Rat)⁻¹) trials
    (fun i => decide (i ∣ n)) ^ 4
  have h0 (n : Nat) : 0 ≤ f n := by
    have h (a : Rat) : 0 ≤ a ^ 4 := by
      by_cases ha : 0 ≤ a
      · exact Rat.pow_nonneg ha
      · have hna : 0 ≤ -a := by grind
        have h4 : (-a) ^ 4 = a ^ 4 := by grind
        rw [← h4]
        exact Rat.pow_nonneg hna
    exact h _
  have hhalf : (μ / 2) * (2 : Rat) = μ := Rat.div_mul_cancel (by decide)
  have hB : 0 ≤ (B : Rat) := Rat.natCast_nonneg
  have hmean' : 2 * (B : Rat) ≤ μ := hmean
  have hμ : 0 ≤ μ / 2 := by grind
  have hgood (n : Nat) (hn : decide (divisorCount trials n ≤ B) = true) : (μ / 2) ^ 4 ≤ f n := by
    have hn' : (divisorCount trials n : Rat) ≤ (B : Rat) :=
      Rat.natCast_le_natCast.mpr (decide_eq_true_eq.mp hn)
    have hshift : μ / 2 ≤ μ - (divisorCount trials n : Rat) := by grind
    have h4 := pow_mono_nonneg _ _ hμ hshift 4
    have heq : (μ - (divisorCount trials n : Rat)) ^ 4 = f n := by
      dsimp only [f]
      rw [centeredSum_eq_divisorCount]
      change (μ - (divisorCount trials n : Rat)) ^ 4 = ((divisorCount trials n : Rat) - μ) ^ 4
      grind
    rwa [heq] at h4
  exact Rat.le_trans
    (filter_length_mul_le (List.range' 1 N) (fun n => decide (divisorCount trials n ≤ B))
      f ((μ / 2) ^ 4) (fun n _ => h0 n) (fun n _ => hgood n))
    (divisor_fourthMoment_le N trials hd hpos hpair)


end A360519FourthMoment

/-! The finite large-square exclusion for the A360519 suitability sieve. -/

namespace A360519LargeSquares

private theorem multiples_count (N d : Nat) :
    (List.range' 1 N).countP (fun n => decide (d ∣ n)) = N / d := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [← List.range'_append_1 (s := 1) (m := N) (n := 1)]
    simp only [List.countP_append, List.range'_succ, List.range'_zero, List.countP_singleton,
      Nat.add_comm 1 N, ih, decide_eq_true_eq]
    by_cases hd : d ∣ N + 1
    · simp [hd, Nat.succ_div_of_dvd hd]
    · simp [hd, Nat.succ_div_of_not_dvd hd]

private theorem countP_or_le {α : Type} (xs : List α) (p q : α → Bool) :
    xs.countP (fun x => p x || q x) ≤ xs.countP p + xs.countP q := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> cases hq : q x <;>
      simp only [List.countP_cons, hp, hq, Bool.or_true, Bool.or_false, Bool.false_eq_true,
        if_true, if_false] <;> omega

/-- An integer-division version of the reciprocal-square telescoping step. -/
theorem square_quotient_step (N Y : Nat) (hY : 0 < Y) :
    N / ((Y + 1) * (Y + 1)) + N / (Y + 1) ≤ N / Y := by
  let r := Y + 1
  let q := N / r
  let k := N / (r * r)
  have hr : 0 < r := Nat.succ_pos Y
  have hkr : k * r ≤ q := (Nat.le_div_iff_mul_le hr).2 (by
    rw [Nat.mul_assoc]
    exact Nat.div_mul_le_self N (r * r))
  have hkY : k * Y ≤ q := Nat.le_trans (Nat.mul_le_mul_left k (Nat.le_succ Y)) hkr
  change k + q ≤ N / Y
  apply (Nat.le_div_iff_mul_le hY).2
  calc
    (k + q) * Y = k * Y + q * Y := Nat.add_mul ..
    _ ≤ q + q * Y := Nat.add_le_add_right hkY _
    _ = q * r := (Nat.add_comm ..).trans (Nat.mul_succ ..).symm
    _ ≤ N := Nat.div_mul_le_self N r

/-- Test whether a square with base in `(Y, Y + K]` divides `n`. -/
def intervalSquareTest (Y K n : Nat) : Bool :=
  (List.range' (Y + 1) K).any (fun p => decide (p * p ∣ n))

/-- The union bound for large squares, including the unused terminal quotient. -/
theorem intervalSquare_count (N Y K : Nat) (hY : 0 < Y) :
    (List.range' 1 N).countP (intervalSquareTest Y K) + N / (Y + K) ≤ N / Y := by
  induction K generalizing Y with
  | zero =>
    change (List.range' 1 N).countP (fun _ => false) + N / Y ≤ N / Y
    simp
  | succ K ih =>
    have h := countP_or_le (List.range' 1 N)
      (fun n => decide ((Y + 1) * (Y + 1) ∣ n)) (intervalSquareTest (Y + 1) K)
    rw [multiples_count] at h
    have hstep := square_quotient_step N Y hY
    have hrest := ih (Y + 1) (Nat.succ_pos Y)
    have hcut : Y + (K + 1) = Y + 1 + K := by omega
    change (List.range' 1 N).countP
      (fun n => decide ((Y + 1) * (Y + 1) ∣ n) || intervalSquareTest (Y + 1) K n) +
        N / (Y + (K + 1)) ≤ N / Y
    rw [hcut]
    omega

/-- A test on `1, …, N` for divisibility by the square of any integer above `Y`. -/
def largeSquareTest (N Y n : Nat) : Bool := intervalSquareTest Y (N - Y) n

theorem largeSquareTest_iff (N Y n : Nat) (hn : 0 < n) (hnN : n ≤ N) :
    largeSquareTest N Y n = true ↔ ∃ p : Nat, Y < p ∧ p * p ∣ n := by
  simp only [largeSquareTest, intervalSquareTest, List.any_eq_true, List.mem_range'_1,
    decide_eq_true_eq]
  constructor
  · rintro ⟨p, ⟨hleft, _⟩, hp⟩
    exact ⟨p, hleft, hp⟩
  · rintro ⟨p, hYp, hp⟩
    have hp0 : 0 < p := by omega
    have hpN := Nat.le_trans (Nat.le_mul_of_pos_left p hp0)
      (Nat.le_trans (Nat.le_of_dvd hn hp) hnN)
    exact ⟨p, ⟨hYp, by omega⟩, hp⟩

/-- At most `⌊N/Y⌋` positive integers through `N` have a square divisor with
base above `Y`. This bounds the exclusion for repeated prime factors. -/
theorem largeSquare_count_le (N Y : Nat) (hY : 0 < Y) :
    (List.range' 1 N).countP (largeSquareTest N Y) ≤ N / Y :=
  Nat.le_trans (Nat.le_add_right ..) (intervalSquare_count N Y (N - Y) hY)


end A360519LargeSquares

/-! Quantitative bounds for the low-large-prime-count and repeated-large-prime
exclusions. The finite estimates depend only on the sieve window and cutoff. -/

namespace A360519MomentScales

open scoped BigOperators

theorem fourth_moment_count_le {X L μ M count : ℝ} (hX : 1 ≤ X) (hL : 1 ≤ L)
    (hcount : 0 ≤ count) (hμlo : L / 16 ≤ μ) (hμhi : μ ≤ 3 * L)
    (hM : M ^ 4 ≤ Real.sqrt X)
    (hmoment : count * (μ / 2) ^ 4 ≤ X * (μ + 3 * μ ^ 2) + 16 * M ^ 4) :
    count ≤ (46 * 32 ^ 4) * X / L ^ 2 := by
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hL2 : L ≤ L ^ 2 := by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hL hL0
  have hμ0 : 0 ≤ μ := (div_nonneg hL0 (by norm_num : (0 : ℝ) ≤ 16)).trans hμlo
  have hμsq : μ ^ 2 ≤ (3 * L) ^ 2 := pow_le_pow_left₀ hμ0 hμhi 2
  have hμterm : μ + 3 * μ ^ 2 ≤ 30 * L ^ 2 := by nlinarith only [hμhi, hμsq, hL2]
  have hM' : M ^ 4 ≤ X * L ^ 2 :=
    (hM.trans (Real.sqrt_le_self_iff.mpr (Or.inr hX))).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hL.trans hL2) hX0)
  have hmin : (L / 32) ^ 4 ≤ (μ / 2) ^ 4 :=
    pow_le_pow_left₀ (div_nonneg hL0 (by norm_num)) (by linarith only [hμlo]) 4
  have hmain : count * (L / 32) ^ 4 ≤ 46 * X * L ^ 2 := by
    calc
      _ ≤ count * (μ / 2) ^ 4 := mul_le_mul_of_nonneg_left hmin hcount
      _ ≤ X * (μ + 3 * μ ^ 2) + 16 * M ^ 4 := hmoment
      _ ≤ X * (30 * L ^ 2) + 16 * (X * L ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hμterm hX0)
          (mul_le_mul_of_nonneg_left hM' (by norm_num))
      _ = _ := by ring
  have hscaled : (count * L ^ 2) * L ^ 2 ≤ ((46 * 32 ^ 4) * X) * L ^ 2 := by
    calc
      _ = (32 : ℝ) ^ 4 * (count * (L / 32) ^ 4) := by ring
      _ ≤ (32 : ℝ) ^ 4 * (46 * X * L ^ 2) := mul_le_mul_of_nonneg_left hmain (by norm_num)
      _ = _ := by ring
  have hL2pos := pow_pos hLpos 2
  exact (le_div_iff₀ hL2pos).mpr (le_of_mul_le_mul_right hscaled hL2pos)

noncomputable def lowDivisorCount (N B : ℕ) (P : Finset ℕ) : ℕ :=
  ((List.range' 1 N).filter
    (fun n => decide (A360519FourthMoment.divisorCount P.toList n ≤ B))).length

private theorem card_le_filtered_range (N : ℕ) (test : ℕ → Bool) (C : Finset ℕ)
    (hC : ∀ n ∈ C, 0 < n ∧ n ≤ N ∧ test n = true) :
    C.card ≤ ((List.range' 1 N).filter test).length := by
  have hsub : C ⊆ ((List.range' 1 N).filter test).toFinset := by
    intro n hn
    obtain ⟨hn0, hnN, htest⟩ := hC n hn
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range'_1.mpr (by omega), htest⟩)
  exact (Finset.card_le_card hsub).trans_eq
    (List.toFinset_card_of_nodup (List.Nodup.filter test (List.nodup_range' (step := 1))))

theorem card_le_lowDivisorCount (N B : ℕ) (P C : Finset ℕ)
    (hC : ∀ n ∈ C, 0 < n ∧ n ≤ N ∧ A360519FourthMoment.divisorCount P.toList n ≤ B) :
    C.card ≤ lowDivisorCount N B P :=
  card_le_filtered_range N (fun n => decide (A360519FourthMoment.divisorCount P.toList n ≤ B)) C
    (fun n hn => ⟨(hC n hn).1, (hC n hn).2.1, decide_eq_true (hC n hn).2.2⟩)

theorem card_le_largeSquareCount (N Y : ℕ) (C : Finset ℕ)
    (hC : ∀ n ∈ C, 0 < n ∧ n ≤ N ∧ ∃ p : ℕ, Y < p ∧ p * p ∣ n) :
    C.card ≤ (List.range' 1 N).countP (A360519LargeSquares.largeSquareTest N Y) := by
  rw [List.countP_eq_length_filter]
  apply card_le_filtered_range
  intro n hn
  obtain ⟨hn0, hnN, hsq⟩ := hC n hn
  exact ⟨hn0, hnN, (A360519LargeSquares.largeSquareTest_iff N Y n hn0 hnN).mpr hsq⟩

noncomputable def reciprocalMean (P : Finset ℕ) : ℝ := ∑ p ∈ P, (p : ℝ)⁻¹

private theorem cast_mean_toList (P : Finset ℕ) :
    (((P.toList.map (fun p : ℕ => (p : ℚ)⁻¹)).sum : ℚ) : ℝ) = reciprocalMean P := by
  rw [Rat.cast_list_sum, List.map_map]
  simp only [Function.comp_apply, Rat.cast_inv, Rat.cast_natCast, Finset.sum_map_toList, reciprocalMean]

theorem lowDivisorCount_moment (N B : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hB : 2 * (B : ℝ) ≤ reciprocalMean P) :
    (lowDivisorCount N B P : ℝ) * (reciprocalMean P / 2) ^ 4 ≤
      (N : ℝ) * (reciprocalMean P + 3 * (reciprocalMean P) ^ 2) + 16 * (P.card : ℝ) ^ 4 := by
  have hpos : ∀ p ∈ P.toList, 0 < p := fun p hp => (hP p (Finset.mem_toList.mp hp)).pos
  have hpair : P.toList.Pairwise (fun p q => p.gcd q = 1) :=
    List.Pairwise.imp_of_mem (fun hp hq hne =>
      (Nat.coprime_primes (hP _ (Finset.mem_toList.mp hp)) (hP _ (Finset.mem_toList.mp hq))).mpr hne)
      P.nodup_toList
  have hmean : 2 * (B : ℚ) ≤ (P.toList.map (fun p : ℕ => (p : ℚ)⁻¹)).sum := by
    apply (Rat.cast_le (K := ℝ)).mp
    simpa only [Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, cast_mean_toList] using hB
  have hraw := A360519FourthMoment.divisor_lowCount_le N B P.toList P.nodup_toList hpos hpair hmean
  dsimp only at hraw
  have hc := (Rat.cast_le (K := ℝ)).mpr hraw
  simpa only [Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat,
    Rat.cast_natCast, cast_mean_toList, Finset.length_toList, lowDivisorCount] using hc

theorem lowDivisorCount_le (N B : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {X L : ℝ} (hX : 1 ≤ X) (hN : (N : ℝ) ≤ X) (hL : 1 ≤ L)
    (hB : 2 * (B : ℝ) ≤ reciprocalMean P)
    (hμlo : L / 16 ≤ reciprocalMean P) (hμhi : reciprocalMean P ≤ 3 * L)
    (hPsize : (P.card : ℝ) ^ 4 ≤ Real.sqrt X) :
    (lowDivisorCount N B P : ℝ) ≤ (46 * 32 ^ 4) * X / L ^ 2 := by
  refine fourth_moment_count_le hX hL (Nat.cast_nonneg _) hμlo hμhi hPsize
    ((lowDivisorCount_moment N B P hP hB).trans ?_)
  have hL0 : 0 ≤ L / 16 := div_nonneg (zero_le_one.trans hL) (by norm_num)
  have hμ0 : 0 ≤ reciprocalMean P := hL0.trans hμlo
  have hmoment0 : 0 ≤ reciprocalMean P + 3 * (reciprocalMean P) ^ 2 :=
    add_nonneg hμ0 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (sq_nonneg (reciprocalMean P)))
  exact add_le_add_left (mul_le_mul_of_nonneg_right hN hmoment0) _

noncomputable def sievePrimes (X : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊(Real.log X) ^ (3 : ℕ)⌋₊ ⌊X ^ (1 / 8 : ℝ)⌋₊).filter Nat.Prime

theorem sievePrimes_card_four_le {X : ℝ} (hX : 0 ≤ X) :
    ((sievePrimes X).card : ℝ) ^ 4 ≤ Real.sqrt X := by
  let Z := X ^ (1 / 8 : ℝ)
  have hcard : (sievePrimes X).card ≤ ⌊Z⌋₊ := by
    calc
      _ ≤ (Finset.Ioc ⌊(Real.log X) ^ (3 : ℕ)⌋₊ ⌊Z⌋₊).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      _ = ⌊Z⌋₊ - ⌊(Real.log X) ^ (3 : ℕ)⌋₊ := Nat.card_Ioc _ _
      _ ≤ _ := Nat.sub_le ..
  have hcard' : ((sievePrimes X).card : ℝ) ≤ Z :=
    (Nat.cast_le.mpr hcard).trans (Nat.floor_le (Real.rpow_nonneg hX _))
  calc
    _ ≤ Z ^ (4 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard' 4
    _ = Z ^ (4 : ℝ) := (Real.rpow_natCast Z 4).symm
    _ = X ^ (1 / 2 : ℝ) := by dsimp only [Z]; rw [← Real.rpow_mul hX]; norm_num
    _ = Real.sqrt X := (Real.sqrt_eq_rpow X).symm

/-- A cutoff of 99 requires `μ ≥ 198`, which follows from `L ≥ 3168`. -/
theorem exact_window_lowCount_le (N : ℕ) {X : ℝ} (hX : 1 ≤ X) (hN : (N : ℝ) ≤ X)
    (hL : 3168 ≤ Real.log (Real.log X))
    (hμlo : Real.log (Real.log X) / 16 ≤ reciprocalMean (sievePrimes X))
    (hμhi : reciprocalMean (sievePrimes X) ≤ 3 * Real.log (Real.log X)) :
    (lowDivisorCount N 99 (sievePrimes X) : ℝ) ≤ (46 * 32 ^ 4) * X / (Real.log (Real.log X)) ^ 2 := by
  apply lowDivisorCount_le N 99 (sievePrimes X) (fun p hp => (Finset.mem_filter.mp hp).2)
    hX hN (by linarith only [hL]) ?_ hμlo hμhi (sievePrimes_card_four_le (zero_le_one.trans hX))
  norm_num
  linarith only [hL, hμlo]

theorem loglog_sq_le_floor_log_cube {X : ℝ} (hX : 1 < X) (hL : 1 ≤ Real.log (Real.log X)) :
    (Real.log (Real.log X)) ^ 2 ≤ (⌊(Real.log X) ^ (3 : ℕ)⌋₊ : ℝ) := by
  let L := Real.log (Real.log X)
  let t := Real.log X
  change 1 ≤ L at hL
  have ht0 : 0 < t := Real.log_pos hX
  have hLt : L + 1 ≤ t := by
    have h : L ≤ t - 1 := Real.log_le_sub_one_of_pos ht0
    linarith only [h]
  have ht1 : 1 ≤ t := by linarith only [hL, hLt]
  have hquad : L ^ 2 + 1 ≤ (L + 1) ^ 2 := by nlinarith only [hL]
  have hpow : (L + 1) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by linarith only [hL]) hLt 2
  have hcube : t ^ 2 ≤ t ^ 3 := by
    calc
      t ^ 2 = t ^ 2 * 1 := (mul_one _).symm
      _ ≤ t ^ 2 * t := mul_le_mul_of_nonneg_left ht1 (sq_nonneg t)
      _ = t ^ 3 := (pow_succ t 2).symm
  have hfull := hquad.trans (hpow.trans hcube)
  have hfloor := Nat.lt_floor_add_one (t ^ 3)
  change L ^ 2 ≤ (⌊t ^ (3 : ℕ)⌋₊ : ℝ)
  linarith only [hfull, hfloor]

theorem exact_largeSquare_count_le (N : ℕ) {X : ℝ} (hX : 1 < X) (hN : (N : ℝ) ≤ X)
    (hL : 1 ≤ Real.log (Real.log X)) :
    let Y := ⌊(Real.log X) ^ (3 : ℕ)⌋₊
    (((List.range' 1 N).countP (A360519LargeSquares.largeSquareTest N Y)) : ℝ) ≤
      X / (Real.log (Real.log X)) ^ 2 := by
  let Y := ⌊(Real.log X) ^ (3 : ℕ)⌋₊
  let L := Real.log (Real.log X)
  have hL2 : 0 < L ^ 2 := pow_pos (zero_lt_one.trans_le hL) 2
  have hYle : L ^ 2 ≤ (Y : ℝ) := loglog_sq_le_floor_log_cube hX hL
  have hYcast : (0 : ℝ) < Y := hL2.trans_le hYle
  have hY : 0 < Y := Nat.cast_pos.mp hYcast
  have hfloor : ((N / Y : ℕ) : ℝ) ≤ (N : ℝ) / (Y : ℝ) := (le_div_iff₀ hYcast).mpr (by
    exact_mod_cast Nat.div_mul_le_self N Y)
  change (((List.range' 1 N).countP (A360519LargeSquares.largeSquareTest N Y)) : ℝ) ≤ X / L ^ 2
  calc
    _ ≤ ((N / Y : ℕ) : ℝ) := Nat.cast_le.mpr (A360519LargeSquares.largeSquare_count_le N Y hY)
    _ ≤ (N : ℝ) / (Y : ℝ) := hfloor
    _ ≤ X / L ^ 2 := (div_le_div_iff₀ hYcast hL2).mpr
      ((mul_le_mul_of_nonneg_right hN hL2.le).trans
        (mul_le_mul_of_nonneg_left hYle (zero_le_one.trans hX.le)))


end A360519MomentScales

/-! The three exclusions for concrete full rows. Injectivity of the registered
sequence lets us apply the numerical sieve bounds to the source values. -/

namespace A360519UnsuitableCounts

open Finset
open A360519Verified A360519ConcreteRows A360519ExchangeFactors
open A360519FourthMoment A360519LargeSquares A360519MomentScales

noncomputable def goodFullRows (T : Finset ℕ) (Y K : ℕ) (F : Finset ℕ) : Finset ℕ :=
  open Classical in F.filter (Suitable T Y K)

noncomputable def largePartRows (T : Finset ℕ) (K : ℕ) (F : Finset ℕ) : Finset ℕ :=
  F.filter fun n => K < part T n

theorem mem_goodFullRows {T F : Finset ℕ} {Y K n : ℕ} :
    n ∈ goodFullRows T Y K F ↔ n ∈ F ∧ Suitable T Y K n := by
  classical
  simp only [goodFullRows, mem_filter]

theorem mem_largePartRows {T F : Finset ℕ} {K n : ℕ} :
    n ∈ largePartRows T K F ↔ n ∈ F ∧ K < part T n := mem_filter

theorem source_injective : Function.Injective source := by
  intro i j he
  have h : i + 3 = j + 3 := greedy_injective (by omega) (by omega) he
  omega

private theorem divisorCount_eq_card_filter (P : Finset ℕ) (n : ℕ) :
    divisorCount P.toList n = (P.filter fun r => r ∣ n).card := by
  let l := P.toList.filter (fun r => decide (r ∣ n))
  have hnodup : l.Nodup := List.Nodup.filter _ P.nodup_toList
  have he : l.toFinset = P.filter fun r => r ∣ n := by
    ext r
    simp only [l, List.mem_toFinset, List.mem_filter, mem_toList, decide_eq_true_eq, mem_filter]
  calc
    _ = l.length := rfl
    _ = l.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
    _ = _ := congrArg Finset.card he

theorem divisorCount_le_largeCount {P : Finset ℕ} {Y n : ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ Y < r) : divisorCount P.toList (source n) ≤ largeCount Y n := by
  rw [divisorCount_eq_card_filter]
  refine card_le_card fun r hr => ?_
  obtain ⟨hmem, hdvd⟩ := mem_filter.mp hr
  obtain ⟨hprime, hlarge⟩ := hP r hmem
  exact mem_filter.mpr ⟨hprime.mem_primeFactors hdvd (source_ne_zero n), hlarge⟩

/-- Count each unsuitable row by at least one of the three numerical exclusions.
An upper bound on the number of oversized target parts can be supplied by
divisor-fiber counting on `largePartRows`. -/
theorem unsuitable_count_le (T F P : Finset ℕ) (N Y K : ℕ)
    (hF : ∀ n ∈ F, T ⊆ (source n).primeFactors)
    (hN : ∀ n ∈ F, source n ≤ N)
    (hP : ∀ r ∈ P, r.Prime ∧ Y < r) :
    F.card - (goodFullRows T Y K F).card ≤ (largePartRows T K F).card +
      (List.range' 1 N).countP (largeSquareTest N Y) + lowDivisorCount N 99 P := by
  classical
  let square := F.filter fun n => ∃ r ∈ largePrimes Y (source n), r ^ 2 ∣ source n
  let sparse := F.filter fun n => largeCount Y n < 100
  have hgood : goodFullRows T Y K F ⊆ F := fun n hn => (mem_goodFullRows.mp hn).1
  have hsub : F \ goodFullRows T Y K F ⊆ (largePartRows T K F ∪ square) ∪ sparse := by
    intro n hn
    obtain ⟨hnF, hnGood⟩ := mem_sdiff.mp hn
    by_cases hnPart : K < part T n
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_largePartRows.mpr ⟨hnF, hnPart⟩))))
    by_cases hnSquare : ∃ r ∈ largePrimes Y (source n), r ^ 2 ∣ source n
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hnF, hnSquare⟩))))
    by_cases hnSparse : largeCount Y n < 100
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hnF, hnSparse⟩))
    · exact False.elim (hnGood (mem_goodFullRows.mpr ⟨hnF,
        ⟨hF n hnF, Nat.le_of_not_gt hnPart, Nat.le_of_not_gt hnSparse,
          fun r hr hdvd => hnSquare ⟨r, hr, hdvd⟩⟩⟩))
  have hSquare : square.card ≤ (List.range' 1 N).countP (largeSquareTest N Y) := by
    rw [← card_image_of_injective square source_injective]
    apply card_le_largeSquareCount
    intro f hf
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hf
    obtain ⟨hnF, r, hr, hdvd⟩ := mem_filter.mp hn
    exact ⟨Nat.pos_of_ne_zero (source_ne_zero n), hN n hnF,
      r, (mem_filter.mp hr).2, by simpa only [pow_two] using hdvd⟩
  have hSparse : sparse.card ≤ lowDivisorCount N 99 P := by
    rw [← card_image_of_injective sparse source_injective]
    apply card_le_lowDivisorCount
    intro f hf
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hf
    obtain ⟨hnF, hcount⟩ := mem_filter.mp hn
    have hle := divisorCount_le_largeCount (n := n) hP
    exact ⟨Nat.pos_of_ne_zero (source_ne_zero n), hN n hnF, by omega⟩
  have hcard : (F \ goodFullRows T Y K F).card ≤ (largePartRows T K F).card +
      (List.range' 1 N).countP (largeSquareTest N Y) + lowDivisorCount N 99 P :=
    calc
      _ ≤ ((largePartRows T K F ∪ square) ∪ sparse).card := card_le_card hsub
      _ ≤ (largePartRows T K F ∪ square).card + sparse.card := card_union_le _ _
      _ ≤ (largePartRows T K F).card + square.card + sparse.card :=
        Nat.add_le_add_right (card_union_le _ _) _
      _ ≤ _ := Nat.add_le_add (Nat.add_le_add_left hSquare _) hSparse
  have he := card_sdiff_add_card_eq_card hgood
  omega

theorem unsuitable_count_on_exact_window (T F : Finset ℕ) (N K : ℕ) {X : ℝ}
    (hX : 1 < X) (hN : (N : ℝ) ≤ X) (hL : 3168 ≤ Real.log (Real.log X))
    (hFlo : ∀ n ∈ F, T ⊆ (source n).primeFactors) (hFhi : ∀ n ∈ F, source n ≤ N)
    (hμlo : Real.log (Real.log X) / 16 ≤ reciprocalMean (sievePrimes X))
    (hμhi : reciprocalMean (sievePrimes X) ≤ 3 * Real.log (Real.log X)) :
    let Y := ⌊(Real.log X) ^ (3 : ℕ)⌋₊
    ((F.card - (goodFullRows T Y K F).card : ℕ) : ℝ) ≤
      ((largePartRows T K F).card : ℝ) + (1 + 46 * 32 ^ 4) * X / (Real.log (Real.log X)) ^ 2 := by
  let Y := ⌊(Real.log X) ^ (3 : ℕ)⌋₊
  let L := Real.log (Real.log X)
  have hP : ∀ r ∈ sievePrimes X, r.Prime ∧ Y < r := by
    intro r hr
    obtain ⟨hint, hprime⟩ := mem_filter.mp hr
    exact ⟨hprime, (mem_Ioc.mp hint).1⟩
  have hcounts := unsuitable_count_le T F (sievePrimes X) N Y K hFlo hFhi hP
  have hreal := (Nat.cast_le (α := ℝ)).mpr hcounts
  simp only [Nat.cast_add] at hreal
  have hSquare := exact_largeSquare_count_le N hX hN (by linarith only [hL])
  have hLow := exact_window_lowCount_le N hX.le hN hL hμlo hμhi
  change ((F.card - (goodFullRows T Y K F).card : ℕ) : ℝ) ≤
    ((largePartRows T K F).card : ℝ) + (1 + 46 * 32 ^ 4) * X / L ^ 2
  refine hreal.trans ?_
  calc
    _ ≤ ((largePartRows T K F).card : ℝ) + X / L ^ 2 + (46 * 32 ^ 4) * X / L ^ 2 :=
      add_le_add (add_le_add_right hSquare _) hLow
    _ = _ := by ring


end A360519UnsuitableCounts

/-! Count bounded positive sources having a specified divisor in a finite family. -/

namespace A360519DivisorFibers

open Finset

theorem card_le_of_dvd {s : Finset ℕ} {N c : ℕ} (hc : 0 < c)
    (hs : ∀ n ∈ s, 1 ≤ n ∧ n ≤ N ∧ c ∣ n) : s.card ≤ N / c := by
  let t := Icc 1 (N / c)
  let f (n : ℕ) := n / c
  have hmap : Set.MapsTo f (↑s : Set ℕ) (↑t : Set ℕ) := by
    intro n hn
    obtain ⟨h0, hN, hdvd⟩ := hs n hn
    change n / c ∈ t
    exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hc,
      Nat.div_le_div_right hN⟩
  have hinj : Set.InjOn f (↑s : Set ℕ) := by
    intro a ha b hb he
    change a / c = b / c at he
    rw [← Nat.div_mul_cancel (hs a ha).2.2, ← Nat.div_mul_cancel (hs b hb).2.2]
    rw [he]
  exact (Finset.card_le_card_of_injOn f hmap hinj).trans (by simp [t])

/-- Once each source is assigned to one divisor, its fiber is at most `N/c`. -/
theorem card_le_sum_reciprocal {s C : Finset ℕ} {N : ℕ} (part : ℕ → ℕ)
    (hC : ∀ c ∈ C, 0 < c)
    (hs : ∀ n ∈ s, 1 ≤ n ∧ n ≤ N ∧ part n ∣ n ∧ part n ∈ C) :
    (s.card : ℚ) ≤ (N : ℚ) * ∑ c ∈ C, (1 : ℚ) / c := by
  have hmap : Set.MapsTo part (↑s : Set ℕ) (↑C : Set ℕ) := fun n hn => (hs n hn).2.2.2
  have hcount : s.card = ∑ c ∈ C, (s.filter fun n => part n = c).card :=
    Finset.card_eq_sum_card_fiberwise hmap
  rw [hcount, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro c hc
  have hc0 := hC c hc
  have hcQ : (0 : ℚ) < c := by exact_mod_cast hc0
  have hcount' := card_le_of_dvd (s := s.filter fun n => part n = c) (N := N) hc0 <| by
    intro n hn
    obtain ⟨hn, he⟩ := Finset.mem_filter.mp hn
    obtain ⟨hlo, hhi, hdvd, _⟩ := hs n hn
    exact ⟨hlo, hhi, he ▸ hdvd⟩
  calc
    _ ≤ ((N / c : ℕ) : ℚ) := by exact_mod_cast hcount'
    _ ≤ (N : ℚ) / c := (le_div_iff₀ hcQ).mpr (by exact_mod_cast Nat.div_mul_le_self N c)
    _ = _ := by simp [div_eq_mul_inv]


end A360519DivisorFibers

/-! The same finite geometric argument with square-root weights provides a
uniform tail estimate for large exact target parts. -/

namespace A360519TargetTail

open A360519TargetReciprocal
open scoped BigOperators

private theorem sqrt_nat_pow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    Real.sqrt (x ^ n) = Real.sqrt x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hx n), ih, pow_succ]

theorem sum_sqrt_reciprocal (T C : Finset ℕ) (hT : ∀ p ∈ T, p.Prime)
    (hC : ∀ c ∈ C, c ≠ 0 ∧ c.primeFactors = T) :
    (∑ c ∈ C, 1 / Real.sqrt (c : ℝ)) ≤ ∏ p ∈ T, 1 / (Real.sqrt (p : ℝ) - 1) := by
  apply sum_reciprocal_of_factorization T C (fun c => Real.sqrt (c : ℝ)) hC
  · intro p hp
    simpa only [Real.sqrt_one] using
      Real.sqrt_lt_sqrt zero_le_one (Nat.one_lt_cast.mpr (hT p hp).one_lt)
  · intro c hc
    rw [cast_eq_prod_target_powers (F := ℝ) (hC c hc).1 (hC c hc).2,
      Real.sqrt_prod T (x := fun p => (p : ℝ) ^ c.factorization p)
        (fun p _ => pow_nonneg (Nat.cast_nonneg p) _)]
    exact Finset.prod_congr rfl fun p _ => sqrt_nat_pow (Nat.cast_nonneg p) _

theorem sum_reciprocal_tail (T C : Finset ℕ) (hT : ∀ p ∈ T, p.Prime)
    (hC : ∀ c ∈ C, c ≠ 0 ∧ c.primeFactors = T) {K : ℝ} (hK : 0 < K)
    (hlarge : ∀ c ∈ C, K ≤ (c : ℝ)) :
    (∑ c ∈ C, (1 : ℝ) / (c : ℝ)) ≤ (∏ p ∈ T, 1 / (Real.sqrt (p : ℝ) - 1)) / Real.sqrt K := by
  calc
    (∑ c ∈ C, (1 : ℝ) / (c : ℝ)) ≤ ∑ c ∈ C, (1 / Real.sqrt (c : ℝ)) * (1 / Real.sqrt K) := by
      refine Finset.sum_le_sum fun c hc => ?_
      have hle : 1 / Real.sqrt (c : ℝ) ≤ 1 / Real.sqrt K :=
        one_div_le_one_div_of_le (Real.sqrt_pos.mpr hK) (Real.sqrt_le_sqrt (hlarge c hc))
      calc
        (1 : ℝ) / (c : ℝ) = (1 / Real.sqrt (c : ℝ)) * (1 / Real.sqrt (c : ℝ)) := by
          rw [one_div_mul_one_div, ← pow_two, Real.sq_sqrt (Nat.cast_nonneg c)]
        _ ≤ _ := mul_le_mul_of_nonneg_left hle (div_nonneg zero_le_one (Real.sqrt_nonneg _))
    _ = (∑ c ∈ C, 1 / Real.sqrt (c : ℝ)) * (1 / Real.sqrt K) := by rw [Finset.sum_mul]
    _ ≤ (∏ p ∈ T, 1 / (Real.sqrt (p : ℝ) - 1)) * (1 / Real.sqrt K) :=
      mul_le_mul_of_nonneg_right (sum_sqrt_reciprocal T C hT hC)
        (div_nonneg zero_le_one (Real.sqrt_nonneg _))
    _ = _ := (div_eq_mul_one_div _ _).symm


end A360519TargetTail

/-! Choose the concrete rank floor and the exclusion bounds used by the
finite exchange. A square-root lower bound for prime counts is sufficient. -/

namespace A360519RankParameters

open Filter
open A360519PrimeFrontPolynomial A360519ChebyshevPrimeCounting

noncomputable def threshold (X : ℝ) : ℕ := ⌊(Real.log X) ^ 3⌋₊
noncomputable def scale (X : ℝ) : ℕ := ⌊(Real.log (Real.log X)) ^ 4⌋₊
noncomputable def budget (X : ℝ) : ℕ := ⌊12 * Real.log X⌋₊
noncomputable def rankFloor (X : ℝ) : ℕ := (threshold X).primeCounting

theorem eventually_threshold_atLeast (R : ℕ) :
    ∀ᶠ X : ℝ in atTop, R ≤ threshold X := by
  have h := Real.tendsto_log_atTop.eventually (eventually_ge_atTop ((R : ℝ) + 1))
  filter_upwards [h] with X hX
  have hy : (1 : ℝ) ≤ Real.log X := by linarith [Nat.cast_nonneg (α := ℝ) R]
  have hc : (R : ℝ) ≤ (Real.log X) ^ 3 :=
    (show (R : ℝ) ≤ Real.log X by linarith).trans (le_self_pow₀ hy (by decide))
  exact (Nat.le_floor_iff (pow_nonneg (zero_le_one.trans hy) 3)).mpr hc

theorem eventually_rankFloor_ge (M : ℝ) (hM : 0 < M) :
    ∀ᶠ X : ℝ in atTop, M * Real.log X ≤ (rankFloor X : ℝ) := by
  obtain ⟨A, hA⟩ := eventually_atTop.mp eventually_le_primeCounting_sq
  have hy := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (M ^ 2 + 1))
  filter_upwards [eventually_threshold_atLeast A, hy] with X hX hlarge
  let y := Real.log X
  change M ^ 2 + 1 ≤ y at hlarge
  have hy1 : 1 ≤ y := by linarith [sq_nonneg M]
  have hy2 : 1 ≤ y ^ 2 := by nlinarith
  have hfloor : y ^ 3 < (threshold X : ℝ) + 1 := Nat.lt_floor_add_one _
  have hmul := mul_le_mul_of_nonneg_right hlarge (sq_nonneg y)
  have hlow : (M * y) ^ 2 ≤ (threshold X : ℝ) := by nlinarith only [hmul, hy2, hfloor]
  have hcount : (threshold X : ℝ) ≤ (rankFloor X : ℝ) ^ 2 := by
    exact_mod_cast hA _ hX
  exact le_of_pow_le_pow_left₀ (n := 2) (by decide) (Nat.cast_nonneg _) (hlow.trans hcount)

theorem eventually_scale_le_log :
    ∀ᶠ X : ℝ in atTop, (scale X : ℝ) ≤ Real.log X := by
  have h := Asymptotics.isLittleO_iff.mp
    (isLittleO_log_rpow_rpow_atTop (s := (1 : ℝ)) 4 (by norm_num)) (show (0 : ℝ) < 1 by norm_num)
  have hl := Real.tendsto_log_atTop.eventually h
  have hpos := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (0 : ℝ))
  filter_upwards [hl, hpos] with X hx hy
  simp only [Real.rpow_one, one_mul, Real.norm_eq_abs, abs_of_nonneg hy] at hx
  have hx' : (Real.log (Real.log X)) ^ (4 : ℕ) ≤ Real.log X := by
    rw [← Real.rpow_natCast]
    exact (le_abs_self _).trans hx
  exact (Nat.floor_le (by positivity)).trans hx'

theorem rank_floor_bound {X : ℝ} {r : ℕ} (hr : threshold X < r) :
    rankFloor X ≤ r.primeCounting := Nat.monotone_primeCounting hr.le

theorem eventually_integer_rank_growth :
    ∀ᶠ X : ℝ in atTop, ∀ r d : ℕ, threshold X < r → 2 ≤ d → d ≤ scale X →
      64 * d * r.primeCounting < 100 * (d * r).primeCounting := by
  filter_upwards [eventually_uniformPrimeRankGrowth] with X hX
  intro r d hr hd hK
  have hrR : (Real.log X) ^ 3 < r :=
    (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast (show threshold X + 1 ≤ r by omega))
  have hdR : (d : ℝ) ≤ (Real.log (Real.log X)) ^ 4 :=
    (Nat.cast_le.mpr hK).trans (Nat.floor_le (by positivity))
  have h := mul_lt_mul_of_pos_left (hX r d hrR hd hdR) (by norm_num : (0 : ℝ) < 100)
  have h' : (64 : ℝ) * (d : ℝ) * (r.primeCounting : ℝ) <
      100 * ((d * r).primeCounting : ℝ) := by
    linarith only [h]
  exact_mod_cast h'

theorem forbidden_card_le_budget {X : ℝ} {D : ℕ} (hX : 1 ≤ X) (hD : 0 < D)
    (hcap : (D : ℝ) ≤ X ^ (6 : ℕ)) :
    D.primeFactors.card ≤ budget X := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log (2 : ℝ) := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    exact h
  have hD2 : (2 : ℝ) ^ D.primeFactors.card ≤ (D : ℝ) := by
    exact_mod_cast A360519ModulusGrowth.two_pow_count_le hD
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ D.primeFactors.card) (hD2.trans hcap)
  rw [Real.log_pow, Real.log_pow] at hlog
  change _ ≤ (6 : ℝ) * Real.log X at hlog
  have hl := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg D.primeFactors.card)
  have hf : (D.primeFactors.card : ℝ) ≤ 12 * Real.log X := by linarith only [hlog, hl]
  exact (Nat.le_floor_iff (mul_nonneg (by norm_num) (Real.log_nonneg hX))).mpr hf

/-- The largest eliminated and reverse-window weights fit a prescribed
positive rational margin for all sufficiently large proper-record heights. -/
theorem eventually_weight_errors {β : ℚ} (hβ : 0 < β) :
    ∀ᶠ X : ℝ in atTop, 0 < rankFloor X ∧
      2 * ((budget X : ℚ) + 1) / (rankFloor X : ℚ) ≤ β / 200 ∧
      64 * (scale X : ℚ) / (100 * (rankFloor X : ℚ)) ≤ 1 / (63 * 200 : ℚ) := by
  let βR : ℝ := (β : ℝ)
  have hβR : 0 < βR := Rat.cast_pos.mpr hβ
  let M : ℝ := 8065 + 5200 / βR
  have hM : 0 < M := by dsimp [M]; positivity
  have hM₁ : 5200 / βR ≤ M := by dsimp [M]; linarith
  have hM₂ : 8064 ≤ M := by
    have h : 0 ≤ (5200 : ℝ) / βR := div_nonneg (by norm_num) hβR.le
    dsimp [M]
    linarith only [h]
  have hy := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))
  filter_upwards [eventually_rankFloor_ge M hM, eventually_scale_le_log, hy] with X hI hK hy
  let y := Real.log X
  let I := rankFloor X
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  have hIR : (0 : ℝ) < I := (mul_pos hM hy0).trans_le hI
  have hB : (budget X : ℝ) ≤ 12 * y := Nat.floor_le (by positivity)
  have hmult : 26 ≤ (βR / 200) * M := by
    have h := (div_le_iff₀ hβR).mp hM₁
    linarith only [h]
  have hO : 2 * ((budget X : ℝ) + 1) / (I : ℝ) ≤ βR / 200 := by
    apply (div_le_iff₀ hIR).mpr
    calc
      _ ≤ 26 * y := by linarith only [hB, hy]
      _ ≤ ((βR / 200) * M) * y := mul_le_mul_of_nonneg_right hmult hy0.le
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hI (by positivity)
  have hR : 64 * (scale X : ℝ) / (100 * (I : ℝ)) ≤ 1 / (63 * 200 : ℝ) := by
    apply (div_le_iff₀ (by positivity)).mpr
    have h := (mul_le_mul_of_nonneg_right hM₂ hy0.le).trans hI
    linarith only [h, hK]
  refine ⟨by exact_mod_cast hIR, ?_, ?_⟩
  · apply (Rat.cast_le (K := ℝ)).mp
    simpa [I, βR] using hO
  · apply (Rat.cast_le (K := ℝ)).mp
    simpa [I] using hR


end A360519RankParameters

/-! Bound full rows whose exact target part exceeds the log-log cutoff. -/

namespace A360519OversizedParts

open Finset A360519Verified A360519Verified.Registered
open A360519ConcreteRows A360519ExchangeFactors A360519UnsuitableCounts A360519ConcreteIncoming
open A360519RankParameters

noncomputable def coefficient (T : Finset ℕ) : ℝ :=
  ∏ p ∈ T, 1 / (Real.sqrt (p : ℝ) - 1)

theorem coefficient_nonneg {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    0 ≤ coefficient T := by
  apply Finset.prod_nonneg
  intro p hp
  have hpR : (1 : ℝ) < p := by exact_mod_cast (hT p hp).one_lt
  have h := Real.sqrt_lt_sqrt zero_le_one hpR
  rw [Real.sqrt_one] at h
  exact div_nonneg zero_le_one (sub_nonneg.mpr h.le)

theorem oversized_count {T F : Finset ℕ} {X : ℕ} (hLog : 0 < Real.log (Real.log (X : ℝ)))
    (hT : ∀ p ∈ T, p.Prime)
    (hFull : ∀ n ∈ F, T ⊆ (source n).primeFactors)
    (hCap : ∀ n ∈ F, source n ≤ X) :
    ((largePartRows T (scale X) F).card : ℝ) ≤
      coefficient T * (X : ℝ) / (Real.log (Real.log X)) ^ 2 := by
  let L := Real.log (Real.log (X : ℝ))
  let K := scale X
  let S := (largePartRows T K F).image source
  let C := (boundedParts T X).filter (K < ·)
  have hinj : Function.Injective source := fun _ _ h =>
    Nat.add_right_cancel (greedy_injective (by omega) (by omega) h)
  have hcard : S.card = (largePartRows T K F).card := Finset.card_image_of_injective _ hinj
  have hC : ∀ c ∈ C, c ≠ 0 ∧ c.primeFactors = T := by
    intro c hc
    obtain ⟨h1, _, hT⟩ := mem_boundedParts.mp (Finset.mem_filter.mp hc).1
    exact ⟨by omega, hT⟩
  have count := A360519DivisorFibers.card_le_sum_reciprocal (s := S) (C := C) (N := X)
    (targetPart T) (fun c hc => Nat.pos_of_ne_zero (hC c hc).1) <| by
    intro v hv
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hnF, hnK⟩ := Finset.mem_filter.mp hn
    have hf0 := source_ne_zero n
    have hsplit := split_parts (T := T) hf0
    have hdvd : targetPart T (source n) ∣ source n := ⟨outsidePart T (source n), hsplit.symm⟩
    have hc0 : targetPart T (source n) ≠ 0 := by
      intro he
      exact hf0 (by rw [← hsplit, he, zero_mul])
    have hcT : (targetPart T (source n)).primeFactors = T := by
      rw [targetPart_support, Finset.inter_eq_right.mpr (hFull n hnF)]
    refine ⟨Nat.pos_of_ne_zero hf0, hCap n hnF, hdvd, Finset.mem_filter.mpr ⟨?_, hnK⟩⟩
    exact mem_boundedParts.mpr ⟨Nat.pos_of_ne_zero hc0,
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hf0) hdvd).trans (hCap n hnF), hcT⟩
  have hcount : (S.card : ℝ) ≤ (X : ℝ) * ∑ c ∈ C, (1 : ℝ) / (c : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr count
    simpa only [Rat.cast_mul, Rat.cast_sum, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using h
  have hlarge : ∀ c ∈ C, L ^ 4 ≤ (c : ℝ) := by
    intro c hc
    have hkc : K + 1 ≤ c := (Finset.mem_filter.mp hc).2
    exact ((Nat.lt_floor_add_one (L ^ 4)).trans_le (by exact_mod_cast hkc)).le
  have htail := A360519TargetTail.sum_reciprocal_tail T C hT hC
    (show 0 < L ^ 4 from pow_pos hLog _) hlarge
  have hsqrt : Real.sqrt (L ^ 4) = L ^ 2 := by
    rw [show L ^ 4 = (L ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg L)]
  rw [hsqrt] at htail
  rw [← hcard]
  calc
    _ ≤ (X : ℝ) * ∑ c ∈ C, (1 : ℝ) / (c : ℝ) := hcount
    _ ≤ (X : ℝ) * (coefficient T / L ^ 2) :=
      mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg _)
    _ = _ := by rw [← mul_div_assoc, mul_comm (X : ℝ)]


end A360519OversizedParts

/-! The reciprocal mean on the exact prime window used in the A360519 sieve. -/

namespace A360519ReciprocalWindow

open Filter A360519ReciprocalPrimes

/-- For the prime window `(log(X)^3, X^(1/8)]`, the reciprocal mean is eventually
between `log(log X)/16` and `3 * log(log X)`. -/
theorem eventually_sieve_window_mean_bounds :
    ∀ᶠ x : ℝ in atTop,
      let L := Real.log (Real.log x)
      let μ := reciprocalPrimeWindow ((Real.log x) ^ (3 : ℕ)) (x ^ (1 / 8 : ℝ))
      L / 16 ≤ μ ∧ μ ≤ 3 * L := by
  have hYTop : Tendsto (fun x : ℝ => (Real.log x) ^ (3 : ℕ)) atTop atTop :=
    (tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp Real.tendsto_log_atTop
  have hLTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [hYTop.eventually eventually_reciprocalPrimeWindow_bounds,
    eventually_ge_atTop (2 : ℝ), hLTop.eventually (eventually_ge_atTop (1 : ℝ)),
    hLTop.eventually (eventually_ge_atTop (4 * Real.log 24 + 24))] with x hWindow hx2 hL1 hLlarge
  let L := Real.log (Real.log x)
  let Y := (Real.log x) ^ (3 : ℕ)
  let Z := x ^ (1 / 8 : ℝ)
  change (1 : ℝ) ≤ L at hL1
  change 4 * Real.log 24 + 24 ≤ L at hLlarge
  change L / 16 ≤ reciprocalPrimeWindow Y Z ∧ reciprocalPrimeWindow Y Z ≤ 3 * L
  have hx1 : (1 : ℝ) < x := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) hx2
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hLpos : 0 < L := zero_lt_one.trans_le hL1
  have hYpos : 0 < Y := pow_pos hlogx _
  have hZpos : 0 < Z := Real.rpow_pos_of_pos hx0 _
  have hYLog : Real.log Y = 3 * L := by
    simpa only [Y, L, Nat.cast_ofNat] using Real.log_pow (Real.log x) 3
  have hZLog : Real.log Z = Real.log x / 8 := by
    dsimp only [Z]
    rw [Real.log_rpow hx0]
    ring
  have hlogYpos : 0 < Real.log Y := by
    rw [hYLog]
    exact mul_pos (by norm_num) hLpos
  have hlogZpos : 0 < Real.log Z := by
    rw [hZLog]
    exact div_pos hlogx (by norm_num)
  have hYLogLog : Real.log (Real.log Y) = Real.log 3 + Real.log L := by
    rw [hYLog, Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hLpos.ne']
  have hZLogLog : Real.log (Real.log Z) = L - Real.log 8 := by
    rw [hZLog, Real.log_div hlogx.ne' (by norm_num : (8 : ℝ) ≠ 0)]
  have hLog24 : Real.log 24 = Real.log 3 + Real.log 8 := by
    calc
      Real.log 24 = Real.log ((3 : ℝ) * 8) := congrArg Real.log (by norm_num)
      _ = _ := Real.log_mul (by norm_num) (by norm_num)
  have hIncrement : Real.log (Real.log Z) - Real.log (Real.log Y) =
      L - Real.log L - Real.log 24 := by
    rw [hYLogLog, hZLogLog, hLog24]
    ring
  have hLogL : Real.log L ≤ L / 2 := by
    have hLog2 : Real.log 2 ≤ 1 := by
      convert Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) using 1
      norm_num
    have hhalf := Real.log_le_sub_one_of_pos (div_pos hLpos (by norm_num : (0 : ℝ) < 2))
    rw [Real.log_div hLpos.ne' (by norm_num)] at hhalf
    linarith only [hLog2, hhalf]
  have hLog24Nonneg : 0 ≤ Real.log 24 := Real.log_nonneg (by norm_num)
  have hIncrementLo :
      L / 2 - Real.log 24 ≤ Real.log (Real.log Z) - Real.log (Real.log Y) := by
    rw [hIncrement]
    linarith only [hLogL]
  have hIncrementHi : Real.log (Real.log Z) - Real.log (Real.log Y) ≤ L := by
    rw [hIncrement]
    linarith only [Real.log_nonneg hL1, hLog24Nonneg]
  have hLogLog : Real.log (Real.log Y) ≤ Real.log (Real.log Z) := by
    linarith only [hIncrementLo, hLlarge, hLog24Nonneg]
  have hYZ : Y ≤ Z :=
    (Real.log_le_log_iff hYpos hZpos).mp ((Real.log_le_log_iff hlogYpos hlogZpos).mp hLogLog)
  have hBounds :
      (1 / 4 : ℝ) * (Real.log (Real.log Z) - Real.log (Real.log Y)) - 3 / 2 ≤
          reciprocalPrimeWindow Y Z ∧
        reciprocalPrimeWindow Y Z ≤
          (3 / 2 : ℝ) * (Real.log (Real.log Z) - Real.log (Real.log Y)) + 3 / 2 :=
    hWindow Z hYZ
  obtain ⟨hLower, hUpper⟩ := hBounds
  exact ⟨by linarith only [hLower, hIncrementLo, hLlarge],
    by linarith only [hUpper, hIncrementHi, hL1]⟩


end A360519ReciprocalWindow

/-! Close the exact registered [1,6] greedy-sequence theorem by excluding
infinitely many covered episode starts for an omitted target. -/

namespace A360519Saturation

open Finset Filter
open A360519Verified A360519Verified.Registered A360519Verified.Exchange
open A360519EpisodeAdapter A360519EpisodeHeights A360519EpisodeBalance A360519EpisodePrimeFront
open A360519EpisodeDebuts A360519RecordScales A360519RankParameters
open A360519ConcreteRows A360519ExchangeFactors A360519SourceRows A360519OutgoingWeights
open A360519UnsuitableCounts A360519OversizedParts A360519FullCount

private theorem protected_for_full {m start n : ℕ}
    (hfree : ¬ IsCovered m start) (hb : ∀ i, start ≤ i → ¬ Local i m)
    (hstart : start ≤ n) (hne : ∃ t, primeSupport m t) (hfull : IsFull m (n + 2)) :
    ∃ h, Protected m.primeFactors (source n) (a (n + 2)) h := by
  obtain ⟨h, hf, hT, hprev⟩ := full_protected_prime
    (full_predecessor_free_or_full hfree hb (by omega) hne hfull)
  refine ⟨h, hf, hT, ?_⟩
  rcases hprev with ⟨hno, hhost⟩ | ⟨hall, hfresh⟩
  · exact Or.inl ⟨Finset.disjoint_left.mpr (fun t hhost' hmem => hno ⟨t, hmem, hhost'⟩), hhost⟩
  · exact Or.inr ⟨hall, hfresh⟩

private theorem large_record {m p : ℕ} (hp : p.Prime)
    (hrec : A360519Episodes.Cofinal (ProperRecord m)) (start B : ℕ) :
    ∃ n, start ≤ n ∧ ProperRecord m (n + 2) ∧
      p + 1 ≤ term (n + 2) ∧ B ≤ p * term (n + 2) := by
  obtain ⟨L, hL⟩ := A360519Episodes.eventually_no_bounded_occurrences term
    (@term_injective) (fun j => term j < max B (p + 1)) (max B (p + 1)) (fun _ h => h)
  obtain ⟨k, hk, hkrec⟩ := hrec (max L (start + 2))
  let n := k - 2
  have he : n + 2 = k := by dsimp [n]; omega
  have hH : max B (p + 1) ≤ term k := Nat.le_of_not_gt (hL k (by omega))
  have hB : B ≤ p * term k := (le_max_left _ _).trans
    (hH.trans (Nat.le_mul_of_pos_left (term k) hp.pos))
  refine ⟨n, by dsimp [n]; omega, ?_, ?_, ?_⟩ <;> rw [he]
  · exact hkrec
  · exact (le_max_right _ _).trans hH
  · exact hB

theorem finite_episode_starts (m : ℕ) (hm : InC m) (hom : ∀ n, term n ≠ m) :
    A360519Episodes.Eventually (fun i => ¬ Starts m i) := by
  classical
  by_contra hnot
  have hcof : A360519Episodes.Cofinal (Starts m) := by
    intro N
    by_contra! he
    exact hnot ⟨N, he⟩
  have hT : 2 ≤ m.primeFactors.card := hm.resolve_left (omitted_ne_one hom)
  have hpq_exists : ∃ p q, primeSupport m p ∧ primeSupport m q ∧ p < q := by
    obtain ⟨p, q, hp, hq, hne⟩ := Finset.one_lt_card_iff.mp hT
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨p, q, hp, hq, h⟩
    · exact ⟨q, p, hq, hp, h⟩
  obtain ⟨p, q, hp, hq, hpq⟩ := hpq_exists
  obtain ⟨cut, hcut⟩ := omitted_eventually_blocked hom
  obtain ⟨start, hstartCut, hstart⟩ := hcof cut
  have hfree := hstart.1
  have hb : ∀ i, start ≤ i → ¬ Local i m := fun i hi => hcut i (hstartCut.trans hi)
  have hrec := proper_records_cofinal_of_omission_and_cofinal_starts hm hom hcof
  obtain ⟨C, hC⟩ := prefixHeight_at_record
  obtain ⟨b, hbpos, hFcount⟩ := eventually_record_full_count hfree hb hp hq hpq.ne
  let T := m.primeFactors
  let A := coefficient T + (1 + 46 * 32 ^ 4)
  let β := incomingRate p q
  have hβ : 0 < β := by
    have hpQ : (1 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    have hqQ : (1 : ℚ) < q := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_lt
    dsimp [β, incomingRate]
    exact one_div_pos.mpr (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hpQ)) (sub_pos.mpr hqQ))
  have hA : 0 ≤ A := add_nonneg
    (coefficient_nonneg (fun _ h => Nat.prime_of_mem_primeFactors h)) (by positivity)
  have hcast : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLogLog := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  let B₀ := max m (max 6 (max (prefixHeight (start + 2)) (C + (p + 5) ^ 4)))
  have hevent : ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, start ≤ n →
      ProperRecord m (n + 2) → p + 1 ≤ term (n + 2) → X = p * term (n + 2) →
      B₀ ≤ X → False := by
    filter_upwards [hFcount,
      hcast.eventually (A360519RelativeCounts.eventually_good_count_bounds start hbpos hA),
      hcast.eventually A360519ReciprocalWindow.eventually_sieve_window_mean_bounds,
      hcast.eventually (hLogLog.eventually (eventually_ge_atTop (3168 : ℝ))),
      hcast.eventually (eventually_threshold_atLeast (T.sup id)),
      hcast.eventually eventually_integer_rank_growth, hcast.eventually (eventually_weight_errors hβ)]
      with X hFull hRelative hμ hL hY hgrowth hweights
    change (3168 : ℝ) ≤ Real.log (Real.log (X : ℝ)) at hL
    intro n hn hrecord hH hXeq hXmin
    let F := priorFullRows m start (n + 2)
    let Y := threshold X
    let K := scale X
    let S := goodFullRows T Y K F
    have hX6 : 6 ≤ X := by dsimp [B₀] at hXmin; omega
    have hXpos : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
    have hXm : m ≤ X := by dsimp [B₀] at hXmin; omega
    have hEarly : prefixHeight (start + 2) ≤ X := by dsimp [B₀] at hXmin; omega
    have hConstant : C + (p + 5) ^ 4 ≤ X := by dsimp [B₀] at hXmin; omega
    have hpX : p ≤ X := by
      rw [hXeq]
      exact Nat.le_mul_of_pos_right _ (by omega)
    have hHeight : prefixHeight (n + 3) ≤ X ^ 5 := by
      rw [hXeq] at hX6 hpX hEarly hConstant ⊢
      exact hC m start (n + 2) p q (by omega) hfree hb hrecord hp hq hpq.ne
        hX6 hpX hEarly hConstant
    have hF : b * (X : ℝ) / (Real.log (Real.log (X : ℝ))) ^ (3 / 2 : ℝ) ≤ F.card :=
      hFull n hn hrecord.1 hXeq hH (record_modulus_le hXm hHeight)
    have hInfo (j : ℕ) (hj : j ∈ F) :
        start ≤ j ∧ j + 2 < n + 2 ∧ IsFull m (j + 2) := by
      obtain ⟨hI, hfull⟩ := Finset.mem_filter.mp hj
      have hi := Finset.mem_Ico.mp hI
      exact ⟨hi.1, by omega, hfull⟩
    have hFcap (j : ℕ) (hj : j ∈ F) : source j ≤ X := by
      obtain ⟨hstartJ, hk, hfull⟩ := hInfo j hj
      change term (j + 2) ≤ X
      rw [hXeq]
      exact (A360519RecordPrefix.full_lt_scaled_record hfree hb hrecord hp hq hpq.ne
        (by omega) hk.le hfull).le
    have hFfull (j : ℕ) (hj : j ∈ F) : T ⊆ (source j).primeFactors :=
      (hInfo j hj).2.2
    have hYS : ∀ t ∈ T, t ≤ Y := fun _ ht => (Finset.le_sup (f := id) ht).trans hY
    have hSF : S ⊆ F := Finset.filter_subset _ _
    have hs (j : ℕ) (hj : j ∈ S) : Suitable T Y K j := (Finset.mem_filter.mp hj).2
    have hearlyProtect (j : ℕ) (hj : j ∈ F) : ∃ r, Protected T (source j) (a (j + 2)) r :=
      protected_for_full hfree hb (hInfo j hj).1 ⟨p, hp⟩ (hInfo j hj).2.2
    let protect (j : ℕ) := if h : j ∈ F then Classical.choose (hearlyProtect j h) else 0
    have hprotect (j : ℕ) (hj : j ∈ S) : Protected T (source j) (a (j + 2)) (protect j) := by
      dsimp [protect]
      rw [dif_pos (hSF hj)]
      exact Classical.choose_spec (hearlyProtect j (hSF hj))
    obtain ⟨hI, hout, hin⟩ := hweights
    have hforbid (j : ℕ) (hj : j ∈ S) (r : ℕ) (hr : r ∈ eligible Y protect j) :
        (forbidden T j r).card ≤ budget X := by
      let v := retained T j r
      obtain ⟨hf, _, _⟩ := canonical_row (hs j hj) hYS (Finset.mem_erase.mp hr).2
      have hv0 : v ≠ 0 := fun he => source_ne_zero j (by rw [hf, show retained T j r = 0 from he]; simp)
      have hvd : v ∣ source j := by
        rw [hf]
        exact (dvd_mul_left v (part T j)).trans (dvd_mul_right _ r)
      have hvX := (Nat.le_of_dvd (Nat.pos_of_ne_zero (source_ne_zero j)) hvd).trans (hFcap j (hSF hj))
      have hj' := (hInfo j (hSF hj)).2.1
      have hPrev := (term_le_prefixHeight (k := n + 3) (j := j) (by omega)).trans hHeight
      let D := term j * v
      have hDpos : 0 < D := Nat.pos_of_ne_zero (mul_ne_zero (term_ne_zero j) hv0)
      have hDcap : D ≤ X ^ 6 := forbidden_modulus_le hPrev hvX
      exact (forbidden_card_le D).trans (forbidden_card_le_budget hXpos.le hDpos (by exact_mod_cast hDcap))
    have hLpos : 0 < Real.log (Real.log (X : ℝ)) := by linarith only [hL]
    have hTooLarge := oversized_count hLpos (fun _ h => Nat.prime_of_mem_primeFactors h)
      hFfull hFcap
    have hOthers := unsuitable_count_on_exact_window T F X K hXpos le_rfl hL
      hFfull hFcap hμ.1 hμ.2
    have hBad : ((F.card - S.card : ℕ) : ℝ) ≤ A * (X : ℝ) / (Real.log (Real.log X)) ^ 2 := by
      have hsum : coefficient T * (X : ℝ) / (Real.log (Real.log X)) ^ 2 +
            (1 + 46 * 32 ^ 4) * (X : ℝ) / (Real.log (Real.log X)) ^ 2 =
          A * (X : ℝ) / (Real.log (Real.log X)) ^ 2 := by
        dsimp only [A]
        ring
      exact hOthers.trans ((add_le_add_left hTooLarge _).trans_eq hsum)
    obtain ⟨hcutoff, hgood⟩ := hRelative F.card S.card (Finset.card_le_card hSF) hF hBad
    exact A360519FiniteContradiction.no_suitable_exchange hT hp hq hpq hfree hb hYS hSF
      hs hprotect hgrowth hI (fun _ _ hr => rank_floor_bound hr) hforbid hcutoff hgood hout hin
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
  obtain ⟨n, hn, hrecord, hH, hB⟩ :=
    large_record (Nat.prime_of_mem_primeFactors hp) hrec start (max N B₀)
  exact hN _ ((le_max_left _ _).trans hB) n hn hrecord hH rfl ((le_max_right _ _).trans hB)

theorem registered_root :
    (∀ m, InC m ↔ ∃ n, 1 ≤ n ∧ a n = m) ∧
      (∀ i j, 1 ≤ i → 1 ≤ j → a i = a j → i = j) :=
  main_of_episode_exclusion finite_episode_starts


end A360519Saturation

namespace A360519StatementBridge

private theorem next_agrees (l : List ℕ) :
    A360519Verified.Registered.next l = OMA.S_oeis_a360519.next l := by
  cases l with
  | nil => rfl
  | cons x l => cases l <;> rfl

private theorem build_agrees (n : ℕ) :
    A360519Verified.Registered.build n = OMA.S_oeis_a360519.build n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [A360519Verified.Registered.build, OMA.S_oeis_a360519.build, ih, next_agrees]

private theorem sequence_agrees (n : ℕ) :
    A360519Verified.Registered.a n = OMA.S_oeis_a360519.a n := by
  unfold A360519Verified.Registered.a OMA.S_oeis_a360519.a
  rw [build_agrees]

private theorem membership_agrees (n : ℕ) :
    A360519Verified.Registered.InC n = OMA.S_oeis_a360519.InC n := rfl

end A360519StatementBridge

theorem OMA.rootSolution_oeis_a360519 : type_of% @OMA.S_oeis_a360519.main := by
  simpa only [A360519StatementBridge.sequence_agrees, A360519StatementBridge.membership_agrees]
    using A360519Saturation.registered_root

-- Step proof (proverF2r for @YevhenDiachenko0): a direct consequence of the copied root theorem.
theorem OMA.solution : OMA.R_oeis_a360519_R1.H1 :=
  OMA.rootSolution_oeis_a360519.1
