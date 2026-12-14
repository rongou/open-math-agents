import OMAStatements.S_oeis_a280074
import Mathlib

/-!
OEIS A280074. Credit: @ddanila. Source: https://oeis.org/A280074
The mixed run and the prime assignment idea are from @wzwzwz9394,
Left to Solve desk note #2444302. H1 is checked separately by Lucas
certificates. H2 separates nearby eighth powers by CRT. H3 is the
remaining finite exclusion. No minimality of the mixed run is needed.
No assumption is made that an equal-signature run exists.

Any eight consecutive positive integers include one with 2-adic
valuation 2 and one with valuation e ≥ 3. If all signatures agree,
both orders occur at every position. The eight primes of order e
must be distinct. For e ≥ 8 at least two are in [17,500]. Pick a third prime ≥ 5.
By H2 the larger of the first two multiples is too far from either
a multiple of 256 or a multiple of the eighth power of the third prime.
The block must contain both.
-/

namespace OMA.R_oeis_a280074_R2
open OMA.S_oeis_a280074 Finset

def H1 : Prop :=
  (∀ i : ℕ, i < 8 → sd (15629706728408103441368+i) = 270) ∧
  sig 15629706728408103441368 ≠ sig (15629706728408103441368+4)

def H2 : Prop :=
  ∀ p q r : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → r ≠ p → r ≠ q →
    17 ≤ p → 17 ≤ q → 5 ≤ r → p ≤ 500 → q ≤ 500 → r ≤ 500 →
  ∀ t d : ℕ, 1 ≤ d → d ≤ 7 → t+d ≤ 15629706728408103441375 →
    p^8 ∣ t+d → q^8 ∣ t →
    (7 < (t+d)%256 ∧ (t+d)%256 + 7 < 256) ∨
    (7 < (t+d)%(r^8) ∧ (t+d)%(r^8) + 7 < r^8)

def H3 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k < 15629706728408103441368 →
  ∀ e : ℕ, 3 ≤ e → e ≤ 7 →
  ∀ p : Fin 8 → ℕ, Function.Injective p →
    (∀ i, (p i).Prime ∧ (k+i.val).factorization (p i) = e ∧
      ∃ q : ℕ, q.Prime ∧ (k+i.val).factorization q = 2) →
    ∃ j : ℕ, j < 8 ∧ sig (k+j) ≠ sig k

theorem member {x e : ℕ} (h : e ∈ sig x) :
    ∃ p : ℕ, p.Prime ∧ x.factorization p = e := by
  obtain ⟨p,hp,he⟩ := Multiset.mem_map.mp h
  exact ⟨p, (Nat.mem_primeFactors.mp (show p ∈ x.primeFactors from hp)).1, he⟩

theorem orders {k : ℕ} (hk : 1 ≤ k)
    (run : ∀ i : ℕ, i < 8 → sig (k+i) = sig k) :
    2 ∈ sig k ∧ ∃ j : Fin 8, (k+j.val).factorization 2 ∈ sig k ∧ 3 ≤ (k+j.val).factorization 2 := by
  have two := Nat.prime_two
  have atPos (i : ℕ) (hi : i < 8) (hd : 2 ∣ k+i) : (k+i).factorization 2 ∈ sig k := by
    rw [← run i hi]
    exact Multiset.mem_map.mpr ⟨2, Nat.mem_primeFactors.mpr ⟨two, hd, by omega⟩, rfl⟩
  let i := (12 - k%8)%8
  let j := (8 - k%8)%8
  have ia : i < 8 := Nat.mod_lt _ (by decide)
  have ja : j < 8 := Nat.mod_lt _ (by decide)
  have hi : (k+i)%8 = 4 := by unfold i; omega
  have hj : (k+j)%8 = 0 := by unfold j; omega
  have a : 2 ≤ (k+i).factorization 2 :=
    (two.pow_dvd_iff_le_factorization (by omega)).mp (by norm_num; omega)
  have b : ¬ 3 ≤ (k+i).factorization 2 := by
    rw [← two.pow_dvd_iff_le_factorization (by omega)]
    norm_num
    omega
  have c := atPos i ia (by omega)
  rw [show (k+i).factorization 2 = 2 by omega] at c
  exact ⟨c, ⟨j, ja⟩, atPos j ja (by omega),
    (two.pow_dvd_iff_le_factorization (by omega)).mp (by norm_num; omega)⟩

theorem near {x y m : ℕ} (a : x ≤ y+7) (b : y ≤ x+7) (d : m ∣ y) :
    ¬ (7 < x%m ∧ x%m + 7 < m) := by
  rintro ⟨hl,hu⟩
  have eq := Nat.mod_add_div x m
  obtain ⟨w,rfl⟩ := d
  rcases le_or_gt w (x/m) with h | h
  · have := Nat.mul_le_mul_left m h
    omega
  · have := Nat.mul_le_mul_left m (show x/m + 1 ≤ w by omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    omega

theorem bound (crt : H2) {k e : ℕ} (hk : 1 ≤ k) (lt : k < 15629706728408103441368)
    (j : Fin 8) (ej : (k+j.val).factorization 2 = e)
    (p : Fin 8 → ℕ) (inj : Function.Injective p)
    (hp : ∀ i, (p i).Prime ∧ (k+i.val).factorization (p i) = e ∧
      ∃ q : ℕ, q.Prime ∧ (k+i.val).factorization q = 2) : e ≤ 7 := by
  by_contra! h
  have two : 256 ∣ k+j.val :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (k := 8) (by omega)).mpr (by omega)
  have div (i : Fin 8) : p i^8 ∣ k+i.val :=
    ((hp i).1.pow_dvd_iff_le_factorization (by omega)).mpr (by rw [(hp i).2.1]; omega)
  have cap (i : Fin 8) : p i ≤ 500 := by
    obtain ⟨pi, ei, q, pq, eq⟩ := hp i
    have co := (Nat.coprime_primes pi pq).mpr (show p i ≠ q by
      intro heq
      rw [heq] at ei
      omega)
    have dvd : p i ^ 8 * q^2 ∣ k+i.val := (co.pow 8 2).mul_dvd_of_dvd_of_dvd (div i)
      ((pq.pow_dvd_iff_le_factorization (by omega)).mpr eq.ge)
    by_contra! bad
    have low := Nat.mul_le_mul (Nat.pow_le_pow_left (show 501 ≤ p i by omega) 8)
      (Nat.pow_le_pow_left pq.two_le 2)
    have := Nat.le_of_dvd (by omega) dvd
    omega
  have separate (a b : Fin 8) (ha : 17 ≤ p a) (hb : 17 ≤ p b) (ab : b < a) : False := by
    have eq : k+b.val+(a.val-b.val) = k+a.val := by omega
    have third : ∃ c, 5 ≤ p c ∧ p c ≠ p a ∧ p c ≠ p b := by
      by_contra! h
      have sub : univ.image p ⊆ insert (p a) (insert (p b) (range 5)) := by
        intro x hx
        obtain ⟨c,_,rfl⟩ := mem_image.mp hx
        simp only [mem_insert, mem_range]
        by_cases hc : 5 ≤ p c
        · exact or_iff_not_imp_left.mpr fun ne => Or.inl (h c hc ne)
        · omega
      have hc := (card_le_card sub).trans (card_insert_le _ _)
      rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin] at hc
      have lo := card_insert_le (p b) (range 5)
      rw [card_range] at lo
      omega
    obtain ⟨c, hc, ca, cb⟩ := third
    have out := crt (p a) (p b) (p c) (hp a).1 (hp b).1 (hp c).1 (inj.ne ab.ne') ca cb
      ha hb hc (cap a) (cap b) (cap c) (k+b.val) (a.val-b.val)
      (by omega) (by omega) (by omega) (by rw [eq]; exact div a) (div b)
    rw [eq] at out
    rcases out with u | u
    · exact near (x := k+a.val) (by omega) (by omega) two u
    · exact near (x := k+a.val) (by omega) (by omega) (div c) u
  let S := (univ.image p).filter (fun x => 17 ≤ x)
  have small : S.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx, hxl⟩ := mem_filter.mp hx
    obtain ⟨hy, hyl⟩ := mem_filter.mp hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    rcases lt_trichotomy a b with l | rfl | g
    · exact (separate b a hyl hxl l).elim
    · rfl
    · exact (separate a b hxl hyl g).elim
  have sub : univ.image p ⊆ S ∪ (range 17).filter Nat.Prime := by
    intro x hx
    by_cases large : 17 ≤ x
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,large⟩)
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (by omega), (hp i).1⟩)
  have hc := (card_le_card sub).trans (card_union_le _ _)
  rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin,
      show ((range 17).filter Nat.Prime).card = 6 by decide] at hc
  omega

theorem exclude (crt : H2) (test : H3) {k : ℕ} (hk : 1 ≤ k) (lt : k < 15629706728408103441368)
    (run : ∀ i : ℕ, i < 8 → sig (k+i) = sig k) : False := by
  obtain ⟨two,r,mem,he⟩ := orders hk run
  let e := (k+r.val).factorization 2
  change 3 ≤ e at he
  have witnesses (i : Fin 8) := member (x := k+i.val) (e := e) (by rwa [run _ i.isLt])
  choose p hp ep using witnesses
  have inj : Function.Injective p := by
    intro i j eq
    have div (r : Fin 8) : p r ^ 3 ∣ k+r.val :=
      ((hp r).pow_dvd_iff_le_factorization (by omega)).mpr (by rw [ep]; exact he)
    have a := div i
    rw [eq] at a
    have b := div j
    have low : 8 ≤ p j ^ 3 := Nat.pow_le_pow_left (hp j).two_le 3
    apply Fin.ext
    rcases le_total i.val j.val with h | h
    · have hdiv := Nat.dvd_sub b a
      by_contra! hne
      have := Nat.le_of_dvd (by omega) hdiv
      omega
    · have hdiv := Nat.dvd_sub a b
      by_contra! hne
      have := Nat.le_of_dvd (by omega) hdiv
      omega
  have data (i : Fin 8) : (p i).Prime ∧ (k+i.val).factorization (p i) = e ∧
      ∃ q : ℕ, q.Prime ∧ (k+i.val).factorization q = 2 :=
    ⟨hp i, ep i, member (by rwa [run _ i.isLt])⟩
  obtain ⟨j,hj,bad⟩ := test k hk lt e he (bound crt hk lt r rfl p inj data) p inj data
  exact bad (run j hj)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a280074.main := by
  rintro ⟨vals,mixed⟩ crt test
  refine ⟨8, by decide, ?_⟩
  let S := {k : ℕ | 1 ≤ k ∧ ∀ i < 8, sd (k+i) = sd k}
  let T := {k : ℕ | 1 ≤ k ∧ ∀ i < 8, sig (k+i) = sig k}
  have witness : 15629706728408103441368 ∈ S := by
    refine ⟨by decide, fun i hi => (vals i hi).trans ?_⟩
    simpa using (vals 0 (by decide)).symm
  have pos : 1 ≤ sInf S := (Nat.sInf_mem (Set.nonempty_of_mem witness)).1
  change sInf S ≠ sInf T
  intro eq
  have ne : T.Nonempty := by
    by_contra! empty
    rw [eq, empty, Nat.sInf_empty] at pos
    omega
  have entry := Nat.sInf_mem ne
  rw [← eq] at entry
  rcases (Nat.sInf_le witness).eq_or_lt with same | earlier
  · rw [same] at entry
    exact mixed (entry.2 4 (by decide)).symm
  · exact exclude crt test pos earlier entry.2

end OMA.R_oeis_a280074_R2
