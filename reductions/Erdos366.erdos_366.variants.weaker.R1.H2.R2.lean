import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R1
import Mathlib

/-!
Even cubefull numbers are multiples of eight. A pair of consecutive positive
cubefull numbers forces opposite labels at the same integer. The finite
subproblem asks for a consistent labeling through one trillion plus one.
The existence of a finite interval with an unavoidable conflict is equivalent
to the original, unbounded existence question for positive pairs.
-/

namespace OMA.R_Erdos366_erdos_366_variants_weaker_R1_H2_R2

open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/305ce9bb707b48e7fa50bd6cc6c8a2fefbacba94/reductions/Erdos366.erdos_366.variants.weaker.R2.lean#L22-L60 (via LTS Wiki)
private theorem cube_full_factors {n : ℕ} (hn : 0 < n) (hf : Nat.Full 3 n) :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ n = a^3*b^4*c^5 := by
  let e := n.factorization
  let A (p : ℕ) := p ^ (e p / 3 - if e p % 3 = 0 then 0 else 1)
  let B (p : ℕ) := if e p % 3 = 1 then p else 1
  let C (p : ℕ) := if e p % 3 = 2 then p else 1
  let P := n.primeFactors
  have hp (p : ℕ) (h : p ∈ P) := (Nat.mem_primeFactors.mp h).1
  have hpos (p : ℕ) (h : p ∈ P) := (hp p h).pos
  have hA : 0 < ∏ p ∈ P, A p := Finset.prod_pos (fun p h => pow_pos (hpos p h) _)
  have hB : 0 < ∏ p ∈ P, B p := Finset.prod_pos (fun p h => by dsimp [B]; split; exact hpos p h; decide)
  have hC : 0 < ∏ p ∈ P, C p := Finset.prod_pos (fun p h => by dsimp [C]; split; exact hpos p h; decide)
  refine ⟨∏ p ∈ P,A p,∏ p ∈ P,B p,∏ p ∈ P,C p,hA,hB,hC,?_⟩
  rw [← prod_pow,← prod_pow,← prod_pow,← prod_mul_distrib,← prod_mul_distrib]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn.ne']
  change (∏ p ∈ P,p ^ e p) = _
  apply prod_congr rfl
  intro p hpP
  have he : 3 ≤ e p := ((hp p hpP).pow_dvd_iff_le_factorization hn.ne').mp (hf p hpP)
  have hnorm (j : ℕ) (hj : j < 3) (h : e p % 3 = j) :
      e p = (e p/3 - if j=0 then 0 else 1)*3 +
        (if j=1 then 4 else 0) + (if j=2 then 5 else 0) := by
    interval_cases j <;> simp_all <;> omega
  have hmod : e p % 3 < 3 := Nat.mod_lt _ (by norm_num)
  by_cases hz : e p % 3 = 0
  · have h : (e p/3)*3 = e p := by omega
    simp [A,B,C,hz,← pow_mul,h]
  by_cases ho : e p % 3 = 1
  · simp [A,B,C,ho,← pow_mul,← pow_add]
    congr 1
    have h := hnorm _ (by norm_num) ho
    simp at h
    omega
  have ht : e p % 3 = 2 := by omega
  simp [A,B,C,ht,← pow_mul,← pow_add]
  congr 1
  have h := hnorm _ (by norm_num) ht
  simp at h
  omega


/-- One label separates all even cubefull products from their odd neighbors
through the stated finite endpoint. -/
def H1 : Prop := ∃ tag : ℕ → Bool, ¬ (∃ a b c t : ℕ,
  0 < a ∧ 0 < b ∧ 0 < c ∧ a^3*b^4*c^5 ≤ 1000000000001 ∧
  ((a^3*b^4*c^5 = 8*t ∧ tag t = false) ∨
    ((a^3*b^4*c^5 = 8*t+1 ∨ a^3*b^4*c^5+1 = 8*t) ∧ tag t = true)))

/-- In a finite initial interval the two types of product force opposite
labels on at least one common integer. An even product 8t demands true at t,
and a neighboring odd product demands false there. -/
def H2 : Prop := ∃ B : ℕ, ∀ tag : ℕ → Bool, ∃ a b c t : ℕ,
  0 < a ∧ 0 < b ∧ 0 < c ∧ a^3*b^4*c^5 ≤ B ∧
  ((a^3*b^4*c^5 = 8*t ∧ tag t = false) ∨
    ((a^3*b^4*c^5 = 8*t+1 ∨ a^3*b^4*c^5+1 = 8*t) ∧ tag t = true))


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/13db777727d39a402254fca6eb545dcb5d07f4aa/proofs/Erdos366.erdos_366.variants.weaker.R2.H2.lean
-- Earlier proofs by @Salofe and @sprajs.
theorem generating_products_are_full : ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → (3 : ℕ).Full (a^3*b^4*c^5) := by
  intro a b c _ _ _ p hp
  obtain ⟨hp, hd, -⟩ := Nat.mem_primeFactors.mp hp
  have h := hp.dvd_of_dvd_pow (hd.trans ⟨a ^ 2 * b, by ring⟩ : p ∣ (a * b * c) ^ 5)
  exact (pow_dvd_pow_of_dvd h 3).trans ⟨b * c ^ 2, by ring⟩

private theorem eight_of_even_full {x : ℕ} (hx : 0 < x) (he : 2 ∣ x) (h : Nat.Full 3 x) :
    8 ∣ x := h 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,he,hx.ne'⟩)


/-- A labeling obstruction below B is equivalent to a pair with both
endpoints below or equal to B. The search can therefore be repeated with any
new cutoff. -/
theorem forced_iff (products : ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → (3 : ℕ).Full (a^3*b^4*c^5)) (B : ℕ) : (∀ tag : ℕ → Bool, ∃ a b c t : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ a^3*b^4*c^5 ≤ B ∧
    (((a^3*b^4*c^5) = 8*t ∧ tag t = false) ∨ (((a^3*b^4*c^5) = 8*t+1 ∨ (a^3*b^4*c^5)+1 = 8*t) ∧ tag t = true))) ↔
    ∃ n : ℕ, 0 < n ∧ n+1 ≤ B ∧ Nat.Full 3 n ∧ Nat.Full 3 (n+1) := by
  let conflict (tag : ℕ → Bool) (x t : ℕ) : Prop := (x = 8*t ∧ tag t = false) ∨ ((x = 8*t+1 ∨ x+1 = 8*t) ∧ tag t = true)
  change (∀ tag : ℕ → Bool, ∃ a b c t : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
    a^3*b^4*c^5 ≤ B ∧ conflict tag (a^3*b^4*c^5) t) ↔ _
  constructor
  · intro h
    let tag : ℕ → Bool := fun t => decide (0 < 8*t ∧ 8*t ≤ B ∧ Nat.Full 3 (8*t))
    obtain ⟨a,b,c,t,ha,hb,hc,hle,hbad⟩ := h tag
    let x := a^3*b^4*c^5
    have pos : 0 < x := by dsimp [x]; positivity
    have full : Nat.Full 3 x := products a b c ha hb hc
    change x ≤ B at hle
    change conflict tag x t at hbad
    rcases hbad with ⟨he,hno⟩ | ⟨ho,hyes⟩
    · have yes : tag t = true := decide_eq_true (he ▸ And.intro pos (And.intro hle full))
      simp_all
    · have ⟨ep,el,ef⟩ : 0 < 8*t ∧ 8*t ≤ B ∧ Nat.Full 3 (8*t) := of_decide_eq_true hyes
      rcases ho with ho | ho
      · exact ⟨8*t,ep,by omega,ef,ho ▸ full⟩
      · exact ⟨x,pos,by omega,full,ho.symm ▸ ef⟩
  · rintro ⟨n,hn,hB,f,g⟩ tag
    have emit (x t : ℕ) (pos : 0 < x) (le : x ≤ B) (h : Nat.Full 3 x)
        (bad : conflict tag x t) : ∃ a b c t : ℕ,
        0 < a ∧ 0 < b ∧ 0 < c ∧ a^3*b^4*c^5 ≤ B ∧ conflict tag (a^3*b^4*c^5) t := by
      obtain ⟨a,b,c,ha,hb,hc,rfl⟩ := cube_full_factors pos h
      exact ⟨a,b,c,t,ha,hb,hc,le,bad⟩
    by_cases e : 2 ∣ n
    · obtain ⟨t,ht⟩ := eight_of_even_full hn e f
      cases hh : tag t with
      | false => exact emit n t hn (by omega) f (Or.inl ⟨ht,hh⟩)
      | true => exact emit (n+1) t (by omega) hB g (Or.inr ⟨Or.inl (by omega),hh⟩)
    · obtain ⟨t,ht⟩ := eight_of_even_full (Nat.succ_pos n) (by omega) g
      cases hh : tag t with
      | false => exact emit (n+1) t (by omega) hB g (Or.inl ⟨ht,hh⟩)
      | true => exact emit n t hn (by omega) f (Or.inr ⟨Or.inr ht,hh⟩)


theorem obstruction_of_pair (h : OMA.R_Erdos366_erdos_366_variants_weaker_R1.H2) : H2 := by
  obtain ⟨n,hn,f,g⟩ := h
  exact ⟨n+1,(forced_iff generating_products_are_full (n+1)).mpr ⟨n,by omega,le_rfl,f,g⟩⟩


/-- The bounded subproblem excludes exactly those pairs starting in the
first trillion positive integers. -/
theorem finite_separation_iff : H1 ↔ ¬ ∃ n : ℕ, 0 < n ∧ n ≤ 1000000000000 ∧
    Nat.Full 3 n ∧ Nat.Full 3 (n+1) := by
  classical
  constructor
  · rintro ⟨tag,clear⟩ ⟨n,hn,hle,hf,hg⟩
    exact clear (((forced_iff generating_products_are_full 1000000000001).mpr
      ⟨n,hn,by omega,hf,hg⟩) tag)
  · intro clear
    by_contra absent
    unfold H1 at absent
    push Not at absent
    obtain ⟨n,hn,hle,hf,hg⟩ := (forced_iff generating_products_are_full 1000000000001).mp absent
    exact clear ⟨n,hn,by omega,hf,hg⟩

theorem main : H1 → H2 → OMA.R_Erdos366_erdos_366_variants_weaker_R1.H2 := by
  rintro small ⟨B,bad⟩
  obtain ⟨n,hn,_,hf,hg⟩ := (forced_iff generating_products_are_full B).mp bad
  have large : 1000000000000 < n := by
    by_contra! le
    exact (finite_separation_iff.mp small) ⟨n,hn,le,hf,hg⟩
  exact ⟨n,by omega,hf,hg⟩

end OMA.R_Erdos366_erdos_366_variants_weaker_R1_H2_R2
